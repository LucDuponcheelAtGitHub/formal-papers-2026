module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhidan Li, Kuan Yang, "Rapid Mixing for
   Sampling Colorings of Random Graphs up to Tree Uniqueness Threshold", arXiv:2610.25391,
   https://arxiv.org/abs/2610.25391v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25391.SpinPrimitives

/-!
# Coupling Independence and Spectral Independence on `V → Fin q`

Wasserstein-$1$ distance with respect to the Hamming metric, coupling independence (`CI(μ)`),
active site-spin pairs, influence matrices, spectral independence, the `2 * CI` spectral
independence bound, and marginal preservation (`IsSpectrallyIndependent.marginal`) for
`arXiv:2610.25391v2`.

All declarations reside in `namespace Papers.arxiv_2610_25391`.

## Main declarations

* `Papers.arxiv_2610_25391.hammingDist`, `Papers.arxiv_2610_25391.IsCoupling`,
  `Papers.arxiv_2610_25391.wassersteinOne`,
  `Papers.arxiv_2610_25391.IsCouplingIndependent`,
  `Papers.arxiv_2610_25391.couplingIndep`,
  `Papers.arxiv_2610_25391.sum_tvDistVec_singleSiteMarginal_le_wassersteinOne`.
* `Papers.arxiv_2610_25391.activePairs`, `Papers.arxiv_2610_25391.mem_activePairs`,
  `Papers.arxiv_2610_25391.influenceMatrix`,
  `Papers.arxiv_2610_25391.IsSpectrallyIndependent`,
  `Papers.arxiv_2610_25391.isReversibleMeasure_influenceMatrix`,
  `Papers.arxiv_2610_25391.isSpectrallyIndependent_iff_quadForm`,
  `Papers.arxiv_2610_25391.isSpectrallyIndependent_of_isCouplingIndependent`,
  `Papers.arxiv_2610_25391.IsSpectrallyIndependent.marginal`.

## Source correspondence

`section/introduction.tex` and
`section/rapid-mixing.tex` (`arXiv:2610.25391v2`):
* `\label{def:coupling-independence}`: `Papers.arxiv_2610_25391.wassersteinOne`,
  `Papers.arxiv_2610_25391.IsCouplingIndependent`,
  `Papers.arxiv_2610_25391.couplingIndep`.
* `\label{prop:buffered-distribution-spectral-independence}`:
  `Papers.arxiv_2610_25391.IsSpectrallyIndependent.marginal`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix
open Finset ProbabilityTheory

namespace Papers.arxiv_2610_25391

/-! ### Wasserstein-1, coupling independence, influence matrix, and spectral independence -/

section CouplingAndSpectral

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- Hamming distance between two spin configurations on `V → Fin q`. -/
def hammingDist (x y : V → Fin q) : ℕ :=
  (univ.filter (fun v : V ↦ x v ≠ y v)).card

omit [DecidableEq V] in
lemma hammingDist_def (x y : V → Fin q) :
    hammingDist x y = (univ.filter (fun v : V ↦ x v ≠ y v)).card := rfl

/-- Predicate stating that `γ` is a coupling of two distributions `μ` and `ν`. -/
def IsCoupling (μ ν : (V → Fin q) → ℝ) (γ : (V → Fin q) × (V → Fin q) → ℝ) : Prop :=
  (∀ p, 0 ≤ γ p) ∧ (∀ x, ∑ y, γ (x, y) = μ x) ∧ (∀ y, ∑ x, γ (x, y) = ν y)

lemma isCoupling_def (μ ν : (V → Fin q) → ℝ) (γ : (V → Fin q) × (V → Fin q) → ℝ) :
    IsCoupling μ ν γ =
      ((∀ p, 0 ≤ γ p) ∧ (∀ x, ∑ y, γ (x, y) = μ x) ∧ (∀ y, ∑ x, γ (x, y) = ν y)) := rfl

/-- Wasserstein-$1$ distance `W₁(μ, ν)` with respect to the Hamming metric. -/
noncomputable def wassersteinOne (μ ν : (V → Fin q) → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ γ, IsCoupling μ ν γ ∧
    r = ∑ p : (V → Fin q) × (V → Fin q), γ p * (hammingDist p.1 p.2 : ℝ)}

lemma wassersteinOne_def (μ ν : (V → Fin q) → ℝ) :
    wassersteinOne μ ν = sInf {r : ℝ | ∃ γ, IsCoupling μ ν γ ∧
      r = ∑ p : (V → Fin q) × (V → Fin q), γ p * (hammingDist p.1 p.2 : ℝ)} := rfl

/-- A distribution `μ` is `C`-coupling independent if for every feasible pair of pinnings `σ, τ`
on `Λ` differing at exactly one coordinate, `W₁(μ(· | σ), μ(· | τ)) ≤ C`. -/
def IsCouplingIndependent (μ : (V → Fin q) → ℝ) (C : ℝ) : Prop :=
  ∀ (Λ : Finset V) (σ τ : Λ → Fin q),
    0 < pinMass μ Λ σ → 0 < pinMass μ Λ τ →
    (univ.filter (fun v : Λ ↦ σ v ≠ τ v)).card = 1 →
    wassersteinOne (condSpinDist μ Λ σ) (condSpinDist μ Λ τ) ≤ C

lemma isCouplingIndependent_def (μ : (V → Fin q) → ℝ) (C : ℝ) :
    IsCouplingIndependent μ C =
      (∀ (Λ : Finset V) (σ τ : Λ → Fin q),
        0 < pinMass μ Λ σ → 0 < pinMass μ Λ τ →
        (univ.filter (fun v : Λ ↦ σ v ≠ τ v)).card = 1 →
        wassersteinOne (condSpinDist μ Λ σ) (condSpinDist μ Λ τ) ≤ C) := rfl

/-- Coupling independence constant `CI(μ)`, the infimum of `C ≥ 0` for which `μ` is
`C`-coupling independent. -/
noncomputable def couplingIndep (μ : (V → Fin q) → ℝ) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ IsCouplingIndependent μ C}

lemma couplingIndep_def (μ : (V → Fin q) → ℝ) :
    couplingIndep μ = sInf {C : ℝ | 0 ≤ C ∧ IsCouplingIndependent μ C} := rfl

lemma sum_tvDistVec_singleSiteMarginal_le_wassersteinOne {μ ν : (V → Fin q) → ℝ}
    (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    ∑ v : V, tvDistVec (singleSiteMarginal μ v) (singleSiteMarginal ν v) ≤
      wassersteinOne μ ν := by
  have hne : {r : ℝ | ∃ γ, IsCoupling μ ν γ ∧
      r = ∑ p : (V → Fin q) × (V → Fin q), γ p * (hammingDist p.1 p.2 : ℝ)}.Nonempty :=
    ⟨_, fun p ↦ μ p.1 * ν p.2, ⟨fun p ↦ mul_nonneg (hμ.nonneg p.1) (hν.nonneg p.2),
      fun x ↦ by dsimp only; rw [← mul_sum, hν.sum_eq_one, mul_one],
      fun y ↦ by dsimp only; rw [← sum_mul, hμ.sum_eq_one, one_mul]⟩, rfl⟩
  refine le_csInf hne ?_
  rintro _ ⟨γ, ⟨hγnn, hγl, hγr⟩, rfl⟩
  have hham : ∑ p : (V → Fin q) × (V → Fin q), γ p * (hammingDist p.1 p.2 : ℝ) =
      ∑ v : V, ∑ p ∈ univ.filter (fun p : (V → Fin q) × (V → Fin q) ↦ p.1 v ≠ p.2 v),
        γ p := by
    have hpt (p : (V → Fin q) × (V → Fin q)) :
        γ p * (hammingDist p.1 p.2 : ℝ) = ∑ v : V, if p.1 v ≠ p.2 v then γ p else 0 := by
      simp only [hammingDist, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero, mul_sum]
      exact sum_congr rfl fun v _ ↦ by split_ifs <;> ring
    simp_rw [hpt]; rw [sum_comm]
    refine sum_congr rfl fun v _ ↦ (sum_filter _ _).symm
  rw [hham]
  refine sum_le_sum fun v _ ↦ ?_
  rw [tvDistVec_apply]
  have hsite (c : Fin q) : |singleSiteMarginal μ v c - singleSiteMarginal ν v c| ≤
      (∑ p ∈ univ.filter (fun p : (V → Fin q) × (V → Fin q) ↦ p.1 v = c ∧ p.2 v ≠ c), γ p) +
      (∑ p ∈ univ.filter (fun p : (V → Fin q) × (V → Fin q) ↦ p.1 v ≠ c ∧ p.2 v = c),
        γ p) := by
    have hm1 : singleSiteMarginal μ v c =
        ∑ p : (V → Fin q) × (V → Fin q), if p.1 v = c then γ p else 0 := by
      rw [singleSiteMarginal_def, sum_filter, Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ ↦ ?_; by_cases hx : x v = c <;> simp [hx, hγl x]
    have hm2 : singleSiteMarginal ν v c =
        ∑ p : (V → Fin q) × (V → Fin q), if p.2 v = c then γ p else 0 := by
      rw [singleSiteMarginal_def, sum_filter, Fintype.sum_prod_type_right]
      refine sum_congr rfl fun y _ ↦ ?_; by_cases hy : y v = c <;> simp [hy, hγr y]
    rw [hm1, hm2, sum_filter, sum_filter]
    have hdiff : (∑ p : (V → Fin q) × (V → Fin q), if p.1 v = c then γ p else 0) -
        (∑ p : (V → Fin q) × (V → Fin q), if p.2 v = c then γ p else 0) =
        (∑ p : (V → Fin q) × (V → Fin q), if p.1 v = c ∧ p.2 v ≠ c then γ p else 0) -
        ∑ p : (V → Fin q) × (V → Fin q), if p.1 v ≠ c ∧ p.2 v = c then γ p else 0 := by
      rw [← sum_sub_distrib, ← sum_sub_distrib]; refine sum_congr rfl fun p _ ↦ ?_
      by_cases h1 : p.1 v = c <;> by_cases h2 : p.2 v = c <;> simp [h1, h2]
    rw [hdiff]
    exact (abs_sub _ _).trans_eq (by
      rw [abs_of_nonneg (sum_nonneg fun p _ ↦ by split_ifs <;> [exact hγnn p; exact le_rfl]),
        abs_of_nonneg (sum_nonneg fun p _ ↦ by split_ifs <;> [exact hγnn p; exact le_rfl])])
  have hsum_c : ∑ c : Fin q, |singleSiteMarginal μ v c - singleSiteMarginal ν v c| ≤
      2 * ∑ p ∈ univ.filter (fun p : (V → Fin q) × (V → Fin q) ↦ p.1 v ≠ p.2 v), γ p := by
    have ha : ∑ c : Fin q, ∑ p ∈ univ.filter
        (fun p : (V → Fin q) × (V → Fin q) ↦ p.1 v = c ∧ p.2 v ≠ c), γ p =
        ∑ p ∈ univ.filter (fun p : (V → Fin q) × (V → Fin q) ↦ p.1 v ≠ p.2 v), γ p := by
      simp_rw [sum_filter]; rw [sum_comm]
      refine sum_congr rfl fun p _ ↦ ?_
      by_cases hne : p.1 v ≠ p.2 v
      · have hite : (if p.1 v ≠ p.2 v then γ p else 0) = γ p := by simp [hne]
        rw [hite, sum_eq_single (p.1 v)]
        · have heq' : p.1 v = p.1 v ∧ p.2 v ≠ p.1 v := ⟨rfl, hne.symm⟩
          simp [heq']
        · intro c _ hne'; simp [hne'.symm]
        · intro hmem; exact absurd (mem_univ _) hmem
      · have heq : p.1 v = p.2 v := not_ne_iff.mp hne
        have hite : (if p.1 v ≠ p.2 v then γ p else 0) = 0 := by simp [heq]
        rw [hite]
        exact sum_eq_zero fun c _ ↦ by
          by_cases hc : p.1 v = c
          · have h2 : p.2 v = c := heq ▸ hc
            simp [hc, h2]
          · simp [hc]
    have hb : ∑ c : Fin q, ∑ p ∈ univ.filter
        (fun p : (V → Fin q) × (V → Fin q) ↦ p.1 v ≠ c ∧ p.2 v = c), γ p =
        ∑ p ∈ univ.filter (fun p : (V → Fin q) × (V → Fin q) ↦ p.1 v ≠ p.2 v), γ p := by
      simp_rw [sum_filter]; rw [sum_comm]
      refine sum_congr rfl fun p _ ↦ ?_
      by_cases hne : p.1 v ≠ p.2 v
      · have hite : (if p.1 v ≠ p.2 v then γ p else 0) = γ p := by simp [hne]
        rw [hite, sum_eq_single (p.2 v)]
        · simp [hne]
        · intro c _ hne'; simp [hne'.symm]
        · intro hmem; exact absurd (mem_univ _) hmem
      · have heq : p.1 v = p.2 v := not_ne_iff.mp hne
        have hite : (if p.1 v ≠ p.2 v then γ p else 0) = 0 := by simp [heq]
        rw [hite]
        exact sum_eq_zero fun c _ ↦ by
          by_cases hc : p.2 v = c
          · have h1 : p.1 v = c := heq.trans hc
            simp [h1, hc]
          · simp [hc]
    have hle := sum_le_sum (s := (univ : Finset (Fin q))) fun c _ ↦ hsite c
    rw [sum_add_distrib, ha, hb] at hle
    linarith
  linarith

/-- Active site-spin pairs `(u, i)` outside `Λ` with positive conditional marginal under `τ`. -/
noncomputable def activePairs (μ : (V → Fin q) → ℝ) (Λ : Finset V) (τ : Λ → Fin q) :
    Finset (V × Fin q) := by
  classical
  exact univ.filter (fun p : V × Fin q ↦
    p.1 ∉ Λ ∧ 0 < singleSiteMarginal (condSpinDist μ Λ τ) p.1 p.2)

lemma mem_activePairs {μ : (V → Fin q) → ℝ} {Λ : Finset V} {τ : Λ → Fin q} {p : V × Fin q} :
    p ∈ activePairs μ Λ τ ↔
      p.1 ∉ Λ ∧ 0 < singleSiteMarginal (condSpinDist μ Λ τ) p.1 p.2 := by
  classical
  change p ∈ univ.filter (fun q : V × Fin q ↦
    q.1 ∉ Λ ∧ 0 < singleSiteMarginal (condSpinDist μ Λ τ) q.1 q.2) ↔ _
  simp

/-- Influence matrix `Ψ_μ^τ` indexed by active site-spin pairs `(u, i)` outside `Λ`. -/
noncomputable def influenceMatrix (μ : (V → Fin q) → ℝ) (Λ : Finset V) (τ : Λ → Fin q) :
    Matrix ↥(activePairs μ Λ τ) ↥(activePairs μ Λ τ) ℝ :=
  fun a b ↦
    if a.1.1 = b.1.1 then 0
    else
      singleSiteMarginal (condSpinDist (condSpinDist μ Λ τ) {a.1.1} (fun _ ↦ a.1.2))
        b.1.1 b.1.2 - singleSiteMarginal (condSpinDist μ Λ τ) b.1.1 b.1.2

lemma influenceMatrix_def (μ : (V → Fin q) → ℝ) (Λ : Finset V) (τ : Λ → Fin q)
    (a b : ↥(activePairs μ Λ τ)) :
    influenceMatrix μ Λ τ a b =
      if a.1.1 = b.1.1 then 0
      else
        singleSiteMarginal (condSpinDist (condSpinDist μ Λ τ) {a.1.1} (fun _ ↦ a.1.2))
          b.1.1 b.1.2 - singleSiteMarginal (condSpinDist μ Λ τ) b.1.1 b.1.2 := rfl

/-- A distribution `μ` is `γ`-spectrally independent if for every feasible pinning `(Λ, τ)`,
every real eigenvalue of `influenceMatrix μ Λ τ` is at most `γ`. -/
def IsSpectrallyIndependent (μ : (V → Fin q) → ℝ) (γ : ℝ) : Prop :=
  ∀ (Λ : Finset V) (τ : Λ → Fin q), 0 < pinMass μ Λ τ →
    ∀ r ∈ spectrum ℝ (influenceMatrix μ Λ τ), r ≤ γ

lemma isSpectrallyIndependent_def (μ : (V → Fin q) → ℝ) (γ : ℝ) :
    IsSpectrallyIndependent μ γ =
      (∀ (Λ : Finset V) (τ : Λ → Fin q), 0 < pinMass μ Λ τ →
        ∀ r ∈ spectrum ℝ (influenceMatrix μ Λ τ), r ≤ γ) := rfl

lemma pinMass_singleton (μ : (V → Fin q) → ℝ) (u : V) (i : Fin q) :
    pinMass μ {u} (fun _ ↦ i) = singleSiteMarginal μ u i :=
  sum_congr (by ext x; simp) fun _ _ ↦ rfl

lemma mul_singleSiteMarginal_condSpinDist_singleton (ν : (V → Fin q) → ℝ) (u v : V)
    (i j : Fin q) (hi : 0 < singleSiteMarginal ν u i) :
    singleSiteMarginal ν u i * singleSiteMarginal (condSpinDist ν {u} (fun _ ↦ i)) v j =
      ∑ x ∈ univ.filter (fun x : V → Fin q ↦ x u = i ∧ x v = j), ν x := by
  simp only [singleSiteMarginal_def, condSpinDist_def, pinMass_singleton, mul_sum, sum_filter]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases hxu : x u = i <;> by_cases hxv : x v = j
  · have hcond : ∀ v : ({u} : Finset V), x v.1 = i := fun w ↦ by
      rw [mem_singleton.mp w.2, hxu]
    have hs : ∑ a : V → Fin q, (if a u = i then ν a else 0) = singleSiteMarginal ν u i := by
      rw [singleSiteMarginal_def, sum_filter]
    rw [hs]
    have h1 :
        (if ∀ v : ({u} : Finset V), x v.1 = i then ν x / singleSiteMarginal ν u i else 0) =
          ν x / singleSiteMarginal ν u i := by
      split_ifs; rfl
    have h2 : (if x v = j then (if ∀ v : ({u} : Finset V), x v.1 = i then
        ν x / singleSiteMarginal ν u i else 0) else 0) =
        ν x / singleSiteMarginal ν u i := by rw [h1]; split_ifs; rfl
    have h3 : (if x u = i ∧ x v = j then ν x else 0) = ν x := by
      split_ifs with h
      · rfl
      · exfalso; exact h ⟨hxu, hxv⟩
    rw [h2, h3, mul_div_cancel₀ _ hi.ne']
  · simp [hxu, hxv]
  · simp [hxu, hxv]
  · simp [hxu, hxv]

lemma isReversibleMeasure_influenceMatrix {μ : (V → Fin q) → ℝ} (Λ : Finset V) (τ : Λ → Fin q) :
    IsReversibleMeasure (influenceMatrix μ Λ τ)
      (fun a : ↥(activePairs μ Λ τ) ↦
        singleSiteMarginal (condSpinDist μ Λ τ) a.1.1 a.1.2) := by
  intro a b
  by_cases huv : a.1.1 = b.1.1
  · have huv' : b.1.1 = a.1.1 := huv.symm
    change singleSiteMarginal (condSpinDist μ Λ τ) a.1.1 a.1.2 * influenceMatrix μ Λ τ a b =
      singleSiteMarginal (condSpinDist μ Λ τ) b.1.1 b.1.2 * influenceMatrix μ Λ τ b a
    have h1 : influenceMatrix μ Λ τ a b = 0 := by dsimp [influenceMatrix]; split_ifs; rfl
    have h2 : influenceMatrix μ Λ τ b a = 0 := by dsimp [influenceMatrix]; split_ifs; rfl
    rw [h1, h2, mul_zero, mul_zero]
  · have h1 : influenceMatrix μ Λ τ a b =
        singleSiteMarginal (condSpinDist (condSpinDist μ Λ τ) {a.1.1} (fun _ ↦ a.1.2))
          b.1.1 b.1.2 - singleSiteMarginal (condSpinDist μ Λ τ) b.1.1 b.1.2 := by
      dsimp [influenceMatrix]; split_ifs; rfl
    have h2 : influenceMatrix μ Λ τ b a =
        singleSiteMarginal (condSpinDist (condSpinDist μ Λ τ) {b.1.1} (fun _ ↦ b.1.2))
          a.1.1 a.1.2 - singleSiteMarginal (condSpinDist μ Λ τ) a.1.1 a.1.2 := by
      dsimp [influenceMatrix]; split_ifs with h
      · exact absurd h.symm huv
      · rfl
    rw [h1, h2]
    set ν := condSpinDist μ Λ τ
    have ha := (mem_activePairs.mp a.2).2
    have hb := (mem_activePairs.mp b.2).2
    rw [mul_sub, mul_sub, mul_singleSiteMarginal_condSpinDist_singleton ν _ _ _ _ ha,
      mul_singleSiteMarginal_condSpinDist_singleton ν _ _ _ _ hb]
    congr 1
    · refine sum_congr (by ext x; simp [and_comm]) fun _ _ ↦ rfl
    · ring

private lemma real_spectrum_le_iff_quadForm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {γ : ℝ} :
    (∀ r ∈ spectrum ℝ A, r ≤ γ) ↔
      ∀ w : ι → ℝ, dotProduct w (A *ᵥ w) ≤ γ * dotProduct w w := by
  let b := hA.eigenvectorBasis
  constructor
  · intro hspec w
    set u : EuclideanSpace ℝ ι := WithLp.toLp 2 w
    have hnorm : dotProduct w w = ∑ i : ι, (b.repr u i) ^ 2 := by
      have h1 : inner ℝ u u = dotProduct w w := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]; rfl
      have hp := b.sum_sq_norm_inner_right u
      simp_rw [← b.repr_apply_apply, Real.norm_eq_abs, sq_abs] at hp
      rw [← h1, real_inner_self_eq_norm_sq, ← hp]
    have hAx : WithLp.toLp 2 (A *ᵥ w) = ∑ i : ι, (b.repr u i * hA.eigenvalues i) • b i := by
      have hrepr : w = ∑ i : ι, b.repr u i • (⇑(b i) : ι → ℝ) := by
        ext k; simpa using congrArg (fun v : EuclideanSpace ℝ ι ↦ v k) (b.sum_repr u).symm
      have hmul : A *ᵥ w = ∑ i : ι, (b.repr u i * hA.eigenvalues i) • (⇑(b i) : ι → ℝ) := by
        conv_lhs => rw [hrepr]
        rw [Matrix.mulVec_sum]
        exact sum_congr rfl fun i _ ↦ by
          rw [Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis i, smul_smul]
      ext k; simp [hmul, u]
    have hv_inner :
        dotProduct w (A *ᵥ w) = ∑ i : ι, hA.eigenvalues i * (b.repr u i) ^ 2 := by
      have h1 : inner ℝ u (WithLp.toLp 2 (A *ᵥ w)) = dotProduct w (A *ᵥ w) := by
        simp [u, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rw [← h1]; conv_lhs => rw [← b.sum_repr u, hAx]
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_trivial]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [sum_eq_single i]
      · simp [b.orthonormal.1 i]; ring
      · intro j _ hji; simp [b.orthonormal.2 hji]
      · intro hi; exact (hi (mem_univ i)).elim
    rw [hv_inner, hnorm, mul_sum]
    exact sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hspec _ (hA.eigenvalues_mem_spectrum_real i)) (sq_nonneg _)
  · intro hquad r hr
    obtain ⟨v, hv0, hv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hr
    have hvv : 0 < dotProduct v v :=
      lt_of_le_of_ne (sum_nonneg fun i _ ↦ mul_self_nonneg (v i))
        (Ne.symm fun h0 ↦ hv0 (funext fun i ↦ mul_self_eq_zero.mp
          ((sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (v j)).mp h0 i (mem_univ i))))
    have hq := hquad v
    rw [hv, dotProduct_smul, smul_eq_mul] at hq
    exact le_of_mul_le_mul_right hq hvv

/-- Quadratic-form characterization of spectral independence via the symmetrized influence
matrix `D^{1/2} Ψ D^{-1/2}`. -/
theorem isSpectrallyIndependent_iff_quadForm {μ : (V → Fin q) → ℝ} {γ : ℝ} :
    IsSpectrallyIndependent μ γ ↔
      ∀ (Λ : Finset V) (τ : Λ → Fin q), 0 < pinMass μ Λ τ →
        ∀ w : ↥(activePairs μ Λ τ) → ℝ,
          dotProduct w (Matrix.symmetrizedMarkov (influenceMatrix μ Λ τ)
            (fun a ↦ singleSiteMarginal (condSpinDist μ Λ τ) a.1.1 a.1.2) *ᵥ w) ≤
            γ * dotProduct w w := by
  refine forall₃_congr fun Λ τ _ ↦ ?_
  set d : ↥(activePairs μ Λ τ) → ℝ :=
    fun a ↦ singleSiteMarginal (condSpinDist μ Λ τ) a.1.1 a.1.2
  have hd : ∀ a, 0 < d a := fun a ↦ (mem_activePairs.mp a.2).2
  have hsymm : (Matrix.symmetrizedMarkov (influenceMatrix μ Λ τ) d).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr
      (Matrix.isSymm_symmetrizedMarkov (isReversibleMeasure_influenceMatrix Λ τ) hd)
  rw [← Matrix.spectrum_symmetrizedMarkov_real hd]
  exact real_spectrum_le_iff_quadForm_le hsymm

private lemma condSpinDist_condSpinDist_singleton {μ : (V → Fin q) → ℝ} {Λ : Finset V}
    {τ : Λ → Fin q} (hτ : 0 < pinMass μ Λ τ) {u : V} (hu : u ∉ Λ) (i : Fin q)
    (hi : 0 < singleSiteMarginal (condSpinDist μ Λ τ) u i) :
    let τ' : ↥(insert u Λ) → Fin q := fun v ↦
      if hv : v.1 = u then i else τ ⟨v.1, (mem_insert.mp v.2).resolve_left hv⟩
    0 < pinMass μ (insert u Λ) τ' ∧
      condSpinDist (condSpinDist μ Λ τ) {u} (fun _ ↦ i) = condSpinDist μ (insert u Λ) τ' := by
  intro τ'
  have hiff (x : V → Fin q) :
      (∀ v : ↥(insert u Λ), x v.1 = τ' v) ↔ (∀ v : Λ, x v.1 = τ v) ∧ x u = i := by
    constructor
    · intro h
      refine ⟨fun v ↦ ?_, by simpa [τ'] using h ⟨u, mem_insert_self u Λ⟩⟩
      have hne : v.1 ≠ u := fun heq ↦ hu (heq ▸ v.2)
      simpa [τ', hne] using h ⟨v.1, mem_insert_of_mem v.2⟩
    · rintro ⟨hΛ, hxu⟩ v
      by_cases hv : v.1 = u
      · simp [τ', hv, hxu]
      · simp [τ', hv, hΛ ⟨v.1, (mem_insert.mp v.2).resolve_left hv⟩]
  have hmass : pinMass μ (insert u Λ) τ' =
      pinMass μ Λ τ * singleSiteMarginal (condSpinDist μ Λ τ) u i := by
    rw [pinMass_def, singleSiteMarginal_def, mul_sum, sum_filter, sum_filter]
    refine sum_congr rfl fun x _ ↦ ?_
    by_cases h1 : ∀ v : Λ, x v.1 = τ v <;> by_cases h2 : x u = i
    · have h3 : ∀ v : ↥(insert u Λ), x v.1 = τ' v := (hiff x).mpr ⟨h1, h2⟩
      have hcd : condSpinDist μ Λ τ x = μ x / pinMass μ Λ τ := by
        rw [condSpinDist_def]; dsimp only; split_ifs; rfl
      simp [h3, h2, hcd, mul_div_cancel₀ _ hτ.ne']
    · have h3 : ¬ ∀ v : ↥(insert u Λ), x v.1 = τ' v := fun h ↦ h2 ((hiff x).mp h).2
      split_ifs; simp
    · have h3 : ¬ ∀ v : ↥(insert u Λ), x v.1 = τ' v := fun h ↦ h1 ((hiff x).mp h).1
      have hcd : condSpinDist μ Λ τ x = 0 := by rw [condSpinDist_def]; dsimp only; split_ifs; rfl
      split_ifs; simp [hcd]
    · have h3 : ¬ ∀ v : ↥(insert u Λ), x v.1 = τ' v := fun h ↦ h1 ((hiff x).mp h).1
      split_ifs; simp
  refine ⟨hmass ▸ mul_pos hτ hi, funext fun x ↦ ?_⟩
  rw [condSpinDist_def (condSpinDist μ Λ τ), pinMass_singleton, condSpinDist_def μ (insert u Λ)]
  dsimp only
  by_cases h1 : ∀ v : Λ, x v.1 = τ v <;> by_cases h2 : x u = i
  · have h3 : ∀ v : ↥(insert u Λ), x v.1 = τ' v := (hiff x).mpr ⟨h1, h2⟩
    have h4 : ∀ v : ({u} : Finset V), x v.1 = i := fun v ↦ by rw [mem_singleton.mp v.2, h2]
    have hcd : condSpinDist μ Λ τ x = μ x / pinMass μ Λ τ := by
      rw [condSpinDist_def]; dsimp only; split_ifs; rfl
    split_ifs; rw [hcd, hmass]; field_simp [hτ.ne', hi.ne']
  · have h3 : ¬ ∀ v : ↥(insert u Λ), x v.1 = τ' v := fun h ↦ h2 ((hiff x).mp h).2
    have h4 : ¬ ∀ v : ({u} : Finset V), x v.1 = i := fun h ↦ h2 (h ⟨u, mem_singleton_self u⟩)
    split_ifs; rfl
  · have h3 : ¬ ∀ v : ↥(insert u Λ), x v.1 = τ' v := fun h ↦ h1 ((hiff x).mp h).1
    have h4 : ∀ v : ({u} : Finset V), x v.1 = i := fun v ↦ by rw [mem_singleton.mp v.2, h2]
    have hcd : condSpinDist μ Λ τ x = 0 := by rw [condSpinDist_def]; dsimp only; split_ifs; rfl
    split_ifs; simp [hcd]
  · have h3 : ¬ ∀ v : ↥(insert u Λ), x v.1 = τ' v := fun h ↦ h1 ((hiff x).mp h).1
    have h4 : ¬ ∀ v : ({u} : Finset V), x v.1 = i := fun h ↦ h2 (h ⟨u, mem_singleton_self u⟩)
    split_ifs; rfl

/-- Coupling independence implies spectral independence with factor `2`:
`IsCouplingIndependent μ C → IsSpectrallyIndependent μ (2 * C)` for `0 ≤ C`. -/
theorem isSpectrallyIndependent_of_isCouplingIndependent {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ)
    {C : ℝ} (hC : 0 ≤ C) (hci : IsCouplingIndependent μ C) :
    IsSpectrallyIndependent μ (2 * C) := by
  intro Λ τ hτ r hr
  obtain ⟨z, hz0, hz⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hr
  have hne : (univ : Finset ↥(activePairs μ Λ τ)).Nonempty := by
    by_contra hE; rw [Finset.not_nonempty_iff_eq_empty] at hE
    exact hz0 (funext fun a ↦ absurd (mem_univ a) (hE ▸ notMem_empty a))
  obtain ⟨a, _, ha_max⟩ := exists_mem_eq_sup' hne (fun p : ↥(activePairs μ Λ τ) ↦ |z p|)
  set M := |z a|
  have hM_ge (b : ↥(activePairs μ Λ τ)) : |z b| ≤ M :=
    ha_max.symm ▸ le_sup' (fun p : ↥(activePairs μ Λ τ) ↦ |z p|) (mem_univ b)
  have hM_pos : 0 < M := by
    by_contra hM0; push Not at hM0
    exact hz0 (funext fun b ↦
      abs_eq_zero.mp (le_antisymm ((hM_ge b).trans hM0) (abs_nonneg _)))
  have hrow : |r| ≤ ∑ b : ↥(activePairs μ Λ τ), |influenceMatrix μ Λ τ a b| := by
    have h1 : |r| * M = |(influenceMatrix μ Λ τ *ᵥ z) a| := by
      rw [hz, Pi.smul_apply, smul_eq_mul, abs_mul]
    have h2 : |(influenceMatrix μ Λ τ *ᵥ z) a| ≤
        (∑ b : ↥(activePairs μ Λ τ), |influenceMatrix μ Λ τ a b|) * M := by
      calc |(influenceMatrix μ Λ τ *ᵥ z) a|
          ≤ ∑ b, |influenceMatrix μ Λ τ a b * z b| := abs_sum_le_sum_abs _ _
        _ = ∑ b, |influenceMatrix μ Λ τ a b| * |z b| := sum_congr rfl fun _ _ ↦ abs_mul _ _
        _ ≤ ∑ b, |influenceMatrix μ Λ τ a b| * M :=
            sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hM_ge b) (abs_nonneg _)
        _ = (∑ b, |influenceMatrix μ Λ τ a b|) * M := (sum_mul ..).symm
    exact le_of_mul_le_mul_right (h1 ▸ h2) hM_pos
  set ν := condSpinDist μ Λ τ
  have hν : IsProbDist ν := isProbDist_condSpinDist hμ hτ
  set u := a.1.1; set i := a.1.2
  have hu : u ∉ Λ := (mem_activePairs.mp a.2).1
  have hi : 0 < singleSiteMarginal ν u i := (mem_activePairs.mp a.2).2
  set ν_i := condSpinDist ν {u} (fun _ ↦ i)
  have hrow_le_tv : ∑ b : ↥(activePairs μ Λ τ), |influenceMatrix μ Λ τ a b| ≤
      2 * ∑ v : V, tvDistVec (singleSiteMarginal ν_i v) (singleSiteMarginal ν v) := by
    have hsub : ∑ b : ↥(activePairs μ Λ τ), |influenceMatrix μ Λ τ a b| ≤
        ∑ p : V × Fin q,
          |singleSiteMarginal ν_i p.1 p.2 - singleSiteMarginal ν p.1 p.2| := calc
      ∑ b : ↥(activePairs μ Λ τ), |influenceMatrix μ Λ τ a b|
          ≤ ∑ b : ↥(activePairs μ Λ τ),
              |singleSiteMarginal ν_i b.1.1 b.1.2 - singleSiteMarginal ν b.1.1 b.1.2| := by
            refine sum_le_sum fun b _ ↦ ?_
            by_cases huv : a.1.1 = b.1.1
            · rw [show influenceMatrix μ Λ τ a b = 0 from by simp [influenceMatrix, huv], abs_zero]
              exact abs_nonneg _
            · rw [show influenceMatrix μ Λ τ a b =
                singleSiteMarginal ν_i b.1.1 b.1.2 - singleSiteMarginal ν b.1.1 b.1.2 from by
                simp [influenceMatrix, huv, ν_i, ν, u, i]]
      _ = ∑ p ∈ activePairs μ Λ τ,
            |singleSiteMarginal ν_i p.1 p.2 - singleSiteMarginal ν p.1 p.2| :=
          (Finset.sum_attach (activePairs μ Λ τ)
            (fun p : V × Fin q ↦
              |singleSiteMarginal ν_i p.1 p.2 - singleSiteMarginal ν p.1 p.2|))
      _ ≤ ∑ p : V × Fin q, |singleSiteMarginal ν_i p.1 p.2 - singleSiteMarginal ν p.1 p.2| :=
          sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
    refine hsub.trans_eq ?_
    rw [Fintype.sum_prod_type, mul_sum]
    exact sum_congr rfl fun v _ ↦ by rw [tvDistVec_apply]; ring
  have hdecomp (v : V) (j : Fin q) : singleSiteMarginal ν v j =
      ∑ k : Fin q, singleSiteMarginal ν u k *
        singleSiteMarginal (condSpinDist ν {u} (fun _ ↦ k)) v j := by
    have h1 (k : Fin q) : singleSiteMarginal ν u k *
        singleSiteMarginal (condSpinDist ν {u} (fun _ ↦ k)) v j =
        ∑ x ∈ univ.filter (fun x : V → Fin q ↦ x u = k ∧ x v = j), ν x := by
      by_cases hk0 : singleSiteMarginal ν u k = 0
      · rw [hk0, zero_mul]; symm; refine sum_eq_zero fun x hx ↦ ?_
        exact ((sum_eq_zero_iff_of_nonneg fun y _ ↦ hν.nonneg y).mp hk0) x
          (mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2.1⟩)
      · exact mul_singleSiteMarginal_condSpinDist_singleton ν u v k j
          (lt_of_le_of_ne ((isProbDist_singleSiteMarginal hν u).nonneg k) (Ne.symm hk0))
    simp_rw [h1, sum_filter]; rw [sum_comm, singleSiteMarginal_def, sum_filter]
    refine sum_congr rfl fun x _ ↦ ?_
    by_cases hxv : x v = j <;> simp [hxv]
  have htv_sum : ∑ v : V, tvDistVec (singleSiteMarginal ν_i v) (singleSiteMarginal ν v) ≤ C := by
    have hconv (v : V) : tvDistVec (singleSiteMarginal ν_i v) (singleSiteMarginal ν v) ≤
        ∑ k : Fin q, singleSiteMarginal ν u k * tvDistVec (singleSiteMarginal ν_i v)
          (singleSiteMarginal (condSpinDist ν {u} (fun _ ↦ k)) v) := by
      rw [tvDistVec_apply]
      have hterm : ∑ j : Fin q, |singleSiteMarginal ν_i v j - singleSiteMarginal ν v j| ≤
          ∑ j : Fin q, ∑ k : Fin q, singleSiteMarginal ν u k *
            |singleSiteMarginal ν_i v j -
              singleSiteMarginal (condSpinDist ν {u} (fun _ ↦ k)) v j| := by
        refine sum_le_sum fun j _ ↦ ?_
        have hmarg_sum : ∑ k : Fin q, singleSiteMarginal ν u k = 1 :=
          (isProbDist_singleSiteMarginal hν u).sum_eq_one
        have hdiff : singleSiteMarginal ν_i v j - singleSiteMarginal ν v j =
            ∑ k : Fin q, singleSiteMarginal ν u k * (singleSiteMarginal ν_i v j -
              singleSiteMarginal (condSpinDist ν {u} (fun _ ↦ k)) v j) := by
          rw [hdecomp v j]; simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hmarg_sum, one_mul]
        rw [hdiff]
        exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun k _ ↦ by
          rw [abs_mul, abs_of_nonneg ((isProbDist_singleSiteMarginal hν u).nonneg k)])
      refine (mul_le_mul_of_nonneg_left hterm (by norm_num)).trans_eq ?_
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [tvDistVec_apply, mul_sum]
      have hcomm : ∑ j : Fin q, (1 / 2 : ℝ) * (singleSiteMarginal ν u k *
          |singleSiteMarginal ν_i v j -
            singleSiteMarginal (condSpinDist ν {u} (fun _ ↦ k)) v j|) =
          singleSiteMarginal ν u k * ((1 / 2 : ℝ) * ∑ j : Fin q,
            |singleSiteMarginal ν_i v j -
              singleSiteMarginal (condSpinDist ν {u} (fun _ ↦ k)) v j|) := by
        rw [mul_sum, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
      exact hcomm
    calc ∑ v : V, tvDistVec (singleSiteMarginal ν_i v) (singleSiteMarginal ν v)
        ≤ ∑ v : V, ∑ k : Fin q, singleSiteMarginal ν u k * tvDistVec (singleSiteMarginal ν_i v)
            (singleSiteMarginal (condSpinDist ν {u} (fun _ ↦ k)) v) :=
          sum_le_sum fun v _ ↦ hconv v
      _ = ∑ k : Fin q, singleSiteMarginal ν u k * ∑ v : V, tvDistVec (singleSiteMarginal ν_i v)
            (singleSiteMarginal (condSpinDist ν {u} (fun _ ↦ k)) v) := by
          rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ (mul_sum ..).symm
      _ ≤ ∑ k : Fin q, singleSiteMarginal ν u k * C := by
          refine sum_le_sum fun k _ ↦ ?_
          by_cases hk0 : singleSiteMarginal ν u k = 0
          · simp [hk0]
          · have hk :=
              lt_of_le_of_ne ((isProbDist_singleSiteMarginal hν u).nonneg k) (Ne.symm hk0)
            refine mul_le_mul_of_nonneg_left ?_ hk.le
            by_cases hki : k = i
            · subst hki; simp [ν_i, hC]
            · obtain ⟨hpos_i, heq_i⟩ := condSpinDist_condSpinDist_singleton hτ hu i hi
              obtain ⟨hpos_k, heq_k⟩ := condSpinDist_condSpinDist_singleton hτ hu k hk
              have hν_i : IsProbDist ν_i := by
                rw [show ν_i = condSpinDist ν {u} (fun _ ↦ i) from rfl, heq_i]
                exact isProbDist_condSpinDist hμ hpos_i
              have hν_k : IsProbDist (condSpinDist ν {u} (fun _ ↦ k)) := by
                rw [heq_k]; exact isProbDist_condSpinDist hμ hpos_k
              refine (sum_tvDistVec_singleSiteMarginal_le_wassersteinOne hν_i hν_k).trans ?_
              rw [show ν_i = condSpinDist ν {u} (fun _ ↦ i) from rfl, heq_i, heq_k]
              refine hci (insert u Λ) _ _ hpos_i hpos_k ?_
              have hfilt : univ.filter (fun v : ↥(insert u Λ) ↦
                  (if hv : v.1 = u then i else
                    τ ⟨v.1, (mem_insert.mp v.2).resolve_left hv⟩) ≠
                  (if hv : v.1 = u then k else
                    τ ⟨v.1, (mem_insert.mp v.2).resolve_left hv⟩)) =
                  {⟨u, mem_insert_self u Λ⟩} := by
                ext v; simp only [mem_filter, mem_univ, true_and, mem_singleton, Subtype.ext_iff]
                by_cases hv : v.1 = u <;> simp [hv, Ne.symm hki]
              rw [hfilt, card_singleton]
      _ = C := by rw [← sum_mul, (isProbDist_singleSiteMarginal hν u).sum_eq_one, one_mul]
  exact (le_abs_self r).trans (hrow.trans (hrow_le_tv.trans (by linarith)))

private lemma sum_filter_marginalSpinDist (μ : (V → Fin q) → ℝ) (U : Finset V)
    (P : (U → Fin q) → Prop) [DecidablePred P] :
    ∑ σ ∈ univ.filter P, marginalSpinDist μ U σ =
      ∑ x ∈ univ.filter (fun x : V → Fin q ↦ P (fun u : U ↦ x u.1)), μ x := by
  have h := Finset.sum_fiberwise_of_maps_to
    (s := univ.filter (fun x : V → Fin q ↦ P (fun u : U ↦ x u.1)))
    (t := univ.filter P) (g := fun x (u : U) ↦ x u.1)
    (fun x hx ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩) μ
  refine Eq.trans (sum_congr rfl fun σ hσ ↦ sum_congr ?_ fun _ _ ↦ rfl) h
  ext x; simp only [mem_filter, mem_univ, true_and, funext_iff]
  exact ⟨fun hx ↦ ⟨by
      have hsub : (fun u : U ↦ x u.1) = σ := funext hx
      rw [hsub]; exact (mem_filter.mp hσ).2, hx⟩, fun ⟨_, hx⟩ ↦ hx⟩

/-- Spectral independence is preserved by passing to the marginal distribution on any subset `U`:
if `μ` is `γ`-spectrally independent, then `marginalSpinDist μ U` is
`γ`-spectrally independent. -/
theorem IsSpectrallyIndependent.marginal {μ : (V → Fin q) → ℝ} {γ : ℝ}
    (hsi : IsSpectrallyIndependent μ γ) (U : Finset V) :
    IsSpectrallyIndependent (marginalSpinDist μ U) γ := by
  let ν := marginalSpinDist μ U
  change IsSpectrallyIndependent ν γ
  rw [isSpectrallyIndependent_iff_quadForm] at hsi ⊢
  intro Λ τ hτ w
  set Λ' : Finset V := Λ.map ⟨Subtype.val, Subtype.val_injective⟩
  have hmemU (v : Λ') : v.1 ∈ U := by
    have h := (mem_map.mp v.2).choose_spec.2
    rw [← h]; exact (mem_map.mp v.2).choose.2
  have hmemΛ (v : Λ') : ⟨v.1, hmemU v⟩ ∈ Λ := by
    have h := (mem_map.mp v.2).choose_spec
    have heq : (⟨v.1, hmemU v⟩ : U) = (mem_map.mp v.2).choose := Subtype.ext h.2.symm
    exact heq ▸ h.1
  set τ' : Λ' → Fin q := fun v ↦ τ ⟨⟨v.1, hmemU v⟩, hmemΛ v⟩
  have hpin_pred (x : V → Fin q) :
      (∀ v : Λ, x v.1.1 = τ v) ↔ (∀ v : Λ', x v.1 = τ' v) := by
    constructor
    · intro h v; exact h ⟨⟨v.1, hmemU v⟩, hmemΛ v⟩
    · intro h v
      have hv' : v.1.1 ∈ Λ' := mem_map.mpr ⟨v.1, v.2, rfl⟩
      have hxv := h ⟨v.1.1, hv'⟩
      have hv_eq : τ' ⟨v.1.1, hv'⟩ = τ v := by dsimp only [τ']
      rw [← hv_eq]; exact hxv
  have hpin_eq : pinMass ν Λ τ = pinMass μ Λ' τ' := by
    rw [pinMass_def, sum_filter_marginalSpinDist, pinMass_def]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext x; simp only [mem_filter, mem_univ, true_and]; exact hpin_pred x
  have hmarg_eq (u : U) (c : Fin q) :
      singleSiteMarginal (condSpinDist ν Λ τ) u c =
        singleSiteMarginal (condSpinDist μ Λ' τ') u.1 c := by
    rw [singleSiteMarginal_def, singleSiteMarginal_def, sum_filter, sum_filter]
    have hL (σ : U → Fin q) :
        (if σ u = c then condSpinDist ν Λ τ σ else 0) =
          (if σ u = c ∧ ∀ v : Λ, σ v.1 = τ v then ν σ else 0) / pinMass μ Λ' τ' := by
      rw [condSpinDist_def]; dsimp only; rw [hpin_eq]
      by_cases h1 : σ u = c <;> by_cases h2 : ∀ v : Λ, σ v.1 = τ v
      · simp [h1, h2]
      · split_ifs <;> simp_all
      · simp [h1]
      · simp [h1]
    have hR (x : V → Fin q) :
        (if x u.1 = c then condSpinDist μ Λ' τ' x else 0) =
          (if x u.1 = c ∧ ∀ v : Λ', x v.1 = τ' v then μ x else 0) / pinMass μ Λ' τ' := by
      rw [condSpinDist_def]; dsimp only
      by_cases h1 : x u.1 = c <;> by_cases h2 : ∀ v : Λ', x v.1 = τ' v
      · simp [h1, h2]
      · split_ifs <;> simp_all
      · simp [h1]
      · simp [h1]
    simp_rw [hL, hR, ← sum_div]
    congr 1
    rw [← sum_filter (fun σ : U → Fin q ↦ σ u = c ∧ ∀ v : Λ, σ v.1 = τ v) ν,
      ← sum_filter (fun x : V → Fin q ↦ x u.1 = c ∧ ∀ v : Λ', x v.1 = τ' v) μ,
      sum_filter_marginalSpinDist]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext x; simp only [mem_filter, mem_univ, true_and]
    exact and_congr_right fun _ ↦ hpin_pred x
  have hpair_eq (u v : U) (i j : Fin q)
      (hi : 0 < singleSiteMarginal (condSpinDist ν Λ τ) u i) :
      singleSiteMarginal (condSpinDist (condSpinDist ν Λ τ) {u} (fun _ ↦ i)) v j =
        singleSiteMarginal (condSpinDist (condSpinDist μ Λ' τ') {u.1} (fun _ ↦ i))
          v.1 j := by
    have hi' : 0 < singleSiteMarginal (condSpinDist μ Λ' τ') u.1 i := hmarg_eq u i ▸ hi
    have h1 := mul_singleSiteMarginal_condSpinDist_singleton (condSpinDist ν Λ τ) u v i j hi
    have h2 :=
      mul_singleSiteMarginal_condSpinDist_singleton (condSpinDist μ Λ' τ') u.1 v.1 i j hi'
    refine mul_left_cancel₀ hi.ne' ?_
    rw [h1, hmarg_eq u i, h2]
    rw [sum_filter, sum_filter]
    have hL (σ : U → Fin q) :
        (if σ u = i ∧ σ v = j then condSpinDist ν Λ τ σ else 0) =
          (if σ u = i ∧ σ v = j ∧ ∀ w : Λ, σ w.1 = τ w then ν σ else 0) /
            pinMass μ Λ' τ' := by
      rw [condSpinDist_def]; dsimp only; rw [hpin_eq]
      split_ifs <;> simp_all
    have hR (x : V → Fin q) :
        (if x u.1 = i ∧ x v.1 = j then condSpinDist μ Λ' τ' x else 0) =
          (if x u.1 = i ∧ x v.1 = j ∧ ∀ w : Λ', x w.1 = τ' w then μ x else 0) /
            pinMass μ Λ' τ' := by
      rw [condSpinDist_def]; dsimp only
      split_ifs <;> simp_all
    simp_rw [hL, hR, ← sum_div]
    congr 1
    rw [← sum_filter (fun σ : U → Fin q ↦ σ u = i ∧ σ v = j ∧ ∀ w : Λ, σ w.1 = τ w) ν,
      ← sum_filter (fun x : V → Fin q ↦ x u.1 = i ∧ x v.1 = j ∧ ∀ w : Λ', x w.1 = τ' w) μ,
      sum_filter_marginalSpinDist]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext x; simp only [mem_filter, mem_univ, true_and]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ hpin_pred x
  let lift : ↥(activePairs ν Λ τ) → ↥(activePairs μ Λ' τ') := fun a ↦
    ⟨(a.1.1.1, a.1.2), mem_activePairs.mpr
      ⟨fun hmem ↦ by obtain ⟨u, huΛ, hu⟩ := mem_map.mp hmem
                     exact (mem_activePairs.mp a.2).1 (Subtype.ext hu ▸ huΛ),
       hmarg_eq a.1.1 a.1.2 ▸ (mem_activePairs.mp a.2).2⟩⟩
  have hlift_inj : Function.Injective lift := fun a b hab ↦
    Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun p : ↥(activePairs μ Λ' τ') ↦ p.1.1) hab))
      (congrArg (fun p : ↥(activePairs μ Λ' τ') ↦ p.1.2) hab))
  classical
  let w' : ↥(activePairs μ Λ' τ') → ℝ := fun p ↦
    if h : ∃ a : ↥(activePairs ν Λ τ), lift a = p then w h.choose else 0
  have hw'_lift (a : ↥(activePairs ν Λ τ)) : w' (lift a) = w a := by
    have hex : ∃ b : ↥(activePairs ν Λ τ), lift b = lift a := ⟨a, rfl⟩
    simp only [w', hex, ↓reduceDIte]; exact congrArg w (hlift_inj hex.choose_spec)
  have hw'_zero {p : ↥(activePairs μ Λ' τ')} (hp : p ∉ univ.image lift) : w' p = 0 := by
    have hnot : ¬ ∃ a, lift a = p := fun ⟨a, ha⟩ ↦ hp (mem_image.mpr ⟨a, mem_univ a, ha⟩)
    dsimp only [w']; split_ifs; rfl
  have hquad' := hsi Λ' τ' (hpin_eq ▸ hτ) w'
  have hdot_eq : dotProduct w' w' = dotProduct w w := by
    simp only [dotProduct]
    rw [← sum_subset (subset_univ (univ.image lift)) fun p _ hp ↦ by rw [hw'_zero hp, zero_mul],
      sum_image (fun a _ b _ hab ↦ hlift_inj hab)]
    exact sum_congr rfl fun a _ ↦ by rw [hw'_lift]
  have hbil_eq :
      dotProduct w' (Matrix.symmetrizedMarkov (influenceMatrix μ Λ' τ')
        (fun p ↦ singleSiteMarginal (condSpinDist μ Λ' τ') p.1.1 p.1.2) *ᵥ w') =
      dotProduct w (Matrix.symmetrizedMarkov (influenceMatrix ν Λ τ)
        (fun a ↦ singleSiteMarginal (condSpinDist ν Λ τ) a.1.1 a.1.2) *ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec, mul_sum]
    rw [← sum_subset (subset_univ (univ.image lift)) fun p _ hp ↦
      sum_eq_zero fun q _ ↦ by rw [hw'_zero hp, zero_mul]]
    rw [sum_image (fun a _ b _ hab ↦ hlift_inj hab)]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [← sum_subset (subset_univ (univ.image lift)) fun q _ hq ↦ by
      rw [hw'_zero hq, mul_zero, mul_zero]]
    rw [sum_image (fun x _ y _ hxy ↦ hlift_inj hxy)]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [hw'_lift a, hw'_lift b]; congr 1; congr 1
    simp only [Matrix.symmetrizedMarkov_apply, lift, hmarg_eq]; congr 1; congr 1
    simp only [influenceMatrix]
    by_cases huv : a.1.1 = b.1.1
    · simp [huv]
    · have huv' : a.1.1.1 ≠ b.1.1.1 := fun h ↦ huv (Subtype.ext h)
      simp only [huv, huv', ↓reduceIte]
      rw [hpair_eq a.1.1 b.1.1 a.1.2 b.1.2 (mem_activePairs.mp a.2).2, hmarg_eq]
  rw [hbil_eq, hdot_eq] at hquad'
  exact hquad'

end CouplingAndSpectral

end Papers.arxiv_2610_25391
