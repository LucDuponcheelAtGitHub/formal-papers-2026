module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sawyer Jack Robertson, "Mixing Times of
   Switch Chains via High-Dimensional Expansion", arXiv:2610.09506,
   https://arxiv.org/abs/2610.09506v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2610_09506.PairingEnergies

/-!
# Invalid Transpositions, Link Covariance Bound, and Deep Link Expansion

This module completes the deep link expansion theory of `v4.tex` (`arXiv:2610.09506`):

1. **Valid/invalid Laplacian decomposition ($\mathbf{L} = \mathbf{L}_1 + \mathbf{L}_2$) and
   invalid-transposition $\ell^2$ bound**:
   `validLap`, `invalidLap`, `l2Inner_validLap_le_validPairingsEnergy`, `invalidRemCount`
   ($N_\alpha^-$), `invalidAddCount` ($N_\alpha^+$), and `invalid_transpositions`.
2. **Link completion sum variance bound and deep link spectral expansion**:
   `link_covariance_bound`, `link_eigenvalue_switch_complex`, and
   `intro_link_eigenvalue_realization_complex`.

## Main declarations

- `Papers.arxiv_2610_09506.validLap`, `Papers.arxiv_2610_09506.invalidLap`,
  `Papers.arxiv_2610_09506.invalid_transpositions`.
- `Papers.arxiv_2610_09506.link_covariance_bound`,
  `Papers.arxiv_2610_09506.link_eigenvalue_switch_complex`,
  `Papers.arxiv_2610_09506.intro_link_eigenvalue_realization_complex`.

## Source correspondence

- `v4.tex` (`arXiv:2610.09506`):
  - `\label{lem:invalid-transpositions}`,
    `\label{eq:bad-introduction-count}`:
    `invalidLap`, `invalid_transpositions`.
  - `\label{lem:covariance}`, `\label{eq:covariance-bound}`:
    `link_covariance_bound`.
  - `\label{thm:link-eigenvalue-switch-complex}`,
    `\label{thm:intro-link-eigenvalue-realization-complex}`:
    `link_eigenvalue_switch_complex`, `intro_link_eigenvalue_realization_complex`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix
open Finset ProbabilityTheory

namespace Papers.arxiv_2610_09506

/-- Finite Cauchy--Schwarz inequality $(\sum_{i \in s} g(i))^2 \le |s| \sum_{i \in s} g(i)^2$. -/
theorem sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    (∑ i ∈ s, g i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (g i) ^ 2 := by
  by_cases h0 : s.card = 0
  · rw [card_eq_zero.mp h0]; simp
  · have hc_pos : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    set S := ∑ j ∈ s, g j
    have hnn : 0 ≤ ∑ i ∈ s, ((s.card : ℝ) * g i - S) ^ 2 :=
      sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp :
        ∑ i ∈ s, ((s.card : ℝ) * g i - S) ^ 2 =
          (s.card : ℝ) * ((s.card : ℝ) * (∑ i ∈ s, (g i) ^ 2) - S ^ 2) := by
      have hterm : ∀ i ∈ s,
          ((s.card : ℝ) * g i - S) ^ 2 =
            (s.card : ℝ) ^ 2 * (g i) ^ 2 - (2 * (s.card : ℝ) * S * g i - S ^ 2) :=
        fun _ _ ↦ by ring
      rw [sum_congr rfl hterm, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
        sum_const, nsmul_eq_mul]
      change (s.card : ℝ) ^ 2 * (∑ i ∈ s, g i ^ 2) -
          (2 * (s.card : ℝ) * S * S - (s.card : ℝ) * S ^ 2) = _
      ring
    rw [hexp] at hnn
    by_contra hlt
    have hneg : (s.card : ℝ) * ((s.card : ℝ) * (∑ i ∈ s, (g i) ^ 2) - S ^ 2) < 0 :=
      mul_neg_of_pos_of_neg hc_pos (by linarith)
    linarith

/-! ### 1. Valid/Invalid Laplacian Split and Invalid-Transposition Bound (Lemma 3.8) -/

section InvalidTranspositions
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Valid-neighbor part $\mathbf{L}_1$ of the transposition Laplacian on $\mathcal{Q}$:
$(\mathbf{L}_1 g)(X) = \frac{1}{2} \sum_{\alpha \in \binom{\mathcal{S}}{2}, \theta_\alpha X \in
\mathcal{Q}} (g(X) - g(\theta_\alpha X))$. -/
noncomputable def validLap {d : V → ℕ} {σ : Finset (Sym2 V)}
    (g : Pairing (Stub d σ) → ℝ) (X : ValidPairing d σ) : ℝ :=
  (1 / 2 : ℝ) *
    ∑ α ∈ univ.filter (fun α : Sym2 (Stub d σ) ↦
      ¬ α.IsDiag ∧ IsValidPairing d σ (X.1.transposeSym2 α)),
      (g X.1 - g (X.1.transposeSym2 α))

/-- Invalid-neighbor part $\mathbf{L}_2$ of the transposition Laplacian on $\mathcal{Q}$:
$(\mathbf{L}_2 g)(X) = \frac{1}{2} \sum_{\alpha \in \binom{\mathcal{S}}{2}, \theta_\alpha X \notin
\mathcal{Q}} (g(X) - g(\theta_\alpha X))$. -/
noncomputable def invalidLap {d : V → ℕ} {σ : Finset (Sym2 V)}
    (g : Pairing (Stub d σ) → ℝ) (X : ValidPairing d σ) : ℝ :=
  (1 / 2 : ℝ) *
    ∑ α ∈ univ.filter (fun α : Sym2 (Stub d σ) ↦
      ¬ α.IsDiag ∧ ¬ IsValidPairing d σ (X.1.transposeSym2 α)),
      (g X.1 - g (X.1.transposeSym2 α))

theorem pairingLap_eq_validLap_add_invalidLap {d : V → ℕ} {σ : Finset (Sym2 V)}
    (g : Pairing (Stub d σ) → ℝ) (X : ValidPairing d σ) :
    pairingLap g X.1 = validLap g X + invalidLap g X := by
  rw [pairingLap_eq_half_sum_sym2]
  unfold validLap invalidLap
  rw [← mul_add]
  congr 1
  have hdisj : Disjoint
      (univ.filter (fun α : Sym2 (Stub d σ) ↦
        ¬ α.IsDiag ∧ IsValidPairing d σ (X.1.transposeSym2 α)))
      (univ.filter (fun α : Sym2 (Stub d σ) ↦
        ¬ α.IsDiag ∧ ¬ IsValidPairing d σ (X.1.transposeSym2 α))) :=
    disjoint_left.mpr fun α h1 h2 ↦ (mem_filter.mp h2).2.2 (mem_filter.mp h1).2.2
  have hunion :
      (univ.filter (fun α : Sym2 (Stub d σ) ↦
        ¬ α.IsDiag ∧ IsValidPairing d σ (X.1.transposeSym2 α))) ∪
      (univ.filter (fun α : Sym2 (Stub d σ) ↦
        ¬ α.IsDiag ∧ ¬ IsValidPairing d σ (X.1.transposeSym2 α))) =
      univ.filter (fun α : Sym2 (Stub d σ) ↦ ¬ α.IsDiag) := by
    ext α; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
  rw [← sum_union hdisj, hunion]

/-- Quadratic-form relaxation $\langle g, \mathbf{L}_1 g \rangle_{\pi_{\mathcal{Q}}} \le
\mathcal{E}_{\mathrm{good}}(g, g)$. -/
theorem l2Inner_validLap_le_validPairingsEnergy {d : V → ℕ} {σ : Finset (Sym2 V)}
    (g : Pairing (Stub d σ) → ℝ) :
    l2Inner (validPairingProb d σ) (fun X ↦ g X.1) (validLap g) ≤
      validPairingsEnergy g := by
  rw [l2Inner_def, validPairingsEnergy_def]
  unfold validLap
  rw [probExpect_def]
  let Snd := univ.filter (fun α : Sym2 (Stub d σ) ↦ ¬ α.IsDiag)
  have hlhs :
      (∑ X : ValidPairing d σ,
        validPairingProb d σ X *
          (g X.1 * ((1 / 2 : ℝ) *
            ∑ α ∈ univ.filter (fun α : Sym2 (Stub d σ) ↦
              ¬ α.IsDiag ∧ IsValidPairing d σ (X.1.transposeSym2 α)),
              (g X.1 - g (X.1.transposeSym2 α))))) =
        (1 / 2 : ℝ) * ∑ α ∈ Snd,
          ∑ X ∈ univ.filter (fun X : ValidPairing d σ ↦
            IsValidPairing d σ (X.1.transposeSym2 α)),
            validPairingProb d σ X * (g X.1 * (g X.1 - g (X.1.transposeSym2 α))) := by
    simp only [mul_sum, ← mul_assoc]
    calc _ = ∑ X : ValidPairing d σ, ∑ α ∈ Snd,
          if IsValidPairing d σ (X.1.transposeSym2 α) then
            (1 / 2 : ℝ) * validPairingProb d σ X *
              (g X.1 * (g X.1 - g (X.1.transposeSym2 α)))
          else 0 := by
          refine sum_congr rfl fun X _ ↦ ?_
          rw [← sum_filter, filter_filter]
          exact sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun α _ ↦ ?_
          rw [← sum_filter]
          exact sum_congr rfl fun _ _ ↦ by ring
  have hrhs :
      (1 / 4 : ℝ) *
        (∑ X : ValidPairing d σ, validPairingProb d σ X *
          ∑ α ∈ Snd, (g (X.1.transposeSym2 α) - g X.1) ^ 2) =
        (1 / 4 : ℝ) * ∑ α ∈ Snd,
          ∑ X : ValidPairing d σ,
            validPairingProb d σ X * (g (X.1.transposeSym2 α) - g X.1) ^ 2 := by
    congr 1; simp only [mul_sum]; exact sum_comm
  rw [hlhs, hrhs]
  rw [show (1 / 2 : ℝ) * ∑ α ∈ Snd, _ = ∑ α ∈ Snd, (1 / 2 : ℝ) * _ from mul_sum _ _ _,
    show (1 / 4 : ℝ) * ∑ α ∈ Snd, _ = ∑ α ∈ Snd, (1 / 4 : ℝ) * _ from mul_sum _ _ _]
  refine sum_le_sum fun α _ ↦ ?_
  let Sα := univ.filter (fun X : ValidPairing d σ ↦ IsValidPairing d σ (X.1.transposeSym2 α))
  -- Involution X ↦ X.1.transposeSym2 α on Sα
  have hbij :
      ∑ X ∈ Sα, validPairingProb d σ X * (g X.1 * (g X.1 - g (X.1.transposeSym2 α))) =
        ∑ X ∈ Sα, validPairingProb d σ X *
          (g (X.1.transposeSym2 α) * (g (X.1.transposeSym2 α) - g X.1)) := by
    simp only [validPairingProb_apply]
    refine sum_bij
      (fun X hX ↦ (⟨X.1.transposeSym2 α, (mem_filter.mp hX).2⟩ : ValidPairing d σ))
      ?_ ?_ ?_ ?_
    · intro X _; exact mem_filter.mpr ⟨mem_univ _, by rw [X.1.transposeSym2_involutive]; exact X.2⟩
    · intro X₁ _ X₂ _ heq
      apply Subtype.ext
      have := congrArg (fun Y : ValidPairing d σ ↦ Y.1.transposeSym2 α) heq
      simpa using this
    · intro Y hY
      refine ⟨⟨Y.1.transposeSym2 α, (mem_filter.mp hY).2⟩,
        mem_filter.mpr ⟨mem_univ _, by rw [Y.1.transposeSym2_involutive]; exact Y.2⟩,
        Subtype.ext (Y.1.transposeSym2_involutive α)⟩
    · intro X _; rw [X.1.transposeSym2_involutive α]
  have hsym :
      (1 / 2 : ℝ) * ∑ X ∈ Sα,
        validPairingProb d σ X * (g X.1 * (g X.1 - g (X.1.transposeSym2 α))) =
        (1 / 4 : ℝ) * ∑ X ∈ Sα,
          validPairingProb d σ X * (g (X.1.transposeSym2 α) - g X.1) ^ 2 := by
    have hhalf : ∀ s : ℝ, (1 / 2 : ℝ) * s = (1 / 4 : ℝ) * (s + s) := fun s ↦ by ring
    rw [hhalf]
    conv_lhs => arg 2; arg 2; rw [hbij]
    rw [← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun X _ ↦ by ring
  rw [hsym]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact sum_le_univ_sum_of_nonneg fun X ↦
    mul_nonneg (by rw [validPairingProb_apply]; positivity) (sq_nonneg _)

/-- For fixed $X \in \mathcal{Q}$ and stub $\vec{v}$, at most $4 \Delta^2$ stubs $\vec{u} \ne
\vec{v}$ yield an invalid transposition $\theta_{\vec{v}, \vec{u}} X \notin \mathcal{Q}$. -/
theorem card_invalid_stubs_from_le {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k : ℕ} (hk : k ≤ edgeCount d) (hΔ : 1 ≤ maxDegree d)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    (X : ValidPairing d σ) (pv : Stub d σ) :
    (univ.filter (fun pu : Stub d σ ↦
      pv ≠ pu ∧ ¬ IsValidPairing d σ (X.1.transpose pv pu))).card ≤
      4 * maxDegree d ^ 2 := by
  set pz := X.1.partner pv
  have hreal := isRealizationEdgeSet_union_projPairing hd hk hσ X
  let Bad₁ := univ.filter (fun pu : Stub d σ ↦
    pu.1 = pz.1 ∨ s(pz.1, pu.1) ∈ σ ∪ projPairing X.1)
  let Bad₂ := univ.filter (fun pu : Stub d σ ↦
    (X.1.partner pu).1 = pv.1 ∨ s(pv.1, (X.1.partner pu).1) ∈ σ ∪ projPairing X.1)
  have hBad₁_le : Bad₁.card ≤ 2 * maxDegree d ^ 2 :=
    (card_stubs_closed_neighborhood_le hreal pz.1).trans (by nlinarith)
  have hBad₂_eq : Bad₂.card =
      (univ.filter (fun pw : Stub d σ ↦
        pw.1 = pv.1 ∨ s(pv.1, pw.1) ∈ σ ∪ projPairing X.1)).card := by
    refine card_bij (fun pu _ ↦ X.1.partner pu)
      (fun pu hpu ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hpu).2⟩)
      (fun _ _ _ _ h ↦ X.1.partner_bijective.injective h)
      (fun pw hpw ↦ ⟨X.1.partner pw, mem_filter.mpr ⟨mem_univ _, by
        rw [X.1.partner_partner]; exact (mem_filter.mp hpw).2⟩, X.1.partner_partner pw⟩)
  have hBad₂_le : Bad₂.card ≤ 2 * maxDegree d ^ 2 :=
    hBad₂_eq ▸ (card_stubs_closed_neighborhood_le hreal pv.1).trans (by nlinarith)
  have hsub :
      univ.filter (fun pu : Stub d σ ↦
        pv ≠ pu ∧ ¬ IsValidPairing d σ (X.1.transpose pv pu)) ⊆ Bad₁ ∪ Bad₂ := by
    intro pu hpu
    obtain ⟨_, hpvu, hinv⟩ := mem_filter.mp hpu
    have hpuz : pu ≠ pz := fun h ↦ by
      subst h
      have hmem : s(pv, pz) ∈ X.1.pairs := (X.1.mem_pairs_iff pv pz).mpr rfl
      rw [X.1.transpose_eq_self_of_mem hmem] at hinv
      exact hinv X.2
    by_contra hnot
    have hnot1 : pu ∉ Bad₁ := fun h ↦ hnot (mem_union_left _ h)
    have hnot2 : pu ∉ Bad₂ := fun h ↦ hnot (mem_union_right _ h)
    simp only [Bad₁, mem_filter, mem_univ, true_and, not_or] at hnot1
    simp only [Bad₂, mem_filter, mem_univ, true_and, not_or] at hnot2
    exact hinv (isValidPairing_transpose_of_avoid X.2 (X.1.partner_partner pv)
      hpuz hpvu.symm hnot1 hnot2)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))

/-- For every valid pairing $X \in \mathcal{Q}$, at most $8 k \Delta^2$ unordered stub pairs yield
an invalid transposition. -/
theorem card_invalid_transpositions_le {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k : ℕ} (hk : k ≤ edgeCount d) (hΔ : 1 ≤ maxDegree d)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    (X : ValidPairing d σ) :
    (univ.filter (fun α : Sym2 (Stub d σ) ↦
      ¬ α.IsDiag ∧ ¬ IsValidPairing d σ (X.1.transposeSym2 α))).card ≤
      8 * k * maxDegree d ^ 2 := by
  let BadOrd := univ.sigma (fun pv : Stub d σ ↦
    univ.filter (fun pu : Stub d σ ↦
      pv ≠ pu ∧ ¬ IsValidPairing d σ (X.1.transpose pv pu)))
  have hcov :
      univ.filter (fun α : Sym2 (Stub d σ) ↦
        ¬ α.IsDiag ∧ ¬ IsValidPairing d σ (X.1.transposeSym2 α)) ⊆
        BadOrd.image (fun vu ↦ s(vu.1, vu.2)) := by
    intro α hα
    obtain ⟨_, hnd, hinv⟩ := mem_filter.mp hα
    induction α using Sym2.ind with
    | _ pv pu =>
      rw [Pairing.transposeSym2_mk] at hinv
      have hpvu : pv ≠ pu := Sym2.mk_isDiag_iff.not.mp hnd
      exact mem_image.mpr ⟨⟨pv, pu⟩,
        mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hpvu, hinv⟩⟩, rfl⟩
  calc _ ≤ (BadOrd.image (fun vu ↦ s(vu.1, vu.2))).card := card_le_card hcov
    _ ≤ BadOrd.card := card_image_le
    _ = ∑ pv : Stub d σ,
          (univ.filter (fun pu : Stub d σ ↦
            pv ≠ pu ∧ ¬ IsValidPairing d σ (X.1.transpose pv pu))).card := card_sigma _ _
    _ ≤ ∑ _pv : Stub d σ, (4 * maxDegree d ^ 2) :=
        sum_le_sum fun pv _ ↦ card_invalid_stubs_from_le hd hk hΔ hσ X pv
    _ = (2 * k) * (4 * maxDegree d ^ 2) := by
        rw [sum_const, card_univ, card_stub hd hk hσ, smul_eq_mul]
    _ = 8 * k * maxDegree d ^ 2 := by ring

/-- Count $N_\alpha^-(X)$ of invalid transpositions from $X$ removing $\alpha$. -/
def invalidRemCount (d : V → ℕ) (σ : Finset (Sym2 V))
    (α : Sym2 (Stub d σ)) (X : ValidPairing d σ) : ℕ :=
  (univ.filter (fun β : Sym2 (Stub d σ) ↦
    ¬ β.IsDiag ∧ ¬ IsValidPairing d σ (X.1.transposeSym2 β) ∧
      α ∈ X.1.pairs \ (X.1.transposeSym2 β).pairs)).card

/-- Count $N_\alpha^+(X)$ of invalid transpositions from $X$ introducing $\alpha$. -/
def invalidAddCount (d : V → ℕ) (σ : Finset (Sym2 V))
    (α : Sym2 (Stub d σ)) (X : ValidPairing d σ) : ℕ :=
  (univ.filter (fun β : Sym2 (Stub d σ) ↦
    ¬ β.IsDiag ∧ ¬ IsValidPairing d σ (X.1.transposeSym2 β) ∧
      α ∈ (X.1.transposeSym2 β).pairs \ X.1.pairs)).card

/-- Pointwise bound $N_\alpha^-(X) \le 8 \Delta^2 \mathbf{1}_{\alpha \in X}$. -/
theorem invalidRemCount_le {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k : ℕ} (hk : k ≤ edgeCount d) (hΔ : 1 ≤ maxDegree d)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    (α : Sym2 (Stub d σ)) (X : ValidPairing d σ) :
    invalidRemCount d σ α X ≤
      8 * maxDegree d ^ 2 * (if α ∈ X.1.pairs then 1 else 0) := by
  by_cases hαX : α ∈ X.1.pairs
  · simp only [hαX, ↓reduceIte, mul_one]
    induction α using Sym2.ind with
    | _ pv pu =>
      let Bv := (univ.filter (fun q : Stub d σ ↦
        pv ≠ q ∧ ¬ IsValidPairing d σ (X.1.transpose pv q))).image (fun q ↦ s(pv, q))
      let Bu := (univ.filter (fun q : Stub d σ ↦
        pu ≠ q ∧ ¬ IsValidPairing d σ (X.1.transpose pu q))).image (fun q ↦ s(pu, q))
      have hsub :
          univ.filter (fun β : Sym2 (Stub d σ) ↦
            ¬ β.IsDiag ∧ ¬ IsValidPairing d σ (X.1.transposeSym2 β) ∧
              s(pv, pu) ∈ X.1.pairs \ (X.1.transposeSym2 β).pairs) ⊆ Bv ∪ Bu := by
        intro β hβ
        obtain ⟨_, hnd, hinv, hrem⟩ := mem_filter.mp hβ
        induction β using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hnd
          simp only [Pairing.transposeSym2_mk] at hinv hrem
          have hnot_ab : s(a, b) ∉ X.1.pairs := fun hm ↦ by
            rw [X.1.transpose_eq_self_of_mem hm, sdiff_self] at hrem
            exact notMem_empty _ hrem
          obtain ⟨_, hrem_eq, _⟩ := X.1.transpose_pairs_of_notMem hab hnot_ab
          rw [hrem_eq] at hrem
          rcases mem_insert.mp hrem with h1 | h2
          · rcases Sym2.eq_iff.mp h1 with ⟨rfl, _⟩ | ⟨_, rfl⟩
            · exact mem_union_left _ (mem_image.mpr ⟨b,
                mem_filter.mpr ⟨mem_univ _, hab, hinv⟩, rfl⟩)
            · exact mem_union_right _ (mem_image.mpr ⟨b,
                mem_filter.mpr ⟨mem_univ _, hab, hinv⟩, rfl⟩)
          · rcases Sym2.eq_iff.mp (mem_singleton.mp h2) with ⟨rfl, _⟩ | ⟨_, rfl⟩
            · exact mem_union_left _ (mem_image.mpr ⟨a, mem_filter.mpr
                ⟨mem_univ _, hab.symm, X.1.transpose_comm pv a ▸ hinv⟩, Sym2.eq_swap⟩)
            · exact mem_union_right _ (mem_image.mpr ⟨a, mem_filter.mpr
                ⟨mem_univ _, hab.symm, X.1.transpose_comm pu a ▸ hinv⟩, Sym2.eq_swap⟩)
      unfold invalidRemCount
      calc _ ≤ (Bv ∪ Bu).card := card_le_card hsub
        _ ≤ Bv.card + Bu.card := card_union_le _ _
        _ ≤ 4 * maxDegree d ^ 2 + 4 * maxDegree d ^ 2 :=
            Nat.add_le_add
              (card_image_le.trans (card_invalid_stubs_from_le hd hk hΔ hσ X pv))
              (card_image_le.trans (card_invalid_stubs_from_le hd hk hΔ hσ X pu))
        _ = 8 * maxDegree d ^ 2 := by omega
  · simp only [hαX, ↓reduceIte, mul_zero, Nat.le_zero]
    unfold invalidRemCount
    rw [card_eq_zero, filter_eq_empty_iff]
    intro β _ ⟨_, _, hrem⟩
    exact hαX (mem_sdiff.mp hrem).1

private lemma invalidAdd_mem_and_transpose_eq {d : V → ℕ} {σ : Finset (Sym2 V)}
    {pv pu : Stub d σ} (hpvu : pv ≠ pu) (X : ValidPairing d σ)
    {β : Sym2 (Stub d σ)} (hnd : ¬ β.IsDiag)
    (hadd : s(pv, pu) ∈ (X.1.transposeSym2 β).pairs \ X.1.pairs) :
    β ∈ ({s(pv, X.1.partner pu), s(pu, X.1.partner pv)} : Finset (Sym2 (Stub d σ))) ∧
      X.1.transposeSym2 β = X.1.transpose pv (X.1.partner pu) := by
  set pz := X.1.partner pv
  set pw := X.1.partner pu
  have hnot_vu : s(pv, pu) ∉ X.1.pairs := (mem_sdiff.mp hadd).2
  have hvw_ne : pv ≠ pw := fun h ↦ hnot_vu ((X.1.mem_pairs_iff pv pu).mpr
    (by
      have hp := X.1.partner_partner pu
      rw [show X.1.partner pu = pw from rfl, ← h] at hp
      exact hp))
  have hnot_vw : s(pv, pw) ∉ X.1.pairs := by
    rw [Pairing.mem_pairs_iff]; intro h; exact hpvu (X.1.partner_bijective.injective (by rw [h]))
  induction β using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hnd
    have hadd' := hadd
    rw [Pairing.transposeSym2_mk] at hadd'
    have hnot_ab : s(a, b) ∉ X.1.pairs := fun hm ↦ by
      rw [X.1.transpose_eq_self_of_mem hm, sdiff_self] at hadd'
      exact notMem_empty _ hadd'
    obtain ⟨hnew_eq, _, _⟩ := X.1.transpose_pairs_of_notMem hab hnot_ab
    rw [hnew_eq] at hadd'
    have hcases : s(a, b) = s(pv, pw) ∨ s(a, b) = s(pu, pz) := by
      rcases mem_insert.mp hadd' with h1 | h2
      · rcases Sym2.eq_iff.mp h1 with ⟨hva, hub⟩ | ⟨hvb, hua⟩
        · exact Or.inl (by rw [← hva, ← X.1.partner_partner b, ← hub])
        · exact Or.inr (by rw [← hua, ← X.1.partner_partner b, ← hvb])
      · rcases Sym2.eq_iff.mp (mem_singleton.mp h2) with ⟨hvb, hua⟩ | ⟨hva, hub⟩
        · exact Or.inl (by rw [← hvb, ← X.1.partner_partner a, ← hua, Sym2.eq_swap])
        · exact Or.inr (by rw [← hub, ← X.1.partner_partner a, ← hva, Sym2.eq_swap])
    refine ⟨?_, ?_⟩
    · simp only [mem_insert, mem_singleton]; exact hcases
    · rcases hcases with heq | heq
      · rw [heq, Pairing.transposeSym2_mk]
      · rw [heq, Pairing.transposeSym2_mk]
        apply Pairing.pairs_injective
        obtain ⟨_, _, hpairs_vw⟩ := X.1.transpose_pairs_of_notMem hvw_ne hnot_vw
        have hp_pw : X.1.partner pw = pu := X.1.partner_partner pu
        rw [hp_pw] at hpairs_vw
        have huz_ne : pu ≠ pz := fun h ↦ hnot_vu ((X.1.mem_pairs_iff pv pu).mpr h.symm)
        have hnot_uz : s(pu, pz) ∉ X.1.pairs := by
          rw [Pairing.mem_pairs_iff]
          intro h; exact hpvu (X.1.partner_bijective.injective (h.symm.trans rfl))
        obtain ⟨_, _, hpairs_uz⟩ := X.1.transpose_pairs_of_notMem huz_ne hnot_uz
        have hp_pz : X.1.partner pz = pv := X.1.partner_partner pv
        rw [hp_pz] at hpairs_uz
        rw [hpairs_uz, hpairs_vw]
        change X.1.pairs \ {s(pu, pw), s(pz, pv)} ∪ {s(pu, pv), s(pz, pw)} =
          X.1.pairs \ {s(pv, pz), s(pw, pu)} ∪ {s(pv, pu), s(pw, pz)}
        rw [Sym2.eq_swap (a := pu) (b := pw), Sym2.eq_swap (a := pz) (b := pv),
          Sym2.eq_swap (a := pu) (b := pv), Sym2.eq_swap (a := pz) (b := pw)]
        congr 1; ext γ; simp [or_comm]

private lemma invalidAdd_partner_bad {d : V → ℕ} {σ : Finset (Sym2 V)}
    {pv pu : Stub d σ} (hpvu : pv ≠ pu) (hvu_ne : pv.1 ≠ pu.1)
    (hvu_not_σ : s(pv.1, pu.1) ∉ σ)
    {X : ValidPairing d σ} (hpos : 0 < invalidAddCount d σ s(pv, pu) X)
    (hnot_proj : s(pv.1, pu.1) ∉ projPairing X.1) :
    (X.1.partner pv).1 = (X.1.partner pu).1 ∨
      s((X.1.partner pv).1, (X.1.partner pu).1) ∈ σ ∪ projPairing X.1 := by
  set pz := X.1.partner pv
  set pw := X.1.partner pu
  obtain ⟨β, hβ⟩ := card_pos.mp hpos
  obtain ⟨_, hnd, hinv, hadd⟩ := mem_filter.mp hβ
  have hnot_vu : s(pv, pu) ∉ X.1.pairs := (mem_sdiff.mp hadd).2
  have hvw_ne : pv ≠ pw := fun h ↦ hnot_vu ((X.1.mem_pairs_iff pv pu).mpr
    (by
      have hp : X.1.partner pw = pu := X.1.partner_partner pu
      rwa [← h] at hp))
  have hnot_vw : s(pv, pw) ∉ X.1.pairs := by
    rw [Pairing.mem_pairs_iff]; intro h; exact hpvu (X.1.partner_bijective.injective (by rw [h]))
  rw [(invalidAdd_mem_and_transpose_eq hpvu X hnd hadd).2] at hinv
  by_contra hgood
  simp only [not_or] at hgood
  apply hinv
  have hX' := isValidPairing_def d σ X.1 ▸ X.2
  obtain ⟨_, _, hpairs_vw⟩ := X.1.transpose_pairs_of_notMem hvw_ne hnot_vw
  have hp_pw : X.1.partner pw = pu := X.1.partner_partner pu
  rw [hp_pw] at hpairs_vw
  have he_ne : s(pv.1, pu.1) ≠ s(pw.1, pz.1) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨hvw1, _⟩ | ⟨hvz1, _⟩
    · exact hnot_proj ((mem_projPairing_iff X.1 _).mpr ⟨pu, by rw [← hvw1, Sym2.eq_swap]⟩)
    · exact hX'.1 pv hvz1
  rw [isValidPairing_def]
  have hmem_tr : ∀ p : Stub d σ,
      s(p, (X.1.transpose pv pw).partner p) ∈ (X.1.transpose pv pw).pairs :=
    fun p ↦ ((X.1.transpose pv pw).mem_pairs_iff p _).mpr rfl
  refine ⟨fun p ↦ ?_, fun p ↦ ?_, fun p q heq ↦ ?_⟩
  · have hm := hpairs_vw ▸ hmem_tr p
    rcases mem_union.mp hm with hold | hnew
    · rw [← (X.1.mem_pairs_iff p _).mp (mem_sdiff.mp hold).1]; exact hX'.1 p
    · rcases mem_insert.mp hnew with h1 | h2
      · rcases Sym2.eq_iff.mp h1 with ⟨rfl, hq⟩ | ⟨rfl, hq⟩ <;> rw [hq]
        · exact hvu_ne
        · exact hvu_ne.symm
      · rcases Sym2.eq_iff.mp (mem_singleton.mp h2) with ⟨rfl, hq⟩ | ⟨rfl, hq⟩ <;> rw [hq]
        · exact Ne.symm hgood.1
        · exact hgood.1
  · have hm := hpairs_vw ▸ hmem_tr p
    rcases mem_union.mp hm with hold | hnew
    · rw [← (X.1.mem_pairs_iff p _).mp (mem_sdiff.mp hold).1]; exact hX'.2.1 p
    · rcases mem_insert.mp hnew with h1 | h2
      · have he : s(p.1, ((X.1.transpose pv pw).partner p).1) = s(pv.1, pu.1) := by
          simpa [Sym2.map_mk] using congrArg (Sym2.map Sigma.fst) h1
        rw [he]; exact hvu_not_σ
      · have he : s(p.1, ((X.1.transpose pv pw).partner p).1) = s(pz.1, pw.1) := by
          have := congrArg (Sym2.map Sigma.fst) (mem_singleton.mp h2)
          simpa [Sym2.map_mk, Sym2.eq_swap] using this
        rw [he]; exact fun hc ↦ hgood.2 (mem_union_left _ hc)
  · have hmap_not_X :
        ∀ γ ∈ ({s(pv, pu), s(pw, pz)} : Finset (Sym2 (Stub d σ))),
          Sym2.map Sigma.fst γ ∉ projPairing X.1 := by
      intro γ hγ
      rcases mem_insert.mp hγ with rfl | h2
      · simp only [Sym2.map_mk]; exact hnot_proj
      · rw [mem_singleton.mp h2]; simp only [Sym2.map_mk, Sym2.eq_swap (a := pw.1)]
        exact fun hc ↦ hgood.2 (mem_union_right _ hc)
    have hinj_tr : ∀ γ₁ ∈ (X.1.transpose pv pw).pairs, ∀ γ₂ ∈ (X.1.transpose pv pw).pairs,
        Sym2.map Sigma.fst γ₁ = Sym2.map Sigma.fst γ₂ → γ₁ = γ₂ := by
      intro γ₁ hγ₁ γ₂ hγ₂ hmap
      rw [hpairs_vw] at hγ₁ hγ₂
      rcases mem_union.mp hγ₁ with h1a | h1b <;> rcases mem_union.mp hγ₂ with h2a | h2b
      · exact injOn_projPairing X.2 (mem_sdiff.mp h1a).1 (mem_sdiff.mp h2a).1 hmap
      · exfalso
        exact hmap_not_X γ₂ h2b (hmap ▸ mem_projPairing_of_mem_pairs (mem_sdiff.mp h1a).1)
      · exfalso
        exact hmap_not_X γ₁ h1b (hmap.symm ▸ mem_projPairing_of_mem_pairs (mem_sdiff.mp h2a).1)
      · rcases mem_insert.mp h1b with rfl | h1s <;> rcases mem_insert.mp h2b with rfl | h2s
        · rfl
        · rw [mem_singleton.mp h2s] at hmap; simp only [Sym2.map_mk] at hmap
          exact absurd hmap he_ne
        · rw [mem_singleton.mp h1s] at hmap; simp only [Sym2.map_mk] at hmap
          exact absurd hmap.symm he_ne
        · rw [mem_singleton.mp h1s, mem_singleton.mp h2s]
    have hpair_eq := hinj_tr _ (hmem_tr p) _ (hmem_tr q)
      (by simpa [Sym2.map_mk] using heq)
    rcases Sym2.eq_iff.mp hpair_eq with ⟨rfl, _⟩ | ⟨_, h2⟩
    · exact Or.inl rfl
    · exact Or.inr h2.symm

/-- Expectation bound $\mathbb{E}_{X \sim \pi_{\mathcal{Q}}}[N_\alpha^+(X)] \le 16 \Delta^2
p_\alpha$ whenever $\alpha = \{\vec{v}, \vec{u}\}$ projects to a link $1$-face
(`\label{eq:bad-introduction-count}`, `v4.tex:888-955`). -/
theorem expect_invalidAddCount_le {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k : ℕ} (hk : k ≤ edgeCount d) (hkΔ : 10 * maxDegree d ^ 2 ≤ k)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    {pv pu : Stub d σ}
    (hlink1 : ({s(pv.1, pu.1)} : Finset (Sym2 V)) ∈ ((switchComplex d).link σ).level 1) :
    probExpect (validPairingProb d σ) (fun X ↦ (invalidAddCount d σ s(pv, pu) X : ℝ)) ≤
      16 * (maxDegree d : ℝ) ^ 2 * validMarginal d σ s(pv, pu) := by
  have _ : Nonempty (ValidPairing d σ) := validPairing_nonempty hd hk hσ
  have hΔ : 1 ≤ maxDegree d :=
    Nat.succ_le_of_lt (lt_of_lt_of_le pv.2.pos (resDeg_le_maxDegree d σ pv.1))
  have hΔ2 : 1 ≤ maxDegree d ^ 2 := by nlinarith
  have hσX := ((switchComplex d).mem_level_iff _ σ).mp hσ |>.1
  obtain ⟨hdisj_vu_σ, hunion_vu, _⟩ :=
    (SimplicialComplex.mem_link_level_iff hσX 1 {s(pv.1, pu.1)}).mp hlink1
  have hvu_not_σ : s(pv.1, pu.1) ∉ σ :=
    disjoint_right.mp hdisj_vu_σ (mem_singleton_self _)
  have hvu_ne : pv.1 ≠ pu.1 := by
    obtain ⟨τ, hτ, hsub⟩ := (mem_switchComplex_iff hd _).mp hunion_vu
    have hnd := (isLooplessEdgeSet_def τ ▸ (isRealizationEdgeSet_def d τ ▸ hτ).1)
      s(pv.1, pu.1) (hsub (mem_union_right _ (mem_singleton_self _)))
    rwa [Sym2.mk_isDiag_iff] at hnd
  have hpvu : pv ≠ pu := fun h ↦ hvu_ne (congrArg Sigma.fst h)
  let C₁ := univ.filter (fun X : ValidPairing d σ ↦ s(pv.1, pu.1) ∈ projPairing X.1)
  let A₂ := univ.filter (fun X : ValidPairing d σ ↦
    0 < invalidAddCount d σ s(pv, pu) X ∧ s(pv.1, pu.1) ∉ projPairing X.1)
  have hN_le : ∀ X : ValidPairing d σ,
      invalidAddCount d σ s(pv, pu) X ≤
        2 * ((if X ∈ C₁ then 1 else 0) + (if X ∈ A₂ then 1 else 0)) := fun X ↦ by
    by_cases hpos : 0 < invalidAddCount d σ s(pv, pu) X
    · have hle2 : invalidAddCount d σ s(pv, pu) X ≤ 2 := by
        have hsub :
            univ.filter (fun β : Sym2 (Stub d σ) ↦
              ¬ β.IsDiag ∧ ¬ IsValidPairing d σ (X.1.transposeSym2 β) ∧
                s(pv, pu) ∈ (X.1.transposeSym2 β).pairs \ X.1.pairs) ⊆
              {s(pv, X.1.partner pu), s(pu, X.1.partner pv)} :=
          fun β hβ ↦ (invalidAdd_mem_and_transpose_eq hpvu X
            (mem_filter.mp hβ).2.1 (mem_filter.mp hβ).2.2.2).1
        exact (card_le_card hsub).trans (card_insert_le _ _)
      by_cases hproj : s(pv.1, pu.1) ∈ projPairing X.1
      · have hX1 : X ∈ C₁ := mem_filter.mpr ⟨mem_univ _, hproj⟩
        simp only [hX1, ↓reduceIte]; omega
      · have hX2 : X ∈ A₂ := mem_filter.mpr ⟨mem_univ _, hpos, hproj⟩
        simp only [hX2, ↓reduceIte]; omega
    · rw [Nat.eq_zero_of_not_pos hpos]; exact Nat.zero_le _
  let B' := univ.filter (fun Y : ValidPairing d σ ↦ s(pv, pu) ∈ Y.1.pairs)
  have hQ_pos : 0 < (Fintype.card (ValidPairing d σ) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hk_pos : 0 < (k : ℝ) := by
    have : 10 ≤ k := by omega
    positivity
  have hC₁_bound :
      ((C₁.card : ℝ) / (Fintype.card (ValidPairing d σ) : ℝ)) ≤
        4 * (maxDegree d : ℝ) ^ 2 * validMarginal d σ s(pv, pu) := by
    have hk_le_2k : k ≤ 2 * k - 2 - 4 * maxDegree d ^ 2 := by omega
    have h1 := (Nat.mul_le_mul_right _ hk_le_2k).trans
      (card_projPairing_mem_le hd hk hΔ hσ hvu_ne)
    have h1_r : (k : ℝ) * (C₁.card : ℝ) ≤
        (maxDegree d : ℝ) ^ 2 * (Fintype.card (ValidPairing d σ) : ℝ) := by exact_mod_cast h1
    have hdiv : (C₁.card : ℝ) / (Fintype.card (ValidPairing d σ) : ℝ) ≤
        (maxDegree d : ℝ) ^ 2 / (k : ℝ) := by
      rw [div_le_div_iff₀ hQ_pos hk_pos]; linarith
    have hp_low := (single_pair_marginals_simplified hd hk hkΔ hσ hlink1).1
    calc (C₁.card : ℝ) / (Fintype.card (ValidPairing d σ) : ℝ)
        ≤ (maxDegree d : ℝ) ^ 2 / (k : ℝ) := hdiv
      _ = 4 * (maxDegree d : ℝ) ^ 2 * (1 / (4 * (k : ℝ))) := by ring
      _ ≤ 4 * (maxDegree d : ℝ) ^ 2 * validMarginal d σ s(pv, pu) :=
          mul_le_mul_of_nonneg_left hp_low (by positivity)
  let Left := A₂.sigma (goodSwapStubs d σ pv pu)
  have hLeft_ge : k * A₂.card ≤ Left.card := by
    rw [card_sigma, mul_comm]
    refine card_nsmul_le_sum A₂ _ _ fun X hX ↦ ?_
    have hnot_proj := (mem_filter.mp hX).2.2
    have hnot_pair : s(pv, pu) ∉ X.1.pairs := fun hm ↦
      hnot_proj ((mem_projPairing_iff X.1 _).mpr ⟨pv, by rw [(X.1.mem_pairs_iff pv pu).mp hm]⟩)
    have hge := card_goodSwapStubs_ge hd hk hΔ hσ hpvu hnot_pair
    omega
  let Right := B'.sigma (fun Y : ValidPairing d σ ↦
    (univ : Finset (Stub d σ)).sigma (fun pz : Stub d σ ↦
      univ.filter (fun pw : Stub d σ ↦
        pw.1 = pz.1 ∨ s(pz.1, pw.1) ∈ σ ∪ projPairing Y.1)))
  have hRight_le : Right.card ≤ B'.card * (4 * k * maxDegree d ^ 2) := by
    rw [card_sigma]
    have hinner : ∀ Y ∈ B',
        ((univ : Finset (Stub d σ)).sigma (fun pz : Stub d σ ↦
          univ.filter (fun pw : Stub d σ ↦
            pw.1 = pz.1 ∨ s(pz.1, pw.1) ∈ σ ∪ projPairing Y.1))).card ≤
          4 * k * maxDegree d ^ 2 := by
      intro Y _
      rw [card_sigma]
      have hrealY := isRealizationEdgeSet_union_projPairing hd hk hσ Y
      calc ∑ pz : Stub d σ, _
          ≤ ∑ _pz : Stub d σ, (2 * maxDegree d ^ 2) :=
            sum_le_sum fun pz _ ↦
              (card_stubs_closed_neighborhood_le hrealY pz.1).trans (by nlinarith)
        _ = (2 * k) * (2 * maxDegree d ^ 2) := by
            rw [sum_const, card_univ, card_stub hd hk hσ, smul_eq_mul]
        _ = 4 * k * maxDegree d ^ 2 := by ring
    exact (sum_le_sum hinner).trans (by rw [sum_const, smul_eq_mul])
  let ψ_bad : (Σ _ : ValidPairing d σ, Stub d σ) →
      (Σ _ : ValidPairing d σ, Σ _ : Stub d σ, Stub d σ) := fun xp ↦
    if hxp : xp ∈ Left then
      let hv := isValidPairing_threePairSwap hd hk hσ hlink1
        (mem_filter.mp (mem_sigma.mp hxp).1).2.2 (mem_sigma.mp hxp).2
      ⟨⟨Pairing.threePairSwap pv pu xp.2 xp.1.1, hv.1⟩,
        ⟨xp.1.1.partner pv, xp.1.1.partner pu⟩⟩
    else ⟨xp.1, ⟨pv, pu⟩⟩
  have hLeft_le_Right : Left.card ≤ Right.card := by
    refine card_le_card_of_injOn ψ_bad ?_ ?_
    · intro xp hxp
      have hxp' : xp ∈ Left := hxp
      dsimp only [ψ_bad]
      simp only [hxp', ↓reduceDIte]
      obtain ⟨hXA, hpu'G⟩ := mem_sigma.mp hxp'
      obtain ⟨_, hpos, hnot_proj⟩ := mem_filter.mp hXA
      have hv := isValidPairing_threePairSwap hd hk hσ hlink1 hnot_proj hpu'G
      refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, hv.2⟩,
        mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩⟩
      set X := xp.1
      set pu' := xp.2
      set pz := X.1.partner pv
      set pw := X.1.partner pu
      set pv' := X.1.partner pu'
      set Y : ValidPairing d σ := ⟨Pairing.threePairSwap pv pu pu' X.1, hv.1⟩
      have hnot_pair : s(pv, pu) ∉ X.1.pairs := fun hm ↦
        hnot_proj ((mem_projPairing_iff X.1 _).mpr ⟨pv, by rw [(X.1.mem_pairs_iff pv pu).mp hm]⟩)
      have hpu'_not4 := (mem_sdiff.mp (mem_goodSwapStubs_iff.mp hpu'G).1).2
      have hspec := Pairing.threePairSwap_spec hpvu hnot_pair hpu'_not4
      rcases invalidAdd_partner_bad hpvu hvu_ne hvu_not_σ hpos hnot_proj with hzw_eq | hzw_in
      · exact Or.inl hzw_eq.symm
      · right
        rcases mem_union.mp hzw_in with hzw_σ | hzw_X
        · exact mem_union_left _ hzw_σ
        · refine mem_union_right _ ?_
          obtain ⟨p₀, hp₀⟩ := (mem_projPairing_iff X.1 s(pz.1, pw.1)).mp hzw_X
          have hp₀_mem : s(p₀, X.1.partner p₀) ∈ X.1.pairs := (X.1.mem_pairs_iff _ _).mpr rfl
          have hnot_rem : s(p₀, X.1.partner p₀) ∉
              ({s(pv, pz), s(pu, pw), s(pu', pv')} : Finset (Sym2 (Stub d σ))) := by
            intro hrem
            have hX' := isValidPairing_def d σ X.1 ▸ X.2
            have hY' := isValidPairing_def d σ Y.1 ▸ Y.2
            rcases mem_insert.mp hrem with h1 | h23
            · have he : s(pv.1, pz.1) = s(pz.1, pw.1) := by
                have := congrArg (Sym2.map Sigma.fst) h1
                simpa [Sym2.map_mk] using this.symm.trans hp₀
              rcases Sym2.eq_iff.mp he with ⟨hvz, _⟩ | ⟨hvw, _⟩
              · exact hX'.1 pv hvz
              · exact hnot_proj ((mem_projPairing_iff X.1 _).mpr
                  ⟨pu, by rw [show X.1.partner pu = pw from rfl, ← hvw, Sym2.eq_swap]⟩)
            · rcases mem_insert.mp h23 with h2 | h3
              · have he : s(pu.1, pw.1) = s(pz.1, pw.1) := by
                  have := congrArg (Sym2.map Sigma.fst) h2
                  simpa [Sym2.map_mk] using this.symm.trans hp₀
                rcases Sym2.eq_iff.mp he with ⟨huz, _⟩ | ⟨huw, _⟩
                · exact hnot_proj ((mem_projPairing_iff X.1 _).mpr
                    ⟨pv, by rw [show X.1.partner pv = pz from rfl, ← huz]⟩)
                · exact hX'.1 pu huw
              · have he : s(pu'.1, pv'.1) = s(pz.1, pw.1) := by
                  have := congrArg (Sym2.map Sigma.fst) (mem_singleton.mp h3)
                  simpa [Sym2.map_mk] using this.symm.trans hp₀
                rcases Sym2.eq_iff.mp he with ⟨hu'z, _⟩ | ⟨hu'w, hv'z⟩
                · exact hY'.1 pz (by rw [hspec.2.2.1, hu'z])
                · have hpar : s(pz.1, (Y.1.partner pz).1) = s(pw.1, (Y.1.partner pw).1) := by
                    rw [hspec.2.2.1, hspec.2.2.2.2.1, hu'w, hv'z, Sym2.eq_swap]
                  rcases hY'.2.2 pz pw hpar with hpz_pw | hpz_pv'
                  · exact hpvu (X.1.partner_bijective.injective hpz_pw.symm)
                  · rw [hspec.2.2.1] at hpz_pv'
                    exact hpu'_not4
                      (hpz_pv' ▸ mem_insert_of_mem (mem_insert_of_mem
                        (mem_insert_of_mem (mem_singleton_self pw))))
          have hin_Y : s(p₀, X.1.partner p₀) ∈ Y.1.pairs := by
            change _ ∈ (Pairing.threePairSwap pv pu pu' X.1).pairs
            rw [hspec.2.2.2.2.2.2.2.1]
            exact mem_union_left _ (mem_sdiff.mpr ⟨hp₀_mem, hnot_rem⟩)
          exact (mem_projPairing_iff Y.1 _).mpr ⟨p₀, by rw [(Y.1.mem_pairs_iff _ _).mp hin_Y, hp₀]⟩
    · intro xp₁ h₁ xp₂ h₂ heq
      have h₁' : xp₁ ∈ Left := h₁
      have h₂' : xp₂ ∈ Left := h₂
      have hY_eq : Pairing.threePairSwap pv pu xp₁.2 xp₁.1.1 =
          Pairing.threePairSwap pv pu xp₂.2 xp₂.1.1 := by
        have p1 : (ψ_bad xp₁).1.1 = Pairing.threePairSwap pv pu xp₁.2 xp₁.1.1 := by
          dsimp only [ψ_bad]; simp only [h₁', ↓reduceDIte]
        have p2 : (ψ_bad xp₂).1.1 = Pairing.threePairSwap pv pu xp₂.2 xp₂.1.1 := by
          dsimp only [ψ_bad]; simp only [h₂', ↓reduceDIte]
        rw [← p1, ← p2, heq]
      have hpz_eq : xp₁.1.1.partner pv = xp₂.1.1.partner pv := by
        have p1 : (ψ_bad xp₁).2.1 = xp₁.1.1.partner pv := by
          dsimp only [ψ_bad]; simp only [h₁', ↓reduceDIte]
        have p2 : (ψ_bad xp₂).2.1 = xp₂.1.1.partner pv := by
          dsimp only [ψ_bad]; simp only [h₂', ↓reduceDIte]
        rw [← p1, ← p2, heq]
      have hpw_eq : xp₁.1.1.partner pu = xp₂.1.1.partner pu := by
        have p1 : (ψ_bad xp₁).2.2 = xp₁.1.1.partner pu := by
          dsimp only [ψ_bad]; simp only [h₁', ↓reduceDIte]
        have p2 : (ψ_bad xp₂).2.2 = xp₂.1.1.partner pu := by
          dsimp only [ψ_bad]; simp only [h₂', ↓reduceDIte]
        rw [← p1, ← p2, heq]
      have hspec1 := Pairing.threePairSwap_spec hpvu
        (fun hm ↦ (mem_filter.mp (mem_sigma.mp h₁').1).2.2
          ((mem_projPairing_iff xp₁.1.1 _).mpr ⟨pv, by rw [(xp₁.1.1.mem_pairs_iff pv pu).mp hm]⟩))
        (mem_sdiff.mp (mem_goodSwapStubs_iff.mp (mem_sigma.mp h₁').2).1).2
      have hspec2 := Pairing.threePairSwap_spec hpvu
        (fun hm ↦ (mem_filter.mp (mem_sigma.mp h₂').1).2.2
          ((mem_projPairing_iff xp₂.1.1 _).mpr ⟨pv, by rw [(xp₂.1.1.mem_pairs_iff pv pu).mp hm]⟩))
        (mem_sdiff.mp (mem_goodSwapStubs_iff.mp (mem_sigma.mp h₂').2).1).2
      have hu'_eq : xp₁.2 = xp₂.2 := by
        rw [← hspec1.2.2.1, hY_eq, hpz_eq, hspec2.2.2.1]
      have hX_eq : xp₁.1 = xp₂.1 := by
        apply Subtype.ext
        rw [← hspec1.2.2.2.2.2.2.2.2, ← hspec2.2.2.2.2.2.2.2.2, hY_eq, hpz_eq, hpw_eq]
      cases xp₁; cases xp₂
      dsimp at hX_eq hu'_eq
      subst hX_eq hu'_eq; rfl
  have hA₂_card : A₂.card ≤ 4 * maxDegree d ^ 2 * B'.card := by
    have hk_pos_nat : 0 < k := by omega
    have hmul : k * A₂.card ≤ k * (4 * maxDegree d ^ 2 * B'.card) :=
      hLeft_ge.trans (hLeft_le_Right.trans (hRight_le.trans (Nat.le_of_eq (by ring))))
    exact Nat.le_of_mul_le_mul_left hmul hk_pos_nat
  have hA₂_bound :
      ((A₂.card : ℝ) / (Fintype.card (ValidPairing d σ) : ℝ)) ≤
        4 * (maxDegree d : ℝ) ^ 2 * validMarginal d σ s(pv, pu) := by
    rw [validMarginal_eq_card_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hA₂_card) hQ_pos.le
  have hexp_ind : ∀ S : Finset (ValidPairing d σ),
      probExpect (validPairingProb d σ) (fun X ↦ if X ∈ S then (1 : ℝ) else 0) =
        (S.card : ℝ) / (Fintype.card (ValidPairing d σ) : ℝ) := fun S ↦ by
    rw [probExpect_def]
    simp only [validPairingProb_apply, mul_ite, mul_one, mul_zero, ← sum_filter,
      filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    ring
  calc probExpect (validPairingProb d σ) (fun X ↦ (invalidAddCount d σ s(pv, pu) X : ℝ))
      ≤ probExpect (validPairingProb d σ)
          (fun X ↦ 2 * ((if X ∈ C₁ then (1 : ℝ) else 0) + (if X ∈ A₂ then (1 : ℝ) else 0))) := by
        refine probExpect_mono isProbDist_validPairingProb.nonneg fun X ↦ ?_
        exact_mod_cast hN_le X
    _ = 2 * ((C₁.card : ℝ) / (Fintype.card (ValidPairing d σ) : ℝ) +
          (A₂.card : ℝ) / (Fintype.card (ValidPairing d σ) : ℝ)) := by
        change probExpect (validPairingProb d σ)
          ((2 : ℝ) • ((fun X ↦ if X ∈ C₁ then (1 : ℝ) else 0) +
            (fun X ↦ if X ∈ A₂ then (1 : ℝ) else 0))) = _
        rw [probExpect_smul, probExpect_add, hexp_ind C₁, hexp_ind A₂]
    _ ≤ 16 * (maxDegree d : ℝ) ^ 2 * validMarginal d σ s(pv, pu) := by linarith

private lemma invalidLap_liftOp_sq_le {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k : ℕ} (hk : k ≤ edgeCount d) (hΔ : 1 ≤ maxDegree d)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    (f : ((switchComplex d).link σ).Level 1 → ℝ) (X : ValidPairing d σ) :
    (invalidLap (liftOp f) X) ^ 2 ≤
      8 * (k : ℝ) * (maxDegree d : ℝ) ^ 2 *
        ∑ α : Sym2 (Stub d σ), (stubPairExtend f α) ^ 2 *
          ((invalidRemCount d σ α X : ℝ) + (invalidAddCount d σ α X : ℝ)) := by
  let B := univ.filter (fun β : Sym2 (Stub d σ) ↦
    ¬ β.IsDiag ∧ ¬ IsValidPairing d σ (X.1.transposeSym2 β))
  have hB_card : (B.card : ℝ) ≤ 8 * (k : ℝ) * (maxDegree d : ℝ) ^ 2 := by
    exact_mod_cast card_invalid_transpositions_le hd hk hΔ hσ X
  have hcs_fin :
      (∑ β ∈ B, (liftOp f X.1 - liftOp f (X.1.transposeSym2 β))) ^ 2 ≤
        (B.card : ℝ) * ∑ β ∈ B, (liftOp f X.1 - liftOp f (X.1.transposeSym2 β)) ^ 2 :=
    sq_sum_le_card_mul_sum_sq B _
  have hinc_sq : ∀ β ∈ B,
      (liftOp f X.1 - liftOp f (X.1.transposeSym2 β)) ^ 2 ≤
        4 * ((∑ α ∈ X.1.pairs \ (X.1.transposeSym2 β).pairs, (stubPairExtend f α) ^ 2) +
          (∑ α ∈ (X.1.transposeSym2 β).pairs \ X.1.pairs, (stubPairExtend f α) ^ 2)) := by
    intro β hβ
    have hnd := (mem_filter.mp hβ).2.1
    induction β using Sym2.ind with
    | _ pv pu =>
      have hpvu : pv ≠ pu := Sym2.mk_isDiag_iff.not.mp hnd
      simp only [Pairing.transposeSym2_mk]
      by_cases hm : s(pv, pu) ∈ X.1.pairs
      · rw [X.1.transpose_eq_self_of_mem hm, sub_self, zero_pow two_ne_zero]
        exact mul_nonneg (by norm_num)
          (add_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _))
      · have hinc := (increment_lift_f f X.1 hpvu).2 hm
        obtain ⟨hnew_eq, hrem_eq, _⟩ := X.1.transpose_pairs_of_notMem hpvu hm
        set pz := X.1.partner pv
        set pw := X.1.partner pu
        have hwv : pw ≠ pv := fun h ↦ hm ((X.1.mem_pairs_iff pv pu).mpr
          (by
            have hp := X.1.partner_partner pu
            rw [show X.1.partner pu = pw from rfl, h] at hp
            exact hp))
        have hzv : pz ≠ pv := X.1.loopless pv
        have hne_rem : s(pv, pz) ≠ s(pu, pw) := by
          intro heq; rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨h1, _⟩
          · exact hpvu rfl
          · exact hwv h1.symm
        have hne_new : s(pv, pw) ≠ s(pu, pz) := by
          intro heq; rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨h1, _⟩
          · exact hpvu rfl
          · exact hzv h1.symm
        rw [hrem_eq, hnew_eq, sum_pair hne_rem, sum_pair hne_new]
        have hsub_neg : (liftOp f X.1 - liftOp f (X.1.transpose pv pu)) ^ 2 =
            (liftOp f (X.1.transpose pv pu) - liftOp f X.1) ^ 2 := by ring
        rw [hsub_neg, hinc]
        set x1 := stubPairExtend f s(pv, pw)
        set x2 := stubPairExtend f s(pu, pz)
        set x3 := stubPairExtend f s(pv, pz)
        set x4 := stubPairExtend f s(pu, pw)
        nlinarith [sq_nonneg (x1 - x2), sq_nonneg (x1 + x3), sq_nonneg (x1 + x4),
          sq_nonneg (x2 + x3), sq_nonneg (x2 + x4), sq_nonneg (x3 - x4)]
  have hdouble_N :
      ∑ β ∈ B, ((∑ α ∈ X.1.pairs \ (X.1.transposeSym2 β).pairs, (stubPairExtend f α) ^ 2) +
        (∑ α ∈ (X.1.transposeSym2 β).pairs \ X.1.pairs, (stubPairExtend f α) ^ 2)) =
        ∑ α : Sym2 (Stub d σ), (stubPairExtend f α) ^ 2 *
          ((invalidRemCount d σ α X : ℝ) + (invalidAddCount d σ α X : ℝ)) := by
    rw [sum_add_distrib]
    have hrem_sum :
        ∑ β ∈ B, ∑ α ∈ X.1.pairs \ (X.1.transposeSym2 β).pairs, (stubPairExtend f α) ^ 2 =
          ∑ α : Sym2 (Stub d σ), (stubPairExtend f α) ^ 2 * (invalidRemCount d σ α X : ℝ) := by
      have h1 : ∀ β ∈ B,
          (∑ α ∈ X.1.pairs \ (X.1.transposeSym2 β).pairs, (stubPairExtend f α) ^ 2) =
            ∑ α : Sym2 (Stub d σ),
              if α ∈ X.1.pairs \ (X.1.transposeSym2 β).pairs then
                (stubPairExtend f α) ^ 2
              else 0 :=
        fun β _ ↦ by rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      rw [sum_congr rfl h1, sum_comm]
      refine sum_congr rfl fun α _ ↦ ?_
      unfold invalidRemCount
      have heq_f : univ.filter (fun β : Sym2 (Stub d σ) ↦
          ¬ β.IsDiag ∧ ¬ IsValidPairing d σ (X.1.transposeSym2 β) ∧
            α ∈ X.1.pairs \ (X.1.transposeSym2 β).pairs) =
          B.filter (fun β ↦ α ∈ X.1.pairs \ (X.1.transposeSym2 β).pairs) := by
        ext β; simp [B, and_assoc]
      rw [heq_f, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    have hadd_sum :
        ∑ β ∈ B, ∑ α ∈ (X.1.transposeSym2 β).pairs \ X.1.pairs, (stubPairExtend f α) ^ 2 =
          ∑ α : Sym2 (Stub d σ), (stubPairExtend f α) ^ 2 * (invalidAddCount d σ α X : ℝ) := by
      have h1 : ∀ β ∈ B,
          (∑ α ∈ (X.1.transposeSym2 β).pairs \ X.1.pairs, (stubPairExtend f α) ^ 2) =
            ∑ α : Sym2 (Stub d σ),
              if α ∈ (X.1.transposeSym2 β).pairs \ X.1.pairs then
                (stubPairExtend f α) ^ 2
              else 0 :=
        fun β _ ↦ by rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      rw [sum_congr rfl h1, sum_comm]
      refine sum_congr rfl fun α _ ↦ ?_
      unfold invalidAddCount
      have heq_f : univ.filter (fun β : Sym2 (Stub d σ) ↦
          ¬ β.IsDiag ∧ ¬ IsValidPairing d σ (X.1.transposeSym2 β) ∧
            α ∈ (X.1.transposeSym2 β).pairs \ X.1.pairs) =
          B.filter (fun β ↦ α ∈ (X.1.transposeSym2 β).pairs \ X.1.pairs) := by
        ext β; simp [B, and_assoc]
      rw [heq_f, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rw [hrem_sum, hadd_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  unfold invalidLap
  calc ((1 / 2 : ℝ) * ∑ β ∈ B, (liftOp f X.1 - liftOp f (X.1.transposeSym2 β))) ^ 2
      = (1 / 4 : ℝ) * (∑ β ∈ B, (liftOp f X.1 - liftOp f (X.1.transposeSym2 β))) ^ 2 := by ring
    _ ≤ (1 / 4 : ℝ) * ((8 * (k : ℝ) * (maxDegree d : ℝ) ^ 2) *
          ∑ β ∈ B, (liftOp f X.1 - liftOp f (X.1.transposeSym2 β)) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact hcs_fin.trans
          (mul_le_mul_of_nonneg_right hB_card (sum_nonneg fun _ _ ↦ sq_nonneg _))
    _ ≤ (1 / 4 : ℝ) * ((8 * (k : ℝ) * (maxDegree d : ℝ) ^ 2) *
          (4 * ∑ α : Sym2 (Stub d σ), (stubPairExtend f α) ^ 2 *
            ((invalidRemCount d σ α X : ℝ) + (invalidAddCount d σ α X : ℝ)))) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by norm_num)
        rw [← hdouble_N, mul_sum]
        exact sum_le_sum hinc_sq
    _ = _ := by ring

/-- Invalid-transpositions $\ell^2$ bound: if $k \ge 10 \Delta^2$ and $k \le m$, then
$$\|\mathbf{L}_2 \mathbf{T} f\|_{\pi_{\mathcal{Q}}}^2 \le
192 k^2 \Delta^4 \|f\|_{\pi_1^\sigma}^2.$$ -/
theorem invalid_transpositions {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k : ℕ} (hk : k ≤ edgeCount d) (hkΔ : 10 * maxDegree d ^ 2 ≤ k)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    (f : ((switchComplex d).link σ).Level 1 → ℝ) :
    weightedNormSq (validPairingProb d σ) (invalidLap (liftOp f)) ≤
      192 * (k : ℝ) ^ 2 * (maxDegree d : ℝ) ^ 4 *
        weightedNormSq (((switchComplex d).link σ).faceProb k 1) f := by
  by_cases hΔ0 : maxDegree d = 0
  · have hd_zero : ∀ v : V, d v = 0 := fun v ↦ Nat.eq_zero_of_le_zero (hΔ0 ▸ le_maxDegree d v)
    have hm0 : edgeCount d = 0 := by simp [edgeCount_def, hd_zero]
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero (hm0 ▸ hk)
    subst hk0
    have hempty : IsEmpty (Stub d σ) := by
      refine ⟨fun p ↦ ?_⟩
      have h0 : resDeg d σ p.1 = 0 :=
        Nat.eq_zero_of_le_zero ((resDeg_le_maxDegree d σ p.1).trans hΔ0.le)
      exact Fin.elim0 (h0 ▸ p.2)
    have hinv0 : ∀ X : ValidPairing d σ, invalidLap (liftOp f) X = 0 := fun X ↦ by
      unfold invalidLap
      have he : univ.filter (fun α : Sym2 (Stub d σ) ↦
          ¬ α.IsDiag ∧ ¬ IsValidPairing d σ (X.1.transposeSym2 α)) = ∅ :=
        eq_empty_of_isEmpty _
      rw [he, sum_empty, mul_zero]
    simp [weightedNormSq_def, hinv0]
  have hΔ : 1 ≤ maxDegree d := Nat.pos_of_ne_zero hΔ0
  have _ : Nonempty (ValidPairing d σ) := validPairing_nonempty hd hk hσ
  have hk1 : 1 ≤ k := by
    have : 1 ≤ maxDegree d ^ 2 := by nlinarith
    omega
  have hpt : ∀ X : ValidPairing d σ,
      (invalidLap (liftOp f) X) ^ 2 ≤
        8 * (k : ℝ) * (maxDegree d : ℝ) ^ 2 *
          ∑ α : Sym2 (Stub d σ), (stubPairExtend f α) ^ 2 *
            ((invalidRemCount d σ α X : ℝ) + (invalidAddCount d σ α X : ℝ)) :=
    invalidLap_liftOp_sq_le hd hk hΔ hσ f
  -- Step 2: Take expectation over X ~ π_Q and bound E[N_α^- + N_α^+] ≤ 24 Δ^2 p_α when f̂(α) ≠ 0
  rw [weightedNormSq_def, ← probExpect_def]
  have hexp_lin :
      probExpect (validPairingProb d σ)
        (fun X ↦ 8 * (k : ℝ) * (maxDegree d : ℝ) ^ 2 *
          ∑ α : Sym2 (Stub d σ), (stubPairExtend f α) ^ 2 *
            ((invalidRemCount d σ α X : ℝ) + (invalidAddCount d σ α X : ℝ))) =
        8 * (k : ℝ) * (maxDegree d : ℝ) ^ 2 *
          ∑ α : Sym2 (Stub d σ), (stubPairExtend f α) ^ 2 *
            probExpect (validPairingProb d σ)
              (fun X ↦ (invalidRemCount d σ α X : ℝ) + (invalidAddCount d σ α X : ℝ)) := by
    simp only [probExpect_def, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun α _ ↦ sum_congr rfl fun _ _ ↦ by ring
  refine (probExpect_mono isProbDist_validPairingProb.nonneg hpt).trans (hexp_lin.le.trans ?_)
  have hterm_α : ∀ α : Sym2 (Stub d σ),
      (stubPairExtend f α) ^ 2 *
        probExpect (validPairingProb d σ)
          (fun X ↦ (invalidRemCount d σ α X : ℝ) + (invalidAddCount d σ α X : ℝ)) ≤
        24 * (maxDegree d : ℝ) ^ 2 * (validMarginal d σ α * (stubPairExtend f α) ^ 2) := by
    intro α
    by_cases hf0 : stubPairExtend f α = 0
    · simp [hf0]
    have hnd : ¬ α.IsDiag := fun hd_α ↦ hf0 (stubPairExtend_of_isDiag f hd_α)
    rw [stubPairExtend_of_not_isDiag f hnd] at hf0
    have hmem1 : ({Sym2.map Sigma.fst α} : Finset (Sym2 V)) ∈
        ((switchComplex d).link σ).level 1 := by
      by_contra hc; simp [hc] at hf0
    change (stubPairExtend f α) ^ 2 *
        probExpect (validPairingProb d σ)
          ((fun X ↦ (invalidRemCount d σ α X : ℝ)) +
            (fun X ↦ (invalidAddCount d σ α X : ℝ))) ≤ _
    rw [probExpect_add]
    have hrem_exp :
        probExpect (validPairingProb d σ) (fun X ↦ (invalidRemCount d σ α X : ℝ)) ≤
          8 * (maxDegree d : ℝ) ^ 2 * validMarginal d σ α := by
      rw [validMarginal_def, ← probExpect_smul]
      refine probExpect_mono isProbDist_validPairingProb.nonneg fun X ↦ ?_
      have h := invalidRemCount_le hd hk hΔ hσ α X
      have hr : (invalidRemCount d σ α X : ℝ) ≤
          ((8 * maxDegree d ^ 2 * if α ∈ X.1.pairs then 1 else 0 : ℕ) : ℝ) := by
        exact_mod_cast h
      push_cast at hr
      simp only [Pi.smul_apply, smul_eq_mul]
      split_ifs at hr ⊢ <;> linarith
    have hadd_exp :
        probExpect (validPairingProb d σ) (fun X ↦ (invalidAddCount d σ α X : ℝ)) ≤
          16 * (maxDegree d : ℝ) ^ 2 * validMarginal d σ α := by
      induction α using Sym2.ind with
      | _ pv pu =>
        simp only [Sym2.map_mk] at hmem1
        exact expect_invalidAddCount_le hd hk hkΔ hσ hmem1
    have hsum24 :
        probExpect (validPairingProb d σ) (fun X ↦ (invalidRemCount d σ α X : ℝ)) +
          probExpect (validPairingProb d σ) (fun X ↦ (invalidAddCount d σ α X : ℝ)) ≤
          24 * (maxDegree d : ℝ) ^ 2 * validMarginal d σ α := by linarith
    calc (stubPairExtend f α) ^ 2 * _
        ≤ (stubPairExtend f α) ^ 2 * (24 * (maxDegree d : ℝ) ^ 2 * validMarginal d σ α) :=
          mul_le_mul_of_nonneg_left hsum24 (sq_nonneg _)
      _ = 24 * (maxDegree d : ℝ) ^ 2 * (validMarginal d σ α * (stubPairExtend f α) ^ 2) := by ring
  calc 8 * (k : ℝ) * (maxDegree d : ℝ) ^ 2 *
        ∑ α : Sym2 (Stub d σ), (stubPairExtend f α) ^ 2 *
          probExpect (validPairingProb d σ)
            (fun X ↦ (invalidRemCount d σ α X : ℝ) + (invalidAddCount d σ α X : ℝ))
      ≤ 8 * (k : ℝ) * (maxDegree d : ℝ) ^ 2 *
          ∑ α : Sym2 (Stub d σ),
            24 * (maxDegree d : ℝ) ^ 2 * (validMarginal d σ α * (stubPairExtend f α) ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun α _ ↦ hterm_α α) (by positivity)
    _ = 192 * (k : ℝ) * (maxDegree d : ℝ) ^ 4 *
          ∑ α : Sym2 (Stub d σ), validMarginal d σ α * (stubPairExtend f α) ^ 2 := by
        rw [← mul_sum]; ring
    _ = 192 * (k : ℝ) ^ 2 * (maxDegree d : ℝ) ^ 4 *
          weightedNormSq (((switchComplex d).link σ).faceProb k 1) f := by
        rw [(uniform_projection_lift hd hk1 hk hσ f).2.2.2]; ring

end InvalidTranspositions

/-! ### 2. Link Covariance Bound (Lemma 3.2) and Deep Link Expansion (Theorems 3.1 & 1.3) -/

section DeepLinkExpansionMain
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma covariance_bootstrap_algebra {k Δ x : ℝ}
    (hk10 : 10 ≤ k) (hΔ1 : 1 ≤ Δ) (hkΔ : 10 * Δ ^ 2 ≤ k) (hkΔ4 : Δ ^ 4 / 2 ≤ k)
    (hx_nn : 0 ≤ x)
    (hquad : (2 * k - 1) * x ^ 2 ≤
      (2 * k + 220 * Δ ^ 2) + Real.sqrt 192 * Δ ^ 2 * Real.sqrt k * x) :
    x ^ 2 ≤ 1 + 200 * Δ ^ 2 / Real.sqrt k := by
  have hk_pos : 0 < k := by linarith
  have h2k1_pos : 0 < 2 * k - 1 := by linarith
  have hsk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  have hsk_sq : (Real.sqrt k) ^ 2 = k := Real.sq_sqrt hk_pos.le
  have hΔ2_1 : 1 ≤ Δ ^ 2 := by nlinarith
  have hdiv1 : x ^ 2 ≤ (2 * k + 220 * Δ ^ 2) / (2 * k - 1) +
      (Real.sqrt 192 * Δ ^ 2 * Real.sqrt k / (2 * k - 1)) * x := by
    rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ h2k1_pos, mul_comm]
    exact hquad
  have htermA : (2 * k + 220 * Δ ^ 2) / (2 * k - 1) ≤ 1 + 117 * Δ ^ 2 / k := by
    have hrw : 1 + 117 * Δ ^ 2 / k = (k + 117 * Δ ^ 2) / k := by
      field_simp [hk_pos.ne']
    rw [hrw, div_le_div_iff₀ h2k1_pos hk_pos]
    nlinarith [mul_nonneg (sub_nonneg.mpr hΔ2_1) (sub_nonneg.mpr hk10)]
  have htermB :
      Real.sqrt 192 * Δ ^ 2 * Real.sqrt k / (2 * k - 1) ≤ 8 * Δ ^ 2 / Real.sqrt k := by
    rw [div_le_div_iff₀ h2k1_pos hsk_pos]
    have hlhs : Real.sqrt 192 * Δ ^ 2 * Real.sqrt k * Real.sqrt k =
        Δ ^ 2 * (Real.sqrt 192 * k) := by
      calc Real.sqrt 192 * Δ ^ 2 * Real.sqrt k * Real.sqrt k
          = Real.sqrt 192 * Δ ^ 2 * (Real.sqrt k) ^ 2 := by ring
        _ = Δ ^ 2 * (Real.sqrt 192 * k) := by rw [hsk_sq]; ring
    have hrhs : 8 * Δ ^ 2 * (2 * k - 1) = Δ ^ 2 * (8 * (2 * k - 1)) := by ring
    rw [hlhs, hrhs]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg Δ)
    have hsqrt192 : Real.sqrt 192 ≤ 152 / 10 := by
      rw [Real.sqrt_le_iff]; norm_num
    linarith [mul_le_mul_of_nonneg_right hsqrt192 hk_pos.le]
  have hx_bound : x ^ 2 ≤ 1 + 117 * Δ ^ 2 / k + (8 * Δ ^ 2 / Real.sqrt k) * x :=
    hdiv1.trans (add_le_add htermA (mul_le_mul_of_nonneg_right htermB hx_nn))
  have hx_le13 : x ≤ 13 := by
    have h117 : 117 * Δ ^ 2 / k ≤ 12 := by rw [div_le_iff₀ hk_pos]; linarith
    have hΔ2_sk : Δ ^ 2 / Real.sqrt k ≤ Real.sqrt 2 := by
      rw [div_le_iff₀ hsk_pos]
      have hsq : (Δ ^ 2) ^ 2 ≤ (Real.sqrt 2 * Real.sqrt k) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), hsk_sq]; linarith
      exact le_of_sq_le_sq hsq (by positivity)
    have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_iff]; norm_num
    have h8 : 8 * Δ ^ 2 / Real.sqrt k ≤ 12 := by rw [mul_div_assoc]; linarith
    have hquad13 : x ^ 2 ≤ 13 + 12 * x :=
      hx_bound.trans (add_le_add (by linarith) (mul_le_mul_of_nonneg_right h8 hx_nn))
    by_contra hx_gt
    have hpos : 0 < (x - 13) * (x + 1) := mul_pos (by linarith) (by linarith)
    nlinarith
  have h117_sk : 117 * Δ ^ 2 / k ≤ 40 * Δ ^ 2 / Real.sqrt k := by
    rw [div_le_div_iff₀ hk_pos hsk_pos]
    have hsk10 : Real.sqrt 10 ≤ Real.sqrt k := Real.sqrt_le_sqrt hk10
    have h10 : (117 : ℝ) / 40 ≤ Real.sqrt 10 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have h117_le : 117 ≤ 40 * Real.sqrt k := by linarith
    calc 117 * Δ ^ 2 * Real.sqrt k
        = Δ ^ 2 * Real.sqrt k * 117 := by ring
      _ ≤ Δ ^ 2 * Real.sqrt k * (40 * Real.sqrt k) :=
          mul_le_mul_of_nonneg_left h117_le (by positivity)
      _ = 40 * Δ ^ 2 * (Real.sqrt k) ^ 2 := by ring
      _ = 40 * Δ ^ 2 * k := by rw [hsk_sq]
  have h8_13 : (8 * Δ ^ 2 / Real.sqrt k) * x ≤ 104 * Δ ^ 2 / Real.sqrt k := by
    calc (8 * Δ ^ 2 / Real.sqrt k) * x
        ≤ (8 * Δ ^ 2 / Real.sqrt k) * 13 :=
          mul_le_mul_of_nonneg_left hx_le13 (by positivity)
      _ = 104 * Δ ^ 2 / Real.sqrt k := by ring
  have h144_200 : 40 * Δ ^ 2 / Real.sqrt k + 104 * Δ ^ 2 / Real.sqrt k ≤
      200 * Δ ^ 2 / Real.sqrt k := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg Δ]) hsk_pos.le
  linarith

/-- Link completion sum variance bound:
for $2 \le k \le m$ satisfying $k \ge \max\{10\Delta^2, \frac{1}{2}\Delta^4\}$ and any
$\sigma \in \mathcal{R}_{\mathbf{d}}(m - k)$ and $f \in
\ell^2(\mathcal{R}_{\mathbf{d}}^{(\sigma)}(1), \pi_1^\sigma)$,
$$\mathrm{Var}_{\eta \sim \pi_k^\sigma}\Bigl(\sum_{e \in \eta} f(e)\Bigr) \le
\Bigl(1 + \frac{200 \Delta^2}{\sqrt{k}}\Bigr) k \, \mathrm{Var}_{e \sim \pi_1^\sigma}(f(e)).$$ -/
theorem link_covariance_bound {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ edgeCount d)
    (hkΔ : 10 * maxDegree d ^ 2 ≤ k)
    (hkΔ4 : (maxDegree d : ℝ) ^ 4 / 2 ≤ (k : ℝ))
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    (f : ((switchComplex d).link σ).Level 1 → ℝ) :
    probVar (((switchComplex d).link σ).faceProb k k)
      (fun η ↦ ∑ e : ((switchComplex d).link σ).Level 1, if e.1 ⊆ η.1 then f e else 0) ≤
      (1 + 200 * (maxDegree d : ℝ) ^ 2 / Real.sqrt k) * (k : ℝ) *
        probVar (((switchComplex d).link σ).faceProb k 1) f := by
  have _ : Nonempty (ValidPairing d σ) := validPairing_nonempty hd hk hσ
  have hpure : ((switchComplex d).link σ).IsPureOfDim k := by
    have hp := (switchComplex d).isPureOfDim_link (isPureOfDim_switchComplex hd)
      hσ (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hk] at hp
  have hπ1_prob := ((switchComplex d).link σ).isProbDist_faceProb hpure (by omega : 1 ≤ k)
  have hπ1_pos := ((switchComplex d).link σ).faceProb_pos hpure (by omega : 1 ≤ k)
  have hπk_prob := ((switchComplex d).link σ).isProbDist_faceProb hpure le_rfl
  -- Center f by c := E_{π_1^σ}[f]
  set c := probExpect (((switchComplex d).link σ).faceProb k 1) f
  let f₀ : ((switchComplex d).link σ).Level 1 → ℝ := fun e ↦ f e - c
  have hf₀_mean : probExpect (((switchComplex d).link σ).faceProb k 1) f₀ = 0 := by
    change probExpect (((switchComplex d).link σ).faceProb k 1) (f - fun _ ↦ c) = 0
    rw [probExpect_sub, probExpect_const hπ1_prob, sub_self]
  have hvar_f_eq :
      probVar (((switchComplex d).link σ).faceProb k 1) f =
        weightedNormSq (((switchComplex d).link σ).faceProb k 1) f₀ := by
    rw [← probVar_sub_const hπ1_prob f c]
    exact probVar_eq_weightedNormSq_of_mean_zero hπ1_prob hf₀_mean
  -- Show ∑_{e ⊆ η} f(e) = ∑_{e ⊆ η} f₀(e) + k * c for every η ∈ link σ (level k)
  have hsum_shift : ∀ η : ((switchComplex d).link σ).Level k,
      (∑ e : ((switchComplex d).link σ).Level 1, if e.1 ⊆ η.1 then f e else 0) =
        (∑ e : ((switchComplex d).link σ).Level 1, if e.1 ⊆ η.1 then f₀ e else 0) +
          (k : ℝ) * c := fun η ↦ by
    have hcard_e : (univ.filter (fun e : ((switchComplex d).link σ).Level 1 ↦ e.1 ⊆ η.1)).card =
        k := by
      obtain ⟨hηL, hηcard⟩ := (((switchComplex d).link σ).mem_level_iff k η.1).mp η.2
      have hbij : (univ.filter (fun e : ((switchComplex d).link σ).Level 1 ↦ e.1 ⊆ η.1)).card =
          (powersetCard 1 η.1).card := by
        refine card_bij (fun e _ ↦ e.1)
          (fun e he ↦ mem_powersetCard.mpr ⟨(mem_filter.mp he).2,
            (((switchComplex d).link σ).mem_level_iff 1 e.1).mp e.2 |>.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun s hs ↦ ⟨⟨s, (((switchComplex d).link σ).mem_level_iff 1 s).mpr
            ⟨((switchComplex d).link σ).down_closed hηL (mem_powersetCard.mp hs).1,
             (mem_powersetCard.mp hs).2⟩⟩,
            mem_filter.mpr ⟨mem_univ _, (mem_powersetCard.mp hs).1⟩, rfl⟩)
      rw [hbij, card_powersetCard, hηcard, Nat.choose_one_right]
    have hdiff :
        (∑ e : ((switchComplex d).link σ).Level 1, if e.1 ⊆ η.1 then f e else 0) -
          (∑ e : ((switchComplex d).link σ).Level 1, if e.1 ⊆ η.1 then f₀ e else 0) =
          ∑ e : ((switchComplex d).link σ).Level 1, if e.1 ⊆ η.1 then c else 0 := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun e _ ↦ by dsimp [f₀]; split_ifs <;> ring
    have hconst_sum :
        (∑ e : ((switchComplex d).link σ).Level 1, if e.1 ⊆ η.1 then c else 0) = (k : ℝ) * c := by
      rw [← sum_filter, sum_const, hcard_e, nsmul_eq_mul]
    linarith
  have hvar_sum_eq :
      probVar (((switchComplex d).link σ).faceProb k k)
        (fun η ↦ ∑ e : ((switchComplex d).link σ).Level 1, if e.1 ⊆ η.1 then f e else 0) =
        weightedNormSq (validPairingProb d σ) (fun X ↦ liftOp f₀ X.1) := by
    have hfn : (fun η : ((switchComplex d).link σ).Level k ↦
        ∑ e : ((switchComplex d).link σ).Level 1, if e.1 ⊆ η.1 then f e else 0) =
        fun η ↦ (∑ e : ((switchComplex d).link σ).Level 1, if e.1 ⊆ η.1 then f₀ e else 0) +
          (k : ℝ) * c := funext hsum_shift
    rw [hfn, probVar_add_const hπk_prob, ← (uniform_projection_lift hd (by omega) hk hσ f₀).2.2.1]
    have hTf₀_mean : probExpect (validPairingProb d σ) (fun X ↦ liftOp f₀ X.1) = 0 := by
      rw [(uniform_projection_lift hd (by omega) hk hσ f₀).2.1, hf₀_mean, mul_zero]
    exact probVar_eq_weightedNormSq_of_mean_zero isProbDist_validPairingProb hTf₀_mean
  rw [hvar_sum_eq, hvar_f_eq]
  -- If f₀ = 0, LHS = 0 ≤ RHS immediately
  by_cases hf₀_zero : f₀ = 0
  · have hTf₀_zero : (fun X : ValidPairing d σ ↦ liftOp f₀ X.1) = 0 := by
      ext X
      rw [hf₀_zero, liftOp_apply, Pi.zero_apply]
      refine sum_eq_zero fun α _ ↦ ?_
      by_cases hd_α : α.IsDiag
      · exact stubPairExtend_of_isDiag 0 hd_α
      · rw [stubPairExtend_of_not_isDiag 0 hd_α]; split_ifs <;> rfl
    rw [hTf₀_zero, hf₀_zero]; simp [weightedNormSq_def]
  have hΔ : 1 ≤ maxDegree d := one_le_maxDegree_of_edgeCount_pos (by omega)
  have hΔ2_nat : 1 ≤ maxDegree d ^ 2 := by nlinarith
  have hk10 : 10 ≤ k := by omega
  have hk10_r : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk10
  have hΔ_r : (1 : ℝ) ≤ (maxDegree d : ℝ) := by exact_mod_cast hΔ
  have hkΔ_r : 10 * (maxDegree d : ℝ) ^ 2 ≤ (k : ℝ) := by exact_mod_cast hkΔ
  have hk_pos : 0 < (k : ℝ) := by positivity
  have hnorm_pos : 0 < weightedNormSq (((switchComplex d).link σ).faceProb k 1) f₀ :=
    weightedNormSq_pos_of_ne_zero hπ1_pos hf₀_zero
  -- Key variance identity:
  -- (2k - 1) ‖T f₀‖_{π_Q}^2 = ⟨T f₀, L₁ T f₀⟩_{π_Q} + ⟨T f₀, L₂ T f₀⟩_{π_Q}
  have hTf₀_mean : probExpect (validPairingProb d σ) (fun X ↦ liftOp f₀ X.1) = 0 := by
    rw [(uniform_projection_lift hd (by omega) hk hσ f₀).2.1, hf₀_mean, mul_zero]
  have hvar_id :
      (2 * (k : ℝ) - 1) * weightedNormSq (validPairingProb d σ) (fun X ↦ liftOp f₀ X.1) =
        l2Inner (validPairingProb d σ) (fun X ↦ liftOp f₀ X.1) (validLap (liftOp f₀)) +
          l2Inner (validPairingProb d σ) (fun X ↦ liftOp f₀ X.1) (invalidLap (liftOp f₀)) := by
    have hsum_L :
        l2Inner (validPairingProb d σ) (fun X ↦ liftOp f₀ X.1) (validLap (liftOp f₀)) +
          l2Inner (validPairingProb d σ) (fun X ↦ liftOp f₀ X.1) (invalidLap (liftOp f₀)) =
          l2Inner (validPairingProb d σ) (fun X ↦ liftOp f₀ X.1)
            (fun X ↦ pairingLap (liftOp f₀) X.1) := by
      rw [l2Inner_def, l2Inner_def, l2Inner_def, ← sum_add_distrib]
      exact sum_congr rfl fun X _ ↦ by
        rw [pairingLap_eq_validLap_add_invalidLap]; ring
    rw [hsum_L, l2Inner_def, weightedNormSq_def]
    set C_const := ∑ α ∈ univ.filter (fun α : Sym2 (Stub d σ) ↦ ¬ α.IsDiag), stubPairExtend f₀ α
    have hstep :
        ∑ X : ValidPairing d σ, validPairingProb d σ X *
          (liftOp f₀ X.1 * pairingLap (liftOp f₀) X.1) =
          (2 * (k : ℝ) - 1) *
            (∑ X : ValidPairing d σ, validPairingProb d σ X * (liftOp f₀ X.1) ^ 2) -
            C_const * probExpect (validPairingProb d σ) (fun X ↦ liftOp f₀ X.1) := by
      rw [probExpect_def, mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun X _ ↦ ?_
      rw [gen_lift hd (by omega) hk hσ f₀ X.1]
      ring
    rw [hstep, hTf₀_mean, mul_zero, sub_zero]
  have hcs_L2 :
      l2Inner (validPairingProb d σ) (fun X ↦ liftOp f₀ X.1) (invalidLap (liftOp f₀)) ≤
        Real.sqrt (weightedNormSq (validPairingProb d σ) (fun X ↦ liftOp f₀ X.1)) *
          Real.sqrt (weightedNormSq (validPairingProb d σ) (invalidLap (liftOp f₀))) :=
    (le_abs_self _).trans
      (abs_l2Inner_le_sqrt_weightedNormSq isProbDist_validPairingProb.nonneg _ _)
  have hbound_quad :
      (2 * (k : ℝ) - 1) * weightedNormSq (validPairingProb d σ) (fun X ↦ liftOp f₀ X.1) ≤
        validPairingsEnergy (liftOp f₀) +
          Real.sqrt (weightedNormSq (validPairingProb d σ) (fun X ↦ liftOp f₀ X.1)) *
            Real.sqrt (weightedNormSq (validPairingProb d σ) (invalidLap (liftOp f₀))) := by
    linarith [l2Inner_validLap_le_validPairingsEnergy (liftOp f₀)]
  set N_T := weightedNormSq (validPairingProb d σ) (fun X ↦ liftOp f₀ X.1)
  set N_f := weightedNormSq (((switchComplex d).link σ).faceProb k 1) f₀
  have hNT_nn : 0 ≤ N_T := weightedNormSq_nonneg isProbDist_validPairingProb.nonneg _
  set x := Real.sqrt N_T / (Real.sqrt k * Real.sqrt N_f)
  have hx_nn : 0 ≤ x := by positivity
  have hx_sq : x ^ 2 = N_T / ((k : ℝ) * N_f) := by
    dsimp [x]
    rw [div_pow, mul_pow, Real.sq_sqrt hNT_nn, Real.sq_sqrt hk_pos.le, Real.sq_sqrt hnorm_pos.le]
  have hE_good := energy_estimate hd hk hkΔ hσ f₀
  have hL2_norm := invalid_transpositions hd hk hkΔ hσ f₀
  have hL2_sqrt :
      Real.sqrt (weightedNormSq (validPairingProb d σ) (invalidLap (liftOp f₀))) ≤
        Real.sqrt 192 * (k : ℝ) * (maxDegree d : ℝ) ^ 2 * Real.sqrt N_f := by
    refine (Real.sqrt_le_sqrt hL2_norm).trans_eq ?_
    have hrw : 192 * (k : ℝ) ^ 2 * (maxDegree d : ℝ) ^ 4 * N_f =
        192 * (((k : ℝ) * (maxDegree d : ℝ) ^ 2) ^ 2 * N_f) := by ring
    rw [hrw, Real.sqrt_mul (by norm_num), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity)]
    ring
  have hquad :
      (2 * (k : ℝ) - 1) * x ^ 2 ≤
        (2 * (k : ℝ) + 220 * (maxDegree d : ℝ) ^ 2) +
          Real.sqrt 192 * (maxDegree d : ℝ) ^ 2 * Real.sqrt k * x := by
    have hstep1 :
        (2 * (k : ℝ) - 1) * N_T ≤
          (2 * (k : ℝ) + 220 * (maxDegree d : ℝ) ^ 2) * (k : ℝ) * N_f +
            Real.sqrt N_T * (Real.sqrt 192 * (k : ℝ) * (maxDegree d : ℝ) ^ 2 * Real.sqrt N_f) :=
      hbound_quad.trans
        (add_le_add hE_good (mul_le_mul_of_nonneg_left hL2_sqrt (Real.sqrt_nonneg _)))
    have hkNf_pos : 0 < (k : ℝ) * N_f := mul_pos hk_pos hnorm_pos
    have hskNf_pos : 0 < Real.sqrt k * Real.sqrt N_f :=
      mul_pos (Real.sqrt_pos.mpr hk_pos) (Real.sqrt_pos.mpr hnorm_pos)
    have hNT_eq : N_T = x ^ 2 * ((k : ℝ) * N_f) := by
      rw [hx_sq, div_mul_cancel₀ _ hkNf_pos.ne']
    have hsNT_eq : Real.sqrt N_T = x * (Real.sqrt k * Real.sqrt N_f) := by
      dsimp [x]; rw [div_mul_cancel₀ _ hskNf_pos.ne']
    have hsnf_sq : (Real.sqrt N_f) ^ 2 = N_f := Real.sq_sqrt hnorm_pos.le
    rw [hsNT_eq, hNT_eq] at hstep1
    have hmul_le :
        ((2 * (k : ℝ) - 1) * x ^ 2) * ((k : ℝ) * N_f) ≤
          ((2 * (k : ℝ) + 220 * (maxDegree d : ℝ) ^ 2) +
            Real.sqrt 192 * (maxDegree d : ℝ) ^ 2 * Real.sqrt k * x) * ((k : ℝ) * N_f) := by
      calc ((2 * (k : ℝ) - 1) * x ^ 2) * ((k : ℝ) * N_f)
          = (2 * (k : ℝ) - 1) * (x ^ 2 * ((k : ℝ) * N_f)) := by ring
        _ ≤ _ := hstep1
        _ = (2 * (k : ℝ) + 220 * (maxDegree d : ℝ) ^ 2) * (k : ℝ) * N_f +
              Real.sqrt 192 * (maxDegree d : ℝ) ^ 2 * Real.sqrt k * x *
                ((k : ℝ) * (Real.sqrt N_f) ^ 2) := by ring
        _ = ((2 * (k : ℝ) + 220 * (maxDegree d : ℝ) ^ 2) +
              Real.sqrt 192 * (maxDegree d : ℝ) ^ 2 * Real.sqrt k * x) * ((k : ℝ) * N_f) := by
            rw [hsnf_sq]; ring
    exact le_of_mul_le_mul_right hmul_le hkNf_pos
  have hx_sq_final : x ^ 2 ≤ 1 + 200 * (maxDegree d : ℝ) ^ 2 / Real.sqrt k :=
    covariance_bootstrap_algebra hk10_r hΔ_r hkΔ_r hkΔ4 hx_nn hquad
  have hmul_end := mul_le_mul_of_nonneg_right hx_sq_final (mul_pos hk_pos hnorm_pos).le
  rw [hx_sq, div_mul_cancel₀ _ (mul_pos hk_pos hnorm_pos).ne', ← mul_assoc] at hmul_end
  exact hmul_end

/-- Deep link expansion theorem on the switch complex:
if $2 \le k \le m$ satisfies $k \ge \max\{10\Delta^2, \frac{1}{2}\Delta^4\}$ and
$\sigma \in \mathcal{R}_{\mathbf{d}}(m - k)$, then
$$\lambda_2(\mathbf{P}^{(\sigma)}) \le \frac{200 \, \Delta^2}{(k - 1)\sqrt{k}}.$$ -/
theorem link_eigenvalue_switch_complex {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ edgeCount d)
    (hkΔ : 10 * maxDegree d ^ 2 ≤ k)
    (hkΔ4 : (maxDegree d : ℝ) ^ 4 / 2 ≤ (k : ℝ))
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k)) :
    ((switchComplex d).linkWalk (edgeCount d) σ).secondEigenvalue ≤
      200 * (maxDegree d : ℝ) ^ 2 / (((k : ℝ) - 1) * Real.sqrt k) := by
  have hσcard : σ.card = edgeCount d - k := ((switchComplex d).mem_level_iff _ σ).mp hσ |>.2
  have hmk : edgeCount d - σ.card = k := by rw [hσcard, Nat.sub_sub_self hk]
  rw [(switchComplex d).linkWalk_def, hmk]
  set Y := (switchComplex d).link σ
  have hY : Y.IsPureOfDim k := by
    have hp := (switchComplex d).isPureOfDim_link (isPureOfDim_switchComplex hd)
      hσ (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hk] at hp
  have _ : Nontrivial (Y.Level 1) := SimplicialComplex.nontrivial_level_one_of_isPureOfDim hY hk2
  have hQ := SimplicialComplex.isStochasticMatrix_oneSkeletonWalk hY hk2
  have hrev := SimplicialComplex.isReversibleMeasure_oneSkeletonWalk hY hk2
  have hπ1_prob := Y.isProbDist_faceProb hY (by omega : 1 ≤ k)
  have hπ1_pos := Y.faceProb_pos hY (by omega : 1 ≤ k)
  have hπk_prob := Y.isProbDist_faceProb hY le_rfl
  refine secondEigenvalue_le_of_meanZero_rayleigh hQ hrev hπ1_prob hπ1_pos fun f hf_ne hf_mean ↦ ?_
  -- Express Var_{π_k^σ}(∑_{e ⊆ η} f(e)) via weightedNormSq_up_one_eq
  have hexp_sum0 :
      probExpect (Y.faceProb k k)
        (fun η ↦ ∑ e : Y.Level 1, if e.1 ⊆ η.1 then f e else 0) = 0 := by
    rw [probExpect_def]
    calc ∑ η : Y.Level k, Y.faceProb k k η * ∑ e : Y.Level 1, (if e.1 ⊆ η.1 then f e else 0)
        = ∑ e : Y.Level 1,
            (∑ η : Y.Level k, if e.1 ⊆ η.1 then Y.faceProb k k η else 0) * f e := by
          simp only [mul_sum]; rw [sum_comm]
          exact sum_congr rfl fun e _ ↦ by
            rw [sum_mul]; exact sum_congr rfl fun η _ ↦ by split_ifs <;> ring
      _ = (k : ℝ) * probExpect (Y.faceProb k 1) f := by
          rw [probExpect_def, mul_sum]
          refine sum_congr rfl fun e _ ↦ ?_
          rw [Y.sum_faceProb_top_superset hY (by omega) e, Nat.choose_one_right, mul_assoc]
      _ = 0 := by rw [hf_mean, mul_zero]
  have hvar_sum :
      probVar (Y.faceProb k k)
        (fun η ↦ ∑ e : Y.Level 1, if e.1 ⊆ η.1 then f e else 0) =
        (k : ℝ) * weightedNormSq (Y.faceProb k 1) f +
          (k : ℝ) * ((k : ℝ) - 1) *
            l2Inner (Y.faceProb k 1) f (Y.oneSkeletonWalk k *ᵥ f) := by
    rw [probVar_eq_weightedNormSq_of_mean_zero hπk_prob hexp_sum0]
    have hscale :
        weightedNormSq (Y.faceProb k k)
          (fun η ↦ ∑ e : Y.Level 1, if e.1 ⊆ η.1 then f e else 0) =
          (k : ℝ) ^ 2 * weightedNormSq (Y.faceProb k k)
            (fun η ↦ (1 / (k : ℝ)) * ∑ e : Y.Level 1, if e.1 ⊆ η.1 then f e else 0) := by
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      rw [weightedNormSq_def, weightedNormSq_def, mul_sum]
      refine sum_congr rfl fun η _ ↦ ?_
      field_simp [hk_ne]
    rw [hscale, weightedNormSq_up_one_eq hY hk2 f]
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    rw [hk1_cast]
    field_simp [hk_ne]
  have hcov := link_covariance_bound hd hk2 hk hkΔ hkΔ4 hσ f
  rw [hvar_sum, probVar_eq_weightedNormSq_of_mean_zero hπ1_prob hf_mean] at hcov
  have hk_pos : 0 < (k : ℝ) := by positivity
  have hk1_pos : 0 < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  have hsk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  have hsub :
      (k : ℝ) * ((k : ℝ) - 1) * l2Inner (Y.faceProb k 1) f (Y.oneSkeletonWalk k *ᵥ f) ≤
        (200 * (maxDegree d : ℝ) ^ 2 / Real.sqrt k) * (k : ℝ) *
          weightedNormSq (Y.faceProb k 1) f := by linarith
  have hdiv := le_of_mul_le_mul_left
    (by
      calc (k : ℝ) * (((k : ℝ) - 1) * l2Inner (Y.faceProb k 1) f (Y.oneSkeletonWalk k *ᵥ f))
          = (k : ℝ) * ((k : ℝ) - 1) * l2Inner (Y.faceProb k 1) f (Y.oneSkeletonWalk k *ᵥ f) := by
            ring
        _ ≤ _ := hsub
        _ = (k : ℝ) * ((200 * (maxDegree d : ℝ) ^ 2 / Real.sqrt k) *
              weightedNormSq (Y.faceProb k 1) f) := by ring)
    hk_pos
  have hrhs_rw :
      (200 * (maxDegree d : ℝ) ^ 2 / (((k : ℝ) - 1) * Real.sqrt k)) *
        weightedNormSq (Y.faceProb k 1) f =
        ((200 * (maxDegree d : ℝ) ^ 2 / Real.sqrt k) *
          weightedNormSq (Y.faceProb k 1) f) / ((k : ℝ) - 1) := by
    field_simp [hk1_pos.ne', hsk_pos.ne']
  rw [hrhs_rw, le_div_iff₀' hk1_pos]
  exact hdiv

end DeepLinkExpansionMain

/-- Introductory deep link expansion theorem with universal absolute constant $C > 0$:
there exists $C > 0$ such that for any graphical degree sequence $\mathbf{d}$, any integer
$2 \le k \le m$ with $k \ge C \Delta^4$, and any $\sigma \in \mathcal{R}_{\mathbf{d}}(m - k)$,
$$\lambda_2(\mathbf{P}^{(\sigma)}) \le C \Delta^2 k^{-3/2}.$$ -/
theorem intro_link_eigenvalue_realization_complex.{u} :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] {d : V → ℕ},
        SimpleGraph.IsGraphical d →
        ∀ {k : ℕ}, 2 ≤ k → k ≤ edgeCount d →
        C * (maxDegree d : ℝ) ^ 4 ≤ (k : ℝ) →
        ∀ {σ : Finset (Sym2 V)}, σ ∈ (switchComplex d).level (edgeCount d - k) →
        ((switchComplex d).linkWalk (edgeCount d) σ).secondEigenvalue ≤
          C * (maxDegree d : ℝ) ^ 2 * (k : ℝ) ^ (-(3 / 2 : ℝ)) := by
  refine ⟨400, by norm_num, ?_⟩
  intro V _ _ d hd k hk2 hk hkC σ hσ
  have hΔ : 1 ≤ maxDegree d := one_le_maxDegree_of_edgeCount_pos (by omega)
  have hΔ_r : (1 : ℝ) ≤ (maxDegree d : ℝ) := by exact_mod_cast hΔ
  have hΔ2_le_Δ4 : (maxDegree d : ℝ) ^ 2 ≤ (maxDegree d : ℝ) ^ 4 := by
    nlinarith [sq_nonneg ((maxDegree d : ℝ) ^ 2 - 1)]
  have hkΔ_r : 10 * (maxDegree d : ℝ) ^ 2 ≤ (k : ℝ) := by linarith
  have hkΔ : 10 * maxDegree d ^ 2 ≤ k := by exact_mod_cast hkΔ_r
  have hkΔ4 : (maxDegree d : ℝ) ^ 4 / 2 ≤ (k : ℝ) := by linarith
  have hmain := link_eigenvalue_switch_complex hd hk2 hk hkΔ hkΔ4 hσ
  refine hmain.trans ?_
  have hk2_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hk_pos : 0 < (k : ℝ) := by linarith
  have hk1_pos : 0 < (k : ℝ) - 1 := by linarith
  have hsk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  -- Note (k : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / ((k : ℝ) * Real.sqrt k)
  have hrpow : (k : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / ((k : ℝ) * Real.sqrt k) := by
    rw [Real.rpow_neg hk_pos.le, ← one_div, Real.sqrt_eq_rpow]
    congr 1
    rw [← Real.rpow_one_add' hk_pos.le (by norm_num)]
    norm_num
  rw [hrpow, mul_one_div, div_le_div_iff₀ (mul_pos hk1_pos hsk_pos) (mul_pos hk_pos hsk_pos)]
  have hk_le_2k1 : (k : ℝ) ≤ 2 * ((k : ℝ) - 1) := by linarith
  nlinarith [mul_nonneg (sq_nonneg (maxDegree d : ℝ)) hsk_pos.le]

end Papers.arxiv_2610_09506

