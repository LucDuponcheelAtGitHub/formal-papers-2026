/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lies Beers, Raffaella Mulas, Jan Petr,
   "Cheeger-type inequalities for the second largest spectral gap from $1$ of the normalized
   Laplacian", arXiv:2606.08061v1, https://arxiv.org/abs/2606.08061. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08061.Basic

/-!
# Strong Cheeger, Dual Cheeger, and Combined Spectral Gap Inequalities

This module formalizes the classical strong Cheeger inequalities, the dual Cheeger inequalities,
and the characterization and combined Cheeger bounds for the second largest spectral gap from `1`
of the normalized Laplacian in Beers–Mulas–Petr (`arXiv:2606.08061v2`), all proved under standard
Lean axioms:

1. **Strong Cheeger inequalities (`\eqref{eq:Cheeger}`)**:
   `1 - √(1 - h²) ≤ λ₂ ≤ 2h` (`one_sub_sqrt_one_sub_cheegerConstant_sq_le_normLapEigenvalue_two`,
   `normLapEigenvalue_two_le_two_mul_cheegerConstant`).
2. **Dual Cheeger inequalities (`\eqref{eq:Dual-Cheeger}`)**:
   `2h̄ ≤ λₙ ≤ 1 + √(1 - (1 - h̄)²)` (`two_mul_dualCheegerConstant_le_normLapEigenvalue_last`,
   `normLapEigenvalue_last_le_one_add_sqrt_one_sub_one_sub_dualCheegerConstant_sq`), the general
   Bauer–Jost component-bipartiteness characterization `h̄ = 1 ↔ ∃ C, (G.induce C.supp).IsBipartite`
   (`dualCheegerConstant_eq_one_iff`), the connected corollary `h̄ = 1 ↔ G.IsBipartite`
   (`Connected.dualCheegerConstant_eq_one_iff`), and the disconnected $K_2 \sqcup K_3$
   counterexample (`exists_disconnected_dualCheegerConstant_eq_one_not_isBipartite`).
3. **Characterization and combined Cheeger bounds**:
   `τ = max {1 - λ₂, λₙ - 1}` (`secondLargestSpectralGap_eq_max`), monotonicity of `min`
   (`min_le_min_of_le`, `monotoneOn_min`), and `1 - √(1 - ĥ²) ≤ 1 - τ ≤ 2ĥ`
   (`one_sub_sqrt_one_sub_combinedCheegerConstant_sq_le`, `one_sub_combinedCheegerConstant_sq_eq`).

## Main declarations

- `normLapEigenvalue_two_le_two_mul_cheegerConstant`,
  `one_sub_sqrt_one_sub_cheegerConstant_sq_le_normLapEigenvalue_two`.
- `two_mul_dualCheegerConstant_le_normLapEigenvalue_last`,
  `normLapEigenvalue_last_le_one_add_sqrt_one_sub_one_sub_dualCheegerConstant_sq`,
  `dualCheegerConstant_eq_one_iff`,
  `Connected.dualCheegerConstant_eq_one_iff`,
  `exists_disconnected_dualCheegerConstant_eq_one_not_isBipartite`.
- `secondLargestSpectralGap_eq_max`, `min_le_min_of_le`, `monotoneOn_min`,
  `one_sub_sqrt_one_sub_combinedCheegerConstant_sq_le`,
  `one_sub_combinedCheegerConstant_sq_eq`.

## Source correspondence

Corresponds to Sections 2 and 3 of `Cheeger.tex` (`arXiv:2606.08061v2`):
- Remark 2.5 (`Cheeger.tex:249-253`): `dualCheegerConstant_eq_one_iff`,
  `Connected.dualCheegerConstant_eq_one_iff`.
- `\label{eq:Cheeger}`: `normLapEigenvalue_two_le_two_mul_cheegerConstant`,
  `one_sub_sqrt_one_sub_cheegerConstant_sq_le_normLapEigenvalue_two`.
- `\label{eq:Dual-Cheeger}`: `two_mul_dualCheegerConstant_le_normLapEigenvalue_last`,
  `normLapEigenvalue_last_le_one_add_sqrt_one_sub_one_sub_dualCheegerConstant_sq`.
- `\label{prop:char}`, `\label{eq:AA}`: `secondLargestSpectralGap_eq_max`.
- `\label{rmk:min}`: `min_le_min_of_le`.
- `\label{rmk:min2}`: `monotoneOn_min`.
- `\label{prop:hat}`, `\label{eq:Dual-Cheeger2}`:
  `one_sub_sqrt_one_sub_combinedCheegerConstant_sq_le`, `one_sub_combinedCheegerConstant_sq_eq`.

## Formalization Notes

See `README.md#formalization-notes`: Remark 2.5 (`Cheeger.tex:252`) states under the paper's
standing no-isolated-vertices assumption (which includes disconnected graphs) that `h̄ = 1` if and
only if `G` is bipartite, citing Bauer–Jost (2013), Theorem 3.1. For disconnected graphs without
isolated vertices (such as $K_2 \sqcup K_3$, formalized in
`exists_disconnected_dualCheegerConstant_eq_one_not_isBipartite`), `h̄ = 1` holds whenever at least
one connected component is bipartite (`dualCheegerConstant_eq_one_iff`).
-/

public section

open Finset Matrix SimpleGraph

namespace Papers.arxiv_2606_08061

/-! ### Helper Lemmas -/

section Helpers

private lemma list_telescope_prefix_sum (L : List ℝ) :
    ∀ (j : ℕ) (hj : j < L.length),
      (∑ k : Fin (L.length - 1),
        if k.val < j then L[k.val + 1]'(by omega) - L[k.val]'(by omega) else 0) =
      L[j]'hj - L[0]'(by omega) := by
  intro j
  induction j with
  | zero => intro hj; simp
  | succ m ih =>
      intro hm1
      have hm : m < L.length := by omega
      have hsplit : ∀ k : Fin (L.length - 1),
          (if k.val < m + 1 then L[k.val + 1]'(by omega) - L[k.val]'(by omega) else 0) =
            (if k.val < m then L[k.val + 1]'(by omega) - L[k.val]'(by omega) else 0) +
              if k.val = m then L[k.val + 1]'(by omega) - L[k.val]'(by omega) else 0 :=
        fun k ↦ by
          rcases lt_trichotomy k.val m with h | h | h
          · have h1 : k.val < m + 1 := by omega
            have h2 : k.val ≠ m := ne_of_lt h
            simp [h, h1, h2]
          · subst h; simp
          · have h1 : ¬ k.val < m + 1 := by omega
            have h2 : ¬ k.val < m := by omega
            have h3 : k.val ≠ m := ne_of_gt h
            simp [h1, h2, h3]
      simp_rw [hsplit, Finset.sum_add_distrib]
      rw [ih hm]
      let km : Fin (L.length - 1) := ⟨m, by omega⟩
      have hsingle : (∑ k : Fin (L.length - 1),
          if k.val = m then L[k.val + 1]'(by omega) - L[k.val]'(by omega) else 0) =
          L[m + 1]'hm1 - L[m]'hm := by
        rw [Finset.sum_eq_single km]
        · simp [km]
        · intro k _ hkne
          have hk : k.val ≠ m := fun h ↦ hkne (Fin.ext h)
          simp [hk]
        · intro hmem; exact absurd (Finset.mem_univ km) hmem
      rw [hsingle]
      ring

private lemma list_mem_strict_getElem_lt {L : List ℝ} (hpair : L.Pairwise (· < ·))
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) :
    L[i]'hi ≤ L[j]'hj ↔ i ≤ j := by
  refine ⟨fun hle ↦ ?_, fun hij ↦ ?_⟩
  · by_contra hgt
    exact (not_lt_of_ge hle) (hpair.rel_get_of_lt (by omega : j < i))
  · rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (hpair.rel_get_of_lt hlt).le

private lemma exists_weighted_median {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hV : 0 < G.vol Finset.univ) (f : V → ℝ) :
    ∃ m : ℝ,
      2 * G.vol (Finset.univ.filter fun u ↦ m < f u) ≤ G.vol Finset.univ ∧
      2 * G.vol (Finset.univ.filter fun u ↦ f u < m) ≤ G.vol Finset.univ := by
  classical
  have hne : Nonempty V := by
    by_contra h
    have h0 : G.vol Finset.univ = 0 := by
      rw [G.vol_def]
      exact Finset.sum_eq_zero fun v _ ↦ (not_nonempty_iff.mp h).elim v
    omega
  let T : Finset ℝ := Finset.univ.image f
  let Tgood : Finset ℝ :=
    T.filter fun t ↦ G.vol Finset.univ ≤ 2 * G.vol (Finset.univ.filter fun u ↦ f u ≤ t)
  have hTgood_ne : Tgood.Nonempty := by
    have hTne : T.Nonempty := Finset.univ_nonempty.image f
    let tmax := T.max' hTne
    refine ⟨tmax, Finset.mem_filter.mpr ⟨Finset.max'_mem T hTne, ?_⟩⟩
    have hall : (Finset.univ.filter fun u ↦ f u ≤ tmax) = Finset.univ :=
      Finset.filter_eq_self.mpr fun u _ ↦
        Finset.le_max' T (f u) (Finset.mem_image_of_mem f (Finset.mem_univ u))
    rw [hall]
    omega
  let m := Tgood.min' hTgood_ne
  have hm_mem : m ∈ Tgood := Finset.min'_mem Tgood hTgood_ne
  have hm_ge : G.vol Finset.univ ≤ 2 * G.vol (Finset.univ.filter fun u ↦ f u ≤ m) :=
    (Finset.mem_filter.mp hm_mem).2
  have hgt : 2 * G.vol (Finset.univ.filter fun u ↦ m < f u) ≤ G.vol Finset.univ := by
    have hcompl : (Finset.univ.filter fun u ↦ m < f u) = (Finset.univ.filter fun u ↦ f u ≤ m)ᶜ := by
      ext u; simp [not_le]
    rw [hcompl]
    have hp := G.vol_add_vol_compl (Finset.univ.filter fun u ↦ f u ≤ m)
    omega
  have hlt : 2 * G.vol (Finset.univ.filter fun u ↦ f u < m) ≤ G.vol Finset.univ := by
    by_cases hprev : (T.filter fun t ↦ t < m).Nonempty
    · let tprev := (T.filter fun t ↦ t < m).max' hprev
      have htprev_mem : tprev ∈ T.filter fun t ↦ t < m := Finset.max'_mem _ hprev
      have htprev_lt : tprev < m := (Finset.mem_filter.mp htprev_mem).2
      have htprev_not : tprev ∉ Tgood := fun hg ↦ htprev_lt.not_ge (Finset.min'_le Tgood tprev hg)
      have htprev_strict :
          2 * G.vol (Finset.univ.filter fun u ↦ f u ≤ tprev) < G.vol Finset.univ := by
        by_contra hge
        exact htprev_not
          (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp htprev_mem).1, not_lt.mp hge⟩)
      have hset :
          (Finset.univ.filter fun u ↦ f u < m) = Finset.univ.filter fun u ↦ f u ≤ tprev := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun hu ↦ Finset.le_max' _ (f u) (Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem f (Finset.mem_univ u), hu⟩),
          fun hu ↦ hu.trans_lt htprev_lt⟩
      rw [hset]
      omega
    · have hempty : (Finset.univ.filter fun u ↦ f u < m) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro u _ hfu
        exact hprev
          ⟨f u, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ u), hfu⟩⟩
      rw [hempty, G.vol_empty]
      omega
  exact ⟨m, hgt, hlt⟩

private lemma quadratic_energy_gap_le {h E G_norm : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hG : 0 < G_norm) (hsq : (h * G_norm) ^ 2 ≤ E * (2 * G_norm - E)) :
    (1 - Real.sqrt (1 - h ^ 2)) * G_norm ≤ E := by
  have h1 : (G_norm - E) ^ 2 ≤ (1 - h ^ 2) * G_norm ^ 2 := by nlinarith
  have h2 : G_norm - E ≤ Real.sqrt (1 - h ^ 2) * G_norm := by
    calc G_norm - E ≤ |G_norm - E| := le_abs_self _
      _ = Real.sqrt ((G_norm - E) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((1 - h ^ 2) * G_norm ^ 2) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt (1 - h ^ 2) * Real.sqrt (G_norm ^ 2) :=
          Real.sqrt_mul (by nlinarith) _
      _ = Real.sqrt (1 - h ^ 2) * G_norm := by rw [Real.sqrt_sq hG.le]
  linarith

private lemma two_mul_degInner_self_eq_sum_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) :
    2 * G.degInner f f =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ 2 * (f u ^ 2 + f v ^ 2), fun _ _ ↦ by ring⟩ e := by
  have hid : G.degInner f (f - G.normWalkMatrix *ᵥ f) +
      G.degInner f (f + G.normWalkMatrix *ᵥ f) = 2 * G.degInner f f := by
    rw [G.degInner_sub_right, G.degInner_add_right]; ring
  rw [← hid, G.degInner_sub_normWalkMatrix f, G.degInner_add_normWalkMatrix f,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  cases e using Sym2.ind with | _ u v => simp only [Sym2.lift_mk]; ring

end Helpers

/-! ### 1. Strong Cheeger Inequalities (`\eqref{eq:Cheeger}`) -/

section StrongCheeger

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Upper strong Cheeger inequality (`\eqref{eq:Cheeger}`): `λ₂ ≤ 2 h(G)`. -/
theorem normLapEigenvalue_two_le_two_mul_cheegerConstant [DecidableEq V]
    (hcard : 2 ≤ Fintype.card V) :
    normLapEigenvalue G ⟨1, hcard⟩ ≤ 2 * G.cheegerConstant := by
  rw [normLapEigenvalue_eq_one_sub_normAdjEigenvalue]
  exact G.one_sub_normAdjEigenvalue_one_le_two_mul_cheegerConstant hcard

/-- Lower strong Cheeger inequality (`\eqref{eq:Cheeger}`):
`1 - √(1 - h(G)²) ≤ λ₂` whenever `G` is nonempty and has no isolated vertices. -/
theorem one_sub_sqrt_one_sub_cheegerConstant_sq_le_normLapEigenvalue_two
    [DecidableEq V] [Nonempty V] (hdeg : ∀ v : V, 0 < G.degree v) :
    1 - Real.sqrt (1 - G.cheegerConstant ^ 2) ≤
      normLapEigenvalue G ⟨1, two_le_card_of_forall_degree_pos G hdeg⟩ := by
  have hcard := two_le_card_of_forall_degree_pos G hdeg
  let i₁ : Fin (Fintype.card V) := ⟨1, hcard⟩
  let μ₁ := G.normAdjEigenvalue i₁
  let lam₂ := normLapEigenvalue G i₁
  have hlam₂ : lam₂ = 1 - μ₁ := normLapEigenvalue_eq_one_sub_normAdjEigenvalue G i₁
  by_cases hconn : G.Connected
  · obtain ⟨f₀, hnorm₀, hf₀1, heig₀⟩ :=
      G.exists_normWalkMatrix_eigenvector_of_connected hconn hcard
        (i := i₁) (by dsimp [i₁]; exact Nat.zero_lt_one)
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hV : 0 < G.vol Finset.univ := G.vol_pos_of_nonempty hdeg ⟨v₀, Finset.mem_univ v₀⟩
    obtain ⟨m₀, hgt₀, hlt₀⟩ := exists_weighted_median G hV f₀
    obtain ⟨f, hnorm, hf1, heig, m, hm_le, hgt⟩ :
        ∃ f : V → ℝ, G.degNorm f = 1 ∧ G.degInner f 1 = 0 ∧
          G.normWalkMatrix *ᵥ f = μ₁ • f ∧
          ∃ m : ℝ, m ≤ 0 ∧
            2 * G.vol (Finset.univ.filter fun u ↦ m < f u) ≤ G.vol Finset.univ := by
      by_cases hm0 : m₀ ≤ 0
      · exact ⟨f₀, hnorm₀, hf₀1, heig₀, m₀, hm0, hgt₀⟩
      · refine ⟨-f₀, by simpa [degNorm_def] using hnorm₀, ?_, ?_, -m₀, by linarith, ?_⟩
        · rw [G.degInner_neg_left, hf₀1, neg_zero]
        · rw [Matrix.mulVec_neg, heig₀, smul_neg]
        · have hset : (Finset.univ.filter fun u ↦ -m₀ < (-f₀) u) =
              Finset.univ.filter fun u ↦ f₀ u < m₀ := by
            ext u; simp
          rwa [hset]
    let g : V → ℝ := fun u ↦ max (f u - m) 0
    have hg_nn : ∀ u : V, 0 ≤ g u := fun u ↦ le_max_right _ 0
    have hgg_pos : 0 < G.degInner g g := by
      refine (G.degInner_self_nonneg g).lt_of_ne' fun hg0 ↦ ?_
      have hg_zero : ∀ u : V, g u = 0 := fun u ↦
        (G.degInner_self_eq_zero_iff g).mp hg0 u (hdeg u).ne'
      have hf_le0 : ∀ u : V, f u ≤ 0 := fun u ↦ by
        have hle : f u - m ≤ 0 := (le_max_left (f u - m) 0).trans_eq (hg_zero u)
        linarith
      have hterm0 : ∀ u : V, f u * (G.degree u : ℝ) = 0 := fun u ↦ by
        have hle0 : ∀ v ∈ Finset.univ, f v * (G.degree v : ℝ) ≤ 0 := fun v _ ↦
          mul_nonpos_of_nonpos_of_nonneg (hf_le0 v) (Nat.cast_nonneg _)
        have hsum0 : ∑ v : V, f v * (G.degree v : ℝ) = 0 := by simpa [degInner_def] using hf1
        exact (Finset.sum_eq_zero_iff_of_nonpos hle0).mp hsum0 u (Finset.mem_univ u)
      have hf_zero : f = 0 := funext fun u ↦
        (mul_eq_zero.mp (hterm0 u)).resolve_right (Nat.cast_ne_zero.mpr (hdeg u).ne')
      rw [G.degNorm_def, hf_zero, G.degInner_zero_left, Real.sqrt_zero] at hnorm
      linarith
    have hlam₂_nn : 0 ≤ lam₂ := normLapEigenvalue_nonneg G i₁
    have hray : G.degInner g (g - G.normWalkMatrix *ᵥ g) ≤ lam₂ * G.degInner g g := by
      rw [G.degInner_def, G.degInner_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      by_cases hu : m < f u
      · have hgu : g u = f u - m := max_eq_left (sub_nonneg.mpr hu.le)
        have hdu : (G.degree u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg u).ne'
        have hPf : (G.normWalkMatrix *ᵥ f) u = μ₁ * f u := congrFun heig u
        have hPg : (G.normWalkMatrix *ᵥ f) u - m ≤ (G.normWalkMatrix *ᵥ g) u := by
          rw [G.normWalkMatrix_mulVec_apply, G.normWalkMatrix_mulVec_apply]
          have hm_avg : (G.degree u : ℝ)⁻¹ * ∑ _v ∈ G.neighborFinset u, m = m := by
            rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul,
              inv_mul_cancel_left₀ hdu]
          rw [← hm_avg, ← mul_sub, ← Finset.sum_sub_distrib]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ le_max_left _ _) ?_
          exact inv_nonneg.mpr (Nat.cast_nonneg _)
        have hpt : g u - (G.normWalkMatrix *ᵥ g) u ≤ lam₂ * g u := by
          have hm_term : 0 ≤ -lam₂ * m := mul_nonneg_of_nonpos_of_nonpos (by linarith) hm_le
          have hsub_mu : 1 - μ₁ = lam₂ := hlam₂.symm
          nlinarith
        have hmul := mul_le_mul_of_nonneg_left hpt (hg_nn u)
        simp only [Pi.sub_apply]
        nlinarith [Nat.cast_nonneg (α := ℝ) (G.degree u)]
      · have hgu : g u = 0 := max_eq_right (sub_nonpos.mpr (le_of_not_gt hu))
        simp [hgu]
    let E : ℝ := G.degInner g (g - G.normWalkMatrix *ᵥ g)
    have hE_eq :
        E = ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (g u - g v) ^ 2, fun _ _ ↦ by ring⟩ e :=
      G.degInner_sub_normWalkMatrix g
    have hE_add :
        (∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (g u + g v) ^ 2, fun _ _ ↦ by ring⟩ e) =
          2 * G.degInner g g - E := by
      rw [← G.degInner_add_normWalkMatrix g]
      dsimp [E]
      rw [G.degInner_sub_right, G.degInner_add_right]
      ring
    let ϕ : V → ℝ := fun u ↦ (g u) ^ 2
    have hϕ_half : 2 * G.vol (Finset.univ.filter fun u ↦ 0 < ϕ u) ≤ G.vol Finset.univ := by
      have hset : (Finset.univ.filter fun u ↦ 0 < ϕ u) = Finset.univ.filter fun u ↦ m < f u := by
        ext u
        simp only [ϕ, g, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun h ↦ ?_, fun h ↦ by rw [max_eq_left (sub_nonneg.mpr h.le)]; positivity⟩
        by_contra hle
        simp [sub_nonpos.mpr (le_of_not_gt hle)] at h
      rwa [hset]
    have hco := G.cheegerConstant_mul_degInner_le_sum_edgeFinset_abs_sub_of_nonneg
      (fun u ↦ sq_nonneg (g u)) hϕ_half
    have hϕ_inner : G.degInner ϕ 1 = G.degInner g g := by
      rw [G.degInner_def, G.degInner_def]
      exact Finset.sum_congr rfl fun u _ ↦ by simp [ϕ, sq]
    rw [hϕ_inner] at hco
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq G.edgeFinset
      (Sym2.lift ⟨fun u v ↦ |g u - g v|, fun _ _ ↦ abs_sub_comm _ _⟩)
      (Sym2.lift ⟨fun u v ↦ g u + g v, fun _ _ ↦ add_comm _ _⟩)
    have hcs1 :
        (∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u v ↦ |g u - g v|, fun _ _ ↦ abs_sub_comm _ _⟩ e *
            Sym2.lift ⟨fun u v ↦ g u + g v, fun _ _ ↦ add_comm _ _⟩ e) =
          ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ |ϕ u - ϕ v|, fun _ _ ↦ abs_sub_comm _ _⟩ e := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      cases e using Sym2.ind with | _ u v =>
        simp only [Sym2.lift_mk, ϕ]
        rw [show g u ^ 2 - g v ^ 2 = (g u - g v) * (g u + g v) by ring, abs_mul,
          abs_of_nonneg (add_nonneg (hg_nn u) (hg_nn v))]
    have hcs2 :
        (∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u v ↦ |g u - g v|, fun _ _ ↦ abs_sub_comm _ _⟩ e ^ 2) = E := by
      rw [hE_eq]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      cases e using Sym2.ind with | _ u v => simp [sq_abs]
    have hcs3 :
        (∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u v ↦ g u + g v, fun _ _ ↦ add_comm _ _⟩ e ^ 2) =
          2 * G.degInner g g - E := by
      rw [← hE_add]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      cases e using Sym2.ind with | _ u v => simp
    rw [hcs1, hcs2, hcs3] at hcs
    have hsq_le : (G.cheegerConstant * G.degInner g g) ^ 2 ≤ E * (2 * G.degInner g g - E) :=
      (pow_le_pow_left₀ (mul_nonneg G.cheegerConstant_nonneg hgg_pos.le) hco 2).trans hcs
    have hgap := quadratic_energy_gap_le G.cheegerConstant_nonneg G.cheegerConstant_le_one
      hgg_pos hsq_le
    exact le_of_mul_le_mul_right (hgap.trans hray) hgg_pos
  · rw [normLapEigenvalue_eq_one_sub_normAdjEigenvalue,
      (G.cheegerConstant_eq_zero_iff hcard hdeg).mpr hconn, zero_pow two_ne_zero, sub_zero,
      Real.sqrt_one, sub_self, (G.normAdjEigenvalue_one_eq_one_iff hcard).mpr hconn, sub_self]

end StrongCheeger

/-! ### 2. Dual Cheeger Inequalities (`\eqref{eq:Dual-Cheeger}`) -/

section DualCheeger

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma edgeCutCount_ge_edgeCountBetween_of_disjoint [DecidableEq V]
    {S₁ S₂ : Finset V} (hdisj : Disjoint S₁ S₂) :
    edgeCountBetween G S₁ S₂ ≤ G.edgeCutCount S₁ := by
  rw [← edgeCountBetween_compl, edgeCountBetween_def, edgeCountBetween_def,
    edgeFinsetBetween_def, edgeFinsetBetween_def]
  refine Finset.card_le_card fun e he ↦ ?_
  obtain ⟨heG, u, hu, s, hs, rfl⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨heG, u, hu, s,
    Finset.mem_compl.mpr (Finset.disjoint_right.mp hdisj hs), rfl⟩

private lemma edgeCountBetween_eq_sum_edgeFinset_of_disjoint [DecidableEq V]
    {A B : Finset V} (hdisj : Disjoint A B) :
    (edgeCountBetween G A B : ℝ) =
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦
        (if u ∈ A then (1 : ℝ) else 0) * (if v ∈ B then 1 else 0) +
          (if u ∈ B then (1 : ℝ) else 0) * (if v ∈ A then 1 else 0),
        fun _ _ ↦ by ring⟩ e := by
  rw [edgeCountBetween_def, edgeFinsetBetween_def, Finset.card_eq_sum_ones, Nat.cast_sum,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  cases e using Sym2.ind with | _ u v =>
    simp only [Sym2.lift_mk]
    have hiff : (∃ a ∈ A, ∃ b ∈ B, s(a, b) = s(u, v)) ↔
        (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) := by
      refine ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨ha, hb⟩
        · exact Or.inr ⟨hb, ha⟩
      · rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact ⟨u, hu, v, hv, rfl⟩
        · exact ⟨v, hv, u, hu, Sym2.eq_swap⟩
    by_cases h : ∃ a ∈ A, ∃ b ∈ B, s(a, b) = s(u, v)
    · simp only [h, ↓reduceIte]
      rcases hiff.mp h with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
      · have huB : u ∉ B := Finset.disjoint_left.mp hdisj huA
        have hvA : v ∉ A := Finset.disjoint_right.mp hdisj hvB
        simp [huA, hvB, huB, hvA]
      · have huA : u ∉ A := Finset.disjoint_right.mp hdisj huB
        have hvB : v ∉ B := Finset.disjoint_left.mp hdisj hvA
        simp [huA, hvB, huB, hvA]
    · simp only [h, ↓reduceIte]
      have hnot := not_or.mp (hiff.not.mp h)
      by_cases huA : u ∈ A
      · by_cases hvB : v ∈ B
        · exact absurd ⟨huA, hvB⟩ hnot.1
        · by_cases huB : u ∈ B
          · by_cases hvA : v ∈ A
            · exact absurd ⟨huB, hvA⟩ hnot.2
            · simp [huA, hvB, huB, hvA]
          · by_cases hvA : v ∈ A <;> simp [huA, hvB, huB, hvA]
      · by_cases huB : u ∈ B
        · by_cases hvA : v ∈ A
          · exact absurd ⟨huB, hvA⟩ hnot.2
          · by_cases hvB : v ∈ B <;> simp [huA, hvB, huB, hvA]
        · by_cases hvB : v ∈ B <;> by_cases hvA : v ∈ A <;> simp [huA, hvB, huB, hvA]

private lemma edgeCutCount_eq_sum_edgeFinset [DecidableEq V] (S : Finset V) :
    (G.edgeCutCount S : ℝ) =
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦
        |(if u ∈ S then (1 : ℝ) else 0) - (if v ∈ S then 1 else 0)|,
        fun _ _ ↦ abs_sub_comm _ _⟩ e := by
  rw [← edgeCountBetween_compl,
    edgeCountBetween_eq_sum_edgeFinset_of_disjoint G disjoint_compl_right]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  cases e using Sym2.ind with | _ u v =>
    simp only [Sym2.lift_mk, Finset.mem_compl]
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]

private lemma dual_test_energy_eq [DecidableEq V] {S₁ S₂ : Finset V} (hdisj : Disjoint S₁ S₂) :
    let f : V → ℝ := fun v ↦ if v ∈ S₁ then 1 else if v ∈ S₂ then -1 else 0
    G.degInner f f = (G.vol S₁ : ℝ) + (G.vol S₂ : ℝ) ∧
      G.degInner f (f - G.normWalkMatrix *ᵥ f) =
        (G.edgeCutCount S₁ : ℝ) + (G.edgeCutCount S₂ : ℝ) +
          2 * (edgeCountBetween G S₁ S₂ : ℝ) := by
  intro f
  refine ⟨?_, ?_⟩
  · rw [G.degInner_def, G.vol_def, G.vol_def, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_union hdisj]
    have hsub : Finset.univ.filter (fun v : V ↦ v ∈ S₁ ∪ S₂) = S₁ ∪ S₂ := by ext v; simp
    rw [← hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv1 : v ∈ S₁
    · have hv2 : v ∉ S₂ := Finset.disjoint_left.mp hdisj hv1
      simp [f, hv1, hv2]
    · by_cases hv2 : v ∈ S₂ <;> simp [f, hv1, hv2]
  · rw [G.degInner_sub_normWalkMatrix, edgeCutCount_eq_sum_edgeFinset G S₁,
      edgeCutCount_eq_sum_edgeFinset G S₂,
      edgeCountBetween_eq_sum_edgeFinset_of_disjoint G hdisj,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    cases e using Sym2.ind with | _ u v =>
      simp only [Sym2.lift_mk]
      by_cases hu1 : u ∈ S₁ <;> by_cases hv1 : v ∈ S₁ <;>
        by_cases hu2 : u ∈ S₂ <;> by_cases hv2 : v ∈ S₂
      all_goals
        try exact absurd hu2 (Finset.disjoint_left.mp hdisj hu1)
        try exact absurd hv2 (Finset.disjoint_left.mp hdisj hv1)
      all_goals simp only [f, hu1, hv1, hu2, hv2, ↓reduceIte]
      all_goals norm_num

/-- Lower dual Cheeger inequality (`\eqref{eq:Dual-Cheeger}`):
`2 h̄(G) ≤ λₙ` whenever `G` is nonempty and has no isolated vertices. -/
theorem two_mul_dualCheegerConstant_le_normLapEigenvalue_last
    [DecidableEq V] [Nonempty V] (hdeg : ∀ v : V, 0 < G.degree v) :
    2 * dualCheegerConstant G ≤
      normLapEigenvalue G ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  have hcard := two_le_card_of_forall_degree_pos G hdeg
  let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let lam_n := normLapEigenvalue G last
  have hlam_n : lam_n = 1 - G.normAdjEigenvalue last :=
    normLapEigenvalue_eq_one_sub_normAdjEigenvalue G last
  obtain ⟨p, hp_mem, hp_eq⟩ := exists_dualCheegerPairs_eq G hcard
  obtain ⟨hS₁, hS₂, hdisj⟩ := (mem_dualCheegerPairs).mp hp_mem
  let f : V → ℝ := fun v ↦ if v ∈ p.1 then 1 else if v ∈ p.2 then -1 else 0
  obtain ⟨hff, henergy⟩ := dual_test_energy_eq G hdisj
  have hcut1 : (edgeCountBetween G p.1 p.2 : ℝ) ≤ (G.edgeCutCount p.1 : ℝ) :=
    Nat.cast_le.mpr (edgeCutCount_ge_edgeCountBetween_of_disjoint G hdisj)
  have hcut2 : (edgeCountBetween G p.1 p.2 : ℝ) ≤ (G.edgeCutCount p.2 : ℝ) :=
    Nat.cast_le.mpr (edgeCountBetween_comm G p.1 p.2 ▸
      edgeCutCount_ge_edgeCountBetween_of_disjoint G hdisj.symm)
  have hray : G.degInner f (f - G.normWalkMatrix *ᵥ f) ≤ lam_n * G.degInner f f := by
    rw [G.degInner_sub_right, hlam_n, sub_mul, one_mul]
    linarith [G.normAdjEigenvalue_last_mul_degInner_le f]
  rw [hff, henergy] at hray
  have hden_pos : 0 < (G.vol p.1 : ℝ) + (G.vol p.2 : ℝ) := add_pos
    (Nat.cast_pos.mpr (G.vol_pos_of_nonempty hdeg hS₁))
    (Nat.cast_pos.mpr (G.vol_pos_of_nonempty hdeg hS₂))
  rw [← hp_eq]
  calc 2 * ((2 * (edgeCountBetween G p.1 p.2 : ℝ)) / ((G.vol p.1 : ℝ) + (G.vol p.2 : ℝ)))
      = (4 * (edgeCountBetween G p.1 p.2 : ℝ)) / ((G.vol p.1 : ℝ) + (G.vol p.2 : ℝ)) := by ring
    _ ≤ lam_n := by
        rw [div_le_iff₀ hden_pos]
        linarith

private lemma bipartite_slice_bound [DecidableEq V] {S₁ S₂ : Finset V} (hdisj : Disjoint S₁ S₂) :
    (1 - dualCheegerConstant G) * ((G.vol S₁ : ℝ) + (G.vol S₂ : ℝ)) ≤
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦
        |(if u ∈ S₁ then (1 : ℝ) else 0) - (if v ∈ S₂ then 1 else 0)| +
          |(if u ∈ S₂ then (1 : ℝ) else 0) - (if v ∈ S₁ then 1 else 0)|,
        fun _ _ ↦ by simp [abs_sub_comm, add_comm]⟩ e := by
  have hsum :
      (∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦
        |(if u ∈ S₁ then (1 : ℝ) else 0) - (if v ∈ S₂ then 1 else 0)| +
          |(if u ∈ S₂ then (1 : ℝ) else 0) - (if v ∈ S₁ then 1 else 0)|,
        fun _ _ ↦ by simp [abs_sub_comm, add_comm]⟩ e) =
        (G.vol S₁ : ℝ) + (G.vol S₂ : ℝ) - 2 * (edgeCountBetween G S₁ S₂ : ℝ) := by
    have h1 :
        (∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦
          |(if u ∈ S₁ then (1 : ℝ) else 0) - (if v ∈ S₂ then 1 else 0)| +
            |(if u ∈ S₂ then (1 : ℝ) else 0) - (if v ∈ S₁ then 1 else 0)|,
          fun _ _ ↦ by simp [abs_sub_comm, add_comm]⟩ e) =
          (∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦
            (if u ∈ S₁ then (1 : ℝ) else 0) + (if v ∈ S₁ then 1 else 0),
            fun _ _ ↦ by ring⟩ e) +
          (∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦
            (if u ∈ S₂ then (1 : ℝ) else 0) + (if v ∈ S₂ then 1 else 0),
            fun _ _ ↦ by ring⟩ e) -
          2 * (edgeCountBetween G S₁ S₂ : ℝ) := by
      rw [edgeCountBetween_eq_sum_edgeFinset_of_disjoint G hdisj, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      cases e using Sym2.ind with | _ u v =>
        simp only [Sym2.lift_mk]
        by_cases hu1 : u ∈ S₁ <;> by_cases hv1 : v ∈ S₁ <;>
          by_cases hu2 : u ∈ S₂ <;> by_cases hv2 : v ∈ S₂
        all_goals
          try exact absurd hu2 (Finset.disjoint_left.mp hdisj hu1)
          try exact absurd hv2 (Finset.disjoint_left.mp hdisj hv1)
        all_goals simp only [hu1, hv1, hu2, hv2, ↓reduceIte]
        all_goals norm_num
    have hvol_sum : ∀ S : Finset V,
        (∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦
          (if u ∈ S then (1 : ℝ) else 0) + (if v ∈ S then 1 else 0),
          fun _ _ ↦ by ring⟩ e) = (G.vol S : ℝ) := by
      intro S
      let indS : V → ℝ := fun u ↦ if u ∈ S then 1 else 0
      have h2 := two_mul_degInner_self_eq_sum_edgeFinset G indS
      have hsq_ind : ∀ u : V, indS u ^ 2 = indS u := fun u ↦ by
        by_cases hu : u ∈ S <;> simp [indS, hu]
      have hdeg_ind : G.degInner indS indS = (G.vol S : ℝ) := by
        rw [G.degInner_def, G.vol_def, Nat.cast_sum]
        have hfilt : Finset.univ.filter (· ∈ S) = S := by ext u; simp
        rw [← hfilt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases hu : u ∈ S <;> simp [indS, hu]
      rw [hdeg_ind] at h2
      have hcongr : (∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ 2 * (indS u ^ 2 + indS v ^ 2),
          fun _ _ ↦ by ring⟩ e) = 2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦
          (if u ∈ S then (1 : ℝ) else 0) + (if v ∈ S then 1 else 0),
          fun _ _ ↦ by ring⟩ e := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        cases e using Sym2.ind with | _ u v =>
          simp only [Sym2.lift_mk, hsq_ind u, hsq_ind v, indS]
      linarith
    rw [h1, hvol_sum S₁, hvol_sum S₂]
  rw [hsum]
  by_cases h1 : S₁.Nonempty
  · by_cases h2 : S₂.Nonempty
    · have hle := two_mul_edgeCountBetween_div_le_dualCheegerConstant G h1 h2 hdisj
      have hden_nn : 0 ≤ (G.vol S₁ : ℝ) + (G.vol S₂ : ℝ) :=
        add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hmul : 2 * (edgeCountBetween G S₁ S₂ : ℝ) ≤
          dualCheegerConstant G * ((G.vol S₁ : ℝ) + (G.vol S₂ : ℝ)) := by
        by_cases hden0 : (G.vol S₁ : ℝ) + (G.vol S₂ : ℝ) = 0
        · rw [hden0, mul_zero]
          have hvol1_r : (G.vol S₁ : ℝ) = 0 := by
            linarith [Nat.cast_nonneg (α := ℝ) (G.vol S₁), Nat.cast_nonneg (α := ℝ) (G.vol S₂)]
          have hvol1 : G.vol S₁ = 0 := Nat.cast_eq_zero.mp hvol1_r
          have he0 : edgeCountBetween G S₁ S₂ = 0 :=
            Nat.eq_zero_of_le_zero (hvol1 ▸ edgeCountBetween_le_vol_left G hdisj)
          simp [he0]
        · exact (div_le_iff₀ (hden_nn.lt_of_ne' hden0)).mp hle
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at h2
      subst h2
      simp only [G.vol_empty, CharP.cast_eq_zero, add_zero, edgeCountBetween_empty_right, mul_zero,
        sub_zero]
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) (sub_le_self 1 (dualCheegerConstant_nonneg G))
  · rw [Finset.not_nonempty_iff_eq_empty] at h1
    subst h1
    simp only [G.vol_empty, CharP.cast_eq_zero, zero_add, edgeCountBetween_empty_left, mul_zero,
      sub_zero]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) (sub_le_self 1 (dualCheegerConstant_nonneg G))

private lemma dual_coarea_bipartite [DecidableEq V] (f : V → ℝ) :
    (1 - dualCheegerConstant G) * G.degInner f f ≤
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦
        |(max (f u) 0) ^ 2 - (max (-f v) 0) ^ 2| +
          |(max (-f u) 0) ^ 2 - (max (f v) 0) ^ 2|,
        fun _ _ ↦ by simp [abs_sub_comm, add_comm]⟩ e := by
  let ϕp : V → ℝ := fun u ↦ (max (f u) 0) ^ 2
  let ϕm : V → ℝ := fun u ↦ (max (-f u) 0) ^ 2
  have hpm_sum : ∀ u : V, ϕp u + ϕm u = f u ^ 2 := fun u ↦ by
    rcases le_total 0 (f u) with hu | hu
    · simp [ϕp, ϕm, max_eq_left hu, max_eq_right (neg_nonpos.mpr hu)]
    · simp [ϕp, ϕm, max_eq_right hu, max_eq_left (neg_nonneg.mpr hu)]
  have hpm_zero : ∀ u : V, ϕp u = 0 ∨ ϕm u = 0 := fun u ↦ by
    rcases le_total 0 (f u) with hu | hu
    · right; simp [ϕm, max_eq_right (neg_nonpos.mpr hu)]
    · left; simp [ϕp, max_eq_right hu]
  let Sval : Finset ℝ := insert 0 (Finset.univ.image fun u ↦ f u ^ 2)
  let L : List ℝ := Sval.sort (· ≤ ·)
  have hpair : L.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    exact lt_of_le_of_ne ((Sval.pairwise_sort (· ≤ ·)).rel_get_of_lt hij)
      ((Sval.sort_nodup (· ≤ ·)).getElem_inj_iff.ne.mpr hij.ne)
  have hmem_L : ∀ x : ℝ, x ∈ L ↔ x ∈ Sval := fun x ↦ Sval.mem_sort _
  have h0_mem : (0 : ℝ) ∈ L := (hmem_L 0).mpr (Finset.mem_insert_self _ _)
  have hL_pos : 0 < L.length := List.length_pos_iff_exists_mem.mpr ⟨0, h0_mem⟩
  have hL_ge0 : ∀ x ∈ L, 0 ≤ x := fun x hx ↦ by
    rcases Finset.mem_insert.mp ((hmem_L x).mp hx) with rfl | hx_img
    · exact le_rfl
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx_img
      exact sq_nonneg _
  have hL0 : L[0]'hL_pos = 0 := by
    obtain ⟨j0, hj0_lt, hj0_eq⟩ := List.mem_iff_getElem.mp h0_mem
    have hj0_le : L[0]'hL_pos ≤ L[j0]'hj0_lt :=
      (list_mem_strict_getElem_lt hpair hL_pos hj0_lt).mpr (Nat.zero_le j0)
    rw [hj0_eq] at hj0_le
    exact le_antisymm hj0_le (hL_ge0 _ (List.getElem_mem hL_pos))
  let idx : V → {j : ℕ // j < L.length} := fun u ↦
    let hx := (hmem_L (f u ^ 2)).mpr
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ u)))
    ⟨(List.mem_iff_getElem.mp hx).choose, (List.mem_iff_getElem.mp hx).choose_spec.choose⟩
  have hidx_eq : ∀ u : V, L[(idx u).1]'(idx u).2 = f u ^ 2 := fun u ↦ by
    let hx := (hmem_L (f u ^ 2)).mpr
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ u)))
    exact (List.mem_iff_getElem.mp hx).choose_spec.choose_spec
  let Δ : Fin (L.length - 1) → ℝ := fun k ↦
    L[k.val + 1]'(by omega) - L[k.val]'(by omega)
  let S₁ : Fin (L.length - 1) → Finset V := fun k ↦
    Finset.univ.filter fun u ↦ L[k.val + 1]'(by omega) ≤ ϕp u
  let S₂ : Fin (L.length - 1) → Finset V := fun k ↦
    Finset.univ.filter fun u ↦ L[k.val + 1]'(by omega) ≤ ϕm u
  have hΔ_pos : ∀ k, 0 < Δ k := fun k ↦
    sub_pos.mpr (hpair.rel_get_of_lt (by omega : k.val < k.val + 1))
  have hdisj : ∀ k, Disjoint (S₁ k) (S₂ k) := fun k ↦
    Finset.disjoint_filter.mpr fun u _ hu1 hu2 ↦ by
      have hpos : (0 : ℝ) < L[k.val + 1]'(by omega) :=
        hL0 ▸ hpair.rel_get_of_lt (by omega : 0 < k.val + 1)
      rcases hpm_zero u with h0 | h0 <;> linarith
  have hvert_p : ∀ u : V, (∑ k : Fin (L.length - 1), if u ∈ S₁ k then Δ k else 0) = ϕp u := by
    intro u
    rcases hpm_zero u with h0 | h0
    · rw [h0]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hnot : u ∉ S₁ k := by
        simp only [S₁, h0, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
        exact hL0 ▸ hpair.rel_get_of_lt (by omega : 0 < k.val + 1)
      simp [hnot]
    · have hval : ϕp u = f u ^ 2 := by linarith [hpm_sum u]
      have hiff : ∀ k : Fin (L.length - 1), u ∈ S₁ k ↔ k.val < (idx u).1 := fun k ↦ by
        simp only [S₁, hval, Finset.mem_filter, Finset.mem_univ, true_and, ← hidx_eq u,
          list_mem_strict_getElem_lt hpair]
        omega
      have hcongr : (∑ k : Fin (L.length - 1), if u ∈ S₁ k then Δ k else 0) =
          ∑ k : Fin (L.length - 1), if k.val < (idx u).1 then Δ k else 0 :=
        Finset.sum_congr rfl fun k _ ↦ by rw [if_congr (hiff k) rfl rfl]
      rw [hcongr, list_telescope_prefix_sum L (idx u).1 (idx u).2, hidx_eq u, hL0, sub_zero, hval]
  have hvert_m : ∀ u : V, (∑ k : Fin (L.length - 1), if u ∈ S₂ k then Δ k else 0) = ϕm u := by
    intro u
    rcases hpm_zero u with h0 | h0
    · have hval : ϕm u = f u ^ 2 := by linarith [hpm_sum u]
      have hiff : ∀ k : Fin (L.length - 1), u ∈ S₂ k ↔ k.val < (idx u).1 := fun k ↦ by
        simp only [S₂, hval, Finset.mem_filter, Finset.mem_univ, true_and, ← hidx_eq u,
          list_mem_strict_getElem_lt hpair]
        omega
      have hcongr : (∑ k : Fin (L.length - 1), if u ∈ S₂ k then Δ k else 0) =
          ∑ k : Fin (L.length - 1), if k.val < (idx u).1 then Δ k else 0 :=
        Finset.sum_congr rfl fun k _ ↦ by rw [if_congr (hiff k) rfl rfl]
      rw [hcongr, list_telescope_prefix_sum L (idx u).1 (idx u).2, hidx_eq u, hL0, sub_zero, hval]
    · rw [h0]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hnot : u ∉ S₂ k := by
        simp only [S₂, h0, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
        exact hL0 ▸ hpair.rel_get_of_lt (by omega : 0 < k.val + 1)
      simp [hnot]
  have hmono_pm : ∀ (a b : V) (pa pb : V → ℝ) (Sa Sb : Fin (L.length - 1) → Finset V),
      (∀ k, Sa k = Finset.univ.filter fun u ↦ L[k.val + 1]'(by omega) ≤ pa u) →
      (∀ k, Sb k = Finset.univ.filter fun u ↦ L[k.val + 1]'(by omega) ≤ pb u) →
      (∀ u, (∑ k : Fin (L.length - 1), if u ∈ Sa k then Δ k else 0) = pa u) →
      (∀ u, (∑ k : Fin (L.length - 1), if u ∈ Sb k then Δ k else 0) = pb u) →
      (∑ k : Fin (L.length - 1),
        Δ k * |(if a ∈ Sa k then (1 : ℝ) else 0) - (if b ∈ Sb k then 1 else 0)|) =
        |pa a - pb b| := by
    intro a b pa pb Sa Sb hSa hSb hva hvb
    rcases le_total (pa a) (pb b) with hab | hab
    · have hsub : ∀ k : Fin (L.length - 1),
          |(if a ∈ Sa k then (1 : ℝ) else 0) - (if b ∈ Sb k then 1 else 0)| =
            (if b ∈ Sb k then (1 : ℝ) else 0) - (if a ∈ Sa k then 1 else 0) := fun k ↦ by
        by_cases ha : a ∈ Sa k
        · have hb : b ∈ Sb k := by
            rw [hSa] at ha; rw [hSb]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.trans hab⟩
          simp [ha, hb]
        · by_cases hb : b ∈ Sb k <;> simp [ha, hb]
      simp_rw [hsub, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, hvb b, hva a]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
    · have hsub : ∀ k : Fin (L.length - 1),
          |(if a ∈ Sa k then (1 : ℝ) else 0) - (if b ∈ Sb k then 1 else 0)| =
            (if a ∈ Sa k then (1 : ℝ) else 0) - (if b ∈ Sb k then 1 else 0) := fun k ↦ by
        by_cases hb : b ∈ Sb k
        · have ha : a ∈ Sa k := by
            rw [hSb] at hb; rw [hSa]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.trans hab⟩
          simp [ha, hb]
        · by_cases ha : a ∈ Sa k <;> simp [ha, hb]
      simp_rw [hsub, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, hva a, hvb b]
      rw [abs_of_nonneg (sub_nonneg.mpr hab)]
  have hLHS :
      (∑ k : Fin (L.length - 1),
        Δ k * ((1 - dualCheegerConstant G) * ((G.vol (S₁ k) : ℝ) + (G.vol (S₂ k) : ℝ)))) =
        (1 - dualCheegerConstant G) * G.degInner f f := by
    have hfac :
        (∑ k : Fin (L.length - 1),
          Δ k * ((1 - dualCheegerConstant G) * ((G.vol (S₁ k) : ℝ) + (G.vol (S₂ k) : ℝ)))) =
          (1 - dualCheegerConstant G) *
            ∑ k : Fin (L.length - 1), Δ k * ((G.vol (S₁ k) : ℝ) + (G.vol (S₂ k) : ℝ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfac]
    congr 1
    simp only [G.vol_def, Nat.cast_sum]
    have hswap : ∀ (S : Fin (L.length - 1) → Finset V) (p : V → ℝ),
        (∀ u, (∑ k : Fin (L.length - 1), if u ∈ S k then Δ k else 0) = p u) →
        (∑ k : Fin (L.length - 1), Δ k * ∑ u ∈ S k, (G.degree u : ℝ)) =
          ∑ u : V, p u * (G.degree u : ℝ) := by
      intro S p hp
      have h1 : ∀ k : Fin (L.length - 1),
          (Δ k * ∑ u ∈ S k, (G.degree u : ℝ)) =
            ∑ u : V, (if u ∈ S k then Δ k else 0) * (G.degree u : ℝ) := fun k ↦ by
        rw [Finset.mul_sum]
        simp_rw [ite_mul, zero_mul]
        rw [← Finset.sum_filter]
        exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
      simp_rw [h1]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [← Finset.sum_mul, hp u]
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hswap S₁ ϕp hvert_p, hswap S₂ ϕm hvert_m, ← Finset.sum_add_distrib, G.degInner_def]
    exact Finset.sum_congr rfl fun u _ ↦ by
      rw [← add_mul, hpm_sum u, sq]
  have hRHS :
      (∑ k : Fin (L.length - 1),
        Δ k * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦
          |(if u ∈ S₁ k then (1 : ℝ) else 0) - (if v ∈ S₂ k then 1 else 0)| +
            |(if u ∈ S₂ k then (1 : ℝ) else 0) - (if v ∈ S₁ k then 1 else 0)|,
          fun _ _ ↦ by simp [abs_sub_comm, add_comm]⟩ e) =
        ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ |ϕp u - ϕm v| + |ϕm u - ϕp v|,
          fun _ _ ↦ by simp [abs_sub_comm, add_comm]⟩ e := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    cases e using Sym2.ind with | _ u v =>
      simp only [Sym2.lift_mk, mul_add, Finset.sum_add_distrib]
      rw [hmono_pm u v ϕp ϕm S₁ S₂ (fun _ ↦ rfl) (fun _ ↦ rfl) hvert_p hvert_m,
        hmono_pm u v ϕm ϕp S₂ S₁ (fun _ ↦ rfl) (fun _ ↦ rfl) hvert_m hvert_p]
  have hstep := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦
    mul_le_mul_of_nonneg_left (bipartite_slice_bound G (hdisj k)) (hΔ_pos k).le
  rw [hLHS, hRHS] at hstep
  exact hstep

/-- Upper dual Cheeger inequality (`\eqref{eq:Dual-Cheeger}`):
`λₙ ≤ 1 + √(1 - (1 - h̄(G))²)` whenever `G` is nonempty and has no isolated vertices. -/
theorem normLapEigenvalue_last_le_one_add_sqrt_one_sub_one_sub_dualCheegerConstant_sq
    [DecidableEq V] [Nonempty V] (hdeg : ∀ v : V, 0 < G.degree v) :
    normLapEigenvalue G ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
      1 + Real.sqrt (1 - (1 - dualCheegerConstant G) ^ 2) := by
  have hcard := two_le_card_of_forall_degree_pos G hdeg
  let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let lam_n := normLapEigenvalue G last
  have hlam_n : lam_n = 1 - G.normAdjEigenvalue last :=
    normLapEigenvalue_eq_one_sub_normAdjEigenvalue G last
  obtain ⟨f, hnorm, heig⟩ := G.exists_normWalkMatrix_eigenvector hdeg last
  have hff : G.degInner f f = 1 := by rw [← G.degNorm_sq, hnorm, one_pow]
  let fp : V → ℝ := fun u ↦ max (f u) 0
  let fm : V → ℝ := fun u ↦ max (-f u) 0
  have hfp_nn : ∀ u, 0 ≤ fp u := fun _ ↦ le_max_right _ _
  have hfm_nn : ∀ u, 0 ≤ fm u := fun _ ↦ le_max_right _ _
  let E_sub : ℝ := ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦
    (fp u - fm v) ^ 2 + (fm u - fp v) ^ 2, fun _ _ ↦ by ring⟩ e
  let E_add : ℝ := ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦
    (fp u + fm v) ^ 2 + (fm u + fp v) ^ 2, fun _ _ ↦ by ring⟩ e
  have hE_sum : E_sub + E_add = 2 * G.degInner f f := by
    dsimp [E_sub, E_add]
    rw [← Finset.sum_add_distrib, two_mul_degInner_self_eq_sum_edgeFinset G f]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    cases e using Sym2.ind with | _ u v =>
      simp only [Sym2.lift_mk]
      have hfu : fp u ^ 2 + fm u ^ 2 = f u ^ 2 := by
        rcases le_total 0 (f u) with hu | hu
        · simp [fp, fm, max_eq_left hu, max_eq_right (neg_nonpos.mpr hu)]
        · simp [fp, fm, max_eq_right hu, max_eq_left (neg_nonneg.mpr hu)]
      have hfv : fp v ^ 2 + fm v ^ 2 = f v ^ 2 := by
        rcases le_total 0 (f v) with hv | hv
        · simp [fp, fm, max_eq_left hv, max_eq_right (neg_nonpos.mpr hv)]
        · simp [fp, fm, max_eq_right hv, max_eq_left (neg_nonneg.mpr hv)]
      linarith [show ((fp u - fm v) ^ 2 + (fm u - fp v) ^ 2) +
          ((fp u + fm v) ^ 2 + (fm u + fp v) ^ 2) =
          2 * ((fp u ^ 2 + fm u ^ 2) + (fp v ^ 2 + fm v ^ 2)) by ring]
  have hE_sub_le : E_sub ≤ (2 - lam_n) * G.degInner f f := by
    have hpt : E_sub ≤
        ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (f u + f v) ^ 2, fun _ _ ↦ by ring⟩ e := by
      refine Finset.sum_le_sum fun e _ ↦ ?_
      cases e using Sym2.ind with | _ u v =>
        simp only [Sym2.lift_mk]
        rcases le_total 0 (f u) with hu | hu <;> rcases le_total 0 (f v) with hv | hv
        · simp only [fp, fm, max_eq_left hu, max_eq_right (neg_nonpos.mpr hu),
            max_eq_left hv, max_eq_right (neg_nonpos.mpr hv)]
          nlinarith
        · simp only [fp, fm, max_eq_left hu, max_eq_right (neg_nonpos.mpr hu),
            max_eq_right hv, max_eq_left (neg_nonneg.mpr hv)]
          nlinarith
        · simp only [fp, fm, max_eq_right hu, max_eq_left (neg_nonneg.mpr hu),
            max_eq_left hv, max_eq_right (neg_nonpos.mpr hv)]
          nlinarith
        · simp only [fp, fm, max_eq_right hu, max_eq_left (neg_nonneg.mpr hu),
            max_eq_right hv, max_eq_left (neg_nonneg.mpr hv)]
          nlinarith
    have heig_add : G.degInner f (f + G.normWalkMatrix *ᵥ f) = (2 - lam_n) * G.degInner f f := by
      rw [G.degInner_add_right, heig, G.degInner_smul_right, hlam_n]
      ring
    rwa [← G.degInner_add_normWalkMatrix f, heig_add] at hpt
  have hco := dual_coarea_bipartite G f
  let A : Sym2 V → ℝ := Sym2.lift ⟨fun u v ↦
    Real.sqrt ((fp u - fm v) ^ 2 + (fm u - fp v) ^ 2),
    fun _ _ ↦ by dsimp only; rw [add_comm]; congr 1; ring⟩
  let B : Sym2 V → ℝ := Sym2.lift ⟨fun u v ↦
    Real.sqrt ((fp u + fm v) ^ 2 + (fm u + fp v) ^ 2),
    fun _ _ ↦ by dsimp only; rw [add_comm]; congr 1; ring⟩
  have hco_cs : (1 - dualCheegerConstant G) * G.degInner f f ≤
      ∑ e ∈ G.edgeFinset, A e * B e := by
    refine hco.trans (Finset.sum_le_sum fun e _ ↦ ?_)
    cases e using Sym2.ind with | _ u v =>
      simp only [Sym2.lift_mk, A, B]
      have h1 : |fp u ^ 2 - fm v ^ 2| = |fp u - fm v| * (fp u + fm v) := by
        rw [show fp u ^ 2 - fm v ^ 2 = (fp u - fm v) * (fp u + fm v) by ring, abs_mul,
          abs_of_nonneg (add_nonneg (hfp_nn u) (hfm_nn v))]
      have h2 : |fm u ^ 2 - fp v ^ 2| = |fm u - fp v| * (fm u + fp v) := by
        rw [show fm u ^ 2 - fp v ^ 2 = (fm u - fp v) * (fm u + fp v) by ring, abs_mul,
          abs_of_nonneg (add_nonneg (hfm_nn u) (hfp_nn v))]
      rw [h1, h2, ← Real.sqrt_mul (by positivity)]
      have hsq_ab : (|fp u - fm v| * (fp u + fm v) + |fm u - fp v| * (fm u + fp v)) ^ 2 ≤
          ((fp u - fm v) ^ 2 + (fm u - fp v) ^ 2) *
            ((fp u + fm v) ^ 2 + (fm u + fp v) ^ 2) := by
        rw [← sq_abs (fp u - fm v), ← sq_abs (fm u - fp v)]
        nlinarith [sq_nonneg (|fp u - fm v| * (fm u + fp v) - |fm u - fp v| * (fp u + fm v))]
      calc |fp u - fm v| * (fp u + fm v) + |fm u - fp v| * (fm u + fp v)
          ≤ Real.sqrt ((|fp u - fm v| * (fp u + fm v) +
              |fm u - fp v| * (fm u + fp v)) ^ 2) := Real.le_sqrt_of_sq_le le_rfl
        _ ≤ Real.sqrt (((fp u - fm v) ^ 2 + (fm u - fp v) ^ 2) *
              ((fp u + fm v) ^ 2 + (fm u + fp v) ^ 2)) := Real.sqrt_le_sqrt hsq_ab
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq G.edgeFinset A B
  have hA_sq : (∑ e ∈ G.edgeFinset, A e ^ 2) = E_sub := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    cases e using Sym2.ind with | _ u v =>
      simp only [Sym2.lift_mk, A]
      exact Real.sq_sqrt (by positivity)
  have hB_sq : (∑ e ∈ G.edgeFinset, B e ^ 2) = E_add := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    cases e using Sym2.ind with | _ u v =>
      simp only [Sym2.lift_mk, B]
      exact Real.sq_sqrt (by positivity)
  have hE_add_eq : E_add = 2 * G.degInner f f - E_sub := by linarith
  rw [hA_sq, hB_sq, hE_add_eq] at hcs
  have h1m_nn : 0 ≤ 1 - dualCheegerConstant G := sub_nonneg.mpr (dualCheegerConstant_le_one G)
  have h1m_le : 1 - dualCheegerConstant G ≤ 1 := sub_le_self 1 (dualCheegerConstant_nonneg G)
  have hsq_le : ((1 - dualCheegerConstant G) * G.degInner f f) ^ 2 ≤
      E_sub * (2 * G.degInner f f - E_sub) :=
    (pow_le_pow_left₀ (mul_nonneg h1m_nn (G.degInner_self_nonneg f)) hco_cs 2).trans hcs
  have hgap := quadratic_energy_gap_le h1m_nn h1m_le (by linarith : 0 < G.degInner f f) hsq_le
  rw [hff, mul_one] at hgap hE_sub_le
  change lam_n ≤ 1 + Real.sqrt (1 - (1 - dualCheegerConstant G) ^ 2)
  linarith

/-- On any nonempty finite graph without isolated vertices, `h̄(G) = 1` if and only if `G` has at
least one bipartite connected component (Bauer–Jost 2013, Theorem 3.1; sharp general form of
Remark 2.5 in `Cheeger.tex:252`). -/
theorem dualCheegerConstant_eq_one_iff
    [DecidableEq V] [Nonempty V] (hdeg : ∀ v : V, 0 < G.degree v) :
    dualCheegerConstant G = 1 ↔
      ∃ C : G.ConnectedComponent, (G.induce C.supp).IsBipartite := by
  let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hlam_n : normLapEigenvalue G last = 1 - G.normAdjEigenvalue last :=
    normLapEigenvalue_eq_one_sub_normAdjEigenvalue G last
  constructor
  · intro h1
    have hlo := two_mul_dualCheegerConstant_le_normLapEigenvalue_last G hdeg
    have hhi := normLapEigenvalue_le_two G last
    have hlast_eq : G.normAdjEigenvalue last = -1 := by linarith
    obtain ⟨C, _, hCbip⟩ := G.normAdjEigenvalue_last_eq_neg_one_iff.mp hlast_eq
    exact ⟨C, hCbip⟩
  · rintro ⟨C, hCbip⟩
    obtain ⟨u, hu⟩ := C.nonempty_supp
    have hlast_eq : G.normAdjEigenvalue last = -1 :=
      G.normAdjEigenvalue_last_eq_neg_one_iff.mpr ⟨C, ⟨u, hu, hdeg u⟩, hCbip⟩
    have hhi :=
      normLapEigenvalue_last_le_one_add_sqrt_one_sub_one_sub_dualCheegerConstant_sq G hdeg
    have hsqrt_ge : 1 ≤ Real.sqrt (1 - (1 - dualCheegerConstant G) ^ 2) := by linarith
    have h1m_nn : 0 ≤ 1 - dualCheegerConstant G := sub_nonneg.mpr (dualCheegerConstant_le_one G)
    have h1m_le : 1 - dualCheegerConstant G ≤ 1 := sub_le_self 1 (dualCheegerConstant_nonneg G)
    have hrad_nn : 0 ≤ 1 - (1 - dualCheegerConstant G) ^ 2 := by nlinarith
    have hsq : 1 ^ 2 ≤ Real.sqrt (1 - (1 - dualCheegerConstant G) ^ 2) ^ 2 :=
      pow_le_pow_left₀ zero_le_one hsqrt_ge 2
    rw [Real.sq_sqrt hrad_nn] at hsq
    nlinarith

/-- On any connected graph with at least two vertices, `h̄(G) = 1` if and only if `G` is
bipartite. -/
theorem Connected.dualCheegerConstant_eq_one_iff
    [DecidableEq V] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    dualCheegerConstant G = 1 ↔ G.IsBipartite := by
  have : Nonempty V := hconn.nonempty
  have hdeg : ∀ v : V, 0 < G.degree v := fun v ↦ by
    obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) v
    obtain ⟨p⟩ := hconn v w
    cases p with
    | nil => exact absurd rfl hw
    | cons hadj _ =>
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨_, (G.mem_neighborFinset _ _).mpr hadj⟩
  let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hlam_n : normLapEigenvalue G last = 1 - G.normAdjEigenvalue last :=
    normLapEigenvalue_eq_one_sub_normAdjEigenvalue G last
  constructor
  · intro h1
    have hlo := two_mul_dualCheegerConstant_le_normLapEigenvalue_last G hdeg
    have hhi := normLapEigenvalue_le_two G last
    have hlast_eq : G.normAdjEigenvalue last = -1 := by linarith
    exact (hconn.normAdjEigenvalue_last_eq_neg_one_iff hcard).mp hlast_eq
  · intro hbip
    have hlast_eq : G.normAdjEigenvalue last = -1 :=
      (hconn.normAdjEigenvalue_last_eq_neg_one_iff hcard).mpr hbip
    have hhi :=
      normLapEigenvalue_last_le_one_add_sqrt_one_sub_one_sub_dualCheegerConstant_sq G hdeg
    have hsqrt_ge : 1 ≤ Real.sqrt (1 - (1 - dualCheegerConstant G) ^ 2) := by linarith
    have h1m_nn : 0 ≤ 1 - dualCheegerConstant G := sub_nonneg.mpr (dualCheegerConstant_le_one G)
    have h1m_le : 1 - dualCheegerConstant G ≤ 1 := sub_le_self 1 (dualCheegerConstant_nonneg G)
    have hrad_nn : 0 ≤ 1 - (1 - dualCheegerConstant G) ^ 2 := by nlinarith
    have hsq : 1 ^ 2 ≤ Real.sqrt (1 - (1 - dualCheegerConstant G) ^ 2) ^ 2 :=
      pow_le_pow_left₀ zero_le_one hsqrt_ge 2
    rw [Real.sq_sqrt hrad_nn] at hsq
    nlinarith

private def k2DisjointK3 : SimpleGraph (Fin 5) where
  Adj u v := s(u, v) = s(0, 1) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(2, 4) ∨ s(u, v) = s(3, 4)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun u ↦ by fin_cases u <;> decide⟩

private instance instDecidableRelK2DisjointK3Adj : DecidableRel k2DisjointK3.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (s(u, v) = s(0, 1) ∨ s(u, v) = s(2, 3) ∨
    s(u, v) = s(2, 4) ∨ s(u, v) = s(3, 4)))

/-- Counterexample ($G = K_2 \sqcup K_3$ on `Fin 5`) to the disconnected case of Remark 2.5
(`Cheeger.tex:252`): every vertex of `G` has positive degree and `dualCheegerConstant G = 1`, yet
`G` is not bipartite. -/
theorem exists_disconnected_dualCheegerConstant_eq_one_not_isBipartite :
    ∃ (G : SimpleGraph (Fin 5)) (_ : DecidableRel G.Adj),
      (∀ v : Fin 5, 0 < G.degree v) ∧
      dualCheegerConstant G = 1 ∧
      ¬ G.IsBipartite := by
  refine ⟨k2DisjointK3, instDecidableRelK2DisjointK3Adj, ?_, ?_, ?_⟩
  · decide
  · refine le_antisymm (dualCheegerConstant_le_one k2DisjointK3) ?_
    have hle := two_mul_edgeCountBetween_div_le_dualCheegerConstant k2DisjointK3
      (S₁ := ({0} : Finset (Fin 5))) (S₂ := ({1} : Finset (Fin 5)))
      (Finset.singleton_nonempty 0) (Finset.singleton_nonempty 1) (by decide)
    have he : edgeCountBetween k2DisjointK3 ({0} : Finset (Fin 5)) {1} = 1 := by
      rw [edgeCountBetween_singleton_left]
      decide
    have hv0 : k2DisjointK3.vol ({0} : Finset (Fin 5)) = 1 := by decide
    have hv1 : k2DisjointK3.vol ({1} : Finset (Fin 5)) = 1 := by decide
    rw [he, hv0, hv1] at hle
    exact (by norm_num : (1 : ℝ) ≤ (2 * (1 : ℕ)) / ((1 : ℕ) + (1 : ℕ))).trans hle
  · rintro ⟨f⟩
    have h23 := Fin.val_ne_of_ne (f.valid (v := 2) (w := 3) (by decide))
    have h24 := Fin.val_ne_of_ne (f.valid (v := 2) (w := 4) (by decide))
    have h34 := Fin.val_ne_of_ne (f.valid (v := 3) (w := 4) (by decide))
    have := (f 2).isLt; have := (f 3).isLt; have := (f 4).isLt
    omega

end DualCheeger

/-! ### 3. Characterization of `τ` and Combined Cheeger Bounds -/

section SpectralGapAndHat

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Characterization of the second largest spectral distance from `1`:
`τ(G) = max {1 - λ₂, λₙ - 1}` on any nonempty graph without isolated vertices. -/
theorem secondLargestSpectralGap_eq_max
    [DecidableEq V] [Nonempty V] (hdeg : ∀ v : V, 0 < G.degree v) :
    secondLargestSpectralGap G =
      max (1 - normLapEigenvalue G ⟨1, two_le_card_of_forall_degree_pos G hdeg⟩)
        (normLapEigenvalue G
          ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ - 1) := by
  have hcard := two_le_card_of_forall_degree_pos G hdeg
  let i₁ : Fin (Fintype.card V) := ⟨1, hcard⟩
  let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hlast_gt : 1 < normLapEigenvalue G last := one_lt_normLapEigenvalue_last G hdeg
  have habs_last : |1 - normLapEigenvalue G last| = normLapEigenvalue G last - 1 := by
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlast_gt)]
  refine le_antisymm ?_ ?_
  · obtain ⟨i, hi_pos, hi_eq⟩ :=
      exists_abs_one_sub_normLapEigenvalue_eq_secondLargestSpectralGap G hcard
    rw [← hi_eq]
    have hlow : i₁ ≤ i := Fin.mk_le_mk.mpr hi_pos
    have hhigh : i ≤ last := Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.is_lt)
    have hle1 : 1 - normLapEigenvalue G i ≤ 1 - normLapEigenvalue G i₁ :=
      sub_le_sub_left (normLapEigenvalue_mono G hlow) 1
    have hle2 : normLapEigenvalue G i - 1 ≤ normLapEigenvalue G last - 1 :=
      sub_le_sub_right (normLapEigenvalue_mono G hhigh) 1
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · linarith [le_max_right (1 - normLapEigenvalue G i₁) (normLapEigenvalue G last - 1)]
    · exact hle1.trans (le_max_left _ _)
  · refine max_le ?_ ?_
    · exact (le_abs_self _).trans
        (abs_one_sub_normLapEigenvalue_le_secondLargestSpectralGap G (i := i₁) Nat.zero_lt_one)
    · rw [← habs_last]
      exact abs_one_sub_normLapEigenvalue_le_secondLargestSpectralGap G
        (i := last) (by dsimp [last]; omega)

/-- Monotonicity of `min` in both arguments. -/
theorem min_le_min_of_le {α : Type*} [LinearOrder α] {a b A B : α}
    (ha : a ≤ A) (hb : b ≤ B) : min a b ≤ min A B :=
  le_min ((min_le_left a b).trans ha) ((min_le_right a b).trans hb)

/-- A function monotone on `s` commutes with `min` on elements of `s`. -/
theorem monotoneOn_min {α β : Type*} [LinearOrder α] [LinearOrder β]
    {s : Set α} {f : α → β} (hf : MonotoneOn f s) {a b : α} (ha : a ∈ s) (hb : b ∈ s) :
    min (f a) (f b) = f (min a b) := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, min_eq_left (hf ha hb hab)]
  · rw [min_eq_right hba, min_eq_right (hf hb ha hba)]

/-- Combined Cheeger bounds for `1 - τ`:
`1 - √(1 - ĥ²) ≤ 1 - τ ≤ 2 ĥ`. -/
theorem one_sub_sqrt_one_sub_combinedCheegerConstant_sq_le
    [DecidableEq V] [Nonempty V] (hdeg : ∀ v : V, 0 < G.degree v) :
    1 - Real.sqrt (1 - combinedCheegerConstant G ^ 2) ≤ 1 - secondLargestSpectralGap G ∧
      1 - secondLargestSpectralGap G ≤ 2 * combinedCheegerConstant G := by
  have hcard := two_le_card_of_forall_degree_pos G hdeg
  let i₁ : Fin (Fintype.card V) := ⟨1, hcard⟩
  let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have htau : 1 - secondLargestSpectralGap G =
      min (normLapEigenvalue G i₁) (2 - normLapEigenvalue G last) := by
    rw [secondLargestSpectralGap_eq_max G hdeg]
    rcases le_total (1 - normLapEigenvalue G i₁) (normLapEigenvalue G last - 1) with h | h
    · rw [max_eq_right h, min_eq_right (by linarith)]
      ring
    · rw [max_eq_left h, min_eq_left (by linarith)]
      ring
  have hcheeg_lo := one_sub_sqrt_one_sub_cheegerConstant_sq_le_normLapEigenvalue_two G hdeg
  have hcheeg_hi := normLapEigenvalue_two_le_two_mul_cheegerConstant G hcard
  have hdual_lo := two_mul_dualCheegerConstant_le_normLapEigenvalue_last G hdeg
  have hdual_hi :=
    normLapEigenvalue_last_le_one_add_sqrt_one_sub_one_sub_dualCheegerConstant_sq G hdeg
  have hdual2_lo :
      1 - Real.sqrt (1 - (1 - dualCheegerConstant G) ^ 2) ≤ 2 - normLapEigenvalue G last := by
    linarith
  have hdual2_hi :
      2 - normLapEigenvalue G last ≤ 2 * (1 - dualCheegerConstant G) := by
    linarith
  refine ⟨?_, ?_⟩
  · let φ : ℝ → ℝ := fun x ↦ 1 - Real.sqrt (1 - x ^ 2)
    have hφ_mono : MonotoneOn φ (Set.Icc 0 1) := by
      intro x hx y hy hxy
      dsimp [φ]
      have hsq : x ^ 2 ≤ y ^ 2 := by nlinarith [hx.1, hy.1]
      exact sub_le_sub_left (Real.sqrt_le_sqrt (by linarith)) 1
    have hh_mem : G.cheegerConstant ∈ Set.Icc 0 1 :=
      ⟨G.cheegerConstant_nonneg, G.cheegerConstant_le_one⟩
    have hhb_mem : 1 - dualCheegerConstant G ∈ Set.Icc 0 1 :=
      ⟨sub_nonneg.mpr (dualCheegerConstant_le_one G),
        sub_le_self 1 (dualCheegerConstant_nonneg G)⟩
    have hmin_eq :
        min (φ G.cheegerConstant) (φ (1 - dualCheegerConstant G)) =
          φ (combinedCheegerConstant G) := by
      rw [combinedCheegerConstant_def]
      exact monotoneOn_min hφ_mono hh_mem hhb_mem
    rw [htau]
    exact hmin_eq.symm.trans_le (min_le_min_of_le hcheeg_lo hdual2_lo)
  · rw [htau, combinedCheegerConstant_def, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    exact min_le_min_of_le hcheeg_hi hdual2_hi

/-- Combined Cheeger bounds for `τ` (`\label{prop:hat}`, equivalent form):
`1 - 2 ĥ ≤ τ ≤ √(1 - ĥ²)`. -/
theorem one_sub_combinedCheegerConstant_sq_eq
    [DecidableEq V] [Nonempty V] (hdeg : ∀ v : V, 0 < G.degree v) :
    1 - 2 * combinedCheegerConstant G ≤ secondLargestSpectralGap G ∧
      secondLargestSpectralGap G ≤ Real.sqrt (1 - combinedCheegerConstant G ^ 2) := by
  obtain ⟨h1, h2⟩ := one_sub_sqrt_one_sub_combinedCheegerConstant_sq_le G hdeg
  exact ⟨by linarith, by linarith⟩

end SpectralGapAndHat

end Papers.arxiv_2606_08061
