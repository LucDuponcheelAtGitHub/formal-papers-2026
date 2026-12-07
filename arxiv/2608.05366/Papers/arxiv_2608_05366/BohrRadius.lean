module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel M. Pellegrino, Anselmo Raposo Junior,
   "Subexponential Bohnenblust-Hille Inequalities on Finite Cyclic Groups", arXiv:2608.05366v2,
   https://arxiv.org/abs/2608.05366v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_05366.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import PaperLib.Analysis.BanachUniversality.Hoeffding
import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import PaperLib.Combinatorics.Enumerative.BinomialAsymptotics

/-!
# Interaction Bohr Radius and Sidon Constants on Finite Cyclic Groups

This module formalizes Section 6 of Pellegrino and Raposo (`arXiv:2608.05366`), establishing the
exact interaction-layer Bohr radius $R_{N,q}^{(d)}$, its equivalence with the layer Sidon
constant $S_{N,q}^{(d)}$, the Kahane--Salem--Zygmund random-sign estimate via Hoeffding's
inequality, the two-sided non-asymptotic Bohr-radius bounds, the general $d = o(N)$ asymptotic
formula, and the two contrasting regimes $\log N = o(d)$ and $d \sim \tau \log N$.

## Main declarations

* `layerCard`, `card_interactionOrder_eq`: exact cardinality
  $\mathcal N_{N,q}^{(d)} = \binom{N}{d}(q-1)^d$ of the $d$th interaction layer.
* `layerBohrRadius`, `layerSidonConst`, `one_le_layerSidonConst`,
  `layerBohrRadius_eq_layerSidonConst_rpow`: layer Bohr radius $R_{N,q}^{(d)}$, layer Sidon
  constant $S_{N,q}^{(d)} \ge 1$, and $R_{N,q}^{(d)} = (S_{N,q}^{(d)})^{-1/d}$.
* `layer_kahane_salem_zygmund`: existence of signs $\varepsilon_\alpha \in \{-1, 1\}$ with
  $\|\sum_{|\mathrm{supp}(\alpha)|=d} \varepsilon_\alpha x^\alpha\|_\infty \le
  2\sqrt{\mathcal N_{N,q}^{(d)}(N\log q + \log 8)}$.
* `interaction_bohr_radius_bounds`, `interaction_bohr_radius_asymptotic`: two-sided bounds and
  general asymptotic $R_{N,q}^{(d)} = (1 + o(1)) N^{1/(2d)}\sqrt{d/(e(q-1)N)}$.
* `bohr_complementary_regimes`, `bohr_critical_scale`: specialization to $\log N = o(d)$,
  $d \sim \tau\log N$, and the critical scale $d \sim \log N$.

## Source correspondence

* `DOC-20260820-WA0036_final_black_no_ref_thanks.tex`:
  `\label{sec:bohr}`, `\label{eq:bohr-radius-definition}`, `\label{eq:layer-sidon-definition}`,
  `\label{eq:bohr-sidon-identity}`, `\label{lem:layer-KSZ}`, `\label{eq:layer-KSZ}`,
  `\label{thm:bohr-radius}`, `\label{eq:bohr-two-sided}`, `\label{eq:bohr-general-regime}`,
  `\label{eq:bohr-general-asymptotic}`, `\label{cor:bohr-complementary-regimes}`,
  `\label{eq:bohr-critical-scale}`.
-/

namespace Papers.arxiv_2608_05366

public section

noncomputable section

open Filter Finset
open scoped BigOperators Topology Papers.arxiv_2608_05366

/-! ### Exact interaction-layer cardinality and Bohr/Sidon definitions -/

/-- Cardinality `N_{N,q}^{(d)} = choose N d * (q - 1)^d` of the `d`th interaction layer. -/
def layerCard (N q d : ℕ) : ℕ := N.choose d * (q - 1) ^ d

lemma layerCard_def (N q d : ℕ) : layerCard N q d = N.choose d * (q - 1) ^ d := by rfl

lemma layerCard_pos {N q d : ℕ} (hq : 2 ≤ q) (hdN : d ≤ N) : 0 < layerCard N q d := by
  rw [layerCard_def]
  exact Nat.mul_pos (Nat.choose_pos hdN) (pow_pos (by omega) d)

private lemma eq_fin_cast_fun {N q : ℕ} {S T : Finset (Fin N)}
    (v : S → {u : ZMod q // u ≠ 0}) (hTS : T = S) :
    (fun (j : T) ↦ (⟨if hj : j.1 ∈ S then (v ⟨j.1, hj⟩).1 else 0, by
      have hj : j.1 ∈ S := hTS ▸ j.2
      simp only [hj, ↓reduceDIte]
      exact (v ⟨j.1, hj⟩).2⟩ : {u : ZMod q // u ≠ 0})) ≍ v := by
  subst hTS
  refine heq_of_eq (funext fun j ↦ Subtype.ext ?_)
  dsimp only
  split_ifs with hj
  · rfl
  · exact absurd j.2 hj

private def layerEquivSigma (N q d : ℕ) :
    {α : Fin N → ZMod q // interactionOrder α = d} ≃
      Σ S : {S : Finset (Fin N) // S.card = d}, (S.1 → {u : ZMod q // u ≠ 0}) where
  toFun α :=
    ⟨⟨charSupp α.1, (interactionOrder_def α.1).symm.trans α.2⟩,
      fun j ↦ ⟨α.1 j, mem_charSupp.mp j.2⟩⟩
  invFun p :=
    ⟨fun j ↦ if hj : j ∈ p.1.1 then (p.2 ⟨j, hj⟩).1 else 0, by
      have hsupp : charSupp (fun j ↦ if hj : j ∈ p.1.1 then (p.2 ⟨j, hj⟩).1 else 0) = p.1.1 := by
        ext j
        rw [mem_charSupp]
        split_ifs with hj
        · exact ⟨fun _ ↦ hj, fun _ ↦ (p.2 ⟨j, hj⟩).2⟩
        · exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h hj⟩
      rw [interactionOrder_def, hsupp]
      exact p.1.2⟩
  left_inv α := by
    ext j
    change (if hj : j ∈ charSupp α.1 then α.1 j else 0) = α.1 j
    split_ifs with hj
    · rfl
    · rw [mem_charSupp, not_not] at hj
      exact hj.symm
  right_inv p := by
    rcases p with ⟨⟨S, hS⟩, v⟩
    have hsupp : charSupp (fun j ↦ if hj : j ∈ S then (v ⟨j, hj⟩).1 else 0) = S := by
      ext j
      rw [mem_charSupp]
      split_ifs with hj
      · exact ⟨fun _ ↦ hj, fun _ ↦ (v ⟨j, hj⟩).2⟩
      · exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h hj⟩
    refine Sigma.ext (Subtype.ext hsupp) ?_
    exact eq_fin_cast_fun v hsupp

/-- The number of characters `α ∈ (ZMod q)^N` with `interactionOrder α = d` equals
`layerCard N q d = choose N d * (q - 1)^d`. -/
theorem card_interactionOrder_eq (N q d : ℕ) [NeZero q] :
    (Finset.univ.filter (fun α : Fin N → ZMod q ↦ interactionOrder α = d)).card =
      layerCard N q d := by
  rw [← Fintype.card_subtype, Fintype.card_congr (layerEquivSigma N q d), Fintype.card_sigma]
  have hfiber : ∀ S : {S : Finset (Fin N) // S.card = d},
      Fintype.card (S.1 → {u : ZMod q // u ≠ 0}) = (q - 1) ^ d := by
    intro S
    rw [Fintype.card_fun, Fintype.card_coe, S.2, Fintype.card_subtype_compl, ZMod.card,
      Fintype.card_unique]
  simp_rw [hfiber, Finset.sum_const, smul_eq_mul, layerCard_def]
  have hsub : (Finset.univ : Finset (Finset (Fin N))).filter (fun S ↦ S.card = d) =
      Finset.powersetCard d Finset.univ := by
    ext S
    simp [Finset.mem_powersetCard]
  have hcardS : Fintype.card {S : Finset (Fin N) // S.card = d} = N.choose d := by
    rw [Fintype.card_subtype, hsub, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [Finset.card_univ, hcardS]

/-- The interaction Bohr radius `R_{N,q}^{(d)}` of the `d`th interaction layer
(`\label{eq:bohr-radius-definition}`). -/
def layerBohrRadius (N q d : ℕ) [NeZero q] : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ r ≤ 1 ∧
    ∀ f : (Fin N → CyclicGroup q) → ℂ, HasExactInteractionOrder d f →
      r ^ d * ∑ α : Fin N → ZMod q, ‖fourierCoeff f α‖ ≤ cyclicSupNorm f}

/-- The Sidon constant `S_{N,q}^{(d)}` of the exact `d`th interaction layer
(`\label{eq:layer-sidon-definition}`). -/
def layerSidonConst (N q d : ℕ) [NeZero q] : ℝ :=
  sSup {C : ℝ | ∃ f : (Fin N → CyclicGroup q) → ℂ,
    f ≠ 0 ∧ HasExactInteractionOrder d f ∧
      C = (∑ α : Fin N → ZMod q, ‖fourierCoeff f α‖) / cyclicSupNorm f}

lemma layerBohrRadius_def (N q d : ℕ) [NeZero q] :
    layerBohrRadius N q d =
      sSup {r : ℝ | 0 ≤ r ∧ r ≤ 1 ∧
        ∀ f : (Fin N → CyclicGroup q) → ℂ, HasExactInteractionOrder d f →
          r ^ d * ∑ α : Fin N → ZMod q, ‖fourierCoeff f α‖ ≤ cyclicSupNorm f} := by rfl

lemma layerSidonConst_def (N q d : ℕ) [NeZero q] :
    layerSidonConst N q d =
      sSup {C : ℝ | ∃ f : (Fin N → CyclicGroup q) → ℂ,
        f ≠ 0 ∧ HasExactInteractionOrder d f ∧
          C = (∑ α : Fin N → ZMod q, ‖fourierCoeff f α‖) / cyclicSupNorm f} := by rfl

private lemma exists_char_with_interactionOrder {N q d : ℕ} [NeZero q] (hq : 2 ≤ q) (hdN : d ≤ N) :
    ∃ α : Fin N → ZMod q, interactionOrder α = d := by
  have hpos : 0 < (Finset.univ.filter (fun α : Fin N → ZMod q ↦ interactionOrder α = d)).card := by
    rw [card_interactionOrder_eq]
    exact layerCard_pos hq hdN
  obtain ⟨α, hα⟩ := Finset.card_pos.mp hpos
  exact ⟨α, (Finset.mem_filter.mp hα).2⟩

private lemma bddAbove_layerSidonSet (N q d : ℕ) [NeZero q] :
    BddAbove {C : ℝ | ∃ f : (Fin N → CyclicGroup q) → ℂ,
      f ≠ 0 ∧ HasExactInteractionOrder d f ∧
        C = (∑ α : Fin N → ZMod q, ‖fourierCoeff f α‖) / cyclicSupNorm f} := by
  refine ⟨(layerCard N q d : ℝ), ?_⟩
  rintro C ⟨f, hf0, hf_layer, rfl⟩
  have hsup_pos : 0 < cyclicSupNorm f :=
    lt_of_le_of_ne (cyclicSupNorm_nonneg f)
      (Ne.symm (mt (cyclicSupNorm_eq_zero_iff f).mp hf0))
  rw [div_le_iff₀ hsup_pos]
  let L : Finset (Fin N → ZMod q) :=
    Finset.univ.filter (fun α : Fin N → ZMod q ↦ interactionOrder α = d)
  have hsum_eq : ∑ α : Fin N → ZMod q, ‖fourierCoeff f α‖ = ∑ α ∈ L, ‖fourierCoeff f α‖ := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun α _ hnot ↦ ?_
    have hne : interactionOrder α ≠ d := fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rw [HasExactInteractionOrder_def] at hf_layer
    rw [hf_layer α hne, norm_zero]
  have hcoeff_le : ∀ α : Fin N → ZMod q, ‖fourierCoeff f α‖ ≤ cyclicSupNorm f := by
    intro α
    rw [fourierCoeff_def, cyclicExpect_def, norm_div, norm_pow, Complex.norm_natCast]
    have hq_pos : (0 : ℝ) < (q : ℝ) ^ N := pow_pos (Nat.cast_pos.mpr (NeZero.pos q)) N
    rw [div_le_iff₀ hq_pos]
    calc ‖∑ x : Fin N → CyclicGroup q, f x * star (cyclicChar α x)‖
        ≤ ∑ x : Fin N → CyclicGroup q, ‖f x * star (cyclicChar α x)‖ := norm_sum_le _ _
      _ = ∑ x : Fin N → CyclicGroup q, ‖f x‖ := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [norm_mul, star_cyclicChar, norm_cyclicChar, mul_one]
      _ ≤ ∑ _x : Fin N → CyclicGroup q, cyclicSupNorm f :=
          Finset.sum_le_sum fun x _ ↦ norm_apply_le_cyclicSupNorm f x
      _ = cyclicSupNorm f * (q : ℝ) ^ N := by
          simp [Finset.card_univ, card_cyclicGroup, mul_comm]
  rw [hsum_eq]
  calc ∑ α ∈ L, ‖fourierCoeff f α‖
      ≤ ∑ _α ∈ L, cyclicSupNorm f := Finset.sum_le_sum fun α _ ↦ hcoeff_le α
    _ = (layerCard N q d : ℝ) * cyclicSupNorm f := by
        simp [L, card_interactionOrder_eq]

/-- A single character in the `d`th interaction layer has coefficient sum `1` and supremum norm
`1`, so `S_{N,q}^{(d)} ≥ 1`. -/
theorem one_le_layerSidonConst {N q d : ℕ} [NeZero q] (hq : 2 ≤ q) (hdN : d ≤ N) :
    1 ≤ layerSidonConst N q d := by
  obtain ⟨α₀, hα₀⟩ := exists_char_with_interactionOrder (N := N) (q := q) hq hdN
  let f₀ : (Fin N → CyclicGroup q) → ℂ := cyclicChar α₀
  have hsup : cyclicSupNorm f₀ = 1 := by
    apply le_antisymm
    · rw [cyclicSupNorm_def]
      exact Finset.sup'_le _ _ fun x _ ↦ by simp [f₀]
    · have h1 := norm_apply_le_cyclicSupNorm f₀ (fun _ ↦ 1)
      simpa [f₀] using h1
  have hf₀_ne : f₀ ≠ 0 := by
    intro h0
    rw [h0, (cyclicSupNorm_eq_zero_iff (0 : (Fin N → CyclicGroup q) → ℂ)).mpr rfl] at hsup
    norm_num at hsup
  have hcoeff : ∀ α : Fin N → ZMod q, fourierCoeff f₀ α = if α = α₀ then 1 else 0 := by
    intro α
    rw [fourierCoeff_def, cyclicChar_orthogonality]
    by_cases hα : α = α₀
    · simp [hα]
    · simp [hα, Ne.symm hα]
  have hlayer : HasExactInteractionOrder d f₀ := by
    rw [HasExactInteractionOrder_def]
    intro α hα
    rw [hcoeff]
    split_ifs with heq
    · subst heq; exact absurd hα₀ hα
    · rfl
  have hsum : ∑ α : Fin N → ZMod q, ‖fourierCoeff f₀ α‖ = 1 := by
    simp_rw [hcoeff]
    have hite : ∀ α : Fin N → ZMod q,
        ‖if α = α₀ then (1 : ℂ) else 0‖ = if α = α₀ then 1 else 0 := by
      intro α; split_ifs <;> simp
    simp_rw [hite]
    rw [Finset.sum_ite_eq']
    simp
  have hmem : (1 : ℝ) ∈ {C : ℝ | ∃ f : (Fin N → CyclicGroup q) → ℂ,
      f ≠ 0 ∧ HasExactInteractionOrder d f ∧
        C = (∑ α : Fin N → ZMod q, ‖fourierCoeff f α‖) / cyclicSupNorm f} :=
    ⟨f₀, hf₀_ne, hlayer, by rw [hsum, hsup, div_one]⟩
  exact le_csSup (bddAbove_layerSidonSet N q d) hmem

private lemma bddAbove_layerBohrSet (N q d : ℕ) [NeZero q] :
    BddAbove {r : ℝ | 0 ≤ r ∧ r ≤ 1 ∧
      ∀ f : (Fin N → CyclicGroup q) → ℂ, HasExactInteractionOrder d f →
        r ^ d * ∑ α : Fin N → ZMod q, ‖fourierCoeff f α‖ ≤ cyclicSupNorm f} :=
  ⟨1, fun _ hr ↦ hr.2.1⟩

private lemma zero_mem_layerBohrSet (N q d : ℕ) [NeZero q] (hd : 1 ≤ d) :
    (0 : ℝ) ∈ {r : ℝ | 0 ≤ r ∧ r ≤ 1 ∧
      ∀ f : (Fin N → CyclicGroup q) → ℂ, HasExactInteractionOrder d f →
        r ^ d * ∑ α : Fin N → ZMod q, ‖fourierCoeff f α‖ ≤ cyclicSupNorm f} := by
  refine ⟨le_rfl, zero_le_one, fun f _ ↦ ?_⟩
  rw [zero_pow (by omega), zero_mul]
  exact cyclicSupNorm_nonneg f

/-- Radial-Sidon duality on the `d`th interaction layer: `R_{N,q}^{(d)} = (S_{N,q}^{(d)})^{-1/d}`
(`\label{eq:bohr-sidon-identity}`). -/
theorem layerBohrRadius_eq_layerSidonConst_rpow {N q d : ℕ} [NeZero q]
    (hq : 2 ≤ q) (hd : 1 ≤ d) (hdN : d ≤ N) :
    layerBohrRadius N q d = layerSidonConst N q d ^ (-(1 : ℝ) / (d : ℝ)) := by
  set S : ℝ := layerSidonConst N q d
  have hS1 : 1 ≤ S := one_le_layerSidonConst hq hdN
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS1
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  let r₀ : ℝ := S ^ (-(1 : ℝ) / (d : ℝ))
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos hS_pos _
  have hr₀_le_one : r₀ ≤ 1 := by
    dsimp [r₀]
    exact Real.rpow_le_one_of_one_le_of_nonpos hS1
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hd_pos.le)
  have hr₀_pow : r₀ ^ d = S⁻¹ := by
    dsimp [r₀]
    rw [← Real.rpow_natCast (S ^ (-(1 : ℝ) / (d : ℝ))) d,
      ← Real.rpow_mul hS_pos.le, neg_div, neg_mul, one_div_mul_cancel hd_pos.ne',
      Real.rpow_neg_one]
  apply le_antisymm
  · rw [layerBohrRadius_def]
    refine csSup_le ⟨0, zero_mem_layerBohrSet N q d hd⟩ ?_
    rintro r ⟨hr0, _, hr_adm⟩
    by_cases hr_zero : r = 0
    · rw [hr_zero]; exact hr₀_pos.le
    · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
      have hS_le_inv : S ≤ (r ^ d)⁻¹ := by
        dsimp only [S]
        rw [layerSidonConst_def]
        refine csSup_le ⟨1, ?_⟩ ?_
        · obtain ⟨α₀, hα₀⟩ := exists_char_with_interactionOrder (N := N) (q := q) hq hdN
          refine ⟨cyclicChar α₀, ?_, ?_, ?_⟩
          · intro h0
            have h1 := congrFun h0 (fun _ ↦ 1)
            have hnorm : ‖cyclicChar α₀ (fun _ ↦ (1 : CyclicGroup q))‖ = 1 :=
              norm_cyclicChar α₀ _
            rw [h1] at hnorm
            norm_num at hnorm
          · rw [HasExactInteractionOrder_def]
            intro α hα
            rw [fourierCoeff_def, cyclicChar_orthogonality]
            by_cases heq : α = α₀
            · subst heq; exact absurd hα₀ hα
            · simp [Ne.symm heq]
          · have hsup : cyclicSupNorm (cyclicChar α₀ : (Fin N → CyclicGroup q) → ℂ) = 1 := by
              apply le_antisymm
              · rw [cyclicSupNorm_def]
                exact Finset.sup'_le _ _ fun x _ ↦ by simp
              · simpa using norm_apply_le_cyclicSupNorm
                  (cyclicChar α₀ : (Fin N → CyclicGroup q) → ℂ) (fun _ ↦ 1)
            have hcoeff : ∀ α : Fin N → ZMod q,
                fourierCoeff (cyclicChar α₀ : (Fin N → CyclicGroup q) → ℂ) α =
                  if α = α₀ then 1 else 0 := by
              intro α; rw [fourierCoeff_def, cyclicChar_orthogonality]
              by_cases heq : α = α₀
              · simp [heq]
              · simp [heq, Ne.symm heq]
            have hsum : ∑ α : Fin N → ZMod q,
                ‖fourierCoeff (cyclicChar α₀ : (Fin N → CyclicGroup q) → ℂ) α‖ = 1 := by
              simp_rw [hcoeff]
              have hite : ∀ α : Fin N → ZMod q,
                  ‖if α = α₀ then (1 : ℂ) else 0‖ = if α = α₀ then 1 else 0 := by
                intro α; split_ifs <;> simp
              simp_rw [hite]; rw [Finset.sum_ite_eq']; simp
            rw [hsum, hsup, div_one]
        · rintro C ⟨f, hf0, hf_layer, rfl⟩
          have hsup_pos : 0 < cyclicSupNorm f :=
            lt_of_le_of_ne (cyclicSupNorm_nonneg f)
              (Ne.symm (mt (cyclicSupNorm_eq_zero_iff f).mp hf0))
          rw [div_le_iff₀ hsup_pos, le_inv_mul_iff₀ (pow_pos hr_pos d)]
          exact hr_adm f hf_layer
      have hrd_le : r ^ d ≤ r₀ ^ d := by
        rw [hr₀_pow]
        exact (le_inv_comm₀ (pow_pos hr_pos d) hS_pos).mpr hS_le_inv
      exact (pow_le_pow_iff_left₀ hr0 hr₀_pos.le (by omega : d ≠ 0)).mp hrd_le
  · rw [layerBohrRadius_def]
    refine le_csSup (bddAbove_layerBohrSet N q d) ⟨hr₀_pos.le, hr₀_le_one, fun f hf_layer ↦ ?_⟩
    by_cases hf0 : f = 0
    · subst hf0
      have hzero : ∑ α : Fin N → ZMod q, ‖fourierCoeff (0 : (Fin N → CyclicGroup q) → ℂ) α‖ = 0 :=
        Finset.sum_eq_zero fun α _ ↦ by simp [fourierCoeff_def, cyclicExpect_def]
      rw [hzero, mul_zero]
      exact cyclicSupNorm_nonneg _
    · have hsup_pos : 0 < cyclicSupNorm f :=
        lt_of_le_of_ne (cyclicSupNorm_nonneg f)
          (Ne.symm (mt (cyclicSupNorm_eq_zero_iff f).mp hf0))
      have hmem : (∑ α : Fin N → ZMod q, ‖fourierCoeff f α‖) / cyclicSupNorm f ∈
          {C : ℝ | ∃ g : (Fin N → CyclicGroup q) → ℂ,
            g ≠ 0 ∧ HasExactInteractionOrder d g ∧
              C = (∑ α : Fin N → ZMod q, ‖fourierCoeff g α‖) / cyclicSupNorm g} :=
        ⟨f, hf0, hf_layer, rfl⟩
      have hle_S : ∑ α : Fin N → ZMod q, ‖fourierCoeff f α‖ ≤ S * cyclicSupNorm f :=
        (div_le_iff₀ hsup_pos).mp (le_csSup (bddAbove_layerSidonSet N q d) hmem)
      calc r₀ ^ d * ∑ α : Fin N → ZMod q, ‖fourierCoeff f α‖
          = S⁻¹ * ∑ α : Fin N → ZMod q, ‖fourierCoeff f α‖ := by rw [hr₀_pow]
        _ ≤ S⁻¹ * (S * cyclicSupNorm f) :=
            mul_le_mul_of_nonneg_left hle_S (inv_nonneg.mpr hS_pos.le)
        _ = cyclicSupNorm f := by field_simp [hS_pos.ne']

/-! ### Layerwise Kahane--Salem--Zygmund random-sign estimate -/

/-- **Layerwise Kahane--Salem--Zygmund random-sign estimate** (`\label{lem:layer-KSZ}`,
`\label{eq:layer-KSZ}`): there exist signs `ε_α ∈ {-1, 1}` on `|supp α| = d` such that
`‖∑_{|supp α| = d} ε_α x^α‖_∞ ≤ 2 √(N_{N,q}^{(d)} (N log q + log 8))`. -/
theorem layer_kahane_salem_zygmund {N q d : ℕ} [NeZero q] (hq : 2 ≤ q) (hN : 1 ≤ N) :
    ∃ ε : (Fin N → ZMod q) → ℝ,
      (∀ α, ε α = 1 ∨ ε α = -1) ∧
      cyclicSupNorm
        (fun x : Fin N → CyclicGroup q ↦
          ∑ α ∈ Finset.univ.filter (fun α : Fin N → ZMod q ↦ interactionOrder α = d),
            (ε α : ℂ) * cyclicChar α x) ≤
        2 * Real.sqrt ((layerCard N q d : ℝ) * ((N : ℝ) * Real.log q + Real.log 8)) := by
  let L : Finset (Fin N → ZMod q) :=
    Finset.univ.filter (fun α : Fin N → ZMod q ↦ interactionOrder α = d)
  let K : ℕ := L.card
  have hK_eq : K = layerCard N q d := card_interactionOrder_eq N q d
  let eL : Fin K ≃ {α : Fin N → ZMod q // α ∈ L} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe L)).symm
  let R : ℕ := Fintype.card (Fin 2 × (Fin N → CyclicGroup q))
  let eR : Fin R ≃ Fin 2 × (Fin N → CyclicGroup q) := (Fintype.equivFin _).symm
  let signVal : Bool → ℝ := fun b ↦ if b then 1 else -1
  let h : Fin R → Fin K → Bool → ℝ := fun r k b ↦
    let p := eR r
    let α := (eL k).1
    signVal b * if p.1 = 0 then (cyclicChar α p.2).re else (cyclicChar α p.2).im
  have hzero : ∀ r k, ∑ b : Bool, h r k b = 0 := by
    intro r k
    simp only [h, Fintype.sum_bool, signVal, ↓reduceIte, Bool.false_eq_true]
    ring
  have hbound : ∀ r k b, |h r k b| ≤ (1 : ℝ) := by
    intro r k b
    dsimp only [h]
    rw [abs_mul]
    have hsign : |signVal b| = 1 := by cases b <;> simp [signVal]
    rw [hsign, one_mul]
    split_ifs
    · exact (Complex.abs_re_le_norm _).trans_eq (norm_cyclicChar _ _)
    · exact (Complex.abs_im_le_norm _).trans_eq (norm_cyclicChar _ _)
  obtain ⟨ω, hω⟩ := NormedSpace.JohnsonSzankowski.hoeffding_exists
    (ι := Bool) (by decide) K R h (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) hzero hbound
  let ε : (Fin N → ZMod q) → ℝ := fun α ↦
    if hα : α ∈ L then signVal (ω (eL.symm ⟨α, hα⟩)) else 1
  refine ⟨ε, fun α ↦ ?_, ?_⟩
  · dsimp only [ε]
    split_ifs with hα
    · cases ω (eL.symm ⟨α, hα⟩) <;> simp [signVal]
    · exact Or.inl rfl
  · let F : (Fin N → CyclicGroup q) → ℂ := fun x ↦
      ∑ α ∈ L, (ε α : ℂ) * cyclicChar α x
    change cyclicSupNorm F ≤ _
    rw [cyclicSupNorm_def]
    refine Finset.sup'_le _ _ fun x _ ↦ ?_
    have hre_sum : (F x).re = ∑ k : Fin K, h (eR.symm (0, x)) k (ω k) := by
      dsimp only [F, h]
      rw [Complex.re_sum, ← Finset.sum_coe_sort L,
        ← Fintype.sum_equiv eL (fun k ↦ (((ε (eL k).1 : ℂ) * cyclicChar (eL k).1 x).re))
          (fun a ↦ (((ε a.1 : ℂ) * cyclicChar a.1 x).re)) (fun _ ↦ rfl)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk_mem : (eL k).1 ∈ L := (eL k).2
      have hεk : ε (eL k).1 = signVal (ω k) := by
        dsimp only [ε]
        rw [dite_eq_left hk_mem, Equiv.symm_apply_apply]
      rw [eR.apply_symm_apply]
      simp [hεk]
    have him_sum : (F x).im = ∑ k : Fin K, h (eR.symm (1, x)) k (ω k) := by
      dsimp only [F, h]
      rw [Complex.im_sum, ← Finset.sum_coe_sort L,
        ← Fintype.sum_equiv eL (fun k ↦ (((ε (eL k).1 : ℂ) * cyclicChar (eL k).1 x).im))
          (fun a ↦ (((ε a.1 : ℂ) * cyclicChar a.1 x).im)) (fun _ ↦ rfl)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk_mem : (eL k).1 ∈ L := (eL k).2
      have hεk : ε (eL k).1 = signVal (ω k) := by
        dsimp only [ε]
        rw [dite_eq_left hk_mem, Equiv.symm_apply_apply]
      rw [eR.apply_symm_apply]
      simp [hεk]
    have hR_card : (R : ℝ) = 2 * (q : ℝ) ^ N := by
      dsimp only [R]
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin,
        card_cyclicGroup, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    have hlog_le : Real.log (2 * (R : ℝ) + 1) ≤ (N : ℝ) * Real.log q + Real.log 8 := by
      have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
      have hqN_ge_one : (1 : ℝ) ≤ (q : ℝ) ^ N := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ q))
      have harg_le : 2 * (R : ℝ) + 1 ≤ 8 * (q : ℝ) ^ N := by linarith
      calc Real.log (2 * (R : ℝ) + 1)
          ≤ Real.log (8 * (q : ℝ) ^ N) := Real.log_le_log (by positivity) harg_le
        _ = Real.log 8 + Real.log ((q : ℝ) ^ N) := Real.log_mul (by norm_num) (by positivity)
        _ = (N : ℝ) * Real.log q + Real.log 8 := by rw [Real.log_pow]; ring
    have hsumC : ∑ _k : Fin K, (1 : ℝ) ^ 2 = (layerCard N q d : ℝ) := by
      simp [hK_eq]
    have hre_bound := hω (eR.symm (0, x))
    have him_bound := hω (eR.symm (1, x))
    rw [← hre_sum, hsumC] at hre_bound
    rw [← him_sum, hsumC] at him_bound
    let B : ℝ := Real.sqrt (2 * (layerCard N q d : ℝ) * ((N : ℝ) * Real.log q + Real.log 8))
    have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
    have hre_le_B : |(F x).re| ≤ B := by
      refine hre_bound.trans (Real.sqrt_le_sqrt ?_)
      exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
    have him_le_B : |(F x).im| ≤ B := by
      refine him_bound.trans (Real.sqrt_le_sqrt ?_)
      exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
    have hnorm_sq :
        ‖F x‖ ^ 2 ≤ 4 * ((layerCard N q d : ℝ) * ((N : ℝ) * Real.log q + Real.log 8)) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have h1 : (F x).re * (F x).re ≤ B ^ 2 := by
        rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre_le_B 2
      have h2 : (F x).im * (F x).im ≤ B ^ 2 := by
        rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him_le_B 2
      have hB_sq : B ^ 2 = 2 * (layerCard N q d : ℝ) * ((N : ℝ) * Real.log q + Real.log 8) :=
        Real.sq_sqrt (by positivity)
      linarith
    calc ‖F x‖
        ≤ Real.sqrt (4 * ((layerCard N q d : ℝ) * ((N : ℝ) * Real.log q + Real.log 8))) :=
          Real.le_sqrt_of_sq_le hnorm_sq
      _ = 2 * Real.sqrt ((layerCard N q d : ℝ) * ((N : ℝ) * Real.log q + Real.log 8)) := by
          have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
          rw [Real.sqrt_mul (by norm_num), h4, Real.sqrt_sq (by norm_num)]

/-! ### Non-asymptotic two-sided Bohr-radius theorem -/

private lemma holder_l1_le_card_rpow_mul_lp {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) {p : ℝ} (hp1 : 1 < p) :
    ∑ i ∈ s, f i ≤ (s.card : ℝ) ^ (1 - 1 / p) * (∑ i ∈ s, f i ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := by linarith
  have hpq : Real.HolderConjugate p (p / (p - 1)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp1, ?_⟩
    have hp1_ne : p - 1 ≠ 0 := by linarith
    field_simp [hp_pos.ne', hp1_ne]; ring
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg s (f := f) (g := fun _ ↦ (1 : ℝ))
    hpq hf (fun _ _ ↦ zero_le_one)
  simp only [mul_one, Real.one_rpow, Finset.sum_const, nsmul_eq_mul] at h
  have hexp : 1 / (p / (p - 1)) = 1 - 1 / p := by
    have hp1_ne : p - 1 ≠ 0 := by linarith
    field_simp [hp_pos.ne', hp1_ne]
  rw [hexp, mul_comm] at h
  exact h

/-- **Non-asymptotic two-sided interaction Bohr-radius bounds** (`\label{thm:bohr-radius}`,
`\label{eq:bohr-two-sided}`): for every `q ≥ 2` and `1 ≤ d ≤ N`,
`BH^{int}_{d,q}^{-1/d} (choose N d)^{-(d-1)/(2d^2)} (q-1)^{-(d-1)/(2d)} ≤ R_{N,q}^{(d)} ≤
(2√(N log q + log 8))^{1/d} (choose N d)^{-1/(2d)} (q-1)^{-1/2}`. -/
theorem interaction_bohr_radius_bounds {N q d : ℕ} [NeZero q]
    (hq : 2 ≤ q) (hd : 1 ≤ d) (hdN : d ≤ N) (hbdd : BddAbove (bhIntRatios d q)) :
    bhInt d q ^ (-(1 : ℝ) / (d : ℝ)) *
        (N.choose d : ℝ) ^ (-((d : ℝ) - 1) / (2 * (d : ℝ) ^ 2)) *
        ((q : ℝ) - 1) ^ (-((d : ℝ) - 1) / (2 * (d : ℝ))) ≤ layerBohrRadius N q d ∧
      layerBohrRadius N q d ≤
        (2 * Real.sqrt ((N : ℝ) * Real.log q + Real.log 8)) ^ ((1 : ℝ) / (d : ℝ)) *
          (N.choose d : ℝ) ^ (-(1 : ℝ) / (2 * (d : ℝ))) *
          ((q : ℝ) - 1) ^ (-(1 : ℝ) / 2) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hch_pos : (0 : ℝ) < N.choose d := Nat.cast_pos.mpr (Nat.choose_pos hdN)
  have hcard_cast : (layerCard N q d : ℝ) = (N.choose d : ℝ) * ((q : ℝ) - 1) ^ (d : ℝ) := by
    rw [layerCard_def, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one,
      Real.rpow_natCast]
  have hcard_pos : (0 : ℝ) < layerCard N q d := Nat.cast_pos.mpr (layerCard_pos hq hdN)
  have hBH1 : 1 ≤ bhInt d q := by
    rw [bhInt_def]
    exact le_csSup hbdd (one_mem_bhIntRatios hd)
  have hBH_pos : 0 < bhInt d q := lt_of_lt_of_le zero_lt_one hBH1
  let L : Finset (Fin N → ZMod q) :=
    Finset.univ.filter (fun α : Fin N → ZMod q ↦ interactionOrder α = d)
  constructor
  · let rL : ℝ := bhInt d q ^ (-(1 : ℝ) / (d : ℝ)) *
      (N.choose d : ℝ) ^ (-((d : ℝ) - 1) / (2 * (d : ℝ) ^ 2)) *
      ((q : ℝ) - 1) ^ (-((d : ℝ) - 1) / (2 * (d : ℝ)))
    have hrL_nonneg : 0 ≤ rL := by dsimp [rL]; positivity
    have hrL_pow : rL ^ d =
        (bhInt d q * (layerCard N q d : ℝ) ^ (((d : ℝ) - 1) / (2 * (d : ℝ))))⁻¹ := by
      have hcard_exp : (layerCard N q d : ℝ) ^ (((d : ℝ) - 1) / (2 * (d : ℝ))) =
          (N.choose d : ℝ) ^ (((d : ℝ) - 1) / (2 * (d : ℝ))) *
            ((q : ℝ) - 1) ^ (((d : ℝ) - 1) / 2) := by
        rw [hcard_cast, Real.mul_rpow hch_pos.le (Real.rpow_nonneg hq1_pos.le _),
          ← Real.rpow_mul hq1_pos.le]
        congr 2; field_simp [hd_pos.ne']
      have he1 : -(1 : ℝ) / (d : ℝ) * (d : ℝ) = -(1 : ℝ) := by field_simp [hd_pos.ne']
      have he2 :
          -((d : ℝ) - 1) / (2 * (d : ℝ) ^ 2) * (d : ℝ) = -(((d : ℝ) - 1) / (2 * (d : ℝ))) := by
        field_simp [hd_pos.ne']
      have he3 : -((d : ℝ) - 1) / (2 * (d : ℝ)) * (d : ℝ) = -(((d : ℝ) - 1) / 2) := by
        field_simp [hd_pos.ne']
      dsimp [rL]
      rw [mul_pow, mul_pow,
        ← Real.rpow_natCast (bhInt d q ^ _) d, ← Real.rpow_mul hBH_pos.le,
        ← Real.rpow_natCast ((N.choose d : ℝ) ^ _) d, ← Real.rpow_mul hch_pos.le,
        ← Real.rpow_natCast (((q : ℝ) - 1) ^ _) d, ← Real.rpow_mul hq1_pos.le,
        he1, he2, he3,
        Real.rpow_neg_one, Real.rpow_neg hch_pos.le, Real.rpow_neg hq1_pos.le,
        hcard_exp, mul_inv, mul_inv]
      ring
    have hrL_le_one : rL ≤ 1 := by
      have hexp_nn : 0 ≤ ((d : ℝ) - 1) / (2 * (d : ℝ)) := by
        have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
        exact div_nonneg (by linarith) (by positivity)
      have hden_ge_one : 1 ≤ bhInt d q * (layerCard N q d : ℝ) ^ (((d : ℝ) - 1) / (2 * (d : ℝ))) :=
        one_le_mul_of_one_le_of_one_le hBH1
          (Real.one_le_rpow (by exact_mod_cast layerCard_pos hq hdN) hexp_nn)
      have hpow_le : rL ^ d ≤ 1 := by
        rw [hrL_pow]; exact inv_le_one_of_one_le₀ hden_ge_one
      exact (pow_le_one_iff_of_nonneg hrL_nonneg (by omega : d ≠ 0)).mp hpow_le
    rw [layerBohrRadius_def]
    refine le_csSup (bddAbove_layerBohrSet N q d) ⟨hrL_nonneg, hrL_le_one, fun f hf_layer ↦ ?_⟩
    have hsum_eq : ∑ α : Fin N → ZMod q, ‖fourierCoeff f α‖ = ∑ α ∈ L, ‖fourierCoeff f α‖ := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun α _ hnot ↦ ?_
      have hne : interactionOrder α ≠ d :=
        fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [HasExactInteractionOrder_def] at hf_layer
      rw [hf_layer α hne, norm_zero]
    have hsum_le : ∑ α ∈ L, ‖fourierCoeff f α‖ ≤
        (layerCard N q d : ℝ) ^ (((d : ℝ) - 1) / (2 * (d : ℝ))) *
          fourierLpNorm (bhExponent d) f := by
      rcases eq_or_lt_of_le hd with rfl | hd2
      · simp only [Nat.cast_one, sub_self, zero_div, Real.rpow_zero, one_mul,
          bhExponent_one, fourierLpNorm_def, one_div_one, Real.rpow_one]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ norm_nonneg _
      · have hp1 : 1 < bhExponent d := by
          rw [bhExponent_def, one_lt_div (by linarith)]
          have : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd2; linarith
        have hh := holder_l1_le_card_rpow_mul_lp L
          (f := fun α : Fin N → ZMod q ↦ ‖fourierCoeff f α‖) (fun _ _ ↦ norm_nonneg _) hp1
        have hcardL : (L.card : ℝ) = (layerCard N q d : ℝ) := by
          exact_mod_cast card_interactionOrder_eq N q d
        have hexp : 1 - 1 / bhExponent d = ((d : ℝ) - 1) / (2 * (d : ℝ)) := by
          rw [bhExponent_def]; field_simp [hd_pos.ne']; ring
        rw [hcardL, hexp] at hh
        have hrhs_le : (∑ α ∈ L, ‖fourierCoeff f α‖ ^ bhExponent d) ^ (1 / bhExponent d) ≤
            fourierLpNorm (bhExponent d) f := by
          rw [fourierLpNorm_def]
          exact Real.rpow_le_rpow
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            (by positivity)
        exact hh.trans (mul_le_mul_of_nonneg_left hrhs_le (Real.rpow_nonneg hcard_pos.le _))
    have hbh := fourierLpNorm_le_bhInt_mul hd (by omega) hbdd hf_layer.hasInteractionOrderLE
    calc rL ^ d * ∑ α : Fin N → ZMod q, ‖fourierCoeff f α‖
        = rL ^ d * ∑ α ∈ L, ‖fourierCoeff f α‖ := by rw [hsum_eq]
      _ ≤ rL ^ d * ((layerCard N q d : ℝ) ^ (((d : ℝ) - 1) / (2 * (d : ℝ))) *
            (bhInt d q * cyclicSupNorm f)) :=
          mul_le_mul_of_nonneg_left
            (hsum_le.trans (mul_le_mul_of_nonneg_left hbh (Real.rpow_nonneg hcard_pos.le _)))
            (pow_nonneg hrL_nonneg d)
      _ = cyclicSupNorm f := by
          rw [hrL_pow]
          have hden_pos :
              0 < bhInt d q * (layerCard N q d : ℝ) ^ (((d : ℝ) - 1) / (2 * (d : ℝ))) :=
            mul_pos hBH_pos (Real.rpow_pos_of_pos hcard_pos _)
          field_simp [hden_pos.ne']
  · obtain ⟨ε, hε_sign, hKSZ⟩ := layer_kahane_salem_zygmund (N := N) (q := q) (d := d) hq (by omega)
    let F : (Fin N → CyclicGroup q) → ℂ := fun x ↦
      ∑ α ∈ L, (ε α : ℂ) * cyclicChar α x
    have hF_coeff : ∀ α : Fin N → ZMod q,
        fourierCoeff F α = if α ∈ L then (ε α : ℂ) else 0 := by
      intro α
      rw [fourierCoeff_def, cyclicExpect_def]
      have hswap : ∑ x : Fin N → CyclicGroup q, F x * star (cyclicChar α x) =
          ∑ β ∈ L, (ε β : ℂ) * ∑ x : Fin N → CyclicGroup q,
            cyclicChar β x * star (cyclicChar α x) := by
        dsimp only [F]
        simp_rw [Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [← Finset.mul_sum]
      rw [hswap]
      have horth : ∀ β : Fin N → ZMod q,
          ∑ x : Fin N → CyclicGroup q, cyclicChar β x * star (cyclicChar α x) =
            if β = α then (q : ℂ) ^ N else 0 := by
        intro β
        have h1 := cyclicChar_orthogonality β α
        rw [cyclicExpect_def] at h1
        have hq_ne : ((q : ℂ) ^ N) ≠ 0 :=
          pow_ne_zero N (Nat.cast_ne_zero.mpr (by omega))
        split_ifs at h1 ⊢ with hβα
        · exact (div_eq_one_iff_eq hq_ne).mp h1
        · exact (div_eq_zero_iff.mp h1).resolve_right hq_ne
      simp_rw [horth]
      have hq_ne : ((q : ℂ) ^ N) ≠ 0 := pow_ne_zero N (Nat.cast_ne_zero.mpr (by omega : q ≠ 0))
      by_cases hα : α ∈ L
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hα h), Finset.sum_eq_single α]
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_div_cancel_right₀ _ hq_ne]
        · intro β _ hβα; simp [hβα]
        · intro hnot; exact absurd hα hnot
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hα), Finset.sum_eq_zero]
        · simp
        · intro β hβ
          have hβα : β ≠ α := fun h ↦ hα (h ▸ hβ)
          simp [hβα]
    have hF_layer : HasExactInteractionOrder d F := by
      rw [HasExactInteractionOrder_def]
      intro α hα
      rw [hF_coeff, ite_eq_right_iff]
      intro hmem
      exact absurd (Finset.mem_filter.mp hmem).2 hα
    have hF_sum : ∑ α : Fin N → ZMod q, ‖fourierCoeff F α‖ = (layerCard N q d : ℝ) := by
      simp_rw [hF_coeff]
      have hite : ∀ α : Fin N → ZMod q,
          ‖if α ∈ L then (ε α : ℂ) else 0‖ = if α ∈ L then 1 else 0 := by
        intro α
        split_ifs
        · rw [Complex.norm_real, Real.norm_eq_abs]
          rcases hε_sign α with h1 | h1 <;> simp [h1]
        · simp
      simp_rw [hite, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [show L.card = layerCard N q d from card_interactionOrder_eq N q d]
    rw [layerBohrRadius_def]
    refine csSup_le ⟨0, zero_mem_layerBohrSet N q d hd⟩ ?_
    rintro r ⟨hr0, _, hr_adm⟩
    have hrad := hr_adm F hF_layer
    rw [hF_sum] at hrad
    have hrad2 : r ^ d * (layerCard N q d : ℝ) ≤
        2 * Real.sqrt ((layerCard N q d : ℝ) * ((N : ℝ) * Real.log q + Real.log 8)) :=
      hrad.trans hKSZ
    have hlog_pos : 0 < (N : ℝ) * Real.log q + Real.log 8 := by
      have h1 : 0 < Real.log q := Real.log_pos (by linarith)
      have h2 : 0 < Real.log 8 := Real.log_pos (by norm_num)
      positivity
    have hsqrt_split :
        Real.sqrt ((layerCard N q d : ℝ) * ((N : ℝ) * Real.log q + Real.log 8)) =
          Real.sqrt (layerCard N q d : ℝ) * Real.sqrt ((N : ℝ) * Real.log q + Real.log 8) :=
      Real.sqrt_mul hcard_pos.le _
    rw [hsqrt_split] at hrad2
    have hrd_le : r ^ d ≤
        (2 * Real.sqrt ((N : ℝ) * Real.log q + Real.log 8)) *
          (layerCard N q d : ℝ) ^ (-(1 : ℝ) / 2) := by
      have hsq_id : (layerCard N q d : ℝ) ^ ((1 : ℝ) / 2) * (layerCard N q d : ℝ) ^ ((1 : ℝ) / 2) =
          (layerCard N q d : ℝ) := by
        rw [← Real.rpow_add hcard_pos]; norm_num
      have hcard1 : 1 ≤ (layerCard N q d : ℝ) := by
        exact_mod_cast layerCard_pos hq hdN
      rw [neg_div, Real.rpow_neg hcard_pos.le, ← div_eq_mul_inv,
        le_div_iff₀ (Real.rpow_pos_of_pos hcard_pos _)]
      have hmid : r ^ d * (layerCard N q d : ℝ) ^ ((1 : ℝ) / 2) *
          (layerCard N q d : ℝ) ^ ((1 : ℝ) / 2) ≤
          (2 * Real.sqrt ((N : ℝ) * Real.log q + Real.log 8)) *
            (layerCard N q d : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [mul_assoc, hsq_id]
        calc r ^ d * (layerCard N q d : ℝ)
            ≤ 2 * (Real.sqrt (layerCard N q d : ℝ) *
                Real.sqrt ((N : ℝ) * Real.log q + Real.log 8)) := hrad2
          _ = 2 * Real.sqrt ((N : ℝ) * Real.log q + Real.log 8) *
                (layerCard N q d : ℝ) ^ ((1 : ℝ) / 2) := by
              rw [Real.sqrt_eq_rpow]; ring
      exact le_of_mul_le_mul_right hmid (Real.rpow_pos_of_pos hcard_pos _)
    have hr_rpow : r ≤
        ((2 * Real.sqrt ((N : ℝ) * Real.log q + Real.log 8)) *
          (layerCard N q d : ℝ) ^ (-(1 : ℝ) / 2)) ^ ((1 : ℝ) / (d : ℝ)) := by
      have hp := Real.rpow_le_rpow (pow_nonneg hr0 d) hrd_le (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
      rwa [← Real.rpow_natCast r d, ← Real.rpow_mul hr0,
        mul_one_div_cancel hd_pos.ne', Real.rpow_one] at hp
    refine hr_rpow.trans_eq ?_
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hcard_pos.le _), hcard_cast,
      Real.mul_rpow hch_pos.le (Real.rpow_nonneg hq1_pos.le _),
      Real.mul_rpow (Real.rpow_nonneg hch_pos.le _)
        (Real.rpow_nonneg (Real.rpow_nonneg hq1_pos.le _) _),
      ← Real.rpow_mul hch_pos.le,
      ← Real.rpow_mul hq1_pos.le, ← Real.rpow_mul hq1_pos.le, ← mul_assoc]
    congr 1
    · congr 1; congr 1; field_simp [hd_pos.ne']
    · congr 1; field_simp [hd_pos.ne']

/-! ### Asymptotic interaction Bohr radius (`d = o(N)`) and complementary regimes -/

private lemma tendsto_log_choose_div_sub_log_sub_one {d : ℕ → ℕ}
    (hd_top : Tendsto d atTop atTop)
    (hd_oN : Tendsto (fun N ↦ (d N : ℝ) / (N : ℝ)) atTop (𝓝 0)) :
    Tendsto
      (fun N ↦ (1 / (d N : ℝ)) * Real.log (N.choose (d N) : ℝ) -
        Real.log ((N : ℝ) / (d N : ℝ)) - 1)
      atTop (𝓝 0) := by
  have hd1 : ∀ᶠ N in atTop, 1 ≤ d N := hd_top.eventually (Filter.eventually_ge_atTop 1)
  have hratio_half : ∀ᶠ N in atTop, (d N : ℝ) / (N : ℝ) < 1 / 2 :=
    hd_oN.eventually (Iio_mem_nhds (by norm_num))
  have hN1 : ∀ᶠ N in atTop, 1 ≤ N := Filter.eventually_ge_atTop 1
  have hlo_lim : Tendsto
      (fun N ↦ Real.log (1 - (d N : ℝ) / (N : ℝ)) -
        (Real.log (2 * Real.pi * (d N : ℝ)) / 2 + 1 / (12 * (d N : ℝ))) / (d N : ℝ))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun N ↦ Real.log (1 - (d N : ℝ) / (N : ℝ))) atTop (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp
        (by simpa using tendsto_const_nhds.sub hd_oN)
    rw [Real.log_one] at h1
    have hd_real : Tendsto (fun N ↦ (d N : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hd_top
    have hlogd : Tendsto (fun N ↦ Real.log (d N : ℝ) / (d N : ℝ)) atTop (𝓝 0) :=
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hd_real).congr
        fun _ ↦ by simp
    have hconst_d : Tendsto (fun N ↦ Real.log (2 * Real.pi) / (2 * (d N : ℝ))) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := Real.log (2 * Real.pi) / 2)).mul
        (tendsto_one_div_atTop_nhds_zero_nat.comp hd_top)
      rw [mul_zero] at h
      exact h.congr fun N ↦ by dsimp only [Function.comp_def]; ring
    have hinv_sq : Tendsto (fun N ↦ 1 / (12 * (d N : ℝ) * (d N : ℝ))) atTop (𝓝 0) := by
      have hinv : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (d N : ℝ)) atTop (𝓝 0) :=
        (tendsto_one_div_atTop_nhds_zero_nat.comp hd_top).congr fun _ ↦ rfl
      have h : Tendsto (fun N ↦ ((1 : ℝ) / 12) * ((1 : ℝ) / (d N : ℝ)) *
          ((1 : ℝ) / (d N : ℝ))) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ) / 12)).mul hinv).mul hinv
      exact h.congr fun N ↦ by ring
    have h2 : Tendsto
        (fun N ↦ (Real.log (2 * Real.pi * (d N : ℝ)) / 2 +
          1 / (12 * (d N : ℝ))) / (d N : ℝ))
        atTop (𝓝 0) := by
      have hsum := (hconst_d.add (hlogd.div_const 2)).add hinv_sq
      simp only [zero_div, add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [hd1] with N hdN1
      have hd_pos : (0 : ℝ) < d N := Nat.cast_pos.mpr (by omega)
      rw [Real.log_mul (by positivity) hd_pos.ne']
      field_simp [hd_pos.ne']
    simpa using h1.sub h2
  have hhi_lim : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [hd1, hratio_half, hN1] with N hdN1 hrat hNN1
    have hd_pos : (0 : ℝ) < d N := Nat.cast_pos.mpr (by omega)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hd_lt_N_real : (d N : ℝ) < (N : ℝ) := by
      have := (div_lt_iff₀ hN_pos).mp hrat; linarith
    have hd_lt_N : d N < N := by exact_mod_cast hd_lt_N_real
    have hN_sub_d_pos : (0 : ℝ) < (N : ℝ) - (d N : ℝ) := by linarith
    have hch_pos : 0 < (N.choose (d N) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hd_lt_N.le)
    have hlow_choose : ((N : ℝ) - (d N : ℝ)) ^ d N ≤
        (N.choose (d N) : ℝ) * ((d N).factorial : ℝ) := by
      have hpow := Nat.pow_le_choose (α := ℝ) (d N) N
      have hdiv : ((N - d N : ℕ) : ℝ) ^ d N / ((d N).factorial : ℝ) ≤ (N.choose (d N) : ℝ) := by
        refine le_trans ?_ hpow
        have hle : ((N - d N : ℕ) : ℝ) ≤ ((N + 1 - d N : ℕ) : ℝ) := by
          exact_mod_cast Nat.sub_le_sub_right (Nat.le_succ N) (d N)
        gcongr
      rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (d N)))] at hdiv
      rwa [Nat.cast_sub hd_lt_N.le] at hdiv
    have hstirl := Real.factorial_lt_stirling_robbins hdN1
    have hprod_lt : ((N : ℝ) - (d N : ℝ)) ^ d N <
        (N.choose (d N) : ℝ) * (Real.sqrt (2 * Real.pi * (d N : ℝ)) *
          ((d N : ℝ) / Real.exp 1) ^ d N * Real.exp (1 / (12 * (d N : ℝ)))) :=
      lt_of_le_of_lt hlow_choose
        (mul_lt_mul_of_pos_left hstirl hch_pos)
    have hlog_lt := Real.log_lt_log (pow_pos hN_sub_d_pos _) hprod_lt
    rw [Real.log_pow, Real.log_mul hch_pos.ne' (by positivity),
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne' (by positivity),
      Real.log_pow, Real.log_div hd_pos.ne' (Real.exp_pos 1).ne', Real.log_exp,
      Real.sqrt_eq_rpow, Real.log_rpow (by positivity), Real.log_exp] at hlog_lt
    have hscaled := mul_le_mul_of_nonneg_left hlog_lt.le
      (by positivity : (0 : ℝ) ≤ 1 / (d N : ℝ))
    have hlog_1sub : Real.log (1 - (d N : ℝ) / (N : ℝ)) =
        Real.log ((N : ℝ) - (d N : ℝ)) - Real.log (N : ℝ) := by
      have h1 : 1 - (d N : ℝ) / (N : ℝ) = ((N : ℝ) - (d N : ℝ)) / (N : ℝ) := by
        field_simp [hN_pos.ne']
      rw [h1, Real.log_div hN_sub_d_pos.ne' hN_pos.ne']
    have hlog_div : Real.log ((N : ℝ) / (d N : ℝ)) = Real.log (N : ℝ) - Real.log (d N : ℝ) :=
      Real.log_div hN_pos.ne' hd_pos.ne'
    rw [hlog_1sub, hlog_div]
    have hlhs : 1 / (d N : ℝ) * ((d N : ℝ) * Real.log ((N : ℝ) - (d N : ℝ))) =
        Real.log ((N : ℝ) - (d N : ℝ)) := by field_simp [hd_pos.ne']
    have hrhs : 1 / (d N : ℝ) * (Real.log (N.choose (d N) : ℝ) +
        (1 / 2 * Real.log (2 * Real.pi * (d N : ℝ)) +
          (d N : ℝ) * (Real.log (d N : ℝ) - 1) + 1 / (12 * (d N : ℝ)))) =
        1 / (d N : ℝ) * Real.log (N.choose (d N) : ℝ) + Real.log (d N : ℝ) - 1 +
          (Real.log (2 * Real.pi * (d N : ℝ)) / 2 + 1 / (12 * (d N : ℝ))) / (d N : ℝ) := by
      field_simp [hd_pos.ne']; ring
    linarith
  · filter_upwards [hd1, hratio_half, hN1] with N hdN1 hrat hNN1
    have hd_pos : (0 : ℝ) < d N := Nat.cast_pos.mpr (by omega)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hd_lt_N_real : (d N : ℝ) < (N : ℝ) := by
      have := (div_lt_iff₀ hN_pos).mp hrat; linarith
    have hd_lt_N : d N < N := by exact_mod_cast hd_lt_N_real
    have hch_pos : 0 < (N.choose (d N) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hd_lt_N.le)
    have hhi := Real.choose_le_exp_mul_div_pow N hdN1
    have hlog_hi := Real.log_le_log hch_pos hhi
    rw [Real.log_pow, Real.log_div (by positivity) hd_pos.ne',
      Real.log_mul (Real.exp_pos 1).ne' hN_pos.ne', Real.log_exp] at hlog_hi
    have hlog_div : Real.log ((N : ℝ) / (d N : ℝ)) = Real.log N - Real.log (d N) :=
      Real.log_div hN_pos.ne' hd_pos.ne'
    have hdiv := mul_le_mul_of_nonneg_left hlog_hi (by positivity : (0 : ℝ) ≤ 1 / (d N : ℝ))
    have h1 : (1 / (d N : ℝ)) * ((d N : ℝ) * (1 + Real.log N - Real.log (d N))) =
        Real.log N - Real.log (d N) + 1 := by field_simp [hd_pos.ne']; ring
    linarith

/-- **Asymptotic interaction Bohr radius** (`\label{thm:bohr-radius}`,
`\label{eq:bohr-general-asymptotic}`): for fixed `q ≥ 2`, if `d(N) → ∞`, `d(N) = o(N)`, and
`log BH^{int}_{d(N), q} / d(N) → 0`, then
`R_{N,q}^{(d(N))} = (1 + o(1)) N^{1/(2 d(N))} √(d(N) / (e (q - 1) N))`. -/
theorem interaction_bohr_radius_asymptotic {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {d : ℕ → ℕ} (hd_top : Tendsto d atTop atTop)
    (hd_oN : Tendsto (fun N ↦ (d N : ℝ) / (N : ℝ)) atTop (𝓝 0))
    (hbdd : ∀ᶠ N in atTop, BddAbove (bhIntRatios (d N) q))
    (hsubexp : Tendsto (fun N ↦ Real.log (bhInt (d N) q) / (d N : ℝ)) atTop (𝓝 0)) :
    Tendsto
      (fun N ↦ layerBohrRadius N q (d N) /
        ((N : ℝ) ^ ((1 : ℝ) / (2 * (d N : ℝ))) *
          Real.sqrt ((d N : ℝ) / (Real.exp 1 * ((q : ℝ) - 1) * (N : ℝ)))))
      atTop (𝓝 1) := by
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hlogq_pos : 0 < Real.log q := Real.log_pos (by linarith)
  have hd1 : ∀ᶠ N in atTop, 1 ≤ d N := hd_top.eventually (Filter.eventually_ge_atTop 1)
  have hratio_half : ∀ᶠ N in atTop, (d N : ℝ) / (N : ℝ) < 1 / 2 :=
    hd_oN.eventually (Iio_mem_nhds (by norm_num))
  have hN1 : ∀ᶠ N in atTop, 1 ≤ N := Filter.eventually_ge_atTop 1
  have hch_lim := tendsto_log_choose_div_sub_log_sub_one hd_top hd_oN
  let target : ℕ → ℝ := fun N ↦
    (N : ℝ) ^ ((1 : ℝ) / (2 * (d N : ℝ))) *
      Real.sqrt ((d N : ℝ) / (Real.exp 1 * ((q : ℝ) - 1) * (N : ℝ)))
  let L : ℕ → ℝ := fun N ↦
    bhInt (d N) q ^ (-(1 : ℝ) / (d N : ℝ)) *
      (N.choose (d N) : ℝ) ^ (-((d N : ℝ) - 1) / (2 * (d N : ℝ) ^ 2)) *
      ((q : ℝ) - 1) ^ (-((d N : ℝ) - 1) / (2 * (d N : ℝ)))
  let U : ℕ → ℝ := fun N ↦
    (2 * Real.sqrt ((N : ℝ) * Real.log q + Real.log 8)) ^ ((1 : ℝ) / (d N : ℝ)) *
      (N.choose (d N) : ℝ) ^ (-(1 : ℝ) / (2 * (d N : ℝ))) *
      ((q : ℝ) - 1) ^ (-(1 : ℝ) / 2)
  have hU_lim : Tendsto (fun N ↦ U N / target N) atTop (𝓝 1) := by
    suffices hlogU : Tendsto (fun N ↦ Real.log (U N / target N)) atTop (𝓝 0) by
      have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlogU
      rw [Real.exp_zero] at hexp
      refine hexp.congr' ?_
      filter_upwards [hd1, hratio_half, hN1] with N hdN1 hrat hNN1
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hd_le_N : d N ≤ N := by
        have : (d N : ℝ) < (N : ℝ) := (div_lt_one hN_pos).mp (by linarith)
        exact Nat.le_of_lt (by exact_mod_cast this)
      have hU_pos : 0 < U N := by
        have hch : 0 < (N.choose (d N) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hd_le_N)
        dsimp only [U]; positivity
      have hT_pos : 0 < target N := by dsimp only [target]; positivity
      exact Real.exp_log (div_pos hU_pos hT_pos)
    have hlog_choose_half : Tendsto
        (fun N : ℕ ↦ (1 / 2 : ℝ) *
          ((1 / (d N : ℝ)) * Real.log (N.choose (d N) : ℝ) -
            Real.log ((N : ℝ) / (d N : ℝ)) - 1)) atTop (𝓝 0) := by
      simpa using hch_lim.const_mul (1 / 2 : ℝ)
    have hlog_aux : Tendsto
        (fun N : ℕ ↦
          (1 / (d N : ℝ)) * Real.log (2 * Real.sqrt ((N : ℝ) * Real.log q + Real.log 8)) -
            Real.log (N : ℝ) / (2 * (d N : ℝ))) atTop (𝓝 0) := by
      have harg_lim : Tendsto (fun N : ℕ ↦ 4 * (Real.log q + Real.log 8 / (N : ℝ)))
          atTop (𝓝 (4 * Real.log q)) := by
        have h1 : Tendsto (fun N : ℕ ↦ Real.log 8 / (N : ℝ)) atTop (𝓝 0) := by
          have h := (tendsto_const_nhds (x := Real.log 8)).mul
            (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
          rw [mul_zero] at h
          exact h.congr fun N ↦ by ring
        have h2 : Tendsto (fun N : ℕ ↦ 4 * (Real.log q + Real.log 8 / (N : ℝ)))
            atTop (𝓝 (4 * (Real.log q + 0))) :=
          tendsto_const_nhds.mul (tendsto_const_nhds.add h1)
        simpa using h2
      have hlog_arg : Tendsto (fun N : ℕ ↦ Real.log (4 * (Real.log q + Real.log 8 / (N : ℝ))))
          atTop (𝓝 (Real.log (4 * Real.log q))) :=
        (Real.continuousAt_log (by positivity)).tendsto.comp harg_lim
      have hinv2d : Tendsto (fun N : ℕ ↦ 1 / (2 * (d N : ℝ))) atTop (𝓝 0) := by
        have h := (tendsto_one_div_atTop_nhds_zero_nat.comp hd_top).mul_const ((1 : ℝ) / 2)
        rw [zero_mul] at h
        exact h.congr fun N ↦ by dsimp only [Function.comp_def]; ring
      have hprod : Tendsto
          (fun N : ℕ ↦ Real.log (4 * (Real.log q + Real.log 8 / (N : ℝ))) *
            (1 / (2 * (d N : ℝ))))
          atTop (𝓝 (Real.log (4 * Real.log q) * 0)) := hlog_arg.mul hinv2d
      rw [mul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [hd1, hN1] with N hdN1 hNN1
      have hd_pos : (0 : ℝ) < d N := Nat.cast_pos.mpr (by omega)
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hinner_pos : 0 < (N : ℝ) * Real.log q + Real.log 8 := by positivity
      have hsq_eq : (2 * Real.sqrt ((N : ℝ) * Real.log q + Real.log 8)) ^ 2 =
          (N : ℝ) * (4 * (Real.log q + Real.log 8 / (N : ℝ))) := by
        rw [mul_pow, Real.sq_sqrt hinner_pos.le]; field_simp [hN_pos.ne']; ring
      have hlog2 : 2 * Real.log (2 * Real.sqrt ((N : ℝ) * Real.log q + Real.log 8)) =
          Real.log (N : ℝ) + Real.log (4 * (Real.log q + Real.log 8 / (N : ℝ))) := by
        have h1 : Real.log ((2 * Real.sqrt ((N : ℝ) * Real.log q + Real.log 8)) ^ 2) =
            2 * Real.log (2 * Real.sqrt ((N : ℝ) * Real.log q + Real.log 8)) := by
          rw [Real.log_pow]; norm_num
        rw [← h1, hsq_eq, Real.log_mul hN_pos.ne' (by positivity)]
      have hlog_sqrt_val :
          Real.log (2 * Real.sqrt ((N : ℝ) * Real.log q + Real.log 8)) =
            (Real.log (N : ℝ) + Real.log (4 * (Real.log q + Real.log 8 / (N : ℝ)))) / 2 := by
        linarith
      rw [hlog_sqrt_val]
      field_simp [hd_pos.ne']; ring
    have hcomb := hlog_aux.sub hlog_choose_half
    rw [sub_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [hd1, hratio_half, hN1] with N hdN1 hrat hNN1
    have hd_pos : (0 : ℝ) < d N := Nat.cast_pos.mpr (by omega)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hd_le_N : d N ≤ N := by
      have : (d N : ℝ) < (N : ℝ) := (div_lt_one hN_pos).mp (by linarith)
      exact Nat.le_of_lt (by exact_mod_cast this)
    have hch_pos : 0 < (N.choose (d N) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hd_le_N)
    have hU_pos : 0 < U N := by dsimp only [U]; positivity
    have hT_pos : 0 < target N := by dsimp only [target]; positivity
    rw [Real.log_div hU_pos.ne' hT_pos.ne']
    have hU_log : Real.log (U N) =
        ((1 : ℝ) / (d N : ℝ)) * Real.log (2 * Real.sqrt ((N : ℝ) * Real.log q + Real.log 8)) +
          (-(1 : ℝ) / (2 * (d N : ℝ))) * Real.log (N.choose (d N) : ℝ) +
          (-(1 : ℝ) / 2) * Real.log ((q : ℝ) - 1) := by
      dsimp only [U]
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_rpow (by positivity), Real.log_rpow hch_pos, Real.log_rpow hq1_pos]
    have hT_log : Real.log (target N) =
        ((1 : ℝ) / (2 * (d N : ℝ))) * Real.log (N : ℝ) +
          (1 / 2 : ℝ) * (Real.log (d N : ℝ) - (1 + Real.log ((q : ℝ) - 1) + Real.log (N : ℝ))) := by
      dsimp only [target]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hN_pos,
        Real.sqrt_eq_rpow, Real.log_rpow (by positivity),
        Real.log_div hd_pos.ne' (by positivity),
        Real.log_mul (by positivity) hN_pos.ne',
        Real.log_mul (Real.exp_pos 1).ne' hq1_pos.ne', Real.log_exp]
    have hlog_div : Real.log ((N : ℝ) / (d N : ℝ)) = Real.log (N : ℝ) - Real.log (d N : ℝ) :=
      Real.log_div hN_pos.ne' hd_pos.ne'
    rw [hU_log, hT_log, hlog_div]
    field_simp [hd_pos.ne']; ring
  have hLU_lim : Tendsto (fun N ↦ L N / U N) atTop (𝓝 1) := by
    suffices hlogLU : Tendsto (fun N ↦ Real.log (L N / U N)) atTop (𝓝 0) by
      have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlogLU
      rw [Real.exp_zero] at hexp
      refine hexp.congr' ?_
      filter_upwards [hd1, hratio_half, hN1, hbdd] with N hdN1 hrat hNN1 hbddN
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hd_le_N : d N ≤ N := by
        have : (d N : ℝ) < (N : ℝ) := (div_lt_one hN_pos).mp (by linarith)
        exact Nat.le_of_lt (by exact_mod_cast this)
      have hch_pos : 0 < (N.choose (d N) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hd_le_N)
      have hBH_pos : 0 < bhInt (d N) q := by
        rw [bhInt_def]
        exact lt_of_lt_of_le zero_lt_one (le_csSup hbddN (one_mem_bhIntRatios hdN1))
      have hL_pos : 0 < L N := by dsimp only [L]; positivity
      have hU_pos : 0 < U N := by dsimp only [U]; positivity
      exact Real.exp_log (div_pos hL_pos hU_pos)
    have hlog_d_div : Tendsto (fun N ↦ Real.log (d N : ℝ) / (2 * (d N : ℝ))) atTop (𝓝 0) := by
      have hd_real : Tendsto (fun N ↦ (d N : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hd_top
      have hlog_div := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hd_real
      simp only [Function.comp_def, pow_one, one_mul, add_zero] at hlog_div
      have hhalf := hlog_div.mul_const ((1 : ℝ) / 2)
      rw [zero_mul] at hhalf
      refine hhalf.congr' ?_
      filter_upwards [hd1] with N hdN1
      have hd_pos : (0 : ℝ) < d N := Nat.cast_pos.mpr (by omega)
      field_simp [hd_pos.ne']
    have hlog_aux2 : Tendsto
        (fun N ↦ (1 / (2 * (d N : ℝ))) *
          (Real.log (4 * (Real.log q + Real.log 8 / (N : ℝ))) -
            1 - Real.log ((q : ℝ) - 1)))
        atTop (𝓝 0) := by
      have harg_lim : Tendsto
          (fun N : ℕ ↦ Real.log (4 * (Real.log q + Real.log 8 / (N : ℝ))) -
            1 - Real.log ((q : ℝ) - 1))
          atTop (𝓝 (Real.log (4 * Real.log q) - 1 - Real.log ((q : ℝ) - 1))) := by
        have h1 : Tendsto (fun N : ℕ ↦ Real.log 8 / (N : ℝ)) atTop (𝓝 0) := by
          have h := (tendsto_const_nhds (x := Real.log 8)).mul
            (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
          rw [mul_zero] at h
          exact h.congr fun _ ↦ by ring
        have h2 : Tendsto (fun N : ℕ ↦ Real.log (4 * (Real.log q + Real.log 8 / (N : ℝ))))
            atTop (𝓝 (Real.log (4 * Real.log q))) :=
          (Real.continuousAt_log (by positivity)).tendsto.comp
            (by simpa using tendsto_const_nhds.mul (tendsto_const_nhds.add h1))
        exact (h2.sub tendsto_const_nhds).sub tendsto_const_nhds
      have hinv2d : Tendsto (fun N ↦ 1 / (2 * (d N : ℝ))) atTop (𝓝 0) := by
        simpa [one_div, mul_comm] using
          (tendsto_one_div_atTop_nhds_zero_nat.comp hd_top).mul_const ((1 : ℝ) / 2)
      simpa using hinv2d.mul harg_lim
    have hlog_ch_scaled : Tendsto
        (fun N : ℕ ↦ (1 / (2 * (d N : ℝ))) *
          ((1 / (d N : ℝ)) * Real.log (N.choose (d N) : ℝ) -
            Real.log ((N : ℝ) / (d N : ℝ)) - 1))
        atTop (𝓝 0) := by
      have hinv2d : Tendsto (fun N ↦ 1 / (2 * (d N : ℝ))) atTop (𝓝 0) := by
        simpa [one_div, mul_comm] using
          (tendsto_one_div_atTop_nhds_zero_nat.comp hd_top).mul_const ((1 : ℝ) / 2)
      simpa using hinv2d.mul hch_lim
    have hcomb := (((hlog_ch_scaled.sub hsubexp).sub hlog_d_div).sub hlog_aux2)
    simp only [sub_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [hd1, hratio_half, hN1, hbdd] with N hdN1 hrat hNN1 hbddN
    have hd_pos : (0 : ℝ) < d N := Nat.cast_pos.mpr (by omega)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hd_le_N : d N ≤ N := by
      have : (d N : ℝ) < (N : ℝ) := (div_lt_one hN_pos).mp (by linarith)
      exact Nat.le_of_lt (by exact_mod_cast this)
    have hch_pos : 0 < (N.choose (d N) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hd_le_N)
    have hBH_pos : 0 < bhInt (d N) q := by
      rw [bhInt_def]
      exact lt_of_lt_of_le zero_lt_one (le_csSup hbddN (one_mem_bhIntRatios hdN1))
    have hL_pos : 0 < L N := by dsimp only [L]; positivity
    have hU_pos : 0 < U N := by dsimp only [U]; positivity
    have hinner_pos : 0 < (N : ℝ) * Real.log q + Real.log 8 := by positivity
    have hsq_eq : (2 * Real.sqrt ((N : ℝ) * Real.log q + Real.log 8)) ^ 2 =
        (N : ℝ) * (4 * (Real.log q + Real.log 8 / (N : ℝ))) := by
      rw [mul_pow, Real.sq_sqrt hinner_pos.le]; field_simp [hN_pos.ne']; ring
    have hlog2 : 2 * Real.log (2 * Real.sqrt ((N : ℝ) * Real.log q + Real.log 8)) =
        Real.log (N : ℝ) + Real.log (4 * (Real.log q + Real.log 8 / (N : ℝ))) := by
      have h1 : Real.log ((2 * Real.sqrt ((N : ℝ) * Real.log q + Real.log 8)) ^ 2) =
          2 * Real.log (2 * Real.sqrt ((N : ℝ) * Real.log q + Real.log 8)) := by
        rw [Real.log_pow]; norm_num
      rw [← h1, hsq_eq, Real.log_mul hN_pos.ne' (by positivity)]
    rw [Real.log_div hL_pos.ne' hU_pos.ne']
    have hL_log : Real.log (L N) =
        (-(1 : ℝ) / (d N : ℝ)) * Real.log (bhInt (d N) q) +
          (-((d N : ℝ) - 1) / (2 * (d N : ℝ) ^ 2)) * Real.log (N.choose (d N) : ℝ) +
          (-((d N : ℝ) - 1) / (2 * (d N : ℝ))) * Real.log ((q : ℝ) - 1) := by
      dsimp only [L]
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_rpow hBH_pos, Real.log_rpow hch_pos, Real.log_rpow hq1_pos]
    have hU_log : Real.log (U N) =
        ((1 : ℝ) / (d N : ℝ)) * Real.log (2 * Real.sqrt ((N : ℝ) * Real.log q + Real.log 8)) +
          (-(1 : ℝ) / (2 * (d N : ℝ))) * Real.log (N.choose (d N) : ℝ) +
          (-(1 : ℝ) / 2) * Real.log ((q : ℝ) - 1) := by
      dsimp only [U]
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_rpow (by positivity), Real.log_rpow hch_pos, Real.log_rpow hq1_pos]
    have hlog_div : Real.log ((N : ℝ) / (d N : ℝ)) = Real.log (N : ℝ) - Real.log (d N : ℝ) :=
      Real.log_div hN_pos.ne' hd_pos.ne'
    rw [hL_log, hU_log, hlog_div]
    have hlog_sqrt_val :
        Real.log (2 * Real.sqrt ((N : ℝ) * Real.log q + Real.log 8)) =
          (Real.log (N : ℝ) + Real.log (4 * (Real.log q + Real.log 8 / (N : ℝ)))) / 2 := by
      linarith
    rw [hlog_sqrt_val]
    field_simp [hd_pos.ne']; ring
  have hL_lim : Tendsto (fun N ↦ L N / target N) atTop (𝓝 1) := by
    have hprod := hLU_lim.mul hU_lim
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [hd1, hratio_half, hN1] with N hdN1 hrat hNN1
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hd_le_N : d N ≤ N := by
      have : (d N : ℝ) < (N : ℝ) := (div_lt_one hN_pos).mp (by linarith)
      exact Nat.le_of_lt (by exact_mod_cast this)
    have hch_pos : 0 < (N.choose (d N) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hd_le_N)
    have hU_pos : 0 < U N := by dsimp only [U]; positivity
    field_simp [hU_pos.ne']
  have hsand : ∀ᶠ N in atTop,
      L N / target N ≤ layerBohrRadius N q (d N) / target N ∧
        layerBohrRadius N q (d N) / target N ≤ U N / target N := by
    filter_upwards [hd1, hratio_half, hN1, hbdd] with N hdN1 hrat hNN1 hbddN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hd_le_N : d N ≤ N := by
      have : (d N : ℝ) < (N : ℝ) := (div_lt_one hN_pos).mp (by linarith)
      exact Nat.le_of_lt (by exact_mod_cast this)
    have hT_pos : 0 < target N := by dsimp only [target]; positivity
    obtain ⟨hlo, hhi⟩ := interaction_bohr_radius_bounds hq hdN1 hd_le_N hbddN
    exact ⟨div_le_div_of_nonneg_right hlo hT_pos.le,
      div_le_div_of_nonneg_right hhi hT_pos.le⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hL_lim hU_lim
    (hsand.mono fun _ h ↦ h.1) (hsand.mono fun _ h ↦ h.2)

/-- **Two contrasting Bohr regimes** (`\label{cor:bohr-complementary-regimes}`):
(1) When `log N = o(d)`, `R_{N,q}^{(d)} = (1 + o(1)) √(d / (e(q-1)N))`.
(2) When `d ~ τ log N` (`0 < τ`), `R_{N,q}^{(d)} = (1 + o(1)) e^{1/(2τ)} √(d / (e(q-1)N))`. -/
theorem bohr_complementary_regimes {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {d : ℕ → ℕ} (hd_top : Tendsto d atTop atTop)
    (hd_oN : Tendsto (fun N ↦ (d N : ℝ) / (N : ℝ)) atTop (𝓝 0))
    (hbdd : ∀ᶠ N in atTop, BddAbove (bhIntRatios (d N) q))
    (hsubexp : Tendsto (fun N ↦ Real.log (bhInt (d N) q) / (d N : ℝ)) atTop (𝓝 0)) :
    (Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) / (d N : ℝ)) atTop (𝓝 0) →
      Tendsto
        (fun N : ℕ ↦ layerBohrRadius N q (d N) /
          Real.sqrt ((d N : ℝ) / (Real.exp 1 * ((q : ℝ) - 1) * (N : ℝ))))
        atTop (𝓝 1)) ∧
    (∀ {τ : ℝ}, 0 < τ →
      Tendsto (fun N : ℕ ↦ (d N : ℝ) / Real.log (N : ℝ)) atTop (𝓝 τ) →
      Tendsto
        (fun N : ℕ ↦ layerBohrRadius N q (d N) /
          (Real.exp (1 / (2 * τ)) *
            Real.sqrt ((d N : ℝ) / (Real.exp 1 * ((q : ℝ) - 1) * (N : ℝ)))))
        atTop (𝓝 1)) := by
  have hmain := interaction_bohr_radius_asymptotic hq hd_top hd_oN hbdd hsubexp
  have hd1 : ∀ᶠ N in atTop, 1 ≤ d N := hd_top.eventually (Filter.eventually_ge_atTop 1)
  have hN2 : ∀ᶠ N in atTop, 2 ≤ N := Filter.eventually_ge_atTop 2
  refine ⟨fun hlogN ↦ ?_, fun {τ} hτ hsim ↦ ?_⟩
  · have hpow_lim : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / (2 * (d N : ℝ))))
        atTop (𝓝 1) := by
      have hexp := Real.continuous_exp.continuousAt.tendsto.comp (hlogN.mul_const ((1 : ℝ) / 2))
      rw [zero_mul, Real.exp_zero] at hexp
      refine hexp.congr' ?_
      filter_upwards [hd1, hN2] with N hdN1 hNN2
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hd_pos : (0 : ℝ) < d N := Nat.cast_pos.mpr (by omega)
      dsimp only [Function.comp_def]
      rw [Real.rpow_def_of_pos hN_pos]
      congr 1; ring
    have hprod := hmain.mul hpow_lim
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [hd1, hN2] with N hdN1 hNN2
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hpow_ne : (N : ℝ) ^ ((1 : ℝ) / (2 * (d N : ℝ))) ≠ 0 :=
      (Real.rpow_pos_of_pos hN_pos _).ne'
    field_simp [hpow_ne]
  · have hratio_lim : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) / (2 * (d N : ℝ)))
        atTop (𝓝 (1 / (2 * τ))) := by
      have hinv := (hsim.inv₀ hτ.ne').mul_const ((1 : ℝ) / 2)
      have hconst : τ⁻¹ * ((1 : ℝ) / 2) = 1 / (2 * τ) := by field_simp [hτ.ne']
      rw [hconst] at hinv
      refine hinv.congr' ?_
      filter_upwards [hd1, hN2] with N hdN1 hNN2
      have hd_pos : (0 : ℝ) < d N := Nat.cast_pos.mpr (by omega)
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      field_simp [hd_pos.ne', hlogN_pos.ne']
    have hpow_lim : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / (2 * (d N : ℝ))))
        atTop (𝓝 (Real.exp (1 / (2 * τ)))) := by
      have hexp := Real.continuous_exp.continuousAt.tendsto.comp hratio_lim
      refine hexp.congr' ?_
      filter_upwards [hd1, hN2] with N hdN1 hNN2
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hd_pos : (0 : ℝ) < d N := Nat.cast_pos.mpr (by omega)
      dsimp only [Function.comp_def]
      rw [Real.rpow_def_of_pos hN_pos]
      congr 1; ring
    have hdiv_lim := hpow_lim.div_const (Real.exp (1 / (2 * τ)))
    rw [div_self (Real.exp_pos _).ne'] at hdiv_lim
    have hprod := hmain.mul hdiv_lim
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [hd1, hN2] with N hdN1 hNN2
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hpow_ne : (N : ℝ) ^ ((1 : ℝ) / (2 * (d N : ℝ))) ≠ 0 :=
      (Real.rpow_pos_of_pos hN_pos _).ne'
    field_simp [hpow_ne]

/-- **Critical logarithmic scale** (`\label{eq:bohr-critical-scale}`): at `d(N) ~ log N`,
`R_{N,q}^{(d(N))} = (1 + o(1)) √(log N / ((q - 1) N))`. -/
theorem bohr_critical_scale {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {d : ℕ → ℕ} (hd_top : Tendsto d atTop atTop)
    (hd_oN : Tendsto (fun N ↦ (d N : ℝ) / (N : ℝ)) atTop (𝓝 0))
    (hbdd : ∀ᶠ N in atTop, BddAbove (bhIntRatios (d N) q))
    (hsubexp : Tendsto (fun N ↦ Real.log (bhInt (d N) q) / (d N : ℝ)) atTop (𝓝 0))
    (hcrit : Tendsto (fun N ↦ (d N : ℝ) / Real.log (N : ℝ)) atTop (𝓝 1)) :
    Tendsto
      (fun N ↦ layerBohrRadius N q (d N) /
        Real.sqrt (Real.log (N : ℝ) / (((q : ℝ) - 1) * (N : ℝ))))
      atTop (𝓝 1) := by
  have hreg := (bohr_complementary_regimes hq hd_top hd_oN hbdd hsubexp).2 zero_lt_one hcrit
  have hsqrt_crit : Tendsto
      (fun N : ℕ ↦ Real.sqrt ((d N : ℝ) / Real.log (N : ℝ))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun N : ℕ ↦ Real.sqrt ((d N : ℝ) / Real.log (N : ℝ)))
        atTop (𝓝 (Real.sqrt 1)) := (Real.continuous_sqrt.tendsto 1).comp hcrit
    simpa using h1
  have hprod := hreg.mul hsqrt_crit
  rw [one_mul] at hprod
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hd1 : ∀ᶠ N in atTop, 1 ≤ d N := hd_top.eventually (Filter.eventually_ge_atTop 1)
  have hN2 : ∀ᶠ N in atTop, 2 ≤ N := Filter.eventually_ge_atTop 2
  refine hprod.congr' ?_
  filter_upwards [hd1, hN2] with N hdN1 hNN2
  have hd_pos : (0 : ℝ) < d N := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hexp_half : Real.exp (1 / (2 * (1 : ℝ))) = Real.sqrt (Real.exp 1) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp]; ring_nf
  rw [hexp_half]
  have hsq1 : Real.sqrt (Real.exp 1) *
      Real.sqrt ((d N : ℝ) / (Real.exp 1 * ((q : ℝ) - 1) * (N : ℝ))) =
      Real.sqrt ((d N : ℝ) / (((q : ℝ) - 1) * (N : ℝ))) := by
    rw [← Real.sqrt_mul (Real.exp_pos 1).le]
    congr 1; field_simp [(Real.exp_pos 1).ne', hq1_pos.ne', hN_pos.ne']
  have hsq2 : Real.sqrt ((d N : ℝ) / (((q : ℝ) - 1) * (N : ℝ))) =
      Real.sqrt (Real.log (N : ℝ) / (((q : ℝ) - 1) * (N : ℝ))) *
        Real.sqrt ((d N : ℝ) / Real.log (N : ℝ)) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; field_simp [hq1_pos.ne', hN_pos.ne', hlogN_pos.ne']
  rw [hsq1, hsq2]
  have hs1 : Real.sqrt (Real.log (N : ℝ) / (((q : ℝ) - 1) * (N : ℝ))) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs2 : Real.sqrt ((d N : ℝ) / Real.log (N : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hs1, hs2]

end

end

end Papers.arxiv_2608_05366

