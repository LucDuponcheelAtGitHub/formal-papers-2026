module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dragomir Grozev, Navid Safaei, "Weighted
   Generalizations of Zagier's Phenomenon", arXiv:2609.24469, https://arxiv.org/abs/2609.24469.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2609_24469.ActionDefs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Action Composition, Normalization, Stabilizer Cosets, and Weight Properties

Formalizes the remainder of Section 2 (`sec:setup`) of
Grozev and Safaei, *Weighted Generalizations of Zagier's Phenomenon* (`arXiv:2609.24469`):
asymptotics and associativity of `P^γ`, sign normalization `ε_γ`, the stabilizer subgroup
`Γ_P` and right coset space `Γ_P \ Γ`, generator action identities, compatibility conditions,
and Properties (1), (2), (3) (non-aggregated) and (1'), (3') (aggregated).

## Main declarations

- `tendsto_pglAction_div_pow_atTop`, `tendsto_pglAction_div_pow_atBot`,
  `pglAction_mul`, `pglAsymp_mul`.
- `epsSign`, `normTransform`, `normTransform_mul_genT`, `normTransform_mul_genV`,
  `normTransform_mul_genU_of_pos`, `normTransform_mul_genU_of_neg`.
- `stabSubgroup`, `RightCoset`, `cosetMul`, `cosetNormTransform`.
- `IsCompatibleWeight`, `HasProp1`, `HasProp2`, `HasProp3`,
  `IsCompatibleCosetWeight`, `HasCosetProp1`, `HasCosetProp3`.

## Source correspondence

`Weighted_Generalizations_Zagier_Phenomenon.tex` (`sec:setup`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_24469

open Filter Matrix Topology
open scoped MatrixGroups

private lemma gl_det_sq' (g : GL (Fin 2) ℤ) :
    ((g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 -
      (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0) ^ 2 = 1 := by
  have hu : IsUnit ((g : Matrix (Fin 2) (Fin 2) ℤ).det) := by simp
  rcases Int.isUnit_iff.mp hu with h | h <;>
    rw [Matrix.det_fin_two] at h <;> rw [h] <;> norm_num

private lemma gl_row1_ne_zero' (g : GL (Fin 2) ℤ) :
    (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 ≠ 0 ∨ (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 ≠ 0 := by
  by_contra h
  push Not at h
  have hsq := gl_det_sq' g
  simp [h.1, h.2] at hsq

private lemma tendsto_affine_div_atTop_atBot (a b c d : ℝ) (hc0 : c = 0) (had : (a * d) ^ 2 = 1) :
    ((∀ x, c * x + d ≠ 0) ∧
      ((0 < a / d ∧ Tendsto (fun x ↦ (a * x + b) / (c * x + d)) atTop atTop ∧
          Tendsto (fun x ↦ (a * x + b) / (c * x + d)) atBot atBot) ∨
       (a / d < 0 ∧ Tendsto (fun x ↦ (a * x + b) / (c * x + d)) atTop atBot ∧
          Tendsto (fun x ↦ (a * x + b) / (c * x + d)) atBot atTop))) := by
  subst hc0
  have hd0 : d ≠ 0 := by
    intro hd
    rw [hd, mul_zero, zero_pow two_ne_zero] at had
    exact zero_ne_one had
  have ha0 : a ≠ 0 := by
    intro ha
    rw [ha, zero_mul, zero_pow two_ne_zero] at had
    exact zero_ne_one had
  have hfn : (fun x ↦ (a * x + b) / (0 * x + d)) = fun x ↦ (a / d) * x + b / d := by
    funext x; simp only [zero_mul, zero_add]; ring
  rw [hfn]
  refine ⟨fun x ↦ by simp [hd0], ?_⟩
  rcases lt_or_gt_of_ne (div_ne_zero ha0 hd0) with hneg | hpos
  · right
    refine ⟨hneg, ?_, ?_⟩
    · have h1 : Tendsto (fun x ↦ (a / d) * x) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg hneg tendsto_id
      exact tendsto_atBot_add_const_right _ (b / d) h1
    · have h1 : Tendsto (fun x ↦ (a / d) * x) atBot atTop :=
        Tendsto.const_mul_atBot_of_neg hneg tendsto_id
      exact tendsto_atTop_add_const_right _ (b / d) h1
  · left
    refine ⟨hpos, ?_, ?_⟩
    · have h1 : Tendsto (fun x ↦ (a / d) * x) atTop atTop :=
        Tendsto.const_mul_atTop hpos tendsto_id
      exact tendsto_atTop_add_const_right _ (b / d) h1
    · have h1 : Tendsto (fun x ↦ (a / d) * x) atBot atBot :=
        Tendsto.const_mul_atBot hpos tendsto_id
      exact tendsto_atBot_add_const_right _ (b / d) h1

private lemma int_sq_eq_one_of_mul_sq {x y : ℤ} (h : (x * y) ^ 2 = 1) : y ^ 2 = 1 := by
  have hy : IsUnit y := by
    rcases sq_eq_one_iff.mp h with h1 | h1
    · exact isUnit_iff_exists_inv.mpr ⟨x, by linarith⟩
    · exact isUnit_iff_exists_inv.mpr ⟨-x, by linarith⟩
  rcases Int.isUnit_iff.mp hy with rfl | rfl <;> norm_num

private lemma tendsto_pglAction_div_pow_aux (r : ℕ) {P : ℝ → ℝ} {L : ℝ}
    (hcontP : Continuous P)
    (hTop : Tendsto (fun x ↦ P x / x ^ (2 * r)) atTop (𝓝 L))
    (hBot : Tendsto (fun x ↦ P x / x ^ (2 * r)) atBot (𝓝 L))
    (g : GL (Fin 2) ℤ) :
    Tendsto (fun x ↦ glAction r P L g x / x ^ (2 * r)) atTop (𝓝 (glAsymp r P L g)) ∧
    Tendsto (fun x ↦ glAction r P L g x / x ^ (2 * r)) atBot (𝓝 (glAsymp r P L g)) := by
  set a : ℝ := (((g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ℝ)
  set b : ℝ := (((g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℤ) : ℝ)
  set cZ : ℤ := (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0
  set c : ℝ := (cZ : ℝ)
  set d : ℝ := (((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ℝ)
  by_cases hcZ : cZ = 0
  · have hc0 : c = 0 := by simp [c, hcZ]
    have hdet : (a * d - b * c) ^ 2 = 1 := by
      simp only [a, b, c, cZ, d]
      exact_mod_cast gl_det_sq' g
    have had : (a * d) ^ 2 = 1 := by simpa [hc0] using hdet
    have hdZ_sq : ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1) ^ 2 = 1 :=
      int_sq_eq_one_of_mul_sq (by simpa [cZ, hcZ] using gl_det_sq' g)
    have haZ_sq : ((g : Matrix (Fin 2) (Fin 2) ℤ) 0 0) ^ 2 = 1 :=
      int_sq_eq_one_of_mul_sq (by rw [mul_comm]; simpa [cZ, hcZ] using gl_det_sq' g)
    have hd2 : d ^ 2 = 1 := by simp only [d]; exact_mod_cast hdZ_sq
    have ha2 : a ^ 2 = 1 := by simp only [a]; exact_mod_cast haZ_sq
    have ha_div_d_sq : (a / d) ^ 2 = 1 := by rw [div_pow, ha2, hd2, div_one]
    have hasymp : glAsymp r P L g = L := by rw [glAsymp_def]; simp [cZ, hcZ]
    rw [hasymp]
    obtain ⟨hne, hdir⟩ := tendsto_affine_div_atTop_atBot a b c d hc0 had
    have ha0 : a ≠ 0 := fun ha ↦ by rw [ha, zero_pow two_ne_zero] at ha2; exact zero_ne_one ha2
    have hd_sq : d ^ (2 * r) = 1 := by rw [pow_mul, hd2, one_pow]
    have heq : ∀ x ≠ 0, a * x + b ≠ 0 → glAction r P L g x / x ^ (2 * r) =
        (P ((a * x + b) / (c * x + d)) / ((a * x + b) / (c * x + d)) ^ (2 * r)) *
          (((a * x + b) / (c * x + d)) / x) ^ (2 * r) := by
      intro x hx haxb
      rw [glAction_def]
      dsimp only
      have hne' : c * x + d ≠ 0 := hne x
      change (if c * x + d = 0 then L / c ^ (2 * r)
          else (c * x + d) ^ (2 * r) * P ((a * x + b) / (c * x + d))) / x ^ (2 * r) = _
      simp only [hne', ↓reduceIte]
      have hcd : (c * x + d) ^ (2 * r) = 1 := by simpa [hc0] using hd_sq
      rw [div_pow, div_pow, div_pow, hcd, one_mul, div_one]
      field_simp [pow_ne_zero (2 * r) haxb, pow_ne_zero (2 * r) hx]
    have hd0 : d ≠ 0 := fun hd ↦ by rw [hd, zero_pow two_ne_zero] at hd2; exact zero_ne_one hd2
    have hratio_top : Tendsto (fun x ↦ (((a * x + b) / (c * x + d)) / x) ^ (2 * r))
        atTop (𝓝 1) := by
      have hlin : Tendsto (fun x ↦ ((a * x + b) / (c * x + d)) / x) atTop (𝓝 (a / d)) := by
        have h1 : ∀ᶠ x : ℝ in atTop,
            ((a * x + b) / (c * x + d)) / x = a / d + (b / d) * x⁻¹ := by
          filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
          rw [hc0, zero_mul, zero_add]; field_simp [hx, hd0]
        refine Tendsto.congr' (EventuallyEq.symm h1) ?_
        simpa only [mul_zero, add_zero] using
          (tendsto_const_nhds (x := a / d)).add
            ((tendsto_const_nhds (x := b / d)).mul tendsto_inv_atTop_zero)
      have hpow := hlin.pow (2 * r)
      rwa [pow_mul, ha_div_d_sq, one_pow] at hpow
    have hratio_bot : Tendsto (fun x ↦ (((a * x + b) / (c * x + d)) / x) ^ (2 * r))
        atBot (𝓝 1) := by
      have hlin : Tendsto (fun x ↦ ((a * x + b) / (c * x + d)) / x) atBot (𝓝 (a / d)) := by
        have h1 : ∀ᶠ x : ℝ in atBot,
            ((a * x + b) / (c * x + d)) / x = a / d + (b / d) * x⁻¹ := by
          filter_upwards [eventually_ne_atBot (0 : ℝ)] with x hx
          rw [hc0, zero_mul, zero_add]; field_simp [hx, hd0]
        refine Tendsto.congr' (EventuallyEq.symm h1) ?_
        simpa only [mul_zero, add_zero] using
          (tendsto_const_nhds (x := a / d)).add
            ((tendsto_const_nhds (x := b / d)).mul tendsto_inv_atBot_zero)
      have hpow := hlin.pow (2 * r)
      rwa [pow_mul, ha_div_d_sq, one_pow] at hpow
    rcases hdir with ⟨_, ht_top, ht_bot⟩ | ⟨_, ht_top, ht_bot⟩
    · constructor
      · refine Tendsto.congr' ?_ (by simpa only [mul_one] using (hTop.comp ht_top).mul hratio_top)
        filter_upwards [eventually_ne_atTop (0 : ℝ), eventually_ne_atTop (-b / a)] with x hx hxa
        refine (heq x hx ?_).symm
        intro h0; exact hxa ((eq_div_iff ha0).mpr (by linarith))
      · refine Tendsto.congr' ?_ (by simpa only [mul_one] using (hBot.comp ht_bot).mul hratio_bot)
        filter_upwards [eventually_ne_atBot (0 : ℝ), eventually_ne_atBot (-b / a)] with x hx hxa
        refine (heq x hx ?_).symm
        intro h0; exact hxa ((eq_div_iff ha0).mpr (by linarith))
    · constructor
      · refine Tendsto.congr' ?_ (by simpa only [mul_one] using (hBot.comp ht_top).mul hratio_top)
        filter_upwards [eventually_ne_atTop (0 : ℝ), eventually_ne_atTop (-b / a)] with x hx hxa
        refine (heq x hx ?_).symm
        intro h0; exact hxa ((eq_div_iff ha0).mpr (by linarith))
      · refine Tendsto.congr' ?_ (by simpa only [mul_one] using (hTop.comp ht_bot).mul hratio_bot)
        filter_upwards [eventually_ne_atBot (0 : ℝ), eventually_ne_atBot (-b / a)] with x hx hxa
        refine (heq x hx ?_).symm
        intro h0; exact hxa ((eq_div_iff ha0).mpr (by linarith))
  · have hc0 : c ≠ 0 := Int.cast_ne_zero.mpr hcZ
    have hasymp : glAsymp r P L g = c ^ (2 * r) * P (a / c) := by
      rw [glAsymp_def]; dsimp only
      change (if cZ = 0 then L else c ^ (2 * r) * P (a / c)) = _
      simp only [hcZ, ↓reduceIte]
    rw [hasymp]
    have hcx_ne_top : ∀ᶠ x : ℝ in atTop, c * x + d ≠ 0 := by
      filter_upwards [eventually_ne_atTop (-d / c)] with x hx
      intro hzero; apply hx; field_simp [hc0]; linarith
    have hcx_ne_bot : ∀ᶠ x : ℝ in atBot, c * x + d ≠ 0 := by
      filter_upwards [eventually_ne_atBot (-d / c)] with x hx
      intro hzero; apply hx; field_simp [hc0]; linarith
    have hmob_top : Tendsto (fun x ↦ (a * x + b) / (c * x + d)) atTop (𝓝 (a / c)) := by
      have h1 : ∀ᶠ x : ℝ in atTop,
          (a * x + b) / (c * x + d) = (a + b * x⁻¹) / (c + d * x⁻¹) := by
        filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx; field_simp [hx]
      refine Tendsto.congr' (EventuallyEq.symm h1) ?_
      have hn : Tendsto (fun x ↦ a + b * x⁻¹) atTop (𝓝 a) := by
        simpa only [mul_zero, add_zero] using
          (tendsto_const_nhds (x := a)).add
            ((tendsto_const_nhds (x := b)).mul tendsto_inv_atTop_zero)
      have hd : Tendsto (fun x ↦ c + d * x⁻¹) atTop (𝓝 c) := by
        simpa only [mul_zero, add_zero] using
          (tendsto_const_nhds (x := c)).add
            ((tendsto_const_nhds (x := d)).mul tendsto_inv_atTop_zero)
      exact hn.div hd hc0
    have hmob_bot : Tendsto (fun x ↦ (a * x + b) / (c * x + d)) atBot (𝓝 (a / c)) := by
      have h1 : ∀ᶠ x : ℝ in atBot,
          (a * x + b) / (c * x + d) = (a + b * x⁻¹) / (c + d * x⁻¹) := by
        filter_upwards [eventually_ne_atBot (0 : ℝ)] with x hx; field_simp [hx]
      refine Tendsto.congr' (EventuallyEq.symm h1) ?_
      have hn : Tendsto (fun x ↦ a + b * x⁻¹) atBot (𝓝 a) := by
        simpa only [mul_zero, add_zero] using
          (tendsto_const_nhds (x := a)).add
            ((tendsto_const_nhds (x := b)).mul tendsto_inv_atBot_zero)
      have hd : Tendsto (fun x ↦ c + d * x⁻¹) atBot (𝓝 c) := by
        simpa only [mul_zero, add_zero] using
          (tendsto_const_nhds (x := c)).add
            ((tendsto_const_nhds (x := d)).mul tendsto_inv_atBot_zero)
      exact hn.div hd hc0
    have hpow_top : Tendsto (fun x ↦ ((c * x + d) / x) ^ (2 * r)) atTop (𝓝 (c ^ (2 * r))) := by
      have hlin : Tendsto (fun x ↦ (c * x + d) / x) atTop (𝓝 c) := by
        have h1 : ∀ᶠ x : ℝ in atTop, (c * x + d) / x = c + d * x⁻¹ := by
          filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx; field_simp [hx]
        refine Tendsto.congr' (EventuallyEq.symm h1) ?_
        simpa only [mul_zero, add_zero] using
          (tendsto_const_nhds (x := c)).add
            ((tendsto_const_nhds (x := d)).mul tendsto_inv_atTop_zero)
      exact hlin.pow (2 * r)
    have hpow_bot : Tendsto (fun x ↦ ((c * x + d) / x) ^ (2 * r)) atBot (𝓝 (c ^ (2 * r))) := by
      have hlin : Tendsto (fun x ↦ (c * x + d) / x) atBot (𝓝 c) := by
        have h1 : ∀ᶠ x : ℝ in atBot, (c * x + d) / x = c + d * x⁻¹ := by
          filter_upwards [eventually_ne_atBot (0 : ℝ)] with x hx; field_simp [hx]
        refine Tendsto.congr' (EventuallyEq.symm h1) ?_
        simpa only [mul_zero, add_zero] using
          (tendsto_const_nhds (x := c)).add
            ((tendsto_const_nhds (x := d)).mul tendsto_inv_atBot_zero)
      exact hlin.pow (2 * r)
    have hPmob_top : Tendsto (fun x ↦ P ((a * x + b) / (c * x + d))) atTop (𝓝 (P (a / c))) :=
      hcontP.continuousAt.tendsto.comp hmob_top
    have hPmob_bot : Tendsto (fun x ↦ P ((a * x + b) / (c * x + d))) atBot (𝓝 (P (a / c))) :=
      hcontP.continuousAt.tendsto.comp hmob_bot
    constructor
    · refine Tendsto.congr' ?_ (hpow_top.mul hPmob_top)
      filter_upwards [hcx_ne_top, eventually_ne_atTop (0 : ℝ)] with x hcx hx
      rw [glAction_def]; dsimp only
      change _ = (if c * x + d = 0 then L / c ^ (2 * r)
          else (c * x + d) ^ (2 * r) * P ((a * x + b) / (c * x + d))) / x ^ (2 * r)
      simp only [hcx, ↓reduceIte, div_pow]; ring
    · refine Tendsto.congr' ?_ (hpow_bot.mul hPmob_bot)
      filter_upwards [hcx_ne_bot, eventually_ne_atBot (0 : ℝ)] with x hcx hx
      rw [glAction_def]; dsimp only
      change _ = (if c * x + d = 0 then L / c ^ (2 * r)
          else (c * x + d) ^ (2 * r) * P ((a * x + b) / (c * x + d))) / x ^ (2 * r)
      simp only [hcx, ↓reduceIte, div_pow]; ring

theorem tendsto_pglAction_div_pow_atTop (r : ℕ) {P : ℝ → ℝ} {L : ℝ}
    (hcontP : Continuous P)
    (hTop : Tendsto (fun x ↦ P x / x ^ (2 * r)) atTop (𝓝 L))
    (hBot : Tendsto (fun x ↦ P x / x ^ (2 * r)) atBot (𝓝 L))
    (γ : PGL2Z) :
    Tendsto (fun x ↦ pglAction r P L γ x / x ^ (2 * r)) atTop (𝓝 (pglAsymp r P L γ)) := by
  induction γ using Matrix.ProjGenLinGroup.induction_on with | mk g =>
  simpa only [pglAction_mk, pglAsymp_mk] using
    (tendsto_pglAction_div_pow_aux r hcontP hTop hBot g).1

theorem tendsto_pglAction_div_pow_atBot (r : ℕ) {P : ℝ → ℝ} {L : ℝ}
    (hcontP : Continuous P)
    (hTop : Tendsto (fun x ↦ P x / x ^ (2 * r)) atTop (𝓝 L))
    (hBot : Tendsto (fun x ↦ P x / x ^ (2 * r)) atBot (𝓝 L))
    (γ : PGL2Z) :
    Tendsto (fun x ↦ pglAction r P L γ x / x ^ (2 * r)) atBot (𝓝 (pglAsymp r P L γ)) := by
  induction γ using Matrix.ProjGenLinGroup.induction_on with | mk g =>
  simpa only [pglAction_mk, pglAsymp_mk] using
    (tendsto_pglAction_div_pow_aux r hcontP hTop hBot g).2

private lemma dense_affine_ne_zero (c d : ℝ) (hcd : c ≠ 0 ∨ d ≠ 0) :
    IsOpen {x : ℝ | c * x + d ≠ 0} ∧ Dense {x : ℝ | c * x + d ≠ 0} := by
  by_cases hc : c = 0
  · have hd : d ≠ 0 := hcd.resolve_left (not_not.mpr hc)
    have hs : {x : ℝ | c * x + d ≠ 0} = Set.univ := by
      ext x; simp [hc, hd]
    rw [hs]
    exact ⟨isOpen_univ, dense_univ⟩
  · have hs : {x : ℝ | c * x + d ≠ 0} = {-d / c}ᶜ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff, not_iff_not]
      constructor
      · intro h; field_simp [hc]; linarith
      · intro h; rw [h]; field_simp [hc]; linarith
    rw [hs]
    exact ⟨isOpen_compl_singleton, dense_compl_singleton _⟩

theorem pglAction_mul (r : ℕ) {P : ℝ → ℝ} {L : ℝ}
    (hcontP : Continuous P)
    (hTop : Tendsto (fun x ↦ P x / x ^ (2 * r)) atTop (𝓝 L))
    (hBot : Tendsto (fun x ↦ P x / x ^ (2 * r)) atBot (𝓝 L))
    (γ σ : PGL2Z) (x : ℝ) :
    pglAction r (pglAction r P L γ) (pglAsymp r P L γ) σ x =
      pglAction r P L (γ * σ) x := by
  have h1 := continuous_pglAction_of_tendsto r hcontP hTop hBot γ
  have h1Top := tendsto_pglAction_div_pow_atTop r hcontP hTop hBot γ
  have h1Bot := tendsto_pglAction_div_pow_atBot r hcontP hTop hBot γ
  have hlhs : Continuous (pglAction r (pglAction r P L γ) (pglAsymp r P L γ) σ) :=
    continuous_pglAction_of_tendsto r h1 h1Top h1Bot σ
  have hrhs : Continuous (pglAction r P L (γ * σ)) :=
    continuous_pglAction_of_tendsto r hcontP hTop hBot (γ * σ)
  suffices hfun : pglAction r (pglAction r P L γ) (pglAsymp r P L γ) σ = pglAction r P L (γ * σ) by
    exact congrArg (· x) hfun
  induction γ using Matrix.ProjGenLinGroup.induction_on with | mk g₁ =>
  induction σ using Matrix.ProjGenLinGroup.induction_on with | mk g₂ =>
  set a₁ : ℝ := (((g₁ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ℝ)
  set b₁ : ℝ := (((g₁ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℤ) : ℝ)
  set c₁ : ℝ := (((g₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ℝ)
  set d₁ : ℝ := (((g₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ℝ)
  set a₂ : ℝ := (((g₂ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ℝ)
  set b₂ : ℝ := (((g₂ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℤ) : ℝ)
  set c₂ : ℝ := (((g₂ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ℝ)
  set d₂ : ℝ := (((g₂ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ℝ)
  set c₃ : ℝ := (((g₁ * g₂ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ)
  set d₃ : ℝ := (((g₁ * g₂ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℝ)
  have hc₃ : c₃ = c₁ * a₂ + d₁ * c₂ := by
    simp only [c₃, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Int.cast_add, Int.cast_mul, c₁, a₂, d₁, c₂]
  have hd₃ : d₃ = c₁ * b₂ + d₁ * d₂ := by
    simp only [d₃, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Int.cast_add, Int.cast_mul, c₁, b₂, d₁, d₂]
  have h2ne : c₂ ≠ 0 ∨ d₂ ≠ 0 := by
    rcases gl_row1_ne_zero' g₂ with h | h <;> [left; right] <;> exact Int.cast_ne_zero.mpr h
  have h3ne : c₃ ≠ 0 ∨ d₃ ≠ 0 := by
    rcases gl_row1_ne_zero' (g₁ * g₂) with h | h <;> [left; right] <;> exact Int.cast_ne_zero.mpr h
  have hd2 := dense_affine_ne_zero c₂ d₂ h2ne
  have hd3 := dense_affine_ne_zero c₃ d₃ h3ne
  have hdense : Dense ({t : ℝ | c₂ * t + d₂ ≠ 0} ∩ {t : ℝ | c₃ * t + d₃ ≠ 0}) :=
    hd2.2.inter_of_isOpen_left hd3.2 hd2.1
  refine Continuous.ext_on hdense hlhs hrhs ?_
  rintro t ⟨ht2, ht3⟩
  change c₂ * t + d₂ ≠ 0 at ht2
  change c₃ * t + d₃ ≠ 0 at ht3
  rw [pglAction_mk_of_ne (hx := ht2), ← map_mul, pglAction_mk_of_ne (hx := ht3)]
  have hden_lin : (c₂ * t + d₂) * (c₁ * ((a₂ * t + b₂) / (c₂ * t + d₂)) + d₁) = c₃ * t + d₃ := by
    rw [mul_add, ← mul_assoc, mul_comm (c₂ * t + d₂) c₁, mul_assoc c₁,
      mul_div_cancel₀ _ ht2, hc₃, hd₃]
    ring
  have ht1 : c₁ * ((a₂ * t + b₂) / (c₂ * t + d₂)) + d₁ ≠ 0 := by
    have hcalc : c₁ * ((a₂ * t + b₂) / (c₂ * t + d₂)) + d₁ = (c₃ * t + d₃) / (c₂ * t + d₂) :=
      (eq_div_iff ht2).mpr (by rw [mul_comm, hden_lin])
    rw [hcalc]
    exact div_ne_zero ht3 ht2
  rw [pglAction_mk_of_ne (hx := ht1)]
  have ha₃ : (((g₁ * g₂ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℝ) =
      a₁ * a₂ + b₁ * c₂ := by
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Int.cast_add, Int.cast_mul, a₁, a₂, b₁, c₂]
  have hb₃ : (((g₁ * g₂ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℝ) =
      a₁ * b₂ + b₁ * d₂ := by
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Int.cast_add, Int.cast_mul, a₁, b₂, b₁, d₂]
  rw [ha₃, hb₃]
  have hden : (c₂ * t + d₂) ^ (2 * r) *
      (c₁ * ((a₂ * t + b₂) / (c₂ * t + d₂)) + d₁) ^ (2 * r) = (c₃ * t + d₃) ^ (2 * r) := by
    rw [← mul_pow, hden_lin]
  have hnum_lin : (c₂ * t + d₂) * (a₁ * ((a₂ * t + b₂) / (c₂ * t + d₂)) + b₁) =
      (a₁ * a₂ + b₁ * c₂) * t + (a₁ * b₂ + b₁ * d₂) := by
    rw [mul_add, ← mul_assoc, mul_comm (c₂ * t + d₂) a₁, mul_assoc a₁, mul_div_cancel₀ _ ht2]
    ring
  have harg : (a₁ * ((a₂ * t + b₂) / (c₂ * t + d₂)) + b₁) /
      (c₁ * ((a₂ * t + b₂) / (c₂ * t + d₂)) + d₁) =
      ((a₁ * a₂ + b₁ * c₂) * t + (a₁ * b₂ + b₁ * d₂)) / (c₃ * t + d₃) := by
    rw [← mul_div_mul_left _ _ ht2, hnum_lin, hden_lin]
  rw [← mul_assoc, hden, harg]

theorem pglAsymp_mul (r : ℕ) {P : ℝ → ℝ} {L : ℝ}
    (hcontP : Continuous P)
    (hTop : Tendsto (fun x ↦ P x / x ^ (2 * r)) atTop (𝓝 L))
    (hBot : Tendsto (fun x ↦ P x / x ^ (2 * r)) atBot (𝓝 L))
    (γ σ : PGL2Z) :
    pglAsymp r (pglAction r P L γ) (pglAsymp r P L γ) σ = pglAsymp r P L (γ * σ) := by
  have h1 := continuous_pglAction_of_tendsto r hcontP hTop hBot γ
  have h1Top := tendsto_pglAction_div_pow_atTop r hcontP hTop hBot γ
  have h1Bot := tendsto_pglAction_div_pow_atBot r hcontP hTop hBot γ
  have hl := tendsto_pglAction_div_pow_atTop r h1 h1Top h1Bot σ
  have hr := tendsto_pglAction_div_pow_atTop r hcontP hTop hBot (γ * σ)
  have hfun : (fun x ↦ pglAction r (pglAction r P L γ) (pglAsymp r P L γ) σ x / x ^ (2 * r)) =
      fun x ↦ pglAction r P L (γ * σ) x / x ^ (2 * r) := by
    funext x
    rw [pglAction_mul r hcontP hTop hBot γ σ x]
  rw [hfun] at hl
  exact tendsto_nhds_unique hl hr

theorem tendsto_pglAction_div_pow_atTop_of_isTwoRoot {r : ℕ} {P : ℝ → ℝ}
    (hP : IsTwoRootPiecewisePoly r P) (γ : PGL2Z) :
    Tendsto (fun x ↦ pglAction r P hP.asympLimit γ x / x ^ (2 * r))
      atTop (𝓝 (pglAsymp r P hP.asympLimit γ)) :=
  tendsto_pglAction_div_pow_atTop r hP.continuous hP.tendsto_div_pow_atTop
    hP.tendsto_div_pow_atBot γ

theorem tendsto_pglAction_div_pow_atBot_of_isTwoRoot {r : ℕ} {P : ℝ → ℝ}
    (hP : IsTwoRootPiecewisePoly r P) (γ : PGL2Z) :
    Tendsto (fun x ↦ pglAction r P hP.asympLimit γ x / x ^ (2 * r))
      atBot (𝓝 (pglAsymp r P hP.asympLimit γ)) :=
  tendsto_pglAction_div_pow_atBot r hP.continuous hP.tendsto_div_pow_atTop
    hP.tendsto_div_pow_atBot γ

theorem pglAction_mul_of_isTwoRoot {r : ℕ} {P : ℝ → ℝ}
    (hP : IsTwoRootPiecewisePoly r P) (γ σ : PGL2Z) (x : ℝ) :
    pglAction r (pglAction r P hP.asympLimit γ) (pglAsymp r P hP.asympLimit γ) σ x =
      pglAction r P hP.asympLimit (γ * σ) x :=
  pglAction_mul r hP.continuous hP.tendsto_div_pow_atTop hP.tendsto_div_pow_atBot γ σ x

theorem pglAsymp_mul_of_isTwoRoot {r : ℕ} {P : ℝ → ℝ}
    (hP : IsTwoRootPiecewisePoly r P) (γ σ : PGL2Z) :
    pglAsymp r (pglAction r P hP.asympLimit γ) (pglAsymp r P hP.asympLimit γ) σ =
      pglAsymp r P hP.asympLimit (γ * σ) :=
  pglAsymp_mul r hP.continuous hP.tendsto_div_pow_atTop hP.tendsto_div_pow_atBot γ σ

theorem pglAction_zero_eq_pglAsymp_mul_genU (r : ℕ) (P : ℝ → ℝ) (L : ℝ) (γ : PGL2Z) :
    pglAction r P L γ 0 = pglAsymp r P L (γ * genU) := by
  induction γ using Matrix.ProjGenLinGroup.induction_on with | mk g =>
  rw [genU_def, ← map_mul, pglAction_mk, pglAsymp_mk, glAction_def, glAsymp_def]
  have h00 : (((g * glOfMat 0 1 1 0 (by decide) : GL (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ) 0 0) = (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 := by
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      glOfMat_zero_zero, glOfMat_one_zero, mul_zero, mul_one, zero_add]
  have h10 : (((g * glOfMat 0 1 1 0 (by decide) : GL (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ) 1 0) = (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 := by
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      glOfMat_zero_zero, glOfMat_one_zero, mul_zero, mul_one, zero_add]
  simp only [mul_zero, zero_add, h00, h10]
  by_cases hd : (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 0
  · have hdz : ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℝ) = 0 := by simp [hd]
    simp only [hd, Int.cast_zero, ↓reduceIte]
    have hc2 : ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 0) ^ 2 = 1 := by
      have hsq := gl_det_sq' g
      have hmul : ((g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 *
          (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0) ^ 2 = 1 := by
        simpa [hd] using hsq
      exact int_sq_eq_one_of_mul_sq hmul
    have hc2r : ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) ^ (2 * r) = 1 := by
      rw [pow_mul]
      have : ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) ^ 2 = 1 := by exact_mod_cast hc2
      rw [this, one_pow]
    rw [hc2r, div_one]
  · have hdz : ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd
    simp only [hd, hdz, ↓reduceIte]

theorem pglAction_mul_genU_zero (r : ℕ) (P : ℝ → ℝ) (L : ℝ) (γ : PGL2Z) :
    pglAction r P L (γ * genU) 0 = pglAsymp r P L γ := by
  rw [pglAction_zero_eq_pglAsymp_mul_genU, mul_assoc, genU_mul_self, mul_one]

@[simp]
theorem pglAsymp_mul_genT {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P) (γ : PGL2Z) :
    pglAsymp r P hP.asympLimit (γ * genT) = pglAsymp r P hP.asympLimit γ := by
  rw [← pglAsymp_mul_of_isTwoRoot hP γ genT]
  have ht1 : Tendsto (fun x : ℝ ↦ pglAction r P hP.asympLimit γ (x + 1) / (x + 1) ^ (2 * r))
      atTop (𝓝 (pglAsymp r P hP.asympLimit γ)) :=
    (tendsto_pglAction_div_pow_atTop_of_isTwoRoot hP γ).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_id)
  have hrat : Tendsto (fun x : ℝ ↦ ((x + 1) / x) ^ (2 * r)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ ↦ (x + 1) / x) atTop (𝓝 1) := by
      refine Tendsto.congr' ?_ (by simpa only [add_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero)
      filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx; field_simp [hx]
    simpa only [one_pow] using h1.pow (2 * r)
  have hl : Tendsto (fun x : ℝ ↦ pglAction r P hP.asympLimit γ (x + 1) / x ^ (2 * r))
      atTop (𝓝 (pglAsymp r P hP.asympLimit γ)) := by
    refine Tendsto.congr' ?_ (by simpa only [mul_one] using ht1.mul hrat)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hx0 : x ≠ 0 := hx.ne'
    have hx1 : x + 1 ≠ 0 := by linarith
    rw [div_pow]; field_simp [pow_ne_zero _ hx0, pow_ne_zero _ hx1]
  have hr : Tendsto (fun x : ℝ ↦ pglAction r (pglAction r P hP.asympLimit γ)
      (pglAsymp r P hP.asympLimit γ) genT x / x ^ (2 * r)) atTop
      (𝓝 (pglAsymp r (pglAction r P hP.asympLimit γ) (pglAsymp r P hP.asympLimit γ) genT)) :=
    tendsto_pglAction_div_pow_atTop r (continuous_pglAction hP γ)
      (tendsto_pglAction_div_pow_atTop_of_isTwoRoot hP γ)
      (tendsto_pglAction_div_pow_atBot_of_isTwoRoot hP γ) genT
  simp only [pglAction_genT] at hr
  exact tendsto_nhds_unique hr hl

@[simp]
theorem pglAsymp_mul_genT_inv {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P) (γ : PGL2Z) :
    pglAsymp r P hP.asympLimit (γ * genT⁻¹) = pglAsymp r P hP.asympLimit γ := by
  have := pglAsymp_mul_genT hP (γ * genT⁻¹)
  rw [mul_assoc, inv_mul_cancel, mul_one] at this
  exact this.symm

@[simp]
theorem pglAsymp_mul_genV {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P) (γ : PGL2Z) :
    pglAsymp r P hP.asympLimit (γ * genV) = pglAsymp r P hP.asympLimit γ := by
  rw [← pglAsymp_mul_of_isTwoRoot hP γ genV]
  have h1 := (tendsto_pglAction_div_pow_atTop_of_isTwoRoot hP γ).comp tendsto_neg_atBot_atTop
  have h1' : Tendsto (fun x : ℝ ↦ pglAction r P hP.asympLimit γ (-x) / x ^ (2 * r))
      atBot (𝓝 (pglAsymp r P hP.asympLimit γ)) := by
    refine h1.congr fun x ↦ ?_
    dsimp only [Function.comp_def]
    rw [pow_mul (-x), neg_sq, ← pow_mul]
  have hr := tendsto_pglAction_div_pow_atBot r (continuous_pglAction hP γ)
    (tendsto_pglAction_div_pow_atTop_of_isTwoRoot hP γ)
    (tendsto_pglAction_div_pow_atBot_of_isTwoRoot hP γ) genV
  simp only [pglAction_genV] at hr
  exact tendsto_nhds_unique hr h1'

/-! ### Normalization `ε_γ` and Stabilizer Subgroup `Γ_P` -/

/-- Sign normalization `ε_γ ∈ {1, -1}` chosen so `ε_γ * pglAsymp r P L γ < 0` when
`pglAsymp r P L γ ≠ 0`. -/
noncomputable def epsSign (r : ℕ) (P : ℝ → ℝ) (L : ℝ) (γ : PGL2Z) : ℝ :=
  if pglAsymp r P L γ < 0 then 1 else -1

theorem epsSign_def (r : ℕ) (P : ℝ → ℝ) (L : ℝ) (γ : PGL2Z) :
    epsSign r P L γ = if pglAsymp r P L γ < 0 then 1 else -1 := by rfl

@[simp]
theorem epsSign_sq (r : ℕ) (P : ℝ → ℝ) (L : ℝ) (γ : PGL2Z) :
    epsSign r P L γ ^ 2 = 1 := by
  rw [epsSign_def]; split_ifs <;> norm_num

@[simp]
theorem abs_epsSign (r : ℕ) (P : ℝ → ℝ) (L : ℝ) (γ : PGL2Z) :
    |epsSign r P L γ| = 1 := by
  rw [epsSign_def]; split_ifs <;> norm_num

theorem epsSign_ne_zero (r : ℕ) (P : ℝ → ℝ) (L : ℝ) (γ : PGL2Z) :
    epsSign r P L γ ≠ 0 := by
  rw [epsSign_def]; split_ifs <;> norm_num

@[simp]
theorem epsSign_one {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P) :
    epsSign r P hP.asympLimit 1 = 1 := by
  rw [epsSign_def, pglAsymp_one]
  simp only [hP.asympLimit_neg, ↓reduceIte]

/-- Normalized transform `ε_γ P^γ` having negative leading asymptotic. -/
noncomputable def normTransform (r : ℕ) (P : ℝ → ℝ) (L : ℝ) (γ : PGL2Z) (x : ℝ) : ℝ :=
  epsSign r P L γ * pglAction r P L γ x

theorem normTransform_def (r : ℕ) (P : ℝ → ℝ) (L : ℝ) (γ : PGL2Z) (x : ℝ) :
    normTransform r P L γ x = epsSign r P L γ * pglAction r P L γ x := by rfl

@[simp]
theorem normTransform_one {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P) (x : ℝ) :
    normTransform r P hP.asympLimit 1 x = P x := by
  rw [normTransform_def, epsSign_one hP, one_mul, pglAction_one]

theorem continuous_normTransform {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P) (γ : PGL2Z) :
    Continuous (normTransform r P hP.asympLimit γ) := by
  have hfn : normTransform r P hP.asympLimit γ =
      fun x ↦ epsSign r P hP.asympLimit γ * pglAction r P hP.asympLimit γ x :=
    funext (normTransform_def r P hP.asympLimit γ)
  rw [hfn]
  exact continuous_const.mul (continuous_pglAction hP γ)

theorem normTransform_asymp_neg {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P) (γ : PGL2Z) :
    epsSign r P hP.asympLimit γ * pglAsymp r P hP.asympLimit γ < 0 := by
  rw [epsSign_def]
  have hne := pglAsymp_ne_zero hP γ
  split_ifs with h
  · simpa using h
  · have hpos : 0 < pglAsymp r P hP.asympLimit γ := lt_of_le_of_ne (not_lt.mp h) hne.symm
    linarith

@[simp]
theorem abs_normTransform (r : ℕ) (P : ℝ → ℝ) (L : ℝ) (γ : PGL2Z) (x : ℝ) :
    |normTransform r P L γ x| = |pglAction r P L γ x| := by
  rw [normTransform_def, abs_mul, abs_epsSign, one_mul]

@[simp]
theorem epsSign_mul_genT {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P) (γ : PGL2Z) :
    epsSign r P hP.asympLimit (γ * genT) = epsSign r P hP.asympLimit γ := by
  simp [epsSign_def]

@[simp]
theorem epsSign_mul_genT_inv {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P) (γ : PGL2Z) :
    epsSign r P hP.asympLimit (γ * genT⁻¹) = epsSign r P hP.asympLimit γ := by
  simp [epsSign_def]

@[simp]
theorem epsSign_mul_genV {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P) (γ : PGL2Z) :
    epsSign r P hP.asympLimit (γ * genV) = epsSign r P hP.asympLimit γ := by
  simp [epsSign_def]

@[simp]
theorem normTransform_mul_genT {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (γ : PGL2Z) (x : ℝ) :
    normTransform r P hP.asympLimit (γ * genT) x = normTransform r P hP.asympLimit γ (x + 1) := by
  rw [normTransform_def, normTransform_def, epsSign_mul_genT,
    ← pglAction_mul_of_isTwoRoot hP γ genT, pglAction_genT]

@[simp]
theorem normTransform_mul_genT_inv {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (γ : PGL2Z) (x : ℝ) :
    normTransform r P hP.asympLimit (γ * genT⁻¹) x =
      normTransform r P hP.asympLimit γ (x - 1) := by
  rw [normTransform_def, normTransform_def, epsSign_mul_genT_inv,
    ← pglAction_mul_of_isTwoRoot hP γ genT⁻¹, pglAction_genT_inv]

@[simp]
theorem normTransform_mul_genV {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (γ : PGL2Z) (x : ℝ) :
    normTransform r P hP.asympLimit (γ * genV) x =
      normTransform r P hP.asympLimit γ (-x) := by
  rw [normTransform_def, normTransform_def, epsSign_mul_genV,
    ← pglAction_mul_of_isTwoRoot hP γ genV, pglAction_genV]

theorem normTransform_zero_ne_zero {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (γ : PGL2Z) :
    normTransform r P hP.asympLimit γ 0 ≠ 0 := by
  rw [normTransform_def, pglAction_zero_eq_pglAsymp_mul_genU]
  exact mul_ne_zero (epsSign_ne_zero _ _ _ _) (pglAsymp_ne_zero hP _)

theorem epsSign_mul_genU_of_pos {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {γ : PGL2Z} (hpos : 0 < normTransform r P hP.asympLimit γ 0) :
    epsSign r P hP.asympLimit (γ * genU) = -epsSign r P hP.asympLimit γ := by
  rw [normTransform_def, pglAction_zero_eq_pglAsymp_mul_genU] at hpos
  rw [epsSign_def, epsSign_def]
  have hne := pglAsymp_ne_zero hP (γ * genU)
  by_cases h : pglAsymp r P hP.asympLimit γ < 0
  · have hpos' : 0 < pglAsymp r P hP.asympLimit (γ * genU) := by
      have : epsSign r P hP.asympLimit γ = 1 := by simp [epsSign_def, h]
      rwa [this, one_mul] at hpos
    simp [h, not_lt.mpr hpos'.le]
  · have hneg' : pglAsymp r P hP.asympLimit (γ * genU) < 0 := by
      have : epsSign r P hP.asympLimit γ = -1 := by simp [epsSign_def, h]
      rw [this] at hpos; linarith
    simp [h, hneg']

theorem epsSign_mul_genU_of_neg {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {γ : PGL2Z} (hneg : normTransform r P hP.asympLimit γ 0 < 0) :
    epsSign r P hP.asympLimit (γ * genU) = epsSign r P hP.asympLimit γ := by
  rw [normTransform_def, pglAction_zero_eq_pglAsymp_mul_genU] at hneg
  rw [epsSign_def, epsSign_def]
  by_cases h : pglAsymp r P hP.asympLimit γ < 0
  · have hneg' : pglAsymp r P hP.asympLimit (γ * genU) < 0 := by
      have : epsSign r P hP.asympLimit γ = 1 := by simp [epsSign_def, h]
      rwa [this, one_mul] at hneg
    simp [h, hneg']
  · have hpos' : 0 < pglAsymp r P hP.asympLimit (γ * genU) := by
      have : epsSign r P hP.asympLimit γ = -1 := by simp [epsSign_def, h]
      rw [this] at hneg; linarith
    simp [h, not_lt.mpr hpos'.le]

theorem normTransform_mul_genU_zero_pos_iff {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (γ : PGL2Z) :
    0 < normTransform r P hP.asympLimit (γ * genU) 0 ↔
      0 < normTransform r P hP.asympLimit γ 0 := by
  suffices h : ∀ σ : PGL2Z, 0 < normTransform r P hP.asympLimit σ 0 →
      0 < normTransform r P hP.asympLimit (σ * genU) 0 by
    refine ⟨fun hU ↦ ?_, h γ⟩
    simpa [mul_assoc, genU_mul_self] using h (γ * genU) hU
  intro σ hσ
  rw [normTransform_def, epsSign_mul_genU_of_pos hP hσ, pglAction_mul_genU_zero]
  linarith [normTransform_asymp_neg hP σ]

theorem normTransform_mul_genU_of_pos {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {γ : PGL2Z} (hpos : 0 < normTransform r P hP.asympLimit γ 0) {x : ℝ} (hx : x ≠ 0) :
    normTransform r P hP.asympLimit (γ * genU) x =
      -(x ^ (2 * r) * normTransform r P hP.asympLimit γ (1 / x)) := by
  rw [normTransform_def, epsSign_mul_genU_of_pos hP hpos, ← pglAction_mul_of_isTwoRoot hP γ genU,
    pglAction_genU_ne_zero _ _ _ hx, normTransform_def]
  ring

theorem normTransform_mul_genU_of_neg {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {γ : PGL2Z} (hneg : normTransform r P hP.asympLimit γ 0 < 0) {x : ℝ} (hx : x ≠ 0) :
    normTransform r P hP.asympLimit (γ * genU) x =
      x ^ (2 * r) * normTransform r P hP.asympLimit γ (1 / x) := by
  rw [normTransform_def, epsSign_mul_genU_of_neg hP hneg, ← pglAction_mul_of_isTwoRoot hP γ genU,
    pglAction_genU_ne_zero _ _ _ hx, normTransform_def]
  ring

private lemma normTransform_eq_self_action {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {δ : PGL2Z} (hδ : normTransform r P hP.asympLimit δ = P) (γ : PGL2Z) :
    normTransform r P hP.asympLimit (δ * γ) = normTransform r P hP.asympLimit γ := by
  set L := hP.asympLimit
  set s := epsSign r P L δ
  have hact : (fun t ↦ pglAction r (normTransform r P L δ) L γ t) =
      fun t ↦ s * pglAction r P L (δ * γ) t := by
    funext t
    have hL : pglAsymp r P L δ = s * L := by
      have htop1 := tendsto_pglAction_div_pow_atTop_of_isTwoRoot hP δ
      have htop2 : Tendsto (fun x ↦ normTransform r P L δ x / x ^ (2 * r)) atTop (𝓝 L) := by
        simpa [hδ] using hP.tendsto_div_pow_atTop
      have htop3 : Tendsto (fun x ↦ normTransform r P L δ x / x ^ (2 * r))
          atTop (𝓝 (s * pglAsymp r P L δ)) := by
        simpa [normTransform_def, mul_div_assoc] using htop1.const_mul s
      have hsq : s ^ 2 = 1 := epsSign_sq r P L δ
      have hse := tendsto_nhds_unique htop3 htop2
      calc pglAsymp r P L δ = s ^ 2 * pglAsymp r P L δ := by rw [hsq, one_mul]
        _ = s * (s * pglAsymp r P L δ) := by ring
        _ = s * L := by rw [hse]
    calc pglAction r (normTransform r P L δ) L γ t
        = pglAction r (fun u ↦ s * pglAction r P L δ u) (s * pglAsymp r P L δ) γ t := by
          have hsL : s * pglAsymp r P L δ = L := by
            rw [hL, ← mul_assoc, ← sq, epsSign_sq, one_mul]
          have hfn : normTransform r P L δ = fun u ↦ s * pglAction r P L δ u :=
            funext (normTransform_def r P L δ)
          rw [hfn, hsL]
      _ = s * pglAction r (pglAction r P L δ) (pglAsymp r P L δ) γ t :=
          pglAction_smul_fun r (pglAction r P L δ) (pglAsymp r P L δ) s γ t
      _ = s * pglAction r P L (δ * γ) t := by
          rw [pglAction_mul_of_isTwoRoot hP δ γ t]
  have hasymp : pglAsymp r P L γ = s * pglAsymp r P L (δ * γ) := by
    have ht1 : Tendsto (fun x ↦ pglAction r (normTransform r P L δ) L γ x / x ^ (2 * r))
        atTop (𝓝 (pglAsymp r P L γ)) := by
      simpa [hδ] using tendsto_pglAction_div_pow_atTop_of_isTwoRoot hP γ
    have ht2 : Tendsto (fun x ↦ s * pglAction r P L (δ * γ) x / x ^ (2 * r))
        atTop (𝓝 (s * pglAsymp r P L (δ * γ))) := by
      simpa [mul_div_assoc] using
        (tendsto_pglAction_div_pow_atTop_of_isTwoRoot hP (δ * γ)).const_mul s
    have hf : (fun x ↦ pglAction r (normTransform r P L δ) L γ x / x ^ (2 * r)) =
        fun x ↦ s * pglAction r P L (δ * γ) x / x ^ (2 * r) := by
      funext x
      have hx : pglAction r (normTransform r P L δ) L γ x = s * pglAction r P L (δ * γ) x :=
        congrFun hact x
      rw [hx]
    rw [hf] at ht1
    exact tendsto_nhds_unique ht1 ht2
  have heps : epsSign r P L (δ * γ) = s * epsSign r P L γ := by
    have hs1 : s = 1 ∨ s = -1 := by
      dsimp [s]; rw [epsSign_def]; split_ifs <;> simp
    have hne : pglAsymp r P L (δ * γ) ≠ 0 := pglAsymp_ne_zero hP (δ * γ)
    rw [epsSign_def, epsSign_def, hasymp]
    rcases hs1 with hs | hs <;> rw [hs] <;> split_ifs with h1 h2 <;>
      first | (norm_num; done) | linarith |
        exact absurd (by linarith : pglAsymp r P L (δ * γ) = 0) hne
  funext x
  have hx : pglAction r (normTransform r P L δ) L γ x = s * pglAction r P L (δ * γ) x :=
    congrFun hact x
  rw [normTransform_def, normTransform_def, heps]
  calc (s * epsSign r P L γ) * pglAction r P L (δ * γ) x
      = epsSign r P L γ * (s * pglAction r P L (δ * γ) x) := by ring
    _ = epsSign r P L γ * pglAction r (normTransform r P L δ) L γ x := by rw [← hx]
    _ = epsSign r P L γ * pglAction r P L γ x := by rw [hδ]

/-- The stabilizer subgroup `Γ_P = {δ ∈ PGL₂(ℤ) : ε_δ P^δ = P}`. -/
def stabSubgroup {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P) : Subgroup PGL2Z where
  carrier := {δ | normTransform r P hP.asympLimit δ = P}
  one_mem' := by funext x; exact normTransform_one hP x
  mul_mem' := by
    intro δ₁ δ₂ h1 h2
    change normTransform r P hP.asympLimit (δ₁ * δ₂) = P
    rw [normTransform_eq_self_action hP h1 δ₂, h2]
  inv_mem' := by
    intro δ hδ
    change normTransform r P hP.asympLimit δ⁻¹ = P
    have h1 := normTransform_eq_self_action hP hδ δ⁻¹
    rw [mul_inv_cancel] at h1
    rw [← h1]
    funext x; exact normTransform_one hP x

theorem mem_stabSubgroup_iff {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P) (δ : PGL2Z) :
    δ ∈ stabSubgroup hP ↔ normTransform r P hP.asympLimit δ = P :=
  Iff.rfl

theorem normTransform_stab_mul {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {δ : PGL2Z} (hδ : δ ∈ stabSubgroup hP) (γ : PGL2Z) (x : ℝ) :
    normTransform r P hP.asympLimit (δ * γ) x = normTransform r P hP.asympLimit γ x :=
  congrArg (· x) (normTransform_eq_self_action hP hδ γ)

/-- The coset space `Γ_P \ Γ` (right cosets `Γ_P γ` of `stabSubgroup hP` in `PGL2Z`). -/
def RightCoset {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P) : Type :=
  Quotient (QuotientGroup.rightRel (stabSubgroup hP))

/-- Canonical projection `Γ → Γ_P \ Γ`. -/
def toCoset {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P) (γ : PGL2Z) : RightCoset hP :=
  Quotient.mk (QuotientGroup.rightRel (stabSubgroup hP)) γ

theorem toCoset_surjective {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P) :
    Function.Surjective (toCoset hP) :=
  Quotient.mk_surjective

theorem toCoset_eq_iff {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P) (γ₁ γ₂ : PGL2Z) :
    toCoset hP γ₁ = toCoset hP γ₂ ↔ γ₂ * γ₁⁻¹ ∈ stabSubgroup hP := by
  simpa [toCoset, RightCoset] using
    (Quotient.eq (r := QuotientGroup.rightRel (stabSubgroup hP))).trans
      QuotientGroup.rightRel_apply

/-- Right multiplication `(Γ_P γ, σ) ↦ Γ_P (γ σ)` on `Γ_P \ Γ`. -/
def cosetMul {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (c : RightCoset hP) (σ : PGL2Z) : RightCoset hP :=
  Quotient.liftOn c (fun γ ↦ toCoset hP (γ * σ)) fun γ₁ γ₂ h ↦ by
    have hmem : γ₂ * γ₁⁻¹ ∈ stabSubgroup hP := QuotientGroup.rightRel_apply.mp h
    rw [toCoset_eq_iff]
    simpa [mul_assoc] using hmem

@[simp]
theorem cosetMul_toCoset {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P) (γ σ : PGL2Z) :
    cosetMul hP (toCoset hP γ) σ = toCoset hP (γ * σ) := by rfl

@[simp]
theorem cosetMul_one {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P) (c : RightCoset hP) :
    cosetMul hP c 1 = c := by
  obtain ⟨γ, rfl⟩ := toCoset_surjective hP c
  simp

theorem cosetMul_mul {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (c : RightCoset hP) (σ τ : PGL2Z) :
    cosetMul hP (cosetMul hP c σ) τ = cosetMul hP c (σ * τ) := by
  obtain ⟨γ, rfl⟩ := toCoset_surjective hP c
  simp [mul_assoc]

theorem cosetMul_bijective {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P) (σ : PGL2Z) :
    Function.Bijective (fun c : RightCoset hP ↦ cosetMul hP c σ) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun c ↦ cosetMul hP c σ⁻¹, ?_, ?_⟩
  · intro c; dsimp only; rw [cosetMul_mul, mul_inv_cancel, cosetMul_one]
  · intro c; dsimp only; rw [cosetMul_mul, inv_mul_cancel, cosetMul_one]

/-- Well-defined normalized transform `P_c := ε_γ P^γ` on the coset space `Γ_P \ Γ`. -/
noncomputable def cosetNormTransform {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (c : RightCoset hP) (x : ℝ) : ℝ :=
  Quotient.liftOn c (fun γ ↦ normTransform r P hP.asympLimit γ x) fun γ₁ γ₂ h ↦ by
    have hmem : γ₂ * γ₁⁻¹ ∈ stabSubgroup hP := QuotientGroup.rightRel_apply.mp h
    have h2 : (γ₂ * γ₁⁻¹) * γ₁ = γ₂ := by rw [mul_assoc, inv_mul_cancel, mul_one]
    rw [← h2, normTransform_stab_mul hP hmem γ₁ x]

@[simp]
theorem cosetNormTransform_toCoset {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (γ : PGL2Z) (x : ℝ) :
    cosetNormTransform hP (toCoset hP γ) x = normTransform r P hP.asympLimit γ x := by rfl

theorem continuous_cosetNormTransform {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (c : RightCoset hP) : Continuous (cosetNormTransform hP c) := by
  obtain ⟨γ, rfl⟩ := toCoset_surjective hP c
  have hfn : cosetNormTransform hP (toCoset hP γ) = normTransform r P hP.asympLimit γ :=
    funext (cosetNormTransform_toCoset hP γ)
  rw [hfn]
  exact continuous_normTransform hP γ

theorem cosetNormTransform_zero_ne_zero {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (c : RightCoset hP) : cosetNormTransform hP c 0 ≠ 0 := by
  obtain ⟨γ, rfl⟩ := toCoset_surjective hP c
  simpa using normTransform_zero_ne_zero hP γ

theorem cosetNormTransform_mul_genT {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (c : RightCoset hP) (x : ℝ) :
    cosetNormTransform hP (cosetMul hP c genT) x = cosetNormTransform hP c (x + 1) := by
  obtain ⟨γ, rfl⟩ := toCoset_surjective hP c
  rw [cosetMul_toCoset, cosetNormTransform_toCoset, cosetNormTransform_toCoset,
    normTransform_mul_genT]

theorem cosetNormTransform_mul_genT_inv {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (c : RightCoset hP) (x : ℝ) :
    cosetNormTransform hP (cosetMul hP c genT⁻¹) x = cosetNormTransform hP c (x - 1) := by
  obtain ⟨γ, rfl⟩ := toCoset_surjective hP c
  rw [cosetMul_toCoset, cosetNormTransform_toCoset, cosetNormTransform_toCoset,
    normTransform_mul_genT_inv]

theorem cosetNormTransform_mul_genV {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (c : RightCoset hP) (x : ℝ) :
    cosetNormTransform hP (cosetMul hP c genV) x = cosetNormTransform hP c (-x) := by
  obtain ⟨γ, rfl⟩ := toCoset_surjective hP c
  rw [cosetMul_toCoset, cosetNormTransform_toCoset, cosetNormTransform_toCoset,
    normTransform_mul_genV]

theorem cosetNormTransform_mul_genU_zero_pos_iff {r : ℕ} {P : ℝ → ℝ}
    (hP : IsTwoRootPiecewisePoly r P) (c : RightCoset hP) :
    0 < cosetNormTransform hP (cosetMul hP c genU) 0 ↔ 0 < cosetNormTransform hP c 0 := by
  obtain ⟨γ, rfl⟩ := toCoset_surjective hP c
  rw [cosetMul_toCoset, cosetNormTransform_toCoset, cosetNormTransform_toCoset]
  exact normTransform_mul_genU_zero_pos_iff hP γ

theorem cosetNormTransform_mul_genU_of_pos {r : ℕ} {P : ℝ → ℝ}
    (hP : IsTwoRootPiecewisePoly r P) {c : RightCoset hP}
    (hpos : 0 < cosetNormTransform hP c 0) {x : ℝ} (hx : x ≠ 0) :
    cosetNormTransform hP (cosetMul hP c genU) x =
      -(x ^ (2 * r) * cosetNormTransform hP c (1 / x)) := by
  obtain ⟨γ, rfl⟩ := toCoset_surjective hP c
  rw [cosetMul_toCoset, cosetNormTransform_toCoset, cosetNormTransform_toCoset]
  exact normTransform_mul_genU_of_pos hP hpos hx

theorem cosetNormTransform_mul_genU_of_neg {r : ℕ} {P : ℝ → ℝ}
    (hP : IsTwoRootPiecewisePoly r P) {c : RightCoset hP}
    (hneg : cosetNormTransform hP c 0 < 0) {x : ℝ} (hx : x ≠ 0) :
    cosetNormTransform hP (cosetMul hP c genU) x =
      x ^ (2 * r) * cosetNormTransform hP c (1 / x) := by
  obtain ⟨γ, rfl⟩ := toCoset_surjective hP c
  rw [cosetMul_toCoset, cosetNormTransform_toCoset, cosetNormTransform_toCoset]
  exact normTransform_mul_genU_of_neg hP hneg hx

/-! ### Compatibility Conditions and Properties (1)–(3) / (1')–(3') -/

/-- Compatibility condition `λ(γ σ⁻¹, σ x) = λ(γ, x)` for `σ ∈ {T, V, U}`
(`\eqref{eq:eq_lambda_condition}`). -/
def IsCompatibleWeight (lam : PGL2Z → ℝ → ℝ) : Prop :=
  (∀ γ : PGL2Z, ∀ x : ℝ, lam (γ * genT⁻¹) (x + 1) = lam γ x) ∧
  (∀ γ : PGL2Z, ∀ x : ℝ, lam (γ * genV⁻¹) (-x) = lam γ x) ∧
  (∀ γ : PGL2Z, ∀ x : ℝ, x ≠ 0 → lam (γ * genU⁻¹) (1 / x) = lam γ x)

theorem isCompatibleWeight_def (lam : PGL2Z → ℝ → ℝ) :
    IsCompatibleWeight lam ↔
      (∀ γ : PGL2Z, ∀ x : ℝ, lam (γ * genT⁻¹) (x + 1) = lam γ x) ∧
      (∀ γ : PGL2Z, ∀ x : ℝ, lam (γ * genV⁻¹) (-x) = lam γ x) ∧
      (∀ γ : PGL2Z, ∀ x : ℝ, x ≠ 0 → lam (γ * genU⁻¹) (1 / x) = lam γ x) := by rfl

theorem IsCompatibleWeight.mul_genT {lam : PGL2Z → ℝ → ℝ} (h : IsCompatibleWeight lam)
    (γ : PGL2Z) (x : ℝ) : lam (γ * genT) x = lam γ (x + 1) := by
  have h1 := h.1 (γ * genT) x
  rw [mul_assoc, mul_inv_cancel, mul_one] at h1
  exact h1.symm

theorem IsCompatibleWeight.mul_genT_inv {lam : PGL2Z → ℝ → ℝ} (h : IsCompatibleWeight lam)
    (γ : PGL2Z) (x : ℝ) : lam (γ * genT⁻¹) x = lam γ (x - 1) := by
  simpa [sub_add_cancel] using h.1 γ (x - 1)

theorem IsCompatibleWeight.mul_genV {lam : PGL2Z → ℝ → ℝ} (h : IsCompatibleWeight lam)
    (γ : PGL2Z) (x : ℝ) : lam (γ * genV) x = lam γ (-x) := by
  have h1 := h.2.1 (γ * genV) x
  rw [genV_inv, mul_assoc, genV_mul_self, mul_one] at h1
  exact h1.symm

theorem IsCompatibleWeight.mul_genU {lam : PGL2Z → ℝ → ℝ} (h : IsCompatibleWeight lam)
    (γ : PGL2Z) {x : ℝ} (hx : x ≠ 0) : lam (γ * genU) x = lam γ (1 / x) := by
  have h1 := h.2.2 (γ * genU) x hx
  rw [genU_inv, mul_assoc, genU_mul_self, mul_one] at h1
  exact h1.symm

/-- Property (1): for every `γ ∈ Γ`, `x ↦ λ(γ, x) ε_γ P^γ(x)` is continuous. -/
def HasProp1 {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (lam : PGL2Z → ℝ → ℝ) : Prop :=
  ∀ γ : PGL2Z, Continuous (fun x ↦ lam γ x * normTransform r P hP.asympLimit γ x)

theorem hasProp1_def {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (lam : PGL2Z → ℝ → ℝ) :
    HasProp1 hP lam ↔
      ∀ γ : PGL2Z, Continuous (fun x ↦ lam γ x * normTransform r P hP.asympLimit γ x) := by rfl

/-- Property (2): for every `γ ∈ Γ`, the sum `∑_{δ ∈ Γ_P} λ(δ γ, x) |P^γ(x)|` converges
locally uniformly in `x`. -/
def HasProp2 {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (lam : PGL2Z → ℝ → ℝ) : Prop :=
  ∀ γ : PGL2Z, ∃ s : ℝ → ℝ,
    TendstoLocallyUniformly
      (fun (F : Finset (stabSubgroup hP)) x ↦
        ∑ δ ∈ F, lam ((δ : PGL2Z) * γ) x * |pglAction r P hP.asympLimit γ x|)
      s atTop

theorem hasProp2_def {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (lam : PGL2Z → ℝ → ℝ) :
    HasProp2 hP lam ↔
      ∀ γ : PGL2Z, ∃ s : ℝ → ℝ,
        TendstoLocallyUniformly
          (fun (F : Finset (stabSubgroup hP)) x ↦
            ∑ δ ∈ F, lam ((δ : PGL2Z) * γ) x * |pglAction r P hP.asympLimit γ x|)
          s atTop := by rfl

/-- Property (3): there are finitely many cosets `Γ_P γ` such that `ε_γ P^γ(0) > 0`. -/
def HasProp3 {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P) : Prop :=
  {c : RightCoset hP | 0 < cosetNormTransform hP c 0}.Finite

theorem hasProp3_def {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P) :
    HasProp3 hP ↔ {c : RightCoset hP | 0 < cosetNormTransform hP c 0}.Finite := by rfl

/-- Compatibility condition in the aggregated setting (`\eqref{eq:eq_coset_lambda_condition}`). -/
def IsCompatibleCosetWeight {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (lam : RightCoset hP → ℝ → ℝ) : Prop :=
  (∀ c : RightCoset hP, ∀ x : ℝ, lam (cosetMul hP c genT⁻¹) (x + 1) = lam c x) ∧
  (∀ c : RightCoset hP, ∀ x : ℝ, lam (cosetMul hP c genV⁻¹) (-x) = lam c x) ∧
  (∀ c : RightCoset hP, ∀ x : ℝ, x ≠ 0 → lam (cosetMul hP c genU⁻¹) (1 / x) = lam c x)

theorem isCompatibleCosetWeight_def {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (lam : RightCoset hP → ℝ → ℝ) :
    IsCompatibleCosetWeight hP lam ↔
      (∀ c : RightCoset hP, ∀ x : ℝ, lam (cosetMul hP c genT⁻¹) (x + 1) = lam c x) ∧
      (∀ c : RightCoset hP, ∀ x : ℝ, lam (cosetMul hP c genV⁻¹) (-x) = lam c x) ∧
      (∀ c : RightCoset hP, ∀ x : ℝ, x ≠ 0 → lam (cosetMul hP c genU⁻¹) (1 / x) = lam c x) := by
  rfl

theorem IsCompatibleCosetWeight.mul_genT {r : ℕ} {P : ℝ → ℝ} {hP : IsTwoRootPiecewisePoly r P}
    {lam : RightCoset hP → ℝ → ℝ} (h : IsCompatibleCosetWeight hP lam)
    (c : RightCoset hP) (x : ℝ) : lam (cosetMul hP c genT) x = lam c (x + 1) := by
  have h1 := h.1 (cosetMul hP c genT) x
  rw [cosetMul_mul, mul_inv_cancel, cosetMul_one] at h1
  exact h1.symm

theorem IsCompatibleCosetWeight.mul_genT_inv {r : ℕ} {P : ℝ → ℝ}
    {hP : IsTwoRootPiecewisePoly r P} {lam : RightCoset hP → ℝ → ℝ}
    (h : IsCompatibleCosetWeight hP lam) (c : RightCoset hP) (x : ℝ) :
    lam (cosetMul hP c genT⁻¹) x = lam c (x - 1) := by
  simpa [sub_add_cancel] using h.1 c (x - 1)

theorem IsCompatibleCosetWeight.mul_genV {r : ℕ} {P : ℝ → ℝ} {hP : IsTwoRootPiecewisePoly r P}
    {lam : RightCoset hP → ℝ → ℝ} (h : IsCompatibleCosetWeight hP lam)
    (c : RightCoset hP) (x : ℝ) : lam (cosetMul hP c genV) x = lam c (-x) := by
  have h1 := h.2.1 (cosetMul hP c genV) x
  rw [genV_inv, cosetMul_mul, genV_mul_self, cosetMul_one] at h1
  exact h1.symm

theorem IsCompatibleCosetWeight.mul_genU {r : ℕ} {P : ℝ → ℝ} {hP : IsTwoRootPiecewisePoly r P}
    {lam : RightCoset hP → ℝ → ℝ} (h : IsCompatibleCosetWeight hP lam)
    (c : RightCoset hP) {x : ℝ} (hx : x ≠ 0) : lam (cosetMul hP c genU) x = lam c (1 / x) := by
  have h1 := h.2.2 (cosetMul hP c genU) x hx
  rw [genU_inv, cosetMul_mul, genU_mul_self, cosetMul_one] at h1
  exact h1.symm

/-- Property (1'): for every coset `c ∈ Γ_P \ Γ`, `x ↦ λ(c, x) P_c(x)` is continuous. -/
def HasCosetProp1 {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (lam : RightCoset hP → ℝ → ℝ) : Prop :=
  ∀ c : RightCoset hP, Continuous (fun x ↦ lam c x * cosetNormTransform hP c x)

theorem hasCosetProp1_def {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (lam : RightCoset hP → ℝ → ℝ) :
    HasCosetProp1 hP lam ↔
      ∀ c : RightCoset hP, Continuous (fun x ↦ lam c x * cosetNormTransform hP c x) := by rfl

/-- Property (3'): there are finitely many cosets `c ∈ Γ_P \ Γ` such that `P_c(0) > 0`. -/
abbrev HasCosetProp3 {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P) : Prop :=
  HasProp3 hP

end Papers.arxiv_2609_24469
