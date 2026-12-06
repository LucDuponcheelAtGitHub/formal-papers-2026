module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Krstic, "Approximate Feedback
   Linearization for a Nonlinear Hyperbolic PDE Class -- Part I: Volterra Truncation",
   arXiv:2607.04361 (v1), https://arxiv.org/abs/2607.04361. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_04361.VolterraOperators
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Constant Quadratic Plant and Shuffle Counterexample for Third-Order Kernels

This module defines the constant quadratic Volterra plant `constQuadPlant` ($f_2 \equiv 1$,
$f_n \equiv 0$ for $n \ne 2$), verifies that it satisfies `PlantAssump constQuadPlant 1 1`, and
evaluates both the shuffled third-order backstepping kernel `controllerKernel constQuadPlant 3` and
the literal unshuffled formula `paperUnshuffledK3 constQuadPlant` in closed polynomial form and by
exact integration over $T_3(1)$.

## Main declarations

* `Papers.arxiv_2607_04361.constQuadPlant`, `Papers.arxiv_2607_04361.constQuadPlant_assump`:
  constant quadratic Volterra plant and verification of the standing analyticity bound with
  $D_f = 1$ and $\rho_f = 1$.
* `Papers.arxiv_2607_04361.paperUnshuffledB32`, `Papers.arxiv_2607_04361.paperUnshuffledK3`:
  literal unshuffled coupling operator at $(n, m) = (3, 2)$ and resulting third-order kernel.
* `Papers.arxiv_2607_04361.couplingOp_three_two_constQuadPlant`,
  `Papers.arxiv_2607_04361.paperUnshuffledB32_constQuadPlant`,
  `Papers.arxiv_2607_04361.controllerKernel_three_sub_paperUnshuffledK3`,
  `Papers.arxiv_2607_04361.paperUnshuffledK3_ne_controllerKernel_three`:
  exact pointwise formulas, difference $-(x - \xi_0)\,\xi_1\,\xi_2$, and interior-simplex
  inequality at $(x, \xi) = (1, (3/4, 1/2, 1/4))$.
* `Papers.arxiv_2607_04361.integral_controllerKernel_three_constQuadPlant`,
  `Papers.arxiv_2607_04361.integral_paperUnshuffledK3_constQuadPlant`,
  `Papers.arxiv_2607_04361.order3TransportResidual`,
  `Papers.arxiv_2607_04361.paperUnshuffledK3_fails_order3_cancellation`:
  exact unit-simplex integrals ($-1/80$ versus $-1/120$) and third-order backstepping transport
  cancellation on a nonzero constant profile ($0$ versus $-c^3/40 \ne 0$).

## Source correspondence

Formalizes the counterexample on `constQuadPlant` for Appendix A (`app:kndef`, `eq:Ddef`–`eq:kndef`)
of `arXiv:2607.04361v1`, together with the canonical non-degenerate plant witness `constQuadPlant`
used across the main stability theorems.
-/

public section

open MeasureTheory Set Finset Filter

namespace Papers.arxiv_2607_04361

/-! ## Section 1: Constant Quadratic Plant -/

/-- Constant quadratic Volterra plant with $f_2(x, \xi) = 1$ and $f_n(x, \xi) = 0$ for $n \ne 2$. -/
def constQuadPlant : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ
  | 2, _, _ => 1
  | _, _, _ => 0

/-- Evaluation of `constQuadPlant` at order $2$. -/
@[simp]
theorem constQuadPlant_two (x : ℝ) (ξ : Fin 2 → ℝ) : constQuadPlant 2 x ξ = 1 := by rfl

/-- Vanishing of `constQuadPlant` at every order $n \ne 2$. -/
theorem constQuadPlant_ne_two {n : ℕ} (hn : n ≠ 2) (x : ℝ) (ξ : Fin n → ℝ) :
    constQuadPlant n x ξ = 0 := by
  rcases n with _ | _ | _ | k
  · rfl
  · rfl
  · exact absurd rfl hn
  · rfl

/-- The constant quadratic plant satisfies `PlantAssump` with $D_f = 1$ and $\rho_f = 1$. -/
theorem constQuadPlant_assump : PlantAssump constQuadPlant 1 1 := by
  rw [plantAssump_iff]
  refine ⟨zero_lt_one, zero_lt_one, fun n ↦ ?_, fun n hn x _ ξ _ ↦ ?_⟩
  · by_cases hn2 : n = 2
    · subst hn2
      have hEq : Function.uncurry (constQuadPlant 2) = fun _ ↦ (1 : ℝ) := by
        ext ⟨y, η⟩; simp
      rw [hEq]
      exact measurable_const
    · have hEq : Function.uncurry (constQuadPlant n) = fun _ ↦ (0 : ℝ) := by
        ext ⟨y, η⟩; exact constQuadPlant_ne_two hn2 y η
      rw [hEq]
      exact measurable_const
  · by_cases hn2 : n = 2
    · subst hn2
      norm_num [Nat.factorial]
    · rw [constQuadPlant_ne_two hn2, abs_zero]
      positivity

/-! ## Section 2: Elementary Interval and Simplex Integration Helpers -/

private lemma setIntegral_const_Icc {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    (∫ _ in Set.Icc a b, c) = (b - a) * c := by
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma setIntegral_pow_Icc {a b : ℝ} (hab : a ≤ b) (k : ℕ) :
    (∫ s in Set.Icc a b, s ^ k) = (b ^ (k + 1) - a ^ (k + 1)) / (k + 1 : ℝ) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab, integral_pow]

private lemma setIntegral_id_Icc {a b : ℝ} (hab : a ≤ b) :
    (∫ s in Set.Icc a b, s) = (b ^ 2 - a ^ 2) / 2 := by
  have h := setIntegral_pow_Icc hab 1
  norm_num at h
  exact h

private lemma setIntegral_affine_Icc {a b c d : ℝ} (hab : a ≤ b) :
    (∫ s in Set.Icc a b, (c + d * s)) =
      (b - a) * c + d * ((b ^ 2 - a ^ 2) / 2) := by
  have hc : IntegrableOn (fun _ : ℝ ↦ c) (Set.Icc a b) volume :=
    integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
  have hd : IntegrableOn (fun s : ℝ ↦ d * s) (Set.Icc a b) volume :=
    (continuous_const.mul continuous_id).integrableOn_Icc
  rw [show (∫ s in Set.Icc a b, (c + d * s)) =
      (∫ _ in Set.Icc a b, c) + ∫ s in Set.Icc a b, d * s from integral_add hc hd,
    setIntegral_const_Icc hab c, integral_const_mul, setIntegral_id_Icc hab]

private def consEquiv (n : ℕ) : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm

private lemma consEquiv_apply (n : ℕ) (p : ℝ × (Fin n → ℝ)) :
    consEquiv n p = Fin.cons p.1 p.2 := by
  ext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> simp [consEquiv]

private lemma continuous_consEquiv (n : ℕ) : Continuous (consEquiv n) := by
  have hEq : (consEquiv n : ℝ × (Fin n → ℝ) → Fin (n + 1) → ℝ) =
      fun p ↦ Fin.cons p.1 p.2 := funext (consEquiv_apply n)
  rw [hEq]
  exact continuous_pi fun i ↦
    Fin.cases continuous_fst (fun j ↦ (continuous_apply j).comp continuous_snd) i

private lemma continuous_consEquiv_symm (n : ℕ) : Continuous (consEquiv n).symm := by
  have hEq : ((consEquiv n).symm : (Fin (n + 1) → ℝ) → ℝ × (Fin n → ℝ)) =
      fun ξ ↦ (ξ 0, fun j : Fin n ↦ ξ j.succ) := by
    ext ξ : 1
    apply (consEquiv n).injective
    rw [(consEquiv n).apply_symm_apply, consEquiv_apply]
    ext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> rfl
  rw [hEq]
  exact (continuous_apply 0).prodMk (continuous_pi fun j ↦ continuous_apply j.succ)

private lemma measurePreserving_consEquiv (n : ℕ) :
    MeasurePreserving (consEquiv n) volume volume :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm

private lemma preimage_consEquiv_simplex (n : ℕ) (x : ℝ) :
    consEquiv n ⁻¹' simplex (n + 1) x =
      {p : ℝ × (Fin n → ℝ) | p.1 ∈ Set.Icc 0 x ∧ p.2 ∈ simplex n p.1} := by
  ext ⟨s, η⟩
  simp only [Set.mem_preimage, consEquiv_apply, mem_simplex_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hIcc, hanti⟩
    refine ⟨by simpa using hIcc 0, fun i ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_⟩
    · simpa using (hIcc i.succ).1
    · simpa using hanti (Fin.zero_le i.succ)
    · simpa using hanti (Fin.succ_le_succ_iff.mpr hij)
  · rintro ⟨hs, hηIcc, hηanti⟩
    refine ⟨fun k ↦ ?_, fun a b hab ↦ ?_⟩
    · rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
      · exact hs
      · simp only [Fin.cons_succ]
        exact ⟨(hηIcc i).1, (hηIcc i).2.trans hs.2⟩
    · rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩
      · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
        · exact le_rfl
        · simpa using (hηIcc j).2
      · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
        · exact absurd hab (by simp)
        · simpa using hηanti (Fin.succ_le_succ_iff.mp hab)

private lemma integral_simplex_succ_continuous {n : ℕ} (x : ℝ)
    {G : (Fin (n + 1) → ℝ) → ℝ} (hG : Continuous G) :
    (∫ ξ in simplex (n + 1) x, G ξ) =
      ∫ s in Set.Icc 0 x, ∫ η in simplex n s, G (Fin.cons s η) := by
  set S : Set (ℝ × (Fin n → ℝ)) := consEquiv n ⁻¹' simplex (n + 1) x
  have hS_meas : MeasurableSet S :=
    (measurableSet_simplex (n + 1) x).preimage (consEquiv n).measurable
  have hS_compact : IsCompact S := by
    have hEq : S = (consEquiv n).symm '' simplex (n + 1) x := by
      ext p
      simp only [S, Set.mem_preimage, Set.mem_image]
      exact ⟨fun hp ↦ ⟨consEquiv n p, hp, (consEquiv n).symm_apply_apply p⟩,
        fun ⟨ξ, hξ, hp⟩ ↦ hp ▸ (by simpa using hξ)⟩
    rw [hEq]
    exact (isCompact_simplex (n + 1) x).image (continuous_consEquiv_symm n)
  have hpre := (measurePreserving_consEquiv n).setIntegral_preimage_emb
    (consEquiv n).measurableEmbedding G (simplex (n + 1) x)
  rw [← hpre, ← integral_indicator hS_meas]
  have hint : Integrable (S.indicator fun p ↦ G (consEquiv n p)) (volume.prod volume) := by
    change Integrable (S.indicator fun p ↦ G (consEquiv n p)) volume
    rw [integrable_indicator_iff hS_meas]
    exact (hG.comp (continuous_consEquiv n)).continuousOn.integrableOn_compact hS_compact
  change (∫ p, S.indicator (fun p ↦ G (consEquiv n p)) p ∂volume.prod volume) = _
  rw [integral_prod _ hint, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  have hslice : ∀ η : Fin n → ℝ,
      S.indicator (fun p ↦ G (consEquiv n p)) (s, η) =
        if s ∈ Set.Icc 0 x then (simplex n s).indicator (fun η ↦ G (Fin.cons s η)) η else 0 := by
    intro η
    have hmem : (s, η) ∈ S ↔ s ∈ Set.Icc 0 x ∧ η ∈ simplex n s := by
      rw [show S = _ from preimage_consEquiv_simplex n x]; rfl
    by_cases hs : s ∈ Set.Icc 0 x
    · by_cases hη : η ∈ simplex n s
      · have hp : (s, η) ∈ S := hmem.mpr ⟨hs, hη⟩
        simp [hs, hη, hp, consEquiv_apply]
      · have hp : (s, η) ∉ S := fun h ↦ hη (hmem.mp h).2
        simp [hs, hη, hp]
    · have hp : (s, η) ∉ S := fun h ↦ hs (hmem.mp h).1
      simp [hs, hp]
  simp_rw [hslice]
  by_cases hs : s ∈ Set.Icc 0 x
  · simp only [hs, ↓reduceIte, Set.indicator_of_mem,
      integral_indicator (measurableSet_simplex n s)]
  · simp [hs]

private lemma integral_simplex_zero_const {x : ℝ} (hx : 0 ≤ x) (c : ℝ) :
    (∫ _ in simplex 0 x, c) = c := by
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_simplex hx]
  norm_num [Nat.factorial]

private lemma integral_simplex_one_continuous (x : ℝ) {G : (Fin 1 → ℝ) → ℝ} (hG : Continuous G) :
    (∫ ξ in simplex 1 x, G ξ) = ∫ s in Set.Icc 0 x, G ![s] := by
  rw [integral_simplex_succ_continuous x hG]
  refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
  have hcongr : (∫ η in simplex 0 s, G (Fin.cons s η)) = ∫ _ in simplex 0 s, G ![s] := by
    refine setIntegral_congr_fun (measurableSet_simplex 0 s) fun η _ ↦ ?_
    congr 1; ext i; fin_cases i; rfl
  rw [hcongr, integral_simplex_zero_const hs.1]

private lemma integral_simplex_two_continuous (x : ℝ) {G : (Fin 2 → ℝ) → ℝ} (hG : Continuous G) :
    (∫ ξ in simplex 2 x, G ξ) = ∫ s in Set.Icc 0 x, ∫ t in Set.Icc 0 s, G ![s, t] := by
  rw [integral_simplex_succ_continuous x hG]
  refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
  have hGs : Continuous (fun η : Fin 1 → ℝ ↦ G (Fin.cons s η)) :=
    hG.comp (continuous_pi fun i ↦ Fin.cases continuous_const (fun j ↦ continuous_apply j) i)
  rw [integral_simplex_one_continuous s hGs]
  exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ rfl

private lemma integral_simplex_three_continuous (x : ℝ) {G : (Fin 3 → ℝ) → ℝ}
    (hG : Continuous G) :
    (∫ ξ in simplex 3 x, G ξ) =
      ∫ s in Set.Icc 0 x, ∫ t in Set.Icc 0 s, ∫ u in Set.Icc 0 t, G ![s, t, u] := by
  rw [integral_simplex_succ_continuous x hG]
  refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
  have hGs : Continuous (fun η : Fin 2 → ℝ ↦ G (Fin.cons s η)) :=
    hG.comp (continuous_pi fun i ↦ Fin.cases continuous_const (fun j ↦ continuous_apply j) i)
  rw [integral_simplex_two_continuous s hGs]
  exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦
    setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ rfl

private lemma integral_monomial_simplex_three {x : ℝ} (hx : 0 ≤ x) (a b c : ℕ) :
    (∫ ξ in simplex 3 x, ξ 0 ^ a * ξ 1 ^ b * ξ 2 ^ c) =
      x ^ (a + b + c + 3) / ((c + 1 : ℝ) * (b + c + 2 : ℝ) * (a + b + c + 3 : ℝ)) := by
  have hcont : Continuous (fun ξ : Fin 3 → ℝ ↦ ξ 0 ^ a * ξ 1 ^ b * ξ 2 ^ c) :=
    (((continuous_apply 0).pow a).mul ((continuous_apply 1).pow b)).mul
      ((continuous_apply 2).pow c)
  have hc1 : (c + 1 : ℝ) ≠ 0 := by positivity
  have hbc2 : (b + c + 2 : ℝ) ≠ 0 := by positivity
  have habc3 : (a + b + c + 3 : ℝ) ≠ 0 := by positivity
  rw [integral_simplex_three_continuous x hcont]
  have hstep1 : ∀ s ∈ Set.Icc (0 : ℝ) x,
      (∫ t in Set.Icc 0 s, ∫ u in Set.Icc 0 t, (![s, t, u] : Fin 3 → ℝ) 0 ^ a *
        (![s, t, u] : Fin 3 → ℝ) 1 ^ b * (![s, t, u] : Fin 3 → ℝ) 2 ^ c) =
      (s ^ a / ((c + 1 : ℝ) * (b + c + 2 : ℝ))) * s ^ (b + c + 2) := by
    intro s hs
    have hstep2 : ∀ t ∈ Set.Icc (0 : ℝ) s,
        (∫ u in Set.Icc 0 t, (![s, t, u] : Fin 3 → ℝ) 0 ^ a *
          (![s, t, u] : Fin 3 → ℝ) 1 ^ b * (![s, t, u] : Fin 3 → ℝ) 2 ^ c) =
        (s ^ a / (c + 1 : ℝ)) * t ^ (b + c + 1) := by
      intro t ht
      have heval : ∀ u : ℝ, (![s, t, u] : Fin 3 → ℝ) 0 ^ a *
          (![s, t, u] : Fin 3 → ℝ) 1 ^ b * (![s, t, u] : Fin 3 → ℝ) 2 ^ c =
          (s ^ a * t ^ b) * u ^ c := fun _ ↦ rfl
      simp_rw [heval]
      rw [integral_const_mul, setIntegral_pow_Icc ht.1 c, zero_pow (Nat.succ_ne_zero c), sub_zero]
      have hpow : t ^ b * t ^ (c + 1) = t ^ (b + c + 1) := by
        rw [← pow_add, show b + (c + 1) = b + c + 1 by omega]
      field_simp [hc1]
      rw [mul_assoc, hpow]
    rw [setIntegral_congr_fun measurableSet_Icc hstep2, integral_const_mul,
      setIntegral_pow_Icc hs.1 (b + c + 1), zero_pow (Nat.succ_ne_zero _), sub_zero]
    have hcast : ((b + c + 1 : ℕ) : ℝ) + 1 = (b + c + 2 : ℝ) := by push_cast; ring
    rw [hcast]
    field_simp [hc1, hbc2]
  rw [setIntegral_congr_fun measurableSet_Icc hstep1]
  have hstep3 : ∀ s ∈ Set.Icc (0 : ℝ) x,
      (s ^ a / ((c + 1 : ℝ) * (b + c + 2 : ℝ))) * s ^ (b + c + 2) =
        (1 / ((c + 1 : ℝ) * (b + c + 2 : ℝ))) * s ^ (a + b + c + 2) := by
    intro s _
    have hp : s ^ a * s ^ (b + c + 2) = s ^ (a + b + c + 2) := by
      rw [← pow_add, show a + (b + c + 2) = a + b + c + 2 by omega]
    calc
      (s ^ a / ((c + 1 : ℝ) * (b + c + 2 : ℝ))) * s ^ (b + c + 2)
          = (1 / ((c + 1 : ℝ) * (b + c + 2 : ℝ))) * (s ^ a * s ^ (b + c + 2)) := by ring
      _ = (1 / ((c + 1 : ℝ) * (b + c + 2 : ℝ))) * s ^ (a + b + c + 2) := by rw [hp]
  rw [setIntegral_congr_fun measurableSet_Icc hstep3, integral_const_mul,
    setIntegral_pow_Icc hx (a + b + c + 2), zero_pow (Nat.succ_ne_zero _), sub_zero]
  have hcast : ((a + b + c + 2 : ℕ) : ℝ) + 1 = (a + b + c + 3 : ℝ) := by push_cast; ring
  rw [hcast]
  field_simp [hc1, hbc2, habc3]

/-! ## Section 3: Closed-Form Second-Order Kernel and Unshuffled Operators -/

private lemma controllerKernel_two_constQuadPlant_of_nonneg (x : ℝ) {ξ : Fin 2 → ℝ}
    (hξ1 : 0 ≤ ξ 1) :
    controllerKernel constQuadPlant 2 x ξ = -ξ 1 := by
  rw [controllerKernel_two_eq]
  simp only [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, constQuadPlant_two]
  rw [setIntegral_const_Icc hξ1 1]
  ring

/-- Closed-form second-order controller kernel $k_2(x, \xi) = -\xi_1$ for `constQuadPlant` on the
ordered $2$-simplex $T_2(x)$. -/
theorem controllerKernel_two_constQuadPlant {x : ℝ} {ξ : Fin 2 → ℝ}
    (hξ : ξ ∈ simplex 2 x) :
    controllerKernel constQuadPlant 2 x ξ = -ξ 1 :=
  controllerKernel_two_constQuadPlant_of_nonneg x ((mem_simplex_iff.mp hξ).1 1).1

/-- Literal unshuffled coupling formula at $(n, m) = (3, 2)$, keeping $f_2(s, \xi_1, \xi_2)$
outside the shuffle sum across both $j = 0$ and $j = 1$. -/
noncomputable def paperUnshuffledB32 (k2 : ℝ → (Fin 2 → ℝ) → ℝ)
    (f2 : ℝ → (Fin 2 → ℝ) → ℝ) (y : ℝ) (ξ : Fin 3 → ℝ) : ℝ :=
  (∫ s in Set.Icc (ξ 0) y, k2 y ![s, ξ 0] * f2 s ![ξ 1, ξ 2]) +
    (∫ s in Set.Icc (ξ 1) (ξ 0), k2 y ![ξ 0, s] * f2 s ![ξ 1, ξ 2])

/-- Unapplied unfolding equation for `paperUnshuffledB32`. -/
theorem paperUnshuffledB32_def (k2 : ℝ → (Fin 2 → ℝ) → ℝ) (f2 : ℝ → (Fin 2 → ℝ) → ℝ) :
    paperUnshuffledB32 k2 f2 = fun y ξ ↦
      (∫ s in Set.Icc (ξ 0) y, k2 y ![s, ξ 0] * f2 s ![ξ 1, ξ 2]) +
        (∫ s in Set.Icc (ξ 1) (ξ 0), k2 y ![ξ 0, s] * f2 s ![ξ 1, ξ 2]) := by rfl

/-- Pointwise evaluation of `paperUnshuffledB32`. -/
@[simp]
theorem paperUnshuffledB32_apply (k2 : ℝ → (Fin 2 → ℝ) → ℝ) (f2 : ℝ → (Fin 2 → ℝ) → ℝ)
    (y : ℝ) (ξ : Fin 3 → ℝ) :
    paperUnshuffledB32 k2 f2 y ξ =
      (∫ s in Set.Icc (ξ 0) y, k2 y ![s, ξ 0] * f2 s ![ξ 1, ξ 2]) +
        (∫ s in Set.Icc (ξ 1) (ξ 0), k2 y ![ξ 0, s] * f2 s ![ξ 1, ξ 2]) := by rfl

/-- Third-order kernel obtained by integrating `f 3 - paperUnshuffledB32 (controllerKernel f 2)
(f 2)` along characteristics. -/
noncomputable def paperUnshuffledK3 (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ)
    (x : ℝ) (ξ : Fin 3 → ℝ) : ℝ :=
  -∫ s in Set.Icc (0 : ℝ) (ξ 2),
    (f 3 (x - ξ 2 + s) (fun i ↦ ξ i - ξ 2 + s) -
      paperUnshuffledB32 (controllerKernel f 2) (f 2)
        (x - ξ 2 + s) (fun i ↦ ξ i - ξ 2 + s))

/-- Unapplied unfolding equation for `paperUnshuffledK3`. -/
theorem paperUnshuffledK3_def (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) :
    paperUnshuffledK3 f = fun x ξ ↦
      -∫ s in Set.Icc (0 : ℝ) (ξ 2),
        (f 3 (x - ξ 2 + s) (fun i ↦ ξ i - ξ 2 + s) -
          paperUnshuffledB32 (controllerKernel f 2) (f 2)
            (x - ξ 2 + s) (fun i ↦ ξ i - ξ 2 + s)) := by rfl

/-- Pointwise evaluation of `paperUnshuffledK3`. -/
@[simp]
theorem paperUnshuffledK3_apply (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ)
    (x : ℝ) (ξ : Fin 3 → ℝ) :
    paperUnshuffledK3 f x ξ =
      -∫ s in Set.Icc (0 : ℝ) (ξ 2),
        (f 3 (x - ξ 2 + s) (fun i ↦ ξ i - ξ 2 + s) -
          paperUnshuffledB32 (controllerKernel f 2) (f 2)
            (x - ξ 2 + s) (fun i ↦ ξ i - ξ 2 + s)) := by rfl

/-! ## Section 4: Closed-Form Shuffled vs. Unshuffled Coupling and Third-Order Kernels -/

private lemma shuffles_three_two_zero :
    shuffles 3 2 0 = ({({0} : Finset (Fin 3)), {1}, {2}} : Finset (Finset (Fin 3))) := by
  ext S
  rw [mem_shuffles_iff]
  simp only [Nat.reduceSub, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hcard⟩
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
    fin_cases a <;> simp
  · rintro (rfl | rfl | rfl) <;>
      refine ⟨fun i _ ↦ mem_tailFin_iff.mpr (Nat.zero_le _), Finset.card_singleton _⟩

private lemma shuffles_three_two_one :
    shuffles 3 2 1 = ({∅} : Finset (Finset (Fin 3))) := by
  ext S
  rw [mem_shuffles_iff]
  simp only [Nat.reduceSub, Finset.card_eq_zero, Finset.mem_singleton]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm ▸ Finset.empty_subset _, h⟩⟩

/-- Exact evaluation of the shuffled coupling operator `couplingOp 3 2` on `constQuadPlant` over
$T_3(y)$. -/
theorem couplingOp_three_two_constQuadPlant {y : ℝ} {ξ : Fin 3 → ℝ}
    (hξ : ξ ∈ simplex 3 y) :
    couplingOp 3 2 (controllerKernel constQuadPlant 2) (constQuadPlant 2) y ξ =
      -(y - ξ 0) * (ξ 0 + ξ 1 + ξ 2) - ((ξ 0) ^ 2 - (ξ 1) ^ 2) / 2 := by
  have hξ_mem := mem_simplex_iff.mp hξ
  have h0y : ξ 0 ≤ y := (hξ_mem.1 0).2
  have h10 : ξ 1 ≤ ξ 0 := hξ_mem.2 (by decide : (0 : Fin 3) ≤ 1)
  rw [couplingOp_def]
  simp only [Nat.reduceSub, le_refl, and_self, ↓reduceDIte, Nat.reduceAdd, Fin.sum_univ_two,
    Fin.val_zero, Fin.val_one]
  set F0 : Finset (Fin 3) → ℝ := fun S ↦
    if hSm : S ∈ shuffles 3 2 0 then
      ∫ s in Set.Icc (ξ 0) (prevCoord y ξ 0),
        controllerKernel constQuadPlant 2 y
          (shuffleLeft (by omega) S ((mem_shuffles_iff.mp hSm).2) s ξ) *
        constQuadPlant 2 s
          (shuffleRight (tailFin 3 0 \ S)
            (card_tailFin_sdiff (by omega) (by omega) (by decide : 0 < 2) hSm) ξ)
    else 0
  set F1 : Finset (Fin 3) → ℝ := fun S ↦
    if hSm : S ∈ shuffles 3 2 1 then
      ∫ s in Set.Icc (ξ 1) (prevCoord y ξ 1),
        controllerKernel constQuadPlant 2 y
          (shuffleLeft (by omega) S ((mem_shuffles_iff.mp hSm).2) s ξ) *
        constQuadPlant 2 s
          (shuffleRight (tailFin 3 1 \ S)
            (card_tailFin_sdiff (by omega) (by omega) (by decide : 1 < 2) hSm) ξ)
    else 0
  have hF0_eval : ∀ a : Fin 3, F0 {a} = -(y - ξ 0) * ξ a := by
    intro a
    have hSm : ({a} : Finset (Fin 3)) ∈ shuffles 3 2 0 := by
      rw [shuffles_three_two_zero]; fin_cases a <;> simp
    dsimp only [F0]
    split_ifs
    rw [prevCoord_zero]
    have hint : ∀ s ∈ Set.Icc (ξ 0) y,
        controllerKernel constQuadPlant 2 y
          (shuffleLeft (by omega) {a} ((mem_shuffles_iff.mp hSm).2) s ξ) *
        constQuadPlant 2 s
          (shuffleRight (tailFin 3 0 \ {a})
            (card_tailFin_sdiff (by omega) (by omega) (by decide : 0 < 2) hSm) ξ) = -ξ a := by
      intro s _
      rw [constQuadPlant_two, mul_one]
      have hcoord : shuffleLeft (by omega) ({a} : Finset (Fin 3))
          ((mem_shuffles_iff.mp hSm).2) s ξ 1 = ξ a := by
        rw [shuffleLeft_of_gt (by omega) {a} ((mem_shuffles_iff.mp hSm).2) s ξ
          (i := (1 : Fin 2)) (by decide : 0 < (1 : Fin 2).1)]
        exact congrArg ξ (Finset.mem_singleton.mp
          (Finset.orderEmbOfFin_mem ({a} : Finset (Fin 3)) ((mem_shuffles_iff.mp hSm).2) _))
      rw [controllerKernel_two_constQuadPlant_of_nonneg y
        (hcoord.symm ▸ (hξ_mem.1 a).1), hcoord]
    rw [setIntegral_congr_fun measurableSet_Icc hint, setIntegral_const_Icc h0y (-ξ a)]
    ring
  have hF1_eval : F1 ∅ = -((ξ 0) ^ 2 - (ξ 1) ^ 2) / 2 := by
    have hSm : (∅ : Finset (Fin 3)) ∈ shuffles 3 2 1 := by simp [shuffles_three_two_one]
    dsimp only [F1]
    split_ifs
    have hprev1 : prevCoord y ξ 1 = ξ 0 := prevCoord_succ y ξ (by decide : 0 < 3)
    rw [hprev1]
    have hint : ∀ s ∈ Set.Icc (ξ 1) (ξ 0),
        controllerKernel constQuadPlant 2 y
          (shuffleLeft (by omega) ∅ ((mem_shuffles_iff.mp hSm).2) s ξ) *
        constQuadPlant 2 s
          (shuffleRight (tailFin 3 1 \ ∅)
            (card_tailFin_sdiff (by omega) (by omega) (by decide : 1 < 2) hSm) ξ) = -s := by
      intro s hs
      rw [constQuadPlant_two, mul_one]
      have hcoord : shuffleLeft (by omega) (∅ : Finset (Fin 3))
          ((mem_shuffles_iff.mp hSm).2) s ξ 1 = s :=
        shuffleLeft_of_eq (by omega) ∅ ((mem_shuffles_iff.mp hSm).2) s ξ
          (i := (1 : Fin 2)) rfl
      have hs0 : 0 ≤ s := le_trans (hξ_mem.1 1).1 hs.1
      rw [controllerKernel_two_constQuadPlant_of_nonneg y (hcoord.symm ▸ hs0), hcoord]
    rw [setIntegral_congr_fun measurableSet_Icc hint,
      show (∫ s in Set.Icc (ξ 1) (ξ 0), -s) = -(∫ s in Set.Icc (ξ 1) (ξ 0), s) from
        integral_neg _,
      setIntegral_id_Icc h10]
    ring
  change (∑ S ∈ shuffles 3 2 0, F0 S) + (∑ S ∈ shuffles 3 2 1, F1 S) = _
  have hne01 : ({0} : Finset (Fin 3)) ∉
      ({({1} : Finset (Fin 3)), {2}} : Finset (Finset (Fin 3))) := by
    simp [Finset.singleton_inj]
  have hne12 : ({1} : Finset (Fin 3)) ∉ ({({2} : Finset (Fin 3))} : Finset (Finset (Fin 3))) := by
    simp [Finset.singleton_inj]
  rw [shuffles_three_two_zero, Finset.sum_insert hne01, Finset.sum_insert hne12,
    Finset.sum_singleton, hF0_eval 0, hF0_eval 1, hF0_eval 2,
    shuffles_three_two_one, Finset.sum_singleton, hF1_eval]
  ring

/-- Exact evaluation of the literal unshuffled coupling operator `paperUnshuffledB32` on
`constQuadPlant` over $T_3(y)$. -/
theorem paperUnshuffledB32_constQuadPlant {y : ℝ} {ξ : Fin 3 → ℝ}
    (hξ : ξ ∈ simplex 3 y) :
    paperUnshuffledB32 (controllerKernel constQuadPlant 2) (constQuadPlant 2) y ξ =
      -(y - ξ 0) * ξ 0 - ((ξ 0) ^ 2 - (ξ 1) ^ 2) / 2 := by
  have hξ_mem := mem_simplex_iff.mp hξ
  have h0y : ξ 0 ≤ y := (hξ_mem.1 0).2
  have h10 : ξ 1 ≤ ξ 0 := hξ_mem.2 (by decide : (0 : Fin 3) ≤ 1)
  rw [paperUnshuffledB32_apply]
  have hint1 : ∀ s ∈ Set.Icc (ξ 0) y,
      controllerKernel constQuadPlant 2 y ![s, ξ 0] * constQuadPlant 2 s ![ξ 1, ξ 2] = -ξ 0 := by
    intro s _
    rw [constQuadPlant_two, mul_one,
      controllerKernel_two_constQuadPlant_of_nonneg y (by simpa using (hξ_mem.1 0).1)]
    simp
  have hint2 : ∀ s ∈ Set.Icc (ξ 1) (ξ 0),
      controllerKernel constQuadPlant 2 y ![ξ 0, s] * constQuadPlant 2 s ![ξ 1, ξ 2] = -s := by
    intro s hs
    have hs0 : 0 ≤ s := le_trans (hξ_mem.1 1).1 hs.1
    rw [constQuadPlant_two, mul_one,
      controllerKernel_two_constQuadPlant_of_nonneg y (by simpa using hs0)]
    simp
  rw [setIntegral_congr_fun measurableSet_Icc hint1, setIntegral_const_Icc h0y (-ξ 0),
    setIntegral_congr_fun measurableSet_Icc hint2,
    show (∫ s in Set.Icc (ξ 1) (ξ 0), -s) = -(∫ s in Set.Icc (ξ 1) (ξ 0), s) from
      integral_neg _,
    setIntegral_id_Icc h10]
  ring

/-- Closed-form polynomial expression for `paperUnshuffledK3 constQuadPlant` on $T_3(x)$. -/
theorem paperUnshuffledK3_constQuadPlant {x : ℝ} {ξ : Fin 3 → ℝ}
    (hξ : ξ ∈ simplex 3 x) :
    paperUnshuffledK3 constQuadPlant x ξ =
      -x * ξ 0 * ξ 2 + x * (ξ 2) ^ 2 / 2 +
        ((ξ 0) ^ 2 * ξ 2 + (ξ 1) ^ 2 * ξ 2 - ξ 1 * (ξ 2) ^ 2) / 2 := by
  have hξ2 : 0 ≤ ξ 2 := ((mem_simplex_iff.mp hξ).1 2).1
  rw [paperUnshuffledK3_apply]
  have hint : ∀ s ∈ Set.Icc (0 : ℝ) (ξ 2),
      constQuadPlant 3 (x - ξ 2 + s) (fun i ↦ ξ i - ξ 2 + s) -
        paperUnshuffledB32 (controllerKernel constQuadPlant 2) (constQuadPlant 2)
          (x - ξ 2 + s) (fun i ↦ ξ i - ξ 2 + s) =
      ((x - ξ 0) * (ξ 0 - ξ 2) + (ξ 0 - ξ 1) * (ξ 0 + ξ 1 - 2 * ξ 2) / 2) +
        (x - ξ 1) * s := by
    intro s hs
    have hshift : (fun i : Fin 3 ↦ ξ i - ξ 2 + s) ∈ simplex 3 (x - ξ 2 + s) :=
      shifted_mem_simplex (by decide : 1 ≤ 3) hξ hs
    rw [constQuadPlant_ne_two (by decide : 3 ≠ 2),
      paperUnshuffledB32_constQuadPlant hshift]
    ring
  rw [setIntegral_congr_fun measurableSet_Icc hint, setIntegral_affine_Icc hξ2]
  ring

/-- Closed-form polynomial expression for `controllerKernel constQuadPlant 3` on $T_3(x)$. -/
theorem controllerKernel_three_constQuadPlant {x : ℝ} {ξ : Fin 3 → ℝ}
    (hξ : ξ ∈ simplex 3 x) :
    controllerKernel constQuadPlant 3 x ξ =
      -x * ξ 0 * ξ 2 - x * ξ 1 * ξ 2 + x * (ξ 2) ^ 2 / 2 +
        ((ξ 0) ^ 2 * ξ 2 + (ξ 1) ^ 2 * ξ 2 + 2 * ξ 0 * ξ 1 * ξ 2 - ξ 1 * (ξ 2) ^ 2) / 2 := by
  have hξ2 : 0 ≤ ξ 2 := ((mem_simplex_iff.mp hξ).1 2).1
  rw [controllerKernel_succ_eq constQuadPlant (by decide : 3 ≤ 3) x ξ]
  simp only [show (⟨3 - 1, by omega⟩ : Fin 3) = 2 from rfl,
    show Finset.Icc 2 (3 - 1) = ({2} : Finset ℕ) by decide, Finset.sum_singleton]
  have hint : ∀ s ∈ Set.Icc (0 : ℝ) (ξ 2),
      constQuadPlant 3 (x - ξ 2 + s) (fun i ↦ ξ i - ξ 2 + s) -
        couplingOp 3 2 (controllerKernel constQuadPlant 2) (constQuadPlant 2)
          (x - ξ 2 + s) (fun i ↦ ξ i - ξ 2 + s) =
      ((x - ξ 0) * (ξ 0 + ξ 1 - 2 * ξ 2) + (ξ 0 - ξ 1) * (ξ 0 + ξ 1 - 2 * ξ 2) / 2) +
        (3 * x - 2 * ξ 0 - ξ 1) * s := by
    intro s hs
    have hshift : (fun i : Fin 3 ↦ ξ i - ξ 2 + s) ∈ simplex 3 (x - ξ 2 + s) :=
      shifted_mem_simplex (by decide : 1 ≤ 3) hξ hs
    rw [constQuadPlant_ne_two (by decide : 3 ≠ 2),
      couplingOp_three_two_constQuadPlant hshift]
    ring
  rw [setIntegral_congr_fun measurableSet_Icc hint, setIntegral_affine_Icc hξ2]
  ring

/-- Pointwise discrepancy between the shuffled third-order controller kernel and the literal
unshuffled formula on $T_3(x)$. -/
theorem controllerKernel_three_sub_paperUnshuffledK3 {x : ℝ} {ξ : Fin 3 → ℝ}
    (hξ : ξ ∈ simplex 3 x) :
    controllerKernel constQuadPlant 3 x ξ - paperUnshuffledK3 constQuadPlant x ξ =
      -(x - ξ 0) * ξ 1 * ξ 2 := by
  rw [controllerKernel_three_constQuadPlant hξ, paperUnshuffledK3_constQuadPlant hξ]
  ring

/-- The interior point $(3/4, 1/2, 1/4)$ belongs to the unit $3$-simplex $T_3(1)$. -/
theorem samplePoint_mem_simplex_three :
    (![(3 : ℝ) / 4, 1 / 2, 1 / 4] : Fin 3 → ℝ) ∈ simplex 3 1 := by
  rw [mem_simplex_iff]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;> norm_num
  · fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num

/-- Pointwise inequality witnessing that `paperUnshuffledK3 constQuadPlant` differs from
`controllerKernel constQuadPlant 3` at the interior simplex point $(3/4, 1/2, 1/4) \in T_3(1)$. -/
theorem paperUnshuffledK3_ne_controllerKernel_three :
    paperUnshuffledK3 constQuadPlant 1 ![3 / 4, 1 / 2, 1 / 4] ≠
      controllerKernel constQuadPlant 3 1 ![3 / 4, 1 / 2, 1 / 4] := by
  intro hEq
  have hdiff := controllerKernel_three_sub_paperUnshuffledK3 samplePoint_mem_simplex_three
  rw [hEq, sub_self] at hdiff
  norm_num at hdiff

/-! ## Section 5: Exact Simplex Integrals and Third-Order Transport Residual -/

private lemma integral_paperUnshuffledK3_constQuadPlant_simplex {x : ℝ} (hx : 0 ≤ x) :
    (∫ ξ in simplex 3 x, paperUnshuffledK3 constQuadPlant x ξ) = -x ^ 6 / 120 := by
  let f1 : (Fin 3 → ℝ) → ℝ := fun ξ ↦ (-x) * (ξ 0 ^ 1 * ξ 1 ^ 0 * ξ 2 ^ 1)
  let f2 : (Fin 3 → ℝ) → ℝ := fun ξ ↦ (x / 2) * (ξ 0 ^ 0 * ξ 1 ^ 0 * ξ 2 ^ 2)
  let f3 : (Fin 3 → ℝ) → ℝ := fun ξ ↦ (1 / 2 : ℝ) * (ξ 0 ^ 2 * ξ 1 ^ 0 * ξ 2 ^ 1)
  let f4 : (Fin 3 → ℝ) → ℝ := fun ξ ↦ (1 / 2 : ℝ) * (ξ 0 ^ 0 * ξ 1 ^ 2 * ξ 2 ^ 1)
  let f5 : (Fin 3 → ℝ) → ℝ := fun ξ ↦ (-1 / 2 : ℝ) * (ξ 0 ^ 0 * ξ 1 ^ 1 * ξ 2 ^ 2)
  have hcongr : ∀ ξ ∈ simplex 3 x,
      paperUnshuffledK3 constQuadPlant x ξ =
        (((f1 + f2) + f3) + f4) ξ + f5 ξ := by
    intro ξ hξ
    rw [paperUnshuffledK3_constQuadPlant hξ]
    dsimp only [Pi.add_apply, f1, f2, f3, f4, f5]
    ring
  rw [setIntegral_congr_fun (measurableSet_simplex 3 x) hcongr]
  have hint_m : ∀ a b c : ℕ,
      IntegrableOn (fun ξ : Fin 3 → ℝ ↦ ξ 0 ^ a * ξ 1 ^ b * ξ 2 ^ c) (simplex 3 x) volume :=
    fun a b c ↦ ((((continuous_apply 0).pow a).mul ((continuous_apply 1).pow b)).mul
      ((continuous_apply 2).pow c)).continuousOn.integrableOn_compact (isCompact_simplex 3 x)
  have h1 : IntegrableOn f1 (simplex 3 x) volume := (hint_m 1 0 1).const_mul (-x)
  have h2 : IntegrableOn f2 (simplex 3 x) volume := (hint_m 0 0 2).const_mul (x / 2)
  have h3 : IntegrableOn f3 (simplex 3 x) volume := (hint_m 2 0 1).const_mul (1 / 2 : ℝ)
  have h4 : IntegrableOn f4 (simplex 3 x) volume := (hint_m 0 2 1).const_mul (1 / 2 : ℝ)
  have h5 : IntegrableOn f5 (simplex 3 x) volume := (hint_m 0 1 2).const_mul (-1 / 2 : ℝ)
  rw [integral_add (((h1.add h2).add h3).add h4) h5]
  change (∫ ξ in simplex 3 x, ((f1 + f2) + f3) ξ + f4 ξ) + (∫ ξ in simplex 3 x, f5 ξ) = _
  rw [integral_add ((h1.add h2).add h3) h4]
  change ((∫ ξ in simplex 3 x, (f1 + f2) ξ + f3 ξ) + (∫ ξ in simplex 3 x, f4 ξ)) +
      (∫ ξ in simplex 3 x, f5 ξ) = _
  rw [integral_add (h1.add h2) h3]
  change (((∫ ξ in simplex 3 x, f1 ξ + f2 ξ) + (∫ ξ in simplex 3 x, f3 ξ)) +
      (∫ ξ in simplex 3 x, f4 ξ)) + (∫ ξ in simplex 3 x, f5 ξ) = _
  rw [integral_add h1 h2]
  dsimp only [f1, f2, f3, f4, f5]
  simp only [integral_const_mul, integral_monomial_simplex_three hx]
  norm_num
  ring

private lemma integral_controllerKernel_three_constQuadPlant_simplex {x : ℝ} (hx : 0 ≤ x) :
    (∫ ξ in simplex 3 x, controllerKernel constQuadPlant 3 x ξ) = -x ^ 6 / 80 := by
  let d1 : (Fin 3 → ℝ) → ℝ := fun ξ ↦ (-x) * (ξ 0 ^ 0 * ξ 1 ^ 1 * ξ 2 ^ 1)
  let d2 : (Fin 3 → ℝ) → ℝ := fun ξ ↦ ξ 0 ^ 1 * ξ 1 ^ 1 * ξ 2 ^ 1
  have hcongr : ∀ ξ ∈ simplex 3 x,
      controllerKernel constQuadPlant 3 x ξ =
        paperUnshuffledK3 constQuadPlant x ξ + (d1 + d2) ξ := by
    intro ξ hξ
    have hsub := controllerKernel_three_sub_paperUnshuffledK3 hξ
    dsimp only [Pi.add_apply, d1, d2]
    linarith [show -(x - ξ 0) * ξ 1 * ξ 2 =
      (-x) * (ξ 0 ^ 0 * ξ 1 ^ 1 * ξ 2 ^ 1) + (ξ 0 ^ 1 * ξ 1 ^ 1 * ξ 2 ^ 1) by ring]
  rw [setIntegral_congr_fun (measurableSet_simplex 3 x) hcongr]
  have hint_m : ∀ a b c : ℕ,
      IntegrableOn (fun ξ : Fin 3 → ℝ ↦ ξ 0 ^ a * ξ 1 ^ b * ξ 2 ^ c) (simplex 3 x) volume :=
    fun a b c ↦ ((((continuous_apply 0).pow a).mul ((continuous_apply 1).pow b)).mul
      ((continuous_apply 2).pow c)).continuousOn.integrableOn_compact (isCompact_simplex 3 x)
  have hintP : IntegrableOn (paperUnshuffledK3 constQuadPlant x) (simplex 3 x) volume := by
    have hPcont : Continuous (fun ξ : Fin 3 → ℝ ↦
        -x * ξ 0 * ξ 2 + x * (ξ 2) ^ 2 / 2 +
          ((ξ 0) ^ 2 * ξ 2 + (ξ 1) ^ 2 * ξ 2 - ξ 1 * (ξ 2) ^ 2) / 2) := by fun_prop
    exact (hPcont.continuousOn.integrableOn_compact (isCompact_simplex 3 x)).congr_fun
      (fun ξ hξ ↦ (paperUnshuffledK3_constQuadPlant hξ).symm) (measurableSet_simplex 3 x)
  have hd1 : IntegrableOn d1 (simplex 3 x) volume := (hint_m 0 1 1).const_mul (-x)
  have hd2 : IntegrableOn d2 (simplex 3 x) volume := hint_m 1 1 1
  rw [integral_add hintP (hd1.add hd2), integral_paperUnshuffledK3_constQuadPlant_simplex hx]
  change -x ^ 6 / 120 + (∫ ξ in simplex 3 x, d1 ξ + d2 ξ) = _
  rw [integral_add hd1 hd2]
  dsimp only [d1, d2]
  rw [integral_const_mul, integral_monomial_simplex_three hx 0 1 1,
    integral_monomial_simplex_three hx 1 1 1]
  norm_num
  ring

/-- Exact integral of `controllerKernel constQuadPlant 3 1` over the unit $3$-simplex $T_3(1)$. -/
theorem integral_controllerKernel_three_constQuadPlant :
    (∫ ξ in simplex 3 1, controllerKernel constQuadPlant 3 1 ξ) = -1 / 80 := by
  rw [integral_controllerKernel_three_constQuadPlant_simplex zero_le_one]
  norm_num

/-- Exact integral of `paperUnshuffledK3 constQuadPlant 1` over the unit $3$-simplex $T_3(1)$. -/
theorem integral_paperUnshuffledK3_constQuadPlant :
    (∫ ξ in simplex 3 1, paperUnshuffledK3 constQuadPlant 1 ξ) = -1 / 120 := by
  rw [integral_paperUnshuffledK3_constQuadPlant_simplex zero_le_one]
  norm_num

/-- Evaluation of the plant Volterra operator `plantF constQuadPlant` on a constant profile
$u_0 \equiv c$ for $x \ge 0$. -/
theorem plantF_constQuadPlant_const (c : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    plantF constQuadPlant (fun _ ↦ c) x = c ^ 2 * x ^ 2 / 2 := by
  rw [plantF_def, tsum_eq_single 0]
  · rw [Nat.zero_add, volterraTerm_apply]
    have htp : ∀ η : Fin 2 → ℝ, tensorProd 2 (fun _ ↦ c) η = c ^ 2 := by
      intro η
      rw [tensorProd_apply, Fin.prod_univ_two]
      ring
    simp_rw [constQuadPlant_two, one_mul, htp]
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_simplex hx,
      ENNReal.toReal_ofReal (div_nonneg (pow_nonneg hx 2) (Nat.cast_nonneg _))]
    norm_num [Nat.factorial]
    ring
  · intro n hn
    have hne : n + 2 ≠ 2 := by omega
    simp [volterraTerm_apply, constQuadPlant_ne_two hne]

/-- Spatial derivative at $x = 1$ of the third-order Volterra term for
`controllerKernel constQuadPlant 3` on a constant profile $u_0 \equiv c$. -/
theorem deriv_volterraTerm_three_controllerKernel_const (c : ℝ) :
    deriv (volterraTerm 3 (controllerKernel constQuadPlant 3) (fun _ ↦ c)) 1 =
      6 * c ^ 3 * ∫ ξ in simplex 3 1, controllerKernel constQuadPlant 3 1 ξ := by
  have hev : volterraTerm 3 (controllerKernel constQuadPlant 3) (fun _ ↦ c) =ᶠ[nhds 1]
      fun x : ℝ ↦ (-c ^ 3 / 80) * x ^ 6 := by
    filter_upwards [Ici_mem_nhds zero_lt_one] with x (hx : 0 ≤ x)
    rw [volterraTerm_apply]
    have htp : ∀ ξ : Fin 3 → ℝ, tensorProd 3 (fun _ ↦ c) ξ = c ^ 3 := by
      intro ξ; rw [tensorProd_apply, Fin.prod_univ_three]; ring
    simp_rw [htp, integral_mul_const, integral_controllerKernel_three_constQuadPlant_simplex hx]
    ring
  have hd : HasDerivAt (fun x : ℝ ↦ (-c ^ 3 / 80) * x ^ 6)
      ((-c ^ 3 / 80) * (6 * (1 : ℝ) ^ 5)) 1 :=
    (hasDerivAt_pow 6 (1 : ℝ)).const_mul (-c ^ 3 / 80)
  rw [(hev.hasDerivAt_iff.mpr hd).deriv, integral_controllerKernel_three_constQuadPlant]
  ring

/-- Spatial derivative at $x = 1$ of the third-order Volterra term for
`paperUnshuffledK3 constQuadPlant` on a constant profile $u_0 \equiv c$. -/
theorem deriv_volterraTerm_three_paperUnshuffledK3_const (c : ℝ) :
    deriv (volterraTerm 3 (paperUnshuffledK3 constQuadPlant) (fun _ ↦ c)) 1 =
      6 * c ^ 3 * ∫ ξ in simplex 3 1, paperUnshuffledK3 constQuadPlant 1 ξ := by
  have hev : volterraTerm 3 (paperUnshuffledK3 constQuadPlant) (fun _ ↦ c) =ᶠ[nhds 1]
      fun x : ℝ ↦ (-c ^ 3 / 120) * x ^ 6 := by
    filter_upwards [Ici_mem_nhds zero_lt_one] with x (hx : 0 ≤ x)
    rw [volterraTerm_apply]
    have htp : ∀ ξ : Fin 3 → ℝ, tensorProd 3 (fun _ ↦ c) ξ = c ^ 3 := by
      intro ξ; rw [tensorProd_apply, Fin.prod_univ_three]; ring
    simp_rw [htp, integral_mul_const, integral_paperUnshuffledK3_constQuadPlant_simplex hx]
    ring
  have hd : HasDerivAt (fun x : ℝ ↦ (-c ^ 3 / 120) * x ^ 6)
      ((-c ^ 3 / 120) * (6 * (1 : ℝ) ^ 5)) 1 :=
    (hasDerivAt_pow 6 (1 : ℝ)).const_mul (-c ^ 3 / 120)
  rw [(hev.hasDerivAt_iff.mpr hd).deriv, integral_paperUnshuffledK3_constQuadPlant]
  ring

/-- Order-$c^3$ backstepping transport residual at $x = 1$ for `constQuadPlant` evaluated on a
constant spatial profile $u_0 \equiv c$ (with $u_x \equiv 0$ and $u_t = F[u_0]$) and a candidate
third-order kernel $K_3$. -/
noncomputable def order3TransportResidual (K3 : ℝ → (Fin 3 → ℝ) → ℝ) (c : ℝ) : ℝ :=
  (∫ η in simplex 2 1, controllerKernel constQuadPlant 2 1 η *
    (c * plantF constQuadPlant (fun _ ↦ c) (η 1) +
      plantF constQuadPlant (fun _ ↦ c) (η 0) * c)) -
    6 * c ^ 3 * ∫ ξ in simplex 3 1, K3 1 ξ

/-- Unapplied unfolding equation for `order3TransportResidual`. -/
theorem order3TransportResidual_def (K3 : ℝ → (Fin 3 → ℝ) → ℝ) :
    order3TransportResidual K3 = fun c ↦
      (∫ η in simplex 2 1, controllerKernel constQuadPlant 2 1 η *
        (c * plantF constQuadPlant (fun _ ↦ c) (η 1) +
          plantF constQuadPlant (fun _ ↦ c) (η 0) * c)) -
        6 * c ^ 3 * ∫ ξ in simplex 3 1, K3 1 ξ := by rfl

/-- Pointwise evaluation of `order3TransportResidual`. -/
@[simp]
theorem order3TransportResidual_apply (K3 : ℝ → (Fin 3 → ℝ) → ℝ) (c : ℝ) :
    order3TransportResidual K3 c =
      (∫ η in simplex 2 1, controllerKernel constQuadPlant 2 1 η *
        (c * plantF constQuadPlant (fun _ ↦ c) (η 1) +
          plantF constQuadPlant (fun _ ↦ c) (η 0) * c)) -
        6 * c ^ 3 * ∫ ξ in simplex 3 1, K3 1 ξ := by rfl

/-- Exact evaluation of the quadratic-coupling integral in `order3TransportResidual`:
for any candidate kernel $K_3$ and constant state $u_0 \equiv c$,
`order3TransportResidual K3 c = c ^ 3 * (-3 / 40 - 6 * ∫ ξ in simplex 3 1, K3 1 ξ)`. -/
theorem order3TransportResidual_eq (K3 : ℝ → (Fin 3 → ℝ) → ℝ) (c : ℝ) :
    order3TransportResidual K3 c =
      c ^ 3 * (-3 / 40 - 6 * ∫ ξ in simplex 3 1, K3 1 ξ) := by
  rw [order3TransportResidual_apply]
  have hquad : (∫ η in simplex 2 1, controllerKernel constQuadPlant 2 1 η *
      (c * plantF constQuadPlant (fun _ ↦ c) (η 1) +
        plantF constQuadPlant (fun _ ↦ c) (η 0) * c)) = -3 / 40 * c ^ 3 := by
    set Q : (Fin 2 → ℝ) → ℝ := fun η ↦ (-c ^ 3 / 2) * (η 1 ^ 3 + η 0 ^ 2 * η 1)
    have hcongr : ∀ η ∈ simplex 2 1,
        controllerKernel constQuadPlant 2 1 η *
          (c * plantF constQuadPlant (fun _ ↦ c) (η 1) +
            plantF constQuadPlant (fun _ ↦ c) (η 0) * c) = Q η := by
      intro η hη
      have hη_mem := mem_simplex_iff.mp hη
      rw [controllerKernel_two_constQuadPlant hη,
        plantF_constQuadPlant_const c (hη_mem.1 1).1,
        plantF_constQuadPlant_const c (hη_mem.1 0).1]
      dsimp only [Q]
      ring
    have hQcont : Continuous Q := by
      dsimp only [Q]; fun_prop
    rw [setIntegral_congr_fun (measurableSet_simplex 2 1) hcongr,
      integral_simplex_two_continuous 1 hQcont]
    have hinner : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (∫ t in Set.Icc 0 s, Q ![s, t]) = (-3 * c ^ 3 / 8) * s ^ 4 := by
      intro s hs
      dsimp only [Q]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have ht3 : IntegrableOn (fun t : ℝ ↦ t ^ 3) (Set.Icc 0 s) volume :=
        (continuous_id.pow 3).integrableOn_Icc
      have ht1 : IntegrableOn (fun t : ℝ ↦ s ^ 2 * t) (Set.Icc 0 s) volume :=
        (continuous_const.mul continuous_id).integrableOn_Icc
      rw [integral_const_mul, integral_add ht3 ht1, setIntegral_pow_Icc hs.1 3,
        integral_const_mul, setIntegral_id_Icc hs.1]
      ring
    rw [setIntegral_congr_fun measurableSet_Icc hinner, integral_const_mul,
      setIntegral_pow_Icc zero_le_one 4]
    norm_num
    ring
  rw [hquad]
  ring

/-- Cancellation of the order-$c^3$ backstepping transport residual at $x = 1$ for
`controllerKernel constQuadPlant 3` versus nonzero residual $-c^3 / 40 \ne 0$ for the literal
unshuffled kernel `paperUnshuffledK3 constQuadPlant` whenever $c \ne 0$. -/
theorem paperUnshuffledK3_fails_order3_cancellation {c : ℝ} (hc : c ≠ 0) :
    order3TransportResidual (controllerKernel constQuadPlant 3) c = 0 ∧
      order3TransportResidual (paperUnshuffledK3 constQuadPlant) c = -c ^ 3 / 40 ∧
      order3TransportResidual (paperUnshuffledK3 constQuadPlant) c ≠ 0 := by
  have hcorr : order3TransportResidual (controllerKernel constQuadPlant 3) c = 0 := by
    rw [order3TransportResidual_eq, integral_controllerKernel_three_constQuadPlant]
    ring
  have hunshuf : order3TransportResidual (paperUnshuffledK3 constQuadPlant) c = -c ^ 3 / 40 := by
    rw [order3TransportResidual_eq, integral_paperUnshuffledK3_constQuadPlant]
    ring
  refine ⟨hcorr, hunshuf, ?_⟩
  rw [hunshuf]
  have hc3 : c ^ 3 ≠ 0 := pow_ne_zero 3 hc
  intro h0
  exact hc3 (by linarith)

end Papers.arxiv_2607_04361
