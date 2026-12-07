module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hazar Yueksel, "Verification with Transfer:
   Exact Information Frontiers and Their Price in Calls", arXiv:2610.12211 (v1),
   https://arxiv.org/abs/2610.12211. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_12211.Benchmark

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Selective-Channel Reference Law, Path-KL Decomposition, and Lemma 3

Formalizes the selective-channel reference construction $\widetilde{P}$ (Appendix B, eq. (16)),
the path-KL identity (eq. (6)), Lemma 3 (`lem:selective`, eq. (7)) for arbitrary `G` and exact
verification, and the Appendix B tail decomposition (`pAcc_le_pNgt_add_pSucc`):
- `predPMF`, `Proto.refProto`, `Proto.refProto_isTargetOnly`.
- `Proto.Path`, `pathRefEquiv`, `pathProb`, `pathAcc`, `pathVerifCount`, `pathAuxRatio`.
- `path_log_ratio` (eq. (16)), `klPath`, `klPath_eq` (eq. (6)), `pathSucc_pos_ref`.
- `selective_converse_general`, `selective_converse`, `Proto.pHaltLe`, `Proto.pNgt`.
-/

public section

noncomputable section

open scoped BigOperators
open Finset InformationTheory

namespace Papers.arxiv_2610_12211

universe u

section PosteriorPredictive

/-- Normalized posterior-predictive `PMF Z` at unnormalized weights `w`, clipping negative
weights to `0` so it agrees with `pred w K` whenever `∀ θ, 0 ≤ w θ`. -/
def predPMF {Θ Z : Type*} [Fintype Θ] [Fintype Z] [Nonempty Z]
    (w : Θ → ℝ) (K : DiscreteChannel Θ Z) : PMF Z :=
  PMF.ofFintype (fun z ↦ ENNReal.ofReal (pred (fun θ ↦ max (w θ) 0) K z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦
      pred_nonneg (fun _ ↦ le_max_right _ _) K z, pred_sum, ENNReal.ofReal_one])

lemma predPMF_def {Θ Z : Type*} [Fintype Θ] [Fintype Z] [Nonempty Z]
    (w : Θ → ℝ) (K : DiscreteChannel Θ Z) : predPMF w K =
      PMF.ofFintype (fun z ↦ ENNReal.ofReal (pred (fun θ ↦ max (w θ) 0) K z)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦
          pred_nonneg (fun _ ↦ le_max_right _ _) K z, pred_sum, ENNReal.ofReal_one]) := by rfl

@[simp] lemma predPMF_toReal {Θ Z : Type*} [Fintype Θ] [Fintype Z] [Nonempty Z]
    {w : Θ → ℝ} (hw : ∀ θ, 0 ≤ w θ) (K : DiscreteChannel Θ Z) (z : Z) :
    (predPMF w K z).toReal = pred w K z := by
  have hmax : (fun θ ↦ max (w θ) 0) = w := funext fun θ ↦ max_eq_left (hw θ)
  rw [predPMF_def, PMF.ofFintype_apply, hmax, ENNReal.toReal_ofReal (pred_nonneg hw K z)]

end PosteriorPredictive

namespace Proto

section
variable {Θ Y Z : Type*} [Fintype Θ] [Fintype Z] [Nonempty Z]
  (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool)

/-- Selective-channel reference protocol $\widetilde{P}$ replacing every auxiliary call
`.call K next` with `.rand (predPMF w K)` from the `P`-posterior predictive while updating
unnormalized posterior weights `w` along every branch. -/
@[expose] def refProto : Proto Θ Y Z → (Θ → ℝ) → Proto Θ Y Z
  | .stop out, _ => .stop out
  | .verify y next, w =>
      .verify y fun b ↦ refProto (next b) fun θ ↦ w θ * (G (f θ y) b).toReal
  | .call K next, w =>
      .rand (predPMF w K) fun z ↦ refProto (next z) fun θ ↦ w θ * (K θ z).toReal
  | .rand μ next, w =>
      .rand μ fun z ↦ refProto (next z) fun θ ↦ w θ * (μ z).toReal

@[simp] lemma refProto_stop (out : Y) (w : Θ → ℝ) :
    refProto (Z := Z) f G (.stop out) w = .stop out := rfl

@[simp] lemma refProto_verify (y : Y) (next : Bool → Proto Θ Y Z) (w : Θ → ℝ) :
    refProto f G (.verify y next) w =
      .verify y fun b ↦ refProto f G (next b) fun θ ↦ w θ * (G (f θ y) b).toReal := rfl

@[simp] lemma refProto_call (K : DiscreteChannel Θ Z) (next : Z → Proto Θ Y Z) (w : Θ → ℝ) :
    refProto f G (.call K next) w =
      .rand (predPMF w K) fun z ↦ refProto f G (next z) fun θ ↦ w θ * (K θ z).toReal := rfl

@[simp] lemma refProto_rand (μ : PMF Z) (next : Z → Proto Θ Y Z) (w : Θ → ℝ) :
    refProto f G (.rand μ next) w =
      .rand μ fun z ↦ refProto f G (next z) fun θ ↦ w θ * (μ z).toReal := rfl

lemma refProto_isTargetOnly :
    ∀ (t : Proto Θ Y Z) (w : Θ → ℝ), (t.refProto f G w).IsTargetOnly
  | .stop _, _ => isTargetOnly_stop _
  | .verify _ next, _ => (isTargetOnly_verify _ _).mpr
      ⟨refProto_isTargetOnly (next true) _, refProto_isTargetOnly (next false) _⟩
  | .call _ next, _ => (isTargetOnly_rand _ _).mpr fun z ↦ refProto_isTargetOnly (next z) _
  | .rand _ next, _ => (isTargetOnly_rand _ _).mpr fun z ↦ refProto_isTargetOnly (next z) _

end

/-- Root-to-leaf execution path through a finite-horizon protocol tree `t : Proto Θ Y Z`. -/
@[expose] def Path {Θ Y : Type*} {Z : Type u} : Proto Θ Y Z → Type u
  | .stop _ => PUnit.{u + 1}
  | .verify _ next => Σ b : Bool, Path (next b)
  | .call _ next => Σ z : Z, Path (next z)
  | .rand _ next => Σ z : Z, Path (next z)

instance instFintypePath {Θ Y : Type*} {Z : Type u} [Fintype Z] :
    ∀ t : Proto Θ Y Z, Fintype (Path t)
  | .stop _ => inferInstanceAs (Fintype PUnit.{u + 1})
  | .verify _ next => let _ := fun b ↦ instFintypePath (next b)
      inferInstanceAs (Fintype (Σ b : Bool, Path (next b)))
  | .call _ next => let _ := fun z ↦ instFintypePath (next z)
      inferInstanceAs (Fintype (Σ z : Z, Path (next z)))
  | .rand _ next => let _ := fun z ↦ instFintypePath (next z)
      inferInstanceAs (Fintype (Σ z : Z, Path (next z)))

end Proto

section PathLaws

variable {Θ Y : Type*} {Z : Type u}

private lemma sum_path_stop [Fintype Z] (out : Y) (g : Proto.Path (.stop out : Proto Θ Y Z) → ℝ) :
    ∑ p : Proto.Path (.stop out : Proto Θ Y Z), g p = g PUnit.unit :=
  Fintype.sum_unique fun p : PUnit.{u + 1} ↦ g p

private lemma sum_path_verify [Fintype Z] (y : Y) (next : Bool → Proto Θ Y Z)
    (g : Proto.Path (.verify y next) → ℝ) :
    ∑ p : Proto.Path (.verify y next), g p = ∑ b : Bool, ∑ p : Proto.Path (next b), g ⟨b, p⟩ :=
  let _ : ∀ b, Fintype (Proto.Path (next b)) := fun b ↦ Proto.instFintypePath (next b)
  Fintype.sum_sigma fun p : Σ b : Bool, Proto.Path (next b) ↦ g p

private lemma sum_path_call [Fintype Z] (K : DiscreteChannel Θ Z) (next : Z → Proto Θ Y Z)
    (g : Proto.Path (.call K next) → ℝ) :
    ∑ p : Proto.Path (.call K next), g p = ∑ z : Z, ∑ p : Proto.Path (next z), g ⟨z, p⟩ :=
  let _ : ∀ z, Fintype (Proto.Path (next z)) := fun z ↦ Proto.instFintypePath (next z)
  Fintype.sum_sigma fun p : Σ z : Z, Proto.Path (next z) ↦ g p

private lemma sum_path_rand [Fintype Z] (μ : PMF Z) (next : Z → Proto Θ Y Z)
    (g : Proto.Path (.rand μ next) → ℝ) :
    ∑ p : Proto.Path (.rand μ next), g p = ∑ z : Z, ∑ p : Proto.Path (next z), g ⟨z, p⟩ :=
  let _ : ∀ z, Fintype (Proto.Path (next z)) := fun z ↦ Proto.instFintypePath (next z)
  Fintype.sum_sigma fun p : Σ z : Z, Proto.Path (next z) ↦ g p

/-- Canonical bijection between paths of `t` and paths of `t.refProto f G w`. -/
def pathRefEquiv [Fintype Θ] [Fintype Z] [Nonempty Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) : ∀ (t : Proto Θ Y Z) (w : Θ → ℝ),
    t.Path ≃ (t.refProto f G w).Path
  | .stop _, _ => Equiv.refl _
  | .verify _ next, _ => Equiv.sigmaCongrRight fun b ↦ pathRefEquiv f G (next b) _
  | .call _ next, _ => Equiv.sigmaCongrRight fun z ↦ pathRefEquiv f G (next z) _
  | .rand _ next, _ => Equiv.sigmaCongrRight fun z ↦ pathRefEquiv f G (next z) _

/-- Conditional probability of path `p : t.Path` in world `θ` under `t` and verifier `G`. -/
def pathProb (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) :
    ∀ (t : Proto Θ Y Z), Θ → t.Path → ℝ
  | .stop _, _, _ => 1
  | .verify y next, θ, ⟨b, p⟩ => (G (f θ y) b).toReal * pathProb f G (next b) θ p
  | .call K next, θ, ⟨z, p⟩ => (K θ z).toReal * pathProb f G (next z) θ p
  | .rand μ next, θ, ⟨z, p⟩ => (μ z).toReal * pathProb f G (next z) θ p

lemma pathProb_nonneg (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) :
    ∀ (t : Proto Θ Y Z) (θ : Θ) (p : t.Path), 0 ≤ pathProb f G t θ p
  | .stop _, _, _ => zero_le_one
  | .verify _ next, θ, ⟨b, p⟩ => mul_nonneg ENNReal.toReal_nonneg (pathProb_nonneg f G (next b) θ p)
  | .call _ next, θ, ⟨z, p⟩ => mul_nonneg ENNReal.toReal_nonneg (pathProb_nonneg f G (next z) θ p)
  | .rand _ next, θ, ⟨z, p⟩ => mul_nonneg ENNReal.toReal_nonneg (pathProb_nonneg f G (next z) θ p)

lemma sum_pathProb_eq_one [Fintype Z] (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) :
    ∀ (t : Proto Θ Y Z) (θ : Θ), ∑ p : t.Path, pathProb f G t θ p = 1
  | .stop _, _ => by rw [sum_path_stop]; rfl
  | .verify _ next, θ => by
      rw [sum_path_verify]; simp only [pathProb, ← Finset.mul_sum,
        sum_pathProb_eq_one f G (next _), mul_one, PMF.sum_toReal_eq_one]
  | .call _ next, θ => by
      rw [sum_path_call]; simp only [pathProb, ← Finset.mul_sum,
        sum_pathProb_eq_one f G (next _), mul_one, PMF.sum_toReal_eq_one]
  | .rand _ next, θ => by
      rw [sum_path_rand]; simp only [pathProb, ← Finset.mul_sum,
        sum_pathProb_eq_one f G (next _), mul_one, PMF.sum_toReal_eq_one]

/-- Leaf acceptance indicator (`true` iff the terminal output is accepted in world `θ`). -/
def pathAcc (f : Θ → Y → Bool) : ∀ (t : Proto Θ Y Z), Θ → t.Path → Bool
  | .stop out, θ, _ => f θ out
  | .verify _ next, θ, ⟨b, p⟩ => pathAcc f (next b) θ p
  | .call _ next, θ, ⟨z, p⟩ => pathAcc f (next z) θ p
  | .rand _ next, θ, ⟨z, p⟩ => pathAcc f (next z) θ p

lemma pathAcc_refEquiv [Fintype Θ] [Fintype Z] [Nonempty Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) : ∀ (t : Proto Θ Y Z) (w : Θ → ℝ) (θ : Θ) (p : t.Path),
      pathAcc f (t.refProto f G w) θ (pathRefEquiv f G t w p) = pathAcc f t θ p
  | .stop _, _, _, _ => rfl
  | .verify _ next, _, θ, ⟨b, p⟩ => pathAcc_refEquiv f G (next b) _ θ p
  | .call _ next, _, θ, ⟨z, p⟩ => pathAcc_refEquiv f G (next z) _ θ p
  | .rand _ next, _, θ, ⟨z, p⟩ => pathAcc_refEquiv f G (next z) _ θ p

/-- Number of target verification queries made along path `p : t.Path`. -/
def pathVerifCount : ∀ (t : Proto Θ Y Z), t.Path → ℕ
  | .stop _, _ => 0
  | .verify _ next, ⟨b, p⟩ => 1 + pathVerifCount (next b) p
  | .call _ next, ⟨z, p⟩ => pathVerifCount (next z) p
  | .rand _ next, ⟨z, p⟩ => pathVerifCount (next z) p

lemma pathVerifCount_refEquiv [Fintype Θ] [Fintype Z] [Nonempty Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) : ∀ (t : Proto Θ Y Z) (w : Θ → ℝ) (p : t.Path),
      pathVerifCount (t.refProto f G w) (pathRefEquiv f G t w p) = pathVerifCount t p
  | .stop _, _, _ => rfl
  | .verify _ next, _, ⟨b, p⟩ => congrArg (1 + ·) (pathVerifCount_refEquiv f G (next b) _ p)
  | .call _ next, _, ⟨z, p⟩ => pathVerifCount_refEquiv f G (next z) _ p
  | .rand _ next, _, ⟨z, p⟩ => pathVerifCount_refEquiv f G (next z) _ p

/-- Sum of base-2 log-likelihood ratios $\log_2(K(z \mid \theta) / \overline{K}(z))$ over all
auxiliary calls along path `p : t.Path`, starting from unnormalized posterior weights `w`. -/
def pathAuxRatio [Fintype Θ] [Fintype Z] (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) :
    ∀ (t : Proto Θ Y Z), (Θ → ℝ) → Θ → t.Path → ℝ
  | .stop _, _, _, _ => 0
  | .verify y next, w, θ, ⟨b, p⟩ =>
      pathAuxRatio f G (next b) (fun θ' ↦ w θ' * (G (f θ' y) b).toReal) θ p
  | .call K next, w, θ, ⟨z, p⟩ =>
      Real.logb 2 ((K θ z).toReal / pred w K z) +
        pathAuxRatio f G (next z) (fun θ' ↦ w θ' * (K θ' z).toReal) θ p
  | .rand μ next, w, θ, ⟨z, p⟩ =>
      pathAuxRatio f G (next z) (fun θ' ↦ w θ' * (μ z).toReal) θ p

private lemma mul_sum_ite_congr {ι : Type*} [Fintype ι] (c : ℝ) {P Q : ι → Prop}
    {f g : ι → ℝ} [∀ i, Decidable (P i)] [∀ i, Decidable (Q i)]
    (hPQ : ∀ i, P i ↔ Q i) (hfg : ∀ i, c * f i = g i) :
    c * ∑ i : ι, (if P i then f i else 0) = ∑ i : ι, (if Q i then g i else 0) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : P i
  · simp [hi, (hPQ i).mp hi, hfg i]
  · simp [hi, mt (hPQ i).mpr hi]

private lemma sum_mul_sum_ite {α : Type*} {β : α → Type*} [Fintype α] [∀ a, Fintype (β a)]
    (c : α → ℝ) {P Q : ∀ a, β a → Prop} [∀ a b, Decidable (P a b)] [∀ a b, Decidable (Q a b)]
    (hPQ : ∀ a b, P a b ↔ Q a b) (g : ∀ a, β a → ℝ) :
    ∑ a : α, c a * ∑ b : β a, (if P a b then g a b else 0) =
      ∑ a : α, ∑ b : β a, if Q a b then c a * g a b else 0 :=
  Finset.sum_congr rfl fun a _ ↦ mul_sum_ite_congr (c a) (hPQ a) fun _ ↦ rfl

lemma succ_eq_sum_pathProb [Fintype Z] (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) :
    ∀ (t : Proto Θ Y Z) (θ : Θ) (n : ℕ), t.succ f G θ n = ∑ p : t.Path,
      if pathAcc f t θ p = true ∧ pathVerifCount t p ≤ n then pathProb f G t θ p else 0
  | .stop out, θ, _ => by
      rw [Proto.succ_stop, sum_path_stop]
      by_cases h : f θ out = true <;> simp [h, pathAcc, pathVerifCount, pathProb]
  | .verify _ _, _, 0 => by rw [Proto.succ_verify_zero, sum_path_verify]; simp [pathVerifCount]
  | .verify _ next, θ, n + 1 => by
      rw [Proto.succ_verify_succ, sum_path_verify]; simp_rw [succ_eq_sum_pathProb f G _ θ n]
      refine sum_mul_sum_ite _ (fun _ p ↦ ?_) _
      simp [pathAcc, pathVerifCount]; omega
  | .call _ next, θ, n => by
      rw [Proto.succ_call, sum_path_call]
      simp_rw [succ_eq_sum_pathProb f G _ θ n]; exact sum_mul_sum_ite _ (fun _ _ ↦ Iff.rfl) _
  | .rand _ next, θ, n => by
      rw [Proto.succ_rand, sum_path_rand]
      simp_rw [succ_eq_sum_pathProb f G _ θ n]; exact sum_mul_sum_ite _ (fun _ _ ↦ Iff.rfl) _

lemma acc_eq_sum_pathProb [Fintype Z] (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) :
    ∀ (t : Proto Θ Y Z) (θ : Θ),
      t.acc f G θ = ∑ p : t.Path, if pathAcc f t θ p = true then pathProb f G t θ p else 0
  | .stop out, θ => by
      rw [Proto.acc_stop, sum_path_stop]
      by_cases h : f θ out = true <;> simp [h, pathAcc, pathProb]
  | .verify _ next, θ => by
      rw [Proto.acc_verify, sum_path_verify]
      simp_rw [acc_eq_sum_pathProb f G _ θ]; exact sum_mul_sum_ite _ (fun _ _ ↦ Iff.rfl) _
  | .call _ next, θ => by
      rw [Proto.acc_call, sum_path_call]
      simp_rw [acc_eq_sum_pathProb f G _ θ]; exact sum_mul_sum_ite _ (fun _ _ ↦ Iff.rfl) _
  | .rand _ next, θ => by
      rw [Proto.acc_rand, sum_path_rand]
      simp_rw [acc_eq_sum_pathProb f G _ θ]; exact sum_mul_sum_ite _ (fun _ _ ↦ Iff.rfl) _

lemma haltLe_eq_sum_pathProb [Fintype Z] (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) :
    ∀ (t : Proto Θ Y Z) (θ : Θ) (n : ℕ), t.haltLe f G θ n =
      ∑ p : t.Path, if pathVerifCount t p ≤ n then pathProb f G t θ p else 0
  | .stop _, _, _ => by rw [Proto.haltLe_stop, sum_path_stop]; simp [pathVerifCount, pathProb]
  | .verify _ _, _, 0 => by rw [Proto.haltLe_verify_zero, sum_path_verify]; simp [pathVerifCount]
  | .verify _ next, θ, n + 1 => by
      rw [Proto.haltLe_verify_succ, sum_path_verify]; simp_rw [haltLe_eq_sum_pathProb f G _ θ n]
      refine sum_mul_sum_ite _ (fun _ p ↦ ?_) _
      simp [pathVerifCount]; omega
  | .call _ next, θ, n => by
      rw [Proto.haltLe_call, sum_path_call]
      simp_rw [haltLe_eq_sum_pathProb f G _ θ n]; exact sum_mul_sum_ite _ (fun _ _ ↦ Iff.rfl) _
  | .rand _ next, θ, n => by
      rw [Proto.haltLe_rand, sum_path_rand]
      simp_rw [haltLe_eq_sum_pathProb f G _ θ n]; exact sum_mul_sum_ite _ (fun _ _ ↦ Iff.rfl) _

lemma baux_eq_sum_pathAuxRatio [Fintype Θ] [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) : ∀ (t : Proto Θ Y Z) (w : Θ → ℝ), t.baux f G w =
      ∑ θ : Θ, ∑ p : t.Path, w θ * pathProb f G t θ p * pathAuxRatio f G t w θ p
  | .stop _, _ => by
      rw [Proto.baux_stop]
      exact (Finset.sum_eq_zero fun θ _ ↦ by rw [sum_path_stop]; simp [pathAuxRatio]).symm
  | .verify _ next, _ => by
      rw [Proto.baux_verify]; simp_rw [baux_eq_sum_pathAuxRatio f G (next _)]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun θ _ ↦ ?_; rw [sum_path_verify]
      exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun p _ ↦ by
        simp only [pathProb, pathAuxRatio]; ring
  | .call K next, w => by
      rw [Proto.baux_call, charge_def]; simp_rw [baux_eq_sum_pathAuxRatio f G (next _)]
      have hsub : ∀ θ : Θ, ∑ p : Proto.Path (.call K next),
          w θ * pathProb f G (.call K next) θ p * pathAuxRatio f G (.call K next) w θ p =
          (∑ z : Z, w θ * (K θ z).toReal * Real.logb 2 ((K θ z).toReal / pred w K z)) +
            ∑ z : Z, ∑ p : Proto.Path (next z), (w θ * (K θ z).toReal) * pathProb f G (next z) θ
              p * pathAuxRatio f G (next z) (fun θ' ↦ w θ' * (K θ' z).toReal) θ p := fun θ ↦ by
        rw [sum_path_call, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        set c := w θ * (K θ z).toReal * Real.logb 2 ((K θ z).toReal / pred w K z)
        have h1 : c = ∑ p : Proto.Path (next z), c * pathProb f G (next z) θ p := by
          rw [← Finset.mul_sum, sum_pathProb_eq_one, mul_one]
        rw [h1, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ ↦ by simp only [pathProb, pathAuxRatio]; ring
      simp_rw [hsub, Finset.sum_add_distrib]; congr 1; rw [Finset.sum_comm]
  | .rand _ next, _ => by
      rw [Proto.baux_rand]; simp_rw [baux_eq_sum_pathAuxRatio f G (next _)]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun θ _ ↦ ?_; rw [sum_path_rand]
      exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun p _ ↦ by
        simp only [pathProb, pathAuxRatio]; ring

end PathLaws

/-! ### Pathwise likelihood ratio (eq. (16)) and full-history KL (eq. (6)) -/

section PathKL

private lemma logb_two_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.logb 2 (x * y) = Real.logb 2 x + Real.logb 2 y := by
  simp only [Real.logb, Real.log_mul hx hy, add_div]

private lemma pos_of_mul_pos_left {a b : ℝ} (ha : 0 ≤ a) (h : 0 < a * b) : 0 < a :=
  lt_of_le_of_ne ha fun h0 ↦ by simp [← h0] at h

private lemma pos_of_mul_pos_right {a b : ℝ} (hb : 0 ≤ b) (h : 0 < a * b) : 0 < b :=
  pos_of_mul_pos_left hb (mul_comm a b ▸ h)

private lemma path_log_ratio_aux {Θ Y : Type*} {Z : Type u} [Fintype Θ] [Fintype Z] [Nonempty Z]
    (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) :
    ∀ (t : Proto Θ Y Z) (w : Θ → ℝ), (∀ θ', 0 ≤ w θ') → ∀ (θ : Θ) (p : t.Path),
      0 < w θ * pathProb f G t θ p →
      0 < pathProb f G (t.refProto f G w) θ (pathRefEquiv f G t w p) ∧
        Real.logb 2 (pathProb f G t θ p /
          pathProb f G (t.refProto f G w) θ (pathRefEquiv f G t w p)) =
          pathAuxRatio f G t w θ p
  | .stop _, _, _, _, _, _ => by simp [Proto.refProto_stop, pathProb, pathAuxRatio]
  | .verify y next, w, hw, θ, ⟨b, p⟩, hpos => by
      have hpos' : 0 < (w θ * (G (f θ y) b).toReal) * pathProb f G (next b) θ p := by
        simpa [pathProb, mul_assoc] using hpos
      have hg_pos := pos_of_mul_pos_right ENNReal.toReal_nonneg
        (pos_of_mul_pos_left (mul_nonneg (hw θ) ENNReal.toReal_nonneg) hpos')
      have ih := path_log_ratio_aux f G (next b) (fun θ' ↦ w θ' * (G (f θ' y) b).toReal)
        (fun θ' ↦ mul_nonneg (hw θ') ENNReal.toReal_nonneg) θ p hpos'
      refine ⟨mul_pos hg_pos ih.1, ?_⟩
      change Real.logb 2 (((G (f θ y) b).toReal * pathProb f G (next b) θ p) /
          ((G (f θ y) b).toReal *
            pathProb f G ((next b).refProto f G _) θ (pathRefEquiv f G (next b) _ p))) =
        pathAuxRatio f G (next b) _ θ p
      rw [mul_div_mul_left _ _ hg_pos.ne', ih.2]
  | .call K next, w, hw, θ, ⟨z, p⟩, hpos => by
      have hpos' : 0 < (w θ * (K θ z).toReal) * pathProb f G (next z) θ p := by
        simpa [pathProb, mul_assoc] using hpos
      have hwk_pos := pos_of_mul_pos_left (mul_nonneg (hw θ) ENNReal.toReal_nonneg) hpos'
      have hk_pos := pos_of_mul_pos_right ENNReal.toReal_nonneg hwk_pos
      have hp_pos := pos_of_mul_pos_right (pathProb_nonneg f G (next z) θ p) hpos'
      have hpred_pos := pred_pos hw K hwk_pos
      have ih := path_log_ratio_aux f G (next z) (fun θ' ↦ w θ' * (K θ' z).toReal)
        (fun θ' ↦ mul_nonneg (hw θ') ENNReal.toReal_nonneg) θ p hpos'
      have href_z := predPMF_toReal hw K z
      refine ⟨?_, ?_⟩
      · change 0 < (predPMF w K z).toReal *
          pathProb f G ((next z).refProto f G _) θ (pathRefEquiv f G (next z) _ p)
        rw [href_z]; exact mul_pos hpred_pos ih.1
      · change Real.logb 2 (((K θ z).toReal * pathProb f G (next z) θ p) /
            ((predPMF w K z).toReal *
              pathProb f G ((next z).refProto f G _) θ (pathRefEquiv f G (next z) _ p))) =
          Real.logb 2 ((K θ z).toReal / pred w K z) + pathAuxRatio f G (next z) _ θ p
        rw [href_z, mul_div_mul_comm,
          logb_two_mul (div_pos hk_pos hpred_pos).ne' (div_pos hp_pos ih.1).ne', ih.2]
  | .rand μ next, w, hw, θ, ⟨z, p⟩, hpos => by
      have hpos' : 0 < (w θ * (μ z).toReal) * pathProb f G (next z) θ p := by
        simpa [pathProb, mul_assoc] using hpos
      have hm_pos := pos_of_mul_pos_right ENNReal.toReal_nonneg
        (pos_of_mul_pos_left (mul_nonneg (hw θ) ENNReal.toReal_nonneg) hpos')
      have ih := path_log_ratio_aux f G (next z) (fun θ' ↦ w θ' * (μ z).toReal)
        (fun θ' ↦ mul_nonneg (hw θ') ENNReal.toReal_nonneg) θ p hpos'
      refine ⟨mul_pos hm_pos ih.1, ?_⟩
      change Real.logb 2 (((μ z).toReal * pathProb f G (next z) θ p) /
          ((μ z).toReal *
            pathProb f G ((next z).refProto f G _) θ (pathRefEquiv f G (next z) _ p))) =
        pathAuxRatio f G (next z) _ θ p
      rw [mul_div_mul_left _ _ hm_pos.ne', ih.2]

private lemma toReal_pos_of_support {Θ : Type*} {q r : PMF Θ} (hqr : q.support ⊆ r.support)
    {θ : Θ} (hq_pos : 0 < (q θ).toReal) : 0 < (r θ).toReal := by
  have hq_ne : q θ ≠ 0 := fun h0 ↦ by simp [h0] at hq_pos
  have hr_ne : r θ ≠ 0 := (r.mem_support_iff θ).mp (hqr ((q.mem_support_iff θ).mpr hq_ne))
  exact lt_of_le_of_ne ENNReal.toReal_nonneg fun h0 ↦
    hr_ne (((ENNReal.toReal_eq_zero_iff (r θ)).mp h0.symm).resolve_right (r.apply_ne_top θ))

section
variable {Θ Y : Type*} {Z : Type u} [Fintype Θ] [Fintype Z] [Nonempty Z]
  (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) (t : Proto Θ Y Z)

/-- **Pathwise log-likelihood decomposition (eq. (16))**: every positive-`P` trajectory `(θ, p)` has
positive reference probability under `t.refProto` when `q.support ⊆ r.support`, and its exact
log-likelihood ratio splits into prior plus causal auxiliary log-ratios. -/
theorem path_log_ratio {q r : PMF Θ} (hqr : q.support ⊆ r.support) {θ : Θ} {p : t.Path}
    (hpos : 0 < (q θ).toReal * pathProb f G t θ p) :
    0 < (r θ).toReal * pathProb f G (t.refProto f G fun θ' ↦ (q θ').toReal) θ
        (pathRefEquiv f G t (fun θ' ↦ (q θ').toReal) p) ∧
      Real.logb 2 (((q θ).toReal * pathProb f G t θ p) /
        ((r θ).toReal * pathProb f G (t.refProto f G fun θ' ↦ (q θ').toReal) θ
          (pathRefEquiv f G t (fun θ' ↦ (q θ').toReal) p))) =
        Real.logb 2 ((q θ).toReal / (r θ).toReal) +
          pathAuxRatio f G t (fun θ' ↦ (q θ').toReal) θ p := by
  have hq_pos := pos_of_mul_pos_left ENNReal.toReal_nonneg hpos
  have hp_pos := pos_of_mul_pos_right (pathProb_nonneg f G t θ p) hpos
  have hr_pos := toReal_pos_of_support hqr hq_pos
  have haux := path_log_ratio_aux f G t (fun θ' ↦ (q θ').toReal)
    (fun _ ↦ ENNReal.toReal_nonneg) θ p hpos
  refine ⟨mul_pos hr_pos haux.1, ?_⟩
  rw [mul_div_mul_comm, logb_two_mul (div_pos hq_pos hr_pos).ne' (div_pos hp_pos haux.1).ne',
    haux.2]

/-- Base-2 Kullback–Leibler divergence $D_{\mathrm{KL}}(P \| \widetilde{P})$ on full `(θ, p)`
trajectories between protocol `t` under prior `q` and `t.refProto` under prior `r`. -/
def klPath (q r : PMF Θ) : ℝ :=
  ∑ x : Θ × t.Path, ((q x.1).toReal * pathProb f G t x.1 x.2) * Real.logb 2
    (((q x.1).toReal * pathProb f G t x.1 x.2) / ((r x.1).toReal *
      pathProb f G (t.refProto f G fun θ ↦ (q θ).toReal) x.1
        (pathRefEquiv f G t (fun θ ↦ (q θ).toReal) x.2)))

lemma klPath_def (q r : PMF Θ) :
    klPath f G t q r = ∑ x : Θ × t.Path, ((q x.1).toReal * pathProb f G t x.1 x.2) *
      Real.logb 2 (((q x.1).toReal * pathProb f G t x.1 x.2) / ((r x.1).toReal *
        pathProb f G (t.refProto f G fun θ ↦ (q θ).toReal) x.1
          (pathRefEquiv f G t (fun θ ↦ (q θ).toReal) x.2))) := by rfl

/-- **Path-KL identity (eq. (6))**: for any binary verification channel `G` and priors `q, r`
with `q.support ⊆ r.support`, $D_{\mathrm{KL}}(P \| \widetilde{P}) = D_{\mathrm{KL}}(q \| r) +
B_{\mathrm{aux}}$. -/
theorem klPath_eq {q r : PMF Θ} (hqr : q.support ⊆ r.support) :
    klPath f G t q r = klPMF q r + t.baux f G fun θ ↦ (q θ).toReal := by
  rw [klPath_def, klPMF_eq_sum, baux_eq_sum_pathAuxRatio, Fintype.sum_prod_type]
  have hsplit : ∀ θ : Θ, ∀ p : t.Path,
      ((q θ).toReal * pathProb f G t θ p) * Real.logb 2 (((q θ).toReal * pathProb f G t θ p) /
          ((r θ).toReal * pathProb f G (t.refProto f G fun θ' ↦ (q θ').toReal) θ
            (pathRefEquiv f G t (fun θ' ↦ (q θ').toReal) p))) =
        ((q θ).toReal * Real.logb 2 ((q θ).toReal / (r θ).toReal)) * pathProb f G t θ p +
          (q θ).toReal * pathProb f G t θ p * pathAuxRatio f G t (fun θ' ↦ (q θ').toReal) θ p :=
    fun θ p ↦ by
      rcases eq_or_lt_of_le (mul_nonneg ENNReal.toReal_nonneg (pathProb_nonneg f G t θ p))
          with h0 | hpos
      · rw [mul_right_comm ((q θ).toReal) (Real.logb 2 ((q θ).toReal / (r θ).toReal)),
          ← h0, zero_mul, zero_mul, zero_mul, add_zero]
      · rw [(path_log_ratio f G t hqr hpos).2, mul_add]; congr 1; ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun θ _ ↦ ?_
  rw [← Finset.mul_sum, sum_pathProb_eq_one, mul_one]

end

private lemma pSucc_eq_sum_path {Θ Y : Type*} {Z : Type u} [Fintype Θ] [Fintype Z]
    (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) (t : Proto Θ Y Z) (q : PMF Θ) (n : ℕ) :
    t.pSucc f G q n = ∑ x : Θ × t.Path, if pathAcc f t x.1 x.2 = true ∧
        pathVerifCount t x.2 ≤ n then (q x.1).toReal * pathProb f G t x.1 x.2 else 0 := by
  rw [Proto.pSucc_def, Fintype.sum_prod_type]
  simp_rw [succ_eq_sum_pathProb f G t _ n]; exact sum_mul_sum_ite _ (fun _ _ ↦ Iff.rfl) _

section
variable {Θ Y : Type*} {Z : Type u} [Fintype Θ] [Fintype Z] [Nonempty Z]
  (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) (t : Proto Θ Y Z)

private lemma refProto_pSucc_eq_sum_path (w : Θ → ℝ) (r : PMF Θ) (n : ℕ) :
    (t.refProto f G w).pSucc f G r n =
      ∑ x : Θ × t.Path, if pathAcc f t x.1 x.2 = true ∧ pathVerifCount t x.2 ≤ n then
        (r x.1).toReal * pathProb f G (t.refProto f G w) x.1 (pathRefEquiv f G t w x.2) else 0 := by
  rw [pSucc_eq_sum_path]
  refine (Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl Θ) (pathRefEquiv f G t w))
    _ _ fun x ↦ ?_).symm
  simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply,
    pathAcc_refEquiv, pathVerifCount_refEquiv]

lemma pathSucc_pos_ref {q r : PMF Θ} (hqr : q.support ⊆ r.support) {n : ℕ}
    (hpos : 0 < t.pSucc f G q n) : 0 < (t.refProto f G fun θ ↦ (q θ).toReal).pSucc f G r n := by
  rw [pSucc_eq_sum_path] at hpos
  obtain ⟨⟨θ, p⟩, hterm⟩ : ∃ x : Θ × t.Path,
      0 < if pathAcc f t x.1 x.2 = true ∧ pathVerifCount t x.2 ≤ n then
        (q x.1).toReal * pathProb f G t x.1 x.2 else 0 := by
    by_contra hnone; push Not at hnone
    exact absurd hpos (not_lt.mpr (Finset.sum_nonpos fun x _ ↦ hnone x))
  split_ifs at hterm with hev
  · rw [refProto_pSucc_eq_sum_path]
    refine lt_of_lt_of_le (path_log_ratio f G t hqr hterm).1 ?_
    refine le_trans (by simp [hev]) (Finset.single_le_sum (fun x _ ↦ ?_) (Finset.mem_univ (θ, p)))
    split_ifs
    exacts [mul_nonneg ENNReal.toReal_nonneg (pathProb_nonneg _ _ _ _ _), le_rfl]
  · exact absurd hterm (lt_irrefl 0)

end

end PathKL

/-! ### Lemma 3 (`lem:selective`, eq. (7)) -/

section SelectiveConverse

/-- **Lemma 3 (general selective-channel converse)**: for any binary verification channel `G`
and any reference prior `r` with `q.support ⊆ r.support`,
$\mathrm{kl}_+(\mathbb{P}(\mathrm{acc}=1, N \le n) \,\|\, V_n^G(r)) \le D_{\mathrm{KL}}(q \| r) +
B_{\mathrm{aux}}$. -/
theorem selective_converse_general {Θ Y : Type*} {Z : Type u} [Fintype Θ] [Fintype Y]
    [Nonempty Y] [Fintype Z] [Nonempty Z] (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool)
    (t : Proto Θ Y Z) {q r : PMF Θ} (hqr : q.support ⊆ r.support) (n : ℕ) :
    klp (t.pSucc f G q n) (Vg f G n fun θ ↦ (r θ).toReal) ≤
      klPMF q r + t.baux f G fun θ ↦ (q θ).toReal := by
  let w : Θ → ℝ := fun θ ↦ (q θ).toReal
  let tRef := t.refProto f G w
  have ha0 : 0 ≤ t.pSucc f G q n := by
    rw [Proto.pSucc_def]; exact Finset.sum_nonneg fun θ _ ↦
      mul_nonneg ENNReal.toReal_nonneg (Proto.succ_nonneg _ _ _ _ _)
  have ha1 : t.pSucc f G q n ≤ 1 := by
    rw [Proto.pSucc_def]
    exact q.sum_toReal_mul_le Finset.univ zero_le_one fun θ _ ↦ Proto.succ_le_one f G t θ n
  let a := t.pSucc f G q n; let b := tRef.pSucc f G r n; let c := Vg f G n fun θ ↦ (r θ).toReal
  have hc0 : 0 ≤ c := Vg_nonneg f G (fun _ ↦ ENNReal.toReal_nonneg) n
  have hc1 : c ≤ 1 := (Vg_le_sum f G n _ fun _ ↦ ENNReal.toReal_nonneg).trans_eq r.sum_toReal_eq_one
  have hbc : b ≤ c := prop1_upper_blind_pmf f G r (Proto.refProto_isTargetOnly f G t w).isBlind n
  by_cases hac : a ≤ c
  · rw [klp_of_le hac]
    exact add_nonneg (klPMF_nonneg hqr) (Proto.baux_nonneg f G t fun _ ↦ ENNReal.toReal_nonneg)
  · have hca : c < a := not_le.mp hac
    have hb_pos : 0 < b := pathSucc_pos_ref f G t hqr (hc0.trans_lt hca)
    have hmono := klp_antitone_right ha0 ha1 hb_pos hbc hc1
    rw [klp_of_lt (hbc.trans_lt hca)] at hmono; refine hmono.trans ?_; rw [← klPath_eq f G t hqr]
    classical
    let P : Θ × t.Path → ℝ := fun x ↦ (q x.1).toReal * pathProb f G t x.1 x.2
    let Q : Θ × t.Path → ℝ := fun x ↦
      (r x.1).toReal * pathProb f G tRef x.1 (pathRefEquiv f G t w x.2)
    let s : Finset (Θ × t.Path) :=
      Finset.univ.filter fun x ↦ pathAcc f t x.1 x.2 = true ∧ pathVerifCount t x.2 ≤ n
    have hP_nn (x) : 0 ≤ P x := mul_nonneg ENNReal.toReal_nonneg (pathProb_nonneg f G t x.1 x.2)
    have hQ_nn (x) : 0 ≤ Q x := mul_nonneg ENNReal.toReal_nonneg (pathProb_nonneg f G tRef x.1 _)
    have hPQ (x) (hPx : P x ≠ 0) : Q x ≠ 0 :=
      (path_log_ratio f G t hqr (lt_of_le_of_ne (hP_nn x) hPx.symm)).1.ne'
    have hPs : ∑ x ∈ s, P x = a := (Finset.sum_filter ..).trans (pSucc_eq_sum_path ..).symm
    have hQs : ∑ x ∈ s, Q x = b :=
      (Finset.sum_filter ..).trans (refProto_pSucc_eq_sum_path ..).symm
    have hPtot : ∑ x : Θ × t.Path, P x = 1 := by simp only [P, Fintype.sum_prod_type,
      ← Finset.mul_sum, sum_pathProb_eq_one, mul_one, PMF.sum_toReal_eq_one]
    have hQtot : ∑ x : Θ × t.Path, Q x = 1 := by
      simp only [Q, Fintype.sum_prod_type, ← Finset.mul_sum]
      have h1 (θ : Θ) : ∑ p : t.Path, pathProb f G tRef θ (pathRefEquiv f G t w p) = 1 :=
        (Fintype.sum_equiv (pathRefEquiv f G t w) _ _ fun _ ↦ rfl).trans (sum_pathProb_eq_one ..)
      simp_rw [h1, mul_one, PMF.sum_toReal_eq_one]
    have hPsc : ∑ x ∈ sᶜ, P x = 1 - a := by linarith [Finset.sum_add_sum_compl s P, hPs, hPtot]
    have hQsc : ∑ x ∈ sᶜ, Q x = 1 - b := by linarith [Finset.sum_add_sum_compl s Q, hQs, hQtot]
    have h1 := log_sum_le_bits s P Q (fun x _ ↦ hP_nn x) (fun x _ ↦ hQ_nn x) fun x _ ↦ hPQ x
    have h2 := log_sum_le_bits sᶜ P Q (fun x _ ↦ hP_nn x) (fun x _ ↦ hQ_nn x) fun x _ ↦ hPQ x
    rw [hPs, hQs] at h1; rw [hPsc, hQsc] at h2; rw [klb_eq_logb, klPath_def]
    exact (add_le_add h1 h2).trans_eq
      (Finset.sum_add_sum_compl s fun x ↦ P x * Real.logb 2 (P x / Q x))

/-- **Lemma 3 (`lem:selective`, eq. (7))**: under exact verification, for every protocol `t` and
reference prior `r` with `q.support ⊆ r.support`,
$\mathrm{kl}_+(\mathbb{P}(\mathrm{acc}=1, N \le n) \,\|\, V_n(r)) \le D_{\mathrm{KL}}(q \| r) +
B_{\mathrm{aux}}$. -/
theorem selective_converse {Θ Y : Type*} {Z : Type u} [Fintype Θ] [Fintype Y] [Nonempty Y]
    [Fintype Z] [Nonempty Z] (f : Θ → Y → Bool) (t : Proto Θ Y Z)
    {q r : PMF Θ} (hqr : q.support ⊆ r.support) (n : ℕ) :
    klp (t.pSucc f exactVerifier q n) (coverageVal f n fun θ ↦ (r θ).toReal) ≤
      klPMF q r + t.baux f exactVerifier fun θ ↦ (q θ).toReal := by
  rw [← Vg_exactVerifier_eq f n fun _ ↦ ENNReal.toReal_nonneg]
  exact selective_converse_general f exactVerifier t hqr n

end SelectiveConverse

/-! ### Appendix B tail decomposition for unconstrained stopping -/

namespace Proto

section
variable {Θ Y Z : Type*} [Fintype Θ] [Fintype Z] (f : Θ → Y → Bool)
  (G : DiscreteChannel Bool Bool) (t : Proto Θ Y Z) (q : PMF Θ) (n : ℕ)

/-- Prior-averaged halting probability $\mathbb{P}(N \le n)$ within at most `n` verifications. -/
def pHaltLe : ℝ := ∑ θ : Θ, (q θ).toReal * haltLe f G t θ n

lemma pHaltLe_def :
    t.pHaltLe f G q n = ∑ θ : Θ, (q θ).toReal * haltLe f G t θ n := by rfl

/-- Prior-averaged tail probability $\mathbb{P}(N > n) = 1 - \mathbb{P}(N \le n)$ of exceeding
`n` verifications. -/
def pNgt : ℝ := 1 - t.pHaltLe f G q n

lemma pNgt_def : t.pNgt f G q n = 1 - t.pHaltLe f G q n := by rfl

end

end Proto

lemma acc_le_one_sub_haltLe_add_succ {Θ Y : Type*} {Z : Type u} [Fintype Z]
    (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) (t : Proto Θ Y Z) (θ : Θ) (n : ℕ) :
    t.acc f G θ ≤ (1 - t.haltLe f G θ n) + t.succ f G θ n := by
  have hterm : ∀ p : t.Path,
      (if pathAcc f t θ p = true then pathProb f G t θ p else 0) +
        (if pathVerifCount t p ≤ n then pathProb f G t θ p else 0) ≤ pathProb f G t θ p +
        if pathAcc f t θ p = true ∧ pathVerifCount t p ≤ n then pathProb f G t θ p else 0 :=
    fun p ↦ by
      have hp := pathProb_nonneg f G t θ p
      by_cases ha : pathAcc f t θ p = true <;> by_cases hn : pathVerifCount t p ≤ n <;>
        simp [ha, hn, hp]
  have hsum := Finset.sum_le_sum fun p (_ : p ∈ (Finset.univ : Finset t.Path)) ↦ hterm p
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← acc_eq_sum_pathProb,
    ← haltLe_eq_sum_pathProb, sum_pathProb_eq_one, ← succ_eq_sum_pathProb] at hsum
  linarith

/-- **Appendix B tail decomposition**: for every fixed integer `n`, unconstrained accuracy is at
most the tail probability $\mathbb{P}(N > n)$ plus the stopped success probability
$\mathbb{P}(\mathrm{acc} = 1, N \le n)$. -/
theorem pAcc_le_pNgt_add_pSucc {Θ Y : Type*} {Z : Type u} [Fintype Θ] [Fintype Z]
    (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) (t : Proto Θ Y Z)
    (q : PMF Θ) (n : ℕ) : t.pAcc f G q ≤ t.pNgt f G q n + t.pSucc f G q n := by
  rw [Proto.pAcc_def, Proto.pNgt_def, Proto.pHaltLe_def, Proto.pSucc_def]
  have hle : ∑ θ : Θ, (q θ).toReal * t.acc f G θ ≤
      ∑ θ : Θ, (q θ).toReal * ((1 - t.haltLe f G θ n) + t.succ f G θ n) :=
    Finset.sum_le_sum fun θ _ ↦
      mul_le_mul_of_nonneg_left (acc_le_one_sub_haltLe_add_succ f G t θ n) ENNReal.toReal_nonneg
  simp_rw [mul_add, mul_sub, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    PMF.sum_toReal_eq_one] at hle
  exact hle

end Papers.arxiv_2610_12211

end
