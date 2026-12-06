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

public import Papers.arxiv_2610_12211.GraphEntropy

import PaperLib.InformationTheory.ChannelCapacity.Converse
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Binary-Reply Protocol Lower Bound via Chromatic Entropy and Index Pairing

Formalizes the protocol-to-coloring derandomization and index-pairing lower bound of
Proposition 5 (`\label{prop:general}`) and Appendix I (`\label{app:calls}`) from
`arXiv:2610.12211v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- Finite-mixture derandomization `proto_derand` and the `n = 0` lower bound
  `prop5_ecalls_ge_chromaticEntropy` and `prop5_n0_gap`.
- `kornerEntropy_le_chromaticEntropy` (`H_K(G, q) ≤ H_χ(G, q)`).
- Index-pairing extension (`pairPrior`, `pairIndAcc`) giving `Rn_pair_le_kornerEntropy`,
  `prop5_pair_ecalls_ge`, and `prop5_pair_gap` for arbitrary verification budget `n`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory

namespace Papers.arxiv_2610_12211

universe u

section BasicHelpers

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)


private lemma toReal_pos_of_ne_zero {α : Type*} {p : PMF α} {x : α} (hx : p x ≠ 0) :
    0 < (p x).toReal :=
  ENNReal.toReal_pos hx (p.apply_ne_top x)

private lemma toReal_uniformFintype (X : Type*) [Fintype X] [Nonempty X] (x : X) :
    (PMF.uniformFintype X x).toReal = 1 / (Fintype.card X : ℝ) := by
  rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

private lemma toReal_pmf_map {Y Z : Type*} [Fintype Y] [DecidableEq Z] (p : PMF Y)
    (g : Y → Z) (z : Z) :
    (p.map g z).toReal = ∑ y ∈ Finset.univ.filter (g · = z), (p y).toReal := by
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun y _ ↦ by split_ifs <;> simp [p.apply_ne_top], Finset.sum_filter]
  exact Finset.sum_congr rfl fun y _ ↦ by
    by_cases h : g y = z <;> [simp [h]; simp [h, Ne.symm h]]

private lemma pmf_sum_mul_eq_one_imp {α : Type*} [Fintype α] {μ : PMF α} {g : α → ℝ}
    (hg1 : ∀ a, g a ≤ 1) (hsum : ∑ a : α, (μ a).toReal * g a = 1) {a : α} (ha : μ a ≠ 0) :
    g a = 1 := by
  have hdiff : ∑ a' : α, (μ a').toReal * (1 - g a') = 0 := by
    simp_rw [mul_sub, mul_one, sum_sub_distrib, μ.sum_toReal_eq_one, hsum, sub_self]
  have ht := (sum_eq_zero_iff_of_nonneg fun a' _ ↦
    mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hg1 a'))).mp hdiff a (mem_univ a)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (toReal_pos_of_ne_zero ha).ne')).symm

private lemma pmfEntropyBase_map_le {X Y : Type*} [Fintype X] [Fintype Y] (D : ℕ) (p : PMF X)
    (g : X → Y) :
    pmfEntropyBase D (p.map g) ≤ pmfEntropyBase D p := by
  rw [pmfEntropyBase_def, pmfEntropyBase_def]
  have hle := pmfShannonEntropyReal_map_le p g
  rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def] at hle
  rcases eq_or_ne D 0 with rfl | _
  · simp
  · exact div_le_div_of_nonneg_right hle (Real.log_natCast_nonneg D)

end BasicHelpers

/-! ### Derandomization and Protocol Lower Bound at `n = 0` -/

section ProtocolLowerBound

namespace Proto

/-- Expected number of target verifications along a protocol in world `θ`. -/
def everif {Θ Y Z : Type*} [Fintype Z] (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) :
    Proto Θ Y Z → Θ → ℝ
  | .stop _, _ => 0
  | .verify y next, θ => 1 + ∑ b : Bool, (G (f θ y) b).toReal * everif f G (next b) θ
  | .call K next, θ => ∑ z : Z, (K θ z).toReal * everif f G (next z) θ
  | .rand μ next, θ => ∑ z : Z, (μ z).toReal * everif f G (next z) θ

@[simp] lemma everif_stop {Θ Y Z : Type*} [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) (out : Y) (θ : Θ) :
    everif (Z := Z) f G (.stop out) θ = 0 := by rfl

@[simp] lemma everif_verify {Θ Y Z : Type*} [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) (y : Y) (next : Bool → Proto Θ Y Z) (θ : Θ) :
    everif f G (.verify y next) θ =
      1 + ∑ b : Bool, (G (f θ y) b).toReal * everif f G (next b) θ := by rfl

@[simp] lemma everif_call {Θ Y Z : Type*} [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) (K : DiscreteChannel Θ Z) (next : Z → Proto Θ Y Z)
    (θ : Θ) :
    everif f G (.call K next) θ = ∑ z : Z, (K θ z).toReal * everif f G (next z) θ := by rfl

@[simp] lemma everif_rand {Θ Y Z : Type*} [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) (μ : PMF Z) (next : Z → Proto Θ Y Z) (θ : Θ) :
    everif f G (.rand μ next) θ = ∑ z : Z, (μ z).toReal * everif f G (next z) θ := by rfl

/-- Deterministic binary-reply protocol: no `rand` nodes, and every auxiliary call kernel is
point-mass deterministic in every world. -/
def Det {Θ Y : Type*} : Proto Θ Y Bool → Prop
  | .stop _ => True
  | .verify _ next => Det (next true) ∧ Det (next false)
  | .call K next => (∀ θ : Θ, ∃ b : Bool, K θ = PMF.pure b) ∧ ∀ z : Bool, Det (next z)
  | .rand _ _ => False

end Proto

private def gval {Θ Y : Type*} (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool)
    (a : Y → Θ → ℝ) (cv cc : ℝ) : Proto Θ Y Bool → Θ → ℝ
  | .stop out, θ => a out θ
  | .verify y next, θ => cv + ∑ b : Bool, (G (f θ y) b).toReal * gval f G a cv cc (next b) θ
  | .call K next, θ => cc + ∑ z : Bool, (K θ z).toReal * gval f G a cv cc (next z) θ
  | .rand μ next, θ => ∑ z : Bool, (μ z).toReal * gval f G a cv cc (next z) θ

private lemma acc_eq_gval {Θ Y : Type*} (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) :
    ∀ (t : Proto Θ Y Bool) (θ : Θ),
      t.acc f G θ = gval f G (fun y θ ↦ if f θ y then 1 else 0) 0 0 t θ
  | .stop _, _ => rfl
  | .verify y next, θ => by simp [Proto.acc_verify, gval, acc_eq_gval f G (next _) θ]
  | .call K next, θ => by simp [Proto.acc_call, gval, acc_eq_gval f G (next _) θ]
  | .rand μ next, θ => by simp [Proto.acc_rand, gval, acc_eq_gval f G (next _) θ]

private lemma ecalls_eq_gval {Θ Y : Type*} (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) :
    ∀ (t : Proto Θ Y Bool) (θ : Θ),
      t.ecalls f G θ = gval f G (fun _ _ ↦ 0) 0 1 t θ
  | .stop _, _ => rfl
  | .verify y next, θ => by simp [Proto.ecalls_verify, gval, ecalls_eq_gval f G (next _) θ]
  | .call K next, θ => by simp [Proto.ecalls_call, gval, ecalls_eq_gval f G (next _) θ]
  | .rand μ next, θ => by simp [Proto.ecalls_rand, gval, ecalls_eq_gval f G (next _) θ]

private lemma everif_eq_gval {Θ Y : Type*} (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) :
    ∀ (t : Proto Θ Y Bool) (θ : Θ),
      Proto.everif f G t θ = gval f G (fun _ _ ↦ 0) 1 0 t θ
  | .stop _, _ => rfl
  | .verify y next, θ => by simp [gval, everif_eq_gval f G (next _) θ]
  | .call K next, θ => by simp [gval, everif_eq_gval f G (next _) θ]
  | .rand μ next, θ => by simp [gval, everif_eq_gval f G (next _) θ]

private def lamProd {Θ : Type*} [Fintype Θ] (K : DiscreteChannel Θ Bool) (g : Θ → Bool) : ℝ :=
  ∏ θ : Θ, (K θ (g θ)).toReal

private def detKer {Θ : Type*} (g : Θ → Bool) : DiscreteChannel Θ Bool :=
  fun θ ↦ PMF.pure (g θ)

private lemma lamProd_nonneg {Θ : Type*} [Fintype Θ] (K : DiscreteChannel Θ Bool)
    (g : Θ → Bool) : 0 ≤ lamProd K g :=
  Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

private lemma lamProd_sum {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (K : DiscreteChannel Θ Bool) :
    ∑ g : Θ → Bool, lamProd K g = 1 := by
  dsimp only [lamProd]
  rw [← Fintype.prod_sum (κ := fun _ ↦ Bool) fun θ z ↦ (K θ z).toReal]
  exact Finset.prod_eq_one fun θ _ ↦ (K θ).sum_toReal_eq_one

private lemma lamProd_marg {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (K : DiscreteChannel Θ Bool) (θ : Θ) (F : Bool → ℝ) :
    ∑ g : Θ → Bool, lamProd K g * F (g θ) = ∑ z : Bool, (K θ z).toReal * F z := by
  have h1 (g : Θ → Bool) : lamProd K g * F (g θ) =
      ∏ θ' : Θ, (K θ' (g θ')).toReal * (if θ' = θ then F (g θ') else 1) := by
    dsimp only [lamProd]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ θ fun θ' ↦ F (g θ')]
    simp
  simp_rw [h1]
  rw [← Fintype.prod_sum (κ := fun _ ↦ Bool)
    fun θ' z ↦ (K θ' z).toReal * (if θ' = θ then F z else 1)]
  have h2 (θ' : Θ) : ∑ z : Bool, (K θ' z).toReal * (if θ' = θ then F z else 1) =
      if θ' = θ then ∑ z : Bool, (K θ z).toReal * F z else 1 := by
    by_cases h : θ' = θ
    · subst h; simp
    · simp only [h, ↓reduceIte, mul_one]; exact (K θ').sum_toReal_eq_one
  simp_rw [h2]
  rw [Finset.prod_ite_eq' Finset.univ θ]
  simp

private lemma sum_detKer {Θ : Type*} (g : Θ → Bool) (θ : Θ) (V : Bool → ℝ) :
    ∑ z : Bool, (detKer g θ z).toReal * V z = V (g θ) := by
  cases h : g θ <;> simp [detKer, h]

private lemma mix2 {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {p₁ : ι₁ → ℝ} {p₂ : ι₂ → ℝ}
    (h₁ : ∑ i, p₁ i = 1) (h₂ : ∑ j, p₂ j = 1) (A : ℝ) (B : ι₁ → ℝ) (C : ι₂ → ℝ) :
    ∑ x : ι₁ × ι₂, p₁ x.1 * p₂ x.2 * (A + B x.1 + C x.2) =
      A + ∑ i, p₁ i * B i + ∑ j, p₂ j * C j := by
  have hin (i : ι₁) : ∑ j : ι₂, p₁ i * p₂ j * (A + B i + C j) =
      p₁ i * A + p₁ i * B i + p₁ i * ∑ j : ι₂, p₂ j * C j := by
    have ht (j : ι₂) : p₁ i * p₂ j * (A + B i + C j) =
        p₁ i * (A + B i) * p₂ j + p₁ i * (p₂ j * C j) := by ring
    simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum, h₂]
    ring
  rw [Fintype.sum_prod_type]
  simp_rw [hin, Finset.sum_add_distrib, ← Finset.sum_mul, h₁]
  ring

private lemma derand_aux {Θ : Type u} {Y : Type*} [Finite Θ] :
    ∀ t : Proto Θ Y Bool,
      ∃ (ι : Type u) (_ : Fintype ι) (p : ι → ℝ) (ts : ι → Proto Θ Y Bool),
        (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
        (∀ i, (ts i).Det ∧ (ts i).vdepth ≤ t.vdepth ∧ (ts i).qdepth ≤ t.qdepth) ∧
        ∀ (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) (a : Y → Θ → ℝ) (cv cc : ℝ)
          (θ : Θ), gval f G a cv cc t θ = ∑ i, p i * gval f G a cv cc (ts i) θ
  | .stop out =>
      ⟨PUnit.{u + 1}, inferInstance, fun _ ↦ 1, fun _ ↦ .stop out, fun _ ↦ zero_le_one,
        by simp, fun _ ↦ ⟨trivial, le_rfl, le_rfl⟩, fun _ _ _ _ _ _ ↦ by simp⟩
  | .verify y next => by
      obtain ⟨ι₁, _, p₁, ts₁, hp₁0, hp₁1, hts₁, hg₁⟩ := derand_aux (next true)
      obtain ⟨ι₂, _, p₂, ts₂, hp₂0, hp₂1, hts₂, hg₂⟩ := derand_aux (next false)
      refine ⟨ι₁ × ι₂, inferInstance, fun x ↦ p₁ x.1 * p₂ x.2,
        fun x ↦ .verify y fun b ↦ bif b then ts₁ x.1 else ts₂ x.2,
        fun x ↦ mul_nonneg (hp₁0 x.1) (hp₂0 x.2), ?_, ?_, ?_⟩
      · simpa using mix2 hp₁1 hp₂1 1 (fun _ ↦ 0) (fun _ ↦ 0)
      · intro x
        obtain ⟨hd₁, hv₁, hq₁⟩ := hts₁ x.1
        obtain ⟨hd₂, hv₂, hq₂⟩ := hts₂ x.2
        refine ⟨⟨hd₁, hd₂⟩, ?_, ?_⟩
        · simp only [Proto.vdepth_verify, Bool.cond_true, Bool.cond_false]
          exact Nat.add_le_add_left (max_le_max hv₁ hv₂) 1
        · simp only [Proto.qdepth_verify, Bool.cond_true, Bool.cond_false]
          exact max_le_max hq₁ hq₂
      · intro f G a cv cc θ
        have e (x : ι₁ × ι₂) :
            gval f G a cv cc (.verify y fun b ↦ bif b then ts₁ x.1 else ts₂ x.2) θ =
              cv + (G (f θ y) true).toReal * gval f G a cv cc (ts₁ x.1) θ +
                (G (f θ y) false).toReal * gval f G a cv cc (ts₂ x.2) θ := by
          simp only [gval, Fintype.sum_bool, Bool.cond_true, Bool.cond_false]; ring
        simp_rw [e]
        rw [mix2 hp₁1 hp₂1 cv
          (fun i ↦ (G (f θ y) true).toReal * gval f G a cv cc (ts₁ i) θ)
          (fun j ↦ (G (f θ y) false).toReal * gval f G a cv cc (ts₂ j) θ)]
        simp only [gval, Fintype.sum_bool, hg₁ f G a cv cc θ, hg₂ f G a cv cc θ, Finset.mul_sum]
        rw [add_assoc]; congr 2 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
  | .call K next => by
      classical
      let _ : Fintype Θ := Fintype.ofFinite Θ
      obtain ⟨ι₁, _, p₁, ts₁, hp₁0, hp₁1, hts₁, hg₁⟩ := derand_aux (next true)
      obtain ⟨ι₂, _, p₂, ts₂, hp₂0, hp₂1, hts₂, hg₂⟩ := derand_aux (next false)
      have hp12 : ∑ x : ι₁ × ι₂, p₁ x.1 * p₂ x.2 = 1 := by
        simpa using mix2 hp₁1 hp₂1 1 (fun _ ↦ 0) (fun _ ↦ 0)
      refine ⟨(Θ → Bool) × (ι₁ × ι₂), inferInstance, fun x ↦ lamProd K x.1 * (p₁ x.2.1 * p₂ x.2.2),
        fun x ↦ .call (detKer x.1) fun z ↦ bif z then ts₁ x.2.1 else ts₂ x.2.2,
        fun x ↦ mul_nonneg (lamProd_nonneg K x.1) (mul_nonneg (hp₁0 x.2.1) (hp₂0 x.2.2)),
        ?_, ?_, ?_⟩
      · rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, hp12, mul_one]
        exact lamProd_sum K
      · intro x
        obtain ⟨hd₁, hv₁, hq₁⟩ := hts₁ x.2.1
        obtain ⟨hd₂, hv₂, hq₂⟩ := hts₂ x.2.2
        refine ⟨⟨fun θ ↦ ⟨x.1 θ, rfl⟩, fun z ↦ by cases z <;> assumption⟩, ?_, ?_⟩
        · rw [Proto.vdepth_call]
          refine Finset.sup_le fun z _ ↦ ?_
          cases z
          · exact hv₂.trans (Finset.le_sup (f := fun z ↦ (next z).vdepth) (Finset.mem_univ false))
          · exact hv₁.trans (Finset.le_sup (f := fun z ↦ (next z).vdepth) (Finset.mem_univ true))
        · rw [Proto.qdepth_call]
          refine Nat.add_le_add_left (Finset.sup_le fun z _ ↦ ?_) 1
          cases z
          · exact hq₂.trans (Finset.le_sup (f := fun z ↦ (next z).qdepth) (Finset.mem_univ false))
          · exact hq₁.trans (Finset.le_sup (f := fun z ↦ (next z).qdepth) (Finset.mem_univ true))
      · intro f G a cv cc θ
        have e (g : Θ → Bool) : ∑ x : ι₁ × ι₂, p₁ x.1 * p₂ x.2 *
            gval f G a cv cc (.call (detKer g) fun z ↦ bif z then ts₁ x.1 else ts₂ x.2) θ =
              cc + gval f G a cv cc (next (g θ)) θ := by
          have e1 (x : ι₁ × ι₂) :
              gval f G a cv cc (.call (detKer g) fun z ↦ bif z then ts₁ x.1 else ts₂ x.2) θ =
                cc + (detKer g θ true).toReal * gval f G a cv cc (ts₁ x.1) θ +
                  (detKer g θ false).toReal * gval f G a cv cc (ts₂ x.2) θ := by
            simp only [gval, Fintype.sum_bool, Bool.cond_true, Bool.cond_false]; ring
          simp_rw [e1]
          rw [mix2 hp₁1 hp₂1 cc
            (fun i ↦ (detKer g θ true).toReal * gval f G a cv cc (ts₁ i) θ)
            (fun j ↦ (detKer g θ false).toReal * gval f G a cv cc (ts₂ j) θ)]
          have e2 :
              ∑ i : ι₁, p₁ i * ((detKer g θ true).toReal * gval f G a cv cc (ts₁ i) θ) +
                ∑ j : ι₂, p₂ j * ((detKer g θ false).toReal * gval f G a cv cc (ts₂ j) θ) =
                  ∑ z : Bool, (detKer g θ z).toReal * gval f G a cv cc (next z) θ := by
            rw [Fintype.sum_bool, hg₁ f G a cv cc θ, hg₂ f G a cv cc θ, Finset.mul_sum,
              Finset.mul_sum]
            congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
          rw [add_assoc, e2, sum_detKer g θ fun z ↦ gval f G a cv cc (next z) θ]
        rw [Fintype.sum_prod_type]
        simp_rw [mul_assoc, ← Finset.mul_sum, ← mul_assoc, e]
        rw [lamProd_marg K θ fun z ↦ cc + gval f G a cv cc (next z) θ]
        simp only [gval, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
          (K θ).sum_toReal_eq_one, one_mul]
  | .rand μ next => by
      obtain ⟨ι₁, _, p₁, ts₁, hp₁0, hp₁1, hts₁, hg₁⟩ := derand_aux (next true)
      obtain ⟨ι₂, _, p₂, ts₂, hp₂0, hp₂1, hts₂, hg₂⟩ := derand_aux (next false)
      have hle (z : Bool) : (next z).vdepth ≤ (Proto.rand μ next).vdepth := by
        rw [Proto.vdepth_rand]
        exact Finset.le_sup (f := fun z' ↦ (next z').vdepth) (Finset.mem_univ z)
      have hleq (z : Bool) : (next z).qdepth ≤ (Proto.rand μ next).qdepth := by
        rw [Proto.qdepth_rand]
        exact Finset.le_sup (f := fun z' ↦ (next z').qdepth) (Finset.mem_univ z)
      refine ⟨ι₁ ⊕ ι₂, inferInstance,
        Sum.elim (fun i ↦ (μ true).toReal * p₁ i) (fun j ↦ (μ false).toReal * p₂ j),
        Sum.elim ts₁ ts₂, ?_, ?_, ?_, ?_⟩
      · rintro (i | j)
        · exact mul_nonneg ENNReal.toReal_nonneg (hp₁0 i)
        · exact mul_nonneg ENNReal.toReal_nonneg (hp₂0 j)
      · rw [Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum, hp₁1, hp₂1, mul_one]
        have := μ.sum_toReal_eq_one; rwa [Fintype.sum_bool] at this
      · rintro (i | j)
        · obtain ⟨hd, hv, hq⟩ := hts₁ i
          exact ⟨hd, hv.trans (hle true), hq.trans (hleq true)⟩
        · obtain ⟨hd, hv, hq⟩ := hts₂ j
          exact ⟨hd, hv.trans (hle false), hq.trans (hleq false)⟩
      · intro f G a cv cc θ
        rw [Fintype.sum_sum_type]
        simp only [gval, Fintype.sum_bool, Sum.elim_inl, Sum.elim_inr, hg₁ f G a cv cc θ,
          hg₂ f G a cv cc θ, Finset.mul_sum, mul_assoc]

/-- Finite-mixture derandomization: every binary-reply protocol is a finite convex combination of
deterministic protocols without larger `vdepth` or `qdepth`, matching `ecalls`, `acc`, and
`everif` pointwise in every world. -/
theorem proto_derand {Θ Y : Type*} [Finite Θ] (t : Proto Θ Y Bool) :
    ∃ (m : ℕ) (p : Fin m → ℝ) (ts : Fin m → Proto Θ Y Bool),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
      (∀ i, (ts i).Det ∧ (ts i).vdepth ≤ t.vdepth ∧ (ts i).qdepth ≤ t.qdepth) ∧
      ∀ (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) (θ : Θ),
        t.ecalls f G θ = ∑ i, p i * (ts i).ecalls f G θ ∧
        t.acc f G θ = ∑ i, p i * (ts i).acc f G θ ∧
        Proto.everif f G t θ = ∑ i, p i * Proto.everif f G (ts i) θ := by
  obtain ⟨ι, _, p, ts, hp0, hp1, hts, hg⟩ := derand_aux t
  let e := (Fintype.equivFin ι).symm
  have hsum (F : ι → ℝ) : ∑ k : Fin (Fintype.card ι), F (e k) = ∑ i : ι, F i := Equiv.sum_comp e F
  refine ⟨Fintype.card ι, fun k ↦ p (e k), fun k ↦ ts (e k), fun k ↦ hp0 (e k),
    (hsum p).trans hp1, fun k ↦ hts (e k), fun f G θ ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [ecalls_eq_gval, hg, ← hsum fun i ↦ p i * gval f G _ _ _ (ts i) θ]
    simp only [ecalls_eq_gval]
  · rw [acc_eq_gval, hg, ← hsum fun i ↦ p i * gval f G _ _ _ (ts i) θ]
    simp only [acc_eq_gval]
  · rw [everif_eq_gval, hg, ← hsum fun i ↦ p i * gval f G _ _ _ (ts i) θ]
    simp only [everif_eq_gval]

private def detReply {X : Type*} (K : DiscreteChannel X Bool) (x : X) : Bool :=
  decide (K x true = 1)

private def dpath {X Y : Type*} (f : X → Y → Bool) : Proto X Y Bool → X → List Bool
  | .stop _, _ => []
  | .verify y next, x => f x y :: dpath f (next (f x y)) x
  | .call K next, x => detReply K x :: dpath f (next (detReply K x)) x
  | .rand _ _, _ => []

private def dout {X Y : Type*} (f : X → Y → Bool) : Proto X Y Bool → X → Y
  | .stop out, _ => out
  | .verify y next, x => dout f (next (f x y)) x
  | .call K next, x => dout f (next (detReply K x)) x
  | .rand _ next, x => dout f (next true) x

private lemma sum_detReply {X : Type*} {K : DiscreteChannel X Bool} {x : X}
    (hdet : ∃ b : Bool, K x = PMF.pure b) (F : Bool → ℝ) :
    ∑ z : Bool, (K x z).toReal * F z = F (detReply K x) := by
  obtain ⟨b, hb⟩ := hdet
  have hrep : detReply K x = b := by
    cases b <;> simp [detReply, hb, PMF.pure_apply]
  rw [hrep, hb, Fintype.sum_bool]
  cases b <;> simp

private lemma sum_exactVerifier (a : Bool) (F : Bool → ℝ) :
    ∑ b : Bool, (exactVerifier a b).toReal * F b = F a := by
  rw [Fintype.sum_bool]
  cases a <;> simp

private lemma len_dpath {X Y : Type*} (f : X → Y → Bool) :
    ∀ t : Proto X Y Bool, t.Det → ∀ x : X,
      t.ecalls f exactVerifier x + Proto.everif f exactVerifier t x = (dpath f t x).length
  | .stop _, _, _ => by simp [dpath]
  | .verify y next, hd, x => by
      have ih := len_dpath f (next (f x y)) (by cases h : f x y <;> [exact hd.2; exact hd.1]) x
      simp only [Proto.ecalls_verify, Proto.everif_verify, sum_exactVerifier, dpath,
        List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
  | .call K next, hd, x => by
      have ih := len_dpath f (next (detReply K x)) (hd.2 _) x
      simp only [Proto.ecalls_call, Proto.everif_call, sum_detReply (hd.1 x), dpath,
        List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
  | .rand _ _, hd, _ => hd.elim

private lemma acc_det {X Y : Type*} (f : X → Y → Bool) :
    ∀ t : Proto X Y Bool, t.Det → ∀ x : X,
      t.acc f exactVerifier x = if f x (dout f t x) then 1 else 0
  | .stop _, _, _ => rfl
  | .verify y next, hd, x => by
      simp only [Proto.acc_verify, dout, sum_exactVerifier]
      exact acc_det f (next (f x y)) (by cases h : f x y <;> [exact hd.2; exact hd.1]) x
  | .call K next, hd, x => by
      simp only [Proto.acc_call, dout, sum_detReply (hd.1 x)]
      exact acc_det f (next (detReply K x)) (hd.2 _) x
  | .rand _ _, hd, _ => hd.elim

private lemma dpath_prefix {X Y : Type*} (f : X → Y → Bool) :
    ∀ t : Proto X Y Bool, t.Det → ∀ x x' : X,
      dpath f t x <+: dpath f t x' → dpath f t x = dpath f t x' ∧ dout f t x = dout f t x'
  | .stop _, _, _, _, _ => ⟨rfl, rfl⟩
  | .verify y next, hd, x, x', h => by
      simp only [dpath, List.cons_prefix_cons] at h
      obtain ⟨hb, hr⟩ := h
      simp only [dpath, dout]; rw [← hb] at hr ⊢
      obtain ⟨e1, e2⟩ := dpath_prefix f (next (f x y))
        (by cases hxy : f x y <;> [exact hd.2; exact hd.1]) x x' hr
      exact ⟨by rw [e1], e2⟩
  | .call K next, hd, x, x', h => by
      simp only [dpath, List.cons_prefix_cons] at h
      obtain ⟨hb, hr⟩ := h
      simp only [dpath, dout]; rw [← hb] at hr ⊢
      obtain ⟨e1, e2⟩ := dpath_prefix f (next (detReply K x)) (hd.2 _) x x' hr
      exact ⟨by rw [e1], e2⟩
  | .rand _ _, hd, _, _, _ => hd.elim

private lemma accepted_of_acc {X Y : Type*} {f : X → Y → Bool} {t : Proto X Y Bool}
    (hd : t.Det) {x : X} (h : t.acc f exactVerifier x = 1) : f x (dout f t x) = true := by
  rw [acc_det f t hd x] at h
  by_contra h'
  rw [ite_eq_right_iff.mpr fun ht ↦ absurd ht h'] at h
  exact zero_ne_one h

private lemma everif_le_vdepth {X Y : Type*} (f : X → Y → Bool) :
    ∀ (t : Proto X Y Bool) (x : X), Proto.everif f exactVerifier t x ≤ t.vdepth
  | .stop _, _ => by simp
  | .verify y next, x => by
      simp only [Proto.everif_verify, Proto.vdepth_verify, sum_exactVerifier, Nat.cast_add,
        Nat.cast_one]
      have hb : (next (f x y)).vdepth ≤ max (next true).vdepth (next false).vdepth := by
        cases f x y <;> simp
      linarith [everif_le_vdepth f (next (f x y)) x,
        (by exact_mod_cast hb : ((next (f x y)).vdepth : ℝ) ≤
          (max (next true).vdepth (next false).vdepth : ℕ))]
  | .call K next, x => by
      simp only [Proto.everif_call, Proto.vdepth_call]
      refine (K x).sum_toReal_mul_le Finset.univ (Nat.cast_nonneg _) fun z _ ↦ ?_
      refine (everif_le_vdepth f (next z) x).trans ?_
      exact_mod_cast Finset.le_sup (f := fun z ↦ (next z).vdepth) (Finset.mem_univ z)
  | .rand μ next, x => by
      simp only [Proto.everif_rand, Proto.vdepth_rand]
      refine μ.sum_toReal_mul_le Finset.univ (Nat.cast_nonneg _) fun z _ ↦ ?_
      refine (everif_le_vdepth f (next z) x).trans ?_
      exact_mod_cast Finset.le_sup (f := fun z ↦ (next z).vdepth) (Finset.mem_univ z)

private lemma det_slice_entropy_bound {Θ X Y : Type*} [Fintype Θ] [Fintype Y]
    (q : PMF Θ) (f : X → Y → Bool) (t : Proto X Y Bool) (hd : t.Det) (e : Θ → X) :
    coloringEntropy q (fun v ↦ dout f t (e v)) - t.vdepth ≤
      ∑ v : Θ, (q v).toReal * t.ecalls f exactVerifier (e v) := by
  classical
  let g : Θ → List Bool := fun v ↦ dpath f t (e v)
  let S : Finset (List Bool) := Finset.univ.image g
  let gS : Θ → S := fun v ↦ ⟨g v, Finset.mem_image_of_mem g (Finset.mem_univ v)⟩
  have hpf : IsPrefixFreeCode (fun w : S ↦ w.1) :=
    isPrefixFreeCode_iff_forall_prefix.mpr fun w₁ w₂ hpre ↦ by
      obtain ⟨v₁, _, hv₁⟩ := Finset.mem_image.mp w₁.2
      obtain ⟨v₂, _, hv₂⟩ := Finset.mem_image.mp w₂.2
      have hd_pre : dpath f t (e v₁) <+: dpath f t (e v₂) := by simpa [g, hv₁, hv₂] using hpre
      exact Subtype.ext (by rw [← hv₁, ← hv₂]; exact (dpath_prefix f t hd _ _ hd_pre).1)
  have hshannon := hpf.pmfEntropyBase_le_expectedCodeLength (by decide : 2 ≤ Fintype.card Bool)
    (q.map gS)
  simp only [Fintype.card_bool] at hshannon
  have hlen : expectedCodeLength (q.map gS) (fun w : S ↦ w.1.length) =
      ∑ v : Θ, (q v).toReal * (g v).length := by
    rw [expectedCodeLength_def]
    simp_rw [toReal_pmf_map]
    rw [← Finset.sum_fiberwise Finset.univ gS (fun v ↦ (q v).toReal * ((g v).length : ℝ))]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hgw := congrArg Subtype.val (Finset.mem_filter.mp hv).2
    dsimp [gS] at hgw; rw [hgw]
  have hcol_le : coloringEntropy q (fun v ↦ dout f t (e v)) ≤ pmfEntropyBase 2 (q.map gS) := by
    rw [coloringEntropy_def]
    have hne : Nonempty Θ := q.support_nonempty.elim fun θ _ ↦ ⟨θ⟩
    let φ : S → Y := fun w ↦
      if hw : ∃ v : Θ, gS v = w then dout f t (e (Classical.choose hw))
      else dout f t (e (Classical.arbitrary Θ))
    have hcomp : φ ∘ gS = fun v ↦ dout f t (e v) := by
      funext v; dsimp only [Function.comp_def, φ]
      have hex : ∃ v' : Θ, gS v' = gS v := ⟨v, rfl⟩
      rw [dite_eq_left hex]
      have hdg : dpath f t (e (Classical.choose hex)) = dpath f t (e v) :=
        congrArg Subtype.val (Classical.choose_spec hex)
      exact (dpath_prefix f t hd _ _ (hdg ▸ List.prefix_refl _)).2
    rw [← hcomp, ← PMF.map_comp]
    exact pmfEntropyBase_map_le 2 (q.map gS) φ
  have hlen_eq : ∑ v : Θ, (q v).toReal * (g v).length =
      ∑ v : Θ, (q v).toReal * t.ecalls f exactVerifier (e v) +
        ∑ v : Θ, (q v).toReal * Proto.everif f exactVerifier t (e v) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← mul_add, ← len_dpath f t hd (e v)]
  have hverif : ∑ v : Θ, (q v).toReal * Proto.everif f exactVerifier t (e v) ≤ t.vdepth :=
    q.sum_toReal_mul_le Finset.univ (Nat.cast_nonneg _) fun v _ ↦ everif_le_vdepth f t (e v)
  linarith

private lemma derand_lower_support {X Y : Type*} [Fintype X]
    {f : X → Y → Bool} (t : Proto X Y Bool) (q : PMF X) (hzero : t.pAcc f exactVerifier q = 1)
    (r : X → ℝ) (L : ℝ)
    (h : ∀ s : Proto X Y Bool, s.Det → s.vdepth ≤ t.vdepth →
      (∀ x ∈ q.support, s.acc f exactVerifier x = 1) →
      L ≤ ∑ x : X, r x * s.ecalls f exactVerifier x) :
    L ≤ ∑ x : X, r x * t.ecalls f exactVerifier x := by
  obtain ⟨m, p, ts, hp0, hp1, hts, heq⟩ := proto_derand t
  have hacc_q : ∀ x ∈ q.support, t.acc f exactVerifier x = 1 := by
    intro x hx
    rw [Proto.pAcc_def] at hzero
    exact pmf_sum_mul_eq_one_imp
      (fun x' ↦ by rw [← Proto.succ_eq_acc_of_vdepth_le f exactVerifier le_rfl x']
                   exact Proto.succ_le_one f exactVerifier t x' t.vdepth)
      hzero ((q.mem_support_iff x).mp hx)
  have hacc : ∀ i : Fin m, 0 < p i → ∀ x ∈ q.support, (ts i).acc f exactVerifier x = 1 := by
    intro i hi x hx
    have h1 := (heq f exactVerifier x).2.1
    rw [hacc_q x hx] at h1
    have ht : ∑ j : Fin m, p j * (ts j).acc f exactVerifier x = 1 := h1.symm
    have hle1 (j : Fin m) : (ts j).acc f exactVerifier x ≤ 1 := by
      rw [← Proto.succ_eq_acc_of_vdepth_le f exactVerifier le_rfl x]
      exact Proto.succ_le_one f exactVerifier (ts j) x (ts j).vdepth
    have hdiff : ∑ j : Fin m, p j * (1 - (ts j).acc f exactVerifier x) = 0 := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hp1, ht, sub_self]
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hp0 j) (sub_nonneg.mpr (hle1 j))).mp hdiff i (Finset.mem_univ i)
    linarith [(mul_eq_zero.mp hj).resolve_left hi.ne']
  have hsum : ∑ x : X, r x * t.ecalls f exactVerifier x =
      ∑ i : Fin m, p i * ∑ x : X, r x * (ts i).ecalls f exactVerifier x := by
    simp_rw [fun x ↦ (heq f exactVerifier x).1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hsum]
  calc L = ∑ i : Fin m, p i * L := by rw [← Finset.sum_mul, hp1, one_mul]
    _ ≤ ∑ i : Fin m, p i * ∑ x : X, r x * (ts i).ecalls f exactVerifier x := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rcases (hp0 i).eq_or_lt with h0 | hpos
        · rw [← h0, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left
            (h (ts i) (hts i).1 (hts i).2.1 (hacc i hpos)) hpos.le

private lemma chromaticEntropy_le_coloringEntropy_on_support {Θ : Type*} [Fintype Θ]
    (G : SimpleGraph Θ) (q : PMF Θ) (c₀ : Θ → GraphIndSet G)
    (hmem : ∀ θ ∈ q.support, θ ∈ (c₀ θ).1) :
    chromaticEntropy G q ≤ coloringEntropy q c₀ := by
  classical
  let c : Θ → GraphIndSet G ⊕ Θ := fun θ ↦
    if θ ∈ q.support then Sum.inl (c₀ θ) else Sum.inr θ
  have hprop : SimpleGraph.IsProperColoring G c := by
    rw [SimpleGraph.isProperColoring_def]
    intro u v huv heq
    by_cases hu : u ∈ q.support <;> by_cases hv : v ∈ q.support
    · have hcu : c u = Sum.inl (c₀ u) := ite_eq_left hu
      have hcv : c v = Sum.inl (c₀ v) := ite_eq_left hv
      rw [hcu, hcv] at heq
      have hvu : v ∈ (c₀ u).1 := (Sum.inl.inj heq) ▸ hmem v hv
      exact (c₀ u).2 (hmem u hu) hvu huv.ne huv
    · have hcu : c u = Sum.inl (c₀ u) := ite_eq_left hu
      have hcv : c v = Sum.inr v := ite_eq_right hv
      rw [hcu, hcv] at heq; exact absurd heq (by simp)
    · have hcu : c u = Sum.inr u := ite_eq_right hu
      have hcv : c v = Sum.inl (c₀ v) := ite_eq_left hv
      rw [hcu, hcv] at heq; exact absurd heq (by simp)
    · have hcu : c u = Sum.inr u := ite_eq_right hu
      have hcv : c v = Sum.inr v := ite_eq_right hv
      rw [hcu, hcv] at heq; exact huv.ne (Sum.inr.inj heq)
  refine (chromaticEntropy_le_coloringEntropy G q hprop).trans_eq ?_
  rw [coloringEntropy_eq_pointwise, coloringEntropy_eq_pointwise]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  by_cases hθ : θ ∈ q.support
  · congr 2
    have hsum1 : ∑ θ' ∈ Finset.univ.filter (c · = c θ), (q θ').toReal =
        ∑ θ' ∈ Finset.univ.filter (fun θ' ↦ θ' ∈ q.support ∧ c₀ θ' = c₀ θ), (q θ').toReal := by
      refine Finset.sum_congr (by
        ext θ'
        by_cases h' : θ' ∈ q.support
        · have hcθ : c θ = Sum.inl (c₀ θ) := ite_eq_left hθ
          have hcθ' : c θ' = Sum.inl (c₀ θ') := ite_eq_left h'
          simp [hcθ, hcθ', (q.mem_support_iff θ').mp h']
        · have hcθ : c θ = Sum.inl (c₀ θ) := ite_eq_left hθ
          have hcθ' : c θ' = Sum.inr θ' := ite_eq_right h'
          simp [hcθ, hcθ', (q.apply_eq_zero_iff θ').mpr h']) fun _ _ ↦ rfl
    have hsum2 : ∑ θ' ∈ Finset.univ.filter (c₀ · = c₀ θ), (q θ').toReal =
        ∑ θ' ∈ Finset.univ.filter (fun θ' ↦ θ' ∈ q.support ∧ c₀ θ' = c₀ θ), (q θ').toReal := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun θ' _ ↦ ?_
      by_cases h' : θ' ∈ q.support
      · simp [h']
      · have hq0 : q θ' = 0 := (q.apply_eq_zero_iff θ').mpr h'
        simp [h', hq0]
    rw [hsum1, hsum2]
  · simp [(q.apply_eq_zero_iff θ).mpr hθ]

/-- General verification-budget lower bound at zero error:
`chromaticEntropy G q - t.vdepth ≤ t.pEcalls (graphIndAcc G) exactVerifier q`. -/
theorem prop5_ecalls_sub_vdepth_ge_chromaticEntropy {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (G : SimpleGraph Θ) (q : PMF Θ) (t : Proto Θ (GraphIndSet G) Bool)
    (hzero : t.pAcc (graphIndAcc G) exactVerifier q = 1) :
    chromaticEntropy G q - t.vdepth ≤ t.pEcalls (graphIndAcc G) exactVerifier q := by
  rw [Proto.pEcalls_def]
  refine derand_lower_support t q hzero (fun θ ↦ (q θ).toReal) (chromaticEntropy G q - t.vdepth)
    fun s hd hvs hacc ↦ ?_
  have hmem : ∀ θ ∈ q.support, θ ∈ (dout (graphIndAcc G) s θ).1 := fun θ hθ ↦ by
    simpa [graphIndAcc_eq_true] using accepted_of_acc hd (hacc θ hθ)
  have hcol := chromaticEntropy_le_coloringEntropy_on_support G q (dout (graphIndAcc G) s) hmem
  have hslice := det_slice_entropy_bound q (graphIndAcc G) s hd id
  have hvs' : (s.vdepth : ℝ) ≤ t.vdepth := by exact_mod_cast hvs
  dsimp only [id] at hslice
  linarith

/-- Protocol lower bound at `n = 0`: every zero-error binary-reply protocol with `vdepth = 0`
makes at least `chromaticEntropy G q` expected auxiliary calls. -/
theorem prop5_ecalls_ge_chromaticEntropy {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (G : SimpleGraph Θ) (q : PMF Θ) (t : Proto Θ (GraphIndSet G) Bool)
    (hv : t.vdepth = 0) (hzero : t.pAcc (graphIndAcc G) exactVerifier q = 1) :
    chromaticEntropy G q ≤ t.pEcalls (graphIndAcc G) exactVerifier q := by
  have h := prop5_ecalls_sub_vdepth_ge_chromaticEntropy G q t hzero
  rw [hv, Nat.cast_zero, sub_zero] at h
  exact h

/-- Equivalent pointwise-acceptance form of the `n = 0` lower bound on `q.support`. -/
theorem prop5_ecalls_ge_chromaticEntropy_of_acc {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (G : SimpleGraph Θ) (q : PMF Θ) (t : Proto Θ (GraphIndSet G) Bool)
    (hv : t.vdepth = 0) (hzero : ∀ θ ∈ q.support, t.acc (graphIndAcc G) exactVerifier θ = 1) :
    chromaticEntropy G q ≤ t.pEcalls (graphIndAcc G) exactVerifier q := by
  refine prop5_ecalls_ge_chromaticEntropy G q t hv ?_
  rw [Proto.pAcc_def]
  have heq : ∑ θ : Θ, (q θ).toReal * t.acc (graphIndAcc G) exactVerifier θ =
      ∑ θ : Θ, (q θ).toReal := by
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    by_cases hθ : θ ∈ q.support
    · rw [hzero θ hθ, mul_one]
    · simp [(q.apply_eq_zero_iff θ).mpr hθ]
  exact heq.trans q.sum_toReal_eq_one

/-- Combined `n = 0` gap: for every zero-error protocol with `vdepth = 0`,
`chromaticEntropy G q - kornerEntropy G q ≤ E[Q] - R₀(q, 1)`. -/
theorem prop5_n0_gap {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (G : SimpleGraph Θ) (q : PMF Θ) (t : Proto Θ (GraphIndSet G) Bool)
    (hv : t.vdepth = 0) (hzero : t.pAcc (graphIndAcc G) exactVerifier q = 1) :
    chromaticEntropy G q - kornerEntropy G q ≤
      t.pEcalls (graphIndAcc G) exactVerifier q - Rn (graphIndAcc G) 0 q 1 := by
  have h1 := prop5_ecalls_ge_chromaticEntropy G q t hv hzero
  rw [Rn_zero_eq_kornerEntropy G q]
  linarith

/-- Chromatic entropy always dominates Körner's graph entropy:
`kornerEntropy G q ≤ chromaticEntropy G q`. -/
theorem kornerEntropy_le_chromaticEntropy {Θ : Type*} [Fintype Θ]
    (G : SimpleGraph Θ) (q : PMF Θ) :
    kornerEntropy G q ≤ chromaticEntropy G q := by
  classical
  obtain ⟨c, hc, hce⟩ := chromaticEntropy_attained G q
  rw [SimpleGraph.isProperColoring_def] at hc
  rw [hce, coloringEntropy_eq_sum]
  let indOf (k : Θ) : GraphIndSet G :=
    ⟨Finset.univ.filter (c · = k), fun u hu v hv _ hadj ↦ by
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
      exact hc hadj (hu.trans hv.symm)⟩
  let a : Θ → ℝ := fun θ ↦ (q.map c (c θ)).toReal
  have ha_stab : a ∈ PaperLib.SimpleGraph.stableSetPolytope G := by
    refine (mem_stableSetPolytope_iff G a).mpr ⟨(q.map c).map indOf, fun θ ↦ ?_⟩
    dsimp only [a]
    have hmem_iff (k : Θ) : θ ∈ (indOf k).1 ↔ c θ = k := by simp [indOf]
    have hsum_eq2 : ∑ k : Θ, (q.map c k).toReal * (if θ ∈ (indOf k).1 then 1 else 0) =
        (q.map c (c θ)).toReal := by
      simp_rw [hmem_iff, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      exact ite_eq_left (Finset.mem_univ _)
    rw [← hsum_eq2, ← Finset.sum_fiberwise Finset.univ indOf
      (fun k ↦ (q.map c k).toReal * if θ ∈ (indOf k).1 then 1 else 0)]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [toReal_pmf_map, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [(Finset.mem_filter.mp hk).2]
  have hapos (θ : Θ) (hθ : θ ∈ q.support) : 0 < a θ := by
    dsimp [a]
    rw [toReal_pmf_map]
    have hqθ : 0 < (q θ).toReal := toReal_pos_of_ne_zero ((q.mem_support_iff θ).mp hθ)
    exact lt_of_lt_of_le hqθ (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ θ, rfl⟩))
  refine (kornerEntropy_le_of_mem G q ha_stab hapos).trans_eq ?_
  rw [← Finset.sum_fiberwise Finset.univ c fun θ ↦ (q θ).toReal * Real.logb 2 (1 / a θ)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have heq : ∑ θ ∈ Finset.univ.filter (c · = k), (q θ).toReal * Real.logb 2 (1 / a θ) =
      (∑ θ ∈ Finset.univ.filter (c · = k), (q θ).toReal) *
        Real.logb 2 (1 / (q.map c k).toReal) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun θ hθ ↦ ?_
    have hck : c θ = k := (Finset.mem_filter.mp hθ).2
    dsimp only [a]; rw [hck]
  rw [heq, toReal_pmf_map]

end ProtocolLowerBound

/-! ### Index-Pairing Extension to Every `n` -/

section IndexPairing

/-- Paired prior `q × uniform(Fin (n + 1))` on `Θ × Fin (n + 1)`. -/
def pairPrior {Θ : Type*} (q : PMF Θ) (n : ℕ) : PMF (Θ × Fin (n + 1)) :=
  q.prod (PMF.uniformFintype (Fin (n + 1)))

lemma pairPrior_def {Θ : Type*} (q : PMF Θ) (n : ℕ) :
    pairPrior q n = q.prod (PMF.uniformFintype (Fin (n + 1))) := by rfl

@[simp] lemma pairPrior_apply {Θ : Type*} (q : PMF Θ) (n : ℕ) (v : Θ)
    (w : Fin (n + 1)) :
    pairPrior q n (v, w) = q v * PMF.uniformFintype (Fin (n + 1)) w :=
  PMF.prod_apply q (PMF.uniformFintype (Fin (n + 1))) (v, w)

lemma pairPrior_toReal {Θ : Type*} (q : PMF Θ) (n : ℕ) (v : Θ) (w : Fin (n + 1)) :
    (pairPrior q n (v, w)).toReal = (q v).toReal / ((n : ℝ) + 1) := by
  rw [pairPrior_apply, ENNReal.toReal_mul, toReal_uniformFintype, Fintype.card_fin]
  push_cast; ring

lemma mem_pairPrior_support_iff {Θ : Type*} (q : PMF Θ) (n : ℕ) (v : Θ)
    (w : Fin (n + 1)) :
    (v, w) ∈ (pairPrior q n).support ↔ v ∈ q.support := by
  rw [PMF.mem_support_iff, PMF.mem_support_iff, pairPrior_apply]
  have hunif : PMF.uniformFintype (Fin (n + 1)) w ≠ 0 := by
    rw [PMF.uniformFintype_apply]
    simp [Fintype.card_fin]
  rw [ne_eq, mul_eq_zero, not_or]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hunif⟩⟩

lemma pairPrior_map_fst {Θ : Type*} (q : PMF Θ) (n : ℕ) :
    (pairPrior q n).map Prod.fst = q := by
  ext v
  rw [PMF.map_fst_apply_fintype]
  have hsum : ∑ i : Fin (n + 1), pairPrior q n (v, i) = q v := by
    simp_rw [pairPrior_apply, PMF.uniformFintype_apply, Fintype.card_fin]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_left_comm,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
        (ENNReal.natCast_ne_top (n + 1)), mul_one]
  exact hsum

/-- Paired acceptance predicate: `(v, w)` accepts `(I, j)` iff `v ∈ I` and `j = w`. -/
def pairIndAcc {Θ : Type*} [DecidableEq Θ] (G : SimpleGraph Θ) {n : ℕ}
    (x : Θ × Fin (n + 1)) (y : GraphIndSet G × Fin (n + 1)) : Bool :=
  decide (x.1 ∈ y.1.1 ∧ y.2 = x.2)

lemma pairIndAcc_def {Θ : Type*} [DecidableEq Θ] (G : SimpleGraph Θ) {n : ℕ}
    (x : Θ × Fin (n + 1)) (y : GraphIndSet G × Fin (n + 1)) :
    pairIndAcc G x y = decide (x.1 ∈ y.1.1 ∧ y.2 = x.2) := by rfl

@[simp] lemma pairIndAcc_eq_true {Θ : Type*} [DecidableEq Θ] (G : SimpleGraph Θ) {n : ℕ}
    (x : Θ × Fin (n + 1)) (y : GraphIndSet G × Fin (n + 1)) :
    pairIndAcc G x y = true ↔ x.1 ∈ y.1.1 ∧ y.2 = x.2 := by
  rw [pairIndAcc_def, decide_eq_true_eq]

private def liftZeroCand {Θ : Type*} (G : SimpleGraph Θ) (n : ℕ)
    (L : ListCand (GraphIndSet G) 0) : ListCand (GraphIndSet G × Fin (n + 1)) n :=
  ⟨L.val ×ˢ (Finset.univ : Finset (Fin (n + 1))), by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have hL := L.card_le
    nlinarith⟩

private lemma cov_liftZeroCand {Θ : Type*} [DecidableEq Θ] (G : SimpleGraph Θ) (n : ℕ)
    (L : ListCand (GraphIndSet G) 0) (v : Θ) (w : Fin (n + 1)) :
    cov (pairIndAcc G) (v, w) (liftZeroCand G n L).val = cov (graphIndAcc G) v L.val := by
  have hiff : Covers (pairIndAcc G) (v, w) (liftZeroCand G n L).val ↔
      Covers (graphIndAcc G) v L.val := by
    simp only [covers_iff, liftZeroCand, Finset.mem_product, Finset.mem_univ, and_true,
      pairIndAcc_eq_true, graphIndAcc_eq_true]
    constructor
    · rintro ⟨⟨I, _⟩, hI, hv, _⟩; exact ⟨I, hI, hv⟩
    · rintro ⟨I, hI, hv⟩; exact ⟨(I, w), hI, hv, rfl⟩
  by_cases h : Covers (graphIndAcc G) v L.val
  · rw [cov_of_covers (hiff.mpr h), cov_of_covers h]
  · rw [cov_of_not_covers (fun hp ↦ h (hiff.mp hp)), cov_of_not_covers h]

/-- Achievability for the index-paired graph problem:
$\mathcal{R}_n(q \times \mathrm{Unif}([n+1]), 1) \le H_{\mathrm{K}}(G, q)$. -/
theorem Rn_pair_le_kornerEntropy {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (G : SimpleGraph Θ) (n : ℕ) (q : PMF Θ) :
    Rn (pairIndAcc G) n (pairPrior q n) 1 ≤ kornerEntropy G q := by
  obtain ⟨W₀, hW₀_cov, hW₀_I⟩ := Rn_attained (graphIndAcc G) 0 q (graphIndAcc_exists G) le_rfl
  let W : DiscreteChannel (Θ × Fin (n + 1)) (ListCand (GraphIndSet G × Fin (n + 1)) n) :=
    fun x ↦ ((W₀ ∘ Prod.fst) x).map (liftZeroCand G n)
  have hcov : 1 ≤ listCov (pairIndAcc G) (pairPrior q n) W := by
    refine hW₀_cov.trans_eq ?_
    rw [listCov_def, listCov_def, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hrow (w : Fin (n + 1)) :
        ∑ L : ListCand (GraphIndSet G × Fin (n + 1)) n,
            (pairPrior q n (v, w)).toReal * (W (v, w) L).toReal *
              cov (pairIndAcc G) (v, w) L.val =
          ((n : ℝ) + 1)⁻¹ *
            ∑ L₀ : ListCand (GraphIndSet G) 0,
              (q v).toReal * (W₀ v L₀).toReal * cov (graphIndAcc G) v L₀.val := by
      simp_rw [pairPrior_toReal]
      have hmap : ∑ L : ListCand (GraphIndSet G × Fin (n + 1)) n,
            (W (v, w) L).toReal * cov (pairIndAcc G) (v, w) L.val =
          ∑ L₀ : ListCand (GraphIndSet G) 0,
            (W₀ v L₀).toReal * cov (graphIndAcc G) v L₀.val := by
        simp_rw [W, Function.comp_apply, toReal_pmf_map, Finset.sum_mul]
        rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := liftZeroCand G n)
          (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun L _ ↦ ?_
        refine Finset.sum_congr rfl fun L₀ hL₀ ↦ ?_
        rw [← (Finset.mem_filter.mp hL₀).2, cov_liftZeroCand]
      calc ∑ L : ListCand (GraphIndSet G × Fin (n + 1)) n,
              (q v).toReal / ((n : ℝ) + 1) * (W (v, w) L).toReal *
                cov (pairIndAcc G) (v, w) L.val
          = (q v).toReal / ((n : ℝ) + 1) * ∑ L : ListCand (GraphIndSet G × Fin (n + 1)) n,
              (W (v, w) L).toReal * cov (pairIndAcc G) (v, w) L.val := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (q v).toReal / ((n : ℝ) + 1) * ∑ L₀ : ListCand (GraphIndSet G) 0,
              (W₀ v L₀).toReal * cov (graphIndAcc G) v L₀.val := by rw [hmap]
        _ = ((n : ℝ) + 1)⁻¹ * ∑ L₀ : ListCand (GraphIndSet G) 0,
              (q v).toReal * (W₀ v L₀).toReal * cov (graphIndAcc G) v L₀.val := by
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    rw [← mul_assoc, mul_inv_cancel₀ hpos, one_mul]
  refine (Rn_le_of_le_listCov (pairIndAcc G) n (pairPrior q n) hcov).trans ?_
  calc channelMutualInfo (pairPrior q n) W
      ≤ channelMutualInfo (pairPrior q n) (W₀ ∘ Prod.fst) :=
        channelMutualInfo_map_le (pairPrior q n) (W₀ ∘ Prod.fst) (liftZeroCand G n)
    _ = channelMutualInfo ((pairPrior q n).map Prod.fst) W₀ :=
        channelMutualInfo_comp_left (pairPrior q n) W₀ Prod.fst
    _ = channelMutualInfo q W₀ := by rw [pairPrior_map_fst]
    _ = kornerEntropy G q := hW₀_I.trans (Rn_zero_eq_kornerEntropy G q)

/-- Expected-call lower bound for the index-paired graph problem: every zero-error binary-reply
protocol with `t.vdepth ≤ n` satisfies `chromaticEntropy G q - n ≤ E[Q]`. -/
theorem prop5_pair_ecalls_ge {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (G : SimpleGraph Θ) (n : ℕ) (q : PMF Θ)
    (t : Proto (Θ × Fin (n + 1)) (GraphIndSet G × Fin (n + 1)) Bool)
    (hv : t.vdepth ≤ n) (hzero : t.pAcc (pairIndAcc G) exactVerifier (pairPrior q n) = 1) :
    chromaticEntropy G q - n ≤ t.pEcalls (pairIndAcc G) exactVerifier (pairPrior q n) := by
  rw [Proto.pEcalls_def]
  refine derand_lower_support t (pairPrior q n) hzero
    (fun x ↦ (pairPrior q n x).toReal) (chromaticEntropy G q - n) fun s hd hvs hacc ↦ ?_
  have hslice (w : Fin (n + 1)) :
      chromaticEntropy G q - n ≤
        ∑ v : Θ, (q v).toReal * s.ecalls (pairIndAcc G) exactVerifier (v, w) := by
    have hmem : ∀ v ∈ q.support, v ∈ (dout (pairIndAcc G) s (v, w)).1.1 := fun v hvq ↦ by
      have hw := accepted_of_acc hd (hacc (v, w) ((mem_pairPrior_support_iff q n v w).mpr hvq))
      rw [pairIndAcc_eq_true] at hw
      exact hw.1
    have hcol := chromaticEntropy_le_coloringEntropy_on_support G q
      (fun v ↦ (dout (pairIndAcc G) s (v, w)).1) hmem
    have hmap : coloringEntropy q (fun v ↦ (dout (pairIndAcc G) s (v, w)).1) ≤
        coloringEntropy q (fun v ↦ dout (pairIndAcc G) s (v, w)) :=
      coloringEntropy_le_of_factor q fun v₁ v₂ heq ↦ congrArg Prod.fst heq
    have hs := det_slice_entropy_bound q (pairIndAcc G) s hd (fun v ↦ (v, w))
    have hvs' : (s.vdepth : ℝ) ≤ n := by exact_mod_cast hvs.trans hv
    linarith
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have e (w : Fin (n + 1)) :
      ∑ v : Θ, (pairPrior q n (v, w)).toReal * s.ecalls (pairIndAcc G) exactVerifier (v, w) =
        (1 / ((n : ℝ) + 1)) *
          ∑ v : Θ, (q v).toReal * s.ecalls (pairIndAcc G) exactVerifier (v, w) := by
    simp_rw [pairPrior_toReal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  simp_rw [e]
  calc chromaticEntropy G q - n
      = ∑ _w : Fin (n + 1), (1 / ((n : ℝ) + 1)) * (chromaticEntropy G q - n) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
          push_cast; field_simp [hpos]
    _ ≤ ∑ w : Fin (n + 1), (1 / ((n : ℝ) + 1)) *
          ∑ v : Θ, (q v).toReal * s.ecalls (pairIndAcc G) exactVerifier (v, w) :=
        Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (hslice w) (by positivity)

/-- Combined gap for the index-paired graph problem at arbitrary `n`:
`chromaticEntropy G q - kornerEntropy G q - n ≤ E[Q] - Rₙ(q', 1)`. -/
theorem prop5_pair_gap {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (G : SimpleGraph Θ) (n : ℕ) (q : PMF Θ)
    (t : Proto (Θ × Fin (n + 1)) (GraphIndSet G × Fin (n + 1)) Bool)
    (hv : t.vdepth ≤ n) (hzero : t.pAcc (pairIndAcc G) exactVerifier (pairPrior q n) = 1) :
    chromaticEntropy G q - kornerEntropy G q - n ≤
      t.pEcalls (pairIndAcc G) exactVerifier (pairPrior q n) -
        Rn (pairIndAcc G) n (pairPrior q n) 1 := by
  have h1 := Rn_pair_le_kornerEntropy G n q
  have h2 := prop5_pair_ecalls_ge G n q t hv hzero
  linarith

end IndexPairing

end Papers.arxiv_2610_12211

end
