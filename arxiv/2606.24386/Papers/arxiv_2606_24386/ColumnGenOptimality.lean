module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf van Lieshout, Bart van Rossum, "Line
   Planning at Scale: Models, Methods, and Insights", arXiv:2606.24386,
   https://arxiv.org/abs/2606.24386v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24386.BranchAndPrice

import Mathlib.Tactic.Positivity

/-!
# Column-Generation LP Optimality Certificates for `CGN` and `DPTN`

Formalizes the dual restricted master LPs and column-generation LP optimality certificates from
Section 5.2 of *Line Planning at Scale: Models, Methods, and Insights* (`arXiv:2606.24386`),
together with non-degenerate joint-hypothesis optimality witnesses.

## Main declarations

- **CGN dual RMP & LP optimality**: `IsCGNRMPDualFeasible`, `isCGNRMPDualFeasible_def`,
  `isCGNRMPDualFeasible_iff`, `cgnRMPDualObj`, `cgnRMPDualObj_def`, `cgnRMP_weak_duality`,
  `cgnRMP_optimal_of_reducedCost_nonneg`, `exists_nontrivial_cgnRMP_optimal`.
- **DPTN dual RMP & LP optimality**: `IsDPTNRMPDualFeasible`, `isDPTNRMPDualFeasible_def`,
  `isDPTNRMPDualFeasible_iff`, `dptnRMPDualObj`, `dptnRMPDualObj_def`, `dptnRMP_weak_duality`,
  `dptnRMP_optimal_of_reducedCost_nonneg`, `exists_nontrivial_dptnRMP_optimal`.

## Source correspondence

- `Sections/5Solution.tex` (Section 5.2, lines 61–63 and 84–97, column-generation LP optimality
  when pricing finds no negative-reduced-cost route):
  `IsCGNRMPDualFeasible`–`dptnRMP_optimal_of_reducedCost_nonneg`, with joint-hypothesis witnesses
  `exists_nontrivial_cgnRMP_optimal` and `exists_nontrivial_dptnRMP_optimal`.

## Formalization notes

None for this module.
-/

@[expose] public section

namespace Papers.arxiv_2606_24386

open Finset

universe u v w

/-! ### Column-Generation LP Optimality Certificates (Section 5.2) -/

section ColumnGenOptimality

private lemma sum_arc_mul_ite_arrows {V : Type*} {Hom : V → V → Type*} {OD : Type*}
    [Fintype V] [∀ u v, Fintype (Hom u v)] [Fintype OD] (P : (Σ u v : V, Hom u v) → Prop)
    {s t : OD → V} (Rfin : ∀ k, Finset (TauCeti.SimplePath Hom (s k) (t k)))
    {lam : TauCeti.Assignment Hom ℝ} (hsupp : ∀ u v (e : Hom u v), ¬ P ⟨u, v, e⟩ → lam e = 0)
    (x : ∀ k, TauCeti.SimplePath Hom (s k) (t k) → ℝ) (decP : DecidablePred P)
    (decA : ∀ k (p : TauCeti.SimplePath Hom (s k) (t k)) (a : Σ u v : V, Hom u v),
      Decidable (a ∈ p.1.arrows)) :
    ∑ a : Σ u v : V, Hom u v, (@ite _ (P a) (decP a) (lam a.2.2 *
        (∑ k : OD, ∑ p ∈ Rfin k, @ite _ (a ∈ p.1.arrows) (decA k p a) (x k p) 0)) 0) =
      ∑ k : OD, ∑ p ∈ Rfin k, TauCeti.walkCost lam p.1 * x k p := by
  classical
  have h1 : ∀ a ∈ (Finset.univ : Finset (Σ u v : V, Hom u v)), (@ite _ (P a) (decP a) (lam a.2.2 *
      (∑ k : OD, ∑ p ∈ Rfin k, @ite _ (a ∈ p.1.arrows) (decA k p a) (x k p) 0)) 0) =
      ∑ k : OD, ∑ p ∈ Rfin k, if P a ∧ a ∈ p.1.arrows then lam a.2.2 * x k p else 0 := fun a _ ↦ by
    by_cases hP : P a
    · simp only [hP, ↓reduceIte, true_and, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p _ ↦ by
        by_cases ha : a ∈ p.1.arrows <;> simp [ha]
    · simp [hP]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have h2 : ∑ a : Σ u v : V, Hom u v, (if P a ∧ a ∈ p.1.arrows then lam a.2.2 * x k p else 0) =
      (∑ a : Σ u v : V, Hom u v, if a ∈ p.1.arrows.toFinset then
        (if P a then lam a.2.2 else 0) else 0) * x k p := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by
      by_cases hP : P a <;> by_cases ha : a ∈ p.1.arrows <;> simp [hP, ha]
  rw [h2, ← Finset.sum_filter]; congr 1
  have hflt : Finset.univ.filter (fun a ↦ a ∈ p.1.arrows.toFinset) = p.1.arrows.toFinset := by
    ext a; simp
  rw [hflt, TauCeti.walkCost_def, ← List.sum_toFinset _ p.2.nodup_arrows]
  exact Finset.sum_congr rfl fun a _ ↦ by by_cases hP : P a <;> simp [hP, hsupp a.1 a.2.1 a.2.2]

private lemma rmp_dual_le_primal_of_cap_bound {S : Type u} {L : Type v} {OD : Type w}
    {V : Type*} {Hom : V → V → Type*} [Fintype V] [∀ u v, Fintype (Hom u v)]
    (inst : LinePlanningInstance S L OD) [DecidableEq S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] {s t : OD → V}
    (Rfin : ∀ k : OD, Finset (TauCeti.SimplePath Hom (s k) (t k)))
    (P : (Σ u v : V, Hom u v) → Prop) (M : L → (Σ u v : V, Hom u v) → Prop)
    (routeTime : ∀ k : OD, TauCeti.SimplePath Hom (s k) (t k) → ℝ)
    (x : ∀ k : OD, TauCeti.SimplePath Hom (s k) (t k) → ℝ) (u : OD → ℝ) (y z : L → ℝ)
    (μ : OD → ℝ) {lam : TauCeti.Assignment Hom ℝ} (νFreq : inst.ptn.edgeSet → ℝ)
    (νLink : L → ℝ) (νBud : ℝ) (νZ : L → ℝ)
    (hdem : ∀ k, inst.demand k ≤ ∑ r ∈ Rfin k, x k r + u k) (hu0 : ∀ k, 0 ≤ u k)
    (hlp : IsLinePlanLPFeasible inst y z) (hμ0 : ∀ k, 0 ≤ μ k)
    (hlamsupp : ∀ u v (e : Hom u v), ¬ P ⟨u, v, e⟩ → lam e = 0)
    (hνF0 : ∀ c, 0 ≤ νFreq c) (hνL0 : ∀ ℓ, 0 ≤ νLink ℓ) (hνB0 : 0 ≤ νBud)
    (hνZ0 : ∀ ℓ, 0 ≤ νZ ℓ) (hu_dual : ∀ k, μ k ≤ inst.penalty k)
    {decPM : ∀ ℓ, DecidablePred (fun a ↦ P a ∧ M ℓ a)}
    (hy_dual : ∀ ℓ, ∑ a ∈ @Finset.filter _ (fun a ↦ P a ∧ M ℓ a) (decPM ℓ) Finset.univ,
        inst.lineCap ℓ * lam a.2.2 ≤
      ∑ c ∈ inst.lineEdgeFinset ℓ, νFreq c + νLink ℓ + inst.varCost ℓ * νBud)
    (hz_dual : ∀ ℓ, inst.maxLineFreq ℓ * νLink ℓ ≤ inst.fixCost ℓ * νBud + νZ ℓ)
    (hx_bound : ∑ k : OD, ∑ r ∈ Rfin k, (μ k - TauCeti.walkCost lam r.1) * x k r ≤
      ∑ k : OD, ∑ r ∈ Rfin k, routeTime k r * x k r)
    [decM : ∀ a ℓ, Decidable (M ℓ a)]
    (hcap_a : ∀ a : Σ u v : V, Hom u v, P a →
      lam a.2.2 * ∑ k : OD, ∑ p ∈ Rfin k,
          (@ite _ (a ∈ p.1.arrows) (Classical.propDecidable _) (x k p) 0) ≤
        ∑ ℓ : L, if M ℓ a then (inst.lineCap ℓ * lam a.2.2) * y ℓ else 0) :
    ∑ k : OD, inst.demand k * μ k - ∑ c : inst.ptn.edgeSet, inst.maxFreq c * νFreq c -
        inst.budget * νBud - ∑ ℓ : L, νZ ℓ ≤
      ∑ k : OD, ∑ r ∈ Rfin k, routeTime k r * x k r + ∑ k : OD, inst.penalty k * u k := by
  classical
  rcases hlp with ⟨hy0, hz01, hfreq, hlink, hbud⟩
  have hcap_sum : ∑ k : OD, ∑ r ∈ Rfin k, TauCeti.walkCost lam r.1 * x k r ≤
      ∑ ℓ : L, (∑ c ∈ inst.lineEdgeFinset ℓ, νFreq c + νLink ℓ +
        inst.varCost ℓ * νBud) * y ℓ := by
    rw [← sum_arc_mul_ite_arrows P Rfin hlamsupp x (Classical.decPred P)
      (fun _ _ _ ↦ Classical.dec _)]
    have hpt : ∀ a : Σ u v : V, Hom u v,
        (@ite _ (P a) (Classical.decPred P a) (lam a.2.2 * ∑ k : OD, ∑ p ∈ Rfin k,
          @ite _ (a ∈ p.1.arrows) (Classical.dec _) (x k p) 0) 0) ≤
        ∑ ℓ : L, if P a ∧ M ℓ a then (inst.lineCap ℓ * lam a.2.2) * y ℓ else 0 := fun a ↦ by
      by_cases ha : P a
      · simp only [ha, ↓reduceIte, true_and]
        exact (hcap_a a ha).trans_eq
          (Finset.sum_congr rfl fun ℓ _ ↦ by by_cases hm : M ℓ a <;> simp [hm])
      · simp [ha]
    refine (Finset.sum_le_sum fun a _ ↦ hpt a).trans ?_; rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    have hl : (∑ a : Σ u v : V, Hom u v,
        if P a ∧ M ℓ a then (inst.lineCap ℓ * lam a.2.2) * y ℓ else 0) =
        (∑ a ∈ @Finset.filter _ (fun a ↦ P a ∧ M ℓ a) (decPM ℓ) Finset.univ,
          inst.lineCap ℓ * lam a.2.2) * y ℓ := by
      rw [Finset.sum_mul, Finset.sum_filter]
    exact hl ▸ mul_le_mul_of_nonneg_right (hy_dual ℓ) (hy0 ℓ)
  have hdem_sum : ∑ k : OD, inst.demand k * μ k ≤
      ∑ k : OD, ∑ r ∈ Rfin k, μ k * x k r + ∑ k : OD, u k * μ k := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun k _ ↦ ?_
    have hm := mul_le_mul_of_nonneg_right (hdem k) (hμ0 k); rw [add_mul, Finset.sum_mul] at hm
    exact hm.trans_eq (congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _) rfl)
  have hsplit : ∑ ℓ : L, (∑ c ∈ inst.lineEdgeFinset ℓ, νFreq c + νLink ℓ +
      inst.varCost ℓ * νBud) * y ℓ = ∑ ℓ : L, (∑ c ∈ inst.lineEdgeFinset ℓ, νFreq c) * y ℓ +
      ∑ ℓ : L, νLink ℓ * y ℓ + νBud * ∑ ℓ : L, inst.varCost ℓ * y ℓ := by
    simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun ℓ _ ↦ by ring)
  have hswap : ∑ ℓ : L, (∑ c ∈ inst.lineEdgeFinset ℓ, νFreq c) * y ℓ =
      ∑ c : inst.ptn.edgeSet, νFreq c * ∑ ℓ ∈ inst.linesOnEdge c, y ℓ := by
    have hL : ∀ ℓ : L, (∑ c ∈ inst.lineEdgeFinset ℓ, νFreq c) * y ℓ =
        ∑ c : inst.ptn.edgeSet, if (inst.line ℓ).usesEdge c then νFreq c * y ℓ else 0 :=
      fun ℓ ↦ by rw [Finset.sum_mul, ← Finset.sum_filter]
                 exact Finset.sum_congr (by ext c; simp) fun _ _ ↦ rfl
    have hC : ∀ c : inst.ptn.edgeSet, νFreq c * ∑ ℓ ∈ inst.linesOnEdge c, y ℓ =
        ∑ ℓ : L, if (inst.line ℓ).usesEdge c then νFreq c * y ℓ else 0 :=
      fun c ↦ by rw [Finset.mul_sum, ← Finset.sum_filter]
                 exact Finset.sum_congr (by ext ℓ; simp [LinePlanningInstance.mem_linesOnEdge_iff])
                   fun _ _ ↦ rfl
    simp_rw [hL, hC]; exact Finset.sum_comm
  have hF : ∑ ℓ : L, (∑ c ∈ inst.lineEdgeFinset ℓ, νFreq c) * y ℓ ≤
      ∑ c : inst.ptn.edgeSet, inst.maxFreq c * νFreq c := hswap ▸ Finset.sum_le_sum fun c _ ↦
    (mul_comm (inst.maxFreq c) (νFreq c) ▸ mul_le_mul_of_nonneg_left (hfreq c) (hνF0 c))
  have hL : ∑ ℓ : L, νLink ℓ * y ℓ ≤ ∑ ℓ : L, (inst.maxLineFreq ℓ * νLink ℓ) * z ℓ :=
    Finset.sum_le_sum fun ℓ _ ↦ (mul_le_mul_of_nonneg_left (hlink ℓ) (hνL0 ℓ)).trans_eq (by ring)
  have hB : νBud * ∑ ℓ : L, inst.varCost ℓ * y ℓ ≤
      inst.budget * νBud - ∑ ℓ : L, (inst.fixCost ℓ * νBud) * z ℓ := by
    have hbud' : ∑ ℓ : L, inst.varCost ℓ * y ℓ + ∑ ℓ : L, inst.fixCost ℓ * z ℓ ≤ inst.budget := by
      rwa [← Finset.sum_add_distrib]
    refine (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr hbud') hνB0).trans_eq ?_
    rw [mul_sub, mul_comm νBud inst.budget, Finset.mul_sum]
    exact congrArg (_ - ·) (Finset.sum_congr rfl fun ℓ _ ↦ by ring)
  have hZ : ∑ ℓ : L, (inst.maxLineFreq ℓ * νLink ℓ) * z ℓ -
      ∑ ℓ : L, (inst.fixCost ℓ * νBud) * z ℓ ≤ ∑ ℓ : L, νZ ℓ := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    calc (inst.maxLineFreq ℓ * νLink ℓ) * z ℓ - (inst.fixCost ℓ * νBud) * z ℓ
        = (inst.maxLineFreq ℓ * νLink ℓ - inst.fixCost ℓ * νBud) * z ℓ := by ring
      _ ≤ νZ ℓ * z ℓ :=
        mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr (hz_dual ℓ)) (hz01 ℓ).1
      _ ≤ νZ ℓ := (mul_le_mul_of_nonneg_left (hz01 ℓ).2 (hνZ0 ℓ)).trans_eq (mul_one _)
  have hu_bound : ∑ k : OD, u k * μ k ≤ ∑ k : OD, inst.penalty k * u k :=
    Finset.sum_le_sum fun k _ ↦
      (mul_comm (u k) (μ k) ▸ mul_le_mul_of_nonneg_right (hu_dual k) (hu0 k))
  have hdiff : ∑ k : OD, ∑ r ∈ Rfin k, (μ k - TauCeti.walkCost lam r.1) * x k r =
      ∑ k : OD, ∑ r ∈ Rfin k, μ k * x k r -
        ∑ k : OD, ∑ r ∈ Rfin k, TauCeti.walkCost lam r.1 * x k r := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun r _ ↦ by ring
  linarith

variable {S : Type u} {L : Type v} {OD : Type w} (inst : LinePlanningInstance S L OD)

section CGNDual

/-- Dual feasibility for the restricted CGN master LP `RMP(Pbar)`: nonnegative dual multipliers
`(μ, lam, νFreq, νLink, νBud, νZ)` with `lam` supported on running arcs, nonnegative reduced cost
on all `p ∈ Pbar k`, and dual constraints matching `u_k`, `y_ℓ`, and `z_ℓ`. -/
def IsCGNRMPDualFeasible [DecidableEq S] [Fintype S] [Fintype L] [Fintype inst.ptn.edgeSet]
    (Pbar : ∀ k : OD, Finset (CGNRoute inst k)) (μ : OD → ℝ)
    (lam : TauCeti.Assignment (CGNHom inst) ℝ) (νFreq : inst.ptn.edgeSet → ℝ)
    (νLink : L → ℝ) (νBud : ℝ) (νZ : L → ℝ) : Prop := by
  classical exact (∀ k, 0 ≤ μ k) ∧ 0 ≤ lam ∧
    (∀ u v (e : CGNHom inst u v), ¬ CGNHom.isRunning e → lam e = 0) ∧
    (∀ c, 0 ≤ νFreq c) ∧ (∀ ℓ, 0 ≤ νLink ℓ) ∧ 0 ≤ νBud ∧ (∀ ℓ, 0 ≤ νZ ℓ) ∧
    (∀ k, ∀ p ∈ Pbar k, 0 ≤ cgnReducedCost inst μ lam k p) ∧ (∀ k, μ k ≤ inst.penalty k) ∧
    (∀ ℓ : L, ∑ a ∈ Finset.univ.filter (fun a : Σ u v : CGNVertex inst, CGNHom inst u v ↦
        CGNHom.isRunning a.2.2 ∧ CGNHom.arcLine a.2.2 = some ℓ), inst.lineCap ℓ * lam a.2.2 ≤
      ∑ c ∈ inst.lineEdgeFinset ℓ, νFreq c + νLink ℓ + inst.varCost ℓ * νBud) ∧
    (∀ ℓ : L, inst.maxLineFreq ℓ * νLink ℓ ≤ inst.fixCost ℓ * νBud + νZ ℓ)

lemma isCGNRMPDualFeasible_def [DecidableEq S] [Fintype S] [Fintype L] [Fintype inst.ptn.edgeSet]
    (Pbar : ∀ k : OD, Finset (CGNRoute inst k)) (μ : OD → ℝ)
    (lam : TauCeti.Assignment (CGNHom inst) ℝ) (νFreq : inst.ptn.edgeSet → ℝ)
    (νLink : L → ℝ) (νBud : ℝ) (νZ : L → ℝ) :
    IsCGNRMPDualFeasible inst Pbar μ lam νFreq νLink νBud νZ = (by
      classical exact (∀ k, 0 ≤ μ k) ∧ 0 ≤ lam ∧
        (∀ u v (e : CGNHom inst u v), ¬ CGNHom.isRunning e → lam e = 0) ∧
        (∀ c, 0 ≤ νFreq c) ∧ (∀ ℓ, 0 ≤ νLink ℓ) ∧ 0 ≤ νBud ∧ (∀ ℓ, 0 ≤ νZ ℓ) ∧
        (∀ k, ∀ p ∈ Pbar k, 0 ≤ cgnReducedCost inst μ lam k p) ∧ (∀ k, μ k ≤ inst.penalty k) ∧
        (∀ ℓ : L, ∑ a ∈ Finset.univ.filter (fun a : Σ u v : CGNVertex inst, CGNHom inst u v ↦
            CGNHom.isRunning a.2.2 ∧ CGNHom.arcLine a.2.2 = some ℓ), inst.lineCap ℓ * lam a.2.2 ≤
          ∑ c ∈ inst.lineEdgeFinset ℓ, νFreq c + νLink ℓ + inst.varCost ℓ * νBud) ∧
        (∀ ℓ : L, inst.maxLineFreq ℓ * νLink ℓ ≤ inst.fixCost ℓ * νBud + νZ ℓ)) := rfl

@[simp, grind =]
lemma isCGNRMPDualFeasible_iff [DecidableEq S] [Fintype S] [Fintype L] [Fintype inst.ptn.edgeSet]
    (Pbar : ∀ k : OD, Finset (CGNRoute inst k)) (μ : OD → ℝ)
    (lam : TauCeti.Assignment (CGNHom inst) ℝ) (νFreq : inst.ptn.edgeSet → ℝ)
    (νLink : L → ℝ) (νBud : ℝ) (νZ : L → ℝ) :
    IsCGNRMPDualFeasible inst Pbar μ lam νFreq νLink νBud νZ ↔ (by
      classical exact (∀ k, 0 ≤ μ k) ∧ 0 ≤ lam ∧
        (∀ u v (e : CGNHom inst u v), ¬ CGNHom.isRunning e → lam e = 0) ∧
        (∀ c, 0 ≤ νFreq c) ∧ (∀ ℓ, 0 ≤ νLink ℓ) ∧ 0 ≤ νBud ∧ (∀ ℓ, 0 ≤ νZ ℓ) ∧
        (∀ k, ∀ p ∈ Pbar k, 0 ≤ cgnReducedCost inst μ lam k p) ∧ (∀ k, μ k ≤ inst.penalty k) ∧
        (∀ ℓ : L, ∑ a ∈ Finset.univ.filter (fun a : Σ u v : CGNVertex inst, CGNHom inst u v ↦
            CGNHom.isRunning a.2.2 ∧ CGNHom.arcLine a.2.2 = some ℓ), inst.lineCap ℓ * lam a.2.2 ≤
          ∑ c ∈ inst.lineEdgeFinset ℓ, νFreq c + νLink ℓ + inst.varCost ℓ * νBud) ∧
        (∀ ℓ : L, inst.maxLineFreq ℓ * νLink ℓ ≤ inst.fixCost ℓ * νBud + νZ ℓ)) := Iff.rfl

/-- Dual objective value of the restricted CGN master LP `RMP(Pbar)`. -/
noncomputable def cgnRMPDualObj [Fintype L] [Fintype OD] [Fintype inst.ptn.edgeSet]
    (μ : OD → ℝ) (νFreq : inst.ptn.edgeSet → ℝ) (νBud : ℝ) (νZ : L → ℝ) : ℝ :=
  ∑ k : OD, inst.demand k * μ k - ∑ c : inst.ptn.edgeSet, inst.maxFreq c * νFreq c -
    inst.budget * νBud - ∑ ℓ : L, νZ ℓ

lemma cgnRMPDualObj_def [Fintype L] [Fintype OD] [Fintype inst.ptn.edgeSet]
    (μ : OD → ℝ) (νFreq : inst.ptn.edgeSet → ℝ) (νBud : ℝ) (νZ : L → ℝ) :
    cgnRMPDualObj inst μ νFreq νBud νZ = ∑ k : OD, inst.demand k * μ k -
      ∑ c : inst.ptn.edgeSet, inst.maxFreq c * νFreq c - inst.budget * νBud - ∑ ℓ : L, νZ ℓ := rfl

/-- Weak LP duality for the restricted CGN master problem `RMP(Pbar)`. -/
theorem cgnRMP_weak_duality [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] {Pbar : ∀ k : OD, Finset (CGNRoute inst k)}
    {x : ∀ k : OD, CGNRoute inst k → ℝ} {u : OD → ℝ} {y z : L → ℝ} {μ : OD → ℝ}
    {lam : TauCeti.Assignment (CGNHom inst) ℝ} {νFreq : inst.ptn.edgeSet → ℝ} {νLink : L → ℝ}
    {νBud : ℝ} {νZ : L → ℝ} (hprimal : IsRestrictedCGNRMPFeasible inst Pbar x u y z)
    (hdual : IsCGNRMPDualFeasible inst Pbar μ lam νFreq νLink νBud νZ) :
    cgnRMPDualObj inst μ νFreq νBud νZ ≤ cgnObj inst x u := by
  classical
  rcases hprimal with ⟨⟨hx0, hu0, hdem, hcap⟩, hlp, hsupp⟩
  rcases hdual with ⟨hμ0, hlam0, hlamsupp, hνF0, hνL0, hνB0, hνZ0, hrc, hu_dual, hy_dual, hz_dual⟩
  have hx_bound : ∑ k : OD, ∑ p ∈ cgnRouteFinset inst k, (μ k - TauCeti.walkCost lam p.1) * x k p ≤
      ∑ k : OD, ∑ p ∈ cgnRouteFinset inst k, cgnRouteTime inst p * x k p :=
    Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun p _ ↦ by
      by_cases hp : p ∈ Pbar k
      · have hred := hrc k p hp; rw [cgnReducedCost_def] at hred
        exact mul_le_mul_of_nonneg_right (by linarith) (hx0 k p)
      · simp [hsupp k p hp]
  refine rmp_dual_le_primal_of_cap_bound inst (fun k ↦ cgnRouteFinset inst k)
    (fun a ↦ CGNHom.isRunning a.2.2) (fun ℓ a ↦ CGNHom.arcLine a.2.2 = some ℓ)
    (fun _ p ↦ cgnRouteTime inst p) x u y z μ νFreq νLink νBud νZ hdem hu0 hlp hμ0
    hlamsupp hνF0 hνL0 hνB0 hνZ0 hu_dual hy_dual hz_dual hx_bound fun a ha_run ↦ ?_
  obtain ⟨ℓ₀, _, _, _, _, hline₀, -⟩ := CGNHom.exists_run_of_isRunning a.2.2 ha_run
  rw [Finset.sum_eq_single ℓ₀ (fun ℓ _ hne ↦ by simp [hline₀, hne.symm])
    (fun hm ↦ absurd (Finset.mem_univ ℓ₀) hm)]
  simp only [hline₀, ↓reduceIte]
  have hsum : ∑ k : OD, ∑ p ∈ cgnRouteFinset inst k,
      (@ite _ (a ∈ p.1.arrows) (Classical.propDecidable _) (x k p) 0) ≤ inst.lineCap ℓ₀ * y ℓ₀ :=
    (Finset.sum_le_sum fun k _ ↦ le_of_eq (by convert (Finset.sum_filter _ _).symm)).trans
      (hcap a ha_run ℓ₀ hline₀)
  exact (mul_le_mul_of_nonneg_left hsum (hlam0 a.1 a.2.1 a.2.2)).trans_eq (by ring)

/-- Column-generation LP optimality certificate for `CGN` (`Sections/5Solution.tex`, Section 5.2):
if `(x, u, y, z)` is `RMP(Pbar)`-feasible, `(μ, lam, νFreq, νLink, νBud, νZ)` is dual-feasible with
zero duality gap, and pricing finds no route with negative reduced cost, then `(x, u, y, z)` attains
the full master LP optimum `cgnRMPOptVal inst (fun k ↦ cgnRouteFinset inst k)`. -/
theorem cgnRMP_optimal_of_reducedCost_nonneg [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] {Pbar : ∀ k : OD, Finset (CGNRoute inst k)}
    {x : ∀ k : OD, CGNRoute inst k → ℝ} {u : OD → ℝ} {y z : L → ℝ} {μ : OD → ℝ}
    {lam : TauCeti.Assignment (CGNHom inst) ℝ} {νFreq : inst.ptn.edgeSet → ℝ} {νLink : L → ℝ}
    {νBud : ℝ} {νZ : L → ℝ} (hprimal : IsRestrictedCGNRMPFeasible inst Pbar x u y z)
    (hdual : IsCGNRMPDualFeasible inst Pbar μ lam νFreq νLink νBud νZ)
    (heq : cgnRMPDualObj inst μ νFreq νBud νZ = cgnObj inst x u)
    (hrc : ∀ k (p : CGNRoute inst k), 0 ≤ cgnReducedCost inst μ lam k p) :
    cgnObj inst x u = cgnRMPOptVal inst (fun k ↦ cgnRouteFinset inst k) ∧
      cgnRMPOptVal inst Pbar = cgnRMPOptVal inst (fun k ↦ cgnRouteFinset inst k) := by
  classical
  have hdual_full :
      IsCGNRMPDualFeasible inst (fun k ↦ cgnRouteFinset inst k) μ lam νFreq νLink νBud νZ := by
    rcases hdual with ⟨h1, h2, h3, h4, h5, h6, h7, _, h9, h10, h11⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, fun k p _ ↦ hrc k p, h9, h10, h11⟩
  have hdual_le_full : cgnRMPDualObj inst μ νFreq νBud νZ ≤
      cgnRMPOptVal inst (fun k ↦ cgnRouteFinset inst k) :=
    le_csInf ⟨_, _, _, _, _, isRestrictedCGNRMPFeasible_zero inst _, rfl⟩
      (by rintro _ ⟨x', u', y', z', hfeas', rfl⟩; exact cgnRMP_weak_duality inst hfeas' hdual_full)
  have hfull_le_pbar := cgnRMPOptVal_antitone inst (Pbar₁ := Pbar)
    (fun k p _ ↦ mem_cgnRouteFinset inst p)
  have hpbar_le_obj : cgnRMPOptVal inst Pbar ≤ cgnObj inst x u :=
    csInf_le (bddBelow_cgnRMPObj inst Pbar) ⟨x, u, y, z, hprimal, rfl⟩
  exact ⟨by linarith, by linarith⟩

end CGNDual

section DPTNDual

/-- Dual feasibility for the restricted DPTN master LP `RMP(Qbar)`. -/
def IsDPTNRMPDualFeasible [DecidableEq S] [Fintype S] [Fintype L] [Fintype inst.ptn.edgeSet]
    (Qbar : ∀ k : OD, Finset (DPTNRoute inst k)) (μ : OD → ℝ)
    (lam : TauCeti.Assignment (DPTNHom inst) ℝ) (νFreq : inst.ptn.edgeSet → ℝ)
    (νLink : L → ℝ) (νBud : ℝ) (νZ : L → ℝ) : Prop := by
  classical exact (∀ k, 0 ≤ μ k) ∧ 0 ≤ lam ∧
    (∀ u v (e : DPTNHom inst u v), ¬ DPTNHom.isRD e → lam e = 0) ∧
    (∀ c, 0 ≤ νFreq c) ∧ (∀ ℓ, 0 ≤ νLink ℓ) ∧ 0 ≤ νBud ∧ (∀ ℓ, 0 ≤ νZ ℓ) ∧
    (∀ k, ∀ q ∈ Qbar k, IsDPTNRoute inst q → 0 ≤ dptnReducedCost inst μ lam k q) ∧
    (∀ k, μ k ≤ inst.penalty k) ∧
    (∀ ℓ : L, ∑ a ∈ Finset.univ.filter (fun a : Σ u v : DPTNVertex inst, DPTNHom inst u v ↦
        DPTNHom.isRD a.2.2 ∧ ℓ ∈ dptnLines inst a.2.2), inst.lineCap ℓ * lam a.2.2 ≤
      ∑ c ∈ inst.lineEdgeFinset ℓ, νFreq c + νLink ℓ + inst.varCost ℓ * νBud) ∧
    (∀ ℓ : L, inst.maxLineFreq ℓ * νLink ℓ ≤ inst.fixCost ℓ * νBud + νZ ℓ)

lemma isDPTNRMPDualFeasible_def [DecidableEq S] [Fintype S] [Fintype L] [Fintype inst.ptn.edgeSet]
    (Qbar : ∀ k : OD, Finset (DPTNRoute inst k)) (μ : OD → ℝ)
    (lam : TauCeti.Assignment (DPTNHom inst) ℝ) (νFreq : inst.ptn.edgeSet → ℝ)
    (νLink : L → ℝ) (νBud : ℝ) (νZ : L → ℝ) :
    IsDPTNRMPDualFeasible inst Qbar μ lam νFreq νLink νBud νZ = (by
      classical exact (∀ k, 0 ≤ μ k) ∧ 0 ≤ lam ∧
        (∀ u v (e : DPTNHom inst u v), ¬ DPTNHom.isRD e → lam e = 0) ∧
        (∀ c, 0 ≤ νFreq c) ∧ (∀ ℓ, 0 ≤ νLink ℓ) ∧ 0 ≤ νBud ∧ (∀ ℓ, 0 ≤ νZ ℓ) ∧
        (∀ k, ∀ q ∈ Qbar k, IsDPTNRoute inst q → 0 ≤ dptnReducedCost inst μ lam k q) ∧
        (∀ k, μ k ≤ inst.penalty k) ∧
        (∀ ℓ : L, ∑ a ∈ Finset.univ.filter (fun a : Σ u v : DPTNVertex inst, DPTNHom inst u v ↦
            DPTNHom.isRD a.2.2 ∧ ℓ ∈ dptnLines inst a.2.2), inst.lineCap ℓ * lam a.2.2 ≤
          ∑ c ∈ inst.lineEdgeFinset ℓ, νFreq c + νLink ℓ + inst.varCost ℓ * νBud) ∧
        (∀ ℓ : L, inst.maxLineFreq ℓ * νLink ℓ ≤ inst.fixCost ℓ * νBud + νZ ℓ)) := rfl

@[simp, grind =]
lemma isDPTNRMPDualFeasible_iff [DecidableEq S] [Fintype S] [Fintype L] [Fintype inst.ptn.edgeSet]
    (Qbar : ∀ k : OD, Finset (DPTNRoute inst k)) (μ : OD → ℝ)
    (lam : TauCeti.Assignment (DPTNHom inst) ℝ) (νFreq : inst.ptn.edgeSet → ℝ)
    (νLink : L → ℝ) (νBud : ℝ) (νZ : L → ℝ) :
    IsDPTNRMPDualFeasible inst Qbar μ lam νFreq νLink νBud νZ ↔ (by
      classical exact (∀ k, 0 ≤ μ k) ∧ 0 ≤ lam ∧
        (∀ u v (e : DPTNHom inst u v), ¬ DPTNHom.isRD e → lam e = 0) ∧
        (∀ c, 0 ≤ νFreq c) ∧ (∀ ℓ, 0 ≤ νLink ℓ) ∧ 0 ≤ νBud ∧ (∀ ℓ, 0 ≤ νZ ℓ) ∧
        (∀ k, ∀ q ∈ Qbar k, IsDPTNRoute inst q → 0 ≤ dptnReducedCost inst μ lam k q) ∧
        (∀ k, μ k ≤ inst.penalty k) ∧
        (∀ ℓ : L, ∑ a ∈ Finset.univ.filter (fun a : Σ u v : DPTNVertex inst, DPTNHom inst u v ↦
            DPTNHom.isRD a.2.2 ∧ ℓ ∈ dptnLines inst a.2.2), inst.lineCap ℓ * lam a.2.2 ≤
          ∑ c ∈ inst.lineEdgeFinset ℓ, νFreq c + νLink ℓ + inst.varCost ℓ * νBud) ∧
        (∀ ℓ : L, inst.maxLineFreq ℓ * νLink ℓ ≤ inst.fixCost ℓ * νBud + νZ ℓ)) := Iff.rfl

/-- Dual objective value of the restricted DPTN master LP `RMP(Qbar)`. -/
noncomputable def dptnRMPDualObj [Fintype L] [Fintype OD] [Fintype inst.ptn.edgeSet]
    (μ : OD → ℝ) (νFreq : inst.ptn.edgeSet → ℝ) (νBud : ℝ) (νZ : L → ℝ) : ℝ :=
  ∑ k : OD, inst.demand k * μ k - ∑ c : inst.ptn.edgeSet, inst.maxFreq c * νFreq c -
    inst.budget * νBud - ∑ ℓ : L, νZ ℓ

lemma dptnRMPDualObj_def [Fintype L] [Fintype OD] [Fintype inst.ptn.edgeSet]
    (μ : OD → ℝ) (νFreq : inst.ptn.edgeSet → ℝ) (νBud : ℝ) (νZ : L → ℝ) :
    dptnRMPDualObj inst μ νFreq νBud νZ = ∑ k : OD, inst.demand k * μ k -
      ∑ c : inst.ptn.edgeSet, inst.maxFreq c * νFreq c - inst.budget * νBud - ∑ ℓ : L, νZ ℓ := rfl

/-- Weak LP duality for the restricted DPTN master problem `RMP(Qbar)`: any dual-feasible
multiplier tuple gives a lower bound on `dptnObj` for every `RMP(Qbar)`-feasible solution. -/
theorem dptnRMP_weak_duality [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] {Qbar : ∀ k : OD, Finset (DPTNRoute inst k)}
    {x : ∀ k : OD, DPTNRoute inst k → ℝ} {u : OD → ℝ} {y z : L → ℝ} {μ : OD → ℝ}
    {lam : TauCeti.Assignment (DPTNHom inst) ℝ} {νFreq : inst.ptn.edgeSet → ℝ} {νLink : L → ℝ}
    {νBud : ℝ} {νZ : L → ℝ} (hprimal : IsRestrictedDPTNRMPFeasible inst Qbar x u y z)
    (hdual : IsDPTNRMPDualFeasible inst Qbar μ lam νFreq νLink νBud νZ) :
    dptnRMPDualObj inst μ νFreq νBud νZ ≤ dptnObj inst x u := by
  classical
  rcases hprimal with ⟨⟨hx0, hu0, hdem, hcap⟩, hlp, hsupp⟩
  rcases hdual with ⟨hμ0, hlam0, hlamsupp, hνF0, hνL0, hνB0, hνZ0, hrc, hu_dual, hy_dual, hz_dual⟩
  have hx_bound : ∑ k : OD, ∑ q ∈ dptnRouteFinset inst k, (μ k - TauCeti.walkCost lam q.1) * x k q ≤
      ∑ k : OD, ∑ q ∈ dptnRouteFinset inst k, dptnRouteTime inst q * x k q :=
    Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun q hq ↦ by
      by_cases hq' : q ∈ Qbar k
      · have hred := hrc k q hq' ((mem_dptnRouteFinset_iff inst).mp hq)
        rw [dptnReducedCost_def] at hred; exact mul_le_mul_of_nonneg_right (by linarith) (hx0 k q)
      · simp [hsupp k q hq']
  refine rmp_dual_le_primal_of_cap_bound inst (fun k ↦ dptnRouteFinset inst k)
    (fun a ↦ DPTNHom.isRD a.2.2) (fun ℓ a ↦ ℓ ∈ dptnLines inst a.2.2)
    (fun _ q ↦ dptnRouteTime inst q) x u y z μ νFreq νLink νBud νZ hdem hu0 hlp hμ0
    hlamsupp hνF0 hνL0 hνB0 hνZ0 hu_dual hy_dual hz_dual hx_bound fun a ha_rd ↦ ?_
  have hsum : ∑ k : OD, ∑ q ∈ dptnRouteFinset inst k,
      (@ite _ (a ∈ q.1.arrows) (Classical.propDecidable _) (x k q) 0) ≤
      ∑ ℓ ∈ dptnLines inst a.2.2, inst.lineCap ℓ * y ℓ :=
    (Finset.sum_le_sum fun k _ ↦ le_of_eq (by convert (Finset.sum_filter _ _).symm)).trans
      (hcap a ha_rd)
  refine (mul_le_mul_of_nonneg_left hsum (hlam0 a.1 a.2.1 a.2.2)).trans_eq ?_
  rw [Finset.mul_sum, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext ℓ; simp) fun _ _ ↦ by ring

private lemma dptnRMPOptVal_full_le [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] (Qbar : ∀ k : OD, Finset (DPTNRoute inst k)) :
    dptnRMPOptVal inst (fun k ↦ dptnRouteFinset inst k) ≤ dptnRMPOptVal inst Qbar := by
  classical
  refine le_csInf ⟨_, _, _, _, _, isRestrictedDPTNRMPFeasible_zero inst Qbar, rfl⟩ ?_
  rintro obj ⟨x', u', y', z', ⟨⟨hx', hu', hdem', hcap'⟩, hlp', _⟩, rfl⟩
  let x'' : ∀ k : OD, DPTNRoute inst k → ℝ :=
    fun k q ↦ if q ∈ dptnRouteFinset inst k then x' k q else 0
  have hxeq : ∀ k, ∀ q ∈ dptnRouteFinset inst k, x'' k q = x' k q := fun k q hq ↦
    ite_eq_left_iff.mpr fun hn ↦ absurd hq hn
  have hdem'' : ∀ k : OD, inst.demand k ≤ ∑ q ∈ dptnRouteFinset inst k, x'' k q + u' k := fun k ↦
    (hdem' k).trans_eq (congrArg (· + u' k) (Finset.sum_congr rfl fun q hq ↦ (hxeq k q hq).symm))
  have hcap'' : IsDPTNCapacityReal inst x'' y' := fun a ha ↦ (le_of_eq (Finset.sum_congr rfl
    fun k _ ↦ Finset.sum_congr rfl fun q hq ↦ hxeq k q (Finset.mem_filter.mp hq).1)).trans
      (hcap' a ha)
  have hobj'' : dptnObj inst x'' u' = dptnObj inst x' u' := by
    rw [dptnObj_def, dptnObj_def]
    exact congrArg (· + _) (Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun q hq ↦ congrArg (dptnRouteTime inst q * ·) (hxeq k q hq))
  have hfeas'' : IsRestrictedDPTNRMPFeasible inst (fun k ↦ dptnRouteFinset inst k) x'' u' y' z' :=
    ⟨⟨fun k q ↦ by dsimp only [x'']; split_ifs <;> [exact hx' k q; exact le_rfl],
      hu', hdem'', hcap''⟩, hlp',
      fun k q hq ↦ by dsimp only [x'']; exact ite_eq_right_iff.mpr fun hm ↦ absurd hm hq⟩
  exact (csInf_le (bddBelow_dptnRMPObj inst (fun k ↦ dptnRouteFinset inst k))
    ⟨x'', u', y', z', hfeas'', rfl⟩).trans_eq hobj''

/-- Column-generation LP optimality certificate for `DPTN` (`Sections/5Solution.tex`, Section 5.2):
if `(x, u, y, z)` is `RMP(Qbar)`-feasible, `(μ, lam, νFreq, νLink, νBud, νZ)` is dual-feasible with
zero duality gap, and pricing over feasible DPTN routes finds no route with negative reduced cost,
then `(x, u, y, z)` attains `dptnRMPOptVal inst (fun k ↦ dptnRouteFinset inst k)`. -/
theorem dptnRMP_optimal_of_reducedCost_nonneg [DecidableEq S] [Fintype S] [Fintype L] [Fintype OD]
    [Fintype inst.ptn.edgeSet] {Qbar : ∀ k : OD, Finset (DPTNRoute inst k)}
    {x : ∀ k : OD, DPTNRoute inst k → ℝ} {u : OD → ℝ} {y z : L → ℝ} {μ : OD → ℝ}
    {lam : TauCeti.Assignment (DPTNHom inst) ℝ} {νFreq : inst.ptn.edgeSet → ℝ} {νLink : L → ℝ}
    {νBud : ℝ} {νZ : L → ℝ} (hprimal : IsRestrictedDPTNRMPFeasible inst Qbar x u y z)
    (hdual : IsDPTNRMPDualFeasible inst Qbar μ lam νFreq νLink νBud νZ)
    (heq : dptnRMPDualObj inst μ νFreq νBud νZ = dptnObj inst x u)
    (hrc : ∀ k (q : DPTNRoute inst k), IsDPTNRoute inst q → 0 ≤ dptnReducedCost inst μ lam k q) :
    dptnObj inst x u = dptnRMPOptVal inst (fun k ↦ dptnRouteFinset inst k) ∧
      dptnRMPOptVal inst Qbar = dptnRMPOptVal inst (fun k ↦ dptnRouteFinset inst k) := by
  classical
  have hdual_full :
      IsDPTNRMPDualFeasible inst (fun k ↦ dptnRouteFinset inst k) μ lam νFreq νLink νBud νZ := by
    rcases hdual with ⟨h1, h2, h3, h4, h5, h6, h7, _, h9, h10, h11⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, fun k q _ hq ↦ hrc k q hq, h9, h10, h11⟩
  have hdual_le_full : dptnRMPDualObj inst μ νFreq νBud νZ ≤
      dptnRMPOptVal inst (fun k ↦ dptnRouteFinset inst k) :=
    le_csInf ⟨_, _, _, _, _, isRestrictedDPTNRMPFeasible_zero inst _, rfl⟩
      (by rintro _ ⟨x', u', y', z', hfeas', rfl⟩; exact dptnRMP_weak_duality inst hfeas' hdual_full)
  have hfull_le_qbar := dptnRMPOptVal_full_le inst Qbar
  have hqbar_le_obj : dptnRMPOptVal inst Qbar ≤ dptnObj inst x u :=
    csInf_le (bddBelow_dptnRMPObj inst Qbar) ⟨x, u, y, z, hprimal, rfl⟩
  exact ⟨by linarith, by linarith⟩

end DPTNDual

end ColumnGenOptimality

section ColumnGenWitnesses

private def rmpWitnessPTN : SimpleGraph (Fin 2) where
  Adj i j := i ≠ j
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

private instance instDecidableRelRMPWitnessPTN : DecidableRel rmpWitnessPTN.Adj :=
  fun _ _ ↦ by dsimp only [rmpWitnessPTN]; infer_instance

private abbrev rmpWitnessEdge : rmpWitnessPTN.edgeSet :=
  ⟨s(0, 1), by dsimp only [rmpWitnessPTN]; decide⟩
private abbrev rmpWitnessDart : rmpWitnessPTN.Dart :=
  ⟨(0, 1), by dsimp only [rmpWitnessPTN]; decide⟩

private def rmpWitnessLine : Unit → DirectedLine rmpWitnessPTN
  | () => ⟨0, 1, ⟨.cons (by dsimp only [rmpWitnessPTN]; decide) .nil, by simp⟩, by decide⟩

private abbrev rmpWitnessInst : LinePlanningInstance (Fin 2) Unit Unit where
  ptn := rmpWitnessPTN
  connTime _ := 1
  connTime_nonneg _ := by norm_num
  maxFreq _ := 1
  maxFreq_nonneg _ := by norm_num
  line := rmpWitnessLine
  lineCap _ := 1
  lineCap_nonneg _ := by norm_num
  varCost _ := 1
  varCost_nonneg _ := by norm_num
  fixCost _ := 0
  fixCost_nonneg _ := le_rfl
  budget := 1
  budget_nonneg := by norm_num
  origin _ := 0
  dest _ := 1
  origin_ne_dest _ := by decide
  demand _ := 1
  demand_nonneg _ := by norm_num
  penalty _ := 10
  penalty_nonneg _ := by norm_num
  transferPenalty := 2
  transferPenalty_nonneg := by norm_num

private lemma rmpWitness_edge_eq (c : rmpWitnessInst.ptn.edgeSet) : c = rmpWitnessEdge := by
  rcases c with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    fin_cases a <;> fin_cases b <;> simp [rmpWitnessPTN] at he <;>
      simp [rmpWitnessEdge, Sym2.eq_swap]

private lemma rmpWitness_dart_mem : rmpWitnessDart ∈ (rmpWitnessInst.line ()).darts := by
  rw [DirectedLine.darts_def, DirectedLine.walk_def]
  dsimp only [rmpWitnessInst, rmpWitnessLine, SimpleGraph.Walk.darts]
  simp [rmpWitnessDart]

private lemma rmpWitness_dart_eq {d : rmpWitnessInst.ptn.Dart}
    (hd : d ∈ (rmpWitnessInst.line ()).darts) : d = rmpWitnessDart := by
  rw [DirectedLine.darts_def, DirectedLine.walk_def] at hd
  dsimp only [rmpWitnessInst, rmpWitnessLine, SimpleGraph.Walk.darts] at hd
  simp only [List.mem_singleton] at hd
  exact hd.trans (SimpleGraph.Dart.ext _ _ rfl)

private lemma rmpWitness_edge_uses : (rmpWitnessInst.line ()).usesEdge rmpWitnessEdge := by
  rw [DirectedLine.usesEdge_def, DirectedLine.edges_def, DirectedLine.walk_def]
  dsimp only [rmpWitnessInst, rmpWitnessLine, SimpleGraph.Walk.edges, SimpleGraph.Walk.darts]
  simp

private lemma rmpDPTN_mem0 : (0 : Fin 2) ∈ rmpWitnessEdge.1 := by decide
private lemma rmpDPTN_mem1 : (1 : Fin 2) ∈ rmpWitnessEdge.1 := by decide

private lemma rmpWitness_lineEdgeFinset : rmpWitnessInst.lineEdgeFinset () = {rmpWitnessEdge} := by
  ext c
  rw [LinePlanningInstance.mem_lineEdgeFinset_iff, rmpWitness_edge_eq c]
  exact iff_of_true rmpWitness_edge_uses (Finset.mem_singleton.mpr rfl)

private lemma rmpWitness_maxLineFreq : rmpWitnessInst.maxLineFreq () = 1 :=
  le_antisymm (LinePlanningInstance.maxLineFreq_le rmpWitnessInst rmpWitness_edge_uses)
    ((LinePlanningInstance.le_maxLineFreq_iff rmpWitnessInst).mpr fun _ _ ↦ le_rfl)

private lemma rmpWitness_linePlanLPFeasible :
    IsLinePlanLPFeasible rmpWitnessInst (fun _ ↦ 1) (fun _ ↦ 1) := by
  refine ⟨fun _ ↦ zero_le_one, fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun c ↦ ?_, fun ℓ ↦ ?_, ?_⟩
  · have hc : rmpWitnessInst.linesOnEdge c ⊆ {()} := fun ℓ _ ↦ Finset.mem_singleton.mpr rfl
    calc
      ∑ ℓ ∈ rmpWitnessInst.linesOnEdge c, (1 : ℝ) ≤ ∑ ℓ ∈ ({()} : Finset Unit), (1 : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hc (fun _ _ _ ↦ zero_le_one)
      _ = rmpWitnessInst.maxFreq c := by simp
  · rw [rmpWitness_maxLineFreq]; norm_num
  · simp

private lemma rmpWitness_walkCost_pot {V : Type*} {Q : V → V → Type*} (wgt : TauCeti.Assignment Q ℝ)
    (pot : V → ℝ) (harc : ∀ u v (e : Q u v), pot u ≤ wgt e + pot v) :
    ∀ {u v : V} (w : TauCeti.ArrowWalk Q u v), pot u ≤ TauCeti.walkCost wgt w + pot v := by
  intro u v w
  induction w with
  | nil => simp [TauCeti.walkCost_nil]
  | @cons x y p e ih =>
    have ha := harc x y e
    change pot u ≤ TauCeti.walkCost wgt (TauCeti.ArrowWalk.cons p e) + pot y
    rw [TauCeti.walkCost_cons]
    linarith

private lemma rmpWitness_mem0 : (0 : Fin 2) ∈ (rmpWitnessInst.line ()).support :=
  DirectedLine.fst_mem_support_of_mem_darts rmpWitness_dart_mem

private lemma rmpWitness_mem1 : (1 : Fin 2) ∈ (rmpWitnessInst.line ()).support :=
  DirectedLine.snd_mem_support_of_mem_darts rmpWitness_dart_mem

private def rmpCGNWalk :
    TauCeti.ArrowWalk (CGNHom rmpWitnessInst) (.station 0) (.station 1) :=
  (((TauCeti.ArrowWalk.nil (.station 0)).cons (CGNHom.board () 0 rmpWitness_mem0)).cons
    (CGNHom.run () rmpWitnessDart rmpWitness_dart_mem)).cons
    (CGNHom.alight () 1 rmpWitness_mem1)

private def rmpCGNRoute : CGNRoute rmpWitnessInst () :=
  ⟨rmpCGNWalk, by
    rw [TauCeti.ArrowWalk.isPath_def]
    refine List.Nodup.of_map (fun v : CGNVertex rmpWitnessInst ↦
      match v with
      | .station s => (s : ℕ)
      | .travel _ s _ => 10 + s) ?_
    dsimp only [rmpCGNWalk]
    erw [TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_cons,
      TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil]
    simp⟩

private lemma rmpCGNRoute_time : cgnRouteTime rmpWitnessInst rmpCGNRoute = 1 := by
  rw [cgnRouteTime_eq_walkCost_sub rmpWitnessInst (by decide : (0 : Fin 2) ≠ 1)]
  dsimp only [rmpCGNRoute, rmpCGNWalk]
  erw [TauCeti.walkCost_cons, cgnArcTime_alight,
    TauCeti.walkCost_cons, cgnArcTime_run,
    TauCeti.walkCost_cons, cgnArcTime_board,
    TauCeti.walkCost_nil]
  dsimp only [rmpWitnessInst]
  norm_num

private def rmpCGNPot : CGNVertex rmpWitnessInst → ℝ
  | .station 0 => 4
  | .station 1 => 0
  | .travel _ 0 _ => 3
  | .travel _ 1 _ => 1

/-- Non-degenerate joint-hypothesis witness for `IsCGNRMPDualFeasible`, `cgnRMP_weak_duality`,
and `cgnRMP_optimal_of_reducedCost_nonneg` on a 2-station 1-line network with positive demand
`1`, positive primal objective `1`, nonzero dual demand multiplier `μ () = 2`, nonzero running-arc
capacity multiplier `lam = 1`, zero duality gap, and nonnegative reduced cost on all CGN routes. -/
theorem exists_nontrivial_cgnRMP_optimal :
    ∃ (inst : LinePlanningInstance (Fin 2) Unit Unit)
      (Pbar : ∀ k : Unit, Finset (CGNRoute inst k))
      (x : ∀ k : Unit, CGNRoute inst k → ℝ) (u : Unit → ℝ) (y z : Unit → ℝ)
      (μ : Unit → ℝ) (lam : TauCeti.Assignment (CGNHom inst) ℝ)
      (νFreq : inst.ptn.edgeSet → ℝ) (νLink : Unit → ℝ) (νBud : ℝ) (νZ : Unit → ℝ),
      ∀ [Fintype inst.ptn.edgeSet],
        0 < inst.demand () ∧ 0 < cgnObj inst x u ∧ 0 < μ () ∧
        (∃ a b, ∃ (e : CGNHom inst a b), 0 < lam e) ∧
        IsRestrictedCGNRMPFeasible inst Pbar x u y z ∧
        IsCGNRMPDualFeasible inst Pbar μ lam νFreq νLink νBud νZ ∧
        cgnRMPDualObj inst μ νFreq νBud νZ = cgnObj inst x u ∧
        (∀ k (p : CGNRoute inst k), 0 ≤ cgnReducedCost inst μ lam k p) ∧
        cgnObj inst x u = cgnRMPOptVal inst (fun k ↦ cgnRouteFinset inst k) ∧
        cgnRMPOptVal inst Pbar = cgnRMPOptVal inst (fun k ↦ cgnRouteFinset inst k) := by
  classical
  let Pbar : ∀ k : Unit, Finset (CGNRoute rmpWitnessInst k) := fun | () => {rmpCGNRoute}
  let x : ∀ k : Unit, CGNRoute rmpWitnessInst k → ℝ :=
    fun | (), p => if p = rmpCGNRoute then 1 else 0
  let u : Unit → ℝ := fun _ ↦ 0
  let y : Unit → ℝ := fun _ ↦ 1
  let z : Unit → ℝ := fun _ ↦ 1
  let μ : Unit → ℝ := fun _ ↦ 2
  let lam : TauCeti.Assignment (CGNHom rmpWitnessInst) ℝ :=
    fun _ _ e ↦ if CGNHom.isRunning e then 1 else 0
  let νFreq : rmpWitnessInst.ptn.edgeSet → ℝ := fun _ ↦ 1
  let νLink : Unit → ℝ := fun _ ↦ 0
  let νBud : ℝ := 0
  let νZ : Unit → ℝ := fun _ ↦ 0
  have hobj : cgnObj rmpWitnessInst x u = 1 := by
    rw [cgnObj_def]
    have hsum : ∑ p ∈ cgnRouteFinset rmpWitnessInst (),
        cgnRouteTime rmpWitnessInst p * x () p = 1 := by
      rw [Finset.sum_eq_single rmpCGNRoute
        (fun p _ hne ↦ by simp [x, hne])
        (fun hm ↦ absurd (mem_cgnRouteFinset rmpWitnessInst rmpCGNRoute) hm)]
      simp [x, rmpCGNRoute_time]
    simp [u, hsum]
  have hdualObj : cgnRMPDualObj rmpWitnessInst μ νFreq νBud νZ = 1 := by
    rw [cgnRMPDualObj_def]
    have hf : ∑ c : rmpWitnessInst.ptn.edgeSet, rmpWitnessInst.maxFreq c * νFreq c = 1 := by
      rw [Finset.sum_eq_single rmpWitnessEdge
        (fun c _ hne ↦ absurd (rmpWitness_edge_eq c) hne)
        (fun hm ↦ absurd (Finset.mem_univ rmpWitnessEdge) hm)]
      simp [νFreq]
    rw [hf]
    simp [μ, νBud, νZ]
    norm_num
  have hprimal : IsRestrictedCGNRMPFeasible rmpWitnessInst Pbar x u y z := by
    refine ⟨⟨fun k p ↦ by cases k; dsimp only [x]; split_ifs <;> norm_num,
      fun _ ↦ le_rfl, fun k ↦ ?_, fun a _ ↦ ?_⟩, rmpWitness_linePlanLPFeasible, ?_⟩
    · cases k
      have hle : x () rmpCGNRoute ≤ ∑ p ∈ cgnRouteFinset rmpWitnessInst (), x () p :=
        Finset.single_le_sum (fun p _ ↦ by dsimp only [x]; split_ifs <;> norm_num)
          (mem_cgnRouteFinset rmpWitnessInst rmpCGNRoute)
      have hx1 : x () rmpCGNRoute = 1 := by simp [x]
      dsimp only [rmpWitnessInst]
      linarith
    · intro ℓ _
      cases ℓ
      have hsub :
          (∑ p ∈ (cgnRouteFinset rmpWitnessInst ()).filter (fun p ↦ a ∈ p.1.arrows), x () p) ≤
          ∑ p ∈ cgnRouteFinset rmpWitnessInst (), x () p :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun p _ _ ↦ by dsimp only [x]; split_ifs <;> norm_num)
      have htot : ∑ p ∈ cgnRouteFinset rmpWitnessInst (), x () p = 1 := by
        rw [Finset.sum_eq_single rmpCGNRoute
          (fun p _ hne ↦ by simp [x, hne])
          (fun hm ↦ absurd (mem_cgnRouteFinset rmpWitnessInst rmpCGNRoute) hm)]
        simp [x]
      simpa [Fintype.sum_unique, y, htot] using hsub
    · intro k p hp
      cases k
      simp only [Pbar, Finset.mem_singleton] at hp
      simp [x, hp]
  have hrc : ∀ k (p : CGNRoute rmpWitnessInst k),
      0 ≤ cgnReducedCost rmpWitnessInst μ lam k p := by
    intro k p
    cases k
    rw [cgnReducedCost_eq_walkCost_sub]
    have hwalk := rmpWitness_walkCost_pot (cgnPricingArcWeight rmpWitnessInst lam) rmpCGNPot
      (fun u₀ v₀ e ↦ ?_) p.1
    · dsimp only [rmpCGNPot, μ, rmpWitnessInst] at hwalk ⊢
      linarith
    · cases u₀ with
      | station s => cases v₀ with
        | station _ => exact PEmpty.elim e
        | travel ℓ s' hs =>
          rcases e with ⟨rfl⟩
          change rmpCGNPot (.station s) ≤
            cgnPricingArcWeight rmpWitnessInst lam
              (CGNHom.board (inst := rmpWitnessInst) ℓ s hs) +
            rmpCGNPot (.travel ℓ s hs)
          rw [cgnPricingArcWeight_apply, cgnArcTime_board]
          have hlam0 : lam (CGNHom.board (inst := rmpWitnessInst) ℓ s hs) = 0 := by
            simp [lam, CGNHom.not_isRunning_board]
          rw [hlam0]
          fin_cases s <;> dsimp only [rmpCGNPot, rmpWitnessInst] <;> norm_num
      | travel ℓ s hs => cases v₀ with
        | station s' =>
          rcases e with ⟨rfl⟩
          change rmpCGNPot (.travel ℓ s hs) ≤
            cgnPricingArcWeight rmpWitnessInst lam
              (CGNHom.alight (inst := rmpWitnessInst) ℓ s hs) +
            rmpCGNPot (.station s)
          rw [cgnPricingArcWeight_apply, cgnArcTime_alight]
          have hlam0 : lam (CGNHom.alight (inst := rmpWitnessInst) ℓ s hs) = 0 := by
            simp [lam, CGNHom.not_isRunning_alight]
          rw [hlam0]
          fin_cases s <;> dsimp only [rmpCGNPot, rmpWitnessInst] <;> norm_num
        | travel ℓ' s' hs' =>
          rcases e with ⟨rfl, d, hd, rfl, rfl⟩
          cases ℓ
          obtain rfl := rmpWitness_dart_eq hd
          change rmpCGNPot (.travel () rmpWitnessDart.fst _) ≤
            cgnPricingArcWeight rmpWitnessInst lam
              (CGNHom.run (inst := rmpWitnessInst) () rmpWitnessDart rmpWitness_dart_mem) +
            rmpCGNPot (.travel () rmpWitnessDart.snd _)
          rw [cgnPricingArcWeight_apply, cgnArcTime_run]
          have hlam1 :
              lam (CGNHom.run (inst := rmpWitnessInst) () rmpWitnessDart rmpWitness_dart_mem) =
                1 := by
            simp [lam, CGNHom.isRunning_run]
          rw [hlam1]
          dsimp only [rmpCGNPot, rmpWitnessInst, rmpWitnessDart]
          norm_num
  have hdual : IsCGNRMPDualFeasible rmpWitnessInst Pbar μ lam νFreq νLink νBud νZ := by
    refine ⟨fun _ ↦ by norm_num, fun _ _ e ↦ by dsimp [lam]; split_ifs <;> norm_num,
      fun _ _ e h ↦ by simp [lam, h], fun _ ↦ zero_le_one, fun _ ↦ le_rfl, le_rfl,
      fun _ ↦ le_rfl, fun k p _ ↦ hrc k p, fun _ ↦ by dsimp [μ, rmpWitnessInst]; norm_num,
      fun ℓ ↦ ?_, fun ℓ ↦ ?_⟩
    · cases ℓ
      have hrhs : ∑ c ∈ rmpWitnessInst.lineEdgeFinset (), νFreq c + νLink () +
          rmpWitnessInst.varCost () * νBud = 1 := by
        rw [rmpWitness_lineEdgeFinset]
        simp [νFreq, νLink, νBud]
      rw [hrhs]
      refine (Finset.sum_le_sum_of_subset_of_nonneg
        (t := {(⟨_, _,
          CGNHom.run (inst := rmpWitnessInst) () rmpWitnessDart rmpWitness_dart_mem⟩ :
          Σ u v : CGNVertex rmpWitnessInst, CGNHom rmpWitnessInst u v)})
        (fun a ha ↦ Finset.mem_singleton.mpr ?_)
        (fun _ _ _ ↦ by dsimp [lam]; split_ifs <;> norm_num)).trans_eq ?_
      · have ha' : a ∈ Finset.univ.filter
            (fun a : Σ u v : CGNVertex rmpWitnessInst, CGNHom rmpWitnessInst u v ↦
              CGNHom.isRunning a.2.2 ∧ CGNHom.arcLine a.2.2 = some ()) := by convert ha
        obtain ⟨hrun, _⟩ := (Finset.mem_filter.mp ha').2
        rcases a with ⟨u₁, v₁, e₁⟩
        obtain ⟨ℓ₁, d₁, hd₁, hu₁, hv₁, _⟩ := CGNHom.exists_run_of_isRunning e₁ hrun
        cases ℓ₁
        obtain rfl := rmpWitness_dart_eq hd₁
        subst hu₁ hv₁
        rw [Subsingleton.elim e₁
          (CGNHom.run (inst := rmpWitnessInst) () rmpWitnessDart rmpWitness_dart_mem)]
      · rw [Finset.sum_singleton]
        have hlam1 :
            lam (CGNHom.run (inst := rmpWitnessInst) () rmpWitnessDart rmpWitness_dart_mem) = 1 :=
          ite_eq_left_iff.mpr fun h ↦
            absurd (CGNHom.isRunning_run (inst := rmpWitnessInst) () rmpWitnessDart
              rmpWitness_dart_mem) h
        dsimp only [rmpWitnessInst]
        rw [hlam1, one_mul]
    · simp [νLink, νBud, νZ]
  have heq : cgnRMPDualObj rmpWitnessInst μ νFreq νBud νZ = cgnObj rmpWitnessInst x u :=
    hdualObj.trans hobj.symm
  obtain ⟨hopt1, hopt2⟩ :=
    cgnRMP_optimal_of_reducedCost_nonneg rmpWitnessInst hprimal hdual heq hrc
  refine ⟨rmpWitnessInst, Pbar, x, u, y, z, μ, lam, νFreq, νLink, νBud, νZ, ?_⟩
  intro hfin
  rw [Subsingleton.elim hfin (@SimpleGraph.fintypeEdgeSet _ rmpWitnessInst.ptn
    Sym2.instFintype instDecidableRelRMPWitnessPTN)]
  exact ⟨by norm_num, by rw [hobj]; norm_num, by dsimp [μ]; norm_num,
    ⟨_, _, CGNHom.run (inst := rmpWitnessInst) () rmpWitnessDart rmpWitness_dart_mem, by
      have hlam1 :
          lam (CGNHom.run (inst := rmpWitnessInst) () rmpWitnessDart rmpWitness_dart_mem) = 1 :=
        ite_eq_left_iff.mpr fun h ↦
          absurd (CGNHom.isRunning_run (inst := rmpWitnessInst) () rmpWitnessDart
            rmpWitness_dart_mem) h
      rw [hlam1]; norm_num⟩,
    hprimal, hdual, heq, hrc, hopt1, hopt2⟩

private def rmpDPTNWalk :
    TauCeti.ArrowWalk (DPTNHom rmpWitnessInst) (.od 0) (.od 1) :=
  (((TauCeti.ArrowWalk.nil (.od 0)).cons
    (DPTNHom.board (inst := rmpWitnessInst) 0 rmpWitnessEdge rmpDPTN_mem0)).cons
    (DPTNHom.run (inst := rmpWitnessInst) rmpWitnessDart)).cons
    (DPTNHom.alight (inst := rmpWitnessInst) 1 rmpWitnessEdge rmpDPTN_mem1)

private lemma rmpDPTNWalk_arrows :
    rmpDPTNWalk.arrows =
      [⟨_, _, DPTNHom.board (inst := rmpWitnessInst) 0 rmpWitnessEdge rmpDPTN_mem0⟩,
       ⟨_, _, DPTNHom.run (inst := rmpWitnessInst) rmpWitnessDart⟩,
       ⟨_, _, DPTNHom.alight (inst := rmpWitnessInst) 1 rmpWitnessEdge rmpDPTN_mem1⟩] := by
  dsimp only [rmpDPTNWalk]
  erw [TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_cons,
    TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil]
  rfl

private def rmpDPTNRoute : DPTNRoute rmpWitnessInst () :=
  ⟨rmpDPTNWalk, by
    rw [TauCeti.ArrowWalk.isPath_def]
    refine List.Nodup.of_map (fun v : DPTNVertex rmpWitnessInst ↦
      match v with
      | .od s => (s : ℕ)
      | .trv s _ _ .dep => 10 + s
      | .trv s _ _ .arr => 20 + s) ?_
    dsimp only [rmpDPTNWalk]
    erw [TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_cons,
      TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil]
    simp⟩

private lemma rmpDPTNWalk_vertices :
    rmpDPTNWalk.vertices =
      [.od 0,
       .trv 0 rmpWitnessEdge rmpDPTN_mem0 .dep,
       .trv 1 ⟨rmpWitnessDart.edge, rmpWitnessDart.edge_mem⟩ (Sym2.mem_mk_right 0 1) .arr,
       .od 1] := by
  dsimp only [rmpDPTNWalk]
  erw [TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_cons,
    TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil]
  rfl

private lemma rmpDPTNRoute_isRoute : IsDPTNRoute rmpWitnessInst rmpDPTNRoute := by
  rw [isDPTNRoute_def]
  dsimp only [rmpDPTNRoute]
  rw [rmpDPTNWalk_vertices]
  dsimp only [List.tail, List.dropLast]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl) s hs <;> cases hs

private lemma rmpDPTNRoute_time : dptnRouteTime rmpWitnessInst rmpDPTNRoute = 1 := by
  rw [dptnRouteTime_def]
  dsimp only [rmpDPTNRoute, rmpDPTNWalk]
  erw [TauCeti.walkCost_cons, dptnArcTime_alight,
    TauCeti.walkCost_cons, dptnArcTime_run,
    TauCeti.walkCost_cons, dptnArcTime_board,
    TauCeti.walkCost_nil]
  dsimp only [rmpWitnessInst]
  norm_num

private lemma dptnLines_dep_arr_iff {s s' : Fin 2} {c c' : rmpWitnessInst.ptn.edgeSet}
    {hc : s ∈ c.1} {hc' : s' ∈ c'.1}
    (e : DPTNHom rmpWitnessInst (.trv s c hc .dep) (.trv s' c' hc' .arr)) (ℓ : Unit) :
    ℓ ∈ dptnLines rmpWitnessInst e ↔
      ∃ hadj : rmpWitnessInst.ptn.Adj s s',
        (⟨(s, s'), hadj⟩ : rmpWitnessInst.ptn.Dart) ∈ (rmpWitnessInst.line ℓ).darts := by
  rcases e with ⟨⟨rfl, hadj, hedge⟩⟩
  have hc_eq : (⟨s(s, s'), hadj⟩ : rmpWitnessInst.ptn.edgeSet) = c := Subtype.ext hedge
  subst hc_eq
  erw [show (⟨⟨rfl, hadj, hedge⟩⟩ :
      DPTNHom rmpWitnessInst (.trv s ⟨s(s, s'), hadj⟩ hc .dep)
        (.trv s' ⟨s(s, s'), hadj⟩ hc' .arr)) =
      DPTNHom.run ⟨(s, s'), hadj⟩ from rfl,
    mem_dptnLines_run_iff]
  exact ⟨fun h ↦ ⟨hadj, h⟩, fun ⟨_, h⟩ ↦ h⟩

private def rmpDPTNPot : DPTNVertex rmpWitnessInst → ℝ
  | .od 0 => 2
  | .od 1 => 0
  | .trv 0 _ _ _ => 2
  | .trv 1 _ _ _ => 0

/-- Non-degenerate joint-hypothesis witness for `IsDPTNRMPDualFeasible`, `dptnRMP_weak_duality`,
and `dptnRMP_optimal_of_reducedCost_nonneg` on a 2-station 1-line network with positive demand
`1`, positive primal objective `1`, nonzero dual demand multiplier `μ () = 2`, nonzero
running/dwelling capacity multiplier `lam = 1`, zero duality gap, and nonnegative reduced cost on
all feasible DPTN routes. -/
theorem exists_nontrivial_dptnRMP_optimal :
    ∃ (inst : LinePlanningInstance (Fin 2) Unit Unit)
      (Qbar : ∀ k : Unit, Finset (DPTNRoute inst k))
      (x : ∀ k : Unit, DPTNRoute inst k → ℝ) (u : Unit → ℝ) (y z : Unit → ℝ)
      (μ : Unit → ℝ) (lam : TauCeti.Assignment (DPTNHom inst) ℝ)
      (νFreq : inst.ptn.edgeSet → ℝ) (νLink : Unit → ℝ) (νBud : ℝ) (νZ : Unit → ℝ),
      ∀ [Fintype inst.ptn.edgeSet],
        0 < inst.demand () ∧ 0 < dptnObj inst x u ∧ 0 < μ () ∧
        (∃ a b, ∃ (e : DPTNHom inst a b), 0 < lam e) ∧
        IsRestrictedDPTNRMPFeasible inst Qbar x u y z ∧
        IsDPTNRMPDualFeasible inst Qbar μ lam νFreq νLink νBud νZ ∧
        dptnRMPDualObj inst μ νFreq νBud νZ = dptnObj inst x u ∧
        (∀ k (q : DPTNRoute inst k), IsDPTNRoute inst q →
          0 ≤ dptnReducedCost inst μ lam k q) ∧
        dptnObj inst x u = dptnRMPOptVal inst (fun k ↦ dptnRouteFinset inst k) ∧
        dptnRMPOptVal inst Qbar = dptnRMPOptVal inst (fun k ↦ dptnRouteFinset inst k) := by
  classical
  let Qbar : ∀ k : Unit, Finset (DPTNRoute rmpWitnessInst k) := fun | () => {rmpDPTNRoute}
  let x : ∀ k : Unit, DPTNRoute rmpWitnessInst k → ℝ :=
    fun | (), q => if q = rmpDPTNRoute then 1 else 0
  let u : Unit → ℝ := fun _ ↦ 0
  let y : Unit → ℝ := fun _ ↦ 1
  let z : Unit → ℝ := fun _ ↦ 1
  let μ : Unit → ℝ := fun _ ↦ 2
  let lam : TauCeti.Assignment (DPTNHom rmpWitnessInst) ℝ :=
    fun _ _ e ↦ if DPTNHom.isRD e then 1 else 0
  let νFreq : rmpWitnessInst.ptn.edgeSet → ℝ := fun _ ↦ 1
  let νLink : Unit → ℝ := fun _ ↦ 0
  let νBud : ℝ := 0
  let νZ : Unit → ℝ := fun _ ↦ 0
  have hmem_fin : rmpDPTNRoute ∈ dptnRouteFinset rmpWitnessInst () :=
    (mem_dptnRouteFinset_iff rmpWitnessInst).mpr rmpDPTNRoute_isRoute
  have hobj : dptnObj rmpWitnessInst x u = 1 := by
    rw [dptnObj_def]
    have hsum : ∑ q ∈ dptnRouteFinset rmpWitnessInst (),
        dptnRouteTime rmpWitnessInst q * x () q = 1 := by
      rw [Finset.sum_eq_single rmpDPTNRoute
        (fun q _ hne ↦ by simp [x, hne])
        (fun hm ↦ absurd hmem_fin hm)]
      simp [x, rmpDPTNRoute_time]
    simp [u, hsum]
  have hdualObj : dptnRMPDualObj rmpWitnessInst μ νFreq νBud νZ = 1 := by
    rw [dptnRMPDualObj_def]
    have hf : ∑ c : rmpWitnessInst.ptn.edgeSet, rmpWitnessInst.maxFreq c * νFreq c = 1 := by
      rw [Finset.sum_eq_single rmpWitnessEdge
        (fun c _ hne ↦ absurd (rmpWitness_edge_eq c) hne)
        (fun hm ↦ absurd (Finset.mem_univ rmpWitnessEdge) hm)]
      simp [νFreq]
    rw [hf]
    simp [μ, νBud, νZ]
    norm_num
  have hprimal : IsRestrictedDPTNRMPFeasible rmpWitnessInst Qbar x u y z := by
    refine ⟨⟨fun k q ↦ by cases k; dsimp only [x]; split_ifs <;> norm_num,
      fun _ ↦ le_rfl, fun k ↦ ?_, fun a ha ↦ ?_⟩, rmpWitness_linePlanLPFeasible, ?_⟩
    · cases k
      have hle : x () rmpDPTNRoute ≤ ∑ q ∈ dptnRouteFinset rmpWitnessInst (), x () q :=
        Finset.single_le_sum (fun q _ ↦ by dsimp only [x]; split_ifs <;> norm_num) hmem_fin
      have hx1 : x () rmpDPTNRoute = 1 := by simp [x]
      dsimp only [rmpWitnessInst]
      linarith
    · have hcap_nonneg : 0 ≤ ∑ ℓ ∈ dptnLines rmpWitnessInst a.2.2,
          rmpWitnessInst.lineCap ℓ * y ℓ :=
        Finset.sum_nonneg fun ℓ _ ↦ by dsimp [y]; norm_num
      by_cases ha_mem : a ∈ rmpDPTNRoute.1.arrows
      · have harc : () ∈ dptnLines rmpWitnessInst a.2.2 := by
          have ha' : a ∈ rmpDPTNWalk.arrows := ha_mem
          rw [rmpDPTNWalk_arrows] at ha'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
          rcases ha' with rfl | rfl | rfl
          · exact absurd ha (DPTNHom.not_isRD_board _ _ _)
          · rw [mem_dptnLines_run_iff]; exact rmpWitness_dart_mem
          · exact absurd ha (DPTNHom.not_isRD_alight _ _ _)
        have hsub :
            (∑ q ∈ (dptnRouteFinset rmpWitnessInst ()).filter (fun q ↦ a ∈ q.1.arrows),
              x () q) ≤
            ∑ q ∈ dptnRouteFinset rmpWitnessInst (), x () q :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun q _ _ ↦ by dsimp only [x]; split_ifs <;> norm_num)
        have htot : ∑ q ∈ dptnRouteFinset rmpWitnessInst (), x () q = 1 := by
          rw [Finset.sum_eq_single rmpDPTNRoute
            (fun q _ hne ↦ by simp [x, hne])
            (fun hm ↦ absurd hmem_fin hm)]
          simp [x]
        have hrhs : 1 ≤ ∑ ℓ ∈ dptnLines rmpWitnessInst a.2.2,
            rmpWitnessInst.lineCap ℓ * y ℓ := by
          have h1 := Finset.single_le_sum
            (f := fun ℓ ↦ rmpWitnessInst.lineCap ℓ * y ℓ)
            (fun ℓ _ ↦ by dsimp [y]; norm_num) harc
          simpa [y] using h1
        have hsub1 :
            (∑ q ∈ (dptnRouteFinset rmpWitnessInst ()).filter (fun q ↦ a ∈ q.1.arrows),
              x () q) ≤ 1 := hsub.trans_eq htot
        rw [Fintype.sum_unique, show (default : Unit) = () from rfl]
        convert hsub1.trans hrhs
      · have hzero :
            ∑ q ∈ (dptnRouteFinset rmpWitnessInst ()).filter (fun q ↦ a ∈ q.1.arrows),
              x () q = 0 := by
          refine Finset.sum_eq_zero fun q hq ↦ ?_
          have hne : q ≠ rmpDPTNRoute := by
            rintro rfl; exact ha_mem (Finset.mem_filter.mp hq).2
          simp [x, hne]
        simpa [Fintype.sum_unique, hzero] using hcap_nonneg
    · intro k q hq
      cases k
      simp only [Qbar, Finset.mem_singleton] at hq
      simp [x, hq]
  have hrc : ∀ k (q : DPTNRoute rmpWitnessInst k), IsDPTNRoute rmpWitnessInst q →
      0 ≤ dptnReducedCost rmpWitnessInst μ lam k q := by
    intro k q _
    cases k
    rw [dptnReducedCost_eq_walkCost_sub]
    have hwalk := rmpWitness_walkCost_pot (dptnPricingArcWeight rmpWitnessInst lam) rmpDPTNPot
      (fun u₀ v₀ e ↦ ?_) q.1
    · dsimp only [rmpDPTNPot, μ] at hwalk ⊢
      linarith
    · cases u₀ with
      | od s => cases v₀ with
        | od _ => exact PEmpty.elim e
        | trv s' c hc k => cases k with
          | arr => exact PEmpty.elim e
          | dep =>
            rcases e with ⟨rfl⟩
            change rmpDPTNPot (.od s) ≤
              dptnPricingArcWeight rmpWitnessInst lam
                (DPTNHom.board (inst := rmpWitnessInst) s c hc) +
              rmpDPTNPot (.trv s c hc .dep)
            rw [dptnPricingArcWeight_apply, dptnArcTime_board]
            have hlam0 : lam (DPTNHom.board (inst := rmpWitnessInst) s c hc) = 0 := by
              simp [lam, DPTNHom.not_isRD_board]
            rw [hlam0]
            fin_cases s <;> dsimp only [rmpDPTNPot] <;> norm_num
      | trv s c hc k => cases k with
        | dep => cases v₀ with
          | od _ => exact PEmpty.elim e
          | trv s' c' hc' k' => cases k' with
            | dep => exact PEmpty.elim e
            | arr =>
              rcases e with ⟨rfl, hadj, hedge⟩
              have hc_eq : (⟨s(s, s'), hadj⟩ : rmpWitnessInst.ptn.edgeSet) = c :=
                Subtype.ext hedge
              subst hc_eq
              change rmpDPTNPot (.trv s _ hc .dep) ≤
                dptnPricingArcWeight rmpWitnessInst lam
                  (DPTNHom.run (inst := rmpWitnessInst) ⟨(s, s'), hadj⟩) +
                rmpDPTNPot (.trv s' _ hc' .arr)
              rw [dptnPricingArcWeight_apply, dptnArcTime_run]
              have hlam1 :
                  lam (DPTNHom.run (inst := rmpWitnessInst) ⟨(s, s'), hadj⟩) = 1 :=
                ite_eq_left_iff.mpr fun h ↦
                  absurd (DPTNHom.isRD_run (inst := rmpWitnessInst) ⟨(s, s'), hadj⟩) h
              rw [hlam1]
              fin_cases s <;> fin_cases s' <;> dsimp only [rmpDPTNPot, rmpWitnessInst] <;> norm_num
        | arr => cases v₀ with
          | od s' =>
            rcases e with ⟨rfl⟩
            change rmpDPTNPot (.trv s c hc .arr) ≤
              dptnPricingArcWeight rmpWitnessInst lam
                (DPTNHom.alight (inst := rmpWitnessInst) s c hc) +
              rmpDPTNPot (.od s)
            rw [dptnPricingArcWeight_apply, dptnArcTime_alight]
            have hlam0 : lam (DPTNHom.alight (inst := rmpWitnessInst) s c hc) = 0 := by
              simp [lam, DPTNHom.not_isRD_alight]
            rw [hlam0]
            fin_cases s <;> dsimp only [rmpDPTNPot] <;> norm_num
          | trv s' c' hc' k' => cases k' with
            | arr => exact PEmpty.elim e
            | dep =>
              rcases e with ⟨⟨rfl, hne⟩, _⟩
              exact absurd ((rmpWitness_edge_eq c).trans (rmpWitness_edge_eq c').symm) hne
  have hdual : IsDPTNRMPDualFeasible rmpWitnessInst Qbar μ lam νFreq νLink νBud νZ := by
    refine ⟨fun _ ↦ by norm_num, fun _ _ e ↦ by dsimp [lam]; split_ifs <;> norm_num,
      fun _ _ e h ↦ by simp [lam, h], fun _ ↦ zero_le_one, fun _ ↦ le_rfl, le_rfl,
      fun _ ↦ le_rfl, fun k q _ hq ↦ hrc k q hq,
      fun _ ↦ by dsimp [μ, rmpWitnessInst]; norm_num, fun ℓ ↦ ?_, fun ℓ ↦ ?_⟩
    · cases ℓ
      have hrhs : ∑ c ∈ rmpWitnessInst.lineEdgeFinset (), νFreq c + νLink () +
          rmpWitnessInst.varCost () * νBud = 1 := by
        rw [rmpWitness_lineEdgeFinset]
        simp [νFreq, νLink, νBud]
      rw [hrhs]
      refine (Finset.sum_le_sum_of_subset_of_nonneg
        (t := {(⟨_, _, DPTNHom.run (inst := rmpWitnessInst) rmpWitnessDart⟩ :
          Σ u v : DPTNVertex rmpWitnessInst, DPTNHom rmpWitnessInst u v)})
        (fun a ha ↦ Finset.mem_singleton.mpr ?_)
        (fun _ _ _ ↦ by dsimp [lam]; split_ifs <;> norm_num)).trans_eq ?_
      · have ha' : a ∈ Finset.univ.filter
            (fun a : Σ u v : DPTNVertex rmpWitnessInst, DPTNHom rmpWitnessInst u v ↦
              DPTNHom.isRD a.2.2 ∧ () ∈ dptnLines rmpWitnessInst a.2.2) := by convert ha
        obtain ⟨hrd, hline⟩ := (Finset.mem_filter.mp ha').2
        rcases a with ⟨u₀, v₀, e⟩
        cases u₀ with
        | od s => cases v₀ with
          | od _ => exact PEmpty.elim e
          | trv s' c hc k => cases k with
            | arr => exact PEmpty.elim e
            | dep =>
              rcases e with ⟨rfl⟩
              exact absurd hrd (DPTNHom.not_isRD_board _ _ _)
        | trv s c hc k => cases k with
          | dep => cases v₀ with
            | od _ => exact PEmpty.elim e
            | trv s' c' hc' k' => cases k' with
              | dep => exact PEmpty.elim e
              | arr =>
                rw [dptnLines_dep_arr_iff] at hline
                obtain ⟨_, hd⟩ := hline
                have hd_eq := rmpWitness_dart_eq hd
                obtain ⟨hs0, hs1⟩ : s = 0 ∧ s' = 1 :=
                  ⟨congrArg (fun d : rmpWitnessInst.ptn.Dart ↦ d.fst) hd_eq,
                   congrArg (fun d : rmpWitnessInst.ptn.Dart ↦ d.snd) hd_eq⟩
                subst hs0 hs1
                have hc_eq := rmpWitness_edge_eq c
                have hc'_eq := rmpWitness_edge_eq c'
                subst hc_eq hc'_eq
                rcases e with ⟨⟨_, _, _⟩⟩
                rfl
          | arr => cases v₀ with
            | od _ =>
              rcases e with ⟨rfl⟩
              exact absurd hrd (DPTNHom.not_isRD_alight _ _ _)
            | trv _ c' _ k' => cases k' with
              | arr => exact PEmpty.elim e
              | dep =>
                rcases e with ⟨⟨rfl, hne⟩, _⟩
                exact absurd ((rmpWitness_edge_eq c).trans (rmpWitness_edge_eq c').symm) hne
      · rw [Finset.sum_singleton]
        have hlam1 : lam (DPTNHom.run (inst := rmpWitnessInst) rmpWitnessDart) = 1 :=
          ite_eq_left_iff.mpr fun h ↦
            absurd (DPTNHom.isRD_run (inst := rmpWitnessInst) rmpWitnessDart) h
        dsimp only [rmpWitnessInst]
        rw [hlam1, one_mul]
    · simp [νLink, νBud, νZ]
  have heq : dptnRMPDualObj rmpWitnessInst μ νFreq νBud νZ = dptnObj rmpWitnessInst x u :=
    hdualObj.trans hobj.symm
  obtain ⟨hopt1, hopt2⟩ :=
    dptnRMP_optimal_of_reducedCost_nonneg rmpWitnessInst hprimal hdual heq hrc
  refine ⟨rmpWitnessInst, Qbar, x, u, y, z, μ, lam, νFreq, νLink, νBud, νZ, ?_⟩
  intro hfin
  rw [Subsingleton.elim hfin (@SimpleGraph.fintypeEdgeSet _ rmpWitnessInst.ptn
    Sym2.instFintype instDecidableRelRMPWitnessPTN)]
  exact ⟨by norm_num, by rw [hobj]; norm_num, by dsimp [μ]; norm_num,
    ⟨_, _, DPTNHom.run (inst := rmpWitnessInst) rmpWitnessDart, by
      have hlam1 : lam (DPTNHom.run (inst := rmpWitnessInst) rmpWitnessDart) = 1 :=
        ite_eq_left_iff.mpr fun h ↦
          absurd (DPTNHom.isRD_run (inst := rmpWitnessInst) rmpWitnessDart) h
      rw [hlam1]; norm_num⟩,
    hprimal, hdual, heq, hrc, hopt1, hopt2⟩

end ColumnGenWitnesses

end Papers.arxiv_2606_24386
