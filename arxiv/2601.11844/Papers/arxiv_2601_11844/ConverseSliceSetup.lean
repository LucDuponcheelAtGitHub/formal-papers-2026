module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Bi, Michèle Wigger, "Necessity of
   Cooperative Transmissions for Wireless MapReduce", arXiv:2601.11844 (v1),
   https://arxiv.org/abs/2601.11844. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_11844.ConverseFano
public import Papers.arxiv_2601_11844.CooperativeBounds

import Mathlib.Analysis.Normed.Field.Basic

/-!
# Subsystem Split Equivalences, Measurability, and Receiver-Side Fano Setup

Modular setup for the Section V non-cooperative sub-IVA converse
in `arXiv:2601.11844v1`:

1. **Step ordering on $\mathcal{V}^{\mathrm{Tx}}(\sigma)$**: `vtxStepEquiv`, `vtxStepEquiv_mono`,
   `vtxStepEquiv_lt_of_step_lt`, `step_lt_of_txSubIva_mem`.
2. **Tripartite message/noise/channel decompositions**: `subsysMsgEquiv`, `subsysNoiseEquiv`,
   `subsysFullEquiv` and their `MeasurePreserving` properties, plus transmitter-cancellation
   splits `subsysRxJ0_split`, `subsysRxF_split`, measurability of all induced channel maps, and
   Fubini slicing of the error event `subsysErrSplit`.
3. **Receiver-side Fano bound on $\mathcal{V}^{\mathrm{Rx}}(\sigma(1))$**: `subsys_P1_fano_bound`.

## Source correspondence

In `isit2026_ver7.tex` (`arXiv:2601.11844v1`):
- Section V, Lemma 2 proof (Eq. (39), Eq. (41), and `isit2026_ver7.tex:889–891`).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_11844

open MeasureTheory ProbabilityTheory InformationTheory TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix ComplexOrder

/-! ### 1. Step Ordering on `txSubIvaSet` and Uniform Finite Entropy -/

/-- Order-consistent enumeration of $\mathcal{V}^{\mathrm{Tx}}(\sigma)$ sorted by nondecreasing
step index $(\sigma^{-1}(q))_1$. -/
def vtxStepEquiv {K r : ℕ} (σ : Equiv.Perm (Fin K)) :
    Fin (txSubIvaSet (r := r) σ).card ≃ ↥(txSubIvaSet (r := r) σ) :=
  let s : Finset ↥(txSubIvaSet (r := r) σ) := Finset.univ
  let step : ↥(txSubIvaSet (r := r) σ) → ℕ := fun a ↦ (σ.symm a.1.1.1).1
  let leStep : ↥(txSubIvaSet (r := r) σ) → ↥(txSubIvaSet (r := r) σ) → Bool :=
    fun a b ↦ decide (step a ≤ step b)
  let l := s.toList.mergeSort leStep
  have hperm : l.Perm s.toList := List.mergeSort_perm s.toList leStep
  have hnodup : l.Nodup := hperm.nodup_iff.mpr s.nodup_toList
  have hlen : l.length = (txSubIvaSet (r := r) σ).card := by
    rw [hperm.length_eq, Finset.length_toList, Finset.card_univ, Fintype.card_coe]
  { toFun := fun k ↦ l[k.1]'(by omega)
    invFun := fun a ↦ ⟨l.idxOf a, by
      have hlt := List.idxOf_lt_length_iff.mpr
        (hperm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ a)))
      omega⟩
    left_inv := fun k ↦ by
      ext
      exact hnodup.idxOf_getElem k.1 (by omega)
    right_inv := fun a ↦ List.getElem_idxOf _ }

lemma vtxStepEquiv_mono {K r : ℕ} (σ : Equiv.Perm (Fin K))
    {k₁ k₂ : Fin (txSubIvaSet (r := r) σ).card} (hk : k₁ < k₂) :
    (σ.symm (vtxStepEquiv σ k₁).1.1.1).1 ≤ (σ.symm (vtxStepEquiv σ k₂).1.1.1).1 := by
  let s : Finset ↥(txSubIvaSet (r := r) σ) := Finset.univ
  let step : ↥(txSubIvaSet (r := r) σ) → ℕ := fun a ↦ (σ.symm a.1.1.1).1
  let leStep : ↥(txSubIvaSet (r := r) σ) → ↥(txSubIvaSet (r := r) σ) → Bool :=
    fun a b ↦ decide (step a ≤ step b)
  let l := s.toList.mergeSort leStep
  have hperm : l.Perm s.toList := List.mergeSort_perm s.toList leStep
  have hlen : l.length = (txSubIvaSet (r := r) σ).card := by
    rw [hperm.length_eq, Finset.length_toList, Finset.card_univ, Fintype.card_coe]
  have hpair : l.Pairwise (fun a b ↦ decide (step a ≤ step b) = true) :=
    List.pairwise_mergeSort
      (fun a b c hab hbc ↦ by
        simp only [decide_eq_true_eq] at hab hbc ⊢; exact hab.trans hbc)
      (fun a b ↦ by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
      s.toList
  have hrel := List.pairwise_iff_getElem.mp hpair k₁.1 k₂.1 (by omega) (by omega) (by exact hk)
  exact decide_eq_true_eq.mp hrel

lemma vtxStepEquiv_lt_of_step_lt {K r : ℕ} (σ : Equiv.Perm (Fin K))
    {k₁ k₂ : Fin (txSubIvaSet (r := r) σ).card}
    (h : (σ.symm (vtxStepEquiv σ k₂).1.1.1).1 < (σ.symm (vtxStepEquiv σ k₁).1.1.1).1) :
    k₂ < k₁ := by
  by_contra hle
  have h12 : k₁ ≤ k₂ := not_lt.mp hle
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · exact lt_irrefl _ h
  · exact absurd h (not_lt.mpr (vtxStepEquiv_mono σ hlt))

lemma shannonEntropyReal_uniform_fin {L : ℕ} (hL : 1 ≤ L) :
    shannonEntropyReal (@PMF.uniformFintype (Fin L) inferInstance ⟨⟨0, hL⟩⟩).toMeasure =
      Real.log (L : ℝ) := by
  let _ : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  rw [shannonEntropyReal_toMeasure, (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl,
    Fintype.card_fin]

lemma mem_txStepSubIvaSet_symm_of_mem {K r : ℕ} (σ : Equiv.Perm (Fin K))
    {a : SubIvaIdx K r} (ha : a ∈ txSubIvaSet σ) :
    ∃ hm : 2 ≤ (σ.symm a.1.1).1, a ∈ txStepSubIvaSet σ (σ.symm a.1.1) hm := by
  obtain ⟨m, hm, ha_step⟩ := (mem_txSubIvaSet_iff σ a).mp ha
  have hq : a.1.1 = σ m := ((mem_txStepSubIvaSet_iff σ m hm a).mp ha_step).1
  have hm_eq : σ.symm a.1.1 = m := by rw [hq, Equiv.symm_apply_apply]
  exact ⟨hm_eq ▸ hm, by simpa only [hm_eq] using ha_step⟩

lemma step_lt_of_txSubIva_mem {K r : ℕ} (σ : Equiv.Perm (Fin K))
    {a a' : SubIvaIdx K r} (ha : a ∈ txSubIvaSet σ) (ha' : a' ∈ txSubIvaSet σ)
    (hmem : a.1.1 ∈ a'.1.2.2) :
    (σ.symm a'.1.1).1 < (σ.symm a.1.1).1 := by
  have ⟨hm, _⟩ := mem_txStepSubIvaSet_symm_of_mem σ ha
  have hK : 2 ≤ K := by omega
  have hq : a.1.1 = σ (σ.symm a.1.1) := (Equiv.apply_symm_apply σ a.1.1).symm
  rcases known_subIvas_mem_of_step σ (σ.symm a.1.1) hm (hq ▸ hmem) with
      hnot | hrx | ⟨s, hs, hlt, hs_step⟩
  · exact False.elim (hnot ((mem_subsysSubIvaSet_iff hK σ a').mpr (Or.inr ha')))
  · exact False.elim
      (Finset.disjoint_left.mp (disjoint_rxSubIvaSet_txSubIvaSet hK σ) hrx ha')
  · have hqs : a'.1.1 = σ s := ((mem_txStepSubIvaSet_iff σ s hs a').mp hs_step).1
    simpa [hqs] using hlt

/-! ### 2. Tripartite Subsystem Types, Measures, and Equivalences -/

/-- Receiver-side subsystem message set $\mathcal{V}^{\mathrm{Rx}}$ at receiver $\sigma(1)$. -/
abbrev SubsysP1 {K : ℕ} (r : ℕ) (hK : 2 ≤ K) (σ : Equiv.Perm (Fin K)) :
    Finset (SubIvaIdx K r) :=
  rxSubIvaSet (σ ⟨1, by omega⟩)

/-- Transmitter-side subsystem message set $\mathcal{V}^{\mathrm{Tx}}$ for ordering `σ`. -/
abbrev SubsysP2 {K : ℕ} (r : ℕ) (σ : Equiv.Perm (Fin K)) : Finset (SubIvaIdx K r) :=
  txSubIvaSet σ

/-- Message tuple type for the receiver-side subsystem set `SubsysP1`. -/
abbrev SubsysA1 (K r : ℕ) (hK : 2 ≤ K) (L : SubIvaIdx K r → ℕ) (σ : Equiv.Perm (Fin K)) : Type :=
  ∀ a : ↥(SubsysP1 r hK σ), Fin (L a.1)

/-- Message tuple type for the transmitter-side subsystem set `SubsysP2`. -/
abbrev SubsysA2 (K r : ℕ) (L : SubIvaIdx K r → ℕ) (σ : Equiv.Perm (Fin K)) : Type :=
  ∀ a : ↥(SubsysP2 r σ), Fin (L a.1)

/-- Message tuple type for the complementary sub-IVA set $\bar{\mathcal{V}}$. -/
abbrev SubsysA3 (K r : ℕ) (hK : 2 ≤ K) (L : SubIvaIdx K r → ℕ) (σ : Equiv.Perm (Fin K)) : Type :=
  ∀ a : {a : SubIvaIdx K r // a ∉ SubsysP1 r hK σ ∧ a ∉ SubsysP2 r σ}, Fin (L a.1)

/-- Auxiliary receiver index set $\mathcal{F} = [\mathsf{K}] \setminus \{\sigma(0), \sigma(1)\}$. -/
abbrev SubsysFSet {K : ℕ} (hK : 2 ≤ K) (σ : Equiv.Perm (Fin K)) :
    Finset {p : Fin K // p ≠ σ ⟨0, by omega⟩} :=
  Finset.univ.filter fun p ↦ p.1 ≠ σ ⟨1, by omega⟩

/-- Partitioned channel noise tuple $(\mathbf{Z}_{\sigma(1)}, \mathbf{Z}_{\mathcal{F}},
\mathbf{Z}_{\sigma(0)})$. -/
abbrev SubsysZTuple (K n : ℕ) (hK : 2 ≤ K) (σ : Equiv.Perm (Fin K)) : Type :=
  ((Fin n → ℂ) × (Fin n → ↥(SubsysFSet hK σ) → ℂ)) ×
    (Fin n → {p : Fin K // p = σ ⟨0, by omega⟩} → ℂ)

/-- Uniform product measure on `SubsysA1`. -/
abbrev subsysMu1 {K r : ℕ} (hK : 2 ≤ K) (L : SubIvaIdx K r → ℕ) (hL : ∀ a, 1 ≤ L a)
    (σ : Equiv.Perm (Fin K)) : Measure (SubsysA1 K r hK L σ) :=
  Measure.pi fun a ↦ (@PMF.uniformFintype (Fin (L a.1)) inferInstance ⟨⟨0, hL a.1⟩⟩).toMeasure

/-- Uniform product measure on `SubsysA2`. -/
abbrev subsysMu2 {K r : ℕ} (L : SubIvaIdx K r → ℕ) (hL : ∀ a, 1 ≤ L a)
    (σ : Equiv.Perm (Fin K)) : Measure (SubsysA2 K r L σ) :=
  Measure.pi fun a ↦ (@PMF.uniformFintype (Fin (L a.1)) inferInstance ⟨⟨0, hL a.1⟩⟩).toMeasure

/-- Uniform product measure on `SubsysA3`. -/
abbrev subsysMu3 {K r : ℕ} (hK : 2 ≤ K) (L : SubIvaIdx K r → ℕ) (hL : ∀ a, 1 ≤ L a)
    (σ : Equiv.Perm (Fin K)) : Measure (SubsysA3 K r hK L σ) :=
  Measure.pi fun a ↦ (@PMF.uniformFintype (Fin (L a.1)) inferInstance ⟨⟨0, hL a.1⟩⟩).toMeasure

/-- Standard complex Gaussian noise measure for receiver $\sigma(1)$ over `n` channel uses. -/
abbrev subsysPZ1 (n : ℕ) : Measure (Fin n → ℂ) :=
  Measure.pi fun _ ↦ stdComplexGaussian

/-- Standard complex Gaussian noise measure for auxiliary receivers in `SubsysFSet`. -/
abbrev subsysPZ2 {K : ℕ} (n : ℕ) (hK : 2 ≤ K) (σ : Equiv.Perm (Fin K)) :
    Measure (Fin n → ↥(SubsysFSet hK σ) → ℂ) :=
  Measure.pi fun _ ↦ Measure.pi fun _ ↦ stdComplexGaussian

/-- Standard complex Gaussian noise measure for transmitter node $\sigma(0)$. -/
abbrev subsysPZ3 {K : ℕ} (n : ℕ) (hK : 2 ≤ K) (σ : Equiv.Perm (Fin K)) :
    Measure (Fin n → {p : Fin K // p = σ ⟨0, by omega⟩} → ℂ) :=
  Measure.pi fun _ ↦ Measure.pi fun _ ↦ stdComplexGaussian

/-- Product noise measure on `SubsysZTuple`. -/
abbrev subsysPZtot {K : ℕ} (n : ℕ) (hK : 2 ≤ K) (σ : Equiv.Perm (Fin K)) :
    Measure (SubsysZTuple K n hK σ) :=
  ((subsysPZ1 n).prod (subsysPZ2 n hK σ)).prod (subsysPZ3 n hK σ)

/-- Joint uniform measure on `SubsysA1 × SubsysA2`. -/
abbrev subsysPX12 {K r : ℕ} (hK : 2 ≤ K) (L : SubIvaIdx K r → ℕ) (hL : ∀ a, 1 ≤ L a)
    (σ : Equiv.Perm (Fin K)) : Measure (SubsysA1 K r hK L σ × SubsysA2 K r L σ) :=
  (subsysMu1 hK L hL σ).prod (subsysMu2 L hL σ)

/-- Joint measure on complementary messages `SubsysA3` and channel realizations. -/
abbrev subsysPAH {K r : ℕ} (n : ℕ) (hK : 2 ≤ K) (L : SubIvaIdx K r → ℕ) (hL : ∀ a, 1 ≤ L a)
    (σ : Equiv.Perm (Fin K)) (μ : Measure ℝ) :
    Measure (SubsysA3 K r hK L σ × ChannelRealization K n) :=
  (subsysMu3 hK L hL σ).prod (channelFadingMeasure K n μ)

/-- Joint measure on subsystem messages `(SubsysA1 × SubsysA2)` and partitioned noise. -/
abbrev subsysPRest {K r : ℕ} (n : ℕ) (hK : 2 ≤ K) (L : SubIvaIdx K r → ℕ) (hL : ∀ a, 1 ≤ L a)
    (σ : Equiv.Perm (Fin K)) :
    Measure ((SubsysA1 K r hK L σ × SubsysA2 K r L σ) × SubsysZTuple K n hK σ) :=
  (subsysPX12 hK L hL σ).prod (subsysPZtot n hK σ)

/-- Inverse reassembly map from tripartite message tuples back to full sub-IVA tuples. -/
@[expose]
def subsysMsgInv {K r : ℕ} (hK : 2 ≤ K) (L : SubIvaIdx K r → ℕ) (σ : Equiv.Perm (Fin K)) :
    (SubsysA3 K r hK L σ × (SubsysA1 K r hK L σ × SubsysA2 K r L σ)) →
      (∀ a : SubIvaIdx K r, Fin (L a)) := fun t a ↦
  if h1 : a ∈ SubsysP1 r hK σ then t.2.1 ⟨a, h1⟩
  else if h2 : a ∈ SubsysP2 r σ then t.2.2 ⟨a, h2⟩
  else t.1 ⟨a, h1, h2⟩

lemma subsysMsgInv_apply {K r : ℕ} (hK : 2 ≤ K) (L : SubIvaIdx K r → ℕ) (σ : Equiv.Perm (Fin K))
    (t : SubsysA3 K r hK L σ × (SubsysA1 K r hK L σ × SubsysA2 K r L σ)) (a : SubIvaIdx K r) :
    subsysMsgInv hK L σ t a =
      if h1 : a ∈ SubsysP1 r hK σ then t.2.1 ⟨a, h1⟩
      else if h2 : a ∈ SubsysP2 r σ then t.2.2 ⟨a, h2⟩
      else t.1 ⟨a, h1, h2⟩ := rfl

/-- Measurable equivalence splitting all sub-IVAs into `SubsysA3 × (SubsysA1 × SubsysA2)`. -/
@[expose]
def subsysMsgEquiv {K r : ℕ} (hK : 2 ≤ K) (L : SubIvaIdx K r → ℕ) (σ : Equiv.Perm (Fin K)) :
    (∀ a : SubIvaIdx K r, Fin (L a)) ≃ᵐ
      (SubsysA3 K r hK L σ × (SubsysA1 K r hK L σ × SubsysA2 K r L σ)) where
  toFun := fun v ↦ (fun a ↦ v a.1, (fun a ↦ v a.1, fun a ↦ v a.1))
  invFun := subsysMsgInv hK L σ
  left_inv := fun v ↦ funext fun a ↦ by dsimp only [subsysMsgInv]; split_ifs <;> rfl
  right_inv := fun t ↦ by
    have hdisj := disjoint_rxSubIvaSet_txSubIvaSet (r := r) hK σ
    refine Prod.ext (funext fun ⟨a, ha1, ha2⟩ ↦ ?_)
      (Prod.ext (funext fun ⟨a, ha1⟩ ↦ ?_) (funext fun ⟨a, ha2⟩ ↦ ?_))
    · simp only [subsysMsgInv, ha1, ↓reduceDIte, ha2]
    · simp only [subsysMsgInv, ha1, ↓reduceDIte]
    · have hnot1 : a ∉ SubsysP1 r hK σ := Finset.disjoint_right.mp hdisj ha2
      simp only [subsysMsgInv, hnot1, ↓reduceDIte, ha2]
  measurable_toFun :=
    (measurable_pi_iff.mpr fun a ↦ measurable_pi_apply a.1).prodMk
      ((measurable_pi_iff.mpr fun a ↦ measurable_pi_apply a.1).prodMk
        (measurable_pi_iff.mpr fun a ↦ measurable_pi_apply a.1))
  measurable_invFun := measurable_of_finite _

lemma subsysMsgEquiv_measurePreserving {K r : ℕ} (hK : 2 ≤ K) (L : SubIvaIdx K r → ℕ)
    (hL : ∀ a, 1 ≤ L a) (σ : Equiv.Perm (Fin K)) :
    MeasurePreserving (subsysMsgEquiv hK L σ) (subIvaMsgMeasure L hL)
      ((subsysMu3 hK L hL σ).prod ((subsysMu1 hK L hL σ).prod (subsysMu2 L hL σ))) :=
  msg_triple_split L hL (SubsysP1 r hK σ) (SubsysP2 r σ) (disjoint_rxSubIvaSet_txSubIvaSet hK σ)

/-- Inverse reassembly map from `SubsysZTuple` back to full channel noise arrays. -/
@[expose]
def subsysNoiseInv {K n : ℕ} (hK : 2 ≤ K) (σ : Equiv.Perm (Fin K)) :
    SubsysZTuple K n hK σ → (Fin n → Fin K → ℂ) := fun T s k ↦
  if h1 : k = σ ⟨1, by omega⟩ then T.1.1 s
  else if h2 : k = σ ⟨0, by omega⟩ then T.2 s ⟨k, h2⟩
  else T.1.2 s ⟨⟨k, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩

/-- Measurable equivalence partitioning channel noise into receiver $\sigma(1)$, `SubsysFSet`,
and node $\sigma(0)$. -/
@[expose]
def subsysNoiseEquiv {K n : ℕ} (hK : 2 ≤ K) (σ : Equiv.Perm (Fin K)) :
    (Fin n → Fin K → ℂ) ≃ᵐ SubsysZTuple K n hK σ where
  toFun := fun Z ↦ ((fun s ↦ Z s (σ ⟨1, by omega⟩), fun s p ↦ Z s p.1.1), fun s p ↦ Z s p.1)
  invFun := subsysNoiseInv hK σ
  left_inv := fun Z ↦ funext fun s ↦ funext fun k ↦ by
    dsimp only [subsysNoiseInv]; split_ifs with h1 <;> [rw [h1]; rfl; rfl]
  right_inv := fun T ↦ by
    have hjt : σ ⟨1, by omega⟩ ≠ σ ⟨0, by omega⟩ := fun h ↦ by
      have hv := congrArg Fin.val (σ.injective h); dsimp only at hv; omega
    refine Prod.ext (Prod.ext (funext fun s ↦ ?_) (funext fun s ↦ funext fun p ↦ ?_))
      (funext fun s ↦ funext fun ⟨x, hx⟩ ↦ ?_)
    · dsimp only [subsysNoiseInv]; simp
    · have h1 : p.1.1 ≠ σ ⟨1, by omega⟩ := (Finset.mem_filter.mp p.2).2
      have h2 : p.1.1 ≠ σ ⟨0, by omega⟩ := p.1.2
      dsimp only [subsysNoiseInv]; simp [h1, h2]
    · subst hx; dsimp only [subsysNoiseInv]
      split_ifs with h1 h2
      · exact absurd h1 hjt.symm
      · rfl
      · exact absurd rfl h2
  measurable_toFun :=
    ((measurable_pi_iff.mpr fun s ↦ (measurable_pi_apply (σ ⟨1, by omega⟩)).comp
      (measurable_pi_apply s)).prodMk
      (measurable_pi_iff.mpr fun s ↦ measurable_pi_iff.mpr fun p ↦
        (measurable_pi_apply p.1.1).comp (measurable_pi_apply s))).prodMk
      (measurable_pi_iff.mpr fun s ↦ measurable_pi_iff.mpr fun p ↦
        (measurable_pi_apply p.1).comp (measurable_pi_apply s))
  measurable_invFun := measurable_pi_iff.mpr fun s ↦ measurable_pi_iff.mpr fun k ↦ by
    change Measurable (fun T : SubsysZTuple K n hK σ ↦ subsysNoiseInv hK σ T s k)
    dsimp only [subsysNoiseInv]
    split_ifs
    · exact (measurable_pi_apply s).comp (measurable_fst.comp measurable_fst)
    · exact (measurable_pi_apply _).comp ((measurable_pi_apply s).comp measurable_snd)
    · exact (measurable_pi_apply _).comp
        ((measurable_pi_apply s).comp (measurable_snd.comp measurable_fst))

lemma subsysNoiseEquiv_measurePreserving {K n : ℕ} (hK : 2 ≤ K) (σ : Equiv.Perm (Fin K)) :
    MeasurePreserving (subsysNoiseEquiv (n := n) hK σ) (channelNoiseMeasure K n)
      (subsysPZtot n hK σ) :=
  noise_split hK σ

/-- Full measurable equivalence splitting the non-cooperative sample space into conditioned
variables `(SubsysA3 × H)` and active variables `((SubsysA1 × SubsysA2) × SubsysZTuple)`. -/
@[expose]
def subsysFullEquiv {K r n : ℕ} (hK : 2 ≤ K) (L : SubIvaIdx K r → ℕ) (σ : Equiv.Perm (Fin K)) :
    ((∀ a : SubIvaIdx K r, Fin (L a)) × ChannelRealization K n × (Fin n → Fin K → ℂ)) ≃ᵐ
      ((SubsysA3 K r hK L σ × ChannelRealization K n) ×
        ((SubsysA1 K r hK L σ × SubsysA2 K r L σ) × SubsysZTuple K n hK σ)) where
  toFun := fun ω ↦
    let m := subsysMsgEquiv hK L σ ω.1
    ((m.1, ω.2.1), (m.2, subsysNoiseEquiv hK σ ω.2.2))
  invFun := fun T ↦
    ((subsysMsgEquiv hK L σ).symm (T.1.1, T.2.1), (T.1.2, (subsysNoiseEquiv hK σ).symm T.2.2))
  left_inv := fun ω ↦ by
    simp only [(subsysMsgEquiv hK L σ).symm_apply_apply,
      (subsysNoiseEquiv hK σ).symm_apply_apply]
  right_inv := fun T ↦ by
    simp only [(subsysMsgEquiv hK L σ).apply_symm_apply,
      (subsysNoiseEquiv hK σ).apply_symm_apply]
  measurable_toFun :=
    (((measurable_fst.comp ((subsysMsgEquiv hK L σ).measurable.comp measurable_fst)).prodMk
      (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp ((subsysMsgEquiv hK L σ).measurable.comp measurable_fst)).prodMk
        ((subsysNoiseEquiv hK σ).measurable.comp (measurable_snd.comp measurable_snd))))
  measurable_invFun :=
    ((subsysMsgEquiv hK L σ).symm.measurable.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd))).prodMk
      ((measurable_snd.comp measurable_fst).prodMk
        ((subsysNoiseEquiv hK σ).symm.measurable.comp (measurable_snd.comp measurable_snd)))

lemma subsysFullEquiv_measurePreserving {K r n : ℕ} (hK : 2 ≤ K) (L : SubIvaIdx K r → ℕ)
    (hL : ∀ a, 1 ≤ L a) (σ : Equiv.Perm (Fin K)) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (subsysFullEquiv hK L σ) (nonCoopSampleMeasure n L hL μ)
      ((subsysPAH n hK L hL σ μ).prod (subsysPRest n hK L hL σ)) := by
  let _ : IsProbabilityMeasure (subsysMu1 hK L hL σ) := inferInstance
  let _ : IsProbabilityMeasure (subsysMu2 L hL σ) := inferInstance
  let _ : IsProbabilityMeasure (subsysMu3 hK L hL σ) := inferInstance
  let _ : IsProbabilityMeasure (subsysPZtot n hK σ) := inferInstance
  let _ : IsProbabilityMeasure (subsysPX12 hK L hL σ) := inferInstance
  rw [nonCoopSampleMeasure_def]
  let P_H := channelFadingMeasure K n μ
  let _ : IsProbabilityMeasure P_H := isProbabilityMeasure_channelFadingMeasure K n
  let P_Z := channelNoiseMeasure K n
  let φ₁ := (subsysMsgEquiv hK L σ).prodCongr
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (ChannelRealization K n))
      (subsysNoiseEquiv (n := n) hK σ))
  have hmp₁ : MeasurePreserving φ₁ ((subIvaMsgMeasure L hL).prod (P_H.prod P_Z))
      (((subsysMu3 hK L hL σ).prod (subsysPX12 hK L hL σ)).prod
        (P_H.prod (subsysPZtot n hK σ))) :=
    (subsysMsgEquiv_measurePreserving hK L hL σ).prod
      ((MeasurePreserving.id P_H).prod (subsysNoiseEquiv_measurePreserving hK σ))
  have hmp_a := measurePreserving_prodAssoc (subsysMu3 hK L hL σ) (subsysPX12 hK L hL σ)
    (P_H.prod (subsysPZtot n hK σ))
  have hmp_b := (MeasurePreserving.id (subsysMu3 hK L hL σ)).prod
    (measurePreserving_prodAssoc (subsysPX12 hK L hL σ) P_H (subsysPZtot n hK σ)).symm
  have hmp_c := (MeasurePreserving.id (subsysMu3 hK L hL σ)).prod
    ((Measure.measurePreserving_swap (μ := subsysPX12 hK L hL σ) (ν := P_H)).prod
      (MeasurePreserving.id (subsysPZtot n hK σ)))
  have hmp_d := (MeasurePreserving.id (subsysMu3 hK L hL σ)).prod
    (measurePreserving_prodAssoc P_H (subsysPX12 hK L hL σ) (subsysPZtot n hK σ))
  have hmp_e := (measurePreserving_prodAssoc (subsysMu3 hK L hL σ) P_H
    (subsysPRest n hK L hL σ)).symm
  have hmp_comp := hmp_e.comp (hmp_d.comp (hmp_c.comp (hmp_b.comp (hmp_a.comp hmp₁))))
  have hfn :
      (⇑MeasurableEquiv.prodAssoc.symm ∘
        Prod.map id ⇑MeasurableEquiv.prodAssoc ∘
        Prod.map id (Prod.map Prod.swap id) ∘
        Prod.map id ⇑MeasurableEquiv.prodAssoc.symm ∘
        ⇑MeasurableEquiv.prodAssoc ∘
        ⇑φ₁) = subsysFullEquiv hK L σ := by
    ext ω <;> rfl
  refine ⟨(subsysFullEquiv hK L σ).measurable, ?_⟩
  rw [← hfn]
  exact hmp_comp.map_eq

/-! ### 3. Split Channel Signals, Measurability, and Error Event -/

/-- Transmitted signal of `code` expressed in the split subsystem coordinates. -/
@[expose]
def subsysTxSig {K r n : ℕ} (hK : 2 ≤ K) {L : SubIvaIdx K r → ℕ}
    (code : NonCoopSubIvaCode K r n L) (σ : Equiv.Perm (Fin K)) :
    (SubsysA3 K r hK L σ × ChannelRealization K n) →
      (SubsysA1 K r hK L σ × SubsysA2 K r L σ) → Fin K → Fin n → ℂ :=
  fun a3H a12 t ↦ code.enc t (fun a ↦ (subsysMsgEquiv hK L σ).symm (a3H.1, a12) a.1) a3H.2

/-- Transmitted signal of non-$\sigma(0)$ nodes, independent of `SubsysA2`. -/
@[expose]
def subsysTxOther {K r n : ℕ} (hK : 2 ≤ K) {L : SubIvaIdx K r → ℕ} (hL : ∀ a, 1 ≤ L a)
    (code : NonCoopSubIvaCode K r n L) (σ : Equiv.Perm (Fin K)) :
    SubsysA3 K r hK L σ → ChannelRealization K n → SubsysA1 K r hK L σ → Fin K → Fin n → ℂ :=
  fun a3 H a1 t ↦ code.enc t (fun a ↦
    if h1 : a.1 ∈ SubsysP1 r hK σ then a1 ⟨a.1, h1⟩
    else if h2 : a.1 ∈ SubsysP2 r σ then ⟨0, hL a.1⟩
    else a3 ⟨a.1, h1, h2⟩) H

lemma subsysTxSig_eq_other {K r n : ℕ} (hK : 2 ≤ K) {L : SubIvaIdx K r → ℕ} (hL : ∀ a, 1 ≤ L a)
    (code : NonCoopSubIvaCode K r n L) (σ : Equiv.Perm (Fin K))
    (a3H : SubsysA3 K r hK L σ × ChannelRealization K n)
    (a1 : SubsysA1 K r hK L σ) (a2 : SubsysA2 K r L σ)
    {t : Fin K} (ht : t ≠ σ ⟨0, by omega⟩) :
    subsysTxSig hK code σ a3H (a1, a2) t = subsysTxOther hK hL code σ a3H.1 a3H.2 a1 t := by
  refine congrArg (fun f ↦ code.enc t f a3H.2) (funext fun a ↦ ?_)
  have hnot2 : a.1 ∉ SubsysP2 r σ := notMem_txSubIvaSet_of_tx_ne hK (a.2.symm ▸ ht)
  change subsysMsgInv hK L σ (a3H.1, (a1, a2)) a.1 = _
  by_cases h1 : a.1 ∈ SubsysP1 r hK σ
  · simp only [subsysMsgInv, h1, ↓reduceDIte]
  · by_cases h2 : a.1 ∈ SubsysP2 r σ
    · exact False.elim (hnot2 h2)
    · simp only [subsysMsgInv, h1, h2, ↓reduceDIte]

/-- Known interference contribution at receiver $\sigma(1)$ from transmitters other than
$\sigma(0)$. -/
@[expose]
def subsysKnownJ0 {K r n : ℕ} (hK : 2 ≤ K) {L : SubIvaIdx K r → ℕ} (hL : ∀ a, 1 ≤ L a)
    (code : NonCoopSubIvaCode K r n L) (σ : Equiv.Perm (Fin K)) :
    (SubsysA3 K r hK L σ × ChannelRealization K n) → SubsysA1 K r hK L σ → Fin n → ℂ :=
  fun a3H a1 s ↦
    ∑ k' : {k' : Fin K // k' ≠ σ ⟨1, by omega⟩},
      if k'.1 = σ ⟨0, by omega⟩ then 0
      else a3H.2 s ⟨(σ ⟨1, by omega⟩, k'.1), k'.2.symm⟩ *
        subsysTxOther hK hL code σ a3H.1 a3H.2 a1 k'.1 s

/-- Known interference contribution at auxiliary receivers `SubsysFSet` from transmitters other
than $\sigma(0)$. -/
@[expose]
def subsysKnownF {K r n : ℕ} (hK : 2 ≤ K) {L : SubIvaIdx K r → ℕ} (hL : ∀ a, 1 ≤ L a)
    (code : NonCoopSubIvaCode K r n L) (σ : Equiv.Perm (Fin K)) :
    (SubsysA3 K r hK L σ × ChannelRealization K n) → SubsysA1 K r hK L σ →
      Fin n → ↥(SubsysFSet hK σ) → ℂ :=
  fun a3H a1 s p ↦
    ∑ k' : {k' : Fin K // k' ≠ p.1.1},
      if k'.1 = σ ⟨0, by omega⟩ then 0
      else a3H.2 s ⟨(p.1.1, k'.1), k'.2.symm⟩ *
        subsysTxOther hK hL code σ a3H.1 a3H.2 a1 k'.1 s

/-- Noiseless received signal component at receiver $\sigma(1)$ in split subsystem coordinates. -/
@[expose]
def subsysSigJ0 {K r n : ℕ} (hK : 2 ≤ K) {L : SubIvaIdx K r → ℕ}
    (code : NonCoopSubIvaCode K r n L) (σ : Equiv.Perm (Fin K)) :
    (SubsysA3 K r hK L σ × ChannelRealization K n) →
      (SubsysA1 K r hK L σ × SubsysA2 K r L σ) → Fin n → ℂ :=
  fun a3H a12 s ↦
    ∑ k' : {k' : Fin K // k' ≠ σ ⟨1, by omega⟩},
      a3H.2 s ⟨(σ ⟨1, by omega⟩, k'.1), k'.2.symm⟩ * subsysTxSig hK code σ a3H a12 k'.1 s

lemma subsysSigJ0_apply {K r n : ℕ} (hK : 2 ≤ K) {L : SubIvaIdx K r → ℕ}
    (code : NonCoopSubIvaCode K r n L) (σ : Equiv.Perm (Fin K))
    (a3H : SubsysA3 K r hK L σ × ChannelRealization K n)
    (a12 : SubsysA1 K r hK L σ × SubsysA2 K r L σ) (s : Fin n) :
    subsysSigJ0 hK code σ a3H a12 s =
      ∑ k' : {k' : Fin K // k' ≠ σ ⟨1, by omega⟩},
        a3H.2 s ⟨(σ ⟨1, by omega⟩, k'.1), k'.2.symm⟩ * subsysTxSig hK code σ a3H a12 k'.1 s := rfl

/-- Noisy received signal $\mathbf{Y}_{\sigma(1)}$ in split subsystem coordinates. -/
@[expose]
def subsysRxJ0 {K r n : ℕ} (hK : 2 ≤ K) {L : SubIvaIdx K r → ℕ}
    (code : NonCoopSubIvaCode K r n L) (σ : Equiv.Perm (Fin K)) :
    (SubsysA3 K r hK L σ × ChannelRealization K n) →
      (SubsysA1 K r hK L σ × SubsysA2 K r L σ) → SubsysZTuple K n hK σ → Fin n → ℂ :=
  fun a3H a12 z s ↦ subsysSigJ0 hK code σ a3H a12 s + z.1.1 s

/-- Noisy received signals $\mathbf{Y}_{\mathcal{F}}$ at auxiliary receivers in split
coordinates. -/
@[expose]
def subsysRxF {K r n : ℕ} (hK : 2 ≤ K) {L : SubIvaIdx K r → ℕ}
    (code : NonCoopSubIvaCode K r n L) (σ : Equiv.Perm (Fin K)) :
    (SubsysA3 K r hK L σ × ChannelRealization K n) →
      (SubsysA1 K r hK L σ × SubsysA2 K r L σ) → SubsysZTuple K n hK σ →
        Fin n → ↥(SubsysFSet hK σ) → ℂ :=
  fun a3H a12 z _s p ↦
    channelOutput (subsysTxSig hK code σ a3H a12) a3H.2
      ((subsysNoiseEquiv hK σ).symm z) p.1.1 _s

lemma subsysRxF_apply {K r n : ℕ} (hK : 2 ≤ K) {L : SubIvaIdx K r → ℕ}
    (code : NonCoopSubIvaCode K r n L) (σ : Equiv.Perm (Fin K))
    (a3H : SubsysA3 K r hK L σ × ChannelRealization K n)
    (a12 : SubsysA1 K r hK L σ × SubsysA2 K r L σ) (z : SubsysZTuple K n hK σ)
    (s : Fin n) (p : ↥(SubsysFSet hK σ)) :
    subsysRxF hK code σ a3H a12 z s p =
      channelOutput (subsysTxSig hK code σ a3H a12) a3H.2
        ((subsysNoiseEquiv hK σ).symm z) p.1.1 s := rfl

lemma subsysRxJ0_eq_channelOutput {K r n : ℕ} (hK : 2 ≤ K) {L : SubIvaIdx K r → ℕ}
    (code : NonCoopSubIvaCode K r n L) (σ : Equiv.Perm (Fin K))
    (a3H : SubsysA3 K r hK L σ × ChannelRealization K n)
    (a12 : SubsysA1 K r hK L σ × SubsysA2 K r L σ) (z : SubsysZTuple K n hK σ) :
    subsysRxJ0 hK code σ a3H a12 z =
      channelOutput (subsysTxSig hK code σ a3H a12) a3H.2
        ((subsysNoiseEquiv hK σ).symm z) (σ ⟨1, by omega⟩) := by
  ext s
  have hz : (subsysNoiseEquiv hK σ).symm z s (σ ⟨1, by omega⟩) = z.1.1 s := by
    simp [subsysNoiseEquiv, subsysNoiseInv]
  simp [subsysRxJ0, subsysSigJ0, channelOutput_apply, hz]

lemma subsysRxJ0_split {K r n : ℕ} (hK : 2 ≤ K) {L : SubIvaIdx K r → ℕ} (hL : ∀ a, 1 ≤ L a)
    (code : NonCoopSubIvaCode K r n L) (σ : Equiv.Perm (Fin K))
    (a3H : SubsysA3 K r hK L σ × ChannelRealization K n)
    (a1 : SubsysA1 K r hK L σ) (a2 : SubsysA2 K r L σ)
    (z : SubsysZTuple K n hK σ) (s : Fin n) :
    let t0 : Fin K := σ ⟨0, by omega⟩
    let j0 : Fin K := σ ⟨1, by omega⟩
    have hjt : j0 ≠ t0 := fun h ↦ by
      have hv := congrArg Fin.val (σ.injective h); dsimp only at hv; omega
    subsysRxJ0 hK code σ a3H (a1, a2) z s =
      (a3H.2 s ⟨(j0, t0), hjt⟩ * subsysTxSig hK code σ a3H (a1, a2) t0 s +
        subsysKnownJ0 hK hL code σ a3H a1 s) + z.1.1 s := by
  intro t0 j0 hjt
  dsimp only [subsysRxJ0, subsysSigJ0, subsysKnownJ0]
  congr 1
  let kt : {k' : Fin K // k' ≠ j0} := ⟨t0, hjt.symm⟩
  have hsum :
      (∑ k' : {k' : Fin K // k' ≠ j0},
          a3H.2 s ⟨(j0, k'.1), k'.2.symm⟩ * subsysTxSig hK code σ a3H (a1, a2) k'.1 s) =
        a3H.2 s ⟨(j0, t0), hjt⟩ * subsysTxSig hK code σ a3H (a1, a2) t0 s +
          ∑ k' ∈ Finset.univ.erase kt,
            a3H.2 s ⟨(j0, k'.1), k'.2.symm⟩ * subsysTxSig hK code σ a3H (a1, a2) k'.1 s :=
    (Finset.add_sum_erase Finset.univ
      (fun k' : {k' : Fin K // k' ≠ j0} ↦
        a3H.2 s ⟨(j0, k'.1), k'.2.symm⟩ * subsysTxSig hK code σ a3H (a1, a2) k'.1 s)
      (Finset.mem_univ kt)).symm
  rw [hsum]
  congr 1
  let g : {k' : Fin K // k' ≠ j0} → ℂ := fun k' ↦
    if k'.1 = t0 then 0
    else a3H.2 s ⟨(j0, k'.1), k'.2.symm⟩ * subsysTxOther hK hL code σ a3H.1 a3H.2 a1 k'.1 s
  have hkt_zero : g kt = 0 := by dsimp only [g, kt]; simp
  have hkt0 : (∑ k' : {k' : Fin K // k' ≠ j0}, g k') =
      ∑ k' ∈ Finset.univ.erase kt,
        a3H.2 s ⟨(j0, k'.1), k'.2.symm⟩ * subsysTxOther hK hL code σ a3H.1 a3H.2 a1 k'.1 s := by
    rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ kt), hkt_zero, zero_add]
    refine Finset.sum_congr rfl fun k' hk' ↦ ?_
    have hne : k'.1 ≠ t0 := fun heq ↦ (Finset.mem_erase.mp hk').1 (Subtype.ext heq)
    dsimp only [g]
    split_ifs with h
    · exact absurd h hne
    · rfl
  rw [hkt0]
  refine Finset.sum_congr rfl fun k' hk' ↦ ?_
  have hne : k'.1 ≠ t0 := fun heq ↦ (Finset.mem_erase.mp hk').1 (Subtype.ext heq)
  rw [subsysTxSig_eq_other hK hL code σ a3H a1 a2 hne]

lemma subsysRxF_split {K r n : ℕ} (hK : 2 ≤ K) {L : SubIvaIdx K r → ℕ} (hL : ∀ a, 1 ≤ L a)
    (code : NonCoopSubIvaCode K r n L) (σ : Equiv.Perm (Fin K))
    (a3H : SubsysA3 K r hK L σ × ChannelRealization K n)
    (a1 : SubsysA1 K r hK L σ) (a2 : SubsysA2 K r L σ)
    (z : SubsysZTuple K n hK σ) (s : Fin n) (p : ↥(SubsysFSet hK σ)) :
    subsysRxF hK code σ a3H (a1, a2) z s p =
      (a3H.2 s ⟨(p.1.1, σ ⟨0, by omega⟩), p.1.2⟩ *
          subsysTxSig hK code σ a3H (a1, a2) (σ ⟨0, by omega⟩) s +
        subsysKnownF hK hL code σ a3H a1 s p) + z.1.2 s p := by
  let t0 : Fin K := σ ⟨0, by omega⟩
  let j0 : Fin K := σ ⟨1, by omega⟩
  have hp1 : p.1.1 ≠ σ ⟨1, by omega⟩ := (Finset.mem_filter.mp p.2).2
  have hp2 : p.1.1 ≠ σ ⟨0, by omega⟩ := p.1.2
  have hz : (subsysNoiseEquiv hK σ).symm z s p.1.1 = z.1.2 s p := by
    change subsysNoiseInv hK σ z s p.1.1 = z.1.2 s p
    simp only [subsysNoiseInv, hp1, hp2, ↓reduceDIte]
  dsimp only [subsysRxF, subsysKnownF]
  rw [channelOutput_apply, hz]
  congr 1
  let kt : {k' : Fin K // k' ≠ p.1.1} := ⟨t0, hp2.symm⟩
  have hsum :
      (∑ k' : {k' : Fin K // k' ≠ p.1.1},
          a3H.2 s ⟨(p.1.1, k'.1), k'.2.symm⟩ * subsysTxSig hK code σ a3H (a1, a2) k'.1 s) =
        a3H.2 s ⟨(p.1.1, t0), hp2⟩ * subsysTxSig hK code σ a3H (a1, a2) t0 s +
          ∑ k' ∈ Finset.univ.erase kt,
            a3H.2 s ⟨(p.1.1, k'.1), k'.2.symm⟩ * subsysTxSig hK code σ a3H (a1, a2) k'.1 s :=
    (Finset.add_sum_erase Finset.univ
      (fun k' : {k' : Fin K // k' ≠ p.1.1} ↦
        a3H.2 s ⟨(p.1.1, k'.1), k'.2.symm⟩ * subsysTxSig hK code σ a3H (a1, a2) k'.1 s)
      (Finset.mem_univ kt)).symm
  rw [hsum]
  congr 1
  let g : {k' : Fin K // k' ≠ p.1.1} → ℂ := fun k' ↦
    if k'.1 = t0 then 0
    else a3H.2 s ⟨(p.1.1, k'.1), k'.2.symm⟩ * subsysTxOther hK hL code σ a3H.1 a3H.2 a1 k'.1 s
  have hkt_zero : g kt = 0 := by dsimp only [g, kt]; simp
  have hkt0 : (∑ k' : {k' : Fin K // k' ≠ p.1.1}, g k') =
      ∑ k' ∈ Finset.univ.erase kt,
        a3H.2 s ⟨(p.1.1, k'.1), k'.2.symm⟩ * subsysTxOther hK hL code σ a3H.1 a3H.2 a1 k'.1 s := by
    rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ kt), hkt_zero, zero_add]
    refine Finset.sum_congr rfl fun k' hk' ↦ ?_
    have hne : k'.1 ≠ t0 := fun heq ↦ (Finset.mem_erase.mp hk').1 (Subtype.ext heq)
    dsimp only [g]
    split_ifs with h
    · exact absurd h hne
    · rfl
  rw [hkt0]
  refine Finset.sum_congr rfl fun k' hk' ↦ ?_
  have hne : k'.1 ≠ t0 := fun heq ↦ (Finset.mem_erase.mp hk').1 (Subtype.ext heq)
  rw [subsysTxSig_eq_other hK hL code σ a3H a1 a2 hne]

lemma measurable_subsysTxSig {K r n : ℕ} (hK : 2 ≤ K) {L : SubIvaIdx K r → ℕ}
    (code : NonCoopSubIvaCode K r n L) (σ : Equiv.Perm (Fin K)) (t : Fin K) :
    Measurable (fun p : (SubsysA3 K r hK L σ × ChannelRealization K n) ×
        (SubsysA1 K r hK L σ × SubsysA2 K r L σ) ↦ subsysTxSig hK code σ p.1 p.2 t) := by
  let eSwap :
      ((SubsysA3 K r hK L σ × ChannelRealization K n) ×
        (SubsysA1 K r hK L σ × SubsysA2 K r L σ)) ≃
      ((SubsysA3 K r hK L σ × (SubsysA1 K r hK L σ × SubsysA2 K r L σ)) ×
        ChannelRealization K n) :=
    { toFun := fun p ↦ ((p.1.1, p.2), p.1.2)
      invFun := fun q ↦ ((q.1.1, q.2), q.1.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hm1 : Measurable (fun q : (SubsysA3 K r hK L σ ×
        (SubsysA1 K r hK L σ × SubsysA2 K r L σ)) × ChannelRealization K n ↦
      code.enc t (fun a ↦ (subsysMsgEquiv hK L σ).symm q.1 a.1) q.2) :=
    measurable_from_prod_countable_right fun m ↦
      code.measurable_enc t (fun a ↦ (subsysMsgEquiv hK L σ).symm m a.1)
  have hm2 : Measurable (fun p : (SubsysA3 K r hK L σ × ChannelRealization K n) ×
        (SubsysA1 K r hK L σ × SubsysA2 K r L σ) ↦ eSwap p) :=
    (measurable_fst.comp measurable_fst |>.prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst)
  exact hm1.comp hm2

lemma measurable_subsysSigJ0 {K r n : ℕ} (hK : 2 ≤ K) {L : SubIvaIdx K r → ℕ}
    (code : NonCoopSubIvaCode K r n L) (σ : Equiv.Perm (Fin K)) :
    Measurable (fun p : (SubsysA3 K r hK L σ × ChannelRealization K n) ×
        (SubsysA1 K r hK L σ × SubsysA2 K r L σ) ↦ subsysSigJ0 hK code σ p.1 p.2) := by
  refine Measurable.of_eval fun s ↦ Finset.measurable_sum _ fun k' _ ↦ ?_
  let e : OffDiagPair K := ⟨(σ ⟨1, by omega⟩, k'.1), k'.2.symm⟩
  refine Measurable.mul ?_ ?_
  · exact (measurable_pi_apply e).comp ((measurable_pi_apply s).comp
      (measurable_snd.comp measurable_fst))
  · exact (measurable_pi_apply s).comp (measurable_subsysTxSig hK code σ k'.1)

lemma measurable_subsysRxJ0 {K r n : ℕ} (hK : 2 ≤ K) {L : SubIvaIdx K r → ℕ}
    (code : NonCoopSubIvaCode K r n L) (σ : Equiv.Perm (Fin K)) :
    Measurable (fun p : ((SubsysA3 K r hK L σ × ChannelRealization K n) ×
        (SubsysA1 K r hK L σ × SubsysA2 K r L σ)) × SubsysZTuple K n hK σ ↦
      subsysRxJ0 hK code σ p.1.1 p.1.2 p.2) := by
  refine Measurable.of_eval fun s ↦ ?_
  exact ((measurable_pi_apply s).comp ((measurable_subsysSigJ0 hK code σ).comp measurable_fst)).add
    ((measurable_pi_apply s).comp (measurable_fst.comp (measurable_fst.comp measurable_snd)))

lemma measurable_subsysRxJ0_a3 {K r n : ℕ} (hK : 2 ≤ K) {L : SubIvaIdx K r → ℕ}
    (code : NonCoopSubIvaCode K r n L) (σ : Equiv.Perm (Fin K))
    (a3H : SubsysA3 K r hK L σ × ChannelRealization K n) :
    Measurable (fun ω : (SubsysA1 K r hK L σ × SubsysA2 K r L σ) × SubsysZTuple K n hK σ ↦
      subsysRxJ0 hK code σ a3H ω.1 ω.2) := by
  refine measurable_from_prod_countable_right fun a12 ↦ Measurable.of_eval fun s ↦ ?_
  change Measurable (fun z : SubsysZTuple K n hK σ ↦ subsysSigJ0 hK code σ a3H a12 s + z.1.1 s)
  exact measurable_const.add ((measurable_pi_apply s).comp (measurable_fst.comp measurable_fst))

lemma measurable_subsysRxJ0_a1 {K r n : ℕ} (hK : 2 ≤ K) {L : SubIvaIdx K r → ℕ}
    (code : NonCoopSubIvaCode K r n L) (σ : Equiv.Perm (Fin K))
    (a3H : SubsysA3 K r hK L σ × ChannelRealization K n) (a1 : SubsysA1 K r hK L σ) :
    Measurable (fun ω : SubsysA2 K r L σ × SubsysZTuple K n hK σ ↦
      subsysRxJ0 hK code σ a3H (a1, ω.1) ω.2) := by
  refine measurable_from_prod_countable_right fun a2 ↦ Measurable.of_eval fun s ↦ ?_
  change Measurable (fun z : SubsysZTuple K n hK σ ↦
    subsysSigJ0 hK code σ a3H (a1, a2) s + z.1.1 s)
  exact measurable_const.add ((measurable_pi_apply s).comp (measurable_fst.comp measurable_fst))

lemma measurable_subsysRxF_a1 {K r n : ℕ} (hK : 2 ≤ K) {L : SubIvaIdx K r → ℕ}
    (code : NonCoopSubIvaCode K r n L) (σ : Equiv.Perm (Fin K))
    (a3H : SubsysA3 K r hK L σ × ChannelRealization K n) (a1 : SubsysA1 K r hK L σ) :
    Measurable (fun ω : SubsysA2 K r L σ × SubsysZTuple K n hK σ ↦
      subsysRxF hK code σ a3H (a1, ω.1) ω.2) := by
  refine measurable_from_prod_countable_right fun a2 ↦ ?_
  refine Measurable.of_eval fun s ↦ Measurable.of_eval fun p ↦ ?_
  have hch : ∀ z : SubsysZTuple K n hK σ, subsysRxF hK code σ a3H (a1, a2) z s p =
      (∑ k' : {k' : Fin K // k' ≠ p.1.1},
        a3H.2 s ⟨(p.1.1, k'.1), k'.2.symm⟩ * subsysTxSig hK code σ a3H (a1, a2) k'.1 s) +
        ((subsysNoiseEquiv hK σ).symm z) s p.1.1 := fun z ↦ by
    dsimp only [subsysRxF]; rw [channelOutput_apply]
  simp_rw [hch]
  exact measurable_const.add
    ((measurable_pi_apply p.1.1).comp
      ((measurable_pi_apply s).comp (subsysNoiseEquiv hK σ).symm.measurable))

/-- Joint sub-IVA decoding error event on the original sample space. -/
@[expose]
def subsysErrFull {K r n : ℕ} {L : SubIvaIdx K r → ℕ}
    (code : NonCoopSubIvaCode K r n L) :
    Set ((∀ a : SubIvaIdx K r, Fin (L a)) × ChannelRealization K n × (Fin n → Fin K → ℂ)) :=
  {ω | ∃ a : SubIvaIdx K r,
    code.dec a (fun a' ↦ ω.1 a'.1) (code.rxSignal ω a.1.1) ω.2.1 ≠ ω.1 a}

lemma measurableSet_subsysErrFull {K r n : ℕ} {L : SubIvaIdx K r → ℕ}
    (code : NonCoopSubIvaCode K r n L) :
    MeasurableSet (subsysErrFull code) := by
  have heq :
      subsysErrFull code = ⋃ (m : ∀ a : SubIvaIdx K r, Fin (L a)) (a : SubIvaIdx K r),
        ({m} : Set _) ×ˢ {q : ChannelRealization K n × (Fin n → Fin K → ℂ) |
          code.dec a (fun a' ↦ m a'.1) (channelOutput (fun t ↦ code.enc t
            (fun x ↦ m x.1) q.1) q.1 q.2 a.1.1) q.1 ≠ m a} := by
    ext ⟨m0, q0⟩
    have htx_m : code.txSignal (m0, q0) = fun t ↦ code.enc t (fun x ↦ m0 x.1) q0.1 :=
      funext fun t ↦ code.txSignal_apply (m0, q0) t
    simp only [subsysErrFull, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod,
      Set.mem_singleton_iff, NonCoopSubIvaCode.rxSignal_apply, htx_m]
    constructor
    · rintro ⟨a, hne⟩; exact ⟨m0, a, rfl, hne⟩
    · rintro ⟨m, a, rfl, hne⟩; exact ⟨a, hne⟩
  rw [heq]
  refine MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun a ↦ ?_
  refine (measurableSet_singleton m).prod ?_
  have hrx_m : Measurable (fun q : ChannelRealization K n × (Fin n → Fin K → ℂ) ↦
      channelOutput (fun t ↦ code.enc t (fun x ↦ m x.1) q.1) q.1 q.2 a.1.1) := by
    have hch : ∀ q : ChannelRealization K n × (Fin n → Fin K → ℂ),
        channelOutput (fun t ↦ code.enc t (fun x ↦ m x.1) q.1) q.1 q.2 a.1.1 =
        fun s ↦ (∑ k' : {k' : Fin K // k' ≠ a.1.1},
          q.1 s ⟨(a.1.1, k'.1), k'.2.symm⟩ * code.enc k'.1 (fun x ↦ m x.1) q.1 s) +
            q.2 s a.1.1 := fun q ↦ by
      ext s; rw [channelOutput_apply]
    simp_rw [hch]
    refine Measurable.of_eval fun s ↦ Measurable.add (Finset.measurable_sum _ fun k' _ ↦ ?_) ?_
    · refine Measurable.mul ?_ ?_
      · exact (measurable_pi_apply (⟨(a.1.1, k'.1), k'.2.symm⟩ : OffDiagPair K)).comp
          ((measurable_pi_apply s).comp measurable_fst)
      · exact (measurable_pi_apply s).comp ((code.measurable_enc k'.1 _).comp measurable_fst)
    · exact (measurable_pi_apply a.1.1).comp ((measurable_pi_apply s).comp measurable_snd)
  exact ((code.measurable_dec a _).comp (hrx_m.prodMk measurable_fst))
    (measurableSet_singleton (m a)).compl

/-- Decoding error event pulled back through `subsysFullEquiv` to the split sample space. -/
@[expose]
def subsysErrSplit {K r n : ℕ} (hK : 2 ≤ K) {L : SubIvaIdx K r → ℕ}
    (code : NonCoopSubIvaCode K r n L) (σ : Equiv.Perm (Fin K)) :
    Set ((SubsysA3 K r hK L σ × ChannelRealization K n) ×
      ((SubsysA1 K r hK L σ × SubsysA2 K r L σ) × SubsysZTuple K n hK σ)) :=
  (subsysFullEquiv hK L σ).symm ⁻¹' (subsysErrFull code)

lemma measurableSet_subsysErrSplit {K r n : ℕ} (hK : 2 ≤ K) {L : SubIvaIdx K r → ℕ}
    (code : NonCoopSubIvaCode K r n L) (σ : Equiv.Perm (Fin K)) :
    MeasurableSet (subsysErrSplit hK code σ) :=
  (measurableSet_subsysErrFull code).preimage (subsysFullEquiv hK L σ).symm.measurable

lemma subsysErrSplit_integral {K r n : ℕ} (hK : 2 ≤ K) {L : SubIvaIdx K r → ℕ}
    (hL : ∀ a, 1 ≤ L a) (code : NonCoopSubIvaCode K r n L) (σ : Equiv.Perm (Fin K))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∫ a3H : SubsysA3 K r hK L σ × ChannelRealization K n,
        (subsysPRest n hK L hL σ).real (Prod.mk a3H ⁻¹' subsysErrSplit hK code σ)
        ∂(subsysPAH n hK L hL σ μ) = code.errorProb hL μ) ∧
      Integrable (fun a3H : SubsysA3 K r hK L σ × ChannelRealization K n ↦
        (subsysPRest n hK L hL σ).real (Prod.mk a3H ⁻¹' subsysErrSplit hK code σ))
        (subsysPAH n hK L hL σ μ) := by
  let _ : IsProbabilityMeasure (subsysMu1 hK L hL σ) := inferInstance
  let _ : IsProbabilityMeasure (subsysMu2 L hL σ) := inferInstance
  let _ : IsProbabilityMeasure (subsysMu3 hK L hL σ) := inferInstance
  let _ : IsProbabilityMeasure (subsysPZtot n hK σ) := inferInstance
  let _ : IsProbabilityMeasure (subsysPX12 hK L hL σ) := inferInstance
  let _ : IsProbabilityMeasure (channelFadingMeasure K n μ) :=
    isProbabilityMeasure_channelFadingMeasure K n
  have hmeas := measurableSet_subsysErrSplit hK code σ
  have herr_eq :
      ((subsysPAH n hK L hL σ μ).prod (subsysPRest n hK L hL σ)).real
          (subsysErrSplit hK code σ) =
        code.errorProb hL μ := by
    rw [NonCoopSubIvaCode.errorProb_def, Measure.real, Measure.real]
    exact congrArg ENNReal.toReal
      ((subsysFullEquiv_measurePreserving hK L hL σ μ).symm.measure_preimage
        (measurableSet_subsysErrFull code).nullMeasurableSet)
  refine ⟨?_, integrable_prod_real_slice _ _ hmeas⟩
  rw [← herr_eq]
  exact prod_real_eq_integral_real _ _ hmeas

/-- Conditional mutual information $I(\mathcal{V}; \mathbf{Y}_{\sigma(1)} \mid \bar{\mathcal{V}},
\mathbf{H})$ evaluated on a fixed slice `(a3, H)`. -/
@[expose]
def subsysIFull {K r n : ℕ} (hK : 2 ≤ K) {L : SubIvaIdx K r → ℕ} (hL : ∀ a, 1 ≤ L a)
    (code : NonCoopSubIvaCode K r n L) (σ : Equiv.Perm (Fin K)) :
    (SubsysA3 K r hK L σ × ChannelRealization K n) → ℝ := fun a3H ↦
  (mutualInfoRV Prod.fst
    (fun ω : (SubsysA1 K r hK L σ × SubsysA2 K r L σ) × SubsysZTuple K n hK σ ↦
      subsysRxJ0 hK code σ a3H ω.1 ω.2)
    (subsysPRest n hK L hL σ)).toReal

lemma subsysIFull_apply {K r n : ℕ} (hK : 2 ≤ K) {L : SubIvaIdx K r → ℕ} (hL : ∀ a, 1 ≤ L a)
    (code : NonCoopSubIvaCode K r n L) (σ : Equiv.Perm (Fin K))
    (a3H : SubsysA3 K r hK L σ × ChannelRealization K n) :
    subsysIFull hK hL code σ a3H =
      (mutualInfoRV Prod.fst
        (fun ω : (SubsysA1 K r hK L σ × SubsysA2 K r L σ) × SubsysZTuple K n hK σ ↦
          subsysRxJ0 hK code σ a3H ω.1 ω.2)
        (subsysPRest n hK L hL σ)).toReal := rfl

lemma union_subsysP1_subsysP2 {K : ℕ} (r : ℕ) (hK : 2 ≤ K) (σ : Equiv.Perm (Fin K)) :
    SubsysP1 r hK σ ∪ SubsysP2 r σ = subsysSubIvaSet σ :=
  ((subsysSubIvaSet_def (r := r) σ).trans (dite_eq_left hK)).symm

/-- Per-slice post-shear noise enhancement term
$\sum_{s=1}^{\mathsf{n}} \log(1 + \sum_{p \in \mathcal{F}}
|H_{p,\sigma(0)}(s) / H_{\sigma(1),\sigma(0)}(s)|^2)$. -/
@[expose]
def subsysNoiseTerm {K r n : ℕ} (hK : 2 ≤ K) (L : SubIvaIdx K r → ℕ) (σ : Equiv.Perm (Fin K)) :
    (SubsysA3 K r hK L σ × ChannelRealization K n) → ℝ := fun a3H ↦
  let t0 : Fin K := σ ⟨0, by omega⟩
  let j0 : Fin K := σ ⟨1, by omega⟩
  have hjt : j0 ≠ t0 := fun h ↦ by
    have hv := congrArg Fin.val (σ.injective h); dsimp only at hv; omega
  ∑ s : Fin n, Real.log (1 + ∑ p ∈ SubsysFSet hK σ,
    ‖a3H.2 s ⟨(p.1, t0), p.2⟩‖ ^ 2 / ‖a3H.2 s ⟨(j0, t0), hjt⟩‖ ^ 2)

/-! ### 4. Receiver-Side Sequential Fano Bound on `SubsysP1` -/

lemma subsys_P1_fano_bound {K r n : ℕ} (hK : 2 ≤ K) {L : SubIvaIdx K r → ℕ} (hL : ∀ a, 1 ≤ L a)
    (code : NonCoopSubIvaCode K r n L) (σ : Equiv.Perm (Fin K))
    (a3H : SubsysA3 K r hK L σ × ChannelRealization K n) :
    ∑ a ∈ SubsysP1 r hK σ, Real.log (L a : ℝ) ≤
      (mutualInfoRV Prod.fst
        (fun ω : SubsysA1 K r hK L σ × (SubsysA2 K r L σ × SubsysZTuple K n hK σ) ↦
          subsysRxJ0 hK code σ a3H (ω.1, ω.2.1) ω.2.2)
        ((subsysMu1 hK L hL σ).prod ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ)))).toReal +
        ((SubsysP1 r hK σ).card : ℝ) * Real.log 2 +
        (∑ a ∈ SubsysP1 r hK σ, Real.log (L a : ℝ)) *
          (subsysPRest n hK L hL σ).real (Prod.mk a3H ⁻¹' subsysErrSplit hK code σ) := by
  classical
  let _ : IsProbabilityMeasure (subsysMu1 hK L hL σ) := inferInstance
  let _ : IsProbabilityMeasure (subsysMu2 L hL σ) := inferInstance
  let _ : IsProbabilityMeasure (subsysPZtot n hK σ) := inferInstance
  let P1 := SubsysP1 r hK σ
  let P2 := SubsysP2 r σ
  have hdisj : Disjoint P1 P2 := disjoint_rxSubIvaSet_txSubIvaSet hK σ
  have hsub_union : P1 ∪ P2 = subsysSubIvaSet σ := union_subsysP1_subsysP2 r hK σ
  have hsum_P1 : ∑ a ∈ P1, Real.log (L a : ℝ) = ∑ a : ↥P1, Real.log (L a.1 : ℝ) :=
    (Finset.sum_coe_sort P1 (fun a ↦ Real.log (L a : ℝ))).symm
  have hcard1 : Fintype.card ↥P1 = P1.card := Fintype.card_coe P1
  let eP1 : Fin P1.card ≃ ↥P1 := (Fintype.equivFinOfCardEq hcard1).symm
  let α1 : Fin P1.card → Type := fun k ↦ Fin (L (eP1 k).1)
  let μ1_fin : ∀ k : Fin P1.card, Measure (α1 k) := fun k ↦
    (@PMF.uniformFintype (α1 k) inferInstance ⟨⟨0, hL (eP1 k).1⟩⟩).toMeasure
  let _ : ∀ k, IsProbabilityMeasure (μ1_fin k) := fun _ ↦ inferInstance
  let ePi1 : (∀ k : Fin P1.card, α1 k) ≃ᵐ SubsysA1 K r hK L σ :=
    MeasurableEquiv.piCongrLeft (fun a : ↥P1 ↦ Fin (L a.1)) eP1
  have hmp_pi1 : MeasurePreserving ePi1 (Measure.pi μ1_fin) (subsysMu1 hK L hL σ) := by
    have h := measurePreserving_piCongrLeft
      (fun a : ↥P1 ↦ (@PMF.uniformFintype (Fin (L a.1)) inferInstance ⟨⟨0, hL a.1⟩⟩).toMeasure)
      eP1
    simpa only [α1, μ1_fin, subsysMu1, ePi1] using h
  let gHat1 : ∀ k : Fin P1.card, (∀ j : Fin P1.card, j < k → α1 j) →
      (Fin n → ℂ) → α1 k := fun k _ Y ↦
    let a := eP1 k
    code.dec a.1 (fun a' ↦
      have ha'_not : a'.1 ∉ P1 ∧ a'.1 ∉ P2 := by
        have hj0a : σ ⟨1, by omega⟩ ∈ a'.1.1.2.2 := by
          have ha1 : a.1.1.1 = σ ⟨1, by omega⟩ := (mem_rxSubIvaSet_iff _ a.1).mp a.2
          exact ha1 ▸ a'.2
        have hnot_sub := notMem_subsysSubIvaSet_of_mem hK hj0a
        rw [← hsub_union, Finset.mem_union, not_or] at hnot_sub
        exact hnot_sub
      a3H.1 ⟨a'.1, ha'_not⟩) Y a3H.2
  have hgHat1 : ∀ k prev, Measurable (gHat1 k prev) := fun k _ ↦
    (code.measurable_dec _ _).comp (measurable_id.prodMk measurable_const)
  let Y1_slice : (∀ k : Fin P1.card, α1 k) →
      (SubsysA2 K r L σ × SubsysZTuple K n hK σ) → (Fin n → ℂ) :=
    fun x1 az ↦ subsysRxJ0 hK code σ a3H (ePi1 x1, az.1) az.2
  have hY1_slice_meas : Measurable (Function.uncurry Y1_slice) := by
    refine measurable_from_prod_countable_right fun x1 ↦
      measurable_from_prod_countable_right fun a2 ↦ Measurable.of_eval fun s ↦ ?_
    change Measurable (fun z : SubsysZTuple K n hK σ ↦
      subsysSigJ0 hK code σ a3H (ePi1 x1, a2) s + z.1.1 s)
    exact measurable_const.add ((measurable_pi_apply s).comp (measurable_fst.comp measurable_fst))
  have hfano1 := sum_shannonEntropyReal_le_mutualInfoRV_add_fano μ1_fin
    ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ)) Y1_slice hY1_slice_meas gHat1 hgHat1
  have hlhs1 : (∑ k : Fin P1.card, shannonEntropyReal (μ1_fin k)) =
      ∑ a ∈ P1, Real.log (L a : ℝ) := by
    have hterm : ∀ k : Fin P1.card, shannonEntropyReal (μ1_fin k) = Real.log (L (eP1 k).1 : ℝ) :=
      fun k ↦ shannonEntropyReal_uniform_fin (hL (eP1 k).1)
    simp_rw [hterm]
    rw [Equiv.sum_comp eP1 (fun a : ↥P1 ↦ Real.log (L a.1 : ℝ)), ← hsum_P1]
  have hmi1_eq :
      mutualInfoRV Prod.fst
          (fun ω : (∀ k : Fin P1.card, α1 k) × (SubsysA2 K r L σ × SubsysZTuple K n hK σ) ↦
            Y1_slice ω.1 ω.2)
          ((Measure.pi μ1_fin).prod ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ))) =
        mutualInfoRV Prod.fst
          (fun ω : SubsysA1 K r hK L σ × (SubsysA2 K r L σ × SubsysZTuple K n hK σ) ↦
            subsysRxJ0 hK code σ a3H (ω.1, ω.2.1) ω.2.2)
          ((subsysMu1 hK L hL σ).prod ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ))) := by
    have hmp_p1 :=
      hmp_pi1.prod (MeasurePreserving.id ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ)))
    have hmap : ((subsysMu1 hK L hL σ).prod ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ))).map
          (fun ω ↦ (ω.1, subsysRxJ0 hK code σ a3H (ω.1, ω.2.1) ω.2.2)) =
        (((Measure.pi μ1_fin).prod ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ))).map
          (fun ω ↦ (ω.1, Y1_slice ω.1 ω.2))).map
          (ePi1.prodCongr (MeasurableEquiv.refl (Fin n → ℂ))) := by
      have hmA : Measurable fun ω :
          SubsysA1 K r hK L σ × (SubsysA2 K r L σ × SubsysZTuple K n hK σ) ↦
          (ω.1, subsysRxJ0 hK code σ a3H (ω.1, ω.2.1) ω.2.2) := by
        refine measurable_fst.prodMk
          (measurable_from_prod_countable_right fun a1 ↦
            measurable_from_prod_countable_right fun a2 ↦ Measurable.of_eval fun s ↦ ?_)
        change Measurable (fun z : SubsysZTuple K n hK σ ↦
          subsysSigJ0 hK code σ a3H (a1, a2) s + z.1.1 s)
        exact measurable_const.add
          ((measurable_pi_apply s).comp (measurable_fst.comp measurable_fst))
      have hmB : Measurable fun ω :
          (∀ k : Fin P1.card, α1 k) × (SubsysA2 K r L σ × SubsysZTuple K n hK σ) ↦
          (ω.1, Y1_slice ω.1 ω.2) :=
        measurable_fst.prodMk hY1_slice_meas
      rw [← hmp_p1.map_eq, Measure.map_map hmA hmp_p1.measurable,
        Measure.map_map (ePi1.prodCongr (MeasurableEquiv.refl (Fin n → ℂ))).measurable hmB]
      rfl
    rw [mutualInfoRV_def, mutualInfoRV_def, hmap, mutualInfo_map_prodCongr]
  have hE_slice_meas : MeasurableSet (Prod.mk a3H ⁻¹' subsysErrSplit hK code σ) :=
    (measurableSet_subsysErrSplit hK code σ).preimage measurable_prodMk_left
  let φ1 : (∀ k : Fin P1.card, α1 k) × (SubsysA2 K r L σ × SubsysZTuple K n hK σ) ≃ᵐ
      ((SubsysA1 K r hK L σ × SubsysA2 K r L σ) × SubsysZTuple K n hK σ) :=
    (ePi1.prodCongr (MeasurableEquiv.refl (SubsysA2 K r L σ × SubsysZTuple K n hK σ))).trans
      MeasurableEquiv.prodAssoc.symm
  have hmp_φ1 : MeasurePreserving φ1
      ((Measure.pi μ1_fin).prod ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ)))
      (subsysPRest n hK L hL σ) :=
    (measurePreserving_prodAssoc (subsysMu1 hK L hL σ) (subsysMu2 L hL σ)
      (subsysPZtot n hK σ)).symm.comp
      (hmp_pi1.prod (MeasurePreserving.id ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ))))
  have hle_term : ∀ k : Fin P1.card,
      ((Measure.pi μ1_fin).prod ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ))).real
          {ω | gHat1 k (fun j _ ↦ ω.1 j) (Y1_slice ω.1 ω.2) ≠ ω.1 k} ≤
        (subsysPRest n hK L hL σ).real (Prod.mk a3H ⁻¹' subsysErrSplit hK code σ) := fun k ↦ by
    have hsub : {ω : (∀ k : Fin P1.card, α1 k) × (SubsysA2 K r L σ × SubsysZTuple K n hK σ) |
          gHat1 k (fun j _ ↦ ω.1 j) (Y1_slice ω.1 ω.2) ≠ ω.1 k} ⊆
        φ1 ⁻¹' (Prod.mk a3H ⁻¹' subsysErrSplit hK code σ) := by
      intro ω hω
      change (a3H, φ1 ω) ∈ subsysErrSplit hK code σ
      change (subsysFullEquiv hK L σ).symm (a3H, φ1 ω) ∈ subsysErrFull code
      let m := (subsysMsgEquiv hK L σ).symm (a3H.1, (ePi1 ω.1, ω.2.1))
      have hpair : (subsysFullEquiv hK L σ).symm (a3H, φ1 ω) =
          (m, (a3H.2, (subsysNoiseEquiv hK σ).symm ω.2.2)) := rfl
      rw [hpair]
      refine ⟨(eP1 k).1, ?_⟩
      have ha1 : (eP1 k).1.1.1 = σ ⟨1, by omega⟩ :=
        (mem_rxSubIvaSet_iff _ (eP1 k).1).mp (eP1 k).2
      have hm_k : m (eP1 k).1 = ω.1 k := by
        change subsysMsgInv hK L σ (a3H.1, (ePi1 ω.1, ω.2.1)) (eP1 k).1 = ω.1 k
        have hmem1 : (eP1 k).1 ∈ SubsysP1 r hK σ := (eP1 k).2
        simp only [subsysMsgInv, hmem1, ↓reduceDIte]
        change (ePi1 ω.1) (eP1 k) = ω.1 k
        rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
      have hloc_eq : (fun a' : {a' : SubIvaIdx K r // (eP1 k).1.1.1 ∈ a'.1.2.2} ↦ m a'.1) =
          fun a' : {a' : SubIvaIdx K r // (eP1 k).1.1.1 ∈ a'.1.2.2} ↦ a3H.1 ⟨a'.1, by
            have hj0a : σ ⟨1, by omega⟩ ∈ a'.1.1.2.2 :=
              Eq.mp (congrArg (· ∈ a'.1.1.2.2) ha1) a'.2
            have hnot := notMem_subsysSubIvaSet_of_mem hK hj0a
            rw [← hsub_union, Finset.mem_union, not_or] at hnot
            exact hnot⟩ := by
        funext a'
        have hj0a : σ ⟨1, by omega⟩ ∈ a'.1.1.2.2 :=
          Eq.mp (congrArg (· ∈ a'.1.1.2.2) ha1) a'.2
        have hnot := notMem_subsysSubIvaSet_of_mem hK hj0a
        rw [← hsub_union, Finset.mem_union, not_or] at hnot
        have hn1 : a'.1 ∉ SubsysP1 r hK σ := hnot.1
        have hn2 : a'.1 ∉ SubsysP2 r σ := hnot.2
        change subsysMsgInv hK L σ (a3H.1, (ePi1 ω.1, ω.2.1)) a'.1 = _
        simp only [subsysMsgInv, hn1, hn2, ↓reduceDIte]
      have hrx_eq : code.rxSignal (m, (a3H.2, (subsysNoiseEquiv hK σ).symm ω.2.2))
            (eP1 k).1.1.1 = Y1_slice ω.1 ω.2 := by
        rw [ha1, NonCoopSubIvaCode.rxSignal_apply]
        have htx : code.txSignal (m, (a3H.2, (subsysNoiseEquiv hK σ).symm ω.2.2)) =
            subsysTxSig hK code σ a3H (ePi1 ω.1, ω.2.1) := funext fun t ↦ code.txSignal_apply _ t
        rw [htx, ← subsysRxJ0_eq_channelOutput]
      dsimp only
      rw [hloc_eq, hrx_eq, hm_k]
      exact hω
    calc ((Measure.pi μ1_fin).prod ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ))).real
          {ω | gHat1 k (fun j _ ↦ ω.1 j) (Y1_slice ω.1 ω.2) ≠ ω.1 k}
        ≤ ((Measure.pi μ1_fin).prod ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ))).real
            (φ1 ⁻¹' (Prod.mk a3H ⁻¹' subsysErrSplit hK code σ)) :=
          measureReal_mono hsub
      _ = (subsysPRest n hK L hL σ).real (Prod.mk a3H ⁻¹' subsysErrSplit hK code σ) := by
          rw [Measure.real, Measure.real, hmp_φ1.measure_preimage hE_slice_meas.nullMeasurableSet]
  have herr1_sum :
      (∑ k : Fin P1.card,
          ((Measure.pi μ1_fin).prod ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ))).real
            {ω | gHat1 k (fun j _ ↦ ω.1 j) (Y1_slice ω.1 ω.2) ≠ ω.1 k} *
            Real.log (Fintype.card (α1 k) : ℝ)) ≤
        (∑ a ∈ P1, Real.log (L a : ℝ)) *
          (subsysPRest n hK L hL σ).real (Prod.mk a3H ⁻¹' subsysErrSplit hK code σ) := by
    calc ∑ k : Fin P1.card,
          ((Measure.pi μ1_fin).prod ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ))).real
            {ω | gHat1 k (fun j _ ↦ ω.1 j) (Y1_slice ω.1 ω.2) ≠ ω.1 k} *
            Real.log (Fintype.card (α1 k) : ℝ)
        ≤ ∑ k : Fin P1.card,
            (subsysPRest n hK L hL σ).real (Prod.mk a3H ⁻¹' subsysErrSplit hK code σ) *
              Real.log (Fintype.card (α1 k) : ℝ) := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hle_term k) ?_
          refine Real.log_nonneg ?_
          dsimp [α1]
          rw [Fintype.card_fin]
          exact Nat.one_le_cast.mpr (hL (eP1 k).1)
      _ = (∑ k : Fin P1.card, Real.log (L (eP1 k).1 : ℝ)) *
            (subsysPRest n hK L hL σ).real (Prod.mk a3H ⁻¹' subsysErrSplit hK code σ) := by
          simp only [α1, Fintype.card_fin]
          rw [← Finset.mul_sum, mul_comm]
      _ = (∑ a ∈ P1, Real.log (L a : ℝ)) *
            (subsysPRest n hK L hL σ).real (Prod.mk a3H ⁻¹' subsysErrSplit hK code σ) := by
          rw [Equiv.sum_comp eP1 (fun a : ↥P1 ↦ Real.log (L a.1 : ℝ)), ← hsum_P1]
  rw [hlhs1, hmi1_eq] at hfano1
  linarith [herr1_sum]

end Papers.arxiv_2601_11844
