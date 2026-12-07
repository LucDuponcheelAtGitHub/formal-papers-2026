module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophia Li, Shannon Starr, "About the
   Cramér Large Deviation Property for Bell Polynomials", arXiv:2609.06281,
   https://arxiv.org/abs/2609.06281. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import TauCeti.Order.Partition.Finpartition

/-!
# Partial Bell Polynomials and the Cramér Large Deviation Property

This module formalizes Section 1 ("The Bell polynomials") and Section 2 ("The Cramér large
deviation property") of Sophia Li and Shannon Starr, *About the Cramér Large Deviation Property
for Bell Polynomials* (`arXiv:2609.06281v2`).

## Main declarations

- `Papers.arxiv_2609_06281.IsCombinatorialSeq`: positive integer sequences $w_n \ge 1$ for
  $n \ge 1$.
- `Papers.arxiv_2609_06281.partialBell`, `Papers.arxiv_2609_06281.partialBellNat`: partial
  Bell polynomials $B_{n, k}(w)$ defined via `Combinatorics.incompleteBellPoly`, together with the
  ordered composition sum formula (`partialBell_eq_sum_tuples`) and the set-partition sum formula
  (`partialBellNat_eq_sum_finpartition`, `partialBell_eq_sum_finpartition`).
- `Papers.arxiv_2609_06281.Q`: normalized Bell coefficients
  $Q_{k, n}(w) = \frac{k!}{n!} B_{n, k}(w)$ and the convolution recurrence
  $Q_{k + 1, n} = \sum_{m = 1}^{n - k} Q_{1, m} Q_{k, n - m}$ (`Q_succ_eq_sum_Icc`).
- `Papers.arxiv_2609_06281.genFun`, `Papers.arxiv_2609_06281.convRadius`: exponential
  generating function $F(r) = \sum_{n = 1}^\infty Q_{1, n} r^n$, radius of convergence $R$, and
  Cauchy power identity $F(r)^k = \sum_{n = k}^\infty Q_{k, n} r^n$ (`hasSum_Q_mul_pow`,
  `genFun_pow_eq_tsum_Q`).
- `Papers.arxiv_2609_06281.Lambda`, `Papers.arxiv_2609_06281.rateL`,
  `Papers.arxiv_2609_06281.rateG`: the Chernoff upper bound (Equation (1), `log_Q_le_Lambda`,
  `log_Q_le_sInf_Lambda`) and the Cramér rate function $\mathcal{G}(\kappa)$.
- `Papers.arxiv_2609_06281.SatisfiesCramerLDP`: Definition 2.1 (`\label{def:MainOne}`).
-/

public section

namespace Papers.arxiv_2609_06281

open Finset Filter Topology
open scoped ENNReal

/-! ### Section 1: Combinatorial sequences and partial Bell polynomials -/

/-- A sequence $w : \mathbb{N} \to \mathbb{N}$ is a combinatorial sequence in the sense of
Section 1 (`BellPolynomialDraft06.tex:107-108`) if $w_n \ge 1$ for every $n \ge 1$. -/
def IsCombinatorialSeq (w : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → 1 ≤ w n

/-- Unfolding lemma for `IsCombinatorialSeq`. -/
theorem isCombinatorialSeq_def (w : ℕ → ℕ) :
    IsCombinatorialSeq w = (∀ n : ℕ, 1 ≤ n → 1 ≤ w n) := by rfl

/-- Characterization of `IsCombinatorialSeq`. -/
@[simp, grind =]
theorem isCombinatorialSeq_iff (w : ℕ → ℕ) :
    IsCombinatorialSeq w ↔ ∀ n : ℕ, 1 ≤ n → 1 ≤ w n := by rfl

/-- Natural-number partial Bell polynomial $B_{n, k}(w)$, defined by the binomial recurrence
$B_{n + 1, k + 1}(w) = \sum_{j = 0}^n \binom{n}{j} w_{j + 1} B_{n - j, k}(w)$ with
$B_{0, 0} = 1$. -/
def partialBellNat (w : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 =>
    ∑ j ∈ Finset.range (n + 1), n.choose j * w (j + 1) * partialBellNat w (n - j) k

/-- Base evaluation $B_{0, 0}(w) = 1$ in `ℕ`. -/
@[simp, grind =]
theorem partialBellNat_zero_zero (w : ℕ → ℕ) : partialBellNat w 0 0 = 1 := by rfl

/-- Boundary vanishing $B_{0, k + 1}(w) = 0$ in `ℕ`. -/
@[simp, grind =]
theorem partialBellNat_zero_succ (w : ℕ → ℕ) (k : ℕ) : partialBellNat w 0 (k + 1) = 0 := by rfl

/-- Boundary vanishing $B_{n + 1, 0}(w) = 0$ in `ℕ`. -/
@[simp, grind =]
theorem partialBellNat_succ_zero (w : ℕ → ℕ) (n : ℕ) : partialBellNat w (n + 1) 0 = 0 := by rfl

/-- Binomial recurrence for `partialBellNat`. -/
theorem partialBellNat_succ_succ (w : ℕ → ℕ) (n k : ℕ) :
    partialBellNat w (n + 1) (k + 1) =
      ∑ j ∈ Finset.range (n + 1), n.choose j * w (j + 1) * partialBellNat w (n - j) k := by rfl

/-- The real-valued partial Bell polynomial $B_{n, k}(w)$ on a sequence
$w : \mathbb{N} \to \mathbb{N}$, defined via `Combinatorics.incompleteBellPoly`. -/
noncomputable def partialBell (w : ℕ → ℕ) (n k : ℕ) : ℝ :=
  Combinatorics.incompleteBellPoly n k (fun m ↦ (w m : ℝ))

/-- Definitional unfolding of `partialBell`. -/
theorem partialBell_def (w : ℕ → ℕ) (n k : ℕ) :
    partialBell w n k = Combinatorics.incompleteBellPoly n k (fun m ↦ (w m : ℝ)) := by rfl

/-- The real partial Bell polynomial `partialBell w n k` coincides with the cast of the
natural-number partial Bell polynomial `partialBellNat w n k`. -/
@[simp, grind =]
theorem cast_partialBellNat (w : ℕ → ℕ) (n k : ℕ) :
    (partialBellNat w n k : ℝ) = partialBell w n k := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    rcases n with _ | n
    · rcases k with _ | k
      · simp [partialBell_def]
      · simp [partialBell_def]
    · rcases k with _ | k
      · simp [partialBell_def]
      · rw [partialBellNat_succ_succ, partialBell_def, Combinatorics.incompleteBellPoly_succ_succ,
          Nat.cast_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Nat.cast_mul, Nat.cast_mul, ih (n - j) (Nat.lt_succ_of_le (Nat.sub_le n j)) k,
          partialBell_def]

/-- Ordered composition sum formula for partial Bell polynomials
(`BellPolynomialDraft06.tex:110-114`):
$$B_{n, k}(w) = \frac{n!}{k!} \sum_{\substack{\nu : \mathrm{Fin}\,k \to \{1, \dots, n\} \\
\sum_j \nu_j = n}} \prod_{j = 1}^k \frac{w_{\nu_j}}{\nu_j!}.$$ -/
theorem partialBell_eq_sum_tuples (w : ℕ → ℕ) (n k : ℕ) :
    partialBell w n k =
      ((n.factorial : ℝ) / (k.factorial : ℝ)) *
        ∑ ν ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter (fun ν ↦ ∑ j, ν j = n),
          ∏ j : Fin k, ((w (ν j) : ℝ) / ((ν j).factorial : ℝ)) := by
  rw [partialBell_def, Combinatorics.incompleteBellPoly_def, ordBellPoly_eq_sum_tuples]
  simp only [Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_div, Rat.cast_inv,
    Rat.cast_natCast]
  congr 1
  refine Finset.sum_congr rfl fun ν _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  ring

private lemma sum_finpartition_part_eq_insert {α : Type*} [DecidableEq α] (w : ℕ → ℕ)
    {s t : Finset α} {a : α} (ha : a ∉ s) (ht : t ⊆ s) (k : ℕ) :
    (∑ P ∈ (Finset.univ : Finset (Finpartition (insert a s))).filter
        (fun P ↦ #P.parts = k + 1 ∧ P.part a = insert a t),
      ∏ A ∈ P.parts, w #A) =
      w (#t + 1) *
        ∑ Q ∈ (Finset.univ : Finset (Finpartition (s \ t))).filter (fun Q ↦ #Q.parts = k),
          ∏ A ∈ Q.parts, w #A := by
  have hdisj : Disjoint (s \ t) (insert a t) :=
    Finset.disjoint_insert_right.2 ⟨fun h ↦ ha (Finset.sdiff_subset h), Finset.sdiff_disjoint⟩
  have hsup : (s \ t) ⊔ insert a t = insert a s := by
    rw [Finset.union_insert, Finset.sdiff_union_of_subset ht]
  have hsub : s \ t ≤ insert a s := Finset.sdiff_subset.trans (Finset.subset_insert a s)
  let extT : Finpartition (s \ t) → Finpartition (insert a s) := fun Q ↦
    Q.extend (Finset.insert_ne_empty a t) hdisj hsup
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun Q _ ↦ extT Q) (fun Q hQ ↦ ?_) (fun Q₁ _ Q₂ _ hEq ↦ ?_)
    (fun P hP ↦ ?_) (fun Q _ ↦ ?_)
  · have hcard : #(extT Q).parts = #Q.parts + 1 :=
      Finpartition.card_extend Q (insert a t) (insert a s)
    have hpart : (extT Q).part a = insert a t :=
      Finpartition.part_eq_of_mem _
        (by rw [Finpartition.extend_parts]; exact Finset.mem_insert_self _ _)
        (Finset.mem_insert_self a t)
    have hQk : #Q.parts = k := (Finset.mem_filter.1 hQ).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hcard, hQk], hpart⟩
  · exact (Finpartition.restrict_extend Q₁ _ hdisj hsup hsub).symm.trans
      ((congrArg (fun P ↦ P.restrict hsub) hEq).trans
        (Finpartition.restrict_extend Q₂ _ hdisj hsup hsub))
  · obtain ⟨_, hkP, hPa⟩ := Finset.mem_filter.1 hP
    have hPa_mem : insert a t ∈ P.parts := hPa ▸ P.part_mem.2 (Finset.mem_insert_self a s)
    have hDst : ∀ {D : Finset α}, D ∈ P.parts → D ≠ insert a t → D ⊆ s \ t :=
      fun hD hDne x hxD ↦ by
        have hxnot : x ∉ insert a t := Finset.disjoint_left.1 (P.disjoint hD hPa_mem hDne) hxD
        exact Finset.mem_sdiff.2 ⟨(Finset.mem_insert.1 (P.le hD hxD)).resolve_left
          (fun h ↦ hxnot (h ▸ Finset.mem_insert_self a t)),
          fun h ↦ hxnot (Finset.mem_insert_of_mem h)⟩
    have hQparts : (P.restrict hsub).parts = P.parts.erase (insert a t) := Finset.ext fun B ↦ by
      simp only [Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image,
        Finset.bot_eq_empty]
      refine ⟨?_, fun ⟨hBne, hB⟩ ↦ ⟨P.ne_empty hB, B, hB, Finset.inter_eq_left.2 (hDst hB hBne)⟩⟩
      rintro ⟨hBne, D, hD, rfl⟩; rcases eq_or_ne D (insert a t) with rfl | hDne
      · refine absurd (Finset.eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_) hBne
        rcases Finset.mem_insert.1 (Finset.mem_inter.1 hx).1 with rfl | hxt
        exacts [ha (Finset.mem_sdiff.1 (Finset.mem_inter.1 hx).2).1,
          (Finset.mem_sdiff.1 (Finset.mem_inter.1 hx).2).2 hxt]
      · change D ∩ (s \ t) ≠ insert a t ∧ D ∩ (s \ t) ∈ P.parts
        rw [Finset.inter_eq_left.2 (hDst hD hDne)]; exact ⟨hDne, hD⟩
    refine ⟨P.restrict hsub, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
      Finpartition.ext (by
        simp only [extT, Finpartition.extend_parts, hQparts, Finset.insert_erase hPa_mem])⟩
    rw [hQparts]
    have h1 : #(P.parts.erase (insert a t)) + 1 = k + 1 := by
      rw [Finset.card_erase_add_one hPa_mem, hkP]
    omega
  · have hnotMem : insert a t ∉ Q.parts := fun h ↦
      ha (Finset.sdiff_subset (Q.le h (Finset.mem_insert_self a t)))
    have hat : a ∉ t := fun h ↦ ha (ht h)
    rw [show (extT Q).parts = insert (insert a t) Q.parts from rfl,
      Finset.prod_insert hnotMem, Finset.card_insert_of_notMem hat]

private lemma partialBellNat_eq_sum_finpartition_aux {α : Type*} [DecidableEq α] (w : ℕ → ℕ) :
    ∀ (n : ℕ) (s : Finset α), #s = n → ∀ (k : ℕ),
      partialBellNat w n k =
        ∑ P ∈ (Finset.univ : Finset (Finpartition s)).filter (fun P ↦ #P.parts = k),
          ∏ A ∈ P.parts, w #A := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hsn k
    rcases Finset.eq_empty_or_nonempty s with rfl | hne
    · subst hsn
      have : Unique (Finpartition (∅ : Finset α)) := Finset.bot_eq_empty ▸ inferInstance
      rcases k with _ | k
      · rw [Finset.card_empty, partialBellNat_zero_zero]
        have huniv :
            (Finset.univ : Finset (Finpartition (∅ : Finset α))).filter
              (fun P ↦ #P.parts = 0) = {default} := by
          ext P
          simp [Subsingleton.elim P default, Finpartition.parts_eq_empty_iff,
            Finset.bot_eq_empty]
        rw [huniv, Finset.sum_singleton]
        have hparts : (default : Finpartition (∅ : Finset α)).parts = ∅ := by
          rw [Finpartition.parts_eq_empty_iff, Finset.bot_eq_empty]
        rw [hparts, Finset.prod_empty]
      · rw [Finset.card_empty, partialBellNat_zero_succ]
        have hempty :
            (Finset.univ : Finset (Finpartition (∅ : Finset α))).filter
              (fun P ↦ #P.parts = k + 1) = ∅ := by
          ext P
          have hparts : P.parts = ∅ := by
            rw [Finpartition.parts_eq_empty_iff, Finset.bot_eq_empty]
          simp [hparts]
        rw [hempty, Finset.sum_empty]
    · obtain ⟨a, ha_mem⟩ := hne
      set s₀ : Finset α := s.erase a
      have ha : a ∉ s₀ := Finset.notMem_erase a s
      have hs : insert a s₀ = s := Finset.insert_erase ha_mem
      rw [← hs] at hsn ⊢
      rw [Finset.card_insert_of_notMem ha] at hsn
      subst hsn
      rcases k with _ | k
      · rw [partialBellNat_succ_zero]
        have hempty :
            (Finset.univ : Finset (Finpartition (insert a s₀))).filter
              (fun P ↦ #P.parts = 0) = ∅ := by
          ext P
          simp [Finpartition.parts_eq_empty_iff, Finset.bot_eq_empty, Finset.insert_ne_empty]
        rw [hempty, Finset.sum_empty]
      · rw [partialBellNat_succ_succ]
        have hpart_map :
            ∀ P ∈ (Finset.univ : Finset (Finpartition (insert a s₀))).filter
                (fun P ↦ #P.parts = k + 1),
              P.part a ∩ s₀ ∈ s₀.powerset := fun P _ ↦
          Finset.mem_powerset.2 Finset.inter_subset_right
        have hfib := Finset.sum_fiberwise_of_maps_to hpart_map
          (fun P : Finpartition (insert a s₀) ↦ ∏ A ∈ P.parts, w #A)
        rw [← hfib]
        have hfilter_eq : ∀ t ∈ s₀.powerset,
            ((Finset.univ : Finset (Finpartition (insert a s₀))).filter
              (fun P ↦ #P.parts = k + 1)).filter (fun P ↦ P.part a ∩ s₀ = t) =
            (Finset.univ : Finset (Finpartition (insert a s₀))).filter
              (fun P ↦ #P.parts = k + 1 ∧ P.part a = insert a t) := by
          intro t ht
          have hts : t ⊆ s₀ := Finset.mem_powerset.1 ht
          ext P
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨hk, hPt⟩ ↦ ⟨hk, ?_⟩, fun ⟨hk, hPt⟩ ↦ ⟨hk, ?_⟩⟩
          · rw [← hPt]
            ext x
            simp only [Finset.mem_insert, Finset.mem_inter]
            refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
            · rcases Finset.mem_insert.1 (P.part_subset a hx) with hxa | hxs
              exacts [Or.inl hxa, Or.inr ⟨hx, hxs⟩]
            · rcases hx with hxa | ⟨hx, _⟩
              · rw [hxa]
                exact P.mem_part_self.2 (Finset.mem_insert_self a s₀)
              · exact hx
          · rw [hPt]
            ext x
            simp only [Finset.mem_inter, Finset.mem_insert]
            exact ⟨fun ⟨hx, hxs⟩ ↦ hx.resolve_left (fun hxa ↦ ha (hxa ▸ hxs)),
              fun hxt ↦ ⟨Or.inr hxt, hts hxt⟩⟩
        have hsum_powerset :
            (∑ t ∈ s₀.powerset,
              ∑ P ∈ ((Finset.univ : Finset (Finpartition (insert a s₀))).filter
                (fun P ↦ #P.parts = k + 1)).filter (fun P ↦ P.part a ∩ s₀ = t),
                ∏ A ∈ P.parts, w #A) =
            ∑ t ∈ s₀.powerset, w (#t + 1) * partialBellNat w (#s₀ - #t) k := by
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          have hts : t ⊆ s₀ := Finset.mem_powerset.1 ht
          have hlt : #s₀ - #t < #s₀ + 1 := Nat.lt_succ_of_le (Nat.sub_le _ _)
          rw [hfilter_eq t ht, sum_finpartition_part_eq_insert w ha hts k,
            ← ih (#s₀ - #t) hlt (s₀ \ t) (Finset.card_sdiff_of_subset hts) k]
        rw [hsum_powerset]
        have hcard_map : ∀ t ∈ s₀.powerset, #t ∈ Finset.range (#s₀ + 1) := fun t ht ↦
          Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.1 ht)))
        rw [← Finset.sum_fiberwise_of_maps_to hcard_map
          (fun t : Finset α ↦ w (#t + 1) * partialBellNat w (#s₀ - #t) k)]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hpow : s₀.powerset.filter (fun t ↦ #t = j) = s₀.powersetCard j := by
          ext t; simp [Finset.mem_powersetCard, Finset.mem_powerset]
        rw [hpow, Finset.sum_congr rfl (fun t ht ↦ by
          rw [(Finset.mem_powersetCard.1 ht).2]),
          Finset.sum_const, Finset.card_powersetCard, smul_eq_mul, mul_assoc]

/-- Set-partition formula for partial Bell polynomials over any finite set `s`
(`BellPolynomialDraft06.tex:120-124`):
$$B_{|s|, k}(w) = \sum_{\substack{P \in \mathcal{P}(s) \\ |P| = k}} \prod_{A \in P} w_{|A|}.$$ -/
theorem partialBellNat_eq_sum_finpartition {α : Type*} [DecidableEq α] (w : ℕ → ℕ)
    (s : Finset α) (k : ℕ) :
    partialBellNat w #s k =
      ∑ P ∈ (Finset.univ : Finset (Finpartition s)).filter (fun P ↦ #P.parts = k),
        ∏ A ∈ P.parts, w #A :=
  partialBellNat_eq_sum_finpartition_aux w #s s rfl k

/-- Real-valued set-partition formula for partial Bell polynomials on `Fin n`
(`BellPolynomialDraft06.tex:120-124`). -/
theorem partialBell_eq_sum_finpartition (w : ℕ → ℕ) (n k : ℕ) :
    partialBell w n k =
      ∑ P ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin n)))).filter
          (fun P ↦ #P.parts = k),
        ∏ A ∈ P.parts, (w #A : ℝ) := by
  have hnat := partialBellNat_eq_sum_finpartition w (Finset.univ : Finset (Fin n)) k
  rw [Finset.card_univ, Fintype.card_fin] at hnat
  rw [← cast_partialBellNat, hnat, Nat.cast_sum]
  refine Finset.sum_congr rfl fun P _ ↦ by simp

/-- For a combinatorial sequence $w$ ($w_m \ge 1$ for $m \ge 1$) and $1 \le k \le n$, the
partial Bell polynomial $B_{n, k}(w)$ is a positive integer (`BellPolynomialDraft06.tex:119`). -/
theorem partialBellNat_pos {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    0 < partialBellNat w n k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rcases k with _ | k
    · omega
    · rw [partialBellNat_succ_succ]
      rcases k with _ | k
      · have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.2 (Nat.lt_succ_self n)
        have hle := Finset.single_le_sum
          (f := fun j ↦ n.choose j * w (j + 1) * partialBellNat w (n - j) 0)
          (fun _ _ ↦ Nat.zero_le _) hmem
        have hterm : 0 < n.choose n * w (n + 1) * partialBellNat w (n - n) 0 := by
          rw [Nat.choose_self, Nat.sub_self, partialBellNat_zero_zero, one_mul, mul_one]
          exact hw (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
        exact Nat.lt_of_lt_of_le hterm hle
      · have hmem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.2 (Nat.succ_pos n)
        have hle := Finset.single_le_sum
          (f := fun j ↦ n.choose j * w (j + 1) * partialBellNat w (n - j) (k + 1))
          (fun _ _ ↦ Nat.zero_le _) hmem
        have hterm : 0 < n.choose 0 * w (0 + 1) * partialBellNat w (n - 0) (k + 1) := by
          rw [Nat.choose_zero_right, Nat.sub_zero, one_mul]
          exact Nat.mul_pos (hw 1 le_rfl) (ih (Nat.succ_pos k) (by omega))
        exact Nat.lt_of_lt_of_le hterm hle

/-- Real positivity $B_{n, k}(w) > 0$ for $1 \le k \le n$ when $w$ is a combinatorial sequence. -/
theorem partialBell_pos {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    0 < partialBell w n k := by
  rw [← cast_partialBellNat]
  exact Nat.cast_pos.2 (partialBellNat_pos hw hk hkn)

/-- Nonnegativity $B_{n, k}(w) \ge 0$ for all $n, k \in \mathbb{N}$. -/
theorem partialBell_nonneg (w : ℕ → ℕ) (n k : ℕ) : 0 ≤ partialBell w n k := by
  rw [← cast_partialBellNat]
  exact Nat.cast_nonneg _

/-! ### Section 2: Normalized coefficients $Q_{k, n}$, generating function, and Cramér LDP -/

/-- Normalized Bell coefficient $Q_{k, n}(w) = \frac{k!}{n!} B_{n, k}(w)$
(`BellPolynomialDraft06.tex:134`). -/
noncomputable def Q (w : ℕ → ℕ) (k n : ℕ) : ℝ :=
  ordBellPoly n k (fun m ↦ (w m : ℝ) / (m.factorial : ℝ))

/-- Definitional unfolding of `Q`. -/
theorem Q_def (w : ℕ → ℕ) (k n : ℕ) :
    Q w k n = ordBellPoly n k (fun m ↦ (w m : ℝ) / (m.factorial : ℝ)) := by rfl

/-- Relation $Q_{k, n}(w) = \frac{k!}{n!} B_{n, k}(w)$ (`BellPolynomialDraft06.tex:134`). -/
theorem Q_eq_div_factorial_mul_partialBell (w : ℕ → ℕ) (k n : ℕ) :
    Q w k n = ((k.factorial : ℝ) / (n.factorial : ℝ)) * partialBell w n k := by
  rw [Q_def, partialBell_def, Combinatorics.incompleteBellPoly_def]
  simp only [Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_div, Rat.cast_inv,
    Rat.cast_natCast]
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  have hcongr :
      ordBellPoly n k (fun m ↦ (w m : ℝ) / (m.factorial : ℝ)) =
        ordBellPoly n k (fun m ↦ (m.factorial : ℝ)⁻¹ * (w m : ℝ)) :=
    ordBellPoly_congr fun m _ _ ↦ by ring
  rw [← hcongr]
  field_simp [hn, hk]

/-- Relation $B_{n, k}(w) = \frac{n!}{k!} Q_{k, n}(w)$. -/
theorem partialBell_eq_div_factorial_mul_Q (w : ℕ → ℕ) (n k : ℕ) :
    partialBell w n k = ((n.factorial : ℝ) / (k.factorial : ℝ)) * Q w k n := by
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  rw [Q_eq_div_factorial_mul_partialBell]
  field_simp [hn, hk]

/-- Base evaluation $Q_{0, 0}(w) = 1$. -/
@[simp, grind =]
theorem Q_zero_zero (w : ℕ → ℕ) : Q w 0 0 = 1 := by
  simp [Q_def]

/-- Boundary vanishing $Q_{0, n + 1}(w) = 0$. -/
@[simp, grind =]
theorem Q_zero_succ (w : ℕ → ℕ) (n : ℕ) : Q w 0 (n + 1) = 0 := by
  simp [Q_def]

/-- Boundary vanishing $Q_{k + 1, 0}(w) = 0$. -/
@[simp, grind =]
theorem Q_succ_zero (w : ℕ → ℕ) (k : ℕ) : Q w (k + 1) 0 = 0 := by
  simp [Q_def]

/-- Vanishing below the index $k$: $Q_{k, n}(w) = 0$ for $n < k$. -/
theorem Q_eq_zero_of_lt (w : ℕ → ℕ) {k n : ℕ} (h : n < k) : Q w k n = 0 := by
  rw [Q_def, ordBellPoly_eq_zero_of_lt h]

/-- First-row evaluation $Q_{1, n}(w) = \frac{w_n}{n!}$ for $n \ge 1$
(`BellPolynomialDraft06.tex:92, 138`). -/
theorem Q_one (w : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Q w 1 n = (w n : ℝ) / (n.factorial : ℝ) := by
  rw [Q_def, ordBellPoly_one hn]

/-- Diagonal evaluation $Q_{k, k}(w) = Q_{1, 1}(w)^k = (w_1)^k$. -/
theorem Q_self (w : ℕ → ℕ) (k : ℕ) : Q w k k = (Q w 1 1) ^ k := by
  rw [Q_def, ordBellPoly_self, Q_one w le_rfl]

/-- Nonnegativity $Q_{k, n}(w) \ge 0$ for all $k, n \in \mathbb{N}$. -/
theorem Q_nonneg (w : ℕ → ℕ) (k n : ℕ) : 0 ≤ Q w k n := by
  rw [Q_eq_div_factorial_mul_partialBell]
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (partialBell_nonneg w n k)

/-- Strict positivity $Q_{k, n}(w) > 0$ for $1 \le k \le n$ when $w$ is a combinatorial sequence. -/
theorem Q_pos {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    0 < Q w k n := by
  rw [Q_eq_div_factorial_mul_partialBell]
  exact mul_pos
    (div_pos (Nat.cast_pos.2 (Nat.factorial_pos k)) (Nat.cast_pos.2 (Nat.factorial_pos n)))
    (partialBell_pos hw hk hkn)

/-- Convolution recurrence for $Q_{k, n}$ (`BellPolynomialDraft06.tex:93, 343`,
`\label{eq:recurrenceHere}`):
$$Q_{k + 1, n} = \sum_{m = 1}^{n - k} Q_{1, m} Q_{k, n - m} =
  \sum_{m = 1}^{n - k} Q_{k, n - m} Q_{1, m}$$
for $k \ge 1$ and $n \ge k + 1$. -/
theorem Q_succ_eq_sum_Icc (w : ℕ → ℕ) {k n : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n) :
    Q w (k + 1) n = ∑ m ∈ Finset.Icc 1 (n - k), Q w 1 m * Q w k (n - m) := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  rw [Q_def, ordBellPoly_succ_succ]
  have hsplit :
      Finset.Icc 1 (n' + 1) =
        Finset.Icc 1 (n' + 1 - k) ∪ Finset.Icc (n' + 1 - k + 1) (n' + 1) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (n' + 1 - k)) (Finset.Icc (n' + 1 - k + 1) (n' + 1)) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_Icc] at hm1 hm2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hzero :
      ∑ m ∈ Finset.Icc (n' + 1 - k + 1) (n' + 1),
        ((w m : ℝ) / (m.factorial : ℝ)) *
          ordBellPoly (n' + 1 - m) k (fun j ↦ (w j : ℝ) / (j.factorial : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hlt : n' + 1 - m < k := by
      simp only [Finset.mem_Icc] at hm
      omega
    rw [ordBellPoly_eq_zero_of_lt hlt, mul_zero]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hm).1
  rw [Q_one w hm1, Q_def]

/-- Commuted convolution recurrence $Q_{k + 1, n} = \sum_{m = 1}^{n - k} Q_{k, n - m} Q_{1, m}$
matching the exact factor order of Equation (2) (`BellPolynomialDraft06.tex:343`). -/
theorem Q_succ_eq_sum_Icc_comm (w : ℕ → ℕ) {k n : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n) :
    Q w (k + 1) n = ∑ m ∈ Finset.Icc 1 (n - k), Q w k (n - m) * Q w 1 m := by
  rw [Q_succ_eq_sum_Icc w hk hkn]
  exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _

/-- Exponential generating function of the first row (`BellPolynomialDraft06.tex:138`):
$$F(r) = \sum_{n = 1}^\infty \frac{w_n}{n!} r^n = \sum_{n = 1}^\infty Q_{1, n} r^n.$$ -/
noncomputable def genFun (w : ℕ → ℕ) (r : ℝ) : ℝ :=
  ∑' n : ℕ, Q w 1 (n + 1) * r ^ (n + 1)

/-- Definitional unfolding of `genFun`. -/
theorem genFun_def (w : ℕ → ℕ) (r : ℝ) :
    genFun w r = ∑' n : ℕ, Q w 1 (n + 1) * r ^ (n + 1) := by rfl

/-- Evaluation $F(0) = 0$. -/
@[simp, grind =]
theorem genFun_zero (w : ℕ → ℕ) : genFun w 0 = 0 := by
  simp [genFun_def]

/-- Predicate asserting that the first-row generating series $\sum_{n = 1}^\infty Q_{1, n} r^n$
converges at $r \in \mathbb{R}$. -/
def SummableGenFun (w : ℕ → ℕ) (r : ℝ) : Prop :=
  Summable (fun n : ℕ ↦ Q w 1 (n + 1) * r ^ (n + 1))

/-- Unfolding lemma for `SummableGenFun`. -/
@[simp, grind =]
theorem summableGenFun_iff (w : ℕ → ℕ) (r : ℝ) :
    SummableGenFun w r ↔ Summable (fun n : ℕ ↦ Q w 1 (n + 1) * r ^ (n + 1)) := by rfl

/-- Radius of convergence $R = \sup \{ r \ge 0 : F(r) < \infty \} \in [0, \infty]$
(`BellPolynomialDraft06.tex:142`). -/
noncomputable def convRadius (w : ℕ → ℕ) : ℝ≥0∞ :=
  sSup { r : ℝ≥0∞ | ∃ x : ℝ, 0 ≤ x ∧ r = ENNReal.ofReal x ∧ SummableGenFun w x }

/-- Definitional unfolding of `convRadius`. -/
theorem convRadius_def (w : ℕ → ℕ) :
    convRadius w =
      sSup { r : ℝ≥0∞ | ∃ x : ℝ, 0 ≤ x ∧ r = ENNReal.ofReal x ∧ SummableGenFun w x } := by rfl

/-- Monotonicity of `SummableGenFun` on $[0, \infty)$: if the series converges at $R_0 \ge 0$
and $0 \le r \le R_0$, then it converges at $r$. -/
theorem summableGenFun_of_le (w : ℕ → ℕ) {r R₀ : ℝ} (hr : 0 ≤ r) (hrr : r ≤ R₀)
    (hR₀ : SummableGenFun w R₀) :
    SummableGenFun w r := by
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (Q_nonneg w 1 (n + 1)) (pow_nonneg hr _))
    (fun n ↦ ?_) hR₀
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrr (n + 1)) (Q_nonneg w 1 (n + 1))

/-- Every $r \in (0, R)$ has a convergent first-row generating series `SummableGenFun w r`. -/
theorem summableGenFun_of_lt_convRadius (w : ℕ → ℕ) {r : ℝ} (hr0 : 0 ≤ r)
    (hrR : ENNReal.ofReal r < convRadius w) :
    SummableGenFun w r := by
  rw [convRadius_def, lt_sSup_iff] at hrR
  obtain ⟨y, ⟨x, hx0, rfl, hsum⟩, hrlt⟩ := hrR
  have hrx : r ≤ x := le_of_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr0).1 hrlt)
  exact summableGenFun_of_le w hr0 hrx hsum

/-- Conversely, if `SummableGenFun w x` holds for $x \ge 0$, then $\mathrm{ofReal}\,x \le R$. -/
theorem ofReal_le_convRadius_of_summableGenFun (w : ℕ → ℕ) {x : ℝ} (hx0 : 0 ≤ x)
    (hsum : SummableGenFun w x) :
    ENNReal.ofReal x ≤ convRadius w := by
  rw [convRadius_def]
  exact le_sSup ⟨x, hx0, rfl, hsum⟩

/-- For $r \in (0, R)$ and a combinatorial sequence $w$, $F(r) > 0$. -/
theorem genFun_pos {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) {r : ℝ} (hr0 : 0 < r)
    (hrR : ENNReal.ofReal r < convRadius w) :
    0 < genFun w r := by
  have hsum : SummableGenFun w r := summableGenFun_of_lt_convRadius w hr0.le hrR
  have h0 : 0 < Q w 1 1 * r ^ 1 := mul_pos (Q_pos hw le_rfl le_rfl) (pow_pos hr0 1)
  exact lt_of_lt_of_le h0
    (hsum.le_tsum 0 fun m _ ↦ mul_nonneg (Q_nonneg w 1 (m + 1)) (pow_nonneg hr0.le _))

/-- Full-index series representation $\sum_{n = 0}^\infty Q_{1, n} r^n = F(r)$. -/
theorem hasSum_Q_one_mul_pow (w : ℕ → ℕ) {r : ℝ} (hsum : SummableGenFun w r) :
    HasSum (fun n : ℕ ↦ Q w 1 n * r ^ n) (genFun w r) := by
  have hshift :
      HasSum (fun n : ℕ ↦ Q w 1 (n + 1) * r ^ (n + 1)) (genFun w r) := hsum.hasSum
  rw [← hasSum_nat_add_iff' 1]
  simpa [Q_succ_zero] using hshift

private lemma hasSum_cauchy_of_nonneg {f g : ℕ → ℝ} {a b : ℝ}
    (hf0 : ∀ n, 0 ≤ f n) (hg0 : ∀ n, 0 ≤ g n) (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun n ↦ ∑ ij ∈ Finset.antidiagonal n, f ij.1 * g ij.2) (a * b) := by
  have hprod : Summable (fun p : ℕ × ℕ ↦ f p.1 * g p.2) := by
    rw [summable_prod_of_nonneg (fun p ↦ mul_nonneg (hf0 p.1) (hg0 p.2))]
    refine ⟨fun x ↦ hg.summable.mul_left (f x), ?_⟩
    have htsum : (fun x ↦ ∑' y, f x * g y) = fun x ↦ f x * ∑' y, g y :=
      funext fun x ↦ tsum_mul_left
    rw [htsum]
    exact hf.summable.mul_right (∑' y, g y)
  have hanti_sum : Summable (fun n ↦ ∑ ij ∈ Finset.antidiagonal n, f ij.1 * g ij.2) :=
    summable_sum_mul_antidiagonal_of_summable_mul hprod
  have hanti_eq := hf.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg.summable hprod
  rw [hf.tsum_eq, hg.tsum_eq] at hanti_eq
  rw [hanti_eq]
  exact hanti_sum.hasSum

/-- Cauchy power identity (`BellPolynomialDraft06.tex:148, 862`): for $r \ge 0$ with
`SummableGenFun w r` and every $k \in \mathbb{N}$,
$$\sum_{n = 0}^\infty Q_{k, n} r^n = F(r)^k.$$ -/
theorem hasSum_Q_mul_pow (w : ℕ → ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hsum : SummableGenFun w r) (k : ℕ) :
    HasSum (fun n : ℕ ↦ Q w k n * r ^ n) (genFun w r ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    convert hasSum_ite_eq (0 : ℕ) (1 : ℝ) using 1
    ext n
    rcases n with _ | n
    · simp
    · simp
  | succ k ih =>
    have h1 : HasSum (fun n : ℕ ↦ Q w 1 n * r ^ n) (genFun w r) := hasSum_Q_one_mul_pow w hsum
    have hnonneg1 : ∀ n : ℕ, 0 ≤ Q w 1 n * r ^ n :=
      fun n ↦ mul_nonneg (Q_nonneg w 1 n) (pow_nonneg hr0 n)
    have hnonnegk : ∀ n : ℕ, 0 ≤ Q w k n * r ^ n :=
      fun n ↦ mul_nonneg (Q_nonneg w k n) (pow_nonneg hr0 n)
    have hcauchy := hasSum_cauchy_of_nonneg hnonneg1 hnonnegk h1 ih
    rw [← pow_succ'] at hcauchy
    refine hcauchy.congr_fun fun n ↦ ?_
    symm
    calc
      (∑ ij ∈ Finset.antidiagonal n, (Q w 1 ij.1 * r ^ ij.1) * (Q w k ij.2 * r ^ ij.2))
          = (∑ ij ∈ Finset.antidiagonal n, Q w 1 ij.1 * Q w k ij.2) * r ^ n := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ij hij ↦ ?_
        have hadd : ij.1 + ij.2 = n := Finset.mem_antidiagonal.1 hij
        calc
          (Q w 1 ij.1 * r ^ ij.1) * (Q w k ij.2 * r ^ ij.2)
              = (Q w 1 ij.1 * Q w k ij.2) * (r ^ ij.1 * r ^ ij.2) := by ring
          _ = (Q w 1 ij.1 * Q w k ij.2) * r ^ n := by rw [← pow_add, hadd]
      _ = Q w (k + 1) n * r ^ n := by
        congr 1
        rw [Q_def, Nat.add_comm k 1, ordBellPoly_add n 1 k,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← Q_def, ← Q_def]

/-- Shifted Cauchy power identity (`BellPolynomialDraft06.tex:148`): for $r \ge 0$ with
`SummableGenFun w r` and every $k \in \mathbb{N}$,
$$F(r)^k = \sum_{n = 0}^\infty Q_{k, n + k} r^{n + k}.$$ -/
theorem genFun_pow_eq_tsum_Q (w : ℕ → ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hsum : SummableGenFun w r)
    (k : ℕ) :
    genFun w r ^ k = ∑' n : ℕ, Q w k (n + k) * r ^ (n + k) := by
  have hfull := (hasSum_Q_mul_pow w hr0 hsum k)
  rw [← hasSum_nat_add_iff' k] at hfull
  have hzero : ∑ i ∈ Finset.range k, Q w k i * r ^ i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [Q_eq_zero_of_lt w (Finset.mem_range.1 hi), zero_mul]
  rw [hzero, sub_zero] at hfull
  exact hfull.tsum_eq.symm

/-- Elementary Chernoff-type positivity bound (`BellPolynomialDraft06.tex:152`):
for $0 < r < R$ and all $k, n \in \mathbb{N}$,
$$Q_{k, n} \le \frac{F(r)^k}{r^n}.$$ -/
theorem Q_le_genFun_pow_div_pow (w : ℕ → ℕ) {r : ℝ} (hr0 : 0 < r)
    (hrR : ENNReal.ofReal r < convRadius w) (k n : ℕ) :
    Q w k n ≤ genFun w r ^ k / r ^ n := by
  have hsum : SummableGenFun w r := summableGenFun_of_lt_convRadius w hr0.le hrR
  have hpow := hasSum_Q_mul_pow w hr0.le hsum k
  have hle : Q w k n * r ^ n ≤ genFun w r ^ k :=
    hpow.summable.le_tsum n (fun m _ ↦ mul_nonneg (Q_nonneg w k m) (pow_nonneg hr0.le m))
      |>.trans_eq hpow.tsum_eq
  exact (le_div_iff₀ (pow_pos hr0 n)).2 hle

/-- The function $\Lambda_{k, n}(r) = k \ln(F(r)) - n \ln(r)$ (`BellPolynomialDraft06.tex:157`). -/
noncomputable def Lambda (w : ℕ → ℕ) (k n : ℕ) (r : ℝ) : ℝ :=
  (k : ℝ) * Real.log (genFun w r) - (n : ℝ) * Real.log r

/-- Definitional unfolding of `Lambda`. -/
@[simp, grind =]
theorem Lambda_apply (w : ℕ → ℕ) (k n : ℕ) (r : ℝ) :
    Lambda w k n r = (k : ℝ) * Real.log (genFun w r) - (n : ℝ) * Real.log r := by rfl

/-- The normalized logarithmic objective $\mathcal{L}(r, \kappa) = \kappa \ln(F(r)) - \ln(r)$
(`BellPolynomialDraft06.tex:172`). -/
noncomputable def rateL (w : ℕ → ℕ) (r κ : ℝ) : ℝ :=
  κ * Real.log (genFun w r) - Real.log r

/-- Definitional unfolding of `rateL`. -/
@[simp, grind =]
theorem rateL_apply (w : ℕ → ℕ) (r κ : ℝ) :
    rateL w r κ = κ * Real.log (genFun w r) - Real.log r := by rfl

/-- Scaling relation $\Lambda_{k, n}(r) = n \mathcal{L}(r, k / n)$ for $n \ge 1$
(`BellPolynomialDraft06.tex:174`). -/
theorem Lambda_eq_mul_rateL (w : ℕ → ℕ) (k : ℕ) {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    Lambda w k n r = (n : ℝ) * rateL w r ((k : ℝ) / (n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [Lambda_apply, rateL_apply]
  field_simp [hn0]

/-- Pointwise logarithmic Chernoff bound (`BellPolynomialDraft06.tex:161-163`,
`\label{ineq:Upper}`): for $0 < r < R$ and $1 \le k \le n$,
$\ln(Q_{k, n}) \le \Lambda_{k, n}(r)$. -/
theorem log_Q_le_Lambda {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) {r : ℝ} (hr0 : 0 < r)
    (hrR : ENNReal.ofReal r < convRadius w) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Real.log (Q w k n) ≤ Lambda w k n r := by
  have hQpos : 0 < Q w k n := Q_pos hw hk hkn
  have hFpos : 0 < genFun w r := genFun_pos hw hr0 hrR
  have hle := Real.log_le_log hQpos (Q_le_genFun_pow_div_pow w hr0 hrR k n)
  rw [Real.log_div (ne_of_gt (pow_pos hFpos k)) (ne_of_gt (pow_pos hr0 n)),
    Real.log_pow, Real.log_pow] at hle
  exact hle

/-- If $R > 0$, the open interval $(0, R)$ of positive convergence radii is nonempty. -/
theorem nonempty_Ioo_convRadius {w : ℕ → ℕ} (hR : 0 < convRadius w) :
    ({ r : ℝ | 0 < r ∧ ENNReal.ofReal r < convRadius w }).Nonempty := by
  rcases eq_or_ne (convRadius w) ⊤ with htop | hne_top
  · exact ⟨1, zero_lt_one, by simp [htop]⟩
  · have hpos : 0 < (convRadius w).toReal := ENNReal.toReal_pos (ne_of_gt hR) hne_top
    refine ⟨(convRadius w).toReal / 2, half_pos hpos, ?_⟩
    have hlt : ENNReal.ofReal ((convRadius w).toReal / 2) <
        ENNReal.ofReal (convRadius w).toReal :=
      (ENNReal.ofReal_lt_ofReal_iff hpos).2 (half_lt_self hpos)
    rwa [ENNReal.ofReal_toReal hne_top] at hlt

/-- Infimum form of the logarithmic Chernoff upper bound (`BellPolynomialDraft06.tex:161-163`,
Equation (1), `\label{ineq:Upper}`):
$$\ln(Q_{k, n}) \le \inf_{r \in (0, R)} \Lambda_{k, n}(r).$$ -/
theorem log_Q_le_sInf_Lambda {w : ℕ → ℕ} (hw : IsCombinatorialSeq w)
    (hR : 0 < convRadius w) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Real.log (Q w k n) ≤
      sInf (Lambda w k n '' { r : ℝ | 0 < r ∧ ENNReal.ofReal r < convRadius w }) := by
  refine le_csInf ((nonempty_Ioo_convRadius hR).image (Lambda w k n)) ?_
  rintro _ ⟨r, ⟨hr0, hrR⟩, rfl⟩
  exact log_Q_le_Lambda hw hr0 hrR hk hkn

/-- The Cramér large deviation rate function
$\mathcal{G}(\kappa) = \inf_{r \in (0, R)} \mathcal{L}(r, \kappa)$
(`BellPolynomialDraft06.tex:99, 186`). -/
noncomputable def rateG (w : ℕ → ℕ) (κ : ℝ) : ℝ :=
  sInf ((fun r ↦ rateL w r κ) '' { r : ℝ | 0 < r ∧ ENNReal.ofReal r < convRadius w })

/-- Definitional unfolding of `rateG`. -/
theorem rateG_def (w : ℕ → ℕ) (κ : ℝ) :
    rateG w κ =
      sInf ((fun r ↦ rateL w r κ) '' { r : ℝ | 0 < r ∧ ENNReal.ofReal r < convRadius w }) := by rfl

/-- Pointwise upper bound $\mathcal{G}(\kappa) \le \mathcal{L}(r, \kappa)$ for $r \in (0, R)$
whenever $\mathcal{L}(\cdot, \kappa)$ is bounded below on $(0, R)$. -/
theorem rateG_le_rateL (w : ℕ → ℕ) (κ : ℝ) {r : ℝ} (hr0 : 0 < r)
    (hrR : ENNReal.ofReal r < convRadius w)
    (hbdd :
      BddBelow ((fun s ↦ rateL w s κ) '' { s : ℝ | 0 < s ∧ ENNReal.ofReal s < convRadius w })) :
    rateG w κ ≤ rateL w r κ := by
  rw [rateG_def]
  exact csInf_le hbdd ⟨r, ⟨hr0, hrR⟩, rfl⟩

/-- Normalized logarithmic Chernoff bound: for $1 \le k \le n$,
$\frac{1}{n} \ln(Q_{k, n}) \le \mathcal{G}(k / n)$ (`BellPolynomialDraft06.tex:305`). -/
theorem div_log_Q_le_rateG {w : ℕ → ℕ} (hw : IsCombinatorialSeq w)
    (hR : 0 < convRadius w) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Real.log (Q w k n) / (n : ℝ) ≤ rateG w ((k : ℝ) / (n : ℝ)) := by
  have hn1 : 1 ≤ n := le_trans hk hkn
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  rw [rateG_def]
  refine le_csInf
    ((nonempty_Ioo_convRadius hR).image (fun r ↦ rateL w r ((k : ℝ) / (n : ℝ)))) ?_
  rintro _ ⟨r, ⟨hr0, hrR⟩, rfl⟩
  rw [div_le_iff₀ hn0, mul_comm, ← Lambda_eq_mul_rateL w k hn1 r]
  exact log_Q_le_Lambda hw hr0 hrR hk hkn

/-- **Definition 2.1 (`\label{def:MainOne}`, `BellPolynomialDraft06.tex:176-188`)**:
The normalized Bell coefficients $Q_{k, n}(w)$ satisfy the Cramér large deviation property if
for every $\kappa \in (0, 1)$ and every sequence $k_n$ with $\lim_{n \to \infty} k_n / n = \kappa$,
$$\lim_{n \to \infty} \frac{1}{n} \ln(Q_{k_n, n}) = \mathcal{G}(\kappa).$$ -/
def SatisfiesCramerLDP (w : ℕ → ℕ) : Prop :=
  ∀ κ ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ → ℕ,
    Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 κ) →
    Tendsto (fun n : ℕ ↦ Real.log (Q w (k n) n) / (n : ℝ)) atTop (𝓝 (rateG w κ))

/-- Definitional unfolding of `SatisfiesCramerLDP`. -/
theorem satisfiesCramerLDP_def (w : ℕ → ℕ) :
    SatisfiesCramerLDP w =
      (∀ κ ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ → ℕ,
        Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 κ) →
        Tendsto (fun n : ℕ ↦ Real.log (Q w (k n) n) / (n : ℝ)) atTop (𝓝 (rateG w κ))) := by rfl

/-- Characterization of `SatisfiesCramerLDP`. -/
@[simp, grind =]
theorem satisfiesCramerLDP_iff (w : ℕ → ℕ) :
    SatisfiesCramerLDP w ↔
      ∀ κ ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ → ℕ,
        Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 κ) →
        Tendsto (fun n : ℕ ↦ Real.log (Q w (k n) n) / (n : ℝ)) atTop (𝓝 (rateG w κ)) := by rfl

end Papers.arxiv_2609_06281
