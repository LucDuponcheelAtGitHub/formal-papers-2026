module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pooneh Afsharijoo, Pedro D. González
   Pérez, Hussein Mourtada, "Partition identities associated with $A_r$-Surface singularities",
   arXiv:2601.12048, https://arxiv.org/abs/2601.12048. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12048.GeneratingSeries

/-!
# Type 1, Type 2, and Type 3 Generating Series (`S_1`, `S_2`, `S_{3,a}`, `S_{3,b}`, `S_3`)

This module formalizes the generating series of Types 1, 2, 3a, 3b, and 3 of
$\mathcal{F}_r(n)$ in `arXiv:2601.12048`:
- Section 2 (`\ref{S1}`, `\ref{S2}`): generating series of Type 1 (`type1_genFun`) and Type 2
  (`type2_genFun`).
- Section 4 (`\ref{3i}`, `\ref{3.b}`, `\ref{S3}`): generating series of Type 3a (`type3a_genFun`),
  Type 3b (`type3b_genFun`, both finite-cutoff and `HasSum` identities), and combined Type 3
  (`lemma_S3`).
-/

@[expose] public section

namespace Papers.arxiv_2601_12048

open scoped Finset PowerSeries PowerSeries.WithPiTopology

/-! ### 1. Counting helpers for sub-partitions and `ThreeColoredPartition` decompositions -/

private theorem coeff_eq_zero_of_X_pow_dvd {R : Type*} [CommRing R] {N n : ℕ} {f : R⟦X⟧}
    (h : (PowerSeries.X : R⟦X⟧) ^ N ∣ f) (hn : n < N) :
    PowerSeries.coeff n f = 0 :=
  PowerSeries.X_pow_dvd_iff.mp h n hn

private theorem coeff_eq_of_X_pow_dvd_sub {R : Type*} [CommRing R] {N n : ℕ} {f g : R⟦X⟧}
    (h : (PowerSeries.X : R⟦X⟧) ^ N ∣ f - g) (hn : n < N) :
    PowerSeries.coeff n f = PowerSeries.coeff n g :=
  sub_eq_zero.mp (map_sub (PowerSeries.coeff n) f g ▸ coeff_eq_zero_of_X_pow_dvd h hn)

private theorem card_Partition_zero : Fintype.card (Nat.Partition 0) = 1 :=
  Finset.card_eq_one.mpr ⟨default, by ext p; simp [Subsingleton.elim p default]⟩

private theorem isGordonB_self_zero {r : ℕ} (hr : 1 ≤ r) (p : (0 : ℕ).Partition) :
    isGordonB r r p := by
  have hp : p = default := Subsingleton.elim p default
  subst hp
  simp [isGordonB_iff, isGordonList_iff, descParts_def, show 0 < r by omega]

private theorem B_card_zero {r : ℕ} (hr : 1 ≤ r) : B_card r r 0 = 1 := by
  rw [B_card_def, Finset.card_eq_one]
  refine ⟨default, by ext p; simp [Subsingleton.elim p default, isGordonB_self_zero hr]⟩

private theorem partition_parts_eq_zero_of_eq_zero {m : ℕ} (q : Nat.Partition m) (hm0 : m = 0) :
    q.parts = 0 := by
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro x hx
  have hpos := (q.parts_pos hx).trans_le (Multiset.le_sum_of_mem hx)
  rw [q.parts_sum] at hpos
  omega

private theorem card_nonempty_Partition (n : ℕ) :
    #{q : n.Partition | 0 < q.parts.card} = if n = 0 then 0 else Fintype.card n.Partition := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro q _ hq
    have hp : q = default := Subsingleton.elim q default
    subst hp
    simp at hq
  · simp only [hn.ne', ↓reduceIte]
    have hfilt : (Finset.univ.filter fun q : n.Partition ↦ 0 < q.parts.card) = Finset.univ :=
      Finset.filter_eq_self.mpr fun q _ ↦ by
        by_contra! h0
        have hcard0 : q.parts.card = 0 := by omega
        have hsum := q.parts_sum
        rw [Multiset.card_eq_zero.mp hcard0, Multiset.sum_zero] at hsum
        omega
    rw [hfilt, Finset.card_univ]

private theorem card_nonempty_isGordonB (r n : ℕ) :
    #{q : n.Partition | isGordonB r r q ∧ 0 < q.parts.card} =
      if n = 0 then 0 else B_card r r n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro q _ hq
    have hp : q = default := Subsingleton.elim q default
    subst hp
    simp at hq
  · simp only [hn.ne', ↓reduceIte, B_card_def]
    congr 1; ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    intro _
    by_contra! h0
    have hcard0 : q.parts.card = 0 := by omega
    have hsum := q.parts_sum
    rw [Multiset.card_eq_zero.mp hcard0, Multiset.sum_zero] at hsum
    omega

private theorem threeColoredPartition_ext_parts {n : ℕ} {p q : ThreeColoredPartition n}
    (hb : p.black.parts = q.black.parts) (hr : p.red.parts = q.red.parts)
    (hg : p.green.parts = q.green.parts) : p = q := by
  have hnb : p.nb = q.nb := by rw [← p.black.parts_sum, hb, q.black.parts_sum]
  have hnr : p.nr = q.nr := by rw [← p.red.parts_sum, hr, q.red.parts_sum]
  have hng : p.ng = q.ng := by rw [← p.green.parts_sum, hg, q.green.parts_sum]
  cases p; cases q
  dsimp only at hb hr hg hnb hnr hng
  subst hnb; subst hnr; subst hng
  congr 1
  · exact Nat.Partition.ext hb
  · exact Nat.Partition.ext hr
  · exact Nat.Partition.ext hg

private theorem card_blackRed_split {n : ℕ} (Pb : ∀ {m : ℕ}, Nat.Partition m → Prop)
    (Pr : ∀ {m : ℕ}, Nat.Partition m → Prop) [∀ m, DecidablePred (Pb (m := m))]
    [∀ m, DecidablePred (Pr (m := m))] :
    #{p : ThreeColoredPartition n | ¬ p.hasGreen ∧ Pb p.black ∧ Pr p.red} =
      ∑ ab ∈ Finset.antidiagonal n,
        #{b : ab.1.Partition | Pb b} * #{r : ab.2.Partition | Pr r} := by
  classical
  let Pset := Finset.univ.filter fun p : ThreeColoredPartition n ↦
    ¬ p.hasGreen ∧ Pb p.black ∧ Pr p.red
  change #Pset = _
  have hmaps : ∀ p ∈ Pset, (p.nb, p.nr) ∈ Finset.antidiagonal n := fun p hp ↦ by
    have hng : p.ng = 0 := by
      have hg := (Finset.mem_filter.mp hp).2.1
      rw [ThreeColoredPartition.hasGreen_iff_ng_pos] at hg
      omega
    rw [Finset.mem_antidiagonal]
    have hs := p.sum_eq
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun ⟨nb, nr⟩ hab ↦ ?_
  rw [Finset.mem_antidiagonal] at hab
  rw [← Finset.card_product]
  refine Finset.card_bij
    (fun p hp ↦
      have hp2 := (Finset.mem_filter.mp hp).2
      (partitionOfEq p.black (Prod.mk.inj hp2).1, partitionOfEq p.red (Prod.mk.inj hp2).2))
    (fun p hp ↦ by
      have h1 := (Finset.mem_filter.mp hp).1
      have hp2 := (Finset.mem_filter.mp hp).2
      have hnb : p.nb = nb := (Prod.mk.inj hp2).1
      have hnr : p.nr = nr := (Prod.mk.inj hp2).2
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      · have hPb := (Finset.mem_filter.mp h1).2.2.1
        cases hnb; exact hPb
      · have hPr := (Finset.mem_filter.mp h1).2.2.2
        cases hnr; exact hPr)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ by
      have hng1 : p₁.ng = 0 := by
        have := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2.1
        rw [ThreeColoredPartition.hasGreen_iff_ng_pos] at this; omega
      have hng2 : p₂.ng = 0 := by
        have := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2.1
        rw [ThreeColoredPartition.hasGreen_iff_ng_pos] at this; omega
      have hb : p₁.black.parts = p₂.black.parts := congrArg Nat.Partition.parts (Prod.mk.inj heq).1
      have hr : p₁.red.parts = p₂.red.parts := congrArg Nat.Partition.parts (Prod.mk.inj heq).2
      exact threeColoredPartition_ext_parts hb hr
        ((partition_parts_eq_zero_of_eq_zero p₁.green hng1).trans
          (partition_parts_eq_zero_of_eq_zero p₂.green hng2).symm))
    (fun ⟨b, r⟩ hbr ↦ by
      rcases Finset.mem_product.mp hbr with ⟨hb, hr⟩
      let p : ThreeColoredPartition n :=
        { nb := nb, nr := nr, ng := 0, sum_eq := by omega,
          black := b, red := r, green := default }
      have hng : ¬ p.hasGreen := by
        rw [ThreeColoredPartition.hasGreen_iff_ng_pos]; simp [p]
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hng, (Finset.mem_filter.mp hb).2, (Finset.mem_filter.mp hr).2⟩, rfl⟩, rfl⟩)

private theorem card_blackGreen_split {n : ℕ} (Pb : ∀ {m : ℕ}, Nat.Partition m → Prop)
    (Pg : ∀ {m : ℕ}, Nat.Partition m → Prop) [∀ m, DecidablePred (Pb (m := m))]
    [∀ m, DecidablePred (Pg (m := m))] :
    #{p : ThreeColoredPartition n | ¬ p.hasRed ∧ Pb p.black ∧ Pg p.green} =
      ∑ ab ∈ Finset.antidiagonal n,
        #{b : ab.1.Partition | Pb b} * #{g : ab.2.Partition | Pg g} := by
  classical
  let Pset := Finset.univ.filter fun p : ThreeColoredPartition n ↦
    ¬ p.hasRed ∧ Pb p.black ∧ Pg p.green
  change #Pset = _
  have hmaps : ∀ p ∈ Pset, (p.nb, p.ng) ∈ Finset.antidiagonal n := fun p hp ↦ by
    have hnr : p.nr = 0 := by
      have hr := (Finset.mem_filter.mp hp).2.1
      rw [ThreeColoredPartition.hasRed_iff_nr_pos] at hr
      omega
    rw [Finset.mem_antidiagonal]
    have hs := p.sum_eq
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun ⟨nb, ng⟩ hab ↦ ?_
  rw [Finset.mem_antidiagonal] at hab
  rw [← Finset.card_product]
  refine Finset.card_bij
    (fun p hp ↦
      have hp2 := (Finset.mem_filter.mp hp).2
      (partitionOfEq p.black (Prod.mk.inj hp2).1, partitionOfEq p.green (Prod.mk.inj hp2).2))
    (fun p hp ↦ by
      have h1 := (Finset.mem_filter.mp hp).1
      have hp2 := (Finset.mem_filter.mp hp).2
      have hnb : p.nb = nb := (Prod.mk.inj hp2).1
      have hng : p.ng = ng := (Prod.mk.inj hp2).2
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      · have hPb := (Finset.mem_filter.mp h1).2.2.1
        cases hnb; exact hPb
      · have hPg := (Finset.mem_filter.mp h1).2.2.2
        cases hng; exact hPg)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ by
      have hnr1 : p₁.nr = 0 := by
        have := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2.1
        rw [ThreeColoredPartition.hasRed_iff_nr_pos] at this; omega
      have hnr2 : p₂.nr = 0 := by
        have := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2.1
        rw [ThreeColoredPartition.hasRed_iff_nr_pos] at this; omega
      have hb : p₁.black.parts = p₂.black.parts := congrArg Nat.Partition.parts (Prod.mk.inj heq).1
      have hg : p₁.green.parts = p₂.green.parts := congrArg Nat.Partition.parts (Prod.mk.inj heq).2
      exact threeColoredPartition_ext_parts hb
        ((partition_parts_eq_zero_of_eq_zero p₁.red hnr1).trans
          (partition_parts_eq_zero_of_eq_zero p₂.red hnr2).symm) hg)
    (fun ⟨b, g⟩ hbg ↦ by
      rcases Finset.mem_product.mp hbg with ⟨hb, hg⟩
      let p : ThreeColoredPartition n :=
        { nb := nb, nr := 0, ng := ng, sum_eq := by omega,
          black := b, red := default, green := g }
      have hnr : ¬ p.hasRed := by
        rw [ThreeColoredPartition.hasRed_iff_nr_pos]; simp [p]
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hnr, (Finset.mem_filter.mp hb).2, (Finset.mem_filter.mp hg).2⟩, rfl⟩, rfl⟩)

private theorem card_redGreen_split {n : ℕ} (Pr : ∀ {m : ℕ}, Nat.Partition m → Prop)
    (Pg : ∀ {m : ℕ}, Nat.Partition m → Prop) [∀ m, DecidablePred (Pr (m := m))]
    [∀ m, DecidablePred (Pg (m := m))] :
    #{p : ThreeColoredPartition n | ¬ p.hasBlack ∧ Pr p.red ∧ Pg p.green} =
      ∑ ab ∈ Finset.antidiagonal n,
        #{r : ab.1.Partition | Pr r} * #{g : ab.2.Partition | Pg g} := by
  classical
  let Pset := Finset.univ.filter fun p : ThreeColoredPartition n ↦
    ¬ p.hasBlack ∧ Pr p.red ∧ Pg p.green
  change #Pset = _
  have hmaps : ∀ p ∈ Pset, (p.nr, p.ng) ∈ Finset.antidiagonal n := fun p hp ↦ by
    have hnb : p.nb = 0 := by
      have hb := (Finset.mem_filter.mp hp).2.1
      rw [ThreeColoredPartition.hasBlack_iff_nb_pos] at hb
      omega
    rw [Finset.mem_antidiagonal]
    have hs := p.sum_eq
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun ⟨nr, ng⟩ hab ↦ ?_
  rw [Finset.mem_antidiagonal] at hab
  rw [← Finset.card_product]
  refine Finset.card_bij
    (fun p hp ↦
      have hp2 := (Finset.mem_filter.mp hp).2
      (partitionOfEq p.red (Prod.mk.inj hp2).1, partitionOfEq p.green (Prod.mk.inj hp2).2))
    (fun p hp ↦ by
      have h1 := (Finset.mem_filter.mp hp).1
      have hp2 := (Finset.mem_filter.mp hp).2
      have hnr : p.nr = nr := (Prod.mk.inj hp2).1
      have hng : p.ng = ng := (Prod.mk.inj hp2).2
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      · have hPr := (Finset.mem_filter.mp h1).2.2.1
        cases hnr; exact hPr
      · have hPg := (Finset.mem_filter.mp h1).2.2.2
        cases hng; exact hPg)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ by
      have hnb1 : p₁.nb = 0 := by
        have := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2.1
        rw [ThreeColoredPartition.hasBlack_iff_nb_pos] at this; omega
      have hnb2 : p₂.nb = 0 := by
        have := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2.1
        rw [ThreeColoredPartition.hasBlack_iff_nb_pos] at this; omega
      have hr : p₁.red.parts = p₂.red.parts := congrArg Nat.Partition.parts (Prod.mk.inj heq).1
      have hg : p₁.green.parts = p₂.green.parts := congrArg Nat.Partition.parts (Prod.mk.inj heq).2
      exact threeColoredPartition_ext_parts
        ((partition_parts_eq_zero_of_eq_zero p₁.black hnb1).trans
          (partition_parts_eq_zero_of_eq_zero p₂.black hnb2).symm) hr hg)
    (fun ⟨r, g⟩ hrg ↦ by
      rcases Finset.mem_product.mp hrg with ⟨hr, hg⟩
      let p : ThreeColoredPartition n :=
        { nb := 0, nr := nr, ng := ng, sum_eq := by omega,
          black := default, red := r, green := g }
      have hnb : ¬ p.hasBlack := by
        rw [ThreeColoredPartition.hasBlack_iff_nb_pos]; simp [p]
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hnb, (Finset.mem_filter.mp hr).2, (Finset.mem_filter.mp hg).2⟩, rfl⟩, rfl⟩)

/-! ### 2. Type 1 and Type 2 generating series (`\ref{S1}`, `\ref{S2}`) -/

private theorem card_single_black {n : ℕ} :
    #{p : ThreeColoredPartition n | p.hasBlack ∧ ¬ p.hasRed ∧ ¬ p.hasGreen} =
      if n = 0 then 0 else Fintype.card n.Partition := by
  have heq : #{p : ThreeColoredPartition n | p.hasBlack ∧ ¬ p.hasRed ∧ ¬ p.hasGreen} =
      #{p : ThreeColoredPartition n | ¬ p.hasGreen ∧ (0 < p.black.parts.card) ∧
        (p.red.parts.card = 0)} := by
    congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ThreeColoredPartition.hasBlack_iff,
      ThreeColoredPartition.hasRed_iff, ThreeColoredPartition.lenBlack_def,
      ThreeColoredPartition.lenRed_def]
    exact ⟨fun ⟨hb, hred, hg⟩ ↦ ⟨hg, hb, by omega⟩, fun ⟨hg, hb, hred⟩ ↦ ⟨hb, by omega, hg⟩⟩
  rw [heq, card_blackRed_split (fun b ↦ 0 < b.parts.card) (fun r ↦ r.parts.card = 0)]
  have hsing : ∀ m : ℕ, #{r : m.Partition | r.parts.card = 0} = if m = 0 then 1 else 0 := by
    intro m; rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [↓reduceIte, Finset.card_eq_one]
      exact ⟨default, by ext p; simp [Subsingleton.elim p default]⟩
    · simp only [hm.ne', ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r _ hr0
      have hsum := r.parts_sum
      rw [Multiset.card_eq_zero.mp hr0, Multiset.sum_zero] at hsum
      omega
  simp_rw [hsing, card_nonempty_Partition]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [show Finset.antidiagonal (0 : ℕ) = {(0, 0)} from rfl]
  · simp only [hn.ne', ↓reduceIte]
    rw [Finset.sum_eq_single (n, 0)]
    · simp [hn.ne']
    · intro ab hab hne
      rw [Finset.mem_antidiagonal] at hab
      have hne2 : ab.2 ≠ 0 := fun h0 ↦ hne (Prod.ext (by omega) h0)
      simp [hne2]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (add_zero n)) hnot

private theorem card_single_red {n : ℕ} :
    #{p : ThreeColoredPartition n | ¬ p.hasBlack ∧ p.hasRed ∧ ¬ p.hasGreen} =
      if n = 0 then 0 else Fintype.card n.Partition := by
  have heq : #{p : ThreeColoredPartition n | ¬ p.hasBlack ∧ p.hasRed ∧ ¬ p.hasGreen} =
      #{p : ThreeColoredPartition n | ¬ p.hasGreen ∧ (p.black.parts.card = 0) ∧
        (0 < p.red.parts.card)} := by
    congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ThreeColoredPartition.hasBlack_iff,
      ThreeColoredPartition.hasRed_iff, ThreeColoredPartition.lenBlack_def,
      ThreeColoredPartition.lenRed_def]
    exact ⟨fun ⟨hb, hred, hg⟩ ↦ ⟨hg, by omega, hred⟩, fun ⟨hg, hb, hred⟩ ↦ ⟨by omega, hred, hg⟩⟩
  rw [heq, card_blackRed_split (fun b ↦ b.parts.card = 0) (fun r ↦ 0 < r.parts.card)]
  have hsing : ∀ m : ℕ, #{b : m.Partition | b.parts.card = 0} = if m = 0 then 1 else 0 := by
    intro m; rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [↓reduceIte, Finset.card_eq_one]
      exact ⟨default, by ext p; simp [Subsingleton.elim p default]⟩
    · simp only [hm.ne', ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b _ hb0
      have hsum := b.parts_sum
      rw [Multiset.card_eq_zero.mp hb0, Multiset.sum_zero] at hsum
      omega
  simp_rw [hsing, card_nonempty_Partition]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [show Finset.antidiagonal (0 : ℕ) = {(0, 0)} from rfl]
  · simp only [hn.ne', ↓reduceIte]
    rw [Finset.sum_eq_single (0, n)]
    · simp [hn.ne']
    · intro ab hab hne
      rw [Finset.mem_antidiagonal] at hab
      have hne1 : ab.1 ≠ 0 := fun h0 ↦ hne (Prod.ext h0 (by omega))
      simp [hne1]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (zero_add n)) hnot

private theorem card_single_green (r n : ℕ) :
    #{p : ThreeColoredPartition n |
        ¬ p.hasBlack ∧ ¬ p.hasRed ∧ p.hasGreen ∧ isGordonB r r p.green} =
      if n = 0 then 0 else B_card r r n := by
  have heq : #{p : ThreeColoredPartition n |
        ¬ p.hasBlack ∧ ¬ p.hasRed ∧ p.hasGreen ∧ isGordonB r r p.green} =
      #{p : ThreeColoredPartition n | ¬ p.hasRed ∧ (p.black.parts.card = 0) ∧
        (isGordonB r r p.green ∧ 0 < p.green.parts.card)} := by
    congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ThreeColoredPartition.hasBlack_iff,
      ThreeColoredPartition.hasGreen_iff, ThreeColoredPartition.lenBlack_def,
      ThreeColoredPartition.lenGreen_def]
    exact ⟨fun ⟨hb, hred, hg, hB⟩ ↦ ⟨hred, by omega, hB, hg⟩,
      fun ⟨hred, hb, hB, hg⟩ ↦ ⟨by omega, hred, hg, hB⟩⟩
  rw [heq, card_blackGreen_split (fun b ↦ b.parts.card = 0)
    (fun g ↦ isGordonB r r g ∧ 0 < g.parts.card)]
  have hsing : ∀ m : ℕ, #{b : m.Partition | b.parts.card = 0} = if m = 0 then 1 else 0 := by
    intro m; rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [↓reduceIte, Finset.card_eq_one]
      exact ⟨default, by ext p; simp [Subsingleton.elim p default]⟩
    · simp only [hm.ne', ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b _ hb0
      have hsum := b.parts_sum
      rw [Multiset.card_eq_zero.mp hb0, Multiset.sum_zero] at hsum
      omega
  simp_rw [hsing, card_nonempty_isGordonB r]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [show Finset.antidiagonal (0 : ℕ) = {(0, 0)} from rfl]
  · simp only [hn.ne', ↓reduceIte]
    rw [Finset.sum_eq_single (0, n)]
    · simp [hn.ne']
    · intro ab hab hne
      rw [Finset.mem_antidiagonal] at hab
      have hne1 : ab.1 ≠ 0 := fun h0 ↦ hne (Prod.ext h0 (by omega))
      simp [hne1]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (zero_add n)) hnot

private theorem card_empty_threeColored {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    #{p : ThreeColoredPartition n |
        ¬ p.hasBlack ∧ ¬ p.hasRed ∧ ¬ p.hasGreen ∧ isGordonB r r p.green} =
      if n = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [↓reduceIte, Finset.card_eq_one]
    let p0 : ThreeColoredPartition 0 :=
      { nb := 0, nr := 0, ng := 0, sum_eq := rfl,
        black := default, red := default, green := default }
    refine ⟨p0, ?_⟩
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hb, hred, hg, _⟩
      have hnb : p.nb = 0 := by
        rw [ThreeColoredPartition.hasBlack_iff_nb_pos] at hb; omega
      have hnr : p.nr = 0 := by
        rw [ThreeColoredPartition.hasRed_iff_nr_pos] at hred; omega
      have hng : p.ng = 0 := by
        rw [ThreeColoredPartition.hasGreen_iff_ng_pos] at hg; omega
      exact threeColoredPartition_ext_parts
        ((partition_parts_eq_zero_of_eq_zero p.black hnb).trans
          (partition_parts_eq_zero_of_eq_zero default rfl).symm)
        ((partition_parts_eq_zero_of_eq_zero p.red hnr).trans
          (partition_parts_eq_zero_of_eq_zero default rfl).symm)
        ((partition_parts_eq_zero_of_eq_zero p.green hng).trans
          (partition_parts_eq_zero_of_eq_zero default rfl).symm)
    · rintro rfl
      refine ⟨by simp [p0, ThreeColoredPartition.hasBlack_iff_nb_pos],
        by simp [p0, ThreeColoredPartition.hasRed_iff_nr_pos],
        by simp [p0, ThreeColoredPartition.hasGreen_iff_ng_pos],
        isGordonB_self_zero hr default⟩
  · simp only [hn.ne', ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ ⟨hb, hred, hg, _⟩
    rw [ThreeColoredPartition.hasBlack_iff_nb_pos] at hb
    rw [ThreeColoredPartition.hasRed_iff_nr_pos] at hred
    rw [ThreeColoredPartition.hasGreen_iff_ng_pos] at hg
    have hs := p.sum_eq
    omega

/-- **Equation `(\ref{S1})`**: for any commutative ring `R` and $r \ge 2$, the generating series
of Type 1 partitions in $\mathcal{F}_r(n)$ equals
$S_1 = 1 + 2(\mathbf{H} - 1) + (\mathbf{G}_r - 1)$. -/
theorem type1_genFun (R : Type*) [CommRing R] {r : ℕ} (hr : 2 ≤ r) :
    PowerSeries.mk (fun n ↦ (#{p : ThreeColoredPartition n | isType1 r p} : R)) =
      S1_series R r := by
  have hr1 : 1 ≤ r := by omega
  ext n
  rw [PowerSeries.coeff_mk, S1_series_def]
  simp only [map_add, map_sub, PowerSeries.coeff_one, coeff_G_r_series]
  rw [show (2 : R⟦X⟧) * (H_series R - 1) = (H_series R - 1) + (H_series R - 1) from two_mul _,
    map_add, map_sub, PowerSeries.coeff_one, coeff_H_series]
  have hdecomp : ∀ p : ThreeColoredPartition n,
      isType1 r p ↔
        (¬ p.hasBlack ∧ ¬ p.hasRed ∧ ¬ p.hasGreen ∧ isGordonB r r p.green) ∨
        (p.hasBlack ∧ ¬ p.hasRed ∧ ¬ p.hasGreen) ∨
        (¬ p.hasBlack ∧ p.hasRed ∧ ¬ p.hasGreen) ∨
        (¬ p.hasBlack ∧ ¬ p.hasRed ∧ p.hasGreen ∧ isGordonB r r p.green) := by
    intro p
    have hg0 : ¬ p.hasGreen → isGordonB r r p.green := fun hng ↦ by
      rw [ThreeColoredPartition.hasGreen_iff_ng_pos, not_lt, Nat.le_zero] at hng
      have hg_nil := partition_parts_eq_zero_of_eq_zero p.green hng
      simp [isGordonB_iff, isGordonList_iff, descParts_def, hg_nil, show 0 < r by omega]
    rw [isType1_iff, ThreeColoredPartition.colorCount_def]
    by_cases hb : p.hasBlack <;> by_cases hred : p.hasRed <;> by_cases hg : p.hasGreen
    · simp only [hb, hred, hg, ↓reduceIte]; constructor <;> [intro ⟨_, h⟩; intro h] <;>
        first | omega | tauto
    · simp only [hb, hred, hg, ↓reduceIte]; constructor <;> [intro ⟨_, h⟩; intro h] <;>
        first | omega | tauto
    · simp only [hb, hred, hg, ↓reduceIte]; constructor <;> [intro ⟨_, h⟩; intro h] <;>
        first | omega | tauto
    · simp only [hb, hred, hg, ↓reduceIte]
      exact ⟨fun _ ↦ Or.inr (Or.inl ⟨trivial, not_false, not_false⟩),
        fun _ ↦ ⟨hg0 hg, by omega⟩⟩
    · simp only [hb, hred, hg, ↓reduceIte]; constructor <;> [intro ⟨_, h⟩; intro h] <;>
        first | omega | tauto
    · simp only [hb, hred, hg, ↓reduceIte]
      exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inl ⟨not_false, trivial, not_false⟩)),
        fun _ ↦ ⟨hg0 hg, by omega⟩⟩
    · simp only [hb, hred, hg, ↓reduceIte]
      exact ⟨fun ⟨hgB, _⟩ ↦ Or.inr (Or.inr (Or.inr ⟨not_false, not_false, trivial, hgB⟩)),
        fun h ↦ by rcases h with h | h | h | h <;> first | exact ⟨h.2.2.2, by omega⟩ | tauto⟩
    · simp only [hb, hred, hg, ↓reduceIte]
      exact ⟨fun ⟨hgB, _⟩ ↦ Or.inl ⟨not_false, not_false, not_false, hgB⟩,
        fun _ ↦ ⟨hg0 hg, by omega⟩⟩
  have hcard_split : #{p : ThreeColoredPartition n | isType1 r p} =
      #{p : ThreeColoredPartition n |
          ¬ p.hasBlack ∧ ¬ p.hasRed ∧ ¬ p.hasGreen ∧ isGordonB r r p.green} +
      #{p : ThreeColoredPartition n | p.hasBlack ∧ ¬ p.hasRed ∧ ¬ p.hasGreen} +
      #{p : ThreeColoredPartition n | ¬ p.hasBlack ∧ p.hasRed ∧ ¬ p.hasGreen} +
      #{p : ThreeColoredPartition n |
          ¬ p.hasBlack ∧ ¬ p.hasRed ∧ p.hasGreen ∧ isGordonB r r p.green} := by
    classical
    let A := Finset.univ.filter fun p : ThreeColoredPartition n ↦
      ¬ p.hasBlack ∧ ¬ p.hasRed ∧ ¬ p.hasGreen ∧ isGordonB r r p.green
    let B := Finset.univ.filter fun p : ThreeColoredPartition n ↦
      p.hasBlack ∧ ¬ p.hasRed ∧ ¬ p.hasGreen
    let C := Finset.univ.filter fun p : ThreeColoredPartition n ↦
      ¬ p.hasBlack ∧ p.hasRed ∧ ¬ p.hasGreen
    let D := Finset.univ.filter fun p : ThreeColoredPartition n ↦
      ¬ p.hasBlack ∧ ¬ p.hasRed ∧ p.hasGreen ∧ isGordonB r r p.green
    have hU : Finset.univ.filter (fun p : ThreeColoredPartition n ↦ isType1 r p) =
        A ∪ B ∪ C ∪ D := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, A, B, C, D]
      rw [hdecomp p]; tauto
    have dAB : Disjoint A B := Finset.disjoint_filter.mpr fun p _ hA hB ↦ hA.1 hB.1
    have dABC : Disjoint (A ∪ B) C := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_filter.mpr fun p _ hA hC ↦ hA.2.1 hC.2.1,
        Finset.disjoint_filter.mpr fun p _ hB hC ↦ hC.1 hB.1⟩
    have dABCD : Disjoint (A ∪ B ∪ C) D := by
      rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
      refine ⟨⟨Finset.disjoint_filter.mpr fun p _ hA hD ↦ hA.2.2.1 hD.2.2.1,
          Finset.disjoint_filter.mpr fun p _ hB hD ↦ hB.2.2 hD.2.2.1⟩,
        Finset.disjoint_filter.mpr fun p _ hC hD ↦ hC.2.2 hD.2.2.1⟩
    rw [hU, Finset.card_union_of_disjoint dABCD, Finset.card_union_of_disjoint dABC,
      Finset.card_union_of_disjoint dAB]
  rw [hcard_split, card_empty_threeColored hr1 n, card_single_black, card_single_red,
    card_single_green r n]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [B_card_zero hr1]
  · simp only [hn.ne', ↓reduceIte, Nat.cast_zero, Nat.cast_add]
    ring

/-- **Equation `(\ref{S2})`**: for any commutative ring `R` and $r \ge 2$, the generating series of
Type 2 partitions in $\mathcal{F}_r(n)$ equals $S_2 = 2(\mathbf{H} - 1)(\mathbf{G}_r - 1)$. -/
theorem type2_genFun (R : Type*) [CommRing R] {r : ℕ} (hr : 2 ≤ r) :
    PowerSeries.mk (fun n ↦ (#{p : ThreeColoredPartition n | isType2 r p} : R)) =
      S2_series R r := by
  have hr1 : 1 ≤ r := by omega
  have hH1 : ∀ n : ℕ, PowerSeries.coeff n (H_series R - 1) =
      if n = 0 then (0 : R) else (Fintype.card n.Partition : R) := by
    intro n; rw [map_sub, coeff_H_series, PowerSeries.coeff_one]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simp [hn.ne']
  have hG1 : ∀ n : ℕ, PowerSeries.coeff n (G_r_series R r - 1) =
      if n = 0 then (0 : R) else (B_card r r n : R) := by
    intro n; rw [map_sub, coeff_G_r_series, PowerSeries.coeff_one]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [B_card_zero hr1]
    · simp [hn.ne']
  ext n
  rw [PowerSeries.coeff_mk, S2_series_def,
    show (2 : R⟦X⟧) * (H_series R - 1) * (G_r_series R r - 1) =
      (H_series R - 1) * (G_r_series R r - 1) + (H_series R - 1) * (G_r_series R r - 1) by ring,
    map_add, ← two_mul, PowerSeries.coeff_mul]
  have hsum_anti : ∑ x ∈ Finset.antidiagonal n,
      PowerSeries.coeff x.1 (H_series R - 1) * PowerSeries.coeff x.2 (G_r_series R r - 1) =
      ((∑ x ∈ Finset.antidiagonal n,
        #{b : x.1.Partition | 0 < b.parts.card} *
          #{g : x.2.Partition | isGordonB r r g ∧ 0 < g.parts.card} : ℕ) : R) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Nat.cast_mul, hH1 x.1, hG1 x.2, card_nonempty_Partition, card_nonempty_isGordonB r]
    split_ifs <;> simp
  rw [hsum_anti, ← card_blackGreen_split (fun b ↦ 0 < b.parts.card)
      (fun g ↦ isGordonB r r g ∧ 0 < g.parts.card)]
  have hcard2 : #{p : ThreeColoredPartition n | isType2 r p} =
      #{p : ThreeColoredPartition n |
          ¬ p.hasRed ∧ 0 < p.black.parts.card ∧ isGordonB r r p.green ∧ 0 < p.green.parts.card} +
      #{p : ThreeColoredPartition n |
          ¬ p.hasBlack ∧ 0 < p.red.parts.card ∧
            isGordonB r r p.green ∧ 0 < p.green.parts.card} := by
    classical
    let A := Finset.univ.filter fun p : ThreeColoredPartition n ↦
      ¬ p.hasRed ∧ 0 < p.black.parts.card ∧ isGordonB r r p.green ∧ 0 < p.green.parts.card
    let B := Finset.univ.filter fun p : ThreeColoredPartition n ↦
      ¬ p.hasBlack ∧ 0 < p.red.parts.card ∧ isGordonB r r p.green ∧ 0 < p.green.parts.card
    have hU : Finset.univ.filter (fun p : ThreeColoredPartition n ↦ isType2 r p) = A ∪ B := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, A, B,
        isType2_iff, ThreeColoredPartition.colorCount_def, ThreeColoredPartition.hasBlack_iff,
        ThreeColoredPartition.hasRed_iff, ThreeColoredPartition.hasGreen_iff,
        ThreeColoredPartition.lenBlack_def, ThreeColoredPartition.lenRed_def,
        ThreeColoredPartition.lenGreen_def]
      by_cases hb : 0 < p.black.parts.card <;> by_cases hred : 0 < p.red.parts.card <;>
        by_cases hg : 0 < p.green.parts.card
      · simp [hb, hred, hg]
      · simp [hb, hred, hg]
      · simp [hb, hred, hg]
      · simp [hb, hred, hg]
      · simp [hb, hred, hg]
      · simp [hb, hred, hg]
      · simp [hb, hred, hg]
      · simp [hb, hred, hg]
    have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun p _ hA hB ↦
      hB.1 (by
        rw [ThreeColoredPartition.hasBlack_iff, ThreeColoredPartition.lenBlack_def]; exact hA.2.1)
    rw [hU, Finset.card_union_of_disjoint hdisj]
  have hbg : #{p : ThreeColoredPartition n |
        ¬ p.hasRed ∧ 0 < p.black.parts.card ∧ isGordonB r r p.green ∧ 0 < p.green.parts.card} =
      #{p : ThreeColoredPartition n |
        ¬ p.hasBlack ∧ 0 < p.red.parts.card ∧
          isGordonB r r p.green ∧ 0 < p.green.parts.card} := by
    rw [card_blackGreen_split (fun b ↦ 0 < b.parts.card)
        (fun g ↦ isGordonB r r g ∧ 0 < g.parts.card),
      card_redGreen_split (fun r' ↦ 0 < r'.parts.card)
        (fun g ↦ isGordonB r r g ∧ 0 < g.parts.card)]
  rw [hcard2, hbg, ← two_mul, Nat.cast_mul, Nat.cast_ofNat]

/-! ### 3. Type 3a generating series (`\ref{3i}`) -/

private theorem type3a_smallestBlack_ge_two {n : ℕ} {p : ThreeColoredPartition n}
    (h3a : isType3a p) : 2 ≤ p.smallestBlack := by
  rw [isType3a_iff, ThreeColoredPartition.hasRed_iff] at h3a
  omega

private theorem type3a_smallestBlack_le {n : ℕ} {p : ThreeColoredPartition n}
    (h3a : isType3a p) : p.smallestBlack ≤ n := by
  rw [isType3a_iff] at h3a
  have hpos := ThreeColoredPartition.smallestBlack_pos_of_hasBlack h3a.1
  have hmem : p.smallestBlack ∈ p.black.parts := by
    rw [← mem_ascParts_iff, ThreeColoredPartition.smallestBlack_def]
    cases h : ascParts p.black with
    | nil =>
      have hl := congrArg List.length h
      rw [length_ascParts, List.length_nil] at hl
      have hb := h3a.1
      rw [ThreeColoredPartition.hasBlack_iff, ThreeColoredPartition.lenBlack_def] at hb
      omega
    | cons a as => simp only [List.headD_cons]; exact List.mem_cons_self
  have hle := (Multiset.le_sum_of_mem hmem).trans_eq p.black.parts_sum
  have hs := p.sum_eq
  omega

private theorem card_type3a_eq_sum (n : ℕ) :
    #{p : ThreeColoredPartition n | isType3a p} =
      ∑ k ∈ Finset.Ico 2 (n + 1),
        ∑ ab ∈ Finset.antidiagonal n,
          smallestPartCount k ab.1 *
            (if ab.2 = 0 then 0 else #{q : ab.2.Partition | q.parts.card ≤ k - 1}) := by
  classical
  have hmaps : ∀ p ∈ (Finset.univ.filter fun p : ThreeColoredPartition n ↦ isType3a p),
      p.smallestBlack ∈ Finset.Ico 2 (n + 1) := fun p hp ↦
    Finset.mem_Ico.mpr ⟨type3a_smallestBlack_ge_two (Finset.mem_filter.mp hp).2,
      Nat.lt_succ_of_le (type3a_smallestBlack_le (Finset.mem_filter.mp hp).2)⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk
  have hrew : #({a ∈ Finset.univ.filter fun p : ThreeColoredPartition n ↦ isType3a p |
        a.smallestBlack = k}) =
      #{p : ThreeColoredPartition n | ¬ p.hasGreen ∧
        ((ascParts p.black).headD 0 = k) ∧
        (0 < p.red.parts.card ∧ p.red.parts.card ≤ k - 1)} := by
    congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isType3a_iff,
      ThreeColoredPartition.hasBlack_iff, ThreeColoredPartition.hasRed_iff,
      ThreeColoredPartition.lenBlack_def, ThreeColoredPartition.lenRed_def,
      ThreeColoredPartition.smallestBlack_def]
    constructor
    · rintro ⟨⟨_, hr, hg, hle⟩, hhead⟩
      exact ⟨hg, hhead, hr, hhead ▸ hle⟩
    · rintro ⟨hg, hhead, hr, hle⟩
      refine ⟨⟨?_, hr, hg, hhead ▸ hle⟩, hhead⟩
      cases h : ascParts p.black with
      | nil => simp [h] at hhead; omega
      | cons a as => rw [← length_ascParts, h]; simp
  rw [hrew, card_blackRed_split (fun b ↦ (ascParts b).headD 0 = k)
    (fun r' ↦ 0 < r'.parts.card ∧ r'.parts.card ≤ k - 1)]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [smallestPartCount_def]
  congr 1
  rcases Nat.eq_zero_or_pos ab.2 with h0 | hpos
  · simp only [h0, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r' _ h
    have hsum := r'.parts_sum
    have hne : r'.parts ≠ 0 := fun hparts ↦ by
      have hc : r'.parts.card = 0 := by rw [hparts, Multiset.card_zero]
      omega
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
    have hle := (r'.parts_pos hx).trans_le (Multiset.le_sum_of_mem hx)
    omega
  · simp only [hpos.ne', ↓reduceIte]
    congr 1; ext r'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro _
    by_contra! h0
    have hc0 : r'.parts.card = 0 := by omega
    have hs := r'.parts_sum
    rw [Multiset.card_eq_zero.mp hc0, Multiset.sum_zero] at hs
    omega

/-- Finite-cutoff congruence for Type 3a (`\ref{3i}`) over any commutative ring `R`:
for every $N > n + 2$, $X^{n+1}$ divides the finite sum over $2 \le k < N$ minus $S_{3,a}$. -/
theorem X_pow_dvd_sum_range_type3a_sub (R : Type*) [CommRing R] {n N : ℕ} (hN : n + 2 < N) :
    (PowerSeries.X : R⟦X⟧) ^ (n + 1) ∣
      (∑ k ∈ Finset.Ico 2 N,
          ((PowerSeries.X : R⟦X⟧) ^ k * (H_series R * qPoch_series R (k - 1))) *
            P_le_series R (k - 1)) - S3a_series R := by
  have hterm : ∀ k : ℕ, 2 ≤ k →
      ((PowerSeries.X : R⟦X⟧) ^ k * (H_series R * qPoch_series R (k - 1))) *
        P_le_series R (k - 1) =
      H_series R *
        ((PowerSeries.X : R⟦X⟧) ^ k - (PowerSeries.X : R⟦X⟧) ^ k * qPoch_series R (k - 1)) :=
    fun k hk ↦ by
      rw [P_le_series_def, ← invQPochSeries_def]
      calc ((PowerSeries.X : R⟦X⟧) ^ k * (H_series R * qPoch_series R (k - 1))) *
            (invQPochSeries R (k - 1) - 1)
          = H_series R * (PowerSeries.X ^ k * (qPoch_series R (k - 1) * invQPochSeries R (k - 1)) -
              PowerSeries.X ^ k * qPoch_series R (k - 1)) := by ring
        _ = H_series R * (PowerSeries.X ^ k - PowerSeries.X ^ k * qPoch_series R (k - 1)) := by
            rw [qPoch_series_mul_invQPochSeries, mul_one]
  have hsum_eq : (∑ k ∈ Finset.Ico 2 N,
        ((PowerSeries.X : R⟦X⟧) ^ k * (H_series R * qPoch_series R (k - 1))) *
          P_le_series R (k - 1)) =
      H_series R * (∑ k ∈ Finset.Ico 2 N, (PowerSeries.X : R⟦X⟧) ^ k) -
        H_series R *
          (∑ k ∈ Finset.Ico 2 N, (PowerSeries.X : R⟦X⟧) ^ k * qPoch_series R (k - 1)) := by
    rw [Finset.sum_congr rfl fun k hk ↦ hterm k (Finset.mem_Ico.mp hk).1,
      ← Finset.mul_sum, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
  have hgeom : (∑ k ∈ Finset.Ico 2 N, (PowerSeries.X : R⟦X⟧) ^ k) * (1 - PowerSeries.X) =
      (PowerSeries.X : R⟦X⟧) ^ 2 - PowerSeries.X ^ N := by
    have hsplit : Finset.Ico 2 N = (Finset.range (N - 2)).image (· + 2) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]; constructor
      · intro ⟨h2, hk⟩; exact ⟨k - 2, by omega, by omega⟩
      · rintro ⟨m, hm, rfl⟩; omega
    rw [hsplit, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
    have hp : (∑ m ∈ Finset.range (N - 2), (PowerSeries.X : R⟦X⟧) ^ (m + 2)) =
        (PowerSeries.X : R⟦X⟧) ^ 2 * ∑ m ∈ Finset.range (N - 2), PowerSeries.X ^ m := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by rw [← pow_add, add_comm]
    rw [hp, mul_assoc, geom_sum_mul_neg]
    have hpow : (PowerSeries.X : R⟦X⟧) ^ 2 * (PowerSeries.X ^ (N - 2)) = PowerSeries.X ^ N := by
      rw [← pow_add]; congr 1; omega
    rw [mul_sub, mul_one, hpow]
  have hgeom_inv : (∑ k ∈ Finset.Ico 2 N, (PowerSeries.X : R⟦X⟧) ^ k) =
      ((PowerSeries.X : R⟦X⟧) ^ 2 - PowerSeries.X ^ N) *
        (((qPoch_unit R 1)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
    have hq1 : qPoch_series R 1 = 1 - PowerSeries.X := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, qPoch_series_succ, qPoch_series_zero, one_mul, pow_one]
    calc (∑ k ∈ Finset.Ico 2 N, (PowerSeries.X : R⟦X⟧) ^ k)
        = (∑ k ∈ Finset.Ico 2 N, (PowerSeries.X : R⟦X⟧) ^ k) *
            ((1 - PowerSeries.X) * (((qPoch_unit R 1)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) := by
          rw [← hq1, ← coe_qPoch_unit, Units.mul_inv, mul_one]
      _ = ((PowerSeries.X : R⟦X⟧) ^ 2 - PowerSeries.X ^ N) *
            (((qPoch_unit R 1)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
          rw [← mul_assoc, hgeom]
  have hH_sum : (∑ k ∈ Finset.Ico 2 N, (PowerSeries.X : R⟦X⟧) ^ k * qPoch_series R (k - 1)) =
      (∑ k ∈ Finset.range (N - 2),
        (PowerSeries.X : R⟦X⟧) ^ (2 + k) * qPoch_series R (2 + k - 1)) := by
    refine Finset.sum_nbij' (· - 2) (· + 2) ?_ ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
    · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Ico]; omega
    · intro k hk; rw [Finset.mem_Ico] at hk; omega
    · intro m _; omega
    · intro k hk; rw [Finset.mem_Ico] at hk; rw [show 2 + (k - 2) = k by omega]
  have hS3a_eq : S3a_series R =
      H_series R * ((PowerSeries.X : R⟦X⟧) ^ 2 * (((qPoch_unit R 1)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) -
        H_series R * (qPoch_series R 1 - (((isUnit_H_series R).unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) := by
    have hq1 : qPoch_series R 1 = 1 - PowerSeries.X := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, qPoch_series_succ, qPoch_series_zero, one_mul, pow_one]
    have hX2 : (PowerSeries.X : R⟦X⟧) ^ 2 - (1 - PowerSeries.X) ^ 2 = 2 * PowerSeries.X - 1 := by
      ring
    rw [S3a_series_def, hq1, ← hX2]
    have hinv1 : (1 - (PowerSeries.X : R⟦X⟧)) * (((qPoch_unit R 1)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) = 1 := by
      rw [← hq1, ← coe_qPoch_unit, Units.mul_inv]
    calc H_series R * (((PowerSeries.X : R⟦X⟧) ^ 2 - (1 - PowerSeries.X) ^ 2) *
              (((qPoch_unit R 1)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) + 1
        = H_series R * ((PowerSeries.X : R⟦X⟧) ^ 2 * (((qPoch_unit R 1)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) -
            H_series R * ((1 - PowerSeries.X) *
              ((1 - PowerSeries.X) * (((qPoch_unit R 1)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧))) +
            H_series R * (((isUnit_H_series R).unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
          rw [H_series_mul_inv_H_series]; ring
      _ = _ := by rw [hinv1, mul_one]; ring
  rw [hsum_eq, hgeom_inv, hH_sum, hS3a_eq]
  have hdiff : (H_series R * (((PowerSeries.X : R⟦X⟧) ^ 2 - PowerSeries.X ^ N) *
          (((qPoch_unit R 1)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) -
        H_series R * ∑ k ∈ Finset.range (N - 2),
          (PowerSeries.X : R⟦X⟧) ^ (2 + k) * qPoch_series R (2 + k - 1)) -
      (H_series R * ((PowerSeries.X : R⟦X⟧) ^ 2 * (((qPoch_unit R 1)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) -
        H_series R * (qPoch_series R 1 - (((isUnit_H_series R).unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧))) =
      -(H_series R * (PowerSeries.X ^ N * (((qPoch_unit R 1)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧))) -
        H_series R * ((∑ k ∈ Finset.range (N - 2),
            (PowerSeries.X : R⟦X⟧) ^ (2 + k) * qPoch_series R (2 + k - 1)) -
          (qPoch_series R (2 - 1) - (((isUnit_H_series R).unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧))) := by
    rw [show 2 - 1 = 1 from rfl]; ring
  rw [hdiff]
  refine dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
    (pow_dvd_pow (PowerSeries.X : R⟦X⟧) (by omega : n + 1 ≤ N)) _) _)) ?_
  exact dvd_mul_of_dvd_right (X_pow_dvd_sum_range_qPoch_sub R (m := 2) (by omega) (by omega)) _

/-- **Equation `(\ref{3i})`**: for any commutative ring `R`, the generating series of Type 3a
partitions in $\mathcal{F}_r(n)$ equals $S_{3,a} = \mathbf{H}\frac{2q - 1}{1 - q} + 1$. -/
theorem type3a_genFun (R : Type*) [CommRing R] :
    PowerSeries.mk (fun n ↦ (#{p : ThreeColoredPartition n | isType3a p} : R)) =
      S3a_series R := by
  ext n
  rw [PowerSeries.coeff_mk, card_type3a_eq_sum]
  have hcut := X_pow_dvd_sum_range_type3a_sub R (n := n) (N := n + 3) (by omega)
  rw [← coeff_eq_of_X_pow_dvd_sub hcut (Nat.lt_succ_self n), map_sum, Nat.cast_sum]
  have hIco : Finset.Ico 2 (n + 1) ⊆ Finset.Ico 2 (n + 3) :=
    Finset.Ico_subset_Ico_right (by omega)
  rw [← Finset.sum_subset hIco (fun k hk1 hk2 ↦ by
    rw [Finset.mem_Ico] at hk1 hk2
    have hkn : n + 1 ≤ k := by omega
    have hkd : (PowerSeries.X : R⟦X⟧) ^ (n + 1) ∣
        ((PowerSeries.X : R⟦X⟧) ^ k * (H_series R * qPoch_series R (k - 1))) *
          P_le_series R (k - 1) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow (PowerSeries.X : R⟦X⟧) hkn) _) _
    exact coeff_eq_zero_of_X_pow_dvd hkd (Nat.lt_succ_self n))]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk
  rw [← lemma_black R (k := k) (by omega), ← P_le_series_eq R (k - 1), PowerSeries.coeff_mul,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  simp [Nat.cast_mul]

/-- `HasSum` decomposition of `S_{3,a}` over $k \ge 2$ in any commutative topological ring `R`. -/
theorem hasSum_type3a (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun k : ℕ ↦
        if 2 ≤ k then ((PowerSeries.X : R⟦X⟧) ^ k * (H_series R * qPoch_series R (k - 1))) *
          P_le_series R (k - 1) else 0)
      (S3a_series R) := by
  refine hasSum_of_X_pow_dvd_sub _ _ fun n ↦ ⟨Finset.range (n + 3), fun s hs ↦ ?_⟩
  let N := s.sup id + 1
  have hN2 : n + 2 < N := by
    have h0 : n + 2 ∈ Finset.range (n + 3) := Finset.mem_range.mpr (by omega)
    have hle : n + 2 ≤ s.sup id := Finset.le_sup (f := id) (hs h0)
    omega
  have hsN : s ⊆ Finset.range N := fun k hk ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  let f : ℕ → R⟦X⟧ := fun k ↦
    if 2 ≤ k then ((PowerSeries.X : R⟦X⟧) ^ k * (H_series R * qPoch_series R (k - 1))) *
      P_le_series R (k - 1) else 0
  change (PowerSeries.X : R⟦X⟧) ^ (n + 1) ∣ (∑ k ∈ s, f k) - S3a_series R
  have hdiff : (∑ k ∈ s, f k) - S3a_series R =
      ((∑ k ∈ Finset.range N, f k) - S3a_series R) - ∑ k ∈ Finset.range N \ s, f k := by
    rw [← Finset.sum_sdiff hsN]; ring
  rw [hdiff]
  refine dvd_sub ?_ (Finset.dvd_sum fun k hk ↦ ?_)
  · have hsum : (∑ k ∈ Finset.range N, f k) =
        ∑ k ∈ Finset.Ico 2 N,
          ((PowerSeries.X : R⟦X⟧) ^ k * (H_series R * qPoch_series R (k - 1))) *
            P_le_series R (k - 1) := by
      dsimp only [f]
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext k; simp; omega) fun _ _ ↦ rfl
    rw [hsum]
    exact X_pow_dvd_sum_range_type3a_sub R hN2
  · have hk_not : k ∉ Finset.range (n + 3) := fun hmem ↦ (Finset.mem_sdiff.mp hk).2 (hs hmem)
    rw [Finset.mem_range, not_lt] at hk_not
    dsimp only [f]
    split_ifs with hk2
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (pow_dvd_pow (PowerSeries.X : R⟦X⟧) (by omega : n + 1 ≤ k)) _) _
    · simp

/-! ### 4. Type 3b and Type 3 generating series (`\ref{3.b}`, `\ref{S3}`) -/

private theorem type3b_parts_bounds {r n : ℕ} {p : ThreeColoredPartition n}
    (h3b : isType3b r p) :
    1 ≤ p.smallestBlack ∧ p.smallestBlack ≤ n ∧
      1 ≤ p.kthSmallestRed p.smallestBlack ∧
      p.kthSmallestRed p.smallestBlack ≤ n ∧
      r - p.smallestBlack ≤ p.kthSmallestRed p.smallestBlack := by
  rw [isType3b_iff] at h3b
  rcases h3b with ⟨hb, _, _, hlen, hrsum⟩
  have hkpos := ThreeColoredPartition.smallestBlack_pos_of_hasBlack hb
  have hikpos := ThreeColoredPartition.kthSmallestRed_pos_of_le hkpos hlen
  have hmem_b : p.smallestBlack ∈ p.black.parts := by
    rw [← mem_ascParts_iff, ThreeColoredPartition.smallestBlack_def]
    cases h : ascParts p.black with
    | nil =>
      have hl := congrArg List.length h
      rw [length_ascParts, List.length_nil] at hl
      rw [ThreeColoredPartition.hasBlack_iff, ThreeColoredPartition.lenBlack_def] at hb
      omega
    | cons a as => simp only [List.headD_cons]; exact List.mem_cons_self
  have hmem_r : p.kthSmallestRed p.smallestBlack ∈ p.red.parts := by
    rw [← mem_ascParts_iff, ThreeColoredPartition.kthSmallestRed_def]
    have hlt : p.smallestBlack - 1 < (ascParts p.red).length := by
      rw [length_ascParts]; rw [ThreeColoredPartition.lenRed_def] at hlen; omega
    rw [List.getD_eq_getElem _ _ hlt]
    exact List.getElem_mem hlt
  have hble := (Multiset.le_sum_of_mem hmem_b).trans_eq p.black.parts_sum
  have hrle := (Multiset.le_sum_of_mem hmem_r).trans_eq p.red.parts_sum
  have hs := p.sum_eq
  exact ⟨hkpos, by omega, hikpos, by omega, by omega⟩

private theorem card_type3b_eq_sum (r n : ℕ) :
    #{p : ThreeColoredPartition n | isType3b r p} =
      ∑ k ∈ Finset.Ico 1 (n + 1),
        ∑ ik ∈ Finset.Ico (max 1 (r - k)) (n + 1),
          ∑ ab ∈ Finset.antidiagonal n,
            smallestPartCount k ab.1 * kthSmallestPartCount k ik ab.2 := by
  classical
  have hmaps : ∀ p ∈ (Finset.univ.filter fun p : ThreeColoredPartition n ↦ isType3b r p),
      (⟨p.smallestBlack, p.kthSmallestRed p.smallestBlack⟩ : Σ _ : ℕ, ℕ) ∈
        (Finset.Ico 1 (n + 1)).sigma (fun k ↦ Finset.Ico (max 1 (r - k)) (n + 1)) := by
    intro p hp
    have hb := type3b_parts_bounds (Finset.mem_filter.mp hp).2
    simp only [Finset.mem_sigma, Finset.mem_Ico]
    exact ⟨⟨hb.1, by omega⟩, ⟨max_le hb.2.2.1 hb.2.2.2.2, by omega⟩⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun ik hik ↦ ?_
  rw [Finset.mem_Ico] at hk hik
  have hrew : #({a ∈ Finset.univ.filter fun p : ThreeColoredPartition n ↦ isType3b r p |
        (⟨a.smallestBlack, a.kthSmallestRed a.smallestBlack⟩ : Σ _ : ℕ, ℕ) = ⟨k, ik⟩}) =
      #{p : ThreeColoredPartition n | ¬ p.hasGreen ∧
        ((ascParts p.black).headD 0 = k) ∧
        (k ≤ p.red.parts.card ∧ (ascParts p.red).getD (k - 1) 0 = ik)} := by
    congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sigma.mk.inj_iff, isType3b_iff,
      ThreeColoredPartition.hasBlack_iff, ThreeColoredPartition.hasRed_iff,
      ThreeColoredPartition.lenBlack_def, ThreeColoredPartition.lenRed_def,
      ThreeColoredPartition.smallestBlack_def, ThreeColoredPartition.kthSmallestRed_def]
    constructor
    · rintro ⟨⟨_, _, hg, hlen, _⟩, rfl, hik_eq⟩
      exact ⟨hg, rfl, hlen, eq_of_heq hik_eq⟩
    · rintro ⟨hg, hhead, hlen, hik_eq⟩
      refine ⟨⟨?_, ?_, hg, hhead ▸ hlen, ?_⟩, hhead, by rw [hhead]; exact heq_of_eq hik_eq⟩
      · cases h : ascParts p.black with
        | nil => simp [h] at hhead; omega
        | cons a as => rw [← length_ascParts, h]; simp
      · omega
      · rw [hhead, hik_eq]
        have : r - k ≤ ik := (le_max_right 1 (r - k)).trans hik.1
        omega
  rw [hrew, card_blackRed_split (fun b ↦ (ascParts b).headD 0 = k)
    (fun r' ↦ k ≤ r'.parts.card ∧ (ascParts r').getD (k - 1) 0 = ik)]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [smallestPartCount_def, kthSmallestPartCount_def]

/-- Individual `(k, i_k)` term in Equation `(\ref{3.b})` for Type 3b partitions:
$\mathbf{H}^2 q^{2k + i_k - 1} (q)_{k + i_k - 2}$. -/
noncomputable def type3bTerm (R : Type*) [CommRing R] (k ik : ℕ) : R⟦X⟧ :=
  H_series R ^ 2 * ((PowerSeries.X : R⟦X⟧) ^ (2 * k + ik - 1) * qPoch_series R (k + ik - 2))

theorem type3bTerm_def (R : Type*) [CommRing R] (k ik : ℕ) :
    type3bTerm R k ik =
      H_series R ^ 2 * ((PowerSeries.X : R⟦X⟧) ^ (2 * k + ik - 1) * qPoch_series R (k + ik - 2)) :=
  rfl

theorem type3bTerm_eq_black_mul_red (R : Type*) [CommRing R] {k ik : ℕ} (hk : 1 ≤ k)
    (hik : 1 ≤ ik) :
    type3bTerm R k ik =
      ((PowerSeries.X : R⟦X⟧) ^ k * (H_series R * qPoch_series R (k - 1))) *
        (H_series R * ((PowerSeries.X : R⟦X⟧) ^ (k + ik - 1) *
          qPoch_series R (k + ik - 2) * invQPochSeries R (k - 1))) := by
  rw [type3bTerm]
  have hexp : k + (k + ik - 1) = 2 * k + ik - 1 := by omega
  calc H_series R ^ 2 * ((PowerSeries.X : R⟦X⟧) ^ (2 * k + ik - 1) * qPoch_series R (k + ik - 2))
      = H_series R ^ 2 * ((PowerSeries.X : R⟦X⟧) ^ k * PowerSeries.X ^ (k + ik - 1) *
          qPoch_series R (k + ik - 2) * (qPoch_series R (k - 1) * invQPochSeries R (k - 1))) := by
        rw [qPoch_series_mul_invQPochSeries, mul_one, ← pow_add, hexp]
    _ = _ := by ring

/-- Finite-cutoff congruence for Type 3b (`\ref{3.b}`) over any commutative ring `R`:
for $r \ge 2$ and $N > \max(n + 2, n + r)$, $X^{n+1}$ divides the truncated double sum of
`type3bTerm R k ik` ($1 \le k < N$, $\max 1 (r - k) \le i_k < N$) minus `S3b_series R r`. -/
theorem X_pow_dvd_sum_range_type3b_sub (R : Type*) [CommRing R] {r : ℕ} (hr : 2 ≤ r)
    {n N : ℕ} (hN : n + 2 < N) (hNr : n + r < N) :
    (PowerSeries.X : R⟦X⟧) ^ (n + 1) ∣
      (∑ k ∈ Finset.Ico 1 N, ∑ ik ∈ Finset.Ico (max 1 (r - k)) N, type3bTerm R k ik) -
        S3b_series R r := by
  let invH : R⟦X⟧ := (((isUnit_H_series R).unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)
  let invQ1 : R⟦X⟧ := (((qPoch_unit R 1)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)
  have hinvQ1 : (1 - (PowerSeries.X : R⟦X⟧)) * invQ1 = 1 := by
    have hq1 : qPoch_series R 1 = 1 - PowerSeries.X := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, qPoch_series_succ, qPoch_series_zero, one_mul, pow_one]
    rw [← hq1, ← coe_qPoch_unit]; exact (qPoch_unit R 1).mul_inv
  have hsplit_k : Finset.Ico 1 N = Finset.Ico 1 r ∪ Finset.Ico r N := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj_k : Disjoint (Finset.Ico 1 r) (Finset.Ico r N) :=
    Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      rw [Finset.mem_Ico] at h1 h2; omega
  have hS1 : (∑ k ∈ Finset.Ico 1 r, ∑ ik ∈ Finset.Ico (max 1 (r - k)) N, type3bTerm R k ik) =
      H_series R ^ 2 * ∑ k ∈ Finset.Ico 1 r, (PowerSeries.X : R⟦X⟧) ^ k *
        ∑ t ∈ Finset.range (N - (r - k)),
          (PowerSeries.X : R⟦X⟧) ^ ((r - 1) + t) * qPoch_series R ((r - 1) + t - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    have hmax : max 1 (r - k) = r - k := by omega
    rw [hmax, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_nbij' (· - (r - k)) (· + (r - k)) ?_ ?_ ?_ ?_ ?_
    · intro ik hik; rw [Finset.mem_Ico] at hik; rw [Finset.mem_range]; omega
    · intro t ht; rw [Finset.mem_range] at ht; rw [Finset.mem_Ico]; omega
    · intro ik hik; rw [Finset.mem_Ico] at hik; omega
    · intro t _; omega
    · intro ik hik
      rw [Finset.mem_Ico] at hik
      rw [type3bTerm]
      have he1 : (r - 1) + (ik - (r - k)) = k + ik - 1 := by omega
      have he2 : k + (k + ik - 1) = 2 * k + ik - 1 := by omega
      have he3 : (r - 1) + (ik - (r - k)) - 1 = k + ik - 2 := by omega
      rw [he3, he1, ← mul_assoc ((PowerSeries.X : R⟦X⟧) ^ k), ← pow_add, he2]
  have hS2 : (∑ k ∈ Finset.Ico r N, ∑ ik ∈ Finset.Ico (max 1 (r - k)) N, type3bTerm R k ik) =
      H_series R ^ 2 * ∑ k ∈ Finset.Ico r N, (PowerSeries.X : R⟦X⟧) ^ k *
        ∑ t ∈ Finset.range (N - 1),
          (PowerSeries.X : R⟦X⟧) ^ (k + t) * qPoch_series R (k + t - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    have hmax : max 1 (r - k) = 1 := by omega
    rw [hmax, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ ?_
    · intro ik hik; rw [Finset.mem_Ico] at hik; rw [Finset.mem_range]; omega
    · intro t ht; rw [Finset.mem_range] at ht; rw [Finset.mem_Ico]; omega
    · intro ik hik; rw [Finset.mem_Ico] at hik; omega
    · intro t _; omega
    · intro ik hik
      rw [Finset.mem_Ico] at hik
      rw [type3bTerm]
      have he1 : k + (ik - 1) = k + ik - 1 := by omega
      have he2 : k + (k + ik - 1) = 2 * k + ik - 1 := by omega
      have he3 : k + (ik - 1) - 1 = k + ik - 2 := by omega
      rw [he3, he1, ← mul_assoc ((PowerSeries.X : R⟦X⟧) ^ k), ← pow_add, he2]
  let E1 : R⟦X⟧ := ∑ k ∈ Finset.Ico 1 r, (PowerSeries.X : R⟦X⟧) ^ k *
    ((∑ t ∈ Finset.range (N - (r - k)),
        (PowerSeries.X : R⟦X⟧) ^ ((r - 1) + t) * qPoch_series R ((r - 1) + t - 1)) -
      (qPoch_series R (r - 2) - invH))
  let E2 : R⟦X⟧ := ∑ k ∈ Finset.Ico r N, (PowerSeries.X : R⟦X⟧) ^ k *
    ((∑ t ∈ Finset.range (N - 1),
        (PowerSeries.X : R⟦X⟧) ^ (k + t) * qPoch_series R (k + t - 1)) -
      (qPoch_series R (k - 1) - invH))
  have hE1_dvd : (PowerSeries.X : R⟦X⟧) ^ (n + 1) ∣ E1 := by
    refine Finset.dvd_sum fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    by_cases hkn : n + 1 ≤ k
    · exact dvd_mul_of_dvd_left (pow_dvd_pow (PowerSeries.X : R⟦X⟧) hkn) _
    · have hE1_sub : (PowerSeries.X : R⟦X⟧) ^ (n - k + 1) ∣
          ((∑ t ∈ Finset.range (N - (r - k)),
              (PowerSeries.X : R⟦X⟧) ^ ((r - 1) + t) * qPoch_series R ((r - 1) + t - 1)) -
            (qPoch_series R (r - 2) - invH)) := by
        have hsub := X_pow_dvd_sum_range_qPoch_sub R (m := r - 1) (by omega)
          (n := n - k) (N := N - (r - k)) (by omega)
        rwa [show (r - 1) - 1 = r - 2 by omega] at hsub
      have hmul := mul_dvd_mul (dvd_refl ((PowerSeries.X : R⟦X⟧) ^ k)) hE1_sub
      rw [← pow_add] at hmul
      exact (pow_dvd_pow (PowerSeries.X : R⟦X⟧) (by omega : n + 1 ≤ k + (n - k + 1))).trans hmul
  have hE2_dvd : (PowerSeries.X : R⟦X⟧) ^ (n + 1) ∣ E2 := by
    refine Finset.dvd_sum fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    by_cases hkn : n + 1 ≤ k
    · exact dvd_mul_of_dvd_left (pow_dvd_pow (PowerSeries.X : R⟦X⟧) hkn) _
    · have hNk : n - k < N - 1 := by omega
      have hsub := X_pow_dvd_sum_range_qPoch_sub R (m := k) (by omega) hNk
      have hmul := mul_dvd_mul (dvd_refl ((PowerSeries.X : R⟦X⟧) ^ k)) hsub
      rw [← pow_add] at hmul
      exact (pow_dvd_pow (PowerSeries.X : R⟦X⟧) (by omega : n + 1 ≤ k + (n - k + 1))).trans hmul
  have hgeom1 : (∑ k ∈ Finset.Ico 1 r, (PowerSeries.X : R⟦X⟧) ^ k) =
      (PowerSeries.X : R⟦X⟧) * (1 - PowerSeries.X ^ (r - 1)) * invQ1 := by
    have hsplit : Finset.Ico 1 r = (Finset.range (r - 1)).image (· + 1) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]; constructor
      · intro ⟨h1, hk⟩; exact ⟨k - 1, by omega, by omega⟩
      · rintro ⟨m, hm, rfl⟩; omega
    rw [hsplit, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
    have hp : (∑ m ∈ Finset.range (r - 1), (PowerSeries.X : R⟦X⟧) ^ (m + 1)) =
        (PowerSeries.X : R⟦X⟧) * ∑ m ∈ Finset.range (r - 1), PowerSeries.X ^ m := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by rw [pow_succ']
    rw [hp]
    calc ((PowerSeries.X : R⟦X⟧) * ∑ m ∈ Finset.range (r - 1), PowerSeries.X ^ m)
        = (PowerSeries.X : R⟦X⟧) * ((∑ m ∈ Finset.range (r - 1), PowerSeries.X ^ m) *
            (1 - PowerSeries.X)) * invQ1 := by
          rw [mul_assoc (PowerSeries.X : R⟦X⟧), mul_assoc, hinvQ1, mul_one]
      _ = (PowerSeries.X : R⟦X⟧) * (1 - PowerSeries.X ^ (r - 1)) * invQ1 := by
          rw [geom_sum_mul_neg]
  have hgeomr : (∑ k ∈ Finset.Ico r N, (PowerSeries.X : R⟦X⟧) ^ k) =
      ((PowerSeries.X : R⟦X⟧) ^ r - PowerSeries.X ^ N) * invQ1 := by
    have hsplit : Finset.Ico r N = (Finset.range (N - r)).image (· + r) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]; constructor
      · intro ⟨hrk, hk⟩; exact ⟨k - r, by omega, by omega⟩
      · rintro ⟨m, hm, rfl⟩; omega
    rw [hsplit, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
    have hp : (∑ m ∈ Finset.range (N - r), (PowerSeries.X : R⟦X⟧) ^ (m + r)) =
        (PowerSeries.X : R⟦X⟧) ^ r * ∑ m ∈ Finset.range (N - r), PowerSeries.X ^ m := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by rw [← pow_add, add_comm]
    rw [hp]
    have hpow : (PowerSeries.X : R⟦X⟧) ^ r * (PowerSeries.X ^ (N - r)) = PowerSeries.X ^ N := by
      rw [← pow_add]; congr 1; omega
    calc ((PowerSeries.X : R⟦X⟧) ^ r * ∑ m ∈ Finset.range (N - r), PowerSeries.X ^ m)
        = (PowerSeries.X : R⟦X⟧) ^ r * ((∑ m ∈ Finset.range (N - r), PowerSeries.X ^ m) *
            (1 - PowerSeries.X)) * invQ1 := by
          rw [mul_assoc ((PowerSeries.X : R⟦X⟧) ^ r), mul_assoc, hinvQ1, mul_one]
      _ = ((PowerSeries.X : R⟦X⟧) ^ r - PowerSeries.X ^ N) * invQ1 := by
          rw [geom_sum_mul_neg, mul_sub, mul_one, hpow]
  have hHr : (∑ k ∈ Finset.Ico r N, (PowerSeries.X : R⟦X⟧) ^ k * qPoch_series R (k - 1)) =
      ∑ t ∈ Finset.range (N - r),
        (PowerSeries.X : R⟦X⟧) ^ (r + t) * qPoch_series R (r + t - 1) := by
    refine Finset.sum_nbij' (· - r) (· + r) ?_ ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
    · intro t ht; rw [Finset.mem_range] at ht; rw [Finset.mem_Ico]; omega
    · intro k hk; rw [Finset.mem_Ico] at hk; omega
    · intro t _; omega
    · intro k hk; rw [Finset.mem_Ico] at hk; rw [show r + (k - r) = k by omega]
  let E3 : R⟦X⟧ := (∑ k ∈ Finset.Ico r N, (PowerSeries.X : R⟦X⟧) ^ k * qPoch_series R (k - 1)) -
    (qPoch_series R (r - 1) - invH)
  have hE3_dvd : (PowerSeries.X : R⟦X⟧) ^ (n + 1) ∣ E3 := by
    dsimp only [E3]; rw [hHr]
    exact X_pow_dvd_sum_range_qPoch_sub R (m := r) (by omega) (n := n) (N := N - r) (by omega)
  have hmain : (∑ k ∈ Finset.Ico 1 N, ∑ ik ∈ Finset.Ico (max 1 (r - k)) N, type3bTerm R k ik) -
      S3b_series R r =
      H_series R ^ 2 * (E1 + E2 + E3 + PowerSeries.X ^ N * invQ1 * invH) := by
    have hq_succ : qPoch_series R (r - 1) =
        qPoch_series R (r - 2) * (1 - (PowerSeries.X : R⟦X⟧) ^ (r - 1)) := by
      have hr2 : (r - 2) + 1 = r - 1 := by omega
      conv_lhs => rw [← hr2, qPoch_series_succ, hr2]
    have hS1_eq : (∑ k ∈ Finset.Ico 1 r,
          ∑ ik ∈ Finset.Ico (max 1 (r - k)) N, type3bTerm R k ik) =
        H_series R ^ 2 * ((qPoch_series R (r - 2) - invH) *
          ((PowerSeries.X : R⟦X⟧) * (1 - PowerSeries.X ^ (r - 1)) * invQ1) + E1) := by
      rw [hS1]; congr 1
      have hre : (∑ k ∈ Finset.Ico 1 r, (PowerSeries.X : R⟦X⟧) ^ k *
            ∑ t ∈ Finset.range (N - (r - k)),
              (PowerSeries.X : R⟦X⟧) ^ ((r - 1) + t) * qPoch_series R ((r - 1) + t - 1)) - E1 =
          (qPoch_series R (r - 2) - invH) * ∑ k ∈ Finset.Ico 1 r, (PowerSeries.X : R⟦X⟧) ^ k := by
        dsimp only [E1]
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      rw [← hgeom1]
      linear_combination hre
    have hS2_eq : (∑ k ∈ Finset.Ico r N,
          ∑ ik ∈ Finset.Ico (max 1 (r - k)) N, type3bTerm R k ik) =
        H_series R ^ 2 *
          ((qPoch_series R (r - 1) - invH + E3) -
            invH * (((PowerSeries.X : R⟦X⟧) ^ r - PowerSeries.X ^ N) * invQ1) + E2) := by
      rw [hS2]; congr 1
      have hre : (∑ k ∈ Finset.Ico r N, (PowerSeries.X : R⟦X⟧) ^ k *
            ∑ t ∈ Finset.range (N - 1),
              (PowerSeries.X : R⟦X⟧) ^ (k + t) * qPoch_series R (k + t - 1)) - E2 =
          (∑ k ∈ Finset.Ico r N, (PowerSeries.X : R⟦X⟧) ^ k * qPoch_series R (k - 1)) -
            invH * ∑ k ∈ Finset.Ico r N, (PowerSeries.X : R⟦X⟧) ^ k := by
        dsimp only [E2]
        rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      have he3 : (∑ k ∈ Finset.Ico r N, (PowerSeries.X : R⟦X⟧) ^ k * qPoch_series R (k - 1)) =
          qPoch_series R (r - 1) - invH + E3 := by dsimp only [E3]; ring
      rw [← hgeomr, ← he3]
      linear_combination hre
    have hcomb : (qPoch_series R (r - 2) - invH) *
          ((PowerSeries.X : R⟦X⟧) * (1 - PowerSeries.X ^ (r - 1)) * invQ1) +
        (qPoch_series R (r - 1) - invH) -
        invH * (((PowerSeries.X : R⟦X⟧) ^ r - PowerSeries.X ^ N) * invQ1) =
        qPoch_series R (r - 1) * invQ1 - invH * invQ1 + PowerSeries.X ^ N * invQ1 * invH := by
      have h1X : (PowerSeries.X : R⟦X⟧) * invQ1 = invQ1 - 1 := by
        linear_combination -hinvQ1
      have hX_split : (PowerSeries.X : R⟦X⟧) * (1 - PowerSeries.X ^ (r - 1)) * invQ1 +
          (1 - PowerSeries.X ^ (r - 1)) = (1 - PowerSeries.X ^ (r - 1)) * invQ1 := by
        linear_combination (1 - (PowerSeries.X : R⟦X⟧) ^ (r - 1)) * h1X
      have h_invH_coef : -(invH * ((PowerSeries.X : R⟦X⟧) * (1 - PowerSeries.X ^ (r - 1)) *
            invQ1)) - invH - invH * ((PowerSeries.X : R⟦X⟧) ^ r * invQ1) = -(invH * invQ1) := by
        have h1 : (PowerSeries.X : R⟦X⟧) * (1 - PowerSeries.X ^ (r - 1)) + PowerSeries.X ^ r =
            PowerSeries.X := by
          have hr1 : 1 + (r - 1) = r := by omega
          calc (PowerSeries.X : R⟦X⟧) * (1 - PowerSeries.X ^ (r - 1)) + PowerSeries.X ^ r
              = PowerSeries.X - PowerSeries.X ^ 1 * PowerSeries.X ^ (r - 1) +
                  PowerSeries.X ^ r := by ring
            _ = PowerSeries.X - PowerSeries.X ^ r + PowerSeries.X ^ r := by rw [← pow_add, hr1]
            _ = PowerSeries.X := by ring
        calc -(invH * ((PowerSeries.X : R⟦X⟧) * (1 - PowerSeries.X ^ (r - 1)) * invQ1)) -
              invH - invH * ((PowerSeries.X : R⟦X⟧) ^ r * invQ1)
            = -(invH * (invQ1 * ((PowerSeries.X : R⟦X⟧) * (1 - PowerSeries.X ^ (r - 1)) +
                PowerSeries.X ^ r) + 1)) := by ring
          _ = -(invH * ((1 - PowerSeries.X) * invQ1 + invQ1 * PowerSeries.X)) := by
                rw [h1, hinvQ1]; ring
          _ = -(invH * invQ1) := by ring
      calc (qPoch_series R (r - 2) - invH) *
              ((PowerSeries.X : R⟦X⟧) * (1 - PowerSeries.X ^ (r - 1)) * invQ1) +
            (qPoch_series R (r - 1) - invH) -
            invH * (((PowerSeries.X : R⟦X⟧) ^ r - PowerSeries.X ^ N) * invQ1)
          = qPoch_series R (r - 2) *
              ((PowerSeries.X : R⟦X⟧) * (1 - PowerSeries.X ^ (r - 1)) * invQ1 +
                (1 - PowerSeries.X ^ (r - 1))) +
              (-(invH * ((PowerSeries.X : R⟦X⟧) * (1 - PowerSeries.X ^ (r - 1)) * invQ1)) -
                invH - invH * ((PowerSeries.X : R⟦X⟧) ^ r * invQ1)) +
              PowerSeries.X ^ N * invQ1 * invH := by
            rw [hq_succ]; ring
        _ = qPoch_series R (r - 2) * ((1 - PowerSeries.X ^ (r - 1)) * invQ1) +
              (-(invH * invQ1)) + PowerSeries.X ^ N * invQ1 * invH := by
            rw [hX_split, h_invH_coef]
        _ = qPoch_series R (r - 1) * invQ1 - invH * invQ1 +
              PowerSeries.X ^ N * invQ1 * invH := by
            rw [← mul_assoc (qPoch_series R (r - 2)), ← hq_succ]; ring
    have hS3b_eq : S3b_series R r =
        H_series R ^ 2 * (qPoch_series R (r - 1) * invQ1 - invH * invQ1) := by
      rw [S3b_series_def]
      change H_series R ^ 2 * (qPoch_series R (r - 1) * invQ1) - H_series R * invQ1 = _
      calc H_series R ^ 2 * (qPoch_series R (r - 1) * invQ1) - H_series R * invQ1
          = H_series R ^ 2 * (qPoch_series R (r - 1) * invQ1) -
              H_series R ^ 2 * invH * invQ1 := by
            rw [sq, mul_assoc (H_series R) (H_series R) invH,
              show H_series R * invH = 1 from H_series_mul_inv_H_series R, mul_one]
        _ = _ := by ring
    rw [hsplit_k, Finset.sum_union hdisj_k, hS1_eq, hS2_eq, hS3b_eq]
    linear_combination H_series R ^ 2 * hcomb
  rw [hmain]
  exact dvd_mul_of_dvd_right (dvd_add (dvd_add (dvd_add hE1_dvd hE2_dvd) hE3_dvd)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (pow_dvd_pow (PowerSeries.X : R⟦X⟧) (by omega : n + 1 ≤ N)) _) _)) _

/-- **Equation `(\ref{3.b})`** (generating series of Type 3b): for every commutative ring `R`
and $r \ge 2$, the generating series of Type 3b partitions in $\mathcal{F}_r(n)$ equals
$S_{3,b} = \mathbf{H}^2 \frac{(q)_{r-1}}{1 - q} - \frac{\mathbf{H}}{1 - q}$. -/
theorem type3b_genFun (R : Type*) [CommRing R] {r : ℕ} (hr : 2 ≤ r) :
    PowerSeries.mk (fun n ↦ (#{p : ThreeColoredPartition n | isType3b r p} : R)) =
      S3b_series R r := by
  ext n
  rw [PowerSeries.coeff_mk, card_type3b_eq_sum]
  let N := n + r + 3
  have hN1 : n + 2 < N := by omega
  have hNr : n + r < N := by omega
  have hcut := X_pow_dvd_sum_range_type3b_sub R hr hN1 hNr
  rw [← coeff_eq_of_X_pow_dvd_sub hcut (Nat.lt_succ_self n), map_sum, Nat.cast_sum]
  have hIco_k : Finset.Ico 1 (n + 1) ⊆ Finset.Ico 1 N := Finset.Ico_subset_Ico_right (by omega)
  rw [← Finset.sum_subset hIco_k (fun k hk1 hk2 ↦ by
    rw [Finset.mem_Ico] at hk1 hk2
    rw [map_sum]
    refine Finset.sum_eq_zero fun ik hik ↦ ?_
    rw [Finset.mem_Ico] at hik
    have hkd : (PowerSeries.X : R⟦X⟧) ^ (n + 1) ∣ type3bTerm R k ik := by
      rw [type3bTerm]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
        (pow_dvd_pow (PowerSeries.X : R⟦X⟧) (by omega : n + 1 ≤ 2 * k + ik - 1)) _) _
    exact coeff_eq_zero_of_X_pow_dvd hkd (Nat.lt_succ_self n))]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk
  rw [map_sum, Nat.cast_sum]
  have hIco_ik : Finset.Ico (max 1 (r - k)) (n + 1) ⊆ Finset.Ico (max 1 (r - k)) N :=
    Finset.Ico_subset_Ico_right (by omega)
  rw [← Finset.sum_subset hIco_ik (fun ik hik1 hik2 ↦ by
    rw [Finset.mem_Ico] at hik1 hik2
    have hkd : (PowerSeries.X : R⟦X⟧) ^ (n + 1) ∣ type3bTerm R k ik := by
      rw [type3bTerm]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
        (pow_dvd_pow (PowerSeries.X : R⟦X⟧) (by omega : n + 1 ≤ 2 * k + ik - 1)) _) _
    exact coeff_eq_zero_of_X_pow_dvd hkd (Nat.lt_succ_self n))]
  refine Finset.sum_congr rfl fun ik hik ↦ ?_
  rw [Finset.mem_Ico] at hik
  have hik1 : 1 ≤ ik := (le_max_left 1 (r - k)).trans hik.1
  rw [type3bTerm_eq_black_mul_red R hk.1 hik1, ← lemma_black R hk.1,
    ← lemma_red2 R hk.1 hik1, PowerSeries.coeff_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  simp [Nat.cast_mul]

/-- Double-sum `HasSum` representation of `S_{3,b}` (`Eq. (\ref{3.b})`) over $\mathbb{N} \times
\mathbb{N}$ in any commutative topological ring `R` for $r \ge 2$. -/
theorem hasSum_type3b (R : Type*) [CommRing R] [TopologicalSpace R] {r : ℕ} (hr : 2 ≤ r) :
    HasSum (fun p : ℕ × ℕ ↦
        if 1 ≤ p.1 ∧ max 1 (r - p.1) ≤ p.2 then type3bTerm R p.1 p.2 else 0)
      (S3b_series R r) := by
  refine hasSum_of_X_pow_dvd_sub _ _ fun n ↦ ⟨Finset.Ico 1 (n + r + 3) ×ˢ
      Finset.Ico 1 (n + r + 3), fun s hs ↦ ?_⟩
  let N := max (n + r + 3) (max (s.sup Prod.fst + 1) (s.sup Prod.snd + 1))
  have hN1 : n + 2 < N := by omega
  have hNr : n + r < N := by omega
  let S0 : Finset (ℕ × ℕ) :=
    ((Finset.Ico 1 N).sigma fun k ↦ Finset.Ico (max 1 (r - k)) N).map
      ⟨fun x ↦ (x.1, x.2), fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by cases h; rfl⟩
  let f : ℕ × ℕ → R⟦X⟧ := fun p ↦
    if 1 ≤ p.1 ∧ max 1 (r - p.1) ≤ p.2 then type3bTerm R p.1 p.2 else 0
  have hsub_s : s.filter (fun p ↦ 1 ≤ p.1 ∧ max 1 (r - p.1) ≤ p.2) ⊆ S0 := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hps, hp1, hp2⟩
    have h1 : p.1 < N := Nat.lt_of_le_of_lt (Finset.le_sup (f := Prod.fst) hps) (by omega)
    have h2 : p.2 < N := Nat.lt_of_le_of_lt (Finset.le_sup (f := Prod.snd) hps) (by omega)
    simp only [S0, Finset.mem_map, Finset.mem_sigma, Finset.mem_Ico]
    exact ⟨⟨p.1, p.2⟩, ⟨⟨hp1, h1⟩, ⟨hp2, h2⟩⟩, rfl⟩
  have hsum_s : ∑ p ∈ s, f p =
      (∑ k ∈ Finset.Ico 1 N, ∑ ik ∈ Finset.Ico (max 1 (r - k)) N, type3bTerm R k ik) -
        ∑ p ∈ S0 \ s.filter (fun p ↦ 1 ≤ p.1 ∧ max 1 (r - p.1) ≤ p.2), f p := by
    have hfilt_eq : ∑ p ∈ s, f p =
        ∑ p ∈ s.filter (fun p ↦ 1 ≤ p.1 ∧ max 1 (r - p.1) ≤ p.2), f p := by
      rw [← Finset.sum_filter_add_sum_filter_not s (fun p ↦ 1 ≤ p.1 ∧ max 1 (r - p.1) ≤ p.2)]
      have hz : ∑ p ∈ s.filter (fun p ↦ ¬ (1 ≤ p.1 ∧ max 1 (r - p.1) ≤ p.2)), f p = 0 :=
        Finset.sum_eq_zero fun p hp ↦ by
          have hnot := (Finset.mem_filter.mp hp).2
          dsimp only [f]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
      rw [hz, add_zero]
    have hS0_eq : ∑ p ∈ S0, f p =
        ∑ k ∈ Finset.Ico 1 N, ∑ ik ∈ Finset.Ico (max 1 (r - k)) N, type3bTerm R k ik := by
      rw [Finset.sum_map, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun ik hik ↦ ?_
      rw [Finset.mem_Ico] at hk hik
      dsimp only [f, Function.Embedding.coeFn_mk]
      exact ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hk.1, hik.1⟩ hnot
    rw [hfilt_eq, ← hS0_eq, ← Finset.sum_sdiff hsub_s]
    ring
  rw [hsum_s]
  have hdiff : (∑ k ∈ Finset.Ico 1 N, ∑ ik ∈ Finset.Ico (max 1 (r - k)) N, type3bTerm R k ik) -
        (∑ p ∈ S0 \ s.filter (fun p ↦ 1 ≤ p.1 ∧ max 1 (r - p.1) ≤ p.2), f p) -
        S3b_series R r =
      ((∑ k ∈ Finset.Ico 1 N, ∑ ik ∈ Finset.Ico (max 1 (r - k)) N, type3bTerm R k ik) -
        S3b_series R r) -
        ∑ p ∈ S0 \ s.filter (fun p ↦ 1 ≤ p.1 ∧ max 1 (r - p.1) ≤ p.2), f p := by ring
  rw [hdiff]
  refine dvd_sub (X_pow_dvd_sum_range_type3b_sub R hr hN1 hNr) (Finset.dvd_sum fun p hp ↦ ?_)
  rcases Finset.mem_sdiff.mp hp with ⟨hpS, hp_not⟩
  simp only [S0, Finset.mem_map, Finset.mem_sigma, Finset.mem_Ico] at hpS
  rcases hpS with ⟨⟨k, ik⟩, ⟨⟨hk1, _⟩, ⟨hik_max, _⟩⟩, rfl⟩
  have hik1 : 1 ≤ ik := (le_max_left 1 (r - k)).trans hik_max
  have hlarge : n + r + 3 ≤ k ∨ n + r + 3 ≤ ik := by
    by_contra! hlt
    apply hp_not
    refine Finset.mem_filter.mpr ⟨hs (Finset.mem_product.mpr
      ⟨Finset.mem_Ico.mpr ⟨hk1, hlt.1⟩, Finset.mem_Ico.mpr ⟨hik1, hlt.2⟩⟩), hk1, hik_max⟩
  have hkd : (PowerSeries.X : R⟦X⟧) ^ (n + 1) ∣ type3bTerm R k ik := by
    rw [type3bTerm]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (pow_dvd_pow (PowerSeries.X : R⟦X⟧) (by omega : n + 1 ≤ 2 * k + ik - 1)) _) _
  dsimp only [f]
  split_ifs
  · exact hkd
  · simp

/-- **Lemma `\ref{S3}`**: for any commutative ring `R` and $r \ge 2$, the generating series of
Type 3 partitions in $\mathcal{F}_r(n)$ equals
$S_3 = 1 - 2\mathbf{H} + \mathbf{H}^2 \frac{(q)_{r-1}}{1 - q} = S_{3,a} + S_{3,b}$. -/
theorem lemma_S3 (R : Type*) [CommRing R] {r : ℕ} (hr : 2 ≤ r) :
    PowerSeries.mk (fun n ↦ (#{p : ThreeColoredPartition n | isType3 r p} : R)) =
      S3_series R r := by
  have hadd_series : S3a_series R + S3b_series R r = S3_series R r := by
    rw [S3a_series_def, S3b_series_def, S3_series_def]
    have hq1 : qPoch_series R 1 = 1 - PowerSeries.X := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, qPoch_series_succ, qPoch_series_zero, one_mul, pow_one]
    have hinv1 : (1 - (PowerSeries.X : R⟦X⟧)) * (((qPoch_unit R 1)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) = 1 := by
      rw [← hq1, ← coe_qPoch_unit, Units.mul_inv]
    calc (H_series R * ((2 * PowerSeries.X - 1) * (((qPoch_unit R 1)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) + 1) +
          (H_series R ^ 2 * (qPoch_series R (r - 1) * (((qPoch_unit R 1)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) -
            H_series R * (((qPoch_unit R 1)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧))
        = 1 - 2 * (H_series R * ((1 - PowerSeries.X) *
              (((qPoch_unit R 1)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧))) +
            H_series R ^ 2 * (qPoch_series R (r - 1) *
              (((qPoch_unit R 1)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) := by ring
      _ = S3_series R r := by rw [hinv1, mul_one, S3_series_def]
  rw [← hadd_series, ← type3a_genFun R, ← type3b_genFun R hr]
  ext n
  rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← Nat.cast_add]
  congr 1
  classical
  let A := Finset.univ.filter fun p : ThreeColoredPartition n ↦ isType3a p
  let B := Finset.univ.filter fun p : ThreeColoredPartition n ↦ isType3b r p
  have hU : (Finset.univ.filter fun p : ThreeColoredPartition n ↦ isType3 r p) = A ∪ B := by
    ext p; simp [Finset.mem_filter, Finset.mem_union, isType3_iff, A, B]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_filter]
    intro p _ ha hb
    rw [isType3a_iff] at ha
    rw [isType3b_iff] at hb
    have := ThreeColoredPartition.smallestBlack_pos_of_hasBlack ha.1
    omega
  rw [hU, Finset.card_union_of_disjoint hdisj]

end Papers.arxiv_2601_12048
