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

public import Papers.arxiv_2601_12048.ArcHilbert
public import Papers.arxiv_2601_12048.TypeSeries

/-!
# Type 4 Series, Main Partition Identity, and Arc HP Equivalence

This module completes Section 4 and Section 1 of `arXiv:2601.12048`:
- Repaired **Lemma `\ref{S4i}`** (`lemma_S4i`, proving that the generating series of Type 4a
  partitions in $\mathcal{F}_r(n)$ equals $S_{4,a} = (\mathbf{G}_r - 1) S_{3,a}$, together with
  `printed_S4i_counterexample` for $(q)_k^{-1} - 1$ vs $(q)_{k-1}^{-1} - 1$ at $k = 2$).
- **Proposition `\ref{S4ii}`** (`prop_S4ii`, proving that the generating series of Type 4b
  partitions in $\mathcal{F}_r(n)$ equals
  $S_{4,b} = \frac{\mathbf{H}^2 - \mathbf{H}\mathbf{G}_r}{1 - q} - S_{3,b}$).
- **Theorem `\ref{main}`** (`theorem_main`), **Remark** on $S_{3,b}$ cancellation
  (`remark_S3b_unneeded`), **Theorem `\ref{th-frn}`** (`theorem_th_frn`), and unconditional
  equality `F_r_series_eq_AHP` linking `F_r_series` (`\ref{main}`) to `AHP_series` (`\ref{RDP}`).
-/

@[expose] public section

namespace Papers.arxiv_2601_12048

open scoped Finset PowerSeries PowerSeries.WithPiTopology

/-! ### 1. Counting helpers for $3$-colored partitions (`Type 4a` and `Type 4b`) -/

private theorem coeff_eq_zero_of_X_pow_dvd {R : Type*} [CommRing R] {N n : ℕ} {f : R⟦X⟧}
    (h : (PowerSeries.X : R⟦X⟧) ^ N ∣ f) (hn : n < N) :
    PowerSeries.coeff n f = 0 :=
  PowerSeries.X_pow_dvd_iff.mp h n hn

private theorem coeff_eq_of_X_pow_dvd_sub {R : Type*} [CommRing R] {N n : ℕ} {f g : R⟦X⟧}
    (h : (PowerSeries.X : R⟦X⟧) ^ N ∣ f - g) (hn : n < N) :
    PowerSeries.coeff n f = PowerSeries.coeff n g :=
  sub_eq_zero.mp (map_sub (PowerSeries.coeff n) f g ▸ coeff_eq_zero_of_X_pow_dvd h hn)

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

private theorem card_threeColor_split {n : ℕ} (Pb : ∀ {m : ℕ}, Nat.Partition m → Prop)
    (Pr : ∀ {m : ℕ}, Nat.Partition m → Prop) (Pg : ∀ {m : ℕ}, Nat.Partition m → Prop)
    [∀ m, DecidablePred (Pb (m := m))] [∀ m, DecidablePred (Pr (m := m))]
    [∀ m, DecidablePred (Pg (m := m))] :
    #{p : ThreeColoredPartition n | Pb p.black ∧ Pr p.red ∧ Pg p.green} =
      ∑ ab ∈ Finset.antidiagonal n,
        #{q : ThreeColoredPartition ab.1 | ¬ q.hasGreen ∧ Pb q.black ∧ Pr q.red} *
          #{g : ab.2.Partition | Pg g} := by
  classical
  let Pset := Finset.univ.filter fun p : ThreeColoredPartition n ↦
    Pb p.black ∧ Pr p.red ∧ Pg p.green
  change #Pset = _
  have hmaps : ∀ p ∈ Pset, (p.nb + p.nr, p.ng) ∈ Finset.antidiagonal n := fun p _ ↦ by
    rw [Finset.mem_antidiagonal]; exact p.sum_eq
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun ⟨nbr, ng⟩ hab ↦ ?_
  rw [Finset.mem_antidiagonal] at hab
  rw [← Finset.card_product]
  refine Finset.card_bij
    (fun p hp ↦
      have hp2 := (Finset.mem_filter.mp hp).2
      ({ nb := p.nb, nr := p.nr, ng := 0, sum_eq := (Prod.mk.inj hp2).1,
         black := p.black, red := p.red, green := default },
       partitionOfEq p.green (Prod.mk.inj hp2).2))
    (fun p hp ↦ by
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hp2 := (Finset.mem_filter.mp hp).2
      have hng : p.ng = ng := (Prod.mk.inj hp2).2
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun hg ↦ by rw [ThreeColoredPartition.hasGreen_iff_ng_pos] at hg; simp at hg,
        h1.1, h1.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      cases hng; exact h1.2.2)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ by
      have hb : p₁.black.parts = p₂.black.parts :=
        congrArg (fun q ↦ q.black.parts) (Prod.mk.inj heq).1
      have hr : p₁.red.parts = p₂.red.parts :=
        congrArg (fun q ↦ q.red.parts) (Prod.mk.inj heq).1
      have hg : p₁.green.parts = p₂.green.parts :=
        congrArg Nat.Partition.parts (Prod.mk.inj heq).2
      exact threeColoredPartition_ext_parts hb hr hg)
    (fun ⟨q, g⟩ hqg ↦ by
      rcases Finset.mem_product.mp hqg with ⟨hq, hg⟩
      dsimp only at hq hg
      have hq' := (Finset.mem_filter.mp hq).2
      have hqng : q.ng = 0 := by
        have hg0 : ¬ q.hasGreen := hq'.1
        rw [ThreeColoredPartition.hasGreen_iff_ng_pos] at hg0
        omega
      let p : ThreeColoredPartition n :=
        { nb := q.nb, nr := q.nr, ng := ng,
          sum_eq := by have := q.sum_eq; have := hab; omega,
          black := q.black, red := q.red, green := g }
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hq'.2.1, hq'.2.2, (Finset.mem_filter.mp hg).2⟩,
        Prod.ext (by dsimp only [p]; have := q.sum_eq; have := hab; omega) rfl⟩,
        Prod.ext (threeColoredPartition_ext_parts rfl rfl (by
          exact (partition_parts_eq_zero_of_eq_zero default rfl).trans
            (partition_parts_eq_zero_of_eq_zero q.green hqng).symm)) rfl⟩)

/-! ### 2. Repaired `Lemma \ref{S4i}` and counterexample to the printed $(q)_k^{-1}-1$ -/

/-- **Lemma `\ref{S4i}`** (repaired to $\mathcal{F}_r(n)$ and $(q)_{k-1}^{-1} - 1$): for any
commutative ring `R` and $r \ge 2$, the generating series of Type 4a partitions in
$\mathcal{F}_r(n)$ equals $S_{4,a} = (\mathbf{G}_r - 1) S_{3,a}$. -/
theorem lemma_S4i (R : Type*) [CommRing R] {r : ℕ} (hr : 2 ≤ r) :
    PowerSeries.mk (fun n ↦ (#{p : ThreeColoredPartition n | isType4a r p} : R)) =
      S4a_series R r := by
  have hr1 : 1 ≤ r := by omega
  rw [S4a_series_def, mul_comm (G_r_series R r - 1) (S3a_series R), ← type3a_genFun R]
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  have h1 : ∀ m : ℕ, PowerSeries.coeff m (G_r_series R r - 1) =
      (#{g : m.Partition | isGordonB r r g ∧ 0 < g.parts.card} : R) := by
    intro m
    rw [map_sub, coeff_G_r_series, PowerSeries.coeff_one, card_nonempty_isGordonB r]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [B_card_zero hr1]
    · simp [hm.ne']
  have h4a_eq : #{p : ThreeColoredPartition n | isType4a r p} =
      ∑ ab ∈ Finset.antidiagonal n,
        #{q : ThreeColoredPartition ab.1 | isType3a q} *
          #{g : ab.2.Partition | isGordonB r r g ∧ 0 < g.parts.card} := by
    classical
    let Pset := Finset.univ.filter fun p : ThreeColoredPartition n ↦ isType4a r p
    change #Pset = _
    have hmaps : ∀ p ∈ Pset, (p.nb + p.nr, p.ng) ∈ Finset.antidiagonal n := fun p _ ↦ by
      rw [Finset.mem_antidiagonal]; exact p.sum_eq
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun ⟨nbr, ng⟩ hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab
    rw [← Finset.card_product]
    refine Finset.card_bij
      (fun p hp ↦
        have hp2 := (Finset.mem_filter.mp hp).2
        ({ nb := p.nb, nr := p.nr, ng := 0, sum_eq := (Prod.mk.inj hp2).1,
           black := p.black, red := p.red, green := default },
         partitionOfEq p.green (Prod.mk.inj hp2).2))
      (fun p hp ↦ by
        have h4a := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have hp2 := (Finset.mem_filter.mp hp).2
        have hng : p.ng = ng := (Prod.mk.inj hp2).2
        rw [isType4a_iff] at h4a
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        · rw [isType3a_iff]
          refine ⟨h4a.2.1, h4a.2.2.1, ?_, h4a.2.2.2.2⟩
          rw [ThreeColoredPartition.hasGreen_iff, ThreeColoredPartition.lenGreen_def]
          simp
        · cases hng
          rw [ThreeColoredPartition.hasGreen_iff, ThreeColoredPartition.lenGreen_def] at h4a
          exact ⟨h4a.1, h4a.2.2.2.1⟩)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ by
        have hb : p₁.black.parts = p₂.black.parts :=
          congrArg (fun q ↦ q.black.parts) (Prod.mk.inj heq).1
        have hrp : p₁.red.parts = p₂.red.parts :=
          congrArg (fun q ↦ q.red.parts) (Prod.mk.inj heq).1
        have hg : p₁.green.parts = p₂.green.parts :=
          congrArg Nat.Partition.parts (Prod.mk.inj heq).2
        exact threeColoredPartition_ext_parts hb hrp hg)
      (fun ⟨q, g⟩ hqg ↦ by
        rcases Finset.mem_product.mp hqg with ⟨hq, hg⟩
        dsimp only at hq hg
        have hq3a := (Finset.mem_filter.mp hq).2
        have hg' := (Finset.mem_filter.mp hg).2
        rw [isType3a_iff] at hq3a
        have hqng : q.ng = 0 := by
          have hg0 : ¬ q.hasGreen := hq3a.2.2.1
          rw [ThreeColoredPartition.hasGreen_iff_ng_pos] at hg0
          omega
        let p : ThreeColoredPartition n :=
          { nb := q.nb, nr := q.nr, ng := ng,
            sum_eq := by have := q.sum_eq; have := hab; omega,
            black := q.black, red := q.red, green := g }
        have hp4a : isType4a r p := by
          rw [isType4a_iff]
          refine ⟨hg'.1, ?_, ?_, ?_, ?_⟩
          · simpa [p, ThreeColoredPartition.hasBlack_iff, ThreeColoredPartition.lenBlack_def]
              using hq3a.1
          · simpa [p, ThreeColoredPartition.hasRed_iff, ThreeColoredPartition.lenRed_def]
              using hq3a.2.1
          · rw [ThreeColoredPartition.hasGreen_iff, ThreeColoredPartition.lenGreen_def]
            exact hg'.2
          · simpa [p, ThreeColoredPartition.lenRed_def, ThreeColoredPartition.smallestBlack_def]
              using hq3a.2.2.2
        refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp4a⟩,
          Prod.ext (by dsimp only [p]; have := q.sum_eq; have := hab; omega) rfl⟩,
          Prod.ext (threeColoredPartition_ext_parts rfl rfl (by
            exact (partition_parts_eq_zero_of_eq_zero default rfl).trans
              (partition_parts_eq_zero_of_eq_zero q.green hqng).symm)) rfl⟩)
  rw [h4a_eq, Nat.cast_sum]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [PowerSeries.coeff_mk, h1 ab.2, Nat.cast_mul]

/-- Explicit coefficient-level discrepancy between the printed `(q)_k⁻¹ - 1` term in Eq. (L686)
and the repaired `(q)_{k-1}⁻¹ - 1` term at `k = 2` (`[q²]` equals `2` vs `1`). -/
theorem printed_S4i_counterexample :
    PowerSeries.coeff 2 (P_le_series ℤ 2) = 2 ∧
      PowerSeries.coeff 2 (P_le_series ℤ (2 - 1)) = 1 ∧
      P_le_series ℤ 2 ≠ P_le_series ℤ (2 - 1) := by
  have hc2 : PowerSeries.coeff 2 (P_le_series ℤ 2) = 2 := by
    rw [← P_le_series_eq ℤ 2, PowerSeries.coeff_mk]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
    have h2 : #{p : Nat.Partition 2 | p.parts.card ≤ 2} = 2 := by
      let p2 : Nat.Partition 2 :=
        { parts := {2}, parts_pos := fun hx ↦ by simp at hx; omega, parts_sum := rfl }
      let p11 : Nat.Partition 2 :=
        { parts := {1, 1}, parts_pos := fun hx ↦ by simp at hx; omega, parts_sum := rfl }
      have hne : p2 ≠ p11 := fun h ↦ by
        have hc := congrArg (fun p : Nat.Partition 2 ↦ p.parts.card) h
        simp [p2, p11] at hc
      have hset : (Finset.univ.filter fun p : Nat.Partition 2 ↦ p.parts.card ≤ 2) =
          ({p2, p11} : Finset (Nat.Partition 2)) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro _
          have hs := p.parts_sum
          by_cases h2mem : 2 ∈ p.parts
          · left; ext1
            obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem h2mem
            have hts : t.sum = 0 := by rw [ht, Multiset.sum_cons] at hs; omega
            have ht0 : t = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun x hx ↦ by
              have hx1 := p.parts_pos (ht ▸ Multiset.mem_cons_of_mem hx)
              have hle := Multiset.le_sum_of_mem hx
              omega
            rw [ht, ht0]; rfl
          · right; ext1
            have hall1 : ∀ x ∈ p.parts, x = 1 := fun x hx ↦ by
              have hxpos := p.parts_pos hx
              have hxle : x ≤ 2 := (Multiset.le_sum_of_mem hx).trans_eq hs
              have hne2 : x ≠ 2 := fun h ↦ h2mem (h ▸ hx)
              omega
            have hrep : p.parts = Multiset.replicate p.parts.card 1 :=
              Multiset.eq_replicate.2 ⟨rfl, hall1⟩
            have hlen : p.parts.card = 2 := by
              have hsum := congrArg Multiset.sum hrep
              simp [hs] at hsum
              exact hsum.symm
            rw [hrep, hlen]; rfl
        · rintro (rfl | rfl) <;> simp [p2, p11]
      rw [hset, Finset.card_pair hne]
    rw [h2]; norm_num
  have hc1 : PowerSeries.coeff 2 (P_le_series ℤ (2 - 1)) = 1 := by
    rw [← P_le_series_eq ℤ (2 - 1), PowerSeries.coeff_mk]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
    have h1 : #{p : Nat.Partition 2 | p.parts.card ≤ 2 - 1} = 1 := by
      rw [show 2 - 1 = 1 from rfl, Finset.card_eq_one]
      refine ⟨Nat.Partition.indiscrete 2, ?_⟩
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hp
        have hpos : 0 < p.parts.card := by
          by_contra! h0
          have hc0 : p.parts.card = 0 := by omega
          have hs := p.parts_sum
          rw [Multiset.card_eq_zero.mp hc0, Multiset.sum_zero] at hs
          omega
        have hc1 : p.parts.card = 1 := by omega
        obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hc1
        have hsum := p.parts_sum
        rw [ha, Multiset.sum_singleton] at hsum
        subst hsum
        ext1
        rw [ha, Nat.Partition.indiscrete_parts (by decide : 2 ≠ 0)]
      · rintro rfl
        simp
    rw [h1]; norm_num
  refine ⟨hc2, hc1, fun h ↦ ?_⟩
  have hc := congrArg (PowerSeries.coeff 2) h
  omega

/-! ### 3. Type 4b generating series (`Proposition \ref{S4ii}`) -/

private theorem type4b_parts_bounds {r n : ℕ} {p : ThreeColoredPartition n}
    (h4b : isType4b r p) :
    1 ≤ p.smallestBlack ∧ p.smallestBlack ≤ n ∧
      1 ≤ p.kthSmallestRed p.smallestBlack ∧
      p.kthSmallestRed p.smallestBlack ≤ n ∧
      r - p.smallestBlack ≤ p.kthSmallestRed p.smallestBlack := by
  rw [isType4b_iff] at h4b
  rcases h4b with ⟨_, hb, _, _, hlen, hrsum, _⟩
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

private theorem card_type4b_eq_sum (r n : ℕ) :
    #{p : ThreeColoredPartition n | isType4b r p} =
      ∑ k ∈ Finset.Ico 1 (n + 1),
        ∑ ik ∈ Finset.Ico (max 1 (r - k)) (n + 1),
          ∑ ab ∈ Finset.antidiagonal n,
            (∑ xy ∈ Finset.antidiagonal ab.1,
              smallestPartCount k xy.1 * kthSmallestPartCount k ik xy.2) *
            (if ab.2 = 0 then 0 else G_card r (k + ik - r) ab.2) := by
  classical
  have hmaps : ∀ p ∈ (Finset.univ.filter fun p : ThreeColoredPartition n ↦ isType4b r p),
      (⟨p.smallestBlack, p.kthSmallestRed p.smallestBlack⟩ : Σ _ : ℕ, ℕ) ∈
        (Finset.Ico 1 (n + 1)).sigma (fun k ↦ Finset.Ico (max 1 (r - k)) (n + 1)) := by
    intro p hp
    have hb := type4b_parts_bounds (Finset.mem_filter.mp hp).2
    simp only [Finset.mem_sigma, Finset.mem_Ico]
    exact ⟨⟨hb.1, by omega⟩, ⟨max_le hb.2.2.1 hb.2.2.2.2, by omega⟩⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun ik hik ↦ ?_
  rw [Finset.mem_Ico] at hk hik
  have hrew : #({a ∈ Finset.univ.filter fun p : ThreeColoredPartition n ↦ isType4b r p |
        (⟨a.smallestBlack, a.kthSmallestRed a.smallestBlack⟩ : Σ _ : ℕ, ℕ) = ⟨k, ik⟩}) =
      #{p : ThreeColoredPartition n |
        ((ascParts p.black).headD 0 = k) ∧
        (k ≤ p.red.parts.card ∧ (ascParts p.red).getD (k - 1) 0 = ik) ∧
        (isG r (k + ik - r) p.green ∧ 0 < p.green.parts.card)} := by
    congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sigma.mk.inj_iff, isType4b_iff,
      isG_iff, ThreeColoredPartition.hasBlack_iff, ThreeColoredPartition.hasRed_iff,
      ThreeColoredPartition.hasGreen_iff, ThreeColoredPartition.lenBlack_def,
      ThreeColoredPartition.lenRed_def, ThreeColoredPartition.lenGreen_def,
      ThreeColoredPartition.smallestBlack_def, ThreeColoredPartition.kthSmallestRed_def,
      ThreeColoredPartition.greenOnes_def]
    constructor
    · rintro ⟨⟨hgB, _, _, hg_pos, hlen, _, hglt⟩, rfl, hik_eq⟩
      refine ⟨rfl, ⟨hlen, eq_of_heq hik_eq⟩, ⟨hgB, ?_⟩, hg_pos⟩
      rw [eq_of_heq hik_eq] at hglt
      omega
    · rintro ⟨hhead, ⟨hlen, hik_eq⟩, ⟨hgB, hgle⟩, hg_pos⟩
      refine ⟨⟨hgB, ?_, by omega, hg_pos, hhead ▸ hlen, ?_, ?_⟩, hhead,
          by rw [hhead]; exact heq_of_eq hik_eq⟩
      · cases h : ascParts p.black with
        | nil => simp [h] at hhead; omega
        | cons a as => rw [← length_ascParts, h]; simp
      · rw [hhead, hik_eq]
        have : r - k ≤ ik := (le_max_right 1 (r - k)).trans hik.1
        omega
      · rw [hhead, hik_eq]
        omega
  rw [hrew, card_threeColor_split (fun b ↦ (ascParts b).headD 0 = k)
    (fun r' ↦ k ≤ r'.parts.card ∧ (ascParts r').getD (k - 1) 0 = ik)
    (fun g ↦ isG r (k + ik - r) g ∧ 0 < g.parts.card)]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  congr 1
  · rw [card_blackRed_split (fun b ↦ (ascParts b).headD 0 = k)
      (fun r' ↦ k ≤ r'.parts.card ∧ (ascParts r').getD (k - 1) 0 = ik)]
    refine Finset.sum_congr rfl fun xy _ ↦ ?_
    rw [smallestPartCount_def, kthSmallestPartCount_def]
  · rcases Nat.eq_zero_or_pos ab.2 with h0 | hpos
    · simp only [h0, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro g _ hg
      have hc0 := partition_parts_eq_zero_of_eq_zero g h0
      rw [hc0, Multiset.card_zero] at hg
      omega
    · simp only [hpos.ne', ↓reduceIte, G_card_def]
      congr 1; ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
      intro _
      by_contra! h0
      have hc0 : g.parts.card = 0 := by omega
      have hs := g.parts_sum
      rw [Multiset.card_eq_zero.mp hc0, Multiset.sum_zero] at hs
      omega

private theorem isG_zero {r l : ℕ} (hr : 1 ≤ r) (p : (0 : ℕ).Partition) : isG r l p := by
  have hp : p = default := Subsingleton.elim p default
  subst hp
  rw [isG_iff]
  refine ⟨isGordonB_self_zero hr default, ?_⟩
  simp

private theorem G_card_zero {r : ℕ} (hr : 1 ≤ r) (l : ℕ) : G_card r l 0 = 1 := by
  rw [G_card_def, Finset.card_eq_one]
  refine ⟨default, by ext p; simp [Subsingleton.elim p default, isG_zero hr]⟩

private noncomputable def type4bPlusTerm (R : Type*) [CommRing R] (r k ik : ℕ) : R⟦X⟧ :=
  type3bTerm R k ik * G_rl_series R r (k + ik - r)

private theorem type4bPlusTerm_eq (R : Type*) [CommRing R] (r k ik : ℕ) :
    type4bPlusTerm R r k ik =
      H_series R ^ 2 * ((PowerSeries.X : R⟦X⟧) ^ (2 * k + ik - 1) * qPoch_series R (k + ik - 2)) *
        G_rl_series R r (k + ik - r) := by
  rw [type4bPlusTerm, type3bTerm_def]

private theorem type4b_term_eq_type3b_mul_G (R : Type*) [CommRing R] {r k ik : ℕ} :
    type3bTerm R k ik * (G_rl_series R r (k + ik - r) - 1) =
      type4bPlusTerm R r k ik - type3bTerm R k ik := by
  rw [type4bPlusTerm]; ring

private theorem sum_Ico_sum_Ico_type4bPlusTerm_reidx (R : Type*) [CommRing R] {r : ℕ}
    (hr : 2 ≤ r) (N : ℕ) :
    (∑ k ∈ Finset.Ico 1 N, ∑ ik ∈ Finset.Ico (max 1 (r - k)) N, type4bPlusTerm R r k ik) =
      H_series R ^ 2 *
        (∑ l ∈ Finset.range (2 * N),
          (∑ k ∈ Finset.Ico 1 N with r + l + 1 ≤ k + N ∧ k < r + l,
            (PowerSeries.X : R⟦X⟧) ^ (r + l + k - 1)) *
          qPoch_series R (r + l - 2) * G_rl_series R r l) := by
  let S_orig := (Finset.Ico 1 N).sigma fun k ↦ Finset.Ico (max 1 (r - k)) N
  let f : (Σ _ : ℕ, ℕ) → R⟦X⟧ := fun p ↦
    (PowerSeries.X : R⟦X⟧) ^ (2 * p.1 + p.2 - 1) * qPoch_series R (p.1 + p.2 - 2) *
      G_rl_series R r (p.1 + p.2 - r)
  have hlhs : (∑ k ∈ Finset.Ico 1 N, ∑ ik ∈ Finset.Ico (max 1 (r - k)) N,
        type4bPlusTerm R r k ik) =
      H_series R ^ 2 * ∑ p ∈ S_orig, f p := by
    rw [Finset.mul_sum, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ik _ ↦ ?_
    dsimp only [f]; rw [type4bPlusTerm_eq]; ring
  rw [hlhs]; congr 1
  have hmaps : ∀ p ∈ S_orig, (p.1 + p.2 - r) ∈ Finset.range (2 * N) := fun p hp ↦ by
    simp only [S_orig, Finset.mem_sigma, Finset.mem_Ico] at hp
    rw [Finset.mem_range]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_range] at hl
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_nbij' (fun p ↦ p.1) (fun k ↦ ⟨k, r + l - k⟩) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, S_orig, Finset.mem_sigma, Finset.mem_Ico] at hp ⊢
    rcases hp with ⟨⟨⟨hk1, hkN⟩, ⟨hik1, hikN⟩⟩, hle⟩
    have hp2 : 1 ≤ p.2 := (le_max_left 1 (r - p.1)).trans hik1
    have hrp : r ≤ p.1 + p.2 := by
      have : r - p.1 ≤ p.2 := (le_max_right 1 (r - p.1)).trans hik1
      omega
    exact ⟨⟨hk1, hkN⟩, by omega, by omega⟩
  · intro k hk
    simp only [Finset.mem_filter, S_orig, Finset.mem_sigma, Finset.mem_Ico] at hk ⊢
    rcases hk with ⟨⟨hk1, hkN⟩, h1, h2⟩
    refine ⟨⟨⟨hk1, hkN⟩, ⟨?_, by omega⟩⟩, by omega⟩
    have : 1 ≤ r + l - k := by omega
    have : r - k ≤ r + l - k := by omega
    exact max_le ‹_› ‹_›
  · intro p hp
    simp only [Finset.mem_filter, S_orig, Finset.mem_sigma, Finset.mem_Ico] at hp
    rcases hp with ⟨⟨⟨hk1, _⟩, ⟨hik1, _⟩⟩, hle⟩
    have hrp : r ≤ p.1 + p.2 := by
      have : r - p.1 ≤ p.2 := (le_max_right 1 (r - p.1)).trans hik1
      omega
    cases p; dsimp only at *; congr 1; omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Ico] at hk
    rfl
  · intro p hp
    simp only [Finset.mem_filter, S_orig, Finset.mem_sigma, Finset.mem_Ico] at hp
    rcases hp with ⟨⟨⟨hk1, _⟩, ⟨hik1, _⟩⟩, hle⟩
    have hrp : r ≤ p.1 + p.2 := by
      have : r - p.1 ≤ p.2 := (le_max_right 1 (r - p.1)).trans hik1
      omega
    have he1 : 2 * p.1 + p.2 - 1 = r + l + p.1 - 1 := by omega
    have he2 : p.1 + p.2 - 2 = r + l - 2 := by omega
    dsimp only [f]
    rw [he1, he2, hle]

private theorem X_pow_dvd_type4bPlus_sub (R : Type*) [CommRing R] {r : ℕ} (hr : 2 ≤ r)
    {n N : ℕ} (hN : n + r + 2 < N) :
    (PowerSeries.X : R⟦X⟧) ^ (n + 1) ∣
      (∑ k ∈ Finset.Ico 1 N, ∑ ik ∈ Finset.Ico (max 1 (r - k)) N, type4bPlusTerm R r k ik) -
        (H_series R ^ 2 - H_series R * G_r_series R r) *
          (((qPoch_unit R 1)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
  let invQ1 : R⟦X⟧ := (((qPoch_unit R 1)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)
  have hinvQ1 : (1 - (PowerSeries.X : R⟦X⟧)) * invQ1 = 1 := by
    have hq1 : qPoch_series R 1 = 1 - PowerSeries.X := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, qPoch_series_succ, qPoch_series_zero, one_mul, pow_one]
    rw [← hq1, ← coe_qPoch_unit]; exact (qPoch_unit R 1).mul_inv
  let invH : R⟦X⟧ := (((isUnit_H_series R).unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)
  have hHinvH : H_series R * invH = 1 := H_series_mul_inv_H_series R
  rw [sum_Ico_sum_Ico_type4bPlusTerm_reidx R hr N]
  let M := n + 1
  have hsplit_l : Finset.range (2 * N) = Finset.range M ∪ Finset.Ico M (2 * N) := by
    ext l; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj_l : Disjoint (Finset.range M) (Finset.Ico M (2 * N)) :=
    Finset.disjoint_left.mpr fun l h1 h2 ↦ by
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
  have htail_l : (PowerSeries.X : R⟦X⟧) ^ (n + 1) ∣
      ∑ l ∈ Finset.Ico M (2 * N),
        (∑ k ∈ Finset.Ico 1 N with r + l + 1 ≤ k + N ∧ k < r + l,
          (PowerSeries.X : R⟦X⟧) ^ (r + l + k - 1)) *
        qPoch_series R (r + l - 2) * G_rl_series R r l := by
    refine Finset.dvd_sum fun l hl ↦ ?_
    rw [Finset.mem_Ico] at hl
    refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Finset.dvd_sum fun k hk ↦ ?_) _) _
    rw [Finset.mem_filter, Finset.mem_Ico] at hk
    exact pow_dvd_pow (PowerSeries.X : R⟦X⟧) (by omega : n + 1 ≤ r + l + k - 1)
  have hhead_l : (∑ l ∈ Finset.range M,
        (∑ k ∈ Finset.Ico 1 N with r + l + 1 ≤ k + N ∧ k < r + l,
          (PowerSeries.X : R⟦X⟧) ^ (r + l + k - 1)) *
        qPoch_series R (r + l - 2) * G_rl_series R r l) =
      ∑ l ∈ Finset.range M,
        invQ1 * ((PowerSeries.X : R⟦X⟧) ^ (r + l) * qPoch_series R (r + l - 1) *
          G_rl_series R r l) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_range] at hl
    have hfilt : (Finset.Ico 1 N).filter (fun k ↦ r + l + 1 ≤ k + N ∧ k < r + l) =
        Finset.Ico 1 (r + l) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    rw [hfilt]
    have hgeom : (∑ k ∈ Finset.Ico 1 (r + l), (PowerSeries.X : R⟦X⟧) ^ (r + l + k - 1)) =
        (PowerSeries.X : R⟦X⟧) ^ (r + l) * (1 - (PowerSeries.X : R⟦X⟧) ^ (r + l - 1)) *
          invQ1 := by
      have hsplit : Finset.Ico 1 (r + l) = (Finset.range (r + l - 1)).image (· + 1) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]; constructor
        · intro ⟨h1, hk⟩; exact ⟨k - 1, by omega, by omega⟩
        · rintro ⟨m, hm, rfl⟩; omega
      rw [hsplit, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
      have hp : (∑ m ∈ Finset.range (r + l - 1), (PowerSeries.X : R⟦X⟧) ^ (r + l + (m + 1) - 1)) =
          (PowerSeries.X : R⟦X⟧) ^ (r + l) *
            ∑ m ∈ Finset.range (r + l - 1), PowerSeries.X ^ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [show r + l + (m + 1) - 1 = (r + l) + m by omega, pow_add]
      rw [hp]
      calc (PowerSeries.X : R⟦X⟧) ^ (r + l) * ∑ m ∈ Finset.range (r + l - 1), PowerSeries.X ^ m
          = (PowerSeries.X : R⟦X⟧) ^ (r + l) *
              ((∑ m ∈ Finset.range (r + l - 1), PowerSeries.X ^ m) *
                (1 - PowerSeries.X)) * invQ1 := by
            rw [mul_assoc ((PowerSeries.X : R⟦X⟧) ^ (r + l)), mul_assoc, hinvQ1, mul_one]
        _ = (PowerSeries.X : R⟦X⟧) ^ (r + l) * (1 - PowerSeries.X ^ (r + l - 1)) * invQ1 := by
            rw [geom_sum_mul_neg]
    have hq_succ : (1 - (PowerSeries.X : R⟦X⟧) ^ (r + l - 1)) * qPoch_series R (r + l - 2) =
        qPoch_series R (r + l - 1) := by
      have hidx : (r + l - 2) + 1 = r + l - 1 := by omega
      calc (1 - (PowerSeries.X : R⟦X⟧) ^ (r + l - 1)) * qPoch_series R (r + l - 2)
          = qPoch_series R (r + l - 2) * (1 - PowerSeries.X ^ ((r + l - 2) + 1)) := by
            rw [mul_comm, hidx]
        _ = qPoch_series R ((r + l - 2) + 1) := (qPoch_series_succ R (r + l - 2)).symm
        _ = qPoch_series R (r + l - 1) := by rw [hidx]
    rw [hgeom]
    calc ((PowerSeries.X : R⟦X⟧) ^ (r + l) * (1 - PowerSeries.X ^ (r + l - 1)) * invQ1) *
          qPoch_series R (r + l - 2) * G_rl_series R r l
        = invQ1 * ((PowerSeries.X : R⟦X⟧) ^ (r + l) *
            ((1 - PowerSeries.X ^ (r + l - 1)) * qPoch_series R (r + l - 2)) *
            G_rl_series R r l) := by ring
      _ = invQ1 * ((PowerSeries.X : R⟦X⟧) ^ (r + l) * qPoch_series R (r + l - 1) *
            G_rl_series R r l) := by rw [hq_succ]
  have hcol_split : (∑ l ∈ Finset.range M,
        invQ1 * ((PowerSeries.X : R⟦X⟧) ^ (r + l) * qPoch_series R (r + l - 1) *
          G_rl_series R r l)) =
      invQ1 * ((∑ l ∈ Finset.range M,
          (PowerSeries.X : R⟦X⟧) ^ (r + l) * qPoch_series R (r + l - 1) *
            ∑ m ∈ Finset.range (l + r), X_m_series R r m) -
        ∑ l ∈ Finset.range M,
          (PowerSeries.X : R⟦X⟧) ^ (r + l) * qPoch_series R (r + l - 1) *
            ∑ d ∈ antitoneSumFinset (r - 1) (l + r),
              PowerSeries.X ^ ((∑ j : Fin (r - 1), d j ^ 2) - (l + r)) *
                (1 - PowerSeries.X ^ (l + r)) * durfeeChainInvPoch R r d) := by
    rw [← Finset.mul_sum]; congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [prop_G R hr l, mul_sub]
  have hsecond : (∑ l ∈ Finset.range M,
        (PowerSeries.X : R⟦X⟧) ^ (r + l) * qPoch_series R (r + l - 1) *
          ∑ d ∈ antitoneSumFinset (r - 1) (l + r),
            PowerSeries.X ^ ((∑ j : Fin (r - 1), d j ^ 2) - (l + r)) *
              (1 - PowerSeries.X ^ (l + r)) * durfeeChainInvPoch R r d) =
      ∑ l ∈ Finset.range M, X_m_series R r (r + l) * qPoch_series R (r + l) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [X_m_series_eq_durfeeChainSum R hr (r + l), durfeeChainSum_eq_self, Finset.mul_sum,
      Finset.sum_mul]
    have hl_comm : l + r = r + l := add_comm l r
    rw [hl_comm]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hsum := (mem_antitoneSumFinset.mp hd).2
    have hsq : r + l ≤ ∑ j : Fin (r - 1), d j ^ 2 :=
      hsum ▸ Finset.sum_le_sum fun j _ ↦ Nat.le_self_pow two_ne_zero (d j)
    have hexp : (r + l) + ((∑ j : Fin (r - 1), d j ^ 2) - (r + l)) =
        ∑ j : Fin (r - 1), d j ^ 2 := Nat.add_sub_cancel' hsq
    have hq_succ : qPoch_series R (r + l - 1) * (1 - (PowerSeries.X : R⟦X⟧) ^ (r + l)) =
        qPoch_series R (r + l) := by
      have hidx : (r + l - 1) + 1 = r + l := by omega
      calc qPoch_series R (r + l - 1) * (1 - (PowerSeries.X : R⟦X⟧) ^ (r + l))
          = qPoch_series R (r + l - 1) * (1 - PowerSeries.X ^ ((r + l - 1) + 1)) := by rw [hidx]
        _ = qPoch_series R ((r + l - 1) + 1) := (qPoch_series_succ R (r + l - 1)).symm
        _ = qPoch_series R (r + l) := by rw [hidx]
    calc (PowerSeries.X : R⟦X⟧) ^ (r + l) * qPoch_series R (r + l - 1) *
          (PowerSeries.X ^ ((∑ j : Fin (r - 1), d j ^ 2) - (r + l)) *
            (1 - PowerSeries.X ^ (r + l)) * durfeeChainInvPoch R r d)
        = (PowerSeries.X ^ (r + l) * PowerSeries.X ^ ((∑ j : Fin (r - 1), d j ^ 2) - (r + l))) *
            (qPoch_series R (r + l - 1) * (1 - PowerSeries.X ^ (r + l))) *
            durfeeChainInvPoch R r d := by ring
      _ = PowerSeries.X ^ (∑ j : Fin (r - 1), d j ^ 2) * durfeeChainInvPoch R r d *
            qPoch_series R (r + l) := by
          rw [← pow_add, hexp, hq_succ]; ring
  have hreidx_sec : (∑ l ∈ Finset.range M, X_m_series R r (r + l) * qPoch_series R (r + l)) =
      ∑ m ∈ Finset.Ico r (r + M), X_m_series R r m * qPoch_series R m := by
    refine Finset.sum_nbij' (fun l ↦ r + l) (fun m ↦ m - r) ?_ ?_ ?_ ?_ ?_
    · intro l hl; rw [Finset.mem_range] at hl; rw [Finset.mem_Ico]; omega
    · intro m hm; rw [Finset.mem_Ico] at hm; rw [Finset.mem_range]; omega
    · intro _ _; omega
    · intro m hm; rw [Finset.mem_Ico] at hm; omega
    · intro _ _; rfl
  have hX_cut := X_pow_dvd_sum_range_X_m_column_sub R hr (n := n) (N := M) (by omega)
  have hdiff_in : (PowerSeries.X : R⟦X⟧) ^ (n + 1) ∣
      (invQ1 * ((∑ l ∈ Finset.range M,
          (PowerSeries.X : R⟦X⟧) ^ (r + l) * qPoch_series R (r + l - 1) *
            ∑ m ∈ Finset.range (l + r), X_m_series R r m) -
        ∑ m ∈ Finset.Ico r (r + M), X_m_series R r m * qPoch_series R m)) -
      invQ1 * (1 - G_r_series R r * invH) := by
    have heq : (invQ1 * ((∑ l ∈ Finset.range M,
          (PowerSeries.X : R⟦X⟧) ^ (r + l) * qPoch_series R (r + l - 1) *
            ∑ m ∈ Finset.range (l + r), X_m_series R r m) -
        ∑ m ∈ Finset.Ico r (r + M), X_m_series R r m * qPoch_series R m)) -
      invQ1 * (1 - G_r_series R r * invH) =
        invQ1 * ((∑ l ∈ Finset.range M,
            (PowerSeries.X : R⟦X⟧) ^ (r + l) * qPoch_series R (r + l - 1) *
              ∑ m ∈ Finset.range (l + r), X_m_series R r m) -
          ((1 - G_r_series R r * invH) +
            ∑ m ∈ Finset.Ico r (r + M), X_m_series R r m * qPoch_series R m)) := by ring
    rw [heq]
    exact dvd_mul_of_dvd_right hX_cut _
  have htarget_eq : (H_series R ^ 2 - H_series R * G_r_series R r) * invQ1 =
      H_series R ^ 2 * (invQ1 * (1 - G_r_series R r * invH)) := by
    calc (H_series R ^ 2 - H_series R * G_r_series R r) * invQ1
        = H_series R ^ 2 * invQ1 - (H_series R * (H_series R * invH)) * G_r_series R r * invQ1 := by
          rw [hHinvH, mul_one]
          ring
      _ = H_series R ^ 2 * (invQ1 * (1 - G_r_series R r * invH)) := by ring
  rw [hsplit_l, Finset.sum_union hdisj_l, hhead_l, hcol_split, hsecond, hreidx_sec, htarget_eq]
  set A := invQ1 * ((∑ l ∈ Finset.range M,
      (PowerSeries.X : R⟦X⟧) ^ (r + l) * qPoch_series R (r + l - 1) *
        ∑ m ∈ Finset.range (l + r), X_m_series R r m) -
    ∑ m ∈ Finset.Ico r (r + M), X_m_series R r m * qPoch_series R m)
  set B := ∑ l ∈ Finset.Ico M (2 * N),
      (∑ k ∈ Finset.Ico 1 N with r + l + 1 ≤ k + N ∧ k < r + l,
        (PowerSeries.X : R⟦X⟧) ^ (r + l + k - 1)) *
      qPoch_series R (r + l - 2) * G_rl_series R r l
  set C := invQ1 * (1 - G_r_series R r * invH)
  rw [show H_series R ^ 2 * (A + B) - H_series R ^ 2 * C =
      H_series R ^ 2 * (A - C) + H_series R ^ 2 * B by ring]
  exact dvd_add (dvd_mul_of_dvd_right hdiff_in _) (dvd_mul_of_dvd_right htail_l _)

/-- **Proposition `\ref{S4ii}`**: for any commutative ring `R` and $r \ge 2$, the generating
series of Type 4b partitions in $\mathcal{F}_r(n)$ equals
$S_{4,b} = \frac{\mathbf{H}^2 - \mathbf{H}\mathbf{G}_r}{1 - q} - S_{3,b}$. -/
theorem prop_S4ii (R : Type*) [CommRing R] {r : ℕ} (hr : 2 ≤ r) :
    PowerSeries.mk (fun n ↦ (#{p : ThreeColoredPartition n | isType4b r p} : R)) =
      S4b_series R r := by
  have hr1 : 1 ≤ r := by omega
  ext n
  rw [PowerSeries.coeff_mk, card_type4b_eq_sum]
  let N := n + r + 3
  have hcut1 := X_pow_dvd_type4bPlus_sub R hr (n := n) (N := N) (by omega)
  have hcut2 := X_pow_dvd_sum_range_type3b_sub R hr (n := n) (N := N) (by omega) (by omega)
  have hcut : (PowerSeries.X : R⟦X⟧) ^ (n + 1) ∣
      (∑ k ∈ Finset.Ico 1 N, ∑ ik ∈ Finset.Ico (max 1 (r - k)) N,
        type3bTerm R k ik * (G_rl_series R r (k + ik - r) - 1)) - S4b_series R r := by
    have heq : (∑ k ∈ Finset.Ico 1 N, ∑ ik ∈ Finset.Ico (max 1 (r - k)) N,
          type3bTerm R k ik * (G_rl_series R r (k + ik - r) - 1)) - S4b_series R r =
        ((∑ k ∈ Finset.Ico 1 N, ∑ ik ∈ Finset.Ico (max 1 (r - k)) N,
            type4bPlusTerm R r k ik) -
          (H_series R ^ 2 - H_series R * G_r_series R r) *
            (((qPoch_unit R 1)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) -
        ((∑ k ∈ Finset.Ico 1 N, ∑ ik ∈ Finset.Ico (max 1 (r - k)) N, type3bTerm R k ik) -
          S3b_series R r) := by
      have hterm_sub : (∑ k ∈ Finset.Ico 1 N, ∑ ik ∈ Finset.Ico (max 1 (r - k)) N,
            type3bTerm R k ik * (G_rl_series R r (k + ik - r) - 1)) =
          (∑ k ∈ Finset.Ico 1 N, ∑ ik ∈ Finset.Ico (max 1 (r - k)) N, type4bPlusTerm R r k ik) -
            (∑ k ∈ Finset.Ico 1 N, ∑ ik ∈ Finset.Ico (max 1 (r - k)) N, type3bTerm R k ik) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ik _ ↦ ?_
        exact type4b_term_eq_type3b_mul_G R
      rw [hterm_sub, S4b_series_def]; ring
    rw [heq]; exact dvd_sub hcut1 hcut2
  rw [← coeff_eq_of_X_pow_dvd_sub hcut (Nat.lt_succ_self n), map_sum, Nat.cast_sum]
  have hIco_k : Finset.Ico 1 (n + 1) ⊆ Finset.Ico 1 N := Finset.Ico_subset_Ico_right (by omega)
  rw [← Finset.sum_subset hIco_k (fun k hk1 hk2 ↦ by
    rw [Finset.mem_Ico] at hk1 hk2; rw [map_sum]
    refine Finset.sum_eq_zero fun ik hik ↦ ?_
    rw [Finset.mem_Ico] at hik
    have hkd : (PowerSeries.X : R⟦X⟧) ^ (n + 1) ∣
        type3bTerm R k ik * (G_rl_series R r (k + ik - r) - 1) := by
      rw [type3bTerm_def]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
        (pow_dvd_pow (PowerSeries.X : R⟦X⟧) (by omega : n + 1 ≤ 2 * k + ik - 1)) _) _) _
    exact coeff_eq_zero_of_X_pow_dvd hkd (Nat.lt_succ_self n))]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk; rw [map_sum, Nat.cast_sum]
  have hIco_ik : Finset.Ico (max 1 (r - k)) (n + 1) ⊆ Finset.Ico (max 1 (r - k)) N :=
    Finset.Ico_subset_Ico_right (by omega)
  rw [← Finset.sum_subset hIco_ik (fun ik hik1 hik2 ↦ by
    rw [Finset.mem_Ico] at hik1 hik2
    have hkd : (PowerSeries.X : R⟦X⟧) ^ (n + 1) ∣
        type3bTerm R k ik * (G_rl_series R r (k + ik - r) - 1) := by
      rw [type3bTerm_def]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
        (pow_dvd_pow (PowerSeries.X : R⟦X⟧) (by omega : n + 1 ≤ 2 * k + ik - 1)) _) _) _
    exact coeff_eq_zero_of_X_pow_dvd hkd (Nat.lt_succ_self n))]
  refine Finset.sum_congr rfl fun ik hik ↦ ?_
  rw [Finset.mem_Ico] at hik
  have hik1 : 1 ≤ ik := (le_max_left 1 (r - k)).trans hik.1
  rw [PowerSeries.coeff_mul, type3bTerm_eq_black_mul_red R hk.1 hik1, ← lemma_black R hk.1,
    ← lemma_red2 R hk.1 hik1, Nat.cast_sum]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [PowerSeries.coeff_mul, Nat.cast_mul, Nat.cast_sum]
  have hG1 : PowerSeries.coeff ab.2 (G_rl_series R r (k + ik - r) - 1) =
      ((if ab.2 = 0 then 0 else G_card r (k + ik - r) ab.2 : ℕ) : R) := by
    rw [map_sub, coeff_G_rl_series, PowerSeries.coeff_one]
    rcases Nat.eq_zero_or_pos ab.2 with h0 | hpos
    · simp [h0, G_card_zero hr1]
    · simp [hpos.ne']
  rw [hG1]; simp [Nat.cast_mul]

/-! ### 4. Main partition identities (`Theorem \ref{main}`, `Theorem \ref{th-frn}`) -/

private theorem F_r_series_eq_sum_types (R : Type*) [CommRing R] (r : ℕ) :
    F_r_series R r =
      PowerSeries.mk (fun n ↦ (#{p : ThreeColoredPartition n | isType1 r p} : R)) +
      PowerSeries.mk (fun n ↦ (#{p : ThreeColoredPartition n | isType2 r p} : R)) +
      PowerSeries.mk (fun n ↦ (#{p : ThreeColoredPartition n | isType3a p} : R)) +
      PowerSeries.mk (fun n ↦ (#{p : ThreeColoredPartition n | isType3b r p} : R)) +
      PowerSeries.mk (fun n ↦ (#{p : ThreeColoredPartition n | isType4a r p} : R)) +
      PowerSeries.mk (fun n ↦ (#{p : ThreeColoredPartition n | isType4b r p} : R)) := by
  ext n
  simp only [map_add, coeff_F_r_series, PowerSeries.coeff_mk]
  have hnat := congrArg (Nat.cast (R := R)) (F_card_eq_sum_types r n)
  push_cast at hnat
  exact hnat

/-- Algebraic identity showing `S_1 + S_2 + S_{3,a} + S_{3,b} + S_{4,a} + S_{4,b} = H^2 / (1 - q)`
in which `S_{3,b}` cancels directly between `S_3` and `S_{4,b}` without evaluating `S_{3,b}`
(`Remark` after `Theorem \ref{main}`). -/
theorem remark_S3b_unneeded (R : Type*) [CommRing R] (r : ℕ) :
    S1_series R r + S2_series R r + (S3a_series R + S3b_series R r) +
        S4a_series R r + S4b_series R r =
      H_series R ^ 2 * (((qPoch_unit R 1)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
  let invQ1 : R⟦X⟧ := (((qPoch_unit R 1)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)
  have hinvQ1 : (1 - (PowerSeries.X : R⟦X⟧)) * invQ1 = 1 := by
    have hq1 : qPoch_series R 1 = 1 - PowerSeries.X := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, qPoch_series_succ, qPoch_series_zero, one_mul, pow_one]
    rw [← hq1, ← coe_qPoch_unit]; exact (qPoch_unit R 1).mul_inv
  rw [S1_series_def, S2_series_def, S3a_series_def, S4a_series_def, S4b_series_def,
    S3a_series_def]
  change 1 + 2 * (H_series R - 1) + (G_r_series R r - 1) +
        2 * (H_series R - 1) * (G_r_series R r - 1) +
        (H_series R * ((2 * PowerSeries.X - 1) * invQ1) + 1 + S3b_series R r) +
        (G_r_series R r - 1) * (H_series R * ((2 * PowerSeries.X - 1) * invQ1) + 1) +
        ((H_series R ^ 2 - H_series R * G_r_series R r) * invQ1 - S3b_series R r) =
      H_series R ^ 2 * invQ1
  have hgrp : 1 + 2 * (H_series R - 1) + (G_r_series R r - 1) +
        2 * (H_series R - 1) * (G_r_series R r - 1) +
        (H_series R * ((2 * PowerSeries.X - 1) * invQ1) + 1 + S3b_series R r) +
        (G_r_series R r - 1) * (H_series R * ((2 * PowerSeries.X - 1) * invQ1) + 1) +
        ((H_series R ^ 2 - H_series R * G_r_series R r) * invQ1 - S3b_series R r) -
      H_series R ^ 2 * invQ1 =
      2 * H_series R * G_r_series R r * (1 - (1 - PowerSeries.X) * invQ1) := by ring
  exact sub_eq_zero.mp (hgrp.trans (by rw [hinvQ1, sub_self, mul_zero]))

/-- **Theorem `\ref{main}`**: for every commutative ring `R` and integer $r \ge 2$, the generating
series of $\mathcal{F}_r(n)$ equals $\frac{\mathbf{H}^2}{1 - q}$, whence $F_r(n) = F_s(n)$ for
all $r, s \ge 2$ and equals the number of partitions of $n$ in which $1$ may appear in $3$ colors
while parts $\ge 2$ appear in $2$ colors. -/
theorem theorem_main (R : Type*) [CommRing R] {r : ℕ} (hr : 2 ≤ r) :
    F_r_series R r = H_series R ^ 2 * (((qPoch_unit R 1)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
  have h1 : F_r_series R r =
      S1_series R r + S2_series R r + (S3a_series R + S3b_series R r) +
        S4a_series R r + S4b_series R r := by
    rw [F_r_series_eq_sum_types, type1_genFun R hr, type2_genFun R hr, type3a_genFun R,
      type3b_genFun R hr, lemma_S4i R hr, prop_S4ii R hr]
    ring
  exact h1.trans (remark_S3b_unneeded R r)

/-- **Theorem `\ref{th-frn}`**: for all $n \in \mathbb{N}$ and all integers $r, s \ge 2$,
$F_r(n) = F_s(n)$, and this common value equals `twoThreeColorCount n` (the number of partitions of
$n$ in which the part $1$ may appear in $3$ colors while all other positive integers may appear in
$2$ colors). -/
theorem theorem_th_frn {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (n : ℕ) :
    F_card r n = F_card s n ∧ F_card r n = twoThreeColorCount n := by
  have htwo : PowerSeries.mk (fun k ↦ (twoThreeColorCount k : ℤ)) =
      H_series ℤ ^ 2 * (((qPoch_unit ℤ 1)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
    let δ : ℕ → ℕ := fun m ↦ if m = 1 then 1 else 0
    have hsum : twoThreeColorWeight = fun m ↦ (1 + 1) + δ m := by
      ext m; rw [twoThreeColorWeight_def]; dsimp only [δ]; split_ifs <;> omega
    have hδ : PowerSeries.weightedPartitionSeries ℤ δ =
        (((qPoch_unit ℤ 1)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
      refine PowerSeries.ext fun k ↦ ?_
      rw [PowerSeries.coeff_weightedPartitionSeries_eq_coeff_prod δ (Nat.le_max_left k 1)]
      have hprod : (∏ m ∈ Finset.range (max k 1),
          (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)⁻¹ ^ δ (m + 1) :
            ℤ⟦X⟧ˣ) : ℤ⟦X⟧)) =
          (((PowerSeries.oneSubXPowUnit ℤ 1 one_ne_zero)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
        rw [Finset.prod_eq_single 0]
        · simp [δ]
        · intro m _ hm0; simp [δ, hm0]
        · intro h0
          exact absurd (Finset.mem_range.mpr (lt_of_lt_of_le Nat.one_pos (le_max_right k 1))) h0
      have hunit_eq : PowerSeries.oneSubXPowUnit ℤ 1 one_ne_zero = qPoch_unit ℤ 1 := by
        ext; simp [qPoch_series_succ, qPoch_series_zero]
      rw [hprod, hunit_eq]
    calc PowerSeries.mk (fun k ↦ (twoThreeColorCount k : ℤ))
        = PowerSeries.weightedPartitionSeries ℤ twoThreeColorWeight := by
          ext k; simp [twoThreeColorCount_def]
      _ = H_series ℤ ^ 2 * (((qPoch_unit ℤ 1)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
          rw [hsum, PowerSeries.weightedPartitionSeries_add,
            PowerSeries.weightedPartitionSeries_add,
            PowerSeries.weightedPartitionSeries_const_one, ← H_series_def, sq, hδ]
  have hr_eq := congrArg (PowerSeries.coeff n) (theorem_main ℤ hr)
  have hs_eq := congrArg (PowerSeries.coeff n) (theorem_main ℤ hs)
  have ht_eq := congrArg (PowerSeries.coeff n) htwo
  rw [coeff_F_r_series] at hr_eq hs_eq
  rw [PowerSeries.coeff_mk] at ht_eq
  have h1 : (F_card r n : ℤ) = (F_card s n : ℤ) := hr_eq.trans hs_eq.symm
  have h2 : (F_card r n : ℤ) = (twoThreeColorCount n : ℤ) := hr_eq.trans ht_eq.symm
  exact ⟨Nat.cast_injective h1, Nat.cast_injective h2⟩

/-- Unconditional equality between the combinatorial partition generating series
`F_r_series ℤ r` and the $A_{r-1}$ arc Hilbert–Poincaré series `AHP_series K r` over any field
`K` and $r \ge 2$ (providing generating-series evidence for `Conj_InitialIdeal` in char. `0`). -/
theorem F_r_series_eq_AHP (K : Type*) [Field K] {r : ℕ} (hr : 2 ≤ r) :
    F_r_series ℤ r = AHP_series K r :=
  (theorem_main ℤ hr).trans (theorem_RDP K hr).symm

end Papers.arxiv_2601_12048
