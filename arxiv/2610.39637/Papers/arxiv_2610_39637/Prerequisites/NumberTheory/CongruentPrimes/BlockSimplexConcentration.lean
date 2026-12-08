module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, Yong Su, "Solutions to several
   problems on infinite sumset configurations", arXiv:2610.39637 (v1),
   https://arxiv.org/abs/2610.39637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39637.Prerequisites.NumberTheory.CongruentPrimes.BlockSimplexBox

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Multi-Block Simplex Concentration and Two-Point Projection Bounds

This module proves uniform multi-block concentration, coordinatewise diagonal lower bounds, and
two-point completed upper-sieve second-moment bounds for `Nat.blockSimplexWeight` with dyadic
cutoffs `Nat.blockCutoff M R_base` under standard Lean axioms.

## Main declarations

* `Nat.exists_blockSimplexWeight_concentration`: uniform multi-block concentration theorem giving
  $D_{\mathrm{blk}} \ge c_{\mathrm{vol}} L_{\mathrm{all}}^{d + 1}$, coordinatewise diagonal lower
  bounds $k_{b_0} N_{\mathrm{diag}}(j) \ge \frac{1}{6000} L_{\mathrm{all}} D_{\mathrm{blk}}$, and
  two-point upper-sieve second-moment bounds $\le (5 / k_{b_0}^2) D_{\mathrm{blk}}$.
-/

public section

namespace Nat

private lemma sum_piFinset_prod_dep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Finset ℕ) (w : ι → ℕ → ℝ) :
    (∑ u ∈ Fintype.piFinset S, ∏ l : ι, w l (u l)) = ∏ l : ι, ∑ a ∈ S l, w l a := by
  classical
  set S_all : Finset ℕ := Finset.univ.biUnion S
  let g : ι → ℕ → ℝ := fun l a ↦ if a ∈ S l then w l a else 0
  have hsub : Fintype.piFinset S ⊆ Fintype.piFinset (fun _ : ι ↦ S_all) := by
    intro u hu
    rw [Fintype.mem_piFinset] at hu ⊢
    intro l
    exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, hu l⟩
  have hlhs : (∑ u ∈ Fintype.piFinset S, ∏ l : ι, w l (u l)) =
      ∑ u ∈ Fintype.piFinset (fun _ : ι ↦ S_all), ∏ l : ι, g l (u l) := by
    calc ∑ u ∈ Fintype.piFinset S, ∏ l : ι, w l (u l)
        = ∑ u ∈ Fintype.piFinset S, ∏ l : ι, g l (u l) :=
          Finset.sum_congr rfl fun u hu ↦ Finset.prod_congr rfl fun l _ ↦ by
            simp [g, Fintype.mem_piFinset.mp hu l]
      _ = ∑ u ∈ Fintype.piFinset (fun _ : ι ↦ S_all), ∏ l : ι, g l (u l) := by
          refine Finset.sum_subset hsub fun u _ hnot ↦ ?_
          rw [Fintype.mem_piFinset] at hnot
          push Not at hnot
          rcases hnot with ⟨l, hl⟩
          exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [g, hl])
  have hrhs : (∏ l : ι, ∑ a ∈ S l, w l a) = ∏ l : ι, ∑ a ∈ S_all, g l a := by
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    have hSl : S l ⊆ S_all := fun a ha ↦ Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, ha⟩
    calc ∑ a ∈ S l, w l a
        = ∑ a ∈ S l, g l a :=
          Finset.sum_congr rfl fun a ha ↦ by simp [g, ha]
      _ = ∑ a ∈ S_all, g l a :=
          Finset.sum_subset hSl fun a _ hna ↦ by simp [g, hna]
  rw [hlhs, hrhs, Finset.sum_prod_piFinset]

private lemma finset_sum_union_le {α : Type*} [DecidableEq α] (s₁ s₂ : Finset α) {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ (∑ x ∈ s₁, f x) + ∑ x ∈ s₂, f x := by
  have h1 := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have h2 : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x := Finset.sum_nonneg fun x _ ↦ hf x
  linarith

private lemma finset_sum_biUnion_le {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (finset_sum_union_le (t a) (s.biUnion t) hf).trans (add_le_add_right ih _)


private lemma prod_coord_eq_prod_block {M : ℕ} (hM : 1 ≤ M) (f : Fin M → ℝ) :
    (∏ l : Fin (blockDim M + 1), f ((blockCoordEquiv hM).symm l).1) =
      ∏ b : Fin M, (f b) ^ (blockSize b.1) := by
  rw [← Fintype.prod_equiv (blockCoordEquiv hM)
    (fun p : Σ b : Fin M, Fin (blockSize b.1) ↦ f p.1)
    (fun l : Fin (blockDim M + 1) ↦ f ((blockCoordEquiv hM).symm l).1)
    (fun p ↦ by simp)]
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  calc (∏ y : Fin (blockSize b.1), f (⟨b, y⟩ : Σ b' : Fin M, Fin (blockSize b'.1)).1)
      = ∏ _y : Fin (blockSize b.1), f b := Finset.prod_congr rfl fun _ _ ↦ rfl
    _ = (f b) ^ (blockSize b.1) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma prod_block_coord_eq {M : ℕ} (hM : 1 ≤ M) (g : Fin (blockDim M + 1) → ℝ) :
    (∏ l : Fin (blockDim M + 1), g l) =
      ∏ b : Fin M, ∏ i : Fin (blockSize b.1), g (blockCoordIndex M b i) := by
  rw [← Fintype.prod_equiv (blockCoordEquiv hM)
    (fun p : Σ b : Fin M, Fin (blockSize b.1) ↦ g (blockCoordIndex M p.1 p.2))
    g (fun p ↦ by simp only [blockCoordEquiv_apply]), Fintype.prod_sigma]

private lemma step_weight_block_prod_eq_zero_of_not_box {M W R_base : ℕ} (hM : 1 ≤ M)
    (_hR_base : 2 ≤ R_base) {u : Fin (blockDim M + 1) → ℕ}
    (hnot : ¬ u ∈ Fintype.piFinset (fun l : Fin (blockDim M + 1) ↦
      sqfreeCoprimeFinset W (blockCutoff M R_base ((blockCoordEquiv hM).symm l).1))) :
    blockSimplexWeight M W (blockCutoff M R_base) u = 0 := by
  by_contra hne
  obtain ⟨_, _, hsq, hcop, _, hblock_lt⟩ := blockSimplexWeight_support hne
  apply hnot
  rw [Fintype.mem_piFinset]
  intro l
  obtain ⟨⟨b, i⟩, rfl⟩ := (blockCoordEquiv hM).surjective l
  have hmem_dvd : u (blockCoordIndex M b i) ∣
      ∏ i' : Fin (blockSize b.1), u (blockCoordIndex M b i') :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hfull_dvd : (∏ i' : Fin (blockSize b.1), u (blockCoordIndex M b i')) ∣
      ∏ l' : Fin (blockDim M + 1), u l' := by
    have h1 : (∏ l' : Fin (blockDim M + 1), u l') =
        ∏ b' : Fin M, ∏ i' : Fin (blockSize b'.1), u (blockCoordIndex M b' i') := by
      rw [← Fintype.prod_equiv (blockCoordEquiv hM)
        (fun p : Σ b' : Fin M, Fin (blockSize b'.1) ↦ u (blockCoordIndex M p.1 p.2))
        u (fun p ↦ by simp only [blockCoordEquiv_apply]), Fintype.prod_sigma]
    rw [h1]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ b)
  have hdvd : u (blockCoordIndex M b i) ∣ ∏ l' : Fin (blockDim M + 1), u l' :=
    hmem_dvd.trans hfull_dvd
  have hpos_full : 0 < ∏ l' : Fin (blockDim M + 1), u l' := Nat.pos_of_ne_zero hsq.ne_zero
  have hpos_b : 0 < ∏ i' : Fin (blockSize b.1), u (blockCoordIndex M b i') :=
    Nat.pos_of_dvd_of_pos hfull_dvd hpos_full
  have hsq_u : Squarefree (u (blockCoordIndex M b i)) := hsq.squarefree_of_dvd hdvd
  have hpos_u : 1 ≤ u (blockCoordIndex M b i) := Nat.pos_of_ne_zero hsq_u.ne_zero
  have hle_b : u (blockCoordIndex M b i) ≤ blockCutoff M R_base b :=
    (Nat.le_of_dvd hpos_b hmem_dvd).trans (hblock_lt b).le
  have hcop_u : (u (blockCoordIndex M b i)).Coprime W := hcop.coprime_dvd_left hdvd
  simp only [blockCoordEquiv_apply, blockCoordEquiv_symm_apply]
  exact mem_sqfreeCoprimeFinset_iff.mpr ⟨hpos_u, hle_b, hsq_u, hcop_u⟩

private lemma pairProjectionWeight_le_prod_step {M W R_base : ℕ} (hM : 1 ≤ M)
    (hR_base : 2 ≤ R_base) {b₀ : Fin M} {i₁ i₂ : Fin (blockSize b₀.1)} (hi : i₁ ≠ i₂)
    {r'' : Fin (blockDim M + 1) → ℕ} :
    let R_b := blockCutoff M R_base
    let R_all := blockCutoffProd M R_base
    let ι₁ := blockCoordIndex M b₀ i₁
    let ι₂ := blockCoordIndex M b₀ i₂
    let bcoord : Fin (blockDim M + 1) → Fin M := fun l ↦ ((blockCoordEquiv hM).symm l).1
    pairProjectionWeight W R_all ι₁ ι₂ (blockSimplexWeight M W R_b) r'' ≤
      (simplexMu1 W (blockSize b₀.1) (R_b b₀)) ^ 2 *
        ∏ l ∈ (Finset.univ.erase ι₁).erase ι₂,
          simplexStepWeight (blockSize (bcoord l).1) (R_b (bcoord l)) (r'' l) := by
  intro R_b R_all ι₁ ι₂ bcoord
  have hι : ι₁ ≠ ι₂ := fun heq ↦ hi (by
    have h1 : (⟨b₀, i₁⟩ : Σ b : Fin M, Fin (blockSize b.1)) = ⟨b₀, i₂⟩ := by
      have := congrArg (blockCoordEquiv hM).symm heq
      simpa only [ι₁, ι₂, blockCoordEquiv_symm_apply] using this
    exact eq_of_heq (Sigma.ext_iff.mp h1).2)
  have hRb_le : R_b b₀ ≤ R_all := blockCutoff_le_blockCutoffProd (by omega : 1 ≤ R_base) b₀
  have hsub_S : sqfreeCoprimeFinset W (R_b b₀) ⊆ sqfreeCoprimeFinset W R_all :=
    sqfreeCoprimeFinset_mono hRb_le
  have hR_b0_2 : 2 ≤ R_b b₀ := hR_base.trans (le_blockCutoff M R_base b₀)
  have hpt : ∀ r₁ r₂ : ℕ,
      blockSimplexWeight M W R_b (pairTuple ι₁ ι₂ r'' r₁ r₂) ≤
        simplexStepWeight (blockSize b₀.1) (R_b b₀) r₁ *
          simplexStepWeight (blockSize b₀.1) (R_b b₀) r₂ *
          ∏ l ∈ (Finset.univ.erase ι₁).erase ι₂,
            simplexStepWeight (blockSize (bcoord l).1) (R_b (bcoord l)) (r'' l) := by
    intro r₁ r₂
    have hprod_step := blockSimplexWeight_le_prod_step M W R_b (pairTuple ι₁ ι₂ r'' r₁ r₂)
    have hrew : (∏ b : Fin M, ∏ i : Fin (blockSize b.1),
          simplexStepWeight (blockSize b.1) (R_b b)
            (pairTuple ι₁ ι₂ r'' r₁ r₂ (blockCoordIndex M b i))) =
        ∏ l : Fin (blockDim M + 1),
          simplexStepWeight (blockSize (bcoord l).1) (R_b (bcoord l))
            (pairTuple ι₁ ι₂ r'' r₁ r₂ l) := by
      rw [prod_block_coord_eq hM]
      refine Finset.prod_congr rfl fun b _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [bcoord, blockCoordEquiv_symm_apply]
    have hsplit_ι : (∏ l : Fin (blockDim M + 1),
          simplexStepWeight (blockSize (bcoord l).1) (R_b (bcoord l))
            (pairTuple ι₁ ι₂ r'' r₁ r₂ l)) =
        simplexStepWeight (blockSize b₀.1) (R_b b₀) r₁ *
          simplexStepWeight (blockSize b₀.1) (R_b b₀) r₂ *
          ∏ l ∈ (Finset.univ.erase ι₁).erase ι₂,
            simplexStepWeight (blockSize (bcoord l).1) (R_b (bcoord l)) (r'' l) := by
      have hι₂_mem : ι₂ ∈ (Finset.univ : Finset (Fin (blockDim M + 1))).erase ι₁ :=
        Finset.mem_erase.mpr ⟨hι.symm, Finset.mem_univ ι₂⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ι₁),
        ← Finset.mul_prod_erase (Finset.univ.erase ι₁) _ hι₂_mem]
      have h1 : pairTuple ι₁ ι₂ r'' r₁ r₂ ι₁ = r₁ := by
        simp [pairTuple_def, Function.update_of_ne hι]
      have h2 : pairTuple ι₁ ι₂ r'' r₁ r₂ ι₂ = r₂ := by
        simp [pairTuple_def]
      have hb1 : bcoord ι₁ = b₀ := by simp [bcoord, ι₁, blockCoordEquiv_symm_apply]
      have hb2 : bcoord ι₂ = b₀ := by simp [bcoord, ι₂, blockCoordEquiv_symm_apply]
      rw [h1, h2, hb1, hb2]
      have hrest : ∏ l ∈ (Finset.univ.erase ι₁).erase ι₂,
          simplexStepWeight (blockSize (bcoord l).1) (R_b (bcoord l))
            (pairTuple ι₁ ι₂ r'' r₁ r₂ l) =
          ∏ l ∈ (Finset.univ.erase ι₁).erase ι₂,
            simplexStepWeight (blockSize (bcoord l).1) (R_b (bcoord l)) (r'' l) :=
        Finset.prod_congr rfl fun l hl ↦ by
          have hl2 := (Finset.mem_erase.mp hl).1
          have hl1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
          simp [pairTuple_def, hl1, hl2]
      rw [hrest]; ring
    exact hprod_step.trans_eq (hrew.trans hsplit_ι)
  set P_rest := ∏ l ∈ (Finset.univ.erase ι₁).erase ι₂,
    simplexStepWeight (blockSize (bcoord l).1) (R_b (bcoord l)) (r'' l)
  let w₀ : ℕ → ℝ := fun a ↦ simplexStepWeight (blockSize b₀.1) (R_b b₀) a / (a.totient : ℝ)
  have hsum_cut : ∑ a ∈ sqfreeCoprimeFinset W R_all, w₀ a =
      simplexMu1 W (blockSize b₀.1) (R_b b₀) := by
    rw [simplexMu1_def]
    symm
    refine Finset.sum_subset hsub_S fun a haS ha_not ↦ ?_
    rcases mem_sqfreeCoprimeFinset_iff.mp haS with ⟨ha1, _, hasq, hacop⟩
    have hgt : R_b b₀ < a := by
      by_contra hle
      exact ha_not (mem_sqfreeCoprimeFinset_iff.mpr ⟨ha1, not_lt.mp hle, hasq, hacop⟩)
    rw [simplexStepWeight_eq_zero_of_le (eight_le_blockSize b₀.1) hR_b0_2 hgt.le, zero_div]
  rw [pairProjectionWeight_def]
  calc ∑ r₁ ∈ sqfreeCoprimeFinset W R_all, ∑ r₂ ∈ sqfreeCoprimeFinset W R_all,
        blockSimplexWeight M W R_b (pairTuple ι₁ ι₂ r'' r₁ r₂) /
          ((r₁.totient : ℝ) * (r₂.totient : ℝ))
      ≤ ∑ r₁ ∈ sqfreeCoprimeFinset W R_all, ∑ r₂ ∈ sqfreeCoprimeFinset W R_all,
          w₀ r₁ * w₀ r₂ * P_rest := by
        refine Finset.sum_le_sum fun r₁ _ ↦ Finset.sum_le_sum fun r₂ _ ↦ ?_
        calc blockSimplexWeight M W R_b (pairTuple ι₁ ι₂ r'' r₁ r₂) /
                ((r₁.totient : ℝ) * (r₂.totient : ℝ))
            ≤ (simplexStepWeight (blockSize b₀.1) (R_b b₀) r₁ *
                simplexStepWeight (blockSize b₀.1) (R_b b₀) r₂ * P_rest) /
                ((r₁.totient : ℝ) * (r₂.totient : ℝ)) :=
              div_le_div_of_nonneg_right (hpt r₁ r₂) (by positivity)
          _ = w₀ r₁ * w₀ r₂ * P_rest := by dsimp [w₀]; ring
    _ = ∑ r₁ ∈ sqfreeCoprimeFinset W R_all,
          (w₀ r₁ * ∑ r₂ ∈ sqfreeCoprimeFinset W R_all, w₀ r₂) * P_rest := by
        refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = (∑ r₁ ∈ sqfreeCoprimeFinset W R_all, w₀ r₁) *
          (∑ r₂ ∈ sqfreeCoprimeFinset W R_all, w₀ r₂) * P_rest := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
    _ = (simplexMu1 W (blockSize b₀.1) (R_b b₀)) ^ 2 * P_rest := by
        rw [hsum_cut, sq]


private lemma blockSimplexWeight_diag_ge {M B₀ W R_base : ℕ} (hM : 1 ≤ M)
    (hB₀ : max (100 * (blockDim M + 1) ^ 2) (1600 * (blockDim M + 1)) ≤ B₀)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W) (hR_base : 2 ≤ R_base)
    (hmom : ∀ b : Fin M,
      0 < simplexMu2 W (blockSize b.1) (blockCutoff M R_base b) ∧
      simplexMuLog W (blockSize b.1) (blockCutoff M R_base b) ≤
        (1 / (4 * (blockSize b.1 : ℝ))) * simplexMu2 W (blockSize b.1) (blockCutoff M R_base b))
    (b₀ : Fin M) (i₀ : Fin (blockSize b₀.1)) :
    let R_b := blockCutoff M R_base
    let R_all := blockCutoffProd M R_base
    let j := blockCoordIndex M b₀ i₀
    let Pbox := ∏ b : Fin M, (simplexMu2 W (blockSize b.1) (R_b b)) ^ (blockSize b.1)
    (1 / 8 : ℝ) * (simplexMu1 W (blockSize b₀.1) (R_b b₀)) ^ 2 *
        (Pbox / simplexMu2 W (blockSize b₀.1) (R_b b₀)) ≤
      ∑ u' ∈ Fintype.piFinset (fun _ : Fin (blockDim M) ↦ sqfreeCoprimeFinset W R_all),
        (1 / ∏ i : Fin (blockDim M), ((u' i).totient : ℝ)) *
          (∑ r₀ ∈ sqfreeCoprimeFinset W R_all,
            blockSimplexWeight M W R_b (j.insertNth r₀ u') / (r₀.totient : ℝ)) ^ 2 := by
  classical
  intro R_b R_all j Pbox
  let bcoord : Fin (blockDim M + 1) → Fin M := fun l ↦ ((blockCoordEquiv hM).symm l).1
  let k₀ := blockSize b₀.1
  let S₀ := sqfreeCoprimeFinset W (R_b b₀)
  let S' : Fin (blockDim M) → Finset ℕ :=
    fun i ↦ sqfreeCoprimeFinset W (R_b (bcoord (j.succAbove i)))
  let w' : Fin (blockDim M) → ℕ → ℝ := fun i a ↦
    (simplexStepWeight (blockSize (bcoord (j.succAbove i)).1)
      (R_b (bcoord (j.succAbove i))) a) ^ 2 / (a.totient : ℝ)
  obtain ⟨Good', hGood'_sub, hGood'_prop, hGood'_mass⟩ :=
    exists_blockSimplexGood_subset hM j.succAbove Fin.succAbove_right_injective hB₀ hW_primes
      hR_base hmom (cutoff := 1 / 32) le_rfl
  have hB₀_6400 : 6400 ≤ B₀ := by
    have hK8 : 8 ≤ blockDim M + 1 := by
      rw [blockDim_add_one hM]; exact eight_le_factorialBlockStart_blockSize hM
    have h64 : 64 ≤ (blockDim M + 1) ^ 2 := (by norm_num : 64 = 8 ^ 2).symm ▸
      Nat.pow_le_pow_left hK8 2
    exact (by omega : 6400 ≤ 100 * (blockDim M + 1) ^ 2).trans ((le_max_left _ _).trans hB₀)
  have hPbox_split :
      (∏ i : Fin (blockDim M), ∑ a ∈ S' i, w' i a) =
        Pbox / simplexMu2 W k₀ (R_b b₀) := by
    have hfull : (∏ l : Fin (blockDim M + 1),
        simplexMu2 W (blockSize (bcoord l).1) (R_b (bcoord l))) = Pbox :=
      prod_coord_eq_prod_block hM fun b ↦ simplexMu2 W (blockSize b.1) (R_b b)
    rw [Fin.prod_univ_succAbove
      (fun l ↦ simplexMu2 W (blockSize (bcoord l).1) (R_b (bcoord l))) j] at hfull
    have hjb : bcoord j = b₀ := by simp [bcoord, j, blockCoordEquiv_symm_apply]
    have hmu2_pos : 0 < simplexMu2 W k₀ (R_b b₀) := (hmom b₀).1
    have hrest : (∏ i : Fin (blockDim M),
          simplexMu2 W (blockSize (bcoord (j.succAbove i)).1) (R_b (bcoord (j.succAbove i)))) =
        ∏ i : Fin (blockDim M), ∑ a ∈ S' i, w' i a :=
      Finset.prod_congr rfl fun i _ ↦ simplexMu2_def _ _ _
    rw [hjb, hrest] at hfull
    exact (eq_div_iff hmu2_pos.ne').mpr (by rw [← hfull, mul_comm])
  have hGood'_all : Good' ⊆
      Fintype.piFinset (fun _ : Fin (blockDim M) ↦ sqfreeCoprimeFinset W R_all) := by
    intro u' hu'
    rw [Fintype.mem_piFinset]
    intro i
    exact sqfreeCoprimeFinset_mono (blockCutoff_le_blockCutoffProd (by omega) _)
      ((Fintype.mem_piFinset.mp (hGood'_sub hu')) i)
  have hS₀_all : S₀ ⊆ sqfreeCoprimeFinset W R_all :=
    sqfreeCoprimeFinset_mono (blockCutoff_le_blockCutoffProd (by omega) b₀)
  have hR_b0_2 : 2 ≤ R_b b₀ := hR_base.trans (le_blockCutoff M R_base b₀)
  have hinner : ∀ u' ∈ Good',
      (1 / 2 : ℝ) * simplexMu1 W k₀ (R_b b₀) *
          (∏ i : Fin (blockDim M),
            simplexStepWeight (blockSize (bcoord (j.succAbove i)).1)
              (R_b (bcoord (j.succAbove i))) (u' i)) ≤
        ∑ r₀ ∈ sqfreeCoprimeFinset W R_all,
          blockSimplexWeight M W R_b (j.insertNth r₀ u') / (r₀.totient : ℝ) := by
    intro u' hu'
    obtain ⟨hpair', hlog', hpit'⟩ := hGood'_prop u' hu'
    have hu'_mem : ∀ i, u' i ∈ S' i := Fintype.mem_piFinset.mp (hGood'_sub hu')
    have hP'_pos : 0 < ∏ i : Fin (blockDim M), u' i :=
      Finset.prod_pos fun i _ ↦ (mem_sqfreeCoprimeFinset_iff.mp (hu'_mem i)).1
    let G := S₀.filter (fun r₀ ↦ simplexStepWeight k₀ (R_b b₀) r₀ ≠ 0 ∧
      r₀.Coprime (∏ i : Fin (blockDim M), u' i) ∧ primeInvTotientSum r₀ ≤ 1 / 32)
    have hG_sub : G ⊆ sqfreeCoprimeFinset W R_all := (Finset.filter_subset _ _).trans hS₀_all
    have hG_eq : ∀ r₀ ∈ G, blockSimplexWeight M W R_b (j.insertNth r₀ u') =
        simplexStepWeight k₀ (R_b b₀) r₀ *
          ∏ i : Fin (blockDim M),
            simplexStepWeight (blockSize (bcoord (j.succAbove i)).1)
              (R_b (bcoord (j.succAbove i))) (u' i) := by
      intro r₀ hr₀
      rcases Finset.mem_filter.mp hr₀ with ⟨hr₀S, hr₀_ne, hr₀_cop, hr₀_pit⟩
      let u : Fin (blockDim M + 1) → ℕ := j.insertNth r₀ u'
      have hjb : bcoord j = b₀ := by simp [bcoord, j, blockCoordEquiv_symm_apply]
      have hmem_u : ∀ l : Fin (blockDim M + 1),
          u l ∈ sqfreeCoprimeFinset W (R_b (bcoord l)) := by
        intro l
        by_cases hl : l = j
        · subst hl; simpa only [u, hjb, Fin.insertNth_apply_same] using hr₀S
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hl
          simpa only [u, Fin.insertNth_apply_succAbove] using hu'_mem i
      have hpair_u : Pairwise (fun l₁ l₂ ↦ (u l₁).Coprime (u l₂)) := by
        intro l₁ l₂ hne
        by_cases h1 : l₁ = j
        · subst h1
          obtain ⟨i₂, rfl⟩ := Fin.exists_succAbove_eq hne.symm
          simpa [u] using hr₀_cop.coprime_dvd_right (Finset.dvd_prod_of_mem u' (Finset.mem_univ i₂))
        · obtain ⟨i₁, rfl⟩ := Fin.exists_succAbove_eq h1
          by_cases h2 : l₂ = j
          · subst h2
            simpa [u] using (hr₀_cop.coprime_dvd_right
              (Finset.dvd_prod_of_mem u' (Finset.mem_univ i₁))).symm
          · obtain ⟨i₂, rfl⟩ := Fin.exists_succAbove_eq h2
            have hi : i₁ ≠ i₂ := fun heq ↦ hne (congrArg j.succAbove heq)
            simpa [u] using hpair' hi
      have hlog_u : ∀ b : Fin M,
          (∑ l ∈ Finset.univ.filter (fun l ↦ bcoord l = b),
            Real.log (u l : ℝ) / Real.log (R_b b : ℝ)) < 1 := by
        intro b
        have hsplit : (∑ l ∈ Finset.univ.filter (fun l ↦ bcoord l = b),
            Real.log (u l : ℝ) / Real.log (R_b b : ℝ)) =
            (if bcoord j = b then Real.log (r₀ : ℝ) / Real.log (R_b b : ℝ) else 0) +
            ∑ i ∈ Finset.univ.filter (fun i : Fin (blockDim M) ↦ bcoord (j.succAbove i) = b),
              Real.log (u' i : ℝ) / Real.log (R_b b : ℝ) := by
          rw [Finset.sum_filter, Fin.sum_univ_succAbove _ j, Finset.sum_filter]
          simp [u]
        have hhead_lt : (if bcoord j = b then Real.log (r₀ : ℝ) / Real.log (R_b b : ℝ) else 0) <
            1 / 4 := by
          split_ifs with hb
          · subst hb
            rw [hjb]
            have hrat := simplexStepWeight_log_ratio_le (eight_le_blockSize b₀.1) hR_b0_2 hr₀_ne
            have h4_nat : 4 ≤ 2 ^ (b₀.1 + 2) := by
              have h2 := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 2 ≤ b₀.1 + 2)
              omega
            have hlogk : (4 : ℝ) ≤ Real.log (k₀ : ℝ) := by
              have h1 := pow_two_le_log_blockSize b₀.1
              have h4 : (4 : ℝ) ≤ ((2 ^ (b₀.1 + 2) : ℕ) : ℝ) := by exact_mod_cast h4_nat
              exact h4.trans h1
            have h140 : 1 / (40 * Real.log (k₀ : ℝ)) ≤ 1 / 160 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
            linarith
          · norm_num
        linarith [hlog' b]
      have hpit_u : (∑ l : Fin (blockDim M + 1), primeInvTotientSum (u l)) ≤ 1 / 16 := by
        rw [Fin.sum_univ_succAbove _ j]
        simp only [u, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        linarith
      change blockSimplexWeight M W R_b u = _
      rw [blockSimplexWeight_eq_prod_step_of_good hM hR_base hmem_u hpair_u hlog_u hpit_u,
        Fin.prod_univ_succAbove _ j]
      simp [u, bcoord, hjb, k₀, R_b]
    have hG_mass : (1 / 2 : ℝ) * simplexMu1 W k₀ (R_b b₀) ≤
        ∑ r₀ ∈ G, simplexStepWeight k₀ (R_b b₀) r₀ / (r₀.totient : ℝ) := by
      let f₀ : ℕ → ℝ := fun a ↦ simplexStepWeight k₀ (R_b b₀) a / (a.totient : ℝ)
      have hf₀_nn : ∀ a, 0 ≤ f₀ a := fun a ↦
        div_nonneg (simplexStepWeight_nonneg _ _ a) (Nat.cast_nonneg _)
      have hmu1_eq : simplexMu1 W k₀ (R_b b₀) = ∑ a ∈ S₀, f₀ a := simplexMu1_def W k₀ (R_b b₀)
      let B_cop := S₀.filter (fun r₀ ↦ ¬ r₀.Coprime (∏ i : Fin (blockDim M), u' i))
      let B_pit := S₀.filter (fun r₀ ↦ (1 / 32 : ℝ) < primeInvTotientSum r₀)
      have hcov : S₀ ⊆ G ∪ (B_cop ∪ B_pit) ∪
          S₀.filter (fun r₀ ↦ simplexStepWeight k₀ (R_b b₀) r₀ = 0) := by
        intro r₀ hr₀
        by_cases hz : simplexStepWeight k₀ (R_b b₀) r₀ = 0
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr₀, hz⟩)
        · by_cases hc : r₀.Coprime (∏ i : Fin (blockDim M), u' i)
          · by_cases hp : primeInvTotientSum r₀ ≤ 1 / 32
            · exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨hr₀, hz, hc, hp⟩))
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr₀, lt_of_not_ge hp⟩)))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr₀, hc⟩)))
      have hB_cop_sub : B_cop ⊆ (∏ i : Fin (blockDim M), u' i).primeFactors.biUnion
          (fun p ↦ S₀.filter (p ∣ ·)) := by
        intro r₀ hr₀
        rcases Finset.mem_filter.mp hr₀ with ⟨hr₀S, hncop⟩
        obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd
          (by rwa [ne_eq, ← Nat.coprime_iff_gcd_eq_one])
        exact Finset.mem_biUnion.mpr ⟨p, Nat.mem_primeFactors.mpr
          ⟨hp, hdvd.trans (Nat.gcd_dvd_right _ _), hP'_pos.ne'⟩,
          Finset.mem_filter.mpr ⟨hr₀S, hdvd.trans (Nat.gcd_dvd_left _ _)⟩⟩
      have hB_cop_le : ∑ r₀ ∈ B_cop, f₀ r₀ ≤ (1 / 32 : ℝ) * simplexMu1 W k₀ (R_b b₀) := by
        calc ∑ r₀ ∈ B_cop, f₀ r₀
            ≤ ∑ r₀ ∈ (∏ i : Fin (blockDim M), u' i).primeFactors.biUnion
                (fun p ↦ S₀.filter (p ∣ ·)), f₀ r₀ :=
              Finset.sum_le_sum_of_subset_of_nonneg hB_cop_sub fun _ _ _ ↦ hf₀_nn _
          _ ≤ ∑ p ∈ (∏ i : Fin (blockDim M), u' i).primeFactors,
                ∑ r₀ ∈ S₀.filter (p ∣ ·), f₀ r₀ :=
              finset_sum_biUnion_le _ _ hf₀_nn
          _ ≤ ∑ p ∈ (∏ i : Fin (blockDim M), u' i).primeFactors,
                (p.totient : ℝ)⁻¹ * simplexMu1 W k₀ (R_b b₀) := by
              refine Finset.sum_le_sum fun p hp ↦ ?_
              rw [hmu1_eq]
              exact sum_sqfreeCoprimeFinset_dvd_le (Nat.prime_of_mem_primeFactors hp)
                (fun _ ↦ simplexStepWeight_nonneg _ _ _) fun u₁ u₂ hu₁ hu ↦
                simplexStepWeight_antitone hu₁ hu hR_b0_2
          _ = primeInvTotientSum (∏ i : Fin (blockDim M), u' i) * simplexMu1 W k₀ (R_b b₀) := by
              rw [← Finset.sum_mul, primeInvTotientSum_def]
          _ ≤ (1 / 32 : ℝ) * simplexMu1 W k₀ (R_b b₀) := by
              have hmu1_nn : 0 ≤ simplexMu1 W k₀ (R_b b₀) := by
                rw [hmu1_eq]; exact Finset.sum_nonneg fun _ _ ↦ hf₀_nn _
              exact mul_le_mul_of_nonneg_right
                ((primeInvTotientSum_prod_le_sum Finset.univ u').trans hpit') hmu1_nn
      have hB_pit_le : ∑ r₀ ∈ B_pit, f₀ r₀ ≤ (1 / 32 : ℝ) * simplexMu1 W k₀ (R_b b₀) := by
        have hmu1_nn : 0 ≤ simplexMu1 W k₀ (R_b b₀) := by
          rw [hmu1_eq]; exact Finset.sum_nonneg fun _ _ ↦ hf₀_nn _
        have h1d := sum_sqfreeCoprimeFinset_primeInvTotientSum_mul_le (W := W) (R := R_b b₀)
          (g := simplexStepWeight k₀ (R_b b₀)) (by omega : 3 ≤ B₀) hW_primes
          (fun _ ↦ simplexStepWeight_nonneg _ _ _)
          fun u₁ u₂ hu₁ hu ↦ simplexStepWeight_antitone hu₁ hu hR_b0_2
        rw [← hmu1_eq] at h1d
        have hmk : (1 / 32 : ℝ) * ∑ r₀ ∈ B_pit, f₀ r₀ ≤
            (2 / ((B₀ : ℝ) - 1)) * simplexMu1 W k₀ (R_b b₀) :=
          calc (1 / 32 : ℝ) * ∑ r₀ ∈ B_pit, f₀ r₀
              = ∑ r₀ ∈ B_pit, (1 / 32 : ℝ) * f₀ r₀ := Finset.mul_sum _ _ _
            _ ≤ ∑ r₀ ∈ B_pit, primeInvTotientSum r₀ * f₀ r₀ :=
                Finset.sum_le_sum fun r₀ hr₀ ↦
                  mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hr₀).2.le (hf₀_nn r₀)
            _ ≤ ∑ r₀ ∈ S₀, primeInvTotientSum r₀ * f₀ r₀ :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun r₀ _ _ ↦
                  mul_nonneg (primeInvTotientSum_nonneg r₀) (hf₀_nn r₀)
            _ ≤ (2 / ((B₀ : ℝ) - 1)) * simplexMu1 W k₀ (R_b b₀) := h1d
        have hB₀_64 : 64 / ((B₀ : ℝ) - 1) ≤ 1 / 32 := by
          have hB₀R : (6400 : ℝ) ≤ B₀ := by exact_mod_cast hB₀_6400
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        calc ∑ r₀ ∈ B_pit, f₀ r₀
            = 32 * ((1 / 32 : ℝ) * ∑ r₀ ∈ B_pit, f₀ r₀) := by ring
          _ ≤ 32 * ((2 / ((B₀ : ℝ) - 1)) * simplexMu1 W k₀ (R_b b₀)) :=
              mul_le_mul_of_nonneg_left hmk (by norm_num)
          _ = (64 / ((B₀ : ℝ) - 1)) * simplexMu1 W k₀ (R_b b₀) := by ring
          _ ≤ (1 / 32 : ℝ) * simplexMu1 W k₀ (R_b b₀) :=
              mul_le_mul_of_nonneg_right hB₀_64 hmu1_nn
      have hz_sum : ∑ r₀ ∈ S₀.filter (fun r₀ ↦ simplexStepWeight k₀ (R_b b₀) r₀ = 0), f₀ r₀ = 0 :=
        Finset.sum_eq_zero fun r₀ hr₀ ↦ by simp [f₀, (Finset.mem_filter.mp hr₀).2]
      have hsum_cov : simplexMu1 W k₀ (R_b b₀) ≤
          (∑ r₀ ∈ G, f₀ r₀) + ((∑ r₀ ∈ B_cop, f₀ r₀) + (∑ r₀ ∈ B_pit, f₀ r₀)) := by
        have h1 := finset_sum_union_le (G ∪ (B_cop ∪ B_pit))
          (S₀.filter (fun r₀ ↦ simplexStepWeight k₀ (R_b b₀) r₀ = 0)) hf₀_nn
        have h2 := finset_sum_union_le G (B_cop ∪ B_pit) hf₀_nn
        have h3 := finset_sum_union_le B_cop B_pit hf₀_nn
        rw [hz_sum, add_zero] at h1
        have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := f₀) hcov fun r₀ _ _ ↦ hf₀_nn r₀
        rw [← hmu1_eq] at hsub
        linarith
      have hmu1_nn : 0 ≤ simplexMu1 W k₀ (R_b b₀) := by
        rw [hmu1_eq]; exact Finset.sum_nonneg fun _ _ ↦ hf₀_nn _
      change (1 / 2 : ℝ) * simplexMu1 W k₀ (R_b b₀) ≤ ∑ r₀ ∈ G, f₀ r₀
      linarith
    have hprod_nn : 0 ≤ ∏ i : Fin (blockDim M),
        simplexStepWeight (blockSize (bcoord (j.succAbove i)).1)
          (R_b (bcoord (j.succAbove i))) (u' i) :=
      Finset.prod_nonneg fun _ _ ↦ simplexStepWeight_nonneg _ _ _
    calc (1 / 2 : ℝ) * simplexMu1 W k₀ (R_b b₀) *
            (∏ i : Fin (blockDim M),
              simplexStepWeight (blockSize (bcoord (j.succAbove i)).1)
                (R_b (bcoord (j.succAbove i))) (u' i))
        ≤ (∑ r₀ ∈ G, simplexStepWeight k₀ (R_b b₀) r₀ / (r₀.totient : ℝ)) *
            (∏ i : Fin (blockDim M),
              simplexStepWeight (blockSize (bcoord (j.succAbove i)).1)
                (R_b (bcoord (j.succAbove i))) (u' i)) :=
          mul_le_mul_of_nonneg_right hG_mass hprod_nn
      _ = ∑ r₀ ∈ G, blockSimplexWeight M W R_b (j.insertNth r₀ u') / (r₀.totient : ℝ) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r₀ hr₀ ↦ ?_
          rw [hG_eq r₀ hr₀]; ring
      _ ≤ ∑ r₀ ∈ sqfreeCoprimeFinset W R_all,
            blockSimplexWeight M W R_b (j.insertNth r₀ u') / (r₀.totient : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hG_sub fun r₀ _ _ ↦
            div_nonneg (blockSimplexWeight_nonneg _ _ _ _) (Nat.cast_nonneg _)
  have houter : (1 / 8 : ℝ) * (simplexMu1 W k₀ (R_b b₀)) ^ 2 *
      (∏ i : Fin (blockDim M), ∑ a ∈ S' i, w' i a) ≤
      ∑ u' ∈ Good',
        (1 / ∏ i : Fin (blockDim M), ((u' i).totient : ℝ)) *
          (∑ r₀ ∈ sqfreeCoprimeFinset W R_all,
            blockSimplexWeight M W R_b (j.insertNth r₀ u') / (r₀.totient : ℝ)) ^ 2 := by
    have hmu1_nn : 0 ≤ simplexMu1 W k₀ (R_b b₀) := by
      rw [simplexMu1_def]; exact Finset.sum_nonneg fun _ _ ↦
        div_nonneg (simplexStepWeight_nonneg _ _ _) (Nat.cast_nonneg _)
    calc (1 / 8 : ℝ) * (simplexMu1 W k₀ (R_b b₀)) ^ 2 *
            (∏ i : Fin (blockDim M), ∑ a ∈ S' i, w' i a)
        = (1 / 4 : ℝ) * (simplexMu1 W k₀ (R_b b₀)) ^ 2 *
            ((1 / 2 : ℝ) * ∏ i : Fin (blockDim M), ∑ a ∈ S' i, w' i a) := by ring
      _ ≤ (1 / 4 : ℝ) * (simplexMu1 W k₀ (R_b b₀)) ^ 2 *
            ∑ u' ∈ Good', ∏ i : Fin (blockDim M), w' i (u' i) := by
          have hgm : (1 / 2 : ℝ) * ∏ i : Fin (blockDim M), ∑ a ∈ S' i, w' i a ≤
              ∑ u' ∈ Good', ∏ i : Fin (blockDim M), w' i (u' i) := by
            dsimp only [S', w']; simpa only using hGood'_mass
          exact mul_le_mul_of_nonneg_left hgm (by positivity)
      _ = ∑ u' ∈ Good',
            (1 / ∏ i : Fin (blockDim M), ((u' i).totient : ℝ)) *
              ((1 / 2 : ℝ) * simplexMu1 W k₀ (R_b b₀) *
                (∏ i : Fin (blockDim M),
                  simplexStepWeight (blockSize (bcoord (j.succAbove i)).1)
                    (R_b (bcoord (j.succAbove i))) (u' i))) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u' _ ↦ ?_
          dsimp [w']
          rw [Finset.prod_div_distrib, Finset.prod_pow]
          ring
      _ ≤ ∑ u' ∈ Good',
            (1 / ∏ i : Fin (blockDim M), ((u' i).totient : ℝ)) *
              (∑ r₀ ∈ sqfreeCoprimeFinset W R_all,
                blockSimplexWeight M W R_b (j.insertNth r₀ u') / (r₀.totient : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun u' hu' ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hlhs_nn : 0 ≤ (1 / 2 : ℝ) * simplexMu1 W k₀ (R_b b₀) *
              (∏ i : Fin (blockDim M),
                simplexStepWeight (blockSize (bcoord (j.succAbove i)).1)
                  (R_b (bcoord (j.succAbove i))) (u' i)) :=
            mul_nonneg (mul_nonneg (by norm_num) hmu1_nn)
              (Finset.prod_nonneg fun _ _ ↦ simplexStepWeight_nonneg _ _ _)
          exact pow_le_pow_left₀ hlhs_nn (hinner u' hu') 2
  rw [hPbox_split] at houter
  exact houter.trans (Finset.sum_le_sum_of_subset_of_nonneg hGood'_all fun _ _ _ ↦ by positivity)

private lemma pairProjectionWeight_sq_sum_le {M W R_base : ℕ} (hM : 1 ≤ M) (hR_base : 2 ≤ R_base)
    {b₀ : Fin M} {i₁ i₂ : Fin (blockSize b₀.1)} (hi : i₁ ≠ i₂)
    (hmu2_pos : 0 < simplexMu2 W (blockSize b₀.1) (blockCutoff M R_base b₀)) :
    let R_b := blockCutoff M R_base
    let R_all := blockCutoffProd M R_base
    let ι₁ := blockCoordIndex M b₀ i₁
    let ι₂ := blockCoordIndex M b₀ i₂
    let SupportRest := (selbergSupportFinset (blockDim M + 1) W R_all).filter
      (fun r'' ↦ r'' ι₁ = 1 ∧ r'' ι₂ = 1)
    let Pbox := ∏ b : Fin M, (simplexMu2 W (blockSize b.1) (R_b b)) ^ (blockSize b.1)
    (∑ r'' ∈ SupportRest,
        (pairProjectionWeight W R_all ι₁ ι₂ (blockSimplexWeight M W R_b) r'') ^ 2 /
          ∏ l : Fin (blockDim M + 1), ((r'' l).totient : ℝ)) ≤
      (simplexMu1 W (blockSize b₀.1) (R_b b₀)) ^ 4 *
        (Pbox / (simplexMu2 W (blockSize b₀.1) (R_b b₀)) ^ 2) := by
  classical
  intro R_b R_all ι₁ ι₂ SupportRest Pbox
  let bcoord : Fin (blockDim M + 1) → Fin M := fun l ↦ ((blockCoordEquiv hM).symm l).1
  have hι : ι₁ ≠ ι₂ := fun heq ↦ hi (by
    have h1 : (⟨b₀, i₁⟩ : Σ b : Fin M, Fin (blockSize b.1)) = ⟨b₀, i₂⟩ := by
      have := congrArg (blockCoordEquiv hM).symm heq
      simpa only [ι₁, ι₂, blockCoordEquiv_symm_apply] using this
    exact eq_of_heq (Sigma.ext_iff.mp h1).2)
  let S_box : Fin (blockDim M + 1) → Finset ℕ := fun l ↦
    if l = ι₁ ∨ l = ι₂ then {1} else sqfreeCoprimeFinset W (R_b (bcoord l))
  let w_box : Fin (blockDim M + 1) → ℕ → ℝ := fun l a ↦
    if l = ι₁ ∨ l = ι₂ then 1
    else (simplexStepWeight (blockSize (bcoord l).1) (R_b (bcoord l)) a) ^ 2 / (a.totient : ℝ)
  let SupportNZ := SupportRest.filter
    (fun r'' ↦ pairProjectionWeight W R_all ι₁ ι₂ (blockSimplexWeight M W R_b) r'' ≠ 0)
  have hNZ_sub : SupportNZ ⊆ Fintype.piFinset S_box := by
    intro r'' hr''
    rcases Finset.mem_filter.mp hr'' with ⟨hr''_rest, hr''_nz⟩
    rcases (Finset.mem_filter.mp hr''_rest).2 with ⟨hr1, hr2⟩
    rw [pairProjectionWeight_def] at hr''_nz
    obtain ⟨r₁, -, hr₁_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr''_nz
    obtain ⟨r₂, -, hr₂_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr₁_nz
    have hy_nz : blockSimplexWeight M W R_b (pairTuple ι₁ ι₂ r'' r₁ r₂) ≠ 0 := fun hz ↦ by
      simp [hz] at hr₂_nz
    have hbox_u : pairTuple ι₁ ι₂ r'' r₁ r₂ ∈ Fintype.piFinset (fun l ↦
        sqfreeCoprimeFinset W (R_b (bcoord l))) := by
      by_contra hnot
      exact hy_nz (step_weight_block_prod_eq_zero_of_not_box hM hR_base hnot)
    rw [Fintype.mem_piFinset] at hbox_u ⊢
    intro l
    dsimp [S_box]
    split_ifs with hl
    · rcases hl with rfl | rfl <;> simp [hr1, hr2]
    · push Not at hl
      have hmem := hbox_u l
      have heq : pairTuple ι₁ ι₂ r'' r₁ r₂ l = r'' l := by
        simp [pairTuple_def, hl.1, hl.2]
      rwa [heq] at hmem
  have hsum_nz :
      (∑ r'' ∈ SupportRest,
          (pairProjectionWeight W R_all ι₁ ι₂ (blockSimplexWeight M W R_b) r'') ^ 2 /
            ∏ l : Fin (blockDim M + 1), ((r'' l).totient : ℝ)) =
        ∑ r'' ∈ SupportNZ,
          (pairProjectionWeight W R_all ι₁ ι₂ (blockSimplexWeight M W R_b) r'') ^ 2 /
            ∏ l : Fin (blockDim M + 1), ((r'' l).totient : ℝ) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun r'' _ hnot ↦ ?_
    have hz : pairProjectionWeight W R_all ι₁ ι₂ (blockSimplexWeight M W R_b) r'' = 0 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨‹_›, hne⟩)
    simp [hz]
  have hpt_le : ∀ r'' ∈ SupportNZ,
      (pairProjectionWeight W R_all ι₁ ι₂ (blockSimplexWeight M W R_b) r'') ^ 2 /
          ∏ l : Fin (blockDim M + 1), ((r'' l).totient : ℝ) ≤
        (simplexMu1 W (blockSize b₀.1) (R_b b₀)) ^ 4 *
          ∏ l : Fin (blockDim M + 1), w_box l (r'' l) := by
    intro r'' hr''
    have hr''_box := Fintype.mem_piFinset.mp (hNZ_sub hr'')
    have hr1 : r'' ι₁ = 1 := by simpa [S_box] using hr''_box ι₁
    have hr2 : r'' ι₂ = 1 := by simpa [S_box] using hr''_box ι₂
    have hF_nn : 0 ≤ pairProjectionWeight W R_all ι₁ ι₂ (blockSimplexWeight M W R_b) r'' := by
      rw [pairProjectionWeight_def]
      exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        div_nonneg (blockSimplexWeight_nonneg _ _ _ _) (by positivity)
    have hF_le := pairProjectionWeight_le_prod_step hM hR_base hi (W := W) (r'' := r'')
    have hsq_le :
        (pairProjectionWeight W R_all ι₁ ι₂ (blockSimplexWeight M W R_b) r'') ^ 2 ≤
          (simplexMu1 W (blockSize b₀.1) (R_b b₀)) ^ 4 *
            (∏ l ∈ (Finset.univ.erase ι₁).erase ι₂,
              simplexStepWeight (blockSize (bcoord l).1) (R_b (bcoord l)) (r'' l)) ^ 2 := by
      calc (pairProjectionWeight W R_all ι₁ ι₂ (blockSimplexWeight M W R_b) r'') ^ 2
          ≤ ((simplexMu1 W (blockSize b₀.1) (R_b b₀)) ^ 2 *
              ∏ l ∈ (Finset.univ.erase ι₁).erase ι₂,
                simplexStepWeight (blockSize (bcoord l).1) (R_b (bcoord l)) (r'' l)) ^ 2 :=
            pow_le_pow_left₀ hF_nn hF_le 2
        _ = (simplexMu1 W (blockSize b₀.1) (R_b b₀)) ^ 4 *
              (∏ l ∈ (Finset.univ.erase ι₁).erase ι₂,
                simplexStepWeight (blockSize (bcoord l).1) (R_b (bcoord l)) (r'' l)) ^ 2 := by
            ring
    have htot_eq :
        (∏ l : Fin (blockDim M + 1), ((r'' l).totient : ℝ)) =
          ∏ l ∈ (Finset.univ.erase ι₁).erase ι₂, ((r'' l).totient : ℝ) := by
      have hι₂ : ι₂ ∈ (Finset.univ : Finset (Fin (blockDim M + 1))).erase ι₁ :=
        Finset.mem_erase.mpr ⟨hι.symm, Finset.mem_univ ι₂⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ι₁),
        ← Finset.mul_prod_erase (Finset.univ.erase ι₁) _ hι₂, hr1, hr2]
      simp
    have hw_eq : (∏ l : Fin (blockDim M + 1), w_box l (r'' l)) =
        (∏ l ∈ (Finset.univ.erase ι₁).erase ι₂,
          simplexStepWeight (blockSize (bcoord l).1) (R_b (bcoord l)) (r'' l)) ^ 2 /
          ∏ l : Fin (blockDim M + 1), ((r'' l).totient : ℝ) := by
      have hι₂ : ι₂ ∈ (Finset.univ : Finset (Fin (blockDim M + 1))).erase ι₁ :=
        Finset.mem_erase.mpr ⟨hι.symm, Finset.mem_univ ι₂⟩
      rw [← Finset.mul_prod_erase Finset.univ (fun l ↦ w_box l (r'' l)) (Finset.mem_univ ι₁),
        ← Finset.mul_prod_erase (Finset.univ.erase ι₁) (fun l ↦ w_box l (r'' l)) hι₂]
      have hw1 : w_box ι₁ (r'' ι₁) = 1 := by simp [w_box]
      have hw2 : w_box ι₂ (r'' ι₂) = 1 := by simp [w_box]
      have hrest : (∏ l ∈ (Finset.univ.erase ι₁).erase ι₂, w_box l (r'' l)) =
          ∏ l ∈ (Finset.univ.erase ι₁).erase ι₂,
            (simplexStepWeight (blockSize (bcoord l).1) (R_b (bcoord l)) (r'' l)) ^ 2 /
              ((r'' l).totient : ℝ) :=
        Finset.prod_congr rfl fun l hl ↦ by
          have hl2 := (Finset.mem_erase.mp hl).1
          have hl1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
          simp [w_box, hl1, hl2]
      rw [hw1, hw2, one_mul, one_mul, hrest, Finset.prod_div_distrib, Finset.prod_pow, htot_eq]
    rw [hw_eq, mul_div_assoc']
    exact div_le_div_of_nonneg_right hsq_le (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  have hbox_eq : (∏ l : Fin (blockDim M + 1), ∑ a ∈ S_box l, w_box l a) =
      Pbox / (simplexMu2 W (blockSize b₀.1) (R_b b₀)) ^ 2 := by
    have hfull : (∏ l : Fin (blockDim M + 1),
        simplexMu2 W (blockSize (bcoord l).1) (R_b (bcoord l))) = Pbox :=
      prod_coord_eq_prod_block hM fun b ↦ simplexMu2 W (blockSize b.1) (R_b b)
    have hι₂ : ι₂ ∈ (Finset.univ : Finset (Fin (blockDim M + 1))).erase ι₁ :=
      Finset.mem_erase.mpr ⟨hι.symm, Finset.mem_univ ι₂⟩
    have hb1 : bcoord ι₁ = b₀ := by simp [bcoord, ι₁, blockCoordEquiv_symm_apply]
    have hb2 : bcoord ι₂ = b₀ := by simp [bcoord, ι₂, blockCoordEquiv_symm_apply]
    have hbox_split : (∏ l : Fin (blockDim M + 1), ∑ a ∈ S_box l, w_box l a) =
        ∏ l ∈ (Finset.univ.erase ι₁).erase ι₂,
          simplexMu2 W (blockSize (bcoord l).1) (R_b (bcoord l)) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun l ↦ ∑ a ∈ S_box l, w_box l a)
          (Finset.mem_univ ι₁),
        ← Finset.mul_prod_erase (Finset.univ.erase ι₁) (fun l ↦ ∑ a ∈ S_box l, w_box l a) hι₂]
      have hs1 : ∑ a ∈ S_box ι₁, w_box ι₁ a = 1 := by simp [S_box, w_box]
      have hs2 : ∑ a ∈ S_box ι₂, w_box ι₂ a = 1 := by simp [S_box, w_box]
      have hsrest : (∏ l ∈ (Finset.univ.erase ι₁).erase ι₂, ∑ a ∈ S_box l, w_box l a) =
          ∏ l ∈ (Finset.univ.erase ι₁).erase ι₂,
            simplexMu2 W (blockSize (bcoord l).1) (R_b (bcoord l)) :=
        Finset.prod_congr rfl fun l hl ↦ by
          have hl2 := (Finset.mem_erase.mp hl).1
          have hl1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
          rw [simplexMu2_def]
          refine Finset.sum_congr (by simp [S_box, hl1, hl2]) fun a _ ↦ by
            simp [w_box, hl1, hl2]
      rw [hs1, hs2, one_mul, one_mul, hsrest]
    rw [← Finset.mul_prod_erase Finset.univ
        (fun l ↦ simplexMu2 W (blockSize (bcoord l).1) (R_b (bcoord l))) (Finset.mem_univ ι₁),
      ← Finset.mul_prod_erase (Finset.univ.erase ι₁)
        (fun l ↦ simplexMu2 W (blockSize (bcoord l).1) (R_b (bcoord l))) hι₂,
      hb1, hb2, ← hbox_split, ← mul_assoc, ← sq] at hfull
    exact (eq_div_iff (pow_ne_zero 2 hmu2_pos.ne')).mpr (by rw [← hfull, mul_comm])
  rw [hsum_nz]
  calc ∑ r'' ∈ SupportNZ,
          (pairProjectionWeight W R_all ι₁ ι₂ (blockSimplexWeight M W R_b) r'') ^ 2 /
            ∏ l : Fin (blockDim M + 1), ((r'' l).totient : ℝ)
      ≤ ∑ r'' ∈ SupportNZ, (simplexMu1 W (blockSize b₀.1) (R_b b₀)) ^ 4 *
          ∏ l : Fin (blockDim M + 1), w_box l (r'' l) := Finset.sum_le_sum hpt_le
    _ = (simplexMu1 W (blockSize b₀.1) (R_b b₀)) ^ 4 *
          ∑ r'' ∈ SupportNZ, ∏ l : Fin (blockDim M + 1), w_box l (r'' l) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (simplexMu1 W (blockSize b₀.1) (R_b b₀)) ^ 4 *
          ∑ r'' ∈ Fintype.piFinset S_box, ∏ l : Fin (blockDim M + 1), w_box l (r'' l) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hNZ_sub fun _ _ _ ↦
          Finset.prod_nonneg fun l _ ↦ by dsimp [w_box]; split_ifs <;> positivity) (by positivity)
    _ = (simplexMu1 W (blockSize b₀.1) (R_b b₀)) ^ 4 *
          (Pbox / (simplexMu2 W (blockSize b₀.1) (R_b b₀)) ^ 2) := by
        rw [sum_piFinset_prod_dep S_box w_box, hbox_eq]

/-- Uniform multi-block concentration theorem for `Nat.blockSimplexWeight`:
for `1 ≤ M`, large prime-product modulus parameters `B₀, W`, and base cutoff `R_base` large
relative to the one-dimensional moment thresholds and logarithmic constant `K_W`, the multi-block
simplex weight achieves a positive `L_all^(blockDim M + 1)` volume bound, uniform coordinatewise
diagonal lower bounds, and two-point completed upper-sieve second-moment bounds. -/
theorem exists_blockSimplexWeight_concentration {M : ℕ} (hM : 1 ≤ M) :
    let K := blockDim M + 1
    let c_vol : ℝ := (1 / 2 : ℝ) * ∏ b : Fin M,
      (1 / (5 * ((40 * blockSize b.1 * ⌈Real.log (blockSize b.1 : ℝ)⌉₊ : ℕ) : ℝ) *
        ((2 ^ (b.1 + 1) : ℕ) : ℝ))) ^ (blockSize b.1)
    0 < c_vol ∧
    ∀ {B₀ W : ℕ}, max (100 * K ^ 2) (1600 * K) ≤ B₀ → 2 ≤ W →
      (∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W) →
      ∃ R_req : ℕ, 2 ≤ R_req ∧ ∀ {R_base : ℕ}, R_req ≤ R_base →
        let R_b := blockCutoff M R_base
        let R_all := blockCutoffProd M R_base
        let y := blockSimplexWeight M W R_b
        let L_all : ℝ := (W.totient : ℝ) / (W : ℝ) * Real.log (R_all : ℝ)
        let D_blk : ℝ :=
          ∑ u ∈ Fintype.piFinset (fun _ : Fin (blockDim M + 1) ↦ sqfreeCoprimeFinset W R_all),
            (y u) ^ 2 / ∏ l : Fin (blockDim M + 1), ((u l).totient : ℝ)
        1 ≤ L_all ∧
        (1 / 2 : ℝ) * L_all ≤ sqfreeTotientSum W (R_all : ℝ) ∧
        sqfreeTotientSum W (R_all : ℝ) ≤ 2 * L_all ∧
        sqfreeTotientSum W ((R_all * R_all ^ 2 : ℕ) : ℝ) ≤ 4 * L_all ∧
        c_vol * L_all ^ (blockDim M + 1) ≤ D_blk ∧
        (∀ (b₀ : Fin M) (i₀ : Fin (blockSize b₀.1)),
          let j := blockCoordIndex M b₀ i₀
          ((1 / 6000 : ℝ) * L_all) * D_blk ≤ (blockSize b₀.1 : ℝ) *
            ∑ u' ∈ Fintype.piFinset (fun _ : Fin (blockDim M) ↦ sqfreeCoprimeFinset W R_all),
              (1 / ∏ i : Fin (blockDim M), ((u' i).totient : ℝ)) *
                (∑ r₀ ∈ sqfreeCoprimeFinset W R_all,
                  y (j.insertNth r₀ u') / (r₀.totient : ℝ)) ^ 2) ∧
        (∀ (b₀ : Fin M) {i₁ i₂ : Fin (blockSize b₀.1)}, i₁ ≠ i₂ →
          ∑ r ∈ selbergSupportFinset (blockDim M + 1) W (R_all * R_all ^ 2),
            (pairUpperSieveWeight W R_all R_all
              (blockCoordIndex M b₀ i₁) (blockCoordIndex M b₀ i₂) y r) ^ 2 /
              ∏ l : Fin (blockDim M + 1), ((r l).totient : ℝ) ≤
            (5 / (blockSize b₀.1 : ℝ) ^ 2) * D_blk) := by
  classical
  intro K c_vol
  have hc_pos : 0 < c_vol := by
    refine mul_pos (by norm_num) (Finset.prod_pos fun b _ ↦ pow_pos ?_ _)
    have hb_k : 8 ≤ blockSize b.1 := eight_le_blockSize b.1
    have hb_log : 0 < Real.log (blockSize b.1 : ℝ) :=
      Real.log_pos (Nat.one_lt_cast.mpr (by omega : 1 < blockSize b.1))
    have hc_pos_nat : 0 < ⌈Real.log (blockSize b.1 : ℝ)⌉₊ := Nat.ceil_pos.mpr hb_log
    positivity
  refine ⟨hc_pos, fun {B₀ W} hB₀ hW hW_primes ↦ ?_⟩
  obtain ⟨K_W, hKW_pos, hKW⟩ := exists_abs_sqfreeTotientSum_sub_log_le (W := W) (by omega)
  have hmom_ex : ∀ b : Fin M, ∃ R₀ : ℕ, 2 ≤ R₀ ∧ ∀ {R : ℕ}, R₀ ≤ R →
      let A : ℝ := ((40 * blockSize b.1 * ⌈Real.log (blockSize b.1 : ℝ)⌉₊ : ℕ) : ℝ)
      let L : ℝ := (W.totient : ℝ) / (W : ℝ) * Real.log (R : ℝ)
      (1 / 2 : ℝ) * L ≤ sqfreeTotientSum W (R : ℝ) ∧
      sqfreeTotientSum W (R : ℝ) ≤ 2 * L ∧
      (Real.log (blockSize b.1 : ℝ) / (3 * A)) * L ≤ simplexMu1 W (blockSize b.1) R ∧
      simplexMu1 W (blockSize b.1) R ≤ (6 / 5 : ℝ) * (Real.log (blockSize b.1 : ℝ) / A) * L ∧
      (1 / (5 * A)) * L ≤ simplexMu2 W (blockSize b.1) R ∧
      simplexMu2 W (blockSize b.1) R ≤ (2 / A) * L ∧
      simplexMuLog W (blockSize b.1) R ≤
        (1 / (4 * (blockSize b.1 : ℝ))) * simplexMu2 W (blockSize b.1) R :=
    fun b ↦ simplex_moment_bounds (eight_le_blockSize b.1) (by omega)
  choose R₀ _ hmom_raw using hmom_ex
  let R₀_max : ℕ := Finset.univ.sup R₀
  let R_req : ℕ := max (max 2 R₀_max) (⌈Real.exp ((20 * K_W + 2) * (W : ℝ))⌉₊ + 2)
  refine ⟨R_req, (le_max_left 2 R₀_max).trans (le_max_left _ _), fun {R_base} hR_ge ↦ ?_⟩
  intro R_b R_all y L_all D_blk
  have hR_base : 2 ≤ R_base := ((le_max_left 2 R₀_max).trans (le_max_left _ _)).trans hR_ge
  have hR_b2 : ∀ b : Fin M, 2 ≤ R_b b := fun b ↦ hR_base.trans (le_blockCutoff M R_base b)
  have hR_all_ge : R_base ≤ R_all :=
    (le_blockCutoff M R_base ⟨0, hM⟩).trans (blockCutoff_le_blockCutoffProd (by omega) ⟨0, hM⟩)
  have hR_all_2 : 2 ≤ R_all := hR_base.trans hR_all_ge
  have hmom_b : ∀ b : Fin M,
      let A : ℝ := ((40 * blockSize b.1 * ⌈Real.log (blockSize b.1 : ℝ)⌉₊ : ℕ) : ℝ)
      let L : ℝ := (W.totient : ℝ) / (W : ℝ) * Real.log (R_b b : ℝ)
      (1 / 2 : ℝ) * L ≤ sqfreeTotientSum W (R_b b : ℝ) ∧
      sqfreeTotientSum W (R_b b : ℝ) ≤ 2 * L ∧
      (Real.log (blockSize b.1 : ℝ) / (3 * A)) * L ≤ simplexMu1 W (blockSize b.1) (R_b b) ∧
      simplexMu1 W (blockSize b.1) (R_b b) ≤ (6 / 5 : ℝ) * (Real.log (blockSize b.1 : ℝ) / A) * L ∧
      (1 / (5 * A)) * L ≤ simplexMu2 W (blockSize b.1) (R_b b) ∧
      simplexMu2 W (blockSize b.1) (R_b b) ≤ (2 / A) * L ∧
      simplexMuLog W (blockSize b.1) (R_b b) ≤
        (1 / (4 * (blockSize b.1 : ℝ))) * simplexMu2 W (blockSize b.1) (R_b b) := by
    intro b
    have hRb_ge : R₀ b ≤ R_b b :=
      (Finset.le_sup (Finset.mem_univ b)).trans
        (((le_max_right 2 R₀_max).trans (le_max_left _ _)).trans hR_ge |>.trans
          (le_blockCutoff M R_base b))
    exact hmom_raw b hRb_ge
  have hL_all_ge : 20 * K_W + 2 ≤ L_all := by
    have hceil_le : ⌈Real.exp ((20 * K_W + 2) * (W : ℝ))⌉₊ + 2 ≤ R_base :=
      (le_max_right _ _).trans hR_ge
    have hexp_le : Real.exp ((20 * K_W + 2) * (W : ℝ)) ≤ (R_base : ℝ) :=
      (Nat.le_ceil _).trans
        (by exact_mod_cast (by omega : ⌈Real.exp ((20 * K_W + 2) * (W : ℝ))⌉₊ ≤ R_base))
    have hlog_ge : (20 * K_W + 2) * (W : ℝ) ≤ Real.log (R_all : ℝ) := by
      rw [← Real.log_exp ((20 * K_W + 2) * (W : ℝ))]
      exact Real.log_le_log (Real.exp_pos _) (hexp_le.trans (by exact_mod_cast hR_all_ge))
    have htot1 : (1 : ℝ) ≤ (W.totient : ℝ) := Nat.one_le_cast.mpr (Nat.totient_pos.mpr (by omega))
    have hW_pos : (0 : ℝ) < W := by positivity
    calc 20 * K_W + 2 = (1 / (W : ℝ)) * ((20 * K_W + 2) * (W : ℝ)) := by field_simp [hW_pos.ne']
      _ ≤ ((W.totient : ℝ) / (W : ℝ)) * Real.log (R_all : ℝ) := by
          refine mul_le_mul (div_le_div_of_nonneg_right htot1 hW_pos.le) hlog_ge
            (mul_nonneg (by linarith) hW_pos.le) (by positivity)
      _ = L_all := rfl
  have hL_all_1 : 1 ≤ L_all := by linarith
  have hL_all_pos : 0 < L_all := by linarith
  have hKW_half : K_W ≤ (1 / 2 : ℝ) * L_all := by linarith
  have hS_all_err := hKW (R_all : ℝ) (by exact_mod_cast (by omega : 1 ≤ R_all))
  have hS_all_lo : (1 / 2 : ℝ) * L_all ≤ sqfreeTotientSum W (R_all : ℝ) := by
    linarith [(abs_le.mp hS_all_err).1]
  have hS_all_hi : sqfreeTotientSum W (R_all : ℝ) ≤ 2 * L_all := by
    linarith [(abs_le.mp hS_all_err).2]
  have hS_pair_hi : sqfreeTotientSum W ((R_all * R_all ^ 2 : ℕ) : ℝ) ≤ 4 * L_all := by
    have h1 : (1 : ℝ) ≤ ((R_all * R_all ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (by omega : 0 < R_all) (pow_pos (by omega : 0 < R_all) 2)
    have hlog3 : Real.log ((R_all * R_all ^ 2 : ℕ) : ℝ) = 3 * Real.log (R_all : ℝ) := by
      rw [show ((R_all * R_all ^ 2 : ℕ) : ℝ) = (R_all : ℝ) ^ (3 : ℕ) by push_cast; ring,
        Real.log_pow]; ring
    have herr3 := hKW ((R_all * R_all ^ 2 : ℕ) : ℝ) h1
    rw [hlog3] at herr3
    have hlin : (W.totient : ℝ) / (W : ℝ) * (3 * Real.log (R_all : ℝ)) = 3 * L_all := by
      dsimp [L_all]; ring
    rw [hlin] at herr3
    linarith [(abs_le.mp herr3).2]
  let bcoord : Fin (blockDim M + 1) → Fin M := fun l ↦ ((blockCoordEquiv hM).symm l).1
  let S : Fin (blockDim M + 1) → Finset ℕ := fun l ↦ sqfreeCoprimeFinset W (R_b (bcoord l))
  let w : Fin (blockDim M + 1) → ℕ → ℝ := fun l a ↦
    (simplexStepWeight (blockSize (bcoord l).1) (R_b (bcoord l)) a) ^ 2 / (a.totient : ℝ)
  let Pbox : ℝ := ∏ b : Fin M, (simplexMu2 W (blockSize b.1) (R_b b)) ^ (blockSize b.1)
  have hmom_good : ∀ b : Fin M,
      0 < simplexMu2 W (blockSize b.1) (R_b b) ∧
      simplexMuLog W (blockSize b.1) (R_b b) ≤
        (1 / (4 * (blockSize b.1 : ℝ))) * simplexMu2 W (blockSize b.1) (R_b b) := by
    intro b
    have hmb := hmom_b b
    have hA_pos : (0 : ℝ) < ((40 * blockSize b.1 * ⌈Real.log (blockSize b.1 : ℝ)⌉₊ : ℕ) : ℝ) := by
      have hk8 := eight_le_blockSize b.1
      have hlp := Real.log_pos (Nat.one_lt_cast.mpr (by omega : 1 < blockSize b.1))
      have hcp := Nat.ceil_pos.mpr hlp
      positivity
    have hlogRb_pos : 0 < Real.log (R_b b : ℝ) := Real.log_pos (by exact_mod_cast hR_b2 b)
    have hLb_pos : 0 < (W.totient : ℝ) / (W : ℝ) * Real.log (R_b b : ℝ) := by
      have htot := Nat.totient_pos.mpr (by omega : 0 < W)
      positivity
    exact ⟨lt_of_lt_of_le (by positivity) hmb.2.2.2.2.1, hmb.2.2.2.2.2.2⟩
  have hPbox_eq : (∏ l : Fin (blockDim M + 1), ∑ a ∈ S l, w l a) = Pbox := by
    have h1 : (∏ l : Fin (blockDim M + 1), ∑ a ∈ S l, w l a) =
        ∏ l : Fin (blockDim M + 1), simplexMu2 W (blockSize (bcoord l).1) (R_b (bcoord l)) :=
      Finset.prod_congr rfl fun l _ ↦ (simplexMu2_def _ _ _).symm
    exact h1.trans (prod_coord_eq_prod_block hM fun b ↦ simplexMu2 W (blockSize b.1) (R_b b))
  have hD_lo : (1 / 2 : ℝ) * Pbox ≤ D_blk := by
    obtain ⟨Good, hGood_sub, hGood_prop, hGood_mass⟩ :=
      exists_blockSimplexGood_subset hM id Function.injective_id hB₀ hW_primes hR_base hmom_good
        (cutoff := 1 / 16) (by norm_num)
    have hGood_all : Good ⊆
        Fintype.piFinset (fun _ : Fin (blockDim M + 1) ↦ sqfreeCoprimeFinset W R_all) := by
      intro u hu
      rw [Fintype.mem_piFinset]
      intro l
      exact sqfreeCoprimeFinset_mono (blockCutoff_le_blockCutoffProd (by omega) _)
        ((Fintype.mem_piFinset.mp (hGood_sub hu)) l)
    have hGood_eq : ∑ u ∈ Good, ∏ l : Fin (blockDim M + 1), w l (u l) =
        ∑ u ∈ Good, (y u) ^ 2 / ∏ l : Fin (blockDim M + 1), ((u l).totient : ℝ) := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      obtain ⟨hpair, hlog_u, hpit_u⟩ := hGood_prop u hu
      have hlog1 : ∀ b : Fin M,
          (∑ l ∈ Finset.univ.filter (fun l ↦ bcoord l = b),
            Real.log (u l : ℝ) / Real.log (R_b b : ℝ)) < 1 :=
        fun b ↦ (hlog_u b).trans (by norm_num)
      have hy_eq := blockSimplexWeight_eq_prod_step_of_good hM hR_base
        (Fintype.mem_piFinset.mp (hGood_sub hu)) hpair hlog1 hpit_u
      change y u = _ at hy_eq
      dsimp [w]
      rw [hy_eq, ← Finset.prod_pow, ← Finset.prod_div_distrib]
    change (1 / 2 : ℝ) * (∏ l, ∑ a ∈ S l, w l a) ≤ ∑ u ∈ Good, ∏ l, w l (u l) at hGood_mass
    rw [hPbox_eq, hGood_eq] at hGood_mass
    exact hGood_mass.trans
      (Finset.sum_le_sum_of_subset_of_nonneg hGood_all fun _ _ _ ↦ by positivity)
  have hD_hi : D_blk ≤ Pbox := by
    have hpt : ∀ u ∈ Fintype.piFinset (fun _ : Fin (blockDim M + 1) ↦ sqfreeCoprimeFinset W R_all),
        (y u) ^ 2 / ∏ l : Fin (blockDim M + 1), ((u l).totient : ℝ) ≤
          if u ∈ Fintype.piFinset S then ∏ l : Fin (blockDim M + 1), w l (u l) else 0 := by
      intro u _
      split_ifs with huS
      · have hle_step : y u ≤ ∏ l : Fin (blockDim M + 1),
            simplexStepWeight (blockSize (bcoord l).1) (R_b (bcoord l)) (u l) := by
          have h1 := blockSimplexWeight_le_prod_step M W R_b u
          rw [prod_block_coord_eq hM]
          refine h1.trans_eq (Finset.prod_congr rfl fun b _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_)
          simp [bcoord, blockCoordEquiv_symm_apply]
        have hsq : (y u) ^ 2 ≤ (∏ l : Fin (blockDim M + 1),
            simplexStepWeight (blockSize (bcoord l).1) (R_b (bcoord l)) (u l)) ^ 2 :=
          pow_le_pow_left₀ (blockSimplexWeight_nonneg _ _ _ _) hle_step 2
        calc (y u) ^ 2 / ∏ l : Fin (blockDim M + 1), ((u l).totient : ℝ)
            ≤ (∏ l : Fin (blockDim M + 1),
                simplexStepWeight (blockSize (bcoord l).1) (R_b (bcoord l)) (u l)) ^ 2 /
                ∏ l : Fin (blockDim M + 1), ((u l).totient : ℝ) :=
              div_le_div_of_nonneg_right hsq (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
          _ = ∏ l : Fin (blockDim M + 1), w l (u l) := by
              dsimp [w]; rw [← Finset.prod_pow, ← Finset.prod_div_distrib]
      · have hy0 : y u = 0 := step_weight_block_prod_eq_zero_of_not_box hM hR_base huS
        simp [hy0]
    have hS_sub : Fintype.piFinset S ⊆
        Fintype.piFinset (fun _ : Fin (blockDim M + 1) ↦ sqfreeCoprimeFinset W R_all) := by
      intro u hu
      rw [Fintype.mem_piFinset] at hu ⊢
      intro l
      exact sqfreeCoprimeFinset_mono (blockCutoff_le_blockCutoffProd (by omega) _) (hu l)
    calc D_blk
        ≤ ∑ u ∈ Fintype.piFinset (fun _ : Fin (blockDim M + 1) ↦ sqfreeCoprimeFinset W R_all),
            if u ∈ Fintype.piFinset S then ∏ l : Fin (blockDim M + 1), w l (u l) else 0 :=
          Finset.sum_le_sum hpt
      _ = ∑ u ∈ Fintype.piFinset S, ∏ l : Fin (blockDim M + 1), w l (u l) := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS_sub]
      _ = Pbox := (sum_piFinset_prod_dep S w).trans hPbox_eq
  have hc_vol_le : c_vol * L_all ^ (blockDim M + 1) ≤ D_blk := by
    have hblock_fac : ∀ b : Fin M,
        (1 / (5 * ((40 * blockSize b.1 * ⌈Real.log (blockSize b.1 : ℝ)⌉₊ : ℕ) : ℝ) *
            ((2 ^ (b.1 + 1) : ℕ) : ℝ))) * L_all ≤
          simplexMu2 W (blockSize b.1) (R_b b) := by
      intro b
      have hmb := hmom_b b
      have hA_pos : (0 : ℝ) < ((40 * blockSize b.1 * ⌈Real.log (blockSize b.1 : ℝ)⌉₊ : ℕ) : ℝ) := by
        have hk8 := eight_le_blockSize b.1
        have hlp := Real.log_pos (Nat.one_lt_cast.mpr (by omega : 1 < blockSize b.1))
        have hcp := Nat.ceil_pos.mpr hlp
        positivity
      have hlog_ge := log_blockCutoff_ge_div_pow_two_mul_log_prod (M := M) hR_base b
      have hLb_ge : (1 / ((2 ^ (b.1 + 1) : ℕ) : ℝ)) * L_all ≤
          (W.totient : ℝ) / (W : ℝ) * Real.log (R_b b : ℝ) := by
        calc (1 / ((2 ^ (b.1 + 1) : ℕ) : ℝ)) * L_all
            = (W.totient : ℝ) / (W : ℝ) *
                ((1 / ((2 ^ (b.1 + 1) : ℕ) : ℝ)) * Real.log (R_all : ℝ)) := by
              dsimp [L_all]; ring
          _ ≤ (W.totient : ℝ) / (W : ℝ) * Real.log (R_b b : ℝ) :=
              mul_le_mul_of_nonneg_left hlog_ge (by positivity)
      calc (1 / (5 * ((40 * blockSize b.1 * ⌈Real.log (blockSize b.1 : ℝ)⌉₊ : ℕ) : ℝ) *
              ((2 ^ (b.1 + 1) : ℕ) : ℝ))) * L_all
          = (1 / (5 * ((40 * blockSize b.1 * ⌈Real.log (blockSize b.1 : ℝ)⌉₊ : ℕ) : ℝ))) *
              ((1 / ((2 ^ (b.1 + 1) : ℕ) : ℝ)) * L_all) := by ring
        _ ≤ (1 / (5 * ((40 * blockSize b.1 * ⌈Real.log (blockSize b.1 : ℝ)⌉₊ : ℕ) : ℝ))) *
              ((W.totient : ℝ) / (W : ℝ) * Real.log (R_b b : ℝ)) :=
            mul_le_mul_of_nonneg_left hLb_ge (by positivity)
        _ ≤ simplexMu2 W (blockSize b.1) (R_b b) := hmb.2.2.2.2.1
    have hPbox_ge : (∏ b : Fin M,
        (1 / (5 * ((40 * blockSize b.1 * ⌈Real.log (blockSize b.1 : ℝ)⌉₊ : ℕ) : ℝ) *
          ((2 ^ (b.1 + 1) : ℕ) : ℝ))) ^ (blockSize b.1)) * L_all ^ (blockDim M + 1) ≤ Pbox := by
      have hpow_sum : (∑ b : Fin M, blockSize b.1) = blockDim M + 1 := by
        rw [← factorialBlockStart_eq_sum_range, blockDim_add_one hM]
      calc (∏ b : Fin M,
              (1 / (5 * ((40 * blockSize b.1 * ⌈Real.log (blockSize b.1 : ℝ)⌉₊ : ℕ) : ℝ) *
                ((2 ^ (b.1 + 1) : ℕ) : ℝ))) ^ (blockSize b.1)) * L_all ^ (blockDim M + 1)
          = (∏ b : Fin M,
              (1 / (5 * ((40 * blockSize b.1 * ⌈Real.log (blockSize b.1 : ℝ)⌉₊ : ℕ) : ℝ) *
                ((2 ^ (b.1 + 1) : ℕ) : ℝ))) ^ (blockSize b.1)) *
              (∏ b : Fin M, L_all ^ (blockSize b.1)) := by
            rw [Finset.prod_pow_eq_pow_sum, hpow_sum]
        _ = ∏ b : Fin M, ((1 / (5 * ((40 * blockSize b.1 *
              ⌈Real.log (blockSize b.1 : ℝ)⌉₊ : ℕ) : ℝ) *
              ((2 ^ (b.1 + 1) : ℕ) : ℝ))) * L_all) ^ (blockSize b.1) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun b _ ↦ ?_
            rw [← mul_pow]
        _ ≤ Pbox := Finset.prod_le_prod₀ (fun b _ ↦ by positivity) fun b _ ↦
            pow_le_pow_left₀ (by positivity) (hblock_fac b) _
    calc c_vol * L_all ^ (blockDim M + 1)
        = (1 / 2 : ℝ) * ((∏ b : Fin M,
            (1 / (5 * ((40 * blockSize b.1 * ⌈Real.log (blockSize b.1 : ℝ)⌉₊ : ℕ) : ℝ) *
              ((2 ^ (b.1 + 1) : ℕ) : ℝ))) ^ (blockSize b.1)) * L_all ^ (blockDim M + 1)) := by
          dsimp [c_vol]; ring
      _ ≤ (1 / 2 : ℝ) * Pbox := mul_le_mul_of_nonneg_left hPbox_ge (by norm_num)
      _ ≤ D_blk := hD_lo
  have hD_nn : 0 ≤ D_blk := (mul_nonneg hc_pos.le (by positivity)).trans hc_vol_le
  have hdiag : ∀ (b₀ : Fin M) (i₀ : Fin (blockSize b₀.1)),
      ((1 / 6000 : ℝ) * L_all) * D_blk ≤ (blockSize b₀.1 : ℝ) *
        ∑ u' ∈ Fintype.piFinset (fun _ : Fin (blockDim M) ↦ sqfreeCoprimeFinset W R_all),
          (1 / ∏ i : Fin (blockDim M), ((u' i).totient : ℝ)) *
            (∑ r₀ ∈ sqfreeCoprimeFinset W R_all,
              y (blockCoordIndex M b₀ i₀ |>.insertNth r₀ u') / (r₀.totient : ℝ)) ^ 2 := by
    intro b₀ i₀
    have hmb := hmom_b b₀
    let k₀ : ℕ := blockSize b₀.1
    let A₀ : ℝ := ((40 * k₀ * ⌈Real.log (k₀ : ℝ)⌉₊ : ℕ) : ℝ)
    let L₀ : ℝ := (W.totient : ℝ) / (W : ℝ) * Real.log (R_b b₀ : ℝ)
    have hk₀_8 : 8 ≤ k₀ := eight_le_blockSize b₀.1
    have hlogk_ge4 : ((2 ^ (b₀.1 + 2) : ℕ) : ℝ) ≤ Real.log (k₀ : ℝ) := pow_two_le_log_blockSize b₀.1
    have hlogk_1 : (1 : ℝ) ≤ Real.log (k₀ : ℝ) := by
      have h4 : (4 : ℝ) ≤ ((2 ^ (b₀.1 + 2) : ℕ) : ℝ) := by
        exact_mod_cast (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 2 ≤ b₀.1 + 2))
      linarith
    have hA₀_le : A₀ ≤ 80 * (k₀ : ℝ) * Real.log (k₀ : ℝ) := by
      have hceil_lt : (⌈Real.log (k₀ : ℝ)⌉₊ : ℝ) < Real.log (k₀ : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by linarith)
      have hceil_le : (⌈Real.log (k₀ : ℝ)⌉₊ : ℝ) ≤ 2 * Real.log (k₀ : ℝ) := by linarith
      have hcast : A₀ = 40 * (k₀ : ℝ) * (⌈Real.log (k₀ : ℝ)⌉₊ : ℝ) := by
        dsimp [A₀]; push_cast; ring
      calc A₀ = 40 * (k₀ : ℝ) * (⌈Real.log (k₀ : ℝ)⌉₊ : ℝ) := hcast
        _ ≤ 40 * (k₀ : ℝ) * (2 * Real.log (k₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left hceil_le (by positivity)
        _ = 80 * (k₀ : ℝ) * Real.log (k₀ : ℝ) := by ring
    have hlogR_pos : 0 < Real.log (R_b b₀ : ℝ) := Real.log_pos (by exact_mod_cast hR_b2 b₀)
    have hL₀_pos : 0 < L₀ := by
      have htot := Nat.totient_pos.mpr (by omega : 0 < W)
      dsimp [L₀]; positivity
    have hA₀_pos : 0 < A₀ := by
      have hcp := Nat.ceil_pos.mpr (by linarith : 0 < Real.log (k₀ : ℝ))
      dsimp [A₀]; positivity
    have hmu2_pos : 0 < simplexMu2 W k₀ (R_b b₀) := (hmom_good b₀).1
    have hlogkL₀ : 2 * L_all ≤ Real.log (k₀ : ℝ) * L₀ := by
      have hlogRb := log_blockCutoff_ge_div_pow_two_mul_log_prod (M := M) hR_base b₀
      have hL₀_ge : (1 / ((2 ^ (b₀.1 + 1) : ℕ) : ℝ)) * L_all ≤ L₀ := by
        calc (1 / ((2 ^ (b₀.1 + 1) : ℕ) : ℝ)) * L_all
            = (W.totient : ℝ) / (W : ℝ) *
                ((1 / ((2 ^ (b₀.1 + 1) : ℕ) : ℝ)) * Real.log (R_all : ℝ)) := by
              dsimp [L_all]; ring
          _ ≤ L₀ := mul_le_mul_of_nonneg_left hlogRb (by positivity)
      have hpow2 : (2 : ℝ) * ((2 ^ (b₀.1 + 1) : ℕ) : ℝ) ≤ Real.log (k₀ : ℝ) := by
        have hnat : 2 * 2 ^ (b₀.1 + 1) = 2 ^ (b₀.1 + 2) := by rw [pow_succ]; ring
        have hnatR : (2 : ℝ) * ((2 ^ (b₀.1 + 1) : ℕ) : ℝ) = ((2 ^ (b₀.1 + 2) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        linarith
      calc 2 * L_all
          = (2 * ((2 ^ (b₀.1 + 1) : ℕ) : ℝ)) * ((1 / ((2 ^ (b₀.1 + 1) : ℕ) : ℝ)) * L_all) := by
            have hpow_ne : ((2 ^ (b₀.1 + 1) : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hpow_ne]
        _ ≤ Real.log (k₀ : ℝ) * L₀ :=
            mul_le_mul hpow2 hL₀_ge (by positivity) (by linarith)
    have hrat_ge : (1 / (720 * (k₀ : ℝ))) * L_all ≤
        (simplexMu1 W k₀ (R_b b₀)) ^ 2 / simplexMu2 W k₀ (R_b b₀) := by
      have hnum : (Real.log (k₀ : ℝ) / (3 * A₀) * L₀) ^ 2 ≤ (simplexMu1 W k₀ (R_b b₀)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hmb.2.2.1 2
      have hq1 : (Real.log (k₀ : ℝ) / (3 * A₀) * L₀) ^ 2 / ((2 / A₀) * L₀) ≤
          (simplexMu1 W k₀ (R_b b₀)) ^ 2 / simplexMu2 W k₀ (R_b b₀) :=
        div_le_div₀ (by positivity) hnum hmu2_pos hmb.2.2.2.2.2.1
      have hq1_eq : (Real.log (k₀ : ℝ) / (3 * A₀) * L₀) ^ 2 / ((2 / A₀) * L₀) =
          (Real.log (k₀ : ℝ) * (Real.log (k₀ : ℝ) * L₀)) / (18 * A₀) := by
        field_simp [hA₀_pos.ne', hL₀_pos.ne']; ring
      have hq2 : (Real.log (k₀ : ℝ) * (2 * L_all)) / (18 * (80 * (k₀ : ℝ) * Real.log (k₀ : ℝ))) ≤
          (Real.log (k₀ : ℝ) * (Real.log (k₀ : ℝ) * L₀)) / (18 * A₀) := by
        refine div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hlogkL₀ (by linarith)) (by positivity)
          (mul_le_mul_of_nonneg_left hA₀_le (by norm_num))
      have hq2_eq : (Real.log (k₀ : ℝ) * (2 * L_all)) / (18 * (80 * (k₀ : ℝ) * Real.log (k₀ : ℝ))) =
          (1 / (720 * (k₀ : ℝ))) * L_all := by
        have hlk0 : Real.log (k₀ : ℝ) ≠ 0 := by linarith
        have hk0_ne : (k₀ : ℝ) ≠ 0 := by positivity
        field_simp [hlk0, hk0_ne]; ring
      exact hq2_eq.symm.trans_le (hq2.trans (hq1_eq ▸ hq1))
    have hdiag_raw := blockSimplexWeight_diag_ge hM hB₀ hW_primes hR_base hmom_good b₀ i₀
    dsimp only at hdiag_raw
    have hP_div_ge : D_blk / simplexMu2 W k₀ (R_b b₀) ≤ Pbox / simplexMu2 W k₀ (R_b b₀) :=
      div_le_div_of_nonneg_right hD_hi hmu2_pos.le
    have hterm_ge : (1 / (5760 * (k₀ : ℝ))) * L_all * D_blk ≤
        (1 / 8 : ℝ) * (simplexMu1 W k₀ (R_b b₀)) ^ 2 * (Pbox / simplexMu2 W k₀ (R_b b₀)) := by
      calc (1 / (5760 * (k₀ : ℝ))) * L_all * D_blk
          = (1 / 8 : ℝ) * ((1 / (720 * (k₀ : ℝ))) * L_all) * D_blk := by ring
        _ ≤ (1 / 8 : ℝ) * ((simplexMu1 W k₀ (R_b b₀)) ^ 2 / simplexMu2 W k₀ (R_b b₀)) * D_blk :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat_ge (by norm_num)) hD_nn
        _ = (1 / 8 : ℝ) * (simplexMu1 W k₀ (R_b b₀)) ^ 2 * (D_blk / simplexMu2 W k₀ (R_b b₀)) := by
            ring
        _ ≤ (1 / 8 : ℝ) * (simplexMu1 W k₀ (R_b b₀)) ^ 2 * (Pbox / simplexMu2 W k₀ (R_b b₀)) :=
            mul_le_mul_of_nonneg_left hP_div_ge (by positivity)
    have hkmul := mul_le_mul_of_nonneg_left (hterm_ge.trans hdiag_raw)
      (by positivity : (0 : ℝ) ≤ (k₀ : ℝ))
    have hk0_ne : (k₀ : ℝ) ≠ 0 := by positivity
    have hL_eq : (k₀ : ℝ) * ((1 / (5760 * (k₀ : ℝ))) * L_all * D_blk) =
        ((1 / 5760 : ℝ) * L_all) * D_blk := by field_simp [hk0_ne]
    rw [hL_eq] at hkmul
    have h5760 : ((1 / 6000 : ℝ) * L_all) * D_blk ≤ ((1 / 5760 : ℝ) * L_all) * D_blk :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) hL_all_pos.le) hD_nn
    exact h5760.trans hkmul
  have hpair : ∀ (b₀ : Fin M) {i₁ i₂ : Fin (blockSize b₀.1)}, i₁ ≠ i₂ →
      ∑ r ∈ selbergSupportFinset (blockDim M + 1) W (R_all * R_all ^ 2),
        (pairUpperSieveWeight W R_all R_all
          (blockCoordIndex M b₀ i₁) (blockCoordIndex M b₀ i₂) y r) ^ 2 /
          ∏ l : Fin (blockDim M + 1), ((r l).totient : ℝ) ≤
        (5 / (blockSize b₀.1 : ℝ) ^ 2) * D_blk := by
    intro b₀ i₁ i₂ hi
    have hmb := hmom_b b₀
    let k₀ : ℕ := blockSize b₀.1
    let A₀ : ℝ := ((40 * k₀ * ⌈Real.log (k₀ : ℝ)⌉₊ : ℕ) : ℝ)
    let L₀ : ℝ := (W.totient : ℝ) / (W : ℝ) * Real.log (R_b b₀ : ℝ)
    let ι₁ := blockCoordIndex M b₀ i₁
    let ι₂ := blockCoordIndex M b₀ i₂
    have hι : ι₁ ≠ ι₂ := fun heq ↦ hi (by
      have h1 : (⟨b₀, i₁⟩ : Σ b : Fin M, Fin (blockSize b.1)) = ⟨b₀, i₂⟩ :=
        blockCoordIndex_injective M heq
      exact eq_of_heq (Sigma.ext_iff.mp h1).2)
    have hB₀_6400 : 6400 ≤ B₀ := by
      have hK8 : 8 ≤ K := by
        dsimp [K]; rw [blockDim_add_one hM]; exact eight_le_factorialBlockStart_blockSize hM
      have h64 : 64 ≤ K ^ 2 := (by norm_num : 64 = 8 ^ 2).symm ▸ Nat.pow_le_pow_left hK8 2
      exact (by omega : 6400 ≤ 100 * K ^ 2).trans ((le_max_left _ _).trans hB₀)
    have hS1 := sum_pairUpperSieveWeight_sq_div_totient_le (d := blockDim M) (B₀ := B₀) (W := W)
      (R := R_all) (R_p := R_all) (y := y) (by omega) (by omega) hW_primes hι
      (fun r hr ↦ by
        have hp := blockSimplexWeight_pair_support (ι₁ := ι₁) (ι₂ := ι₂) hr
        have hRprod : (∏ b : Fin M, R_b b) = R_all := prod_blockCutoff_eq_blockCutoffProd M R_base
        rwa [hRprod] at hp)
    have hmu2_pos : 0 < simplexMu2 W k₀ (R_b b₀) := (hmom_good b₀).1
    have hS2 := pairProjectionWeight_sq_sum_le hM hR_base hi hmu2_pos
    dsimp only at hS2
    have hk₀_8 : 8 ≤ k₀ := eight_le_blockSize b₀.1
    have hlogk_pos : 0 < Real.log (k₀ : ℝ) :=
      Real.log_pos (Nat.one_lt_cast.mpr (by omega : 1 < k₀))
    have hA₀_ge : 40 * (k₀ : ℝ) * Real.log (k₀ : ℝ) ≤ A₀ := by
      have hceil_ge : Real.log (k₀ : ℝ) ≤ (⌈Real.log (k₀ : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
      have hcast : A₀ = 40 * (k₀ : ℝ) * (⌈Real.log (k₀ : ℝ)⌉₊ : ℝ) := by
        dsimp [A₀]; push_cast; ring
      rw [hcast]
      exact mul_le_mul_of_nonneg_left hceil_ge (by positivity)
    have hA₀_pos : 0 < A₀ := by positivity
    have hL₀_pos : 0 < L₀ := by
      have htot := Nat.totient_pos.mpr (by omega : 0 < W)
      have hlogR_pos : 0 < Real.log (R_b b₀ : ℝ) := Real.log_pos (by exact_mod_cast hR_b2 b₀)
      dsimp [L₀]; positivity
    have hlogkL₀ : Real.log (k₀ : ℝ) * L₀ ≤ 8 * L_all := by
      have hlogk_le := log_blockSize_le_pow_two b₀.1
      have hlogRb_le := log_blockCutoff_le_div_pow_two_mul_log_prod (M := M) hR_base b₀
      have hL₀_le : L₀ ≤ (1 / ((2 ^ b₀.1 : ℕ) : ℝ)) * L_all := by
        calc L₀ ≤ (W.totient : ℝ) / (W : ℝ) *
              ((1 / ((2 ^ b₀.1 : ℕ) : ℝ)) * Real.log (R_all : ℝ)) :=
            mul_le_mul_of_nonneg_left hlogRb_le (by positivity)
          _ = (1 / ((2 ^ b₀.1 : ℕ) : ℝ)) * L_all := by dsimp [L_all]; ring
      have hpow2 : Real.log (k₀ : ℝ) ≤ 8 * ((2 ^ b₀.1 : ℕ) : ℝ) := by
        have hnat : 2 ^ (b₀.1 + 3) = 8 * 2 ^ b₀.1 := by rw [pow_add]; ring
        have hnatR : ((2 ^ (b₀.1 + 3) : ℕ) : ℝ) = 8 * ((2 ^ b₀.1 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        linarith
      calc Real.log (k₀ : ℝ) * L₀
          ≤ (8 * ((2 ^ b₀.1 : ℕ) : ℝ)) * ((1 / ((2 ^ b₀.1 : ℕ) : ℝ)) * L_all) :=
            mul_le_mul hpow2 hL₀_le hL₀_pos.le (by positivity)
        _ = 8 * L_all := by
            have hpow_ne : ((2 ^ b₀.1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hpow_ne]
    have hmu1_nn : 0 ≤ simplexMu1 W k₀ (R_b b₀) := by
      rw [simplexMu1_def]; exact Finset.sum_nonneg fun _ _ ↦
        div_nonneg (simplexStepWeight_nonneg _ _ _) (Nat.cast_nonneg _)
    have hratio1 : (simplexMu1 W k₀ (R_b b₀)) ^ 2 / simplexMu2 W k₀ (R_b b₀) ≤
        (36 / 25 : ℝ) * (L_all / (k₀ : ℝ)) := by
      have hnum : (simplexMu1 W k₀ (R_b b₀)) ^ 2 ≤
          ((6 / 5 : ℝ) * (Real.log (k₀ : ℝ) / A₀) * L₀) ^ 2 :=
        pow_le_pow_left₀ hmu1_nn hmb.2.2.2.1 2
      have hq1 : (simplexMu1 W k₀ (R_b b₀)) ^ 2 / simplexMu2 W k₀ (R_b b₀) ≤
          ((6 / 5 : ℝ) * (Real.log (k₀ : ℝ) / A₀) * L₀) ^ 2 / ((1 / (5 * A₀)) * L₀) :=
        div_le_div₀ (by positivity) hnum (by positivity) hmb.2.2.2.2.1
      have hq1_eq : ((6 / 5 : ℝ) * (Real.log (k₀ : ℝ) / A₀) * L₀) ^ 2 / ((1 / (5 * A₀)) * L₀) =
          (36 / 5 : ℝ) * (Real.log (k₀ : ℝ) * (Real.log (k₀ : ℝ) * L₀)) / A₀ := by
        field_simp [hA₀_pos.ne', hL₀_pos.ne']; ring
      have hq2 : (36 / 5 : ℝ) * (Real.log (k₀ : ℝ) * (Real.log (k₀ : ℝ) * L₀)) / A₀ ≤
          (36 / 5 : ℝ) * (Real.log (k₀ : ℝ) * (8 * L_all)) / (40 * (k₀ : ℝ) * Real.log (k₀ : ℝ)) :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogkL₀ hlogk_pos.le) (by norm_num))
          (by positivity) hA₀_ge
      have hq2_eq : (36 / 5 : ℝ) * (Real.log (k₀ : ℝ) * (8 * L_all)) /
          (40 * (k₀ : ℝ) * Real.log (k₀ : ℝ)) = (36 / 25 : ℝ) * (L_all / (k₀ : ℝ)) := by
        have hk0_ne : (k₀ : ℝ) ≠ 0 := by positivity
        field_simp [hlogk_pos.ne', hk0_ne]; ring
      exact hq1.trans (hq1_eq.symm ▸ (hq2.trans hq2_eq.le))
    have hratio2 : (simplexMu1 W k₀ (R_b b₀)) ^ 4 / (simplexMu2 W k₀ (R_b b₀)) ^ 2 ≤
        (1296 / 625 : ℝ) * (L_all ^ 2 / (k₀ : ℝ) ^ 2) := by
      have hsq : ((simplexMu1 W k₀ (R_b b₀)) ^ 2 / simplexMu2 W k₀ (R_b b₀)) ^ 2 ≤
          ((36 / 25 : ℝ) * (L_all / (k₀ : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hratio1 2
      rw [div_pow, ← _root_.pow_mul] at hsq
      calc (simplexMu1 W k₀ (R_b b₀)) ^ 4 / (simplexMu2 W k₀ (R_b b₀)) ^ 2
          ≤ ((36 / 25 : ℝ) * (L_all / (k₀ : ℝ))) ^ 2 := hsq
        _ = (1296 / 625 : ℝ) * (L_all ^ 2 / (k₀ : ℝ) ^ 2) := by ring
    have hpre_inv : ((1 / 4 : ℝ) / (sqfreeTotientSum W (R_all : ℝ)) ^ 2) ≤ 1 / L_all ^ 2 := by
      have hS_sq : (1 / 4 : ℝ) * L_all ^ 2 ≤ (sqfreeTotientSum W (R_all : ℝ)) ^ 2 := by
        calc (1 / 4 : ℝ) * L_all ^ 2 = ((1 / 2 : ℝ) * L_all) ^ 2 := by ring
          _ ≤ (sqfreeTotientSum W (R_all : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hS_all_lo 2
      calc ((1 / 4 : ℝ) / (sqfreeTotientSum W (R_all : ℝ)) ^ 2)
          ≤ (1 / 4 : ℝ) / ((1 / 4 : ℝ) * L_all ^ 2) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hS_sq
        _ = 1 / L_all ^ 2 := by field_simp [hL_all_pos.ne']
    have hPbox_le : Pbox ≤ 2 * D_blk := by linarith
    have hPbox_nn : 0 ≤ Pbox :=
      Finset.prod_nonneg fun b _ ↦ pow_nonneg (hmom_good b).1.le _
    have hratio_nn : 0 ≤ (simplexMu1 W k₀ (R_b b₀)) ^ 4 / (simplexMu2 W k₀ (R_b b₀)) ^ 2 :=
      div_nonneg (pow_nonneg hmu1_nn 4) (pow_nonneg hmu2_pos.le 2)
    have hcomb : ((1 / 4 : ℝ) / (sqfreeTotientSum W (R_all : ℝ)) ^ 2) *
        ((simplexMu1 W k₀ (R_b b₀)) ^ 4 * (Pbox / (simplexMu2 W k₀ (R_b b₀)) ^ 2)) ≤
        (5 / (k₀ : ℝ) ^ 2) * D_blk := by
      have hrew : (simplexMu1 W k₀ (R_b b₀)) ^ 4 * (Pbox / (simplexMu2 W k₀ (R_b b₀)) ^ 2) =
          ((simplexMu1 W k₀ (R_b b₀)) ^ 4 / (simplexMu2 W k₀ (R_b b₀)) ^ 2) * Pbox := by ring
      rw [hrew]
      calc ((1 / 4 : ℝ) / (sqfreeTotientSum W (R_all : ℝ)) ^ 2) *
              (((simplexMu1 W k₀ (R_b b₀)) ^ 4 / (simplexMu2 W k₀ (R_b b₀)) ^ 2) * Pbox)
          ≤ (1 / L_all ^ 2) * (((1296 / 625 : ℝ) * (L_all ^ 2 / (k₀ : ℝ) ^ 2)) * (2 * D_blk)) :=
            mul_le_mul hpre_inv (mul_le_mul hratio2 hPbox_le hPbox_nn
              (mul_nonneg (by norm_num) (div_nonneg (sq_nonneg L_all) (sq_nonneg _))))
              (mul_nonneg hratio_nn hPbox_nn) (div_nonneg zero_le_one (sq_nonneg L_all))
        _ = (2592 / 625 : ℝ) / (k₀ : ℝ) ^ 2 * D_blk := by
            field_simp [hL_all_pos.ne']; ring
        _ ≤ (5 / (k₀ : ℝ) ^ 2) * D_blk := by
            have hcoef : (2592 / 625 : ℝ) / (k₀ : ℝ) ^ 2 ≤ 5 / (k₀ : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right (by norm_num) (by positivity)
            exact mul_le_mul_of_nonneg_right hcoef hD_nn
    exact hS1.trans ((mul_le_mul_of_nonneg_left hS2 (by positivity)).trans hcomb)
  exact ⟨hL_all_1, hS_all_lo, hS_all_hi, hS_pair_hi, hc_vol_le, hdiag, hpair⟩

end Nat
