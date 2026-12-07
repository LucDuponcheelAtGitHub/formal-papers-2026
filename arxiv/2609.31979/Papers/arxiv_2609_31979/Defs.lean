module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Gonçalves, "A component-wise
   inequality for permutation matches", arXiv:2609.31979 (v1),
   https://arxiv.org/abs/2609.31979. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.AnagramMajorization
public import TauCeti.Probability.Distributions.Multinomial.Sampling

import Mathlib.Algebra.BigOperators.Fin

/-!
# Canonical Words, Match Counts, Match Vectors, and Sample Statistics

This module defines the basic combinatorial and probabilistic objects from
Felipe Gonçalves, *A component-wise inequality for permutation matches* (`arXiv:2609.31979v1`):

1. `multiplicityVectors d q` (`\mathscr{N}_{d,q}`): nonnegative integer tuples `n : Fin q → ℕ`
   summing to `d`.
2. `canonicalWord n` (`t(n)`) and `canonicalWordOn hn`: the nondecreasing canonical word of
   multiplicity vector `n`.
3. `matchCount n π` (`D_n(\pi)`), `matchCountOn hn π`, and `matchVector hn e` (`\mathscr{D}_n`):
   matching-position counts and vectors over `Equiv.Perm (Fin d)`.
4. `avgMatchStat phi n` (`A_\varphi(n)`), `sampleMultiplicity T` (`n(T)`), `uniformSimplex q`
   (`\theta_0`), and `rearrangementCount T` (`M(T)`).

## Main declarations

- `Papers.«arxiv-2609.31979».multiplicityVectors`
- `Papers.«arxiv-2609.31979».canonicalWord`
- `Papers.«arxiv-2609.31979».canonicalWordOn`
- `Papers.«arxiv-2609.31979».matchCount`
- `Papers.«arxiv-2609.31979».matchCountOn`
- `Papers.«arxiv-2609.31979».matchVector`
- `Papers.«arxiv-2609.31979».avgMatchStat`
- `Papers.«arxiv-2609.31979».sampleMultiplicity`
- `Papers.«arxiv-2609.31979».uniformSimplex`
- `Papers.«arxiv-2609.31979».rearrangementCount`
-/

@[expose] public section

open Finset
open scoped Nat NNReal

namespace Papers.arxiv_2609_31979

section CanonicalWords

/-- The finite set `\mathscr{N}_{d,q}` of multiplicity vectors `n : Fin q → ℕ` summing to `d`. -/
def multiplicityVectors (d q : ℕ) : Finset (Fin q → ℕ) :=
  Finset.piAntidiag Finset.univ d

/-- Definitional unfolding of `multiplicityVectors`. -/
theorem multiplicityVectors_def (d q : ℕ) :
    multiplicityVectors d q = Finset.piAntidiag Finset.univ d := rfl

/-- Membership characterization of `multiplicityVectors`. -/
@[simp, grind =]
theorem mem_multiplicityVectors_iff {d q : ℕ} {n : Fin q → ℕ} :
    n ∈ multiplicityVectors d q ↔ ∑ i : Fin q, n i = d := by
  simp [multiplicityVectors, Finset.mem_piAntidiag]

/-- Canonical block equivalence `(Σ i : Fin q, Fin (n i)) ≃ Fin d` when `∑ i, n i = d`. -/
def blockEquiv {d q : ℕ} {n : Fin q → ℕ} (hn : ∑ i : Fin q, n i = d) :
    (Σ i : Fin q, Fin (n i)) ≃ Fin d :=
  finSigmaFinEquiv.trans (finCongr hn)

/-- Definitional unfolding of `blockEquiv`. -/
theorem blockEquiv_def {d q : ℕ} {n : Fin q → ℕ} (hn : ∑ i : Fin q, n i = d) :
    blockEquiv hn = finSigmaFinEquiv.trans (finCongr hn) := rfl

/-- Evaluation of `blockEquiv` on a sigma pair. -/
@[simp, grind =]
theorem blockEquiv_apply {d q : ℕ} {n : Fin q → ℕ} (hn : ∑ i : Fin q, n i = d)
    (x : Σ i : Fin q, Fin (n i)) :
    blockEquiv hn x = finCongr hn (finSigmaFinEquiv x) := rfl

/-- Evaluation of `(blockEquiv hn).symm` on an index. -/
@[simp, grind =]
theorem blockEquiv_symm_apply {d q : ℕ} {n : Fin q → ℕ} (hn : ∑ i : Fin q, n i = d) (i : Fin d) :
    (blockEquiv hn).symm i = finSigmaFinEquiv.symm ((finCongr hn).symm i) := rfl

/-- The canonical word `t(n)` with multiplicity vector `n : Fin q → ℕ`. -/
def canonicalWord {q : ℕ} (n : Fin q → ℕ) : Fin (∑ i : Fin q, n i) → Fin q :=
  fun i ↦ (finSigmaFinEquiv.symm i).1

/-- Definitional unfolding of `canonicalWord`. -/
theorem canonicalWord_def {q : ℕ} (n : Fin q → ℕ) :
    canonicalWord n = fun i ↦ (finSigmaFinEquiv.symm i).1 := rfl

/-- The canonical word `t(n)` indexed by `Fin d` under `hn : ∑ i, n i = d`. -/
def canonicalWordOn {d q : ℕ} {n : Fin q → ℕ} (hn : ∑ i : Fin q, n i = d) : Fin d → Fin q :=
  Sigma.fst ∘ (blockEquiv hn).symm

/-- Definitional unfolding of `canonicalWordOn`. -/
theorem canonicalWordOn_def {d q : ℕ} {n : Fin q → ℕ} (hn : ∑ i : Fin q, n i = d) :
    canonicalWordOn hn = Sigma.fst ∘ (blockEquiv hn).symm := rfl

private lemma finSigmaFinEquiv_symm_fst_mono {q : ℕ} {n : Fin q → ℕ}
    {a b : Fin (∑ i : Fin q, n i)} (hab : a ≤ b) :
    (finSigmaFinEquiv.symm a).1 ≤ (finSigmaFinEquiv.symm b).1 := by
  by_contra hlt
  rw [not_le] at hlt
  set pa := finSigmaFinEquiv.symm a
  set pb := finSigmaFinEquiv.symm b
  have ha : (a : ℕ) = ∑ i : Fin pa.1, n (Fin.castLE pa.1.2.le i) + pa.2 := by
    simpa [pa] using finSigmaFinEquiv_apply pa
  have hb : (b : ℕ) = ∑ i : Fin pb.1, n (Fin.castLE pb.1.2.le i) + pb.2 := by
    simpa [pb] using finSigmaFinEquiv_apply pb
  have hlt' : pb.1.val < pa.1.val := hlt
  have hsum_le : ∑ i : Fin pb.1, n (Fin.castLE pb.1.2.le i) + n pb.1 ≤
      ∑ i : Fin pa.1, n (Fin.castLE pa.1.2.le i) := by
    let emb : Fin (pb.1.val + 1) ↪ Fin pa.1.val :=
      ⟨fun k ↦ ⟨k.1, Nat.lt_of_lt_of_le k.2 hlt'⟩,
        fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
    have hle1 : ∑ k : Fin (pb.1.val + 1), n (Fin.castLE (by omega) k) ≤
        ∑ i : Fin pa.1, n (Fin.castLE pa.1.2.le i) := by
      have hmap : ∑ k : Fin (pb.1.val + 1), n (Fin.castLE pa.1.2.le (emb k)) =
          ∑ k : Fin (pb.1.val + 1), n (Fin.castLE (by omega) k) := by
        refine Finset.sum_congr rfl fun k _ ↦ rfl
      rw [← hmap, ← Finset.sum_map Finset.univ emb (fun i ↦ n (Fin.castLE pa.1.2.le i))]
      exact Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
    have hsplit : ∑ k : Fin (pb.1.val + 1), n (Fin.castLE (by omega) k) =
        ∑ i : Fin pb.1, n (Fin.castLE pb.1.2.le i) + n pb.1 := by
      rw [Fin.sum_univ_castSucc]
      rfl
    omega
  have hpb2 : (pb.2 : ℕ) < n pb.1 := pb.2.2
  have hab' : (a : ℕ) ≤ b := hab
  omega

/-- The canonical word `canonicalWord n` is monotone (nondecreasing). -/
theorem canonicalWord_monotone {q : ℕ} (n : Fin q → ℕ) : Monotone (canonicalWord n) :=
  fun _ _ hab ↦ finSigmaFinEquiv_symm_fst_mono hab

/-- The canonical word `canonicalWordOn hn` is monotone (nondecreasing). -/
theorem canonicalWordOn_monotone {d q : ℕ} {n : Fin q → ℕ} (hn : ∑ i : Fin q, n i = d) :
    Monotone (canonicalWordOn hn) := fun _ _ hab ↦
  finSigmaFinEquiv_symm_fst_mono (Fin.le_def.mpr (by simpa using hab))

/-- Letter `l` appears `n l` times in `canonicalWord n`. -/
theorem card_filter_canonicalWord_eq {q : ℕ} (n : Fin q → ℕ) (l : Fin q) :
    #{i : Fin (∑ j : Fin q, n j) | canonicalWord n i = l} = n l := by
  have h1 : #{i : Fin (∑ j : Fin q, n j) | canonicalWord n i = l} =
      Fintype.card {p : (j : Fin q) × Fin (n j) // p.1 = l} := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquiv finSigmaFinEquiv.symm fun _ ↦ Iff.rfl)
  let e : {p : (j : Fin q) × Fin (n j) // p.1 = l} ≃ Fin (n l) :=
    { toFun := fun ⟨⟨_, a⟩, h⟩ ↦ Fin.cast (congrArg n h) a
      invFun := fun a ↦ ⟨⟨l, a⟩, rfl⟩
      left_inv := fun ⟨⟨_, _⟩, h⟩ ↦ by subst h; rfl
      right_inv := fun _ ↦ rfl }
  exact h1.trans ((Fintype.card_congr e).trans (Fintype.card_fin (n l)))

/-- Letter `l` appears `n l` times in `canonicalWordOn hn`. -/
theorem card_filter_canonicalWordOn_eq {d q : ℕ} {n : Fin q → ℕ}
    (hn : ∑ i : Fin q, n i = d) (l : Fin q) :
    #{i : Fin d | canonicalWordOn hn i = l} = n l := by
  have heq : #{i : Fin d | canonicalWordOn hn i = l} =
      #{i : Fin (∑ j : Fin q, n j) | canonicalWord n i = l} := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    refine Fintype.card_congr (Equiv.subtypeEquiv (finCongr hn).symm fun i ↦ ?_)
    simp [canonicalWordOn, canonicalWord, blockEquiv]
  exact heq.trans (card_filter_canonicalWord_eq n l)

end CanonicalWords

section MatchCounts

/-- The number of matching positions `D_n(π)` of `π : Perm (Fin (∑ i, n i))` on `t(n)`. -/
def matchCount {q : ℕ} (n : Fin q → ℕ) (π : Equiv.Perm (Fin (∑ i : Fin q, n i))) : ℕ :=
  #{i : Fin (∑ j : Fin q, n j) | canonicalWord n i = canonicalWord n (π i)}

/-- Definitional unfolding of `matchCount`. -/
theorem matchCount_def {q : ℕ} (n : Fin q → ℕ) (π : Equiv.Perm (Fin (∑ i : Fin q, n i))) :
    matchCount n π =
      #{i : Fin (∑ j : Fin q, n j) | canonicalWord n i = canonicalWord n (π i)} := rfl

/-- The number of matching positions `D_n(π)` of `π : Perm (Fin d)` when `∑ i, n i = d`. -/
def matchCountOn {d q : ℕ} {n : Fin q → ℕ} (hn : ∑ i : Fin q, n i = d)
    (π : Equiv.Perm (Fin d)) : ℕ :=
  #{i : Fin d | canonicalWordOn hn i = canonicalWordOn hn (π i)}

/-- Definitional unfolding of `matchCountOn`. -/
theorem matchCountOn_def {d q : ℕ} {n : Fin q → ℕ} (hn : ∑ i : Fin q, n i = d)
    (π : Equiv.Perm (Fin d)) :
    matchCountOn hn π = #{i : Fin d | canonicalWordOn hn i = canonicalWordOn hn (π i)} := rfl

/-- `matchCount n π` is at most the word length `∑ i, n i`. -/
theorem matchCount_le_sum {q : ℕ} (n : Fin q → ℕ) (π : Equiv.Perm (Fin (∑ i : Fin q, n i))) :
    matchCount n π ≤ ∑ i : Fin q, n i := by
  simpa only [matchCount_def, Finset.card_univ, Fintype.card_fin] using
    Finset.card_filter_le (Finset.univ : Finset (Fin (∑ j : Fin q, n j))) _

/-- `matchCountOn hn π` is at most `d`. -/
theorem matchCountOn_le {d q : ℕ} {n : Fin q → ℕ} (hn : ∑ i : Fin q, n i = d)
    (π : Equiv.Perm (Fin d)) : matchCountOn hn π ≤ d := by
  simpa only [matchCountOn_def, Finset.card_univ, Fintype.card_fin] using
    Finset.card_filter_le (Finset.univ : Finset (Fin d)) _

/-- Transporting `matchCountOn hn π` across `blockEquiv hn` yields the diagonal sum of the
contingency matrix `permContingencyMatrix Sigma.fst η` on `Σ i, Fin (n i)`. -/
theorem matchCountOn_eq_sum_diag {d q : ℕ} {n : Fin q → ℕ} (hn : ∑ i : Fin q, n i = d)
    (π : Equiv.Perm (Fin d)) :
    matchCountOn hn π =
      ∑ l : Fin q,
        Equiv.Perm.permContingencyMatrix (Sigma.fst : (Σ i : Fin q, Fin (n i)) → Fin q)
          (Equiv.permCongr (blockEquiv hn).symm π) l l := by
  classical
  let η : Equiv.Perm (Σ i : Fin q, Fin (n i)) := Equiv.permCongr (blockEquiv hn).symm π
  have hcard : matchCountOn hn π =
      #{x : Σ i : Fin q, Fin (n i) | x.1 = (η x).1} := by
    rw [matchCountOn_def, ← Fintype.card_subtype, ← Fintype.card_subtype]
    refine Fintype.card_congr (Equiv.subtypeEquiv (blockEquiv hn).symm fun i ↦ ?_)
    simp [canonicalWordOn, η]
  rw [hcard]
  simp_rw [Equiv.Perm.permContingencyMatrix_apply, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x.1 = (η x).1
  · rw [ite_eq_left hx, Finset.sum_eq_single x.1]
    · have h1 : x.1 = x.1 ∧ (η x).1 = x.1 := ⟨rfl, hx.symm⟩
      rw [ite_eq_left h1]
    · intro l _ hne; simp [hne.symm]
    · intro hnot; exact absurd (Finset.mem_univ x.1) hnot
  · rw [ite_eq_right hx]
    exact (Finset.sum_eq_zero fun l _ ↦ ite_eq_right fun ⟨h1, h2⟩ ↦ hx (h1.trans h2.symm)).symm

/-- Transport between `matchCount` and `matchCountOn`. -/
theorem matchCountOn_eq_matchCount {d q : ℕ} {n : Fin q → ℕ} (hn : ∑ i : Fin q, n i = d)
    (π : Equiv.Perm (Fin d)) :
    matchCountOn hn π = matchCount n (Equiv.permCongr (finCongr hn).symm π) := by
  rw [matchCountOn_def, matchCount_def, ← Fintype.card_subtype, ← Fintype.card_subtype]
  refine Fintype.card_congr (Equiv.subtypeEquiv (finCongr hn).symm fun i ↦ ?_)
  simp [canonicalWordOn, canonicalWord, blockEquiv]

private def permAlphaEquiv {d q : ℕ} {n : Fin q → ℕ} (σ : Equiv.Perm (Fin q))
    (hn : ∑ i : Fin q, n i = d) (hnσ : ∑ i : Fin q, (n ∘ σ) i = d) : Fin d ≃ Fin d :=
  let eSigma : (Σ i : Fin q, Fin ((n ∘ σ) i)) ≃ (Σ i : Fin q, Fin (n i)) :=
    { toFun := fun ⟨i, a⟩ ↦ ⟨σ i, a⟩
      invFun := fun ⟨j, b⟩ ↦ ⟨σ.symm j, Fin.cast (by simp) b⟩
      left_inv := fun ⟨i, a⟩ ↦ by
        refine Sigma.ext (σ.symm_apply_apply i) ?_
        dsimp only
        rw [Fin.heq_ext_iff (by simp)]
        rfl
      right_inv := fun ⟨j, b⟩ ↦ by
        refine Sigma.ext (σ.apply_symm_apply j) ?_
        dsimp only
        rw [Fin.heq_ext_iff (by simp)]
        rfl }
  (blockEquiv hnσ).symm.trans (eSigma.trans (blockEquiv hn))

private lemma matchCountOn_permAlphaEquiv {d q : ℕ} {n : Fin q → ℕ} (σ : Equiv.Perm (Fin q))
    (hn : ∑ i : Fin q, n i = d) (hnσ : ∑ i : Fin q, (n ∘ σ) i = d) (π : Equiv.Perm (Fin d)) :
    matchCountOn hn (Equiv.permCongr (permAlphaEquiv σ hn hnσ) π) = matchCountOn hnσ π := by
  set eFin := permAlphaEquiv σ hn hnσ
  rw [matchCountOn_def, matchCountOn_def, ← Fintype.card_subtype, ← Fintype.card_subtype]
  refine (Fintype.card_congr (Equiv.subtypeEquiv eFin fun i ↦ ?_)).symm
  have hword : ∀ x : Fin d, canonicalWordOn hn (eFin x) = σ (canonicalWordOn hnσ x) := fun x ↦ by
    simp only [canonicalWordOn_def, Function.comp_apply, eFin, permAlphaEquiv, Equiv.trans_apply,
      Equiv.symm_apply_apply, Equiv.coe_fn_mk]
  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, hword, σ.apply_eq_iff_eq]

/-- For a permutation `σ : Perm (Fin q)` of the alphabet, `matchCount` on `n ∘ σ` agrees with
`matchCount` on `n` via a canonical permutation equivalence. -/
theorem card_filter_matchCountOn_comp_perm {d q : ℕ} {n : Fin q → ℕ} (σ : Equiv.Perm (Fin q))
    (hn : ∑ i : Fin q, n i = d) (hnσ : ∑ i : Fin q, (n ∘ σ) i = d) (k : ℕ) :
    #{π : Equiv.Perm (Fin d) | matchCountOn hnσ π ≤ k} =
      #{π : Equiv.Perm (Fin d) | matchCountOn hn π ≤ k} := by
  refine Finset.card_equiv (Equiv.permCongr (permAlphaEquiv σ hn hnσ)) fun π ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, matchCountOn_permAlphaEquiv]

/-- The match vector `\mathscr{D}_n` indexed by `Fin (d !)` via `e : Perm (Fin d) ≃ Fin (d !)`. -/
def matchVector {d q : ℕ} {n : Fin q → ℕ} (hn : ∑ i : Fin q, n i = d)
    (e : Equiv.Perm (Fin d) ≃ Fin (d !)) : Fin (d !) → ℕ :=
  fun k ↦ matchCountOn hn (e.symm k)

/-- Definitional unfolding of `matchVector`. -/
theorem matchVector_def {d q : ℕ} {n : Fin q → ℕ} (hn : ∑ i : Fin q, n i = d)
    (e : Equiv.Perm (Fin d) ≃ Fin (d !)) :
    matchVector hn e = fun k ↦ matchCountOn hn (e.symm k) := rfl

/-- The decreasing rearrangement of `matchVector hn e` is independent of the enumeration `e`. -/
theorem decSort_matchVector_eq_of_equiv {d q : ℕ} {n : Fin q → ℕ} (hn : ∑ i : Fin q, n i = d)
    (e₁ e₂ : Equiv.Perm (Fin d) ≃ Fin (d !)) :
    TauCeti.decSort (matchVector hn e₁) = TauCeti.decSort (matchVector hn e₂) := by
  have hcomp : matchVector hn e₁ = matchVector hn e₂ ∘ (e₁.symm.trans e₂) := by
    ext k; simp [matchVector]
  rw [hcomp, TauCeti.decSort_comp_perm]

end MatchCounts

section StatisticsAndSimplex

/-- The average permutation-match statistic
`A_\varphi(n) = (d!)⁻¹ ∑_{\pi \in S_d} \varphi(D_n(\pi)/d)` where `d = ∑ i, n i`. -/
noncomputable def avgMatchStat {q : ℕ} (phi : ℝ → ℝ) (n : Fin q → ℕ) : ℝ :=
  (((∑ i : Fin q, n i)! : ℕ) : ℝ)⁻¹ *
    ∑ π : Equiv.Perm (Fin (∑ i : Fin q, n i)),
      phi ((matchCount n π : ℝ) / (∑ i : Fin q, n i : ℝ))

/-- Definitional unfolding of `avgMatchStat`. -/
theorem avgMatchStat_def {q : ℕ} (phi : ℝ → ℝ) (n : Fin q → ℕ) :
    avgMatchStat phi n =
      (((∑ i : Fin q, n i)! : ℕ) : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin (∑ i : Fin q, n i)),
          phi ((matchCount n π : ℝ) / (∑ i : Fin q, n i : ℝ)) := rfl

/-- Expression of `avgMatchStat phi n` over `Equiv.Perm (Fin d)` when `∑ i, n i = d`. -/
theorem avgMatchStat_eq_of_sum_eq {d q : ℕ} (phi : ℝ → ℝ) {n : Fin q → ℕ}
    (hn : ∑ i : Fin q, n i = d) :
    avgMatchStat phi n =
      ((d ! : ℕ) : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin d), phi ((matchCountOn hn π : ℝ) / (d : ℝ)) := by
  subst hn
  rw [avgMatchStat_def]
  congr 1
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hmc : matchCount n π = matchCountOn rfl π := by
    rw [matchCountOn_eq_matchCount rfl]
    congr 1
  rw [hmc]
  push_cast
  rfl

/-- `avgMatchStat phi` is invariant under permutations of the alphabet coordinates. -/
theorem avgMatchStat_comp_perm {q : ℕ} (phi : ℝ → ℝ) (n : Fin q → ℕ) (σ : Equiv.Perm (Fin q)) :
    avgMatchStat phi (n ∘ σ) = avgMatchStat phi n := by
  set d := ∑ i : Fin q, n i
  have hn : ∑ i : Fin q, n i = d := rfl
  have hnσ : ∑ i : Fin q, (n ∘ σ) i = d := Equiv.sum_comp σ n
  rw [avgMatchStat_eq_of_sum_eq phi hnσ, avgMatchStat_eq_of_sum_eq phi hn]
  congr 1
  refine Fintype.sum_equiv (Equiv.permCongr (permAlphaEquiv σ hn hnσ)) _ _ fun π ↦ ?_
  rw [matchCountOn_permAlphaEquiv]

/-- Whenever `phi` maps `[0, 1]` into a convex interval `I`, `avgMatchStat phi n ∈ I`. -/
theorem avgMatchStat_mem_convex {q : ℕ} {I : Set ℝ} (hI : Convex ℝ I) {phi : ℝ → ℝ}
    (hphi : ∀ x ∈ Set.Icc (0 : ℝ) 1, phi x ∈ I) (n : Fin q → ℕ) :
    avgMatchStat phi n ∈ I := by
  rw [avgMatchStat_def]
  have hcard : (Fintype.card (Equiv.Perm (Fin (∑ i : Fin q, n i))) : ℝ) =
      ((∑ i : Fin q, n i)! : ℕ) := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have hsum_w : ∑ _π : Equiv.Perm (Fin (∑ i : Fin q, n i)),
      (((∑ i : Fin q, n i)! : ℕ) : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, mul_inv_cancel₀ (by positivity)]
  have hmem : ∀ π : Equiv.Perm (Fin (∑ i : Fin q, n i)),
      phi ((matchCount n π : ℝ) / (∑ i : Fin q, n i : ℝ)) ∈ I := fun π ↦ by
    refine hphi _ ⟨by positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
    exact_mod_cast matchCount_le_sum n π
  have hcv := hI.sum_mem (fun _ _ ↦ by positivity) hsum_w (fun π _ ↦ hmem π)
  simpa only [smul_eq_mul, ← Finset.mul_sum] using hcv

/-- Multiplicity vector `n(T)` of a sample `T : Fin d → Fin q`. -/
def sampleMultiplicity {d q : ℕ} (T : Fin d → Fin q) : Fin q → ℕ :=
  fun i ↦ #{j : Fin d | T j = i}

/-- Definitional unfolding of `sampleMultiplicity`. -/
theorem sampleMultiplicity_def {d q : ℕ} (T : Fin d → Fin q) (i : Fin q) :
    sampleMultiplicity T i = #{j : Fin d | T j = i} := rfl

/-- The coordinates of `sampleMultiplicity T` sum to `d`. -/
@[simp, grind =]
theorem sum_sampleMultiplicity {d q : ℕ} (T : Fin d → Fin q) :
    ∑ i : Fin q, sampleMultiplicity T i = d := by
  simp_rw [sampleMultiplicity_def, Finset.card_filter]
  rw [Finset.sum_comm]
  simp

/-- The uniform probability distribution `\theta_0` on `Fin q` (for `q ≥ 1`). -/
noncomputable def uniformSimplex (q : ℕ) [NeZero q] : Convexity.StdSimplex ℝ≥0 (Fin q) where
  weights := Finsupp.equivFunOnFinite.symm fun _ ↦ ((q : ℝ≥0)⁻¹)
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp [NeZero.ne q]

/-- Each coordinate of `uniformSimplex q` has weight `1 / q`. -/
@[simp, grind =]
theorem uniformSimplex_weights {q : ℕ} [NeZero q] (i : Fin q) :
    (uniformSimplex q).weights i = (q : ℝ≥0)⁻¹ := by
  simp [uniformSimplex]

/-- Number `M(T)` of distinct rearrangements of a sample `T : Fin d → Fin q`. -/
def rearrangementCount {d q : ℕ} (T : Fin d → Fin q) : ℕ :=
  (Equiv.Perm.colorAnagrams T).toFinset.card

/-- Definitional unfolding of `rearrangementCount`. -/
theorem rearrangementCount_def {d q : ℕ} (T : Fin d → Fin q) :
    rearrangementCount T = (Equiv.Perm.colorAnagrams T).toFinset.card := rfl

/-- `rearrangementCount T` equals the cardinality of the orbit `{T ∘ π | π ∈ S_d}`. -/
theorem rearrangementCount_eq_card_image {d q : ℕ} (T : Fin d → Fin q) :
    rearrangementCount T = (Finset.univ.image fun π : Equiv.Perm (Fin d) ↦ T ∘ π).card := by
  rw [rearrangementCount_def]
  congr 1
  ext w
  simp only [Set.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and,
    Equiv.Perm.mem_colorAnagrams_iff_exists_perm]
  exact ⟨fun ⟨π, h⟩ ↦ ⟨π, h.symm⟩, fun ⟨π, h⟩ ↦ ⟨π, h.symm⟩⟩

private lemma colorAnagrams_sigma_ext {d q : ℕ} {T : Fin d → Fin q}
    {w₁ w₂ : Equiv.Perm.colorAnagrams T} (hw : w₁ = w₂)
    (f₁ : (i : Fin q) → {j : Fin d // w₁.1 j = i} ≃ {j : Fin d // T j = i})
    (f₂ : (i : Fin q) → {j : Fin d // w₂.1 j = i} ≃ {j : Fin d // T j = i})
    (hf : ∀ i j (h1 : w₁.1 j = i) (h2 : w₂.1 j = i),
      (f₁ i ⟨j, h1⟩).1 = (f₂ i ⟨j, h2⟩).1) :
    (⟨w₁, f₁⟩ : Σ w : Equiv.Perm.colorAnagrams T,
        (i : Fin q) → {j : Fin d // w.1 j = i} ≃ {j : Fin d // T j = i}) =
      ⟨w₂, f₂⟩ := by
  subst hw
  refine Sigma.ext rfl (heq_of_eq (funext fun i ↦ Equiv.ext fun ⟨j, hj⟩ ↦ ?_))
  exact Subtype.ext (hf i j hj hj)

private noncomputable def colorAnagramsFiberEquiv {d q : ℕ} (T : Fin d → Fin q) :
    Equiv.Perm (Fin d) ≃
      Σ w : Equiv.Perm.colorAnagrams T, ((i : Fin q) → {j : Fin d // w.1 j = i} ≃
        {j : Fin d // T j = i}) where
  toFun := fun π ↦
    ⟨⟨T ∘ π, Equiv.Perm.mem_colorAnagrams_iff_exists_perm.mpr ⟨π, rfl⟩⟩, fun i ↦
      { toFun := fun ⟨j, hj⟩ ↦ ⟨π j, hj⟩
        invFun := fun ⟨k, hk⟩ ↦ ⟨π.symm k, by simp [Function.comp_apply, hk]⟩
        left_inv := fun ⟨j, _⟩ ↦ by apply Subtype.ext; simp
        right_inv := fun ⟨k, _⟩ ↦ by apply Subtype.ext; simp }⟩
  invFun := fun ⟨w, f⟩ ↦
    let eL : Fin d ≃ Σ i : Fin q, {j : Fin d // w.1 j = i} :=
      { toFun := fun j ↦ ⟨w.1 j, ⟨j, rfl⟩⟩
        invFun := fun p ↦ p.2.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, ⟨j, hj⟩⟩ ↦ by subst hj; rfl }
    let eR : (Σ i : Fin q, {j : Fin d // T j = i}) ≃ Fin d :=
      { toFun := fun p ↦ p.2.1
        invFun := fun k ↦ ⟨T k, ⟨k, rfl⟩⟩
        left_inv := fun ⟨_, ⟨k, hk⟩⟩ ↦ by subst hk; rfl
        right_inv := fun _ ↦ rfl }
    eL.trans ((Equiv.sigmaCongrRight f).trans eR)
  left_inv := fun π ↦ by
    ext j
    simp [Equiv.trans_apply, Equiv.sigmaCongrRight_apply]
  right_inv := fun ⟨w, f⟩ ↦ by
    let eL : Fin d ≃ Σ i : Fin q, {j : Fin d // w.1 j = i} :=
      { toFun := fun j ↦ ⟨w.1 j, ⟨j, rfl⟩⟩
        invFun := fun p ↦ p.2.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, ⟨j, hj⟩⟩ ↦ by subst hj; rfl }
    let eR : (Σ i : Fin q, {j : Fin d // T j = i}) ≃ Fin d :=
      { toFun := fun p ↦ p.2.1
        invFun := fun k ↦ ⟨T k, ⟨k, rfl⟩⟩
        left_inv := fun ⟨_, ⟨k, hk⟩⟩ ↦ by subst hk; rfl
        right_inv := fun _ ↦ rfl }
    let π0 : Equiv.Perm (Fin d) := eL.trans ((Equiv.sigmaCongrRight f).trans eR)
    have hw : (⟨T ∘ π0, Equiv.Perm.mem_colorAnagrams_iff_exists_perm.mpr ⟨π0, rfl⟩⟩ :
        Equiv.Perm.colorAnagrams T) = w :=
      Subtype.ext (funext fun j ↦ (f (w.1 j) ⟨j, rfl⟩).2)
    refine colorAnagrams_sigma_ext hw _ _ fun i j _ h2 ↦ ?_
    dsimp only
    subst h2
    rfl

/-- `rearrangementCount T * ∏ i, (sampleMultiplicity T i)! = d !`. -/
theorem rearrangementCount_mul_prod_factorial_eq {d q : ℕ} (T : Fin d → Fin q) :
    rearrangementCount T * ∏ i : Fin q, (sampleMultiplicity T i)! = d ! := by
  classical
  have hcard := Fintype.card_congr (colorAnagramsFiberEquiv T)
  rw [Fintype.card_perm, Fintype.card_fin, Fintype.card_sigma] at hcard
  have hfib : ∀ w : Equiv.Perm.colorAnagrams T,
      Fintype.card ((i : Fin q) → {j : Fin d // w.1 j = i} ≃ {j : Fin d // T j = i}) =
        ∏ i : Fin q, (sampleMultiplicity T i)! := fun w ↦ by
    rw [Fintype.card_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hc1 : Fintype.card {j : Fin d // T j = i} = sampleMultiplicity T i := by
      rw [Fintype.card_subtype, sampleMultiplicity_def]
    have hc2 : Fintype.card {j : Fin d // w.1 j = i} = Fintype.card {j : Fin d // T j = i} := by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact (Equiv.Perm.mem_colorAnagrams_iff.mp w.2) i
    have heq := Fintype.card_congr
      (Equiv.equivCongr (Fintype.equivOfCardEq hc2) (Equiv.refl {j : Fin d // T j = i}))
    rw [heq, Fintype.card_perm, hc1]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Set.toFinset_card, ← rearrangementCount_def] at hcard
  exact hcard.symm

/-- Exact multinomial formula for `rearrangementCount`: `M(T) = d ! / ∏ i, (n_i(T))!`. -/
theorem rearrangementCount_eq_factorial_div_prod_factorial {d q : ℕ} (T : Fin d → Fin q) :
    rearrangementCount T = d ! / ∏ i : Fin q, (sampleMultiplicity T i)! := by
  rw [← rearrangementCount_mul_prod_factorial_eq T, Nat.mul_div_cancel]
  exact Finset.prod_pos fun i _ ↦ Nat.factorial_pos _

/-- `rearrangementCount T` equals `Nat.multinomial Finset.univ (sampleMultiplicity T)`. -/
theorem rearrangementCount_eq_multinomial {d q : ℕ} (T : Fin d → Fin q) :
    rearrangementCount T = Nat.multinomial Finset.univ (sampleMultiplicity T) := by
  have hspec := Nat.multinomial_spec Finset.univ (sampleMultiplicity T)
  rw [sum_sampleMultiplicity] at hspec
  have hmul : rearrangementCount T * ∏ i : Fin q, (sampleMultiplicity T i)! =
      Nat.multinomial Finset.univ (sampleMultiplicity T) *
        ∏ i : Fin q, (sampleMultiplicity T i)! := by
    rw [rearrangementCount_mul_prod_factorial_eq T, mul_comm, hspec]
  exact Nat.eq_of_mul_eq_mul_right (Finset.prod_pos fun i _ ↦ Nat.factorial_pos _) hmul

end StatisticsAndSimplex

end Papers.arxiv_2609_31979
