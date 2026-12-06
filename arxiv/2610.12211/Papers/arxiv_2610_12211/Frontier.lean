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

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.InformationTheory.RateDistortion.Defs
public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2610_12211.Converse
public import Papers.arxiv_2610_12211.Duality

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Exact Information Frontier, Zero-Error Water-Filling, and Symmetry Benchmarks

Formalizes the exact causal information frontier, zero-error coverage-polytope and water-filling
formulas, transitive symmetry and uniform list-Fano benchmarks, worked finite-world examples, the
random-budget counterexample, and the zero-verification Erokhin $\epsilon$-entropy equivalence
under standard Lean axioms (`arXiv:2610.12211v1`).

## Main declarations & source correspondence
- Theorem 2 (`thm:exact`) & Appendix B tail decomposition: `thm2_converse_stopped`,
  `thm2_converse_stopped_ge`, `thm2_hardcap`, `thm2_hardcap_as`, `thm2_attained_single_call`,
  `thm2_isLeast`, `thm2_isLeast_as`, `thm2_tail_decomposition`.
- Corollary 12 (`cor:zero`, eqs. (26)–(27)) & Appendix D polytope (`app:zero`): `covVec`,
  `covPolytopePos`, `covVec_mem_convexHull_iff`, `cor12_polytope`,
  `maximalListPolytope_iff_hypersimplex`, `cor12_all_listed`, `exists_tau_support`,
  `waterfilling_lower_support`, `cor12_exists_tau`, `cor12_clip`.
- Worked $(0.8, 0.1, 0.1)$ example (`sec:zero`, `app:zero`): `exPrior08`, `exRefPrior08`,
  `exChan08`, `exPrior08_Rn_one`, `exPrior08_opt_covVec_unique`, `exChan08_zero_error_and_entropy`,
  `exPrior08_dual_comparison`.
- Symmetry, list-Fano eq. (28), halving, & $M = 4$ overlap (`sec:main`, `sec:zero`, `app:zero`):
  `transitive_attains`, `eq28_uniform`, `eq28_zero_error`, `eq28_halving_converse`, `eq28_halving`,
  `f4`, `ex_M4_overlap`.
- Random-budget counterexample (`sec:zero`) & Erokhin $\epsilon$-entropy (`sec:fixed`):
  `Proto.nLaw`, `Proto.pVerifEq`, `Proto.sum_nLaw_range_succ_eq_haltLe`, `permShuffleProto`,
  `random_budget_counterexample`, `listCand_zero_eq_empty_or_singleton`, `Rn_zero_uniq_eq_erokhin`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory

namespace Papers.arxiv_2610_12211

section Helpers

private lemma toReal_pos_of_ne_zero {α : Type*} {p : PMF α} {x : α} (hx : p x ≠ 0) :
    0 < (p x).toReal := ENNReal.toReal_pos hx (p.apply_ne_top x)

private lemma listCand_nonempty {Y : Type*} (n : ℕ) : Nonempty (ListCand Y n) :=
  ⟨⟨∅, Nat.zero_le _⟩⟩

private lemma pSucc_nonneg {Θ Y Z : Type*} [Fintype Θ] [Fintype Z]
    (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) (t : Proto Θ Y Z) (q : PMF Θ) (n : ℕ) :
    0 ≤ t.pSucc f G q n := by
  rw [Proto.pSucc_def]
  exact Finset.sum_nonneg fun θ _ ↦ mul_nonneg ENNReal.toReal_nonneg (Proto.succ_nonneg f G t θ n)

private lemma pSucc_le_one {Θ Y Z : Type*} [Fintype Θ] [Fintype Z]
    (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) (t : Proto Θ Y Z) (q : PMF Θ) (n : ℕ) :
    t.pSucc f G q n ≤ 1 := by
  rw [Proto.pSucc_def]
  exact q.sum_toReal_mul_le Finset.univ zero_le_one fun θ _ ↦ Proto.succ_le_one f G t θ n

private lemma pAcc_eq_pSucc_of_vdepth_le {Θ Y Z : Type*} [Fintype Θ] [Fintype Z]
    (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) {t : Proto Θ Y Z} (q : PMF Θ) {n : ℕ}
    (hv : t.vdepth ≤ n) : t.pAcc f G q = t.pSucc f G q n := by
  rw [Proto.pAcc_def, Proto.pSucc_def]
  exact Finset.sum_congr rfl fun θ _ ↦ by rw [Proto.succ_eq_acc_of_vdepth_le f G hv θ]

private lemma weightPMF_toReal_eq_self {Θ : Type*} [Fintype Θ] (q : PMF Θ) :
    weightPMF (fun θ ↦ (q θ).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
      (by rw [q.sum_toReal_eq_one]; exact zero_lt_one) = q := by
  ext θ; refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ θ) (q.apply_ne_top θ)).mp ?_
  rw [weightPMF_toReal, q.sum_toReal_eq_one, div_one]

end Helpers

/-! ### Theorem 2 (`thm:exact`): converses, single-call achievability, and tail decomposition -/

section Theorem2

/-- Stopped-event converse: for any protocol `t` and integer `n`,
$\mathcal{R}_n(q, \mathbb{P}(\mathrm{acc} = 1, N \le n)) \le B_{\mathrm{aux}}$. -/
theorem thm2_converse_stopped {Θ Y Z : Type*} [Fintype Θ] [Fintype Y] [Nonempty Y] [Fintype Z]
    [Nonempty Z] (f : Θ → Y → Bool) (q : PMF Θ) (hacc : ∀ θ, ∃ y, f θ y = true)
    (t : Proto Θ Y Z) (n : ℕ) :
    Rn f n q (t.pSucc f exactVerifier q n) ≤ t.baux f exactVerifier fun θ ↦ (q θ).toReal := by
  rw [thm2_dual f n q hacc ⟨pSucc_nonneg f _ t q n, pSucc_le_one f _ t q n⟩]
  refine csSup_le ⟨_, q, Set.Subset.rfl, rfl⟩ ?_
  rintro _ ⟨r, hqr, rfl⟩; linarith [selective_converse f t hqr n]

/-- Stopped-threshold converse: if $s \le \mathbb{P}(\mathrm{acc} = 1, N \le n)$,
then $\mathcal{R}_n(q, s) \le B_{\mathrm{aux}}$. -/
theorem thm2_converse_stopped_ge {Θ Y Z : Type*} [Fintype Θ] [Fintype Y] [Nonempty Y] [Fintype Z]
    [Nonempty Z] (f : Θ → Y → Bool) (q : PMF Θ) (hacc : ∀ θ, ∃ y, f θ y = true)
    (t : Proto Θ Y Z) (n : ℕ) {s : ℝ} (hs : s ≤ t.pSucc f exactVerifier q n) :
    Rn f n q s ≤ t.baux f exactVerifier fun θ ↦ (q θ).toReal :=
  (Rn_mono f n q hacc hs (pSucc_le_one f exactVerifier t q n)).trans
    (thm2_converse_stopped f q hacc t n)

/-- Pathwise verification-cap converse: under `t.vdepth ≤ n` and $s \le \mathbb{P}(\mathrm{acc}
= 1)$, $\mathcal{R}_n(q, s) \le B_{\mathrm{aux}}$. -/
theorem thm2_hardcap {Θ Y Z : Type*} [Fintype Θ] [Fintype Y] [Nonempty Y] [Fintype Z]
    [Nonempty Z] (f : Θ → Y → Bool) (q : PMF Θ) (hacc : ∀ θ, ∃ y, f θ y = true)
    (t : Proto Θ Y Z) (n : ℕ) (hv : t.vdepth ≤ n) {s : ℝ} (hs : s ≤ t.pAcc f exactVerifier q) :
    Rn f n q s ≤ t.baux f exactVerifier fun θ ↦ (q θ).toReal :=
  thm2_converse_stopped_ge f q hacc t n (hs.trans_eq (pAcc_eq_pSucc_of_vdepth_le f _ q hv))

/-- Almost-sure verification-cap converse: under `N ≤ n` `q`-almost surely and
$s \le \mathbb{P}(\mathrm{acc} = 1)$, $\mathcal{R}_n(q, s) \le B_{\mathrm{aux}}$. -/
theorem thm2_hardcap_as {Θ Y Z : Type*} [Fintype Θ] [Fintype Y] [Nonempty Y] [Fintype Z]
    [Nonempty Z] (f : Θ → Y → Bool) (q : PMF Θ) (hacc : ∀ θ, ∃ y, f θ y = true)
    (t : Proto Θ Y Z) (n : ℕ) (has : ∀ θ ∈ q.support, t.haltLe f exactVerifier θ n = 1)
    {s : ℝ} (hs : s ≤ t.pAcc f exactVerifier q) :
    Rn f n q s ≤ t.baux f exactVerifier fun θ ↦ (q θ).toReal := by
  have hpr := Proto.as_to_sure f exactVerifier q t n has
  have hcon := thm2_converse_stopped_ge f q hacc (t.prune n) n (hpr.2.1.symm ▸ hs)
  rwa [hpr.2.2.2.2] at hcon

/-- Single-call upfront achievability: for $s \le 1$, $\mathcal{R}_n(q, s)$ is attained by
a single auxiliary observation before any target verification (`IsSourceFirst`, one `.call`,
`vdepth ≤ n`, and `B_aux = R_n(q, s)`). -/
theorem thm2_attained_single_call {Θ Y : Type*} [Fintype Θ] [Fintype Y] [Nonempty Y]
    (f : Θ → Y → Bool) (n : ℕ) (q : PMF Θ) (hacc : ∀ θ, ∃ y, f θ y = true)
    {s : ℝ} (hs : s ≤ 1) :
    ∃ (W : DiscreteChannel Θ (ListCand Y n)) (next : ListCand Y n → Proto Θ Y (ListCand Y n)),
      let t : Proto Θ Y (ListCand Y n) := .call W next
      s ≤ listCov f q W ∧ channelMutualInfo q W = Rn f n q s ∧
        (∀ L, (next L).IsTargetOnly) ∧ t.IsSourceFirst ∧ t.vdepth ≤ n ∧ t.qdepth = 1 ∧
        (∀ θ, t.ecalls f exactVerifier θ = 1) ∧ s ≤ t.pAcc f exactVerifier q ∧
        t.baux f exactVerifier (fun θ ↦ (q θ).toReal) = Rn f n q s := by
  obtain ⟨W, hW_cov, hW_I⟩ := Rn_attained f n q hacc hs
  let d : Y := Classical.arbitrary Y
  let next (L : ListCand Y n) : Proto Θ Y (ListCand Y n) := listProto d L.val.toList
  let t : Proto Θ Y (ListCand Y n) := .call W next
  have hto (L : ListCand Y n) : (next L).IsTargetOnly := listProto_isTargetOnly d L.val.toList
  have isTO_to_SF : ∀ {p : Proto Θ Y (ListCand Y n)}, p.IsTargetOnly → p.IsSourceFirst := by
    intro p hp; induction p with
    | stop _ => trivial | verify _ _ _ => exact hp | call _ _ _ => exact hp.elim
    | rand _ _ ih => exact fun z ↦ ih z (hp z)
  have hv : t.vdepth ≤ n := Finset.sup_le fun L _ ↦ (listProto_vdepth_le d L.val.toList).trans
    (by rw [Finset.length_toList]; have := L.card_le; omega)
  have hqd : t.qdepth = 1 := by
    have h0 (L : ListCand Y n) : (next L).qdepth = 0 := listProto_qdepth d L.val.toList
    simp [t, h0]
  have hec (θ : Θ) : t.ecalls f exactVerifier θ = 1 := by
    have h0 (L : ListCand Y n) : (next L).ecalls f exactVerifier θ = 0 :=
      listProto_ecalls d f exactVerifier L.val.toList θ
    simp [t, h0]
  have hpacc : s ≤ t.pAcc f exactVerifier q := by
    refine hW_cov.trans ?_; rw [listCov_def, Proto.pAcc_def]
    refine Finset.sum_le_sum fun θ _ ↦ ?_; simp only [t, Proto.acc_call, Finset.mul_sum]
    refine Finset.sum_le_sum fun L _ ↦ ?_
    have hle := (cov_le_listProto_succ (Z := ListCand Y n) d f L.val n L.card_le θ).trans
      (Proto.succ_le_acc f exactVerifier (next L) θ n)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg
  have hbaux : t.baux f exactVerifier (fun θ ↦ (q θ).toReal) = Rn f n q s := by
    have h0 (L : ListCand Y n) :
        (next L).baux f exactVerifier (fun θ ↦ (q θ).toReal * (W θ L).toReal) = 0 :=
      listProto_baux d f exactVerifier L.val.toList _
    simp only [t, Proto.baux_call, h0, Finset.sum_const_zero, add_zero]
    rw [charge_eq_sum_mul_channelMutualInfo (fun _ ↦ ENNReal.toReal_nonneg)
      (by rw [q.sum_toReal_eq_one]; exact zero_lt_one) W, weightPMF_toReal_eq_self,
      q.sum_toReal_eq_one, one_mul, hW_I]
  exact ⟨W, next, hW_cov, hW_I, hto, fun L ↦ isTO_to_SF (hto L), hv, hqd, hec, hpacc, hbaux⟩

/-- Exact causal information frontier: $\mathcal{R}_n(q, s)$ is the least causal auxiliary
information $B_{\mathrm{aux}}$ over protocols with $N \le n$ and $\mathbb{P}(\mathrm{acc} = 1)
\ge s$ (with reply alphabet `ListCand Y n`; the converse holds for any nonempty finite alphabet). -/
theorem thm2_isLeast {Θ Y : Type*} [Fintype Θ] [Fintype Y] [Nonempty Y]
    (f : Θ → Y → Bool) (n : ℕ) (q : PMF Θ) (hacc : ∀ θ, ∃ y, f θ y = true)
    {s : ℝ} (hs : s ≤ 1) :
    IsLeast
      {x : ℝ | ∃ t : Proto Θ Y (ListCand Y n), t.vdepth ≤ n ∧ s ≤ t.pAcc f exactVerifier q ∧
        x = t.baux f exactVerifier fun θ ↦ (q θ).toReal}
      (Rn f n q s) := by
  have : Nonempty (ListCand Y n) := listCand_nonempty n
  obtain ⟨W, next, _, _, _, _, hv, _, _, hpacc, hbaux⟩ := thm2_attained_single_call f n q hacc hs
  exact ⟨⟨.call W next, hv, hpacc, hbaux.symm⟩,
    fun _ ⟨t, hv', hp', h⟩ ↦ h ▸ thm2_hardcap f q hacc t n hv' hp'⟩

/-- Almost-sure verification-cap `IsLeast` frontier: $\mathcal{R}_n(q, s)$ is also the least
$B_{\mathrm{aux}}$ over protocols satisfying $N \le n$ `q`-almost surely and
$\mathbb{P}(\mathrm{acc} = 1) \ge s$. -/
theorem thm2_isLeast_as {Θ Y : Type*} [Fintype Θ] [Fintype Y] [Nonempty Y]
    (f : Θ → Y → Bool) (n : ℕ) (q : PMF Θ) (hacc : ∀ θ, ∃ y, f θ y = true)
    {s : ℝ} (hs : s ≤ 1) :
    IsLeast
      {x : ℝ | ∃ t : Proto Θ Y (ListCand Y n),
        (∀ θ ∈ q.support, t.haltLe f exactVerifier θ n = 1) ∧ s ≤ t.pAcc f exactVerifier q ∧
        x = t.baux f exactVerifier fun θ ↦ (q θ).toReal}
      (Rn f n q s) := by
  have : Nonempty (ListCand Y n) := listCand_nonempty n
  obtain ⟨W, next, _, _, _, _, hv, _, _, hpacc, hbaux⟩ := thm2_attained_single_call f n q hacc hs
  have hv1 (θ : Θ) : ∀ (t' : Proto Θ Y (ListCand Y n)) (k : ℕ),
      t'.vdepth ≤ k → t'.haltLe f exactVerifier θ k = 1 := by
    intro t'; induction t' with
    | stop _ => intro _ _; rfl
    | verify y cont ih =>
        rintro (_ | k) hk; · simp at hk
        simp only [Proto.haltLe_verify_succ, Fintype.sum_bool]
        simp only [Proto.vdepth_verify] at hk
        rw [ih true k (by omega), ih false k (by omega)]; cases f θ y <;> simp
    | call K _ ih =>
        intro k hk; simp only [Proto.vdepth_call] at hk
        simp_rw [Proto.haltLe_call, fun L ↦ ih L k ((Finset.le_sup (Finset.mem_univ L)).trans hk),
          mul_one, (K θ).sum_toReal_eq_one]
    | rand μ _ ih =>
        intro k hk; simp only [Proto.vdepth_rand] at hk
        simp_rw [Proto.haltLe_rand, fun L ↦ ih L k ((Finset.le_sup (Finset.mem_univ L)).trans hk),
          mul_one, μ.sum_toReal_eq_one]
  exact ⟨⟨.call W next, fun θ _ ↦ hv1 θ _ n hv, hpacc, hbaux.symm⟩,
    fun _ ⟨t, has, hp', h⟩ ↦ h ▸ thm2_hardcap_as f q hacc t n has hp'⟩

/-- Unconstrained-stopping tail decomposition: for any protocol `t` and any fixed integer `n`,
$\mathbb{P}(\mathrm{acc} = 1) \le \mathbb{P}(N > n) + \sup \{s \in [0, 1] : \mathcal{R}_n(q, s)
\le B_{\mathrm{aux}}\}$. -/
theorem thm2_tail_decomposition {Θ Y Z : Type*} [Fintype Θ] [Fintype Y] [Nonempty Y]
    [Fintype Z] [Nonempty Z] (f : Θ → Y → Bool) (q : PMF Θ)
    (hacc : ∀ θ, ∃ y, f θ y = true) (t : Proto Θ Y Z) (n : ℕ) :
    let B := t.baux f exactVerifier fun θ ↦ (q θ).toReal
    let S := {s : ℝ | s ∈ Set.Icc 0 1 ∧ Rn f n q s ≤ B}
    t.pAcc f exactVerifier q ≤ t.pNgt f exactVerifier q n + t.pSucc f exactVerifier q n ∧
      t.pSucc f exactVerifier q n ≤ sSup S ∧
      t.pAcc f exactVerifier q ≤ t.pNgt f exactVerifier q n + sSup S := by
  dsimp only
  let S := {s : ℝ | s ∈ Set.Icc 0 1 ∧ Rn f n q s ≤ t.baux f exactVerifier fun θ ↦ (q θ).toReal}
  have h1 := pAcc_le_pNgt_add_pSucc f exactVerifier t q n
  have hle : t.pSucc f exactVerifier q n ≤ sSup S := le_csSup ⟨1, fun _ hs ↦ hs.1.2⟩
    ⟨⟨pSucc_nonneg f _ t q n, pSucc_le_one f _ t q n⟩, thm2_converse_stopped f q hacc t n⟩
  exact ⟨h1, hle, by linarith⟩

end Theorem2

/-! ### Corollary 12 (`cor:zero`, eq. (26)): coverage-polytope zero-error formula -/

section CoveragePolytope

/-- Coverage probability vector `a θ = ∑_L μ_L c_{θ L}` induced by `μ : PMF (ListCand Y n)`. -/
def covVec {Θ Y : Type*} [Fintype Y] (f : Θ → Y → Bool) (n : ℕ)
    (μ : PMF (ListCand Y n)) (θ : Θ) : ℝ :=
  ∑ L : ListCand Y n, (μ L).toReal * cov f θ L.val

lemma covVec_def {Θ Y : Type*} [Fintype Y] (f : Θ → Y → Bool) (n : ℕ)
    (μ : PMF (ListCand Y n)) (θ : Θ) :
    covVec f n μ θ = ∑ L : ListCand Y n, (μ L).toReal * cov f θ L.val := rfl

lemma covVec_nonneg {Θ Y : Type*} [Fintype Y] (f : Θ → Y → Bool) (n : ℕ)
    (μ : PMF (ListCand Y n)) (θ : Θ) : 0 ≤ covVec f n μ θ :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (cov_nonneg f θ _)

lemma covVec_le_one {Θ Y : Type*} [Fintype Y] (f : Θ → Y → Bool) (n : ℕ)
    (μ : PMF (ListCand Y n)) (θ : Θ) : covVec f n μ θ ≤ 1 := by
  rw [covVec_def]
  exact μ.sum_toReal_mul_le Finset.univ zero_le_one fun L _ ↦ cov_le_one f θ L.val

/-- Strictly positive coverage vectors in $\mathcal{A}_n = \mathrm{conv}\{c_{\cdot L}\}$. -/
def covPolytopePos {Θ Y : Type*} [Fintype Y] (f : Θ → Y → Bool) (n : ℕ) : Set (Θ → ℝ) :=
  {a : Θ → ℝ | (∀ θ, 0 < a θ) ∧ ∃ μ : PMF (ListCand Y n), a = covVec f n μ}

lemma mem_covPolytopePos_iff {Θ Y : Type*} [Fintype Y] (f : Θ → Y → Bool) (n : ℕ) (a : Θ → ℝ) :
    a ∈ covPolytopePos f n ↔ (∀ θ, 0 < a θ) ∧ ∃ μ : PMF (ListCand Y n), a = covVec f n μ :=
  Iff.rfl

/-- Equivalence between `∃ μ : PMF (ListCand Y n), a = covVec f n μ` and membership in
`convexHull ℝ (Set.range fun L : ListCand Y n ↦ fun θ ↦ cov f θ L.val)`. -/
theorem covVec_mem_convexHull_iff {Θ Y : Type*} [Fintype Y] (f : Θ → Y → Bool) (n : ℕ)
    (a : Θ → ℝ) :
    (∃ μ : PMF (ListCand Y n), a = covVec f n μ) ↔
      a ∈ convexHull ℝ (Set.range fun L : ListCand Y n ↦ fun θ ↦ cov f θ L.val) := by
  rw [convexHull_range_eq_exists_affineCombination]; constructor
  · rintro ⟨μ, rfl⟩
    refine ⟨Finset.univ, fun L ↦ (μ L).toReal, fun L _ ↦ ENNReal.toReal_nonneg,
      μ.sum_toReal_eq_one, ?_⟩
    ext θ; simp [Finset.affineCombination_eq_linear_combination _ _ _ μ.sum_toReal_eq_one,
      covVec_def]
  · rintro ⟨s, w, hw0, hw1, rfl⟩; classical
    let w' (L : ListCand Y n) : ℝ := if L ∈ s then w L else 0
    have hw'0 (L : ListCand Y n) : 0 ≤ w' L := by
      dsimp [w']; split_ifs <;> [exact hw0 L ‹_›; exact le_rfl]
    have hw'1 : ∑ L : ListCand Y n, w' L = 1 := by
      rw [← hw1, Finset.sum_ite_mem, Finset.univ_inter]
    refine ⟨PMF.ofFintype (fun L ↦ ENNReal.ofReal (w' L)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun L _ ↦ hw'0 L, hw'1, ENNReal.ofReal_one]), ?_⟩
    ext θ
    simp only [Finset.affineCombination_eq_linear_combination _ _ _ hw1, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, covVec_def, PMF.ofFintype_apply]
    simp_rw [ENNReal.toReal_ofReal (hw'0 _)]
    rw [← Finset.sum_subset (Finset.subset_univ s) fun L _ hLs ↦ by simp [w', hLs]]
    exact Finset.sum_congr rfl fun L hL ↦ by simp [w', hL]

private def zeroCoverChannel {Θ Y : Type*} [Fintype Y] (f : Θ → Y → Bool) (n : ℕ)
    (μ : PMF (ListCand Y n)) (ha_pos : ∀ θ, 0 < covVec f n μ θ) :
    DiscreteChannel Θ (ListCand Y n) := fun θ ↦
  PMF.ofFintype (fun L ↦ ENNReal.ofReal ((μ L).toReal * cov f θ L.val / covVec f n μ θ)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun L _ ↦ div_nonneg
        (mul_nonneg ENNReal.toReal_nonneg (cov_nonneg f θ L.val)) (ha_pos θ).le,
      ← Finset.sum_div, ← covVec_def, div_self (ha_pos θ).ne', ENNReal.ofReal_one])

private lemma toReal_zeroCoverChannel {Θ Y : Type*} [Fintype Y] (f : Θ → Y → Bool) (n : ℕ)
    (μ : PMF (ListCand Y n)) (ha_pos : ∀ θ, 0 < covVec f n μ θ) (θ : Θ) (L : ListCand Y n) :
    (zeroCoverChannel f n μ ha_pos θ L).toReal =
      (μ L).toReal * cov f θ L.val / covVec f n μ θ := by
  rw [zeroCoverChannel, PMF.ofFintype_apply, ENNReal.toReal_ofReal
    (div_nonneg (mul_nonneg ENNReal.toReal_nonneg (cov_nonneg f θ L.val)) (ha_pos θ).le)]

private lemma zeroCoverChannel_listCov {Θ Y : Type*} [Fintype Θ] [Fintype Y] (f : Θ → Y → Bool)
    (n : ℕ) (q : PMF Θ) (μ : PMF (ListCand Y n)) (ha_pos : ∀ θ, 0 < covVec f n μ θ) :
    1 ≤ listCov f q (zeroCoverChannel f n μ ha_pos) := by
  rw [listCov_def]
  have hrow (θ : Θ) : ∑ L : ListCand Y n,
      (q θ).toReal * (zeroCoverChannel f n μ ha_pos θ L).toReal * cov f θ L.val = (q θ).toReal := by
    have hsq (L : ListCand Y n) : cov f θ L.val ^ 2 = cov f θ L.val := by
      rw [cov_def]; split_ifs <;> simp
    have heq : ∑ L : ListCand Y n,
        (q θ).toReal * (zeroCoverChannel f n μ ha_pos θ L).toReal * cov f θ L.val =
        (q θ).toReal / covVec f n μ θ * covVec f n μ θ := by
      nth_rw 2 [covVec_def]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun L _ ↦ ?_
      rw [toReal_zeroCoverChannel]; ring_nf; rw [hsq L]
    exact heq.trans (div_mul_cancel₀ _ (ha_pos θ).ne')
  simp_rw [hrow, q.sum_toReal_eq_one, le_rfl]

private lemma zeroCoverChannel_mi_le {Θ Y : Type*} [Fintype Θ] [Fintype Y] (f : Θ → Y → Bool)
    (n : ℕ) (q : PMF Θ) (μ : PMF (ListCand Y n)) (ha_pos : ∀ θ, 0 < covVec f n μ θ) :
    channelMutualInfo q (zeroCoverChannel f n μ ha_pos) ≤
      ∑ θ : Θ, (q θ).toReal * Real.logb 2 (1 / covVec f n μ θ) := by
  let Wa := zeroCoverChannel f n μ ha_pos
  have hsupp : (channelOutputPMF q Wa).support ⊆ μ.support := fun L hL ↦ by
    by_contra hnot
    have hμ0 : (μ L).toReal = 0 := by simp [(μ.apply_eq_zero_iff L).mpr hnot]
    exact (toReal_pos_of_ne_zero ((PMF.mem_support_iff _ _).mp hL)).ne' (by
      rw [toReal_channelOutputPMF_apply]
      exact Finset.sum_eq_zero fun θ _ ↦ by simp [Wa, toReal_zeroCoverChannel, hμ0])
  refine ((channelMutualInfo_isLeast q Wa).2 ⟨μ, hsupp, rfl⟩).trans_eq ?_
  refine Finset.sum_congr rfl fun θ _ ↦ congrArg ((q θ).toReal * ·) ?_
  rw [klPMF_eq_sum]
  have hpt (L : ListCand Y n) : (Wa θ L).toReal * Real.logb 2 ((Wa θ L).toReal / (μ L).toReal) =
      (Wa θ L).toReal * Real.logb 2 (1 / covVec f n μ θ) := by
    by_cases hW0 : (Wa θ L).toReal = 0; · simp [hW0]
    have hμ0 : (μ L).toReal ≠ 0 := fun h0 ↦ hW0 (by simp [Wa, toReal_zeroCoverChannel, h0])
    have hcov1 : cov f θ L.val = 1 := by
      rw [cov_def]; split_ifs with hc
      · rfl
      · exact (hW0 (by simp [Wa, toReal_zeroCoverChannel, cov_of_not_covers hc])).elim
    rw [toReal_zeroCoverChannel, hcov1, mul_one, div_div_cancel_left₀ hμ0, one_div]
  simp_rw [hpt, ← Finset.sum_mul, (Wa θ).sum_toReal_eq_one, one_mul]

private lemma zeroError_mi_ge_covVec {Θ Y : Type*} [Fintype Θ] [Fintype Y]
    (f : Θ → Y → Bool) (n : ℕ) (q : PMF Θ) {W : DiscreteChannel Θ (ListCand Y n)}
    (hW_cov : 1 ≤ listCov f q W) :
    (∀ θ, 0 < (q θ).toReal → 0 < covVec f n (channelOutputPMF q W) θ) ∧
      ∑ θ : Θ, (q θ).toReal * Real.logb 2 (1 / covVec f n (channelOutputPMF q W) θ) ≤
        channelMutualInfo q W := by
  classical
  let μ : PMF (ListCand Y n) := channelOutputPMF q W
  have hW_ones (θ : Θ) (hqθ : 0 < (q θ).toReal) (L : ListCand Y n) (hWL : (W θ L).toReal ≠ 0) :
      cov f θ L.val = 1 := by
    have hdiff : ∑ θ' : Θ, ∑ L' : ListCand Y n,
        (q θ').toReal * (W θ' L').toReal * (1 - cov f θ' L'.val) = 0 := by
      have hsum1 : ∑ θ' : Θ, ∑ L' : ListCand Y n, (q θ').toReal * (W θ' L').toReal = 1 := by
        simp_rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one, q.sum_toReal_eq_one]
      have hcov1 : listCov f q W = 1 := le_antisymm (listCov_le_one f q W) hW_cov
      rw [listCov_def] at hcov1
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hsum1, hcov1, sub_self]
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun θ' _ ↦ Finset.sum_nonneg fun L' _ ↦
      mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (sub_nonneg.mpr (cov_le_one f θ' L'.val))).mp hdiff
    have ht := (Finset.sum_eq_zero_iff_of_nonneg fun L' _ ↦
      mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (sub_nonneg.mpr (cov_le_one f θ L'.val))).mp (hall0 θ (Finset.mem_univ θ))
        L (Finset.mem_univ L)
    linarith [(mul_eq_zero.mp ht).resolve_left (mul_ne_zero hqθ.ne' hWL)]
  have hμ_pos_of {θ : Θ} {L : ListCand Y n} (hqθ : 0 < (q θ).toReal) (hWL : (W θ L).toReal ≠ 0) :
      0 < (μ L).toReal := by
    rw [toReal_channelOutputPMF_apply]
    exact lt_of_lt_of_le (mul_pos hqθ (lt_of_le_of_ne ENNReal.toReal_nonneg hWL.symm))
      (Finset.single_le_sum (f := fun θ' ↦ (q θ').toReal * (W θ' L).toReal)
        (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ θ))
  have ha_pos (θ : Θ) (hqθ : 0 < (q θ).toReal) : 0 < covVec f n μ θ := by
    obtain ⟨L₀, hL₀⟩ : ∃ L : ListCand Y n, (W θ L).toReal ≠ 0 := by
      by_contra h; push Not at h
      linarith [(W θ).sum_toReal_eq_one,
        Finset.sum_eq_zero (s := (Finset.univ : Finset (ListCand Y n))) fun L _ ↦ h L]
    rw [covVec_def]
    exact lt_of_lt_of_le (by rw [hW_ones θ hqθ L₀ hL₀, mul_one]; exact hμ_pos_of hqθ hL₀)
      (Finset.single_le_sum (fun L _ ↦ mul_nonneg ENNReal.toReal_nonneg (cov_nonneg f θ L.val))
        (Finset.mem_univ L₀))
  refine ⟨ha_pos, ?_⟩
  rw [channelMutualInfo_eq_sum]; refine Finset.sum_le_sum fun θ _ ↦ ?_
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := q θ)) with hq0 | hqθ; · simp [← hq0]
  simp_rw [mul_assoc, ← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  let Sθ : Finset (ListCand Y n) := Finset.univ.filter fun L ↦ cov f θ L.val = 1
  have hsum_W : ∑ L ∈ Sθ, (W θ L).toReal = 1 :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun L _ hL ↦ by
      by_contra h0; exact hL (Finset.mem_filter.mpr ⟨Finset.mem_univ L, hW_ones θ hqθ L h0⟩)).trans
      (W θ).sum_toReal_eq_one
  have hsum_μ : ∑ L ∈ Sθ, (μ L).toReal = covVec f n μ θ := by
    rw [covVec_def, Finset.sum_filter]; refine Finset.sum_congr rfl fun L _ ↦ ?_
    rw [cov_def]; split_ifs <;> simp_all
  have hlog := log_sum_le_bits Sθ (fun L ↦ (W θ L).toReal) (fun L ↦ (μ L).toReal)
    (fun _ _ ↦ ENNReal.toReal_nonneg) (fun _ _ ↦ ENNReal.toReal_nonneg)
    fun L _ hWL ↦ (hμ_pos_of hqθ hWL).ne'
  rw [hsum_W, hsum_μ, one_mul] at hlog
  exact hlog.trans_eq <| Finset.sum_subset (Finset.filter_subset _ _) fun L _ hL ↦ by
    by_contra h; simp only [mul_eq_zero, not_or] at h
    exact hL (Finset.mem_filter.mpr ⟨Finset.mem_univ L, hW_ones θ hqθ L h.1⟩)

/-- Coverage-polytope zero-error transfer price: under full-support `q`,
$\mathcal{R}_n(q, 1) = \min_{a \in \mathcal{A}_n,\, a > 0}
\sum_\theta q_\theta \log_2(1 / a_\theta)$, and the minimum is attained. -/
theorem cor12_polytope {Θ Y : Type*} [Fintype Θ] [Fintype Y]
    (f : Θ → Y → Bool) (n : ℕ) (q : PMF Θ) (hq : ∀ θ, q θ ≠ 0)
    (hacc : ∀ θ, ∃ y, f θ y = true) :
    IsLeast
      {x : ℝ | ∃ a ∈ covPolytopePos f n, x = ∑ θ : Θ, (q θ).toReal * Real.logb 2 (1 / a θ)}
      (Rn f n q 1) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨W, hW_cov, hW_I⟩ := Rn_attained f n q hacc le_rfl
    let μ : PMF (ListCand Y n) := channelOutputPMF q W
    obtain ⟨ha_pos', hI_ge⟩ := zeroError_mi_ge_covVec f n q hW_cov
    have ha_pos (θ : Θ) : 0 < covVec f n μ θ := ha_pos' θ (toReal_pos_of_ne_zero (hq θ))
    have hI_le := (hW_I ▸ Rn_le_of_le_listCov f n q (zeroCoverChannel_listCov f n q μ ha_pos)).trans
      (zeroCoverChannel_mi_le f n q μ ha_pos)
    exact ⟨covVec f n μ, ⟨ha_pos, μ, rfl⟩, ((le_antisymm hI_ge hI_le).trans hW_I).symm⟩
  · rintro _ ⟨a, ⟨ha_pos, μ, rfl⟩, rfl⟩
    exact (Rn_le_of_le_listCov f n q (zeroCoverChannel_listCov f n q μ ha_pos)).trans
      (zeroCoverChannel_mi_le f n q μ ha_pos)

end CoveragePolytope

/-! ### Maximal-list coverage polytope (`app:zero`) and unique-answer water-filling (`cor:zero`) -/

section MaximalListPolytopeAndWaterFilling

private def fracCoords {ι : Type*} [Fintype ι] (a : ι → ℝ) : Finset ι :=
  Finset.univ.filter fun i ↦ 0 < a i ∧ a i < 1

private lemma exists_second_frac {ι : Type*} [Fintype ι] {ℓ : ℕ} {a : ι → ℝ}
    (h01 : ∀ i, a i ∈ Set.Icc 0 1) (hsum : ∑ i : ι, a i = ℓ) {i : ι} (hi : 0 < a i ∧ a i < 1) :
    ∃ j, j ≠ i ∧ 0 < a j ∧ a j < 1 := by
  classical
  by_contra hne; push Not at hne
  have hint : ∀ j ∈ (Finset.univ : Finset ι).erase i, a j = if a j = 1 then 1 else 0 :=
    fun j hj ↦ by
      by_cases h1 : a j = 1; · simp [h1]
      simp only [h1, ↓reduceIte]; rcases eq_or_lt_of_le (h01 j).1 with h0 | h0
      · exact h0.symm
      · exact absurd (le_antisymm (h01 j).2 (hne j (Finset.ne_of_mem_erase hj) h0)) h1
  let m := (((Finset.univ : Finset ι).erase i).filter fun j ↦ a j = 1).card
  have hsplit := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i)
  rw [Finset.sum_congr rfl hint, Finset.sum_boole, hsum] at hsplit
  rcases Nat.lt_or_ge m ℓ with h | h
  · linarith [hi.2, (show (m : ℝ) + 1 ≤ ℓ by exact_mod_cast h)]
  · linarith [hi.1, (show (ℓ : ℝ) ≤ m by exact_mod_cast h)]

private lemma mem_convexHull_powersetCard_of_hypersimplex {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ℓ : ℕ} :
    ∀ (k : ℕ) (a : ι → ℝ), (fracCoords a).card = k → (∀ i, a i ∈ Set.Icc 0 1) →
      ∑ i : ι, a i = ℓ →
      a ∈ convexHull ℝ (((Finset.univ : Finset ι).powersetCard ℓ : Set (Finset ι)).image
        fun L (i : ι) ↦ if i ∈ L then (1 : ℝ) else 0) := by
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a hk h01 hsum
    by_cases hfr : ∃ i, 0 < a i ∧ a i < 1
    · obtain ⟨i, hi⟩ := hfr; obtain ⟨j, hji, hj⟩ := exists_second_frac h01 hsum hi
      let step (u v : ι) (d : ℝ) (r : ι) : ℝ :=
        a r + (if r = u then d else 0) - (if r = v then d else 0)
      have hstep {u v : ι} (huv : u ≠ v) (hu : 0 < a u ∧ a u < 1) (hv : 0 < a v ∧ a v < 1) :
          let d := min (1 - a u) (a v)
          0 < d ∧ (∀ r, step u v d r ∈ Set.Icc 0 1) ∧ (∑ r : ι, step u v d r = ℓ) ∧
            (fracCoords (step u v d)).card < k := by
        intro d; have hd : 0 < d := lt_min (by linarith [hu.2]) hv.1
        have hd1 : d ≤ 1 - a u := min_le_left _ _; have hd2 : d ≤ a v := min_le_right _ _
        have hIcc (r : ι) : step u v d r ∈ Set.Icc 0 1 := by
          by_cases hru : r = u; · subst hru; simp [step, huv]; constructor <;> linarith [hu.1]
          by_cases hrv : r = v; · subst hrv; simp [step, huv.symm]; constructor <;> linarith [hv.2]
          simp [step, hru, hrv, h01 r]
        have hsub : fracCoords (step u v d) ⊆ fracCoords a := fun r hr ↦ by
          by_cases hru : r = u; · subst hru; simp [fracCoords, hu]
          by_cases hrv : r = v; · subst hrv; simp [fracCoords, hv]
          simp only [fracCoords, Finset.mem_filter, Finset.mem_univ, true_and, step, hru, hrv,
            ↓reduceIte, add_zero, sub_zero] at hr ⊢; exact hr
        have hlt : (fracCoords (step u v d)).card < k := by
          rw [← hk]; refine Finset.card_lt_card (Finset.ssubset_iff_of_subset hsub |>.mpr ?_)
          rcases min_choice (1 - a u) (a v) with hc | hc
          · exact ⟨u, by simp [fracCoords, hu], by simp [fracCoords, step, huv, d, hc]⟩
          · exact ⟨v, by simp [fracCoords, hv], by simp [fracCoords, step, huv.symm, d, hc]⟩
        exact ⟨hd, hIcc, by simp [step, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum], hlt⟩
      obtain ⟨ht, hap01, hapsum, hpt⟩ := hstep hji.symm hi hj
      obtain ⟨hs, ham01, hamsum, hmt⟩ := hstep hji hj hi
      set t := min (1 - a i) (a j); set s := min (1 - a j) (a i)
      have hst : 0 < s + t := by linarith
      convert (convex_convexHull ℝ _) (ih _ hpt _ rfl hap01 hapsum) (ih _ hmt _ rfl ham01 hamsum)
        (div_nonneg hs.le hst.le) (div_nonneg ht.le hst.le) (by field_simp [hst.ne']) using 1
      ext r; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, step]
      field_simp [hst.ne']; split_ifs <;> ring
    · push Not at hfr; let S : Finset ι := Finset.univ.filter fun i ↦ a i = 1
      have ha (i : ι) : a i = if i ∈ S then 1 else 0 := by
        rcases eq_or_lt_of_le (h01 i).1 with h | h
        · simp [S, ← h]
        · simp [S, le_antisymm (h01 i).2 (hfr i h)]
      have hcard : S.card = ℓ := by
        have e : ∑ i : ι, a i = S.card := by
          rw [Finset.sum_congr rfl fun i _ ↦ ha i, Finset.sum_boole]; simp
        exact_mod_cast e.symm.trans hsum
      exact subset_convexHull ℝ _ ⟨S, Finset.mem_coe.mpr
        (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩), funext fun i ↦ (ha i).symm⟩

private lemma mem_convexHull_powersetCard_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (ℓ : ℕ)
    (a : ι → ℝ) :
    a ∈ convexHull ℝ (((Finset.univ : Finset ι).powersetCard ℓ : Set (Finset ι)).image
      fun L (i : ι) ↦ if i ∈ L then (1 : ℝ) else 0) ↔
      (∀ i, a i ∈ Set.Icc 0 1) ∧ ∑ i : ι, a i = ℓ := by
  refine ⟨fun ha ↦ convexHull_min (t := {b : ι → ℝ | (∀ i, b i ∈ Set.Icc 0 1) ∧ ∑ i, b i = ℓ})
    ?_ ?_ ha, fun ⟨h01, hsum⟩ ↦ mem_convexHull_powersetCard_of_hypersimplex _ a rfl h01 hsum⟩
  · rintro _ ⟨L, hL, rfl⟩; refine ⟨fun i ↦ by dsimp only; split_ifs <;> simp, ?_⟩
    rw [Finset.sum_boole]; simp [(Finset.mem_powersetCard.mp (Finset.mem_coe.mp hL)).2]
  · rintro x ⟨hx01, hxs⟩ y ⟨hy01, hys⟩ u v hu hv huv
    refine ⟨fun i ↦ ⟨by dsimp; nlinarith [(hx01 i).1, (hy01 i).1],
      by dsimp; nlinarith [(hx01 i).2, (hy01 i).2]⟩, ?_⟩
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, hxs, hys, ← add_mul, huv]

/-- The coverage polytope of maximal-size $\ell$-element candidate lists in `Fin M` coincides with
the hypersimplex $\{a \in [0, 1]^M : \sum_i a_i = \ell\}$. -/
theorem maximalListPolytope_iff_hypersimplex (M ℓ : ℕ) (a : Fin M → ℝ) :
    a ∈ convexHull ℝ (((Finset.univ : Finset (Fin M)).powersetCard ℓ : Set (Finset (Fin M))).image
      fun L (i : Fin M) ↦ if i ∈ L then (1 : ℝ) else 0) ↔
      (∀ i, a i ∈ Set.Icc 0 1) ∧ ∑ i : Fin M, a i = ℓ :=
  mem_convexHull_powersetCard_iff ℓ a

private lemma uniqAcc_exists {Θ : Type*} [DecidableEq Θ] (θ : Θ) : ∃ y : Θ, uniqAcc θ y = true :=
  ⟨θ, (uniqAcc_eq_true θ θ).mpr rfl⟩

private lemma uniqAcc_eq_false {Θ : Type*} [DecidableEq Θ] {θ y : Θ} (h : θ ≠ y) :
    uniqAcc θ y = false := Bool.eq_false_iff.mpr fun ht ↦ h ((uniqAcc_eq_true θ y).mp ht)

/-- When $n + 1 \ge |\Theta|$, a single list covers all worlds and $\mathcal{R}_n(q, 1) = 0$. -/
theorem cor12_all_listed {Θ : Type*} [Fintype Θ] [DecidableEq Θ] {n : ℕ} (q : PMF Θ)
    (hle : Fintype.card Θ ≤ n + 1) : Rn uniqAcc n q 1 = 0 := by
  refine Rn_eq_zero_of_le_Vn uniqAcc n q ?_
  refine (le_of_eq ?_).trans (sum_cov_le_coverageVal uniqAcc n _ ⟨Finset.univ, by simpa using hle⟩)
  simp [cov_uniqAcc, q.sum_toReal_eq_one]

private lemma sum_covVec_uniqAcc_le {Θ : Type*} [Fintype Θ] [DecidableEq Θ] (n : ℕ)
    (μ : PMF (ListCand Θ n)) : ∑ θ : Θ, covVec uniqAcc n μ θ ≤ n + 1 := by
  simp_rw [covVec_def]; rw [Finset.sum_comm]
  have hL (L : ListCand Θ n) :
      ∑ θ : Θ, (μ L).toReal * cov uniqAcc θ L.val = (μ L).toReal * L.val.card := by
    rw [← Finset.mul_sum]; simp [cov_uniqAcc]
  simp_rw [hL]
  exact μ.sum_toReal_mul_le Finset.univ (by positivity) fun L _ ↦ by exact_mod_cast L.card_le

private lemma clip_term_le {qθ τ a : ℝ} (hq : 0 < qθ) (hτ : 0 < τ) (ha : 0 < a) (ha1 : a ≤ 1) :
    τ * (min 1 (qθ / τ) - a) ≤ qθ * (Real.log (min 1 (qθ / τ)) - Real.log a) := by
  let s := min 1 (qθ / τ); have hs : 0 < s := lt_min zero_lt_one (div_pos hq hτ)
  have hlog : 1 - a / s ≤ Real.log s - Real.log a := by
    rw [← Real.log_div hs.ne' ha.ne']
    simpa [inv_div] using Real.one_sub_inv_le_log_of_pos (div_pos hs ha)
  have h1 : τ * (s - a) ≤ qθ * (1 - a / s) := by
    rcases le_total 1 (qθ / τ) with h | h
    · rw [show s = 1 from min_eq_left h, div_one]; nlinarith [(le_div_iff₀ hτ).mp h]
    · rw [show s = qθ / τ from min_eq_right h]; exact le_of_eq (by field_simp [hq.ne', hτ.ne'])
  exact h1.trans (mul_le_mul_of_nonneg_left hlog hq.le)

/-- Water-filling threshold existence on the support of `q`: when $n + 1$ does not exceed the
support size of $q$, there exists $\tau > 0$ with $\sum_\theta \min(1, q_\theta / \tau) = n + 1$. -/
theorem exists_tau_support {Θ : Type*} [Fintype Θ] (q : PMF Θ) {n : ℕ}
    (hle : n + 1 ≤ (Finset.univ.filter fun θ : Θ ↦ 0 < (q θ).toReal).card) :
    ∃ τ : ℝ, 0 < τ ∧ ∑ θ : Θ, min 1 ((q θ).toReal / τ) = n + 1 := by
  let S := Finset.univ.filter fun θ : Θ ↦ 0 < (q θ).toReal
  obtain ⟨θ₀, hθ₀S, hθ₀⟩ := S.exists_min_image (fun θ ↦ (q θ).toReal)
    (Finset.card_pos.mp (lt_of_lt_of_le (Nat.succ_pos n) hle))
  have hq0 : 0 < (q θ₀).toReal := (Finset.mem_filter.mp hθ₀S).2
  have hq_le_one (θ : Θ) : (q θ).toReal ≤ 1 :=
    (Finset.single_le_sum (f := fun θ' ↦ (q θ').toReal) (fun _ _ ↦ ENNReal.toReal_nonneg)
      (Finset.mem_univ θ)).trans_eq q.sum_toReal_eq_one
  have hsum_S (τ : ℝ) : ∑ θ ∈ S, min 1 ((q θ).toReal / τ) = ∑ θ : Θ, min 1 ((q θ).toReal / τ) :=
    Finset.sum_subset (Finset.filter_subset _ _) fun θ _ hnot ↦ by
      simp [le_antisymm (not_lt.mp fun hp ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ θ, hp⟩))
        ENNReal.toReal_nonneg]
  have hcont : ContinuousOn (fun τ : ℝ ↦ ∑ θ ∈ S, min 1 ((q θ).toReal / τ))
      (Set.Icc (q θ₀).toReal 1) := by
    classical
    refine Finset.induction_on S (by simpa using continuousOn_const) fun a s ha ih ↦ ?_
    have hterm : ContinuousOn (fun τ : ℝ ↦ min 1 ((q a).toReal / τ)) (Set.Icc (q θ₀).toReal 1) :=
      continuousOn_const.inf <| continuousOn_const.div continuousOn_id
        fun _ hx ↦ (lt_of_lt_of_le hq0 hx.1).ne'
    convert hterm.add ih using 1; ext τ; exact Finset.sum_insert ha
  have hg1 : ∑ θ ∈ S, min 1 ((q θ).toReal / 1) = 1 := by
    rw [hsum_S 1]; simp_rw [div_one, fun θ ↦ min_eq_right (hq_le_one θ), q.sum_toReal_eq_one]
  have hga : ∑ θ ∈ S, min 1 ((q θ).toReal / (q θ₀).toReal) = S.card := by
    rw [Finset.sum_congr rfl fun θ hθ ↦ min_eq_left ((one_le_div hq0).mpr (hθ₀ θ hθ)),
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hmem : (n + 1 : ℝ) ∈ Set.Icc (∑ θ ∈ S, min 1 ((q θ).toReal / 1))
      (∑ θ ∈ S, min 1 ((q θ).toReal / (q θ₀).toReal)) := by
    rw [hg1, hga]; exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], by exact_mod_cast hle⟩
  obtain ⟨τ, hτmem, hτ⟩ := intermediate_value_Icc' (hq_le_one θ₀) hcont hmem
  exact ⟨τ, lt_of_lt_of_le hq0 hτmem.1, (hsum_S τ).symm.trans hτ⟩

/-- General water-filling lower bound: for any `q : PMF Θ`, any zero-error list channel `W`
(`1 ≤ listCov uniqAcc q W`), and any `τ > 0` with $\sum_\theta \min(1, q_\theta / \tau) = n + 1$,
$\sum_\theta q_\theta \log_2(1 / \min(1, q_\theta / \tau)) \le I(\Theta; L)$. -/
theorem waterfilling_lower_support {Θ : Type*} [Fintype Θ] [DecidableEq Θ] (q : PMF Θ) (n : ℕ)
    {W : DiscreteChannel Θ (ListCand Θ n)} (hW : 1 ≤ listCov uniqAcc q W) {τ : ℝ} (hτ : 0 < τ)
    (hsum : ∑ θ : Θ, min 1 ((q θ).toReal / τ) = n + 1) :
    ∑ θ : Θ, (q θ).toReal * Real.logb 2 (1 / min 1 ((q θ).toReal / τ)) ≤
      channelMutualInfo q W := by
  let μ := channelOutputPMF q W
  obtain ⟨ha_pos, hI_ge⟩ := zeroError_mi_ge_covVec uniqAcc n q hW
  refine le_trans ?_ hI_ge
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset Θ)) fun θ _ ↦
    (show τ * (min 1 ((q θ).toReal / τ) - covVec uniqAcc n μ θ) / Real.log 2 ≤
        (q θ).toReal * Real.logb 2 (1 / covVec uniqAcc n μ θ) -
          (q θ).toReal * Real.logb 2 (1 / min 1 ((q θ).toReal / τ)) by
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := q θ)) with hq0 | hqθ
      · simp only [← hq0, zero_div, min_eq_right zero_le_one, zero_sub, zero_mul, sub_zero]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos hτ.le (neg_nonpos.mpr (covVec_nonneg uniqAcc n μ θ)))
          hlog2.le
      · exact (div_le_div_of_nonneg_right
          (clip_term_le hqθ hτ (ha_pos θ hqθ) (covVec_le_one uniqAcc n μ θ)) hlog2.le).trans_eq
          (by simp only [one_div, Real.logb, Real.log_inv]; ring))
  rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum, Finset.sum_sub_distrib]
    at hs
  linarith [div_nonneg (mul_nonneg hτ.le (by linarith [sum_covVec_uniqAcc_le n μ] :
    0 ≤ (n : ℝ) + 1 - ∑ θ : Θ, covVec uniqAcc n μ θ)) hlog2.le]

/-- Existence and uniqueness of the water-filling threshold $\tau > 0$ satisfying
$\sum_\theta \min(1, q_\theta / \tau) = n + 1$ when $q$ has full support and $n + 1 < |\Theta|$. -/
theorem cor12_exists_tau {Θ : Type*} [Fintype Θ] (q : PMF Θ) (hq : ∀ θ, q θ ≠ 0) {n : ℕ}
    (hlt : n + 1 < Fintype.card Θ) :
    ∃! τ : ℝ, 0 < τ ∧ ∑ θ : Θ, min 1 ((q θ).toReal / τ) = n + 1 := by
  have hS : Finset.univ.filter (fun θ : Θ ↦ 0 < (q θ).toReal) = Finset.univ :=
    Finset.filter_true_of_mem fun θ _ ↦ toReal_pos_of_ne_zero (hq θ)
  obtain ⟨τ, hτ, hsum⟩ := exists_tau_support q (n := n) (by rw [hS, Finset.card_univ]; exact hlt.le)
  refine ⟨τ, ⟨hτ, hsum⟩, fun τ' ⟨hτ', hsum'⟩ ↦ ?_⟩
  have hno_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) (hsa : ∑ θ : Θ, min 1 ((q θ).toReal / a) = n + 1)
      (hsb : ∑ θ : Θ, min 1 ((q θ).toReal / b) = n + 1) : False := by
    have hle_pt (θ : Θ) : min 1 ((q θ).toReal / b) ≤ min 1 ((q θ).toReal / a) :=
      min_le_min_left 1 (div_le_div_of_nonneg_left ENNReal.toReal_nonneg ha hab.le)
    have h0 : ∑ θ : Θ, (min 1 ((q θ).toReal / a) - min 1 ((q θ).toReal / b)) = 0 := by
      rw [Finset.sum_sub_distrib, hsa, hsb, sub_self]
    have hall_one (θ : Θ) : min 1 ((q θ).toReal / b) = 1 := by
      by_contra hne1
      have hlt1 : (q θ).toReal / b < 1 := lt_of_not_ge fun hge1 ↦ hne1 (min_eq_left hge1)
      have heq := (Finset.sum_eq_zero_iff_of_nonneg fun θ' _ ↦ sub_nonneg.mpr (hle_pt θ')).mp h0
        θ (Finset.mem_univ θ)
      have hmin_lt : min 1 ((q θ).toReal / b) < min 1 ((q θ).toReal / a) := by
        rw [min_eq_right hlt1.le]
        exact lt_min hlt1 (div_lt_div_of_pos_left (toReal_pos_of_ne_zero (hq θ)) ha hab)
      linarith
    simp_rw [hall_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsb
    linarith [show (n : ℝ) + 1 < Fintype.card Θ by exact_mod_cast hlt]
  rcases lt_trichotomy τ' τ with hlt_t | rfl | hgt_t
  · exact (hno_lt hτ' hlt_t hsum' hsum).elim
  · rfl
  · exact (hno_lt hτ hgt_t hsum hsum').elim

/-- Unique-answer zero-error water-filling formula: for full-support `q` and $\tau > 0$ with
$\sum_\theta \min(1, q_\theta / \tau) = n + 1$,
$\mathcal{R}_n(q, 1) = \sum_{q_\theta < \tau} q_\theta \log_2(\tau / q_\theta) =
\sum_\theta q_\theta \log_2(1 / \min(1, q_\theta / \tau))$. -/
theorem cor12_clip {Θ : Type*} [Fintype Θ] [DecidableEq Θ] (q : PMF Θ) (hq : ∀ θ, q θ ≠ 0)
    {n : ℕ} {τ : ℝ} (hτ : 0 < τ) (hsum : ∑ θ : Θ, min 1 ((q θ).toReal / τ) = n + 1) :
    Rn uniqAcc n q 1 =
        (∑ θ ∈ Finset.univ.filter (fun θ : Θ ↦ (q θ).toReal < τ),
          (q θ).toReal * Real.logb 2 (τ / (q θ).toReal)) ∧
      Rn uniqAcc n q 1 = ∑ θ : Θ, (q θ).toReal * Real.logb 2 (1 / min 1 ((q θ).toReal / τ)) := by
  let aStar (θ : Θ) : ℝ := min 1 ((q θ).toReal / τ)
  have ha_pos (θ : Θ) : 0 < aStar θ :=
    lt_min zero_lt_one (div_pos (toReal_pos_of_ne_zero (hq θ)) hτ)
  have hsub : (((Finset.univ : Finset Θ).powersetCard (n + 1) : Set (Finset Θ)).image
      fun L (θ : Θ) ↦ if θ ∈ L then (1 : ℝ) else 0) ⊆
      Set.range fun L : ListCand Θ n ↦ fun θ ↦ cov uniqAcc θ L.val := by
    rintro _ ⟨S, hS, rfl⟩
    exact ⟨⟨S, (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hS)).2.le⟩,
      funext fun θ ↦ cov_uniqAcc θ S⟩
  obtain ⟨μ, hcov_μ⟩ := (covVec_mem_convexHull_iff uniqAcc n aStar).mpr <| convexHull_mono hsub <|
    (mem_convexHull_powersetCard_iff (n + 1) aStar).mpr
      ⟨fun θ ↦ ⟨(ha_pos θ).le, min_le_left _ _⟩, by simpa [aStar] using hsum⟩
  obtain ⟨W, hW_cov, hW_I⟩ := Rn_attained uniqAcc n q uniqAcc_exists le_rfl
  have heq_min : Rn uniqAcc n q 1 = ∑ θ : Θ, (q θ).toReal * Real.logb 2 (1 / aStar θ) :=
    le_antisymm ((cor12_polytope uniqAcc n q hq uniqAcc_exists).2 ⟨aStar, ⟨ha_pos, μ, hcov_μ⟩, rfl⟩)
      (by simpa [aStar, hW_I] using waterfilling_lower_support q n hW_cov hτ hsum)
  refine ⟨?_, heq_min⟩
  rw [heq_min, Finset.sum_filter]; refine Finset.sum_congr rfl fun θ _ ↦ ?_
  dsimp only [aStar]; split_ifs with hlt_q
  · rw [min_eq_right ((div_lt_one hτ).mpr hlt_q).le, one_div_div]
  · rw [min_eq_left ((one_le_div hτ).mpr (not_lt.mp hlt_q)), div_one, Real.logb_one, mul_zero]

end MaximalListPolytopeAndWaterFilling

/-! ### Worked $(0.8, 0.1, 0.1)$ prior example (`sec:zero`, `app:zero`) -/

section Example08

/-- Prior $q = (4/5, 1/10, 1/10)$ on three unique answers. -/
def exPrior08 : PMF (Fin 3) :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (![4 / 5, 1 / 10, 1 / 10] i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by fin_cases i <;> norm_num, Fin.sum_univ_three]
    norm_num)

/-- Optimal dual reference prior $r = (2/3, 1/6, 1/6)$ on three unique answers. -/
def exRefPrior08 : PMF (Fin 3) :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (![2 / 3, 1 / 6, 1 / 6] i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by fin_cases i <;> norm_num, Fin.sum_univ_three]
    norm_num)

@[simp]
theorem toReal_exPrior08 (i : Fin 3) :
    (exPrior08 i).toReal = (![4 / 5, 1 / 10, 1 / 10] : Fin 3 → ℝ) i := by
  simp only [exPrior08, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (by fin_cases i <;> norm_num)

@[simp]
theorem toReal_exRefPrior08 (i : Fin 3) :
    (exRefPrior08 i).toReal = (![2 / 3, 1 / 6, 1 / 6] : Fin 3 → ℝ) i := by
  simp only [exRefPrior08, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (by fin_cases i <;> norm_num)

private lemma exPrior08_ne_zero (i : Fin 3) : exPrior08 i ≠ 0 := fun h ↦ by
  have ht := toReal_exPrior08 i; rw [h, ENNReal.toReal_zero] at ht; fin_cases i <;> norm_num at ht

/-- For $q = (4/5, 1/10, 1/10)$ and $n = 1$ verification, $\mathcal{R}_1(q, 1) = 1/5$ bits. -/
theorem exPrior08_Rn_one : Rn uniqAcc 1 exPrior08 1 = 1 / 5 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hsum : ∑ θ : Fin 3, min 1 ((exPrior08 θ).toReal / (1 / 5)) = (1 : ℕ) + 1 := by
    rw [Fin.sum_univ_three]; simp only [toReal_exPrior08]; norm_num
  rw [(cor12_clip exPrior08 exPrior08_ne_zero (by norm_num : (0 : ℝ) < 1 / 5) hsum).2,
    Fin.sum_univ_three]
  simp only [toReal_exPrior08, Real.logb]; norm_num [hlog2]

/-- Unique optimal coverage vector for $q = (4/5, 1/10, 1/10)$ at $n = 1$: $(1, 1/2, 1/2)$ is
the unique vector in `covPolytopePos uniqAcc 1` attaining $1/5$ bits. -/
theorem exPrior08_opt_covVec_unique (a : Fin 3 → ℝ) (ha : a ∈ covPolytopePos uniqAcc 1) :
    1 / 5 ≤ ∑ θ : Fin 3, (exPrior08 θ).toReal * Real.logb 2 (1 / a θ) ∧
      (∑ θ : Fin 3, (exPrior08 θ).toReal * Real.logb 2 (1 / a θ) = 1 / 5 ↔
        a = ![1, 1 / 2, 1 / 2]) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨exPrior08_Rn_one ▸
    (cor12_polytope uniqAcc 1 exPrior08 exPrior08_ne_zero uniqAcc_exists).2 ⟨a, ha, rfl⟩, ?_⟩
  constructor
  · intro heq; obtain ⟨ha_pos, μ, rfl⟩ := ha
    have hle1 := covVec_le_one uniqAcc 1 μ 0
    have hsum_le : covVec uniqAcc 1 μ 0 + covVec uniqAcc 1 μ 1 + covVec uniqAcc 1 μ 2 ≤ 2 := by
      have hs := sum_covVec_uniqAcc_le 1 μ; rw [Fin.sum_univ_three] at hs; norm_num at hs; linarith
    have h0 := ha_pos 0; have h1 := ha_pos 1; have h2p := ha_pos 2
    rw [Fin.sum_univ_three] at heq
    simp only [toReal_exPrior08, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.logb, one_div, Real.log_inv] at heq
    have hl (x : ℝ) (hx : 0 < x) : -Real.log x = Real.log 2 - Real.log (2 * x) := by
      rw [Real.log_mul (by norm_num) hx.ne']; ring
    have hlog_eq : 8 * (-Real.log (covVec uniqAcc 1 μ 0)) +
        (-Real.log (2 * covVec uniqAcc 1 μ 1)) + (-Real.log (2 * covVec uniqAcc 1 μ 2)) = 0 := by
      rw [hl _ h1, hl _ h2p] at heq; field_simp [hlog2.ne'] at heq; linarith
    have hb0_nn : 0 ≤ -Real.log (covVec uniqAcc 1 μ 0) :=
      neg_nonneg.mpr (Real.log_nonpos h0.le hle1)
    have h21 : (0 : ℝ) < 2 * covVec uniqAcc 1 μ 1 := by linarith
    have h22 : (0 : ℝ) < 2 * covVec uniqAcc 1 μ 2 := by linarith
    have hb0 := Real.log_le_sub_one_of_pos h0
    have hb1 := Real.log_le_sub_one_of_pos h21; have hb2 := Real.log_le_sub_one_of_pos h22
    have ha0 : covVec uniqAcc 1 μ 0 = 1 := by
      by_contra hne; linarith [Real.log_lt_sub_one_of_pos h0 hne]
    have ha1 : 2 * covVec uniqAcc 1 μ 1 = 1 := by
      by_contra hne; linarith [Real.log_lt_sub_one_of_pos h21 hne]
    have ha2 : 2 * covVec uniqAcc 1 μ 2 = 1 := by
      by_contra hne; linarith [Real.log_lt_sub_one_of_pos h22 hne]
    ext i; fin_cases i <;> simp <;> linarith
  · rintro rfl; rw [Fin.sum_univ_three]; simp only [toReal_exPrior08, Real.logb]
    norm_num [hlog2.ne']

/-- Candidate list $\{0, 1\}$ of size $2$ (`n = 1`) in `Fin 3`. -/
def exList01 : ListCand (Fin 3) 1 := ⟨{0, 1}, by decide⟩

/-- Candidate list $\{0, 2\}$ of size $2$ (`n = 1`) in `Fin 3`. -/
def exList02 : ListCand (Fin 3) 1 := ⟨{0, 2}, by decide⟩

private lemma exList01_ne_exList02 : exList01 ≠ exList02 := by decide

/-- Optimal zero-error list channel for $q = (4/5, 1/10, 1/10)$: world `0` randomizes equally
between `{0, 1}` and `{0, 2}`, while worlds `1` and `2` deterministically select `{0, 1}` and
`{0, 2}`. -/
def exChan08 : DiscreteChannel (Fin 3) (ListCand (Fin 3) 1)
  | 0 => PMF.ofFintype
      (fun L ↦ if L ∈ ({exList01, exList02} : Finset (ListCand (Fin 3) 1)) then
        ENNReal.ofReal (1 / 2) else 0) (by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_pair exList01_ne_exList02,
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)
  | 1 => PMF.pure exList01
  | 2 => PMF.pure exList02

/-- The explicit channel `exChan08` achieves zero error, $I(\Theta; L) = 1/5$ bits, and raw
output entropy $H(L) = 1$ bit. -/
theorem exChan08_zero_error_and_entropy :
    listCov uniqAcc exPrior08 exChan08 = 1 ∧
      channelMutualInfo exPrior08 exChan08 = 1 / 5 ∧
      pmfEntropyBase 2 (channelOutputPMF exPrior08 exChan08) = 1 := by
  let S : Finset (ListCand (Fin 3) 1) := {exList01, exList02}
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hW0 (i : Fin 3) (L : ListCand (Fin 3) 1) (hL : L ∉ S) : (exChan08 i L).toReal = 0 := by
    have h1 : L ≠ exList01 := fun h ↦ hL (by simp [S, h])
    have h2' : L ≠ exList02 := fun h ↦ hL (by simp [S, h])
    fin_cases i <;> simp [exChan08, h1, h2']
  have hW01 (i : Fin 3) : (exChan08 i exList01).toReal = (![1 / 2, 1, 0] : Fin 3 → ℝ) i := by
    fin_cases i <;> simp [exChan08, exList01_ne_exList02]
  have hW02 (i : Fin 3) : (exChan08 i exList02).toReal = (![1 / 2, 0, 1] : Fin 3 → ℝ) i := by
    fin_cases i <;> simp [exChan08, exList01_ne_exList02.symm]
  have hμ01 : (channelOutputPMF exPrior08 exChan08 exList01).toReal = 1 / 2 := by
    rw [toReal_channelOutputPMF_apply, Fin.sum_univ_three]; simp only [toReal_exPrior08, hW01]
    norm_num
  have hμ02 : (channelOutputPMF exPrior08 exChan08 exList02).toReal = 1 / 2 := by
    rw [toReal_channelOutputPMF_apply, Fin.sum_univ_three]; simp only [toReal_exPrior08, hW02]
    norm_num
  have hpair (g : ListCand (Fin 3) 1 → ℝ) (hg : ∀ L ∉ S, g L = 0) :
      ∑ L : ListCand (Fin 3) 1, g L = g exList01 + g exList02 := by
    rw [← Finset.sum_subset (s₁ := S) (Finset.subset_univ _) fun L _ hL ↦ hg L hL,
      Finset.sum_pair exList01_ne_exList02]
  refine ⟨?_, ?_, ?_⟩
  · rw [listCov_def, Fin.sum_univ_three, hpair _ fun L hL ↦ by simp [hW0 0 L hL],
      hpair _ fun L hL ↦ by simp [hW0 1 L hL], hpair _ fun L hL ↦ by simp [hW0 2 L hL]]
    simp only [toReal_exPrior08, hW01, hW02, cov_uniqAcc]; simp only [exList01, exList02]; norm_num
  · rw [channelMutualInfo_eq_sum, Fin.sum_univ_three, hpair _ fun L hL ↦ by simp [hW0 0 L hL],
      hpair _ fun L hL ↦ by simp [hW0 1 L hL], hpair _ fun L hL ↦ by simp [hW0 2 L hL]]
    simp only [toReal_exPrior08, hW01, hW02, hμ01, hμ02, Real.logb]; norm_num [hlog2]
  · rw [pmfEntropyBase_def, hpair _ fun L hL ↦ by
      have hμ0 : (channelOutputPMF exPrior08 exChan08 L).toReal = 0 := by
        rw [toReal_channelOutputPMF_apply]
        exact Finset.sum_eq_zero fun i _ ↦ by simp [hW0 i L hL]
      simp [hμ0], hμ01, hμ02, Real.negMulLog_def]
    simp only [one_div, Real.log_inv]; push_cast; field_simp [hlog2]; ring

private lemma coverageVal_fin3_one_eq {w : Fin 3 → ℝ} (hsum : w 0 + w 1 + w 2 = 1)
    {m : ℝ} (hm : 0 ≤ m) (hm0 : m ≤ w 0) (hm1 : m ≤ w 1) (hm2 : m ≤ w 2)
    (hw01 : w 0 + w 1 = 1 - m) : coverageVal uniqAcc 1 w = 1 - m := by
  refine le_antisymm ?_ ?_
  · obtain ⟨L, hL⟩ := exists_listCand_eq_coverageVal uniqAcc 1 w; rw [← hL, Fin.sum_univ_three]
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := L.val) (t := Finset.univ) (by simpa using Nat.lt_succ_of_le L.card_le)
    have hci : cov uniqAcc i L.val = 0 := by simp [cov_uniqAcc, hi]
    have hc0 := mul_le_mul_of_nonneg_left (cov_le_one uniqAcc 0 L.val) (hm.trans hm0)
    have hc1 := mul_le_mul_of_nonneg_left (cov_le_one uniqAcc 1 L.val) (hm.trans hm1)
    have hc2 := mul_le_mul_of_nonneg_left (cov_le_one uniqAcc 2 L.val) (hm.trans hm2)
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hi3 with rfl | rfl | rfl <;> rw [hci, mul_zero] <;> linarith
  · refine (le_of_eq ?_).trans (sum_cov_le_coverageVal uniqAcc 1 w exList01)
    rw [Fin.sum_univ_three]; simp [cov_uniqAcc, exList01]; linarith

/-- Dual reference-prior comparison for $q = (4/5, 1/10, 1/10)$: $r = (2/3, 1/6, 1/6)$ attains
$\mathrm{kl}_+(1 \| V_1(r)) - D(q \| r) = 1/5 = \mathcal{R}_1(q, 1)$, whereas the unoptimized
choice $r = q$ yields only $\log_2(10/9) < 1/5$. -/
theorem exPrior08_dual_comparison :
    klp 1 (coverageVal uniqAcc 1 fun θ ↦ (exRefPrior08 θ).toReal) -
        klPMF exPrior08 exRefPrior08 = 1 / 5 ∧
      klp 1 (coverageVal uniqAcc 1 fun θ ↦ (exPrior08 θ).toReal) -
        klPMF exPrior08 exPrior08 = Real.logb 2 (10 / 9) ∧
      Real.logb 2 (10 / 9) < 1 / 5 := by
  have hVr : coverageVal uniqAcc 1 (fun θ ↦ (exRefPrior08 θ).toReal) = 5 / 6 := by
    linarith [coverageVal_fin3_one_eq (w := fun θ ↦ (exRefPrior08 θ).toReal) (m := 1 / 6)
      (by simp only [toReal_exRefPrior08]; norm_num) (by norm_num)
      (by simp only [toReal_exRefPrior08]; norm_num) (by simp only [toReal_exRefPrior08]; norm_num)
      (by simp only [toReal_exRefPrior08]; norm_num) (by simp only [toReal_exRefPrior08]; norm_num)]
  have hVq : coverageVal uniqAcc 1 (fun θ ↦ (exPrior08 θ).toReal) = 9 / 10 := by
    linarith [coverageVal_fin3_one_eq (w := fun θ ↦ (exPrior08 θ).toReal) (m := 1 / 10)
      (by simp only [toReal_exPrior08]; norm_num) (by norm_num)
      (by simp only [toReal_exPrior08]; norm_num) (by simp only [toReal_exPrior08]; norm_num)
      (by simp only [toReal_exPrior08]; norm_num) (by simp only [toReal_exPrior08]; norm_num)]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [hVr, klp_of_lt (by norm_num), klb_eq_logb, klPMF_eq_sum, Fin.sum_univ_three]
    simp only [toReal_exPrior08, toReal_exRefPrior08, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, sub_self, zero_mul, add_zero, one_mul, Real.logb]; norm_num
    rw [show (6 / 5 : ℝ) = 2 * 3 / 5 by norm_num, Real.log_div (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
    field_simp [hlog2.ne']; ring
  · rw [hVq, klPMF_self, sub_zero, klp_of_lt (by norm_num), klb_eq_logb]; norm_num
  · rw [Real.logb, div_lt_iff₀ hlog2]
    have hpow : 5 * Real.log (10 / 9 : ℝ) = Real.log ((10 / 9 : ℝ) ^ 5) := by simp
    linarith [Real.log_lt_log (by positivity : (0 : ℝ) < (10 / 9) ^ 5)
      (by norm_num : ((10 / 9 : ℝ) ^ 5) < 2)]

end Example08

/-! ### Transitive symmetry, uniform list-Fano, halving, and $M = 4$ overlap -/

section TransitiveUniformAndM4

private lemma toReal_uniformFintype (X : Type*) [Fintype X] [Nonempty X] (x : X) :
    (PMF.uniformFintype X x).toReal = 1 / (Fintype.card X : ℝ) := by
  rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

/-- Transitive symmetry attainment: when a finite group $\Gamma$ acts on $\Theta$ and $Y$
preserving $f$ and acting transitively on $\Theta$, the uniform prior $q$ satisfies
$\mathcal{R}_n(q, s) = \mathrm{kl}_+(s \| V_n(q))$ for every $s \in [0, 1]$. -/
theorem transitive_attains {Θ Y Γ : Type*} [Fintype Θ] [Nonempty Θ] [Fintype Y]
    [Group Γ] [Finite Γ] [MulAction Γ Θ] [MulAction Γ Y] [MulAction.IsPretransitive Γ Θ]
    (f : Θ → Y → Bool) (hinv : ∀ g : Γ, ∀ θ y, f (g • θ) (g • y) = f θ y)
    (hacc : ∀ θ, ∃ y, f θ y = true) (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    Rn f n (PMF.uniformFintype Θ) s =
      klp s (coverageVal f n fun θ ↦ (PMF.uniformFintype Θ θ).toReal) := by
  classical
  cases nonempty_fintype Γ
  let q := PMF.uniformFintype Θ; let v := coverageVal f n fun θ ↦ (q θ).toReal
  have hlow : klp s v ≤ Rn f n q s := by
    simpa [v, klPMF_self] using thm2_dual_weak f n q hacc hs (r := q) Set.Subset.rfl
  refine le_antisymm ?_ hlow
  rcases le_or_gt s v with hle | hv_lt; · rw [Rn_eq_zero_of_le_Vn f n q hle, klp_of_le hle]
  have cΘ_pos : (0 : ℝ) < Fintype.card Θ := Nat.cast_pos.mpr Fintype.card_pos
  have cΓ_pos : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.mpr Fintype.card_pos
  have hv_pos : 0 < v := coverageVal_pos_of_pos f n (fun _ ↦ ENNReal.toReal_nonneg)
    (θ₀ := Classical.arbitrary Θ)
    (by dsimp only [q]; rw [toReal_uniformFintype]; positivity) (hacc _)
  have hv1' : 1 - v ≠ 0 := by linarith [hv_lt.trans_le hs.2]
  obtain ⟨L₀, hL₀⟩ := exists_listCand_eq_coverageVal f n fun θ ↦ (q θ).toReal
  have hsum_L0 : ∑ θ : Θ, cov f θ L₀.val = Fintype.card Θ * v := by
    have hL₀' : (1 / (Fintype.card Θ : ℝ)) * ∑ θ : Θ, cov f θ L₀.val = v := by
      rw [Finset.mul_sum]; exact (Finset.sum_congr rfl fun θ _ ↦ by
        change _ = (PMF.uniformFintype Θ θ).toReal * _; rw [toReal_uniformFintype]).trans hL₀
    field_simp [cΘ_pos.ne'] at hL₀'; linarith
  let Lg (g : Γ) : ListCand Y n := ⟨L₀.val.image (g • ·), Finset.card_image_le.trans L₀.card_le⟩
  have hcov_Lg (g : Γ) (θ : Θ) : cov f θ (Lg g).val = cov f (g⁻¹ • θ) L₀.val := by
    have hc : Covers f θ (Lg g).val ↔ Covers f (g⁻¹ • θ) L₀.val := by
      simp only [covers_iff, Lg, Finset.mem_image]
      exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hf⟩ ↦ ⟨y, hy, by rw [← hinv g, smul_inv_smul, hf]⟩,
        fun ⟨y, hy, hf⟩ ↦ ⟨g • y, ⟨y, hy, rfl⟩, by rwa [← hinv g, smul_inv_smul] at hf⟩⟩
    by_cases h : Covers f θ (Lg g).val <;>
      [rw [cov_of_covers h, cov_of_covers (hc.mp h)];
       rw [cov_of_not_covers h, cov_of_not_covers (mt hc.mpr h)]]
  have hcol_cov (g : Γ) : ∑ θ : Θ, cov f θ (Lg g).val = Fintype.card Θ * v := by
    simp_rw [hcov_Lg g]
    exact (Equiv.sum_comp (MulAction.toPerm g⁻¹) fun θ ↦ cov f θ L₀.val).trans hsum_L0
  have hrow_cov (θ : Θ) : ∑ g : Γ, cov f θ (Lg g).val = Fintype.card Γ * v := by
    have hconst (θ₁ θ₂ : Θ) : ∑ g : Γ, cov f θ₁ (Lg g).val = ∑ g : Γ, cov f θ₂ (Lg g).val := by
      obtain ⟨k, rfl⟩ := MulAction.exists_smul_eq Γ θ₁ θ₂; simp_rw [hcov_Lg]
      rw [← Equiv.sum_comp (Equiv.mulLeft k) fun g ↦ cov f (g⁻¹ • (k • θ₁)) L₀.val]
      exact Finset.sum_congr rfl fun g _ ↦ by
        simp only [Equiv.coe_mulLeft, mul_inv_rev, mul_smul, inv_smul_smul]
    have htot : (Fintype.card Θ : ℝ) * ∑ g : Γ, cov f θ (Lg g).val =
        Fintype.card Γ * (Fintype.card Θ * v) := by
      calc (Fintype.card Θ : ℝ) * ∑ g : Γ, cov f θ (Lg g).val
          = ∑ g : Γ, ∑ θ' : Θ, cov f θ' (Lg g).val := by
              rw [← Finset.sum_comm, Finset.sum_congr rfl fun θ' _ ↦ hconst θ' θ,
                Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = Fintype.card Γ * (Fintype.card Θ * v) := by
              simp_rw [hcol_cov, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    nlinarith
  let u (θ : Θ) (g : Γ) : ℝ :=
    (cov f θ (Lg g).val * (s / v) + (1 - cov f θ (Lg g).val) * ((1 - s) / (1 - v))) /
      Fintype.card Γ
  have hu_nn (θ : Θ) (g : Γ) : 0 ≤ u θ g := div_nonneg (add_nonneg
    (mul_nonneg (cov_nonneg f θ _) (div_nonneg hs.1 hv_pos.le))
    (mul_nonneg (sub_nonneg.mpr (cov_le_one f θ _))
      (div_nonneg (by linarith [hs.2]) (by linarith [hv_lt.trans_le hs.2])))) cΓ_pos.le
  have hu_row (θ : Θ) : ∑ g : Γ, u θ g = 1 := by
    simp only [u, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hrow_cov θ]
    field_simp [hv_pos.ne', hv1', cΓ_pos.ne']; ring
  let w (θ : Θ) (L : ListCand Y n) : ℝ := ∑ g ∈ Finset.univ.filter (Lg · = L), u θ g
  have hw_nn (θ : Θ) (L : ListCand Y n) : 0 ≤ w θ L := Finset.sum_nonneg fun g _ ↦ hu_nn θ g
  let W : DiscreteChannel Θ (ListCand Y n) := fun θ ↦ PMF.ofFintype
    (fun L ↦ ENNReal.ofReal (w θ L)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun L _ ↦ hw_nn θ L,
        Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _), hu_row θ]
      exact ENNReal.ofReal_one)
  have hW_toReal (θ : Θ) (L : ListCand Y n) : (W θ L).toReal = w θ L := by
    simp [W, ENNReal.toReal_ofReal (hw_nn θ L)]
  have hW_cov : s ≤ listCov f q W := by
    rw [listCov_def]; refine le_of_eq ?_; symm
    have hθ (θ : Θ) : ∑ L : ListCand Y n, (q θ).toReal * (W θ L).toReal * cov f θ L.val =
        (1 / Fintype.card Θ) * s := by
      dsimp only [q]; simp_rw [toReal_uniformFintype, hW_toReal, mul_assoc, ← Finset.mul_sum]
      congr 1; simp_rw [w, Finset.sum_mul]
      rw [Finset.sum_congr rfl (g := fun L ↦ ∑ g ∈ Finset.univ.filter (Lg · = L),
            u θ g * cov f θ (Lg g).val)
          (fun L _ ↦ Finset.sum_congr rfl fun g hg ↦ by rw [← (Finset.mem_filter.mp hg).2]),
        Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)]
      have hsq (g : Γ) : u θ g * cov f θ (Lg g).val =
          cov f θ (Lg g).val * (s / v / Fintype.card Γ) := by
        simp only [u]; rw [cov_def]; split_ifs <;> ring
      simp_rw [hsq, ← Finset.sum_mul, hrow_cov θ]; field_simp [hv_pos.ne', cΓ_pos.ne']
    simp_rw [hθ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [cΘ_pos.ne']
  have hμ (L : ListCand Y n) : (channelOutputPMF q W L).toReal =
      ∑ g ∈ Finset.univ.filter (Lg · = L), (1 / (Fintype.card Γ : ℝ)) := by
    rw [toReal_channelOutputPMF_apply]; dsimp only [q]
    simp_rw [toReal_uniformFintype, hW_toReal, w, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun g _ ↦ ?_
    simp only [u, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcol_cov g]
    field_simp [hv_pos.ne', hv1', cΓ_pos.ne', cΘ_pos.ne']; ring
  refine (Rn_le_of_le_listCov f n q hW_cov).trans ?_
  rw [channelMutualInfo_eq_sum, klp_of_lt hv_lt, klb_eq_logb]
  have hθ_mi (θ : Θ) : ∑ L : ListCand Y n, (q θ).toReal * (W θ L).toReal *
        Real.logb 2 ((W θ L).toReal / (channelOutputPMF q W L).toReal) ≤
      (1 / Fintype.card Θ) *
        (s * Real.logb 2 (s / v) + (1 - s) * Real.logb 2 ((1 - s) / (1 - v))) := by
    simp_rw [hμ, hW_toReal]; dsimp only [q]
    simp_rw [toReal_uniformFintype, mul_assoc, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Finset.sum_le_sum fun L _ ↦ log_sum_le_bits _ (u θ)
      (fun _ ↦ 1 / (Fintype.card Γ : ℝ)) (fun g _ ↦ hu_nn θ g) (fun _ _ ↦ by positivity)
      (fun _ _ _ ↦ by positivity)).trans_eq ?_
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)]
    have hterm (g : Γ) : u θ g * Real.logb 2 (u θ g / (1 / (Fintype.card Γ : ℝ))) =
        (cov f θ (Lg g).val * ((s / v) * Real.logb 2 (s / v)) +
          (1 - cov f θ (Lg g).val) * (((1 - s) / (1 - v)) * Real.logb 2 ((1 - s) / (1 - v)))) /
          Fintype.card Γ := by
      simp only [u]; rw [cov_def]; split_ifs <;> simp <;> field_simp [cΓ_pos.ne']
    simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hrow_cov θ]
    field_simp [hv_pos.ne', hv1', cΓ_pos.ne']
  refine (Finset.sum_le_sum fun θ _ ↦ hθ_mi θ).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [cΘ_pos.ne']

private lemma coverageVal_uniform_uniqAcc {M n : ℕ} [NeZero M] (hn : n + 1 ≤ M) :
    coverageVal uniqAcc n (fun θ : Fin M ↦ (PMF.uniformFintype (Fin M) θ).toReal) =
      (n + 1 : ℝ) / M := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  refine le_antisymm ?_ ?_
  · obtain ⟨L, hL⟩ := exists_listCand_eq_coverageVal uniqAcc n
      fun θ : Fin M ↦ (PMF.uniformFintype (Fin M) θ).toReal
    rw [← hL]
    have hsum : ∑ θ : Fin M, cov uniqAcc θ L.val = L.val.card := by simp [cov_uniqAcc]
    simp_rw [toReal_uniformFintype, Fintype.card_fin, ← Finset.mul_sum, hsum, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast L.card_le) hM.le
  · obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin M))) (n := n + 1) (by simpa using hn)
    refine (le_of_eq ?_).trans (sum_cov_le_coverageVal uniqAcc n _ ⟨S, hScard.le⟩)
    have hsum : ∑ θ : Fin M, cov uniqAcc θ S = n + 1 := by simp [cov_uniqAcc, hScard]
    simp_rw [toReal_uniformFintype, Fintype.card_fin, ← Finset.mul_sum, hsum]; ring

/-- Uniform unique-answer list-Fano frontier: for $q$ uniform on `Fin M` and $n + 1 < M$,
$\mathcal{R}_n(q, s) = \mathrm{kl}_+(s \| (n + 1) / M)$ for all $s \in [0, 1]$. -/
theorem eq28_uniform {M n : ℕ} [NeZero M] (hn : n + 1 < M) {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    Rn uniqAcc n (PMF.uniformFintype (Fin M)) s = klp s ((n + 1 : ℝ) / M) := by
  have hinv (g : Equiv.Perm (Fin M)) (θ y : Fin M) : uniqAcc (g • θ) (g • y) = uniqAcc θ y := by
    by_cases h : θ = y
    · subst h; rw [(uniqAcc_eq_true _ _).mpr rfl, (uniqAcc_eq_true _ _).mpr rfl]
    · rw [uniqAcc_eq_false (by simpa [Equiv.Perm.smul_def] using h), uniqAcc_eq_false h]
  rw [transitive_attains (Γ := Equiv.Perm (Fin M)) uniqAcc hinv uniqAcc_exists n hs,
    coverageVal_uniform_uniqAcc hn.le]

/-- Zero-error specialization on uniform `Fin M`: when $n + 1 < M$,
$\mathcal{R}_n(q, 1) = \log_2(M / (n + 1))$. -/
theorem eq28_zero_error {M n : ℕ} [NeZero M] (hn : n + 1 < M) :
    Rn uniqAcc n (PMF.uniformFintype (Fin M)) 1 = Real.logb 2 ((M : ℝ) / (n + 1)) := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  rw [eq28_uniform hn ⟨zero_le_one, le_rfl⟩, klp_of_lt ((div_lt_one hM).mpr (by exact_mod_cast hn)),
    klb_eq_logb, one_div_div]; ring

private lemma logb_div_le_iff_mul_rpow_neg {M n : ℕ} [NeZero M] (B : ℝ) :
    Real.logb 2 ((M : ℝ) / (n + 1)) ≤ B ↔ (M : ℝ) * (2 : ℝ) ^ (-B) ≤ n + 1 := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ B := Real.rpow_pos_of_pos (by norm_num) B
  rw [Real.rpow_neg (by norm_num), mul_inv_le_iff₀ h2pos, mul_comm ((n : ℝ) + 1),
    ← div_le_iff₀ hn1]; constructor
  · intro h
    rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) (div_pos hM hn1)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h
  · intro h
    exact (Real.logb_le_logb_of_le (by norm_num) (div_pos hM hn1) h).trans_eq
      (Real.logb_rpow (by norm_num) (by norm_num))

/-- Converse of the uniform zero-error halving characterization: any protocol achieving zero error
in at most $n$ verifications with auxiliary information at most $B \ge 0$ satisfies
$M 2^{-B} \le n + 1$. -/
theorem eq28_halving_converse {M n : ℕ} [NeZero M] {Z : Type*} [Fintype Z] [Nonempty Z]
    (t : Proto (Fin M) (Fin M) Z) (hv : t.vdepth ≤ n)
    (hacc1 : 1 ≤ t.pAcc uniqAcc exactVerifier (PMF.uniformFintype (Fin M))) {B : ℝ} (hB : 0 ≤ B)
    (hbaux : t.baux uniqAcc exactVerifier (fun θ ↦ (PMF.uniformFintype (Fin M) θ).toReal) ≤ B) :
    (M : ℝ) * (2 : ℝ) ^ (-B) ≤ n + 1 := by
  rcases le_or_gt M (n + 1) with hle | hlt
  · have h2le : (2 : ℝ) ^ (-B) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    nlinarith [show (M : ℝ) ≤ n + 1 by exact_mod_cast hle, Nat.cast_nonneg (α := ℝ) M]
  · refine (logb_div_le_iff_mul_rpow_neg B).mp ?_
    rw [← eq28_zero_error hlt]
    exact (thm2_hardcap uniqAcc (PMF.uniformFintype (Fin M)) uniqAcc_exists t n hv hacc1).trans
      hbaux

/-- Exact uniform zero-error halving characterization: a zero-error protocol with verification
depth at most $n$ and auxiliary information at most $B \ge 0$ exists if and only if
$M 2^{-B} \le n + 1$. -/
theorem eq28_halving {M n : ℕ} [NeZero M] {B : ℝ} (hB : 0 ≤ B) :
    (∃ t : Proto (Fin M) (Fin M) (ListCand (Fin M) n),
      t.vdepth ≤ n ∧ 1 ≤ t.pAcc uniqAcc exactVerifier (PMF.uniformFintype (Fin M)) ∧
        t.baux uniqAcc exactVerifier (fun θ ↦ (PMF.uniformFintype (Fin M) θ).toReal) ≤ B) ↔
      (M : ℝ) * (2 : ℝ) ^ (-B) ≤ n + 1 := by
  have : Nonempty (ListCand (Fin M) n) := listCand_nonempty n
  refine ⟨fun ⟨t, hv, ha, hb⟩ ↦ eq28_halving_converse t hv ha hB hb, fun hle ↦ ?_⟩
  obtain ⟨W, next, _, _, _, _, hv, _, _, ha, hb⟩ :=
    thm2_attained_single_call uniqAcc n (PMF.uniformFintype (Fin M)) uniqAcc_exists (s := 1) le_rfl
  refine ⟨Proto.call W next, hv, ha, hb.trans_le ?_⟩
  rcases le_or_gt M (n + 1) with hMle | hlt
  · rw [cor12_all_listed _ (by simpa using hMle)]; exact hB
  · rw [eq28_zero_error hlt]; exact (logb_div_le_iff_mul_rpow_neg B).mpr hle

/-- Overlapping acceptance predicate on `Fin 4`: `true` accepts `{0, 1, 2}` and `false` accepts
`{3}`. -/
def f4 (θ : Fin 4) (y : Bool) : Bool := if y then decide (θ ≠ 3) else decide (θ = 3)

/-- Overlapping-acceptance gap on uniform `Fin 4` at $n = 0$: $\mathcal{R}_0(q, 1) = h_2(1/4)$,
whereas the unoptimized uniform reference bound $\mathrm{kl}_+(1 \| V_0(q))$ is strictly smaller
at $\log_2(4/3)$. -/
theorem ex_M4_overlap :
    let q := PMF.uniformFintype (Fin 4)
    Rn f4 0 q 1 = binEntropyBase2 (1 / 4) ∧
      klp 1 (coverageVal f4 0 fun θ ↦ (q θ).toReal) = Real.logb 2 (4 / 3) ∧
      Real.logb 2 (4 / 3) < binEntropyBase2 (1 / 4) := by
  intro q; have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq_ne (θ : Fin 4) : q θ ≠ 0 := fun h0 ↦ by
    have ht := toReal_uniformFintype (Fin 4) θ; rw [h0, ENNReal.toReal_zero] at ht; norm_num at ht
  have hf4_acc (θ : Fin 4) : ∃ y : Bool, f4 θ y = true := by
    fin_cases θ <;> [exact ⟨true, rfl⟩; exact ⟨true, rfl⟩; exact ⟨true, rfl⟩; exact ⟨false, rfl⟩]
  let Lt : ListCand Bool 0 := ⟨{true}, by simp⟩; let Lf : ListCand Bool 0 := ⟨{false}, by simp⟩
  have hLt_ne_Lf : Lt ≠ Lf := by decide
  have hh2 : binEntropyBase2 (1 / 4) =
      3 / 4 * Real.logb 2 (4 / 3) + 1 / 4 * Real.logb 2 4 := by
    rw [binEntropyBase2_eq_logb]
    rw [show Real.logb 2 (1 / 4 : ℝ) = -Real.logb 2 4 by
          simp only [one_div, Real.logb, Real.log_inv, neg_div],
      show Real.logb 2 (1 - 1 / 4 : ℝ) = -Real.logb 2 (4 / 3 : ℝ) by
        rw [show (1 - 1 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num]
        simp only [Real.logb, Real.log_inv, neg_div]]; ring
  have hVq : coverageVal f4 0 (fun θ ↦ (q θ).toReal) = 3 / 4 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨L, hL⟩ := exists_listCand_eq_coverageVal f4 0 fun θ ↦ (q θ).toReal
      rw [← hL, Fin.sum_univ_four]; dsimp only [q]
      simp only [toReal_uniformFintype, Fintype.card_fin]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp L.card_le with hc0 | hc1
      · rw [Finset.card_eq_zero.mp hc0]; simp; norm_num
      · obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hc1; rw [hb]; cases b <;> simp [f4] <;> norm_num
    · refine (le_of_eq ?_).trans (sum_cov_le_coverageVal f4 0 _ Lt)
      rw [Fin.sum_univ_four]; dsimp only [q]; simp [Fintype.card_fin, Lt, f4]; norm_num
  have hpoly := cor12_polytope f4 0 q hq_ne hf4_acc
  have hRn_le : Rn f4 0 q 1 ≤ binEntropyBase2 (1 / 4) := by
    let μ4 : PMF (ListCand Bool 0) := PMF.ofFintype
      (fun L ↦ if L = Lt then ENNReal.ofReal (3 / 4) else if L = Lf then ENNReal.ofReal (1 / 4)
        else 0) (by
        rw [← Finset.sum_subset (s₁ := {Lt, Lf}) (Finset.subset_univ _) fun L _ hL ↦ by
            simp [show L ≠ Lt from fun h ↦ hL (by simp [h]),
              show L ≠ Lf from fun h ↦ hL (by simp [h])], Finset.sum_pair hLt_ne_Lf]
        simp only [↓reduceIte, ite_eq_right_iff.mpr fun h : Lf = Lt ↦ absurd h.symm hLt_ne_Lf]
        rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        norm_num)
    have hcov_μ4 (i : Fin 4) :
        covVec f4 0 μ4 i = (![3 / 4, 3 / 4, 3 / 4, 1 / 4] : Fin 4 → ℝ) i := by
      rw [covVec_def, ← Finset.sum_subset (s₁ := {Lt, Lf}) (Finset.subset_univ _) fun L _ hL ↦ by
          simp [μ4, show L ≠ Lt from fun h ↦ hL (by simp [h]),
            show L ≠ Lf from fun h ↦ hL (by simp [h])], Finset.sum_pair hLt_ne_Lf]
      simp only [μ4, PMF.ofFintype_apply, ↓reduceIte,
        ite_eq_right_iff.mpr fun h : Lf = Lt ↦ absurd h.symm hLt_ne_Lf]
      rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
      fin_cases i <;> simp [Lt, Lf, f4]
    refine (hpoly.2 ⟨covVec f4 0 μ4, ⟨fun i ↦ by rw [hcov_μ4 i]; fin_cases i <;> norm_num, μ4, rfl⟩,
      rfl⟩).trans_eq ?_
    rw [Fin.sum_univ_four, hh2]; dsimp only [q]
    simp only [toReal_uniformFintype, Fintype.card_fin, hcov_μ4]; norm_num; ring
  have hRn_ge : binEntropyBase2 (1 / 4) ≤ Rn f4 0 q 1 := by
    obtain ⟨a, ⟨ha_pos, μ, rfl⟩, hRn_eq⟩ := hpoly.1
    rw [hRn_eq, Fin.sum_univ_four, hh2]; dsimp only [q]
    simp only [toReal_uniformFintype, Fintype.card_fin]
    have hc_eq (i : Fin 4) (hi : i ≠ 3) : covVec f4 0 μ i = covVec f4 0 μ 0 :=
      Finset.sum_congr rfl fun L _ ↦ congrArg ((μ L).toReal * ·) <| by
        have hiff : Covers f4 i L.val ↔ Covers f4 0 L.val := by simp [covers_iff, f4, hi]
        by_cases h : Covers f4 i L.val <;>
          [rw [cov_of_covers h, cov_of_covers (hiff.mp h)];
           rw [cov_of_not_covers h, cov_of_not_covers (mt hiff.mpr h)]]
    have hsum_le1 : covVec f4 0 μ 0 + covVec f4 0 μ 3 ≤ 1 := by
      simp_rw [covVec_def, ← Finset.sum_add_distrib, ← mul_add]
      refine μ.sum_toReal_mul_le Finset.univ zero_le_one fun L _ ↦ ?_
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp L.card_le with hc0 | hc1
      · rw [Finset.card_eq_zero.mp hc0]; simp
      · obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hc1; rw [hb]; cases b <;> simp [f4]
    have hgibbs := gibbs_bits (Finset.univ : Finset Bool)
      (fun b ↦ if b then (3 / 4 : ℝ) else 1 / 4)
      (fun b ↦ if b then covVec f4 0 μ 0 else covVec f4 0 μ 3)
      (fun b _ ↦ by cases b <;> norm_num)
      (fun b _ ↦ by cases b <;> [exact (ha_pos 3).le; exact (ha_pos 0).le])
      (fun b _ _ ↦ by cases b <;> [exact (ha_pos 3).ne'; exact (ha_pos 0).ne'])
      (by simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]; linarith)
    simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, Real.logb] at hgibbs ⊢
    rw [hc_eq 1 (by decide), hc_eq 2 (by decide)]
    have hdiv (c x : ℝ) (hc : 0 < c) (hx : 0 < x) :
        Real.log (c / x) = -Real.log x - Real.log (1 / c) := by
      rw [Real.log_div hc.ne' hx.ne', Real.log_div one_ne_zero hc.ne', Real.log_one]; ring
    rw [hdiv (3 / 4) _ (by norm_num) (ha_pos 0), hdiv (1 / 4) _ (by norm_num) (ha_pos 3)] at hgibbs
    norm_num at hgibbs; simp only [one_div, Real.log_inv]
    have hg := mul_nonneg hgibbs hlog2.le; field_simp [hlog2.ne'] at hg ⊢; linarith
  refine ⟨le_antisymm hRn_le hRn_ge, by rw [hVq, klp_of_lt (by norm_num), klb_eq_logb]; norm_num,
    ?_⟩
  rw [hh2]; simp only [Real.logb]
  linarith [div_lt_div_of_pos_right (Real.log_lt_log (by norm_num) (by norm_num : (4 / 3 : ℝ) < 4))
    hlog2]

end TransitiveUniformAndM4

/-! ### Random-budget counterexample (`sec:zero`) and Erokhin $\epsilon$-entropy (`sec:fixed`) -/

section RandomBudgetAndErokhin

/-- Conditional probability $\mathbb{P}(N = j \mid \Theta = \theta)$ that protocol `t` makes
exactly `j` target verifications in world `θ`. -/
def Proto.nLaw {Θ Y Z : Type*} [Fintype Z] (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) :
    Proto Θ Y Z → Θ → ℕ → ℝ
  | .stop _, _, j => if j = 0 then 1 else 0
  | .verify _ _, _, 0 => 0
  | .verify y next, θ, j + 1 => ∑ b : Bool, (G (f θ y) b).toReal * nLaw f G (next b) θ j
  | .call K next, θ, j => ∑ z : Z, (K θ z).toReal * nLaw f G (next z) θ j
  | .rand μ next, θ, j => ∑ z : Z, (μ z).toReal * nLaw f G (next z) θ j

/-- Prior-averaged marginal probability $\mathbb{P}(N = j) = \sum_\theta q_\theta
\mathbb{P}(N = j \mid \Theta = \theta)$ of making `j` target verifications. -/
def Proto.pVerifEq {Θ Y Z : Type*} [Fintype Θ] [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) (t : Proto Θ Y Z) (q : PMF Θ) (j : ℕ) : ℝ :=
  ∑ θ : Θ, (q θ).toReal * t.nLaw f G θ j

/-- Cumulative verification probabilities `Proto.nLaw` sum to `Proto.haltLe`. -/
theorem Proto.sum_nLaw_range_succ_eq_haltLe {Θ Y Z : Type*} [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) :
    ∀ (t : Proto Θ Y Z) (θ : Θ) (n : ℕ),
      ∑ j ∈ Finset.range (n + 1), t.nLaw f G θ j = t.haltLe f G θ n
  | .stop _, _, _ => by rw [Finset.sum_range_succ']; simp [Proto.nLaw]
  | .verify _ _, _, 0 => by simp [Proto.nLaw]
  | .verify _ next, θ, n + 1 => by
      rw [Finset.sum_range_succ', Proto.nLaw, add_zero, Proto.haltLe_verify_succ]
      simp_rw [Proto.nLaw]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ ↦ by
        rw [← Finset.mul_sum, sum_nLaw_range_succ_eq_haltLe f G (next b) θ n]
  | .call _ next, θ, n => by
      simp_rw [Proto.nLaw, Proto.haltLe_call]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ ↦ by
        rw [← Finset.mul_sum, sum_nLaw_range_succ_eq_haltLe f G (next z) θ n]
  | .rand _ next, θ, n => by
      simp_rw [Proto.nLaw, Proto.haltLe_rand]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ ↦ by
        rw [← Finset.mul_sum, sum_nLaw_range_succ_eq_haltLe f G (next z) θ n]

/-- Deterministic branch querying `σ 0`, `σ 1`, `σ 2` in order and halting at the first accepted
candidate. -/
def permBranchProto (σ : Equiv.Perm (Fin 3)) : Proto (Fin 3) (Fin 3) (Equiv.Perm (Fin 3)) :=
  .verify (σ 0) fun b0 ↦
    if b0 then .stop (σ 0)
    else .verify (σ 1) fun b1 ↦ if b1 then .stop (σ 1) else .verify (σ 2) fun _ ↦ .stop (σ 2)

/-- Target-only protocol drawing a uniformly random permutation of `Fin 3` and querying it until
the first accepted response. -/
def permShuffleProto : Proto (Fin 3) (Fin 3) (Equiv.Perm (Fin 3)) :=
  .rand (PMF.uniformFintype (Equiv.Perm (Fin 3))) permBranchProto

/-- Random-budget counterexample on uniform `Fin 3`: `permShuffleProto` is target-only with zero
auxiliary information, achieves accuracy `1`, and has verification count $N$ conditionally uniform
on $\{1, 2, 3\}$ given every world (hence $N \perp \Theta$), yet $\mathbb{E}[V_N(q)] = 8/9 < 1$. -/
theorem random_budget_counterexample :
    let q := PMF.uniformFintype (Fin 3)
    permShuffleProto.IsTargetOnly ∧
      permShuffleProto.baux uniqAcc exactVerifier (fun θ ↦ (q θ).toReal) = 0 ∧
      permShuffleProto.pAcc uniqAcc exactVerifier q = 1 ∧
      (∀ (θ : Fin 3) (j : ℕ),
        permShuffleProto.nLaw uniqAcc exactVerifier θ j =
          if j ∈ ({1, 2, 3} : Finset ℕ) then 1 / 3 else 0) ∧
      (∀ (θ : Fin 3) (j : ℕ),
        (q θ).toReal * permShuffleProto.nLaw uniqAcc exactVerifier θ j =
          (q θ).toReal * permShuffleProto.pVerifEq uniqAcc exactVerifier q j) ∧
      ∑ j ∈ Finset.range 4,
          permShuffleProto.pVerifEq uniqAcc exactVerifier q j *
            coverageVal uniqAcc j (fun θ ↦ (q θ).toReal) = 8 / 9 ∧
      (8 / 9 : ℝ) < permShuffleProto.pAcc uniqAcc exactVerifier q := by
  intro q
  have hi3 (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  have huT (x : Fin 3) : uniqAcc x x = true := (uniqAcc_eq_true x x).mpr rfl
  have huF (σ : Equiv.Perm (Fin 3)) {i k : Fin 3} (h : i ≠ k) : uniqAcc (σ i) (σ k) = false :=
    uniqAcc_eq_false (fun heq ↦ h (σ.injective heq))
  have hbr_acc (σ : Equiv.Perm (Fin 3)) (θ : Fin 3) :
      (permBranchProto σ).acc uniqAcc exactVerifier θ = 1 := by
    have hθ : θ = σ (σ.symm θ) := (σ.apply_symm_apply θ).symm
    rcases hi3 (σ.symm θ) with hi | hi | hi <;> rw [hi] at hθ <;> rw [hθ]
    · simp [permBranchProto, huT]
    · simp [permBranchProto, huT, huF σ (by decide : (1 : Fin 3) ≠ 0)]
    · simp [permBranchProto, huT, huF σ (by decide : (2 : Fin 3) ≠ 0),
        huF σ (by decide : (2 : Fin 3) ≠ 1)]
  have hbr_nLaw (σ : Equiv.Perm (Fin 3)) (θ : Fin 3) (j : ℕ) :
      (permBranchProto σ).nLaw uniqAcc exactVerifier θ j =
        if j = (σ.symm θ : ℕ) + 1 then 1 else 0 := by
    have hθ : θ = σ (σ.symm θ) := (σ.apply_symm_apply θ).symm
    rcases hi3 (σ.symm θ) with hi | hi | hi <;> rw [hi] at hθ ⊢ <;> rw [hθ]
    · rcases j with _ | j <;> simp [permBranchProto, Proto.nLaw, huT]
    · rcases j with _ | _ | j <;>
        simp [permBranchProto, Proto.nLaw, huT, huF σ (by decide : (1 : Fin 3) ≠ 0)]
    · rcases j with _ | _ | _ | j <;>
        simp [permBranchProto, Proto.nLaw, huT, huF σ (by decide : (2 : Fin 3) ≠ 0),
          huF σ (by decide : (2 : Fin 3) ≠ 1)]
  have hnLaw (θ : Fin 3) (j : ℕ) :
      permShuffleProto.nLaw uniqAcc exactVerifier θ j =
        if j ∈ ({1, 2, 3} : Finset ℕ) then 1 / 3 else 0 := by
    simp only [permShuffleProto, Proto.nLaw, toReal_uniformFintype (Equiv.Perm (Fin 3)),
      Fintype.card_perm, Fintype.card_fin, Nat.factorial, hbr_nLaw, ← Finset.mul_sum,
      Finset.sum_boole]
    by_cases hj : j ∈ ({1, 2, 3} : Finset ℕ)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]
      have hj3 : j = 1 ∨ j = 2 ∨ j = 3 := by simpa using hj
      have hcard : (Finset.univ.filter fun x : Equiv.Perm (Fin 3) ↦
          j = (x.symm θ : ℕ) + 1).card = 2 := by
        rcases hj3 with rfl | rfl | rfl <;> fin_cases θ <;> decide
      rw [hcard]; norm_num
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
      have hcard : (Finset.univ.filter fun x : Equiv.Perm (Fin 3) ↦
          j = (x.symm θ : ℕ) + 1).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun x _ heq ↦ hj (by have := (x.symm θ).isLt; simp; omega)
      rw [hcard]; norm_num
  have hpVerif (j : ℕ) : permShuffleProto.pVerifEq uniqAcc exactVerifier q j =
      if j ∈ ({1, 2, 3} : Finset ℕ) then 1 / 3 else 0 := by
    simp_rw [Proto.pVerifEq, hnLaw, ← Finset.sum_mul, q.sum_toReal_eq_one, one_mul]
  have hpAcc : permShuffleProto.pAcc uniqAcc exactVerifier q = 1 := by
    simp [Proto.pAcc_def, permShuffleProto, hbr_acc, PMF.sum_toReal_eq_one]
  refine ⟨fun σ ↦ by simp [permBranchProto], by simp [permShuffleProto, permBranchProto], hpAcc,
    hnLaw, fun θ j ↦ by rw [hnLaw, hpVerif], ?_, by rw [hpAcc]; norm_num⟩
  have hV1 : coverageVal uniqAcc 1 (fun θ ↦ (q θ).toReal) = 2 / 3 := by
    dsimp only [q]; rw [coverageVal_uniform_uniqAcc (by omega)]; norm_num
  have hV2 : coverageVal uniqAcc 2 (fun θ ↦ (q θ).toReal) = 1 := by
    dsimp only [q]; rw [coverageVal_uniform_uniqAcc (by omega)]; norm_num
  have hV3 : coverageVal uniqAcc 3 (fun θ ↦ (q θ).toReal) = 1 := le_antisymm
    ((coverageVal_le_sum uniqAcc 3 fun _ ↦ ENNReal.toReal_nonneg).trans_eq q.sum_toReal_eq_one)
    (hV2 ▸ coverageVal_mono_budget uniqAcc (by omega : 2 ≤ 3) _)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hpVerif]
  rw [hV1, hV2, hV3]; norm_num

private lemma toReal_pmf_map {Y Z : Type*} [Fintype Y] [DecidableEq Z] (p : PMF Y) (g : Y → Z)
    (z : Z) : (p.map g z).toReal = ∑ y ∈ Finset.univ.filter (g · = z), (p y).toReal := by
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun y _ ↦ by split_ifs <;> simp [p.apply_ne_top], Finset.sum_filter]
  exact Finset.sum_congr rfl fun y _ ↦ by by_cases h : g y = z <;> [simp [h]; simp [h, Ne.symm h]]

private lemma channelMutualInfo_map_le {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (p : PMF X) (W : DiscreteChannel X Y) (g : Y → Z) :
    channelMutualInfo p (fun x ↦ (W x).map g) ≤ channelMutualInfo p W := by
  classical
  have hout : channelOutputPMF p (fun x ↦ (W x).map g) = (channelOutputPMF p W).map g := by
    rw [channelOutputPMF_def, channelOutputPMF_def, PMF.map_bind]
  rw [channelMutualInfo_eq_sum, channelMutualInfo_eq_sum]; refine Finset.sum_le_sum fun x _ ↦ ?_
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := p x)) with hp0 | hpx; · simp [← hp0]
  simp_rw [mul_assoc, ← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ hpx.le
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_le_sum fun z _ ↦ ?_; rw [hout, toReal_pmf_map, toReal_pmf_map]
  exact log_sum_le_bits _ _ _ (fun _ _ ↦ ENNReal.toReal_nonneg)
    (fun _ _ ↦ ENNReal.toReal_nonneg) fun y _ hWy ↦ by
      have hpos : 0 < (channelOutputPMF p W y).toReal := by
        rw [toReal_channelOutputPMF_apply]
        exact lt_of_lt_of_le (mul_pos hpx (lt_of_le_of_ne ENNReal.toReal_nonneg hWy.symm))
          (Finset.single_le_sum (f := fun x' ↦ (p x').toReal * (W x' y).toReal)
            (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ x))
      exact hpos.ne'

/-- At zero verifications (`n = 0`), every candidate list in `ListCand Y 0` is either empty or a
singleton. -/
theorem listCand_zero_eq_empty_or_singleton {Y : Type*} (L : ListCand Y 0) :
    L.val = ∅ ∨ ∃ y : Y, L.val = {y} := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp L.card_le with h0 | h1
  · exact Or.inl (Finset.card_eq_zero.mp h0)
  · exact Or.inr (Finset.card_eq_one.mp h1)

/-- At zero verifications (`n = 0`) and unique answers (`uniqAcc`), the list rate–distortion
function $\mathcal{R}_0(q, 1 - \epsilon)$ coincides with Erokhin's classical Hamming-distortion
$\epsilon$-entropy (in bits). -/
theorem Rn_zero_uniq_eq_erokhin {Θ : Type*} [Fintype Θ] [DecidableEq Θ] [Nonempty Θ]
    (q : PMF Θ) {ε : ℝ} (hε : 0 ≤ ε) :
    Rn uniqAcc 0 q (1 - ε) =
        sInf {x : ℝ | ∃ W : DiscreteChannel Θ Θ,
          (∑ θ : Θ, (q θ).toReal * (1 - (W θ θ).toReal) ≤ ε) ∧ x = channelMutualInfo q W} ∧
      Rn uniqAcc 0 q (1 - ε) = rateDistortion q (hammingDistortion Θ) ε / Real.log 2 := by
  let emb (y : Θ) : ListCand Θ 0 := ⟨{y}, by simp⟩
  have hemb_inj : Function.Injective emb := fun _ _ h ↦
    Finset.singleton_injective (congrArg ListCand.val h)
  let proj (L : ListCand Θ 0) : Θ :=
    if h : ∃ y : Θ, L = emb y then Classical.choose h else Classical.arbitrary Θ
  have hproj_emb (y : Θ) : proj (emb y) = y := by
    dsimp only [proj]; split_ifs with hex
    · exact hemb_inj (Classical.choose_spec hex).symm
    · exact absurd ⟨y, rfl⟩ hex
  have hcov_emb (θ : Θ) (L : ListCand Θ 0) : cov uniqAcc θ L.val = if L = emb θ then 1 else 0 := by
    rcases listCand_zero_eq_empty_or_singleton L with h0 | ⟨y, hy⟩
    · simp [h0, (show L ≠ emb θ from fun h ↦ by simp [emb, ListCand.ext_iff, h0] at h)]
    · simp [hy, (show L = emb θ ↔ θ = y by
        simp [emb, ListCand.ext_iff, hy, Finset.singleton_inj, eq_comm])]
  have hemb_cov (W : DiscreteChannel Θ Θ)
      (hW_err : ∑ θ : Θ, (q θ).toReal * (1 - (W θ θ).toReal) ≤ ε) :
      1 - ε ≤ listCov uniqAcc q (fun θ ↦ (W θ).map emb) := by
    rw [listCov_def]
    have hrow (θ : Θ) : ∑ L : ListCand Θ 0,
        (q θ).toReal * ((W θ).map emb L).toReal * cov uniqAcc θ L.val =
          (q θ).toReal * (W θ θ).toReal := by
      simp_rw [hcov_emb, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]; congr 1; rw [toReal_pmf_map]
      simp [show Finset.univ.filter (emb · = emb θ) = {θ} by ext y; simp [hemb_inj.eq_iff]]
    simp_rw [hrow]
    have hsub : ∑ θ : Θ, (q θ).toReal * (1 - (W θ θ).toReal) =
        1 - ∑ θ : Θ, (q θ).toReal * (W θ θ).toReal := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, q.sum_toReal_eq_one]
    linarith
  let S_sym := {x : ℝ | ∃ W : DiscreteChannel Θ Θ,
    (∑ θ : Θ, (q θ).toReal * (1 - (W θ θ).toReal) ≤ ε) ∧ x = channelMutualInfo q W}
  have hS_list_bdd : BddBelow {x : ℝ | ∃ W : DiscreteChannel Θ (ListCand Θ 0),
      1 - ε ≤ listCov uniqAcc q W ∧ x = channelMutualInfo q W} :=
    ⟨0, fun _ ⟨W, _, hx⟩ ↦ hx ▸ channelMutualInfo_nonneg q W⟩
  have hS_sym_bdd : BddBelow S_sym := ⟨0, fun _ ⟨W, _, hx⟩ ↦ hx ▸ channelMutualInfo_nonneg q W⟩
  have hW_id : (∑ θ : Θ, (q θ).toReal * (1 - ((PMF.pure θ : PMF Θ) θ).toReal)) ≤ ε := by simp [hε]
  have hS_sym_ne : S_sym.Nonempty := ⟨_, fun θ ↦ PMF.pure θ, hW_id, rfl⟩
  have heq1 : Rn uniqAcc 0 q (1 - ε) = sInf S_sym := by
    rw [Rn_def]
    refine le_antisymm (le_csInf hS_sym_ne ?_) (le_csInf ⟨_, _, hemb_cov _ hW_id, rfl⟩ ?_)
    · rintro _ ⟨W, hW_err, rfl⟩
      exact (csInf_le hS_list_bdd ⟨_, hemb_cov W hW_err, rfl⟩).trans
        (channelMutualInfo_map_le q W emb)
    · rintro _ ⟨W, hW_cov, rfl⟩; let Wp : DiscreteChannel Θ Θ := fun θ ↦ (W θ).map proj
      have hWp_err : ∑ θ : Θ, (q θ).toReal * (1 - (Wp θ θ).toReal) ≤ ε := by
        have hdiag (θ : Θ) : ∑ L : ListCand Θ 0, (W θ L).toReal * cov uniqAcc θ L.val ≤
            (Wp θ θ).toReal := by
          simp_rw [hcov_emb, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]; dsimp only [Wp]; rw [toReal_pmf_map]
          exact Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hproj_emb θ⟩)
        have hle : ∑ θ : Θ, (q θ).toReal * (1 - (Wp θ θ).toReal) ≤ 1 - listCov uniqAcc q W := by
          rw [listCov_def]; nth_rw 2 [← q.sum_toReal_eq_one]; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_le_sum fun θ _ ↦ ?_; simp_rw [mul_assoc, ← Finset.mul_sum]
          nlinarith [hdiag θ, (ENNReal.toReal_nonneg : 0 ≤ (q θ).toReal)]
        linarith
      exact (csInf_le hS_sym_bdd ⟨Wp, hWp_err, rfl⟩).trans (channelMutualInfo_map_le q W proj)
  refine ⟨heq1, heq1.trans ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdist (W : DiscreteChannel Θ Θ) : expectedDistortion q W (hammingDistortion Θ) =
      ∑ θ : Θ, (q θ).toReal * (1 - (W θ θ).toReal) := by
    rw [expectedDistortion_def]; refine Finset.sum_congr rfl fun θ _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
    have hpt (y : Θ) : hammingDistortion Θ θ y = 1 - if y = θ then 1 else 0 := by
      by_cases h : y = θ <;> [simp [h]; simp [h, Ne.symm h]]
    simp_rw [hpt, mul_sub, mul_one, Finset.sum_sub_distrib, (W θ).sum_toReal_eq_one, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq']; simp
  have hrd_ne : (rdFeasibleChannels q (hammingDistortion Θ) ε).Nonempty :=
    ⟨fun θ ↦ PMF.pure θ, (mem_rdFeasibleChannels_iff).mpr (by rw [hdist]; exact hW_id)⟩
  refine le_antisymm ?_ ?_
  · rw [le_div_iff₀ hlog2, rateDistortion_def]; refine le_csInf (hrd_ne.image _) ?_
    rintro _ ⟨W, hW_mem, rfl⟩
    rw [channelMutualInfoNat_eq_log_two_mul_channelMutualInfo, mul_comm (Real.log 2)]
    refine mul_le_mul_of_nonneg_right (csInf_le hS_sym_bdd ⟨W, ?_, rfl⟩) hlog2.le
    rwa [← hdist, ← mem_rdFeasibleChannels_iff]
  · refine le_csInf hS_sym_ne ?_; rintro _ ⟨W, hW_err, rfl⟩
    rw [div_le_iff₀ hlog2, mul_comm, ← channelMutualInfoNat_eq_log_two_mul_channelMutualInfo]
    exact rateDistortion_le_of_mem_rdFeasibleChannels
      ((mem_rdFeasibleChannels_iff).mpr (by rwa [hdist]))

end RandomBudgetAndErokhin

end Papers.arxiv_2610_12211

end
