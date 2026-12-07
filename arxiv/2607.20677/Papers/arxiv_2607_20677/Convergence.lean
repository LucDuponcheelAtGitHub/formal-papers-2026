module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Russell Luke, Titus Pinta, Qinyu Yan,
   "First-Order Analysis of Optimization in Uniformly Convex Metric Spaces: Directional
   Subderivatives and Basic Descent", arXiv:2607.20677 (v1), https://arxiv.org/abs/2607.20677.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20677.SteepnessPL

/-!
# Generic Convergence Analysis of the Basic Descent Method

Basic Descent (BD) sequence invariants and Lemma 3.2 from Section 3.1
of `arXiv:2607.20677v1` (*First-Order Analysis of Optimization in Uniformly Convex Metric Spaces:
Directional Subderivatives and Basic Descent* by D. Russell Luke, Titus Pinta, and Qinyu Yan),
formalized under standard Lean axioms inside `namespace Papers.arxiv_2607_20677`.

(Counterexamples to unrefined `Tendsto` and unbounded-step variants of Lemma 3.2 live in
`Papers/arxiv_2607_20677/ConvergenceCounterexamples.lean`; smooth/PŁ/strongly-convex convergence
results for Theorems 1.1 and 3.6 live in `Papers/arxiv_2607_20677/SmoothDescent.lean`, and those for
Theorems 1.2, 3.12, 3.13 and Corollaries 3.14, 3.15 live in
`Papers/arxiv_2607_20677/LinearConvergence.lean`.)

## Main declarations

- **BD invariants**: `IsBDSequenceOn.eq_of_ge`, `IsBDSequenceOn.convergesFinitelyOn_of_empty`,
  `IsBDSequenceOn.mem_of_isGeodesicallyConvex`, `isBDSequenceOn_not_convergesFinitely_iff`,
  `IsBDSequenceOn.dist_succ_eq`.
- **Lemma 3.2**: `lemma32_proto_descent_on`, `lemma32_proto_descent`,
  `lemma32_limsup_dirSubderiv_eq_zero_of_bdd`.

## Source correspondence

In `LukPinYan_arxiv.tex` (`arXiv:2607.20677v1`):
- Algorithm 1 (lines 131–139, 450–453): `IsBDSequenceOn.eq_of_ge`,
  `IsBDSequenceOn.convergesFinitelyOn_of_empty`, `IsBDSequenceOn.mem_of_isGeodesicallyConvex`,
  `isBDSequenceOn_not_convergesFinitely_iff`, `IsBDSequenceOn.dist_succ_eq`.
- Assumption 3.1 & Lemma 3.2 (lines 455–515):
  `lemma32_proto_descent_on`, `lemma32_proto_descent`,
  `lemma32_limsup_dirSubderiv_eq_zero_of_bdd`.

## Formalization notes

In Lemma 3.2, square-summability and non-summability of step lengths yield `limsup D⁻ = 0`
(`lemma32_proto_descent`), not `Tendsto D⁻ 0`, and `limsup d⁻ = 0` additionally requires bounded
step endpoints `dist (x k) (y k) ≤ R` (`lemma32_limsup_dirSubderiv_eq_zero_of_bdd`). Compiling
Euclidean counterexamples verifying both refinements live in
`Papers/arxiv_2607_20677/ConvergenceCounterexamples.lean` and are documented under
`## Formalization Notes` in `Papers/arxiv_2607_20677/README.md`.
-/

public section

namespace Papers.arxiv_2607_20677

open Filter Metric Set
open scoped Topology ENNReal

/-! ### 0. Local Helpers for Extended Reals and Limsup Estimates -/

section Helpers

private lemma exists_coe_of_mem_effDom {X : Type*} {f : X → WithTop ℝ} {x : X}
    (hx : x ∈ effDom f) : ∃ r : ℝ, f x = (r : WithTop ℝ) :=
  (WithTop.ne_top_iff_exists.1 (lt_top_iff_ne_top.1 (mem_effDom_iff.1 hx))).imp fun _ h ↦ h.symm

private lemma limsup_eq_zero_of_nonpos_of_frequently {u : ℕ → EReal}
    (hle : ∀ k : ℕ, u k ≤ 0) (hfreq : ∀ ε > (0 : ℝ), ∃ᶠ k in atTop, ((-ε : ℝ) : EReal) < u k) :
    limsup u atTop = 0 := by
  refine le_antisymm (Filter.limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall hle)) ?_
  rw [le_limsup_iff]
  intro b hb
  rcases eq_or_ne b ⊥ with rfl | _
  · exact (hfreq 1 one_pos).mono fun _ hk ↦ (EReal.bot_lt_coe (-1)).trans hk
  · obtain ⟨r, hbr, hr0⟩ := EReal.exists_between_coe_real hb
    exact (hfreq (-r) (neg_pos.2 (EReal.coe_lt_coe_iff.1 (by simpa using hr0)))).mono
      fun _ hk ↦ hbr.trans (by simpa using hk)

private lemma frequently_of_limsup_eq_zero {u : ℕ → EReal} (hsup : limsup u atTop = 0) :
    ∀ ε > (0 : ℝ), ∃ᶠ k in atTop, ((-ε : ℝ) : EReal) < u k := by
  intro ε hε
  refine Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) ?_
  rw [hsup, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
  linarith

private lemma limsup_dirSubderiv_eq_zero_of_bdd_aux {G : Type*} [MetricSpace G]
    [IsUniquelyGeodesicSpace G] {f : G → WithTop ℝ} {x y : ℕ → G}
    (hneg : ∀ k : ℕ, normDirSubderiv f (x k) (CenteredGeodesic.ofEndpoint (x k) (y k)) < 0)
    (hsup : limsup (fun k ↦ normDirSubderiv f (x k) (CenteredGeodesic.ofEndpoint (x k) (y k)))
      atTop = 0)
    (hbdd : ∃ R : ℝ, ∀ k : ℕ, dist (x k) (y k) ≤ R) :
    limsup (fun k ↦ dirSubderiv f (x k) (CenteredGeodesic.ofEndpoint (x k) (y k))) atTop = 0 := by
  obtain ⟨R, hR⟩ := hbdd
  have hdist_pos (k : ℕ) : 0 < dist (x k) (y k) := by
    refine lt_of_le_of_ne dist_nonneg fun heq ↦ ?_
    have hxy : x k = y k := dist_eq_zero.1 heq.symm
    have h0 := hneg k
    rw [hxy, normDirSubderiv_def, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
      CenteredGeodesic.endpoint_ofEndpoint, dist_self, EReal.coe_zero, EReal.div_zero] at h0
    exact (lt_irrefl (0 : EReal)) h0
  have hd_nonpos (k : ℕ) : dirSubderiv f (x k) (CenteredGeodesic.ofEndpoint (x k) (y k)) ≤ 0 := by
    have h0 := hneg k
    rw [normDirSubderiv_def, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
      CenteredGeodesic.endpoint_ofEndpoint] at h0
    by_contra! hpos
    have hle : (0 : EReal) ≤
        dirSubderiv f (x k) (CenteredGeodesic.ofEndpoint (x k) (y k)) /
          (dist (x k) (y k) : EReal) :=
      EReal.div_nonneg hpos.le (EReal.coe_nonneg.2 dist_nonneg)
    exact (not_le_of_gt h0) hle
  refine limsup_eq_zero_of_nonpos_of_frequently hd_nonpos fun ε hε ↦ ?_
  set R' : ℝ := max R 1
  have hR' : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hfreq := frequently_of_limsup_eq_zero hsup (ε / R') (div_pos hε hR')
  refine hfreq.mono fun k hk ↦ ?_
  rw [normDirSubderiv_def, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
    CenteredGeodesic.endpoint_ofEndpoint] at hk
  have hdk_pos : 0 < dist (x k) (y k) := hdist_pos k
  have hdk_le : dist (x k) (y k) ≤ R' := (hR k).trans (le_max_left R 1)
  generalize dirSubderiv f (x k) (CenteredGeodesic.ofEndpoint (x k) (y k)) = d at hk ⊢
  induction d using EReal.rec with
  | bot =>
    rw [EReal.bot_div_of_pos_ne_top (EReal.coe_pos.2 hdk_pos) (EReal.coe_ne_top _)] at hk
    exact absurd hk (not_lt_of_ge bot_le)
  | coe r =>
    rw [← EReal.coe_div, EReal.coe_lt_coe_iff] at hk
    rw [EReal.coe_lt_coe_iff]
    have h1 : -(ε / R') * dist (x k) (y k) < r := (lt_div_iff₀ hdk_pos).1 hk
    have h2 : -ε ≤ -(ε / R') * dist (x k) (y k) := by
      have hmul : (ε / R') * dist (x k) (y k) ≤ (ε / R') * R' :=
        mul_le_mul_of_nonneg_left hdk_le (div_pos hε hR').le
      rw [div_mul_cancel₀ ε hR'.ne'] at hmul
      linarith
    linarith
  | top => exact EReal.coe_lt_top (-ε)

end Helpers

/-! ### 1. Basic Descent Sequence Invariants and Finite Convergence Equivalence -/

section BasicDescentInvariants

variable {G : Type*} [MetricSpace G] [IsUniquelyGeodesicSpace G]

/-- Once `descentSetOn U f (x K) = ∅`, a Basic Descent sequence remains constant at `x K`. -/
theorem IsBDSequenceOn.eq_of_ge {U : Set G} {f : G → WithTop ℝ} {x y : ℕ → G} {lam : ℕ → ℝ}
    (hbd : IsBDSequenceOn U f x y lam) {K : ℕ} (hK : descentSetOn U f (x K) = ∅)
    {k : ℕ} (hk : K ≤ k) : x k = x K := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => rfl
  | succ m ih =>
    have hm : K ≤ K + m := Nat.le_add_right K m
    have hcur := ih hm
    have h_empty : descentSetOn U f (x (K + m)) = ∅ := hcur ▸ hK
    rcases isBDSequenceOn_iff.1 hbd (K + m) with ⟨hy, _, _⟩ | ⟨_, hnext⟩
    · rw [h_empty] at hy; exact absurd hy (notMem_empty _)
    · rw [← add_assoc, hnext, hcur]

/-- Once `descentSetOn U f (x K) = ∅` with `x K ∈ U`, the BD sequence converges finitely in `U`
to `x K`. -/
theorem IsBDSequenceOn.convergesFinitelyOn_of_empty {U : Set G} {f : G → WithTop ℝ}
    {x y : ℕ → G} {lam : ℕ → ℝ} (hbd : IsBDSequenceOn U f x y lam) {K : ℕ} (hxK : x K ∈ U)
    (hK : descentSetOn U f (x K) = ∅) :
    ConvergesFinitelyOn U x (x K) :=
  convergesFinitelyOn_iff.2 ⟨hxK, K, fun _ hk ↦ hbd.eq_of_ge hK hk⟩

/-- On a geodesically convex set `U`, every iterate of a Basic Descent sequence starting at
`x 0 ∈ U` remains in `U`. -/
theorem IsBDSequenceOn.mem_of_isGeodesicallyConvex {U : Set G} {f : G → WithTop ℝ}
    {x y : ℕ → G} {lam : ℕ → ℝ} (hU : IsGeodesicallyConvex U)
    (hbd : IsBDSequenceOn U f x y lam) (hx0 : x 0 ∈ U) (k : ℕ) : x k ∈ U := by
  induction k with
  | zero => exact hx0
  | succ k ih =>
    rcases isBDSequenceOn_iff.1 hbd k with ⟨hy, hlam, hnext⟩ | ⟨_, hnext⟩
    · rw [hnext]
      exact (isGeodesicallyConvex_iff_uniqueGeodesic.1 hU) (x k) ih (y k)
        (mem_descentSetOn_iff.1 hy).1 (lam k) ⟨hlam.1.le, hlam.2⟩
    · rw [hnext]; exact ih

private lemma uniqueGeodesic_ne_left_of_mem_Ioc_local {U_G : Type*} [MetricSpace U_G]
    [IsUniquelyGeodesicSpace U_G] {x y : U_G} (hxy : x ≠ y) {lam : ℝ}
    (hlam : lam ∈ Ioc (0 : ℝ) 1) : uniqueGeodesic x y lam ≠ x := fun heq ↦ by
  have hd := dist_left_uniqueGeodesic x y ⟨hlam.1.le, hlam.2⟩
  rw [heq, dist_self] at hd
  exact hxy (dist_eq_zero.1 ((mul_eq_zero.1 hd.symm).resolve_left hlam.1.ne'))

/-- A Basic Descent sequence fails to converge finitely if and only if every step `k` is an
active descent update. -/
theorem isBDSequenceOn_not_convergesFinitely_iff {U : Set G} {f : G → WithTop ℝ}
    {x y : ℕ → G} {lam : ℕ → ℝ} (hbd : IsBDSequenceOn U f x y lam) :
    (¬ ∃ xBar : G, ConvergesFinitely x xBar) ↔
      ∀ k : ℕ, y k ∈ descentSetOn U f (x k) ∧ lam k ∈ Ioc (0 : ℝ) 1 ∧
        x (k + 1) = uniqueGeodesic (x k) (y k) (lam k) ∧ (descentSetOn U f (x k)).Nonempty := by
  refine ⟨fun hnot k ↦ ?_, fun hall ⟨xBar, hconv⟩ ↦ ?_⟩
  · rcases isBDSequenceOn_iff.1 hbd k with ⟨hy, hlam, hnext⟩ | ⟨h_empty, _⟩
    · exact ⟨hy, hlam, hnext, ⟨y k, hy⟩⟩
    · exact absurd ⟨x k, convergesFinitely_iff.2 ⟨k, fun _ hk ↦ hbd.eq_of_ge h_empty hk⟩⟩ hnot
  · obtain ⟨K, hK⟩ := convergesFinitely_iff.1 hconv
    obtain ⟨hy, hlam, hnext, _⟩ := hall K
    have hne : x (K + 1) ≠ x K := by
      rw [hnext]
      exact uniqueGeodesic_ne_left_of_mem_Ioc_local (mem_descentSetOn_iff.1 hy).2.1.symm hlam
    exact hne ((hK (K + 1) (Nat.le_succ K)).trans (hK K le_rfl).symm)

/-- On every active step of a Basic Descent sequence, `dist (x (k + 1)) (x k) = lam k *
dist (x k) (y k)`. -/
theorem IsBDSequenceOn.dist_succ_eq {U : Set G} {f : G → WithTop ℝ} {x y : ℕ → G} {lam : ℕ → ℝ}
    (hbd : IsBDSequenceOn U f x y lam) {k : ℕ} (hk : (descentSetOn U f (x k)).Nonempty) :
    dist (x (k + 1)) (x k) = lam k * dist (x k) (y k) := by
  rcases isBDSequenceOn_iff.1 hbd k with ⟨_, hlam, hnext⟩ | ⟨h_empty, _⟩
  · rw [hnext, dist_comm, dist_left_uniqueGeodesic (x k) (y k) ⟨hlam.1.le, hlam.2⟩]
  · obtain ⟨w, hw⟩ := hk; rw [h_empty] at hw; exact absurd hw (notMem_empty w)

end BasicDescentInvariants

/-! ### 2. Lemma 3.2: Generic Convergence of the BD Method -/

section Lemma32

variable {G : Type*} [MetricSpace G] [IsUniquelyGeodesicSpace G]

private lemma dirSubderiv_nonneg_of_not_mem_descentSetOn {U : Set G} {f : G → WithTop ℝ}
    {xBar z : G} (hnot : z ∉ descentSetOn U f xBar) (hzU : z ∈ U) (hzx : z ≠ xBar) :
    0 ≤ dirSubderiv f xBar (CenteredGeodesic.ofEndpoint xBar z) := by
  have hnorm : 0 ≤ normDirSubderiv f xBar (CenteredGeodesic.ofEndpoint xBar z) :=
    not_lt.1 fun hlt ↦ hnot (mem_descentSetOn_iff.2 ⟨hzU, hzx, hlt⟩)
  rw [normDirSubderiv_def, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
    CenteredGeodesic.endpoint_ofEndpoint] at hnorm
  have hd_pos : 0 < dist xBar z := dist_pos.2 hzx.symm
  by_contra! hneg
  have hdiv :
      dirSubderiv f xBar (CenteredGeodesic.ofEndpoint xBar z) / (dist xBar z : EReal) < 0 := by
    generalize dirSubderiv f xBar (CenteredGeodesic.ofEndpoint xBar z) = d at hneg ⊢
    induction d using EReal.rec with
    | bot =>
      rw [EReal.bot_div_of_pos_ne_top (EReal.coe_pos.2 hd_pos) (EReal.coe_ne_top _)]
      exact EReal.bot_lt_coe 0
    | coe r =>
      rw [← EReal.coe_div, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
      exact div_neg_of_neg_of_pos (EReal.coe_lt_coe_iff.1 hneg) hd_pos
    | top => exact absurd hneg (not_lt_of_ge le_top)
  exact (not_le_of_gt hdiv) hnorm

private lemma dirSubderiv_nonneg_of_descentSetOn_empty_of_nhds {U : Set G} {f : G → WithTop ℝ}
    {xBar : G} (hxBar : xBar ∈ effDom f) (h_empty : descentSetOn U f xBar = ∅) (hU : U ∈ 𝓝 xBar)
    {y' : G} (hy' : y' ∈ U) :
    0 ≤ dirSubderiv f xBar (CenteredGeodesic.ofEndpoint xBar y') := by
  have hnonneg_mem {z : G} (hzU : z ∈ U) (hzx : z ≠ xBar) :
      0 ≤ dirSubderiv f xBar (CenteredGeodesic.ofEndpoint xBar z) :=
    dirSubderiv_nonneg_of_not_mem_descentSetOn (by rw [h_empty]; exact notMem_empty z) hzU hzx
  rcases ne_or_eq y' xBar with hne | rfl
  · exact hnonneg_mem hy' hne
  · rw [show CenteredGeodesic.ofEndpoint y' y' = CenteredGeodesic.trivial y' by ext; simp,
      dirSubderiv_def, liminf_eq]
    refine le_sSup ?_
    rw [mem_ofPred]
    have hcont : Continuous (fun η : CenteredGeodesic G y' ↦ η.endpoint) :=
      (CenteredGeodesic.endpointIsometryEquiv y').continuous.congr
        (CenteredGeodesic.endpointIsometryEquiv_apply)
    have h0 : (fun η : CenteredGeodesic G y' ↦ η.endpoint) (CenteredGeodesic.trivial y') = y' := by
      simp
    have htend : Tendsto (fun η : CenteredGeodesic G y' ↦ η.endpoint)
        (𝓝 (CenteredGeodesic.trivial y')) (𝓝 y') := by
      simpa only [h0] using (hcont.continuousAt (x := CenteredGeodesic.trivial y')).tendsto
    refine (htend.eventually hU).mono fun η hηU ↦ ?_
    rcases eq_or_ne η (CenteredGeodesic.trivial y') with rfl | hη_ne
    · rw [geodesicSubslope_def, liminf_eq]
      refine le_sSup ?_
      rw [mem_ofPred]
      obtain ⟨r, hr⟩ := exists_coe_of_mem_effDom hxBar
      refine Filter.eventually_of_mem (Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)) fun t ht ↦ ?_
      rw [diffQuotient_apply, CenteredGeodesic.trivial_apply y' ⟨ht.1.le, ht.2.le⟩, hr,
        WithTop.toEReal_coe, ← EReal.coe_sub, sub_self, EReal.coe_zero, EReal.zero_div]
    · have hend : η.endpoint ≠ y' := fun heq ↦
        hη_ne (CenteredGeodesic.ext (heq.trans (CenteredGeodesic.endpoint_trivial y').symm))
      have hη_eq : CenteredGeodesic.ofEndpoint y' η.endpoint = η :=
        CenteredGeodesic.ext (CenteredGeodesic.endpoint_ofEndpoint y' η.endpoint)
      exact ((hnonneg_mem hηU hend).trans_eq (by rw [hη_eq])).trans
        (dirSubderiv_le_geodesicSubslope f y' η)

/-- Generalized **Lemma 3.2** for constrained Basic Descent
sequences `IsBDSequenceOn U f x y lam`. -/
theorem lemma32_proto_descent_on {U : Set G} {f : G → WithTop ℝ} {x y : ℕ → G} {lam : ℕ → ℝ}
    (hx0 : x 0 ∈ effDom f) (hbd : IsBDSequenceOn U f x y lam)
    (hbdd : ∃ fStar : ℝ, ∀ k : ℕ, (fStar : WithTop ℝ) ≤ f (x k))
    (hsteps : (¬ ∃ xBar : G, ConvergesFinitely x xBar) →
      Summable (fun k ↦ (lam k * dist (x k) (y k)) ^ 2) ∧
        ¬ Summable (fun k ↦ lam k * dist (x k) (y k)))
    (hdec : ∀ k : ℕ, (descentSetOn U f (x k)).Nonempty → f (x (k + 1)) < f (x k))
    (hsuff : ∃ M > (0 : ℝ), ∃ σ ∈ Ioc (0 : ℝ) 1,
      ∀ k : ℕ, (descentSetOn U f (x k)).Nonempty →
        (f (x (k + 1))).toEReal ≤ (f (x k)).toEReal +
          ((lam k * σ : ℝ) : EReal) *
            dirSubderiv f (x k) (CenteredGeodesic.ofEndpoint (x k) (y k)) +
          ((lam k ^ 2 * M * dist (x k) (y k) ^ 2 : ℝ) : EReal)) :
    Tendsto (fun k ↦ dist (x (k + 1)) (x k)) atTop (𝓝 0) ∧
      ((∃ xBar : G, ConvergesFinitely x xBar ∧ xBar ∈ effDom f ∧ descentSetOn U f xBar = ∅ ∧
          ∀ y' ∈ U, y' ≠ xBar → 0 ≤ dirSubderiv f xBar (CenteredGeodesic.ofEndpoint xBar y')) ∨
        (limsup (fun k ↦ normDirSubderiv f (x k) (CenteredGeodesic.ofEndpoint (x k) (y k)))
            atTop = 0 ∧
          ∀ k : ℕ, normDirSubderiv f (x k) (CenteredGeodesic.ofEndpoint (x k) (y k)) < 0)) := by
  have hx_dom (k : ℕ) : x k ∈ effDom f := by
    induction k with
    | zero => exact hx0
    | succ k ih =>
      rcases isBDSequenceOn_iff.1 hbd k with ⟨hy, _, _⟩ | ⟨_, hnext⟩
      · rw [mem_effDom_iff] at ih ⊢; exact (hdec k ⟨y k, hy⟩).trans ih
      · rwa [hnext]
  by_cases hfin : ∃ xBar : G, ConvergesFinitely x xBar
  · obtain ⟨xBar, hconv⟩ := hfin
    obtain ⟨K, hK⟩ := convergesFinitely_iff.1 hconv
    have hdist_tend : Tendsto (fun k ↦ dist (x (k + 1)) (x k)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop K] with k hk
      rw [hK (k + 1) (hk.trans (Nat.le_succ k)), hK k hk, dist_self]
    have hxBar_eq : xBar = x K := (hK K le_rfl).symm
    have h_empty : descentSetOn U f xBar = ∅ := by
      by_contra hne
      rcases isBDSequenceOn_iff.1 hbd K with ⟨hy, hlam, hnext⟩ | ⟨h_emp, _⟩
      · have hneq : x (K + 1) ≠ x K := by
          rw [hnext]
          exact uniqueGeodesic_ne_left_of_mem_Ioc_local (mem_descentSetOn_iff.1 hy).2.1.symm hlam
        exact hneq ((hK (K + 1) (Nat.le_succ K)).trans (hK K le_rfl).symm)
      · rw [← hxBar_eq] at h_emp; exact hne h_emp
    refine ⟨hdist_tend, Or.inl ⟨xBar, convergesFinitely_iff.2 ⟨K, hK⟩,
      hxBar_eq ▸ hx_dom K, h_empty, fun y' hy' hne ↦ dirSubderiv_nonneg_of_not_mem_descentSetOn
        (by rw [h_empty]; exact notMem_empty y') hy' hne⟩⟩
  · obtain ⟨hsq_sum, hnot_sum⟩ := hsteps hfin
    have hall := (isBDSequenceOn_not_convergesFinitely_iff hbd).1 hfin
    have hdist_tend : Tendsto (fun k ↦ dist (x (k + 1)) (x k)) atTop (𝓝 0) := by
      have hsq_tend : Tendsto (fun k ↦ (lam k * dist (x k) (y k)) ^ 2) atTop (𝓝 0) :=
        hsq_sum.tendsto_atTop_zero
      have hsqrt : Tendsto (fun k ↦ Real.sqrt ((lam k * dist (x k) (y k)) ^ 2)) atTop (𝓝 0) :=
        (Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tend).trans_eq (by simp)
      refine hsqrt.congr fun k ↦ ?_
      obtain ⟨_, hlam, _, hne⟩ := hall k
      rw [hbd.dist_succ_eq hne, Real.sqrt_sq (mul_nonneg hlam.1.le dist_nonneg)]
    obtain ⟨fStar, hfStar⟩ := hbdd
    obtain ⟨M, hM, σ, hσ, hsuff_k⟩ := hsuff
    let φ : ℕ → ℝ := fun k ↦ Classical.choose (exists_coe_of_mem_effDom (hx_dom k))
    have hφ_eq (k : ℕ) : f (x k) = (φ k : WithTop ℝ) :=
      Classical.choose_spec (exists_coe_of_mem_effDom (hx_dom k))
    have hφ_bdd (k : ℕ) : fStar ≤ φ k := by
      have h := hfStar k
      rwa [hφ_eq k, WithTop.coe_le_coe] at h
    have hs_ex (k : ℕ) : ∃ s : ℝ, s < 0 ∧
        dirSubderiv f (x k) (CenteredGeodesic.ofEndpoint (x k) (y k)) = (s : EReal) := by
      obtain ⟨hy, hlam, _, hne⟩ := hall k
      have hk := hsuff_k k hne
      rw [hφ_eq (k + 1), hφ_eq k, WithTop.toEReal_coe, WithTop.toEReal_coe] at hk
      have hnorm_lt := (mem_descentSetOn_iff.1 hy).2.2
      rw [normDirSubderiv_def, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
        CenteredGeodesic.endpoint_ofEndpoint] at hnorm_lt
      have hd_pos : 0 < dist (x k) (y k) := dist_pos.2 (mem_descentSetOn_iff.1 hy).2.1.symm
      generalize dirSubderiv f (x k) (CenteredGeodesic.ofEndpoint (x k) (y k)) = d at hk hnorm_lt
      induction d using EReal.rec with
      | bot =>
        have hlσ : 0 < lam k * σ := mul_pos hlam.1 hσ.1
        rw [EReal.coe_mul_bot_of_pos hlσ, EReal.add_bot, EReal.bot_add] at hk
        exact absurd hk (not_le_of_gt (EReal.bot_lt_coe _))
      | coe r =>
        rw [← EReal.coe_div, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hnorm_lt
        exact ⟨r, (div_neg_iff.1 hnorm_lt).elim (fun h ↦ absurd hd_pos (not_lt_of_gt h.2))
          (fun h ↦ h.1), rfl⟩
      | top =>
        rw [EReal.top_div_of_pos_ne_top (EReal.coe_pos.2 hd_pos) (EReal.coe_ne_top _)] at hnorm_lt
        exact absurd hnorm_lt (not_lt_of_ge le_top)
    let sd : ℕ → ℝ := fun k ↦ Classical.choose (hs_ex k)
    have hsd_neg (k : ℕ) : sd k < 0 := (Classical.choose_spec (hs_ex k)).1
    have hsd_eq (k : ℕ) :
        dirSubderiv f (x k) (CenteredGeodesic.ofEndpoint (x k) (y k)) = (sd k : EReal) :=
      (Classical.choose_spec (hs_ex k)).2
    have hnorm_lt (k : ℕ) :
        normDirSubderiv f (x k) (CenteredGeodesic.ofEndpoint (x k) (y k)) < 0 :=
      (mem_descentSetOn_iff.1 (hall k).1).2.2
    have hineq (j : ℕ) :
        lam j * σ * (-sd j) ≤ (φ j - φ (j + 1)) + M * (lam j * dist (x j) (y j)) ^ 2 := by
      have hk := hsuff_k j (hall j).2.2.2
      rw [hφ_eq (j + 1), hφ_eq j, WithTop.toEReal_coe, WithTop.toEReal_coe, hsd_eq j,
        ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hk
      linarith [show (lam j * σ) * sd j = -(lam j * σ * (-sd j)) by ring,
        show lam j ^ 2 * M * dist (x j) (y j) ^ 2 = M * (lam j * dist (x j) (y j)) ^ 2 by ring]
    have hsum_range (n : ℕ) :
        ∑ j ∈ Finset.range n, lam j * (-sd j) ≤
          (φ 0 - fStar + M * ∑' j, (lam j * dist (x j) (y j)) ^ 2) / σ := by
      have hsum_ineq :
          ∑ j ∈ Finset.range n, lam j * σ * (-sd j) ≤
            ∑ j ∈ Finset.range n, (φ j - φ (j + 1)) +
              M * ∑ j ∈ Finset.range n, (lam j * dist (x j) (y j)) ^ 2 := by
        calc ∑ j ∈ Finset.range n, lam j * σ * (-sd j)
            ≤ ∑ j ∈ Finset.range n, ((φ j - φ (j + 1)) + M * (lam j * dist (x j) (y j)) ^ 2) :=
              Finset.sum_le_sum fun j _ ↦ hineq j
          _ = ∑ j ∈ Finset.range n, (φ j - φ (j + 1)) +
                M * ∑ j ∈ Finset.range n, (lam j * dist (x j) (y j)) ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.mul_sum]
      have htel : ∑ j ∈ Finset.range n, (φ j - φ (j + 1)) = φ 0 - φ n := by
        simpa [sub_eq_add_neg] using Finset.sum_range_sub' φ n
      have htsum : ∑ j ∈ Finset.range n, (lam j * dist (x j) (y j)) ^ 2 ≤
          ∑' j, (lam j * dist (x j) (y j)) ^ 2 :=
        hsq_sum.sum_le_tsum (Finset.range n) (fun _ _ ↦ sq_nonneg _)
      have hbound : σ * ∑ j ∈ Finset.range n, lam j * (-sd j) ≤
          φ 0 - fStar + M * ∑' j, (lam j * dist (x j) (y j)) ^ 2 := by
        calc σ * ∑ j ∈ Finset.range n, lam j * (-sd j)
            = ∑ j ∈ Finset.range n, lam j * σ * (-sd j) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ ≤ (φ 0 - φ n) + M * ∑ j ∈ Finset.range n, (lam j * dist (x j) (y j)) ^ 2 := by
              rwa [htel] at hsum_ineq
          _ ≤ φ 0 - fStar + M * ∑' j, (lam j * dist (x j) (y j)) ^ 2 := by
              linarith [hφ_bdd n, mul_le_mul_of_nonneg_left htsum hM.le]
      exact (le_div_iff₀' hσ.1).2 hbound
    have hsummable_prod : Summable (fun j ↦ lam j * (-sd j)) :=
      summable_of_sum_range_le
        (fun j ↦ mul_nonneg (hall j).2.1.1.le (neg_nonneg.2 (hsd_neg j).le)) hsum_range
    have hfreq : ∀ ε > (0 : ℝ), ∃ᶠ k in atTop,
        ((-ε : ℝ) : EReal) < normDirSubderiv f (x k) (CenteredGeodesic.ofEndpoint (x k) (y k)) := by
      intro ε hε
      by_contra hnot_freq
      rw [Filter.not_frequently] at hnot_freq
      obtain ⟨N, hN⟩ := eventually_atTop.1 hnot_freq
      have hcomp : ∀ k ≥ N, ε * (lam k * dist (x k) (y k)) ≤ lam k * (-sd k) := by
        intro k hk
        have hnk := not_lt.1 (hN k hk)
        have hd_pos : 0 < dist (x k) (y k) :=
          dist_pos.2 (mem_descentSetOn_iff.1 (hall k).1).2.1.symm
        rw [normDirSubderiv_def, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
          CenteredGeodesic.endpoint_ofEndpoint, hsd_eq k, ← EReal.coe_div,
          EReal.coe_le_coe_iff] at hnk
        have h1 : ε ≤ -sd k / dist (x k) (y k) := by
          rw [neg_div]; linarith
        have h2 : ε * dist (x k) (y k) ≤ -sd k := (le_div_iff₀ hd_pos).1 h1
        calc ε * (lam k * dist (x k) (y k))
            = lam k * (ε * dist (x k) (y k)) := by ring
          _ ≤ lam k * (-sd k) := mul_le_mul_of_nonneg_left h2 (hall k).2.1.1.le
      have hsum_tail : Summable (fun k ↦ ε * (lam (k + N) * dist (x (k + N)) (y (k + N)))) :=
        Summable.of_nonneg_of_le
          (fun k ↦ mul_nonneg hε.le (mul_nonneg (hall _).2.1.1.le dist_nonneg))
          (fun k ↦ hcomp (k + N) (Nat.le_add_left N k))
          ((summable_nat_add_iff N).2 hsummable_prod)
      have hsum_steps : Summable (fun k ↦ lam k * dist (x k) (y k)) := by
        rw [← summable_nat_add_iff N]
        exact (hsum_tail.div_const ε).congr fun k ↦ mul_div_cancel_left₀ _ hε.ne'
      exact hnot_sum hsum_steps
    exact ⟨hdist_tend, Or.inr ⟨limsup_eq_zero_of_nonpos_of_frequently
      (fun k ↦ (hnorm_lt k).le) hfreq, hnorm_lt⟩⟩

/-- **Lemma 3.2**: generic convergence of the unconstrained Basic
Descent method under Assumption 3.1. -/
theorem lemma32_proto_descent {f : G → WithTop ℝ} {x y : ℕ → G} {lam : ℕ → ℝ}
    (hx0 : x 0 ∈ effDom f) (hbd : IsBDSequence f x y lam)
    (hbdd : ∃ fStar : ℝ, ∀ z : G, (fStar : WithTop ℝ) ≤ f z)
    (hsteps : (¬ ∃ xBar : G, ConvergesFinitely x xBar) →
      Summable (fun k ↦ (lam k * dist (x k) (y k)) ^ 2) ∧
        ¬ Summable (fun k ↦ lam k * dist (x k) (y k)))
    (hdec : ∀ k : ℕ, (descentSet f (x k)).Nonempty → f (x (k + 1)) < f (x k))
    (hsuff : ∃ M > (0 : ℝ), ∃ σ ∈ Ioc (0 : ℝ) 1,
      ∀ k : ℕ, (descentSet f (x k)).Nonempty →
        (f (x (k + 1))).toEReal ≤ (f (x k)).toEReal +
          ((lam k * σ : ℝ) : EReal) *
            dirSubderiv f (x k) (CenteredGeodesic.ofEndpoint (x k) (y k)) +
          ((lam k ^ 2 * M * dist (x k) (y k) ^ 2 : ℝ) : EReal)) :
    Tendsto (fun k ↦ dist (x (k + 1)) (x k)) atTop (𝓝 0) ∧
      ((∃ xBar : G, xBar ∈ effDom f ∧ ConvergesFinitely x xBar ∧
          ∀ y' : G, 0 ≤ dirSubderiv f xBar (CenteredGeodesic.ofEndpoint xBar y')) ∨
        (limsup (fun k ↦ normDirSubderiv f (x k) (CenteredGeodesic.ofEndpoint (x k) (y k)))
            atTop = 0 ∧
          ∀ k : ℕ, normDirSubderiv f (x k) (CenteredGeodesic.ofEndpoint (x k) (y k)) < 0)) := by
  obtain ⟨fStar, hfStar⟩ := hbdd
  have hdec' : ∀ k : ℕ, (descentSetOn univ f (x k)).Nonempty → f (x (k + 1)) < f (x k) :=
    fun k hk ↦ hdec k (by simpa only [descentSet_def] using hk)
  have hsuff' : ∃ M > (0 : ℝ), ∃ σ ∈ Ioc (0 : ℝ) 1,
      ∀ k : ℕ, (descentSetOn univ f (x k)).Nonempty →
        (f (x (k + 1))).toEReal ≤ (f (x k)).toEReal +
          ((lam k * σ : ℝ) : EReal) *
            dirSubderiv f (x k) (CenteredGeodesic.ofEndpoint (x k) (y k)) +
          ((lam k ^ 2 * M * dist (x k) (y k) ^ 2 : ℝ) : EReal) := by
    obtain ⟨M, hM, σ, hσ, h⟩ := hsuff
    exact ⟨M, hM, σ, hσ, fun k hk ↦ h k (by simpa only [descentSet_def] using hk)⟩
  have hmain := lemma32_proto_descent_on hx0 (isBDSequence_iff.1 hbd)
    ⟨fStar, fun k ↦ hfStar (x k)⟩ hsteps hdec' hsuff'
  refine ⟨hmain.1, hmain.2.imp ?_ id⟩
  rintro ⟨xBar, hconv, hxBar_dom, h_empty, _⟩
  exact ⟨xBar, hxBar_dom, hconv, fun y' ↦
    dirSubderiv_nonneg_of_descentSetOn_empty_of_nhds hxBar_dom h_empty Filter.univ_mem
      (mem_univ y')⟩

/-- Bounded-step refinement of **Lemma 3.2**: if additionally `dist (x k) (y k) ≤ R` for all `k`,
then case `(ii)` also gives `limsup dirSubderiv = 0`. -/
theorem lemma32_limsup_dirSubderiv_eq_zero_of_bdd {f : G → WithTop ℝ} {x y : ℕ → G} {lam : ℕ → ℝ}
    (hx0 : x 0 ∈ effDom f) (hbd : IsBDSequence f x y lam)
    (hbdd : ∃ fStar : ℝ, ∀ z : G, (fStar : WithTop ℝ) ≤ f z)
    (hsteps : (¬ ∃ xBar : G, ConvergesFinitely x xBar) →
      Summable (fun k ↦ (lam k * dist (x k) (y k)) ^ 2) ∧
        ¬ Summable (fun k ↦ lam k * dist (x k) (y k)))
    (hdec : ∀ k : ℕ, (descentSet f (x k)).Nonempty → f (x (k + 1)) < f (x k))
    (hsuff : ∃ M > (0 : ℝ), ∃ σ ∈ Ioc (0 : ℝ) 1,
      ∀ k : ℕ, (descentSet f (x k)).Nonempty →
        (f (x (k + 1))).toEReal ≤ (f (x k)).toEReal +
          ((lam k * σ : ℝ) : EReal) *
            dirSubderiv f (x k) (CenteredGeodesic.ofEndpoint (x k) (y k)) +
          ((lam k ^ 2 * M * dist (x k) (y k) ^ 2 : ℝ) : EReal))
    (hbdd_step : ∃ R : ℝ, ∀ k : ℕ, dist (x k) (y k) ≤ R) :
    Tendsto (fun k ↦ dist (x (k + 1)) (x k)) atTop (𝓝 0) ∧
      ((∃ xBar : G, xBar ∈ effDom f ∧ ConvergesFinitely x xBar ∧
          ∀ y' : G, 0 ≤ dirSubderiv f xBar (CenteredGeodesic.ofEndpoint xBar y')) ∨
        (limsup (fun k ↦ dirSubderiv f (x k) (CenteredGeodesic.ofEndpoint (x k) (y k)))
            atTop = 0 ∧
          limsup (fun k ↦ normDirSubderiv f (x k) (CenteredGeodesic.ofEndpoint (x k) (y k)))
            atTop = 0 ∧
          ∀ k : ℕ, normDirSubderiv f (x k) (CenteredGeodesic.ofEndpoint (x k) (y k)) < 0)) := by
  have hmain := lemma32_proto_descent hx0 hbd hbdd hsteps hdec hsuff
  refine ⟨hmain.1, hmain.2.imp id fun ⟨hsup, hneg⟩ ↦ ?_⟩
  exact ⟨limsup_dirSubderiv_eq_zero_of_bdd_aux hneg hsup hbdd_step, hsup, hneg⟩

/-- Bounded-step refinement of **Lemma 3.2** on a subset `U`, adding `limsup dirSubderiv = 0` in
case `(ii)`. -/
theorem lemma32_limsup_dirSubderiv_eq_zero_on_of_bdd {U : Set G} {f : G → WithTop ℝ}
    {x y : ℕ → G} {lam : ℕ → ℝ}
    (hx0 : x 0 ∈ effDom f) (hbd : IsBDSequenceOn U f x y lam)
    (hbdd : ∃ fStar : ℝ, ∀ k : ℕ, (fStar : WithTop ℝ) ≤ f (x k))
    (hsteps : (¬ ∃ xBar : G, ConvergesFinitely x xBar) →
      Summable (fun k ↦ (lam k * dist (x k) (y k)) ^ 2) ∧
        ¬ Summable (fun k ↦ lam k * dist (x k) (y k)))
    (hdec : ∀ k : ℕ, (descentSetOn U f (x k)).Nonempty → f (x (k + 1)) < f (x k))
    (hsuff : ∃ M > (0 : ℝ), ∃ σ ∈ Ioc (0 : ℝ) 1,
      ∀ k : ℕ, (descentSetOn U f (x k)).Nonempty →
        (f (x (k + 1))).toEReal ≤ (f (x k)).toEReal +
          ((lam k * σ : ℝ) : EReal) *
            dirSubderiv f (x k) (CenteredGeodesic.ofEndpoint (x k) (y k)) +
          ((lam k ^ 2 * M * dist (x k) (y k) ^ 2 : ℝ) : EReal))
    (hbdd_step : ∃ R : ℝ, ∀ k : ℕ, dist (x k) (y k) ≤ R) :
    Tendsto (fun k ↦ dist (x (k + 1)) (x k)) atTop (𝓝 0) ∧
      ((∃ xBar : G, ConvergesFinitely x xBar ∧ xBar ∈ effDom f ∧ descentSetOn U f xBar = ∅ ∧
          ∀ y' ∈ U, y' ≠ xBar → 0 ≤ dirSubderiv f xBar (CenteredGeodesic.ofEndpoint xBar y')) ∨
        (limsup (fun k ↦ dirSubderiv f (x k) (CenteredGeodesic.ofEndpoint (x k) (y k)))
            atTop = 0 ∧
          limsup (fun k ↦ normDirSubderiv f (x k) (CenteredGeodesic.ofEndpoint (x k) (y k)))
            atTop = 0 ∧
          ∀ k : ℕ, normDirSubderiv f (x k) (CenteredGeodesic.ofEndpoint (x k) (y k)) < 0)) := by
  have hmain := lemma32_proto_descent_on hx0 hbd hbdd hsteps hdec hsuff
  refine ⟨hmain.1, hmain.2.imp id fun ⟨hsup, hneg⟩ ↦ ?_⟩
  exact ⟨limsup_dirSubderiv_eq_zero_of_bdd_aux hneg hsup hbdd_step, hsup, hneg⟩

end Lemma32

end Papers.arxiv_2607_20677
