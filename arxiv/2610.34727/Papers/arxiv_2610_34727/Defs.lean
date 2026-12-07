module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuma Byakuno, "An isometric embedding of
   the space of non-increasing sequences with non-negative terms into the Gromov-Hausdorff
   space", arXiv:2610.34727v1, https://arxiv.org/abs/2610.34727. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Metric.GromovHausdorffCloud.Cloud
public import PaperLib.Topology.MetricSpace.Correspondence
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.MetricSpace.GromovHausdorff

import Mathlib.Combinatorics.Hall.Finite

/-!
# Core Definitions and Preliminaries for `arXiv:2610.34727v1`

Defines the sequence subspace $\overline{\ell^\infty_+} \subset \ell^\infty(\mathbb{N}, \mathbb{R})$
of non-increasing sequences with non-negative terms, its finite-dimensional cones $\mathbb{R}^n_+$
and $\overline{\mathbb{R}^n_+}$, the pairing $\langle a, x \rangle = \sup_{k \in x} a_k$, the finite
power-set pseudometric and metric spaces $(\mathfrak{P}_n, d_a)$, and Section 2 preliminaries on
correspondences, rescalings in `GromovHausdorff.GHSpace`, and Theorem 2.1 (Hall's marriage theorem).

## Main declarations

- `Papers.arxiv_2610_34727.NonincreasingNonnegSeq`: subspace $\overline{\ell^\infty_+}$ of
  non-increasing non-negative sequences in $\ell^\infty(\mathbb{N}, \mathbb{R})$.
- `Papers.arxiv_2610_34727.PosDecreasingFin`, `Papers.arxiv_2610_34727.NonnegDecreasingFin`:
  finite-dimensional cones $\mathbb{R}^n_+$ and $\overline{\mathbb{R}^n_+}$.
- `Papers.arxiv_2610_34727.seqPairing`, `Papers.arxiv_2610_34727.finPairing`: sequence-subset
  pairings $\langle a, x \rangle$.
- `Papers.arxiv_2610_34727.PowPseudoSpace`, `Papers.arxiv_2610_34727.PowMetricSpace`:
  power-set pseudometric and metric spaces $(\mathfrak{P}_n, d_a)$.
- `Papers.arxiv_2610_34727.powGHFin`, `Papers.arxiv_2610_34727.powGHFinClosure`:
  maps $P_n : \mathbb{R}^n_+ \to \mathcal{M}$ and $P_n : \overline{\mathbb{R}^n_+} \to \mathcal{M}$.
- `Papers.arxiv_2610_34727.hall_bijective_of_card_eq`,
  `Papers.arxiv_2610_34727.hall_bijective_iff_of_card_eq`,
  `Papers.arxiv_2610_34727.not_hall_bijective_fin1_fin2`: Theorem 2.1 (Hall's marriage theorem)
  for correspondences between finite types of equal cardinality, together with the counterexample
  when $|X| \ne |Y|$.
- `Papers.arxiv_2610_34727.ghDist_scaledMetric`,
  `Papers.arxiv_2610_34727.ghDist_scaledMetric_self`: Gromov–Hausdorff rescaling identities.

## Source correspondence

- `ell2GHsp_20261026.tex`, Section 1 (lines 66–91, Theorem 1.1 setup), Section 2 (lines 93–168,
  Theorem 2.1 / Hall's marriage theorem), Section 3 (lines 171–206, pairing and
  $(\mathfrak{P}_n, d)$),
  Section 4 (lines 363–389, closure $\overline{\mathbb{R}^n_+}$).

## Formalization Notes

- In `ell2GHsp_20261026.tex`, Theorem 2.1 (Hall's marriage theorem, lines 153–165) omits the
  equal-cardinality hypothesis $|X| = |Y|$ needed for a bijection $\phi : X \to Y$ to exist
  (counterexample formalized in `not_hall_bijective_fin1_fin2`); `hall_bijective_of_card_eq` and
  `hall_bijective_iff_of_card_eq` repair this by adding `hcard : Fintype.card X = Fintype.card Y`.
-/

public section

open scoped ENNReal NNReal symmDiff

namespace Papers.arxiv_2610_34727

/-! ### Non-increasing non-negative sequences $\overline{\ell^\infty_+}$ -/

/-- The subset $\overline{\ell^\infty_+} \subset \ell^\infty(\mathbb{N}, \mathbb{R})$ consisting of
non-increasing sequences with non-negative terms. -/
def nonincreasingNonnegSet : Set (lp (fun _ : ℕ ↦ ℝ) ⊤) :=
  {a | Antitone (a : ℕ → ℝ) ∧ ∀ n : ℕ, 0 ≤ (a : ℕ → ℝ) n}

/-- Membership characterization of `nonincreasingNonnegSet`. -/
theorem mem_nonincreasingNonnegSet_iff {a : lp (fun _ : ℕ ↦ ℝ) ⊤} :
    a ∈ nonincreasingNonnegSet ↔ Antitone (a : ℕ → ℝ) ∧ ∀ n : ℕ, 0 ≤ (a : ℕ → ℝ) n :=
  Iff.rfl

/-- The metric subspace $\overline{\ell^\infty_+} \subset \ell^\infty(\mathbb{N}, \mathbb{R})$ of
non-increasing sequences with non-negative terms. -/
abbrev NonincreasingNonnegSeq : Type :=
  nonincreasingNonnegSet

/-- Extract the $n$-th coordinate of a sequence in $\overline{\ell^\infty_+}$. -/
def seqVal (a : NonincreasingNonnegSeq) (n : ℕ) : ℝ :=
  (a.1 : ℕ → ℝ) n

/-- Equational unfolding of `seqVal`. -/
theorem seqVal_def (a : NonincreasingNonnegSeq) (n : ℕ) :
    seqVal a n = (a.1 : ℕ → ℝ) n := by
  dsimp only [seqVal]

/-- Extensionality for `NonincreasingNonnegSeq` via coordinate equality. -/
@[ext]
theorem NonincreasingNonnegSeq.ext {a b : NonincreasingNonnegSeq}
    (h : ∀ n : ℕ, seqVal a n = seqVal b n) : a = b :=
  Subtype.ext (lp.ext (funext fun n ↦ h n))

/-- Every sequence in $\overline{\ell^\infty_+}$ is antitone (non-increasing). -/
theorem seqVal_antitone (a : NonincreasingNonnegSeq) : Antitone (seqVal a) := by
  have ha : Antitone (a.1 : ℕ → ℝ) ∧ ∀ n : ℕ, 0 ≤ (a.1 : ℕ → ℝ) n := a.2
  exact ha.1

/-- Every term of a sequence in $\overline{\ell^\infty_+}$ is non-negative. -/
@[simp]
theorem seqVal_nonneg (a : NonincreasingNonnegSeq) (n : ℕ) : 0 ≤ seqVal a n := by
  have ha : Antitone (a.1 : ℕ → ℝ) ∧ ∀ n : ℕ, 0 ≤ (a.1 : ℕ → ℝ) n := a.2
  exact ha.2 n

/-- Every term of $a \in \overline{\ell^\infty_+}$ is bounded above by $a_0$. -/
theorem seqVal_le_zero (a : NonincreasingNonnegSeq) (n : ℕ) : seqVal a n ≤ seqVal a 0 :=
  seqVal_antitone a (Nat.zero_le n)

/-- Distance on $\overline{\ell^\infty_+}$ is the supremum of coordinatewise differences. -/
theorem dist_nonincreasingNonnegSeq_eq_ciSup (a b : NonincreasingNonnegSeq) :
    dist a b = ⨆ n : ℕ, |seqVal a n - seqVal b n| := by
  rw [Subtype.dist_eq, dist_eq_norm, lp.norm_eq_ciSup]
  rfl

/-- Each coordinate difference $|a_n - b_n|$ is bounded by $\mathrm{dist}(a, b)$. -/
theorem abs_seqVal_sub_le_dist (a b : NonincreasingNonnegSeq) (n : ℕ) :
    |seqVal a n - seqVal b n| ≤ dist a b := by
  have hmem : Memℓp (a.1 - b.1) ⊤ := lp.memℓp (a.1 - b.1)
  have hbdd : BddAbove (Set.range fun k : ℕ ↦ ‖(a.1 - b.1) k‖) := hmem
  rw [dist_nonincreasingNonnegSeq_eq_ciSup]
  exact le_ciSup (f := fun k : ℕ ↦ |seqVal a k - seqVal b k|) hbdd n

/-- Construct an element of $\overline{\ell^\infty_+}$ from any antitone non-negative sequence
$a : \mathbb{N} \to \mathbb{R}$. -/
noncomputable def ofAntitoneNonneg (a : ℕ → ℝ) (hant : Antitone a) (hnonneg : ∀ n : ℕ, 0 ≤ a n) :
    NonincreasingNonnegSeq := by
  let a' : PreLp (fun _ : ℕ ↦ ℝ) := a
  have hmem : Memℓp a' ⊤ := by
    rw [memℓp_infty_iff]
    refine ⟨a 0, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg n)]
    exact hant (Nat.zero_le n)
  exact ⟨⟨a', hmem⟩, hant, hnonneg⟩

/-- Coordinate evaluation of `ofAntitoneNonneg`. -/
@[simp]
theorem seqVal_ofAntitoneNonneg (a : ℕ → ℝ) (hant : Antitone a) (hnonneg : ∀ n : ℕ, 0 ≤ a n)
    (n : ℕ) :
    seqVal (ofAntitoneNonneg a hant hnonneg) n = a n := by
  dsimp only [seqVal, ofAntitoneNonneg]

/-- Scale a sequence in $\overline{\ell^\infty_+}$ by $2$. -/
noncomputable def twoMulSeq (a : NonincreasingNonnegSeq) : NonincreasingNonnegSeq :=
  ofAntitoneNonneg (fun n ↦ 2 * seqVal a n)
    (fun _ _ h ↦ mul_le_mul_of_nonneg_left (seqVal_antitone a h) zero_le_two)
    (fun n ↦ mul_nonneg zero_le_two (seqVal_nonneg a n))

/-- Coordinate evaluation of `twoMulSeq`. -/
@[simp]
theorem seqVal_twoMulSeq (a : NonincreasingNonnegSeq) (n : ℕ) :
    seqVal (twoMulSeq a) n = 2 * seqVal a n := by
  dsimp only [twoMulSeq]
  exact seqVal_ofAntitoneNonneg _ _ _ n

/-- Doubling scales the $\ell^\infty$ distance on $\overline{\ell^\infty_+}$ by $2$. -/
theorem dist_twoMulSeq (a b : NonincreasingNonnegSeq) :
    dist (twoMulSeq a) (twoMulSeq b) = 2 * dist a b := by
  have hb : BddAbove (Set.range fun n : ℕ ↦ |seqVal a n - seqVal b n|) :=
    lp.memℓp (a.1 - b.1)
  rw [dist_nonincreasingNonnegSeq_eq_ciSup, dist_nonincreasingNonnegSeq_eq_ciSup]
  have hterm : (fun n : ℕ ↦ |seqVal (twoMulSeq a) n - seqVal (twoMulSeq b) n|) =
      fun n : ℕ ↦ 2 * |seqVal a n - seqVal b n| := by
    ext n
    simp only [seqVal_twoMulSeq]
    rw [← mul_sub, abs_mul, abs_of_nonneg zero_le_two]
  rw [hterm, Real.mul_iSup_of_nonneg zero_le_two]

/-! ### Finite-dimensional cones $\mathbb{R}^n_+$ and $\overline{\mathbb{R}^n_+}$ -/

/-- Predicate characterizing $\mathbb{R}^n_+ = \{(a_k)_{k \in [n]} \mid a_0 \ge \cdots \ge
a_{n-1} > 0\}$. -/
def IsPosDecreasingFin (n : ℕ) (a : Fin n → ℝ) : Prop :=
  Antitone a ∧ ∀ k : Fin n, 0 < a k

/-- Characterization of `IsPosDecreasingFin`. -/
theorem isPosDecreasingFin_iff {n : ℕ} {a : Fin n → ℝ} :
    IsPosDecreasingFin n a ↔ Antitone a ∧ ∀ k : Fin n, 0 < a k :=
  Iff.rfl

/-- Predicate characterizing $\overline{\mathbb{R}^n_+} = \{(a_k)_{k \in [n]} \mid a_0 \ge \cdots
\ge a_{n-1} \ge 0\}$. -/
def IsNonnegDecreasingFin (n : ℕ) (a : Fin n → ℝ) : Prop :=
  Antitone a ∧ ∀ k : Fin n, 0 ≤ a k

/-- Characterization of `IsNonnegDecreasingFin`. -/
theorem isNonnegDecreasingFin_iff {n : ℕ} {a : Fin n → ℝ} :
    IsNonnegDecreasingFin n a ↔ Antitone a ∧ ∀ k : Fin n, 0 ≤ a k :=
  Iff.rfl

/-- The subset $\mathbb{R}^n_+ \subset \mathbb{R}^n$ of non-increasing strictly positive tuples. -/
def posDecreasingFinSet (n : ℕ) : Set (Fin n → ℝ) :=
  {a | IsPosDecreasingFin n a}

/-- Membership characterization of `posDecreasingFinSet`. -/
@[simp]
theorem mem_posDecreasingFinSet_iff {n : ℕ} {a : Fin n → ℝ} :
    a ∈ posDecreasingFinSet n ↔ IsPosDecreasingFin n a :=
  Iff.rfl

/-- The subtype $\mathbb{R}^n_+$ equipped with the $\ell^\infty$ metric. -/
abbrev PosDecreasingFin (n : ℕ) : Type :=
  posDecreasingFinSet n

/-- The subset $\overline{\mathbb{R}^n_+} \subset \mathbb{R}^n$ of non-increasing non-negative
tuples. -/
def nonnegDecreasingFinSet (n : ℕ) : Set (Fin n → ℝ) :=
  {a | IsNonnegDecreasingFin n a}

/-- Membership characterization of `nonnegDecreasingFinSet`. -/
@[simp]
theorem mem_nonnegDecreasingFinSet_iff {n : ℕ} {a : Fin n → ℝ} :
    a ∈ nonnegDecreasingFinSet n ↔ IsNonnegDecreasingFin n a :=
  Iff.rfl

/-- The subtype $\overline{\mathbb{R}^n_+}$ equipped with the $\ell^\infty$ metric. -/
abbrev NonnegDecreasingFin (n : ℕ) : Type :=
  nonnegDecreasingFinSet n

/-- Every element of $\mathbb{R}^n_+$ is antitone. -/
theorem PosDecreasingFin.antitone {n : ℕ} (a : PosDecreasingFin n) : Antitone a.1 := by
  have ha : IsPosDecreasingFin n a.1 := a.2
  exact ha.1

/-- Every coordinate of an element of $\mathbb{R}^n_+$ is strictly positive. -/
theorem PosDecreasingFin.pos {n : ℕ} (a : PosDecreasingFin n) (k : Fin n) : 0 < a.1 k := by
  have ha : IsPosDecreasingFin n a.1 := a.2
  exact ha.2 k

/-- Every element of $\overline{\mathbb{R}^n_+}$ is antitone. -/
theorem NonnegDecreasingFin.antitone {n : ℕ} (a : NonnegDecreasingFin n) : Antitone a.1 := by
  have ha : IsNonnegDecreasingFin n a.1 := a.2
  exact ha.1

/-- Every coordinate of an element of $\overline{\mathbb{R}^n_+}$ is non-negative. -/
theorem NonnegDecreasingFin.nonneg {n : ℕ} (a : NonnegDecreasingFin n) (k : Fin n) : 0 ≤ a.1 k := by
  have ha : IsNonnegDecreasingFin n a.1 := a.2
  exact ha.2 k

/-- Inclusion $\mathbb{R}^n_+ \hookrightarrow \overline{\mathbb{R}^n_+}$. -/
def PosDecreasingFin.toNonneg {n : ℕ} (a : PosDecreasingFin n) : NonnegDecreasingFin n :=
  ⟨a.1, a.antitone, fun k ↦ (a.pos k).le⟩

/-- Coordinate evaluation of `PosDecreasingFin.toNonneg`. -/
@[simp]
theorem PosDecreasingFin.toNonneg_apply {n : ℕ} (a : PosDecreasingFin n) (k : Fin n) :
    a.toNonneg.1 k = a.1 k := by
  dsimp only [PosDecreasingFin.toNonneg]

/-- Distance on `NonnegDecreasingFin n` equals the supremum of coordinatewise differences. -/
theorem dist_nonnegDecreasingFin_eq_ciSup {n : ℕ} (a b : NonnegDecreasingFin n) :
    dist a b = ⨆ k : Fin n, |a.1 k - b.1 k| := by
  rw [Subtype.dist_eq]
  rcases isEmpty_or_nonempty (Fin n) with hempty | hne
  · simp [Subsingleton.elim a.1 b.1]
  · let _ : Nonempty (Fin n) := hne
    obtain ⟨k₀⟩ := hne
    have hnonneg : 0 ≤ ⨆ k : Fin n, |a.1 k - b.1 k| :=
      (abs_nonneg (a.1 k₀ - b.1 k₀)).trans
        (le_ciSup (f := fun k : Fin n ↦ |a.1 k - b.1 k|) (Set.toFinite _).bddAbove k₀)
    refine le_antisymm ?_ ?_
    · rw [dist_pi_le_iff hnonneg]
      intro k
      rw [Real.dist_eq]
      exact le_ciSup (f := fun k : Fin n ↦ |a.1 k - b.1 k|) (Set.toFinite _).bddAbove k
    · refine ciSup_le fun k ↦ ?_
      rw [← Real.dist_eq]
      exact dist_le_pi_dist a.1 b.1 k

/-- Truncate $a \in \overline{\ell^\infty_+}$ to its first $n$ coordinates in
$\overline{\mathbb{R}^n_+}$. -/
def truncateSeq (n : ℕ) (a : NonincreasingNonnegSeq) : NonnegDecreasingFin n :=
  ⟨fun k ↦ seqVal a k, fun _ _ h ↦ seqVal_antitone a h, fun k ↦ seqVal_nonneg a k⟩

/-- Coordinate evaluation of `truncateSeq`. -/
@[simp]
theorem truncateSeq_apply (n : ℕ) (a : NonincreasingNonnegSeq) (k : Fin n) :
    (truncateSeq n a).1 k = seqVal a k := by
  dsimp only [truncateSeq]

/-- Extend a finite tuple $a \in \overline{\mathbb{R}^n_+}$ by $0$ to $\overline{\ell^\infty_+}$. -/
noncomputable def extendZero (n : ℕ) (a : NonnegDecreasingFin n) : NonincreasingNonnegSeq :=
  ofAntitoneNonneg (fun k ↦ if hk : k < n then a.1 ⟨k, hk⟩ else 0)
    (fun i j hij ↦ by
      have ha : IsNonnegDecreasingFin n a.1 := a.2
      dsimp only
      split_ifs with hj hi hi
      · exact ha.1 hij
      · exact absurd (Nat.lt_of_le_of_lt hij hj) hi
      · exact ha.2 ⟨i, hi⟩
      · exact le_rfl)
    (fun k ↦ by
      have ha : IsNonnegDecreasingFin n a.1 := a.2
      split_ifs with hk
      · exact ha.2 ⟨k, hk⟩
      · exact le_rfl)

/-- Coordinate evaluation of `extendZero`. -/
@[simp]
theorem seqVal_extendZero (n : ℕ) (a : NonnegDecreasingFin n) (k : ℕ) :
    seqVal (extendZero n a) k = if hk : k < n then a.1 ⟨k, hk⟩ else 0 := by
  dsimp only [extendZero]
  exact seqVal_ofAntitoneNonneg _ _ _ k

/-- Extend a finite tuple $a \in \overline{\mathbb{R}^{n_0}_+}$ by $0$ to
$\overline{\mathbb{R}^{n_1}_+}$. -/
def extendZeroFin {n₀ : ℕ} (n₁ : ℕ) (a : NonnegDecreasingFin n₀) :
    NonnegDecreasingFin n₁ :=
  ⟨fun k ↦ if hk : (k : ℕ) < n₀ then a.1 ⟨k, hk⟩ else 0,
    fun i j hij ↦ by
      have ha : IsNonnegDecreasingFin n₀ a.1 := a.2
      dsimp only
      split_ifs with hj hi hi
      · exact ha.1 hij
      · exact absurd (Nat.lt_of_le_of_lt hij hj) hi
      · exact ha.2 ⟨i, hi⟩
      · exact le_rfl,
    fun k ↦ by
      have ha : IsNonnegDecreasingFin n₀ a.1 := a.2
      dsimp only
      split_ifs with hk
      · exact ha.2 ⟨k, hk⟩
      · exact le_rfl⟩

/-- Coordinate evaluation of `extendZeroFin`. -/
@[simp]
theorem extendZeroFin_apply {n₀ : ℕ} (n₁ : ℕ) (a : NonnegDecreasingFin n₀) (k : Fin n₁) :
    (extendZeroFin n₁ a).1 k = if hk : (k : ℕ) < n₀ then a.1 ⟨k, hk⟩ else 0 := by
  dsimp only [extendZeroFin]

/-- Lift $a \in \overline{\mathbb{R}^n_+}$ into $\mathbb{R}^n_+$ by adding $\varepsilon > 0$ to
every coordinate. -/
def liftPosFin {n : ℕ} (a : NonnegDecreasingFin n) (ε : ℝ) (hε : 0 < ε) : PosDecreasingFin n :=
  ⟨fun k ↦ a.1 k + ε,
    fun _ _ h ↦ add_le_add_left (a.2.1 h) ε,
    fun k ↦ add_pos_of_nonneg_of_pos (a.2.2 k) hε⟩

/-- Coordinate evaluation of `liftPosFin`. -/
@[simp]
theorem liftPosFin_apply {n : ℕ} (a : NonnegDecreasingFin n) (ε : ℝ) (hε : 0 < ε) (k : Fin n) :
    (liftPosFin a ε hε).1 k = a.1 k + ε := by
  dsimp only [liftPosFin]

/-! ### Sequence–subset pairings $\langle a, x \rangle$ -/

/-- Pairing $\langle a, x \rangle = \sup_{n \in x} a_n$ for $a \in \overline{\ell^\infty_+}$ and
$x \subseteq \mathbb{N}$, with $\langle a, \emptyset \rangle = 0$. -/
noncomputable def seqPairing (a : NonincreasingNonnegSeq) (x : Set ℕ) : ℝ :=
  sSup ((seqVal a) '' x)

/-- Equational unfolding of `seqPairing`. -/
theorem seqPairing_def (a : NonincreasingNonnegSeq) (x : Set ℕ) :
    seqPairing a x = sSup ((seqVal a) '' x) := by
  dsimp only [seqPairing]

/-- Pairing with the empty set is $0$. -/
@[simp]
theorem seqPairing_empty (a : NonincreasingNonnegSeq) : seqPairing a ∅ = 0 := by
  simp [seqPairing_def]

/-- For a non-empty subset $x \subseteq \mathbb{N}$, $\langle a, x \rangle = a_{\min x}$. -/
theorem seqPairing_nonempty (a : NonincreasingNonnegSeq) {x : Set ℕ} (hx : x.Nonempty) :
    seqPairing a x = seqVal a (sInf x) := by
  rw [seqPairing_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le (hx.image _) ?_
    rintro _ ⟨k, hk, rfl⟩
    exact seqVal_antitone a (Nat.sInf_le hk)
  · exact le_csSup ⟨seqVal a 0, by rintro _ ⟨k, _, rfl⟩; exact seqVal_le_zero a k⟩
      (Set.mem_image_of_mem _ (Nat.sInf_mem hx))

/-- Finite pairing $\langle a, x \rangle = \max_{k \in x} a_k$ for $a : \mathrm{Fin}\,n \to
\mathbb{R}$ and $x \subseteq [n]$, with $\langle a, \emptyset \rangle = 0$. -/
def finPairing {n : ℕ} (a : Fin n → ℝ) (x : Finset (Fin n)) : ℝ :=
  if hx : x.Nonempty then a (x.min' hx) else 0

/-- Pairing with the empty finset is $0$. -/
@[simp]
theorem finPairing_empty {n : ℕ} (a : Fin n → ℝ) : finPairing a ∅ = 0 := by
  dsimp only [finPairing]
  exact dite_eq_right Finset.not_nonempty_empty

/-- For a non-empty finset $x \subseteq [n]$, $\langle a, x \rangle = a_{\min x}$. -/
theorem finPairing_nonempty {n : ℕ} (a : Fin n → ℝ) {x : Finset (Fin n)} (hx : x.Nonempty) :
    finPairing a x = a (x.min' hx) := by
  dsimp only [finPairing]
  exact dite_eq_left hx

/-- Pairing with a singleton $\{k\}$ equals $a_k$. -/
@[simp]
theorem finPairing_singleton {n : ℕ} (a : Fin n → ℝ) (k : Fin n) : finPairing a {k} = a k := by
  simp [finPairing]

/-- For antitone $a$, $a_k \le \langle a, x \rangle$ whenever $k \in x$. -/
theorem le_finPairing_of_antitone {n : ℕ} {a : Fin n → ℝ} (ha : Antitone a)
    {x : Finset (Fin n)} {k : Fin n} (hk : k ∈ x) :
    a k ≤ finPairing a x := by
  have hx : x.Nonempty := ⟨k, hk⟩
  rw [finPairing_nonempty a hx]
  exact ha (Finset.min'_le x k hk)

/-- For antitone non-negative $a$, $\langle a, x \rangle \le c$ whenever $0 \le c$ and
$a_k \le c$ for all $k \in x$. -/
theorem finPairing_le_of_antitone {n : ℕ} {a : Fin n → ℝ}
    {x : Finset (Fin n)} {c : ℝ} (hc : 0 ≤ c) (h : ∀ k ∈ x, a k ≤ c) :
    finPairing a x ≤ c := by
  rcases x.eq_empty_or_nonempty with rfl | hx
  · simpa using hc
  · rw [finPairing_nonempty a hx]
    exact h _ (Finset.min'_mem x hx)

/-- `finPairing a x` is non-negative when $a$ is non-negative. -/
theorem finPairing_nonneg {n : ℕ} {a : Fin n → ℝ} (ha0 : ∀ k, 0 ≤ a k) (x : Finset (Fin n)) :
    0 ≤ finPairing a x := by
  rcases x.eq_empty_or_nonempty with rfl | hx
  · simp
  · rw [finPairing_nonempty a hx]
    exact ha0 _

/-- Monotonicity of `finPairing` with respect to subset inclusion. -/
theorem finPairing_mono_subset {n : ℕ} {a : Fin n → ℝ} (ha : Antitone a) (ha0 : ∀ k, 0 ≤ a k)
    {x y : Finset (Fin n)} (hxy : x ⊆ y) :
    finPairing a x ≤ finPairing a y :=
  finPairing_le_of_antitone (finPairing_nonneg ha0 y) fun _ hk ↦
    le_finPairing_of_antitone ha (hxy hk)

/-- Ultrametric triangle inequality $\langle a, x \triangle z \rangle \le
\max(\langle a, x \triangle y \rangle, \langle a, y \triangle z \rangle)$. -/
theorem finPairing_symmDiff_le_max {n : ℕ} {a : Fin n → ℝ} (ha : Antitone a) (ha0 : ∀ k, 0 ≤ a k)
    (x y z : Finset (Fin n)) :
    finPairing a (x ∆ z) ≤ max (finPairing a (x ∆ y)) (finPairing a (y ∆ z)) := by
  refine finPairing_le_of_antitone
    (le_max_of_le_left (finPairing_nonneg ha0 (x ∆ y))) fun k hk ↦ ?_
  have hunion : k ∈ (x ∆ y) ∪ (y ∆ z) := symmDiff_triangle x y z hk
  rcases Finset.mem_union.mp hunion with hxy | hyz
  · exact le_max_of_le_left (le_finPairing_of_antitone ha hxy)
  · exact le_max_of_le_right (le_finPairing_of_antitone ha hyz)

/-- Triangle inequality $\langle a, x \triangle z \rangle \le
\langle a, x \triangle y \rangle + \langle a, y \triangle z \rangle$. -/
theorem finPairing_symmDiff_triangle {n : ℕ} {a : Fin n → ℝ} (ha : Antitone a)
    (ha0 : ∀ k, 0 ≤ a k) (x y z : Finset (Fin n)) :
    finPairing a (x ∆ z) ≤ finPairing a (x ∆ y) + finPairing a (y ∆ z) := by
  have hmax := finPairing_symmDiff_le_max ha ha0 x y z
  rcases max_cases (finPairing a (x ∆ y)) (finPairing a (y ∆ z)) with ⟨h, _⟩ | ⟨h, _⟩
  · linarith [finPairing_nonneg ha0 (y ∆ z)]
  · linarith [finPairing_nonneg ha0 (x ∆ y)]

/-! ### Power-set pseudometric and metric spaces $(\mathfrak{P}_n, d_a)$ -/

/-- Type copy of $\mathfrak{P}_n = \mathcal{P}([n])$ carrying the pseudometric
$d_a(x, y) = \langle a, x \triangle y \rangle$ for $a \in \overline{\mathbb{R}^n_+}$. -/
@[ext]
structure PowPseudoSpace {n : ℕ} (a : NonnegDecreasingFin n) where
  /-- Underlying subset of $[n]$. -/
  val : Finset (Fin n)

namespace PowPseudoSpace

instance instNonempty {n : ℕ} (a : NonnegDecreasingFin n) : Nonempty (PowPseudoSpace a) :=
  ⟨⟨∅⟩⟩

instance instFinite {n : ℕ} (a : NonnegDecreasingFin n) : Finite (PowPseudoSpace a) :=
  Finite.of_injective PowPseudoSpace.val fun _ _ h ↦ PowPseudoSpace.ext h

instance instPseudoMetricSpace {n : ℕ} (a : NonnegDecreasingFin n) :
    PseudoMetricSpace (PowPseudoSpace a) where
  dist x y := finPairing a.1 (x.val ∆ y.val)
  dist_self x := by simp
  dist_comm x y := by simp [symmDiff_comm]
  dist_triangle x y z := by
    have ha : IsNonnegDecreasingFin n a.1 := a.2
    exact finPairing_symmDiff_triangle ha.1 ha.2 x.val y.val z.val

instance instCompactSpace {n : ℕ} (a : NonnegDecreasingFin n) : CompactSpace (PowPseudoSpace a) :=
  Finite.compactSpace

/-- Distance formula on `PowPseudoSpace a`. -/
@[simp]
theorem dist_eq {n : ℕ} {a : NonnegDecreasingFin n} (x y : PowPseudoSpace a) :
    dist x y = finPairing a.1 (x.val ∆ y.val) :=
  rfl

end PowPseudoSpace

/-- Type copy of $\mathfrak{P}_n = \mathcal{P}([n])$ carrying the metric
$d_a(x, y) = \langle a, x \triangle y \rangle$ for $a \in \mathbb{R}^n_+$. -/
@[ext]
structure PowMetricSpace {n : ℕ} (a : PosDecreasingFin n) where
  /-- Underlying subset of $[n]$. -/
  val : Finset (Fin n)

namespace PowMetricSpace

instance instNonempty {n : ℕ} (a : PosDecreasingFin n) : Nonempty (PowMetricSpace a) :=
  ⟨⟨∅⟩⟩

instance instFinite {n : ℕ} (a : PosDecreasingFin n) : Finite (PowMetricSpace a) :=
  Finite.of_injective PowMetricSpace.val fun _ _ h ↦ PowMetricSpace.ext h

instance instMetricSpace {n : ℕ} (a : PosDecreasingFin n) : MetricSpace (PowMetricSpace a) where
  dist x y := finPairing a.1 (x.val ∆ y.val)
  dist_self x := by simp
  dist_comm x y := by simp [symmDiff_comm]
  dist_triangle x y z := by
    have ha : IsPosDecreasingFin n a.1 := a.2
    exact finPairing_symmDiff_triangle ha.1 (fun k ↦ (ha.2 k).le) x.val y.val z.val
  eq_of_dist_eq_zero {x y} h := by
    have ha : IsPosDecreasingFin n a.1 := a.2
    by_contra hne
    have hval : x.val ≠ y.val := fun hv ↦ hne (PowMetricSpace.ext hv)
    have hsd : (x.val ∆ y.val).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (mt symmDiff_eq_bot.mp hval)
    have hpos : 0 < finPairing a.1 (x.val ∆ y.val) := by
      rw [finPairing_nonempty a.1 hsd]
      exact ha.2 _
    linarith

instance instCompactSpace {n : ℕ} (a : PosDecreasingFin n) : CompactSpace (PowMetricSpace a) :=
  Finite.compactSpace

/-- Distance formula on `PowMetricSpace a`. -/
@[simp]
theorem dist_eq {n : ℕ} {a : PosDecreasingFin n} (x y : PowMetricSpace a) :
    dist x y = finPairing a.1 (x.val ∆ y.val) :=
  rfl

end PowMetricSpace

/-- The point $P_n(a) \in \mathcal{M}$ in the Gromov–Hausdorff space for $a \in \mathbb{R}^n_+$. -/
noncomputable def powGHFin {n : ℕ} (a : PosDecreasingFin n) : GromovHausdorff.GHSpace :=
  GromovHausdorff.toGHSpace (PowMetricSpace a)

/-- Distance between `powGHFin a` and `powGHFin b` equals
`ghDist (PowMetricSpace a) (PowMetricSpace b)`. -/
theorem dist_powGHFin {n : ℕ} (a b : PosDecreasingFin n) :
    dist (powGHFin a) (powGHFin b) =
      GromovHausdorff.ghDist (PowMetricSpace a) (PowMetricSpace b) := by
  dsimp only [powGHFin]
  rfl

/-- The point $P_n(a) \in \mathcal{M}$ in the Gromov–Hausdorff space for
$a \in \overline{\mathbb{R}^n_+}$, defined via the metric quotient of `PowPseudoSpace a`. -/
noncomputable def powGHFinClosure {n : ℕ} (a : NonnegDecreasingFin n) : GromovHausdorff.GHSpace :=
  let _ : CompactSpace (SeparationQuotient (PowPseudoSpace a)) :=
    SeparationQuotient.surjective_mk.compactSpace SeparationQuotient.continuous_mk
  GromovHausdorff.toGHSpace (SeparationQuotient (PowPseudoSpace a))

/-- Distance between `powGHFin a` and `powGHFinClosure b` in `GromovHausdorff.GHSpace`. -/
theorem dist_powGHFin_powGHFinClosure {n : ℕ} (a : PosDecreasingFin n) (b : NonnegDecreasingFin n)
    [CompactSpace (SeparationQuotient (PowPseudoSpace b))] :
    dist (powGHFin a) (powGHFinClosure b) =
      GromovHausdorff.ghDist (PowMetricSpace a) (SeparationQuotient (PowPseudoSpace b)) := by
  dsimp only [powGHFin, powGHFinClosure]
  congr

/-- Distance between `powGHFinClosure a` and `powGHFinClosure b` in `GromovHausdorff.GHSpace`. -/
theorem dist_powGHFinClosure {n₀ n₁ : ℕ} (a : NonnegDecreasingFin n₀) (b : NonnegDecreasingFin n₁)
    [CompactSpace (SeparationQuotient (PowPseudoSpace a))]
    [CompactSpace (SeparationQuotient (PowPseudoSpace b))] :
    dist (powGHFinClosure a) (powGHFinClosure b) =
      GromovHausdorff.ghDist (SeparationQuotient (PowPseudoSpace a))
        (SeparationQuotient (PowPseudoSpace b)) := by
  dsimp only [powGHFinClosure]
  congr

/-- On $\mathbb{R}^n_+$, `powGHFinClosure a.toNonneg` coincides with `powGHFin a`. -/
theorem powGHFinClosure_toNonneg {n : ℕ} (a : PosDecreasingFin n) :
    powGHFinClosure a.toNonneg = powGHFin a := by
  let _ : CompactSpace (SeparationQuotient (PowPseudoSpace a.toNonneg)) :=
    SeparationQuotient.surjective_mk.compactSpace SeparationQuotient.continuous_mk
  rw [powGHFinClosure, powGHFin, GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv]
  refine ⟨⟨⟨SeparationQuotient.lift
      (fun x : PowPseudoSpace a.toNonneg ↦ (⟨x.val⟩ : PowMetricSpace a))
      (fun x y h ↦ ?_), fun x ↦ SeparationQuotient.mk ⟨x.val⟩, ?_, fun _ ↦ rfl⟩, ?_⟩⟩
  · have hzero : dist x y = 0 := Metric.inseparable_iff.mp h
    have hmetric : dist (⟨x.val⟩ : PowMetricSpace a) ⟨y.val⟩ = 0 := hzero
    exact eq_of_dist_eq_zero hmetric
  · intro q
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q
    rfl
  · refine Isometry.of_dist_eq fun q₁ q₂ ↦ ?_
    obtain ⟨x₁, rfl⟩ := SeparationQuotient.surjective_mk q₁
    obtain ⟨x₂, rfl⟩ := SeparationQuotient.surjective_mk q₂
    rw [SeparationQuotient.dist_mk]
    rfl

/-! ### Section 2 preliminaries: correspondences, rescaling, and Theorem 2.1 (Hall's marriage
theorem) -/

/-- Image $\Gamma[A] = \{y \in Y \mid \exists a \in A, (a, y) \in \Gamma\}$ of a subset
$A \subseteq X$ under a correspondence $\Gamma \subseteq X \times Y$. -/
def corrImage {X Y : Type*} (Γ : Set (X × Y)) (A : Set X) : Set Y :=
  {y | ∃ a ∈ A, (a, y) ∈ Γ}

/-- Membership characterization of `corrImage`. -/
@[simp]
theorem mem_corrImage_iff {X Y : Type*} {Γ : Set (X × Y)} {A : Set X} {y : Y} :
    y ∈ corrImage Γ A ↔ ∃ a ∈ A, (a, y) ∈ Γ :=
  Iff.rfl

/-- Finite image $\Gamma[A] \subseteq Y$ of a `Finset X` under a correspondence
$\Gamma \subseteq X \times Y$ when $Y$ is finite. -/
noncomputable def finCorrImage {X Y : Type*} [Fintype Y] (Γ : Set (X × Y)) (A : Finset X) :
    Finset Y := by
  classical
  exact Finset.univ.filter fun y ↦ ∃ a ∈ A, (a, y) ∈ Γ

/-- Membership characterization of `finCorrImage`. -/
@[simp]
theorem mem_finCorrImage_iff {X Y : Type*} [Fintype Y] {Γ : Set (X × Y)} {A : Finset X} {y : Y} :
    y ∈ finCorrImage Γ A ↔ ∃ a ∈ A, (a, y) ∈ Γ := by
  classical
  simp [finCorrImage]

/-- Componentwise symmetric difference $e_0 \triangle e_1 = (s(e_0) \triangle s(e_1),
t(e_0) \triangle t(e_1))$ on products. -/
def prodSymmDiff {α β : Type*} [Max α] [SDiff α] [Max β] [SDiff β] (e₀ e₁ : α × β) : α × β :=
  (e₀.1 ∆ e₁.1, e₀.2 ∆ e₁.2)

/-- Equational unfolding of `prodSymmDiff`. -/
@[simp]
theorem prodSymmDiff_eq {α β : Type*} [Max α] [SDiff α] [Max β] [SDiff β] (e₀ e₁ : α × β) :
    prodSymmDiff e₀ e₁ = (e₀.1 ∆ e₁.1, e₀.2 ∆ e₁.2) := by
  dsimp only [prodSymmDiff]

/-- Theorem 2.1 (Hall's marriage theorem for correspondences, with repaired equal-cardinality
hypothesis `hcard : Fintype.card X = Fintype.card Y` omitted from the source statement): if
$\Phi \subseteq X \times Y$ between finite types of equal cardinality satisfies $|A| \le |\Phi[A]|$
for every $A \subseteq X$, then $\Phi$ contains the graph of a bijection $\phi : X \simeq Y$. -/
theorem hall_bijective_of_card_eq {X Y : Type*} [Fintype X] [Fintype Y]
    (hcard : Fintype.card X = Fintype.card Y) (Φ : Set (X × Y))
    (hHall : ∀ A : Finset X, A.card ≤ (finCorrImage Φ A).card) :
    ∃ φ : X ≃ Y, ∀ x : X, (x, φ x) ∈ Φ := by
  classical
  let t : X → Finset Y := fun x ↦ finCorrImage Φ {x}
  have hHall' : ∀ s : Finset X, s.card ≤ (s.biUnion t).card := by
    intro s
    refine (hHall s).trans (Finset.card_le_card fun y hy ↦ ?_)
    rw [mem_finCorrImage_iff] at hy
    obtain ⟨x, hx, hxy⟩ := hy
    exact Finset.mem_biUnion.mpr ⟨x, hx, by simp [t, hxy]⟩
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall'
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩
  refine ⟨Equiv.ofBijective f hf_bij, fun x ↦ ?_⟩
  have hfx := hf_mem x
  simp only [t, mem_finCorrImage_iff, Finset.mem_singleton, exists_eq_left] at hfx
  exact hfx

/-- Theorem 2.1 (`ell2GHsp_20261026.tex`, lines 153–165, with repaired equal-cardinality
hypothesis `hcard : Fintype.card X = Fintype.card Y`): $\Phi \subseteq X \times Y$ contains the
graph of a bijection $\phi : X \simeq Y$ if and only if every subset $A \subseteq X$ satisfies
$|A| \le |\Phi[A]|$. -/
theorem hall_bijective_iff_of_card_eq {X Y : Type*} [Fintype X] [Fintype Y]
    (hcard : Fintype.card X = Fintype.card Y) (Φ : Set (X × Y)) :
    (∃ φ : X ≃ Y, ∀ x : X, (x, φ x) ∈ Φ) ↔
      ∀ A : Finset X, A.card ≤ (finCorrImage Φ A).card := by
  classical
  refine ⟨fun ⟨φ, hφ⟩ A ↦ ?_, hall_bijective_of_card_eq hcard Φ⟩
  have himg : A.image φ ⊆ finCorrImage Φ A := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact (mem_finCorrImage_iff).mpr ⟨x, hx, hφ x⟩
  simpa [Finset.card_image_of_injective A φ.injective] using Finset.card_le_card himg

/-- Counterexample (`ell2GHsp_20261026.tex`, Theorem 2.1, lines 153–165): without the
equal-cardinality hypothesis $|X| = |Y|$, the Hall condition $|A| \le |\Phi[A]|$ for all
$A \subseteq X$ does not imply the existence of a bijection $\phi : X \simeq Y$, as shown by
$X = [1]$, $Y = [2]$, and $\Phi = X \times Y$. -/
theorem not_hall_bijective_fin1_fin2 :
    let Φ : Set (Fin 1 × Fin 2) := Set.univ
    (∀ A : Finset (Fin 1), A.card ≤ (finCorrImage Φ A).card) ∧
      ¬ ∃ φ : Fin 1 ≃ Fin 2, ∀ x : Fin 1, (x, φ x) ∈ Φ := by
  intro Φ
  refine ⟨fun A ↦ ?_, fun ⟨φ, _⟩ ↦ ?_⟩
  · by_cases hA : A.Nonempty
    · obtain ⟨x, hx⟩ := hA
      have hsub : Finset.univ ⊆ finCorrImage Φ A := fun y _ ↦
        (mem_finCorrImage_iff).mpr ⟨x, hx, trivial⟩
      calc
        A.card ≤ (Finset.univ : Finset (Fin 1)).card := Finset.card_le_univ A
        _ = 1 := Fintype.card_fin 1
        _ ≤ 2 := by omega
        _ = (Finset.univ : Finset (Fin 2)).card := (Fintype.card_fin 2).symm
        _ ≤ (finCorrImage Φ A).card := Finset.card_le_card hsub
    · simp [Finset.not_nonempty_iff_eq_empty.mp hA]
  · have hcard := Fintype.card_congr φ
    simp at hcard

/-- Positive-homogeneity scaling law $d_{\mathrm{GH}}(tX, tY) = t \, d_{\mathrm{GH}}(X, Y)$
for nonempty compact metric spaces and $t > 0$. -/
theorem ghDist_scaledMetric {X Y : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] (r : ℝ≥0) [NeZero r]
    [CompactSpace (Metric.ScaledMetric r X)] [CompactSpace (Metric.ScaledMetric r Y)] :
    GromovHausdorff.ghDist (Metric.ScaledMetric r X) (Metric.ScaledMetric r Y) =
      (r : ℝ) * GromovHausdorff.ghDist X Y := by
  rw [GromovHausdorff.ghDist_eq_toReal_correspondenceEGHDist,
    Metric.correspondenceEGHDist_scaledMetric,
    GromovHausdorff.ghDist_eq_toReal_correspondenceEGHDist,
    ENNReal.toReal_mul, ENNReal.coe_toReal]

/-- Distance between rescalings $tX$ and $sX$ of a nonempty compact metric space:
$d_{\mathrm{GH}}(tX, sX) = \frac{1}{2}|t - s|\,\mathrm{diam}(X)$. -/
theorem ghDist_scaledMetric_self {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    (a b : ℝ≥0) [NeZero a] [NeZero b]
    [CompactSpace (Metric.ScaledMetric a X)] [CompactSpace (Metric.ScaledMetric b X)] :
    GromovHausdorff.ghDist (Metric.ScaledMetric a X) (Metric.ScaledMetric b X) =
      |(a : ℝ) - (b : ℝ)| * Metric.diam (Set.univ : Set X) / 2 := by
  have hnonneg : 0 ≤ |(a : ℝ) - (b : ℝ)| * Metric.diam (Set.univ : Set X) / 2 :=
    div_nonneg (mul_nonneg (abs_nonneg _) Metric.diam_nonneg) zero_le_two
  rw [GromovHausdorff.ghDist_eq_toReal_correspondenceEGHDist,
    Metric.correspondenceEGHDist_scaledMetric_self, ENNReal.toReal_ofReal hnonneg]

end Papers.arxiv_2610_34727
