module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Peter Harremoës,
"An Information Theoretic Proof of the Radon-Nikodym Theorem",
arXiv:2601.09308 (v2), https://arxiv.org/abs/2601.09308.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Order.Sublattice
public import Papers.arxiv_2601_09308.LatticeValuations

import PaperLib.InformationTheory.KullbackLeibler.SubSigma
import PaperLib.Order.Lattice.ForbiddenSublattice

/-!
# Information Divergences on Finite Lattices and Maximal-Chain Invariance

Formalization of the first half of Section III ("Information divergences", `RadonArXiv.tex`
lines 373–447) of Peter Harremoës, *An Information Theoretic Proof of the Radon-Nikodym Theorem*
(`arXiv:2601.09308v2`).

We formalize:
1. **Extended scalar divergence and finite distributive lattice divergence** (`RadonArXiv.tex`
   lines 375–388): `ennrealScalarKLDiv` ($D(a \Vert b) = b \, f(a/b)$ on $[0, \infty]$ with
   $0 \cdot f(0/0) = 0$ and $\infty \cdot f(\infty/\infty) = 0$), `IsExtendedValuation`,
   `irredIncrement` ($\Delta v(j) = v(j) - v(j^-)$), and `finDistribLatticeKLDiv`.
2. **Maximal-chain invariance and measure-extension identity** (`RadonArXiv.tex` lines 389–447):
   - **Proposition 7** (`finDistribLatticeKLDiv_eq_chain`): on a finite distributive lattice $L$
     with finite extended valuations $\mu, \nu$, $D(\mu \Vert \nu)$ equals the chain divergence
     along any maximal chain from $\bot$ to $\top$.
   - **Corollary 8** (`finDistribLatticeKLDiv_eq_klDiv`,
     `exists_measure_extension_finDistribLatticeKLDiv_eq_klDiv`): both when $L$ is a finite
     distributive sublattice of measurable sets containing $\emptyset$ and $\Omega$, and for an
     arbitrary abstract finite distributive lattice $L$ with bottom (extending $\mu, \nu$ to
     finite measures on the join-irreducibles $J(L)$), `finDistribLatticeKLDiv` coincides with
     `InformationTheory.klDiv` on the generated $\sigma$-algebra.
   - **Proposition 9** (`finLattice_chainKLDiv_invariant`,
     `exists_nonDistrib_finLattice_chainKLDiv_invariant`): on any finite lattice $L$ with finite
     extended valuations $\mu, \nu$, all maximal chains from $\bot$ to $\top$ have identical
     chain divergence, witnessed non-vacuously on the five-element non-distributive pentagon
     lattice $N_5$.

## Main declarations

* `Papers.arxiv_2601_09308.ennrealScalarKLDiv`,
  `Papers.arxiv_2601_09308.ennrealScalarKLDiv_self`,
  `Papers.arxiv_2601_09308.ennrealScalarKLDiv_eq_zero_iff`,
  `Papers.arxiv_2601_09308.ennrealScalarKLDiv_smul`
* `Papers.arxiv_2601_09308.IsExtendedValuation`,
  `Papers.arxiv_2601_09308.irredIncrement`,
  `Papers.arxiv_2601_09308.finDistribLatticeKLDiv`,
  `Papers.arxiv_2601_09308.chainKLDiv`,
  `Papers.arxiv_2601_09308.finDistribLatticeKLDiv_eq_chain`,
  `Papers.arxiv_2601_09308.finDistribLatticeKLDiv_eq_klDiv`,
  `Papers.arxiv_2601_09308.exists_measure_extension_finDistribLatticeKLDiv_eq_klDiv`,
  `Papers.arxiv_2601_09308.finLattice_chainKLDiv_invariant`,
  `Papers.arxiv_2601_09308.exists_nonDistrib_finLattice_chainKLDiv_invariant`,
  `Papers.arxiv_2601_09308.exists_boolProd_chainKLDiv_ne_of_top`

## Source correspondence

* `RadonArXiv.tex` (`arXiv:2601.09308v2`, Section III,
  lines 373–447):
  - Lines 375–388: `ennrealScalarKLDiv`, `IsExtendedValuation`, `irredIncrement`,
    `finDistribLatticeKLDiv`.
  - Proposition 7 (lines 389–404): `finDistribLatticeKLDiv_eq_chain`.
  - Corollary 8 (lines 405–407): `finDistribLatticeKLDiv_eq_klDiv`,
    `exists_measure_extension_finDistribLatticeKLDiv_eq_klDiv`.
  - Proposition 9 (lines 409–447): `finLattice_chainKLDiv_invariant`,
    `exists_nonDistrib_finLattice_chainKLDiv_invariant`.

## Formalization notes

* `RadonArXiv.tex` lines 389–394 and 409–447 (`arXiv:2601.09308v2`, Proposition 7 and
  Proposition 9): the statements assume arbitrary $[0, \infty]$-valued valuations without
  requiring $\mu(\top) < \infty$ and $\nu(\top) < \infty$. Under extended-real subtraction
  $\infty - \infty = 0$, on $\{0, 1\}^2$ with $\mu(0,0) = \nu(0,0) = 0$,
  $\mu(1,0) = \nu(1,0) = \mu(1,1) = \nu(1,1) = \infty$, $\mu(0,1) = 1$, and $\nu(0,1) = 2$,
  the maximal chain $(0,0) \lessdot (1,0) \lessdot (1,1)$ has divergence $0$ whereas
  $(0,0) \lessdot (0,1) \lessdot (1,1)$ and $D(\mu \Vert \nu)$ equal $1 - \ln 2 > 0$
  (`exists_boolProd_chainKLDiv_ne_of_top`). Both propositions hold with $\mu(\top) \ne \top$
  and $\nu(\top) \ne \top$.
* `RadonArXiv.tex` line 435 (`arXiv:2601.09308v2`, proof of Proposition 9): asserts
  $a_{k+1} \vee b_{k+1} = a_{n+1}$ ($= \top$), which can fail in non-modular lattices of rank
  $\ge 3$; the proof holds unconditionally using $a_{k+1} \vee b_n = \top$ and
  $b_{k+1} \vee a_m = \top$, and is witnessed positively on the five-element non-distributive
  pentagon lattice $N_5$ (`exists_nonDistrib_finLattice_chainKLDiv_invariant`).
-/

public section

open MeasureTheory InformationTheory Real Filter Set Function
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2601_09308

/-! ### 1. Extended Scalar Divergence and Finite Distributive Lattice Divergence -/

section ExtendedScalarAndFiniteLattice

/-- Extended scalar Kullback–Leibler divergence $D(a \Vert b) = b \, f(a / b)$ on $[0, \infty]$,
where $f(x) = x \ln x - (x - 1)$, with conventions $0 \cdot f(0/0) = 0$ and
$\infty \cdot f(\infty/\infty) = 0$. -/
@[expose]
noncomputable def ennrealScalarKLDiv (a b : ℝ≥0∞) : ℝ≥0∞ :=
  if a = b then 0
  else if a = ⊤ ∨ b = ⊤ ∨ b = 0 then ⊤
  else ENNReal.ofReal (b.toReal * klFun (a.toReal / b.toReal))

/-- Definitional unfolding of `ennrealScalarKLDiv`. -/
lemma ennrealScalarKLDiv_def (a b : ℝ≥0∞) :
    ennrealScalarKLDiv a b =
      if a = b then 0
      else if a = ⊤ ∨ b = ⊤ ∨ b = 0 then ⊤
      else ENNReal.ofReal (b.toReal * klFun (a.toReal / b.toReal)) :=
  rfl

/-- Self-divergence vanishes identically on $[0, \infty]$: $D(a \Vert a) = 0$. -/
@[simp, grind =]
theorem ennrealScalarKLDiv_self (a : ℝ≥0∞) : ennrealScalarKLDiv a a = 0 :=
  ite_eq_left rfl

/-- Characterization of vanishing for `ennrealScalarKLDiv`: $D(a \Vert b) = 0 \iff a = b$. -/
@[simp, grind =]
theorem ennrealScalarKLDiv_eq_zero_iff {a b : ℝ≥0∞} : ennrealScalarKLDiv a b = 0 ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ ennrealScalarKLDiv_self a⟩
  by_contra hne
  rw [ennrealScalarKLDiv_def, ite_eq_right hne] at h
  split_ifs at h with htop
  · simp at h
  · push Not at htop
    obtain ⟨ha_top, hb_top, hb_zero⟩ := htop
    have hb_pos : 0 < b.toReal := ENNReal.toReal_pos hb_zero hb_top
    have hdiv_ne : a.toReal / b.toReal ≠ 1 := by
      intro hdiv
      have heq_real : a.toReal = b.toReal := (div_eq_one_iff_eq hb_pos.ne').mp hdiv
      exact hne ((ENNReal.toReal_eq_toReal_iff' ha_top hb_top).mp heq_real)
    have hkl_pos : 0 < klFun (a.toReal / b.toReal) := by
      refine lt_of_le_of_ne (klFun_nonneg (div_nonneg ENNReal.toReal_nonneg hb_pos.le)) ?_
      exact fun h0 ↦ hdiv_ne ((klFun_eq_zero_iff
        (div_nonneg ENNReal.toReal_nonneg hb_pos.le)).mp h0.symm)
    have hprod_pos : 0 < b.toReal * klFun (a.toReal / b.toReal) :=
      mul_pos hb_pos hkl_pos
    rw [ENNReal.ofReal_eq_zero] at h
    linarith

/-- Characterization of finiteness for `ennrealScalarKLDiv`. -/
theorem ennrealScalarKLDiv_ne_top_iff {a b : ℝ≥0∞} :
    ennrealScalarKLDiv a b ≠ ⊤ ↔ a = b ∨ (a ≠ ⊤ ∧ b ≠ ⊤ ∧ b ≠ 0) := by
  rw [ennrealScalarKLDiv_def]
  by_cases hab : a = b
  · simp [hab]
  · rw [ite_eq_right hab]
    simp only [hab, false_or]
    split_ifs with htop
    · rcases htop with rfl | rfl | rfl <;> simp
    · push Not at htop
      simp [htop, ENNReal.mul_eq_top]

/-- Finite-branch formula for `ennrealScalarKLDiv` when $a < \infty$ and $0 < b < \infty$. -/
theorem ennrealScalarKLDiv_of_ne_top {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hb0 : b ≠ 0) :
    ennrealScalarKLDiv a b = ENNReal.ofReal (b.toReal * klFun (a.toReal / b.toReal)) := by
  rw [ennrealScalarKLDiv_def]
  split_ifs with hab htop
  · subst hab
    have ha_pos : 0 < a.toReal := ENNReal.toReal_pos hb0 ha
    simp [div_self ha_pos.ne', klFun_one]
  · exfalso
    rcases htop with rfl | rfl | rfl <;> contradiction
  · rfl

/-- Evaluation of `ennrealScalarKLDiv` on `ENNReal.ofReal` arguments for $a \ge 0$ and $b > 0$. -/
theorem ennrealScalarKLDiv_ofReal {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    ennrealScalarKLDiv (ENNReal.ofReal a) (ENNReal.ofReal b) =
      ENNReal.ofReal (b * klFun (a / b)) := by
  rw [ennrealScalarKLDiv_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    (ENNReal.ofReal_pos.mpr hb).ne', ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb.le]

/-- Homogeneity of `ennrealScalarKLDiv`:
$D(t a \Vert t b) = t \, D(a \Vert b)$ for $t \in \mathbb{R}_{\ge 0}$. -/
theorem ennrealScalarKLDiv_smul (t : ℝ≥0) (a b : ℝ≥0∞) :
    ennrealScalarKLDiv ((t : ℝ≥0∞) * a) ((t : ℝ≥0∞) * b) =
      (t : ℝ≥0∞) * ennrealScalarKLDiv a b := by
  by_cases ht : t = 0
  · subst ht
    simp
  have ht_ne : (t : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr ht
  have ht_top : (t : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
  by_cases hab : a = b
  · subst hab
    simp
  have htab : (t : ℝ≥0∞) * a ≠ (t : ℝ≥0∞) * b := fun h ↦
    hab ((ENNReal.mul_right_inj ht_ne ht_top).mp h)
  rw [ennrealScalarKLDiv_def, ite_eq_right htab, ennrealScalarKLDiv_def, ite_eq_right hab]
  have h1_iff : ((t : ℝ≥0∞) * a = ⊤ ∨ (t : ℝ≥0∞) * b = ⊤ ∨ (t : ℝ≥0∞) * b = 0) ↔
      (a = ⊤ ∨ b = ⊤ ∨ b = 0) := by
    simp [ENNReal.mul_eq_top, mul_eq_zero, ht_ne, ht_top]
  by_cases hcond : a = ⊤ ∨ b = ⊤ ∨ b = 0
  · rw [ite_eq_left (h1_iff.mpr hcond), ite_eq_left hcond, ENNReal.mul_top ht_ne]
  · rw [ite_eq_right (fun h ↦ hcond (h1_iff.mp h)), ite_eq_right hcond]
    push Not at hcond
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
      mul_div_mul_left _ _ ht_pos.ne', mul_assoc (t : ℝ) b.toReal,
      ENNReal.ofReal_mul ht_pos.le, ENNReal.ofReal_coe_nnreal]

/-- Extended-real valuation $v : L \to [0, \infty]$ on a lattice with least element $\bot$:
strictness $v(\bot) = 0$, monotonicity, and modularity
$v(x) + v(y) = v(x \sqcap y) + v(x \sqcup y)$. -/
@[expose]
def IsExtendedValuation {L : Type*} [Lattice L] [OrderBot L] (v : L → ℝ≥0∞) : Prop :=
  v ⊥ = 0 ∧ Monotone v ∧ ∀ x y : L, v x + v y = v (x ⊓ y) + v (x ⊔ y)

/-- Definitional unfolding of `IsExtendedValuation`. -/
lemma isExtendedValuation_def {L : Type*} [Lattice L] [OrderBot L] (v : L → ℝ≥0∞) :
    IsExtendedValuation v =
      (v ⊥ = 0 ∧ Monotone v ∧ ∀ x y : L, v x + v y = v (x ⊓ y) + v (x ⊔ y)) :=
  rfl

/-- Characterization of `IsExtendedValuation`. -/
lemma isExtendedValuation_iff {L : Type*} [Lattice L] [OrderBot L] {v : L → ℝ≥0∞} :
    IsExtendedValuation v ↔
      v ⊥ = 0 ∧ Monotone v ∧ ∀ x y : L, v x + v y = v (x ⊓ y) + v (x ⊔ y) :=
  Iff.rfl

theorem IsExtendedValuation.bot_eq_zero {L : Type*} [Lattice L] [OrderBot L] {v : L → ℝ≥0∞}
    (hv : IsExtendedValuation v) : v ⊥ = 0 :=
  hv.1

theorem IsExtendedValuation.monotone {L : Type*} [Lattice L] [OrderBot L] {v : L → ℝ≥0∞}
    (hv : IsExtendedValuation v) : Monotone v :=
  hv.2.1

theorem IsExtendedValuation.modular {L : Type*} [Lattice L] [OrderBot L] {v : L → ℝ≥0∞}
    (hv : IsExtendedValuation v) (x y : L) :
    v x + v y = v (x ⊓ y) + v (x ⊔ y) :=
  hv.2.2 x y

theorem IsExtendedValuation.subadditive {L : Type*} [Lattice L] [OrderBot L] {v : L → ℝ≥0∞}
    (hv : IsExtendedValuation v) (x y : L) :
    v (x ⊔ y) ≤ v x + v y :=
  le_add_self.trans_eq (hv.modular x y).symm

/-- Join-irreducible increment $\Delta v(j) = v(j) - v(j^-)$ on a finite lattice with bottom. -/
@[expose]
noncomputable def irredIncrement {L : Type*} [Lattice L] [OrderBot L] [Finite L]
    (v : L → ℝ≥0∞) (j : L) : ℝ≥0∞ :=
  v j - v (irredLowerCover j)

/-- Definitional unfolding of `irredIncrement`. -/
lemma irredIncrement_def {L : Type*} [Lattice L] [OrderBot L] [Finite L]
    (v : L → ℝ≥0∞) (j : L) :
    irredIncrement v j = v j - v (irredLowerCover j) :=
  rfl

/-- Information divergence $D(\mu \Vert \nu) = \sum_{j \in J(L)} D(\Delta\mu(j) \Vert \Delta\nu(j))$
between extended valuations on a finite distributive lattice $L$. -/
@[expose]
noncomputable def finDistribLatticeKLDiv {L : Type*} [DistribLattice L] [OrderBot L] [Finite L]
    (μ ν : L → ℝ≥0∞) : ℝ≥0∞ := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  exact ∑ j : {j : L // SupIrred j},
    ennrealScalarKLDiv (irredIncrement μ j.1) (irredIncrement ν j.1)

/-- Definitional unfolding of `finDistribLatticeKLDiv`. -/
lemma finDistribLatticeKLDiv_def {L : Type*} [DistribLattice L] [OrderBot L] [Finite L]
    (μ ν : L → ℝ≥0∞) :
    finDistribLatticeKLDiv μ ν = by
      classical
      let _ : Fintype L := Fintype.ofFinite L
      exact ∑ j : {j : L // SupIrred j},
        ennrealScalarKLDiv (irredIncrement μ j.1) (irredIncrement ν j.1) :=
  rfl

/-- Self-divergence vanishes on any finite distributive lattice: $D(\mu \Vert \mu) = 0$. -/
@[simp]
theorem finDistribLatticeKLDiv_self {L : Type*} [DistribLattice L] [OrderBot L] [Finite L]
    (μ : L → ℝ≥0∞) :
    finDistribLatticeKLDiv μ μ = 0 := by
  classical
  simp [finDistribLatticeKLDiv_def]

/-- Homogeneity of `finDistribLatticeKLDiv`:
$D(t \cdot \mu \Vert t \cdot \nu) = t \, D(\mu \Vert \nu)$ for $t \in \mathbb{R}_{\ge 0}$. -/
theorem finDistribLatticeKLDiv_smul {L : Type*} [DistribLattice L] [OrderBot L] [Finite L]
    (t : ℝ≥0) (μ ν : L → ℝ≥0∞) :
    finDistribLatticeKLDiv (fun x ↦ (t : ℝ≥0∞) * μ x) (fun x ↦ (t : ℝ≥0∞) * ν x) =
      (t : ℝ≥0∞) * finDistribLatticeKLDiv μ ν := by
  classical
  by_cases ht : t = 0
  · subst ht
    simp [finDistribLatticeKLDiv_def]
  have ht_top : (t : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  simp only [finDistribLatticeKLDiv_def, irredIncrement_def]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← ENNReal.mul_sub (fun _ _ ↦ ht_top), ← ENNReal.mul_sub (fun _ _ ↦ ht_top),
    ennrealScalarKLDiv_smul]

end ExtendedScalarAndFiniteLattice

/-! ### 2. Maximal-Chain Invariance and Measure-Extension Identity -/

section MaximalChainAndMeasureExtension

/-- Chain Kullback–Leibler divergence $\sum_{i < r} D(\mu(m_{i+1}) - \mu(m_i) \Vert
\nu(m_{i+1}) - \nu(m_i))$ along a finite chain $m : \mathrm{Fin}(r + 1) \to L$. -/
@[expose]
noncomputable def chainKLDiv {L : Type*} (μ ν : L → ℝ≥0∞) {r : ℕ} (m : Fin (r + 1) → L) :
    ℝ≥0∞ :=
  ∑ i : Fin r,
    ennrealScalarKLDiv (μ (m i.succ) - μ (m i.castSucc)) (ν (m i.succ) - ν (m i.castSucc))

/-- Definitional unfolding of `chainKLDiv`. -/
lemma chainKLDiv_def {L : Type*} (μ ν : L → ℝ≥0∞) {r : ℕ} (m : Fin (r + 1) → L) :
    chainKLDiv μ ν m =
      ∑ i : Fin r,
        ennrealScalarKLDiv (μ (m i.succ) - μ (m i.castSucc)) (ν (m i.succ) - ν (m i.castSucc)) :=
  rfl

private lemma ennreal_tsub_eq_tsub_of_add_eq {a b c d : ℝ≥0∞}
    (hab : a ≤ b) (hcd : c ≤ d) (hb : b ≠ ⊤) (hd : d ≠ ⊤) (heq : a + d = c + b) :
    b - a = d - c := by
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top hb hab
  have hc : c ≠ ⊤ := ne_top_of_le_ne_top hd hcd
  have h1 : a + (b - a) = b := add_tsub_cancel_of_le hab
  have h2 : c + (d - c) = d := add_tsub_cancel_of_le hcd
  have hsum : (a + c) + (b - a) = (a + c) + (d - c) := by
    calc (a + c) + (b - a) = c + (a + (b - a)) := by ac_rfl
      _ = c + b := by rw [h1]
      _ = a + d := heq.symm
      _ = a + (c + (d - c)) := by rw [h2]
      _ = (a + c) + (d - c) := by ac_rfl
  exact (ENNReal.add_right_inj (ENNReal.add_ne_top.mpr ⟨ha, hc⟩)).mp hsum

private lemma monotone_of_covBy_succ {L : Type*} [PartialOrder L] {r : ℕ} {m : Fin (r + 1) → L}
    (hcov : ∀ i : Fin r, m i.castSucc ⋖ m i.succ) : Monotone m := by
  intro i j hij
  rcases i with ⟨a, ha⟩
  rcases j with ⟨b, hb⟩
  simp only [Fin.mk_le_mk] at hij
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => simp
  | succ d ih =>
    have hbd : a + d < r := Nat.lt_of_succ_lt_succ hb
    let k : Fin r := ⟨a + d, hbd⟩
    exact (ih (Nat.lt_succ_of_lt hbd) (Nat.le_add_right a d)).trans (hcov k).le

private lemma chain_prefix_eq_sup {L : Type*} [DistribLattice L] [BoundedOrder L]
    {r : ℕ} {m : Fin (r + 1) → L} (hm0 : m 0 = ⊥) {j : Fin r → L}
    (hj : ∀ i : Fin r, m i.succ = m i.castSucc ⊔ j i) (k : ℕ) (hk : k ≤ r) :
    m ⟨k, Nat.lt_succ_of_le hk⟩ =
      (Finset.univ.filter fun i : Fin r ↦ (i : ℕ) < k).sup j := by
  induction k with
  | zero =>
    have hfilt : (Finset.univ.filter fun i : Fin r ↦ (i : ℕ) < 0) = ∅ := by
      ext i; simp
    rw [hfilt, Finset.sup_empty]
    exact hm0
  | succ k ih =>
    have hk_lt : k < r := Nat.lt_of_succ_le hk
    let ik : Fin r := ⟨k, hk_lt⟩
    have hfilt : (Finset.univ.filter fun i : Fin r ↦ (i : ℕ) < k + 1) =
        insert ik (Finset.univ.filter fun i : Fin r ↦ (i : ℕ) < k) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, ik]
      omega
    have hcast : m ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk_lt)⟩ = m ik.castSucc := rfl
    change m ik.succ = _
    rw [hj ik, ← hcast, ih (Nat.le_of_lt hk_lt), hfilt, Finset.sup_insert, sup_comm]

/-- **Proposition 7** (`RadonArXiv.tex` lines 389–404): in a finite distributive lattice $L$ with
finite extended valuations $\mu, \nu$, $D(\mu \Vert \nu)$ equals the chain divergence along any
maximal chain $m_0 \lessdot m_1 \lessdot \dots \lessdot m_r$ from $\bot$ to $\top$. -/
theorem finDistribLatticeKLDiv_eq_chain {L : Type*} [DistribLattice L] [BoundedOrder L] [Finite L]
    {μ ν : L → ℝ≥0∞} (hμ : IsExtendedValuation μ) (hν : IsExtendedValuation ν)
    (hμ_top : μ ⊤ ≠ ⊤) (hν_top : ν ⊤ ≠ ⊤) {r : ℕ} (m : Fin (r + 1) → L)
    (hm0 : m 0 = ⊥) (hmr : m (Fin.last r) = ⊤) (hcov : ∀ i : Fin r, m i.castSucc ⋖ m i.succ) :
    finDistribLatticeKLDiv μ ν = chainKLDiv μ ν m := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  obtain ⟨j, hj, hsup_top⟩ := exists_supIrred_chain_decomposition m hm0 hmr hcov
  have hm_mono : Monotone m := monotone_of_covBy_succ hcov
  let f : Fin r → {x : L // SupIrred x} := fun i ↦ ⟨j i, (hj i).1⟩
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ heq
    have hj_eq : j i₁ = j i₂ := congrArg Subtype.val heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle_idx : i₁.succ ≤ i₂.castSucc := show (i₁ : ℕ) + 1 ≤ (i₂ : ℕ) from hlt
      have hle_j : j i₂ ≤ m i₂.castSucc := calc
        j i₂ = j i₁ := hj_eq.symm
        _ ≤ m i₁.castSucc ⊔ j i₁ := le_sup_right
        _ = m i₁.succ := (hj i₁).2.1.symm
        _ ≤ m i₂.castSucc := hm_mono hle_idx
      have heq_step : m i₂.succ = m i₂.castSucc :=
        (hj i₂).2.1.trans (sup_eq_left.mpr hle_j)
      exact (hcov i₂).ne heq_step.symm
    · have hle_idx : i₂.succ ≤ i₁.castSucc := show (i₂ : ℕ) + 1 ≤ (i₁ : ℕ) from hgt
      have hle_j : j i₁ ≤ m i₁.castSucc := calc
        j i₁ = j i₂ := hj_eq
        _ ≤ m i₂.castSucc ⊔ j i₂ := le_sup_right
        _ = m i₂.succ := (hj i₂).2.1.symm
        _ ≤ m i₁.castSucc := hm_mono hle_idx
      have heq_step : m i₁.succ = m i₁.castSucc :=
        (hj i₁).2.1.trans (sup_eq_left.mpr hle_j)
      exact (hcov i₁).ne heq_step.symm
  have hf_surj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    have hx_le_top : x ≤ (Finset.univ.image j).sup id := by
      rw [Finset.sup_image, Function.comp_def]
      simp [hsup_top]
    let S : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ x ≤ j i
    have hS : S.Nonempty := by
      obtain ⟨y, hy_im, hxy⟩ := hx.le_finset_sup_iff.mp hx_le_top
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy_im
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxy⟩⟩
    let k : Fin r := S.min' hS
    have hxk : x ≤ j k := (Finset.mem_filter.mp (S.min'_mem hS)).2
    have hx_not_prev : ¬ x ≤ m k.castSucc := by
      intro hle
      have hpref := chain_prefix_eq_sup hm0 (fun i ↦ (hj i).2.1) (k : ℕ) (Nat.le_of_lt k.2)
      change m k.castSucc = _ at hpref
      rw [hpref] at hle
      have hle' : x ≤ ((Finset.univ.filter fun i : Fin r ↦ (i : ℕ) < (k : ℕ)).image j).sup id := by
        simpa [Finset.sup_image] using hle
      obtain ⟨y, hy_im, hxy⟩ := hx.le_finset_sup_iff.mp hle'
      obtain ⟨i, hi_mem, rfl⟩ := Finset.mem_image.mp hy_im
      have hik_lt : i < k := by
        rw [Finset.mem_filter] at hi_mem
        exact Fin.lt_def.mpr hi_mem.2
      have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxy⟩
      exact not_lt_of_ge (S.min'_le i hiS) hik_lt
    have hx_not_cov : ¬ x ≤ irredLowerCover (j k) := by
      intro hle
      rw [← (hj k).2.2] at hle
      exact hx_not_prev (hle.trans inf_le_left)
    have hxeq : x = j k := by
      refine le_antisymm hxk ?_
      by_contra hnot
      have hlt : x < j k := lt_of_le_of_ne hxk fun h ↦ hnot h.ge
      rw [irredLowerCover_eq_uniqueCover (hj k).1] at hx_not_cov
      exact hx_not_cov (((hj k).1.lt_iff_le_uniqueCover).mp hlt)
    exact ⟨k, Subtype.ext hxeq.symm⟩
  let e : Fin r ≃ {x : L // SupIrred x} := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  rw [finDistribLatticeKLDiv_def, chainKLDiv_def, ← Fintype.sum_equiv e]
  intro i
  have hmod_μ : μ (m i.castSucc) + μ (j i) =
      μ (irredLowerCover (j i)) + μ (m i.succ) := by
    rw [← (hj i).2.2, (hj i).2.1]
    exact hμ.modular (m i.castSucc) (j i)
  have hmod_ν : ν (m i.castSucc) + ν (j i) =
      ν (irredLowerCover (j i)) + ν (m i.succ) := by
    rw [← (hj i).2.2, (hj i).2.1]
    exact hν.modular (m i.castSucc) (j i)
  have hinc_μ : irredIncrement μ (j i) = μ (m i.succ) - μ (m i.castSucc) :=
    ennreal_tsub_eq_tsub_of_add_eq
      (hμ.monotone (irredLowerCover_covBy (hj i).1).le)
      (hμ.monotone (hcov i).le)
      (ne_top_of_le_ne_top hμ_top (hμ.monotone le_top))
      (ne_top_of_le_ne_top hμ_top (hμ.monotone le_top))
      hmod_μ.symm
  have hinc_ν : irredIncrement ν (j i) = ν (m i.succ) - ν (m i.castSucc) :=
    ennreal_tsub_eq_tsub_of_add_eq
      (hν.monotone (irredLowerCover_covBy (hj i).1).le)
      (hν.monotone (hcov i).le)
      (ne_top_of_le_ne_top hν_top (hν.monotone le_top))
      (ne_top_of_le_ne_top hν_top (hν.monotone le_top))
      hmod_ν.symm
  change _ = ennrealScalarKLDiv (irredIncrement μ (j i)) (irredIncrement ν (j i))
  rw [hinc_μ, hinc_ν]

/-- Existence of a maximal chain between any two comparable elements $x \le y$ in a finite
partial order. -/
private theorem exists_maximal_chain_Icc {L : Type*} [PartialOrder L] [Finite L]
    {x y : L} (hxy : x ≤ y) :
    ∃ (r : ℕ) (m : Fin (r + 1) → L),
      m 0 = x ∧ m (Fin.last r) = y ∧ ∀ i : Fin r, m i.castSucc ⋖ m i.succ := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  have hmain : ∀ (N : ℕ) (x y : L), Fintype.card (Set.Icc x y) ≤ N → x ≤ y →
      ∃ (r : ℕ) (m : Fin (r + 1) → L),
        m 0 = x ∧ m (Fin.last r) = y ∧ ∀ i : Fin r, m i.castSucc ⋖ m i.succ := by
    intro N
    induction N with
    | zero =>
      intro x y hcard hxy
      have hx_mem : x ∈ Set.Icc x y := ⟨le_rfl, hxy⟩
      have hpos : 0 < Fintype.card (Set.Icc x y) := Fintype.card_pos_iff.mpr ⟨⟨x, hx_mem⟩⟩
      omega
    | succ N ih =>
      intro x y hcard hxy
      by_cases heq : x = y
      · subst heq
        exact ⟨0, fun _ ↦ x, rfl, rfl, fun i ↦ Fin.elim0 i⟩
      · have hlt : x < y := lt_of_le_of_ne hxy heq
        let S : Finset L := Finset.univ.filter fun z : L ↦ x < z ∧ z ≤ y
        have hS : S.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hlt, le_rfl⟩⟩
        obtain ⟨z, hzS, hz_min⟩ := S.exists_minimal hS
        obtain ⟨hxz, hzy⟩ := (Finset.mem_filter.mp hzS).2
        have hcov_xz : x ⋖ z := by
          refine ⟨hxz, fun w hxw hwz ↦ ?_⟩
          have hwS : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hxw, hwz.le.trans hzy⟩
          exact not_lt_of_ge (hz_min hwS hwz.le) hwz
        let emb : Set.Icc z y ↪ Set.Icc x y :=
          ⟨fun a ↦ ⟨a.1, ⟨hxz.le.trans a.2.1, a.2.2⟩⟩,
           fun a b h ↦ Subtype.ext (congrArg (Subtype.val : Set.Icc x y → L) h)⟩
        have hsub : (Finset.univ : Finset (Set.Icc z y)).map emb ⊂ Finset.univ := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq_f ↦ ?_⟩
          have hx_mem : (⟨x, ⟨le_rfl, hxy⟩⟩ : Set.Icc x y) ∈
              (Finset.univ : Finset (Set.Icc z y)).map emb := by
            rw [heq_f]; exact Finset.mem_univ _
          rw [Finset.mem_map] at hx_mem
          obtain ⟨a, _, ha_eq⟩ := hx_mem
          have hxa : a.1 = x := congrArg Subtype.val ha_eq
          exact not_lt_of_ge (hxa ▸ a.2.1) hxz
        have hcard_lt : Fintype.card (Set.Icc z y) < Fintype.card (Set.Icc x y) := by
          simpa [Finset.card_map] using Finset.card_lt_card hsub
        obtain ⟨r, m', hm'0, hm'r, hcov'⟩ := ih z y (by omega) hzy
        refine ⟨r + 1, Fin.cons x m', rfl, ?_, fun i ↦ ?_⟩
        · have hlast : Fin.last (r + 1) = (Fin.last r).succ := Fin.ext rfl
          rw [hlast, Fin.cons_succ]
          exact hm'r
        · refine Fin.cases ?_ ?_ i
          · simpa [hm'0] using hcov_xz
          · intro k
            simpa using hcov' k
  exact hmain (Fintype.card (Set.Icc x y)) x y le_rfl hxy

/-- **Corollary 8** (`RadonArXiv.tex` lines 405–407): for a finite distributive sublattice $L$ of
measurable sets containing $\emptyset$ and $\Omega$, `finDistribLatticeKLDiv` coincides with
`InformationTheory.klDiv` on the $\sigma$-algebra generated by $L$. -/
theorem finDistribLatticeKLDiv_eq_klDiv {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (L : Sublattice {s : Set Ω // MeasurableSet s}) [Finite L]
    (hbot : ⊥ ∈ L) (htop : ⊤ ∈ L)
    (hm : MeasurableSpace.generateFrom (Set.range (fun x : L ↦ (x.1 : Set Ω))) ≤ m₀)
    (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    let _ : OrderBot L := { bot := ⟨⊥, hbot⟩, bot_le := fun x ↦ bot_le (a := x.1) }
    finDistribLatticeKLDiv (fun x : L ↦ μ x.1) (fun x : L ↦ ν x.1) =
      klDiv (μ.trim hm) (ν.trim hm) := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  let instBot : OrderBot L :=
    { bot := ⟨⊥, hbot⟩
      bot_le := fun x ↦ bot_le (a := x.1) }
  let instBdd : BoundedOrder L :=
    { toOrderBot := instBot
      top := ⟨⊤, htop⟩
      le_top := fun x ↦ le_top (a := x.1) }
  have hμ_val : @IsExtendedValuation L _ instBot (fun x : L ↦ μ x.1) :=
    ⟨by change μ ∅ = 0; exact measure_empty,
     fun x y hxy ↦ measure_mono hxy,
     fun x y ↦ by
       change μ x.1.1 + μ y.1.1 = μ (x.1.1 ∩ y.1.1) + μ (x.1.1 ∪ y.1.1)
       exact (measure_union_add_inter (μ := μ) x.1.1 y.1.2).symm.trans (add_comm _ _)⟩
  have hν_val : @IsExtendedValuation L _ instBot (fun x : L ↦ ν x.1) :=
    ⟨by change ν ∅ = 0; exact measure_empty,
     fun x y hxy ↦ measure_mono hxy,
     fun x y ↦ by
       change ν x.1.1 + ν y.1.1 = ν (x.1.1 ∩ y.1.1) + ν (x.1.1 ∪ y.1.1)
       exact (measure_union_add_inter (μ := ν) x.1.1 y.1.2).symm.trans (add_comm _ _)⟩
  obtain ⟨r, c, hc0, hcr, hcov⟩ := exists_maximal_chain_Icc (bot_le : (⊥ : L) ≤ ⊤)
  have hc_mono : Monotone c := monotone_of_covBy_succ hcov
  let E : Fin r → Set Ω := fun i ↦ (c i.succ).1.1 \ (c i.castSucc).1.1
  have hEm : ∀ i : Fin r, MeasurableSet (E i) := fun i ↦
    (c i.succ).1.2.diff (c i.castSucc).1.2
  have hdisj : Pairwise (Disjoint on E) := by
    intro i j hij
    change Disjoint (E i) (E j)
    rw [Set.disjoint_left]
    intro ω hωi hωj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hωj.2 ((hc_mono (show (i : ℕ) + 1 ≤ (j : ℕ) from hlt)) hωi.1)
    · exact hωi.2 ((hc_mono (show (j : ℕ) + 1 ≤ (i : ℕ) from hgt)) hωj.1)
  have hunion : (⋃ i : Fin r, E i) = Set.univ := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hbot_f : ω ∉ (c 0).1.1 := by
      have : (c 0).1.1 = ∅ := congrArg (fun x : L ↦ x.1.1) hc0
      simp [this]
    have htop_t : ω ∈ (c (Fin.last r)).1.1 := by
      have : (c (Fin.last r)).1.1 = Set.univ := congrArg (fun x : L ↦ x.1.1) hcr
      simp [this]
    have hind : ∀ (k : ℕ) (hk : k ≤ r), ω ∈ (c ⟨k, Nat.lt_succ_of_le hk⟩).1.1 →
        ∃ i : Fin r, ω ∈ E i := by
      intro k
      induction k with
      | zero =>
        intro _ h0
        exact absurd h0 hbot_f
      | succ k ih =>
        intro hk hsk
        have hk_lt : k < r := Nat.lt_of_succ_le hk
        let ik : Fin r := ⟨k, hk_lt⟩
        by_cases hprev : ω ∈ (c ik.castSucc).1.1
        · exact ih (Nat.le_of_lt hk_lt) hprev
        · exact ⟨ik, hsk, hprev⟩
    exact hind r le_rfl htop_t
  let mL := MeasurableSpace.generateFrom (Set.range (fun x : L ↦ (x.1 : Set Ω)))
  let mE := MeasurableSpace.generateFrom (Set.range E)
  have hm_eq : mL = mE := by
    refine le_antisymm (MeasurableSpace.generateFrom_le ?_) (MeasurableSpace.generateFrom_le ?_)
    · rintro _ ⟨x, rfl⟩
      dsimp only
      let Sx : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ c i.succ ≤ c i.castSucc ⊔ x
      have hx_eq : (x.1 : Set Ω) = ⋃ i ∈ Sx, E i := by
        ext ω
        simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop, Sx]
        refine ⟨fun hωx ↦ ?_, ?_⟩
        · obtain ⟨i, hωi⟩ := Set.mem_iUnion.mp (hunion.symm ▸ Set.mem_univ ω)
          refine ⟨i, ?_, hωi⟩
          let z : L := c i.castSucc ⊔ (c i.succ ⊓ x)
          have hne1 : c i.castSucc ≠ z := fun h ↦
            hωi.2 (h ▸ Or.inr ⟨hωi.1, hωx⟩)
          have hz_eq : z = c i.succ :=
            ((covBy_iff_lt_and_eq_or_eq.mp (hcov i)).2 z le_sup_left
              (sup_le (hcov i).le inf_le_left)).resolve_left (fun h ↦ hne1 h.symm)
          calc c i.succ = c i.castSucc ⊔ (c i.succ ⊓ x) := hz_eq.symm
            _ ≤ c i.castSucc ⊔ x := sup_le_sup_left inf_le_right _
        · rintro ⟨i, hle, hω1, hω0⟩
          rcases hle hω1 with hprev | hx
          · exact absurd hprev hω0
          · exact hx
      rw [hx_eq]
      exact Finset.measurableSet_biUnion Sx fun i _ ↦
        MeasurableSpace.measurableSet_generateFrom ⟨i, rfl⟩
    · rintro _ ⟨i, rfl⟩
      exact (@MeasurableSpace.measurableSet_generateFrom Ω
          (Set.range (fun x : L ↦ (x.1 : Set Ω))) _ ⟨c i.succ, rfl⟩).diff
        (@MeasurableSpace.measurableSet_generateFrom Ω
          (Set.range (fun x : L ↦ (x.1 : Set Ω))) _ ⟨c i.castSucc, rfl⟩)
  have hmE : mE ≤ m₀ := hm_eq ▸ hm
  have htrim_eq : klDiv (μ.trim hm) (ν.trim hm) = klDiv (μ.trim hmE) (ν.trim hmE) := by
    dsimp only [mL] at hm_eq
    revert hm
    rw [hm_eq]
    intro _
    rfl
  dsimp only
  rw [@finDistribLatticeKLDiv_eq_chain L _ instBdd _ _ _ hμ_val hν_val
    (measure_ne_top μ _) (measure_ne_top ν _) r c hc0 hcr hcov,
    chainKLDiv_def, htrim_eq]
  have hμE : ∀ i : Fin r, μ (c i.succ).1 - μ (c i.castSucc).1 = μ (E i) := fun i ↦
    (measure_sdiff (hcov i).le (c i.castSucc).1.2.nullMeasurableSet (measure_ne_top μ _)).symm
  have hνE : ∀ i : Fin r, ν (c i.succ).1 - ν (c i.castSucc).1 = ν (E i) := fun i ↦
    (measure_sdiff (hcov i).le (c i.castSucc).1.2.nullMeasurableSet (measure_ne_top ν _)).symm
  simp_rw [hμE, hνE]
  by_cases hac : ∀ i : Fin r, ν (E i) = 0 → μ (E i) = 0
  · rw [@klDiv_trim_generateFrom_partition_eq_sum_klFun Ω m₀ _ _ E hEm hdisj hunion hmE μ ν _ _ hac]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hν0 : ν (E i) = 0
    · simp [hν0, hac i hν0]
    · rw [ennrealScalarKLDiv_of_ne_top (measure_ne_top μ _) (measure_ne_top ν _) hν0,
        mul_comm ((ν _).toReal),
        ENNReal.ofReal_mul' ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (measure_ne_top ν _)]
      rfl
  · push Not at hac
    obtain ⟨i₀, hν0, hμ0⟩ := hac
    have hnot_ac : ¬ μ.trim hmE ≪ ν.trim hmE := fun h ↦ by
      have hm_i : MeasurableSet[mE] (E i₀) :=
        MeasurableSpace.measurableSet_generateFrom ⟨i₀, rfl⟩
      have h0 : μ (E i₀) = 0 := by
        rw [← trim_measurableSet_eq hmE hm_i]
        exact h (by rwa [trim_measurableSet_eq hmE hm_i])
      exact hμ0 h0
    rw [klDiv_of_not_ac hnot_ac]
    have hterm_top : ennrealScalarKLDiv (μ (E i₀)) (ν (E i₀)) = ⊤ := by
      rw [ennrealScalarKLDiv_def, ite_eq_right (by simp [hμ0, hν0]),
        ite_eq_left (Or.inr (Or.inr hν0))]
    exact top_le_iff.mp (hterm_top ▸ Finset.single_le_sum
      (f := fun i : Fin r ↦ ennrealScalarKLDiv (μ (E i)) (ν (E i)))
      (fun _ _ ↦ bot_le) (Finset.mem_univ i₀))

private lemma finDistribLatticeKLDiv_congr_orderIso {L₁ L₂ : Type*}
    [DistribLattice L₁] [OrderBot L₁] [Finite L₁]
    [DistribLattice L₂] [OrderBot L₂] [Finite L₂]
    (e : L₁ ≃o L₂) (μ ν : L₂ → ℝ≥0∞) :
    finDistribLatticeKLDiv (fun x ↦ μ (e x)) (fun x ↦ ν (e x)) =
      finDistribLatticeKLDiv μ ν := by
  classical
  let _ : Fintype L₁ := Fintype.ofFinite L₁
  let _ : Fintype L₂ := Fintype.ofFinite L₂
  simp only [finDistribLatticeKLDiv_def, irredIncrement_def]
  refine Fintype.sum_equiv e.supIrredCongr _ _ fun s ↦ ?_
  have hcov : irredLowerCover (e s.1) = e (irredLowerCover s.1) := by
    refine (eq_irredLowerCover_of_covBy (e.supIrred_iff.mpr s.2)
      ⟨e.lt_iff_lt.mpr (irredLowerCover_covBy s.2).lt, fun y h1 h2 ↦ ?_⟩).symm
    exact (irredLowerCover_covBy s.2).2 (by simpa using e.symm.lt_iff_lt.mpr h1)
      (by simpa using e.symm.lt_iff_lt.mpr h2)
  simp [hcov]

private lemma sum_irredIncrement_filter_le {L : Type*} [DistribLattice L] [OrderBot L] [Finite L]
    [Fintype {j : L // SupIrred j}] [DecidableRel (· ≤ · : L → L → Prop)]
    {ρ : L → ℝ≥0∞} (hρ : IsExtendedValuation ρ) (hρ_fin : ∀ x : L, ρ x ≠ ⊤) (x : L) :
    (Finset.univ.filter fun j : {j : L // SupIrred j} ↦ j.1 ≤ x).sum
      (fun j ↦ irredIncrement ρ j.1) = ρ x := by
  classical
  let J := {j : L // SupIrred j}
  let e := OrderIso.lowerSetSupIrredOfFinite L
  have hmain : ∀ (n : ℕ) (y : L),
      (Finset.univ.filter fun j : J ↦ j.1 ≤ y).card = n →
      (Finset.univ.filter fun j : J ↦ j.1 ≤ y).sum (fun j ↦ irredIncrement ρ j.1) = ρ y := by
    intro n
    induction n with
    | zero =>
      intro y hy
      have hS_empty : (Finset.univ.filter fun j : J ↦ j.1 ≤ y) = ∅ := Finset.card_eq_zero.mp hy
      have he_bot : e y = ⊥ := by
        apply SetLike.coe_injective
        ext j
        have hmem : j ∉ Finset.univ.filter (fun i : J ↦ i.1 ≤ y) := by
          rw [hS_empty]; exact Finset.notMem_empty j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        simp [e, LowerSet.coe_bot, hmem]
      have hy_bot : y = ⊥ :=
        e.injective (he_bot.trans (OrderIso.lowerSetSupIrredOfFinite_bot L).symm)
      rw [hS_empty, Finset.sum_empty, hy_bot, hρ.bot_eq_zero]
    | succ k ih =>
      intro y hy
      let S : Finset J := Finset.univ.filter fun j : J ↦ j.1 ≤ y
      have hcard_S : S.card = k + 1 := hy
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨j₀, hj₀S, hj₀_max⟩ := Finset.exists_maximal hS_ne
      have hj₀y : j₀.1 ≤ y := (Finset.mem_filter.mp hj₀S).2
      let I' : LowerSet J :=
        { carrier := {j : J | j.1 ≤ y ∧ j ≠ j₀}
          lower' := fun {a b} hba ⟨hay, haj⟩ ↦ ⟨le_trans (a := b.1) hba hay, fun hbj₀ ↦ by
            have haS : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hay⟩
            have hja : j₀ ≤ a := hbj₀ ▸ hba
            exact haj (le_antisymm (hj₀_max haS hja) hja)⟩ }
      let y' : L := e.symm I'
      have hy'_I' : e y' = I' := e.apply_symm_apply I'
      have hj_le_y' : ∀ j : J, j.1 ≤ y' ↔ j.1 ≤ y ∧ j ≠ j₀ := fun j ↦ by
        change j ∈ e y' ↔ j ∈ I'
        rw [hy'_I']
      have hS'_eq : (Finset.univ.filter fun j : J ↦ j.1 ≤ y') = S.erase j₀ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, S,
          hj_le_y', and_comm]
      have hcard' : (Finset.univ.filter fun j : J ↦ j.1 ≤ y').card = k := by
        rw [hS'_eq, Finset.card_erase_of_mem hj₀S, hcard_S]
        omega
      have hIH := ih y' hcard'
      have hsum_eq : S.sum (fun j ↦ irredIncrement ρ j.1) = irredIncrement ρ j₀.1 + ρ y' := by
        rw [← Finset.insert_erase hj₀S, Finset.sum_insert (Finset.notMem_erase j₀ S),
          ← hS'_eq, hIH]
      have hsup_eq : y' ⊔ j₀.1 = y := by
        apply e.injective
        apply SetLike.coe_injective
        ext j
        rw [OrderIso.lowerSetSupIrredOfFinite_sup, LowerSet.coe_sup]
        simp only [Set.mem_union, SetLike.mem_coe, OrderIso.mem_lowerSetSupIrredOfFinite_iff, e]
        rw [hj_le_y']
        exact ⟨by rintro (⟨hjy, _⟩ | hjj₀); exacts [hjy, hjj₀.trans hj₀y], fun hjy ↦ by
          by_cases heq : j = j₀
          · exact Or.inr (heq ▸ le_rfl)
          · exact Or.inl ⟨hjy, heq⟩⟩
      have hinf_eq : y' ⊓ j₀.1 = irredLowerCover j₀.1 := by
        apply e.injective
        apply SetLike.coe_injective
        ext j
        rw [OrderIso.lowerSetSupIrredOfFinite_inf, LowerSet.coe_inf]
        simp only [Set.mem_inter_iff, SetLike.mem_coe, OrderIso.mem_lowerSetSupIrredOfFinite_iff,
          e]
        rw [hj_le_y', irredLowerCover_eq_uniqueCover j₀.2, ← j₀.2.lt_iff_le_uniqueCover]
        constructor
        · rintro ⟨⟨_, hne⟩, hle⟩
          exact lt_of_le_of_ne hle (fun hval ↦ hne (Subtype.ext hval))
        · intro hlt
          exact ⟨⟨hlt.le.trans hj₀y, fun heq ↦ hlt.ne (congrArg Subtype.val heq)⟩, hlt.le⟩
      have hy'_le_y : y' ≤ y := by
        rw [← hsup_eq]
        exact le_sup_left
      have hmod : ρ y' + ρ j₀.1 = ρ (irredLowerCover j₀.1) + ρ y := by
        rw [← hinf_eq, ← hsup_eq]
        exact hρ.modular y' j₀.1
      have hinc : irredIncrement ρ j₀.1 = ρ y - ρ y' := by
        rw [irredIncrement_def]
        exact ennreal_tsub_eq_tsub_of_add_eq
          (hρ.monotone (irredLowerCover_covBy j₀.2).le)
          (hρ.monotone hy'_le_y)
          (hρ_fin j₀.1) (hρ_fin y) hmod.symm
      rw [hsum_eq, hinc, tsub_add_cancel_of_le (hρ.monotone hy'_le_y)]
  exact hmain (Finset.univ.filter fun j : J ↦ j.1 ≤ x).card x rfl

private lemma klDiv_trim_eq_of_eq {α : Type*} {m₁ m₂ : MeasurableSpace α}
    (heq : m₁ = m₂) (hm : m₁ ≤ m₂) (μ ν : @Measure α m₂) :
    @klDiv α m₁ (μ.trim hm) (ν.trim hm) = @klDiv α m₂ μ ν := by
  subst heq
  simp [trim_eq_self]

/-- **Corollary 8 (abstract finite distributive lattice)** (`RadonArXiv.tex` lines 405–407):
any pair of finite extended valuations $\mu, \nu$ on a finite distributive lattice $L$ with
bottom extends to finite measures $\mu_{\mathrm{ext}}, \nu_{\mathrm{ext}}$ on the
$\sigma$-algebra on the join-irreducibles $J(L)$ generated by the principal ideals
$\{j \in J(L) \mid j \le x\}$, so that $D(\mu \Vert \nu)$ coincides with
`InformationTheory.klDiv` between $\mu_{\mathrm{ext}}$ and $\nu_{\mathrm{ext}}$. -/
theorem exists_measure_extension_finDistribLatticeKLDiv_eq_klDiv
    {L : Type*} [DistribLattice L] [OrderBot L] [Finite L] {μ ν : L → ℝ≥0∞}
    (hμ : IsExtendedValuation μ) (hν : IsExtendedValuation ν)
    (hμ_fin : ∀ x : L, μ x ≠ ⊤) (hν_fin : ∀ x : L, ν x ≠ ⊤) :
    let J := {j : L // SupIrred j}
    let mL : MeasurableSpace J :=
      MeasurableSpace.generateFrom (Set.range fun x : L ↦ {j : J | j.1 ≤ x})
    ∃ μ_ext ν_ext : @Measure J mL,
      @IsFiniteMeasure J mL μ_ext ∧ @IsFiniteMeasure J mL ν_ext ∧
      (∀ x : L, μ_ext {j : J | j.1 ≤ x} = μ x) ∧
      (∀ x : L, ν_ext {j : J | j.1 ≤ x} = ν x) ∧
      finDistribLatticeKLDiv μ ν = @klDiv J mL μ_ext ν_ext := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  let J := {j : L // SupIrred j}
  let gens : Set (Set J) := Set.range fun x : L ↦ {j : J | j.1 ≤ x}
  let mL : MeasurableSpace J := MeasurableSpace.generateFrom gens
  let _ : MeasurableSpace J := mL
  have hsing : ∀ j : J, MeasurableSet ({j} : Set J) := fun j ↦ by
    have hset : ({j} : Set J) =
        {i : J | i.1 ≤ j.1} \ {i : J | i.1 ≤ irredLowerCover j.1} := by
      ext i
      simp only [Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq,
        irredLowerCover_eq_uniqueCover j.2, ← j.2.lt_iff_le_uniqueCover]
      refine ⟨fun h ↦ h ▸ ⟨le_rfl, lt_irrefl _⟩, fun ⟨hle, hnlt⟩ ↦ ?_⟩
      by_contra hne
      exact hnlt (lt_of_le_of_ne hle fun hval ↦ hne (Subtype.ext hval))
    rw [hset]
    exact (MeasurableSpace.measurableSet_generateFrom (Set.mem_range.mpr ⟨j.1, rfl⟩)).diff
      (MeasurableSpace.measurableSet_generateFrom (Set.mem_range.mpr ⟨irredLowerCover j.1, rfl⟩))
  let _ : MeasurableSingletonClass J := ⟨hsing⟩
  let mkExt : (L → ℝ≥0∞) → Measure J := fun ρ ↦
    Measure.sum (fun j : J ↦ irredIncrement ρ j.1 • Measure.dirac j)
  have hmk_fin : ∀ {ρ : L → ℝ≥0∞}, (∀ x : L, ρ x ≠ ⊤) → IsFiniteMeasure (mkExt ρ) := by
    intro ρ hρ_fin
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [smul_apply, Measure.dirac_apply _ Set.univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.sum_lt_top.mpr fun j _ ↦
      lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top (hρ_fin j.1) tsub_le_self)
  have hmk_eval : ∀ {ρ : L → ℝ≥0∞}, IsExtendedValuation ρ → (∀ x : L, ρ x ≠ ⊤) →
      ∀ x : L, mkExt ρ {j : J | j.1 ≤ x} = ρ x := by
    intro ρ hρ hρ_fin x
    have hs_meas : MeasurableSet {j : J | j.1 ≤ x} :=
      MeasurableSpace.measurableSet_generateFrom (Set.mem_range.mpr ⟨x, rfl⟩)
    rw [Measure.sum_apply _ hs_meas, tsum_fintype]
    simp only [smul_apply, Measure.dirac_apply, smul_eq_mul, Set.indicator_apply,
      Pi.one_apply, mul_ite, mul_one, mul_zero, Set.mem_ofPred_eq]
    rw [← Finset.sum_filter]
    exact sum_irredIncrement_filter_le hρ hρ_fin x
  let μ_ext := mkExt μ
  let ν_ext := mkExt ν
  have _ : IsFiniteMeasure μ_ext := hmk_fin hμ_fin
  have _ : IsFiniteMeasure ν_ext := hmk_fin hν_fin
  have hμ_ext : ∀ x : L, μ_ext {j : J | j.1 ≤ x} = μ x := hmk_eval hμ hμ_fin
  have hν_ext : ∀ x : L, ν_ext {j : J | j.1 ≤ x} = ν x := hmk_eval hν hν_fin
  let S := {s : Set J // MeasurableSet s}
  let φ : L → S := fun x ↦
    ⟨{j : J | j.1 ≤ x}, MeasurableSpace.measurableSet_generateFrom (Set.mem_range.mpr ⟨x, rfl⟩)⟩
  have hφ_le : ∀ {x y : L}, φ x ≤ φ y ↔ x ≤ y := fun {x y} ↦ by
    change {j : J | j.1 ≤ x} ⊆ {j : J | j.1 ≤ y} ↔ x ≤ y
    exact ⟨fun h ↦ le_iff_forall_supIrred.mpr fun j hj hjx ↦ h (a := (⟨j, hj⟩ : J)) hjx,
      fun hxy _ hjx ↦ hjx.trans hxy⟩
  have hφ_inj : Function.Injective φ := fun x y hxy ↦
    le_antisymm (hφ_le.mp hxy.le) (hφ_le.mp hxy.ge)
  have hφ_sup : ∀ x y : L, φ (x ⊔ y) = φ x ⊔ φ y := fun x y ↦ by
    apply Subtype.ext
    ext j
    exact ⟨(supIrred_iff_ne_bot_and_le_sup_or.mp j.2).2 x y,
      fun h ↦ h.elim (fun h1 ↦ h1.trans le_sup_left) (fun h2 ↦ h2.trans le_sup_right)⟩
  have hφ_inf : ∀ x y : L, φ (x ⊓ y) = φ x ⊓ φ y := fun x y ↦ by
    apply Subtype.ext
    ext j
    exact le_inf_iff
  let topL : L := Finset.univ.sup id
  have hφ_bot : φ ⊥ = ⊥ := by
    apply Subtype.ext
    ext j
    change j.1 ≤ ⊥ ↔ False
    simp [not_isMin_iff_ne_bot.mp j.2.1]
  have hφ_top : φ topL = ⊤ := by
    apply Subtype.ext
    ext j
    change j.1 ≤ topL ↔ True
    exact iff_true_intro (Finset.le_sup (f := id) (Finset.mem_univ j.1))
  let K : Sublattice S :=
    { carrier := Set.range φ
      supClosed' := by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨x ⊔ y, hφ_sup x y⟩
      infClosed' := by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨x ⊓ y, hφ_inf x y⟩ }
  have hbotK : ⊥ ∈ K := ⟨⊥, hφ_bot⟩
  have htopK : ⊤ ∈ K := ⟨topL, hφ_top⟩
  let e : L ≃o K :=
    { toFun := fun x ↦ ⟨φ x, x, rfl⟩
      invFun := fun k ↦ k.2.choose
      left_inv := fun x ↦ hφ_inj (⟨x, rfl⟩ : ∃ y, φ y = φ x).choose_spec
      right_inv := fun k ↦ Subtype.ext k.2.choose_spec
      map_rel_iff' := fun {x y} ↦ hφ_le }
  have hfinK : Finite K := Finite.of_equiv L e.toEquiv
  let instBotK : OrderBot K := { bot := ⟨⊥, hbotK⟩, bot_le := fun x ↦ bot_le (a := x.1) }
  let mK : MeasurableSpace J := MeasurableSpace.generateFrom (Set.range (fun k : K ↦ (k.1 : Set J)))
  have hm_eq : mK = mL := by
    apply congrArg MeasurableSpace.generateFrom
    ext s
    simp only [Set.mem_range]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k.2.choose, hk ▸ congrArg Subtype.val k.2.choose_spec⟩,
      fun ⟨x, hx⟩ ↦ ⟨⟨φ x, x, rfl⟩, hx⟩⟩
  have hm_le : mK ≤ mL := le_of_eq hm_eq
  refine ⟨μ_ext, ν_ext, ‹_›, ‹_›, hμ_ext, hν_ext, ?_⟩
  have hcongr : finDistribLatticeKLDiv μ ν =
      @finDistribLatticeKLDiv K _ instBotK hfinK
        (fun k : K ↦ μ_ext k.1.1) (fun k : K ↦ ν_ext k.1.1) := by
    rw [← @finDistribLatticeKLDiv_congr_orderIso L K _ _ _ _ instBotK hfinK e
      (fun k : K ↦ μ_ext k.1.1) (fun k : K ↦ ν_ext k.1.1)]
    congr 1
    · funext x; exact (hμ_ext x).symm
    · funext x; exact (hν_ext x).symm
  rw [hcongr]
  have hsub := @finDistribLatticeKLDiv_eq_klDiv J mL K hfinK hbotK htopK hm_le μ_ext ν_ext _ _
  dsimp only at hsub
  rw [hsub]
  exact klDiv_trim_eq_of_eq hm_eq hm_le μ_ext ν_ext

private def chainAppend {L : Type*} {r₁ r₂ : ℕ}
    (c₁ : Fin (r₁ + 1) → L) (c₂ : Fin (r₂ + 1) → L) : Fin (r₁ + r₂ + 1) → L :=
  fun i ↦
    if h : (i : ℕ) ≤ r₁ then c₁ ⟨i, Nat.lt_succ_of_le h⟩
    else c₂ ⟨(i : ℕ) - r₁, by omega⟩

private lemma chainAppend_zero {L : Type*} {r₁ r₂ : ℕ}
    (c₁ : Fin (r₁ + 1) → L) (c₂ : Fin (r₂ + 1) → L) :
    chainAppend c₁ c₂ 0 = c₁ 0 :=
  dite_eq_left (Nat.zero_le r₁)

private lemma chainAppend_last {L : Type*} {r₁ r₂ : ℕ}
    (c₁ : Fin (r₁ + 1) → L) (c₂ : Fin (r₂ + 1) → L) (heq : c₁ (Fin.last r₁) = c₂ 0) :
    chainAppend c₁ c₂ (Fin.last (r₁ + r₂)) = c₂ (Fin.last r₂) := by
  dsimp [chainAppend]
  split_ifs with h
  · have hr₂ : r₂ = 0 := by omega
    subst hr₂
    exact heq
  · congr 1
    ext
    dsimp
    omega

private lemma chainAppend_covBy {L : Type*} [PartialOrder L] {r₁ r₂ : ℕ}
    {c₁ : Fin (r₁ + 1) → L} {c₂ : Fin (r₂ + 1) → L} (heq : c₁ (Fin.last r₁) = c₂ 0)
    (h₁ : ∀ i : Fin r₁, c₁ i.castSucc ⋖ c₁ i.succ)
    (h₂ : ∀ i : Fin r₂, c₂ i.castSucc ⋖ c₂ i.succ) :
    ∀ i : Fin (r₁ + r₂), chainAppend c₁ c₂ i.castSucc ⋖ chainAppend c₁ c₂ i.succ := by
  intro i
  dsimp [chainAppend]
  by_cases hlt : (i : ℕ) < r₁
  · have hle1 : (i : ℕ) ≤ r₁ := Nat.le_of_lt hlt
    have hle2 : (i : ℕ) + 1 ≤ r₁ := hlt
    rw [dite_eq_left hle1, dite_eq_left hle2]
    exact h₁ ⟨i, hlt⟩
  · by_cases heq_idx : (i : ℕ) = r₁
    · have hle1 : (i : ℕ) ≤ r₁ := Nat.le_of_eq heq_idx
      have hnle2 : ¬ ((i : ℕ) + 1 ≤ r₁) := by omega
      rw [dite_eq_left hle1, dite_eq_right hnle2]
      have hleft : (⟨(i : ℕ), Nat.lt_succ_of_le hle1⟩ : Fin (r₁ + 1)) = Fin.last r₁ :=
        Fin.ext heq_idx
      have hr₂_pos : 0 < r₂ := by omega
      have hright : (⟨(i : ℕ) + 1 - r₁, by omega⟩ : Fin (r₂ + 1)) =
          (⟨0, hr₂_pos⟩ : Fin r₂).succ := by
        ext; dsimp; omega
      rw [hleft, heq, hright]
      exact h₂ ⟨0, hr₂_pos⟩
    · have hnle1 : ¬ ((i : ℕ) ≤ r₁) := by omega
      have hnle2 : ¬ ((i : ℕ) + 1 ≤ r₁) := by omega
      rw [dite_eq_right hnle1, dite_eq_right hnle2]
      let k : Fin r₂ := ⟨(i : ℕ) - r₁, by omega⟩
      have hleft : (⟨(i : ℕ) - r₁, by omega⟩ : Fin (r₂ + 1)) = k.castSucc := rfl
      have hright : (⟨(i : ℕ) + 1 - r₁, by omega⟩ : Fin (r₂ + 1)) = k.succ := by
        ext; dsimp [k]; omega
      rw [hleft, hright]
      exact h₂ k

private lemma chainKLDiv_chainAppend {L : Type*} (μ ν : L → ℝ≥0∞) {r₁ r₂ : ℕ}
    (c₁ : Fin (r₁ + 1) → L) (c₂ : Fin (r₂ + 1) → L) (heq : c₁ (Fin.last r₁) = c₂ 0) :
    chainKLDiv μ ν (chainAppend c₁ c₂) = chainKLDiv μ ν c₁ + chainKLDiv μ ν c₂ := by
  rw [chainKLDiv_def, chainKLDiv_def, chainKLDiv_def, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [chainAppend, Fin.castAdd]
    rw [dite_eq_left (Nat.le_of_lt i.2), dite_eq_left (Nat.succ_le_of_lt i.2)]
    rfl
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk0 : (k : ℕ) = 0
    · dsimp [chainAppend]
      have hle1 : r₁ + (k : ℕ) ≤ r₁ := by omega
      have hnle2 : ¬ (r₁ + (k : ℕ) + 1 ≤ r₁) := by omega
      rw [dite_eq_left hle1, dite_eq_right hnle2]
      have h1 : (⟨r₁ + (k : ℕ), Nat.lt_succ_of_le hle1⟩ : Fin (r₁ + 1)) = Fin.last r₁ := by
        ext; dsimp; omega
      have h2 : (⟨r₁ + (k : ℕ) + 1 - r₁, by omega⟩ : Fin (r₂ + 1)) = k.succ := by
        ext; dsimp; omega
      have hk_cast : k.castSucc = 0 := Fin.ext hk0
      rw [h1, heq, ← hk_cast, h2]
    · dsimp [chainAppend]
      have hnle1 : ¬ (r₁ + (k : ℕ) ≤ r₁) := by omega
      have hnle2 : ¬ (r₁ + (k : ℕ) + 1 ≤ r₁) := by omega
      rw [dite_eq_right hnle1, dite_eq_right hnle2]
      have h1 : (⟨r₁ + (k : ℕ) - r₁, by omega⟩ : Fin (r₂ + 1)) = k.castSucc := by
        ext; dsimp; omega
      have h2 : (⟨r₁ + (k : ℕ) + 1 - r₁, by omega⟩ : Fin (r₂ + 1)) = k.succ := by
        ext; dsimp; omega
      rw [h1, h2]

private lemma chainKLDiv_eq_first_of_eq_after {L : Type*} (μ ν : L → ℝ≥0∞)
    {s : ℕ} (q : Fin (s + 2) → L)
    (hμ : ∀ k : Fin (s + 2), 1 ≤ (k : ℕ) → μ (q k) = μ (q 1))
    (hν : ∀ k : Fin (s + 2), 1 ≤ (k : ℕ) → ν (q k) = ν (q 1)) :
    chainKLDiv μ ν q = ennrealScalarKLDiv (μ (q 1) - μ (q 0)) (ν (q 1) - ν (q 0)) := by
  rw [chainKLDiv_def, Fin.sum_univ_succ]
  have htail : ∑ i : Fin s,
      ennrealScalarKLDiv (μ (q i.succ.succ) - μ (q i.succ.castSucc))
        (ν (q i.succ.succ) - ν (q i.succ.castSucc)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h1 : 1 ≤ (i.succ.succ : ℕ) := by simp
    have h2 : 1 ≤ (i.succ.castSucc : ℕ) := by simp
    rw [hμ _ h1, hμ _ h2, hν _ h1, hν _ h2, tsub_self, tsub_self, ennrealScalarKLDiv_self]
  rw [htail, add_zero]
  rfl

private lemma chainKLDiv_diamond_branch {L : Type*} [Lattice L] [BoundedOrder L]
    {μ ν : L → ℝ≥0∞} (hμ : IsExtendedValuation μ) (hν : IsExtendedValuation ν)
    (hμ_top : μ ⊤ ≠ ⊤) (hν_top : ν ⊤ ≠ ⊤)
    {u v : L} (hcov_u : u ⋖ ⊤) (hcov_v : v ⋖ ⊤) (huv : u ≠ v)
    {s : ℕ} (q : Fin (s + 1) → L)
    (hq0 : q 0 = u ⊓ v) (hqs : q (Fin.last s) = u) (hcovq : ∀ i : Fin s, q i.castSucc ⋖ q i.succ) :
    chainKLDiv μ ν q = ennrealScalarKLDiv (μ ⊤ - μ v) (ν ⊤ - ν v) := by
  have huv_sup : u ⊔ v = ⊤ := by
    refine ((covBy_iff_lt_and_eq_or_eq.mp hcov_u).2 (u ⊔ v) le_sup_left le_top).resolve_left
      fun hsup ↦ huv ?_
    have hvu : v ≤ u := sup_eq_left.mp hsup
    exact ((covBy_iff_lt_and_eq_or_eq.mp hcov_v).2 u hvu hcov_u.le).resolve_right hcov_u.ne
  have hmod_uv_μ : μ u + μ v = μ (u ⊓ v) + μ ⊤ := by
    rw [← huv_sup]
    exact hμ.modular u v
  have hmod_uv_ν : ν u + ν v = ν (u ⊓ v) + ν ⊤ := by
    rw [← huv_sup]
    exact hν.modular u v
  cases s with
  | zero =>
    exfalso
    have hcu : u ⊓ v = u := hq0.symm.trans hqs
    have huv_le : u ≤ v := hcu ▸ inf_le_right
    exact huv (((covBy_iff_lt_and_eq_or_eq.mp hcov_u).2 v huv_le hcov_v.le).resolve_right
      hcov_v.ne).symm
  | succ s₁ =>
    let u₁ : L := q (0 : Fin (s₁ + 1)).succ
    have hcov_cu₁ : u ⊓ v ⋖ u₁ := by
      have h0 : q 0 ⋖ u₁ := hcovq 0
      rwa [hq0] at h0
    have hq_mono : Monotone q := monotone_of_covBy_succ hcovq
    have hu₁_le_u : u₁ ≤ u := hqs ▸ hq_mono (Fin.le_last _)
    have hu₁_inf_v : u₁ ⊓ v = u ⊓ v :=
      le_antisymm (inf_le_inf_right v hu₁_le_u) (le_inf hcov_cu₁.le inf_le_right)
    have hu₁_sup_v : u₁ ⊔ v = ⊤ := by
      refine ((covBy_iff_lt_and_eq_or_eq.mp hcov_v).2 (u₁ ⊔ v) le_sup_right le_top).resolve_left
        fun hsup ↦ ?_
      have hu₁_le_v : u₁ ≤ v := sup_eq_right.mp hsup
      exact not_lt_of_ge (le_inf le_rfl hu₁_le_v : u₁ ≤ u₁ ⊓ v) (hu₁_inf_v ▸ hcov_cu₁.lt)
    have hmod_u₁_μ : μ u₁ + μ v = μ (u ⊓ v) + μ ⊤ := by
      rw [← hu₁_inf_v, ← hu₁_sup_v]
      exact hμ.modular u₁ v
    have hmod_u₁_ν : ν u₁ + ν v = ν (u ⊓ v) + ν ⊤ := by
      rw [← hu₁_inf_v, ← hu₁_sup_v]
      exact hν.modular u₁ v
    have hμ_u₁_eq : μ u₁ = μ u :=
      (ENNReal.add_left_inj (ne_top_of_le_ne_top hμ_top (hμ.monotone le_top))).mp
        (hmod_u₁_μ.trans hmod_uv_μ.symm)
    have hν_u₁_eq : ν u₁ = ν u :=
      (ENNReal.add_left_inj (ne_top_of_le_ne_top hν_top (hν.monotone le_top))).mp
        (hmod_u₁_ν.trans hmod_uv_ν.symm)
    have hμ_const : ∀ k : Fin (s₁ + 2), 1 ≤ (k : ℕ) → μ (q k) = μ (q 1) := by
      intro k hk
      refine le_antisymm ?_ (hμ.monotone (hq_mono (show (1 : Fin (s₁ + 2)) ≤ k from hk)))
      exact (hμ.monotone (hqs ▸ hq_mono (Fin.le_last k))).trans_eq hμ_u₁_eq.symm
    have hν_const : ∀ k : Fin (s₁ + 2), 1 ≤ (k : ℕ) → ν (q k) = ν (q 1) := by
      intro k hk
      refine le_antisymm ?_ (hν.monotone (hq_mono (show (1 : Fin (s₁ + 2)) ≤ k from hk)))
      exact (hν.monotone (hqs ▸ hq_mono (Fin.le_last k))).trans_eq hν_u₁_eq.symm
    rw [chainKLDiv_eq_first_of_eq_after μ ν q hμ_const hν_const]
    change ennrealScalarKLDiv (μ u₁ - μ (q 0)) (ν u₁ - ν (q 0)) = _
    rw [hq0, hμ_u₁_eq, hν_u₁_eq]
    have hsub_μ : μ u - μ (u ⊓ v) = μ ⊤ - μ v :=
      ennreal_tsub_eq_tsub_of_add_eq (hμ.monotone inf_le_left) (hμ.monotone le_top)
        (ne_top_of_le_ne_top hμ_top (hμ.monotone le_top)) hμ_top
        (by rw [add_comm (μ v)]; exact hmod_uv_μ.symm)
    have hsub_ν : ν u - ν (u ⊓ v) = ν ⊤ - ν v :=
      ennreal_tsub_eq_tsub_of_add_eq (hν.monotone inf_le_left) (hν.monotone le_top)
        (ne_top_of_le_ne_top hν_top (hν.monotone le_top)) hν_top
        (by rw [add_comm (ν v)]; exact hmod_uv_ν.symm)
    rw [hsub_μ, hsub_ν]

/-- **Proposition 9** (`RadonArXiv.tex` lines 409–447): in any finite lattice $L$ with finite
extended valuations $\mu, \nu$, all maximal chains from $\bot$ to $\top$ have the same chain
information divergence. -/
theorem finLattice_chainKLDiv_invariant {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {μ ν : L → ℝ≥0∞} (hμ : IsExtendedValuation μ) (hν : IsExtendedValuation ν)
    (hμ_top : μ ⊤ ≠ ⊤) (hν_top : ν ⊤ ≠ ⊤)
    {m n : ℕ} (a : Fin (m + 1) → L) (b : Fin (n + 1) → L)
    (ha0 : a 0 = ⊥) (ham : a (Fin.last m) = ⊤) (hcova : ∀ i : Fin m, a i.castSucc ⋖ a i.succ)
    (hb0 : b 0 = ⊥) (hbn : b (Fin.last n) = ⊤) (hcovb : ∀ i : Fin n, b i.castSucc ⋖ b i.succ) :
    chainKLDiv μ ν a = chainKLDiv μ ν b := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  have hstrong : ∀ (N : ℕ) (L : Type _) [Lattice L] [BoundedOrder L] [Finite L],
      let _ : Fintype L := Fintype.ofFinite L
      Fintype.card L ≤ N →
      ∀ {μ ν : L → ℝ≥0∞}, IsExtendedValuation μ → IsExtendedValuation ν →
        μ ⊤ ≠ ⊤ → ν ⊤ ≠ ⊤ →
        ∀ {m n : ℕ} (a : Fin (m + 1) → L) (b : Fin (n + 1) → L),
          a 0 = ⊥ → a (Fin.last m) = ⊤ → (∀ i : Fin m, a i.castSucc ⋖ a i.succ) →
          b 0 = ⊥ → b (Fin.last n) = ⊤ → (∀ i : Fin n, b i.castSucc ⋖ b i.succ) →
          chainKLDiv μ ν a = chainKLDiv μ ν b := by
    intro N
    induction N with
    | zero =>
      intro L _ _ _ _ hcard
      let _ : Fintype L := Fintype.ofFinite L
      have hpos : 0 < Fintype.card L := Fintype.card_pos_iff.mpr ⟨⊥⟩
      omega
    | succ N ih =>
      intro L _ _ _ _ hcard μ ν hμ hν hμ_top hν_top m n a b ha0 ham hcova hb0 hbn hcovb
      let _ : Fintype L := Fintype.ofFinite L
      cases m with
      | zero =>
        have hbot_top : (⊥ : L) = ⊤ := ha0.symm.trans ham
        cases n with
        | zero => simp [chainKLDiv_def]
        | succ n' =>
          exfalso
          have hlt : b 0 < b 1 := (hcovb 0).lt
          rw [hb0, hbot_top] at hlt
          exact not_lt_of_ge le_top hlt
      | succ m' =>
        cases n with
        | zero =>
          have hbot_top : (⊥ : L) = ⊤ := hb0.symm.trans hbn
          exfalso
          have hlt : a 0 < a 1 := (hcova 0).lt
          rw [ha0, hbot_top] at hlt
          exact not_lt_of_ge le_top hlt
        | succ n' =>
          let u : L := a (Fin.last m').castSucc
          let v : L := b (Fin.last n').castSucc
          have hcov_u : u ⋖ ⊤ := by
            have hlast : (Fin.last m').succ = Fin.last (m' + 1) := Fin.ext rfl
            simpa [u, hlast, ham] using hcova (Fin.last m')
          have hcov_v : v ⋖ ⊤ := by
            have hlast : (Fin.last n').succ = Fin.last (n' + 1) := Fin.ext rfl
            simpa [v, hlast, hbn] using hcovb (Fin.last n')
          let c : L := u ⊓ v
          obtain ⟨r₀, p, hp0, hpr, hcovp⟩ := exists_maximal_chain_Icc (bot_le : (⊥ : L) ≤ c)
          obtain ⟨r₁, q₁, hq₁0, hq₁r, hcovq₁⟩ := exists_maximal_chain_Icc (inf_le_left : c ≤ u)
          obtain ⟨r₂, q₂, hq₂0, hq₂r, hcovq₂⟩ := exists_maximal_chain_Icc (inf_le_right : c ≤ v)
          have hprefix_a : ∀ (w : L) (hw_top : w < ⊤) {k : ℕ} (a' : Fin (k + 1) → L)
              (ha'0 : a' 0 = ⊥) (ha'k : a' (Fin.last k) = w)
              (hcova' : ∀ i : Fin k, a' i.castSucc ⋖ a' i.succ)
              {s : ℕ} (q : Fin (s + 1) → L)
              (hq0 : q 0 = c) (hqs : q (Fin.last s) = w)
              (hcovq : ∀ i : Fin s, q i.castSucc ⋖ q i.succ),
              chainKLDiv μ ν a' = chainKLDiv μ ν p + chainKLDiv μ ν q := by
            intro w hw_top k a' ha'0 ha'k hcova' s q hq0 hqs hcovq
            let W := Set.Icc (⊥ : L) w
            have hcard_W : Fintype.card W < Fintype.card L := by
              let emb : W ↪ L := ⟨Subtype.val, Subtype.val_injective⟩
              have hsub : (Finset.univ : Finset W).map emb ⊂ Finset.univ := by
                refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq_f ↦ ?_⟩
                have hmem : (⊤ : L) ∈ (Finset.univ : Finset W).map emb := by
                  rw [heq_f]; exact Finset.mem_univ _
                rw [Finset.mem_map] at hmem
                obtain ⟨z, _, hz⟩ := hmem
                exact not_lt_of_ge (hz ▸ z.2.2) hw_top
              simpa [Finset.card_map] using Finset.card_lt_card hsub
            let instLatW : Lattice W :=
              { sup := fun x y ↦ ⟨x.1 ⊔ y.1, ⟨bot_le, sup_le x.2.2 y.2.2⟩⟩
                le_sup_left := fun _ _ ↦ le_sup_left
                le_sup_right := fun _ _ ↦ le_sup_right
                sup_le := fun _ _ _ h1 h2 ↦ sup_le h1 h2
                inf := fun x y ↦ ⟨x.1 ⊓ y.1, ⟨bot_le, inf_le_left.trans x.2.2⟩⟩
                inf_le_left := fun _ _ ↦ inf_le_left
                inf_le_right := fun _ _ ↦ inf_le_right
                le_inf := fun _ _ _ h1 h2 ↦ le_inf h1 h2 }
            let instBotW : OrderBot W :=
              { bot := ⟨⊥, ⟨le_rfl, bot_le⟩⟩
                bot_le := fun x ↦ x.2.1 }
            let instBddW : BoundedOrder W :=
              { toOrderBot := instBotW
                top := ⟨w, ⟨bot_le, le_rfl⟩⟩
                le_top := fun x ↦ x.2.2 }
            have hμW : @IsExtendedValuation W instLatW instBotW (fun x : W ↦ μ x.1) :=
              ⟨hμ.1, fun _ _ hxy ↦ hμ.monotone hxy, fun x y ↦ hμ.modular x.1 y.1⟩
            have hνW : @IsExtendedValuation W instLatW instBotW (fun x : W ↦ ν x.1) :=
              ⟨hν.1, fun _ _ hxy ↦ hν.monotone hxy, fun x y ↦ hν.modular x.1 y.1⟩
            have hμW_top : μ w ≠ ⊤ := ne_top_of_le_ne_top hμ_top (hμ.monotone le_top)
            have hνW_top : ν w ≠ ⊤ := ne_top_of_le_ne_top hν_top (hν.monotone le_top)
            have ha'_mono : Monotone a' := monotone_of_covBy_succ hcova'
            let aW : Fin (k + 1) → W := fun i ↦
              ⟨a' i, ⟨bot_le, ha'k ▸ ha'_mono (Fin.le_last i)⟩⟩
            let pq := chainAppend p q
            have hpq_cov : ∀ i : Fin (r₀ + s), pq i.castSucc ⋖ pq i.succ :=
              chainAppend_covBy (hpr.trans hq0.symm) hcovp hcovq
            have hpq_mono : Monotone pq := monotone_of_covBy_succ hpq_cov
            have hpq_last : pq (Fin.last (r₀ + s)) = w :=
              (chainAppend_last p q (hpr.trans hq0.symm)).trans hqs
            let pqW : Fin (r₀ + s + 1) → W := fun i ↦
              ⟨pq i, ⟨bot_le, hpq_last ▸ hpq_mono (Fin.le_last i)⟩⟩
            have hcovW_iff : ∀ {x y : W}, (x : L) ⋖ (y : L) →
                @CovBy W instLatW.toPreorder.toLT x y := by
              intro x y hxy
              refine ⟨hxy.lt, fun z hxz hzy ↦ ?_⟩
              exact ((covBy_iff_lt_and_eq_or_eq.mp hxy).2 (z : L) hxz.le hzy.le).elim
                (fun h ↦ hxz.ne (Subtype.ext h.symm)) (fun h ↦ hzy.ne (Subtype.ext h))
            have hcardW_N : @Fintype.card W (Fintype.ofFinite W) ≤ N := by
              rw [Subsingleton.elim (Fintype.ofFinite W) inferInstance]
              omega
            have heqW := ih W hcardW_N hμW hνW hμW_top hνW_top
              aW pqW
              (Subtype.ext ha'0) (Subtype.ext ha'k) (fun i ↦ hcovW_iff (hcova' i))
              (Subtype.ext ((chainAppend_zero p q).trans hp0) : pqW 0 = (⊥ : W))
              (Subtype.ext hpq_last : pqW (Fin.last (r₀ + s)) = (⊤ : W))
              (fun i ↦ hcovW_iff (hpq_cov i))
            change chainKLDiv μ ν a' = chainKLDiv μ ν pq at heqW
            rw [heqW]
            exact chainKLDiv_chainAppend μ ν p q (hpr.trans hq0.symm)
          have ha_split : chainKLDiv μ ν a =
              chainKLDiv μ ν (fun i : Fin (m' + 1) ↦ a i.castSucc) +
                ennrealScalarKLDiv (μ ⊤ - μ u) (ν ⊤ - ν u) := by
            rw [chainKLDiv_def, chainKLDiv_def, Fin.sum_univ_castSucc]
            congr 1
            have hlast : (Fin.last m').succ = Fin.last (m' + 1) := Fin.ext rfl
            simp [u, hlast, ham]
          have hb_split : chainKLDiv μ ν b =
              chainKLDiv μ ν (fun i : Fin (n' + 1) ↦ b i.castSucc) +
                ennrealScalarKLDiv (μ ⊤ - μ v) (ν ⊤ - ν v) := by
            rw [chainKLDiv_def, chainKLDiv_def, Fin.sum_univ_castSucc]
            congr 1
            have hlast : (Fin.last n').succ = Fin.last (n' + 1) := Fin.ext rfl
            simp [v, hlast, hbn]
          rw [ha_split, hb_split,
            hprefix_a u hcov_u.lt (fun i : Fin (m' + 1) ↦ a i.castSucc)
              ha0 rfl (fun i ↦ hcova i.castSucc) (s := r₁) q₁ hq₁0 hq₁r hcovq₁,
            hprefix_a v hcov_v.lt (fun i : Fin (n' + 1) ↦ b i.castSucc)
              hb0 rfl (fun i ↦ hcovb i.castSucc) (s := r₂) q₂ hq₂0 hq₂r hcovq₂]
          by_cases huv : u = v
          · have hq₁_zero : chainKLDiv μ ν q₁ = 0 := by
              cases r₁ with
              | zero => simp [chainKLDiv_def]
              | succ s₁ =>
                exfalso
                have hlt : q₁ 0 < q₁ (Fin.last (s₁ + 1)) :=
                  lt_of_lt_of_le (hcovq₁ 0).lt
                    ((monotone_of_covBy_succ hcovq₁) (Fin.le_last (0 : Fin (s₁ + 1)).succ))
                rw [hq₁0, hq₁r] at hlt
                simp [huv] at hlt
            have hq₂_zero : chainKLDiv μ ν q₂ = 0 := by
              cases r₂ with
              | zero => simp [chainKLDiv_def]
              | succ s₂ =>
                exfalso
                have hlt : q₂ 0 < q₂ (Fin.last (s₂ + 1)) :=
                  lt_of_lt_of_le (hcovq₂ 0).lt
                    ((monotone_of_covBy_succ hcovq₂) (Fin.le_last (0 : Fin (s₂ + 1)).succ))
                rw [hq₂0, hq₂r] at hlt
                simp [huv] at hlt
            rw [hq₁_zero, hq₂_zero, huv]
          · rw [chainKLDiv_diamond_branch hμ hν hμ_top hν_top hcov_u hcov_v huv
                q₁ hq₁0 hq₁r hcovq₁,
              chainKLDiv_diamond_branch hμ hν hμ_top hν_top hcov_v hcov_u (Ne.symm huv)
                q₂ (hq₂0.trans (inf_comm u v)) hq₂r hcovq₂]
            ac_rfl
  exact hstrong (Fintype.card L) L le_rfl hμ hν hμ_top hν_top a b ha0 ham hcova hb0 hbn hcovb

private lemma boolProd_top_val_isExtendedValuation (c₁ : ℝ≥0∞) :
    IsExtendedValuation
      (fun p : Bool × Bool ↦ if p.1 then ⊤ else if p.2 then c₁ else 0) := by
  refine ⟨by simp, fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h ↦ ?_, fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ↦ ?_⟩
  · cases x₁ <;> cases y₁ <;> cases x₂ <;> cases y₂ <;> simp_all [Prod.le_def, Bool.le_iff_imp]
  · cases x₁ <;> cases y₁ <;> cases x₂ <;> cases y₂ <;> simp

/-- **Statement discrepancy witness** (`RadonArXiv.tex` lines 389–394 and 409–447): without the
finiteness hypothesis $\mu(\top) \ne \top$ and $\nu(\top) \ne \top$, two maximal chains on the
four-element Boolean lattice $\mathrm{Bool} \times \mathrm{Bool}$ can have different chain
divergences ($0$ versus $1 - \ln 2 > 0$) under extended-real subtraction $\infty - \infty = 0$. -/
theorem exists_boolProd_chainKLDiv_ne_of_top :
    ∃ (μ ν : Bool × Bool → ℝ≥0∞)
      (a b : Fin 3 → Bool × Bool),
      IsExtendedValuation μ ∧ IsExtendedValuation ν ∧
      a 0 = ⊥ ∧ a (Fin.last 2) = ⊤ ∧ (∀ i : Fin 2, a i.castSucc ⋖ a i.succ) ∧
      b 0 = ⊥ ∧ b (Fin.last 2) = ⊤ ∧ (∀ i : Fin 2, b i.castSucc ⋖ b i.succ) ∧
      chainKLDiv μ ν a ≠ chainKLDiv μ ν b := by
  let μ : Bool × Bool → ℝ≥0∞ := fun p ↦ if p.1 then ⊤ else if p.2 then 1 else 0
  let ν : Bool × Bool → ℝ≥0∞ := fun p ↦ if p.1 then ⊤ else if p.2 then 2 else 0
  let a : Fin 3 → Bool × Bool := ![(false, false), (true, false), (true, true)]
  let b : Fin 3 → Bool × Bool := ![(false, false), (false, true), (true, true)]
  have hcov_pair : ∀ {p q : Bool × Bool}, p < q →
      (∀ x y : Bool, p.1 ≤ x → p.2 ≤ y → x ≤ q.1 → y ≤ q.2 → (x, y) = p ∨ (x, y) = q) →
      p ⋖ q := by
    intro p q hlt hmid
    rw [covBy_iff_lt_and_eq_or_eq]
    exact ⟨hlt, fun ⟨x, y⟩ hac hcb ↦ hmid x y hac.1 hac.2 hcb.1 hcb.2⟩
  have hcov_a : ∀ i : Fin 2, a i.castSucc ⋖ a i.succ := fun i ↦ by
    fin_cases i
    · change ((false, false) : Bool × Bool) ⋖ (true, false)
      exact hcov_pair (by rw [lt_iff_le_and_ne]; decide) fun x y _ _ _ _ ↦ by
        cases x <;> cases y <;> simp only [Bool.le_iff_imp] at * <;> tauto
    · change ((true, false) : Bool × Bool) ⋖ (true, true)
      exact hcov_pair (by rw [lt_iff_le_and_ne]; decide) fun x y _ _ _ _ ↦ by
        cases x <;> cases y <;> simp only [Bool.le_iff_imp] at * <;> tauto
  have hcov_b : ∀ i : Fin 2, b i.castSucc ⋖ b i.succ := fun i ↦ by
    fin_cases i
    · change ((false, false) : Bool × Bool) ⋖ (false, true)
      exact hcov_pair (by rw [lt_iff_le_and_ne]; decide) fun x y _ _ _ _ ↦ by
        cases x <;> cases y <;> simp only [Bool.le_iff_imp] at * <;> tauto
    · change ((false, true) : Bool × Bool) ⋖ (true, true)
      exact hcov_pair (by rw [lt_iff_le_and_ne]; decide) fun x y _ _ _ _ ↦ by
        cases x <;> cases y <;> simp only [Bool.le_iff_imp] at * <;> tauto
  have ha_val : chainKLDiv μ ν a = 0 := by
    simp [chainKLDiv_def, Fin.sum_univ_two, a, μ, ν]
  have hb_val : chainKLDiv μ ν b = ennrealScalarKLDiv 1 2 := by
    simp [chainKLDiv_def, Fin.sum_univ_two, b, μ, ν]
  refine ⟨μ, ν, a, b, boolProd_top_val_isExtendedValuation 1,
    boolProd_top_val_isExtendedValuation 2, rfl, rfl, hcov_a, rfl, rfl, hcov_b, ?_⟩
  rw [ha_val, hb_val]
  intro h
  have h12 : (1 : ℝ≥0∞) = 2 := (ennrealScalarKLDiv_eq_zero_iff).mp h.symm
  exact absurd (congrArg ENNReal.toReal h12) (by norm_num)

/-- Positive non-vacuity witness for **Proposition 9** (`finLattice_chainKLDiv_invariant`) on
the five-element non-distributive (and non-modular) pentagon lattice $N_5$ (`PentagonN5`),
exhibiting two distinct finite extended valuations $\mu \ne \nu$ with $\mu(\top) = \nu(\top) = 3$
and two distinct maximal chains $\bot \lessdot a \lessdot b \lessdot \top$ and
$\bot \lessdot c \lessdot \top$ whose chain divergences agree and are strictly positive. -/
theorem exists_nonDistrib_finLattice_chainKLDiv_invariant :
    ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (_ : Finite L)
      (μ ν : L → ℝ≥0∞) (m n : ℕ) (a : Fin (m + 1) → L) (b : Fin (n + 1) → L),
      (∃ x y z : L, x ⊓ (y ⊔ z) ≠ (x ⊓ y) ⊔ (x ⊓ z)) ∧
      IsExtendedValuation μ ∧ IsExtendedValuation ν ∧
      μ ⊤ ≠ ⊤ ∧ ν ⊤ ≠ ⊤ ∧ μ ≠ ν ∧
      a 0 = ⊥ ∧ a (Fin.last m) = ⊤ ∧ (∀ i : Fin m, a i.castSucc ⋖ a i.succ) ∧
      b 0 = ⊥ ∧ b (Fin.last n) = ⊤ ∧ (∀ i : Fin n, b i.castSucc ⋖ b i.succ) ∧
      m ≠ n ∧ Set.range a ≠ Set.range b ∧
      chainKLDiv μ ν a = chainKLDiv μ ν b ∧ chainKLDiv μ ν a ≠ 0 := by
  let μ : PentagonN5 → ℝ≥0∞
    | .bot => 0
    | .a => 1
    | .b => 1
    | .c => 2
    | .top => 3
  let ν : PentagonN5 → ℝ≥0∞
    | .bot => 0
    | .a => 2
    | .b => 2
    | .c => 1
    | .top => 3
  have hμ : IsExtendedValuation μ := by
    refine ⟨rfl, fun x y hxy ↦ ?_, fun x y ↦ ?_⟩
    · cases x <;> cases y <;> first
        | exact absurd hxy (by decide) | simp only [μ]; norm_num
    · cases x <;> cases y <;> simp [μ] <;> norm_num
  have hν : IsExtendedValuation ν := by
    refine ⟨rfl, fun x y hxy ↦ ?_, fun x y ↦ ?_⟩
    · cases x <;> cases y <;> first
        | exact absurd hxy (by decide) | simp only [ν]; norm_num
    · cases x <;> cases y <;> simp [ν] <;> norm_num
  let a : Fin 4 → PentagonN5 := ![.bot, .a, .b, .top]
  let b : Fin 3 → PentagonN5 := ![.bot, .c, .top]
  have hcov_fin : ∀ {p q : PentagonN5}, p < q →
      (∀ z : PentagonN5, p < z → z < q → False) → p ⋖ q :=
    fun hlt hmid ↦ ⟨hlt, fun z h1 h2 ↦ hmid z h1 h2⟩
  have hcov_a : ∀ i : Fin 3, a i.castSucc ⋖ a i.succ := fun i ↦ by
    fin_cases i <;> exact hcov_fin (by decide) (by decide)
  have hcov_b : ∀ i : Fin 2, b i.castSucc ⋖ b i.succ := fun i ↦ by
    fin_cases i <;> exact hcov_fin (by decide) (by decide)
  have hnot_distrib : ∃ x y z : PentagonN5, x ⊓ (y ⊔ z) ≠ (x ⊓ y) ⊔ (x ⊓ z) :=
    ⟨.b, .a, .c, by decide⟩
  have hμν : μ ≠ ν := fun h ↦ by
    have ha := congrFun h .a
    simp [μ, ν] at ha
  have hrange : Set.range a ≠ Set.range b := fun h ↦ by
    have hc : (PentagonN5.c : PentagonN5) ∈ Set.range a := by
      rw [h]; exact ⟨1, rfl⟩
    obtain ⟨i, hi⟩ := hc
    fin_cases i <;> contradiction
  have hinv := finLattice_chainKLDiv_invariant hμ hν
    (by simp [μ] : μ ⊤ ≠ ⊤) (by simp [ν] : ν ⊤ ≠ ⊤)
    a b rfl rfl hcov_a rfl rfl hcov_b
  have hb_ne : chainKLDiv μ ν b ≠ 0 := by
    rw [chainKLDiv_def, Fin.sum_univ_two]
    intro h0
    have hfirst : ennrealScalarKLDiv (μ (b 1) - μ (b 0)) (ν (b 1) - ν (b 0)) = 0 :=
      (add_eq_zero.mp h0).1
    have hval : (μ (b 1) - μ (b 0)) = 2 ∧ (ν (b 1) - ν (b 0)) = 1 := by
      simp [b, μ, ν]
    rw [hval.1, hval.2, ennrealScalarKLDiv_eq_zero_iff] at hfirst
    exact absurd (congrArg ENNReal.toReal hfirst) (by norm_num)
  refine ⟨PentagonN5, inferInstance, inferInstance, inferInstance, μ, ν, 3, 2, a, b,
    hnot_distrib, hμ, hν, by simp [μ], by simp [ν], hμν,
    rfl, rfl, hcov_a, rfl, rfl, hcov_b, by decide, hrange, hinv, hinv ▸ hb_ne⟩

end MaximalChainAndMeasureExtension

end Papers.arxiv_2601_09308
