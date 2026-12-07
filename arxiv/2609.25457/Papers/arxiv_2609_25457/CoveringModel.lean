module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cellarosi, "Density of large
   holes among power-free lattice points", arXiv:2609.25457 (v2),
   https://arxiv.org/abs/2609.25457v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.NilfactorGowers.HostKraSeminorm
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2609_25457.Basic
public import Papers.arxiv_2609_25457.LatticeWindow
public import Papers.arxiv_2609_25457.Cores
public import Papers.arxiv_2609_25457.Constants

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Papers.arxiv_2609_25457.PrimeEstimates

/-!
# Random Covering Model and Finite Pattern Probabilities

Formalizes the random covering model $(\Omega_{d,r}, \mathbb{P})$, random non-$r$-free and
$r$-free sets $\mathcal{W}_\omega, \mathcal{V}_\omega$, generalized graph-marking operators on
$W \subseteq \mathbb{Z}^d$, translation stationarity, and finite-pattern events and Euler products
from Section 2 of Francesco Cellarosi, *Density of large holes among power-free lattice points*
(`arXiv:2609.25457v2`, `power_free_lattice_holes_v56.tex`),
under standard Lean axioms.

## Main declarations

- **Random covering model**: `PrimeCoord`, `ModelSpace`, `primeUnif`, `modelProb`,
  `primeUnif_singleton`, `measureReal_primeUnif_singleton`, `randomNonRFree`, `randomRFree`.
- **Generalized & random markings**: `coreSetFor`, `deepSetFor`, `repSetFor`, `deepRepSetFor`,
  `coreSetFor_eq_inter_deepSetFor`, `repSetFor_nonRFreeSet`, `deepSetFor_nonRFreeSet`,
  `deepRepSetFor_nonRFreeSet`, `randomCoreSet`, `randomRepSet`, `randomDeepSet`,
  `randomDeepRepSet`.
- **Stationarity**: `shiftConfig`, `measurePreserving_shiftConfig`, `randomNonRFree_shiftConfig`,
  `repSetFor_preimage_add`, `deepSetFor_preimage_add`, `deepRepSetFor_preimage_add`,
  `modelProb_mem_randomDeepSet`, `measureReal_modelProb_mem_randomRepSet`,
  `measureReal_modelProb_mem_randomDeepRepSet`.
- **Finite-pattern events & Euler products**: `patternModCount`, `patternSet`, `patternEvent`,
  `measurableSet_patternEvent`, `patternAvoidProb`, `summable_patternAvoid_ratio`,
  `hasProd_patternAvoid`, `patternAvoid_prob_eq_tprod`, `patternAvoidProb_eq_zero_of_eq_zero`,
  `patternAvoidProb_pos_of_forall_lt`.

## Source correspondence

`power_free_lattice_holes_v56.tex`:
- `\label{def:model}` (`\label{eq:model-grp}`,
  L898–936): `PrimeCoord`, `ModelSpace`, `primeUnif`, `modelProb`, `randomNonRFree`, `randomRFree`,
  `randomCoreSet`, `randomRepSet`, `randomDeepSet`, `randomDeepRepSet`, `shiftConfig`,
  `measurePreserving_shiftConfig`, `modelProb_mem_randomDeepSet`,
  `measureReal_modelProb_mem_randomRepSet`, `measureReal_modelProb_mem_randomDeepRepSet`.
- `\label{prop:patterns}` (probabilistic Euler-product side, L938–953):
  `patternModCount`, `patternSet`, `patternEvent`, `measurableSet_patternEvent`,
  `patternAvoidProb`, `hasProd_patternAvoid`, `patternAvoid_prob_eq_tprod`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_25457

open Filter Finset MeasureTheory
open scoped BigOperators ENNReal Function Topology

/-! ### The random covering model -/

section Model

/-- The local residue space $(\mathbb{Z}/p^r\mathbb{Z})^d$ at prime $p$. -/
abbrev PrimeCoord (d r : ℕ) (p : Nat.Primes) : Type := Fin d → ZMod ((p : ℕ) ^ r)

/-- The compact abelian configuration space
$\Omega_{d,r} = \prod_p (\mathbb{Z}/p^r\mathbb{Z})^d$. -/
abbrev ModelSpace (d r : ℕ) : Type := ∀ p : Nat.Primes, PrimeCoord d r p

/-- The uniform Haar probability measure on $(\mathbb{Z}/p^r\mathbb{Z})^d$. -/
noncomputable def primeUnif (d r : ℕ) (p : Nat.Primes) : Measure (PrimeCoord d r p) :=
  have : NeZero ((p : ℕ) ^ r) := ⟨pow_ne_zero r p.prop.ne_zero⟩
  Measure.pi (fun _ : Fin d ↦ ZMod.uniformMeasure ((p : ℕ) ^ r))

theorem primeUnif_def (d r : ℕ) (p : Nat.Primes) : primeUnif d r p =
    have : NeZero ((p : ℕ) ^ r) := ⟨pow_ne_zero r p.prop.ne_zero⟩
    Measure.pi (fun _ : Fin d ↦ ZMod.uniformMeasure ((p : ℕ) ^ r)) := rfl

/-- `primeUnif d r p` is a probability measure. -/
instance instIsProbabilityMeasurePrimeUnif (d r : ℕ) (p : Nat.Primes) :
    IsProbabilityMeasure (primeUnif d r p) := by
  have : NeZero ((p : ℕ) ^ r) := ⟨pow_ne_zero r p.prop.ne_zero⟩
  rw [primeUnif_def]; infer_instance

theorem isProbabilityMeasure_primeUnif (d r : ℕ) (p : Nat.Primes) :
    IsProbabilityMeasure (primeUnif d r p) := instIsProbabilityMeasurePrimeUnif d r p

@[simp, grind =]
theorem primeUnif_singleton (d r : ℕ) (p : Nat.Primes) (x : PrimeCoord d r p) :
    primeUnif d r p {x} = (((p : ℕ) : ℝ≥0∞) ^ (d * r))⁻¹ := by
  have : NeZero ((p : ℕ) ^ r) := ⟨pow_ne_zero r p.prop.ne_zero⟩
  rw [primeUnif_def, ← Set.univ_pi_singleton, Measure.pi_pi]
  simp only [ZMod.uniformMeasure_singleton, prod_const, card_fin]
  have hcast : (((p : ℕ) ^ r : ℕ) : ℝ≥0∞)⁻¹ ^ d = (((p : ℕ) : ℝ≥0∞) ^ (d * r))⁻¹ := by
    rw [Nat.cast_pow, ENNReal.inv_pow, ← pow_mul, mul_comm r d, ← ENNReal.inv_pow]
  exact hcast

@[simp, grind =]
theorem measureReal_primeUnif_singleton (d r : ℕ) (p : Nat.Primes) (x : PrimeCoord d r p) :
    (primeUnif d r p).real {x} = (((p : ℕ) : ℝ) ^ (d * r))⁻¹ := by
  rw [measureReal_def, primeUnif_singleton, ENNReal.toReal_inv]; simp

/-- The Haar product measure
$\mathbb{P} = \bigotimes_p \mathrm{unif}((\mathbb{Z}/p^r\mathbb{Z})^d)$ on $\Omega_{d,r}$. -/
noncomputable def modelProb (d r : ℕ) : Measure (ModelSpace d r) :=
  Measure.infinitePi (primeUnif d r)

theorem modelProb_def (d r : ℕ) : modelProb d r = Measure.infinitePi (primeUnif d r) := rfl

/-- `modelProb d r` is a probability measure. -/
instance instIsProbabilityMeasureModelProb (d r : ℕ) :
    IsProbabilityMeasure (modelProb d r) := by
  rw [modelProb_def]; infer_instance

theorem isProbabilityMeasure_modelProb (d r : ℕ) : IsProbabilityMeasure (modelProb d r) :=
  instIsProbabilityMeasureModelProb d r

end Model

/-! ### Generalized graph markings and random configurations -/

section Markings

/-- The $R$-core $\mathrm{Core}_{q,R}(H)$ of a connected component $H$ of
$W \subseteq \mathbb{Z}^d$. -/
noncomputable def coreSetFor (d : ℕ) (q : ℝ≥0∞) (R : ℝ) (W : Set (Fin d → ℤ))
    (H : (inducedLatticeGraph W).ConnectedComponent) : Set (Fin d → ℤ) :=
  {h | h ∈ Subtype.val '' H.supp ∧ (fun n ↦ h + n) '' window d q R ⊆ Subtype.val '' H.supp}

/-- The set of $R$-deep points $\{x \in \mathbb{Z}^d : x + P_{d,q}(R) \subseteq W\}$. -/
noncomputable def deepSetFor (d : ℕ) (q : ℝ≥0∞) (R : ℝ) (W : Set (Fin d → ℤ)) :
    Set (Fin d → ℤ) :=
  {x | (fun n ↦ x + n) '' window d q R ⊆ W}

theorem coreSetFor_def (d : ℕ) (q : ℝ≥0∞) (R : ℝ) (W : Set (Fin d → ℤ))
    (H : (inducedLatticeGraph W).ConnectedComponent) : coreSetFor d q R W H =
      {h | h ∈ Subtype.val '' H.supp ∧ (fun n ↦ h + n) '' window d q R ⊆ Subtype.val '' H.supp} :=
  rfl

theorem deepSetFor_def (d : ℕ) (q : ℝ≥0∞) (R : ℝ) (W : Set (Fin d → ℤ)) :
    deepSetFor d q R W = {x | (fun n ↦ x + n) '' window d q R ⊆ W} := rfl

theorem mem_coreSetFor_iff {d : ℕ} {q : ℝ≥0∞} {R : ℝ} {W : Set (Fin d → ℤ)}
    {H : (inducedLatticeGraph W).ConnectedComponent} {h : Fin d → ℤ} :
    h ∈ coreSetFor d q R W H ↔
      h ∈ Subtype.val '' H.supp ∧ (fun n ↦ h + n) '' window d q R ⊆ Subtype.val '' H.supp :=
  Iff.rfl

theorem coreSetFor_subset_verts (d : ℕ) (q : ℝ≥0∞) (R : ℝ) (W : Set (Fin d → ℤ))
    (H : (inducedLatticeGraph W).ConnectedComponent) :
    coreSetFor d q R W H ⊆ Subtype.val '' H.supp := fun _ hx ↦ hx.1

@[grind =]
theorem mem_deepSetFor_iff {d : ℕ} {q : ℝ≥0∞} {R : ℝ} {W : Set (Fin d → ℤ)} {x : Fin d → ℤ} :
    x ∈ deepSetFor d q R W ↔ (fun n ↦ x + n) '' window d q R ⊆ W := Iff.rfl

theorem mem_deepSetFor_iff_forall {d : ℕ} {q : ℝ≥0∞} {R : ℝ} {W : Set (Fin d → ℤ)}
    {x : Fin d → ℤ} : x ∈ deepSetFor d q R W ↔ ∀ n ∈ window d q R, x + n ∈ W :=
  ⟨fun h _ hn ↦ h ⟨_, hn, rfl⟩, fun h _ ⟨_, hn, hy⟩ ↦ hy ▸ h _ hn⟩

/-- Representatives of finite $R$-large components of $W \subseteq \mathbb{Z}^d$. -/
noncomputable def repSetFor (d : ℕ) (q : ℝ≥0∞) (R : ℝ) (W : Set (Fin d → ℤ)) :
    Set (Fin d → ℤ) :=
  {x | ∃ (H : (inducedLatticeGraph W).ConnectedComponent)
      (hfin : H.supp.Finite) (hne : (coreSetFor d q R W H).Nonempty),
      x = lexMin (coreSetFor d q R W H)
        ((hfin.image Subtype.val).subset (coreSetFor_subset_verts d q R W H)) hne}

/-- Representatives of finite components of the $R$-deep set of $W \subseteq \mathbb{Z}^d$. -/
noncomputable def deepRepSetFor (d : ℕ) (q : ℝ≥0∞) (R : ℝ) (W : Set (Fin d → ℤ)) :
    Set (Fin d → ℤ) :=
  {x | ∃ (K : (inducedLatticeGraph (deepSetFor d q R W)).ConnectedComponent)
      (hfin : K.supp.Finite), x = lexMin (Subtype.val '' K.supp) (hfin.image Subtype.val)
        (K.nonempty_supp.image Subtype.val)}

theorem repSetFor_def (d : ℕ) (q : ℝ≥0∞) (R : ℝ) (W : Set (Fin d → ℤ)) :
    repSetFor d q R W =
      {x | ∃ (H : (inducedLatticeGraph W).ConnectedComponent)
        (hfin : H.supp.Finite) (hne : (coreSetFor d q R W H).Nonempty),
        x = lexMin (coreSetFor d q R W H)
          ((hfin.image Subtype.val).subset (coreSetFor_subset_verts d q R W H)) hne} := rfl

theorem deepRepSetFor_def (d : ℕ) (q : ℝ≥0∞) (R : ℝ) (W : Set (Fin d → ℤ)) :
    deepRepSetFor d q R W =
      {x | ∃ (K : (inducedLatticeGraph (deepSetFor d q R W)).ConnectedComponent)
        (hfin : K.supp.Finite), x = lexMin (Subtype.val '' K.supp)
        (hfin.image Subtype.val) (K.nonempty_supp.image Subtype.val)} := rfl

theorem mem_repSetFor_iff {d : ℕ} {q : ℝ≥0∞} {R : ℝ} {W : Set (Fin d → ℤ)} {x : Fin d → ℤ} :
    x ∈ repSetFor d q R W ↔ ∃ H : (inducedLatticeGraph W).ConnectedComponent,
      H.supp.Finite ∧ x ∈ coreSetFor d q R W H ∧ ∀ y ∈ coreSetFor d q R W H, toLex x ≤ toLex y :=
  ⟨fun ⟨H, hfin, hne, hx⟩ ↦ ⟨H, hfin, hx ▸ lexMin_mem _ hne, fun _ hy ↦ hx ▸ lexMin_le _ hne hy⟩,
    fun ⟨H, hfin, hx, hmin⟩ ↦ ⟨H, hfin, ⟨x, hx⟩, (lexMin_eq_iff _ ⟨x, hx⟩).mpr ⟨hx, hmin⟩⟩⟩

theorem mem_deepRepSetFor_iff {d : ℕ} {q : ℝ≥0∞} {R : ℝ} {W : Set (Fin d → ℤ)} {x : Fin d → ℤ} :
    x ∈ deepRepSetFor d q R W ↔
      ∃ K : (inducedLatticeGraph (deepSetFor d q R W)).ConnectedComponent,
        K.supp.Finite ∧ x ∈ Subtype.val '' K.supp ∧
          ∀ y ∈ Subtype.val '' K.supp, toLex x ≤ toLex y :=
  ⟨fun ⟨K, hfin, hx⟩ ↦ ⟨K, hfin, hx ▸ lexMin_mem _ _, fun _ hy ↦ hx ▸ lexMin_le _ _ hy⟩,
    fun ⟨K, hfin, hx, hmin⟩ ↦ ⟨K, hfin, (lexMin_eq_iff _ _).mpr ⟨hx, hmin⟩⟩⟩

/-- For $h \in H \subseteq W$, $h \in \mathrm{Core}_{q,R}(H)$ iff $h + P_{d,q}(R) \subseteq W$
($1 \le q \le \infty$, $R \ge 0$). -/
theorem mem_coreSetFor_iff_window_subset {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R)
    {W : Set (Fin d → ℤ)} {H : (inducedLatticeGraph W).ConnectedComponent} {h : Fin d → ℤ}
    (hh : h ∈ Subtype.val '' H.supp) :
    h ∈ coreSetFor d q R W H ↔ (fun n ↦ h + n) '' window d q R ⊆ W := by
  rw [mem_coreSetFor_iff]
  refine ⟨fun ⟨_, hsub⟩ _ hn ↦ by obtain ⟨v, _, rfl⟩ := hsub hn; exact v.2, fun hsub ↦ ⟨hh, ?_⟩⟩
  obtain ⟨⟨h₀, hh₀⟩, hh₀_supp, rfl⟩ := hh
  rintro _ ⟨n, hn, rfl⟩
  let φ : inducedLatticeGraph (window d q R) →g inducedLatticeGraph W :=
    { toFun := fun v ↦ ⟨h₀ + v.1, hsub ⟨v.1, v.2, rfl⟩⟩
      map_rel' := fun {u v} huv ↦ by
        rw [inducedLatticeGraph_adj, latticeGraph_adj_def] at huv ⊢
        simpa [add_sub_add_left_eq_sub] using huv }
  have hreach : (inducedLatticeGraph W).Reachable ⟨h₀ + n, hsub ⟨n, hn, rfl⟩⟩ ⟨h₀, hh₀⟩ := by
    simpa [φ, add_zero] using
      (window_preconnected hq hR ⟨n, hn⟩ ⟨0, zero_mem_windowFinset hR⟩).map φ
  refine ⟨⟨h₀ + n, hsub ⟨n, hn, rfl⟩⟩, ?_, rfl⟩
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hh₀_supp ⊢
  exact (SimpleGraph.ConnectedComponent.sound hreach).trans hh₀_supp

/-- $\mathrm{Core}_{q,R}(H) = H \cap \mathcal{C}_{q,R}(W)$ ($1 \le q \le \infty$, $R \ge 0$). -/
theorem coreSetFor_eq_inter_deepSetFor {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R)
    {W : Set (Fin d → ℤ)} (H : (inducedLatticeGraph W).ConnectedComponent) :
    coreSetFor d q R W H = (Subtype.val '' H.supp) ∩ deepSetFor d q R W := by
  ext h; exact ⟨fun hh ↦ ⟨hh.1, (mem_coreSetFor_iff_window_subset hq hR hh.1).mp hh⟩,
    fun ⟨hhH, hhC⟩ ↦ (mem_coreSetFor_iff_window_subset hq hR hhH).mpr hhC⟩

theorem coreSetFor_nonRFreeSet (d r : ℕ) (q : ℝ≥0∞) (R : ℝ)
    (H : (inducedLatticeGraph (nonRFreeSet d r)).ConnectedComponent) :
    coreSetFor d q R (nonRFreeSet d r) H = coreSet d r q R H := by
  ext h; rw [mem_coreSetFor_iff, mem_coreSet_iff]

theorem deepSetFor_nonRFreeSet (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) :
    deepSetFor d q R (nonRFreeSet d r) = deepSet d r q R := by
  ext x; rw [mem_deepSetFor_iff, mem_deepSet_iff]

theorem repSetFor_nonRFreeSet (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) :
    repSetFor d q R (nonRFreeSet d r) = repSet d r q R := by
  ext x; rw [mem_repSetFor_iff, mem_repSet_iff]
  exact exists_congr fun H ↦ and_congr_right fun _ ↦ by simp only [coreSetFor_nonRFreeSet]

theorem deepRepSetFor_nonRFreeSet (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) :
    deepRepSetFor d q R (nonRFreeSet d r) = deepRepSet d r q R := by
  rw [deepRepSetFor_def, deepRepSet_def, deepSetFor_nonRFreeSet]

/-- The random non-$r$-free points $\mathcal{W}_\omega = \bigcup_p (U_p + (p^r\mathbb{Z})^d)$. -/
def randomNonRFree (d r : ℕ) (ω : ModelSpace d r) : Set (Fin d → ℤ) :=
  {x | ∃ p : Nat.Primes, ∀ i : Fin d, (x i : ZMod ((p : ℕ) ^ r)) = ω p i}

/-- The random $r$-free lattice points
$\mathcal{V}_\omega = \mathbb{Z}^d \setminus \mathcal{W}_\omega$. -/
def randomRFree (d r : ℕ) (ω : ModelSpace d r) : Set (Fin d → ℤ) := (randomNonRFree d r ω)ᶜ

theorem randomNonRFree_def (d r : ℕ) (ω : ModelSpace d r) : randomNonRFree d r ω =
    {x | ∃ p : Nat.Primes, ∀ i : Fin d, (x i : ZMod ((p : ℕ) ^ r)) = ω p i} := rfl

theorem randomRFree_def (d r : ℕ) (ω : ModelSpace d r) :
    randomRFree d r ω = (randomNonRFree d r ω)ᶜ := rfl

@[simp, grind =]
theorem mem_randomNonRFree_iff {d r : ℕ} {ω : ModelSpace d r} {x : Fin d → ℤ} :
    x ∈ randomNonRFree d r ω ↔
      ∃ p : Nat.Primes, ∀ i : Fin d, (x i : ZMod ((p : ℕ) ^ r)) = ω p i := Iff.rfl

@[simp, grind =]
theorem mem_randomRFree_iff {d r : ℕ} {ω : ModelSpace d r} {x : Fin d → ℤ} :
    x ∈ randomRFree d r ω ↔
      ∀ p : Nat.Primes, ∃ i : Fin d, (x i : ZMod ((p : ℕ) ^ r)) ≠ ω p i := by simp [randomRFree]

@[simp]
theorem randomNonRFree_zero (d r : ℕ) : randomNonRFree d r 0 = nonRFreeSet d r := by
  ext x; rw [mem_randomNonRFree_iff, mem_nonRFreeSet_iff]
  constructor
  · rintro ⟨p, hp⟩; refine ⟨p.1, p.2, fun i ↦ ?_⟩
    have hi := hp i; simp only [Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd] at hi
    simpa [Nat.cast_pow] using hi
  · rintro ⟨p, hp, hdiv⟩; refine ⟨⟨p, hp⟩, fun i ↦ ?_⟩
    change (x i : ZMod (p ^ r)) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast hdiv i

@[simp]
theorem randomRFree_zero (d r : ℕ) : randomRFree d r 0 = rFreeSet d r := by
  rw [randomRFree_def, randomNonRFree_zero, rFreeSet_def]

/-- The $R$-core of a connected component $H$ of $\mathcal{W}_\omega$. -/
noncomputable def randomCoreSet (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) (ω : ModelSpace d r)
    (H : (inducedLatticeGraph (randomNonRFree d r ω)).ConnectedComponent) : Set (Fin d → ℤ) :=
  coreSetFor d q R (randomNonRFree d r ω) H

/-- Representatives $\mathcal{S}_{d,r,q}(R; \omega)$ of finite $R$-large components of
$\mathcal{W}_\omega$. -/
noncomputable def randomRepSet (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) (ω : ModelSpace d r) :
    Set (Fin d → ℤ) :=
  repSetFor d q R (randomNonRFree d r ω)

/-- The set $\mathcal{C}_{d,r,q}(R; \omega)$ of $R$-deep points of $\mathcal{W}_\omega$. -/
noncomputable def randomDeepSet (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) (ω : ModelSpace d r) :
    Set (Fin d → ℤ) :=
  deepSetFor d q R (randomNonRFree d r ω)

/-- Representatives $\mathcal{S}^{\mathrm{deep}}_{d,r,q}(R; \omega)$ of finite components of
$\mathcal{C}_{d,r,q}(R; \omega)$. -/
noncomputable def randomDeepRepSet (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) (ω : ModelSpace d r) :
    Set (Fin d → ℤ) :=
  deepRepSetFor d q R (randomNonRFree d r ω)

theorem randomRepSet_def (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) (ω : ModelSpace d r) :
    randomRepSet d r q R ω = repSetFor d q R (randomNonRFree d r ω) := rfl

theorem randomDeepSet_def (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) (ω : ModelSpace d r) :
    randomDeepSet d r q R ω = deepSetFor d q R (randomNonRFree d r ω) := rfl

theorem randomDeepRepSet_def (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) (ω : ModelSpace d r) :
    randomDeepRepSet d r q R ω = deepRepSetFor d q R (randomNonRFree d r ω) := rfl

theorem randomCoreSet_eq_inter_randomDeepSet {d r : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) {R : ℝ}
    (hR : 0 ≤ R) (ω : ModelSpace d r)
    (H : (inducedLatticeGraph (randomNonRFree d r ω)).ConnectedComponent) :
    randomCoreSet d r q R ω H = (Subtype.val '' H.supp) ∩ randomDeepSet d r q R ω :=
  coreSetFor_eq_inter_deepSetFor hq hR H

@[simp]
theorem randomRepSet_zero (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) :
    randomRepSet d r q R 0 = repSet d r q R := by
  rw [randomRepSet_def, randomNonRFree_zero, repSetFor_nonRFreeSet]

@[simp]
theorem randomDeepSet_zero (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) :
    randomDeepSet d r q R 0 = deepSet d r q R := by
  rw [randomDeepSet_def, randomNonRFree_zero, deepSetFor_nonRFreeSet]

@[simp]
theorem randomDeepRepSet_zero (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) :
    randomDeepRepSet d r q R 0 = deepRepSet d r q R := by
  rw [randomDeepRepSet_def, randomNonRFree_zero, deepRepSetFor_nonRFreeSet]

end Markings

/-! ### Translation equivariance and stationarity -/

section Stationarity

/-- The coordinatewise shift $\omega \mapsto (U_p - t \bmod p^r)_p$ on $\Omega_{d,r}$. -/
def shiftConfig {d r : ℕ} (t : Fin d → ℤ) (ω : ModelSpace d r) : ModelSpace d r :=
  fun p i ↦ ω p i - (t i : ZMod ((p : ℕ) ^ r))

theorem shiftConfig_def {d r : ℕ} (t : Fin d → ℤ) (ω : ModelSpace d r) :
    shiftConfig t ω = fun p i ↦ ω p i - (t i : ZMod ((p : ℕ) ^ r)) := rfl

theorem randomNonRFree_shiftConfig {d r : ℕ} (t : Fin d → ℤ) (ω : ModelSpace d r)
    (x : Fin d → ℤ) :
    x ∈ randomNonRFree d r (shiftConfig t ω) ↔ t + x ∈ randomNonRFree d r ω := by
  simp only [mem_randomNonRFree_iff, shiftConfig_def, Pi.add_apply, Int.cast_add]
  refine exists_congr fun p ↦ forall_congr' fun i ↦ ?_
  rw [eq_sub_iff_add_eq, add_comm (x i : ZMod ((p : ℕ) ^ r))]

theorem randomNonRFree_shiftConfig_eq {d r : ℕ} (t : Fin d → ℤ) (ω : ModelSpace d r) :
    randomNonRFree d r (shiftConfig t ω) = (fun x ↦ t + x) ⁻¹' randomNonRFree d r ω := by
  ext x; exact randomNonRFree_shiftConfig t ω x

theorem randomRFree_shiftConfig {d r : ℕ} (t : Fin d → ℤ) (ω : ModelSpace d r)
    (x : Fin d → ℤ) : x ∈ randomRFree d r (shiftConfig t ω) ↔ t + x ∈ randomRFree d r ω := by
  rw [randomRFree_def, Set.mem_compl_iff, randomNonRFree_shiftConfig]; rfl

private lemma toLex_add_le_toLex_add {d : ℕ} (t x y : Fin d → ℤ) :
    toLex (t + x) ≤ toLex (t + y) ↔ toLex x ≤ toLex y := by
  constructor <;> intro h <;> rcases lt_or_eq_of_le h with ⟨i, hpre, hi⟩ | heq
  · exact le_of_lt ⟨i, fun j hj ↦ add_left_cancel (hpre j hj), by simpa using hi⟩
  · have hxy : x = y := add_left_cancel (toLex.injective heq); subst hxy; exact le_rfl
  · exact le_of_lt ⟨i, fun j hj ↦ show toLex (t + x) j = toLex (t + y) j from
      congrArg (t j + ·) (hpre j hj),
      by change t i + x i < t i + y i; linarith [show x i < y i from hi]⟩
  · rw [toLex.injective heq]

private lemma inducedLatticeGraph_preimage_add_supp {d : ℕ} (W : Set (Fin d → ℤ))
    (t : Fin d → ℤ) (H' : (inducedLatticeGraph ((fun x ↦ t + x) ⁻¹' W)).ConnectedComponent)
    {x : Fin d → ℤ} (hx : x ∈ Subtype.val '' H'.supp) :
    let H := (inducedLatticeGraph W).connectedComponentMk
      ⟨t + x, by obtain ⟨⟨_, hx₀⟩, _, rfl⟩ := hx; exact hx₀⟩
    (H'.supp.Finite → H.supp.Finite) ∧
      Subtype.val '' H.supp = (fun y ↦ t + y) '' (Subtype.val '' H'.supp) := by
  intro H
  have hxW : t + x ∈ W := by obtain ⟨⟨_, hx₀⟩, _, rfl⟩ := hx; exact hx₀
  let φ : inducedLatticeGraph ((fun y ↦ t + y) ⁻¹' W) →g inducedLatticeGraph W :=
    { toFun := fun v ↦ ⟨t + v.1, v.2⟩
      map_rel' := fun huv ↦ by
        rw [inducedLatticeGraph_adj, latticeGraph_adj_def] at huv ⊢
        simpa [add_sub_add_left_eq_sub] using huv }
  let ψ : inducedLatticeGraph W →g inducedLatticeGraph ((fun y ↦ t + y) ⁻¹' W) :=
    { toFun := fun w ↦ ⟨-t + w.1, by simp⟩
      map_rel' := fun huv ↦ by
        rw [inducedLatticeGraph_adj, latticeGraph_adj_def] at huv ⊢
        simpa [add_sub_add_left_eq_sub] using huv }
  obtain ⟨x₀, hx₀_supp, hx₀_eq⟩ := hx
  have hcomp_eq : H' = (inducedLatticeGraph _).connectedComponentMk x₀ :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hx₀_supp |>.symm
  have hmem_iff : ∀ w : W, w ∈ H.supp ↔ ψ w ∈ H'.supp := fun w ↦ by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, hcomp_eq,
      SimpleGraph.ConnectedComponent.mem_supp_iff]
    constructor <;> intro heq
    · have hreach := (SimpleGraph.ConnectedComponent.exact heq).map ψ
      rw [show ψ ⟨t + x, hxW⟩ = x₀ from Subtype.ext (by simp [ψ, hx₀_eq])] at hreach
      exact SimpleGraph.ConnectedComponent.sound hreach
    · have hreach := (SimpleGraph.ConnectedComponent.exact heq).map φ
      rw [show φ (ψ w) = w from Subtype.ext (by simp [φ, ψ]),
        show φ x₀ = ⟨t + x, hxW⟩ from Subtype.ext (by simp [φ, hx₀_eq])] at hreach
      exact SimpleGraph.ConnectedComponent.sound hreach
  refine ⟨fun hfin ↦ ?_, ?_⟩
  · have hψ_inj : Function.Injective ψ := fun u v huv ↦
      Subtype.ext (add_left_cancel (congrArg Subtype.val huv))
    exact (hfin.preimage hψ_inj.injOn).subset fun w hw ↦ (hmem_iff w).mp hw
  · ext z; constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨-t + w.1, ⟨ψ w, (hmem_iff w).mp hw, rfl⟩, by simp⟩
    · rintro ⟨y, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨φ u, (hmem_iff (φ u)).mpr (by simpa [φ, ψ] using hu), rfl⟩

private lemma repSetFor_preimage_add_subset (d : ℕ) (q : ℝ≥0∞) (R : ℝ) (W : Set (Fin d → ℤ))
    (t : Fin d → ℤ) :
    repSetFor d q R ((fun x ↦ t + x) ⁻¹' W) ⊆ (fun x ↦ t + x) ⁻¹' repSetFor d q R W := by
  intro x hx; rw [mem_repSetFor_iff] at hx; obtain ⟨H', hfin', hxCore', hmin'⟩ := hx
  obtain ⟨hfin, hsupp⟩ := inducedLatticeGraph_preimage_add_supp W t H' hxCore'.1
  let H := (inducedLatticeGraph W).connectedComponentMk
    ⟨t + x, by obtain ⟨⟨_, hx₀⟩, _, rfl⟩ := hxCore'.1; exact hx₀⟩
  have hcore_iff (y : Fin d → ℤ) :
      y ∈ coreSetFor d q R W H ↔ -t + y ∈ coreSetFor d q R ((fun z ↦ t + z) ⁻¹' W) H' := by
    rw [mem_coreSetFor_iff, mem_coreSetFor_iff, hsupp]; constructor <;> rintro ⟨hy, hsub⟩
    · refine ⟨by obtain ⟨u, hu, huy⟩ := hy; simpa [← huy] using hu, ?_⟩
      rintro _ ⟨n, hn, rfl⟩; obtain ⟨u, hu, huy⟩ := hsub ⟨n, hn, rfl⟩
      have hu' : t + u = y + n := huy
      have heq : -t + y + n = u := by
        ext i; have hti := congrFun hu' i; simp only [Pi.add_apply, Pi.neg_apply] at hti ⊢
        linarith
      dsimp only; rwa [heq]
    · refine ⟨⟨-t + y, hy, by simp⟩, ?_⟩
      rintro _ ⟨n, hn, rfl⟩; exact ⟨-t + y + n, hsub ⟨n, hn, rfl⟩, by ext i; simp; ring⟩
  rw [Set.mem_preimage, mem_repSetFor_iff]
  refine ⟨H, hfin hfin', (hcore_iff (t + x)).mpr (by simpa using hxCore'), fun y hy ↦ ?_⟩
  simpa using (toLex_add_le_toLex_add t x (-t + y)).mpr (hmin' (-t + y) ((hcore_iff y).mp hy))

theorem repSetFor_preimage_add (d : ℕ) (q : ℝ≥0∞) (R : ℝ) (W : Set (Fin d → ℤ))
    (t : Fin d → ℤ) :
    repSetFor d q R ((fun x ↦ t + x) ⁻¹' W) = (fun x ↦ t + x) ⁻¹' repSetFor d q R W := by
  refine Set.Subset.antisymm (repSetFor_preimage_add_subset d q R W t) fun x hx ↦ ?_
  have hback := repSetFor_preimage_add_subset d q R ((fun z ↦ t + z) ⁻¹' W) (-t)
  rw [show (fun y ↦ -t + y) ⁻¹' ((fun z ↦ t + z) ⁻¹' W) = W from by ext y; simp] at hback
  simpa using hback hx

theorem deepSetFor_preimage_add (d : ℕ) (q : ℝ≥0∞) (R : ℝ) (W : Set (Fin d → ℤ))
    (t : Fin d → ℤ) :
    deepSetFor d q R ((fun x ↦ t + x) ⁻¹' W) = (fun x ↦ t + x) ⁻¹' deepSetFor d q R W := by
  ext x; simp only [mem_deepSetFor_iff_forall, Set.mem_preimage, add_assoc]

private def compRepSet {d : ℕ} (A : Set (Fin d → ℤ)) : Set (Fin d → ℤ) :=
  {x | ∃ K : (inducedLatticeGraph A).ConnectedComponent,
    K.supp.Finite ∧ x ∈ Subtype.val '' K.supp ∧ ∀ y ∈ Subtype.val '' K.supp, toLex x ≤ toLex y}

private lemma compRepSet_preimage_add_subset {d : ℕ} (A : Set (Fin d → ℤ)) (t : Fin d → ℤ) :
    compRepSet ((fun x ↦ t + x) ⁻¹' A) ⊆ (fun x ↦ t + x) ⁻¹' compRepSet A := by
  rintro x ⟨K', hfin', hxK', hmin'⟩
  obtain ⟨hfin, hsupp⟩ := inducedLatticeGraph_preimage_add_supp A t K' hxK'
  let K := (inducedLatticeGraph A).connectedComponentMk
    ⟨t + x, by obtain ⟨⟨_, hx₀⟩, _, rfl⟩ := hxK'; exact hx₀⟩
  refine ⟨K, hfin hfin', hsupp ▸ ⟨x, hxK', rfl⟩, fun y hy ↦ ?_⟩
  rw [hsupp] at hy; obtain ⟨u, hu, rfl⟩ := hy; exact (toLex_add_le_toLex_add t x u).mpr (hmin' u hu)

theorem deepRepSetFor_preimage_add (d : ℕ) (q : ℝ≥0∞) (R : ℝ) (W : Set (Fin d → ℤ))
    (t : Fin d → ℤ) : deepRepSetFor d q R ((fun x ↦ t + x) ⁻¹' W) =
      (fun x ↦ t + x) ⁻¹' deepRepSetFor d q R W := by
  have heq (A : Set (Fin d → ℤ)) : deepRepSetFor d q R A = compRepSet (deepSetFor d q R A) := by
    ext x; exact mem_deepRepSetFor_iff
  have hcomp (A : Set (Fin d → ℤ)) (s : Fin d → ℤ) :
      compRepSet ((fun x ↦ s + x) ⁻¹' A) = (fun x ↦ s + x) ⁻¹' compRepSet A := by
    refine Set.Subset.antisymm (compRepSet_preimage_add_subset A s) fun x hx ↦ ?_
    have hback := compRepSet_preimage_add_subset ((fun z ↦ s + z) ⁻¹' A) (-s)
    rw [show (fun y ↦ -s + y) ⁻¹' ((fun z ↦ s + z) ⁻¹' A) = A from by ext y; simp] at hback
    simpa using hback hx
  rw [heq, deepSetFor_preimage_add, hcomp, ← heq]

theorem randomRepSet_shiftConfig {d r : ℕ} (q : ℝ≥0∞) (R : ℝ) (t : Fin d → ℤ)
    (ω : ModelSpace d r) :
    randomRepSet d r q R (shiftConfig t ω) = (fun x ↦ t + x) ⁻¹' randomRepSet d r q R ω := by
  rw [randomRepSet_def, randomNonRFree_shiftConfig_eq, repSetFor_preimage_add]; rfl

theorem randomDeepSet_shiftConfig {d r : ℕ} (q : ℝ≥0∞) (R : ℝ) (t : Fin d → ℤ)
    (ω : ModelSpace d r) :
    randomDeepSet d r q R (shiftConfig t ω) = (fun x ↦ t + x) ⁻¹' randomDeepSet d r q R ω := by
  rw [randomDeepSet_def, randomNonRFree_shiftConfig_eq, deepSetFor_preimage_add]; rfl

theorem randomDeepRepSet_shiftConfig {d r : ℕ} (q : ℝ≥0∞) (R : ℝ) (t : Fin d → ℤ)
    (ω : ModelSpace d r) : randomDeepRepSet d r q R (shiftConfig t ω) =
      (fun x ↦ t + x) ⁻¹' randomDeepRepSet d r q R ω := by
  rw [randomDeepRepSet_def, randomNonRFree_shiftConfig_eq, deepRepSetFor_preimage_add]; rfl

private lemma measurable_shiftConfig {d r : ℕ} (t : Fin d → ℤ) :
    Measurable (shiftConfig (d := d) (r := r) t) := by
  refine measurable_pi_iff.mpr fun p ↦ measurable_pi_iff.mpr fun i ↦ ?_
  have : NeZero ((p : ℕ) ^ r) := ⟨pow_ne_zero r p.prop.ne_zero⟩
  exact (measurable_of_countable
      (fun z : ZMod ((p : ℕ) ^ r) ↦ z - (t i : ZMod ((p : ℕ) ^ r)))).comp
    ((measurable_pi_apply i).comp (measurable_pi_apply p))

private def shiftConfigEquiv (d r : ℕ) (t : Fin d → ℤ) : ModelSpace d r ≃ᵐ ModelSpace d r where
  toFun := shiftConfig t
  invFun := shiftConfig (-t)
  left_inv ω := by ext p i; simp [shiftConfig_def]
  right_inv ω := by ext p i; simp [shiftConfig_def]
  measurable_toFun := measurable_shiftConfig t
  measurable_invFun := measurable_shiftConfig (-t)

/-- Shifting every coordinate by $t \in \mathbb{Z}^d$ preserves the Haar product measure
$\mathbb{P}$ on $\Omega_{d,r}$. -/
theorem measurePreserving_shiftConfig {d r : ℕ} (t : Fin d → ℤ) :
    MeasurePreserving (shiftConfig (d := d) (r := r) t) (modelProb d r) (modelProb d r) := by
  refine ⟨measurable_shiftConfig t, ?_⟩
  let g (p : Nat.Primes) (u : PrimeCoord d r p) : PrimeCoord d r p :=
    fun i ↦ u i + -(t i : ZMod ((p : ℕ) ^ r))
  have hg_meas (p : Nat.Primes) : Measurable (g p) := by
    have : NeZero ((p : ℕ) ^ r) := ⟨pow_ne_zero r p.prop.ne_zero⟩
    exact measurable_pi_iff.mpr fun i ↦
      (measurable_of_countable (fun z : ZMod ((p : ℕ) ^ r) ↦ z + -(t i : _))).comp
        (measurable_pi_apply i)
  have hg_map (p : Nat.Primes) : (primeUnif d r p).map (g p) = primeUnif d r p := by
    have : NeZero ((p : ℕ) ^ r) := ⟨pow_ne_zero r p.prop.ne_zero⟩
    have hmp (i : Fin d) : MeasurePreserving (fun z : ZMod ((p : ℕ) ^ r) ↦ z + -(t i : _))
        (ZMod.uniformMeasure ((p : ℕ) ^ r)) (ZMod.uniformMeasure ((p : ℕ) ^ r)) :=
      ZMod.measurePreserving_add_right ((p : ℕ) ^ r) (-(t i : _))
    have hsf (i : Fin d) : SigmaFinite ((ZMod.uniformMeasure ((p : ℕ) ^ r)).map
        (fun z : ZMod ((p : ℕ) ^ r) ↦ z + -(t i : _))) := by rw [(hmp i).map_eq]; infer_instance
    rw [primeUnif_def, Measure.pi_map_pi (fun i ↦
      (measurable_of_countable (fun z : ZMod ((p : ℕ) ^ r) ↦ z + -(t i : _))).aemeasurable)]
    exact congrArg Measure.pi (funext fun i ↦ (hmp i).map_eq)
  have hshift_eq : shiftConfig (d := d) (r := r) t = fun ω p ↦ g p (ω p) := by
    ext ω p i; simp [shiftConfig_def, g, sub_eq_add_neg]
  rw [modelProb_def, hshift_eq, Measure.infinitePi_map_pi (primeUnif d r) hg_meas]
  exact congrArg Measure.infinitePi (funext hg_map)

private lemma modelProb_mem_of_shift {d r : ℕ} (S : ModelSpace d r → Set (Fin d → ℤ))
    (t : Fin d → ℤ) (hS : ∀ ω, S (shiftConfig t ω) = (fun x ↦ t + x) ⁻¹' S ω) :
    modelProb d r {ω | t ∈ S ω} = modelProb d r {ω | (0 : Fin d → ℤ) ∈ S ω} := by
  have hpre : {ω : ModelSpace d r | t ∈ S ω} = shiftConfig t ⁻¹' {ω | (0 : Fin d → ℤ) ∈ S ω} := by
    ext ω; simp [hS]
  rw [hpre]
  have hmap : (modelProb d r).map (shiftConfigEquiv d r t) = modelProb d r :=
    (measurePreserving_shiftConfig t).map_eq
  have hm := MeasurableEquiv.map_apply (shiftConfigEquiv d r t) (μ := modelProb d r)
    {ω | (0 : Fin d → ℤ) ∈ S ω}
  rw [hmap] at hm; exact hm.symm

theorem modelProb_mem_randomDeepSet (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) (t : Fin d → ℤ) :
    modelProb d r {ω | t ∈ randomDeepSet d r q R ω} =
      modelProb d r {ω | (0 : Fin d → ℤ) ∈ randomDeepSet d r q R ω} :=
  modelProb_mem_of_shift _ t (randomDeepSet_shiftConfig q R t)

theorem measureReal_modelProb_mem_randomDeepSet (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) (t : Fin d → ℤ) :
    (modelProb d r).real {ω | t ∈ randomDeepSet d r q R ω} =
      (modelProb d r).real {ω | (0 : Fin d → ℤ) ∈ randomDeepSet d r q R ω} := by
  simp only [measureReal_def, modelProb_mem_randomDeepSet]

theorem modelProb_mem_randomRepSet (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) (t : Fin d → ℤ) :
    modelProb d r {ω | t ∈ randomRepSet d r q R ω} =
      modelProb d r {ω | (0 : Fin d → ℤ) ∈ randomRepSet d r q R ω} :=
  modelProb_mem_of_shift _ t (randomRepSet_shiftConfig q R t)

theorem measureReal_modelProb_mem_randomRepSet (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) (t : Fin d → ℤ) :
    (modelProb d r).real {ω | t ∈ randomRepSet d r q R ω} =
      (modelProb d r).real {ω | (0 : Fin d → ℤ) ∈ randomRepSet d r q R ω} := by
  simp only [measureReal_def, modelProb_mem_randomRepSet]

theorem modelProb_mem_randomDeepRepSet (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) (t : Fin d → ℤ) :
    modelProb d r {ω | t ∈ randomDeepRepSet d r q R ω} =
      modelProb d r {ω | (0 : Fin d → ℤ) ∈ randomDeepRepSet d r q R ω} :=
  modelProb_mem_of_shift _ t (randomDeepRepSet_shiftConfig q R t)

theorem measureReal_modelProb_mem_randomDeepRepSet (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) (t : Fin d → ℤ) :
    (modelProb d r).real {ω | t ∈ randomDeepRepSet d r q R ω} =
      (modelProb d r).real {ω | (0 : Fin d → ℤ) ∈ randomDeepRepSet d r q R ω} := by
  simp only [measureReal_def, modelProb_mem_randomDeepRepSet]

end Stationarity

/-! ### Finite pattern events, Euler products, and lattice densities -/

section Patterns

/-- The residue count $c_T(p) = \#(T \bmod p^r)$ for finite $T \subseteq \mathbb{Z}^d$. -/
def patternModCount (d r : ℕ) (T : Finset (Fin d → ℤ)) (p : Nat.Primes) : ℕ :=
  (T.image (fun x i ↦ (x i : ZMod ((p : ℕ) ^ r)))).card

theorem patternModCount_def (d r : ℕ) (T : Finset (Fin d → ℤ)) (p : Nat.Primes) :
    patternModCount d r T p = (T.image (fun x i ↦ (x i : ZMod ((p : ℕ) ^ r)))).card := rfl

theorem patternModCount_le_card (d r : ℕ) (T : Finset (Fin d → ℤ)) (p : Nat.Primes) :
    patternModCount d r T p ≤ T.card := Finset.card_image_le

theorem patternModCount_le_pow (d r : ℕ) (T : Finset (Fin d → ℤ)) (p : Nat.Primes) :
    patternModCount d r T p ≤ (p : ℕ) ^ (d * r) := by
  have : NeZero ((p : ℕ) ^ r) := ⟨pow_ne_zero r p.prop.ne_zero⟩
  calc patternModCount d r T p ≤ Fintype.card (PrimeCoord d r p) := Finset.card_le_univ _
    _ = ((p : ℕ) ^ r) ^ d := by simp [ZMod.card, Fintype.card_fin]
    _ = (p : ℕ) ^ (d * r) := by rw [← pow_mul, mul_comm]

@[simp]
theorem patternModCount_empty (d r : ℕ) (p : Nat.Primes) :
    patternModCount d r ∅ p = 0 := by simp [patternModCount_def]

@[simp]
theorem patternModCount_singleton (d r : ℕ) (x : Fin d → ℤ) (p : Nat.Primes) :
    patternModCount d r {x} p = 1 := by simp [patternModCount_def]

theorem patternModCount_mono {d r : ℕ} {T₁ T₂ : Finset (Fin d → ℤ)} (h : T₁ ⊆ T₂)
    (p : Nat.Primes) : patternModCount d r T₁ p ≤ patternModCount d r T₂ p :=
  Finset.card_le_card (Finset.image_subset_image h)

/-- The pattern lattice set
$\{t \in \mathbb{Z}^d : t + T \subseteq \mathcal{V}_{d,r},\;
t + T' \subseteq \mathcal{W}_{d,r}\}$. -/
def patternSet (d r : ℕ) (T T' : Finset (Fin d → ℤ)) : Set (Fin d → ℤ) :=
  {t | (∀ x ∈ T, t + x ∈ rFreeSet d r) ∧ (∀ y ∈ T', t + y ∈ nonRFreeSet d r)}

/-- The pattern event
$\{\omega \in \Omega_{d,r} : T \subseteq \mathcal{V}_\omega,\;
T' \subseteq \mathcal{W}_\omega\}$. -/
def patternEvent (d r : ℕ) (T T' : Finset (Fin d → ℤ)) : Set (ModelSpace d r) :=
  {ω | (∀ x ∈ T, x ∈ randomRFree d r ω) ∧ (∀ y ∈ T', y ∈ randomNonRFree d r ω)}

theorem patternSet_def (d r : ℕ) (T T' : Finset (Fin d → ℤ)) : patternSet d r T T' =
    {t | (∀ x ∈ T, t + x ∈ rFreeSet d r) ∧ (∀ y ∈ T', t + y ∈ nonRFreeSet d r)} := rfl

theorem patternEvent_def (d r : ℕ) (T T' : Finset (Fin d → ℤ)) : patternEvent d r T T' =
    {ω | (∀ x ∈ T, x ∈ randomRFree d r ω) ∧ (∀ y ∈ T', y ∈ randomNonRFree d r ω)} := rfl

@[simp, grind =]
theorem mem_patternSet_iff {d r : ℕ} {T T' : Finset (Fin d → ℤ)} {t : Fin d → ℤ} :
    t ∈ patternSet d r T T' ↔
      (∀ x ∈ T, t + x ∈ rFreeSet d r) ∧ (∀ y ∈ T', t + y ∈ nonRFreeSet d r) := Iff.rfl

@[simp, grind =]
theorem mem_patternEvent_iff {d r : ℕ} {T T' : Finset (Fin d → ℤ)} {ω : ModelSpace d r} :
    ω ∈ patternEvent d r T T' ↔
      (∀ x ∈ T, x ∈ randomRFree d r ω) ∧ (∀ y ∈ T', y ∈ randomNonRFree d r ω) := Iff.rfl

theorem measurableSet_randomNonRFree_mem (d r : ℕ) (x : Fin d → ℤ) :
    MeasurableSet {ω : ModelSpace d r | x ∈ randomNonRFree d r ω} := by
  have heq : {ω : ModelSpace d r | x ∈ randomNonRFree d r ω} =
      ⋃ p : Nat.Primes, ⋂ i : Fin d,
        (fun ω : ModelSpace d r ↦ ω p i) ⁻¹' {(x i : ZMod ((p : ℕ) ^ r))} := by
    ext ω; simp only [Set.mem_ofPred_eq, mem_randomNonRFree_iff, Set.mem_iUnion, Set.mem_iInter,
      Set.mem_preimage, Set.mem_singleton_iff]
    exact exists_congr fun p ↦ forall_congr' fun i ↦ eq_comm
  rw [heq]; exact MeasurableSet.iUnion fun p ↦ MeasurableSet.iInter fun i ↦
    MeasurableSet.of_discrete.preimage ((measurable_pi_apply i).comp (measurable_pi_apply p))

theorem measurableSet_randomRFree_mem (d r : ℕ) (x : Fin d → ℤ) :
    MeasurableSet {ω : ModelSpace d r | x ∈ randomRFree d r ω} := by
  rw [show {ω : ModelSpace d r | x ∈ randomRFree d r ω} =
      {ω : ModelSpace d r | x ∈ randomNonRFree d r ω}ᶜ from by ext ω; simp [randomRFree_def]]
  exact (measurableSet_randomNonRFree_mem d r x).compl

/-- Every finite-pattern event `patternEvent d r T T'` is measurable in `ModelSpace d r`. -/
theorem measurableSet_patternEvent (d r : ℕ) (T T' : Finset (Fin d → ℤ)) :
    MeasurableSet (patternEvent d r T T') := by
  rw [show patternEvent d r T T' =
      (⋂ x ∈ T, {ω : ModelSpace d r | x ∈ randomRFree d r ω}) ∩
        (⋂ y ∈ T', {ω : ModelSpace d r | y ∈ randomNonRFree d r ω}) from by
    ext ω; simp [mem_patternEvent_iff]]
  exact (T.measurableSet_biInter fun x _ ↦ measurableSet_randomRFree_mem d r x).inter
    (T'.measurableSet_biInter fun y _ ↦ measurableSet_randomNonRFree_mem d r y)

/-- The Euler product $\prod_p (1 - c_U(p) / p^{dr})$ for avoiding $U \subseteq \mathbb{Z}^d$. -/
noncomputable def patternAvoidProb (d r : ℕ) (U : Finset (Fin d → ℤ)) : ℝ :=
  ∏' p : Nat.Primes, (1 - (patternModCount d r U p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r))

theorem patternAvoidProb_def (d r : ℕ) (U : Finset (Fin d → ℤ)) : patternAvoidProb d r U =
    ∏' p : Nat.Primes, (1 - (patternModCount d r U p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r)) := rfl

private def badClassFinset (d r : ℕ) (U : Finset (Fin d → ℤ)) (p : Nat.Primes) :
    Finset (PrimeCoord d r p) := U.image (fun x i ↦ (x i : ZMod ((p : ℕ) ^ r)))

private lemma measurableSet_primeCoord_singleton {d r : ℕ} {p : Nat.Primes}
    (v : PrimeCoord d r p) : MeasurableSet ({v} : Set (PrimeCoord d r p)) := by
  rw [show ({v} : Set (PrimeCoord d r p)) =
      ⋂ i : Fin d, (fun u : PrimeCoord d r p ↦ u i) ⁻¹' {v i} from by ext u; simp [funext_iff]]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.of_discrete.preimage (measurable_pi_apply i)

private lemma toReal_primeUnif_badClassFinset_compl (d r : ℕ) (U : Finset (Fin d → ℤ))
    (p : Nat.Primes) :
    (primeUnif d r p (badClassFinset d r U p : Set (PrimeCoord d r p))ᶜ).toReal =
      1 - (patternModCount d r U p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r) := by
  have hmem_meas : MeasurableSet (badClassFinset d r U p : Set (PrimeCoord d r p)) := by
    rw [show (badClassFinset d r U p : Set (PrimeCoord d r p)) =
        ⋃ v ∈ badClassFinset d r U p, {v} from by ext v; simp]
    exact Finset.measurableSet_biUnion _ fun v _ ↦ measurableSet_primeCoord_singleton v
  have hm : primeUnif d r p (badClassFinset d r U p : Set (PrimeCoord d r p)) =
      (patternModCount d r U p : ℝ≥0∞) * (((p : ℕ) : ℝ≥0∞) ^ (d * r))⁻¹ := by
    rw [show (badClassFinset d r U p : Set (PrimeCoord d r p)) =
        ⋃ v ∈ badClassFinset d r U p, {v} from by ext v; simp,
      measure_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
        (fun v _ ↦ measurableSet_primeCoord_singleton v)]
    simp [primeUnif_singleton, badClassFinset, patternModCount_def]
  have hle : (patternModCount d r U p : ℝ≥0∞) * (((p : ℕ) : ℝ≥0∞) ^ (d * r))⁻¹ ≤ 1 := by
    have h1 : (patternModCount d r U p : ℝ≥0∞) ≤ ((p : ℕ) : ℝ≥0∞) ^ (d * r) := by
      exact_mod_cast patternModCount_le_pow d r U p
    calc (patternModCount d r U p : ℝ≥0∞) * (((p : ℕ) : ℝ≥0∞) ^ (d * r))⁻¹
        ≤ (((p : ℕ) : ℝ≥0∞) ^ (d * r)) * (((p : ℕ) : ℝ≥0∞) ^ (d * r))⁻¹ := by gcongr
      _ = 1 := ENNReal.mul_inv_cancel (pow_ne_zero _ (Nat.cast_ne_zero.mpr p.prop.ne_zero))
          (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
  rw [prob_compl_eq_one_sub hmem_meas, hm, ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_eq_mul_inv]

/-- Absolute summability of the Euler-product terms $\sum_p c_U(p) / p^{dr}$ when $dr > 1$. -/
theorem summable_patternAvoid_ratio {d r : ℕ} (hdr : 1 < d * r) (U : Finset (Fin d → ℤ)) :
    Summable (fun p : Nat.Primes ↦
      (patternModCount d r U p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r)) := by
  have hhdr : (1 : ℝ) < ((d * r : ℕ) : ℝ) := by exact_mod_cast hdr
  have hsum : Summable (fun p : Nat.Primes ↦
      (U.card : ℝ) * (((p : ℕ) : ℝ) ^ ((d * r : ℕ) : ℝ))⁻¹) :=
    ((summable_prime_gt_rpow_inv 0 hhdr).congr fun p ↦ by
      simp [Nat.cast_pos.mpr p.prop.pos]).mul_left (U.card : ℝ)
  refine hsum.of_nonneg_of_le (fun _ ↦ by positivity) fun p ↦ ?_
  rw [div_eq_mul_inv, Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast patternModCount_le_card d r U p) (by positivity)

/-- The Euler product for avoiding $U$ converges to $\mathbb{P}(U \subseteq \mathcal{V}_\omega)$. -/
theorem hasProd_patternAvoid (d r : ℕ) (U : Finset (Fin d → ℤ)) :
    HasProd (fun p : Nat.Primes ↦
      1 - (patternModCount d r U p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r))
      ((modelProb d r).real (patternEvent d r U ∅)) := by
  let g (p : Nat.Primes) : ℝ≥0∞ :=
    primeUnif d r p (badClassFinset d r U p : Set (PrimeCoord d r p))ᶜ
  have hev_pi : patternEvent d r U ∅ =
      Set.univ.pi (fun p : Nat.Primes ↦ (badClassFinset d r U p : Set (PrimeCoord d r p))ᶜ) := by
    ext ω; simp only [mem_patternEvent_iff, notMem_empty, false_imp_iff, implies_true, and_true,
      mem_randomRFree_iff, Set.mem_pi, Set.mem_univ, Set.mem_compl_iff, mem_coe,
      badClassFinset, Finset.mem_image, not_exists, not_and, true_imp_iff]
    exact ⟨fun h p x hx heq ↦ let ⟨i, hi⟩ := h x hx p; hi (congrFun heq i),
      fun h x hx p ↦ by by_contra hall; push Not at hall; exact h p x hx (funext hall)⟩
  have hmeas : modelProb d r (patternEvent d r U ∅) = ∏' p : Nat.Primes, g p := by
    rw [modelProb_def, hev_pi]
    refine Measure.infinitePi_pi_univ (primeUnif d r) fun p ↦ MeasurableSet.compl ?_
    rw [show (badClassFinset d r U p : Set (PrimeCoord d r p)) =
        ⋃ v ∈ badClassFinset d r U p, {v} from by ext v; simp]
    exact Finset.measurableSet_biUnion _ fun v _ ↦ measurableSet_primeCoord_singleton v
  have htend_enn : Tendsto (fun s : Finset Nat.Primes ↦ ∏ p ∈ s, g p)
      atTop (𝓝 (∏' p : Nat.Primes, g p)) := by
    rw [ENNReal.tprod_eq_iInf_prod (by simp [g, prob_le_one])]
    exact tendsto_atTop_iInf (Finset.prod_anti_set_of_le_one (by simp [g, prob_le_one]))
  have htend_real : Tendsto (fun s : Finset Nat.Primes ↦ (∏ p ∈ s, g p).toReal)
      atTop (𝓝 (∏' p : Nat.Primes, g p).toReal) :=
    (ENNReal.tendsto_toReal (hmeas ▸ measure_ne_top _ _)).comp htend_enn
  rw [HasProd, SummationFilter.unconditional_filter, measureReal_def, hmeas]
  refine htend_real.congr fun s ↦ ?_
  rw [ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun p _ ↦ toReal_primeUnif_badClassFinset_compl d r U p

theorem multipliable_patternAvoid (d r : ℕ) (U : Finset (Fin d → ℤ)) :
    Multipliable (fun p : Nat.Primes ↦
      1 - (patternModCount d r U p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r)) :=
  ⟨_, hasProd_patternAvoid d r U⟩

/-- Model probability formula $\mathbb{P}(U \subseteq \mathcal{V}_\omega) =
\prod_p (1 - c_U(p)/p^{dr})$. -/
theorem patternAvoid_prob_eq_tprod (d r : ℕ) (U : Finset (Fin d → ℤ)) :
    (modelProb d r).real (patternEvent d r U ∅) = patternAvoidProb d r U :=
  (hasProd_patternAvoid d r U).tprod_eq.symm

theorem patternAvoidProb_eq_zero_of_eq_zero {d r : ℕ} {U : Finset (Fin d → ℤ)} {p₀ : Nat.Primes}
    (hp₀ : 1 - (patternModCount d r U p₀ : ℝ) / ((p₀ : ℕ) : ℝ) ^ (d * r) = 0) :
    patternAvoidProb d r U = 0 := by
  have hp := hasProd_patternAvoid d r U
  rw [patternAvoid_prob_eq_tprod, HasProd, SummationFilter.unconditional_filter] at hp
  exact tendsto_nhds_unique hp (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨{p₀}, fun s hs ↦
    (Finset.prod_eq_zero (hs (Finset.mem_singleton_self p₀)) hp₀).symm⟩))

theorem patternAvoidProb_pos_of_forall_lt {d r : ℕ} (hdr : 1 < d * r) (U : Finset (Fin d → ℤ))
    (hlt : ∀ p : Nat.Primes, patternModCount d r U p < (p : ℕ) ^ (d * r)) :
    0 < patternAvoidProb d r U := by
  let f (p : Nat.Primes) : ℝ := -((patternModCount d r U p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r))
  have hf_pos (p : Nat.Primes) : 0 < 1 + f p := by
    have hlt_r : (patternModCount d r U p : ℝ) < ((p : ℕ) : ℝ) ^ (d * r) := by exact_mod_cast hlt p
    dsimp only [f]
    linarith [(div_lt_one (pow_pos (Nat.cast_pos.mpr p.prop.pos) (d * r))).mpr hlt_r]
  have hexp := Real.rexp_tsum_eq_tprod hf_pos
    (Real.summable_log_one_add_of_summable (summable_patternAvoid_ratio hdr U).neg)
  have heq : (fun p : Nat.Primes ↦ 1 + f p) =
      fun p ↦ 1 - (patternModCount d r U p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r) := by ext p; ring
  rw [patternAvoidProb_def, ← heq, ← hexp]; exact Real.exp_pos _

end Patterns

end Papers.arxiv_2609_25457
