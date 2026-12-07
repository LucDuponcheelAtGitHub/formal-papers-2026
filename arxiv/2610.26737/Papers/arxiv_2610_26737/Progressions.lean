module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Harrison Lemley and David Chew,
"The sum-product conjecture holds for fixed-field lattice product constructions",
arXiv:2610.26737 (v2), https://arxiv.org/abs/2610.26737. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.NumberField.Basic

import Papers.arxiv_2610_26737.Defs
import Papers.arxiv_2610_26737.MaximalSumset

/-!
# Arithmetic–Geometric Progression Products

This module formalizes the arithmetic–geometric progression product construction and its
asymptotically maximal sumset theorem in a fixed number field $F$.

Given $K \ge 1$ arithmetic progressions $P_n^k = \{a_k + (i - 1) d_k : 1 \le i \le n\}$ with
nonzero common differences $d_k \in F^\times$ and $K$ geometric progressions
$G_n^k = \{r_k^j : 1 \le j \le n\}$ with nonzero common ratios $r_k \in F^\times$, let
$P_n = P_n^1 + \cdots + P_n^K$, $G_n = G_n^1 \cdots G_n^K$, and $A_n = P_n G_n$. When at least one
ratio $r_k$ is not a root of unity, the finitely generated subgroup
$\Gamma = \langle r_1, \ldots, r_K \rangle \le F^\times$ has positive torsion-free rank
$\rho \ge 1$, the exponent image of $G_n$ lies in an $O(n)$-box while containing at least $n^\rho$
distinct vectors via $\rho$ $\mathbb{Q}$-linearly independent generator exponents, and clearing
denominators over $\mathbb{Z}$ bounds the ratio height of $P_n$ by $O(\log n)$. Specializing the
low-ratio-height maximal sumset estimate at scale $Y = n$ yields
$|A_n + A_n| / |A_n|^2 = 1 / 2 + O\bigl((\log n)^C / n\bigr)$ as $n \to \infty$.

## Main declarations

* `Papers.arxiv_2610_26737.arithProgSet`, `Papers.arxiv_2610_26737.geomProgSet`: single length-$n$
  arithmetic and geometric progressions $P_n^k$ and $G_n^k$ in $F$.
* `Papers.arxiv_2610_26737.arithProgSum`, `Papers.arxiv_2610_26737.geomProgProd`,
  `Papers.arxiv_2610_26737.arithGeomProdSet`: the iterated Minkowski sum $P_n = \sum_k P_n^k$,
  iterated pointwise product $G_n = \prod_k G_n^k$, and progression product set $A_n = P_n G_n$,
  together with membership characterizations and finiteness lemmas
  (`Papers.arxiv_2610_26737.mem_arithProgSum_iff`, `Papers.arxiv_2610_26737.mem_geomProgProd_iff`,
  `Papers.arxiv_2610_26737.finite_arithProgSum`, `Papers.arxiv_2610_26737.finite_geomProgProd`,
  `Papers.arxiv_2610_26737.finite_arithGeomProdSet`).
* `Papers.arxiv_2610_26737.exists_maximal_sumset_arithGeomProdSet_bound`: explicit uniform error
  bound $\bigl||A_n + A_n| / |A_n|^2 - 1 / 2\bigr| \le C_{\mathrm{err}} (\log n)^C / n$ for all $n
  \ge 2$.
* `Papers.arxiv_2610_26737.maximal_sumset_arithGeomProdSet`: asymptotic Landau `IsBigO` formulation
  $|A_n + A_n| / |A_n|^2 - 1 / 2 = O\bigl((\log n)^C / n\bigr)$ as $n \to \infty$.
* `Papers.arxiv_2610_26737.maximal_sumset_dyadic_arithGeomProdSet_rat`: concrete non-vacuity
  specialization to the rational dyadic progression product $\{0, \ldots, n - 1\} \cdot \{2^1,
  \ldots, 2^n\} \subseteq \mathbb{Q}$.

## Source correspondence

Anchored to `arXiv:2610.26737v2` (`main.tex`):
* Section 5.2 (lines 1789–1805): `Papers.arxiv_2610_26737.arithProgSet`,
  `Papers.arxiv_2610_26737.geomProgSet`, `Papers.arxiv_2610_26737.arithProgSum`,
  `Papers.arxiv_2610_26737.geomProgProd`, `Papers.arxiv_2610_26737.arithGeomProdSet`.
* Section 5.2, Corollary 5.2:
  `Papers.arxiv_2610_26737.exists_maximal_sumset_arithGeomProdSet_bound`,
  `Papers.arxiv_2610_26737.maximal_sumset_arithGeomProdSet`.

## Formalization notes

None.
-/

public section

open scoped NumberField Pointwise

namespace Papers.arxiv_2610_26737

open NumberField

/-! ### Arithmetic and geometric progression product sets -/

section Definitions

variable {F : Type*} [Field F]

/-- The length-$n$ arithmetic progression $\{a + (i - 1) d : i \in \{1, \ldots, n\}\} \subseteq F$
with initial term $a \in F$ and common difference $d \in F$. -/
def arithProgSet (a d : F) (n : ℕ) : Set F :=
  (fun i : ℕ ↦ a + ((i : ℤ) - 1 : F) * d) '' Set.Icc 1 n

/-- Defining formula for `Papers.arxiv_2610_26737.arithProgSet`. -/
theorem arithProgSet_def (a d : F) (n : ℕ) :
    arithProgSet a d n = (fun i : ℕ ↦ a + ((i : ℤ) - 1 : F) * d) '' Set.Icc 1 n :=
  (rfl)

@[simp, grind =]
theorem mem_arithProgSet_iff {a d : F} {n : ℕ} {x : F} :
    x ∈ arithProgSet a d n ↔ ∃ i ∈ Set.Icc 1 n, a + ((i : ℤ) - 1 : F) * d = x :=
  Iff.rfl

/-- Every length-$n$ arithmetic progression `arithProgSet a d n` is finite. -/
theorem finite_arithProgSet (a d : F) (n : ℕ) : (arithProgSet a d n).Finite :=
  (Set.finite_Icc 1 n).image _

/-- The length-$n$ geometric progression $\{r^j : j \in \{1, \ldots, n\}\} \subseteq F$ with common
ratio $r \in F$. -/
def geomProgSet (r : F) (n : ℕ) : Set F :=
  (fun j : ℕ ↦ r ^ j) '' Set.Icc 1 n

/-- Defining formula for `Papers.arxiv_2610_26737.geomProgSet`. -/
theorem geomProgSet_def (r : F) (n : ℕ) :
    geomProgSet r n = (fun j : ℕ ↦ r ^ j) '' Set.Icc 1 n :=
  (rfl)

@[simp, grind =]
theorem mem_geomProgSet_iff {r : F} {n : ℕ} {x : F} :
    x ∈ geomProgSet r n ↔ ∃ j ∈ Set.Icc 1 n, r ^ j = x :=
  Iff.rfl

/-- Every length-$n$ geometric progression `geomProgSet r n` is finite. -/
theorem finite_geomProgSet (r : F) (n : ℕ) : (geomProgSet r n).Finite :=
  (Set.finite_Icc 1 n).image _

/-- The Minkowski sum $P_n = \sum_{k=1}^K P_n^k$ of $K$ length-$n$ arithmetic progressions in
$F$. -/
def arithProgSum {K : ℕ} (a d : Fin K → F) (n : ℕ) : Set F :=
  ∑ k : Fin K, arithProgSet (a k) (d k) n

/-- Defining formula for `Papers.arxiv_2610_26737.arithProgSum`. -/
theorem arithProgSum_def {K : ℕ} (a d : Fin K → F) (n : ℕ) :
    arithProgSum a d n = ∑ k : Fin K, arithProgSet (a k) (d k) n :=
  (rfl)

private lemma mem_finset_sum_arithProgSet_iff {K : ℕ} (a d : Fin K → F) (n : ℕ)
    (s : Finset (Fin K)) (x : F) :
    x ∈ (∑ k ∈ s, arithProgSet (a k) (d k) n) ↔
      ∃ i : Fin K → ℕ, (∀ k ∈ s, i k ∈ Set.Icc 1 n) ∧
        ∑ k ∈ s, (a k + ((i k : ℤ) - 1 : F) * d k) = x := by
  induction s using Finset.induction generalizing x with
  | empty =>
    simp only [Finset.sum_empty, Set.mem_zero, Finset.notMem_empty, IsEmpty.forall_iff,
      implies_true, true_and]
    exact ⟨fun hx ↦ ⟨fun _ ↦ 1, hx.symm⟩, fun ⟨_, hx⟩ ↦ hx.symm⟩
  | insert k₀ s hk₀ ih =>
    rw [Finset.sum_insert hk₀, Set.mem_add]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      obtain ⟨i₀, hi₀, rfl⟩ := mem_arithProgSet_iff.mp hy
      obtain ⟨i_s, hi_s, rfl⟩ := (ih z).mp hz
      refine ⟨Function.update i_s k₀ i₀, ?_, ?_⟩
      · intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk_s
        · simpa using hi₀
        · have hne : k ≠ k₀ := fun h ↦ hk₀ (h ▸ hk_s)
          simpa [Function.update_of_ne hne] using hi_s k hk_s
      · rw [Finset.sum_insert hk₀, Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun k hk_s ↦ ?_
        have hne : k ≠ k₀ := fun h ↦ hk₀ (h ▸ hk_s)
        rw [Function.update_of_ne hne]
    · rintro ⟨i, hi, rfl⟩
      refine ⟨a k₀ + ((i k₀ : ℤ) - 1 : F) * d k₀,
        mem_arithProgSet_iff.mpr ⟨i k₀, hi k₀ (Finset.mem_insert_self k₀ s), rfl⟩,
        ∑ k ∈ s, (a k + ((i k : ℤ) - 1 : F) * d k),
        (ih _).mpr ⟨i, fun k hk ↦ hi k (Finset.mem_insert_of_mem hk), rfl⟩,
        by rw [Finset.sum_insert hk₀]⟩

@[simp, grind =]
theorem mem_arithProgSum_iff {K : ℕ} {a d : Fin K → F} {n : ℕ} {x : F} :
    x ∈ arithProgSum a d n ↔
      ∃ i : Fin K → ℕ, (∀ k, i k ∈ Set.Icc 1 n) ∧
        ∑ k, (a k + ((i k : ℤ) - 1 : F) * d k) = x := by
  rw [arithProgSum_def, mem_finset_sum_arithProgSet_iff]
  simp

/-- Every iterated arithmetic-progression sum `arithProgSum a d n` is finite. -/
theorem finite_arithProgSum {K : ℕ} (a d : Fin K → F) (n : ℕ) :
    (arithProgSum a d n).Finite := by
  rw [arithProgSum_def]
  have hfin : ∀ s : Finset (Fin K), (∑ k ∈ s, arithProgSet (a k) (d k) n).Finite := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert k s hk ih =>
      rw [Finset.sum_insert hk]
      exact (finite_arithProgSet (a k) (d k) n).add ih
  exact hfin Finset.univ

/-- The pointwise product $G_n = \prod_{k=1}^K G_n^k$ of $K$ length-$n$ geometric progressions in
$F$. -/
def geomProgProd {K : ℕ} (r : Fin K → F) (n : ℕ) : Set F :=
  ∏ k : Fin K, geomProgSet (r k) n

/-- Defining formula for `Papers.arxiv_2610_26737.geomProgProd`. -/
theorem geomProgProd_def {K : ℕ} (r : Fin K → F) (n : ℕ) :
    geomProgProd r n = ∏ k : Fin K, geomProgSet (r k) n :=
  (rfl)

private lemma mem_finset_prod_geomProgSet_iff {K : ℕ} (r : Fin K → F) (n : ℕ)
    (s : Finset (Fin K)) (x : F) :
    x ∈ (∏ k ∈ s, geomProgSet (r k) n) ↔
      ∃ j : Fin K → ℕ, (∀ k ∈ s, j k ∈ Set.Icc 1 n) ∧
        ∏ k ∈ s, r k ^ j k = x := by
  induction s using Finset.induction generalizing x with
  | empty =>
    simp only [Finset.prod_empty, Set.mem_one, Finset.notMem_empty, IsEmpty.forall_iff,
      implies_true, true_and]
    exact ⟨fun hx ↦ ⟨fun _ ↦ 1, hx.symm⟩, fun ⟨_, hx⟩ ↦ hx.symm⟩
  | insert k₀ s hk₀ ih =>
    rw [Finset.prod_insert hk₀, Set.mem_mul]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      obtain ⟨j₀, hj₀, rfl⟩ := mem_geomProgSet_iff.mp hy
      obtain ⟨j_s, hj_s, rfl⟩ := (ih z).mp hz
      refine ⟨Function.update j_s k₀ j₀, ?_, ?_⟩
      · intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk_s
        · simpa using hj₀
        · have hne : k ≠ k₀ := fun h ↦ hk₀ (h ▸ hk_s)
          simpa [Function.update_of_ne hne] using hj_s k hk_s
      · rw [Finset.prod_insert hk₀, Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun k hk_s ↦ ?_
        have hne : k ≠ k₀ := fun h ↦ hk₀ (h ▸ hk_s)
        rw [Function.update_of_ne hne]
    · rintro ⟨j, hj, rfl⟩
      refine ⟨r k₀ ^ j k₀,
        mem_geomProgSet_iff.mpr ⟨j k₀, hj k₀ (Finset.mem_insert_self k₀ s), rfl⟩,
        ∏ k ∈ s, r k ^ j k,
        (ih _).mpr ⟨j, fun k hk ↦ hj k (Finset.mem_insert_of_mem hk), rfl⟩,
        by rw [Finset.prod_insert hk₀]⟩

@[simp, grind =]
theorem mem_geomProgProd_iff {K : ℕ} {r : Fin K → F} {n : ℕ} {x : F} :
    x ∈ geomProgProd r n ↔
      ∃ j : Fin K → ℕ, (∀ k, j k ∈ Set.Icc 1 n) ∧ ∏ k, r k ^ j k = x := by
  rw [geomProgProd_def, mem_finset_prod_geomProgSet_iff]
  simp

/-- Every iterated geometric-progression product `geomProgProd r n` is finite. -/
theorem finite_geomProgProd {K : ℕ} (r : Fin K → F) (n : ℕ) :
    (geomProgProd r n).Finite := by
  rw [geomProgProd_def]
  have hfin : ∀ s : Finset (Fin K), (∏ k ∈ s, geomProgSet (r k) n).Finite := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert k s hk ih =>
      rw [Finset.prod_insert hk]
      exact (finite_geomProgSet (r k) n).mul ih
  exact hfin Finset.univ

/-- The arithmetic–geometric progression product set $A_n = P_n G_n \subseteq F$ formed by
multiplying `arithProgSum a d n` and `geomProgProd r n`. -/
def arithGeomProdSet {K : ℕ} (a d r : Fin K → F) (n : ℕ) : Set F :=
  arithProgSum a d n * geomProgProd r n

/-- Defining formula for `Papers.arxiv_2610_26737.arithGeomProdSet`. -/
theorem arithGeomProdSet_def {K : ℕ} (a d r : Fin K → F) (n : ℕ) :
    arithGeomProdSet a d r n = arithProgSum a d n * geomProgProd r n :=
  (rfl)

/-- Every arithmetic–geometric progression product set `arithGeomProdSet a d r n` is finite. -/
theorem finite_arithGeomProdSet {K : ℕ} (a d r : Fin K → F) (n : ℕ) :
    (arithGeomProdSet a d r n).Finite :=
  (finite_arithProgSum a d n).mul (finite_geomProgProd r n)

end Definitions

/-! ### Auxiliary lattice, basis-extraction, and height lemmas -/

section Helpers

/-- Any finitely generated subgroup $\Gamma \le F^\times$ admits a coordinate isomorphism
$\psi : \Gamma / \Gamma_{\mathrm{tors}} \xrightarrow{\sim} \mathbb{Z}^\rho$ where
$\rho = \mathrm{finrank}_{\mathbb{Z}}(\Gamma / \Gamma_{\mathrm{tors}})$. -/
private lemma nonempty_quotient_torsion_mulEquiv {F : Type*} [Field F] (Γ : Subgroup Fˣ)
    (hΓ : Γ.FG) :
    Nonempty ((Γ ⧸ CommGroup.torsion Γ) ≃*
      Multiplicative (Fin (Module.finrank ℤ (Additive (Γ ⧸ CommGroup.torsion Γ))) → ℤ)) := by
  have hfg_grp : Group.FG Γ := (Group.fg_iff_subgroup_fg Γ).mpr hΓ
  have hfg_quot : Group.FG (Γ ⧸ CommGroup.torsion Γ) :=
    Group.fg_of_surjective (QuotientGroup.mk'_surjective (CommGroup.torsion Γ))
  have hfg_add : AddGroup.FG (Additive (Γ ⧸ CommGroup.torsion Γ)) :=
    GroupFG.iff_add_fg.mp hfg_quot
  have hfin_mod : Module.Finite ℤ (Additive (Γ ⧸ CommGroup.torsion Γ)) :=
    Module.Finite.iff_addGroup_fg.mpr hfg_add
  have htf : Module.IsTorsionFree ℤ (Additive (Γ ⧸ CommGroup.torsion Γ)) := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun n a hna ↦ ?_
    by_cases hn : n = 0
    · exact Or.inl hn
    · right
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (Additive.toMul a)
      have ha : a = Additive.ofMul (QuotientGroup.mk g) := by rw [hg, ofMul_toMul]
      rw [ha] at hna ⊢
      have hzpow : QuotientGroup.mk (g ^ n) = (1 : Γ ⧸ CommGroup.torsion Γ) := by
        have h1 : Additive.ofMul ((QuotientGroup.mk g : Γ ⧸ CommGroup.torsion Γ) ^ n) = 0 := by
          rwa [ofMul_zpow]
        rw [← QuotientGroup.mk_zpow] at h1
        exact Additive.ofMul.injective h1
      have htor_zpow : g ^ n ∈ CommGroup.torsion Γ := (QuotientGroup.eq_one_iff _).mp hzpow
      obtain ⟨k, hk_pos, hk⟩ :=
        isOfFinOrder_iff_pow_eq_one.mp ((CommGroup.mem_torsion _).mp htor_zpow)
      have hnatAbs_pos : 0 < n.natAbs := Int.natAbs_pos.mpr hn
      have hpow_natAbs : (g ^ n.natAbs) ^ k = 1 := by
        rcases Int.natAbs_eq n with hn_eq | hn_eq
        · have hcast : g ^ n = g ^ n.natAbs := by
            conv_lhs => rw [hn_eq]
            rw [zpow_natCast]
          rwa [← hcast]
        · have hcast : g ^ n = (g ^ n.natAbs)⁻¹ := by
            conv_lhs => rw [hn_eq]
            rw [zpow_neg, zpow_natCast]
          rw [hcast, inv_pow, inv_eq_one] at hk
          exact hk
      have hgtor : g ∈ CommGroup.torsion Γ := by
        rw [CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
        exact ⟨n.natAbs * k, Nat.mul_pos hnatAbs_pos hk_pos, by rwa [pow_mul]⟩
      have hmk1 : (QuotientGroup.mk g : Γ ⧸ CommGroup.torsion Γ) = 1 :=
        (QuotientGroup.eq_one_iff g).mpr hgtor
      rw [hmk1, ofMul_one]
  have hfree : Module.Free ℤ (Additive (Γ ⧸ CommGroup.torsion Γ)) :=
    Module.free_of_finite_type_torsion_free'
  let b := Module.finBasis ℤ (Additive (Γ ⧸ CommGroup.torsion Γ))
  exact ⟨{
    toFun q := Multiplicative.ofAdd (b.equivFun (Additive.ofMul q))
    invFun z := Additive.toMul (b.equivFun.symm (Multiplicative.toAdd z))
    left_inv q := by
      dsimp only
      rw [toAdd_ofAdd, LinearEquiv.symm_apply_apply, toMul_ofMul]
    right_inv z := by
      dsimp only
      rw [ofMul_toMul, LinearEquiv.apply_symm_apply, ofAdd_toAdd]
    map_mul' q₁ q₂ := by rw [ofMul_mul, map_add, ofAdd_add] }⟩

/-- If vectors $v_1, \ldots, v_K \in \mathbb{Z}^\rho$ span $\mathbb{Z}^\rho$ over $\mathbb{Z}$, then
some $\rho$-element subfamily indexed by an injective map $\mathrm{idx} : \mathrm{Fin}\,\rho \to
\mathrm{Fin}\,K$ has injective $\mathbb{Z}$-linear combinations. -/
private lemma exists_injective_subfamily_of_span_eq_top {K ρ : ℕ} (v : Fin K → (Fin ρ → ℤ))
    (hspan : ⊤ ≤ Submodule.span ℤ (Set.range v)) :
    ∃ idx : Fin ρ → Fin K, Function.Injective idx ∧
      ∀ c₁ c₂ : Fin ρ → ℤ,
        (∑ l : Fin ρ, c₁ l • v (idx l)) = (∑ l : Fin ρ, c₂ l • v (idx l)) → c₁ = c₂ := by
  classical
  let vQ : Fin K → (Fin ρ → ℚ) := fun k i ↦ (v k i : ℚ)
  let castZ : (Fin ρ → ℤ) →+ (Fin ρ → ℚ) :=
    { toFun z i := (z i : ℚ)
      map_zero' := by ext; simp
      map_add' x y := by ext; simp }
  have hcast_span : ∀ z ∈ Submodule.span ℤ (Set.range v),
      castZ z ∈ Submodule.span ℚ (Set.range vQ) := by
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨k, rfl⟩
    · rw [map_zero]
      exact Submodule.zero_mem _
    · intro x y _ _ ihx ihy
      rw [map_add]
      exact Submodule.add_mem _ ihx ihy
    · intro c x _ ihx
      have hsmul : castZ (c • x) = (c : ℚ) • castZ x := by
        ext i
        simp [castZ, zsmul_eq_mul]
      rw [hsmul]
      exact Submodule.smul_mem _ (c : ℚ) ihx
  have hspanQ : ⊤ ≤ Submodule.span ℚ (Set.range vQ) := by
    intro w _
    have hw_eq : w = ∑ j : Fin ρ, w j • Pi.single j (1 : ℚ) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hw_eq]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (w j) ?_
    have hsingle : castZ (Pi.single j (1 : ℤ)) = Pi.single j (1 : ℚ) := by
      ext i
      by_cases hij : i = j
      · subst hij; simp [castZ]
      · simp [castZ, Pi.single_eq_of_ne hij]
    rw [← hsingle]
    exact hcast_span _ (hspan Submodule.mem_top)
  let B := Module.Basis.ofSpan hspanQ
  have hsub : (linearIndepOn_empty ℚ (id : (Fin ρ → ℚ) → (Fin ρ → ℚ))).extend
      (Set.empty_subset (Set.range vQ)) ⊆ Set.range vQ :=
    LinearIndepOn.extend_subset _ _
  have hfin_idx : Finite ((linearIndepOn_empty ℚ (id : (Fin ρ → ℚ) → (Fin ρ → ℚ))).extend
      (Set.empty_subset (Set.range vQ))) :=
    ((Set.finite_range vQ).subset hsub).to_subtype
  let _ : Fintype ((linearIndepOn_empty ℚ (id : (Fin ρ → ℚ) → (Fin ρ → ℚ))).extend
      (Set.empty_subset (Set.range vQ))) := Fintype.ofFinite _
  have hcard : Fintype.card ((linearIndepOn_empty ℚ (id : (Fin ρ → ℚ) → (Fin ρ → ℚ))).extend
      (Set.empty_subset (Set.range vQ))) = ρ := by
    have h1 := Module.finrank_eq_card_basis B
    rw [Module.finrank_fin_fun ℚ] at h1
    exact h1.symm
  let e := Fintype.equivFinOfCardEq hcard
  let B' : Module.Basis (Fin ρ) ℚ (Fin ρ → ℚ) := B.reindex e
  have hB'_mem : ∀ l : Fin ρ, B' l ∈ Set.range vQ := fun l ↦ by
    rw [Module.Basis.reindex_apply]
    exact Module.Basis.ofSpan_subset hspanQ (Set.mem_range_self (e.symm l))
  let idx : Fin ρ → Fin K := fun l ↦ (hB'_mem l).choose
  have hidx_spec : ∀ l : Fin ρ, vQ (idx l) = B' l := fun l ↦ (hB'_mem l).choose_spec
  have hidx_inj : Function.Injective idx := by
    intro l₁ l₂ h
    apply B'.injective
    rw [← hidx_spec l₁, ← hidx_spec l₂, h]
  refine ⟨idx, hidx_inj, fun c₁ c₂ hsum ↦ ?_⟩
  have hsumQ : (∑ l : Fin ρ, (c₁ l : ℚ) • B' l) = ∑ l : Fin ρ, (c₂ l : ℚ) • B' l := by
    have hcast := congrArg castZ hsum
    have hside : ∀ c : Fin ρ → ℤ,
        castZ (∑ l : Fin ρ, c l • v (idx l)) = ∑ l : Fin ρ, (c l : ℚ) • B' l := by
      intro c
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← hidx_spec l]
      ext i
      simp [castZ, vQ, zsmul_eq_mul]
    rwa [hside c₁, hside c₂] at hcast
  funext l₀
  have hrepr : ∀ c : Fin ρ → ℤ,
      B'.repr (∑ l : Fin ρ, (c l : ℚ) • B' l) l₀ = (c l₀ : ℚ) := by
    intro c
    simp [map_sum, map_smul, Module.Basis.repr_self, Finsupp.single_apply]
  have heqQ : (c₁ l₀ : ℚ) = (c₂ l₀ : ℚ) := by
    rw [← hrepr c₁, hsumQ, hrepr c₂]
  exact Int.cast_injective heqQ

variable {F : Type*} [Field F]

/-- When $K \ge 1$, $d_k \ne 0$ for all $k$, and $n \ge 2$, the nonzero part
`arithProgSum a d n \ {0}` is nonempty because varying the first index between $1$ and $2$ produces
two distinct elements of `arithProgSum a d n`. -/
private lemma nonempty_arithProgSum_sdiff_zero {K : ℕ} (hK : 1 ≤ K)
    (a d : Fin K → F) (hd : ∀ k, d k ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    (arithProgSum a d n \ {0}).Nonempty := by
  let k₀ : Fin K := ⟨0, hK⟩
  let i₁ : Fin K → ℕ := fun _ ↦ 1
  let i₂ : Fin K → ℕ := Function.update i₁ k₀ 2
  set x₁ : F := ∑ k : Fin K, (a k + ((i₁ k : ℤ) - 1 : F) * d k)
  set x₂ : F := ∑ k : Fin K, (a k + ((i₂ k : ℤ) - 1 : F) * d k)
  have hx₁_mem : x₁ ∈ arithProgSum a d n :=
    mem_arithProgSum_iff.mpr ⟨i₁, fun _ ↦ ⟨le_rfl, by dsimp [i₁]; omega⟩, rfl⟩
  have hx₂_mem : x₂ ∈ arithProgSum a d n := by
    refine mem_arithProgSum_iff.mpr ⟨i₂, fun k ↦ ?_, rfl⟩
    by_cases hk : k = k₀
    · subst hk
      dsimp only [i₂]
      rw [Function.update_self]
      exact ⟨by omega, hn⟩
    · dsimp only [i₂, i₁]
      rw [Function.update_of_ne hk]
      exact ⟨le_rfl, by omega⟩
  have hdiff : x₂ - x₁ = d k₀ := by
    dsimp only [x₁, x₂]
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k₀]
    · dsimp only [i₁, i₂]
      rw [Function.update_self]
      push_cast
      ring
    · intro k _ hk
      dsimp only [i₂]
      rw [Function.update_of_ne hk, sub_self]
    · intro hk₀
      exact absurd (Finset.mem_univ k₀) hk₀
  have hne : x₁ ≠ x₂ := by
    intro heq
    apply hd k₀
    rw [← hdiff, heq, sub_self]
  by_cases hx₁0 : x₁ = 0
  · refine ⟨x₂, hx₂_mem, ?_⟩
    rw [Set.mem_singleton_iff]
    exact fun hx₂0 ↦ hne (hx₁0.trans hx₂0.symm)
  · exact ⟨x₁, hx₁_mem, hx₁0⟩

/-- Given generators $g_k \in \Gamma$ lifting $r_k \in F^\times$ whose exponent vectors
$v_k = \psi(\pi(g_k))$ span $\mathbb{Z}^\rho$, the geometric progression product `geomProgProd r n`
lifts to subsets $G_{\Gamma, n} \subseteq \Gamma$ satisfying `IsMulLatticeSetAt ψ 1 C_G n` for all
$n \ge 2$. -/
private lemma exists_mulLatticeSetAt_geomProgProd {Γ : Subgroup Fˣ} {ρ K : ℕ}
    (ψ : (Γ ⧸ CommGroup.torsion Γ) ≃* Multiplicative (Fin ρ → ℤ))
    (r : Fin K → F) (g : Fin K → Γ) (hg_coe : ∀ k, (((g k : Γ) : Fˣ) : F) = r k)
    (hspan_v : ⊤ ≤ Submodule.span ℤ (Set.range (fun k ↦ latticeExp ψ (g k)))) :
    ∃ C_G ≥ (1 : ℝ), ∃ G_Γ : ℕ → Set Γ,
      (∀ n : ℕ, mulLatticeSet (G_Γ n) = geomProgProd r n) ∧
      (∀ {n : ℕ}, 2 ≤ n → IsMulLatticeSetAt ψ 1 C_G (n : ℝ) (G_Γ n)) := by
  classical
  let v : Fin K → (Fin ρ → ℤ) := fun k ↦ latticeExp ψ (g k)
  obtain ⟨idx, hidx_inj, hidx_lin⟩ := exists_injective_subfamily_of_span_eq_top v hspan_v
  let G_Γ : ℕ → Set Γ := fun n ↦
    (fun j : Fin K → ℕ ↦ ∏ k : Fin K, g k ^ j k) '' {j : Fin K → ℕ | ∀ k, j k ∈ Set.Icc 1 n}
  have hG_fin : ∀ n : ℕ, (G_Γ n).Finite := fun n ↦
    (Set.Finite.pi' fun _ ↦ Set.finite_Icc 1 n).image _
  have hcoe_prod : ∀ (j : Fin K → ℕ) (s : Finset (Fin K)),
      (((∏ k ∈ s, g k ^ j k : Γ) : Fˣ) : F) = ∏ k ∈ s, r k ^ j k := by
    intro j s
    induction s using Finset.induction with
    | empty => simp
    | insert k s hk ih =>
      rw [Finset.prod_insert hk, Subgroup.coe_mul, Units.val_mul, Subgroup.coe_pow,
        Units.val_pow_eq_pow_val, hg_coe k, ih, Finset.prod_insert hk]
  have hG_set : ∀ n : ℕ, mulLatticeSet (G_Γ n) = geomProgProd r n := by
    intro n
    ext x
    rw [mem_mulLatticeSet_iff, mem_geomProgProd_iff]
    constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      exact ⟨j, hj, (hcoe_prod j Finset.univ).symm⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨∏ k : Fin K, g k ^ j k, ⟨j, hj, rfl⟩, hcoe_prod j Finset.univ⟩
  set C_G : ℝ := max 1 (∑ k : Fin K, ∑ i : Fin ρ, |(v k i : ℝ)|)
  refine ⟨C_G, le_max_left 1 _, G_Γ, hG_set, fun {n} hn ↦ ?_⟩
  rw [isMulLatticeSetAt_iff]
  refine ⟨hG_fin n, ?_, ?_⟩
  · rintro _ ⟨j, hj, rfl⟩ i
    have hexp : latticeExp ψ (∏ k : Fin K, g k ^ j k) i = ∑ k : Fin K, (j k : ℤ) * v k i := by
      rw [latticeExp_prod, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [latticeExp_pow, Pi.smul_apply, nsmul_eq_mul]
    have hcast : ((latticeExp ψ (∏ k : Fin K, g k ^ j k) i : ℤ) : ℝ) =
        ∑ k : Fin K, (j k : ℝ) * (v k i : ℝ) := by
      rw [hexp]
      push_cast
      rfl
    rw [hcast]
    have hsum_le_CG : (∑ k : Fin K, |(v k i : ℝ)|) ≤ C_G := by
      refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (le_max_right 1 _)
      exact Finset.single_le_sum (f := fun i' : Fin ρ ↦ |(v k i' : ℝ)|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    calc |∑ k : Fin K, (j k : ℝ) * (v k i : ℝ)|
        ≤ ∑ k : Fin K, |(j k : ℝ) * (v k i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin K, (j k : ℝ) * |(v k i : ℝ)| := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      _ ≤ ∑ k : Fin K, (n : ℝ) * |(v k i : ℝ)| := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hjk : (j k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Set.mem_Icc.mp (hj k)).2
          exact mul_le_mul_of_nonneg_right hjk (abs_nonneg _)
      _ = (∑ k : Fin K, |(v k i : ℝ)|) * (n : ℝ) := by
          rw [← Finset.mul_sum, mul_comm]
      _ ≤ C_G * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hsum_le_CG (Nat.cast_nonneg _)
  · let extendIdx : (Fin ρ → ℕ) → (Fin K → ℕ) := fun t ↦ Function.extend idx t (fun _ ↦ 1)
    let Φ : (Fin ρ → ℕ) → Γ := fun t ↦ ∏ k : Fin K, g k ^ extendIdx t k
    have hΦ_inj : Function.Injective Φ := by
      intro t₁ t₂ hΦeq
      have hexp_eq := congrArg (latticeExp ψ) hΦeq
      rw [latticeExp_prod, latticeExp_prod] at hexp_eq
      have hsplit : ∀ t : Fin ρ → ℕ,
          (∑ k : Fin K, latticeExp ψ (g k ^ extendIdx t k)) =
            (∑ l : Fin ρ, (t l : ℤ) • v (idx l)) +
              ∑ k ∈ Finset.univ.filter (fun k ↦ k ∉ Set.range idx), v k := by
        intro t
        have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun k : Fin K ↦ k ∈ Set.range idx)
          (fun k ↦ latticeExp ψ (g k ^ extendIdx t k))).symm
        rw [hpart]
        congr 1
        · have hfilter_eq : Finset.univ.filter (fun k : Fin K ↦ k ∈ Set.range idx) =
              Finset.univ.image idx := by
            ext k
            simp
          rw [hfilter_eq, Finset.sum_image (fun _ _ _ _ h ↦ hidx_inj h)]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          dsimp only [extendIdx]
          rw [latticeExp_pow, hidx_inj.extend_apply, natCast_zsmul]
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hnot : k ∉ Set.range idx := (Finset.mem_filter.mp hk).2
          dsimp only [extendIdx]
          rw [latticeExp_pow, Function.extend_apply' _ _ _ hnot, one_smul]
      rw [hsplit t₁, hsplit t₂] at hexp_eq
      have hlin_eq := add_right_cancel hexp_eq
      have hcast_eq := hidx_lin (fun l ↦ (t₁ l : ℤ)) (fun l ↦ (t₂ l : ℤ)) hlin_eq
      funext l
      exact Nat.cast_injective (R := ℤ) (congrFun hcast_eq l)
    let B_n : Finset (Fin ρ → ℕ) := Fintype.piFinset fun _ : Fin ρ ↦ Finset.Icc 1 n
    have hmaps : Φ '' (B_n : Set (Fin ρ → ℕ)) ⊆ G_Γ n := by
      rintro _ ⟨t, ht, rfl⟩
      rw [Finset.mem_coe, Fintype.mem_piFinset] at ht
      refine ⟨extendIdx t, fun k ↦ ?_, rfl⟩
      by_cases hk : k ∈ Set.range idx
      · obtain ⟨l, rfl⟩ := hk
        dsimp only [extendIdx]
        rw [hidx_inj.extend_apply]
        exact Finset.mem_Icc.mp (ht l)
      · dsimp only [extendIdx]
        rw [Function.extend_apply' _ _ _ hk]
        exact ⟨le_rfl, by omega⟩
    have hcard_Bn : (B_n : Set (Fin ρ → ℕ)).ncard = n ^ ρ := by
      rw [Set.ncard_coe_finset, Fintype.card_piFinset_const, Nat.card_Icc, Nat.add_sub_cancel]
    have hcard_le : n ^ ρ ≤ (G_Γ n).ncard := by
      calc n ^ ρ
          = (B_n : Set (Fin ρ → ℕ)).ncard := hcard_Bn.symm
        _ = (Φ '' (B_n : Set (Fin ρ → ℕ))).ncard :=
            (Set.ncard_image_of_injective _ hΦ_inj).symm
        _ ≤ (G_Γ n).ncard := Set.ncard_le_ncard hmaps (hG_fin n)
    rw [one_mul]
    exact_mod_cast hcard_le

variable [NumberField F]

/-- Common rational-integer denominator clearing in a number field: for any finite family of
elements $f_i \in F$, there exists a positive natural number $W \ge 1$ such that $(W : F) \cdot f_i$
is integral over $\mathbb{Z}$ for every $i$. -/
private lemma exists_pos_nat_mul_isIntegral {ι : Type*} [Finite ι] (f : ι → F) :
    ∃ W : ℕ, 1 ≤ W ∧ ∀ i, IsIntegral ℤ ((W : F) * f i) := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (Algebra.algebraMapSubmonoid (𝓞 F) (nonZeroDivisors ℤ)) f
  obtain ⟨z, hzm, hzb⟩ := b.2
  have hz0 : z ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hzm
  refine ⟨z.natAbs, Int.natAbs_pos.mpr hz0, fun i ↦ ?_⟩
  obtain ⟨y, hy⟩ := hb i
  have hsmul : ((b : 𝓞 F) • f i : F) = (z : F) * f i := by
    rw [Algebra.smul_def, ← hzb, ← IsScalarTower.algebraMap_apply ℤ (𝓞 F) F,
      eq_intCast (algebraMap ℤ F) z]
  have hint_z : IsIntegral ℤ ((z : F) * f i) := by
    rw [← hsmul, ← hy]
    exact RingOfIntegers.isIntegral_coe y
  rcases Int.natAbs_eq z with hnat | hnat
  · have hcast : (z.natAbs : F) * f i = (z : F) * f i := by
      rw [← Int.cast_natCast z.natAbs, ← hnat]
    rwa [hcast]
  · have hcast : (z.natAbs : F) * f i = -((z : F) * f i) := by
      have h1 : (z : F) = -(z.natAbs : F) := by
        conv_lhs => rw [hnat]
        rw [Int.cast_neg, Int.cast_natCast]
      rw [h1, neg_mul, neg_neg]
    rw [hcast]
    exact hint_z.neg

/-- Uniform logarithmic ratio-height bound $R(P_n) \le C_h \log n$ for $n \ge 2$ on the arithmetic
progression sum $P_n = \sum_{k=1}^K P_n^k$. -/
private lemma exists_ratioHeight_arithProgSum_le {K : ℕ} (hK : 1 ≤ K) (a d : Fin K → F)
    (hd : ∀ k, d k ≠ 0) :
    ∃ C_h > 0, ∀ {n : ℕ}, 2 ≤ n →
      ratioHeight (arithProgSum a d n) ≤ C_h * Real.log (n : ℝ) := by
  classical
  obtain ⟨W, hW1, hW_int⟩ := exists_pos_nat_mul_isIntegral (Sum.elim a d)
  have ha_int : ∀ k, IsIntegral ℤ ((W : F) * a k) := fun k ↦ hW_int (Sum.inl k)
  have hd_int : ∀ k, IsIntegral ℤ ((W : F) * d k) := fun k ↦ hW_int (Sum.inr k)
  have hW_ne : (W : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set C₁ : ℝ :=
    max 1 (∑ σ : F →+* ℂ, ∑ k : Fin K, (‖σ ((W : F) * a k)‖ + ‖σ ((W : F) * d k)‖))
  have hC₁_ge1 : 1 ≤ C₁ := le_max_left 1 _
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogC₁_nonneg : 0 ≤ Real.log C₁ := Real.log_nonneg hC₁_ge1
  set C_h : ℝ := 2 * (Real.log C₁ / Real.log 2 + 1)
  refine ⟨C_h, by positivity, fun {n} hn ↦ ?_⟩
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hT_ge1 : 1 ≤ C₁ * (n : ℝ) := one_le_mul_of_one_le_of_one_le hC₁_ge1 hn_ge1
  have hWm_height : ∀ m ∈ arithProgSum a d n,
      absLogHeight₁ ((W : F) * m) ≤ (Real.log C₁ / Real.log 2 + 1) * Real.log (n : ℝ) := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := mem_arithProgSum_iff.mp hm
    have hWm_eq : (W : F) * ∑ k : Fin K, (a k + ((i k : ℤ) - 1 : F) * d k) =
        ∑ k : Fin K, ((W : F) * a k + (((i k : ℤ) - 1 : ℤ) : F) * ((W : F) * d k)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast
      ring
    have hint_m : IsIntegral ℤ ((W : F) * ∑ k : Fin K, (a k + ((i k : ℤ) - 1 : F) * d k)) := by
      rw [hWm_eq]
      exact Subalgebra.sum_mem (integralClosure ℤ F) fun k _ ↦
        (ha_int k).add ((isIntegral_intCast ((i k : ℤ) - 1)).mul (hd_int k))
    have hnorm_m : ∀ σ : F →+* ℂ,
        ‖σ ((W : F) * ∑ k : Fin K, (a k + ((i k : ℤ) - 1 : F) * d k))‖ ≤ C₁ * (n : ℝ) := by
      intro σ
      rw [hWm_eq, map_sum]
      have hterm : ∀ k ∈ (Finset.univ : Finset (Fin K)),
          ‖σ ((W : F) * a k + (((i k : ℤ) - 1 : ℤ) : F) * ((W : F) * d k))‖ ≤
            (‖σ ((W : F) * a k)‖ + ‖σ ((W : F) * d k)‖) * (n : ℝ) := by
        intro k _
        obtain ⟨hik1, hikn⟩ := Set.mem_Icc.mp (hi k)
        have ht_nonneg : (0 : ℤ) ≤ (i k : ℤ) - 1 := by omega
        have ht_le : (i k : ℤ) - 1 ≤ (n : ℤ) := by omega
        have hnorm_t : ‖(σ (((i k : ℤ) - 1 : ℤ) : F))‖ ≤ (n : ℝ) := by
          rw [map_intCast, Complex.norm_intCast, abs_of_nonneg (by exact_mod_cast ht_nonneg)]
          exact_mod_cast ht_le
        calc ‖σ ((W : F) * a k + (((i k : ℤ) - 1 : ℤ) : F) * ((W : F) * d k))‖
            = ‖σ ((W : F) * a k) + σ (((i k : ℤ) - 1 : ℤ) : F) * σ ((W : F) * d k)‖ := by
              rw [map_add, map_mul σ (((i k : ℤ) - 1 : ℤ) : F)]
          _ ≤ ‖σ ((W : F) * a k)‖ + ‖σ (((i k : ℤ) - 1 : ℤ) : F) * σ ((W : F) * d k)‖ :=
              norm_add_le _ _
          _ = ‖σ ((W : F) * a k)‖ + ‖σ (((i k : ℤ) - 1 : ℤ) : F)‖ * ‖σ ((W : F) * d k)‖ := by
              rw [norm_mul]
          _ ≤ ‖σ ((W : F) * a k)‖ * (n : ℝ) + (n : ℝ) * ‖σ ((W : F) * d k)‖ := by
              refine add_le_add ?_ (mul_le_mul_of_nonneg_right hnorm_t (norm_nonneg _))
              exact le_mul_of_one_le_right (norm_nonneg _) hn_ge1
          _ = (‖σ ((W : F) * a k)‖ + ‖σ ((W : F) * d k)‖) * (n : ℝ) := by ring
      have hσ_le_C₁ :
          (∑ k : Fin K, (‖σ ((W : F) * a k)‖ + ‖σ ((W : F) * d k)‖)) ≤ C₁ := by
        refine (Finset.single_le_sum
          (f := fun σ' : F →+* ℂ ↦
            ∑ k : Fin K, (‖σ' ((W : F) * a k)‖ + ‖σ' ((W : F) * d k)‖))
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
          (Finset.mem_univ σ)).trans (le_max_right _ _)
      calc ‖∑ k : Fin K, σ ((W : F) * a k + (((i k : ℤ) - 1 : ℤ) : F) * ((W : F) * d k))‖
          ≤ ∑ k : Fin K, ‖σ ((W : F) * a k + (((i k : ℤ) - 1 : ℤ) : F) * ((W : F) * d k))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k : Fin K, (‖σ ((W : F) * a k)‖ + ‖σ ((W : F) * d k)‖) * (n : ℝ) :=
            Finset.sum_le_sum hterm
        _ = (∑ k : Fin K, (‖σ ((W : F) * a k)‖ + ‖σ ((W : F) * d k)‖)) * (n : ℝ) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ C₁ * (n : ℝ) := mul_le_mul_of_nonneg_right hσ_le_C₁ hn_pos.le
    have hlog_le := absLogHeight₁_le_log_of_isIntegral_of_norm_le hint_m hT_ge1 hnorm_m
    have hlog_mul : Real.log (C₁ * (n : ℝ)) = Real.log C₁ + Real.log (n : ℝ) :=
      Real.log_mul (by positivity) hn_pos.ne'
    have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log two_pos hn_real
    have hscale : Real.log C₁ ≤ (Real.log C₁ / Real.log 2) * Real.log (n : ℝ) := by
      calc Real.log C₁
          = (Real.log C₁ / Real.log 2) * Real.log 2 := (div_mul_cancel₀ _ hlog2.ne').symm
        _ ≤ (Real.log C₁ / Real.log 2) * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_left hlogn_ge (by positivity)
    linarith
  rw [ratioHeight_le_iff (finite_arithProgSum a d n)
    (nonempty_arithProgSum_sdiff_zero hK a d hd hn)]
  intro m hm m' hm'
  have hdiv : m / m' = ((W : F) * m) / ((W : F) * m') :=
    (mul_div_mul_left m m' hW_ne).symm
  rw [hdiv]
  linarith [absLogHeight₁_div_le ((W : F) * m) ((W : F) * m'),
    hWm_height m hm.1, hWm_height m' hm'.1]

end Helpers

/-! ### Asymptotically maximal sumsets for arithmetic–geometric progression products -/

section MainResults

variable {F : Type*} [Field F] [NumberField F]

/-- **Uniform maximal-sumset bound for arithmetic–geometric progression products**: for fixed
$K \ge 1$, progression initial terms $a_1, \ldots, a_K \in F$, nonzero common differences
$d_1, \ldots, d_K \in F^\times$, and nonzero common ratios $r_1, \ldots, r_K \in F^\times$ such
that at least one $r_k$ is not a root of unity, there exist constants $C > 0$ and
$C_{\mathrm{err}} > 0$ such that
$\bigl||A_n + A_n| / |A_n|^2 - 1 / 2\bigr| \le C_{\mathrm{err}} (\log n)^C / n$ for every $n \ge 2$,
where $A_n = P_n G_n$ is `arithGeomProdSet a d r n`. -/
theorem exists_maximal_sumset_arithGeomProdSet_bound
    {K : ℕ} (hK : 1 ≤ K) (a d r : Fin K → F)
    (hd : ∀ k, d k ≠ 0) (hr : ∀ k, r k ≠ 0)
    (hr_not_tors : ∃ k, ¬IsOfFinOrder (r k)) :
    ∃ C > (0 : ℝ), ∃ C_err > 0, ∀ {n : ℕ}, 2 ≤ n →
      |(((arithGeomProdSet a d r n + arithGeomProdSet a d r n).ncard : ℝ) /
          ((arithGeomProdSet a d r n).ncard : ℝ) ^ 2) - 1 / 2| ≤
        C_err * (Real.log (n : ℝ)) ^ C / (n : ℝ) := by
  classical
  let u : Fin K → Fˣ := fun k ↦ Units.mk0 (r k) (hr k)
  let Γ : Subgroup Fˣ := Subgroup.closure (Set.range u)
  have hΓ_fg : Subgroup.FG Γ :=
    Subgroup.isMulFG_iff_finite.mpr ⟨Set.range u, Set.finite_range u, rfl⟩
  set ρ : ℕ := Module.finrank ℤ (Additive (Γ ⧸ CommGroup.torsion Γ))
  obtain ⟨ψ⟩ := nonempty_quotient_torsion_mulEquiv Γ hΓ_fg
  let g : Fin K → Γ := fun k ↦ ⟨u k, Subgroup.subset_closure ⟨k, rfl⟩⟩
  have hg_coe : ∀ k : Fin K, (((g k : Γ) : Fˣ) : F) = r k := fun _ ↦ rfl
  -- Positive torsion-free rank ρ ≥ 1 from a non-torsion ratio
  have hρ : 1 ≤ ρ := by
    obtain ⟨k₀, hk₀⟩ := hr_not_tors
    have hnot_tor : g k₀ ∉ CommGroup.torsion Γ := by
      intro htor
      have hfin : IsOfFinOrder (((g k₀ : Γ) : Fˣ) : F) :=
        ((Units.coeHom F).comp Γ.subtype).isOfFinOrder ((CommGroup.mem_torsion _).mp htor)
      exact hk₀ (hg_coe k₀ ▸ hfin)
    have hexp_ne : latticeExp ψ (g k₀) ≠ 0 :=
      mt (latticeExp_eq_zero_iff ψ (g k₀)).mp hnot_tor
    by_contra! hρ0
    have hzero : ρ = 0 := Nat.lt_one_iff.mp hρ0
    apply hexp_ne
    ext i
    exact Fin.elim0 (hzero ▸ i)
  -- Exponent vectors v_k = latticeExp ψ (g k) span ℤ^ρ
  let v : Fin K → (Fin ρ → ℤ) := fun k ↦ latticeExp ψ (g k)
  have hspan_v : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    intro z _
    have hexp_mem : ∀ x : Fˣ, ∀ hx : x ∈ Γ,
        latticeExp ψ ⟨x, hx⟩ ∈ Submodule.span ℤ (Set.range v) := by
      intro x hx
      refine Subgroup.closure_induction (p := fun x hx ↦
        latticeExp ψ ⟨x, hx⟩ ∈ Submodule.span ℤ (Set.range v)) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨k, rfl⟩
        exact Submodule.subset_span ⟨k, rfl⟩
      · change latticeExp ψ 1 ∈ Submodule.span ℤ (Set.range v)
        rw [latticeExp_one]
        exact Submodule.zero_mem _
      · intro x y hx hy ihx ihy
        change latticeExp ψ (⟨x, hx⟩ * ⟨y, hy⟩) ∈ Submodule.span ℤ (Set.range v)
        rw [latticeExp_mul]
        exact Submodule.add_mem _ ihx ihy
      · intro x hx ihx
        change latticeExp ψ ⟨x, hx⟩⁻¹ ∈ Submodule.span ℤ (Set.range v)
        rw [latticeExp_inv]
        exact Submodule.neg_mem _ ihx
    let γ_z : Γ := ∏ i : Fin ρ, latticeBasisGen ψ i ^ z i
    have hγ_exp : latticeExp ψ γ_z = z := latticeExp_prod_latticeBasisGen_zpow ψ z
    rw [← hγ_exp]
    exact hexp_mem γ_z.1 γ_z.2
  obtain ⟨C_G, hCG, G_Γ, hG_set, hG_lat⟩ :=
    exists_mulLatticeSetAt_geomProgProd ψ r g hg_coe hspan_v
  obtain ⟨C_h, hCh_pos, hRP⟩ := exists_ratioHeight_arithProgSum_le hK a d hd
  obtain ⟨C_err, hCerr_pos, hmax⟩ :=
    exists_maximal_sumset_of_low_ratioHeight_explicit hρ ψ hCh_pos zero_lt_one hCG
  refine ⟨((3 * ρ + 4 : ℕ) : ℝ), by positivity, C_err, hCerr_pos, fun {n} hn ↦ ?_⟩
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hbound := hmax hn_real (finite_arithProgSum a d n)
    (nonempty_arithProgSum_sdiff_zero hK a d hd hn) (hRP hn) (hG_lat hn)
  have hprod_eq : mulLatticeProd (arithProgSum a d n) (G_Γ n) = arithGeomProdSet a d r n := by
    rw [mulLatticeProd_def, hG_set n, arithGeomProdSet_def]
  rw [hprod_eq, ← Real.rpow_natCast (Real.log (n : ℝ)) (3 * ρ + 4)] at hbound
  exact hbound

/-- **Asymptotically maximal sumsets for arithmetic–geometric progression products**: if $K \ge 1$,
$d_k, r_k \in F^\times$ for all $k$, and at least one $r_k$ is not a root of unity, then there
exists $C > 0$ depending only on $F$ and the progression parameters such that
$|A_n + A_n| / |A_n|^2 - 1 / 2 = O\bigl((\log n)^C / n\bigr)$ as $n \to \infty$, where
$A_n = P_n G_n$ is `arithGeomProdSet a d r n`. -/
theorem maximal_sumset_arithGeomProdSet
    {K : ℕ} (hK : 1 ≤ K) (a d r : Fin K → F)
    (hd : ∀ k, d k ≠ 0) (hr : ∀ k, r k ≠ 0)
    (hr_not_tors : ∃ k, ¬IsOfFinOrder (r k)) :
    ∃ C > (0 : ℝ),
      Asymptotics.IsBigO Filter.atTop
        (fun n : ℕ ↦
          (((arithGeomProdSet a d r n + arithGeomProdSet a d r n).ncard : ℝ) /
            ((arithGeomProdSet a d r n).ncard : ℝ) ^ 2) - 1 / 2)
        (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ C / (n : ℝ)) := by
  obtain ⟨C, hC_pos, C_err, hCerr_pos, hbound⟩ :=
    exists_maximal_sumset_arithGeomProdSet_bound hK a d r hd hr hr_not_tors
  refine ⟨C, hC_pos, Asymptotics.IsBigO.of_bound C_err ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  have hb := hbound hn
  rw [mul_div_assoc] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hCerr_pos.le)

/-- Concrete specialization to the rational dyadic progression product
$A_n = \{0, 1, \ldots, n - 1\} \cdot \{2^1, 2^2, \ldots, 2^n\} \subseteq \mathbb{Q}$, witnessing
that all hypotheses of `maximal_sumset_arithGeomProdSet` hold jointly on a concrete progression
family. -/
theorem maximal_sumset_dyadic_arithGeomProdSet_rat :
    ∃ C > (0 : ℝ),
      Asymptotics.IsBigO Filter.atTop
        (fun n : ℕ ↦
          (((arithGeomProdSet ![(0 : ℚ)] ![(1 : ℚ)] ![(2 : ℚ)] n +
              arithGeomProdSet ![(0 : ℚ)] ![(1 : ℚ)] ![(2 : ℚ)] n).ncard : ℝ) /
            ((arithGeomProdSet ![(0 : ℚ)] ![(1 : ℚ)] ![(2 : ℚ)] n).ncard : ℝ) ^ 2) - 1 / 2)
        (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ C / (n : ℝ)) := by
  refine maximal_sumset_arithGeomProdSet le_rfl ![(0 : ℚ)] ![(1 : ℚ)] ![(2 : ℚ)]
    (Fin.forall_fin_one.mpr one_ne_zero) (Fin.forall_fin_one.mpr two_ne_zero) ⟨0, ?_⟩
  simp only [Matrix.cons_val_zero]
  intro hfin
  obtain ⟨m, hm_pos, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have hgt : (1 : ℚ) < (2 : ℚ) ^ m := one_lt_pow₀ (by norm_num) hm_pos.ne'
  linarith

end MainResults

end Papers.arxiv_2610_26737
