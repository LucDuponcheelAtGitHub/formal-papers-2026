module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Run Zheng, Yaoran Yang, Yutong Zhang, Haode
   Yan, Maosheng Xiong, "Counterexamples to Charpin's Conjecture on BCH codes", arXiv:2607.28741
   (v3), https://arxiv.org/abs/2607.28741v3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Algebra.Polynomial.AdditivePolynomial

/-!
# Binary Quadratic Forms, Subspace Polynomials, and Quadratic Lag Submodules

Reusable finite-field quadratic-form and subspace-polynomial helpers over a binary field $F$
($|F| = 2$) and degree-$m$ extensions $K / F$ for Section III, Lemma 2 (`\label{kl}`, Kasami and
Lin 1972) of `arXiv:2607.28741v3` (`eq_zero_or_eq_one_of_card_two`, `two_eq_zero_of_card_two`,
`add_self_eq_zero_of_card_two`, `eq_zero_or_eq_one_of_sq_eq`, `mkLinearMapOfAdd`,
`exists_subspace_additivePoly`, `exists_linear_shift_two_mul_card`, `trPoly`, `trLinearPoly`,
`quadLagSubmodule`, `polarEval`, `radSubmodule`, `polarBilinMap`).

## Source correspondence
Supporting binary quadratic-form and linearized-polynomial machinery for Section III, Lemma 2 of
`arXiv:2607.28741v3`.

## Formalization Notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_28741

open Finset Polynomial

/-- Every element of a finite field $F$ of cardinality $2$ is $0$ or $1$. -/
theorem eq_zero_or_eq_one_of_card_two {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F = 2) (x : F) : x = 0 ∨ x = 1 := by
  classical
  have heq := Finset.eq_of_subset_of_card_le (Finset.subset_univ ({(0 : F), 1} : Finset F))
    (by rw [Finset.card_pair zero_ne_one, Finset.card_univ, hq])
  simpa using (heq.symm ▸ Finset.mem_univ x : x ∈ ({(0 : F), 1} : Finset F))

/-- Every commutative algebra over a binary field $F$ ($|F| = 2$) has $2 = 0$. -/
theorem two_eq_zero_of_card_two {F K : Type*} [Field F] [Fintype F] [CommRing K] [Algebra F K]
    (hq : Fintype.card F = 2) : (2 : K) = 0 := by
  have h2F : (2 : F) = 0 := by have hc := Nat.cast_card_eq_zero F; rw [hq] at hc; exact_mod_cast hc
  have hmap := congrArg (algebraMap F K) h2F; rwa [map_ofNat, map_zero] at hmap

/-- In any commutative algebra over a field $F$ with $|F| = 2$, $x + x = 0$. -/
theorem add_self_eq_zero_of_card_two {F K : Type*} [Field F] [Fintype F] [CommRing K] [Algebra F K]
    (hq : Fintype.card F = 2) (x : K) : x + x = 0 := by
  rw [← two_mul, two_eq_zero_of_card_two (K := K) hq, zero_mul]

/-- Frobenius $2^k$-th power additivity over a binary field $F$ ($|F| = 2$). -/
theorem add_pow_two_pow_of_card_two {F K : Type*} [Field F] [Fintype F] [CommRing K] [Algebra F K]
    (hq : Fintype.card F = 2) : ∀ (k : ℕ) (x y : K), (x + y) ^ (2 ^ k) = x ^ (2 ^ k) + y ^ (2 ^ k)
  | 0, _, _ => by simp
  | k + 1, x, y => by
    have hsq (a b : K) : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
      linear_combination a * b * two_eq_zero_of_card_two (K := K) hq
    rw [Nat.pow_succ, pow_mul, add_pow_two_pow_of_card_two hq k x y, hsq, ← pow_mul, ← pow_mul]

/-- Finite-sum $2^k$-th power additivity over a binary field $F$ ($|F| = 2$). -/
theorem sum_pow_two_pow_of_card_two {F K ι : Type*} [Field F] [Fintype F] [CommRing K]
    [Algebra F K] (hq : Fintype.card F = 2) (k : ℕ) (s : Finset ι) (f : ι → K) :
    (∑ a ∈ s, f a) ^ (2 ^ k) = ∑ a ∈ s, f a ^ (2 ^ k) := by
  classical
  refine Finset.induction_on s (by simp [zero_pow (by positivity : 2 ^ k ≠ 0)]) fun a s ha ih ↦ ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_two_pow_of_card_two hq, ih]

/-- Modular reduction of $2$-power exponents when $z^{2^m} = z$. -/
theorem pow_two_pow_mod_of_pow_eq {K : Type*} [Monoid K] {m : ℕ} {z : K}
    (hz : z ^ (2 ^ m) = z) (e : ℕ) : z ^ (2 ^ (e % m)) = z ^ (2 ^ e) := by
  have hmul : ∀ q : ℕ, z ^ (2 ^ (m * q)) = z := Nat.rec (by simp) fun q ih ↦ by
    rw [Nat.mul_succ, pow_add, mul_comm (2 ^ (m * q)), pow_mul, hz, ih]
  conv_rhs => rw [← Nat.div_add_mod e m, pow_add, pow_mul, hmul (e / m)]

/-- Cyclic shift invariance of sums over `Finset.range m`. -/
theorem sum_range_add_mod {M : Type*} [AddCommMonoid M] {m : ℕ} (hm : 0 < m) (d : ℕ) (f : ℕ → M) :
    (∑ t ∈ Finset.range m, f ((t + d) % m)) = ∑ s ∈ Finset.range m, f s := by
  set d' := d % m; have hd' : d' < m := Nat.mod_lt d hm
  rw [Finset.sum_congr rfl (fun t _ ↦ by rw [Nat.add_mod_mod] :
    ∀ t ∈ Finset.range m, f ((t + d) % m) = f ((t + d') % m))]
  have hinv (t : ℕ) (ht : t < m) : ((t + d') % m + (m - d')) % m = t := by
    rw [Nat.mod_add_mod, show t + d' + (m - d') = t + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt ht]
  refine Finset.sum_bij (fun t _ ↦ (t + d') % m) (fun _ _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hm))
    (fun t₁ ht₁ t₂ ht₂ h ↦ by
      simpa [hinv t₁ (Finset.mem_range.mp ht₁), hinv t₂ (Finset.mem_range.mp ht₂)] using
        congrArg (fun x ↦ (x + (m - d')) % m) h)
    (fun s hs ↦ ⟨(s + (m - d')) % m, Finset.mem_range.mpr (Nat.mod_lt _ hm), by
      rw [Nat.mod_add_mod, show s + (m - d') + d' = s + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (Finset.mem_range.mp hs)]⟩) (fun _ _ ↦ rfl)

/-- In a field, $v^2 = v$ implies $v = 0$ or $v = 1$. -/
theorem eq_zero_or_eq_one_of_sq_eq {K : Type*} [Field K] {v : K} (hv : v ^ 2 = v) :
    v = 0 ∨ v = 1 :=
  (mul_eq_zero.mp (show v * (v - 1) = 0 by linear_combination hv)).imp id sub_eq_zero.mp

/-- Over a binary field $F$ ($|F| = 2$), every additive map between $F$-modules is $F$-linear. -/
@[expose] def mkLinearMapOfAdd {F M N : Type*} [Field F] [Fintype F] [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] (hq : Fintype.card F = 2) (f : M → N)
    (hadd : ∀ x y, f (x + y) = f x + f y) : M →ₗ[F] N where
  toFun := f; map_add' := hadd
  map_smul' c x := by
    have hf0 : f 0 = 0 := add_left_cancel (by rw [← hadd 0 0, add_zero, add_zero])
    rcases eq_zero_or_eq_one_of_card_two hq c with rfl | rfl <;> simp [hf0]

/-- Evaluation of `mkLinearMapOfAdd`. -/
@[simp] theorem mkLinearMapOfAdd_apply {F M N : Type*} [Field F] [Fintype F] [AddCommGroup M]
    [Module F M] [AddCommGroup N] [Module F N] (hq : Fintype.card F = 2) (f : M → N)
    (hadd : ∀ x y, f (x + y) = f x + f y) (x : M) : mkLinearMapOfAdd hq f hadd x = f x := rfl

/-- Dimension of the preimage $L^{-1}(U)$ when $U \le \mathrm{range}(L)$. -/
theorem finrank_comap_of_le_range {F V₁ V₂ : Type*} [Field F] [AddCommGroup V₁] [Module F V₁]
    [AddCommGroup V₂] [Module F V₂] [Module.Finite F V₁] [Module.Finite F V₂] (L : V₁ →ₗ[F] V₂)
    (U : Submodule F V₂) (hU : U ≤ LinearMap.range L) :
    Module.finrank F (U.comap L) = Module.finrank F U + Module.finrank F (LinearMap.ker L) := by
  let L' : U.comap L →ₗ[F] U := ⟨⟨fun x ↦ ⟨L x.1, x.2⟩, fun x y ↦ Subtype.ext (L.map_add x.1 y.1)⟩,
    fun c x ↦ Subtype.ext (L.map_smul c x.1)⟩
  have hsurj : LinearMap.range L' = ⊤ := Submodule.eq_top_iff'.mpr fun ⟨y, hy⟩ ↦ by
    obtain ⟨x, rfl⟩ := hU hy; exact ⟨⟨x, hy⟩, rfl⟩
  let eKer : LinearMap.ker L' ≃ₗ[F] LinearMap.ker L :=
    ⟨⟨⟨fun x ↦ ⟨x.1.1, congrArg Subtype.val x.2⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
      fun x ↦ ⟨⟨x.1, by simp [Submodule.mem_comap]⟩, Subtype.ext x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hrr := LinearMap.finrank_range_add_finrank_ker L'
  rw [hsurj, finrank_top, eKer.finrank_eq] at hrr; exact hrr.symm

/-- Kernel dimension of a nonzero linear functional over a binary field $F$ ($|F| = 2$). -/
theorem finrank_ker_dual_of_ne_zero {F V : Type*} [Field F] [Fintype F] [AddCommGroup V]
    [Module F V] [Module.Finite F V] (hq : Fintype.card F = 2) {ψ : V →ₗ[F] F} (hψ : ψ ≠ 0) :
    Module.finrank F (LinearMap.ker ψ) = Module.finrank F V - 1 := by
  obtain ⟨v, hv⟩ : ∃ v, ψ v ≠ 0 := by by_contra! hall; exact hψ (LinearMap.ext hall)
  have htop : LinearMap.range ψ = ⊤ := Submodule.eq_top_iff'.mpr fun a ↦ by
    rcases eq_zero_or_eq_one_of_card_two hq a with rfl | rfl; · exact ⟨0, map_zero ψ⟩
    · exact ⟨v, (eq_zero_or_eq_one_of_card_two hq (ψ v)).resolve_left hv⟩
  have hrr := LinearMap.finrank_range_add_finrank_ker ψ
  rw [htop, finrank_top, Module.finrank_self] at hrr; omega

/-- Additive polynomial and induced $F$-linear endomorphism of an $F$-subspace $U \le K$ over a
binary field $F$ ($|F| = 2$). -/
theorem exists_subspace_additivePoly {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra F K] (hq : Fintype.card F = 2) (U : Submodule F K) :
    ∃ (L : K[X]) (LMap : K →ₗ[F] K), L.natDegree = 2 ^ Module.finrank F U ∧
      (∀ z : K, LMap z = L.eval z) ∧ LinearMap.ker LMap = U ∧
      Module.finrank F (LinearMap.range LMap) = Module.finrank F K - Module.finrank F U ∧
      ∀ [DecidablePred (· ∈ LinearMap.range LMap)], #(univ.filter (· ∈ LinearMap.range LMap)) =
        2 ^ (Module.finrank F K - Module.finrank F U) := by
  classical
  have hcard_U : Fintype.card U.toAddSubgroup = 2 ^ Module.finrank F U := by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight (p := (· ∈ U.toAddSubgroup)) (q := (· ∈ U))
      fun _ ↦ Iff.rfl), Module.card_eq_pow_finrank (K := F) (V := U), hq]
  let L : K[X] := U.toAddSubgroup.additivePolynomial
  let LMap : K →ₗ[F] K := mkLinearMapOfAdd hq (fun z ↦ L.eval z) fun x y ↦ by
    simpa [L, Polynomial.aeval_def] using U.toAddSubgroup.aeval_additivePolynomial_add (A := K) x y
  have hker : LinearMap.ker LMap = U := by
    ext z; simpa [LMap, L, Polynomial.aeval_def] using
      U.toAddSubgroup.aeval_additivePolynomial_eq_zero_iff (A := K) (x := z)
  have hrr := LinearMap.finrank_range_add_finrank_ker LMap; rw [hker] at hrr
  refine ⟨L, LMap, by rw [AddSubgroup.natDegree_additivePolynomial, hcard_U], fun _ ↦ rfl, hker,
    by omega, ?_⟩
  intro instDec
  rw [← show Fintype.card (LinearMap.range LMap) = 2 ^ (Module.finrank F K - Module.finrank F U) by
    rw [Module.card_eq_pow_finrank (K := F) (V := LinearMap.range LMap), hq]; congr 1; omega]
  exact (Fintype.card_of_subtype (@Finset.filter K (· ∈ LinearMap.range LMap) instDec univ)
    (fun _ ↦ by simp)).symm

/-- Indicator projection mapping $0 \mapsto 0$ and any nonzero element to $1$. -/
def toBase {F K : Type*} [Zero F] [One F] [Zero K] (x : K) : F := by
  classical exact if x = 0 then 0 else 1

/-- On $\{0, 1\} \subseteq K$, `algebraMap F K` is a left inverse to `toBase`. -/
theorem algebraMap_toBase {F K : Type*} [CommSemiring F] [Semiring K] [Algebra F K] {x : K}
    (hx : x = 0 ∨ x = 1) : algebraMap F K (toBase (F := F) x) = x := by
  classical dsimp [toBase]; rcases hx with rfl | rfl; · simp
  · split_ifs with h0; · rw [map_zero, h0.symm]
    · simp

/-- `toBase x = 0` if and only if `x = 0`. -/
@[simp] theorem toBase_eq_zero_iff {F K : Type*} [Zero F] [One F] [NeZero (1 : F)] [Zero K]
    (x : K) : toBase (F := F) x = 0 ↔ x = 0 := by
  classical dsimp [toBase]; split_ifs with h <;> simp [h, one_ne_zero]

/-- Over a binary field $F$ ($|F| = 2$), `toBase` is additive on $\{0, 1\}$-valued elements. -/
theorem toBase_add {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    (hq : Fintype.card F = 2) {x y : K} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) :
    toBase (F := F) (x + y) = toBase (F := F) x + toBase (F := F) y := by
  classical dsimp [toBase]; have hK := add_self_eq_zero_of_card_two (K := K) hq 1
  have hF := add_self_eq_zero_of_card_two (K := F) hq 1
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [hK, hF]

private lemma card_filter_add_eq_one_prod {F α β : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype α] [Fintype β] (hq : Fintype.card F = 2) (g₁ : α → F) (g₂ : β → F) :
    #(univ.filter fun x : α × β ↦ g₁ x.1 + g₂ x.2 = 1) =
      #(univ.filter fun a ↦ g₁ a = 0) * #(univ.filter fun b ↦ g₂ b = 1) +
        #(univ.filter fun a ↦ g₁ a = 1) * #(univ.filter fun b ↦ g₂ b = 0) := by
  classical
  let S₀ := univ.filter fun a : α ↦ g₁ a = 0; let S₁ := univ.filter fun a : α ↦ g₁ a = 1
  let T₀ := univ.filter fun b : β ↦ g₂ b = 0; let T₁ := univ.filter fun b : β ↦ g₂ b = 1
  have hdisj : Disjoint (S₀ ×ˢ T₁) (S₁ ×ˢ T₀) := Finset.disjoint_left.mpr fun ⟨a, _⟩ h1 h2 ↦
    zero_ne_one ((Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2.symm.trans
      (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2)
  have heq : (univ.filter fun x : α × β ↦ g₁ x.1 + g₂ x.2 = 1) = (S₀ ×ˢ T₁) ∪ (S₁ ×ˢ T₀) :=
    Finset.ext fun ⟨a, b⟩ ↦ by
      have h11 := add_self_eq_zero_of_card_two (K := F) hq 1
      rcases eq_zero_or_eq_one_of_card_two hq (g₁ a) with ha | ha <;>
        rcases eq_zero_or_eq_one_of_card_two hq (g₂ b) with hb | hb <;>
        simp [S₀, S₁, T₀, T₁, ha, hb, h11]
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product]

private lemma card_filter_zero_add_one {F α : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype α] (hq : Fintype.card F = 2) (g : α → F) :
    #(univ.filter fun a ↦ g a = 0) + #(univ.filter fun a ↦ g a = 1) = Fintype.card α := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun a h0 h1 ↦
    zero_ne_one ((Finset.mem_filter.mp h0).2.symm.trans (Finset.mem_filter.mp h1).2)), ← card_univ]
  refine congrArg Finset.card (Finset.Subset.antisymm (Finset.subset_univ _) fun a _ ↦ ?_)
  rcases eq_zero_or_eq_one_of_card_two hq (g a) with h | h <;> simp [h]

/-- On any $2s$-dimensional vector space $V$ over a binary field $F$ ($|F| = 2$), every quadratic
map $q : V \to F$ ($q(0) = 0$) with alternating, symmetric, nondegenerate polarization $B$ admits
$\ell : V \to_F F$ with $2 \, |\{v \in V : q(v) + \ell(v) = 1\}| + 2^s = 2^{2s}$. -/
theorem exists_linear_shift_two_mul_card {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F = 2) :
    ∀ (s : ℕ) {V : Type*} [AddCommGroup V] [Module F V] [Fintype V],
      Module.finrank F V = 2 * s → ∀ (q : V → F) (B : V →ₗ[F] (V →ₗ[F] F)), q 0 = 0 →
      (∀ x y, q (x + y) = q x + q y + B x y) → (∀ x, B x x = 0) →
      (∀ x y, B x y = B y x) → Function.Injective B → ∃ ℓ : V →ₗ[F] F,
      ∀ [DecidableEq F], 2 * #(univ.filter fun v : V ↦ q v + ℓ v = 1) + 2 ^ s = 2 ^ (2 * s) := by
  intro s; induction s with
  | zero =>
    intro V _ _ _ hfin q _ hq0 _ _ _ _; refine ⟨0, fun [DecidableEq F] ↦ ?_⟩
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp
      (by rw [Module.card_eq_pow_finrank (K := F) (V := V), hq, hfin]; rfl)
    rw [Finset.filter_eq_empty_iff.mpr fun v _ ↦ by
      rw [Subsingleton.elim v 0, hq0, LinearMap.zero_apply, add_zero]; exact zero_ne_one]; rfl
  | succ s ih =>
    intro V _ _ _ hfin q B hq0 hq_add hB_alt hB_symm hB_inj
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp
      (by rw [Module.card_eq_pow_finrank (K := F), hq, hfin]; exact Nat.one_lt_two_pow (by omega))
    obtain ⟨e, he0⟩ := exists_ne (0 : V)
    have hBe0 : B e ≠ 0 := fun h0 ↦ he0 (hB_inj (by rw [h0, map_zero]))
    obtain ⟨f, hef_ne⟩ : ∃ f : V, B e f ≠ 0 := by by_contra! hall; exact hBe0 (LinearMap.ext hall)
    have hef1 : B e f = 1 := (eq_zero_or_eq_one_of_card_two hq (B e f)).resolve_left hef_ne
    let ι : (F × F) →ₗ[F] V := (LinearMap.fst F F F).smulRight e + (LinearMap.snd F F F).smulRight f
    let π : V →ₗ[F] (F × F) := LinearMap.prod (B.flip f) (B e)
    have hπι (p : F × F) : π (ι p) = p := by rcases p with ⟨a, b⟩; ext <;> simp [π, ι, hB_alt, hef1]
    let U := LinearMap.ker π; let _ : Fintype U := Fintype.ofFinite U
    let Φ : ((F × F) × U) ≃ₗ[F] V :=
      { toLinearMap := mkLinearMapOfAdd hq (fun x ↦ ι x.1 + x.2.1) fun _ _ ↦ by
          simp only [Prod.fst_add, Prod.snd_add, map_add, Submodule.coe_add]
          exact add_add_add_comm _ _ _ _
        invFun := fun v ↦ (π v, ⟨v - ι (π v), by simp [U, LinearMap.mem_ker, hπι]⟩)
        left_inv := fun ⟨p, u, hu⟩ ↦ Prod.ext (by simp [hπι, show π u = 0 from hu])
          (Subtype.ext (by simp [hπι, show π u = 0 from hu]))
        right_inv := fun v ↦ add_sub_cancel (ι (π v)) v }
    have hfin_U : Module.finrank F U = 2 * s := by
      have hf := Φ.finrank_eq
      rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, hfin] at hf; omega
    have hB_orth : ∀ (p : F × F) (u : U), B (ι p) u.1 = 0 := fun ⟨a, b⟩ ⟨u, hu⟩ ↦ by
      have hu1 : B u f = 0 := congrArg Prod.fst hu; have hu2 : B e u = 0 := congrArg Prod.snd hu
      simp [ι, hu2, show B f u = 0 by rw [hB_symm, hu1]]
    let BU : U →ₗ[F] (U →ₗ[F] F) :=
      mkLinearMapOfAdd hq (fun u₁ ↦ (B u₁.1).comp U.subtype) fun _ _ ↦ by ext; simp
    have hBU_inj : Function.Injective BU := fun u₁ u₂ h ↦ Subtype.ext <| hB_inj <|
      LinearMap.ext fun v ↦ by
        have hU : B u₁.1 (v - ι (π v)) = B u₂.1 (v - ι (π v)) :=
          LinearMap.congr_fun h ⟨v - ι (π v), by simp [U, LinearMap.mem_ker, hπι]⟩
        conv_lhs => rw [← add_sub_cancel (ι (π v)) v]
        conv_rhs => rw [← add_sub_cancel (ι (π v)) v]
        rw [map_add, map_add, hB_symm u₁.1, hB_orth, hB_symm u₂.1, hB_orth, zero_add, zero_add, hU]
    obtain ⟨ℓU, hℓU⟩ := ih hfin_U (fun u ↦ q u.1) BU hq0 (fun u₁ u₂ ↦ hq_add u₁.1 u₂.1)
      (fun u ↦ hB_alt u.1) (fun u₁ u₂ ↦ hB_symm u₁.1 u₂.1) hBU_inj
    let ℓ₁ : (F × F) →ₗ[F] F := q e • LinearMap.fst F F F + q f • LinearMap.snd F F F
    let ℓ : V →ₗ[F] F := (ℓ₁.coprod ℓU).comp Φ.symm.toLinearMap
    refine ⟨ℓ, fun [DecidableEq F] ↦ ?_⟩
    have hq_smul (c : F) (x : V) : q (c • x) = c * q x := by
      rcases eq_zero_or_eq_one_of_card_two hq c with rfl | rfl <;> simp [hq0]
    have hq_ι : ∀ p : F × F, q (ι p) + ℓ₁ p = p.1 * p.2 := fun ⟨a, b⟩ ↦ by
      change q (a • e + b • f) + (q e * a + q f * b) = a * b
      rw [hq_add, hq_smul, hq_smul, show B (a • e) (b • f) = a * b by simp [hef1, mul_comm a b]]
      linear_combination add_self_eq_zero_of_card_two hq (a * q e) +
        add_self_eq_zero_of_card_two hq (b * q f)
    have hsplit : ∀ x : (F × F) × U, q (Φ x) + ℓ (Φ x) = x.1.1 * x.1.2 + (q x.2.1 + ℓU x.2) :=
      fun ⟨p, u⟩ ↦ by
        change q (ι p + u.1) + ℓ (Φ (p, u)) = _
        rw [hq_add, hB_orth p u, add_zero, show ℓ (Φ (p, u)) = ℓ₁ p + ℓU u by simp [ℓ], ← hq_ι p]
        ring
    have hbij_card : #(univ.filter fun v : V ↦ q v + ℓ v = 1) =
        #(univ.filter fun x : (F × F) × U ↦ x.1.1 * x.1.2 + (q x.2.1 + ℓU x.2) = 1) := by
      rw [← Finset.card_map Φ.toEquiv.toEmbedding]; congr 1; ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
      conv_lhs => rw [← Φ.apply_symm_apply v, hsplit (Φ.symm v)]
      rfl
    rw [hbij_card, card_filter_add_eq_one_prod hq (fun p : F × F ↦ p.1 * p.2)
      (fun u : U ↦ q u.1 + ℓU u)]
    have hFF1 : #(univ.filter fun p : F × F ↦ p.1 * p.2 = 1) = 1 := by
      rw [show (univ.filter fun p : F × F ↦ p.1 * p.2 = 1) = {(1, 1)} from Finset.ext
        fun ⟨a, b⟩ ↦ by rcases eq_zero_or_eq_one_of_card_two hq a with rfl | rfl <;>
          rcases eq_zero_or_eq_one_of_card_two hq b with rfl | rfl <;> simp, Finset.card_singleton]
    have hFF_tot := card_filter_zero_add_one hq (fun p : F × F ↦ p.1 * p.2)
    have hU_tot := card_filter_zero_add_one hq (fun u : U ↦ q u.1 + ℓU u)
    rw [Fintype.card_prod, hq] at hFF_tot
    rw [Module.card_eq_pow_finrank (K := F) (V := U), hq, hfin_U] at hU_tot
    rw [hFF1, one_mul, show #(univ.filter fun p : F × F ↦ p.1 * p.2 = 0) = 3 by omega]
    have hp : 2 ^ (s + 1) = 2 * 2 ^ s ∧ 2 ^ (2 * (s + 1)) = 4 * 2 ^ (2 * s) := ⟨by ring, by ring⟩
    have hIH := hℓU; omega

/-- The binary trace polynomial $\sum_{t=0}^{m-1} X^{2^t} \in K[X]$. -/
def trPoly (K : Type*) [Semiring K] (m : ℕ) : K[X] := ∑ t ∈ Finset.range m, X ^ (2 ^ t)

/-- The scaled binary trace polynomial $\sum_{t=0}^{m-1} \alpha^{2^t} X^{2^t} \in K[X]$. -/
def trLinearPoly {K : Type*} [Semiring K] (m : ℕ) (α : K) : K[X] :=
  ∑ t ∈ Finset.range m, C (α ^ (2 ^ t)) * X ^ (2 ^ t)

/-- Pointwise evaluation of `trPoly K m`. -/
theorem eval_trPoly {K : Type*} [CommRing K] (m : ℕ) (x : K) :
    (trPoly K m).eval x = ∑ t ∈ Finset.range m, x ^ (2 ^ t) := by
  change Polynomial.evalRingHom x (trPoly K m) = _; rw [trPoly, map_sum]; simp

/-- Evaluation of `trLinearPoly m α` equals `(trPoly K m).eval (α * x)`. -/
theorem eval_trLinearPoly {K : Type*} [CommRing K] (m : ℕ) (α x : K) :
    (trLinearPoly m α).eval x = (trPoly K m).eval (α * x) := by
  change Polynomial.evalRingHom x (trLinearPoly m α) = _
  rw [trLinearPoly, map_sum, eval_trPoly]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_pow]

/-- `trPoly K m` vanishes at $0$. -/
@[simp] theorem eval_trPoly_zero {K : Type*} [CommRing K] (m : ℕ) : (trPoly K m).eval 0 = 0 := by
  rw [eval_trPoly]; exact Finset.sum_eq_zero fun _ _ ↦ zero_pow (by positivity)

/-- Additivity of `trPoly K m` over an $F$-algebra ($|F| = 2$). -/
theorem eval_trPoly_add {F K : Type*} [Field F] [Fintype F] [CommRing K] [Algebra F K]
    (hq : Fintype.card F = 2) (m : ℕ) (x y : K) :
    (trPoly K m).eval (x + y) = (trPoly K m).eval x + (trPoly K m).eval y := by
  rw [eval_trPoly, eval_trPoly, eval_trPoly, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ ↦ add_pow_two_pow_of_card_two hq t x y

private lemma eval_trPoly_sq {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]
    (hq : Fintype.card F = 2) {m : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card K = 2 ^ m) (x : K) :
    (trPoly K m).eval x ^ 2 = (trPoly K m).eval x := by
  have hx : x ^ (2 ^ m) = x := hcard ▸ FiniteField.pow_card x
  calc (trPoly K m).eval x ^ 2 = ∑ t ∈ Finset.range m, (x ^ (2 ^ t)) ^ (2 ^ 1) := by
        rw [eval_trPoly, ← sum_pow_two_pow_of_card_two hq 1]; rfl
    _ = ∑ t ∈ Finset.range m, x ^ (2 ^ ((t + 1) % m)) := Finset.sum_congr rfl fun t _ ↦ by
        rw [pow_one, ← pow_mul, ← Nat.pow_succ, ← pow_two_pow_mod_of_pow_eq hx (t + 1)]
    _ = (trPoly K m).eval x := by
        rw [sum_range_add_mod (by omega) 1 (fun s ↦ x ^ (2 ^ s)), eval_trPoly]

/-- Frobenius invariance `(trPoly K m).eval (x ^ 2) = (trPoly K m).eval x` when $|K| = 2^m$. -/
theorem eval_trPoly_sq_arg {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]
    (hq : Fintype.card F = 2) {m : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card K = 2 ^ m) (x : K) :
    (trPoly K m).eval (x ^ 2) = (trPoly K m).eval x := by
  rw [eval_trPoly, Finset.sum_congr rfl fun t _ ↦ show (x ^ 2) ^ (2 ^ t) = (x ^ (2 ^ t)) ^ (2 ^ 1)
    by rw [pow_one, ← pow_mul, ← pow_mul, mul_comm 2], ← sum_pow_two_pow_of_card_two hq 1,
    pow_one, ← eval_trPoly, eval_trPoly_sq hq hm hcard x]

/-- Nondegeneracy of the binary trace pairing $(c, x) \mapsto \mathrm{Tr}(c x)$ on $K$
($|K| = 2^m$). -/
theorem trPoly_nondegenerate {K : Type*} [Field K] [Fintype K] {m : ℕ} (hm : 1 ≤ m)
    (hcard : Fintype.card K = 2 ^ m) {c : K} (hc : ∀ x : K, (trPoly K m).eval (c * x) = 0) :
    c = 0 := by
  classical
  by_contra hc0
  have hdeg : (trPoly K m).natDegree ≤ 2 ^ (m - 1) :=
    (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun t ht ↦ by
      rw [Function.comp_apply, Polynomial.natDegree_X_pow]
      exact Nat.pow_le_pow_right (by decide) (by have := Finset.mem_range.mp ht; omega))
  have hne : trPoly K m ≠ 0 := fun h0 ↦ zero_ne_one <| by
    have hc1 : (Polynomial.lcoeff K (2 ^ (m - 1))) (trPoly K m) = 1 := by
      rw [trPoly, map_sum, Finset.sum_eq_single (m - 1)]; · simp
      · intro _ _ htm; simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
        exact ite_eq_right_iff.mpr fun hp ↦
          False.elim (htm (Nat.pow_right_injective (by decide : 2 ≤ 2) hp).symm)
      · exact fun h ↦ False.elim (h (Finset.mem_range.mpr (by omega)))
    rwa [h0, map_zero] at hc1
  have hsub : (Finset.univ : Finset K) ⊆ (trPoly K m).roots.toFinset := fun y _ ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
    simpa [mul_inv_cancel_left₀ hc0] using hc (c⁻¹ * y)
  have hle : 2 ^ m ≤ 2 ^ (m - 1) :=
    (by rw [Finset.card_univ, hcard] : 2 ^ m = #Finset.univ).trans_le ((Finset.card_le_card
      hsub).trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hdeg)))
  have := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : m - 1 < m); omega

/-- Every $F$-linear functional $\varphi : K \to_F F$ over a degree-$m$ extension of a binary
field $F$ ($|F| = 2$) is represented by `trLinearPoly m α`. -/
theorem exists_trLinearPoly_eq_linearMap {F K : Type*} [Field F] [Fintype F] [Field K]
    [Algebra F K] [FiniteDimensional F K] (hq : Fintype.card F = 2) {m : ℕ} (hm : 1 ≤ m)
    (hfin : Module.finrank F K = m) (φ : K →ₗ[F] F) :
    ∃ α : K, ∀ x : K, (trLinearPoly m α).eval x = algebraMap F K (φ x) := by
  let _ : Fintype K := Module.fintypeOfFintype (Module.finBasis F K)
  have hcard : Fintype.card K = 2 ^ m := by rw [Module.card_eq_pow_finrank (K := F), hq, hfin]
  have hzo (x : K) := eq_zero_or_eq_one_of_sq_eq (eval_trPoly_sq hq hm hcard x)
  let Φ : K →ₗ[F] Module.Dual F K := mkLinearMapOfAdd hq
    (fun c ↦ mkLinearMapOfAdd hq (fun x ↦ toBase (F := F) ((trPoly K m).eval (c * x)))
      fun x y ↦ by rw [mul_add, eval_trPoly_add hq, toBase_add hq (hzo _) (hzo _)])
    fun _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [mkLinearMapOfAdd_apply, LinearMap.add_apply]
      rw [add_mul, eval_trPoly_add hq, toBase_add hq (hzo _) (hzo _)]
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro c hc; rw [Submodule.mem_bot]
    exact trPoly_nondegenerate hm hcard fun x ↦
      (toBase_eq_zero_iff (F := F) _).mp (LinearMap.congr_fun (LinearMap.mem_ker.mp hc) x)
  have hrr := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero] at hrr
  have htop : LinearMap.range Φ = ⊤ := Submodule.eq_of_le_of_finrank_eq le_top
    (by rw [hrr, finrank_top, Subspace.dual_finrank_eq])
  obtain ⟨α, hα⟩ := LinearMap.mem_range.mp (htop.symm ▸ Submodule.mem_top (x := φ))
  exact ⟨α, fun x ↦ by rw [eval_trLinearPoly, ← hα]; exact (algebraMap_toBase (hzo (α * x))).symm⟩

/-- Circular-lag condition $k \le d_{\mathbb{Z}/m\mathbb{Z}}(a, b)$ on exponents $a, b < m$. -/
def IsLagPair (m k a b : ℕ) : Prop :=
  a < m ∧ b < m ∧ (a + k ≤ b ∨ b + k ≤ a) ∧ a + k ≤ b + m ∧ b + k ≤ a + m

/-- Definitional iff for `IsLagPair`. -/
@[simp] theorem isLagPair_iff {m k a b : ℕ} : IsLagPair m k a b ↔
    a < m ∧ b < m ∧ (a + k ≤ b ∨ b + k ≤ a) ∧ a + k ≤ b + m ∧ b + k ≤ a + m := by rfl

/-- The $K$-submodule of $K[X]$ spanned by $\{X^{2^t} : t < m\}$ and quadratic Frobenius monomials
$X^{2^a + 2^b}$ ($a, b < m$) whose circular distance modulo $m$ is at least $k$. -/
def quadLagSubmodule (K : Type*) [Semiring K] (m k : ℕ) : Submodule K K[X] :=
  Submodule.span K ({P | ∃ t < m, P = X ^ (2 ^ t)} ∪
    {P | ∃ a b, IsLagPair m k a b ∧ P = X ^ (2 ^ a + 2 ^ b)})

private lemma X_pow_two_pow_mem_quadLag {K : Type*} [Semiring K] {m k t : ℕ} (ht : t < m) :
    (X ^ (2 ^ t) : K[X]) ∈ quadLagSubmodule K m k := Submodule.subset_span (Or.inl ⟨t, ht, rfl⟩)

/-- Every quadratic Frobenius monomial $X^{2^a + 2^b}$ satisfying `IsLagPair m k a b` belongs to
`quadLagSubmodule K m k`. -/
theorem X_pow_lag_mem_quadLag {K : Type*} [Semiring K] {m k a b : ℕ} (hab : IsLagPair m k a b) :
    (X ^ (2 ^ a + 2 ^ b) : K[X]) ∈ quadLagSubmodule K m k :=
  Submodule.subset_span (Or.inr ⟨a, b, hab, rfl⟩)

/-- Every trace linear polynomial `trLinearPoly m α` belongs to `quadLagSubmodule K m k`. -/
theorem trLinearPoly_mem_quadLag {K : Type*} [Semiring K] (m k : ℕ) (α : K) :
    trLinearPoly m α ∈ quadLagSubmodule K m k :=
  Submodule.sum_mem _ fun _ ht ↦ by
    rw [← Polynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (X_pow_two_pow_mem_quadLag (Finset.mem_range.mp ht))

private lemma isLagPair_shift {m k a b a' b' : ℕ} (hk : 1 ≤ k) (hab : IsLagPair m (k + 1) a b)
    (ha' : a' = a ∨ a' = (a + 1) % m) (hb' : b' = b ∨ b' = (b + 1) % m) :
    IsLagPair m k a' b' := by
  rw [isLagPair_iff] at hab ⊢; rcases hab with ⟨ha, hb, h1, h2, h3⟩
  have hmod (x : ℕ) (hx : x < m) : (x + 1) % m = if x + 1 = m then 0 else x + 1 := by
    split_ifs with h; · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [hmod a ha] at ha'; rw [hmod b hb] at hb'
  by_cases ham : a + 1 = m <;> by_cases hbm : b + 1 = m <;>
    simp only [ham, hbm, ↓reduceIte] at ha' hb'
  · omega
  all_goals rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Substituting $z \mapsto z^2 + w z$ into $Q \in \mathrm{quadLagSubmodule}\ K\ m\ (k + 1)$
($1 \le k$, $|K| = 2^m$) coincides pointwise on $K$ with a polynomial in
`quadLagSubmodule K m k`. -/
theorem exists_quadLag_comp_artinSchreier {F K : Type*} [Field F] [Fintype F] [Field K]
    [Fintype K] [Algebra F K] (hq : Fintype.card F = 2) {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hcard : Fintype.card K = 2 ^ m) {Q : K[X]} (hQ : Q ∈ quadLagSubmodule K m (k + 1)) (w : K) :
    ∃ Q' ∈ quadLagSubmodule K m k, ∀ z : K, Q'.eval z = Q.eval (z ^ 2 + w * z) := by
  let linShift (t : ℕ) : K[X] := X ^ (2 ^ ((t + 1) % m)) + C (w ^ (2 ^ t)) * X ^ (2 ^ t)
  have hlin_eval (t : ℕ) (z : K) : (linShift t).eval z = (z ^ 2 + w * z) ^ (2 ^ t) := by
    simp only [linShift, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    rw [pow_two_pow_mod_of_pow_eq (hcard ▸ FiniteField.pow_card z) (t + 1),
      add_pow_two_pow_of_card_two hq, mul_pow, ← pow_mul, mul_comm 2, Nat.pow_succ]
  refine Submodule.span_induction ?_ ⟨0, Submodule.zero_mem _, by simp⟩
    (fun _ _ _ _ ⟨p', hp', hep⟩ ⟨q', hq', heq⟩ ↦
      ⟨p' + q', Submodule.add_mem _ hp' hq', fun z ↦ by simp [hep z, heq z]⟩)
    (fun c _ _ ⟨p', hp', hep⟩ ↦
      ⟨c • p', Submodule.smul_mem _ c hp', fun z ↦ by simp [eval_smul, hep z]⟩) hQ
  rintro P (⟨t, ht, rfl⟩ | ⟨a, b, hab, rfl⟩)
  · refine ⟨linShift t, ?_, fun z ↦ by simpa using hlin_eval t z⟩
    dsimp [linShift]; rw [← Polynomial.smul_eq_C_mul]
    exact Submodule.add_mem _ (X_pow_two_pow_mem_quadLag (Nat.mod_lt _ (by omega)))
      (Submodule.smul_mem _ _ (X_pow_two_pow_mem_quadLag ht))
  · refine ⟨linShift a * linShift b, ?_, fun z ↦ by simp [pow_add, hlin_eval a z, hlin_eval b z]⟩
    have hm' {a' b' : ℕ} (ha' : a' = a ∨ a' = (a + 1) % m) (hb' : b' = b ∨ b' = (b + 1) % m) :=
      X_pow_lag_mem_quadLag (K := K) (isLagPair_shift hk hab ha' hb')
    rw [show linShift a * linShift b = X ^ (2 ^ ((a + 1) % m) + 2 ^ ((b + 1) % m)) +
        (w ^ (2 ^ b)) • (X ^ (2 ^ ((a + 1) % m) + 2 ^ b) : K[X]) +
        (w ^ (2 ^ a)) • (X ^ (2 ^ a + 2 ^ ((b + 1) % m)) : K[X]) +
        (w ^ (2 ^ a) * w ^ (2 ^ b)) • (X ^ (2 ^ a + 2 ^ b) : K[X]) by
      dsimp [linShift]; simp only [Polynomial.smul_eq_C_mul, pow_add, Polynomial.C_mul]; ring]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (hm' (Or.inr rfl)
      (Or.inr rfl)) (Submodule.smul_mem _ _ (hm' (Or.inr rfl) (Or.inl rfl))))
      (Submodule.smul_mem _ _ (hm' (Or.inl rfl) (Or.inr rfl))))
      (Submodule.smul_mem _ _ (hm' (Or.inl rfl) (Or.inl rfl)))

/-- Every polynomial in `quadLagSubmodule K m k` ($1 \le k$, $2k \le m$) has degree at most
$2^{m-1} + 2^{m-1-k}$. -/
theorem natDegree_le_of_mem_quadLag {K : Type*} [CommRing K] [Nontrivial K] {m k : ℕ}
    (hk : 1 ≤ k) (hkm : 2 * k ≤ m) {Q : K[X]} (hQ : Q ∈ quadLagSubmodule K m k) :
    Q.natDegree ≤ 2 ^ (m - 1) + 2 ^ (m - 1 - k) := by
  refine Submodule.span_induction ?_ (by simp)
    (fun p q _ _ hp hq ↦ (Polynomial.natDegree_add_le p q).trans (max_le hp hq))
    (fun c p _ hp ↦ (Polynomial.natDegree_smul_le c p).trans hp) hQ
  rintro P (⟨t, ht, rfl⟩ | ⟨a, b, ⟨ha, hb, hab_or, _, _⟩, rfl⟩) <;> rw [Polynomial.natDegree_X_pow]
  · exact (Nat.pow_le_pow_right (by decide) (by omega)).trans (Nat.le_add_right _ _)
  · rcases hab_or with hle | hle
    · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : a ≤ m - 1 - k)
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : b ≤ m - 1); omega
    · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : a ≤ m - 1)
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : b ≤ m - 1 - k); omega

/-- Every polynomial in `quadLagSubmodule K m k` vanishes at $0$. -/
theorem eval_zero_of_mem_quadLag {K : Type*} [CommRing K] {m k : ℕ} {Q : K[X]}
    (hQ : Q ∈ quadLagSubmodule K m k) : Q.eval 0 = 0 := by
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hp hq ↦ by simp [hp, hq])
    (fun _ _ _ hp ↦ by simp [Polynomial.eval_smul, hp]) hQ
  rintro P (⟨t, _, rfl⟩ | ⟨a, b, _, rfl⟩)
  · simp [zero_pow (by positivity : 2 ^ t ≠ 0)]
  · simp [zero_pow (by positivity : 2 ^ a + 2 ^ b ≠ 0)]

/-- Polarization $B_Q(x, y) = Q(x + y) + Q(x) + Q(y)$ of a polynomial $Q \in K[X]$. -/
def polarEval {K : Type*} [CommRing K] (Q : K[X]) (x y : K) : K :=
  Q.eval (x + y) + Q.eval x + Q.eval y

/-- Definitional expansion of `polarEval`. -/
theorem polarEval_def {K : Type*} [CommRing K] (Q : K[X]) (x y : K) :
    polarEval Q x y = Q.eval (x + y) + Q.eval x + Q.eval y := by rfl

private lemma polarEval_poly_add {K : Type*} [CommRing K] (P Q : K[X]) (x y : K) :
    polarEval (P + Q) x y = polarEval P x y + polarEval Q x y := by
  dsimp [polarEval]; simp only [Polynomial.eval_add]; ring

/-- Symmetry $B_Q(x, y) = B_Q(y, x)$ of `polarEval`. -/
theorem polarEval_symm {K : Type*} [CommRing K] (Q : K[X]) (x y : K) :
    polarEval Q x y = polarEval Q y x := by dsimp [polarEval]; rw [add_comm x y]; ring

/-- Alternating property $B_Q(x, x) = 0$ in characteristic $2$ when $Q(0) = 0$. -/
theorem polarEval_self {F K : Type*} [Field F] [Fintype F] [CommRing K] [Algebra F K]
    (hq : Fintype.card F = 2) {Q : K[X]} (hQ0 : Q.eval 0 = 0) (x : K) : polarEval Q x x = 0 := by
  dsimp [polarEval]
  rw [add_self_eq_zero_of_card_two hq x, hQ0, zero_add, add_self_eq_zero_of_card_two hq]

/-- Characteristic-$2$ expansion $Q(x + y) = Q(x) + Q(y) + B_Q(x, y)$. -/
theorem eval_add_eq_polarEval {F K : Type*} [Field F] [Fintype F] [CommRing K] [Algebra F K]
    (hq : Fintype.card F = 2) (Q : K[X]) (x y : K) :
    Q.eval (x + y) = Q.eval x + Q.eval y + polarEval Q x y := by
  dsimp [polarEval]; linear_combination -add_self_eq_zero_of_card_two hq (Q.eval x) -
    add_self_eq_zero_of_card_two hq (Q.eval y)

/-- Finite-sum linearity of `polarEval` in the polynomial argument. -/
theorem polarEval_finset_sum {K ι : Type*} [CommRing K] (s : Finset ι) (f : ι → K[X]) (x y : K) :
    polarEval (∑ i ∈ s, f i) x y = ∑ i ∈ s, polarEval (f i) x y := by
  classical
  refine Finset.induction_on s (by simp [polarEval]) fun a s ha ih ↦ ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha, polarEval_poly_add, ih]

/-- Explicit polarization of $X^{2^a + 2^b}$ over a binary algebra. -/
theorem polarEval_X_pow_add {F K : Type*} [Field F] [Fintype F] [CommRing K] [Algebra F K]
    (hq : Fintype.card F = 2) (a b : ℕ) (x y : K) :
    polarEval (X ^ (2 ^ a + 2 ^ b) : K[X]) x y =
      x ^ (2 ^ a) * y ^ (2 ^ b) + y ^ (2 ^ a) * x ^ (2 ^ b) := by
  dsimp [polarEval]; simp only [Polynomial.eval_pow, Polynomial.eval_X]
  rw [pow_add, pow_add, pow_add, add_pow_two_pow_of_card_two hq, add_pow_two_pow_of_card_two hq]
  linear_combination add_self_eq_zero_of_card_two hq (x ^ (2 ^ a) * x ^ (2 ^ b)) +
    add_self_eq_zero_of_card_two hq (y ^ (2 ^ a) * y ^ (2 ^ b))

/-- Right additivity of `polarEval Q` for $Q \in \mathrm{quadLagSubmodule}\ K\ m\ k$. -/
theorem polarEval_add_right_of_mem_quadLag {F K : Type*} [Field F] [Fintype F] [CommRing K]
    [Algebra F K] (hq : Fintype.card F = 2) {m k : ℕ} {Q : K[X]} (hQ : Q ∈ quadLagSubmodule K m k)
    (x y z : K) : polarEval Q x (y + z) = polarEval Q x y + polarEval Q x z := by
  refine Submodule.span_induction ?_ (by simp [polarEval])
    (fun p q _ _ hp hq' ↦ by
      rw [polarEval_poly_add, polarEval_poly_add, polarEval_poly_add, hp, hq']; ring)
    (fun c p _ hp ↦ by
      have hcp (u v : K) : polarEval (c • p) u v = c * polarEval p u v := by
        dsimp [polarEval]; simp only [Polynomial.eval_smul, smul_eq_mul]; ring
      rw [hcp, hcp, hcp, hp, mul_add]) hQ
  rintro P (⟨t, _, rfl⟩ | ⟨a, b, _, rfl⟩)
  · have hlin (u v : K) : polarEval (X ^ (2 ^ t) : K[X]) u v = 0 := by
      dsimp [polarEval]; simp only [eval_pow, eval_X, add_pow_two_pow_of_card_two hq]
      linear_combination add_self_eq_zero_of_card_two hq (u ^ (2 ^ t)) +
        add_self_eq_zero_of_card_two hq (v ^ (2 ^ t))
    simp [hlin]
  · simp only [polarEval_X_pow_add hq, add_pow_two_pow_of_card_two hq]; ring

private lemma polarEval_add_left_of_mem_quadLag {F K : Type*} [Field F] [Fintype F] [CommRing K]
    [Algebra F K] (hq : Fintype.card F = 2) {m k : ℕ} {Q : K[X]} (hQ : Q ∈ quadLagSubmodule K m k)
    (x y z : K) : polarEval Q (x + y) z = polarEval Q x z + polarEval Q y z := by
  rw [polarEval_symm, polarEval_add_right_of_mem_quadLag hq hQ, polarEval_symm Q z x,
    polarEval_symm Q z y]

/-- Radical $F$-subspace $\mathrm{rad}(B_Q) = \{x \in K : \forall y \in K,\ B_Q(x, y) = 0\}$. -/
def radSubmodule {F K : Type*} [Field F] [Fintype F] [CommRing K] [Algebra F K]
    (hq : Fintype.card F = 2) {m k : ℕ} {Q : K[X]} (hQ : Q ∈ quadLagSubmodule K m k) :
    Submodule F K where
  carrier := {x : K | ∀ y : K, polarEval Q x y = 0}
  zero_mem' _ := by simp [polarEval, eval_zero_of_mem_quadLag hQ, add_self_eq_zero_of_card_two hq]
  add_mem' hx₁ hx₂ y := by rw [polarEval_add_left_of_mem_quadLag hq hQ, hx₁ y, hx₂ y, add_zero]
  smul_mem' c _ hx y := by
    rcases eq_zero_or_eq_one_of_card_two hq c with rfl | rfl
    · simp [polarEval, eval_zero_of_mem_quadLag hQ, add_self_eq_zero_of_card_two hq]
    · simpa using hx y

/-- Membership in `radSubmodule hq hQ`. -/
@[simp] theorem mem_radSubmodule {F K : Type*} [Field F] [Fintype F] [CommRing K] [Algebra F K]
    (hq : Fintype.card F = 2) {m k : ℕ} {Q : K[X]} (hQ : Q ∈ quadLagSubmodule K m k) {x : K} :
    x ∈ radSubmodule hq hQ ↔ ∀ y : K, polarEval Q x y = 0 := by rfl

/-- Polarization of a $\{0, 1\}$-valued polynomial in `quadLagSubmodule` is $\{0, 1\}$-valued. -/
theorem polarEval_eq_zero_or_one {F K : Type*} [Field F] [Fintype F] [CommRing K] [Algebra F K]
    (hq : Fintype.card F = 2) {Q : K[X]} (hQ_zo : ∀ z : K, Q.eval z = 0 ∨ Q.eval z = 1) (x y : K) :
    polarEval Q x y = 0 ∨ polarEval Q x y = 1 := by
  dsimp [polarEval]; have h11 := add_self_eq_zero_of_card_two (K := K) hq 1
  rcases hQ_zo (x + y) with h1 | h1 <;> rcases hQ_zo x with h2 | h2 <;>
    rcases hQ_zo y with h3 | h3 <;> simp [h1, h2, h3, h11]

/-- Bundled $F$-bilinear polarization map $K \to_F \mathrm{Dual}_F(K)$ of a $\{0, 1\}$-valued
polynomial $Q \in \mathrm{quadLagSubmodule}\ K\ m\ k$. -/
def polarBilinMap {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    (hq : Fintype.card F = 2) {m k : ℕ} {Q : K[X]} (hQ : Q ∈ quadLagSubmodule K m k)
    (hQ_zo : ∀ z : K, Q.eval z = 0 ∨ Q.eval z = 1) : K →ₗ[F] Module.Dual F K :=
  mkLinearMapOfAdd hq
    (fun x ↦ mkLinearMapOfAdd hq (fun y ↦ toBase (F := F) (polarEval Q x y)) fun _ _ ↦ by
      rw [polarEval_add_right_of_mem_quadLag hq hQ, toBase_add hq
        (polarEval_eq_zero_or_one hq hQ_zo _ _) (polarEval_eq_zero_or_one hq hQ_zo _ _)])
    fun _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [mkLinearMapOfAdd_apply, LinearMap.add_apply]
      rw [polarEval_add_left_of_mem_quadLag hq hQ, toBase_add hq
        (polarEval_eq_zero_or_one hq hQ_zo _ _) (polarEval_eq_zero_or_one hq hQ_zo _ _)]

/-- Evaluation of `polarBilinMap`. -/
@[simp] theorem polarBilinMap_apply {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    (hq : Fintype.card F = 2) {m k : ℕ} {Q : K[X]} (hQ : Q ∈ quadLagSubmodule K m k)
    (hQ_zo : ∀ z : K, Q.eval z = 0 ∨ Q.eval z = 1) (x y : K) :
    polarBilinMap hq hQ hQ_zo x y = toBase (F := F) (polarEval Q x y) := by rfl

end Papers.arxiv_2607_28741
