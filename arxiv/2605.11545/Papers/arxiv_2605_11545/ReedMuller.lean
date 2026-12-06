module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkatesan Guruswami, Xuandi Ren, Shaoxuan
   Tang, "Strong Inapproximability for a Promise Rank Problem", arXiv:2605.11545,
   https://arxiv.org/abs/2605.11545. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_11545.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Binary Reed–Muller Codes, Point Representations, and Point Isolators

This module develops the binary multilinear polynomial (Reed–Muller) infrastructure used in
Section 3 and Appendix B of Guruswami, Ren, and Tang (`arXiv:2605.11545`):

* Multilinear monomials `rmMonom`, binary Reed–Muller codes `rmCode`, constant-free codes
  `rmCodeZeroConst`, and the monomial basis `rmMonomBasis`.
* Euclidean duality `rmDual_eq_rmCode` ($\mathrm{RM}(r, m)^\perp =
  \mathrm{RM}(m - r - 1, m)$) and minimum Hamming weight bounds
  `two_pow_sub_le_hammingWeight_of_mem_rmCode` and `two_pow_succ_le_hammingWeight_of_mem_rmDual`.
* **Lemma 3.2** (`exists_finset_repr_linear_functional`, `exists_min_finset_repr`,
  `odd_card_of_repr_one`): every linear functional on $\mathrm{RM}(d, m)$ is represented by
  evaluation sums over a subset $\beta \subseteq \mathbb{F}_2^m$, of odd cardinality if
  $\sigma(1) = 1$.
* **Lemma 3.3** (`exists_point_isolator`): any point in $T \subseteq \mathbb{F}_2^m$ of size
  $|T| < 2^\rho$ can be isolated by a polynomial in $\mathrm{RM}(\rho, m)$.
* Linear pullback `pullbackFun`, mod-2 pushforward `pushforwardFun`, and their adjointness.
-/

public section

namespace Papers.arxiv_2605_11545

open Finset Submodule
open scoped BigOperators

/-! ### 1. Multilinear monomials and binary Reed–Muller codes -/

/-- The multilinear monomial $x^S = \prod_{i \in S} x_i$ as a function on $\mathbb{F}_2^m$. -/
@[expose] def rmMonom (m : ℕ) (S : Finset (Fin m)) : (Fin m → ZMod 2) → ZMod 2 :=
  fun x => ∏ i ∈ S, x i

theorem rmMonom_apply (m : ℕ) (S : Finset (Fin m)) (x : Fin m → ZMod 2) :
    rmMonom m S x = ∏ i ∈ S, x i :=
  rfl

/-- The binary Reed–Muller code $\mathrm{RM}(d, m)$: the $\mathbb{F}_2$-linear span of
multilinear monomials of degree at most $d$ on $\mathbb{F}_2^m$. -/
def rmCode (m d : ℕ) : Submodule (ZMod 2) ((Fin m → ZMod 2) → ZMod 2) :=
  Submodule.span (ZMod 2) ((rmMonom m) '' {S : Finset (Fin m) | S.card ≤ d})

/-- Constant-free multilinear polynomials of degree at most $d$ on $\mathbb{F}_2^m$: those
polynomials in $\mathrm{RM}(d, m)$ vanishing at $\mathbf{0}$. -/
def rmCodeZeroConst (m d : ℕ) : Submodule (ZMod 2) ((Fin m → ZMod 2) → ZMod 2) :=
  rmCode m d ⊓ LinearMap.ker (LinearMap.proj (0 : Fin m → ZMod 2))

theorem mem_rmCodeZeroConst {m d : ℕ} {f : (Fin m → ZMod 2) → ZMod 2} :
    f ∈ rmCodeZeroConst m d ↔ f ∈ rmCode m d ∧ f 0 = 0 :=
  Iff.rfl

@[simp]
theorem rmMonom_empty (m : ℕ) : rmMonom m ∅ = (1 : (Fin m → ZMod 2) → ZMod 2) := by
  ext x; simp [rmMonom]

theorem rmMonom_mul (m : ℕ) (S T : Finset (Fin m)) :
    rmMonom m S * rmMonom m T = rmMonom m (S ∪ T) := by
  ext x
  exact (isBoolVec_zmod2 x).boolMonomial_mul S T

theorem rmMonom_mem_rmCode {m d : ℕ} {S : Finset (Fin m)} (hS : S.card ≤ d) :
    rmMonom m S ∈ rmCode m d :=
  Submodule.subset_span ⟨S, hS, rfl⟩

theorem one_mem_rmCode (m d : ℕ) : (1 : (Fin m → ZMod 2) → ZMod 2) ∈ rmCode m d := by
  rw [← rmMonom_empty m]
  exact rmMonom_mem_rmCode (Nat.zero_le d)

theorem rmCode_mono {m d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : rmCode m d₁ ≤ rmCode m d₂ :=
  Submodule.span_mono (Set.image_mono fun _ hS => hS.trans h)

theorem mul_mem_rmCode {m d₁ d₂ : ℕ} {f g : (Fin m → ZMod 2) → ZMod 2}
    (hf : f ∈ rmCode m d₁) (hg : g ∈ rmCode m d₂) :
    f * g ∈ rmCode m (d₁ + d₂) := by
  induction hf using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨S, hS, rfl⟩
    induction hg using Submodule.span_induction with
    | mem v hv =>
      rcases hv with ⟨T, hT, rfl⟩
      rw [rmMonom_mul]
      exact rmMonom_mem_rmCode ((Finset.card_union_le S T).trans (Nat.add_le_add hS hT))
    | zero => simp
    | add x y _ _ ihx ihy => rw [mul_add]; exact Submodule.add_mem _ ihx ihy
    | smul c x _ ihx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ihx
  | zero => simp
  | add x y _ _ ihx ihy => rw [add_mul]; exact Submodule.add_mem _ ihx ihy
  | smul c x _ ihx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ihx

/-- Evaluation of a monomial `rmMonom m T` at the indicator vector of `S` is `1` iff `T ⊆ S`. -/
private theorem rmMonom_eval_ind (m : ℕ) (S T : Finset (Fin m)) :
    rmMonom m T (fun i => if i ∈ S then 1 else 0) = if T ⊆ S then 1 else 0 := by
  by_cases hTS : T ⊆ S
  · rw [ite_eq_left hTS]
    exact Finset.prod_eq_one fun i hi => ite_eq_left (hTS hi)
  · rw [ite_eq_right hTS]
    rw [Finset.not_subset] at hTS
    rcases hTS with ⟨i, hiT, hiS⟩
    exact Finset.prod_eq_zero hiT (ite_eq_right hiS)

/-- The $2^m$ multilinear monomials are linearly independent over $\mathbb{F}_2$ (Appendix B,
Lemma 3.2 proof core). -/
theorem linearIndependent_rmMonom (m : ℕ) :
    LinearIndependent (ZMod 2) (rmMonom m) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  have hnonempty : (Finset.univ.filter fun S : Finset (Fin m) => c S ≠ 0).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne
    intro S
    by_contra hS
    have hmem : S ∈ Finset.univ.filter fun S : Finset (Fin m) => c S ≠ 0 := by simp [hS]
    rw [hemp] at hmem
    simp at hmem
  obtain ⟨S, hSmem, hSmin⟩ :=
    Finset.exists_min_image _ (fun T : Finset (Fin m) => T.card) hnonempty
  have hSc : c S ≠ 0 := (Finset.mem_filter.1 hSmem).2
  have heval := congrFun hc (fun i => if i ∈ S then 1 else 0)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, rmMonom_eval_ind] at heval
  have hcollapse : (∑ T : Finset (Fin m), c T * (if T ⊆ S then 1 else 0)) = c S := by
    rw [Finset.sum_eq_single S]
    · simp
    · intro T _ hTS
      by_cases hsub : T ⊆ S
      · have hlt : T.card < S.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hTS⟩)
        have hcT : c T = 0 := by
          by_contra hcT0
          have hle := hSmin T (Finset.mem_filter.2 ⟨Finset.mem_univ T, hcT0⟩)
          omega
        simp [hcT]
      · simp [hsub]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ S))
  rw [hcollapse] at heval
  exact hSc heval

/-- The multilinear monomial basis of all $\mathbb{F}_2$-valued functions on $\mathbb{F}_2^m$. -/
noncomputable def rmMonomBasis (m : ℕ) :
    Module.Basis (Finset (Fin m)) (ZMod 2) ((Fin m → ZMod 2) → ZMod 2) :=
  Module.Basis.mk (linearIndependent_rmMonom m) (by
    have hcard : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (rmMonom m))) =
        Module.finrank (ZMod 2) ((Fin m → ZMod 2) → ZMod 2) := by
      rw [finrank_span_eq_card (linearIndependent_rmMonom m), Module.finrank_pi,
        Fintype.card_finset, Fintype.card_pi]
      simp [ZMod.card]
    exact (Submodule.eq_top_of_finrank_eq hcard).ge)

@[simp]
theorem rmMonomBasis_apply (m : ℕ) (S : Finset (Fin m)) :
    rmMonomBasis m S = rmMonom m S := by
  simp [rmMonomBasis]

/-- A function lies in `rmCode m d` iff every monomial in its unique expansion has degree `≤ d`. -/
theorem mem_rmCode_iff {m d : ℕ} {f : (Fin m → ZMod 2) → ZMod 2} :
    f ∈ rmCode m d ↔ ∀ S : Finset (Fin m), (rmMonomBasis m).repr f S ≠ 0 → S.card ≤ d := by
  classical
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨T, hT, rfl⟩
      intro S hS
      rw [← rmMonomBasis_apply m T, Module.Basis.repr_self] at hS
      by_cases hST : T = S
      · subst hST; exact hT
      · simp [hST] at hS
    | zero => intro S hS; simp at hS
    | add x y _ _ ihx ihy =>
      intro S hS
      rw [map_add, Finsupp.add_apply] at hS
      by_cases hx : (rmMonomBasis m).repr x S = 0
      · rw [hx, zero_add] at hS; exact ihy S hS
      · exact ihx S hx
    | smul c x _ ihx =>
      intro S hS
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at hS
      exact ihx S (right_ne_zero_of_mul hS)
  · intro hdeg
    have hrepr := (rmMonomBasis m).sum_repr f
    rw [← hrepr]
    refine Submodule.sum_mem _ fun S _ => ?_
    by_cases hc : (rmMonomBasis m).repr f S = 0
    · simp [hc]
    · rw [rmMonomBasis_apply]
      exact Submodule.smul_mem _ _ (rmMonom_mem_rmCode (hdeg S hc))

theorem rmCode_eq_top_of_le {m d : ℕ} (h : m ≤ d) : rmCode m d = ⊤ := by
  rw [eq_top_iff]
  intro f _
  rw [mem_rmCode_iff]
  intro S _
  exact (S.card_le_univ.trans (by simp)).trans h

theorem finrank_rmCode (m d : ℕ) :
    Module.finrank (ZMod 2) (rmCode m d) = (subsetsLE m d).card := by
  classical
  have himg : (rmMonom m) '' {S : Finset (Fin m) | S.card ≤ d} =
      Set.range (rmMonom m ∘ (Subtype.val : subsetsLE m d → Finset (Fin m))) := by
    ext f
    simp [subsetsLE_eq_filter]
  rw [rmCode, himg, finrank_span_eq_card
    ((linearIndependent_rmMonom m).comp (Subtype.val : subsetsLE m d → Finset (Fin m))
      Subtype.val_injective), Fintype.card_coe]

theorem rmCodeZeroConst_eq_span (m d : ℕ) :
    rmCodeZeroConst m d =
      Submodule.span (ZMod 2) ((rmMonom m) '' {S : Finset (Fin m) | 1 ≤ S.card ∧ S.card ≤ d}) := by
  classical
  apply le_antisymm
  · intro f hf
    rw [mem_rmCodeZeroConst] at hf
    have hrepr := (rmMonomBasis m).sum_repr f
    have h0 : (rmMonomBasis m).repr f ∅ = 0 := by
      have hev := congrFun hrepr 0
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rmMonomBasis_apply] at hev
      rw [Finset.sum_eq_single (∅ : Finset (Fin m))] at hev
      · simpa [rmMonom, hf.2] using hev
      · intro S _ hSne
        have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.2 hSne
        rcases hne with ⟨i, hi⟩
        have hprod : rmMonom m S 0 = 0 := Finset.prod_eq_zero hi rfl
        simp [hprod]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ ∅))
    rw [← hrepr]
    refine Submodule.sum_mem _ fun S _ => ?_
    by_cases hc : (rmMonomBasis m).repr f S = 0
    · simp [hc]
    · have hSne : S ≠ ∅ := fun h => hc (h ▸ h0)
      have hpos : 1 ≤ S.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hSne)
      have hle : S.card ≤ d := (mem_rmCode_iff.1 hf.1) S hc
      rw [rmMonomBasis_apply]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨S, ⟨hpos, hle⟩, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨S, ⟨hpos, hle⟩, rfl⟩
    refine ⟨rmMonom_mem_rmCode hle, ?_⟩
    obtain ⟨i, hi⟩ := Finset.card_pos.1 hpos
    exact Finset.prod_eq_zero hi rfl

/-! ### 2. Euclidean inner product, Reed–Muller duality, and minimum distance -/

/-- The $\mathbb{F}_2$-valued Euclidean inner product on functions
$\mathbb{F}_2^m \to \mathbb{F}_2$. -/
@[expose] def dotProdFun {m : ℕ} (f g : (Fin m → ZMod 2) → ZMod 2) : ZMod 2 :=
  ∑ x : Fin m → ZMod 2, f x * g x

theorem dotProdFun_eq_sum {m : ℕ} (f g : (Fin m → ZMod 2) → ZMod 2) :
    dotProdFun f g = ∑ x : Fin m → ZMod 2, f x * g x :=
  rfl

theorem dotProdFun_comm {m : ℕ} (f g : (Fin m → ZMod 2) → ZMod 2) :
    dotProdFun f g = dotProdFun g f :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem dotProdFun_add_left {m : ℕ} (f₁ f₂ g : (Fin m → ZMod 2) → ZMod 2) :
    dotProdFun (f₁ + f₂) g = dotProdFun f₁ g + dotProdFun f₂ g := by
  simp [dotProdFun, add_mul, Finset.sum_add_distrib]

theorem dotProdFun_add_right {m : ℕ} (f g₁ g₂ : (Fin m → ZMod 2) → ZMod 2) :
    dotProdFun f (g₁ + g₂) = dotProdFun f g₁ + dotProdFun f g₂ := by
  simp [dotProdFun, mul_add, Finset.sum_add_distrib]

theorem dotProdFun_smul_left {m : ℕ} (c : ZMod 2) (f g : (Fin m → ZMod 2) → ZMod 2) :
    dotProdFun (c • f) g = c * dotProdFun f g := by
  simp [dotProdFun, mul_assoc, Finset.mul_sum]

theorem dotProdFun_smul_right {m : ℕ} (c : ZMod 2) (f g : (Fin m → ZMod 2) → ZMod 2) :
    dotProdFun f (c • g) = c * dotProdFun f g := by
  rw [dotProdFun_comm, dotProdFun_smul_left, dotProdFun_comm]

/-- The Euclidean dual code $\mathrm{RM}(r, m)^\perp$. -/
def rmDual (m r : ℕ) : Submodule (ZMod 2) ((Fin m → ZMod 2) → ZMod 2) where
  carrier := {f | ∀ g ∈ rmCode m r, dotProdFun f g = 0}
  zero_mem' := fun _ _ => by simp [dotProdFun]
  add_mem' := fun hf₁ hf₂ g hg => by rw [dotProdFun_add_left, hf₁ g hg, hf₂ g hg, add_zero]
  smul_mem' := fun c _ hf g hg => by rw [dotProdFun_smul_left, hf g hg, mul_zero]

theorem mem_rmDual {m r : ℕ} {f : (Fin m → ZMod 2) → ZMod 2} :
    f ∈ rmDual m r ↔ ∀ g ∈ rmCode m r, dotProdFun f g = 0 :=
  Iff.rfl

theorem rmDual_antitone {m r₁ r₂ : ℕ} (h : r₁ ≤ r₂) : rmDual m r₂ ≤ rmDual m r₁ :=
  fun _ hf g hg => hf g (rmCode_mono h hg)

theorem sum_rmMonom_eq (m : ℕ) (S : Finset (Fin m)) :
    (∑ x : Fin m → ZMod 2, rmMonom m S x) = if S = Finset.univ then 1 else 0 := by
  classical
  by_cases hU : S = Finset.univ
  · subst hU
    rw [ite_eq_left rfl]
    rw [Finset.sum_eq_single (fun _ : Fin m => (1 : ZMod 2))]
    · simp [rmMonom]
    · intro x _ hx
      have hex : ∃ i : Fin m, x i ≠ 1 := by
        by_contra hall
        push Not at hall
        exact hx (funext hall)
      rcases hex with ⟨i, hi⟩
      have h0 : x i = 0 := by
        rcases isBoolVec_zmod2 x i with h | h
        · exact h
        · exact False.elim (hi h)
      exact Finset.prod_eq_zero (Finset.mem_univ i) h0
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  · rw [ite_eq_right hU]
    have hex : ∃ i : Fin m, i ∉ S := by
      by_contra hall
      push Not at hall
      apply hU
      ext i
      simp [hall i]
    rcases hex with ⟨i₀, hi₀⟩
    let flip : (Fin m → ZMod 2) → (Fin m → ZMod 2) :=
      fun x j => if j = i₀ then x j + 1 else x j
    have hinv : ∀ x, flip (flip x) = x := by
      intro x; funext j; dsimp [flip]; split_ifs
      · have h2 : ∀ z : ZMod 2, z + 1 + 1 = z := by decide
        exact h2 (x j)
      · rfl
    have hval : ∀ x, rmMonom m S (flip x) = rmMonom m S x := by
      intro x
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ i₀ := fun h => hi₀ (h ▸ hj)
      simp [flip, hne]
    let A0 : Finset (Fin m → ZMod 2) := Finset.univ.filter fun x => x i₀ = 0
    let A1 : Finset (Fin m → ZMod 2) := Finset.univ.filter fun x => x i₀ = 1
    have hdisj : Disjoint A0 A1 := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      have h0 := (Finset.mem_filter.1 hx0).2
      have h1 := (Finset.mem_filter.1 hx1).2
      rw [h0] at h1
      exact absurd h1 (by decide)
    have hunion : A0 ∪ A1 = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, A0, A1]
      exact isBoolVec_zmod2 x i₀
    have hbij : ∑ x ∈ A1, rmMonom m S x = ∑ x ∈ A0, rmMonom m S x := by
      refine Finset.sum_bij (fun x _ => flip x) ?_ ?_ ?_ ?_
      · intro x hx
        have hx1 := (Finset.mem_filter.1 hx).2
        simp only [A0, Finset.mem_filter, Finset.mem_univ, true_and, flip, ite_true, hx1]
        decide
      · intro x _ y _ hxy
        have := congrArg flip hxy
        rwa [hinv, hinv] at this
      · intro y hy
        have hy0 := (Finset.mem_filter.1 hy).2
        exact ⟨flip y, by simp [A1, flip, hy0], hinv y⟩
      · intro x _; exact (hval x).symm
    rw [← hunion, Finset.sum_union hdisj, hbij]
    have hdouble : ∀ z : ZMod 2, z + z = 0 := by decide
    exact hdouble _

theorem rmDual_eq_bot {m r : ℕ} (hr : m ≤ r) : rmDual m r = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  funext x
  have hmem : Pi.single x (1 : ZMod 2) ∈ rmCode m r := by
    rw [rmCode_eq_top_of_le hr]
    trivial
  have hdot := hf (Pi.single x 1) hmem
  simpa [dotProdFun, Pi.single_apply] using hdot

/-- **Duality of binary Reed–Muller codes**: for $r < m$,
$\mathrm{RM}(r, m)^\perp = \mathrm{RM}(m - r - 1, m)$. -/
theorem rmDual_eq_rmCode {m r : ℕ} (hr : r < m) :
    rmDual m r = rmCode m (m - r - 1) := by
  classical
  have hle : rmCode m (m - r - 1) ≤ rmDual m r := by
    intro f hf g hg
    induction hf using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨S, hS, rfl⟩
      induction hg using Submodule.span_induction with
      | mem v hv =>
        rcases hv with ⟨T, hT, rfl⟩
        change ∑ x, (rmMonom m S * rmMonom m T) x = 0
        rw [rmMonom_mul, sum_rmMonom_eq]
        have hne : S ∪ T ≠ Finset.univ := by
          intro heq
          have hcard : (S ∪ T).card = m := by rw [heq]; simp
          have hS' : S.card ≤ m - r - 1 := hS
          have hT' : T.card ≤ r := hT
          have hbound := Finset.card_union_le S T
          omega
        exact ite_eq_right hne
      | zero => simp [dotProdFun]
      | add x y _ _ ihx ihy => rw [dotProdFun_add_right, ihx, ihy, add_zero]
      | smul c x _ ihx => rw [dotProdFun_smul_right, ihx, mul_zero]
    | zero => simp [dotProdFun]
    | add x y _ _ ihx ihy => rw [dotProdFun_add_left, ihx, ihy, add_zero]
    | smul c x _ ihx => rw [dotProdFun_smul_left, ihx, mul_zero]
  -- Compare dimensions via the surjective pairing `(Fin m → ZMod 2) → ZMod 2 → Dual(rmCode m r)`.
  let Φ : ((Fin m → ZMod 2) → ZMod 2) →ₗ[ZMod 2] (rmCode m r →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun f =>
        { toFun := fun g => dotProdFun f g.1
          map_add' := fun g₁ g₂ => dotProdFun_add_right f g₁.1 g₂.1
          map_smul' := fun c g => by simpa using dotProdFun_smul_right c f g.1 }
      map_add' := fun f₁ f₂ => by ext g; exact dotProdFun_add_left f₁ f₂ g.1
      map_smul' := fun c f => by ext g; simpa using dotProdFun_smul_left c f g.1 }
  have hker : LinearMap.ker Φ = rmDual m r := by
    ext f
    simp [Φ, rmDual, LinearMap.ext_iff]
  have hcard_compl : (subsetsLE m (m - r - 1)).card + (subsetsLE m r).card = 2 ^ m := by
    have hbij : (subsetsLE m (m - r - 1)).card =
        (Finset.univ.filter fun S : Finset (Fin m) => ¬ S.card ≤ r).card := by
      refine Finset.card_bij (fun S _ => Sᶜ) ?_ ?_ ?_
      · intro S hS
        rw [mem_subsetsLE] at hS
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [Finset.card_compl, Fintype.card_fin]
        omega
      · intro S₁ _ S₂ _ h
        exact compl_injective h
      · intro T hT
        rw [Finset.mem_filter] at hT
        refine ⟨Tᶜ, ?_, compl_compl T⟩
        rw [mem_subsetsLE, Finset.card_compl, Fintype.card_fin]
        omega
    rw [hbij, subsetsLE_eq_filter, add_comm, Finset.card_filter_add_card_filter_not]
    simp
  have hfin_dual : Module.finrank (ZMod 2) (rmDual m r) ≤ (subsetsLE m (m - r - 1)).card := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ
    rw [hker] at hrn
    have hdom : Module.finrank (ZMod 2) ((Fin m → ZMod 2) → ZMod 2) = 2 ^ m := by
      rw [Module.finrank_pi, Fintype.card_pi]; simp [ZMod.card]
    have hlin : Module.finrank (ZMod 2) (rmCode m r →ₗ[ZMod 2] ZMod 2) =
        (subsetsLE m r).card := by
      let b := Module.finBasis (ZMod 2) (rmCode m r)
      have heq := (b.constr (ZMod 2) (M' := ZMod 2)).finrank_eq
      rw [← heq, Module.finrank_pi, Fintype.card_fin, finrank_rmCode]
    -- Show Φ is surjective so rank equals `finrank (rmCode m r)`.
    have hsurj : Function.Surjective Φ := by
      intro L
      obtain ⟨Lext, hLext⟩ := (rmCode m r).subtype.exists_leftInverse_of_injective
        (Submodule.ker_subtype _)
      let Lfull : ((Fin m → ZMod 2) → ZMod 2) →ₗ[ZMod 2] ZMod 2 := L.comp Lext
      refine ⟨fun x => Lfull (Pi.single x 1), ?_⟩
      ext ⟨g, hg⟩
      have hg_sum : g = ∑ x : Fin m → ZMod 2, g x • Pi.single x (1 : ZMod 2) := by
        ext y; simp [Pi.single_apply]
      have h1 : Lfull g = ∑ x, g x * Lfull (Pi.single x 1) := by
        conv_lhs => rw [hg_sum]
        simp [map_sum, map_smul, smul_eq_mul]
      have h2 : Lfull g = L ⟨g, hg⟩ := by
        have hcomp := LinearMap.congr_fun hLext ⟨g, hg⟩
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at hcomp
        change L (Lext ((rmCode m r).subtype ⟨g, hg⟩)) = L ⟨g, hg⟩
        rw [hcomp]
      rw [← h2, h1]
      exact Finset.sum_congr rfl fun x _ => mul_comm _ _
    have hrange_top : LinearMap.range Φ = ⊤ := LinearMap.range_eq_top.2 hsurj
    rw [hrange_top, finrank_top, hlin, hdom] at hrn
    omega
  exact (Submodule.eq_of_le_of_finrank_le hle (by rw [finrank_rmCode]; exact hfin_dual)).symm

/-- Hamming weight of a function $f : \mathbb{F}_2^m \to \mathbb{F}_2$. -/
@[expose] def hammingWeight {m : ℕ} (f : (Fin m → ZMod 2) → ZMod 2) : ℕ :=
  (Finset.univ.filter fun x => f x ≠ 0).card

theorem hammingWeight_eq_card_filter {m : ℕ} (f : (Fin m → ZMod 2) → ZMod 2) :
    hammingWeight f = (Finset.univ.filter fun x => f x ≠ 0).card :=
  rfl

theorem hammingWeight_eq_zero_iff {m : ℕ} {f : (Fin m → ZMod 2) → ZMod 2} :
    hammingWeight f = 0 ↔ f = 0 := by
  simp only [hammingWeight, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    true_implies, not_not]
  exact ⟨fun h => funext h, fun h x => congrFun h x⟩

theorem hammingWeight_add_le {m : ℕ} (f g : (Fin m → ZMod 2) → ZMod 2) :
    hammingWeight (f + g) ≤ hammingWeight f + hammingWeight g := by
  classical
  calc hammingWeight (f + g)
      ≤ ((Finset.univ.filter fun x => f x ≠ 0) ∪
          (Finset.univ.filter fun x => g x ≠ 0)).card := by
        refine Finset.card_le_card fun x hx => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Finset.mem_union]
          at hx ⊢
        by_contra h
        push Not at h
        rw [h.1, h.2, add_zero] at hx
        exact hx rfl
    _ ≤ hammingWeight f + hammingWeight g := Finset.card_union_le _ _

theorem hammingWeight_add_self {m : ℕ} (f : (Fin m → ZMod 2) → ZMod 2) :
    f + f = 0 := by
  funext x
  have h : ∀ z : ZMod 2, z + z = 0 := by decide
  exact h (f x)

/-- Restriction of a function on $\mathbb{F}_2^{m+1}$ to the hyperplane $x_0 = b$. -/
private def sliceFun {m : ℕ} (f : (Fin (m + 1) → ZMod 2) → ZMod 2) (b : ZMod 2) :
    (Fin m → ZMod 2) → ZMod 2 :=
  fun x => f (Fin.cons b x)

private theorem sliceFun_mem_rmCode {m r : ℕ} {f : (Fin (m + 1) → ZMod 2) → ZMod 2}
    (hf : f ∈ rmCode (m + 1) r) (b : ZMod 2) :
    sliceFun f b ∈ rmCode m r := by
  induction hf using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨S, hS, rfl⟩
    by_cases h0 : (0 : Fin (m + 1)) ∈ S
    · let S' : Finset (Fin m) := (S.erase 0).preimage Fin.succ (Fin.succ_injective m).injOn
      have hcard : S'.card ≤ r := by
        have hS' : S.card ≤ r := hS
        have h1 : S'.card ≤ (S.erase 0).card := by
          rw [← Finset.card_image_of_injective S' (Fin.succ_injective m)]
          exact Finset.card_le_card fun i hi => by
            rcases Finset.mem_image.1 hi with ⟨j, hj, rfl⟩
            exact Finset.mem_preimage.1 hj
        have h2 : (S.erase 0).card < S.card := Finset.card_erase_lt_of_mem h0
        omega
      have heq : sliceFun (rmMonom (m + 1) S) b = b • rmMonom m S' := by
        funext x
        simp only [sliceFun, rmMonom, Pi.smul_apply, smul_eq_mul]
        rw [← Finset.mul_prod_erase S _ h0, Fin.cons_zero]
        congr 1
        refine Finset.prod_bij (fun i hi => i.pred (Finset.mem_erase.1 hi).1) ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_preimage]
          simpa [Fin.succ_pred] using hi
        · intro i hi j hj h
          have hi0 : i ≠ 0 := (Finset.mem_erase.1 hi).1
          have hj0 : j ≠ 0 := (Finset.mem_erase.1 hj).1
          have := congrArg Fin.succ h
          simpa [Fin.succ_pred i hi0, Fin.succ_pred j hj0] using this
        · intro j hj
          exact ⟨j.succ, Finset.mem_preimage.1 hj, Fin.pred_succ j⟩
        · intro i hi
          have hi0 : i ≠ 0 := (Finset.mem_erase.1 hi).1
          conv_lhs => rw [← Fin.succ_pred i hi0]
          rfl
      rw [heq]
      exact Submodule.smul_mem _ _ (rmMonom_mem_rmCode hcard)
    · let S' : Finset (Fin m) := S.preimage Fin.succ (Fin.succ_injective m).injOn
      have hcard : S'.card ≤ r := by
        have hS' : S.card ≤ r := hS
        have h1 : S'.card ≤ S.card := by
          rw [← Finset.card_image_of_injective S' (Fin.succ_injective m)]
          exact Finset.card_le_card fun i hi => by
            rcases Finset.mem_image.1 hi with ⟨j, hj, rfl⟩
            exact Finset.mem_preimage.1 hj
        exact h1.trans hS'
      have heq : sliceFun (rmMonom (m + 1) S) b = rmMonom m S' := by
        funext x
        simp only [sliceFun, rmMonom]
        refine Finset.prod_bij (fun i hi => i.pred (fun h => h0 (h ▸ hi))) ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_preimage]
          simpa [Fin.succ_pred] using hi
        · intro i hi j hj h
          have hi0 : i ≠ 0 := fun h => h0 (h ▸ hi)
          have hj0 : j ≠ 0 := fun h => h0 (h ▸ hj)
          have := congrArg Fin.succ h
          simpa [Fin.succ_pred i hi0, Fin.succ_pred j hj0] using this
        · intro j hj
          exact ⟨j.succ, Finset.mem_preimage.1 hj, Fin.pred_succ j⟩
        · intro i hi
          have hi0 : i ≠ 0 := fun h => h0 (h ▸ hi)
          conv_lhs => rw [← Fin.succ_pred i hi0]
          rfl
      rw [heq]
      exact rmMonom_mem_rmCode hcard
  | zero => exact Submodule.zero_mem _
  | add x y _ _ ihx ihy => exact Submodule.add_mem _ ihx ihy
  | smul c x _ ihx => exact Submodule.smul_mem _ _ ihx

private theorem sliceFun_diff_mem_rmCode {m r : ℕ} {f : (Fin (m + 1) → ZMod 2) → ZMod 2}
    (hf : f ∈ rmCode (m + 1) r) :
    (r = 0 → sliceFun f 0 + sliceFun f 1 = 0) ∧
    (0 < r → sliceFun f 0 + sliceFun f 1 ∈ rmCode m (r - 1)) := by
  have hdiff : ∀ u ∈ rmCode (m + 1) r,
      (r = 0 → sliceFun u 0 + sliceFun u 1 = 0) ∧
      (0 < r → sliceFun u 0 + sliceFun u 1 ∈ rmCode m (r - 1)) := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem v hv =>
      rcases hv with ⟨S, hS, rfl⟩
      by_cases h0 : (0 : Fin (m + 1)) ∈ S
      · have hpos : 1 ≤ S.card := Finset.card_pos.2 ⟨0, h0⟩
        have hS' : S.card ≤ r := hS
        refine ⟨fun hr0 => by omega, fun _ => ?_⟩
        let S' : Finset (Fin m) := (S.erase 0).preimage Fin.succ (Fin.succ_injective m).injOn
        have hcard : S'.card ≤ r - 1 := by
          have h1 : S'.card ≤ (S.erase 0).card := by
            rw [← Finset.card_image_of_injective S' (Fin.succ_injective m)]
            exact Finset.card_le_card fun i hi => by
              rcases Finset.mem_image.1 hi with ⟨j, hj, rfl⟩
              exact Finset.mem_preimage.1 hj
          have h2 : (S.erase 0).card = S.card - 1 := Finset.card_erase_of_mem h0
          omega
        have heq0 : sliceFun (rmMonom (m + 1) S) 0 = 0 := by
          funext x
          exact Finset.prod_eq_zero h0 (by simp)
        have heq1 : sliceFun (rmMonom (m + 1) S) 1 = rmMonom m S' := by
          funext x
          simp only [sliceFun, rmMonom]
          rw [← Finset.mul_prod_erase S _ h0, Fin.cons_zero, one_mul]
          refine Finset.prod_bij (fun i hi => i.pred (Finset.mem_erase.1 hi).1) ?_ ?_ ?_ ?_
          · intro i hi
            rw [Finset.mem_preimage]
            simpa [Fin.succ_pred] using hi
          · intro i hi j hj h
            have := congrArg Fin.succ h
            simpa [Fin.succ_pred i (Finset.mem_erase.1 hi).1,
              Fin.succ_pred j (Finset.mem_erase.1 hj).1] using this
          · intro j hj
            exact ⟨j.succ, Finset.mem_preimage.1 hj, Fin.pred_succ j⟩
          · intro i hi
            conv_lhs => rw [← Fin.succ_pred i (Finset.mem_erase.1 hi).1]
            rfl
        rw [heq0, zero_add, heq1]
        exact rmMonom_mem_rmCode hcard
      · have heq : sliceFun (rmMonom (m + 1) S) 0 = sliceFun (rmMonom (m + 1) S) 1 := by
          funext x
          refine Finset.prod_congr rfl fun i hi => ?_
          have hi0 : i ≠ 0 := fun h => h0 (h ▸ hi)
          conv_lhs => rw [← Fin.succ_pred i hi0]
          conv_rhs => rw [← Fin.succ_pred i hi0]
          rfl
        have hsum0 : sliceFun (rmMonom (m + 1) S) 0 + sliceFun (rmMonom (m + 1) S) 1 = 0 := by
          rw [heq, hammingWeight_add_self]
        exact ⟨fun _ => hsum0, fun _ => by rw [hsum0]; exact Submodule.zero_mem _⟩
    | zero =>
      exact ⟨fun _ => by funext z; simp [sliceFun], fun _ => by
        have hz : sliceFun (0 : (Fin (m + 1) → ZMod 2) → ZMod 2) 0 +
            sliceFun (0 : (Fin (m + 1) → ZMod 2) → ZMod 2) 1 = 0 := by
          funext z; simp [sliceFun]
        rw [hz]
        exact Submodule.zero_mem _⟩
    | add x y _ _ ihx ihy =>
      have hlin : sliceFun (x + y) 0 + sliceFun (x + y) 1 =
          (sliceFun x 0 + sliceFun x 1) + (sliceFun y 0 + sliceFun y 1) := by
        funext z; simp [sliceFun]; ring
      exact ⟨fun hr => by rw [hlin, ihx.1 hr, ihy.1 hr, add_zero],
        fun hr => by rw [hlin]; exact Submodule.add_mem _ (ihx.2 hr) (ihy.2 hr)⟩
    | smul c x _ ihx =>
      have hlin : sliceFun (c • x) 0 + sliceFun (c • x) 1 =
          c • (sliceFun x 0 + sliceFun x 1) := by
        funext z; simp [sliceFun, mul_add]
      exact ⟨fun hr => by rw [hlin, ihx.1 hr, smul_zero],
        fun hr => by rw [hlin]; exact Submodule.smul_mem _ _ (ihx.2 hr)⟩
  exact hdiff f hf

private theorem hammingWeight_split {m : ℕ} (f : (Fin (m + 1) → ZMod 2) → ZMod 2) :
    hammingWeight f = hammingWeight (sliceFun f 0) + hammingWeight (sliceFun f 1) := by
  classical
  let A0 : Finset (Fin (m + 1) → ZMod 2) :=
    Finset.univ.filter fun x => f x ≠ 0 ∧ x 0 = 0
  let A1 : Finset (Fin (m + 1) → ZMod 2) :=
    Finset.univ.filter fun x => f x ≠ 0 ∧ x 0 = 1
  have hdisj : Disjoint A0 A1 := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    have h0 := (Finset.mem_filter.1 hx0).2.2
    have h1 := (Finset.mem_filter.1 hx1).2.2
    rw [h0] at h1
    exact absurd h1 (by decide)
  have hunion : A0 ∪ A1 = Finset.univ.filter fun x => f x ≠ 0 := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A0, A1]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases isBoolVec_zmod2 x 0 with hx | hx
      · exact Or.inl ⟨h, hx⟩
      · exact Or.inr ⟨h, hx⟩
  have hcard : ∀ b : ZMod 2,
      (Finset.univ.filter fun x : Fin (m + 1) → ZMod 2 => f x ≠ 0 ∧ x 0 = b).card =
      hammingWeight (sliceFun f b) := by
    intro b
    refine Finset.card_bij (fun x _ => Fin.tail x) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hfx, hx0⟩ := (Finset.mem_filter.1 hx).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change f (Fin.cons b (Fin.tail x)) ≠ 0
      rwa [← hx0, Fin.cons_self_tail]
    · intro x hx y hy htail
      have hx0 := (Finset.mem_filter.1 hx).2.2
      have hy0 := (Finset.mem_filter.1 hy).2.2
      funext i
      refine Fin.cases (by rw [hx0, hy0]) (fun j => congrFun htail j) i
    · intro y hy
      refine ⟨Fin.cons b y, ?_, by simp⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (Finset.mem_filter.1 hy).2, by simp⟩
  rw [hammingWeight, ← hunion, Finset.card_union_of_disjoint hdisj]
  exact congrArg₂ (· + ·) (hcard 0) (hcard 1)

/-- **Minimum Hamming distance of binary Reed–Muller codes**: every nonzero $f \in
\mathrm{RM}(r, m)$ with $r \le m$ has Hamming weight at least $2^{m - r}$. -/
theorem two_pow_sub_le_hammingWeight_of_mem_rmCode :
    ∀ {m r : ℕ} {f : (Fin m → ZMod 2) → ZMod 2},
      f ∈ rmCode m r → f ≠ 0 → r ≤ m → 2 ^ (m - r) ≤ hammingWeight f
  | 0, r, f, _, hf0, _ => by
    have hpos : 0 < hammingWeight f := Nat.pos_of_ne_zero (mt hammingWeight_eq_zero_iff.1 hf0)
    have hsub : 0 - r = 0 := Nat.zero_sub r
    rw [hsub, pow_zero]
    omega
  | m + 1, r, f, hf, hf0, hrm => by
    rw [hammingWeight_split f]
    have h0 := sliceFun_mem_rmCode hf 0
    have hdiff := sliceFun_diff_mem_rmCode hf
    by_cases hsum : sliceFun f 0 + sliceFun f 1 = 0
    · have heq : sliceFun f 0 = sliceFun f 1 := by
        have := congrArg (· + sliceFun f 1) hsum
        simpa [add_assoc, hammingWeight_add_self] using this
      have hf0' : sliceFun f 0 ≠ 0 := by
        intro hz
        apply hf0
        funext x
        have hx := isBoolVec_zmod2 x 0
        have hcons : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
        rw [hcons]
        rcases hx with h | h
        · rw [h]; exact congrFun hz (Fin.tail x)
        · have h1 : sliceFun f 1 (Fin.tail x) = 0 := by rw [← heq]; exact congrFun hz (Fin.tail x)
          rw [h]; exact h1
      by_cases hrm' : r ≤ m
      · have ih := two_pow_sub_le_hammingWeight_of_mem_rmCode h0 hf0' hrm'
        rw [← heq]
        have hexp : m + 1 - r = (m - r) + 1 := by omega
        rw [hexp, pow_succ]
        omega
      · have hreq : r = m + 1 := by omega
        have hpos : 1 ≤ hammingWeight (sliceFun f 0) :=
          Nat.pos_of_ne_zero (mt hammingWeight_eq_zero_iff.1 hf0')
        rw [hreq, Nat.sub_self, pow_zero]
        omega
    · have hrpos : 0 < r := by
        by_contra hr0
        exact hsum (hdiff.1 (by omega))
      have ih := two_pow_sub_le_hammingWeight_of_mem_rmCode (hdiff.2 hrpos) hsum (by omega)
      have htri : hammingWeight (sliceFun f 0 + sliceFun f 1) ≤
          hammingWeight (sliceFun f 0) + hammingWeight (sliceFun f 1) :=
        hammingWeight_add_le _ _
      have hexp : m - (r - 1) = m + 1 - r := by omega
      rw [hexp] at ih
      exact ih.trans htri

/-- Every nonzero codeword in $\mathrm{RM}(r, m)^\perp$ has Hamming weight at least
$2^{r + 1}$. -/
theorem two_pow_succ_le_hammingWeight_of_mem_rmDual {m r : ℕ}
    {f : (Fin m → ZMod 2) → ZMod 2} (hf : f ∈ rmDual m r) (hf0 : f ≠ 0) :
    2 ^ (r + 1) ≤ hammingWeight f := by
  by_cases hrm : r < m
  · rw [rmDual_eq_rmCode hrm] at hf
    have h := two_pow_sub_le_hammingWeight_of_mem_rmCode hf hf0 (by omega)
    have hexp : m - (m - r - 1) = r + 1 := by omega
    rwa [hexp] at h
  · rw [rmDual_eq_bot (by omega)] at hf
    exact False.elim (hf0 (by simpa using hf))

/-! ### 3. Monomial assignments as sums of points (Lemma 3.2) and Point Isolator (Lemma 3.3) -/

/-- **Lemma 3.2 (Monomial assignments as sums of points)**: every linear functional
$\sigma : \mathrm{RM}(d, m) \to \mathbb{F}_2$ is represented by a subset
$\beta \subseteq \mathbb{F}_2^m$ via $\sigma(q) = \sum_{a \in \beta} q(a)$. -/
theorem exists_finset_repr_linear_functional {m d : ℕ}
    (σ : rmCode m d →ₗ[ZMod 2] ZMod 2) :
    ∃ β : Finset (Fin m → ZMod 2), ∀ q (hq : q ∈ rmCode m d),
      σ ⟨q, hq⟩ = ∑ a ∈ β, q a := by
  classical
  obtain ⟨Lext, hLext⟩ := (rmCode m d).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  let Lfull : ((Fin m → ZMod 2) → ZMod 2) →ₗ[ZMod 2] ZMod 2 := σ.comp Lext
  let β : Finset (Fin m → ZMod 2) := Finset.univ.filter fun a => Lfull (Pi.single a 1) = 1
  refine ⟨β, fun q hq => ?_⟩
  have hq_sum : q = ∑ a : Fin m → ZMod 2, q a • Pi.single a (1 : ZMod 2) := by
    ext y; simp [Pi.single_apply]
  have h1 : Lfull q = ∑ a, q a * Lfull (Pi.single a 1) := by
    conv_lhs => rw [hq_sum]
    simp [map_sum, map_smul, smul_eq_mul]
  have h2 : Lfull q = σ ⟨q, hq⟩ := by
    have hcomp := LinearMap.congr_fun hLext ⟨q, hq⟩
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hcomp
    change σ (Lext ((rmCode m d).subtype ⟨q, hq⟩)) = σ ⟨q, hq⟩
    rw [hcomp]
  rw [← h2, h1, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hval : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hval (Lfull (Pi.single a 1)) with h0 | h1'
  · simp [h0]
  · simp [h1']

/-- Predicate that `β` is a minimum-cardinality subset of $\mathbb{F}_2^m$ representing a linear
functional `σ` on $\mathrm{RM}(d, m)$. -/
@[expose] def IsMinRepr {m d : ℕ} (σ : rmCode m d →ₗ[ZMod 2] ZMod 2)
    (β : Finset (Fin m → ZMod 2)) : Prop :=
  (∀ q (hq : q ∈ rmCode m d), σ ⟨q, hq⟩ = ∑ a ∈ β, q a) ∧
  ∀ β' : Finset (Fin m → ZMod 2),
    (∀ q (hq : q ∈ rmCode m d), σ ⟨q, hq⟩ = ∑ a ∈ β', q a) → β.card ≤ β'.card

theorem exists_min_finset_repr {m d : ℕ} (σ : rmCode m d →ₗ[ZMod 2] ZMod 2) :
    ∃ β : Finset (Fin m → ZMod 2), IsMinRepr σ β := by
  classical
  let S : Finset (Finset (Fin m → ZMod 2)) :=
    Finset.univ.filter fun β => ∀ q (hq : q ∈ rmCode m d), σ ⟨q, hq⟩ = ∑ a ∈ β, q a
  obtain ⟨β₀, hβ₀⟩ := exists_finset_repr_linear_functional σ
  have hne : S.Nonempty := ⟨β₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hβ₀⟩⟩
  obtain ⟨β, hβmem, hβmin⟩ := Finset.exists_min_image S Finset.card hne
  exact ⟨β, (Finset.mem_filter.1 hβmem).2,
    fun β' hβ' => hβmin β' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hβ'⟩)⟩

/-- Any subset `β` representing `σ` with `σ(1) = 1` has odd (hence positive) cardinality. -/
theorem odd_card_of_repr_one {m d : ℕ} {σ : rmCode m d →ₗ[ZMod 2] ZMod 2}
    {β : Finset (Fin m → ZMod 2)} (h1 : σ ⟨1, one_mem_rmCode m d⟩ = 1)
    (hrepr : ∀ q (hq : q ∈ rmCode m d), σ ⟨q, hq⟩ = ∑ a ∈ β, q a) :
    Odd β.card := by
  have h := hrepr 1 (one_mem_rmCode m d)
  rw [h1] at h
  simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have hne0 : (β.card : ZMod 2) ≠ 0 := by rw [← h]; decide
  rw [Ne, ZMod.natCast_eq_zero_iff] at hne0
  exact Nat.odd_iff.2 (by omega)

/-- **Lemma 3.3 (Point isolator)**: if $T \subseteq \mathbb{F}_2^m$ has $|T| < 2^\rho$ and
$a \in T$, then there exists $q \in \mathrm{RM}(\rho, m)$ with $q(a) = 1$ and $q(b) = 0$
for all $b \in T \setminus \{a\}$. -/
theorem exists_point_isolator {m ρ : ℕ} {T : Finset (Fin m → ZMod 2)}
    (hT : T.card < 2 ^ ρ) {a : Fin m → ZMod 2} (ha : a ∈ T) :
    ∃ q ∈ rmCode m ρ, q a = 1 ∧ ∀ b ∈ T, b ≠ a → q b = 0 := by
  classical
  let E : rmCode m ρ →ₗ[ZMod 2] (T → ZMod 2) :=
    { toFun := fun q x => q.1 x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- Show E is surjective by showing the orthogonal complement of `range E` is trivial.
  have hsurj : Function.Surjective E := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    have hlt : Module.finrank (ZMod 2) (LinearMap.range E) <
        Module.finrank (ZMod 2) (T → ZMod 2) :=
      Submodule.finrank_lt hne
    let Q := (T → ZMod 2) ⧸ LinearMap.range E
    have hQpos : 0 < Module.finrank (ZMod 2) Q := by
      have hrn := Submodule.finrank_quotient_add_finrank (LinearMap.range E)
      dsimp only [Q]
      omega
    have hQnt : Nontrivial Q := Module.nontrivial_of_finrank_pos hQpos
    obtain ⟨v, hv⟩ := exists_ne (0 : Q)
    let eQ : Q ≃ₗ[ZMod 2] (Fin (Module.finrank (ZMod 2) Q) → ZMod 2) :=
      (Module.finBasis (ZMod 2) Q).equivFun
    have heQv : eQ v ≠ 0 := fun h => hv (eQ.injective (by simpa using h))
    have hex_i : ∃ i, eQ v i ≠ 0 := by
      by_contra hall; push Not at hall; exact heQv (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex_i
    let φ : Q →ₗ[ZMod 2] ZMod 2 := (LinearMap.proj i₀).comp eQ.toLinearMap
    have hφ : φ v ≠ 0 := hi₀
    let ψ : (T → ZMod 2) →ₗ[ZMod 2] ZMod 2 := φ.comp (LinearMap.range E).mkQ
    have hψ_ne : ψ ≠ 0 := by
      intro h0
      obtain ⟨w, hw⟩ := Submodule.mkQ_surjective _ v
      have h0w := LinearMap.congr_fun h0 w
      simp only [ψ, LinearMap.comp_apply, LinearMap.zero_apply, hw] at h0w
      exact hφ h0w
    let g : (Fin m → ZMod 2) → ZMod 2 :=
      fun x => if hx : x ∈ T then ψ (Pi.single ⟨x, hx⟩ 1) else 0
    have hg_ne : g ≠ 0 := by
      intro hg0
      apply hψ_ne
      apply LinearMap.ext
      intro u
      have hu : u = ∑ x : T, u x • Pi.single x (1 : ZMod 2) := by
        ext y; simp [Pi.single_apply]
      rw [hu, map_sum]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [map_smul, smul_eq_mul]
      have hx0 := congrFun hg0 x.1
      simp only [g, dite_eq_left x.2, Pi.zero_apply] at hx0
      simp [hx0]
    have hg_dual : g ∈ rmDual m ρ := by
      intro q hq
      have hsum : dotProdFun g q = ∑ x : T, q x.1 * ψ (Pi.single x 1) := by
        rw [dotProdFun, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ T)]
        have hzero : ∑ x ∈ Finset.univ.filter (fun x => x ∉ T), g x * q x = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          have hnot : x ∉ T := (Finset.mem_filter.1 hx).2
          simp [g, dite_eq_right hnot]
        rw [hzero, add_zero]
        refine Finset.sum_bij (fun x hx => ⟨x, (Finset.mem_filter.1 hx).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro y _; exact ⟨y.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, y.2⟩, rfl⟩
        · intro x hx
          have hxT : x ∈ T := (Finset.mem_filter.1 hx).2
          simp [g, dite_eq_left hxT, mul_comm]
      rw [hsum]
      have hEq : E ⟨q, hq⟩ = ∑ x : T, q x.1 • Pi.single x (1 : ZMod 2) := by
        ext y; simp [E, Pi.single_apply]
      have hψE : ψ (E ⟨q, hq⟩) = 0 := by
        have hmem : E ⟨q, hq⟩ ∈ LinearMap.range E := ⟨⟨q, hq⟩, rfl⟩
        have hq0 : (LinearMap.range E).mkQ (E ⟨q, hq⟩) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).2 hmem
        simp [ψ, hq0]
      rw [hEq, map_sum] at hψE
      simpa [map_smul, smul_eq_mul] using hψE
    have hwt_le : hammingWeight g ≤ T.card := by
      refine Finset.card_le_card fun x hx => ?_
      by_contra hnot
      have hgx := (Finset.mem_filter.1 hx).2
      simp [g, dite_eq_right hnot] at hgx
    have hwt_ge : 2 ^ (ρ + 1) ≤ hammingWeight g :=
      two_pow_succ_le_hammingWeight_of_mem_rmDual hg_dual hg_ne
    have hpow : 2 ^ ρ ≤ 2 ^ (ρ + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ ρ)
    omega
  obtain ⟨⟨q, hq⟩, hEq⟩ := hsurj (Pi.single ⟨a, ha⟩ 1)
  refine ⟨q, hq, ?_, fun b hb hba => ?_⟩
  · have := congrFun hEq ⟨a, ha⟩
    simpa [E] using this
  · have := congrFun hEq ⟨b, hb⟩
    have hne : (⟨b, hb⟩ : T) ≠ ⟨a, ha⟩ := fun h => hba (congrArg Subtype.val h)
    simpa [E, Pi.single_apply, hne] using this

/-! ### 4. Pullback, mod-2 pushforward, and set indicators -/

/-- Pullback of a Boolean function along a linear map $\pi : \mathbb{F}_2^m \to \mathbb{F}_2^{m'}$.
-/
@[expose] def pullbackFun {m m' : ℕ}
    (π : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m' → ZMod 2))
    (g : (Fin m' → ZMod 2) → ZMod 2) : (Fin m → ZMod 2) → ZMod 2 :=
  fun x => g (π x)

theorem pullbackFun_apply {m m' : ℕ}
    (π : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m' → ZMod 2))
    (g : (Fin m' → ZMod 2) → ZMod 2) (x : Fin m → ZMod 2) :
    pullbackFun π g x = g (π x) :=
  rfl

/-- Mod-2 pushforward of a function $f : \mathbb{F}_2^m \to \mathbb{F}_2$ along a linear map
$\pi : \mathbb{F}_2^m \to \mathbb{F}_2^{m'}$: $(\pi_* f)(y) = \sum_{\pi(x) = y} f(x)$. -/
@[expose] def pushforwardFun {m m' : ℕ}
    (π : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m' → ZMod 2))
    (f : (Fin m → ZMod 2) → ZMod 2) : (Fin m' → ZMod 2) → ZMod 2 :=
  fun y => ∑ x ∈ Finset.univ.filter (fun x => π x = y), f x

theorem pushforwardFun_apply {m m' : ℕ}
    (π : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m' → ZMod 2))
    (f : (Fin m → ZMod 2) → ZMod 2) (y : Fin m' → ZMod 2) :
    pushforwardFun π f y = ∑ x ∈ Finset.univ.filter (fun x => π x = y), f x :=
  rfl

/-- Pullback along a linear map preserves Reed–Muller degree. -/
theorem pullbackFun_mem_rmCode {m m' d : ℕ}
    (π : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m' → ZMod 2))
    {g : (Fin m' → ZMod 2) → ZMod 2} (hg : g ∈ rmCode m' d) :
    pullbackFun π g ∈ rmCode m d := by
  have hcoord : ∀ j : Fin m', (fun x : Fin m → ZMod 2 => π x j) ∈ rmCode m 1 := by
    intro j
    have hlin : (fun x : Fin m → ZMod 2 => π x j) =
        ∑ i : Fin m, (π (Pi.single i 1) j) • rmMonom m {i} := by
      funext x
      have hx : x = ∑ i : Fin m, x i • Pi.single i (1 : ZMod 2) := by
        ext k; simp [Pi.single_apply]
      conv_lhs => rw [hx]
      simp [map_sum, map_smul, Finset.sum_apply, rmMonom, mul_comm]
    rw [hlin]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (rmMonom_mem_rmCode (by simp))
  induction hg using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨S, hS, rfl⟩
    have hprod : ∀ T : Finset (Fin m'), pullbackFun π (rmMonom m' T) ∈ rmCode m T.card := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        have h1 : pullbackFun π (rmMonom m' ∅) = (1 : (Fin m → ZMod 2) → ZMod 2) := by
          funext x; simp [pullbackFun, rmMonom]
        rw [h1]
        exact one_mem_rmCode m 0
      | insert j s hj ih =>
        rw [Finset.card_insert_of_notMem hj]
        have heq : pullbackFun π (rmMonom m' (insert j s)) =
            (fun x => π x j) * pullbackFun π (rmMonom m' s) := by
          funext x; simp [pullbackFun, rmMonom, Finset.prod_insert hj]
        rw [heq, add_comm]
        exact mul_mem_rmCode (hcoord j) ih
    exact rmCode_mono hS (hprod S)
  | zero => exact Submodule.zero_mem _
  | add x y _ _ ihx ihy => exact Submodule.add_mem _ ihx ihy
  | smul c x _ ihx => exact Submodule.smul_mem _ _ ihx

/-- Adjointness of pushforward and pullback under `dotProdFun`. -/
theorem dotProdFun_pushforward {m m' : ℕ}
    (π : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m' → ZMod 2))
    (f : (Fin m → ZMod 2) → ZMod 2) (g : (Fin m' → ZMod 2) → ZMod 2) :
    dotProdFun (pushforwardFun π f) g = dotProdFun f (pullbackFun π g) := by
  classical
  simp only [dotProdFun, pushforwardFun, pullbackFun, Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (g := π) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x hx => ?_
  rw [(Finset.mem_filter.1 hx).2]

theorem pushforwardFun_add {m m' : ℕ}
    (π : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m' → ZMod 2))
    (f₁ f₂ : (Fin m → ZMod 2) → ZMod 2) :
    pushforwardFun π (f₁ + f₂) = pushforwardFun π f₁ + pushforwardFun π f₂ := by
  funext y
  simp [pushforwardFun, Finset.sum_add_distrib]

theorem pushforwardFun_comp {m₁ m₂ m₃ : ℕ}
    (π₁ : (Fin m₁ → ZMod 2) →ₗ[ZMod 2] (Fin m₂ → ZMod 2))
    (π₂ : (Fin m₂ → ZMod 2) →ₗ[ZMod 2] (Fin m₃ → ZMod 2))
    (f : (Fin m₁ → ZMod 2) → ZMod 2) :
    pushforwardFun (π₂.comp π₁) f = pushforwardFun π₂ (pushforwardFun π₁ f) := by
  classical
  funext z
  simp only [pushforwardFun, LinearMap.comp_apply]
  rw [← Finset.sum_fiberwise_of_maps_to (g := π₁)
    (s := Finset.univ.filter fun x => π₂ (π₁ x) = z)
    (t := Finset.univ.filter fun y => π₂ y = z)
    (fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2⟩)]
  refine Finset.sum_congr rfl fun y hy => ?_
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by rw [h]; exact (Finset.mem_filter.1 hy).2, h⟩⟩

theorem pushforwardFun_mem_rmDual {m m' r : ℕ}
    (π : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m' → ZMod 2))
    {f : (Fin m → ZMod 2) → ZMod 2} (hf : f ∈ rmDual m r) :
    pushforwardFun π f ∈ rmDual m' r := by
  intro g hg
  rw [dotProdFun_pushforward]
  exact hf (pullbackFun π g) (pullbackFun_mem_rmCode π hg)

theorem hammingWeight_pushforward_le {m m' : ℕ}
    (π : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m' → ZMod 2))
    (f : (Fin m → ZMod 2) → ZMod 2) :
    hammingWeight (pushforwardFun π f) ≤ hammingWeight f := by
  classical
  calc hammingWeight (pushforwardFun π f)
      ≤ ((Finset.univ.filter fun x => f x ≠ 0).image π).card := by
        refine Finset.card_le_card fun y hy => ?_
        have hne := (Finset.mem_filter.1 hy).2
        simp only [pushforwardFun] at hne
        obtain ⟨x, hx, hfx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        exact Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hfx⟩,
          (Finset.mem_filter.1 hx).2⟩
    _ ≤ hammingWeight f := Finset.card_image_le

/-- Indicator function of a finite set `E ⊆ 𝔽₂^m`. -/
@[expose] def finsetInd {m : ℕ} (E : Finset (Fin m → ZMod 2)) : (Fin m → ZMod 2) → ZMod 2 :=
  fun x => if x ∈ E then 1 else 0

theorem finsetInd_apply {m : ℕ} (E : Finset (Fin m → ZMod 2)) (x : Fin m → ZMod 2) :
    finsetInd E x = if x ∈ E then 1 else 0 :=
  rfl

theorem hammingWeight_finsetInd {m : ℕ} (E : Finset (Fin m → ZMod 2)) :
    hammingWeight (finsetInd E) = E.card := by
  rw [hammingWeight]
  congr 1
  ext x
  simp [finsetInd]

theorem finsetInd_support {m : ℕ} (f : (Fin m → ZMod 2) → ZMod 2) :
    finsetInd (Finset.univ.filter fun x => f x ≠ 0) = f := by
  funext x
  have hval : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hval (f x) with h0 | h1
  · simp [finsetInd, h0]
  · simp [finsetInd, h1]

end Papers.arxiv_2605_11545
