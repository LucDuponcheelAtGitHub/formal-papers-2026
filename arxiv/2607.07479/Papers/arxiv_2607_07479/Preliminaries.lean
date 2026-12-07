module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianira N. Alfarano, Alessandro Neri,
   Beatrice Toesca, "Combinatorial constructions of Schubert subspace codes", arXiv:2607.07479,
   https://arxiv.org/abs/2607.07479. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GrassmannPower
public import PaperLib.InformationTheory.Coding.ConstantDimCode

import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Preliminaries on Schubert Subspace Codes and $q$-Johnson Graphs

This module formalizes Section 2 (`Preliminaries`) of Gianira N. Alfarano, Alessandro Neri, and
Beatrice Toesca, *Combinatorial constructions of Schubert subspace codes* (`arXiv:2607.07479`):

1. **Flags, Schubert varieties, and Schubert subspace codes**:
   complete flags `IsFlag`, Schubert varieties `schubertVariety`, Schubert subspace codes
   `IsSchubertCode`, the special Schubert variety `omegaSubspace` of $k$-subspaces meeting a fixed
   $u$-subspace $U$ in dimension at least $\ell$, and the explicit Schubert index description
   `omegaSubspace_eq_schubertVariety` (together with the degenerate regime
   `omegaSubspace_eq_schubertVariety_of_lt`).
2. **$(\ell, t)$-intersecting sets and extremal cardinality $m_q(n, k, u, \ell, t)$**:
   `IsLTIntersectingSet`, its equivalence `isLTIntersectingSet_iff_isMinDistCode` with Schubert
   subspace codes of minimum distance at least $2(k - t)$, the extremal cardinalities
   `maxLTIntersectingCardWith` and `maxLTIntersectingCard`, semilinear invariance and parameter
   independence, the counting upper bounds `maxLTIntersectingCardWith_le_maxCodeCard`,
   `maxLTIntersectingCard_le_maxCodeCard`, `maxLTIntersectingCardWith_le_qBinom`, and
   `maxLTIntersectingCard_le_qBinom`, and the extremal case $\ell = k, t = k - 1$.
3. **Chromatic bounds for $q$-Johnson graphs and their distance powers**:
   Brooks' theorem and equality criterion, Brooks bounds on $J_q(n, k)$ and $J_q(n, k)^s$, the
   D'haeseleer--Taranchuk (2026) bound $\chi(J_q(n, k)) \le \binom{n}{1}_q$, and the
   D'haeseleer, Pavese, Santonastaso, and Taranchuk (2026) asymptotic and fixed-$q$-growth bounds
   for $\chi(J_q(n, k)^s)$, together with concrete non-vacuity witnesses over `ZMod 2`.

## Main declarations

- `IsFlag`, `isFlag_def`, `isFlag_iff`, `IsFlag.strictMono`, `IsFlag.finrank_eq`,
  `IsFlag.exists_eq_of_finrank_eq`: complete flags and flag extension through a subspace of
  prescribed dimension.
- `schubertVariety`, `schubertVariety_def`, `mem_schubertVariety_iff`, `IsSchubertCode`,
  `isSchubertCode_def`, `isSchubertCode_iff`, `IsSchubertCode.subset`,
  `IsSchubertCode.isConstantDimCode`, `omegaSubspace`, `omegaSubspace_def`, `mem_omegaSubspace_iff`,
  `omegaSubspace_mono_ell`, `omegaSubspace_eq_schubertVariety_of_isFlag`,
  `omegaSubspace_eq_schubertVariety`, `omegaSubspace_eq_schubertVariety_of_lt`:
  Schubert varieties and $\Omega_{U, \ell}$.
- `IsLTIntersectingSet`, `isLTIntersectingSet_def`, `isLTIntersectingSet_iff`,
  `IsLTIntersectingSet.mono_t`, `IsLTIntersectingSet.anti_ell`, `IsLTIntersectingSet.subset`,
  `isLTIntersectingSet_empty`, `IsLTIntersectingSet.isConstantDimCode`,
  `IsLTIntersectingSet.map_semilinear`, `IsLTIntersectingSet.map`,
  `isLTIntersectingSet_iff_isMinDistCode`: $(\ell, t)$-intersecting sets and minimum subspace
  distance equivalence.
- `maxLTIntersectingCardWith`, `maxLTIntersectingCardWith_def`,
  `IsLTIntersectingSet.ncard_le_maxLTIntersectingCardWith`,
  `exists_isLTIntersectingSet_ncard_eq_maxLTIntersectingCardWith`,
  `maxLTIntersectingCardWith_eq_iff`,
  `maxLTIntersectingCardWith_congr_semilinear`, `maxLTIntersectingCardWith_congr`,
  `maxLTIntersectingCardWith_eq_of_finrank_eq`, `maxLTIntersectingCard`,
  `maxLTIntersectingCard_def`, `maxLTIntersectingCard_eq_maxLTIntersectingCardWith`,
  `maxLTIntersectingCard_eq_of_card_eq_of_finrank_eq`: extremal sizes $m_q(n, k, u, \ell, t)$ and
  parameter invariance.
- `maxLTIntersectingCardWith_le_maxCodeCard`, `maxLTIntersectingCard_le_maxCodeCard`,
  `maxLTIntersectingCardWith_le_qBinom`, `maxLTIntersectingCard_le_qBinom`,
  `maxLTIntersectingCardWith_eq_qBinom_of_eq_of_sub_one`,
  `maxLTIntersectingCard_eq_qBinom_of_eq_of_sub_one`: upper bounds and the $\ell = k, t = k - 1$
  optimality case.
- `brooks_chromaticNumber_le_maxDegree_add_one`,
  `brooks_chromaticNumber_eq_maxDegree_add_one_iff`,
  `chromaticNumber_grassmannGraph_le_brooks_of_finrank_eq`,
  `chromaticNumber_grassmannGraph_le_qBinom_one_of_finrank_eq`,
  `chromaticNumber_grassmannGraph_graphPower_le_degree_of_finrank_eq`,
  `chromaticNumber_grassmannGraph_graphPower_bound_asymptotic`,
  `chromaticNumber_grassmannGraph_graphPower_asymptotic_theta`: chromatic bounds on $q$-Johnson
  graphs and their distance powers.
- `maxLTIntersectingCard_zmod_two_fin_three_two_two_two_one`,
  `omegaSubspace_zmod_two_fin_four_witness`, `exists_isFlag_schubertCode_zmod_two_fin_four`,
  `maxLTIntersectingCard_zmod_two_fin_four_two_two_one_zero`: concrete binary non-vacuity and
  sharpness witnesses.

## Source correspondence

- `combinatorial_constructions_Schubert.tex` (Section 2):
  - Section 2.1 (Flags, Schubert varieties, lines 210–270): `IsFlag`, `schubertVariety`,
    `IsSchubertCode`, `omegaSubspace`, `omegaSubspace_eq_schubertVariety`,
    `omegaSubspace_eq_schubertVariety_of_lt`.
  - Definition 2.3 (lines 271–276): `IsLTIntersectingSet`, `isLTIntersectingSet_iff_isMinDistCode`,
    `maxLTIntersectingCardWith`, `maxLTIntersectingCard`.
  - Proposition 2.5 (lines 297–302) and Remark 2.7 (lines 371–373, $\ell = k, t = k - 1$):
    `maxLTIntersectingCardWith_le_maxCodeCard`, `maxLTIntersectingCard_le_maxCodeCard`,
    `maxLTIntersectingCardWith_le_qBinom`, `maxLTIntersectingCard_le_qBinom`,
    `maxLTIntersectingCardWith_eq_qBinom_of_eq_of_sub_one`,
    `maxLTIntersectingCard_eq_qBinom_of_eq_of_sub_one`.
  - Theorem 2.10 (Brooks' theorem, lines 403–409): `brooks_chromaticNumber_le_maxDegree_add_one`,
    `brooks_chromaticNumber_eq_maxDegree_add_one_iff`.
  - Corollary 2.11 (lines 411–416): `chromaticNumber_grassmannGraph_le_brooks_of_finrank_eq`.
  - Theorem 2.12 (lines 440–446): `chromaticNumber_grassmannGraph_le_qBinom_one_of_finrank_eq`.
  - Brooks power bound (lines 460–478):
    `chromaticNumber_grassmannGraph_graphPower_le_degree_of_finrank_eq`.
  - Theorem 2.13 (lines 483–493): `chromaticNumber_grassmannGraph_graphPower_bound_asymptotic`.
  - Eq. (1) (lines 497–499): `chromaticNumber_grassmannGraph_graphPower_asymptotic_theta`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_07479

open SubspaceCode

/-! ### 1. Flags and Schubert Varieties -/

section FlagsAndSchubert

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

/-- A family `Fl : Fin n → Submodule F V` is a complete flag of subspaces
$\{0\} \subset V_1 \subset \dots \subset V_n = V$ if $\dim_F(V_j) = j$ for every $1 \le j \le n$,
`Fl` is monotone, and $V_n = \top$ whenever $n > 0$. -/
def IsFlag (n : ℕ) (Fl : Fin n → Submodule F V) : Prop :=
  (∀ i : Fin n, Module.finrank F (Fl i) = i.1 + 1) ∧
    Monotone Fl ∧
    ∀ h : 0 < n, Fl ⟨n - 1, Nat.sub_lt h zero_lt_one⟩ = ⊤

/-- Definitional expansion of `IsFlag`. -/
theorem isFlag_def (n : ℕ) (Fl : Fin n → Submodule F V) :
    IsFlag n Fl ↔
      (∀ i : Fin n, Module.finrank F (Fl i) = i.1 + 1) ∧
        Monotone Fl ∧
        ∀ h : 0 < n, Fl ⟨n - 1, Nat.sub_lt h zero_lt_one⟩ = ⊤ :=
  Iff.rfl

/-- Characterization of `IsFlag`. -/
@[simp, grind =]
theorem isFlag_iff {n : ℕ} {Fl : Fin n → Submodule F V} :
    IsFlag n Fl ↔
      (∀ i : Fin n, Module.finrank F (Fl i) = i.1 + 1) ∧
        Monotone Fl ∧
        ∀ h : 0 < n, Fl ⟨n - 1, Nat.sub_lt h zero_lt_one⟩ = ⊤ :=
  Iff.rfl

/-- Every component `Fl i` of a flag has dimension `i.1 + 1`. -/
theorem IsFlag.finrank_eq {n : ℕ} {Fl : Fin n → Submodule F V} (hFl : IsFlag n Fl)
    (i : Fin n) : Module.finrank F (Fl i) = i.1 + 1 :=
  hFl.1 i

/-- Every flag `Fl` satisfying `IsFlag n Fl` is strictly monotone (`Fl i < Fl j` for `i < j`). -/
theorem IsFlag.strictMono {n : ℕ} {Fl : Fin n → Submodule F V} (hFl : IsFlag n Fl) :
    StrictMono Fl := by
  intro i j hij
  refine lt_of_le_of_ne (hFl.2.1 hij.le) fun heq ↦ ?_
  have hdim : i.1 + 1 = j.1 + 1 := by
    rw [← hFl.finrank_eq i, ← hFl.finrank_eq j, heq]
  exact hij.ne (Fin.ext (by omega))

private lemma finrank_span_prefix_eq {n : ℕ} {v : Fin n → V}
    (hv : LinearIndependent F v) {m : ℕ} (hm : m < n) :
    Module.finrank F (Submodule.span F (v '' {j : Fin n | j.1 ≤ m})) = m + 1 := by
  let emb : Fin (m + 1) → Fin n := fun j ↦ ⟨j.1, by omega⟩
  have hemb : Function.Injective emb := fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
  have himg : v '' {j : Fin n | j.1 ≤ m} = Set.range (v ∘ emb) := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range, Function.comp_apply]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j.1, Nat.lt_succ_of_le hj⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨emb j, Nat.lt_succ_iff.mp j.isLt, rfl⟩
  rw [congrArg (Submodule.span F) himg, finrank_span_eq_card (hv.comp emb hemb), Fintype.card_fin]

/-- Given a subspace `U ≤ V` of dimension `u` with `1 ≤ u ≤ n = Module.finrank F V`, there exists a
complete flag `Fl : Fin n → Submodule F V` passing through `U` at index `u - 1`. -/
theorem IsFlag.exists_eq_of_finrank_eq {n u : ℕ} (hn : Module.finrank F V = n)
    {U : Submodule F V} (hU : Module.finrank F U = u) (hu1 : 1 ≤ u) (hun : u ≤ n) :
    ∃ Fl : Fin n → Submodule F V,
      IsFlag n Fl ∧
        Fl ⟨u - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hu1 zero_lt_one) hun⟩ = U := by
  classical
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  obtain ⟨W, hUW⟩ := Submodule.exists_isCompl U
  have hsup_inf := Submodule.finrank_sup_add_finrank_inf_eq U W
  rw [hUW.sup_eq_top, hUW.inf_eq_bot, finrank_top, finrank_bot, add_zero, hn, hU] at hsup_inf
  have hW : Module.finrank F W = n - u := by omega
  let bU : Module.Basis (Fin u) F U := Module.finBasisOfFinrankEq F U hU
  let bW : Module.Basis (Fin (n - u)) F W := Module.finBasisOfFinrankEq F W hW
  let e : Fin u ⊕ Fin (n - u) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (by omega : u + (n - u) = n))
  let v : Fin n → V := Sum.elim (fun j ↦ (bU j : V)) (fun k ↦ (bW k : V)) ∘ e.symm
  have hv_inl : ∀ j : Fin u, v ⟨j.1, by omega⟩ = (bU j : V) := fun j ↦ by
    have hej : e (Sum.inl j) = ⟨j.1, by omega⟩ := Fin.ext (by simp [e])
    rw [← hej]
    simp [v]
  have hv_inr : ∀ k : Fin (n - u), v ⟨u + k.1, by omega⟩ = (bW k : V) := fun k ↦ by
    have hek : e (Sum.inr k) = ⟨u + k.1, by omega⟩ := Fin.ext (by simp [e])
    rw [← hek]
    simp [v]
  have hv_li : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let cU : Fin u → F := fun j ↦ c ⟨j.1, by omega⟩
    let cW : Fin (n - u) → F := fun k ↦ c ⟨u + k.1, by omega⟩
    let x : V := ∑ j : Fin u, cU j • (bU j : V)
    let y : V := ∑ k : Fin (n - u), cW k • (bW k : V)
    have hxU : x ∈ U := Submodule.sum_mem U fun j _ ↦ U.smul_mem _ (bU j).2
    have hyW : y ∈ W := Submodule.sum_mem W fun k _ ↦ W.smul_mem _ (bW k).2
    have hsplit : ∑ i : Fin n, c i • v i = x + y := by
      rw [← Equiv.sum_comp e fun i ↦ c i • v i, Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hej : e (Sum.inl j) = ⟨j.1, by omega⟩ := Fin.ext (by simp [e])
        rw [hej, hv_inl j]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hek : e (Sum.inr k) = ⟨u + k.1, by omega⟩ := Fin.ext (by simp [e])
        rw [hek, hv_inr k]
    have hxy0 : x + y = 0 := hsplit.symm.trans hc
    have hx_eq : x = -y := eq_neg_of_add_eq_zero_left hxy0
    have hxW : x ∈ W := hx_eq ▸ W.neg_mem hyW
    have hx0 : x = 0 := (Submodule.eq_bot_iff _).mp hUW.inf_eq_bot x ⟨hxU, hxW⟩
    have hy0 : y = 0 := by
      rw [hx0, zero_add] at hxy0
      exact hxy0
    have hcU : ∀ j : Fin u, cU j = 0 := by
      have hx' : (∑ j : Fin u, cU j • bU j : U) = 0 := by
        apply Subtype.ext
        simpa [x, Submodule.coe_sum, SetLike.val_smul] using hx0
      exact Fintype.linearIndependent_iff.mp bU.linearIndependent cU hx'
    have hcW : ∀ k : Fin (n - u), cW k = 0 := by
      have hy' : (∑ k : Fin (n - u), cW k • bW k : W) = 0 := by
        apply Subtype.ext
        simpa [y, Submodule.coe_sum, SetLike.val_smul] using hy0
      exact Fintype.linearIndependent_iff.mp bW.linearIndependent cW hy'
    intro i
    by_cases hi : i.1 < u
    · simpa [cU] using hcU ⟨i.1, hi⟩
    · have hi' : u + (i.1 - u) = i.1 := by omega
      simpa [cW, hi'] using hcW ⟨i.1 - u, by omega⟩
  let Fl : Fin n → Submodule F V := fun i ↦
    Submodule.span F (v '' {j : Fin n | j.1 ≤ i.1})
  refine ⟨Fl, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    exact finrank_span_prefix_eq hv_li i.isLt
  · intro i j hij
    exact Submodule.span_mono (Set.image_mono fun _ hk ↦ le_trans hk hij)
  · intro hn_pos
    apply Submodule.eq_top_of_finrank_eq
    have hdim := finrank_span_prefix_eq hv_li (Nat.sub_lt hn_pos zero_lt_one)
    change Module.finrank F (Fl ⟨n - 1, Nat.sub_lt hn_pos zero_lt_one⟩) = (n - 1) + 1 at hdim
    rw [hdim, Nat.sub_add_cancel hn_pos, hn]
  · have hleU : Fl ⟨u - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hu1 zero_lt_one) hun⟩ ≤ U := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, hj, rfl⟩
      have hj_lt : j.1 < u := by dsimp at hj; omega
      have hj_eq : j = ⟨j.1, by omega⟩ := Fin.ext rfl
      rw [hj_eq, hv_inl ⟨j.1, hj_lt⟩]
      exact (bU ⟨j.1, hj_lt⟩).2
    refine Submodule.eq_of_le_of_finrank_eq hleU ?_
    have hdim := finrank_span_prefix_eq hv_li
      (Nat.lt_of_lt_of_le (Nat.sub_lt hu1 zero_lt_one) hun)
    change Module.finrank F
      (Fl ⟨u - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hu1 zero_lt_one) hun⟩) = (u - 1) + 1 at hdim
    rw [hdim, hU]
    omega

/-- The **Schubert variety** $\Omega_d$ associated with a flag `Fl : Fin n → Submodule F V` and
a Schubert condition `d : Fin k → Fin n`: the set of finite-dimensional $k$-dimensional subspaces
$W \le V$ satisfying $\dim_F(W \cap \mathrm{Fl}(d_i)) \ge i + 1$ for every $i \in \mathrm{Fin}\, k$.
-/
@[expose] def schubertVariety {n k : ℕ} (Fl : Fin n → Submodule F V) (d : Fin k → Fin n) :
    Set (Submodule F V) :=
  {W : Submodule F V |
    Module.Finite F W ∧ Module.finrank F W = k ∧
      ∀ i : Fin k, i.1 + 1 ≤ Module.finrank F ↥(W ⊓ Fl (d i))}

/-- Definitional expansion of `schubertVariety`. -/
theorem schubertVariety_def {n k : ℕ} (Fl : Fin n → Submodule F V) (d : Fin k → Fin n) :
    schubertVariety Fl d =
      {W : Submodule F V |
        Module.Finite F W ∧ Module.finrank F W = k ∧
          ∀ i : Fin k, i.1 + 1 ≤ Module.finrank F ↥(W ⊓ Fl (d i))} :=
  rfl

/-- Membership characterization for `schubertVariety`. -/
@[simp, grind =]
theorem mem_schubertVariety_iff {n k : ℕ} {Fl : Fin n → Submodule F V} {d : Fin k → Fin n}
    {W : Submodule F V} :
    W ∈ schubertVariety Fl d ↔
      Module.Finite F W ∧ Module.finrank F W = k ∧
        ∀ i : Fin k, i.1 + 1 ≤ Module.finrank F ↥(W ⊓ Fl (d i)) :=
  Iff.rfl

/-- A family `S : Set (Submodule F V)` is a **Schubert subspace code** with respect to
`schubertVariety Fl d` if `S ⊆ schubertVariety Fl d`. -/
def IsSchubertCode {n k : ℕ} (Fl : Fin n → Submodule F V) (d : Fin k → Fin n)
    (S : Set (Submodule F V)) : Prop :=
  S ⊆ schubertVariety Fl d

/-- Definitional expansion of `IsSchubertCode`. -/
theorem isSchubertCode_def {n k : ℕ} (Fl : Fin n → Submodule F V) (d : Fin k → Fin n)
    (S : Set (Submodule F V)) :
    IsSchubertCode Fl d S ↔ S ⊆ schubertVariety Fl d :=
  Iff.rfl

/-- Characterization of `IsSchubertCode`. -/
@[simp, grind =]
theorem isSchubertCode_iff {n k : ℕ} {Fl : Fin n → Submodule F V} {d : Fin k → Fin n}
    {S : Set (Submodule F V)} :
    IsSchubertCode Fl d S ↔ S ⊆ schubertVariety Fl d :=
  Iff.rfl

/-- Every subset of a Schubert subspace code is a Schubert subspace code. -/
theorem IsSchubertCode.subset {n k : ℕ} {Fl : Fin n → Submodule F V} {d : Fin k → Fin n}
    {S₁ S₂ : Set (Submodule F V)} (hS : IsSchubertCode Fl d S₂) (hsub : S₁ ⊆ S₂) :
    IsSchubertCode Fl d S₁ :=
  hsub.trans hS

/-- Every Schubert subspace code in `schubertVariety Fl d` (`d : Fin k → Fin n`) is a
constant-dimension `k` subspace code. -/
theorem IsSchubertCode.isConstantDimCode {n k : ℕ} {Fl : Fin n → Submodule F V}
    {d : Fin k → Fin n} {S : Set (Submodule F V)} (hS : IsSchubertCode Fl d S) :
    IsConstantDimCode k S :=
  fun _ hW ↦ ((mem_schubertVariety_iff).mp (hS hW)).2.1

/-- The special Schubert variety $\Omega_{U, \ell}$ of finite-dimensional $k$-dimensional subspaces
$W \le V$ meeting a fixed subspace $U \le V$ in dimension at least $\ell$. -/
@[expose] def omegaSubspace (k : ℕ) (U : Submodule F V) (ℓ : ℕ) : Set (Submodule F V) :=
  {W : Submodule F V | Module.Finite F W ∧ Module.finrank F W = k ∧
    ℓ ≤ Module.finrank F ↥(W ⊓ U)}

/-- Definitional expansion of `omegaSubspace`. -/
theorem omegaSubspace_def (k : ℕ) (U : Submodule F V) (ℓ : ℕ) :
    omegaSubspace k U ℓ =
      {W : Submodule F V | Module.Finite F W ∧ Module.finrank F W = k ∧
        ℓ ≤ Module.finrank F ↥(W ⊓ U)} :=
  rfl

/-- Membership characterization for `omegaSubspace`. -/
@[simp, grind =]
theorem mem_omegaSubspace_iff {k : ℕ} {U : Submodule F V} {ℓ : ℕ} {W : Submodule F V} :
    W ∈ omegaSubspace k U ℓ ↔
      Module.Finite F W ∧ Module.finrank F W = k ∧ ℓ ≤ Module.finrank F ↥(W ⊓ U) :=
  Iff.rfl

/-- `omegaSubspace k U ℓ` shrinks as the intersection threshold `ℓ` increases. -/
theorem omegaSubspace_mono_ell (k : ℕ) (U : Submodule F V) {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂) :
    omegaSubspace k U ℓ₂ ⊆ omegaSubspace k U ℓ₁ := by
  intro W hW
  rw [mem_omegaSubspace_iff] at hW ⊢
  exact ⟨hW.1, hW.2.1, le_trans hℓ hW.2.2⟩

/-- For any complete flag `Fl` passing through `U` at index `u - 1` (in the non-degenerate range
`k - ℓ ≤ n - u`), `omegaSubspace k U ℓ` coincides with `schubertVariety Fl d` for the explicit
Schubert condition `(u - ℓ + 1, ..., u, n - k + ℓ + 1, ..., n)` in $1$-based indexing. -/
theorem omegaSubspace_eq_schubertVariety_of_isFlag [FiniteDimensional F V]
    {k u ℓ : ℕ} {U : Submodule F V} (hU : Module.finrank F U = u)
    (hu1 : 1 ≤ u) (hun : u ≤ Module.finrank F V)
    (hℓk : ℓ ≤ k) (hℓu : ℓ ≤ u) (hkℓ : k - ℓ ≤ Module.finrank F V - u)
    {Fl : Fin (Module.finrank F V) → Submodule F V}
    (hFl : IsFlag (Module.finrank F V) Fl)
    (hFlu : Fl ⟨u - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hu1 zero_lt_one) hun⟩ = U) :
    ∃ d : Fin k → Fin (Module.finrank F V),
      StrictMono d ∧
      (∀ i : Fin k, (d i).1 =
        if i.1 < ℓ then u - ℓ + i.1 else Module.finrank F V - k + i.1) ∧
      omegaSubspace k U ℓ = schubertVariety Fl d := by
  let n := Module.finrank F V
  have hkn : k ≤ n := by omega
  let d : Fin k → Fin n := fun i ↦
    ⟨if i.1 < ℓ then u - ℓ + i.1 else n - k + i.1, by split_ifs <;> omega⟩
  refine ⟨d, ?_, fun i ↦ rfl, ?_⟩
  · intro i j hij
    have hij_val : i.1 < j.1 := hij
    simp only [Fin.lt_def, d]
    split_ifs <;> omega
  · ext W
    rw [mem_omegaSubspace_iff, mem_schubertVariety_iff]
    refine ⟨fun ⟨hWf, hW, hWU⟩ ↦ ⟨hWf, hW, fun i ↦ ?_⟩,
      fun ⟨hWf, hW, hsch⟩ ↦ ⟨hWf, hW, ?_⟩⟩
    · by_cases hi : i.1 < ℓ
      · have hdi_le : d i ≤ ⟨u - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hu1 zero_lt_one) hun⟩ := by
          change (if i.1 < ℓ then u - ℓ + i.1 else n - k + i.1) ≤ u - 1
          simp only [hi, ↓reduceIte]
          omega
        have hFl_le : Fl (d i) ≤ U := hFlu ▸ hFl.2.1 hdi_le
        have hsup_le : (W ⊓ U) ⊔ Fl (d i) ≤ U := sup_le inf_le_right hFl_le
        have hinf_eq : (W ⊓ U) ⊓ Fl (d i) = W ⊓ Fl (d i) := by
          rw [inf_assoc, inf_eq_right.mpr hFl_le]
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq (W ⊓ U) (Fl (d i))
        rw [hinf_eq] at hmod
        have hsup_fin : Module.finrank F ↥((W ⊓ U) ⊔ Fl (d i)) ≤ u :=
          hU ▸ Submodule.finrank_mono hsup_le
        have hFl_fin : Module.finrank F (Fl (d i)) = u - ℓ + i.1 + 1 := by
          rw [hFl.finrank_eq (d i)]
          change (if i.1 < ℓ then u - ℓ + i.1 else n - k + i.1) + 1 = u - ℓ + i.1 + 1
          simp only [hi, ↓reduceIte]
        omega
      · have hmod := Submodule.finrank_sup_add_finrank_inf_eq W (Fl (d i))
        have hsup_fin : Module.finrank F ↥(W ⊔ Fl (d i)) ≤ n := Submodule.finrank_le _
        have hFl_fin : Module.finrank F (Fl (d i)) = n - k + i.1 + 1 := by
          rw [hFl.finrank_eq (d i)]
          change (if i.1 < ℓ then u - ℓ + i.1 else n - k + i.1) + 1 = n - k + i.1 + 1
          simp only [hi, ↓reduceIte]
        omega
    · rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
      · exact Nat.zero_le _
      · let i₀ : Fin k := ⟨ℓ - 1, by omega⟩
        have hi₀_lt : i₀.1 < ℓ := by dsimp [i₀]; omega
        have hdi₀ : d i₀ = ⟨u - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hu1 zero_lt_one) hun⟩ := by
          ext
          change (if i₀.1 < ℓ then u - ℓ + i₀.1 else n - k + i₀.1) = u - 1
          simp only [hi₀_lt, ↓reduceIte, i₀]
          omega
        have hgoal := hsch i₀
        rw [hdi₀, hFlu] at hgoal
        dsimp [i₀] at hgoal
        omega

/-- Every special Schubert set `omegaSubspace k U ℓ` in the non-degenerate range
`k - ℓ ≤ Module.finrank F V - u` is a Schubert variety `schubertVariety Fl d` for an explicit
complete flag `Fl` passing through `U` and strictly increasing condition
`(u - ℓ + 1, ..., u, n - k + ℓ + 1, ..., n)`. -/
theorem omegaSubspace_eq_schubertVariety [FiniteDimensional F V]
    {k u ℓ : ℕ} {U : Submodule F V} (hU : Module.finrank F U = u)
    (hu1 : 1 ≤ u) (hun : u ≤ Module.finrank F V)
    (hℓk : ℓ ≤ k) (hℓu : ℓ ≤ u) (hkℓ : k - ℓ ≤ Module.finrank F V - u) :
    ∃ Fl : Fin (Module.finrank F V) → Submodule F V,
      IsFlag (Module.finrank F V) Fl ∧
      Fl ⟨u - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hu1 zero_lt_one) hun⟩ = U ∧
      ∃ d : Fin k → Fin (Module.finrank F V),
        StrictMono d ∧
        (∀ i : Fin k, (d i).1 =
          if i.1 < ℓ then u - ℓ + i.1 else Module.finrank F V - k + i.1) ∧
        omegaSubspace k U ℓ = schubertVariety Fl d := by
  obtain ⟨Fl, hFl, hFlu⟩ := IsFlag.exists_eq_of_finrank_eq (rfl : Module.finrank F V = _) hU hu1 hun
  obtain ⟨d, hd_mono, hd_eq, heq⟩ :=
    omegaSubspace_eq_schubertVariety_of_isFlag hU hu1 hun hℓk hℓu hkℓ hFl hFlu
  exact ⟨Fl, hFl, hFlu, d, hd_mono, hd_eq, heq⟩

/-- In the degenerate range `Module.finrank F V - u < k - ℓ` (`1 ≤ k ≤ Module.finrank F V`,
`u ≤ Module.finrank F V`), every $k$-subspace automatically meets $U$ in dimension at least $\ell$,
so `omegaSubspace k U ℓ` coincides with the full Grassmannian and is still a Schubert variety
`schubertVariety Fl d` with `d i = n - k + i.1`. -/
theorem omegaSubspace_eq_schubertVariety_of_lt [FiniteDimensional F V]
    {k u ℓ : ℕ} {U : Submodule F V} (hU : Module.finrank F U = u)
    (hk1 : 1 ≤ k) (hkn : k ≤ Module.finrank F V) (hun : u ≤ Module.finrank F V)
    (hlt : Module.finrank F V - u < k - ℓ) :
    ∃ Fl : Fin (Module.finrank F V) → Submodule F V,
      IsFlag (Module.finrank F V) Fl ∧
      ∃ d : Fin k → Fin (Module.finrank F V),
        StrictMono d ∧
        (∀ i : Fin k, (d i).1 = Module.finrank F V - k + i.1) ∧
        omegaSubspace k U ℓ = schubertVariety Fl d := by
  let n := Module.finrank F V
  have hn1 : 1 ≤ n := le_trans hk1 hkn
  obtain ⟨Fl, hFl, -⟩ := IsFlag.exists_eq_of_finrank_eq (F := F) (V := V) (n := n) (u := n)
    rfl (finrank_top F V) hn1 le_rfl
  let d : Fin k → Fin n := fun i ↦ ⟨n - k + i.1, by omega⟩
  refine ⟨Fl, hFl, d, ?_, fun i ↦ rfl, ?_⟩
  · intro i j hij
    exact Fin.mk_lt_mk.mpr (by omega)
  · ext W
    rw [mem_omegaSubspace_iff, mem_schubertVariety_iff]
    refine ⟨fun ⟨hWf, hW, _⟩ ↦ ⟨hWf, hW, fun i ↦ ?_⟩,
      fun ⟨hWf, hW, _⟩ ↦ ⟨hWf, hW, ?_⟩⟩
    · have hmod := Submodule.finrank_sup_add_finrank_inf_eq W (Fl (d i))
      have hsup_fin : Module.finrank F ↥(W ⊔ Fl (d i)) ≤ n := Submodule.finrank_le _
      have hFl_fin : Module.finrank F (Fl (d i)) = n - k + i.1 + 1 := hFl.finrank_eq (d i)
      omega
    · have hmod := Submodule.finrank_sup_add_finrank_inf_eq W U
      have hsup_fin : Module.finrank F ↥(W ⊔ U) ≤ n := Submodule.finrank_le _
      omega

end FlagsAndSchubert

/-! ### 2. $(\ell, t)$-Intersecting Sets and Upper Bounds -/

section LTIntersectingSets

section DivisionRingBase

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

/-- A set `S` of subspaces of `V` is an **$(\ell, t)$-intersecting set with respect to $U$** if
`S ⊆ omegaSubspace k U ℓ` (every element has dimension `k` and meets `U` in dimension at least
`ℓ`) and any two distinct elements `W₁, W₂ ∈ S` satisfy `Module.finrank F ↥(W₁ ⊓ W₂) ≤ t`. -/
def IsLTIntersectingSet (k : ℕ) (U : Submodule F V) (ℓ t : ℕ)
    (S : Set (Submodule F V)) : Prop :=
  S ⊆ omegaSubspace k U ℓ ∧
    ∀ W₁ ∈ S, ∀ W₂ ∈ S, W₁ ≠ W₂ → Module.finrank F ↥(W₁ ⊓ W₂) ≤ t

/-- Definitional expansion of `IsLTIntersectingSet`. -/
theorem isLTIntersectingSet_def (k : ℕ) (U : Submodule F V) (ℓ t : ℕ)
    (S : Set (Submodule F V)) :
    IsLTIntersectingSet k U ℓ t S ↔
      S ⊆ omegaSubspace k U ℓ ∧
        ∀ W₁ ∈ S, ∀ W₂ ∈ S, W₁ ≠ W₂ → Module.finrank F ↥(W₁ ⊓ W₂) ≤ t :=
  Iff.rfl

/-- Characterization of `IsLTIntersectingSet`. -/
@[simp, grind =]
theorem isLTIntersectingSet_iff {k : ℕ} {U : Submodule F V} {ℓ t : ℕ}
    {S : Set (Submodule F V)} :
    IsLTIntersectingSet k U ℓ t S ↔
      S ⊆ omegaSubspace k U ℓ ∧
        ∀ W₁ ∈ S, ∀ W₂ ∈ S, W₁ ≠ W₂ → Module.finrank F ↥(W₁ ⊓ W₂) ≤ t :=
  Iff.rfl

/-- Increasing the pairwise intersection upper bound `t` preserves `IsLTIntersectingSet`. -/
theorem IsLTIntersectingSet.mono_t {k : ℕ} {U : Submodule F V} {ℓ t₁ t₂ : ℕ}
    {S : Set (Submodule F V)} (hS : IsLTIntersectingSet k U ℓ t₁ S) (ht : t₁ ≤ t₂) :
    IsLTIntersectingSet k U ℓ t₂ S :=
  ⟨hS.1, fun W₁ h₁ W₂ h₂ hne ↦ (hS.2 W₁ h₁ W₂ h₂ hne).trans ht⟩

/-- Decreasing the required intersection threshold `ℓ` with `U` preserves `IsLTIntersectingSet`. -/
theorem IsLTIntersectingSet.anti_ell {k : ℕ} {U : Submodule F V} {ℓ₁ ℓ₂ t : ℕ}
    {S : Set (Submodule F V)} (hS : IsLTIntersectingSet k U ℓ₁ t S) (hℓ : ℓ₂ ≤ ℓ₁) :
    IsLTIntersectingSet k U ℓ₂ t S :=
  ⟨hS.1.trans (omegaSubspace_mono_ell k U hℓ), hS.2⟩

/-- Every subset of an $(\ell, t)$-intersecting set is an $(\ell, t)$-intersecting set. -/
theorem IsLTIntersectingSet.subset {k : ℕ} {U : Submodule F V} {ℓ t : ℕ}
    {S₁ S₂ : Set (Submodule F V)} (hS : IsLTIntersectingSet k U ℓ t S₂) (hsub : S₁ ⊆ S₂) :
    IsLTIntersectingSet k U ℓ t S₁ :=
  ⟨hsub.trans hS.1, fun W₁ h₁ W₂ h₂ hne ↦ hS.2 W₁ (hsub h₁) W₂ (hsub h₂) hne⟩

/-- The empty family is vacuously an $(\ell, t)$-intersecting set. -/
theorem isLTIntersectingSet_empty (k : ℕ) (U : Submodule F V) (ℓ t : ℕ) :
    IsLTIntersectingSet k U ℓ t (∅ : Set (Submodule F V)) := by
  simp

/-- Every $(\ell, t)$-intersecting set in `omegaSubspace k U ℓ` is a constant-dimension `k`
subspace code. -/
theorem IsLTIntersectingSet.isConstantDimCode {k : ℕ} {U : Submodule F V} {ℓ t : ℕ}
    {S : Set (Submodule F V)} (hS : IsLTIntersectingSet k U ℓ t S) :
    IsConstantDimCode k S :=
  fun _ hW ↦ (mem_omegaSubspace_iff.mp (hS.1 hW)).2.1

/-- Over a finite-dimensional space `V` and for `t ≤ k`, `S` is an $(\ell, t)$-intersecting set
with respect to `U` if and only if `S ⊆ omegaSubspace k U ℓ` and `S` has minimum subspace
distance at least `2 * (k - t)`. -/
theorem isLTIntersectingSet_iff_isMinDistCode [FiniteDimensional F V]
    {k : ℕ} {U : Submodule F V} {ℓ t : ℕ} (ht : t ≤ k) {S : Set (Submodule F V)} :
    IsLTIntersectingSet k U ℓ t S ↔
      S ⊆ omegaSubspace k U ℓ ∧ IsMinDistCode (2 * (k - t)) S := by
  rw [isLTIntersectingSet_iff]
  constructor
  · rintro ⟨hsub, hinter⟩
    have hdim : IsConstantDimCode k S := fun _ hW ↦ (mem_omegaSubspace_iff.mp (hsub hW)).2.1
    exact ⟨hsub, (isMinDistCode_two_mul_sub_iff_finrank_inf_le hdim ht).mpr hinter⟩
  · rintro ⟨hsub, hdist⟩
    have hdim : IsConstantDimCode k S := fun _ hW ↦ (mem_omegaSubspace_iff.mp (hsub hW)).2.1
    exact ⟨hsub, (isMinDistCode_two_mul_sub_iff_finrank_inf_le hdim ht).mp hdist⟩

end DivisionRingBase

section SemilinearEquiv

private lemma finrank_map_semilinear_eq {F F' V W : Type*} [DivisionRing F] [DivisionRing F']
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F' W]
    {σ : F →+* F'} {σ' : F' →+* F} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (e : V ≃ₛₗ[σ] W) (U : Submodule F V) :
    Module.finrank F' ↥(U.map e.toLinearMap) = Module.finrank F U := by
  have hlift := lift_rank_eq_of_equiv_equiv σ (e.submoduleMap U).toAddEquiv
    (RingHomInvPair.toRingEquiv σ σ').bijective
    (fun r x ↦ (e.submoduleMap U).map_smulₛₗ r x)
  have hnat := congrArg Cardinal.toNat hlift
  simpa only [Cardinal.toNat_lift, Module.finrank] using hnat.symm

/-- An $(\ell, t)$-intersecting set is preserved under semilinear equivalences over an invertible
ring homomorphism. -/
theorem IsLTIntersectingSet.map_semilinear {F F' V W : Type*} [DivisionRing F] [DivisionRing F']
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F' W]
    {σ : F →+* F'} {σ' : F' →+* F} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    {k ℓ t : ℕ} {U : Submodule F V} {S : Set (Submodule F V)}
    (hS : IsLTIntersectingSet k U ℓ t S) (e : V ≃ₛₗ[σ] W) :
    IsLTIntersectingSet k (U.map e.toLinearMap) ℓ t ((Submodule.map e.toLinearMap) '' S) := by
  rw [isLTIntersectingSet_iff] at hS ⊢
  refine ⟨?_, ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    have hmem := mem_omegaSubspace_iff.mp (hS.1 hA)
    have _ : Module.Finite F A := hmem.1
    have hfin' : Module.Finite F' ↥(A.map e.toLinearMap) :=
      Module.Finite.of_surjective (e.submoduleMap A).toLinearMap (e.submoduleMap A).surjective
    rw [mem_omegaSubspace_iff, ← Submodule.map_inf e.toLinearMap e.injective,
      finrank_map_semilinear_eq e A, finrank_map_semilinear_eq e (A ⊓ U)]
    exact ⟨hfin', hmem.2⟩
  · rintro _ ⟨A₁, h₁, rfl⟩ _ ⟨A₂, h₂, rfl⟩ hne
    have hneA : A₁ ≠ A₂ := fun h ↦ hne (congrArg _ h)
    rw [← Submodule.map_inf e.toLinearMap e.injective, finrank_map_semilinear_eq e (A₁ ⊓ A₂)]
    exact hS.2 A₁ h₁ A₂ h₂ hneA

/-- An $(\ell, t)$-intersecting set is preserved under linear equivalences. -/
theorem IsLTIntersectingSet.map {F V W : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {k ℓ t : ℕ} {U : Submodule F V} {S : Set (Submodule F V)}
    (hS : IsLTIntersectingSet k U ℓ t S) (e : V ≃ₗ[F] W) :
    IsLTIntersectingSet k (U.map e.toLinearMap) ℓ t ((Submodule.map e.toLinearMap) '' S) :=
  hS.map_semilinear e

end SemilinearEquiv

section MaxLTIntersectingCard

private lemma finite_submodule_of_finite {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] :
    Finite (Submodule F V) := by
  have _ : Finite V := Module.finite_of_finite F
  exact Finite.of_injective (SetLike.coe : Submodule F V → Set V) SetLike.coe_injective

private lemma bddAbove_maxLTIntersectingCardWith_set (F V : Type*) [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (k : ℕ) (U : Submodule F V) (ℓ t : ℕ) :
    BddAbove {m : ℕ | ∃ S : Set (Submodule F V),
      IsLTIntersectingSet k U ℓ t S ∧ S.ncard = m} := by
  have _ : Finite (Submodule F V) := finite_submodule_of_finite
  refine ⟨Nat.card (Submodule F V), fun _ ⟨S, _, hcard⟩ ↦ ?_⟩
  rw [← hcard, ← Set.ncard_univ (Submodule F V)]
  exact Set.ncard_le_ncard (Set.subset_univ S) Set.finite_univ

private lemma nonempty_maxLTIntersectingCardWith_set (F V : Type*) [Field F]
    [AddCommGroup V] [Module F V] (k : ℕ) (U : Submodule F V) (ℓ t : ℕ) :
    {m : ℕ | ∃ S : Set (Submodule F V), IsLTIntersectingSet k U ℓ t S ∧ S.ncard = m}.Nonempty :=
  ⟨0, ∅, isLTIntersectingSet_empty k U ℓ t, Set.ncard_empty _⟩

/-- The largest cardinality of an $(\ell, t)$-intersecting set in `V` with respect to a fixed
subspace `U : Submodule F V`. -/
@[expose] noncomputable def maxLTIntersectingCardWith (F V : Type*) [Field F]
    [AddCommGroup V] [Module F V] (k : ℕ) (U : Submodule F V) (ℓ t : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ S : Set (Submodule F V), IsLTIntersectingSet k U ℓ t S ∧ S.ncard = m}

/-- Definitional expansion of `maxLTIntersectingCardWith`. -/
theorem maxLTIntersectingCardWith_def (F V : Type*) [Field F]
    [AddCommGroup V] [Module F V] (k : ℕ) (U : Submodule F V) (ℓ t : ℕ) :
    maxLTIntersectingCardWith F V k U ℓ t =
      sSup {m : ℕ | ∃ S : Set (Submodule F V), IsLTIntersectingSet k U ℓ t S ∧ S.ncard = m} :=
  rfl

/-- Every $(\ell, t)$-intersecting set with respect to `U` has cardinality at most
`maxLTIntersectingCardWith F V k U ℓ t`. -/
theorem IsLTIntersectingSet.ncard_le_maxLTIntersectingCardWith {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {k : ℕ} {U : Submodule F V}
    {ℓ t : ℕ} {S : Set (Submodule F V)} (hS : IsLTIntersectingSet k U ℓ t S) :
    S.ncard ≤ maxLTIntersectingCardWith F V k U ℓ t :=
  le_csSup (bddAbove_maxLTIntersectingCardWith_set F V k U ℓ t) ⟨S, hS, rfl⟩

/-- Over a finite field `F` and finite-dimensional space `V`, there exists an
$(\ell, t)$-intersecting set with respect to `U` attaining `maxLTIntersectingCardWith`. -/
theorem exists_isLTIntersectingSet_ncard_eq_maxLTIntersectingCardWith
    (F V : Type*) [Field F] [Finite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (k : ℕ) (U : Submodule F V) (ℓ t : ℕ) :
    ∃ S : Set (Submodule F V),
      IsLTIntersectingSet k U ℓ t S ∧
        S.ncard = maxLTIntersectingCardWith F V k U ℓ t :=
  Nat.sSup_mem (nonempty_maxLTIntersectingCardWith_set F V k U ℓ t)
    (bddAbove_maxLTIntersectingCardWith_set F V k U ℓ t)

/-- Extremal characterization of `maxLTIntersectingCardWith F V k U ℓ t = M`: existence of an
$(\ell, t)$-intersecting set of size `M` and universality of the upper bound `≤ M`. -/
theorem maxLTIntersectingCardWith_eq_iff (F V : Type*) [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (k : ℕ) (U : Submodule F V) (ℓ t M : ℕ) :
    maxLTIntersectingCardWith F V k U ℓ t = M ↔
      (∃ S : Set (Submodule F V), IsLTIntersectingSet k U ℓ t S ∧ S.ncard = M) ∧
        (∀ S : Set (Submodule F V), IsLTIntersectingSet k U ℓ t S → S.ncard ≤ M) := by
  constructor
  · rintro rfl
    exact ⟨exists_isLTIntersectingSet_ncard_eq_maxLTIntersectingCardWith F V k U ℓ t,
      fun _ hS ↦ hS.ncard_le_maxLTIntersectingCardWith⟩
  · rintro ⟨⟨S, hS, hcard⟩, hub⟩
    obtain ⟨S₀, hS₀, hcard₀⟩ :=
      exists_isLTIntersectingSet_ncard_eq_maxLTIntersectingCardWith F V k U ℓ t
    exact le_antisymm
      (hcard₀ ▸ hub S₀ hS₀)
      (hcard ▸ hS.ncard_le_maxLTIntersectingCardWith)

private lemma maxLTIntersectingCardWith_set_eq_of_semilinear {F₁ F₂ V₁ V₂ : Type*}
    [Field F₁] [Field F₂] [AddCommGroup V₁] [Module F₁ V₁] [AddCommGroup V₂] [Module F₂ V₂]
    {σ : F₁ →+* F₂} {σ' : F₂ →+* F₁} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (e : V₁ ≃ₛₗ[σ] V₂) (k : ℕ) (U : Submodule F₁ V₁) (ℓ t : ℕ) :
    {m : ℕ | ∃ S : Set (Submodule F₁ V₁), IsLTIntersectingSet k U ℓ t S ∧ S.ncard = m} =
      {m : ℕ | ∃ S' : Set (Submodule F₂ V₂),
        IsLTIntersectingSet k (U.map e.toLinearMap) ℓ t S' ∧ S'.ncard = m} := by
  ext m
  constructor
  · rintro ⟨S, hS, rfl⟩
    refine ⟨(Submodule.map e.toLinearMap) '' S, hS.map_semilinear e, ?_⟩
    exact Set.ncard_image_of_injective S (Submodule.map_injective_of_injective e.injective)
  · rintro ⟨S', hS', rfl⟩
    have hmap := hS'.map_semilinear e.symm
    have hU : (U.map e.toLinearMap).map e.symm.toLinearMap = U := by
      ext x
      simp only [Submodule.mem_map, LinearEquiv.coe_coe]
      exact ⟨fun ⟨_, ⟨a, ha, hay⟩, hy⟩ ↦ by simpa [← hay, ← hy] using ha,
        fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
    rw [hU] at hmap
    refine ⟨(Submodule.map e.symm.toLinearMap) '' S', hmap, ?_⟩
    exact Set.ncard_image_of_injective S' (Submodule.map_injective_of_injective e.symm.injective)

/-- `maxLTIntersectingCardWith` is invariant under semilinear equivalences over an invertible
ring homomorphism. -/
theorem maxLTIntersectingCardWith_congr_semilinear {F₁ F₂ V₁ V₂ : Type*}
    [Field F₁] [Field F₂] [AddCommGroup V₁] [Module F₁ V₁] [AddCommGroup V₂] [Module F₂ V₂]
    {σ : F₁ →+* F₂} {σ' : F₂ →+* F₁} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (e : V₁ ≃ₛₗ[σ] V₂) (k : ℕ) (U : Submodule F₁ V₁) (ℓ t : ℕ) :
    maxLTIntersectingCardWith F₁ V₁ k U ℓ t =
      maxLTIntersectingCardWith F₂ V₂ k (U.map e.toLinearMap) ℓ t := by
  rw [maxLTIntersectingCardWith_def, maxLTIntersectingCardWith_def,
    maxLTIntersectingCardWith_set_eq_of_semilinear e k U ℓ t]

/-- `maxLTIntersectingCardWith` is invariant under linear equivalences. -/
theorem maxLTIntersectingCardWith_congr {F V W : Type*} [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (e : V ≃ₗ[F] W) (k : ℕ) (U : Submodule F V) (ℓ t : ℕ) :
    maxLTIntersectingCardWith F V k U ℓ t =
      maxLTIntersectingCardWith F W k (U.map e.toLinearMap) ℓ t :=
  maxLTIntersectingCardWith_congr_semilinear e k U ℓ t

private lemma exists_semilinearEquiv_of_finrank_eq {F₁ F₂ A₁ A₂ : Type*}
    [Field F₁] [Field F₂] [AddCommGroup A₁] [Module F₁ A₁] [FiniteDimensional F₁ A₁]
    [AddCommGroup A₂] [Module F₂ A₂] [FiniteDimensional F₂ A₂]
    {σ : F₁ →+* F₂} {σ' : F₂ →+* F₁} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (hA : Module.finrank F₁ A₁ = Module.finrank F₂ A₂) :
    Nonempty (A₁ ≃ₛₗ[σ] A₂) := by
  let m : ℕ := Module.finrank F₁ A₁
  let e₁ : A₁ ≃ₗ[F₁] (Fin m → F₁) := LinearEquiv.ofFinrankEq A₁ (Fin m → F₁) (by simp [m])
  let e₂ : (Fin m → F₂) ≃ₗ[F₂] A₂ := LinearEquiv.ofFinrankEq (Fin m → F₂) A₂ (by simp [m, hA])
  exact ⟨{
    toFun := fun v ↦ e₂ (fun i ↦ σ (e₁ v i))
    invFun := fun w ↦ e₁.symm (fun i ↦ σ' (e₂.symm w i))
    map_add' := fun x y ↦ by
      have hadd : (fun i ↦ σ (e₁ (x + y) i)) =
          (fun i ↦ σ (e₁ x i)) + (fun i ↦ σ (e₁ y i)) := by
        ext i; simp [map_add]
      rw [hadd, map_add]
    map_smul' := fun c x ↦ by
      have hsmul : (fun i ↦ σ (e₁ (c • x) i)) = σ c • (fun i ↦ σ (e₁ x i)) := by
        ext i; simp [map_smul]
      rw [hsmul, map_smul]
    left_inv := fun x ↦ by
      dsimp only
      have hl : (fun i ↦ σ' (e₂.symm (e₂ (fun j ↦ σ (e₁ x j))) i)) = e₁ x := by
        ext i; simp
      rw [hl, e₁.symm_apply_apply]
    right_inv := fun w ↦ by
      dsimp only
      have hr : (fun i ↦ σ (e₁ (e₁.symm (fun j ↦ σ' (e₂.symm w j))) i)) = e₂.symm w := by
        ext i; simp
      rw [hr, e₂.apply_symm_apply] }⟩

private lemma exists_semilinearEquiv_mapping_submodule {F₁ F₂ V₁ V₂ : Type*}
    [Field F₁] [Field F₂] [AddCommGroup V₁] [Module F₁ V₁] [FiniteDimensional F₁ V₁]
    [AddCommGroup V₂] [Module F₂ V₂] [FiniteDimensional F₂ V₂]
    {σ : F₁ →+* F₂} {σ' : F₂ →+* F₁} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (hV : Module.finrank F₁ V₁ = Module.finrank F₂ V₂)
    {U₁ : Submodule F₁ V₁} {U₂ : Submodule F₂ V₂}
    (hU : Module.finrank F₁ U₁ = Module.finrank F₂ U₂) :
    ∃ e : V₁ ≃ₛₗ[σ] V₂, U₁.map e.toLinearMap = U₂ := by
  obtain ⟨W₁, hUW₁⟩ := Submodule.exists_isCompl U₁
  obtain ⟨W₂, hUW₂⟩ := Submodule.exists_isCompl U₂
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq U₁ W₁
  rw [hUW₁.sup_eq_top, hUW₁.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h1
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq U₂ W₂
  rw [hUW₂.sup_eq_top, hUW₂.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h2
  have hW : Module.finrank F₁ W₁ = Module.finrank F₂ W₂ := by omega
  obtain ⟨eU⟩ := exists_semilinearEquiv_of_finrank_eq (σ := σ) (σ' := σ') hU
  obtain ⟨eW⟩ := exists_semilinearEquiv_of_finrank_eq (σ := σ) (σ' := σ') hW
  let p₁ : (↥U₁ × ↥W₁) ≃ₗ[F₁] V₁ := Submodule.prodEquivOfIsCompl U₁ W₁ hUW₁
  let p₂ : (↥U₂ × ↥W₂) ≃ₗ[F₂] V₂ := Submodule.prodEquivOfIsCompl U₂ W₂ hUW₂
  let e : V₁ ≃ₛₗ[σ] V₂ :=
    { toFun := fun v ↦ p₂ (eU (p₁.symm v).1, eW (p₁.symm v).2)
      invFun := fun w ↦ p₁ (eU.symm (p₂.symm w).1, eW.symm (p₂.symm w).2)
      map_add' := fun x y ↦ by
        simp only [map_add, Prod.fst_add, Prod.snd_add]
        rw [← map_add p₂]; rfl
      map_smul' := fun c x ↦ by
        simp only [map_smul, Prod.smul_fst, Prod.smul_snd, map_smulₛₗ]
        rw [← map_smul p₂]; rfl
      left_inv := fun x ↦ by
        dsimp only
        rw [p₂.symm_apply_apply, eU.symm_apply_apply, eW.symm_apply_apply, p₁.apply_symm_apply]
      right_inv := fun w ↦ by
        dsimp only
        rw [p₁.symm_apply_apply, eU.apply_symm_apply, eW.apply_symm_apply, p₂.apply_symm_apply] }
  refine ⟨e, ?_⟩
  ext w
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change p₂ (eU (p₁.symm x).1, eW (p₁.symm x).2) ∈ U₂
    have hsnd : (p₁.symm x).2 = 0 :=
      (Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero U₁ W₁ hUW₁).mpr hx
    rw [hsnd, map_zero, Submodule.coe_prodEquivOfIsCompl']
    simp only [ZeroMemClass.coe_zero, add_zero]
    exact (eU (p₁.symm x).1).2
  · intro hw
    refine ⟨(eU.symm ⟨w, hw⟩ : V₁), (eU.symm ⟨w, hw⟩).2, ?_⟩
    change p₂ (eU (p₁.symm (eU.symm ⟨w, hw⟩ : V₁)).1,
      eW (p₁.symm (eU.symm ⟨w, hw⟩ : V₁)).2) = w
    rw [Submodule.prodEquivOfIsCompl_symm_apply_left U₁ W₁ hUW₁]
    simp only [map_zero, LinearEquiv.apply_symm_apply]
    dsimp only [p₂]
    simp

/-- For fixed field `F` and finite-dimensional space `V`, `maxLTIntersectingCardWith F V k U ℓ t`
depends on `U` only through its dimension `Module.finrank F U`. -/
theorem maxLTIntersectingCardWith_eq_of_finrank_eq {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {k ℓ t : ℕ}
    {U₁ U₂ : Submodule F V} (hU : Module.finrank F U₁ = Module.finrank F U₂) :
    maxLTIntersectingCardWith F V k U₁ ℓ t = maxLTIntersectingCardWith F V k U₂ ℓ t := by
  obtain ⟨e, he⟩ := exists_semilinearEquiv_mapping_submodule (σ := RingHom.id F)
    (σ' := RingHom.id F) rfl hU
  have heq := maxLTIntersectingCardWith_congr_semilinear e k U₁ ℓ t
  rwa [he] at heq

/-- The largest cardinality $m_q(n, k, u, \ell, t)$ of an $(\ell, t)$-intersecting set in `V` with
respect to a $u$-dimensional subspace `U ≤ V`. -/
@[expose] noncomputable def maxLTIntersectingCard (F V : Type*) [Field F]
    [AddCommGroup V] [Module F V] (k u ℓ t : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ U : Submodule F V, Module.finrank F U = u ∧
    ∃ S : Set (Submodule F V), IsLTIntersectingSet k U ℓ t S ∧ S.ncard = m}

/-- Definitional expansion of `maxLTIntersectingCard`. -/
theorem maxLTIntersectingCard_def (F V : Type*) [Field F]
    [AddCommGroup V] [Module F V] (k u ℓ t : ℕ) :
    maxLTIntersectingCard F V k u ℓ t =
      sSup {m : ℕ | ∃ U : Submodule F V, Module.finrank F U = u ∧
        ∃ S : Set (Submodule F V), IsLTIntersectingSet k U ℓ t S ∧ S.ncard = m} :=
  rfl

private lemma maxLTIntersectingCard_eq_zero_of_lt {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {k u ℓ t : ℕ}
    (hu : Module.finrank F V < u) :
    maxLTIntersectingCard F V k u ℓ t = 0 := by
  have hempty : {m : ℕ | ∃ U : Submodule F V, Module.finrank F U = u ∧
      ∃ S : Set (Submodule F V), IsLTIntersectingSet k U ℓ t S ∧ S.ncard = m} = ∅ := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨U, hU, _⟩
    exact absurd (hU ▸ Submodule.finrank_le U) (not_le_of_gt hu)
  rw [maxLTIntersectingCard_def, hempty]
  simp

/-- For every $u$-dimensional subspace `U ≤ V`, `maxLTIntersectingCard F V k u ℓ t` coincides with
`maxLTIntersectingCardWith F V k U ℓ t`. -/
theorem maxLTIntersectingCard_eq_maxLTIntersectingCardWith {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {k u ℓ t : ℕ}
    {U : Submodule F V} (hU : Module.finrank F U = u) :
    maxLTIntersectingCard F V k u ℓ t = maxLTIntersectingCardWith F V k U ℓ t := by
  rw [maxLTIntersectingCard_def, maxLTIntersectingCardWith_def]
  congr 1
  ext m
  constructor
  · rintro ⟨U', hU', S, hS, rfl⟩
    obtain ⟨e, he⟩ := exists_semilinearEquiv_mapping_submodule (σ := RingHom.id F)
      (σ' := RingHom.id F) rfl (hU'.trans hU.symm)
    refine ⟨(Submodule.map e.toLinearMap) '' S, ?_, ?_⟩
    · have hmap := hS.map_semilinear e
      rwa [he] at hmap
    · exact Set.ncard_image_of_injective S (Submodule.map_injective_of_injective e.injective)
  · rintro ⟨S, hS, rfl⟩
    exact ⟨U, hU, S, hS, rfl⟩

/-- Parameter invariance of $m_q(n, k, u, \ell, t)$: `maxLTIntersectingCard F₁ V₁ k u ℓ t` depends
only on the field cardinality `Nat.card F₁`, ambient dimension `Module.finrank F₁ V₁`, and
`(k, u, ℓ, t)`. -/
theorem maxLTIntersectingCard_eq_of_card_eq_of_finrank_eq {F₁ F₂ V₁ V₂ : Type*}
    [Field F₁] [Finite F₁] [Field F₂] [Finite F₂]
    [AddCommGroup V₁] [Module F₁ V₁] [FiniteDimensional F₁ V₁]
    [AddCommGroup V₂] [Module F₂ V₂] [FiniteDimensional F₂ V₂]
    (hF : Nat.card F₁ = Nat.card F₂) (hV : Module.finrank F₁ V₁ = Module.finrank F₂ V₂)
    (k u ℓ t : ℕ) :
    maxLTIntersectingCard F₁ V₁ k u ℓ t = maxLTIntersectingCard F₂ V₂ k u ℓ t := by
  by_cases hu : u ≤ Module.finrank F₁ V₁
  · have hu₁ : u ≤ Module.finrank F₁ (⊤ : Submodule F₁ V₁) := by simpa using hu
    have hu₂ : u ≤ Module.finrank F₂ (⊤ : Submodule F₂ V₂) := by simpa [hV] using hu
    obtain ⟨U₁, -, hU₁⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F₁ V₁) hu₁
    obtain ⟨U₂, -, hU₂⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F₂ V₂) hu₂
    rw [maxLTIntersectingCard_eq_maxLTIntersectingCardWith hU₁,
      maxLTIntersectingCard_eq_maxLTIntersectingCardWith hU₂]
    have _ : Fintype F₁ := Fintype.ofFinite F₁
    have _ : Fintype F₂ := Fintype.ofFinite F₂
    have hcard : Fintype.card F₁ = Fintype.card F₂ := by
      simpa only [Fintype.card_eq_nat_card] using hF
    let σ : F₁ ≃+* F₂ := FiniteField.ringEquivOfCardEq hcard
    have _ : RingHomInvPair (σ : F₁ →+* F₂) (σ.symm : F₂ →+* F₁) :=
      RingHomInvPair.of_ringEquiv σ
    have _ : RingHomInvPair (σ.symm : F₂ →+* F₁) (σ : F₁ →+* F₂) :=
      RingHomInvPair.of_ringEquiv_symm σ
    obtain ⟨e, he⟩ := exists_semilinearEquiv_mapping_submodule
      (σ := (σ : F₁ →+* F₂)) (σ' := (σ.symm : F₂ →+* F₁)) hV (hU₁.trans hU₂.symm)
    rw [maxLTIntersectingCardWith_congr_semilinear e k U₁ ℓ t, he]
  · have hlt₁ : Module.finrank F₁ V₁ < u := Nat.lt_of_not_le hu
    have hlt₂ : Module.finrank F₂ V₂ < u := hV ▸ hlt₁
    rw [maxLTIntersectingCard_eq_zero_of_lt hlt₁, maxLTIntersectingCard_eq_zero_of_lt hlt₂]

end MaxLTIntersectingCard

section UpperBoundAndSpecialCases

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- **Upper bound on $(\ell, t)$-intersecting sets**: if `t + 1 ≤ ℓ`, then
`maxLTIntersectingCardWith F V k U ℓ t ≤ maxCodeCard F U ℓ (2 * (ℓ - t))`. -/
theorem maxLTIntersectingCardWith_le_maxCodeCard (k : ℕ) (U : Submodule F V) {ℓ t : ℕ}
    (htl : t + 1 ≤ ℓ) :
    maxLTIntersectingCardWith F V k U ℓ t ≤ maxCodeCard F U ℓ (2 * (ℓ - t)) := by
  classical
  obtain ⟨S, hS, hcard⟩ :=
    exists_isLTIntersectingSet_ncard_eq_maxLTIntersectingCardWith F V k U ℓ t
  have hex_sub :
      ∀ W ∈ S, ∃ B : Submodule F U, B.map U.subtype ≤ W ⊓ U ∧ Module.finrank F B = ℓ := by
    intro W hW
    have hWU : ℓ ≤ Module.finrank F ↥(W ⊓ U) := (mem_omegaSubspace_iff.mp (hS.1 hW)).2.2
    let I : Submodule F U := (W ⊓ U).comap U.subtype
    have hI_dim : Module.finrank F I = Module.finrank F ↥(W ⊓ U) :=
      (Submodule.comapSubtypeEquivOfLe inf_le_right).finrank_eq
    obtain ⟨B, hBI, hB⟩ := Submodule.exists_le_and_finrank_eq I (hI_dim ▸ hWU)
    refine ⟨B, ?_, hB⟩
    have hmap := Submodule.map_mono (f := U.subtype) hBI
    rwa [Submodule.map_comap_subtype, inf_eq_right.mpr inf_le_right] at hmap
  let pick : Submodule F V → Submodule F U := fun W ↦
    if hW : W ∈ S then (hex_sub W hW).choose else ⊥
  have hpick_eq : ∀ (W : Submodule F V) (hW : W ∈ S), pick W = (hex_sub W hW).choose := by
    intro W hW
    dsimp only [pick]
    split_ifs
    rfl
  have hpick_le : ∀ W ∈ S, (pick W).map U.subtype ≤ W ⊓ U := fun W hW ↦ by
    rw [hpick_eq W hW]
    exact (hex_sub W hW).choose_spec.1
  have hpick_dim : ∀ W ∈ S, Module.finrank F (pick W) = ℓ := fun W hW ↦ by
    rw [hpick_eq W hW]
    exact (hex_sub W hW).choose_spec.2
  have hinj : Set.InjOn pick S := by
    intro W₁ h₁ W₂ h₂ heq
    by_contra hne
    have hle₁ : (pick W₁).map U.subtype ≤ W₁ := (hpick_le W₁ h₁).trans inf_le_left
    have hle₂ : (pick W₁).map U.subtype ≤ W₂ :=
      (heq ▸ hpick_le W₂ h₂).trans inf_le_left
    have hle_inf : (pick W₁).map U.subtype ≤ W₁ ⊓ W₂ := le_inf hle₁ hle₂
    have hdim_map : Module.finrank F ↥((pick W₁).map U.subtype) = ℓ := by
      rw [(Submodule.equivMapOfInjective U.subtype U.injective_subtype (pick W₁)).symm.finrank_eq,
        hpick_dim W₁ h₁]
    have hinf_le : Module.finrank F ↥(W₁ ⊓ W₂) ≤ t := hS.2 W₁ h₁ W₂ h₂ hne
    have hle_dim := Submodule.finrank_mono hle_inf
    omega
  let C : Set (Submodule F U) := pick '' S
  have hdimC : IsConstantDimCode ℓ C := by
    rintro _ ⟨W, hW, rfl⟩
    exact hpick_dim W hW
  have hdistC : IsMinDistCode (2 * (ℓ - t)) C := by
    rw [isMinDistCode_two_mul_sub_iff_finrank_inf_le hdimC (by omega)]
    rintro _ ⟨W₁, h₁, rfl⟩ _ ⟨W₂, h₂, rfl⟩ hneB
    have hneW : W₁ ≠ W₂ := fun h ↦ hneB (congrArg pick h)
    have hle_map : (pick W₁ ⊓ pick W₂).map U.subtype ≤ W₁ ⊓ W₂ := by
      have h1 : (pick W₁ ⊓ pick W₂).map U.subtype ≤ (pick W₁).map U.subtype :=
        Submodule.map_mono inf_le_left
      have h2 : (pick W₁ ⊓ pick W₂).map U.subtype ≤ (pick W₂).map U.subtype :=
        Submodule.map_mono inf_le_right
      exact le_inf (h1.trans ((hpick_le W₁ h₁).trans inf_le_left))
        (h2.trans ((hpick_le W₂ h₂).trans inf_le_left))
    have hdim_inf :
        Module.finrank F ↥(pick W₁ ⊓ pick W₂) =
          Module.finrank F ↥((pick W₁ ⊓ pick W₂).map U.subtype) :=
      (Submodule.equivMapOfInjective U.subtype U.injective_subtype
        (pick W₁ ⊓ pick W₂)).finrank_eq
    rw [hdim_inf]
    exact (Submodule.finrank_mono hle_map).trans (hS.2 W₁ h₁ W₂ h₂ hneW)
  have hC_ncard : C.ncard = S.ncard := hinj.ncard_image
  rw [← hcard, ← hC_ncard]
  exact hdimC.ncard_le_maxCodeCard hdistC

/-- **Upper bound on $m_q(n, k, u, \ell, t)$**: if `t + 1 ≤ ℓ`, then
`maxLTIntersectingCard F V k u ℓ t ≤ maxCodeCard F (Fin u → F) ℓ (2 * (ℓ - t))`. -/
theorem maxLTIntersectingCard_le_maxCodeCard (k u : ℕ) {ℓ t : ℕ} (htl : t + 1 ≤ ℓ) :
    maxLTIntersectingCard F V k u ℓ t ≤ maxCodeCard F (Fin u → F) ℓ (2 * (ℓ - t)) := by
  by_cases hu : u ≤ Module.finrank F V
  · have hu_top : u ≤ Module.finrank F (⊤ : Submodule F V) := by simpa using hu
    obtain ⟨U, -, hU⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F V) hu_top
    rw [maxLTIntersectingCard_eq_maxLTIntersectingCardWith hU]
    refine (maxLTIntersectingCardWith_le_maxCodeCard k U htl).trans_eq ?_
    exact maxCodeCard_eq_of_card_eq_of_finrank_eq rfl (by simp [hU]) ℓ (2 * (ℓ - t))
  · rw [maxLTIntersectingCard_eq_zero_of_lt (Nat.lt_of_not_le hu)]
    exact Nat.zero_le _

/-- Specialized Grassmannian upper bound for `t = ℓ - 1` (`1 ≤ ℓ`):
`maxLTIntersectingCardWith F V k U ℓ (ℓ - 1) ≤ qBinom (Nat.card F) (Module.finrank F U) ℓ`. -/
theorem maxLTIntersectingCardWith_le_qBinom (k : ℕ) (U : Submodule F V) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    maxLTIntersectingCardWith F V k U ℓ (ℓ - 1) ≤
      qBinom (Nat.card F) (Module.finrank F U) ℓ := by
  have hle := maxLTIntersectingCardWith_le_maxCodeCard (F := F) (V := V) k U
    (ℓ := ℓ) (t := ℓ - 1) (Nat.sub_add_cancel hℓ).le
  have hsub : 2 * (ℓ - (ℓ - 1)) = 2 := by omega
  rw [hsub, maxCodeCard_eq_qBinom_of_le_two F U ℓ le_rfl] at hle
  exact hle

/-- Specialized Grassmannian upper bound for `t = ℓ - 1` (`1 ≤ ℓ`):
`maxLTIntersectingCard F V k u ℓ (ℓ - 1) ≤ qBinom (Nat.card F) u ℓ`. -/
theorem maxLTIntersectingCard_le_qBinom (k u : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    maxLTIntersectingCard F V k u ℓ (ℓ - 1) ≤ qBinom (Nat.card F) u ℓ := by
  have hle := maxLTIntersectingCard_le_maxCodeCard (F := F) (V := V) k u
    (ℓ := ℓ) (t := ℓ - 1) (Nat.sub_add_cancel hℓ).le
  have hsub : 2 * (ℓ - (ℓ - 1)) = 2 := by omega
  rw [hsub, maxCodeCard_eq_qBinom_of_le_two F (Fin u → F) ℓ le_rfl, Module.finrank_fin_fun] at hle
  exact hle

/-- In the boundary case `ℓ = k` and `t = k - 1` (with `1 ≤ k ≤ Module.finrank F U`), selecting all
`k`-dimensional subspaces contained in `U` achieves the upper bound
`maxLTIntersectingCardWith F V k U k (k - 1) = qBinom (Nat.card F) (Module.finrank F U) k`. -/
theorem maxLTIntersectingCardWith_eq_qBinom_of_eq_of_sub_one {k : ℕ} (U : Submodule F V)
    (hk : 1 ≤ k) (hku : k ≤ Module.finrank F U) :
    maxLTIntersectingCardWith F V k U k (k - 1) = qBinom (Nat.card F) (Module.finrank F U) k := by
  refine le_antisymm (maxLTIntersectingCardWith_le_qBinom k U hk) ?_
  have hpos : 0 < qBinom (Nat.card F) (Module.finrank F U) k := Nat.qBinom_pos (Nat.card F) hku
  let S : Set (Submodule F V) := {W : Submodule F V | W ≤ U ∧ Module.finrank F W = k}
  have hS : IsLTIntersectingSet k U k (k - 1) S := by
    rw [isLTIntersectingSet_iff]
    refine ⟨fun W hW ↦ ?_, fun W₁ h₁ W₂ h₂ hne ↦ ?_⟩
    · rw [mem_omegaSubspace_iff, inf_eq_left.mpr hW.1, hW.2]
      exact ⟨inferInstance, rfl, le_rfl⟩
    · have hlt : W₁ ⊓ W₂ < W₁ := by
        refine lt_of_le_of_ne inf_le_left fun heq ↦ hne ?_
        have hle : W₁ ≤ W₂ := heq.symm.le.trans inf_le_right
        exact Submodule.eq_of_le_of_finrank_eq hle (h₁.2.trans h₂.2.symm)
      have hfin_lt : Module.finrank F ↥(W₁ ⊓ W₂) < k :=
        h₁.2 ▸ Submodule.finrank_lt_finrank_of_lt hlt
      omega
  have hncard : S.ncard = qBinom (Nat.card F) (Module.finrank F U) k := by
    rw [Set.ncard_def, ← Submodule.natCard_le_and_finrank_eq U k]
    rfl
  exact hncard ▸ hS.ncard_le_maxLTIntersectingCardWith

/-- In the boundary case `ℓ = k` and `t = k - 1` (with `1 ≤ k ≤ u ≤ Module.finrank F V`),
`maxLTIntersectingCard F V k u k (k - 1) = qBinom (Nat.card F) u k`. -/
theorem maxLTIntersectingCard_eq_qBinom_of_eq_of_sub_one {k u : ℕ}
    (hk : 1 ≤ k) (hku : k ≤ u) (hun : u ≤ Module.finrank F V) :
    maxLTIntersectingCard F V k u k (k - 1) = qBinom (Nat.card F) u k := by
  have hu_top : u ≤ Module.finrank F (⊤ : Submodule F V) := by simpa using hun
  obtain ⟨U, -, hU⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F V) hu_top
  rw [maxLTIntersectingCard_eq_maxLTIntersectingCardWith hU,
    maxLTIntersectingCardWith_eq_qBinom_of_eq_of_sub_one U hk (hU.symm ▸ hku), hU]

end UpperBoundAndSpecialCases

end LTIntersectingSets

/-! ### 3. Section 2.2 Specializations: $q$-Johnson Graphs and Distance Powers -/

section GrassmannChromaticBounds

/-- **Brooks' theorem — degree upper bound**: for any finite simple graph `G`,
`G.chromaticNumber ≤ (G.maxDegree + 1 : ℕ)`. -/
theorem brooks_chromaticNumber_le_maxDegree_add_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.chromaticNumber ≤ (G.maxDegree + 1 : ℕ) :=
  SimpleGraph.chromaticNumber_le_maxDegree_add_one_of_finite G

/-- **Brooks' theorem — equality characterization**: for any finite connected simple
graph `G`, `G.chromaticNumber = (G.maxDegree + 1 : ℕ)` if and only if `G` is complete (`⊤`) or an
odd cycle (`cycleGraph (2 * m + 1)`, `1 ≤ m`). -/
theorem brooks_chromaticNumber_eq_maxDegree_add_one_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    G.chromaticNumber = (G.maxDegree + 1 : ℕ) ↔
      G = ⊤ ∨ ∃ m, 1 ≤ m ∧ Nonempty (G ≃g SimpleGraph.cycleGraph (2 * m + 1)) :=
  SimpleGraph.chromaticNumber_eq_maxDegree_add_one_iff hconn

/-- **Brooks bound for $q$-Johnson graphs**: for an `n`-dimensional vector space `V` over a finite
field `F` of order `q := Nat.card F` and `2 ≤ k ≤ n - 2`, the chromatic number of
`SimpleGraph.grassmannGraph F V k` is at most `q * qBinom q k 1 * qBinom q (n - k) 1`. -/
theorem chromaticNumber_grassmannGraph_le_brooks_of_finrank_eq
    (F V : Type*) [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {n k : ℕ} (hn : Module.finrank F V = n) (hk : 2 ≤ k) (hkn : k ≤ n - 2) :
    (SimpleGraph.grassmannGraph F V k).chromaticNumber ≤
      (Nat.card F * qBinom (Nat.card F) k 1 * qBinom (Nat.card F) (n - k) 1 : ℕ) := by
  rw [← hn]
  exact SimpleGraph.chromaticNumber_grassmannGraph_le_brooks hk (by omega)

/-- **D'haeseleer--Taranchuk (2026) chromatic bound**: for an `n`-dimensional vector space `V`
over a finite field `F` of order `q := Nat.card F` and `1 ≤ k ≤ n`,
`(SimpleGraph.grassmannGraph F V k).chromaticNumber ≤ qBinom q n 1`. -/
theorem chromaticNumber_grassmannGraph_le_qBinom_one_of_finrank_eq
    (F V : Type*) [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {n k : ℕ} (hn : Module.finrank F V = n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (SimpleGraph.grassmannGraph F V k).chromaticNumber ≤ (qBinom (Nat.card F) n 1 : ℕ) := by
  rw [← hn]
  exact SimpleGraph.chromaticNumber_grassmannGraph_le_qBinom_one hk (hn.symm ▸ hkn)

/-- **Brooks bound for powers of $q$-Johnson graphs**: for an `n`-dimensional vector space `V`
over a finite field `F` of order `q := Nat.card F` and `1 ≤ s < min k (n - k)`,
`((SimpleGraph.grassmannGraph F V k).graphPower s).chromaticNumber` is at most the regularity degree
`∑ i ∈ Finset.Icc 1 s, q ^ (i ^ 2) * qBinom q k (k - i) * qBinom q (n - k) i`. -/
theorem chromaticNumber_grassmannGraph_graphPower_le_degree_of_finrank_eq
    (F V : Type*) [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {n k s : ℕ} (hn : Module.finrank F V = n) (hs : 1 ≤ s) (hsk : s < min k (n - k)) :
    ((SimpleGraph.grassmannGraph F V k).graphPower s).chromaticNumber ≤
      (∑ i ∈ Finset.Icc 1 s,
        Nat.card F ^ (i ^ 2) * qBinom (Nat.card F) k (k - i) *
          qBinom (Nat.card F) (n - k) i : ℕ) := by
  rw [← hn]
  exact SimpleGraph.chromaticNumber_grassmannGraph_graphPower_le_degree hs (hn.symm ▸ hsk)

/-- **D'haeseleer, Pavese, Santonastaso, and Taranchuk (2026) asymptotic chromatic bounds**:
for `1 ≤ s` and `ε > 0`, there exists `N` (independent of `q`, `F`, `V`, `k`) such that for all
`n ≥ N`, `s < min k (n - k)`, and every `n`-dimensional space `V` over a finite field `F`,
`qBinom q (max k (n - k) + s) s ≤ χ(J_q(V, k)^s)` and
`χ(J_q(V, k)^s) ≤ (1 + ε) * n ^ s * qBinom q (max k (n - k) + s) s`. -/
theorem chromaticNumber_grassmannGraph_graphPower_bound_asymptotic
    {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ, s < min k (n - k) →
      ∀ (F V : Type*), [Field F] → [Finite F] → [AddCommGroup V] → [Module F V] →
        Module.finrank F V = n →
        qBinom (Nat.card F) (max k (n - k) + s) s ≤
            ((SimpleGraph.grassmannGraph F V k).graphPower s).chromaticNumber.toNat ∧
          (((SimpleGraph.grassmannGraph F V k).graphPower s).chromaticNumber.toNat : ℝ) ≤
            (1 + ε) * (n : ℝ) ^ s * qBinom (Nat.card F) (max k (n - k) + s) s := by
  cases s with
  | zero => exact absurd hs (by decide)
  | succ m =>
    exact SimpleGraph.chromaticNumber_grassmannGraph_graphPower_asymptotic_bounds (m + 1) hε

/-- **Fixed-parameter $\Theta(q^{s \max(k, n - k)})$ chromatic order**:
for fixed `n, k, s` with `1 ≤ s < min k (n - k)`, there exist `0 < c₁ ≤ c₂` independent of `F` and
`V` such that `c₁ * q ^ (s * max k (n - k)) ≤ χ(J_q(V, k)^s) ≤ c₂ * q ^ (s * max k (n - k))`
for every `n`-dimensional space `V` over a finite field `F` of cardinality `q`. -/
theorem chromaticNumber_grassmannGraph_graphPower_asymptotic_theta
    {n k s : ℕ} (hs : 1 ≤ s) (hsk : s < min k (n - k)) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ (F V : Type*), [Field F] → [Finite F] → [AddCommGroup V] → [Module F V] →
        Module.finrank F V = n →
        c₁ * (Nat.card F : ℝ) ^ (s * max k (n - k)) ≤
            ((SimpleGraph.grassmannGraph F V k).graphPower s).chromaticNumber.toNat ∧
          (((SimpleGraph.grassmannGraph F V k).graphPower s).chromaticNumber.toNat : ℝ) ≤
            c₂ * (Nat.card F : ℝ) ^ (s * max k (n - k)) := by
  cases s with
  | zero => exact absurd hs (by decide)
  | succ m => exact SimpleGraph.chromaticNumber_grassmannGraph_graphPower_theta hsk

end GrassmannChromaticBounds

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses on `ZMod 2` -/

section ConcreteWitnesses

/-- Concrete extremal witness on `Fin 3 → ZMod 2`:
`maxLTIntersectingCard (ZMod 2) (Fin 3 → ZMod 2) 2 2 2 1 = 1`. -/
theorem maxLTIntersectingCard_zmod_two_fin_three_two_two_two_one :
    maxLTIntersectingCard (ZMod 2) (Fin 3 → ZMod 2) 2 2 2 1 = 1 := by
  have h := maxLTIntersectingCard_eq_qBinom_of_eq_of_sub_one
    (F := ZMod 2) (V := Fin 3 → ZMod 2) (k := 2) (u := 2)
    (by decide) (by decide) (by simp)
  simpa [Nat.card_zmod] using h

private lemma finrank_span_pair_of_ne {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {a b : V} (ha : a ≠ 0) (hb : b ∉ Submodule.span F {a}) :
    Module.finrank F (Submodule.span F ({a, b} : Set V)) = 2 := by
  have hli : LinearIndependent F ![a, b] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c 0 • a + c 1 • b = 0 := by simpa [Fin.sum_univ_two] using hc
    have hc1 : c 1 = 0 := by
      by_contra h1
      have hba : b = (-((c 1)⁻¹ * c 0)) • a := by
        have h1' : c 1 • b = -(c 0 • a) := eq_neg_of_add_eq_zero_right hsum
        rw [← one_smul F b, ← inv_mul_cancel₀ h1, mul_smul, h1', smul_neg, smul_smul, neg_smul]
      exact hb (hba ▸ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton a)))
    have hc0 : c 0 = 0 := by
      have hc0a : c 0 • a = 0 := by simpa [hc1] using hsum
      exact (smul_eq_zero.mp hc0a).resolve_right ha
    intro i
    fin_cases i <;> assumption
  have hrange : Set.range ![a, b] = ({a, b} : Set V) := by
    ext x
    simp [or_comm]
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]

private lemma span_pair_coord_eq_zero {F : Type*} [Field F] {n : ℕ}
    {a b : Fin n → F} {j : Fin n} (ha : a j = 0) (hb : b j = 0)
    {x : Fin n → F} (hx : x ∈ Submodule.span F ({a, b} : Set (Fin n → F))) :
    x j = 0 := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    rcases hz with rfl | rfl <;> assumption
  | zero => rfl
  | add _ _ _ _ hu hv => simp [hu, hv]
  | smul c _ _ hu => simp [hu]

/-- Concrete witness for `omegaSubspace` in `Fin 4 → ZMod 2`: for `U = span {e₀, e₁}`,
`W = span {e₀, e₂}` belongs to `omegaSubspace 2 U 1`, whereas `W' = span {e₂, e₃}` does not. -/
theorem omegaSubspace_zmod_two_fin_four_witness :
    let e0 : Fin 4 → ZMod 2 := Pi.single 0 1
    let e1 : Fin 4 → ZMod 2 := Pi.single 1 1
    let e2 : Fin 4 → ZMod 2 := Pi.single 2 1
    let e3 : Fin 4 → ZMod 2 := Pi.single 3 1
    let U : Submodule (ZMod 2) (Fin 4 → ZMod 2) := Submodule.span (ZMod 2) {e0, e1}
    let W : Submodule (ZMod 2) (Fin 4 → ZMod 2) := Submodule.span (ZMod 2) {e0, e2}
    let W' : Submodule (ZMod 2) (Fin 4 → ZMod 2) := Submodule.span (ZMod 2) {e2, e3}
    Module.finrank (ZMod 2) U = 2 ∧ W ∈ omegaSubspace 2 U 1 ∧ W' ∉ omegaSubspace 2 U 1 := by
  let e0 : Fin 4 → ZMod 2 := Pi.single 0 1
  let e1 : Fin 4 → ZMod 2 := Pi.single 1 1
  let e2 : Fin 4 → ZMod 2 := Pi.single 2 1
  let e3 : Fin 4 → ZMod 2 := Pi.single 3 1
  let U : Submodule (ZMod 2) (Fin 4 → ZMod 2) := Submodule.span (ZMod 2) {e0, e1}
  let W : Submodule (ZMod 2) (Fin 4 → ZMod 2) := Submodule.span (ZMod 2) {e0, e2}
  let W' : Submodule (ZMod 2) (Fin 4 → ZMod 2) := Submodule.span (ZMod 2) {e2, e3}
  have he0 : e0 ≠ 0 := fun h ↦ by have := congrFun h 0; simp [e0] at this
  have he2 : e2 ≠ 0 := fun h ↦ by have := congrFun h 2; simp [e2] at this
  have he1_notin : e1 ∉ Submodule.span (ZMod 2) {e0} := fun h ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
    have := congrFun hc 1
    simp [e0, e1] at this
  have he2_notin : e2 ∉ Submodule.span (ZMod 2) {e0} := fun h ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
    have := congrFun hc 2
    simp [e0, e2] at this
  have he3_notin : e3 ∉ Submodule.span (ZMod 2) {e2} := fun h ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
    have := congrFun hc 3
    simp [e2, e3] at this
  have hU_dim : Module.finrank (ZMod 2) U = 2 := finrank_span_pair_of_ne he0 he1_notin
  have hW_dim : Module.finrank (ZMod 2) W = 2 := finrank_span_pair_of_ne he0 he2_notin
  have hW'_dim : Module.finrank (ZMod 2) W' = 2 := finrank_span_pair_of_ne he2 he3_notin
  have he0_WU : e0 ∈ W ⊓ U :=
    ⟨Submodule.subset_span (Set.mem_insert e0 _), Submodule.subset_span (Set.mem_insert e0 _)⟩
  have hWU_pos : 1 ≤ Module.finrank (ZMod 2) ↥(W ⊓ U) := by
    have hle : Submodule.span (ZMod 2) {e0} ≤ W ⊓ U :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he0_WU)
    have hfin := Submodule.finrank_mono hle
    rwa [finrank_span_singleton he0] at hfin
  have hdisj : W' ⊓ U = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x ⟨hxW', hxU⟩
    have hx0 : x 0 = 0 := span_pair_coord_eq_zero (by simp [e2]) (by simp [e3]) hxW'
    have hx1 : x 1 = 0 := span_pair_coord_eq_zero (by simp [e2]) (by simp [e3]) hxW'
    have hx2 : x 2 = 0 := span_pair_coord_eq_zero (by simp [e0]) (by simp [e1]) hxU
    have hx3 : x 3 = 0 := span_pair_coord_eq_zero (by simp [e0]) (by simp [e1]) hxU
    ext i
    fin_cases i <;> assumption
  refine ⟨hU_dim, mem_omegaSubspace_iff.mpr ⟨inferInstance, hW_dim, hWU_pos⟩, ?_⟩
  rw [mem_omegaSubspace_iff, hdisj, finrank_bot]
  rintro ⟨_, _, h⟩
  omega

/-- Concrete flag and Schubert code witness in `Fin 4 → ZMod 2`: for `U = span {e₀, e₁}` and
`W = span {e₀, e₂}`, there exists a complete flag `Fl` through `U` and a strictly increasing
condition `d` with `(d 0).1 = 1` and `(d 1).1 = 3` such that `{W}` is a Schubert code in
`schubertVariety Fl d`. -/
theorem exists_isFlag_schubertCode_zmod_two_fin_four :
    let e0 : Fin 4 → ZMod 2 := Pi.single 0 1
    let e2 : Fin 4 → ZMod 2 := Pi.single 2 1
    let W : Submodule (ZMod 2) (Fin 4 → ZMod 2) := Submodule.span (ZMod 2) {e0, e2}
    ∃ (Fl : Fin 4 → Submodule (ZMod 2) (Fin 4 → ZMod 2)) (d : Fin 2 → Fin 4),
      IsFlag 4 Fl ∧ StrictMono d ∧ (d 0).1 = 1 ∧ (d 1).1 = 3 ∧ IsSchubertCode Fl d {W} := by
  let e0 : Fin 4 → ZMod 2 := Pi.single 0 1
  let e1 : Fin 4 → ZMod 2 := Pi.single 1 1
  let e2 : Fin 4 → ZMod 2 := Pi.single 2 1
  let U : Submodule (ZMod 2) (Fin 4 → ZMod 2) := Submodule.span (ZMod 2) {e0, e1}
  let W : Submodule (ZMod 2) (Fin 4 → ZMod 2) := Submodule.span (ZMod 2) {e0, e2}
  obtain ⟨hU_dim, hW_mem, -⟩ := omegaSubspace_zmod_two_fin_four_witness
  have hfin : Module.finrank (ZMod 2) (Fin 4 → ZMod 2) = 4 := Module.finrank_fin_fun (ZMod 2)
  obtain ⟨Fl, hFl, -, d, hd_mono, hd_eq, heq⟩ := omegaSubspace_eq_schubertVariety
    (F := ZMod 2) (V := Fin 4 → ZMod 2) (k := 2) (u := 2) (ℓ := 1) (U := U)
    hU_dim (by decide) (by rw [hfin]; decide) (by decide) (by decide) (by rw [hfin]; decide)
  let Fl' : Fin 4 → Submodule (ZMod 2) (Fin 4 → ZMod 2) := Fl ∘ finCongr hfin.symm
  let d' : Fin 2 → Fin 4 := finCongr hfin ∘ d
  have hFl' : IsFlag 4 Fl' := by
    rw [isFlag_iff]
    refine ⟨fun i ↦ ?_, fun i j hij ↦ hFl.2.1 hij, fun _ ↦ ?_⟩
    · simpa [Fl'] using hFl.finrank_eq (finCongr hfin.symm i)
    · have hlast : finCongr hfin.symm ⟨4 - 1, by decide⟩ =
          ⟨Module.finrank (ZMod 2) (Fin 4 → ZMod 2) - 1, by omega⟩ := by
        ext; simp [hfin]
      dsimp only [Fl', Function.comp_apply]
      rw [hlast]
      exact hFl.2.2 (by omega)
  have hd'_mono : StrictMono d' := fun _ _ hij ↦ hd_mono hij
  refine ⟨Fl', d', hFl', hd'_mono, ?_, ?_, ?_⟩
  · simpa [d', hfin] using hd_eq 0
  · simpa [d', hfin] using hd_eq 1
  · rw [isSchubertCode_iff, Set.singleton_subset_iff, mem_schubertVariety_iff]
    have hW_sch : W ∈ schubertVariety Fl d := heq ▸ hW_mem
    rw [mem_schubertVariety_iff] at hW_sch
    refine ⟨inferInstance, hW_sch.2.1, fun i ↦ ?_⟩
    have hcancel : finCongr hfin.symm (finCongr hfin (d i)) = d i :=
      (finCongr hfin).symm_apply_apply (d i)
    change i.1 + 1 ≤ Module.finrank (ZMod 2)
      ↥(W ⊓ Fl (finCongr hfin.symm (finCongr hfin (d i))))
    rw [hcancel]
    exact hW_sch.2.2 i

/-- Concrete tight upper-bound witness with `ℓ < k` on `Fin 4 → ZMod 2`:
`maxLTIntersectingCard (ZMod 2) (Fin 4 → ZMod 2) 2 2 1 0 = 3 = qBinom 2 2 1`. -/
theorem maxLTIntersectingCard_zmod_two_fin_four_two_two_one_zero :
    maxLTIntersectingCard (ZMod 2) (Fin 4 → ZMod 2) 2 2 1 0 = 3 := by
  have hup : maxLTIntersectingCard (ZMod 2) (Fin 4 → ZMod 2) 2 2 1 0 ≤ 3 := by
    have h := maxLTIntersectingCard_le_qBinom
      (F := ZMod 2) (V := Fin 4 → ZMod 2) 2 2 (ℓ := 1) le_rfl
    rw [Nat.card_zmod, show qBinom 2 2 1 = 3 by decide] at h
    exact h
  refine le_antisymm hup ?_
  let e0 : Fin 4 → ZMod 2 := Pi.single 0 1
  let e1 : Fin 4 → ZMod 2 := Pi.single 1 1
  let e2 : Fin 4 → ZMod 2 := Pi.single 2 1
  let e3 : Fin 4 → ZMod 2 := Pi.single 3 1
  let U : Submodule (ZMod 2) (Fin 4 → ZMod 2) := Submodule.span (ZMod 2) {e0, e1}
  let W1 : Submodule (ZMod 2) (Fin 4 → ZMod 2) := Submodule.span (ZMod 2) {e0, e2}
  let W2 : Submodule (ZMod 2) (Fin 4 → ZMod 2) := Submodule.span (ZMod 2) {e1, e3}
  let W3 : Submodule (ZMod 2) (Fin 4 → ZMod 2) := Submodule.span (ZMod 2) {e0 + e1, e2 + e3}
  have he0 : e0 ≠ 0 := fun h ↦ by have := congrFun h 0; simp [e0] at this
  have he1 : e1 ≠ 0 := fun h ↦ by have := congrFun h 1; simp [e1] at this
  have he01 : e0 + e1 ≠ 0 := fun h ↦ by have := congrFun h 0; simp [e0, e1] at this
  have hU_dim : Module.finrank (ZMod 2) U = 2 := by
    refine finrank_span_pair_of_ne he0 fun h ↦ ?_
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
    have := congrFun hc 1
    simp [e0, e1] at this
  have hW1_dim : Module.finrank (ZMod 2) W1 = 2 := by
    refine finrank_span_pair_of_ne he0 fun h ↦ ?_
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
    have := congrFun hc 2
    simp [e0, e2] at this
  have hW2_dim : Module.finrank (ZMod 2) W2 = 2 := by
    refine finrank_span_pair_of_ne he1 fun h ↦ ?_
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
    have := congrFun hc 3
    simp [e1, e3] at this
  have hW3_dim : Module.finrank (ZMod 2) W3 = 2 := by
    refine finrank_span_pair_of_ne he01 fun h ↦ ?_
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
    have := congrFun hc 2
    simp [e0, e1, e2, e3] at this
  have hmem_span_pair : ∀ (a b x : Fin 4 → ZMod 2),
      x ∈ Submodule.span (ZMod 2) {a, b} ↔ ∃ c d : ZMod 2, x = c • a + d • b := by
    intro a b x
    rw [Set.pair_comm, Submodule.mem_span_insert]
    constructor
    · rintro ⟨d, z, hz, rfl⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
      exact ⟨c, d, add_comm _ _⟩
    · rintro ⟨c, d, rfl⟩
      exact ⟨d, c • a, Submodule.mem_span_singleton.mpr ⟨c, rfl⟩, add_comm _ _⟩
  have h12 : W1 ⊓ W2 = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x ⟨hx1, hx2⟩
    obtain ⟨a, b, hx1'⟩ := (hmem_span_pair e0 e2 x).mp hx1
    obtain ⟨c, d, hx2'⟩ := (hmem_span_pair e1 e3 x).mp hx2
    have hcd := hx1'.symm.trans hx2'
    have ha : a = 0 := by simpa [e0, e1, e2, e3] using congrFun hcd 0
    have hb : b = 0 := by simpa [e0, e1, e2, e3] using congrFun hcd 2
    rw [hx1', ha, hb, zero_smul, zero_smul, add_zero]
  have h13 : W1 ⊓ W3 = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x ⟨hx1, hx3⟩
    obtain ⟨a, b, hx1'⟩ := (hmem_span_pair e0 e2 x).mp hx1
    obtain ⟨c, d, hx3'⟩ := (hmem_span_pair (e0 + e1) (e2 + e3) x).mp hx3
    have hcd := hx1'.symm.trans hx3'
    have hc : c = 0 := by simpa [e0, e1, e2, e3] using (congrFun hcd 1).symm
    have hd : d = 0 := by simpa [e0, e1, e2, e3] using (congrFun hcd 3).symm
    rw [hx3', hc, hd, zero_smul, zero_smul, add_zero]
  have h23 : W2 ⊓ W3 = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x ⟨hx2, hx3⟩
    obtain ⟨a, b, hx2'⟩ := (hmem_span_pair e1 e3 x).mp hx2
    obtain ⟨c, d, hx3'⟩ := (hmem_span_pair (e0 + e1) (e2 + e3) x).mp hx3
    have hcd := hx2'.symm.trans hx3'
    have hc : c = 0 := by simpa [e0, e1, e2, e3] using (congrFun hcd 0).symm
    have hd : d = 0 := by simpa [e0, e1, e2, e3] using (congrFun hcd 2).symm
    rw [hx3', hc, hd, zero_smul, zero_smul, add_zero]
  have hne12 : W1 ≠ W2 := fun h ↦ by
    have : e0 ∈ W2 := h ▸ Submodule.subset_span (Set.mem_insert e0 _)
    exact he0 ((Submodule.eq_bot_iff _).mp h12 e0
      ⟨Submodule.subset_span (Set.mem_insert e0 _), this⟩)
  have hne13 : W1 ≠ W3 := fun h ↦ by
    have : e0 ∈ W3 := h ▸ Submodule.subset_span (Set.mem_insert e0 _)
    exact he0 ((Submodule.eq_bot_iff _).mp h13 e0
      ⟨Submodule.subset_span (Set.mem_insert e0 _), this⟩)
  have hne23 : W2 ≠ W3 := fun h ↦ by
    have : e1 ∈ W3 := h ▸ Submodule.subset_span (Set.mem_insert e1 _)
    exact he1 ((Submodule.eq_bot_iff _).mp h23 e1
      ⟨Submodule.subset_span (Set.mem_insert e1 _), this⟩)
  let S : Set (Submodule (ZMod 2) (Fin 4 → ZMod 2)) := {W1, W2, W3}
  have hS : IsLTIntersectingSet 2 U 1 0 S := by
    rw [isLTIntersectingSet_iff]
    refine ⟨fun W hW ↦ ?_, fun A hA B hB hne ↦ ?_⟩
    · rcases hW with rfl | rfl | rfl
      · rw [mem_omegaSubspace_iff]
        refine ⟨inferInstance, hW1_dim, ?_⟩
        have hle : Submodule.span (ZMod 2) {e0} ≤ W1 ⊓ U := Submodule.span_le.mpr
          (Set.singleton_subset_iff.mpr ⟨Submodule.subset_span (Set.mem_insert e0 _),
            Submodule.subset_span (Set.mem_insert e0 _)⟩)
        have hfin := Submodule.finrank_mono hle
        rwa [finrank_span_singleton he0] at hfin
      · rw [mem_omegaSubspace_iff]
        refine ⟨inferInstance, hW2_dim, ?_⟩
        have hle : Submodule.span (ZMod 2) {e1} ≤ W2 ⊓ U := Submodule.span_le.mpr
          (Set.singleton_subset_iff.mpr ⟨Submodule.subset_span (Set.mem_insert e1 _),
            Submodule.subset_span (Set.mem_insert_of_mem e0 (Set.mem_singleton e1))⟩)
        have hfin := Submodule.finrank_mono hle
        rwa [finrank_span_singleton he1] at hfin
      · rw [mem_omegaSubspace_iff]
        refine ⟨inferInstance, hW3_dim, ?_⟩
        have hmemU : e0 + e1 ∈ U := U.add_mem
          (Submodule.subset_span (Set.mem_insert e0 _))
          (Submodule.subset_span (Set.mem_insert_of_mem e0 (Set.mem_singleton e1)))
        have hle : Submodule.span (ZMod 2) {e0 + e1} ≤ W3 ⊓ U := Submodule.span_le.mpr
          (Set.singleton_subset_iff.mpr ⟨Submodule.subset_span (Set.mem_insert (e0 + e1) _), hmemU⟩)
        have hfin := Submodule.finrank_mono hle
        rwa [finrank_span_singleton he01] at hfin
    · rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
      · exact absurd rfl hne
      · rw [h12, finrank_bot]
      · rw [h13, finrank_bot]
      · rw [inf_comm, h12, finrank_bot]
      · exact absurd rfl hne
      · rw [h23, finrank_bot]
      · rw [inf_comm, h13, finrank_bot]
      · rw [inf_comm, h23, finrank_bot]
      · exact absurd rfl hne
  have hcardS : S.ncard = 3 := by
    have hnot1 : W1 ∉ ({W2, W3} : Set _) := by
      simp [Set.mem_insert_iff, Set.mem_singleton_iff, hne12, hne13]
    rw [Set.ncard_insert_of_notMem hnot1 (Set.toFinite _), Set.ncard_pair hne23]
  rw [maxLTIntersectingCard_eq_maxLTIntersectingCardWith hU_dim]
  exact hcardS ▸ hS.ncard_le_maxLTIntersectingCardWith

end ConcreteWitnesses

end Papers.arxiv_2607_07479
