module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huynh Viet Khanh, Vo Hoang Thanh, "Matrix
   generators for the unit groups of $L_K(1,d)$", arXiv:2607.10351v1,
   https://arxiv.org/abs/2607.10351v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LeavittPathAlgebra.Basic.BaseChange
public import Papers.arxiv_2607_10351.LeafSets

/-!
# Lopatkin--Nam Normal-Form Basis of $L_R(1, d)$

This module formalizes the Lopatkin--Nam normal-form basis $\mathcal{B}_d$ of the Leavitt algebra
$L_R(1, d)$ for $d \ge 2$ and the resulting injectivity of coefficient base-change homomorphisms,
used in Section 5 of Huynh Viet Khanh and Vo Hoang Thanh, *Matrix generators for the unit groups
of $L_K(1,d)$* (`arXiv:2607.10351v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_10351.IsLopatkinNamPair`,
  `Papers.arxiv_2607_10351.lopatkinNamMonomial`: normal-form word pairs $(\alpha, \beta)$ not
  both ending in the distinguished petal $0$, and their monomials $\alpha \beta^* \in L_R(1, d)$.
* `Papers.arxiv_2607_10351.span_lopatkinNamMonomial_eq_top`: the normal-form monomials
  $\mathcal{B}_d$ span $L_R(1, d)$ over every commutative ring $R$ for $2 \le d$.
* `Papers.arxiv_2607_10351.linearIndependent_lopatkinNamMonomial`: $R$-linear independence of
  $\mathcal{B}_d$ over every nontrivial commutative ring $R$ for $2 \le d$.
* `Papers.arxiv_2607_10351.lopatkinNamBasis`: the $K$-vector space basis $\mathcal{B}_d$ of
  $L_K(1, d)$ for every field $K$ and $2 \le d$.
* `Papers.arxiv_2607_10351.mapRingHom_roseQuiver_injective`: injectivity of the base-change
  ring homomorphism $L_R(1, d) \to L_S(1, d)$ induced by an injective ring homomorphism $R \to S$.
* `Papers.arxiv_2607_10351.witness_lopatkinNamBasis`: non-vacuity witness instantiating
  `IsLopatkinNamPair` (positively and negatively) and `lopatkinNamBasis` over $\mathbb{Q}$.

## Source correspondence

* Normal-form basis $\mathcal{B}_d$ and base-change injectivity used in Section 5
  (`sec:finite-generation`, `lem:coefficient-descent`) of `arXiv:2607.10351v1`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open TauCeti TauCeti.LeavittPathAlgebra

namespace Papers.arxiv_2607_10351

/-! ### Lopatkin--Nam normal-form pairs and monomials -/

/-- A pair of words `(u, v)` in `{0, ..., d-1}^*` is in Lopatkin--Nam normal form with respect
to the distinguished petal `0 : Fin d` if `u` and `v` do not both end in `0`. -/
def IsLopatkinNamPair (d : ℕ) (p : Word d × Word d) : Prop :=
  ∀ h0 : 0 < d, p.1.getLast? ≠ some ⟨0, h0⟩ ∨ p.2.getLast? ≠ some ⟨0, h0⟩

theorem isLopatkinNamPair_def (d : ℕ) (p : Word d × Word d) :
    IsLopatkinNamPair d p =
      (∀ h0 : 0 < d, p.1.getLast? ≠ some ⟨0, h0⟩ ∨ p.2.getLast? ≠ some ⟨0, h0⟩) := by
  rw [IsLopatkinNamPair]

@[simp]
theorem isLopatkinNamPair_iff {d : ℕ} (h0 : 0 < d) {p : Word d × Word d} :
    IsLopatkinNamPair d p ↔ p.1.getLast? ≠ some ⟨0, h0⟩ ∨ p.2.getLast? ≠ some ⟨0, h0⟩ :=
  ⟨fun h ↦ h h0, fun h _ ↦ h⟩

@[simp]
theorem isLopatkinNamPair_nil_left (d : ℕ) (v : Word d) :
    IsLopatkinNamPair d ([], v) :=
  fun _ ↦ Or.inl (by simp)

@[simp]
theorem isLopatkinNamPair_nil_right (d : ℕ) (u : Word d) :
    IsLopatkinNamPair d (u, []) :=
  fun _ ↦ Or.inr (by simp)

/-- The Lopatkin--Nam normal-form monomial $\alpha \beta^* \in L_R(1, d)$ attached to a
Lopatkin--Nam pair $p = (\alpha, \beta)$. -/
noncomputable def lopatkinNamMonomial (R : Type*) [CommRing R] (d : ℕ)
    (p : {p : Word d × Word d // IsLopatkinNamPair d p}) : leavittAlgebra R d :=
  realWord R d p.1.1 * ghostWord R d p.1.2

theorem lopatkinNamMonomial_def (R : Type*) [CommRing R] (d : ℕ)
    (p : {p : Word d × Word d // IsLopatkinNamPair d p}) :
    lopatkinNamMonomial R d p = realWord R d p.1.1 * ghostWord R d p.1.2 := by
  rw [lopatkinNamMonomial]

@[simp]
theorem lopatkinNamMonomial_apply (R : Type*) [CommRing R] (d : ℕ)
    (p : {p : Word d × Word d // IsLopatkinNamPair d p}) :
    lopatkinNamMonomial R d p = realWord R d p.1.1 * ghostWord R d p.1.2 := by
  rw [lopatkinNamMonomial]

/-! ### Spanning property -/

private theorem exists_snoc_of_getLast?_eq_some {α : Type*} {l : List α} {a : α}
    (h : l.getLast? = some a) : ∃ l' : List α, l = l' ++ [a] := by
  induction l using List.reverseRecOn with
  | nil => simp only [List.getLast?_nil, reduceCtorEq] at h
  | append_singleton l' x _ =>
    rw [List.getLast?_concat, Option.some.injEq] at h
    exact ⟨l', by rw [h]⟩

private theorem getLast?_eq_getElem_last {α : Type*} (l : List α) (h : l.length - 1 < l.length) :
    l.getLast? = some l[l.length - 1] := by
  induction l using List.reverseRecOn with
  | nil => simp only [List.length_nil, zero_tsub, lt_self_iff_false] at h
  | append_singleton l' x _ =>
    rw [List.getLast?_concat]
    simp

private theorem realWord_mul_ghostWord_mem_span_lopatkinNam (R : Type*) [CommRing R]
    {d : ℕ} (hd : 2 ≤ d) :
    ∀ (n : ℕ) (u v : Word d), u.length + v.length ≤ n →
      realWord R d u * ghostWord R d v ∈
        Submodule.span R (Set.range (lopatkinNamMonomial R d)) := by
  have _ : NeZero d := ⟨by omega⟩
  have h0 : 0 < d := by omega
  let e0 : Fin d := ⟨0, h0⟩
  intro n
  induction n with
  | zero =>
    intro u v hlen
    have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hv : v = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hu hv
    exact Submodule.subset_span ⟨⟨([], []), isLopatkinNamPair_nil_left d []⟩, rfl⟩
  | succ n ih =>
    intro u v hlen
    by_cases hp : IsLopatkinNamPair d (u, v)
    · exact Submodule.subset_span ⟨⟨(u, v), hp⟩, rfl⟩
    · rw [isLopatkinNamPair_iff h0, not_or, not_ne_iff, not_ne_iff] at hp
      obtain ⟨hu_last, hv_last⟩ := hp
      obtain ⟨u', rfl⟩ := exists_snoc_of_getLast?_eq_some hu_last
      obtain ⟨v', rfl⟩ := exists_snoc_of_getLast?_eq_some hv_last
      have hsum := sum_rose_ghostArrow_mul_realArrow R d
      have hsplit : realWord R d [e0] * ghostWord R d [e0] =
          1 - ∑ i ∈ Finset.univ.erase e0, realWord R d [i] * ghostWord R d [i] := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e0)] at hsum
        simp only [realWord_singleton, ghostWord_singleton]
        exact eq_sub_of_add_eq hsum
      have hexpand : realWord R d (u' ++ [e0]) * ghostWord R d (v' ++ [e0]) =
          realWord R d u' * ghostWord R d v' -
            ∑ i ∈ Finset.univ.erase e0,
              realWord R d (u' ++ [i]) * ghostWord R d (v' ++ [i]) := by
        calc
          realWord R d (u' ++ [e0]) * ghostWord R d (v' ++ [e0])
              = realWord R d u' * (realWord R d [e0] * ghostWord R d [e0]) *
                  ghostWord R d v' := by
                rw [realWord_append, ghostWord_append]
                simp only [mul_assoc]
          _ = realWord R d u' *
                (1 - ∑ i ∈ Finset.univ.erase e0, realWord R d [i] * ghostWord R d [i]) *
                ghostWord R d v' := by rw [hsplit]
          _ = realWord R d u' * ghostWord R d v' -
                ∑ i ∈ Finset.univ.erase e0,
                  realWord R d (u' ++ [i]) * ghostWord R d (v' ++ [i]) := by
                rw [mul_sub, sub_mul, mul_one, Finset.mul_sum, Finset.sum_mul]
                congr 1
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [realWord_append, ghostWord_append]
                simp only [mul_assoc]
      rw [hexpand]
      refine Submodule.sub_mem _ (ih u' v' (by simp at hlen; omega))
        (Submodule.sum_mem _ fun i hi ↦ ?_)
      have hne : i ≠ e0 := Finset.ne_of_mem_erase hi
      have hpair : IsLopatkinNamPair d (u' ++ [i], v' ++ [i]) := by
        rw [isLopatkinNamPair_iff h0]
        left
        rw [List.getLast?_concat, ne_eq, Option.some.injEq]
        exact hne
      exact Submodule.subset_span ⟨⟨(u' ++ [i], v' ++ [i]), hpair⟩, rfl⟩

private theorem ghostPath_rose_eq_realWord (R : Type*) [CommRing R] (d : ℕ)
    {u v : RoseQuiver d} (p : _root_.Quiver.Path u v) :
    ∃ w : Word d, ghostPath R p = realWord R d w := by
  induction p with
  | nil =>
    cases u
    exact ⟨[], by simp [ghostPath_nil]⟩
  | @cons v w p e ih =>
    obtain ⟨w₀, hw₀⟩ := ih
    refine ⟨w₀ ++ [e], ?_⟩
    rw [ghostPath_cons, hw₀, realWord_append, realWord_singleton, RoseQuiver.petal_def]

private theorem realPath_rose_eq_ghostWord (R : Type*) [CommRing R] (d : ℕ)
    {u v : RoseQuiver d} (p : _root_.Quiver.Path u v) :
    ∃ w : Word d, realPath R p = ghostWord R d w := by
  induction p with
  | nil =>
    cases u
    exact ⟨[], by simp [realPath_nil]⟩
  | @cons v w p e ih =>
    obtain ⟨w₀, hw₀⟩ := ih
    refine ⟨w₀ ++ [e], ?_⟩
    rw [realPath_cons, hw₀, ghostWord_append, ghostWord_singleton, RoseQuiver.petal_def]

/-- The Lopatkin--Nam normal-form monomials $\mathcal{B}_d$ span $L_R(1, d)$ as an $R$-module
for every commutative ring $R$ and $2 \le d$. -/
theorem span_lopatkinNamMonomial_eq_top (R : Type*) [CommRing R] {d : ℕ} (hd : 2 ≤ d) :
    Submodule.span R (Set.range (lopatkinNamMonomial R d)) = ⊤ := by
  rw [eq_top_iff, ← span_ghostMonomialSet R (RoseQuiver d), Submodule.span_le]
  rintro z hz
  obtain ⟨u, v, w, μ, ν, rfl⟩ := (mem_ghostMonomialSet_iff R (RoseQuiver d)).mp hz
  obtain ⟨u', hu'⟩ := ghostPath_rose_eq_realWord R d μ
  obtain ⟨v', hv'⟩ := realPath_rose_eq_ghostWord R d ν
  rw [hu', hv']
  exact realWord_mul_ghostWord_mem_span_lopatkinNam R hd (u'.length + v'.length) u' v' le_rfl

/-! ### Linear independence and vector-space basis -/

private theorem lopatkinNam_right_mul_key (R : Type*) [CommRing R] {d M : ℕ} (hd : 2 ≤ d)
    {u₀ v₀ u v : Word d} (hp : IsLopatkinNamPair d (u, v))
    (hmin : v₀.length ≤ v.length) (hmax : v.length < M) :
    let e0 : Fin d := ⟨0, by omega⟩
    let e1 : Fin d := ⟨1, by omega⟩
    let t : Word d := v₀ ++ List.replicate M e0 ++ [e1]
    (ghostWord R d v * realWord R d t = 0) ∨
      (∃ w : Word d,
        ghostWord R d v * realWord R d t = realWord R d w ∧
        (u ++ w = u₀ ++ List.replicate M e0 ++ [e1] ↔ u = u₀ ∧ v = v₀)) := by
  intro e0 e1 t
  have h0 : 0 < d := by omega
  by_cases hvpref : v <+: t
  · right
    obtain ⟨w, hw⟩ := hvpref
    refine ⟨w, ?_, ?_⟩
    · rw [← hw, ghostWord_mul_realWord_of_prefix_left]
    · constructor
      · intro huw
        have hv_le : v.length ≤ v₀.length + M := by omega
        have hv_pref_rep : v <+: v₀ ++ List.replicate M e0 := by
          refine List.prefix_iff_getElem.mpr ⟨by simpa using hv_le, fun i hi ↦ ?_⟩
          have hi_t : i < t.length := by simp [t]; omega
          have hi_vw : i < (v ++ w).length := by rw [hw]; exact hi_t
          have h1 := congrArg (fun l : Word d ↦ l[i]?) hw
          rw [List.getElem?_eq_getElem hi_vw, List.getElem?_eq_getElem hi_t,
            List.getElem_append_left hi, Option.some.injEq] at h1
          have hi_rep : i < (v₀ ++ List.replicate M e0).length := by simp; omega
          have h2 : t[i] = (v₀ ++ List.replicate M e0)[i] :=
            List.getElem_append_left hi_rep
          rw [h1, h2]
        let k : ℕ := v.length - v₀.length
        have hk_le : k ≤ M := by omega
        have hv_eq : v = v₀ ++ List.replicate k e0 := by
          apply List.ext_getElem
          · simp [k]; omega
          · intro i hi₁ hi₂
            have hget := hv_pref_rep.getElem hi₁
            rw [hget]
            by_cases hiv₀ : i < v₀.length
            · simp [List.getElem_append_left hiv₀]
            · rw [List.getElem_append_right (Nat.le_of_not_gt hiv₀),
                List.getElem_append_right (Nat.le_of_not_gt hiv₀),
                List.getElem_replicate, List.getElem_replicate]
        have hw_eq : w = List.replicate (M - k) e0 ++ [e1] := by
          have hkM : k + (M - k) = M := Nat.add_sub_of_le hk_le
          have ht_eq : (v₀ ++ List.replicate k e0) ++ w =
              (v₀ ++ List.replicate k e0) ++ (List.replicate (M - k) e0 ++ [e1]) := by
            calc
              (v₀ ++ List.replicate k e0) ++ w = v ++ w := by rw [← hv_eq]
              _ = t := hw
              _ = v₀ ++ List.replicate (k + (M - k)) e0 ++ [e1] := by dsimp only [t]; rw [hkM]
              _ = (v₀ ++ List.replicate k e0) ++ (List.replicate (M - k) e0 ++ [e1]) := by
                rw [List.replicate_add, ← List.append_assoc, List.append_assoc]
          exact List.append_cancel_left ht_eq
        by_cases hk0 : k = 0
        · have hv_v0 : v = v₀ := by simp [hv_eq, hk0]
          have hw_w0 : w = List.replicate M e0 ++ [e1] := by simp [hw_eq, hk0]
          rw [hw_w0, ← List.append_assoc] at huw
          exact ⟨List.append_cancel_right (List.append_cancel_right huw), hv_v0⟩
        · exfalso
          have hk1 : 1 ≤ k := by omega
          have hk1' : k = (k - 1) + 1 := by omega
          have hv_snoc : v = (v₀ ++ List.replicate (k - 1) e0) ++ [e0] := by
            conv_lhs => rw [hv_eq, hk1']
            rw [List.replicate_add, List.replicate_one, ← List.append_assoc]
          have hv_last : v.getLast? = some e0 := by rw [hv_snoc]; simp
          have hu_not_last : u.getLast? ≠ some e0 :=
            ((isLopatkinNamPair_iff h0).mp hp).resolve_right (not_not.mpr hv_last)
          have hu_rep : u ++ List.replicate (M - k) e0 = u₀ ++ List.replicate M e0 := by
            rw [hw_eq, ← List.append_assoc] at huw
            exact List.append_cancel_right huw
          have hu_len : u.length = u₀.length + k := by
            have := congrArg List.length hu_rep
            simp at this
            omega
          have hidx_u : u.length - 1 < u.length := by omega
          have hidx_lhs : u.length - 1 < (u ++ List.replicate (M - k) e0).length := by
            simp; omega
          have hidx_rhs : u.length - 1 < (u₀ ++ List.replicate M e0).length := by
            simp; omega
          have helem := congrArg (fun l : Word d ↦ l[u.length - 1]?) hu_rep
          simp only [List.getElem?_eq_getElem hidx_lhs, List.getElem?_eq_getElem hidx_rhs,
            List.getElem_append_left hidx_u, Option.some.injEq] at helem
          have hge : u₀.length ≤ u.length - 1 := by omega
          rw [List.getElem_append_right hge, List.getElem_replicate] at helem
          have hlast_snoc : u.getLast? = some e0 := by
            rw [getLast?_eq_getElem_last u hidx_u, helem]
          exact hu_not_last hlast_snoc
      · rintro ⟨rfl, rfl⟩
        have hw_eq : w = List.replicate M e0 ++ [e1] :=
          List.append_cancel_left (as := v) (by simpa [t, List.append_assoc] using hw)
        rw [hw_eq, List.append_assoc]
  · left
    apply ghostWord_mul_realWord_of_incomparable
    rw [prefixIncomparable_iff]
    refine ⟨hvpref, fun htp ↦ ?_⟩
    have hle := List.IsPrefix.length_le htp
    simp only [t, List.length_append, List.length_replicate, List.length_singleton] at hle
    omega

/-- Over any nontrivial commutative ring `R` and for `2 ≤ d`, the Lopatkin--Nam normal-form
monomials $\mathcal{B}_d$ are $R$-linearly independent in $L_R(1, d)$. -/
theorem linearIndependent_lopatkinNamMonomial (R : Type*) [CommRing R] [Nontrivial R]
    {d : ℕ} (hd : 2 ≤ d) :
    LinearIndependent R (lopatkinNamMonomial R d) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc
  by_contra hne_all
  push Not at hne_all
  let s₀ : Finset {p : Word d × Word d // IsLopatkinNamPair d p} :=
    Finset.filter (fun p ↦ c p ≠ 0) s
  have hs₀ : s₀.Nonempty := by
    obtain ⟨p, hp, hcp⟩ := hne_all
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, hcp⟩⟩
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ :=
    Finset.exists_min_image s₀ (fun p ↦ p.1.2.length) hs₀
  have hcp₀ : c p₀ ≠ 0 := (Finset.mem_filter.mp hp₀_mem).2
  let M : ℕ := s₀.sup (fun p ↦ p.1.2.length) + 1
  let e0 : Fin d := ⟨0, by omega⟩
  let e1 : Fin d := ⟨1, by omega⟩
  let t : Word d := p₀.1.2 ++ List.replicate M e0 ++ [e1]
  let w₀ : Word d := p₀.1.1 ++ List.replicate M e0 ++ [e1]
  have hmul : (∑ p ∈ s, c p • lopatkinNamMonomial R d p) * realWord R d t = 0 := by
    rw [hc, zero_mul]
  rw [Finset.sum_mul] at hmul
  have hsum_s₀ : ∑ p ∈ s₀, c p • (lopatkinNamMonomial R d p * realWord R d t) = 0 := by
    rw [← hmul]
    simp_rw [smul_mul_assoc]
    refine Finset.sum_subset
      (f := fun p ↦ c p • (lopatkinNamMonomial R d p * realWord R d t))
      (Finset.filter_subset (fun p ↦ c p ≠ 0) s) fun p hp hnot ↦ ?_
    have hcp0 : c p = 0 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨hp, hne⟩)
    simp [hcp0]
  have hterm : ∀ p ∈ s₀,
      ∃ f : Word d →₀ R,
        c p • (lopatkinNamMonomial R d p * realWord R d t) =
          Finsupp.linearCombination R (realWord R d) f ∧
        f w₀ = if p = p₀ then c p₀ else 0 := by
    intro p hp
    have hmin_p : p₀.1.2.length ≤ p.1.2.length := hp₀_min p hp
    have hmax_p : p.1.2.length < M := Nat.lt_succ_of_le
      (Finset.le_sup (s := s₀)
        (f := fun q : {q : Word d × Word d // IsLopatkinNamPair d q} ↦ q.1.2.length) hp)
    rcases lopatkinNam_right_mul_key R hd p.2 hmin_p hmax_p with hzero | ⟨w, hw, hiff⟩
    · refine ⟨0, ?_, ?_⟩
      · dsimp only [t]
        rw [lopatkinNamMonomial, mul_assoc, hzero, mul_zero, smul_zero, map_zero]
      · simp only [Finsupp.coe_zero, Pi.zero_apply]
        rcases eq_or_ne p p₀ with rfl | hne
        · exfalso
          have hself := ghostWord_mul_realWord_of_prefix_left (R := R) (d := d)
            (u := p.1.2) (w := List.replicate M e0 ++ [e1])
          rw [← List.append_assoc] at hself
          rw [hself] at hzero
          have h1 : (1 : leavittAlgebra R d) = 0 := by
            rw [← ghostWord_mul_realWord_self R d (List.replicate M e0 ++ [e1]), hzero, mul_zero]
          exact (linearIndependent_realWord R hd).ne_zero [] (by simpa [realWord_nil] using h1)
        · simp [hne]
    · refine ⟨Finsupp.single (p.1.1 ++ w) (c p), ?_, ?_⟩
      · dsimp only [t]
        rw [lopatkinNamMonomial, mul_assoc, hw, ← realWord_append,
          Finsupp.linearCombination_single]
      · simp only [Finsupp.single_apply]
        have hiff' : p.1.1 ++ w = w₀ ↔ p = p₀ := by
          rw [hiff]
          exact ⟨fun ⟨hu, hv⟩ ↦ Subtype.ext (Prod.ext hu hv),
            fun h ↦ ⟨congrArg (fun q ↦ q.1.1) h, congrArg (fun q ↦ q.1.2) h⟩⟩
        split_ifs with h1 h2 h2
        · subst h2; rfl
        · exact absurd (hiff'.mp h1) h2
        · exact absurd (hiff'.mpr h2) h1
        · rfl
  choose f hf_eq hf_w₀ using hterm
  let F : Word d →₀ R := ∑ p ∈ s₀.attach, f p.1 p.2
  have hF_zero : Finsupp.linearCombination R (realWord R d) F = 0 := by
    calc
      Finsupp.linearCombination R (realWord R d) F
          = ∑ p ∈ s₀.attach, Finsupp.linearCombination R (realWord R d) (f p.1 p.2) := by
            simp [F]
      _ = ∑ p ∈ s₀.attach, c p.1 • (lopatkinNamMonomial R d p.1 * realWord R d t) :=
            Finset.sum_congr rfl fun p _ ↦ (hf_eq p.1 p.2).symm
      _ = ∑ p ∈ s₀, c p • (lopatkinNamMonomial R d p * realWord R d t) :=
            Finset.sum_attach s₀ (fun p ↦ c p • (lopatkinNamMonomial R d p * realWord R d t))
      _ = 0 := hsum_s₀
  have hF_apply : F = 0 :=
    (_root_.linearIndependent_iff.mp (linearIndependent_realWord R hd)) F hF_zero
  have hFw₀ : F w₀ = 0 := by rw [hF_apply]; simp
  have hFw₀' : F w₀ = c p₀ := by
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, F]
    rw [Finset.sum_eq_single ⟨p₀, hp₀_mem⟩]
    · rw [hf_w₀ p₀ hp₀_mem]
      simp
    · intro p _ hp_ne
      have hne : p.1 ≠ p₀ := fun h ↦ hp_ne (Subtype.ext h)
      rw [hf_w₀ p.1 p.2]
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_attach s₀ ⟨p₀, hp₀_mem⟩) hnot
  exact hcp₀ (hFw₀'.symm.trans hFw₀)

/-- Over any field `K` and for `2 ≤ d`, the Lopatkin--Nam normal-form monomials form a
$K$-vector space basis of $L_K(1, d)$. -/
noncomputable def lopatkinNamBasis (K : Type*) [Field K] {d : ℕ} (hd : 2 ≤ d) :
    Module.Basis {p : Word d × Word d // IsLopatkinNamPair d p} K (leavittAlgebra K d) :=
  Module.Basis.mk (linearIndependent_lopatkinNamMonomial K hd)
    (span_lopatkinNamMonomial_eq_top K hd).ge

theorem lopatkinNamBasis_apply (K : Type*) [Field K] {d : ℕ} (hd : 2 ≤ d)
    (p : {p : Word d × Word d // IsLopatkinNamPair d p}) :
    lopatkinNamBasis K hd p = lopatkinNamMonomial K d p := by
  simp [lopatkinNamBasis]

/-! ### Base-change injectivity -/

private theorem mapRingHom_realWord {R S : Type*} [CommRing R] [CommRing S] (d : ℕ)
    (f : R →+* S) (w : Word d) :
    mapRingHom (RoseQuiver d) f (realWord R d w) = realWord S d w := by
  induction w with
  | nil => simp
  | cons i w ih =>
    have hcons : i :: w = [i] ++ w := rfl
    rw [hcons, realWord_append, realWord_append, map_mul, realWord_singleton, realWord_singleton,
      mapRingHom_ghostArrow, ih]

private theorem mapRingHom_ghostWord {R S : Type*} [CommRing R] [CommRing S] (d : ℕ)
    (f : R →+* S) (w : Word d) :
    mapRingHom (RoseQuiver d) f (ghostWord R d w) = ghostWord S d w := by
  induction w with
  | nil => simp
  | cons i w ih =>
    have hcons : i :: w = [i] ++ w := rfl
    rw [hcons, ghostWord_append, ghostWord_append, map_mul, ghostWord_singleton,
      ghostWord_singleton, mapRingHom_realArrow, ih]

private theorem mapRingHom_lopatkinNamMonomial {R S : Type*} [CommRing R] [CommRing S] (d : ℕ)
    (f : R →+* S) (p : {p : Word d × Word d // IsLopatkinNamPair d p}) :
    mapRingHom (RoseQuiver d) f (lopatkinNamMonomial R d p) = lopatkinNamMonomial S d p := by
  rw [lopatkinNamMonomial, lopatkinNamMonomial, map_mul, mapRingHom_realWord,
    mapRingHom_ghostWord]

/-- Injectivity of `mapRingHom (RoseQuiver d) f : leavittAlgebra R d →+* leavittAlgebra S d`
whenever `f : R →+* S` is injective, `S` is nontrivial, and `2 ≤ d`. -/
theorem mapRingHom_roseQuiver_injective {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    {d : ℕ} (hd : 2 ≤ d) {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (mapRingHom (RoseQuiver d) f) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  have hspan : z ∈ Submodule.span R (Set.range (lopatkinNamMonomial R d)) := by
    rw [span_lopatkinNamMonomial_eq_top R hd]
    trivial
  obtain ⟨g, hg⟩ := (Finsupp.mem_span_range_iff_exists_finsupp (R := R)).mp hspan
  rw [← hg, Finsupp.sum, map_sum] at hz
  simp_rw [mapRingHom_smul, mapRingHom_lopatkinNamMonomial] at hz
  have hg_map : (g.mapRange f (map_zero f)).sum (fun p c ↦ c • lopatkinNamMonomial S d p) = 0 := by
    rw [Finsupp.sum_mapRange_index (fun p ↦ zero_smul S (lopatkinNamMonomial S d p))]
    exact hz
  have hg0 : g.mapRange f (map_zero f) = 0 :=
    (_root_.linearIndependent_iff.mp (linearIndependent_lopatkinNamMonomial S hd)) _ hg_map
  have hg_zero : g = 0 := by
    ext p
    have := DFunLike.congr_fun hg0 p
    simp only [Finsupp.mapRange_apply, Finsupp.coe_zero, Pi.zero_apply] at this
    exact hf (this.trans (map_zero f).symm)
  rw [← hg, hg_zero, Finsupp.sum_zero_index]

/-! ### Non-vacuity witness -/

/-- Non-vacuity witness verifying `IsLopatkinNamPair 2 ([0], [1])`,
`¬ IsLopatkinNamPair 2 ([0], [0])`, and nonemptiness of `lopatkinNamBasis ℚ`. -/
theorem witness_lopatkinNamBasis :
    IsLopatkinNamPair 2 ([0], [1]) ∧ ¬ IsLopatkinNamPair 2 ([0], [0]) ∧
      Nonempty
        (Module.Basis {p : Word 2 × Word 2 // IsLopatkinNamPair 2 p} ℚ (leavittAlgebra ℚ 2)) := by
  refine ⟨?_, ?_, ⟨lopatkinNamBasis ℚ (by omega : 2 ≤ 2)⟩⟩
  · rw [isLopatkinNamPair_iff (by omega : 0 < 2)]
    right
    decide
  · rw [isLopatkinNamPair_iff (by omega : 0 < 2)]
    decide

end Papers.arxiv_2607_10351

end
