module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hana Safari, Farzad Shaveisi, Reza
   Nikandish, "Inclusion graph of annihilators in a commutative ring", arXiv:2606.15498 (v1),
   https://arxiv.org/abs/2606.15498. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.VertexSpan.Metric
public import PaperLib.RingTheory.KrullSchmidt.FiniteLocal
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Order.Preorder.Chain
public import Mathlib.RingTheory.Noetherian.Defs
public import Papers.arxiv_2606_15498.Defs
public import Papers.arxiv_2606_15498.IdenticalComplement
public import TauCeti.Algebra.Module.Submodule.Essential

import Mathlib.Data.Set.Card
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Complete Inclusion Graphs of Annihilators

Section 4 (first half) of `arXiv:2606.15498v1` (*Inclusion graph of annihilators in a commutative
ring* by Hana Safari, Farzad Shaveisi, and Reza Nikandish) under standard Lean axioms, covering
non-completeness for reduced non-domains, star-annihilator-graph equivalences, indecomposability
and ACC/Noetherian repairs for associated primes when $\Gamma'(R)$ is complete, chain
characterizations, and essentiality of nilpotent annihilators. (The non-Noetherian counterexample
$R = \mathbb{Z}_2[t^{\mathbb{Q}_{\ge 0}}] / (t^{\ge 1})$ resides in
`Papers.arxiv_2606_15498.CompleteChainCounterexample`.)

## Main declarations

* `Papers.arxiv_2606_15498.isEssential_elemAnn_of_isNilpotent`,
  `Papers.arxiv_2606_15498.annihilatorGraph_adj_of_isEssential`,
  `Papers.arxiv_2606_15498.not_compl_annihilatorGraph_adj_of_isEssential`:
  essentiality of nilpotent annihilators.
* `Papers.arxiv_2606_15498.inclusionAnnGraph_ne_top_of_isReduced`,
  `Papers.arxiv_2606_15498.inclusionAnnGraph_ne_top_of_isReduced_not_isDomain`:
  non-completeness of $\Gamma'(R)$ for reduced rings that are not domains.
* `Papers.arxiv_2606_15498.tfae_star_annihilatorGraph_of_not_isReduced`:
  three-way equivalence for non-reduced rings whose annihilator graph is a star.
* `Papers.arxiv_2606_15498.isIndecomposableRing_of_complete_of_not_isReduced`,
  `Papers.arxiv_2606_15498.nonempty_pointAssociatedPrimes_of_complete_of_wellFoundedGT`,
  `Papers.arxiv_2606_15498.nonempty_pointAssociatedPrimes_of_complete_of_isNoetherianRing`:
  indecomposability and ACC/Noetherian repairs for complete $\Gamma'(R)$.
* `Papers.arxiv_2606_15498.inclusionAnnGraph_eq_top_iff_forall_le_or_le`,
  `Papers.arxiv_2606_15498.inclusionAnnGraph_eq_top_iff_isChain`:
  chain characterization of complete $\Gamma'(R)$.

## Source correspondence

* `InclusionGraph-Annihilators.tex` (`arXiv:2606.15498v1`):
  Theorem 4.1 (lines 397–403), Theorem 4.2 (lines 406–424), Theorem 4.3 (lines 444–455),
  Theorem 4.4 (lines 458–470), and Lemma 4.1 (lines 474–487).

## Formalization Notes

* In Section 4, Theorem 4.3 part `(2)` (lines 449–455), completeness of $\Gamma'(R)$ for a
  non-reduced ring does not imply $\mathrm{Ass}(R) \neq \emptyset$ without an ascending chain
  condition on $\Sigma$; see `Papers.arxiv_2606_15498.CompleteChainCounterexample` for the
  non-Noetherian counterexample `NonReducedChainCounterexample`.
-/

public section

namespace Papers.arxiv_2606_15498

/-! ### 1. Essentiality of Nilpotent Annihilators -/

section EssentialAnnihilators

/-- For every nilpotent element $x$ of a commutative semiring $R$, $\mathrm{ann}_R(x)$ is an
essential ideal of $R$.

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), Lemma 4.1 part `(1)` (lines 474–487). -/
theorem isEssential_elemAnn_of_isNilpotent {R : Type*} [CommSemiring R] {x : R}
    (hx : IsNilpotent x) : TauCeti.IsEssential (elemAnn R x) := by
  classical
  rw [TauCeti.isEssential_iff_forall_exists_smul]
  intro r hr0
  obtain ⟨k, hk⟩ := hx
  have hex : ∃ n : ℕ, r * x ^ (n + 1) = 0 :=
    ⟨k, by rw [pow_succ, ← mul_assoc, hk, mul_zero, zero_mul]⟩
  have hspec := Nat.find_spec hex
  cases hm : Nat.find hex with
  | zero =>
    rw [hm, zero_add, pow_one] at hspec
    exact ⟨1, mem_elemAnn_iff.mpr (by simpa using hspec), by simpa using hr0⟩
  | succ m =>
    rw [hm] at hspec
    refine ⟨x ^ (m + 1), mem_elemAnn_iff.mpr ?_, ?_⟩
    · rw [smul_eq_mul, mul_comm (x ^ (m + 1)) r, mul_assoc, ← pow_succ]
      exact hspec
    · rw [smul_eq_mul, mul_comm]
      exact Nat.find_min hex (hm ▸ Nat.lt_succ_self m)

/-- Distinct vertices of $Z(R)^*$ whose annihilators are essential ideals of $R$ are adjacent in
$AG(R)$.

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), Lemma 4.1 part `(2)` (lines 474–487). -/
theorem annihilatorGraph_adj_of_isEssential {R : Type*} [CommRing R]
    {x y : Ring.nonZeroZeroDivisors R} (hne : x ≠ y) (hx : TauCeti.IsEssential (elemAnn R x.1))
    (hy : TauCeti.IsEssential (elemAnn R y.1)) : (annihilatorGraph R).Adj x y := by
  refine annihilatorGraph_adj_iff_span_inf_ne_bot.mpr ⟨hne, ?_, ?_⟩
  · intro hbot
    exact x.2.1 (Ideal.span_singleton_eq_bot.mp
      (TauCeti.isEssential_iff.mp hy (Ideal.span {x.1}) (by rw [inf_comm]; exact hbot)))
  · intro hbot
    exact y.2.1 (Ideal.span_singleton_eq_bot.mp
      (TauCeti.isEssential_iff.mp hx (Ideal.span {y.1}) (by rw [inf_comm]; exact hbot)))

/-- If $x, y \in Z(R)^*$ have essential annihilators, then $x$ and $y$ are not adjacent in
$\overline{AG(R)}$.

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), Lemma 4.1 part `(2)` (lines 474–487). -/
theorem not_compl_annihilatorGraph_adj_of_isEssential {R : Type*} [CommRing R]
    {x y : Ring.nonZeroZeroDivisors R} (hx : TauCeti.IsEssential (elemAnn R x.1))
    (hy : TauCeti.IsEssential (elemAnn R y.1)) : ¬ (annihilatorGraph R)ᶜ.Adj x y := by
  intro hadj
  rw [SimpleGraph.compl_adj] at hadj
  exact hadj.2 (annihilatorGraph_adj_of_isEssential hadj.1 hx hy)

end EssentialAnnihilators

/-! ### 2. Reduced Non-Domains Are Never Complete -/

section ReducedNonDomain

/-- If $R$ is a reduced commutative ring with nonempty $Z(R)^*$ (equivalently, nontrivial and not
an integral domain), then $\Gamma'(R)$ is not a complete graph.

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), Theorem 4.1 (lines 397–403). -/
theorem inclusionAnnGraph_ne_top_of_isReduced {R : Type*} [CommRing R] [IsReduced R]
    (hnd : (Ring.nonZeroZeroDivisors R).Nonempty) : inclusionAnnGraph R ≠ ⊤ := by
  obtain ⟨u, hu0, v, hv0, huv⟩ := hnd
  have hnt : Nontrivial R := ⟨⟨u, 0, hu0⟩⟩
  have hbot_rad : (⊥ : Ideal R).radical = ⊥ := Ideal.radical_bot_of_isReduced
  have hbot_not_prime : ¬ (⊥ : Ideal R).IsPrime := fun hp ↦ by
    rcases hp.mem_or_mem (by rw [huv]; exact Submodule.zero_mem _) with hu | hv
    · exact hu0 ((Submodule.mem_bot (R := R)).mp hu)
    · exact hv0 ((Submodule.mem_bot (R := R)).mp hv)
  have hsInf : sInf (minimalPrimes R) = ⊥ := by
    rw [Ideal.sInf_minimalPrimes, hbot_rad]
  obtain ⟨p₁, hp₁⟩ := Ideal.nonempty_minimalPrimes (I := (⊥ : Ideal R)) bot_ne_top
  have hex_p₂ : ∃ p₂ ∈ minimalPrimes R, ¬ (p₁ ≤ p₂) := by
    by_contra! hle
    have hp₁_le : p₁ ≤ sInf (minimalPrimes R) := le_sInf fun q hq ↦ hle q hq
    rw [hsInf] at hp₁_le
    exact hbot_not_prime (le_antisymm hp₁_le bot_le ▸ hp₁.isPrime)
  obtain ⟨p₂, hp₂, hn₁₂⟩ := hex_p₂
  have hn₂₁ : ¬ (p₂ ≤ p₁) := fun h ↦ hn₁₂ (hp₁.2 ⟨hp₂.isPrime, bot_le⟩ h)
  obtain ⟨x, hx1, hx2⟩ := IsConcreteLE.not_le_iff_exists.mp hn₁₂
  obtain ⟨y, hy2, hy1⟩ := IsConcreteLE.not_le_iff_exists.mp hn₂₁
  obtain ⟨a, ha_ann, ha1⟩ := exists_mem_elemAnn_notMem_of_mem_minimalPrimes hp₁ hx1
  obtain ⟨b, hb_ann, hb2⟩ := exists_mem_elemAnn_notMem_of_mem_minimalPrimes hp₂ hy2
  have ha0 : a ≠ 0 := fun ha ↦ ha1 (ha ▸ p₁.zero_mem)
  have hb0 : b ≠ 0 := fun hb ↦ hb2 (hb ▸ p₂.zero_mem)
  have hx0 : x ≠ 0 := fun hx ↦ hx2 (hx ▸ p₂.zero_mem)
  have hy0 : y ≠ 0 := fun hy ↦ hy1 (hy ▸ p₁.zero_mem)
  have hxZ : x ∈ Ring.nonZeroZeroDivisors R :=
    ⟨hx0, a, ha0, mul_comm a x ▸ mem_elemAnn_iff.mp ha_ann⟩
  have hyZ : y ∈ Ring.nonZeroZeroDivisors R :=
    ⟨hy0, b, hb0, mul_comm b y ▸ mem_elemAnn_iff.mp hb_ann⟩
  have hxy_ne : (⟨x, hxZ⟩ : Ring.nonZeroZeroDivisors R) ≠ ⟨y, hyZ⟩ := fun h ↦ by
    have hxy : x = y := congrArg Subtype.val h
    exact hx2 (hxy ▸ hy2)
  have hann_x_le : elemAnn R x ≤ p₂ := fun r hr ↦
    (hp₂.isPrime.mem_or_mem (by rw [mem_elemAnn_iff.mp hr]; exact p₂.zero_mem)).resolve_right hx2
  have hann_y_le : elemAnn R y ≤ p₁ := fun r hr ↦
    (hp₁.isPrime.mem_or_mem (by rw [mem_elemAnn_iff.mp hr]; exact p₁.zero_mem)).resolve_right hy1
  intro htop
  have hadj : (inclusionAnnGraph R).Adj ⟨x, hxZ⟩ ⟨y, hyZ⟩ := by rw [htop]; exact hxy_ne
  rcases (inclusionAnnGraph_adj.mp hadj).2 with hle | hle
  · exact ha1 (hann_y_le (hle ha_ann))
  · exact hb2 (hann_x_le (hle hb_ann))

/-- If $R$ is a nontrivial reduced commutative ring that is not an integral domain, then
$\Gamma'(R)$ is not a complete graph.

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), Theorem 4.1 (lines 397–403). -/
theorem inclusionAnnGraph_ne_top_of_isReduced_not_isDomain {R : Type*} [CommRing R] [Nontrivial R]
    [IsReduced R] (hndom : ¬ IsDomain R) : inclusionAnnGraph R ≠ ⊤ := by
  have hnd : (Ring.nonZeroZeroDivisors R).Nonempty := by
    by_contra hbot
    rw [Set.not_nonempty_iff_eq_empty, Ring.nonZeroZeroDivisors_eq_empty_iff] at hbot
    exact hndom (@IsDomain.mk R _ hbot inferInstance)
  exact inclusionAnnGraph_ne_top_of_isReduced hnd

end ReducedNonDomain

/-! ### 3. Star Annihilator Graphs and Complete Inclusion Graphs -/

section StarAnnihilatorGraph

private lemma mem_nzzd_of_isNilpotent {R : Type*} [CommRing R] {a : R} (ha0 : a ≠ 0)
    (ha : IsNilpotent a) : a ∈ Ring.nonZeroZeroDivisors R := by
  classical
  obtain ⟨k, hk⟩ := ha
  have hex : ∃ m : ℕ, a ^ (m + 1) = 0 := ⟨k, by rw [pow_succ, hk, zero_mul]⟩
  cases hm : Nat.find hex with
  | zero =>
    exfalso
    have h1 := Nat.find_spec hex
    rw [hm, zero_add, pow_one] at h1
    exact ha0 h1
  | succ m =>
    have h1 := Nat.find_spec hex
    rw [hm] at h1
    exact ⟨ha0, a ^ (m + 1), Nat.find_min hex (hm ▸ Nat.lt_succ_self m), by rwa [← pow_succ']⟩

private lemma star_annihilatorGraph_nilpotent_unique {R : Type*} [CommRing R] (hnr : ¬ IsReduced R)
    {w : Ring.nonZeroZeroDivisors R} (hstar : annihilatorGraph R = SimpleGraph.starGraph w)
    (h3 : 3 ≤ ENat.card (Ring.nonZeroZeroDivisors R)) :
    (nilradical R : Set R) = {0, w.1} ∧ w.1 ^ 2 = 0 := by
  classical
  have hex_third : ∀ {a b : Ring.nonZeroZeroDivisors R}, a ≠ b →
      ∃ c : Ring.nonZeroZeroDivisors R, c ≠ a ∧ c ≠ b := by
    intro a b hab
    by_contra! hall
    have hsub : (Set.univ : Set (Ring.nonZeroZeroDivisors R)) ⊆ {a, b} := fun c _ ↦ by
      rcases eq_or_ne c a with rfl | hca
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hall c hca)
    have hcard_le : ENat.card (Ring.nonZeroZeroDivisors R) ≤ 2 := by
      rw [← Set.encard_univ]
      exact (Set.encard_le_encard hsub).trans (Set.encard_pair hab).le
    exact absurd (h3.trans hcard_le) (by decide)
  have hex_adj : ∀ {u v : Ring.nonZeroZeroDivisors R},
      (annihilatorGraph R).Adj u v → u = w ∨ v = w := fun hadj ↦ by
    rw [hstar, SimpleGraph.starGraph_adj] at hadj
    exact hadj.2
  have hnil_eq_w : ∀ {n : R}, n ∈ nilradical R → n ≠ 0 → n = w.1 := by
    intro n hnNil hn0
    by_contra hnw
    let vn : Ring.nonZeroZeroDivisors R :=
      ⟨n, mem_nzzd_of_isNilpotent hn0 (mem_nilradical.mp hnNil)⟩
    have hvn_ne : vn ≠ w := fun h ↦ hnw (congrArg Subtype.val h)
    by_cases hwNil : IsNilpotent w.1
    · have hnw0 : n + w.1 ≠ 0 := by
        intro hsum
        have heq_neg : n = -w.1 := eq_neg_of_add_eq_zero_left hsum
        obtain ⟨z, hzw, hzn⟩ := hex_third hvn_ne.symm
        have hwz : (annihilatorGraph R).Adj w z := by
          rw [hstar, SimpleGraph.starGraph_adj]
          exact ⟨hzw.symm, Or.inl rfl⟩
        have hnz : (annihilatorGraph R).Adj vn z := by
          rw [annihilatorGraph_adj_iff_span_inf_ne_bot] at hwz ⊢
          refine ⟨hzn.symm, ?_, ?_⟩
          · rw [show (vn.1 : R) = -w.1 from heq_neg, Ideal.span_singleton_neg]
            exact hwz.2.1
          · rw [show (vn.1 : R) = -w.1 from heq_neg, elemAnn_neg]
            exact hwz.2.2
        exact (hex_adj hnz).elim hvn_ne hzw
      have hnwNil : IsNilpotent (n + w.1) :=
        mem_nilradical.mp ((nilradical R).add_mem hnNil (mem_nilradical.mpr hwNil))
      let vnw : Ring.nonZeroZeroDivisors R := ⟨n + w.1, mem_nzzd_of_isNilpotent hnw0 hnwNil⟩
      have hvnw_ne_w : vnw ≠ w := fun h ↦ hn0 (by
        have heq : n + w.1 = w.1 := congrArg Subtype.val h
        exact add_right_cancel (heq.trans (zero_add w.1).symm))
      have hvn_ne_nw : vn ≠ vnw := fun h ↦ w.2.1 (by
        have heq : n = n + w.1 := congrArg Subtype.val h
        exact (add_left_cancel (heq.symm.trans (add_zero n).symm)))
      have hadj := annihilatorGraph_adj_of_isNilpotent hvn_ne_nw (mem_nilradical.mp hnNil) hnwNil
      exact (hex_adj hadj).elim hvn_ne hvnw_ne_w
    · have huniq_nil : ∀ m ∈ nilradical R, m ≠ 0 → m = n := fun m hmNil hm0 ↦ by_contra fun hmn ↦ by
        let vm : Ring.nonZeroZeroDivisors R :=
          ⟨m, mem_nzzd_of_isNilpotent hm0 (mem_nilradical.mp hmNil)⟩
        have hvm_ne_w : vm ≠ w := fun h ↦ hwNil ((congrArg Subtype.val h) ▸ mem_nilradical.mp hmNil)
        have hvm_ne_vn : vm ≠ vn := fun h ↦ hmn (congrArg Subtype.val h)
        have hadj := annihilatorGraph_adj_of_isNilpotent hvm_ne_vn
          (mem_nilradical.mp hmNil) (mem_nilradical.mp hnNil)
        exact (hex_adj hadj).elim hvm_ne_w hvn_ne
      have hrn_eq : ∀ r : R, r * n = 0 ∨ r * n = n := fun r ↦ by
        rcases eq_or_ne (r * n) 0 with h0 | hne0
        · exact Or.inl h0
        · exact Or.inr (huniq_nil (r * n) ((nilradical R).mul_mem_left r hnNil) hne0)
      have hspan_n_eq : ∀ {z : Ring.nonZeroZeroDivisors R}, z ≠ w → z ≠ vn →
          z.1 * n = n := fun {z} hzw hzn ↦ by
        by_contra hzn_ne
        have hzn0 : z.1 * n = 0 := (hrn_eq z.1).resolve_right hzn_ne
        have hess : TauCeti.IsEssential (elemAnn R n) :=
          isEssential_elemAnn_of_isNilpotent (mem_nilradical.mp hnNil)
        have hadj : (annihilatorGraph R).Adj vn z := by
          rw [annihilatorGraph_adj_iff_span_inf_ne_bot]
          refine ⟨hzn.symm, (Submodule.ne_bot_iff _).mpr ⟨n, ⟨Ideal.mem_span_singleton_self n,
            mem_elemAnn_iff.mpr (mul_comm n z.1 ▸ hzn0)⟩, hn0⟩, fun hbot ↦ z.2.1
              (Ideal.span_singleton_eq_bot.mp (TauCeti.isEssential_iff.mp hess (Ideal.span {z.1})
                (by rw [inf_comm]; exact hbot)))⟩
        exact (hex_adj hadj).elim hvn_ne hzw
      have helem_z_sub : ∀ {z : Ring.nonZeroZeroDivisors R}, z ≠ w → z ≠ vn →
          (elemAnn R z.1 : Set R) ⊆ {0, w.1} := fun {z} hzw hzn b hb ↦ by
        rcases eq_or_ne b 0 with rfl | hb0
        · exact Set.mem_insert _ _
        · by_cases hbw : b = w.1
          · exact Set.mem_insert_of_mem _ hbw
          · exfalso
            have hbz0 : b * z.1 = 0 := mem_elemAnn_iff.mp hb
            let vb : Ring.nonZeroZeroDivisors R := ⟨b, hb0, z.1, z.2.1, hbz0⟩
            have hbw_ne : vb ≠ w := fun h ↦ hbw (congrArg Subtype.val h)
            have hbn_ne : vb ≠ vn := fun h ↦ by
              have hbz_eq : b = n := congrArg Subtype.val h
              have hnz0 : n * z.1 = 0 := hbz_eq ▸ hbz0
              exact hn0 ((mul_comm z.1 n ▸ hnz0).symm.trans (hspan_n_eq hzw hzn)).symm
            have h0 : (b * z.1) * n = n := by
              rw [mul_assoc, hspan_n_eq hzw hzn, hspan_n_eq hbw_ne hbn_ne]
            rw [hbz0, zero_mul] at h0
            exact hn0 h0.symm
      obtain ⟨z₀, hz₀w, hz₀n⟩ := hex_third hvn_ne.symm
      obtain ⟨b, hb_mem, hb0⟩ :=
        Submodule.exists_mem_ne_zero_of_ne_bot (elemAnn_ne_bot_iff_mem_zeroDivisors.mpr z₀.2.2)
      have hbw : b = w.1 :=
        (Set.mem_insert_iff.mp (helem_z_sub hz₀w hz₀n hb_mem)).resolve_left hb0
      have hw_ann_z : w.1 ∈ elemAnn R z₀.1 := hbw ▸ hb_mem
      have hw_add : w.1 + w.1 ∈ elemAnn R z₀.1 := Ideal.add_mem _ hw_ann_z hw_ann_z
      have h2w : 2 * w.1 = 0 := by
        rcases Set.mem_insert_iff.mp (helem_z_sub hz₀w hz₀n hw_add) with h0 | h1
        · rwa [← two_mul] at h0
        · exfalso
          exact w.2.1 (add_left_cancel ((Set.mem_singleton_iff.mp h1).trans (add_zero w.1).symm))
      have hw_sq_ann : w.1 ^ 2 ∈ elemAnn R z₀.1 :=
        sq w.1 ▸ Ideal.mul_mem_left _ w.1 hw_ann_z
      rcases Set.mem_insert_iff.mp (helem_z_sub hz₀w hz₀n hw_sq_ann) with hw2_0 | hw2_w
      · exact hwNil ⟨2, hw2_0⟩
      · have hw_idem : w.1 * w.1 = w.1 := by rw [← sq, Set.mem_singleton_iff.mp hw2_w]
        have h1w_ne0 : 1 - w.1 ≠ 0 := fun h ↦
          Ring.not_isUnit_of_mem_zeroDivisors w.2.2 ((sub_eq_zero.mp h).symm ▸ isUnit_one)
        let v1w : Ring.nonZeroZeroDivisors R :=
          ⟨1 - w.1, h1w_ne0, w.1, w.2.1, by rw [sub_mul, one_mul, hw_idem, sub_self]⟩
        have h1w_ne_w : v1w ≠ w := fun h ↦ hwNil ⟨2, by
          have heqw : 1 - w.1 = w.1 := congrArg Subtype.val h
          have h1eq : (1 : R) = 0 := by
            have hadd := congrArg (· + w.1) heqw
            rw [sub_add_cancel] at hadd
            simpa [← two_mul, h2w] using hadd
          rw [sq, ← one_mul w.1, h1eq, zero_mul, zero_mul]⟩
        have h1w_ne_n : v1w ≠ vn := fun h ↦ hn0 (by
          have hn_eq : 1 - w.1 = n := congrArg Subtype.val h
          have hn_idem : n * n = n := by
            rw [← hn_eq]
            calc (1 - w.1) * (1 - w.1) = 1 - 2 * w.1 + w.1 * w.1 := by ring
              _ = 1 - w.1 := by rw [hw_idem]; ring
          have hn_pow : ∀ k : ℕ, n ^ (k + 1) = n := fun k ↦ by
            induction k with | zero => simp | succ k ih => rw [pow_succ, ih, hn_idem]
          obtain ⟨k, hk⟩ := mem_nilradical.mp hnNil
          rcases k with _ | k
          · exact by rw [← one_mul n, (by simpa using hk : (1 : R) = 0), zero_mul]
          · exact (hn_pow k).symm.trans hk)
        have hn2 : n * n = 0 := (hrn_eq n).resolve_right fun hnn ↦ by
          have hn_pow : ∀ k : ℕ, n ^ (k + 1) = n := fun k ↦ by
            induction k with | zero => simp | succ k ih => rw [pow_succ, ih, hnn]
          obtain ⟨k, hk⟩ := mem_nilradical.mp hnNil
          rcases k with _ | k
          · exact hn0 (by rw [← one_mul n, (by simpa using hk : (1 : R) = 0), zero_mul])
          · exact hn0 ((hn_pow k).symm.trans hk)
        have h1w_n : (1 - w.1) * n = n := hspan_n_eq h1w_ne_w h1w_ne_n
        have hwn0 : w.1 * n = 0 := by
          have hsub := sub_mul (1 : R) w.1 n
          rw [one_mul, h1w_n] at hsub
          exact sub_eq_zero.mp (sub_eq_of_eq_add' (by simpa using hsub.symm))
        let vz' : Ring.nonZeroZeroDivisors R :=
          ⟨w.1 + n, fun hz' ↦ hwNil (by
            rw [eq_neg_of_add_eq_zero_left hz']; exact IsNilpotent.neg (mem_nilradical.mp hnNil)),
            n, hn0, by rw [add_mul, hwn0, hn2, add_zero]⟩
        have hvz'_ne_w : vz' ≠ w := fun h ↦ hn0 (by
          have heq : w.1 + n = w.1 := congrArg Subtype.val h
          exact add_left_cancel (heq.trans (add_zero w.1).symm))
        have hvz'_ne_n : vz' ≠ vn := fun h ↦ w.2.1 (by
          have heq : w.1 + n = n := congrArg Subtype.val h
          exact add_right_cancel (heq.trans (zero_add n).symm))
        have h0 : w.1 * (w.1 + n) = w.1 := by rw [mul_add, hw_idem, hwn0, add_zero]
        have hw_not_mem : w.1 ∉ elemAnn R vz'.1 := fun hmem ↦ hwNil (by
          have hmul := mem_elemAnn_iff.mp hmem
          rw [mul_comm, mul_comm vz'.1 w.1] at hmul
          change w.1 * (w.1 + n) = 0 at hmul
          rw [h0] at hmul
          exact ⟨1, by simpa using hmul⟩)
        obtain ⟨d, hd_mem, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
          (elemAnn_ne_bot_iff_mem_zeroDivisors.mpr vz'.2.2)
        have hdw : d = w.1 :=
          (Set.mem_insert_iff.mp (helem_z_sub hvz'_ne_w hvz'_ne_n hd_mem)).resolve_left hd0
        exact hw_not_mem (hdw ▸ hd_mem)
  obtain ⟨a, haNil, ha0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (mt nilradical_eq_bot_iff.mp hnr)
  have haw : a = w.1 := hnil_eq_w haNil ha0
  have hwNil : w.1 ∈ nilradical R := haw ▸ haNil
  have hnil_set : (nilradical R : Set R) = {0, w.1} := by
    refine Set.Subset.antisymm (fun x hx ↦ (eq_or_ne x 0).imp id fun hx0 ↦
      Set.mem_singleton_iff.mpr (hnil_eq_w hx hx0)) ?_
    rintro x (rfl | rfl)
    exacts [Submodule.zero_mem _, hwNil]
  have hw2_mem : w.1 ^ 2 ∈ ({0, w.1} : Set R) :=
    hnil_set ▸ (sq w.1 ▸ (nilradical R).mul_mem_left w.1 hwNil)
  refine ⟨hnil_set, (Set.mem_insert_iff.mp hw2_mem).resolve_right fun hw2 ↦ ?_⟩
  have hw_idem : w.1 * w.1 = w.1 := by rw [← sq]; exact Set.mem_singleton_iff.mp hw2
  obtain ⟨k, hk⟩ := mem_nilradical.mp hwNil
  rcases k with _ | k
  · exact w.2.1 (by rw [← one_mul w.1, (by simpa using hk : (1 : R) = 0), zero_mul])
  · have hpow : ∀ m : ℕ, w.1 ^ (m + 1) = w.1 := fun m ↦ by
      induction m with | zero => simp | succ m ih => rw [pow_succ, ih, hw_idem]
    exact w.2.1 ((hpow k).symm.trans hk)

private lemma annihilatorGraph_eq_inclusionAnnGraph_of_isStar_of_card_le_two {R : Type*}
    [CommRing R] (hnr : ¬ IsReduced R) {w : Ring.nonZeroZeroDivisors R}
    (hstar : annihilatorGraph R = SimpleGraph.starGraph w)
    (hle : ENat.card (Ring.nonZeroZeroDivisors R) ≤ 2) :
    annihilatorGraph R = inclusionAnnGraph R := by
  ext x y
  by_cases hxy : x = y
  · simp [hxy]
  have hx_eq : ∀ z : Ring.nonZeroZeroDivisors R, z = x ∨ z = y := fun z ↦ by
    by_contra! hne
    have hsub : ({x, y, z} : Set (Ring.nonZeroZeroDivisors R)) ⊆ Set.univ := fun _ _ ↦ trivial
    have hcard3 : ENat.card ({x, y, z} : Set (Ring.nonZeroZeroDivisors R)) = 3 := by
      rw [ENat.card_coe_set_eq, Set.encard_insert_of_notMem (by simp [hxy, hne.1.symm]),
        Set.encard_pair hne.2.symm]
      norm_num
    have hlt : (3 : ℕ∞) ≤ ENat.card (Ring.nonZeroZeroDivisors R) := by
      rw [← hcard3, ENat.card_coe_set_eq, ← Set.encard_univ]
      exact Set.encard_le_encard hsub
    exact absurd (hlt.trans hle) (by decide)
  have hstar_adj : (annihilatorGraph R).Adj x y := by
    rw [hstar, SimpleGraph.starGraph_adj]
    rcases hx_eq w with rfl | rfl
    · exact ⟨hxy, Or.inl rfl⟩
    · exact ⟨hxy, Or.inr rfl⟩
  have hcomp_two : elemAnn R x.1 ≤ elemAnn R y.1 ∨ elemAnn R y.1 ≤ elemAnn R x.1 := by
    obtain ⟨b, hb_mem, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (elemAnn_ne_bot_iff_mem_zeroDivisors.mpr x.2.2)
    have hbx : b * x.1 = 0 := mem_elemAnn_iff.mp hb_mem
    obtain ⟨c, hc_mem, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (elemAnn_ne_bot_iff_mem_zeroDivisors.mpr y.2.2)
    have hcy : c * y.1 = 0 := mem_elemAnn_iff.mp hc_mem
    have hpair_prod : x.1 * y.1 = 0 ∨ (x.1 * x.1 = 0 ∧ y.1 * y.1 = 0) := by
      rcases hx_eq ⟨b, hb0, x.1, x.2.1, hbx⟩ with hbx_eq | hby_eq
      · have hx2 : x.1 * x.1 = 0 := (congrArg Subtype.val hbx_eq) ▸ hbx
        rcases hx_eq ⟨c, hc0, y.1, y.2.1, hcy⟩ with hcx_eq | hcy_eq
        · exact Or.inl ((congrArg Subtype.val hcx_eq) ▸ hcy)
        · exact Or.inr ⟨hx2, (congrArg Subtype.val hcy_eq) ▸ hcy⟩
      · exact Or.inl (mul_comm y.1 x.1 ▸ ((congrArg Subtype.val hby_eq) ▸ hbx))
    have hcase_sq : ∀ {u v : Ring.nonZeroZeroDivisors R}, u ≠ v →
        (∀ z : Ring.nonZeroZeroDivisors R, z = u ∨ z = v) →
        u.1 * u.1 = 0 → v.1 * v.1 = 0 → elemAnn R u.1 ≤ elemAnn R v.1 ∨
          elemAnn R v.1 ≤ elemAnn R u.1 := fun {u v} huv hall hu2 hv2 ↦ by
      by_cases huv0 : u.1 * v.1 = 0
      · left; intro r hr
        rcases eq_or_ne r 0 with rfl | hr0
        · exact Submodule.zero_mem _
        · rcases hall ⟨r, hr0, u.1, u.2.1, mem_elemAnn_iff.mp hr⟩ with hru | hrv
          · rw [show r = u.1 from congrArg Subtype.val hru]; exact mem_elemAnn_iff.mpr huv0
          · rw [show r = v.1 from congrArg Subtype.val hrv]; exact mem_elemAnn_iff.mpr hv2
      · exfalso
        have huv_mem : u.1 * v.1 ∈ Ring.nonZeroZeroDivisors R :=
          ⟨huv0, u.1, u.2.1, by rw [mul_comm (u.1 * v.1), ← mul_assoc, hu2, zero_mul]⟩
        rcases hall ⟨u.1 * v.1, huv_mem⟩ with huv_u | huv_v
        · have huv_eq : u.1 * v.1 = u.1 := congrArg Subtype.val huv_u
          have hvu : u.1 * v.1 = 0 := by
            calc u.1 * v.1 = u.1 := huv_eq
              _ = u.1 * v.1 := huv_eq.symm
              _ = u.1 * (v.1 * v.1) := by conv_lhs => rw [← huv_eq, mul_assoc]
              _ = 0 := by rw [hv2, mul_zero]
          exact huv0 hvu
        · have huv_eq : u.1 * v.1 = v.1 := congrArg Subtype.val huv_v
          have hvu : u.1 * v.1 = 0 := by
            calc u.1 * v.1 = v.1 := huv_eq
              _ = u.1 * v.1 := huv_eq.symm
              _ = (u.1 * u.1) * v.1 := by conv_lhs => rw [← huv_eq, ← mul_assoc]
              _ = 0 := by rw [hu2, zero_mul]
          exact huv0 hvu
    rcases hpair_prod with hxy0 | ⟨hx2, hy2⟩
    · by_cases hx2 : x.1 * x.1 = 0
      · by_cases hy2 : y.1 * y.1 = 0
        · exact hcase_sq hxy hx_eq hx2 hy2
        · right; intro r hr
          rcases eq_or_ne r 0 with rfl | hr0
          · exact Submodule.zero_mem _
          · rcases hx_eq ⟨r, hr0, y.1, y.2.1, mem_elemAnn_iff.mp hr⟩ with hrx | hry
            · rw [show r = x.1 from congrArg Subtype.val hrx]; exact mem_elemAnn_iff.mpr hx2
            · exfalso
              have hreq : r = y.1 := congrArg Subtype.val hry
              exact hy2 (by
                calc y.1 * y.1 = r * y.1 := by rw [hreq]
                  _ = 0 := mem_elemAnn_iff.mp hr)
      · by_cases hy2 : y.1 * y.1 = 0
        · left; intro r hr
          rcases eq_or_ne r 0 with rfl | hr0
          · exact Submodule.zero_mem _
          · rcases hx_eq ⟨r, hr0, x.1, x.2.1, mem_elemAnn_iff.mp hr⟩ with hrx | hry
            · exfalso
              have hreq : r = x.1 := congrArg Subtype.val hrx
              exact hx2 (by
                calc x.1 * x.1 = r * x.1 := by rw [hreq]
                  _ = 0 := mem_elemAnn_iff.mp hr)
            · rw [show r = y.1 from congrArg Subtype.val hry]
              exact mem_elemAnn_iff.mpr hy2
        · exfalso
          obtain ⟨a, haNil, ha0⟩ :=
            Submodule.exists_mem_ne_zero_of_ne_bot (mt nilradical_eq_bot_iff.mp hnr)
          rcases hx_eq ⟨a, mem_nzzd_of_isNilpotent ha0 (mem_nilradical.mp haNil)⟩ with ha | ha
          · have ha_eq : a = x.1 := congrArg Subtype.val ha
            obtain ⟨k, hk⟩ := ha_eq ▸ mem_nilradical.mp haNil
            rcases hx_eq ⟨x.1 * x.1, hx2, y.1, y.2.1, by rw [mul_assoc, hxy0, mul_zero]⟩ with
              h2x | h2y
            · have hx_idem : x.1 * x.1 = x.1 := congrArg Subtype.val h2x
              have hpow : ∀ m : ℕ, x.1 ^ (m + 1) = x.1 := fun m ↦ by
                induction m with | zero => simp | succ m ih => rw [pow_succ, ih, hx_idem]
              rcases k with _ | k
              · exact x.2.1 (by rw [← one_mul x.1, (by simpa using hk : (1 : R) = 0), zero_mul])
              · exact x.2.1 ((hpow k).symm.trans hk)
            · exact hy2 (by
                have h2eq : x.1 * x.1 = y.1 := congrArg Subtype.val h2y
                rw [← h2eq]; calc (x.1 * x.1) * (x.1 * x.1) = x.1 * (x.1 * (x.1 * x.1)) := by ring
                  _ = x.1 * (x.1 * y.1) := by rw [h2eq]
                  _ = 0 := by rw [hxy0, mul_zero])
          · have ha_eq : a = y.1 := congrArg Subtype.val ha
            obtain ⟨k, hk⟩ := ha_eq ▸ mem_nilradical.mp haNil
            rcases hx_eq ⟨y.1 * y.1, hy2, x.1, x.2.1, by
                rw [mul_assoc, mul_comm y.1 x.1, hxy0, mul_zero]⟩ with h2x | h2y
            · exact hx2 (by
                have h2eq : y.1 * y.1 = x.1 := congrArg Subtype.val h2x
                rw [← h2eq]; calc (y.1 * y.1) * (y.1 * y.1) = y.1 * (y.1 * (y.1 * y.1)) := by ring
                  _ = y.1 * (y.1 * x.1) := by rw [h2eq]
                  _ = 0 := by rw [mul_comm y.1 x.1, hxy0, mul_zero])
            · have hy_idem : y.1 * y.1 = y.1 := congrArg Subtype.val h2y
              have hpow : ∀ m : ℕ, y.1 ^ (m + 1) = y.1 := fun m ↦ by
                induction m with | zero => simp | succ m ih => rw [pow_succ, ih, hy_idem]
              rcases k with _ | k
              · exact y.2.1 (by rw [← one_mul y.1, (by simpa using hk : (1 : R) = 0), zero_mul])
              · exact y.2.1 ((hpow k).symm.trans hk)
    · exact hcase_sq hxy hx_eq hx2 hy2
  exact ⟨fun _ ↦ inclusionAnnGraph_adj.mpr ⟨hxy, hcomp_two⟩, fun _ ↦ hstar_adj⟩

private lemma infinite_nzzd_of_star_annihilatorGraph_of_three_le {R : Type*} [CommRing R]
    (hnr : ¬ IsReduced R) {w : Ring.nonZeroZeroDivisors R}
    (hstar : annihilatorGraph R = SimpleGraph.starGraph w)
    (h3 : 3 ≤ ENat.card (Ring.nonZeroZeroDivisors R)) :
    Infinite (Ring.nonZeroZeroDivisors R) := by
  obtain ⟨hnil_set, _⟩ := star_annihilatorGraph_nilpotent_unique hnr hstar h3
  by_contra hnot_inf
  rw [not_infinite_iff_finite] at hnot_inf
  have hw0 : w.1 ≠ 0 := w.2.1
  have : Nontrivial R := ⟨⟨w.1, 0, hw0⟩⟩
  have hZfin : (Ring.zeroDivisors R).Finite := by
    rw [Ring.zeroDivisors_eq_insert_zero]
    exact Set.Finite.insert 0 (Set.finite_coe_iff.mp hnot_inf)
  have hRfin : Finite R := finite_of_finite_zeroDivisors ⟨w.1, w.2⟩ hZfin
  obtain ⟨z, hzw⟩ : ∃ c : Ring.nonZeroZeroDivisors R, c ≠ w := by
    by_contra! hall
    have hsub : (Set.univ : Set (Ring.nonZeroZeroDivisors R)) ⊆ {w} := fun c _ ↦ hall c
    have hcard1 : ENat.card (Ring.nonZeroZeroDivisors R) ≤ 1 := by
      rw [← Set.encard_univ]
      exact (Set.encard_le_encard hsub).trans (by simp)
    exact absurd (h3.trans hcard1) (by decide)
  obtain ⟨k, hkpos, hk_idem⟩ := exists_pow_isIdempotentElem z.1
  let e : R := z.1 ^ k
  have he_mul : e * e = e := hk_idem.eq
  have he0 : e ≠ 0 := fun he0 ↦ by
    have hz_nil : z.1 ∈ nilradical R := mem_nilradical.mpr ⟨k, he0⟩
    have hz_pair : z.1 ∈ ({0, w.1} : Set R) := hnil_set ▸ hz_nil
    rcases Set.mem_insert_iff.mp hz_pair with hz0 | hzw'
    · exact z.2.1 hz0
    · exact hzw (Subtype.ext (Set.mem_singleton_iff.mp hzw'))
  have he1 : e ≠ 1 := fun he1 ↦
    Ring.not_isUnit_of_mem_zeroDivisors z.2.2
      (isUnit_iff_exists_inv.mpr ⟨z.1 ^ (k - 1), by
        rw [← pow_succ', Nat.sub_add_cancel hkpos, show z.1 ^ k = e from rfl, he1]⟩)
  have h1e0 : 1 - e ≠ 0 := fun h ↦ he1 (sub_eq_zero.mp h).symm
  have he_1e : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he_mul, sub_self]
  let ve : Ring.nonZeroZeroDivisors R := ⟨e, he0, 1 - e, h1e0, he_1e⟩
  let v1e : Ring.nonZeroZeroDivisors R := ⟨1 - e, h1e0, e, he0, mul_comm (1 - e) e ▸ he_1e⟩
  have he_ne_1e : ve ≠ v1e := fun h ↦ he0 (by
    have heq : e = 1 - e := congrArg Subtype.val h
    calc e = e * e := he_mul.symm
      _ = e * (1 - e) := by rw [← heq]
      _ = 0 := he_1e)
  have he_ne_w : ve ≠ w := fun h ↦ by
    have heq : e = w.1 := congrArg Subtype.val h
    have hw_nil : IsNilpotent e := by
      rw [heq]
      exact mem_nilradical.mp (SetLike.mem_coe.mp (hnil_set.symm ▸ Set.mem_insert_of_mem 0 rfl))
    obtain ⟨m, hm⟩ := hw_nil
    rcases m with _ | m
    · exact he0 (by rw [← one_mul e, (by simp at hm : (1 : R) = 0), zero_mul])
    · have hpow : ∀ n : ℕ, e ^ (n + 1) = e := fun n ↦ by
        induction n with | zero => simp | succ n ih => rw [pow_succ, ih, he_mul]
      exact he0 ((hpow m).symm.trans hm)
  have h1e_ne_w : v1e ≠ w := fun h ↦ by
    have heq : 1 - e = w.1 := congrArg Subtype.val h
    have h1e_idem : (1 - e) * (1 - e) = 1 - e := by
      calc (1 - e) * (1 - e) = 1 - 2 * e + e * e := by ring
        _ = 1 - e := by rw [he_mul]; ring
    have hw_nil : IsNilpotent (1 - e) := by
      rw [heq]
      exact mem_nilradical.mp (SetLike.mem_coe.mp (hnil_set.symm ▸ Set.mem_insert_of_mem 0 rfl))
    obtain ⟨m, hm⟩ := hw_nil
    rcases m with _ | m
    · exact h1e0 (by rw [← one_mul (1 - e), (by simp at hm : (1 : R) = 0), zero_mul])
    · have hpow : ∀ n : ℕ, (1 - e) ^ (n + 1) = 1 - e := fun n ↦ by
        induction n with | zero => simp | succ n ih => rw [pow_succ, ih, h1e_idem]
      exact h1e0 ((hpow m).symm.trans hm)
  have hadj : (annihilatorGraph R).Adj ve v1e := by
    rw [annihilatorGraph_adj_iff_span_inf_ne_bot]
    refine ⟨he_ne_1e,
      (Submodule.ne_bot_iff _).mpr ⟨e, ⟨Ideal.mem_span_singleton_self e,
        mem_elemAnn_iff.mpr he_1e⟩, he0⟩,
      (Submodule.ne_bot_iff _).mpr ⟨1 - e, ⟨Ideal.mem_span_singleton_self (1 - e),
        mem_elemAnn_iff.mpr (mul_comm (1 - e) e ▸ he_1e)⟩, h1e0⟩⟩
  rw [hstar, SimpleGraph.starGraph_adj] at hadj
  exact hadj.2.elim he_ne_w h1e_ne_w

private lemma complete_of_star_annihilatorGraph_of_three_le {R : Type*} [CommRing R]
    (hnr : ¬ IsReduced R) {w : Ring.nonZeroZeroDivisors R}
    (hstar : annihilatorGraph R = SimpleGraph.starGraph w)
    (h3 : 3 ≤ ENat.card (Ring.nonZeroZeroDivisors R)) : inclusionAnnGraph R = ⊤ := by
  obtain ⟨hnil_set, hw2⟩ := star_annihilatorGraph_nilpotent_unique hnr hstar h3
  have hwNil : IsNilpotent w.1 := ⟨2, hw2⟩
  have helem_nonnil : ∀ {x : Ring.nonZeroZeroDivisors R}, x ≠ w → elemAnn R x.1 = nilradical R := by
    intro x hxw
    refine le_antisymm (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · by_contra hr_not
      have hr0 : r ≠ 0 := fun h ↦ hr_not (h ▸ (nilradical R).zero_mem)
      have hrw : r ≠ w.1 := fun h ↦ hr_not (SetLike.mem_coe.mp (hnil_set.symm ▸ (by rw [h]; simp)))
      have hrx0 : r * x.1 = 0 := mem_elemAnn_iff.mp hr
      let vr : Ring.nonZeroZeroDivisors R := ⟨r, hr0, x.1, x.2.1, hrx0⟩
      have hvr_ne_w : vr ≠ w := fun h ↦ hrw (congrArg Subtype.val h)
      have hvr_ne_x : vr ≠ x := fun h ↦ by
        have hrx_eq : r = x.1 := congrArg Subtype.val h
        have hx2 : x.1 ^ 2 = 0 := by
          calc x.1 ^ 2 = x.1 * x.1 := sq x.1
            _ = r * x.1 := by rw [← hrx_eq]
            _ = 0 := hrx0
        exact hxw (Subtype.ext ((Set.mem_insert_iff.mp
          (hnil_set ▸ mem_nilradical.mpr ⟨2, hx2⟩ : x.1 ∈ ({0, w.1} : Set R))).resolve_left x.2.1))
      have hadj : (annihilatorGraph R).Adj vr x := by
        rw [annihilatorGraph_adj_iff_span_inf_ne_bot]
        refine ⟨hvr_ne_x,
          (Submodule.ne_bot_iff _).mpr ⟨r, ⟨Ideal.mem_span_singleton_self r,
            mem_elemAnn_iff.mpr hrx0⟩, hr0⟩,
          (Submodule.ne_bot_iff _).mpr ⟨x.1, ⟨Ideal.mem_span_singleton_self x.1,
            mem_elemAnn_iff.mpr (mul_comm x.1 r ▸ hrx0)⟩, x.2.1⟩⟩
      rw [hstar, SimpleGraph.starGraph_adj] at hadj
      exact hadj.2.elim hvr_ne_w hxw
    · have hr_pair : r ∈ ({0, w.1} : Set R) := hnil_set ▸ hr
      rcases Set.mem_insert_iff.mp hr_pair with rfl | hrw
      · exact Submodule.zero_mem _
      · rw [Set.mem_singleton_iff.mp hrw]
        obtain ⟨b, hb_mem, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
          (elemAnn_ne_bot_iff_mem_zeroDivisors.mpr x.2.2)
        have hb_nil : b ∈ nilradical R := by
          by_contra hb_not
          have hbw : b ≠ w.1 := fun h ↦
            hb_not (SetLike.mem_coe.mp (hnil_set.symm ▸ (by rw [h]; simp)))
          have hbx0 : b * x.1 = 0 := mem_elemAnn_iff.mp hb_mem
          let vb : Ring.nonZeroZeroDivisors R := ⟨b, hb0, x.1, x.2.1, hbx0⟩
          have hvb_ne_w : vb ≠ w := fun h ↦ hbw (congrArg Subtype.val h)
          have hvb_ne_x : vb ≠ x := fun h ↦ by
            have hbx_eq : b = x.1 := congrArg Subtype.val h
            have hx2 : x.1 ^ 2 = 0 := by
              calc x.1 ^ 2 = x.1 * x.1 := sq x.1
                _ = b * x.1 := by rw [← hbx_eq]
                _ = 0 := hbx0
            exact hxw (Subtype.ext ((Set.mem_insert_iff.mp
              (hnil_set ▸ mem_nilradical.mpr ⟨2, hx2⟩ :
                x.1 ∈ ({0, w.1} : Set R))).resolve_left x.2.1))
          have hadj : (annihilatorGraph R).Adj vb x := by
            rw [annihilatorGraph_adj_iff_span_inf_ne_bot]
            refine ⟨hvb_ne_x,
              (Submodule.ne_bot_iff _).mpr ⟨b, ⟨Ideal.mem_span_singleton_self b,
                mem_elemAnn_iff.mpr hbx0⟩, hb0⟩,
              (Submodule.ne_bot_iff _).mpr ⟨x.1, ⟨Ideal.mem_span_singleton_self x.1,
                mem_elemAnn_iff.mpr (mul_comm x.1 b ▸ hbx0)⟩, x.2.1⟩⟩
          rw [hstar, SimpleGraph.starGraph_adj] at hadj
          exact hadj.2.elim hvb_ne_w hxw
        have hbw : b = w.1 := (Set.mem_insert_iff.mp (hnil_set ▸ hb_nil :
          b ∈ ({0, w.1} : Set R))).resolve_left hb0
        exact hbw ▸ hb_mem
  ext x y
  by_cases hxy : x = y
  · simp [hxy]
  simp only [SimpleGraph.top_adj, inclusionAnnGraph_adj, hxy, ne_eq, not_false_eq_true,
    true_and, iff_true]
  by_cases hxw : x = w
  · subst hxw
    right; intro r hr
    rw [helem_nonnil (Ne.symm hxy)] at hr
    have hr_pair : r ∈ ({0, x.1} : Set R) := hnil_set ▸ hr
    rcases Set.mem_insert_iff.mp hr_pair with rfl | hrw
    · exact Submodule.zero_mem _
    · rw [Set.mem_singleton_iff.mp hrw]
      exact mem_elemAnn_iff.mpr (sq x.1 ▸ hw2)
  · by_cases hyw : y = w
    · subst hyw
      left; intro r hr
      rw [helem_nonnil hxw] at hr
      have hr_pair : r ∈ ({0, y.1} : Set R) := hnil_set ▸ hr
      rcases Set.mem_insert_iff.mp hr_pair with rfl | hrw
      · exact Submodule.zero_mem _
      · rw [Set.mem_singleton_iff.mp hrw]
        exact mem_elemAnn_iff.mpr (sq y.1 ▸ hw2)
    · left; rw [helem_nonnil hxw, helem_nonnil hyw]

/-- For a non-reduced commutative ring $R$ whose annihilator graph $AG(R)$ is a star graph, the
following are equivalent:
(1) $AG(R) \neq \Gamma'(R)$;
(2) $\Gamma'(R)$ is an infinite complete graph ($K_\infty$);
(3) $AG(R)$ is an infinite star graph ($K_{1,\infty}$).

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), Theorem 4.2 (lines 406–424). -/
theorem tfae_star_annihilatorGraph_of_not_isReduced {R : Type*} [CommRing R] (hnr : ¬ IsReduced R)
    (hstar : (annihilatorGraph R).IsStar) :
    List.TFAE
      [ annihilatorGraph R ≠ inclusionAnnGraph R,
        inclusionAnnGraph R = ⊤ ∧ Infinite (Ring.nonZeroZeroDivisors R),
        (annihilatorGraph R).IsStar ∧ Infinite (Ring.nonZeroZeroDivisors R) ] := by
  classical
  obtain ⟨w, hw⟩ := SimpleGraph.isStar_iff.mp hstar
  have h12 : annihilatorGraph R ≠ inclusionAnnGraph R →
      inclusionAnnGraph R = ⊤ ∧ Infinite (Ring.nonZeroZeroDivisors R) := fun hne ↦ by
    have h3 : 3 ≤ ENat.card (Ring.nonZeroZeroDivisors R) := by
      by_contra! hlt
      have hle2 : ENat.card (Ring.nonZeroZeroDivisors R) ≤ 2 := by
        cases hc : ENat.card (Ring.nonZeroZeroDivisors R) using ENat.recTopCoe with
        | top => simp [hc] at hlt
        | coe n => rw [hc] at hlt; norm_cast at hlt ⊢; omega
      exact hne (annihilatorGraph_eq_inclusionAnnGraph_of_isStar_of_card_le_two hnr hw hle2)
    exact ⟨complete_of_star_annihilatorGraph_of_three_le hnr hw h3,
      infinite_nzzd_of_star_annihilatorGraph_of_three_le hnr hw h3⟩
  have h23 : inclusionAnnGraph R = ⊤ ∧ Infinite (Ring.nonZeroZeroDivisors R) →
      (annihilatorGraph R).IsStar ∧ Infinite (Ring.nonZeroZeroDivisors R) :=
    fun ⟨_, hinf⟩ ↦ ⟨hstar, hinf⟩
  have h31 : (annihilatorGraph R).IsStar ∧ Infinite (Ring.nonZeroZeroDivisors R) →
      annihilatorGraph R ≠ inclusionAnnGraph R := fun ⟨_, hinf⟩ heq ↦ by
    have h3 : 3 ≤ ENat.card (Ring.nonZeroZeroDivisors R) := by
      rw [ENat.card_eq_top_of_infinite]; exact le_top
    have hcomp := complete_of_star_annihilatorGraph_of_three_le hnr hw h3
    obtain ⟨u, v, huv, huw, hvw⟩ : ∃ u v : Ring.nonZeroZeroDivisors R,
        u ≠ v ∧ u ≠ w ∧ v ≠ w := by
      have : Infinite (Ring.nonZeroZeroDivisors R) := hinf
      obtain ⟨u, hu⟩ := exists_ne w
      obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset ({w, u} : Finset (Ring.nonZeroZeroDivisors R))
      exact ⟨u, v, fun h ↦ hv (by simp [h]), hu, fun h ↦ hv (by simp [h])⟩
    have hadj_inc : (inclusionAnnGraph R).Adj u v := by rw [hcomp]; exact huv
    rw [← heq, hw, SimpleGraph.starGraph_adj] at hadj_inc
    exact hadj_inc.2.elim huw hvw
  tfae_have 1 → 2 := h12
  tfae_have 2 → 3 := h23
  tfae_have 3 → 1 := h31
  tfae_finish

end StarAnnihilatorGraph

/-! ### 4. Properties of Complete Inclusion Graphs, Associated Primes, and Chain Criterion -/

section CompleteProperties

private lemma not_complete_prod_of_not_isReduced_left {A : Type*} {B : Type*}
    [CommRing A] [CommRing B] [Nontrivial A] [Nontrivial B]
    (htop : inclusionAnnGraph (A × B) = ⊤) (hnrA : ¬ IsReduced A) : False := by
  classical
  obtain ⟨b, hbNil, hb0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (mt nilradical_eq_bot_iff.mp hnrA)
  obtain ⟨k, hk⟩ := mem_nilradical.mp hbNil
  have hex_m : ∃ m : ℕ, b ^ (m + 1) = 0 := ⟨k, by rw [pow_succ, hk, zero_mul]⟩
  let c : A := b ^ Nat.find hex_m
  have hc_pow : b ^ (Nat.find hex_m + 1) = 0 := Nat.find_spec hex_m
  have hcb0 : c * b = 0 := by rw [← pow_succ]; exact hc_pow
  have hc0 : c ≠ 0 := by
    cases hmf : Nat.find hex_m with
    | zero => simp [c, hmf]
    | succ m =>
      have hlt : m < Nat.find hex_m := by rw [hmf]; exact Nat.lt_succ_self m
      simpa [c, hmf] using Nat.find_min hex_m hlt
  have h10 : ((1 : A), (0 : B)) ∈ Ring.nonZeroZeroDivisors (A × B) :=
    ⟨fun h ↦ one_ne_zero (congrArg Prod.fst h), (0, 1),
      fun h ↦ one_ne_zero (congrArg Prod.snd h), by simp⟩
  have hb1 : (b, (1 : B)) ∈ Ring.nonZeroZeroDivisors (A × B) :=
    ⟨fun h ↦ hb0 (congrArg Prod.fst h), (c, 0), fun h ↦ hc0 (congrArg Prod.fst h),
      by simp [mul_comm b c, hcb0]⟩
  have hne : (⟨(1, 0), h10⟩ : Ring.nonZeroZeroDivisors (A × B)) ≠ ⟨(b, 1), hb1⟩ :=
    fun h ↦ zero_ne_one (congrArg (fun z ↦ z.1.2) h)
  have hadj : (inclusionAnnGraph (A × B)).Adj ⟨(1, 0), h10⟩ ⟨(b, 1), hb1⟩ := by
    rw [htop]; exact hne
  rcases (inclusionAnnGraph_adj.mp hadj).2 with hle | hle
  · have h01_mem : ((0 : A), (1 : B)) ∈ elemAnn (A × B) (b, 1) :=
      hle (mem_elemAnn_iff.mpr (by simp))
    rw [mem_elemAnn_iff] at h01_mem
    exact (one_ne_zero : (1 : B) ≠ 0) (by simpa using congrArg Prod.snd h01_mem)
  · have hc_mem : (c, (0 : B)) ∈ elemAnn (A × B) ((1 : A), (0 : B)) :=
      hle (mem_elemAnn_iff.mpr (by simp [hcb0]))
    rw [mem_elemAnn_iff] at hc_mem
    exact hc0 (by simpa using congrArg Prod.fst hc_mem)

/-- If $R$ is a non-reduced commutative ring whose inclusion graph of annihilators $\Gamma'(R)$
is complete, then $R$ is indecomposable (`IsIndecomposableRing R`).

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), Theorem 4.3 part `(1)` (lines 444–455). -/
theorem isIndecomposableRing_of_complete_of_not_isReduced {R : Type*} [CommRing R]
    (hnr : ¬ IsReduced R) (hcomp : inclusionAnnGraph R = ⊤) : IsIndecomposableRing R := by
  obtain ⟨a, haNil, ha0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (mt nilradical_eq_bot_iff.mp hnr)
  have : Nontrivial R := ⟨⟨a, 0, ha0⟩⟩
  by_contra hnot
  obtain ⟨R₁, R₂, hR₁, hR₂, hnt₁, hnt₂, ⟨e⟩⟩ := exists_prod_of_not_isIndecomposableRing hnot
  let : CommRing R₁ := hR₁; let : CommRing R₂ := hR₂
  have : Nontrivial R₁ := hnt₁; have : Nontrivial R₂ := hnt₂
  have hcomp_prod : inclusionAnnGraph (R₁ × R₂) = ⊤ := by
    ext x y
    have hiff : (inclusionAnnGraph (R₁ × R₂)).Adj x y ↔
        (inclusionAnnGraph R).Adj ((inclusionAnnGraphIso e).symm x)
          ((inclusionAnnGraphIso e).symm y) :=
      ((inclusionAnnGraphIso e).symm.map_rel_iff).symm
    have htop_eq : (inclusionAnnGraph R).Adj ((inclusionAnnGraphIso e).symm x)
        ((inclusionAnnGraphIso e).symm y) =
        (⊤ : SimpleGraph (Ring.nonZeroZeroDivisors R)).Adj ((inclusionAnnGraphIso e).symm x)
          ((inclusionAnnGraphIso e).symm y) :=
      congrFun (congrFun (congrArg SimpleGraph.Adj hcomp) _) _
    rw [hiff, htop_eq, SimpleGraph.top_adj, (inclusionAnnGraphIso e).symm.injective.ne_iff,
      SimpleGraph.top_adj]
  have hnr_prod : ¬ IsReduced (R₁ × R₂) := fun _ ↦ hnr ⟨fun r ⟨k, hk⟩ ↦ e.injective <| by
    have hr0 : e r = 0 := IsNilpotent.eq_zero ⟨k, by rw [← map_pow, hk, map_zero]⟩
    rw [hr0, map_zero]⟩
  by_cases hred₁ : IsReduced R₁
  · let e' := RingEquiv.prodComm (R := R₁) (S := R₂)
    have hcomp_comm : inclusionAnnGraph (R₂ × R₁) = ⊤ := by
      ext x y
      have hiff : (inclusionAnnGraph (R₂ × R₁)).Adj x y ↔
          (inclusionAnnGraph (R₁ × R₂)).Adj ((inclusionAnnGraphIso e').symm x)
            ((inclusionAnnGraphIso e').symm y) :=
        ((inclusionAnnGraphIso e').symm.map_rel_iff).symm
      have htop_eq : (inclusionAnnGraph (R₁ × R₂)).Adj ((inclusionAnnGraphIso e').symm x)
          ((inclusionAnnGraphIso e').symm y) =
          (⊤ : SimpleGraph (Ring.nonZeroZeroDivisors (R₁ × R₂))).Adj
            ((inclusionAnnGraphIso e').symm x) ((inclusionAnnGraphIso e').symm y) :=
        congrFun (congrFun (congrArg SimpleGraph.Adj hcomp_prod) _) _
      rw [hiff, htop_eq, SimpleGraph.top_adj, (inclusionAnnGraphIso e').symm.injective.ne_iff,
        SimpleGraph.top_adj]
    exact not_complete_prod_of_not_isReduced_left hcomp_comm fun hred₂ ↦ by
      have : IsReduced R₁ := hred₁
      have : IsReduced R₂ := hred₂
      exact hnr_prod inferInstance
  · exact not_complete_prod_of_not_isReduced_left hcomp_prod hred₁

/-- Sharp ACC repair of Theorem 4.3 part `(2)`: if $\Gamma'(R) = \top$,
$Z(R)^*$ is nonempty, and $\Sigma$ satisfies the ascending chain condition
(`WellFoundedGT (annihilatorIdealSet R)`), then $Z(R) \in \mathrm{Ass}(R)$ and hence
$\mathrm{Ass}(R) \neq \emptyset$.

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), Theorem 4.3 part `(2)` (lines 444–455). -/
theorem nonempty_pointAssociatedPrimes_of_complete_of_wellFoundedGT {R : Type*} [CommRing R]
    [WellFoundedGT (annihilatorIdealSet R)] (hnd : (Ring.nonZeroZeroDivisors R).Nonempty)
    (hcomp : inclusionAnnGraph R = ⊤) : (pointAssociatedPrimes R).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hnd
  let m₀ : annihilatorIdealSet R := ⟨elemAnn R x₀, mem_annihilatorIdealSet_iff.mpr ⟨x₀, hx₀, rfl⟩⟩
  obtain ⟨m, -, hm_max⟩ := wellFounded_gt.has_min Set.univ ⟨m₀, Set.mem_univ m₀⟩
  obtain ⟨a, ha, ham⟩ := mem_annihilatorIdealSet_iff.mp m.2
  have hle_max : ∀ {z : Ring.nonZeroZeroDivisors R}, elemAnn R z.1 ≤ elemAnn R a := fun {z} ↦ by
    rcases eq_or_ne (⟨a, ha⟩ : Ring.nonZeroZeroDivisors R) z with heq | hne
    · exact le_of_eq (congrArg (fun u ↦ elemAnn R u.1) heq.symm)
    · have hadj : (inclusionAnnGraph R).Adj ⟨a, ha⟩ z := by rw [hcomp]; exact hne
      rcases (inclusionAnnGraph_adj.mp hadj).2 with haz | hza
      · have : ¬ (elemAnn R a < elemAnn R z.1) := fun hlt ↦
          hm_max ⟨elemAnn R z.1, mem_annihilatorIdealSet_iff.mpr ⟨z.1, z.2, rfl⟩⟩
            (Set.mem_univ _) (show m < ⟨elemAnn R z.1, _⟩ from Subtype.coe_lt_coe.mp (ham ▸ hlt))
        exact (eq_or_lt_of_le haz).elim (fun h ↦ le_of_eq h.symm) fun hlt ↦ absurd hlt this
      · exact hza
  have hZeq : (elemAnn R a : Set R) = Ring.zeroDivisors R := by
    refine Set.Subset.antisymm (coe_elemAnn_subset_zeroDivisors ha.1) fun y hy ↦ ?_
    rcases eq_or_ne y 0 with rfl | hy0
    · exact Submodule.zero_mem _
    · obtain ⟨b, hb_mem, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (elemAnn_ne_bot_iff_mem_zeroDivisors.mpr hy)
      let vb : Ring.nonZeroZeroDivisors R := ⟨b, hb0, y, hy0, mem_elemAnn_iff.mp hb_mem⟩
      exact hle_max (z := vb) (mem_elemAnn_iff.mpr (mul_comm y b ▸ mem_elemAnn_iff.mp hb_mem))
  have hprime : (elemAnn R a).IsPrime := by
    refine ⟨elemAnn_ne_top_iff.mpr ha.1, fun {r s} hrs ↦ ?_⟩
    by_contra! hnot
    have hrs_mem : r * s ∈ Ring.zeroDivisors R := hZeq ▸ hrs
    obtain ⟨t, ht0, hrst⟩ := hrs_mem
    have hr_not : r ∉ Ring.zeroDivisors R := hZeq ▸ hnot.1
    have hs_not : s ∉ Ring.zeroDivisors R := hZeq ▸ hnot.2
    have hst0 : s * t = 0 := by
      by_contra hst_ne
      exact hr_not ⟨s * t, hst_ne, by rw [← mul_assoc]; exact hrst⟩
    exact hs_not ⟨t, ht0, hst0⟩
  exact ⟨elemAnn R a, mem_pointAssociatedPrimes_iff.mpr ⟨hprime, a, rfl⟩⟩

/-- Noetherian repair of Theorem 4.3 part `(2)`: if $R$ is a Noetherian
commutative ring with $Z(R)^*$ nonempty and $\Gamma'(R) = \top$, then
$\mathrm{Ass}(R) \neq \emptyset$.

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), Theorem 4.3 part `(2)` (lines 444–455). -/
theorem nonempty_pointAssociatedPrimes_of_complete_of_isNoetherianRing {R : Type*} [CommRing R]
    [IsNoetherianRing R] (hnd : (Ring.nonZeroZeroDivisors R).Nonempty)
    (hcomp : inclusionAnnGraph R = ⊤) : (pointAssociatedPrimes R).Nonempty := by
  let f : annihilatorIdealSet R ↪o Ideal R := OrderEmbedding.subtype _
  have : WellFoundedGT (annihilatorIdealSet R) := OrderEmbedding.wellFoundedLT f.dual
  exact nonempty_pointAssociatedPrimes_of_complete_of_wellFoundedGT hnd hcomp

/-- $\Gamma'(R)$ is a complete graph if and only if every two elements of $\Sigma$ are comparable.

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), Theorem 4.4 (lines 458–470). -/
theorem inclusionAnnGraph_eq_top_iff_forall_le_or_le {R : Type*} [CommSemiring R] :
    inclusionAnnGraph R = ⊤ ↔
      ∀ I ∈ annihilatorIdealSet R, ∀ J ∈ annihilatorIdealSet R, I ≤ J ∨ J ≤ I := by
  constructor
  · rintro htop I hI J hJ
    obtain ⟨x, hx, rfl⟩ := mem_annihilatorIdealSet_iff.mp hI
    obtain ⟨y, hy, rfl⟩ := mem_annihilatorIdealSet_iff.mp hJ
    rcases eq_or_ne (⟨x, hx⟩ : Ring.nonZeroZeroDivisors R) ⟨y, hy⟩ with heq | hne
    · left; rw [show x = y from congrArg Subtype.val heq]
    · have hadj : (inclusionAnnGraph R).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by rw [htop]; exact hne
      exact (inclusionAnnGraph_adj.mp hadj).2
  · intro hchain
    ext x y
    by_cases hxy : x = y
    · simp [hxy]
    · simp only [SimpleGraph.top_adj, inclusionAnnGraph_adj, hxy, ne_eq, not_false_eq_true,
        true_and, iff_true]
      exact hchain (elemAnn R x.1) (mem_annihilatorIdealSet_iff.mpr ⟨x.1, x.2, rfl⟩)
        (elemAnn R y.1) (mem_annihilatorIdealSet_iff.mpr ⟨y.1, y.2, rfl⟩)

/-- $\Gamma'(R)$ is a complete graph if and only if
$\Sigma = \{\mathrm{ann}_R(x) \mid x \in Z(R)^*\}$ is a chain of ideals of $R$.

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), Theorem 4.4 (lines 458–470). -/
theorem inclusionAnnGraph_eq_top_iff_isChain {R : Type*} [CommSemiring R] :
    inclusionAnnGraph R = ⊤ ↔ IsChain (· ≤ ·) (annihilatorIdealSet R) := by
  rw [inclusionAnnGraph_eq_top_iff_forall_le_or_le]
  exact ⟨fun h I hI J hJ _ ↦ h I hI J hJ, fun h I hI J hJ ↦ h.total hI hJ⟩

end CompleteProperties

end Papers.arxiv_2606_15498
