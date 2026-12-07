module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vidya S, Prasanna Poojary, Bilal Ahmad
   Rather, Vadiraja Bhatta G R, "Metric Bases of Barycentric and Matching Subdivisions of
   Zero-Divisor Graphs", arXiv:2609.09896 (v1), https://arxiv.org/abs/2609.09896v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.ZarankiewiczBound
public import PaperLib.Combinatorics.SimpleGraph.SubdivisionMetric.Bipartite
public import PaperLib.NumberTheory.PseudoCographsPolar.ZeroDivisorGraph

import PaperLib.Combinatorics.VertexSpan.Metric

/-!
# Setup, Bipartite Partition, Distance Table, and Barycentric Dimension Regimes

Formalizes Section 1 of *Metric Bases of Barycentric and Matching Subdivisions of Zero-Divisor
Graphs* (`arXiv:2609.09896v1`) on canonical `SimpleGraph.zeroDivisorGraph (ZMod (p * q))` and
`SimpleGraph.barycentricSubdivision` carriers under standard Lean axioms:

1. Canonical bipartite isomorphism `zdgBipartiteIso : Γ(ℤ/(pq)ℤ) ≃g K_{p-1, q-1}` aligning the
   two prime-multiple classes `qSet p q` (`S_q`) and `pSet p q` (`S_p`) with `Fin (p - 1)` and
   `Fin (q - 1)`, together with explicit element constructors `qVert` and `pVert`.
2. Canonical barycentric subdivision isomorphism `bsZdgIso`, vertex constructors `bsQVert`,
   `bsPVert`, and `bsSubdivVert` ($u_i^j$), vertex partition sets `bsSq`, `bsSp`, `bsRow` ($U^j$),
   and `bsU` ($U$), and metric code maps `metricCode` ($\delta(v \mid W)$) and
   `orderedMetricCode`.
3. Section 1 results (`fig:bs-z55`, `remark1`, `remar2`, `ET`, `et_concrete_witnesses`) on
   `BS(Γ(ℤ/(pq)ℤ))`.

## Main declarations

* `Papers.arxiv_2609_09896.zdgBipartiteIso`, `qVert`, `pVert`, `qSet`, `pSet`.
* `Papers.arxiv_2609_09896.bsZdgIso`, `bsQVert`, `bsPVert`, `bsSubdivVert`, `bsSq`, `bsSp`,
  `bsRow`, `bsU`, `metricCode`, `orderedMetricCode`.
* `Papers.arxiv_2609_09896.fig_bs_z55`, `remark1`, `remar2`, `ET`, `et_concrete_witnesses`.

## Source correspondence

* `zero_divisor_subdivision_metric_dimension_v3.tex`
  (`arXiv:2609.09896v1`, Section 1, L47–179):
  * `\label{fig:bs-z55}`: `fig_bs_z55`.
  * `\label{remark1}`: `remark1`.
  * `\label{remar2}`: `remar2`.
  * `\label{ET}`: `ET`, `et_concrete_witnesses`.

## Formalization Notes

None for Section 1.
-/

public section

namespace Papers.arxiv_2609_09896

open SimpleGraph

/-! ### 1. Bipartite Structure of `Γ(ℤ/(pq)ℤ)` and Prime Classes `S_q`, `S_p` -/

section ZdgBipartite

/-- Graph isomorphism `Γ(ℤ/(pq)ℤ) ≃g completeBipartiteGraph (Fin (p - 1)) (Fin (q - 1))`
mapping `S_q` (`q`-multiples) to `.inl` and `S_p` (`p`-multiples) to `.inr`. -/
def zdgBipartiteIso {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    SimpleGraph.zeroDivisorGraph (ZMod (p * q)) ≃g
      completeBipartiteGraph (Fin (p - 1)) (Fin (q - 1)) :=
  (zeroDivisorGraphSemiprimeIso hp hq hpq.ne).trans
    (completeBipartiteGraphSwapIso (Fin (q - 1)) (Fin (p - 1)))

/-- Definitional expansion of `zdgBipartiteIso`. -/
theorem zdgBipartiteIso_def {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    zdgBipartiteIso hp hq hpq =
      (zeroDivisorGraphSemiprimeIso hp hq hpq.ne).trans
        (completeBipartiteGraphSwapIso (Fin (q - 1)) (Fin (p - 1))) := by rfl

/-- The `j`-th vertex `q_{j+1}` in the `q`-multiple class `S_q` of `Γ(ℤ/(pq)ℤ)`. -/
def qVert {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (j : Fin (p - 1)) :
    Ring.nonZeroZeroDivisors (ZMod (p * q)) :=
  (zdgBipartiteIso hp hq hpq).symm (.inl j)

theorem qVert_def {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (j : Fin (p - 1)) :
    qVert hp hq hpq j = (zdgBipartiteIso hp hq hpq).symm (.inl j) := by rfl

/-- The `i`-th vertex `p_{i+1}` in the `p`-multiple class `S_p` of `Γ(ℤ/(pq)ℤ)`. -/
def pVert {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (i : Fin (q - 1)) :
    Ring.nonZeroZeroDivisors (ZMod (p * q)) :=
  (zdgBipartiteIso hp hq hpq).symm (.inr i)

theorem pVert_def {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (i : Fin (q - 1)) :
    pVert hp hq hpq i = (zdgBipartiteIso hp hq hpq).symm (.inr i) := by rfl

/-- The underlying residue of `qVert hp hq hpq j` in `ZMod (p * q)` is `q * (j + 1)`. -/
@[simp] theorem qVert_val {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (j : Fin (p - 1)) :
    ((qVert hp hq hpq j : Ring.nonZeroZeroDivisors (ZMod (p * q))).1 : ZMod (p * q)) =
      ((q * (j.1 + 1) : ℕ) : ZMod (p * q)) := by
  have hswap : (completeBipartiteGraphSwapIso (Fin (q - 1)) (Fin (p - 1))).symm (.inl j) =
      .inr j := by
    rw [RelIso.symm_apply_eq, completeBipartiteGraphSwapIso_apply_inr]
  change (((zeroDivisorGraphSemiprimeIso hp hq hpq.ne).symm
    ((completeBipartiteGraphSwapIso (Fin (q - 1)) (Fin (p - 1))).symm (.inl j))).1 :
      ZMod (p * q)) = _
  rw [hswap]
  exact zeroDivisorGraphSemiprimeIso_symm_inr hp hq hpq.ne j

/-- The underlying residue of `pVert hp hq hpq i` in `ZMod (p * q)` is `p * (i + 1)`. -/
@[simp] theorem pVert_val {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (i : Fin (q - 1)) :
    ((pVert hp hq hpq i : Ring.nonZeroZeroDivisors (ZMod (p * q))).1 : ZMod (p * q)) =
      ((p * (i.1 + 1) : ℕ) : ZMod (p * q)) := by
  have hswap : (completeBipartiteGraphSwapIso (Fin (q - 1)) (Fin (p - 1))).symm (.inr i) =
      .inl i := by
    rw [RelIso.symm_apply_eq, completeBipartiteGraphSwapIso_apply_inl]
  change (((zeroDivisorGraphSemiprimeIso hp hq hpq.ne).symm
    ((completeBipartiteGraphSwapIso (Fin (q - 1)) (Fin (p - 1))).symm (.inr i))).1 :
      ZMod (p * q)) = _
  rw [hswap]
  exact zeroDivisorGraphSemiprimeIso_symm_inl hp hq hpq.ne i

@[simp] theorem zdgBipartiteIso_qVert {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (j : Fin (p - 1)) : zdgBipartiteIso hp hq hpq (qVert hp hq hpq j) = .inl j :=
  (zdgBipartiteIso hp hq hpq).apply_symm_apply (.inl j)

@[simp] theorem zdgBipartiteIso_pVert {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (i : Fin (q - 1)) : zdgBipartiteIso hp hq hpq (pVert hp hq hpq i) = .inr i :=
  (zdgBipartiteIso hp hq hpq).apply_symm_apply (.inr i)

@[simp] theorem zdgBipartiteIso_symm_inl {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (j : Fin (p - 1)) : (zdgBipartiteIso hp hq hpq).symm (.inl j) = qVert hp hq hpq j := by rfl

@[simp] theorem zdgBipartiteIso_symm_inr {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (i : Fin (q - 1)) : (zdgBipartiteIso hp hq hpq).symm (.inr i) = pVert hp hq hpq i := by rfl

/-- `qVert` is injective. -/
theorem qVert_injective {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    Function.Injective (qVert hp hq hpq) :=
  (zdgBipartiteIso hp hq hpq).symm.injective.comp Sum.inl_injective

/-- `pVert` is injective. -/
theorem pVert_injective {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    Function.Injective (pVert hp hq hpq) :=
  (zdgBipartiteIso hp hq hpq).symm.injective.comp Sum.inr_injective

@[simp] theorem qVert_inj {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {j₁ j₂ : Fin (p - 1)} : qVert hp hq hpq j₁ = qVert hp hq hpq j₂ ↔ j₁ = j₂ :=
  (qVert_injective hp hq hpq).eq_iff

@[simp] theorem pVert_inj {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {i₁ i₂ : Fin (q - 1)} : pVert hp hq hpq i₁ = pVert hp hq hpq i₂ ↔ i₁ = i₂ :=
  (pVert_injective hp hq hpq).eq_iff

@[simp] theorem qVert_ne_pVert {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (j : Fin (p - 1)) (i : Fin (q - 1)) : qVert hp hq hpq j ≠ pVert hp hq hpq i := fun h ↦
  Sum.inl_ne_inr ((zdgBipartiteIso hp hq hpq).symm.injective h)

@[simp] theorem pVert_ne_qVert {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (i : Fin (q - 1)) (j : Fin (p - 1)) : pVert hp hq hpq i ≠ qVert hp hq hpq j :=
  (qVert_ne_pVert hp hq hpq j i).symm

/-- `qVert j` and `pVert i` are always adjacent in `Γ(ℤ/(pq)ℤ)`. -/
theorem qVert_adj_pVert {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (j : Fin (p - 1)) (i : Fin (q - 1)) :
    (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).Adj
      (qVert hp hq hpq j) (pVert hp hq hpq i) := by
  rw [← (zdgBipartiteIso hp hq hpq).map_adj_iff, zdgBipartiteIso_qVert, zdgBipartiteIso_pVert]
  simp

/-- Two `qVert` vertices are never adjacent in `Γ(ℤ/(pq)ℤ)`. -/
theorem not_qVert_adj_qVert {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (j₁ j₂ : Fin (p - 1)) :
    ¬ (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).Adj
      (qVert hp hq hpq j₁) (qVert hp hq hpq j₂) := by
  rw [← (zdgBipartiteIso hp hq hpq).map_adj_iff, zdgBipartiteIso_qVert, zdgBipartiteIso_qVert]
  simp

/-- Two `pVert` vertices are never adjacent in `Γ(ℤ/(pq)ℤ)`. -/
theorem not_pVert_adj_pVert {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (i₁ i₂ : Fin (q - 1)) :
    ¬ (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).Adj
      (pVert hp hq hpq i₁) (pVert hp hq hpq i₂) := by
  rw [← (zdgBipartiteIso hp hq hpq).map_adj_iff, zdgBipartiteIso_pVert, zdgBipartiteIso_pVert]
  simp

/-- The class `S_q` of nonzero zero divisors of `ZMod (p * q)` with `gcd(x, pq) = q`. -/
def qSet (p q : ℕ) : Set (Ring.nonZeroZeroDivisors (ZMod (p * q))) :=
  {x | Nat.gcd x.1.val (p * q) = q}

/-- The class `S_p` of nonzero zero divisors of `ZMod (p * q)` with `gcd(x, pq) = p`. -/
def pSet (p q : ℕ) : Set (Ring.nonZeroZeroDivisors (ZMod (p * q))) :=
  {x | Nat.gcd x.1.val (p * q) = p}

theorem qSet_def (p q : ℕ) :
    qSet p q = {x | Nat.gcd x.1.val (p * q) = q} := by rfl

theorem pSet_def (p q : ℕ) :
    pSet p q = {x | Nat.gcd x.1.val (p * q) = p} := by rfl

@[simp] theorem mem_qSet {p q : ℕ} {x : Ring.nonZeroZeroDivisors (ZMod (p * q))} :
    x ∈ qSet p q ↔ Nat.gcd x.1.val (p * q) = q := by rfl

@[simp] theorem mem_pSet {p q : ℕ} {x : Ring.nonZeroZeroDivisors (ZMod (p * q))} :
    x ∈ pSet p q ↔ Nat.gcd x.1.val (p * q) = p := by rfl

/-- `qSet p q` coincides with `ZMod.zeroDivisorStratum (p * q) q` whenever `p * q ≠ 0`. -/
theorem qSet_eq_zeroDivisorStratum (p q : ℕ) [NeZero (p * q)] :
    qSet p q = ZMod.zeroDivisorStratum (p * q) q := by
  rw [qSet, ZMod.zeroDivisorStratum_def]

/-- `pSet p q` coincides with `ZMod.zeroDivisorStratum (p * q) p` whenever `p * q ≠ 0`. -/
theorem pSet_eq_zeroDivisorStratum (p q : ℕ) [NeZero (p * q)] :
    pSet p q = ZMod.zeroDivisorStratum (p * q) p := by
  rw [pSet, ZMod.zeroDivisorStratum_def]

/-- `qVert` lies in `S_q = qSet p q`. -/
theorem qVert_mem_qSet {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (j : Fin (p - 1)) : qVert hp hq hpq j ∈ qSet p q := by
  let _ : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  rw [mem_qSet, qVert_val]
  have hlt : q * (j.1 + 1) < p * q := by
    have := j.isLt; rw [mul_comm p q]; exact Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
  rw [ZMod.val_natCast_of_lt hlt, mul_comm p q, Nat.gcd_mul_left]
  have hcop : Nat.Coprime (j.1 + 1) p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by omega))).symm
  rw [hcop.gcd_eq_one, mul_one]

/-- `pVert` lies in `S_p = pSet p q`. -/
theorem pVert_mem_pSet {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (i : Fin (q - 1)) : pVert hp hq hpq i ∈ pSet p q := by
  let _ : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  rw [mem_pSet, pVert_val]
  have hlt : p * (i.1 + 1) < p * q :=
    Nat.mul_lt_mul_of_pos_left (by have := i.isLt; omega) hp.pos
  rw [ZMod.val_natCast_of_lt hlt, Nat.gcd_mul_left]
  have hcop : Nat.Coprime (i.1 + 1) q :=
    (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by omega))).symm
  rw [hcop.gcd_eq_one, mul_one]

/-- The classes `S_q` and `S_p` are disjoint. -/
theorem disjoint_qSet_pSet {p q : ℕ} (hpq : p < q) :
    Disjoint (qSet p q) (pSet p q) :=
  Set.disjoint_left.mpr fun _ hx hy ↦ hpq.ne' (hx.symm.trans hy)

/-- `qSet p q` coincides with `Set.range (qVert hp hq hpq)`. -/
theorem qSet_eq_range_qVert {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    qSet p q = Set.range (qVert hp hq hpq) := by
  ext x; constructor
  · intro hx
    cases h : zdgBipartiteIso hp hq hpq x with
    | inl j =>
      exact ⟨j, (zdgBipartiteIso hp hq hpq).injective (by simp [h])⟩
    | inr i =>
      have hx' : x = pVert hp hq hpq i :=
        (zdgBipartiteIso hp hq hpq).injective (by simp [h])
      subst hx'
      exact False.elim (Set.disjoint_left.mp (disjoint_qSet_pSet hpq)
        hx (pVert_mem_pSet hp hq hpq i))
  · rintro ⟨j, rfl⟩; exact qVert_mem_qSet hp hq hpq j

/-- `pSet p q` coincides with `Set.range (pVert hp hq hpq)`. -/
theorem pSet_eq_range_pVert {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    pSet p q = Set.range (pVert hp hq hpq) := by
  ext x; constructor
  · intro hx
    cases h : zdgBipartiteIso hp hq hpq x with
    | inl j =>
      have hx' : x = qVert hp hq hpq j :=
        (zdgBipartiteIso hp hq hpq).injective (by simp [h])
      subst hx'
      exact False.elim (Set.disjoint_left.mp (disjoint_qSet_pSet hpq)
        (qVert_mem_qSet hp hq hpq j) hx)
    | inr i =>
      exact ⟨i, (zdgBipartiteIso hp hq hpq).injective (by simp [h])⟩
  · rintro ⟨i, rfl⟩; exact pVert_mem_pSet hp hq hpq i

/-- `S_q` has cardinality `p - 1`. -/
theorem ncard_qSet {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    (qSet p q).ncard = p - 1 := by
  rw [qSet_eq_range_qVert hp hq hpq,
    Set.ncard_range_of_injective (qVert_injective hp hq hpq), Nat.card_fin]

/-- `S_p` has cardinality `q - 1`. -/
theorem ncard_pSet {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    (pSet p q).ncard = q - 1 := by
  rw [pSet_eq_range_pVert hp hq hpq,
    Set.ncard_range_of_injective (pVert_injective hp hq hpq), Nat.card_fin]

/-- Every nonzero zero divisor of `ZMod (p * q)` lies in `S_q ∪ S_p`. -/
theorem qSet_union_pSet_eq_univ {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    qSet p q ∪ pSet p q = Set.univ := by
  rw [qSet_eq_range_qVert hp hq hpq, pSet_eq_range_pVert hp hq hpq]
  ext x; simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
  cases h : zdgBipartiteIso hp hq hpq x with
  | inl j => exact Or.inl ⟨j, (zdgBipartiteIso hp hq hpq).injective (by simp [h])⟩
  | inr i => exact Or.inr ⟨i, (zdgBipartiteIso hp hq hpq).injective (by simp [h])⟩

/-- `Γ(ℤ/(pq)ℤ)` is connected for primes `p < q`. -/
theorem connected_zdg {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).Connected := by
  let _ : Nonempty (Fin (p - 1)) := ⟨⟨0, Nat.sub_pos_of_lt hp.one_lt⟩⟩
  let _ : Nonempty (Fin (q - 1)) := ⟨⟨0, Nat.sub_pos_of_lt hq.one_lt⟩⟩
  exact (zdgBipartiteIso hp hq hpq).connected_iff.mpr connected_completeBipartiteGraph

/-- Metric dimension of `Γ(ℤ/(pq)ℤ)` for primes `p < q`: `p + q - 4`. -/
theorem metricDim_zdg {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).metricDim = p + q - 4 := by
  have hp2 := hp.two_le; have hq2 := hq.two_le
  rw [(zdgBipartiteIso hp hq hpq).metricDim_eq,
    metricDim_completeBipartiteGraph (by omega) (by omega) (by omega)]
  omega

end ZdgBipartite

/-! ### 2. Barycentric Subdivision `BS(Γ(ℤ/(pq)ℤ))` and Metric Codes -/

section BarycentricAndCodes

/-- Canonical graph isomorphism `BS(Γ(ℤ/(pq)ℤ)) ≃g BS(K_{p-1, q-1})`. -/
def bsZdgIso {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision ≃g
      (completeBipartiteGraph (Fin (p - 1)) (Fin (q - 1))).barycentricSubdivision :=
  (zdgBipartiteIso hp hq hpq).barycentricSubdivision

theorem bsZdgIso_def {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    bsZdgIso hp hq hpq = (zdgBipartiteIso hp hq hpq).barycentricSubdivision := by rfl

/-- The original vertex `q_{j+1} ∈ S_q` inside `BS(Γ(ℤ/(pq)ℤ))`. -/
def bsQVert {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (j : Fin (p - 1)) :
    Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).edgeSet :=
  .inl (qVert hp hq hpq j)

theorem bsQVert_def {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (j : Fin (p - 1)) :
    bsQVert hp hq hpq j = .inl (qVert hp hq hpq j) := by rfl

/-- The original vertex `p_{i+1} ∈ S_p` inside `BS(Γ(ℤ/(pq)ℤ))`. -/
def bsPVert {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (i : Fin (q - 1)) :
    Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).edgeSet :=
  .inl (pVert hp hq hpq i)

theorem bsPVert_def {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (i : Fin (q - 1)) :
    bsPVert hp hq hpq i = .inl (pVert hp hq hpq i) := by rfl

/-- The barycentric subdivision vertex `u_{i+1}^{j+1}` on edge `s(q_{j+1}, p_{i+1})`. -/
def bsSubdivVert {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (i : Fin (q - 1)) (j : Fin (p - 1)) :
    Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).edgeSet :=
  (bsZdgIso hp hq hpq).symm (.inr (bsBipartiteEdge (p - 1) (q - 1) j i))

theorem bsSubdivVert_def {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (i : Fin (q - 1)) (j : Fin (p - 1)) :
    bsSubdivVert hp hq hpq i j =
      (bsZdgIso hp hq hpq).symm (.inr (bsBipartiteEdge (p - 1) (q - 1) j i)) := by rfl

/-- The barycentric subdivision vertex `bsSubdivVert hp hq hpq i j` equals `.inr` of the edge
`s(qVert hp hq hpq j, pVert hp hq hpq i)` in `Γ(ℤ/(pq)ℤ)`. -/
theorem bsSubdivVert_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (i : Fin (q - 1)) (j : Fin (p - 1)) :
    bsSubdivVert hp hq hpq i j =
      .inr ⟨s(qVert hp hq hpq j, pVert hp hq hpq i), qVert_adj_pVert hp hq hpq j i⟩ := by
  apply (bsZdgIso hp hq hpq).injective
  rw [bsSubdivVert, (bsZdgIso hp hq hpq).apply_symm_apply _]
  apply congrArg Sum.inr
  apply Subtype.ext
  change (bsBipartiteEdge (p - 1) (q - 1) j i).1 =
    Sym2.map (zdgBipartiteIso hp hq hpq) s(qVert hp hq hpq j, pVert hp hq hpq i)
  simp [bsBipartiteEdge_val]

@[simp] theorem bsZdgIso_bsQVert {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (j : Fin (p - 1)) : bsZdgIso hp hq hpq (bsQVert hp hq hpq j) = .inl (.inl j) := by
  simp [bsZdgIso, bsQVert]

@[simp] theorem bsZdgIso_bsPVert {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (i : Fin (q - 1)) : bsZdgIso hp hq hpq (bsPVert hp hq hpq i) = .inl (.inr i) := by
  simp [bsZdgIso, bsPVert]

@[simp] theorem bsZdgIso_bsSubdivVert {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (i : Fin (q - 1)) (j : Fin (p - 1)) :
    bsZdgIso hp hq hpq (bsSubdivVert hp hq hpq i j) =
      .inr (bsBipartiteEdge (p - 1) (q - 1) j i) :=
  (bsZdgIso hp hq hpq).apply_symm_apply _

@[simp] theorem bsZdgIso_symm_inl_inl {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (j : Fin (p - 1)) : (bsZdgIso hp hq hpq).symm (.inl (.inl j)) = bsQVert hp hq hpq j := by rfl

@[simp] theorem bsZdgIso_symm_inl_inr {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (i : Fin (q - 1)) : (bsZdgIso hp hq hpq).symm (.inl (.inr i)) = bsPVert hp hq hpq i := by rfl

@[simp] theorem bsZdgIso_symm_inr {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (j : Fin (p - 1)) (i : Fin (q - 1)) :
    (bsZdgIso hp hq hpq).symm (.inr (bsBipartiteEdge (p - 1) (q - 1) j i)) =
      bsSubdivVert hp hq hpq i j := by rfl

@[simp] theorem bsQVert_inj {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {j₁ j₂ : Fin (p - 1)} : bsQVert hp hq hpq j₁ = bsQVert hp hq hpq j₂ ↔ j₁ = j₂ := by
  simp [bsQVert]

@[simp] theorem bsPVert_inj {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {i₁ i₂ : Fin (q - 1)} : bsPVert hp hq hpq i₁ = bsPVert hp hq hpq i₂ ↔ i₁ = i₂ := by
  simp [bsPVert]

@[simp] theorem bsSubdivVert_inj {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {i₁ i₂ : Fin (q - 1)} {j₁ j₂ : Fin (p - 1)} :
    bsSubdivVert hp hq hpq i₁ j₁ = bsSubdivVert hp hq hpq i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂ := by
  rw [← (bsZdgIso hp hq hpq).injective.eq_iff, bsZdgIso_bsSubdivVert, bsZdgIso_bsSubdivVert,
    Sum.inr.injEq, bsBipartiteEdge_inj, and_comm]

@[simp] theorem bsQVert_ne_bsPVert {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (j : Fin (p - 1)) (i : Fin (q - 1)) : bsQVert hp hq hpq j ≠ bsPVert hp hq hpq i := by
  simp [bsQVert, bsPVert]

@[simp] theorem bsQVert_ne_bsSubdivVert {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (j : Fin (p - 1)) (i : Fin (q - 1)) (m : Fin (p - 1)) :
    bsQVert hp hq hpq j ≠ bsSubdivVert hp hq hpq i m := fun h ↦ by
  have := congrArg (bsZdgIso hp hq hpq) h
  simp at this

@[simp] theorem bsPVert_ne_bsSubdivVert {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (i : Fin (q - 1)) (k : Fin (q - 1)) (j : Fin (p - 1)) :
    bsPVert hp hq hpq i ≠ bsSubdivVert hp hq hpq k j := fun h ↦ by
  have := congrArg (bsZdgIso hp hq hpq) h
  simp at this

/-- Elimination principle for vertices of `BS(Γ(ℤ/(pq)ℤ))` into `bsQVert`, `bsPVert`, and
`bsSubdivVert`. -/
theorem bsZdgVertex_ind {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {P : Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).edgeSet → Prop}
    (hq_ind : ∀ j : Fin (p - 1), P (bsQVert hp hq hpq j))
    (hp_ind : ∀ i : Fin (q - 1), P (bsPVert hp hq hpq i))
    (hu_ind : ∀ (i : Fin (q - 1)) (j : Fin (p - 1)), P (bsSubdivVert hp hq hpq i j))
    (x : Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).edgeSet) : P x := by
  have h := fun y ↦ bsBipartiteVertex_ind (a := p - 1) (b := q - 1)
    (P := fun y ↦ P ((bsZdgIso hp hq hpq).symm y)) hq_ind hp_ind (fun j i ↦ hu_ind i j) y
  simpa using h (bsZdgIso hp hq hpq x)

/-- The image of `S_q` inside `BS(Γ(ℤ/(pq)ℤ))`. -/
def bsSq (p q : ℕ) :
    Set (Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).edgeSet) :=
  Sum.inl '' qSet p q

/-- The image of `S_p` inside `BS(Γ(ℤ/(pq)ℤ))`. -/
def bsSp (p q : ℕ) :
    Set (Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).edgeSet) :=
  Sum.inl '' pSet p q

/-- The row `U^{j+1} = {u_i^{j+1} : 1 ≤ i ≤ q - 1}` of subdivision vertices adjacent to
`q_{j+1}` in `BS(Γ(ℤ/(pq)ℤ))`. -/
def bsRow {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (j : Fin (p - 1)) :
    Set (Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).edgeSet) :=
  Set.range fun i : Fin (q - 1) ↦ bsSubdivVert hp hq hpq i j

/-- The set `U` of all edge-subdivision vertices in `BS(Γ(ℤ/(pq)ℤ))`. -/
def bsU (p q : ℕ) :
    Set (Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).edgeSet) :=
  Set.range Sum.inr

theorem bsSq_def (p q : ℕ) : bsSq p q = Sum.inl '' qSet p q := by rfl
theorem bsSp_def (p q : ℕ) : bsSp p q = Sum.inl '' pSet p q := by rfl
theorem bsRow_def {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (j : Fin (p - 1)) :
    bsRow hp hq hpq j = Set.range fun i : Fin (q - 1) ↦ bsSubdivVert hp hq hpq i j := by rfl
theorem bsU_def (p q : ℕ) : bsU p q = Set.range Sum.inr := by rfl

@[simp] theorem bsQVert_mem_bsSq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (j : Fin (p - 1)) : bsQVert hp hq hpq j ∈ bsSq p q :=
  Set.mem_image_of_mem _ (qVert_mem_qSet hp hq hpq j)

@[simp] theorem bsPVert_mem_bsSp {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (i : Fin (q - 1)) : bsPVert hp hq hpq i ∈ bsSp p q :=
  Set.mem_image_of_mem _ (pVert_mem_pSet hp hq hpq i)

@[simp] theorem bsSubdivVert_mem_bsRow {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (i : Fin (q - 1)) (j : Fin (p - 1)) : bsSubdivVert hp hq hpq i j ∈ bsRow hp hq hpq j :=
  ⟨i, rfl⟩

@[simp] theorem bsSubdivVert_mem_bsU {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (i : Fin (q - 1)) (j : Fin (p - 1)) : bsSubdivVert hp hq hpq i j ∈ bsU p q := by
  rw [bsSubdivVert_eq]; exact ⟨_, rfl⟩

/-- `bsZdgIso` maps `bsSq p q` onto `barycentricLeft (p - 1) (q - 1)`. -/
@[simp] theorem image_bsSq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    bsZdgIso hp hq hpq '' bsSq p q = barycentricLeft (p - 1) (q - 1) := by
  rw [bsSq_def, qSet_eq_range_qVert hp hq hpq, barycentricLeft_def]
  ext x; constructor
  · rintro ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, rfl⟩; exact ⟨j, (bsZdgIso_bsQVert hp hq hpq j).symm⟩
  · rintro ⟨j, rfl⟩
    exact ⟨bsQVert hp hq hpq j, ⟨qVert hp hq hpq j, ⟨j, rfl⟩, rfl⟩, bsZdgIso_bsQVert hp hq hpq j⟩

/-- `bsZdgIso` maps `bsSp p q` onto `barycentricRight (p - 1) (q - 1)`. -/
@[simp] theorem image_bsSp {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    bsZdgIso hp hq hpq '' bsSp p q = barycentricRight (p - 1) (q - 1) := by
  rw [bsSp_def, pSet_eq_range_pVert hp hq hpq, barycentricRight_def]
  ext x; constructor
  · rintro ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩; exact ⟨i, (bsZdgIso_bsPVert hp hq hpq i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨bsPVert hp hq hpq i, ⟨pVert hp hq hpq i, ⟨i, rfl⟩, rfl⟩, bsZdgIso_bsPVert hp hq hpq i⟩

theorem mem_bsSq_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {x : Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).edgeSet} :
    x ∈ bsSq p q ↔ ∃ j : Fin (p - 1), x = bsQVert hp hq hpq j := by
  rw [← (bsZdgIso hp hq hpq).injective.mem_set_image, image_bsSq, mem_barycentricLeft_iff]
  refine exists_congr fun j ↦ ?_
  rw [← bsZdgIso_bsQVert hp hq hpq j, (bsZdgIso hp hq hpq).injective.eq_iff]

theorem mem_bsSp_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {x : Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).edgeSet} :
    x ∈ bsSp p q ↔ ∃ i : Fin (q - 1), x = bsPVert hp hq hpq i := by
  rw [← (bsZdgIso hp hq hpq).injective.mem_set_image, image_bsSp, mem_barycentricRight_iff]
  refine exists_congr fun i ↦ ?_
  rw [← bsZdgIso_bsPVert hp hq hpq i, (bsZdgIso hp hq hpq).injective.eq_iff]

theorem mem_bsRow_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) {j : Fin (p - 1)}
    {x : Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).edgeSet} :
    x ∈ bsRow hp hq hpq j ↔ ∃ i : Fin (q - 1), x = bsSubdivVert hp hq hpq i j := by
  simp only [bsRow_def, Set.mem_range, eq_comm]

theorem mem_bsU_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {x : Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).edgeSet} :
    x ∈ bsU p q ↔ ∃ (i : Fin (q - 1)) (j : Fin (p - 1)), x = bsSubdivVert hp hq hpq i j := by
  induction x using bsZdgVertex_ind hp hq hpq with
  | hq_ind j =>
    exact ⟨fun h ↦ False.elim (by simp [bsU_def, bsQVert_def] at h),
      fun ⟨i, m, h⟩ ↦ False.elim (bsQVert_ne_bsSubdivVert hp hq hpq j i m h)⟩
  | hp_ind i =>
    exact ⟨fun h ↦ False.elim (by simp [bsU_def, bsPVert_def] at h),
      fun ⟨k, j, h⟩ ↦ False.elim (bsPVert_ne_bsSubdivVert hp hq hpq i k j h)⟩
  | hu_ind i j =>
    exact ⟨fun _ ↦ ⟨i, j, rfl⟩, fun _ ↦ bsSubdivVert_mem_bsU hp hq hpq i j⟩

/-- `bsZdgIso` maps `bsRow hp hq hpq j` onto `barycentricRow (p - 1) (q - 1) j`. -/
@[simp] theorem image_bsRow {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (j : Fin (p - 1)) :
    bsZdgIso hp hq hpq '' bsRow hp hq hpq j = barycentricRow (p - 1) (q - 1) j := by
  rw [bsRow_def, barycentricRow_def, ← Set.range_comp]
  exact congrArg Set.range (funext fun i ↦ bsZdgIso_bsSubdivVert hp hq hpq i j)

/-- `bsZdgIso` maps `bsU p q` onto `barycentricSubdivVerts (p - 1) (q - 1)`. -/
@[simp] theorem image_bsU {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    bsZdgIso hp hq hpq '' bsU p q = barycentricSubdivVerts (p - 1) (q - 1) := by
  ext x; simp only [Set.mem_image, bsU_def, Set.mem_range, mem_barycentricSubdivVerts_iff]
  constructor
  · rintro ⟨_, ⟨e, rfl⟩, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨e, rfl⟩
    refine ⟨(bsZdgIso hp hq hpq).symm (.inr e), ?_,
      (bsZdgIso hp hq hpq).apply_symm_apply _⟩
    let pr := (bsBipartiteEdgeEquiv (p - 1) (q - 1)).symm e
    have he : e = bsBipartiteEdge (p - 1) (q - 1) pr.1 pr.2 :=
      ((bsBipartiteEdgeEquiv (p - 1) (q - 1)).apply_symm_apply e).symm
    rw [he, bsZdgIso_symm_inr, bsSubdivVert_eq]; exact ⟨_, rfl⟩

/-- The rows `bsRow hp hq hpq j` partition `bsU p q`: `⋃ j, U^{j+1} = U`. -/
theorem iUnion_bsRow_eq_bsU {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    (⋃ j : Fin (p - 1), bsRow hp hq hpq j) = bsU p q := by
  apply (bsZdgIso hp hq hpq).injective.image_injective
  rw [Set.image_iUnion, image_bsU]
  simp only [image_bsRow]
  exact iUnion_barycentricRow_eq (p - 1) (q - 1)

/-- Vertex partition `V(BS(Γ(ℤ/(pq)ℤ))) = S_q ∪ S_p ∪ U`. -/
theorem bsSq_union_bsSp_union_bsU_eq_univ {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) :
    bsSq p q ∪ bsSp p q ∪ bsU p q = Set.univ := by
  ext x; simp only [Set.mem_union, Set.mem_univ, iff_true]
  induction x using bsZdgVertex_ind hp hq hpq with
  | hq_ind j => exact Or.inl (Or.inl (bsQVert_mem_bsSq hp hq hpq j))
  | hp_ind i => exact Or.inl (Or.inr (bsPVert_mem_bsSp hp hq hpq i))
  | hu_ind i j => exact Or.inr (bsSubdivVert_mem_bsU hp hq hpq i j)

/-- `BS(Γ(ℤ/(pq)ℤ))` is connected for primes `p < q`. -/
theorem connected_bsZdg {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.Connected :=
  (connected_zdg hp hq hpq).barycentricSubdivision

/-- The metric representation (metric code) `δ(v | W)` of a vertex `v` with respect to a subset
`W : Set V` in `G`. -/
noncomputable def metricCode {V : Type*} (G : SimpleGraph V) (W : Set V) (v : V) : W → ℕ :=
  fun w ↦ G.dist v w.1

theorem metricCode_def {V : Type*} (G : SimpleGraph V) (W : Set V) (v : V) :
    metricCode G W v = fun w ↦ G.dist v w.1 := by rfl

@[simp] theorem metricCode_apply {V : Type*} (G : SimpleGraph V) (W : Set V) (v : V) (w : W) :
    metricCode G W v w = G.dist v w.1 := by rfl

theorem metricCode_eq_iff {V : Type*} (G : SimpleGraph V) (W : Set V) (x y : V) :
    metricCode G W x = metricCode G W y ↔ ∀ w ∈ W, G.dist x w = G.dist y w := by
  simp only [funext_iff, metricCode_apply, Subtype.forall]

/-- On a connected graph, `W` is a metric generator (resolving set) iff `metricCode G W` is
injective. -/
theorem injective_metricCode_iff_isMetricGenerator {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (W : Set V) :
    Function.Injective (metricCode G W) ↔ G.IsMetricGenerator W := by
  rw [hG.isMetricGenerator_iff_dist]
  constructor
  · intro hinj x y hxy
    by_contra hnot; push Not at hnot
    exact hxy (hinj ((metricCode_eq_iff G W x y).mpr fun w hw ↦ by
      rw [dist_comm, hnot w hw, dist_comm]))
  · intro hgen x y heq
    by_contra hxy
    obtain ⟨w, hw, hne⟩ := hgen hxy
    exact hne (by rw [dist_comm, (metricCode_eq_iff G W x y).mp heq w hw, dist_comm])

/-- Ordered metric representation `δ(v | W)` with respect to an ordered list `W : List V`. -/
noncomputable def orderedMetricCode {V : Type*} (G : SimpleGraph V) (W : List V) (v : V) :
    Fin W.length → ℕ :=
  fun k ↦ G.dist v (W.get k)

theorem orderedMetricCode_def {V : Type*} (G : SimpleGraph V) (W : List V) (v : V) :
    orderedMetricCode G W v = fun k ↦ G.dist v (W.get k) := by rfl

@[simp] theorem orderedMetricCode_apply {V : Type*} (G : SimpleGraph V) (W : List V) (v : V)
    (k : Fin W.length) : orderedMetricCode G W v k = G.dist v (W.get k) := by rfl

/-- On a connected graph, `orderedMetricCode G W` is injective iff `{w | w ∈ W}` is a metric
generator. -/
theorem injective_orderedMetricCode_iff {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (W : List V) :
    Function.Injective (orderedMetricCode G W) ↔ G.IsMetricGenerator ({v | v ∈ W} : Set V) := by
  rw [← injective_metricCode_iff_isMetricGenerator hG]
  refine ⟨fun hinj x y hxy ↦ hinj (funext fun k ↦ ?_),
    fun hinj x y hxy ↦ hinj (funext fun ⟨w, hw⟩ ↦ ?_)⟩
  · exact (metricCode_eq_iff G _ x y).mp hxy (W.get k) (List.get_mem W k)
  · obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hw
    exact congrFun hxy k

end BarycentricAndCodes

/-! ### 3. Section 1 Results (`fig:bs-z55`, `remark1`, `remar2`, `ET`) -/

section SectionOneResults

/-- Structural summary of `BS(Γ(ℤ_55))` (`p = 5, q = 11`): four `S_q`-vertices, ten
`S_p`-vertices, `40` subdivision vertices (four rows of `10`), `54` total vertices, and each
subdivision vertex `u_i^j` has closed neighborhood `{q_j, u_i^j, p_i}`. -/
theorem fig_bs_z55 :
    (qSet 5 11).ncard = 4 ∧ (pSet 5 11).ncard = 10 ∧
      Nat.card (SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).edgeSet = 40 ∧
      Nat.card (Ring.nonZeroZeroDivisors (ZMod (5 * 11)) ⊕
        (SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).edgeSet) = 54 ∧
      (∀ j : Fin 4,
        (bsRow (p := 5) (q := 11) (by decide) (by decide) (by decide) j).ncard = 10) ∧
      ∀ (i : Fin 10) (j : Fin 4),
        (SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).barycentricSubdivision.closedNeighborSet
            (bsSubdivVert (p := 5) (q := 11) (by decide) (by decide) (by decide) i j) =
          {bsQVert (p := 5) (q := 11) (by decide) (by decide) (by decide) j,
           bsSubdivVert (p := 5) (q := 11) (by decide) (by decide) (by decide) i j,
           bsPVert (p := 5) (q := 11) (by decide) (by decide) (by decide) i} := by
  have hp : Nat.Prime 5 := by decide
  have hq : Nat.Prime 11 := by decide
  have hpq : 5 < 11 := by decide
  let _ : NeZero (5 * 11) := ⟨by decide⟩
  have hcardE : Nat.card (SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).edgeSet = 40 := by
    rw [Nat.card_congr (zdgBipartiteIso hp hq hpq).mapEdgeSet,
      Nat.card_congr (bsBipartiteEdgeEquiv (5 - 1) (11 - 1)).symm,
      Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hcardV :
      Nat.card (Ring.nonZeroZeroDivisors (ZMod (5 * 11)) ⊕
        (SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).edgeSet) = 54 := by
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, hcardE,
      Nat.card_congr (zdgBipartiteIso hp hq hpq).toEquiv,
      Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  refine ⟨ncard_qSet hp hq hpq, ncard_pSet hp hq hpq, hcardE, hcardV, fun j ↦ ?_, fun i j ↦ ?_⟩
  · rw [← Set.ncard_image_of_injective _ (bsZdgIso hp hq hpq).injective,
      image_bsRow, ncard_barycentricRow]
  · apply (bsZdgIso hp hq hpq).injective.image_injective
    rw [(bsZdgIso hp hq hpq).image_closedNeighborSet, bsZdgIso_bsSubdivVert,
      closedNeighborSet_barycentricSubdivision_completeBipartiteGraph_inr,
      Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton,
      bsZdgIso_bsQVert, bsZdgIso_bsSubdivVert, bsZdgIso_bsPVert]

/-- Closed neighborhood identities and the full shortest-path distance table on `BS(Γ(ℤ/(pq)ℤ))`
for distinct primes `p < q`. -/
theorem remark1 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    (∀ i : Fin (q - 1),
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.closedNeighborSet
          (bsPVert hp hq hpq i) =
        insert (bsPVert hp hq hpq i)
          (Set.range fun j : Fin (p - 1) ↦ bsSubdivVert hp hq hpq i j)) ∧
    (∀ j : Fin (p - 1),
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.closedNeighborSet
          (bsQVert hp hq hpq j) =
        insert (bsQVert hp hq hpq j) (bsRow hp hq hpq j)) ∧
    (∀ (i : Fin (q - 1)) (j : Fin (p - 1)),
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.closedNeighborSet
          (bsSubdivVert hp hq hpq i j) =
        {bsPVert hp hq hpq i, bsSubdivVert hp hq hpq i j, bsQVert hp hq hpq j}) ∧
    (∀ {i k : Fin (q - 1)}, i ≠ k →
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.dist
        (bsPVert hp hq hpq i) (bsPVert hp hq hpq k) = 4) ∧
    (∀ {j m : Fin (p - 1)}, j ≠ m →
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.dist
        (bsQVert hp hq hpq j) (bsQVert hp hq hpq m) = 4) ∧
    (∀ (i : Fin (q - 1)) (j : Fin (p - 1)),
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.dist
        (bsPVert hp hq hpq i) (bsQVert hp hq hpq j) = 2) ∧
    (∀ (i k : Fin (q - 1)) (j : Fin (p - 1)),
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.dist
        (bsPVert hp hq hpq i) (bsSubdivVert hp hq hpq k j) = if i = k then 1 else 3) ∧
    (∀ (j m : Fin (p - 1)) (i : Fin (q - 1)),
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.dist
        (bsQVert hp hq hpq j) (bsSubdivVert hp hq hpq i m) = if j = m then 1 else 3) ∧
    (∀ (i k : Fin (q - 1)) (j m : Fin (p - 1)), (i = k ∧ j ≠ m) ∨ (i ≠ k ∧ j = m) →
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.dist
        (bsSubdivVert hp hq hpq i j) (bsSubdivVert hp hq hpq k m) = 2) ∧
    (∀ (i k : Fin (q - 1)) (j m : Fin (p - 1)), i ≠ k → j ≠ m →
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.dist
        (bsSubdivVert hp hq hpq i j) (bsSubdivVert hp hq hpq k m) = 4) := by
  have hp2 := hp.two_le; have hq2 := hq.two_le
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun i j ↦ ?_, fun {i k} hik ↦ ?_, fun {j m} hjm ↦ ?_,
    fun i j ↦ ?_, fun i k j ↦ ?_, fun j m i ↦ ?_, fun i k j m h ↦ ?_, fun i k j m hik hjm ↦ ?_⟩
  · apply (bsZdgIso hp hq hpq).injective.image_injective
    rw [(bsZdgIso hp hq hpq).image_closedNeighborSet, bsZdgIso_bsPVert,
      closedNeighborSet_barycentricSubdivision_completeBipartiteGraph_inl_inr,
      Set.image_insert_eq, bsZdgIso_bsPVert, ← Set.range_comp]
    congr 1; exact congrArg Set.range (funext fun j ↦ (bsZdgIso_bsSubdivVert hp hq hpq i j).symm)
  · apply (bsZdgIso hp hq hpq).injective.image_injective
    rw [(bsZdgIso hp hq hpq).image_closedNeighborSet, bsZdgIso_bsQVert,
      closedNeighborSet_barycentricSubdivision_completeBipartiteGraph_inl_inl,
      Set.image_insert_eq, bsZdgIso_bsQVert, image_bsRow]
  · apply (bsZdgIso hp hq hpq).injective.image_injective
    rw [(bsZdgIso hp hq hpq).image_closedNeighborSet, bsZdgIso_bsSubdivVert,
      closedNeighborSet_barycentricSubdivision_completeBipartiteGraph_inr,
      Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton,
      bsZdgIso_bsPVert, bsZdgIso_bsSubdivVert, bsZdgIso_bsQVert]
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  · rw [← (bsZdgIso hp hq hpq).dist_eq, bsZdgIso_bsPVert, bsZdgIso_bsPVert,
      barycentricSubdivision_completeBipartiteGraph_dist_inl_inr_inr_of_ne (by omega) hik]
  · rw [← (bsZdgIso hp hq hpq).dist_eq, bsZdgIso_bsQVert, bsZdgIso_bsQVert,
      barycentricSubdivision_completeBipartiteGraph_dist_inl_inl_of_ne (by omega) hjm]
  · rw [← (bsZdgIso hp hq hpq).dist_eq, bsZdgIso_bsPVert, bsZdgIso_bsQVert,
      barycentricSubdivision_completeBipartiteGraph_dist_inl_inr_inl]
  · rw [← (bsZdgIso hp hq hpq).dist_eq, bsZdgIso_bsPVert, bsZdgIso_bsSubdivVert,
      barycentricSubdivision_completeBipartiteGraph_dist_inl_inr_inr_edge]
  · rw [← (bsZdgIso hp hq hpq).dist_eq, bsZdgIso_bsQVert, bsZdgIso_bsSubdivVert,
      barycentricSubdivision_completeBipartiteGraph_dist_inl_inl_inr_edge]
  · rw [← (bsZdgIso hp hq hpq).dist_eq, bsZdgIso_bsSubdivVert, bsZdgIso_bsSubdivVert,
      barycentricSubdivision_completeBipartiteGraph_dist_inr_edge_inr_edge]
    rcases h with ⟨rfl, hne⟩ | ⟨hne, rfl⟩
    · simp [hne]
    · simp [hne]
  · rw [← (bsZdgIso hp hq hpq).dist_eq, bsZdgIso_bsSubdivVert, bsZdgIso_bsSubdivVert,
      barycentricSubdivision_completeBipartiteGraph_dist_inr_edge_inr_edge]
    simp [hik, hjm]

/-- Any vertex `x ∉ {p_i, p_j}` outside both `N[p_i]` and `N[p_j]` has equal distance to `p_i`
and `p_j`; equivalently, `x` separates `p_i` and `p_j` iff `x ∈ symmDiff N[p_i] N[p_j]`. -/
theorem remar2 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {i j : Fin (q - 1)} (hij : i ≠ j)
    (x : Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).edgeSet) :
    (x ≠ bsPVert hp hq hpq i → x ≠ bsPVert hp hq hpq j →
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.dist
        (bsPVert hp hq hpq i) x ≠ 1 →
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.dist
        (bsPVert hp hq hpq j) x ≠ 1 →
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.dist
        (bsPVert hp hq hpq i) x =
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.dist
        (bsPVert hp hq hpq j) x) ∧
    ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.dist
        (bsPVert hp hq hpq i) x ≠
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.dist
        (bsPVert hp hq hpq j) x ↔
      x ∈ symmDiff
        ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.closedNeighborSet
          (bsPVert hp hq hpq i))
        ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.closedNeighborSet
          (bsPVert hp hq hpq j))) := by
  have hp2 := hp.two_le
  refine ⟨fun hxi hxj hi1 hj1 ↦ ?_, ?_⟩
  · rw [← (bsZdgIso hp hq hpq).dist_eq, bsZdgIso_bsPVert] at hi1 hj1 ⊢
    rw [← (bsZdgIso hp hq hpq).dist_eq, bsZdgIso_bsPVert]
    exact barycentricSubdivision_completeBipartiteGraph_dist_eq_of_ne_one i j
      (fun h ↦ hxi ((bsZdgIso hp hq hpq).injective (by simpa using h)))
      (fun h ↦ hxj ((bsZdgIso hp hq hpq).injective (by simpa using h))) hi1 hj1
  · rw [← (bsZdgIso hp hq hpq).dist_eq, ← (bsZdgIso hp hq hpq).dist_eq,
      bsZdgIso_bsPVert, bsZdgIso_bsPVert,
      barycentricSubdivision_completeBipartiteGraph_dist_ne_iff_mem_symmDiff (by omega) hij,
      ← bsZdgIso_bsPVert hp hq hpq i, ← bsZdgIso_bsPVert hp hq hpq j,
      ← (bsZdgIso hp hq hpq).image_closedNeighborSet,
      ← (bsZdgIso hp hq hpq).image_closedNeighborSet,
      ← Set.image_symmDiff (bsZdgIso hp hq hpq).injective]
    exact (bsZdgIso hp hq hpq).injective.mem_set_image

/-- Metric dimension of `BS(Γ(ℤ/(pq)ℤ))` for distinct primes `p < q`:
(1) `q - 2` if `2 * p - 1 ≤ q`; (2) `q - 1` if `q = 2 * p - 3`;
(3) strictly greater than `q - 2` if `p + 1 < q < 2 * p - 3`. -/
theorem ET {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    (2 * p - 1 ≤ q →
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.metricDim = q - 2) ∧
    (q = 2 * p - 3 →
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.metricDim = q - 1) ∧
    (p + 1 < q → q < 2 * p - 3 →
      q - 2 <
        (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).barycentricSubdivision.metricDim) := by
  have hp2 := hp.two_le; have hq2 := hq.two_le
  rw [(bsZdgIso hp hq hpq).metricDim_eq]
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 h4 ↦ ?_⟩
  · rw [metricDim_barycentricSubdivision_completeBipartiteGraph_of_two_mul_le
      (by omega) (by omega)]
    omega
  · rw [metricDim_barycentricSubdivision_completeBipartiteGraph_threshold (by omega) (by omega)]
  · have hlt := lt_metricDim_barycentricSubdivision_completeBipartiteGraph_of_lt_two_mul
      (a := p - 1) (b := q - 1) (by omega) (by omega)
    omega

/-- Concrete non-vacuity check for `ET` across all three regimes: `BS(Γ(ℤ_55))`, `BS(Γ(ℤ_35))`,
and `BS(Γ(ℤ_143))`. -/
theorem et_concrete_witnesses :
    (SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).barycentricSubdivision.metricDim = 9 ∧
    (SimpleGraph.zeroDivisorGraph (ZMod (5 * 7))).barycentricSubdivision.metricDim = 6 ∧
    11 < (SimpleGraph.zeroDivisorGraph (ZMod (11 * 13))).barycentricSubdivision.metricDim :=
  ⟨(ET (p := 5) (q := 11) (by decide) (by decide) (by decide)).1 (by decide),
   (ET (p := 5) (q := 7) (by decide) (by decide) (by decide)).2.1 (by decide),
   (ET (p := 11) (q := 13) (by decide) (by decide) (by decide)).2.2 (by decide) (by decide)⟩

end SectionOneResults

end Papers.arxiv_2609_09896
