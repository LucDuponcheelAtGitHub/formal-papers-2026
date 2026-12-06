module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jnaneshwar Baslingker, Bálint Virág, "The
   Efron-Stein inequality for identically distributed pairs", arXiv:2605.05388,
   https://arxiv.org/abs/2605.05388. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jnaneshwar Baslingker, Bálint Virág, "The
   Efron-Stein inequality for identically distributed pairs", arXiv:2605.05388,
   https://arxiv.org/abs/2605.05388. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Normalized Circulations and Simple Directed Cycles

Canonical structures and measure-theoretic APIs for discrete sourceless circulations, the
circulation polytope, and normalized simple directed cycles on a finite vertex set `S`, supporting
the Krein--Milman and finite-support Efron--Stein proofs in
`Efron-Stein.tex` (lines 196--205).

## Main declarations

* `Papers.arxiv_2605_05388.IsNormalizedCirculation`,
  `Papers.arxiv_2605_05388.isNormalizedCirculation_def`,
  `Papers.arxiv_2605_05388.isNormalizedCirculation_iff`,
  `Papers.arxiv_2605_05388.IsNormalizedCirculation.nonneg`,
  `Papers.arxiv_2605_05388.IsNormalizedCirculation.sum_eq_one`,
  `Papers.arxiv_2605_05388.IsNormalizedCirculation.balance`,
  `Papers.arxiv_2605_05388.IsNormalizedCirculation.le_one`,
  `Papers.arxiv_2605_05388.IsNormalizedCirculation.nonempty`:
  normalized discrete sourceless circulation weights on `S × S`.
* `Papers.arxiv_2605_05388.circPolytope`, `Papers.arxiv_2605_05388.circPolytope_def`,
  `Papers.arxiv_2605_05388.mem_circPolytope`:
  the polytope of normalized circulations on `S × S`.
* `Papers.arxiv_2605_05388.SimpleCycle`, `Papers.arxiv_2605_05388.SimpleCycle.len`,
  `Papers.arxiv_2605_05388.SimpleCycle.vertex`,
  `Papers.arxiv_2605_05388.SimpleCycle.nextVertex`,
  `Papers.arxiv_2605_05388.SimpleCycle.edgeFlow`,
  `Papers.arxiv_2605_05388.SimpleCycle.measure`,
  `Papers.arxiv_2605_05388.SimpleCycle.edgeFlow_mem_circPolytope`,
  `Papers.arxiv_2605_05388.SimpleCycle.instIsProbabilityMeasureMeasure`,
  `Papers.arxiv_2605_05388.SimpleCycle.measurePreserving_edge`,
  `Papers.arxiv_2605_05388.SimpleCycle.integral_measure`.
* `Papers.arxiv_2605_05388.circMeasure`, `Papers.arxiv_2605_05388.circMeasure_def`,
  `Papers.arxiv_2605_05388.circMeasure_singleton`,
  `Papers.arxiv_2605_05388.circMeasure_eq_of_isFiniteMeasure`.

## Source correspondence

* `Efron-Stein.tex` (lines 196--205):
  discrete sourceless flows and normalized simple cycle measures on finite support sets.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_05388

open Finset MeasureTheory
open scoped BigOperators ENNReal

section CirculationDefs

variable {S : Type*}

/-- A nonnegative normalized edge-weight function `p : S × S → ℝ` whose row and column sums match
at every vertex (discrete sourceless circulation / identically-distributed pair PMF). -/
@[expose, nolint defsWithUnderscore]
def IsNormalizedCirculation [Fintype S] (p : S × S → ℝ) : Prop :=
  (∀ e, 0 ≤ p e) ∧ (∑ e, p e = 1) ∧ (∀ x, ∑ y, p (x, y) = ∑ y, p (y, x))

/-- Definitional unfolding of `IsNormalizedCirculation`. -/
theorem isNormalizedCirculation_def [Fintype S] (p : S × S → ℝ) :
    IsNormalizedCirculation p =
      ((∀ e, 0 ≤ p e) ∧ (∑ e, p e = 1) ∧ (∀ x, ∑ y, p (x, y) = ∑ y, p (y, x))) := rfl

/-- Characterization of `IsNormalizedCirculation`. -/
@[simp, grind =]
theorem isNormalizedCirculation_iff [Fintype S] {p : S × S → ℝ} :
    IsNormalizedCirculation p ↔
      (∀ e, 0 ≤ p e) ∧ (∑ e, p e = 1) ∧ (∀ x, ∑ y, p (x, y) = ∑ y, p (y, x)) := Iff.rfl

theorem IsNormalizedCirculation.nonneg [Fintype S] {p : S × S → ℝ}
    (hp : IsNormalizedCirculation p) (e : S × S) : 0 ≤ p e := hp.1 e

theorem IsNormalizedCirculation.sum_eq_one [Fintype S] {p : S × S → ℝ}
    (hp : IsNormalizedCirculation p) : ∑ e, p e = 1 := hp.2.1

theorem IsNormalizedCirculation.balance [Fintype S] {p : S × S → ℝ}
    (hp : IsNormalizedCirculation p) (x : S) : ∑ y, p (x, y) = ∑ y, p (y, x) := hp.2.2 x

theorem IsNormalizedCirculation.le_one [Fintype S] {p : S × S → ℝ}
    (hp : IsNormalizedCirculation p) (e : S × S) : p e ≤ 1 := by
  rw [← hp.sum_eq_one]; exact Finset.single_le_sum (fun e' _ ↦ hp.nonneg e') (Finset.mem_univ e)

theorem IsNormalizedCirculation.nonempty [Fintype S] {p : S × S → ℝ}
    (hp : IsNormalizedCirculation p) : Nonempty S := by
  by_contra! hempty; have hsum : ∑ e : S × S, p e = 0 := by simp
  linarith [hp.sum_eq_one]

/-- The polytope of normalized circulations on `S × S`. -/
@[expose, nolint defsWithUnderscore]
def circPolytope (S : Type*) [Fintype S] : Set (S × S → ℝ) := {p | IsNormalizedCirculation p}

/-- Definitional unfolding of `circPolytope`. -/
theorem circPolytope_def (S : Type*) [Fintype S] :
    circPolytope S = {p | IsNormalizedCirculation p} := rfl

/-- Membership characterization for `circPolytope`. -/
@[simp, grind =]
theorem mem_circPolytope [Fintype S] {p : S × S → ℝ} :
    p ∈ circPolytope S ↔ IsNormalizedCirculation p := Iff.rfl

/-- A simple directed cycle on `S`, represented by a nonempty duplicate-free cyclic vertex list. -/
@[ext]
structure SimpleCycle (S : Type*) where
  /-- The vertices visited along the cycle in cyclic order. -/
  verts : List S
  /-- A simple cycle has at least one vertex. -/
  nonempty : verts ≠ []
  /-- A simple cycle visits no vertex more than once. -/
  nodup : verts.Nodup

namespace SimpleCycle

attribute [nolint defsWithUnderscore] verts

/-- The length (number of vertices/edges) of a simple cycle. -/
@[expose, nolint defsWithUnderscore]
def len (c : SimpleCycle S) : ℕ := c.verts.length

/-- Definitional unfolding of `SimpleCycle.len`. -/
theorem len_def (c : SimpleCycle S) : c.len = c.verts.length := rfl

theorem len_pos (c : SimpleCycle S) : 0 < c.len := List.length_pos_of_ne_nil c.nonempty

theorem one_le_len (c : SimpleCycle S) : 1 ≤ c.len := c.len_pos

theorem len_le_card [Fintype S] (c : SimpleCycle S) : c.len ≤ Fintype.card S :=
  c.nodup.length_le_card

instance instNeZeroLen (c : SimpleCycle S) : NeZero c.len := ⟨c.len_pos.ne'⟩

/-- The `k`-th vertex along the cycle `c`. -/
@[expose, nolint defsWithUnderscore]
def vertex (c : SimpleCycle S) (k : Fin c.len) : S :=
  c.verts[k.val]'(c.len_def ▸ k.isLt)

/-- Definitional unfolding of `SimpleCycle.vertex`. -/
theorem vertex_def (c : SimpleCycle S) (k : Fin c.len) :
    c.vertex k = c.verts[k.val]'(c.len_def ▸ k.isLt) := rfl

theorem vertex_injective (c : SimpleCycle S) : Function.Injective c.vertex := fun _ _ hij ↦
  Fin.ext ((List.Nodup.getElem_inj_iff c.nodup).1 hij)

theorem vertex_mem_verts (c : SimpleCycle S) (k : Fin c.len) : c.vertex k ∈ c.verts :=
  List.getElem_mem (l := c.verts) _

/-- Index of the successor vertex along the cycle `c`. -/
@[expose, nolint defsWithUnderscore]
def nextIdx (c : SimpleCycle S) (k : Fin c.len) : Fin c.len :=
  ⟨(k.val + 1) % c.len, Nat.mod_lt _ c.len_pos⟩

/-- Index of the predecessor vertex along the cycle `c`. -/
@[expose, nolint defsWithUnderscore]
def prevIdx (c : SimpleCycle S) (k : Fin c.len) : Fin c.len :=
  ⟨(k.val + (c.len - 1)) % c.len, Nat.mod_lt _ c.len_pos⟩

@[simp]
theorem nextIdx_prevIdx (c : SimpleCycle S) (k : Fin c.len) :
    c.nextIdx (c.prevIdx k) = k := by
  apply Fin.ext; simp only [nextIdx, prevIdx, Nat.mod_add_mod]
  have hlen : 1 ≤ c.len := c.len_pos
  rw [show k.val + (c.len - 1) + 1 = k.val + c.len by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt k.isLt]

@[simp]
theorem prevIdx_nextIdx (c : SimpleCycle S) (k : Fin c.len) :
    c.prevIdx (c.nextIdx k) = k := by
  apply Fin.ext; simp only [prevIdx, nextIdx, Nat.mod_add_mod]
  have hlen : 1 ≤ c.len := c.len_pos
  rw [show k.val + 1 + (c.len - 1) = k.val + c.len by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt k.isLt]

theorem nextIdx_bijective (c : SimpleCycle S) : Function.Bijective c.nextIdx :=
  Function.bijective_iff_has_inverse.2 ⟨c.prevIdx, c.prevIdx_nextIdx, c.nextIdx_prevIdx⟩

/-- The successor vertex `(k + 1) mod c.len` along the cycle `c`. -/
@[expose, nolint defsWithUnderscore]
def nextVertex (c : SimpleCycle S) (k : Fin c.len) : S :=
  c.verts[(k.val + 1) % c.len]'(by rw [← c.len_def]; exact Nat.mod_lt _ c.len_pos)

/-- Definitional unfolding of `SimpleCycle.nextVertex`. -/
theorem nextVertex_def (c : SimpleCycle S) (k : Fin c.len) :
    c.nextVertex k = c.verts[(k.val + 1) % c.len]'(by
      rw [← c.len_def]; exact Nat.mod_lt _ c.len_pos) := rfl

theorem nextVertex_eq_vertex_nextIdx (c : SimpleCycle S) (k : Fin c.len) :
    c.nextVertex k = c.vertex (c.nextIdx k) := rfl

theorem nextVertex_mem_verts (c : SimpleCycle S) (k : Fin c.len) : c.nextVertex k ∈ c.verts :=
  List.getElem_mem (l := c.verts) _

theorem edge_injective (c : SimpleCycle S) :
    Function.Injective (fun k : Fin c.len ↦ (c.vertex k, c.nextVertex k)) :=
  fun _ _ hij ↦ c.vertex_injective (congrArg Prod.fst hij)

/-- The normalized probability flow supported uniformly on the directed edges of `c`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def edgeFlow (c : SimpleCycle S) : S × S → ℝ :=
  Set.indicator (Set.range fun k : Fin c.len ↦ (c.vertex k, c.nextVertex k))
    (fun _ ↦ (c.len : ℝ)⁻¹)

/-- Definitional unfolding of `SimpleCycle.edgeFlow`. -/
theorem edgeFlow_def (c : SimpleCycle S) :
    c.edgeFlow =
      Set.indicator (Set.range fun k : Fin c.len ↦ (c.vertex k, c.nextVertex k))
        (fun _ ↦ (c.len : ℝ)⁻¹) := rfl

/-- Evaluation of `SimpleCycle.edgeFlow` on an edge of the cycle `c`. -/
@[simp, grind =]
theorem edgeFlow_apply_edge (c : SimpleCycle S) (k : Fin c.len) :
    c.edgeFlow (c.vertex k, c.nextVertex k) = (c.len : ℝ)⁻¹ :=
  Set.indicator_of_mem (Set.mem_range_self k) (fun _ ↦ (c.len : ℝ)⁻¹)

/-- Evaluation of `SimpleCycle.edgeFlow` off the directed edges of `c`. -/
theorem edgeFlow_apply_of_notMem (c : SimpleCycle S) {e : S × S}
    (he : ∀ k : Fin c.len, (c.vertex k, c.nextVertex k) ≠ e) : c.edgeFlow e = 0 :=
  Set.indicator_of_notMem (by rintro ⟨k, hk⟩; exact he k hk) _

theorem edgeFlow_nonneg (c : SimpleCycle S) (e : S × S) : 0 ≤ c.edgeFlow e := by
  classical
  by_cases he : ∃ k : Fin c.len, (c.vertex k, c.nextVertex k) = e
  · obtain ⟨k, rfl⟩ := he; rw [edgeFlow_apply_edge]; positivity
  · push Not at he; rw [edgeFlow_apply_of_notMem c he]

theorem edgeFlow_pos_iff (c : SimpleCycle S) {e : S × S} :
    0 < c.edgeFlow e ↔ ∃ k : Fin c.len, (c.vertex k, c.nextVertex k) = e := by
  constructor
  · intro h; by_contra! he; rw [edgeFlow_apply_of_notMem c he] at h; exact lt_irrefl 0 h
  · rintro ⟨k, rfl⟩; rw [edgeFlow_apply_edge]; exact inv_pos.mpr (Nat.cast_pos.mpr c.len_pos)

theorem sum_edgeFlow [Fintype S] (c : SimpleCycle S) : ∑ e : S × S, c.edgeFlow e = 1 := by
  classical
  let f : Fin c.len → S × S := fun k ↦ (c.vertex k, c.nextVertex k)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
  · rw [Finset.sum_image (fun i _ j _ h ↦ c.edge_injective h)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      edgeFlow_apply_edge]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr c.len_pos.ne')
  · exact fun e _ he ↦ edgeFlow_apply_of_notMem c fun k hk ↦
      he (Finset.mem_image.2 ⟨k, Finset.mem_univ k, hk⟩)

/-- Every normalized simple cycle flow belongs to the circulation polytope `circPolytope S`. -/
theorem edgeFlow_mem_circPolytope [Fintype S] (c : SimpleCycle S) :
    c.edgeFlow ∈ circPolytope S := by
  classical
  rw [mem_circPolytope, isNormalizedCirculation_iff]
  refine ⟨c.edgeFlow_nonneg, c.sum_edgeFlow, fun x ↦ ?_⟩
  by_cases hx : ∃ k₀ : Fin c.len, c.vertex k₀ = x
  · obtain ⟨k₀, rfl⟩ := hx
    have hout : ∑ y : S, c.edgeFlow (c.vertex k₀, y) = (c.len : ℝ)⁻¹ := by
      rw [Finset.sum_eq_single (c.nextVertex k₀)]
      · exact c.edgeFlow_apply_edge k₀
      · intro y _ hy
        refine c.edgeFlow_apply_of_notMem fun k hk ↦ ?_
        obtain ⟨hk1, hk2⟩ := Prod.mk.inj hk
        exact hy ((c.vertex_injective hk1 ▸ hk2).symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    have hin : ∑ y : S, c.edgeFlow (y, c.vertex k₀) = (c.len : ℝ)⁻¹ := by
      let k₁ : Fin c.len := c.prevIdx k₀
      have hk1_next : c.nextVertex k₁ = c.vertex k₀ := by
        rw [nextVertex_eq_vertex_nextIdx, nextIdx_prevIdx]
      rw [Finset.sum_eq_single (c.vertex k₁)]
      · rw [← hk1_next]; exact c.edgeFlow_apply_edge k₁
      · intro y _ hy
        refine c.edgeFlow_apply_of_notMem fun k hk ↦ ?_
        obtain ⟨hk1, hk2⟩ := Prod.mk.inj hk
        have hk_idx : c.nextIdx k = k₀ := c.vertex_injective (by
          rw [← nextVertex_eq_vertex_nextIdx]; exact hk2)
        have hkk1 : k = k₁ := c.nextIdx_bijective.1 (hk_idx.trans (c.nextIdx_prevIdx k₀).symm)
        exact hy ((hkk1 ▸ hk1).symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hout, hin]
  · push Not at hx
    have hout : ∑ y : S, c.edgeFlow (x, y) = 0 := Finset.sum_eq_zero fun y _ ↦
      c.edgeFlow_apply_of_notMem fun k hk ↦ hx k (Prod.mk.inj hk).1
    have hin : ∑ y : S, c.edgeFlow (y, x) = 0 := Finset.sum_eq_zero fun y _ ↦
      c.edgeFlow_apply_of_notMem fun k hk ↦
        hx (c.nextIdx k) ((nextVertex_eq_vertex_nextIdx c k).symm.trans (Prod.mk.inj hk).2)
    rw [hout, hin]

/-- The finite probability measure on `S × S` induced by a simple cycle `c`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def measure [Fintype S] [MeasurableSpace S] (c : SimpleCycle S) : Measure (S × S) :=
  ∑ e : S × S, ENNReal.ofReal (c.edgeFlow e) • Measure.dirac e

/-- Definitional unfolding of `SimpleCycle.measure`. -/
theorem measure_def [Fintype S] [MeasurableSpace S] (c : SimpleCycle S) :
    c.measure = ∑ e : S × S, ENNReal.ofReal (c.edgeFlow e) • Measure.dirac e := rfl

/-- Pushing forward the uniform counting measure on `Fin c.len` along the cycle edge map
`k ↦ (c.vertex k, c.nextVertex k)` produces `c.measure`. -/
theorem measurePreserving_edge [Fintype S] [MeasurableSpace S] (c : SimpleCycle S) :
    MeasurePreserving (fun k : Fin c.len ↦ (c.vertex k, c.nextVertex k))
      (ProbabilityTheory.uniformOn Set.univ) c.measure := by
  classical
  let f : Fin c.len → S × S := fun k ↦ (c.vertex k, c.nextVertex k)
  have hf_meas : Measurable f := measurable_of_countable f
  refine ⟨hf_meas, ?_⟩
  have hunif :
      (ProbabilityTheory.uniformOn (Set.univ : Set (Fin c.len))) =
        ∑ k : Fin c.len, (c.len : ℝ≥0∞)⁻¹ • Measure.dirac k := by
    ext s _
    rw [ProbabilityTheory.uniformOn_univ, _root_.sum_apply]
    simp only [smul_apply, smul_eq_mul, Fintype.card_fin, div_eq_mul_inv,
      Measure.dirac_apply, Set.indicator_apply, Pi.one_apply, mul_ite, mul_one, mul_zero]
    have hcard : s.toFinite.toFinset.card = (Finset.univ.filter (· ∈ s)).card :=
      congrArg Finset.card (Finset.ext fun x ↦ by simp)
    rw [Measure.count_apply_finite s s.toFinite, hcard, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul]
  rw [hunif, Measure.map_finset_sum' hf_meas.aemeasurable]
  have hmap : ∀ k : Fin c.len,
      Measure.map f ((c.len : ℝ≥0∞)⁻¹ • Measure.dirac k) =
        ENNReal.ofReal (c.edgeFlow (f k)) • Measure.dirac (f k) := by
    intro k
    rw [Measure.map_smul _ hf_meas.aemeasurable, Measure.map_dirac' hf_meas, edgeFlow_apply_edge,
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr c.len_pos)]
    simp [ENNReal.ofReal_natCast]
  simp_rw [hmap]
  rw [measure_def]
  have hinj : ∀ a ∈ (Finset.univ : Finset (Fin c.len)),
      ∀ b ∈ Finset.univ, f a = f b → a = b := fun a _ b _ h ↦ c.edge_injective h
  rw [← Finset.sum_image (f := fun e ↦ ENNReal.ofReal (c.edgeFlow e) • Measure.dirac e) hinj]
  refine Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_
  have hnot : ∀ k : Fin c.len, (c.vertex k, c.nextVertex k) ≠ e := fun k hk ↦
    he (Finset.mem_image.2 ⟨k, Finset.mem_univ k, hk⟩)
  rw [c.edgeFlow_apply_of_notMem hnot, ENNReal.ofReal_zero, zero_smul]

/-- Bochner integral of a strongly measurable function on `S × S` with respect to
`SimpleCycle.measure`. -/
theorem integral_measure [Fintype S] [MeasurableSpace S]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (c : SimpleCycle S) {g : S × S → E} (hg : StronglyMeasurable g) :
    ∫ e, g e ∂c.measure = (c.len : ℝ)⁻¹ • ∑ k : Fin c.len, g (c.vertex k, c.nextVertex k) := by
  classical
  rw [measure_def, integral_finsetSum_measure]
  · have hterm : ∀ e : S × S,
        ∫ x, g x ∂(ENNReal.ofReal (c.edgeFlow e) • Measure.dirac e) = c.edgeFlow e • g e :=
      fun e ↦ by
        rw [integral_smul_measure, integral_dirac' g e hg,
          ENNReal.toReal_ofReal (c.edgeFlow_nonneg e)]
    simp_rw [hterm]
    let f : Fin c.len → S × S := fun k ↦ (c.vertex k, c.nextVertex k)
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
    · rw [Finset.sum_image (fun i _ j _ h ↦ c.edge_injective h), Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by simp
    · intro e _ he
      have hnot : ∀ k : Fin c.len, (c.vertex k, c.nextVertex k) ≠ e :=
        fun k hk ↦ he (Finset.mem_image.2 ⟨k, Finset.mem_univ k, hk⟩)
      rw [c.edgeFlow_apply_of_notMem hnot, zero_smul]
  · intro e _; exact (integrable_dirac' hg (by simp)).smul_measure ENNReal.ofReal_ne_top

end SimpleCycle

/-- The finite measure on `S × S` with weights `ENNReal.ofReal (p e)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def circMeasure [Fintype S] [MeasurableSpace S] (p : S × S → ℝ) : Measure (S × S) :=
  ∑ e : S × S, ENNReal.ofReal (p e) • Measure.dirac e

/-- Definitional unfolding of `circMeasure`. -/
theorem circMeasure_def [Fintype S] [MeasurableSpace S] (p : S × S → ℝ) :
    circMeasure p = ∑ e : S × S, ENNReal.ofReal (p e) • Measure.dirac e := rfl

/-- Evaluation of `circMeasure` on singletons when singletons are measurable. -/
@[simp, grind =]
theorem circMeasure_singleton [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (p : S × S → ℝ) (e : S × S) :
    circMeasure p {e} = ENNReal.ofReal (p e) := by
  classical
  rw [circMeasure_def, _root_.sum_apply]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton e),
    Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single e]
  · simp
  · intro e' _ he'; simp only [he', ↓reduceIte]
  · intro h; exact absurd (Finset.mem_univ e) h

/-- `circMeasure` on `c.edgeFlow` equals `c.measure`. -/
theorem SimpleCycle.circMeasure_edgeFlow [Fintype S] [MeasurableSpace S] (c : SimpleCycle S) :
    circMeasure c.edgeFlow = c.measure := rfl

/-- Evaluation of `SimpleCycle.measure` on singletons when singletons are measurable. -/
@[simp, grind =]
theorem SimpleCycle.measure_singleton [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (c : SimpleCycle S) (e : S × S) :
    c.measure {e} = ENNReal.ofReal (c.edgeFlow e) := circMeasure_singleton c.edgeFlow e

/-- Any normalized circulation induces a probability measure via `circMeasure`. -/
theorem IsNormalizedCirculation.isProbabilityMeasure_circMeasure [Fintype S] [MeasurableSpace S]
    {p : S × S → ℝ} (hp : IsNormalizedCirculation p) : IsProbabilityMeasure (circMeasure p) := by
  refine ⟨?_⟩; rw [circMeasure_def, _root_.sum_apply]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ ↦ hp.nonneg e), hp.sum_eq_one, ENNReal.ofReal_one]

/-- `SimpleCycle.measure` is a probability measure on `S × S`. -/
instance SimpleCycle.instIsProbabilityMeasureMeasure [Fintype S] [MeasurableSpace S]
    (c : SimpleCycle S) : IsProbabilityMeasure c.measure :=
  c.edgeFlow_mem_circPolytope.isProbabilityMeasure_circMeasure

/-- Any finite measure on `S × S` with measurable singletons equals `circMeasure` of its
real-valued point masses. -/
theorem circMeasure_eq_of_isFiniteMeasure [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (μ : Measure (S × S)) [IsFiniteMeasure μ] :
    circMeasure (fun e ↦ μ.real {e}) = μ := by
  classical
  ext s hs
  rw [circMeasure_def, _root_.sum_apply]
  have hsingle : ∀ e : S × S,
      (ENNReal.ofReal (μ.real {e}) • Measure.dirac e) s = if e ∈ s then μ {e} else 0 := by
    intro e
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs, Set.indicator_apply,
      Pi.one_apply, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
    split_ifs <;> simp
  simp_rw [hsingle, ← Finset.sum_filter]
  rw [← measure_biUnion_finset]
  · congr 1; ext e; simp
  · intro x _ y _ hxy; exact Set.disjoint_singleton.mpr hxy
  · intro x _; exact measurableSet_singleton x

end CirculationDefs

end Papers.arxiv_2605_05388
