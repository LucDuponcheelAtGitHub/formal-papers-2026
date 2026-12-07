module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Judyta Bąk, Joanna Garbulińska-Węgrzyn,
   and Michał Popławski, "Topological size of the set of universal and ultrahomogeneous
   retractions on the Urysohn space", arXiv:2604.05813 (v1),
   https://arxiv.org/abs/2604.05813v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import Papers.arxiv_2604_05813.ApproxExtension
public import Papers.arxiv_2604_05813.RetractionTopologies
public import PaperLib.SetTheory.Descriptive.BorelHierarchy
public import Mathlib.Topology.GDelta.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Borel Complexity of Universal Ultrahomogeneous Retractions on the Urysohn Space

This module formalizes the countable set-theoretic decomposition and Borel complexity theorems
for the set $\mathcal{U}(\mathbb{U})$ of universal and ultrahomogeneous $1$-Lipschitz retractions
on the Urysohn universal metric space $\mathbb{U}$ from Section 4 and Section 1 of Bąk,
Garbulińska-Węgrzyn, and Popławski (`arXiv:2604.05813v1`), under standard Lean axioms.

## Main declarations

- `RatExtIndex`, `RatExtCompletion`: countable parameter spaces indexing finite rational one-point
  extension tasks on $\mathbb{U}_0$ and their $(2 / (n + 1))$-close isometric completions.
- `retractBSet`, `retractCSet`, `retractESet`, `retractFSet`: the elementary subsets
  $B, C, E, F \subseteq \mathcal{R}(\mathbb{U})$ appearing in Proposition 4.2.
- `universalRetractionSet_eq_countable_formula` (Proposition 4.2): exact
  countable intersection-union description of $\mathcal{U}(\mathbb{U})$ in terms of
  `retractBSet`, `retractCSet`, `retractESet`, and `retractFSet`.
- `isBoldfacePi0_four_universalRetractionSet_pointwise` (Proposition 4.3(i)):
  $\mathcal{U}(\mathbb{U})$ is a $G_{\delta\sigma\delta}$ ($\boldsymbol{\Pi}^0_4$) subset of
  $(\mathcal{R}(\mathbb{U}), \tau_p)$.
- `isGδ_universalRetractionSet_pointwiseRetract`, `isGδ_universalRetractionSet_uniform`
  (Proposition 4.3(ii)): $\mathcal{U}(\mathbb{U})$ is a $G_\delta$ ($\boldsymbol{\Pi}^0_2$)
  subset of $(\mathcal{R}(\mathbb{U}), \tau_{pr})$ and $(\mathcal{R}(\mathbb{U}), \tau_u)$.
- `isGδ_universalFixedRetractSubtypeSet_pointwise`,
  `isGδ_universalFixedRetractSubtypeSet_pointwiseRetract`,
  `isGδ_universalFixedRetractSubtypeSet_uniform` (Proposition 4.3(iii)): for every fixed retract
  $F \subseteq \mathbb{U}$, $\mathcal{U}(\mathbb{U}, F)$ is a $G_\delta$ subset of
  $\mathcal{R}(\mathbb{U}, F)$ in $\tau_p = \tau_{pr}$ and $\tau_u$.
- `universalRetractionSet_dense_and_gDeltaSigmaDelta_pointwise` (Theorem 4.5(i)):
  $\mathcal{U}(\mathbb{U})$ is a dense $G_{\delta\sigma\delta}$ subset of
  $(\mathcal{R}(\mathbb{U}), \tau_p)$.
- `universalRetractionSet_dense_and_isGδ_pointwiseRetract` (Theorem 4.5(ii) and Theorem 1.4):
  $\mathcal{U}(\mathbb{U})$ is a dense $G_\delta$ subset of
  $(\mathcal{R}(\mathbb{U}), \tau_{pr})$.

## Source correspondence

`main.tex` (`arXiv:2604.05813v1`):
- Section 1, Theorem 1.4 (lines 531–537).
- Section 4, Proposition 4.2 (lines 1405–1415).
- Section 4, Proposition 4.3 (lines 1418–1488).
- Section 4, Theorem 4.5 (lines 1532–1537).
-/

public section

namespace Papers.arxiv_2604_05813

open Set Metric PaperLib.Descriptive
open CompleteUrysohn (coeRat)

/-! ### Countable Indexing and Set-Theoretic Decomposition (Proposition 4.2) -/

/-- Index data for a single finite rational one-point extension task on $\mathbb{U}_0$ at scale
$1 / (n + 1)$, matching the outer intersection index in Proposition 4.2. -/
structure RatExtIndex where
  /-- Finite base subset $A \subset \mathbb{U}_0$. -/
  A : Finset RationalUrysohn
  /-- New point $b \in \mathbb{U}_0 \setminus A$. -/
  b : RationalUrysohn
  /-- Membership separation $b \notin A$. -/
  hb : b ∉ A
  /-- Accuracy index $n \in \mathbb{N}$ (representing tolerance $1 / (n + 1)$). -/
  n : ℕ
  /-- Retraction map $r : A \cup \{b\} \to A \cup \{b\}$. -/
  r : ↑(insert b A) → ↑(insert b A)
  /-- Rational distance-to-retract function $q : A \cup \{b\} \to \mathbb{Q}$. -/
  q : ↑(insert b A) → ℚ
  /-- Validity of the retraction triple $(A \cup \{b\}, r, q)$. -/
  hrp : IsRetractionTriple r (fun x ↦ (q x : ℝ))
  /-- Stability of $A$ under $r$. -/
  hA : ∀ x : A, (r ⟨x.1, Finset.mem_insert_of_mem x.2⟩).1 ∈ A
  /-- Isometric embedding $i : A \to \mathbb{U}_0$. -/
  i : A → RationalUrysohn
  /-- Proof that `i` is an isometry. -/
  hi : Isometry i

/-- A $(2 / (n + 1))$-close isometric completion $i' : A \cup \{b\} \to \mathbb{U}_0$ for a fixed
task `idx : RatExtIndex`, matching the inner union index in Proposition 4.2. -/
structure RatExtCompletion (idx : RatExtIndex) where
  /-- Extended embedding $i' : A \cup \{b\} \to \mathbb{U}_0$. -/
  i' : ↑(insert idx.b idx.A) → RationalUrysohn
  /-- Proof that `i'` is an isometry. -/
  hi' : Isometry i'
  /-- Closeness of `i'` to `idx.i` on `idx.A` within $2 / (n + 1)$. -/
  hnear : ∀ a : idx.A,
    dist (coeRat (idx.i a)) (coeRat (i' ⟨a.1, Finset.mem_insert_of_mem a.2⟩)) <
      2 * (1 / ((idx.n : ℝ) + 1))

private lemma countable_rationalUrysohn : Countable RationalUrysohn :=
  RationalUrysohn.equivNat.countable_iff.mpr inferInstance

instance instCountableRatExtIndex : Countable RatExtIndex := by
  have : Countable RationalUrysohn := countable_rationalUrysohn
  let toCode : RatExtIndex →
      (A : Finset RationalUrysohn) × (b : RationalUrysohn) × ℕ ×
        (↑(insert b A) → ↑(insert b A)) × (↑(insert b A) → ℚ) × (↑A → RationalUrysohn) :=
    fun idx ↦ ⟨idx.A, idx.b, idx.n, idx.r, idx.q, idx.i⟩
  have hinj : Function.Injective toCode := by
    rintro ⟨A₁, b₁, hb₁, n₁, r₁, q₁, hrp₁, hA₁, i₁, hi₁⟩
           ⟨A₂, b₂, hb₂, n₂, r₂, q₂, hrp₂, hA₂, i₂, hi₂⟩ h
    simp only [toCode, Sigma.mk.inj_iff] at h
    rcases h with ⟨rfl, h⟩
    rw [heq_eq_eq, Sigma.mk.inj_iff] at h
    rcases h with ⟨rfl, h⟩
    rw [heq_eq_eq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  exact hinj.countable

instance instCountableRatExtCompletion (idx : RatExtIndex) : Countable (RatExtCompletion idx) := by
  have : Countable RationalUrysohn := countable_rationalUrysohn
  have hinj : Function.Injective (fun c : RatExtCompletion idx ↦ c.i') := by
    rintro ⟨i₁, hi₁, hn₁⟩ ⟨i₂, hi₂, hn₂⟩ h
    cases h
    rfl
  exact hinj.countable

/-- The set $B_{A,r,i',p,b,n,x} = \{U \in \mathcal{R}(\mathbb{U}) :
d(U(i'(x)), i'(r(x))) < 5 / (n + 1)\}$ from Proposition 4.2. -/
@[expose] def retractBSet (idx : RatExtIndex) (comp : RatExtCompletion idx)
    (x : ↑(insert idx.b idx.A)) : Set LipschitzRetraction :=
  {U | dist (U (coeRat (comp.i' x))) (coeRat (comp.i' (idx.r x))) <
    5 * (1 / ((idx.n : ℝ) + 1))}

/-- The set $C_{A,r,i',p,b,n,x} = \{U \in \mathcal{R}(\mathbb{U}) :
|D_U(i'(x)) - p(x)| < 3 / (n + 1)\}$ from Proposition 4.2. -/
@[expose] def retractCSet (idx : RatExtIndex) (comp : RatExtCompletion idx)
    (x : ↑(insert idx.b idx.A)) : Set LipschitzRetraction :=
  {U | |retractDist U (coeRat (comp.i' x)) - (idx.q x : ℝ)| <
    3 * (1 / ((idx.n : ℝ) + 1))}

/-- The set $E_{A,r,i,p,b,n,x} = \{U \in \mathcal{R}(\mathbb{U}) :
d(U(i(x)), i(r(x))) < 1 / (n + 1)\}$ from Proposition 4.2. -/
@[expose] def retractESet (idx : RatExtIndex) (x : idx.A) : Set LipschitzRetraction :=
  {U | dist (U (coeRat (idx.i x)))
    (coeRat (idx.i ⟨(idx.r ⟨x.1, Finset.mem_insert_of_mem x.2⟩).1, idx.hA x⟩)) <
    1 / ((idx.n : ℝ) + 1)}

/-- The set $F_{A,r,i,p,b,n,x} = \{U \in \mathcal{R}(\mathbb{U}) :
|D_U(i(x)) - p(x)| < 1 / (n + 1)\}$ from Proposition 4.2. -/
@[expose] def retractFSet (idx : RatExtIndex) (x : idx.A) : Set LipschitzRetraction :=
  {U | |retractDist U (coeRat (idx.i x)) -
    (idx.q ⟨x.1, Finset.mem_insert_of_mem x.2⟩ : ℝ)| < 1 / ((idx.n : ℝ) + 1)}

@[simp, grind =]
lemma mem_retractBSet {idx : RatExtIndex} {comp : RatExtCompletion idx}
    {x : ↑(insert idx.b idx.A)} {U : LipschitzRetraction} :
    U ∈ retractBSet idx comp x ↔
      dist (U (coeRat (comp.i' x))) (coeRat (comp.i' (idx.r x))) <
        5 * (1 / ((idx.n : ℝ) + 1)) := Iff.rfl

@[simp, grind =]
lemma mem_retractCSet {idx : RatExtIndex} {comp : RatExtCompletion idx}
    {x : ↑(insert idx.b idx.A)} {U : LipschitzRetraction} :
    U ∈ retractCSet idx comp x ↔
      |retractDist U (coeRat (comp.i' x)) - (idx.q x : ℝ)| <
        3 * (1 / ((idx.n : ℝ) + 1)) := Iff.rfl

@[simp, grind =]
lemma mem_retractESet {idx : RatExtIndex} {x : idx.A} {U : LipschitzRetraction} :
    U ∈ retractESet idx x ↔
      dist (U (coeRat (idx.i x)))
        (coeRat (idx.i ⟨(idx.r ⟨x.1, Finset.mem_insert_of_mem x.2⟩).1, idx.hA x⟩)) <
        1 / ((idx.n : ℝ) + 1) := Iff.rfl

@[simp, grind =]
lemma mem_retractFSet {idx : RatExtIndex} {x : idx.A} {U : LipschitzRetraction} :
    U ∈ retractFSet idx x ↔
      |retractDist U (coeRat (idx.i x)) -
        (idx.q ⟨x.1, Finset.mem_insert_of_mem x.2⟩ : ℝ)| < 1 / ((idx.n : ℝ) + 1) := Iff.rfl

/-- **Proposition 4.2**: exact countable intersection-union description of
$\mathcal{U}(\mathbb{U})$ in $\mathcal{R}(\mathbb{U})$ via `retractBSet`, `retractCSet`,
`retractESet`, and `retractFSet`. -/
theorem universalRetractionSet_eq_countable_formula :
    UniversalRetractionSet =
      ⋂ idx : RatExtIndex,
        (⋃ x : idx.A, (retractESet idx x)ᶜ ∪ (retractFSet idx x)ᶜ) ∪
        (⋃ comp : RatExtCompletion idx,
          (⋂ x : idx.A, retractESet idx x ∩ retractFSet idx x) ∩
          (⋂ x : ↑(insert idx.b idx.A), retractBSet idx comp x ∩ retractCSet idx comp x)) := by
  ext U
  rw [mem_universalRetractionSet_iff_hasOnePointRetractionExt,
    hasOnePointRetractionExt_iff_hasApproxRatRetractionExt,
    hasApproxRatRetractionExt_iff_nat U.isLipschitzRetraction]
  simp only [Set.mem_iInter, Set.mem_union, Set.mem_iUnion, Set.mem_compl_iff, Set.mem_inter_iff]
  constructor
  · intro hUR idx
    by_cases hEF : ∀ x : idx.A, U ∈ retractESet idx x ∧ U ∈ retractFSet idx x
    · right
      obtain ⟨i', hi'_iso, hi'_near, hi'_comm, hi'_dist⟩ :=
        hUR idx.n idx.A idx.b idx.hb idx.r idx.q idx.hrp idx.hA idx.i idx.hi
          (fun x ↦ (hEF x).1) (fun x ↦ (hEF x).2)
      exact ⟨⟨i', hi'_iso, hi'_near⟩, hEF, fun x ↦ ⟨hi'_comm x, hi'_dist x⟩⟩
    · left
      push Not at hEF
      obtain ⟨x, hx⟩ := hEF
      by_cases hE : U ∈ retractESet idx x
      · exact ⟨x, Or.inr (hx hE)⟩
      · exact ⟨x, Or.inl hE⟩
  · intro hFormula n A b hb r q hrp hA i hi hcomm hdist
    let idx : RatExtIndex := ⟨A, b, hb, n, r, q, hrp, hA, i, hi⟩
    rcases hFormula idx with ⟨x, hx | hx⟩ | ⟨comp, _, hBC⟩
    · exact absurd (hcomm x) hx
    · exact absurd (hdist x) hx
    · exact ⟨comp.i', comp.hi', comp.hnear, fun x ↦ (hBC x).1, fun x ↦ (hBC x).2⟩

/-! ### Borel Complexity in $\tau_p$, $\tau_{pr}$, and $\tau_u$ (Proposition 4.3) -/

private lemma continuous_eval_pointwise' (x : CompleteUrysohn) :
    @Continuous _ _ pointwiseTopology _ (fun R : LipschitzRetraction ↦ R x) := by
  let : TopologicalSpace LipschitzRetraction := pointwiseTopology
  exact (continuous_apply x).comp
    (@continuous_induced_dom _ _
      (fun R : LipschitzRetraction ↦ (R : CompleteUrysohn → CompleteUrysohn)) inferInstance)

private lemma continuous_retractDist_eval_pointwiseRetract' (x : CompleteUrysohn) :
    @Continuous _ _ pointwiseRetractTopology _ (fun R : LipschitzRetraction ↦ retractDist R x) := by
  let : TopologicalSpace LipschitzRetraction := pointwiseRetractTopology
  exact (continuous_apply x).comp
    (continuous_snd.comp (@continuous_induced_dom _ _
      (fun R : LipschitzRetraction ↦ ((R : CompleteUrysohn → CompleteUrysohn), retractDist R))
      inferInstance))

private lemma retractDist_lt_iff_exists_coeRat (R : LipschitzRetraction) (y : CompleteUrysohn)
    (t : ℝ) :
    retractDist R y < t ↔ ∃ k : RationalUrysohn, dist y (R (coeRat k)) < t := by
  constructor
  · intro hlt
    have hne : (Set.range R).Nonempty := ⟨R y, y, rfl⟩
    obtain ⟨z, ⟨w, rfl⟩, hzw⟩ := (Metric.infDist_lt_iff hne).mp hlt
    have hδ : 0 < t - dist y (R w) := sub_pos.mpr hzw
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ :=
      (Metric.mem_closure_iff.mp (CompleteUrysohn.denseRange_coeRat w)) (t - dist y (R w)) hδ
    refine ⟨k, ?_⟩
    have hlip : dist (R w) (R (coeRat k)) ≤ dist w (coeRat k) := R.dist_le w (coeRat k)
    have htri : dist y (R (coeRat k)) ≤ dist y (R w) + dist (R w) (R (coeRat k)) :=
      dist_triangle y (R w) (R (coeRat k))
    linarith
  · rintro ⟨k, hk⟩
    exact lt_of_le_of_lt (Metric.infDist_le_dist_of_mem ⟨coeRat k, rfl⟩) hk

private lemma lt_retractDist_iff_exists_nat_forall_coeRat (R : LipschitzRetraction)
    (y : CompleteUrysohn) (t : ℝ) :
    t < retractDist R y ↔
      ∃ m : ℕ, ∀ k : RationalUrysohn, t + 1 / ((m : ℝ) + 1) < dist y (R (coeRat k)) := by
  constructor
  · intro hlt
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    refine ⟨m, fun k ↦ ?_⟩
    have hle : retractDist R y ≤ dist y (R (coeRat k)) :=
      Metric.infDist_le_dist_of_mem ⟨coeRat k, rfl⟩
    linarith
  · rintro ⟨m, hm⟩
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have hle : t + 1 / ((m : ℝ) + 1) ≤ retractDist R y := by
      by_contra hlt
      push Not at hlt
      obtain ⟨k, hk⟩ := (retractDist_lt_iff_exists_coeRat R y _).mp hlt
      exact (not_lt.mpr hk.le) (hm k)
    linarith

private lemma le_retractDist_iff_forall_coeRat_nat (R : LipschitzRetraction) (y : CompleteUrysohn)
    (t : ℝ) :
    t ≤ retractDist R y ↔
      ∀ k : RationalUrysohn, ∀ m : ℕ, t - 1 / ((m : ℝ) + 1) < dist y (R (coeRat k)) := by
  constructor
  · intro hle k m
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have hdist : retractDist R y ≤ dist y (R (coeRat k)) :=
      Metric.infDist_le_dist_of_mem ⟨coeRat k, rfl⟩
    linarith
  · intro h
    by_contra hlt
    push Not at hlt
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    have hlt' : retractDist R y < t - 1 / ((m : ℝ) + 1) := by linarith
    obtain ⟨k, hk⟩ := (retractDist_lt_iff_exists_coeRat R y _).mp hlt'
    exact (not_lt.mpr hk.le) (h k m)

private lemma retractDist_le_iff_forall_nat_exists_coeRat (R : LipschitzRetraction)
    (y : CompleteUrysohn) (t : ℝ) :
    retractDist R y ≤ t ↔
      ∀ m : ℕ, ∃ k : RationalUrysohn, dist y (R (coeRat k)) < t + 1 / ((m : ℝ) + 1) := by
  constructor
  · intro hle m
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    exact (retractDist_lt_iff_exists_coeRat R y _).mp (by linarith)
  · intro h
    by_contra hlt
    push Not at hlt
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    obtain ⟨k, hk⟩ := h m
    have hdist : retractDist R y ≤ dist y (R (coeRat k)) :=
      Metric.infDist_le_dist_of_mem ⟨coeRat k, rfl⟩
    linarith

private lemma isOpen_dist_lt_pointwise (u v : CompleteUrysohn) (r : ℝ) :
    @IsOpen _ pointwiseTopology {R : LipschitzRetraction | dist (R u) v < r} := by
  let : TopologicalSpace LipschitzRetraction := pointwiseTopology
  have hcont : Continuous (fun R : LipschitzRetraction ↦ dist (R u) v) :=
    (continuous_eval_pointwise' u).dist continuous_const
  exact isOpen_Iio.preimage hcont

private lemma isOpen_lt_dist_pointwise (u v : CompleteUrysohn) (r : ℝ) :
    @IsOpen _ pointwiseTopology {R : LipschitzRetraction | r < dist (R u) v} := by
  let : TopologicalSpace LipschitzRetraction := pointwiseTopology
  have hcont : Continuous (fun R : LipschitzRetraction ↦ dist (R u) v) :=
    (continuous_eval_pointwise' u).dist continuous_const
  exact isOpen_Ioi.preimage hcont

private lemma isOpen_dist_left_lt_pointwise (y u : CompleteUrysohn) (r : ℝ) :
    @IsOpen _ pointwiseTopology {R : LipschitzRetraction | dist y (R u) < r} := by
  let : TopologicalSpace LipschitzRetraction := pointwiseTopology
  have hcont : Continuous (fun R : LipschitzRetraction ↦ dist y (R u)) :=
    continuous_const.dist (continuous_eval_pointwise' u)
  exact isOpen_Iio.preimage hcont

private lemma isOpen_lt_dist_left_pointwise (y u : CompleteUrysohn) (r : ℝ) :
    @IsOpen _ pointwiseTopology {R : LipschitzRetraction | r < dist y (R u)} := by
  let : TopologicalSpace LipschitzRetraction := pointwiseTopology
  have hcont : Continuous (fun R : LipschitzRetraction ↦ dist y (R u)) :=
    continuous_const.dist (continuous_eval_pointwise' u)
  exact isOpen_Ioi.preimage hcont

private lemma isBoldfaceSigma0_iInter_of_finite {X : Type*} [TopologicalSpace X]
    {ι : Type*} [Finite ι] {n : ℕ} {s : ι → Set X}
    (hs : ∀ i, IsBoldfaceSigma0 n (s i)) :
    IsBoldfaceSigma0 n (⋂ i, s i) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hfin : ∀ t : Finset ι, IsBoldfaceSigma0 n (⋂ i ∈ t, s i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t _ ih =>
      rw [Finset.set_biInter_insert]
      exact (hs a).inter ih
  have heq : (⋂ i : ι, s i) = ⋂ i ∈ (Finset.univ : Finset ι), s i := by
    ext x; simp
  rw [heq]
  exact hfin Finset.univ

private lemma isBoldfacePi0_iUnion_of_finite {X : Type*} [TopologicalSpace X]
    {ι : Type*} [Finite ι] {n : ℕ} {s : ι → Set X}
    (hs : ∀ i, IsBoldfacePi0 n (s i)) :
    IsBoldfacePi0 n (⋃ i, s i) := by
  rw [isBoldfacePi0_iff, Set.compl_iUnion]
  exact isBoldfaceSigma0_iInter_of_finite hs

private lemma isBoldfaceSigma0_three_abs_retractDist_lt_pointwise (y : CompleteUrysohn) (c r : ℝ) :
    @IsBoldfaceSigma0 _ pointwiseTopology 3
      {R : LipschitzRetraction | |retractDist R y - c| < r} := by
  let : TopologicalSpace LipschitzRetraction := pointwiseTopology
  have : Countable RationalUrysohn := countable_rationalUrysohn
  have heq : {R : LipschitzRetraction | |retractDist R y - c| < r} =
      (⋃ k : RationalUrysohn, {R : LipschitzRetraction | dist y (R (coeRat k)) < c + r}) ∩
      (⋃ m : ℕ, ⋂ k : RationalUrysohn,
        {R : LipschitzRetraction | c - r + 1 / ((m : ℝ) + 1) < dist y (R (coeRat k))}) := by
    ext R
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter, abs_lt]
    rw [← retractDist_lt_iff_exists_coeRat, ← lt_retractDist_iff_exists_nat_forall_coeRat]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [heq]
  have h1 : IsBoldfaceSigma0 3
      (⋃ k : RationalUrysohn, {R : LipschitzRetraction | dist y (R (coeRat k)) < c + r}) := by
    have hopen : IsOpen
        (⋃ k : RationalUrysohn, {R : LipschitzRetraction | dist y (R (coeRat k)) < c + r}) :=
      isOpen_iUnion fun k ↦ isOpen_dist_left_lt_pointwise y (coeRat k) (c + r)
    exact (isBoldfaceSigma0_one_iff.mpr hopen).isBoldfacePi0_succ.isBoldfaceSigma0_succ
  have h2 : IsBoldfaceSigma0 3
      (⋃ m : ℕ, ⋂ k : RationalUrysohn,
        {R : LipschitzRetraction | c - r + 1 / ((m : ℝ) + 1) < dist y (R (coeRat k))}) := by
    refine IsBoldfaceSigma0.iUnion fun m ↦ ?_
    refine IsBoldfacePi0.isBoldfaceSigma0_succ ?_
    refine IsBoldfacePi0.iInter fun k ↦ ?_
    exact (isBoldfaceSigma0_one_iff.mpr
      (isOpen_lt_dist_left_pointwise y (coeRat k) (c - r + 1 / ((m : ℝ) + 1)))).isBoldfacePi0_succ
  exact h1.inter h2

private lemma isGδ_compl_abs_retractDist_lt_pointwise (y : CompleteUrysohn) (c r : ℝ) :
    @IsGδ _ pointwiseTopology
      ({R : LipschitzRetraction | |retractDist R y - c| < r}ᶜ) := by
  let : TopologicalSpace LipschitzRetraction := pointwiseTopology
  have : Countable RationalUrysohn := countable_rationalUrysohn
  rw [← isBoldfacePi0_two_iff_isGδ]
  have heq : ({R : LipschitzRetraction | |retractDist R y - c| < r}ᶜ) =
      (⋂ k : RationalUrysohn, ⋂ m : ℕ,
        {R : LipschitzRetraction | c + r - 1 / ((m : ℝ) + 1) < dist y (R (coeRat k))}) ∪
      (⋂ m : ℕ, ⋃ k : RationalUrysohn,
        {R : LipschitzRetraction | dist y (R (coeRat k)) < c - r + 1 / ((m : ℝ) + 1)}) := by
    ext R
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, Set.mem_union, Set.mem_iInter,
      Set.mem_iUnion, le_abs']
    rw [← le_retractDist_iff_forall_coeRat_nat, ← retractDist_le_iff_forall_nat_exists_coeRat]
    constructor
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
  rw [heq]
  have h1 : IsBoldfacePi0 2
      (⋂ k : RationalUrysohn, ⋂ m : ℕ,
        {R : LipschitzRetraction | c + r - 1 / ((m : ℝ) + 1) < dist y (R (coeRat k))}) :=
    IsBoldfacePi0.iInter fun k ↦ IsBoldfacePi0.iInter fun m ↦
      (isBoldfaceSigma0_one_iff.mpr
        (isOpen_lt_dist_left_pointwise y (coeRat k) (c + r - 1 / ((m : ℝ) + 1)))).isBoldfacePi0_succ
  have h2 : IsBoldfacePi0 2
      (⋂ m : ℕ, ⋃ k : RationalUrysohn,
        {R : LipschitzRetraction | dist y (R (coeRat k)) < c - r + 1 / ((m : ℝ) + 1)}) :=
    IsBoldfacePi0.iInter fun m ↦
      (isBoldfaceSigma0_one_iff.mpr (isOpen_iUnion fun k ↦
        isOpen_dist_left_lt_pointwise y (coeRat k)
          (c - r + 1 / ((m : ℝ) + 1)))).isBoldfacePi0_succ
  exact h1.union h2

/-- Each set `retractBSet idx comp x` is open in $\tau_p$. -/
theorem isOpen_retractBSet_pointwise (idx : RatExtIndex) (comp : RatExtCompletion idx)
    (x : ↑(insert idx.b idx.A)) :
    @IsOpen _ pointwiseTopology (retractBSet idx comp x) :=
  isOpen_dist_lt_pointwise (coeRat (comp.i' x)) (coeRat (comp.i' (idx.r x)))
    (5 * (1 / ((idx.n : ℝ) + 1)))

/-- Each set `retractESet idx x` is open in $\tau_p$. -/
theorem isOpen_retractESet_pointwise (idx : RatExtIndex) (x : idx.A) :
    @IsOpen _ pointwiseTopology (retractESet idx x) :=
  isOpen_dist_lt_pointwise (coeRat (idx.i x))
    (coeRat (idx.i ⟨(idx.r ⟨x.1, Finset.mem_insert_of_mem x.2⟩).1, idx.hA x⟩))
    (1 / ((idx.n : ℝ) + 1))

/-- Each complement `(retractESet idx x)ᶜ` is $G_\delta$ in $\tau_p$. -/
theorem isGδ_compl_retractESet_pointwise (idx : RatExtIndex) (x : idx.A) :
    @IsGδ _ pointwiseTopology (retractESet idx x)ᶜ := by
  let : TopologicalSpace LipschitzRetraction := pointwiseTopology
  let u := coeRat (idx.i x)
  let v := coeRat (idx.i ⟨(idx.r ⟨x.1, Finset.mem_insert_of_mem x.2⟩).1, idx.hA x⟩)
  let r : ℝ := 1 / ((idx.n : ℝ) + 1)
  have heq : (retractESet idx x)ᶜ =
      ⋂ m : ℕ, {R : LipschitzRetraction | r - 1 / ((m : ℝ) + 1) < dist (R u) v} := by
    ext R
    simp only [Set.mem_compl_iff, mem_retractESet, not_lt, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro hle m
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      exact lt_of_lt_of_le (by linarith) hle
    · intro h
      by_contra hlt
      push Not at hlt
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      have hm' := h m
      linarith
  rw [heq, isGδ_iff_eq_iInter_nat]
  exact ⟨fun m ↦ {R : LipschitzRetraction | r - 1 / ((m : ℝ) + 1) < dist (R u) v},
    fun m ↦ isOpen_lt_dist_pointwise u v (r - 1 / ((m : ℝ) + 1)), rfl⟩

/-- Each set `retractFSet idx x` is $G_{\delta\sigma}$ ($\boldsymbol{\Sigma}^0_3$) in $\tau_p$. -/
theorem isBoldfaceSigma0_three_retractFSet_pointwise (idx : RatExtIndex) (x : idx.A) :
    @IsBoldfaceSigma0 _ pointwiseTopology 3 (retractFSet idx x) :=
  isBoldfaceSigma0_three_abs_retractDist_lt_pointwise (coeRat (idx.i x))
    (idx.q ⟨x.1, Finset.mem_insert_of_mem x.2⟩ : ℝ) (1 / ((idx.n : ℝ) + 1))

/-- Each set `retractCSet idx comp x` is $G_{\delta\sigma}$ ($\boldsymbol{\Sigma}^0_3$) in
$\tau_p$. -/
theorem isBoldfaceSigma0_three_retractCSet_pointwise (idx : RatExtIndex)
    (comp : RatExtCompletion idx) (x : ↑(insert idx.b idx.A)) :
    @IsBoldfaceSigma0 _ pointwiseTopology 3 (retractCSet idx comp x) :=
  isBoldfaceSigma0_three_abs_retractDist_lt_pointwise (coeRat (comp.i' x))
    (idx.q x : ℝ) (3 * (1 / ((idx.n : ℝ) + 1)))

/-- Each complement `(retractFSet idx x)ᶜ` is $G_\delta$ (and hence $G_{\delta\sigma}$) in
$\tau_p$. -/
theorem isGδ_compl_retractFSet_pointwise (idx : RatExtIndex) (x : idx.A) :
    @IsGδ _ pointwiseTopology (retractFSet idx x)ᶜ :=
  isGδ_compl_abs_retractDist_lt_pointwise (coeRat (idx.i x))
    (idx.q ⟨x.1, Finset.mem_insert_of_mem x.2⟩ : ℝ) (1 / ((idx.n : ℝ) + 1))

/-- **Proposition 4.3(i)**: $\mathcal{U}(\mathbb{U})$ is a $G_{\delta\sigma\delta}$
($\boldsymbol{\Pi}^0_4$) subset of $(\mathcal{R}(\mathbb{U}), \tau_p)$. -/
theorem isBoldfacePi0_four_universalRetractionSet_pointwise :
    @IsBoldfacePi0 _ pointwiseTopology 4 UniversalRetractionSet := by
  let : TopologicalSpace LipschitzRetraction := pointwiseTopology
  rw [universalRetractionSet_eq_countable_formula]
  refine IsBoldfacePi0.iInter fun idx ↦ ?_
  refine IsBoldfaceSigma0.isBoldfacePi0_succ ?_
  have hleft : IsBoldfaceSigma0 3
      (⋃ x : idx.A, (retractESet idx x)ᶜ ∪ (retractFSet idx x)ᶜ) := by
    refine IsBoldfaceSigma0.iUnion fun x ↦ ?_
    have hE : IsBoldfaceSigma0 3 (retractESet idx x)ᶜ :=
      (isBoldfacePi0_two_iff_isGδ.mpr
        (isGδ_compl_retractESet_pointwise idx x)).isBoldfaceSigma0_succ
    have hF : IsBoldfaceSigma0 3 (retractFSet idx x)ᶜ :=
      (isBoldfacePi0_two_iff_isGδ.mpr
        (isGδ_compl_retractFSet_pointwise idx x)).isBoldfaceSigma0_succ
    exact hE.union hF
  have hright : IsBoldfaceSigma0 3
      (⋃ comp : RatExtCompletion idx,
        (⋂ x : idx.A, retractESet idx x ∩ retractFSet idx x) ∩
        (⋂ x : ↑(insert idx.b idx.A), retractBSet idx comp x ∩ retractCSet idx comp x)) := by
    refine IsBoldfaceSigma0.iUnion fun comp ↦ ?_
    have hEF : IsBoldfaceSigma0 3 (⋂ x : idx.A, retractESet idx x ∩ retractFSet idx x) := by
      refine isBoldfaceSigma0_iInter_of_finite fun x ↦ ?_
      have hE : IsBoldfaceSigma0 3 (retractESet idx x) :=
        (isBoldfaceSigma0_one_iff.mpr
          (isOpen_retractESet_pointwise idx x)).isBoldfacePi0_succ.isBoldfaceSigma0_succ
      exact hE.inter (isBoldfaceSigma0_three_retractFSet_pointwise idx x)
    have hBC : IsBoldfaceSigma0 3
        (⋂ x : ↑(insert idx.b idx.A), retractBSet idx comp x ∩ retractCSet idx comp x) := by
      refine isBoldfaceSigma0_iInter_of_finite fun x ↦ ?_
      have hB : IsBoldfaceSigma0 3 (retractBSet idx comp x) :=
        (isBoldfaceSigma0_one_iff.mpr
          (isOpen_retractBSet_pointwise idx comp x)).isBoldfacePi0_succ.isBoldfaceSigma0_succ
      exact hB.inter (isBoldfaceSigma0_three_retractCSet_pointwise idx comp x)
    exact hEF.inter hBC
  exact hleft.union hright

/-- Each set `retractBSet idx comp x` is open in $\tau_{pr}$. -/
theorem isOpen_retractBSet_pointwiseRetract (idx : RatExtIndex) (comp : RatExtCompletion idx)
    (x : ↑(insert idx.b idx.A)) :
    @IsOpen _ pointwiseRetractTopology (retractBSet idx comp x) :=
  isOpen_pointwiseRetractTopology_of_isOpen_pointwiseTopology
    (isOpen_retractBSet_pointwise idx comp x)

/-- Each set `retractESet idx x` is open in $\tau_{pr}$. -/
theorem isOpen_retractESet_pointwiseRetract (idx : RatExtIndex) (x : idx.A) :
    @IsOpen _ pointwiseRetractTopology (retractESet idx x) :=
  isOpen_pointwiseRetractTopology_of_isOpen_pointwiseTopology
    (isOpen_retractESet_pointwise idx x)

private lemma isOpen_abs_retractDist_lt_pointwiseRetract (y : CompleteUrysohn) (c r : ℝ) :
    @IsOpen _ pointwiseRetractTopology
      {R : LipschitzRetraction | |retractDist R y - c| < r} := by
  let : TopologicalSpace LipschitzRetraction := pointwiseRetractTopology
  have hcont : Continuous (fun R : LipschitzRetraction ↦ |retractDist R y - c|) :=
    ((continuous_retractDist_eval_pointwiseRetract' y).sub continuous_const).abs
  exact isOpen_Iio.preimage hcont

private lemma isGδ_compl_abs_retractDist_lt_pointwiseRetract (y : CompleteUrysohn) (c r : ℝ) :
    @IsGδ _ pointwiseRetractTopology
      ({R : LipschitzRetraction | |retractDist R y - c| < r}ᶜ) := by
  let : TopologicalSpace LipschitzRetraction := pointwiseRetractTopology
  have heq : ({R : LipschitzRetraction | |retractDist R y - c| < r}ᶜ) =
      ⋂ m : ℕ, {R : LipschitzRetraction | r - 1 / ((m : ℝ) + 1) < |retractDist R y - c|} := by
    ext R
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, Set.mem_iInter]
    constructor
    · intro hle m
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
    · intro h
      by_contra hlt
      push Not at hlt
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      have hm' := h m
      linarith
  rw [heq, isGδ_iff_eq_iInter_nat]
  have hcont : Continuous (fun R : LipschitzRetraction ↦ |retractDist R y - c|) :=
    ((continuous_retractDist_eval_pointwiseRetract' y).sub continuous_const).abs
  exact ⟨fun m ↦ {R : LipschitzRetraction | r - 1 / ((m : ℝ) + 1) < |retractDist R y - c|},
    fun m ↦ isOpen_Ioi.preimage hcont, rfl⟩

/-- Each set `retractCSet idx comp x` is open in $\tau_{pr}$. -/
theorem isOpen_retractCSet_pointwiseRetract (idx : RatExtIndex) (comp : RatExtCompletion idx)
    (x : ↑(insert idx.b idx.A)) :
    @IsOpen _ pointwiseRetractTopology (retractCSet idx comp x) :=
  isOpen_abs_retractDist_lt_pointwiseRetract (coeRat (comp.i' x))
    (idx.q x : ℝ) (3 * (1 / ((idx.n : ℝ) + 1)))

/-- Each set `retractFSet idx x` is open in $\tau_{pr}$. -/
theorem isOpen_retractFSet_pointwiseRetract (idx : RatExtIndex) (x : idx.A) :
    @IsOpen _ pointwiseRetractTopology (retractFSet idx x) :=
  isOpen_abs_retractDist_lt_pointwiseRetract (coeRat (idx.i x))
    (idx.q ⟨x.1, Finset.mem_insert_of_mem x.2⟩ : ℝ) (1 / ((idx.n : ℝ) + 1))

/-- Each complement `(retractESet idx x)ᶜ` is $G_\delta$ in $\tau_{pr}$. -/
theorem isGδ_compl_retractESet_pointwiseRetract (idx : RatExtIndex) (x : idx.A) :
    @IsGδ _ pointwiseRetractTopology (retractESet idx x)ᶜ := by
  obtain ⟨U, hU, heq⟩ := (@isGδ_iff_eq_iInter_nat _ pointwiseTopology _).mp
    (isGδ_compl_retractESet_pointwise idx x)
  exact (@isGδ_iff_eq_iInter_nat _ pointwiseRetractTopology _).mpr
    ⟨U, fun m ↦ isOpen_pointwiseRetractTopology_of_isOpen_pointwiseTopology (hU m), heq⟩

/-- Each complement `(retractFSet idx x)ᶜ` is $G_\delta$ in $\tau_{pr}$. -/
theorem isGδ_compl_retractFSet_pointwiseRetract (idx : RatExtIndex) (x : idx.A) :
    @IsGδ _ pointwiseRetractTopology (retractFSet idx x)ᶜ :=
  isGδ_compl_abs_retractDist_lt_pointwiseRetract (coeRat (idx.i x))
    (idx.q ⟨x.1, Finset.mem_insert_of_mem x.2⟩ : ℝ) (1 / ((idx.n : ℝ) + 1))

/-- **Proposition 4.3(ii) ($\tau_{pr}$ part)**: $\mathcal{U}(\mathbb{U})$ is a
$G_\delta$ subset of $(\mathcal{R}(\mathbb{U}), \tau_{pr})$. -/
theorem isGδ_universalRetractionSet_pointwiseRetract :
    @IsGδ _ pointwiseRetractTopology UniversalRetractionSet := by
  let : TopologicalSpace LipschitzRetraction := pointwiseRetractTopology
  rw [← isBoldfacePi0_two_iff_isGδ, universalRetractionSet_eq_countable_formula]
  refine IsBoldfacePi0.iInter fun idx ↦ ?_
  have hleft : IsBoldfacePi0 2
      (⋃ x : idx.A, (retractESet idx x)ᶜ ∪ (retractFSet idx x)ᶜ) :=
    isBoldfacePi0_iUnion_of_finite fun x ↦
      (isBoldfacePi0_two_iff_isGδ.mpr (isGδ_compl_retractESet_pointwiseRetract idx x)).union
        (isBoldfacePi0_two_iff_isGδ.mpr (isGδ_compl_retractFSet_pointwiseRetract idx x))
  have hright_open : IsOpen
      (⋃ comp : RatExtCompletion idx,
        (⋂ x : idx.A, retractESet idx x ∩ retractFSet idx x) ∩
        (⋂ x : ↑(insert idx.b idx.A), retractBSet idx comp x ∩ retractCSet idx comp x)) := by
    refine isOpen_iUnion fun comp ↦ IsOpen.inter ?_ ?_
    · exact isOpen_iInter_of_finite fun x ↦
        (isOpen_retractESet_pointwiseRetract idx x).inter
          (isOpen_retractFSet_pointwiseRetract idx x)
    · exact isOpen_iInter_of_finite fun x ↦
        (isOpen_retractBSet_pointwiseRetract idx comp x).inter
          (isOpen_retractCSet_pointwiseRetract idx comp x)
  exact hleft.union (isBoldfaceSigma0_one_iff.mpr hright_open).isBoldfacePi0_succ

/-- Boldface $\boldsymbol{\Pi}^0_2$ form of Proposition 4.3(ii) in $\tau_{pr}$. -/
theorem isBoldfacePi0_two_universalRetractionSet_pointwiseRetract :
    @IsBoldfacePi0 _ pointwiseRetractTopology 2 UniversalRetractionSet :=
  (@isBoldfacePi0_two_iff_isGδ _ pointwiseRetractTopology _).mpr
    isGδ_universalRetractionSet_pointwiseRetract

/-- **Proposition 4.3(ii) ($\tau_u$ part)**: $\mathcal{U}(\mathbb{U})$ is a
$G_\delta$ subset of $(\mathcal{R}(\mathbb{U}), \tau_u)$. -/
theorem isGδ_universalRetractionSet_uniform :
    @IsGδ _ uniformTopology UniversalRetractionSet := by
  obtain ⟨U, hU, heq⟩ := (@isGδ_iff_eq_iInter_nat _ pointwiseRetractTopology _).mp
    isGδ_universalRetractionSet_pointwiseRetract
  exact (@isGδ_iff_eq_iInter_nat _ uniformTopology _).mpr
    ⟨U, fun m ↦ isOpen_uniformTopology_of_isOpen_pointwiseRetractTopology (hU m), heq⟩

/-- Boldface $\boldsymbol{\Pi}^0_2$ form of Proposition 4.3(ii) in $\tau_u$. -/
theorem isBoldfacePi0_two_universalRetractionSet_uniform :
    @IsBoldfacePi0 _ uniformTopology 2 UniversalRetractionSet :=
  (@isBoldfacePi0_two_iff_isGδ _ uniformTopology _).mpr isGδ_universalRetractionSet_uniform

/-- On a fixed retract slice $\mathcal{R}(\mathbb{U}, F)$, the preimage of `retractFSet idx x` is
either `∅` or `Set.univ` because `retractDist R y = Metric.infDist y F` is constant on the slice.
-/
theorem preimage_retractFSet_fixedRetract_eq_empty_or_univ (F : Set CompleteUrysohn)
    (idx : RatExtIndex) (x : idx.A) :
    (Subtype.val ⁻¹' retractFSet idx x : Set (FixedRetractSet F)) = ∅ ∨
      (Subtype.val ⁻¹' retractFSet idx x : Set (FixedRetractSet F)) = Set.univ := by
  by_cases h : |Metric.infDist (coeRat (idx.i x)) F -
      (idx.q ⟨x.1, Finset.mem_insert_of_mem x.2⟩ : ℝ)| < 1 / ((idx.n : ℝ) + 1)
  · right
    ext R
    simp only [Set.mem_preimage, mem_retractFSet, Set.mem_univ, iff_true]
    change |Metric.infDist (coeRat (idx.i x)) (Set.range R.1) - _| < _
    rw [R.2]
    exact h
  · left
    ext R
    simp only [Set.mem_preimage, mem_retractFSet, Set.mem_empty_iff_false, iff_false]
    change ¬ |Metric.infDist (coeRat (idx.i x)) (Set.range R.1) - _| < _
    rw [R.2]
    exact h

/-- On a fixed retract slice $\mathcal{R}(\mathbb{U}, F)$, the preimage of `retractCSet idx comp x`
is either `∅` or `Set.univ`. -/
theorem preimage_retractCSet_fixedRetract_eq_empty_or_univ (F : Set CompleteUrysohn)
    (idx : RatExtIndex) (comp : RatExtCompletion idx) (x : ↑(insert idx.b idx.A)) :
    (Subtype.val ⁻¹' retractCSet idx comp x : Set (FixedRetractSet F)) = ∅ ∨
      (Subtype.val ⁻¹' retractCSet idx comp x : Set (FixedRetractSet F)) = Set.univ := by
  by_cases h : |Metric.infDist (coeRat (comp.i' x)) F - (idx.q x : ℝ)| <
      3 * (1 / ((idx.n : ℝ) + 1))
  · right
    ext R
    simp only [Set.mem_preimage, mem_retractCSet, Set.mem_univ, iff_true]
    change |Metric.infDist (coeRat (comp.i' x)) (Set.range R.1) - _| < _
    rw [R.2]
    exact h
  · left
    ext R
    simp only [Set.mem_preimage, mem_retractCSet, Set.mem_empty_iff_false, iff_false]
    change ¬ |Metric.infDist (coeRat (comp.i' x)) (Set.range R.1) - _| < _
    rw [R.2]
    exact h

/-- **Proposition 4.3(iii) ($\tau_{pr}$ part)**: for any retract
$F \subseteq \mathbb{U}$, $\mathcal{U}(\mathbb{U}, F)$ is a $G_\delta$ subset of
$(\mathcal{R}(\mathbb{U}, F), \tau_{pr})$. -/
theorem isGδ_universalFixedRetractSubtypeSet_pointwiseRetract (F : Set CompleteUrysohn) :
    @IsGδ _ (subspaceTopology pointwiseRetractTopology (FixedRetractSet F))
      (UniversalFixedRetractSubtypeSet F) := by
  let : TopologicalSpace LipschitzRetraction := pointwiseRetractTopology
  let : TopologicalSpace (FixedRetractSet F) :=
    subspaceTopology pointwiseRetractTopology (FixedRetractSet F)
  have hcont : Continuous (Subtype.val : FixedRetractSet F → LipschitzRetraction) :=
    continuous_induced_dom
  exact isGδ_universalRetractionSet_pointwiseRetract.preimage hcont

/-- **Proposition 4.3(iii) ($\tau_p$ part)**: for any retract
$F \subseteq \mathbb{U}$, $\mathcal{U}(\mathbb{U}, F)$ is a $G_\delta$ subset of
$(\mathcal{R}(\mathbb{U}, F), \tau_p)$. -/
theorem isGδ_universalFixedRetractSubtypeSet_pointwise (F : Set CompleteUrysohn) :
    @IsGδ _ (subspaceTopology pointwiseTopology (FixedRetractSet F))
      (UniversalFixedRetractSubtypeSet F) := by
  rw [← subspaceTopology_pointwiseRetract_eq_pointwise F]
  exact isGδ_universalFixedRetractSubtypeSet_pointwiseRetract F

/-- **Proposition 4.3(iii) ($\tau_u$ part)**: for any retract
$F \subseteq \mathbb{U}$, $\mathcal{U}(\mathbb{U}, F)$ is a $G_\delta$ subset of
$(\mathcal{R}(\mathbb{U}, F), \tau_u)$. -/
theorem isGδ_universalFixedRetractSubtypeSet_uniform (F : Set CompleteUrysohn) :
    @IsGδ _ (subspaceTopology uniformTopology (FixedRetractSet F))
      (UniversalFixedRetractSubtypeSet F) := by
  let : TopologicalSpace LipschitzRetraction := uniformTopology
  let : TopologicalSpace (FixedRetractSet F) :=
    subspaceTopology uniformTopology (FixedRetractSet F)
  have hcont : Continuous (Subtype.val : FixedRetractSet F → LipschitzRetraction) :=
    continuous_induced_dom
  exact isGδ_universalRetractionSet_uniform.preimage hcont

/-! ### Main Topological Size Theorems (Theorem 4.5 and Theorem 1.4) -/

/-- **Theorem 4.5(i)**: $\mathcal{U}(\mathbb{U})$ is a dense $G_{\delta\sigma\delta}$
($\boldsymbol{\Pi}^0_4$) subset of $(\mathcal{R}(\mathbb{U}), \tau_p)$. -/
theorem universalRetractionSet_dense_and_gDeltaSigmaDelta_pointwise :
    @Dense _ pointwiseTopology UniversalRetractionSet ∧
      @IsBoldfacePi0 _ pointwiseTopology 4 UniversalRetractionSet :=
  ⟨dense_universalRetractionSet_pointwise, isBoldfacePi0_four_universalRetractionSet_pointwise⟩

/-- **Theorem 4.5(ii) and Theorem 1.4**: $\mathcal{U}(\mathbb{U})$ is a dense $G_\delta$ subset
of $(\mathcal{R}(\mathbb{U}), \tau_{pr})$. -/
theorem universalRetractionSet_dense_and_isGδ_pointwiseRetract :
    @Dense _ pointwiseRetractTopology UniversalRetractionSet ∧
      @IsGδ _ pointwiseRetractTopology UniversalRetractionSet :=
  ⟨dense_universalRetractionSet_pointwiseRetract, isGδ_universalRetractionSet_pointwiseRetract⟩

end Papers.arxiv_2604_05813
