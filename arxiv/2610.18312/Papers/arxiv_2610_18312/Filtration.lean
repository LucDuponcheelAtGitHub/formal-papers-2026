module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Leproult, Maria Eulália Vares,
   "Critical oriented percolation enhanced along random supercritical horizontal lines",
   arXiv:2610.18312, https://arxiv.org/abs/2610.18312. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18312.Model
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.Independence.DisjointBlocks
public import TauCeti.Probability.Independence.InfinitePi

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProductMeasure

/-!
# Height Filtration, Law Symmetries, and Space-Time Shift Independence

Filtration structure, measurability of reachable sets and edges, reflection law symmetry, and
space-time shift independence of edge increments, formalized in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2610_18312.heightFiltration`, `Papers.arxiv_2610_18312.aboveHeightSigma`,
  `Papers.arxiv_2610_18312.indep_heightFiltration_aboveHeightSigma`,
  `Papers.arxiv_2610_18312.measurable_rightEdgeInt_heightFiltration`,
  `Papers.arxiv_2610_18312.map_leftEdgeInt_couplingMeasure_eq_map_neg_rightEdgeInt`,
  `Papers.arxiv_2610_18312.map_edgeIncrement_eq_map_rightEdgeInt`,
  `Papers.arxiv_2610_18312.indep_heightFiltration_edgeIncrement`,
  `Papers.arxiv_2610_18312.rightEdgeShiftCoord`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.18312`):
- Section 2 (lines 262–306): `heightFiltration`, `aboveHeightSigma`,
  `measurable_rightEdgeInt_heightFiltration`,
  `map_leftEdgeEReal_couplingMeasure_eq_map_neg_rightEdgeEReal`,
  `map_leftEdgeInt_couplingMeasure_eq_map_neg_rightEdgeInt`, `map_horizShift_quenchedMeasure`,
  `shiftCoupling`, `map_edgeIncrement_eq_map_rightEdgeInt`, `indep_heightFiltration_edgeIncrement`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_18312

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology unitInterval

/-! ### Section 3: Height Filtration, Law Symmetries, and Space-Time Shift Independence -/

section FiltrationAndShift

/-- Index type for the mutually independent coordinates $(\xi_i, U_z, V_k)$ of `CouplingSpace`. -/
abbrev CouplingIndex : Type :=
  ℕ ⊕ EvenLatticeSite ⊕ ℕ

/-- Value type of coordinate `idx : CouplingIndex` on `CouplingSpace`. -/
@[expose] def CouplingCoordType : CouplingIndex → Type
  | Sum.inl _ => Bool
  | Sum.inr (Sum.inl _) => unitInterval
  | Sum.inr (Sum.inr _) => unitInterval

/-- Measurable space instance on each fiber `CouplingCoordType idx`. -/
scoped instance instMeasurableSpaceCouplingCoordType (idx : CouplingIndex) :
    MeasurableSpace (CouplingCoordType idx) := by
  cases idx with
  | inl _ => exact inferInstanceAs (MeasurableSpace Bool)
  | inr s => cases s <;> exact inferInstanceAs (MeasurableSpace unitInterval)

/-- Coordinate evaluation family on `CouplingSpace` reading $\xi_i$, $U_z$, or $V_k$. -/
def couplingCoord : ∀ idx : CouplingIndex, CouplingSpace → CouplingCoordType idx
  | Sum.inl i, ω => ω.1 i
  | Sum.inr (Sum.inl z), ω => ω.2.1 z
  | Sum.inr (Sum.inr k), ω => ω.2.2 k

/-- Measurability of each coordinate evaluation `couplingCoord idx`. -/
theorem measurable_couplingCoord (idx : CouplingIndex) :
    Measurable (couplingCoord idx) := by
  cases idx with
  | inl i => exact (measurable_pi_apply i).comp measurable_fst
  | inr s =>
    cases s with
    | inl z => exact (measurable_pi_apply z).comp (measurable_fst.comp measurable_snd)
    | inr k => exact (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)

private lemma iIndepFun_prod_sum {ι₁ ι₂ Ω₁ Ω₂ : Type*} {β : ι₁ ⊕ ι₂ → Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [∀ i, MeasurableSpace (β i)]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {X₁ : ∀ i, Ω₁ → β (Sum.inl i)} {X₂ : ∀ j, Ω₂ → β (Sum.inr j)}
    (hX₁ : iIndepFun X₁ μ₁) (hX₂ : iIndepFun X₂ μ₂) :
    iIndepFun
      (fun s (ω : Ω₁ × Ω₂) ↦ Sum.casesOn (motive := β) s (fun i ↦ X₁ i ω.1) (fun j ↦ X₂ j ω.2))
      (μ₁.prod μ₂) := by
  classical
  let Z : ∀ s : ι₁ ⊕ ι₂, Ω₁ × Ω₂ → β s :=
    fun s ω ↦ Sum.casesOn (motive := β) s (fun i ↦ X₁ i ω.1) (fun j ↦ X₂ j ω.2)
  change iIndepFun Z (μ₁.prod μ₂)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S E hE
  let S₁ : Finset ι₁ := S.preimage Sum.inl Sum.inl_injective.injOn
  let S₂ : Finset ι₂ := S.preimage Sum.inr Sum.inr_injective.injOn
  let E₁ : ∀ i : ι₁, Set (β (Sum.inl i)) := fun i ↦
    if Sum.inl i ∈ S then E (Sum.inl i) else Set.univ
  let E₂ : ∀ j : ι₂, Set (β (Sum.inr j)) := fun j ↦
    if Sum.inr j ∈ S then E (Sum.inr j) else Set.univ
  have hE₁ : ∀ i ∈ S₁, MeasurableSet (E₁ i) := fun i hi ↦ by
    have hin : Sum.inl i ∈ S := Finset.mem_preimage.mp hi
    simpa [E₁, hin] using hE (Sum.inl i) hin
  have hE₂ : ∀ j ∈ S₂, MeasurableSet (E₂ j) := fun j hj ↦ by
    have hin : Sum.inr j ∈ S := Finset.mem_preimage.mp hj
    simpa [E₂, hin] using hE (Sum.inr j) hin
  let A₁ : Set Ω₁ := ⋂ i ∈ S₁, X₁ i ⁻¹' E₁ i
  let A₂ : Set Ω₂ := ⋂ j ∈ S₂, X₂ j ⁻¹' E₂ j
  have hinter : (⋂ s ∈ S, Z s ⁻¹' E s) = A₁ ×ˢ A₂ := by
    ext ⟨ω₁, ω₂⟩
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, A₁, A₂]
    constructor
    · intro h
      refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
      · have hin : Sum.inl i ∈ S := Finset.mem_preimage.mp hi
        simpa [Z, E₁, hin] using h (Sum.inl i) hin
      · have hin : Sum.inr j ∈ S := Finset.mem_preimage.mp hj
        simpa [Z, E₂, hin] using h (Sum.inr j) hin
    · rintro ⟨h1, h2⟩ s hs
      cases s with
      | inl i =>
        have hi : i ∈ S₁ := Finset.mem_preimage.mpr hs
        simpa [Z, E₁, hs] using h1 i hi
      | inr j =>
        have hj : j ∈ S₂ := Finset.mem_preimage.mpr hs
        simpa [Z, E₂, hs] using h2 j hj
  rw [hinter, Measure.prod_prod]
  have hp₁ : μ₁ A₁ = ∏ i ∈ S₁, μ₁ (X₁ i ⁻¹' E₁ i) :=
    (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hX₁) S₁ hE₁
  have hp₂ : μ₂ A₂ = ∏ j ∈ S₂, μ₂ (X₂ j ⁻¹' E₂ j) :=
    (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hX₂) S₂ hE₂
  rw [hp₁, hp₂]
  have hdisj : Disjoint (S₁.image Sum.inl) (S₂.image Sum.inr) :=
    Finset.disjoint_left.mpr fun s hs1 hs2 ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs1
      obtain ⟨j, _, h⟩ := Finset.mem_image.mp hs2
      cases h
  have hS_eq : S = S₁.image Sum.inl ∪ S₂.image Sum.inr := by
    ext s; cases s with
    | inl i => simp [S₁]
    | inr j => simp [S₂]
  have hm₁_prod : ∀ i ∈ S₁, μ₁ (X₁ i ⁻¹' E₁ i) =
      (μ₁.prod μ₂) (Z (Sum.inl i) ⁻¹' E (Sum.inl i)) := fun i hi ↦ by
    have hin : Sum.inl i ∈ S := Finset.mem_preimage.mp hi
    have hpre : Z (Sum.inl i) ⁻¹' E (Sum.inl i) = (X₁ i ⁻¹' E₁ i) ×ˢ Set.univ := by
      ext ⟨ω₁, ω₂⟩; simp [Z, E₁, hin]
    rw [hpre, Measure.prod_prod, measure_univ, mul_one]
  have hm₂_prod : ∀ j ∈ S₂, μ₂ (X₂ j ⁻¹' E₂ j) =
      (μ₁.prod μ₂) (Z (Sum.inr j) ⁻¹' E (Sum.inr j)) := fun j hj ↦ by
    have hin : Sum.inr j ∈ S := Finset.mem_preimage.mp hj
    have hpre : Z (Sum.inr j) ⁻¹' E (Sum.inr j) = Set.univ ×ˢ (X₂ j ⁻¹' E₂ j) := by
      ext ⟨ω₁, ω₂⟩; simp [Z, E₂, hin]
    rw [hpre, Measure.prod_prod, measure_univ, one_mul]
  rw [Finset.prod_congr rfl hm₁_prod, Finset.prod_congr rfl hm₂_prod, hS_eq,
    Finset.prod_union hdisj,
    Finset.prod_image (fun x _ y _ h ↦ Sum.inl_injective h),
    Finset.prod_image (fun x _ y _ h ↦ Sum.inr_injective h)]

/-- All coordinates `couplingCoord idx` ($\xi_i$, $U_z$, $V_k$) are mutually independent under
`couplingMeasure δ`. -/
theorem iIndepFun_couplingCoord (δ : unitInterval) :
    iIndepFun couplingCoord (couplingMeasure δ) := by
  have h1 : iIndepFun (fun (i : ℕ) (ξ : EnvConfig) ↦ ξ i) (envMeasure δ) := by
    rw [envMeasure_def, bernoulliHomMeasure_def]
    exact iIndepFun_eval_bernoulliProdMeasure _
  have h2 : iIndepFun (fun (z : EvenLatticeSite) (U : EvenLatticeSite → unitInterval) ↦ U z)
      uniformSiteMeasure := by
    rw [uniformSiteMeasure_def]
    exact TauCeti.Probability.iIndepFun_eval_infinitePi _
  have h3 : iIndepFun (fun (k : ℕ) (V : ℕ → unitInterval) ↦ V k) uniformAuxMeasure := by
    rw [uniformAuxMeasure_def]
    exact TauCeti.Probability.iIndepFun_eval_infinitePi _
  have h23 :=
    iIndepFun_prod_sum (β := fun s : EvenLatticeSite ⊕ ℕ ↦ CouplingCoordType (Sum.inr s)) h2 h3
  have h123 := iIndepFun_prod_sum (β := CouplingCoordType) h1 h23
  rw [couplingMeasure_def]
  refine h123.congr fun idx ↦ EventuallyEq.of_eq ?_
  ext ω
  rcases idx with i | (z | k) <;> rfl

/-- Coordinate block $\{(\xi_i)_{i \le m}, (U_z)_{z_2 \le m}\}$ up to height $m$. -/
def heightBlock (m : ℕ) : Set CouplingIndex :=
  {idx | match idx with
    | Sum.inl i => i ≤ m
    | Sum.inr (Sum.inl z) => z.1.2 ≤ m
    | Sum.inr (Sum.inr _) => False}

/-- Strict future coordinate block $\{(\xi_i)_{i > m}, (U_z)_{z_2 > m}\}$ above height $m$. -/
def strictAboveHeightBlock (m : ℕ) : Set CouplingIndex :=
  {idx | match idx with
    | Sum.inl i => m < i
    | Sum.inr (Sum.inl z) => m < z.1.2
    | Sum.inr (Sum.inr _) => False}

/-- Coordinate slice block $\{(\xi_i)_{m < i \le n}, (U_z)_{m < z_2 \le n}\}$. -/
def heightSliceBlock (m n : ℕ) : Set CouplingIndex :=
  {idx | match idx with
    | Sum.inl i => m < i ∧ i ≤ n
    | Sum.inr (Sum.inl z) => m < z.1.2 ∧ z.1.2 ≤ n
    | Sum.inr (Sum.inr _) => False}

/-- Height filtration $\mathcal{F}_m = \sigma((\xi_i)_{0 \le i \le m}, (U_z)_{z_2 \le m})$ on
`CouplingSpace`. -/
@[instance_reducible]
def heightFiltration (m : ℕ) : MeasurableSpace CouplingSpace :=
  TauCeti.Probability.blockSigma couplingCoord (heightBlock m)

/-- Definitional expansion of `heightFiltration`. -/
theorem heightFiltration_def (m : ℕ) :
    heightFiltration m = TauCeti.Probability.blockSigma couplingCoord (heightBlock m) := by rfl

/-- $\sigma$-algebra generated by $(\xi_i)_{i > m}$ and $(U_z)_{z_2 > m}$ strictly above height
$m$. -/
@[instance_reducible]
def aboveHeightSigma (m : ℕ) : MeasurableSpace CouplingSpace :=
  TauCeti.Probability.blockSigma couplingCoord (strictAboveHeightBlock m)

/-- Definitional expansion of `aboveHeightSigma`. -/
theorem aboveHeightSigma_def (m : ℕ) :
    aboveHeightSigma m =
      TauCeti.Probability.blockSigma couplingCoord (strictAboveHeightBlock m) := by rfl

/-- Monotonicity of `heightFiltration`: $\mathcal{F}_m \le \mathcal{F}_n$ for $m \le n$. -/
theorem heightFiltration_mono {m n : ℕ} (hmn : m ≤ n) :
    heightFiltration m ≤ heightFiltration n := by
  refine TauCeti.Probability.blockSigma_mono fun idx hidx ↦ ?_
  rcases idx with i | (z | k) <;> simp only [heightBlock, Set.mem_ofPred_eq] at hidx ⊢
  · exact hidx.trans hmn
  · exact hidx.trans hmn

/-- Every `heightFiltration m` is a sub-$\sigma$-algebra of the ambient product $\sigma$-algebra on
`CouplingSpace`. -/
theorem heightFiltration_le (m : ℕ) :
    heightFiltration m ≤ (inferInstance : MeasurableSpace CouplingSpace) :=
  TauCeti.Probability.blockSigma_le _ fun idx _ ↦ measurable_couplingCoord idx

/-- Every `aboveHeightSigma m` is a sub-$\sigma$-algebra of the ambient product $\sigma$-algebra on
`CouplingSpace`. -/
theorem aboveHeightSigma_le (m : ℕ) :
    aboveHeightSigma m ≤ (inferInstance : MeasurableSpace CouplingSpace) :=
  TauCeti.Probability.blockSigma_le _ fun idx _ ↦ measurable_couplingCoord idx

/-- Independence of `heightFiltration m` and `aboveHeightSigma m` under `couplingMeasure δ`. -/
theorem indep_heightFiltration_aboveHeightSigma (δ : unitInterval) (m : ℕ) :
    Indep (heightFiltration m) (aboveHeightSigma m) (couplingMeasure δ) := by
  refine TauCeti.Probability.indep_blockSigma_of_disjoint (iIndepFun_couplingCoord δ)
    measurable_couplingCoord (Set.disjoint_left.mpr fun idx h1 h2 ↦ ?_)
  rcases idx with i | (z | k) <;>
    simp only [heightBlock, strictAboveHeightBlock, Set.mem_ofPred_eq] at h1 h2 <;> omega

private lemma measurable_to_countable {Ω α : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace α]
    [Countable α] (f : Ω → α) (hf : ∀ a : α, MeasurableSet[mΩ] {ω | f ω = a}) :
    Measurable[mΩ] f := by
  intro s _
  have heq : f ⁻¹' s = ⋃ a ∈ s, {ω | f ω = a} := by ext ω; simp
  rw [heq]
  exact @MeasurableSet.biUnion _ _ mΩ _ _ (Set.to_countable s) fun a _ ↦ hf a

private def siteEndList : EvenLatticeSite → List Bool → EvenLatticeSite
  | z, [] => z
  | z, d :: ds => siteEndList (stepTarget z d) ds

private def siteVertsList : EvenLatticeSite → List Bool → Finset EvenLatticeSite
  | _, [] => ∅
  | z, d :: ds => insert (stepTarget z d) (siteVertsList (stepTarget z d) ds)

private lemma snd_mem_of_mem_siteVertsList :
    ∀ (ds : List Bool) (z u : EvenLatticeSite),
      u ∈ siteVertsList z ds → z.1.2 < u.1.2 ∧ u.1.2 ≤ z.1.2 + ds.length
  | [], _, _, hu => by simp [siteVertsList] at hu
  | d :: ds, z, u, hu => by
    rcases Finset.mem_insert.mp hu with rfl | hrest
    · simp
    · have hrec := snd_mem_of_mem_siteVertsList ds (stepTarget z d) u hrest
      rw [stepTarget_snd] at hrec; simp only [List.length_cons]; omega

private lemma hasOrientedSitePath_iff_exists_word {η : EvenLatticeSite → Bool}
    {a c : EvenLatticeSite} :
    HasOrientedSitePath η a c ↔
      a.1.2 ≤ c.1.2 ∧ ∃ w : Fin (c.1.2 - a.1.2) → Bool,
        siteEndList a (List.ofFn w) = c ∧
          ∀ u ∈ siteVertsList a (List.ofFn w), η u = true := by
  refine ⟨fun h ↦ ?_, fun ⟨_, w, hend, hopen⟩ ↦ ?_⟩
  · have hlist : ∃ ds : List Bool, ds.length = c.1.2 - a.1.2 ∧ siteEndList a ds = c ∧
        ∀ u ∈ siteVertsList a ds, η u = true := by
      induction h with
      | refl _ => exact ⟨[], by simp, rfl, by simp [siteVertsList]⟩
      | step hs hu hr ih =>
        obtain ⟨d, rfl⟩ := evenOrientedStep_iff_exists_stepTarget.mp hs
        obtain ⟨ds, hlen, hend, hds⟩ := ih
        have hle := hr.snd_le
        refine ⟨d :: ds, by rw [List.length_cons, hlen]; rw [stepTarget_snd] at hle ⊢; omega,
          hend, fun u hu_mem ↦ (Finset.mem_insert.mp hu_mem).elim (· ▸ hu) (hds u)⟩
    obtain ⟨ds, hlen, hend, hds⟩ := hlist
    let w : Fin (c.1.2 - a.1.2) → Bool := fun i ↦ ds[i.1]'(by omega)
    have hofFn : List.ofFn w = ds := List.ext_getElem (by simp [hlen]) fun i _ _ ↦ by simp [w]
    exact ⟨h.snd_le, w, hofFn.symm ▸ hend, hofFn.symm ▸ hds⟩
  · have haux : ∀ (ds : List Bool) (z : EvenLatticeSite),
        (∀ u ∈ siteVertsList z ds, η u = true) → HasOrientedSitePath η z (siteEndList z ds) := by
      intro ds
      induction ds with
      | nil => intro z _; exact .refl z
      | cons d ds ih =>
        intro z hall
        exact .step (evenOrientedStep_stepTarget z d) (hall _ (Finset.mem_insert_self _ _))
          (ih (stepTarget z d) fun u hu ↦ hall u (Finset.mem_insert_of_mem hu))
    exact hend ▸ haux (List.ofFn w) a hopen

private lemma measurableSet_mem_reachSet_of_slice {Ω : Type*} (mΩ : MeasurableSpace Ω)
    (Φ : Ω → EvenLatticeSite → Bool) (m n : ℕ)
    (hΦ : ∀ u : EvenLatticeSite, m < u.1.2 → u.1.2 ≤ n → MeasurableSet[mΩ] {ω | Φ ω u = true})
    (A : Set ℤ) (x : ℤ) :
    MeasurableSet[mΩ] {ω | x ∈ reachSet (Φ ω) m n A} := by
  classical
  by_cases hmn : m ≤ n
  · by_cases hx : Even (x + (n : ℤ))
    · let J : Finset ℤ := Finset.Icc (x - ((n : ℤ) - (m : ℤ))) (x + ((n : ℤ) - (m : ℤ)))
      have heq : {ω : Ω | x ∈ reachSet (Φ ω) m n A} =
          ⋃ a ∈ J, if hA : a ∈ A ∧ Even (a + (m : ℤ)) then
            ⋃ w : Fin (n - m) → Bool,
              if siteEndList ⟨(a, m), hA.2⟩ (List.ofFn w) = ⟨(x, n), hx⟩ then
                ⋂ u ∈ siteVertsList ⟨(a, m), hA.2⟩ (List.ofFn w), {ω | Φ ω u = true}
              else ∅
          else ∅ := by
        ext ω
        simp only [mem_reachSet_iff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
        refine ⟨fun ⟨_, a, haA, ha, hp⟩ ↦ ?_, fun ⟨a, _, hbranch⟩ ↦ ?_⟩
        · have habs := hp.abs_sub_fst_le
          have haJ : a ∈ J := by
            rw [Finset.mem_Icc]; dsimp at habs; rw [abs_le] at habs; omega
          obtain ⟨_, w, hend, hopen⟩ := hasOrientedSitePath_iff_exists_word.mp hp
          refine ⟨a, haJ, ?_⟩
          split_ifs with hcond
          · refine Set.mem_iUnion.mpr ⟨w, ?_⟩
            split_ifs with hend'
            · exact Set.mem_iInter₂.mpr fun u hu ↦ hopen u hu
            · exact False.elim (hend' hend)
          · exact False.elim (hcond ⟨haA, ha⟩)
        · split_ifs at hbranch with hcond
          · obtain ⟨w, hw⟩ := Set.mem_iUnion.mp hbranch
            split_ifs at hw with hend
            · exact ⟨hx, a, hcond.1, hcond.2, hasOrientedSitePath_iff_exists_word.mpr
                ⟨hmn, w, hend, fun u hu ↦ Set.mem_iInter₂.mp hw u hu⟩⟩
            · simp at hw
          · simp at hbranch
      rw [heq]
      refine @MeasurableSet.biUnion _ _ mΩ _ _ (Finset.countable_toSet J) fun a _ ↦ ?_
      split_ifs with hcond
      · refine @MeasurableSet.iUnion _ _ mΩ _ _ fun w ↦ ?_
        split_ifs with hend
        · refine @MeasurableSet.biInter _ _ mΩ _ _ (Finset.countable_toSet _) fun u hu ↦ ?_
          have hbds := snd_mem_of_mem_siteVertsList (List.ofFn w) ⟨(a, m), hcond.2⟩ u hu
          simp only [List.length_ofFn] at hbds
          exact hΦ u hbds.1 (by omega)
        · exact @MeasurableSet.empty _ mΩ
      · exact @MeasurableSet.empty _ mΩ
    · have hempty : {ω : Ω | x ∈ reachSet (Φ ω) m n A} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, mem_reachSet_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hx', _⟩; exact hx hx'
      rw [hempty]; exact @MeasurableSet.empty _ mΩ
  · have hempty : {ω : Ω | x ∈ reachSet (Φ ω) m n A} = ∅ := by
      ext ω
      change x ∈ reachSet (Φ ω) m n A ↔ False
      rw [reachSet_eq_empty_of_gt (Φ ω) (by omega : n < m) A]
      simp
    rw [hempty]; exact @MeasurableSet.empty _ mΩ

private lemma measurableSet_nonempty_reachSet_of_slice {Ω : Type*} (mΩ : MeasurableSpace Ω)
    (Φ : Ω → EvenLatticeSite → Bool) (m n : ℕ)
    (hΦ : ∀ u : EvenLatticeSite, m < u.1.2 → u.1.2 ≤ n → MeasurableSet[mΩ] {ω | Φ ω u = true})
    (A : Set ℤ) :
    MeasurableSet[mΩ] {ω | (reachSet (Φ ω) m n A).Nonempty} := by
  have heq : {ω : Ω | (reachSet (Φ ω) m n A).Nonempty} =
      ⋃ x : ℤ, {ω | x ∈ reachSet (Φ ω) m n A} := by
    ext ω; simp [Set.Nonempty]
  rw [heq]
  exact @MeasurableSet.iUnion _ _ mΩ _ _
    (measurableSet_mem_reachSet_of_slice mΩ Φ m n hΦ A)

private lemma measurable_csSup_reachSet_of_slice {Ω : Type*} (mΩ : MeasurableSpace Ω)
    (Φ : Ω → EvenLatticeSite → Bool) (m n : ℕ)
    (hΦ : ∀ u : EvenLatticeSite, m < u.1.2 → u.1.2 ≤ n → MeasurableSet[mΩ] {ω | Φ ω u = true})
    {A : Set ℤ} (hA : BddAbove A) :
    Measurable[mΩ] (fun ω ↦ sSup (reachSet (Φ ω) m n A)) := by
  have hge : ∀ k : ℤ, MeasurableSet[mΩ] {ω | k ≤ sSup (reachSet (Φ ω) m n A)} := by
    intro k
    have heq : {ω : Ω | k ≤ sSup (reachSet (Φ ω) m n A)} =
        ({ω | (reachSet (Φ ω) m n A).Nonempty}ᶜ ∩ if k ≤ 0 then Set.univ else ∅) ∪
          ({ω | (reachSet (Φ ω) m n A).Nonempty} ∩
            ⋃ (x : ℤ) (_ : k ≤ x), {ω | x ∈ reachSet (Φ ω) m n A}) := by
      ext ω
      by_cases hne : (reachSet (Φ ω) m n A).Nonempty
      · have hbdd := bddAbove_reachSet_of_bddAbove (Φ ω) m n hA
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, hne,
          not_true_eq_false, false_and, true_and, false_or, Set.mem_iUnion, exists_prop]
        exact ⟨fun hk ↦ ⟨sSup (reachSet (Φ ω) m n A), hk, Int.csSup_mem hne hbdd⟩,
          fun ⟨x, hkx, hx⟩ ↦ hkx.trans (le_csSup hbdd hx)⟩
      · have hemp : reachSet (Φ ω) m n A = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
          hemp, Int.csSup_empty]
        split_ifs with hk <;> simp [hk, Set.not_nonempty_empty]
    rw [heq]
    have hne_meas := measurableSet_nonempty_reachSet_of_slice mΩ Φ m n hΦ A
    have hconst : MeasurableSet[mΩ] (if k ≤ 0 then (Set.univ : Set Ω) else ∅) := by
      split_ifs; exacts [@MeasurableSet.univ _ mΩ, @MeasurableSet.empty _ mΩ]
    refine @MeasurableSet.union _ mΩ _ _ (@MeasurableSet.inter _ mΩ _ _ hne_meas.compl hconst)
      (@MeasurableSet.inter _ mΩ _ _ hne_meas (@MeasurableSet.iUnion _ _ mΩ _ _ fun x ↦ ?_))
    by_cases hkx : k ≤ x
    · exact @MeasurableSet.iUnion _ _ mΩ _ _ fun _ ↦
        measurableSet_mem_reachSet_of_slice mΩ Φ m n hΦ A x
    · simp [hkx, @MeasurableSet.empty _ mΩ]
  refine @measurable_to_countable Ω ℤ mΩ _ _ _ fun k ↦ ?_
  have heq : {ω : Ω | sSup (reachSet (Φ ω) m n A) = k} =
      {ω | k ≤ sSup (reachSet (Φ ω) m n A)} \ {ω | k + 1 ≤ sSup (reachSet (Φ ω) m n A)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_sdiff]; omega
  rw [heq]
  exact @MeasurableSet.diff _ mΩ _ _ (hge k) (hge (k + 1))

private lemma measurable_maxReachInt_of_slice {Ω : Type*} (mΩ : MeasurableSpace Ω)
    (Φ : Ω → EvenLatticeSite → Bool) (m n : ℕ)
    (hΦ : ∀ u : EvenLatticeSite, m < u.1.2 → u.1.2 ≤ n → MeasurableSet[mΩ] {ω | Φ ω u = true})
    (b : ℤ) :
    Measurable[mΩ] (fun ω ↦ maxReachInt (Φ ω) m n b) := by
  classical
  have hne_meas := measurableSet_nonempty_reachSet_of_slice mΩ Φ m n hΦ (halfLineLe m b)
  have hsup_meas := measurable_csSup_reachSet_of_slice mΩ Φ m n hΦ (bddAbove_halfLineLe m b)
  have heq : (fun ω : Ω ↦ maxReachInt (Φ ω) m n b) =
      Set.piecewise {ω | (reachSet (Φ ω) m n (halfLineLe m b)).Nonempty}
        (fun ω ↦ sSup (reachSet (Φ ω) m n (halfLineLe m b)))
        (fun _ ↦ b - ((n : ℤ) - (m : ℤ))) := by
    ext ω
    by_cases hne : (reachSet (Φ ω) m n (halfLineLe m b)).Nonempty
    · simp [Set.piecewise, hne, maxReachInt_of_nonempty hne]
    · simp [Set.piecewise, hne, maxReachInt_of_eq_empty (Set.not_nonempty_iff_eq_empty.mp hne)]
  rw [heq]
  exact Measurable.piecewise hne_meas hsup_meas (@measurable_const _ _ _ mΩ _)

private lemma measurableSet_coupledConfig_slice (pG pB : unitInterval) (m n : ℕ)
    (u : EvenLatticeSite) (hum : m < u.1.2) (hun : u.1.2 ≤ n) :
    MeasurableSet[TauCeti.Probability.blockSigma couplingCoord (heightSliceBlock m n)]
      {ω : CouplingSpace | coupledConfig pG pB ω.1 ω.2.1 u = true} := by
  let mS := TauCeti.Probability.blockSigma couplingCoord (heightSliceBlock m n)
  let cEnv : CouplingSpace → Bool := fun ω ↦ ω.1 u.1.2
  let cSite : CouplingSpace → unitInterval := fun ω ↦ ω.2.1 u
  have h1 : Measurable[mS] cEnv :=
    TauCeti.Probability.measurable_blockSigma_of_mem (Z := couplingCoord)
      (i := Sum.inl u.1.2) ⟨hum, hun⟩
  have h2 : Measurable[mS] cSite :=
    TauCeti.Probability.measurable_blockSigma_of_mem (Z := couplingCoord)
      (i := Sum.inr (Sum.inl u)) ⟨hum, hun⟩
  have heq : {ω : CouplingSpace | coupledConfig pG pB ω.1 ω.2.1 u = true} =
      (cEnv ⁻¹' {true} ∩ cSite ⁻¹' Set.Iio pB) ∪
        (cEnv ⁻¹' {false} ∩ cSite ⁻¹' Set.Iio pG) := by
    ext ω
    simp only [coupledConfig_eq_true_iff, lineProb_apply, Set.mem_union, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_ofPred_eq, cEnv, cSite]
    by_cases hξ : ω.1 u.1.2 = true
    · simp [hξ, Subtype.coe_lt_coe]
    · have hξf : ω.1 u.1.2 = false := Bool.eq_false_iff.mpr hξ
      simp [hξf, Subtype.coe_lt_coe]
  rw [heq]
  exact @MeasurableSet.union _ mS _ _
    (@MeasurableSet.inter _ mS _ _ (h1 (measurableSet_singleton true)) (h2 measurableSet_Iio))
    (@MeasurableSet.inter _ mS _ _ (h1 (measurableSet_singleton false)) (h2 measurableSet_Iio))

/-- Measurability of `{η | reachSet η m n A = ∅}` on site configurations. -/
theorem measurableSet_reachSet_eq_empty (m n : ℕ) (A : Set ℤ) :
    MeasurableSet {η : EvenLatticeSite → Bool | reachSet η m n A = ∅} := by
  have heq : {η : EvenLatticeSite → Bool | reachSet η m n A = ∅} =
      {η | (reachSet η m n A).Nonempty}ᶜ := by
    ext η; simp [Set.not_nonempty_iff_eq_empty]
  rw [heq]
  exact (measurableSet_nonempty_reachSet_of_slice MeasurableSpace.pi id m n
    (fun u _ _ ↦ (measurableSet_singleton true).preimage (measurable_pi_apply u)) A).compl

/-- Measurability of `η ↦ sSup (reachSet η m n A)` for bounded-above $A$. -/
theorem measurable_csSup_reachSet (m n : ℕ) {A : Set ℤ} (hA : BddAbove A) :
    Measurable (fun η : EvenLatticeSite → Bool ↦ sSup (reachSet η m n A)) :=
  measurable_csSup_reachSet_of_slice MeasurableSpace.pi id m n
    (fun u _ _ ↦ (measurableSet_singleton true).preimage (measurable_pi_apply u)) hA

/-- Measurability of `η ↦ maxReachInt η m n b` on site configurations. -/
theorem measurable_maxReachInt (m n : ℕ) (b : ℤ) :
    Measurable (fun η : EvenLatticeSite → Bool ↦ maxReachInt η m n b) :=
  measurable_maxReachInt_of_slice MeasurableSpace.pi id m n
    (fun u _ _ ↦ (measurableSet_singleton true).preimage (measurable_pi_apply u)) b

/-- Measurability of `η ↦ rightEdgeInt η n` on site configurations. -/
theorem measurable_rightEdgeInt (n : ℕ) :
    Measurable (fun η : EvenLatticeSite → Bool ↦ rightEdgeInt η n) :=
  measurable_maxReachInt 0 n 0

/-- Measurability of `η ↦ leftEdgeInt η n` on site configurations. -/
theorem measurable_leftEdgeInt (n : ℕ) :
    Measurable (fun η : EvenLatticeSite → Bool ↦ leftEdgeInt η n) := by
  have heq : (fun η : EvenLatticeSite → Bool ↦ leftEdgeInt η n) =
      (fun x : ℤ ↦ -x) ∘ (fun η ↦ rightEdgeInt (η ∘ reflectEvenSite) n) := by
    ext η
    have h := leftEdgeInt_reflectEvenSite (η ∘ reflectEvenSite) n
    have hinv : (η ∘ reflectEvenSite) ∘ reflectEvenSite = η := by ext z; simp
    rw [hinv] at h
    exact h
  rw [heq]
  exact (measurable_of_countable (fun x : ℤ ↦ -x)).comp
    ((measurable_rightEdgeInt n).comp
      (Measurable.of_eval fun z ↦ measurable_pi_apply (reflectEvenSite z)))

/-- Measurability of `η ↦ maxReachEReal η m n A` for bounded-above $A$. -/
theorem measurable_maxReachEReal (m n : ℕ) {A : Set ℤ} (hA : BddAbove A) :
    Measurable (fun η : EvenLatticeSite → Bool ↦ maxReachEReal η m n A) := by
  classical
  have hne_meas : MeasurableSet {η : EvenLatticeSite → Bool | (reachSet η m n A).Nonempty} :=
    measurableSet_nonempty_reachSet_of_slice MeasurableSpace.pi id m n
      (fun u _ _ ↦ (measurableSet_singleton true).preimage (measurable_pi_apply u)) A
  have heq : (fun η : EvenLatticeSite → Bool ↦ maxReachEReal η m n A) =
      Set.piecewise {η | (reachSet η m n A).Nonempty}
        (fun η ↦ (((sSup (reachSet η m n A) : ℤ) : ℝ) : EReal)) (fun _ ↦ ⊥) := by
    ext η
    by_cases hne : (reachSet η m n A).Nonempty
    · simp [Set.piecewise, hne, maxReachEReal_eq_coe_csSup hA hne]
    · have hemp : reachSet η m n A = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      simp [Set.piecewise, maxReachEReal_def, hemp]
  rw [heq]
  exact Measurable.piecewise hne_meas
    ((measurable_of_countable (fun x : ℤ ↦ ((x : ℝ) : EReal))).comp
      (measurable_csSup_reachSet m n hA))
    measurable_const

/-- Measurability of `η ↦ rightEdgeEReal η n` on site configurations. -/
theorem measurable_rightEdgeEReal (n : ℕ) :
    Measurable (fun η : EvenLatticeSite → Bool ↦ rightEdgeEReal η n) :=
  measurable_maxReachEReal 0 n (bddAbove_halfLineLe 0 0)

/-- Measurability of `η ↦ leftEdgeEReal η n` on site configurations. -/
theorem measurable_leftEdgeEReal (n : ℕ) :
    Measurable (fun η : EvenLatticeSite → Bool ↦ leftEdgeEReal η n) := by
  have heq : (fun η : EvenLatticeSite → Bool ↦ leftEdgeEReal η n) =
      Neg.neg ∘ (fun η ↦ rightEdgeEReal (η ∘ reflectEvenSite) n) := by
    ext η
    have h := leftEdgeEReal_reflectEvenSite (η ∘ reflectEvenSite) n
    have hinv : (η ∘ reflectEvenSite) ∘ reflectEvenSite = η := by ext z; simp
    rw [hinv] at h
    exact h
  rw [heq]
  exact continuous_neg.measurable.comp ((measurable_rightEdgeEReal n).comp
    (Measurable.of_eval fun z ↦ measurable_pi_apply (reflectEvenSite z)))

/-- Inclusion `heightSliceBlock m n ⊆ heightBlock n` for every $m, n \in \mathbb{N}$. -/
theorem heightSliceBlock_subset_heightBlock (m n : ℕ) :
    heightSliceBlock m n ⊆ heightBlock n := by
  intro idx hidx
  rcases idx with i | (z | k) <;>
    simp only [heightSliceBlock, heightBlock, Set.mem_ofPred_eq] at hidx ⊢
  · exact hidx.2
  · exact hidx.2

/-- Slice-block measurability of `ω ↦ maxReachInt (coupledConfig pG pB ω.1 ω.2.1) m n b`. -/
theorem measurable_maxReachInt_heightSliceBlock (pG pB : unitInterval) (m n : ℕ) (b : ℤ) :
    Measurable[TauCeti.Probability.blockSigma couplingCoord (heightSliceBlock m n)]
      (fun ω : CouplingSpace ↦ maxReachInt (coupledConfig pG pB ω.1 ω.2.1) m n b) :=
  measurable_maxReachInt_of_slice _ _ m n (measurableSet_coupledConfig_slice pG pB m n) b

/-- `maxReachInt (coupledConfig pG pB ω.1 ω.2.1) m n b` is measurable with respect to
`heightFiltration n`. -/
theorem measurable_maxReachInt_heightFiltration (pG pB : unitInterval) (m n : ℕ) (b : ℤ) :
    Measurable[heightFiltration n]
      (fun ω : CouplingSpace ↦ maxReachInt (coupledConfig pG pB ω.1 ω.2.1) m n b) :=
  (measurable_maxReachInt_heightSliceBlock pG pB m n b).mono
    (TauCeti.Probability.blockSigma_mono (heightSliceBlock_subset_heightBlock m n)) le_rfl

/-- `rightEdgeInt (coupledConfig pG pB ω.1 ω.2.1) m` is measurable with respect to
`heightFiltration m`. -/
theorem measurable_rightEdgeInt_heightFiltration (pG pB : unitInterval) (m : ℕ) :
    Measurable[heightFiltration m]
      (fun ω : CouplingSpace ↦ rightEdgeInt (coupledConfig pG pB ω.1 ω.2.1) m) :=
  measurable_maxReachInt_heightFiltration pG pB 0 m 0

/-- Reflection invariance of `quenchedMeasure pG pB ξ` under `η ↦ η ∘ reflectEvenSite`. -/
@[simp]
theorem map_reflectEvenSite_quenchedMeasure (pG pB : unitInterval) (ξ : EnvConfig) :
    (quenchedMeasure pG pB ξ).map (fun η ↦ η ∘ reflectEvenSite) = quenchedMeasure pG pB ξ := by
  rw [quenchedMeasure_def]
  have heq : (fun η : EvenLatticeSite → Bool ↦ η ∘ reflectEvenSite) =
      MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) reflectEvenSiteEquiv := by
    ext η z
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hp : lineProb pG pB ξ = fun z ↦ lineProb pG pB ξ (reflectEvenSiteEquiv z) := by
    ext z; rfl
  nth_rw 1 [hp]
  rw [heq, map_piCongrLeft_bernoulliProdMeasure]

/-- Spatial reflection on `CouplingSpace` acting on the site uniform coordinates. -/
@[expose]
def reflectCoupling (ω : CouplingSpace) : CouplingSpace :=
  (ω.1, ω.2.1 ∘ reflectEvenSite, ω.2.2)

/-- `reflectCoupling` preserves `couplingMeasure δ`. -/
@[simp]
theorem map_reflectCoupling_couplingMeasure (δ : unitInterval) :
    (couplingMeasure δ).map reflectCoupling = couplingMeasure δ := by
  have hsite : uniformSiteMeasure.map
      (fun U : EvenLatticeSite → unitInterval ↦ U ∘ reflectEvenSite) = uniformSiteMeasure := by
    rw [uniformSiteMeasure_def]
    exact Measure.map_infinitePi_infinitePi_of_inj reflectEvenSite_involutive.injective
  have hm_ref : Measurable (fun U : EvenLatticeSite → unitInterval ↦ U ∘ reflectEvenSite) :=
    Measurable.of_eval fun z ↦ measurable_pi_apply (reflectEvenSite z)
  have heq : reflectCoupling = Prod.map id (Prod.map (fun U ↦ U ∘ reflectEvenSite) id) := rfl
  rw [heq, couplingMeasure_def,
    ← Measure.map_prod_map _ _ measurable_id (hm_ref.prodMap measurable_id),
    Measure.map_id,
    ← Measure.map_prod_map _ _ hm_ref measurable_id,
    hsite, Measure.map_id]

/-- Equivariance of `coupledConfig` under `reflectCoupling`. -/
@[simp]
theorem coupledConfig_reflectCoupling (pG pB : unitInterval) (ω : CouplingSpace) :
    coupledConfig pG pB (reflectCoupling ω).1 (reflectCoupling ω).2.1 =
      coupledConfig pG pB ω.1 ω.2.1 ∘ reflectEvenSite := by
  ext z; rfl

/-- The process $(\ell_n)_{n \ge 0}$ in `EReal` has the same law under `couplingMeasure δ` as
$(-r_n)_{n \ge 0}$. -/
theorem map_leftEdgeEReal_couplingMeasure_eq_map_neg_rightEdgeEReal (pG pB δ : unitInterval) :
    (couplingMeasure δ).map
        (fun ω (n : ℕ) ↦ leftEdgeEReal (coupledConfig pG pB ω.1 ω.2.1) n) =
      (couplingMeasure δ).map
        (fun ω (n : ℕ) ↦ -rightEdgeEReal (coupledConfig pG pB ω.1 ω.2.1) n) := by
  have hm_ref : Measurable reflectCoupling :=
    measurable_fst.prodMk (((Measurable.of_eval fun z ↦ measurable_pi_apply
      (reflectEvenSite z)).comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))
  nth_rw 1 [← map_reflectCoupling_couplingMeasure δ]
  have hm_l : Measurable (fun ω : CouplingSpace ↦ fun n : ℕ ↦
      leftEdgeEReal (coupledConfig pG pB ω.1 ω.2.1) n) :=
    Measurable.of_eval fun n ↦
      (measurable_leftEdgeEReal n).comp (measurable_coupledConfig_coupling pG pB)
  rw [Measure.map_map hm_l hm_ref]
  congr 1; ext ω n
  change leftEdgeEReal (coupledConfig pG pB ω.1 ω.2.1 ∘ reflectEvenSite) n = _
  rw [leftEdgeEReal_reflectEvenSite]

/-- The process $(\ell_n)_{n \ge 0}$ in $\mathbb{Z}$ has the same law under `couplingMeasure δ` as
$(-r_n)_{n \ge 0}$. -/
theorem map_leftEdgeInt_couplingMeasure_eq_map_neg_rightEdgeInt (pG pB δ : unitInterval) :
    (couplingMeasure δ).map
        (fun ω (n : ℕ) ↦ leftEdgeInt (coupledConfig pG pB ω.1 ω.2.1) n) =
      (couplingMeasure δ).map
        (fun ω (n : ℕ) ↦ -rightEdgeInt (coupledConfig pG pB ω.1 ω.2.1) n) := by
  have hm_ref : Measurable reflectCoupling :=
    measurable_fst.prodMk (((Measurable.of_eval fun z ↦ measurable_pi_apply
      (reflectEvenSite z)).comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))
  have hm_l : Measurable (fun ω : CouplingSpace ↦ fun n : ℕ ↦
      leftEdgeInt (coupledConfig pG pB ω.1 ω.2.1) n) :=
    Measurable.of_eval fun n ↦
      (measurable_leftEdgeInt n).comp (measurable_coupledConfig_coupling pG pB)
  nth_rw 1 [← map_reflectCoupling_couplingMeasure δ]
  rw [Measure.map_map hm_l hm_ref]
  congr 1; ext ω n
  change leftEdgeInt (coupledConfig pG pB ω.1 ω.2.1 ∘ reflectEvenSite) n = _
  rw [leftEdgeInt_reflectEvenSite]

/-- Horizontal lattice equivalence $(x, n) \mapsto (x + b, n)$ for any even integer $b$. -/
def horizShiftEvenSiteEquiv (b : ℤ) (hb : Even b) : EvenLatticeSite ≃ EvenLatticeSite where
  toFun := shiftEvenSite b 0 (by simpa using hb)
  invFun := shiftEvenSite (-b) 0 (by obtain ⟨k, hk⟩ := hb; exact ⟨-k, by omega⟩)
  left_inv z := by
    ext
    · change (z.1.1 + b) + (-b) = z.1.1; omega
    · rfl
  right_inv z := by
    ext
    · change (z.1.1 + (-b)) + b = z.1.1; omega
    · rfl

/-- Horizontal translation invariance of `quenchedMeasure pG pB ξ` for any even shift $b$. -/
theorem map_horizShift_quenchedMeasure (pG pB : unitInterval) (ξ : EnvConfig) (b : ℤ)
    (hb : Even b) :
    (quenchedMeasure pG pB ξ).map (fun η ↦ η ∘ shiftEvenSite b 0 (by simpa using hb)) =
      quenchedMeasure pG pB ξ := by
  rw [quenchedMeasure_def]
  let e := (horizShiftEvenSiteEquiv b hb).symm
  have heq : (fun η : EvenLatticeSite → Bool ↦ η ∘ shiftEvenSite b 0 (by simpa using hb)) =
      MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e := by
    ext η z
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, e, horizShiftEvenSiteEquiv]
  have hp : lineProb pG pB ξ = fun z ↦ lineProb pG pB ξ (e z) := by
    ext z; simp [e, horizShiftEvenSiteEquiv, lineProb_apply]
  nth_rw 1 [hp]
  rw [heq, map_piCongrLeft_bernoulliProdMeasure]

/-- Space-time shift $\Theta_{b, m}$ on `CouplingSpace` for $b \in H_m$. -/
def shiftCoupling (b : ℤ) (m : ℕ) (hb : Even (b + (m : ℤ))) (ω : CouplingSpace) : CouplingSpace :=
  (fun i ↦ ω.1 (i + m), fun z ↦ ω.2.1 (shiftEvenSite b m hb z), fun k ↦ ω.2.2 (k + m))

/-- Measurability of `shiftCoupling b m hb`. -/
theorem measurable_shiftCoupling (b : ℤ) (m : ℕ) (hb : Even (b + (m : ℤ))) :
    Measurable (shiftCoupling b m hb) :=
  (Measurable.of_eval fun i ↦ (measurable_pi_apply (i + m)).comp measurable_fst).prodMk
    ((Measurable.of_eval fun z ↦ (measurable_pi_apply (shiftEvenSite b m hb z)).comp
        (measurable_fst.comp measurable_snd)).prodMk
      (Measurable.of_eval fun k ↦ (measurable_pi_apply (k + m)).comp
        (measurable_snd.comp measurable_snd)))

/-- `shiftCoupling b m hb` preserves `couplingMeasure δ`. -/
@[simp]
theorem map_shiftCoupling_couplingMeasure (δ : unitInterval) (b : ℤ) (m : ℕ)
    (hb : Even (b + (m : ℤ))) :
    (couplingMeasure δ).map (shiftCoupling b m hb) = couplingMeasure δ := by
  have henv : (envMeasure δ).map (fun ξ : EnvConfig ↦ fun i ↦ ξ (i + m)) = envMeasure δ := by
    rw [envMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_def]
    exact Measure.map_infinitePi_infinitePi_of_inj (add_left_injective m)
  have hsite : uniformSiteMeasure.map
      (fun U : EvenLatticeSite → unitInterval ↦ fun z ↦ U (shiftEvenSite b m hb z)) =
      uniformSiteMeasure := by
    rw [uniformSiteMeasure_def]
    exact Measure.map_infinitePi_infinitePi_of_inj (shiftEvenSite_injective b m hb)
  have haux : uniformAuxMeasure.map (fun V : ℕ → unitInterval ↦ fun k ↦ V (k + m)) =
      uniformAuxMeasure := by
    rw [uniformAuxMeasure_def]
    exact Measure.map_infinitePi_infinitePi_of_inj (add_left_injective m)
  have hm1 : Measurable (fun ξ : EnvConfig ↦ fun i ↦ ξ (i + m)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (i + m)
  have hm2 : Measurable (fun U : EvenLatticeSite → unitInterval ↦
      fun z ↦ U (shiftEvenSite b m hb z)) :=
    Measurable.of_eval fun z ↦ measurable_pi_apply (shiftEvenSite b m hb z)
  have hm3 : Measurable (fun V : ℕ → unitInterval ↦ fun k ↦ V (k + m)) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply (k + m)
  have heq : shiftCoupling b m hb = Prod.map (fun ξ i ↦ ξ (i + m))
      (Prod.map (fun U z ↦ U (shiftEvenSite b m hb z)) (fun V k ↦ V (k + m))) := by rfl
  rw [heq, couplingMeasure_def, ← Measure.map_prod_map _ _ hm1 (hm2.prodMap hm3), henv,
    ← Measure.map_prod_map _ _ hm2 hm3, hsite, haux]

/-- Equivariance of `coupledConfig` under `shiftCoupling`. -/
@[simp]
theorem coupledConfig_shiftCoupling (pG pB : unitInterval) (b : ℤ) (m : ℕ)
    (hb : Even (b + (m : ℤ))) (ω : CouplingSpace) :
    coupledConfig pG pB (shiftCoupling b m hb ω).1 (shiftCoupling b m hb ω).2.1 =
      coupledConfig pG pB ω.1 ω.2.1 ∘ shiftEvenSite b m hb := by
  ext z; rfl

private lemma couplingMeasure_inter_edgeIncrement_eq_mul (pG pB δ : unitInterval) (m : ℕ)
    {B : CouplingSpace → {b : ℤ // b ∈ lineCoords m}} (hB : Measurable[heightFiltration m] B)
    {E : Set CouplingSpace} (hE : MeasurableSet[heightFiltration m] E)
    {F : Set (ℕ → ℤ)} (hF : MeasurableSet F) :
    couplingMeasure δ
        (E ∩ {ω | (fun j : ℕ ↦
          maxReachInt (coupledConfig pG pB ω.1 ω.2.1) m (m + j) (B ω).1 - (B ω).1) ∈ F}) =
      couplingMeasure δ E *
        couplingMeasure δ
          {ω | (fun j : ℕ ↦ rightEdgeInt (coupledConfig pG pB ω.1 ω.2.1) j) ∈ F} := by
  let Y : {b : ℤ // b ∈ lineCoords m} → CouplingSpace → (ℕ → ℤ) := fun b₀ ω j ↦
    maxReachInt (coupledConfig pG pB ω.1 ω.2.1) m (m + j) b₀.1 - b₀.1
  let R : CouplingSpace → (ℕ → ℤ) := fun ω j ↦ rightEdgeInt (coupledConfig pG pB ω.1 ω.2.1) j
  have hR_meas : Measurable R :=
    Measurable.of_eval fun j ↦
      (measurable_rightEdgeInt j).comp (measurable_coupledConfig_coupling pG pB)
  have hY_above : ∀ b₀ : {b : ℤ // b ∈ lineCoords m}, Measurable[aboveHeightSigma m] (Y b₀) := by
    intro b₀
    refine @Measurable.of_eval _ _ _ (aboveHeightSigma m) _ _ fun j ↦ ?_
    have hslice : Measurable[TauCeti.Probability.blockSigma couplingCoord
        (heightSliceBlock m (m + j))]
        (fun ω : CouplingSpace ↦ maxReachInt (coupledConfig pG pB ω.1 ω.2.1) m (m + j) b₀.1) :=
      measurable_maxReachInt_heightSliceBlock pG pB m (m + j) b₀.1
    have hsub : TauCeti.Probability.blockSigma couplingCoord (heightSliceBlock m (m + j)) ≤
        aboveHeightSigma m := by
      refine TauCeti.Probability.blockSigma_mono fun idx hidx ↦ ?_
      rcases idx with i | (z | k) <;>
        simp only [heightSliceBlock, strictAboveHeightBlock, Set.mem_ofPred_eq] at hidx ⊢
      · exact hidx.1
      · exact hidx.1
    exact (measurable_of_countable (fun x : ℤ ↦ x - b₀.1)).comp (hslice.mono hsub le_rfl)
  have hY_law : ∀ b₀ : {b : ℤ // b ∈ lineCoords m},
      couplingMeasure δ (Y b₀ ⁻¹' F) = couplingMeasure δ (R ⁻¹' F) := by
    intro b₀
    have hb₀ : Even (b₀.1 + (m : ℤ)) := b₀.2
    have hcomp : Y b₀ = R ∘ shiftCoupling b₀.1 m hb₀ := by
      ext ω j
      change maxReachInt (coupledConfig pG pB ω.1 ω.2.1) m (m + j) b₀.1 - b₀.1 =
        rightEdgeInt (coupledConfig pG pB (shiftCoupling b₀.1 m hb₀ ω).1
          (shiftCoupling b₀.1 m hb₀ ω).2.1) j
      rw [coupledConfig_shiftCoupling, maxReachInt_sub_eq_rightEdgeInt_shift]
    have hpre : Y b₀ ⁻¹' F = shiftCoupling b₀.1 m hb₀ ⁻¹' (R ⁻¹' F) := by rw [hcomp]; rfl
    rw [hpre, ← Measure.map_apply (measurable_shiftCoupling b₀.1 m hb₀) (hF.preimage hR_meas),
      map_shiftCoupling_couplingMeasure]
  let Eb : {b : ℤ // b ∈ lineCoords m} → Set CouplingSpace := fun b₀ ↦ E ∩ {ω | B ω = b₀}
  have hEb_fm : ∀ b₀, MeasurableSet[heightFiltration m] (Eb b₀) := fun b₀ ↦
    @MeasurableSet.inter _ (heightFiltration m) _ _ hE (hB (measurableSet_singleton b₀))
  have hEb_meas : ∀ b₀, MeasurableSet (Eb b₀) := fun b₀ ↦ heightFiltration_le m _ (hEb_fm b₀)
  have hE_union : E = ⋃ b₀ : {b : ℤ // b ∈ lineCoords m}, Eb b₀ := by
    ext ω
    simp only [Eb, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨B ω, h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
  have hdisj_Eb : Pairwise (fun b₁ b₂ ↦ Disjoint (Eb b₁) (Eb b₂)) := by
    intro b₁ b₂ hne
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact hne (h1.2.symm.trans h2.2)
  let Ev : {b : ℤ // b ∈ lineCoords m} → Set CouplingSpace := fun b₀ ↦ Eb b₀ ∩ Y b₀ ⁻¹' F
  have hEv_union : E ∩ {ω | (fun j : ℕ ↦
      maxReachInt (coupledConfig pG pB ω.1 ω.2.1) m (m + j) (B ω).1 - (B ω).1) ∈ F} =
      ⋃ b₀ : {b : ℤ // b ∈ lineCoords m}, Ev b₀ := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Ev, Eb, Set.mem_preimage, Y]
    exact ⟨fun ⟨hωE, hωF⟩ ↦ ⟨B ω, ⟨hωE, rfl⟩, hωF⟩,
      fun ⟨b₀, ⟨hωE, hBw⟩, hωF⟩ ↦ ⟨hωE, by simpa [hBw] using hωF⟩⟩
  have hdisj_Ev : Pairwise (fun b₁ b₂ ↦ Disjoint (Ev b₁) (Ev b₂)) := fun b₁ b₂ hne ↦
    (hdisj_Eb hne).mono Set.inter_subset_left Set.inter_subset_left
  have hEv_meas : ∀ b₀, MeasurableSet (Ev b₀) := fun b₀ ↦
    (hEb_meas b₀).inter (aboveHeightSigma_le m _ (hY_above b₀ hF))
  have hind := indep_heightFiltration_aboveHeightSigma δ m
  rw [hEv_union, measure_iUnion hdisj_Ev hEv_meas]
  have hterm : ∀ b₀, couplingMeasure δ (Ev b₀) =
      couplingMeasure δ (Eb b₀) * couplingMeasure δ (R ⁻¹' F) := fun b₀ ↦ by
    rw [((Indep_iff _ _ _).mp hind) (Eb b₀) (Y b₀ ⁻¹' F) (hEb_fm b₀) (hY_above b₀ hF), hY_law b₀]
  simp_rw [hterm, ENNReal.tsum_mul_right]
  rw [← measure_iUnion hdisj_Eb hEb_meas, ← hE_union]
  rfl

/-- Measurability of the random-shift edge increment sequence for any
`heightFiltration m`-measurable shift $B : \mathrm{CouplingSpace} \to H_m$. -/
theorem measurable_edgeIncrement_of_measurable (pG pB : unitInterval) (m : ℕ)
    {B : CouplingSpace → {b : ℤ // b ∈ lineCoords m}} (hB : Measurable[heightFiltration m] B) :
    Measurable (fun ω : CouplingSpace ↦ fun j : ℕ ↦
      maxReachInt (coupledConfig pG pB ω.1 ω.2.1) m (m + j) (B ω).1 - (B ω).1) := by
  have hB' : Measurable B := hB.mono (heightFiltration_le m) le_rfl
  refine Measurable.of_eval fun j ↦ measurable_to_countable _ fun y ↦ ?_
  have heq : {ω : CouplingSpace |
      maxReachInt (coupledConfig pG pB ω.1 ω.2.1) m (m + j) (B ω).1 - (B ω).1 = y} =
      ⋃ b₀ : {b : ℤ // b ∈ lineCoords m},
        {ω | B ω = b₀} ∩
          {ω | maxReachInt (coupledConfig pG pB ω.1 ω.2.1) m (m + j) b₀.1 - b₀.1 = y} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h ↦ ⟨B ω, rfl, h⟩, fun ⟨b₀, hb₀, h⟩ ↦ by simpa [hb₀] using h⟩
  rw [heq]
  refine MeasurableSet.iUnion fun b₀ ↦ (hB' (measurableSet_singleton b₀)).inter ?_
  exact (measurableSet_singleton y).preimage ((measurable_of_countable (fun x : ℤ ↦ x - b₀.1)).comp
    ((measurable_maxReachInt m (m + j) b₀.1).comp (measurable_coupledConfig_coupling pG pB)))

/-- Distributional stationarity of edge increments: for any `heightFiltration m`-measurable shift
$B(\omega) \in H_m$, the increment sequence
$(\max \zeta_{m, m + j}(H_m^{B(\omega)}) - B(\omega))_{j \ge 0}$ has the exact same law under
`couplingMeasure δ` as $(r_j)_{j \ge 0}$. -/
theorem map_edgeIncrement_eq_map_rightEdgeInt (pG pB δ : unitInterval) (m : ℕ)
    {B : CouplingSpace → {b : ℤ // b ∈ lineCoords m}} (hB : Measurable[heightFiltration m] B) :
    (couplingMeasure δ).map (fun ω (j : ℕ) ↦
        maxReachInt (coupledConfig pG pB ω.1 ω.2.1) m (m + j) (B ω).1 - (B ω).1) =
      (couplingMeasure δ).map (fun ω (j : ℕ) ↦
        rightEdgeInt (coupledConfig pG pB ω.1 ω.2.1) j) := by
  have hm_inc := measurable_edgeIncrement_of_measurable pG pB m hB
  have hm_r : Measurable (fun ω : CouplingSpace ↦ fun j : ℕ ↦
      rightEdgeInt (coupledConfig pG pB ω.1 ω.2.1) j) :=
    Measurable.of_eval fun j ↦
      (measurable_rightEdgeInt j).comp (measurable_coupledConfig_coupling pG pB)
  ext F hF
  rw [Measure.map_apply hm_inc hF, Measure.map_apply hm_r hF]
  have h := couplingMeasure_inter_edgeIncrement_eq_mul pG pB δ m hB
    (@MeasurableSet.univ _ (heightFiltration m)) hF
  rw [Set.univ_inter, measure_univ, one_mul] at h
  exact h

/-- Independence of `heightFiltration m` and the random-shift edge increment sequence
$(\max \zeta_{m, m + j}(H_m^{B(\omega)}) - B(\omega))_{j \ge 0}$ under `couplingMeasure δ`. -/
theorem indep_heightFiltration_edgeIncrement (pG pB δ : unitInterval) (m : ℕ)
    {B : CouplingSpace → {b : ℤ // b ∈ lineCoords m}} (hB : Measurable[heightFiltration m] B) :
    Indep (heightFiltration m)
      (MeasurableSpace.comap (fun ω (j : ℕ) ↦
        maxReachInt (coupledConfig pG pB ω.1 ω.2.1) m (m + j) (B ω).1 - (B ω).1) inferInstance)
      (couplingMeasure δ) := by
  rw [Indep_iff]
  intro s t hs ht
  obtain ⟨F, hF, rfl⟩ := ht
  have h1 := couplingMeasure_inter_edgeIncrement_eq_mul pG pB δ m hB hs hF
  have h2 := couplingMeasure_inter_edgeIncrement_eq_mul pG pB δ m hB
    (@MeasurableSet.univ _ (heightFiltration m)) hF
  rw [Set.univ_inter, measure_univ, one_mul] at h2
  rw [← h2] at h1
  exact h1

/-- Canonical `heightFiltration m`-measurable random shift $B(\omega) = r_m(\omega) \in H_m$. -/
@[expose]
noncomputable def rightEdgeShiftCoord (pG pB : unitInterval) (m : ℕ) (ω : CouplingSpace) :
    {b : ℤ // b ∈ lineCoords m} :=
  ⟨rightEdgeInt (coupledConfig pG pB ω.1 ω.2.1) m,
    rightEdgeInt_mem_lineCoords (coupledConfig pG pB ω.1 ω.2.1) m⟩

/-- `rightEdgeShiftCoord pG pB m` is `heightFiltration m`-measurable. -/
theorem measurable_rightEdgeShiftCoord (pG pB : unitInterval) (m : ℕ) :
    Measurable[heightFiltration m] (rightEdgeShiftCoord pG pB m) := by
  refine @measurable_to_countable _ _ (heightFiltration m) _ _ _ fun b₀ ↦ ?_
  have heq : {ω : CouplingSpace | rightEdgeShiftCoord pG pB m ω = b₀} =
      {ω | rightEdgeInt (coupledConfig pG pB ω.1 ω.2.1) m = b₀.1} := by
    ext ω; simp [rightEdgeShiftCoord, Subtype.ext_iff]
  rw [heq]
  exact measurable_rightEdgeInt_heightFiltration pG pB m (measurableSet_singleton b₀.1)

end FiltrationAndShift

end Papers.arxiv_2610_18312
