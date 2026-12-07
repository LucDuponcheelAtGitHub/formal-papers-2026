module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cellarosi, "Density of large
   holes among power-free lattice points", arXiv:2609.25457 (v2),
   https://arxiv.org/abs/2609.25457v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25457.Allocation
public import Papers.arxiv_2609_25457.RepresentativeDensity
public import Papers.arxiv_2609_25457.Survivors

import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Constructions.Pi
import Papers.arxiv_2609_25457.Capacity

/-!
# Conditioning Upper Bound for the Deep-Point Density

Formalizes the small-prime conditioning bound
$\eta_{d,r,q}(R) \le Z_{dr, K}((2R)^{1/r})$ and the dimension-uniform lower bound
$-\log \eta_{d,r,q}(R) \ge \Phi_{dr}(K) - A_0 dr K$ with $K = K_{d,r,q}(R)$ from Section 5.1 of
Francesco Cellarosi, *Density of large holes among power-free lattice points* (`arXiv:2609.25457v2`,
`power_free_lattice_holes_v56.tex`), under standard Lean axioms.

## Main declarations

- `deepDensity_le_totalAllocWeight`: conditioning upper bound
  $\eta_{d,r,q}(R) \le Z_{dr, K_{d,r,q}(R)}((2R)^{1/r})$ (`eq:centre-average-conditioning`).
- `exists_neg_log_deepDensity_ge`: dimension-uniform lower bound
  $-\log \eta_{d,r,q}(R) \ge \Phi_{dr}(K) - A_0 dr K$ (`rem:centre-upper-variable-dimension`,
  `eq:centre-upper-K`).

## Source correspondence

`power_free_lattice_holes_v56.tex`:
- `\label{eq:centre-conditioning-event}`–`\label{eq:centre-average-conditioning}`
  (lines 2572–2633): `deepDensity_le_totalAllocWeight`.
- `\label{rem:centre-upper-variable-dimension}` (`\label{eq:centre-upper-K}`, lines 2656–2671):
  `exists_neg_log_deepDensity_ge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_25457

open Filter Finset MeasureTheory
open scoped BigOperators ENNReal

section ConditioningUpper

private abbrev InjPrimeTuple (K : ℕ) (L : ℝ) : Type :=
  {φ : Fin K → Nat.Primes // Function.Injective φ ∧ ∀ i : Fin K, L < (φ i : ℝ)}

private abbrev StrictPrimeTuple (K : ℕ) (L : ℝ) : Type :=
  {ℓ : Fin K → Nat.Primes // StrictMono (fun i ↦ (ℓ i : ℕ)) ∧ ∀ i : Fin K, L < (ℓ i : ℝ)}

private lemma card_image_injPrimeTuple {K : ℕ} {L : ℝ} (φ : InjPrimeTuple K L) :
    (Finset.univ.image (fun i : Fin K ↦ (φ.1 i : ℕ))).card = K := by
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ φ.2.1 (Nat.Primes.coe_nat_injective h)),
    Finset.card_fin]

private noncomputable def injEquivStrictProdPerm (K : ℕ) (L : ℝ) :
    InjPrimeTuple K L ≃ StrictPrimeTuple K L × Equiv.Perm (Fin K) := by
  classical
  refine
    { toFun := fun φ ↦
        let vals : Finset ℕ := Finset.univ.image (fun i : Fin K ↦ (φ.1 i : ℕ))
        have hcard : vals.card = K := card_image_injPrimeTuple φ
        let emb : Fin K ↪o ℕ := vals.orderEmbOfFin hcard
        have hmem_emb : ∀ i : Fin K, ∃ j : Fin K, (φ.1 j : ℕ) = emb i := fun i ↦ by
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem vals hcard i)
          exact ⟨j, hj⟩
        let ℓ : StrictPrimeTuple K L :=
          ⟨fun i ↦ ⟨emb i, (hmem_emb i).choose_spec ▸ (φ.1 (hmem_emb i).choose).2⟩,
            emb.strictMono,
            fun i ↦ by
              obtain ⟨j, hj⟩ := hmem_emb i
              change L < ((emb i : ℕ) : ℝ)
              rw [← hj]
              exact φ.2.2 j⟩
        have hbij : Function.Bijective (fun j : Fin K ↦
            ((Finset.orderIsoOfFin vals hcard).symm
              ⟨(φ.1 j : ℕ), Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)) := by
          refine (Finite.injective_iff_bijective).mp fun j₁ j₂ h ↦ ?_
          have h' := congrArg (fun k ↦ (Finset.orderIsoOfFin vals hcard k).1) h
          simp only [OrderIso.apply_symm_apply] at h'
          exact φ.2.1 (Nat.Primes.coe_nat_injective h')
        (ℓ, Equiv.ofBijective _ hbij)
      invFun := fun p ↦
        ⟨fun i ↦ p.1.1 (p.2 i),
          fun _ _ h ↦
            p.2.injective (p.1.2.1.injective (congrArg (fun q : Nat.Primes ↦ (q : ℕ)) h)),
          fun i ↦ p.1.2.2 (p.2 i)⟩
      left_inv := fun φ ↦ by
        apply Subtype.ext; funext i; apply Subtype.ext
        dsimp only
        have h := congrArg Subtype.val
          ((Finset.orderIsoOfFin (Finset.univ.image (fun j : Fin K ↦ (φ.1 j : ℕ)))
            (card_image_injPrimeTuple φ)).apply_symm_apply
            ⟨(φ.1 i : ℕ), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
        exact h
      right_inv := fun ⟨ℓ, σ⟩ ↦ by
        let φ : InjPrimeTuple K L :=
          ⟨fun i ↦ ℓ.1 (σ i),
            fun _ _ h ↦
              σ.injective (ℓ.2.1.injective (congrArg (fun q : Nat.Primes ↦ (q : ℕ)) h)),
            fun i ↦ ℓ.2.2 (σ i)⟩
        have hvals : Finset.univ.image (fun j : Fin K ↦ (φ.1 j : ℕ)) =
            Finset.univ.image (fun i : Fin K ↦ (ℓ.1 i : ℕ)) := by
          ext m; simp only [Finset.mem_image, Finset.mem_univ, true_and, φ]
          exact ⟨fun ⟨j, hj⟩ ↦ ⟨σ j, hj⟩, fun ⟨i, hi⟩ ↦ ⟨σ.symm i, by simpa using hi⟩⟩
        have hℓ_eq : ∀ i : Fin K,
            ((Finset.univ.image (fun j : Fin K ↦ (φ.1 j : ℕ))).orderEmbOfFin
              (card_image_injPrimeTuple φ)) i = (ℓ.1 i : ℕ) := by
          intro i
          let emb1 : Fin K ↪o ℕ :=
            (Finset.univ.image (fun j : Fin K ↦ (φ.1 j : ℕ))).orderEmbOfFin
              (card_image_injPrimeTuple φ)
          let emb2 : Fin K ↪o ℕ := OrderEmbedding.ofStrictMono (fun k ↦ (ℓ.1 k : ℕ)) ℓ.2.1
          have hrange : Set.range emb1 = Set.range emb2 := by
            rw [Finset.range_orderEmbOfFin, hvals]
            ext m; simp [emb2]
          exact congrFun (congrArg DFunLike.coe (OrderEmbedding.eq_of_range_eq hrange)) i
        apply Prod.ext
        · apply Subtype.ext; funext i; apply Subtype.ext
          exact hℓ_eq i
        · refine Equiv.ext fun j ↦ ?_
          dsimp only [Equiv.ofBijective_apply]
          apply ℓ.2.1.injective
          have h1 := hℓ_eq ((Finset.orderIsoOfFin _ (card_image_injPrimeTuple φ)).symm
            ⟨(φ.1 j : ℕ), Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
          have h2 : ((Finset.univ.image (fun k : Fin K ↦ (φ.1 k : ℕ))).orderEmbOfFin
              (card_image_injPrimeTuple φ)
              ((Finset.orderIsoOfFin _ (card_image_injPrimeTuple φ)).symm
                ⟨(φ.1 j : ℕ), Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)) =
              (φ.1 j : ℕ) :=
            congrArg Subtype.val
              ((Finset.orderIsoOfFin _ (card_image_injPrimeTuple φ)).apply_symm_apply
                ⟨(φ.1 j : ℕ), Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
          exact h1.symm.trans h2 }

private lemma summable_strictPrimeTuple {s : ℝ} (hs : 1 < s) (K : ℕ) (L : ℝ) :
    Summable (fun ℓ : StrictPrimeTuple K L ↦ ∏ i : Fin K, ((ℓ.1 i : ℕ) : ℝ) ^ (-s)) := by
  have hZ := totalAllocWeight_summable hs K L
  let f : StrictPrimeTuple K L →
      {J : Finset Nat.Primes // J.card = K ∧ ∀ p ∈ J, L < (p : ℝ)} :=
    fun ℓ ↦ ⟨Finset.univ.image ℓ.1,
      by rw [Finset.card_image_of_injective _
          (fun _ _ h ↦ ℓ.2.1.injective (congrArg (fun p : Nat.Primes ↦ (p : ℕ)) h)),
          Finset.card_fin],
      fun p hp ↦ by rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩; exact ℓ.2.2 i⟩
  have hf_inj : Function.Injective f := by
    intro ℓ₁ ℓ₂ h
    have hset : Finset.univ.image ℓ₁.1 = Finset.univ.image ℓ₂.1 := congrArg Subtype.val h
    have hrange : Set.range (OrderEmbedding.ofStrictMono (fun i ↦ (ℓ₁.1 i : ℕ)) ℓ₁.2.1) =
        Set.range (OrderEmbedding.ofStrictMono (fun i ↦ (ℓ₂.1 i : ℕ)) ℓ₂.2.1) := by
      ext m; simp only [Set.mem_range, OrderEmbedding.coe_ofStrictMono]
      constructor
      · rintro ⟨i, rfl⟩
        have hmem : ℓ₁.1 i ∈ Finset.univ.image ℓ₂.1 :=
          hset ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
        rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
        exact ⟨j, congrArg (fun p : Nat.Primes ↦ (p : ℕ)) hj⟩
      · rintro ⟨j, rfl⟩
        have hmem : ℓ₂.1 j ∈ Finset.univ.image ℓ₁.1 :=
          hset.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
        rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
        exact ⟨i, congrArg (fun p : Nat.Primes ↦ (p : ℕ)) hi⟩
    apply Subtype.ext; funext i; apply Subtype.ext
    exact congrFun (congrArg DFunLike.coe (OrderEmbedding.eq_of_range_eq hrange)) i
  refine (hZ.comp_injective hf_inj).congr fun ℓ ↦ ?_
  dsimp only [Function.comp_apply, f]
  rw [Finset.prod_image (fun _ _ _ _ h ↦
    ℓ.2.1.injective (congrArg (fun p : Nat.Primes ↦ (p : ℕ)) h))]

private lemma summable_injPrimeTuple {s : ℝ} (hs : 1 < s) (K : ℕ) (L : ℝ) :
    Summable (fun φ : InjPrimeTuple K L ↦ ∏ i : Fin K, ((φ.1 i : ℕ) : ℝ) ^ (-s)) := by
  have h1 := summable_strictPrimeTuple hs K L
  have hprod : Summable (fun p : StrictPrimeTuple K L × Equiv.Perm (Fin K) ↦
      ∏ i : Fin K, ((p.1.1 i : ℕ) : ℝ) ^ (-s)) :=
    (Equiv.summable_iff (Equiv.prodComm _ _)).mp
      ((summable_prod_of_nonneg (fun _ ↦ Finset.prod_nonneg fun _ _ ↦
        Real.rpow_nonneg (Nat.cast_nonneg _) _)).mpr
        ⟨fun _ ↦ h1, Summable.of_finite⟩)
  refine (hprod.comp_injective (injEquivStrictProdPerm K L).injective).congr fun φ ↦ ?_
  dsimp only [Function.comp_apply]
  have hinv := (injEquivStrictProdPerm K L).symm_apply_apply φ
  have hprod_eq : ∏ i : Fin K, (((injEquivStrictProdPerm K L φ).1.1 i : ℕ) : ℝ) ^ (-s) =
      ∏ i : Fin K, (((injEquivStrictProdPerm K L φ).1.1
        ((injEquivStrictProdPerm K L φ).2 i) : ℕ) : ℝ) ^ (-s) :=
    (Equiv.prod_comp (injEquivStrictProdPerm K L φ).2
      (fun i ↦ (((injEquivStrictProdPerm K L φ).1.1 i : ℕ) : ℝ) ^ (-s))).symm
  rw [hprod_eq]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hi : (injEquivStrictProdPerm K L φ).1.1 ((injEquivStrictProdPerm K L φ).2 i) = φ.1 i :=
    congrFun (congrArg Subtype.val hinv) i
  rw [hi]

private lemma tsum_injPrimeTuple_eq_totalAllocWeight {s : ℝ} (hs : 1 < s) (K : ℕ) (L : ℝ) :
    (∑' φ : InjPrimeTuple K L, ∏ i : Fin K, ((φ.1 i : ℕ) : ℝ) ^ (-s)) =
      totalAllocWeight s K L := by
  rw [totalAllocWeight_eq_tsum_strictMono]
  rw [← (injEquivStrictProdPerm K L).symm.tsum_eq]
  have hcongr : ∀ p : StrictPrimeTuple K L × Equiv.Perm (Fin K),
      ∏ i : Fin K, ((((injEquivStrictProdPerm K L).symm p).1 i : ℕ) : ℝ) ^ (-s) =
        ∏ i : Fin K, ((p.1.1 i : ℕ) : ℝ) ^ (-s) := fun ⟨ℓ, σ⟩ ↦
    Equiv.prod_comp σ (fun i ↦ ((ℓ.1 i : ℕ) : ℝ) ^ (-s))
  simp_rw [hcongr]
  have hprod_sum : Summable (fun p : StrictPrimeTuple K L × Equiv.Perm (Fin K) ↦
      ∏ i : Fin K, ((p.1.1 i : ℕ) : ℝ) ^ (-s)) :=
    ((summable_injPrimeTuple hs K L).comp_injective
      (injEquivStrictProdPerm K L).symm.injective).congr hcongr
  rw [hprod_sum.tsum_prod' (fun _ ↦ Summable.of_finite)]
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, tsum_mul_left]

private lemma measurableSet_primeCoord_singleton {d r : ℕ} {p : Nat.Primes}
    (x : PrimeCoord d r p) : MeasurableSet ({x} : Set (PrimeCoord d r p)) := by
  rw [show ({x} : Set (PrimeCoord d r p)) =
      ⋂ i : Fin d, (fun u : PrimeCoord d r p ↦ u i) ⁻¹' {x i} from by ext u; simp [funext_iff]]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.of_discrete.preimage (measurable_pi_apply i)

private lemma modelProb_inter_assignEvent_eq {d r K : ℕ} {L : ℝ}
    (S : Finset Nat.Primes) (hS : ∀ p ∈ S, ((p : ℕ) : ℝ) ≤ L)
    (w : ∀ p : S, PrimeCoord d r p.1)
    (n : Fin K → Fin d → ℤ) (φ : InjPrimeTuple K L) :
    let A : Set (ModelSpace d r) :=
      Set.pi (S : Set Nat.Primes) (fun p ↦ if hp : p ∈ S then {w ⟨p, hp⟩} else Set.univ)
    let E : Set (ModelSpace d r) :=
      {ω : ModelSpace d r | ∀ i : Fin K, ω (φ.1 i) = fun j ↦ (n i j : ZMod ((φ.1 i : ℕ) ^ r))}
    modelProb d r (A ∩ E) =
      modelProb d r A * ∏ i : Fin K, (((φ.1 i : ℕ) : ℝ≥0∞) ^ (d * r))⁻¹ := by
  classical
  intro A E
  let P : Finset Nat.Primes := Finset.univ.image φ.1
  have hdisj : Disjoint S P := by
    rw [Finset.disjoint_left]
    intro p hpS hpP
    rcases Finset.mem_image.mp hpP with ⟨i, _, rfl⟩
    exact (hS _ hpS).not_gt (φ.2.2 i)
  let C (p : Nat.Primes) : Set (PrimeCoord d r p) :=
    if hp : p ∈ S then {w ⟨p, hp⟩}
    else if hpP : p ∈ P then
      {fun j : Fin d ↦ (n ((Finset.mem_image.mp hpP).choose) j : ZMod ((p : ℕ) ^ r))}
    else Set.univ
  have hC_meas : ∀ p ∈ S ∪ P, MeasurableSet (C p) := fun p _ ↦ by
    dsimp only [C]; split_ifs
    · exact measurableSet_primeCoord_singleton _
    · exact measurableSet_primeCoord_singleton _
    · exact MeasurableSet.univ
  have hAE_eq : A ∩ E = Set.pi ((S ∪ P : Finset Nat.Primes) : Set Nat.Primes) C := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_union,
      Set.mem_ofPred_eq, A, E, C]
    constructor
    · rintro ⟨hA, hE⟩ p (hpS | hpP)
      · simpa [hpS] using hA p hpS
      · have hpS' : p ∉ S := Finset.disjoint_right.mp hdisj hpP
        simp only [hpS', ↓reduceDIte, hpP, Set.mem_singleton_iff]
        have hi : φ.1 (Finset.mem_image.mp hpP).choose = p :=
          (Finset.mem_image.mp hpP).choose_spec.2
        generalize hk : (Finset.mem_image.mp hpP).choose = k at hi ⊢
        cases hi
        exact hE k
    · intro h
      refine ⟨fun p hpS ↦ by simpa [hpS] using h p (Or.inl hpS), fun i ↦ ?_⟩
      have hpP : φ.1 i ∈ P := Finset.mem_image_of_mem _ (Finset.mem_univ i)
      have hpS' : φ.1 i ∉ S := Finset.disjoint_right.mp hdisj hpP
      have hmem := h (φ.1 i) (Or.inr hpP)
      simp only [hpS', ↓reduceDIte, hpP, Set.mem_singleton_iff] at hmem
      have hi_eq : (Finset.mem_image.mp hpP).choose = i :=
        φ.2.1 (Finset.mem_image.mp hpP).choose_spec.2
      rw [hi_eq] at hmem
      exact hmem
  have hA_meas : ∀ p ∈ S, MeasurableSet
      (if hp : p ∈ S then ({w ⟨p, hp⟩} : Set (PrimeCoord d r p)) else Set.univ) := fun p hp ↦ by
    simp only [hp, ↓reduceDIte]; exact measurableSet_primeCoord_singleton _
  rw [hAE_eq, modelProb_def, Measure.infinitePi_pi _ hC_meas,
    Measure.infinitePi_pi _ hA_meas, Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_congr rfl fun p hpS ↦ ?_
    simp only [C, hpS, ↓reduceDIte]
  · rw [Finset.prod_image (fun _ _ _ _ h ↦ φ.2.1 h)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hpP : φ.1 i ∈ P := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hpS' : φ.1 i ∉ S := Finset.disjoint_right.mp hdisj hpP
    simp only [C, hpS', hpP, ↓reduceDIte, primeUnif_singleton]

/-- Small-prime conditioning upper bound (`eq:centre-average-conditioning`):
for $r \ge 1$, $dr > 1$, $1 \le q \le \infty$, and $R \ge 0$,
$\eta_{d,r,q}(R) \le Z_{dr, K_{d,r,q}(R)}((2R)^{1/r})$. -/
theorem deepDensity_le_totalAllocWeight {d r : ℕ} (hr : 1 ≤ r) (hdr : 1 < d * r)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R) :
    deepDensity d r q R ≤
      totalAllocWeight ((d * r : ℕ) : ℝ) (minUncoveredCount d r q R)
        ((2 * R) ^ (1 / (r : ℝ))) := by
  classical
  let s : ℕ := d * r
  let z : ℝ := (2 * R) ^ (1 / (r : ℝ))
  let K : ℕ := minUncoveredCount d r q R
  let S : Finset Nat.Primes := primesUpTo ⌊z⌋₊
  have (p : S) : NeZero ((p.1 : ℕ) ^ r) := ⟨pow_ne_zero r p.1.prop.ne_zero⟩
  let W : Type := ∀ p : S, PrimeCoord d r p.1
  let A (w : W) : Set (ModelSpace d r) :=
    Set.pi (S : Set Nat.Primes) (fun p ↦ if hp : p ∈ S then {w ⟨p, hp⟩} else Set.univ)
  let Hole : Set (ModelSpace d r) := {ω : ModelSpace d r | window d q R ⊆ randomNonRFree d r ω}
  have hS_le : ∀ p ∈ S, ((p : ℕ) : ℝ) ≤ z := fun p hp ↦ (mem_primesUpTo_floor_iff p z).mp hp
  have hA_meas : ∀ w : W, MeasurableSet (A w) := fun w ↦
    MeasurableSet.pi (Finset.countable_toSet S) fun p hp ↦ by
      simp only [Finset.mem_coe.mp hp, ↓reduceDIte]
      exact measurableSet_primeCoord_singleton _
  have hA_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset W)) A := by
    intro w₁ _ w₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω hω₁ hω₂
    apply hne; funext ⟨p, hp⟩
    have h1 := hω₁ p (Finset.mem_coe.mpr hp)
    have h2 := hω₂ p (Finset.mem_coe.mpr hp)
    simp only [hp, ↓reduceDIte, Set.mem_singleton_iff] at h1 h2
    exact h1.symm.trans h2
  have hA_cover : (⋃ w ∈ (Finset.univ : Finset W), A w) = Set.univ := by
    ext ω
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨fun p ↦ ω p.1, fun p hp ↦ ?_⟩
    simp only [Finset.mem_coe.mp hp, ↓reduceDIte, Set.mem_singleton_iff]
  have hsum_A : ∑ w ∈ (Finset.univ : Finset W), modelProb d r (A w) = 1 := by
    rw [← measure_biUnion_finset hA_disj (fun w _ ↦ hA_meas w), hA_cover, measure_univ]
  have hcond_le : ∀ w : W, modelProb d r (A w ∩ Hole) ≤
      modelProb d r (A w) *
        ∑' φ : InjPrimeTuple K z, ∏ i : Fin K, (((φ.1 i : ℕ) : ℝ≥0∞) ^ s)⁻¹ := by
    intro w
    let v : ModelSpace d r := fun p ↦ if hp : p ∈ S then w ⟨p, hp⟩ else 0
    let T : Finset (Fin d → ℤ) := uncoveredFinset d r q R z v
    have hK_le : K ≤ T.card := by
      have h := minUncoveredCount_le_uncoveredCount d r q R v
      rwa [uncoveredCount_def] at h
    obtain ⟨U, hU_sub, hU_card⟩ := Finset.exists_subset_card_eq hK_le
    let eU : Fin K ≃ U := (Fintype.equivFinOfCardEq (by simp [hU_card])).symm
    let n : Fin K → Fin d → ℤ := fun i ↦ (eU i).1
    have hn_inj : Function.Injective n := fun i₁ i₂ h ↦ eU.injective (Subtype.ext h)
    have hn_mem : ∀ i : Fin K, n i ∈ T := fun i ↦ hU_sub (eU i).2
    let E (φ : InjPrimeTuple K z) : Set (ModelSpace d r) :=
      {ω : ModelSpace d r | ∀ i : Fin K, ω (φ.1 i) = fun j ↦ (n i j : ZMod ((φ.1 i : ℕ) ^ r))}
    have hsub : A w ∩ Hole ⊆ ⋃ φ : InjPrimeTuple K z, (A w ∩ E φ) := by
      intro ω ⟨hωA, hωH⟩
      have hex : ∀ i : Fin K, ∃ p : Nat.Primes, z < (p : ℝ) ∧
          ω p = fun j : Fin d ↦ (n i j : ZMod ((p : ℕ) ^ r)) := by
        intro i
        have hni_T := mem_uncoveredFinset_iff.mp (hn_mem i)
        have hni_W : n i ∈ randomNonRFree d r ω := hωH hni_T.1
        rw [mem_randomNonRFree_iff] at hni_W
        obtain ⟨p, hp⟩ := hni_W
        refine ⟨p, ?_, funext fun j ↦ (hp j).symm⟩
        by_contra hle; push Not at hle
        have hpS : p ∈ S := (mem_primesUpTo_floor_iff p z).mpr hle
        have hωp := hωA p (Finset.mem_coe.mpr hpS)
        simp only [hpS, ↓reduceDIte, Set.mem_singleton_iff] at hωp
        have hvp : v p = w ⟨p, hpS⟩ := by simp [v, hpS]
        exact hni_T.2 p hpS (by rw [hvp, ← hωp]; exact funext hp)
      choose φ hφ_gt hφ_eq using hex
      have hφ_inj : Function.Injective φ := by
        intro i₁ i₂ hEq
        have hp_gt : 2 * R < (((φ i₁ : ℕ) ^ r : ℕ) : ℝ) := by
          have h := hφ_gt i₁
          by_contra hle; push Not at hle
          exact h.not_ge ((prime_le_two_mul_rpow_inv_iff hr hR (φ i₁)).mpr hle)
        have hcard1 := card_cosetWindowFinset_le_one_of_lt hq hp_gt (n i₁)
        have h1_mem : n i₁ ∈ cosetWindowFinset d q R ((φ i₁ : ℕ) ^ r) (n i₁) := by
          rw [mem_cosetWindowFinset_iff hq]
          exact ⟨(mem_windowFinset_iff hq R (n i₁)).mp (mem_uncoveredFinset_iff.mp (hn_mem i₁)).1,
            fun j ↦ rfl⟩
        have h2_mem : n i₂ ∈ cosetWindowFinset d q R ((φ i₁ : ℕ) ^ r) (n i₁) := by
          rw [mem_cosetWindowFinset_iff hq]
          refine ⟨(mem_windowFinset_iff hq R (n i₂)).mp (mem_uncoveredFinset_iff.mp (hn_mem i₂)).1,
            fun j ↦ ?_⟩
          have hcong1 := congrFun (hφ_eq i₁) j
          have hcong2 := congrFun (hφ_eq i₂) j
          rw [← hEq] at hcong2
          exact hcong2.symm.trans hcong1
        exact hn_inj (Finset.card_le_one.mp hcard1 (n i₁) h1_mem (n i₂) h2_mem)
      exact Set.mem_iUnion.mpr ⟨⟨φ, hφ_inj, hφ_gt⟩, hωA, hφ_eq⟩
    calc modelProb d r (A w ∩ Hole)
        ≤ modelProb d r (⋃ φ : InjPrimeTuple K z, (A w ∩ E φ)) := measure_mono hsub
      _ ≤ ∑' φ : InjPrimeTuple K z, modelProb d r (A w ∩ E φ) := measure_iUnion_le _
      _ = ∑' φ : InjPrimeTuple K z,
            modelProb d r (A w) * ∏ i : Fin K, (((φ.1 i : ℕ) : ℝ≥0∞) ^ s)⁻¹ := by
          refine tsum_congr fun φ ↦ modelProb_inter_assignEvent_eq S hS_le w n φ
      _ = modelProb d r (A w) *
            ∑' φ : InjPrimeTuple K z, ∏ i : Fin K, (((φ.1 i : ℕ) : ℝ≥0∞) ^ s)⁻¹ :=
          ENNReal.tsum_mul_left
  have hHole_eq : Hole = ⋃ w ∈ (Finset.univ : Finset W), (A w ∩ Hole) := by
    rw [← Set.iUnion₂_inter, hA_cover, Set.univ_inter]
  have hHole_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset W)) (fun w ↦ A w ∩ Hole) :=
    fun w₁ hw₁ w₂ hw₂ hne ↦
      (hA_disj hw₁ hw₂ hne).mono Set.inter_subset_left Set.inter_subset_left
  have hHole_meas : MeasurableSet Hole := measurableSet_window_subset_randomNonRFree d r q R
  have hmeas_le : modelProb d r Hole ≤
      ∑' φ : InjPrimeTuple K z, ∏ i : Fin K, (((φ.1 i : ℕ) : ℝ≥0∞) ^ s)⁻¹ := by
    calc modelProb d r Hole
        = ∑ w ∈ (Finset.univ : Finset W), modelProb d r (A w ∩ Hole) := by
            conv_lhs => rw [hHole_eq]
            exact measure_biUnion_finset hHole_disj (fun w _ ↦ (hA_meas w).inter hHole_meas)
      _ ≤ ∑ w ∈ (Finset.univ : Finset W),
            modelProb d r (A w) *
              ∑' φ : InjPrimeTuple K z, ∏ i : Fin K, (((φ.1 i : ℕ) : ℝ≥0∞) ^ s)⁻¹ :=
            Finset.sum_le_sum fun w _ ↦ hcond_le w
      _ = (∑ w ∈ (Finset.univ : Finset W), modelProb d r (A w)) *
            ∑' φ : InjPrimeTuple K z, ∏ i : Fin K, (((φ.1 i : ℕ) : ℝ≥0∞) ^ s)⁻¹ :=
            (Finset.sum_mul _ _ _).symm
      _ = ∑' φ : InjPrimeTuple K z, ∏ i : Fin K, (((φ.1 i : ℕ) : ℝ≥0∞) ^ s)⁻¹ := by
            rw [hsum_A, one_mul]
  have hs_gt1 : (1 : ℝ) < (s : ℝ) := by exact_mod_cast hdr
  have hsum_real := summable_injPrimeTuple hs_gt1 K z
  have hterm_eq : ∀ φ : InjPrimeTuple K z,
      (∏ i : Fin K, (((φ.1 i : ℕ) : ℝ≥0∞) ^ s)⁻¹) =
        ENNReal.ofReal (∏ i : Fin K, ((φ.1 i : ℕ) : ℝ) ^ (-(s : ℝ))) := fun φ ↦ by
    rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hp_pos : (0 : ℝ) < ((φ.1 i : ℕ) : ℝ) := by exact_mod_cast (φ.1 i).2.pos
    rw [Real.rpow_neg hp_pos.le, Real.rpow_natCast, ENNReal.ofReal_inv_of_pos (pow_pos hp_pos s),
      ENNReal.ofReal_pow hp_pos.le, ENNReal.ofReal_natCast]
  have htsum_eq : (∑' φ : InjPrimeTuple K z, ∏ i : Fin K, (((φ.1 i : ℕ) : ℝ≥0∞) ^ s)⁻¹) =
      ENNReal.ofReal (totalAllocWeight (s : ℝ) K z) := by
    simp_rw [hterm_eq]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) hsum_real,
      tsum_injPrimeTuple_eq_totalAllocWeight hs_gt1 K z]
  rw [deepDensity_eq_modelProb hdr, measureReal_def]
  rw [htsum_eq] at hmeas_le
  have hZ_nn : 0 ≤ totalAllocWeight (s : ℝ) K z := (totalAllocWeight_pos hs_gt1 K z).le
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le
  rwa [ENNReal.toReal_ofReal hZ_nn] at htoReal

/-- Remark `\label{rem:centre-upper-variable-dimension}`:
there exists an absolute constant $A_0 > 0$ such that for all $d, r \ge 1$ with $dr > 1$,
all $1 \le q \le \infty$, and all $R \ge 0$ satisfying $K := K_{d,r,q}(R) \ge 3$ and
$(2R)^{1/r} \ge 2$, $-\log \eta_{d,r,q}(R) \ge \Phi_{dr}(K) - A_0 dr K$. -/
theorem exists_neg_log_deepDensity_ge :
    ∃ A₀ > 0, ∀ {d r : ℕ}, 1 ≤ r → 1 < d * r → ∀ {q : ℝ≥0∞}, 1 ≤ q → ∀ {R : ℝ}, 0 ≤ R →
      3 ≤ minUncoveredCount d r q R → 2 ≤ (2 * R) ^ (1 / (r : ℝ)) →
      Phi ((d * r : ℕ) : ℝ) (minUncoveredCount d r q R : ℝ) -
        A₀ * ((d * r : ℕ) : ℝ) * (minUncoveredCount d r q R : ℝ) ≤
        -Real.log (deepDensity d r q R) := by
  obtain ⟨A₀, hA₀_pos, halloc⟩ := exists_neg_log_totalAllocWeight_ge
  refine ⟨A₀, hA₀_pos, fun {d r} hr hdr {q} hq {R} hR hK hz ↦ ?_⟩
  have hle := deepDensity_le_totalAllocWeight hr hdr hq hR
  have hpos := deepDensity_pos hdr (q := q) (R := R)
  have hlog : -Real.log (totalAllocWeight ((d * r : ℕ) : ℝ) (minUncoveredCount d r q R)
      ((2 * R) ^ (1 / (r : ℝ)))) ≤ -Real.log (deepDensity d r q R) :=
    neg_le_neg (Real.log_le_log hpos hle)
  exact (halloc (d * r) (by omega) (minUncoveredCount d r q R) hK
    ((2 * R) ^ (1 / (r : ℝ))) hz).trans hlog

end ConditioningUpper

end Papers.arxiv_2609_25457
