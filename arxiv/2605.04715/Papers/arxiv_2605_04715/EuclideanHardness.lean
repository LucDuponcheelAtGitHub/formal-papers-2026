module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael T. M. Emmerich, Ksenia
   Pereverdieva, André Deutz, "On the Complexity of Minimum Riesz s-Energy Subset Selection in
   Euclidean and Ultrametric Spaces", arXiv:2605.04715, https://arxiv.org/abs/2605.04715.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2605_04715.Defs
public import Papers.arxiv_2605_04715.GeometricIndependentSet
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Euclidean Hardness in the Plane When `s` Is Part of the Input (Section 4)

Formalizes Section 4 of Emmerich, Pereverdieva, and Deutz, *On the Complexity of Minimum Riesz
s-Energy Subset Selection in Euclidean and Ultrametric Spaces* (`arXiv:2605.04715`):

* **Definition 4 (Geometric Independent Set)**
  (`Emmerich2026RieszEuclideanAndUltrametric.tex:314-316`): `IsDeltaIndependent`,
  `HasGeometricIndependentSet`, and exact equivalence with the binary-encoded NP-complete
  language `GeometricIndependentSet`.
* **Admissible/forbidden distance extrema `D_min(X)` and `δ_max(X)` and Lemma 2**
  (`Emmerich2026RieszEuclideanAndUltrametric.tex:319-410`):
  `dmin_dmax_monotone`.
* **Lemma 3 (`\label{lem:aux-exp-choice}`, Auxiliary exponent choice)**
  (`Emmerich2026RieszEuclideanAndUltrametric.tex:412-438`): `aux_exponent_choice` and
  `aux_exponent_choice_mono`.
* **Theorem 2** (`Emmerich2026RieszEuclideanAndUltrametric.tex:442-496`):
  both the exact real-plane reduction `gis_to_planar_rssp_exact` using
  `s := 1 + ⌈log (k.choose 2) / log (D_min / δ_max)⌉₊` and `T := (k.choose 2) * D_min ^ (-s)`
  and the native multi-tape Turing-machine NP-hardness theorem `planarRSSPDecision_npHard`
  (`Cslib.Complexity.NPHard`) under exact binary encodings, together with the fixed-dimension
  `d ≥ 2` corollary `euclideanRSSPDecision_npHard`
  (`Emmerich2026RieszEuclideanAndUltrametric.tex:507-512`).
* **Section 4 fixed-`s` obstruction remarks**:
  scaling homogeneity and the `(λ, 2 λ)` separation obstruction
  (`Emmerich2026RieszEuclideanAndUltrametric.tex:536-556`) and Remark 6
  (`\label{rem:broadcast-obstruction}`, broadcast-amplification unary factorization,
  `Emmerich2026RieszEuclideanAndUltrametric.tex:558-580`).
-/

public section

open PaperLib Cslib.Complexity Turing.MultiTapeTM

namespace Papers.arxiv_2605_04715

/-! ### Definition 4 and Lemma 2 -/

/-- A subset `S ⊆ ℝ²` is `δ`-independent if `‖x - y‖ ≥ δ` for all distinct `x, y ∈ S`
(**Definition 4**, `Emmerich2026RieszEuclideanAndUltrametric.tex:314-316`). -/
def IsDeltaIndependent (δ : ℝ) (S : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ dist x y

/-- **Definition 4 (Geometric Independent Set)**
(`Emmerich2026RieszEuclideanAndUltrametric.tex:314-316`): given a finite point set `P ⊂ ℝ²`,
threshold `δ > 0`, and integer `k`, decide whether there exists `S ⊆ P` with `|S| = k` and
`‖x - y‖ ≥ δ` for all distinct `x, y ∈ S`. -/
def HasGeometricIndependentSet (P : Finset (EuclideanSpace ℝ (Fin 2))) (δ : ℝ) (k : ℕ) : Prop :=
  ∃ S : Finset (EuclideanSpace ℝ (Fin 2)), S ⊆ P ∧ S.card = k ∧ IsDeltaIndependent δ S

/-- Isometric inclusion of rational planar coordinates `ℚ × ℚ` into `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def ratPoint2Emb : RatPoint2 ↪ EuclideanSpace ℝ (Fin 2) where
  toFun p := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(p.1 : ℝ), (p.2 : ℝ)]
  inj' p q h := by
    have hfun : ![(p.1 : ℝ), (p.2 : ℝ)] = ![(q.1 : ℝ), (q.2 : ℝ)] :=
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm.injective h
    have h0 : (p.1 : ℝ) = (q.1 : ℝ) := congrFun hfun 0
    have h1 : (p.2 : ℝ) = (q.2 : ℝ) := congrFun hfun 1
    exact Prod.ext (by exact_mod_cast h0) (by exact_mod_cast h1)

/-- Exact Euclidean distance formula for embedded rational points:
`dist (ratPoint2Emb p) (ratPoint2Emb q) = √(ratDistSq2 p q)`. -/
theorem dist_ratPoint2Emb (p q : RatPoint2) :
    dist (ratPoint2Emb p) (ratPoint2Emb q) = Real.sqrt (ratDistSq2 p q : ℝ) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  congr 1
  simp only [ratPoint2Emb, Function.Embedding.coeFn_mk, WithLp.equiv_symm_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs, ratDistSq2_eq]
  push_cast
  ring

/-- `ratDistSq2 p q` is positive whenever `p ≠ q`. -/
theorem ratDistSq2_pos_of_ne {p q : RatPoint2} (h : p ≠ q) : 0 < ratDistSq2 p q := by
  have hd : 0 < dist (ratPoint2Emb p) (ratPoint2Emb q) := dist_pos.mpr (ratPoint2Emb.injective.ne h)
  rw [dist_ratPoint2Emb] at hd
  have hr : (0 : ℝ) < (ratDistSq2 p q : ℝ) := Real.sqrt_pos.mp hd
  exact_mod_cast hr

/-- Exact equivalence between the encoded language `GeometricIndependentSet` and Definition 4 on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem mem_geometricIndependentSet_iff_euclidean (x : GeometricIndependentSetInstance) :
    x ∈ GeometricIndependentSet ↔
      0 < x.delta ∧
        HasGeometricIndependentSet (x.points.toFinset.map ratPoint2Emb) (x.delta : ℝ) x.k := by
  refine and_congr_right fun hδ ↦ ?_
  have hδ_r : (0 : ℝ) < (x.delta : ℝ) := by exact_mod_cast hδ
  have hdist_iff : ∀ p q : RatPoint2,
      x.delta ^ 2 ≤ ratDistSq2 p q ↔ (x.delta : ℝ) ≤ dist (ratPoint2Emb p) (ratPoint2Emb q) := by
    intro p q
    rw [dist_ratPoint2Emb, Real.le_sqrt hδ_r.le (by simp only [ratDistSq2_eq]; positivity)]
    exact_mod_cast Iff.rfl
  constructor
  · rintro ⟨S, hSp, hSc, hpw⟩
    refine ⟨S.map ratPoint2Emb, fun u hu ↦ ?_, by rw [Finset.card_map, hSc],
      fun u hu v hv huv ↦ ?_⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hu
      exact Finset.mem_map_of_mem ratPoint2Emb (List.mem_toFinset.mpr (hSp p hp))
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hv
      exact (hdist_iff p q).mp (hpw hp hq fun h ↦ huv (by rw [h]))
  · rintro ⟨T, hTP, hTc, hind⟩
    have hpre : ∀ u ∈ T, ∃ p ∈ x.points, ratPoint2Emb p = u := fun u hu ↦ by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp (hTP hu)
      exact ⟨p, List.mem_toFinset.mp hp, rfl⟩
    classical
    set S : Finset RatPoint2 := {p ∈ x.points.toFinset | ratPoint2Emb p ∈ T}
    have hmap : S.map ratPoint2Emb = T := by
      ext u
      simp only [S, Finset.mem_map, Finset.mem_filter, List.mem_toFinset]
      exact ⟨fun ⟨p, ⟨_, hpT⟩, heq⟩ ↦ heq ▸ hpT, fun hu ↦
        let ⟨p, hpx, heq⟩ := hpre u hu
        ⟨p, ⟨hpx, heq ▸ hu⟩, heq⟩⟩
    refine ⟨S, fun p hp ↦ List.mem_toFinset.mp (Finset.mem_filter.mp hp).1,
      by rw [← Finset.card_map ratPoint2Emb, hmap, hTc], fun p hp q hq hpq ↦ ?_⟩
    exact (hdist_iff p q).mpr
      (hind _ (Finset.mem_filter.mp hp).2 _ (Finset.mem_filter.mp hq).2
        (ratPoint2Emb.injective.ne hpq))

/-- Admissible off-diagonal pairs `(X × X)_{≥ δ} = {(x, y) ∈ X × X | x ≠ y ∧ ‖x - y‖ ≥ δ}`
(`Emmerich2026RieszEuclideanAndUltrametric.tex:320`). -/
noncomputable def admissiblePairs (δ : ℝ) (X : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  by classical exact {p ∈ X.offDiag | δ ≤ dist p.1 p.2}

/-- Forbidden off-diagonal pairs `(X × X)_{< δ} = {(x, y) ∈ X × X | x ≠ y ∧ ‖x - y‖ < δ}`
(`Emmerich2026RieszEuclideanAndUltrametric.tex:323`). -/
noncomputable def forbiddenPairs (δ : ℝ) (X : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  by classical exact {p ∈ X.offDiag | dist p.1 p.2 < δ}

/-- Smallest admissible pairwise distance `D_min(X)` valued in `EReal`, equal to `⊤` (`+∞`) when
`(X × X)_{≥ δ} = ∅` (`Emmerich2026RieszEuclideanAndUltrametric.tex:327-331`). -/
noncomputable def admissibleMinDist (δ : ℝ) (X : Finset (EuclideanSpace ℝ (Fin 2))) : EReal :=
  (admissiblePairs δ X).inf fun p ↦ (dist p.1 p.2 : EReal)

/-- Largest forbidden pairwise distance `δ_max(X)` valued in `EReal`, equal to `⊥` (`-∞`) when
`(X × X)_{< δ} = ∅` (`Emmerich2026RieszEuclideanAndUltrametric.tex:335-339`). -/
noncomputable def forbiddenMaxDist (δ : ℝ) (X : Finset (EuclideanSpace ℝ (Fin 2))) : EReal :=
  (forbiddenPairs δ X).sup fun p ↦ (dist p.1 p.2 : EReal)

/-- **Lemma 2**
(`Emmerich2026RieszEuclideanAndUltrametric.tex:378-387`): for any nonempty `S ⊆ P` and real
threshold `δ`, `δ_max(S) ≤ δ_max(P) < δ ≤ D_min(P) ≤ D_min(S)`; in particular, when both
forbidden and admissible pairs occur in `P`, `0 < δ_max(P).toReal < D_min(P).toReal`. -/
theorem dmin_dmax_monotone {P S : Finset (EuclideanSpace ℝ (Fin 2))} (δ : ℝ)
    (_hSne : S.Nonempty) (hSP : S ⊆ P) :
    forbiddenMaxDist δ S ≤ forbiddenMaxDist δ P ∧
      forbiddenMaxDist δ P < (δ : EReal) ∧
      (δ : EReal) ≤ admissibleMinDist δ P ∧
      admissibleMinDist δ P ≤ admissibleMinDist δ S ∧
      ((forbiddenPairs δ P).Nonempty → (admissiblePairs δ P).Nonempty →
        0 < (forbiddenMaxDist δ P).toReal ∧
          (forbiddenMaxDist δ P).toReal < δ ∧
          δ ≤ (admissibleMinDist δ P).toReal ∧
          (forbiddenMaxDist δ P).toReal < (admissibleMinDist δ P).toReal) := by
  classical
  have hsub_forb : forbiddenPairs δ S ⊆ forbiddenPairs δ P := fun p hp ↦ by
    simp only [forbiddenPairs, Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
    exact ⟨⟨hSP hp.1.1, hSP hp.1.2.1, hp.1.2.2⟩, hp.2⟩
  have hsub_adm : admissiblePairs δ S ⊆ admissiblePairs δ P := fun p hp ↦ by
    simp only [admissiblePairs, Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
    exact ⟨⟨hSP hp.1.1, hSP hp.1.2.1, hp.1.2.2⟩, hp.2⟩
  have h1 : forbiddenMaxDist δ S ≤ forbiddenMaxDist δ P := Finset.sup_mono hsub_forb
  have h2 : forbiddenMaxDist δ P < (δ : EReal) := by
    rcases (forbiddenPairs δ P).eq_empty_or_nonempty with hemp | hne
    · simp only [forbiddenMaxDist, hemp, Finset.sup_empty]
      exact EReal.bot_lt_coe δ
    · obtain ⟨p, hp, heq⟩ :=
        Finset.exists_mem_eq_sup (forbiddenPairs δ P) hne fun q ↦ (dist q.1 q.2 : EReal)
      change (forbiddenPairs δ P).sup _ < _
      rw [heq, EReal.coe_lt_coe_iff]
      simp only [forbiddenPairs, Finset.mem_filter] at hp
      exact hp.2
  have h3 : (δ : EReal) ≤ admissibleMinDist δ P :=
    Finset.le_inf fun p hp ↦ by
      simp only [admissiblePairs, Finset.mem_filter] at hp
      exact EReal.coe_le_coe_iff.mpr hp.2
  have h4 : admissibleMinDist δ P ≤ admissibleMinDist δ S := Finset.inf_mono hsub_adm
  refine ⟨h1, h2, h3, h4, fun hforb hadm ↦ ?_⟩
  obtain ⟨pf, hpf, hpf_eq⟩ :=
    Finset.exists_mem_eq_sup (forbiddenPairs δ P) hforb fun q ↦ (dist q.1 q.2 : EReal)
  obtain ⟨pa, hpa, hpa_eq⟩ :=
    Finset.exists_mem_eq_inf (admissiblePairs δ P) hadm fun q ↦ (dist q.1 q.2 : EReal)
  have hf_eq : forbiddenMaxDist δ P = (dist pf.1 pf.2 : EReal) := hpf_eq
  have ha_eq : admissibleMinDist δ P = (dist pa.1 pa.2 : EReal) := hpa_eq
  rw [hf_eq, ha_eq, EReal.toReal_coe, EReal.toReal_coe]
  simp only [forbiddenPairs, admissiblePairs, Finset.mem_filter, Finset.mem_offDiag] at hpf hpa
  exact ⟨dist_pos.mpr hpf.1.2.2, hpf.2, hpa.2, hpf.2.trans_le hpa.2⟩

/-! ### Lemma 3: Auxiliary exponent choice -/

/-- **Lemma 3 (`\label{lem:aux-exp-choice}`, Auxiliary exponent choice)**
(`Emmerich2026RieszEuclideanAndUltrametric.tex:412-420`): for `c > 0` and `0 < a < b`,
`c * b ^ (-u) < a ^ (-u)` holds if and only if `u > log c / (log b - log a)`. -/
public theorem aux_exponent_choice {a b c u : ℝ} (hc : 0 < c) (ha : 0 < a) (hab : a < b) :
    c * b ^ (-u) < a ^ (-u) ↔ Real.log c / (Real.log b - Real.log a) < u :=
  PaperLib.Metric.mul_rpow_neg_lt_rpow_neg_iff hc ha hab

/-- **Lemma 3 persistence clause** (`Emmerich2026RieszEuclideanAndUltrametric.tex:421-425`): if
`u₀ > log c / (log b - log a)`, then `c * b ^ (-u) < a ^ (-u)` for every `u ≥ u₀`. -/
public theorem aux_exponent_choice_mono {a b c u₀ u : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hab : a < b) (hu₀ : Real.log c / (Real.log b - Real.log a) < u₀) (hu : u₀ ≤ u) :
    c * b ^ (-u) < a ^ (-u) :=
  PaperLib.Metric.mul_rpow_neg_lt_rpow_neg_of_le hc ha hab hu₀ hu

/-! ### Theorem 2: Exact geometric reduction and NP-hardness in `ℝ²` -/

/-- Core distance-gap separation lemma of **Theorem 2**
(`Emmerich2026RieszEuclideanAndUltrametric.tex:468-495`): for any finite `P ⊂ ℝ²`, threshold
`δ > 0`, cardinality `k`, exponent `s > 0`, and bounds `0 < a < δ ≤ b` such that every forbidden
pair in `P` has distance `≤ a`, every admissible pair has distance `≥ b`, and
`(k.choose 2) * b ^ (-s) < a ^ (-s)` (whenever `k ≥ 2`), setting `T := (k.choose 2) * b ^ (-s)`
separates `δ`-independent `k`-subsets (`E_s(S) ≤ T`) from non-independent `k`-subsets
(`E_s(S) > T`). -/
theorem planar_gis_separation_of_exponent {P : Finset (EuclideanSpace ℝ (Fin 2))} {δ a b s : ℝ}
    {k : ℕ} (hs : 0 < s) (hb : 0 < b)
    (hforb : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → dist x y < δ → dist x y ≤ a)
    (hadm : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → δ ≤ dist x y → b ≤ dist x y)
    (hgap : 2 ≤ k → (k.choose 2 : ℝ) * b ^ (-s) < a ^ (-s)) :
    let T : ℝ := (k.choose 2 : ℝ) * b ^ (-s)
    (∀ S : Finset (EuclideanSpace ℝ (Fin 2)), S ⊆ P → S.card = k →
      (IsDeltaIndependent δ S → rieszEnergy s S ≤ T) ∧
      (¬IsDeltaIndependent δ S → T < rieszEnergy s S)) ∧
    (HasGeometricIndependentSet P δ k ↔ RSSPDecisionIn P k s T) := by
  intro T
  have hS_sep : ∀ S : Finset (EuclideanSpace ℝ (Fin 2)), S ⊆ P → S.card = k →
      (IsDeltaIndependent δ S → rieszEnergy s S ≤ T) ∧
      (¬IsDeltaIndependent δ S → T < rieszEnergy s S) := by
    intro S hSP hSc
    constructor
    · intro hind
      dsimp only [T]
      rw [← hSc]
      exact PaperLib.Metric.rieszEnergy_le_choose_mul_rpow hs hb fun u hu v hv huv ↦
        hadm u (hSP hu) v (hSP hv) huv (hind u hu v hv huv)
    · intro hnind
      unfold IsDeltaIndependent at hnind
      push Not at hnind
      obtain ⟨u, hu, v, hv, huv, hlt⟩ := hnind
      have hk2 : 2 ≤ k := by
        rw [← hSc]
        exact Finset.one_lt_card.mpr ⟨u, hu, v, hv, huv⟩
      have hlb : a ^ (-s) ≤ rieszEnergy s S :=
        PaperLib.Metric.rpow_le_rieszEnergy_of_dist_le hs hu hv huv (dist_pos.mpr huv)
          (hforb u (hSP hu) v (hSP hv) huv hlt)
      exact (hgap hk2).trans_le hlb
  refine ⟨hS_sep, ⟨fun ⟨S, hSP, hSc, hind⟩ ↦ ⟨S, hSP, hSc, (hS_sep S hSP hSc).1 hind⟩,
    fun ⟨S, hSP, hSc, hle⟩ ↦ ⟨S, hSP, hSc, ?_⟩⟩⟩
  by_contra hnind
  exact ((hS_sep S hSP hSc).2 hnind).not_ge hle

/-- Every forbidden off-diagonal distance in `P` is at most `(forbiddenMaxDist δ P).toReal`. -/
private theorem dist_le_forbiddenMaxDist_toReal {P : Finset (EuclideanSpace ℝ (Fin 2))} {δ : ℝ}
    (hforb : (forbiddenPairs δ P).Nonempty) {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y) (hltδ : dist x y < δ) :
    dist x y ≤ (forbiddenMaxDist δ P).toReal := by
  classical
  obtain ⟨pf, _, hpf_eq⟩ :=
    Finset.exists_mem_eq_sup (forbiddenPairs δ P) hforb fun p ↦ (dist p.1 p.2 : EReal)
  have hmem : (x, y) ∈ forbiddenPairs δ P := by
    simp only [forbiddenPairs, Finset.mem_filter, Finset.mem_offDiag]
    exact ⟨⟨hx, hy, hxy⟩, hltδ⟩
  have hle : (dist x y : EReal) ≤ (dist pf.1 pf.2 : EReal) :=
    (Finset.le_sup (f := fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      (dist p.1 p.2 : EReal)) hmem).trans_eq hpf_eq
  have hfeq : forbiddenMaxDist δ P = (dist pf.1 pf.2 : EReal) := hpf_eq
  rw [hfeq, EReal.toReal_coe]
  exact EReal.coe_le_coe_iff.mp hle

/-- Every admissible off-diagonal distance in `P` is at least `(admissibleMinDist δ P).toReal`. -/
private theorem admissibleMinDist_toReal_le_dist {P : Finset (EuclideanSpace ℝ (Fin 2))} {δ : ℝ}
    (hadm : (admissiblePairs δ P).Nonempty) {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y) (hgeδ : δ ≤ dist x y) :
    (admissibleMinDist δ P).toReal ≤ dist x y := by
  classical
  obtain ⟨pa, _, hpa_eq⟩ :=
    Finset.exists_mem_eq_inf (admissiblePairs δ P) hadm fun p ↦ (dist p.1 p.2 : EReal)
  have haeq : admissibleMinDist δ P = (dist pa.1 pa.2 : EReal) := hpa_eq
  rw [haeq, EReal.toReal_coe]
  by_contra hlt
  have hltE : (dist x y : EReal) < (admissiblePairs δ P).inf fun p ↦ (dist p.1 p.2 : EReal) := by
    rw [hpa_eq, EReal.coe_lt_coe_iff]
    exact lt_of_not_ge hlt
  have hmem : (x, y) ∈ admissiblePairs δ P := by
    simp only [admissiblePairs, Finset.mem_filter, Finset.mem_offDiag]
    exact ⟨⟨hx, hy, hxy⟩, hgeδ⟩
  exact lt_irrefl _ ((Finset.lt_inf_iff (by exact EReal.coe_lt_top _)).mp hltE (x, y) hmem)

/-- **Theorem 2, exact formula reduction**
(`Emmerich2026RieszEuclideanAndUltrametric.tex:456-496`): when both forbidden and admissible
pairs occur in `P ⊂ ℝ²`, choosing the positive integer exponent
`s := 1 + ⌈log (k.choose 2) / log (D_min / δ_max)⌉₊` and threshold
`T := (k.choose 2) * D_min ^ (-s)` makes `(P, δ, k)` a YES-instance of Geometric Independent Set
if and only if `(P, k, s, T)` is a YES-instance of `RSSP-Decision`. -/
theorem gis_to_planar_rssp_exact {P : Finset (EuclideanSpace ℝ (Fin 2))} (δ : ℝ) (k : ℕ)
    (hforb : (forbiddenPairs δ P).Nonempty) (hadm : (admissiblePairs δ P).Nonempty) :
    let Dmin : ℝ := (admissibleMinDist δ P).toReal
    let dmax : ℝ := (forbiddenMaxDist δ P).toReal
    let s : ℕ := 1 + ⌈Real.log (k.choose 2 : ℝ) / Real.log (Dmin / dmax)⌉₊
    let T : ℝ := (k.choose 2 : ℝ) * Dmin ^ (-(s : ℝ))
    0 < s ∧
      (∀ S : Finset (EuclideanSpace ℝ (Fin 2)), S ⊆ P → S.card = k →
        (IsDeltaIndependent δ S → rieszEnergy (s : ℝ) S ≤ T) ∧
        (¬IsDeltaIndependent δ S → T < rieszEnergy (s : ℝ) S)) ∧
      (HasGeometricIndependentSet P δ k ↔ RSSPDecisionIn P k (s : ℝ) T) := by
  intro Dmin dmax s T
  have hPne : P.Nonempty := by
    obtain ⟨p, hp⟩ := hforb
    simp only [forbiddenPairs, Finset.mem_filter, Finset.mem_offDiag] at hp
    exact ⟨p.1, hp.1.1⟩
  obtain ⟨_, _, _, _, hbounds⟩ := dmin_dmax_monotone δ hPne (Finset.Subset.refl P)
  obtain ⟨hdmax_pos, _, _, hlt⟩ := hbounds hforb hadm
  have hDmin_pos : 0 < Dmin := hdmax_pos.trans hlt
  have hs_pos : 0 < s := by dsimp only [s]; omega
  refine ⟨hs_pos, planar_gis_separation_of_exponent (a := dmax) (Nat.cast_pos.mpr hs_pos) hDmin_pos
    (fun _ hx _ hy hxy hltδ ↦ dist_le_forbiddenMaxDist_toReal hforb hx hy hxy hltδ)
    (fun _ hx _ hy hxy hgeδ ↦ admissibleMinDist_toReal_le_dist hadm hx hy hxy hgeδ)
    (fun hk2 ↦ ?_)⟩
  · have hc_pos : (0 : ℝ) < (k.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk2)
    rw [aux_exponent_choice hc_pos hdmax_pos hlt, ← Real.log_div hDmin_pos.ne' hdmax_pos.ne']
    have hceil : Real.log (k.choose 2 : ℝ) / Real.log (Dmin / dmax) ≤
        (⌈Real.log (k.choose 2 : ℝ) / Real.log (Dmin / dmax)⌉₊ : ℝ) := Nat.le_ceil _
    dsimp only [s]
    push_cast
    linarith

/-- Binary-encoded instance of Euclidean-plane **RSSP-Decision** when the exponent `s` is part of
the input (**Remark 2**, `Emmerich2026RieszEuclideanAndUltrametric.tex:442-448`): rational planar
points `P ⊂ ℚ² ⊂ ℝ²`, target cardinality `k`, positive integer exponent `s` encoded in binary,
and exact threshold expression `T = threshCoeff * (√threshDistSq) ^ (-s)`. -/
@[ext]
structure PlanarRSSPInstance where
  /-- Rational planar candidate points encoded in binary. -/
  points : List RatPoint2
  /-- Target subset cardinality `k` encoded in binary. -/
  k : ℕ
  /-- Positive integer Riesz exponent `s` encoded in binary (part of the input). -/
  s : ℕ
  /-- Rational coefficient of the threshold `T = threshCoeff * (√threshDistSq) ^ (-s)`. -/
  threshCoeff : ℚ
  /-- Positive rational squared distance in `T = threshCoeff * (√threshDistSq) ^ (-s)`. -/
  threshDistSq : ℚ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `PlanarRSSPInstance`. -/
enc_structure encPlanarRSSPInstance : PlanarRSSPInstance where
  points : (encList encRatPoint2),
  k : encNat,
  s : encNat,
  threshCoeff : encRat,
  threshDistSq : encRat

attribute [local fun_prop] encPlanarRSSPInstance_points_polyTime
  encPlanarRSSPInstance_k_polyTime
  encPlanarRSSPInstance_s_polyTime
  encPlanarRSSPInstance_threshCoeff_polyTime
  encPlanarRSSPInstance_threshDistSq_polyTime
  encPlanarRSSPInstance_mk_polyTime

/-- The decision language **RSSP-Decision in the Euclidean plane** with `s` part of the input
(`Emmerich2026RieszEuclideanAndUltrametric.tex:248, 442-453`), evaluated with exact Euclidean
distances and exact real Riesz energy on `EuclideanSpace ℝ (Fin 2)`. -/
def PlanarRSSPDecision : Set PlanarRSSPInstance :=
  {x | 0 < x.s ∧ 0 < x.threshDistSq ∧
    RSSPDecisionIn (x.points.toFinset.map ratPoint2Emb) x.k (x.s : ℝ)
      ((x.threshCoeff : ℝ) * (Real.sqrt (x.threshDistSq : ℝ)) ^ (-(x.s : ℝ)))}

/-- Deduplicated rational point list computed in polynomial time. -/
private def dedupRatPoints (pts : List RatPoint2) : List RatPoint2 :=
  selectDistinct pts (List.replicate pts.length true)

/-- List of all squared Euclidean distances between distinct points of `pts`. -/
private def offDiagDistSqs (pts : List RatPoint2) : List ℚ :=
  pts.flatMap fun p ↦ (pts.filter fun q ↦ decide (p ≠ q)).map fun q ↦ ratDistSq2 p q

/-- Minimum of a nonempty list of rationals (with fallback `0` on `[]`). -/
private def listMinRat : List ℚ → ℚ
  | [] => 0
  | d :: ds => ds.foldl (fun a b ↦ if a ≤ b then a else b) d

/-- Maximum of a nonempty list of rationals (with fallback `0` on `[]`). -/
private def listMaxRat : List ℚ → ℚ
  | [] => 0
  | d :: ds => ds.foldl (fun a b ↦ if a ≤ b then b else a) d

private theorem listMinRat_spec {l : List ℚ} (hl : l ≠ []) :
    listMinRat l ∈ l ∧ ∀ q ∈ l, listMinRat l ≤ q := by
  rcases l with _ | ⟨d, ds⟩
  · exact (hl rfl).elim
  · have haux : ∀ (acc : ℚ) (xs : List ℚ),
        let m := xs.foldl (fun a b ↦ if a ≤ b then a else b) acc
        (m = acc ∨ m ∈ xs) ∧ m ≤ acc ∧ ∀ q ∈ xs, m ≤ q := by
      intro acc xs
      induction xs generalizing acc with
      | nil => exact ⟨Or.inl rfl, le_rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩
      | cons y ys ih =>
          simp only [List.foldl_cons]
          set next := if acc ≤ y then acc else y
          obtain ⟨hmem, hle_next, hle_ys⟩ := ih next
          have hna : next ≤ acc := by dsimp only [next]; split_ifs with h <;> linarith
          have hny : next ≤ y := by dsimp only [next]; split_ifs with h <;> linarith
          refine ⟨?_, hle_next.trans hna, fun q hq ↦ ?_⟩
          · rcases hmem with heq | hin
            · rw [heq]
              dsimp only [next]
              split_ifs
              · exact Or.inl rfl
              · exact Or.inr List.mem_cons_self
            · exact Or.inr (List.mem_cons_of_mem y hin)
          · rcases List.mem_cons.mp hq with rfl | hq'
            · exact hle_next.trans hny
            · exact hle_ys q hq'
    obtain ⟨hmem, hle_d, hle_ds⟩ := haux d ds
    refine ⟨?_, fun q hq ↦ ?_⟩
    · dsimp only [listMinRat]
      rcases hmem with heq | hin
      · rw [heq]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem d hin
    · rcases List.mem_cons.mp hq with rfl | hq'
      · exact hle_d
      · exact hle_ds q hq'

private theorem listMaxRat_spec {l : List ℚ} (hl : l ≠ []) :
    listMaxRat l ∈ l ∧ ∀ q ∈ l, q ≤ listMaxRat l := by
  rcases l with _ | ⟨d, ds⟩
  · exact (hl rfl).elim
  · have haux : ∀ (acc : ℚ) (xs : List ℚ),
        let m := xs.foldl (fun a b ↦ if a ≤ b then b else a) acc
        (m = acc ∨ m ∈ xs) ∧ acc ≤ m ∧ ∀ q ∈ xs, q ≤ m := by
      intro acc xs
      induction xs generalizing acc with
      | nil => exact ⟨Or.inl rfl, le_rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩
      | cons y ys ih =>
          simp only [List.foldl_cons]
          set next := if acc ≤ y then y else acc
          obtain ⟨hmem, hle_next, hle_ys⟩ := ih next
          have hna : acc ≤ next := by dsimp only [next]; split_ifs with h <;> linarith
          have hny : y ≤ next := by dsimp only [next]; split_ifs with h <;> linarith
          refine ⟨?_, hna.trans hle_next, fun q hq ↦ ?_⟩
          · rcases hmem with heq | hin
            · rw [heq]
              dsimp only [next]
              split_ifs
              · exact Or.inr List.mem_cons_self
              · exact Or.inl rfl
            · exact Or.inr (List.mem_cons_of_mem y hin)
          · rcases List.mem_cons.mp hq with rfl | hq'
            · exact hny.trans hle_next
            · exact hle_ys q hq'
    obtain ⟨hmem, hle_d, hle_ds⟩ := haux d ds
    refine ⟨?_, fun q hq ↦ ?_⟩
    · dsimp only [listMaxRat]
      rcases hmem with heq | hin
      · rw [heq]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem d hin
    · rcases List.mem_cons.mp hq with rfl | hq'
      · exact hle_d
      · exact hle_ds q hq'

/-- Polynomial-time reduction from `GeometricIndependentSet` to `PlanarRSSPDecision`
(**Theorem 2 proof**, `Emmerich2026RieszEuclideanAndUltrametric.tex:442-496`). -/
def gisToPlanarRSSP (x : GeometricIndependentSetInstance) : PlanarRSSPInstance :=
  if x.delta ≤ 0 then ⟨[], 1, 1, 0, 1⟩
  else
    let pts := dedupRatPoints x.points
    if pts.length < x.k then ⟨[], 1, 1, 0, 1⟩
    else if x.k ≤ 1 then ⟨pts, x.k, 1, 0, 1⟩
    else
      let dSq := x.delta * x.delta
      let allD := offDiagDistSqs pts
      let adm := allD.filter fun q ↦ decide (dSq ≤ q)
      let forb := allD.filter fun q ↦ decide (q < dSq)
      let coeff : ℚ := ((x.k * (x.k - 1) / 2 : ℕ) : ℚ)
      if adm.isEmpty then ⟨pts, x.k, 1, 0, 1⟩
      else
        let bSq := listMinRat adm
        if forb.isEmpty then ⟨pts, x.k, 1, coeff, bSq⟩
        else
          let aSq := listMaxRat forb
          let sExp : ℕ := 1 + 2 * (aSq.num.natAbs * bSq.den + 1) * x.k
          ⟨pts, x.k, sExp, coeff, bSq⟩

/-- Polynomial-time computability of `dedupRatPoints`. -/
@[fun_prop]
private theorem computableInPolyTime_dedupRatPoints :
    ComputableInPolyTime dedupRatPoints (encList encRatPoint2) (encList encRatPoint2) := by
  have hrep : ComputableInPolyTime (fun n : ℕ ↦ List.replicate n true) encUnary encBits :=
    ComputableInPolyTime.of_eq fun _ ↦ rfl
  exact (computableInPolyTime_selectDistinct encRatPoint2).comp
    (ComputableInPolyTime.id'.prod (hrep.comp (ComputableInPolyTime.length_list encRatPoint2)))

section PolyTimeGISReduction

attribute [local irreducible] encRat encIntBin encNat encUnary
  encGeometricIndependentSetInstance encPlanarRSSPInstance

/-- Polynomial-time fold helper choosing an element of a rational list via a poly-time selector. -/
private theorem computableInPolyTime_foldl_choose (pick : ℚ → ℚ → Bool)
    (hpick : ComputableInPolyTime (fun p : ℚ × ℚ ↦ pick p.1 p.2) (encPair encRat encRat) encBool) :
    ComputableInPolyTime
      (fun l : List ℚ ↦ (l.drop 1).foldl (fun a b ↦ if pick a b then a else b) (l.getD 0 0))
      (encList encRat) encRat := by
  have hstep : ComputableInPolyTime
      (fun p : ℚ × ℚ ↦ if pick p.1 p.2 then p.1 else p.2) (encPair encRat encRat) encRat :=
    hpick.ite (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
  have hdrop : ComputableInPolyTime (fun l : List ℚ ↦ l.drop 1)
      (encList encRat) (encList encRat) := by fun_prop
  have hinit : ComputableInPolyTime (fun l : List ℚ ↦ l.getD 0 0) (encList encRat) encRat := by
    fun_prop
  refine (ComputableInPolyTime.foldl_spec hdrop hinit hstep
    (fun l _ st ↦ st = 0 ∨ st ∈ l)
    (fun l ↦ by
      rcases l with _ | ⟨a, as⟩
      · exact Or.inl rfl
      · exact Or.inr List.mem_cons_self)
    (fun l consumed st val hpref hinv ↦ by
      have hval : val ∈ l := by
        obtain ⟨rest, heq⟩ := hpref
        have hm : val ∈ l.drop 1 := by
          rw [← heq]
          exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self val))
        exact List.mem_of_mem_drop hm
      split_ifs
      · exact hinv
      · exact Or.inr hval)
    (size := fun l ↦ (encList encRat l).length + (encRat 0).length)
    (PolyBounded.of_forall_le ((encRat 0).length + 1) 1 fun l ↦ by
      simp only [pow_one, Nat.add_mul, one_mul]
      rw [Nat.add_comm]
      exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (Nat.le_add_right _ _))
    (fun l _ st _ hinv ↦ by
      rcases hinv with rfl | hmem
      · exact Nat.le_add_left _ _
      · exact Nat.le_add_right_of_le
          (SizedListEncoding.length_elem_le (encL := encList encRat) l st hmem))).1

/-- Polynomial-time computability of the rational-list minimum `listMinRat`. -/
@[fun_prop]
private theorem computableInPolyTime_listMinRat :
    ComputableInPolyTime listMinRat (encList encRat) encRat := by
  refine (computableInPolyTime_foldl_choose (fun a b ↦ decide (a ≤ b)) (by fun_prop)).of_enc_eq
    fun l ↦ congrArg encRat ?_
  rcases l with _ | ⟨d, ds⟩
  · rfl
  · simp only [listMinRat, List.drop_succ_cons, List.drop_zero, List.getD_cons_zero]
    congr 1
    funext a b
    by_cases h : a ≤ b <;> simp only [h, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- Polynomial-time computability of the rational-list maximum `listMaxRat`. -/
@[fun_prop]
private theorem computableInPolyTime_listMaxRat :
    ComputableInPolyTime listMaxRat (encList encRat) encRat := by
  refine (computableInPolyTime_foldl_choose (fun a b ↦ decide (b < a)) (by fun_prop)).of_enc_eq
    fun l ↦ congrArg encRat ?_
  rcases l with _ | ⟨d, ds⟩
  · rfl
  · simp only [listMaxRat, List.drop_succ_cons, List.drop_zero, List.getD_cons_zero]
    congr 1
    funext a b
    by_cases h : a ≤ b
    · have hn : ¬b < a := not_lt_of_ge h
      simp only [h, hn, decide_false, Bool.false_eq_true, ↓reduceIte]
    · have hl : b < a := lt_of_not_ge h
      simp only [h, hl, decide_true, ↓reduceIte]

/-- Polynomial-time computability of `offDiagDistSqs`. -/
@[fun_prop]
private theorem computableInPolyTime_offDiagDistSqs :
    ComputableInPolyTime offDiagDistSqs (encList encRatPoint2) (encList encRat) := by
  have hdist : ComputableInPolyTime (fun p : RatPoint2 × RatPoint2 ↦ ratDistSq2 p.1 p.2)
      (encPair encRatPoint2 encRatPoint2) encRat := by
    have h : ComputableInPolyTime
        (fun p : RatPoint2 × RatPoint2 ↦
          (p.1.1 - p.2.1) * (p.1.1 - p.2.1) + (p.1.2 - p.2.2) * (p.1.2 - p.2.2))
        (encPair encRatPoint2 encRatPoint2) encRat := by fun_prop
    exact h.of_enc_eq fun _ ↦ congrArg encRat (by simp only [ratDistSq2_eq]; ring)
  have hne : ComputableInPolyTime (fun p : RatPoint2 × RatPoint2 ↦ decide (p.1 ≠ p.2))
      (encPair encRatPoint2 encRatPoint2) encBool := by
    have h : ComputableInPolyTime
        (fun p : RatPoint2 × RatPoint2 ↦ !(decide (p.1.1 = p.2.1) && decide (p.1.2 = p.2.2)))
        (encPair encRatPoint2 encRatPoint2) encBool := by fun_prop
    exact h.of_enc_eq fun ⟨a, b⟩ ↦ congrArg encBool (by
      by_cases hab : a = b
      · subst hab
        simp only [ne_eq, not_true_eq_false, decide_false, decide_true, Bool.and_self,
          Bool.not_true]
      · rw [decide_eq_true hab]
        by_cases h1 : a.1 = b.1
        · have h2 : a.2 ≠ b.2 := fun h2 ↦ hab (Prod.ext h1 h2)
          simp only [h1, decide_true, decide_eq_false h2, Bool.and_false, Bool.not_false]
        · simp only [decide_eq_false h1, Bool.false_and, Bool.not_false])
  have hflt : ComputableInPolyTime
      (fun lp : List RatPoint2 × RatPoint2 ↦ lp.1.filter fun q ↦ decide (lp.2 ≠ q))
      (encPair (encList encRatPoint2) encRatPoint2) (encList encRatPoint2) :=
    ComputableInPolyTime.filterWithInput (ComputableInPolyTime.fst _ _)
      (hne.comp ((ComputableInPolyTime.fst _ _).snd'.prod (ComputableInPolyTime.snd _ _)))
  have hrow : ComputableInPolyTime
      (fun lp : List RatPoint2 × RatPoint2 ↦
        (lp.1.filter fun q ↦ decide (lp.2 ≠ q)).map fun q ↦ ratDistSq2 lp.2 q)
      (encPair (encList encRatPoint2) encRatPoint2) (encList encRat) :=
    ComputableInPolyTime.mapWithInput hflt
      (hdist.comp ((ComputableInPolyTime.fst _ _).snd'.prod (ComputableInPolyTime.snd _ _)))
  exact ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.id' hrow

/-- Polynomial-time computability of the exponent formula
`1 + 2 * (aSq.num.natAbs * bSq.den + 1) * k`. -/
private theorem computableInPolyTime_sepExp :
    ComputableInPolyTime
      (fun t : (ℚ × ℚ) × ℕ ↦ 1 + 2 * (t.1.1.num.natAbs * t.1.2.den + 1) * t.2)
      (encPair (encPair encRat encRat) encNat) encNat := by fun_prop

/-- Helper assembling a `PlanarRSSPInstance` in polynomial time. -/
private theorem mkPlanar_poly {α : Type} {enc : α ↪ List Bool}
    {pts : α → List RatPoint2} {k s : α → ℕ} {c b : α → ℚ}
    (h1 : ComputableInPolyTime pts enc (encList encRatPoint2))
    (h2 : ComputableInPolyTime k enc encNat) (h3 : ComputableInPolyTime s enc encNat)
    (h4 : ComputableInPolyTime c enc encRat) (h5 : ComputableInPolyTime b enc encRat) :
    ComputableInPolyTime (fun x ↦ PlanarRSSPInstance.mk (pts x) (k x) (s x) (c x) (b x))
      enc encPlanarRSSPInstance :=
  encPlanarRSSPInstance_mk_polyTime h1 h2 h3 h4 h5

/-- `gisToPlanarRSSP` runs in polynomial time on a multi-tape Turing machine under exact binary
encodings (**Remark 2 and Theorem 2**, `Emmerich2026RieszEuclideanAndUltrametric.tex:442-468`). -/
@[fun_prop]
theorem computableInPolyTime_gisToPlanarRSSP :
    ComputableInPolyTime gisToPlanarRSSP encGeometricIndependentSetInstance
      encPlanarRSSPInstance := by
  have hpts : ComputableInPolyTime (fun x : GeometricIndependentSetInstance ↦
      dedupRatPoints x.points) encGeometricIndependentSetInstance (encList encRatPoint2) :=
    computableInPolyTime_dedupRatPoints.comp
      (encGeometricIndependentSetInstance_points_polyTime ComputableInPolyTime.id')
  have hk : ComputableInPolyTime GeometricIndependentSetInstance.k
      encGeometricIndependentSetInstance encNat :=
    encGeometricIndependentSetInstance_k_polyTime ComputableInPolyTime.id'
  have hδ : ComputableInPolyTime GeometricIndependentSetInstance.delta
      encGeometricIndependentSetInstance encRat :=
    encGeometricIndependentSetInstance_delta_polyTime ComputableInPolyTime.id'
  have hdSq : ComputableInPolyTime (fun x : GeometricIndependentSetInstance ↦ x.delta * x.delta)
      encGeometricIndependentSetInstance encRat := by fun_prop
  have hallD : ComputableInPolyTime (fun x : GeometricIndependentSetInstance ↦
      offDiagDistSqs (dedupRatPoints x.points))
      encGeometricIndependentSetInstance (encList encRat) :=
    computableInPolyTime_offDiagDistSqs.comp hpts
  have hadm : ComputableInPolyTime (fun x : GeometricIndependentSetInstance ↦
      (offDiagDistSqs (dedupRatPoints x.points)).filter fun q ↦ decide (x.delta * x.delta ≤ q))
      encGeometricIndependentSetInstance (encList encRat) :=
    ComputableInPolyTime.filterWithInput hallD (by fun_prop)
  have hforb : ComputableInPolyTime (fun x : GeometricIndependentSetInstance ↦
      (offDiagDistSqs (dedupRatPoints x.points)).filter fun q ↦ decide (q < x.delta * x.delta))
      encGeometricIndependentSetInstance (encList encRat) :=
    ComputableInPolyTime.filterWithInput hallD (by fun_prop)
  have hbSq := computableInPolyTime_listMinRat.comp hadm
  have haSq := computableInPolyTime_listMaxRat.comp hforb
  have hlen_bin : ComputableInPolyTime (fun x : GeometricIndependentSetInstance ↦
      (dedupRatPoints x.points).length) encGeometricIndependentSetInstance encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encRatPoint2).comp hpts)
  have hsExp := computableInPolyTime_sepExp.comp ((haSq.prod hbSq).prod hk)
  have hcoeff : ComputableInPolyTime (fun x : GeometricIndependentSetInstance ↦
      ((x.k * (x.k - 1) / 2 : ℕ) : ℚ)) encGeometricIndependentSetInstance encRat := by fun_prop
  have hempty : ComputableInPolyTime (fun l : List ℚ ↦ l.isEmpty) (encList encRat) encBool :=
    ((ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.length_list encRat)).decide_eq'
      (ComputableInPolyTime.const 0)).of_enc_eq fun l ↦ congrArg encBool (by cases l <;> rfl)
  have hno : ComputableInPolyTime (fun _ : GeometricIndependentSetInstance ↦
      (⟨[], 1, 1, 0, 1⟩ : PlanarRSSPInstance))
      encGeometricIndependentSetInstance encPlanarRSSPInstance := ComputableInPolyTime.const _
  have htriv := mkPlanar_poly hpts hk (ComputableInPolyTime.const 1)
    (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 1)
  have hnoforb := mkPlanar_poly hpts hk (ComputableInPolyTime.const 1) hcoeff hbSq
  have hmain := mkPlanar_poly hpts hk hsExp hcoeff hbSq
  have hc1 : ComputableInPolyTime (fun x : GeometricIndependentSetInstance ↦ decide (x.delta ≤ 0))
      encGeometricIndependentSetInstance encBool := by fun_prop
  have hc2 : ComputableInPolyTime (fun x : GeometricIndependentSetInstance ↦
      decide ((dedupRatPoints x.points).length < x.k))
      encGeometricIndependentSetInstance encBool := by fun_prop
  have hc3 : ComputableInPolyTime (fun x : GeometricIndependentSetInstance ↦ decide (x.k ≤ 1))
      encGeometricIndependentSetInstance encBool := by fun_prop
  exact (hc1.ite hno (hc2.ite hno (hc3.ite htriv ((hempty.comp hadm).ite htriv
    ((hempty.comp hforb).ite hnoforb hmain))))).of_enc_eq fun x ↦
    congrArg encPlanarRSSPInstance (by
      simp only [gisToPlanarRSSP, Function.comp_apply]
      by_cases h1 : x.delta ≤ 0
      · simp only [h1, decide_true, ↓reduceIte]
      · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (dedupRatPoints x.points).length < x.k
        · simp only [h2, decide_true, ↓reduceIte]
        · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases h3 : x.k ≤ 1
          · simp only [h3, decide_true, ↓reduceIte]
          · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte])

end PolyTimeGISReduction

/-- Exact rational-separation exponent bound powering polynomial bit-length of `s` in Theorem 2:
for rationals `0 < aSq < bSq` and integer `k ≥ 2`, `s := 1 + 2 * (aSq.num.natAbs * bSq.den + 1) * k`
satisfies `log (k.choose 2) / (log √bSq - log √aSq) < s`. -/
private theorem log_choose_div_log_sqrt_lt_sep {aSq bSq : ℚ} (ha : 0 < aSq) (hab : aSq < bSq)
    {k : ℕ} (hk : 2 ≤ k) :
    Real.log (k.choose 2 : ℝ) /
        (Real.log (Real.sqrt (bSq : ℝ)) - Real.log (Real.sqrt (aSq : ℝ))) <
      ((1 + 2 * (aSq.num.natAbs * bSq.den + 1) * k : ℕ) : ℝ) := by
  have ha_r : (0 : ℝ) < (aSq : ℝ) := by exact_mod_cast ha
  have hb_r : (0 : ℝ) < (bSq : ℝ) := ha_r.trans (by exact_mod_cast hab)
  have hnum_pos : 0 < aSq.num := Rat.num_pos.mpr ha
  have hbnum_pos : 0 < bSq.num := Rat.num_pos.mpr (ha.trans hab)
  have hcross : aSq.num * (bSq.den : ℤ) + 1 ≤ bSq.num * (aSq.den : ℤ) := by
    have hlt := (Rat.lt_iff aSq bSq).mp hab
    omega
  set M : ℕ := aSq.num.natAbs * bSq.den
  have hM_cast : (M : ℤ) = aSq.num * (bSq.den : ℤ) := by
    have hna : (aSq.num.natAbs : ℤ) = aSq.num := Int.natAbs_of_nonneg hnum_pos.le
    rw [show (M : ℤ) = (aSq.num.natAbs : ℤ) * (bSq.den : ℤ) from Int.natCast_mul _ _, hna]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have : (0 : ℤ) < (M : ℤ) := hM_cast ▸ mul_pos hnum_pos (Nat.cast_pos.mpr bSq.pos)
    exact_mod_cast this
  have hratio : ((M : ℝ) + 1) / (M : ℝ) ≤ (bSq : ℝ) / (aSq : ℝ) := by
    have hq : ((M : ℚ) + 1) / (M : ℚ) ≤ bSq / aSq := by
      have ha_eq : aSq = (aSq.num : ℚ) / (aSq.den : ℚ) := (Rat.num_div_den aSq).symm
      have hb_eq : bSq = (bSq.num : ℚ) / (bSq.den : ℚ) := (Rat.num_div_den bSq).symm
      have hM_q : (M : ℚ) = (aSq.num : ℚ) * (bSq.den : ℚ) := by exact_mod_cast hM_cast
      have hcr_q : (M : ℚ) + 1 ≤ (bSq.num : ℚ) * (aSq.den : ℚ) := by
        rw [hM_q]
        exact_mod_cast hcross
      have hdiv_eq : bSq / aSq = ((bSq.num : ℚ) * (aSq.den : ℚ)) / (M : ℚ) := by
        conv_lhs => rw [ha_eq, hb_eq]
        rw [hM_q, div_div_div_eq, mul_comm (aSq.num : ℚ) (bSq.den : ℚ)]
      rw [hdiv_eq]
      have hMq_pos : (0 : ℚ) < (M : ℚ) := by
        rw [hM_q]
        exact mul_pos (by exact_mod_cast hnum_pos) (Nat.cast_pos.mpr bSq.pos)
      exact div_le_div_of_nonneg_right hcr_q hMq_pos.le
    simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one] using
      (Rat.cast_le (K := ℝ)).mpr hq
  -- Lower bound `log (bSq / aSq) ≥ 1 / (M + 1)` using `1 - x ≤ exp (-x)` at `x = 1 / (M + 1)`.
  have hlog_lb : 1 / ((M : ℝ) + 1) ≤ Real.log ((bSq : ℝ) / (aSq : ℝ)) := by
    have h1 : (M : ℝ) / ((M : ℝ) + 1) ≤ Real.exp (-(1 / ((M : ℝ) + 1))) := by
      have h := Real.add_one_le_exp (-(1 / ((M : ℝ) + 1)))
      have heq : -(1 / ((M : ℝ) + 1)) + 1 = (M : ℝ) / ((M : ℝ) + 1) := by field_simp; ring
      rwa [heq] at h
    have h2 : Real.exp (1 / ((M : ℝ) + 1)) ≤ ((M : ℝ) + 1) / (M : ℝ) := by
      rw [Real.exp_neg] at h1
      have hinv := inv_anti₀ (div_pos hM_pos (by positivity)) h1
      rwa [inv_inv, inv_div] at hinv
    calc
      1 / ((M : ℝ) + 1) = Real.log (Real.exp (1 / ((M : ℝ) + 1))) := (Real.log_exp _).symm
      _ ≤ Real.log (((M : ℝ) + 1) / (M : ℝ)) :=
          Real.log_le_log (Real.exp_pos _) h2
      _ ≤ Real.log ((bSq : ℝ) / (aSq : ℝ)) :=
          Real.log_le_log (by positivity) hratio
  have hlog_sqrt :
      1 / (2 * ((M : ℝ) + 1)) ≤
        Real.log (Real.sqrt (bSq : ℝ)) - Real.log (Real.sqrt (aSq : ℝ)) := by
    rw [Real.log_sqrt hb_r.le, Real.log_sqrt ha_r.le, ← sub_div,
      ← Real.log_div hb_r.ne' ha_r.ne']
    have hhalf := div_le_div_of_nonneg_right hlog_lb (zero_le_two : (0 : ℝ) ≤ 2)
    rwa [div_div, mul_comm ((M : ℝ) + 1) 2] at hhalf
  -- Upper bound `log (k.choose 2) ≤ k` since `k.choose 2 ≤ 2 ^ k ≤ exp k`.
  have hlog_choose : Real.log (k.choose 2 : ℝ) ≤ (k : ℝ) := by
    have hc_pos : (0 : ℝ) < (k.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
    have hle_pow : (k.choose 2 : ℝ) ≤ Real.exp (k : ℝ) := by
      have hck : k.choose 2 ≤ 2 ^ k := by
        rw [← Nat.sum_range_choose k]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      have h2e : (2 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
        rw [show (k : ℝ) = (k : ℝ) * 1 from (mul_one _).symm, Real.exp_nat_mul]
        exact pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp (1 : ℝ)]) k
      exact ((by exact_mod_cast hck : (k.choose 2 : ℝ) ≤ (2 : ℝ) ^ k)).trans h2e
    exact (Real.log_le_log hc_pos hle_pow).trans_eq (Real.log_exp (k : ℝ))
  have hlog_nn : 0 ≤ Real.log (k.choose 2 : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.choose_pos hk)
  have hden_pos : 0 < 1 / (2 * ((M : ℝ) + 1)) := by positivity
  calc
    Real.log (k.choose 2 : ℝ) /
        (Real.log (Real.sqrt (bSq : ℝ)) - Real.log (Real.sqrt (aSq : ℝ)))
        ≤ Real.log (k.choose 2 : ℝ) / (1 / (2 * ((M : ℝ) + 1))) :=
          div_le_div_of_nonneg_left hlog_nn hden_pos hlog_sqrt
    _ = 2 * ((M : ℝ) + 1) * Real.log (k.choose 2 : ℝ) := by field_simp
    _ ≤ 2 * ((M : ℝ) + 1) * (k : ℝ) := mul_le_mul_of_nonneg_left hlog_choose (by positivity)
    _ < ((1 + 2 * (M + 1) * k : ℕ) : ℝ) := by push_cast; linarith

/-- Exact correctness of `gisToPlanarRSSP`: a Geometric Independent Set instance is a YES-instance
if and only if the constructed planar `RSSP-Decision` instance is a YES-instance. -/
theorem gisToPlanarRSSP_mem_iff (x : GeometricIndependentSetInstance) :
    gisToPlanarRSSP x ∈ PlanarRSSPDecision ↔ x ∈ GeometricIndependentSet := by
  have hno_inst : (⟨[], 1, 1, 0, 1⟩ : PlanarRSSPInstance) ∉ PlanarRSSPDecision := by
    rintro ⟨_, _, S, hS, hSc, _⟩
    simp only [List.toFinset_nil, Finset.map_empty, Finset.subset_empty] at hS
    subst hS
    exact Nat.zero_ne_one hSc
  by_cases hδ_le : x.delta ≤ 0
  · simp only [gisToPlanarRSSP, hδ_le, ↓reduceIte]
    exact ⟨fun h ↦ (hno_inst h).elim, fun h ↦ (not_lt_of_ge hδ_le h.1).elim⟩
  have hδ : 0 < x.delta := lt_of_not_ge hδ_le
  have hδ_r : (0 : ℝ) < (x.delta : ℝ) := by exact_mod_cast hδ
  set pts := dedupRatPoints x.points
  have hpts_nd : pts.Nodup := nodup_selectDistinct _ _
  have hpts_tf : pts.toFinset = x.points.toFinset := by
    ext p
    simp only [pts, dedupRatPoints, List.mem_toFinset, mem_selectDistinct_replicate]
  set P : Finset (EuclideanSpace ℝ (Fin 2)) := pts.toFinset.map ratPoint2Emb
  have hP_card : P.card = pts.length := by
    rw [Finset.card_map, List.toFinset_card_of_nodup hpts_nd]
  rw [mem_geometricIndependentSet_iff_euclidean, and_iff_right hδ, ← hpts_tf]
  have hgis_eq : gisToPlanarRSSP x =
      if pts.length < x.k then ⟨[], 1, 1, 0, 1⟩
      else if x.k ≤ 1 then ⟨pts, x.k, 1, 0, 1⟩
      else
        let dSq := x.delta * x.delta
        let allD := offDiagDistSqs pts
        let adm := allD.filter fun q ↦ decide (dSq ≤ q)
        let forb := allD.filter fun q ↦ decide (q < dSq)
        let coeff : ℚ := ((x.k * (x.k - 1) / 2 : ℕ) : ℚ)
        if adm.isEmpty then ⟨pts, x.k, 1, 0, 1⟩
        else
          let bSq := listMinRat adm
          if forb.isEmpty then ⟨pts, x.k, 1, coeff, bSq⟩
          else
            let aSq := listMaxRat forb
            let sExp : ℕ := 1 + 2 * (aSq.num.natAbs * bSq.den + 1) * x.k
            ⟨pts, x.k, sExp, coeff, bSq⟩ := by
    simp only [gisToPlanarRSSP, hδ_le, ↓reduceIte, pts]
  rw [hgis_eq]
  by_cases hlen : pts.length < x.k
  · simp only [hlen, ↓reduceIte]
    refine ⟨fun h ↦ (hno_inst h).elim, fun ⟨S, hSP, hSc, _⟩ ↦ ?_⟩
    have := hSc ▸ hP_card ▸ Finset.card_le_card hSP
    omega
  have hk_le : x.k ≤ P.card := hP_card ▸ not_lt.mp hlen
  by_cases hk1 : x.k ≤ 1
  · simp only [hlen, hk1, ↓reduceIte, PlanarRSSPDecision, Set.mem_ofPred]
    obtain ⟨S, hSP, hSc⟩ := Finset.exists_subset_card_eq hk_le
    refine ⟨fun _ ↦ ⟨S, hSP, hSc, fun u hu v hv huv ↦ ?_⟩,
      fun _ ↦ ⟨Nat.one_pos, zero_lt_one, S, hSP, hSc, ?_⟩⟩
    · have : 1 < S.card := Finset.one_lt_card.mpr ⟨u, hu, v, hv, huv⟩
      omega
    · exact (PaperLib.Metric.rieszEnergy_of_card_le_one ((1 : ℕ) : ℝ)
        (hSc.trans_le hk1)).trans_le (by simp only [Rat.cast_zero, zero_mul, le_refl])
  have hk2 : 2 ≤ x.k := by omega
  have hallD_mem : ∀ q : ℚ, q ∈ offDiagDistSqs pts ↔
      ∃ a ∈ pts, ∃ b ∈ pts, a ≠ b ∧ ratDistSq2 a b = q := by
    intro q
    simp only [offDiagDistSqs, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun ⟨a, ha, b, ⟨hb, hab⟩, heq⟩ ↦ ⟨a, ha, b, hb, hab, heq⟩,
      fun ⟨a, ha, b, hb, hab, heq⟩ ↦ ⟨a, ha, b, ⟨hb, hab⟩, heq⟩⟩
  set adm := (offDiagDistSqs pts).filter fun q ↦ decide (x.delta * x.delta ≤ q)
  set forb := (offDiagDistSqs pts).filter fun q ↦ decide (q < x.delta * x.delta)
  have hcoeff_cast : (((x.k * (x.k - 1) / 2 : ℕ) : ℚ) : ℝ) = (x.k.choose 2 : ℝ) := by
    rw [Nat.choose_two_right]
    norm_cast
  simp only [hlen, hk1, ↓reduceIte]
  change (if adm.isEmpty then ⟨pts, x.k, 1, 0, 1⟩
      else if forb.isEmpty then ⟨pts, x.k, 1, ((x.k * (x.k - 1) / 2 : ℕ) : ℚ), listMinRat adm⟩
      else ⟨pts, x.k, 1 + 2 * ((listMaxRat forb).num.natAbs * (listMinRat adm).den + 1) * x.k,
        ((x.k * (x.k - 1) / 2 : ℕ) : ℚ), listMinRat adm⟩) ∈ PlanarRSSPDecision ↔ _
  by_cases hadm_emp : adm.isEmpty = true
  · simp only [hadm_emp, ↓reduceIte, PlanarRSSPDecision, Set.mem_ofPred]
    have hadm_nil : adm = [] := List.isEmpty_iff.mp hadm_emp
    refine ⟨fun ⟨_, _, S, _, hSc, hle⟩ ↦ ?_, fun ⟨S, hSP, hSc, hind⟩ ↦ ?_⟩
    · simp only [Rat.cast_zero, zero_mul] at hle
      have hpos : 0 < rieszEnergy ((1 : ℕ) : ℝ) S :=
        PaperLib.Metric.rieszEnergy_pos_of_one_lt_card ((1 : ℕ) : ℝ) (show 1 < S.card by omega)
      linarith
    · obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (hSP hu)
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp (hSP hv)
      have hge := hind _ hu _ hv huv
      rw [dist_ratPoint2Emb, Real.le_sqrt hδ_r.le (by simp only [ratDistSq2_eq]; positivity)] at hge
      have hge_q : x.delta * x.delta ≤ ratDistSq2 a b := by
        rw [← sq]
        exact_mod_cast hge
      have hmem : ratDistSq2 a b ∈ adm := List.mem_filter.mpr
        ⟨(hallD_mem _).mpr ⟨a, List.mem_toFinset.mp ha, b, List.mem_toFinset.mp hb,
          fun h ↦ huv (by rw [h]), rfl⟩, decide_eq_true hge_q⟩
      exact (List.not_mem_nil (hadm_nil ▸ hmem)).elim
  have hadm_ne : adm ≠ [] := fun h ↦ hadm_emp (List.isEmpty_iff.mpr h)
  obtain ⟨hbSq_mem, hbSq_le⟩ := listMinRat_spec hadm_ne
  set bSq := listMinRat adm
  have hbSq_ge_d : x.delta * x.delta ≤ bSq :=
    of_decide_eq_true (List.mem_filter.mp hbSq_mem).2
  have hbSq_pos : 0 < bSq := (mul_pos hδ hδ).trans_le hbSq_ge_d
  have hb_pos : 0 < Real.sqrt (bSq : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hbSq_pos)
  have hadm_lb : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → (x.delta : ℝ) ≤ dist u v →
      Real.sqrt (bSq : ℝ) ≤ dist u v := by
    intro u hu v hv huv hge
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hv
    rw [dist_ratPoint2Emb] at hge ⊢
    refine Real.sqrt_le_sqrt ?_
    rw [Real.le_sqrt hδ_r.le (by simp only [ratDistSq2_eq]; positivity)] at hge
    have hge_q : x.delta * x.delta ≤ ratDistSq2 a b := by rw [← sq]; exact_mod_cast hge
    have hmem : ratDistSq2 a b ∈ adm := List.mem_filter.mpr
      ⟨(hallD_mem _).mpr ⟨a, List.mem_toFinset.mp ha, b, List.mem_toFinset.mp hb,
        fun h ↦ huv (by rw [h]), rfl⟩, decide_eq_true hge_q⟩
    exact_mod_cast hbSq_le _ hmem
  have hadm_f : adm.isEmpty = false := Bool.eq_false_iff.mpr hadm_emp
  by_cases hforb_emp : forb.isEmpty = true
  · simp only [hadm_f, hforb_emp, Bool.false_eq_true, ↓reduceIte, PlanarRSSPDecision,
      Set.mem_ofPred]
    have hforb_nil : forb = [] := List.isEmpty_iff.mp hforb_emp
    have hall_ind : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → (x.delta : ℝ) ≤ dist u v := by
      intro u hu v hv huv
      by_contra hlt
      push Not at hlt
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hv
      rw [dist_ratPoint2Emb, Real.sqrt_lt' hδ_r] at hlt
      have hlt_q : ratDistSq2 a b < x.delta * x.delta := by rw [sq] at hlt; exact_mod_cast hlt
      have hmem : ratDistSq2 a b ∈ forb := List.mem_filter.mpr
        ⟨(hallD_mem _).mpr ⟨a, List.mem_toFinset.mp ha, b, List.mem_toFinset.mp hb,
          fun h ↦ huv (by rw [h]), rfl⟩, decide_eq_true hlt_q⟩
      exact List.not_mem_nil (hforb_nil ▸ hmem)
    obtain ⟨S, hSP, hSc⟩ := Finset.exists_subset_card_eq hk_le
    have hind : IsDeltaIndependent (x.delta : ℝ) S := fun u hu v hv huv ↦
      hall_ind u (hSP hu) v (hSP hv) huv
    refine ⟨fun _ ↦ ⟨S, hSP, hSc, hind⟩, fun _ ↦ ⟨Nat.one_pos, hbSq_pos, S, hSP, hSc, ?_⟩⟩
    rw [hcoeff_cast, Nat.cast_one, ← hSc]
    exact PaperLib.Metric.rieszEnergy_le_choose_mul_rpow zero_lt_one hb_pos fun u hu v hv huv ↦
      hadm_lb u (hSP hu) v (hSP hv) huv (hind u hu v hv huv)
  · have hforb_f : forb.isEmpty = false := Bool.eq_false_iff.mpr hforb_emp
    simp only [hadm_f, hforb_f, Bool.false_eq_true, ↓reduceIte, PlanarRSSPDecision, Set.mem_ofPred]
    have hforb_ne : forb ≠ [] := fun h ↦ hforb_emp (List.isEmpty_iff.mpr h)
    obtain ⟨haSq_mem, haSq_ge⟩ := listMaxRat_spec hforb_ne
    set aSq := listMaxRat forb
    have haSq_lt_d : aSq < x.delta * x.delta :=
      of_decide_eq_true (List.mem_filter.mp haSq_mem).2
    have haSq_pos : 0 < aSq := by
      obtain ⟨a, _, b, _, hab, heq⟩ := (hallD_mem aSq).mp (List.mem_filter.mp haSq_mem).1
      exact heq ▸ ratDistSq2_pos_of_ne hab
    have haSq_lt_bSq : aSq < bSq := haSq_lt_d.trans_le hbSq_ge_d
    have ha_pos : 0 < Real.sqrt (aSq : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast haSq_pos)
    have ha_lt_b : Real.sqrt (aSq : ℝ) < Real.sqrt (bSq : ℝ) :=
      Real.sqrt_lt_sqrt (by exact_mod_cast haSq_pos.le) (by exact_mod_cast haSq_lt_bSq)
    have hforb_ub : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → dist u v < (x.delta : ℝ) →
        dist u v ≤ Real.sqrt (aSq : ℝ) := by
      intro u hu v hv huv hlt
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hv
      rw [dist_ratPoint2Emb] at hlt ⊢
      refine Real.sqrt_le_sqrt ?_
      rw [Real.sqrt_lt' hδ_r] at hlt
      have hlt_q : ratDistSq2 a b < x.delta * x.delta := by rw [sq] at hlt; exact_mod_cast hlt
      have hmem : ratDistSq2 a b ∈ forb := List.mem_filter.mpr
        ⟨(hallD_mem _).mpr ⟨a, List.mem_toFinset.mp ha, b, List.mem_toFinset.mp hb,
          fun h ↦ huv (by rw [h]), rfl⟩, decide_eq_true hlt_q⟩
      exact_mod_cast haSq_ge _ hmem
    set sExp : ℕ := 1 + 2 * (aSq.num.natAbs * bSq.den + 1) * x.k
    have hs_pos : 0 < sExp := by dsimp only [sExp]; omega
    have hiff := (planar_gis_separation_of_exponent (P := P) (δ := (x.delta : ℝ))
      (a := Real.sqrt (aSq : ℝ)) (b := Real.sqrt (bSq : ℝ)) (s := (sExp : ℝ)) (k := x.k)
      (Nat.cast_pos.mpr hs_pos) hb_pos hforb_ub hadm_lb fun _ ↦
        (aux_exponent_choice (Nat.cast_pos.mpr (Nat.choose_pos hk2)) ha_pos ha_lt_b).mpr
          (log_choose_div_log_sqrt_lt_sep haSq_pos haSq_lt_bSq hk2)).2
    change (0 < sExp ∧ 0 < bSq ∧ RSSPDecisionIn P x.k (sExp : ℝ)
      ((((x.k * (x.k - 1) / 2 : ℕ) : ℚ) : ℝ) * Real.sqrt (bSq : ℝ) ^ (-(sExp : ℝ)))) ↔ _
    rw [and_iff_right hs_pos, and_iff_right hbSq_pos, hcoeff_cast]
    exact hiff.symm

/-- Polynomial-time many-one reduction from `GeometricIndependentSet` to `PlanarRSSPDecision`. -/
theorem polyTimeReducible_GeometricIndependentSet_PlanarRSSPDecision :
    PolyTimeReducible encGeometricIndependentSetInstance encPlanarRSSPInstance
      GeometricIndependentSet PlanarRSSPDecision :=
  ⟨gisToPlanarRSSP, computableInPolyTime_gisToPlanarRSSP,
    fun x ↦ (gisToPlanarRSSP_mem_iff x).symm⟩

/-- **Theorem 2** (`Emmerich2026RieszEuclideanAndUltrametric.tex:451-453`):
`RSSP-Decision` in the Euclidean plane is NP-hard when `s` is part of the input. -/
theorem planarRSSPDecision_npHard :
    NPHard encPlanarRSSPInstance PlanarRSSPDecision :=
  geometricIndependentSet_npHard.trans
    polyTimeReducible_GeometricIndependentSet_PlanarRSSPDecision

/-! ### Remark 4 (`Emmerich2026RieszEuclideanAndUltrametric.tex:507-512`): Dimension `d ≥ 2` -/

/-- Binary-encoded instance of `d`-dimensional Euclidean `RSSP-Decision` with `s` in the input. -/
@[ext]
structure EuclideanRSSPInstance where
  /-- Rational coordinate vectors (each of length `d`). -/
  points : List (List ℚ)
  /-- Target subset cardinality `k`. -/
  k : ℕ
  /-- Positive integer exponent `s` (part of the input). -/
  s : ℕ
  /-- Rational multiplier of threshold `T = threshCoeff * (√threshDistSq) ^ (-s)`. -/
  threshCoeff : ℚ
  /-- Positive rational squared distance in `T = threshCoeff * (√threshDistSq) ^ (-s)`. -/
  threshDistSq : ℚ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `EuclideanRSSPInstance`. -/
enc_structure encEuclideanRSSPInstance : EuclideanRSSPInstance where
  points : (encList (encList encRat)),
  k : encNat,
  s : encNat,
  threshCoeff : encRat,
  threshDistSq : encRat

attribute [local fun_prop] encEuclideanRSSPInstance_points_polyTime
  encEuclideanRSSPInstance_k_polyTime
  encEuclideanRSSPInstance_s_polyTime
  encEuclideanRSSPInstance_threshCoeff_polyTime
  encEuclideanRSSPInstance_threshDistSq_polyTime
  encEuclideanRSSPInstance_mk_polyTime

/-- Realizing a length-`d` rational list as a point of `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def ratVecToEuclidean (d : ℕ) (v : List ℚ) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ ((v.getD i.1 0 : ℚ) : ℝ)

/-- Decision language **RSSP-Decision in fixed Euclidean dimension `d`** with `s` in the input
(`Emmerich2026RieszEuclideanAndUltrametric.tex:507-512`). -/
def EuclideanRSSPDecision (d : ℕ) : Set EuclideanRSSPInstance :=
  {x | (∀ v ∈ x.points, v.length = d) ∧ 0 < x.s ∧ 0 < x.threshDistSq ∧
    RSSPDecisionIn (x.points.toFinset.image (ratVecToEuclidean d)) x.k (x.s : ℝ)
      ((x.threshCoeff : ℝ) * (Real.sqrt (x.threshDistSq : ℝ)) ^ (-(x.s : ℝ)))}

/-- Isometric embedding `(x₁, x₂) ↦ (x₁, x₂, 0, …, 0)` from `ℝ²` into `ℝ^d` (`d ≥ 2`). -/
noncomputable def planeToEuclideanEmb {d : ℕ} (hd : 2 ≤ d) :
    EuclideanSpace ℝ (Fin 2) ↪ EuclideanSpace ℝ (Fin d) where
  toFun p := (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦
    if i.1 = 0 then p 0 else if i.1 = 1 then p 1 else 0
  inj' p q h := by
    have hf : (fun i : Fin d ↦ if i.1 = 0 then p 0 else if i.1 = 1 then p 1 else 0) =
        fun i : Fin d ↦ if i.1 = 0 then q 0 else if i.1 = 1 then q 1 else 0 :=
      (WithLp.equiv 2 (Fin d → ℝ)).symm.injective h
    ext j
    fin_cases j
    · change p 0 = q 0
      simpa only [↓reduceIte] using congrFun hf ⟨0, by omega⟩
    · change p 1 = q 1
      simpa only [Nat.one_ne_zero, ↓reduceIte] using congrFun hf ⟨1, by omega⟩

private theorem isometry_planeToEuclideanEmb {d : ℕ} (hd : 2 ≤ d) :
    Isometry (planeToEuclideanEmb hd) := by
  refine Isometry.of_dist_eq fun p q ↦ ?_
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hsub : ({i0, i1} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair (show i0 ≠ i1 from fun h ↦ by
      have := congrArg Fin.val h; dsimp only [i0, i1] at this; omega), Fin.sum_univ_two]
    simp only [planeToEuclideanEmb, Function.Embedding.coeFn_mk, WithLp.equiv_symm_apply,
      i0, i1, ↓reduceIte, Nat.one_ne_zero]
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    have h0 : i.1 ≠ 0 := fun h ↦ hi.1 (Fin.ext h)
    have h1 : i.1 ≠ 1 := fun h ↦ hi.2 (Fin.ext h)
    simp only [planeToEuclideanEmb, Function.Embedding.coeFn_mk, WithLp.equiv_symm_apply,
      h0, h1, ↓reduceIte, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]

/-- **Remark 4 (`Emmerich2026RieszEuclideanAndUltrametric.tex:507-512`)**: for every fixed
Euclidean dimension `d ≥ 2`, `RSSP-Decision` in `ℝ^d` is NP-hard when `s` is part of the input. -/
theorem euclideanRSSPDecision_npHard {d : ℕ} (hd : 2 ≤ d) :
    NPHard encEuclideanRSSPInstance (EuclideanRSSPDecision d) := by
  let padPt : RatPoint2 → List ℚ := fun p ↦ [p.1, p.2] ++ List.replicate (d - 2) 0
  let red : PlanarRSSPInstance → EuclideanRSSPInstance := fun x ↦
    ⟨x.points.map padPt, x.k, x.s, x.threshCoeff, x.threshDistSq⟩
  have hpad_poly : ComputableInPolyTime padPt encRatPoint2 (encList encRat) := by
    have hconst : ComputableInPolyTime (fun _ : RatPoint2 ↦ List.replicate (d - 2) (0 : ℚ))
        encRatPoint2 (encList encRat) := ComputableInPolyTime.const _
    dsimp only [padPt]
    fun_prop
  have hred_poly : ComputableInPolyTime red encPlanarRSSPInstance encEuclideanRSSPInstance := by
    dsimp only [red]
    fun_prop
  refine planarRSSPDecision_npHard.trans ⟨red, hred_poly, fun x ↦ ?_⟩
  have hcomm : ∀ p : RatPoint2,
      ratVecToEuclidean d (padPt p) = planeToEuclideanEmb hd (ratPoint2Emb p) := by
    intro p
    ext i
    simp only [ratVecToEuclidean, padPt, planeToEuclideanEmb, ratPoint2Emb,
      Function.Embedding.coeFn_mk, WithLp.equiv_symm_apply]
    rcases i with ⟨_ | _ | m, hm⟩
    · rfl
    · rfl
    · have h0 : m + 2 ≠ 0 := by omega
      have h1 : m + 2 ≠ 1 := by omega
      have hlt : m < d - 2 := by omega
      change ((List.replicate (d - 2) (0 : ℚ)).getD m 0 : ℝ) =
        if m + 2 = 0 then (p.1 : ℝ) else if m + 2 = 1 then (p.2 : ℝ) else 0
      simp only [h0, h1, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_replicate, hlt,
        Option.getD_some, Rat.cast_zero]
  have himg : (x.points.map padPt).toFinset.image (ratVecToEuclidean d) =
      (x.points.toFinset.map ratPoint2Emb).map (planeToEuclideanEmb hd) := by
    classical
    ext u
    simp only [Finset.mem_image, List.mem_toFinset, List.mem_map, Finset.mem_map]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨ratPoint2Emb p, ⟨p, hp, rfl⟩, (hcomm p).symm⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨padPt p, ⟨p, hp, rfl⟩, hcomm p⟩
  have hlen_ok : ∀ v ∈ x.points.map padPt, v.length = d := by
    intro v hv
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hv
    simp only [padPt, List.length_append, List.length_cons, List.length_nil,
      List.length_replicate]
    omega
  simp only [PlanarRSSPDecision, EuclideanRSSPDecision, red, Set.mem_ofPred, himg,
    and_iff_right hlen_ok]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  set P2 := x.points.toFinset.map ratPoint2Emb
  let emb := planeToEuclideanEmb hd
  have hiso := isometry_planeToEuclideanEmb hd
  constructor
  · rintro ⟨S, hSP, hSc, hle⟩
    refine ⟨S.map emb, Finset.map_subset_map.mpr hSP, by rw [Finset.card_map, hSc], ?_⟩
    exact (PaperLib.Metric.rieszEnergy_map_isometry (x.s : ℝ) hiso S).trans_le hle
  · rintro ⟨T, hTP, hTc, hle⟩
    classical
    set S : Finset (EuclideanSpace ℝ (Fin 2)) := {u ∈ P2 | emb u ∈ T}
    have hmap : S.map emb = T := by
      ext v
      simp only [S, Finset.mem_map, Finset.mem_filter]
      refine ⟨fun ⟨u, ⟨_, huT⟩, heq⟩ ↦ heq ▸ huT, fun hvT ↦ ?_⟩
      obtain ⟨u, huP, rfl⟩ := Finset.mem_map.mp (hTP hvT)
      exact ⟨u, ⟨huP, hvT⟩, rfl⟩
    refine ⟨S, Finset.filter_subset _ _, by rw [← Finset.card_map emb, hmap, hTc], ?_⟩
    exact (PaperLib.Metric.rieszEnergy_map_isometry (x.s : ℝ) hiso S).symm.trans_le (hmap ▸ hle)

/-! ### Section 4 fixed-`s` obstruction remarks: scaling homogeneity & broadcast factorization -/

/-- **Remark 5 (Scaling homogeneity and `(λ, 2 λ)` separation obstruction)**
(`Emmerich2026RieszEuclideanAndUltrametric.tex:536-556`): for every `s > 0`, `λ > 0`, and
finite set `S ⊆ ℝ^d`, `E_s(λ • S) = λ ^ (-s) * E_s(S)`; moreover, for every fixed `s > 0`, there
exists `k₀` such that for all `k ≥ k₀` and all `λ > 0`, `(k.choose 2) * (2 * λ) ^ (-s) ≥ λ ^ (-s)`,
so uniform `(λ, 2 λ)` scaling cannot make a single `λ`-pair dominate `k.choose 2` pairs at
distance `2 λ`. -/
theorem scaling_homogeneity_and_obstruction {d : ℕ} {s : ℝ} (_hs : 0 < s) :
    (∀ (lam : ℝ), 0 < lam → ∀ S : Finset (EuclideanSpace ℝ (Fin d)),
      ∀ [DecidableEq (EuclideanSpace ℝ (Fin d))],
        rieszEnergy s (S.image (lam • ·)) = lam ^ (-s) * rieszEnergy s S) ∧
    (∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ (lam : ℝ), 0 < lam →
      lam ^ (-s) ≤ (k.choose 2 : ℝ) * (2 * lam) ^ (-s)) := by
  refine ⟨fun lam hlam S _ ↦ PaperLib.Metric.rieszEnergy_image_smul s hlam S, ?_⟩
  set k₀ : ℕ := ⌈(2 : ℝ) ^ s⌉₊ + 2
  refine ⟨k₀, fun k hk lam hlam ↦ ?_⟩
  have h2s_le : (2 : ℝ) ^ s ≤ (k.choose 2 : ℝ) := by
    have hk_sub : ⌈(2 : ℝ) ^ s⌉₊ + 1 ≤ k - 1 := by omega
    have hch : k - 1 ≤ k.choose 2 := by
      rw [Nat.choose_two_right]
      have : 2 * (k - 1) ≤ k * (k - 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈(2 : ℝ) ^ s⌉₊ ≤ k.choose 2))
  rw [Real.mul_rpow zero_le_two hlam.le]
  have h2_inv : (2 : ℝ) ^ s * (2 : ℝ) ^ (-s) = 1 := by
    rw [← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero]
  calc
    lam ^ (-s) = ((2 : ℝ) ^ s * (2 : ℝ) ^ (-s)) * lam ^ (-s) := by rw [h2_inv, one_mul]
    _ ≤ ((k.choose 2 : ℝ) * (2 : ℝ) ^ (-s)) * lam ^ (-s) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2s_le (by positivity))
          (by positivity)
    _ = (k.choose 2 : ℝ) * ((2 : ℝ) ^ (-s) * lam ^ (-s)) := by ring

/-- **Remark 6 (`\label{rem:broadcast-obstruction}`, Broadcast amplification factorization)**
(`Emmerich2026RieszEuclideanAndUltrametric.tex:558-580`): for any fixed auxiliary point set
`Z ⊆ ℝ^d` and distinct selected representatives `xu, yv ∉ Z`, the Riesz `s`-energy of
`Z ∪ {xu, yv}` splits into two unary terms plus the single direct pair term `‖xu - yv‖ ^ (-s)`
and the constant `E_s(Z)`. -/
theorem broadcast_amplification_factorization {d : ℕ}
    [DecidableEq (EuclideanSpace ℝ (Fin d))] (s : ℝ)
    (Z : Finset (EuclideanSpace ℝ (Fin d))) {xu yv : EuclideanSpace ℝ (Fin d)}
    (hxu : xu ∉ Z) (hyv : yv ∉ Z) (hne : xu ≠ yv) :
    rieszEnergy s (insert xu (insert yv Z)) =
      (∑ z ∈ Z, ‖xu - z‖ ^ (-s)) + (∑ z ∈ Z, ‖yv - z‖ ^ (-s)) +
        ‖xu - yv‖ ^ (-s) + rieszEnergy s Z := by
  have hxu' : xu ∉ insert yv Z := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hne, hxu⟩
  calc
    rieszEnergy s (insert xu (insert yv Z))
        = rieszEnergy s (insert yv Z) + ∑ y ∈ insert yv Z, dist xu y ^ (-s) :=
          PaperLib.Metric.rieszEnergy_insert s hxu'
    _ = (rieszEnergy s Z + ∑ y ∈ Z, dist yv y ^ (-s)) +
          (dist xu yv ^ (-s) + ∑ y ∈ Z, dist xu y ^ (-s)) := by
          rw [Finset.sum_insert hyv]
          congr 1
          exact PaperLib.Metric.rieszEnergy_insert s hyv
    _ = (∑ z ∈ Z, ‖xu - z‖ ^ (-s)) + (∑ z ∈ Z, ‖yv - z‖ ^ (-s)) +
          ‖xu - yv‖ ^ (-s) + rieszEnergy s Z := by
          simp_rw [dist_eq_norm]
          ring

/-- Joint non-vacuity witness for Section 4 (`gis_to_planar_rssp_exact` and `PlanarRSSPDecision`):
on the 4-point rational planar configuration `{(0, 0), (1, 0), (3, 0), (0, 3)}` with threshold
`δ = 2` (having both forbidden pair `((0, 0), (1, 0))` of distance `1 < 2` and admissible pairs
of minimum distance `√8 > 2`), `k = 3` is a YES-instance of both `GeometricIndependentSet` and
its reduced `PlanarRSSPDecision` instance (witnessed by `{(0, 0), (3, 0), (0, 3)}`), whereas
`k = 4` is a NO-instance of both. -/
theorem planarRSSPDecision_nonvacuity :
    let pts : List RatPoint2 := [(0, 0), (1, 0), (3, 0), (0, 3)]
    gisToPlanarRSSP ⟨pts, 2, 3⟩ ∈ PlanarRSSPDecision ∧
      gisToPlanarRSSP ⟨pts, 2, 4⟩ ∉ PlanarRSSPDecision := by
  intro pts
  rw [gisToPlanarRSSP_mem_iff, gisToPlanarRSSP_mem_iff]
  constructor
  · refine ⟨by norm_num, {(0, 0), (3, 0), (0, 3)}, by decide, by decide,
      fun p hp q hq hpq ↦ ?_⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      first | exact (hpq rfl).elim | (simp only [ratDistSq2_eq]; norm_num)
  · rintro ⟨_, S, hSp, hSc, hpw⟩
    have hsub : S ⊆ ({(0, 0), (1, 0), (3, 0), (0, 3)} : Finset RatPoint2) := fun p hp ↦ by
      simpa only [pts, Finset.mem_insert, Finset.mem_singleton, List.mem_cons,
        List.not_mem_nil, or_false] using hSp p hp
    have heq : S = {(0, 0), (1, 0), (3, 0), (0, 3)} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hSc]; decide)
    subst heq
    have hbad : (2 : ℚ) ^ 2 ≤ ratDistSq2 (0, 0) (1, 0) :=
      hpw (by decide) (by decide) (by decide)
    simp only [ratDistSq2_eq] at hbad
    norm_num at hbad

end Papers.arxiv_2605_04715
