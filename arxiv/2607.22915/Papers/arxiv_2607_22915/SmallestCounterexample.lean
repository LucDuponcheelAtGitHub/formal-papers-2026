module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Clow, "MAD Phase Transitions in
   the Oriented Chromatic Number", arXiv:2607.22915, https://arxiv.org/abs/2607.22915. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22915.Defs
public import Mathlib.Analysis.Real.Sqrt

/-!
# Smallest Counterexamples to the Universal Target Theorem

This module formalizes the minimal-counterexample setup and structural lemmas from Section 3.1 of
Alexander Clow, *MAD Phase Transitions in the Oriented Chromatic Number* (`arXiv:2607.22915`):

1. **Critical threshold and counterexamples**: `coeffD`, `IsCriticalTarget`,
   `IsCounterexample`, `IsSmallestCounterexample`, base-case non-existence for `|V| ≤ 1`, and
   existence of a smallest counterexample whenever any counterexample exists.
2. **One-step extension into `(k, t)`-comprehensive targets**: `extend_hom_of_comprehensive` and
   `extend_hom_of_comprehensive_avoid`, extending a partial homomorphism across a vertex whose in-
   and out-neighborhoods are separated in the target coloring.
3. **Minimum in-degree and out-degree of low-degree vertices (`Lemma: counter-no-oneway`)**:
   `counter_no_oneway`, proving `1 ≤ D.outDegree v` and `1 ≤ D.inDegree v` for every vertex `v` of
   total degree `≤ 3 * d - 1` in a smallest counterexample.
4. **High degree of neighbors of low-degree vertices (`Lemma: counter-low-neighbours`)**:
   `counter_low_neighbours`, proving `3 * d + 1 ≤ D.totalDegree u` for every neighbor `u`
   of a vertex `v` of total degree `≤ 3 * d - 1` in a smallest counterexample.

## Main declarations

- `coeffD`, `IsCriticalTarget`, `IsCounterexample`, `IsSmallestCounterexample`
- `exists_isSmallestCounterexample_of_isCounterexample`
- `extend_hom_of_comprehensive`, `extend_hom_of_comprehensive_avoid`
- `counter_no_oneway`
- `counter_low_neighbours`

## Source correspondence

- `paper.tex` (`arXiv:2607.22915`):
  - Section 1 (`paper.tex:45`): `coeffD`.
  - Section 3.1 (`paper.tex:323-343`): `IsCriticalTarget`, `IsCounterexample`,
    `IsSmallestCounterexample`, `not_isCounterexample_of_card_le_one`,
    `exists_isSmallestCounterexample_of_isCounterexample`.
  - `Lemma: counter-no-oneway` (`paper.tex:376-400`): `counter_no_oneway`.
  - `Lemma: counter-low-neighbours` (`paper.tex:404-449`): `counter_low_neighbours`.

## Formalization Notes

None.
-/

public section

open Finset Function

namespace Papers.arxiv_2607_22915

/-! ### 1. Critical Target Threshold and Minimal Counterexamples -/

section CounterexampleSetup

/-- Leading coefficient `6 * (1 + 9 * d^2 / 4)^(1/2) * d` in `Theorem: main` and
`Theorem: Critical Upper` (`paper.tex:45`). -/
@[expose] noncomputable def coeffD (d : ℕ) : ℝ :=
  6 * Real.sqrt (1 + 9 * (d : ℝ) ^ 2 / 4) * (d : ℝ)

/-- Definitional unfolding of `coeffD`. -/
lemma coeffD_def (d : ℕ) :
    coeffD d = 6 * Real.sqrt (1 + 9 * (d : ℝ) ^ 2 / 4) * (d : ℝ) := rfl

/-- Nonnegativity of `coeffD d`. -/
theorem coeffD_nonneg (d : ℕ) : 0 ≤ coeffD d := by
  rw [coeffD_def]
  positivity

/-- Positivity of `coeffD d` for `1 ≤ d`. -/
theorem coeffD_pos {d : ℕ} (hd : 1 ≤ d) : 0 < coeffD d := by
  rw [coeffD_def]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsqrt_pos : 0 < Real.sqrt (1 + 9 * (d : ℝ) ^ 2 / 4) := Real.sqrt_pos.mpr (by positivity)
  positivity

/-- Lower bound `9 * d ^ 2 ≤ coeffD d`. -/
theorem nine_mul_sq_le_coeffD (d : ℕ) : 9 * (d : ℝ) ^ 2 ≤ coeffD d := by
  rw [coeffD_def]
  have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have h3d_le : 3 * (d : ℝ) / 2 ≤ Real.sqrt (1 + 9 * (d : ℝ) ^ 2 / 4) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 3 * (d : ℝ) / 2)]
    apply Real.sqrt_le_sqrt
    nlinarith
  calc 9 * (d : ℝ) ^ 2 = 6 * (3 * (d : ℝ) / 2) * (d : ℝ) := by ring
    _ ≤ 6 * Real.sqrt (1 + 9 * (d : ℝ) ^ 2 / 4) * (d : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h3d_le (by norm_num)) hd_nonneg

/-- Strict lower bound `9 * d ^ 2 < coeffD d` for `1 ≤ d`. -/
theorem nine_mul_sq_lt_coeffD {d : ℕ} (hd : 1 ≤ d) : 9 * (d : ℝ) ^ 2 < coeffD d := by
  rw [coeffD_def]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h3d_lt : 3 * (d : ℝ) / 2 < Real.sqrt (1 + 9 * (d : ℝ) ^ 2 / 4) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 3 * (d : ℝ) / 2)]
    apply Real.sqrt_lt_sqrt (by positivity)
    nlinarith
  calc 9 * (d : ℝ) ^ 2 = 6 * (3 * (d : ℝ) / 2) * (d : ℝ) := by ring
    _ < 6 * Real.sqrt (1 + 9 * (d : ℝ) ^ 2 / 4) * (d : ℝ) :=
        mul_lt_mul_of_pos_right
          (mul_lt_mul_of_pos_left h3d_lt (by norm_num)) hd_pos

/-- A digraph `T` is a *`(d, n)`-critical target* if `T` is oriented and
`(3 * d - 1, coeffD d * √n)`-comprehensive. -/
@[expose] def IsCriticalTarget (d n : ℕ) {W : Type*} (T : Digraph W) : Prop :=
  T.IsOriented ∧ IsRealComprehensive T (3 * d - 1) (coeffD d * Real.sqrt n)

/-- Definitional unfolding of `IsCriticalTarget`. -/
lemma isCriticalTarget_def (d n : ℕ) {W : Type*} (T : Digraph W) :
    IsCriticalTarget d n T =
      (T.IsOriented ∧ IsRealComprehensive T (3 * d - 1) (coeffD d * Real.sqrt n)) := rfl

/-- When `2 ≤ d` and `1 ≤ n`, any `(d, n)`-critical target `T` is `(3 * d - 1, 1)`-comprehensive. -/
theorem IsCriticalTarget.isComprehensive_one {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) {W : Type*}
    {T : Digraph W} (hT : IsCriticalTarget d n T) : IsComprehensive T (3 * d - 1) 1 := by
  apply hT.2.isComprehensive_one
  have hc := coeffD_pos (by omega : 1 ≤ d)
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  positivity

/-- When `2 ≤ d` and `1 ≤ n`, any `(d, n)`-critical target `T` is `(3 * d - 1, 3 * d - 1)`-
comprehensive (since `coeffD d ≥ 9 * d ^ 2 ≥ 3 * d - 1`). -/
theorem IsCriticalTarget.isComprehensive_three_mul_sub_one {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    {W : Type*} {T : Digraph W} (hT : IsCriticalTarget d n T) :
    IsComprehensive T (3 * d - 1) (3 * d - 1) := by
  apply hT.2.isComprehensive_of_nat_le
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
  have h1 : ((3 * d - 1 : ℕ) : ℝ) ≤ 9 * (d : ℝ) ^ 2 := by
    have hsub : ((3 * d - 1 : ℕ) : ℝ) ≤ 3 * (d : ℝ) := by exact_mod_cast Nat.sub_le (3 * d) 1
    nlinarith
  have h2 : 9 * (d : ℝ) ^ 2 ≤ coeffD d := nine_mul_sq_le_coeffD d
  have hs : (1 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hn)
  have hpos : 0 ≤ coeffD d := coeffD_nonneg d
  nlinarith

/-- A finite digraph `D` on `V` is a *counterexample* at degeneracy `d` if `D` is an orientation of
some `d`-degenerate simple graph `G` on `V` and there exists a finite `(d, |V|)`-critical target `T`
on `Type` admitting no homomorphism from `D`. -/
@[expose] def IsCounterexample (d : ℕ) {V : Type*} [Fintype V] (D : Digraph V) : Prop :=
  ∃ G : SimpleGraph V, D.IsOrientationOf G ∧ G.IsSubgraphDegenerate d ∧
    ∃ (W : Type) (_ : Fintype W) (T : Digraph W),
      IsCriticalTarget d (Fintype.card V) T ∧ IsEmpty (D.Hom T)

/-- Transfer of `IsCounterexample` across a digraph isomorphism. -/
theorem Iso.isCounterexample {d : ℕ} {V V' : Type*} [Fintype V] [Fintype V'] {D : Digraph V}
    {D' : Digraph V'} (φ : D.Iso D') (hD : IsCounterexample d D) : IsCounterexample d D' := by
  obtain ⟨G, hDG, hdeg, W, instW, T, hT, hempty⟩ := hD
  let G' : SimpleGraph V' :=
    { Adj := fun x y ↦ G.Adj (φ.symm x) (φ.symm y)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun x h ↦ G.loopless.irrefl (φ.symm x) h⟩ }
  have eG : G' ≃g G :=
    { toEquiv := φ.symm.toEquiv
      map_rel_iff' := Iff.rfl }
  have hD'G' : D'.IsOrientationOf G' := by
    rw [Digraph.isOrientationOf_iff]
    refine ⟨φ.isOriented_iff.mp hDG.isOriented, ?_⟩
    ext x y
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, G', ne_eq]
    have hadj_iff : ∀ a b, D'.Adj a b ↔ D.Adj (φ.symm a) (φ.symm b) := fun a b ↦ by
      simpa using (φ.symm.map_rel_iff (a := a) (b := b)).symm
    rw [hadj_iff x y, hadj_iff y x]
    have hxy := congrFun (congrFun (SimpleGraph.ext_iff.mp hDG.toSimpleGraphInclusive_eq)
      (φ.symm x)) (φ.symm y)
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, ne_eq] at hxy
    rw [← hxy]
    simp only [EmbeddingLike.apply_eq_iff_eq]
  have hcard_eq : Fintype.card V' = Fintype.card V := Fintype.card_congr φ.toEquiv.symm
  refine ⟨G', hD'G', hdeg.of_embedding eG.toEmbedding, W, instW, T, hcard_eq ▸ hT, ⟨fun ψ ↦ ?_⟩⟩
  exact hempty.false ⟨fun v ↦ ψ (φ v), fun huv ↦ ψ.map_rel (φ.map_rel_iff.mpr huv)⟩

/-- If `D` admits no homomorphism to some finite `(d, |V|)`-critical target `T` in an arbitrary
universe `Type*`, then `IsCounterexample d D` holds. -/
theorem isCounterexample_of_arbitrary_universe {d : ℕ} {V W : Type*} [Fintype V] [Finite W]
    {D : Digraph V} {G : SimpleGraph V} (hDG : D.IsOrientationOf G)
    (hdeg : G.IsSubgraphDegenerate d) {T : Digraph W}
    (hT : IsCriticalTarget d (Fintype.card V) T) (hno : IsEmpty (D.Hom T)) :
    IsCounterexample d D := by
  cases nonempty_fintype W
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let T' : Digraph (Fin (Fintype.card W)) := { Adj := fun a b ↦ T.Adj (e.symm a) (e.symm b) }
  have φT : T.Iso T' :=
    { toEquiv := e
      map_rel_iff' := by intro a b; simp [T'] }
  refine ⟨G, hDG, hdeg, Fin (Fintype.card W), inferInstance, T', ?_, ?_⟩
  · refine ⟨φT.isOriented_iff.mp hT.1, ⟨?_, fun u a ↦ ?_⟩⟩
    · obtain ⟨u₀⟩ := hT.2.1
      exact ⟨u₀.trans e.toEmbedding⟩
    · have hnc := hT.2.2 (u.trans e.symm.toEmbedding) a
      have hset : {z : Fin (Fintype.card W) | HasSignature T' u z a} =
          e '' {w : W | HasSignature T (u.trans e.symm.toEmbedding) w a} := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_image, hasSignature_def, Set.mem_range,
          Function.Embedding.trans_apply]
        constructor
        · rintro ⟨hz_out, hz_sig⟩
          refine ⟨e.symm z, ⟨?_, fun i ↦ ?_⟩, e.apply_symm_apply z⟩
          · rintro ⟨i, hi⟩
            exact hz_out ⟨i, by simpa using congrArg e hi⟩
          · have h := hz_sig i
            cases hai : a i <;> simp only [hai, Bool.cond_true, Bool.cond_false] at h ⊢
            · simpa [T'] using h
            · simpa [T'] using h
        · rintro ⟨w, ⟨hw_out, hw_sig⟩, rfl⟩
          refine ⟨?_, fun i ↦ ?_⟩
          · rintro ⟨i, hi⟩
            exact hw_out ⟨i, by simpa using congrArg e.symm hi⟩
          · have h := hw_sig i
            cases hai : a i <;> simp only [hai, Bool.cond_true, Bool.cond_false] at h ⊢
            · simpa [T'] using h
            · simpa [T'] using h
      rw [hset, Set.ncard_image_of_injective _ e.injective]
      exact hnc
  · refine ⟨fun ψ ↦ hno.false ⟨fun v ↦ e.symm (ψ v), fun huv ↦ ?_⟩⟩
    simpa [T'] using ψ.map_rel huv

/-- No digraph on at most `1` vertex can be a counterexample when `2 ≤ d`. -/
theorem not_isCounterexample_of_card_le_one {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V]
    (D : Digraph V) (hcard : Fintype.card V ≤ 1) : ¬ IsCounterexample d D := by
  rintro ⟨G, hDG, _, W, _, T, hT, hempty⟩
  obtain ⟨u₀⟩ := hT.2.1
  have hk : 1 ≤ 3 * d - 1 := by omega
  let w₀ : W := u₀ ⟨0, hk⟩
  refine hempty.false ⟨fun _ ↦ w₀, fun {u v} huv ↦ ?_⟩
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard
  exact False.elim (hDG.isLoopless.not_adj_self u (Subsingleton.elim v u ▸ huv))

/-- A *smallest counterexample* `D` at degeneracy `d` minimizes first the vertex count `|V|` and
second the arc count `D.arcCount` among all counterexamples (`paper.tex:341-342`). -/
@[expose] def IsSmallestCounterexample (d : ℕ) {V : Type*} [Fintype V] (D : Digraph V) : Prop :=
  IsCounterexample d D ∧
    (∀ (V' : Type) [Fintype V'] (D' : Digraph V'),
      IsCounterexample d D' → Fintype.card V ≤ Fintype.card V') ∧
    (∀ D' : Digraph V, IsCounterexample d D' → D.arcCount ≤ D'.arcCount)

/-- In a smallest counterexample at `2 ≤ d`, the vertex count satisfies `2 ≤ |V|`. -/
theorem IsSmallestCounterexample.two_le_card {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V]
    {D : Digraph V} (hD : IsSmallestCounterexample d D) : 2 ≤ Fintype.card V := by
  by_contra hlt
  exact not_isCounterexample_of_card_le_one hd D (by omega) hD.1

/-- Whenever a counterexample exists at degeneracy `d`, there exists `n : ℕ` and
`D₀ : Digraph (Fin n)` which is a smallest counterexample. -/
theorem exists_isSmallestCounterexample_of_isCounterexample {d : ℕ} {V : Type*} [Fintype V]
    {D : Digraph V} (hD : IsCounterexample d D) :
    ∃ (n : ℕ) (D₀ : Digraph (Fin n)), IsSmallestCounterexample d D₀ := by
  classical
  have hex_n : ∃ n : ℕ, ∃ D' : Digraph (Fin n), IsCounterexample d D' := by
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let D' : Digraph (Fin (Fintype.card V)) :=
      { Adj := fun a b ↦ D.Adj (e.symm a) (e.symm b) }
    have φ : D.Iso D' := { toEquiv := e, map_rel_iff' := by intro a b; simp [D'] }
    exact ⟨Fintype.card V, D', Iso.isCounterexample φ hD⟩
  let n₀ := Nat.find hex_n
  have hn₀_spec : ∃ D' : Digraph (Fin n₀), IsCounterexample d D' := Nat.find_spec hex_n
  have hex_m : ∃ m : ℕ, ∃ D' : Digraph (Fin n₀), IsCounterexample d D' ∧ D'.arcCount = m := by
    obtain ⟨D', hD'⟩ := hn₀_spec
    exact ⟨D'.arcCount, D', hD', rfl⟩
  let m₀ := Nat.find hex_m
  obtain ⟨D₀, hD₀, hD₀_arc⟩ := Nat.find_spec hex_m
  refine ⟨n₀, D₀, hD₀, ?_, ?_⟩
  · intro V' _ D' hD'
    let e : V' ≃ Fin (Fintype.card V') := Fintype.equivFin V'
    let D'' : Digraph (Fin (Fintype.card V')) :=
      { Adj := fun a b ↦ D'.Adj (e.symm a) (e.symm b) }
    have φ : D'.Iso D'' := { toEquiv := e, map_rel_iff' := by intro a b; simp [D''] }
    have hmin : n₀ ≤ Fintype.card V' := Nat.find_min' hex_n ⟨D'', Iso.isCounterexample φ hD'⟩
    simpa [Fintype.card_fin] using hmin
  · intro D' hD'
    rw [hD₀_arc]
    exact Nat.find_min' hex_m ⟨D', hD', rfl⟩

/-- Every induced subdigraph of a smallest counterexample on strictly fewer vertices admits a
homomorphism to any `(d, |V|)`-critical target `T`. -/
theorem IsSmallestCounterexample.hom_of_lt_card {d : ℕ} {V : Type*} [Fintype V] {D : Digraph V}
    (hD : IsSmallestCounterexample d D) {G : SimpleGraph V} (hDG : D.IsOrientationOf G)
    (hdeg : G.IsSubgraphDegenerate d) {U : Type*} [Fintype U]
    (hU_lt : Fintype.card U < Fintype.card V) (f : U ↪ V) {W : Type*} [Finite W]
    {T : Digraph W} (hT : IsCriticalTarget d (Fintype.card V) T) :
    Nonempty (({ Adj := fun a b ↦ D.Adj (f a) (f b) } : Digraph U).Hom T) := by
  by_contra hno
  rw [not_nonempty_iff] at hno
  let eU : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
  let DU : Digraph (Fin (Fintype.card U)) :=
    { Adj := fun a b ↦ D.Adj (f (eU.symm a)) (f (eU.symm b)) }
  let GU : SimpleGraph (Fin (Fintype.card U)) :=
    { Adj := fun a b ↦ G.Adj (f (eU.symm a)) (f (eU.symm b))
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun a h ↦ G.loopless.irrefl _ h⟩ }
  have hDUGU : DU.IsOrientationOf GU := by
    rw [Digraph.isOrientationOf_iff]
    refine ⟨fun a b hab hba ↦ hDG.isOriented.not_adj_symm hab hba, ?_⟩
    ext a b
    have hxy := congrFun (congrFun (SimpleGraph.ext_iff.mp hDG.toSimpleGraphInclusive_eq)
      (f (eU.symm a))) (f (eU.symm b))
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, DU, GU, ne_eq] at hxy ⊢
    rw [← hxy]
    simp only [EmbeddingLike.apply_eq_iff_eq]
  let embG : GU ↪g G :=
    { toEmbedding := eU.symm.toEmbedding.trans f
      map_rel_iff' := Iff.rfl }
  have hdegU : GU.IsSubgraphDegenerate d := hdeg.of_embedding embG
  have hTU : IsCriticalTarget d (Fintype.card (Fin (Fintype.card U))) T := by
    refine ⟨hT.1, hT.2.mono (Nat.ceil_mono ?_)⟩
    simp only [Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (Nat.cast_le.mpr hU_lt.le)) (coeffD_nonneg d)
  have hnoU : IsEmpty (DU.Hom T) :=
    ⟨fun ψ ↦ hno.false ⟨fun u ↦ ψ (eU u), fun {a b} huv ↦ by
      have hadj : DU.Adj (eU a) (eU b) := by
        dsimp [DU]
        simpa using huv
      exact ψ.map_rel hadj⟩⟩
  have hceU : IsCounterexample d DU :=
    isCounterexample_of_arbitrary_universe hDUGU hdegU hTU hnoU
  have hle := hD.2.1 (Fin (Fintype.card U)) DU hceU
  simp only [Fintype.card_fin] at hle
  omega

/-- Every spanning subdigraph of a smallest counterexample with strictly fewer arcs admits a
homomorphism to any `(d, |V|)`-critical target `T`. -/
theorem IsSmallestCounterexample.hom_of_lt_arcCount {d : ℕ} {V : Type*} [Fintype V]
    {D : Digraph V} (hD : IsSmallestCounterexample d D) {G : SimpleGraph V}
    (hDG : D.IsOrientationOf G) (hdeg : G.IsSubgraphDegenerate d) {D' : Digraph V}
    (hD'_le : D' ≤ D) (harc_lt : D'.arcCount < D.arcCount) {W : Type*} [Finite W]
    {T : Digraph W} (hT : IsCriticalTarget d (Fintype.card V) T) :
    Nonempty (D'.Hom T) := by
  by_contra hno
  rw [not_nonempty_iff] at hno
  let G' : SimpleGraph V := D'.toSimpleGraphInclusive
  have hD'G' : D'.IsOrientationOf G' := by
    rw [Digraph.isOrientationOf_iff]
    exact ⟨hDG.isOriented.anti hD'_le, rfl⟩
  have hG'G : G' ≤ G := by
    rw [← hDG.toSimpleGraphInclusive_eq]
    exact Digraph.toSimpleGraphInclusive_mono hD'_le
  have hdeg' : G'.IsSubgraphDegenerate d := hdeg.mono_graph hG'G
  have hce' : IsCounterexample d D' :=
    isCounterexample_of_arbitrary_universe hD'G' hdeg' hT hno
  have hle := hD.2.2 D' hce'
  omega

end CounterexampleSetup

/-! ### 2. One-Step Homomorphism Extension into Comprehensive Targets -/

section OneStepExtension

variable {V W : Type*}

/-- **One-step extension lemma**: let `S : Finset V` and `φ : S → W` preserve all arcs of `D`
inside `S`. Suppose every `2`-dipath `u → x → v` with `u, v ∈ S` satisfies `φ u ≠ φ v`, and `T`
is `(k, t)`-comprehensive where `k` bounds the number of neighbors of `x` in `S` and `#F < t` for
a forbidden color set `F : Finset W`. Then there exists `q ∉ F` extending `φ` to `x`. -/
theorem extend_hom_of_comprehensive_avoid [Finite V] [Finite W] {D : Digraph V}
    {T : Digraph W} (hTor : T.IsOriented) {k t : ℕ} (hk : 1 ≤ k)
    (hT : IsComprehensive T k t) (S : Finset V) (x : V) (φ : S → W)
    (hsep : ∀ u v : S, D.Adj u.1 x → D.Adj x v.1 → φ u ≠ φ v)
    (hdeg_le : ∀ [DecidablePred fun u ↦ D.Adj u x ∨ D.Adj x u],
      #(S.filter fun u ↦ D.Adj u x ∨ D.Adj x u) ≤ k)
    (F : Finset W) (hF : #F < t) :
    ∃ q : W, q ∉ F ∧
      (∀ u : S, D.Adj x u.1 → T.Adj q (φ u)) ∧
      (∀ u : S, D.Adj u.1 x → T.Adj (φ u) q) := by
  classical
  cases nonempty_fintype V
  cases nonempty_fintype W
  let NS : Finset S := Finset.univ.filter fun u : S ↦ D.Adj u.1 x ∨ D.Adj x u.1
  have hNS_card : #NS ≤ k := by
    have hinj : Function.Injective (Subtype.val : S → V) := Subtype.val_injective
    have hmap : NS.map ⟨Subtype.val, hinj⟩ ⊆ S.filter fun u ↦ D.Adj u x ∨ D.Adj x u := by
      intro v hv
      rcases Finset.mem_map.mp hv with ⟨u, hu, rfl⟩
      exact Finset.mem_filter.mpr ⟨u.2, (Finset.mem_filter.mp hu).2⟩
    simpa using (Finset.card_le_card hmap).trans hdeg_le
  let A : Finset W := NS.image φ
  have hA_le : #A ≤ k := Finset.card_image_le.trans hNS_card
  by_cases hA0 : #A = 0
  · have hA_empty : A = ∅ := Finset.card_eq_zero.mp hA0
    have hNS_empty : NS = ∅ := Finset.image_eq_empty.mp hA_empty
    obtain ⟨u₀⟩ := hT.1
    let u1 : Fin 1 ↪ W := (Fin.castLEEmb hk).trans u₀
    have hT1 : IsComprehensive T 1 t := by
      have hit := comp_step_iterate hTor le_rfl hk hT
      exact hit.mono (Nat.le_mul_of_pos_right t (Nat.two_pow_pos _))
    obtain ⟨q, -, hqF⟩ := hT1.exists_hasSignature_notMem u1 (fun _ ↦ true) F hF
    refine ⟨q, hqF, fun u hxu ↦ ?_, fun u hux ↦ ?_⟩
    · have huNS : u ∈ NS := Finset.mem_filter.mpr ⟨Finset.mem_univ u, Or.inr hxu⟩
      rw [hNS_empty] at huNS; exact False.elim (Finset.notMem_empty u huNS)
    · have huNS : u ∈ NS := Finset.mem_filter.mpr ⟨Finset.mem_univ u, Or.inl hux⟩
      rw [hNS_empty] at huNS; exact False.elim (Finset.notMem_empty u huNS)
  · have hA_pos : 1 ≤ #A := Nat.one_le_iff_ne_zero.mpr hA0
    have hTA : IsComprehensive T (#A) t := by
      have hit := comp_step_iterate hTor hA_pos hA_le hT
      exact hit.mono (Nat.le_mul_of_pos_right t (Nat.two_pow_pos _))
    let eA : Fin (#A) ≃ A := (Finset.equivFin A).symm
    let uEmb : Fin (#A) ↪ W :=
      ⟨fun i ↦ (eA i).1, fun i j hij ↦ eA.injective (Subtype.ext hij)⟩
    have hex_pre : ∀ i : Fin (#A), ∃ u : S, u ∈ NS ∧ φ u = uEmb i := fun i ↦
      Finset.mem_image.mp (eA i).2
    let witness : Fin (#A) → S := fun i ↦ (hex_pre i).choose
    have hw_mem : ∀ i, witness i ∈ NS := fun i ↦ (hex_pre i).choose_spec.1
    have hw_eq : ∀ i, φ (witness i) = uEmb i := fun i ↦ (hex_pre i).choose_spec.2
    let a : SignVec (#A) := fun i ↦ decide (D.Adj x (witness i).1)
    obtain ⟨q, hqSig, hqF⟩ := hTA.exists_hasSignature_notMem uEmb a F hF
    refine ⟨q, hqF, fun u hxu ↦ ?_, fun u hux ↦ ?_⟩
    · have huNS : u ∈ NS := Finset.mem_filter.mpr ⟨Finset.mem_univ u, Or.inr hxu⟩
      have huA : φ u ∈ A := Finset.mem_image_of_mem φ huNS
      let i : Fin (#A) := eA.symm ⟨φ u, huA⟩
      have huEmb_i : uEmb i = φ u := by
        change (eA (eA.symm ⟨φ u, huA⟩)).1 = φ u
        simp
      have hadj_wi : D.Adj x (witness i).1 := by
        rcases (Finset.mem_filter.mp (hw_mem i)).2 with hwi_x | hx_wi
        · exact False.elim (hsep (witness i) u hwi_x hxu ((hw_eq i).trans huEmb_i))
        · exact hx_wi
      have hai : a i = true := decide_eq_true hadj_wi
      have hq_i := hqSig.2 i
      rw [hai, Bool.cond_true, huEmb_i] at hq_i
      exact hq_i
    · have huNS : u ∈ NS := Finset.mem_filter.mpr ⟨Finset.mem_univ u, Or.inl hux⟩
      have huA : φ u ∈ A := Finset.mem_image_of_mem φ huNS
      let i : Fin (#A) := eA.symm ⟨φ u, huA⟩
      have huEmb_i : uEmb i = φ u := by
        change (eA (eA.symm ⟨φ u, huA⟩)).1 = φ u
        simp
      have hnot_adj_wi : ¬ D.Adj x (witness i).1 := fun hx_wi ↦
        hsep u (witness i) hux hx_wi (huEmb_i.symm.trans (hw_eq i).symm)
      have hai : a i = false := decide_eq_false hnot_adj_wi
      have hq_i := hqSig.2 i
      rw [hai, Bool.cond_false, huEmb_i] at hq_i
      exact hq_i

/-- Unconstrained specialization of `extend_hom_of_comprehensive_avoid` with `F = ∅`. -/
theorem extend_hom_of_comprehensive [Finite V] [Finite W] {D : Digraph V}
    {T : Digraph W} (hTor : T.IsOriented) {k : ℕ} (hk : 1 ≤ k)
    (hT : IsComprehensive T k 1) (S : Finset V) (x : V) (φ : S → W)
    (hsep : ∀ u v : S, D.Adj u.1 x → D.Adj x v.1 → φ u ≠ φ v)
    (hdeg_le : ∀ [DecidablePred fun u ↦ D.Adj u x ∨ D.Adj x u],
      #(S.filter fun u ↦ D.Adj u x ∨ D.Adj x u) ≤ k) :
    ∃ q : W,
      (∀ u : S, D.Adj x u.1 → T.Adj q (φ u)) ∧
      (∀ u : S, D.Adj u.1 x → T.Adj (φ u) q) := by
  obtain ⟨q, -, h1, h2⟩ :=
    extend_hom_of_comprehensive_avoid hTor hk hT S x φ hsep hdeg_le ∅ (by simp)
  exact ⟨q, h1, h2⟩

end OneStepExtension

/-! ### 3. Minimum Out-Degree and In-Degree of Low-Degree Vertices (`Lemma: counter-no-oneway`) -/

section CounterNoOneway

/-- **Lemma (`Lemma: counter-no-oneway`, `paper.tex:376-400`)**: if `2 ≤ d` and `D` is a smallest
counterexample, then every vertex `v` with `Digraph.totalDegree D v ≤ 3 * d - 1` has
`1 ≤ D.outDegree v` and `1 ≤ D.inDegree v`. -/
theorem counter_no_oneway {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] {D : Digraph V}
    (hD : IsSmallestCounterexample d D) (v : V) (hdeg_v : Digraph.totalDegree D v ≤ 3 * d - 1) :
    1 ≤ D.outDegree v ∧ 1 ≤ D.inDegree v := by
  classical
  obtain ⟨G, hDG, hdegG, W, _, T, hT, hempty⟩ := hD.1
  have hn : 2 ≤ Fintype.card V := hD.two_le_card hd
  have hT1 : IsComprehensive T (3 * d - 1) 1 := hT.isComprehensive_one hd (by omega)
  let S : Finset V := Finset.univ.erase v
  have hcardS : Fintype.card S < Fintype.card V := by
    have hs : #S = Fintype.card V - 1 := by
      simp [S, Finset.card_erase_of_mem (Finset.mem_univ v)]
    rw [Fintype.card_coe, hs]
    omega
  obtain ⟨φ⟩ := hD.hom_of_lt_card hDG hdegG hcardS ⟨Subtype.val, Subtype.val_injective⟩ hT
  have hNS_le : ∀ [DecidablePred fun u ↦ D.Adj u v ∨ D.Adj v u],
      #(S.filter fun u ↦ D.Adj u v ∨ D.Adj v u) ≤ 3 * d - 1 := by
    intro _
    have hsub : S.filter (fun u ↦ D.Adj u v ∨ D.Adj v u) ⊆ G.neighborFinset v := by
      intro u hu
      rw [SimpleGraph.mem_neighborFinset]
      rcases (Finset.mem_filter.mp hu).2 with huv | hvu
      · exact (hDG.adj_of_adj huv).symm
      · exact hDG.adj_of_adj hvu
    have hcard_nb : #(G.neighborFinset v) = Digraph.totalDegree D v := by
      rw [G.card_neighborFinset_eq_degree, ← digraphTotalDegree_eq_degree hDG v]; rfl
    exact (Finset.card_le_card hsub).trans (hcard_nb ▸ hdeg_v)
  have h_no_zero : ∀ (hsep : ∀ u w : S, D.Adj u.1 v → D.Adj v w.1 → φ u ≠ φ w), False := by
    intro hsep
    obtain ⟨q, hq_out, hq_in⟩ := extend_hom_of_comprehensive hT.1
      (by omega : 1 ≤ 3 * d - 1) hT1 S v φ hsep hNS_le
    refine hempty.false
      ⟨fun x ↦ if hx : x = v then q else φ ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩,
        by
          intro a b hxy
          by_cases hx : a = v <;> by_cases hy : b = v
          · subst hx; subst hy; exact False.elim (hDG.isLoopless.not_adj_self b hxy)
          · subst hx
            simp only [↓reduceDIte, hy]
            exact hq_out ⟨b, Finset.mem_erase.mpr ⟨hy, Finset.mem_univ b⟩⟩ hxy
          · subst hy
            simp only [hx, ↓reduceDIte]
            exact hq_in ⟨a, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ a⟩⟩ hxy
          · simp only [hx, hy, ↓reduceDIte]
            exact φ.map_rel hxy⟩
  refine ⟨?_, ?_⟩
  · by_contra h0
    have hout0 : D.outDegree v = 0 := by omega
    rw [Digraph.outDegree_eq_zero_iff] at hout0
    exact h_no_zero fun _ w _ hvw ↦ False.elim (hout0 w.1 hvw)
  · by_contra h0
    have hin0 : D.inDegree v = 0 := by omega
    rw [Digraph.inDegree_eq_zero_iff] at hin0
    exact h_no_zero fun u _ huv _ ↦ False.elim (hin0 u.1 huv)

/-- Consequently, every vertex `v` of degree `≤ 3 * d - 1` in a smallest counterexample has
total degree at least `2`. -/
theorem IsSmallestCounterexample.two_le_totalDegree {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V]
    {D : Digraph V} (hD : IsSmallestCounterexample d D) (v : V)
    (hdeg_v : Digraph.totalDegree D v ≤ 3 * d - 1) :
    2 ≤ Digraph.totalDegree D v := by
  obtain ⟨hout, hin⟩ := counter_no_oneway hd hD v hdeg_v
  rw [Digraph.totalDegree_def]
  omega

end CounterNoOneway

/-! ### 4. High Degree of Neighbors of Low-Degree Vertices (`Lemma: counter-low-neighbours`) -/

section CounterLowNeighbours

/-- **Lemma (`Lemma: counter-low-neighbours`, `paper.tex:404-449`)**: if `2 ≤ d` and `D` is a
smallest counterexample, then for every vertex `v` with `Digraph.totalDegree D v ≤ 3 * d - 1`,
every neighbor `u` of `v` satisfies `3 * d + 1 ≤ Digraph.totalDegree D u`. -/
theorem counter_low_neighbours {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] {D : Digraph V}
    (hD : IsSmallestCounterexample d D) {u v : V} (hadj : D.Adj u v ∨ D.Adj v u)
    (hdeg_v : Digraph.totalDegree D v ≤ 3 * d - 1) :
    3 * d + 1 ≤ Digraph.totalDegree D u := by
  classical
  by_contra hlt
  have hdeg_u : Digraph.totalDegree D u ≤ 3 * d := by omega
  obtain ⟨G, hDG, hdegG, W, _, T, hT, hempty⟩ := hD.1
  have hn : 2 ≤ Fintype.card V := hD.two_le_card hd
  have huv_ne : u ≠ v := by
    rintro rfl
    rcases hadj with h | h <;> exact hDG.isLoopless.not_adj_self u h
  have hT_mult : IsComprehensive T (3 * d - 1) (3 * d - 1) :=
    hT.isComprehensive_three_mul_sub_one hd (by omega)
  let D' : Digraph V :=
    { Adj := fun x y ↦ D.Adj x y ∧ ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) }
  have hD'_le : D' ≤ D := fun _ _ h ↦ h.1
  have harc_lt : D'.arcCount < D.arcCount := by
    rw [Digraph.arcCount_eq_card_filter, Digraph.arcCount_eq_card_filter]
    refine Finset.card_lt_card ⟨fun p hp ↦ ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, D'] at hp ⊢
      exact hp.1
    · rw [Finset.not_subset]
      rcases hadj with huv | hvu
      · refine ⟨(u, v), ?_, ?_⟩
        · simp [huv]
        · simp [D']
      · refine ⟨(v, u), ?_, ?_⟩
        · simp [hvu]
        · simp [D']
  obtain ⟨φ⟩ := hD.hom_of_lt_arcCount hDG hdegG hD'_le harc_lt hT
  let S₀ : Finset V := (Finset.univ.erase v).erase u
  have huS₀ : u ∉ S₀ := Finset.notMem_erase u _
  have hvS₀ : v ∉ S₀ := fun h ↦ Finset.notMem_erase v _ (Finset.mem_of_mem_erase h)
  have hφ₀ : ∀ x y : S₀, D.Adj x.1 y.1 → T.Adj (φ x.1) (φ y.1) := by
    intro x y hxy
    apply φ.map_rel
    refine ⟨hxy, ?_⟩
    rintro (⟨hx, _⟩ | ⟨hx, _⟩)
    · exact huS₀ (hx ▸ x.2)
    · exact hvS₀ (hx ▸ x.2)
  have hsep_u : ∀ w z : S₀, D.Adj w.1 u → D.Adj u z.1 → φ w.1 ≠ φ z.1 := by
    intro w z hwu huz heq
    have h1 : D'.Adj w.1 u := ⟨hwu, by
      rintro (⟨hx, _⟩ | ⟨hx, _⟩)
      · exact huS₀ (hx ▸ w.2)
      · exact hvS₀ (hx ▸ w.2)⟩
    have h2 : D'.Adj u z.1 := ⟨huz, by
      rintro (⟨_, hy⟩ | ⟨_, hy⟩)
      · exact hvS₀ (hy ▸ z.2)
      · exact huS₀ (hy ▸ z.2)⟩
    have ht1 : T.Adj (φ w.1) (φ u) := φ.map_rel h1
    have ht2 : T.Adj (φ u) (φ z.1) := φ.map_rel h2
    rw [heq] at ht1
    exact hT.1.not_adj_symm ht1 ht2
  have hNS₀_u : ∀ [DecidablePred fun w ↦ D.Adj w u ∨ D.Adj u w],
      #(S₀.filter fun w ↦ D.Adj w u ∨ D.Adj u w) ≤ 3 * d - 1 := by
    intro _
    have hsub : insert v (S₀.filter fun w ↦ D.Adj w u ∨ D.Adj u w) ⊆ G.neighborFinset u := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset]
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · rcases hadj with huv | hvu
        · exact hDG.adj_of_adj huv
        · exact (hDG.adj_of_adj hvu).symm
      · rcases (Finset.mem_filter.mp hw').2 with hwu | huw
        · exact (hDG.adj_of_adj hwu).symm
        · exact hDG.adj_of_adj huw
    have hv_not : v ∉ S₀.filter fun w ↦ D.Adj w u ∨ D.Adj u w := fun h ↦
      hvS₀ (Finset.mem_filter.mp h).1
    have hcard_ins : #(insert v (S₀.filter fun w ↦ D.Adj w u ∨ D.Adj u w)) =
        #(S₀.filter fun w ↦ D.Adj w u ∨ D.Adj u w) + 1 := Finset.card_insert_of_notMem hv_not
    have hcard_nb : #(G.neighborFinset u) = Digraph.totalDegree D u := by
      rw [G.card_neighborFinset_eq_degree, ← digraphTotalDegree_eq_degree hDG u]; rfl
    have hle := (Finset.card_le_card hsub).trans hcard_nb.le
    omega
  let B_nb : Finset V := S₀.filter fun z ↦ D.Adj z v ∨ D.Adj v z
  let F_forbid : Finset W := B_nb.image φ
  have hF_lt : #F_forbid < 3 * d - 1 := by
    have hsub : insert u B_nb ⊆ G.neighborFinset v := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset]
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · rcases hadj with huv | hvu
        · exact (hDG.adj_of_adj huv).symm
        · exact hDG.adj_of_adj hvu
      · rcases (Finset.mem_filter.mp hw').2 with hzv | hvz
        · exact (hDG.adj_of_adj hzv).symm
        · exact hDG.adj_of_adj hvz
    have hu_not : u ∉ B_nb := fun h ↦ huS₀ (Finset.mem_filter.mp h).1
    have hcard_ins : #(insert u B_nb) = #B_nb + 1 := Finset.card_insert_of_notMem hu_not
    have hcard_nb : #(G.neighborFinset v) = Digraph.totalDegree D v := by
      rw [G.card_neighborFinset_eq_degree, ← digraphTotalDegree_eq_degree hDG v]; rfl
    have hle := (Finset.card_le_card hsub).trans hcard_nb.le
    have himg : #F_forbid ≤ #B_nb := Finset.card_image_le
    omega
  obtain ⟨qu, hqu_notF, hqu_out, hqu_in⟩ := extend_hom_of_comprehensive_avoid hT.1
    (by omega : 1 ≤ 3 * d - 1) hT_mult S₀ u (fun x : S₀ ↦ φ x.1) hsep_u hNS₀_u
    F_forbid hF_lt
  let S₁ : Finset V := insert u S₀
  let ψ₁ : S₁ → W := fun x ↦ if x.1 = u then qu else φ x.1
  have hψ₁ : ∀ x y : S₁, D.Adj x.1 y.1 → T.Adj (ψ₁ x) (ψ₁ y) := by
    intro x y hxy
    by_cases hx : x.1 = u <;> by_cases hy : y.1 = u
    · rw [hx, hy] at hxy; exact False.elim (hDG.isLoopless.not_adj_self u hxy)
    · have hyS₀ : y.1 ∈ S₀ := (Finset.mem_insert.mp y.2).resolve_left hy
      simp only [ψ₁, hx, ↓reduceIte, hy]
      exact hqu_out ⟨y.1, hyS₀⟩ (hx ▸ hxy)
    · have hxS₀ : x.1 ∈ S₀ := (Finset.mem_insert.mp x.2).resolve_left hx
      simp only [ψ₁, hx, ↓reduceIte, hy]
      exact hqu_in ⟨x.1, hxS₀⟩ (hy ▸ hxy)
    · have hxS₀ : x.1 ∈ S₀ := (Finset.mem_insert.mp x.2).resolve_left hx
      have hyS₀ : y.1 ∈ S₀ := (Finset.mem_insert.mp y.2).resolve_left hy
      simp only [ψ₁, hx, ↓reduceIte, hy]
      exact hφ₀ ⟨x.1, hxS₀⟩ ⟨y.1, hyS₀⟩ hxy
  have hsep_v : ∀ w z : S₁, D.Adj w.1 v → D.Adj v z.1 → ψ₁ w ≠ ψ₁ z := by
    intro w z hwv hvz heq
    by_cases hw : w.1 = u <;> by_cases hz : z.1 = u
    · rw [hw] at hwv; rw [hz] at hvz
      exact hDG.isOriented.not_adj_symm hwv hvz
    · have hzS₀ : z.1 ∈ S₀ := (Finset.mem_insert.mp z.2).resolve_left hz
      have hzB : z.1 ∈ B_nb := Finset.mem_filter.mpr ⟨hzS₀, Or.inr hvz⟩
      have hφzF : φ z.1 ∈ F_forbid := Finset.mem_image_of_mem φ hzB
      simp only [ψ₁, hw, ↓reduceIte, hz] at heq
      exact hqu_notF (heq ▸ hφzF)
    · have hwS₀ : w.1 ∈ S₀ := (Finset.mem_insert.mp w.2).resolve_left hw
      have hwB : w.1 ∈ B_nb := Finset.mem_filter.mpr ⟨hwS₀, Or.inl hwv⟩
      have hφwF : φ w.1 ∈ F_forbid := Finset.mem_image_of_mem φ hwB
      simp only [ψ₁, hw, ↓reduceIte, hz] at heq
      exact hqu_notF (heq.symm ▸ hφwF)
    · have hwS₀ : w.1 ∈ S₀ := (Finset.mem_insert.mp w.2).resolve_left hw
      have hzS₀ : z.1 ∈ S₀ := (Finset.mem_insert.mp z.2).resolve_left hz
      simp only [ψ₁, hw, ↓reduceIte, hz] at heq
      have h1 : D'.Adj w.1 v := ⟨hwv, by
        rintro (⟨hx, _⟩ | ⟨hx, _⟩)
        · exact huS₀ (hx ▸ hwS₀)
        · exact hvS₀ (hx ▸ hwS₀)⟩
      have h2 : D'.Adj v z.1 := ⟨hvz, by
        rintro (⟨_, hy⟩ | ⟨_, hy⟩)
        · exact hvS₀ (hy ▸ hzS₀)
        · exact huS₀ (hy ▸ hzS₀)⟩
      have ht1 : T.Adj (φ w.1) (φ v) := φ.map_rel h1
      have ht2 : T.Adj (φ v) (φ z.1) := φ.map_rel h2
      rw [heq] at ht1
      exact hT.1.not_adj_symm ht1 ht2
  have hNS₁_v : ∀ [DecidablePred fun w ↦ D.Adj w v ∨ D.Adj v w],
      #(S₁.filter fun w ↦ D.Adj w v ∨ D.Adj v w) ≤ 3 * d - 1 := by
    intro _
    have hsub : S₁.filter (fun w ↦ D.Adj w v ∨ D.Adj v w) ⊆ G.neighborFinset v := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset]
      rcases (Finset.mem_filter.mp hw).2 with hwv | hvw
      · exact (hDG.adj_of_adj hwv).symm
      · exact hDG.adj_of_adj hvw
    have hcard_nb : #(G.neighborFinset v) = Digraph.totalDegree D v := by
      rw [G.card_neighborFinset_eq_degree, ← digraphTotalDegree_eq_degree hDG v]; rfl
    exact (Finset.card_le_card hsub).trans (hcard_nb ▸ hdeg_v)
  have hT1 : IsComprehensive T (3 * d - 1) 1 := hT.isComprehensive_one hd (by omega)
  obtain ⟨qv, hqv_out, hqv_in⟩ := extend_hom_of_comprehensive hT.1
    (by omega : 1 ≤ 3 * d - 1) hT1 S₁ v ψ₁ hsep_v hNS₁_v
  have huniv_eq : insert v S₁ = Finset.univ := by
    ext x
    simp only [S₁, S₀, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, iff_true]
    tauto
  refine hempty.false ⟨fun x ↦ if hx : x = v then qv else ψ₁ ⟨x, ?_⟩, ?_⟩
  · have hxmem : x ∈ insert v S₁ := huniv_eq ▸ Finset.mem_univ x
    exact (Finset.mem_insert.mp hxmem).resolve_left hx
  · intro a b hxy
    by_cases ha : a = v <;> by_cases hb : b = v
    · subst ha; subst hb; exact False.elim (hDG.isLoopless.not_adj_self b hxy)
    · subst ha
      simp only [↓reduceDIte, hb]
      exact hqv_out _ hxy
    · subst hb
      simp only [ha, ↓reduceDIte]
      exact hqv_in _ hxy
    · simp only [ha, hb, ↓reduceDIte]
      exact hψ₁ _ _ hxy

end CounterLowNeighbours

end Papers.arxiv_2607_22915
