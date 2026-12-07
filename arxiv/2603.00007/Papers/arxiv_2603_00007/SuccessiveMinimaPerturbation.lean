module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Wang, "Local Stability and
   Quantitative Bounds for the Betke-Henk-Wills Conjecture", arXiv:2603.00007,
   https://arxiv.org/abs/2603.00007v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00007.Defs

/-!
# Continuity of Successive Minima under Linear Perturbations

This module formalizes Section 2 of Chao Wang's preprint
*Quantitative Stability of the Betke-Henk-Wills Conjecture* (`arXiv:2603.00007v2`, March 2026),
establishing sharp two-sided multiplicative bounds for Minkowski's successive minima under an
invertible linear transformation `T`, together with counterexamples demonstrating why the
perturbation parameters `ε = ‖T - I‖_{op_K}` and `ε' = ‖T⁻¹ - I‖_{op_K}` appear in the
lower and upper bounds respectively (rather than transposed as printed in Eq. (2) of the
preprint).

## Main declarations

* `Papers.arxiv_2603_00007.gauge_perturbation_le`: subadditivity bound
  `‖T x‖_K ≤ (1 + ‖T - I‖_{op_K}) * ‖x‖_K`.
* `Papers.arxiv_2603_00007.map_convexBody_le_one_add_smul`: body inclusion
  `T K ⊆ (1 + ‖T - I‖_{op_K}) K`.
* `Papers.arxiv_2603_00007.one_div_one_add_mul_successiveMin_le_map` and
  `Papers.arxiv_2603_00007.successiveMin_map_le_one_add_mul`: the repaired two-sided bounds
  `(1 + ε)⁻¹ λ_i(K, Λ) ≤ λ_i(T K, Λ) ≤ (1 + ε') λ_i(K, Λ)`.
* `Papers.arxiv_2603_00007.successiveMin_stdLattice_map_bounds`: specialization to `Λ = ℤ^d`.
* `Papers.arxiv_2603_00007.lemma2_transposed_counterexample`: explicit 1-dimensional
  counterexample showing that `K = [-1, 1]` satisfies all standing hypotheses while transposing
  `ε` and `ε'` fails in the lower bound for `T = 2I`.
* `Papers.arxiv_2603_00007.lemma2_transposed_upper_counterexample`: explicit 1-dimensional
  counterexample showing that `K = [-1, 1]` satisfies all standing hypotheses while the
  transposed upper bound fails for `T = (1 / 2) I`.
* `Papers.arxiv_2603_00007.successiveMin_stdLattice_map_bounds_nonvacuous`: non-degenerate
  2-dimensional non-vacuity witness for `successiveMin_stdLattice_map_bounds` on
  `K = [-2, 2] × [-1, 1]` and `T = 2I`.

## Source correspondence

* Section 2, Lemma 2: `one_div_one_add_mul_successiveMin_le_map`,
  `successiveMin_map_le_one_add_mul`, `successiveMin_stdLattice_map_bounds`.

## Formalization notes

* Eq. (2) (`main.tex:104`) prints `(1 + ε')⁻¹ λ_i(K, ℤ^d) ≤ λ_i(T K, ℤ^d) ≤ (1 + ε) λ_i(K, ℤ^d)`
  with `ε = ‖T - I‖_{op_K}` and `ε' = ‖T⁻¹ - I‖_{op_K}` transposed
  (`lemma2_transposed_counterexample`, `lemma2_transposed_upper_counterexample`); repaired to
  `(1 + ε)⁻¹ λ_i(K, ℤ^d) ≤ λ_i(T K, ℤ^d) ≤ (1 + ε') λ_i(K, ℤ^d)`. See `README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2603_00007

open Module Set
open scoped Pointwise Topology

section GeneralSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Gauge perturbation estimate: for any convex body `K` with `0 ∈ interior K` and any
continuous linear operator `T : E →L[ℝ] E`,
`‖T x‖_K ≤ (1 + ‖T - I‖_{op_K}) * ‖x‖_K`. -/
theorem gauge_perturbation_le {K : ConvexBody E} (hK : 0 ∈ interior (K : Set E))
    (T : E →L[ℝ] E) (x : E) :
    gauge (K : Set E) (T x) ≤
      (1 + bodyOpNorm K (T - ContinuousLinearMap.id ℝ E)) * gauge (K : Set E) x := by
  have habs : Absorbent ℝ (K : Set E) := absorbent_nhds_zero (mem_interior_iff_mem_nhds.1 hK)
  have hdecomp : T x = x + (T - ContinuousLinearMap.id ℝ E) x := by
    simp [sub_eq_add_neg]
  calc
    gauge (K : Set E) (T x)
        = gauge (K : Set E) (x + (T - ContinuousLinearMap.id ℝ E) x) := by rw [hdecomp]
    _ ≤ gauge (K : Set E) x + gauge (K : Set E) ((T - ContinuousLinearMap.id ℝ E) x) :=
        gauge_add_le K.convex habs _ _
    _ ≤ gauge (K : Set E) x +
          bodyOpNorm K (T - ContinuousLinearMap.id ℝ E) * gauge (K : Set E) x := by
        gcongr
        exact gauge_apply_le_bodyOpNorm_mul hK (T - ContinuousLinearMap.id ℝ E) x
    _ = (1 + bodyOpNorm K (T - ContinuousLinearMap.id ℝ E)) * gauge (K : Set E) x := by
        ring

/-- Body inclusion under perturbation: `T K ⊆ (1 + ‖T - I‖_{op_K}) K` whenever
`0 ∈ interior K`. -/
theorem map_convexBody_le_one_add_smul {K : ConvexBody E} (hK : 0 ∈ interior (K : Set E))
    (T : E →L[ℝ] E) :
    K.map T ≤ (1 + bodyOpNorm K (T - ContinuousLinearMap.id ℝ E)) • K := by
  intro y hy
  rw [ConvexBody.mem_map] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  have hε : 0 ≤ bodyOpNorm K (T - ContinuousLinearMap.id ℝ E) := bodyOpNorm_nonneg hK _
  have hpos : 0 < 1 + bodyOpNorm K (T - ContinuousLinearMap.id ℝ E) := by linarith
  rw [← SetLike.mem_coe, ConvexBody.coe_smul, ← ConvexBody.gauge_le_iff_mem_smul hK hpos]
  calc
    gauge (K : Set E) (T x)
        ≤ (1 + bodyOpNorm K (T - ContinuousLinearMap.id ℝ E)) * gauge (K : Set E) x :=
        gauge_perturbation_le hK T x
    _ ≤ (1 + bodyOpNorm K (T - ContinuousLinearMap.id ℝ E)) * 1 := by
        gcongr
        exact gauge_le_one_of_mem hx
    _ = 1 + bodyOpNorm K (T - ContinuousLinearMap.id ℝ E) := mul_one _

/-- If `0 ∈ interior K` and `T : E ≃L[ℝ] E` is a continuous linear equivalence, then
`0 ∈ interior (T K)`. -/
theorem zero_mem_interior_map_of_equiv {K : ConvexBody E} (hK : 0 ∈ interior (K : Set E))
    (T : E ≃L[ℝ] E) :
    0 ∈ interior ((K.map (T : E →L[ℝ] E) : ConvexBody E) : Set E) := by
  have himg : ((T : E →L[ℝ] E) '' (K : Set E)) = T.toHomeomorph '' (K : Set E) := rfl
  rw [ConvexBody.coe_map, himg, ← T.toHomeomorph.image_interior]
  exact ⟨0, hK, map_zero T⟩

/-- **Lower successive-minima perturbation bound**: for any convex body `K` with `0 ∈ interior K`,
discrete full-rank lattice `L`, and continuous linear equivalence `T`,
`(1 + ‖T - I‖_{op_K})⁻¹ * λ_i(K, L) ≤ λ_i(T K, L)`. -/
theorem one_div_one_add_mul_successiveMin_le_map {K : ConvexBody E}
    (hK : 0 ∈ interior (K : Set E)) (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (T : E ≃L[ℝ] E) (i : Fin (Module.finrank ℝ E)) :
    1 / (1 + bodyOpNorm K ((T : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E)) *
        ZLattice.successiveMin L K i ≤
      ZLattice.successiveMin L (K.map (T : E →L[ℝ] E)) i := by
  set ε := bodyOpNorm K ((T : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E)
  have hε : 0 ≤ ε := bodyOpNorm_nonneg hK _
  have hpos : 0 < 1 + ε := by linarith
  have hanti := ZLattice.successiveMin_antitone_body L (zero_mem_interior_map_of_equiv hK T)
    (map_convexBody_le_one_add_smul hK (T : E →L[ℝ] E)) i
  rw [ZLattice.successiveMin_smul L K hpos i, div_eq_inv_mul] at hanti
  simpa [one_div] using hanti

/-- **Upper successive-minima perturbation bound**: for any convex body `K` with `0 ∈ interior K`,
discrete full-rank lattice `L`, and continuous linear equivalence `T`,
`λ_i(T K, L) ≤ (1 + ‖T⁻¹ - I‖_{op_K}) * λ_i(K, L)`. -/
theorem successiveMin_map_le_one_add_mul {K : ConvexBody E}
    (hK : 0 ∈ interior (K : Set E)) (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (T : E ≃L[ℝ] E) (i : Fin (Module.finrank ℝ E)) :
    ZLattice.successiveMin L (K.map (T : E →L[ℝ] E)) i ≤
      (1 + bodyOpNorm K ((T.symm : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E)) *
        ZLattice.successiveMin L K i := by
  set ε' := bodyOpNorm K ((T.symm : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E)
  have hε' : 0 ≤ ε' := bodyOpNorm_nonneg hK _
  have hpos : 0 < 1 + ε' := by linarith
  have hsub : K ≤ (1 + ε') • K.map (T : E →L[ℝ] E) := by
    have h1 := map_convexBody_le_one_add_smul hK (T.symm : E →L[ℝ] E)
    intro x hx
    have hmem : (T.symm : E →L[ℝ] E) x ∈ K.map (T.symm : E →L[ℝ] E) :=
      (ConvexBody.mem_map).2 ⟨x, hx, rfl⟩
    have hTx : (T.symm : E →L[ℝ] E) x ∈ (1 + ε') • K := h1 hmem
    rw [← SetLike.mem_coe, ConvexBody.coe_smul, Set.mem_smul_set] at hTx ⊢
    obtain ⟨y, hyK, hy⟩ := hTx
    refine ⟨(T : E →L[ℝ] E) y, (ConvexBody.mem_map).2 ⟨y, hyK, rfl⟩, ?_⟩
    calc
      (1 + ε') • (T : E →L[ℝ] E) y = (T : E →L[ℝ] E) ((1 + ε') • y) :=
        (map_smul (T : E →L[ℝ] E) (1 + ε') y).symm
      _ = (T : E →L[ℝ] E) ((T.symm : E →L[ℝ] E) x) := by rw [hy]
      _ = x := T.apply_symm_apply x
  have hanti := ZLattice.successiveMin_antitone_body L hK hsub i
  rw [ZLattice.successiveMin_smul L (K.map (T : E →L[ℝ] E)) hpos i, div_le_iff₀ hpos,
    mul_comm] at hanti
  exact hanti

end GeneralSpace

/-- **Continuity of Successive Minima**: for any convex body `K` with `0 ∈ interior K` in `ℝ^d`
and any invertible continuous linear map
`T : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)`,
letting `ε = ‖T - I‖_{op_K}` and `ε' = ‖T⁻¹ - I‖_{op_K}`,
`(1 + ε)⁻¹ λ_i(K, ℤ^d) ≤ λ_i(T K, ℤ^d) ≤ (1 + ε') λ_i(K, ℤ^d)`. -/
theorem successiveMin_stdLattice_map_bounds {d : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    (hK : 0 ∈ interior (K : Set (EuclideanSpace ℝ (Fin d))))
    (T : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) :
    1 / (1 + bodyOpNorm K ((T : _ →L[ℝ] _) - ContinuousLinearMap.id ℝ _)) *
        ZLattice.successiveMin (stdLattice d) K i ≤
      ZLattice.successiveMin (stdLattice d) (K.map (T : _ →L[ℝ] _)) i ∧
    ZLattice.successiveMin (stdLattice d) (K.map (T : _ →L[ℝ] _)) i ≤
      (1 + bodyOpNorm K ((T.symm : _ →L[ℝ] _) - ContinuousLinearMap.id ℝ _)) *
        ZLattice.successiveMin (stdLattice d) K i :=
  ⟨one_div_one_add_mul_successiveMin_le_map hK (stdLattice d) T i,
   successiveMin_map_le_one_add_mul hK (stdLattice d) T i⟩

/-! ### Counterexample to the Transposed Perturbation Bounds in Eq. (2) -/

/-- Explicit 1-dimensional counterexample (`d = 1`, `K = [-1, 1]`, `T = 2I`) showing that `K`
satisfies the standing hypotheses (`0 ∈ interior K` and central symmetry) while the transposed
lower bound `(1 + ε')⁻¹ λ_0(K, ℤ) ≤ λ_0(T K, ℤ)` printed in Eq. (2) of `arXiv:2603.00007v2`
fails (`2 / 3 > 1 / 2`). -/
theorem lemma2_transposed_counterexample :
    let α : Fin 1 → ℝ := fun _ ↦ 1
    let hα : ∀ i : Fin 1, 0 < α i := fun _ ↦ zero_lt_one
    let K : ConvexBody (EuclideanSpace ℝ (Fin 1)) := axisBox α hα
    let T : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      ContinuousLinearEquiv.equivOfInverse
        ((2 : ℝ) • ContinuousLinearMap.id ℝ _)
        ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ _)
        (fun x ↦ by simp)
        (fun x ↦ by simp)
    let i₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))) :=
      ⟨0, by simp⟩
    0 ∈ interior (K : Set (EuclideanSpace ℝ (Fin 1))) ∧
    (∀ x ∈ K, -x ∈ K) ∧
    ¬ (1 / (1 + bodyOpNorm K ((T.symm : _ →L[ℝ] _) - ContinuousLinearMap.id ℝ _)) *
        ZLattice.successiveMin (stdLattice 1) K i₀ ≤
      ZLattice.successiveMin (stdLattice 1) (K.map (T : _ →L[ℝ] _)) i₀) := by
  intro α hα K T i₀
  have hK0 : 0 ∈ interior (K : Set (EuclideanSpace ℝ (Fin 1))) := zero_mem_interior_axisBox α hα
  refine ⟨hK0, fun _ hx ↦ axisBox_symm α hα hx, ?_⟩
  have hsub : Subsingleton (Fin (i₀.1 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  have hli : LinearIndependent ℝ
      (fun _ : Fin (i₀.1 + 1) ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :=
    LinearIndependent.of_subsingleton 0 (by simp)
  have he0_mem : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈ K := by
    rw [mem_axisBox_iff]
    intro j
    fin_cases j
    simp [α]
  have he0_lat : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈ stdLattice 1 := by
    rw [mem_stdLattice_iff]
    intro j
    fin_cases j
    exact ⟨1, by simp⟩
  -- Show `λ_0(K, ℤ) = 1`.
  have hlamK : ZLattice.successiveMin (stdLattice 1) K i₀ = 1 := by
    refine le_antisymm ?_ ?_
    · refine ZLattice.successiveMin_le (t := 1) zero_le_one hli (fun _ ↦ he0_lat) fun _ ↦ ?_
      rw [one_smul]
      exact he0_mem
    · rw [ZLattice.successiveMin_def]
      refine le_csInf ⟨1, zero_le_one, fun _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
        hli, fun _ ↦ ⟨he0_lat, by rw [one_smul]; exact he0_mem⟩⟩ ?_
      rintro t ⟨ht, v, hv, hvLK⟩
      have hv0 : v 0 ≠ 0 := hv.ne_zero 0
      have hv0L : v 0 ∈ stdLattice 1 := (hvLK 0).1
      rw [mem_stdLattice_iff] at hv0L
      obtain ⟨z, hz⟩ := hv0L 0
      have hz_ne : z ≠ 0 := by
        intro hzero
        apply hv0
        ext j
        fin_cases j
        simp [hz, hzero]
      have hz_abs : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz_ne
      have hv0K := (hvLK 0).2
      rw [Set.mem_smul_set] at hv0K
      obtain ⟨y, hyK, hy⟩ := hv0K
      have hy0 : |(y 0)| ≤ 1 := (mem_axisBox_iff.1 hyK) 0
      have hcoord : v 0 0 = t * y 0 := by
        have := congr_arg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) hy
        simpa using this.symm
      have ht_ge : |(v 0 0)| ≤ t * 1 := by
        rw [hcoord, abs_mul, abs_of_nonneg ht]
        exact mul_le_mul_of_nonneg_left hy0 ht
      rw [hz] at ht_ge
      linarith
  -- Show `λ_0(T K, ℤ) ≤ 1 / 2`.
  have hlamTK : ZLattice.successiveMin (stdLattice 1) (K.map (T : _ →L[ℝ] _)) i₀ ≤ 1 / 2 := by
    refine ZLattice.successiveMin_le (t := 1 / 2) (by norm_num) hli (fun _ ↦ he0_lat) fun _ ↦ ?_
    rw [Set.mem_smul_set]
    refine ⟨EuclideanSpace.single (0 : Fin 1) (2 : ℝ), ?_, ?_⟩
    · rw [SetLike.mem_coe, ConvexBody.mem_map]
      refine ⟨EuclideanSpace.single (0 : Fin 1) (1 : ℝ), he0_mem, ?_⟩
      ext j
      fin_cases j
      simp [T]
    · ext j
      fin_cases j
      simp
  -- Show `bodyOpNorm K (T⁻¹ - I) ≤ 1 / 2`.
  have heps' : bodyOpNorm K ((T.symm : _ →L[ℝ] _) - ContinuousLinearMap.id ℝ _) ≤ 1 / 2 := by
    rw [bodyOpNorm_def]
    refine csSup_le ⟨0, ⟨0, interior_subset hK0, by simp⟩⟩ ?_
    intro _ hmem
    rw [Set.mem_image] at hmem
    obtain ⟨x, hx, rfl⟩ := hmem
    rw [gauge_axisBox_le_iff α hα (by norm_num)]
    intro j
    fin_cases j
    change |((T.symm.toContinuousLinearMap -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) x) 0| / α 0 ≤ 1 / 2
    have hx0 : |x 0| ≤ 1 := (mem_axisBox_iff.1 hx) 0
    have hact : ((T.symm.toContinuousLinearMap -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) x) 0 = -(1 / 2 : ℝ) * x 0 := by
      simp [T]
      ring
    rw [hact, abs_mul]
    have habs_half : |-(1 / 2 : ℝ)| = 1 / 2 := by norm_num
    rw [habs_half]
    simp only [α, div_one]
    linarith
  have heps'_nonneg : 0 ≤ bodyOpNorm K ((T.symm : _ →L[ℝ] _) - ContinuousLinearMap.id ℝ _) :=
    bodyOpNorm_nonneg hK0 _
  rw [hlamK, mul_one]
  have hleft : (2 / 3 : ℝ) ≤
      1 / (1 + bodyOpNorm K ((T.symm : _ →L[ℝ] _) - ContinuousLinearMap.id ℝ _)) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  linarith

/-- Explicit 1-dimensional counterexample (`d = 1`, `K = [-1, 1]`, `T = (1 / 2) I`) showing that
`K` satisfies the standing hypotheses (`0 ∈ interior K` and central symmetry) while the transposed
upper bound `λ_0(T K, ℤ) ≤ (1 + ‖T - I‖_{op_K}) λ_0(K, ℤ)` fails (`2 > 3 / 2`). -/
theorem lemma2_transposed_upper_counterexample :
    let α : Fin 1 → ℝ := fun _ ↦ 1
    let hα : ∀ i : Fin 1, 0 < α i := fun _ ↦ zero_lt_one
    let K : ConvexBody (EuclideanSpace ℝ (Fin 1)) := axisBox α hα
    let T : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      ContinuousLinearEquiv.equivOfInverse
        ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ _)
        ((2 : ℝ) • ContinuousLinearMap.id ℝ _)
        (fun x ↦ by simp)
        (fun x ↦ by simp)
    let i₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))) :=
      ⟨0, by simp⟩
    0 ∈ interior (K : Set (EuclideanSpace ℝ (Fin 1))) ∧
    (∀ x ∈ K, -x ∈ K) ∧
    ¬ (ZLattice.successiveMin (stdLattice 1) (K.map (T : _ →L[ℝ] _)) i₀ ≤
      (1 + bodyOpNorm K ((T : _ →L[ℝ] _) - ContinuousLinearMap.id ℝ _)) *
        ZLattice.successiveMin (stdLattice 1) K i₀) := by
  intro α hα K T i₀
  have hK0 : 0 ∈ interior (K : Set (EuclideanSpace ℝ (Fin 1))) := zero_mem_interior_axisBox α hα
  refine ⟨hK0, fun _ hx ↦ axisBox_symm α hα hx, ?_⟩
  have hsub : Subsingleton (Fin (i₀.1 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  have hli : LinearIndependent ℝ
      (fun _ : Fin (i₀.1 + 1) ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :=
    LinearIndependent.of_subsingleton 0 (by simp)
  have he0_mem : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈ K := by
    rw [mem_axisBox_iff]
    intro j
    fin_cases j
    simp [α]
  have he0_lat : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈ stdLattice 1 := by
    rw [mem_stdLattice_iff]
    intro j
    fin_cases j
    exact ⟨1, by simp⟩
  -- Show `λ_0(K, ℤ) ≤ 1`.
  have hlamK_le : ZLattice.successiveMin (stdLattice 1) K i₀ ≤ 1 := by
    refine ZLattice.successiveMin_le (t := 1) zero_le_one hli (fun _ ↦ he0_lat) fun _ ↦ ?_
    rw [one_smul]
    exact he0_mem
  have hlamK_nonneg : 0 ≤ ZLattice.successiveMin (stdLattice 1) K i₀ :=
    (ZLattice.successiveMin_pos (stdLattice 1) hK0 i₀).le
  -- Show `2 ≤ λ_0(T K, ℤ)`.
  have hlamTK_ge : (2 : ℝ) ≤ ZLattice.successiveMin (stdLattice 1) (K.map (T : _ →L[ℝ] _)) i₀ := by
    rw [ZLattice.successiveMin_def]
    refine le_csInf ⟨2, by norm_num, fun _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
      hli, fun _ ↦ ⟨he0_lat, ?_⟩⟩ ?_
    · rw [Set.mem_smul_set]
      refine ⟨EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ), ?_, ?_⟩
      · rw [SetLike.mem_coe, ConvexBody.mem_map]
        refine ⟨EuclideanSpace.single (0 : Fin 1) (1 : ℝ), he0_mem, ?_⟩
        ext j
        fin_cases j
        simp [T]
      · ext j
        fin_cases j
        simp
    · rintro t ⟨ht, v, hv, hvLK⟩
      have hv0 : v 0 ≠ 0 := hv.ne_zero 0
      have hv0L : v 0 ∈ stdLattice 1 := (hvLK 0).1
      rw [mem_stdLattice_iff] at hv0L
      obtain ⟨z, hz⟩ := hv0L 0
      have hz_ne : z ≠ 0 := by
        intro hzero
        apply hv0
        ext j
        fin_cases j
        simp [hz, hzero]
      have hz_abs : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz_ne
      have hv0TK := (hvLK 0).2
      rw [Set.mem_smul_set] at hv0TK
      obtain ⟨w, hwTK, hw⟩ := hv0TK
      rw [SetLike.mem_coe, ConvexBody.mem_map] at hwTK
      obtain ⟨y, hyK, rfl⟩ := hwTK
      have hy0 : |y 0| ≤ 1 := (mem_axisBox_iff.1 hyK) 0
      have hcoord : v 0 0 = t * ((1 / 2 : ℝ) * y 0) := by
        have := congr_arg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) hw
        simpa [T] using this.symm
      have ht_ge : |v 0 0| ≤ t * (1 / 2) := by
        rw [hcoord, abs_mul, abs_mul, abs_of_nonneg ht, abs_of_nonneg (by norm_num : (0 : ℝ) ≤
          1 / 2)]
        have : (1 / 2 : ℝ) * |y 0| ≤ 1 / 2 := by linarith
        exact mul_le_mul_of_nonneg_left this ht
      rw [hz] at ht_ge
      linarith
  -- Show `bodyOpNorm K (T - I) ≤ 1 / 2`.
  have heps : bodyOpNorm K ((T : _ →L[ℝ] _) - ContinuousLinearMap.id ℝ _) ≤ 1 / 2 := by
    rw [bodyOpNorm_def]
    refine csSup_le ⟨0, ⟨0, interior_subset hK0, by simp⟩⟩ ?_
    intro _ hmem
    rw [Set.mem_image] at hmem
    obtain ⟨x, hx, rfl⟩ := hmem
    rw [gauge_axisBox_le_iff α hα (by norm_num)]
    intro j
    fin_cases j
    change |((T.toContinuousLinearMap -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) x) 0| / α 0 ≤ 1 / 2
    have hx0 : |x 0| ≤ 1 := (mem_axisBox_iff.1 hx) 0
    have hact : ((T.toContinuousLinearMap -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) x) 0 = -(1 / 2 : ℝ) * x 0 := by
      simp [T]
      ring
    rw [hact, abs_mul]
    have habs_half : |-(1 / 2 : ℝ)| = 1 / 2 := by norm_num
    rw [habs_half]
    simp only [α, div_one]
    linarith
  have heps_nonneg : 0 ≤ bodyOpNorm K ((T : _ →L[ℝ] _) - ContinuousLinearMap.id ℝ _) :=
    bodyOpNorm_nonneg hK0 _
  have hright :
      (1 + bodyOpNorm K ((T : _ →L[ℝ] _) - ContinuousLinearMap.id ℝ _)) *
        ZLattice.successiveMin (stdLattice 1) K i₀ ≤ 3 / 2 := by
    nlinarith
  linarith

/-! ### Non-Vacuity Witness -/

/-- Non-degenerate 2-dimensional non-vacuity witness for `successiveMin_stdLattice_map_bounds`
on the asymmetric box `K = [-2, 2] × [-1, 1]` and linear dilation `T = 2I`. -/
theorem successiveMin_stdLattice_map_bounds_nonvacuous :
    let α : Fin 2 → ℝ := ![2, 1]
    let hα : ∀ i : Fin 2, 0 < α i := fun i ↦ by fin_cases i <;> norm_num [α]
    let K : ConvexBody (EuclideanSpace ℝ (Fin 2)) := axisBox α hα
    let T : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearEquiv.equivOfInverse
        ((2 : ℝ) • ContinuousLinearMap.id ℝ _)
        ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ _)
        (fun x ↦ by simp)
        (fun x ↦ by simp)
    0 ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2))) ∧
    (∀ x ∈ K, -x ∈ K) ∧
    ∀ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))),
      1 / (1 + bodyOpNorm K ((T : _ →L[ℝ] _) - ContinuousLinearMap.id ℝ _)) *
          ZLattice.successiveMin (stdLattice 2) K i ≤
        ZLattice.successiveMin (stdLattice 2) (K.map (T : _ →L[ℝ] _)) i ∧
      ZLattice.successiveMin (stdLattice 2) (K.map (T : _ →L[ℝ] _)) i ≤
        (1 + bodyOpNorm K ((T.symm : _ →L[ℝ] _) - ContinuousLinearMap.id ℝ _)) *
          ZLattice.successiveMin (stdLattice 2) K i := by
  intro α hα K T
  have hK0 : 0 ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2))) :=
    zero_mem_interior_axisBox α hα
  exact ⟨hK0, fun _ hx ↦ axisBox_symm α hα hx,
    fun i ↦ successiveMin_stdLattice_map_bounds hK0 T i⟩

end Papers.arxiv_2603_00007
