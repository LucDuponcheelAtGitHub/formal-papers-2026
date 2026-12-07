module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Cote, Andy Sun, "On Locational Marginal
   Emissions in Electricity Markets: A Two-Layered Dispatch Mechanism and Its Fundamental
   Theorems", arXiv:2603.19530v1, https://arxiv.org/abs/2603.19530v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19530.FundamentalTheorems
public import Papers.arxiv_2603_19530.SensitivityAndEquivalence
public import Papers.arxiv_2603_19530.StorageTheorems

/-!
# Worked Examples, Non-Vacuity Witnesses, and Counterexamples for `arXiv:2603.19530v1`

Formalization of the worked illustrative examples and non-vacuity witnesses from
`arXiv:2603.19530v1` (*On Locational Marginal Emissions in Electricity Markets: A Two-Layered
Dispatch Mechanism and Its Fundamental Theorems*), together with compiling counterexamples
supporting the source discrepancies:

1. **Three-Generator Copper-Plate Emissions Function**:
   exact piecewise-affine nodal emissions on `[0, 1]`, `[1, 2]`, `[2, 3]`, non-convexity,
   non-concavity, and non-differentiability at `1` and `2`.
2. **Two-Bus Transmission- and Capacity-Constrained Examples**: exact optimal dispatches, LMEs,
SCIs, carbon accounts, and joint
   non-vacuity of `carbon_footprint_theorem`, `second_fundamental_theorem_lme`,
   `first_fundamental_theorem_lme`, and `hasDerivAt_nodalEmissions_eq_ruiz_of_nondegenerate_ptdf`.
3. **Two-Period Two-Bus Storage Examples**:
   emissions reduction (`250 → 200`), LME equalization (`![1, 1]`), and joint non-vacuity of the
   storage Carbon Footprint and First/Second Fundamental Theorems.
4. **Formalization-Note Counterexamples**: missing line-congestion complementarity, Combined dual
   ray non-uniqueness, transposed Ruiz PTDF matrix (Section 2.1 / Section 2.3 Corollary 2),
   `\pi_D \ge 0` sign violation in Appendix D Eq. (Combined LP Dual), degenerate Freund LP kink,
   and `p_o`/`p_E` sign inconsistency in Appendix B Eq. (Combined Storage Dual).

## Main declarations

- `Papers.arxiv_2603_19530.threeGenCopperPlateNet`,
  `Papers.arxiv_2603_19530.threeGen_nodalEmissions_Icc_zero_one`,
  `Papers.arxiv_2603_19530.threeGen_nodalEmissions_Icc_one_two`,
  `Papers.arxiv_2603_19530.threeGen_nodalEmissions_Icc_two_three`,
  `Papers.arxiv_2603_19530.threeGen_nodalEmissions_not_convexOn`,
  `Papers.arxiv_2603_19530.threeGen_nodalEmissions_not_concaveOn`,
  `Papers.arxiv_2603_19530.threeGen_nodalEmissions_not_differentiableAt_one`,
  `Papers.arxiv_2603_19530.threeGen_nodalEmissions_not_differentiableAt_two`.
- `Papers.arxiv_2603_19530.twoBusNet`, `Papers.arxiv_2603_19530.twoBusPTDF`,
  `Papers.arxiv_2603_19530.twoBusPTDF_isPTDFMatrix`,
  `Papers.arxiv_2603_19530.twoBus_transmission_example`,
  `Papers.arxiv_2603_19530.twoBus_transmission_nonvacuity`,
  `Papers.arxiv_2603_19530.twoBus_capacity_example`.
- `Papers.arxiv_2603_19530.twoBusStorageNet`,
  `Papers.arxiv_2603_19530.twoBus_noStorage_example`,
  `Papers.arxiv_2603_19530.twoBus_withStorage_example`.
- `Papers.arxiv_2603_19530.counterexample_lmp_fft_without_line_complementarity`,
  `Papers.arxiv_2603_19530.counterexample_lme_fft_without_line_complementarity`,
  `Papers.arxiv_2603_19530.counterexample_stor_fft_without_line_complementarity`,
  `Papers.arxiv_2603_19530.counterexample_combined_dual_never_unique`,
  `Papers.arxiv_2603_19530.twoBus_combinedDualOptimal_not_unique`,
  `Papers.arxiv_2603_19530.counterexample_ruiz_ptdf_transpose`,
  `Papers.arxiv_2603_19530.counterexample_combined_lp_dual_sign`,
  `Papers.arxiv_2603_19530.counterexample_freund_kink_not_differentiableAt`,
  `Papers.arxiv_2603_19530.counterexample_storage_combined_dual_sign`.

## Source correspondence

- `managment_science_paper.tex` (`arXiv:2603.19530v1`):
  Figure 1 (`emission_function.tex`), Figure 2 (`twobus_transmission.tex`),
  Figure 3 (`twobus_capacity.tex`), Figure 4 (`twobus_no_storage.tex`),
  Figure 5 (`twobus_storage.tex`), Section 2.1 / Section 2.3 Corollary 2 Ruiz PTDF matrix,
  Appendix B Eq. (Combined Storage Dual), and Appendix D Eq. (Combined LP Dual).

## Formalization Notes

- Supplies explicit intended-domain counterexamples for Items 1–6 and multi-period storage
  non-vacuity witnesses for Item 7 in `README.md#formalization-notes` for `arXiv:2603.19530v1`.
-/

open Filter Set
open scoped Matrix BigOperators Topology

namespace Papers.arxiv_2603_19530

public section

/-! ### Local Helpers for Zero-`p_o` Dual Lifting and Block Matrix Inversion -/

section LocalHelpers

private lemma isUnit_det_of_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (h : A * B = 1) : IsUnit A.det :=
  isUnit_iff_exists_inv.mpr ⟨B.det, by rw [← Matrix.det_mul, h, Matrix.det_one]⟩

private lemma unitSum_mul_eq_one {K : Type*} [Fintype K] [DecidableEq K] (k0 : K)
    (hk : ∀ k : K, k = k0) {A B : Matrix (Unit ⊕ K) (Unit ⊕ K) ℝ}
    (h00 : A (.inl ()) (.inl ()) * B (.inl ()) (.inl ()) +
      A (.inl ()) (.inr k0) * B (.inr k0) (.inl ()) = 1)
    (h01 : A (.inl ()) (.inl ()) * B (.inl ()) (.inr k0) +
      A (.inl ()) (.inr k0) * B (.inr k0) (.inr k0) = 0)
    (h10 : A (.inr k0) (.inl ()) * B (.inl ()) (.inl ()) +
      A (.inr k0) (.inr k0) * B (.inr k0) (.inl ()) = 0)
    (h11 : A (.inr k0) (.inl ()) * B (.inl ()) (.inr k0) +
      A (.inr k0) (.inr k0) * B (.inr k0) (.inr k0) = 1) :
    A * B = 1 := by
  have hsumK : ∀ f : K → ℝ, ∑ k : K, f k = f k0 := fun f ↦
    Fintype.sum_eq_single k0 fun k hne ↦ absurd (hk k) hne
  ext r c
  cases r with
  | inl u =>
    cases u; cases c with
    | inl v =>
      cases v; rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique, hsumK]
      simpa only [Matrix.one_apply_eq] using h00
    | inr c =>
      rw [hk c, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique, hsumK]
      simpa only [Matrix.one_apply_ne (Sum.inl_ne_inr)] using h01
  | inr r =>
    rw [hk r]; cases c with
    | inl v =>
      cases v; rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique, hsumK]
      simpa only [Matrix.one_apply_ne (Sum.inr_ne_inl)] using h10
    | inr c =>
      rw [hk c, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique, hsumK]
      simpa only [Matrix.one_apply_eq] using h11

private lemma combinedDualFeasible_of_dcopfDual {N G L : Type*} [Fintype G] [Fintype L]
    [DecidableEq N] {net net' : GridNetwork N G L} {load : N → ℝ} {d : DCOPFDual N G L}
    (hgb : net.genBus = net'.genBus) (hlf : net.lineFrom = net'.lineFrom)
    (hlt : net.lineTo = net'.lineTo) (had : net.admittance = net'.admittance)
    (hsig : net.sigma = net'.cost) (hd : DCOPFDualFeasible net' d) :
    CombinedDualFeasible net load
      ⟨fun l ↦ -d.z l, d.pi, d.rhoPos, d.rhoNeg, d.gammaPos, d.gammaNeg,
        0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩ := by
  rw [dcopfDualFeasible_iff] at hd
  rcases hd with ⟨hgd, hld, htd, hrp, hrn, hgp, hgn⟩
  rw [combinedDualFeasible_iff]
  refine ⟨fun g ↦ ?_, fun l ↦ ?_, fun i ↦ ?_, fun _ ↦ by simp, fun _ ↦ by simp,
    hrp, hrn, hgp, hgn, le_rfl, fun _ ↦ by simp, fun _ ↦ by simp,
    fun _ ↦ by simp, fun _ ↦ by simp⟩
  · simp only [hgb, hsig, zero_mul, sub_zero]; linarith [hgd g]
  · simp only [hlf, hlt]; linarith [hld l]
  · simp only [hlf, hlt, had, mul_neg, Finset.sum_neg_distrib]; linarith [htd i]

private lemma storageCombinedDualFeasible_of_dual {N G L S : Type*} {H : ℕ}
    [Fintype G] [Fintype L] [Fintype S] [DecidableEq N]
    {net net' : StorageGridNetwork N G L S H} {load : N → Fin H → ℝ}
    {d : StorageDCOPFDual N G L S H}
    (hgb : net.genBus = net'.genBus) (hlf : net.lineFrom = net'.lineFrom)
    (hlt : net.lineTo = net'.lineTo) (had : net.admittance = net'.admittance)
    (hsb : net.storBus = net'.storBus) (heta : net.eta = net'.eta)
    (hsig : net.sigma = net'.cost) (hd : StorageDCOPFDualFeasible net' d) :
    StorageCombinedDualFeasible net load
      ⟨fun l t ↦ -d.z l t, d.pi, d.rhoPos, d.rhoNeg, d.gammaPos, d.gammaNeg,
        d.alpha, d.betaPos, d.betaNeg, d.tauPos, d.tauNeg,
        0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0⟩ := by
  rw [storageDCOPFDualFeasible_iff] at hd
  rcases hd with ⟨hgd, hld, htd, hch, hdis, hsoc, hrp, hrn, hgp, hgn, hbp, hbn, htp, htn⟩
  rw [storageCombinedDualFeasible_iff]
  refine ⟨fun g t ↦ ?_, fun l t ↦ ?_, fun i t ↦ ?_, fun s t ↦ ?_, fun s t ↦ ?_, hsoc,
    fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ ↦ rfl, fun _ _ ↦ by simp,
    hrp, hrn, hgp, hgn, hbp, hbn, htp, htn, le_rfl,
    fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp,
    fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩
  · simp only [hgb, hsig, zero_mul, sub_zero]; linarith [hgd g t]
  · simp only [hlf, hlt]; linarith [hld l t]
  · simp only [hlf, hlt, had, mul_neg, Finset.sum_neg_distrib]; linarith [htd i t]
  · simpa only [hsb, heta] using hch s t
  · simpa only [hsb, heta] using hdis s t

end LocalHelpers

/-! ### Part 1.1: Non-Convex, Non-Concave, Non-Differentiable Emissions (`Figure 1`) -/

section ThreeGenCopperPlate

/-- Single-node, three-generator copper-plate network (`Figure 1`, `emission_function.tex`):
renewable (`0`: `c = 0, σ = 0`), coal (`1`: `c = 1, σ = 2`), and natural gas (`2`:
`c = 2, σ = 1/2`), each with dispatch bounds `[0, 1]`. -/
noncomputable def threeGenCopperPlateNet : GridNetwork (Fin 1) (Fin 3) Empty where
  genBus _ := 0
  lineFrom := Empty.elim
  lineTo := Empty.elim
  admittance := Empty.elim
  fMax := Empty.elim
  pMin _ := 0
  pMax _ := 1
  cost := ![0, 1, 2]
  sigma := ![0, 2, (1 : ℝ) / 2]

private lemma threeGen_feasible_iff (α : ℝ) (x : DCOPFPrimal (Fin 1) (Fin 3) Empty) :
    DCOPFFeasible threeGenCopperPlateNet
        ((fun _ : Fin 1 ↦ (0 : ℝ)) + α • (Pi.single (0 : Fin 1) (1 : ℝ) : Fin 1 → ℝ)) x ↔
      (x.gen 0 + x.gen 1 + x.gen 2 = α ∧
        (0 ≤ x.gen 0 ∧ x.gen 0 ≤ 1) ∧
        (0 ≤ x.gen 1 ∧ x.gen 1 ≤ 1) ∧
        (0 ≤ x.gen 2 ∧ x.gen 2 ≤ 1)) := by
  rw [dcopfFeasible_iff]
  have h0 (p : Empty → Prop) [DecidablePred p] : (∑ l : Empty with p l, x.flow l) = 0 :=
    Finset.sum_eq_zero fun l _ ↦ l.elim
  simp_rw [h0, sub_zero, add_zero]
  simp only [threeGenCopperPlateNet, Fin.forall_fin_one, IsEmpty.forall_iff, true_and,
    Finset.filter_true_of_mem, Finset.mem_univ, implies_true, Fin.sum_univ_three,
    Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, zero_add]
  constructor
  · rintro ⟨hfb, hu, hl⟩
    exact ⟨by linarith, ⟨hl 0, hu 0⟩, ⟨hl 1, hu 1⟩, ⟨hl 2, hu 2⟩⟩
  · rintro ⟨hfb, ⟨h0l, h0u⟩, ⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
    refine ⟨by linarith, fun g ↦ ?_, fun g ↦ ?_⟩ <;> fin_cases g <;> assumption

private lemma threeGen_cost_eq (x : DCOPFPrimal (Fin 1) (Fin 3) Empty) :
    dcopfCost threeGenCopperPlateNet x = x.gen 1 + 2 * x.gen 2 := by
  rw [dcopfCost_def, Fin.sum_univ_three]; simp [threeGenCopperPlateNet]

private lemma threeGen_emissions_eq (x : DCOPFPrimal (Fin 1) (Fin 3) Empty) :
    dcopfEmissions threeGenCopperPlateNet x = 2 * x.gen 1 + (1 / 2) * x.gen 2 := by
  rw [dcopfEmissions_def, Fin.sum_univ_three]; simp [threeGenCopperPlateNet]

private def mkThreeGenPrimal (a b c : ℝ) : DCOPFPrimal (Fin 1) (Fin 3) Empty where
  gen | 0 => a | 1 => b | 2 => c
  flow := Empty.elim
  angle _ := 0

private lemma threeGen_nodalEmissions_of_lex {α a b c : ℝ}
    (hsum : a + b + c = α) (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1)
    (hcost : ∀ a' b' c' : ℝ, a' + b' + c' = α → (0 ≤ a' ∧ a' ≤ 1) → (0 ≤ b' ∧ b' ≤ 1) →
      (0 ≤ c' ∧ c' ≤ 1) → b + 2 * c ≤ b' + 2 * c')
    (hem : ∀ a' b' c' : ℝ, a' + b' + c' = α → (0 ≤ a' ∧ a' ≤ 1) → (0 ≤ b' ∧ b' ≤ 1) →
      (0 ≤ c' ∧ c' ≤ 1) → b' + 2 * c' ≤ b + 2 * c →
      2 * b + (1 / 2) * c ≤ 2 * b' + (1 / 2) * c') :
    nodalEmissions threeGenCopperPlateNet (fun _ ↦ 0) 0 α = 2 * b + (1 / 2) * c := by
  let x := mkThreeGenPrimal a b c
  have hx_feas : DCOPFFeasible threeGenCopperPlateNet
      ((fun _ : Fin 1 ↦ (0 : ℝ)) + α • Pi.single (0 : Fin 1) (1 : ℝ)) x :=
    (threeGen_feasible_iff α x).mpr ⟨hsum, ha, hb, hc⟩
  have hx_lex : LexDCOPFOptimal threeGenCopperPlateNet
      ((fun _ : Fin 1 ↦ (0 : ℝ)) + α • Pi.single (0 : Fin 1) (1 : ℝ)) x := by
    rw [lexDCOPFOptimal_iff, dcopfOptimal_iff]
    refine ⟨⟨hx_feas, fun x' hx' ↦ ?_⟩, fun x' hx' ↦ ?_⟩
    · have hf := (threeGen_feasible_iff α x').mp hx'
      rw [threeGen_cost_eq, threeGen_cost_eq]
      exact hcost _ _ _ hf.1 hf.2.1 hf.2.2.1 hf.2.2.2
    · rw [dcopfOptimal_iff] at hx'
      have hle := hx'.2 x hx_feas
      have hf := (threeGen_feasible_iff α x').mp hx'.1
      rw [threeGen_cost_eq, threeGen_cost_eq] at hle
      rw [threeGen_emissions_eq, threeGen_emissions_eq]
      exact hem _ _ _ hf.1 hf.2.1 hf.2.2.1 hf.2.2.2 hle
  rw [nodalEmissions_def, emissionsValue_eq_of_lexOptimal hx_lex, threeGen_emissions_eq]
  rfl

/-- On `α ∈ [0, 1]`, the renewable generator is marginal and `nodalEmissions` is identically `0`
(Segment 1 of `emission_function.tex`: `(0, 0) → (1, 0)`). -/
theorem threeGen_nodalEmissions_Icc_zero_one {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    nodalEmissions threeGenCopperPlateNet (fun _ ↦ 0) 0 α = 0 := by
  simpa using threeGen_nodalEmissions_of_lex (α := α) (a := α) (b := 0) (c := 0)
    (by ring) hα ⟨le_rfl, by norm_num⟩ ⟨le_rfl, by norm_num⟩
    (fun _ _ _ _ _ hb' hc' ↦ by linarith [hb'.1, hc'.1])
    (fun _ _ _ _ _ hb' hc' _ ↦ by linarith [hb'.1, hc'.1])

/-- On `α ∈ [1, 2]`, the coal generator is marginal and `nodalEmissions` equals `2 * (α - 1)`
(Segment 2 of `emission_function.tex`: `(1, 0) → (2, 2)`). -/
theorem threeGen_nodalEmissions_Icc_one_two {α : ℝ} (hα : α ∈ Set.Icc (1 : ℝ) 2) :
    nodalEmissions threeGenCopperPlateNet (fun _ ↦ 0) 0 α = 2 * (α - 1) := by
  simpa using threeGen_nodalEmissions_of_lex (α := α) (a := 1) (b := α - 1) (c := 0)
    (by ring) ⟨by norm_num, le_rfl⟩ ⟨by linarith [hα.1], by linarith [hα.2]⟩ ⟨le_rfl, by norm_num⟩
    (fun _ _ _ hsum ha' _ hc' ↦ by linarith [ha'.2, hc'.1])
    (fun _ _ _ hsum ha' _ hc' hle ↦ by linarith [ha'.2, hc'.1])

/-- On `α ∈ [2, 3]`, the natural-gas generator is marginal and `nodalEmissions` equals
`2 + (1 / 2) * (α - 2)` (Segment 3 of `emission_function.tex`: `(2, 2) → (3, 2.5)`). -/
theorem threeGen_nodalEmissions_Icc_two_three {α : ℝ} (hα : α ∈ Set.Icc (2 : ℝ) 3) :
    nodalEmissions threeGenCopperPlateNet (fun _ ↦ 0) 0 α = 2 + (1 / 2) * (α - 2) := by
  simpa using threeGen_nodalEmissions_of_lex (α := α) (a := 1) (b := 1) (c := α - 2)
    (by ring) ⟨by norm_num, le_rfl⟩ ⟨by norm_num, le_rfl⟩ ⟨by linarith [hα.1], by linarith [hα.2]⟩
    (fun _ _ _ hsum ha' hb' _ ↦ by linarith [ha'.2, hb'.2])
    (fun _ _ _ hsum ha' hb' _ hle ↦ by linarith [ha'.2, hb'.2])

/-- The nodal emissions function of `threeGenCopperPlateNet` is not convex on `[0, 3]`
(`f(2) = 2 > 5/4 = (f(1) + f(3))/2`). -/
theorem threeGen_nodalEmissions_not_convexOn :
    ¬ ConvexOn ℝ (Set.Icc (0 : ℝ) 3) (nodalEmissions threeGenCopperPlateNet (fun _ ↦ 0) 0) := by
  intro hc
  have h1 := threeGen_nodalEmissions_Icc_zero_one ⟨by norm_num, le_rfl⟩
  have h2 : nodalEmissions threeGenCopperPlateNet (fun _ ↦ 0) 0 2 = 2 := by
    rw [threeGen_nodalEmissions_Icc_one_two ⟨by norm_num, le_rfl⟩]; norm_num
  have h3 : nodalEmissions threeGenCopperPlateNet (fun _ ↦ 0) 0 3 = 5 / 2 := by
    rw [threeGen_nodalEmissions_Icc_two_three ⟨by norm_num, le_rfl⟩]; norm_num
  have hineq := hc.2 (⟨by norm_num, by norm_num⟩ : (1 : ℝ) ∈ Set.Icc 0 3)
    (⟨by norm_num, le_rfl⟩ : (3 : ℝ) ∈ Set.Icc 0 3)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • (1 : ℝ) + (1 / 2 : ℝ) • (3 : ℝ) = 2 := by norm_num
  rw [hmid, h1, h2, h3] at hineq; norm_num at hineq

/-- The nodal emissions function of `threeGenCopperPlateNet` is not concave on `[0, 3]`
(`f(1) = 0 < 1 = (f(0) + f(2))/2`). -/
theorem threeGen_nodalEmissions_not_concaveOn :
    ¬ ConcaveOn ℝ (Set.Icc (0 : ℝ) 3) (nodalEmissions threeGenCopperPlateNet (fun _ ↦ 0) 0) := by
  intro hc
  have h0 := threeGen_nodalEmissions_Icc_zero_one ⟨le_rfl, by norm_num⟩
  have h1 := threeGen_nodalEmissions_Icc_zero_one ⟨by norm_num, le_rfl⟩
  have h2 : nodalEmissions threeGenCopperPlateNet (fun _ ↦ 0) 0 2 = 2 := by
    rw [threeGen_nodalEmissions_Icc_one_two ⟨by norm_num, le_rfl⟩]; norm_num
  have hineq := hc.2 (⟨le_rfl, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc 0 3)
    (⟨by norm_num, by norm_num⟩ : (2 : ℝ) ∈ Set.Icc 0 3)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (2 : ℝ) = 1 := by norm_num
  rw [hmid, h0, h1, h2] at hineq; norm_num at hineq

/-- The nodal emissions function of `threeGenCopperPlateNet` is not differentiable at the
renewable-to-coal breakpoint `α = 1` (left derivative `0`, right derivative `2`). -/
theorem threeGen_nodalEmissions_not_differentiableAt_one :
    ¬ DifferentiableAt ℝ (nodalEmissions threeGenCopperPlateNet (fun _ ↦ 0) 0) 1 := by
  intro hd
  have hL : HasDerivWithinAt (nodalEmissions threeGenCopperPlateNet (fun _ ↦ 0) 0) 0
      (Set.Icc 0 1) 1 :=
    (hasDerivWithinAt_const 1 (Set.Icc (0 : ℝ) 1) (0 : ℝ)).congr
      (fun _ hα ↦ threeGen_nodalEmissions_Icc_zero_one hα)
      (threeGen_nodalEmissions_Icc_zero_one ⟨by norm_num, le_rfl⟩)
  have hR_base : HasDerivWithinAt (fun α : ℝ ↦ 2 * (α - 1)) 2 (Set.Icc 1 2) 1 := by
    simpa using ((hasDerivWithinAt_id (1 : ℝ) (Set.Icc 1 2)).sub_const 1).const_mul (2 : ℝ)
  have hR : HasDerivWithinAt (nodalEmissions threeGenCopperPlateNet (fun _ ↦ 0) 0) 2
      (Set.Icc 1 2) 1 :=
    hR_base.congr (fun _ hα ↦ threeGen_nodalEmissions_Icc_one_two hα)
      (threeGen_nodalEmissions_Icc_one_two ⟨le_rfl, by norm_num⟩)
  have hdL := (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) 1 ⟨by norm_num, le_rfl⟩).eq_deriv _
    hd.hasDerivAt.hasDerivWithinAt hL
  have hdR := (uniqueDiffOn_Icc (by norm_num : (1 : ℝ) < 2) 1 ⟨le_rfl, by norm_num⟩).eq_deriv _
    hd.hasDerivAt.hasDerivWithinAt hR
  linarith

/-- The nodal emissions function of `threeGenCopperPlateNet` is not differentiable at the
coal-to-gas breakpoint `α = 2` (left derivative `2`, right derivative `1/2`). -/
theorem threeGen_nodalEmissions_not_differentiableAt_two :
    ¬ DifferentiableAt ℝ (nodalEmissions threeGenCopperPlateNet (fun _ ↦ 0) 0) 2 := by
  intro hd
  have hL_base : HasDerivWithinAt (fun α : ℝ ↦ 2 * (α - 1)) 2 (Set.Icc 1 2) 2 := by
    simpa using ((hasDerivWithinAt_id (2 : ℝ) (Set.Icc 1 2)).sub_const 1).const_mul (2 : ℝ)
  have hL : HasDerivWithinAt (nodalEmissions threeGenCopperPlateNet (fun _ ↦ 0) 0) 2
      (Set.Icc 1 2) 2 :=
    hL_base.congr (fun _ hα ↦ threeGen_nodalEmissions_Icc_one_two hα)
      (threeGen_nodalEmissions_Icc_one_two ⟨by norm_num, le_rfl⟩)
  have hR_base : HasDerivWithinAt (fun α : ℝ ↦ 2 + (1 / 2) * (α - 2)) (1 / 2)
      (Set.Icc 2 3) 2 := by
    simpa using
      (((hasDerivWithinAt_id (2 : ℝ) (Set.Icc 2 3)).sub_const 2).const_mul (1 / 2 : ℝ)).const_add 2
  have hR : HasDerivWithinAt (nodalEmissions threeGenCopperPlateNet (fun _ ↦ 0) 0) (1 / 2)
      (Set.Icc 2 3) 2 :=
    hR_base.congr (fun _ hα ↦ threeGen_nodalEmissions_Icc_two_three hα)
      (threeGen_nodalEmissions_Icc_two_three ⟨le_rfl, by norm_num⟩)
  have hdL := (uniqueDiffOn_Icc (by norm_num : (1 : ℝ) < 2) 2 ⟨by norm_num, le_rfl⟩).eq_deriv _
    hd.hasDerivAt.hasDerivWithinAt hL
  have hdR := (uniqueDiffOn_Icc (by norm_num : (2 : ℝ) < 3) 2 ⟨le_rfl, by norm_num⟩).eq_deriv _
    hd.hasDerivAt.hasDerivWithinAt hR
  linarith

end ThreeGenCopperPlate

/-! ### Part 1.2 & 1.3: Two-Bus Examples (`Figure 2` and `Figure 3`) -/

section TwoBusExamples

/-- Two-bus benchmark grid (`Figure 2`, `Figure 3`): VRE generator 0 at Bus 0
(`c = 0, σ = 0, [0, 200]`), fossil generator 1 at Bus 1 (`c = 1, σ = 1, [0, 200]`), and one
transmission line `0 → 1` with susceptance `1` and thermal capacity `100`. -/
def twoBusNet : GridNetwork (Fin 2) (Fin 2) (Fin 1) where
  genBus := id
  lineFrom _ := 0
  lineTo _ := 1
  admittance _ := 1
  fMax _ := 100
  pMin _ := 0
  pMax _ := 200
  cost := ![0, 1]
  sigma := ![0, 1]

/-- PTDF matrix for `twoBusNet` with Bus 1 as slack: unit injection at Bus 0 induces flow `1` on
line `0 → 1`. -/
def twoBusPTDF : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ i ↦ if i = 0 then 1 else 0

/-- `twoBusPTDF` satisfies the DC power flow PTDF property `IsPTDFMatrix` on `twoBusNet`. -/
theorem twoBusPTDF_isPTDFMatrix : IsPTDFMatrix twoBusNet twoBusPTDF := by
  rw [isPTDFMatrix_iff]
  intro δ hδ
  rw [Fin.sum_univ_two] at hδ
  refine ⟨![δ 0, 0], fun l ↦ ?_, fun i ↦ ?_⟩
  · fin_cases l; simp [twoBusNet, twoBusPTDF, Matrix.mulVec, dotProduct]
  · simp_rw [Finset.sum_filter, Fin.sum_univ_one]
    fin_cases i <;> simp [twoBusNet, twoBusPTDF, Matrix.mulVec, dotProduct]
    linarith

private lemma twoBus_feasible_of {load : Fin 2 → ℝ} {x : DCOPFPrimal (Fin 2) (Fin 2) (Fin 1)}
    (hkvl : x.angle 0 - x.angle 1 - x.flow 0 = 0)
    (hfb0 : x.gen 0 - x.flow 0 - load 0 = 0) (hfb1 : x.gen 1 + x.flow 0 - load 1 = 0)
    (hf : -100 ≤ x.flow 0 ∧ x.flow 0 ≤ 100)
    (hg0 : 0 ≤ x.gen 0 ∧ x.gen 0 ≤ 200) (hg1 : 0 ≤ x.gen 1 ∧ x.gen 1 ≤ 200) :
    DCOPFFeasible twoBusNet load x := by
  rw [dcopfFeasible_iff]
  refine ⟨fun l ↦ by fin_cases l; simpa [twoBusNet] using hkvl, fun i ↦ ?_,
    fun l ↦ by fin_cases l; exact hf.2, fun l ↦ by fin_cases l; exact hf.1,
    fun g ↦ by fin_cases g; exacts [hg0.2, hg1.2],
    fun g ↦ by fin_cases g; exacts [hg0.1, hg1.1]⟩
  simp_rw [Finset.sum_filter, Fin.sum_univ_two, Fin.sum_univ_one]
  fin_cases i
  · simpa [twoBusNet] using hfb0
  · simpa [twoBusNet] using hfb1

/-- Nodal load vector for `Figure 2` (`250 MW` at Bus 1). -/
def transLoad : Fin 2 → ℝ := ![0, 250]

/-- Optimal DC-OPF primal dispatch for `Figure 2`: `P^G = ![100, 150]`, `f = ![100]`,
`θ = ![100, 0]`. -/
def transPrimal : DCOPFPrimal (Fin 2) (Fin 2) (Fin 1) := ⟨![100, 150], ![100], ![100, 0]⟩

/-- Optimal DC-OPF dual solution for `Figure 2`: `π = ![0, 1]`, `ρ⁺ = ![-1]`. -/
def transDual : DCOPFDual (Fin 2) (Fin 2) (Fin 1) :=
  ⟨fun _ ↦ 0, ![0, 1], ![-1], fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩

/-- Optimal Combined Model dual solution for `Figure 2`: `p_π = ![0, 1]`, `p^+_ρ = ![-1]`,
`p_o = 0`. -/
def transCombDual : CombinedDual (Fin 2) (Fin 2) (Fin 1) :=
  ⟨fun _ ↦ 0, ![0, 1], ![-1], fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩

private lemma transPrimal_feasible : DCOPFFeasible twoBusNet transLoad transPrimal :=
  twoBus_feasible_of (by simp [transPrimal]) (by simp [transPrimal, transLoad])
    (by simp [transPrimal, transLoad]; norm_num) ⟨by simp [transPrimal],
    by simp [transPrimal]⟩ ⟨by simp [transPrimal], by simp [transPrimal]; norm_num⟩
    ⟨by simp [transPrimal], by simp [transPrimal]; norm_num⟩

private lemma transDual_feasible : DCOPFDualFeasible twoBusNet transDual := by
  rw [dcopfDualFeasible_iff]
  refine ⟨fun g ↦ by fin_cases g <;> simp [twoBusNet, transDual],
    fun l ↦ by fin_cases l; simp [twoBusNet, transDual],
    fun i ↦ by simp [twoBusNet, transDual],
    fun l ↦ by fin_cases l; simp [transDual], fun _ ↦ le_rfl,
    fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩

private lemma transCombFeasible :
    CombinedFeasible twoBusNet transLoad transPrimal transDual := by
  rw [combinedFeasible_iff]
  refine ⟨transPrimal_feasible, transDual_feasible, ?_⟩
  rw [dcopfCost_def, dcopfDualObj_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_one]
  simp [twoBusNet, transLoad, transPrimal, transDual]; norm_num

private lemma transCombDual_feasible :
    CombinedDualFeasible twoBusNet transLoad transCombDual := by
  simpa [transCombDual, transDual] using
    combinedDualFeasible_of_dcopfDual (net := twoBusNet) (load := transLoad)
      rfl rfl rfl rfl rfl transDual_feasible

private lemma trans_gap_eq :
    dcopfEmissions twoBusNet transPrimal =
      combinedDualObj twoBusNet transLoad transCombDual := by
  rw [dcopfEmissions_def, combinedDualObj_def, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_one]
  simp [twoBusNet, transLoad, transPrimal, transCombDual]; norm_num

/-- **Transmission-constrained 2-bus example (`Figure 2`, `twobus_transmission.tex`)**:
verifies optimality, total emissions `150`, LMEs `![0, 1]`, shadow carbon intensity `![-1]`, and
carbon accounts `![0, 250]` for loads, `![0, 0]` for generators, and `![-100]` for the congested
transmission line. -/
theorem twoBus_transmission_example :
    CombinedOptimal twoBusNet transLoad transPrimal transDual ∧
      CombinedDualOptimal twoBusNet transLoad transCombDual ∧
      dcopfEmissions twoBusNet transPrimal = 150 ∧
      extendedLME transDual transCombDual = ![0, 1] ∧
      shadowCarbonIntensity transDual transCombDual = ![-1] ∧
      (fun i ↦ loadCarbonAccount (extendedLME transDual transCombDual) transLoad i) = ![0, 250] ∧
      (fun g ↦ genCarbonAccount twoBusNet (extendedLME transDual transCombDual)
        transPrimal.gen g) = ![0, 0] ∧
      (fun l ↦ lineCarbonAccount (shadowCarbonIntensity transDual transCombDual)
        transPrimal.flow l) = ![-100] := by
  have hlme : extendedLME transDual transCombDual = ![0, 1] := by
    ext i; fin_cases i <;> simp [extendedLME_apply, transDual, transCombDual]
  have hsci : shadowCarbonIntensity transDual transCombDual = ![-1] := by
    ext l; fin_cases l; simp [shadowCarbonIntensity_apply, transDual, transCombDual]
  refine ⟨combinedOptimal_of_eq_dualObj transCombFeasible transCombDual_feasible trans_gap_eq,
    combinedDualOptimal_of_eq_emissions transCombFeasible transCombDual_feasible trans_gap_eq,
    ?_, hlme, hsci, ?_, ?_, ?_⟩
  · rw [dcopfEmissions_def, Fin.sum_univ_two]; simp [twoBusNet, transPrimal]
  · ext i; fin_cases i <;> simp [loadCarbonAccount_def, hlme, transLoad]
  · ext g; fin_cases g <;> simp [genCarbonAccount_def, twoBusNet, hlme, transPrimal]
  · ext l; fin_cases l; simp [lineCarbonAccount_def, hsci, transPrimal]

private lemma twoBus_trans_hasDerivAt_nodalEmissions (i : Fin 2) :
    HasDerivAt (nodalEmissions twoBusNet transLoad i)
        (extendedLME transDual transCombDual i) 0 ∧
      classicalLME twoBusNet transLoad i = extendedLME transDual transCombDual i := by
  have hopt := combinedOptimal_of_eq_dualObj transCombFeasible transCombDual_feasible trans_gap_eq
  have hpOpt := combinedDualOptimal_of_eq_emissions transCombFeasible transCombDual_feasible
    trans_gap_eq
  let M : Finset (Fin 2) := Finset.univ
  let K : Finset (Fin 1) := Finset.univ
  let k0 : K := ⟨0, Finset.mem_univ 0⟩
  have hk_eq : ∀ k : K, k = k0 := fun ⟨l, _⟩ ↦ by fin_cases l; rfl
  let e : M ≃ Unit ⊕ K :=
    { toFun := fun g ↦ if g.1 = 0 then Sum.inl () else Sum.inr k0
      invFun := fun r ↦ match r with
        | .inl () => ⟨0, Finset.mem_univ 0⟩ | .inr _ => ⟨1, Finset.mem_univ 1⟩
      left_inv := fun ⟨g, _⟩ ↦ by fin_cases g <;> rfl
      right_inv := fun r ↦ by
        cases r with | inl u => cases u; rfl | inr k => rw [hk_eq k]; rfl }
  let R : Matrix (Unit ⊕ K) (Unit ⊕ K) ℝ :=
    (ruizMatrix twoBusNet twoBusPTDF M K).submatrix id e.symm
  let Rinv : Matrix (Unit ⊕ K) (Unit ⊕ K) ℝ := Matrix.of fun r c ↦
    match r, c with
    | .inl (), .inl () => 0 | .inl (), .inr _ => 1
    | .inr _, .inl () => 1  | .inr _, .inr _ => -1
  have hRR : R * Rinv = 1 :=
    unitSum_mul_eq_one k0 hk_eq
      (by simp [R, Rinv, e]) (by simp [R, Rinv, e])
      (by simp [R, Rinv, e, k0, twoBusNet, twoBusPTDF])
      (by simp [R, Rinv, e, k0, twoBusNet, twoBusPTDF])
  have hruiz := hasDerivAt_nodalEmissions_eq_ruiz_of_nondegenerate_ptdf e i
    twoBusPTDF_isPTDFMatrix (fun l ↦ by fin_cases l; simp [twoBusNet])
    hopt hpOpt
    (fun g _ ↦ by fin_cases g <;> simp [twoBusNet, transPrimal] <;> norm_num)
    (fun l hl ↦ absurd (Finset.mem_univ l) hl)
    (fun g hg ↦ absurd (Finset.mem_univ g) hg)
    (fun l _ ↦ by fin_cases l; left; simp [transDual])
    (isUnit_det_of_mul_eq_one hRR)
  exact ⟨hruiz.1, hruiz.2.1⟩

/-- Non-vacuity witness on `twoBusNet` (`transLoad`) jointly exercising
`carbon_footprint_theorem`, `second_fundamental_theorem_lme`, `first_fundamental_theorem_lme`,
and `hasDerivAt_nodalEmissions_eq_ruiz_of_nondegenerate_ptdf` at every bus. -/
theorem twoBus_transmission_nonvacuity :
    (dcopfEmissions twoBusNet transPrimal =
      (∑ i, loadCarbonAccount (extendedLME transDual transCombDual) transLoad i) +
        (∑ g, genCarbonAccount twoBusNet (extendedLME transDual transCombDual) transPrimal.gen g) +
        (∑ l, lineCarbonAccount (shadowCarbonIntensity transDual transCombDual)
          transPrimal.flow l)) ∧
    (∀ g, GenCarbonBestResp twoBusNet transDual.pi
      (extendedLME transDual transCombDual) g (transPrimal.gen g)) ∧
    CombinedOptimal twoBusNet transLoad transPrimal transDual ∧
    (∀ i : Fin 2, HasDerivAt (nodalEmissions twoBusNet transLoad i)
        (extendedLME transDual transCombDual i) 0 ∧
      classicalLME twoBusNet transLoad i = extendedLME transDual transCombDual i) := by
  have hopt := combinedOptimal_of_eq_dualObj transCombFeasible transCombDual_feasible trans_gap_eq
  have hpOpt := combinedDualOptimal_of_eq_emissions transCombFeasible transCombDual_feasible
    trans_gap_eq
  have hcf := carbon_footprint_theorem hopt hpOpt
  have hsft := second_fundamental_theorem_lme hopt hpOpt
  have hfft := first_fundamental_theorem_lme hopt hpOpt
    transPrimal_feasible hsft
    (fun l ↦ by fin_cases l; simp [twoBusNet, transPrimal])
    (fun l ↦ by fin_cases l; simp [transDual])
    (fun l ↦ by fin_cases l; simp [twoBusNet, transPrimal])
    (fun l ↦ by fin_cases l; simp [transCombDual])
  exact ⟨hcf, hsft, hfft, twoBus_trans_hasDerivAt_nodalEmissions⟩

/-- Nodal load vector for `Figure 3` (`250 MW` at Bus 0). -/
def capLoad : Fin 2 → ℝ := ![250, 0]

/-- Optimal DC-OPF primal dispatch for `Figure 3`: `P^G = ![200, 50]`, `f = ![-50]`,
`θ = ![-50, 0]`. -/
def capPrimal : DCOPFPrimal (Fin 2) (Fin 2) (Fin 1) := ⟨![200, 50], ![-50], ![-50, 0]⟩

/-- Optimal DC-OPF dual solution for `Figure 3`: `π = ![1, 1]`, `γ⁺ = ![-1, 0]`. -/
def capDual : DCOPFDual (Fin 2) (Fin 2) (Fin 1) :=
  ⟨fun _ ↦ 0, ![1, 1], fun _ ↦ 0, fun _ ↦ 0, ![-1, 0], fun _ ↦ 0⟩

/-- Optimal Combined Model dual solution for `Figure 3`: `p_π = ![1, 1]`, `p^+_γ = ![-1, 0]`,
`p_o = 0`. -/
def capCombDual : CombinedDual (Fin 2) (Fin 2) (Fin 1) :=
  ⟨fun _ ↦ 0, ![1, 1], fun _ ↦ 0, fun _ ↦ 0, ![-1, 0], fun _ ↦ 0,
    0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩

/-- **Generation-capacity-constrained 2-bus example (`Figure 3`, `twobus_capacity.tex`)**:
verifies optimality, total emissions `50`, uniform LMEs `![1, 1]`, zero shadow carbon intensity
`![0]`, and carbon accounts `![250, 0]` for loads, `![-200, 0]` for generators, and `![0]` for the
uncongested line. -/
theorem twoBus_capacity_example :
    CombinedOptimal twoBusNet capLoad capPrimal capDual ∧
      CombinedDualOptimal twoBusNet capLoad capCombDual ∧
      dcopfEmissions twoBusNet capPrimal = 50 ∧
      extendedLME capDual capCombDual = ![1, 1] ∧
      shadowCarbonIntensity capDual capCombDual = ![0] ∧
      (fun i ↦ loadCarbonAccount (extendedLME capDual capCombDual) capLoad i) = ![250, 0] ∧
      (fun g ↦ genCarbonAccount twoBusNet (extendedLME capDual capCombDual)
        capPrimal.gen g) = ![-200, 0] ∧
      (fun l ↦ lineCarbonAccount (shadowCarbonIntensity capDual capCombDual)
        capPrimal.flow l) = ![0] := by
  have hx : DCOPFFeasible twoBusNet capLoad capPrimal :=
    twoBus_feasible_of (by simp [capPrimal]) (by simp [capPrimal, capLoad]; norm_num)
      (by simp [capPrimal, capLoad]) ⟨by simp [capPrimal]; norm_num, by simp [capPrimal]; norm_num⟩
      ⟨by simp [capPrimal], by simp [capPrimal]⟩
      ⟨by simp [capPrimal], by simp [capPrimal]; norm_num⟩
  have hd : DCOPFDualFeasible twoBusNet capDual := by
    rw [dcopfDualFeasible_iff]
    refine ⟨fun g ↦ by fin_cases g <;> simp [twoBusNet, capDual],
      fun l ↦ by fin_cases l; simp [twoBusNet, capDual],
      fun _ ↦ by simp [twoBusNet, capDual], fun _ ↦ le_rfl, fun _ ↦ le_rfl,
      fun g ↦ by fin_cases g <;> simp [capDual], fun _ ↦ le_rfl⟩
  have hcomb : CombinedFeasible twoBusNet capLoad capPrimal capDual := by
    rw [combinedFeasible_iff]
    refine ⟨hx, hd, ?_⟩
    rw [dcopfCost_def, dcopfDualObj_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_one]
    simp [twoBusNet, capLoad, capPrimal, capDual]; norm_num
  have hp : CombinedDualFeasible twoBusNet capLoad capCombDual := by
    simpa [capCombDual, capDual] using
      combinedDualFeasible_of_dcopfDual (net := twoBusNet) (load := capLoad)
        rfl rfl rfl rfl rfl hd
  have hgap : dcopfEmissions twoBusNet capPrimal =
      combinedDualObj twoBusNet capLoad capCombDual := by
    rw [dcopfEmissions_def, combinedDualObj_def, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_one]
    simp [twoBusNet, capLoad, capPrimal, capCombDual]; norm_num
  have hlme : extendedLME capDual capCombDual = ![1, 1] := by
    ext i; fin_cases i <;> simp [extendedLME_apply, capDual, capCombDual]
  have hsci : shadowCarbonIntensity capDual capCombDual = ![0] := by
    ext l; fin_cases l; simp [shadowCarbonIntensity_apply, capDual, capCombDual]
  refine ⟨combinedOptimal_of_eq_dualObj hcomb hp hgap,
    combinedDualOptimal_of_eq_emissions hcomb hp hgap, ?_, hlme, hsci, ?_, ?_, ?_⟩
  · rw [dcopfEmissions_def, Fin.sum_univ_two]; simp [twoBusNet, capPrimal]
  · ext i; fin_cases i <;> simp [loadCarbonAccount_def, hlme, capLoad]
  · ext g; fin_cases g <;> simp [genCarbonAccount_def, twoBusNet, hlme, capPrimal]
  · ext l; fin_cases l; simp [lineCarbonAccount_def, hsci, capPrimal]

end TwoBusExamples

/-! ### Part 1.4: Two-Period Two-Bus Storage Examples (`Figure 4`, `Figure 5`) -/

section TwoBusStorageExamples

/-- Two-period, two-bus storage network parameterized by storage energy capacity `cap`
(`Figure 4` at `cap = 0`; `Figure 5` at `cap = 100`): VRE generator 0 at Bus 0
(`pMax = 200` in period 0, `0` in period 1), fossil generator 1 at Bus 1 (`pMax = 300`), line
`0 → 1` (`fMax = 100`), and lossless storage unit 0 (`η = 1`) at Bus 0. -/
def twoBusStorageNet (cap : ℝ) : StorageGridNetwork (Fin 2) (Fin 2) (Fin 1) (Fin 1) 2 where
  genBus := id
  lineFrom _ := 0
  lineTo _ := 1
  admittance _ := 1
  fMax _ := 100
  pMin _ _ := 0
  pMax g t := if g = 0 then (if t = 0 then 200 else 0) else 300
  cost := ![0, 1]
  sigma := ![0, 1]
  storBus _ := 0
  eMax _ := cap
  eta := 1
  eta_pos := zero_lt_one

/-- Two-period nodal load profile for `Figure 4` and `Figure 5`: `50 MW` at Bus 0 and `150 MW`
at Bus 1 in both periods. -/
def storLoad : Fin 2 → Fin 2 → ℝ := fun i _ ↦ if i = 0 then 50 else 150

/-- Optimal dispatch without storage (`eMax = 0`, `twobus_no_storage.tex`): period 0 dispatches
`(150, 50)` with flow `100`; period 1 dispatches `(0, 200)` with flow `-50`. -/
def noStorPrimal : StorageDCOPFPrimal (Fin 2) (Fin 2) (Fin 1) (Fin 1) 2 :=
  ⟨fun g t ↦ if g = 0 then (if t = 0 then 150 else 0) else (if t = 0 then 50 else 200),
    fun _ t ↦ if t = 0 then 100 else -50,
    fun i t ↦ if i = 0 then (if t = 0 then 100 else -50) else 0,
    fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0⟩

/-- Optimal storage DC-OPF dual for the no-storage baseline (`eMax = 0`). -/
def noStorDual : StorageDCOPFDual (Fin 2) (Fin 2) (Fin 1) (Fin 1) 2 :=
  ⟨fun _ _ ↦ 0, fun i t ↦ if i = 0 then (if t = 0 then 0 else 1) else 1,
    fun _ t ↦ if t = 0 then -1 else 0, fun _ _ ↦ 0,
    fun g t ↦ if g = 0 ∧ t = 1 then -1 else 0, fun _ _ ↦ 0,
    fun _ t ↦ if t = 0 then 0 else 1, fun _ t ↦ if t = 0 then -1 else 0,
    fun _ t ↦ if t = 0 then 0 else 1, fun _ _ ↦ 0, fun _ _ ↦ 0⟩

/-- Optimal Combined Storage Model dual for the no-storage baseline (`eMax = 0`). -/
def noStorCombDual : StorageCombinedDual (Fin 2) (Fin 2) (Fin 1) (Fin 1) 2 :=
  ⟨fun _ _ ↦ 0, noStorDual.pi, noStorDual.rhoPos, noStorDual.rhoNeg, noStorDual.gammaPos,
    noStorDual.gammaNeg, noStorDual.alpha, noStorDual.betaPos, noStorDual.betaNeg,
    noStorDual.tauPos, noStorDual.tauNeg, 0,
    fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0⟩

/-- **Two-period baseline without storage (`Figure 4`, `twobus_no_storage.tex`)**: verifies
Combined Storage optimality, total emissions `250`, period-0 LMEs `![0, 1]`, and period-1 LMEs
`![1, 1]`. -/
theorem twoBus_noStorage_example :
    StorageCombinedOptimal (twoBusStorageNet 0) storLoad noStorPrimal noStorDual ∧
      StorageCombinedDualOptimal (twoBusStorageNet 0) storLoad noStorCombDual ∧
      storageEmissions (twoBusStorageNet 0) noStorPrimal = 250 ∧
      (fun i ↦ storageExtendedLME noStorDual noStorCombDual i 0) = ![0, 1] ∧
      (fun i ↦ storageExtendedLME noStorDual noStorCombDual i 1) = ![1, 1] := by
  have hx : StorageDCOPFFeasible (twoBusStorageNet 0) storLoad noStorPrimal := by
    rw [storageDCOPFFeasible_iff]
    refine ⟨fun _ t ↦ by fin_cases t <;> simp [twoBusStorageNet, noStorPrimal], fun i t ↦ ?_,
      fun _ t ↦ by fin_cases t <;> simp [twoBusStorageNet, noStorPrimal]; norm_num,
      fun _ t ↦ by fin_cases t <;> simp [twoBusStorageNet, noStorPrimal]; norm_num,
      fun g t ↦ by fin_cases g <;> fin_cases t <;> simp [twoBusStorageNet, noStorPrimal] <;>
        norm_num,
      fun g t ↦ by fin_cases g <;> fin_cases t <;> simp [twoBusStorageNet, noStorPrimal],
      fun _ ↦ rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      fun _ _ ↦ by simp [twoBusStorageNet, noStorPrimal], fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩
    simp_rw [Finset.sum_filter, Fin.sum_univ_two, Fin.sum_univ_one]
    fin_cases i <;> fin_cases t <;> simp [twoBusStorageNet, storLoad, noStorPrimal] <;> norm_num
  have hd : StorageDCOPFDualFeasible (twoBusStorageNet 0) noStorDual := by
    rw [storageDCOPFDualFeasible_iff]
    refine ⟨fun g t ↦ by fin_cases g <;> fin_cases t <;> simp [twoBusStorageNet, noStorDual],
      fun _ t ↦ by fin_cases t <;> simp [twoBusStorageNet, noStorDual],
      fun _ _ ↦ by simp [twoBusStorageNet, noStorDual],
      fun _ t ↦ by fin_cases t <;> simp [twoBusStorageNet, noStorDual],
      fun _ t ↦ by fin_cases t <;> simp [twoBusStorageNet, noStorDual],
      fun _ t ↦ by fin_cases t <;> simp [nextAlpha_def, noStorDual],
      fun _ t ↦ by fin_cases t <;> simp [noStorDual], fun _ _ ↦ le_rfl,
      fun g t ↦ by fin_cases g <;> fin_cases t <;> simp [noStorDual], fun _ _ ↦ le_rfl,
      fun _ t ↦ by fin_cases t <;> simp [noStorDual],
      fun _ t ↦ by fin_cases t <;> simp [noStorDual], fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩
  have hcomb : StorageCombinedFeasible (twoBusStorageNet 0) storLoad noStorPrimal noStorDual := by
    rw [storageCombinedFeasible_iff]
    refine ⟨hx, hd, ?_⟩
    rw [storageCost_def, storageDCOPFDualObj_def]
    simp [twoBusStorageNet, storLoad, noStorPrimal, noStorDual, Fin.sum_univ_two]; norm_num
  have hp : StorageCombinedDualFeasible (twoBusStorageNet 0) storLoad noStorCombDual := by
    simpa [noStorCombDual, noStorDual] using
      storageCombinedDualFeasible_of_dual (net := twoBusStorageNet 0) (load := storLoad)
        rfl rfl rfl rfl rfl rfl rfl hd
  have hgap : storageEmissions (twoBusStorageNet 0) noStorPrimal =
      storageCombinedDualObj (twoBusStorageNet 0) storLoad noStorCombDual := by
    rw [storageEmissions_def, storageCombinedDualObj_def]
    simp [twoBusStorageNet, storLoad, noStorPrimal, noStorCombDual, noStorDual, Fin.sum_univ_two]
    norm_num
  refine ⟨storageCombinedOptimal_of_eq_dualObj hcomb hp hgap,
    storageCombinedDualOptimal_of_eq_emissions hcomb hp hgap, ?_, ?_, ?_⟩
  · rw [storageEmissions_def]
    simp [twoBusStorageNet, noStorPrimal, Fin.sum_univ_two]; norm_num
  · ext i; fin_cases i <;> simp [storageExtendedLME_def, noStorDual, noStorCombDual]
  · ext i; fin_cases i <;> simp [storageExtendedLME_def, noStorDual, noStorCombDual]

/-- Optimal dispatch with storage (`eMax = 100`, `twobus_storage.tex`): period 0 dispatches
`(200, 50)`, flows `100`, and charges `50`; period 1 dispatches `(0, 150)`, flows `0`, and
discharges `50` (`soc = ![0, 50, 0]`). -/
def withStorPrimal : StorageDCOPFPrimal (Fin 2) (Fin 2) (Fin 1) (Fin 1) 2 :=
  ⟨fun g t ↦ if g = 0 then (if t = 0 then 200 else 0) else (if t = 0 then 50 else 150),
    fun _ t ↦ if t = 0 then 100 else 0,
    fun i t ↦ if i = 0 ∧ t = 0 then 100 else 0,
    fun _ t ↦ if t = 0 then 50 else 0,
    fun _ t ↦ if t = 0 then 0 else 50,
    fun _ ↦ ![0, 50, 0]⟩

/-- Optimal storage DC-OPF dual with storage (`eMax = 100`): uniform LMP `1` at every bus and
period, zero line congestion rent, and `γ^+_{0,t} = -1`. -/
def withStorDual : StorageDCOPFDual (Fin 2) (Fin 2) (Fin 1) (Fin 1) 2 :=
  ⟨fun _ _ ↦ 0, fun _ _ ↦ 1, fun _ _ ↦ 0, fun _ _ ↦ 0,
    fun g _ ↦ if g = 0 then -1 else 0, fun _ _ ↦ 0,
    fun _ _ ↦ 1, fun _ _ ↦ 0, fun _ t ↦ if t = 0 then 0 else 1, fun _ _ ↦ 0, fun _ _ ↦ 0⟩

/-- Optimal Combined Storage Model dual with storage (`eMax = 100`). -/
def withStorCombDual : StorageCombinedDual (Fin 2) (Fin 2) (Fin 1) (Fin 1) 2 :=
  ⟨fun _ _ ↦ 0, withStorDual.pi, withStorDual.rhoPos, withStorDual.rhoNeg, withStorDual.gammaPos,
    withStorDual.gammaNeg, withStorDual.alpha, withStorDual.betaPos, withStorDual.betaNeg,
    withStorDual.tauPos, withStorDual.tauNeg, 0,
    fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0⟩

/-- **Two-period storage example (`Figure 5`, `twobus_storage.tex`) and storage theorem
non-vacuity**: verifies Combined Storage optimality, strictly lower emissions (`200 < 250`),
uniform LMEs `![1, 1]` in both periods, and non-vacuity of `storage_carbon_footprint_theorem`,
`storage_second_fundamental_theorem_lme`, and `storage_first_fundamental_theorem_lme`. -/
theorem twoBus_withStorage_example :
    StorageCombinedOptimal (twoBusStorageNet 100) storLoad withStorPrimal withStorDual ∧
      StorageCombinedDualOptimal (twoBusStorageNet 100) storLoad withStorCombDual ∧
      storageEmissions (twoBusStorageNet 100) withStorPrimal = 200 ∧
      storageEmissions (twoBusStorageNet 100) withStorPrimal <
        storageEmissions (twoBusStorageNet 0) noStorPrimal ∧
      (∀ t : Fin 2, (fun i ↦ storageExtendedLME withStorDual withStorCombDual i t) = ![1, 1]) ∧
      (storageEmissions (twoBusStorageNet 100) withStorPrimal =
        ∑ t : Fin 2,
          ((∑ i, storageLoadAccount (storageExtendedLME withStorDual withStorCombDual)
              storLoad i t) +
            (∑ g, storageGenAccount (twoBusStorageNet 100)
              (storageExtendedLME withStorDual withStorCombDual) withStorPrimal.gen g t) +
            (∑ l, storageLineAccount (storageSCI withStorDual withStorCombDual)
              withStorPrimal.flow l t) +
            (∑ s, storageUnitAccount (twoBusStorageNet 100)
              (storageExtendedLME withStorDual withStorCombDual) withStorPrimal.charge
              withStorPrimal.discharge s t))) ∧
      (∀ s, StorageCarbonBestResp (twoBusStorageNet 100) withStorDual.pi
        (storageExtendedLME withStorDual withStorCombDual) s
        (withStorPrimal.charge s) (withStorPrimal.discharge s) (withStorPrimal.soc s)) ∧
      (∀ g t, StorageGenCarbonBestResp (twoBusStorageNet 100) withStorDual.pi
        (storageExtendedLME withStorDual withStorCombDual) g t (withStorPrimal.gen g t)) := by
  have hx : StorageDCOPFFeasible (twoBusStorageNet 100) storLoad withStorPrimal := by
    rw [storageDCOPFFeasible_iff]
    refine ⟨fun _ t ↦ by fin_cases t <;> simp [twoBusStorageNet, withStorPrimal], fun i t ↦ ?_,
      fun _ t ↦ by fin_cases t <;> simp [twoBusStorageNet, withStorPrimal],
      fun _ t ↦ by fin_cases t <;> simp [twoBusStorageNet, withStorPrimal],
      fun g t ↦ by fin_cases g <;> fin_cases t <;> simp [twoBusStorageNet, withStorPrimal] <;>
        norm_num,
      fun g t ↦ by fin_cases g <;> fin_cases t <;> simp [twoBusStorageNet, withStorPrimal],
      fun _ ↦ by simp [withStorPrimal],
      fun _ t ↦ by fin_cases t <;> simp [withStorPrimal],
      fun _ t ↦ by fin_cases t <;> simp [twoBusStorageNet, withStorPrimal]; norm_num,
      fun _ t ↦ by fin_cases t <;> simp [twoBusStorageNet, withStorPrimal],
      fun _ t ↦ by fin_cases t <;> simp [withStorPrimal],
      fun _ t ↦ by fin_cases t <;> simp [withStorPrimal]⟩
    simp_rw [Finset.sum_filter, Fin.sum_univ_two, Fin.sum_univ_one]
    fin_cases i <;> fin_cases t <;> simp [twoBusStorageNet, storLoad, withStorPrimal] <;> norm_num
  have hd : StorageDCOPFDualFeasible (twoBusStorageNet 100) withStorDual := by
    rw [storageDCOPFDualFeasible_iff]
    refine ⟨fun g _ ↦ by fin_cases g <;> simp [twoBusStorageNet, withStorDual],
      fun _ _ ↦ by simp [twoBusStorageNet, withStorDual],
      fun _ _ ↦ by simp [twoBusStorageNet, withStorDual],
      fun _ _ ↦ by simp [twoBusStorageNet, withStorDual],
      fun _ _ ↦ by simp [twoBusStorageNet, withStorDual],
      fun _ t ↦ by fin_cases t <;> simp [nextAlpha_def, withStorDual],
      fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      fun g _ ↦ by fin_cases g <;> simp [withStorDual], fun _ _ ↦ le_rfl,
      fun _ _ ↦ le_rfl, fun _ t ↦ by fin_cases t <;> simp [withStorDual],
      fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩
  have hcomb : StorageCombinedFeasible (twoBusStorageNet 100) storLoad withStorPrimal
      withStorDual := by
    rw [storageCombinedFeasible_iff]
    refine ⟨hx, hd, ?_⟩
    rw [storageCost_def, storageDCOPFDualObj_def]
    simp [twoBusStorageNet, storLoad, withStorPrimal, withStorDual, Fin.sum_univ_two]; norm_num
  have hp : StorageCombinedDualFeasible (twoBusStorageNet 100) storLoad withStorCombDual := by
    simpa [withStorCombDual, withStorDual] using
      storageCombinedDualFeasible_of_dual (net := twoBusStorageNet 100) (load := storLoad)
        rfl rfl rfl rfl rfl rfl rfl hd
  have hgap : storageEmissions (twoBusStorageNet 100) withStorPrimal =
      storageCombinedDualObj (twoBusStorageNet 100) storLoad withStorCombDual := by
    rw [storageEmissions_def, storageCombinedDualObj_def]
    simp [twoBusStorageNet, storLoad, withStorPrimal, withStorCombDual, withStorDual,
      Fin.sum_univ_two]
    norm_num
  have hopt := storageCombinedOptimal_of_eq_dualObj hcomb hp hgap
  have hpOpt := storageCombinedDualOptimal_of_eq_emissions hcomb hp hgap
  have hcf := storage_carbon_footprint_theorem hopt hpOpt
  have hsft := storage_second_fundamental_theorem_lme hopt hpOpt
  have hfft := storage_first_fundamental_theorem_lme hopt hpOpt hx hsft.2 hsft.1
    (fun _ _ ↦ by simp [withStorDual]) (fun _ _ ↦ by simp [withStorDual])
    (fun _ _ ↦ by simp [withStorCombDual, withStorDual])
    (fun _ _ ↦ by simp [withStorCombDual, withStorDual])
  have hem : storageEmissions (twoBusStorageNet 100) withStorPrimal = 200 := by
    rw [storageEmissions_def]
    simp [twoBusStorageNet, withStorPrimal, Fin.sum_univ_two]; norm_num
  have hno : storageEmissions (twoBusStorageNet 0) noStorPrimal = 250 :=
    twoBus_noStorage_example.2.2.1
  refine ⟨hfft, hpOpt, hem, by linarith,
    fun t ↦ ?_, hcf, hsft.1, hsft.2⟩
  ext i; fin_cases i <;> simp [storageExtendedLME_def, withStorDual, withStorCombDual]

end TwoBusStorageExamples

/-! ### Part 2: Counterexamples on Intended-Domain Carriers -/

section ComplementarityCounterexamples

/-- Demand profile `![0, 150]` on `twoBusNet` for the LMP and LME FFT counterexamples. -/
def cexLoad : Fin 2 → ℝ := ![0, 150]

/-- Optimal dispatch on `twoBusNet` at `cexLoad`: `P^G = ![100, 50]`, `f = ![100]`,
`θ = ![100, 0]`. -/
def cexOptPrimal : DCOPFPrimal (Fin 2) (Fin 2) (Fin 1) := ⟨![100, 50], ![100], ![100, 0]⟩

/-- Suboptimal feasible dispatch on `twoBusNet` at `cexLoad` with uncongested zero flow:
`P^G = ![0, 150]`, `f = ![0]`, `θ = ![0, 0]`. -/
def cexCandPrimal : DCOPFPrimal (Fin 2) (Fin 2) (Fin 1) := ⟨![0, 150], ![0], ![0, 0]⟩

private lemma cexOptPrimal_feasible : DCOPFFeasible twoBusNet cexLoad cexOptPrimal :=
  twoBus_feasible_of (by simp [cexOptPrimal]) (by simp [cexOptPrimal, cexLoad])
    (by simp [cexOptPrimal, cexLoad]; norm_num) ⟨by simp [cexOptPrimal],
    by simp [cexOptPrimal]⟩ ⟨by simp [cexOptPrimal], by simp [cexOptPrimal]; norm_num⟩
    ⟨by simp [cexOptPrimal], by simp [cexOptPrimal]; norm_num⟩

private lemma cexCandPrimal_feasible : DCOPFFeasible twoBusNet cexLoad cexCandPrimal :=
  twoBus_feasible_of (by simp [cexCandPrimal]) (by simp [cexCandPrimal, cexLoad])
    (by simp [cexCandPrimal, cexLoad]) ⟨by simp [cexCandPrimal],
    by simp [cexCandPrimal]⟩ ⟨by simp [cexCandPrimal], by simp [cexCandPrimal]⟩
    ⟨by simp [cexCandPrimal], by simp [cexCandPrimal]; norm_num⟩

/-- **Counterexample to `Theorem 1` (sufficiency item) without line-congestion complementarity**:
on `twoBusNet` at `cexLoad = ![0, 150]`, `(cexOptPrimal, transDual)` is primal–dual optimal with
cost `50`, while `cexCandPrimal` is feasible and satisfies `GenLMPBestResp` for every generator
under `transDual.pi = ![0, 1]` yet is strictly suboptimal (`dcopfCost = 150 > 50`). -/
theorem counterexample_lmp_fft_without_line_complementarity :
    DCOPFOptimal twoBusNet cexLoad cexOptPrimal ∧
      DCOPFDualOptimal twoBusNet cexLoad transDual ∧
      DCOPFFeasible twoBusNet cexLoad cexCandPrimal ∧
      (∀ g, GenLMPBestResp twoBusNet transDual.pi g (cexCandPrimal.gen g)) ∧
      ¬ DCOPFOptimal twoBusNet cexLoad cexCandPrimal := by
  have heq : dcopfCost twoBusNet cexOptPrimal = dcopfDualObj twoBusNet cexLoad transDual := by
    rw [dcopfCost_def, dcopfDualObj_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_one]
    simp [twoBusNet, cexLoad, cexOptPrimal, transDual]; norm_num
  refine ⟨dcopfOptimal_of_eq_dualObj cexOptPrimal_feasible transDual_feasible heq,
    dcopfDualOptimal_of_eq_cost cexOptPrimal_feasible transDual_feasible heq,
    cexCandPrimal_feasible, ?_, ?_⟩
  · intro g; fin_cases g <;> rw [genLMPBestResp_iff] <;>
      simp [twoBusNet, transDual, cexCandPrimal]
    norm_num
  · intro hopt
    have hle := ((dcopfOptimal_iff twoBusNet cexLoad cexCandPrimal).mp hopt).2 cexOptPrimal
      cexOptPrimal_feasible
    rw [dcopfCost_def, dcopfCost_def, Fin.sum_univ_two, Fin.sum_univ_two] at hle
    simp [twoBusNet, cexCandPrimal, cexOptPrimal] at hle; linarith

/-- Two-bus network with identical zero generation costs `c = ![0, 0]` and distinct emissions rates
`σ = ![0, 1]`, isolating carbon congestion from economic congestion. -/
def twoBusZeroCostNet : GridNetwork (Fin 2) (Fin 2) (Fin 1) where
  genBus := id
  lineFrom _ := 0
  lineTo _ := 1
  admittance _ := 1
  fMax _ := 100
  pMin _ := 0
  pMax _ := 200
  cost _ := 0
  sigma := ![0, 1]

/-- Identically zero DC-OPF dual on `twoBusZeroCostNet`. -/
def zeroDCOPFDual : DCOPFDual (Fin 2) (Fin 2) (Fin 1) :=
  ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩

/-- **Counterexample to `Theorem 3` without carbon line-congestion complementarity**: on
`twoBusZeroCostNet` at `cexLoad = ![0, 150]`, `(cexOptPrimal, zeroDCOPFDual, transCombDual)` is
Combined primal–dual optimal with emissions `50`, while `cexCandPrimal` is DC-OPF optimal (with
zero economic congestion multipliers) and satisfies `GenCarbonBestResp` for every generator, yet
fails both `CombinedOptimal` and `LexDCOPFOptimal` (`dcopfEmissions = 150 > 50`). -/
theorem counterexample_lme_fft_without_line_complementarity :
    CombinedOptimal twoBusZeroCostNet cexLoad cexOptPrimal zeroDCOPFDual ∧
      CombinedDualOptimal twoBusZeroCostNet cexLoad transCombDual ∧
      DCOPFOptimal twoBusZeroCostNet cexLoad cexCandPrimal ∧
      (∀ g, GenCarbonBestResp twoBusZeroCostNet zeroDCOPFDual.pi
        (extendedLME zeroDCOPFDual transCombDual) g (cexCandPrimal.gen g)) ∧
      ¬ CombinedOptimal twoBusZeroCostNet cexLoad cexCandPrimal zeroDCOPFDual ∧
      ¬ LexDCOPFOptimal twoBusZeroCostNet cexLoad cexCandPrimal := by
  have hxHat : DCOPFFeasible twoBusZeroCostNet cexLoad cexOptPrimal := cexOptPrimal_feasible
  have hx : DCOPFFeasible twoBusZeroCostNet cexLoad cexCandPrimal := cexCandPrimal_feasible
  have hd : DCOPFDualFeasible twoBusZeroCostNet zeroDCOPFDual := by
    rw [dcopfDualFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [twoBusZeroCostNet, zeroDCOPFDual]
  have hcostHat : dcopfCost twoBusZeroCostNet cexOptPrimal =
      dcopfDualObj twoBusZeroCostNet cexLoad zeroDCOPFDual := by
    rw [dcopfCost_def, dcopfDualObj_def]; simp [twoBusZeroCostNet, zeroDCOPFDual]
  have hcostCand : dcopfCost twoBusZeroCostNet cexCandPrimal =
      dcopfDualObj twoBusZeroCostNet cexLoad zeroDCOPFDual := by
    rw [dcopfCost_def, dcopfDualObj_def]; simp [twoBusZeroCostNet, zeroDCOPFDual]
  have hcombHat : CombinedFeasible twoBusZeroCostNet cexLoad cexOptPrimal zeroDCOPFDual :=
    (combinedFeasible_iff _ _ _ _).mpr ⟨hxHat, hd, by linarith⟩
  have hp : CombinedDualFeasible twoBusZeroCostNet cexLoad transCombDual := by
    simpa [transCombDual, transDual] using
      combinedDualFeasible_of_dcopfDual (net := twoBusZeroCostNet) (net' := twoBusNet)
        (load := cexLoad) rfl rfl rfl rfl rfl transDual_feasible
  have hgap : dcopfEmissions twoBusZeroCostNet cexOptPrimal =
      combinedDualObj twoBusZeroCostNet cexLoad transCombDual := by
    rw [dcopfEmissions_def, combinedDualObj_def, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_one]
    simp [twoBusZeroCostNet, cexLoad, cexOptPrimal, transCombDual]; norm_num
  refine ⟨combinedOptimal_of_eq_dualObj hcombHat hp hgap,
    combinedDualOptimal_of_eq_emissions hcombHat hp hgap,
    dcopfOptimal_of_eq_dualObj hx hd hcostCand, ?_, ?_, ?_⟩
  · intro g
    rw [genCarbonBestResp_iff]
    refine ⟨?_, fun _ _ ↦ ?_⟩
    · fin_cases g <;> rw [genLMPBestResp_iff] <;>
        simp [twoBusZeroCostNet, zeroDCOPFDual, cexCandPrimal]
      norm_num
    · fin_cases g <;> simp [extendedLME_apply, twoBusZeroCostNet, zeroDCOPFDual, transCombDual]
  · intro hopt
    have hle := ((combinedOptimal_iff _ _ _ _).mp hopt).2 cexOptPrimal zeroDCOPFDual hcombHat
    rw [dcopfEmissions_def, dcopfEmissions_def, Fin.sum_univ_two, Fin.sum_univ_two] at hle
    simp [twoBusZeroCostNet, cexCandPrimal, cexOptPrimal] at hle; linarith
  · intro hlex
    have hle := ((lexDCOPFOptimal_iff _ _ _).mp hlex).2 cexOptPrimal hcombHat.dcopfOptimal
    rw [dcopfEmissions_def, dcopfEmissions_def, Fin.sum_univ_two, Fin.sum_univ_two] at hle
    simp [twoBusZeroCostNet, cexCandPrimal, cexOptPrimal] at hle; linarith

/-- One-period lifting of `twoBusZeroCostNet` to `StorageGridNetwork` with zero storage capacity
`eMax = 0` and unit efficiency `η = 1`. -/
def storZeroCostNet : StorageGridNetwork (Fin 2) (Fin 2) (Fin 1) (Fin 1) 1 where
  genBus := id
  lineFrom _ := 0
  lineTo _ := 1
  admittance _ := 1
  fMax _ := 100
  pMin _ _ := 0
  pMax _ _ := 200
  cost _ := 0
  sigma := ![0, 1]
  storBus _ := 0
  eMax _ := 0
  eta := 1
  eta_pos := zero_lt_one

/-- Single-period load profile `![0, 150]` on `storZeroCostNet`. -/
def storCexLoad : Fin 2 → Fin 1 → ℝ := fun i _ ↦ cexLoad i

/-- Optimal primal dispatch on `storZeroCostNet` (`P^G = ![100, 50]`, `f = ![100]`). -/
def storCexOptPrimal : StorageDCOPFPrimal (Fin 2) (Fin 2) (Fin 1) (Fin 1) 1 :=
  ⟨fun g _ ↦ ![100, 50] g, fun _ _ ↦ 100, fun i _ ↦ ![100, 0] i,
    fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0⟩

/-- Identically zero storage DC-OPF dual on `storZeroCostNet`. -/
def storCexDual : StorageDCOPFDual (Fin 2) (Fin 2) (Fin 1) (Fin 1) 1 :=
  ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0,
    fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0⟩

/-- Optimal Combined Storage Model dual on `storZeroCostNet`: `p_π = ![0, 1]`, `p^+_ρ = ![-1]`. -/
def storCexCombDual : StorageCombinedDual (Fin 2) (Fin 2) (Fin 1) (Fin 1) 1 :=
  ⟨fun _ _ ↦ 0, fun i _ ↦ ![0, 1] i, fun _ _ ↦ -1, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0,
    fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, 0,
    fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0⟩

/-- Suboptimal feasible dispatch on `storZeroCostNet` with zero line flow (`P^G = ![0, 150]`). -/
def storCexCandPrimal : StorageDCOPFPrimal (Fin 2) (Fin 2) (Fin 1) (Fin 1) 1 :=
  ⟨fun g _ ↦ ![0, 150] g, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0⟩

/-- **Counterexample to `Theorem 7` without line-congestion complementarity**: one-period lifting
of the zero-cost two-bus counterexample to `StorageGridNetwork`, showing a feasible economically
optimal dispatch satisfying both `StorageGenCarbonBestResp` and `StorageCarbonBestResp` that is
strictly suboptimal (`storageEmissions = 150 > 50`). -/
theorem counterexample_stor_fft_without_line_complementarity :
    StorageCombinedOptimal storZeroCostNet storCexLoad storCexOptPrimal storCexDual ∧
      StorageCombinedDualOptimal storZeroCostNet storCexLoad storCexCombDual ∧
      StorageDCOPFOptimal storZeroCostNet storCexLoad storCexCandPrimal ∧
      (∀ g t, StorageGenCarbonBestResp storZeroCostNet storCexDual.pi
        (storageExtendedLME storCexDual storCexCombDual) g t (storCexCandPrimal.gen g t)) ∧
      (∀ s, StorageCarbonBestResp storZeroCostNet storCexDual.pi
        (storageExtendedLME storCexDual storCexCombDual) s
        (storCexCandPrimal.charge s) (storCexCandPrimal.discharge s) (storCexCandPrimal.soc s)) ∧
      ¬ StorageCombinedOptimal storZeroCostNet storCexLoad storCexCandPrimal storCexDual := by
  have hxHat : StorageDCOPFFeasible storZeroCostNet storCexLoad storCexOptPrimal := by
    rw [storageDCOPFFeasible_iff]
    refine ⟨fun _ _ ↦ by simp [storZeroCostNet, storCexOptPrimal], fun i _ ↦ ?_,
      fun _ _ ↦ by simp [storZeroCostNet, storCexOptPrimal],
      fun _ _ ↦ by simp [storZeroCostNet, storCexOptPrimal],
      fun g _ ↦ by fin_cases g <;> simp [storZeroCostNet, storCexOptPrimal] <;> norm_num,
      fun g _ ↦ by fin_cases g <;> simp [storZeroCostNet, storCexOptPrimal],
      fun _ ↦ rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      fun _ _ ↦ by simp [storZeroCostNet, storCexOptPrimal], fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩
    simp_rw [Finset.sum_filter, Fin.sum_univ_two, Fin.sum_univ_one]
    fin_cases i <;> simp [storZeroCostNet, storCexLoad, cexLoad, storCexOptPrimal]; norm_num
  have hxCand : StorageDCOPFFeasible storZeroCostNet storCexLoad storCexCandPrimal := by
    rw [storageDCOPFFeasible_iff]
    refine ⟨fun _ _ ↦ by simp [storZeroCostNet, storCexCandPrimal], fun i _ ↦ ?_,
      fun _ _ ↦ by simp [storZeroCostNet, storCexCandPrimal],
      fun _ _ ↦ by simp [storZeroCostNet, storCexCandPrimal],
      fun g _ ↦ by fin_cases g <;> simp [storZeroCostNet, storCexCandPrimal]; norm_num,
      fun g _ ↦ by fin_cases g <;> simp [storZeroCostNet, storCexCandPrimal],
      fun _ ↦ rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      fun _ _ ↦ by simp [storZeroCostNet, storCexCandPrimal], fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩
    simp_rw [Finset.sum_filter, Fin.sum_univ_two, Fin.sum_univ_one]
    fin_cases i <;> simp [storZeroCostNet, storCexLoad, cexLoad, storCexCandPrimal]
  have hd : StorageDCOPFDualFeasible storZeroCostNet storCexDual := by
    rw [storageDCOPFDualFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [storZeroCostNet, storCexDual, nextAlpha_def]
  have hcostHat : storageCost storZeroCostNet storCexOptPrimal =
      storageDCOPFDualObj storZeroCostNet storCexLoad storCexDual := by
    rw [storageCost_def, storageDCOPFDualObj_def]; simp [storZeroCostNet, storCexDual]
  have hcostCand : storageCost storZeroCostNet storCexCandPrimal =
      storageDCOPFDualObj storZeroCostNet storCexLoad storCexDual := by
    rw [storageCost_def, storageDCOPFDualObj_def]; simp [storZeroCostNet, storCexDual]
  have hcombHat : StorageCombinedFeasible storZeroCostNet storCexLoad storCexOptPrimal
      storCexDual := (storageCombinedFeasible_iff _ _ _ _).mpr ⟨hxHat, hd, by linarith⟩
  have hp : StorageCombinedDualFeasible storZeroCostNet storCexLoad storCexCombDual := by
    let auxNet : StorageGridNetwork (Fin 2) (Fin 2) (Fin 1) (Fin 1) 1 :=
      { storZeroCostNet with cost := ![0, 1] }
    let auxDual : StorageDCOPFDual (Fin 2) (Fin 2) (Fin 1) (Fin 1) 1 :=
      ⟨fun _ _ ↦ 0, fun i _ ↦ ![0, 1] i, fun _ _ ↦ -1, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0,
        fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0⟩
    have haux : StorageDCOPFDualFeasible auxNet auxDual := by
      rw [storageDCOPFDualFeasible_iff]
      refine ⟨fun g _ ↦ by fin_cases g <;> simp [auxNet, auxDual, storZeroCostNet],
        fun _ _ ↦ by simp [auxNet, auxDual, storZeroCostNet],
        fun _ _ ↦ by simp [auxNet, auxDual, storZeroCostNet],
        fun _ _ ↦ by simp [auxNet, auxDual, storZeroCostNet],
        fun _ _ ↦ by simp [auxNet, auxDual, storZeroCostNet],
        fun _ _ ↦ by simp [nextAlpha_def, auxDual],
        fun _ _ ↦ by simp [auxDual], fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
        fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩
    simpa [storCexCombDual, auxDual] using
      storageCombinedDualFeasible_of_dual (net := storZeroCostNet) (net' := auxNet)
        (load := storCexLoad) rfl rfl rfl rfl rfl rfl rfl haux
  have hgap : storageEmissions storZeroCostNet storCexOptPrimal =
      storageCombinedDualObj storZeroCostNet storCexLoad storCexCombDual := by
    rw [storageEmissions_def, storageCombinedDualObj_def]
    simp [storZeroCostNet, storCexLoad, cexLoad, storCexOptPrimal, storCexCombDual,
      Fin.sum_univ_two]; norm_num
  refine ⟨storageCombinedOptimal_of_eq_dualObj hcombHat hp hgap,
    storageCombinedDualOptimal_of_eq_emissions hcombHat hp hgap,
    storageDCOPFOptimal_of_eq_dualObj hxCand hd hcostCand, ?_, ?_, ?_⟩
  · intro g t
    rw [storageGenCarbonBestResp_iff]
    refine ⟨?_, fun _ _ ↦ ?_⟩
    · fin_cases g <;> rw [storageGenLMPBestResp_iff] <;>
        simp [storZeroCostNet, storCexDual, storCexCandPrimal]
      norm_num
    · fin_cases g <;>
        simp [storageExtendedLME_def, storZeroCostNet, storCexDual, storCexCombDual]
  · intro s
    rw [storageCarbonBestResp_iff]
    refine ⟨(storageLMPBestResp_iff _ _ _ _ _ _).mpr ⟨?_, fun _ _ _ _ ↦ by simp [storCexDual]⟩,
      fun _ _ _ _ ↦ by simp [storageExtendedLME_def, storZeroCostNet, storCexDual,
        storCexCombDual]⟩
    rw [storageFeasibleTraj_iff]
    exact ⟨rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl,
      fun _ ↦ by simp [storZeroCostNet, storCexCandPrimal], fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  · intro hopt
    have hle := ((storageCombinedOptimal_iff _ _ _ _).mp hopt).2 storCexOptPrimal storCexDual
      hcombHat
    rw [storageEmissions_def, storageEmissions_def] at hle
    simp [storZeroCostNet, storCexCandPrimal, storCexOptPrimal, Fin.sum_univ_two] at hle; linarith

end ComplementarityCounterexamples

section DualUniquenessCounterexamples

/-- **Counterexample to dual uniqueness in `Corollary 1` and `Theorem 2`**: for any
Combined-Model feasible pair `(x, d)` and any optimal Combined-Model dual `p`, shifting along the
ray `lam = -1` produces a distinct optimal Combined-Model dual `p' ≠ p` with the same extended LME
vector. Thus the Combined Model dual solution is never unique whenever it exists. -/
theorem counterexample_combined_dual_never_unique {N G L : Type*}
    [Fintype N] [Fintype G] [Fintype L] [DecidableEq N]
    {net : GridNetwork N G L} {load : N → ℝ}
    {x : DCOPFPrimal N G L} {d : DCOPFDual N G L} {p : CombinedDual N G L}
    (hxd : CombinedFeasible net load x d) (hp : CombinedDualOptimal net load p) :
    ∃ p' : CombinedDual N G L,
      CombinedDualOptimal net load p' ∧ p' ≠ p ∧ extendedLME d p' = extendedLME d p := by
  obtain ⟨hopt', hlme', _⟩ := combinedDualOptimal_rayShift hxd hp (by norm_num : (-1 : ℝ) ≤ 0)
  refine ⟨combinedDualRayShift x d p (-1), hopt', fun heq ↦ ?_, hlme'⟩
  have hpo : (combinedDualRayShift x d p (-1)).pO = p.pO := congrArg CombinedDual.pO heq
  rw [combinedDualRayShift_pO] at hpo; linarith

/-- Concrete non-uniqueness witness on `twoBusNet` (`transLoad`): there is no unique optimal
Combined-Model dual. -/
theorem twoBus_combinedDualOptimal_not_unique :
    ¬ ∃! p : CombinedDual (Fin 2) (Fin 2) (Fin 1), CombinedDualOptimal twoBusNet transLoad p := by
  rintro ⟨p, hp, huniq⟩
  obtain ⟨p', hp', hne, _⟩ := counterexample_combined_dual_never_unique transCombFeasible hp
  exact hne (huniq p' hp')

end DualUniquenessCounterexamples

section RuizTransposeCounterexamples

/-- Three-bus triangle network (`N = Fin 3`, `G = Fin 2` at buses `0` and `2`, `L = Fin 3` lines
`(0, 1)`, `(1, 2)`, `(0, 2)` with unit susceptance `1` and thermal limits `![200, 200, 50]`),
witnessing the Ruiz et al. (2010) PTDF matrix transpose discrepancy. -/
def threeBusTriangleNet : GridNetwork (Fin 3) (Fin 2) (Fin 3) where
  genBus := ![0, 2]
  lineFrom := ![0, 1, 0]
  lineTo := ![1, 2, 2]
  admittance _ := 1
  fMax := ![200, 200, 50]
  pMin _ := 0
  pMax _ := 200
  cost := ![0, 1]
  sigma := ![0, 1]

/-- Exact PTDF matrix for `threeBusTriangleNet` with Bus 2 as slack:
row `(0, 1)` is `(1/3, -1/3, 0)`, row `(1, 2)` is `(1/3, 2/3, 0)`, and row `(0, 2)` is
`(2/3, 1/3, 0)`. -/
noncomputable def triPTDF : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun l i ↦
    match l, i with
    | 0, 0 => 1 / 3  | 0, 1 => -1 / 3
    | 1, 0 => 1 / 3  | 1, 1 => 2 / 3
    | 2, 0 => 2 / 3  | 2, 1 => 1 / 3
    | _, _ => 0

/-- Demand vector `![0, 0, 150]` on `threeBusTriangleNet`. -/
def triLoad : Fin 3 → ℝ := ![0, 0, 150]

/-- Optimal DC-OPF dispatch on `threeBusTriangleNet`: `P^G = ![75, 75]`, `f = ![25, 25, 50]`,
`θ = ![50, 25, 0]`. -/
def triPrimal : DCOPFPrimal (Fin 3) (Fin 2) (Fin 3) :=
  ⟨![75, 75], ![25, 25, 50], ![50, 25, 0]⟩

/-- Optimal DC-OPF dual on `threeBusTriangleNet`: `π = ![0, 1/2, 1]`, `z = ![1/2, 1/2, -1/2]`,
`ρ⁺ = ![0, 0, -3/2]`. -/
noncomputable def triDual : DCOPFDual (Fin 3) (Fin 2) (Fin 3) :=
  ⟨![1 / 2, 1 / 2, -1 / 2], ![0, 1 / 2, 1], ![0, 0, -3 / 2], fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩

/-- Optimal Combined Model dual on `threeBusTriangleNet`: `p_π = ![0, 1/2, 1]`,
`p_z = ![-1/2, -1/2, 1/2]`, `p^+_ρ = ![0, 0, -3/2]`, `p_o = 0`. -/
noncomputable def triCombDual : CombinedDual (Fin 3) (Fin 2) (Fin 3) :=
  ⟨fun l ↦ -triDual.z l, triDual.pi, triDual.rhoPos, triDual.rhoNeg, triDual.gammaPos,
    triDual.gammaNeg, 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩

/-- Indexing bijection `M ≃ Unit ⊕ K` between the two marginal generators `M = {0, 1}` and the
balance/tight-line rows `Unit ⊕ {2}` on `threeBusTriangleNet`. -/
def triMargEquiv :
    (Finset.univ : Finset (Fin 2)) ≃ Unit ⊕ ({(2 : Fin 3)} : Finset (Fin 3)) where
  toFun g := if g.1 = 0 then Sum.inl () else Sum.inr ⟨2, Finset.mem_singleton_self 2⟩
  invFun
    | .inl () => ⟨0, Finset.mem_univ 0⟩ | .inr _ => ⟨1, Finset.mem_univ 1⟩
  left_inv g := by rcases g with ⟨g, _⟩; fin_cases g <;> rfl
  right_inv r := by
    cases r with
    | inl u => cases u; rfl
    | inr l => rcases l with ⟨l, hl⟩; have hl2 : l = 2 := Finset.mem_singleton.mp hl; subst hl2; rfl

/-- **Counterexample to the transposed Ruiz PTDF matrix (Section 2.1 Eq. and `Corollary 2`)**: on
`threeBusTriangleNet` with tight line `2 = (0, 2)` and marginal generators `M = {0, 1}`, the true
LME vector is `![0, 1/2, 1]`. At Bus 1, the corrected Ruiz matrix `R = [[1, 1], [2/3, 0]]` yields
`R⁻¹ * [1, 1/3] = [1/2, 1/2]` and LME `1/2 = extendedLME`, whereas the paper's transposed matrix
`Rᵀ = [[1, 2/3], [1, 0]]` yields `(Rᵀ)⁻¹ * [1, 1/3] = [1/3, 1]` (summing to `4/3 ≠ 1`) and wrong
LME `1 ≠ 1/2`. -/
theorem counterexample_ruiz_ptdf_transpose :
    let M : Finset (Fin 2) := Finset.univ
    let K : Finset (Fin 3) := {2}
    let R := (ruizMatrix threeBusTriangleNet triPTDF M K).submatrix id triMargEquiv.symm
    let sig : Unit ⊕ K → ℝ := fun r ↦ threeBusTriangleNet.sigma (triMargEquiv.symm r).1
    let rhs := ruizRhs triPTDF K 1
    IsPTDFMatrix threeBusTriangleNet triPTDF ∧
      CombinedOptimal threeBusTriangleNet triLoad triPrimal triDual ∧
      CombinedDualOptimal threeBusTriangleNet triLoad triCombDual ∧
      extendedLME triDual triCombDual = ![0, 1 / 2, 1] ∧
      sig ⬝ᵥ (R⁻¹ *ᵥ rhs) = extendedLME triDual triCombDual 1 ∧
      sig ⬝ᵥ ((Rᵀ)⁻¹ *ᵥ rhs) = 1 ∧
      sig ⬝ᵥ ((Rᵀ)⁻¹ *ᵥ rhs) ≠ extendedLME triDual triCombDual 1 := by
  dsimp only
  let M : Finset (Fin 2) := Finset.univ
  let K : Finset (Fin 3) := {2}
  let R : Matrix (Unit ⊕ K) (Unit ⊕ K) ℝ :=
    (ruizMatrix threeBusTriangleNet triPTDF M K).submatrix id triMargEquiv.symm
  let sig : Unit ⊕ K → ℝ := fun r ↦ threeBusTriangleNet.sigma (triMargEquiv.symm r).1
  let rhs : Unit ⊕ K → ℝ := ruizRhs triPTDF K 1
  have hPsi : IsPTDFMatrix threeBusTriangleNet triPTDF := by
    rw [isPTDFMatrix_iff]
    intro δ hδ
    rw [Fin.sum_univ_three] at hδ
    refine ⟨![(2 / 3) * δ 0 + (1 / 3) * δ 1, (1 / 3) * δ 0 + (2 / 3) * δ 1, 0], fun l ↦ ?_,
      fun i ↦ ?_⟩
    · fin_cases l <;>
        simp [threeBusTriangleNet, triPTDF, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    · simp_rw [Finset.sum_filter, Fin.sum_univ_three]
      fin_cases i <;>
        simp [threeBusTriangleNet, triPTDF, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
        linarith
  have hx : DCOPFFeasible threeBusTriangleNet triLoad triPrimal := by
    rw [dcopfFeasible_iff]
    refine ⟨fun l ↦ by fin_cases l <;> simp [threeBusTriangleNet, triPrimal]; norm_num,
      fun i ↦ ?_,
      fun l ↦ by fin_cases l <;> simp [threeBusTriangleNet, triPrimal] <;> norm_num,
      fun l ↦ by fin_cases l <;> simp [threeBusTriangleNet, triPrimal] <;> norm_num,
      fun g ↦ by fin_cases g <;> simp [threeBusTriangleNet, triPrimal] <;> norm_num,
      fun g ↦ by fin_cases g <;> simp [threeBusTriangleNet, triPrimal]⟩
    simp_rw [Finset.sum_filter, Fin.sum_univ_two, Fin.sum_univ_three]
    fin_cases i <;> simp [threeBusTriangleNet, triLoad, triPrimal] <;> norm_num
  have hd : DCOPFDualFeasible threeBusTriangleNet triDual := by
    rw [dcopfDualFeasible_iff]
    refine ⟨fun g ↦ by fin_cases g <;> simp [threeBusTriangleNet, triDual],
      fun l ↦ by fin_cases l <;> simp [threeBusTriangleNet, triDual] <;> norm_num,
      fun i ↦ ?_,
      fun l ↦ by fin_cases l <;> simp [triDual]; norm_num,
      fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    simp_rw [Finset.sum_filter, Fin.sum_univ_three]
    fin_cases i <;> simp [threeBusTriangleNet, triDual] <;> norm_num
  have hcomb : CombinedFeasible threeBusTriangleNet triLoad triPrimal triDual := by
    rw [combinedFeasible_iff]
    refine ⟨hx, hd, ?_⟩
    rw [dcopfCost_def, dcopfDualObj_def, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp [threeBusTriangleNet, triLoad, triPrimal, triDual]; norm_num
  have hp : CombinedDualFeasible threeBusTriangleNet triLoad triCombDual :=
    combinedDualFeasible_of_dcopfDual (net := threeBusTriangleNet) (load := triLoad)
      rfl rfl rfl rfl rfl hd
  have hgap : dcopfEmissions threeBusTriangleNet triPrimal =
      combinedDualObj threeBusTriangleNet triLoad triCombDual := by
    rw [dcopfEmissions_def, combinedDualObj_def, Fin.sum_univ_two, Fin.sum_univ_three,
      Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [threeBusTriangleNet, triLoad, triPrimal, triCombDual, triDual]; norm_num
  have hlme : extendedLME triDual triCombDual = ![0, 1 / 2, 1] := by
    ext i; fin_cases i <;> simp [extendedLME_apply, triDual, triCombDual]
  let k0 : K := ⟨2, Finset.mem_singleton_self 2⟩
  have hk_eq : ∀ k : K, k = k0 := fun ⟨l, hl⟩ ↦ Subtype.ext (Finset.mem_singleton.mp hl)
  let Rinv : Matrix (Unit ⊕ K) (Unit ⊕ K) ℝ := Matrix.of fun r c ↦
    match r, c with
    | .inl (), .inl () => 0 | .inl (), .inr _ => 3 / 2
    | .inr _, .inl () => 1  | .inr _, .inr _ => -3 / 2
  have hsumK : ∀ f : K → ℝ, ∑ k : K, f k = f k0 := fun f ↦
    Fintype.sum_eq_single k0 fun k hk ↦ absurd (hk_eq k) hk
  have hRR : R * Rinv = 1 :=
    unitSum_mul_eq_one k0 hk_eq
      (by simp [R, Rinv, triMargEquiv])
      (by simp [R, Rinv, triMargEquiv]; norm_num)
      (by simp [R, Rinv, k0, threeBusTriangleNet, triPTDF, triMargEquiv])
      (by simp [R, Rinv, k0, threeBusTriangleNet, triPTDF, triMargEquiv])
  have hRunit : IsUnit R.det := isUnit_det_of_mul_eq_one hRR
  have hRTunit : IsUnit (Rᵀ).det := by rwa [Matrix.det_transpose]
  have hopt : CombinedOptimal threeBusTriangleNet triLoad triPrimal triDual :=
    combinedOptimal_of_eq_dualObj hcomb hp hgap
  have hpOpt : CombinedDualOptimal threeBusTriangleNet triLoad triCombDual :=
    combinedDualOptimal_of_eq_emissions hcomb hp hgap
  have hcorrect : sig ⬝ᵥ (R⁻¹ *ᵥ rhs) = extendedLME triDual triCombDual 1 :=
    (extendedLME_eq_ruiz_ptdf_inv triMargEquiv 1 hPsi hopt hpOpt
      (fun g _ ↦ by fin_cases g <;> simp [threeBusTriangleNet, triPrimal] <;> norm_num)
      (fun l hl ↦ by
        fin_cases l
        · simp [threeBusTriangleNet, triPrimal]; norm_num
        · simp [threeBusTriangleNet, triPrimal]; norm_num
        · exact absurd (Finset.mem_singleton_self (2 : Fin 3)) hl)
      hRunit).symm
  let w : Unit ⊕ K → ℝ := fun r ↦ match r with | .inl () => 1 / 3 | .inr _ => 1
  have hRTw : Rᵀ *ᵥ w = rhs := by
    ext r
    cases r with
    | inl u =>
      cases u; rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, hsumK]
      simp [R, w, rhs, k0, threeBusTriangleNet, triPTDF, triMargEquiv]; norm_num
    | inr r =>
      rw [hk_eq r, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, hsumK]
      simp [R, w, rhs, k0, threeBusTriangleNet, triPTDF, triMargEquiv]
  have hRTinv : (Rᵀ)⁻¹ *ᵥ rhs = w := by
    calc (Rᵀ)⁻¹ *ᵥ rhs = (Rᵀ)⁻¹ *ᵥ (Rᵀ *ᵥ w) := by rw [hRTw]
      _ = ((Rᵀ)⁻¹ * Rᵀ) *ᵥ w := Matrix.mulVec_mulVec _ _ _
      _ = w := by rw [Matrix.nonsing_inv_mul _ hRTunit, Matrix.one_mulVec]
  have hwrong : sig ⬝ᵥ ((Rᵀ)⁻¹ *ᵥ rhs) = 1 := by
    rw [hRTinv, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, hsumK]
    simp [sig, w, threeBusTriangleNet, triMargEquiv]
  have hne : sig ⬝ᵥ ((Rᵀ)⁻¹ *ᵥ rhs) ≠ extendedLME triDual triCombDual 1 := by
    rw [hwrong, hlme]; norm_num
  exact ⟨hPsi, hopt, hpOpt, hlme, hcorrect, hwrong, hne⟩

end RuizTransposeCounterexamples

section CombinedLPDualSignCounterexamples

/-- Constraint matrix `A = [[1, 1]]` for the Appendix D Combined LP Dual sign counterexample. -/
def cexLPMat : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1

/-- Right-hand side `b = ![1]` for the Appendix D Combined LP Dual sign counterexample. -/
def cexLPb : Fin 1 → ℝ := ![1]

/-- Primary cost vector `c = ![1, 2]` for the Appendix D Combined LP Dual sign counterexample. -/
def cexLPc : Fin 2 → ℝ := ![1, 2]

/-- Secondary objective `cHat = ![0, 10]` for the Appendix D Combined LP Dual sign
counterexample. -/
def cexLPcHat : Fin 2 → ℝ := ![0, 10]

/-- **Counterexample to the `\pi_D \ge 0` sign in Appendix D `Eq. (Combined LP Dual)`**: on the
1-row, 2-column standard-form LP `(cexLPMat, cexLPb, cexLPc, cexLPcHat)`, the unique primal optimum
is `x* = ![1, 0]` (`p* = ![1]`) with optimal secondary objective `cHat ⬝ᵥ x* = 0`. Under the paper's
constraint `∀ j, 0 ≤ piD j`, the triple `(piD, piP, piO) = (![0, 2], ![-2], 2)` satisfies all
constraints of `Eq. (Combined LP Dual)` yet achieves dual objective `2 > 0 = cHat ⬝ᵥ x*`, violating
LP weak duality; under the corrected sign `piD ≤ 0` (`LinearProgramming.IsCombinedLPDualOptimal`),
`(0, 0, 0)` attains strong duality with objective `0`. -/
theorem counterexample_combined_lp_dual_sign :
    let xStar : Fin 2 → ℝ := ![1, 0]
    let pStar : Fin 1 → ℝ := ![1]
    let piD : Fin 2 → ℝ := ![0, 2]
    let piP : Fin 1 → ℝ := ![-2]
    let piO : ℝ := 2
    LinearProgramming.IsCombinedLPOptimal cexLPMat cexLPb cexLPc cexLPcHat xStar pStar ∧
      (cexLPMat *ᵥ piD - piO • cexLPb = 0) ∧
      (∀ j : Fin 2, 0 ≤ piD j) ∧
      (∀ j : Fin 2, (cexLPMatᵀ *ᵥ piP + piO • cexLPc) j ≤ cexLPcHat j) ∧
      cexLPcHat ⬝ᵥ xStar < cexLPc ⬝ᵥ piD + cexLPb ⬝ᵥ piP ∧
      ¬ LinearProgramming.IsCombinedLPDualFeasible cexLPMat cexLPb cexLPc cexLPcHat piD piP piO ∧
      LinearProgramming.IsCombinedLPDualOptimal cexLPMat cexLPb cexLPc cexLPcHat 0 0 0 := by
  dsimp only
  let xStar : Fin 2 → ℝ := ![1, 0]
  let pStar : Fin 1 → ℝ := ![1]
  let piD : Fin 2 → ℝ := ![0, 2]
  let piP : Fin 1 → ℝ := ![-2]
  let piO : ℝ := 2
  have hfeas : LinearProgramming.IsCombinedLPFeasible cexLPMat cexLPb cexLPc xStar pStar := by
    rw [LinearProgramming.isCombinedLPFeasible_iff, LinearProgramming.isPrimalFeasible_iff,
      LinearProgramming.isDualFeasible_iff]
    refine ⟨⟨?_, fun j ↦ by fin_cases j <;> simp [xStar]⟩,
      fun j ↦ by fin_cases j <;> simp [cexLPMat, cexLPc, pStar, Matrix.mulVec, dotProduct], ?_⟩
    · ext i; fin_cases i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp [cexLPMat, cexLPb, xStar]
    · rw [dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one]
      simp [cexLPc, cexLPb, xStar, pStar]
  have hopt : LinearProgramming.IsCombinedLPOptimal cexLPMat cexLPb cexLPc cexLPcHat xStar
      pStar := by
    rw [LinearProgramming.isCombinedLPOptimal_iff]
    refine ⟨hfeas, fun x' p' h' ↦ ?_⟩
    rw [LinearProgramming.isCombinedLPFeasible_iff, LinearProgramming.isPrimalFeasible_iff] at h'
    rw [dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [cexLPcHat, xStar, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, mul_zero,
      add_zero, zero_add]
    linarith [h'.1.2 1]
  have hEq1 : cexLPMat *ᵥ piD - piO • cexLPb = 0 := by
    ext i; fin_cases i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; simp [cexLPMat, cexLPb, piD, piO]
  have hNonneg : ∀ j : Fin 2, 0 ≤ piD j := fun j ↦ by fin_cases j <;> simp [piD]
  have hIneq : ∀ j : Fin 2, (cexLPMatᵀ *ᵥ piP + piO • cexLPc) j ≤ cexLPcHat j := fun j ↦ by
    fin_cases j
    · simp [cexLPMat, cexLPc, cexLPcHat, piP, piO]
    · simp [cexLPMat, cexLPc, cexLPcHat, piP, piO]; norm_num
  have hGapViol : cexLPcHat ⬝ᵥ xStar < cexLPc ⬝ᵥ piD + cexLPb ⬝ᵥ piP := by
    rw [dotProduct, dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_one]
    simp [cexLPcHat, cexLPc, cexLPb, xStar, piD, piP]
  have hNotCorr : ¬ LinearProgramming.IsCombinedLPDualFeasible cexLPMat cexLPb cexLPc cexLPcHat
      piD piP piO := by
    intro h; rw [LinearProgramming.isCombinedLPDualFeasible_iff] at h
    have h1 := h.2.1 1; simp [piD] at h1; linarith
  have hZeroFeas : LinearProgramming.IsCombinedLPDualFeasible cexLPMat cexLPb cexLPc cexLPcHat
      0 0 0 := by
    rw [LinearProgramming.isCombinedLPDualFeasible_iff]
    exact ⟨by simp, fun _ ↦ le_rfl, fun j ↦ by fin_cases j <;> simp [cexLPcHat]⟩
  have hZeroOpt : LinearProgramming.IsCombinedLPDualOptimal cexLPMat cexLPb cexLPc cexLPcHat
      0 0 0 := by
    refine ⟨hZeroFeas, fun piD' piP' piO' h' ↦ ?_⟩
    have hwd := LinearProgramming.combinedLP_weak_duality hfeas h'
    have hx0 : cexLPcHat ⬝ᵥ xStar = 0 := by
      rw [dotProduct, Fin.sum_univ_two]; simp [cexLPcHat, xStar]
    simpa [hx0] using hwd
  exact ⟨hopt, hEq1, hNonneg, hIneq, hGapViol, hNotCorr, hZeroOpt⟩

end CombinedLPDualSignCounterexamples

section FreundAndStorageDualSignCounterexamples

/-- **Counterexample to unguarded differentiability in `Lemma 1`**
(`README.md#formalization-notes` Item 5): without uniqueness or basis nondegeneracy,
`min {x₀ + x₁ : (1 + α) x₀ + x₁ = 1, x ≥ 0}` has optimal value `z(α) = (1 + α)⁻¹` for `α ≥ 0` and
`z(α) = 1` for `-1 < α ≤ 0`, failing to be differentiable at `0`. -/
theorem counterexample_freund_kink_not_differentiableAt :
    ∃ (A G : Matrix (Fin 1) (Fin 2) ℝ) (b : Fin 1 → ℝ) (c : Fin 2 → ℝ) (z : ℝ → ℝ),
      (∀ α ∈ Set.Ioi (-1 : ℝ),
        (∃ x, LinearProgramming.IsPrimalOptimal (A + α • G) b c x ∧ z α = c ⬝ᵥ x)) ∧
      ¬ DifferentiableAt ℝ z 0 :=
  LinearProgramming.exists_freund_kink_not_differentiableAt_fin2

/-- **Counterexample to the `p_o`/`p_E` sign convention in Appendix B
`Eq. (Combined Storage Dual)`** (`README.md#formalization-notes` Item 6): on
`twoBusStorageNet 100` (`Figure 5`), (1) under `p_o < 0`,
Appendix B constraints `0 ≤ p_E ≤ p_o E^{max}` are strictly infeasible; (2) if `p_o = 1 > 0` is
allowed, taking primal-side variables equal to `withStorPrimal` and dual-side multipliers equal to
`2 • withStorDual` satisfies the Appendix B equations verbatim yet attains dual objective
`600 > 200 = E*`, violating LP weak duality (and failing `StorageCombinedDualFeasible`). -/
theorem counterexample_storage_combined_dual_sign :
    let net := twoBusStorageNet 100
    (∀ pO : ℝ, pO < 0 → ¬ ∃ pE : ℝ, 0 ≤ pE ∧ pE ≤ pO * net.eMax 0) ∧
    ∃ p : StorageCombinedDual (Fin 2) (Fin 2) (Fin 1) (Fin 1) 2,
      p.pO = 1 ∧
      (∀ g t, -p.pO * net.cost g + p.pPi (net.genBus g) t + p.pGammaPos g t +
        p.pGammaNeg g t = net.sigma g) ∧
      (∀ l t, net.admittance l * (p.pTheta (net.lineFrom l) t - p.pTheta (net.lineTo l) t) -
        p.pF l t = 0) ∧
      (∀ i t, (∑ g with net.genBus g = i, p.pPG g t) -
        (∑ s with net.storBus s = i, (p.pCh s t - p.pDis s t)) -
        (∑ l with net.lineFrom l = i, p.pF l t) +
        (∑ l with net.lineTo l = i, p.pF l t) = p.pO * storLoad i t) ∧
      (∀ l t, -p.pO * net.fMax l ≤ p.pF l t ∧ p.pF l t ≤ p.pO * net.fMax l) ∧
      (∀ g t, p.pO * net.pMin g t ≤ p.pPG g t ∧ p.pPG g t ≤ p.pO * net.pMax g t) ∧
      (∀ s (t : Fin 2), 0 ≤ p.pE s t.succ ∧ p.pE s t.succ ≤ p.pO * net.eMax s) ∧
      (∀ s, p.pE s 0 = 0) ∧
      (∀ s (t : Fin 2),
        net.eta * p.pCh s t - net.eta⁻¹ * p.pDis s t + p.pE s t.castSucc = p.pE s t.succ) ∧
      (∀ s t, 0 ≤ p.pCh s t ∧ 0 ≤ p.pDis s t) ∧
      (∀ l t, p.pZ l t + p.pRhoPos l t + p.pRhoNeg l t -
        p.pPi (net.lineFrom l) t + p.pPi (net.lineTo l) t = 0) ∧
      (∀ i t, (∑ l with net.lineFrom l = i, net.admittance l * p.pZ l t) -
        (∑ l with net.lineTo l = i, net.admittance l * p.pZ l t) = 0) ∧
      (∀ s t, net.eta * p.pAlpha s t - p.pPi (net.storBus s) t + p.pTauPos s t = 0) ∧
      (∀ s t, -net.eta⁻¹ * p.pAlpha s t + p.pPi (net.storBus s) t + p.pTauNeg s t = 0) ∧
      (∀ s t, p.pBetaPos s t + p.pBetaNeg s t + nextAlpha p.pAlpha s t - p.pAlpha s t = 0) ∧
      (∀ l t, p.pRhoPos l t ≤ 0 ∧ 0 ≤ p.pRhoNeg l t) ∧
      (∀ g t, p.pGammaPos g t ≤ 0 ∧ 0 ≤ p.pGammaNeg g t) ∧
      (∀ s t, p.pBetaPos s t ≤ 0 ∧ 0 ≤ p.pBetaNeg s t ∧ 0 ≤ p.pTauPos s t ∧ 0 ≤ p.pTauNeg s t) ∧
      storageEmissions net withStorPrimal < storageCombinedDualObj net storLoad p ∧
      ¬ StorageCombinedDualFeasible net storLoad p := by
  dsimp only
  refine ⟨fun pO hpO ⟨pE, h0, hle⟩ ↦ by simp [twoBusStorageNet] at hle; linarith, ?_⟩
  let p : StorageCombinedDual (Fin 2) (Fin 2) (Fin 1) (Fin 1) 2 :=
    ⟨fun _ _ ↦ 0, fun i t ↦ 2 * withStorDual.pi i t, fun _ _ ↦ 0, fun _ _ ↦ 0,
      fun g t ↦ 2 * withStorDual.gammaPos g t, fun _ _ ↦ 0,
      fun s t ↦ 2 * withStorDual.alpha s t, fun _ _ ↦ 0,
      fun s t ↦ 2 * withStorDual.betaNeg s t, fun _ _ ↦ 0, fun _ _ ↦ 0, 1,
      withStorPrimal.gen, withStorPrimal.flow, withStorPrimal.angle,
      withStorPrimal.charge, withStorPrimal.discharge, withStorPrimal.soc⟩
  have hfeas := ((storageCombinedFeasible_iff _ _ _ _).mp
    ((storageCombinedOptimal_iff _ _ _ _).mp twoBus_withStorage_example.1).1).1
  rcases (storageDCOPFFeasible_iff _ _ _).mp hfeas with
    ⟨hkvl, hfb, hfmax, hfmin, hpmax, hpmin, hsoc0, hsocmin, hsocmax, hsoclink, hch, hdis⟩
  refine ⟨p, rfl, fun g t ↦ by
      fin_cases g <;> fin_cases t <;> simp [p, twoBusStorageNet, withStorDual] <;> norm_num,
    hkvl, fun i t ↦ by dsimp only [p]; rw [one_mul]; linarith [hfb i t],
    fun l t ↦ ⟨by simpa [p] using hfmin l t, by simpa [p] using hfmax l t⟩,
    fun g t ↦ ⟨by simpa [p] using hpmin g t, by simpa [p] using hpmax g t⟩,
    fun s t ↦ ⟨hsocmin s t, by simpa [p] using hsocmax s t⟩, hsoc0,
    fun s t ↦ by dsimp only [p]; linarith [hsoclink s t], fun s t ↦ ⟨hch s t, hdis s t⟩,
    fun l t ↦ by fin_cases l; fin_cases t <;> simp [p, twoBusStorageNet, withStorDual],
    fun _ _ ↦ by simp [p],
    fun s t ↦ by fin_cases s; fin_cases t <;> simp [p, twoBusStorageNet, withStorDual],
    fun s t ↦ by fin_cases s; fin_cases t <;> simp [p, twoBusStorageNet, withStorDual],
    fun s t ↦ by fin_cases s; fin_cases t <;> simp [p, withStorDual, nextAlpha_def],
    fun _ _ ↦ ⟨le_rfl, le_rfl⟩,
    fun g t ↦ ⟨by fin_cases g <;> simp [p, withStorDual], le_rfl⟩,
    fun s t ↦ ⟨le_rfl, by fin_cases t <;> simp [p, withStorDual], le_rfl, le_rfl⟩, ?_, ?_⟩
  · rw [storageEmissions_def, storageCombinedDualObj_def]
    simp [p, twoBusStorageNet, storLoad, withStorPrimal, withStorDual, Fin.sum_univ_two]; norm_num
  · intro h; rcases (storageCombinedDualFeasible_iff _ _ _).mp h with
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpO_le, _⟩
    simp [p] at hpO_le; linarith

end FreundAndStorageDualSignCounterexamples

end
end Papers.arxiv_2603_19530
