module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohan Lu, Kenneth R. Brown, "Building codes
   with transversal CCZ using projective geometry and SAT solvers", arXiv:2610.09341 (v2),
   https://arxiv.org/abs/2610.09341. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_09341.BooleanReedMuller
public import Papers.arxiv_2610_09341.CodeOperations

/-!
# Transversal CCZ Criteria, Diagonal Cliffords, and Signed-Weight Systems

Formalizes Section 3.2 and Appendices C.2–C.4 of Lu and Brown (`arXiv:2610.09341v2`):
1. Eighth-root-of-unity & diagonal qubit operator algebra (`omega8_*`, `cczPhaseSign_*`,
   `diagQubitOp_cosetLogicalKet_eq_smul_iff`, `realizesLogicalCCZ_diagQubitOp_omega8_iff`).
2. Campbell–Howard criterion (`\label{thm:exp-NS}`, `\label{app:exp-ch-proof}`): normal forms
   (`isDiagCliffordProduct_iff`, `isDiagCliffordOp_iff`, `isSingleQubitDiagCliffordOp_iff`),
   global-phase-invariant necessity, and constructive sufficiency.
3. Signed weight and `T/T^\dagger` overlap criterion (`\label{prop:exp-signed-overlaps}`).
4. Modulo-4 linear system (`\label{cor:exp-Z4}`).
5. Block signed-weight criterion on `FGBlockCoord` (`\label{prop:exp-blockcriterion}`).

## Source correspondence

* `arXiv:2610.09341v2`: Section 3.2 (`sections/expedited_criterion.tex`, lines 196–371) and
  Appendices C.2–C.4 (`sections/expedited_appendix_artifacts.tex`, lines 433–561).

-/

public section

namespace Papers.arxiv_2610_09341

open InformationTheory Matrix TauCeti

/-! ### 1. Eighth-root-of-unity and diagonal qubit operator algebra -/

/-- `omega8 ≠ 0`. -/
theorem omega8_ne_zero : omega8 ≠ 0 := by rw [omega8_def]; exact Complex.exp_ne_zero _

/-- `omega8 ^ 2 = i`. -/
theorem omega8_pow_two : omega8 ^ 2 = Complex.I := by
  rw [omega8_def, ← Complex.exp_nat_mul, show (2 : ℕ) * (2 * Real.pi * Complex.I / 8) =
    (Real.pi / 2) * Complex.I by push_cast; ring, Complex.exp_mul_I]
  simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]

/-- `omega8 ^ 4 = -1`. -/
theorem omega8_pow_four : omega8 ^ 4 = -1 := by
  rw [show omega8 ^ 4 = (omega8 ^ 2) ^ 2 by ring, omega8_pow_two, Complex.I_sq]

/-- `omega8 ^ 8 = 1`. -/
theorem omega8_pow_eight : omega8 ^ 8 = 1 := by
  rw [show omega8 ^ 8 = (omega8 ^ 4) ^ 2 by ring, omega8_pow_four]; norm_num

/-- `omega8 ^ a = 1 ↔ 8 ∣ a` for integer exponents `a : ℤ`. -/
theorem omega8_zpow_eq_one_iff {a : ℤ} : omega8 ^ a = 1 ↔ (8 : ℤ) ∣ a := by
  rw [omega8_def, ← Complex.exp_int_mul, ← Complex.exp_zero, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, Int.cast_injective (mul_right_cancel₀
    (by simp [Real.pi_ne_zero, Complex.I_ne_zero] : (2 : ℂ) * Real.pi * Complex.I ≠ 0)
    (by push_cast; linear_combination 8 * hk))⟩, fun ⟨k, hk⟩ ↦ ⟨k, by rw [hk]; push_cast; ring⟩⟩

/-- `omega8 ^ a = omega8 ^ b ↔ a ≡ b [ZMOD 8]` for integer exponents `a, b : ℤ`. -/
theorem omega8_zpow_eq_zpow_iff {a b : ℤ} : omega8 ^ a = omega8 ^ b ↔ a ≡ b [ZMOD 8] := by
  rw [show (omega8 ^ a = omega8 ^ b) ↔ omega8 ^ (a - b) = 1 by
    rw [sub_eq_add_neg, zpow_add₀ omega8_ne_zero, _root_.zpow_neg,
      mul_inv_eq_one₀ (zpow_ne_zero b omega8_ne_zero)],
    omega8_zpow_eq_one_iff, dvd_sub_comm, ← Int.modEq_iff_dvd]

/-- `(-1)^{x₁ x₂ x₃} = ω^{4 x₁ x₂ x₃}`. -/
theorem cczPhaseSign_eq_omega8_zpow (x : Fin 3 → ZMod 2) :
    cczPhaseSign x = omega8 ^ (4 * cczCubicBit x) := by
  rw [cczPhaseSign_apply, cczCubicBit_apply]; split_ifs <;> simp [omega8_pow_four]

/-- Composition of `diagQubitOp φ` with `transversalT`. -/
theorem diagQubitOp_comp_transversalT {ι : Type*} [Fintype ι] (φ : (ι → ZMod 2) → ℂ) :
    diagQubitOp φ ∘ₗ transversalT =
      diagQubitOp fun v ↦ φ v * omega8 ^ (hammingNorm v : ℤ) := by
  rw [transversalT_def, diagQubitOp_comp]; rfl

/-- Equivalence between `diagQubitOp φ (cosetLogicalKet K S x) = α • cosetLogicalKet K S x`
and pointwise equality `φ (x ᵥ* K + y ᵥ* S) = α` on the coset `x ᵥ* K + S.generatedBy`. -/
theorem diagQubitOp_cosetLogicalKet_eq_smul_iff {ι σ : Type*} [Fintype ι]
    [Fintype σ] (K : Matrix (Fin 3) ι (ZMod 2)) (S : Matrix σ ι (ZMod 2))
    (φ : (ι → ZMod 2) → ℂ) (x : Fin 3 → ZMod 2) (α : ℂ) :
    diagQubitOp φ (cosetLogicalKet K S x) = α • cosetLogicalKet K S x ↔
      ∀ y : σ → ZMod 2, φ (x ᵥ* K + y ᵥ* S) = α := by
  have hc_ne : ((Real.sqrt ((2 : ℝ) ^ (NestedCSSCode.ofStacked K S).xStabRank) : ℂ))⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (pow_pos (by norm_num) _)).ne')
  refine ⟨fun h y ↦ ?_, fun h ↦ ?_⟩
  · have hpt := congrArg (fun q : QubitSpace ι ↦ q.ofLp (x ᵥ* K + y ᵥ* S)) h
    have hv : (x ᵥ* K + y ᵥ* S) - x ᵥ* K ∈ S.generatedBy := by
      rw [add_sub_cancel_left]; exact Matrix.mem_generatedBy_iff.mpr ⟨y, rfl⟩
    exact mul_right_cancel₀ hc_ne (by simpa [ofLp_cosetLogicalKet_of_mem hv] using hpt)
  · ext v; simp only [ofLp_diagQubitOp_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases hv : v - x ᵥ* K ∈ S.generatedBy
    · obtain ⟨y, hy⟩ := Matrix.mem_generatedBy_iff.mp hv
      rw [show v = x ᵥ* K + y ᵥ* S by rw [← sub_add_cancel v (x ᵥ* K), ← hy, add_comm], h y]
    · simp [ofLp_cosetLogicalKet_of_notMem hv]

/-- `diagQubitOp (ω^{ψ v})` realizes logical CCZ iff `ψ (x ᵥ* K + y ᵥ* S) ≡ 4 x₁ x₂ x₃ [ZMOD 8]`
for all `(x, y)`. -/
theorem realizesLogicalCCZ_diagQubitOp_omega8_iff {ι σ : Type*} [Fintype ι]
    [Fintype σ] (K : Matrix (Fin 3) ι (ZMod 2)) (S : Matrix σ ι (ZMod 2))
    (ψ : (ι → ZMod 2) → ℤ) :
    RealizesLogicalCCZ K S (diagQubitOp fun v ↦ omega8 ^ ψ v) ↔
      ∀ (x : Fin 3 → ZMod 2) (y : σ → ZMod 2),
        ψ (x ᵥ* K + y ᵥ* S) ≡ 4 * cczCubicBit x [ZMOD 8] := by
  rw [realizesLogicalCCZ_iff]; refine forall_congr' fun x ↦ ?_
  rw [diagQubitOp_cosetLogicalKet_eq_smul_iff, cczPhaseSign_eq_omega8_zpow]
  exact forall_congr' fun _ ↦ omega8_zpow_eq_zpow_iff

/-- Squaring a single-qubit phase gate gives Pauli `Z`: `S_j ∘ S_j = Z_j`. -/
theorem physS_comp_physS {ι : Type*} (j : ι) : physS j ∘ₗ physS j = physZ j := by
  rw [physS_def, physZ_def, diagQubitOp_comp]; congr 1; ext v; simp; split_ifs <;> ring

/-! ### 2. Campbell–Howard necessary and sufficient criterion (Theorem 3.3) -/

private lemma zmod2_eq_zero_or_one (b : ZMod 2) : b = 0 ∨ b = 1 :=
  (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) b

private lemma physS_eq_diagQubitOp {ι : Type*} (j : ι) :
    physS j = diagQubitOp fun v ↦ omega8 ^ (2 * bitLift (v j)) := by
  rw [physS_def]; congr 1; ext v; by_cases hv : v j = 0 <;> simp [hv, bitLift_def]

private lemma physZ_eq_diagQubitOp {ι : Type*} (j : ι) :
    physZ j = diagQubitOp fun v ↦ omega8 ^ (2 * (2 * bitLift (v j))) := by
  rw [physZ_def]; congr 1; ext v; by_cases hv : v j = 0 <;> simp [hv, bitLift_def]

private lemma physCZ_eq_diagQubitOp {ι : Type*} (j j' : ι) :
    physCZ j j' = diagQubitOp fun v ↦ omega8 ^ (4 * bitLift (v j) * bitLift (v j')) := by
  rw [physCZ_def]; congr 1; ext v; rw [bitLift_def, bitLift_def]
  rcases zmod2_eq_zero_or_one (v j) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (v j') with h2 | h2 <;> simp [h1, h2]

private lemma globalPhaseOp_eq_diagQubitOp {ι : Type*} (θ : ℝ) :
    (globalPhaseOp θ : QubitSpace ι →ₗ[ℂ] QubitSpace ι) =
      diagQubitOp fun _ ↦ Complex.exp (θ * Complex.I) := by
  ext ψ v; rw [globalPhaseOp_def, ofLp_diagQubitOp_apply]; rfl

private lemma diagQubitOp_pow {ι : Type*} (φ : (ι → ZMod 2) → ℂ) (n : ℕ) :
    diagQubitOp φ ^ n = diagQubitOp fun v ↦ φ v ^ n := by
  induction n with
  | zero => simp [Module.End.one_eq_id, ← diagQubitOp_one]; rfl
  | succ n ih => rw [pow_succ, Module.End.mul_eq_comp, ih, diagQubitOp_comp]; rfl

private lemma exists_mem_closure_diagQubitOp_prod {ι α : Type*}
    {gen : Set (QubitSpace ι →ₗ[ℂ] QubitSpace ι)} (s : Finset α)
    (op : α → QubitSpace ι →ₗ[ℂ] QubitSpace ι) (f : α → (ι → ZMod 2) → ℂ)
    (hgen : ∀ a ∈ s, op a ∈ Submonoid.closure gen ∧ op a = diagQubitOp (f a)) :
    ∃ C ∈ Submonoid.closure gen, C = diagQubitOp fun v ↦ ∏ a ∈ s, f a v := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨1, Submonoid.one_mem _, by rw [Module.End.one_eq_id, ← diagQubitOp_one]; rfl⟩
  | insert a s has ih =>
    obtain ⟨ha, ha_eq⟩ := hgen a (Finset.mem_insert_self a s)
    obtain ⟨Cs, hs, hs_eq⟩ := ih fun b hb ↦ hgen b (Finset.mem_insert_of_mem hb)
    exact ⟨op a * Cs, Submonoid.mul_mem _ ha hs, by
      rw [ha_eq, hs_eq, Module.End.mul_eq_comp, diagQubitOp_comp]
      congr 1; ext v; simp [Finset.prod_insert has]⟩

private lemma omega8_mul_int_eq_pow_mod {k m : ℤ} (hkm : k * m = 8) (hm : 0 < m) (a b : ℤ) :
    omega8 ^ (k * a * b) = (omega8 ^ (k * b)) ^ (a % m).toNat := by
  have hmod : k * a * b ≡ k * ((a % m).toNat : ℤ) * b [ZMOD 8] := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg a hm.ne'), Int.modEq_iff_dvd]
    exact ⟨-(a / m) * b, by linear_combination k * b * Int.mul_ediv_add_emod a m -
      (a / m) * b * hkm⟩
  rw [omega8_zpow_eq_zpow_iff.mpr hmod, ← zpow_natCast, ← _root_.zpow_mul]; congr 1; ring

private lemma prod_omega8_zpow {α : Type*} (s : Finset α) (e : α → ℤ) :
    ∏ a ∈ s, omega8 ^ e a = omega8 ^ (∑ a ∈ s, e a) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has, ih, zpow_add₀ omega8_ne_zero]

private lemma sum_diag_add_offdiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : ι → ι → ℤ) (v : ι → ZMod 2) :
    (∑ j : ι, F j j * bitLift (v j)) +
      (∑ j : ι, ∑ j' : ι, if j ≠ j' then F j j' * bitLift (v j) * bitLift (v j') else 0) =
      ∑ j : ι, ∑ j' : ι, F j j' * bitLift (v j) * bitLift (v j') := by
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ (fun j' ↦ F j j' * bitLift (v j) * bitLift (v j'))
    (Finset.mem_univ j), mul_assoc, show bitLift (v j) * bitLift (v j) = bitLift (v j) by
      rw [bitLift_def]; split_ifs <;> ring, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  exact congrArg _ (Finset.sum_congr (by ext j'; simp [Finset.mem_erase, ne_comm]) fun _ _ ↦ rfl)

private lemma physCZ_eq_diagQuad {ι : Type*} [Fintype ι] [DecidableEq ι] (j j' : ι) :
    physCZ j j' = diagQubitOp fun v ↦ omega8 ^ (2 *
      ((∑ r : ι, (0 : ι → ℤ) r * bitLift (v r)) + ∑ r : ι, ∑ s : ι,
        2 * (if r = j ∧ s = j' then (1 : ℤ) else 0) * bitLift (v r) * bitLift (v s))) := by
  rw [physCZ_eq_diagQubitOp]; congr 1; ext v; congr 1
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single j (fun _ _ hr ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hr])
    (by simp), Finset.sum_eq_single j' (fun _ _ hs ↦ by simp [hs]) (by simp)]; simp; ring

private lemma diagQuad_mul {ι : Type*} [Fintype ι] (θ₁ θ₂ : ℝ) (a₁ a₂ : ι → ℤ)
    (b₁ b₂ : ι → ι → ℤ) :
    (diagQubitOp fun v ↦ Complex.exp (θ₁ * Complex.I) * omega8 ^ (2 *
      ((∑ j : ι, a₁ j * bitLift (v j)) +
        ∑ j : ι, ∑ j' : ι, 2 * b₁ j j' * bitLift (v j) * bitLift (v j')))) *
    (diagQubitOp fun v ↦ Complex.exp (θ₂ * Complex.I) * omega8 ^ (2 *
      ((∑ j : ι, a₂ j * bitLift (v j)) +
        ∑ j : ι, ∑ j' : ι, 2 * b₂ j j' * bitLift (v j) * bitLift (v j')))) =
    diagQubitOp fun v ↦ Complex.exp (((θ₁ + θ₂ : ℝ) : ℂ) * Complex.I) * omega8 ^ (2 *
      ((∑ j : ι, (a₁ + a₂) j * bitLift (v j)) +
        ∑ j : ι, ∑ j' : ι, 2 * (b₁ + b₂) j j' * bitLift (v j) * bitLift (v j'))) := by
  rw [Module.End.mul_eq_comp, diagQubitOp_comp]; congr 1; ext v; simp only [Pi.mul_apply,
    Pi.add_apply, mul_mul_mul_comm, ← Complex.exp_add, ← zpow_add₀ omega8_ne_zero]
  congr 1; · rw [← add_mul]; push_cast; rfl
  · congr 1; simp_rw [mul_add, add_mul, Finset.sum_add_distrib]; ring

private lemma exists_prod_physS_eq {ι : Type*} [Fintype ι]
    (gen : Set (QubitSpace ι →ₗ[ℂ] QubitSpace ι)) (hsub : Set.range (physS (ι := ι)) ⊆ gen)
    (c : ι → ℤ) :
    ∃ Cs ∈ Submonoid.closure gen,
      Cs = diagQubitOp fun v ↦ omega8 ^ (2 * ∑ j : ι, c j * bitLift (v j)) := by
  obtain ⟨Cs, hmem, heq⟩ := exists_mem_closure_diagQubitOp_prod Finset.univ
    (fun j ↦ physS j ^ ((c j) % 4).toNat) (fun j v ↦ omega8 ^ (2 * c j * bitLift (v j)))
    fun j _ ↦ ⟨Submonoid.pow_mem _ (Submonoid.subset_closure (hsub ⟨j, rfl⟩)) _, by
      rw [physS_eq_diagQubitOp, diagQubitOp_pow]; congr 1; ext v
      exact (omega8_mul_int_eq_pow_mod (k := 2) (m := 4) rfl (by norm_num) _ _).symm⟩
  refine ⟨Cs, hmem, ?_⟩; rw [heq]; congr 1; ext v; simp only [prod_omega8_zpow, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma exists_isDiagCliffordProduct_of_coeffs {ι : Type*} [Fintype ι]
    (a : ι → ℤ) (b : ι → ι → ℤ) :
    IsDiagCliffordProduct (diagQubitOp fun v ↦ omega8 ^ (2 * ((∑ j : ι, a j * bitLift (v j)) +
      ∑ j : ι, ∑ j' : ι, 2 * b j j' * bitLift (v j) * bitLift (v j')))) := by
  classical
  let gen := (Set.range (physS (ι := ι))) ∪ {U | ∃ j j' : ι, j ≠ j' ∧ U = physCZ j j'}
  obtain ⟨Cs, hCs_mem, hCs_eq⟩ :=
    exists_prod_physS_eq gen Set.subset_union_left fun j ↦ a j + 2 * b j j
  obtain ⟨Ccz, hCcz_mem, hCcz_eq⟩ := exists_mem_closure_diagQubitOp_prod
    (Finset.univ.filter fun p : ι × ι ↦ p.1 ≠ p.2)
    (fun p ↦ physCZ p.1 p.2 ^ ((b p.1 p.2) % 2).toNat)
    (fun p v ↦ omega8 ^ (4 * b p.1 p.2 * bitLift (v p.1) * bitLift (v p.2))) fun p hp ↦
      ⟨Submonoid.pow_mem (Submonoid.closure gen) (Submonoid.subset_closure
        (Or.inr ⟨p.1, p.2, (Finset.mem_filter.mp hp).2, rfl⟩)) _, by
        rw [physCZ_eq_diagQubitOp, diagQubitOp_pow]; congr 1; ext v
        rw [mul_assoc (4 : ℤ), mul_assoc (4 * b p.1 p.2)]
        exact (omega8_mul_int_eq_pow_mod (k := 4) (m := 2) rfl (by norm_num) (b p.1 p.2) _).symm⟩
  have hm := Submonoid.mul_mem (Submonoid.closure gen) hCs_mem hCcz_mem
  rw [hCs_eq, hCcz_eq, Module.End.mul_eq_comp, diagQubitOp_comp] at hm
  rw [isDiagCliffordProduct_def]; convert hm using 2; ext v
  simp only [Pi.mul_apply, prod_omega8_zpow, ← zpow_add₀ omega8_ne_zero]; congr 1
  rw [Finset.sum_filter, Fintype.sum_prod_type, mul_add]; simp_rw [Finset.mul_sum]
  rw [show (∑ j : ι, 2 * ((a j + 2 * b j j) * bitLift (v j))) =
      (∑ j : ι, 2 * a j * bitLift (v j)) + ∑ j : ι, 4 * b j j * bitLift (v j) by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    add_assoc, sum_diag_add_offdiag (fun j j' ↦ 4 * b j j') v]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Every `IsDiagCliffordProduct` is an `IsDiagCliffordOp`. -/
theorem isDiagCliffordProduct_isDiagCliffordOp {ι : Type*}
    {C : QubitSpace ι →ₗ[ℂ] QubitSpace ι} (h : IsDiagCliffordProduct C) :
    IsDiagCliffordOp C := by
  rw [isDiagCliffordProduct_def] at h; rw [isDiagCliffordOp_def]
  exact Submonoid.closure_mono
    (by rintro _ (hU | hU) <;> [exact Or.inl (Or.inl (Or.inr hU)); exact Or.inr hU]) h

/-- Every `IsSingleQubitDiagCliffordOp` is an `IsDiagCliffordOp`. -/
theorem isSingleQubitDiagCliffordOp_isDiagCliffordOp {ι : Type*}
    {C : QubitSpace ι →ₗ[ℂ] QubitSpace ι} (h : IsSingleQubitDiagCliffordOp C) :
    IsDiagCliffordOp C := by
  rw [isSingleQubitDiagCliffordOp_def] at h; rw [isDiagCliffordOp_def]
  exact Submonoid.closure_mono Set.subset_union_left h

/-- Normal form for `IsDiagCliffordProduct` (`S` and off-diagonal `CZ` products). -/
theorem isDiagCliffordProduct_iff {ι : Type*} [Fintype ι]
    (C : QubitSpace ι →ₗ[ℂ] QubitSpace ι) :
    IsDiagCliffordProduct C ↔
      ∃ (a : ι → ℤ) (b : ι → ι → ℤ),
        C = diagQubitOp fun v ↦ omega8 ^ (2 * ((∑ j : ι, a j * bitLift (v j)) +
          ∑ j : ι, ∑ j' : ι, 2 * b j j' * bitLift (v j) * bitLift (v j'))) := by
  classical
  refine ⟨fun hC ↦ ?_, fun ⟨a, b, h⟩ ↦ h ▸ exists_isDiagCliffordProduct_of_coeffs a b⟩
  rw [isDiagCliffordProduct_def] at hC; refine Submonoid.closure_induction ?_ ?_ ?_ hC
  · rintro U (⟨j, rfl⟩ | ⟨j, j', _, rfl⟩)
    · exact ⟨Pi.single j 1, 0, by rw [physS_eq_diagQubitOp]; congr 1; ext; simp [Pi.single_apply]⟩
    · exact ⟨0, fun r s ↦ if r = j ∧ s = j' then 1 else 0, physCZ_eq_diagQuad j j'⟩
  · exact ⟨0, 0, by rw [Module.End.one_eq_id, ← diagQubitOp_one]; congr 1; ext v; simp⟩
  · rintro _ _ _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    exact ⟨a₁ + a₂, b₁ + b₂, by simpa using diagQuad_mul 0 0 a₁ a₂ b₁ b₂⟩

/-- Normal form for `IsDiagCliffordOp` (global phase plus `S`, `Z`, and off-diagonal `CZ`). -/
theorem isDiagCliffordOp_iff {ι : Type*} [Fintype ι] (C : QubitSpace ι →ₗ[ℂ] QubitSpace ι) :
    IsDiagCliffordOp C ↔
      ∃ (θ : ℝ) (a : ι → ℤ) (b : ι → ι → ℤ),
        C = diagQubitOp fun v ↦ Complex.exp (θ * Complex.I) * omega8 ^ (2 *
          ((∑ j : ι, a j * bitLift (v j)) +
            ∑ j : ι, ∑ j' : ι, 2 * b j j' * bitLift (v j) * bitLift (v j'))) := by
  classical
  refine ⟨fun hC ↦ ?_, fun ⟨θ, a, b, h⟩ ↦ ?_⟩
  · rw [isDiagCliffordOp_def] at hC; refine Submonoid.closure_induction ?_ ?_ ?_ hC
    · rintro U (((⟨θ, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, j', _, rfl⟩)
      · exact ⟨θ, 0, 0, by rw [globalPhaseOp_eq_diagQubitOp]; congr 1; ext; simp⟩
      · exact ⟨0, Pi.single j 1, 0, by
          rw [physS_eq_diagQubitOp]; congr 1; ext; simp [Pi.single_apply]⟩
      · exact ⟨0, Pi.single j 2, 0, by
          rw [physZ_eq_diagQubitOp]; congr 1; ext; simp [Pi.single_apply]⟩
      · exact ⟨0, 0, fun r s ↦ if r = j ∧ s = j' then 1 else 0, by
          rw [physCZ_eq_diagQuad j j']; congr 1; ext; simp⟩
    · exact ⟨0, 0, 0, by rw [Module.End.one_eq_id, ← diagQubitOp_one]; congr 1; ext; simp⟩
    · rintro _ _ _ _ ⟨θ₁, a₁, b₁, rfl⟩ ⟨θ₂, a₂, b₂, rfl⟩
      exact ⟨θ₁ + θ₂, a₁ + a₂, b₁ + b₂, diagQuad_mul θ₁ θ₂ a₁ a₂ b₁ b₂⟩
  · subst h
    have hp := isDiagCliffordProduct_isDiagCliffordOp (exists_isDiagCliffordProduct_of_coeffs a b)
    rw [isDiagCliffordOp_def] at hp ⊢
    have hm := Submonoid.mul_mem _
      (Submonoid.subset_closure (Or.inl (Or.inl (Or.inl ⟨θ, rfl⟩)))) hp
    rwa [globalPhaseOp_eq_diagQubitOp, Module.End.mul_eq_comp, diagQubitOp_comp] at hm

/-- Normal form for `IsSingleQubitDiagCliffordOp` (global phase plus `S` and `Z`). -/
theorem isSingleQubitDiagCliffordOp_iff {ι : Type*} [Fintype ι]
    (C : QubitSpace ι →ₗ[ℂ] QubitSpace ι) :
    IsSingleQubitDiagCliffordOp C ↔
      ∃ (θ : ℝ) (a : ι → ℤ),
        C = diagQubitOp fun v ↦
          Complex.exp (θ * Complex.I) * omega8 ^ (2 * ∑ j : ι, a j * bitLift (v j)) := by
  classical
  refine ⟨fun hC ↦ ?_, fun ⟨θ, a, h⟩ ↦ ?_⟩
  · rw [isSingleQubitDiagCliffordOp_def] at hC; refine Submonoid.closure_induction ?_ ?_ ?_ hC
    · rintro U ((⟨θ, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
      · exact ⟨θ, 0, by rw [globalPhaseOp_eq_diagQubitOp]; congr 1; ext; simp⟩
      · exact ⟨0, Pi.single j 1, by
          rw [physS_eq_diagQubitOp]; congr 1; ext; simp [Pi.single_apply]⟩
      · exact ⟨0, Pi.single j 2, by
          rw [physZ_eq_diagQubitOp]; congr 1; ext; simp [Pi.single_apply]⟩
    · exact ⟨0, 0, by rw [Module.End.one_eq_id, ← diagQubitOp_one]; congr 1; ext; simp⟩
    · rintro _ _ _ _ ⟨θ₁, a₁, rfl⟩ ⟨θ₂, a₂, rfl⟩
      exact ⟨θ₁ + θ₂, a₁ + a₂, by simpa using diagQuad_mul θ₁ θ₂ a₁ a₂ 0 0⟩
  · subst h
    obtain ⟨Cs, hCs_mem, hCs_eq⟩ := exists_prod_physS_eq ((Set.range (globalPhaseOp (ι := ι))) ∪
      (Set.range (physS (ι := ι))) ∪ (Set.range (physZ (ι := ι))))
      (fun _ h ↦ Or.inl (Or.inr h)) a
    rw [isSingleQubitDiagCliffordOp_def]
    have hm := Submonoid.mul_mem _ (Submonoid.subset_closure (Or.inl (Or.inl ⟨θ, rfl⟩))) hCs_mem
    rwa [globalPhaseOp_eq_diagQubitOp, hCs_eq, Module.End.mul_eq_comp, diagQubitOp_comp] at hm

private lemma fromRows_row_inl {m n o α : Type*} (A : Matrix m o α) (B : Matrix n o α) (i : m) :
    (Matrix.fromRows A B).row (Sum.inl i) = A.row i := rfl

private lemma fromRows_row_inr {m n o α : Type*} (A : Matrix m o α) (B : Matrix n o α) (j : n) :
    (Matrix.fromRows A B).row (Sum.inr j) = B.row j := rfl

private lemma vecMul_fromRows_submatrix {ι α β : Type*} [Fintype α] [Fintype β]
    (K : Matrix α ι (ZMod 2)) (S : Matrix β ι (ZMod 2)) {m : ℕ} (e : (α ⊕ β) ≃ Fin m)
    (z : Fin m → ZMod 2) :
    z ᵥ* ((Matrix.fromRows K S).submatrix e.symm id) =
      (fun i ↦ z (e (Sum.inl i))) ᵥ* K + (fun l ↦ z (e (Sum.inr l))) ᵥ* S := by
  ext j; simp only [Matrix.vecMul, dotProduct, Pi.add_apply]
  rw [← Equiv.sum_comp e]; simp [Fintype.sum_sum_type]

private lemma vecMul_fromRows_sumElim {ι α β : Type*} [Fintype α] [Fintype β]
    (K : Matrix α ι (ZMod 2)) (S : Matrix β ι (ZMod 2)) {m : ℕ} (e : (α ⊕ β) ≃ Fin m)
    (x : α → ZMod 2) (y : β → ZMod 2) :
    (fun k ↦ Sum.elim x y (e.symm k)) ᵥ* ((Matrix.fromRows K S).submatrix e.symm id) =
      x ᵥ* K + y ᵥ* S := by rw [vecMul_fromRows_submatrix]; simp

private lemma zmod8_eq_zero_iff_dvd {x : ℤ} : (x : ZMod 8) = 0 ↔ (8 : ℤ) ∣ x :=
  ZMod.intCast_zmod_eq_zero_iff_dvd x 8

private lemma zmod8_eq_iff_modEq {x y : ℤ} : (x : ZMod 8) = (y : ZMod 8) ↔ x ≡ y [ZMOD 8] :=
  ZMod.intCast_eq_intCast_iff x y 8

private lemma zmod8_neg_two_mul_eq_zero_iff {w : ℤ} :
    (((-2 : ℤ) * w : ℤ) : ZMod 8) = 0 ↔ w ≡ 0 [ZMOD 4] := by
  rw [zmod8_eq_zero_iff_dvd, Int.modEq_zero_iff_dvd]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨-k, by linarith⟩, fun ⟨k, hk⟩ ↦ ⟨-k, by linarith⟩⟩

private lemma zmod8_four_mul_eq_iff {w : ℤ} {p : Prop} [Decidable p] :
    ((4 * w : ℤ) : ZMod 8) = (if p then 4 else 0) ↔ w ≡ (if p then 1 else 0) [ZMOD 2] := by
  split_ifs <;> [rw [← sub_eq_zero, Int.modEq_iff_dvd,
    show ((4 * w : ℤ) : ZMod 8) - 4 = ((4 * w - 4 : ℤ) : ZMod 8) by push_cast; rfl,
    zmod8_eq_zero_iff_dvd]; rw [Int.modEq_iff_dvd, zmod8_eq_zero_iff_dvd]] <;>
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨-k, by linarith⟩, fun ⟨k, hk⟩ ↦ ⟨-k, by linarith⟩⟩

private lemma modEq_sum {α : Type*} {n : ℤ} (s : Finset α) {f g : α → ℤ}
    (h : ∀ a ∈ s, f a ≡ g a [ZMOD n]) : ∑ a ∈ s, f a ≡ ∑ a ∈ s, g a [ZMOD n] := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

private lemma fin_castAdd_ne_natAdd {m n : ℕ} (i : Fin m) (l : Fin n) :
    Fin.castAdd n i ≠ Fin.natAdd m l :=
  fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega

private lemma fin_natAdd_inj {m n : ℕ} {a b : Fin n}
    (h : Fin.natAdd m a = Fin.natAdd m b) : a = b :=
  Fin.ext (by have hv := congrArg Fin.val h; simp at hv; omega)

private lemma finset_card_three_elim {α : Type*} [DecidableEq α] {T : Finset α}
    (h3 : T.card = 3) : ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ T = {a, b, c} := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  obtain ⟨b, c, hbc, hTe⟩ := Finset.card_eq_two.mp
    (by rw [Finset.card_erase_of_mem ha, h3] : (T.erase a).card = 2)
  have hn : a ∉ ({b, c} : Finset α) := hTe ▸ Finset.notMem_erase a T
  exact ⟨a, b, c, fun h ↦ hn (by simp [h]), fun h ↦ hn (by simp [h]), hbc,
    (Finset.insert_erase ha).symm.trans (by rw [hTe])⟩

private lemma multilinear_zmod8_eq_iff {m : ℕ} (c₁ c₂ : Finset (Fin m) → ZMod 8) :
    (∀ z : Fin m → ZMod 2,
      (∑ S : Finset (Fin m), c₁ S * ∏ i ∈ S, (if z i = 0 then (0 : ZMod 8) else 1)) =
        ∑ S : Finset (Fin m), c₂ S * ∏ i ∈ S, (if z i = 0 then (0 : ZMod 8) else 1)) ↔
      ∀ T : Finset (Fin m), c₁ T = c₂ T := by
  refine ⟨fun h T ↦ ?_, fun h z ↦ Finset.sum_congr rfl fun S _ ↦ by rw [h S]⟩
  have h1 := multilinearCoeff_eq_alternating_sum c₁ T
  have h2 := multilinearCoeff_eq_alternating_sum c₂ T; dsimp only at h1 h2; rw [h1, h2]
  exact Finset.sum_congr rfl fun T' _ ↦ by rw [h (charVec T')]

private def mlCoeff {m : ℕ} (u : Fin m → ZMod 2) (T : Finset (Fin m)) : ℤ :=
  if T.Nonempty then (-2 : ℤ) ^ (T.card - 1) * ∏ i ∈ T, bitLift (u i) else 0

private lemma bitLift_dotProduct_eq {m : ℕ} (z u : Fin m → ZMod 2) :
    bitLift (z ⬝ᵥ u) =
      ∑ T : Finset (Fin m), mlCoeff u T * ∏ i ∈ T, (if z i = 0 then (0 : ℤ) else 1) := by
  rw [dotProduct, bitLift_sum, Finset.sum_filter, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun T _ ↦ ?_; simp only [mlCoeff]; split_ifs with hT
  · rw [mul_assoc, ← Finset.prod_mul_distrib]; exact congrArg (_ * ·)
      (Finset.prod_congr rfl fun i _ ↦ by rw [bitLift_mul, bitLift_def (z i), mul_comm])
  · ring

private lemma two_mul_bitLift_dotProduct_mul {m : ℕ} (z u₁ u₂ : Fin m → ZMod 2) :
    2 * (bitLift (z ⬝ᵥ u₁) * bitLift (z ⬝ᵥ u₂)) =
      ∑ T : Finset (Fin m), (mlCoeff u₁ T + mlCoeff u₂ T - mlCoeff (u₁ + u₂) T) *
        ∏ i ∈ T, (if z i = 0 then (0 : ℤ) else 1) := by
  have htwo := two_mul_bitLift_mul (z ⬝ᵥ u₁) (z ⬝ᵥ u₂); rw [bitLift_mul] at htwo
  rw [show 2 * (bitLift (z ⬝ᵥ u₁) * bitLift (z ⬝ᵥ u₂)) = bitLift (z ⬝ᵥ u₁) +
      bitLift (z ⬝ᵥ u₂) - bitLift (z ⬝ᵥ (u₁ + u₂)) by rw [htwo, dotProduct_add]]
  simp_rw [bitLift_dotProduct_eq]; rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun T _ ↦ by ring

private lemma hammingNorm_eq_sum_bitLift {ι : Type*} [Fintype ι] (v : ι → ZMod 2) :
    (hammingNorm v : ℤ) = ∑ j : ι, bitLift (v j) := by
  simp_rw [bitLift_eq_natCast_val]; exact_mod_cast (TauCeti.sum_val_eq_hammingNorm v).symm

private lemma signedWeight_one {ι : Type*} [Fintype ι] (v : ι → ZMod 2) :
    signedWeight (fun _ : ι ↦ (1 : ℤ)) v = (hammingNorm v : ℤ) := by
  rw [hammingNorm_eq_sum_bitLift, signedWeight_def]; simp_rw [bitLift_def]

private lemma sum_sum_sum_comm {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [AddCommMonoid M] (f : α → β → γ → M) :
    (∑ a : α, ∑ b : β, ∑ c : γ, f a b c) = ∑ c : γ, ∑ a : α, ∑ b : β, f a b c := by
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset β))]; exact Finset.sum_comm

private lemma sum_four_swap {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (f : α → β → γ → δ → M) :
    (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f a b c d) =
      ∑ c : γ, ∑ d : δ, ∑ a : α, ∑ b : β, f a b c d := by
  rw [sum_sum_sum_comm (f := fun a b c ↦ ∑ d : δ, f a b c d)]
  exact Finset.sum_congr rfl fun c _ ↦ sum_sum_sum_comm fun a b d ↦ f a b c d

private lemma sum_mul_bitLift_vecMul_eq {ι : Type*} [Fintype ι] {m : ℕ}
    (w : ι → ℤ) (G : Matrix (Fin m) ι (ZMod 2)) (z : Fin m → ZMod 2) :
    ∑ j : ι, w j * bitLift ((z ᵥ* G) j) = ∑ T : Finset (Fin m), (if T.Nonempty then
      (-2 : ℤ) ^ (T.card - 1) * signedWeight w (∏ i ∈ T, G.row i) else 0) *
      ∏ i ∈ T, (if z i = 0 then (0 : ℤ) else 1) := by
  rw [Finset.sum_congr rfl fun j _ ↦ by
    rw [show (z ᵥ* G) j = z ⬝ᵥ G.col j from rfl, bitLift_dotProduct_eq, Finset.mul_sum],
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ ↦ ?_; simp only [mlCoeff]; split_ifs with hT
  · rw [signedWeight_def, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (∏ i ∈ T, bitLift (G.col j i)) = bitLift ((∏ i ∈ T, G.row i) j) by
      rw [Finset.prod_apply, bitLift_prod]; rfl, bitLift_def]; split_ifs <;> ring
  · simp

private lemma cczCubicBit_eq_single_term {m : ℕ} (e : Fin 3 ↪ Fin m) (z : Fin m → ZMod 2) :
    ((4 * cczCubicBit (fun i : Fin 3 ↦ z (e i)) : ℤ) : ZMod 8) =
      ∑ T : Finset (Fin m), (if T = Finset.univ.map e then (4 : ZMod 8) else 0) *
        ∏ i ∈ T, (if z i = 0 then (0 : ZMod 8) else 1) := by
  classical
  rw [Finset.sum_eq_single (Finset.univ.map e) (fun _ _ h ↦ by simp [h])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [↓reduceIte, Finset.prod_map, cczCubicBit_apply]; push_cast; congr 1
  rw [Fin.prod_univ_three]
  exact (by decide : ∀ a b c : ZMod 2, (if a = 1 ∧ b = 1 ∧ c = 1 then (1 : ZMod 8) else 0) =
    (if a = 0 then 0 else 1) * (if b = 0 then 0 else 1) * (if c = 0 then 0 else 1)) _ _ _

private lemma satisfiesCH_of_diagClifford_congruence_basis {ι : Type*} [Fintype ι] {s : ℕ}
    (K : Matrix (Fin 3) ι (ZMod 2)) (S₀ : Matrix (Fin s) ι (ZMod 2))
    (a : ι → ℤ) (b : ι → ι → ℤ)
    (hcong : ∀ (x : Fin 3 → ZMod 2) (y₀ : Fin s → ZMod 2),
      let v := x ᵥ* K + y₀ ᵥ* S₀
      (2 * ((∑ j : ι, a j * bitLift (v j)) +
        ∑ j : ι, ∑ j' : ι, 2 * b j j' * bitLift (v j) * bitLift (v j')) +
        (hammingNorm v : ℤ)) ≡ 4 * cczCubicBit x [ZMOD 8]) :
    SatisfiesCH K S₀ := by
  classical
  let G : Matrix (Fin (3 + s)) ι (ZMod 2) :=
    (Matrix.fromRows K S₀).submatrix finSumFinEquiv.symm id
  let c_corr : Finset (Fin (3 + s)) → ℤ := fun T ↦
    (∑ j : ι, 2 * a j * mlCoeff (G.col j) T) + ∑ j : ι, ∑ j' : ι,
      2 * b j j' * (mlCoeff (G.col j) T + mlCoeff (G.col j') T - mlCoeff (G.col j + G.col j') T)
  let c_wt : Finset (Fin (3 + s)) → ℤ := fun T ↦
    if T.Nonempty then (-2 : ℤ) ^ (T.card - 1) * (hammingNorm (∏ i ∈ T, G.row i) : ℤ) else 0
  let eK : Fin 3 ↪ Fin (3 + s) := ⟨Fin.castAdd s, Fin.castAdd_injective 3 s⟩
  let TK : Finset (Fin (3 + s)) := Finset.univ.map eK
  have hTK_card : TK.card = 3 := by simp [TK]
  have hexp_all : ∀ z : Fin (3 + s) → ZMod 2,
      (∑ T : Finset (Fin (3 + s)), (c_wt T + c_corr T : ZMod 8) *
        ∏ i ∈ T, (if z i = 0 then (0 : ZMod 8) else 1)) =
      ∑ T : Finset (Fin (3 + s)), (if T = TK then (4 : ZMod 8) else 0) *
        ∏ i ∈ T, (if z i = 0 then (0 : ZMod 8) else 1) := fun z ↦ by
    let x : Fin 3 → ZMod 2 := fun i ↦ z (eK i)
    let y₀ : Fin s → ZMod 2 := fun l ↦ z (Fin.natAdd 3 l)
    have hv_eq : z ᵥ* G = x ᵥ* K + y₀ ᵥ* S₀ := by
      simpa [G, x, y₀, eK, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] using
        vecMul_fromRows_submatrix K S₀ finSumFinEquiv z
    have hwt : (hammingNorm (z ᵥ* G) : ℤ) =
        ∑ T : Finset (Fin (3 + s)), c_wt T * ∏ i ∈ T, (if z i = 0 then (0 : ℤ) else 1) := by
      simpa only [signedWeight_one, c_wt, one_mul, hammingNorm_eq_sum_bitLift] using
        sum_mul_bitLift_vecMul_eq (fun _ ↦ 1) G z
    have hcorr : 2 * ((∑ j : ι, a j * bitLift ((z ᵥ* G) j)) +
        ∑ j : ι, ∑ j' : ι, 2 * b j j' * bitLift ((z ᵥ* G) j) * bitLift ((z ᵥ* G) j')) =
        ∑ T : Finset (Fin (3 + s)), c_corr T * ∏ i ∈ T, (if z i = 0 then (0 : ℤ) else 1) := by
      have hzcol (j) : (z ᵥ* G) j = z ⬝ᵥ G.col j := rfl
      rw [mul_add]; simp only [c_corr, add_mul, Finset.sum_mul, Finset.sum_add_distrib]; congr 1
      · rw [Finset.mul_sum, Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hzcol, bitLift_dotProduct_eq]; simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · rw [← sum_sum_sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j' _ ↦ ?_
        rw [show 2 * (2 * b j j' * bitLift ((z ᵥ* G) j) * bitLift ((z ᵥ* G) j')) =
            2 * b j j' * (2 * (bitLift (z ⬝ᵥ G.col j) * bitLift (z ⬝ᵥ G.col j'))) by
              simp only [hzcol]; ring, two_mul_bitLift_dotProduct_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [← cczCubicBit_eq_single_term eK z, ← zmod8_eq_iff_modEq.mpr (hv_eq ▸ hcong x y₀),
      hwt, hcorr]; push_cast; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcoeff := (multilinear_zmod8_eq_iff _ _).mp hexp_all
  have hdvd_pow {T : Finset (Fin (3 + s))} {k : ℤ} (hcb : ∀ u, k ∣ mlCoeff u T) :
      (2 * k) ∣ c_corr T :=
    dvd_add (Finset.dvd_sum fun j _ ↦ let ⟨m, hm⟩ := hcb (G.col j); ⟨a j * m, by rw [hm]; ring⟩)
      (Finset.dvd_sum fun j _ ↦ Finset.dvd_sum fun j' _ ↦
        let ⟨m₁, hm₁⟩ := hcb (G.col j); let ⟨m₂, hm₂⟩ := hcb (G.col j')
        let ⟨m₃, hm₃⟩ := hcb (G.col j + G.col j')
        ⟨b j j' * (m₁ + m₂ - m₃), by rw [hm₁, hm₂, hm₃]; ring⟩)
  have hrow_inl (i : Fin 3) : G.row (Fin.castAdd s i) = K.row i := by
    ext j; simp [G, finSumFinEquiv_symm_apply_castAdd]
  have hrow_inr (l : Fin s) : G.row (Fin.natAdd 3 l) = S₀.row l := by
    ext j; simp [G, finSumFinEquiv_symm_apply_natAdd]
  have hne_card {U : Finset (Fin (3 + s))} (hU : U.card ≠ 3) : U ≠ TK := fun h ↦ hU (h ▸ hTK_card)
  have hpar (T : Finset (Fin (3 + s))) (hpos : 1 ≤ T.card) (hle : T.card ≤ 3) :
      if T = TK then Odd (hammingNorm (∏ i ∈ T, G.row i))
      else Even (hammingNorm (∏ i ∈ T, G.row i)) := by
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨m, hm⟩ : (2 : ℤ) ^ T.card ∣ c_corr T := by
      have hm := hdvd_pow (T := T) (k := (2 : ℤ) ^ (T.card - 1)) fun u ↦ by
        simp only [mlCoeff, hne, ↓reduceIte]; rw [show (-2 : ℤ) = 2 * (-1) by norm_num, mul_pow]
        exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      rwa [← pow_succ', Nat.sub_add_cancel hpos] at hm
    have hc := hcoeff T; simp only [c_wt, hne, ↓reduceIte, hm] at hc
    rcases (by omega : T.card = 1 ∨ T.card = 2 ∨ T.card = 3) with h1 | h2 | h3
    · simp only [h1, hne_card (U := T) (by omega), ↓reduceIte] at hc ⊢
      obtain ⟨q, _⟩ := zmod8_eq_zero_iff_dvd.mp (show (((hammingNorm (∏ i ∈ T, G.row i) : ℤ) +
        2 * m : ℤ) : ZMod 8) = 0 by convert hc using 1; push_cast; norm_num)
      exact even_iff_two_dvd.mpr (by omega)
    · simp only [h2, hne_card (U := T) (by omega), ↓reduceIte] at hc ⊢
      obtain ⟨q, _⟩ := zmod8_eq_zero_iff_dvd.mp (show (((-2 : ℤ) * (hammingNorm
        (∏ i ∈ T, G.row i) : ℤ) + 4 * m : ℤ) : ZMod 8) = 0 by
        convert hc using 1; push_cast; norm_num)
      exact even_iff_two_dvd.mpr (by omega)
    · rw [h3] at hc
      have hc' : ((4 * (hammingNorm (∏ i ∈ T, G.row i) : ℤ) : ℤ) : ZMod 8) =
          if T = TK then 4 else 0 := by
        convert hc using 1; push_cast; rw [show (8 : ZMod 8) = 0 by decide, zero_mul, add_zero]
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (zmod8_four_mul_eq_iff.mp hc')
      split_ifs at hq ⊢ <;> [rw [Nat.odd_iff]; rw [even_iff_two_dvd]] <;> omega
  have heven1 (r : Fin (3 + s)) : Even (hammingNorm (G.row r)) := by
    simpa [hne_card (U := {r}) (by simp)] using hpar {r} (by simp) (by simp)
  have heven2 (r r' : Fin (3 + s)) (h : r ≠ r') : Even (hammingNorm (G.row r * G.row r')) := by
    have hc2 := Finset.card_pair h
    simpa [hne_card (U := {r, r'}) (by omega), Finset.prod_pair h] using
      hpar {r, r'} (by omega) (by omega)
  have h3not {a b c : Fin (3 + s)} {l : Fin s} (h12 : a ≠ b) (h13 : a ≠ c) (h23 : b ≠ c)
      (hl : Fin.natAdd 3 l ∈ ({a, b, c} : Finset (Fin (3 + s)))) :
      Even (hammingNorm (G.row a * G.row b * G.row c)) := by
    have hc3 : ({a, b, c} : Finset (Fin (3 + s))).card = 3 := by simp [h12, h13, h23]
    have hne : ({a, b, c} : Finset (Fin (3 + s))) ≠ TK := fun heq ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp (heq ▸ hl); exact fin_castAdd_ne_natAdd i l hi
    simpa [hne, h12, h13, h23, mul_assoc] using hpar {a, b, c} (by omega) (by omega)
  have hinj := Fin.castAdd_injective 3 s
  let hna (a b : Fin s) (h : Fin.natAdd 3 a = Fin.natAdd 3 b) := fin_natAdd_inj h
  rw [satisfiesCH_iff, satisfiesCHK_iff, satisfiesCHKS_iff, satisfiesCHS_iff]
  refine ⟨⟨fun i ↦ by simpa [hrow_inl] using heven1 (Fin.castAdd s i),
    fun i i' h ↦ by simpa [hrow_inl] using heven2 _ _ (hinj.ne h), by
      simpa [TK, eK, Fin.prod_univ_three, hrow_inl] using hpar TK (by omega) (by omega)⟩,
    ⟨fun i l ↦ by simpa [hrow_inl, hrow_inr] using heven2 _ _ (fin_castAdd_ne_natAdd i l),
    fun i i' l h ↦ by
      simpa [hrow_inl, hrow_inr] using h3not (l := l) (hinj.ne h) (fin_castAdd_ne_natAdd _ _)
        (fin_castAdd_ne_natAdd _ _) (by simp),
    fun i l l' h ↦ by
      simpa [hrow_inl, hrow_inr] using h3not (l := l) (fin_castAdd_ne_natAdd _ _)
        (fin_castAdd_ne_natAdd _ _) (mt (hna _ _) h) (by simp)⟩,
    ⟨fun l ↦ by simpa [hrow_inr] using heven1 (Fin.natAdd 3 l),
    fun l l' h ↦ by simpa [hrow_inr] using heven2 _ _ (mt (hna _ _) h),
    fun l l' l'' h12 h13 h23 ↦ by
      simpa [hrow_inr] using h3not (l := l) (mt (hna _ _) h12) (mt (hna _ _) h13)
        (mt (hna _ _) h23) (by simp)⟩⟩

private lemma satisfiesCH_of_diagClifford_congruence {ι σ : Type*} [Fintype ι] [Fintype σ]
    (K : Matrix (Fin 3) ι (ZMod 2)) (S : Matrix σ ι (ZMod 2)) (a : ι → ℤ) (b : ι → ι → ℤ)
    (hcong : ∀ (x : Fin 3 → ZMod 2) (y : σ → ZMod 2),
      let v := x ᵥ* K + y ᵥ* S
      (2 * ((∑ j : ι, a j * bitLift (v j)) +
        ∑ j : ι, ∑ j' : ι, 2 * b j j' * bitLift (v j) * bitLift (v j')) +
        (hammingNorm v : ℤ)) ≡ 4 * cczCubicBit x [ZMOD 8]) :
    SatisfiesCH K S := by
  classical
  obtain ⟨S₀, _, hgen, _⟩ := exists_rowBasis_matrix S
  exact (satisfiesCH_of_diagClifford_congruence_basis K S₀ a b fun x y₀ ↦ by
    obtain ⟨y, hy⟩ := Matrix.mem_generatedBy_iff.mp
      (hgen ▸ Matrix.mem_generatedBy_iff.mpr ⟨y₀, rfl⟩)
    simpa [hy] using hcong x y).of_row_ops (fun _ ↦ by simp)
    fun l ↦ by rw [hgen]; exact S.row_mem_generatedBy l

/-- **Theorem 3.3(ii)** (global-phase invariant necessity, `\label{thm:exp-NS}`,
`\label{app:exp-ch-proof}`): if `C` is a diagonal Clifford operator and `C ∘ transversalT`
realizes logical CCZ up to a global scalar phase `e^{i α}`, then `G = [K; S]` satisfies all nine
Campbell–Howard conditions. -/
theorem satisfiesCH_of_isDiagCliffordOp_realizesLogicalCCZ_up_to_phase {ι σ : Type*} [Fintype ι]
    [Fintype σ] {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)}
    {C : QubitSpace ι →ₗ[ℂ] QubitSpace ι} (hC : IsDiagCliffordOp C)
    (hreal : ∃ α : ℝ, ∀ x : Fin 3 → ZMod 2,
      (C ∘ₗ transversalT) (cosetLogicalKet K S x) =
        (Complex.exp (α * Complex.I) * cczPhaseSign x) • cosetLogicalKet K S x) :
    SatisfiesCH K S := by
  obtain ⟨θ, a, b, rfl⟩ := (isDiagCliffordOp_iff C).mp hC
  obtain ⟨α, hα⟩ := hreal; simp_rw [diagQubitOp_comp_transversalT] at hα
  have hpt : ∀ (x : Fin 3 → ZMod 2) (y : σ → ZMod 2),
      let v := x ᵥ* K + y ᵥ* S
      Complex.exp (θ * Complex.I) * omega8 ^ (2 * ((∑ j : ι, a j * bitLift (v j)) +
        ∑ j : ι, ∑ j' : ι, 2 * b j j' * bitLift (v j) * bitLift (v j')) + (hammingNorm v : ℤ)) =
        Complex.exp (α * Complex.I) * cczPhaseSign x := fun x y ↦ by
    simpa [mul_assoc, zpow_add₀ omega8_ne_zero] using
      (diagQubitOp_cosetLogicalKet_eq_smul_iff K S _ x _).mp (hα x) y
  have hphase : Complex.exp (θ * Complex.I) = Complex.exp (α * Complex.I) := by
    simpa [cczPhaseSign_apply] using hpt 0 0
  refine satisfiesCH_of_diagClifford_congruence K S a b fun x y ↦ ?_
  rw [← omega8_zpow_eq_zpow_iff, ← cczPhaseSign_eq_omega8_zpow]
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) (hphase ▸ hpt x y)

/-- **Theorem 3.3(ii)** (`\label{thm:exp-NS}`): exact-phase specialization of necessity (`α = 0`).
-/
theorem satisfiesCH_of_isDiagCliffordOp_realizesLogicalCCZ {ι σ : Type*} [Fintype ι]
    [Fintype σ] {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)}
    {C : QubitSpace ι →ₗ[ℂ] QubitSpace ι} (hC : IsDiagCliffordOp C)
    (hreal : RealizesLogicalCCZ K S (C ∘ₗ transversalT)) : SatisfiesCH K S :=
  satisfiesCH_of_isDiagCliffordOp_realizesLogicalCCZ_up_to_phase hC ⟨0, fun x ↦ by
    simpa using (realizesLogicalCCZ_iff.mp hreal x)⟩

private lemma exists_right_inv_of_linearIndependent_row {ι κ : Type*} [Fintype ι] [Finite κ]
    [DecidableEq κ] (G : Matrix κ ι (ZMod 2)) (hli : LinearIndependent (ZMod 2) G.row) :
    ∃ R : Matrix ι κ (ZMod 2), G * R = 1 := by
  have hsurj : Function.Surjective (Matrix.mulVecLin G) := fun w ↦
    let ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp
      (span_range_col_eq_top hli ▸ Submodule.mem_top : w ∈ Submodule.span _ (Set.range G.col))
    ⟨c, by rw [← hc]; ext k; simp [Matrix.mulVec, dotProduct, mul_comm]⟩
  choose r hr using fun k : κ ↦ hsurj (Pi.single k 1)
  exact ⟨Matrix.of fun j k ↦ r k j, by ext i k; simpa [Matrix.mul_apply, Matrix.mulVec,
    dotProduct, Matrix.one_apply, Pi.single_apply, eq_comm] using congrFun (hr k) i⟩

private lemma sum_powersetCard_two {m : ℕ} (F : Finset (Fin m) → ℤ) :
    ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard 2, F T =
      ∑ i : Fin m, ∑ j : Fin m, if i < j then F {i, j} else 0 := by
  classical
  rw [← show ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦ p.1 < p.2,
      F {p.1, p.2} = ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard 2, F T by
    refine Finset.sum_bij (fun p _ ↦ {p.1, p.2}) (fun p hp ↦ by simp [Finset.mem_powersetCard,
        Finset.card_pair (Finset.mem_filter.mp hp).2.ne]) (fun p₁ hp₁ p₂ hp₂ heq ↦ by
        have hm (x) (hx : x ∈ ({p₁.1, p₁.2} : Finset _)) : x = p₂.1 ∨ x = p₂.2 := by
          rw [heq] at hx; simpa using hx
        have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
        rcases hm p₁.1 (by simp) with h | h <;> rcases hm p₁.2 (by simp) with h' | h' <;>
          first | exact Prod.ext h h' | omega) (fun T hT ↦ by
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hT).2
        rcases lt_or_gt_of_ne hab with hlt | hlt
        exacts [⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩,
          ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Finset.pair_comm b a⟩])
      fun _ _ ↦ rfl, Finset.sum_filter, Fintype.sum_prod_type]

private lemma bitLift_dotProduct_mod_four {ι : Type*} [Fintype ι] (e : ι ≃ Fin (Fintype.card ι))
    (r v : ι → ZMod 2) :
    bitLift (r ⬝ᵥ v) ≡ (∑ j : ι, bitLift (r j) * bitLift (v j)) - 2 * ∑ j : ι, ∑ j' : ι,
      (if e j < e j' then bitLift (r j) * bitLift (r j') * bitLift (v j) * bitLift (v j')
        else 0) [ZMOD 4] := by
  classical
  let w : Fin (Fintype.card ι) → ZMod 2 := fun k ↦ r (e.symm k) * v (e.symm k)
  set U := (Finset.univ : Finset (Fin (Fintype.card ι)))
  have hflt (n : ℕ) (hn : 1 ≤ n) :
      (U.powerset.filter Finset.Nonempty).filter (·.card = n) = U.powersetCard n := by
    ext T; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    exact ⟨fun ⟨⟨h, _⟩, hc⟩ ↦ ⟨h, hc⟩, fun ⟨h, hc⟩ ↦ ⟨⟨h, Finset.card_pos.mp (by omega)⟩, hc⟩⟩
  have hU1 : ∑ T ∈ U.powersetCard 1, ∏ k ∈ T, bitLift (w k) =
      ∑ j : ι, bitLift (r j) * bitLift (v j) := by
    rw [show U.powersetCard 1 = U.image ({·}) from by
        ext T; simp [U, Finset.mem_powersetCard, Finset.card_eq_one, eq_comm],
      Finset.sum_image fun _ _ _ _ h ↦ Finset.singleton_injective h, ← Equiv.sum_comp e.symm]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [w, bitLift_mul]
  have hU2 : ∑ T ∈ U.powersetCard 2, ∏ k ∈ T, bitLift (w k) = ∑ j : ι, ∑ j' : ι, if e j < e j'
      then bitLift (r j) * bitLift (r j') * bitLift (v j) * bitLift (v j') else 0 := by
    rw [sum_powersetCard_two, ← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun j' _ ↦ ?_
    split_ifs with hlt <;> [rw [Finset.prod_pair hlt.ne]; rfl]; simp [w, bitLift_mul]; ring
  have hterm : ∀ T ∈ U.powerset.filter Finset.Nonempty,
      (((-2 : ℤ) ^ (T.card - 1) * ∏ k ∈ T, bitLift (w k) : ℤ) : ZMod 4) =
        (if T.card = 1 then ((∏ k ∈ T, bitLift (w k) : ℤ) : ZMod 4) else 0) +
          (if T.card = 2 then ((-2 * ∏ k ∈ T, bitLift (w k) : ℤ) : ZMod 4) else 0) := by
    intro T hT; have hpos := (Finset.mem_filter.mp hT).2.card_pos
    rcases (by omega : T.card = 1 ∨ T.card = 2 ∨ 3 ≤ T.card) with hc | hc | hc <;> [simp [hc];
      simp [hc]; (simp only [show T.card ≠ 1 by omega, show T.card ≠ 2 by omega, ite_false,
        add_zero]; push_cast; rw [show T.card - 1 = 2 + (T.card - 3) by omega, pow_add,
        show (-2 : ZMod 4) ^ 2 = 0 by decide, zero_mul, zero_mul])]
  rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, ← ZMod.intCast_eq_intCast_iff,
    show r ⬝ᵥ v = ∑ k, w k from by rw [dotProduct, ← Equiv.sum_comp e.symm], bitLift_sum,
    Int.cast_sum, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_filter,
    hflt 1 (by norm_num), ← Finset.sum_filter, hflt 2 (by norm_num), ← Int.cast_sum, hU1,
    show (∑ T ∈ U.powersetCard 2, ((-2 * ∏ k ∈ T, bitLift (w k) : ℤ) : ZMod 4)) =
      ((-2 * ∑ T ∈ U.powersetCard 2, ∏ k ∈ T, bitLift (w k) : ℤ) : ZMod 4) by
      push_cast; rw [Finset.mul_sum], hU2]; push_cast; ring

private lemma bitLift_dotProduct_mod_two {ι : Type*} [Fintype ι] (r v : ι → ZMod 2) :
    bitLift (r ⬝ᵥ v) ≡ ∑ j : ι, bitLift (r j) * bitLift (v j) [ZMOD 2] := by
  have hb (b : ZMod 2) : ((bitLift b : ℤ) : ZMod 2) = b := by
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp
  exact (ZMod.intCast_eq_intCast_iff _ _ 2).mp (by push_cast; simp only [hb, dotProduct])

private lemma quad_linear_step_mod_eight {ι : Type*} [Fintype ι] (e : ι ≃ Fin (Fintype.card ι))
    (c : ℤ) (r v : ι → ZMod 2) (z : ZMod 2) (hz : r ⬝ᵥ v = z) :
    (-2 * c * ∑ j : ι, bitLift (r j) * bitLift (v j)) + 4 * c * ∑ j : ι, ∑ j' : ι,
      (if e j < e j' then bitLift (r j) * bitLift (r j') * bitLift (v j) * bitLift (v j') else 0)
      ≡ (-2 * c) * bitLift z [ZMOD 8] :=
  let ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (hz ▸ bitLift_dotProduct_mod_four e r v)
  Int.modEq_iff_dvd.mpr ⟨c * k, by linear_combination 2 * c * hk⟩

private lemma quad_pair_step_mod_eight {ι : Type*} [Fintype ι] (c : ℤ) (r₁ r₂ v : ι → ZMod 2)
    (z₁ z₂ : ZMod 2) (h₁ : r₁ ⬝ᵥ v = z₁) (h₂ : r₂ ⬝ᵥ v = z₂) :
    4 * c * (∑ j : ι, bitLift (r₁ j) * bitLift (v j)) *
      (∑ j' : ι, bitLift (r₂ j') * bitLift (v j')) ≡ 4 * c * bitLift z₁ * bitLift z₂ [ZMOD 8] :=
  let ⟨k, hk⟩ := Int.modEq_iff_dvd.mp
    ((h₁ ▸ bitLift_dotProduct_mod_two r₁ v).mul (h₂ ▸ bitLift_dotProduct_mod_two r₂ v))
  Int.modEq_iff_dvd.mpr ⟨-c * k, by linear_combination -4 * c * hk⟩

private lemma satisfiesCH_diagQuad_congr_basis {ι : Type*} [Fintype ι] {s : ℕ}
    (K : Matrix (Fin 3) ι (ZMod 2)) (S₀ : Matrix (Fin s) ι (ZMod 2))
    (hCH₀ : SatisfiesCH K S₀) (hli_S₀ : LinearIndependent (ZMod 2) S₀.row) :
    ∃ (a : ι → ℤ) (b : ι → ι → ℤ),
      ∀ (x : Fin 3 → ZMod 2) (y₀ : Fin s → ZMod 2),
        let v := x ᵥ* K + y₀ ᵥ* S₀
        (2 * ((∑ j : ι, a j * bitLift (v j)) +
          ∑ j : ι, ∑ j' : ι, 2 * b j j' * bitLift (v j) * bitLift (v j')) +
          (hammingNorm v : ℤ)) ≡ 4 * cczCubicBit x [ZMOD 8] := by
  classical
  let G₀ : Matrix (Fin (3 + s)) ι (ZMod 2) :=
    (Matrix.fromRows K S₀).submatrix finSumFinEquiv.symm id
  have hrow_inl (i : Fin 3) : G₀.row (Fin.castAdd s i) = K.row i := by
    ext j; simp [G₀, finSumFinEquiv_symm_apply_castAdd]
  have hrow_inr (l : Fin s) : G₀.row (Fin.natAdd 3 l) = S₀.row l := by
    ext j; simp [G₀, finSumFinEquiv_symm_apply_natAdd]
  have hli_G₀ : LinearIndependent (ZMod 2) G₀.row := by
    rw [Fintype.linearIndependent_iff]; intro c hc k
    have hsum : (fun i ↦ c (Fin.castAdd s i)) ᵥ* K + (fun l ↦ c (Fin.natAdd 3 l)) ᵥ* S₀ = 0 := by
      rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type] at hc; ext j
      simpa [Matrix.vecMul, dotProduct, hrow_inl, hrow_inr, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right] using congrFun hc j
    have hx0 := hCH₀.eq_zero_of_vecMul_mem_generatedBy (eq_neg_of_add_eq_zero_left hsum ▸
      S₀.generatedBy.neg_mem (Matrix.mem_generatedBy_iff.mpr ⟨_, rfl⟩))
    have hy0 := funext ((Fintype.linearIndependent_iff.mp hli_S₀) _ (by
      rw [hx0, zero_vecMul, zero_add] at hsum; ext j
      simpa [Matrix.vecMul, dotProduct] using congrFun hsum j))
    rcases finSumFinEquiv.surjective k with ⟨i | l, rfl⟩ <;> [simpa [finSumFinEquiv_apply_left]
      using congrFun hx0 i; simpa [finSumFinEquiv_apply_right] using congrFun hy0 l]
  obtain ⟨R, hGR⟩ := exists_right_inv_of_linearIndependent_row G₀ hli_G₀
  obtain ⟨h1_cs, h2_cs, _⟩ := (satisfiesCH_iff_codeSpace K S₀).mp hCH₀
  have hG_c₁ (i : Fin (3 + s)) : G₀.row i ∈ (NestedCSSCode.ofStacked K S₀).c₁ := by
    rcases finSumFinEquiv.surjective i with ⟨r | l, rfl⟩ <;> [simpa [finSumFinEquiv_apply_left,
      hrow_inl] using NestedCSSCode.mem_ofStacked_c₁_iff.mpr ⟨Pi.single r 1, 0, by simp⟩;
      simpa [finSumFinEquiv_apply_right, hrow_inr] using
        NestedCSSCode.mem_ofStacked_c₁_iff.mpr ⟨0, Pi.single l 1, by simp⟩]
  have hrow_even (i) : Even (hammingNorm (G₀.row i)) := by
    simpa [show G₀.row i * G₀.row i = G₀.row i from funext fun _ ↦ (by decide :
      ∀ x : ZMod 2, x * x = x) _] using h1_cs _ (hG_c₁ i) _ (hG_c₁ i)
  have hpair_even (i i') : Even (hammingNorm (G₀.row i * G₀.row i')) :=
    h1_cs _ (hG_c₁ i) _ (hG_c₁ i')
  let q₁ : Fin (3 + s) → ℤ := fun i ↦ (hammingNorm (G₀.row i) / 2 : ℕ)
  let q₂ : Fin (3 + s) → Fin (3 + s) → ℤ :=
    fun i i' ↦ (hammingNorm (G₀.row i * G₀.row i') / 2 : ℕ)
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let a₁ : ι → ℤ := fun j ↦ -∑ i : Fin (3 + s), q₁ i * bitLift (R j i)
  let a₂ : ι → ℤ := fun j ↦ ∑ i : Fin (3 + s), ∑ i' : Fin (3 + s),
    if i < i' then 2 * q₂ i i' * bitLift (R j i) * bitLift (R j i') else 0
  let b₁ : ι → ι → ℤ := fun j j' ↦
    ∑ i : Fin (3 + s), if e j < e j' then q₁ i * bitLift (R j i) * bitLift (R j' i) else 0
  let b₂ : ι → ι → ℤ := fun j j' ↦ if j ≠ j' then ∑ i : Fin (3 + s), ∑ i' : Fin (3 + s),
    if i < i' then q₂ i i' * bitLift (R j i) * bitLift (R j' i') else 0 else 0
  refine ⟨fun j ↦ a₁ j + a₂ j, fun j j' ↦ b₁ j j' + b₂ j j', fun x y₀ ↦ ?_⟩
  let z : Fin (3 + s) → ZMod 2 := fun i ↦ Sum.elim x y₀ (finSumFinEquiv.symm i)
  have hv_eq : x ᵥ* K + y₀ ᵥ* S₀ = z ᵥ* G₀ := by
    simpa [G₀, z] using (vecMul_fromRows_sumElim K S₀ finSumFinEquiv x y₀).symm
  set v := z ᵥ* G₀
  have hdot_z (i : Fin (3 + s)) : (fun j ↦ R j i) ⬝ᵥ v = z i := by
    simpa [Matrix.vecMul, dotProduct_comm] using
      congrFun (show v ᵥ* R = z by rw [Matrix.vecMul_vecMul, hGR, Matrix.vecMul_one]) i
  have hpart1 : (∑ j : ι, 2 * a₁ j * bitLift (v j)) +
      (∑ j : ι, ∑ j' : ι, 4 * b₁ j j' * bitLift (v j) * bitLift (v j')) ≡
      ∑ i : Fin (3 + s), (-2 * q₁ i) * bitLift (z i) [ZMOD 8] := by
    rw [show (∑ j : ι, 2 * a₁ j * bitLift (v j)) = ∑ i : Fin (3 + s),
        (-2 * q₁ i) * ∑ j : ι, bitLift (R j i) * bitLift (v j) by
      simp_rw [a₁, mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        ring, show (∑ j : ι, ∑ j' : ι, 4 * b₁ j j' * bitLift (v j) * bitLift (v j')) =
        ∑ i : Fin (3 + s), 4 * q₁ i * ∑ j : ι, ∑ j' : ι, (if e j < e j' then
          bitLift (R j i) * bitLift (R j' i) * bitLift (v j) * bitLift (v j') else 0) by
      simp_rw [b₁, Finset.mul_sum, Finset.sum_mul]; rw [sum_sum_sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring, ← Finset.sum_add_distrib]
    exact modEq_sum Finset.univ fun i _ ↦
      quad_linear_step_mod_eight e (q₁ i) (fun j ↦ R j i) v (z i) (hdot_z i)
  have hpart2 : (∑ j : ι, 2 * a₂ j * bitLift (v j)) +
      (∑ j : ι, ∑ j' : ι, 4 * b₂ j j' * bitLift (v j) * bitLift (v j')) ≡
      ∑ i : Fin (3 + s), ∑ i' : Fin (3 + s),
        (if i < i' then 4 * q₂ i i' * bitLift (z i) * bitLift (z i') else 0) [ZMOD 8] := by
    let F : ι → ι → ℤ := fun j j' ↦ 4 * ∑ i : Fin (3 + s), ∑ i' : Fin (3 + s),
      if i < i' then q₂ i i' * bitLift (R j i) * bitLift (R j' i') else 0
    have hF1 : (∑ j : ι, 2 * a₂ j * bitLift (v j)) = ∑ j : ι, F j j * bitLift (v j) :=
      Finset.sum_congr rfl fun _ _ ↦ by
        simp only [a₂, F, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    have hF2 : (∑ j : ι, ∑ j' : ι, 4 * b₂ j j' * bitLift (v j) * bitLift (v j')) =
        ∑ j : ι, ∑ j' : ι, if j ≠ j' then F j j' * bitLift (v j) * bitLift (v j') else 0 :=
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ by
        by_cases h : j ≠ j' <;> simp [h, b₂, F]
    have hF3 : (∑ j : ι, ∑ j' : ι, F j j' * bitLift (v j) * bitLift (v j')) =
        ∑ i : Fin (3 + s), ∑ i' : Fin (3 + s), if i < i' then 4 * q₂ i i' *
          (∑ j : ι, bitLift (R j i) * bitLift (v j)) *
          (∑ j' : ι, bitLift (R j' i') * bitLift (v j')) else 0 := by
      simp only [F, Finset.mul_sum, Finset.sum_mul, ite_mul, zero_mul, mul_ite, mul_zero]
      rw [sum_four_swap]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
      by_cases hii' : i < i' <;> simp only [hii', ↓reduceIte, Finset.sum_const_zero]
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hF1, hF2, sum_diag_add_offdiag F v, hF3]
    exact modEq_sum Finset.univ fun i _ ↦ modEq_sum Finset.univ fun i' _ ↦ by
      split_ifs <;> [exact quad_pair_step_mod_eight _ _ _ v _ _ (hdot_z i) (hdot_z i'); rfl]
  have hwt : (hammingNorm v : ℤ) ≡ (∑ i : Fin (3 + s), 2 * q₁ i * bitLift (z i)) +
      (∑ i : Fin (3 + s), ∑ i' : Fin (3 + s),
        if i < i' then (-4) * q₂ i i' * bitLift (z i) * bitLift (z i') else 0) +
      4 * cczCubicBit x [ZMOD 8] := by
    have hbh := hammingNorm_sum_modEq_eight (fun i : Fin (3 + s) ↦ z i • G₀.row i)
    rw [← show v = ∑ i, z i • G₀.row i by ext j; simp [v, Matrix.vecMul, dotProduct]] at hbh
    have hterm1 (i) : (hammingNorm (z i • G₀.row i) : ℤ) = 2 * q₁ i * bitLift (z i) := by
      rcases hrow_even i with ⟨k, hk⟩; have hq : q₁ i = (k : ℤ) := by simp [q₁]; omega
      rcases zmod2_eq_zero_or_one (z i) with hz | hz <;> simp [hz, hq, hk]; ring
    have hterm2 : (-2 : ℤ) * (∑ T ∈ (Finset.univ : Finset (Fin (3 + s))).powersetCard 2,
          (hammingNorm (∏ i ∈ T, z i • G₀.row i) : ℤ)) = ∑ i : Fin (3 + s), ∑ i' : Fin (3 + s),
        if i < i' then (-4) * q₂ i i' * bitLift (z i) * bitLift (z i') else 0 := by
      rw [sum_powersetCard_two]; simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
      split_ifs with hii'; swap; · simp
      rw [Finset.prod_pair hii'.ne]; rcases hpair_even i i' with ⟨k, hk⟩
      have hq : q₂ i i' = (k : ℤ) := by simp [q₂]; omega
      rcases zmod2_eq_zero_or_one (z i) with hi | hi <;>
        rcases zmod2_eq_zero_or_one (z i') with hi' | hi' <;> simp [hi, hi', hq, hk]; ring
    have hterm3 : 4 * (∑ T ∈ (Finset.univ : Finset (Fin (3 + s))).powersetCard 3,
          (hammingNorm (∏ i ∈ T, z i • G₀.row i) : ℤ)) ≡ 4 * cczCubicBit x [ZMOD 8] := by
      let TK : Finset (Fin (3 + s)) := Finset.univ.map ⟨Fin.castAdd s, Fin.castAdd_injective 3 s⟩
      have hTK_mem : TK ∈ (Finset.univ : Finset (Fin (3 + s))).powersetCard 3 :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [TK]⟩
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ hTK_mem]
      have hTK_mod :
          4 * (hammingNorm (∏ i ∈ TK, z i • G₀.row i) : ℤ) ≡ 4 * cczCubicBit x [ZMOD 8] := by
        rw [show ∏ i ∈ TK, z i • G₀.row i = (x 0 * x 1 * x 2) • (K.row 0 * K.row 1 * K.row 2) by
            simp only [TK, Finset.prod_map, Fin.prod_univ_three]
            ext j; simp [z, G₀, finSumFinEquiv_symm_apply_castAdd]; ring, cczCubicBit_apply]
        by_cases hx : x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1
        · rcases hx with ⟨h0, h1, h2⟩
          simp only [h0, h1, h2, Fin.isValue, mul_one, one_smul, ↓reduceIte, and_self]
          rcases hCH₀.k3 with ⟨k, hk⟩
          rw [hk, Int.modEq_iff_dvd]
          exact ⟨-k, by push_cast; ring⟩
        · have hx0 : x 0 * x 1 * x 2 = 0 := by
            by_cases h0 : x 0 = 1
            · by_cases h1 : x 1 = 1
              · have h2 : x 2 ≠ 1 := fun h2 ↦ hx ⟨h0, h1, h2⟩
                have h20 := (by decide : ∀ a : ZMod 2, a ≠ 1 → a = 0) (x 2) h2
                rw [h20, mul_zero]
              · have h10 := (by decide : ∀ a : ZMod 2, a ≠ 1 → a = 0) (x 1) h1
                rw [h10, mul_zero, zero_mul]
            · have h00 := (by decide : ∀ a : ZMod 2, a ≠ 1 → a = 0) (x 0) h0
              rw [h00, zero_mul, zero_mul]
          simp [hx, hx0]
      refine (hTK_mod.add (Int.modEq_zero_iff_dvd.mpr <|
        Finset.dvd_sum fun T hT ↦ ?_)).trans (by simp)
      obtain ⟨hne_TK, hT_mem⟩ := Finset.mem_erase.mp hT
      have hcard3 : T.card = 3 := (Finset.mem_powersetCard.mp hT_mem).2
      obtain ⟨l, hlT⟩ : ∃ l : Fin s, Fin.natAdd 3 l ∈ T := by
        by_contra hnone; apply hne_TK
        refine Finset.eq_of_subset_of_card_le (fun r hr ↦ ?_) (by simp [TK, hcard3])
        rcases finSumFinEquiv.surjective r with ⟨i | l, rfl⟩ <;> [exact Finset.mem_map.mpr
          ⟨i, Finset.mem_univ _, (finSumFinEquiv_apply_left i).symm⟩;
          exact absurd ⟨l, by simpa [finSumFinEquiv_apply_right] using hr⟩ hnone]
      obtain ⟨r₁, r₂, hr₁₂, hT'_eq⟩ := Finset.card_eq_two.mp
        (by rw [Finset.card_erase_of_mem hlT, hcard3])
      rw [show ∏ i ∈ T, z i • G₀.row i = (∏ i ∈ T, z i) • ∏ i ∈ T, G₀.row i by
        ext j; simp [Finset.prod_mul_distrib]]
      rcases zmod2_eq_zero_or_one (∏ i ∈ T, z i) with hbz | hbz; · simp [hbz]
      rw [hbz, one_smul, ← Finset.mul_prod_erase T _ hlT, hT'_eq, Finset.prod_pair hr₁₂,
        hrow_inr, mul_comm (S₀.row l)]
      rcases h2_cs _ (hG_c₁ r₁) _ (hG_c₁ r₂) (S₀.row l)
        (NestedCSSCode.mem_ofStacked_c₂_iff.mpr ⟨Pi.single l 1, by simp⟩) with ⟨k, hk⟩
      exact ⟨k, by rw [hk]; push_cast; ring⟩
    exact hbh.trans (by simp_rw [hterm1]; rw [show ∀ u v w : ℤ,
      u - 2 * v + w = u + (-2) * v + w by intros; ring, hterm2]; exact Int.ModEq.rfl.add hterm3)
  dsimp only; rw [hv_eq]; refine (congrArg (· % 8) ?_).trans
    (((hpart1.add hpart2).add hwt).trans (congrArg (· % 8) ?_))
  · simp only [mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, ← mul_assoc,
      show (2 : ℤ) * 2 = 4 by norm_num]; abel
  · rw [show ∀ A B C D E : ℤ, (A + B) + (C + D + E) = (A + C) + (B + D) + E by intros; ring,
      ← Finset.sum_add_distrib, Finset.sum_eq_zero (fun _ _ ↦ by ring), zero_add,
      ← Finset.sum_add_distrib]; simp_rw [← Finset.sum_add_distrib]
    rw [Finset.sum_eq_zero (fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> ring),
      zero_add]

/-- **Theorem 3.3(i)** (sufficiency, `\label{thm:exp-NS}`): if `G = [K; S]` satisfies all nine
Campbell–Howard conditions, then there exists a diagonal Clifford product `C` of `S` and
off-diagonal `CZ` gates such that `C ∘ transversalT` realizes logical CCZ. -/
theorem exists_isDiagCliffordProduct_realizesLogicalCCZ_of_satisfiesCH {ι σ : Type*} [Fintype ι]
    [Fintype σ] {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)}
    (hCH : SatisfiesCH K S) :
    ∃ C : QubitSpace ι →ₗ[ℂ] QubitSpace ι,
      IsDiagCliffordProduct C ∧ RealizesLogicalCCZ K S (C ∘ₗ transversalT) := by
  classical
  obtain ⟨S₀, _, hgen, hli_S₀⟩ := exists_rowBasis_matrix S
  obtain ⟨a, b, hcong⟩ := satisfiesCH_diagQuad_congr_basis K S₀ (hCH.of_row_ops (fun _ ↦ by simp)
    fun l ↦ by have hm := S₀.row_mem_generatedBy l; rwa [hgen] at hm) hli_S₀
  refine ⟨_, exists_isDiagCliffordProduct_of_coeffs a b, ?_⟩
  rw [diagQubitOp_comp_transversalT]; simp_rw [← zpow_add₀ omega8_ne_zero]
  rw [realizesLogicalCCZ_diagQubitOp_omega8_iff]
  intro x y; obtain ⟨y₀, hy₀⟩ := Matrix.mem_generatedBy_iff.mp
    (hgen ▸ Matrix.mem_generatedBy_iff.mpr ⟨y, rfl⟩)
  simpa [← hy₀] using hcong x y₀

/-- **Theorem 3.3** (Campbell–Howard equivalence with `IsDiagCliffordProduct`,
`\label{thm:exp-NS}`). -/
theorem satisfiesCH_iff_exists_isDiagCliffordProduct {ι σ : Type*} [Fintype ι]
    [Fintype σ] (K : Matrix (Fin 3) ι (ZMod 2)) (S : Matrix σ ι (ZMod 2)) :
    SatisfiesCH K S ↔
      ∃ C : QubitSpace ι →ₗ[ℂ] QubitSpace ι,
        IsDiagCliffordProduct C ∧ RealizesLogicalCCZ K S (C ∘ₗ transversalT) :=
  ⟨exists_isDiagCliffordProduct_realizesLogicalCCZ_of_satisfiesCH,
   fun ⟨_, hC, hreal⟩ ↦ satisfiesCH_of_isDiagCliffordOp_realizesLogicalCCZ
     (isDiagCliffordProduct_isDiagCliffordOp hC) hreal⟩

/-- **Theorem 3.3** (Campbell–Howard equivalence with `IsDiagCliffordOp`, `\label{thm:exp-NS}`).
-/
theorem satisfiesCH_iff_exists_isDiagCliffordOp {ι σ : Type*} [Fintype ι]
    [Fintype σ] (K : Matrix (Fin 3) ι (ZMod 2)) (S : Matrix σ ι (ZMod 2)) :
    SatisfiesCH K S ↔
      ∃ C : QubitSpace ι →ₗ[ℂ] QubitSpace ι,
        IsDiagCliffordOp C ∧ RealizesLogicalCCZ K S (C ∘ₗ transversalT) :=
  ⟨fun hCH ↦ let ⟨C, hC, h⟩ := exists_isDiagCliffordProduct_realizesLogicalCCZ_of_satisfiesCH hCH
    ⟨C, isDiagCliffordProduct_isDiagCliffordOp hC, h⟩,
   fun ⟨_, hC, hreal⟩ ↦ satisfiesCH_of_isDiagCliffordOp_realizesLogicalCCZ hC hreal⟩

/-! ### 3. Signed weight and `T/T^\dagger` overlap criterion (Proposition 3.5) -/

/-- `signedWeight Γ v = ∑ j, Γ j * bitLift (v j)`. -/
theorem signedWeight_eq_sum_bitLift {ι : Type*} [Fintype ι] (Γ : ι → ℤ) (v : ι → ZMod 2) :
    signedWeight Γ v = ∑ j : ι, Γ j * bitLift (v j) := by
  simp only [signedWeight_def, bitLift_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

/-- For a sign vector `Γ ∈ {±1}^ι`, `sw_Γ(v) ≡ |v| [ZMOD 2]` (`(signedWeight Γ v : ZMod 2) =
(hammingNorm v : ZMod 2)`). -/
theorem signedWeight_zmod_two_eq_hammingNorm {ι : Type*} [Fintype ι] {Γ : ι → ℤ}
    (hΓ : IsSignVec Γ) (v : ι → ZMod 2) :
    (signedWeight Γ v : ZMod 2) = (hammingNorm v : ZMod 2) := by
  rw [isSignVec_iff] at hΓ; rw [← Int.cast_natCast (R := ZMod 2), hammingNorm_eq_sum_bitLift,
    signedWeight_eq_sum_bitLift]; push_cast; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases hΓ j with h | h <;> simp [h, (by decide : ((-1 : ℤ) : ZMod 2) = 1)]

/-- Any `T/T^\dagger` sign vector `Γ ∈ {±1}^ι` realizes `transversalTPattern Γ` as
`C ∘ transversalT` with `IsSingleQubitDiagCliffordOp C` (applying `(physS j) ^ 3 = S^\dagger`
where `Γ j = -1`). -/
theorem transversalTPattern_eq_comp_transversalT {ι : Type*} [Fintype ι] {Γ : ι → ℤ}
    (hΓ : IsSignVec Γ) :
    ∃ C : QubitSpace ι →ₗ[ℂ] QubitSpace ι,
      IsSingleQubitDiagCliffordOp C ∧ transversalTPattern Γ = C ∘ₗ transversalT := by
  classical
  rw [isSignVec_iff] at hΓ
  obtain ⟨C, hC_mem, hC_eq⟩ := exists_prod_physS_eq ((Set.range (globalPhaseOp (ι := ι))) ∪
    (Set.range (physS (ι := ι))) ∪ (Set.range (physZ (ι := ι))))
    (fun _ h ↦ Or.inl (Or.inr h)) (fun j ↦ if Γ j = 1 then 0 else 3)
  refine ⟨C, isSingleQubitDiagCliffordOp_def C ▸ hC_mem, ?_⟩
  rw [transversalTPattern_def, hC_eq, diagQubitOp_comp_transversalT]; congr 1; ext v
  rw [← zpow_add₀ omega8_ne_zero, omega8_zpow_eq_zpow_iff, signedWeight_eq_sum_bitLift,
    hammingNorm_eq_sum_bitLift, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine modEq_sum Finset.univ fun j _ ↦ ?_
  rcases hΓ j with h1 | hm1
  · simp [h1]
  · simp only [hm1, show (-1 : ℤ) ≠ 1 by norm_num, ↓reduceIte, Int.modEq_iff_dvd]
    exact ⟨bitLift (v j), by ring⟩

/-- `transversalTPattern Γ` realizes logical CCZ iff `IsSingleQubitTransversalCCZ K S Γ`. -/
theorem realizesLogicalCCZ_transversalTPattern_iff {ι σ : Type*} [Fintype ι]
    [Fintype σ] (K : Matrix (Fin 3) ι (ZMod 2)) (S : Matrix σ ι (ZMod 2)) (Γ : ι → ℤ) :
    RealizesLogicalCCZ K S (transversalTPattern Γ) ↔ IsSingleQubitTransversalCCZ K S Γ := by
  rw [transversalTPattern_def, realizesLogicalCCZ_diagQubitOp_omega8_iff,
    isSingleQubitTransversalCCZ_iff]

private lemma signedWeight_fromRows_mod_eight {ι σ : Type*} [Fintype ι] [Fintype σ]
    (K : Matrix (Fin 3) ι (ZMod 2)) (S : Matrix σ ι (ZMod 2)) (Γ : ι → ℤ)
    (e : (Fin 3 ⊕ σ) ≃ Fin (Fintype.card (Fin 3 ⊕ σ)))
    (z : Fin (Fintype.card (Fin 3 ⊕ σ)) → ZMod 2) :
    let G : Matrix (Fin (Fintype.card (Fin 3 ⊕ σ))) ι (ZMod 2) :=
      (Matrix.fromRows K S).submatrix e.symm id
    (signedWeight Γ (z ᵥ* G) : ZMod 8) = ∑ T : Finset (Fin (Fintype.card (Fin 3 ⊕ σ))),
      (if 1 ≤ T.card ∧ T.card ≤ 3 then
        (((-2 : ℤ) ^ (T.card - 1) * signedWeight Γ (∏ i ∈ T, G.row i)) : ZMod 8) else 0) *
        ∏ i ∈ T, (if z i = 0 then (0 : ZMod 8) else 1) := by
  intro G; rw [signedWeight_eq_sum_bitLift, sum_mul_bitLift_vecMul_eq]; push_cast
  refine Finset.sum_congr rfl fun T _ ↦ ?_; congr 1
  rcases (by omega : T.card = 0 ∨ (1 ≤ T.card ∧ T.card ≤ 3) ∨ 4 ≤ T.card) with hc | hc | hc
  · simp [Finset.card_eq_zero.mp hc]
  · simp [hc, Finset.card_pos.mp (by omega : 0 < T.card)]
  · simp only [Finset.card_pos.mp (by omega : 0 < T.card), ↓reduceIte,
      show ¬(1 ≤ T.card ∧ T.card ≤ 3) by omega, show T.card - 1 = 3 + (T.card - 4) by omega,
      pow_add, show (-2 : ZMod 8) ^ 3 = 0 by decide, zero_mul, zero_mul]

private def inlEmb {σ : Type*} {m : ℕ} (e : (Fin 3 ⊕ σ) ≃ Fin m) : Fin 3 ↪ Fin m :=
  ⟨fun i ↦ e (Sum.inl i), fun _ _ h ↦ Sum.inl.inj (e.injective h)⟩

private lemma inlEmb_apply {σ : Type*} {m : ℕ} (e : (Fin 3 ⊕ σ) ≃ Fin m) (i : Fin 3) :
    inlEmb e i = e (Sum.inl i) := rfl

private lemma triple_eq_map_inl_iff {σ : Type*} {m : ℕ} (e : (Fin 3 ⊕ σ) ≃ Fin m)
    {r r' r'' : Fin 3 ⊕ σ} (h12 : r ≠ r') (h13 : r ≠ r'') (h23 : r' ≠ r'') :
    ({e r, e r', e r''} : Finset (Fin m)) = Finset.univ.map (inlEmb e) ↔
      r.isLeft ∧ r'.isLeft ∧ r''.isLeft := by
  refine ⟨fun h ↦ ?_, fun ⟨_, _, _⟩ ↦ ?_⟩
  · have hm {x} (hx : e x ∈ ({e r, e r', e r''} : Finset (Fin m))) : x.isLeft := by
      rw [h] at hx; obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hx
      rw [inlEmb_apply] at hi; rw [← e.injective hi]; simp
    exact ⟨hm (by simp), hm (by simp), hm (by simp)⟩
  · rcases r with i₁ | _ <;> rcases r' with i₂ | _ <;> rcases r'' with i₃ | _ <;>
      try contradiction
    have hfin := (by decide : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      ∀ i, i = a ∨ i = b ∨ i = c) i₁ i₂ i₃ (mt (congrArg Sum.inl) h12)
      (mt (congrArg Sum.inl) h13) (mt (congrArg Sum.inl) h23)
    ext k; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, inlEmb_apply]
    exact ⟨by rintro (rfl | rfl | rfl); exacts [⟨i₁, rfl⟩, ⟨i₂, rfl⟩, ⟨i₃, rfl⟩],
      by rintro ⟨i, rfl⟩; rcases hfin i with rfl | rfl | rfl <;> simp⟩

/-- **Proposition 3.5** (`\label{prop:exp-signed-overlaps}`,
`\label{eq:exp-signed-overlap-conditions}`): characterization of
`IsSingleQubitTransversalCCZ K S Γ` by signed-weight congruences on single rows (mod 8), pairs
of distinct rows (mod 4), and triples of distinct rows (mod 2) of `G = Matrix.fromRows K S`
(yielding `1 [ZMOD 2]` on `{K₀, K₁, K₂}` and `0 [ZMOD 2]` on all other distinct triples). -/
theorem isSingleQubitTransversalCCZ_iff_signed_overlaps {ι σ : Type*} [Fintype ι] [Fintype σ]
    (K : Matrix (Fin 3) ι (ZMod 2)) (S : Matrix σ ι (ZMod 2)) (Γ : ι → ℤ) :
    IsSingleQubitTransversalCCZ K S Γ ↔
      (∀ r : Fin 3 ⊕ σ, signedWeight Γ ((Matrix.fromRows K S).row r) ≡ 0 [ZMOD 8]) ∧
        (∀ r r' : Fin 3 ⊕ σ, r ≠ r' →
          signedWeight Γ ((Matrix.fromRows K S).row r *
            (Matrix.fromRows K S).row r') ≡ 0 [ZMOD 4]) ∧
        (∀ r r' r'' : Fin 3 ⊕ σ, r ≠ r' → r ≠ r'' → r' ≠ r'' →
          signedWeight Γ ((Matrix.fromRows K S).row r * (Matrix.fromRows K S).row r' *
            (Matrix.fromRows K S).row r'') ≡
            (if r.isLeft ∧ r'.isLeft ∧ r''.isLeft then 1 else 0) [ZMOD 2]) := by
  classical
  let m := Fintype.card (Fin 3 ⊕ σ); let e : (Fin 3 ⊕ σ) ≃ Fin m := Fintype.equivFin _
  let G : Matrix (Fin m) ι (ZMod 2) := (Matrix.fromRows K S).submatrix e.symm id
  let TK : Finset (Fin m) := Finset.univ.map (inlEmb e)
  have hne_card (U : Finset (Fin m)) (hU : U.card ≠ 3) :
      (if U = TK then (4 : ZMod 8) else 0) = 0 :=
    ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ (by simp [TK] : TK.card = 3)) hU
  let c_sw : Finset (Fin m) → ZMod 8 := fun T ↦ if 1 ≤ T.card ∧ T.card ≤ 3 then
    (((-2 : ℤ) ^ (T.card - 1) * signedWeight Γ (∏ i ∈ T, G.row i)) : ZMod 8) else 0
  rw [show IsSingleQubitTransversalCCZ K S Γ ↔
      ∀ T : Finset (Fin m), c_sw T = if T = TK then 4 else 0 by
    rw [isSingleQubitTransversalCCZ_iff,
      ← multilinear_zmod8_eq_iff c_sw (fun T ↦ if T = TK then 4 else 0)]
    refine ⟨fun h z ↦ ?_, fun h x y ↦ ?_⟩
    · rw [← signedWeight_fromRows_mod_eight K S Γ e z, vecMul_fromRows_submatrix,
        zmod8_eq_iff_modEq.mpr (h _ _)]; exact cczCubicBit_eq_single_term (inlEmb e) z
    · let z : Fin m → ZMod 2 := fun k ↦ Sum.elim x y (e.symm k); have hz := h z
      rw [← signedWeight_fromRows_mod_eight K S Γ e z, vecMul_fromRows_sumElim] at hz
      have hrhs := cczCubicBit_eq_single_term (inlEmb e) z
      rw [show (fun i : Fin 3 ↦ z (inlEmb e i)) = x from
        funext fun i ↦ by simp [z, inlEmb_apply]] at hrhs
      exact zmod8_eq_iff_modEq.mp (hz.trans hrhs.symm)]
  have hrow_G (r) : G.row (e r) = (Matrix.fromRows K S).row r := by ext j; simp [G]
  have hc1 (r) : c_sw {e r} = (signedWeight Γ ((Matrix.fromRows K S).row r) : ZMod 8) := by
    simp [c_sw, hrow_G]
  have hc2 {r r'} (h : r ≠ r') : c_sw {e r, e r'} = (((-2 : ℤ) * signedWeight Γ
      ((Matrix.fromRows K S).row r * (Matrix.fromRows K S).row r') : ℤ) : ZMod 8) := by
    simp [c_sw, Finset.card_pair (e.injective.ne h), Finset.prod_pair (e.injective.ne h), hrow_G]
  have hc3 {r r' r''} (h12 : r ≠ r') (h13 : r ≠ r'') (h23 : r' ≠ r'') :
      c_sw {e r, e r', e r''} = ((4 * signedWeight Γ ((Matrix.fromRows K S).row r *
        (Matrix.fromRows K S).row r' * (Matrix.fromRows K S).row r'') : ℤ) : ZMod 8) := by
    have hn1 : e r ∉ ({e r', e r''} : Finset (Fin m)) := by
      simp [e.injective.ne h12, e.injective.ne h13]
    simp only [c_sw, Finset.card_insert_of_notMem hn1, Finset.card_pair (e.injective.ne h23),
      Nat.reduceAdd, Nat.one_le_ofNat, Nat.le_refl, and_self, ↓reduceIte, Nat.add_one_sub_one,
      Finset.prod_insert hn1, Finset.prod_pair (e.injective.ne h23), hrow_G, mul_assoc]
    push_cast; rw [show ((-2 : ZMod 8) ^ 2) = 4 by decide]
  refine ⟨fun h ↦ ⟨fun r ↦ ?_, fun r r' hne ↦ ?_, fun r r' r'' h12 h13 h23 ↦ ?_⟩, ?_⟩
  · have hc := h {e r}; rw [hc1, hne_card _ (by simp)] at hc; exact zmod8_eq_iff_modEq.mp hc
  · have hc := h {e r, e r'}
    rw [hc2 hne, hne_card _ (by rw [Finset.card_pair (e.injective.ne hne)]; norm_num)] at hc
    exact zmod8_neg_two_mul_eq_zero_iff.mp hc
  · have hc := h {e r, e r', e r''}
    rw [hc3 h12 h13 h23, if_congr (triple_eq_map_inl_iff e h12 h13 h23) rfl rfl] at hc
    exact zmod8_four_mul_eq_iff.mp hc
  · rintro ⟨h1, h2, h3⟩ T; by_cases hcard : 1 ≤ T.card ∧ T.card ≤ 3; swap
    · simp only [c_sw, hcard, ↓reduceIte, hne_card T (by omega)]
    obtain ⟨U, rfl⟩ : ∃ U : Finset (Fin 3 ⊕ σ), U.map e.toEmbedding = T :=
      ⟨T.map e.symm.toEmbedding, by ext k; simp⟩
    rw [Finset.card_map] at hcard
    rcases (by omega : U.card = 1 ∨ U.card = 2 ∨ U.card = 3) with hc | hc | hc
    · obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp hc
      rw [Finset.map_singleton, Equiv.coe_toEmbedding, hc1, hne_card _ (by simp)]
      exact zmod8_eq_iff_modEq.mpr (h1 r)
    · obtain ⟨r₁, r₂, hne, rfl⟩ := Finset.card_eq_two.mp hc
      rw [Finset.map_insert, Finset.map_singleton, Equiv.coe_toEmbedding, hc2 hne,
        hne_card _ (by rw [Finset.card_pair (e.injective.ne hne)]; norm_num)]
      exact zmod8_neg_two_mul_eq_zero_iff.mpr (h2 r₁ r₂ hne)
    · obtain ⟨r₁, r₂, r₃, h12, h13, h23, rfl⟩ := finset_card_three_elim hc
      rw [Finset.map_insert, Finset.map_insert, Finset.map_singleton, Equiv.coe_toEmbedding,
        hc3 h12 h13 h23, if_congr (triple_eq_map_inl_iff e h12 h13 h23) rfl rfl]
      exact zmod8_four_mul_eq_iff.mpr (h3 r₁ r₂ r₃ h12 h13 h23)

/-- **Proposition 3.5** (`\label{eq:exp-signed-stabilizer-cancellation}`): whenever all
signed-weight overlap conditions involving at least one stabilizer row hold,
`sw_Γ(x ᵥ* K + y ᵥ* S) ≡ sw_Γ(x ᵥ* K) [ZMOD 8]` for all `x, y`. -/
theorem signedWeight_add_stabilizer_modEq_eight {ι σ : Type*} [Fintype ι] [Fintype σ]
    (K : Matrix (Fin 3) ι (ZMod 2)) (S : Matrix σ ι (ZMod 2)) (Γ : ι → ℤ)
    (hs1 : ∀ l : σ, signedWeight Γ (S.row l) ≡ 0 [ZMOD 8])
    (hks1 : ∀ (i : Fin 3) (l : σ), signedWeight Γ (K.row i * S.row l) ≡ 0 [ZMOD 4])
    (hs2 : ∀ l l' : σ, l ≠ l' → signedWeight Γ (S.row l * S.row l') ≡ 0 [ZMOD 4])
    (hks2 : ∀ (i i' : Fin 3) (l : σ), i ≠ i' →
      signedWeight Γ (K.row i * K.row i' * S.row l) ≡ 0 [ZMOD 2])
    (hks3 : ∀ (i : Fin 3) (l l' : σ), l ≠ l' →
      signedWeight Γ (K.row i * S.row l * S.row l') ≡ 0 [ZMOD 2])
    (hs3 : ∀ l l' l'' : σ, l ≠ l' → l ≠ l'' → l' ≠ l'' →
      signedWeight Γ (S.row l * S.row l' * S.row l'') ≡ 0 [ZMOD 2])
    (x : Fin 3 → ZMod 2) (y : σ → ZMod 2) :
    signedWeight Γ (x ᵥ* K + y ᵥ* S) ≡ signedWeight Γ (x ᵥ* K) [ZMOD 8] := by
  classical
  let m := Fintype.card (Fin 3 ⊕ σ); let e : (Fin 3 ⊕ σ) ≃ Fin m := Fintype.equivFin _
  let G : Matrix (Fin m) ι (ZMod 2) := (Matrix.fromRows K S).submatrix e.symm id
  let z : Fin m → ZMod 2 := fun k ↦ Sum.elim x y (e.symm k)
  let z₀ : Fin m → ZMod 2 := fun k ↦ Sum.elim x 0 (e.symm k)
  have hrow (u) : G.row u = (Matrix.fromRows K S).row (e.symm u) := rfl
  have hpair (l : σ) {r : Fin 3 ⊕ σ} (hne : Sum.inr l ≠ r) :
      signedWeight Γ (S.row l * G.row (e r)) ≡ 0 [ZMOD 4] := by
    rcases r with i | l' <;> simp only [hrow, Equiv.symm_apply_apply]
    · rw [fromRows_row_inl, mul_comm]; exact hks1 i l
    · rw [fromRows_row_inr]; exact hs2 l l' (mt (congrArg Sum.inr) hne)
  have htrip (l : σ) {r₁ r₂ : Fin 3 ⊕ σ} (h1 : Sum.inr l ≠ r₁) (h2 : Sum.inr l ≠ r₂)
      (h12 : r₁ ≠ r₂) : signedWeight Γ (S.row l * G.row (e r₁) * G.row (e r₂)) ≡ 0 [ZMOD 2] := by
    have hs (a b : σ) (h : (Sum.inr a : Fin 3 ⊕ _) ≠ Sum.inr b) : a ≠ b :=
      mt (congrArg Sum.inr) h
    rcases r₁ with i₁ | l₁ <;> rcases r₂ with i₂ | l₂ <;>
      simp only [hrow, Equiv.symm_apply_apply, fromRows_row_inl, fromRows_row_inr]
    · rw [mul_rotate]; exact hks2 i₁ i₂ l (mt (congrArg Sum.inl) h12)
    · rw [mul_rotate]; exact hks3 i₁ l₂ l (hs _ _ h2).symm
    · rw [mul_comm, mul_comm (S.row l), ← mul_assoc]; exact hks3 i₂ l₁ l (hs _ _ h1).symm
    · rw [mul_rotate]; exact hs3 l₁ l₂ l (hs _ _ h12) (hs _ _ h1).symm (hs _ _ h2).symm
  rw [← zmod8_eq_iff_modEq, ← vecMul_fromRows_sumElim K S e x y,
    ← show z₀ ᵥ* G = x ᵥ* K by simpa using vecMul_fromRows_sumElim K S e x 0,
    signedWeight_fromRows_mod_eight K S Γ e z, signedWeight_fromRows_mod_eight K S Γ e z₀]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  by_cases hstab : ∃ l : σ, e (Sum.inr l) ∈ T; swap
  · congr 1; refine Finset.prod_congr rfl fun k hk ↦ ?_
    rcases hsym : e.symm k with i | l; · simp [z, z₀, hsym]
    exact absurd ⟨l, by rw [← hsym, Equiv.apply_symm_apply]; exact hk⟩ hstab
  obtain ⟨l, hl⟩ := hstab; by_cases hcard : 1 ≤ T.card ∧ T.card ≤ 3; swap
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcard, zero_mul, zero_mul]
  have hGa : G.row (e (Sum.inr l)) = S.row l := by ext j; simp [G]
  suffices h0 : (((-2 : ℤ) ^ (T.card - 1) * signedWeight Γ (∏ i ∈ T, G.row i)) : ZMod 8) = 0 by
    simp only [hcard, and_self, ↓reduceIte]; dsimp only [G] at h0; rw [h0, zero_mul, zero_mul]
  rcases (by omega : T.card = 1 ∨ T.card = 2 ∨ T.card = 3) with hc1 | hc2 | hc3
  · obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp hc1; obtain rfl := Finset.mem_singleton.mp hl
    simpa [hGa] using zmod8_eq_iff_modEq.mpr (hs1 l)
  · obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hl, hc2])
    obtain ⟨r, rfl⟩ := e.surjective b
    rw [hc2, ← Finset.mul_prod_erase T _ hl, hb, Finset.prod_singleton, hGa,
      show ((-2 : ℤ) : ZMod 8) ^ (2 - 1) = (-2 : ℤ) by norm_num, ← Int.cast_mul]
    exact zmod8_neg_two_mul_eq_zero_iff.mpr (hpair l fun h ↦
      Finset.notMem_erase (e (Sum.inr l)) T (by rw [hb, h]; simp))
  · obtain ⟨b, c, hbc, hTe⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hl, hc3])
    obtain ⟨r₁, rfl⟩ := e.surjective b; obtain ⟨r₂, rfl⟩ := e.surjective c
    have hnot : e (Sum.inr l) ∉ ({e r₁, e r₂} : Finset (Fin m)) := hTe ▸ Finset.notMem_erase _ T
    rw [hc3, ← Finset.mul_prod_erase T _ hl, hTe, Finset.prod_pair hbc, hGa, ← mul_assoc,
      show (((-2 : ℤ) : ZMod 8) ^ (3 - 1)) = ((4 : ℤ) : ZMod 8) by norm_num, ← Int.cast_mul]
    exact (zmod8_four_mul_eq_iff (p := False)).mpr <| by
      simpa using htrip l (mt (congrArg e) fun h ↦ hnot (by simp [h]))
        (mt (congrArg e) fun h ↦ hnot (by simp [h])) (mt (congrArg e) hbc)

/-- **Proposition 3.5** (`y = 0` reduction): assuming the stabilizer-involving signed-overlap
conditions, `IsSingleQubitTransversalCCZ K S Γ` reduces to checking the eight logical inputs
`x : Fin 3 → ZMod 2` at `y = 0`. -/
theorem isSingleQubitTransversalCCZ_of_stabilizer_and_logical {ι σ : Type*} [Fintype ι]
    [Fintype σ] (K : Matrix (Fin 3) ι (ZMod 2)) (S : Matrix σ ι (ZMod 2)) (Γ : ι → ℤ)
    (hs1 : ∀ l : σ, signedWeight Γ (S.row l) ≡ 0 [ZMOD 8])
    (hks1 : ∀ (i : Fin 3) (l : σ), signedWeight Γ (K.row i * S.row l) ≡ 0 [ZMOD 4])
    (hs2 : ∀ l l' : σ, l ≠ l' → signedWeight Γ (S.row l * S.row l') ≡ 0 [ZMOD 4])
    (hks2 : ∀ (i i' : Fin 3) (l : σ), i ≠ i' →
      signedWeight Γ (K.row i * K.row i' * S.row l) ≡ 0 [ZMOD 2])
    (hks3 : ∀ (i : Fin 3) (l l' : σ), l ≠ l' →
      signedWeight Γ (K.row i * S.row l * S.row l') ≡ 0 [ZMOD 2])
    (hs3 : ∀ l l' l'' : σ, l ≠ l' → l ≠ l'' → l' ≠ l'' →
      signedWeight Γ (S.row l * S.row l' * S.row l'') ≡ 0 [ZMOD 2])
    (hlog : ∀ x : Fin 3 → ZMod 2, signedWeight Γ (x ᵥ* K) ≡ 4 * cczCubicBit x [ZMOD 8]) :
    IsSingleQubitTransversalCCZ K S Γ :=
  isSingleQubitTransversalCCZ_iff.mpr fun x y ↦
    (signedWeight_add_stabilizer_modEq_eight K S Γ hs1 hks1 hs2 hks2 hks3 hs3 x y).trans (hlog x)

/-- CH specialization of `signedWeight_add_stabilizer_modEq_eight`: when `SatisfiesCH K S` and
`IsSignVec Γ`, the mod-2 stabilizer triple overlaps hold automatically. -/
theorem signedWeight_add_stabilizer_modEq_eight_of_satisfiesCH {ι σ : Type*} [Fintype ι]
    [Fintype σ] {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)} (hCH : SatisfiesCH K S)
    {Γ : ι → ℤ} (hΓ : IsSignVec Γ)
    (hs1 : ∀ l : σ, signedWeight Γ (S.row l) ≡ 0 [ZMOD 8])
    (hks1 : ∀ (i : Fin 3) (l : σ), signedWeight Γ (K.row i * S.row l) ≡ 0 [ZMOD 4])
    (hs2 : ∀ l l' : σ, l ≠ l' → signedWeight Γ (S.row l * S.row l') ≡ 0 [ZMOD 4])
    (x : Fin 3 → ZMod 2) (y : σ → ZMod 2) :
    signedWeight Γ (x ᵥ* K + y ᵥ* S) ≡ signedWeight Γ (x ᵥ* K) [ZMOD 8] := by
  have hev (v : ι → ZMod 2) (hv : Even (hammingNorm v)) : signedWeight Γ v ≡ 0 [ZMOD 2] := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, ← ZMod.intCast_eq_intCast_iff, Int.cast_zero,
      signedWeight_zmod_two_eq_hammingNorm hΓ v]; exact ZMod.natCast_eq_zero_iff_even.mpr hv
  exact signedWeight_add_stabilizer_modEq_eight K S Γ hs1 hks1 hs2
    (fun i i' l hne ↦ hev _ (hCH.ks2 hne l)) (fun i l l' hne ↦ hev _ (hCH.ks3 i hne))
    (fun l l' l'' h12 h13 h23 ↦ hev _ (hCH.s3 h12 h13 h23)) x y

/-- CH specialization of `isSingleQubitTransversalCCZ_of_stabilizer_and_logical`. -/
theorem isSingleQubitTransversalCCZ_of_satisfiesCH_stabilizer_and_logical {ι σ : Type*}
    [Fintype ι] [Fintype σ] {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)}
    (hCH : SatisfiesCH K S) {Γ : ι → ℤ} (hΓ : IsSignVec Γ)
    (hs1 : ∀ l : σ, signedWeight Γ (S.row l) ≡ 0 [ZMOD 8])
    (hks1 : ∀ (i : Fin 3) (l : σ), signedWeight Γ (K.row i * S.row l) ≡ 0 [ZMOD 4])
    (hs2 : ∀ l l' : σ, l ≠ l' → signedWeight Γ (S.row l * S.row l') ≡ 0 [ZMOD 4])
    (hlog : ∀ x : Fin 3 → ZMod 2, signedWeight Γ (x ᵥ* K) ≡ 4 * cczCubicBit x [ZMOD 8]) :
    IsSingleQubitTransversalCCZ K S Γ :=
  isSingleQubitTransversalCCZ_iff.mpr fun x y ↦
    (signedWeight_add_stabilizer_modEq_eight_of_satisfiesCH hCH hΓ hs1 hks1 hs2 x y).trans
      (hlog x)

/-! ### 4. Modulo-4 linear system (Corollary 3.6) -/

private lemma two_mul_sub_modEq_eight_iff_zmod4 (k S z : ℤ) :
    2 * k - 2 * S ≡ 4 * z [ZMOD 8] ↔ (S : ZMod 4) = (k : ZMod 4) - 2 * (z : ZMod 4) := by
  rw [Int.modEq_iff_dvd, eq_sub_iff_add_eq, ← sub_eq_zero,
    show (S : ZMod 4) + 2 * (z : ZMod 4) - (k : ZMod 4) = ((S + 2 * z - k : ℤ) : ZMod 4) by
      push_cast; ring, ZMod.intCast_zmod_eq_zero_iff_dvd]; norm_cast
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, by linarith⟩, fun ⟨m, hm⟩ ↦ ⟨m, by linarith⟩⟩

/-- **Corollary 3.6** (`\label{cor:exp-Z4}`, `\label{eq:exp-Z4half}`): under `SatisfiesCH K S`,
existence of a `T/T^\dagger` implementation of logical CCZ is equivalent to a binary solution
`γ : ι → ZMod 2` of the modulo-4 linear system `γ · c ≡ |c|/2 - 2 x₁ x₂ x₃ [ZMOD 4]`. -/
theorem admitsTTdagCCZ_iff_zmod4_system {ι σ : Type*} [Fintype ι] [Fintype σ]
    {K : Matrix (Fin 3) ι (ZMod 2)} {S : Matrix σ ι (ZMod 2)} (hCH : SatisfiesCH K S) :
    AdmitsTTdagCCZ K S ↔
      ∃ γ : ι → ZMod 2, ∀ (x : Fin 3 → ZMod 2) (y : σ → ZMod 2),
        let c := x ᵥ* K + y ᵥ* S
        ∑ j : ι, (if c j = 0 then (0 : ZMod 4) else (bitLift (γ j) : ZMod 4)) =
          (((hammingNorm c / 2 : ℕ) : ZMod 4) - 2 * (cczCubicBit x : ZMod 4)) := by
  have heq_iff (γ : ι → ZMod 2) (x : Fin 3 → ZMod 2) (y : σ → ZMod 2) :
      let c := x ᵥ* K + y ᵥ* S
      signedWeight (fun j ↦ if γ j = 0 then (1 : ℤ) else -1) c ≡ 4 * cczCubicBit x [ZMOD 8] ↔
        ∑ j : ι, (if c j = 0 then (0 : ZMod 4) else (bitLift (γ j) : ZMod 4)) =
          (((hammingNorm c / 2 : ℕ) : ZMod 4) - 2 * (cczCubicBit x : ZMod 4)) := by
    intro c; obtain ⟨k, hk⟩ := hCH.even_hammingNorm_of_mem_c₁
      (NestedCSSCode.mem_ofStacked_c₁_iff.mpr ⟨x, y, rfl⟩)
    have hsw : signedWeight (fun j ↦ if γ j = 0 then (1 : ℤ) else -1) c =
        2 * (k : ℤ) - 2 * ∑ j : ι, (if c j = 0 then (0 : ℤ) else bitLift (γ j)) := by
      rw [signedWeight_eq_sum_bitLift, show (2 : ℤ) * (k : ℤ) = ∑ j : ι, bitLift (c j) by
          rw [← hammingNorm_eq_sum_bitLift, hk]; push_cast; ring, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        by_cases hcj : c j = 0 <;> by_cases hγj : γ j = 0 <;> simp [hcj, hγj, bitLift_def]
    rw [hsw, show hammingNorm c / 2 = k by dsimp only [c] at hk ⊢; omega,
      two_mul_sub_modEq_eight_iff_zmod4]; push_cast; rfl
  rw [admitsTTdagCCZ_iff]; refine ⟨fun ⟨Γ, hΓ, htrans⟩ ↦ ?_, fun ⟨γ, hsys⟩ ↦ ?_⟩
  · rw [isSignVec_iff] at hΓ; rw [isSingleQubitTransversalCCZ_iff] at htrans
    refine ⟨fun j ↦ if Γ j = 1 then 0 else 1, fun x y ↦ (heq_iff _ x y).mp ?_⟩
    rw [show (fun j ↦ if (if Γ j = 1 then (0 : ZMod 2) else 1) = 0 then (1 : ℤ) else -1) = Γ from
      funext fun j ↦ by rcases hΓ j with h | h <;> simp [h]]; exact htrans x y
  · exact ⟨_, isSignVec_iff.mpr fun j ↦ by split_ifs <;> simp,
      isSingleQubitTransversalCCZ_iff.mpr fun x y ↦ (heq_iff γ x y).mpr (hsys x y)⟩

/-- Any single-qubit diagonal Clifford correction `C` such that `C ∘ transversalT` realizes
logical CCZ on `(K, S)` forces both `SatisfiesCH K S` and a `ZMod 4` solution `γ : ι → ZMod 4`
to the exact same `ZMod 4` linear system of Corollary 3.6. Thus inconsistency over `ZMod 4`
rules out both `AdmitsTTdagCCZ` and every single-qubit diagonal Clifford correction. -/
theorem exists_zmod4_solution_of_isSingleQubitDiagCliffordOp_realizesLogicalCCZ {ι σ : Type*}
    [Fintype ι] [Fintype σ] {K : Matrix (Fin 3) ι (ZMod 2)}
    {S : Matrix σ ι (ZMod 2)} {C : QubitSpace ι →ₗ[ℂ] QubitSpace ι}
    (hC : IsSingleQubitDiagCliffordOp C) (hreal : RealizesLogicalCCZ K S (C ∘ₗ transversalT)) :
    SatisfiesCH K S ∧
      ∃ γ : ι → ZMod 4, ∀ (x : Fin 3 → ZMod 2) (y : σ → ZMod 2),
        let c := x ᵥ* K + y ᵥ* S
        ∑ j : ι, (if c j = 0 then (0 : ZMod 4) else γ j) =
          (((hammingNorm c / 2 : ℕ) : ZMod 4) - 2 * (cczCubicBit x : ZMod 4)) := by
  have hCH := satisfiesCH_of_isDiagCliffordOp_realizesLogicalCCZ
    (isSingleQubitDiagCliffordOp_isDiagCliffordOp hC) hreal
  obtain ⟨θ, a, rfl⟩ := (isSingleQubitDiagCliffordOp_iff C).mp hC
  rw [diagQubitOp_comp_transversalT, realizesLogicalCCZ_iff] at hreal
  have hpt (x : Fin 3 → ZMod 2) (y : σ → ZMod 2) : let v := x ᵥ* K + y ᵥ* S
      Complex.exp (θ * Complex.I) * omega8 ^ (2 * (∑ j : ι, a j * bitLift (v j)) +
        (hammingNorm v : ℤ)) = cczPhaseSign x := by
    simpa [mul_assoc, zpow_add₀ omega8_ne_zero] using
      (diagQubitOp_cosetLogicalKet_eq_smul_iff K S _ x _).mp (hreal x) y
  have htheta : Complex.exp (θ * Complex.I) = 1 := by simpa [cczPhaseSign_apply] using hpt 0 0
  refine ⟨hCH, fun j ↦ (-a j : ZMod 4), fun x y ↦ ?_⟩; intro c
  have hxy := hpt x y; dsimp only at hxy
  rw [htheta, one_mul, cczPhaseSign_eq_omega8_zpow, omega8_zpow_eq_zpow_iff] at hxy
  obtain ⟨k, hk⟩ := hCH.even_hammingNorm_of_mem_c₁
    (NestedCSSCode.mem_ofStacked_c₁_iff.mpr ⟨x, y, rfl⟩)
  have hsum : (∑ j : ι, (if c j = 0 then (0 : ℤ) else -a j)) = -∑ j : ι, a j * bitLift (c j) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by by_cases hcj : c j = 0 <;> simp [hcj, bitLift_def]
  have h4 := (two_mul_sub_modEq_eight_iff_zmod4 (k : ℤ)
    (∑ j : ι, if c j = 0 then (0 : ℤ) else -a j) (cczCubicBit x)).mp <| by
    rwa [hsum, show 2 * (k : ℤ) - 2 * -∑ j : ι, a j * bitLift (c j) =
      2 * (∑ j : ι, a j * bitLift (c j)) + (hammingNorm c : ℤ) by
        dsimp only [c]; rw [hk]; push_cast; ring]
  push_cast at h4; rwa [show hammingNorm c / 2 = k by dsimp only [c] at hk ⊢; omega]

/-! ### 5. Block signed-weight criterion (Proposition 3.8) -/

/-- For a binary flip vector `γ : ι → ZMod 2` with `Γ j = if γ j = 0 then 1 else -1`,
`sw_Γ(c) = |γ + c| - |γ|`. -/
theorem signedWeight_eq_hammingNorm_add_sub {ι : Type*} [Fintype ι] (γ c : ι → ZMod 2) :
    signedWeight (fun j ↦ if γ j = 0 then (1 : ℤ) else -1) c =
      (hammingNorm (γ + c) : ℤ) - (hammingNorm γ : ℤ) := by
  rw [hammingNorm_add_eq_sub_two_mul_mul γ c, signedWeight_eq_sum_bitLift,
    hammingNorm_eq_sum_bitLift γ, hammingNorm_eq_sum_bitLift c,
    hammingNorm_eq_sum_bitLift (γ * c), Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by
    by_cases hγ : γ j = 0 <;> by_cases hc : c j = 0 <;> simp [hγ, hc, bitLift_def]

/-- General fiber-partition signed-weight formula for a projection `π : ι → β`. -/
theorem signedWeight_eq_sum_fiber_hammingNorm_sub {ι β : Type*} [Fintype ι] [Fintype β]
    [DecidableEq β] (π : ι → β) (γ c : ι → ZMod 2) :
    signedWeight (fun j ↦ if γ j = 0 then (1 : ℤ) else -1) c = ∑ b : β,
      (((Finset.univ.filter fun j ↦ π j = b ∧ γ j + c j ≠ 0).card : ℤ) -
        ((Finset.univ.filter fun j ↦ π j = b ∧ γ j ≠ 0).card : ℤ)) := by
  have hpart (v : ι → ZMod 2) : (hammingNorm v : ℤ) =
      ∑ b : β, ((Finset.univ.filter fun j ↦ π j = b ∧ v j ≠ 0).card : ℤ) := by
    simp only [hammingNorm, Finset.card_filter, Nat.cast_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by by_cases hv : v j = 0 <;> simp [hv]
  rw [signedWeight_eq_hammingNorm_add_sub, hpart (γ + c), hpart γ, ← Finset.sum_sub_distrib]; rfl

/-- Sigma-fiber signed-weight formula: `sw_Γ(c) = ∑ b, (|γ_b + c_b| - |γ_b|)`. -/
theorem signedWeight_sigma_eq_sum_hammingNorm_sub {β : Type*} {α : β → Type*} [Fintype β]
    [∀ b, Fintype (α b)] (γ c : (Σ b : β, α b) → ZMod 2) :
    signedWeight (fun p ↦ if γ p = 0 then (1 : ℤ) else -1) c = ∑ b : β,
      ((hammingNorm (fun u ↦ γ ⟨b, u⟩ + c ⟨b, u⟩) : ℤ) -
        (hammingNorm (fun u ↦ γ ⟨b, u⟩) : ℤ)) := by
  rw [signedWeight_eq_hammingNorm_add_sub]; simp only [hammingNorm, Finset.card_filter]
  push_cast; rw [Fintype.sum_sigma, Fintype.sum_sigma, ← Finset.sum_sub_distrib]; rfl

/-- **Proposition 3.8** (`\label{prop:exp-blockcriterion}`, `\label{eq:exp-blockcriterion}`):
on `FGBlockCoord p q`, `sw_Γ(c) = ∑ b, (|γ_b + c_b| - |γ_b|)`. -/
theorem signedWeight_fgBlockCoord_eq_sum_hammingNorm_sub {p q : ℕ}
    (γ c : FGBlockCoord p q → ZMod 2) :
    signedWeight (fun j ↦ if γ j = 0 then (1 : ℤ) else -1) c = ∑ b : NonzeroBitVec q,
      ((hammingNorm (fun u ↦ γ (b, u) + c (b, u)) : ℤ) -
        (hammingNorm (fun u ↦ γ (b, u)) : ℤ)) := by
  rw [signedWeight_eq_hammingNorm_add_sub]; simp only [hammingNorm, Finset.card_filter]
  push_cast; rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_sub_distrib]; rfl

/-- **Proposition 3.8** (`\label{eq:exp-blockcriterion-mod16}`): block Hamming-weight equivalence
for `IsSingleQubitTransversalCCZ` on `FGBlockCoord p q`. -/
theorem isSingleQubitTransversalCCZ_fgBlockCoord_iff {p q : ℕ} {σ : Type*} [Fintype σ]
    (K : Matrix (Fin 3) (FGBlockCoord p q) (ZMod 2))
    (S : Matrix σ (FGBlockCoord p q) (ZMod 2)) (γ : FGBlockCoord p q → ZMod 2) :
    IsSingleQubitTransversalCCZ K S (fun j ↦ if γ j = 0 then 1 else -1) ↔
      ∀ (x : Fin 3 → ZMod 2) (y : σ → ZMod 2),
        (∑ b : NonzeroBitVec q, (hammingNorm (fun u ↦ γ (b, u) + (x ᵥ* K + y ᵥ* S) (b, u)) : ℤ))
          ≡ (∑ b : NonzeroBitVec q, (hammingNorm (fun u ↦ γ (b, u)) : ℤ)) +
            4 * cczCubicBit x [ZMOD 8] := by
  rw [isSingleQubitTransversalCCZ_iff]; refine forall₂_congr fun x y ↦ ?_
  rw [signedWeight_fgBlockCoord_eq_sum_hammingNorm_sub, Finset.sum_sub_distrib,
    Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩, fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩⟩

/-- **Proposition 3.8** (`\label{eq:exp-block-logical-criterion}`): assuming the
stabilizer-involving signed-overlap conditions of Proposition 3.5, the block criterion on
`FGBlockCoord p q` reduces to the eight logical inputs `x : Fin 3 → ZMod 2` at `y = 0`. -/
theorem isSingleQubitTransversalCCZ_fgBlockCoord_of_stabilizer {p q : ℕ} {σ : Type*} [Fintype σ]
    (K : Matrix (Fin 3) (FGBlockCoord p q) (ZMod 2))
    (S : Matrix σ (FGBlockCoord p q) (ZMod 2)) (γ : FGBlockCoord p q → ZMod 2)
    (hs1 : ∀ l : σ, signedWeight (fun j ↦ if γ j = 0 then 1 else -1) (S.row l) ≡ 0 [ZMOD 8])
    (hks1 : ∀ (i : Fin 3) (l : σ),
      signedWeight (fun j ↦ if γ j = 0 then 1 else -1) (K.row i * S.row l) ≡ 0 [ZMOD 4])
    (hs2 : ∀ l l' : σ, l ≠ l' →
      signedWeight (fun j ↦ if γ j = 0 then 1 else -1) (S.row l * S.row l') ≡ 0 [ZMOD 4])
    (hks2 : ∀ (i i' : Fin 3) (l : σ), i ≠ i' → signedWeight (fun j ↦ if γ j = 0 then 1 else -1)
      (K.row i * K.row i' * S.row l) ≡ 0 [ZMOD 2])
    (hks3 : ∀ (i : Fin 3) (l l' : σ), l ≠ l' → signedWeight (fun j ↦ if γ j = 0 then 1 else -1)
      (K.row i * S.row l * S.row l') ≡ 0 [ZMOD 2])
    (hs3 : ∀ l l' l'' : σ, l ≠ l' → l ≠ l'' → l' ≠ l'' →
      signedWeight (fun j ↦ if γ j = 0 then 1 else -1)
        (S.row l * S.row l' * S.row l'') ≡ 0 [ZMOD 2])
    (hlog : ∀ x : Fin 3 → ZMod 2,
      (∑ b : NonzeroBitVec q, (hammingNorm (fun u ↦ γ (b, u) + (x ᵥ* K) (b, u)) : ℤ)) ≡
        (∑ b : NonzeroBitVec q, (hammingNorm (fun u ↦ γ (b, u)) : ℤ)) +
          4 * cczCubicBit x [ZMOD 8]) :
    IsSingleQubitTransversalCCZ K S (fun j ↦ if γ j = 0 then 1 else -1) :=
  isSingleQubitTransversalCCZ_of_stabilizer_and_logical K S _ hs1 hks1 hs2 hks2 hks3 hs3
    fun x ↦ by
      rw [signedWeight_fgBlockCoord_eq_sum_hammingNorm_sub, Finset.sum_sub_distrib]
      exact ((hlog x).sub_right _).trans (by rw [add_sub_cancel_left])

/-- CH specialization of `isSingleQubitTransversalCCZ_fgBlockCoord_of_stabilizer`. -/
theorem isSingleQubitTransversalCCZ_fgBlockCoord_of_satisfiesCH_stabilizer {p q : ℕ} {σ : Type*}
    [Fintype σ] {K : Matrix (Fin 3) (FGBlockCoord p q) (ZMod 2)}
    {S : Matrix σ (FGBlockCoord p q) (ZMod 2)} (hCH : SatisfiesCH K S)
    (γ : FGBlockCoord p q → ZMod 2)
    (hs1 : ∀ l : σ, signedWeight (fun j ↦ if γ j = 0 then 1 else -1) (S.row l) ≡ 0 [ZMOD 8])
    (hks1 : ∀ (i : Fin 3) (l : σ),
      signedWeight (fun j ↦ if γ j = 0 then 1 else -1) (K.row i * S.row l) ≡ 0 [ZMOD 4])
    (hs2 : ∀ l l' : σ, l ≠ l' →
      signedWeight (fun j ↦ if γ j = 0 then 1 else -1) (S.row l * S.row l') ≡ 0 [ZMOD 4])
    (hlog : ∀ x : Fin 3 → ZMod 2,
      (∑ b : NonzeroBitVec q, (hammingNorm (fun u ↦ γ (b, u) + (x ᵥ* K) (b, u)) : ℤ)) ≡
        (∑ b : NonzeroBitVec q, (hammingNorm (fun u ↦ γ (b, u)) : ℤ)) +
          4 * cczCubicBit x [ZMOD 8]) :
    IsSingleQubitTransversalCCZ K S (fun j ↦ if γ j = 0 then 1 else -1) :=
  isSingleQubitTransversalCCZ_of_satisfiesCH_stabilizer_and_logical hCH
    (isSignVec_iff.mpr fun j ↦ by split_ifs <;> simp) hs1 hks1 hs2 fun x ↦ by
    rw [signedWeight_fgBlockCoord_eq_sum_hammingNorm_sub, Finset.sum_sub_distrib]
    exact ((hlog x).sub_right _).trans (by rw [add_sub_cancel_left])

end Papers.arxiv_2610_09341
