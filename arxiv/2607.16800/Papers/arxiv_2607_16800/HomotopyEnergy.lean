module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Athanasios Hadjidimoulas, Tirthak Patel,
   Anastasios Kyrillidis, "Identity-Paired Progressive Depth Training: When Trainability
   Persists Beyond Expressibility", arXiv:2607.16800 (v2), https://arxiv.org/abs/2607.16800.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2607_16800.TwoLayerGenerator

import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Generator Taylor Expansion, Homotopy Path, and Mean-Value Energy Perturbation Bounds

This module formalizes the first-order local Pauli decomposition and quadratic remainder bound for
$\mathbf{G}(\boldsymbol{\phi})$, the homotopy unitary and energy interpolation path, and the
exact Heisenberg mean-value operator and energy perturbation bounds from Section 4.2 and Appendices
A.2, B.2, and B.3 of Hadjidimoulas, Patel, and Kyrillidis (`arXiv:2607.16800v2`).

## Source correspondence (`IP-PDT_new.tex`)

* Section 4.2 (`1489-1518, 1604-1632`, , ,
  ): `homotopyUnitary`, `homotopyEnergy`, `abs_seEnergy_jitterExpand_sub_le`,
  `abs_seEnergy_jitterExpand_sub_le_expanded`, `norm_twoLayerUnitary_sub_one_le`,
  `abs_seEnergy_jitterExpand_sub_le_global`, `expected_abs_seEnergy_jitterExpand_sub_le_gaussian`.
* Appendix A.2 (`2774-2914`, –) and
  Appendix B.3: `conj_exp_neg_I`, `isHermitian_I_smul_commutator`,
  `heisenbergConj`, `hasDerivAt_heisenbergConj`, `norm_deriv_heisenbergConj_le`,
  `norm_exp_conj_sub_le`, `hasDerivAt_vqeStateEnergy_exp`.
* Appendix B.2 (`3262-3320`, , ):
  `localLayerGenerator`, `norm_localLayerGenerator`, `exists_twoLayerGenerator_remainder_bound`,
  `norm_twoLayerGenerator_le`.

## Formalization Notes

None.
-/

@[expose] public section
open scoped BigOperators ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator
namespace Papers.arxiv_2607_16800

local notation "Mat2" => Matrix (Fin 2) (Fin 2) ℂ
local notation "SU2" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "U2" => Matrix.unitaryGroup (Fin 2) ℂ
local notation "UGroup" n => Matrix.unitaryGroup (Fin n → Fin 2) ℂ
local notation "toECLM" => Matrix.toEuclideanCLM (𝕜 := ℂ)
local notation "esingle" => EuclideanSpace.single

/-- Elementary first-order Hermitian generator
$i \partial_{\phi_{\mathrm{idx}}}\mathbf{W}|_{\mathbf{0}}$ of coordinate `idx` in
`twoLayerUnitary`. -/
noncomputable def localLayerGenerator {n : ℕ} (D : ℕ) (θ_ref : LayerParams n)
    (idx : Fin 2 × Fin n × Fin 3) : NQuBitMatrix n :=
  Complex.I • deriv (fun t : ℝ ↦ twoLayerUnitary D θ_ref (t • esingle idx 1)) 0
lemma localLayerGenerator_def {n : ℕ} (D : ℕ) (θ_ref : LayerParams n)
    (idx : Fin 2 × Fin n × Fin 3) : localLayerGenerator D θ_ref idx =
    Complex.I • deriv (fun t : ℝ ↦ twoLayerUnitary D θ_ref (t • esingle idx 1)) 0 := rfl
private lemma seWire_ray (k : ℕ) (θ : EulerAngles) (i : Fin 3) :
    ∃ (A B P : Mat2) (s : ℝ), A ∈ U2 ∧ B ∈ U2 ∧ P ∈ ({pauliX, pauliY, pauliZ} : Set Mat2) ∧
      |s| = 1 ∧ ∀ t, seWire k (fun j ↦ θ j + if j = i then t else 0) =
        A * pauliRot P (s * t) * B := by
  have hf : ∃ A B P : Mat2, A ∈ U2 ∧ B ∈ U2 ∧ P ∈ ({pauliX, pauliY, pauliZ} : Set Mat2) ∧
      ∀ t, rotFwd (fun j ↦ θ j + if j = i then t else 0) = A * pauliRot P t * B := by
    fin_cases i
    · exact ⟨rotY (θ 0), rotZ (θ 1) * rotX (θ 2), pauliY, rotY_mem_unitaryGroup _,
        Submonoid.mul_mem _ (rotZ_mem_unitaryGroup _) (rotX_mem_unitaryGroup _), by simp,
        fun t ↦ by simp [rotFwd_def, rotY_def, pauliRot_add pauliY_mul_self, mul_assoc]⟩
    · exact ⟨rotY (θ 0) * rotZ (θ 1), rotX (θ 2), pauliZ, Submonoid.mul_mem _
        (rotY_mem_unitaryGroup _) (rotZ_mem_unitaryGroup _), rotX_mem_unitaryGroup _, by simp,
        fun t ↦ by simp [rotFwd_def, rotZ_def, pauliRot_add pauliZ_mul_self, mul_assoc]⟩
    · exact ⟨rotY (θ 0) * rotZ (θ 1) * rotX (θ 2), 1, pauliX, Submonoid.mul_mem _
        (Submonoid.mul_mem _ (rotY_mem_unitaryGroup _) (rotZ_mem_unitaryGroup _))
        (rotX_mem_unitaryGroup _), OneMemClass.one_mem _, by simp,
        fun t ↦ by simp [rotFwd_def, rotX_def, pauliRot_add pauliX_mul_self, mul_assoc]⟩
  obtain ⟨A, B, P, hA, hB, hP, h⟩ := hf
  by_cases hk : k % 2 = 1
  · refine ⟨B.conjTranspose, A.conjTranspose, P, -1, conjTranspose_mem_unitaryGroup hB,
      conjTranspose_mem_unitaryGroup hA, hP, by norm_num, fun t ↦ ?_⟩
    rw [seWire_def, ite_eq_left hk, rotInv_eq_conjTranspose_rotFwd, h t, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, pauliRot_conjTranspose (pauli_props hP).1]
    simp [mul_assoc]
  · refine ⟨A, B, P, 1, hA, hB, hP, by norm_num, fun t ↦ ?_⟩
    rw [seWire_def, ite_eq_right hk]; simpa using h t
private lemma exists_localGen_form {n : ℕ} (D : ℕ) (θ_ref : LayerParams n)
    (idx : Fin 2 × Fin n × Fin 3) :
    ∃ G₀ : Mat2, G₀.IsHermitian ∧ ‖G₀‖ = 1 / 2 ∧
      HasDerivAt (fun t : ℝ ↦ twoLayerWire D (θ_ref idx.2.1)
          ((unflattenTwoLayer (t • esingle idx 1)).1 idx.2.1)
          ((unflattenTwoLayer (t • esingle idx 1)).2 idx.2.1)) (-Complex.I • G₀) 0 ∧
      localLayerGenerator D θ_ref idx = embedSingleQubit idx.2.1 G₀ := by
  rcases idx with ⟨b, q, i⟩; let e : TwoLayerFlatParams n := esingle (b, q, i) 1
  obtain ⟨L, R, P, s, hL, hR, hP, hs, hwr⟩ : ∃ (L R P : Mat2) (s : ℝ), L ∈ U2 ∧ R ∈ U2 ∧
      P ∈ ({pauliX, pauliY, pauliZ} : Set Mat2) ∧ |s| = 1 ∧
      ∀ t : ℝ, twoLayerWire D (θ_ref q) ((unflattenTwoLayer (t • e)).1 q)
        ((unflattenTwoLayer (t • e)).2 q) = L * pauliRot P (s * t) * R := by
    fin_cases b
    · obtain ⟨A, B, P, s, hA, hB, hP, hs, hf⟩ := seWire_ray D (θ_ref q) i
      refine ⟨seWire (D + 1) (θ_ref q) * A, B, P, s, Submonoid.mul_mem _ (seWire_mem_su2 _ _).1 hA,
        hB, hP, hs, fun t ↦ ?_⟩
      rw [twoLayerWire_eq_seWire, show θ_ref q + (unflattenTwoLayer (t • e)).1 q =
        fun j ↦ θ_ref q j + if j = i then t else 0 by ext j; simp [e, PiLp.single_apply],
        show θ_ref q + (unflattenTwoLayer (t • e)).2 q = θ_ref q by ext j; simp [e], hf t]
      simp only [Matrix.mul_assoc]
    · obtain ⟨A, B, P, s, hA, hB, hP, hs, hf⟩ := seWire_ray (D + 1) (θ_ref q) i
      refine ⟨A, B * seWire D (θ_ref q), P, s, hA, Submonoid.mul_mem _ hB (seWire_mem_su2 _ _).1,
        hP, hs, fun t ↦ ?_⟩
      rw [twoLayerWire_eq_seWire, show θ_ref q + (unflattenTwoLayer (t • e)).1 q = θ_ref q by
        ext j; simp [e], show θ_ref q + (unflattenTwoLayer (t • e)).2 q =
        fun j ↦ θ_ref q j + if j = i then t else 0 by ext j; simp [e, PiLp.single_apply], hf t]
      simp only [Matrix.mul_assoc]
  have hR_eq : R = L.conjTranspose := by
    have h0 : 1 = L * R := by simpa using hwr 0
    have hL' : L.conjTranspose * L = 1 := Matrix.mem_unitaryGroup_iff'.mp hL
    calc R = L.conjTranspose * L * R := by rw [hL', one_mul]
      _ = L.conjTranspose := by rw [mul_assoc, ← h0, mul_one]
  subst hR_eq; let G₀ : Mat2 := (s / 2 : ℝ) • (L * P * L.conjTranspose)
  have hG₀_H : G₀.IsHermitian := by
    change G₀.conjTranspose = G₀; dsimp [G₀]
    rw [← Complex.coe_smul, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (pauli_props hP).1.eq, Matrix.mul_assoc]
  have hG₀_n : ‖G₀‖ = 1 / 2 := by
    dsimp [G₀]; rw [norm_smul, Real.norm_eq_abs, abs_div, hs, abs_of_nonneg (by positivity),
      norm_unitary_conj hL, (pauli_props hP).2.2, mul_one]
  have hrot : HasDerivAt (fun t : ℝ ↦ twoLayerWire D (θ_ref q) ((unflattenTwoLayer (t • e)).1 q)
      ((unflattenTwoLayer (t • e)).2 q)) (-Complex.I • G₀) 0 := by
    rw [funext hwr]; refine (((hasDerivAt_const (0 : ℝ) L).mul (hasDerivAt_pauliRot_scale P s)).mul
      (hasDerivAt_const (0 : ℝ) L.conjTranspose)).congr_deriv ?_
    ext r c; simp [G₀, Complex.real_smul]; ring
  have hW : ∀ t : ℝ, twoLayerUnitary D θ_ref (t • e) = embedSingleQubit q
      (twoLayerWire D (θ_ref q) ((unflattenTwoLayer (t • e)).1 q)
        ((unflattenTwoLayer (t • e)).2 q)) := fun t ↦ by
    rw [twoLayerUnitary_eq_tensorProdMat, embedSingleQubit_def]; congr 1; funext q'
    by_cases hq : q' = q
    · subst hq; simp
    · rw [Function.update_of_ne hq,
        show (unflattenTwoLayer (t • e)).1 q' = 0 by ext j; simp [e, hq],
        show (unflattenTwoLayer (t • e)).2 q' = 0 by ext j; simp [e, hq], twoLayerWire_zero]
  have hd := ((embedCLM q).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hrot).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hW)
  refine ⟨G₀, hG₀_H, hG₀_n, hrot, ?_⟩
  rw [localLayerGenerator_def, hd.deriv]
  change Complex.I • embedSingleQubit q (-Complex.I • G₀) = _
  rw [embedSingleQubit_smul, smul_smul]; simp
theorem isHermitian_localLayerGenerator {n : ℕ} (D : ℕ) (θ_ref : LayerParams n)
    (idx : Fin 2 × Fin n × Fin 3) : (localLayerGenerator D θ_ref idx).IsHermitian := by
  obtain ⟨G₀, hH, _, _, hf⟩ := exists_localGen_form D θ_ref idx; rw [hf]
  exact embedSingleQubit_isHermitian _ hH
theorem norm_localLayerGenerator {n : ℕ} (D : ℕ) (θ_ref : LayerParams n)
    (idx : Fin 2 × Fin n × Fin 3) : ‖localLayerGenerator D θ_ref idx‖ = 1 / 2 := by
  obtain ⟨G₀, _, hn, _, hf⟩ := exists_localGen_form D θ_ref idx; rw [hf, norm_embedSingleQubit, hn]
private noncomputable def conjCLM {ι : Type*} [Fintype ι] :
    Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun _ _ ↦ by
        simp only [RingHom.id_apply, ← Complex.coe_smul, Matrix.conjTranspose_smul,
          Complex.star_def, Complex.conj_ofReal] }
private lemma eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι] (v : EuclideanSpace ℝ ι) :
    v = ∑ idx : ι, v.ofLp idx • esingle idx 1 := by
  simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
    ((EuclideanSpace.basisFun ι ℝ).sum_repr v).symm
theorem exists_twoLayerGenerator_remainder_bound {n : ℕ} (D : ℕ) (θ_ref : LayerParams n) :
    ∃ C_R : ℝ, 0 < C_R ∧ ∀ φ : TwoLayerFlatParams n, ‖φ‖ ≤ 1 →
      ‖twoLayerGenerator D θ_ref φ - ∑ idx, φ.ofLp idx • localLayerGenerator D θ_ref idx‖ ≤
        C_R * ‖φ‖ ^ 2 := by
  let S : TwoLayerFlatParams n → NQuBitMatrix n := fun φ ↦ ∑ q, embedSingleQubit q
    (su2SkewPart (twoLayerWire D (θ_ref q) ((unflattenTwoLayer φ).1 q) ((unflattenTwoLayer φ).2 q)))
  have hSm : ContDiff ℝ (⊤ : WithTop ℕ∞) S := by
    refine ContDiff.sum fun q _ ↦ (embedCLM q).contDiff.comp ?_
    have hw : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun φ : TwoLayerFlatParams n ↦
        twoLayerWire D (θ_ref q) ((unflattenTwoLayer φ).1 q) ((unflattenTwoLayer φ).2 q)) := by
      simp_rw [twoLayerWire_eq_seWire]
      exact (contDiff_seWire (D + 1) (f := fun φ ↦ θ_ref q + (unflattenTwoLayer φ).2 q) fun i ↦
        contDiff_const.add
          (EuclideanSpace.proj (1, q, i) : TwoLayerFlatParams n →L[ℝ] ℝ).contDiff).mul
        (contDiff_seWire D (f := fun φ ↦ θ_ref q + (unflattenTwoLayer φ).1 q) fun i ↦
          contDiff_const.add
            (EuclideanSpace.proj (0, q, i) : TwoLayerFlatParams n →L[ℝ] ℝ).contDiff)
    exact (contDiff_const (c := Complex.I / 2)).smul
      (hw.sub ((conjCLM (ι := Fin 2)).contDiff.comp hw))
  have hdS : Differentiable ℝ S := (hSm.of_le le_top).differentiable one_ne_zero
  have hS_lin : ∀ φ, fderiv ℝ S 0 φ = ∑ idx, φ.ofLp idx • localLayerGenerator D θ_ref idx :=
    fun φ ↦ by
      conv_lhs => rw [eq_sum_single φ]
      rw [map_sum]; refine Finset.sum_congr rfl fun ⟨b, q, i₀⟩ _ ↦ ?_; rw [map_smul]; congr 1
      let idx : Fin 2 × Fin n × Fin 3 := (b, q, i₀); let e : TwoLayerFlatParams n := esingle idx 1
      obtain ⟨G₀, hH, _, hrot, hform⟩ := exists_localGen_form D θ_ref idx
      have hSr : ∀ t : ℝ, S (t • e) = embedSingleQubit q (su2SkewPart (twoLayerWire D (θ_ref q)
          ((unflattenTwoLayer (t • e)).1 q) ((unflattenTwoLayer (t • e)).2 q))) := fun t ↦ by
        dsimp [S]
        refine Finset.sum_eq_single q (fun q' _ hne ↦ ?_) fun h ↦ absurd (Finset.mem_univ _) h
        rw [show (unflattenTwoLayer (t • e)).1 q' = 0 by ext j; simp [e, idx, hne],
          show (unflattenTwoLayer (t • e)).2 q' = 0 by ext j; simp [e, idx, hne], twoLayerWire_zero,
          su2SkewPart_one, embedSingleQubit_zero]
      have hSd : HasDerivAt (fun t : ℝ ↦ S (t • e)) (localLayerGenerator D θ_ref idx) 0 := by
        simp_rw [hSr, su2SkewPart_def]
        refine ((embedCLM q).hasFDerivAt.comp_hasDerivAt 0
          ((hrot.sub (conjCLM.hasFDerivAt.comp_hasDerivAt 0 hrot)).const_smul
            (Complex.I / 2))).congr_deriv ?_
        rw [hform]; change embedSingleQubit q ((Complex.I / 2) • (-Complex.I • G₀ -
          (-Complex.I • G₀).conjTranspose)) = _; congr 1
        rw [Matrix.conjTranspose_smul, hH.eq]; ext r c
        simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, star_neg, Complex.star_def,
          Complex.conj_I]; linear_combination -(G₀ r c) * Complex.I_sq
      exact ((hdS 0).hasFDerivAt.comp_hasDerivAt_of_eq 0
        (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const e) (by simp)).unique hSd
  have h1S : ContDiff ℝ (1 : WithTop ℕ∞) (fderiv ℝ S) :=
    (hSm.of_le le_top : ContDiff ℝ 2 S).fderiv_right (by norm_num)
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_closedBall (0 : TwoLayerFlatParams n) 1).exists_bound_of_continuousOn
      (h1S.continuous_fderiv one_ne_zero).continuousOn
  let M : ℝ := max M₀ 0
  have hlog : ∀ {u : ℝ}, 0 ≤ u → u ≤ 1 → |su2LogScale u - 1| ≤ 3 * (1 - u ^ 2) :=
    fun {u} hu₀ hu₁ ↦ by
      have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith
      rw [su2LogScale_def]; split_ifs with hr
      · simp [h1u]
      · set t := Real.arccos u; have ht₀ := Real.arccos_nonneg u
        have hsin : √(1 - u ^ 2) = Real.sin t := (Real.sin_arccos u).symm; rw [hsin] at hr ⊢
        have hsp : 0 < Real.sin t := lt_of_le_of_ne
          (Real.sin_nonneg_of_nonneg_of_le_pi ht₀ (by linarith [Real.arccos_le_pi_div_two.mpr hu₀,
            Real.pi_pos])) (Ne.symm hr)
        have hj : t ≤ 2 * Real.sin t := by
          have hpi : 1 / 2 ≤ 2 / Real.pi := by
            rw [div_le_div_iff₀ (by positivity) Real.pi_pos]; linarith [Real.pi_lt_four]
          linarith [Real.mul_le_sin ht₀ (Real.arccos_le_pi_div_two.mpr hu₀),
            mul_le_mul_of_nonneg_right hpi ht₀]
        rw [abs_of_nonneg (sub_nonneg.mpr ((one_le_div hsp).mpr (Real.sin_le ht₀))),
          sub_le_iff_le_add', div_le_iff₀ hsp]
        have hs2 : Real.sin t ^ 2 = 1 - u ^ 2 := by rw [← hsin, Real.sq_sqrt h1u]
        nlinarith [Real.sin_ge_sub_cube ht₀, pow_le_pow_left₀ ht₀ hj 3]
  refine ⟨(6 * n : ℝ) + M + 1, by positivity, fun φ hφ ↦ ?_⟩
  have hSr : ‖S φ - ∑ idx, φ.ofLp idx • localLayerGenerator D θ_ref idx‖ ≤ M * ‖φ‖ ^ 2 := by
    rw [← hS_lin φ]; have h0m : (0 : TwoLayerFlatParams n) ∈ Metric.closedBall 0 ‖φ‖ :=
      Metric.mem_closedBall_self (norm_nonneg φ)
    have hDS : ∀ z ∈ Metric.closedBall (0 : TwoLayerFlatParams n) ‖φ‖,
        ‖fderiv ℝ S z - fderiv ℝ S 0‖ ≤ M * ‖φ‖ := fun z hz ↦ by
      have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (C := M)
        (fun w _ ↦ h1S.differentiable one_ne_zero w)
        (fun w hw ↦ (hM₀ w (Metric.closedBall_subset_closedBall hφ hw)).trans (le_max_left M₀ 0))
        (convex_closedBall 0 ‖φ‖) h0m hz
      rw [sub_zero] at h; exact h.trans (mul_le_mul_of_nonneg_left
        (by simpa [Metric.mem_closedBall] using hz) (le_max_right _ _))
    simpa [S, sq, mul_assoc] using Convex.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
      (fun z _ ↦ hdS z) hDS (convex_closedBall 0 ‖φ‖) h0m (by simp [Metric.mem_closedBall])
  have hGS : ‖twoLayerGenerator D θ_ref φ - S φ‖ ≤ (6 * n : ℝ) * ‖φ‖ ^ 2 := by
    have hq : ∀ q : Fin n,
        ‖embedSingleQubit q (su2Generator (twoLayerWire D (θ_ref q) ((unflattenTwoLayer φ).1 q)
          ((unflattenTwoLayer φ).2 q))) - embedSingleQubit q (su2SkewPart (twoLayerWire D (θ_ref q)
          ((unflattenTwoLayer φ).1 q) ((unflattenTwoLayer φ).2 q)))‖ ≤ 6 * ‖φ‖ ^ 2 := fun q ↦ by
      set w := twoLayerWire D (θ_ref q) ((unflattenTwoLayer φ).1 q) ((unflattenTwoLayer φ).2 q)
      have hw := twoLayerWire_mem_specialUnitaryGroup D (θ_ref q) ((unflattenTwoLayer φ).1 q)
        ((unflattenTwoLayer φ).2 q)
      have hw1 : ‖w - 1‖ ≤ Real.sqrt 6 / 2 * ‖φ‖ := by
        have h2 := qubitPerturbL1_le_sqrt_six_mul_norm φ q; rw [qubitPerturbL1_def] at h2
        linarith [norm_twoLayerWire_sub_one_le D (θ_ref q) ((unflattenTwoLayer φ).1 q)
          ((unflattenTwoLayer φ).2 q)]
      have h1u : 2 * (1 - (w 0 0).re) ≤ (3 / 2 : ℝ) * ‖φ‖ ^ 2 := by
        have h := pow_le_pow_left₀ (norm_nonneg _) hw1 2
        rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)] at h
        linarith [norm_su2_sub_one_sq hw]
      have hu₀ : 0 ≤ (w 0 0).re := by nlinarith [pow_le_one₀ (n := 2) (norm_nonneg φ) hφ]
      have hu₁ : (w 0 0).re ≤ 1 := by nlinarith [re_sq_le_one hw]
      have hsk : ‖su2SkewPart w‖ ≤ 1 := by
        rw [norm_su2SkewPart hw]; exact Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (w 0 0).re])
      rw [← embedSingleQubit_sub, norm_embedSingleQubit, su2Generator_def,
        (by ext i j; simp; ring : (su2LogScale (w 0 0).re : ℂ) • su2SkewPart w - su2SkewPart w =
          ((su2LogScale (w 0 0).re - 1 : ℝ) : ℂ) • su2SkewPart w),
        norm_smul, Complex.norm_real, Real.norm_eq_abs]
      calc |su2LogScale (w 0 0).re - 1| * ‖su2SkewPart w‖ ≤ (3 * (1 - (w 0 0).re ^ 2)) * 1 :=
            mul_le_mul (hlog hu₀ hu₁) hsk (norm_nonneg _) (by nlinarith [re_sq_le_one hw])
        _ ≤ 6 * ‖φ‖ ^ 2 := by nlinarith
    dsimp [S]; rw [twoLayerGenerator_def, ← Finset.sum_sub_distrib]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun q _ ↦ hq q).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring))
  calc ‖twoLayerGenerator D θ_ref φ - ∑ idx, φ.ofLp idx • localLayerGenerator D θ_ref idx‖
      = ‖(twoLayerGenerator D θ_ref φ - S φ) +
          (S φ - ∑ idx, φ.ofLp idx • localLayerGenerator D θ_ref idx)‖ := by abel_nf
    _ ≤ ((6 * n : ℝ) + M + 1) * ‖φ‖ ^ 2 :=
        (norm_add_le _ _).trans (by nlinarith [sq_nonneg ‖φ‖])
theorem norm_twoLayerGenerator_le {n : ℕ} (D : ℕ) (θ_ref : LayerParams n)
    {φ : TwoLayerFlatParams n} {C_R : ℝ}
    (hrem : ‖twoLayerGenerator D θ_ref φ - ∑ idx, φ.ofLp idx • localLayerGenerator D θ_ref idx‖ ≤
      C_R * ‖φ‖ ^ 2) :
    ‖twoLayerGenerator D θ_ref φ‖ ≤ (1 / 2 : ℝ) * (∑ idx, |φ.ofLp idx|) + C_R * ‖φ‖ ^ 2 := by
  have hl : ‖∑ idx, φ.ofLp idx • localLayerGenerator D θ_ref idx‖ ≤
      (1 / 2 : ℝ) * ∑ idx, |φ.ofLp idx| := (norm_sum_le _ _).trans <| by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun idx _ ↦ by
      rw [norm_smul, Real.norm_eq_abs, norm_localLayerGenerator, mul_comm]
  rw [show twoLayerGenerator D θ_ref φ = (∑ idx, φ.ofLp idx • localLayerGenerator D θ_ref idx) +
    (twoLayerGenerator D θ_ref φ - ∑ idx, φ.ofLp idx • localLayerGenerator D θ_ref idx) by abel]
  exact (norm_add_le _ _).trans (add_le_add hl hrem)

/-! ### 3. Homotopy Unitary, Homotopy Energy, and Mean-Value Perturbation Bounds -/
/-- One-parameter homotopy unitary $\exp(-i\lambda \mathbf{G})\mathbf{U}_{\mathrm{base}}$
interpolating between $\mathbf{U}_{\mathrm{base}}$ ($\lambda = 0$) and
$\exp(-i\mathbf{G})\mathbf{U}_{\mathrm{base}}$ ($\lambda = 1$). -/
noncomputable def homotopyUnitary {n : ℕ} (G U_base : NQuBitMatrix n) (lam : ℝ) : NQuBitMatrix n :=
  NormedSpace.exp (-(Complex.I * (lam : ℂ)) • G) * U_base
lemma homotopyUnitary_def {n : ℕ} (G U_base : NQuBitMatrix n) (lam : ℝ) :
    homotopyUnitary G U_base lam = NormedSpace.exp (-(Complex.I * (lam : ℂ)) • G) * U_base := rfl
@[simp] theorem homotopyUnitary_zero {n : ℕ} (G U_base : NQuBitMatrix n) :
    homotopyUnitary G U_base 0 = U_base := by simp [homotopyUnitary, NormedSpace.exp_zero]
theorem homotopyUnitary_one {n : ℕ} (G U_base : NQuBitMatrix n) :
    homotopyUnitary G U_base 1 = NormedSpace.exp (-Complex.I • G) * U_base := by
  simp [homotopyUnitary]
lemma conj_exp_neg_I {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℂ}
    (hG : G.IsHermitian) (t : ℝ) :
    (NormedSpace.exp (-(Complex.I * (t : ℂ)) • G)).conjTranspose =
      NormedSpace.exp ((Complex.I * (t : ℂ)) • G) := by
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hG.eq]; congr 1; ext i j; simp
private lemma exp_I_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℂ}
    (hG : G.IsHermitian) (t : ℝ) :
    NormedSpace.exp ((Complex.I * (t : ℂ)) • G) ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change _ * Matrix.conjTranspose (NormedSpace.exp _) = 1
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hG.eq,
    (by ext i j; simp : star (Complex.I * (t : ℂ)) • G = -((Complex.I * (t : ℂ)) • G)),
    Matrix.exp_mul_exp_neg]
/-- VQE energy $F(\lambda) = E(\exp(-i\lambda \mathbf{G})\mathbf{U}_{\mathrm{base}})$ along the
homotopy unitary path. -/
noncomputable def homotopyEnergy {n : ℕ} (H G U_base : NQuBitMatrix n) (lam : ℝ) : ℝ :=
  vqeEnergy H (homotopyUnitary G U_base lam)
lemma homotopyEnergy_def {n : ℕ} (H G U_base : NQuBitMatrix n) (lam : ℝ) :
    homotopyEnergy H G U_base lam = vqeEnergy H (homotopyUnitary G U_base lam) := rfl
@[simp] theorem homotopyEnergy_zero {n : ℕ} (H G U_base : NQuBitMatrix n) :
    homotopyEnergy H G U_base 0 = vqeEnergy H U_base := by simp [homotopyEnergy]
theorem homotopyEnergy_seCircuit_zero {n : ℕ} (H G U_ent : NQuBitMatrix n) (D : ℕ)
    (θ : Fin D → LayerParams n) :
    homotopyEnergy H G (seCircuit U_ent D θ) 0 = seEnergy H U_ent D θ := by
  rw [homotopyEnergy_zero, seEnergy_def]
theorem homotopyEnergy_seCircuit_one {n : ℕ} (H U_ent : NQuBitMatrix n) {D : ℕ} (hD : 1 ≤ D)
    (θ_ref : LayerParams n) {φ : TwoLayerFlatParams n} (hφ : ∀ q, qubitPerturbL1 φ q < Real.pi)
    (θ : Fin D → LayerParams n) :
    homotopyEnergy H (twoLayerGenerator D θ_ref φ) (seCircuit U_ent D θ) 1 =
      seEnergy H U_ent (D + 2)
        (jitterExpand θ_ref (unflattenTwoLayer φ).1 (unflattenTwoLayer φ).2 θ) := by
  rw [homotopyEnergy_def, homotopyUnitary_one, exp_neg_I_smul_twoLayerGenerator D θ_ref hφ,
    seEnergy_def, seCircuit_jitterExpand U_ent hD, flattenTwoLayer_unflattenTwoLayer]
theorem isHermitian_I_smul_commutator {ι : Type*} [Fintype ι] {G H : Matrix ι ι ℂ}
    (hG : G.IsHermitian) (hH : H.IsHermitian) : (Complex.I • (G * H - H * G)).IsHermitian := by
  change (Complex.I • (G * H - H * G)).conjTranspose = _
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, hG.eq, hH.eq]; ext i j; simp; ring
/-- Heisenberg-picture conjugated operator curve
$t \mapsto \exp(it\mathbf{G})\mathbf{H}\exp(-it\mathbf{G})$. -/
noncomputable def heisenbergConj {n : ℕ} (G H : NQuBitMatrix n) (t : ℝ) : NQuBitMatrix n :=
  NormedSpace.exp ((Complex.I * (t : ℂ)) • G) * H * NormedSpace.exp (-(Complex.I * (t : ℂ)) • G)
lemma heisenbergConj_def {n : ℕ} (G H : NQuBitMatrix n) (t : ℝ) : heisenbergConj G H t =
    NormedSpace.exp ((Complex.I * (t : ℂ)) • G) * H *
      NormedSpace.exp (-(Complex.I * (t : ℂ)) • G) := rfl
@[simp] lemma heisenbergConj_zero {n : ℕ} (G H : NQuBitMatrix n) : heisenbergConj G H 0 = H := by
  simp [heisenbergConj, NormedSpace.exp_zero]
lemma heisenbergConj_one {n : ℕ} (G H : NQuBitMatrix n) :
    heisenbergConj G H 1 = NormedSpace.exp (Complex.I • G) * H * NormedSpace.exp (-Complex.I • G) :=
  by simp [heisenbergConj]
theorem hasDerivAt_heisenbergConj {n : ℕ} (G H : NQuBitMatrix n) (t : ℝ) :
    HasDerivAt (heisenbergConj G H)
      (Complex.I • (NormedSpace.exp ((Complex.I * (t : ℂ)) • G) * (G * H - H * G) *
        NormedSpace.exp (-(Complex.I * (t : ℂ)) • G))) t := by
  let A : NQuBitMatrix n := Complex.I • G
  have hp : ∀ u : ℝ, (Complex.I * (u : ℂ)) • G = u • A := fun u ↦ by
    ext i j; simp [A, Complex.real_smul]; ring
  have hm : ∀ u : ℝ, -(Complex.I * (u : ℂ)) • G = u • (-A) := fun u ↦ by
    ext i j; simp [A, Complex.real_smul]; ring
  have h2 := (hasDerivAt_exp_smul_const (-A) t).congr_deriv
    (Commute.exp_left (Commute.smul_left (Commute.refl (-A)) t)).eq
  rw [show heisenbergConj G H = fun u : ℝ ↦ NormedSpace.exp (u • A) * H * NormedSpace.exp (u • (-A))
    from funext fun u ↦ by rw [heisenbergConj_def, hp, hm], hp, hm]
  refine (((hasDerivAt_exp_smul_const A t).mul (hasDerivAt_const t H)).mul h2).congr_deriv ?_
  dsimp [A]; simp only [Matrix.mul_zero, add_zero, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub, Matrix.mul_assoc]; abel
theorem norm_deriv_heisenbergConj_le {n : ℕ} {G : NQuBitMatrix n} (hG : G.IsHermitian)
    (H : NQuBitMatrix n) (t : ℝ) :
    ‖deriv (heisenbergConj G H) t‖ = ‖G * H - H * G‖ ∧
      ‖deriv (heisenbergConj G H) t‖ ≤ 2 * ‖G‖ * ‖H‖ := by
  rw [(hasDerivAt_heisenbergConj G H t).deriv, norm_smul, Complex.norm_I, one_mul,
    show NormedSpace.exp (-(Complex.I * (t : ℂ)) • G) =
      (NormedSpace.exp ((Complex.I * (t : ℂ)) • G)).conjTranspose by
      rw [← conj_exp_neg_I hG, Matrix.conjTranspose_conjTranspose],
    norm_unitary_conj (exp_I_unitary hG t)]
  exact ⟨rfl, (norm_sub_le _ _).trans (by linarith [norm_mul_le G H, norm_mul_le H G])⟩
theorem norm_exp_conj_sub_le {n : ℕ} {G : NQuBitMatrix n} (hG : G.IsHermitian)
    (H : NQuBitMatrix n) :
    ‖NormedSpace.exp (Complex.I • G) * H * NormedSpace.exp (-Complex.I • G) - H‖ ≤
      2 * ‖G‖ * ‖H‖ := by
  simpa [heisenbergConj_one, heisenbergConj_zero] using Convex.norm_image_sub_le_of_norm_deriv_le
    (𝕜 := ℝ) (s := Set.univ) (f := heisenbergConj G H)
    (fun t _ ↦ (hasDerivAt_heisenbergConj G H t).differentiableAt)
    (fun t _ ↦ (norm_deriv_heisenbergConj_le hG H t).2) convex_univ
    (Set.mem_univ 0) (Set.mem_univ 1)
theorem abs_homotopyEnergy_one_sub_le {n : ℕ} (H : NQuBitMatrix n) {G U_base : NQuBitMatrix n}
    (hG : G.IsHermitian) (hU : U_base ∈ UGroup n) :
    |homotopyEnergy H G U_base 1 - vqeEnergy H U_base| ≤ 2 * ‖H‖ * ‖G‖ := by
  rw [homotopyEnergy_def, homotopyUnitary_one, vqeEnergy_def, vqeEnergy_def, applyMat_mul,
    vqeStateEnergy_applyMat]
  have hc : (NormedSpace.exp (-Complex.I • G)).conjTranspose = NormedSpace.exp (Complex.I • G) := by
    simpa using conj_exp_neg_I hG 1
  rw [show vqeStateEnergy ((NormedSpace.exp (-Complex.I • G)).conjTranspose * H *
        NormedSpace.exp (-Complex.I • G)) (applyMat U_base (ketZero n)) -
      vqeStateEnergy H (applyMat U_base (ketZero n)) = vqeStateEnergy
      (NormedSpace.exp (Complex.I • G) * H * NormedSpace.exp (-Complex.I • G) - H)
      (applyMat U_base (ketZero n)) by
    rw [hc, vqeStateEnergy_def, vqeStateEnergy_def, vqeStateEnergy_def, map_sub,
      QuantumInformation.expectationValue_sub]]
  exact (abs_vqeStateEnergy_le_norm _ (isNormalizedState_applyMat_of_mem_unitaryGroup hU
    (isNormalizedState_ketZero n))).trans ((norm_exp_conj_sub_le hG H).trans_eq (by ring))
theorem abs_seEnergy_jitterExpand_sub_le {n : ℕ} (H : NQuBitMatrix n) {U_ent : NQuBitMatrix n}
    (hU : U_ent ∈ UGroup n) {D : ℕ} (hD : 1 ≤ D) (θ_ref : LayerParams n) {φ : TwoLayerFlatParams n}
    (hφ : ∀ q, qubitPerturbL1 φ q < Real.pi) (θ : Fin D → LayerParams n) :
    |seEnergy H U_ent (D + 2) (jitterExpand θ_ref (unflattenTwoLayer φ).1 (unflattenTwoLayer φ).2 θ)
      - seEnergy H U_ent D θ| ≤ 2 * ‖H‖ * ‖twoLayerGenerator D θ_ref φ‖ := by
  rw [← homotopyEnergy_seCircuit_one H U_ent hD θ_ref hφ θ, seEnergy_def]
  exact abs_homotopyEnergy_one_sub_le H (isHermitian_twoLayerGenerator D θ_ref φ)
    (seCircuit_mem_unitaryGroup hU D θ)
theorem abs_seEnergy_jitterExpand_sub_le_expanded {n : ℕ} (H : NQuBitMatrix n)
    {U_ent : NQuBitMatrix n} (hU : U_ent ∈ UGroup n) {D : ℕ} (hD : 1 ≤ D) (θ_ref : LayerParams n)
    {φ : TwoLayerFlatParams n} (hφ : ∀ q, qubitPerturbL1 φ q < Real.pi) {C_R : ℝ}
    (hrem : ‖twoLayerGenerator D θ_ref φ - ∑ idx, φ.ofLp idx • localLayerGenerator D θ_ref idx‖ ≤
      C_R * ‖φ‖ ^ 2) (θ : Fin D → LayerParams n) :
    |seEnergy H U_ent (D + 2) (jitterExpand θ_ref (unflattenTwoLayer φ).1 (unflattenTwoLayer φ).2 θ)
      - seEnergy H U_ent D θ| ≤ 2 * ‖H‖ * ((1 / 2 : ℝ) * (∑ idx, |φ.ofLp idx|) + C_R * ‖φ‖ ^ 2) :=
  (abs_seEnergy_jitterExpand_sub_le H hU hD θ_ref hφ θ).trans
    (mul_le_mul_of_nonneg_left (norm_twoLayerGenerator_le D θ_ref hrem)
      (mul_nonneg (by positivity) (norm_nonneg H)))
theorem hasDerivAt_vqeStateEnergy_exp {n : ℕ} {G : NQuBitMatrix n} (hG : G.IsHermitian)
    (H : NQuBitMatrix n) (ψ : NQuBitState n) :
    HasDerivAt (fun lam : ℝ ↦ vqeStateEnergy H
        (applyMat (NormedSpace.exp (-(Complex.I * (lam : ℂ)) • G)) ψ))
      (vqeStateEnergy (Complex.I • (G * H - H * G)) ψ) 0 := by
  let L : NQuBitMatrix n →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := (vqeStateEnergy · ψ)
      map_add' := fun M N ↦ by
        rw [vqeStateEnergy_def, vqeStateEnergy_def, vqeStateEnergy_def, map_add,
          QuantumInformation.expectationValue_add]
      map_smul' := fun r M ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, vqeStateEnergy_def, ← Complex.coe_smul,
          map_smul, QuantumInformation.expectationValue_real_smul] }
  rw [show (fun lam : ℝ ↦ vqeStateEnergy H
        (applyMat (NormedSpace.exp (-(Complex.I * (lam : ℂ)) • G)) ψ)) =
      fun lam ↦ L (heisenbergConj G H lam) from funext fun lam ↦ by
    change vqeStateEnergy H _ = vqeStateEnergy (heisenbergConj G H lam) ψ
    rw [vqeStateEnergy_applyMat, conj_exp_neg_I hG lam, ← heisenbergConj_def]]
  refine (L.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_heisenbergConj G H 0)).congr_deriv ?_
  change vqeStateEnergy _ ψ = _; simp [NormedSpace.exp_zero]

/-! ### 4. Global Energy Perturbation Bound and Gaussian Jitter Expectation -/

/-- Global spectral-norm bound on `twoLayerUnitary D θ_ref φ - 1` for arbitrary
$\boldsymbol{\phi} \in \mathbb{R}^{6n}$ without any smallness restriction. -/
theorem norm_twoLayerUnitary_sub_one_le {n : ℕ} (D : ℕ) (θ_ref : LayerParams n)
    (φ : TwoLayerFlatParams n) :
    ‖twoLayerUnitary D θ_ref φ - 1‖ ≤ (1 / 2 : ℝ) * ∑ idx, |φ.ofLp idx| := by
  let w : Fin n → Mat2 := fun q ↦
    twoLayerWire D (θ_ref q) ((unflattenTwoLayer φ).1 q) ((unflattenTwoLayer φ).2 q)
  have hwU : ∀ q, w q ∈ U2 := fun q ↦ (twoLayerWire_mem_specialUnitaryGroup _ _ _ _).1
  have hprod : ∀ s : Finset (Fin n),
      ‖tensorProdMat (fun q ↦ if q ∈ s then w q else 1) - 1‖ ≤ ∑ q ∈ s, ‖w q - 1‖ := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp [tensorProdMat_one]
    | cons q t hqt ih =>
      have hfac : tensorProdMat (fun r ↦ if r ∈ Finset.cons q t hqt then w r else 1) =
          embedSingleQubit q (w q) * tensorProdMat (fun r ↦ if r ∈ t then w r else 1) := by
        rw [embedSingleQubit_def, tensorProdMat_mul]; congr 1; funext r
        by_cases hr : r = q
        · subst hr; simp [hqt]
        · simp [hr]
      have hU_t : tensorProdMat (fun r ↦ if r ∈ t then w r else 1) ∈ UGroup n :=
        tensorProdMat_mem_unitaryGroup fun r ↦ by
          by_cases hr : r ∈ t
          · simp [hr, hwU r]
          · simp [hr, OneMemClass.one_mem]
      rw [hfac, Finset.sum_cons]
      have hsplit : embedSingleQubit q (w q) * tensorProdMat (fun r ↦ if r ∈ t then w r else 1) - 1
          = (embedSingleQubit q (w q) - 1) * tensorProdMat (fun r ↦ if r ∈ t then w r else 1) +
            (tensorProdMat (fun r ↦ if r ∈ t then w r else 1) - 1) := by
        rw [Matrix.sub_mul, one_mul, sub_add_sub_cancel]
      rw [hsplit]
      calc ‖(embedSingleQubit q (w q) - 1) * tensorProdMat (fun r ↦ if r ∈ t then w r else 1) +
              (tensorProdMat (fun r ↦ if r ∈ t then w r else 1) - 1)‖
          ≤ ‖(embedSingleQubit q (w q) - 1) * tensorProdMat (fun r ↦ if r ∈ t then w r else 1)‖ +
              ‖tensorProdMat (fun r ↦ if r ∈ t then w r else 1) - 1‖ := norm_add_le _ _
        _ = ‖w q - 1‖ + ‖tensorProdMat (fun r ↦ if r ∈ t then w r else 1) - 1‖ := by
            rw [norm_mul_unitary _ hU_t, ← embedSingleQubit_one q, ← embedSingleQubit_sub,
              norm_embedSingleQubit]
        _ ≤ ‖w q - 1‖ + ∑ r ∈ t, ‖w r - 1‖ := add_le_add le_rfl ih
  have hW : ‖twoLayerUnitary D θ_ref φ - 1‖ ≤ ∑ q : Fin n, ‖w q - 1‖ := by
    simpa [twoLayerUnitary_eq_tensorProdMat, w] using hprod Finset.univ
  have hsum_q : ∑ q : Fin n, ‖w q - 1‖ ≤ (1 / 2 : ℝ) * ∑ idx, |φ.ofLp idx| := by
    calc ∑ q : Fin n, ‖w q - 1‖
        ≤ ∑ q : Fin n, (∑ i : Fin 3, |(unflattenTwoLayer φ).1 q i| +
            ∑ i : Fin 3, |(unflattenTwoLayer φ).2 q i|) / 2 :=
          Finset.sum_le_sum fun q _ ↦ norm_twoLayerWire_sub_one_le D (θ_ref q) _ _
      _ = (1 / 2 : ℝ) * ∑ idx, |φ.ofLp idx| := by
          rw [← Finset.sum_div, div_eq_inv_mul, one_div, Finset.sum_add_distrib,
            Fintype.sum_prod_type, Fin.sum_univ_two]
          simp [Fintype.sum_prod_type]
  exact hW.trans hsum_q

/-- Global (unrestricted) energy perturbation bound for jittered identity-pair expansion:
$|E_{D+2}(\boldsymbol{\theta}, \boldsymbol{\phi}) - E_D(\boldsymbol{\theta})| \le
  \|\mathbf{H}\| \sum_{j=1}^{6n} |\phi_j|$ for every $\boldsymbol{\phi} \in \mathbb{R}^{6n}$. -/
theorem abs_seEnergy_jitterExpand_sub_le_global {n : ℕ} (H : NQuBitMatrix n)
    {U_ent : NQuBitMatrix n} (hU : U_ent ∈ UGroup n) {D : ℕ} (hD : 1 ≤ D)
    (θ_ref : LayerParams n) (φ : TwoLayerFlatParams n) (θ : Fin D → LayerParams n) :
    |seEnergy H U_ent (D + 2)
        (jitterExpand θ_ref (unflattenTwoLayer φ).1 (unflattenTwoLayer φ).2 θ)
      - seEnergy H U_ent D θ| ≤ ‖H‖ * ∑ idx, |φ.ofLp idx| := by
  set W := twoLayerUnitary D θ_ref φ
  have hW : W ∈ UGroup n := twoLayerUnitary_mem_unitaryGroup D θ_ref φ
  have hE : seEnergy H U_ent (D + 2)
        (jitterExpand θ_ref (unflattenTwoLayer φ).1 (unflattenTwoLayer φ).2 θ) -
      seEnergy H U_ent D θ =
      vqeStateEnergy (W.conjTranspose * H * W - H) (seState U_ent D θ) := by
    rw [seEnergy_def, seEnergy_def, vqeEnergy_def, vqeEnergy_def, seCircuit_jitterExpand U_ent hD,
      flattenTwoLayer_unflattenTwoLayer, applyMat_mul, vqeStateEnergy_applyMat, ← seState_def,
      vqeStateEnergy_def, vqeStateEnergy_def, vqeStateEnergy_def, map_sub,
      QuantumInformation.expectationValue_sub]
  have hconj : ‖W.conjTranspose * H * W - H‖ ≤ 2 * ‖H‖ * ‖W - 1‖ := by
    have hsplit : W.conjTranspose * H * W - H =
        W.conjTranspose * H * (W - 1) + (W - 1).conjTranspose * H := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        Matrix.sub_mul, Matrix.one_mul, sub_add_sub_cancel]
    rw [hsplit]
    have h1 : ‖W.conjTranspose * H * (W - 1)‖ ≤ ‖H‖ * ‖W - 1‖ := by
      calc ‖W.conjTranspose * H * (W - 1)‖
          ≤ ‖W.conjTranspose * H‖ * ‖W - 1‖ := norm_mul_le _ _
        _ = ‖H‖ * ‖W - 1‖ := by rw [norm_unitary_mul (conjTranspose_mem_unitaryGroup hW)]
    have h2 : ‖(W - 1).conjTranspose * H‖ ≤ ‖H‖ * ‖W - 1‖ :=
      (norm_mul_le _ _).trans_eq (by rw [Matrix.l2_opNorm_conjTranspose, mul_comm])
    exact (norm_add_le _ _).trans (by linarith)
  have hst : QuantumInformation.IsNormalizedState (seState U_ent D θ) :=
    isNormalizedState_applyMat_of_mem_unitaryGroup (seCircuit_mem_unitaryGroup hU D θ)
      (isNormalizedState_ketZero n)
  rw [hE]
  calc |vqeStateEnergy (W.conjTranspose * H * W - H) (seState U_ent D θ)|
      ≤ ‖W.conjTranspose * H * W - H‖ := abs_vqeStateEnergy_le_norm _ hst
    _ ≤ 2 * ‖H‖ * ‖W - 1‖ := hconj
    _ ≤ 2 * ‖H‖ * ((1 / 2 : ℝ) * ∑ idx, |φ.ofLp idx|) :=
        mul_le_mul_of_nonneg_left (norm_twoLayerUnitary_sub_one_le D θ_ref φ) (by positivity)
    _ = ‖H‖ * ∑ idx, |φ.ofLp idx| := by ring

/-- Expected energy deviation under Gaussian jitter $\phi_j \sim \mathcal{N}(0, \sigma^2)$
(`IP-PDT_new.tex:1620-1632`):
$\mathbb{E}[|E_{D+2}(\boldsymbol{\theta}, \boldsymbol{\phi}) - E_D(\boldsymbol{\theta})|] \le
  6n\sigma\|\mathbf{H}\|\sqrt{2/\pi} \le
  6n\sigma\|\mathbf{H}\|\sqrt{2/\pi} + 2\|\mathbf{H}\|C_R \cdot 6n\sigma^2$
for all $C_R \ge 0$. -/
theorem expected_abs_seEnergy_jitterExpand_sub_le_gaussian {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) {n : ℕ} (H : NQuBitMatrix n) {U_ent : NQuBitMatrix n}
    (hU : U_ent ∈ UGroup n) {D : ℕ} (hD : 1 ≤ D) (θ_ref : LayerParams n)
    (θ : Fin D → LayerParams n) {σ : ℝ} (hσ : 0 ≤ σ)
    {φ : Ω → TwoLayerFlatParams n} (hφ_meas : Measurable φ)
    (hGauss : ∀ idx, ProbabilityTheory.HasLaw (fun ω ↦ (φ ω).ofLp idx)
      (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) ℙ) :
    (∫ ω, |seEnergy H U_ent (D + 2)
        (jitterExpand θ_ref (unflattenTwoLayer (φ ω)).1 (unflattenTwoLayer (φ ω)).2 θ)
        - seEnergy H U_ent D θ| ∂ℙ ≤
      6 * (n : ℝ) * σ * ‖H‖ * Real.sqrt (2 / Real.pi)) ∧
    ∀ C_R : ℝ, 0 ≤ C_R →
      ∫ ω, |seEnergy H U_ent (D + 2)
          (jitterExpand θ_ref (unflattenTwoLayer (φ ω)).1 (unflattenTwoLayer (φ ω)).2 θ)
          - seEnergy H U_ent D θ| ∂ℙ ≤
        6 * (n : ℝ) * σ * ‖H‖ * Real.sqrt (2 / Real.pi) +
          2 * ‖H‖ * C_R * (6 * (n : ℝ) * σ ^ 2) := by
  let v : NNReal := ⟨σ ^ 2, sq_nonneg σ⟩
  let f : Ω → ℝ := fun ω ↦ |seEnergy H U_ent (D + 2)
    (jitterExpand θ_ref (unflattenTwoLayer (φ ω)).1 (unflattenTwoLayer (φ ω)).2 θ)
    - seEnergy H U_ent D θ|
  let g : Ω → ℝ := fun ω ↦ ‖H‖ * ∑ idx, |(φ ω).ofLp idx|
  have hint_abs : ∀ idx, MeasureTheory.Integrable (fun ω ↦ |(φ ω).ofLp idx|) ℙ ∧
      ∫ ω, |(φ ω).ofLp idx| ∂ℙ = σ * Real.sqrt (2 / Real.pi) := fun idx ↦ by
    have hlaw : ProbabilityTheory.HasLaw (fun ω ↦ ((φ ω).ofLp idx : ℝ))
        (ProbabilityTheory.gaussianReal 0 v) ℙ := hGauss idx
    have hid : MeasureTheory.Integrable (fun x : ℝ ↦ |x|)
        (ProbabilityTheory.gaussianReal 0 v) :=
      ((ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl).norm
    have h1 : MeasureTheory.Integrable (fun ω ↦ |(φ ω).ofLp idx|) ℙ := by
      have hm := hlaw.map_eq
      rw [← hm] at hid
      exact (MeasureTheory.integrable_map_measure hid.aestronglyMeasurable
        hlaw.aemeasurable).mp hid
    have h2 : ∫ ω, |(φ ω).ofLp idx| ∂ℙ = σ * Real.sqrt (2 / Real.pi) := by
      have hchg := MeasureTheory.integral_map (f := fun x : ℝ ↦ |x|) hlaw.aemeasurable
        continuous_abs.aestronglyMeasurable
      rw [hlaw.map_eq] at hchg
      have hval : ∫ x : ℝ, |x| ∂ProbabilityTheory.gaussianReal 0 v =
          Real.sqrt (2 * (v : ℝ) / Real.pi) := TauCeti.Probability.integral_abs_gaussianReal v
      rw [← hchg, hval]
      have hsq : Real.sqrt (2 * σ ^ 2 / Real.pi) = σ * Real.sqrt (2 / Real.pi) := by
        rw [show 2 * σ ^ 2 / Real.pi = σ ^ 2 * (2 / Real.pi) by ring,
          Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ]
      exact hsq
    exact ⟨h1, h2⟩
  have hsum_int : ∀ s : Finset (Fin 2 × Fin n × Fin 3),
      MeasureTheory.Integrable (fun ω ↦ ∑ idx ∈ s, |(φ ω).ofLp idx|) ℙ ∧
      ∫ ω, (∑ idx ∈ s, |(φ ω).ofLp idx|) ∂ℙ = ∑ idx ∈ s, ∫ ω, |(φ ω).ofLp idx| ∂ℙ := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons idx t hidx ih =>
      simp only [Finset.sum_cons]
      exact ⟨(hint_abs idx).1.add ih.1,
        (MeasureTheory.integral_add (hint_abs idx).1 ih.1).trans (by rw [ih.2])⟩
  have hg_int : MeasureTheory.Integrable g ℙ := (hsum_int Finset.univ).1.const_mul ‖H‖
  have hf_cont : Continuous (fun p : TwoLayerFlatParams n ↦ |seEnergy H U_ent (D + 2)
      (jitterExpand θ_ref (unflattenTwoLayer p).1 (unflattenTwoLayer p).2 θ)
      - seEnergy H U_ent D θ|) := by
    have hW_cont : Continuous (fun p : TwoLayerFlatParams n ↦ twoLayerUnitary D θ_ref p) := by
      have hwire : ∀ q : Fin n, Continuous (fun p : TwoLayerFlatParams n ↦
          twoLayerWire D (θ_ref q) ((unflattenTwoLayer p).1 q) ((unflattenTwoLayer p).2 q)) :=
        fun q ↦ by
          simp_rw [twoLayerWire_eq_seWire]
          exact ((contDiff_seWire (D + 1) (f := fun p : TwoLayerFlatParams n ↦
              θ_ref q + (unflattenTwoLayer p).2 q) fun i ↦ contDiff_const.add
              (EuclideanSpace.proj (1, q, i) : TwoLayerFlatParams n →L[ℝ] ℝ).contDiff).continuous
            (n := 0)).mul ((contDiff_seWire D (f := fun p : TwoLayerFlatParams n ↦
              θ_ref q + (unflattenTwoLayer p).1 q) fun i ↦ contDiff_const.add
              (EuclideanSpace.proj (0, q, i) : TwoLayerFlatParams n →L[ℝ] ℝ).contDiff).continuous
            (n := 0))
      have hten : Continuous (fun p : TwoLayerFlatParams n ↦ tensorProdMat (fun q ↦
          twoLayerWire D (θ_ref q) ((unflattenTwoLayer p).1 q) ((unflattenTwoLayer p).2 q))) :=
        continuous_matrix fun x y ↦ by
          have hq : ∀ q : Fin n, Continuous (fun p : TwoLayerFlatParams n ↦
              twoLayerWire D (θ_ref q) ((unflattenTwoLayer p).1 q) ((unflattenTwoLayer p).2 q)
                (x q) (y q)) := fun q ↦ (hwire q).matrix_elem _ _
          simp only [tensorProdMat_apply]
          fun_prop
      simpa [twoLayerUnitary_eq_tensorProdMat] using hten
    have hE_eq : ∀ p : TwoLayerFlatParams n, seEnergy H U_ent (D + 2)
        (jitterExpand θ_ref (unflattenTwoLayer p).1 (unflattenTwoLayer p).2 θ) =
        Complex.re ⟪applyMat (twoLayerUnitary D θ_ref p) (seState U_ent D θ),
          (WithLp.toLp 2 (H.mulVec (applyMat (twoLayerUnitary D θ_ref p)
            (seState U_ent D θ)).ofLp) : NQuBitState n)⟫_ℂ := fun p ↦ by
      rw [seEnergy_def, vqeEnergy_def, seCircuit_jitterExpand U_ent hD,
        flattenTwoLayer_unflattenTwoLayer, applyMat_mul, ← seState_def, vqeStateEnergy_def,
        QuantumInformation.expectationValue_apply]; rfl
    simp_rw [hE_eq]
    have hst_cont : Continuous (fun p : TwoLayerFlatParams n ↦
        applyMat (twoLayerUnitary D θ_ref p) (seState U_ent D θ)) :=
      (PiLp.continuous_toLp 2 _).comp (hW_cont.matrix_mulVec continuous_const)
    exact continuous_abs.comp ((Complex.continuous_re.comp
      (continuous_inner.comp (hst_cont.prodMk ((PiLp.continuous_toLp 2 _).comp
        (continuous_const.matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp hst_cont)))))).sub
      continuous_const)
  have hf_int : MeasureTheory.Integrable f ℙ :=
    hg_int.mono' (hf_cont.measurable.comp hφ_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
        exact abs_seEnergy_jitterExpand_sub_le_global H hU hD θ_ref (φ ω) θ)
  have hmain : ∫ ω, f ω ∂ℙ ≤ 6 * (n : ℝ) * σ * ‖H‖ * Real.sqrt (2 / Real.pi) := by
    calc ∫ ω, f ω ∂ℙ
        ≤ ∫ ω, g ω ∂ℙ := MeasureTheory.integral_mono hf_int hg_int fun ω ↦
            abs_seEnergy_jitterExpand_sub_le_global H hU hD θ_ref (φ ω) θ
      _ = ‖H‖ * ∑ idx : Fin 2 × Fin n × Fin 3, ∫ ω, |(φ ω).ofLp idx| ∂ℙ := by
            dsimp [g]; rw [MeasureTheory.integral_const_mul, (hsum_int Finset.univ).2]
      _ = ‖H‖ * ((6 * n : ℕ) * (σ * Real.sqrt (2 / Real.pi))) := by
            simp_rw [(hint_abs _).2, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
              Fintype.card_fin, nsmul_eq_mul]; ring_nf
      _ = 6 * (n : ℝ) * σ * ‖H‖ * Real.sqrt (2 / Real.pi) := by push_cast; ring
  exact ⟨hmain, fun C_R hCR ↦ hmain.trans (le_add_of_nonneg_right (by positivity))⟩

end Papers.arxiv_2607_16800
