module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holger Boche, Volker Pohl, H. Vincent Poor,
   "Arithmetic Complexity of Solutions of the Dirichlet Problem", arXiv:2601.06954,
   https://arxiv.org/abs/2601.06954, DOI: https://doi.org/10.1016/j.acha.2026.101939. Original
   paper copyright (c) 2027 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06954.InteriorEnergySigma1

/-!
# Section 6 of `arXiv:2601.06954`: Minimization of the Dirichlet Energy

Complete Lean 4 formalization of Section 6 of H. Boche, V. Pohl, and H. Vincent Poor,
*"Arithmetic Complexity of Solutions of the Dirichlet Problem"* (`arXiv:2601.06954`):

* **Theorem 3 (`thm:MinEnergInSigma1`)**:
  1. (`thm3_minDirichletEnergy_mem_sigma1`): for every `f ∈ C_c(∂𝔻)` with `E(f) < ∞`, the minimal
     Dirichlet energy `E̲(f)` belongs to `Σ₁`.
  2. (`thm3_exists_computableContinuous_minDirichletEnergy_eq`): for every `α ∈ Σ₁` with `α > 0`,
     there exists `f_* ∈ C_c(∂𝔻)` with `E(f_*) < ∞` and `E̲(f_*) = α` (together with computable
     harmonic polynomial approximations converging to `P[f_*]` in Dirichlet energy).
* **Corollary 4 (`cor:NonComputableMinimum`) & Remark 11 (`rem:NotH12computable`)**: there exists
  `f ∈ C_c(∂𝔻)` with `E(f) < ∞` such that `E̲(f) ∉ Δ₁`, `‖f‖_{H^{1/2}} ∉ Δ₁`, and
  `f ∉ H^{1/2}_c(∂𝔻)`.
* **Corollary 5 (`cor:NoSequenceOfUpperBounds`)**: there exists `f ∈ C_c(∂𝔻)` with `E(f) < ∞` such
  that no monotonically decreasing sequence converging to `E̲(f)` is a computable sequence of reals.
* **Interior energy semi-computability (`dirichletEnergy_mem_sigma1_of_computableContinuousDisk`)**:
  for every `g ∈ C_c(𝔻̄) ∩ C¹(𝔻)` with `E(g) < ∞`, `(E(g)).toReal ∈ Σ₁`.
* **Theorem 6 (`thm6_no_computable_minimizing_sequence`)**: for every `α ∈ Σ₁ \ Δ₁` with `α > 0`
  and every `f_* ∈ C_c(∂𝔻)` with `E̲(f_*) = α`, there exists no computable sequence `(Fₙ)` in
  `C_c(𝔻̄)` with `Fₙ ∈ M(f_*)`, `E(Fₙ) ∈ Δ₁` for all `n`, and `lim_{n → ∞} E(Fₙ) = E̲(f_*)`
  (nor any sequence `Fₙ ∈ M(f_*)` whose energies form a computable sequence converging to `E̲(f_*)`,
  nor any computable modulus for the Dirichlet-energy convergence `equ:ConvergenceInEnergy`).
* **Non-vacuity (`section6_nonvacuity_witness`)**: unconditional intended-domain joint witness.
-/

public section

open MeasureTheory InnerProductSpace Metric _root_.AddCircle
open PaperLib
open PaperLib.AddCircle
open PaperLib.Complex
open PaperLib.ComputableAnalysis
open PaperLib.ComputableAnalysis.ZhengWeihrauch
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2601_06954

local instance instFactTwoPiPosPaperMin : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

noncomputable section

/-! ### Theorem 3, Part 1: Upper Bound `E̲(f) ∈ Σ₁` -/

/-- **Theorem 3, Part 1 (`thm:MinEnergInSigma1`)**: For every `f ∈ C_c(∂𝔻)` with finite Dirichlet
energy `E(f) < ∞`, the minimal Dirichlet energy `E̲(f) = min_{u ∈ M(f)} E(u)` is finite and lies in
`Σ₁`. -/
theorem thm3_minDirichletEnergy_mem_sigma1 {f : C(CircleDomain, ℝ)}
    (hf : IsComputableContinuous f) (hE : boundaryDirichletEnergy f < ⊤) :
    minDirichletEnergy f < ⊤ ∧ (minDirichletEnergy f).toReal ∈ Sigma1 := by
  have hmin_eq : minDirichletEnergy f = boundaryDirichletEnergy f :=
    (minDiskDirichletEnergy_eq f.continuous).2
  have hlt : minDirichletEnergy f < ⊤ := hmin_eq.symm ▸ hE
  refine ⟨hlt, ?_⟩
  obtain ⟨ha, hb⟩ := isComputableRealSeq_fourierCoeff_of_computableContinuous hf
  let term : ℕ → ℝ := fun n ↦
    ((n + 1 : ℕ) : ℝ) * (fourierCosCoeff f (n + 1) ^ 2 + fourierSinCoeff f (n + 1) ^ 2)
  have hterm_comp : IsComputableRealSeq term := by
    have hn1 : IsComputableRealSeq fun n ↦ ((n + 1 : ℕ) : ℝ) :=
      isComputableRealSeq_nat Computable.succ
    have ha1 := ha.comp Computable.succ
    have hb1 := hb.comp Computable.succ
    exact (hn1.mul ((ha1.mul ha1).add (hb1.mul hb1))).of_eq fun n ↦ by simp [term, sq]
  let ζ : ℕ → ℝ := fun N ↦ (1 / 2 : ℝ) * ∑ n ∈ Finset.range (N + 1), term n
  have htd : IsComputableRealDoubleSeq fun _ n ↦ term n :=
    (hterm_comp.comp (Computable.snd.comp .unpair)).of_eq fun p ↦ by
      rcases h : p.unpair with ⟨_, n⟩; simp [Nat.unpaired, h]
  have hζ_comp : IsComputableRealSeq ζ :=
    ((isComputableReal_rat (1 / 2)).constSeq.mul (htd.sum_range Computable.succ)).of_eq fun _ ↦ by
      dsimp [ζ]; push_cast; rfl
  have hζ_mono : Monotone ζ := fun i j hij ↦
    mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hij))
        fun _ _ _ ↦ by dsimp [term]; positivity)
      (by norm_num)
  have hsum : Summable term := by
    simpa [term, Nat.cast_succ] using (circleDirichletEnergy_lt_top_iff f).mp hE
  have hlim : Filter.Tendsto ζ Filter.atTop (nhds (minDirichletEnergy f).toReal) := by
    rw [hmin_eq, show boundaryDirichletEnergy f = circleDirichletEnergy f from rfl,
      toReal_circleDirichletEnergy hE]
    simpa [ζ, term, Nat.cast_succ] using
      (((Filter.tendsto_add_atTop_iff_nat 1).mpr hsum.hasSum.tendsto_sum_nat).const_mul (1 / 2 : ℝ))
  exact ⟨ζ, hζ_comp, hζ_mono, hlim⟩

/-! ### Disjoint-Spectrum Packets `φ_m` (`equ:DefPhi_m`) and Theorem 3, Part 2 -/

/-- Center frequency `k_m = (m + 2)^4` of the `m`-th cosine packet `φ_m`. -/
def energyPacketCenter (m : ℕ) : ℕ := (m + 2) ^ 4

private lemma energyPacketCenter_ge (m : ℕ) : 16 ≤ energyPacketCenter m := by
  dsimp [energyPacketCenter]
  calc 16 = 2 ^ 4 := by norm_num
    _ ≤ (m + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4

private lemma energyPacketCenter_gap {m₁ m₂ : ℕ} (h : m₁ < m₂) :
    energyPacketCenter m₁ + 20 < energyPacketCenter m₂ := by
  have hstep : ∀ k : ℕ, energyPacketCenter k + 20 < energyPacketCenter (k + 1) := fun k ↦ by
    dsimp [energyPacketCenter]
    have hdiff : (k + 1 + 2) ^ 4 = (k + 2) ^ 4 + (4 * (k + 2) ^ 3 + 6 * (k + 2) ^ 2 +
        4 * (k + 2) + 1) := by ring
    have hge : 32 ≤ 4 * (k + 2) ^ 3 :=
      Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (show 2 ≤ k + 2 by omega) 3)
    omega
  induction h with
  | refl => exact hstep m₁
  | @step b _ ih => exact ih.trans ((Nat.lt_add_of_pos_right (by omega)).trans (hstep b))

/-- Exact rational proportionality constant `C₀ = (1/4) ∑_{r=1}^{10} 1 / r²` in
`E(φ_m) = C₀ (m + 2)^4` (`equ:NormPhi_m`). -/
def energyPacketConst : ℚ :=
  (1 / 4 : ℚ) * ∑ r ∈ Finset.range 10, 1 / (((r + 1 : ℕ) : ℚ) ^ 2)

private lemma quarter_le_energyPacketConst : (1 / 4 : ℝ) ≤ (energyPacketConst : ℝ) := by
  dsimp [energyPacketConst]; push_cast
  rw [Finset.sum_range_succ']
  have hnn : (0 : ℝ) ≤ ∑ k ∈ Finset.range 9, 1 / (((k + 1 : ℕ) : ℝ) + 1) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hnn' : (0 : ℝ) ≤ ∑ k ∈ Finset.range 9, 1 / (((k : ℝ) + 1 + 1) ^ 2) := by
    simpa [Nat.cast_add] using hnn
  linarith

/-- The `m`-th cosine packet
`φ_m(θ) = cos(k_m θ) ∑_{ℓ=1}^{10} ℓ⁻¹ cos(ℓθ)`
`= (1/2) ∑_{ℓ=1}^{10} ℓ⁻¹ (cos((k_m - ℓ)θ) + cos((k_m + ℓ)θ))`
(`equ:DefPhi_m`). -/
def energyPacket (m : ℕ) : C(CircleDomain, ℝ) :=
  ⟨fun θ ↦ (1 / 2 : ℝ) * ∑ r ∈ Finset.range 10, (1 / (((r + 1 : ℕ) : ℝ))) *
      (realCosMode (energyPacketCenter m - (r + 1)) θ +
        realCosMode (energyPacketCenter m + (r + 1)) θ),
    by fun_prop⟩

/-- Factored product identity `φ_m(θ) = cos(k_m θ) ∑_{ℓ=1}^{10} ℓ⁻¹ cos(ℓθ)` (`equ:DefPhi_m`). -/
theorem energyPacket_coe (m : ℕ) (θ : ℝ) :
    energyPacket m (θ : CircleDomain) =
      Real.cos ((energyPacketCenter m : ℝ) * θ) *
        ∑ r ∈ Finset.range 10, (1 / (((r + 1 : ℕ) : ℝ))) * Real.cos (((r + 1 : ℕ) : ℝ) * θ) := by
  dsimp [energyPacket]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_lt : r < 10 := Finset.mem_range.mp hr
  set ℓ : ℕ := r + 1
  have hge : ℓ ≤ energyPacketCenter m := by have := energyPacketCenter_ge m; omega
  simp only [realCosMode_coe, Nat.cast_sub hge, Nat.cast_add]
  rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring

/-- Uniform bound `‖φ_m‖ ≤ 10` (`equ:UniformBoundPhim`). -/
private lemma norm_energyPacket_le_ten (m : ℕ) : ‖energyPacket m‖ ≤ 10 := by
  rw [ContinuousMap.norm_le _ (by norm_num)]
  intro x
  dsimp [energyPacket]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hterm_le : ∀ r : ℕ, |(1 / (((r + 1 : ℕ) : ℝ))) *
      (realCosMode (energyPacketCenter m - (r + 1)) x +
        realCosMode (energyPacketCenter m + (r + 1)) x)| ≤ (2 : ℝ) := fun r ↦ by
    rw [abs_mul, abs_of_pos (by positivity)]
    have h1 : (1 : ℝ) / (((r + 1 : ℕ) : ℝ)) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ r + 1 by omega)) (by positivity)
    have h2 : |realCosMode (energyPacketCenter m - (r + 1)) x +
        realCosMode (energyPacketCenter m + (r + 1)) x| ≤ (2 : ℝ) :=
      (abs_add_le _ _).trans (by
        linarith [abs_realCosMode_le_one (energyPacketCenter m - (r + 1)) x,
          abs_realCosMode_le_one (energyPacketCenter m + (r + 1)) x])
    calc (1 / (((r + 1 : ℕ) : ℝ))) * |realCosMode _ x + realCosMode _ x|
        ≤ 1 * 2 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = 2 := one_mul 2
  have hsum : |∑ r ∈ Finset.range 10, (1 / (((r + 1 : ℕ) : ℝ))) *
      (realCosMode (energyPacketCenter m - (r + 1)) x +
        realCosMode (energyPacketCenter m + (r + 1)) x)| ≤ 20 :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun r _ ↦ hterm_le r).trans_eq (by norm_num))
  linarith

private def packetCosCoeffFormula (m n : ℕ) : ℝ :=
  if energyPacketCenter m - 10 ≤ n ∧ n < energyPacketCenter m then
    1 / (2 * ((energyPacketCenter m - n : ℕ) : ℝ))
  else if energyPacketCenter m < n ∧ n ≤ energyPacketCenter m + 10 then
    1 / (2 * ((n - energyPacketCenter m : ℕ) : ℝ))
  else 0

private lemma fourierCoeff_energyPacket (m n : ℕ) :
    realCosCoeff (energyPacket m) n = packetCosCoeffFormula m n ∧
      realSinCoeff (energyPacket m) n = 0 := by
  have hsum_coeff : ∀ K ≤ 10,
      realCosCoeff (fun θ ↦ ∑ r ∈ Finset.range K, (1 / (((r + 1 : ℕ) : ℝ))) *
        (realCosMode (energyPacketCenter m - (r + 1)) θ +
          realCosMode (energyPacketCenter m + (r + 1)) θ)) n =
        (∑ r ∈ Finset.range K, (1 / (((r + 1 : ℕ) : ℝ))) *
          ((if energyPacketCenter m - (r + 1) = n then 1 else 0) +
            (if energyPacketCenter m + (r + 1) = n then 1 else 0))) ∧
      realSinCoeff (fun θ ↦ ∑ r ∈ Finset.range K, (1 / (((r + 1 : ℕ) : ℝ))) *
        (realCosMode (energyPacketCenter m - (r + 1)) θ +
          realCosMode (energyPacketCenter m + (r + 1)) θ)) n = 0 := by
    intro K
    induction K with
    | zero => intro _; simp [realCosCoeff_const]
    | succ K ih =>
      intro hK
      have hkm := energyPacketCenter_ge m
      let S : CircleDomain → ℝ := fun θ ↦ ∑ r ∈ Finset.range K, (1 / (((r + 1 : ℕ) : ℝ))) *
        (realCosMode (energyPacketCenter m - (r + 1)) θ +
          realCosMode (energyPacketCenter m + (r + 1)) θ)
      let T : CircleDomain → ℝ := (1 / (((K + 1 : ℕ) : ℝ))) •
        (realCosMode (energyPacketCenter m - (K + 1)) +
          realCosMode (energyPacketCenter m + (K + 1)))
      have hSi : Integrable S haarAddCircle :=
        (by dsimp [S]; fun_prop : Continuous S).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have h1i := (memLp_realCosMode 1 (energyPacketCenter m - (K + 1))).integrable le_rfl
      have h2i := (memLp_realCosMode 1 (energyPacketCenter m + (K + 1))).integrable le_rfl
      have hTi : Integrable T haarAddCircle := (h1i.add h2i).smul _
      have heq : (fun θ ↦ ∑ r ∈ Finset.range (K + 1), (1 / (((r + 1 : ℕ) : ℝ))) *
          (realCosMode (energyPacketCenter m - (r + 1)) θ +
            realCosMode (energyPacketCenter m + (r + 1)) θ)) = S + T := by
        ext θ; simp only [S, T, Finset.sum_range_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [heq, realCosCoeff_add hSi hTi, realSinCoeff_add hSi hTi,
        (ih (by omega)).1, (ih (by omega)).2]
      dsimp [T]
      rw [realCosCoeff_smul, realCosCoeff_add h1i h2i, realCosCoeff_realCosMode,
        realCosCoeff_realCosMode, realSinCoeff_smul, realSinCoeff_add h1i h2i,
        realSinCoeff_realCosMode, realSinCoeff_realCosMode,
        ite_eq_right (show energyPacketCenter m - (K + 1) ≠ 0 by omega),
        ite_eq_right (show energyPacketCenter m + (K + 1) ≠ 0 by omega)]
      simp [Finset.sum_range_succ]
  have heq : ⇑(energyPacket m) = (1 / 2 : ℝ) • fun θ ↦
      ∑ r ∈ Finset.range 10, (1 / (((r + 1 : ℕ) : ℝ))) *
        (realCosMode (energyPacketCenter m - (r + 1)) θ +
          realCosMode (energyPacketCenter m + (r + 1)) θ) := rfl
  rw [heq, realCosCoeff_smul, realSinCoeff_smul, (hsum_coeff 10 le_rfl).1,
    (hsum_coeff 10 le_rfl).2, mul_zero]
  refine ⟨?_, rfl⟩
  have hkm := energyPacketCenter_ge m
  unfold packetCosCoeffFormula
  by_cases h1 : energyPacketCenter m - 10 ≤ n ∧ n < energyPacketCenter m
  · rw [ite_eq_left h1, Finset.sum_eq_single (energyPacketCenter m - n - 1)]
    · rw [ite_eq_left (by omega), ite_eq_right (by omega),
        show energyPacketCenter m - n - 1 + 1 = energyPacketCenter m - n by omega]
      ring
    · intro r hr hne
      have : r < 10 := Finset.mem_range.mp hr
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]; ring
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · rw [ite_eq_right h1]
    by_cases h2 : energyPacketCenter m < n ∧ n ≤ energyPacketCenter m + 10
    · rw [ite_eq_left h2, Finset.sum_eq_single (n - energyPacketCenter m - 1)]
      · rw [ite_eq_right (by omega), ite_eq_left (by omega),
          show n - energyPacketCenter m - 1 + 1 = n - energyPacketCenter m by omega]
        ring
      · intro r hr hne
        have : r < 10 := Finset.mem_range.mp hr
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]; ring
      · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
    · rw [ite_eq_right h2]
      suffices ∑ r ∈ Finset.range 10, (1 / (((r + 1 : ℕ) : ℝ))) *
          ((if energyPacketCenter m - (r + 1) = n then (1 : ℝ) else 0) +
            (if energyPacketCenter m + (r + 1) = n then 1 else 0)) = 0 by rw [this, mul_zero]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have : r < 10 := Finset.mem_range.mp hr
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]; ring

private lemma sum_weighted_packetCosCoeffFormula_sq (m : ℕ) :
    (1 / 2 : ℝ) * ∑ j ∈ Finset.range 21,
      (((energyPacketCenter m - 10 + j : ℕ) : ℝ) *
        packetCosCoeffFormula m (energyPacketCenter m - 10 + j) ^ 2) =
      (energyPacketConst : ℝ) * ((energyPacketCenter m : ℕ) : ℝ) := by
  have hkm := energyPacketCenter_ge m
  -- Split `{0, ..., 20}` into `r ∈ range 10` (`k_m - (r + 1)`), `j = 10` (`k_m`), and `r ∈ range
  -- 10` (`k_m + (r + 1)`).
  have hlow : ∀ r < 10,
      let n := energyPacketCenter m - (r + 1)
      (n : ℝ) * packetCosCoeffFormula m n ^ 2 =
        ((energyPacketCenter m : ℝ) - ((r + 1 : ℕ) : ℝ)) / (4 * ((r + 1 : ℕ) : ℝ) ^ 2) := by
    intro r hr; dsimp only
    rw [packetCosCoeffFormula, ite_eq_left ⟨by omega, by omega⟩,
      show energyPacketCenter m - (energyPacketCenter m - (r + 1)) = r + 1 by omega,
      Nat.cast_sub (by omega)]
    ring
  have hhigh : ∀ r < 10,
      let n := energyPacketCenter m + (r + 1)
      (n : ℝ) * packetCosCoeffFormula m n ^ 2 =
        ((energyPacketCenter m : ℝ) + ((r + 1 : ℕ) : ℝ)) / (4 * ((r + 1 : ℕ) : ℝ) ^ 2) := by
    intro r hr; dsimp only
    rw [packetCosCoeffFormula, ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩,
      show energyPacketCenter m + (r + 1) - energyPacketCenter m = r + 1 by omega,
      Nat.cast_add]
    ring
  have hmid : ((energyPacketCenter m : ℝ) * packetCosCoeffFormula m (energyPacketCenter m) ^ 2) =
      0 := by simp [packetCosCoeffFormula]
  have hsplit : ∑ j ∈ Finset.range 21,
      (((energyPacketCenter m - 10 + j : ℕ) : ℝ) *
        packetCosCoeffFormula m (energyPacketCenter m - 10 + j) ^ 2) =
      ∑ r ∈ Finset.range 10,
        (((energyPacketCenter m - (r + 1) : ℕ) : ℝ) *
            packetCosCoeffFormula m (energyPacketCenter m - (r + 1)) ^ 2 +
          ((energyPacketCenter m + (r + 1) : ℕ) : ℝ) *
            packetCosCoeffFormula m (energyPacketCenter m + (r + 1)) ^ 2) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [show energyPacketCenter m - 10 + 0 = energyPacketCenter m - 10 by omega,
      show energyPacketCenter m - 10 + 1 = energyPacketCenter m - 9 by omega,
      show energyPacketCenter m - 10 + 2 = energyPacketCenter m - 8 by omega,
      show energyPacketCenter m - 10 + 3 = energyPacketCenter m - 7 by omega,
      show energyPacketCenter m - 10 + 4 = energyPacketCenter m - 6 by omega,
      show energyPacketCenter m - 10 + 5 = energyPacketCenter m - 5 by omega,
      show energyPacketCenter m - 10 + 6 = energyPacketCenter m - 4 by omega,
      show energyPacketCenter m - 10 + 7 = energyPacketCenter m - 3 by omega,
      show energyPacketCenter m - 10 + 8 = energyPacketCenter m - 2 by omega,
      show energyPacketCenter m - 10 + 9 = energyPacketCenter m - 1 by omega,
      show energyPacketCenter m - 10 + 10 = energyPacketCenter m by omega,
      show energyPacketCenter m - 10 + 11 = energyPacketCenter m + 1 by omega,
      show energyPacketCenter m - 10 + 12 = energyPacketCenter m + 2 by omega,
      show energyPacketCenter m - 10 + 13 = energyPacketCenter m + 3 by omega,
      show energyPacketCenter m - 10 + 14 = energyPacketCenter m + 4 by omega,
      show energyPacketCenter m - 10 + 15 = energyPacketCenter m + 5 by omega,
      show energyPacketCenter m - 10 + 16 = energyPacketCenter m + 6 by omega,
      show energyPacketCenter m - 10 + 17 = energyPacketCenter m + 7 by omega,
      show energyPacketCenter m - 10 + 18 = energyPacketCenter m + 8 by omega,
      show energyPacketCenter m - 10 + 19 = energyPacketCenter m + 9 by omega,
      show energyPacketCenter m - 10 + 20 = energyPacketCenter m + 10 by omega, hmid]
    ring
  rw [hsplit, show ∑ r ∈ Finset.range 10, _ =
      ∑ r ∈ Finset.range 10, (energyPacketCenter m : ℝ) * (1 / (2 * ((r + 1 : ℕ) : ℝ) ^ 2)) from
    Finset.sum_congr rfl fun r hr ↦ by
      rw [hlow r (Finset.mem_range.mp hr), hhigh r (Finset.mem_range.mp hr)]; ring,
    ← Finset.mul_sum]
  dsimp [energyPacketConst]; push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun r _ ↦ by simp only [one_div, mul_inv]; ring

private lemma computableSeq_energyPacket :
    continuousCircleComputability.IsComputableSeq energyPacket := by
  have hk_comp : Computable energyPacketCenter :=
    primrec_nat_pow.to_comp.comp (Primrec.nat_add.to_comp.comp .id (.const 2)) (.const 4)
  have hbasis : continuousCircleComputability.IsComputableSeq trigBasisC :=
    isComputableSeq_continuousCircle_iff.mpr (isGenCombSeq_self trigBasisC).isGenComputableSeq
  have hind : IsComputableRealDoubleSeq fun m k ↦ if k = m then (1 : ℝ) else 0 :=
    (isComputableRealSeq_nat
      (Computable.cond (Primrec.beq.to_comp.comp (.comp .snd .unpair) (.comp .fst .unpair))
        (.const 1) (.const 0))).of_eq fun p ↦ by
      rcases h : p.unpair with ⟨m, k⟩
      by_cases hk : k = m <;> simp [Nat.unpaired, h, hk]
  have hcos_idx : ∀ (f : ℕ → ℕ), Computable f → (∀ m, 1 ≤ f m) →
      continuousCircleComputability.IsComputableSeq
        (fun m ↦ (⟨realCosMode (f m), continuous_realCosMode _⟩ : C(CircleDomain, ℝ))) := by
    intro f hf hpos
    have hidx : Computable fun m ↦ 2 * (f m - 1) + 1 :=
      Computable.succ.comp (Primrec.nat_double.to_comp.comp (Primrec.pred.to_comp.comp hf))
    have hc := continuousCircleComputability.comp hbasis hidx
    have heq : (fun m ↦ (⟨realCosMode (f m), continuous_realCosMode _⟩ : C(CircleDomain, ℝ))) =
        fun m ↦ trigBasisC (2 * (f m - 1) + 1) := by
      ext m θ
      have hm := hpos m
      set j := f m - 1
      rw [trigBasisC_two_mul_add_one j]
      simp [show j + 1 = f m by omega]
    rwa [heq]
  have hterm : ∀ r < 10, continuousCircleComputability.IsComputableSeq (fun m ↦
      ((1 / (2 * ((r + 1 : ℕ) : ℝ))) : ℝ) •
        ((⟨realCosMode (energyPacketCenter m - (r + 1)), continuous_realCosMode _⟩ :
            C(CircleDomain, ℝ)) +
          ⟨realCosMode (energyPacketCenter m + (r + 1)), continuous_realCosMode _⟩)) := by
    intro r _
    have h1 := hcos_idx (fun m ↦ energyPacketCenter m - (r + 1))
      (Primrec.nat_sub.to_comp.comp hk_comp (.const (r + 1)))
      fun m ↦ by have := energyPacketCenter_ge m; omega
    have h2 := hcos_idx (fun m ↦ energyPacketCenter m + (r + 1))
      (Primrec.nat_add.to_comp.comp hk_comp (.const (r + 1)))
      fun m ↦ by omega
    have hq : IsComputableRealDoubleSeq fun m k ↦
        if k = m then (1 / (2 * ((r + 1 : ℕ) : ℝ))) else 0 :=
      ((isComputableReal_rat (1 / (2 * ((r + 1 : ℕ) : ℚ)))).constSeq.mul hind).of_eq fun p ↦ by
        rcases h : p.unpair with ⟨m, k⟩
        by_cases hk : k = m <;> simp [Nat.unpaired, h, hk]
    have hlc : continuousCircleComputability.IsComputableSeq _ :=
      continuousCircleComputability.linear_comb h1 h2 hq hq .id
    convert hlc using 1; ext m θ
    simp [Finset.sum_add_distrib, mul_add]
  have hadd_seq : ∀ {u v : ℕ → C(CircleDomain, ℝ)},
      continuousCircleComputability.IsComputableSeq u →
      continuousCircleComputability.IsComputableSeq v →
      continuousCircleComputability.IsComputableSeq (fun m ↦ u m + v m) := fun hu hv ↦ by
    have hlc : continuousCircleComputability.IsComputableSeq _ :=
      continuousCircleComputability.linear_comb hu hv hind hind .id
    convert hlc using 1; ext m θ
    simp [Finset.sum_add_distrib]
  have hK : ∀ K ≤ 10, continuousCircleComputability.IsComputableSeq (fun m ↦
      ∑ r ∈ Finset.range K, ((1 / (2 * ((r + 1 : ℕ) : ℝ))) : ℝ) •
        ((⟨realCosMode (energyPacketCenter m - (r + 1)), continuous_realCosMode _⟩ :
            C(CircleDomain, ℝ)) +
          ⟨realCosMode (energyPacketCenter m + (r + 1)), continuous_realCosMode _⟩)) := by
    intro K
    induction K with
    | zero =>
      intro _
      have h0 : IsComputableRealDoubleSeq fun _ _ ↦ (0 : ℝ) :=
        isComputableReal_zero.constDoubleSeq
      have hlc : continuousCircleComputability.IsComputableSeq _ :=
        continuousCircleComputability.linear_comb hbasis hbasis h0 h0 (.const 0)
      convert hlc using 1; ext m θ; simp
    | succ K ih =>
      intro hK
      simpa [Finset.sum_range_succ] using hadd_seq (ih (by omega)) (hterm K (by omega))
  convert hK 10 le_rfl using 1; ext m θ
  simp only [energyPacket, ContinuousMap.coe_mk, ContinuousMap.sum_apply, Finset.mul_sum,
    ContinuousMap.coe_smul, ContinuousMap.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- **Theorem 3, Part 2 (`thm:MinEnergInSigma1`)**: For every `α ∈ Σ₁` with `α > 0`, there exists
`f_* ∈ C_c(∂𝔻)` with finite boundary Dirichlet energy such that
`minDirichletEnergy f_* = ENNReal.ofReal α` (hence `E̲(f_*) < ∞` and `(E̲(f_*)).toReal = α`),
together with a computable sequence `(Sₙ)` in `C_c(∂𝔻)` whose Poisson integrals `(P[Sₙ])` are
computable in `C_c(𝔻̄)`, have computable Dirichlet energies in `Δ₁`, and converge in Dirichlet
energy `E(P[f_*] - P[Sₙ]) → 0` as `n → ∞`. -/
theorem thm3_exists_computableContinuous_minDirichletEnergy_eq
    {α : ℝ} (hα : α ∈ Sigma1) (hpos : 0 < α) :
    ∃ (f : C(CircleDomain, ℝ)) (S : ℕ → C(CircleDomain, ℝ)),
      IsComputableContinuous f ∧
      minDirichletEnergy f = ENNReal.ofReal α ∧
      boundaryDirichletEnergy f = ENNReal.ofReal α ∧
      continuousCircleComputability.IsComputableSeq S ∧
      IsComputableRealSeq (fun n ↦ (dirichletEnergy (poissonIntegral (S n))).toReal) ∧
      (∀ n, dirichletEnergy (poissonIntegral (S n)) < ⊤) ∧
      Filter.Tendsto
        (fun n ↦ dirichletEnergy (fun z ↦ poissonIntegral f z - poissonIntegral (S n) z))
        Filter.atTop (nhds 0) := by
  obtain ⟨ζ, hζ_comp, hζ_mono, hζ_lim⟩ := hα
  let β : ℕ → ℝ := fun n ↦ match n with | 0 => 0 | m + 1 => max 0 (ζ m)
  have hβ_comp : IsComputableRealSeq β :=
    isComputableRealSeq_cons isComputableReal_zero (isComputableReal_zero.constSeq.max hζ_comp)
  have hβ_mono : Monotone β := by
    intro i j hij
    cases i with
    | zero => cases j <;> simp [β]
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' => exact max_le_max_left 0 (hζ_mono (by omega))
  have hβ_lim : Filter.Tendsto β Filter.atTop (nhds α) := by
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    have hmax : Filter.Tendsto (fun m ↦ max (0 : ℝ) (ζ m)) Filter.atTop (nhds (max 0 α)) :=
      tendsto_const_nhds.max hζ_lim
    rwa [max_eq_right hpos.le] at hmax
  have hβ_le : ∀ n, β n ≤ α := fun n ↦ ge_of_tendsto hβ_lim
    (Filter.eventually_atTop.mpr ⟨n, fun k hk ↦ hβ_mono hk⟩)
  have hC₀_pos : 0 < (energyPacketConst : ℝ) :=
    lt_of_lt_of_le (by norm_num) quarter_le_energyPacketConst
  let denom : ℕ → ℝ := fun m ↦ (energyPacketConst : ℝ) * ((energyPacketCenter m : ℕ) : ℝ)
  have hdenom_pos : ∀ m, 0 < denom m := fun m ↦
    mul_pos hC₀_pos (Nat.cast_pos.mpr (by have := energyPacketCenter_ge m; omega))
  let c : ℕ → ℝ := fun m ↦ Real.sqrt ((β (m + 1) - β m) / denom m)
  have hc_comp : IsComputableRealSeq c := by
    have hd_c : IsComputableRealSeq denom :=
      (isComputableReal_rat energyPacketConst).constSeq.mul
        (isComputableRealSeq_nat (primrec_nat_pow.to_comp.comp
          (Primrec.nat_add.to_comp.comp .id (.const 2)) (.const 4)))
    exact (((hβ_comp.comp Computable.succ).sub hβ_comp).div hd_c fun m ↦ (hdenom_pos m).ne').sqrt
  have hc_nn : ∀ m, 0 ≤ c m := fun _ ↦ Real.sqrt_nonneg _
  have hc_sq : ∀ m, c m ^ 2 * denom m = β (m + 1) - β m := fun m ↦ by
    dsimp [c]
    rw [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr (hβ_mono (Nat.le_succ m))) (hdenom_pos m).le),
      div_mul_cancel₀ _ (hdenom_pos m).ne']
  have hc_bd : ∀ m, ‖c m • energyPacket m‖ ≤
      10 * Real.sqrt (4 * α) / (((m + 2 : ℕ) : ℝ) ^ 2) := fun m ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hc_nn m)]
    have hc_le : c m ≤ Real.sqrt (4 * α) / (((m + 2 : ℕ) : ℝ) ^ 2) := by
      have hdiff : β (m + 1) - β m ≤ α := by linarith [hβ_le (m + 1), hβ_mono (Nat.zero_le m)]
      have hd_ge : (1 / 4 : ℝ) * (((m + 2 : ℕ) : ℝ) ^ 4) ≤ denom m := by
        dsimp [denom, energyPacketCenter]; push_cast
        exact mul_le_mul_of_nonneg_right quarter_le_energyPacketConst (by positivity)
      have hdiv : (β (m + 1) - β m) / denom m ≤ (4 * α) / (((m + 2 : ℕ) : ℝ) ^ 4) :=
        calc (β (m + 1) - β m) / denom m
            ≤ α / denom m := div_le_div_of_nonneg_right hdiff (hdenom_pos m).le
          _ ≤ α / ((1 / 4 : ℝ) * ((m + 2 : ℕ) : ℝ) ^ 4) :=
              div_le_div_of_nonneg_left hpos.le (by positivity) hd_ge
          _ = (4 * α) / (((m + 2 : ℕ) : ℝ) ^ 4) := by ring
      calc c m ≤ Real.sqrt ((4 * α) / (((m + 2 : ℕ) : ℝ) ^ 4)) := Real.sqrt_le_sqrt hdiv
        _ = Real.sqrt (4 * α) / (((m + 2 : ℕ) : ℝ) ^ 2) := by
            rw [Real.sqrt_div (by positivity),
              show ((m + 2 : ℕ) : ℝ) ^ 4 = (((m + 2 : ℕ) : ℝ) ^ 2) ^ 2 by ring,
              Real.sqrt_sq (by positivity)]
    calc c m * ‖energyPacket m‖
        ≤ (Real.sqrt (4 * α) / (((m + 2 : ℕ) : ℝ) ^ 2)) * 10 :=
          mul_le_mul hc_le (norm_energyPacket_le_ten m) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hinv_sq_step : ∀ k : ℕ, 1 / (((k + 2 : ℕ) : ℝ) ^ 2) ≤
      1 / (((k + 1 : ℕ) : ℝ)) - 1 / (((k + 2 : ℕ) : ℝ)) := fun k ↦ by
    have h1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have h2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    rw [div_sub_div _ _ h1.ne' h2.ne', show 1 * ((k + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) * 1 = 1 by
      push_cast; ring]
    exact div_le_div_of_nonneg_left zero_le_one (mul_pos h1 h2)
      (by rw [sq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ _) h2.le)
  have htail_sq : ∀ N : ℕ, Summable (fun j : ℕ ↦ 1 / (((j + N + 2 : ℕ) : ℝ) ^ 2)) ∧
      (∑' j : ℕ, 1 / (((j + N + 2 : ℕ) : ℝ) ^ 2)) ≤ 1 / (((N + 1 : ℕ) : ℝ)) := fun N ↦ by
    have hpart : ∀ K : ℕ, ∑ j ∈ Finset.range K, 1 / (((j + N + 2 : ℕ) : ℝ) ^ 2) ≤
        1 / (((N + 1 : ℕ) : ℝ)) := fun K ↦ by
      calc ∑ j ∈ Finset.range K, 1 / (((j + N + 2 : ℕ) : ℝ) ^ 2)
          ≤ ∑ j ∈ Finset.range K,
              (1 / (((j + N + 1 : ℕ) : ℝ)) - 1 / (((j + N + 2 : ℕ) : ℝ))) :=
            Finset.sum_le_sum fun j _ ↦ by simpa [add_assoc] using hinv_sq_step (j + N)
        _ = 1 / (((N + 1 : ℕ) : ℝ)) - 1 / (((K + N + 1 : ℕ) : ℝ)) := by
            have ht := Finset.sum_range_sub' (fun j : ℕ ↦ 1 / (((j + N + 1 : ℕ) : ℝ))) K
            simp only [zero_add] at ht
            rw [← ht]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            congr 3; omega
        _ ≤ 1 / (((N + 1 : ℕ) : ℝ)) := sub_le_self _ (by positivity)
    have hsum : Summable (fun j : ℕ ↦ 1 / (((j + N + 2 : ℕ) : ℝ) ^ 2)) :=
      summable_of_sum_range_le (fun _ ↦ by positivity) hpart
    exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpart⟩
  have hsum_norm : Summable (fun m : ℕ ↦ ‖c m • energyPacket m‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hc_bd
      (by simpa [div_eq_mul_inv] using (htail_sq 0).1.mul_left (10 * Real.sqrt (4 * α)))
  let f : C(CircleDomain, ℝ) := ∑' m, c m • energyPacket m
  let S : ℕ → C(CircleDomain, ℝ) := fun N ↦ ∑ m ∈ Finset.range (N + 1), c m • energyPacket m
  have hS_seq : continuousCircleComputability.IsComputableSeq S := by
    have hc2 : IsComputableRealDoubleSeq fun _ m ↦ c m :=
      hc_comp.comp (Computable.snd.comp .unpair)
    have h0 : IsComputableRealDoubleSeq fun _ _ ↦ (0 : ℝ) :=
      isComputableReal_zero.constDoubleSeq
    have hlc : continuousCircleComputability.IsComputableSeq _ :=
      continuousCircleComputability.linear_comb
        computableSeq_energyPacket computableSeq_energyPacket hc2 h0 .id
    convert hlc using 1; ext N θ; simp [S, ContinuousMap.sum_apply]
  obtain ⟨B, hB⟩ : ∃ B : ℕ, 10 * Real.sqrt (4 * α) ≤ (2 : ℝ) ^ B := by
    obtain ⟨q, hq⟩ := exists_nat_ge (10 * Real.sqrt (4 * α))
    exact ⟨q, hq.trans (by exact_mod_cast Nat.lt_two_pow_self.le)⟩
  have hf_eff : EffectivelyConvergesInNorm S f := by
    let e : ℕ → ℕ := fun P ↦ 2 ^ (P + B)
    have he : Computable e :=
      primrec_nat_pow.to_comp.comp (.const 2) (Primrec.nat_add.to_comp.comp .id (.const B))
    refine ⟨e, he, fun P N hN ↦ ?_⟩
    have hdiff : f - S N = ∑' j : ℕ, c (j + (N + 1)) • energyPacket (j + (N + 1)) :=
      (eq_sub_of_add_eq' (hsum_norm.of_norm.sum_add_tsum_nat_add (N + 1))).symm
    have hsh : Summable (fun j : ℕ ↦ ‖c (j + (N + 1)) • energyPacket (j + (N + 1))‖) :=
      (summable_nat_add_iff (N + 1)).mpr hsum_norm
    have hmaj_s : Summable (fun j : ℕ ↦
        10 * Real.sqrt (4 * α) * (1 / (((j + (N + 1) + 2 : ℕ) : ℝ) ^ 2))) :=
      (htail_sq (N + 1)).1.mul_left _
    have hN_gt : (2 : ℝ) ^ (P + B) < ((N + 2 : ℕ) : ℝ) := by
      have : 2 ^ (P + B) < N + 2 := by dsimp [e] at hN; omega
      exact_mod_cast this
    rw [hdiff]
    calc ‖∑' j : ℕ, c (j + (N + 1)) • energyPacket (j + (N + 1))‖
        ≤ ∑' j : ℕ, ‖c (j + (N + 1)) • energyPacket (j + (N + 1))‖ := norm_tsum_le_tsum_norm hsh
      _ ≤ 10 * Real.sqrt (4 * α) * ∑' j : ℕ, 1 / (((j + (N + 1) + 2 : ℕ) : ℝ) ^ 2) :=
          (hsh.tsum_le_tsum (fun j ↦ by simpa [div_eq_mul_inv] using hc_bd (j + (N + 1)))
            hmaj_s).trans_eq tsum_mul_left
      _ ≤ (2 : ℝ) ^ B * (1 / (((N + 2 : ℕ) : ℝ))) :=
          mul_le_mul hB (htail_sq (N + 1)).2 (tsum_nonneg fun _ ↦ by positivity) (by positivity)
      _ < (2 : ℝ) ^ B * (1 / (2 : ℝ) ^ (P + B)) :=
          mul_lt_mul_of_pos_left (one_div_lt_one_div_of_lt (by positivity) hN_gt) (by positivity)
      _ = (2 : ℝ) ^ (-(P : ℤ)) := by
          rw [pow_add, one_div, mul_inv, zpow_neg, zpow_natCast]; field_simp
  have hf_comp : IsComputableContinuous f :=
    continuousCircleComputability.isComputable_of_effectivelyConvergesInNorm hS_seq hf_eff
  -- Exact Fourier coefficients of `S N` and `f` by disjointness of packet supports.
  have hdisj : ∀ {m₁ m₂ n : ℕ}, m₁ ≠ m₂ → packetCosCoeffFormula m₁ n ≠ 0 →
      packetCosCoeffFormula m₂ n = 0 := by
    intro m₁ m₂ n hne h1
    have hrange : ∀ m, packetCosCoeffFormula m n ≠ 0 →
        energyPacketCenter m - 10 ≤ n ∧ n ≤ energyPacketCenter m + 10 := fun m hm ↦ by
      unfold packetCosCoeffFormula at hm
      by_cases ha : energyPacketCenter m - 10 ≤ n ∧ n < energyPacketCenter m
      · exact ⟨ha.1, by omega⟩
      · rw [ite_eq_right ha] at hm
        by_cases hb : energyPacketCenter m < n ∧ n ≤ energyPacketCenter m + 10
        · exact ⟨by omega, hb.2⟩
        · rw [ite_eq_right hb] at hm; exact absurd rfl hm
    obtain ⟨hl, hr⟩ := hrange m₁ h1
    by_contra h2
    obtain ⟨hl₂, hr₂⟩ := hrange m₂ h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := energyPacketCenter_gap hlt; omega
    · have := energyPacketCenter_gap hgt; omega
  have hpart_coeff : ∀ K n,
      realCosCoeff (∑ m ∈ Finset.range K, c m • energyPacket m : C(CircleDomain, ℝ)) n =
        (∑ m ∈ Finset.range K, c m * packetCosCoeffFormula m n) ∧
      realSinCoeff (∑ m ∈ Finset.range K, c m • energyPacket m : C(CircleDomain, ℝ)) n = 0 := by
    intro K
    induction K with
    | zero =>
      intro n
      rw [Finset.sum_range_zero, Finset.sum_range_zero,
        show ⇑(0 : C(CircleDomain, ℝ)) = fun _ ↦ (0 : ℝ) from rfl]
      exact ⟨by simpa using realCosCoeff_const 0 n, realSinCoeff_const 0 n⟩
    | succ K ih =>
      intro n
      set P : C(CircleDomain, ℝ) := ∑ m ∈ Finset.range K, c m • energyPacket m
      set Q : C(CircleDomain, ℝ) := c K • energyPacket K
      have hPi : Integrable ⇑P haarAddCircle :=
        P.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hQi : Integrable ⇑Q haarAddCircle :=
        Q.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [Finset.sum_range_succ, show ⇑(P + Q) = ⇑P + ⇑Q from rfl,
        realCosCoeff_add hPi hQi, realSinCoeff_add hPi hQi, (ih n).1, (ih n).2]
      dsimp [Q]
      rw [realCosCoeff_smul, realSinCoeff_smul, (fourierCoeff_energyPacket K n).1,
        (fourierCoeff_energyPacket K n).2, mul_zero, add_zero, Finset.sum_range_succ]
      exact ⟨rfl, rfl⟩
  have hf_coeff : ∀ n,
      realCosCoeff f n =
        (∑ m ∈ Finset.range n, c m * packetCosCoeffFormula m n) ∧
      realSinCoeff f n = 0 := fun n ↦ by
    have hlim_P : Filter.Tendsto
        (fun K ↦ (∑ m ∈ Finset.range K, c m • energyPacket m : C(CircleDomain, ℝ)))
        Filter.atTop (nhds f) := hsum_norm.of_norm.hasSum.tendsto_sum_nat
    have hcc : Filter.Tendsto
        (fun K ↦ realCosCoeff (∑ m ∈ Finset.range K, c m • energyPacket m : C(CircleDomain, ℝ)) n)
        Filter.atTop (nhds (realCosCoeff f n)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim_P (ε / 2) (half_pos hε)
      refine ⟨N, fun K hK ↦ ?_⟩
      set P : C(CircleDomain, ℝ) := ∑ m ∈ Finset.range K, c m • energyPacket m
      rw [Real.dist_eq, abs_sub_comm,
        ← realCosCoeff_sub
          (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (P.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      have hbd := abs_realCosCoeff_le_two_mul_norm (f - P) n
      have hlt : ‖f - P‖ < ε / 2 := by simpa [dist_eq_norm, norm_sub_rev] using hN K hK
      exact lt_of_le_of_lt hbd (by linarith)
    have hsc : Filter.Tendsto
        (fun K ↦ realSinCoeff (∑ m ∈ Finset.range K, c m • energyPacket m : C(CircleDomain, ℝ)) n)
        Filter.atTop (nhds (realSinCoeff f n)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim_P (ε / 2) (half_pos hε)
      refine ⟨N, fun K hK ↦ ?_⟩
      set P : C(CircleDomain, ℝ) := ∑ m ∈ Finset.range K, c m • energyPacket m
      rw [Real.dist_eq, abs_sub_comm,
        ← realSinCoeff_sub
          (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (P.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      have hbd := abs_realSinCoeff_le_two_mul_norm (f - P) n
      have hlt : ‖f - P‖ < ε / 2 := by simpa [dist_eq_norm, norm_sub_rev] using hN K hK
      exact lt_of_le_of_lt hbd (by linarith)
    have hvanish : ∀ m ≥ n, packetCosCoeffFormula m n = 0 := fun m hm ↦ by
      have hbig : n + 10 < energyPacketCenter m := by
        dsimp [energyPacketCenter]
        have h1 : (m + 2) ^ 4 ≥ (m + 2) * 8 := by
          rw [show (m + 2) ^ 4 = (m + 2) * (m + 2) ^ 3 by ring]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show 2 ≤ m + 2 by omega) 3)
        omega
      unfold packetCosCoeffFormula
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    refine ⟨tendsto_nhds_unique hcc (tendsto_const_nhds.congr' ?_),
      tendsto_nhds_unique hsc
        ((tendsto_const_nhds (x := (0 : ℝ))).congr fun K ↦ ((hpart_coeff K n).2).symm)⟩
    filter_upwards [Filter.eventually_ge_atTop n] with K hK
    rw [(hpart_coeff K n).1]
    refine Finset.sum_subset (Finset.range_mono hK) fun m _ hmn ↦ ?_
    rw [Finset.mem_range, not_lt] at hmn
    simp [hvanish m hmn]
  -- Exact Dirichlet energy of `f`, `S N`, and `f - S N`.
  have hsq_disj : ∀ (s : Finset ℕ) (w : ℕ → ℝ) (n : ℕ),
      (∑ m ∈ s, w m * packetCosCoeffFormula m n) ^ 2 =
        ∑ m ∈ s, w m ^ 2 * packetCosCoeffFormula m n ^ 2 := fun s w n ↦ by
    by_cases hex : ∃ m₀ ∈ s, packetCosCoeffFormula m₀ n ≠ 0
    · obtain ⟨m₀, hm₀, hne⟩ := hex
      rw [Finset.sum_eq_single m₀
          (fun m _ hm ↦ by rw [hdisj (Ne.symm hm) hne, mul_zero])
          (fun h ↦ absurd hm₀ h),
        Finset.sum_eq_single m₀
          (fun m _ hm ↦ by rw [hdisj (Ne.symm hm) hne, zero_pow two_ne_zero, mul_zero])
          (fun h ↦ absurd hm₀ h), mul_pow]
    · push Not at hex
      rw [Finset.sum_eq_zero fun m hm ↦ by rw [hex m hm, mul_zero],
        Finset.sum_eq_zero fun m hm ↦ by rw [hex m hm, zero_pow two_ne_zero, mul_zero],
        zero_pow two_ne_zero]
  have hmode_energy : ∀ m : ℕ,
      (ENNReal.ofReal (1 / 2) * ∑' n : ℕ,
        ENNReal.ofReal (((n + 1 : ℕ) : ℝ) *
          (c m ^ 2 * packetCosCoeffFormula m (n + 1) ^ 2))) =
        ENNReal.ofReal (β (m + 1) - β m) := fun m ↦ by
    have hkm := energyPacketCenter_ge m
    let supp : Finset ℕ := (Finset.range 21).image fun j ↦ energyPacketCenter m - 11 + j
    rw [tsum_eq_sum (s := supp) fun n hn ↦ by
      have hout : packetCosCoeffFormula m (n + 1) = 0 := by
        unfold packetCosCoeffFormula
        by_cases h : energyPacketCenter m - 10 ≤ n + 1 ∧ n + 1 ≤ energyPacketCenter m + 10
        · exfalso; apply hn; refine Finset.mem_image.mpr ⟨n + 1 - (energyPacketCenter m - 10),
            Finset.mem_range.mpr (by omega), by omega⟩
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      simp [hout]]
    rw [Finset.sum_image fun i _ j _ hij ↦ by omega,
      ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    have hrew : (1 / 2 : ℝ) * ∑ j ∈ Finset.range 21,
        (((energyPacketCenter m - 11 + j + 1 : ℕ) : ℝ) *
          (c m ^ 2 * packetCosCoeffFormula m (energyPacketCenter m - 11 + j + 1) ^ 2)) =
        c m ^ 2 * ((1 / 2 : ℝ) * ∑ j ∈ Finset.range 21,
          (((energyPacketCenter m - 10 + j : ℕ) : ℝ) *
            packetCosCoeffFormula m (energyPacketCenter m - 10 + j) ^ 2)) := by
      have hidx : ∀ j, energyPacketCenter m - 11 + j + 1 = energyPacketCenter m - 10 + j :=
        fun j ↦ by omega
      simp_rw [hidx]; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrew, sum_weighted_packetCosCoeffFormula_sq m]; exact hc_sq m
  have hpoint_tsum : ∀ n : ℕ,
      ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (realCosCoeff f (n + 1) ^ 2 +
        realSinCoeff f (n + 1) ^ 2)) =
        ∑' m : ℕ, ENNReal.ofReal (((n + 1 : ℕ) : ℝ) *
          (c m ^ 2 * packetCosCoeffFormula m (n + 1) ^ 2)) := fun n ↦ by
    rw [(hf_coeff (n + 1)).1, (hf_coeff (n + 1)).2, zero_pow two_ne_zero, add_zero,
      hsq_disj, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    refine (tsum_eq_sum (s := Finset.range (n + 1)) fun m hm ↦ ?_).symm
    rw [Finset.mem_range, not_lt] at hm
    have hbig : (n + 1) + 10 < energyPacketCenter m := by
      dsimp [energyPacketCenter]
      have h1 : (m + 2) ^ 4 ≥ (m + 2) * 8 := by
        rw [show (m + 2) ^ 4 = (m + 2) * (m + 2) ^ 3 by ring]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show 2 ≤ m + 2 by omega) 3)
      omega
    have h0 : packetCosCoeffFormula m (n + 1) = 0 := by
      unfold packetCosCoeffFormula; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp [h0]
  have hdiff_sum : HasSum (fun m : ℕ ↦ β (m + 1) - β m) α := by
    refine (hasSum_iff_tendsto_nat_of_nonneg
      (fun m ↦ sub_nonneg.mpr (hβ_mono (Nat.le_succ m))) α).mpr ?_
    exact hβ_lim.congr fun N ↦ by simpa [β] using (Finset.sum_range_sub β N).symm
  have hEf : boundaryDirichletEnergy f = ENNReal.ofReal α := by
    rw [show boundaryDirichletEnergy _ = circleDirichletEnergy _ from rfl,
      circleDirichletEnergy_eq_tsum]
    simp_rw [← Nat.cast_succ, hpoint_tsum]
    rw [tsum_comm, ← ENNReal.tsum_mul_left]
    simp_rw [hmode_energy]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ sub_nonneg.mpr (hβ_mono (Nat.le_succ m)))
      hdiff_sum.summable, hdiff_sum.tsum_eq]
  have hES : ∀ N, boundaryDirichletEnergy (S N) = ENNReal.ofReal (β (N + 1)) := fun N ↦ by
    rw [show boundaryDirichletEnergy _ = circleDirichletEnergy _ from rfl,
      circleDirichletEnergy_eq_tsum]
    have hpt : ∀ n : ℕ,
        ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (realCosCoeff (S N) (n + 1) ^ 2 +
          realSinCoeff (S N) (n + 1) ^ 2)) =
          ∑ m ∈ Finset.range (N + 1), ENNReal.ofReal (((n + 1 : ℕ) : ℝ) *
            (c m ^ 2 * packetCosCoeffFormula m (n + 1) ^ 2)) := fun n ↦ by
      rw [(hpart_coeff (N + 1) (n + 1)).1, (hpart_coeff (N + 1) (n + 1)).2,
        zero_pow two_ne_zero, add_zero, hsq_disj, Finset.mul_sum,
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    simp_rw [← Nat.cast_succ, hpt]
    rw [Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable), Finset.mul_sum]
    simp_rw [hmode_energy]
    rw [← ENNReal.ofReal_sum_of_nonneg fun m _ ↦ sub_nonneg.mpr (hβ_mono (Nat.le_succ m))]
    congr 1; simpa [β] using Finset.sum_range_sub β (N + 1)
  have hEtail : ∀ N, boundaryDirichletEnergy (f - S N) = ENNReal.ofReal (α - β (N + 1)) := by
    intro N
    have hfi : Integrable ⇑f haarAddCircle :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hSi : Integrable ⇑(S N) haarAddCircle :=
      (S N).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hpt : ∀ n : ℕ,
        ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (realCosCoeff (f - S N) (n + 1) ^ 2 +
          realSinCoeff (f - S N) (n + 1) ^ 2)) =
          ∑' j : ℕ, ENNReal.ofReal (((n + 1 : ℕ) : ℝ) *
            (c (j + (N + 1)) ^ 2 * packetCosCoeffFormula (j + (N + 1)) (n + 1) ^ 2)) := fun n ↦ by
      rw [realCosCoeff_sub hfi hSi, realSinCoeff_sub hfi hSi,
        (hf_coeff (n + 1)).2, (hpart_coeff (N + 1) (n + 1)).2, sub_self, zero_pow two_ne_zero,
        add_zero]
      have hvan : ∀ m ≥ n + 1, packetCosCoeffFormula m (n + 1) = 0 := fun m hm ↦ by
        have hbig : (n + 1) + 10 < energyPacketCenter m := by
          dsimp [energyPacketCenter]
          have h1 : (m + 2) ^ 4 ≥ (m + 2) * 8 := by
            rw [show (m + 2) ^ 4 = (m + 2) * (m + 2) ^ 3 by ring]
            exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show 2 ≤ m + 2 by omega) 3)
          omega
        unfold packetCosCoeffFormula; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      set M := max (n + 1) (N + 1)
      have hfM : realCosCoeff f (n + 1) =
          ∑ m ∈ Finset.range M, c m * packetCosCoeffFormula m (n + 1) := by
        rw [(hf_coeff (n + 1)).1]
        refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun m _ hm ↦ ?_
        rw [Finset.mem_range, not_lt] at hm; rw [hvan m hm, mul_zero]
      have hsq_tail : (∑ x ∈ Finset.range (M - (N + 1)),
          c (N + 1 + x) * packetCosCoeffFormula (N + 1 + x) (n + 1)) ^ 2 =
          ∑ j ∈ Finset.range (M - (N + 1)),
            c (j + (N + 1)) ^ 2 * packetCosCoeffFormula (j + (N + 1)) (n + 1) ^ 2 := by
        let s := (Finset.range (M - (N + 1))).image fun j ↦ j + (N + 1)
        have hinj : ∀ a ∈ Finset.range (M - (N + 1)), ∀ b ∈ Finset.range (M - (N + 1)),
            a + (N + 1) = b + (N + 1) → a = b := fun a _ b _ h ↦ by omega
        calc (∑ x ∈ Finset.range (M - (N + 1)),
                c (N + 1 + x) * packetCosCoeffFormula (N + 1 + x) (n + 1)) ^ 2
            = (∑ m ∈ s, c m * packetCosCoeffFormula m (n + 1)) ^ 2 := by
              rw [Finset.sum_image hinj]
              congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [add_comm (N + 1) j]
          _ = ∑ m ∈ s, c m ^ 2 * packetCosCoeffFormula m (n + 1) ^ 2 := hsq_disj s c (n + 1)
          _ = _ := Finset.sum_image hinj
      rw [hfM, (hpart_coeff (N + 1) (n + 1)).1,
        show M = (N + 1) + (M - (N + 1)) by have := le_max_right (n + 1) (N + 1); omega,
        Finset.sum_range_add, add_sub_cancel_left, hsq_tail, Finset.mul_sum,
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
      refine (tsum_eq_sum (s := Finset.range (M - (N + 1))) fun j hj ↦ ?_).symm
      rw [Finset.mem_range, not_lt] at hj
      rw [hvan (j + (N + 1)) (by have := le_max_left (n + 1) (N + 1); omega)]; simp
    rw [show boundaryDirichletEnergy _ = circleDirichletEnergy _ from rfl,
      circleDirichletEnergy_eq_tsum]
    simp_rw [← Nat.cast_succ, hpt]
    rw [tsum_comm, ← ENNReal.tsum_mul_left]
    simp_rw [show ∀ j, ENNReal.ofReal (1 / 2) * ∑' n : ℕ,
        ENNReal.ofReal (((n + 1 : ℕ) : ℝ) *
          (c (j + (N + 1)) ^ 2 * packetCosCoeffFormula (j + (N + 1)) (n + 1) ^ 2)) =
        ENNReal.ofReal (β (j + (N + 1) + 1) - β (j + (N + 1))) from fun j ↦ hmode_energy _]
    have hsh := (hasSum_nat_add_iff' (N + 1)).mpr hdiff_sum
    have htel : ∑ m ∈ Finset.range (N + 1), (β (m + 1) - β m) = β (N + 1) := by
      simpa [β] using Finset.sum_range_sub β (N + 1)
    rw [htel] at hsh
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ sub_nonneg.mpr (hβ_mono (Nat.le_succ _)))
      hsh.summable, hsh.tsum_eq]
  have hEPS : ∀ N, dirichletEnergy (poissonIntegral (S N)) = ENNReal.ofReal (β (N + 1)) :=
    fun N ↦ (diskDirichletEnergy_diskPoissonIntegral (S N).continuous).trans (hES N)
  have hEPS_comp : IsComputableRealSeq (fun N ↦ (dirichletEnergy (poissonIntegral (S N))).toReal) :=
    (hβ_comp.comp Computable.succ).of_eq fun N ↦ by
      rw [hEPS N, ENNReal.toReal_ofReal (le_max_left (0 : ℝ) (ζ N))]
  have hconv_E : Filter.Tendsto
      (fun N ↦ dirichletEnergy (fun z ↦ poissonIntegral f z - poissonIntegral (S N) z))
      Filter.atTop (nhds 0) := by
    have heq_P : ∀ N, dirichletEnergy (fun z ↦ poissonIntegral f z - poissonIntegral (S N) z) =
        ENNReal.ofReal (α - β (N + 1)) := fun N ↦ by
      have hsub_on : Set.EqOn (fun z ↦ poissonIntegral f z - poissonIntegral (S N) z)
          (poissonIntegral (f - S N)) closedUnitDisk :=
        eqOn_diskPoissonIntegral_of_harmonicOnNhd (f := ⇑(f - S N))
          ((harmonicOnNhd_diskPoissonIntegral f.continuous).sub
            (harmonicOnNhd_diskPoissonIntegral (S N).continuous))
          ((continuousOn_diskPoissonIntegral f.continuous).sub
            (continuousOn_diskPoissonIntegral (S N).continuous))
          fun θ ↦ by simp [diskPoissonIntegral_exp]
      have hdeq : dirichletEnergy (fun z ↦ poissonIntegral f z - poissonIntegral (S N) z) =
          dirichletEnergy (poissonIntegral (f - S N)) := by
        change diskDirichletEnergy _ = diskDirichletEnergy _
        rw [diskDirichletEnergy_eq_lintegral, diskDirichletEnergy_eq_lintegral]; congr 1
        refine setLIntegral_congr_fun isOpen_ball.measurableSet fun z hz ↦ ?_
        have hev : (fun w ↦ poissonIntegral f w - poissonIntegral (S N) w) =ᶠ[nhds z]
            poissonIntegral (f - S N) :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦
            hsub_on (ball_subset_closedBall hw)
        rw [hev.fderiv_eq]
      rw [hdeq]
      exact (diskDirichletEnergy_diskPoissonIntegral (f - S N).continuous).trans (hEtail N)
    simp_rw [heq_P]
    have hsub_lim : Filter.Tendsto (fun N ↦ α - β (N + 1)) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x :=
        α)).sub ((Filter.tendsto_add_atTop_iff_nat 1).mpr hβ_lim)
    have hof := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsub_lim
    rwa [ENNReal.ofReal_zero] at hof
  exact ⟨f, S, hf_comp, (minDiskDirichletEnergy_eq f.continuous).2.trans hEf, hEf,
    hS_seq, hEPS_comp, fun N ↦ by rw [hEPS N]; exact ENNReal.ofReal_lt_top, hconv_E⟩

/-! ### Corollary 4, Remark 11, and Corollary 5 -/

/-- **Corollary 4 (`cor:NonComputableMinimum`) & Remark 11 (`rem:NotH12computable`)**: There exists
`f ∈ C_c(∂𝔻)` with finite boundary Dirichlet energy `E(f) < ∞` such that:
1. the minimal Dirichlet energy `E̲(f)` is not a computable real number (`(E̲(f)).toReal ∉ Δ₁`);
2. the Sobolev norm `‖f‖_{H^{1/2}}` is not computable (`‖f‖_{H^{1/2}} ∉ Δ₁`);
3. `f` does not belong to `H^{1/2}_c(∂𝔻)`. -/
theorem cor4_exists_computableContinuous_noncomputable_minEnergy :
    ∃ (f : C(CircleDomain, ℝ)) (hE : boundaryDirichletEnergy f < ⊤),
      IsComputableContinuous f ∧
      minDirichletEnergy f < ⊤ ∧
      (minDirichletEnergy f).toReal ∉ Delta1 ∧
      ‖continuousToHalfSobolev f hE‖ ∉ Delta1 ∧
      ¬ IsComputableHalfSobolev (continuousToHalfSobolev f hE) := by
  obtain ⟨α, hα_pos, hα_s1, hα_nd1⟩ := exists_pos_mem_sigma1_not_mem_delta1
  obtain ⟨f, _, hf_comp, hmin, hbd, _, _, _, _⟩ :=
    thm3_exists_computableContinuous_minDirichletEnergy_eq hα_s1 hα_pos
  have hE : boundaryDirichletEnergy f < ⊤ := hbd ▸ ENNReal.ofReal_lt_top
  have hmin_lt : minDirichletEnergy f < ⊤ := hmin ▸ ENNReal.ofReal_lt_top
  have hmin_toReal : (minDirichletEnergy f).toReal = α := by
    rw [hmin, ENNReal.toReal_ofReal hα_pos.le]
  have hnorm_nd1 : ‖continuousToHalfSobolev f hE‖ ∉ Delta1 := by
    intro hnorm
    have ha0 : fourierCosCoeff f 0 ∈ Delta1 :=
      (isComputableRealSeq_fourierCoeff_of_computableContinuous hf_comp).1.apply 0
    have hsq := CircleHalfSobolev.norm_sq_eq (continuousToHalfSobolev f hE)
    rw [toLp_continuousToHalfSobolev] at hsq
    have hae := ContinuousMap.coeFn_toLp (E := ℝ) (p := 2) (𝕜 := ℝ)
      (haarAddCircle (T := 2 * Real.pi)) f
    rw [realCosCoeff_congr_ae hae, circleDirichletEnergy_congr_ae hae,
      show (circleDirichletEnergy f).toReal = α by
        rw [show circleDirichletEnergy f = boundaryDirichletEnergy f from rfl,
          hbd, ENNReal.toReal_ofReal hα_pos.le]] at hsq
    have hα_eq : α = ‖continuousToHalfSobolev f hE‖ ^ 2 - fourierCosCoeff f 0 ^ 2 / 4 := by
      linarith
    exact hα_nd1 (hα_eq ▸ (hnorm.pow 2).sub ((ha0.pow 2).div (isComputableReal_rat 4)))
  exact ⟨f, hE, hf_comp, hmin_lt, hmin_toReal.symm ▸ hα_nd1, hnorm_nd1,
    fun hH ↦ hnorm_nd1 (halfSobolevCircleComputability.isComputableReal_norm hH)⟩

/-- General form of Corollary 5: for every `f ∈ C_c(∂𝔻)` with `E(f) < ∞` and
`(E̲(f)).toReal ∉ Δ₁`, no monotonically decreasing sequence converging to `(E̲(f)).toReal` is a
computable sequence of real numbers. -/
theorem no_computable_decreasing_seq_to_minDirichletEnergy {f : C(CircleDomain, ℝ)}
    (hf : IsComputableContinuous f) (hE : boundaryDirichletEnergy f < ⊤)
    (hnd : (minDirichletEnergy f).toReal ∉ Delta1)
    {ξ : ℕ → ℝ} (hanti : Antitone ξ)
    (hlim : Filter.Tendsto ξ Filter.atTop (nhds (minDirichletEnergy f).toReal)) :
    ¬ IsComputableRealSeq ξ := fun hcomp ↦
  hnd <| mem_delta1_iff_mem_sigma1_and_pi1.mpr
    ⟨(thm3_minDirichletEnergy_mem_sigma1 hf hE).2, ⟨ξ, hcomp, hanti, hlim⟩⟩

/-- **Corollary 5 (`cor:NoSequenceOfUpperBounds`)**: There exists `f ∈ C_c(∂𝔻)` with finite
Dirichlet energy `E(f) < ∞` such that no monotonically decreasing sequence `(ξₙ)` converging to
`E̲(f)` is a computable sequence of real numbers. -/
theorem cor5_exists_no_computable_decreasing_upper_bounds :
    ∃ f : C(CircleDomain, ℝ),
      IsComputableContinuous f ∧
      boundaryDirichletEnergy f < ⊤ ∧
      minDirichletEnergy f < ⊤ ∧
      ∀ ξ : ℕ → ℝ, Antitone ξ →
        Filter.Tendsto ξ Filter.atTop (nhds (minDirichletEnergy f).toReal) →
        ¬ IsComputableRealSeq ξ := by
  obtain ⟨f, hE, hf, hmin, hnd, _, _⟩ := cor4_exists_computableContinuous_noncomputable_minEnergy
  exact ⟨f, hf, hE, hmin,
    fun ξ hanti hlim ↦ no_computable_decreasing_seq_to_minDirichletEnergy hf hE hnd hanti hlim⟩

/-! ### Theorem 6 and Non-Effective Energy Convergence (`equ:ConvergenceInEnergy`) -/

/-- No computable extension `F ∈ M(f_*) ∩ C_c(𝔻̄)` of a computable continuous boundary datum
`f_* ∈ C_c(∂𝔻)` whose minimal Dirichlet energy satisfies `E̲(f_*) = α ∈ Σ₁ \ Δ₁` (`α > 0`) can
have a finite computable interior Dirichlet energy `E(F) ∈ Δ₁`. -/
theorem not_mem_delta1_dirichletEnergy_of_computable_admissible
    {α : ℝ} (hα : α ∈ Sigma1 \ Delta1) (hpos : 0 < α)
    {f : C(CircleDomain, ℝ)} (hf : IsComputableContinuous f)
    (hmin : minDirichletEnergy f = ENNReal.ofReal α)
    {F : ℂ → ℝ} (hF : F ∈ admissibleExtensions f)
    (hFc : IsComputableContinuousDisk (restrictClosedDisk F hF.1))
    (hFE : dirichletEnergy F < ⊤) :
    (dirichletEnergy F).toReal ∉ Delta1 := by
  intro hF_d1
  let g : ℂ → ℝ := fun z ↦ F z - poissonIntegral f z
  have hg_adm : g ∈ dirichletAdmissibleSet 0 :=
    ⟨hF.1.sub (continuousOn_diskPoissonIntegral f.continuous),
      hF.2.1.sub (contDiffOn_diskPoissonIntegral f.continuous 1),
      fun θ ↦ by simp [g, hF.2.2 θ, diskPoissonIntegral_exp]⟩
  have hFg : F = fun z ↦ diskPoissonIntegral f z + g z := by ext z; dsimp [g]; ring
  have horth : dirichletEnergy F = ENNReal.ofReal α + dirichletEnergy g := by
    have h := diskDirichletEnergy_add_of_eq_zero_on_sphere f.continuous hg_adm
    have hmin' : minDiskDirichletEnergy f = ENNReal.ofReal α := hmin
    rw [← hFg, ← (minDiskDirichletEnergy_eq f.continuous).1, hmin'] at h
    exact h
  have hgE : dirichletEnergy g < ⊤ := (ENNReal.add_lt_top.mp (horth ▸ hFE)).2
  have hg_comp : IsComputableContinuousDisk (restrictClosedDisk g hg_adm.1) := by
    have heq : restrictClosedDisk g hg_adm.1 =
        restrictClosedDisk F hF.1 - poissonContinuousDisk f := by
      ext z; simp [g]
    rw [heq]
    exact continuousDiskComputability.isComputable_sub hFc
      (isComputableContinuousDisk_poissonIntegral hf)
  obtain ⟨ζ, hζ_comp, hζ_mono, hζ_lim⟩ :=
    dirichletEnergy_mem_sigma1_of_computableContinuousDisk hg_adm.1 hg_adm.2.1 hg_comp hgE
  have hα_eq : α = (dirichletEnergy F).toReal - (dirichletEnergy g).toReal := by
    have htr := congrArg ENNReal.toReal horth
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hgE.ne, ENNReal.toReal_ofReal hpos.le] at htr
    linarith
  have hα_pi1 : α ∈ Pi1 :=
    ⟨fun n ↦ (dirichletEnergy F).toReal - ζ n,
      hF_d1.constSeq.sub hζ_comp,
      fun _ _ h ↦ sub_le_sub_left (hζ_mono h) _,
      by rw [hα_eq]; exact tendsto_const_nhds.sub hζ_lim⟩
  exact hα.2 (mem_delta1_iff_mem_sigma1_and_pi1.mpr ⟨hα.1, hα_pi1⟩)

/-- **Theorem 6**: Let `α ∈ Σ₁ \ Δ₁` with `α > 0` and let `f_* ∈ C_c(∂𝔻)` satisfy
`minDirichletEnergy f_* = ENNReal.ofReal α` (as exists by Theorem 3 Part 2). There exists no
sequence `(Fₙ)` of extensions `Fₙ ∈ M(f_*)` whose restrictions to `𝔻̄` form a computable sequence
in `C_c(𝔻̄)` with finite computable energies `(E(Fₙ)).toReal ∈ Δ₁` for all `n` and
`lim_{n → ∞} E(Fₙ) = E̲(f_*)`. -/
theorem thm6_no_computable_minimizing_sequence
    {α : ℝ} (hα : α ∈ Sigma1 \ Delta1) (hpos : 0 < α)
    {f : C(CircleDomain, ℝ)} (hf : IsComputableContinuous f)
    (hmin : minDirichletEnergy f = ENNReal.ofReal α) :
    ¬ ∃ (F : ℕ → ℂ → ℝ) (hF : ∀ n, F n ∈ admissibleExtensions f),
        continuousDiskComputability.IsComputableSeq
          (fun n ↦ restrictClosedDisk (F n) (hF n).1) ∧
        (∀ n, dirichletEnergy (F n) < ⊤ ∧ (dirichletEnergy (F n)).toReal ∈ Delta1) ∧
        Filter.Tendsto (fun n ↦ (dirichletEnergy (F n)).toReal) Filter.atTop (nhds α) := by
  rintro ⟨F, hF, hseq, hEd1, _⟩
  exact not_mem_delta1_dirichletEnergy_of_computable_admissible hα hpos hf hmin (hF 0)
    (continuousDiskComputability.apply hseq 0) (hEd1 0).1 (hEd1 0).2

/-- Uniform-energy-sequence variant of Theorem 6 (independent of `C_c(𝔻̄)` computability of
`Fₙ`): for `α ∈ Σ₁ \ Δ₁` (`α > 0`) and `f_* ∈ C(∂𝔻)` with `E̲(f_*) = α`, no sequence of
extensions `Fₙ ∈ M(f_*)` with finite energies converging to `E̲(f_*)` can have a computable energy
sequence `n ↦ (E(Fₙ)).toReal`. -/
theorem thm6_no_computable_energy_minimizing_sequence
    {α : ℝ} (hα : α ∈ Sigma1 \ Delta1) (hpos : 0 < α)
    {f : C(CircleDomain, ℝ)} (hmin : minDirichletEnergy f = ENNReal.ofReal α)
    {F : ℕ → ℂ → ℝ} (hF : ∀ n, F n ∈ admissibleExtensions f)
    (hfin : ∀ n, dirichletEnergy (F n) < ⊤)
    (hlim : Filter.Tendsto (fun n ↦ (dirichletEnergy (F n)).toReal) Filter.atTop (nhds α)) :
    ¬ IsComputableRealSeq (fun n ↦ (dirichletEnergy (F n)).toReal) := by
  intro hcomp
  let ξ : ℕ → ℝ := fun N ↦
    (Finset.range (N + 1)).inf' Finset.nonempty_range_add_one
      fun k ↦ (dirichletEnergy (F k)).toReal
  have hξ_comp : IsComputableRealSeq ξ := hcomp.prefixMin
  have hξ_anti : Antitone ξ := fun i j hij ↦
    Finset.inf'_mono _ (Finset.range_mono (Nat.succ_le_succ hij)) Finset.nonempty_range_add_one
  have hα_le : ∀ k, α ≤ (dirichletEnergy (F k)).toReal := fun k ↦ by
    have hle : ENNReal.ofReal α ≤ dirichletEnergy (F k) :=
      hmin ▸ (iInf₂_le (F k) (hF k))
    simpa [ENNReal.toReal_ofReal hpos.le] using ENNReal.toReal_mono (hfin k).ne hle
  have hξ_lim : Filter.Tendsto ξ Filter.atTop (nhds α) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun N ↦ (Finset.le_inf'_iff _ _).mpr fun k _ ↦ hα_le k)
      (fun N ↦ Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_self N)))
  exact hα.2 (mem_delta1_iff_mem_sigma1_and_pi1.mpr ⟨hα.1, ⟨ξ, hξ_comp, hξ_anti, hξ_lim⟩⟩)

/-- Energy-convergence remark (`equ:ConvergenceInEnergy`): for `α ∈ Σ₁ \ Δ₁` (`α > 0`), the
computable harmonic approximations `P[Sₙ]` from Theorem 3 Part 2 satisfy
`lim_{n → ∞} E(P[f_*] - P[Sₙ]) = 0` in Dirichlet energy, yet their energy convergence admits no
computable rate of convergence (if `E(P[f_*] - P[Sₙ])` converged effectively to `0`, then
`α = E̲(f_*)` would lie in `Δ₁`). -/
theorem non_effective_dirichletEnergy_convergence :
    ∃ (α : ℝ) (f : C(CircleDomain, ℝ)) (S : ℕ → C(CircleDomain, ℝ)),
      0 < α ∧ α ∈ Sigma1 \ Delta1 ∧
      IsComputableContinuous f ∧
      minDirichletEnergy f = ENNReal.ofReal α ∧
      continuousDiskComputability.IsComputableSeq (fun n ↦ poissonContinuousDisk (S n)) ∧
      (∀ n, dirichletEnergy (fun z ↦ poissonIntegral f z - poissonIntegral (S n) z) < ⊤) ∧
      Filter.Tendsto
        (fun n ↦ (dirichletEnergy (fun z ↦ poissonIntegral f z - poissonIntegral (S n) z)).toReal)
        Filter.atTop (nhds 0) ∧
      ¬ EffectivelyConvergesTo
        (fun n ↦ (dirichletEnergy (fun z ↦ poissonIntegral f z - poissonIntegral (S n) z)).toReal)
        0 := by
  obtain ⟨α, hpos, hs1, hnd1⟩ := exists_pos_mem_sigma1_not_mem_delta1
  obtain ⟨f, S, hf, hmin, hEf, hS_seq, hES_comp, hES_fin, hE_lim⟩ :=
    thm3_exists_computableContinuous_minDirichletEnergy_eq hs1 hpos
  -- Each `poissonContinuousDisk (S n)` forms a computable sequence in `C_c(𝔻̄)`.
  -- More directly, verify `E(P[f] - P[S n]) = E(P[f]) - E(P[S n])` via orthogonality of packets!
  -- Here `E(P[f] - P[S n]) + E(P[S n]) = E(P[f]) = α`:
  have hfin_diff : ∀ n,
      dirichletEnergy (fun z ↦ poissonIntegral f z - poissonIntegral (S n) z) < ⊤ := fun n ↦ by
    have hsub_on : Set.EqOn (fun z ↦ poissonIntegral f z - poissonIntegral (S n) z)
        (poissonIntegral (f - S n)) closedUnitDisk :=
      eqOn_diskPoissonIntegral_of_harmonicOnNhd (f := ⇑(f - S n))
        ((harmonicOnNhd_diskPoissonIntegral f.continuous).sub
          (harmonicOnNhd_diskPoissonIntegral (S n).continuous))
        ((continuousOn_diskPoissonIntegral f.continuous).sub
          (continuousOn_diskPoissonIntegral (S n).continuous))
        fun θ ↦ by simp [diskPoissonIntegral_exp]
    have hdeq : dirichletEnergy (fun z ↦ poissonIntegral f z - poissonIntegral (S n) z) =
        circleDirichletEnergy (f - S n) := by
      refine Eq.trans ?_ (diskDirichletEnergy_diskPoissonIntegral (f - S n).continuous)
      change diskDirichletEnergy _ = diskDirichletEnergy _
      rw [diskDirichletEnergy_eq_lintegral, diskDirichletEnergy_eq_lintegral]; congr 1
      refine setLIntegral_congr_fun isOpen_ball.measurableSet fun z hz ↦ ?_
      have hev : (fun w ↦ poissonIntegral f w - poissonIntegral (S n) w) =ᶠ[nhds z]
          poissonIntegral (f - S n) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦
          hsub_on (ball_subset_closedBall hw)
      rw [hev.fderiv_eq]
    rw [hdeq]
    have hEf_lt : circleDirichletEnergy f < ⊤ := by
      change boundaryDirichletEnergy f < ⊤; rw [hEf]; exact ENNReal.ofReal_lt_top
    have hES_lt : circleDirichletEnergy (S n) < ⊤ := by
      rw [← diskDirichletEnergy_diskPoissonIntegral (S n).continuous]; exact hES_fin n
    rw [circleDirichletEnergy_lt_top_iff] at hEf_lt hES_lt ⊢
    have hfi : Integrable ⇑f haarAddCircle :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hSi : Integrable ⇑(S n) haarAddCircle :=
      (S n).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      ((hEf_lt.add hES_lt).mul_left 2)
    rw [realCosCoeff_sub hfi hSi, realSinCoeff_sub hfi hSi]
    have h1 : (realCosCoeff f (k + 1) - realCosCoeff (S n) (k + 1)) ^ 2 ≤
        2 * (realCosCoeff f (k + 1) ^ 2 + realCosCoeff (S n) (k + 1) ^ 2) := by
      nlinarith [sq_nonneg (realCosCoeff f (k + 1) + realCosCoeff (S n) (k + 1))]
    have h2 : (realSinCoeff f (k + 1) - realSinCoeff (S n) (k + 1)) ^ 2 ≤
        2 * (realSinCoeff f (k + 1) ^ 2 + realSinCoeff (S n) (k + 1) ^ 2) := by
      nlinarith [sq_nonneg (realSinCoeff f (k + 1) + realSinCoeff (S n) (k + 1))]
    have hk : (0 : ℝ) ≤ (k + 1 : ℝ) := by positivity
    calc (k + 1 : ℝ) * ((realCosCoeff f (k + 1) - realCosCoeff (S n) (k + 1)) ^ 2 +
            (realSinCoeff f (k + 1) - realSinCoeff (S n) (k + 1)) ^ 2)
        ≤ (k + 1 : ℝ) * (2 * (realCosCoeff f (k + 1) ^ 2 + realCosCoeff (S n) (k + 1) ^ 2) +
            2 * (realSinCoeff f (k + 1) ^ 2 + realSinCoeff (S n) (k + 1) ^ 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) hk
      _ = 2 * ((k + 1 : ℝ) * (realCosCoeff f (k + 1) ^ 2 + realSinCoeff f (k + 1) ^ 2) +
            (k + 1 : ℝ) * (realCosCoeff (S n) (k + 1) ^ 2 + realSinCoeff (S n) (k + 1) ^ 2)) := by
          ring
  have htr_lim : Filter.Tendsto
      (fun n ↦ (dirichletEnergy (fun z ↦ poissonIntegral f z - poissonIntegral (S n) z)).toReal)
      Filter.atTop (nhds 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hE_lim
    rwa [ENNReal.toReal_zero] at h
  have hnot_eff : ¬ EffectivelyConvergesTo
      (fun n ↦ (dirichletEnergy (fun z ↦ poissonIntegral f z - poissonIntegral (S n) z)).toReal)
      0 := by
    intro ⟨e, he, hconv⟩
    have hshift_energy : ∀ g : C(CircleDomain, ℝ),
        circleDirichletEnergy
          ⇑(g - (⟨fun _ ↦ realCosCoeff g 0 / 2, continuous_const⟩ : C(CircleDomain, ℝ))) =
          circleDirichletEnergy ⇑g := fun g ↦ by
      have hgi : Integrable ⇑g haarAddCircle :=
        g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hci : Integrable (fun _ : CircleDomain ↦ realCosCoeff g 0 / 2) haarAddCircle :=
        integrable_const _
      rw [circleDirichletEnergy_eq_tsum, circleDirichletEnergy_eq_tsum]
      congr 1; refine tsum_congr fun k ↦ ?_
      have hs : ⇑(g - (⟨fun _ ↦ realCosCoeff g 0 / 2, continuous_const⟩ : C(CircleDomain, ℝ))) =
          ⇑g - fun _ ↦ realCosCoeff g 0 / 2 := rfl
      rw [hs, realCosCoeff_sub hgi hci, realSinCoeff_sub hgi hci,
        realCosCoeff_const, realSinCoeff_const, ite_eq_right (Nat.succ_ne_zero k),
        sub_zero, sub_zero]
    -- Triangle inequality for `H^{1/2}` seminorm: `|√α - √(E(P[S n]))| ≤ √(E(P[f] - P[S n]))`.
    have hsqrt_diff : ∀ n,
        |Real.sqrt α - Real.sqrt (dirichletEnergy (poissonIntegral (S n))).toReal| ≤
          Real.sqrt
            (dirichletEnergy (fun z ↦ poissonIntegral f z - poissonIntegral (S n) z)).toReal := by
      intro n
      have hEf_lt : boundaryDirichletEnergy f < ⊤ := hEf ▸ ENNReal.ofReal_lt_top
      have hES_lt : boundaryDirichletEnergy (S n) < ⊤ := by
        rw [show boundaryDirichletEnergy (S n) = circleDirichletEnergy (S n) from rfl,
          ← diskDirichletEnergy_diskPoissonIntegral (S n).continuous]
        exact hES_fin n
      let uf := continuousToHalfSobolev (f - ⟨fun _ ↦ realCosCoeff f 0 / 2, continuous_const⟩)
        (by rw [hshift_energy]; exact hEf_lt)
      let uS := continuousToHalfSobolev
        (S n - ⟨fun _ ↦ realCosCoeff (S n) 0 / 2, continuous_const⟩)
        (by rw [hshift_energy]; exact hES_lt)
      have hmean : ∀ g : C(CircleDomain, ℝ), (hEg : _) →
          ‖continuousToHalfSobolev (g - ⟨fun _ ↦ realCosCoeff g 0 / 2, continuous_const⟩) hEg‖ =
            Real.sqrt (circleDirichletEnergy g).toReal := fun g hEg ↦ by
        have hgi : Integrable ⇑g haarAddCircle :=
          g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hci : Integrable (fun _ : CircleDomain ↦ realCosCoeff g 0 / 2) haarAddCircle :=
          integrable_const _
        set gm : C(CircleDomain, ℝ) := g - ⟨fun _ ↦ realCosCoeff g 0 / 2, continuous_const⟩
        have hsq := CircleHalfSobolev.norm_sq_eq (continuousToHalfSobolev gm hEg)
        have hae := ContinuousMap.coeFn_toLp (E := ℝ) (p := 2) (𝕜 := ℝ)
          (haarAddCircle (T := 2 * Real.pi)) gm
        rw [toLp_continuousToHalfSobolev] at hsq
        rw [realCosCoeff_congr_ae hae, circleDirichletEnergy_congr_ae hae] at hsq
        have hc0 : realCosCoeff gm 0 = 0 := by
          change realCosCoeff (⇑g - fun _ ↦ realCosCoeff g 0 / 2) 0 = 0
          rw [realCosCoeff_sub hgi hci, realCosCoeff_const, ite_eq_left rfl]; ring
        rw [hc0, show circleDirichletEnergy gm = circleDirichletEnergy g from hshift_energy g,
          zero_pow two_ne_zero, zero_div, zero_add] at hsq
        rw [← Real.sqrt_sq (norm_nonneg _), ← hsq]
      have huf : ‖uf‖ = Real.sqrt α := by
        rw [hmean, show circleDirichletEnergy f = ENNReal.ofReal α from hEf,
          ENNReal.toReal_ofReal hpos.le]
      have huS : ‖uS‖ = Real.sqrt (dirichletEnergy (poissonIntegral (S n))).toReal := by
        rw [hmean, ← diskDirichletEnergy_diskPoissonIntegral (S n).continuous]
      have hdiff_u : ‖uf - uS‖ = Real.sqrt
          (dirichletEnergy (fun z ↦ poissonIntegral f z - poissonIntegral (S n) z)).toReal := by
        have hsub_on : Set.EqOn (fun z ↦ poissonIntegral f z - poissonIntegral (S n) z)
            (poissonIntegral (f - S n)) closedUnitDisk :=
          eqOn_diskPoissonIntegral_of_harmonicOnNhd (f := ⇑(f - S n))
            ((harmonicOnNhd_diskPoissonIntegral f.continuous).sub
              (harmonicOnNhd_diskPoissonIntegral (S n).continuous))
            ((continuousOn_diskPoissonIntegral f.continuous).sub
              (continuousOn_diskPoissonIntegral (S n).continuous))
            fun θ ↦ by simp [diskPoissonIntegral_exp]
        have hdeq : dirichletEnergy (fun z ↦ poissonIntegral f z - poissonIntegral (S n) z) =
            circleDirichletEnergy (f - S n) := by
          refine Eq.trans ?_ (diskDirichletEnergy_diskPoissonIntegral (f - S n).continuous)
          change diskDirichletEnergy _ = diskDirichletEnergy _
          rw [diskDirichletEnergy_eq_lintegral, diskDirichletEnergy_eq_lintegral]; congr 1
          refine setLIntegral_congr_fun isOpen_ball.measurableSet fun z hz ↦ ?_
          have hev : (fun w ↦ poissonIntegral f w - poissonIntegral (S n) w) =ᶠ[nhds z]
              poissonIntegral (f - S n) :=
            Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦
              hsub_on (ball_subset_closedBall hw)
          rw [hev.fderiv_eq]
        rw [hdeq]
        have hfi : Integrable ⇑f haarAddCircle :=
          f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hSi : Integrable ⇑(S n) haarAddCircle :=
          (S n).continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        set d : C(CircleDomain, ℝ) := f - S n
        have hd_lt : circleDirichletEnergy ⇑d < ⊤ := hdeq ▸ hfin_diff n
        have heq_sub : uf - uS = continuousToHalfSobolev
            (d - ⟨fun _ ↦ realCosCoeff ⇑d 0 / 2, continuous_const⟩)
            (by rw [hshift_energy d]; exact hd_lt) := by
          apply CircleHalfSobolev.toLp_injective
          rw [CircleHalfSobolev.toLp_sub, toLp_continuousToHalfSobolev,
            toLp_continuousToHalfSobolev, toLp_continuousToHalfSobolev, ← map_sub]
          congr 1; ext θ
          simp only [d, ContinuousMap.sub_apply, ContinuousMap.coe_mk, ContinuousMap.coe_sub,
            realCosCoeff_sub hfi hSi]
          ring
        rw [heq_sub, hmean]; rfl
      rw [← huf, ← huS, ← hdiff_u]
      exact abs_norm_sub_norm_le uf uS
    have hsqrt_eff : EffectivelyConvergesTo
        (fun n ↦ Real.sqrt (dirichletEnergy (poissonIntegral (S n))).toReal) (Real.sqrt α) :=
      ⟨fun M ↦ e (2 * M), he.comp Primrec.nat_double.to_comp, fun M n hn ↦ by
        have hlt := hconv (2 * M) n hn
        rw [zero_sub, abs_neg, abs_of_nonneg ENNReal.toReal_nonneg] at hlt
        refine (hsqrt_diff n).trans_lt ?_
        have hpow : (2 : ℝ) ^ (-((2 * M : ℕ) : ℤ)) = ((2 : ℝ) ^ (-(M : ℤ))) ^ 2 := by
          rw [sq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
        rw [hpow] at hlt
        exact (Real.sqrt_lt_sqrt ENNReal.toReal_nonneg hlt).trans_eq
          (Real.sqrt_sq (by positivity))⟩
    have hsqrt_d1 : IsComputableReal (Real.sqrt α) :=
      IsComputableReal.of_effectivelyConvergesTo hES_comp.sqrt hsqrt_eff
    exact hnd1 (Real.sq_sqrt hpos.le ▸ hsqrt_d1.pow 2)
  exact ⟨α, f, S, hpos, ⟨hs1, hnd1⟩, hf, hmin, isComputableSeq_poissonIntegral hS_seq,
    hfin_diff, htr_lim, hnot_eff⟩

/-- Unconditional intended-domain joint non-vacuity witness for Theorem 3, Corollaries 4 and 5,
Remark 11, and Theorem 6: exhibits a strictly positive non-computable `α ∈ Σ₁ \ Δ₁`, a non-constant
`f_* ∈ C_c(∂𝔻)` with `E̲(f_*) = α` and `f_* ∉ H^{1/2}_c(∂𝔻)`, a strictly decreasing non-computable
upper-bound sequence converging to `E̲(f_*)`, and a non-harmonic extension sequence `Fₙ ∈ M(f_*)`
converging in energy to `E̲(f_*)` whose energies cannot be computable. -/
theorem section6_nonvacuity_witness :
    ∃ (α : ℝ) (f : C(CircleDomain, ℝ)) (hE : boundaryDirichletEnergy f < ⊤)
      (ξ : ℕ → ℝ) (F : ℕ → ℂ → ℝ),
      0 < α ∧ α ∈ Sigma1 \ Delta1 ∧
      IsComputableContinuous f ∧
      minDirichletEnergy f = ENNReal.ofReal α ∧
      ‖continuousToHalfSobolev f hE‖ ∉ Delta1 ∧
      ¬ IsComputableHalfSobolev (continuousToHalfSobolev f hE) ∧
      StrictAnti ξ ∧ Filter.Tendsto ξ Filter.atTop (nhds (minDirichletEnergy f).toReal) ∧
      ¬ IsComputableRealSeq ξ ∧
      (∀ n, F n ∈ admissibleExtensions f) ∧
      (∀ n, dirichletEnergy (F n) = ENNReal.ofReal (α + 1 / (((n + 1 : ℕ) : ℝ) ^ 2))) ∧
      Filter.Tendsto (fun n ↦ (dirichletEnergy (F n)).toReal) Filter.atTop (nhds α) ∧
      ¬ IsComputableRealSeq (fun n ↦ (dirichletEnergy (F n)).toReal) := by
  obtain ⟨α, hpos, hs1, hnd1⟩ := exists_pos_mem_sigma1_not_mem_delta1
  obtain ⟨f, _, hf, hmin, hEf, _, _, _, _⟩ :=
    thm3_exists_computableContinuous_minDirichletEnergy_eq hs1 hpos
  have hE : boundaryDirichletEnergy f < ⊤ := hEf ▸ ENNReal.ofReal_lt_top
  have htr : (minDirichletEnergy f).toReal = α := by rw [hmin, ENNReal.toReal_ofReal hpos.le]
  have hnorm_nd : ‖continuousToHalfSobolev f hE‖ ∉ Delta1 := by
    intro hn
    have ha0 := (isComputableRealSeq_fourierCoeff_of_computableContinuous hf).1.apply 0
    have hsq := CircleHalfSobolev.norm_sq_eq (continuousToHalfSobolev f hE)
    have hae := ContinuousMap.coeFn_toLp (E := ℝ) (p := 2) (𝕜 := ℝ)
      (haarAddCircle (T := 2 * Real.pi)) f
    rw [toLp_continuousToHalfSobolev] at hsq
    rw [realCosCoeff_congr_ae hae, circleDirichletEnergy_congr_ae hae,
      show (circleDirichletEnergy f).toReal = α by
        rw [show circleDirichletEnergy f = boundaryDirichletEnergy f from rfl,
          hEf, ENNReal.toReal_ofReal hpos.le]] at hsq
    have hα_eq : α = ‖continuousToHalfSobolev f hE‖ ^ 2 - fourierCosCoeff f 0 ^ 2 / 4 := by
      change _ = _ - realCosCoeff f 0 ^ 2 / 4; linarith
    exact hnd1 (hα_eq ▸ (hn.pow 2).sub ((ha0.pow 2).div (isComputableReal_rat 4)))
  let ξ : ℕ → ℝ := fun n ↦ α + 1 / (((n + 1 : ℕ) : ℝ))
  have hξ_anti : StrictAnti ξ := fun i j hij ↦ by dsimp [ξ]; gcongr
  have hξ_lim : Filter.Tendsto ξ Filter.atTop (nhds (minDirichletEnergy f).toReal) := by
    rw [htr]
    have h0 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        (Filter.tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)
    simpa [ξ, one_div] using (tendsto_const_nhds (x := α)).add h0
  -- Concrete non-harmonic extensions `F n z = P[f](z) + ((1 - ‖z‖²)/(√2 (n+1)))` in `M(f)`!
  let g₀ : ℂ → ℝ := fun z ↦ (1 - ‖z‖ ^ 2) / Real.sqrt 2
  have hg₀_eq : g₀ = fun z ↦
      (1 - (_root_.Complex.reCLM z ^ 2 + _root_.Complex.imCLM z ^ 2)) / Real.sqrt 2 := by
    ext z; dsimp [g₀]; rw [_root_.Complex.sq_norm, _root_.Complex.normSq_apply]
    simp [sq]
  have hg₀_adm : g₀ ∈ dirichletAdmissibleSet 0 :=
    ⟨by rw [hg₀_eq]; fun_prop, by rw [hg₀_eq]; fun_prop,
      fun θ ↦ by simp [g₀, _root_.Complex.norm_exp_ofReal_mul_I]⟩
  have hg₀_energy : diskDirichletEnergy g₀ = ENNReal.ofReal (1 / 2) := by
    rw [diskDirichletEnergy_eq_polar_fourier hg₀_adm.2.1]
    have hc0 : ∀ r, radialCosCoeff g₀ 0 r = 2 * ((1 - r ^ 2) / Real.sqrt 2) := fun r ↦ by
      have hfn : (fun θ : CircleDomain ↦
          g₀ ((r : ℂ) * ((_root_.AddCircle.homeomorphCircle' θ : Circle) : ℂ))) =
          fun _ ↦ (1 - r ^ 2) / Real.sqrt 2 := by
        ext θ; simp [g₀, Circle.norm_coe, sq_abs]
      simp [radialCosCoeff_eq_realCosCoeff, hfn, realCosCoeff_const]
    have hcn : ∀ m r, radialCosCoeff g₀ (m + 1) r = 0 ∧ radialSinCoeff g₀ (m + 1) r = 0 := by
      intro m r
      have hfn : (fun θ : CircleDomain ↦
          g₀ ((r : ℂ) * ((_root_.AddCircle.homeomorphCircle' θ : Circle) : ℂ))) =
          fun _ ↦ (1 - r ^ 2) / Real.sqrt 2 := by
        ext θ; simp [g₀, Circle.norm_coe, sq_abs]
      simp [radialCosCoeff_eq_realCosCoeff, radialSinCoeff_eq_realSinCoeff, hfn, realCosCoeff_const]
    have hderiv0 : ∀ r, deriv (radialCosCoeff g₀ 0) r = -(4 / Real.sqrt 2) * r := fun r ↦ by
      rw [show radialCosCoeff g₀ 0 = fun s ↦ 2 * ((1 - s ^ 2) / Real.sqrt 2) from funext hc0]
      have hd : HasDerivAt (fun s : ℝ ↦ 2 * ((1 - s ^ 2) / Real.sqrt 2))
          (-(4 / Real.sqrt 2) * r) r := by
        have h1 := ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_pow 2 r)).div_const (Real.sqrt 2)
        exact (h1.const_mul 2).congr_deriv (by push_cast; ring)
      exact hd.deriv
    have hsum0 : ∑' m : ℕ, ((∫⁻ r in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (r * (deriv (radialCosCoeff g₀ (m + 1)) r ^ 2 +
            ((m + 1 : ℝ) / r) ^ 2 * radialCosCoeff g₀ (m + 1) r ^ 2))) +
        (∫⁻ r in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (r * (deriv (radialSinCoeff g₀ (m + 1)) r ^ 2 +
            ((m + 1 : ℝ) / r) ^ 2 * radialSinCoeff g₀ (m + 1) r ^ 2)))) = 0 := by
      refine tsum_eq_zero_iff.mpr fun m ↦ ?_
      have hc' : radialCosCoeff g₀ (m + 1) = fun _ ↦ 0 := funext fun r ↦ (hcn m r).1
      have hs' : radialSinCoeff g₀ (m + 1) = fun _ ↦ 0 := funext fun r ↦ (hcn m r).2
      simp [hc', hs']
    rw [hsum0, mul_zero, add_zero]
    have hint : (∫⁻ r in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (r * deriv (radialCosCoeff g₀ 0) r ^ 2)) = ENNReal.ofReal 2 := by
      have hcongr : ∫⁻ r in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (r * deriv (radialCosCoeff g₀ 0) r ^ 2) =
          ∫⁻ r in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (8 * r ^ 3) := by
        rw [Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
        refine setLIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
        congr 1; rw [hderiv0 r]
        have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
        field_simp; rw [hs2]; ring
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal
          (((by fun_prop : Continuous fun r : ℝ ↦ 8 * r ^ 3).integrableOn_Icc).mono_set
            Set.Ioc_subset_Icc_self)
          ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun r hr ↦ by
            have := hr.1; positivity)),
        ← intervalIntegral.integral_of_le zero_le_one]
      have hftc : (∫ r in (0 : ℝ)..1, 8 * r ^ 3) = 2 * (1 : ℝ) ^ 4 - 2 * (0 : ℝ) ^ 4 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun r _ ↦ ((hasDerivAt_pow 4 r).const_mul 2).congr_deriv (by push_cast; ring))
          ((by fun_prop : Continuous fun r : ℝ ↦ 8 * r ^ 3).intervalIntegrable 0 1)
      rw [hftc]; norm_num
    rw [hint, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  let F : ℕ → ℂ → ℝ := fun n z ↦
    poissonIntegral f z + (1 / (((n + 1 : ℕ) : ℝ))) * (1 - ‖z‖ ^ 2)
  have hF_adm : ∀ n, F n ∈ admissibleExtensions f := fun n ↦ by
    have hpoly : (fun z : ℂ ↦ (1 / (((n + 1 : ℕ) : ℝ))) * (1 - ‖z‖ ^ 2)) = fun z ↦
        (1 / (((n + 1 : ℕ) : ℝ))) *
          (1 - (_root_.Complex.reCLM z ^ 2 + _root_.Complex.imCLM z ^ 2)) := by
      ext z; rw [_root_.Complex.sq_norm, _root_.Complex.normSq_apply]; simp [sq]
    exact ⟨(continuousOn_diskPoissonIntegral f.continuous).add (by rw [hpoly]; fun_prop),
      (contDiffOn_diskPoissonIntegral f.continuous 1).add (by rw [hpoly]; fun_prop),
      fun θ ↦ by simp [F, diskPoissonIntegral_exp, _root_.Complex.norm_exp_ofReal_mul_I]⟩
  have hF_energy : ∀ n, dirichletEnergy (F n) =
      ENNReal.ofReal (α + 1 / (((n + 1 : ℕ) : ℝ) ^ 2)) := fun n ↦ by
    set s := (1 / (((n + 1 : ℕ) : ℝ)))
    let gn : ℂ → ℝ := fun z ↦ s * (1 - ‖z‖ ^ 2)
    have hgn_eq : gn = fun z ↦ (s * Real.sqrt 2) * g₀ z := by
      ext z; dsimp [gn, g₀]
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      field_simp
    have hgn_adm : gn ∈ dirichletAdmissibleSet 0 :=
      ⟨by rw [hgn_eq]; exact continuousOn_const.mul hg₀_adm.1,
        by rw [hgn_eq]; exact contDiffOn_const.mul hg₀_adm.2.1,
        fun θ ↦ by simp [gn, _root_.Complex.norm_exp_ofReal_mul_I]⟩
    have hgn_E : diskDirichletEnergy gn = ENNReal.ofReal (s ^ 2) := by
      rw [hgn_eq, diskDirichletEnergy_eq_lintegral]
      have hfd : ∀ z ∈ unitDisk,
          ENNReal.ofReal (‖fderiv ℝ (fun w ↦ (s * Real.sqrt 2) * g₀ w) z‖ ^ 2) =
            ENNReal.ofReal (2 * s ^ 2) * ENNReal.ofReal (‖fderiv ℝ g₀ z‖ ^ 2) := fun z hz ↦ by
        have hdg : DifferentiableAt ℝ g₀ z :=
          (hg₀_adm.2.1.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hz)
        rw [show (fun w ↦ (s * Real.sqrt 2) * g₀ w) = (s * Real.sqrt 2) • g₀ from rfl,
          fderiv_const_smul hdg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow,
          Real.sq_sqrt two_pos.le, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * s ^ 2)]
        congr 1; ring
      have hmeas_g₀ : AEMeasurable
          (fun z : ℂ ↦ ENNReal.ofReal (‖fderiv ℝ g₀ z‖ ^ 2)) (volume.restrict unitDisk) :=
        (((hg₀_adm.2.1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).norm.pow 2 |>
          ENNReal.continuous_ofReal.comp_continuousOn).aemeasurable isOpen_ball.measurableSet)
      rw [setLIntegral_congr_fun isOpen_ball.measurableSet hfd,
        lintegral_const_mul'' _ hmeas_g₀,
        ← mul_assoc, mul_comm (ENNReal.ofReal (2 * Real.pi)⁻¹), mul_assoc]
      rw [← diskDirichletEnergy_eq_lintegral, hg₀_energy,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * s ^ 2)]
      congr 1; ring
    have horth := diskDirichletEnergy_add_of_eq_zero_on_sphere f.continuous hgn_adm
    have hmin' : minDiskDirichletEnergy f = ENNReal.ofReal α := hmin
    rw [← (minDiskDirichletEnergy_eq f.continuous).1, hmin', hgn_E,
      ← ENNReal.ofReal_add hpos.le (sq_nonneg s)] at horth
    simpa [F, gn, s, div_pow] using horth
  have hF_lim : Filter.Tendsto (fun n ↦ (dirichletEnergy (F n)).toReal) Filter.atTop (nhds α) := by
    have heq : (fun n ↦ (dirichletEnergy (F n)).toReal) =
        fun n ↦ α + 1 / (((n + 1 : ℕ) : ℝ) ^ 2) := funext fun n ↦ by
      rw [hF_energy n, ENNReal.toReal_ofReal (by positivity)]
    rw [heq]
    have h0 : Filter.Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹) ^ 2) Filter.atTop (nhds 0) := by
      simpa using ((tendsto_inv_atTop_zero.comp
        (Filter.tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)).pow 2)
    simpa [one_div, inv_pow] using (tendsto_const_nhds (x := α)).add h0
  exact ⟨α, f, hE, ξ, F, hpos, ⟨hs1, hnd1⟩, hf, hmin, hnorm_nd,
    fun hH ↦ hnorm_nd (halfSobolevCircleComputability.isComputableReal_norm hH),
    hξ_anti, hξ_lim, no_computable_decreasing_seq_to_minDirichletEnergy hf hE (htr.symm ▸ hnd1)
      hξ_anti.antitone hξ_lim,
    hF_adm, hF_energy, hF_lim,
    thm6_no_computable_energy_minimizing_sequence ⟨hs1, hnd1⟩ hpos hmin hF_adm
      (fun n ↦ by rw [hF_energy n]; exact ENNReal.ofReal_lt_top) hF_lim⟩

end

end Papers.arxiv_2601_06954
