module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jishnu Mahmud, Rebekah Herrman,
   "Moment-Structured Block Encodings of Periodic Finite-Difference Operators", arXiv:2607.11596
   (v1), https://arxiv.org/abs/2607.11596v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11596.FourierDiagonalization
public import Papers.arxiv_2607_11596.BlockEncoding

/-!
# Fourier Success Probability, Operator-Norm Chain, and Safe-Band Bounds

Formalization of Sections 5.2, 5.3, and 6 of Mahmud and Herrman (`arXiv:2607.11596v1`):

- **Theorem 5.3** (`thm:success-closedform`, Eq. `eq:succ-closedform`): Fourier closed-form
  post-selection probability `stencilCLM_norm_sq_eq_sum_fourierCoeff` and
  `postSelectProb_shiftLCU_eq_sum_fourier`.
- **Proposition 5.4** (`prop:opnorm`, Eq. `eq:opnorm-chain`): full operator-norm and
  subnormalization chain
  $\|A_h\|_{\mathrm{op}} = \max_{\theta \in \Theta_N} |\widehat{H}(\theta)| \le
  \|\widehat{H}\|_\infty \le \lambda$ via `opNorm_stencilCLM_eq_sup_brillouin`,
  `brillouinBoxRep`, `opNorm_stencilCLM_le_symbolSupNorm`, and `opNorm_stencilCLM_chain`.
- **Definition 6.1** (`def:safe-band`): flat-torus distance `torusDist`, symbol zero set
  `symbolZeroSet`, distance to the zero set `torusDistToZeroSet`, safe band `safeBand`
  ($\Omega_\delta$), and safe-band spectral mass `safeBandSpectralMass` ($\eta_\delta(\ket{v})$).
- **Lemma 6.2** (`lem:symbol-lower`, Eqs. `eq:ellipticity`, `eq:rho-cstar`,
  `eq:symbol-lower-piecewise`, `eq:symbol-lower-uniform`): ellipticity constant `ellipticityConst`
  ($\kappa_m$), remainder constant `symbolRemainderConst` ($B$), safe-band radius
  `safeBandRadius` ($\rho$), outer symbol minimum `outerSymbolMin` ($c_\star > 0$), and
  uniform safe-band symbol floor `safeBandFloor` ($g_m(\delta)$).
- **Theorem 6.3 & Section 6.3** (`thm:safe-band`, Eqs. `eq:safe-band-bound`,
  `eq:safe-band-smalldelta`, and input-class sharpness): safe-band post-selection success bounds
  `postSelectProb_shiftLCU_ge_safeBand` and `postSelectProb_shiftLCU_ge_safeBand_smallDelta`,
  discrete safe-band minimum `discreteSafeBandSymbolMin` ($m_N(\delta)$), exact attainment
  `exists_input_attaining_discreteMin`, and infimum characterization
  `sInf_postSelectProb_shiftLCU_eq_discreteMin`.
-/

public section

namespace Papers.arxiv_2607_11596

open Finset

section FourierClosedForm

/-- Fourier coefficients of $A_h v$ multiply by the Fourier symbol $\widehat{H}(\theta_k)$:
$\langle \chi_{\theta_k}, A_h v \rangle = \widehat{H}(\theta_k) \langle \chi_{\theta_k}, v \rangle$.
-/
theorem fourierCoeff_stencilCLM (d N : ℕ) [NeZero N] (S : ShiftStencil d)
    (v : SystemSpace d N) (k : Fin d → ZMod N) :
    fourierCoeff d N (stencilCLM d N S v) k =
      fourierSymbol S (brillouinFreq N k) * fourierCoeff d N v k := by
  rw [fourierCoeff_def, stencilCLM_spectral_decomp d N S, inner_sum, Finset.sum_eq_single k]
  · rw [inner_smul_right, inner_fourierBasisVec]; simp
  · intro k' _ hk'
    rw [inner_smul_right, inner_fourierBasisVec,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm hk')), mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ k) hnot

/-- **Theorem 5.3** (`thm:success-closedform`, norm identity):
$\|A_h \ket{v}\|_2^2 = \sum_{k \in \mathbb{Z}_N^d} |\widehat{H}(\theta_k)|^2
|\tilde{v}(\theta_k)|^2$. -/
theorem stencilCLM_norm_sq_eq_sum_fourierCoeff (d N : ℕ) [NeZero N] (S : ShiftStencil d)
    (v : SystemSpace d N) :
    ‖stencilCLM d N S v‖ ^ 2 =
      ∑ k : Fin d → ZMod N,
        ‖fourierSymbol S (brillouinFreq N k)‖ ^ 2 * ‖fourierCoeff d N v k‖ ^ 2 := by
  rw [← sum_norm_sq_fourierCoeff d N (stencilCLM d N S v)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fourierCoeff_stencilCLM, norm_mul, mul_pow]

/-- **Theorem 5.3** (`thm:success-closedform`, Eq. `eq:succ-closedform`): closed-form
post-selection probability
$$p_{\mathrm{succ}}(\ket{v}) = \frac{1}{\lambda^2} \sum_{k \in \mathbb{Z}_N^d}
|\widehat{H}(\theta_k)|^2 |\tilde{v}(\theta_k)|^2.$$ -/
theorem postSelectProb_shiftLCU_eq_sum_fourier (d N : ℕ) [NeZero N] (S : ShiftStencil d)
    (hlam : 0 < subnormalization S) (v : SystemSpace d N) :
    postSelectProb (ancillaQubits S) d N (shiftLCUUnitary d N S hlam) v =
      (1 / (subnormalization S) ^ 2) *
        ∑ k : Fin d → ZMod N,
          ‖fourierSymbol S (brillouinFreq N k)‖ ^ 2 * ‖fourierCoeff d N v k‖ ^ 2 := by
  rw [postSelectProb_shiftLCU_eq_norm_sq d N S, stencilCLM_norm_sq_eq_sum_fourierCoeff d N S,
    one_div_mul_eq_div]

end FourierClosedForm

section OperatorNormChain

/-- **Proposition 5.4** (`prop:opnorm`, discrete spectral characterization):
$\|A_h\|_{\mathrm{op}} = \max_{\theta \in \Theta_N} |\widehat{H}(\theta)|$. -/
theorem opNorm_stencilCLM_eq_sup_brillouin (d N : ℕ) [NeZero N] (S : ShiftStencil d) :
    ‖stencilCLM d N S‖ =
      sSup (Set.range fun k : Fin d → ZMod N ↦ ‖fourierSymbol S (brillouinFreq N k)‖) := by
  let s := Set.range fun k : Fin d → ZMod N ↦ ‖fourierSymbol S (brillouinFreq N k)‖
  have hne : s.Nonempty := ⟨‖fourierSymbol S (brillouinFreq N 0)‖, ⟨0, rfl⟩⟩
  have hbdd : BddAbove s := (Set.finite_range _).bddAbove
  have hs_nonneg : 0 ≤ sSup s := (norm_nonneg _).trans (le_csSup hbdd ⟨0, rfl⟩)
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound (stencilCLM d N S) hs_nonneg fun v ↦ ?_
    have hsq : ‖stencilCLM d N S v‖ ^ 2 ≤ (sSup s * ‖v‖) ^ 2 := by
      calc ‖stencilCLM d N S v‖ ^ 2
          = ∑ k : Fin d → ZMod N,
              ‖fourierSymbol S (brillouinFreq N k)‖ ^ 2 * ‖fourierCoeff d N v k‖ ^ 2 :=
            stencilCLM_norm_sq_eq_sum_fourierCoeff d N S v
        _ ≤ ∑ k : Fin d → ZMod N, sSup s ^ 2 * ‖fourierCoeff d N v k‖ ^ 2 := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hk_sq : ‖fourierSymbol S (brillouinFreq N k)‖ ^ 2 ≤ sSup s ^ 2 :=
              sq_le_sq.mpr (by
                rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hs_nonneg]
                exact le_csSup hbdd ⟨k, rfl⟩)
            exact mul_le_mul_of_nonneg_right hk_sq (sq_nonneg _)
        _ = sSup s ^ 2 * ∑ k : Fin d → ZMod N, ‖fourierCoeff d N v k‖ ^ 2 := by
            rw [← Finset.mul_sum]
        _ = (sSup s * ‖v‖) ^ 2 := by rw [sum_norm_sq_fourierCoeff, mul_pow]
    nlinarith [norm_nonneg (stencilCLM d N S v), mul_nonneg hs_nonneg (norm_nonneg v)]
  · refine csSup_le hne ?_
    rintro _ ⟨k, rfl⟩
    have hv : ‖fourierBasisVec d N k‖ = 1 := norm_fourierBasisVec k
    calc ‖fourierSymbol S (brillouinFreq N k)‖
        = ‖fourierSymbol S (brillouinFreq N k) • fourierBasisVec d N k‖ := by
          rw [norm_smul, hv, mul_one]
      _ = ‖stencilCLM d N S (fourierBasisVec d N k)‖ := by rw [stencilCLM_fourierBasisVec]
      _ ≤ ‖stencilCLM d N S‖ * ‖fourierBasisVec d N k‖ := (stencilCLM d N S).le_opNorm _
      _ = ‖stencilCLM d N S‖ := by rw [hv, mul_one]

/-- Principal Brillouin zone box $[-\pi, \pi]^d \subset \mathbb{R}^d$. -/
noncomputable def piBox (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-Real.pi) Real.pi)

private lemma zero_mem_piBox (d : ℕ) : (0 : Fin d → ℝ) ∈ piBox d :=
  fun _ _ ↦ ⟨neg_nonpos.mpr Real.pi_nonneg, Real.pi_nonneg⟩

private lemma norm_fourierSymbol_le_symbolSupNorm_of_mem_piBox {d : ℕ} (S : ShiftStencil d)
    {θ : Fin d → ℝ} (hθ : θ ∈ piBox d) :
    ‖fourierSymbol S θ‖ ≤ symbolSupNorm S :=
  norm_fourierSymbol_le_symbolSupNorm_of_mem_box S fun i ↦ hθ i (Set.mem_univ i)

/-- Principal-box representative in $[-\pi, \pi]^d$ of a discrete Brillouin frequency
$\theta_k = \frac{2\pi}{N} k$, wrapping coordinates in $(\pi, 2\pi)$ by subtracting $2\pi$. -/
noncomputable def brillouinBoxRep {d : ℕ} (N : ℕ) (k : Fin d → ZMod N) (i : Fin d) : ℝ :=
  if brillouinFreq N k i ≤ Real.pi then brillouinFreq N k i
  else brillouinFreq N k i - 2 * Real.pi

/-- Definitional formula for `brillouinBoxRep`. -/
theorem brillouinBoxRep_def {d : ℕ} (N : ℕ) (k : Fin d → ZMod N) (i : Fin d) :
    brillouinBoxRep N k i =
      if brillouinFreq N k i ≤ Real.pi then brillouinFreq N k i
      else brillouinFreq N k i - 2 * Real.pi := by rfl

/-- Every wrapped Brillouin frequency `brillouinBoxRep N k` lies in $[-\pi, \pi]^d$. -/
theorem brillouinBoxRep_mem_piBox {d : ℕ} (N : ℕ) [NeZero N] (k : Fin d → ZMod N) :
    brillouinBoxRep N k ∈ piBox d := by
  intro i _
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hk_nonneg : (0 : ℝ) ≤ ((k i).val : ℝ) := Nat.cast_nonneg _
  have hk_lt : ((k i).val : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (ZMod.val_lt (k i))
  have hfreq_nonneg : 0 ≤ brillouinFreq N k i := by rw [brillouinFreq_def]; positivity
  have hfreq_lt : brillouinFreq N k i < 2 * Real.pi := by
    rw [brillouinFreq_def, div_lt_iff₀ hN_pos]; nlinarith [Real.pi_pos]
  unfold brillouinBoxRep
  split_ifs with hle
  · exact ⟨by linarith [Real.pi_pos], hle⟩
  · exact ⟨by linarith, by linarith [Real.pi_pos]⟩

/-- By $2\pi\mathbb{Z}^d$-periodicity, the Fourier symbol takes the same value at
`brillouinBoxRep N k` and at `brillouinFreq N k`. -/
theorem fourierSymbol_brillouinBoxRep {d : ℕ} (N : ℕ) (S : ShiftStencil d)
    (k : Fin d → ZMod N) :
    fourierSymbol S (brillouinBoxRep N k) = fourierSymbol S (brillouinFreq N k) := by
  let q : Fin d → ℤ := fun i ↦ if brillouinFreq N k i ≤ Real.pi then 0 else -1
  have hshift : brillouinBoxRep N k =
      fun i ↦ brillouinFreq N k i + 2 * Real.pi * (q i : ℝ) := by
    ext i; dsimp only [brillouinBoxRep, q]; split_ifs <;> ring
  rw [hshift]
  exact fourierSymbol_periodic S (brillouinFreq N k) q

/-- **Proposition 5.4** (`prop:opnorm`, discrete-to-continuous bound):
$\|A_h\|_{\mathrm{op}} \le \|\widehat{H}\|_\infty$. -/
theorem opNorm_stencilCLM_le_symbolSupNorm (d N : ℕ) [NeZero N] (S : ShiftStencil d) :
    ‖stencilCLM d N S‖ ≤ symbolSupNorm S := by
  rw [opNorm_stencilCLM_eq_sup_brillouin]
  refine csSup_le ⟨‖fourierSymbol S (brillouinFreq N 0)‖, ⟨0, rfl⟩⟩ ?_
  rintro _ ⟨k, rfl⟩
  dsimp only
  rw [← fourierSymbol_brillouinBoxRep N S k]
  exact norm_fourierSymbol_le_symbolSupNorm_of_mem_piBox S (brillouinBoxRep_mem_piBox N k)

/-- **Proposition 5.4** (`prop:opnorm`, Eq. `eq:opnorm-chain`): full operator-norm and
subnormalization chain
$$\|A_h\|_{\mathrm{op}} = \max_{\theta \in \Theta_N} |\widehat{H}(\theta)| \le
\|\widehat{H}\|_\infty \le \lambda.$$ -/
theorem opNorm_stencilCLM_chain (d N : ℕ) [NeZero N] (S : ShiftStencil d) :
    ‖stencilCLM d N S‖ =
      sSup (Set.range fun k : Fin d → ZMod N ↦ ‖fourierSymbol S (brillouinFreq N k)‖) ∧
    sSup (Set.range fun k : Fin d → ZMod N ↦ ‖fourierSymbol S (brillouinFreq N k)‖) ≤
      symbolSupNorm S ∧
    symbolSupNorm S ≤ subnormalization S :=
  ⟨opNorm_stencilCLM_eq_sup_brillouin d N S,
    (opNorm_stencilCLM_eq_sup_brillouin d N S).symm.trans_le
      (opNorm_stencilCLM_le_symbolSupNorm d N S),
    symbolSupNorm_le_subnormalization S⟩

end OperatorNormChain

section SafeBandDefs

/-- Flat-torus distance $\mathrm{dist}_{\mathbb{T}}(\theta, \zeta) :=
\inf_{k \in \mathbb{Z}^d} \|\theta - \zeta + 2\pi k\|_2$ on $\mathbb{R}^d / 2\pi \mathbb{Z}^d$
(`def:safe-band`). -/
noncomputable def torusDist {d : ℕ} (θ ζ : Fin d → ℝ) : ℝ :=
  sInf (Set.range fun k : Fin d → ℤ ↦
    ‖WithLp.toLp 2 (fun i ↦ θ i - ζ i + 2 * Real.pi * (k i : ℝ))‖)

/-- `torusDist` is always nonnegative. -/
theorem torusDist_nonneg {d : ℕ} (θ ζ : Fin d → ℝ) : 0 ≤ torusDist θ ζ :=
  Real.sInf_nonneg fun _ ⟨_, hk⟩ ↦ hk ▸ norm_nonneg _

/-- Flat-torus distance is bounded above by Euclidean distance:
$\mathrm{dist}_{\mathbb{T}}(\theta, \zeta) \le \|\theta - \zeta\|_2$. -/
theorem torusDist_le_euclid {d : ℕ} (θ ζ : Fin d → ℝ) :
    torusDist θ ζ ≤ ‖WithLp.toLp 2 (θ - ζ)‖ := by
  refine csInf_le ⟨0, fun _ ⟨_, hk⟩ ↦ hk ▸ norm_nonneg _⟩ ⟨0, ?_⟩
  dsimp only
  have hfun : (fun i : Fin d ↦ θ i - ζ i + 2 * Real.pi * ((0 : Fin d → ℤ) i : ℝ)) = θ - ζ := by
    ext i; simp
  rw [hfun]

/-- On the principal box $[-\pi, \pi]^d$, the flat-torus distance to the origin agrees with the
Euclidean norm: $\mathrm{dist}_{\mathbb{T}}(\theta, 0) = \|\theta\|_2$. -/
theorem torusDist_zero_eq_euclid_of_mem_piBox {d : ℕ} {θ : Fin d → ℝ} (hθ : θ ∈ piBox d) :
    torusDist θ 0 = ‖WithLp.toLp 2 θ‖ := by
  refine le_antisymm (by simpa using torusDist_le_euclid θ 0) ?_
  refine le_csInf ⟨‖WithLp.toLp 2 θ‖, ⟨0, by simp⟩⟩ ?_
  rintro _ ⟨k, rfl⟩
  simp only [PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  have hi : -Real.pi ≤ θ i ∧ θ i ≤ Real.pi := hθ i (Set.mem_univ i)
  simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs, sq_abs]
  have habs : |θ i| ≤ |θ i + 2 * Real.pi * (k i : ℝ)| := by
    rcases lt_trichotomy (k i) 0 with hneg | hzero | hpos
    · have hk1 : (k i : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      have hstep : 2 * Real.pi * (k i : ℝ) ≤ -2 * Real.pi := by nlinarith [Real.pi_pos]
      have hrhs : |θ i + 2 * Real.pi * (k i : ℝ)| = -(θ i + 2 * Real.pi * (k i : ℝ)) :=
        abs_of_nonpos (by linarith)
      rw [hrhs, abs_le]; constructor <;> linarith
    · simp [hzero]
    · have hk1 : (1 : ℝ) ≤ (k i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hpos
      have hstep : 2 * Real.pi ≤ 2 * Real.pi * (k i : ℝ) := by nlinarith [Real.pi_pos]
      have hrhs : |θ i + 2 * Real.pi * (k i : ℝ)| = θ i + 2 * Real.pi * (k i : ℝ) :=
        abs_of_nonneg (by linarith)
      rw [hrhs, abs_le]; constructor <;> linarith
  exact sq_le_sq.mpr habs

/-- Symbol zero set $Z := \{\theta \in [-\pi, \pi]^d : \widehat{H}(\theta) = 0\}$
(`def:safe-band`). -/
def symbolZeroSet {d : ℕ} (S : ShiftStencil d) : Set (Fin d → ℝ) :=
  {θ ∈ piBox d | fourierSymbol S θ = 0}

/-- Flat-torus distance $\mathrm{dist}_2(\theta, Z) :=
\inf_{\zeta \in Z} \mathrm{dist}_{\mathbb{T}}(\theta, \zeta)$ from $\theta$ to the symbol
zero set $Z$ (`def:safe-band`). -/
noncomputable def torusDistToZeroSet {d : ℕ} (S : ShiftStencil d) (θ : Fin d → ℝ) : ℝ :=
  sInf (torusDist θ '' symbolZeroSet S)

/-- When the origin is the unique zero in $[-\pi, \pi]^d$ ($Z = \{0\}$),
$\mathrm{dist}_2(\theta, Z) = \|\theta\|_2$ for all $\theta \in [-\pi, \pi]^d$. -/
theorem torusDistToZeroSet_eq_euclid_of_zeroSet_eq_singleton {d : ℕ} (S : ShiftStencil d)
    (hZ : symbolZeroSet S = {0}) {θ : Fin d → ℝ} (hθ : θ ∈ piBox d) :
    torusDistToZeroSet S θ = ‖WithLp.toLp 2 θ‖ := by
  rw [show torusDistToZeroSet S θ = sInf (torusDist θ '' symbolZeroSet S) from rfl, hZ,
    Set.image_singleton, csInf_singleton, torusDist_zero_eq_euclid_of_mem_piBox hθ]

/-- Safe band $\Omega_\delta := \{\theta \in [-\pi, \pi]^d : \mathrm{dist}_2(\theta, Z) \ge
\delta\}$ at margin $\delta$ (`def:safe-band`). -/
def safeBand {d : ℕ} (S : ShiftStencil d) (δ : ℝ) : Set (Fin d → ℝ) :=
  {θ ∈ piBox d | δ ≤ torusDistToZeroSet S θ}

/-- Safe-band spectral mass $\eta_\delta(\ket{v}) := \sum_{\theta_k \in \Theta_N \cap \Omega_\delta}
|\tilde{v}(\theta_k)|^2$ (`def:safe-band`). -/
noncomputable def safeBandSpectralMass (d N : ℕ) [NeZero N] (S : ShiftStencil d)
    (δ : ℝ) (v : SystemSpace d N) : ℝ :=
  by classical exact ∑ k : Fin d → ZMod N,
    if brillouinBoxRep N k ∈ safeBand S δ then ‖fourierCoeff d N v k‖ ^ 2 else 0

/-- Safe-band spectral mass is always nonnegative. -/
theorem safeBandSpectralMass_nonneg (d N : ℕ) [NeZero N] (S : ShiftStencil d)
    (δ : ℝ) (v : SystemSpace d N) :
    0 ≤ safeBandSpectralMass d N S δ v := by
  classical
  change 0 ≤ ∑ k : Fin d → ZMod N,
    if brillouinBoxRep N k ∈ safeBand S δ then ‖fourierCoeff d N v k‖ ^ 2 else 0
  refine Finset.sum_nonneg fun k _ ↦ ?_
  split_ifs <;> positivity

/-- Safe-band spectral mass is bounded above by $\|v\|_2^2$: $\eta_\delta(\ket{v}) \le \|v\|_2^2$
(`def:safe-band`). -/
theorem safeBandSpectralMass_le_norm_sq (d N : ℕ) [NeZero N] (S : ShiftStencil d)
    (δ : ℝ) (v : SystemSpace d N) :
    safeBandSpectralMass d N S δ v ≤ ‖v‖ ^ 2 := by
  classical
  change (∑ k : Fin d → ZMod N,
    if brillouinBoxRep N k ∈ safeBand S δ then ‖fourierCoeff d N v k‖ ^ 2 else 0) ≤ ‖v‖ ^ 2
  rw [← sum_norm_sq_fourierCoeff d N v]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

end SafeBandDefs

section SymbolLowerBound

/-- Ellipticity constant $\kappa_m := \inf_{\|\xi\|_2 = 1} |P_m(\xi)|$ of the homogeneous
order-$m$ moment polynomial (`eq:ellipticity`). -/
noncomputable def ellipticityConst {d : ℕ} (S : ShiftStencil d) (m : ℕ) : ℝ :=
  sInf (Set.range fun ξ : Metric.sphere (WithLp.toLp 2 (0 : Fin d → ℝ)) 1 ↦
    ‖momentPoly S m ξ.1.ofLp‖)

/-- `ellipticityConst` is always nonnegative. -/
theorem ellipticityConst_nonneg {d : ℕ} (S : ShiftStencil d) (m : ℕ) :
    0 ≤ ellipticityConst S m :=
  Real.sInf_nonneg fun _ ⟨_, hξ⟩ ↦ hξ ▸ norm_nonneg _

/-- Degree-$m$ homogeneity lower bound $|P_m(\theta)| \ge \kappa_m \|\theta\|_2^m$ for $m \ge 1$
(`eq:ellipticity`). -/
theorem ellipticityConst_mul_norm_pow_le_momentPoly {d : ℕ} (S : ShiftStencil d)
    {m : ℕ} (hm1 : 1 ≤ m) (θ : Fin d → ℝ) :
    ellipticityConst S m * ‖WithLp.toLp 2 θ‖ ^ m ≤ ‖momentPoly S m θ‖ := by
  let r : ℝ := ‖WithLp.toLp 2 θ‖
  by_cases hr : r = 0
  · change ellipticityConst S m * r ^ m ≤ ‖momentPoly S m θ‖
    rw [hr, zero_pow (by omega), mul_zero]; exact norm_nonneg _
  · have hr_pos : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr)
    let ξ : Fin d → ℝ := r⁻¹ • θ
    have hξ_mem : WithLp.toLp 2 ξ ∈ Metric.sphere (WithLp.toLp 2 (0 : Fin d → ℝ)) 1 := by
      have hvec : WithLp.toLp 2 ξ = r⁻¹ • WithLp.toLp 2 θ := by ext i; rfl
      have h0 : WithLp.toLp 2 (0 : Fin d → ℝ) = (0 : PiLp 2 (fun _ : Fin d ↦ ℝ)) := by ext i; rfl
      rw [Metric.mem_sphere, h0, dist_zero_right, hvec, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
      exact inv_mul_cancel₀ hr
    have hκ_le : ellipticityConst S m ≤ ‖momentPoly S m ξ‖ :=
      csInf_le ⟨0, fun _ ⟨u, hu⟩ ↦ hu ▸ norm_nonneg _⟩ ⟨⟨WithLp.toLp 2 ξ, hξ_mem⟩, rfl⟩
    have hθ_eq : θ = r • ξ := by
      ext i; simp only [ξ, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hr, one_mul]
    have hhom : ‖momentPoly S m θ‖ = r ^ m * ‖momentPoly S m ξ‖ := by
      conv_lhs => rw [hθ_eq]
      rw [momentPoly_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    change ellipticityConst S m * r ^ m ≤ ‖momentPoly S m θ‖
    rw [hhom, mul_comm]
    exact mul_le_mul_of_nonneg_left hκ_le (pow_nonneg hr_pos.le m)

/-- Taylor remainder constant $B := \frac{1}{(m+1)!} \sum_{t \in T} |c_t| \|t\|_2^{m+1}$
(`lem:symbol-lower`). -/
noncomputable def symbolRemainderConst {d : ℕ} (S : ShiftStencil d) (m : ℕ) : ℝ :=
  (1 / ((m + 1).factorial : ℝ)) *
    ∑ t ∈ S.offsets, ‖S.coeff t‖ * ‖WithLp.toLp 2 (fun i ↦ (t i : ℝ))‖ ^ (m + 1)

/-- `symbolRemainderConst` is always nonnegative. -/
theorem symbolRemainderConst_nonneg {d : ℕ} (S : ShiftStencil d) (m : ℕ) :
    0 ≤ symbolRemainderConst S m := by
  change 0 ≤ (1 / ((m + 1).factorial : ℝ)) *
    ∑ t ∈ S.offsets, ‖S.coeff t‖ * ‖WithLp.toLp 2 (fun i ↦ (t i : ℝ))‖ ^ (m + 1)
  positivity

/-- Leading-order Taylor error bound written with `symbolRemainderConst`:
$|\widehat{H}(\theta) - (-i)^m P_m(\theta)| \le B \|\theta\|_2^{m+1}$. -/
theorem norm_fourierSymbol_sub_momentPoly_le_const {d m : ℕ} (S : ShiftStencil d)
    (hm : HasMomentOrder S m) (θ : Fin d → ℝ) :
    ‖fourierSymbol S θ - (-Complex.I) ^ m * momentPoly S m θ‖ ≤
      symbolRemainderConst S m * ‖WithLp.toLp 2 θ‖ ^ (m + 1) := by
  refine (norm_fourierSymbol_sub_momentPoly_le S hm θ).trans_eq ?_
  rw [symbolRemainderConst, div_eq_mul_one_div]; ring

/-- Inner neighborhood radius $\rho := \min\{\pi, \kappa_m / (2B)\}$ (set to $\pi$ when $B = 0$)
in `lem:symbol-lower` (`eq:rho-cstar`). -/
noncomputable def safeBandRadius {d : ℕ} (S : ShiftStencil d) (m : ℕ) : ℝ :=
  if symbolRemainderConst S m = 0 then Real.pi
  else min Real.pi (ellipticityConst S m / (2 * symbolRemainderConst S m))

/-- `safeBandRadius` never exceeds $\pi$. -/
theorem safeBandRadius_le_pi {d : ℕ} (S : ShiftStencil d) (m : ℕ) :
    safeBandRadius S m ≤ Real.pi := by
  rw [show safeBandRadius S m =
    if symbolRemainderConst S m = 0 then Real.pi
    else min Real.pi (ellipticityConst S m / (2 * symbolRemainderConst S m)) from rfl]
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- For an elliptic stencil ($\kappa_m > 0$), `safeBandRadius` is strictly positive. -/
theorem safeBandRadius_pos {d : ℕ} (S : ShiftStencil d) (m : ℕ)
    (hκ : 0 < ellipticityConst S m) :
    0 < safeBandRadius S m := by
  unfold safeBandRadius; split_ifs with hB
  · exact Real.pi_pos
  · have hB_pos : 0 < symbolRemainderConst S m :=
      lt_of_le_of_ne (symbolRemainderConst_nonneg S m) (Ne.symm hB)
    exact lt_min Real.pi_pos (div_pos hκ (by positivity))

private lemma symbolRemainderConst_mul_le_half_ellipticity {d : ℕ} (S : ShiftStencil d) (m : ℕ)
    (hκ : 0 < ellipticityConst S m) {r : ℝ} (hr : r ≤ safeBandRadius S m) :
    symbolRemainderConst S m * r ≤ ellipticityConst S m / 2 := by
  unfold safeBandRadius at hr; split_ifs at hr with hB
  · rw [hB, zero_mul]; linarith
  · have hB_pos : 0 < symbolRemainderConst S m :=
      lt_of_le_of_ne (symbolRemainderConst_nonneg S m) (Ne.symm hB)
    have hr' : r ≤ ellipticityConst S m / (2 * symbolRemainderConst S m) :=
      hr.trans (min_le_right _ _)
    calc symbolRemainderConst S m * r
        ≤ symbolRemainderConst S m * (ellipticityConst S m / (2 * symbolRemainderConst S m)) :=
          mul_le_mul_of_nonneg_left hr' hB_pos.le
      _ = ellipticityConst S m / 2 := by field_simp [hB]

/-- Outer symbol minimum $c_\star := \inf_{\theta \in [-\pi,\pi]^d,\, \|\theta\|_2 \ge \rho}
|\widehat{H}(\theta)|$ (`eq:rho-cstar`). -/
noncomputable def outerSymbolMin {d : ℕ} (S : ShiftStencil d) (m : ℕ) : ℝ :=
  sInf ((fun θ : Fin d → ℝ ↦ ‖fourierSymbol S θ‖) ''
    {θ ∈ piBox d | safeBandRadius S m ≤ ‖WithLp.toLp 2 θ‖})

/-- **Lemma 6.2** (`lem:symbol-lower`, compactness positivity): when $m \ge 1$, $\kappa_m > 0$,
and $Z = \{0\}$, the outer symbol minimum $c_\star$ is strictly positive. -/
theorem outerSymbolMin_pos {d m : ℕ} (S : ShiftStencil d) (_hm1 : 1 ≤ m)
    (hκ : 0 < ellipticityConst S m) (hZ : symbolZeroSet S = {0}) :
    0 < outerSymbolMin S m := by
  have hd : 0 < d := by
    by_contra! hd0
    have hd_eq : d = 0 := by omega
    subst hd_eq
    have hemp : (Set.range fun ξ : Metric.sphere (WithLp.toLp 2 (0 : Fin 0 → ℝ)) 1 ↦
        ‖momentPoly S m ξ.1.ofLp‖) = ∅ := by
      refine Set.range_eq_empty_iff.mpr ⟨fun ξ ↦ ?_⟩
      have h0 : ξ.1 = WithLp.toLp 2 (0 : Fin 0 → ℝ) := Subsingleton.elim _ _
      have hmem := ξ.2
      rw [Metric.mem_sphere, h0, dist_self] at hmem
      exact zero_ne_one hmem
    rw [ellipticityConst, hemp, Real.sInf_empty] at hκ
    exact lt_irrefl 0 hκ
  let K : Set (Fin d → ℝ) := {θ ∈ piBox d | safeBandRadius S m ≤ ‖WithLp.toLp 2 θ‖}
  have hρ_pos : 0 < safeBandRadius S m := safeBandRadius_pos S m hκ
  have hρ_le_pi : safeBandRadius S m ≤ Real.pi := safeBandRadius_le_pi S m
  let i₀ : Fin d := ⟨0, hd⟩
  let θ₀ : Fin d → ℝ := Pi.single i₀ (safeBandRadius S m)
  have hθ₀_mem : θ₀ ∈ K := by
    refine ⟨?_, ?_⟩
    · intro i _
      dsimp only [θ₀]
      by_cases hi : i = i₀
      · subst hi; simp only [Pi.single_eq_same, Set.mem_Icc]
        exact ⟨by linarith [Real.pi_pos], hρ_le_pi⟩
      · simp only [Pi.single_eq_of_ne hi, Set.mem_Icc]
        exact ⟨neg_nonpos.mpr Real.pi_nonneg, Real.pi_nonneg⟩
    · have hnorm₀ : ‖WithLp.toLp 2 θ₀‖ = safeBandRadius S m := by
        rw [PiLp.norm_eq_of_L2, Finset.sum_eq_single i₀]
        · simp [θ₀, Real.norm_of_nonneg hρ_pos.le, Real.sqrt_sq hρ_pos.le]
        · intro i _ hi; simp [θ₀, hi]
        · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
      rw [hnorm₀]
  have hcont_norm : Continuous (fun θ : Fin d → ℝ ↦ ‖WithLp.toLp 2 θ‖) := by
    have hfun : (fun θ : Fin d → ℝ ↦ ‖WithLp.toLp 2 θ‖) =
        fun θ : Fin d → ℝ ↦ Real.sqrt (∑ i : Fin d, ‖θ i‖ ^ 2) := by
      ext θ; exact PiLp.norm_eq_of_L2 _
    have hsum : Continuous fun θ : Fin d → ℝ ↦ ∑ i : Fin d, ‖θ i‖ ^ 2 := by
      rw [← Finset.sum_fn]
      exact Finset.sum_induction _ (fun f : (Fin d → ℝ) → ℝ ↦ Continuous f)
        (fun _ _ ha hb ↦ ha.add hb) continuous_const fun i _ ↦ (continuous_apply i).norm.pow 2
    rw [hfun]
    exact Continuous.sqrt hsum
  have hcomp_K : IsCompact K :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right (isClosed_Ici.preimage hcont_norm)
  have hcont_sym : Continuous (fun θ : Fin d → ℝ ↦ ‖fourierSymbol S θ‖) :=
    (contDiff_fourierSymbol S (n := 0)).continuous.norm
  rcases (hcomp_K.image hcont_sym).sInf_mem ⟨‖fourierSymbol S θ₀‖, θ₀, hθ₀_mem, rfl⟩ with
    ⟨θ_min, hθ_minK, hval⟩
  change 0 < sInf ((fun θ : Fin d → ℝ ↦ ‖fourierSymbol S θ‖) '' K)
  rw [← hval, norm_pos_iff]
  intro hsym0
  have hmemZ : θ_min ∈ symbolZeroSet S := ⟨hθ_minK.1, hsym0⟩
  rw [hZ, Set.mem_singleton_iff] at hmemZ
  have hle := hθ_minK.2
  rw [hmemZ] at hle
  have hzero_norm : ‖WithLp.toLp 2 (0 : Fin d → ℝ)‖ = 0 := by rw [PiLp.norm_eq_of_L2]; simp
  linarith

/-- Uniform safe-band symbol floor $g_m(\delta) := \frac{1}{2} \min\{\kappa_m \delta^m, 2 c_\star\}$
(`lem:symbol-lower`). -/
noncomputable def safeBandFloor {d : ℕ} (S : ShiftStencil d) (m : ℕ) (δ : ℝ) : ℝ :=
  (1 / 2) * min (ellipticityConst S m * δ ^ m) (2 * outerSymbolMin S m)

/-- **Lemma 6.2** (`lem:symbol-lower`, Eq. `eq:symbol-lower-piecewise`): piecewise lower bound on
$|\widehat{H}(\theta)|$ across $[-\pi, \pi]^d$. -/
theorem norm_fourierSymbol_ge_piecewise {d m : ℕ} (S : ShiftStencil d)
    (hm : HasMomentOrder S m) (hm1 : 1 ≤ m) (hκ : 0 < ellipticityConst S m)
    (_hZ : symbolZeroSet S = {0}) {θ : Fin d → ℝ} (hθ : θ ∈ piBox d) :
    (if ‖WithLp.toLp 2 θ‖ < safeBandRadius S m then
      (ellipticityConst S m / 2) * ‖WithLp.toLp 2 θ‖ ^ m
    else outerSymbolMin S m) ≤ ‖fourierSymbol S θ‖ := by
  let r : ℝ := ‖WithLp.toLp 2 θ‖
  split_ifs with hlt
  · have hrem := norm_fourierSymbol_sub_momentPoly_le_const S hm θ
    have hrev : ‖(-Complex.I) ^ m * momentPoly S m θ‖ - ‖fourierSymbol S θ‖ ≤
        ‖fourierSymbol S θ - (-Complex.I) ^ m * momentPoly S m θ‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    have hlead : ‖(-Complex.I) ^ m * momentPoly S m θ‖ = ‖momentPoly S m θ‖ := by
      rw [norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul]
    have hellip := ellipticityConst_mul_norm_pow_le_momentPoly S hm1 θ
    have hB := symbolRemainderConst_mul_le_half_ellipticity S m hκ (le_of_lt hlt)
    have hrm_nonneg : 0 ≤ r ^ m := pow_nonneg (norm_nonneg _) m
    calc (ellipticityConst S m / 2) * r ^ m
        = (ellipticityConst S m - ellipticityConst S m / 2) * r ^ m := by ring
      _ ≤ (ellipticityConst S m - symbolRemainderConst S m * r) * r ^ m :=
          mul_le_mul_of_nonneg_right (by linarith) hrm_nonneg
      _ = ellipticityConst S m * r ^ m - symbolRemainderConst S m * r ^ (m + 1) := by
          rw [pow_succ']; ring
      _ ≤ ‖momentPoly S m θ‖ - ‖fourierSymbol S θ - (-Complex.I) ^ m * momentPoly S m θ‖ := by
          linarith
      _ ≤ ‖fourierSymbol S θ‖ := by linarith
  · exact csInf_le ⟨0, fun _ ⟨_, _, hζ⟩ ↦ hζ ▸ norm_nonneg _⟩ ⟨θ, ⟨hθ, le_of_not_gt hlt⟩, rfl⟩

/-- **Lemma 6.2** (`lem:symbol-lower`, Eq. `eq:symbol-lower-uniform`): uniform lower bound
$|\widehat{H}(\theta)| \ge g_m(\delta)$ for every $\theta \in \Omega_\delta$. -/
theorem norm_fourierSymbol_ge_safeBandFloor {d m : ℕ} (S : ShiftStencil d)
    (hm : HasMomentOrder S m) (hm1 : 1 ≤ m) (hκ : 0 < ellipticityConst S m)
    (hZ : symbolZeroSet S = {0}) {δ : ℝ} (hδ : 0 < δ)
    {θ : Fin d → ℝ} (hθ : θ ∈ safeBand S δ) :
    safeBandFloor S m δ ≤ ‖fourierSymbol S θ‖ := by
  have hθ_box : θ ∈ piBox d := hθ.1
  have hδ_le : δ ≤ ‖WithLp.toLp 2 θ‖ := by
    have hdist := hθ.2
    rwa [torusDistToZeroSet_eq_euclid_of_zeroSet_eq_singleton S hZ hθ_box] at hdist
  have hpiece := norm_fourierSymbol_ge_piecewise S hm hm1 hκ hZ hθ_box
  by_cases hlt : ‖WithLp.toLp 2 θ‖ < safeBandRadius S m
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h] at hpiece
    have hpow : δ ^ m ≤ ‖WithLp.toLp 2 θ‖ ^ m := pow_le_pow_left₀ hδ.le hδ_le m
    calc safeBandFloor S m δ
        ≤ (1 / 2) * (ellipticityConst S m * δ ^ m) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ = (ellipticityConst S m / 2) * δ ^ m := by ring
      _ ≤ (ellipticityConst S m / 2) * ‖WithLp.toLp 2 θ‖ ^ m :=
          mul_le_mul_of_nonneg_left hpow (by linarith)
      _ ≤ ‖fourierSymbol S θ‖ := hpiece
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt] at hpiece
    calc safeBandFloor S m δ
        ≤ (1 / 2) * (2 * outerSymbolMin S m) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = outerSymbolMin S m := by ring
      _ ≤ ‖fourierSymbol S θ‖ := hpiece

/-- Definitional unfolding lemma for `piBox`. -/
theorem piBox_def (d : ℕ) :
    piBox d = Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-Real.pi) Real.pi) := by rfl

/-- Definitional unfolding lemma for `torusDist`. -/
theorem torusDist_def {d : ℕ} (θ ζ : Fin d → ℝ) :
    torusDist θ ζ =
      sInf (Set.range fun k : Fin d → ℤ ↦
        ‖WithLp.toLp 2 (fun i ↦ θ i - ζ i + 2 * Real.pi * (k i : ℝ))‖) := by rfl

/-- Definitional unfolding lemma for `symbolZeroSet`. -/
theorem symbolZeroSet_def {d : ℕ} (S : ShiftStencil d) :
    symbolZeroSet S = {θ ∈ piBox d | fourierSymbol S θ = 0} := by rfl

/-- Definitional unfolding lemma for `torusDistToZeroSet`. -/
theorem torusDistToZeroSet_def {d : ℕ} (S : ShiftStencil d) (θ : Fin d → ℝ) :
    torusDistToZeroSet S θ = sInf (torusDist θ '' symbolZeroSet S) := by rfl

/-- Definitional unfolding lemma for `safeBand`. -/
theorem safeBand_def {d : ℕ} (S : ShiftStencil d) (δ : ℝ) :
    safeBand S δ = {θ ∈ piBox d | δ ≤ torusDistToZeroSet S θ} := by rfl

/-- Definitional unfolding lemma for `safeBandSpectralMass`. -/
theorem safeBandSpectralMass_def (d N : ℕ) [NeZero N] (S : ShiftStencil d)
    (δ : ℝ) (v : SystemSpace d N) :
    safeBandSpectralMass d N S δ v =
      by classical exact ∑ k : Fin d → ZMod N,
        if brillouinBoxRep N k ∈ safeBand S δ then ‖fourierCoeff d N v k‖ ^ 2 else 0 := by rfl

/-- Definitional unfolding lemma for `ellipticityConst`. -/
theorem ellipticityConst_def {d : ℕ} (S : ShiftStencil d) (m : ℕ) :
    ellipticityConst S m =
      sInf (Set.range fun ξ : Metric.sphere (WithLp.toLp 2 (0 : Fin d → ℝ)) 1 ↦
        ‖momentPoly S m ξ.1.ofLp‖) := by rfl

/-- Definitional unfolding lemma for `symbolRemainderConst`. -/
theorem symbolRemainderConst_def {d : ℕ} (S : ShiftStencil d) (m : ℕ) :
    symbolRemainderConst S m =
      (1 / ((m + 1).factorial : ℝ)) *
        ∑ t ∈ S.offsets, ‖S.coeff t‖ * ‖WithLp.toLp 2 (fun i ↦ (t i : ℝ))‖ ^ (m + 1) := by rfl

/-- Definitional unfolding lemma for `safeBandRadius`. -/
theorem safeBandRadius_def {d : ℕ} (S : ShiftStencil d) (m : ℕ) :
    safeBandRadius S m =
      if symbolRemainderConst S m = 0 then Real.pi
      else min Real.pi (ellipticityConst S m / (2 * symbolRemainderConst S m)) := by rfl

/-- Definitional unfolding lemma for `outerSymbolMin`. -/
theorem outerSymbolMin_def {d : ℕ} (S : ShiftStencil d) (m : ℕ) :
    outerSymbolMin S m =
      sInf ((fun θ : Fin d → ℝ ↦ ‖fourierSymbol S θ‖) ''
        {θ ∈ piBox d | safeBandRadius S m ≤ ‖WithLp.toLp 2 θ‖}) := by rfl

/-- Definitional unfolding lemma for `safeBandFloor`. -/
theorem safeBandFloor_def {d : ℕ} (S : ShiftStencil d) (m : ℕ) (δ : ℝ) :
    safeBandFloor S m δ =
      (1 / 2) * min (ellipticityConst S m * δ ^ m) (2 * outerSymbolMin S m) := by rfl

end SymbolLowerBound

section SafeBandSuccessAndSharpness

/-- **Theorem 6.3** (`thm:safe-band`, Eq. `eq:safe-band-bound`): general safe-band
post-selection success probability lower bound
$$p_{\mathrm{succ}}(\ket{v}) \ge \frac{g_m(\delta)^2}{\lambda^2} \eta_\delta(\ket{v}).$$ -/
theorem postSelectProb_shiftLCU_ge_safeBand (d N m : ℕ) [NeZero N] (S : ShiftStencil d)
    (hlam : 0 < subnormalization S) (hm : HasMomentOrder S m) (hm1 : 1 ≤ m)
    (hκ : 0 < ellipticityConst S m) (hZ : symbolZeroSet S = {0})
    {δ : ℝ} (hδ : 0 < δ) (v : SystemSpace d N) :
    (safeBandFloor S m δ ^ 2 / (subnormalization S) ^ 2) *
        safeBandSpectralMass d N S δ v ≤
      postSelectProb (ancillaQubits S) d N (shiftLCUUnitary d N S hlam) v := by
  classical
  have hc_pos : 0 < outerSymbolMin S m := outerSymbolMin_pos S hm1 hκ hZ
  have hg_nonneg : 0 ≤ safeBandFloor S m δ := by
    unfold safeBandFloor
    exact mul_nonneg (by positivity) (le_min (mul_nonneg hκ.le (pow_nonneg hδ.le m)) (by linarith))
  rw [postSelectProb_shiftLCU_eq_sum_fourier]
  have hsum :
      safeBandFloor S m δ ^ 2 * safeBandSpectralMass d N S δ v ≤
        ∑ k : Fin d → ZMod N,
          ‖fourierSymbol S (brillouinFreq N k)‖ ^ 2 * ‖fourierCoeff d N v k‖ ^ 2 := by
    rw [safeBandSpectralMass, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    split_ifs with hk
    · have hsym_ge : safeBandFloor S m δ ≤ ‖fourierSymbol S (brillouinFreq N k)‖ := by
        rw [← fourierSymbol_brillouinBoxRep N S k]
        exact norm_fourierSymbol_ge_safeBandFloor S hm hm1 hκ hZ hδ hk
      have hsym_sq : safeBandFloor S m δ ^ 2 ≤ ‖fourierSymbol S (brillouinFreq N k)‖ ^ 2 :=
        sq_le_sq.mpr (by rwa [abs_of_nonneg hg_nonneg, abs_of_nonneg (norm_nonneg _)])
      exact mul_le_mul_of_nonneg_right hsym_sq (sq_nonneg _)
    · rw [mul_zero]; exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  calc (safeBandFloor S m δ ^ 2 / (subnormalization S) ^ 2) * safeBandSpectralMass d N S δ v
      = (1 / (subnormalization S) ^ 2) *
          (safeBandFloor S m δ ^ 2 * safeBandSpectralMass d N S δ v) := by ring
    _ ≤ (1 / (subnormalization S) ^ 2) *
          ∑ k : Fin d → ZMod N,
            ‖fourierSymbol S (brillouinFreq N k)‖ ^ 2 * ‖fourierCoeff d N v k‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsum (by positivity)

/-- **Theorem 6.3** (`thm:safe-band`, Eq. `eq:safe-band-smalldelta`): small-$\delta$ regime
$\kappa_m \delta^m \le 2 c_\star$, where $g_m(\delta) = \frac{1}{2} \kappa_m \delta^m$ and
$$p_{\mathrm{succ}}(\ket{v}) \ge \frac{\kappa_m^2 \delta^{2m}}{4\lambda^2}
\eta_\delta(\ket{v}).$$ -/
theorem postSelectProb_shiftLCU_ge_safeBand_smallDelta (d N m : ℕ) [NeZero N]
    (S : ShiftStencil d) (hlam : 0 < subnormalization S) (hm : HasMomentOrder S m)
    (hm1 : 1 ≤ m) (hκ : 0 < ellipticityConst S m) (hZ : symbolZeroSet S = {0})
    {δ : ℝ} (hδ : 0 < δ)
    (hsmall : ellipticityConst S m * δ ^ m ≤ 2 * outerSymbolMin S m)
    (v : SystemSpace d N) :
    ((ellipticityConst S m ^ 2 * δ ^ (2 * m)) / (4 * (subnormalization S) ^ 2)) *
        safeBandSpectralMass d N S δ v ≤
      postSelectProb (ancillaQubits S) d N (shiftLCUUnitary d N S hlam) v := by
  have hfloor : safeBandFloor S m δ = (1 / 2) * (ellipticityConst S m * δ ^ m) := by
    rw [safeBandFloor, min_eq_left hsmall]
  have hsq : safeBandFloor S m δ ^ 2 / (subnormalization S) ^ 2 =
      (ellipticityConst S m ^ 2 * δ ^ (2 * m)) / (4 * (subnormalization S) ^ 2) := by
    rw [hfloor, mul_pow, mul_pow, ← pow_mul, mul_comm m 2]; ring
  rw [← hsq]
  exact postSelectProb_shiftLCU_ge_safeBand d N m S hlam hm hm1 hκ hZ hδ v

/-- Exact minimum symbol magnitude on the discrete safe-band frequencies
$m_N(\delta) := \min_{\theta_k \in \Theta_N \cap \Omega_\delta} |\widehat{H}(\theta_k)|$
(Section 6.3). -/
noncomputable def discreteSafeBandSymbolMin (d N : ℕ) (S : ShiftStencil d)
    (δ : ℝ) : ℝ :=
  sInf ((fun k : Fin d → ZMod N ↦ ‖fourierSymbol S (brillouinFreq N k)‖) ''
    {k : Fin d → ZMod N | brillouinBoxRep N k ∈ safeBand S δ})

/-- Definitional formula for `discreteSafeBandSymbolMin`. -/
theorem discreteSafeBandSymbolMin_def (d N : ℕ) (S : ShiftStencil d) (δ : ℝ) :
    discreteSafeBandSymbolMin d N S δ =
      sInf ((fun k : Fin d → ZMod N ↦ ‖fourierSymbol S (brillouinFreq N k)‖) ''
        {k : Fin d → ZMod N | brillouinBoxRep N k ∈ safeBand S δ}) := by rfl

/-- `discreteSafeBandSymbolMin` is always nonnegative. -/
theorem discreteSafeBandSymbolMin_nonneg (d N : ℕ) (S : ShiftStencil d) (δ : ℝ) :
    0 ≤ discreteSafeBandSymbolMin d N S δ :=
  Real.sInf_nonneg fun _ ⟨_, _, hk⟩ ↦ hk ▸ norm_nonneg _

/-- **Section 6.3** (class-level discrete safe-band floor): for every input $v$ with
$\eta_\delta(\ket{v}) \ge \eta_0$,
$$p_{\mathrm{succ}}(\ket{v}) \ge \frac{m_N(\delta)^2 \eta_0}{\lambda^2}.$$ -/
theorem postSelectProb_shiftLCU_ge_discreteMin (d N : ℕ) [NeZero N] (S : ShiftStencil d)
    (hlam : 0 < subnormalization S) (δ : ℝ) {η₀ : ℝ} (v : SystemSpace d N)
    (hη : η₀ ≤ safeBandSpectralMass d N S δ v) :
    (discreteSafeBandSymbolMin d N S δ ^ 2 * η₀) / (subnormalization S) ^ 2 ≤
      postSelectProb (ancillaQubits S) d N (shiftLCUUnitary d N S hlam) v := by
  classical
  have hm_nonneg : 0 ≤ discreteSafeBandSymbolMin d N S δ :=
    discreteSafeBandSymbolMin_nonneg d N S δ
  rw [postSelectProb_shiftLCU_eq_sum_fourier]
  have hsum :
      discreteSafeBandSymbolMin d N S δ ^ 2 * safeBandSpectralMass d N S δ v ≤
        ∑ k : Fin d → ZMod N,
          ‖fourierSymbol S (brillouinFreq N k)‖ ^ 2 * ‖fourierCoeff d N v k‖ ^ 2 := by
    rw [safeBandSpectralMass, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    split_ifs with hk
    · have hm_le : discreteSafeBandSymbolMin d N S δ ≤ ‖fourierSymbol S (brillouinFreq N k)‖ :=
        csInf_le ⟨0, fun _ ⟨_, _, hk'⟩ ↦ hk' ▸ norm_nonneg _⟩ ⟨k, hk, rfl⟩
      have hm_sq :
          discreteSafeBandSymbolMin d N S δ ^ 2 ≤ ‖fourierSymbol S (brillouinFreq N k)‖ ^ 2 :=
        sq_le_sq.mpr (by rwa [abs_of_nonneg hm_nonneg, abs_of_nonneg (norm_nonneg _)])
      exact mul_le_mul_of_nonneg_right hm_sq (sq_nonneg _)
    · rw [mul_zero]; exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hη_le :
      discreteSafeBandSymbolMin d N S δ ^ 2 * η₀ ≤
        discreteSafeBandSymbolMin d N S δ ^ 2 * safeBandSpectralMass d N S δ v :=
    mul_le_mul_of_nonneg_left hη (sq_nonneg _)
  calc (discreteSafeBandSymbolMin d N S δ ^ 2 * η₀) / (subnormalization S) ^ 2
      = (1 / (subnormalization S) ^ 2) * (discreteSafeBandSymbolMin d N S δ ^ 2 * η₀) := by ring
    _ ≤ (1 / (subnormalization S) ^ 2) *
          ∑ k : Fin d → ZMod N,
            ‖fourierSymbol S (brillouinFreq N k)‖ ^ 2 * ‖fourierCoeff d N v k‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (hη_le.trans hsum) (by positivity)

/-- **Section 6.3** (sharpness over the input class $\{\ket{v} : \eta_\delta(\ket{v}) \ge
\eta_0\}$): for any $\eta_0 \in [0, 1]$ and nonempty discrete safe band, placing spectral mass
$\eta_0$ on a discrete safe-band minimizer $k^\star$ and $1 - \eta_0$ on the zero mode $k = 0$
produces a normalized state attaining $p_{\mathrm{succ}}(\ket{v}) = m_N(\delta)^2 \eta_0 /
\lambda^2$. -/
theorem exists_input_attaining_discreteMin (d N : ℕ) [NeZero N] (S : ShiftStencil d)
    (hlam : 0 < subnormalization S) {δ : ℝ} (hδ : 0 < δ) (hZ : symbolZeroSet S = {0})
    {η₀ : ℝ} (hη0 : 0 ≤ η₀) (hη1 : η₀ ≤ 1)
    (hne : ∃ k₀ : Fin d → ZMod N, brillouinBoxRep N k₀ ∈ safeBand S δ) :
    ∃ v : SystemSpace d N,
      ‖v‖ = 1 ∧
      safeBandSpectralMass d N S δ v = η₀ ∧
      postSelectProb (ancillaQubits S) d N (shiftLCUUnitary d N S hlam) v =
        (discreteSafeBandSymbolMin d N S δ ^ 2 * η₀) / (subnormalization S) ^ 2 := by
  classical
  let E : Set (Fin d → ZMod N) := {k : Fin d → ZMod N | brillouinBoxRep N k ∈ safeBand S δ}
  rcases hne with ⟨k₀, hk₀⟩
  have hcomp_img :
      IsCompact ((fun k : Fin d → ZMod N ↦ ‖fourierSymbol S (brillouinFreq N k)‖) '' E) :=
    ((Set.toFinite E).image _).isCompact
  rcases hcomp_img.sInf_mem ⟨‖fourierSymbol S (brillouinFreq N k₀)‖, k₀, hk₀, rfl⟩ with
    ⟨kstar, hkstar, hval_kstar⟩
  change ‖fourierSymbol S (brillouinFreq N kstar)‖ = discreteSafeBandSymbolMin d N S δ at hval_kstar
  have hkstar_safe : brillouinBoxRep N kstar ∈ safeBand S δ := hkstar
  have hbox0 : brillouinBoxRep (d := d) N 0 = 0 := by
    ext i; simp [brillouinBoxRep, brillouinFreq_def, Real.pi_nonneg]
  have hfreq0 : brillouinFreq (d := d) N 0 = 0 := by ext i; simp [brillouinFreq_def]
  have hsym0 : fourierSymbol S (brillouinFreq N 0) = 0 := by
    rw [hfreq0]
    have h0_mem : (0 : Fin d → ℝ) ∈ symbolZeroSet S := by rw [hZ]; exact Set.mem_singleton 0
    exact h0_mem.2
  have hk0_notMem : brillouinBoxRep N 0 ∉ safeBand S δ := by
    intro hmem
    have hdist := hmem.2
    rw [hbox0, torusDistToZeroSet_eq_euclid_of_zeroSet_eq_singleton S hZ (zero_mem_piBox d)]
      at hdist
    have hnorm0 : ‖WithLp.toLp 2 (0 : Fin d → ℝ)‖ = 0 := by rw [PiLp.norm_eq_of_L2]; simp
    linarith
  have hkstar_ne_zero : kstar ≠ 0 := fun h0 ↦ hk0_notMem (h0 ▸ hkstar_safe)
  let v : SystemSpace d N :=
    (Real.sqrt η₀ : ℂ) • fourierBasisVec d N kstar +
      (Real.sqrt (1 - η₀) : ℂ) • fourierBasisVec d N 0
  have hcoeff : ∀ k : Fin d → ZMod N,
      fourierCoeff d N v k =
        (if k = kstar then (Real.sqrt η₀ : ℂ) else 0) +
          (if k = 0 then (Real.sqrt (1 - η₀) : ℂ) else 0) := by
    intro k
    rw [fourierCoeff_def, inner_add_right, inner_smul_right, inner_smul_right,
      inner_fourierBasisVec, inner_fourierBasisVec]
    split_ifs <;> ring
  have hcoeff_sq : ∀ k : Fin d → ZMod N,
      ‖fourierCoeff d N v k‖ ^ 2 =
        (if k = kstar then η₀ else 0) + (if k = 0 then 1 - η₀ else 0) := by
    intro k
    rw [hcoeff k]
    by_cases h1 : k = kstar
    · rw [h1]; simp only [↓reduceIte, hkstar_ne_zero, add_zero, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hη0]
    · by_cases h2 : k = 0
      · rw [h2]; simp only [Ne.symm hkstar_ne_zero, ↓reduceIte, zero_add, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (sub_nonneg.mpr hη1)]
      · simp [h1, h2]
  refine ⟨v, ?_, ?_, ?_⟩
  · have hnorm_sq : ‖v‖ ^ 2 = 1 := by
      rw [← sum_norm_sq_fourierCoeff d N v]
      simp_rw [hcoeff_sq]
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    nlinarith [norm_nonneg v]
  · rw [safeBandSpectralMass]
    have hterm : ∀ k : Fin d → ZMod N,
        (if brillouinBoxRep N k ∈ safeBand S δ then ‖fourierCoeff d N v k‖ ^ 2 else 0) =
          if k = kstar then η₀ else 0 := by
      intro k; rw [hcoeff_sq k]
      by_cases h1 : k = kstar
      · rw [h1]; simp [hkstar_safe, hkstar_ne_zero]
      · by_cases h2 : k = 0
        · rw [h2]; simp [hk0_notMem, Ne.symm hkstar_ne_zero]
        · simp [h1, h2]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · rw [postSelectProb_shiftLCU_eq_sum_fourier]
    have hterm : ∀ k : Fin d → ZMod N,
        ‖fourierSymbol S (brillouinFreq N k)‖ ^ 2 * ‖fourierCoeff d N v k‖ ^ 2 =
          if k = kstar then discreteSafeBandSymbolMin d N S δ ^ 2 * η₀ else 0 := by
      intro k; rw [hcoeff_sq k]
      by_cases h1 : k = kstar
      · rw [h1]; simp [hkstar_ne_zero, hval_kstar]
      · by_cases h2 : k = 0
        · rw [h2]; simp [hsym0, Ne.symm hkstar_ne_zero]
        · simp [h1, h2]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_div_mul_eq_div]

/-- **Section 6.3** (infimum characterization over the input class):
$$\inf_{\ket{v} : \|v\|_2 = 1,\; \eta_\delta(\ket{v}) \ge \eta_0} p_{\mathrm{succ}}(\ket{v}) =
\frac{m_N(\delta)^2 \eta_0}{\lambda^2}.$$ -/
theorem sInf_postSelectProb_shiftLCU_eq_discreteMin (d N : ℕ) [NeZero N] (S : ShiftStencil d)
    (hlam : 0 < subnormalization S) {δ : ℝ} (hδ : 0 < δ) (hZ : symbolZeroSet S = {0})
    {η₀ : ℝ} (hη0 : 0 ≤ η₀) (hη1 : η₀ ≤ 1)
    (hne : ∃ k₀ : Fin d → ZMod N, brillouinBoxRep N k₀ ∈ safeBand S δ) :
    sInf ((fun v : SystemSpace d N ↦
        postSelectProb (ancillaQubits S) d N (shiftLCUUnitary d N S hlam) v) ''
      {v : SystemSpace d N | ‖v‖ = 1 ∧ η₀ ≤ safeBandSpectralMass d N S δ v}) =
      (discreteSafeBandSymbolMin d N S δ ^ 2 * η₀) / (subnormalization S) ^ 2 := by
  rcases exists_input_attaining_discreteMin d N S hlam hδ hZ hη0 hη1 hne with
    ⟨vstar, hv_norm, hv_mass, hv_prob⟩
  refine le_antisymm ?_ ?_
  · refine csInf_le
      ⟨0, fun _ ⟨v, _, hv⟩ ↦ by
        dsimp only at hv ⊢; rw [← hv, postSelectProb_shiftLCU_eq_norm_sq]; positivity⟩ ?_
    exact ⟨vstar, ⟨hv_norm, hv_mass.ge⟩, hv_prob⟩
  · refine le_csInf ⟨_, vstar, ⟨hv_norm, hv_mass.ge⟩, rfl⟩ ?_
    rintro _ ⟨v, ⟨_, hη⟩, rfl⟩
    exact postSelectProb_shiftLCU_ge_discreteMin d N S hlam δ v hη

end SafeBandSuccessAndSharpness

end Papers.arxiv_2607_11596
