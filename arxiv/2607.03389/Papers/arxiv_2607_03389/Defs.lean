module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdolrasoul Sakhaei Gharagezlou, Pouya
   Mobaraki, Mehdi Monemi, Nhan T. Nguyen, Mehdi Rasti, Samad Ali, Matti Latva-aho,
   "Deep-Unfolded Wideband ISAC Beamforming for DMA Under Frequency-Selective Lorentzian Model",
   arXiv:2607.03389 (v1), https://arxiv.org/abs/2607.03389. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Wideband ISAC System Model and DMA Lorentzian Definitions

This module formalizes the physical and signal-processing definitions of the wideband integrated
sensing and communications (ISAC) system equipped with a dynamic metasurface antenna (DMA) under
the frequency-selective Lorentzian element response model.

## Main declarations

- `subcarrierFreq`: OFDM subcarrier center frequency $f_m$ (`Section II`).
- `microstripCoeff` and `dmaPropMatrix`: microstrip attenuation/phase propagation coefficient
  $h_{m,i,l}$ and diagonal propagation matrix $\mathbf{H}_m$ (`eq5`).
- `lorentzResponse`, `qHat`, and `dmaWeightMatrix`: frequency-selective Lorentzian element
  response $q_m(f_{i,l}^{\mathsf R}, \kappa_{i,l})$, reduced active response vector
  $\hat{\mathbf{q}}_m$, and block-diagonal configurable DMA matrix $\mathbf{Q}_m$ (`eq6`, `eq7`).
- `rayleighDistance`, `radiationPattern`, `nearFieldGain`, `nearFieldChannel`, and
  `radarChannelMatrix`: near-field spherical-wave channel vectors and end-to-end radar target
  response matrix (`eq1`–`eq3`, `Section II-C`).
- `jointPrecodingMatrix`, `transmitCovMatrix`, `radarSNR`, `effUserChannel`, `userSINR`, and
  `systemPower`: joint communication-radar precoding, transmit covariance, radar SNR
  $\gamma_m^{\mathsf r}$, communication SINR $\gamma_{m,k}^{\mathsf u}$, and total radiated power
  (`eq8`–`eq13`).
- `qosBarrier`, `objective15`, `objective16`, and `IsFeasible15`: constrained and penalized
  joint ISAC beamforming optimization formulations (`eq15`, `eq16`).

## Source correspondence

- `main.tex` (`arXiv:2607.03389v1`), Section II (Eqs. (1)–(3), (4)–(6), (7)–(12),
  Problems (13)–(14)).

## Formalization Notes

- None in this module; see `README.md#formalization-notes` and `Reformulations.lean` for the
  Kronecker-factor discrepancy in Eqs. (33), (17), and (21).
-/

public section

namespace Papers.arxiv_2607_03389

open scoped Matrix ComplexConjugate

/-- Center frequency $f_m = f^{\mathsf c} + \frac{B(2m - 1 - M)}{2M}$ of the $m$-th OFDM
subcarrier (with $m \in \{0, \dots, M-1\}$ representing $1$-based index $m+1 \in \{1, \dots, M\}$)
for central carrier frequency $f^{\mathsf c}$ and total bandwidth $B$. -/
noncomputable def subcarrierFreq (fc B : ℝ) (M : ℕ) (m : Fin M) : ℝ :=
  fc + B * (2 * ((m.1 : ℝ) + 1) - 1 - (M : ℝ)) / (2 * (M : ℝ))

@[simp]
lemma subcarrierFreq_apply (fc B : ℝ) (M : ℕ) (m : Fin M) :
    subcarrierFreq fc B M m =
      fc + B * (2 * ((m.1 : ℝ) + 1) - 1 - (M : ℝ)) / (2 * (M : ℝ)) := by
  simp only [subcarrierFreq]

/-- Complex microstrip waveguide propagation coefficient
$h_{m,i,l} = \exp(-\rho_{i,l}(\alpha_m + j\beta_m))$ at subcarrier $m$ and element $(i, l)$,
where $\rho_{i,l}$ is the distance along microstrip $i$, $\alpha_m$ is the attenuation
coefficient, and $\beta_m$ is the phase propagation constant (`eq5`). -/
noncomputable def microstripCoeff {Nd Ne M : ℕ}
    (ρ : Fin Nd → Fin Ne → ℝ) (α β : Fin M → ℝ)
    (m : Fin M) (i : Fin Nd) (l : Fin Ne) : ℂ :=
  Complex.exp (-(ρ i l : ℂ) * ((α m : ℂ) + Complex.I * (β m : ℂ)))

@[simp]
lemma microstripCoeff_apply {Nd Ne M : ℕ}
    (ρ : Fin Nd → Fin Ne → ℝ) (α β : Fin M → ℝ)
    (m : Fin M) (i : Fin Nd) (l : Fin Ne) :
    microstripCoeff ρ α β m i l =
      Complex.exp (-(ρ i l : ℂ) * ((α m : ℂ) + Complex.I * (β m : ℂ))) := by
  simp only [microstripCoeff]

/-- Diagonal DMA microstrip propagation matrix $\mathbf{H}_m \in \mathbb{C}^{N \times N}$
(indexed by `Fin Nd × Fin Ne`, canonically equivalent to `Fin (Nd * Ne)`) with diagonal entries
$h_{m,i,l}$ (`eq5`). -/
noncomputable def dmaPropMatrix {Nd Ne M : ℕ}
    (ρ : Fin Nd → Fin Ne → ℝ) (α β : Fin M → ℝ)
    (m : Fin M) : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ :=
  Matrix.diagonal fun p : Fin Nd × Fin Ne ↦ microstripCoeff ρ α β m p.1 p.2

@[simp]
lemma dmaPropMatrix_apply {Nd Ne M : ℕ}
    (ρ : Fin Nd → Fin Ne → ℝ) (α β : Fin M → ℝ)
    (m : Fin M) (p q : Fin Nd × Fin Ne) :
    dmaPropMatrix ρ α β m p q =
      if p = q then microstripCoeff ρ α β m p.1 p.2 else 0 := by
  by_cases h : p = q
  · subst h; simp [dmaPropMatrix]
  · simp [dmaPropMatrix, h]

/-- Reindex a matrix on `Fin Nd × Fin Ne` to `Fin (Nd * Ne)` via `finProdFinEquiv`, matching the
1-based flattened index $(i - 1) N^{\mathsf e} + l$ in `eq5` and `eq7`. -/
def flattenElementMatrix {Nd Ne : ℕ} {α : Type*}
    (A : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) α) :
    Matrix (Fin (Nd * Ne)) (Fin (Nd * Ne)) α :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv A

@[simp]
lemma flattenElementMatrix_apply {Nd Ne : ℕ} {α : Type*}
    (A : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) α) (p q : Fin Nd × Fin Ne) :
    flattenElementMatrix A (finProdFinEquiv p) (finProdFinEquiv q) = A p q := by
  simp [flattenElementMatrix]

/-- Frequency-selective Lorentzian response
$q_m(f^{\mathsf R}, \kappa) = \frac{F f_m^2}{(f^{\mathsf R})^2 - f_m^2 - j\kappa f_m}$
of a metamaterial DMA element with oscillator strength $F$, resonance frequency $f^{\mathsf R}$,
and damping factor $\kappa$ at subcarrier frequency $f_m$ (`eq6`). -/
noncomputable def lorentzResponse (F fm fR κ : ℝ) : ℂ :=
  (F : ℂ) * (fm : ℂ) ^ 2 / (((fR : ℂ) ^ 2 - (fm : ℂ) ^ 2) - Complex.I * (κ : ℂ) * (fm : ℂ))

lemma lorentzResponse_def (F fm fR κ : ℝ) :
    lorentzResponse F fm fR κ =
      (F : ℂ) * (fm : ℂ) ^ 2 /
        (((fR : ℂ) ^ 2 - (fm : ℂ) ^ 2) - Complex.I * (κ : ℂ) * (fm : ℂ)) := by
  simp only [lorentzResponse]

/-- The Lorentzian denominator $(f^{\mathsf R})^2 - f_m^2 - j \kappa f_m$ is nonzero whenever
$f_m > 0$ and $\kappa > 0$, because its imaginary part is $-\kappa f_m < 0$. -/
lemma lorentzDenom_ne_zero {fm fR κ : ℝ} (hfm : 0 < fm) (hκ : 0 < κ) :
    (((fR : ℂ) ^ 2 - (fm : ℂ) ^ 2) - Complex.I * (κ : ℂ) * (fm : ℂ)) ≠ 0 := by
  intro h
  have him :
      ((((fR : ℂ) ^ 2 - (fm : ℂ) ^ 2) - Complex.I * (κ : ℂ) * (fm : ℂ))).im = 0 := by
    rw [h, Complex.zero_im]
  have hsq : (((fR : ℂ) ^ 2 - (fm : ℂ) ^ 2)).im = 0 := by
    norm_cast
  simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im] at him hsq
  linarith [mul_pos hκ hfm]

/-- Reduced active Lorentzian response vector $\hat{\mathbf{q}}_m \in \mathbb{C}^N$ (indexed by
`Fin Nd × Fin Ne`), collecting the $N = N^{\mathsf d} N^{\mathsf e}$ nonzero entries of
$\mathbf{Q}_m$ (`Theorem 1`, `Appendix A`). -/
noncomputable def qHat {Nd Ne : ℕ}
    (F : Fin Nd → Fin Ne → ℝ) (fm : ℝ)
    (fR κ : Fin Nd → Fin Ne → ℝ) : Fin Nd × Fin Ne → ℂ :=
  fun p ↦ lorentzResponse (F p.1 p.2) fm (fR p.1 p.2) (κ p.1 p.2)

@[simp]
lemma qHat_apply {Nd Ne : ℕ}
    (F : Fin Nd → Fin Ne → ℝ) (fm : ℝ)
    (fR κ : Fin Nd → Fin Ne → ℝ) (p : Fin Nd × Fin Ne) :
    qHat F fm fR κ p = lorentzResponse (F p.1 p.2) fm (fR p.1 p.2) (κ p.1 p.2) := by
  simp only [qHat]

/-- Configurable DMA weight matrix $\mathbf{Q}_m \in \mathbb{C}^{N \times N^{\mathsf d}}$ at
subcarrier $m$, whose $((i, l), n)$ entry equals $q_m(f_{i,l}^{\mathsf R}, \kappa_{i,l})$ if
$i = n$ and $0$ otherwise (`eq7`). -/
noncomputable def dmaWeightMatrix {Nd Ne : ℕ}
    (F : Fin Nd → Fin Ne → ℝ) (fm : ℝ)
    (fR κ : Fin Nd → Fin Ne → ℝ) : Matrix (Fin Nd × Fin Ne) (Fin Nd) ℂ :=
  fun p n ↦ if p.1 = n then lorentzResponse (F p.1 p.2) fm (fR p.1 p.2) (κ p.1 p.2) else 0

@[simp]
lemma dmaWeightMatrix_apply {Nd Ne : ℕ}
    (F : Fin Nd → Fin Ne → ℝ) (fm : ℝ)
    (fR κ : Fin Nd → Fin Ne → ℝ) (p : Fin Nd × Fin Ne) (n : Fin Nd) :
    dmaWeightMatrix F fm fR κ p n =
      if p.1 = n then lorentzResponse (F p.1 p.2) fm (fR p.1 p.2) (κ p.1 p.2) else 0 := by
  simp only [dmaWeightMatrix]

/-- Feasible set $\mathcal{Q}_{m,i,l}$ of achievable Lorentzian frequency responses for positive
resonance frequency $f_{i,l}^{\mathsf R} > 0$ and damping factor $\kappa_{i,l} > 0$ (`eq15c`). -/
@[expose]
def lorentzFeasibleSet (F fm : ℝ) : Set ℂ :=
  { z : ℂ | ∃ (fR κ : ℝ), 0 < fR ∧ 0 < κ ∧ z = lorentzResponse F fm fR κ }

@[simp]
lemma mem_lorentzFeasibleSet_iff (F fm : ℝ) (z : ℂ) :
    z ∈ lorentzFeasibleSet F fm ↔
      ∃ (fR κ : ℝ), 0 < fR ∧ 0 < κ ∧ z = lorentzResponse F fm fR κ := Iff.rfl

lemma lorentzResponse_mem_lorentzFeasibleSet (F fm : ℝ) {fR κ : ℝ}
    (hfR : 0 < fR) (hκ : 0 < κ) :
    lorentzResponse F fm fR κ ∈ lorentzFeasibleSet F fm :=
  ⟨fR, κ, hfR, hκ, rfl⟩

/-- Narrowband frequency-flat Lorentzian approximation set
$\{ \frac{j + e^{j\phi}}{2} \mid \phi \in [0, 2\pi] \}$ (`Section II-A2`). -/
@[expose]
noncomputable def freqFlatSet : Set ℂ :=
  { z : ℂ | ∃ φ : ℝ, 0 ≤ φ ∧ φ ≤ 2 * Real.pi ∧
    z = (Complex.I + Complex.exp (Complex.I * (φ : ℂ))) / 2 }

@[simp]
lemma mem_freqFlatSet_iff (z : ℂ) :
    z ∈ freqFlatSet ↔
      ∃ φ : ℝ, 0 ≤ φ ∧ φ ≤ 2 * Real.pi ∧
        z = (Complex.I + Complex.exp (Complex.I * (φ : ℂ))) / 2 := Iff.rfl

/-- Rayleigh distance $d^{\mathsf F} = \frac{2 D^2}{\lambda^{\mathsf c}}$ defining the near-field
boundary for antenna aperture diameter $D$ and carrier wavelength $\lambda^{\mathsf c}$
(`Section II-B`). -/
noncomputable def rayleighDistance (D lamc : ℝ) : ℝ :=
  2 * D ^ 2 / lamc

lemma rayleighDistance_def (D lamc : ℝ) :
    rayleighDistance D lamc = 2 * D ^ 2 / lamc := by
  simp only [rayleighDistance]

/-- Element radiation pattern $T(\Theta)$ with boresight gain parameter $b$ ($b = 2$ for dipole
elements): $2(b + 1)\cos^b(\theta)$ for $\theta \in [0, \pi/2]$ and $0$ otherwise (`eq3`). -/
noncomputable def radiationPattern (b θ : ℝ) : ℝ :=
  if 0 ≤ θ ∧ θ ≤ Real.pi / 2 then 2 * (b + 1) * Real.cos θ ^ b else 0

lemma radiationPattern_def (b θ : ℝ) :
    radiationPattern b θ =
      if 0 ≤ θ ∧ θ ≤ Real.pi / 2 then 2 * (b + 1) * Real.cos θ ^ b else 0 := by
  simp only [radiationPattern]

/-- Nonnegativity of the element radiation pattern whenever $b \ge -1$. -/
lemma radiationPattern_nonneg {b : ℝ} (hb : -1 ≤ b) (θ : ℝ) :
    0 ≤ radiationPattern b θ := by
  rw [radiationPattern_def]
  split_ifs with h
  · have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos, h.1], h.2⟩
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Real.rpow_nonneg hcos b)
  · exact le_rfl

/-- Near-field free-space channel gain
$\Omega_m(\mathbf{p}^{\mathsf t}, \mathbf{p}^{\mathsf u}) =
  \sqrt{T(\Theta)} \frac{c}{4\pi f_m \Vert \mathbf{p}^{\mathsf u} - \mathbf{p}^{\mathsf t} \Vert}$
(`eq2`). -/
noncomputable def nearFieldGain (b c fm θ : ℝ)
    (pt pu : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt (radiationPattern b θ) * (c / (4 * Real.pi * fm * dist pu pt))

lemma nearFieldGain_def (b c fm θ : ℝ) (pt pu : EuclideanSpace ℝ (Fin 3)) :
    nearFieldGain b c fm θ pt pu =
      Real.sqrt (radiationPattern b θ) * (c / (4 * Real.pi * fm * dist pu pt)) := by
  simp only [nearFieldGain]

/-- Nonnegativity of the near-field channel gain for $c \ge 0$ and $f_m > 0$. -/
lemma nearFieldGain_nonneg (b : ℝ) {c fm : ℝ} (hc : 0 ≤ c) (hfm : 0 < fm)
    (θ : ℝ) (pt pu : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ nearFieldGain b c fm θ pt pu := by
  rw [nearFieldGain_def]
  refine mul_nonneg (Real.sqrt_nonneg _) (div_nonneg hc ?_)
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hfm.le) dist_nonneg

/-- Near-field wideband channel vector $\mathbf{g}_m \in \mathbb{C}^N$ from the DMA elements
to a receiver at $\mathbf{p}^{\mathsf u}$ at subcarrier frequency $f_m$ (`eq1`). -/
noncomputable def nearFieldChannel {Nd Ne : ℕ} (b c fm : ℝ)
    (θ : Fin Nd → Fin Ne → ℝ)
    (pt : Fin Nd → Fin Ne → EuclideanSpace ℝ (Fin 3))
    (pu : EuclideanSpace ℝ (Fin 3)) : Fin Nd × Fin Ne → ℂ :=
  fun p ↦ (nearFieldGain b c fm (θ p.1 p.2) (pt p.1 p.2) pu : ℂ) *
    Complex.exp (-Complex.I * ((2 * Real.pi * fm / c * dist pu (pt p.1 p.2) : ℝ) : ℂ))

@[simp]
lemma nearFieldChannel_apply {Nd Ne : ℕ} (b c fm : ℝ)
    (θ : Fin Nd → Fin Ne → ℝ)
    (pt : Fin Nd → Fin Ne → EuclideanSpace ℝ (Fin 3))
    (pu : EuclideanSpace ℝ (Fin 3)) (p : Fin Nd × Fin Ne) :
    nearFieldChannel b c fm θ pt pu p =
      (nearFieldGain b c fm (θ p.1 p.2) (pt p.1 p.2) pu : ℂ) *
        Complex.exp (-Complex.I * ((2 * Real.pi * fm / c * dist pu (pt p.1 p.2) : ℝ) : ℂ)) := by
  simp only [nearFieldChannel]

/-- End-to-end two-way radar target channel matrix
$\mathbf{G}_m^{\mathsf r} =
  \zeta_m^{\mathsf r} \mathbf{g}_m^{\mathsf r} (\mathbf{g}_m^{\mathsf r})^H$
in $\mathbb{C}^{N \times N}$ (`Section II-C`). -/
def radarChannelMatrix {Nd Ne : ℕ} (ζr : ℂ)
    (gr : Fin Nd × Fin Ne → ℂ) : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ :=
  Matrix.of fun p₁ p₂ ↦ ζr * gr p₁ * star (gr p₂)

@[simp]
lemma radarChannelMatrix_apply {Nd Ne : ℕ} (ζr : ℂ)
    (gr : Fin Nd × Fin Ne → ℂ) (p₁ p₂ : Fin Nd × Fin Ne) :
    radarChannelMatrix ζr gr p₁ p₂ = ζr * gr p₁ * star (gr p₂) := by
  simp only [radarChannelMatrix, Matrix.of_apply]

/-- Joint digital precoding matrix
$\mathbf{W}_m = [\mathbf{W}_m^{\mathsf r}\ \mathbf{W}_m^{\mathsf u}] \in
  \mathbb{C}^{N^{\mathsf d} \times (N^{\mathsf d} + K)}$
combining radar sensing and communication beamforming columns (`Section II-C`). -/
def jointPrecodingMatrix {Nd K : ℕ}
    (Wr : Matrix (Fin Nd) (Fin Nd) ℂ)
    (Wu : Matrix (Fin Nd) (Fin K) ℂ) : Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ :=
  fun n ↦ Sum.elim (Wr n) (Wu n)

lemma jointPrecodingMatrix_def {Nd K : ℕ}
    (Wr : Matrix (Fin Nd) (Fin Nd) ℂ)
    (Wu : Matrix (Fin Nd) (Fin K) ℂ) :
    jointPrecodingMatrix Wr Wu = fun n ↦ Sum.elim (Wr n) (Wu n) := by
  unfold jointPrecodingMatrix; rfl

@[simp]
lemma jointPrecodingMatrix_inl {Nd K : ℕ}
    (Wr : Matrix (Fin Nd) (Fin Nd) ℂ) (Wu : Matrix (Fin Nd) (Fin K) ℂ)
    (n j : Fin Nd) :
    jointPrecodingMatrix Wr Wu n (Sum.inl j) = Wr n j := by
  simp only [jointPrecodingMatrix]; rfl

@[simp]
lemma jointPrecodingMatrix_inr {Nd K : ℕ}
    (Wr : Matrix (Fin Nd) (Fin Nd) ℂ) (Wu : Matrix (Fin Nd) (Fin K) ℂ)
    (n : Fin Nd) (k : Fin K) :
    jointPrecodingMatrix Wr Wu n (Sum.inr k) = Wu n k := by
  simp only [jointPrecodingMatrix]; rfl

/-- Radar-sensing block
$\mathbf{W}_m^{\mathsf r} \in \mathbb{C}^{N^{\mathsf d} \times N^{\mathsf d}}$
extracted from a joint precoding matrix $\mathbf{W}_m$. -/
def wrBlock {Nd K : ℕ} (W : Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ) :
    Matrix (Fin Nd) (Fin Nd) ℂ :=
  fun n j ↦ W n (Sum.inl j)

@[simp]
lemma wrBlock_apply {Nd K : ℕ} (W : Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ) (n j : Fin Nd) :
    wrBlock W n j = W n (Sum.inl j) := by
  simp only [wrBlock]

@[simp]
lemma wrBlock_jointPrecodingMatrix {Nd K : ℕ}
    (Wr : Matrix (Fin Nd) (Fin Nd) ℂ) (Wu : Matrix (Fin Nd) (Fin K) ℂ) :
    wrBlock (jointPrecodingMatrix Wr Wu) = Wr := by
  ext n j
  simp [wrBlock, jointPrecodingMatrix]

/-- Communication-beamforming block
$\mathbf{W}_m^{\mathsf u} \in \mathbb{C}^{N^{\mathsf d} \times K}$
extracted from a joint precoding matrix $\mathbf{W}_m$. -/
def wuBlock {Nd K : ℕ} (W : Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ) :
    Matrix (Fin Nd) (Fin K) ℂ :=
  fun n k ↦ W n (Sum.inr k)

@[simp]
lemma wuBlock_apply {Nd K : ℕ} (W : Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ) (n : Fin Nd) (k : Fin K) :
    wuBlock W n k = W n (Sum.inr k) := by
  simp only [wuBlock]

@[simp]
lemma wuBlock_jointPrecodingMatrix {Nd K : ℕ}
    (Wr : Matrix (Fin Nd) (Fin Nd) ℂ) (Wu : Matrix (Fin Nd) (Fin K) ℂ) :
    wuBlock (jointPrecodingMatrix Wr Wu) = Wu := by
  ext n k
  simp [wuBlock, jointPrecodingMatrix]

@[simp]
lemma jointPrecodingMatrix_wrBlock_wuBlock {Nd K : ℕ}
    (W : Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ) :
    jointPrecodingMatrix (wrBlock W) (wuBlock W) = W := by
  ext n c
  cases c <;> simp [jointPrecodingMatrix, wrBlock, wuBlock]

/-- Effective transmit covariance matrix
$\mathbf{R}_m = \mathbf{H}_m \mathbf{Q}_m \mathbf{W}_m \mathbf{W}_m^H \mathbf{Q}_m^H \mathbf{H}_m^H$
in $\mathbb{C}^{N \times N}$ at subcarrier $m$ (`eq9`). -/
def transmitCovMatrix {Nd Ne K : ℕ}
    (H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (Q : Matrix (Fin Nd × Fin Ne) (Fin Nd) ℂ)
    (W : Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ) :
    Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ :=
  H * Q * W * Wᴴ * Qᴴ * Hᴴ

lemma transmitCovMatrix_def {Nd Ne K : ℕ}
    (H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (Q : Matrix (Fin Nd × Fin Ne) (Fin Nd) ℂ)
    (W : Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ) :
    transmitCovMatrix H Q W = H * Q * W * Wᴴ * Qᴴ * Hᴴ := by
  simp only [transmitCovMatrix]

/-- Squared Frobenius norm
$\Vert \mathbf{A} \Vert_{\mathcal{F}}^2 = \sum_{p,c} \vert A_{p,c} \vert^2$
of a complex matrix. -/
noncomputable def frobNormSq {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℂ) : ℝ :=
  ∑ p : α, ∑ c : β, Complex.normSq (A p c)

lemma frobNormSq_def {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℂ) :
    frobNormSq A = ∑ p : α, ∑ c : β, Complex.normSq (A p c) := by
  simp only [frobNormSq]

lemma frobNormSq_nonneg {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℂ) :
    0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

/-- Trace identity $\mathrm{tr}(\mathbf{A} \mathbf{A}^H) = \Vert \mathbf{A} \Vert_{\mathcal{F}}^2$
for any finite complex matrix. -/
lemma trace_mul_conjTranspose_eq_frobNormSq {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℂ) :
    Matrix.trace (A * Aᴴ) = (frobNormSq A : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    frobNormSq_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj]

/-- Radar target signal-to-noise ratio
$\gamma_m^{\mathsf r} = \frac{1}{N \tilde{\sigma}_m^2}
  \mathrm{tr}(\mathbf{G}_m^{\mathsf r} \mathbf{R}_m (\mathbf{G}_m^{\mathsf r})^H)$
at subcarrier $m$, with $N = N^{\mathsf d} N^{\mathsf e}$ (`eq11`). -/
noncomputable def radarSNR {Nd Ne K : ℕ} (σtildeSq : ℝ)
    (Gr : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (Q : Matrix (Fin Nd × Fin Ne) (Fin Nd) ℂ)
    (W : Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ) : ℝ :=
  (1 / (((Nd * Ne : ℕ) : ℝ) * σtildeSq)) *
    Complex.re (Matrix.trace (Gr * transmitCovMatrix H Q W * Grᴴ))

lemma radarSNR_def {Nd Ne K : ℕ} (σtildeSq : ℝ)
    (Gr : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (Q : Matrix (Fin Nd × Fin Ne) (Fin Nd) ℂ)
    (W : Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ) :
    radarSNR σtildeSq Gr H Q W =
      (1 / (((Nd * Ne : ℕ) : ℝ) * σtildeSq)) *
        Complex.re (Matrix.trace (Gr * transmitCovMatrix H Q W * Grᴴ)) := by
  simp only [radarSNR]

/-- The radar trace
$\mathrm{tr}(\mathbf{G}_m^{\mathsf r} \mathbf{R}_m (\mathbf{G}_m^{\mathsf r})^H)$
equals the squared Frobenius norm
$\Vert \mathbf{G}_m^{\mathsf r} \mathbf{H}_m \mathbf{Q}_m \mathbf{W}_m \Vert_{\mathcal{F}}^2$,
and in particular has zero imaginary part. -/
lemma trace_radarCov_eq_frobNormSq {Nd Ne K : ℕ}
    (Gr : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (Q : Matrix (Fin Nd × Fin Ne) (Fin Nd) ℂ)
    (W : Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ) :
    Matrix.trace (Gr * transmitCovMatrix H Q W * Grᴴ) =
      (frobNormSq (Gr * H * Q * W) : ℂ) := by
  have hmul :
      Gr * transmitCovMatrix H Q W * Grᴴ =
        (Gr * H * Q * W) * (Gr * H * Q * W)ᴴ := by
    rw [transmitCovMatrix_def]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hmul, trace_mul_conjTranspose_eq_frobNormSq]

lemma radarSNR_nonneg {Nd Ne K : ℕ} {σtildeSq : ℝ} (hσ : 0 ≤ σtildeSq)
    (Gr : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (Q : Matrix (Fin Nd × Fin Ne) (Fin Nd) ℂ)
    (W : Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ) :
    0 ≤ radarSNR σtildeSq Gr H Q W := by
  rw [radarSNR_def, trace_radarCov_eq_frobNormSq, Complex.ofReal_re]
  exact mul_nonneg (div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) hσ))
    (frobNormSq_nonneg _)

/-- Effective cascaded channel vector
$\mathbf{v}_{m,k} = (\mathbf{g}_{m,k}^{\mathsf u})^H \mathbf{H}_m \mathbf{Q}_m \in
  \mathbb{C}^{1 \times N^{\mathsf d}}$
for user $k$ at subcarrier $m$ (`eq13`). -/
def effUserChannel {Nd Ne : ℕ}
    (gu : Fin Nd × Fin Ne → ℂ)
    (H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (Q : Matrix (Fin Nd × Fin Ne) (Fin Nd) ℂ) : Fin Nd → ℂ :=
  fun n ↦ ∑ p : Fin Nd × Fin Ne, star (gu p) * (H * Q) p n

@[simp]
lemma effUserChannel_apply {Nd Ne : ℕ}
    (gu : Fin Nd × Fin Ne → ℂ)
    (H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (Q : Matrix (Fin Nd × Fin Ne) (Fin Nd) ℂ) (n : Fin Nd) :
    effUserChannel gu H Q n = ∑ p : Fin Nd × Fin Ne, star (gu p) * (H * Q) p n := by
  simp only [effUserChannel]

/-- Interference-plus-noise denominator $A_{m,k}$ for user $k$ at subcarrier $m$:
$\sum_{i \neq k} \vert \mathbf{v}_{m,k} \mathbf{w}_{m,i}^{\mathsf u} \vert^2 +
  \sum_{j=1}^{N^{\mathsf d}} \vert \mathbf{v}_{m,k} \mathbf{w}_{m,j}^{\mathsf r} \vert^2 +
  \sigma_{m,k}^2$ (`Theorem 1`). -/
noncomputable def userSINRDenom {Nd K : ℕ}
    (v : Fin Nd → ℂ)
    (Wu : Matrix (Fin Nd) (Fin K) ℂ)
    (Wr : Matrix (Fin Nd) (Fin Nd) ℂ)
    (σSq : ℝ) (k : Fin K) : ℝ :=
  (∑ i ∈ Finset.univ.erase k, Complex.normSq (∑ n : Fin Nd, v n * Wu n i)) +
    (∑ j : Fin Nd, Complex.normSq (∑ n : Fin Nd, v n * Wr n j)) + σSq

lemma userSINRDenom_def {Nd K : ℕ}
    (v : Fin Nd → ℂ)
    (Wu : Matrix (Fin Nd) (Fin K) ℂ)
    (Wr : Matrix (Fin Nd) (Fin Nd) ℂ)
    (σSq : ℝ) (k : Fin K) :
    userSINRDenom v Wu Wr σSq k =
      (∑ i ∈ Finset.univ.erase k, Complex.normSq (∑ n : Fin Nd, v n * Wu n i)) +
        (∑ j : Fin Nd, Complex.normSq (∑ n : Fin Nd, v n * Wr n j)) + σSq := by
  simp only [userSINRDenom]

lemma userSINRDenom_pos {Nd K : ℕ}
    (v : Fin Nd → ℂ)
    (Wu : Matrix (Fin Nd) (Fin K) ℂ)
    (Wr : Matrix (Fin Nd) (Fin Nd) ℂ)
    {σSq : ℝ} (hσ : 0 < σSq) (k : Fin K) :
    0 < userSINRDenom v Wu Wr σSq k := by
  rw [userSINRDenom_def]
  have h1 : 0 ≤ ∑ i ∈ Finset.univ.erase k, Complex.normSq (∑ n : Fin Nd, v n * Wu n i) :=
    Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have h2 : 0 ≤ ∑ j : Fin Nd, Complex.normSq (∑ n : Fin Nd, v n * Wr n j) :=
    Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  linarith

/-- Communication signal-to-interference-plus-noise ratio $\gamma_{m,k}^{\mathsf u}$ of user $k$
at subcarrier $m$ (`eq13`). -/
noncomputable def userSINR {Nd K : ℕ}
    (v : Fin Nd → ℂ)
    (Wu : Matrix (Fin Nd) (Fin K) ℂ)
    (Wr : Matrix (Fin Nd) (Fin Nd) ℂ)
    (σSq : ℝ) (k : Fin K) : ℝ :=
  Complex.normSq (∑ n : Fin Nd, v n * Wu n k) / userSINRDenom v Wu Wr σSq k

lemma userSINR_def {Nd K : ℕ}
    (v : Fin Nd → ℂ)
    (Wu : Matrix (Fin Nd) (Fin K) ℂ)
    (Wr : Matrix (Fin Nd) (Fin Nd) ℂ)
    (σSq : ℝ) (k : Fin K) :
    userSINR v Wu Wr σSq k =
      Complex.normSq (∑ n : Fin Nd, v n * Wu n k) / userSINRDenom v Wu Wr σSq k := by
  simp only [userSINR]

lemma userSINR_nonneg {Nd K : ℕ}
    (v : Fin Nd → ℂ)
    (Wu : Matrix (Fin Nd) (Fin K) ℂ)
    (Wr : Matrix (Fin Nd) (Fin Nd) ℂ)
    {σSq : ℝ} (hσ : 0 < σSq) (k : Fin K) :
    0 ≤ userSINR v Wu Wr σSq k :=
  div_nonneg (Complex.normSq_nonneg _) (le_of_lt (userSINRDenom_pos v Wu Wr hσ k))

/-- System-level communication user SINR $\gamma_{m,k}^{\mathsf u}$ evaluated at the DMA
Lorentzian parameters $(\mathbf{f}^{\mathsf R}, \boldsymbol{\kappa})$ and joint precoder
$\mathbf{W}_m$ (`eq13`). -/
noncomputable def systemUserSINR {Nd Ne K M : ℕ}
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ)
    (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (σuSq : Fin M → Fin K → ℝ) (m : Fin M) (k : Fin K) : ℝ :=
  userSINR (effUserChannel (gu m k) (H m) (dmaWeightMatrix F (fm m) fR κ))
    (wuBlock (W m)) (wrBlock (W m)) (σuSq m k) k

lemma systemUserSINR_def {Nd Ne K M : ℕ}
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ)
    (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (σuSq : Fin M → Fin K → ℝ) (m : Fin M) (k : Fin K) :
    systemUserSINR gu H F fm fR κ W σuSq m k =
      userSINR (effUserChannel (gu m k) (H m) (dmaWeightMatrix F (fm m) fR κ))
        (wuBlock (W m)) (wrBlock (W m)) (σuSq m k) k := by
  simp only [systemUserSINR]

/-- System-level radar SNR $\gamma_m^{\mathsf r}$ evaluated at the DMA Lorentzian parameters
$(\mathbf{f}^{\mathsf R}, \boldsymbol{\kappa})$ and joint precoder $\mathbf{W}_m$ (`eq11`). -/
noncomputable def systemRadarSNR {Nd Ne K M : ℕ}
    (σrSq : Fin M → ℝ)
    (Gr H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ)
    (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ) (m : Fin M) : ℝ :=
  radarSNR (σrSq m) (Gr m) (H m) (dmaWeightMatrix F (fm m) fR κ) (W m)

lemma systemRadarSNR_def {Nd Ne K M : ℕ}
    (σrSq : Fin M → ℝ)
    (Gr H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ)
    (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ) (m : Fin M) :
    systemRadarSNR σrSq Gr H F fm fR κ W m =
      radarSNR (σrSq m) (Gr m) (H m) (dmaWeightMatrix F (fm m) fR κ) (W m) := by
  simp only [systemRadarSNR]

/-- Total transmit power consumption
$P = \sum_{m=1}^M \Vert \mathbf{H}_m \mathbf{Q}_m \mathbf{W}_m \Vert_{\mathcal{F}}^2$
across all $M$ subcarriers (`Section II-C`). -/
noncomputable def systemPower {Nd Ne K M : ℕ}
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (Q : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd) ℂ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ) : ℝ :=
  ∑ m : Fin M, frobNormSq (H m * Q m * W m)

lemma systemPower_def {Nd Ne K M : ℕ}
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (Q : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd) ℂ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ) :
    systemPower H Q W = ∑ m : Fin M, frobNormSq (H m * Q m * W m) := by
  simp only [systemPower]

lemma systemPower_nonneg {Nd Ne K M : ℕ}
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (Q : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd) ℂ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ) :
    0 ≤ systemPower H Q W :=
  Finset.sum_nonneg fun _ _ ↦ frobNormSq_nonneg _

/-- Logarithmic QoS barrier penalty
$\Lambda = \sum_{k=1}^K \ln\!\left(\sum_{m=1}^M \gamma_{m,k}^{\mathsf u} -
  \Gamma_k^{\mathsf{min}}\right)$ (`eq16`). -/
noncomputable def qosBarrier {K M : ℕ}
    (γu : Fin M → Fin K → ℝ) (Γmin : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, Real.log ((∑ m : Fin M, γu m k) - Γmin k)

lemma qosBarrier_def {K M : ℕ}
    (γu : Fin M → Fin K → ℝ) (Γmin : Fin K → ℝ) :
    qosBarrier γu Γmin = ∑ k : Fin K, Real.log ((∑ m : Fin M, γu m k) - Γmin k) := by
  simp only [qosBarrier]

/-- Weighted ISAC objective
$\xi \sum_{m=1}^M \sum_{k=1}^K \gamma_{m,k}^{\mathsf u} +
  (1 - \xi) \sum_{m=1}^M \gamma_m^{\mathsf r}$ (`eq15a`). -/
noncomputable def objective15 {K M : ℕ} (ξ : ℝ)
    (γu : Fin M → Fin K → ℝ) (γr : Fin M → ℝ) : ℝ :=
  ξ * (∑ m : Fin M, ∑ k : Fin K, γu m k) + (1 - ξ) * (∑ m : Fin M, γr m)

lemma objective15_def {K M : ℕ} (ξ : ℝ)
    (γu : Fin M → Fin K → ℝ) (γr : Fin M → ℝ) :
    objective15 ξ γu γr =
      ξ * (∑ m : Fin M, ∑ k : Fin K, γu m k) + (1 - ξ) * (∑ m : Fin M, γr m) := by
  simp only [objective15]

/-- Penalized ISAC objective
$f(\mathbf{f}^{\mathsf R}, \boldsymbol{\kappa}, \mathbf{W}) =
  \xi \gamma^{\mathsf u,\mathsf{tot}} + (1 - \xi)\gamma^{\mathsf r,\mathsf{tot}} +
  \omega \Lambda$ (`eq16a`). -/
noncomputable def objective16 {K M : ℕ} (ξ ω : ℝ)
    (γu : Fin M → Fin K → ℝ) (γr : Fin M → ℝ) (Γmin : Fin K → ℝ) : ℝ :=
  objective15 ξ γu γr + ω * qosBarrier γu Γmin

lemma objective16_def {K M : ℕ} (ξ ω : ℝ)
    (γu : Fin M → Fin K → ℝ) (γr : Fin M → ℝ) (Γmin : Fin K → ℝ) :
    objective16 ξ ω γu γr Γmin = objective15 ξ γu γr + ω * qosBarrier γu Γmin := by
  simp only [objective16]

/-- Full system penalized objective $f(\mathbf{f}^{\mathsf R}, \boldsymbol{\kappa}, \mathbf{W})$
evaluated directly on the DMA system parameters (`eq16a`). -/
noncomputable def systemObjective16 {Nd Ne K M : ℕ} (ξ ω : ℝ)
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (Gr H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ)
    (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (σuSq : Fin M → Fin K → ℝ) (σrSq : Fin M → ℝ) (Γmin : Fin K → ℝ) : ℝ :=
  objective16 ξ ω (systemUserSINR gu H F fm fR κ W σuSq)
    (systemRadarSNR σrSq Gr H F fm fR κ W) Γmin

lemma systemObjective16_def {Nd Ne K M : ℕ} (ξ ω : ℝ)
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (Gr H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ)
    (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (σuSq : Fin M → Fin K → ℝ) (σrSq : Fin M → ℝ) (Γmin : Fin K → ℝ) :
    systemObjective16 ξ ω gu Gr H F fm fR κ W σuSq σrSq Γmin =
      objective16 ξ ω (systemUserSINR gu H F fm fR κ W σuSq)
        (systemRadarSNR σrSq Gr H F fm fR κ W) Γmin := by
  simp only [systemObjective16]

/-- Feasibility predicate for the constrained wideband ISAC beamforming problem
(`eq15b`–`eq15d`), evaluating user SINRs directly via `systemUserSINR`. -/
@[expose]
def IsFeasible15 {Nd Ne K M : ℕ}
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ)
    (fm : Fin M → ℝ)
    (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (σuSq : Fin M → Fin K → ℝ)
    (Pmax : ℝ) (Γmin : Fin K → ℝ) : Prop :=
  systemPower H (fun m ↦ dmaWeightMatrix F (fm m) fR κ) W ≤ Pmax ∧
  (∀ (m : Fin M) (i : Fin Nd) (l : Fin Ne),
    lorentzResponse (F i l) (fm m) (fR i l) (κ i l) ∈ lorentzFeasibleSet (F i l) (fm m)) ∧
  (∀ k : Fin K, Γmin k ≤ ∑ m : Fin M, systemUserSINR gu H F fm fR κ W σuSq m k)

lemma isFeasible15_iff {Nd Ne K M : ℕ}
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ)
    (fm : Fin M → ℝ)
    (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (σuSq : Fin M → Fin K → ℝ)
    (Pmax : ℝ) (Γmin : Fin K → ℝ) :
    IsFeasible15 gu H F fm fR κ W σuSq Pmax Γmin ↔
      systemPower H (fun m ↦ dmaWeightMatrix F (fm m) fR κ) W ≤ Pmax ∧
      (∀ (m : Fin M) (i : Fin Nd) (l : Fin Ne),
        lorentzResponse (F i l) (fm m) (fR i l) (κ i l) ∈ lorentzFeasibleSet (F i l) (fm m)) ∧
      (∀ k : Fin K, Γmin k ≤ ∑ m : Fin M, systemUserSINR gu H F fm fR κ W σuSq m k) :=
  Iff.rfl

/-- Strict interior domain for the logarithmic QoS penalty $\Lambda$ (`eq16`), ensuring each
barrier argument $\sum_{m=1}^M \gamma_{m,k}^{\mathsf u} - \Gamma_k^{\mathsf{min}}$ is strictly
positive so `Real.log` is smooth. -/
@[expose]
def IsBarrierDomain {K M : ℕ} (γu : Fin M → Fin K → ℝ) (Γmin : Fin K → ℝ) : Prop :=
  ∀ k : Fin K, Γmin k < ∑ m : Fin M, γu m k

lemma isBarrierDomain_iff {K M : ℕ} (γu : Fin M → Fin K → ℝ) (Γmin : Fin K → ℝ) :
    IsBarrierDomain γu Γmin ↔ ∀ k : Fin K, Γmin k < ∑ m : Fin M, γu m k := Iff.rfl

end Papers.arxiv_2607_03389
