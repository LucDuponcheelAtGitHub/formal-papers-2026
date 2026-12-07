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

public import Papers.arxiv_2607_03389.Reformulations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Closed-Form Lorentzian Gradients for Resonance Frequencies and Damping Factors

This module formalizes Theorems 1 and 2 together with Appendices A and B of Gharagezlou et al.,
deriving the exact closed-form gradients of the aggregate communication user SINR
$\gamma^{\mathsf u,\mathsf{tot}}$, the aggregate radar target SNR $\gamma^{\mathsf r,\mathsf{tot}}$,
and the logarithmic QoS barrier $\Lambda$ with respect to the DMA element resonance frequencies
$\mathbf{f}^{\mathsf R}$ and damping factors $\boldsymbol{\kappa}$.

## Main declarations

- `bVec` and `pVec`: elementwise Lorentzian derivative vectors $\mathbf{b}_m$ and $\mathbf{p}_m$
  with respect to $\mathbf{f}^{\mathsf R}$ and $\boldsymbol{\kappa}$ (`Theorem 1`, `Theorem 2`).
- `uFull`, `uHat`, `tFull`, `tHat`, and `desiredNumD`: full and active-support-reduced vectors
  $\mathbf{u}_{m,k}, \hat{\mathbf{u}}_{m,k}, \mathbf{t}_{m,k}, \hat{\mathbf{t}}_{m,k}$ and desired
  signal power $D_{m,k}$, with `uHat_eq_reduced_support` and `tHat_eq_reduced_support`.
- `gradFRUserSINR`, `gradFRUserSINRTot`, `gradFRRadarSNRTot`, and `gradFRBarrier`: closed-form
  gradients with respect to $\mathbf{f}^{\mathsf R}$ (`eq29`–`eq31`, `eqA1`–`eqA3`).
- `gradKappaUserSINR`, `gradKappaUserSINRTot`, `gradKappaRadarSNRTot`, and `gradKappaBarrier`:
  closed-form gradients with respect to $\boldsymbol{\kappa}$ (`eq32`–`eq34`, `eqB1`–`eqB3`).
- `gradFR_userSINR_spec`, `gradFR_userSINRTot_eq`, `gradFR_radarSNRTot_eq`, `gradFR_barrier_eq`,
  `gradKappa_userSINR_spec`, `gradKappa_userSINRTot_eq`, `gradKappa_radarSNRTot_eq`, and
  `gradKappa_barrier_eq`: exact Fréchet derivative identities (`fderiv ℝ`) verifying Theorems 1–2.
- `gradFR_radarSNRTot_eq30_counterexample`: concrete $N^{\mathsf d} = 1, N^{\mathsf e} = 2$
  counterexample showing why $(\mathbf{B}_m \otimes \mathbf{I}_{N^{\mathsf e}})$ in Eq. (17)
  must be $(\mathbf{B}_m^T \otimes \mathbf{J}_{N^{\mathsf e}})$.

## Source correspondence

- `main.tex` (`arXiv:2607.03389v1`), Section III-A Theorem 1 (Eqs. (16)–(18)),
  Appendix A (Eqs. (34)–(37)), Theorem 2 (Eqs. (20)–(22)), and Appendix B
  (Eqs. (38)–(40)).

## Formalization Notes

- Equations (17) and (21) (`main.tex:311, 347`, and Eq. (36) at `main.tex:728`) inherit the
  Kronecker kernel $(\mathbf{B}_m \otimes \mathbf{I}_{N^{\mathsf e}}) \odot \mathbf{E}_m$
  from Eq. (33) instead of
  $(\mathbf{B}_m^T \otimes \mathbf{J}_{N^{\mathsf e}}) \odot \mathbf{E}_m$. See
  `gradFR_radarSNRTot_eq30_counterexample` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2607_03389

open scoped Matrix ComplexConjugate Topology

/-- Elementwise Lorentzian derivative vector
$\mathbf{b}_m = [b_{m,1,1}, \dots, b_{m,N^{\mathsf d}, N^{\mathsf e}}]^T \in \mathbb{C}^N$
with respect to the resonance frequencies $\mathbf{f}^{\mathsf R}$ (`Theorem 1`, `eqA1`). -/
noncomputable def bVec {Nd Ne : ℕ} (F : Fin Nd → Fin Ne → ℝ) (fm : ℝ)
    (fR κ : Fin Nd → Fin Ne → ℝ) : Fin Nd × Fin Ne → ℂ :=
  fun p ↦ lorentzDerivFR (F p.1 p.2) fm (fR p.1 p.2) (κ p.1 p.2)

@[simp]
lemma bVec_apply {Nd Ne : ℕ} (F : Fin Nd → Fin Ne → ℝ) (fm : ℝ)
    (fR κ : Fin Nd → Fin Ne → ℝ) (p : Fin Nd × Fin Ne) :
    bVec F fm fR κ p = lorentzDerivFR (F p.1 p.2) fm (fR p.1 p.2) (κ p.1 p.2) := by
  simp only [bVec]

/-- Elementwise Lorentzian derivative vector
$\mathbf{p}_m = [p_{m,1,1}, \dots, p_{m,N^{\mathsf d}, N^{\mathsf e}}]^T \in \mathbb{C}^N$
with respect to the damping factors $\boldsymbol{\kappa}$ (`Theorem 2`, `eqB1`). -/
noncomputable def pVec {Nd Ne : ℕ} (F : Fin Nd → Fin Ne → ℝ) (fm : ℝ)
    (fR κ : Fin Nd → Fin Ne → ℝ) : Fin Nd × Fin Ne → ℂ :=
  fun p ↦ lorentzDerivKappa (F p.1 p.2) fm (fR p.1 p.2) (κ p.1 p.2)

@[simp]
lemma pVec_apply {Nd Ne : ℕ} (F : Fin Nd → Fin Ne → ℝ) (fm : ℝ)
    (fR κ : Fin Nd → Fin Ne → ℝ) (p : Fin Nd × Fin Ne) :
    pVec F fm fR κ p = lorentzDerivKappa (F p.1 p.2) fm (fR p.1 p.2) (κ p.1 p.2) := by
  simp only [pVec]

/-- Full desired-signal gradient vector
$\mathbf{u}_{m,k} = (\mathbf{z}_{m,k,k}^{\mathsf u})^H \mathbf{z}_{m,k,k}^{\mathsf u} \mathbf{q}_m
  \in \mathbb{C}^{N^{\mathsf d} N}$ (`Theorem 1`). -/
noncomputable def uFull {Nd Ne K : ℕ} (gu : Fin Nd × Fin Ne → ℂ)
    (H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ) (F : Fin Nd → Fin Ne → ℝ) (fm : ℝ)
    (fR κ : Fin Nd → Fin Ne → ℝ) (Wu : Matrix (Fin Nd) (Fin K) ℂ) (k : Fin K) :
    Fin Nd × (Fin Nd × Fin Ne) → ℂ :=
  fun α ↦ star (kroneckerRowChannel (fun n ↦ Wu n k) gu H α) *
    ∑ β, kroneckerRowChannel (fun n ↦ Wu n k) gu H β * vecMatrix (dmaWeightMatrix F fm fR κ) β

@[simp]
lemma uFull_apply {Nd Ne K : ℕ} (gu : Fin Nd × Fin Ne → ℂ)
    (H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ) (F : Fin Nd → Fin Ne → ℝ) (fm : ℝ)
    (fR κ : Fin Nd → Fin Ne → ℝ) (Wu : Matrix (Fin Nd) (Fin K) ℂ) (k : Fin K)
    (α : Fin Nd × (Fin Nd × Fin Ne)) :
    uFull gu H F fm fR κ Wu k α = star (kroneckerRowChannel (fun n ↦ Wu n k) gu H α) *
      ∑ β, kroneckerRowChannel (fun n ↦ Wu n k) gu H β *
        vecMatrix (dmaWeightMatrix F fm fR κ) β := by
  simp only [uFull]

/-- Reduced desired-signal gradient vector
$\hat{\mathbf{u}}_{m,k} =
  (\hat{\mathbf{z}}_{m,k,k}^{\mathsf u})^H \hat{\mathbf{z}}_{m,k,k}^{\mathsf u} \hat{\mathbf{q}}_m
  \in \mathbb{C}^N$ obtained by restricting $\mathbf{u}_{m,k}$ to $\mathcal{I}_m$ (`Theorem 1`). -/
noncomputable def uHat {Nd Ne K : ℕ} (gu : Fin Nd × Fin Ne → ℂ)
    (H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ) (F : Fin Nd → Fin Ne → ℝ) (fm : ℝ)
    (fR κ : Fin Nd → Fin Ne → ℝ) (Wu : Matrix (Fin Nd) (Fin K) ℂ) (k : Fin K) :
    Fin Nd × Fin Ne → ℂ :=
  fun p ↦ star (reducedChannelVec (fun n ↦ Wu n k) gu H p) *
    ∑ p', reducedChannelVec (fun n ↦ Wu n k) gu H p' * qHat F fm fR κ p'

@[simp]
lemma uHat_apply {Nd Ne K : ℕ} (gu : Fin Nd × Fin Ne → ℂ)
    (H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ) (F : Fin Nd → Fin Ne → ℝ) (fm : ℝ)
    (fR κ : Fin Nd → Fin Ne → ℝ) (Wu : Matrix (Fin Nd) (Fin K) ℂ) (k : Fin K)
    (p : Fin Nd × Fin Ne) :
    uHat gu H F fm fR κ Wu k p = star (reducedChannelVec (fun n ↦ Wu n k) gu H p) *
      ∑ p', reducedChannelVec (fun n ↦ Wu n k) gu H p' * qHat F fm fR κ p' := by
  simp only [uHat]

/-- Restriction of $\mathbf{u}_{m,k}$ to the active support indices
$\mathcal{I}_m = \{ (i, (i, l)) \}$ equals $\hat{\mathbf{u}}_{m,k}$ (`Theorem 1`). -/
theorem uHat_eq_reduced_support {Nd Ne K : ℕ} (gu : Fin Nd × Fin Ne → ℂ)
    (H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ) (F : Fin Nd → Fin Ne → ℝ) (fm : ℝ)
    (fR κ : Fin Nd → Fin Ne → ℝ) (Wu : Matrix (Fin Nd) (Fin K) ℂ) (k : Fin K)
    (p : Fin Nd × Fin Ne) :
    uHat gu H F fm fR κ Wu k p = uFull gu H F fm fR κ Wu k (p.1, p) := by
  simp only [uHat_apply, uFull_apply, reducedChannelVec_apply, kroneckerRowChannel_apply]
  have hdot :=
    (effUserChannel_dot_eq_vec (fun n ↦ Wu n k) gu H F fm fR κ).symm.trans
      (effUserChannel_dot_eq_reduced (fun n ↦ Wu n k) gu H F fm fR κ)
  simp only [kroneckerRowChannel_apply, reducedChannelVec_apply] at hdot
  rw [hdot]

/-- Full interference-gradient vector
$\mathbf{t}_{m,k} =
  \sum_{i \neq k} (\mathbf{z}_{m,i,k}^{\mathsf u})^H \mathbf{z}_{m,i,k}^{\mathsf u} \mathbf{q}_m +
  \sum_{j=1}^{N^{\mathsf d}} (\mathbf{z}_{m,j,k}^{\mathsf r})^H \mathbf{z}_{m,j,k}^{\mathsf r}
    \mathbf{q}_m \in \mathbb{C}^{N^{\mathsf d} N}$ (`Theorem 1`). -/
noncomputable def tFull {Nd Ne K : ℕ} (gu : Fin Nd × Fin Ne → ℂ)
    (H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ) (F : Fin Nd → Fin Ne → ℝ) (fm : ℝ)
    (fR κ : Fin Nd → Fin Ne → ℝ) (Wu : Matrix (Fin Nd) (Fin K) ℂ)
    (Wr : Matrix (Fin Nd) (Fin Nd) ℂ) (k : Fin K) :
    Fin Nd × (Fin Nd × Fin Ne) → ℂ :=
  fun α ↦
    (∑ i ∈ Finset.univ.erase k, star (kroneckerRowChannel (fun n ↦ Wu n i) gu H α) *
      ∑ β, kroneckerRowChannel (fun n ↦ Wu n i) gu H β *
        vecMatrix (dmaWeightMatrix F fm fR κ) β) +
    (∑ j : Fin Nd, star (kroneckerRowChannel (fun n ↦ Wr n j) gu H α) *
      ∑ β, kroneckerRowChannel (fun n ↦ Wr n j) gu H β *
        vecMatrix (dmaWeightMatrix F fm fR κ) β)

@[simp]
lemma tFull_apply {Nd Ne K : ℕ} (gu : Fin Nd × Fin Ne → ℂ)
    (H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ) (F : Fin Nd → Fin Ne → ℝ) (fm : ℝ)
    (fR κ : Fin Nd → Fin Ne → ℝ) (Wu : Matrix (Fin Nd) (Fin K) ℂ)
    (Wr : Matrix (Fin Nd) (Fin Nd) ℂ) (k : Fin K) (α : Fin Nd × (Fin Nd × Fin Ne)) :
    tFull gu H F fm fR κ Wu Wr k α =
      (∑ i ∈ Finset.univ.erase k, star (kroneckerRowChannel (fun n ↦ Wu n i) gu H α) *
        ∑ β, kroneckerRowChannel (fun n ↦ Wu n i) gu H β *
          vecMatrix (dmaWeightMatrix F fm fR κ) β) +
      (∑ j : Fin Nd, star (kroneckerRowChannel (fun n ↦ Wr n j) gu H α) *
        ∑ β, kroneckerRowChannel (fun n ↦ Wr n j) gu H β *
          vecMatrix (dmaWeightMatrix F fm fR κ) β) := by
  simp only [tFull]

/-- Reduced interference-gradient vector $\hat{\mathbf{t}}_{m,k} \in \mathbb{C}^N$ obtained by
restricting $\mathbf{t}_{m,k}$ to the active support indices $\mathcal{I}_m$ (`Theorem 1`). -/
noncomputable def tHat {Nd Ne K : ℕ} (gu : Fin Nd × Fin Ne → ℂ)
    (H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ) (F : Fin Nd → Fin Ne → ℝ) (fm : ℝ)
    (fR κ : Fin Nd → Fin Ne → ℝ) (Wu : Matrix (Fin Nd) (Fin K) ℂ)
    (Wr : Matrix (Fin Nd) (Fin Nd) ℂ) (k : Fin K) :
    Fin Nd × Fin Ne → ℂ :=
  fun p ↦
    (∑ i ∈ Finset.univ.erase k, star (reducedChannelVec (fun n ↦ Wu n i) gu H p) *
      ∑ p', reducedChannelVec (fun n ↦ Wu n i) gu H p' * qHat F fm fR κ p') +
    (∑ j : Fin Nd, star (reducedChannelVec (fun n ↦ Wr n j) gu H p) *
      ∑ p', reducedChannelVec (fun n ↦ Wr n j) gu H p' * qHat F fm fR κ p')

@[simp]
lemma tHat_apply {Nd Ne K : ℕ} (gu : Fin Nd × Fin Ne → ℂ)
    (H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ) (F : Fin Nd → Fin Ne → ℝ) (fm : ℝ)
    (fR κ : Fin Nd → Fin Ne → ℝ) (Wu : Matrix (Fin Nd) (Fin K) ℂ)
    (Wr : Matrix (Fin Nd) (Fin Nd) ℂ) (k : Fin K) (p : Fin Nd × Fin Ne) :
    tHat gu H F fm fR κ Wu Wr k p =
      (∑ i ∈ Finset.univ.erase k, star (reducedChannelVec (fun n ↦ Wu n i) gu H p) *
        ∑ p', reducedChannelVec (fun n ↦ Wu n i) gu H p' * qHat F fm fR κ p') +
      (∑ j : Fin Nd, star (reducedChannelVec (fun n ↦ Wr n j) gu H p) *
        ∑ p', reducedChannelVec (fun n ↦ Wr n j) gu H p' * qHat F fm fR κ p') := by
  simp only [tHat]

/-- Restriction of $\mathbf{t}_{m,k}$ to the active support indices
$\mathcal{I}_m = \{ (i, (i, l)) \}$ equals $\hat{\mathbf{t}}_{m,k}$ (`Theorem 1`). -/
theorem tHat_eq_reduced_support {Nd Ne K : ℕ} (gu : Fin Nd × Fin Ne → ℂ)
    (H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ) (F : Fin Nd → Fin Ne → ℝ) (fm : ℝ)
    (fR κ : Fin Nd → Fin Ne → ℝ) (Wu : Matrix (Fin Nd) (Fin K) ℂ)
    (Wr : Matrix (Fin Nd) (Fin Nd) ℂ) (k : Fin K) (p : Fin Nd × Fin Ne) :
    tHat gu H F fm fR κ Wu Wr k p = tFull gu H F fm fR κ Wu Wr k (p.1, p) := by
  simp only [tHat_apply, tFull_apply, reducedChannelVec_apply, kroneckerRowChannel_apply]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdot :=
      (effUserChannel_dot_eq_vec (fun n ↦ Wu n i) gu H F fm fR κ).symm.trans
        (effUserChannel_dot_eq_reduced (fun n ↦ Wu n i) gu H F fm fR κ)
    simp only [kroneckerRowChannel_apply, reducedChannelVec_apply] at hdot
    rw [hdot]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdot :=
      (effUserChannel_dot_eq_vec (fun n ↦ Wr n j) gu H F fm fR κ).symm.trans
        (effUserChannel_dot_eq_reduced (fun n ↦ Wr n j) gu H F fm fR κ)
    simp only [kroneckerRowChannel_apply, reducedChannelVec_apply] at hdot
    rw [hdot]

/-- Desired signal numerator
$D_{m,k} = \vert \hat{\mathbf{z}}_{m,k,k}^{\mathsf u} \hat{\mathbf{q}}_m \vert^2$
(`Theorem 1`). -/
noncomputable def desiredNumD {Nd Ne K : ℕ} (gu : Fin Nd × Fin Ne → ℂ)
    (H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ) (F : Fin Nd → Fin Ne → ℝ) (fm : ℝ)
    (fR κ : Fin Nd → Fin Ne → ℝ) (Wu : Matrix (Fin Nd) (Fin K) ℂ) (k : Fin K) : ℝ :=
  Complex.normSq
    (∑ p : Fin Nd × Fin Ne, reducedChannelVec (fun n ↦ Wu n k) gu H p * qHat F fm fR κ p)

lemma desiredNumD_def {Nd Ne K : ℕ} (gu : Fin Nd × Fin Ne → ℂ)
    (H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ) (F : Fin Nd → Fin Ne → ℝ) (fm : ℝ)
    (fR κ : Fin Nd → Fin Ne → ℝ) (Wu : Matrix (Fin Nd) (Fin K) ℂ) (k : Fin K) :
    desiredNumD gu H F fm fR κ Wu k = Complex.normSq
      (∑ p : Fin Nd × Fin Ne, reducedChannelVec (fun n ↦ Wu n k) gu H p * qHat F fm fR κ p) := by
  simp only [desiredNumD]

/-- Closed-form gradient $\nabla_{\mathbf{f}^{\mathsf R}} \gamma_{m,k}^{\mathsf u}$ of user $k$'s
SINR at subcarrier $m$ with respect to the resonance frequencies $\mathbf{f}^{\mathsf R}$
(`Theorem 1`, `eqA1`). -/
noncomputable def gradFRUserSINR {Nd Ne K M : ℕ}
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ) (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (σuSq : Fin M → Fin K → ℝ) (m : Fin M) (k : Fin K) : Fin Nd × Fin Ne → ℝ :=
  fun p ↦ 2 * (bVec F (fm m) fR κ p * star
    ((uHat (gu m k) (H m) F (fm m) fR κ (wuBlock (W m)) k p *
      (userSINRDenom (effUserChannel (gu m k) (H m) (dmaWeightMatrix F (fm m) fR κ))
        (wuBlock (W m)) (wrBlock (W m)) (σuSq m k) k : ℂ) -
      (desiredNumD (gu m k) (H m) F (fm m) fR κ (wuBlock (W m)) k : ℂ) *
        tHat (gu m k) (H m) F (fm m) fR κ (wuBlock (W m)) (wrBlock (W m)) k p) /
      (userSINRDenom (effUserChannel (gu m k) (H m) (dmaWeightMatrix F (fm m) fR κ))
        (wuBlock (W m)) (wrBlock (W m)) (σuSq m k) k : ℂ) ^ 2)).re

@[simp]
lemma gradFRUserSINR_apply {Nd Ne K M : ℕ}
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ) (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (σuSq : Fin M → Fin K → ℝ) (m : Fin M) (k : Fin K) (p : Fin Nd × Fin Ne) :
    gradFRUserSINR gu H F fm fR κ W σuSq m k p = 2 * (bVec F (fm m) fR κ p * star
      ((uHat (gu m k) (H m) F (fm m) fR κ (wuBlock (W m)) k p *
        (userSINRDenom (effUserChannel (gu m k) (H m) (dmaWeightMatrix F (fm m) fR κ))
          (wuBlock (W m)) (wrBlock (W m)) (σuSq m k) k : ℂ) -
        (desiredNumD (gu m k) (H m) F (fm m) fR κ (wuBlock (W m)) k : ℂ) *
          tHat (gu m k) (H m) F (fm m) fR κ (wuBlock (W m)) (wrBlock (W m)) k p) /
        (userSINRDenom (effUserChannel (gu m k) (H m) (dmaWeightMatrix F (fm m) fR κ))
          (wuBlock (W m)) (wrBlock (W m)) (σuSq m k) k : ℂ) ^ 2)).re := by
  simp only [gradFRUserSINR]

/-- Closed-form gradient $\nabla_{\mathbf{f}^{\mathsf R}} \gamma^{\mathsf u,\mathsf{tot}}$ of the
aggregate user SINR with respect to the resonance frequencies $\mathbf{f}^{\mathsf R}$
(`Theorem 1`, `eq29`). -/
noncomputable def gradFRUserSINRTot {Nd Ne K M : ℕ}
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ) (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (σuSq : Fin M → Fin K → ℝ) : Fin Nd × Fin Ne → ℝ :=
  fun p ↦ ∑ m : Fin M, ∑ k : Fin K, gradFRUserSINR gu H F fm fR κ W σuSq m k p

@[simp]
lemma gradFRUserSINRTot_apply {Nd Ne K M : ℕ}
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ) (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (σuSq : Fin M → Fin K → ℝ) (p : Fin Nd × Fin Ne) :
    gradFRUserSINRTot gu H F fm fR κ W σuSq p =
      ∑ m : Fin M, ∑ k : Fin K, gradFRUserSINR gu H F fm fR κ W σuSq m k p := by
  simp only [gradFRUserSINRTot]

/-- Closed-form gradient $\nabla_{\mathbf{f}^{\mathsf R}} \gamma^{\mathsf r,\mathsf{tot}}$ of the
aggregate radar target SNR with respect to the resonance frequencies $\mathbf{f}^{\mathsf R}$,
using the corrected kernel
$\mathbf{C}_m = (\mathbf{B}_m^T \otimes \mathbf{J}_{N^{\mathsf e}}) \odot \mathbf{E}_m$
(sharp repair of `Theorem 1`, `eq30`). -/
noncomputable def gradFRRadarSNRTot {Nd Ne K M : ℕ} (σrSq : Fin M → ℝ)
    (Gr H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ) (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ) : Fin Nd × Fin Ne → ℝ :=
  fun p ↦ ∑ m : Fin M,
    ((2 / (((Nd * Ne : ℕ) : ℝ) * σrSq m) : ℂ) * (bVec F (fm m) fR κ p * star (∑ p',
      ((Matrix.kronecker (precodingGramB (W m))ᵀ (allOnesMatrix Ne)) ⊙
        radarMatE (Gr m) (H m)) p p' * qHat F (fm m) fR κ p'))).re

@[simp]
lemma gradFRRadarSNRTot_apply {Nd Ne K M : ℕ} (σrSq : Fin M → ℝ)
    (Gr H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ) (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ) (p : Fin Nd × Fin Ne) :
    gradFRRadarSNRTot σrSq Gr H F fm fR κ W p = ∑ m : Fin M,
      ((2 / (((Nd * Ne : ℕ) : ℝ) * σrSq m) : ℂ) * (bVec F (fm m) fR κ p * star (∑ p',
        ((Matrix.kronecker (precodingGramB (W m))ᵀ (allOnesMatrix Ne)) ⊙
          radarMatE (Gr m) (H m)) p p' * qHat F (fm m) fR κ p'))).re := by
  simp only [gradFRRadarSNRTot]

/-- Closed-form gradient $\nabla_{\mathbf{f}^{\mathsf R}} \Lambda$ of the logarithmic QoS barrier
with respect to the resonance frequencies $\mathbf{f}^{\mathsf R}$ (`Theorem 1`, `eq31`, `eqA3`). -/
noncomputable def gradFRBarrier {Nd Ne K M : ℕ}
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ) (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (σuSq : Fin M → Fin K → ℝ) (Γmin : Fin K → ℝ) : Fin Nd × Fin Ne → ℝ :=
  fun p ↦ ∑ m : Fin M, ∑ k : Fin K,
    (1 / ((∑ ℓ : Fin M, systemUserSINR gu H F fm fR κ W σuSq ℓ k) - Γmin k)) *
      gradFRUserSINR gu H F fm fR κ W σuSq m k p

@[simp]
lemma gradFRBarrier_apply {Nd Ne K M : ℕ}
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ) (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (σuSq : Fin M → Fin K → ℝ) (Γmin : Fin K → ℝ) (p : Fin Nd × Fin Ne) :
    gradFRBarrier gu H F fm fR κ W σuSq Γmin p = ∑ m : Fin M, ∑ k : Fin K,
      (1 / ((∑ ℓ : Fin M, systemUserSINR gu H F fm fR κ W σuSq ℓ k) - Γmin k)) *
        gradFRUserSINR gu H F fm fR κ W σuSq m k p := by
  simp only [gradFRBarrier]

/-- Equivalence between `eq31` and the user-grouped form in `eqA3` for
$\nabla_{\mathbf{f}^{\mathsf R}} \Lambda$. -/
theorem gradFRBarrier_eq_grouped {Nd Ne K M : ℕ}
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ) (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (σuSq : Fin M → Fin K → ℝ) (Γmin : Fin K → ℝ) (p : Fin Nd × Fin Ne) :
    gradFRBarrier gu H F fm fR κ W σuSq Γmin p = 2 * ∑ k : Fin K, (∑ m : Fin M,
      (bVec F (fm m) fR κ p * star ((uHat (gu m k) (H m) F (fm m) fR κ (wuBlock (W m)) k p *
        (userSINRDenom (effUserChannel (gu m k) (H m) (dmaWeightMatrix F (fm m) fR κ))
          (wuBlock (W m)) (wrBlock (W m)) (σuSq m k) k : ℂ) -
        (desiredNumD (gu m k) (H m) F (fm m) fR κ (wuBlock (W m)) k : ℂ) *
          tHat (gu m k) (H m) F (fm m) fR κ (wuBlock (W m)) (wrBlock (W m)) k p) /
        (userSINRDenom (effUserChannel (gu m k) (H m) (dmaWeightMatrix F (fm m) fR κ))
          (wuBlock (W m)) (wrBlock (W m)) (σuSq m k) k : ℂ) ^ 2)).re) /
      ((∑ ℓ : Fin M, systemUserSINR gu H F fm fR κ W σuSq ℓ k) - Γmin k) := by
  rw [gradFRBarrier_apply, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [gradFRUserSINR_apply, one_div, Finset.sum_div]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- Closed-form gradient $\nabla_{\boldsymbol{\kappa}} \gamma_{m,k}^{\mathsf u}$ of user $k$'s
SINR at subcarrier $m$ with respect to the damping factors $\boldsymbol{\kappa}$
(`Theorem 2`, `eqB1`). -/
noncomputable def gradKappaUserSINR {Nd Ne K M : ℕ}
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ) (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (σuSq : Fin M → Fin K → ℝ) (m : Fin M) (k : Fin K) : Fin Nd × Fin Ne → ℝ :=
  fun p ↦ 2 * (pVec F (fm m) fR κ p * star
    ((uHat (gu m k) (H m) F (fm m) fR κ (wuBlock (W m)) k p *
      (userSINRDenom (effUserChannel (gu m k) (H m) (dmaWeightMatrix F (fm m) fR κ))
        (wuBlock (W m)) (wrBlock (W m)) (σuSq m k) k : ℂ) -
      (desiredNumD (gu m k) (H m) F (fm m) fR κ (wuBlock (W m)) k : ℂ) *
        tHat (gu m k) (H m) F (fm m) fR κ (wuBlock (W m)) (wrBlock (W m)) k p) /
      (userSINRDenom (effUserChannel (gu m k) (H m) (dmaWeightMatrix F (fm m) fR κ))
        (wuBlock (W m)) (wrBlock (W m)) (σuSq m k) k : ℂ) ^ 2)).re

@[simp]
lemma gradKappaUserSINR_apply {Nd Ne K M : ℕ}
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ) (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (σuSq : Fin M → Fin K → ℝ) (m : Fin M) (k : Fin K) (p : Fin Nd × Fin Ne) :
    gradKappaUserSINR gu H F fm fR κ W σuSq m k p = 2 * (pVec F (fm m) fR κ p * star
      ((uHat (gu m k) (H m) F (fm m) fR κ (wuBlock (W m)) k p *
        (userSINRDenom (effUserChannel (gu m k) (H m) (dmaWeightMatrix F (fm m) fR κ))
          (wuBlock (W m)) (wrBlock (W m)) (σuSq m k) k : ℂ) -
        (desiredNumD (gu m k) (H m) F (fm m) fR κ (wuBlock (W m)) k : ℂ) *
          tHat (gu m k) (H m) F (fm m) fR κ (wuBlock (W m)) (wrBlock (W m)) k p) /
        (userSINRDenom (effUserChannel (gu m k) (H m) (dmaWeightMatrix F (fm m) fR κ))
          (wuBlock (W m)) (wrBlock (W m)) (σuSq m k) k : ℂ) ^ 2)).re := by
  simp only [gradKappaUserSINR]

/-- Closed-form gradient $\nabla_{\boldsymbol{\kappa}} \gamma^{\mathsf u,\mathsf{tot}}$ of the
aggregate user SINR with respect to the damping factors $\boldsymbol{\kappa}$
(`Theorem 2`, `eq32`). -/
noncomputable def gradKappaUserSINRTot {Nd Ne K M : ℕ}
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ) (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (σuSq : Fin M → Fin K → ℝ) : Fin Nd × Fin Ne → ℝ :=
  fun p ↦ ∑ m : Fin M, ∑ k : Fin K, gradKappaUserSINR gu H F fm fR κ W σuSq m k p

@[simp]
lemma gradKappaUserSINRTot_apply {Nd Ne K M : ℕ}
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ) (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (σuSq : Fin M → Fin K → ℝ) (p : Fin Nd × Fin Ne) :
    gradKappaUserSINRTot gu H F fm fR κ W σuSq p =
      ∑ m : Fin M, ∑ k : Fin K, gradKappaUserSINR gu H F fm fR κ W σuSq m k p := by
  simp only [gradKappaUserSINRTot]

/-- Closed-form gradient $\nabla_{\boldsymbol{\kappa}} \gamma^{\mathsf r,\mathsf{tot}}$ of the
aggregate radar target SNR with respect to the damping factors $\boldsymbol{\kappa}$, using the
corrected kernel
$\mathbf{C}_m = (\mathbf{B}_m^T \otimes \mathbf{J}_{N^{\mathsf e}}) \odot \mathbf{E}_m$
(sharp repair of `Theorem 2`, `eq33`). -/
noncomputable def gradKappaRadarSNRTot {Nd Ne K M : ℕ} (σrSq : Fin M → ℝ)
    (Gr H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ) (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ) : Fin Nd × Fin Ne → ℝ :=
  fun p ↦ ∑ m : Fin M,
    ((2 / (((Nd * Ne : ℕ) : ℝ) * σrSq m) : ℂ) * (pVec F (fm m) fR κ p * star (∑ p',
      ((Matrix.kronecker (precodingGramB (W m))ᵀ (allOnesMatrix Ne)) ⊙
        radarMatE (Gr m) (H m)) p p' * qHat F (fm m) fR κ p'))).re

@[simp]
lemma gradKappaRadarSNRTot_apply {Nd Ne K M : ℕ} (σrSq : Fin M → ℝ)
    (Gr H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ) (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ) (p : Fin Nd × Fin Ne) :
    gradKappaRadarSNRTot σrSq Gr H F fm fR κ W p = ∑ m : Fin M,
      ((2 / (((Nd * Ne : ℕ) : ℝ) * σrSq m) : ℂ) * (pVec F (fm m) fR κ p * star (∑ p',
        ((Matrix.kronecker (precodingGramB (W m))ᵀ (allOnesMatrix Ne)) ⊙
          radarMatE (Gr m) (H m)) p p' * qHat F (fm m) fR κ p'))).re := by
  simp only [gradKappaRadarSNRTot]

/-- Closed-form gradient $\nabla_{\boldsymbol{\kappa}} \Lambda$ of the logarithmic QoS barrier
with respect to the damping factors $\boldsymbol{\kappa}$ (`Theorem 2`, `eq34`, `eqB3`). -/
noncomputable def gradKappaBarrier {Nd Ne K M : ℕ}
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ) (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (σuSq : Fin M → Fin K → ℝ) (Γmin : Fin K → ℝ) : Fin Nd × Fin Ne → ℝ :=
  fun p ↦ ∑ m : Fin M, ∑ k : Fin K,
    (1 / ((∑ ℓ : Fin M, systemUserSINR gu H F fm fR κ W σuSq ℓ k) - Γmin k)) *
      gradKappaUserSINR gu H F fm fR κ W σuSq m k p

@[simp]
lemma gradKappaBarrier_apply {Nd Ne K M : ℕ}
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ) (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (σuSq : Fin M → Fin K → ℝ) (Γmin : Fin K → ℝ) (p : Fin Nd × Fin Ne) :
    gradKappaBarrier gu H F fm fR κ W σuSq Γmin p = ∑ m : Fin M, ∑ k : Fin K,
      (1 / ((∑ ℓ : Fin M, systemUserSINR gu H F fm fR κ W σuSq ℓ k) - Γmin k)) *
        gradKappaUserSINR gu H F fm fR κ W σuSq m k p := by
  simp only [gradKappaBarrier]

/-- Equivalence between `eq34` and the user-grouped form in `eqB3` for
$\nabla_{\boldsymbol{\kappa}} \Lambda$. -/
theorem gradKappaBarrier_eq_grouped {Nd Ne K M : ℕ}
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ) (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (σuSq : Fin M → Fin K → ℝ) (Γmin : Fin K → ℝ) (p : Fin Nd × Fin Ne) :
    gradKappaBarrier gu H F fm fR κ W σuSq Γmin p = 2 * ∑ k : Fin K, (∑ m : Fin M,
      (pVec F (fm m) fR κ p * star ((uHat (gu m k) (H m) F (fm m) fR κ (wuBlock (W m)) k p *
        (userSINRDenom (effUserChannel (gu m k) (H m) (dmaWeightMatrix F (fm m) fR κ))
          (wuBlock (W m)) (wrBlock (W m)) (σuSq m k) k : ℂ) -
        (desiredNumD (gu m k) (H m) F (fm m) fR κ (wuBlock (W m)) k : ℂ) *
          tHat (gu m k) (H m) F (fm m) fR κ (wuBlock (W m)) (wrBlock (W m)) k p) /
        (userSINRDenom (effUserChannel (gu m k) (H m) (dmaWeightMatrix F (fm m) fR κ))
          (wuBlock (W m)) (wrBlock (W m)) (σuSq m k) k : ℂ) ^ 2)).re) /
      ((∑ ℓ : Fin M, systemUserSINR gu H F fm fR κ W σuSq ℓ k) - Γmin k) := by
  rw [gradKappaBarrier_apply, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [gradKappaUserSINR_apply, one_div, Finset.sum_div]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-! ### Private Chain-Rule Helpers via Wirtinger Derivatives -/

private noncomputable def linFunctionalOfVec {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    (ι → ℂ) →L[ℂ] ℂ :=
  ∑ p : ι, z p • ContinuousLinearMap.proj p

private lemma linFunctionalOfVec_apply {ι : Type*} [Fintype ι] (z v : ι → ℂ) :
    linFunctionalOfVec z v = ∑ p : ι, z p * v p := by
  simp [linFunctionalOfVec]

private lemma differentiable_normSq_linFunctional {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    Differentiable ℝ (fun v : ι → ℂ ↦ Complex.normSq (linFunctionalOfVec z v)) := by
  intro v
  let L : (ι → ℂ) →L[ℝ] ℂ := (linFunctionalOfVec z).restrictScalars ℝ
  have hre : DifferentiableAt ℝ (fun y : ι → ℂ ↦ (linFunctionalOfVec z y).re) v :=
    (Complex.reCLM.comp L).differentiableAt
  have him : DifferentiableAt ℝ (fun y : ι → ℂ ↦ (linFunctionalOfVec z y).im) v :=
    (Complex.imCLM.comp L).differentiableAt
  have hfun : (fun y : ι → ℂ ↦ Complex.normSq (linFunctionalOfVec z y)) = fun y : ι → ℂ ↦
      (linFunctionalOfVec z y).re * (linFunctionalOfVec z y).re +
        (linFunctionalOfVec z y).im * (linFunctionalOfVec z y).im := by
    ext y; simp [Complex.normSq_apply]
  rw [hfun]
  exact (hre.mul hre).add (him.mul him)

private lemma two_re_mul_star_eq {δ : ℝ} {d z : ℂ} :
    2 * ((δ : ℂ) * star d * z).re = (2 * (d * star z).re) * δ := by
  have h1 : ((δ : ℂ) * star d * z).re = δ * (star d * z).re := by
    rw [mul_assoc, Complex.re_ofReal_mul]
  have h2 : (star d * z).re = (d * star z).re := by
    have hstar : star (d * star z) = star d * z := by simp [mul_comm]
    rw [← hstar, Complex.star_def, Complex.conj_re]
  rw [h1, h2]; ring

private lemma userSINRDenom_eq_reduced {Nd Ne K : ℕ} (gu : Fin Nd × Fin Ne → ℂ)
    (H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ) (F : Fin Nd → Fin Ne → ℝ) (fm : ℝ)
    (fR κ : Fin Nd → Fin Ne → ℝ) (Wu : Matrix (Fin Nd) (Fin K) ℂ)
    (Wr : Matrix (Fin Nd) (Fin Nd) ℂ) (σSq : ℝ) (k : Fin K) :
    userSINRDenom (effUserChannel gu H (dmaWeightMatrix F fm fR κ)) Wu Wr σSq k =
      (∑ i ∈ Finset.univ.erase k,
        Complex.normSq (∑ p', reducedChannelVec (fun n ↦ Wu n i) gu H p' * qHat F fm fR κ p')) +
      (∑ j : Fin Nd,
        Complex.normSq (∑ p', reducedChannelVec (fun n ↦ Wr n j) gu H p' * qHat F fm fR κ p')) +
      σSq := by
  simp only [userSINRDenom_def, effUserChannel_dot_eq_reduced]

private lemma hasFDerivAt_qHat_fR {Nd Ne : ℕ} (F : Fin Nd → Fin Ne → ℝ) {fm : ℝ} (hfm : 0 < fm)
    (fR κ : Fin Nd → Fin Ne → ℝ) (hκ : ∀ i l, 0 < κ i l) :
    HasFDerivAt (fun x : Fin Nd × Fin Ne → ℝ ↦ qHat F fm (Function.curry x) κ)
      (ContinuousLinearMap.pi fun p : Fin Nd × Fin Ne ↦
        ((bVec F fm fR κ p • Complex.ofRealCLM).comp (ContinuousLinearMap.proj p)))
      (Function.uncurry fR) := by
  rw [hasFDerivAt_pi]
  intro p
  have hd := hasDerivAt_lorentzResponse_fR (F p.1 p.2) (fR := fR p.1 p.2) hfm (hκ p.1 p.2)
  have hproj : HasFDerivAt (fun x : Fin Nd × Fin Ne → ℝ ↦ x p)
      (ContinuousLinearMap.proj p) (Function.uncurry fR) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) p).hasFDerivAt
  have hcomp := hd.hasFDerivAt.comp (Function.uncurry fR) hproj
  have heq :
      ((fun x ↦ lorentzResponse (F p.1 p.2) fm x (κ p.1 p.2)) ∘
        fun x : Fin Nd × Fin Ne → ℝ ↦ x p) =
      fun x : Fin Nd × Fin Ne → ℝ ↦ qHat F fm (Function.curry x) κ p := by
    ext x
    simp [qHat_apply]
  rw [heq] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v
  simp [mul_comm]

private lemma hasFDerivAt_qHat_kappa {Nd Ne : ℕ} (F : Fin Nd → Fin Ne → ℝ) {fm : ℝ} (hfm : 0 < fm)
    (fR κ : Fin Nd → Fin Ne → ℝ) (hκ : ∀ i l, 0 < κ i l) :
    HasFDerivAt (fun x : Fin Nd × Fin Ne → ℝ ↦ qHat F fm fR (Function.curry x))
      (ContinuousLinearMap.pi fun p : Fin Nd × Fin Ne ↦
        ((pVec F fm fR κ p • Complex.ofRealCLM).comp (ContinuousLinearMap.proj p)))
      (Function.uncurry κ) := by
  rw [hasFDerivAt_pi]
  intro p
  have hd := hasDerivAt_lorentzResponse_kappa (F p.1 p.2) (fR := fR p.1 p.2) hfm (hκ p.1 p.2)
  have hproj : HasFDerivAt (fun x : Fin Nd × Fin Ne → ℝ ↦ x p)
      (ContinuousLinearMap.proj p) (Function.uncurry κ) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) p).hasFDerivAt
  have hcomp := hd.hasFDerivAt.comp (Function.uncurry κ) hproj
  have heq :
      ((fun y ↦ lorentzResponse (F p.1 p.2) fm (fR p.1 p.2) y) ∘
        fun x : Fin Nd × Fin Ne → ℝ ↦ x p) =
      fun x : Fin Nd × Fin Ne → ℝ ↦ qHat F fm fR (Function.curry x) p := by
    ext x
    simp [qHat_apply]
  rw [heq] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v
  simp [mul_comm]

private noncomputable def userSINROfQHat {Nd Ne K : ℕ} (gu : Fin Nd × Fin Ne → ℂ)
    (H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (Wu : Matrix (Fin Nd) (Fin K) ℂ) (Wr : Matrix (Fin Nd) (Fin Nd) ℂ)
    (σSq : ℝ) (k : Fin K) (q : Fin Nd × Fin Ne → ℂ) : ℝ :=
  Complex.normSq (linFunctionalOfVec (reducedChannelVec (fun n ↦ Wu n k) gu H) q) /
    ((∑ i ∈ Finset.univ.erase k,
        Complex.normSq (linFunctionalOfVec (reducedChannelVec (fun n ↦ Wu n i) gu H) q)) +
      (∑ j : Fin Nd,
        Complex.normSq (linFunctionalOfVec (reducedChannelVec (fun n ↦ Wr n j) gu H) q)) + σSq)

private lemma userSINROfQHat_eq {Nd Ne K : ℕ} (gu : Fin Nd × Fin Ne → ℂ)
    (H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ) (F : Fin Nd → Fin Ne → ℝ) (fm : ℝ)
    (fR κ : Fin Nd → Fin Ne → ℝ) (Wu : Matrix (Fin Nd) (Fin K) ℂ)
    (Wr : Matrix (Fin Nd) (Fin Nd) ℂ) (σSq : ℝ) (k : Fin K) :
    userSINR (effUserChannel gu H (dmaWeightMatrix F fm fR κ)) Wu Wr σSq k =
      userSINROfQHat gu H Wu Wr σSq k (qHat F fm fR κ) := by
  rw [userSINR_eq_reduced]; simp [userSINROfQHat, linFunctionalOfVec_apply]

private lemma differentiable_userSINROfQHat {Nd Ne K : ℕ} (gu : Fin Nd × Fin Ne → ℂ)
    (H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (Wu : Matrix (Fin Nd) (Fin K) ℂ) (Wr : Matrix (Fin Nd) (Fin Nd) ℂ)
    {σSq : ℝ} (hσ : 0 < σSq) (k : Fin K) :
    Differentiable ℝ (userSINROfQHat gu H Wu Wr σSq k) := by
  intro q
  have hnum := differentiable_normSq_linFunctional (reducedChannelVec (fun n ↦ Wu n k) gu H) q
  have hden1 : DifferentiableAt ℝ (fun v ↦ ∑ i ∈ Finset.univ.erase k,
      Complex.normSq (linFunctionalOfVec (reducedChannelVec (fun n ↦ Wu n i) gu H) v)) q :=
    DifferentiableAt.fun_sum fun i _ ↦ differentiable_normSq_linFunctional _ q
  have hden2 : DifferentiableAt ℝ (fun v ↦ ∑ j : Fin Nd,
      Complex.normSq (linFunctionalOfVec (reducedChannelVec (fun n ↦ Wr n j) gu H) v)) q :=
    DifferentiableAt.fun_sum fun j _ ↦ differentiable_normSq_linFunctional _ q
  have hden : DifferentiableAt ℝ (fun v ↦
      (∑ i ∈ Finset.univ.erase k,
          Complex.normSq (linFunctionalOfVec (reducedChannelVec (fun n ↦ Wu n i) gu H) v)) +
        (∑ j : Fin Nd,
          Complex.normSq (linFunctionalOfVec (reducedChannelVec (fun n ↦ Wr n j) gu H) v)) + σSq)
      q :=
    (hden1.fun_add hden2).fun_add (differentiableAt_const σSq)
  have hden_ne :
      (∑ i ∈ Finset.univ.erase k,
          Complex.normSq (linFunctionalOfVec (reducedChannelVec (fun n ↦ Wu n i) gu H) q)) +
        (∑ j : Fin Nd,
          Complex.normSq
            (linFunctionalOfVec (reducedChannelVec (fun n ↦ Wr n j) gu H) q)) + σSq ≠ 0 := by
    have s1 :
        0 ≤ ∑ i ∈ Finset.univ.erase k,
          Complex.normSq
            (linFunctionalOfVec (reducedChannelVec (fun n ↦ Wu n i) gu H) q) :=
      Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
    have s2 : 0 ≤ ∑ j : Fin Nd,
        Complex.normSq (linFunctionalOfVec (reducedChannelVec (fun n ↦ Wr n j) gu H) q) :=
      Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
    linarith
  exact hnum.mul (hden.inv hden_ne)

private lemma hasFDerivAt_userSINROfQHat_comp {Nd Ne K : ℕ} (gu : Fin Nd × Fin Ne → ℂ)
    (H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (Wu : Matrix (Fin Nd) (Fin K) ℂ) (Wr : Matrix (Fin Nd) (Fin Nd) ℂ)
    {σSq : ℝ} (hσ : 0 < σSq) (k : Fin K)
    {q : (Fin Nd × Fin Ne → ℝ) → (Fin Nd × Fin Ne → ℂ)}
    {d : Fin Nd × Fin Ne → ℂ} {x₀ : Fin Nd × Fin Ne → ℝ}
    (hq : HasFDerivAt q
      (ContinuousLinearMap.pi fun p : Fin Nd × Fin Ne ↦
        ((d p • Complex.ofRealCLM).comp (ContinuousLinearMap.proj p))) x₀) :
    DifferentiableAt ℝ (fun x ↦ userSINROfQHat gu H Wu Wr σSq k (q x)) x₀ ∧
    ∀ δ : Fin Nd × Fin Ne → ℝ,
      fderiv ℝ (fun x ↦ userSINROfQHat gu H Wu Wr σSq k (q x)) x₀ δ =
        ∑ p : Fin Nd × Fin Ne,
          let zh := reducedChannelVec (fun n ↦ Wu n k) gu H
          let uVal := star (zh p) * ∑ p', zh p' * q x₀ p'
          let tVal :=
            (∑ i ∈ Finset.univ.erase k,
              let zhu := reducedChannelVec (fun n ↦ Wu n i) gu H
              star (zhu p) * ∑ p', zhu p' * q x₀ p') +
            (∑ j : Fin Nd,
              let zhr := reducedChannelVec (fun n ↦ Wr n j) gu H
              star (zhr p) * ∑ p', zhr p' * q x₀ p')
          let aVal :=
            (∑ i ∈ Finset.univ.erase k,
              Complex.normSq (∑ p', reducedChannelVec (fun n ↦ Wu n i) gu H p' * q x₀ p')) +
            (∑ j : Fin Nd,
              Complex.normSq (∑ p', reducedChannelVec (fun n ↦ Wr n j) gu H p' * q x₀ p')) + σSq
          let dVal := Complex.normSq
            (∑ p', reducedChannelVec (fun n ↦ Wu n k) gu H p' * q x₀ p')
          (2 * (d p * star ((uVal * (aVal : ℂ) - (dVal : ℂ) * tVal) / (aVal : ℂ) ^ 2)).re) *
            δ p := by
  have hg := differentiable_userSINROfQHat gu H Wu Wr hσ k (q x₀)
  have hcomp : HasFDerivAt (fun x ↦ userSINROfQHat gu H Wu Wr σSq k (q x))
      ((fderiv ℝ (userSINROfQHat gu H Wu Wr σSq k) (q x₀)).comp
        (ContinuousLinearMap.pi fun p : Fin Nd × Fin Ne ↦
          ((d p • Complex.ofRealCLM).comp (ContinuousLinearMap.proj p)))) x₀ :=
    hg.hasFDerivAt.comp x₀ hq
  refine ⟨hcomp.differentiableAt, fun δ ↦ ?_⟩
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  set w : Fin Nd × Fin Ne → ℂ := fun p ↦ d p * (δ p : ℂ)
  have hw_eq : (ContinuousLinearMap.pi fun p : Fin Nd × Fin Ne ↦
      ((d p • Complex.ofRealCLM).comp (ContinuousLinearMap.proj p))) δ = w := by ext p; simp [w]
  rw [hw_eq, fderiv_re_eq_two_re_conjWirtingerDeriv hg w]
  let num : (Fin Nd × Fin Ne → ℂ) → ℝ := fun v ↦
    Complex.normSq (linFunctionalOfVec (reducedChannelVec (fun n ↦ Wu n k) gu H) v)
  let den : (Fin Nd × Fin Ne → ℂ) → ℝ := fun v ↦
    (∑ i ∈ Finset.univ.erase k,
        Complex.normSq (linFunctionalOfVec (reducedChannelVec (fun n ↦ Wu n i) gu H) v)) +
      (∑ j : Fin Nd,
        Complex.normSq (linFunctionalOfVec (reducedChannelVec (fun n ↦ Wr n j) gu H) v)) + σSq
  have hnum_diff :=
    differentiable_normSq_linFunctional (reducedChannelVec (fun n ↦ Wu n k) gu H) (q x₀)
  have hden1_diff : DifferentiableAt ℝ (fun v ↦ ∑ i ∈ Finset.univ.erase k,
      Complex.normSq (linFunctionalOfVec (reducedChannelVec (fun n ↦ Wu n i) gu H) v)) (q x₀) :=
    DifferentiableAt.fun_sum fun i _ ↦ differentiable_normSq_linFunctional _ (q x₀)
  have hden2_diff : DifferentiableAt ℝ (fun v ↦ ∑ j : Fin Nd,
      Complex.normSq (linFunctionalOfVec (reducedChannelVec (fun n ↦ Wr n j) gu H) v)) (q x₀) :=
    DifferentiableAt.fun_sum fun j _ ↦ differentiable_normSq_linFunctional _ (q x₀)
  have hden_pos : 0 < den (q x₀) := by
    have s1 : 0 ≤ ∑ i ∈ Finset.univ.erase k,
        Complex.normSq (linFunctionalOfVec (reducedChannelVec (fun n ↦ Wu n i) gu H) (q x₀)) :=
      Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
    have s2 : 0 ≤ ∑ j : Fin Nd,
        Complex.normSq (linFunctionalOfVec (reducedChannelVec (fun n ↦ Wr n j) gu H) (q x₀)) :=
      Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
    dsimp only [den]; linarith
  have hden_diff : DifferentiableAt ℝ den (q x₀) :=
    (hden1_diff.add hden2_diff).add (differentiableAt_const σSq)
  have hdiv := conjWirtingerDeriv_realDiv hnum_diff hden_diff hden_pos.ne' w
  have hnum_cw : TauCeti.conjWirtingerDeriv (fun v ↦ (num v : ℂ)) (q x₀) w =
      ∑ p : Fin Nd × Fin Ne, star (w p) *
        (star (reducedChannelVec (fun n ↦ Wu n k) gu H p) *
          ∑ p', reducedChannelVec (fun n ↦ Wu n k) gu H p' * q x₀ p') := by
    rw [conjWirtingerDeriv_normSq_linear]
    simp only [linFunctionalOfVec_apply, star_sum, star_mul']
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_; ring
  have hden_cw : TauCeti.conjWirtingerDeriv (fun v ↦ (den v : ℂ)) (q x₀) w =
      ∑ p : Fin Nd × Fin Ne, star (w p) *
        ((∑ i ∈ Finset.univ.erase k, star (reducedChannelVec (fun n ↦ Wu n i) gu H p) *
            ∑ p', reducedChannelVec (fun n ↦ Wu n i) gu H p' * q x₀ p') +
          (∑ j : Fin Nd, star (reducedChannelVec (fun n ↦ Wr n j) gu H p) *
            ∑ p', reducedChannelVec (fun n ↦ Wr n j) gu H p' * q x₀ p')) := by
    let g1 : (Fin Nd × Fin Ne → ℂ) → ℂ := fun v ↦ ∑ i ∈ Finset.univ.erase k,
      (Complex.normSq (linFunctionalOfVec (reducedChannelVec (fun n ↦ Wu n i) gu H) v) : ℂ)
    let g2 : (Fin Nd × Fin Ne → ℂ) → ℂ := fun v ↦ ∑ j : Fin Nd,
      (Complex.normSq (linFunctionalOfVec (reducedChannelVec (fun n ↦ Wr n j) gu H) v) : ℂ)
    have hg1 : DifferentiableAt ℝ g1 (q x₀) := DifferentiableAt.fun_sum fun i _ ↦
      Complex.ofRealCLM.differentiableAt.comp (q x₀) (differentiable_normSq_linFunctional _ (q x₀))
    have hg2 : DifferentiableAt ℝ g2 (q x₀) := DifferentiableAt.fun_sum fun j _ ↦
      Complex.ofRealCLM.differentiableAt.comp (q x₀) (differentiable_normSq_linFunctional _ (q x₀))
    have hconst :
        TauCeti.conjWirtingerDeriv (fun _ : Fin Nd × Fin Ne → ℂ ↦ (σSq : ℂ)) (q x₀) w = 0 := by
      simp
    have hfun_den : (fun v ↦ (den v : ℂ)) = (g1 + g2) + fun _ ↦ (σSq : ℂ) := by
      ext v; simp [den, g1, g2]
    rw [hfun_den, TauCeti.conjWirtingerDeriv_add (hg1.add hg2) (differentiableAt_const _),
      add_apply, hconst, add_zero, TauCeti.conjWirtingerDeriv_add hg1 hg2, add_apply]
    have hsum1 := TauCeti.conjWirtingerDeriv_fun_sum
      (s := Finset.univ.erase k)
      (g := fun i (v : Fin Nd × Fin Ne → ℂ) ↦
        (Complex.normSq (linFunctionalOfVec (reducedChannelVec (fun n ↦ Wu n i) gu H) v) : ℂ))
      (x := q x₀)
      (fun i _ ↦ Complex.ofRealCLM.differentiableAt.comp (q x₀)
        (differentiable_normSq_linFunctional _ (q x₀)))
    have hsum2 := TauCeti.conjWirtingerDeriv_fun_sum
      (s := Finset.univ)
      (g := fun j (v : Fin Nd × Fin Ne → ℂ) ↦
        (Complex.normSq (linFunctionalOfVec (reducedChannelVec (fun n ↦ Wr n j) gu H) v) : ℂ))
      (x := q x₀)
      (fun j _ ↦ Complex.ofRealCLM.differentiableAt.comp (q x₀)
        (differentiable_normSq_linFunctional _ (q x₀)))
    dsimp only [g1, g2]
    rw [hsum1, hsum2]
    simp only [sum_apply, conjWirtingerDeriv_normSq_linear]
    simp only [linFunctionalOfVec_apply, star_sum, star_mul']
    have h1 :
        (∑ i ∈ Finset.univ.erase k,
          (∑ p', reducedChannelVec (fun n ↦ Wu n i) gu H p' * q x₀ p') *
            ∑ p, star (reducedChannelVec (fun n ↦ Wu n i) gu H p) * star (w p)) =
        ∑ p, ∑ i ∈ Finset.univ.erase k,
          star (w p) * (star (reducedChannelVec (fun n ↦ Wu n i) gu H p) *
            ∑ p', reducedChannelVec (fun n ↦ Wu n i) gu H p' * q x₀ p') := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_; ring
    have h2 :
        (∑ j : Fin Nd,
          (∑ p', reducedChannelVec (fun n ↦ Wr n j) gu H p' * q x₀ p') *
            ∑ p, star (reducedChannelVec (fun n ↦ Wr n j) gu H p) * star (w p)) =
        ∑ p, ∑ j : Fin Nd,
          star (w p) * (star (reducedChannelVec (fun n ↦ Wr n j) gu H p) *
            ∑ p', reducedChannelVec (fun n ↦ Wr n j) gu H p' * q x₀ p') := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_; ring
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  have hgoal_fun : (fun v ↦ (userSINROfQHat gu H Wu Wr σSq k v : ℂ)) =
      fun v ↦ ((num v / den v : ℝ) : ℂ) := rfl
  rw [hgoal_fun, hdiv, hnum_cw, hden_cw]
  have hrew :
      ((den (q x₀) : ℂ) * (∑ p, star (w p) *
          (star (reducedChannelVec (fun n ↦ Wu n k) gu H p) *
            ∑ p', reducedChannelVec (fun n ↦ Wu n k) gu H p' * q x₀ p')) -
        (num (q x₀) : ℂ) * (∑ p, star (w p) *
          ((∑ i ∈ Finset.univ.erase k, star (reducedChannelVec (fun n ↦ Wu n i) gu H p) *
              ∑ p', reducedChannelVec (fun n ↦ Wu n i) gu H p' * q x₀ p') +
            (∑ j : Fin Nd, star (reducedChannelVec (fun n ↦ Wr n j) gu H p) *
              ∑ p', reducedChannelVec (fun n ↦ Wr n j) gu H p' * q x₀ p')))) /
        (den (q x₀) : ℂ) ^ 2 =
      ∑ p, star (w p) *
        (((star (reducedChannelVec (fun n ↦ Wu n k) gu H p) *
            ∑ p', reducedChannelVec (fun n ↦ Wu n k) gu H p' * q x₀ p') * (den (q x₀) : ℂ) -
          (num (q x₀) : ℂ) *
            ((∑ i ∈ Finset.univ.erase k, star (reducedChannelVec (fun n ↦ Wu n i) gu H p) *
                ∑ p', reducedChannelVec (fun n ↦ Wu n i) gu H p' * q x₀ p') +
              (∑ j : Fin Nd, star (reducedChannelVec (fun n ↦ Wr n j) gu H p) *
                ∑ p', reducedChannelVec (fun n ↦ Wr n j) gu H p' * q x₀ p'))) /
          (den (q x₀) : ℂ) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ ↦ ?_; ring
  rw [hrew, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hw_star : star (w p) = (δ p : ℂ) * star (d p) := by simp [w, mul_comm]
  rw [hw_star]
  simp only [den, num, linFunctionalOfVec_apply]
  exact two_re_mul_star_eq

private noncomputable def radarSNROfQHat {Nd Ne K : ℕ} (σtildeSq : ℝ)
    (Gr H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (W : Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ) (q : Fin Nd × Fin Ne → ℂ) : ℝ :=
  let C := (Matrix.kronecker (precodingGramB W)ᵀ (allOnesMatrix Ne)) ⊙ radarMatE Gr H
  (1 / (((Nd * Ne : ℕ) : ℝ) * σtildeSq)) *
    Complex.re (∑ p₁ : Fin Nd × Fin Ne, ∑ p₂ : Fin Nd × Fin Ne, star (q p₁) * C p₁ p₂ * q p₂)

private lemma radarSNROfQHat_eq {Nd Ne K : ℕ} (σtildeSq : ℝ)
    (Gr H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : ℝ) (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ) :
    radarSNR σtildeSq Gr H (dmaWeightMatrix F fm fR κ) W =
      radarSNROfQHat σtildeSq Gr H W (qHat F fm fR κ) :=
  radarSNR_eq_quad σtildeSq Gr H F fm fR κ W

private lemma radarQuad_ofReal_re {Nd Ne K : ℕ}
    (Gr H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (W : Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ) (q : Fin Nd × Fin Ne → ℂ) :
    let C := (Matrix.kronecker (precodingGramB W)ᵀ (allOnesMatrix Ne)) ⊙ radarMatE Gr H
    ((Complex.re (∑ p₁ : Fin Nd × Fin Ne, ∑ p₂ : Fin Nd × Fin Ne,
        star (q p₁) * C p₁ p₂ * q p₂) : ℝ) : ℂ) =
      ∑ p₁ : Fin Nd × Fin Ne, ∑ p₂ : Fin Nd × Fin Ne, star (q p₁) * C p₁ p₂ * q p₂ := by
  intro C
  set S : ℂ := ∑ p₁ : Fin Nd × Fin Ne, ∑ p₂ : Fin Nd × Fin Ne, star (q p₁) * C p₁ p₂ * q p₂
  have hstar : star S = S := by
    simp only [S, star_sum, star_mul', star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₂ _ ↦ Finset.sum_congr rfl fun p₁ _ ↦ ?_
    have hC : star (C p₁ p₂) = C p₂ p₁ :=
      congrFun (congrFun (radarQuadKernel_isHermitian Gr H W) p₂) p₁
    rw [hC]; ring
  have him : S.im = 0 := by
    have him0 := congrArg Complex.im hstar
    simp only [Complex.star_def, Complex.conj_im] at him0; linarith
  exact Complex.ext rfl him.symm

private lemma differentiable_radarSNROfQHat {Nd Ne K : ℕ} (σtildeSq : ℝ)
    (Gr H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (W : Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ) :
    Differentiable ℝ (radarSNROfQHat σtildeSq Gr H W) := by
  intro q
  let C := (Matrix.kronecker (precodingGramB W)ᵀ (allOnesMatrix Ne)) ⊙ radarMatE Gr H
  have hsum : DifferentiableAt ℝ (fun v : Fin Nd × Fin Ne → ℂ ↦
      ∑ p₁ : Fin Nd × Fin Ne, ∑ p₂ : Fin Nd × Fin Ne, star (v p₁) * C p₁ p₂ * v p₂) q := by
    refine DifferentiableAt.fun_sum fun p₁ _ ↦ DifferentiableAt.fun_sum fun p₂ _ ↦ ?_
    let P1 : (Fin Nd × Fin Ne → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj p₁
    let P2 : (Fin Nd × Fin Ne → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj p₂
    have h1 : DifferentiableAt ℝ (fun v : Fin Nd × Fin Ne → ℂ ↦ star (v p₁)) q :=
      Complex.conjCLE.differentiableAt.comp q (P1.restrictScalars ℝ).differentiableAt
    have h2 : DifferentiableAt ℝ (fun v : Fin Nd × Fin Ne → ℂ ↦ v p₂) q :=
      (P2.restrictScalars ℝ).differentiableAt
    exact (h1.mul (differentiableAt_const _)).mul h2
  exact (Complex.reCLM.differentiableAt.comp q hsum).const_mul _

private lemma hasFDerivAt_radarSNROfQHat_comp {Nd Ne K : ℕ} (σtildeSq : ℝ)
    (Gr H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (W : Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    {q : (Fin Nd × Fin Ne → ℝ) → (Fin Nd × Fin Ne → ℂ)}
    {d : Fin Nd × Fin Ne → ℂ} {x₀ : Fin Nd × Fin Ne → ℝ}
    (hq : HasFDerivAt q
      (ContinuousLinearMap.pi fun p : Fin Nd × Fin Ne ↦
        ((d p • Complex.ofRealCLM).comp (ContinuousLinearMap.proj p))) x₀) :
    DifferentiableAt ℝ (fun x ↦ radarSNROfQHat σtildeSq Gr H W (q x)) x₀ ∧
    ∀ δ : Fin Nd × Fin Ne → ℝ,
      fderiv ℝ (fun x ↦ radarSNROfQHat σtildeSq Gr H W (q x)) x₀ δ =
        ∑ p : Fin Nd × Fin Ne,
          let Cm := (Matrix.kronecker (precodingGramB W)ᵀ (allOnesMatrix Ne)) ⊙ radarMatE Gr H
          ((2 / (((Nd * Ne : ℕ) : ℝ) * σtildeSq) : ℂ) *
            (d p * star (∑ p' : Fin Nd × Fin Ne, Cm p p' * q x₀ p'))).re * δ p := by
  have hg := differentiable_radarSNROfQHat σtildeSq Gr H W (q x₀)
  have hcomp : HasFDerivAt (fun x ↦ radarSNROfQHat σtildeSq Gr H W (q x))
      ((fderiv ℝ (radarSNROfQHat σtildeSq Gr H W) (q x₀)).comp
        (ContinuousLinearMap.pi fun p : Fin Nd × Fin Ne ↦
          ((d p • Complex.ofRealCLM).comp (ContinuousLinearMap.proj p)))) x₀ :=
    hg.hasFDerivAt.comp x₀ hq
  refine ⟨hcomp.differentiableAt, fun δ ↦ ?_⟩
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  set w : Fin Nd × Fin Ne → ℂ := fun p ↦ d p * (δ p : ℂ)
  have hw_eq : (ContinuousLinearMap.pi fun p : Fin Nd × Fin Ne ↦
      ((d p • Complex.ofRealCLM).comp (ContinuousLinearMap.proj p))) δ = w := by ext p; simp [w]
  rw [hw_eq, fderiv_re_eq_two_re_conjWirtingerDeriv hg w]
  let Cm := (Matrix.kronecker (precodingGramB W)ᵀ (allOnesMatrix Ne)) ⊙ radarMatE Gr H
  let c : ℝ := 1 / (((Nd * Ne : ℕ) : ℝ) * σtildeSq)
  have hfun_c : (fun v : Fin Nd × Fin Ne → ℂ ↦ (radarSNROfQHat σtildeSq Gr H W v : ℂ)) =
      (c : ℂ) • fun v : Fin Nd × Fin Ne → ℂ ↦
        ∑ p₁ : Fin Nd × Fin Ne, ∑ p₂ : Fin Nd × Fin Ne, star (v p₁) * Cm p₁ p₂ * v p₂ := by
    ext v; simp only [radarSNROfQHat, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    rw [radarQuad_ofReal_re]
  rw [hfun_c, TauCeti.conjWirtingerDeriv_const_smul, smul_apply,
    conjWirtingerDeriv_hermitianQuad, smul_eq_mul, Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
  have hw_star : star (w p₁) = (δ p₁ : ℂ) * star (d p₁) := by simp [w, mul_comm]
  have hinner : (c : ℂ) * (∑ p₂ : Fin Nd × Fin Ne, star (w p₁) * Cm p₁ p₂ * q x₀ p₂) =
      (δ p₁ : ℂ) * star (d p₁) * ((c : ℂ) * ∑ p₂ : Fin Nd × Fin Ne, Cm p₁ p₂ * q x₀ p₂) := by
    rw [hw_star, Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₂ _ ↦ ?_; ring
  rw [hinner, two_re_mul_star_eq]
  have hc_real : 2 * (d p₁ * star ((c : ℂ) * ∑ p₂ : Fin Nd × Fin Ne, Cm p₁ p₂ * q x₀ p₂)).re =
      ((2 / (((Nd * Ne : ℕ) : ℝ) * σtildeSq) : ℂ) *
        (d p₁ * star (∑ p₂ : Fin Nd × Fin Ne, Cm p₁ p₂ * q x₀ p₂))).re := by
    have hstar_c : star (c : ℂ) = (c : ℂ) := Complex.conj_ofReal c
    have hmul : (2 : ℂ) * (d p₁ * star ((c : ℂ) * ∑ p₂ : Fin Nd × Fin Ne, Cm p₁ p₂ * q x₀ p₂)) =
        (2 / (((Nd * Ne : ℕ) : ℝ) * σtildeSq) : ℂ) *
          (d p₁ * star (∑ p₂ : Fin Nd × Fin Ne, Cm p₁ p₂ * q x₀ p₂)) := by
      rw [star_mul', hstar_c]
      simp only [c, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul]
      ring
    have hre := congrArg Complex.re hmul
    rw [← hre, ← Complex.ofReal_ofNat, Complex.re_ofReal_mul]
  rw [hc_real]

private lemma fderiv_qosBarrier_comp {ι : Type*} [Fintype ι] {K M : ℕ}
    {γu : (ι → ℝ) → Fin M → Fin K → ℝ} {x₀ : ι → ℝ} {grad : Fin M → Fin K → ι → ℝ}
    (hdiff : ∀ m k, DifferentiableAt ℝ (fun x ↦ γu x m k) x₀)
    (hspec : ∀ m k (δ : ι → ℝ), fderiv ℝ (fun x ↦ γu x m k) x₀ δ = ∑ p : ι, grad m k p * δ p)
    (Γmin : Fin K → ℝ) (hbar : IsBarrierDomain (γu x₀) Γmin) (δ : ι → ℝ) :
    fderiv ℝ (fun x ↦ qosBarrier (γu x) Γmin) x₀ δ = ∑ p : ι,
      (∑ m : Fin M, ∑ k : Fin K, (1 / ((∑ ℓ : Fin M, γu x₀ ℓ k) - Γmin k)) * grad m k p) * δ p := by
  have hdiff_arg : ∀ k : Fin K,
      DifferentiableAt ℝ (fun x ↦ (∑ m : Fin M, γu x m k) - Γmin k) x₀ :=
    fun k ↦ (DifferentiableAt.fun_sum fun m _ ↦ hdiff m k).sub (differentiableAt_const (Γmin k))
  have harg_ne : ∀ k : Fin K, (∑ m : Fin M, γu x₀ m k) - Γmin k ≠ 0 :=
    fun k ↦ sub_ne_zero.mpr (hbar k).ne'
  have hlog : ∀ k : Fin K, HasFDerivAt (fun x ↦ Real.log ((∑ m : Fin M, γu x m k) - Γmin k))
      (((∑ m : Fin M, γu x₀ m k) - Γmin k)⁻¹ •
        fderiv ℝ (fun x ↦ (∑ m : Fin M, γu x m k) - Γmin k) x₀) x₀ :=
    fun k ↦ by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_log (harg_ne k)).comp_hasFDerivAt x₀ (hdiff_arg k).hasFDerivAt
  have hfun : (fun x ↦ qosBarrier (γu x) Γmin) =
      fun x ↦ ∑ k : Fin K, Real.log ((∑ m : Fin M, γu x m k) - Γmin k) := by
    ext x; exact qosBarrier_def _ _
  rw [hfun, fderiv_fun_sum fun k _ ↦ (hlog k).differentiableAt]
  simp only [sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs =>
    arg 2; ext m
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hlog_eq := (hlog k).fderiv
  rw [hlog_eq, smul_apply, smul_eq_mul]
  have hsub : fderiv ℝ (fun x ↦ (∑ m : Fin M, γu x m k) - Γmin k) x₀ δ =
      ∑ m : Fin M, fderiv ℝ (fun x ↦ γu x m k) x₀ δ := by
    simp [fderiv_fun_sub (DifferentiableAt.fun_sum fun m _ ↦ hdiff m k) (differentiableAt_const _),
      fderiv_fun_sum fun m _ ↦ hdiff m k]
  rw [hsub, Finset.mul_sum]
  have hterm : ∀ m : Fin M,
      ((∑ l : Fin M, γu x₀ l k) - Γmin k)⁻¹ * fderiv ℝ (fun x ↦ γu x m k) x₀ δ =
        ∑ p : ι, (1 / ((∑ ℓ : Fin M, γu x₀ ℓ k) - Γmin k)) * grad m k p * δ p := by
    intro m
    rw [hspec m k δ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [one_div]; ring
  exact Finset.sum_congr rfl fun m _ ↦ hterm m

/-! ### Main Gradient Theorems (Theorems 1 & 2, Appendices A & B) -/

/-- Directional Fréchet derivative of $\gamma_{m,k}^{\mathsf u}$ with respect to
$\mathbf{f}^{\mathsf R}$ (`Theorem 1`, `eqA1`). -/
theorem gradFR_userSINR_spec {Nd Ne K M : ℕ}
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) {fm : Fin M → ℝ} (hfm : ∀ m, 0 < fm m)
    (fR κ : Fin Nd → Fin Ne → ℝ) (hκ : ∀ i l, 0 < κ i l)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    {σuSq : Fin M → Fin K → ℝ} (hσ : ∀ m k, 0 < σuSq m k) (m : Fin M) (k : Fin K) :
    DifferentiableAt ℝ
      (fun x : Fin Nd × Fin Ne → ℝ ↦
        systemUserSINR gu H F fm (Function.curry x) κ W σuSq m k)
      (Function.uncurry fR) ∧
    ∀ δ : Fin Nd × Fin Ne → ℝ,
      fderiv ℝ
        (fun x : Fin Nd × Fin Ne → ℝ ↦
          systemUserSINR gu H F fm (Function.curry x) κ W σuSq m k)
        (Function.uncurry fR) δ =
      ∑ p : Fin Nd × Fin Ne, gradFRUserSINR gu H F fm fR κ W σuSq m k p * δ p := by
  have hfun : (fun x : Fin Nd × Fin Ne → ℝ ↦
      systemUserSINR gu H F fm (Function.curry x) κ W σuSq m k) = fun x : Fin Nd × Fin Ne → ℝ ↦
      userSINROfQHat (gu m k) (H m) (wuBlock (W m)) (wrBlock (W m)) (σuSq m k) k
        (qHat F (fm m) (Function.curry x) κ) := by
    ext x; rw [systemUserSINR_def, userSINROfQHat_eq]
  rw [hfun]
  have hres := hasFDerivAt_userSINROfQHat_comp (gu m k) (H m) (wuBlock (W m)) (wrBlock (W m))
    (hσ m k) k (hasFDerivAt_qHat_fR F (hfm m) fR κ hκ)
  refine ⟨hres.1, fun δ ↦ ?_⟩
  rw [hres.2 δ]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hcurry : Function.curry (Function.uncurry fR) = fR := Function.curry_uncurry fR
  simp only [hcurry, gradFRUserSINR_apply, uHat_apply, tHat_apply,
    userSINRDenom_eq_reduced, desiredNumD_def]

/-- Directional Fréchet derivative of the aggregate user SINR $\gamma^{\mathsf u,\mathsf{tot}}$
with respect to $\mathbf{f}^{\mathsf R}$ (`Theorem 1`, `eq29`). -/
theorem gradFR_userSINRTot_eq {Nd Ne K M : ℕ}
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) {fm : Fin M → ℝ} (hfm : ∀ m, 0 < fm m)
    (fR κ : Fin Nd → Fin Ne → ℝ) (hκ : ∀ i l, 0 < κ i l)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    {σuSq : Fin M → Fin K → ℝ} (hσ : ∀ m k, 0 < σuSq m k) (δ : Fin Nd × Fin Ne → ℝ) :
    fderiv ℝ
      (fun x : Fin Nd × Fin Ne → ℝ ↦
        ∑ m : Fin M, ∑ k : Fin K,
          systemUserSINR gu H F fm (Function.curry x) κ W σuSq m k)
      (Function.uncurry fR) δ =
    ∑ p : Fin Nd × Fin Ne, gradFRUserSINRTot gu H F fm fR κ W σuSq p * δ p := by
  have hdiff : ∀ (m : Fin M) (k : Fin K), DifferentiableAt ℝ
      (fun x : Fin Nd × Fin Ne → ℝ ↦ systemUserSINR gu H F fm (Function.curry x) κ W σuSq m k)
      (Function.uncurry fR) := fun m k ↦ (gradFR_userSINR_spec gu H F hfm fR κ hκ W hσ m k).1
  rw [fderiv_fun_sum fun m _ ↦ DifferentiableAt.fun_sum fun k _ ↦ hdiff m k]
  simp only [sum_apply, gradFRUserSINRTot_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [fderiv_fun_sum fun k _ ↦ hdiff m k, sum_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact (gradFR_userSINR_spec gu H F hfm fR κ hκ W hσ m k).2 δ

/-- Directional Fréchet derivative of the aggregate radar target SNR
$\gamma^{\mathsf r,\mathsf{tot}}$ with respect to $\mathbf{f}^{\mathsf R}$
(sharp repair of `Theorem 1`, `eq30`, `eqA2`). -/
theorem gradFR_radarSNRTot_eq {Nd Ne K M : ℕ} (σrSq : Fin M → ℝ)
    (Gr H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) {fm : Fin M → ℝ} (hfm : ∀ m, 0 < fm m)
    (fR κ : Fin Nd → Fin Ne → ℝ) (hκ : ∀ i l, 0 < κ i l)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ) (δ : Fin Nd × Fin Ne → ℝ) :
    fderiv ℝ
      (fun x : Fin Nd × Fin Ne → ℝ ↦
        ∑ m : Fin M, systemRadarSNR σrSq Gr H F fm (Function.curry x) κ W m)
      (Function.uncurry fR) δ =
    ∑ p : Fin Nd × Fin Ne, gradFRRadarSNRTot σrSq Gr H F fm fR κ W p * δ p := by
  have hfun : ∀ m : Fin M,
      (fun x : Fin Nd × Fin Ne → ℝ ↦
        systemRadarSNR σrSq Gr H F fm (Function.curry x) κ W m) = fun x : Fin Nd × Fin Ne → ℝ ↦
        radarSNROfQHat (σrSq m) (Gr m) (H m) (W m) (qHat F (fm m) (Function.curry x) κ) := by
    intro m; ext x; rw [systemRadarSNR_def, radarSNROfQHat_eq]
  have hdiff : ∀ m : Fin M, DifferentiableAt ℝ
      (fun x : Fin Nd × Fin Ne → ℝ ↦ systemRadarSNR σrSq Gr H F fm (Function.curry x) κ W m)
      (Function.uncurry fR) := by
    intro m; rw [hfun m]
    exact (hasFDerivAt_radarSNROfQHat_comp (σrSq m) (Gr m) (H m) (W m)
      (hasFDerivAt_qHat_fR F (hfm m) fR κ hκ)).1
  rw [fderiv_fun_sum fun m _ ↦ hdiff m]
  simp only [sum_apply, gradFRRadarSNRTot_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hfun m, (hasFDerivAt_radarSNROfQHat_comp (σrSq m) (Gr m) (H m) (W m)
    (hasFDerivAt_qHat_fR F (hfm m) fR κ hκ)).2 δ]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hcurry : Function.curry (Function.uncurry fR) = fR := Function.curry_uncurry fR
  simp [hcurry]

/-- Directional Fréchet derivative of the logarithmic QoS barrier $\Lambda$ with respect to
$\mathbf{f}^{\mathsf R}$ (`Theorem 1`, `eq31`, `eqA3`). -/
theorem gradFR_barrier_eq {Nd Ne K M : ℕ}
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) {fm : Fin M → ℝ} (hfm : ∀ m, 0 < fm m)
    (fR κ : Fin Nd → Fin Ne → ℝ) (hκ : ∀ i l, 0 < κ i l)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    {σuSq : Fin M → Fin K → ℝ} (hσ : ∀ m k, 0 < σuSq m k) (Γmin : Fin K → ℝ)
    (hbar : IsBarrierDomain (systemUserSINR gu H F fm fR κ W σuSq) Γmin)
    (δ : Fin Nd × Fin Ne → ℝ) :
    fderiv ℝ
      (fun x : Fin Nd × Fin Ne → ℝ ↦
        qosBarrier (systemUserSINR gu H F fm (Function.curry x) κ W σuSq) Γmin)
      (Function.uncurry fR) δ =
    ∑ p : Fin Nd × Fin Ne, gradFRBarrier gu H F fm fR κ W σuSq Γmin p * δ p := by
  have hbar' : IsBarrierDomain
      (systemUserSINR gu H F fm (Function.curry (Function.uncurry fR)) κ W σuSq) Γmin := by
    simpa only [Function.curry_uncurry] using hbar
  exact fderiv_qosBarrier_comp
    (fun m k ↦ (gradFR_userSINR_spec gu H F hfm fR κ hκ W hσ m k).1)
    (fun m k δ' ↦ (gradFR_userSINR_spec gu H F hfm fR κ hκ W hσ m k).2 δ')
    Γmin hbar' δ

/-- Directional Fréchet derivative of $\gamma_{m,k}^{\mathsf u}$ with respect to
$\boldsymbol{\kappa}$ (`Theorem 2`, `eqB1`). -/
theorem gradKappa_userSINR_spec {Nd Ne K M : ℕ}
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) {fm : Fin M → ℝ} (hfm : ∀ m, 0 < fm m)
    (fR κ : Fin Nd → Fin Ne → ℝ) (hκ : ∀ i l, 0 < κ i l)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    {σuSq : Fin M → Fin K → ℝ} (hσ : ∀ m k, 0 < σuSq m k) (m : Fin M) (k : Fin K) :
    DifferentiableAt ℝ
      (fun x : Fin Nd × Fin Ne → ℝ ↦
        systemUserSINR gu H F fm fR (Function.curry x) W σuSq m k)
      (Function.uncurry κ) ∧
    ∀ δ : Fin Nd × Fin Ne → ℝ,
      fderiv ℝ
        (fun x : Fin Nd × Fin Ne → ℝ ↦
          systemUserSINR gu H F fm fR (Function.curry x) W σuSq m k)
        (Function.uncurry κ) δ =
      ∑ p : Fin Nd × Fin Ne, gradKappaUserSINR gu H F fm fR κ W σuSq m k p * δ p := by
  have hfun : (fun x : Fin Nd × Fin Ne → ℝ ↦
      systemUserSINR gu H F fm fR (Function.curry x) W σuSq m k) = fun x : Fin Nd × Fin Ne → ℝ ↦
      userSINROfQHat (gu m k) (H m) (wuBlock (W m)) (wrBlock (W m)) (σuSq m k) k
        (qHat F (fm m) fR (Function.curry x)) := by
    ext x; rw [systemUserSINR_def, userSINROfQHat_eq]
  rw [hfun]
  have hres := hasFDerivAt_userSINROfQHat_comp (gu m k) (H m) (wuBlock (W m)) (wrBlock (W m))
    (hσ m k) k (hasFDerivAt_qHat_kappa F (hfm m) fR κ hκ)
  refine ⟨hres.1, fun δ ↦ ?_⟩
  rw [hres.2 δ]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hcurry : Function.curry (Function.uncurry κ) = κ := Function.curry_uncurry κ
  simp only [hcurry, gradKappaUserSINR_apply, uHat_apply, tHat_apply,
    userSINRDenom_eq_reduced, desiredNumD_def]

/-- Directional Fréchet derivative of the aggregate user SINR $\gamma^{\mathsf u,\mathsf{tot}}$
with respect to $\boldsymbol{\kappa}$ (`Theorem 2`, `eq32`). -/
theorem gradKappa_userSINRTot_eq {Nd Ne K M : ℕ}
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) {fm : Fin M → ℝ} (hfm : ∀ m, 0 < fm m)
    (fR κ : Fin Nd → Fin Ne → ℝ) (hκ : ∀ i l, 0 < κ i l)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    {σuSq : Fin M → Fin K → ℝ} (hσ : ∀ m k, 0 < σuSq m k) (δ : Fin Nd × Fin Ne → ℝ) :
    fderiv ℝ
      (fun x : Fin Nd × Fin Ne → ℝ ↦
        ∑ m : Fin M, ∑ k : Fin K,
          systemUserSINR gu H F fm fR (Function.curry x) W σuSq m k)
      (Function.uncurry κ) δ =
    ∑ p : Fin Nd × Fin Ne, gradKappaUserSINRTot gu H F fm fR κ W σuSq p * δ p := by
  have hdiff : ∀ (m : Fin M) (k : Fin K), DifferentiableAt ℝ
      (fun x : Fin Nd × Fin Ne → ℝ ↦ systemUserSINR gu H F fm fR (Function.curry x) W σuSq m k)
      (Function.uncurry κ) := fun m k ↦ (gradKappa_userSINR_spec gu H F hfm fR κ hκ W hσ m k).1
  rw [fderiv_fun_sum fun m _ ↦ DifferentiableAt.fun_sum fun k _ ↦ hdiff m k]
  simp only [sum_apply, gradKappaUserSINRTot_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [fderiv_fun_sum fun k _ ↦ hdiff m k, sum_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact (gradKappa_userSINR_spec gu H F hfm fR κ hκ W hσ m k).2 δ

/-- Directional Fréchet derivative of the aggregate radar target SNR
$\gamma^{\mathsf r,\mathsf{tot}}$ with respect to $\boldsymbol{\kappa}$
(sharp repair of `Theorem 2`, `eq33`, `eqB2`). -/
theorem gradKappa_radarSNRTot_eq {Nd Ne K M : ℕ} (σrSq : Fin M → ℝ)
    (Gr H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) {fm : Fin M → ℝ} (hfm : ∀ m, 0 < fm m)
    (fR κ : Fin Nd → Fin Ne → ℝ) (hκ : ∀ i l, 0 < κ i l)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ) (δ : Fin Nd × Fin Ne → ℝ) :
    fderiv ℝ
      (fun x : Fin Nd × Fin Ne → ℝ ↦
        ∑ m : Fin M, systemRadarSNR σrSq Gr H F fm fR (Function.curry x) W m)
      (Function.uncurry κ) δ =
    ∑ p : Fin Nd × Fin Ne, gradKappaRadarSNRTot σrSq Gr H F fm fR κ W p * δ p := by
  have hfun : ∀ m : Fin M,
      (fun x : Fin Nd × Fin Ne → ℝ ↦
        systemRadarSNR σrSq Gr H F fm fR (Function.curry x) W m) = fun x : Fin Nd × Fin Ne → ℝ ↦
        radarSNROfQHat (σrSq m) (Gr m) (H m) (W m) (qHat F (fm m) fR (Function.curry x)) := by
    intro m; ext x; rw [systemRadarSNR_def, radarSNROfQHat_eq]
  have hdiff : ∀ m : Fin M, DifferentiableAt ℝ
      (fun x : Fin Nd × Fin Ne → ℝ ↦ systemRadarSNR σrSq Gr H F fm fR (Function.curry x) W m)
      (Function.uncurry κ) := by
    intro m; rw [hfun m]
    exact (hasFDerivAt_radarSNROfQHat_comp (σrSq m) (Gr m) (H m) (W m)
      (hasFDerivAt_qHat_kappa F (hfm m) fR κ hκ)).1
  rw [fderiv_fun_sum fun m _ ↦ hdiff m]
  simp only [sum_apply, gradKappaRadarSNRTot_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hfun m, (hasFDerivAt_radarSNROfQHat_comp (σrSq m) (Gr m) (H m) (W m)
    (hasFDerivAt_qHat_kappa F (hfm m) fR κ hκ)).2 δ]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hcurry : Function.curry (Function.uncurry κ) = κ := Function.curry_uncurry κ
  simp [hcurry]

/-- Directional Fréchet derivative of the logarithmic QoS barrier $\Lambda$ with respect to
$\boldsymbol{\kappa}$ (`Theorem 2`, `eq34`, `eqB3`). -/
theorem gradKappa_barrier_eq {Nd Ne K M : ℕ}
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) {fm : Fin M → ℝ} (hfm : ∀ m, 0 < fm m)
    (fR κ : Fin Nd → Fin Ne → ℝ) (hκ : ∀ i l, 0 < κ i l)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    {σuSq : Fin M → Fin K → ℝ} (hσ : ∀ m k, 0 < σuSq m k) (Γmin : Fin K → ℝ)
    (hbar : IsBarrierDomain (systemUserSINR gu H F fm fR κ W σuSq) Γmin)
    (δ : Fin Nd × Fin Ne → ℝ) :
    fderiv ℝ
      (fun x : Fin Nd × Fin Ne → ℝ ↦
        qosBarrier (systemUserSINR gu H F fm fR (Function.curry x) W σuSq) Γmin)
      (Function.uncurry κ) δ =
    ∑ p : Fin Nd × Fin Ne, gradKappaBarrier gu H F fm fR κ W σuSq Γmin p * δ p := by
  have hbar' : IsBarrierDomain
      (systemUserSINR gu H F fm fR (Function.curry (Function.uncurry κ)) W σuSq) Γmin := by
    simpa only [Function.curry_uncurry] using hbar
  exact fderiv_qosBarrier_comp
    (fun m k ↦ (gradKappa_userSINR_spec gu H F hfm fR κ hκ W hσ m k).1)
    (fun m k δ' ↦ (gradKappa_userSINR_spec gu H F hfm fR κ hκ W hσ m k).2 δ')
    Γmin hbar' δ

/-! ### Counterexample to Un-Repaired Eq. (17) -/

/-- Counterexample to un-repaired Eq. (17) (`main.tex:311`) for $N^{\mathsf d} = 1$,
$N^{\mathsf e} = 2$, $K = 1$, $M = 1$: with $\mathbf{H}_0 = \mathbf{I}_2$,
$\mathbf{G}_0^{\mathsf r} = \mathbf{1}\mathbf{1}^T$, $\mathbf{W}_0 = [1\ 0]$,
$\tilde{\sigma}_0^2 = 1$, $f_0 = 1$, $\kappa_{0,0} = \kappa_{0,1} = 1$,
$(F_{0,0}, f_{0,0}^{\mathsf R}) = (1, 1)$, and $(F_{0,1}, f_{0,1}^{\mathsf R}) = (4, \sqrt{2})$,
the true gradient entry $(\nabla_{\mathbf{f}^{\mathsf R}} \gamma^{\mathsf r,\mathsf{tot}})_{0,0}$
equals $8$, whereas replacing $(\mathbf{B}_0^T \otimes \mathbf{J}_2)$ with
$(\mathbf{B}_0 \otimes \mathbf{I}_2)$ yields $0 \neq 8$. -/
theorem gradFR_radarSNRTot_eq30_counterexample :
    let Nd := 1
    let Ne := 2
    let K := 1
    let M := 1
    let σrSq : Fin M → ℝ := fun _ ↦ 1
    let H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ := fun _ ↦ 1
    let Gr : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ :=
      fun _ ↦ radarChannelMatrix 1 (fun _ ↦ 1)
    let fm : Fin M → ℝ := fun _ ↦ 1
    let F : Fin Nd → Fin Ne → ℝ := fun _ l ↦ if l = 0 then 1 else 4
    let fR : Fin Nd → Fin Ne → ℝ := fun _ l ↦ if l = 0 then 1 else Real.sqrt 2
    let κ : Fin Nd → Fin Ne → ℝ := fun _ _ ↦ 1
    let W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ := fun _ _ c ↦ match c with
      | Sum.inl _ => 1
      | Sum.inr _ => 0
    let p₀ : Fin Nd × Fin Ne := (0, 0)
    let C_paper :=
      (Matrix.kronecker (precodingGramB (W 0)) (1 : Matrix (Fin Ne) (Fin Ne) ℂ)) ⊙
        radarMatE (Gr 0) (H 0)
    gradFRRadarSNRTot σrSq Gr H F fm fR κ W p₀ = 8 ∧
      ((2 / (((Nd * Ne : ℕ) : ℝ) * σrSq 0) : ℂ) *
        (bVec F (fm 0) fR κ p₀ *
          star (∑ p' : Fin Nd × Fin Ne, C_paper p₀ p' * qHat F (fm 0) fR κ p'))).re = 0 := by
  intro Nd Ne K M σrSq H Gr fm F fR κ W p₀ C_paper
  have hB : precodingGramB (W 0) 0 0 = 1 := by
    dsimp only [Nd, K, M]
    rw [precodingGramB_def, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
      Fin.sum_univ_one, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
    simp [W]
  have hE : ∀ p₁ p₂ : Fin Nd × Fin Ne, radarMatE (Gr 0) (H 0) p₁ p₂ = 2 := by
    intro p₁ p₂
    dsimp only [Nd, Ne, M]
    rw [radarMatE_def, Matrix.mul_assoc (H 0)ᴴ (Gr 0)ᴴ (Gr 0),
      Matrix.mul_assoc (H 0)ᴴ ((Gr 0)ᴴ * (Gr 0)) (H 0)]
    simp only [H, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [Matrix.conjTranspose_apply, Gr, radarChannelMatrix_apply]
    norm_num
  have hq0 : qHat F (fm 0) fR κ (0, 0) = Complex.I := by
    rw [qHat_apply, lorentzResponse_def]
    simp only [F, fm, fR, κ, ↓reduceIte, Complex.ofReal_one, one_pow, sub_self, zero_sub, mul_one]
    calc
      (1 : ℂ) / (-Complex.I) = Complex.I / (-Complex.I * Complex.I) := by
        rw [div_eq_div_iff (neg_ne_zero.mpr Complex.I_ne_zero)
          (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) Complex.I_ne_zero)]
        ring
      _ = Complex.I := by simp [Complex.I_mul_I]
  have hq1 : qHat F (fm 0) fR κ (0, 1) = 2 + 2 * Complex.I := by
    rw [qHat_apply, lorentzResponse_def]
    simp only [F, fm, fR, κ, one_ne_zero, ↓reduceIte, Complex.ofReal_ofNat, Complex.ofReal_one,
      one_pow, mul_one]
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [hsq]
    have hden : (2 : ℂ) - 1 - Complex.I = 1 - Complex.I := by ring
    rw [hden]
    refine div_eq_of_eq_mul (by intro h; have := congrArg Complex.im h; simp at this) ?_
    calc
      (4 : ℂ) = (2 + 2 * Complex.I) * (1 - Complex.I) + 2 * (Complex.I * Complex.I + 1) := by
        ring
      _ = (2 + 2 * Complex.I) * (1 - Complex.I) := by rw [Complex.I_mul_I]; ring
  have hb0 : bVec F (fm 0) fR κ (0, 0) = 2 := by
    rw [bVec_apply, lorentzDerivFR_def]
    simp only [F, fm, fR, κ, ↓reduceIte, Complex.ofReal_one, mul_one, one_pow, sub_self, zero_sub]
    calc
      -(2 : ℂ) / (-Complex.I) ^ 2 = -(2 : ℂ) / (Complex.I * Complex.I) := by ring
      _ = 2 := by rw [Complex.I_mul_I]; norm_num
  constructor
  · dsimp only [M]
    rw [gradFRRadarSNRTot_apply, Fin.sum_univ_one]
    dsimp only [Nd, Ne, p₀]
    rw [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two]
    simp only [Matrix.hadamard_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
      Matrix.transpose_apply, allOnesMatrix_apply, hB, hE, one_mul, mul_one, hq0, hq1, hb0, σrSq]
    norm_num [Complex.conj_I]
  · dsimp only [Nd, Ne, p₀]
    rw [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two]
    simp only [C_paper, Matrix.hadamard_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
      hB, hE, Matrix.one_apply, one_mul, hq0, hq1, hb0, σrSq]
    norm_num [Complex.conj_I]

end Papers.arxiv_2607_03389
