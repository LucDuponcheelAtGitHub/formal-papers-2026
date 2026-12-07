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
# Closed-Form Digital Beamforming Gradients for Joint Precoding

This module formalizes Theorem 3 and Appendix C of Gharagezlou et al., deriving the exact
closed-form gradients of the aggregate communication user SINR $\gamma^{\mathsf u,\mathsf{tot}}$,
the aggregate radar target SNR $\gamma^{\mathsf r,\mathsf{tot}}$, and the logarithmic QoS barrier
$\Lambda$ with respect to the joint digital precoding matrix
$\mathbf{W}_m = [\mathbf{W}_m^{\mathsf r}\ \mathbf{W}_m^{\mathsf u}]$, verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `gradWuDesiredTerm` and `gradWu_desiredSINR_eq`: gradient of user $k$'s desired SINR
  $\gamma_{m,k}^{\mathsf u}$ with respect to $\mathbf{w}_{m,k}^{\mathsf u}$ (`eq23`, `appC1`).
- `gradWuInterfTerm` and `gradWu_interfSINR_eq`: gradient of user $j$'s SINR
  $\gamma_{m,j}^{\mathsf u}$ ($j \neq k$) with respect to $\mathbf{w}_{m,k}^{\mathsf u}$
  (`eq23`, `appC2`).
- `gradWuUserSINRTot` and `gradWu_userSINRTot_eq`: closed-form gradient
  $\nabla_{\mathbf{w}_{m,k}^{\mathsf u}} \gamma^{\mathsf u,\mathsf{tot}}$ (`Theorem 3`, `eq23`).
- `gradWrUserSINRTot` and `gradWr_userSINRTot_eq`: closed-form gradient
  $\nabla_{\mathbf{w}_{m,j}^{\mathsf r}} \gamma^{\mathsf u,\mathsf{tot}}$ (`Theorem 3`, `eq24`).
- `gradWUserSINR`, `gradWUserSINRTot`, `gradWUserSINRTot_eq_sum`, and `gradW_userSINR_eq`: full
  matrix gradient $\nabla_{\mathbf{W}_m} \gamma_{m,k}^{\mathsf u}$ and block decomposition
  (`Theorem 3`, `eq26`).
- `gradWRadarSNRTot` and `gradW_radarSNRTot_eq`: closed-form matrix gradient
  $\nabla_{\mathbf{W}_m} \gamma^{\mathsf r,\mathsf{tot}}$ (`Theorem 3`, `eq25`).
- `gradWBarrier` and `gradW_barrier_eq`: closed-form matrix gradient
  $\nabla_{\mathbf{W}_m} \Lambda$ (`Theorem 3`, `eq26`).

## Source correspondence

- `main.tex` (`arXiv:2607.03389v1`), Section III-A Theorem 3
  (Eqs. (25)–(28)) and Appendix C (Eqs. (41)–(42)).

## Formalization Notes

- None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2607_03389

open scoped Matrix ComplexConjugate Topology

/-! ### Closed-Form Beamforming Gradient Definitions (Theorem 3, Appendix C) -/

/-- Desired-signal contribution
$\nabla_{\mathbf{w}_{m,k}^{\mathsf u}} \gamma_{m,k}^{\mathsf u} =
  \frac{2 \mathbf{v}_{m,k}^H \mathbf{v}_{m,k} \mathbf{w}_{m,k}^{\mathsf u}}{A_{m,k}}$
to user $k$'s SINR gradient (`Theorem 3`, `eq23`, `appC1`). -/
noncomputable def gradWuDesiredTerm {Nd K : ℕ} (v : Fin Nd → ℂ)
    (Wu : Matrix (Fin Nd) (Fin K) ℂ) (Wr : Matrix (Fin Nd) (Fin Nd) ℂ)
    (σSq : ℝ) (k : Fin K) : Fin Nd → ℂ :=
  fun n ↦ ((2 / userSINRDenom v Wu Wr σSq k : ℝ) : ℂ) * star (v n) * (∑ r : Fin Nd, v r * Wu r k)

@[simp]
lemma gradWuDesiredTerm_apply {Nd K : ℕ} (v : Fin Nd → ℂ)
    (Wu : Matrix (Fin Nd) (Fin K) ℂ) (Wr : Matrix (Fin Nd) (Fin Nd) ℂ)
    (σSq : ℝ) (k : Fin K) (n : Fin Nd) :
    gradWuDesiredTerm v Wu Wr σSq k n =
      ((2 / userSINRDenom v Wu Wr σSq k : ℝ) : ℂ) *
        star (v n) * (∑ r : Fin Nd, v r * Wu r k) := by
  simp only [gradWuDesiredTerm]

/-- Cross-user interference contribution
$\nabla_{\mathbf{w}_{m,k}^{\mathsf u}} \gamma_{m,j}^{\mathsf u} =
  -2 \frac{\vert \mathbf{v}_{m,j} \mathbf{w}_{m,j}^{\mathsf u} \vert^2}{A_{m,j}^2}
  \mathbf{v}_{m,j}^H \mathbf{v}_{m,j} \mathbf{w}_{m,k}^{\mathsf u}$ ($j \neq k$)
to the SINR gradient with respect to $\mathbf{w}_{m,k}^{\mathsf u}$
(`Theorem 3`, `eq23`, `appC2`). -/
noncomputable def gradWuInterfTerm {Nd K : ℕ} (v : Fin Nd → ℂ)
    (Wu : Matrix (Fin Nd) (Fin K) ℂ) (Wr : Matrix (Fin Nd) (Fin Nd) ℂ)
    (σSq : ℝ) (j k : Fin K) : Fin Nd → ℂ :=
  fun n ↦
    -2 * ((Complex.normSq (∑ r : Fin Nd, v r * Wu r j) /
      userSINRDenom v Wu Wr σSq j ^ 2 : ℝ) : ℂ) *
      star (v n) * (∑ r : Fin Nd, v r * Wu r k)

@[simp]
lemma gradWuInterfTerm_apply {Nd K : ℕ} (v : Fin Nd → ℂ)
    (Wu : Matrix (Fin Nd) (Fin K) ℂ) (Wr : Matrix (Fin Nd) (Fin Nd) ℂ)
    (σSq : ℝ) (j k : Fin K) (n : Fin Nd) :
    gradWuInterfTerm v Wu Wr σSq j k n =
      -2 * ((Complex.normSq (∑ r : Fin Nd, v r * Wu r j) /
        userSINRDenom v Wu Wr σSq j ^ 2 : ℝ) : ℂ) *
        star (v n) * (∑ r : Fin Nd, v r * Wu r k) := by
  simp only [gradWuInterfTerm]

/-- Closed-form gradient $\nabla_{\mathbf{w}_{m,k}^{\mathsf u}} \gamma^{\mathsf u,\mathsf{tot}}$
of the aggregate communication user SINR with respect to the $k$-th communication beamforming
column $\mathbf{w}_{m,k}^{\mathsf u}$ at subcarrier $m$ (`Theorem 3`, `eq23`). -/
noncomputable def gradWuUserSINRTot {Nd Ne K M : ℕ}
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ) (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (σuSq : Fin M → Fin K → ℝ) (m : Fin M) (k : Fin K) : Fin Nd → ℂ :=
  fun n ↦
    let Q := dmaWeightMatrix F (fm m) fR κ
    gradWuDesiredTerm (effUserChannel (gu m k) (H m) Q) (wuBlock (W m)) (wrBlock (W m))
        (σuSq m k) k n +
      ∑ j ∈ Finset.univ.erase k,
        gradWuInterfTerm (effUserChannel (gu m j) (H m) Q) (wuBlock (W m)) (wrBlock (W m))
          (σuSq m j) j k n

@[simp]
lemma gradWuUserSINRTot_apply {Nd Ne K M : ℕ}
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ) (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (σuSq : Fin M → Fin K → ℝ) (m : Fin M) (k : Fin K) (n : Fin Nd) :
    gradWuUserSINRTot gu H F fm fR κ W σuSq m k n =
      gradWuDesiredTerm (effUserChannel (gu m k) (H m) (dmaWeightMatrix F (fm m) fR κ))
          (wuBlock (W m)) (wrBlock (W m)) (σuSq m k) k n +
        ∑ j ∈ Finset.univ.erase k,
          gradWuInterfTerm (effUserChannel (gu m j) (H m) (dmaWeightMatrix F (fm m) fR κ))
            (wuBlock (W m)) (wrBlock (W m)) (σuSq m j) j k n := by
  simp only [gradWuUserSINRTot]

/-- Closed-form gradient $\nabla_{\mathbf{w}_{m,j}^{\mathsf r}} \gamma^{\mathsf u,\mathsf{tot}}$
of the aggregate communication user SINR with respect to the $j$-th radar beamforming column
$\mathbf{w}_{m,j}^{\mathsf r}$ at subcarrier $m$ (`Theorem 3`, `eq24`). -/
noncomputable def gradWrUserSINRTot {Nd Ne K M : ℕ}
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ) (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (σuSq : Fin M → Fin K → ℝ) (m : Fin M) (j : Fin Nd) : Fin Nd → ℂ :=
  fun n ↦
    let Q := dmaWeightMatrix F (fm m) fR κ
    let Wu := wuBlock (W m)
    let Wr := wrBlock (W m)
    (-2 * ∑ k : Fin K,
      (((Complex.normSq (∑ r : Fin Nd, effUserChannel (gu m k) (H m) Q r * Wu r k) /
          userSINRDenom (effUserChannel (gu m k) (H m) Q) Wu Wr (σuSq m k) k ^ 2 : ℝ) : ℂ) *
        star (effUserChannel (gu m k) (H m) Q n) *
        (∑ r : Fin Nd, effUserChannel (gu m k) (H m) Q r * Wr r j)))

@[simp]
lemma gradWrUserSINRTot_apply {Nd Ne K M : ℕ}
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ) (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (σuSq : Fin M → Fin K → ℝ) (m : Fin M) (j : Fin Nd) (n : Fin Nd) :
    gradWrUserSINRTot gu H F fm fR κ W σuSq m j n =
      -2 * ∑ k : Fin K,
        (((Complex.normSq
              (∑ r : Fin Nd, effUserChannel (gu m k) (H m) (dmaWeightMatrix F (fm m) fR κ) r *
                wuBlock (W m) r k) /
            userSINRDenom (effUserChannel (gu m k) (H m) (dmaWeightMatrix F (fm m) fR κ))
              (wuBlock (W m)) (wrBlock (W m)) (σuSq m k) k ^ 2 : ℝ) : ℂ) *
          star (effUserChannel (gu m k) (H m) (dmaWeightMatrix F (fm m) fR κ) n) *
          (∑ r : Fin Nd, effUserChannel (gu m k) (H m) (dmaWeightMatrix F (fm m) fR κ) r *
            wrBlock (W m) r j)) := by
  simp only [gradWrUserSINRTot]

/-- Full matrix gradient $\nabla_{\mathbf{W}_m} \gamma_{m,k}^{\mathsf u} \in
\mathbb{C}^{N^{\mathsf d} \times (N^{\mathsf d} + K)}$ of user $k$'s SINR at subcarrier $m$ with
respect to the joint precoding matrix $\mathbf{W}_m$ (`Theorem 3`, `eq26`). -/
noncomputable def gradWUserSINR {Nd Ne K M : ℕ}
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ) (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (σuSq : Fin M → Fin K → ℝ) (m : Fin M) (k : Fin K) :
    Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ :=
  fun n c ↦
    let Q := dmaWeightMatrix F (fm m) fR κ
    let v := effUserChannel (gu m k) (H m) Q
    let Wu := wuBlock (W m)
    let Wr := wrBlock (W m)
    match c with
    | Sum.inl j =>
        -2 * ((Complex.normSq (∑ r : Fin Nd, v r * Wu r k) /
          userSINRDenom v Wu Wr (σuSq m k) k ^ 2 : ℝ) : ℂ) *
          star (v n) * (∑ r : Fin Nd, v r * Wr r j)
    | Sum.inr i =>
        if i = k then gradWuDesiredTerm v Wu Wr (σuSq m k) k n
        else gradWuInterfTerm v Wu Wr (σuSq m k) k i n

@[simp]
lemma gradWUserSINR_inl {Nd Ne K M : ℕ}
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ) (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (σuSq : Fin M → Fin K → ℝ) (m : Fin M) (k : Fin K) (n j : Fin Nd) :
    gradWUserSINR gu H F fm fR κ W σuSq m k n (Sum.inl j) =
      -2 * ((Complex.normSq
          (∑ r : Fin Nd, effUserChannel (gu m k) (H m) (dmaWeightMatrix F (fm m) fR κ) r *
            wuBlock (W m) r k) /
        userSINRDenom (effUserChannel (gu m k) (H m) (dmaWeightMatrix F (fm m) fR κ))
          (wuBlock (W m)) (wrBlock (W m)) (σuSq m k) k ^ 2 : ℝ) : ℂ) *
        star (effUserChannel (gu m k) (H m) (dmaWeightMatrix F (fm m) fR κ) n) *
        (∑ r : Fin Nd, effUserChannel (gu m k) (H m) (dmaWeightMatrix F (fm m) fR κ) r *
          wrBlock (W m) r j) := by
  simp only [gradWUserSINR]

@[simp]
lemma gradWUserSINR_inr {Nd Ne K M : ℕ}
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ) (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (σuSq : Fin M → Fin K → ℝ) (m : Fin M) (k : Fin K) (n : Fin Nd) (i : Fin K) :
    gradWUserSINR gu H F fm fR κ W σuSq m k n (Sum.inr i) =
      if i = k then
        gradWuDesiredTerm (effUserChannel (gu m k) (H m) (dmaWeightMatrix F (fm m) fR κ))
          (wuBlock (W m)) (wrBlock (W m)) (σuSq m k) k n
      else
        gradWuInterfTerm (effUserChannel (gu m k) (H m) (dmaWeightMatrix F (fm m) fR κ))
          (wuBlock (W m)) (wrBlock (W m)) (σuSq m k) k i n := by
  simp only [gradWUserSINR]

/-- Full matrix gradient $\nabla_{\mathbf{W}_m} \gamma^{\mathsf u,\mathsf{tot}} \in
\mathbb{C}^{N^{\mathsf d} \times (N^{\mathsf d} + K)}$ of the aggregate communication user SINR
with respect to $\mathbf{W}_m$, assembling the radar columns (`eq24`) and communication columns
(`eq23`). -/
noncomputable def gradWUserSINRTot {Nd Ne K M : ℕ}
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ) (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (σuSq : Fin M → Fin K → ℝ) (m : Fin M) : Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ :=
  jointPrecodingMatrix
    (Matrix.of fun n j ↦ gradWrUserSINRTot gu H F fm fR κ W σuSq m j n)
    (Matrix.of fun n k ↦ gradWuUserSINRTot gu H F fm fR κ W σuSq m k n)

@[simp]
lemma gradWUserSINRTot_inl {Nd Ne K M : ℕ}
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ) (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (σuSq : Fin M → Fin K → ℝ) (m : Fin M) (n j : Fin Nd) :
    gradWUserSINRTot gu H F fm fR κ W σuSq m n (Sum.inl j) =
      gradWrUserSINRTot gu H F fm fR κ W σuSq m j n := by
  simp only [gradWUserSINRTot, jointPrecodingMatrix_inl, Matrix.of_apply]

@[simp]
lemma gradWUserSINRTot_inr {Nd Ne K M : ℕ}
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ) (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (σuSq : Fin M → Fin K → ℝ) (m : Fin M) (n : Fin Nd) (k : Fin K) :
    gradWUserSINRTot gu H F fm fR κ W σuSq m n (Sum.inr k) =
      gradWuUserSINRTot gu H F fm fR κ W σuSq m k n := by
  simp only [gradWUserSINRTot, jointPrecodingMatrix_inr, Matrix.of_apply]

/-- The aggregate matrix gradient $\nabla_{\mathbf{W}_m} \gamma^{\mathsf u,\mathsf{tot}}$ equals
the sum $\sum_{k=1}^K \nabla_{\mathbf{W}_m} \gamma_{m,k}^{\mathsf u}$ (`Theorem 3`, `eq23`,
`eq24`). -/
theorem gradWUserSINRTot_eq_sum {Nd Ne K M : ℕ}
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ) (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (σuSq : Fin M → Fin K → ℝ) (m : Fin M) :
    gradWUserSINRTot gu H F fm fR κ W σuSq m =
      ∑ k : Fin K, gradWUserSINR gu H F fm fR κ W σuSq m k := by
  ext n c; cases c with
  | inl j =>
    simp only [gradWUserSINRTot_inl, gradWrUserSINRTot_apply, Matrix.sum_apply,
      gradWUserSINR_inl, Finset.mul_sum, mul_assoc]
  | inr col =>
    simp only [gradWUserSINRTot_inr, gradWuUserSINRTot_apply, Matrix.sum_apply, gradWUserSINR_inr]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ col)]
    simp only [↓reduceIte]; congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hne : col ≠ k := (Finset.ne_of_mem_erase hk).symm
    simp [hne]

/-- Closed-form matrix gradient
$\nabla_{\mathbf{W}_m} \gamma^{\mathsf r,\mathsf{tot}} =
  \frac{2}{N \tilde{\sigma}_m^2} \mathbf{Q}_m^H \mathbf{H}_m^H (\mathbf{G}_m^{\mathsf r})^H
  \mathbf{G}_m^{\mathsf r} \mathbf{H}_m \mathbf{Q}_m \mathbf{W}_m$
of the aggregate radar target SNR with respect to $\mathbf{W}_m$ (`Theorem 3`, `eq25`,
`Appendix C`). -/
noncomputable def gradWRadarSNRTot {Nd Ne K M : ℕ} (σrSq : Fin M → ℝ)
    (Gr H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ) (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (m : Fin M) : Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ :=
  let Q := dmaWeightMatrix F (fm m) fR κ
  ((2 / (((Nd * Ne : ℕ) : ℝ) * σrSq m) : ℝ) : ℂ) • (Qᴴ * radarMatE (Gr m) (H m) * Q * W m)

lemma gradWRadarSNRTot_def {Nd Ne K M : ℕ} (σrSq : Fin M → ℝ)
    (Gr H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ) (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ) (m : Fin M) :
    gradWRadarSNRTot σrSq Gr H F fm fR κ W m =
      ((2 / (((Nd * Ne : ℕ) : ℝ) * σrSq m) : ℝ) : ℂ) •
        ((dmaWeightMatrix F (fm m) fR κ)ᴴ * radarMatE (Gr m) (H m) *
          dmaWeightMatrix F (fm m) fR κ * W m) := by
  simp only [gradWRadarSNRTot]

@[simp]
lemma gradWRadarSNRTot_apply {Nd Ne K M : ℕ} (σrSq : Fin M → ℝ)
    (Gr H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ) (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (m : Fin M) (n : Fin Nd) (c : Fin Nd ⊕ Fin K) :
    gradWRadarSNRTot σrSq Gr H F fm fR κ W m n c =
      ((2 / (((Nd * Ne : ℕ) : ℝ) * σrSq m) : ℝ) : ℂ) *
        (((dmaWeightMatrix F (fm m) fR κ)ᴴ * radarMatE (Gr m) (H m) *
          dmaWeightMatrix F (fm m) fR κ * W m) n c) := by
  simp only [gradWRadarSNRTot_def, Matrix.smul_apply, smul_eq_mul]

/-- Expanded matrix product form of $\nabla_{\mathbf{W}_m} \gamma^{\mathsf r,\mathsf{tot}}$
matching Eq. (27) directly. -/
lemma gradWRadarSNRTot_eq_expanded {Nd Ne K M : ℕ} (σrSq : Fin M → ℝ)
    (Gr H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ) (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ) (m : Fin M) :
    gradWRadarSNRTot σrSq Gr H F fm fR κ W m =
      ((2 / (((Nd * Ne : ℕ) : ℝ) * σrSq m) : ℝ) : ℂ) •
        ((dmaWeightMatrix F (fm m) fR κ)ᴴ * (H m)ᴴ * (Gr m)ᴴ *
          Gr m * H m * dmaWeightMatrix F (fm m) fR κ * W m) := by
  rw [gradWRadarSNRTot_def, radarMatE_def]; simp only [Matrix.mul_assoc]

/-- Closed-form matrix gradient
$\nabla_{\mathbf{W}_m} \Lambda =
  \sum_{k=1}^K \frac{\nabla_{\mathbf{W}_m} \gamma_{m,k}^{\mathsf u}}
  {\sum_{\ell=1}^M \gamma_{\ell,k}^{\mathsf u} - \Gamma_k^{\mathsf{min}}}$
of the logarithmic QoS barrier with respect to $\mathbf{W}_m$ (`Theorem 3`, `eq26`). -/
noncomputable def gradWBarrier {Nd Ne K M : ℕ}
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ) (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (σuSq : Fin M → Fin K → ℝ) (Γmin : Fin K → ℝ)
    (m : Fin M) : Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ :=
  ∑ k : Fin K,
    ((1 / ((∑ ℓ : Fin M, systemUserSINR gu H F fm fR κ W σuSq ℓ k) - Γmin k) : ℝ) : ℂ) •
      gradWUserSINR gu H F fm fR κ W σuSq m k

lemma gradWBarrier_def {Nd Ne K M : ℕ}
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ) (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (σuSq : Fin M → Fin K → ℝ) (Γmin : Fin K → ℝ) (m : Fin M) :
    gradWBarrier gu H F fm fR κ W σuSq Γmin m =
      ∑ k : Fin K,
        ((1 / ((∑ ℓ : Fin M, systemUserSINR gu H F fm fR κ W σuSq ℓ k) - Γmin k) : ℝ) : ℂ) •
          gradWUserSINR gu H F fm fR κ W σuSq m k := by
  simp only [gradWBarrier]

@[simp]
lemma gradWBarrier_apply {Nd Ne K M : ℕ}
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ) (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (σuSq : Fin M → Fin K → ℝ) (Γmin : Fin K → ℝ)
    (m : Fin M) (n : Fin Nd) (c : Fin Nd ⊕ Fin K) :
    gradWBarrier gu H F fm fR κ W σuSq Γmin m n c =
      ∑ k : Fin K,
        ((1 / ((∑ ℓ : Fin M, systemUserSINR gu H F fm fR κ W σuSq ℓ k) - Γmin k) : ℝ) : ℂ) *
          gradWUserSINR gu H F fm fR κ W σuSq m k n c := by
  simp [gradWBarrier_def, Matrix.sum_apply]

/-! ### Wirtinger Calculus Helpers for Precoding Matrices -/

private noncomputable def piEntryCLM {α β : Type*} (a : α) (b : β) : (α → β → ℂ) →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : β ↦ ℂ) b).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : α ↦ β → ℂ) a)

@[simp]
private lemma piEntryCLM_apply {α β : Type*} (a : α) (b : β) (X : α → β → ℂ) :
    piEntryCLM a b X = X a b := by
  simp only [piEntryCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]

private noncomputable def colDotCLM {Nd : ℕ} {ι : Type*}
    (v : Fin Nd → ℂ) (col : ι) : (Fin Nd → ι → ℂ) →L[ℂ] ℂ :=
  ∑ n : Fin Nd, v n • piEntryCLM n col

@[simp]
private lemma colDotCLM_apply {Nd : ℕ} {ι : Type*}
    (v : Fin Nd → ℂ) (col : ι) (X : Fin Nd → ι → ℂ) :
    colDotCLM v col X = ∑ n : Fin Nd, v n * X n col := by
  simp [colDotCLM, smul_eq_mul]

private lemma differentiable_normSq_colDot {Nd : ℕ} {ι : Type*} [Finite ι]
    (v : Fin Nd → ℂ) (col : ι) :
    Differentiable ℝ (fun X : Fin Nd → ι → ℂ ↦ Complex.normSq (∑ n : Fin Nd, v n * X n col)) := by
  have : Fintype ι := Fintype.ofFinite ι
  intro X
  have hfun : (fun Y : Fin Nd → ι → ℂ ↦ Complex.normSq (∑ n : Fin Nd, v n * Y n col)) =
      fun Y ↦ ((colDotCLM v col Y) * star (colDotCLM v col Y)).re := by
    ext Y; simp only [colDotCLM_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  rw [hfun]
  have hL : DifferentiableAt ℝ (colDotCLM v col) X :=
    (colDotCLM v col).differentiableAt.restrictScalars ℝ
  exact Complex.reCLM.differentiableAt.comp X (hL.mul (Complex.conjCLE.differentiableAt.comp X hL))

private lemma conjWirtingerDeriv_normSq_colDot {Nd : ℕ} {ι : Type*} [Fintype ι]
    (v : Fin Nd → ℂ) (col : ι) (X ΔX : Fin Nd → ι → ℂ) :
    TauCeti.conjWirtingerDeriv
        (fun Y : Fin Nd → ι → ℂ ↦ (Complex.normSq (∑ n : Fin Nd, v n * Y n col) : ℂ)) X ΔX =
      ∑ n : Fin Nd, star (ΔX n col) * (star (v n) * (∑ r : Fin Nd, v r * X r col)) := by
  have hfun : (fun Y : Fin Nd → ι → ℂ ↦ (Complex.normSq (∑ n : Fin Nd, v n * Y n col) : ℂ)) =
      fun Y ↦ (Complex.normSq (colDotCLM v col Y) : ℂ) := by ext Y; simp
  rw [hfun, conjWirtingerDeriv_normSq_linear (colDotCLM v col) X ΔX, colDotCLM_apply,
    colDotCLM_apply, star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [star_mul']; ring

private noncomputable def gradWmUserSINR {Nd K : ℕ} (v : Fin Nd → ℂ)
    (Wu : Matrix (Fin Nd) (Fin K) ℂ) (Wr : Matrix (Fin Nd) (Fin Nd) ℂ)
    (σSq : ℝ) (k : Fin K) : Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ :=
  fun n c ↦ match c with
    | Sum.inl j =>
        -2 * ((Complex.normSq (∑ r : Fin Nd, v r * Wu r k) /
          userSINRDenom v Wu Wr σSq k ^ 2 : ℝ) : ℂ) * star (v n) * (∑ r : Fin Nd, v r * Wr r j)
    | Sum.inr i =>
        if i = k then gradWuDesiredTerm v Wu Wr σSq k n
        else gradWuInterfTerm v Wu Wr σSq k i n

private lemma two_re_star_mul_eq {a b : ℂ} : 2 * (star b * a).re = (star (2 * a) * b).re := by
  simp only [Complex.star_def, map_mul, map_ofNat, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]; ring

private lemma fderiv_matrix_eq_pi {α β F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Matrix α β ℂ → F) (X₀ ΔX : Matrix α β ℂ) :
    fderiv ℝ f X₀ ΔX = fderiv ℝ (fun Y : α → β → ℂ ↦ f (Matrix.of Y)) X₀ ΔX := rfl

private lemma hasFDerivAt_userSINR_Wm {Nd K : ℕ}
    (v : Fin Nd → ℂ) (Wm : Fin Nd → (Fin Nd ⊕ Fin K) → ℂ) {σSq : ℝ} (hσ : 0 < σSq) (k : Fin K) :
    DifferentiableAt ℝ
      (fun X : Fin Nd → (Fin Nd ⊕ Fin K) → ℂ ↦
        userSINR v (wuBlock (Matrix.of X)) (wrBlock (Matrix.of X)) σSq k) Wm ∧
    ∀ ΔW : Fin Nd → (Fin Nd ⊕ Fin K) → ℂ,
      fderiv ℝ
        (fun X : Fin Nd → (Fin Nd ⊕ Fin K) → ℂ ↦
          userSINR v (wuBlock (Matrix.of X)) (wrBlock (Matrix.of X)) σSq k) Wm ΔW =
      Complex.re (∑ n : Fin Nd, ∑ c : Fin Nd ⊕ Fin K,
        star (gradWmUserSINR v (wuBlock (Matrix.of Wm))
          (wrBlock (Matrix.of Wm)) σSq k n c) * ΔW n c) := by
  let num : (Fin Nd → (Fin Nd ⊕ Fin K) → ℂ) → ℝ := fun X ↦
    Complex.normSq (∑ n : Fin Nd, v n * X n (Sum.inr k))
  let den : (Fin Nd → (Fin Nd ⊕ Fin K) → ℂ) → ℝ := fun X ↦
    (∑ i ∈ Finset.univ.erase k, Complex.normSq (∑ n : Fin Nd, v n * X n (Sum.inr i))) +
      (∑ j : Fin Nd, Complex.normSq (∑ n : Fin Nd, v n * X n (Sum.inl j))) + σSq
  have hnum_diff : DifferentiableAt ℝ num Wm := differentiable_normSq_colDot v (Sum.inr k) Wm
  have hden_diff : DifferentiableAt ℝ den Wm :=
    ((DifferentiableAt.fun_sum fun i _ ↦ differentiable_normSq_colDot v (Sum.inr i) Wm).add
      (DifferentiableAt.fun_sum fun j _ ↦ differentiable_normSq_colDot v (Sum.inl j) Wm)).add
      (differentiableAt_const _)
  have hden_eq : ∀ X, den X =
      userSINRDenom v (wuBlock (Matrix.of X)) (wrBlock (Matrix.of X)) σSq k :=
    fun _ ↦ by simp only [den, userSINRDenom_def, wuBlock_apply, wrBlock_apply, Matrix.of_apply]
  have hden_ne : den Wm ≠ 0 := by
    rw [hden_eq]; exact (userSINRDenom_pos v (wuBlock (Matrix.of Wm))
      (wrBlock (Matrix.of Wm)) hσ k).ne'
  have hdiff : DifferentiableAt ℝ (fun X ↦ num X / den X) Wm := by
    have heq : (fun X ↦ num X / den X) = fun X ↦ num X * (den X)⁻¹ :=
      funext fun X ↦ div_eq_mul_inv _ _
    rw [heq]; exact hnum_diff.mul (hden_diff.inv hden_ne)
  have heq_sinr :
      (fun X ↦ userSINR v (wuBlock (Matrix.of X)) (wrBlock (Matrix.of X)) σSq k) =
        fun X ↦ num X / den X := by
    ext X
    simp only [userSINR_def, num, den, userSINRDenom_def, wuBlock_apply, wrBlock_apply,
      Matrix.of_apply]
  rw [heq_sinr]
  refine ⟨hdiff, fun ΔW ↦ ?_⟩
  rw [fderiv_re_eq_two_re_conjWirtingerDeriv hdiff ΔW,
    conjWirtingerDeriv_realDiv hnum_diff hden_diff hden_ne ΔW]
  have hnum_cw : TauCeti.conjWirtingerDeriv (fun X ↦ (num X : ℂ)) Wm ΔW =
      ∑ n : Fin Nd, star (ΔW n (Sum.inr k)) *
        (star (v n) * (∑ r : Fin Nd, v r * Wm r (Sum.inr k))) :=
    conjWirtingerDeriv_normSq_colDot v (Sum.inr k) Wm ΔW
  have hden_cw : TauCeti.conjWirtingerDeriv (fun X ↦ (den X : ℂ)) Wm ΔW =
      (∑ i ∈ Finset.univ.erase k, ∑ n : Fin Nd, star (ΔW n (Sum.inr i)) *
        (star (v n) * (∑ r : Fin Nd, v r * Wm r (Sum.inr i)))) +
      (∑ j : Fin Nd, ∑ n : Fin Nd, star (ΔW n (Sum.inl j)) *
        (star (v n) * (∑ r : Fin Nd, v r * Wm r (Sum.inl j)))) := by
    have hd1 : DifferentiableAt ℝ (fun X : Fin Nd → (Fin Nd ⊕ Fin K) → ℂ ↦
        ∑ i ∈ Finset.univ.erase k, (Complex.normSq (∑ n : Fin Nd, v n * X n (Sum.inr i)) : ℂ)) Wm :=
      DifferentiableAt.fun_sum fun i _ ↦ Complex.ofRealCLM.differentiableAt.comp Wm
        (differentiable_normSq_colDot v (Sum.inr i) Wm)
    have hd2 : DifferentiableAt ℝ (fun X : Fin Nd → (Fin Nd ⊕ Fin K) → ℂ ↦
        ∑ j : Fin Nd, (Complex.normSq (∑ n : Fin Nd, v n * X n (Sum.inl j)) : ℂ)) Wm :=
      DifferentiableAt.fun_sum fun j _ ↦ Complex.ofRealCLM.differentiableAt.comp Wm
        (differentiable_normSq_colDot v (Sum.inl j) Wm)
    have hden_c : (fun X : Fin Nd → (Fin Nd ⊕ Fin K) → ℂ ↦ (den X : ℂ)) =
        (fun X ↦ ∑ i ∈ Finset.univ.erase k,
          (Complex.normSq (∑ n : Fin Nd, v n * X n (Sum.inr i)) : ℂ)) +
        ((fun X ↦ ∑ j : Fin Nd,
          (Complex.normSq (∑ n : Fin Nd, v n * X n (Sum.inl j)) : ℂ)) +
        fun _ ↦ (σSq : ℂ)) := by ext X; simp [den, add_assoc]
    rw [hden_c, TauCeti.conjWirtingerDeriv_add hd1 (hd2.add (differentiableAt_const _)),
      TauCeti.conjWirtingerDeriv_add hd2 (differentiableAt_const _),
      DifferentiableAt.conjWirtingerDeriv_eq_zero (differentiableAt_const _)]
    simp only [add_apply, add_zero]
    rw [TauCeti.conjWirtingerDeriv_fun_sum
        (g := fun i X ↦ (Complex.normSq (∑ n : Fin Nd, v n * X n (Sum.inr i)) : ℂ))
        (fun i _ ↦ Complex.ofRealCLM.differentiableAt.comp Wm
          (differentiable_normSq_colDot v (Sum.inr i) Wm)),
      TauCeti.conjWirtingerDeriv_fun_sum
        (g := fun j X ↦ (Complex.normSq (∑ n : Fin Nd, v n * X n (Sum.inl j)) : ℂ))
        (fun j _ ↦ Complex.ofRealCLM.differentiableAt.comp Wm
          (differentiable_normSq_colDot v (Sum.inl j) Wm))]
    simp only [sum_apply, conjWirtingerDeriv_normSq_colDot]
  rw [hnum_cw, hden_cw]
  have hsplit_c :
      (∑ n : Fin Nd, ∑ c : Fin Nd ⊕ Fin K,
        star (gradWmUserSINR v (wuBlock (Matrix.of Wm))
          (wrBlock (Matrix.of Wm)) σSq k n c) * ΔW n c) =
      (∑ n : Fin Nd, ∑ j : Fin Nd,
        star (gradWmUserSINR v (wuBlock (Matrix.of Wm))
          (wrBlock (Matrix.of Wm)) σSq k n (Sum.inl j)) * ΔW n (Sum.inl j)) +
      (∑ n : Fin Nd, ∑ i : Fin K,
        star (gradWmUserSINR v (wuBlock (Matrix.of Wm))
          (wrBlock (Matrix.of Wm)) σSq k n (Sum.inr i)) * ΔW n (Sum.inr i)) := by
    simp only [Fintype.sum_sum_type, Finset.sum_add_distrib]
  rw [hsplit_c]
  have hinr_split :
      (∑ n : Fin Nd, ∑ i : Fin K,
        star (gradWmUserSINR v (wuBlock (Matrix.of Wm))
          (wrBlock (Matrix.of Wm)) σSq k n (Sum.inr i)) * ΔW n (Sum.inr i)) =
      (∑ n : Fin Nd, star (gradWuDesiredTerm v (wuBlock (Matrix.of Wm))
        (wrBlock (Matrix.of Wm)) σSq k n) * ΔW n (Sum.inr k)) +
      (∑ i ∈ Finset.univ.erase k, ∑ n : Fin Nd, star (gradWuInterfTerm v
        (wuBlock (Matrix.of Wm)) (wrBlock (Matrix.of Wm)) σSq k i n) * ΔW n (Sum.inr i)) := by
    have h1 : ∀ n : Fin Nd,
        (∑ i : Fin K, star (gradWmUserSINR v (wuBlock (Matrix.of Wm))
          (wrBlock (Matrix.of Wm)) σSq k n (Sum.inr i)) * ΔW n (Sum.inr i)) =
        star (gradWuDesiredTerm v (wuBlock (Matrix.of Wm))
          (wrBlock (Matrix.of Wm)) σSq k n) * ΔW n (Sum.inr k) +
        ∑ i ∈ Finset.univ.erase k, star (gradWuInterfTerm v
          (wuBlock (Matrix.of Wm)) (wrBlock (Matrix.of Wm)) σSq k i n) * ΔW n (Sum.inr i) := by
      intro n; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      simp only [gradWmUserSINR, ↓reduceIte]; congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ k := Finset.ne_of_mem_erase hi; simp [hne]
    simp_rw [h1, Finset.sum_add_distrib]; congr 1; exact Finset.sum_comm
  rw [hinr_split]
  have hden_real : (den Wm : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_ne
  have hcalc :
      (((den Wm : ℂ) * (∑ n : Fin Nd, star (ΔW n (Sum.inr k)) *
          (star (v n) * (∑ r : Fin Nd, v r * Wm r (Sum.inr k)))) -
        (num Wm : ℂ) * ((∑ i ∈ Finset.univ.erase k, ∑ n : Fin Nd, star (ΔW n (Sum.inr i)) *
            (star (v n) * (∑ r : Fin Nd, v r * Wm r (Sum.inr i)))) +
          (∑ j : Fin Nd, ∑ n : Fin Nd, star (ΔW n (Sum.inl j)) *
            (star (v n) * (∑ r : Fin Nd, v r * Wm r (Sum.inl j)))))) /
        (den Wm : ℂ) ^ 2) =
      (∑ n : Fin Nd, star (ΔW n (Sum.inr k)) *
        (((1 / den Wm : ℝ) : ℂ) * star (v n) * (∑ r : Fin Nd, v r * Wm r (Sum.inr k)))) +
      ((∑ i ∈ Finset.univ.erase k, ∑ n : Fin Nd, star (ΔW n (Sum.inr i)) *
        (-((num Wm / den Wm ^ 2 : ℝ) : ℂ) * star (v n) *
          (∑ r : Fin Nd, v r * Wm r (Sum.inr i)))) +
      (∑ j : Fin Nd, ∑ n : Fin Nd, star (ΔW n (Sum.inl j)) *
        (-((num Wm / den Wm ^ 2 : ℝ) : ℂ) * star (v n) *
          (∑ r : Fin Nd, v r * Wm r (Sum.inl j))))) := by
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow]
    rw [sub_div, mul_add, add_div, sub_eq_add_neg, neg_add]
    congr 1
    · rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun n _ ↦ ?_; field_simp [hden_real]
    · congr 1
      · rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_; field_simp [hden_real]
      · rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_; field_simp [hden_real]
  rw [hcalc, Complex.add_re, Complex.add_re, Complex.add_re, Complex.add_re,
    Complex.re_sum, Complex.re_sum, Complex.re_sum, mul_add, mul_add]
  simp only [Complex.re_sum]
  rw [add_comm (∑ n : Fin Nd, ∑ j : Fin Nd, _), ← add_assoc (2 * ∑ n : Fin Nd, _)]
  congr 1
  · congr 1
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [two_re_star_mul_eq]; congr 3
      simp only [gradWuDesiredTerm_apply, hden_eq, wuBlock_apply, Matrix.of_apply]; push_cast; ring
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [two_re_star_mul_eq]; congr 3
      simp only [gradWuInterfTerm_apply, num, hden_eq, wuBlock_apply, Matrix.of_apply]
      push_cast; ring
  · rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [two_re_star_mul_eq]; congr 3
    simp only [gradWmUserSINR, num, hden_eq, wuBlock_apply, wrBlock_apply, Matrix.of_apply]
    push_cast; ring

private noncomputable def embedWuColCLM {Nd K : ℕ} (k : Fin K) :
    (Fin Nd → ℂ) →L[ℝ] (Fin Nd → (Fin Nd ⊕ Fin K) → ℂ) where
  toFun Δw n c := jointPrecodingMatrix (0 : Matrix (Fin Nd) (Fin Nd) ℂ)
    (Matrix.of fun n i ↦ if i = k then Δw n else 0) n c
  map_add' x y := by
    ext n c; cases c with
    | inl j => simp
    | inr i => by_cases h : i = k <;> simp [h]
  map_smul' r x := by
    ext n c; cases c with
    | inl j => simp
    | inr i => by_cases h : i = k <;> simp [h]
  cont := by
    rw [continuous_pi_iff]; intro n; rw [continuous_pi_iff]; intro c; cases c with
    | inl j => simpa using continuous_const
    | inr i =>
      by_cases h : i = k
      · subst h; simpa using (continuous_apply n)
      · simpa [h] using continuous_const

@[simp]
private lemma embedWuColCLM_apply {Nd K : ℕ} (k : Fin K) (Δw : Fin Nd → ℂ)
    (n : Fin Nd) (c : Fin Nd ⊕ Fin K) :
    embedWuColCLM k Δw n c = jointPrecodingMatrix (0 : Matrix (Fin Nd) (Fin Nd) ℂ)
      (Matrix.of fun n i ↦ if i = k then Δw n else 0) n c := rfl

private noncomputable def embedWrColCLM {Nd K : ℕ} (j : Fin Nd) :
    (Fin Nd → ℂ) →L[ℝ] (Fin Nd → (Fin Nd ⊕ Fin K) → ℂ) where
  toFun Δw n c := jointPrecodingMatrix (Matrix.of fun n r ↦ if r = j then Δw n else 0)
    (0 : Matrix (Fin Nd) (Fin K) ℂ) n c
  map_add' x y := by
    ext n c; cases c with
    | inl r => by_cases h : r = j <;> simp [h]
    | inr i => simp
  map_smul' r x := by
    ext n c; cases c with
    | inl r => by_cases h : r = j <;> simp [h]
    | inr i => simp
  cont := by
    rw [continuous_pi_iff]; intro n; rw [continuous_pi_iff]; intro c; cases c with
    | inl r =>
      by_cases h : r = j
      · subst h; simpa using (continuous_apply n)
      · simpa [h] using continuous_const
    | inr i => simpa using continuous_const

@[simp]
private lemma embedWrColCLM_apply {Nd K : ℕ} (j : Fin Nd) (Δw : Fin Nd → ℂ)
    (n : Fin Nd) (c : Fin Nd ⊕ Fin K) :
    embedWrColCLM j Δw n c = jointPrecodingMatrix (Matrix.of fun n r ↦ if r = j then Δw n else 0)
      (0 : Matrix (Fin Nd) (Fin K) ℂ) n c := rfl

private lemma hasFDerivAt_embedWuCol {Nd K : ℕ}
    (Wu : Matrix (Fin Nd) (Fin K) ℂ) (Wr : Matrix (Fin Nd) (Fin Nd) ℂ) (k : Fin K) :
    HasFDerivAt (fun w : Fin Nd → ℂ ↦ fun n c ↦
      jointPrecodingMatrix Wr (Matrix.of fun n i ↦ if i = k then w n else Wu n i) n c)
      (embedWuColCLM k) (fun n ↦ Wu n k) := by
  let base : Fin Nd → (Fin Nd ⊕ Fin K) → ℂ := fun n c ↦ jointPrecodingMatrix Wr Wu n c
  have hshift : (fun w : Fin Nd → ℂ ↦ fun n c ↦
      jointPrecodingMatrix Wr (Matrix.of fun n i ↦ if i = k then w n else Wu n i) n c) =
      (fun _ ↦ base) + ⇑(embedWuColCLM k) ∘ (fun w ↦ w - fun n ↦ Wu n k) := by
    ext w n c; cases c with
    | inl j => simp [base]
    | inr i => by_cases h : i = k <;> simp [base, h]
  rw [hshift]
  have h1 : HasFDerivAt (fun w : Fin Nd → ℂ ↦ w - fun n ↦ Wu n k)
      (ContinuousLinearMap.id ℝ (Fin Nd → ℂ)) (fun n ↦ Wu n k) := (hasFDerivAt_id _).sub_const _
  simpa only [zero_add, ContinuousLinearMap.comp_id] using
    (hasFDerivAt_const base (fun n ↦ Wu n k)).add ((embedWuColCLM k).hasFDerivAt.comp _ h1)

private lemma hasFDerivAt_embedWrCol {Nd K : ℕ}
    (Wu : Matrix (Fin Nd) (Fin K) ℂ) (Wr : Matrix (Fin Nd) (Fin Nd) ℂ) (j : Fin Nd) :
    HasFDerivAt (fun w : Fin Nd → ℂ ↦ fun n c ↦
      jointPrecodingMatrix (Matrix.of fun n r ↦ if r = j then w n else Wr n r) Wu n c)
      (embedWrColCLM j) (fun n ↦ Wr n j) := by
  let base : Fin Nd → (Fin Nd ⊕ Fin K) → ℂ := fun n c ↦ jointPrecodingMatrix Wr Wu n c
  have hshift : (fun w : Fin Nd → ℂ ↦ fun n c ↦
      jointPrecodingMatrix (Matrix.of fun n r ↦ if r = j then w n else Wr n r) Wu n c) =
      (fun _ ↦ base) + ⇑(embedWrColCLM j) ∘ (fun w ↦ w - fun n ↦ Wr n j) := by
    ext w n c; cases c with
    | inl r => by_cases h : r = j <;> simp [base, h]
    | inr i => simp [base]
  rw [hshift]
  have h1 : HasFDerivAt (fun w : Fin Nd → ℂ ↦ w - fun n ↦ Wr n j)
      (ContinuousLinearMap.id ℝ (Fin Nd → ℂ)) (fun n ↦ Wr n j) := (hasFDerivAt_id _).sub_const _
  simpa only [zero_add, ContinuousLinearMap.comp_id] using
    (hasFDerivAt_const base (fun n ↦ Wr n j)).add ((embedWrColCLM j).hasFDerivAt.comp _ h1)

private lemma userSINR_wuCol_spec {Nd K : ℕ} (v : Fin Nd → ℂ)
    (Wu : Matrix (Fin Nd) (Fin K) ℂ) (Wr : Matrix (Fin Nd) (Fin Nd) ℂ)
    {σSq : ℝ} (hσ : 0 < σSq) (j k : Fin K) :
    DifferentiableAt ℝ
      (fun w : Fin Nd → ℂ ↦ userSINR v (fun n i ↦ if i = k then w n else Wu n i) Wr σSq j)
      (fun n ↦ Wu n k) ∧
    ∀ Δw : Fin Nd → ℂ, fderiv ℝ
      (fun w : Fin Nd → ℂ ↦ userSINR v (fun n i ↦ if i = k then w n else Wu n i) Wr σSq j)
      (fun n ↦ Wu n k) Δw = Complex.re (∑ n : Fin Nd,
        star (if j = k then gradWuDesiredTerm v Wu Wr σSq k n
          else gradWuInterfTerm v Wu Wr σSq j k n) * Δw n) := by
  let Wm0 : Fin Nd → (Fin Nd ⊕ Fin K) → ℂ := fun n c ↦ jointPrecodingMatrix Wr Wu n c
  have hWm0 : Matrix.of Wm0 = jointPrecodingMatrix Wr Wu := rfl
  have hemb := hasFDerivAt_embedWuCol Wu Wr k
  have hemb_val : (fun w : Fin Nd → ℂ ↦ fun n c ↦
      jointPrecodingMatrix Wr (Matrix.of fun n i ↦ if i = k then w n else Wu n i) n c)
      (fun n ↦ Wu n k) = Wm0 := by
    ext n c; cases c with
    | inl r => simp [Wm0]
    | inr i => by_cases h : i = k <;> simp [Wm0, h]
  have houter := hasFDerivAt_userSINR_Wm v Wm0 hσ j
  have houter1 : HasFDerivAt
      (fun X : Fin Nd → (Fin Nd ⊕ Fin K) → ℂ ↦
        userSINR v (wuBlock (Matrix.of X)) (wrBlock (Matrix.of X)) σSq j)
      (fderiv ℝ (fun X : Fin Nd → (Fin Nd ⊕ Fin K) → ℂ ↦
        userSINR v (wuBlock (Matrix.of X)) (wrBlock (Matrix.of X)) σSq j) Wm0)
      ((fun w : Fin Nd → ℂ ↦ fun n c ↦
        jointPrecodingMatrix Wr (Matrix.of fun n i ↦ if i = k then w n else Wu n i) n c)
        (fun n ↦ Wu n k)) := by rw [hemb_val]; exact houter.1.hasFDerivAt
  have hcomp : HasFDerivAt
      (fun w : Fin Nd → ℂ ↦ userSINR v (fun n i ↦ if i = k then w n else Wu n i) Wr σSq j)
      ((fderiv ℝ (fun X : Fin Nd → (Fin Nd ⊕ Fin K) → ℂ ↦
        userSINR v (wuBlock (Matrix.of X)) (wrBlock (Matrix.of X)) σSq j) Wm0).comp
        (embedWuColCLM k)) (fun n ↦ Wu n k) := by
    convert houter1.comp (fun n ↦ Wu n k) hemb using 3
    simp only [Function.comp_def]
    congr 1
    · ext n i; simp
    · ext n r; simp
  refine ⟨hcomp.differentiableAt, fun Δw ↦ ?_⟩
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, houter.2]
  congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Fintype.sum_sum_type]
  simp only [embedWuColCLM_apply, jointPrecodingMatrix_inl, Matrix.zero_apply, mul_zero,
    Finset.sum_const_zero, zero_add, jointPrecodingMatrix_inr, Matrix.of_apply]
  rw [Finset.sum_eq_single k]
  · by_cases hjk : j = k
    · subst hjk; simp [gradWmUserSINR, hWm0]
    · have hkj : k ≠ j := Ne.symm hjk; simp [gradWmUserSINR, hWm0, hjk, hkj]
  · intro i _ hik; simp [hik]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

private lemma userSINR_wrCol_spec {Nd K : ℕ} (v : Fin Nd → ℂ)
    (Wu : Matrix (Fin Nd) (Fin K) ℂ) (Wr : Matrix (Fin Nd) (Fin Nd) ℂ)
    {σSq : ℝ} (hσ : 0 < σSq) (k : Fin K) (j : Fin Nd) :
    DifferentiableAt ℝ
      (fun w : Fin Nd → ℂ ↦ userSINR v Wu (fun n r ↦ if r = j then w n else Wr n r) σSq k)
      (fun n ↦ Wr n j) ∧
    ∀ Δw : Fin Nd → ℂ, fderiv ℝ
      (fun w : Fin Nd → ℂ ↦ userSINR v Wu (fun n r ↦ if r = j then w n else Wr n r) σSq k)
      (fun n ↦ Wr n j) Δw = Complex.re (∑ n : Fin Nd,
        star (-2 * ((Complex.normSq (∑ r : Fin Nd, v r * Wu r k) /
          userSINRDenom v Wu Wr σSq k ^ 2 : ℝ) : ℂ) *
          star (v n) * (∑ r : Fin Nd, v r * Wr r j)) * Δw n) := by
  let Wm0 : Fin Nd → (Fin Nd ⊕ Fin K) → ℂ := fun n c ↦ jointPrecodingMatrix Wr Wu n c
  have hWm0 : Matrix.of Wm0 = jointPrecodingMatrix Wr Wu := rfl
  have hemb := hasFDerivAt_embedWrCol Wu Wr j
  have hemb_val : (fun w : Fin Nd → ℂ ↦ fun n c ↦
      jointPrecodingMatrix (Matrix.of fun n r ↦ if r = j then w n else Wr n r) Wu n c)
      (fun n ↦ Wr n j) = Wm0 := by
    ext n c; cases c with
    | inl r => by_cases h : r = j <;> simp [Wm0, h]
    | inr i => simp [Wm0]
  have houter := hasFDerivAt_userSINR_Wm v Wm0 hσ k
  have houter1 : HasFDerivAt
      (fun X : Fin Nd → (Fin Nd ⊕ Fin K) → ℂ ↦
        userSINR v (wuBlock (Matrix.of X)) (wrBlock (Matrix.of X)) σSq k)
      (fderiv ℝ (fun X : Fin Nd → (Fin Nd ⊕ Fin K) → ℂ ↦
        userSINR v (wuBlock (Matrix.of X)) (wrBlock (Matrix.of X)) σSq k) Wm0)
      ((fun w : Fin Nd → ℂ ↦ fun n c ↦
        jointPrecodingMatrix (Matrix.of fun n r ↦ if r = j then w n else Wr n r) Wu n c)
        (fun n ↦ Wr n j)) := by rw [hemb_val]; exact houter.1.hasFDerivAt
  have hcomp : HasFDerivAt
      (fun w : Fin Nd → ℂ ↦ userSINR v Wu (fun n r ↦ if r = j then w n else Wr n r) σSq k)
      ((fderiv ℝ (fun X : Fin Nd → (Fin Nd ⊕ Fin K) → ℂ ↦
        userSINR v (wuBlock (Matrix.of X)) (wrBlock (Matrix.of X)) σSq k) Wm0).comp
        (embedWrColCLM j)) (fun n ↦ Wr n j) := by
    convert houter1.comp (fun n ↦ Wr n j) hemb using 3
    simp only [Function.comp_def]
    congr 1
    · ext n i; simp
    · ext n r; simp
  refine ⟨hcomp.differentiableAt, fun Δw ↦ ?_⟩
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, houter.2]
  congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Fintype.sum_sum_type]
  simp only [embedWrColCLM_apply, jointPrecodingMatrix_inr, Matrix.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero, jointPrecodingMatrix_inl, Matrix.of_apply]
  rw [Finset.sum_eq_single j]
  · simp [gradWmUserSINR, hWm0]
  · intro r _ hrj; simp [hrj]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

private lemma fderiv_sum_subcarrier_userSINR {Nd Ne K M : ℕ}
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ) (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (σuSq : Fin M → Fin K → ℝ) (m : Fin M)
    (Mfn : (Fin Nd → ℂ) → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ) (w₀ : Fin Nd → ℂ)
    (hdiff_m : ∀ j : Fin K, DifferentiableAt ℝ
      (fun w ↦ userSINR (effUserChannel (gu m j) (H m) (dmaWeightMatrix F (fm m) fR κ))
        (wuBlock (Mfn w)) (wrBlock (Mfn w)) (σuSq m j) j) w₀)
    (Δw : Fin Nd → ℂ) :
    fderiv ℝ (fun w : Fin Nd → ℂ ↦ ∑ m' : Fin M, ∑ j : Fin K,
      systemUserSINR gu H F fm fR κ (Function.update W m (Mfn w)) σuSq m' j) w₀ Δw =
    ∑ j : Fin K, fderiv ℝ (fun w : Fin Nd → ℂ ↦
      userSINR (effUserChannel (gu m j) (H m) (dmaWeightMatrix F (fm m) fR κ))
        (wuBlock (Mfn w)) (wrBlock (Mfn w)) (σuSq m j) j) w₀ Δw := by
  let g : Fin M → Fin K → (Fin Nd → ℂ) → ℝ := fun m' j w ↦
    systemUserSINR gu H F fm fR κ (Function.update W m (Mfn w)) σuSq m' j
  have hm_eq : ∀ j : Fin K, g m j = fun w ↦
      userSINR (effUserChannel (gu m j) (H m) (dmaWeightMatrix F (fm m) fR κ))
        (wuBlock (Mfn w)) (wrBlock (Mfn w)) (σuSq m j) j := fun j ↦ by
    ext w; simp [g, systemUserSINR_def]
  have hconst : ∀ {m' : Fin M} (hm' : m' ≠ m) (j : Fin K),
      g m' j = fun _ ↦ systemUserSINR gu H F fm fR κ W σuSq m' j := fun hm' j ↦ by
    ext w; simp [g, systemUserSINR_def, hm']
  have hdiff : ∀ (m' : Fin M) (j : Fin K), DifferentiableAt ℝ (g m' j) w₀ := fun m' j ↦ by
    by_cases hm : m' = m
    · subst hm; rw [hm_eq j]; exact hdiff_m j
    · rw [hconst hm j]; exact differentiableAt_const _
  change fderiv ℝ (fun w ↦ ∑ m' : Fin M, ∑ j : Fin K, g m' j w) w₀ Δw = _
  rw [fderiv_fun_sum fun m' _ ↦ DifferentiableAt.fun_sum fun j _ ↦ hdiff m' j]
  simp only [sum_apply]
  rw [Finset.sum_eq_single m]
  · rw [fderiv_fun_sum fun j _ ↦ hdiff m j]; simp only [sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hm_eq j]
  · intro m' _ hm'; rw [fderiv_fun_sum fun j _ ↦ hdiff m' j]; simp only [sum_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [hconst hm' j]; simp
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-! ### Main Gradient Theorems (Theorem 3, Appendix C) -/

/-- Directional Fréchet derivative of user $k$'s desired SINR $\gamma_{m,k}^{\mathsf u}$ with
respect to its own communication beamformer $\mathbf{w}_{m,k}^{\mathsf u}$ (`Theorem 3`,
`eq23`, `appC1`). -/
theorem gradWu_desiredSINR_eq {Nd K : ℕ} (v : Fin Nd → ℂ)
    (Wu : Matrix (Fin Nd) (Fin K) ℂ) (Wr : Matrix (Fin Nd) (Fin Nd) ℂ)
    {σSq : ℝ} (hσ : 0 < σSq) (k : Fin K) (Δw : Fin Nd → ℂ) :
    fderiv ℝ (fun w : Fin Nd → ℂ ↦ userSINR v (fun n i ↦ if i = k then w n else Wu n i) Wr σSq k)
      (fun n ↦ Wu n k) Δw =
    Complex.re (∑ n : Fin Nd, star (gradWuDesiredTerm v Wu Wr σSq k n) * Δw n) := by
  simpa using (userSINR_wuCol_spec v Wu Wr hσ k k).2 Δw

/-- Directional Fréchet derivative of user $j$'s SINR $\gamma_{m,j}^{\mathsf u}$ ($j \neq k$)
with respect to user $k$'s communication beamformer $\mathbf{w}_{m,k}^{\mathsf u}$ (`Theorem 3`,
`eq23`, `appC2`). -/
theorem gradWu_interfSINR_eq {Nd K : ℕ} (v : Fin Nd → ℂ)
    (Wu : Matrix (Fin Nd) (Fin K) ℂ) (Wr : Matrix (Fin Nd) (Fin Nd) ℂ)
    {σSq : ℝ} (hσ : 0 < σSq) {j k : Fin K} (hjk : j ≠ k) (Δw : Fin Nd → ℂ) :
    fderiv ℝ (fun w : Fin Nd → ℂ ↦ userSINR v (fun n i ↦ if i = k then w n else Wu n i) Wr σSq j)
      (fun n ↦ Wu n k) Δw =
    Complex.re (∑ n : Fin Nd, star (gradWuInterfTerm v Wu Wr σSq j k n) * Δw n) := by
  simpa [hjk] using (userSINR_wuCol_spec v Wu Wr hσ j k).2 Δw

/-- Directional Fréchet derivative of the aggregate communication user SINR
$\gamma^{\mathsf u,\mathsf{tot}}$ with respect to $\mathbf{w}_{m,k}^{\mathsf u}$
(`Theorem 3`, `eq23`). -/
theorem gradWu_userSINRTot_eq {Nd Ne K M : ℕ}
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ) (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    {σuSq : Fin M → Fin K → ℝ} (m : Fin M) (k : Fin K)
    (hσ : ∀ j, 0 < σuSq m j) (Δw : Fin Nd → ℂ) :
    fderiv ℝ (fun w : Fin Nd → ℂ ↦ ∑ m' : Fin M, ∑ j : Fin K, systemUserSINR gu H F fm fR κ
      (Function.update W m (jointPrecodingMatrix (wrBlock (W m))
        (fun n i ↦ if i = k then w n else wuBlock (W m) n i))) σuSq m' j)
      (fun n ↦ wuBlock (W m) n k) Δw =
    Complex.re (∑ n : Fin Nd, star (gradWuUserSINRTot gu H F fm fR κ W σuSq m k n) * Δw n) := by
  have hof : ∀ f : Fin Nd → Fin K → ℂ, Matrix.of f = f := fun _ ↦ rfl
  change fderiv ℝ (fun w : Fin Nd → ℂ ↦ ∑ m' : Fin M, ∑ j : Fin K, systemUserSINR gu H F fm fR κ
    (Function.update W m (jointPrecodingMatrix (wrBlock (W m))
      (Matrix.of fun n i ↦ if i = k then w n else wuBlock (W m) n i))) σuSq m' j)
    (fun n ↦ wuBlock (W m) n k) Δw = _
  rw [fderiv_sum_subcarrier_userSINR gu H F fm fR κ W σuSq m
    (fun w ↦ jointPrecodingMatrix (wrBlock (W m))
      (Matrix.of fun n i ↦ if i = k then w n else wuBlock (W m) n i))
    (fun n ↦ wuBlock (W m) n k)
    (fun j ↦ by
      simp only [wuBlock_jointPrecodingMatrix, wrBlock_jointPrecodingMatrix]; simp only [hof]
      exact (userSINR_wuCol_spec _ (wuBlock (W m)) (wrBlock (W m)) (hσ j) j k).1) Δw]
  simp only [wuBlock_jointPrecodingMatrix, wrBlock_jointPrecodingMatrix]; simp only [hof]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
    gradWu_desiredSINR_eq _ _ _ (hσ k) k Δw]
  have hterm : ∀ j ∈ Finset.univ.erase k,
      fderiv ℝ (fun w : Fin Nd → ℂ ↦
        userSINR (effUserChannel (gu m j) (H m) (dmaWeightMatrix F (fm m) fR κ))
          (fun n i ↦ if i = k then w n else wuBlock (W m) n i) (wrBlock (W m)) (σuSq m j) j)
        (fun n ↦ wuBlock (W m) n k) Δw =
      Complex.re (∑ n : Fin Nd,
        star (gradWuInterfTerm (effUserChannel (gu m j) (H m) (dmaWeightMatrix F (fm m) fR κ))
          (wuBlock (W m)) (wrBlock (W m)) (σuSq m j) j k n) * Δw n) :=
    fun j hj ↦ gradWu_interfSINR_eq _ _ _ (hσ j) (Finset.ne_of_mem_erase hj) Δw
  rw [Finset.sum_congr rfl hterm, ← Complex.re_sum, Finset.sum_comm, ← Complex.add_re,
    ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [gradWuUserSINRTot_apply, star_add, add_mul, star_sum, Finset.sum_mul]

/-- Directional Fréchet derivative of the aggregate communication user SINR
$\gamma^{\mathsf u,\mathsf{tot}}$ with respect to $\mathbf{w}_{m,j}^{\mathsf r}$
(`Theorem 3`, `eq24`). -/
theorem gradWr_userSINRTot_eq {Nd Ne K M : ℕ}
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ) (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    {σuSq : Fin M → Fin K → ℝ} (m : Fin M) (j : Fin Nd)
    (hσ : ∀ k, 0 < σuSq m k) (Δw : Fin Nd → ℂ) :
    fderiv ℝ (fun w : Fin Nd → ℂ ↦ ∑ m' : Fin M, ∑ k : Fin K, systemUserSINR gu H F fm fR κ
      (Function.update W m (jointPrecodingMatrix
        (fun n r ↦ if r = j then w n else wrBlock (W m) n r) (wuBlock (W m)))) σuSq m' k)
      (fun n ↦ wrBlock (W m) n j) Δw =
    Complex.re (∑ n : Fin Nd, star (gradWrUserSINRTot gu H F fm fR κ W σuSq m j n) * Δw n) := by
  have hof : ∀ f : Fin Nd → Fin Nd → ℂ, Matrix.of f = f := fun _ ↦ rfl
  change fderiv ℝ (fun w : Fin Nd → ℂ ↦ ∑ m' : Fin M, ∑ k : Fin K, systemUserSINR gu H F fm fR κ
    (Function.update W m (jointPrecodingMatrix
      (Matrix.of fun n r ↦ if r = j then w n else wrBlock (W m) n r) (wuBlock (W m)))) σuSq m' k)
    (fun n ↦ wrBlock (W m) n j) Δw = _
  rw [fderiv_sum_subcarrier_userSINR gu H F fm fR κ W σuSq m
    (fun w ↦ jointPrecodingMatrix
      (Matrix.of fun n r ↦ if r = j then w n else wrBlock (W m) n r) (wuBlock (W m)))
    (fun n ↦ wrBlock (W m) n j)
    (fun k ↦ by
      simp only [wuBlock_jointPrecodingMatrix, wrBlock_jointPrecodingMatrix]; simp only [hof]
      exact (userSINR_wrCol_spec _ (wuBlock (W m)) (wrBlock (W m)) (hσ k) k j).1) Δw]
  simp only [wuBlock_jointPrecodingMatrix, wrBlock_jointPrecodingMatrix]; simp only [hof]
  have hterm : ∀ k : Fin K,
      fderiv ℝ (fun w : Fin Nd → ℂ ↦
        userSINR (effUserChannel (gu m k) (H m) (dmaWeightMatrix F (fm m) fR κ))
          (wuBlock (W m)) (fun n r ↦ if r = j then w n else wrBlock (W m) n r) (σuSq m k) k)
        (fun n ↦ wrBlock (W m) n j) Δw =
      Complex.re (∑ n : Fin Nd,
        star (-2 * ((Complex.normSq
            (∑ r : Fin Nd, effUserChannel (gu m k) (H m) (dmaWeightMatrix F (fm m) fR κ) r *
              wuBlock (W m) r k) /
          userSINRDenom (effUserChannel (gu m k) (H m) (dmaWeightMatrix F (fm m) fR κ))
            (wuBlock (W m)) (wrBlock (W m)) (σuSq m k) k ^ 2 : ℝ) : ℂ) *
          star (effUserChannel (gu m k) (H m) (dmaWeightMatrix F (fm m) fR κ) n) *
          (∑ r : Fin Nd, effUserChannel (gu m k) (H m) (dmaWeightMatrix F (fm m) fR κ) r *
            wrBlock (W m) r j)) * Δw n) :=
    fun k ↦ (userSINR_wrCol_spec _ (wuBlock (W m)) (wrBlock (W m)) (hσ k) k j).2 Δw
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Complex.re_sum, Finset.sum_comm]
  congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [gradWrUserSINRTot_apply, star_mul', star_neg, star_ofNat, star_sum, ← Finset.sum_mul]
  conv_rhs => rw [Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring

/-- Full matrix Fréchet derivative of user $k$'s SINR $\gamma_{m,k}^{\mathsf u}$ with respect to
the joint precoding matrix $\mathbf{W}_m$ (`Theorem 3`, `eq26`). -/
theorem gradW_userSINR_eq {Nd Ne K M : ℕ}
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ) (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (σuSq : Fin M → Fin K → ℝ) (m : Fin M) (k : Fin K)
    (hσ : 0 < σuSq m k) (ΔW : Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ) :
    fderiv ℝ (fun Wm : Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ ↦
      systemUserSINR gu H F fm fR κ (Function.update W m Wm) σuSq m k) (W m) ΔW =
    Complex.re (∑ n : Fin Nd, ∑ c : Fin Nd ⊕ Fin K,
      star (gradWUserSINR gu H F fm fR κ W σuSq m k n c) * ΔW n c) := by
  rw [fderiv_matrix_eq_pi]
  let Wm0 : Fin Nd → (Fin Nd ⊕ Fin K) → ℂ := W m
  let ΔW0 : Fin Nd → (Fin Nd ⊕ Fin K) → ℂ := ΔW
  have hfun : (fun Y : Fin Nd → (Fin Nd ⊕ Fin K) → ℂ ↦
      systemUserSINR gu H F fm fR κ (Function.update W m (Matrix.of Y)) σuSq m k) =
      fun Y ↦ userSINR (effUserChannel (gu m k) (H m) (dmaWeightMatrix F (fm m) fR κ))
        (wuBlock (Matrix.of Y)) (wrBlock (Matrix.of Y)) (σuSq m k) k := by
    ext Y; simp [systemUserSINR_def]
  rw [hfun, (hasFDerivAt_userSINR_Wm _ Wm0 hσ k).2 ΔW0]; rfl

/-- Full matrix Fréchet derivative of the aggregate radar target SNR
$\gamma^{\mathsf r,\mathsf{tot}}$ with respect to the joint precoding matrix $\mathbf{W}_m$
(`Theorem 3`, `eq25`, `Appendix C`). -/
theorem gradW_radarSNRTot_eq {Nd Ne K M : ℕ} (σrSq : Fin M → ℝ)
    (Gr H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ) (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (m : Fin M) (ΔW : Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ) :
    fderiv ℝ (fun Wm : Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ ↦
      ∑ m' : Fin M, systemRadarSNR σrSq Gr H F fm fR κ (Function.update W m Wm) m') (W m) ΔW =
    Complex.re (∑ n : Fin Nd, ∑ c : Fin Nd ⊕ Fin K,
      star (gradWRadarSNRTot σrSq Gr H F fm fR κ W m n c) * ΔW n c) := by
  rw [fderiv_matrix_eq_pi]
  let Wm0 : Fin Nd → (Fin Nd ⊕ Fin K) → ℂ := W m
  let ΔW0 : Fin Nd → (Fin Nd ⊕ Fin K) → ℂ := ΔW
  let Q := dmaWeightMatrix F (fm m) fR κ
  let Mmat : Matrix (Fin Nd × Fin Ne) (Fin Nd) ℂ := Gr m * H m * Q
  let scale : ℝ := 1 / (((Nd * Ne : ℕ) : ℝ) * σrSq m)
  let g : Fin M → (Fin Nd → (Fin Nd ⊕ Fin K) → ℂ) → ℝ := fun m' Y ↦
    systemRadarSNR σrSq Gr H F fm fR κ (Function.update W m (Matrix.of Y)) m'
  have hrad_m : g m = fun Y ↦ scale * ∑ p : Fin Nd × Fin Ne, ∑ c : Fin Nd ⊕ Fin K,
      Complex.normSq (∑ n : Fin Nd, Mmat p n * Y n c) := by
    ext Y; simp only [g, systemRadarSNR_def, Function.update_self, radarSNR_def,
      trace_radarCov_eq_frobNormSq, Complex.ofReal_re, frobNormSq_def, Matrix.mul_apply,
      Matrix.of_apply, Q, Mmat, scale]
  have hconst : ∀ {m' : Fin M} (hm' : m' ≠ m),
      g m' = fun _ ↦ systemRadarSNR σrSq Gr H F fm fR κ W m' := fun hm' ↦ by
    ext Y; simp [g, systemRadarSNR_def, hm']
  have hdiff_rad : DifferentiableAt ℝ (fun Y : Fin Nd → (Fin Nd ⊕ Fin K) → ℂ ↦
      scale * ∑ p : Fin Nd × Fin Ne, ∑ c : Fin Nd ⊕ Fin K,
        Complex.normSq (∑ n : Fin Nd, Mmat p n * Y n c)) Wm0 :=
    (DifferentiableAt.fun_sum fun p _ ↦ DifferentiableAt.fun_sum fun c _ ↦
      differentiable_normSq_colDot (fun n ↦ Mmat p n) c Wm0).const_mul scale
  have hdiff : ∀ m' : Fin M, DifferentiableAt ℝ (g m') Wm0 := fun m' ↦ by
    by_cases hm : m' = m
    · subst hm; rw [hrad_m]; exact hdiff_rad
    · rw [hconst hm]; exact differentiableAt_const _
  change fderiv ℝ (fun Y ↦ ∑ m' : Fin M, g m' Y) Wm0 ΔW0 = _
  rw [fderiv_fun_sum fun m' _ ↦ hdiff m']; simp only [sum_apply]
  rw [Finset.sum_eq_single m]
  · rw [hrad_m, fderiv_re_eq_two_re_conjWirtingerDeriv hdiff_rad ΔW0]
    have hfun_c : (fun Y : Fin Nd → (Fin Nd ⊕ Fin K) → ℂ ↦
        ((scale * ∑ p : Fin Nd × Fin Ne, ∑ c : Fin Nd ⊕ Fin K,
          Complex.normSq (∑ n : Fin Nd, Mmat p n * Y n c) : ℝ) : ℂ)) =
        (scale : ℂ) • fun Y : Fin Nd → (Fin Nd ⊕ Fin K) → ℂ ↦
          ∑ p : Fin Nd × Fin Ne, ∑ c : Fin Nd ⊕ Fin K,
            (Complex.normSq (∑ n : Fin Nd, Mmat p n * Y n c) : ℂ) := by
      ext Y; simp [Pi.smul_apply, smul_eq_mul]
    have hsum_outer :
        TauCeti.conjWirtingerDeriv (fun Y : Fin Nd → (Fin Nd ⊕ Fin K) → ℂ ↦
          ∑ p : Fin Nd × Fin Ne, ∑ c : Fin Nd ⊕ Fin K,
            (Complex.normSq (∑ n : Fin Nd, Mmat p n * Y n c) : ℂ)) Wm0 =
        ∑ p : Fin Nd × Fin Ne,
          TauCeti.conjWirtingerDeriv (fun Y : Fin Nd → (Fin Nd ⊕ Fin K) → ℂ ↦
            ∑ c : Fin Nd ⊕ Fin K,
              (Complex.normSq (∑ n : Fin Nd, Mmat p n * Y n c) : ℂ)) Wm0 :=
      TauCeti.conjWirtingerDeriv_fun_sum fun p _ ↦
        DifferentiableAt.fun_sum fun c _ ↦ Complex.ofRealCLM.differentiableAt.comp Wm0
          (differentiable_normSq_colDot (fun n ↦ Mmat p n) c Wm0)
    rw [hfun_c, TauCeti.conjWirtingerDeriv_const_smul, smul_apply, hsum_outer]
    simp only [sum_apply, smul_eq_mul]
    have hsum_p :
        (∑ p : Fin Nd × Fin Ne, TauCeti.conjWirtingerDeriv
          (fun Y : Fin Nd → (Fin Nd ⊕ Fin K) → ℂ ↦ ∑ c : Fin Nd ⊕ Fin K,
            (Complex.normSq (∑ n : Fin Nd, Mmat p n * Y n c) : ℂ)) Wm0 ΔW0) =
        ∑ p : Fin Nd × Fin Ne, ∑ c : Fin Nd ⊕ Fin K, ∑ n : Fin Nd,
          star (ΔW0 n c) * (star (Mmat p n) * (∑ r : Fin Nd, Mmat p r * Wm0 r c)) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hinner :
          TauCeti.conjWirtingerDeriv (fun Y : Fin Nd → (Fin Nd ⊕ Fin K) → ℂ ↦
            ∑ c : Fin Nd ⊕ Fin K, (Complex.normSq (∑ n : Fin Nd, Mmat p n * Y n c) : ℂ)) Wm0 =
          ∑ c : Fin Nd ⊕ Fin K, TauCeti.conjWirtingerDeriv (fun Y : Fin Nd → (Fin Nd ⊕ Fin K) → ℂ ↦
            (Complex.normSq (∑ n : Fin Nd, Mmat p n * Y n c) : ℂ)) Wm0 :=
        TauCeti.conjWirtingerDeriv_fun_sum fun c _ ↦ Complex.ofRealCLM.differentiableAt.comp Wm0
          (differentiable_normSq_colDot (fun n ↦ Mmat p n) c Wm0)
      rw [hinner, sum_apply]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      exact conjWirtingerDeriv_normSq_colDot (fun n ↦ Mmat p n) c Wm0 ΔW0
    rw [hsum_p, Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
    simp only [Finset.mul_sum, Complex.re_sum]
    rw [Finset.sum_comm]; conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    have hre2 :
        (∑ p : Fin Nd × Fin Ne, ∑ r : Fin Nd,
          2 * ((scale : ℂ) * (star (ΔW0 n c) * (star (Mmat p n) * (Mmat p r * Wm0 r c)))).re) =
        (star (2 * ((scale : ℂ) * ∑ p : Fin Nd × Fin Ne,
          star (Mmat p n) * (∑ r : Fin Nd, Mmat p r * Wm0 r c))) * ΔW0 n c).re := by
      rw [← two_re_star_mul_eq, Finset.mul_sum]
      simp only [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_; congr 2; ring
    rw [hre2]; congr 2
    have hmat : (dmaWeightMatrix F (fm m) fR κ)ᴴ * radarMatE (Gr m) (H m) *
        dmaWeightMatrix F (fm m) fR κ * W m = Mmatᴴ * (Mmat * W m) := by
      dsimp only [Mmat, Q]; simp only [radarMatE_def, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [gradWRadarSNRTot_apply, hmat]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, scale, Wm0,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_; ring
  · intro m' _ hm'; rw [hconst hm']; simp
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Full matrix Fréchet derivative of the logarithmic QoS barrier $\Lambda$ with respect to the
joint precoding matrix $\mathbf{W}_m$ (`Theorem 3`, `eq26`). -/
theorem gradW_barrier_eq {Nd Ne K M : ℕ}
    (gu : Fin M → Fin K → Fin Nd × Fin Ne → ℂ)
    (H : Fin M → Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : Fin M → ℝ) (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Fin M → Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ)
    (σuSq : Fin M → Fin K → ℝ) (Γmin : Fin K → ℝ)
    (m : Fin M) (hσ : ∀ k, 0 < σuSq m k)
    (hbar : IsBarrierDomain (systemUserSINR gu H F fm fR κ W σuSq) Γmin)
    (ΔW : Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ) :
    fderiv ℝ (fun Wm : Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ ↦
      qosBarrier (systemUserSINR gu H F fm fR κ (Function.update W m Wm) σuSq) Γmin) (W m) ΔW =
    Complex.re (∑ n : Fin Nd, ∑ c : Fin Nd ⊕ Fin K,
      star (gradWBarrier gu H F fm fR κ W σuSq Γmin m n c) * ΔW n c) := by
  rw [fderiv_matrix_eq_pi]
  let Wm0 : Fin Nd → (Fin Nd ⊕ Fin K) → ℂ := W m
  let ΔW0 : Fin Nd → (Fin Nd ⊕ Fin K) → ℂ := ΔW
  have hWm0 : Matrix.of Wm0 = W m := rfl
  let g : Fin M → Fin K → (Fin Nd → (Fin Nd ⊕ Fin K) → ℂ) → ℝ := fun ℓ k Y ↦
    systemUserSINR gu H F fm fR κ (Function.update W m (Matrix.of Y)) σuSq ℓ k
  have hconst : ∀ {ℓ : Fin M} (hℓ : ℓ ≠ m) (k : Fin K),
      g ℓ k = fun _ ↦ systemUserSINR gu H F fm fR κ W σuSq ℓ k := fun hℓ k ↦ by
    ext Y; simp [g, systemUserSINR_def, hℓ]
  have hdiff_sinr : ∀ (ℓ : Fin M) (k : Fin K), DifferentiableAt ℝ (g ℓ k) Wm0 := fun ℓ k ↦ by
    by_cases hℓ : ℓ = m
    · subst hℓ
      have hfun : g ℓ k = fun Y ↦
          userSINR (effUserChannel (gu ℓ k) (H ℓ) (dmaWeightMatrix F (fm ℓ) fR κ))
            (wuBlock (Matrix.of Y)) (wrBlock (Matrix.of Y)) (σuSq ℓ k) k := by
        ext Y; simp [g, systemUserSINR_def]
      rw [hfun]; exact (hasFDerivAt_userSINR_Wm _ Wm0 (hσ k) k).1
    · rw [hconst hℓ k]; exact differentiableAt_const _
  let arg : Fin K → (Fin Nd → (Fin Nd ⊕ Fin K) → ℂ) → ℝ := fun k Y ↦ (∑ ℓ : Fin M, g ℓ k Y) - Γmin k
  have hdiff_arg : ∀ k : Fin K, DifferentiableAt ℝ (arg k) Wm0 :=
    fun k ↦ (DifferentiableAt.fun_sum fun ℓ _ ↦ hdiff_sinr ℓ k).sub (differentiableAt_const _)
  have harg_ne : ∀ k : Fin K, arg k Wm0 ≠ 0 := fun k ↦ by
    simp only [arg, g, hWm0, Function.update_eq_self]; exact sub_ne_zero.mpr (hbar k).ne'
  have hlog : ∀ k : Fin K, HasFDerivAt (fun Y ↦ Real.log (arg k Y))
      ((arg k Wm0)⁻¹ • fderiv ℝ (arg k) Wm0) Wm0 := fun k ↦ by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_log (harg_ne k)).comp_hasFDerivAt Wm0 (hdiff_arg k).hasFDerivAt
  have hbar_fun : (fun Y : Fin Nd → (Fin Nd ⊕ Fin K) → ℂ ↦
      qosBarrier (systemUserSINR gu H F fm fR κ (Function.update W m (Matrix.of Y)) σuSq) Γmin) =
      fun Y ↦ ∑ k : Fin K, Real.log (arg k Y) := by ext Y; exact qosBarrier_def _ _
  change fderiv ℝ _ Wm0 ΔW0 = _
  rw [hbar_fun, fderiv_fun_sum fun k _ ↦ (hlog k).differentiableAt]; simp only [sum_apply]
  have hterm : ∀ k : Fin K, fderiv ℝ (fun Y ↦ Real.log (arg k Y)) Wm0 ΔW0 =
      Complex.re (∑ n : Fin Nd, ∑ c : Fin Nd ⊕ Fin K,
        star (((1 / ((∑ ℓ : Fin M, systemUserSINR gu H F fm fR κ W σuSq ℓ k) - Γmin k) : ℝ) : ℂ) *
          gradWUserSINR gu H F fm fR κ W σuSq m k n c) * ΔW0 n c) := by
    intro k; rw [(hlog k).fderiv, smul_apply, smul_eq_mul]
    have harg0 : arg k Wm0 = (∑ ℓ : Fin M, systemUserSINR gu H F fm fR κ W σuSq ℓ k) - Γmin k := by
      simp [arg, g, hWm0]
    have hsub : fderiv ℝ (arg k) Wm0 ΔW0 = fderiv ℝ (g m k) Wm0 ΔW0 := by
      rw [fderiv_fun_sub (DifferentiableAt.fun_sum fun ℓ _ ↦ hdiff_sinr ℓ k)
        (differentiableAt_const _), fderiv_fun_sum fun ℓ _ ↦ hdiff_sinr ℓ k]
      simp only [sum_apply, fderiv_const_apply, sub_zero]
      rw [Finset.sum_eq_single m]
      · intro ℓ _ hℓ; rw [hconst hℓ k]; simp
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    have huser_k : fderiv ℝ (g m k) Wm0 ΔW0 =
        fderiv ℝ (fun Wm : Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ ↦
          systemUserSINR gu H F fm fR κ (Function.update W m Wm) σuSq m k) (W m) ΔW := by
      rw [fderiv_matrix_eq_pi]
    rw [harg0, hsub, huser_k, gradW_userSINR_eq gu H F fm fR κ W σuSq m k (hσ k) ΔW,
      ← Complex.re_ofReal_mul, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, one_div]; ring
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Complex.re_sum, Finset.sum_comm]
  congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [gradWBarrier_apply, star_sum, Finset.sum_mul, ΔW0]

end Papers.arxiv_2607_03389
