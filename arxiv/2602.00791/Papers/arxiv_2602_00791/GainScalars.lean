module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahryar Zehtabi, Dong-Jun Han, Seyyedali
   Hosseinalipour, Christopher Brinton, "Sporadic Gradient Tracking over Directed Graphs: A
   Theoretical Perspective on Decentralized Federated Learning", arXiv:2602.00791 (v1),
   https://arxiv.org/abs/2602.00791. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00791.Constants

/-!
# Linear-System Gain Matrices and Step-Size Scalars for `Spod-GT`

Exact `Table 3` scalars (`ψ_{11}`, `ψ_{12}`, `ψ_{21}`, `ψ_{22}`, `γ₁`, `γ₂`, `ω₁`, `ω₂`,
`ψ_{01}`, `ψ_{02}`, `γ₀`, `ω₀`) together with their repaired counterparts (`Sharp`) and
definitional / nonnegativity APIs for `arXiv:2602.00791v1`.

## Main declarations

* `maxEta`, `maxPhiEta`: maximum client and `φ̂`-weighted step sizes.
* `psi11`, `psi12`, `psi21`, `psi22`, `gamma1`, `gamma2`, `omega1`, `omega2`, `psi01`, `psi02`,
  `gamma0`, `omega0`: verbatim `Table 3` gain matrix and vector coefficients (`Eqs. (13), (38)`).
* `psi21Sharp`, `psi22Sharp`, `gamma2Sharp`, `omega2Sharp`, `psi01Sharp`, `psi02Sharp`,
  `gamma0Sharp`, `omega0Sharp`, `psiMatSharp`, `gammaVecSharp`, `omegaVecSharp`, `psi0VecSharp`:
  repaired linear-system scalars incorporating `κ₄'`, `κ₅'`, `κ₇'`, `c_{B0}`, `max_i(φ̂_i η_i)`,
  and the `(L̄/2)` one-step smoothness term in `Lemma C.3`.

## Source correspondence

Corresponds to `appendix.tex` (`Appendix A.2`, `Table 3`)
and `MainLemmas` (`Eqs. (13), (34)–(38)`).

## Formalization Notes

Includes both literal `Table 3` definitions (used in `ErrataCounterexamples`) and repaired `Sharp`
counterparts (used in `MainLemmas` and `Convergence`).
-/

public section

open Filter MeasureTheory
open scoped Matrix Topology

namespace Papers.arxiv_2602_00791

noncomputable section

section Table2Scalars

variable {m n : ℕ} {P : DecentralizedLoss m n} (G : GradDiversity P) {M : MixingGraph m}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (S : SpodGTProcess P M μ)

/-- Maximum client learning rate `max_i η_i^(k)`. -/
@[expose]
def maxEta (k : ℕ) : ℝ :=
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  Matrix.maxVecEntry (S.η k)

/-- Maximum weighted client learning rate `max_i (φ̂_i η_i^(k))`. -/
@[expose]
def maxPhiEta (k : ℕ) : ℝ :=
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  Matrix.maxVecEntry fun i ↦ phiHat S i * S.η k i

lemma maxEta_def (k : ℕ) : maxEta S k =
    have : NeZero m := ⟨by have hm := M.hm; omega⟩
    Matrix.maxVecEntry (S.η k) := rfl

lemma maxPhiEta_def (k : ℕ) : maxPhiEta S k =
    have : NeZero m := ⟨by have hm := M.hm; omega⟩
    Matrix.maxVecEntry fun i ↦ phiHat S i * S.η k i := rfl

lemma maxEta_nonneg (k : ℕ) : 0 ≤ maxEta S k := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  exact (S.η_nonneg k 0).trans (Matrix.le_maxVecEntry (S.η k) 0)

lemma le_maxEta (k : ℕ) (i : Fin m) : S.η k i ≤ maxEta S k := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  exact Matrix.le_maxVecEntry (S.η k) i

lemma maxPhiEta_nonneg (k : ℕ) : 0 ≤ maxPhiEta S k := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  exact (mul_nonneg (phiHat_pos S 0).le (S.η_nonneg k 0)).trans
    (Matrix.le_maxVecEntry (fun i ↦ phiHat S i * S.η k i) 0)

lemma le_maxPhiEta (k : ℕ) (i : Fin m) : phiHat S i * S.η k i ≤ maxPhiEta S k := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  exact Matrix.le_maxVecEntry (fun j ↦ phiHat S j * S.η k j) i

lemma maxPhiEta_le (k : ℕ) :
    maxPhiEta S k ≤
      @Matrix.maxVecEntry (Fin m) _ ⟨⟨0, by have hm := M.hm; omega⟩⟩ (phiHat S) *
        maxEta S k := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  have _ : Nonempty (Fin m) := ⟨0⟩
  unfold maxPhiEta maxEta
  refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
  exact mul_le_mul (Matrix.le_maxVecEntry (phiHat S) i) (Matrix.le_maxVecEntry (S.η k) i)
    (S.η_nonneg k i) (Matrix.maxVecEntry_pos_of_pos (phiHat_pos S)).le

variable (R_A : Matrix.DirectedRouting M.A) (R_B : Matrix.DirectedRouting M.B)

/-- `ψ_{11}^(k)` (`Table 3` and `Lemma C.1`). -/
@[expose]
def psi11 (k : ℕ) : ℝ :=
  (1 + rhoTildeA S R_A) / 2 +
    (m : ℝ) * kappa1 S * kappa6 S R_A * kappa3 S * maxEta S k ^ 2

/-- `ψ_{12}^(k)` (`Table 3` and `Lemma C.1`). -/
@[expose]
def psi12 (k : ℕ) : ℝ := kappa6 S R_A * kappa3 S * maxEta S k ^ 2

/-- `γ₁^(k)` (`Table 3` and `Lemma C.1`). -/
@[expose]
def gamma1 (k : ℕ) : ℝ :=
  (m : ℝ) ^ 2 * kappa2 G S * kappa6 S R_A * kappa3 S * maxEta S k ^ 2

/-- `ω₁^(k)` (`Table 3` and `Lemma C.1`). -/
@[expose]
def omega1 (k : ℕ) : ℝ :=
  (m : ℝ) ^ 2 * (avgSigma0Sq S + 3 * avgDelta0Sq G S) * kappa6 S R_A * kappa3 S * maxEta S k ^ 2

/-- Verbatim `ψ_{21}^(k)` (`Table 3`). -/
@[expose]
def psi21 (k : ℕ) : ℝ :=
  kappa7 S R_B * kappa4 S * (1 + psi11 S R_A k) +
    kappa7 S R_B * kappa5 G S * kappa3 S * kappa1 S * maxEta S k ^ 2 +
    (m : ℝ) * kappa7 S R_B * kappa5 G S * rho0A S

/-- Repaired `ψ_{21}'^(k)` incorporating `κ₄'`, `κ₅'`, `κ₇'`, and `c_{B0} m κ₁`. -/
@[expose]
def psi21Sharp (k : ℕ) : ℝ :=
  kappa7Sharp S R_B * kappa4Sharp S * (1 + psi11 S R_A k) +
    kappa7Sharp S R_B * kappa5Sharp S * kappa3 S * kappa1 S * maxEta S k ^ 2 +
    (m : ℝ) * kappa7Sharp S R_B * kappa5Sharp S * rho0A S +
    cB0 S R_B * (m : ℝ) * kappa1 S

/-- Verbatim `ψ_{22}^(k)` (`Table 3`). -/
@[expose]
def psi22 (k : ℕ) : ℝ :=
  (1 + rhoTildeB S R_B) / 2 + kappa7 S R_B * kappa4 S * psi12 S R_A k +
    (m : ℝ) * kappa7 S R_B * kappa5 G S * kappa3 S * maxEta S k ^ 2

/-- Repaired `ψ_{22}'^(k)` incorporating `κ₄'`, `κ₅'`, and `κ₇'`. -/
@[expose]
def psi22Sharp (k : ℕ) : ℝ :=
  (1 + rhoTildeB S R_B) / 2 + kappa7Sharp S R_B * kappa4Sharp S * psi12 S R_A k +
    (m : ℝ) * kappa7Sharp S R_B * kappa5Sharp S * kappa3 S * maxEta S k ^ 2

/-- Verbatim `γ₂^(k)` (`Table 3`). -/
@[expose]
def gamma2 (k : ℕ) : ℝ :=
  kappa7 S R_B * kappa4 S * gamma1 G S R_A k +
    3 * (m : ℝ) * kappa7 S R_B * avgMixed1 G S +
    (m : ℝ) * kappa7 S R_B * kappa5 G S * kappa3 S * kappa2 G S * maxEta S k ^ 2

/-- Repaired `γ₂'^(k)` incorporating `κ₄'`, `κ₅'`, `κ₇'`, `4 m κ₇' avgMixed1`, and `c_{B0} m^2 κ₂`.
-/
@[expose]
def gamma2Sharp (k : ℕ) : ℝ :=
  kappa7Sharp S R_B * kappa4Sharp S * gamma1 G S R_A k +
    4 * (m : ℝ) * kappa7Sharp S R_B * avgMixed1 G S +
    (m : ℝ) * kappa7Sharp S R_B * kappa5Sharp S * kappa3 S * kappa2 G S * maxEta S k ^ 2 +
    cB0 S R_B * (m : ℝ) ^ 2 * kappa2 G S

/-- Verbatim `ω₂^(k)` (`Table 3`). -/
@[expose]
def omega2 (k : ℕ) : ℝ :=
  kappa7 S R_B * kappa4 S * omega1 G S R_A k +
    2 * (m : ℝ) * kappa7 S R_B * avgMixed0 G S +
    (m : ℝ) * (avgSigma0Sq S + 3 * avgDelta0Sq G S) *
      kappa7 S R_B * kappa5 G S * kappa3 S * maxEta S k ^ 2

/-- Repaired `ω₂'^(k)` incorporating `κ₄'`, `κ₅'`, `κ₇'`, `4 m κ₇' avgMixed0`, and `c_{B0}`. -/
@[expose]
def omega2Sharp (k : ℕ) : ℝ :=
  kappa7Sharp S R_B * kappa4Sharp S * omega1 G S R_A k +
    4 * (m : ℝ) * kappa7Sharp S R_B * avgMixed0 G S +
    (m : ℝ) * (avgSigma0Sq S + 3 * avgDelta0Sq G S) *
      kappa7Sharp S R_B * kappa5Sharp S * kappa3 S * maxEta S k ^ 2 +
    cB0 S R_B * (m : ℝ) ^ 2 * (avgSigma0Sq S + 3 * avgDelta0Sq G S)

/-- Verbatim `ψ_{01}^(k)` (`Table 3`). -/
@[expose]
def psi01 (k : ℕ) : ℝ := (1 + 3 * rho0B S) / 2 * kappa8 S * maxEta S k

/-- Verbatim `ψ_{02}^(k)` (`Table 3`). -/
@[expose]
def psi02 (k : ℕ) : ℝ :=
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  3 * Matrix.maxVecEntry (phiHat S) * rhoTildeB S R_B / (2 * m) * maxEta S k

/-- Verbatim `γ₀^(k)` (`Table 3`). -/
@[expose]
def gamma0 (k : ℕ) : ℝ :=
  (m : ℝ) / 2 * avgFin fun i ↦
    phiHat S i * S.η k i *
      ((m : ℝ) * piHat S i -
        2 * S.σ₁ i ^ 2 * S.p i * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i) -
        3 * (1 - S.p i) * G.δ₁ i ^ 2 - 3 * rho0B S * kappa2 G S)

/-- Verbatim `ω₀^(k)` (`Table 3`). -/
@[expose]
def omega0 (k : ℕ) : ℝ :=
  (m : ℝ) / 2 * (1 + 3 * rho0B S) * avgFin fun i ↦
    phiHat S i * S.η k i *
      (S.σ₀ i ^ 2 * S.p i * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i) +
        3 * (1 - S.p i) * G.δ₀ i ^ 2)

/-- Repaired `ψ_{01}'^(k)` (`Lemma C.3`) restoring `max_i(φ̂_i η_i) κ₁` and `(L̄/2)`
term `(iii)`. -/
@[expose]
def psi01Sharp (k : ℕ) : ℝ :=
  (1 + 3 * rho0B S) / 2 * kappa1 S * maxPhiEta S k +
    (globalLip P / 2) * (rho0A S + (m : ℝ) * kappa1 S * kappa3 S * maxEta S k ^ 2)

/-- Repaired `ψ_{02}'^(k)` (`Lemma C.3`) including `(L̄/2)` term `(iii)`. -/
@[expose]
def psi02Sharp (k : ℕ) : ℝ :=
  3 * maxPhiEta S k * rhoTildeB S R_B / (2 * m) + (globalLip P / 2) * kappa3 S * maxEta S k ^ 2

/-- Repaired `γ₀'^(k)` (`Lemma C.3`) restoring `max_i(φ̂_i η_i)` and `(L̄/2)` term `(iii)`. -/
@[expose]
def gamma0Sharp (k : ℕ) : ℝ :=
  (m : ℝ) / 2 * ((m : ℝ) * avgFin (fun i ↦ phiHat S i * piHat S i * S.η k i) -
    maxPhiEta S k * (2 * avgSigma1Sq S + 3 * avgDelta1Sq G S + 3 * rho0B S * kappa2 G S)) -
    (globalLip P / 2) * (m : ℝ) ^ 2 * kappa2 G S * kappa3 S * maxEta S k ^ 2

/-- Repaired `ω₀'^(k)` (`Lemma C.3`) restoring `max_i(φ̂_i η_i)` and `(L̄/2)` term `(iii)`. -/
@[expose]
def omega0Sharp (k : ℕ) : ℝ :=
  (m : ℝ) / 2 * (1 + 3 * rho0B S) * maxPhiEta S k * (avgSigma0Sq S + 3 * avgDelta0Sq G S) +
    (globalLip P / 2) * (m : ℝ) ^ 2 * kappa3 S * maxEta S k ^ 2 *
      (avgSigma0Sq S + 3 * avgDelta0Sq G S)

/-- Verbatim `2 × 2` gain matrix `Ψ^(k)` (`Eq. (13)`). -/
@[expose]
def psiMat (k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![psi11 S R_A k, psi12 S R_A k], ![psi21 G S R_A R_B k, psi22 G S R_A R_B k]]

/-- Repaired `2 × 2` gain matrix `Ψ'^(k)`. -/
@[expose]
def psiMatSharp (k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of
    ![![psi11 S R_A k, psi12 S R_A k],
      ![psi21Sharp S R_A R_B k, psi22Sharp S R_A R_B k]]

/-- Verbatim `γ^(k)` (`Eq. (13)`). -/
@[expose]
def gammaVec (k : ℕ) : Fin 2 → ℝ := ![gamma1 G S R_A k, gamma2 G S R_A R_B k]

/-- Repaired `γ'^(k)`. -/
@[expose]
def gammaVecSharp (k : ℕ) : Fin 2 → ℝ := ![gamma1 G S R_A k, gamma2Sharp G S R_A R_B k]

/-- Verbatim `ω^(k)` (`Eq. (13)`). -/
@[expose]
def omegaVec (k : ℕ) : Fin 2 → ℝ := ![omega1 G S R_A k, omega2 G S R_A R_B k]

/-- Repaired `ω'^(k)`. -/
@[expose]
def omegaVecSharp (k : ℕ) : Fin 2 → ℝ := ![omega1 G S R_A k, omega2Sharp G S R_A R_B k]

/-- Verbatim `ψ₀^(k)` (`Eq. (38)`). -/
@[expose]
def psi0Vec (k : ℕ) : Fin 2 → ℝ := ![psi01 S k, psi02 S R_B k]

/-- Repaired `ψ₀'^(k)`. -/
@[expose]
def psi0VecSharp (k : ℕ) : Fin 2 → ℝ := ![psi01Sharp S k, psi02Sharp S R_B k]

end Table2Scalars

section Table2DefsAndSigns

variable {m n : ℕ} {P : DecentralizedLoss m n} (G : GradDiversity P) {M : MixingGraph m}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (S : SpodGTProcess P M μ)
  (R_A : Matrix.DirectedRouting M.A) (R_B : Matrix.DirectedRouting M.B)

lemma psi11_def (k : ℕ) : psi11 S R_A k =
    (1 + rhoTildeA S R_A) / 2 +
      (m : ℝ) * kappa1 S * kappa6 S R_A * kappa3 S * maxEta S k ^ 2 := rfl

lemma psi12_def (k : ℕ) : psi12 S R_A k = kappa6 S R_A * kappa3 S * maxEta S k ^ 2 := rfl

lemma gamma1_def (k : ℕ) : gamma1 G S R_A k =
    (m : ℝ) ^ 2 * kappa2 G S * kappa6 S R_A * kappa3 S * maxEta S k ^ 2 := rfl

lemma omega1_def (k : ℕ) : omega1 G S R_A k =
    (m : ℝ) ^ 2 * (avgSigma0Sq S + 3 * avgDelta0Sq G S) * kappa6 S R_A * kappa3 S *
      maxEta S k ^ 2 := rfl

lemma psi21_def (k : ℕ) : psi21 G S R_A R_B k =
    kappa7 S R_B * kappa4 S * (1 + psi11 S R_A k) +
      kappa7 S R_B * kappa5 G S * kappa3 S * kappa1 S * maxEta S k ^ 2 +
      (m : ℝ) * kappa7 S R_B * kappa5 G S * rho0A S := rfl

lemma psi21Sharp_def (k : ℕ) : psi21Sharp S R_A R_B k =
    kappa7Sharp S R_B * kappa4Sharp S * (1 + psi11 S R_A k) +
      kappa7Sharp S R_B * kappa5Sharp S * kappa3 S * kappa1 S * maxEta S k ^ 2 +
      (m : ℝ) * kappa7Sharp S R_B * kappa5Sharp S * rho0A S +
      cB0 S R_B * (m : ℝ) * kappa1 S := rfl

lemma psi22_def (k : ℕ) : psi22 G S R_A R_B k =
    (1 + rhoTildeB S R_B) / 2 + kappa7 S R_B * kappa4 S * psi12 S R_A k +
      (m : ℝ) * kappa7 S R_B * kappa5 G S * kappa3 S * maxEta S k ^ 2 := rfl

lemma psi22Sharp_def (k : ℕ) : psi22Sharp S R_A R_B k =
    (1 + rhoTildeB S R_B) / 2 + kappa7Sharp S R_B * kappa4Sharp S * psi12 S R_A k +
      (m : ℝ) * kappa7Sharp S R_B * kappa5Sharp S * kappa3 S * maxEta S k ^ 2 := rfl

lemma gamma2_def (k : ℕ) : gamma2 G S R_A R_B k =
    kappa7 S R_B * kappa4 S * gamma1 G S R_A k +
      3 * (m : ℝ) * kappa7 S R_B * avgMixed1 G S +
      (m : ℝ) * kappa7 S R_B * kappa5 G S * kappa3 S * kappa2 G S * maxEta S k ^ 2 := rfl

lemma gamma2Sharp_def (k : ℕ) : gamma2Sharp G S R_A R_B k =
    kappa7Sharp S R_B * kappa4Sharp S * gamma1 G S R_A k +
      4 * (m : ℝ) * kappa7Sharp S R_B * avgMixed1 G S +
      (m : ℝ) * kappa7Sharp S R_B * kappa5Sharp S * kappa3 S * kappa2 G S * maxEta S k ^ 2 +
      cB0 S R_B * (m : ℝ) ^ 2 * kappa2 G S := rfl

lemma omega2_def (k : ℕ) : omega2 G S R_A R_B k =
    kappa7 S R_B * kappa4 S * omega1 G S R_A k +
      2 * (m : ℝ) * kappa7 S R_B * avgMixed0 G S +
      (m : ℝ) * (avgSigma0Sq S + 3 * avgDelta0Sq G S) *
        kappa7 S R_B * kappa5 G S * kappa3 S * maxEta S k ^ 2 := rfl

lemma omega2Sharp_def (k : ℕ) : omega2Sharp G S R_A R_B k =
    kappa7Sharp S R_B * kappa4Sharp S * omega1 G S R_A k +
      4 * (m : ℝ) * kappa7Sharp S R_B * avgMixed0 G S +
      (m : ℝ) * (avgSigma0Sq S + 3 * avgDelta0Sq G S) *
        kappa7Sharp S R_B * kappa5Sharp S * kappa3 S * maxEta S k ^ 2 +
      cB0 S R_B * (m : ℝ) ^ 2 * (avgSigma0Sq S + 3 * avgDelta0Sq G S) := rfl

lemma psi01_def (k : ℕ) :
    psi01 S k = (1 + 3 * rho0B S) / 2 * kappa8 S * maxEta S k := rfl

lemma psi02_def (k : ℕ) : psi02 S R_B k =
    have : NeZero m := ⟨by have hm := M.hm; omega⟩
    3 * Matrix.maxVecEntry (phiHat S) * rhoTildeB S R_B / (2 * m) * maxEta S k := rfl

lemma gamma0_def (k : ℕ) : gamma0 G S k =
    (m : ℝ) / 2 * avgFin fun i ↦
      phiHat S i * S.η k i *
        ((m : ℝ) * piHat S i -
          2 * S.σ₁ i ^ 2 * S.p i * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i) -
          3 * (1 - S.p i) * G.δ₁ i ^ 2 - 3 * rho0B S * kappa2 G S) := rfl

lemma omega0_def (k : ℕ) : omega0 G S k =
    (m : ℝ) / 2 * (1 + 3 * rho0B S) * avgFin fun i ↦
      phiHat S i * S.η k i *
        (S.σ₀ i ^ 2 * S.p i * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i) +
          3 * (1 - S.p i) * G.δ₀ i ^ 2) := rfl

lemma psi01Sharp_def (k : ℕ) : psi01Sharp S k =
    (1 + 3 * rho0B S) / 2 * kappa1 S * maxPhiEta S k +
      (globalLip P / 2) * (rho0A S + (m : ℝ) * kappa1 S * kappa3 S * maxEta S k ^ 2) := rfl

lemma psi02Sharp_def (k : ℕ) : psi02Sharp S R_B k =
    3 * maxPhiEta S k * rhoTildeB S R_B / (2 * m) +
      (globalLip P / 2) * kappa3 S * maxEta S k ^ 2 := rfl

lemma gamma0Sharp_def (k : ℕ) : gamma0Sharp G S k =
    (m : ℝ) / 2 * ((m : ℝ) * avgFin (fun i ↦ phiHat S i * piHat S i * S.η k i) -
      maxPhiEta S k * (2 * avgSigma1Sq S + 3 * avgDelta1Sq G S + 3 * rho0B S * kappa2 G S)) -
      (globalLip P / 2) * (m : ℝ) ^ 2 * kappa2 G S * kappa3 S * maxEta S k ^ 2 := rfl

lemma omega0Sharp_def (k : ℕ) : omega0Sharp G S k =
    (m : ℝ) / 2 * (1 + 3 * rho0B S) * maxPhiEta S k * (avgSigma0Sq S + 3 * avgDelta0Sq G S) +
      (globalLip P / 2) * (m : ℝ) ^ 2 * kappa3 S * maxEta S k ^ 2 *
        (avgSigma0Sq S + 3 * avgDelta0Sq G S) := rfl

@[simp] lemma psiMat_zero_zero (k : ℕ) : psiMat G S R_A R_B k 0 0 = psi11 S R_A k := rfl
@[simp] lemma psiMat_zero_one (k : ℕ) : psiMat G S R_A R_B k 0 1 = psi12 S R_A k := rfl
@[simp] lemma psiMat_one_zero (k : ℕ) : psiMat G S R_A R_B k 1 0 = psi21 G S R_A R_B k := rfl
@[simp] lemma psiMat_one_one (k : ℕ) : psiMat G S R_A R_B k 1 1 = psi22 G S R_A R_B k := rfl

@[simp] lemma psiMatSharp_zero_zero (k : ℕ) :
    psiMatSharp S R_A R_B k 0 0 = psi11 S R_A k := rfl
@[simp] lemma psiMatSharp_zero_one (k : ℕ) :
    psiMatSharp S R_A R_B k 0 1 = psi12 S R_A k := rfl
@[simp] lemma psiMatSharp_one_zero (k : ℕ) :
    psiMatSharp S R_A R_B k 1 0 = psi21Sharp S R_A R_B k := rfl
@[simp] lemma psiMatSharp_one_one (k : ℕ) :
    psiMatSharp S R_A R_B k 1 1 = psi22Sharp S R_A R_B k := rfl

@[simp] lemma gammaVec_zero (k : ℕ) : gammaVec G S R_A R_B k 0 = gamma1 G S R_A k := rfl
@[simp] lemma gammaVec_one (k : ℕ) : gammaVec G S R_A R_B k 1 = gamma2 G S R_A R_B k := rfl
@[simp] lemma gammaVecSharp_zero (k : ℕ) :
    gammaVecSharp G S R_A R_B k 0 = gamma1 G S R_A k := rfl
@[simp] lemma gammaVecSharp_one (k : ℕ) :
    gammaVecSharp G S R_A R_B k 1 = gamma2Sharp G S R_A R_B k := rfl

@[simp] lemma omegaVec_zero (k : ℕ) : omegaVec G S R_A R_B k 0 = omega1 G S R_A k := rfl
@[simp] lemma omegaVec_one (k : ℕ) : omegaVec G S R_A R_B k 1 = omega2 G S R_A R_B k := rfl
@[simp] lemma omegaVecSharp_zero (k : ℕ) :
    omegaVecSharp G S R_A R_B k 0 = omega1 G S R_A k := rfl
@[simp] lemma omegaVecSharp_one (k : ℕ) :
    omegaVecSharp G S R_A R_B k 1 = omega2Sharp G S R_A R_B k := rfl

@[simp] lemma psi0Vec_zero (k : ℕ) : psi0Vec S R_B k 0 = psi01 S k := rfl
@[simp] lemma psi0Vec_one (k : ℕ) : psi0Vec S R_B k 1 = psi02 S R_B k := rfl
@[simp] lemma psi0VecSharp_zero (k : ℕ) : psi0VecSharp S R_B k 0 = psi01Sharp S k := rfl
@[simp] lemma psi0VecSharp_one (k : ℕ) : psi0VecSharp S R_B k 1 = psi02Sharp S R_B k := rfl

end Table2DefsAndSigns

section MixingAndNonnegLemmas

/-- Map a directed walk along a graph-edge morphism. -/
@[expose]
def mapWalk {V : Type*} {Q₁ Q₂ : V → V → Type*} (f : ∀ {a b}, Q₁ a b → Q₂ a b)
    {s : V} : ∀ {t : V}, TauCeti.ArrowWalk Q₁ s t → TauCeti.ArrowWalk Q₂ s t
  | _, @Quiver.Path.nil _ .(_) _ => .nil _
  | _, @Quiver.Path.cons _ .(_) _ _ _ p e => (mapWalk f p).cons (f e)

lemma mapWalk_vertices {V : Type*} {Q₁ Q₂ : V → V → Type*}
    (f : ∀ {a b}, Q₁ a b → Q₂ a b) {s : V} :
    ∀ {t : V} (p : TauCeti.ArrowWalk Q₁ s t), (mapWalk f p).vertices = p.vertices
  | _, @Quiver.Path.nil _ .(_) _ => rfl
  | _, @Quiver.Path.cons _ .(_) _ _ _ p e => by simp [mapWalk, mapWalk_vertices f p]

lemma mapWalk_length {V : Type*} {Q₁ Q₂ : V → V → Type*}
    (f : ∀ {a b}, Q₁ a b → Q₂ a b) {s : V} :
    ∀ {t : V} (p : TauCeti.ArrowWalk Q₁ s t), (mapWalk f p).length = p.length
  | _, @Quiver.Path.nil _ .(_) _ => rfl
  | _, @Quiver.Path.cons _ .(_) _ _ _ p e => by
      simp [mapWalk, TauCeti.ArrowWalk.length, mapWalk_length f p]

lemma walkEdgePairs_mapWalk {V : Type*} {D₁ D₂ : Digraph V}
    (f : ∀ {a b}, D₁.AdjHom a b → D₂.AdjHom a b) {s : V} :
    ∀ {t : V} (p : TauCeti.ArrowWalk D₁.AdjHom s t),
      Matrix.walkEdgePairs (mapWalk f p) = Matrix.walkEdgePairs p
  | _, @Quiver.Path.nil _ .(_) _ => by simp [mapWalk]
  | _, @Quiver.Path.cons _ .(_) _ a b p e => by
      simp only [mapWalk, Matrix.walkEdgePairs_cons]
      exact congrArg (· ++ [(a, b)]) (walkEdgePairs_mapWalk f p)

variable {m n : ℕ} {P : DecentralizedLoss m n} {M : MixingGraph m}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (S : SpodGTProcess P M μ)

/-- Routing on `expectedRowMatrix M S.pHat` lifted from `R_A : DirectedRouting M.A`. -/
@[expose]
def expectedRowRouting (R_A : Matrix.DirectedRouting M.A) :
    Matrix.DirectedRouting (expectedRowMatrix M S.pHat) where
  path u v := mapWalk (fun {a b} e ↦ by
    by_cases hab : a = b
    · subst hab; exact ⟨expectedRowMatrix_diag_pos M S.pHat_le_one a⟩
    · exact ⟨by
        change 0 < expectedRowMatrix M S.pHat a b
        rw [expectedRowMatrix_apply_ne M S.pHat hab]
        exact mul_pos e.down (S.pHat_pos a b)⟩)
      (R_A.path u v)
  path_isPath u v := by
    rw [TauCeti.ArrowWalk.isPath_def, mapWalk_vertices]
    exact (TauCeti.ArrowWalk.isPath_def (R_A.path u v)).mp (R_A.path_isPath u v)

/-- Routing on `expectedColMatrix M S.pHat` lifted from `R_B : DirectedRouting M.B`. -/
@[expose]
def expectedColRouting (R_B : Matrix.DirectedRouting M.B) :
    Matrix.DirectedRouting (expectedColMatrix M S.pHat) where
  path u v := mapWalk (fun {a b} e ↦ by
    by_cases hab : a = b
    · subst hab; exact ⟨expectedColMatrix_diag_pos M S.pHat_le_one a⟩
    · exact ⟨by
        change 0 < expectedColMatrix M S.pHat a b
        rw [expectedColMatrix_apply_ne M S.pHat hab]
        exact mul_pos e.down (S.pHat_pos a b)⟩)
      (R_B.path u v)
  path_isPath u v := by
    rw [TauCeti.ArrowWalk.isPath_def, mapWalk_vertices]
    exact (TauCeti.ArrowWalk.isPath_def (R_B.path u v)).mp (R_B.path_isPath u v)

lemma expectedRowRouting_maxLength (R_A : Matrix.DirectedRouting M.A) :
    (expectedRowRouting S R_A).maxLength = R_A.maxLength := by
  simp only [Matrix.DirectedRouting.maxLength_def, expectedRowRouting, mapWalk_length]

lemma expectedRowRouting_maxEdgeUtility (R_A : Matrix.DirectedRouting M.A) :
    Matrix.maxEdgeUtility (expectedRowRouting S R_A) = Matrix.maxEdgeUtility R_A := by
  simp only [Matrix.maxEdgeUtility_def, Matrix.edgeUtility_def, expectedRowRouting,
    walkEdgePairs_mapWalk]

lemma expectedColRouting_maxLength (R_B : Matrix.DirectedRouting M.B) :
    (expectedColRouting S R_B).maxLength = R_B.maxLength := by
  simp only [Matrix.DirectedRouting.maxLength_def, expectedColRouting, mapWalk_length]

lemma expectedColRouting_maxEdgeUtility (R_B : Matrix.DirectedRouting M.B) :
    Matrix.maxEdgeUtility (expectedColRouting S R_B) = Matrix.maxEdgeUtility R_B := by
  simp only [Matrix.maxEdgeUtility_def, Matrix.edgeUtility_def, expectedColRouting,
    walkEdgePairs_mapWalk]

lemma rhoHatA_mem_Ico (R_A : Matrix.DirectedRouting M.A) :
    rhoHatA S R_A ∈ Set.Ico (0 : ℝ) 1 := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  have _ : Nontrivial (Fin m) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by have hm := M.hm; simpa using (by omega : 1 < m))
  rw [rhoHatA_def, ← expectedRowRouting_maxLength S R_A, ← expectedRowRouting_maxEdgeUtility S R_A]
  exact Matrix.directedContractionCoeffRow_mem_Ico
    (expectedRowMatrix_mem_rowStochastic M (fun i j ↦ (S.pHat_pos i j).le) S.pHat_le_one)
    (expectedRowMatrix_isIrreducible M S.pHat_pos S.pHat_le_one)
    (expectedRowMatrix_diag_pos M S.pHat_le_one) (phiHat_pos S) (phiHat_sum S) (phiHat_vecMul S)
    (expectedRowRouting S R_A)

lemma rhoHatB_mem_Ico (R_B : Matrix.DirectedRouting M.B) :
    rhoHatB S R_B ∈ Set.Ico (0 : ℝ) 1 := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  have _ : Nontrivial (Fin m) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by have hm := M.hm; simpa using (by omega : 1 < m))
  rw [rhoHatB_def, ← expectedColRouting_maxLength S R_B, ← expectedColRouting_maxEdgeUtility S R_B]
  exact Matrix.directedContractionCoeffCol_mem_Ico
    (expectedColMatrix_mem_colStochastic M (fun i j ↦ (S.pHat_pos i j).le) S.pHat_le_one)
    (expectedColMatrix_isIrreducible M S.pHat_pos S.pHat_le_one)
    (expectedColMatrix_diag_pos M S.pHat_le_one) (piHat_pos S) (piHat_sum S) (piHat_mulVec S)
    (expectedColRouting S R_B)

lemma rhoTildeA_nonneg (R_A : Matrix.DirectedRouting M.A) : 0 ≤ rhoTildeA S R_A := by
  rw [rhoTildeA_def]
  exact add_nonneg (rhoHatA_mem_Ico S R_A).1 (mul_nonneg zero_le_two (rho0A_nonneg S))

lemma rhoTildeB_nonneg (R_B : Matrix.DirectedRouting M.B) : 0 ≤ rhoTildeB S R_B := by
  rw [rhoTildeB_def]
  exact add_nonneg (rhoHatB_mem_Ico S R_B).1 (rho0B_nonneg S)

lemma cB0_nonneg (R_B : Matrix.DirectedRouting M.B) : 0 ≤ cB0 S R_B := by
  rw [cB0_def]
  split_ifs with h
  · exact le_rfl
  · exact mul_nonneg (div_nonneg (by linarith [rhoTildeB_nonneg S R_B])
      (mul_nonneg zero_le_two (rhoTildeB_nonneg S R_B))) (rho0B_nonneg S)

lemma kappa6_pos (R_A : Matrix.DirectedRouting M.A) (hA : rhoTildeA S R_A < 1) :
    0 < kappa6 S R_A := by
  rw [kappa6_def]
  exact div_pos (by linarith [(rhoHatA_mem_Ico S R_A).1]) (sub_pos.mpr hA)

lemma kappa7_pos (R_B : Matrix.DirectedRouting M.B) (hB : rhoTildeB S R_B < 1) :
    0 < kappa7 S R_B := by
  rw [kappa7_def]
  have hm0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  exact div_pos (mul_pos (mul_pos zero_lt_two hm0) (by linarith [rhoTildeB_nonneg S R_B]))
    (sub_pos.mpr hB)

lemma kappa7Sharp_pos (R_B : Matrix.DirectedRouting M.B) (hB : rhoTildeB S R_B < 1) :
    0 < kappa7Sharp S R_B := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  rw [kappa7Sharp_def]
  have hpi := Matrix.minVecEntry_pos_of_pos (piHat_pos S)
  have hm0 : (0 : ℝ) < m := by have hm := M.hm; exact_mod_cast (by omega : 0 < m)
  exact div_pos (mul_pos (mul_pos zero_lt_two (by positivity))
    (by linarith [rhoTildeB_nonneg S R_B])) (sub_pos.mpr hB)

lemma psi11_nonneg (R_A : Matrix.DirectedRouting M.A) (hA : rhoTildeA S R_A < 1) (k : ℕ) :
    0 ≤ psi11 S R_A k := by
  rw [psi11_def]
  have hrA := rhoTildeA_nonneg S R_A
  have hk1 := (kappa1_pos S).le
  have hk6 := (kappa6_pos S R_A hA).le
  have hk3 := (kappa3_pos S).le
  positivity

lemma psi12_nonneg (R_A : Matrix.DirectedRouting M.A) (hA : rhoTildeA S R_A < 1) (k : ℕ) :
    0 ≤ psi12 S R_A k := by
  rw [psi12_def]
  have hk6 := (kappa6_pos S R_A hA).le
  have hk3 := (kappa3_pos S).le
  positivity

lemma psi21Sharp_nonneg (R_A : Matrix.DirectedRouting M.A) (R_B : Matrix.DirectedRouting M.B)
    (hA : rhoTildeA S R_A < 1) (hB : rhoTildeB S R_B < 1) (k : ℕ) :
    0 ≤ psi21Sharp S R_A R_B k := by
  rw [psi21Sharp_def]
  have hk7 := (kappa7Sharp_pos S R_B hB).le
  have hk4 := (kappa4Sharp_pos S).le
  have hp11 := psi11_nonneg S R_A hA k
  have hk5 := (kappa5Sharp_pos S).le
  have hk3 := (kappa3_pos S).le
  have hk1 := (kappa1_pos S).le
  have hr0A := rho0A_nonneg S
  have hcB := cB0_nonneg S R_B
  positivity

lemma psi22Sharp_nonneg (R_A : Matrix.DirectedRouting M.A) (R_B : Matrix.DirectedRouting M.B)
    (hA : rhoTildeA S R_A < 1) (hB : rhoTildeB S R_B < 1) (k : ℕ) :
    0 ≤ psi22Sharp S R_A R_B k := by
  rw [psi22Sharp_def]
  have hrB := rhoTildeB_nonneg S R_B
  have hk7 := (kappa7Sharp_pos S R_B hB).le
  have hk4 := (kappa4Sharp_pos S).le
  have hp12 := psi12_nonneg S R_A hA k
  have hk5 := (kappa5Sharp_pos S).le
  have hk3 := (kappa3_pos S).le
  positivity

lemma psiMatSharp_nonneg (R_A : Matrix.DirectedRouting M.A) (R_B : Matrix.DirectedRouting M.B)
    (hA : rhoTildeA S R_A < 1) (hB : rhoTildeB S R_B < 1) (k : ℕ) :
    ∀ i j : Fin 2, 0 ≤ psiMatSharp S R_A R_B k i j := fun i j ↦ by
  fin_cases i <;> fin_cases j
  · exact psi11_nonneg S R_A hA k
  · exact psi12_nonneg S R_A hA k
  · exact psi21Sharp_nonneg S R_A R_B hA hB k
  · exact psi22Sharp_nonneg S R_A R_B hA hB k

lemma psi01Sharp_nonneg (k : ℕ) : 0 ≤ psi01Sharp S k := by
  rw [psi01Sharp_def]
  have hL : 0 ≤ globalLip P := (globalLip_pos (by have hm := M.hm; omega) P).le
  have hr0B := rho0B_nonneg S
  have hr0A := rho0A_nonneg S
  have hk1 := (kappa1_pos S).le
  have hk3 := (kappa3_pos S).le
  have hmpe := maxPhiEta_nonneg S k
  positivity

lemma psi02Sharp_nonneg (R_B : Matrix.DirectedRouting M.B) (k : ℕ) :
    0 ≤ psi02Sharp S R_B k := by
  rw [psi02Sharp_def]
  have hL : 0 ≤ globalLip P := (globalLip_pos (by have hm := M.hm; omega) P).le
  have hrB := rhoTildeB_nonneg S R_B
  have hk3 := (kappa3_pos S).le
  have hmpe := maxPhiEta_nonneg S k
  positivity

lemma psi0VecSharp_nonneg (R_B : Matrix.DirectedRouting M.B) (k : ℕ) (i : Fin 2) :
    0 ≤ psi0VecSharp S R_B k i := by
  fin_cases i
  · exact psi01Sharp_nonneg S k
  · exact psi02Sharp_nonneg S R_B k

end MixingAndNonnegLemmas

section GradDependentNonneg

variable {m n : ℕ} {P : DecentralizedLoss m n} (G : GradDiversity P) {M : MixingGraph m}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (S : SpodGTProcess P M μ)

lemma gamma1_nonneg (R_A : Matrix.DirectedRouting M.A)
    (hA : rhoTildeA S R_A < 1) (k : ℕ) : 0 ≤ gamma1 G S R_A k := by
  rw [gamma1_def]
  have hk2 : 0 ≤ kappa2 G S := by linarith [kappa2_ge_three G S]
  have hk6 := (kappa6_pos S R_A hA).le
  have hk3 := (kappa3_pos S).le
  positivity

lemma omega1_nonneg (R_A : Matrix.DirectedRouting M.A)
    (hA : rhoTildeA S R_A < 1) (k : ℕ) : 0 ≤ omega1 G S R_A k := by
  rw [omega1_def]
  have hs0 := avgSigma0Sq_nonneg S
  have hd0 := avgDelta0Sq_nonneg G S
  have hk6 := (kappa6_pos S R_A hA).le
  have hk3 := (kappa3_pos S).le
  positivity

lemma gamma2Sharp_nonneg (R_A : Matrix.DirectedRouting M.A)
    (R_B : Matrix.DirectedRouting M.B) (hA : rhoTildeA S R_A < 1) (hB : rhoTildeB S R_B < 1)
    (k : ℕ) : 0 ≤ gamma2Sharp G S R_A R_B k := by
  rw [gamma2Sharp_def]
  have hk7 := (kappa7Sharp_pos S R_B hB).le
  have hk4 := (kappa4Sharp_pos S).le
  have hg1 := gamma1_nonneg G S R_A hA k
  have hm1 := avgMixed1_nonneg G S
  have hk5 := (kappa5Sharp_pos S).le
  have hk3 := (kappa3_pos S).le
  have hk2 : 0 ≤ kappa2 G S := by linarith [kappa2_ge_three G S]
  have hcB := cB0_nonneg S R_B
  positivity

lemma omega2Sharp_nonneg (R_A : Matrix.DirectedRouting M.A)
    (R_B : Matrix.DirectedRouting M.B) (hA : rhoTildeA S R_A < 1) (hB : rhoTildeB S R_B < 1)
    (k : ℕ) : 0 ≤ omega2Sharp G S R_A R_B k := by
  rw [omega2Sharp_def]
  have hk7 := (kappa7Sharp_pos S R_B hB).le
  have hk4 := (kappa4Sharp_pos S).le
  have ho1 := omega1_nonneg G S R_A hA k
  have hm0 := avgMixed0_nonneg G S
  have hs0 := avgSigma0Sq_nonneg S
  have hd0 := avgDelta0Sq_nonneg G S
  have hk5 := (kappa5Sharp_pos S).le
  have hk3 := (kappa3_pos S).le
  have hcB := cB0_nonneg S R_B
  positivity

lemma gammaVecSharp_nonneg (R_A : Matrix.DirectedRouting M.A)
    (R_B : Matrix.DirectedRouting M.B) (hA : rhoTildeA S R_A < 1) (hB : rhoTildeB S R_B < 1)
    (k : ℕ) (i : Fin 2) : 0 ≤ gammaVecSharp G S R_A R_B k i := by
  fin_cases i
  · exact gamma1_nonneg G S R_A hA k
  · exact gamma2Sharp_nonneg G S R_A R_B hA hB k

lemma omegaVecSharp_nonneg (R_A : Matrix.DirectedRouting M.A)
    (R_B : Matrix.DirectedRouting M.B) (hA : rhoTildeA S R_A < 1) (hB : rhoTildeB S R_B < 1)
    (k : ℕ) (i : Fin 2) : 0 ≤ omegaVecSharp G S R_A R_B k i := by
  fin_cases i
  · exact omega1_nonneg G S R_A hA k
  · exact omega2Sharp_nonneg G S R_A R_B hA hB k

lemma omega0Sharp_nonneg (k : ℕ) : 0 ≤ omega0Sharp G S k := by
  rw [omega0Sharp_def]
  have hL : 0 ≤ globalLip P := (globalLip_pos (by have hm := M.hm; omega) P).le
  have hr0B := rho0B_nonneg S
  have hk3 := (kappa3_pos S).le
  have hmpe := maxPhiEta_nonneg S k
  have hs0 := avgSigma0Sq_nonneg S
  have hd0 := avgDelta0Sq_nonneg G S
  positivity

end GradDependentNonneg

end

end Papers.arxiv_2602_00791
