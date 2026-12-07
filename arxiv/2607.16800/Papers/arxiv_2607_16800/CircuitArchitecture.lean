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


public import Papers.arxiv_2607_16800.MultiQubitSystem

/-!
# HEA CNOT Cancellation, Single-Entangler Circuits, Identity Pairing, and Gate Counts

This module formalizes the standard hardware-efficient ansatz (HEA), reverse-block CNOT
cancellation, the effective single-entangler (SE) circuit architecture, zero-shock identity-paired
depth expansion, symmetry-breaking jitter initialization, and gate-weighted resource counts from
Section 3 of Hadjidimoulas, Patel, and Kyrillidis, *Identity-Paired Progressive Depth Training:
When Trainability Persists Beyond Expressibility* (`arXiv:2607.16800v2`).

## Main declarations

* `Papers.arxiv_2607_16800.heaBlock`, `Papers.arxiv_2607_16800.heaCircuit`,
  `Papers.arxiv_2607_16800.heaRevBlock`, `Papers.arxiv_2607_16800.heaRevBlock_mul_heaBlock`,
  `Papers.arxiv_2607_16800.heaRevBlock_mul_heaBlock_general`:
  standard HEA block and circuit, reverse block, identity-pair block cancellation, and CNOT-ring
  elimination between adjacent forward and reverse blocks.
* `Papers.arxiv_2607_16800.seLayer`, `Papers.arxiv_2607_16800.seCircuit`,
  `Papers.arxiv_2607_16800.IsIdentityPair`,
  `Papers.arxiv_2607_16800.seLayer_succ_mul_seLayer_of_isIdentityPair`,
  `Papers.arxiv_2607_16800.identityEmbed`, `Papers.arxiv_2607_16800.seEnergy_identityEmbed`,
  `Papers.arxiv_2607_16800.jitterExpand`:
  effective single-entangler circuit, identity pairing, zero-shock depth-$(D+2)$ embedding, exact
  energy preservation, and symmetry-breaking jitter initialization.
* `Papers.arxiv_2607_16800.heaTotalGates`, `Papers.arxiv_2607_16800.seTotalGates`,
  `Papers.arxiv_2607_16800.baselineThreeStageGates`,
  `Papers.arxiv_2607_16800.naivePDTThreeStageGates`,
  `Papers.arxiv_2607_16800.ippdtThreeStageGates`:
  per-evaluation and cumulative gate-count formulas across HEA, naïve PDT, and IP-PDT.

## Source correspondence

Read against `IP-PDT_new.tex` (`arXiv:2607.16800v2`):

* Section 3.1 Standard HEA:
  `heaBlock`, `heaCircuit`, `heaCircuit_mem_unitaryGroup`.
* Section 3.2 Identity-pair expansion & Proposition 3.1:
  `heaRevBlock`, `heaRevBlock_mul_heaBlock`, `heaRevBlock_mul_heaBlock_general`.
* Section 3.3 Single-entangler circuit & Definition 3.2:
  `seLayer`, `seCircuit`, `IsIdentityPair`, `seLayer_succ_mul_seLayer_of_isIdentityPair`.
* Section 3.4–3.6 Identity-paired initialization, Definition 3.4 & gate counts:
  `identityEmbed`, `seCircuit_identityEmbed`, `seEnergy_identityEmbed`, `jitterExpand`,
  `seEnergy_jitterExpand_zero`, `heaTotalGates`, `seTotalGates`, `baselineThreeStageGates`,
  `naivePDTThreeStageGates`, `ippdtThreeStageGates`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2607_16800

/-! ### 4. HEA Blocks, Identity-Pair Cancellation, and Single-Entangler Architecture -/

/-- A single forward hardware-efficient ansatz (HEA) block
$\mathbf{B}(\boldsymbol{\theta}) =
  \mathbf{U}_{\mathrm{ent}}\mathcal{R}^{\mathrm{fwd}}(\boldsymbol{\theta})$. -/
noncomputable def heaBlock {n : ℕ} (U_ent : NQuBitMatrix n) (θ : LayerParams n) : NQuBitMatrix n :=
  U_ent * rotFwdLayer θ

/-- Time-ordered depth-$D$ hardware-efficient ansatz circuit
$\mathbf{U}_D^{\mathrm{HEA}}(\boldsymbol{\theta}) = \prod_{d=D-1}^{0}
\mathbf{B}(\boldsymbol{\theta}^{(d)})$, with block $0$ acting first (rightmost) and block $D-1$
acting last (leftmost). -/
noncomputable def heaCircuit {n : ℕ} (U_ent : NQuBitMatrix n) :
    (D : ℕ) → (Fin D → LayerParams n) → NQuBitMatrix n
  | 0, _ => 1
  | D + 1, θ => heaBlock U_ent (θ (Fin.last D)) * heaCircuit U_ent D (θ ∘ Fin.castSucc)

/-- Every depth-$D$ HEA circuit built from a unitary entangler belongs to $\mathrm{U}(2^n)$. -/
lemma heaCircuit_mem_unitaryGroup {n : ℕ} {U_ent : NQuBitMatrix n}
    (hU : U_ent ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ) (D : ℕ) (θ : Fin D → LayerParams n) :
    heaCircuit U_ent D θ ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ := by
  induction D with
  | zero => exact OneMemClass.one_mem _
  | succ D ih =>
    exact Submonoid.mul_mem _
      (Submonoid.mul_mem _ hU (rotFwdLayer_mem_unitaryGroup _)) (ih _)

/-- A reverse HEA block
$\mathbf{B}^{\mathrm{rev}}(\boldsymbol{\theta}) =
  \mathcal{R}^{\mathrm{inv}}(\boldsymbol{\theta})\mathbf{U}_{\mathrm{ent}}^{-1}$. -/
noncomputable def heaRevBlock {n : ℕ} (U_ent_inv : NQuBitMatrix n) (θ : LayerParams n) :
    NQuBitMatrix n :=
  rotInvLayer θ * U_ent_inv

/-- Adjacent CNOT cancellation for a forward block followed by a reverse block at arbitrary
parameter vectors $\boldsymbol{\theta}_1, \boldsymbol{\theta}_2$: whenever
$\mathbf{U}_{\mathrm{ent}}^{-1}\mathbf{U}_{\mathrm{ent}} = \mathbf{I}_{2^n}$,
$\mathbf{B}^{\mathrm{rev}}(\boldsymbol{\theta}_2)\mathbf{B}(\boldsymbol{\theta}_1) =
  \mathcal{R}^{\mathrm{inv}}(\boldsymbol{\theta}_2)
  \mathcal{R}^{\mathrm{fwd}}(\boldsymbol{\theta}_1)$. -/
theorem heaRevBlock_mul_heaBlock_of_cancel {n : ℕ} {U_ent U_ent_inv : NQuBitMatrix n}
    (hCancel : U_ent_inv * U_ent = 1) (θ₁ θ₂ : LayerParams n) :
    heaRevBlock U_ent_inv θ₂ * heaBlock U_ent θ₁ = rotInvLayer θ₂ * rotFwdLayer θ₁ := by
  dsimp [heaRevBlock, heaBlock]
  calc
    rotInvLayer θ₂ * U_ent_inv * (U_ent * rotFwdLayer θ₁)
      = rotInvLayer θ₂ * (U_ent_inv * U_ent) * rotFwdLayer θ₁ := by simp only [mul_assoc]
    _ = rotInvLayer θ₂ * rotFwdLayer θ₁ := by rw [hCancel, mul_one]

/-- Adjacent CNOT-ring elimination for the cyclic CNOT ring:
$\mathbf{B}^{\mathrm{rev}}(\boldsymbol{\theta}_2)\mathbf{B}(\boldsymbol{\theta}_1) =
  \mathcal{R}^{\mathrm{inv}}(\boldsymbol{\theta}_2)
  \mathcal{R}^{\mathrm{fwd}}(\boldsymbol{\theta}_1)$. -/
@[simp] theorem heaRevBlock_mul_heaBlock_general {n : ℕ} (θ₁ θ₂ : LayerParams n) :
    heaRevBlock (cnotRingRev n) θ₂ * heaBlock (cnotRing n) θ₁ =
      rotInvLayer θ₂ * rotFwdLayer θ₁ :=
  heaRevBlock_mul_heaBlock_of_cancel (cnotRingRev_mul_cnotRing n) θ₁ θ₂

/-- Identity-pair block cancellation: for any $\boldsymbol{\theta} \in \mathbb{R}^{3n}$, the
forward HEA block followed by the reverse HEA block with matching parameters composes to
$\mathbf{I}_{2^n}$. -/
theorem heaRevBlock_mul_heaBlock {n : ℕ} (θ : LayerParams n) :
    heaRevBlock (cnotRingRev n) θ * heaBlock (cnotRing n) θ = 1 := by
  rw [heaRevBlock_mul_heaBlock_general, rotInvLayer_mul_rotFwdLayer]

/-- Parity-alternating local rotation layer $\mathbf{W}_k(\boldsymbol{\theta}^{(k)})$ of the
effective single-entangler circuit: $\mathcal{R}^{\mathrm{inv}}(\boldsymbol{\theta}^{(k)})$ for odd
$k$, and $\mathcal{R}^{\mathrm{fwd}}(\boldsymbol{\theta}^{(k)})$ for even $k$. -/
noncomputable def seLayer {n : ℕ} (k : ℕ) (θ : LayerParams n) : NQuBitMatrix n :=
  if k % 2 = 1 then rotInvLayer θ else rotFwdLayer θ

lemma seLayer_def {n : ℕ} (k : ℕ) (θ : LayerParams n) :
    seLayer k θ = if k % 2 = 1 then rotInvLayer θ else rotFwdLayer θ := rfl

@[simp] lemma seLayer_zero {n : ℕ} (k : ℕ) : seLayer k (0 : LayerParams n) = 1 := by
  dsimp [seLayer]; split_ifs <;> simp

/-- Every `seLayer k θ` belongs to $\mathrm{SU}(2)^{\otimes n}$. -/
lemma seLayer_mem_localSU2Subgroup {n : ℕ} (k : ℕ) (θ : LayerParams n) :
    seLayer k θ ∈ localSU2Subgroup n := by
  dsimp [seLayer]
  split_ifs
  · exact rotInvLayer_mem_localSU2Subgroup θ
  · exact rotFwdLayer_mem_localSU2Subgroup θ

/-- Every `seLayer k θ` is unitary. -/
lemma seLayer_mem_unitaryGroup {n : ℕ} (k : ℕ) (θ : LayerParams n) :
    seLayer k θ ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ :=
  mem_unitaryGroup_of_mem_localSU2Subgroup (seLayer_mem_localSU2Subgroup k θ)

/-- Effective single-entangler (SE) circuit
$\mathbf{U}_D^{\mathrm{SE}}(\boldsymbol{\theta}) =
  (\prod_{k=D-1}^{1} \mathbf{W}_k(\boldsymbol{\theta}^{(k)})) \cdot \mathbf{U}_{\mathrm{ent}}
  \cdot \mathcal{R}^{\mathrm{fwd}}(\boldsymbol{\theta}^{(0)})$ for $D \ge 1$ (and $1$ at
$D = 0$). -/
noncomputable def seCircuit {n : ℕ} (U_ent : NQuBitMatrix n) :
    (D : ℕ) → (Fin D → LayerParams n) → NQuBitMatrix n
  | 0, _ => 1
  | 1, θ => U_ent * rotFwdLayer (θ 0)
  | D + 2, θ =>
      seLayer (D + 1) (θ (Fin.last (D + 1))) * seCircuit U_ent (D + 1) (θ ∘ Fin.castSucc)

@[simp] lemma seCircuit_zero {n : ℕ} (U_ent : NQuBitMatrix n) (θ : Fin 0 → LayerParams n) :
    seCircuit U_ent 0 θ = 1 := rfl

@[simp] lemma seCircuit_one {n : ℕ} (U_ent : NQuBitMatrix n) (θ : Fin 1 → LayerParams n) :
    seCircuit U_ent 1 θ = U_ent * rotFwdLayer (θ 0) := rfl

/-- Single-layer recursion step for `seCircuit` at depth $D \ge 1$. -/
lemma seCircuit_succ_of_pos {n : ℕ} (U_ent : NQuBitMatrix n) {D : ℕ} (hD : 1 ≤ D)
    (θ : Fin (D + 1) → LayerParams n) :
    seCircuit U_ent (D + 1) θ =
      seLayer D (θ (Fin.last D)) * seCircuit U_ent D (θ ∘ Fin.castSucc) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hD
  rfl

/-- Every depth-$D$ single-entangler circuit built from a unitary entangler belongs to
$\mathrm{U}(2^n)$. -/
lemma seCircuit_mem_unitaryGroup {n : ℕ} {U_ent : NQuBitMatrix n}
    (hU : U_ent ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ) (D : ℕ) (θ : Fin D → LayerParams n) :
    seCircuit U_ent D θ ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ := by
  induction D with
  | zero => exact OneMemClass.one_mem _
  | succ D ih =>
    cases D with
    | zero => exact Submonoid.mul_mem _ hU (rotFwdLayer_mem_unitaryGroup _)
    | succ m => exact Submonoid.mul_mem _ (seLayer_mem_unitaryGroup _ _) (ih _)

/-- Two-layer recursion step for `seCircuit` at depth $D \ge 1$: appending layers $D$ and $D + 1$
left-multiplies $\mathbf{U}_D^{\mathrm{SE}}$ by $\mathbf{W}_{D+1}\mathbf{W}_D$. -/
lemma seCircuit_add_two_of_pos {n : ℕ} (U_ent : NQuBitMatrix n) {D : ℕ} (hD : 1 ≤ D)
    (θ : Fin (D + 2) → LayerParams n) :
    seCircuit U_ent (D + 2) θ =
      seLayer (D + 1) (θ (Fin.last (D + 1))) *
        seLayer D (θ (Fin.castSucc (Fin.last D))) *
        seCircuit U_ent D (fun i ↦ θ (Fin.castSucc (Fin.castSucc i))) := by
  rw [seCircuit_succ_of_pos U_ent (by omega : 1 ≤ D + 1) θ,
    seCircuit_succ_of_pos U_ent hD (θ ∘ Fin.castSucc), mul_assoc]
  rfl

/-- Two consecutive rotation layers $k$ and $k + 1$ form an identity pair if their parameter blocks
coincide ($\boldsymbol{\theta}^{(k)} = \boldsymbol{\theta}^{(k+1)}$). -/
def IsIdentityPair {n : ℕ} (θ₁ θ₂ : LayerParams n) : Prop :=
  θ₁ = θ₂

@[simp, grind =] lemma isIdentityPair_iff {n : ℕ} {θ₁ θ₂ : LayerParams n} :
    IsIdentityPair θ₁ θ₂ ↔ θ₁ = θ₂ := Iff.rfl

/-- Consecutive SE layers initialized as an identity pair multiply to $\mathbf{I}_{2^n}$ for every
layer index $k \in \mathbb{N}$:
$\mathbf{W}_{k+1}(\boldsymbol{\theta}_{k+1})\mathbf{W}_k(\boldsymbol{\theta}_k) =
  \mathbf{I}_{2^n}$. -/
theorem seLayer_succ_mul_seLayer_of_isIdentityPair {n : ℕ} (k : ℕ) {θ₁ θ₂ : LayerParams n}
    (h : IsIdentityPair θ₁ θ₂) :
    seLayer (k + 1) θ₂ * seLayer k θ₁ = 1 := by
  rcases h with rfl
  dsimp [seLayer]
  by_cases hk : k % 2 = 1
  · have hk1 : (k + 1) % 2 ≠ 1 := by omega
    simp [hk, hk1]
  · have hk0 : k % 2 = 0 := by omega
    have hk1 : (k + 1) % 2 = 1 := by omega
    simp [hk0, hk1]

/-! ### 5. Identity-Paired Initialization, Jitter, and Resource Counts -/

/-- Appends two new elements `φ₁` (at index `D`) and `φ₂` (at index `D + 1`) to a length-`D` tuple
`θ : Fin D → α`. -/
def appendTwoLayers {α : Type*} {D : ℕ} (θ : Fin D → α) (φ₁ φ₂ : α) : Fin (D + 2) → α :=
  Fin.snoc (Fin.snoc θ φ₁) φ₂

@[simp] lemma appendTwoLayers_castSucc_castSucc {α : Type*} {D : ℕ}
    (θ : Fin D → α) (φ₁ φ₂ : α) (i : Fin D) :
    appendTwoLayers θ φ₁ φ₂ (Fin.castSucc (Fin.castSucc i)) = θ i := by
  simp [appendTwoLayers]

@[simp] lemma appendTwoLayers_castSucc_last {α : Type*} {D : ℕ}
    (θ : Fin D → α) (φ₁ φ₂ : α) :
    appendTwoLayers θ φ₁ φ₂ (Fin.castSucc (Fin.last D)) = φ₁ := by
  simp [appendTwoLayers]

@[simp] lemma appendTwoLayers_last {α : Type*} {D : ℕ}
    (θ : Fin D → α) (φ₁ φ₂ : α) :
    appendTwoLayers θ φ₁ φ₂ (Fin.last (D + 1)) = φ₂ := by
  simp [appendTwoLayers]

/-- Identity-paired depth-$(D+2)$ parameter embedding
$\iota_D(\boldsymbol{\theta}_{\mathrm{ref}}, \boldsymbol{\theta}) =
  (\boldsymbol{\theta}^{(0)}, \dots, \boldsymbol{\theta}^{(D-1)},
   \boldsymbol{\theta}_{\mathrm{ref}}, \boldsymbol{\theta}_{\mathrm{ref}})$. -/
def identityEmbed {n D : ℕ} (θ_ref : LayerParams n) (θ : Fin D → LayerParams n) :
    Fin (D + 2) → LayerParams n :=
  appendTwoLayers θ θ_ref θ_ref

lemma identityEmbed_def {n D : ℕ} (θ_ref : LayerParams n) (θ : Fin D → LayerParams n) :
    identityEmbed θ_ref θ = appendTwoLayers θ θ_ref θ_ref := rfl

/-- Exact circuit invariance under identity-paired expansion for all $D \ge 1$:
$\mathbf{U}_{D+2}^{\mathrm{SE}}(\iota_D(\boldsymbol{\theta}_{\mathrm{ref}}, \boldsymbol{\theta}))
  = \mathbf{U}_D^{\mathrm{SE}}(\boldsymbol{\theta})$. -/
theorem seCircuit_identityEmbed {n : ℕ} (U_ent : NQuBitMatrix n) {D : ℕ} (hD : 1 ≤ D)
    (θ_ref : LayerParams n) (θ : Fin D → LayerParams n) :
    seCircuit U_ent (D + 2) (identityEmbed θ_ref θ) = seCircuit U_ent D θ := by
  rw [seCircuit_add_two_of_pos U_ent hD]
  simp only [identityEmbed, appendTwoLayers_last, appendTwoLayers_castSucc_last,
    appendTwoLayers_castSucc_castSucc]
  rw [seLayer_succ_mul_seLayer_of_isIdentityPair D rfl, one_mul]

/-- State $|\boldsymbol{\psi}_D(\boldsymbol{\theta})\rangle =
\mathbf{U}_D^{\mathrm{SE}}(\boldsymbol{\theta})|0^n\rangle$ prepared by the depth-$D$ SE circuit. -/
noncomputable def seState {n : ℕ} (U_ent : NQuBitMatrix n) (D : ℕ)
    (θ : Fin D → LayerParams n) : NQuBitState n :=
  applyMat (seCircuit U_ent D θ) (ketZero n)

lemma seState_def {n : ℕ} (U_ent : NQuBitMatrix n) (D : ℕ) (θ : Fin D → LayerParams n) :
    seState U_ent D θ = applyMat (seCircuit U_ent D θ) (ketZero n) := rfl

/-- Energy objective $E_D(\boldsymbol{\theta}) =
\langle 0^n | \mathbf{U}_D^{\mathrm{SE}}(\boldsymbol{\theta})^\dagger \mathbf{H}
\mathbf{U}_D^{\mathrm{SE}}(\boldsymbol{\theta}) | 0^n \rangle$ of the depth-$D$ SE circuit. -/
noncomputable def seEnergy {n : ℕ} (H U_ent : NQuBitMatrix n) (D : ℕ)
    (θ : Fin D → LayerParams n) : ℝ :=
  vqeEnergy H (seCircuit U_ent D θ)

lemma seEnergy_def {n : ℕ} (H U_ent : NQuBitMatrix n) (D : ℕ) (θ : Fin D → LayerParams n) :
    seEnergy H U_ent D θ = vqeEnergy H (seCircuit U_ent D θ) := rfl

/-- Exact state preservation under identity-paired expansion for all $D \ge 1$. -/
theorem seState_identityEmbed {n : ℕ} (U_ent : NQuBitMatrix n) {D : ℕ} (hD : 1 ≤ D)
    (θ_ref : LayerParams n) (θ : Fin D → LayerParams n) :
    seState U_ent (D + 2) (identityEmbed θ_ref θ) = seState U_ent D θ := by
  simp [seState, seCircuit_identityEmbed U_ent hD]

/-- Zero-shock exact energy preservation under identity-paired expansion for all $D \ge 1$:
$E_{D+2}(\hat{\boldsymbol{\theta}}, \boldsymbol{\theta}_{\mathrm{ref}},
  \boldsymbol{\theta}_{\mathrm{ref}}) = E_D(\hat{\boldsymbol{\theta}})$. -/
theorem seEnergy_identityEmbed {n : ℕ} (H U_ent : NQuBitMatrix n) {D : ℕ} (hD : 1 ≤ D)
    (θ_ref : LayerParams n) (θ : Fin D → LayerParams n) :
    seEnergy H U_ent (D + 2) (identityEmbed θ_ref θ) = seEnergy H U_ent D θ := by
  simp [seEnergy, seCircuit_identityEmbed U_ent hD]

/-- Symmetry-breaking jittered depth-$(D+2)$ initialization
$(\boldsymbol{\theta}, \boldsymbol{\theta}_{\mathrm{ref}} + \boldsymbol{\xi}^{(1)},
  \boldsymbol{\theta}_{\mathrm{ref}} + \boldsymbol{\xi}^{(2)})$. -/
def jitterExpand {n D : ℕ} (θ_ref ξ₁ ξ₂ : LayerParams n) (θ : Fin D → LayerParams n) :
    Fin (D + 2) → LayerParams n :=
  appendTwoLayers θ (θ_ref + ξ₁) (θ_ref + ξ₂)

lemma jitterExpand_def {n D : ℕ} (θ_ref ξ₁ ξ₂ : LayerParams n) (θ : Fin D → LayerParams n) :
    jitterExpand θ_ref ξ₁ ξ₂ θ = appendTwoLayers θ (θ_ref + ξ₁) (θ_ref + ξ₂) := rfl

@[simp] lemma jitterExpand_zero {n D : ℕ} (θ_ref : LayerParams n) (θ : Fin D → LayerParams n) :
    jitterExpand θ_ref 0 0 θ = identityEmbed θ_ref θ := by
  simp [jitterExpand, identityEmbed]

/-- At zero jitter ($\boldsymbol{\xi}^{(1)} = \boldsymbol{\xi}^{(2)} = \mathbf{0}$), the jittered
expansion preserves the depth-$D$ energy identically. -/
theorem seEnergy_jitterExpand_zero {n : ℕ} (H U_ent : NQuBitMatrix n) {D : ℕ} (hD : 1 ≤ D)
    (θ_ref : LayerParams n) (θ : Fin D → LayerParams n) :
    seEnergy H U_ent (D + 2) (jitterExpand θ_ref 0 0 θ) = seEnergy H U_ent D θ := by
  rw [jitterExpand_zero, seEnergy_identityEmbed H U_ent hD]

/-- Number of single-qubit rotation gates in a depth-$d$ HEA or SE circuit on $n$ qubits ($3nd$). -/
def circuitRotationGates (n d : ℕ) : ℕ := 3 * n * d

/-- Number of CNOT gates in a depth-$d$ standard HEA circuit on $n$ qubits ($nd$). -/
def heaCnotGates (n d : ℕ) : ℕ := n * d

/-- Total gate count per evaluation of a depth-$d$ standard HEA circuit on $n$ qubits ($4nd$). -/
def heaTotalGates (n d : ℕ) : ℕ := circuitRotationGates n d + heaCnotGates n d

/-- Number of CNOT gates in a depth-$d$ ($d \ge 1$) single-entangler circuit on $n$ qubits ($n$). -/
def seCnotGates (n : ℕ) : ℕ := n

/-- Total gate count per evaluation of a depth-$d$ single-entangler circuit on $n$ qubits
($3nd + n = n(3d + 1)$). -/
def seTotalGates (n d : ℕ) : ℕ := circuitRotationGates n d + seCnotGates n

/-- Closed form $4nd$ for `heaTotalGates n d` and $n(3d + 1)$ for `seTotalGates n d`. -/
theorem gate_count_identities (n d : ℕ) :
    heaTotalGates n d = 4 * n * d ∧ seTotalGates n d = n * (3 * d + 1) := by
  dsimp [heaTotalGates, seTotalGates, circuitRotationGates, heaCnotGates, seCnotGates]
  constructor <;> ring

/-- Strictly lower CNOT and total gate counts of the SE circuit relative to HEA for $n \ge 1$ and
$d \ge 2$. -/
theorem se_lt_hea_gates {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) :
    seCnotGates n < heaCnotGates n d ∧ seTotalGates n d < heaTotalGates n d := by
  obtain ⟨h1, h2⟩ := gate_count_identities n d
  rw [h1, h2]
  dsimp [seCnotGates, heaCnotGates]
  constructor <;> nlinarith

/-- Cumulative gate-weighted cost $3T \cdot 4n \cdot 5 = 60nT$ of full-depth-$5$ baseline HEA. -/
def baselineThreeStageGates (n T : ℕ) : ℕ := 3 * T * heaTotalGates n 5

/-- Cumulative gate-weighted cost $T(4n + 12n + 20n) = 36nT$ of $\{1, 3, 5\}$ naïve PDT. -/
def naivePDTThreeStageGates (n T : ℕ) : ℕ :=
  T * heaTotalGates n 1 + T * heaTotalGates n 3 + T * heaTotalGates n 5

/-- Cumulative gate-weighted cost $T(4n + 10n + 16n) = 30nT$ of $\{1, 3, 5\}$ IP-PDT. -/
def ippdtThreeStageGates (n T : ℕ) : ℕ :=
  T * seTotalGates n 1 + T * seTotalGates n 3 + T * seTotalGates n 5

/-- Exact cumulative three-stage $\{1, 3, 5\}$ gate-count identities ($60nT$, $36nT$, $30nT$). -/
theorem three_stage_cumulative_gate_counts (n T : ℕ) :
    baselineThreeStageGates n T = 60 * n * T ∧
      naivePDTThreeStageGates n T = 36 * n * T ∧
      ippdtThreeStageGates n T = 30 * n * T := by
  dsimp [baselineThreeStageGates, naivePDTThreeStageGates, ippdtThreeStageGates,
    heaTotalGates, seTotalGates, circuitRotationGates, heaCnotGates, seCnotGates]
  refine ⟨by ring, by ring, by ring⟩

end Papers.arxiv_2607_16800
