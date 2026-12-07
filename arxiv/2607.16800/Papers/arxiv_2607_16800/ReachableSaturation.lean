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

public import Papers.arxiv_2607_16800.CircuitArchitecture
import Mathlib.Topology.Order.Compact

/-! # Reachable State Saturation, Non-Normalizing Entanglers, and Continuation Monotonicity

Sections 4.1–4.2 of `arXiv:2607.16800v2`: state factorization, depth-2 saturation, strict
separation for non-normalizing entanglers and CNOT rings, and continuation energy monotonicity.

## Source correspondence (`IP-PDT_new.tex`, `arXiv:2607.16800v2`)
* Lemma 4.1 (, –):
  `reachableSet`, `seLayerWire`, `postEntanglerWire`, `state_factorization`, `reachableSet_two_eq`.
* Theorem 4.2 (, –):
  `reachableSet_eq_two_of_two_le`, `NormalizesLocalSU2`, `not_normalizesLocalSU2_cnotRing`,
  `reachableSet_one_ssubset_two_of_not_normalizesLocalSU2`, `piEightTargetState`, `swapGate`.
* Def. 4.3, Prop. 4.4, Cor. 4.5:
  `HasIdentityEmbedding`, `reachableSet_subset_add_two`, `optimalEnergy`,
  `exists_seEnergy_eq_optimalEnergy`, `optimalEnergy_add_two_le`.

## Formalization Notes
None. -/

@[expose] public section
open scoped BigOperators InnerProductSpace Matrix Real
namespace Papers.arxiv_2607_16800
open Function QuantumInformation
open Real (cos sin sqrt)
local notation "Mat2" => Matrix (Fin 2) (Fin 2) ℂ
local notation "State2" => EuclideanSpace ℂ (Fin 2)
local notation "SU2" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation:max "Bits " n:arg => Fin n → Fin 2
local notation:max "UGrp " n:arg => Matrix.unitaryGroup (Fin n → Fin 2) ℂ
local notation:max "NMat " n:arg => NQuBitMatrix n
local notation:max "LPar " n:arg => LayerParams n
local notation:max "LSub " n:arg => localSU2Subgroup n
local notation:max "tMat " F:arg => tensorProdMat F
local notation:max "tState " v:arg => tensorProdState v
local notation:max "ket " z:arg => EuclideanSpace.single z (1 : ℂ)
local notation:max "ket2 " b:arg => EuclideanSpace.single (b : Fin 2) (1 : ℂ)
local notation "s2" => ((sqrt 2 : ℂ)⁻¹)
local notation "ci" => Complex.I
local notation:max "flp " z:arg q:arg => update z q (1 - z q)
local notation:max "u0 " q:arg b:arg => update (0 : Fin _ → Fin 2) q b

/-! ### 1. Reachable State Set and Wirewise State Factorization -/
/-- The set $\mathcal{M}_D$ of depth-$D$ reachable $n$-qubit states. -/
noncomputable def reachableSet {n} (U_ent : NMat n) (D : ℕ) : Set (NQuBitState n) := Set.range
    (seState U_ent D)
lemma reachableSet_def {n} (U_ent : NMat n) (D : ℕ) : reachableSet U_ent D = Set.range (seState
    U_ent D) := rfl
@[simp] lemma mem_reachableSet_iff {n} {U_ent : NMat n} {D : ℕ} {ψ : NQuBitState n} : ψ ∈
    reachableSet U_ent D ↔ ∃ θ : Fin D → LPar n, seState U_ent D θ = ψ := Iff.rfl
lemma isNormalizedState_of_mem_reachableSet {n} {U_ent : NMat n} (hU : U_ent ∈ UGrp n) {D : ℕ} {ψ :
    NQuBitState n} : ψ ∈ reachableSet U_ent D → IsNormalizedState ψ := fun ⟨θ, h⟩ ↦ h ▸
    (seState_def U_ent D θ).symm ▸ isNormalizedState_applyMat_of_mem_unitaryGroup
    (seCircuit_mem_unitaryGroup hU D θ) (isNormalizedState_ketZero n)
/-- Single-qubit parity-alternating rotation factor $\mathbf{W}_{k,q}(\theta)$. -/
noncomputable def seLayerWire (k : ℕ) (θ : EulerAngles) : Mat2 := if k % 2 = 1 then rotInv θ else
    rotFwd θ
lemma seLayerWire_def (k) (θ) : seLayerWire k θ = if k % 2 = 1 then rotInv θ else rotFwd θ := rfl
@[simp] lemma seLayerWire_zero (k) : seLayerWire k 0 = 1 := by
  rw [seLayerWire_def]; split_ifs <;> simp
lemma seLayerWire_mem_specialUnitaryGroup (k : ℕ) (θ : EulerAngles) : seLayerWire k θ ∈ SU2 := by
  rw [seLayerWire_def]; split_ifs; exacts [rotInv_mem_specialUnitaryGroup θ,
    rotFwd_mem_specialUnitaryGroup θ]
lemma seLayer_eq_tensorProdMat {n} (k : ℕ) (θ : LPar n) : seLayer k θ = tMat (fun q ↦ seLayerWire k
    (θ q)) := by
  rw [seLayer_def]; split_ifs with hk
  · rw [rotInvLayer_def]; congr 1; funext q; simp [seLayerWire_def, hk]
  · rw [rotFwdLayer_def]; congr 1; funext q; simp [seLayerWire_def, hk]
/-- Per-qubit post-entangler product $\mathbf{V}_q = \mathbf{W}_{D-1,q}\cdots\mathbf{W}_{1,q}$. -/
noncomputable def postEntanglerWire {n} : (D : ℕ) → (Fin D → LPar n) → Fin n → Mat2
  | 0, _, _ => 1
  | 1, _, _ => 1
  | D + 2, θ, q =>
      seLayerWire (D + 1) (θ (Fin.last (D + 1)) q) * postEntanglerWire (D + 1) (θ ∘ Fin.castSucc) q
@[simp] lemma postEntanglerWire_zero {n} (θ) (q : Fin n) : postEntanglerWire 0 θ q = 1 := rfl
@[simp] lemma postEntanglerWire_one {n} (θ) (q : Fin n) : postEntanglerWire 1 θ q = 1 := rfl
@[simp] lemma postEntanglerWire_add_two {n} (D : ℕ) (θ : Fin (D + 2) → LPar n) (q : Fin n) :
    postEntanglerWire (D + 2) θ q = seLayerWire (D + 1) (θ (Fin.last (D + 1)) q) *
    postEntanglerWire (D + 1) (θ ∘ Fin.castSucc) q := rfl
lemma postEntanglerWire_mem_specialUnitaryGroup {n} : ∀ (D : ℕ) (θ : Fin D → LPar n) (q : Fin n),
    postEntanglerWire D θ q ∈ SU2
  | 0, _, _ | 1, _, _ => OneMemClass.one_mem _
  | D + 2, _, _ => Submonoid.mul_mem _ (seLayerWire_mem_specialUnitaryGroup _ _)
      (postEntanglerWire_mem_specialUnitaryGroup (D + 1) _ _)
/-- Pre/post-entangler factorization of $\mathbf{U}_D^{\mathrm{SE}}$ for $D \ge 1$. -/
theorem seCircuit_eq_tensorProd_mul_ent_mul_tensorProd {n} (U_ent : NMat n) {D : ℕ} (hD : 1 ≤ D) (θ
    : Fin D → LPar n) : seCircuit U_ent D θ = tMat (postEntanglerWire D θ) * U_ent * tMat
    (fun q ↦ rotFwd (θ ⟨0, by omega⟩ q)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hD; induction m with
  | zero => change U_ent * rotFwdLayer (θ 0) = tMat (fun q ↦ postEntanglerWire 1 θ q) * U_ent *
              tMat (fun q ↦ rotFwd (θ 0 q)); simp [rotFwdLayer_def]
  | succ m ih => rw [seCircuit_succ_of_pos U_ent (by omega : 1 ≤ m + 1) θ, ih (by omega) (θ ∘
                   Fin.castSucc), seLayer_eq_tensorProdMat, show (θ ∘ Fin.castSucc) ⟨0, by omega⟩ =
                   θ ⟨0, by omega⟩ from rfl, ← mul_assoc, ← mul_assoc, tensorProdMat_mul]; rfl
/-- State factorization ($D \ge 1$) into local $\mathrm{SU}(2)$ layers around $U_{\mathrm{ent}}$. -/
theorem state_factorization {n} (U_ent : NMat n) {D : ℕ} (hD : 1 ≤ D) {ψ : NQuBitState n} (hψ : ψ ∈
    reachableSet U_ent D) : ∃ (V r : Fin n → Mat2), (∀ q, V q ∈ SU2) ∧ (∀ q, r q ∈ SU2) ∧ ψ =
    applyMat (tMat V * U_ent * tMat r) (ketZero n) := by
  rcases hψ with ⟨θ, rfl⟩; refine ⟨postEntanglerWire D θ, fun q ↦ rotFwd (θ ⟨0, by omega⟩ q),
    postEntanglerWire_mem_specialUnitaryGroup D θ, fun _ ↦ rotFwd_mem_specialUnitaryGroup _, ?_⟩
  rw [seState_def, seCircuit_eq_tensorProd_mul_ent_mul_tensorProd U_ent hD θ]
/-- Local-unitary characterization of $\mathcal{M}_1$. -/
theorem reachableSet_one_eq {n} (U_ent : NMat n) : reachableSet U_ent 1 = {ψ | ∃ R ∈ LSub n, ψ =
    applyMat (U_ent * R) (ketZero n)} := by
  ext ψ; simp only [mem_reachableSet_iff, Set.mem_ofPred_eq, seState_def, seCircuit_one,
    ← range_rotFwdLayer_eq_localSU2Subgroup]; exact ⟨fun ⟨θ, h⟩ ↦ ⟨_, ⟨θ 0, rfl⟩, h.symm⟩, fun ⟨_,
    ⟨θ₀, rfl⟩, h⟩ ↦ ⟨fun _ ↦ θ₀, h.symm⟩⟩
/-- Local-unitary characterization of $\mathcal{M}_2$. -/
theorem reachableSet_two_eq {n} (U_ent : NMat n) : reachableSet U_ent 2 = {ψ | ∃ V ∈ LSub n, ∃ R ∈
    LSub n, ψ = applyMat (V * U_ent * R) (ketZero n)} := by
  have h2 (θ : Fin 2 → LPar n) : seCircuit U_ent 2 θ = rotInvLayer (θ 1) * U_ent * rotFwdLayer (θ
    0) := by rw [seCircuit_succ_of_pos U_ent (le_refl 1) θ, seLayer_def]; exact (mul_assoc
               (rotInvLayer (θ 1)) U_ent (rotFwdLayer (θ 0))).symm
  ext ψ; simp only [mem_reachableSet_iff, Set.mem_ofPred_eq, seState_def]; constructor
  · rintro ⟨θ, rfl⟩; rw [h2 θ]; exact ⟨_, rotInvLayer_mem_localSU2Subgroup _, _,
      rotFwdLayer_mem_localSU2Subgroup _, rfl⟩
  · rintro ⟨V, hV, R, hR, rfl⟩; rw [← range_rotInvLayer_eq_localSU2Subgroup] at hV; rw
      [← range_rotFwdLayer_eq_localSU2Subgroup] at hR; rcases hV with ⟨θ₁, rfl⟩; rcases hR with
      ⟨θ₀, rfl⟩; exact ⟨![θ₀, θ₁], by rw [h2]; rfl⟩

/-! ### 2. Reachable Set Inclusion and Depth-2 Saturation -/
/-- Reachable set inclusion $\mathcal{M}_1 \subseteq \mathcal{M}_2$. -/
theorem reachableSet_one_subset_two {n} (U_ent : NMat n) : reachableSet U_ent 1 ⊆ reachableSet
    U_ent 2 := by
  rintro ψ ⟨θ, rfl⟩; refine ⟨![θ 0, 0], ?_⟩
  rw [seState_def, seState_def, seCircuit_succ_of_pos U_ent (le_refl 1) ![θ 0, 0],
    show (![θ 0, (0 : LPar n)] : Fin 2 → LPar n) (Fin.last 1) = 0 from rfl,
    seLayer_zero, one_mul, show (![θ 0, (0 : LPar n)] ∘ Fin.castSucc) = θ by
      ext i q j; fin_cases i; rfl]
/-- Reachable set saturation for $D \ge 2$: $\mathcal{M}_D = \mathcal{M}_2$. -/
theorem reachableSet_eq_two_of_two_le {n} (U_ent : NMat n) {D : ℕ} (hD : 2 ≤ D) : reachableSet
    U_ent D = reachableSet U_ent 2 := by
  apply Set.Subset.antisymm
  · intro ψ hψ; obtain ⟨V, r, hV, hr, rfl⟩ := state_factorization U_ent (by omega : 1 ≤ D) hψ; rw
      [reachableSet_two_eq]; exact ⟨_, ⟨V, hV, rfl⟩, _, ⟨r, hr, rfl⟩, rfl⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hD; induction m with
    | zero => exact Set.Subset.rfl
    | succ m ih =>
      intro ψ hψ; obtain ⟨θ, rfl⟩ := ih (by omega) hψ; refine ⟨Fin.snoc θ 0, ?_⟩; rw [seState_def,
        seState_def, seCircuit_succ_of_pos U_ent (by omega : 1 ≤ m + 2) (Fin.snoc θ 0),
        Fin.snoc_last, seLayer_zero, one_mul, show (Fin.snoc θ (0 : LPar n) ∘ Fin.castSucc) = θ by
        ext i; simp]

/-! ### 3. Non-Normalizing Entanglers and Strict Depth-1 vs. Depth-2 Separation -/
/-- Matrix $\mathbf{U}_{\mathrm{ent}}$ normalizes $\mathcal{L} = \mathrm{SU}(2)^{\otimes n}$. -/
def NormalizesLocalSU2 {n} (U_ent : NMat n) : Prop := ∀ L ∈ LSub n, U_entᴴ * L * U_ent ∈ LSub n
@[simp] lemma normalizesLocalSU2_iff {n} {U_ent : NMat n} : NormalizesLocalSU2 U_ent ↔ ∀ L ∈ LSub
    n, U_entᴴ * L * U_ent ∈ LSub n := Iff.rfl
/-- Unitary normalizers of $\mathcal{L}$ satisfy $\mathcal{M}_1 = \mathcal{M}_2$. -/
theorem reachableSet_one_eq_two_of_normalizesLocalSU2 {n} {U_ent : NMat n} (hU : U_ent ∈ UGrp n)
    (hNorm : NormalizesLocalSU2 U_ent) : reachableSet U_ent 1 = reachableSet U_ent 2 := by
  have hUU' : U_ent * U_entᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU; refine Set.Subset.antisymm
    (reachableSet_one_subset_two U_ent) ?_; rw [reachableSet_one_eq, reachableSet_two_eq]; rintro _
    ⟨V, hV, R, hR, rfl⟩; refine ⟨(U_entᴴ * V * U_ent) * R, mul_mem_localSU2Subgroup (hNorm V hV)
    hR, ?_⟩
  rw [← mul_assoc, show U_ent * (U_entᴴ * V * U_ent) = V * U_ent by
    rw [← mul_assoc, ← mul_assoc, hUU', one_mul]]
private lemma fin2_ext {α : Type*} {x y : Fin 2 → α} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption
private lemma fin_two_cases (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
private lemma one_sub_ne_self (b : Fin 2) : 1 - b ≠ b := by fin_cases b <;> decide
private lemma self_ne_one_sub (b : Fin 2) : b ≠ 1 - b := (one_sub_ne_self b).symm
private lemma s2_sq_ne : s2 * s2 ≠ 0 :=
  have h : (sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  mul_ne_zero (inv_ne_zero h) (inv_ne_zero h)
private lemma am_apply {n} (M : NMat n) (ψ x) : (applyMat M ψ).ofLp x = ∑ y, M x y * ψ.ofLp y :=
    rfl
private lemma am_single {n} (M : NMat n) (z x) : (applyMat M (ket z)).ofLp x = M x z := by simp
    [am_apply, PiLp.single_apply]
private lemma am_smul {n} (c : ℂ) (M : NMat n) (ψ) : applyMat M (c • ψ) = c • applyMat M ψ :=
    map_smul (Matrix.toEuclideanLin M) c ψ
private lemma am_add {n} (M : NMat n) (ψ φ) : applyMat M (ψ + φ) = applyMat M ψ + applyMat M φ :=
    map_add (Matrix.toEuclideanLin M) ψ φ
private lemma am_sub_smul {n} (a b : ℂ) (A B : NMat n) (ψ) : applyMat (a • A - b • B) ψ = a •
    applyMat A ψ - b • applyMat B ψ := by
  ext x; simp [am_apply, Matrix.sub_apply, Matrix.smul_apply, sub_mul, mul_assoc, ← Finset.mul_sum,
    Finset.sum_sub_distrib]
private lemma cs_pi4 : cos (π / 4) = (sqrt 2)⁻¹ ∧ sin (π / 4) = (sqrt 2)⁻¹ := by
  have h : sqrt 2 / 2 = (sqrt 2)⁻¹ :=
    (by field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]; norm_num); exact
    ⟨Real.cos_pi_div_four.trans h, Real.sin_pi_div_four.trans h⟩
private lemma eq_flp_of_ne {n} {x z : Bits n} {q : Fin n} (hxq : x q ≠ z q) (hall : ∀ r, r ≠ q → x
    r = z r) : x = flp z q := funext fun r ↦ if hr : r = q then by
    subst hr; rcases fin_two_cases (x r) with h1 | h1 <;> rcases fin_two_cases (z r) with h2 | h2
      <;> simp_all
  else by simp [hr, hall r hr]
private noncomputable def wg {n} (p : Fin n) (G : Mat2) : NMat n := tMat (fun q ↦ if q = p then G
    else 1)
private lemma wg_one {n} (p : Fin n) : wg p 1 = 1 := by unfold wg; simp
private lemma wg_mul {n} (p : Fin n) (G₁ G₂ : Mat2) : wg p G₁ * wg p G₂ = wg p (G₁ * G₂) := by
  unfold wg; rw [tensorProdMat_mul]; congr 1; funext q; split_ifs <;> simp
private lemma wg_mem {n} (p : Fin n) {G : Mat2} (hG : G ∈ SU2) : wg p G ∈ LSub n := ⟨fun q ↦ if q =
    p then G else 1, fun q ↦ by
    dsimp; split_ifs; exacts [hG, OneMemClass.one_mem _], rfl⟩
private lemma wg_apply {n} (p : Fin n) (G : Mat2) (x y : Bits n) : wg p G x y = if ∀ q, q ≠ p → x q
    = y q then G (x p) (y p) else 0 := by
  unfold wg; rw [tensorProdMat_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ p)]; simp only
    [↓reduceIte]; split_ifs with hall
  · rw [Finset.prod_eq_one fun q hq ↦ by
      simp only [Finset.ne_of_mem_erase hq, ↓reduceIte]; rw [hall q (Finset.ne_of_mem_erase hq)];
        exact Matrix.one_apply_eq _, mul_one]
  · push Not at hall; obtain ⟨q, hqp, hxq⟩ := hall; rw [Finset.prod_eq_zero (Finset.mem_erase.mpr
      ⟨hqp, Finset.mem_univ q⟩) (by simp [hqp, hxq]), mul_zero]
private lemma wg_u0 {n} (p : Fin n) (G : Mat2) (a b : Fin 2) : wg p G (u0 p a) (u0 p b) = G a b :=
    by
  rw [wg_apply, update_self, update_self]; split_ifs with h; exacts
    [rfl, absurd (fun q hq ↦ by simp [hq]) h]
private lemma wg_sub_smul {n} (p : Fin n) (a b : ℂ) (G : Mat2) : wg p (a • 1 - b • G) = a • 1 - b •
    wg p G := by
  ext x y; rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, ← wg_one p]; simp only
    [wg_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> ring
private lemma ket_eq_tState {n} (z : Bits n) : ket z = tState (fun q ↦ ket2 (z q)) := by
  ext x; rw [tensorProdState_apply]; by_cases hx : x = z
  · subst hx; simp
  · obtain ⟨q, hq⟩ := Function.ne_iff.mp hx; rw [show (ket z).ofLp x = 0 by simp [hx],
      Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])]
private lemma am_wg_ket {n} (p : Fin n) (G : Mat2) (z : Bits n) : applyMat (wg p G) (ket z) = G 0
    (z p) • ket (update z p 0) + G 1 (z p) • ket (update z p 1) := by
  ext x; rw [am_single, wg_apply]; split_ifs with hall
  · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, PiLp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    have hx (b : Fin 2) : (x = update z p b) ↔ x p = b :=
      ⟨fun h ↦ by simpa using congr_fun h p, fun h ↦ funext fun r ↦
        if hr : r = p then by subst hr; simpa using h else by simp [hr, hall r hr]⟩
    simp only [hx 0, hx 1]; rcases fin_two_cases (x p) with h | h <;> simp [h]
  · push Not at hall; obtain ⟨r, hr, hxr⟩ := hall
    have hne (b : Fin 2) : x ≠ update z p b := fun h ↦ hxr (by simpa [hr] using congr_fun h r)
    simp [hne 0, hne 1]
private lemma su2_trans_ket2 {w : State2} (hw : IsNormalizedState w) : ∃ U ∈ SU2,
    Matrix.toEuclideanLin U (ket2 0) = w := by
  have hc : starRingEnd ℂ (w.ofLp 0) * w.ofLp 0 + starRingEnd ℂ (w.ofLp 1) * w.ofLp 1 = 1 := by
    have h1 := hw.norm_sq_eq_one; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1; rw
      [Complex.conj_mul', Complex.conj_mul']; exact_mod_cast h1
  let U : Mat2 := !![w.ofLp 0, -star (w.ofLp 1); w.ofLp 1, star (w.ofLp 0)]; refine ⟨U,
    ⟨Matrix.mem_unitaryGroup_iff'.mpr ?_, ?_⟩, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two, mul_comm,
      add_comm, show w.ofLp 0 * starRingEnd ℂ (w.ofLp 0) + w.ofLp 1 * starRingEnd ℂ (w.ofLp 1) = 1
      by linear_combination hc]
  · change U.det = 1; rw [Matrix.det_fin_two]; simpa [U, Complex.star_def, mul_comm] using hc
  · ext i; fin_cases i <;> simp [U, Matrix.toLpLin_apply]
private lemma mem_img_LSub {n} {ψ : NQuBitState n} : (∃ R ∈ LSub n, ψ = applyMat R (ketZero n)) ↔ ∃
    v : Fin n → State2, (∀ q, IsNormalizedState (v q)) ∧ ψ = tState v := by
  constructor
  · rintro ⟨R, ⟨U, hU, rfl⟩, rfl⟩; refine ⟨fun q ↦ Matrix.toEuclideanLin (U q) (ket2 0), fun q ↦
      ?_, by rw [ketZero_eq_tensorProdState, applyMat_tensorProdMat_tensorProdState]⟩; rw
      [isNormalizedState_iff]
    have hsq : ‖Matrix.toEuclideanLin (U q) (ket2 0)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simpa [Matrix.toLpLin_apply] using
        specialUnitaryGroup_norm_sq_add_norm_sq (hU q)
    nlinarith [norm_nonneg (Matrix.toEuclideanLin (U q) (ket2 0))]
  · rintro ⟨v, hv, rfl⟩; choose U hU hUv using fun q ↦ su2_trans_ket2 (hv q); refine ⟨tMat U, ⟨U,
      hU, rfl⟩, ?_⟩; rw [ketZero_eq_tensorProdState, applyMat_tensorProdMat_tensorProdState]; congr
      1; funext q; exact (hUv q).symm
private lemma exists_sup_pair {n} (z : Bits n) (r : Fin n) : ∃ v : Fin n → State2, (∀ j,
    IsNormalizedState (v j)) ∧ tState v = s2 • (ket z + ket (flp z r)) := by
  obtain ⟨Rz, hRz, hket⟩ := (mem_img_LSub (ψ := ket z)).mpr
    ⟨fun q ↦ ket2 (z q), fun _ ↦ by simp, ket_eq_tState z⟩
  let G : Mat2 := rotY (if z r = 0 then π / 2 else -(π / 2)); obtain ⟨v, hv, htv⟩ := (mem_img_LSub
    (ψ := applyMat (wg r G * Rz) (ketZero n))).mp ⟨_, mul_mem_localSU2Subgroup (wg_mem r
    (rotY_mem_specialUnitaryGroup _)) hRz, rfl⟩; refine ⟨v, hv, htv.symm.trans ?_⟩; have hcs :=
    cs_pi4; rw [applyMat_mul, ← hket, am_wg_ket]; rcases fin_two_cases (z r) with hz0 | hz1
  · rw [show update z r 0 = z by rw [← hz0, update_eq_self],
      show flp z r = update z r 1 by simp [hz0], smul_add]
    simp [G, hz0, show π / 2 / 2 = π / 4 by ring, hcs.1, hcs.2]
  · rw [show update z r 1 = z by rw [← hz1, update_eq_self],
      show flp z r = update z r 0 by simp [hz1], add_comm (ket z), smul_add]
    simp [G, hz1, show -(π / 2) / 2 = -(π / 4) by ring, hcs.1, hcs.2]
private lemma tState_swap {n} (v : Fin n → State2) (x y : Bits n) (q : Fin n) : (tState v).ofLp x *
    (tState v).ofLp y = (tState v).ofLp (update x q (y q)) * (tState v).ofLp (update y q (x q)) :=
    by
  simp only [tensorProdState_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun r _ ↦
    if hr : r = q then by subst hr; simp [mul_comm] else by simp [hr]
private lemma eq_u0_of_flip {n} {g : (Bits n) → ℂ} (q : Fin n) (hflip : ∀ r, r ≠ q → ∀ u, g u = g
    (flp u r)) (z : Bits n) : g z = g (u0 q (z q)) := by
  suffices hS : ∀ (S : Finset (Fin n)), q ∉ S → ∀ u : Bits n,
      g u = g (fun r ↦ if r ∈ S then 0 else u r) by
    refine (hS (Finset.univ.erase q) (Finset.notMem_erase q _) z).trans ?_; congr 1; ext r;
      by_cases hr : r = q <;> simp [hr]
  intro S hqS; induction S using Finset.induction with
  | empty => intro u; simp
  | @insert r S hrS ih =>
    intro u; have hrq : r ≠ q := fun h ↦ hqS (h ▸ Finset.mem_insert_self r S)
    have hqS' : q ∉ S := fun h ↦ hqS (Finset.mem_insert_of_mem h); rcases fin_two_cases (u r) with
      hu0 | hu1
    · rw [ih hqS' u]; congr 1; ext j; by_cases hj : j = r <;> simp [hj, hrS, hu0]
    · rw [hflip r hrq u, ih hqS']; congr 1; ext j; by_cases hj : j = r <;> simp [hj, hrS, hu1]
private lemma pauliRot_mem_su2 {B : Mat2} (hB_herm : B.IsHermitian) (hB_sq : B * B = 1) (hB_tr :
    B.trace = 0) (θ : ℝ) : pauliRot B θ ∈ SU2 := by
  refine ⟨pauliRot_mem_unitaryGroup hB_herm hB_sq θ, ?_⟩; change (pauliRot B θ).det = 1
  have htr : B 0 0 + B 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using hB_tr
  have hsq0 : B 0 0 * B 0 0 + B 0 1 * B 1 0 = 1 :=
    (by simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hB_sq 0) 0)
  have hcs : (cos (θ / 2) : ℂ) ^ 2 + (sin (θ / 2) : ℂ) ^ 2 = 1 :=
    (by exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)); rw [pauliRot_def, Matrix.det_fin_two]; simp
    only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne
    (by decide : (0 : Fin 2) ≠ 1), Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul,
    mul_one, mul_zero, zero_sub]; linear_combination hcs + (sin (θ / 2) : ℂ) ^ 2 * hsq0 - (ci *
    (cos (θ / 2) : ℂ) * (sin (θ / 2) : ℂ) + (sin (θ / 2) : ℂ) ^ 2 * B 0 0) * htr + (sin (θ / 2) :
    ℂ) ^ 2 * (B 0 0 * B 1 1 - B 0 1 * B 1 0) * Complex.I_sq
private lemma herm_inv_or_diag {n} {H : NMat n} (hH_herm : Hᴴ = H) (hH_sq : H * H = 1)
    (hswap12 : ∀ (v : Fin n → State2), (∀ q, IsNormalizedState (v q)) → ∀ x y q,
      let ψ := tState v; let φ := applyMat H ψ;
      let x' := update x q (y q); let y' := update y q (x q);
      (ψ.ofLp x * φ.ofLp y + φ.ofLp x * ψ.ofLp y = ψ.ofLp x' * φ.ofLp y' + φ.ofLp x' * ψ.ofLp y') ∧
      (φ.ofLp x * φ.ofLp y = φ.ofLp x' * φ.ofLp y')) :
    (∃ (q₀ : Fin n) (B : Mat2), H = wg q₀ B ∧ B.IsHermitian ∧ B * B = 1 ∧ B.trace = 0) ∨
      (∀ x z, x ≠ z → H x z = 0) := by
  have hH_dist2 (x z) (q₁ q₂ : Fin n) (hq12 : q₁ ≠ q₂) (hx1 : x q₁ ≠ z q₁) (hx2 : x q₂ ≠ z q₂) : H
    x z = 0 := by simpa [← ket_eq_tState z, am_single, PiLp.single_apply, show x ≠ z from fun h ↦
                    hx1 (congr_fun h q₁), show update x q₁ (z q₁) ≠ z from fun h ↦ hx2
                    (by simpa [hq12.symm] using congr_fun h q₂), show update z q₁ (x q₁) ≠ z from
                    fun h ↦ hx1 (by simpa using congr_fun h q₁)] using
                    (hswap12 (fun r ↦ ket2 (z r)) (fun _ ↦ by simp) x z q₁).1
  have hH_excl (z) (q₁ q₂ : Fin n) (hq12 : q₁ ≠ q₂) : H (flp z q₁) z * H (flp z q₂) z = 0 := by
    simpa only [← ket_eq_tState z, am_single, hH_dist2 (update (flp z q₂) q₁ ((flp z q₁) q₁)) z q₁
      q₂ hq12 (by simp [one_sub_ne_self]) (by simp [hq12.symm, one_sub_ne_self]), mul_zero] using
      (hswap12 (fun r ↦ ket2 (z r)) (fun _ ↦ by simp) (flp z q₁) (flp z q₂) q₁).2
  have hpair (q r : Fin n) (hrq : r ≠ q) (z) :
      let z' := flp z r; let x := flp z q; let y' := flp z' q;
      H x z = H y' z' ∧ H x z * (H z' z + H z' z') = (H z z + H z z') * H y' z' := by
    let z' := flp z r; let x := flp z q; let y' := flp z' q; obtain ⟨v, hv, htv⟩ := exists_sup_pair
      z r; obtain ⟨h1, h2⟩ := hswap12 v hv x z' q
    have hψ (w) : (tState v).ofLp w = s2 * ((if w = z then 1 else 0) + (if w = z' then 1 else 0))
      := by dsimp only [z']; rw [htv]; simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply,
              Pi.add_apply, PiLp.single_apply, smul_eq_mul]
    have hφ (w) : (applyMat H (tState v)).ofLp w = s2 * (H w z + H w z') :=
      (by dsimp only [z']; rw [htv, am_smul, am_add]; simp [am_single]; ring)
    have hne (u u' : Bits n) (i) (hi : u i ≠ u' i) : u ≠ u' := fun h ↦ hi (congr_fun h i)
    have hx' : update x q (z' q) = z := by ext j; by_cases hj : j = q <;> simp [x, z', hj,
      hrq.symm]
    have hy' : update z' q (x q) = y' := by simp [y', x, z', hrq.symm]
    have hHxz' : H x z' = 0 := hH_dist2 x z' q r hrq.symm
      (by simp [x, z', hrq.symm, one_sub_ne_self]) (by simp [x, z', hrq, self_ne_one_sub])
    have hHy'z : H y' z = 0 := hH_dist2 y' z q r hrq.symm
      (by simp [y', z', hrq.symm, one_sub_ne_self]) (by simp [y', hrq, z', one_sub_ne_self]); rw
      [hx', hy', hψ x, hψ z', hψ z, hψ y', hφ x, hφ y'] at h1; simp only [hne x z q
      (by simp [x, one_sub_ne_self]), hne x z' q (by simp [x, z', hrq.symm, one_sub_ne_self]), hne
      z z' r (by simp [z', self_ne_one_sub]), (hne z z' r (by simp [z', self_ne_one_sub])).symm,
      hne y' z q (by simp [y', z', hrq.symm, one_sub_ne_self]), hne y' z' q
      (by simp [y', one_sub_ne_self]), ↓reduceIte, add_zero, zero_add, zero_mul, mul_zero, hHxz',
      hHy'z] at h1; rw [hx', hy', hφ x, hφ z', hφ z, hφ y', hHxz', hHy'z, add_zero, zero_add] at h2
    exact ⟨mul_left_cancel₀ s2_sq_ne (by linear_combination h1), mul_left_cancel₀ s2_sq_ne
      (by linear_combination h2)⟩
  have hH_1flip (q z) : H (flp z q) z = H (u0 q (1 - z q)) (u0 q (z q)) := by
    simpa [update_idem] using eq_u0_of_flip (g := fun u ↦ H (flp u q) u) q (fun r hr u ↦ (hpair q r
      hr u).1) z
  by_cases hoff : ∃ (q₀ : Fin n) (c : Fin 2), H (u0 q₀ (1 - c)) (u0 q₀ c) ≠ 0
  · obtain ⟨q₀, c, hc_ne⟩ := hoff
    have hhc (u v : Bits n) (h : H u v ≠ 0) : H v u ≠ 0 :=
      (by rw [← hH_herm, Matrix.conjTranspose_apply]; exact star_ne_zero.mpr h)
    have hβ_ne (b : Fin 2) : H (u0 q₀ (1 - b)) (u0 q₀ b) ≠ 0 := by
      rcases fin_two_cases b with rfl | rfl <;> rcases fin_two_cases c with rfl | rfl
      exacts [hc_ne, hhc _ _ hc_ne, hhc _ _ hc_ne, hc_ne]
    have hr0 (r) (hr : r ≠ q₀) (z) : H (flp z r) z = 0 := (mul_eq_zero.mp (hH_excl z q₀ r
      hr.symm)).resolve_left (by rw [hH_1flip]; exact hβ_ne _)
    have hoff_out (x z) : (∃ r, r ≠ q₀ ∧ x r ≠ z r) → H x z = 0 := by
      rintro ⟨r, hr, hxr⟩; by_cases hxq : x q₀ = z q₀
      · by_cases hall : ∀ j, j ≠ r → x j = z j
        · rw [eq_flp_of_ne hxr hall]; exact hr0 r hr z
        · push Not at hall; obtain ⟨j, hjr, hxj⟩ := hall; exact hH_dist2 x z r j hjr.symm hxr hxj
      · exact hH_dist2 x z q₀ r hr.symm hxq hxr
    have hdiag_q₀ : ∀ z, H z z = H (u0 q₀ (z q₀)) (u0 q₀ (z q₀)) :=
      eq_u0_of_flip (g := fun u ↦ H u u) q₀ fun r hr z ↦ by
        obtain ⟨hfl, hpr⟩ := hpair q₀ r hr z; have h3 := hr0 r hr z; rw [h3, show H z (flp z r) = 0
          by rw [← hH_herm, Matrix.conjTranspose_apply, h3, star_zero],
          zero_add, add_zero, ← hfl] at hpr
        exact (mul_left_cancel₀ (show H (flp z q₀) z ≠ 0 by rw [hH_1flip]; exact hβ_ne _)
          (by linear_combination hpr)).symm
    let B : Mat2 := Matrix.of fun a b ↦ H (u0 q₀ a) (u0 q₀ b)
    have hHB : H = wg q₀ B := by
      ext x z; rw [wg_apply]; split_ifs with hall
      · by_cases hxq : x q₀ = z q₀
        · have hxz : x = z := funext fun r ↦ if hr : r = q₀ then hr ▸ hxq else hall r hr; subst
            hxz; exact hdiag_q₀ x
        · rw [eq_flp_of_ne hxq hall]; dsimp [B]; rw [update_self]; exact hH_1flip q₀ z
      · push Not at hall; exact hoff_out x z hall
    have hB_herm : B.IsHermitian := by ext a b; simpa [B, Matrix.conjTranspose_apply] using
                                         congr_fun (congr_fun hH_herm (u0 q₀ a)) (u0 q₀ b)
    have hB_sq : B * B = 1 := Matrix.ext fun a b ↦ by
      simpa [wg_u0] using congr_fun (congr_fun (show wg q₀ (B * B) = wg q₀ 1 by
        rw [← wg_mul, ← hHB, hH_sq, wg_one]) (u0 q₀ a)) (u0 q₀ b)
    exact Or.inl ⟨q₀, B, hHB, hB_herm, hB_sq, mul_left_cancel₀ (show B 1 0 ≠ 0 from hβ_ne 0)
      (by have h10 : B 1 0 * B 0 0 + B 1 1 * B 1 0 = 0 := by
            simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hB_sq 1) 0
          simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply]; linear_combination h10)⟩
  · push Not at hoff; refine Or.inr fun x z hxz ↦ ?_; obtain ⟨q, hxq⟩ := Function.ne_iff.mp hxz;
      by_cases hall : ∀ r, r ≠ q → x r = z r
    · rw [eq_flp_of_ne hxq hall, hH_1flip]; exact hoff q (z q)
    · push Not at hall; obtain ⟨r, hrq, hxr⟩ := hall; exact hH_dist2 x z q r hrq.symm hxq hxr
private lemma conj_pauli_or_diag {n} {U_ent : NMat n} (hU : U_ent ∈ UGrp n) (p : Fin n) {σ : Mat2}
    (hσ_herm : σ.IsHermitian) (hσ_sq : σ * σ = 1) (hσ_tr : σ.trace = 0) (hProd : ∀ L ∈ LSub n, ∀ v
    : Fin n → State2, (∀ q, IsNormalizedState (v q)) → ∃ w, applyMat (U_entᴴ * L * U_ent) (tState
    v) = tState w) : (∀ θ, U_entᴴ * wg p (pauliRot σ θ) * U_ent ∈ LSub n) ∨ ((∀ x z, x ≠ z →
    (U_entᴴ * wg p σ * U_ent) x z = 0) ∧ (U_entᴴ * wg p σ * U_ent) 0 0 ≠ 0) := by
  have ⟨hUU, hUU'⟩ : U_entᴴ * U_ent = 1 ∧ U_ent * U_entᴴ = 1 := ⟨Matrix.mem_unitaryGroup_iff'.mp
    hU, Matrix.mem_unitaryGroup_iff.mp hU⟩; let H : NMat n := U_entᴴ * wg p σ * U_ent
  have hM_lin (α : ℝ) : U_entᴴ * wg p (pauliRot σ α) * U_ent = (cos (α / 2) : ℂ) • 1 - (ci * (sin
    (α / 2) : ℂ)) • H := by
    rw [pauliRot_def, wg_sub_smul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
  have hH_herm : Hᴴ = H := by
    dsimp [H]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, show (wg p σ)ᴴ = wg p σ by
        unfold wg; rw [tensorProdMat_conjTranspose]; congr 1; funext q; split_ifs <;> simp
          [hσ_herm.eq], mul_assoc]
  have hH_sq : H * H = 1 := by
    dsimp [H]; simp only [mul_assoc]; rw [← mul_assoc U_ent U_entᴴ, hUU', one_mul, ← mul_assoc (wg
      p σ), wg_mul, hσ_sq, wg_one, one_mul, hUU]
  have hPr (θ) := hProd _ (wg_mem p (pauliRot_mem_su2 hσ_herm hσ_sq hσ_tr θ))
  rcases herm_inv_or_diag hH_herm hH_sq (fun v hv x y q ↦ by
      obtain ⟨w₁, hw₁⟩ := hPr (π / 2) v hv; obtain ⟨w₂, hw₂⟩ := hPr (-π / 2) v hv
      have hc4 := cs_pi4; let ψ := tState v; let φ := applyMat H ψ
      have hp (α) {w : Fin n → State2} (hw : applyMat (U_entᴴ * wg p (pauliRot σ α) * U_ent) ψ =
        tState w) (u) : (tState w).ofLp u = (cos (α / 2) : ℂ) * ψ.ofLp u - ci * (sin (α / 2) : ℂ) *
        φ.ofLp u := by rw [← hw, hM_lin, am_sub_smul, applyMat_one]; rfl
      let x' := update x q (y q); let y' := update y q (x q)
      have hsw_s (s : ℂ) {w : Fin n → State2} (hw_u : ∀ u, (tState w).ofLp u = s2 * (ψ.ofLp u + s *
        φ.ofLp u)) : (ψ.ofLp x + s * φ.ofLp x) * (ψ.ofLp y + s * φ.ofLp y) = (ψ.ofLp x' + s *
        φ.ofLp x') * (ψ.ofLp y' + s * φ.ofLp y') := mul_left_cancel₀ s2_sq_ne
        (by have h := tState_swap w x y q; simp only [hw_u] at h; linear_combination h)
      have hs1 := hsw_s (-ci) fun u ↦ by
        rw [hp _ hw₁ u, show π / 2 / 2 = π / 4 by ring, hc4.1, hc4.2, Complex.ofReal_inv]; ring
      have hs2' := hsw_s ci fun u ↦ by
        rw [hp _ hw₂ u, show -π / 2 / 2 = -(π / 4) by ring, Real.cos_neg, Real.sin_neg, hc4.1,
          hc4.2, Complex.ofReal_neg, Complex.ofReal_inv]; ring
      exact ⟨mul_left_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero)
        (by linear_combination hs2' - hs1), mul_left_cancel₀ (two_ne_zero' ℂ) (by
        linear_combination 2 * tState_swap v x y q - hs1 - hs2' +
                2 * (φ.ofLp x * φ.ofLp y - φ.ofLp x' * φ.ofLp y') * Complex.I_sq)⟩) with
    ⟨q₀, B, hHB, hB_herm, hB_sq, hB_tr⟩ | hd
  · refine Or.inl fun θ ↦ ?_; rw [hM_lin θ, hHB, ← wg_sub_smul, ← pauliRot_def]; exact wg_mem q₀
      (pauliRot_mem_su2 hB_herm hB_sq hB_tr θ)
  · refine Or.inr ⟨hd, fun h0 ↦ ?_⟩; change H 0 0 = 0 at h0; have hz := congr_fun (congr_fun hH_sq
      0) 0; rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single 0
      (fun y _ hy ↦ by rw [hd 0 y hy.symm, zero_mul]) (fun h ↦ absurd (Finset.mem_univ 0) h), h0,
      zero_mul] at hz; exact zero_ne_one hz
/-- Strict inclusion $\mathcal{M}_1 \subsetneq \mathcal{M}_2$ for non-normalizing entanglers. -/
theorem reachableSet_one_ssubset_two_of_not_normalizesLocalSU2 {n} {U_ent : NMat n} (hU : U_ent ∈
    UGrp n) (hNotNorm : ¬ NormalizesLocalSU2 U_ent) : reachableSet U_ent 1 ⊂ reachableSet U_ent 2
    := by
  rw [Set.ssubset_iff_subset_ne]; refine ⟨reachableSet_one_subset_two U_ent, fun hEq ↦ hNotNorm ?_⟩
  have ⟨hUU, hUU'⟩ : U_entᴴ * U_ent = 1 ∧ U_ent * U_entᴴ = 1 := ⟨Matrix.mem_unitaryGroup_iff'.mp
    hU, Matrix.mem_unitaryGroup_iff.mp hU⟩
  have hProd (L) (hL : L ∈ LSub n) (v : Fin n → State2) (hv : ∀ q, IsNormalizedState (v q)) : ∃ w,
    applyMat (U_entᴴ * L * U_ent) (tState v) = tState w := by
    obtain ⟨R, hR, hvR⟩ := mem_img_LSub.mpr ⟨v, hv, rfl⟩
    have hmem2 : applyMat (L * U_ent * R) (ketZero n) ∈ reachableSet U_ent 2 :=
      (by rw [reachableSet_two_eq]; exact ⟨L, hL, R, hR, rfl⟩); rw [← hEq, reachableSet_one_eq]
      at hmem2; rcases hmem2 with ⟨R', hR', hR'eq⟩; obtain ⟨w, _, hw⟩ := mem_img_LSub.mp ⟨R', hR',
      rfl⟩; exact ⟨w, by rw [hvR, ← applyMat_mul,
      show (U_entᴴ * L * U_ent) * R = U_entᴴ * (L * U_ent * R) by simp only [mul_assoc],
      applyMat_mul, hR'eq, ← applyMat_mul, ← mul_assoc, hUU, one_mul, hw]⟩
  have hconj_mul (A B : NMat n) : U_entᴴ * (A * B) * U_ent = (U_entᴴ * A * U_ent) * (U_entᴴ * B *
    U_ent) := by simp only [mul_assoc]; rw [← mul_assoc U_ent U_entᴴ, hUU', one_mul]
  have hFwd_wire (p φ) : U_entᴴ * wg p (rotFwd φ) * U_ent ∈ LSub n := by
    let cw (G : Mat2) : Prop := U_entᴴ * wg p G * U_ent ∈ LSub n
    have hMul3 {G₁ G₂ G₃ : Mat2} (h1 : cw G₁) (h2 : cw G₂) (h3 : cw G₃) : cw (G₁ * G₂ * G₃) := by
      dsimp only [cw]; rw [← wg_mul, ← wg_mul, hconj_mul, hconj_mul]; exact
        mul_mem_localSU2Subgroup (mul_mem_localSU2Subgroup h1 h2) h3
    have hNotBoth {σ τ : Mat2} (hστ : σ * τ + τ * σ = 0) (hd1 : (∀ x z, x ≠ z → (U_entᴴ * wg p σ *
      U_ent) x z = 0) ∧ (U_entᴴ * wg p σ * U_ent) 0 0 ≠ 0) (hd2 : (∀ x z, x ≠ z → (U_entᴴ * wg p τ
      * U_ent) x z = 0) ∧ (U_entᴴ * wg p τ * U_ent) 0 0 ≠ 0) : False := by
      have hsum : (U_entᴴ * wg p σ * U_ent) * (U_entᴴ * wg p τ * U_ent) + (U_entᴴ * wg p τ * U_ent)
        * (U_entᴴ * wg p σ * U_ent) = 0 := by
        rw [← hconj_mul, ← hconj_mul, wg_mul, wg_mul, (neg_eq_of_add_eq_zero_left hστ).symm, (by
          simpa using wg_sub_smul p 0 1 (τ * σ) : wg p (-(τ * σ)) = -wg p (τ * σ)),
          Matrix.mul_neg, Matrix.neg_mul, neg_add_cancel]
      have h00 := congr_fun (congr_fun hsum 0) 0; rw [Matrix.add_apply, Matrix.zero_apply,
        Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single 0
        (fun y _ hy ↦ by rw [hd1.1 0 y hy.symm, zero_mul]) (fun h ↦ absurd (Finset.mem_univ 0) h),
        Finset.sum_eq_single 0 (fun y _ hy ↦ by rw [hd2.1 0 y hy.symm, zero_mul]) (fun h ↦ absurd
        (Finset.mem_univ 0) h)] at h00; exact mul_ne_zero (mul_ne_zero two_ne_zero hd1.2) hd2.2
        (by linear_combination h00)
    have hXY (hRX : ∀ θ, cw (rotX θ)) (hRY : ∀ θ, cw (rotY θ)) : cw (rotFwd φ) := by
      have hRZ (θ) : cw (rotZ θ) := by
        rw [← neg_neg θ, ← rotX_neg_pi_div_two_mul_rotY_mul_rotX_pi_div_two]; exact hMul3 (hRX _)
          (hRY _) (hRX _)
      rw [rotFwd_def]; exact hMul3 (hRY _) (hRZ _) (hRX _)
    have hZo := conj_pauli_or_diag hU p pauliZ_isHermitian pauliZ_mul_self pauliZ_trace hProd
    rcases conj_pauli_or_diag hU p pauliX_isHermitian pauliX_mul_self pauliX_trace hProd with
        hX | hdX <;>
      rcases conj_pauli_or_diag hU p pauliY_isHermitian pauliY_mul_self pauliY_trace hProd with
        hY | hdY
    · exact hXY (fun θ ↦ rotX_def θ ▸ hX θ) (fun θ ↦ rotY_def θ ▸ hY θ)
    · rcases hZo with hZ | hdZ
      · exact hXY (fun θ ↦ rotX_def θ ▸ hX θ) fun θ ↦
          rotX_neg_pi_div_two_mul_rotZ_mul_rotX_pi_div_two θ ▸
            hMul3 (rotX_def _ ▸ hX _) (rotZ_def _ ▸ hZ _) (rotX_def _ ▸ hX _)
      · exact (hNotBoth pauliY_mul_pauliZ_add_pauliZ_mul_pauliY hdY hdZ).elim
    · rcases hZo with hZ | hdZ
      · exact hXY (fun θ ↦ rotZ_neg_pi_div_two_mul_rotY_mul_rotZ_pi_div_two θ ▸ hMul3 (rotZ_def _ ▸
          hZ _) (rotY_def _ ▸ hY _) (rotZ_def _ ▸ hZ _)) (fun θ ↦ rotY_def θ ▸ hY θ)
      · exact (hNotBoth pauliZ_mul_pauliX_add_pauliX_mul_pauliZ hdZ hdX).elim
    · exact (hNotBoth pauliX_mul_pauliY_add_pauliY_mul_pauliX hdX hdY).elim
  intro L hL; rw [← range_rotFwdLayer_eq_localSU2Subgroup] at hL; rcases hL with ⟨θ, rfl⟩; rw
    [rotFwdLayer_def]
  suffices hS : ∀ S : Finset (Fin n),
      U_entᴴ * tMat (fun q ↦ if q ∈ S then rotFwd (θ q) else 1) * U_ent ∈
        LSub n by simpa using hS Finset.univ
  intro S; induction S using Finset.induction with
  | empty => simp only [Finset.notMem_empty, ↓reduceIte, tensorProdMat_one, Matrix.mul_one, hUU];
               exact one_mem_localSU2Subgroup n
  | @insert p S hp ih =>
    rw [show tMat (fun q ↦ if q ∈ insert p S then rotFwd (θ q) else 1) =
      wg p (rotFwd (θ p)) * tMat (fun q ↦ if q ∈ S then rotFwd (θ q) else 1) by
        unfold wg; rw [tensorProdMat_mul]; congr 1; funext q
        by_cases hqp : q = p <;> simp [hqp, hp], hconj_mul]
    exact mul_mem_localSU2Subgroup (hFwd_wire p (θ p)) ih

/-! ### 4. Cyclic CNOT Ring Non-Normalization, Explicit $\pi/8$ Witness, and SWAP Contrast -/
private lemma am_cnot_ket {n} (c t : Fin n) (hct : c ≠ t) (z : Bits n) : applyMat (cnotGate c t
    hct) (ket z) = ket (update z t (z t + z c)) := by
  ext x; change (applyMat (permMatrix (cnotPerm c t hct)) (ket z)).ofLp x = _; rw
    [applyMat_permMatrix_apply, cnotPerm_inv]
  have hiff : cnotPerm c t hct x = z ↔ x = cnotPerm c t hct z := ⟨fun h ↦ h ▸ (cnotFun_involutive c
    t hct x).symm, fun h ↦ h.symm ▸ cnotFun_involutive c t hct z⟩; change (ket z).ofLp (cnotPerm c
    t hct x) = (ket (cnotPerm c t hct z)).ofLp x; simp [PiLp.single_apply, hiff]
private lemma am_cnotList_ket {n} (hn : 2 ≤ n) (l : List (Fin n)) {z : Bits n} (hz : ∀ q ∈ l, z q =
    0) : applyMat ((l.map fun q ↦ cnotGate q (nextQubit hn q) (q_ne_nextQubit hn q)).prod) (ket z)
    = ket z := by
  induction l with
  | nil => simp
  | cons q tl ih =>
    rw [List.map_cons, List.prod_cons, applyMat_mul, ih fun r hr ↦ hz r (List.mem_cons_of_mem q
      hr), am_cnot_ket, hz q List.mem_cons_self, add_zero, update_eq_self]
/-- For $n \ge 2$, the cyclic CNOT ring does not normalize $\mathrm{SU}(2)^{\otimes n}$. -/
theorem not_normalizesLocalSU2_cnotRing {n} (hn : 2 ≤ n) : ¬ NormalizesLocalSU2 (cnotRing n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n); intro hNorm
  let q₁ : Fin (m + 1) := ⟨1, hn⟩
  have hq₀₁ : (0 : Fin (m + 1)) ≠ q₁ := Fin.ne_of_val_ne (by simp [q₁])
  have hnext0 : nextQubit hn 0 = q₁ :=
    (by change (⟨(0 + 1) % (m + 1), _⟩ : Fin (m + 1)) = ⟨1, hn⟩; ext; exact Nat.mod_eq_of_lt hn)
  obtain ⟨w, _, hw⟩ := mem_img_LSub.mp ⟨_, hNorm _ (wg_mem 0 (rotY_mem_specialUnitaryGroup (π /
    2))), rfl⟩; let g := fun q : Fin (m + 1) ↦ cnotGate q (nextQubit hn q) (q_ne_nextQubit hn q)
  have hcnot0 : applyMat (cnotRing (m + 1)) (ketZero (m + 1)) = ketZero (m + 1) := by
    rw [show ketZero (m + 1) = ket 0 from rfl,
      show cnotRing (m + 1) = ((List.finRange (m + 1)).reverse.map g).prod by
        change (if h : 2 ≤ m + 1 then (cnotRingList h).prod else 1) = _; simp only [hn,
          ↓reduceDIte]
        rfl]
    exact am_cnotList_ket hn _ fun _ _ ↦ rfl
  let z₁ : Fin (m + 1) → Fin 2 := u0 0 1; let z₁₁ : Fin (m + 1) → Fin 2 := update z₁ q₁ 1
  have hL0 : applyMat (wg 0 (rotY (π / 2))) (ketZero (m + 1)) = s2 • (ket 0 + ket z₁) := by
    rw [show ketZero (m + 1) = ket 0 from rfl, am_wg_ket, Pi.zero_apply, show update (0 : Fin (m +
      1) → Fin 2) 0 0 = 0 by ext i; by_cases hi : i = 0 <;> simp [hi],
      smul_add]
    simp [show π / 2 / 2 = π / 4 by ring, cs_pi4.1, cs_pi4.2, z₁]
  have hrev_eq : (cnotRing (m + 1))ᴴ = ((List.finRange (m + 1)).map g).prod := by
    rw [← cnotRingRev_eq_conjTranspose]; change (if h : 2 ≤ m + 1 then (cnotRingList
      h).reverse.prod else 1) = _; simp only [hn, ↓reduceDIte]; change ((List.finRange (m +
      1)).reverse.map g).reverse.prod = _; rw [← List.map_reverse, List.reverse_reverse]
  have hrev1 : applyMat (cnotRing (m + 1))ᴴ (ket z₁) = ket z₁₁ := by
    rw [hrev_eq, List.finRange_succ, List.map_cons, List.prod_cons, applyMat_mul,
      am_cnotList_ket hn _ fun q hq ↦ by
        rcases List.mem_map.mp hq with ⟨i, _, rfl⟩; simp [z₁, Fin.succ_ne_zero],
      am_cnot_ket]
    congr 1; rw
      [hnext0, show z₁ q₁ = 0 by simp [z₁, hq₀₁.symm], show z₁ 0 = 1 by simp [z₁], zero_add]
  have hψ : tState w = s2 • (ket 0 + ket z₁₁) := by
    rw [← hw, applyMat_mul, hcnot0, applyMat_mul, hL0, am_smul, am_add, hrev1,
      show applyMat (cnotRing (m + 1))ᴴ (ket 0) = ket 0 by
        rw [hrev_eq]; exact am_cnotList_ket hn _ fun _ _ ↦ rfl]
  have hsw := tState_swap w 0 z₁₁ 0; rw
    [show u0 0 (z₁₁ 0) = z₁ by rw [show z₁₁ 0 = 1 by simp [z₁₁, z₁, hq₀₁]], hψ] at hsw
  have hne {u v : Fin (m + 1) → Fin 2} (i) (h : u i ≠ v i) : u ≠ v := fun e ↦ h (congr_fun e i)
  have h0_11 := hne (u := 0) (v := z₁₁) q₁ (by simp [z₁₁]); simp only [WithLp.ofLp_smul,
    WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, PiLp.single_apply, smul_eq_mul, hne (u := z₁) (v
    := 0) 0 (by simp [z₁]), hne (u := z₁) (v := z₁₁) q₁ (by simp [z₁, z₁₁, hq₀₁.symm]), h0_11,
    h0_11.symm, ↓reduceIte, add_zero, zero_add, mul_one, mul_zero, zero_mul] at hsw; exact s2_sq_ne
    hsw
/-- Strict inclusion $\mathcal{M}_1 \subsetneq \mathcal{M}_2$ for `cnotRing n` ($n \ge 2$). -/
theorem reachableSet_cnotRing_one_ssubset_two {n} (hn : 2 ≤ n) : reachableSet (cnotRing n) 1 ⊂
    reachableSet (cnotRing n) 2 := reachableSet_one_ssubset_two_of_not_normalizesLocalSU2
    (cnotRing_mem_unitaryGroup n) (not_normalizesLocalSU2_cnotRing hn)
/-- Explicit two-qubit $\pi/8$ target state separating $\mathcal{M}_1$ and $\mathcal{M}_2$:
$\frac{1}{\sqrt{2}}(c_8|00\rangle + s_8|01\rangle - s_8|10\rangle + c_8|11\rangle)$. -/
noncomputable def piEightTargetState : NQuBitState 2 := WithLp.toLp 2 fun x ↦ s2 * if x 0 = x 1
    then cos (π / 8) else if x 0 = 0 then sin (π / 8) else -sin (π / 8)
lemma piEightTargetState_def : piEightTargetState = WithLp.toLp 2 fun x ↦ s2 * if x 0 = x 1 then
    cos (π / 8) else if x 0 = 0 then sin (π / 8) else -sin (π / 8) := rfl
@[simp] lemma piEightTargetState_apply (x : Bits 2) : piEightTargetState.ofLp x = s2 * if x 0 = x 1
    then cos (π / 8) else if x 0 = 0 then sin (π / 8) else -sin (π / 8) := rfl
/-- The target state $|\psi_\star\rangle$ lies in $\mathcal{M}_2$ for $\mathrm{CNOT}_{0\to 1}$. -/
theorem piEightTargetState_mem_reachableSet_two : piEightTargetState ∈ reachableSet
    (cnotGate (0 : Fin 2) 1 (by decide)) 2 := by
  rw [reachableSet_two_eq]; refine ⟨wg 1 (rotY (π / 4)), wg_mem 1 (rotY_mem_specialUnitaryGroup _),
    wg 0 (rotY (π / 2)), wg_mem 0 (rotY_mem_specialUnitaryGroup _), ?_⟩
  have hcs4 := cs_pi4
  have hup (a b c : Fin 2) : update (![a, b] : Bits 2) 1 c = ![a, c] := fin2_ext rfl rfl; rw
    [mul_assoc, applyMat_mul, applyMat_mul, show ketZero 2 = ket 0 from rfl, am_wg_ket,
    Pi.zero_apply, am_add, am_smul, am_smul, am_cnot_ket, am_cnot_ket, am_add, am_smul, am_smul,
    am_wg_ket, am_wg_ket, show update (update (0 : Bits 2) 0 0) 1 (update (0 : Bits 2) 0 0 1 +
    update (0 : Bits 2) 0 0 0) = ![0, 0] from fin2_ext rfl rfl, show update (update (0 : Bits 2) 0
    1) 1 (update (0 : Bits 2) 0 1 1 + update (0 : Bits 2) 0 1 0) = ![1, 1] from fin2_ext rfl rfl,
    hup, hup, hup, hup]; ext x; rw [show x = ![x 0, x 1] from fin2_ext rfl rfl]; rcases
    fin_two_cases (x 0) with ha | ha <;> rcases fin_two_cases (x 1) with hb | hb <;> rw [ha, hb]
    <;> simp [show π / 2 / 2 = π / 4 by ring, hcs4.1, hcs4.2,
      show π / 4 / 2 = π / 8 by ring, -Real.cos_pi_div_eight, -Real.sin_pi_div_eight]
/-- The target state $|\psi_\star\rangle$ is not in $\mathcal{M}_1$ for $\mathrm{CNOT}_{0\to 1}$. -/
theorem piEightTargetState_notMem_reachableSet_one : piEightTargetState ∉ reachableSet
    (cnotGate (0 : Fin 2) 1 (by decide)) 1 := by
  rw [reachableSet_one_eq]; rintro ⟨R, hR, hEq⟩
  let C : NMat 2 := cnotGate (0 : Fin 2) 1 (by decide); obtain ⟨v, _, hv⟩ := (mem_img_LSub (ψ :=
    applyMat C piEightTargetState)).mp
    ⟨R, hR, by rw [hEq, ← applyMat_mul, ← mul_assoc, cnotGate_mul_self, one_mul]⟩
  have hsw := tState_swap v ![0, 0] ![1, 1] 0; rw [show update (![0, 0] : Bits 2) 0 ((![1, 1] :
    Bits 2) 0) = ![1, 0] from fin2_ext rfl rfl, show update (![1, 1] : Bits 2) 0 ((![0, 0] : Bits
    2) 0) = ![0, 1] from fin2_ext rfl rfl, ← hv] at hsw
  have hC (a b : Fin 2) : (applyMat C piEightTargetState).ofLp ![a, b] = piEightTargetState.ofLp
    ![a, b + a] := by
    change (applyMat (permMatrix (cnotPerm 0 1 (by decide))) piEightTargetState).ofLp ![a, b] = _
    rw [applyMat_permMatrix_apply, cnotPerm_inv]; exact congrArg _ (fin2_ext rfl rfl)
  rw [hC 0 0, hC 1 1, hC 1 0, hC 0 1] at hsw; simp only [piEightTargetState_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, show (1 : Fin 2) + 1 = 0 from rfl, add_zero,
    zero_add, one_ne_zero, zero_ne_one, ↓reduceIte, Complex.ofReal_neg] at hsw
  have hcs : cos (π / 8) * sin (π / 8) = 0 := by
    exact_mod_cast (mul_left_cancel₀ (mul_ne_zero s2_sq_ne two_ne_zero) (by linear_combination -hsw)
      : (cos (π / 8) : ℂ) * (sin (π / 8) : ℂ) = 0)
  have hreal : 2 * sin (π / 8) * cos (π / 8) = 0 := by linarith
  rw [← Real.sin_two_mul, show 2 * (π / 8) = π / 4 by ring, Real.sin_pi_div_four] at hreal
  linarith [show (0 : ℝ) < sqrt 2 / 2 by positivity]
/-- The two-qubit wire-exchange permutation $(x_0, x_1) \mapsto (x_1, x_0)$. -/
def swapPerm : Equiv.Perm (Fin 2 → Fin 2) := ⟨(· ∘ Equiv.swap 0 1), (· ∘ Equiv.swap 0 1), fun _ ↦
    (by ext i; fin_cases i <;> rfl), fun _ ↦ (by ext i; fin_cases i <;> rfl)⟩
@[simp] lemma swapPerm_apply (x) (i) : swapPerm x i = x (Equiv.swap 0 1 i) := rfl
/-- The two-qubit $\mathrm{SWAP}$ gate matrix on `NQuBitState 2`. -/
def swapGate : NMat 2 := permMatrix swapPerm
lemma swapGate_def : swapGate = permMatrix swapPerm := rfl
lemma swapGate_mem_unitaryGroup : swapGate ∈ UGrp 2 := permMatrix_mem_unitary swapPerm
/-- The two-qubit $\mathrm{SWAP}$ gate normalizes $\mathrm{SU}(2)^{\otimes 2}$. -/
theorem normalizesLocalSU2_swapGate : NormalizesLocalSU2 swapGate := by
  rintro L ⟨U, hU, rfl⟩; refine ⟨U ∘ Equiv.swap 0 1, fun q ↦ hU _, ?_⟩; rw [swapGate_def,
    permMatrix_conjTranspose, show swapPerm⁻¹ = swapPerm by ext x i; fin_cases i <;> rfl]; ext x z
  have hL_mul (M : NMat 2) : (permMatrix swapPerm * M) x z = M (swapPerm x) z := by
    rw [Matrix.mul_apply]; simp only [permMatrix_apply, ite_mul, one_mul, zero_mul]
    simp [show ∀ y, (x = swapPerm y) ↔ (y = swapPerm x) from fun y ↦
      ⟨fun h ↦ h ▸ (swapPerm.left_inv y).symm, fun h ↦ h ▸ (swapPerm.left_inv x).symm⟩]
  rw [mul_assoc, hL_mul, Matrix.mul_apply]; simp only [permMatrix_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, tensorProdMat_apply,
    Fin.prod_univ_two]; change U 0 (x 1) (z 1) * U 1 (x 0) (z 0) = U 1 (x 0) (z 0) * U 0 (x 1) (z
    1); ring
/-- For $\mathbf{U}_{\mathrm{ent}} = \mathrm{SWAP}$, depth-1 saturates $\mathcal{M}_2$. -/
theorem reachableSet_swapGate_one_eq_two : reachableSet swapGate 1 = reachableSet swapGate 2 :=
    reachableSet_one_eq_two_of_normalizesLocalSU2 swapGate_mem_unitaryGroup
    normalizesLocalSU2_swapGate

/-! ### 5. Identity-Embedding Continuation and Optimal-Energy Monotonicity -/
/-- Identity-embedding property $\mathbf{U}_{D+2}(\iota_D(\theta)) = \mathbf{U}_D(\theta)$. -/
def HasIdentityEmbedding {n} (U : (D : ℕ) → (Fin D → LPar n) → NMat n) : Prop := ∀ D : ℕ, 1 ≤ D → ∃
    ι_D : (Fin D → LPar n) → (Fin (D + 2) → LPar n), ∀ θ, U (D + 2) (ι_D θ) = U D θ
@[simp] lemma hasIdentityEmbedding_iff {n} {U : (D : ℕ) → (Fin D → LPar n) → NMat n} :
    HasIdentityEmbedding U ↔ ∀ D : ℕ, 1 ≤ D → ∃ ι_D : (Fin D → LPar n) → (Fin (D + 2) → LPar n), ∀
    θ, U (D + 2) (ι_D θ) = U D θ := Iff.rfl
/-- The single-entangler circuit family `seCircuit U_ent` satisfies `HasIdentityEmbedding`. -/
theorem hasIdentityEmbedding_seCircuit {n} (U_ent : NMat n) : HasIdentityEmbedding (seCircuit
    U_ent) := fun _ hD ↦ ⟨identityEmbed 0, seCircuit_identityEmbed U_ent hD 0⟩
/-- Nested reachable sets: $\mathcal{M}_D \subseteq \mathcal{M}_{D+2}$ for $D \ge 1$. -/
theorem reachableSet_subset_add_two {n} (U_ent : NMat n) {D : ℕ} (hD : 1 ≤ D) : reachableSet U_ent
    D ⊆ reachableSet U_ent (D + 2) := fun _ ⟨θ, hθ⟩ ↦ ⟨identityEmbed 0 θ, hθ ▸
    seState_identityEmbed U_ent hD 0 θ⟩
/-- Optimal depth-$D$ single-entangler VQE energy $E_D^\star$. -/
noncomputable def optimalEnergy {n} (H U_ent : NMat n) (D : ℕ) : ℝ := sInf (Set.range (seEnergy H
    U_ent D))
lemma optimalEnergy_def {n} (H U_ent : NMat n) (D : ℕ) : optimalEnergy H U_ent D = sInf (Set.range
    (seEnergy H U_ent D)) := rfl
/-- State-space variational form of $E_D^\star$ over $\mathcal{M}_D$. -/
theorem optimalEnergy_eq_sInf_reachableSet {n} (H U_ent : NMat n) (D : ℕ) : optimalEnergy H U_ent D
    = sInf (vqeStateEnergy H '' reachableSet U_ent D) := (Set.range_comp (vqeStateEnergy H)
    (seState U_ent D)).symm ▸ rfl
private lemma pauliRot_zmul_4pi (σ : Mat2) (θ : ℝ) (k : ℤ) : pauliRot σ (θ + (k : ℝ) * (4 * π)) =
    pauliRot σ θ := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [(show θ + ((m + 1 : ℤ) : ℝ) * (4 * π) = (θ + ((m : ℤ) : ℝ) * (4 * π)) + 4 * π by
      push_cast; ring), pauliRot_add_four_pi, ih]
  | pred m ih =>
    rw [← pauliRot_add_four_pi σ (θ + ((-m - 1 : ℤ) : ℝ) * (4 * π)),
      (show (θ + ((-m - 1 : ℤ) : ℝ) * (4 * π)) + 4 * π = θ + ((-m : ℤ) : ℝ) * (4 * π) by
        push_cast; ring), ih]
private noncomputable def mod4pi (α : ℝ) : ℝ := (4 * π) * Int.fract (α / (4 * π))
private lemma mod4pi_mem (α : ℝ) : mod4pi α ∈ Set.Icc 0 (4 * π) :=
  ⟨mul_nonneg (by positivity) (Int.fract_nonneg _),
   mul_le_of_le_one_right (by positivity) (Int.fract_lt_one _).le⟩
private lemma pauliRot_mod4pi (σ : Mat2) (α : ℝ) : pauliRot σ (mod4pi α) = pauliRot σ α ∧ pauliRot
    σ (-mod4pi α) = pauliRot σ (-α) := by
  have hd : α = mod4pi α + (⌊α / (4 * π)⌋ : ℝ) * (4 * π) := by
    rw [show mod4pi α + (⌊α / (4 * π)⌋ : ℝ) * (4 * π) = (4 * π) * (Int.fract (α / (4 * π)) + ⌊α /
      (4 * π)⌋) by dsimp [mod4pi]; ring,
      Int.fract_add_floor, mul_div_cancel₀ α (by positivity)]
  exact ⟨by conv_rhs => rw [hd, pauliRot_zmul_4pi],
         by conv_rhs => rw [show -α = -mod4pi α + ((-⌊α / (4 * π)⌋ : ℤ) : ℝ) * (4 * π) by
              push_cast; linarith, pauliRot_zmul_4pi]⟩
private lemma cont_tMat {X : Type*} [TopologicalSpace X] {n} {F : X → Fin n → Mat2} (hF : ∀ q,
    Continuous (fun a ↦ F a q)) : Continuous (fun a ↦ tMat (F a)) := continuous_matrix fun x y ↦ by
    have hq (q) : Continuous (fun a ↦ F a q (x q) (y q)) := (hF q).matrix_elem _ _; simp only
      [tensorProdMat_apply]; fun_prop
private lemma cont_seEnergy {n} (H U_ent : NMat n) (D : ℕ) : Continuous (seEnergy H U_ent D) := by
  have hW (k) : Continuous (seLayerWire k) := by
    rw [funext (seLayerWire_def k)]; by_cases hk : k % 2 = 1 <;> simp only [hk, ↓reduceIte, funext
      rotInv_def, funext rotFwd_def, funext rotX_def, funext rotY_def, funext rotZ_def, funext
      (pauliRot_def _)] <;> fun_prop
  have hCirc (d : ℕ) : Continuous (seCircuit U_ent d) := by
    induction d with
    | zero => exact continuous_const
    | succ d ih => cases d with
      | zero => rw [funext fun θ ↦ (seCircuit_one U_ent θ).trans (congrArg _ (rotFwdLayer_def _))];
                  exact continuous_const.matrix_mul (cont_tMat fun q ↦ (hW 0).comp (by fun_prop))
      | succ m =>
        rw [funext fun θ ↦ (seCircuit_succ_of_pos U_ent (Nat.succ_pos m) θ).trans (congrArg (· * _)
          (seLayer_eq_tensorProdMat _ _))]; exact
          (cont_tMat fun q ↦ (hW _).comp (by fun_prop)).matrix_mul (ih.comp (by fun_prop))
  have hSt : Continuous (seState U_ent D) := by
    rw [funext (seState_def U_ent D)]; exact (PiLp.continuous_toLp 2 _).comp ((hCirc
      D).matrix_mulVec continuous_const)
  rw [show seEnergy H U_ent D = fun θ ↦ Complex.re ⟪seState U_ent D θ,
      (WithLp.toLp 2 (H.mulVec (seState U_ent D θ).ofLp) : NQuBitState n)⟫_ℂ from funext fun θ ↦ by
    rw [seEnergy_def, vqeEnergy_def, vqeStateEnergy_def, expectationValue_apply, seState_def]; rfl]
  exact Complex.continuous_re.comp (continuous_inner.comp (hSt.prodMk ((PiLp.continuous_toLp 2
    _).comp (continuous_const.matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp hSt)))))
/-- Global minimum attainment of `seEnergy H U_ent D` on $[0, 4\pi]^{3nD}$. -/
theorem exists_seEnergy_eq_optimalEnergy {n} (H U_ent : NMat n) (D : ℕ) : ∃ θ_star : Fin D → LPar
    n, seEnergy H U_ent D θ_star = optimalEnergy H U_ent D ∧ ∀ θ : Fin D → LPar n, optimalEnergy H
    U_ent D ≤ seEnergy H U_ent D θ := by
  obtain ⟨θ_star, _, hmin⟩ := (IsCompact.exists_isMinOn (s := Set.univ.pi fun _ ↦ Set.univ.pi fun _
    ↦ Set.univ.pi fun _ ↦ Set.Icc 0 (4 * π)) (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
    isCompact_univ_pi fun _ ↦ isCompact_Icc) ⟨0, fun _ _ _ _ _ _ ↦ ⟨le_rfl, by positivity⟩⟩
    (cont_seEnergy H U_ent D).continuousOn)
  have hWire (k : ℕ) (φ : EulerAngles) : seLayerWire k (fun j ↦ mod4pi (φ j)) = seLayerWire k φ :=
    by
    rw [seLayerWire_def, seLayerWire_def]; split_ifs
    · simp only [rotInv_def, rotX_def, rotZ_def, rotY_def, (pauliRot_mod4pi _ _).2]
    · simp only [rotFwd_def, rotY_def, rotZ_def, rotX_def, (pauliRot_mod4pi _ _).1]
  have hCirc_per (d : ℕ) (θ : Fin d → LPar n) : seCircuit U_ent d (fun i q j ↦ mod4pi (θ i q j)) =
    seCircuit U_ent d θ := by
    induction d with
    | zero => rfl
    | succ d ih => cases d with
      | zero => rw [seCircuit_one, seCircuit_one, rotFwdLayer_def, rotFwdLayer_def]; congr 2;
                  funext q; simpa [seLayerWire_def] using hWire 0 (θ 0 q)
      | succ m => exact congr_arg₂ _
                    (by simp only [seLayer_eq_tensorProdMat]; congr 1; funext q; exact hWire _ _)
                    (ih (θ ∘ Fin.castSucc))
  have hle (θ) : seEnergy H U_ent D θ_star ≤ seEnergy H U_ent D θ :=
    (show seEnergy H U_ent D (fun i q j ↦ mod4pi (θ i q j)) = seEnergy H U_ent D θ by
      rw [seEnergy_def, seEnergy_def, hCirc_per D θ]) ▸ hmin (fun _ _ _ _ _ _ ↦ mod4pi_mem _)
  have hcs : optimalEnergy H U_ent D = seEnergy H U_ent D θ_star := IsLeast.csInf_eq
    ⟨⟨θ_star, rfl⟩, by rintro _ ⟨θ, rfl⟩; exact hle θ⟩; exact ⟨θ_star, hcs.symm, fun θ ↦ hcs ▸ hle
    θ⟩
lemma bddBelow_range_seEnergy {n} (H U_ent : NMat n) (D : ℕ) : BddBelow (Set.range (seEnergy H
    U_ent D)) := (exists_seEnergy_eq_optimalEnergy H U_ent D).elim fun _ h ↦
    ⟨optimalEnergy H U_ent D, fun _ ⟨θ, e⟩ ↦ e ▸ h.2 θ⟩
/-- Optimal-energy monotonicity ($D \ge 1$): $E_{D+2}^\star \le E_D^\star$. -/
theorem optimalEnergy_add_two_le {n} (H U_ent : NMat n) {D : ℕ} (hD : 1 ≤ D) : optimalEnergy H
    U_ent (D + 2) ≤ optimalEnergy H U_ent D := (exists_seEnergy_eq_optimalEnergy H U_ent D).elim
    fun θ₀ h0 ↦
    (exists_seEnergy_eq_optimalEnergy H U_ent (D + 2)).elim fun _ h2 ↦
      (h2.2 (identityEmbed 0 θ₀)).trans ((seEnergy_identityEmbed H U_ent hD 0 θ₀).trans h0.1).le
/-- Optimal-energy saturation for $D \ge 2$: $E_D^\star = E_2^\star$. -/
theorem optimalEnergy_eq_two_of_two_le {n} (H U_ent : NMat n) {D : ℕ} (hD : 2 ≤ D) : optimalEnergy
    H U_ent D = optimalEnergy H U_ent 2 := by
  simp only [optimalEnergy_eq_sInf_reachableSet, reachableSet_eq_two_of_two_le U_ent hD]

end Papers.arxiv_2607_16800
