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

public import Papers.arxiv_2607_11596.Defs

/-!
# Shift-LCU Block Encoding, Post-Selection Probability, and Subnormalization Bounds

Formalization of Section 5 (`sec:block-encoding`) of Mahmud and Herrman (`arXiv:2607.11596v1`):

- **Definition 5.1** (`def:block-encoding`): `AncillaSpace`, `JointSpace`, `ancillaPrepEmbed`
  ($\ket{0}^{\otimes m_a} \otimes I$), `ancillaPostSelect` ($\bra{0}^{\otimes m_a} \otimes I$), and
  `IsBlockEncoding`.
- **Proposition 5.2** (`prop:be-shiftlcu`): Householder unitary extension `unitaryWithFirstCol`,
  Prepare unitaries `prepRightUnitary` and `prepLeftUnitary`, controlled-shift Select unitary
  `selectUnitary`, and exact $(\lambda, m_a, 0)$ block encoding `shiftLCUUnitary`.
- **Theorem 5.3** (`thm:success-closedform`): post-selection probability `postSelectProb` and
  closed-form identity $p_{\mathrm{succ}}(\ket{v}) = \|A_h \ket{v}\|_2^2 / \lambda^2$.
- **Proposition 5.4 & Remark 5.5** (`prop:opnorm`): symbol supremum norm `symbolSupNorm`,
  $\|\widehat{H}\|_\infty \le \lambda$, common-phase and nonnegative equality cases, and the exact
  block-encoding floor $\|A\| \le \lambda'$.
-/

public section

namespace Papers.arxiv_2607_11596

open Finset InnerProductSpace

section BlockEncodingDef

/-- Ancilla register Hilbert space $\mathcal{H}_a = \mathbb{C}^{2^{m_a}}$ on $m_a$ qubits. -/
abbrev AncillaSpace (m_a : ℕ) : Type := PiLp 2 (fun _ : Fin (2 ^ m_a) ↦ ℂ)

/-- Joint ancilla-system Hilbert space $\mathcal{H}_a \otimes \ell^2(G_N)$ indexed by
$\{0, \dots, 2^{m_a}-1\} \times \mathbb{Z}_N^d$. -/
abbrev JointSpace (m_a d N : ℕ) : Type :=
  PiLp 2 (fun _ : Fin (2 ^ m_a) × (Fin d → ZMod N) ↦ ℂ)

/-- Canonical all-zero ancilla computational basis index $\ket{0}^{\otimes m_a}$. -/
def ancillaZeroIdx (m_a : ℕ) : Fin (2 ^ m_a) := ⟨0, Nat.two_pow_pos m_a⟩

/-- Ancilla preparation isometric embedding $\ket{\psi} \mapsto \ket{0}^{\otimes m_a} \otimes
\ket{\psi}$ from `SystemSpace d N` into `JointSpace m_a d N`. -/
noncomputable def ancillaPrepEmbed (m_a d N : ℕ) [NeZero N] :
    SystemSpace d N →ₗᵢ[ℂ] JointSpace m_a d N where
  toFun ψ := WithLp.toLp 2 (fun p ↦ if p.1 = ancillaZeroIdx m_a then ψ.ofLp p.2 else 0)
  map_add' _ _ := by ext p; by_cases h : p.1 = ancillaZeroIdx m_a <;> simp [h]
  map_smul' _ _ := by ext p; by_cases h : p.1 = ancillaZeroIdx m_a <;> simp [h]
  norm_map' ψ := by
    simp only [PiLp.norm_eq_of_L2]; congr 1
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (ancillaZeroIdx m_a)]
    · simp
    · intro a _ ha; simp [ha]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Coordinate evaluation of `ancillaPrepEmbed`. -/
@[simp, grind =]
theorem ancillaPrepEmbed_apply (m_a d N : ℕ) [NeZero N] (ψ : SystemSpace d N)
    (a : Fin (2 ^ m_a)) (j : Fin d → ZMod N) :
    (ancillaPrepEmbed m_a d N ψ).ofLp (a, j) =
      if a = ancillaZeroIdx m_a then ψ.ofLp j else 0 := by rfl

/-- Ancilla post-selection projection $(\bra{0}^{\otimes m_a} \otimes I) : \mathcal{H}_a \otimes
\ell^2(G_N) \to_L \ell^2(G_N)$ onto the $\ket{0}^{\otimes m_a}$ ancilla subspace. -/
noncomputable def ancillaPostSelect (m_a d N : ℕ) [NeZero N] :
    JointSpace m_a d N →L[ℂ] SystemSpace d N :=
  LinearMap.mkContinuous
    { toFun := fun Φ ↦ WithLp.toLp 2 (fun j ↦ Φ.ofLp (ancillaZeroIdx m_a, j))
      map_add' := fun _ _ ↦ by ext j; rfl
      map_smul' := fun _ _ ↦ by ext j; rfl } 1
    (fun Φ ↦ by
      rw [one_mul, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
      refine Real.sqrt_le_sqrt ?_
      rw [Fintype.sum_prod_type]
      exact Finset.single_le_sum
        (f := fun a : Fin (2 ^ m_a) ↦ ∑ j : Fin d → ZMod N, ‖Φ.ofLp (a, j)‖ ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _))

/-- Coordinate evaluation of `ancillaPostSelect`. -/
@[simp, grind =]
theorem ancillaPostSelect_apply (m_a d N : ℕ) [NeZero N] (Φ : JointSpace m_a d N)
    (j : Fin d → ZMod N) :
    (ancillaPostSelect m_a d N Φ).ofLp j = Φ.ofLp (ancillaZeroIdx m_a, j) := by rfl

/-- Post-selection onto $\ket{0}^{\otimes m_a}$ is norm-nonincreasing. -/
theorem norm_ancillaPostSelect_apply_le (m_a d N : ℕ) [NeZero N] (Φ : JointSpace m_a d N) :
    ‖ancillaPostSelect m_a d N Φ‖ ≤ ‖Φ‖ :=
  ((ancillaPostSelect m_a d N).le_opNorm Φ).trans
    (mul_le_of_le_one_left (norm_nonneg Φ) (LinearMap.mkContinuous_norm_le _ zero_le_one _))

/-- Preparing $\ket{0}^{\otimes m_a}$ and immediately post-selecting recovers the state. -/
@[simp]
theorem ancillaPostSelect_ancillaPrepEmbed (m_a d N : ℕ) [NeZero N] (ψ : SystemSpace d N) :
    ancillaPostSelect m_a d N (ancillaPrepEmbed m_a d N ψ) = ψ := by ext j; simp

/-- **Definition 5.1** (`def:block-encoding`): a unitary $U$ on $\mathcal{H}_a \otimes \ell^2(G_N)$
is a $(\lambda, m_a, \varepsilon)$ block encoding of $A$ if $\lambda \ge 0$, $\varepsilon \ge 0$,
and $\|A - \lambda (\bra{0}^{\otimes m_a} \otimes I) U
(\ket{0}^{\otimes m_a} \otimes I)\|_{\mathrm{op}} \le \varepsilon$. -/
@[expose] def IsBlockEncoding (d N : ℕ) [NeZero N] (A : SystemSpace d N →L[ℂ] SystemSpace d N)
    (lam : ℝ) (m_a : ℕ) (eps : ℝ)
    (U : JointSpace m_a d N →ₗᵢ[ℂ] JointSpace m_a d N) : Prop :=
  0 ≤ lam ∧ 0 ≤ eps ∧
    ‖A - (lam : ℂ) • (ancillaPostSelect m_a d N).comp
      (U.toContinuousLinearMap.comp (ancillaPrepEmbed m_a d N).toContinuousLinearMap)‖ ≤ eps

end BlockEncodingDef

section HouseholderUnitary

/-- Unit-modulus phase factor $z / |z|$ (or $1$ if $z = 0$) with $|z| \cdot \text{phase}(z) = z$. -/
noncomputable def unitPhase (z : ℂ) : ℂ := if z = 0 then 1 else z / (‖z‖ : ℂ)

lemma norm_unitPhase (z : ℂ) : ‖unitPhase z‖ = 1 := by
  unfold unitPhase; split_ifs with hz
  · simp
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz)]

private lemma star_unitPhase_mul_self (z : ℂ) : star (unitPhase z) * unitPhase z = 1 := by
  have hmul : star (unitPhase z) * unitPhase z = (Complex.normSq (unitPhase z) : ℂ) := by
    simpa [mul_comm] using Complex.mul_conj (unitPhase z)
  rw [hmul, Complex.normSq_eq_norm_sq, norm_unitPhase]; simp

private lemma unitPhase_mul_star_self (z : ℂ) : unitPhase z * star (unitPhase z) = 1 := by
  rw [mul_comm, star_unitPhase_mul_self]

private lemma norm_mul_unitPhase (z : ℂ) : (‖z‖ : ℂ) * unitPhase z = z := by
  unfold unitPhase; split_ifs with hz
  · simp [hz]
  · exact mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))

private lemma star_mul_unitPhase (z : ℂ) : star z * unitPhase z = (‖z‖ : ℂ) := by
  have h1 := congrArg (fun w : ℂ ↦ star w * unitPhase z) (norm_mul_unitPhase z)
  have hsu : (starRingEnd ℂ) (unitPhase z) * unitPhase z = 1 := star_unitPhase_mul_self z
  rw [star_mul, Complex.star_def, Complex.conj_ofReal, mul_right_comm, hsu, one_mul] at h1
  exact h1.symm

/-- Standard sesquilinear inner product $\sum_i \overline{a_i} b_i$ on `Fin M → ℂ`. -/
def vecInner {M : ℕ} (a b : Fin M → ℂ) : ℂ := ∑ i : Fin M, star (a i) * b i

private lemma vecInner_add_right {M : ℕ} (a b c : Fin M → ℂ) :
    vecInner a (b + c) = vecInner a b + vecInner a c := by
  simp only [vecInner, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma vecInner_smul_right {M : ℕ} (c : ℂ) (a b : Fin M → ℂ) :
    vecInner a (c • b) = c * vecInner a b := by
  simp only [vecInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma star_vecInner {M : ℕ} (a b : Fin M → ℂ) : star (vecInner a b) = vecInner b a := by
  simp [vecInner, mul_comm]

lemma vecInner_self_eq_ofReal_sum {M : ℕ} (a : Fin M → ℂ) :
    vecInner a a = ((∑ i : Fin M, ‖a i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [vecInner, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : star (a i) * a i = (Complex.normSq (a i) : ℂ) := by
    simpa [mul_comm] using Complex.mul_conj (a i)
  rw [h1, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma householder_vecInner_eq {M : ℕ} (v w : Fin M → ℂ) {nv2 : ℝ}
    (hnv2_ne : (nv2 : ℂ) ≠ 0) (hv : vecInner v v = (nv2 : ℂ)) :
    vecInner (fun i ↦ w i - ((2 : ℂ) / (nv2 : ℂ) * vecInner v w) * v i)
      (fun i ↦ w i - ((2 : ℂ) / (nv2 : ℂ) * vecInner v w) * v i) = vecInner w w := by
  let α : ℂ := (2 : ℂ) / (nv2 : ℂ) * vecInner v w
  have hsv : (starRingEnd ℂ) (vecInner v w) = vecInner w v := star_vecInner v w
  have hstar_α : star α = (2 : ℂ) / (nv2 : ℂ) * vecInner w v := by
    dsimp only [α]; rw [star_mul, star_div₀, Complex.star_def, Complex.conj_ofReal, hsv]
    simp only [map_ofNat]; ring
  have hexpand : vecInner (fun i ↦ w i - α * v i) (fun i ↦ w i - α * v i) =
      vecInner w w - α * vecInner w v - star α * vecInner v w + (star α * α) * vecInner v v := by
    simp only [vecInner]
    calc ∑ i : Fin M, star (w i - α * v i) * (w i - α * v i)
        = ∑ i : Fin M, (star (w i) * w i - α * (star (w i) * v i) -
            star α * (star (v i) * w i) + (star α * α) * (star (v i) * v i)) :=
          Finset.sum_congr rfl fun _ _ ↦ by rw [star_sub, star_mul]; ring
      _ = (∑ i, star (w i) * w i) - α * (∑ i, star (w i) * v i) -
            star α * (∑ i, star (v i) * w i) + (star α * α) * (∑ i, star (v i) * v i) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  change vecInner (fun i ↦ w i - α * v i) (fun i ↦ w i - α * v i) = vecInner w w
  rw [hexpand, hv, hstar_α]; dsimp only [α]; field_simp [hnv2_ne]; ring

private lemma householder_diff_vecInner_self {M : ℕ} [NeZero M] (u : Fin M → ℂ)
    (hu : ∑ i : Fin M, ‖u i‖ ^ 2 = 1) :
    let i₀ : Fin M := ⟨0, NeZero.pos M⟩
    vecInner (fun i ↦ u i - (Pi.single i₀ (unitPhase (u i₀)) : Fin M → ℂ) i)
      (fun i ↦ u i - (Pi.single i₀ (unitPhase (u i₀)) : Fin M → ℂ) i) =
      2 * (1 - (‖u i₀‖ : ℂ)) := by
  intro i₀
  let e₀ : Fin M → ℂ := Pi.single i₀ (unitPhase (u i₀))
  have h1 : vecInner (fun i ↦ u i - e₀ i) (fun i ↦ u i - e₀ i) =
      vecInner u u - vecInner u e₀ - vecInner e₀ u + vecInner e₀ e₀ := by
    simp only [vecInner]
    calc ∑ i : Fin M, star (u i - e₀ i) * (u i - e₀ i)
        = ∑ i : Fin M,
            (star (u i) * u i - star (u i) * e₀ i - star (e₀ i) * u i + star (e₀ i) * e₀ i) :=
          Finset.sum_congr rfl fun _ _ ↦ by rw [star_sub]; ring
      _ = (∑ i, star (u i) * u i) - (∑ i, star (u i) * e₀ i) -
            (∑ i, star (e₀ i) * u i) + (∑ i, star (e₀ i) * e₀ i) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have huu : vecInner u u = 1 := by rw [vecInner_self_eq_ofReal_sum, hu, Complex.ofReal_one]
  have hue : vecInner u e₀ = (‖u i₀‖ : ℂ) := by
    simp only [vecInner, e₀]; rw [Finset.sum_eq_single i₀]
    · simp only [Pi.single_eq_same]; exact star_mul_unitPhase (u i₀)
    · intro i _ hi; simp [hi]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have heu : vecInner e₀ u = (‖u i₀‖ : ℂ) := by
    rw [← star_vecInner, hue, Complex.star_def, Complex.conj_ofReal]
  have hee : vecInner e₀ e₀ = 1 := by
    simp only [vecInner, e₀]; rw [Finset.sum_eq_single i₀]
    · simp only [Pi.single_eq_same]; exact star_unitPhase_mul_self (u i₀)
    · intro i _ hi; simp [hi]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [h1, huu, hue, heu, hee]; ring

lemma sum_norm_sq_pos_of_ne {M : ℕ} {u e₀ : Fin M → ℂ} (hne : u ≠ e₀) :
    0 < ∑ i : Fin M, ‖u i - e₀ i‖ ^ 2 := by
  have hex : ∃ i : Fin M, u i - e₀ i ≠ 0 := by
    by_contra! hall; apply hne; ext i; exact sub_eq_zero.mp (hall i)
  rcases hex with ⟨j, hj⟩
  exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hj))
    (Finset.single_le_sum (f := fun i : Fin M ↦ ‖u i - e₀ i‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))

/-- Diagonal phase linear isometry $\mathrm{diag}(\text{phase}, 1, \dots, 1)$ on
$\mathbb{C}^M$. -/
noncomputable def diagZeroPhaseLI {M : ℕ} [NeZero M] (phase : ℂ) (hphase : ‖phase‖ = 1) :
    PiLp 2 (fun _ : Fin M ↦ ℂ) →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin M ↦ ℂ) where
  toFun w := WithLp.toLp 2 (fun i : Fin M ↦ if i = (0 : Fin M) then phase * w.ofLp i else w.ofLp i)
  map_add' _ _ := by ext i; by_cases hi : i = (0 : Fin M) <;> simp [hi, mul_add]
  map_smul' _ _ := by ext i; by_cases hi : i = (0 : Fin M) <;> simp [hi, mul_left_comm]
  norm_map' w := by
    simp only [PiLp.norm_eq_of_L2]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i = (0 : Fin M) <;> simp [hi, hphase]

/-- Householder reflection linear isometry $w \mapsto \text{phase} \cdot (w - \frac{2}{\|v\|_2^2}
\langle v, w \rangle v)$ on $\mathbb{C}^M$. -/
noncomputable def householderStepLI {M : ℕ} (phase : ℂ) (hphase : ‖phase‖ = 1)
    (v : Fin M → ℂ) {nv2 : ℝ} (hnv2_ne : (nv2 : ℂ) ≠ 0) (hv : vecInner v v = (nv2 : ℂ)) :
    PiLp 2 (fun _ : Fin M ↦ ℂ) →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin M ↦ ℂ) where
  toFun w := WithLp.toLp 2 (fun i : Fin M ↦
    phase * (w.ofLp i - ((2 : ℂ) / (nv2 : ℂ) * vecInner v w.ofLp) * v i))
  map_add' w₁ w₂ := by
    ext i; simp only [WithLp.ofLp_add, Pi.add_apply, vecInner_add_right]; ring
  map_smul' c w := by
    ext i
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, vecInner_smul_right]
    ring
  norm_map' w := by
    simp only [PiLp.norm_eq_of_L2]; congr 1
    have hphase_eq :
        ∑ i : Fin M, ‖phase * (w.ofLp i - ((2 : ℂ) / (nv2 : ℂ) * vecInner v w.ofLp) * v i)‖ ^ 2 =
          ∑ i : Fin M, ‖w.ofLp i - ((2 : ℂ) / (nv2 : ℂ) * vecInner v w.ofLp) * v i‖ ^ 2 :=
      Finset.sum_congr rfl fun _ _ ↦ by rw [norm_mul, hphase, one_mul]
    change ∑ i : Fin M, ‖phase * (w.ofLp i - ((2 : ℂ) / (nv2 : ℂ) * vecInner v w.ofLp) * v i)‖ ^ 2 =
      ∑ i : Fin M, ‖w.ofLp i‖ ^ 2
    rw [hphase_eq]
    have hinner := householder_vecInner_eq v w.ofLp hnv2_ne hv
    rw [vecInner_self_eq_ofReal_sum, vecInner_self_eq_ofReal_sum] at hinner
    exact Complex.ofReal_injective hinner

/-- Explicit Householder unitary extension on $\mathbb{C}^M$ mapping the first standard basis
vector $\ket{0}$ to any prescribed unit vector $u \in \mathbb{C}^M$ ($\|u\|_2 = 1$). -/
noncomputable def unitaryWithFirstCol {M : ℕ} [NeZero M] (u : Fin M → ℂ)
    (_hu : ∑ i : Fin M, ‖u i‖ ^ 2 = 1) :
    PiLp 2 (fun _ : Fin M ↦ ℂ) →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin M ↦ ℂ) :=
  let i₀ : Fin M := ⟨0, NeZero.pos M⟩
  let phase : ℂ := unitPhase (u i₀)
  let e₀ : Fin M → ℂ := Pi.single i₀ phase
  if hcol : u = e₀ then diagZeroPhaseLI phase (norm_unitPhase (u i₀))
  else
    let v : Fin M → ℂ := fun i ↦ u i - e₀ i
    householderStepLI phase (norm_unitPhase (u i₀)) v
      (Complex.ofReal_ne_zero.mpr (sum_norm_sq_pos_of_ne hcol).ne')
      (vecInner_self_eq_ofReal_sum v)

/-- `unitaryWithFirstCol u hu` sends the first standard basis vector $\ket{0}$ to $u$. -/
theorem unitaryWithFirstCol_apply_single_zero {M : ℕ} [NeZero M] (u : Fin M → ℂ)
    (hu : ∑ i : Fin M, ‖u i‖ ^ 2 = 1) :
    (unitaryWithFirstCol u hu (WithLp.toLp 2 (Pi.single ⟨0, NeZero.pos M⟩ 1))).ofLp = u := by
  let i₀ : Fin M := ⟨0, NeZero.pos M⟩
  let phase : ℂ := unitPhase (u i₀)
  let e₀ : Fin M → ℂ := Pi.single i₀ phase
  let x₀ : Fin M → ℂ := Pi.single i₀ (1 : ℂ)
  unfold unitaryWithFirstCol; dsimp only
  split_ifs with hcol
  · ext i
    simp only [diagZeroPhaseLI, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    conv_rhs => rw [hcol]
    by_cases hi : i = (0 : Fin M)
    · subst hi; simp
    · simp [hi]
  · let v : Fin M → ℂ := fun i ↦ u i - e₀ i
    let nv2 : ℝ := ∑ i : Fin M, ‖v i‖ ^ 2
    let r : ℝ := ‖u i₀‖
    have hnv2_eq : (nv2 : ℂ) = 2 * (1 - (r : ℂ)) := by
      rw [← vecInner_self_eq_ofReal_sum v]; exact householder_diff_vecInner_self u hu
    have h1r_ne : (1 : ℂ) - (r : ℂ) ≠ 0 := fun h0 ↦
      Complex.ofReal_ne_zero.mpr (sum_norm_sq_pos_of_ne hcol).ne' (by rw [hnv2_eq, h0, mul_zero])
    have hvx : vecInner v x₀ = star (u i₀) - star phase := by
      simp only [vecInner, v, e₀, x₀]; rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hi; simp [hi]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hphase_vx : phase * vecInner v x₀ = -(1 - (r : ℂ)) := by
      rw [hvx, mul_sub, mul_comm phase (star (u i₀)), star_mul_unitPhase (u i₀),
        unitPhase_mul_star_self (u i₀)]; ring
    have hcoeff : phase * ((2 : ℂ) / (nv2 : ℂ) * vecInner v x₀) = -1 := by
      calc phase * ((2 : ℂ) / (nv2 : ℂ) * vecInner v x₀)
          = ((2 : ℂ) / (nv2 : ℂ)) * (phase * vecInner v x₀) := by ring
        _ = ((2 : ℂ) / (2 * (1 - (r : ℂ)))) * (-(1 - (r : ℂ))) := by rw [hnv2_eq, hphase_vx]
        _ = -1 := by field_simp [h1r_ne]
    ext i
    simp only [householderStepLI, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    change phase * (x₀ i - ((2 : ℂ) / (nv2 : ℂ) * vecInner v x₀) * v i) = u i
    calc phase * (x₀ i - ((2 : ℂ) / (nv2 : ℂ) * vecInner v x₀) * v i)
        = phase * x₀ i - (phase * ((2 : ℂ) / (nv2 : ℂ) * vecInner v x₀)) * v i := by ring
      _ = e₀ i - (-1) * (u i - e₀ i) := by
          rw [hcoeff]; by_cases hi : i = i₀
          · subst hi; simp [x₀, e₀, v, phase]
          · simp [x₀, e₀, v, hi]
      _ = u i := by ring

end HouseholderUnitary

section ShiftLCU

/-- Right Prepare amplitude vector $\lambda^{-1/2} \sum_{t \in T} \sqrt{|c_t|} \ket{t}$. -/
noncomputable def rightStateVec {d : ℕ} (S : ShiftStencil d)
    (_hlam : 0 < subnormalization S) (k : Fin (2 ^ ancillaQubits S)) : ℂ :=
  if hk : k.val < S.offsets.card then
    (((Real.sqrt ‖S.coeff (S.offsets.equivFin.symm ⟨k.val, hk⟩).1‖ /
        Real.sqrt (subnormalization S)) : ℝ) : ℂ)
  else 0

/-- Left Prepare amplitude vector $\lambda^{-1/2} \sum_{t \in T} \sqrt{|c_t|} e^{-i\phi_t}
\ket{t}$. -/
noncomputable def leftStateVec {d : ℕ} (S : ShiftStencil d)
    (_hlam : 0 < subnormalization S) (k : Fin (2 ^ ancillaQubits S)) : ℂ :=
  if hk : k.val < S.offsets.card then
    let t := (S.offsets.equivFin.symm ⟨k.val, hk⟩).1
    (((Real.sqrt ‖S.coeff t‖ / Real.sqrt (subnormalization S)) : ℝ) : ℂ) *
      star (unitPhase (S.coeff t))
  else 0

private noncomputable def offsetAncillaEmb {d : ℕ} (S : ShiftStencil d) :
    S.offsets ↪ Fin (2 ^ ancillaQubits S) :=
  ⟨fun t ↦ Fin.castLE (card_offsets_le_two_pow_ancillaQubits S) (S.offsets.equivFin t),
    (Fin.castLE_injective (card_offsets_le_two_pow_ancillaQubits S)).comp
      S.offsets.equivFin.injective⟩

private lemma sum_ancilla_eq_sum_offsets {d : ℕ} (S : ShiftStencil d)
    {α : Type*} [AddCommMonoid α] (f : Fin (2 ^ ancillaQubits S) → α)
    (hf : ∀ k : Fin (2 ^ ancillaQubits S), ¬ k.val < S.offsets.card → f k = 0) :
    ∑ k : Fin (2 ^ ancillaQubits S), f k = ∑ t : S.offsets, f (offsetAncillaEmb S t) := by
  rw [← Finset.sum_map Finset.univ (offsetAncillaEmb S) f]
  refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
  exact hf k fun hlt ↦ hk (Finset.mem_map.mpr
    ⟨S.offsets.equivFin.symm ⟨k.val, hlt⟩, Finset.mem_univ _, by ext; simp [offsetAncillaEmb]⟩)

lemma rightStateVec_norm_sq {d : ℕ} (S : ShiftStencil d) (hlam : 0 < subnormalization S) :
    ∑ k : Fin (2 ^ ancillaQubits S), ‖rightStateVec S hlam k‖ ^ 2 = 1 := by
  rw [sum_ancilla_eq_sum_offsets S _ (fun k hnot ↦ by simp [rightStateVec, hnot])]
  have hterm : ∀ t : S.offsets,
      ‖rightStateVec S hlam (offsetAncillaEmb S t)‖ ^ 2 = ‖S.coeff t.1‖ / subnormalization S := by
    intro t
    have hlt : (offsetAncillaEmb S t).val < S.offsets.card := (S.offsets.equivFin t).isLt
    have hsymm : S.offsets.equivFin.symm ⟨(offsetAncillaEmb S t).val, hlt⟩ = t := by
      apply S.offsets.equivFin.injective; ext; simp [offsetAncillaEmb]
    simp only [rightStateVec, hlt, ↓reduceDIte, hsymm, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
      div_pow, Real.sq_sqrt (norm_nonneg _), Real.sq_sqrt hlam.le]
  simp_rw [hterm]
  rw [← Finset.sum_div, Finset.sum_coe_sort S.offsets (fun t ↦ ‖S.coeff t‖), ← subnormalization_def,
    div_self hlam.ne']

lemma leftStateVec_norm_sq {d : ℕ} (S : ShiftStencil d) (hlam : 0 < subnormalization S) :
    ∑ k : Fin (2 ^ ancillaQubits S), ‖leftStateVec S hlam k‖ ^ 2 = 1 := by
  have hnorm : ∀ k : Fin (2 ^ ancillaQubits S),
      ‖leftStateVec S hlam k‖ ^ 2 = ‖rightStateVec S hlam k‖ ^ 2 := by
    intro k; unfold leftStateVec rightStateVec; split_ifs <;> simp [norm_unitPhase]
  simp_rw [hnorm]; exact rightStateVec_norm_sq S hlam

/-- Right Prepare unitary $\mathrm{PREP}_R$ on $\mathcal{H}_a$, mapping $\ket{0}^{\otimes m_a}$
to $\lambda^{-1/2} \sum_{t \in T} \sqrt{|c_t|} \ket{t}$ (**Proposition 5.2**). -/
noncomputable def prepRightUnitary {d : ℕ} (S : ShiftStencil d) (hlam : 0 < subnormalization S) :
    AncillaSpace (ancillaQubits S) →ₗᵢ[ℂ] AncillaSpace (ancillaQubits S) :=
  unitaryWithFirstCol (rightStateVec S hlam) (rightStateVec_norm_sq S hlam)

/-- Left Prepare unitary $\mathrm{PREP}_L$ on $\mathcal{H}_a$, mapping $\ket{0}^{\otimes m_a}$
to $\lambda^{-1/2} \sum_{t \in T} \sqrt{|c_t|} e^{-i\phi_t} \ket{t}$ (**Proposition 5.2**). -/
noncomputable def prepLeftUnitary {d : ℕ} (S : ShiftStencil d) (hlam : 0 < subnormalization S) :
    AncillaSpace (ancillaQubits S) →ₗᵢ[ℂ] AncillaSpace (ancillaQubits S) :=
  unitaryWithFirstCol (leftStateVec S hlam) (leftStateVec_norm_sq S hlam)

/-- Linear isometry equivalence underlying `prepLeftUnitary`, providing $\mathrm{PREP}_L^\dagger$
via `.symm`. -/
noncomputable def prepLeftEquiv {d : ℕ} (S : ShiftStencil d) (hlam : 0 < subnormalization S) :
    AncillaSpace (ancillaQubits S) ≃ₗᵢ[ℂ] AncillaSpace (ancillaQubits S) :=
  LinearIsometryEquiv.ofSurjective (prepLeftUnitary S hlam)
    (LinearMap.injective_iff_surjective.mp (prepLeftUnitary S hlam).injective)

/-- Lift an ancilla unitary $U_A$ to $U_A \otimes I$ on `JointSpace m_a d N`. -/
noncomputable def ancillaKronId (m_a d N : ℕ) [NeZero N]
    (U_A : AncillaSpace m_a →ₗᵢ[ℂ] AncillaSpace m_a) :
    JointSpace m_a d N →ₗᵢ[ℂ] JointSpace m_a d N where
  toFun Φ := WithLp.toLp 2 (fun p ↦ (U_A (WithLp.toLp 2 (fun a ↦ Φ.ofLp (a, p.2)))).ofLp p.1)
  map_add' Φ₁ Φ₂ := by
    ext p; dsimp only
    have h : (WithLp.toLp 2 (fun a ↦ (Φ₁ + Φ₂).ofLp (a, p.2)) : AncillaSpace m_a) =
        WithLp.toLp 2 (fun a ↦ Φ₁.ofLp (a, p.2)) + WithLp.toLp 2 (fun a ↦ Φ₂.ofLp (a, p.2)) := by
      ext a; rfl
    rw [h, map_add]; rfl
  map_smul' c Φ := by
    ext p; dsimp only
    have h : (WithLp.toLp 2 (fun a ↦ (c • Φ).ofLp (a, p.2)) : AncillaSpace m_a) =
        c • WithLp.toLp 2 (fun a ↦ Φ.ofLp (a, p.2)) := by
      ext a; rfl
    rw [h, map_smul]; rfl
  norm_map' Φ := by
    simp only [PiLp.norm_eq_of_L2]; congr 1
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2)
      (U_A.norm_map (WithLp.toLp 2 (fun a ↦ Φ.ofLp (a, j))))
    simp only [PiLp.norm_eq_of_L2] at hsq
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq

private lemma ancillaKronId_apply (m_a d N : ℕ) [NeZero N]
    (U_A : AncillaSpace m_a →ₗᵢ[ℂ] AncillaSpace m_a)
    (Φ : JointSpace m_a d N) (a : Fin (2 ^ m_a)) (j : Fin d → ZMod N) :
    (ancillaKronId m_a d N U_A Φ).ofLp (a, j) =
      (U_A (WithLp.toLp 2 (fun b ↦ Φ.ofLp (b, j)))).ofLp a := by rfl

/-- Controlled-shift Select unitary $\mathrm{SEL} = \sum_{t \in T} \ket{t}\bra{t} \otimes S_t$
on $\mathcal{H}_a \otimes \ell^2(G_N)$, acting as the identity on unused ancilla indices
$\ge |T|$ (**Proposition 5.2**). -/
noncomputable def selectUnitary (d N : ℕ) [NeZero N] (S : ShiftStencil d) :
    JointSpace (ancillaQubits S) d N →ₗᵢ[ℂ] JointSpace (ancillaQubits S) d N where
  toFun Φ := WithLp.toLp 2 (fun p ↦
    if hp : p.1.val < S.offsets.card then
      Φ.ofLp (p.1, fun i ↦ p.2 i - ((S.offsets.equivFin.symm ⟨p.1.val, hp⟩).1 i : ZMod N))
    else Φ.ofLp p)
  map_add' _ _ := by ext p; simp only [WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> rfl
  map_smul' _ _ := by
    ext p; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> rfl
  norm_map' Φ := by
    simp only [PiLp.norm_eq_of_L2]; congr 1
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a.val < S.offsets.card
    · let t := (S.offsets.equivFin.symm ⟨a.val, ha⟩).1
      refine Fintype.sum_equiv (Equiv.subRight (fun i ↦ (t i : ZMod N)))
        (fun j ↦ ‖(if hp : a.val < S.offsets.card then
          Φ.ofLp (a, fun i ↦ j i - ((S.offsets.equivFin.symm ⟨a.val, hp⟩).1 i : ZMod N))
          else Φ.ofLp (a, j))‖ ^ 2)
        (fun j ↦ ‖Φ.ofLp (a, j)‖ ^ 2) fun j ↦ ?_
      simp only [ha, ↓reduceDIte, t]; rfl
    · refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [ha]

/-- Coordinate evaluation of `selectUnitary`. -/
@[simp]
theorem selectUnitary_apply (d N : ℕ) [NeZero N] (S : ShiftStencil d)
    (Φ : JointSpace (ancillaQubits S) d N)
    (a : Fin (2 ^ ancillaQubits S)) (j : Fin d → ZMod N) :
    (selectUnitary d N S Φ).ofLp (a, j) =
      if ha : a.val < S.offsets.card then
        Φ.ofLp (a, fun i ↦ j i - ((S.offsets.equivFin.symm ⟨a.val, ha⟩).1 i : ZMod N))
      else Φ.ofLp (a, j) := by rfl

/-- Full Prepare-Select shift-LCU unitary $U = (\mathrm{PREP}_L^\dagger \otimes I)\,
\mathrm{SEL}\, (\mathrm{PREP}_R \otimes I)$ on $\mathcal{H}_a \otimes \ell^2(G_N)$
(**Proposition 5.2**). -/
noncomputable def shiftLCUUnitary (d N : ℕ) [NeZero N] (S : ShiftStencil d)
    (hlam : 0 < subnormalization S) :
    JointSpace (ancillaQubits S) d N →ₗᵢ[ℂ] JointSpace (ancillaQubits S) d N :=
  (ancillaKronId (ancillaQubits S) d N (prepLeftEquiv S hlam).symm.toLinearIsometry).comp
    ((selectUnitary d N S).comp
      (ancillaKronId (ancillaQubits S) d N (prepRightUnitary S hlam)))

private lemma inner_single_zero_eq (m_a : ℕ) (x : AncillaSpace m_a) :
    ⟪(WithLp.toLp 2 (Pi.single (ancillaZeroIdx m_a) (1 : ℂ)) : AncillaSpace m_a), x⟫_ℂ =
      x.ofLp (ancillaZeroIdx m_a) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  rw [Finset.sum_congr rfl (fun a _ ↦ mul_comm _ _), Finset.sum_eq_single (ancillaZeroIdx m_a)]
  · simp
  · intro a _ ha; simp [Pi.single_eq_of_ne ha]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

private lemma prepLeft_symm_apply_zero {d : ℕ} (S : ShiftStencil d)
    (hlam : 0 < subnormalization S) (y : AncillaSpace (ancillaQubits S)) :
    ((prepLeftEquiv S hlam).symm y).ofLp (ancillaZeroIdx (ancillaQubits S)) =
      ∑ a : Fin (2 ^ ancillaQubits S), star (leftStateVec S hlam a) * y.ofLp a := by
  let e₀ : AncillaSpace (ancillaQubits S) :=
    WithLp.toLp 2 (Pi.single (ancillaZeroIdx (ancillaQubits S)) (1 : ℂ))
  have hinner := (prepLeftEquiv S hlam).inner_map_map e₀ ((prepLeftEquiv S hlam).symm y)
  rw [LinearIsometryEquiv.apply_symm_apply] at hinner
  have hev : (prepLeftEquiv S hlam e₀).ofLp = leftStateVec S hlam := by
    rw [prepLeftEquiv, LinearIsometryEquiv.coe_ofSurjective]
    exact unitaryWithFirstCol_apply_single_zero
      (leftStateVec S hlam) (leftStateVec_norm_sq S hlam)
  rw [← inner_single_zero_eq (ancillaQubits S) ((prepLeftEquiv S hlam).symm y), ← hinner]
  simp only [PiLp.inner_apply, RCLike.inner_apply, hev]
  exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _

/-- Post-selection identity for the Prepare-Select shift-LCU circuit:
$(\bra{0}^{\otimes m_a} \otimes I) U (\ket{0}^{\otimes m_a} \otimes I) \psi =
\lambda^{-1} A_h \psi$. -/
theorem shiftLCUUnitary_postSelect (d N : ℕ) [NeZero N] (S : ShiftStencil d)
    (hlam : 0 < subnormalization S) (ψ : SystemSpace d N) :
    ancillaPostSelect (ancillaQubits S) d N
      (shiftLCUUnitary d N S hlam (ancillaPrepEmbed (ancillaQubits S) d N ψ)) =
      ((subnormalization S : ℂ)⁻¹) • stencilCLM d N S ψ := by
  ext j
  have hprepR : ∀ (a : Fin (2 ^ ancillaQubits S)) (k : Fin d → ZMod N),
      (ancillaKronId (ancillaQubits S) d N (prepRightUnitary S hlam)
        (ancillaPrepEmbed (ancillaQubits S) d N ψ)).ofLp (a, k) =
        rightStateVec S hlam a * ψ.ofLp k := by
    intro a k
    have hslice : (WithLp.toLp 2 (fun b ↦
          (ancillaPrepEmbed (ancillaQubits S) d N ψ).ofLp (b, k)) :
          AncillaSpace (ancillaQubits S)) =
        ψ.ofLp k • WithLp.toLp 2 (Pi.single (ancillaZeroIdx (ancillaQubits S)) 1) := by
      ext b; by_cases hb : b = ancillaZeroIdx (ancillaQubits S) <;> simp [hb]
    rw [ancillaKronId_apply, hslice, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      mul_comm]
    exact congrArg (· * ψ.ofLp k) (congrFun (unitaryWithFirstCol_apply_single_zero
      (rightStateVec S hlam) (rightStateVec_norm_sq S hlam)) a)
  let Φ₃ := selectUnitary d N S
    (ancillaKronId (ancillaQubits S) d N (prepRightUnitary S hlam)
      (ancillaPrepEmbed (ancillaQubits S) d N ψ))
  have hΦ₃ : ∀ a : Fin (2 ^ ancillaQubits S),
      Φ₃.ofLp (a, j) = if ha : a.val < S.offsets.card then
          rightStateVec S hlam a *
            ψ.ofLp (fun i ↦ j i - ((S.offsets.equivFin.symm ⟨a.val, ha⟩).1 i : ZMod N))
        else 0 := by
    intro a; dsimp only [Φ₃]; rw [selectUnitary_apply]
    split_ifs with ha
    · rw [hprepR]
    · rw [hprepR]; simp [rightStateVec, ha]
  rw [ancillaPostSelect_apply]
  change ((prepLeftEquiv S hlam).symm (WithLp.toLp 2 (fun a ↦ Φ₃.ofLp (a, j)))).ofLp
    (ancillaZeroIdx (ancillaQubits S)) = _
  rw [prepLeft_symm_apply_zero,
    sum_ancilla_eq_sum_offsets S _ (fun a hnot ↦ by simp [hΦ₃ a, hnot])]
  have hterm : ∀ t : S.offsets,
      star (leftStateVec S hlam (offsetAncillaEmb S t)) * Φ₃.ofLp (offsetAncillaEmb S t, j) =
        (subnormalization S : ℂ)⁻¹ *
          (S.coeff t.1 * ψ.ofLp (fun i ↦ j i - (t.1 i : ZMod N))) := by
    intro t
    have hlt : (offsetAncillaEmb S t).val < S.offsets.card := (S.offsets.equivFin t).isLt
    have hsymm : S.offsets.equivFin.symm ⟨(offsetAncillaEmb S t).val, hlt⟩ = t := by
      apply S.offsets.equivFin.injective; ext; simp [offsetAncillaEmb]
    rw [hΦ₃ (offsetAncillaEmb S t)]
    simp only [leftStateVec, rightStateVec, hlt, ↓reduceDIte, hsymm, star_mul, Complex.star_def,
      Complex.conj_ofReal, starRingEnd_self_apply]
    have hsq : (((Real.sqrt ‖S.coeff t.1‖ / Real.sqrt (subnormalization S)) : ℝ) : ℂ) *
          (((Real.sqrt ‖S.coeff t.1‖ / Real.sqrt (subnormalization S)) : ℝ) : ℂ) =
          ((‖S.coeff t.1‖ : ℂ) * (subnormalization S : ℂ)⁻¹) := by
      rw [← Complex.ofReal_mul, ← sq, div_pow, Real.sq_sqrt (norm_nonneg _),
        Real.sq_sqrt hlam.le, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]
    calc unitPhase (S.coeff t.1) *
          (((Real.sqrt ‖S.coeff t.1‖ / Real.sqrt (subnormalization S)) : ℝ) : ℂ) *
          ((((Real.sqrt ‖S.coeff t.1‖ / Real.sqrt (subnormalization S)) : ℝ) : ℂ) *
            ψ.ofLp (fun i ↦ j i - (t.1 i : ZMod N)))
        = (subnormalization S : ℂ)⁻¹ * (((‖S.coeff t.1‖ : ℂ) * unitPhase (S.coeff t.1)) *
            ψ.ofLp (fun i ↦ j i - (t.1 i : ZMod N))) := by
          linear_combination
            (unitPhase (S.coeff t.1) * ψ.ofLp (fun i ↦ j i - (t.1 i : ZMod N))) * hsq
      _ = (subnormalization S : ℂ)⁻¹ *
            (S.coeff t.1 * ψ.ofLp (fun i ↦ j i - (t.1 i : ZMod N))) := by rw [norm_mul_unitPhase]
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_coe_sort S.offsets
    (fun t ↦ S.coeff t * ψ.ofLp (fun i ↦ j i - (t i : ZMod N))),
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, stencilCLM_apply]

/-- **Proposition 5.2** (`prop:be-shiftlcu`): for any shift stencil $S$ with $\lambda > 0$,
`shiftLCUUnitary d N S hlam` is an exact $(\lambda, m_a, 0)$ block encoding of $A_h$. -/
theorem shiftLCUUnitary_isBlockEncoding (d N : ℕ) [NeZero N] (S : ShiftStencil d)
    (hlam : 0 < subnormalization S) :
    IsBlockEncoding d N (stencilCLM d N S) (subnormalization S) (ancillaQubits S) 0
      (shiftLCUUnitary d N S hlam) := by
  refine ⟨hlam.le, le_rfl, ?_⟩
  have hzero : stencilCLM d N S - (subnormalization S : ℂ) •
      (ancillaPostSelect (ancillaQubits S) d N).comp
        ((shiftLCUUnitary d N S hlam).toContinuousLinearMap.comp
          (ancillaPrepEmbed (ancillaQubits S) d N).toContinuousLinearMap) = 0 := by
    ext ψ j
    simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, shiftLCUUnitary_postSelect, smul_smul,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hlam.ne'), one_smul, sub_self, zero_apply]
  rw [hzero, norm_zero]

/-- Degenerate zero-subnormalization case ($\lambda = 0$): when all stencil coefficients vanish,
the identity unitary provides an exact $(0, m_a, 0)$ block encoding of $A_h = 0$. -/
theorem exists_blockEncoding_of_subnormalization_eq_zero (d N : ℕ) [NeZero N] (S : ShiftStencil d)
    (hlam : subnormalization S = 0) :
    ∃ U : JointSpace (ancillaQubits S) d N →ₗᵢ[ℂ] JointSpace (ancillaQubits S) d N,
      IsBlockEncoding d N (stencilCLM d N S) 0 (ancillaQubits S) 0 U := by
  refine ⟨LinearIsometry.id, le_rfl, le_rfl, ?_⟩
  have hc := (subnormalization_eq_zero_iff S).mp hlam
  have hzero : stencilCLM d N S - ((0 : ℝ) : ℂ) •
      (ancillaPostSelect (ancillaQubits S) d N).comp
        ((LinearIsometry.id : JointSpace (ancillaQubits S) d N →ₗᵢ[ℂ]
            JointSpace (ancillaQubits S) d N).toContinuousLinearMap.comp
          (ancillaPrepEmbed (ancillaQubits S) d N).toContinuousLinearMap) = 0 := by
    ext ψ j; simp [stencilCLM_apply, hc]
  rw [hzero, norm_zero]

end ShiftLCU

section SuccessProbability

/-- Post-selection success probability $p_{\mathrm{succ}}(\ket{v}) :=
\|(\bra{0}^{\otimes m_a} \otimes I) U (\ket{0}^{\otimes m_a} \otimes I) \ket{v}\|_2^2$. -/
noncomputable def postSelectProb (m_a d N : ℕ) [NeZero N]
    (U : JointSpace m_a d N →ₗᵢ[ℂ] JointSpace m_a d N) (v : SystemSpace d N) : ℝ :=
  ‖ancillaPostSelect m_a d N (U (ancillaPrepEmbed m_a d N v))‖ ^ 2

/-- Definitional formula for `postSelectProb`. -/
theorem postSelectProb_def (m_a d N : ℕ) [NeZero N]
    (U : JointSpace m_a d N →ₗᵢ[ℂ] JointSpace m_a d N) (v : SystemSpace d N) :
    postSelectProb m_a d N U v =
      ‖ancillaPostSelect m_a d N (U (ancillaPrepEmbed m_a d N v))‖ ^ 2 := by rfl

/-- For any unitary $U$ and input $\ket{v}$, $p_{\mathrm{succ}}(\ket{v}) \le \|v\|_2^2$. -/
theorem postSelectProb_le_norm_sq (m_a d N : ℕ) [NeZero N]
    (U : JointSpace m_a d N →ₗᵢ[ℂ] JointSpace m_a d N) (v : SystemSpace d N) :
    postSelectProb m_a d N U v ≤ ‖v‖ ^ 2 := by
  have h1 : ‖ancillaPostSelect m_a d N (U (ancillaPrepEmbed m_a d N v))‖ ≤ ‖v‖ :=
    (norm_ancillaPostSelect_apply_le _ _ _ _).trans_eq
      ((U.norm_map _).trans ((ancillaPrepEmbed m_a d N).norm_map v))
  exact sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)])

/-- **Theorem 5.3** (`thm:success-closedform`, state part): for the shift-LCU block encoding,
post-selecting $\ket{0}^{\otimes m_a}$ produces $\lambda^{-1} A_h \ket{v}$. -/
theorem postSelectedState_shiftLCU_eq (d N : ℕ) [NeZero N] (S : ShiftStencil d)
    (hlam : 0 < subnormalization S) (v : SystemSpace d N) :
    ancillaPostSelect (ancillaQubits S) d N
      (shiftLCUUnitary d N S hlam (ancillaPrepEmbed (ancillaQubits S) d N v)) =
      ((subnormalization S : ℂ)⁻¹) • stencilCLM d N S v :=
  shiftLCUUnitary_postSelect d N S hlam v

/-- **Theorem 5.3** (`thm:success-closedform`, probability formula): for the shift-LCU block
encoding, $p_{\mathrm{succ}}(\ket{v}) = \|A_h \ket{v}\|_2^2 / \lambda^2$. -/
theorem postSelectProb_shiftLCU_eq_norm_sq (d N : ℕ) [NeZero N] (S : ShiftStencil d)
    (hlam : 0 < subnormalization S) (v : SystemSpace d N) :
    postSelectProb (ancillaQubits S) d N (shiftLCUUnitary d N S hlam) v =
      ‖stencilCLM d N S v‖ ^ 2 / (subnormalization S) ^ 2 := by
  rw [postSelectProb_def, postSelectedState_shiftLCU_eq d N S, norm_smul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg hlam.le, mul_pow, inv_pow, div_eq_inv_mul]

end SuccessProbability

section OperatorNormAndGap

/-- Fourier symbol supremum norm $\|\widehat{H}\|_\infty := \sup_{\theta \in [-\pi, \pi]^d}
|\widehat{H}(\theta)|$ (**Proposition 5.4**). -/
noncomputable def symbolSupNorm {d : ℕ} (S : ShiftStencil d) : ℝ :=
  sSup (Set.range fun θ : Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-Real.pi) Real.pi) ↦
    ‖fourierSymbol S θ.1‖)

/-- Definitional formula for `symbolSupNorm`. -/
theorem symbolSupNorm_def {d : ℕ} (S : ShiftStencil d) :
    symbolSupNorm S =
      sSup (Set.range fun θ : Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-Real.pi) Real.pi) ↦
        ‖fourierSymbol S θ.1‖) := by rfl

private lemma zero_mem_piBox (d : ℕ) :
    (0 : Fin d → ℝ) ∈ Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-Real.pi) Real.pi) :=
  fun _ _ ↦ ⟨neg_nonpos.mpr Real.pi_nonneg, Real.pi_nonneg⟩

private lemma bddAbove_range_fourierSymbol_piBox {d : ℕ} (S : ShiftStencil d) :
    BddAbove (Set.range fun θ : Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-Real.pi) Real.pi) ↦
      ‖fourierSymbol S θ.1‖) := by
  refine ⟨subnormalization S, ?_⟩
  rintro _ ⟨θ, rfl⟩; exact norm_fourierSymbol_le_subnormalization S θ.1

/-- On the compact box $[-\pi, \pi]^d$, $|\widehat{H}(\theta)| \le \|\widehat{H}\|_\infty$. -/
theorem norm_fourierSymbol_le_symbolSupNorm_of_mem_box {d : ℕ} (S : ShiftStencil d)
    {θ : Fin d → ℝ} (hθ : ∀ i, θ i ∈ Set.Icc (-Real.pi) Real.pi) :
    ‖fourierSymbol S θ‖ ≤ symbolSupNorm S :=
  le_csSup (bddAbove_range_fourierSymbol_piBox S) ⟨⟨θ, fun i _ ↦ hθ i⟩, rfl⟩

/-- The supremum norm $\|\widehat{H}\|_\infty$ is attained at some
$\theta^\star \in [-\pi, \pi]^d$. -/
theorem exists_mem_box_norm_fourierSymbol_eq_symbolSupNorm {d : ℕ} (S : ShiftStencil d) :
    ∃ θ : Fin d → ℝ, (∀ i, θ i ∈ Set.Icc (-Real.pi) Real.pi) ∧
      ‖fourierSymbol S θ‖ = symbolSupNorm S := by
  let box : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-Real.pi) Real.pi)
  have hcomp : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcont : Continuous (fun θ : Fin d → ℝ ↦ ‖fourierSymbol S θ‖) :=
    (contDiff_fourierSymbol S (n := 0)).continuous.norm
  have hne : ((fun θ : Fin d → ℝ ↦ ‖fourierSymbol S θ‖) '' box).Nonempty :=
    ⟨‖fourierSymbol S 0‖, 0, zero_mem_piBox d, rfl⟩
  have hmem := (hcomp.image hcont).sSup_mem hne
  have himg : ((fun θ : Fin d → ℝ ↦ ‖fourierSymbol S θ‖) '' box) =
      Set.range (fun θ : box ↦ ‖fourierSymbol S θ.1‖) := by ext y; simp
  rw [himg] at hmem
  rcases hmem with ⟨⟨θ, hθ⟩, hval⟩
  exact ⟨θ, fun i ↦ hθ i (Set.mem_univ i), hval⟩

/-- $\|\widehat{H}\|_\infty$ is always nonnegative. -/
theorem symbolSupNorm_nonneg {d : ℕ} (S : ShiftStencil d) : 0 ≤ symbolSupNorm S :=
  (norm_nonneg _).trans
    (norm_fourierSymbol_le_symbolSupNorm_of_mem_box S fun i ↦ zero_mem_piBox d i (Set.mem_univ i))

/-- **Proposition 5.4** (`prop:opnorm`, subnormalization gap):
$\|\widehat{H}\|_\infty \le \lambda$. -/
theorem symbolSupNorm_le_subnormalization {d : ℕ} (S : ShiftStencil d) :
    symbolSupNorm S ≤ subnormalization S := by
  refine csSup_le ⟨‖fourierSymbol S 0‖, ⟨⟨0, zero_mem_piBox d⟩, rfl⟩⟩ ?_
  rintro _ ⟨θ, rfl⟩; exact norm_fourierSymbol_le_subnormalization S θ.1

/-- **Proposition 5.4** (`prop:opnorm`, common-phase equality): if all terms
$c_t e^{-i \theta^\star \cdot t}$ share a common phase $e^{i\varphi}$ at some
$\theta^\star \in [-\pi, \pi]^d$, then $\|\widehat{H}\|_\infty = \lambda$. -/
theorem symbolSupNorm_eq_subnormalization_of_commonPhase {d : ℕ} (S : ShiftStencil d)
    (hphase : ∃ (θstar : Fin d → ℝ) (φ : ℝ),
      (∀ i, θstar i ∈ Set.Icc (-Real.pi) Real.pi) ∧
      ∀ t ∈ S.offsets,
        S.coeff t * Complex.exp (-Complex.I * ∑ i, (θstar i : ℂ) * (t i : ℂ)) =
          (‖S.coeff t‖ : ℂ) * Complex.exp (Complex.I * φ)) :
    symbolSupNorm S = subnormalization S := by
  rcases hphase with ⟨θstar, φ, hbox, hterms⟩
  refine le_antisymm (symbolSupNorm_le_subnormalization S) ?_
  have heval : fourierSymbol S θstar = (subnormalization S : ℂ) * Complex.exp (Complex.I * φ) := by
    rw [fourierSymbol_def, subnormalization_def, Complex.ofReal_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl hterms
  have hnorm : ‖fourierSymbol S θstar‖ = subnormalization S := by
    rw [heval, norm_mul, Complex.norm_real, Real.norm_of_nonneg (subnormalization_nonneg S),
      mul_comm (Complex.I : ℂ) (φ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
  exact hnorm.symm.trans_le (norm_fourierSymbol_le_symbolSupNorm_of_mem_box S hbox)

/-- **Proposition 5.4** (`prop:opnorm`, nonnegative coefficients): when $c_t \ge 0$ for all
$t \in T$, the common-phase condition holds at $\theta^\star = 0$ and
$\|\widehat{H}\|_\infty = \lambda$. -/
theorem symbolSupNorm_eq_subnormalization_of_nonneg {d : ℕ} (S : ShiftStencil d)
    (hnonneg : ∀ t ∈ S.offsets, 0 ≤ (S.coeff t).re ∧ (S.coeff t).im = 0) :
    symbolSupNorm S = subnormalization S := by
  refine symbolSupNorm_eq_subnormalization_of_commonPhase S ⟨0, 0,
    fun i ↦ zero_mem_piBox d i (Set.mem_univ i), fun t ht ↦ ?_⟩
  rcases hnonneg t ht with ⟨hre, him⟩
  have hc : S.coeff t = ((S.coeff t).re : ℂ) := Complex.ext rfl (by simp [him])
  have hnorm : ‖S.coeff t‖ = (S.coeff t).re := by
    rw [hc, Complex.norm_real]; exact Real.norm_of_nonneg hre
  rw [hnorm, hc]; simp

/-- **Remark 5.5** (`prop:opnorm` remark): for any exact $(\lambda', m_a, 0)$ block encoding $U'$
of $A$, the operator norm obeys $\|A\|_{\mathrm{op}} \le \lambda'$. -/
theorem opNorm_le_of_exactBlockEncoding (d N : ℕ) [NeZero N]
    (A : SystemSpace d N →L[ℂ] SystemSpace d N) (lam' : ℝ) (m_a : ℕ)
    (U' : JointSpace m_a d N →ₗᵢ[ℂ] JointSpace m_a d N)
    (hbe : IsBlockEncoding d N A lam' m_a 0 U') :
    ‖A‖ ≤ lam' := by
  rcases hbe with ⟨hlam', _, hnorm0⟩
  have hA : A = (lam' : ℂ) •
      (ancillaPostSelect m_a d N).comp
        (U'.toContinuousLinearMap.comp (ancillaPrepEmbed m_a d N).toContinuousLinearMap) :=
    sub_eq_zero.mp (norm_le_zero_iff.mp hnorm0)
  refine ContinuousLinearMap.opNorm_le_bound A hlam' fun v ↦ ?_
  rw [hA, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg hlam']
  exact mul_le_mul_of_nonneg_left
    ((norm_ancillaPostSelect_apply_le _ _ _ _).trans_eq
      ((U'.norm_map _).trans ((ancillaPrepEmbed m_a d N).norm_map v))) hlam'

end OperatorNormAndGap

end Papers.arxiv_2607_11596
