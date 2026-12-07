module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianhua Zheng, Yang Xu, Yidan Chen, Haibin
   Kan, Guangyue Han, "Generalized Rank Weight and Extended Generalized Poset Weight Defined For
   Codes Over Rings: A Galois Connection Approach", arXiv:2607.02377 (v4),
   https://arxiv.org/abs/2607.02377. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02377.ExtendedPosetGalois
import Mathlib.Tactic

/-!
# Wei-Type Duality for Extended Generalized Poset Weights (`arXiv:2607.02377v4`)

Formalization of Subsection 5.3 of Jianhua Zheng, Yang Xu, Yidan Chen, Haibin Kan, and Guangyue
Han, *Generalized Rank Weight and Extended Generalized Poset Weight Defined For Codes Over Rings: A
Galois Connection Approach* (`arXiv:2607.02377v4`), proved under standard Lean axioms.

## Main declarations

- **Code pairing and orthogonal duals**: `qfCodePairing`, `qfCodeDualRight`, `qfCodeDualLeft`,
  `orderDualCodeEquiv`, `qfCodeDualRightOrderDual`, `isBilinearPairing_qfCodePairing`,
  `isNondegeneratePairing_qfCodePairing`.
- **Dual ideal and subset tuples (`Lemma 5.2`)**: `dualIdealTuple`, `dualSubsetTuple`,
  `antitone_dualIdealTuple`, `antitone_dualSubsetTuple`,
  `deltaSubmodule_eq_qfCodeDualLeft_rhoSubmodule`.
- **Wei-type duality (`Theorem 5.2` and `Remark 5.3`)**: `isIntGaloisConnection_egpw_qf`,
  `egppRight_qfCodeDualRight_eq_dualProfile`, `weiSetA_inter_weiSetB_egpw_eq_empty`,
  `weiSetA_union_weiSetB_egpw_eq_Icc`, `weiSetA_egpw_singleton_top_partition`,
  `weiSetA_egpw_unit_step_partition`.
- **Non-semisimple quasi-Frobenius witness**: `zmod_four_egpw_wei_duality_witness`.

## Source correspondence

- **Subsection 5.3 preamble**: `qfCodePairing`, `isBilinearPairing_qfCodePairing`,
  `isNondegeneratePairing_qfCodePairing`, `qfCodeDualRight`, `qfCodeDualLeft`,
  `orderDualCodeEquiv`, `qfCodeDualRightOrderDual`.
- **Subsection 5.3, Lemma 5.2**: `dualIdealTuple`, `dualSubsetTuple`,
  `antitone_dualIdealTuple`, `antitone_dualSubsetTuple`,
  `deltaSubmodule_eq_qfCodeDualLeft_rhoSubmodule`.
- **Subsection 5.3, Theorem 5.2**: `isIntGaloisConnection_egpw_qf`,
  `egppRight_qfCodeDualRight_eq_dualProfile`, `weiSetA_inter_weiSetB_egpw_eq_empty`,
  `weiSetA_union_weiSetB_egpw_eq_Icc`.
- **Subsection 5.3, Remark 5.3** (which writes "Theorem 5.3" to refer to Theorem 5.2):
  `weiSetA_egpw_singleton_top_partition`, `weiSetA_egpw_unit_step_partition`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_02377

/-! ### Wei-type duality over quasi-Frobenius rings -/

/-- The coordinatewise multiplication inner product
$\langle \alpha, \beta \rangle = \sum_{t \in \Omega} \sum_{j = 1}^m \alpha_t(j) \beta_t(j)$ on
$(R^{[m]})^{\Omega}$. -/
def qfCodePairing (Ω : Type*) (m : ℕ) (R : Type*) [Fintype Ω] [Ring R] :
    (Ω → Fin m → R) → (Ω → Fin m → R) → R :=
  Ring.piPairing Ω (Ring.piPairing (Fin m) (Ring.mulPairing R))

theorem qfCodePairing_def (Ω : Type*) (m : ℕ) (R : Type*) [Fintype Ω] [Ring R] :
    qfCodePairing Ω m R = Ring.piPairing Ω (Ring.piPairing (Fin m) (Ring.mulPairing R)) := by rfl

@[simp, grind =] theorem qfCodePairing_apply {Ω : Type*} {m : ℕ} {R : Type*} [Fintype Ω]
    [Ring R] (α β : Ω → Fin m → R) :
    qfCodePairing Ω m R α β = ∑ t : Ω, ∑ j : Fin m, α t j * β t j := by simp [qfCodePairing_def]

/-- `qfCodePairing Ω m R` is an $(R, R)$-bilinear pairing. -/
theorem isBilinearPairing_qfCodePairing (Ω : Type*) (m : ℕ) (R : Type*) [Fintype Ω] [Ring R] :
    Ring.IsBilinearPairing R (qfCodePairing Ω m R) :=
  (Ring.isBilinearPairing_mulPairing R).piPairing.piPairing

/-- `qfCodePairing Ω m R` is nondegenerate for every unital ring $R$. -/
theorem isNondegeneratePairing_qfCodePairing (Ω : Type*) (m : ℕ) (R : Type*)
    [Fintype Ω] [Ring R] : Ring.IsNondegeneratePairing R (qfCodePairing Ω m R) :=
  ((Ring.isNondegeneratePairing_mulPairing R).piPairing).piPairing

/-- The right dual $D^{\bot}$ of $D \subseteq (R^{[m]})^{\Omega}$ with respect to
`qfCodePairing`. -/
def qfCodeDualRight {Ω : Type*} {m : ℕ} {R : Type*} [Fintype Ω] [Ring R]
    (D : Set (Ω → Fin m → R)) : Submodule Rᵐᵒᵖ (Ω → Fin m → R) :=
  Ring.rightOrthogonal (isBilinearPairing_qfCodePairing Ω m R) D

theorem qfCodeDualRight_def {Ω : Type*} {m : ℕ} {R : Type*} [Fintype Ω] [Ring R]
    (D : Set (Ω → Fin m → R)) :
    qfCodeDualRight D = Ring.rightOrthogonal (isBilinearPairing_qfCodePairing Ω m R) D := by rfl

@[simp, grind =] theorem mem_qfCodeDualRight {Ω : Type*} {m : ℕ} {R : Type*} [Fintype Ω]
    [Ring R] {D : Set (Ω → Fin m → R)} {β : Ω → Fin m → R} :
    β ∈ qfCodeDualRight D ↔ ∀ α ∈ D, qfCodePairing Ω m R α β = 0 := Ring.mem_rightOrthogonal _

/-- The left dual ${}^{\bot}D$ of $D \subseteq (R^{[m]})^{\Omega}$ with respect to
`qfCodePairing`. -/
def qfCodeDualLeft {Ω : Type*} {m : ℕ} {R : Type*} [Fintype Ω] [Ring R]
    (D : Set (Ω → Fin m → R)) : Submodule R (Ω → Fin m → R) :=
  Ring.leftOrthogonal (isBilinearPairing_qfCodePairing Ω m R) D

theorem qfCodeDualLeft_def {Ω : Type*} {m : ℕ} {R : Type*} [Fintype Ω] [Ring R]
    (D : Set (Ω → Fin m → R)) :
    qfCodeDualLeft D = Ring.leftOrthogonal (isBilinearPairing_qfCodePairing Ω m R) D := by rfl

@[simp, grind =] theorem mem_qfCodeDualLeft {Ω : Type*} {m : ℕ} {R : Type*} [Fintype Ω]
    [Ring R] {D : Set (Ω → Fin m → R)} {α : Ω → Fin m → R} :
    α ∈ qfCodeDualLeft D ↔ ∀ β ∈ D, qfCodePairing Ω m R α β = 0 := Ring.mem_leftOrthogonal _

/-- Canonical right-$R$-linear equivalence between $(\Omega^{\mathrm{od}} \to R^{[m]})$ and
$(\Omega \to R^{[m]})$ via `OrderDual.ofDual`. -/
def orderDualCodeEquiv (Ω : Type*) (m : ℕ) (R : Type*) [Ring R] :
    (Ωᵒᵈ → Fin m → R) ≃ₗ[Rᵐᵒᵖ] (Ω → Fin m → R) :=
  LinearEquiv.piCongrLeft' Rᵐᵒᵖ (fun _ ↦ Fin m → R) (OrderDual.ofDual (α := Ω))

theorem orderDualCodeEquiv_apply {Ω : Type*} {m : ℕ} {R : Type*} [Ring R]
    (β : Ωᵒᵈ → Fin m → R) (t : Ω) : orderDualCodeEquiv Ω m R β t = β (OrderDual.toDual t) := by rfl

/-- The right dual code $C^{\bot}$ transported to $\Omega^{\mathrm{od}} \to R^{[m]}$. -/
def qfCodeDualRightOrderDual {Ω : Type*} {m : ℕ} {R : Type*} [Fintype Ω] [Ring R]
    (C : Submodule R (Ω → Fin m → R)) : Submodule Rᵐᵒᵖ (Ωᵒᵈ → Fin m → R) :=
  (qfCodeDualRight (C : Set (Ω → Fin m → R))).comap (orderDualCodeEquiv Ω m R).toLinearMap

theorem mem_qfCodeDualRightOrderDual {Ω : Type*} {m : ℕ} {R : Type*} [Fintype Ω] [Ring R]
    {C : Submodule R (Ω → Fin m → R)} {β : Ωᵒᵈ → Fin m → R} :
    β ∈ qfCodeDualRightOrderDual C ↔
      orderDualCodeEquiv Ω m R β ∈ qfCodeDualRight (C : Set (Ω → Fin m → R)) := by rfl

/-- The dual left-ideal tuple $A_0 = R$ and $A_i = {}^{\dag} B_{s + 1 - i}$ for $i \in [1, s]$. -/
def dualIdealTuple {R : Type*} {s : ℕ} [Ring R] (B : Fin (s + 1) → Submodule Rᵐᵒᵖ R)
    (i : Fin (s + 1)) : Ideal R :=
  if _ : i.1 = 0 then ⊤ else Ring.leftAnnihilator (B ⟨s + 1 - i.1, by omega⟩ : Set R)

theorem dualIdealTuple_zero {R : Type*} {s : ℕ} [Ring R] (B : Fin (s + 1) → Submodule Rᵐᵒᵖ R) :
    dualIdealTuple B 0 = ⊤ := by simp [dualIdealTuple]

theorem dualIdealTuple_of_pos {R : Type*} {s : ℕ} [Ring R]
    (B : Fin (s + 1) → Submodule Rᵐᵒᵖ R) {i : Fin (s + 1)} (hi : 0 < i.1) :
    dualIdealTuple B i = Ring.leftAnnihilator (B ⟨s + 1 - i.1, by omega⟩ : Set R) := by
  simp [dualIdealTuple, Nat.ne_of_gt hi]

/-- The dual subset tuple $J_i = \Omega \setminus I_{s - i}$. -/
def dualSubsetTuple {Ω : Type*} {s : ℕ} (I : Fin (s + 1) → Set Ω) (i : Fin (s + 1)) : Set Ω :=
  Set.univ \ I (Fin.rev i)

@[simp, grind =] theorem mem_dualSubsetTuple {Ω : Type*} {s : ℕ} (I : Fin (s + 1) → Set Ω)
    (i : Fin (s + 1)) (t : Ω) : t ∈ dualSubsetTuple I i ↔ t ∉ I (Fin.rev i) := by
  simp [dualSubsetTuple]

/-- The dual ideal tuple `(A_0, ..., A_s)` is antitone when `B 0 = ⊤` and `B` is antitone. -/
theorem antitone_dualIdealTuple {R : Type*} {s : ℕ} [Ring R]
    {B : Fin (s + 1) → Submodule Rᵐᵒᵖ R} (hB : Antitone B) : Antitone (dualIdealTuple B) := by
  intro i j hij
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
  · have hi : i = 0 := Fin.ext hi0; subst hi; rw [dualIdealTuple_zero]; exact le_top
  · have hjpos : 0 < j.1 := lt_of_lt_of_le hipos hij
    rw [dualIdealTuple_of_pos B hipos, dualIdealTuple_of_pos B hjpos]
    exact Ring.leftAnnihilator_anti (SetLike.coe_subset_coe.mpr (hB (Fin.mk_le_mk.mpr (by omega))))

/-- The dual subset tuple $J_i = \Omega \setminus I_{s - i}$ is antitone when $I$ is antitone. -/
theorem antitone_dualSubsetTuple {Ω : Type*} {s : ℕ} {I : Fin (s + 1) → Set Ω} (hI : Antitone I) :
    Antitone (dualSubsetTuple I) := fun _ _ hij _ ht ↦ by
  simp only [mem_dualSubsetTuple] at ht ⊢; exact fun hmem ↦ ht (hI (Fin.rev_le_rev.mpr hij) hmem)

section WeiDualityQF

private lemma isFiniteLength_left_self {R : Type*} [Ring R] [Ring.IsQuasiFrobenius R] :
    IsFiniteLength R R :=
  let _ : IsArtinianRing R := Ring.IsQuasiFrobenius.isArtinianRing
  (isArtinianRing_iff_isFiniteLength R).mp inferInstance

private lemma isFiniteLength_op_self {R : Type*} [Ring R] [Ring.IsQuasiFrobenius R] :
    IsFiniteLength Rᵐᵒᵖ R :=
  let _ : IsArtinianRing Rᵐᵒᵖ := Ring.IsQuasiFrobenius.isArtinianRing_op
  (MulOpposite.opLinearEquiv Rᵐᵒᵖ).symm.isFiniteLength
    ((isArtinianRing_iff_isFiniteLength Rᵐᵒᵖ).mp inferInstance)

private lemma bimodLeftAnn_piFin_eq {R : Type*} (m : ℕ) [Ring R] (B : Set R) :
    bimodLeftAnn R (M := Fin m → R) B =
      Submodule.pi Set.univ (fun _ : Fin m ↦ Ring.leftAnnihilator B) := by
  ext u; simp only [mem_bimodLeftAnn, Submodule.mem_pi, Set.mem_univ, forall_const,
    Ring.mem_leftAnnihilator]
  exact ⟨fun h j b hb ↦ by
      have := congrFun (h b hb) j; simpa [MulOpposite.smul_eq_mul_unop] using this,
    fun h b hb ↦ funext fun j ↦ by simpa [MulOpposite.smul_eq_mul_unop] using h j b hb⟩

private lemma bimodRightAnn_piFin_eq {R : Type*} (m : ℕ) [Ring R] (A : Set R) :
    bimodRightAnn R (M := Fin m → R) A =
      Submodule.pi Set.univ (fun _ : Fin m ↦ Ring.rightAnnihilator A) := by
  ext u; simp only [mem_bimodRightAnn, Submodule.mem_pi, Set.mem_univ, forall_const,
    Ring.mem_rightAnnihilator]
  exact ⟨fun h j a ha ↦ by have := congrFun (h a ha) j; simpa using this,
    fun h a ha ↦ funext fun j ↦ by simpa using h j a ha⟩

private lemma toNat_length_piFin_submodule {K X : Type*} (m : ℕ) [Ring K]
    [AddCommGroup X] [Module K X] (hK : IsFiniteLength K X) (F : Submodule K X) :
    (Module.length K ↥(Submodule.pi Set.univ (fun _ : Fin m ↦ F))).toNat =
      m * (Module.length K F).toNat := by simpa using toNat_length_pi_univ hK (fun _ : Fin m ↦ F)

private lemma toNat_length_piFin_self {K X : Type*} (m : ℕ) [Ring K]
    [AddCommGroup X] [Module K X] :
    (Module.length K (Fin m → X)).toNat = m * (Module.length K X).toNat := by
  rw [toNat_length_pi_const_eq (K := K) (ι := Fin m) (X := X), Fintype.card_fin]

private lemma fiber_dual_eq_deltaFiber {R Ω : Type*} {m s : ℕ} [Ring R]
    [Ring.IsQuasiFrobenius R] {B : Fin (s + 1) → Submodule Rᵐᵒᵖ R} (hB0 : B 0 = ⊤)
    {I : Fin (s + 1) → Set Ω} (hI : Antitone I) (t : Ω) :
    Ring.leftOrthogonal ((Ring.isBilinearPairing_mulPairing R).piPairing (Ω := Fin m))
        (rhoFiber R (M := Fin m → R) (dualIdealTuple B) (dualSubsetTuple I) t :
          Set (Fin m → R)) =
      deltaFiber R (M := Fin m → R) B I t := by
  have hfinL := isFiniteLength_left_self (R := R)
  have hfinR := isFiniteLength_op_self (R := R)
  have hnd := Ring.isNondegeneratePairing_mulPairing R
  have hbilFin := (Ring.isBilinearPairing_mulPairing R).piPairing (Ω := Fin m)
  have hndFin := hnd.piPairing (Ω := Fin m)
  have hann_right : ∀ (i : Fin (s + 1)) (hi : i.1 ≠ 0),
      Ring.rightAnnihilator (dualIdealTuple B i : Set R) =
        B ⟨s + 1 - i.1, Nat.sub_lt (Nat.succ_pos s) (Nat.pos_of_ne_zero hi)⟩ := fun i hi ↦ by
    rw [dualIdealTuple_of_pos B (Nat.pos_of_ne_zero hi),
      ← Ring.leftOrthogonal_mulPairing (Ring.isBilinearPairing_mulPairing R),
      ← Ring.rightOrthogonal_mulPairing (Ring.isBilinearPairing_mulPairing R)]
    exact Ring.rightOrthogonal_leftOrthogonal hnd hfinL hfinR _
  by_cases ht_last : t ∈ I (Fin.last s)
  · have ht0 : t ∉ dualSubsetTuple I 0 := by
      rw [mem_dualSubsetTuple, Fin.rev_zero, not_not]; exact ht_last
    rw [deltaFiber_of_mem_last B hI ht_last, rhoFiber_of_notMem_zero _ ht0,
      dualIdealTuple_zero, bimodRightAnn_top]
    exact Ring.leftOrthogonal_bot hbilFin
  · by_cases ht0 : t ∉ I 0
    · have ht_last' : t ∈ dualSubsetTuple I (Fin.last s) := by
        rw [mem_dualSubsetTuple, Fin.rev_last]; exact ht0
      rw [deltaFiber_of_notMem_zero B ht0,
        rhoFiber_of_mem_last _ (antitone_dualSubsetTuple hI) ht_last', hB0, bimodLeftAnn_top]
      exact hndFin.leftOrthogonal_top
    · have hex : ∃ i : Fin s, t ∈ I i.castSucc \ I i.succ := by
        classical
        have hmem0 : t ∈ I 0 := not_not.mp ht0
        have hex_not : ∃ j : Fin (s + 1), t ∉ I j := ⟨Fin.last s, ht_last⟩
        let p := Fin.find (fun j : Fin (s + 1) ↦ t ∉ I j) hex_not
        have hp_not : t ∉ I p := Fin.find_spec hex_not
        have hp_pos : 0 < p.1 := Nat.pos_of_ne_zero fun h ↦
          hp_not ((Fin.ext (by simpa using h) : p = 0) ▸ hmem0)
        let i : Fin s := ⟨p.1 - 1, by omega⟩
        have hmem_pred : t ∈ I i.castSucc := by
          by_contra hnot
          have hle : p ≤ i.castSucc := Fin.find_le hnot
          have hle' : p.1 ≤ i.1 := hle
          simp only [i] at hle'; omega
        exact ⟨i, hmem_pred, (Fin.ext (by simp [i]; omega) : i.succ = p) ▸ hp_not⟩
      obtain ⟨i, hti⟩ := hex
      let j : Fin s := Fin.rev i
      have htj : t ∈ dualSubsetTuple I j.castSucc \ dualSubsetTuple I j.succ := by
        simp only [Set.mem_sdiff, mem_dualSubsetTuple, not_not]
        rw [show Fin.rev j.castSucc = i.succ from Fin.ext (by simp [j]; omega),
          show Fin.rev j.succ = i.castSucc from Fin.ext (by simp [j]; omega)]
        exact ⟨hti.2, hti.1⟩
      rw [deltaFiber_of_mem_sdiff B hI i hti,
        rhoFiber_of_mem_sdiff _ (antitone_dualSubsetTuple hI) j htj,
        bimodRightAnn_piFin_eq, bimodLeftAnn_piFin_eq,
        Ring.leftOrthogonal_piPairing (Ring.isBilinearPairing_mulPairing R)
          (fun _ : Fin m ↦ Ring.rightAnnihilator (dualIdealTuple B j.succ : Set R))]
      congr 1; funext _
      rw [Ring.leftOrthogonal_mulPairing (Ring.isBilinearPairing_mulPairing R),
        hann_right j.succ (Nat.succ_ne_zero _),
        show (⟨s + 1 - j.succ.1, Nat.sub_lt (Nat.succ_pos s) (Nat.succ_pos _)⟩ : Fin (s + 1)) =
          i.succ from Fin.ext (by simp [j, Fin.val_rev]; omega)]

end WeiDualityQF

/-- Dual block identification $\delta_{(B_0, \dots, B_s)}(I_0, \dots, I_s) =
{}^{\bot} \rho_{(A_0, \dots, A_s)}(J_0, \dots, J_s)$ over a quasi-Frobenius ring. -/
theorem deltaSubmodule_eq_qfCodeDualLeft_rhoSubmodule {R Ω : Type*} {m s : ℕ} [Ring R]
    [Ring.IsQuasiFrobenius R] [Fintype Ω] {B : Fin (s + 1) → Submodule Rᵐᵒᵖ R} (hB0 : B 0 = ⊤)
    (hB : Antitone B) {I : Fin (s + 1) → Set Ω} (hI : Antitone I) :
    deltaSubmodule R (M := Fin m → R) B I =
      qfCodeDualLeft (rhoSubmodule R (M := Fin m → R) (dualIdealTuple B)
        (dualSubsetTuple I) : Set (Ω → Fin m → R)) := by
  rw [qfCodeDualLeft_def,
    rhoSubmodule_eq_pi (antitone_dualIdealTuple hB),
    deltaSubmodule_eq_pi hB]
  have hswap :
      Ring.leftOrthogonal (isBilinearPairing_qfCodePairing Ω m R)
        (Submodule.pi Set.univ (rhoFiber R (M := Fin m → R) (dualIdealTuple B)
          (dualSubsetTuple I)) : Set (Ω → Fin m → R)) =
      Ring.leftOrthogonal ((Ring.isBilinearPairing_mulPairing R).piPairing.piPairing)
        (Submodule.pi Set.univ (rhoFiber R (M := Fin m → R) (dualIdealTuple B)
          (dualSubsetTuple I)) : Set (Ω → Fin m → R)) := by
    ext α; simp only [Ring.mem_leftOrthogonal, qfCodePairing_def]
  rw [hswap, Ring.leftOrthogonal_piPairing
    ((Ring.isBilinearPairing_mulPairing R).piPairing (Ω := Fin m))
    (rhoFiber R (M := Fin m → R) (dualIdealTuple B) (dualSubsetTuple I))]
  congr 1; funext t; exact (fiber_dual_eq_deltaFiber hB0 hI t).symm

section Theorem52

private lemma isIntGaloisConnection_congr {P Q : Set ℤ} {φ₁ φ₂ ψ₁ ψ₂ : ℤ → ℤ}
    (h : IsIntGaloisConnection P Q φ₁ ψ₁) (hφ : Set.EqOn φ₁ φ₂ P) (hψ : Set.EqOn ψ₁ ψ₂ Q) :
    IsIntGaloisConnection P Q φ₂ ψ₂ :=
  isIntGaloisConnection_iff.mpr ⟨fun _ ha ↦ hφ ha ▸ h.mapsTo_left ha,
    fun _ hb ↦ hψ hb ▸ h.mapsTo_right hb,
    fun _ ha _ hb ↦ by rw [← hφ ha, ← hψ hb]; exact h.le_iff_le ha hb⟩

private lemma rho_orderDual_eq_comap {R Ω : Type*} {m s : ℕ} [Ring R]
    (A : Fin (s + 1) → Ideal R) (J : Fin (s + 1) → Set Ωᵒᵈ) :
    rhoSubmodule R (M := Fin m → R) A J =
      (rhoSubmodule R (M := Fin m → R) A (fun i ↦ OrderDual.toDual (α := Ω) ⁻¹' J i)).comap
        (orderDualCodeEquiv Ω m R).toLinearMap := by
  ext β; simp only [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, mem_rhoSubmodule,
    Set.subset_def, mem_hammingSupport_leftSetMul, Set.mem_singleton_iff, exists_eq_left,
    Set.mem_preimage]
  exact ⟨fun h i t ⟨a, ha, hne⟩ ↦
      h i (OrderDual.toDual t) ⟨a, ha, by simpa [orderDualCodeEquiv_apply] using hne⟩,
    fun h i t ⟨a, ha, hne⟩ ↦
      h i (OrderDual.ofDual t) ⟨a, ha, by simpa [orderDualCodeEquiv_apply] using hne⟩⟩

private lemma toNat_length_comap_orderDual {R Ω : Type*} {m : ℕ} [Ring R]
    (U : Submodule Rᵐᵒᵖ (Ω → Fin m → R)) :
    (Module.length Rᵐᵒᵖ ↥(U.comap (orderDualCodeEquiv Ω m R).toLinearMap)).toNat =
      (Module.length Rᵐᵒᵖ ↥U).toNat := by
  let f := (orderDualCodeEquiv Ω m R).toLinearMap
  have hlen := ((U.comap f).equivMapOfInjective f (orderDualCodeEquiv Ω m R).injective).length_eq
  rw [Submodule.map_comap_eq_of_surjective (orderDualCodeEquiv Ω m R).surjective U] at hlen
  exact congrArg ENat.toNat hlen

private lemma isFiniteLength_pi_piFin {R Ω : Type*} [Ring R] [Ring.IsQuasiFrobenius R]
    [Finite Ω] (m : ℕ) :
    IsFiniteLength R (Ω → Fin m → R) ∧ IsFiniteLength Rᵐᵒᵖ (Ω → Fin m → R) :=
  ⟨isFiniteLength_fun (isFiniteLength_fun isFiniteLength_left_self),
    isFiniteLength_fun (isFiniteLength_fun isFiniteLength_op_self)⟩

private lemma b0_eq_top_of_lengths {R : Type*} {s w : ℕ} [Ring R] [Ring.IsQuasiFrobenius R]
    (hlenR : (Module.length R R).toNat = w * (s + 1)) {B : Fin (s + 1) → Submodule Rᵐᵒᵖ R}
    (hlenB : ∀ i : Fin (s + 1), (Module.length Rᵐᵒᵖ (B i)).toNat = (s + 1 - i.1) * w) :
    B 0 = ⊤ := by
  refine (Submodule.toNat_length_eq_iff_of_le (isFiniteLength_op_self (R := R)) le_top).mp ?_
  rw [Submodule.topEquiv.length_eq, ← Module.toNat_length_self_eq_toNat_length_op_self R,
    hlenB 0, hlenR, Fin.val_zero, Nat.sub_zero]; ring

private lemma egpwStepBoundLeft_eq_mul {R : Type*} {m s w : ℕ} [Ring R]
    [Ring.IsQuasiFrobenius R] (hlenR : (Module.length R R).toNat = w * (s + 1))
    {B : Fin (s + 1) → Submodule Rᵐᵒᵖ R}
    (hlenB : ∀ i : Fin (s + 1), (Module.length Rᵐᵒᵖ (B i)).toNat = (s + 1 - i.1) * w) :
    egpwStepBoundLeft R (Fin m → R) B = (m * w : ℤ) := by
  have hfinL := isFiniteLength_left_self (R := R)
  have hfinR := isFiniteLength_op_self (R := R)
  have hnd := Ring.isNondegeneratePairing_mulPairing R
  have hann_eq : ∀ i : Fin (s + 1),
      (Module.length R ↥(bimodLeftAnn R (M := Fin m → R) (B i : Set R))).toNat = m * (i.1 * w) :=
    fun i ↦ by
      rw [bimodLeftAnn_piFin_eq, toNat_length_piFin_submodule m hfinL,
        ← Ring.leftOrthogonal_mulPairing (Ring.isBilinearPairing_mulPairing R),
        Ring.toNat_length_leftOrthogonal hnd hfinL hfinR,
        ← Module.toNat_length_self_eq_toNat_length_op_self R, hlenB i, hlenR]
      congr 1; have hi := i.isLt
      rw [mul_comm w (s + 1), ← Nat.sub_mul, Nat.sub_sub_self (by omega)]
  have hM : (Module.length R (Fin m → R)).toNat = m * (w * (s + 1)) := by
    rw [toNat_length_piFin_self m, hlenR]
  rw [egpwStepBoundLeft_def]
  refine le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ ?_) ?_
  · rcases Finset.mem_insert.mp hx with rfl | hx_img
    · rw [hann_eq (Fin.last s), hM]; have : (Fin.last s).1 = s := rfl
      rw [this]; push_cast; linarith
    · rcases Finset.mem_image.mp hx_img with ⟨i, -, rfl⟩
      rw [hann_eq i.succ, hann_eq i.castSucc]
      simp only [Fin.val_succ, Fin.val_castSucc]; push_cast; linarith
  · have h1 : ((Module.length R (Fin m → R)).toNat : ℤ) - ((Module.length R
        ↥(bimodLeftAnn R (M := Fin m → R) (B (Fin.last s) : Set R))).toNat : ℤ) = (m * w : ℤ) := by
      rw [hann_eq (Fin.last s), hM]; have : (Fin.last s).1 = s := rfl
      rw [this]; push_cast; ring
    rw [← h1]; exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)

/-- Over a quasi-Frobenius ring $R$ with $\mathrm{len}(R) = w(s + 1)$ and
$\mathrm{len}_R(B_i) = (s + 1 - i)w$, $(\varphi, \psi)$ is a Galois connection between $[0, k]$
and $[0, (s + 1)n]$ with $\psi(0) = 0$ and $\psi(l) - \psi(l - 1) \le m w$, while $(\tau, \eta)$
is a Galois connection between $[0, m n \mathrm{len}(R) - k]$ and $[0, (s + 1)n]$. -/
theorem isIntGaloisConnection_egpw_qf {R Ω : Type*} {m s w : ℕ} [Ring R]
    [Ring.IsQuasiFrobenius R] [PartialOrder Ω] [Fintype Ω]
    (hlenR : (Module.length R R).toNat = w * (s + 1)) {B : Fin (s + 1) → Submodule Rᵐᵒᵖ R}
    (hB : Antitone B)
    (hlenB : ∀ i : Fin (s + 1), (Module.length Rᵐᵒᵖ (B i)).toNat = (s + 1 - i.1) * w)
    (C : Submodule R (Ω → Fin m → R)) :
    let k : ℤ := ((Module.length R C).toNat : ℤ)
    let totalLen : ℤ := (((s + 1) * Fintype.card Ω : ℕ) : ℤ)
    let dualLen : ℤ := ((m * Fintype.card Ω * (Module.length R R).toNat : ℕ) : ℤ) - k
    IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 totalLen) (egpwLeft B C) (egppLeft B C) ∧
      egppLeft B C 0 = 0 ∧
      (∀ l ∈ Set.Icc 1 totalLen, egppLeft B C l - egppLeft B C (l - 1) ≤ (m * w : ℤ)) ∧
      ((Module.length Rᵐᵒᵖ ↥(qfCodeDualRightOrderDual C)).toNat : ℤ) = dualLen ∧
      IsIntGaloisConnection (Set.Icc 0 dualLen) (Set.Icc 0 totalLen)
        (egpwRight (dualIdealTuple B) (qfCodeDualRightOrderDual C))
        (egppRight (dualIdealTuple B) (qfCodeDualRightOrderDual C)) := by
  have hfinL := isFiniteLength_left_self (R := R)
  have hfinLm : IsFiniteLength R (Fin m → R) := isFiniteLength_fun hfinL
  have hfinRm : IsFiniteLength Rᵐᵒᵖ (Fin m → R) := isFiniteLength_fun isFiniteLength_op_self
  have hPiL := (isFiniteLength_pi_piFin (R := R) (Ω := Ω) m).1
  have hPiR := (isFiniteLength_pi_piFin (R := R) (Ω := Ω) m).2
  have hdual_len : (Module.length Rᵐᵒᵖ ↥(qfCodeDualRightOrderDual C)).toNat =
      m * Fintype.card Ω * (Module.length R R).toNat - (Module.length R C).toNat := by
    rw [qfCodeDualRightOrderDual, toNat_length_comap_orderDual, qfCodeDualRight_def,
      Ring.toNat_length_rightOrthogonal (isNondegeneratePairing_qfCodePairing Ω m R) hPiL hPiR,
      toNat_length_pi_const_eq (K := R) (ι := Ω) (X := Fin m → R), toNat_length_piFin_self m]
    ring_nf
  have hdual_le : (Module.length R C).toNat ≤ m * Fintype.card Ω * (Module.length R R).toNat := by
    have hle := Submodule.toNat_length_le hPiL C
    rw [toNat_length_pi_const_eq (K := R) (ι := Ω) (X := Fin m → R),
      toNat_length_piFin_self m] at hle
    linarith
  have hdual_cast : ((Module.length Rᵐᵒᵖ ↥(qfCodeDualRightOrderDual C)).toNat : ℤ) =
      ((m * Fintype.card Ω * (Module.length R R).toNat : ℕ) : ℤ) -
        ((Module.length R C).toNat : ℤ) := by rw [hdual_len]; omega
  refine ⟨isIntGaloisConnection_egpwLeft hfinLm hB C,
    egppLeft_zero_of_zero_eq_top (b0_eq_top_of_lengths hlenR hlenB) hB C, fun l hl ↦ ?_,
    hdual_cast, ?_⟩
  · exact (egppLeft_step_le hfinLm hB C hl).trans_eq (egpwStepBoundLeft_eq_mul (m := m) hlenR hlenB)
  · have hgalR := isIntGaloisConnection_egpwRight hfinRm (antitone_dualIdealTuple hB)
      (qfCodeDualRightOrderDual C)
    rwa [hdual_cast, Fintype.card_orderDual Ω] at hgalR

private lemma ncard_preimage_equiv {α β : Type*} (e : α ≃ β) (s : Set β) :
    (e ⁻¹' s).ncard = s.ncard :=
  ((e.injective.injOn (s := e ⁻¹' s)).ncard_image.symm.trans (by rw [e.image_preimage]))

private lemma toNat_length_bimodRightAnn_dualIdealTuple {R : Type*} {m s w : ℕ} [Ring R]
    [Ring.IsQuasiFrobenius R] (hlenR : (Module.length R R).toNat = w * (s + 1))
    {B : Fin (s + 1) → Submodule Rᵐᵒᵖ R}
    (hlenB : ∀ i : Fin (s + 1), (Module.length Rᵐᵒᵖ (B i)).toNat = (s + 1 - i.1) * w)
    (i : Fin (s + 1)) :
    (Module.length Rᵐᵒᵖ ↥(bimodRightAnn R (M := Fin m → R) (dualIdealTuple B i : Set R))).toNat =
      m * (i.1 * w) := by
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
  · have hi : i = 0 := Fin.ext hi0; subst hi
    rw [dualIdealTuple_zero, bimodRightAnn_top]; simp [Module.length_eq_zero]
  · rw [dualIdealTuple_of_pos B hipos, bimodRightAnn_piFin_eq,
      toNat_length_piFin_submodule m isFiniteLength_op_self,
      ← Ring.rightOrthogonal_mulPairing (Ring.isBilinearPairing_mulPairing R),
      Ring.toNat_length_rightOrthogonal (Ring.isNondegeneratePairing_mulPairing R)
        isFiniteLength_left_self isFiniteLength_op_self,
      ← Ring.leftOrthogonal_mulPairing (Ring.isBilinearPairing_mulPairing R),
      Ring.toNat_length_leftOrthogonal (Ring.isNondegeneratePairing_mulPairing R)
        isFiniteLength_left_self isFiniteLength_op_self,
      ← Module.toNat_length_self_eq_toNat_length_op_self R, hlenB ⟨s + 1 - i.1, by omega⟩, hlenR]
    congr 1; have hi := i.isLt
    have h1 : s + 1 - (s + 1 - i.1) = i.1 := by omega
    rw [h1, mul_comm w (s + 1)]
    have h2 : i.1 * w ≤ (s + 1) * w := Nat.mul_le_mul_right w (by omega)
    have h3 : (s + 1) * w - i.1 * w ≤ (s + 1) * w := Nat.sub_le _ _
    omega

private lemma egpw_chain_corresp {R Ω : Type*} {m s w : ℕ} [Ring R] [Ring.IsQuasiFrobenius R]
    [PartialOrder Ω] [Fintype Ω] (hlenR : (Module.length R R).toNat = w * (s + 1))
    {B : Fin (s + 1) → Submodule Rᵐᵒᵖ R} (hB : Antitone B)
    (hlenB : ∀ i : Fin (s + 1), (Module.length Rᵐᵒᵖ (B i)).toNat = (s + 1 - i.1) * w)
    (C : Submodule R (Ω → Fin m → R)) {J : Fin (s + 1) → Set Ωᵒᵈ}
    (hJ : J ∈ posetIdealChains Ωᵒᵈ s) :
    ∃ I ∈ posetIdealChains Ω s,
      (∀ i, J i = OrderDual.ofDual (α := Ω) ⁻¹' (Set.univ \ I (Fin.rev i))) ∧
      (∑ i : Fin (s + 1), ((I i).ncard : ℤ) =
        (((s + 1) * Fintype.card Ω : ℕ) : ℤ) - ∑ i : Fin (s + 1), ((J i).ncard : ℤ)) ∧
      ((Module.length Rᵐᵒᵖ ↥(qfCodeDualRightOrderDual C ⊓
          rhoSubmodule R (M := Fin m → R) (dualIdealTuple B) J)).toNat : ℤ) =
        ((Module.length R ↥(C ⊓ deltaSubmodule R (M := Fin m → R) B I)).toNat : ℤ) +
          (m * w : ℤ) * (∑ i : Fin (s + 1), ((J i).ncard : ℤ)) -
          ((Module.length R C).toNat : ℤ) := by
  have hfinRm : IsFiniteLength Rᵐᵒᵖ (Fin m → R) := isFiniteLength_fun isFiniteLength_op_self
  have hM_op : (Module.length Rᵐᵒᵖ (Fin m → R)).toNat = m * (w * (s + 1)) := by
    rw [toNat_length_piFin_self m, ← Module.toNat_length_self_eq_toNat_length_op_self R, hlenR]
  let I : Fin (s + 1) → Set Ω :=
    fun i ↦ OrderDual.toDual (α := Ω) ⁻¹' (Set.univ \ J (Fin.rev i))
  have hI : I ∈ posetIdealChains Ω s :=
    mem_posetIdealChains.mpr
      ⟨fun i ↦ isPosetIdeal_orderDual_iff_compl.mpr ((mem_posetIdealChains.mp hJ).1 (Fin.rev i)),
        fun _ _ hij _ ht ↦
          ⟨trivial, fun hmem ↦ ht.2 ((mem_posetIdealChains.mp hJ).2 (Fin.rev_le_rev.mpr hij) hmem)⟩⟩
  have hJeq : ∀ i, J i = OrderDual.ofDual (α := Ω) ⁻¹' (Set.univ \ I (Fin.rev i)) := fun i ↦ by
    ext; simp [I, Fin.rev_rev]
  have hI_sum : ∑ i : Fin (s + 1), ((I i).ncard : ℤ) =
      (((s + 1) * Fintype.card Ω : ℕ) : ℤ) - ∑ i : Fin (s + 1), ((J i).ncard : ℤ) := by
    have hcard : ∀ i : Fin (s + 1),
        (I i).ncard + (J (Fin.rev i)).ncard = Fintype.card Ω := fun i ↦ by
      rw [← ncard_preimage_equiv (OrderDual.toDual : Ω ≃ Ωᵒᵈ) (J (Fin.rev i)),
        show I i = (OrderDual.toDual (α := Ω) ⁻¹' J (Fin.rev i))ᶜ from by ext; simp [I],
        add_comm, Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card]
    have hsumJ : ∑ i : Fin (s + 1), (J i).ncard = ∑ i : Fin (s + 1), (J (Fin.rev i)).ncard :=
      (Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl).symm
    have htot : ∑ i : Fin (s + 1), (I i).ncard + ∑ i : Fin (s + 1), (J i).ncard =
        (s + 1) * Fintype.card Ω := by
      rw [hsumJ, ← Finset.sum_add_distrib]; simp [hcard]
    have htot' : (∑ i : Fin (s + 1), ((I i).ncard : ℤ)) +
        (∑ i : Fin (s + 1), ((J i).ncard : ℤ)) =
        (((s + 1) * Fintype.card Ω : ℕ) : ℤ) := by exact_mod_cast htot
    omega
  let J' : Fin (s + 1) → Set Ω := fun i ↦ OrderDual.toDual (α := Ω) ⁻¹' J i
  have hJ'_anti : Antitone J' := fun _ _ hij _ hx ↦ (mem_posetIdealChains.mp hJ).2 hij hx
  have hJ'_sub : (fun i ↦ OrderDual.toDual (α := Ω) ⁻¹' J i) = dualSubsetTuple I :=
    funext fun _ ↦ by ext; simp [I, dualSubsetTuple]
  have hJ'_card : ∀ i, (J' i).ncard = (J i).ncard :=
    fun i ↦ ncard_preimage_equiv (OrderDual.toDual : Ω ≃ Ωᵒᵈ) (J i)
  have hlen_rho : ((Module.length Rᵐᵒᵖ ↥(rhoSubmodule R (M := Fin m → R) (dualIdealTuple B)
      J)).toNat : ℤ) = (m * w : ℤ) * ∑ i : Fin (s + 1), ((J i).ncard : ℤ) := by
    rw [rho_orderDual_eq_comap, toNat_length_comap_orderDual]
    change ((Module.length Rᵐᵒᵖ ↥(rhoSubmodule R (M := Fin m → R)
      (dualIdealTuple B) J')).toNat : ℤ) = _
    rw [toNat_length_rhoSubmodule hfinRm hJ'_anti (antitone_dualIdealTuple hB),
      toNat_length_bimodRightAnn_dualIdealTuple hlenR hlenB 0, Fin.val_zero, zero_mul, mul_zero,
      Nat.cast_zero, mul_zero, hM_op]
    simp_rw [toNat_length_bimodRightAnn_dualIdealTuple hlenR hlenB, hJ'_card, Fin.val_succ,
      Fin.val_castSucc]
    rw [show (Fin.last s).1 = s from rfl, Fin.sum_univ_castSucc]
    push_cast
    have hterm1 : ∀ i : Fin s,
        ((m : ℤ) * (((i.1 : ℤ) + 1) * w) - (m : ℤ) * ((i.1 : ℤ) * w)) *
          ((J i.castSucc).ncard : ℤ) = (m * w : ℤ) * ((J i.castSucc).ncard : ℤ) :=
      fun _ ↦ by ring
    rw [Finset.sum_congr rfl fun i _ ↦ hterm1 i, ← Finset.mul_sum]; ring
  have hcomap_inf :
      qfCodeDualRightOrderDual C ⊓ rhoSubmodule R (M := Fin m → R) (dualIdealTuple B) J =
        (qfCodeDualRight (C : Set (Ω → Fin m → R)) ⊓
          rhoSubmodule R (M := Fin m → R) (dualIdealTuple B) (dualSubsetTuple I)).comap
            (orderDualCodeEquiv Ω m R).toLinearMap := by
    rw [Submodule.comap_inf, qfCodeDualRightOrderDual, rho_orderDual_eq_comap, hJ'_sub]
  have hbal := Ring.toNat_length_inf_leftOrthogonal_sub (isNondegeneratePairing_qfCodePairing Ω m R)
    (isFiniteLength_pi_piFin m).1 (isFiniteLength_pi_piFin m).2 C
    (rhoSubmodule R (M := Fin m → R) (dualIdealTuple B) (dualSubsetTuple I))
  rw [← qfCodeDualLeft_def, ← qfCodeDualRight_def,
    ← deltaSubmodule_eq_qfCodeDualLeft_rhoSubmodule (b0_eq_top_of_lengths hlenR hlenB) hB
      (mem_posetIdealChains.mp hI).2] at hbal
  have hlen_rho_sub : ((Module.length Rᵐᵒᵖ ↥(rhoSubmodule R (M := Fin m → R) (dualIdealTuple B)
      (dualSubsetTuple I))).toNat : ℤ) = ((Module.length Rᵐᵒᵖ ↥(rhoSubmodule R (M := Fin m → R)
      (dualIdealTuple B) J)).toNat : ℤ) := by
    rw [rho_orderDual_eq_comap, toNat_length_comap_orderDual, hJ'_sub]
  refine ⟨I, hI, hJeq, hI_sum, ?_⟩
  rw [hcomap_inf, toNat_length_comap_orderDual]; linarith

private lemma egpw_chain_rev {R Ω : Type*} {m s w : ℕ} [Ring R] [Ring.IsQuasiFrobenius R]
    [PartialOrder Ω] [Fintype Ω] (hlenR : (Module.length R R).toNat = w * (s + 1))
    {B : Fin (s + 1) → Submodule Rᵐᵒᵖ R} (hB : Antitone B)
    (hlenB : ∀ i : Fin (s + 1), (Module.length Rᵐᵒᵖ (B i)).toNat = (s + 1 - i.1) * w)
    (C : Submodule R (Ω → Fin m → R)) {I : Fin (s + 1) → Set Ω} (hI : I ∈ posetIdealChains Ω s) :
    ∃ J ∈ posetIdealChains Ωᵒᵈ s,
      (∀ i, J i = OrderDual.ofDual (α := Ω) ⁻¹' (Set.univ \ I (Fin.rev i))) ∧
      ∑ i : Fin (s + 1), ((J i).ncard : ℤ) =
        (((s + 1) * Fintype.card Ω : ℕ) : ℤ) - ∑ i : Fin (s + 1), ((I i).ncard : ℤ) := by
  let J : Fin (s + 1) → Set Ωᵒᵈ := fun i ↦ OrderDual.ofDual (α := Ω) ⁻¹' (Set.univ \ I (Fin.rev i))
  have hJ : J ∈ posetIdealChains Ωᵒᵈ s :=
    mem_posetIdealChains.mpr
      ⟨fun i ↦ isPosetIdeal_ofDual_compl_iff.mpr ((mem_posetIdealChains.mp hI).1 (Fin.rev i)),
        fun _ _ hij _ ht ↦
          ⟨trivial, fun hmem ↦ ht.2 ((mem_posetIdealChains.mp hI).2 (Fin.rev_le_rev.mpr hij) hmem)⟩⟩
  obtain ⟨I', -, hJeq', hI'_sum, -⟩ := egpw_chain_corresp hlenR hB hlenB C hJ
  have hII' : I' = I := funext fun i ↦ by
    ext t; have h1 := Set.ext_iff.mp (hJeq' (Fin.rev i)) (OrderDual.toDual t)
    simp only [J, Set.mem_preimage, Set.mem_sdiff, Set.mem_univ, true_and, Fin.rev_rev,
      OrderDual.ofDual_toDual] at h1
    exact (not_iff_not.mp h1).symm
  rw [hII'] at hI'_sum
  exact ⟨J, hJ, fun _ ↦ rfl, by omega⟩

/-- Dual profile identity $\eta(l) = \psi((s + 1)n - l) + m w l - k$ for all
$l \in [0, (s + 1)n]$. -/
theorem egppRight_qfCodeDualRight_eq_dualProfile {R Ω : Type*} {m s w : ℕ} [Ring R]
    [Ring.IsQuasiFrobenius R] [PartialOrder Ω] [Fintype Ω]
    (hlenR : (Module.length R R).toNat = w * (s + 1)) {B : Fin (s + 1) → Submodule Rᵐᵒᵖ R}
    (hB : Antitone B)
    (hlenB : ∀ i : Fin (s + 1), (Module.length Rᵐᵒᵖ (B i)).toNat = (s + 1 - i.1) * w)
    (C : Submodule R (Ω → Fin m → R)) {l : ℤ}
    (hl : l ∈ Set.Icc 0 (((s + 1) * Fintype.card Ω : ℕ) : ℤ)) :
    egppRight (dualIdealTuple B) (qfCodeDualRightOrderDual C) l =
      dualProfile (((s + 1) * Fintype.card Ω : ℕ) : ℤ) (m * w : ℤ)
        ((Module.length R C).toNat : ℤ) (egppLeft B C) l := by
  have hPiL := (isFiniteLength_pi_piFin (R := R) (Ω := Ω) m).1
  have hPiR := (isFiniteLength_pi_piFin (R := R) (Ω := Ω) m).2
  rw [egppRight_apply, dualProfile_apply, egppLeft_apply]
  set S_R : Set ℤ := {((Module.length Rᵐᵒᵖ ↥(qfCodeDualRightOrderDual C ⊓
      rhoSubmodule R (M := Fin m → R) (dualIdealTuple B) J)).toNat : ℤ) |
    (J : Fin (s + 1) → Set Ωᵒᵈ) (_ : J ∈ posetIdealChains Ωᵒᵈ s)
    (_ : ∑ i : Fin (s + 1), ((J i).ncard : ℤ) = l)}
  set S_L : Set ℤ := {((Module.length R ↥(C ⊓ deltaSubmodule R (M := Fin m → R) B I)).toNat : ℤ) |
    (I : Fin (s + 1) → Set Ω) (_ : I ∈ posetIdealChains Ω s)
    (_ : ∑ i : Fin (s + 1), ((I i).ncard : ℤ) = (((s + 1) * Fintype.card Ω : ℕ) : ℤ) - l)}
  have hbddR : BddAbove S_R := ⟨((Module.length Rᵐᵒᵖ ↥(qfCodeDualRightOrderDual C)).toNat : ℤ),
    by rintro _ ⟨J, -, -, rfl⟩
       exact Nat.cast_le.mpr (Submodule.toNat_length_le_of_le hPiR inf_le_left)⟩
  have hbddL : BddAbove S_L := ⟨((Module.length R C).toNat : ℤ),
    by rintro _ ⟨I, -, -, rfl⟩
       exact Nat.cast_le.mpr (Submodule.toNat_length_le_of_le hPiL inf_le_left)⟩
  obtain ⟨l₀, rfl⟩ := Int.eq_ofNat_of_zero_le hl.1
  obtain ⟨I₀, hI₀, -, hI₀_sum⟩ := exists_posetIdealChain_superset_sum_ncard_eq
    (const_empty_mem_posetIdealChains Ω s) (by simp) (Nat.sub_le ((s + 1) * Fintype.card Ω) l₀)
  have hI₀_eq : ∑ i : Fin (s + 1), ((I₀ i).ncard : ℤ) =
      (((s + 1) * Fintype.card Ω : ℕ) : ℤ) - (l₀ : ℤ) := by
    have hI₀' : ∑ i : Fin (s + 1), ((I₀ i).ncard : ℤ) =
        (((s + 1) * Fintype.card Ω - l₀ : ℕ) : ℤ) := by exact_mod_cast hI₀_sum
    rw [Nat.cast_sub (Nat.cast_le.mp hl.2)] at hI₀'; simpa using hI₀'
  have hneL : S_L.Nonempty := ⟨_, I₀, hI₀, hI₀_eq, rfl⟩
  obtain ⟨J₀, hJ₀, -, hJ₀_sum⟩ := egpw_chain_rev hlenR hB hlenB C hI₀
  have hneR : S_R.Nonempty := ⟨_, J₀, hJ₀, by linarith, rfl⟩
  refine le_antisymm (csSup_le hneR ?_) ?_
  · rintro _ ⟨J, hJ, hJsum, rfl⟩
    obtain ⟨I, hI, -, hIsum, hlen_eq⟩ := egpw_chain_corresp hlenR hB hlenB C hJ
    rw [hJsum] at hIsum hlen_eq
    have hle := le_csSup hbddL ⟨I, hI, hIsum, rfl⟩; linarith
  · suffices h : sSup S_L ≤ sSup S_R - (m * w : ℤ) * (l₀ : ℤ) + ((Module.length R C).toNat : ℤ) by
      linarith
    refine csSup_le hneL ?_
    rintro _ ⟨I, hI, hIsum, rfl⟩
    obtain ⟨J, hJ, hJeq, hJsum⟩ := egpw_chain_rev hlenR hB hlenB C hI
    obtain ⟨I', hI', hJeq', -, hlen_eq⟩ := egpw_chain_corresp hlenR hB hlenB C hJ
    have hII' : I' = I := funext fun i ↦ by
      ext t; have h1 := Set.ext_iff.mp (hJeq' (Fin.rev i)) (OrderDual.toDual t)
      have h2 := Set.ext_iff.mp (hJeq (Fin.rev i)) (OrderDual.toDual t)
      simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_univ, true_and, Fin.rev_rev,
        OrderDual.ofDual_toDual] at h1 h2
      exact not_iff_not.mp (h1.symm.trans h2)
    have hJsum' : ∑ i : Fin (s + 1), ((J i).ncard : ℤ) = (l₀ : ℤ) := by linarith
    rw [hII', hJsum'] at hlen_eq
    have hle := le_csSup hbddR ⟨J, hJ, hJsum', rfl⟩; linarith

private lemma dualProfile_galois_egpw {R Ω : Type*} {m s w : ℕ} [Ring R]
    [Ring.IsQuasiFrobenius R] [PartialOrder Ω] [Fintype Ω]
    (hlenR : (Module.length R R).toNat = w * (s + 1)) {B : Fin (s + 1) → Submodule Rᵐᵒᵖ R}
    (hB : Antitone B)
    (hlenB : ∀ i : Fin (s + 1), (Module.length Rᵐᵒᵖ (B i)).toNat = (s + 1 - i.1) * w)
    (C : Submodule R (Ω → Fin m → R)) :
    let k : ℤ := ((Module.length R C).toNat : ℤ)
    let n : ℤ := (((s + 1) * Fintype.card Ω : ℕ) : ℤ)
    IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 n) (egpwLeft B C) (egppLeft B C) ∧
      egppLeft B C 0 = 0 ∧
      (∀ l ∈ Set.Icc 1 n, egppLeft B C l - egppLeft B C (l - 1) ≤ (m * w : ℤ)) ∧
      IsIntGaloisConnection (Set.Icc 0 ((m * w : ℤ) * n - k)) (Set.Icc 0 n)
        (egpwRight (dualIdealTuple B) (qfCodeDualRightOrderDual C))
        (dualProfile n (m * w : ℤ) k (egppLeft B C)) := by
  have h1 := isIntGaloisConnection_egpw_qf hlenR hB hlenB C; dsimp only at h1
  have hmul : (m * w : ℤ) * (((s + 1) * Fintype.card Ω : ℕ) : ℤ) =
      ((m * Fintype.card Ω * (Module.length R R).toNat : ℕ) : ℤ) := by rw [hlenR]; push_cast; ring
  refine ⟨h1.1, h1.2.1, h1.2.2.1, ?_⟩; rw [hmul]
  exact isIntGaloisConnection_congr h1.2.2.2.2 (fun _ _ ↦ rfl)
    fun _ hl ↦ egppRight_qfCodeDualRight_eq_dualProfile hlenR hB hlenB C hl

/-- Wei-type disjointness $\mathcal{G}_{\gamma} \cap \mathcal{H}_{\gamma} = \emptyset$ for
every $\gamma \in \mathbb{Z}$. -/
theorem weiSetA_inter_weiSetB_egpw_eq_empty {R Ω : Type*} {m s w : ℕ} [Ring R]
    [Ring.IsQuasiFrobenius R] [PartialOrder Ω] [Fintype Ω] (hm : 1 ≤ m) (hw : 1 ≤ w)
    (hlenR : (Module.length R R).toNat = w * (s + 1)) {B : Fin (s + 1) → Submodule Rᵐᵒᵖ R}
    (hB : Antitone B)
    (hlenB : ∀ i : Fin (s + 1), (Module.length Rᵐᵒᵖ (B i)).toNat = (s + 1 - i.1) * w)
    (C : Submodule R (Ω → Fin m → R)) (γ : ℤ) :
    weiSetA ((Module.length R C).toNat : ℤ) (m * w : ℤ) (egpwLeft B C) γ ∩
      weiSetB ((Module.length R C).toNat : ℤ) (((s + 1) * Fintype.card Ω : ℕ) : ℤ) (m * w : ℤ)
        (egpwRight (dualIdealTuple B) (qfCodeDualRightOrderDual C)) γ = ∅ := by
  have h := dualProfile_galois_egpw hlenR hB hlenB C
  exact weiSetA_inter_weiSetB_eq_empty (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity)
    h.1 h.2.1 h.2.2.1 h.2.2.2 γ

/-- Wei-type exhaustion $\mathcal{G}_{\gamma} \cup \mathcal{H}_{\gamma} = [1, (s + 1) n]$ for
every $\gamma \in \mathbb{Z}$. -/
theorem weiSetA_union_weiSetB_egpw_eq_Icc {R Ω : Type*} {m s w : ℕ} [Ring R]
    [Ring.IsQuasiFrobenius R] [PartialOrder Ω] [Fintype Ω] (hm : 1 ≤ m) (hw : 1 ≤ w)
    (hlenR : (Module.length R R).toNat = w * (s + 1)) {B : Fin (s + 1) → Submodule Rᵐᵒᵖ R}
    (hB : Antitone B)
    (hlenB : ∀ i : Fin (s + 1), (Module.length Rᵐᵒᵖ (B i)).toNat = (s + 1 - i.1) * w)
    (C : Submodule R (Ω → Fin m → R)) (γ : ℤ) :
    weiSetA ((Module.length R C).toNat : ℤ) (m * w : ℤ) (egpwLeft B C) γ ∪
      weiSetB ((Module.length R C).toNat : ℤ) (((s + 1) * Fintype.card Ω : ℕ) : ℤ) (m * w : ℤ)
        (egpwRight (dualIdealTuple B) (qfCodeDualRightOrderDual C)) γ =
      Set.Icc 1 (((s + 1) * Fintype.card Ω : ℕ) : ℤ) := by
  have h := dualProfile_galois_egpw hlenR hB hlenB C
  exact weiSetA_union_weiSetB_eq_Icc (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity)
    h.1 h.2.1 h.2.2.1 h.2.2.2 γ

end Theorem52

/-- Specialization of Wei-type duality to $s = 0$ and $B = (\top)$ (GPWs with $m = 1$). -/
theorem weiSetA_egpw_singleton_top_partition {R Ω : Type*} [Ring R] [Ring.IsQuasiFrobenius R]
    [PartialOrder Ω] [Fintype Ω] (hR : 1 ≤ (Module.length R R).toNat)
    (C : Submodule R (Ω → Fin 1 → R)) (γ : ℤ) :
    let B : Fin 1 → Submodule Rᵐᵒᵖ R := ![⊤]
    weiSetA ((Module.length R C).toNat : ℤ) ((Module.length R R).toNat : ℤ) (egpwLeft B C) γ ∩
      weiSetB ((Module.length R C).toNat : ℤ) (Fintype.card Ω : ℤ)
        ((Module.length R R).toNat : ℤ)
        (egpwRight (dualIdealTuple B) (qfCodeDualRightOrderDual C)) γ = ∅ ∧
      weiSetA ((Module.length R C).toNat : ℤ) ((Module.length R R).toNat : ℤ) (egpwLeft B C) γ ∪
        weiSetB ((Module.length R C).toNat : ℤ) (Fintype.card Ω : ℤ)
          ((Module.length R R).toNat : ℤ)
          (egpwRight (dualIdealTuple B) (qfCodeDualRightOrderDual C)) γ =
        Set.Icc 1 (Fintype.card Ω : ℤ) := by
  have hB : Antitone (![⊤] : Fin 1 → Submodule Rᵐᵒᵖ R) := fun i j _ ↦ by
    have : i = j := Subsingleton.elim i j; subst this; exact le_rfl
  have hlenB : ∀ i : Fin 1, (Module.length Rᵐᵒᵖ ((![⊤] : Fin 1 → Submodule Rᵐᵒᵖ R) i)).toNat =
      (0 + 1 - i.1) * (Module.length R R).toNat := fun i ↦ by
    have hi : i = 0 := Subsingleton.elim i 0; subst hi
    change (Module.length Rᵐᵒᵖ ↥(⊤ : Submodule Rᵐᵒᵖ R)).toNat =
      (0 + 1 - 0) * (Module.length R R).toNat
    rw [Submodule.topEquiv.length_eq, ← Module.toNat_length_self_eq_toNat_length_op_self R]; simp
  have hinter := weiSetA_inter_weiSetB_egpw_eq_empty (R := R) (Ω := Ω) (m := 1) (s := 0)
    (w := (Module.length R R).toNat) le_rfl hR (by ring) hB hlenB C γ
  have hunion := weiSetA_union_weiSetB_egpw_eq_Icc (R := R) (Ω := Ω) (m := 1) (s := 0)
    (w := (Module.length R R).toNat) le_rfl hR (by ring) hB hlenB C γ
  simp only [Nat.cast_one, one_mul, zero_add] at hinter hunion; exact ⟨hinter, hunion⟩

/-- Specialization of Wei-type duality to $w = 1$ and $m = 1$ (EGPWs over a quasi-Frobenius ring
with $\mathrm{len}(R) = s + 1$ and $\mathrm{len}_R(B_i) = s + 1 - i$). -/
theorem weiSetA_egpw_unit_step_partition {R Ω : Type*} {s : ℕ} [Ring R] [Ring.IsQuasiFrobenius R]
    [PartialOrder Ω] [Fintype Ω] (hlenR : (Module.length R R).toNat = s + 1)
    {B : Fin (s + 1) → Submodule Rᵐᵒᵖ R} (hB : Antitone B)
    (hlenB : ∀ i : Fin (s + 1), (Module.length Rᵐᵒᵖ (B i)).toNat = s + 1 - i.1)
    (C : Submodule R (Ω → Fin 1 → R)) (γ : ℤ) :
    weiSetA ((Module.length R C).toNat : ℤ) 1 (egpwLeft B C) γ ∩
      weiSetB ((Module.length R C).toNat : ℤ) (((s + 1) * Fintype.card Ω : ℕ) : ℤ) 1
        (egpwRight (dualIdealTuple B) (qfCodeDualRightOrderDual C)) γ = ∅ ∧
      weiSetA ((Module.length R C).toNat : ℤ) 1 (egpwLeft B C) γ ∪
        weiSetB ((Module.length R C).toNat : ℤ) (((s + 1) * Fintype.card Ω : ℕ) : ℤ) 1
          (egpwRight (dualIdealTuple B) (qfCodeDualRightOrderDual C)) γ =
        Set.Icc 1 (((s + 1) * Fintype.card Ω : ℕ) : ℤ) := by
  have hlenB' : ∀ i : Fin (s + 1), (Module.length Rᵐᵒᵖ (B i)).toNat = (s + 1 - i.1) * 1 :=
    fun i ↦ by simpa using hlenB i
  have hinter := weiSetA_inter_weiSetB_egpw_eq_empty (R := R) (Ω := Ω) (m := 1) (s := s) (w := 1)
    le_rfl le_rfl (by omega) hB hlenB' C γ
  have hunion := weiSetA_union_weiSetB_egpw_eq_Icc (R := R) (Ω := Ω) (m := 1) (s := s) (w := 1)
    le_rfl le_rfl (by omega) hB hlenB' C γ
  simp only [Nat.cast_one, one_mul] at hinter hunion; exact ⟨hinter, hunion⟩

/-- Concrete non-semisimple quasi-Frobenius poset-code duality witness over `ZMod 4` with
$m = 1$, $s = 1$, $w = 1$, $B = (\top, (2))$, $\Omega = \mathrm{Fin}\ 2$, and the repetition code
generated by $(2, 2)$, verifying all hypotheses and the Wei partition of `[1, 4]` jointly. -/
theorem zmod_four_egpw_wei_duality_witness (γ : ℤ) :
    let B : Fin 2 → Submodule (ZMod 4)ᵐᵒᵖ (ZMod 4) := ![⊤, Submodule.span (ZMod 4)ᵐᵒᵖ {2}]
    let C : Submodule (ZMod 4) (Fin 2 → Fin 1 → ZMod 4) :=
      Submodule.span (ZMod 4) {fun _ _ ↦ (2 : ZMod 4)}
    Ring.IsQuasiFrobenius (ZMod 4) ∧
      ¬ IsSemisimpleRing (ZMod 4) ∧
      (Module.length (ZMod 4) (ZMod 4)).toNat = 2 ∧
      Antitone B ∧
      (∀ i : Fin 2, (Module.length (ZMod 4)ᵐᵒᵖ (B i)).toNat = 2 - i.1) ∧
      weiSetA ((Module.length (ZMod 4) C).toNat : ℤ) 1 (egpwLeft B C) γ ∩
        weiSetB ((Module.length (ZMod 4) C).toNat : ℤ) 4 1
          (egpwRight (dualIdealTuple B) (qfCodeDualRightOrderDual C)) γ = ∅ ∧
      weiSetA ((Module.length (ZMod 4) C).toNat : ℤ) 1 (egpwLeft B C) γ ∪
        weiSetB ((Module.length (ZMod 4) C).toNat : ℤ) 4 1
          (egpwRight (dualIdealTuple B) (qfCodeDualRightOrderDual C)) γ = Set.Icc 1 4 := by
  let B : Fin 2 → Submodule (ZMod 4)ᵐᵒᵖ (ZMod 4) := ![⊤, Submodule.span (ZMod 4)ᵐᵒᵖ {2}]
  let C : Submodule (ZMod 4) (Fin 2 → Fin 1 → ZMod 4) :=
    Submodule.span (ZMod 4) {fun _ _ ↦ (2 : ZMod 4)}
  have hqf := Ring.zmod_four_mulPairing_witness
  have hlenR : (Module.length (ZMod 4) (ZMod 4)).toNat = 2 := hqf.2.2.2.2.1
  have hB : Antitone B := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [B]
  have hB1_len : (Module.length (ZMod 4)ᵐᵒᵖ (Submodule.span (ZMod 4)ᵐᵒᵖ {(2 : ZMod 4)})).toNat =
      1 := by
    have hcomm : IsSimpleModule (ZMod 4)ᵐᵒᵖ
        ↥(Submodule.span (ZMod 4)ᵐᵒᵖ {(2 : ZMod 4)} : Submodule (ZMod 4)ᵐᵒᵖ (ZMod 4)) := by
      have h20 : (2 : ZMod 4) ≠ 0 := by decide
      have hnt : Nontrivial ↥(Submodule.span (ZMod 4)ᵐᵒᵖ {(2 : ZMod 4)} :
          Submodule (ZMod 4)ᵐᵒᵖ (ZMod 4)) :=
        ⟨0, ⟨2, Submodule.subset_span rfl⟩, fun h ↦ h20 (congrArg Subtype.val h).symm⟩
      refine isSimpleModule_iff_toSpanSingleton_surjective.mpr ⟨hnt, fun x hx y ↦ ?_⟩
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp x.2
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp y.2
      have hx2 : x.1 = 2 := by
        have hmul : ∀ c : ZMod 4, (2 : ZMod 4) * c = 0 ∨ (2 : ZMod 4) * c = 2 := by decide
        have hrx : (2 : ZMod 4) * r.unop = x.1 := by simpa [MulOpposite.smul_eq_mul_unop] using hr
        rcases hmul r.unop with h0 | h2
        · exact False.elim (hx (Subtype.ext (hrx.symm.trans h0)))
        · exact hrx.symm.trans h2
      refine ⟨t, Subtype.ext ?_⟩
      change t • x.1 = y.1
      rw [MulOpposite.smul_eq_mul_unop, hx2]; simpa [MulOpposite.smul_eq_mul_unop] using ht
    have hlen1 : Module.length (ZMod 4)ᵐᵒᵖ
        ↥(Submodule.span (ZMod 4)ᵐᵒᵖ {(2 : ZMod 4)} : Submodule (ZMod 4)ᵐᵒᵖ (ZMod 4)) = 1 :=
      Module.length_eq_one_iff.mpr hcomm
    rw [hlen1]; rfl
  have hlenB : ∀ i : Fin 2, (Module.length (ZMod 4)ᵐᵒᵖ (B i)).toNat = 2 - i.1 := fun i ↦ by
    fin_cases i
    · change (Module.length (ZMod 4)ᵐᵒᵖ ↥(⊤ : Submodule (ZMod 4)ᵐᵒᵖ (ZMod 4))).toNat = 2 - 0
      rw [Submodule.topEquiv.length_eq,
        ← Module.toNat_length_self_eq_toNat_length_op_self (ZMod 4), hlenR]
    · exact hB1_len
  have hpart := weiSetA_egpw_unit_step_partition (R := ZMod 4) (Ω := Fin 2) hlenR hB hlenB C γ
  have h4 : (((1 + 1) * Fintype.card (Fin 2) : ℕ) : ℤ) = 4 := by norm_num
  rw [h4] at hpart
  exact ⟨hqf.1, hqf.2.1, hlenR, hB, hlenB, hpart.1, hpart.2⟩

end Papers.arxiv_2607_02377
