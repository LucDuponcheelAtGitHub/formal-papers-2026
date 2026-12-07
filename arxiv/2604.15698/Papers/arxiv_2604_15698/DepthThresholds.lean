module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianfeng Xu, "Rate-Distortion Theory for
   Deductive Sources under Closure Fidelity", arXiv:2604.15698 (v4),
   https://arxiv.org/abs/2604.15698. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15698.OperationalSeparation

/-!
# Depth-Budget Thresholds from Deductive Source–Channel Separation

Formalization of Corollary 7.1 of Jianfeng Xu,
*Rate-Distortion Theory for Deductive Sources under Closure Fidelity* (`arXiv:2604.15698v4`),
defining the closed-form depth-`Δ` zero-distortion rate `depthRate` and the minimal achievable and
necessary inference-depth thresholds `minAchDepth` and `minNecDepth`, together with parts
(i)–(vii):

- `depthRate`, `depthRate_antitone`, `depthRate_zero`, `depthRate_of_ge_maxDerivationDepth`.
- `minAchDepth`, `minNecDepth`, `minAchDepth_le_coe_iff`, `minNecDepth_le_coe_iff`.
- Parts (i)–(vii): `isDistortionAchievable_delta_zero_of_minAchDepth_le`,
  `minNecDepth_le_of_isDistortionAchievable_delta_zero`, `minNecDepth_le_minAchDepth`,
  `minAchDepth_eq_minNecDepth_of_ne`, `minAchDepth_eq_zero_of_entropy_lt`,
  `minNecDepth_eq_zero_of_entropy_lt`, `minNecDepth_eq_top_of_gt`, `minAchDepth_eq_top_of_gt`,
  `not_isDistortionAchievable_delta_zero_of_gt`,
  `one_le_minNecDepth_and_minAchDepth_le_maxDerivationDepth`.

## Main declarations

- `Papers.arxiv_2604_15698.depthRate`, `Papers.arxiv_2604_15698.minAchDepth`,
  `Papers.arxiv_2604_15698.minNecDepth`,
  `Papers.arxiv_2604_15698.isDistortionAchievable_delta_zero_of_minAchDepth_le`,
  `Papers.arxiv_2604_15698.minNecDepth_le_of_isDistortionAchievable_delta_zero`,
  `Papers.arxiv_2604_15698.not_isDistortionAchievable_delta_zero_of_gt`,
  `Papers.arxiv_2604_15698.one_le_minNecDepth_and_minAchDepth_le_maxDerivationDepth`.

## Source correspondence

- Corollary 7.1 (Eqs. (7.7)–(7.8), `main.tex:1857-1946`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset InformationTheory MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2604_15698

/-! ### Depth-budget thresholds from separation -/

section DepthBudgetThresholds

private lemma sInf_image_natCast_le_iff {P : ℕ → Prop}
    (hmono : ∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ k₂ → P k₁ → P k₂) (Δ : ℕ) :
    sInf ((fun k : ℕ ↦ (k : ℕ∞)) '' {k : ℕ | P k}) ≤ (Δ : ℕ∞) ↔ P Δ := by
  refine ⟨fun hle ↦ ?_, fun hΔ ↦ sInf_le (Set.mem_image_of_mem _ hΔ)⟩
  by_contra hnot
  have hlb : ((Δ + 1 : ℕ) : ℕ∞) ≤ sInf ((fun k : ℕ ↦ (k : ℕ∞)) '' {k : ℕ | P k}) := by
    refine le_sInf ?_
    rintro _ ⟨k, hk, rfl⟩
    rw [Nat.cast_le]
    by_contra hlt
    exact hnot (hmono (by omega) hk)
  have hcontra : Δ + 1 ≤ Δ := Nat.cast_le.mp (hlb.trans hle); omega

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Closed-form depth-`Δ` zero-distortion rate `ϕ(Δ) := P_Δ H(π_Δ)`. -/
def depthRate (F : FiniteStepClosure S) (S_O : Finset S) (P_O : PMF S) (Δ : ℕ) : ℝ :=
  deltaSourceMass P_O F Δ S_O * pmfEntropyBase 2 (deltaCondPMF P_O F Δ S_O)

theorem depthRate_def (F : FiniteStepClosure S) (S_O : Finset S) (P_O : PMF S) (Δ : ℕ) :
    depthRate F S_O P_O Δ =
      deltaSourceMass P_O F Δ S_O * pmfEntropyBase 2 (deltaCondPMF P_O F Δ S_O) := by
  cases F; unfold depthRate; rfl

theorem depthRate_antitone (F : FiniteStepClosure S) (S_O : Finset S) (P_O : PMF S) :
    Antitone (depthRate F S_O P_O) := deltaSourceMass_mul_entropy_antitone F S_O P_O

theorem depthRate_zero {F : FiniteStepClosure S} {S_O : Finset S} {P_O : PMF S}
    (hsupp : P_O.support ⊆ (S_O : Set S)) : depthRate F S_O P_O 0 = pmfEntropyBase 2 P_O := by
  rw [depthRate_def, deltaSourceMass_def, deltaCondPMF_def, deltaAtomCore_zero,
    sourceMass_eq_one_of_support_subset hsupp, one_mul, condPMF_eq_self_of_support_subset hsupp]

theorem depthRate_of_ge_maxDerivationDepth {F : FiniteStepClosure S} {S_O : Finset S}
    {order : List S} (P_O : PMF S) (hatom : atomCore F.Cn S_O order = essentialSet F.Cn S_O)
    {Δ : ℕ} (hΔ : maxDerivationDepth F S_O order ≤ Δ) :
    depthRate F S_O P_O Δ =
      sourceMass P_O (atomCore F.Cn S_O order) *
        pmfEntropyBase 2 (condPMF P_O (atomCore F.Cn S_O order)) := by
  rw [depthRate_def, deltaSourceMass_def, deltaCondPMF_def,
    deltaAtomCore_eq_atomCore_of_atomCore_eq_essentialSet F hatom hΔ]

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Minimum achievable inference-depth threshold `δ_{\mathrm{ach}}^* := \min \{Δ ≥ 0 : P_Δ H(π_Δ) <
κ C(W)\} ∈ ℕ∞`. -/
def minAchDepth (F : FiniteStepClosure S) (S_O : Finset S) (P_O : PMF S)
    (W : DiscreteChannel X Y) (κ : ℝ) : ℕ∞ :=
  sInf ((fun Δ : ℕ ↦ (Δ : ℕ∞)) '' {Δ : ℕ | depthRate F S_O P_O Δ < κ * infoCapacity W})

theorem minAchDepth_def (F : FiniteStepClosure S) (S_O : Finset S) (P_O : PMF S)
    (W : DiscreteChannel X Y) (κ : ℝ) :
    minAchDepth F S_O P_O W κ =
      sInf ((fun Δ : ℕ ↦ (Δ : ℕ∞)) '' {Δ : ℕ | depthRate F S_O P_O Δ < κ * infoCapacity W}) := by
  cases F; unfold minAchDepth; rfl

/-- Minimum necessary inference-depth threshold `δ_{\mathrm{nec}}^* := \min \{Δ ≥ 0 : P_Δ H(π_Δ) ≤
κ C(W)\} ∈ ℕ∞`. -/
def minNecDepth (F : FiniteStepClosure S) (S_O : Finset S) (P_O : PMF S)
    (W : DiscreteChannel X Y) (κ : ℝ) : ℕ∞ :=
  sInf ((fun Δ : ℕ ↦ (Δ : ℕ∞)) '' {Δ : ℕ | depthRate F S_O P_O Δ ≤ κ * infoCapacity W})

theorem minNecDepth_def (F : FiniteStepClosure S) (S_O : Finset S) (P_O : PMF S)
    (W : DiscreteChannel X Y) (κ : ℝ) :
    minNecDepth F S_O P_O W κ =
      sInf ((fun Δ : ℕ ↦ (Δ : ℕ∞)) '' {Δ : ℕ | depthRate F S_O P_O Δ ≤ κ * infoCapacity W}) := by
  cases F; unfold minNecDepth; rfl

/-- Every finite depth `Δ ≥ minAchDepth` satisfies `depthRate F S_O P_O Δ < κ * infoCapacity W`
(and vice versa). -/
@[simp, grind =]
theorem minAchDepth_le_coe_iff (F : FiniteStepClosure S) (S_O : Finset S) (P_O : PMF S)
    (W : DiscreteChannel X Y) (κ : ℝ) (Δ : ℕ) :
    minAchDepth F S_O P_O W κ ≤ (Δ : ℕ∞) ↔ depthRate F S_O P_O Δ < κ * infoCapacity W :=
  sInf_image_natCast_le_iff
    (fun _ _ hle hlt ↦ (depthRate_antitone F S_O P_O hle).trans_lt hlt) Δ

theorem depthRate_lt_of_minAchDepth_le {F : FiniteStepClosure S} {S_O : Finset S} {P_O : PMF S}
    {W : DiscreteChannel X Y} {κ : ℝ} {Δ : ℕ} (h : minAchDepth F S_O P_O W κ ≤ (Δ : ℕ∞)) :
    depthRate F S_O P_O Δ < κ * infoCapacity W := (minAchDepth_le_coe_iff F S_O P_O W κ Δ).mp h

/-- **Corollary 7.1(i)**: every finite inference depth
`Δ ≥ minAchDepth F S_O P_O W κ` is operationally sufficient for zero `Δ`-distortion transmission
over `W` at channel-use ratio `κ`. -/
theorem isDistortionAchievable_delta_zero_of_minAchDepth_le [Nonempty X] {F : FiniteStepClosure S}
    {S_O S_hat : Finset S} {P_O : PMF S} {W : DiscreteChannel X Y} {κ : ℝ} {Δ : ℕ}
    (hsupp : P_O.support ⊆ (S_O : Set S)) (hSO_sub : S_O ⊆ S_hat)
    (h : minAchDepth F S_O P_O W κ ≤ (Δ : ℕ∞)) :
    IsDistortionAchievable W S_hat (deltaClosureDistortion F Δ S_O) P_O κ 0 := by
  obtain ⟨s₀, hs₀⟩ := P_O.support_nonempty
  have hhat_ne : S_hat.Nonempty := ⟨s₀, hSO_sub (hsupp hs₀)⟩
  have hA_sub : deltaAtomCore F Δ S_O ⊆ S_hat := (deltaAtomCore_subset F Δ S_O).trans hSO_sub
  exact isDistortionAchievable_delta_zero_of_mul_entropy_lt hsupp hhat_ne hA_sub W
    (depthRate_lt_of_minAchDepth_le h)

/-- Every finite depth `Δ` with `depthRate F S_O P_O Δ ≤ κ * infoCapacity W` satisfies `minNecDepth
≤ Δ` (and vice versa). -/
@[simp, grind =]
theorem minNecDepth_le_coe_iff (F : FiniteStepClosure S) (S_O : Finset S) (P_O : PMF S)
    (W : DiscreteChannel X Y) (κ : ℝ) (Δ : ℕ) :
    minNecDepth F S_O P_O W κ ≤ (Δ : ℕ∞) ↔ depthRate F S_O P_O Δ ≤ κ * infoCapacity W :=
  sInf_image_natCast_le_iff
    (fun _ _ hle h ↦ (depthRate_antitone F S_O P_O hle).trans h) Δ

theorem minNecDepth_le_of_depthRate_le {F : FiniteStepClosure S} {S_O : Finset S} {P_O : PMF S}
    {W : DiscreteChannel X Y} {κ : ℝ} {Δ : ℕ} (h : depthRate F S_O P_O Δ ≤ κ * infoCapacity W) :
    minNecDepth F S_O P_O W κ ≤ (Δ : ℕ∞) := (minNecDepth_le_coe_iff F S_O P_O W κ Δ).mpr h

/-- **Corollary 7.1(ii)**: if zero `Δ`-distortion transmission is
operationally achievable over `W` at ratio `κ` under `IsDeltaCoreDisjoint`, then necessarily
`minNecDepth F S_O P_O W κ ≤ (Δ : ℕ∞)`. -/
theorem minNecDepth_le_of_isDistortionAchievable_delta_zero [Nonempty X] {F : FiniteStepClosure S}
    {S_O S_hat : Finset S} {P_O : PMF S} {W : DiscreteChannel X Y} {κ : ℝ} {Δ : ℕ}
    (hsupp : P_O.support ⊆ (S_O : Set S)) (hSO_sub : S_O ⊆ S_hat)
    (hdisj : IsDeltaCoreDisjoint F Δ S_O S_hat)
    (hach : IsDistortionAchievable W S_hat (deltaClosureDistortion F Δ S_O) P_O κ 0) :
    minNecDepth F S_O P_O W κ ≤ (Δ : ℕ∞) := by
  have hA_sub : deltaAtomCore F Δ S_O ⊆ S_hat := (deltaAtomCore_subset F Δ S_O).trans hSO_sub
  exact minNecDepth_le_of_depthRate_le
    (mul_entropy_le_of_isDistortionAchievable_delta_zero hsupp hA_sub hdisj W hach)

/-- **Corollary 7.1(iii)**: `minNecDepth ≤ minAchDepth`. -/
theorem minNecDepth_le_minAchDepth (F : FiniteStepClosure S) (S_O : Finset S) (P_O : PMF S)
    (W : DiscreteChannel X Y) (κ : ℝ) : minNecDepth F S_O P_O W κ ≤ minAchDepth F S_O P_O W κ := by
  rw [minNecDepth_def (F := F), minAchDepth_def (F := F)]
  exact sInf_le_sInf (Set.image_mono fun _ h ↦ le_of_lt (Set.mem_ofPred_eq.mp h))

/-- **Corollary 7.1(iv)**: when no depth budget `Δ` satisfies `depthRate F S_O P_O Δ = κ *
infoCapacity W`, `minAchDepth = minNecDepth`. -/
theorem minAchDepth_eq_minNecDepth_of_ne {F : FiniteStepClosure S} {S_O : Finset S}
    {P_O : PMF S} {W : DiscreteChannel X Y} {κ : ℝ}
    (hne : ∀ Δ : ℕ, depthRate F S_O P_O Δ ≠ κ * infoCapacity W) :
    minAchDepth F S_O P_O W κ = minNecDepth F S_O P_O W κ := by
  rw [minAchDepth_def, minNecDepth_def]
  congr 2; ext Δ; simp only [Set.mem_ofPred_eq]
  exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle (hne Δ)⟩

/-- **Corollary 7.1(v)**: if `H(P_O) < κ C(W)`, then `minAchDepth = 0`. -/
theorem minAchDepth_eq_zero_of_entropy_lt {F : FiniteStepClosure S} {S_O : Finset S}
    {P_O : PMF S} {W : DiscreteChannel X Y} {κ : ℝ}
    (hsupp : P_O.support ⊆ (S_O : Set S)) (hlt : pmfEntropyBase 2 P_O < κ * infoCapacity W) :
    minAchDepth F S_O P_O W κ = 0 := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, minAchDepth_le_coe_iff, depthRate_zero hsupp]
  exact hlt

/-- **Corollary 7.1(v)**: if `H(P_O) < κ C(W)`, then `minNecDepth = 0`. -/
theorem minNecDepth_eq_zero_of_entropy_lt {F : FiniteStepClosure S} {S_O : Finset S}
    {P_O : PMF S} {W : DiscreteChannel X Y} {κ : ℝ}
    (hsupp : P_O.support ⊆ (S_O : Set S)) (hlt : pmfEntropyBase 2 P_O < κ * infoCapacity W) :
    minNecDepth F S_O P_O W κ = 0 :=
  nonpos_iff_eq_zero.mp ((minNecDepth_le_minAchDepth F S_O P_O W κ).trans_eq
    (minAchDepth_eq_zero_of_entropy_lt hsupp hlt))

/-- **Corollary 7.1(vi)**: if `P_A H(π_A) > κ C(W)`, then no finite depth budget suffices:
`minNecDepth = ⊤`. -/
theorem minNecDepth_eq_top_of_gt {F : FiniteStepClosure S} {S_O : Finset S} {order : List S}
    {P_O : PMF S} {W : DiscreteChannel X Y} {κ : ℝ}
    (hatom : atomCore F.Cn S_O order = essentialSet F.Cn S_O) (hgt : κ * infoCapacity W <
      sourceMass P_O (atomCore F.Cn S_O order) *
        pmfEntropyBase 2 (condPMF P_O (atomCore F.Cn S_O order))) :
    minNecDepth F S_O P_O W κ = ⊤ := by
  rw [minNecDepth_def]
  have hempty : {Δ : ℕ | depthRate F S_O P_O Δ ≤ κ * infoCapacity W} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun Δ hle ↦ ?_
    rw [Set.mem_ofPred_eq] at hle
    let M := max Δ (maxDerivationDepth F S_O order)
    have hM_ge : depthRate F S_O P_O M ≤ depthRate F S_O P_O Δ :=
      depthRate_antitone F S_O P_O (le_max_left Δ _)
    rw [depthRate_of_ge_maxDerivationDepth P_O hatom (le_max_right Δ _)] at hM_ge; linarith
  rw [hempty, Set.image_empty, sInf_empty]

/-- **Corollary 7.1(vi)**: if `P_A H(π_A) > κ C(W)`, then `minAchDepth = ⊤`. -/
theorem minAchDepth_eq_top_of_gt {F : FiniteStepClosure S} {S_O : Finset S} {order : List S}
    {P_O : PMF S} {W : DiscreteChannel X Y} {κ : ℝ}
    (hatom : atomCore F.Cn S_O order = essentialSet F.Cn S_O) (hgt : κ * infoCapacity W <
      sourceMass P_O (atomCore F.Cn S_O order) *
        pmfEntropyBase 2 (condPMF P_O (atomCore F.Cn S_O order))) :
    minAchDepth F S_O P_O W κ = ⊤ :=
  top_le_iff.mp ((minNecDepth_eq_top_of_gt hatom hgt).symm.trans_le
    (minNecDepth_le_minAchDepth F S_O P_O W κ))

/-- **Corollary 7.1(vi) — operational infeasibility**: when `P_A H(π_A) > κ C(W)`, no finite
depth budget `Δ : ℕ` admits operationally achievable zero `Δ`-distortion transmission. -/
theorem not_isDistortionAchievable_delta_zero_of_gt [Nonempty X] {F : FiniteStepClosure S}
    {S_O S_hat : Finset S} {order : List S} {P_O : PMF S} {W : DiscreteChannel X Y} {κ : ℝ}
    (hsupp : P_O.support ⊆ (S_O : Set S)) (hSO_sub : S_O ⊆ S_hat)
    (hatom : atomCore F.Cn S_O order = essentialSet F.Cn S_O)
    (hdisj : ∀ Δ : ℕ, IsDeltaCoreDisjoint F Δ S_O S_hat)
    (hgt : κ * infoCapacity W < sourceMass P_O (atomCore F.Cn S_O order) *
      pmfEntropyBase 2 (condPMF P_O (atomCore F.Cn S_O order))) (Δ : ℕ) :
    ¬IsDistortionAchievable W S_hat (deltaClosureDistortion F Δ S_O) P_O κ 0 := fun hach ↦ by
  have hle := minNecDepth_le_of_isDistortionAchievable_delta_zero hsupp hSO_sub (hdisj Δ) hach
  rw [minNecDepth_eq_top_of_gt hatom hgt] at hle
  exact WithTop.coe_ne_top (top_le_iff.mp hle)

/-- **Corollary 7.1(vii)**: when `P_A H(π_A) < κ C(W) < H(P_O)`, the depth thresholds satisfy `1 ≤
minNecDepth ≤ minAchDepth ≤ maxDerivationDepth F S_O order`. -/
theorem one_le_minNecDepth_and_minAchDepth_le_maxDerivationDepth {F : FiniteStepClosure S}
    {S_O : Finset S} {order : List S} {P_O : PMF S} {W : DiscreteChannel X Y} {κ : ℝ}
    (hsupp : P_O.support ⊆ (S_O : Set S)) (hatom : atomCore F.Cn S_O order = essentialSet F.Cn S_O)
    (hlow : sourceMass P_O (atomCore F.Cn S_O order) *
      pmfEntropyBase 2 (condPMF P_O (atomCore F.Cn S_O order)) < κ * infoCapacity W)
    (hhigh : κ * infoCapacity W < pmfEntropyBase 2 P_O) :
    (1 : ℕ∞) ≤ minNecDepth F S_O P_O W κ ∧
      minNecDepth F S_O P_O W κ ≤ minAchDepth F S_O P_O W κ ∧
      minAchDepth F S_O P_O W κ ≤ (maxDerivationDepth F S_O order : ℕ∞) := by
  refine ⟨?_, minNecDepth_le_minAchDepth F S_O P_O W κ, ?_⟩
  · rw [minNecDepth_def]
    refine le_sInf ?_
    rintro _ ⟨Δ, hΔ, rfl⟩
    by_cases h0 : Δ = 0
    · subst h0; rw [Set.mem_ofPred_eq, depthRate_zero hsupp] at hΔ; linarith
    · exact WithTop.coe_le_coe.mpr (Nat.one_le_iff_ne_zero.mpr h0)
  · rw [minAchDepth_le_coe_iff, depthRate_of_ge_maxDerivationDepth P_O hatom le_rfl]
    exact hlow

end DepthBudgetThresholds

end Papers.arxiv_2604_15698

end
