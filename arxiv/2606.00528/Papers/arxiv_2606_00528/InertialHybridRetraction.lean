module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markjoe O. Uba, "Perturbation-resilient
   inertial Krasnosel'skii-type hybrid retractions for generalized nonexpansive mappings",
   arXiv:2606.00528, https://arxiv.org/abs/2606.00528. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_00528.DualityAndRetractions

/-!
# Perturbation-Resilient Inertial Hybrid Retraction Theorem

This module formalizes Section 3 (`\section{Inertial hybrid retraction theorem}`) of Markjoe O.
Uba's *Perturbation-resilient inertial Krasnosel'skii-type hybrid retractions for generalized
nonexpansive mappings* (`arXiv:2606.00528v3`) under standard Lean axioms.

## Main declarations

- **Retraction projection API**:
  - `isSunnyGenNonexpRetractionOnto_phiProj`, `existsUnique_isSunnyGenNonexpRetractionOnto`,
    `phiProj_univ`: canonical identification of `phiProj D` as the unique sunny generalized
    nonexpansive retraction onto any sunny generalized nonexpansive retract `D`.
- **Inertial hybrid algorithm**:
  - `inertialHybridC`, `inertialHybridV`, `inertialHybridW`, `inertialHybridY`: the shrinking
    constraint sets $\mathscr{C}_k$ and sequences $v_k, w_k, y_k$ generated from $v_0$, together
    with their defining equations (`inertialHybridV_zero`, `inertialHybridV_one`,
    `inertialHybridC_zero`, `inertialHybridC_one`, `inertialHybridW_eq`, `inertialHybridW_one`,
    `inertialHybridY_eq`, `inertialHybridC_succ`, `inertialHybridV_succ`).
- **Steps 1–5**:
  - `phi_cut_iff_dualityMap_le`: dual-halfspace equivalence
    for the $\phi$-cut condition.
  - `inertialHybridC_antitone`, `inertialHybridC_props` (Step 1): monotonicity, common fixed
    point inclusion, closedness, dual closedness and convexity, nonemptiness, and sunny
    generalized nonexpansive retract property of every $\mathscr{C}_k$.
  - `phi_v₀_inertialHybridV_le`, `isBounded_range_inertialHybridV`,
    `phi_v₀_inertialHybridV_mono`, `phi_inertialHybridV_nested`: Step 2 boundedness and
    nested-set estimates.
  - `cauchySeq_inertialHybridV`, `tendsto_inertialHybridV_cauchy`,
    `tendsto_inertialHybridW_of_tendsto`, `tendsto_norm_T_inertialHybridW_sub`,
    `tendsto_norm_mem_gamma_inertialHybridW_sub`,
    `inertialHybridV_limit_mem_commonFixedPoints`: Steps 3 and 4 (Cauchy convergence, residual
    decay, NST transfer, and common fixed-point membership).
- **Main theorem**:
  - `inertialHybridRetraction_main`: well-definedness of the shrinking retracts and strong
    convergence $v_k \to R_{F(\Gamma)} v_0$.

## Source correspondence

- `Inertial_Bregman-Fejer__Arxiv_v2.tex` (`arXiv:2606.00528v3`),
  Section 3.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2606_00528

/-! ### Retraction Projection API -/

section RetractionProjAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace.IsSmoothNorm E]
  [StrictConvexSpace ℝ E]

/-- On a smooth strictly convex real normed space, `phiProj D` is a sunny generalized
nonexpansive retraction onto any sunny generalized nonexpansive retract `D`. -/
theorem isSunnyGenNonexpRetractionOnto_phiProj {D : Set E} (hD : IsSunnyGenNonexpRetract D) :
    IsSunnyGenNonexpRetractionOnto (phiProj D) D := by
  obtain ⟨R, hR⟩ := isSunnyGenNonexpRetract_iff.mp hD
  have hEq : phiProj D = R :=
    funext fun x ↦ (eq_phiProj_of_isSunnyGenNonexpRetractionOnto hR x).symm
  simpa only [hEq] using hR

/-- On a smooth strictly convex real normed space, a sunny generalized nonexpansive retract `D`
admits a unique sunny generalized nonexpansive retraction, namely `phiProj D`. -/
theorem existsUnique_isSunnyGenNonexpRetractionOnto {D : Set E}
    (hD : IsSunnyGenNonexpRetract D) :
    ∃! R : E → E, IsSunnyGenNonexpRetractionOnto R D :=
  ⟨phiProj D, isSunnyGenNonexpRetractionOnto_phiProj hD, fun _ hR ↦
    funext fun x ↦ eq_phiProj_of_isSunnyGenNonexpRetractionOnto hR x⟩

/-- The `phi`-projection onto `Set.univ` is the identity map. -/
@[simp]
theorem phiProj_univ (x : E) : phiProj (Set.univ : Set E) x = x := by
  have hex : ∃ z ∈ (Set.univ : Set E), IsMinOn (fun w ↦ phi x w) Set.univ z :=
    ⟨x, mem_univ x, isMinOn_iff.mpr fun w _ ↦ by rw [phi_self]; exact phi_nonneg x w⟩
  have hmin : phi x (phiProj (Set.univ : Set E) x) ≤ phi x x :=
    isMinOn_iff.mp (isMinOn_phiProj_of_exists hex) x (mem_univ x)
  rw [phi_self] at hmin
  exact (phi_eq_zero_iff.mp (le_antisymm hmin (phi_nonneg x _))).symm

end RetractionProjAPI

/-! ### Inertial Hybrid Algorithm Sequences -/

section AlgorithmDefs

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace.IsSmoothNorm E]

private noncomputable def inertialHybridState (T : ℕ → E → E) (ε α β : ℕ → ℝ) (v₀ : E) :
    ℕ → E × Set E
  | 0 => (v₀, Set.univ)
  | 1 => (v₀, Set.univ)
  | k + 2 =>
    let prev := inertialHybridState T ε α β v₀ (k + 1)
    let prev2 := inertialHybridState T ε α β v₀ k
    let w := prev.1 + β (k + 1) • (prev.1 - prev2.1)
    let y := α (k + 1) • w + (1 - α (k + 1)) • T (k + 1) w
    let C_next := {v ∈ prev.2 | phi y v ≤ phi w v + (1 - α (k + 1)) * ε (k + 1)}
    (phiProj C_next v₀, C_next)

/-- Shrinking constraint sets `C_k` generated by the inertial hybrid retraction algorithm. -/
noncomputable def inertialHybridC (T : ℕ → E → E) (ε α β : ℕ → ℝ) (v₀ : E) (k : ℕ) : Set E :=
  (inertialHybridState T ε α β v₀ k).2

/-- Iterate sequence `v_k` generated by the inertial hybrid retraction algorithm. -/
noncomputable def inertialHybridV (T : ℕ → E → E) (ε α β : ℕ → ℝ) (v₀ : E) (k : ℕ) : E :=
  (inertialHybridState T ε α β v₀ k).1

/-- Inertial extrapolation sequence `w_k = v_k + β_k • (v_k - v_{k-1})`. -/
noncomputable def inertialHybridW (T : ℕ → E → E) (ε α β : ℕ → ℝ) (v₀ : E) (k : ℕ) : E :=
  inertialHybridV T ε α β v₀ k +
    β k • (inertialHybridV T ε α β v₀ k - inertialHybridV T ε α β v₀ (k - 1))

/-- Krasnosel'skii-type intermediate sequence `y_k = α_k • w_k + (1 - α_k) • T_k (w_k)`. -/
noncomputable def inertialHybridY (T : ℕ → E → E) (ε α β : ℕ → ℝ) (v₀ : E) (k : ℕ) : E :=
  α k • inertialHybridW T ε α β v₀ k +
    (1 - α k) • T k (inertialHybridW T ε α β v₀ k)

/-- Initial value `v_0` at index `0`. -/
@[simp]
theorem inertialHybridV_zero (T : ℕ → E → E) (ε α β : ℕ → ℝ) (v₀ : E) :
    inertialHybridV T ε α β v₀ 0 = v₀ := by
  rfl

/-- Initial value `v_1 = v_0`. -/
@[simp]
theorem inertialHybridV_one (T : ℕ → E → E) (ε α β : ℕ → ℝ) (v₀ : E) :
    inertialHybridV T ε α β v₀ 1 = v₀ := by
  rfl

/-- Initial set `C_0 = Set.univ`. -/
@[simp]
theorem inertialHybridC_zero (T : ℕ → E → E) (ε α β : ℕ → ℝ) (v₀ : E) :
    inertialHybridC T ε α β v₀ 0 = Set.univ := by
  rfl

/-- Initial constraint set `C_1 = Set.univ`. -/
@[simp]
theorem inertialHybridC_one (T : ℕ → E → E) (ε α β : ℕ → ℝ) (v₀ : E) :
    inertialHybridC T ε α β v₀ 1 = Set.univ := by
  rfl

/-- Defining formula for the inertial extrapolation `w_k`. -/
theorem inertialHybridW_eq (T : ℕ → E → E) (ε α β : ℕ → ℝ) (v₀ : E) (k : ℕ) :
    inertialHybridW T ε α β v₀ k = inertialHybridV T ε α β v₀ k +
      β k • (inertialHybridV T ε α β v₀ k - inertialHybridV T ε α β v₀ (k - 1)) := by
  rfl

/-- At `k = 1`, `v_1 = v_0` gives `w_1 = v_0`. -/
@[simp]
theorem inertialHybridW_one (T : ℕ → E → E) (ε α β : ℕ → ℝ) (v₀ : E) :
    inertialHybridW T ε α β v₀ 1 = v₀ := by
  simp [inertialHybridW_eq]

/-- Defining formula for `y_k`. -/
theorem inertialHybridY_eq (T : ℕ → E → E) (ε α β : ℕ → ℝ) (v₀ : E) (k : ℕ) :
    inertialHybridY T ε α β v₀ k = α k • inertialHybridW T ε α β v₀ k +
      (1 - α k) • T k (inertialHybridW T ε α β v₀ k) := by
  rfl

/-- Inductive defining equation for `C_{k + 1}` when `1 ≤ k`. -/
theorem inertialHybridC_succ (T : ℕ → E → E) (ε α β : ℕ → ℝ) (v₀ : E) {k : ℕ} (hk : 1 ≤ k) :
    inertialHybridC T ε α β v₀ (k + 1) =
      {v ∈ inertialHybridC T ε α β v₀ k |
        phi (inertialHybridY T ε α β v₀ k) v ≤
          phi (inertialHybridW T ε α β v₀ k) v + (1 - α k) * ε k} := by
  cases k with
  | zero => exact absurd hk (by decide)
  | succ m => rfl

/-- Membership characterization for `C_{k + 1}` when `1 ≤ k`. -/
theorem mem_inertialHybridC_succ_iff {T : ℕ → E → E} {ε α β : ℕ → ℝ} {v₀ : E} {k : ℕ}
    (hk : 1 ≤ k) {v : E} :
    v ∈ inertialHybridC T ε α β v₀ (k + 1) ↔
      v ∈ inertialHybridC T ε α β v₀ k ∧
        phi (inertialHybridY T ε α β v₀ k) v ≤
          phi (inertialHybridW T ε α β v₀ k) v + (1 - α k) * ε k := by
  rw [inertialHybridC_succ _ _ _ _ _ hk, Set.mem_sep_iff]

/-- Inductive defining equation for `v_{k + 1} = phiProj (C_{k + 1}) v₀` when `1 ≤ k`. -/
theorem inertialHybridV_succ (T : ℕ → E → E) (ε α β : ℕ → ℝ) (v₀ : E) {k : ℕ} (hk : 1 ≤ k) :
    inertialHybridV T ε α β v₀ (k + 1) = phiProj (inertialHybridC T ε α β v₀ (k + 1)) v₀ := by
  cases k with
  | zero => exact absurd hk (by decide)
  | succ m => rfl

end AlgorithmDefs

/-! ### Step 1: Dual Halfspace Cut, Continuity of `phi`, and Shrinking Retracts -/

section StepOne

/-- Dual halfspace equivalence:
`phi y v ≤ phi w v + δ ↔ dualityMap ℝ v (w - y) ≤ (‖w‖ ^ 2 - ‖y‖ ^ 2 + δ) / 2`. -/
theorem phi_cut_iff_dualityMap_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace.IsSmoothNorm E] (y w v : E) (δ : ℝ) :
    phi y v ≤ phi w v + δ ↔
      NormedSpace.dualityMap ℝ v (w - y) ≤ (‖w‖ ^ 2 - ‖y‖ ^ 2 + δ) / 2 := by
  rw [phi_def, phi_def, map_sub]
  constructor <;> intro h <;> linarith

/-- The constraint sets `C_k` are antitone for `1 ≤ n ≤ m`. -/
theorem inertialHybridC_antitone {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace.IsSmoothNorm E] {T : ℕ → E → E} {ε α β : ℕ → ℝ} {v₀ : E}
    {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    inertialHybridC T ε α β v₀ m ⊆ inertialHybridC T ε α β v₀ n := by
  induction m, hnm using Nat.le_induction with
  | base => exact Subset.rfl
  | succ k hk ih =>
    intro v hv
    exact ih ((mem_inertialHybridC_succ_iff (hn.trans hk)).mp hv).1

/-- Joint continuity of `(x, y) ↦ phi x y` on a uniformly smooth real Banach space. -/
theorem continuous_phi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace.IsUniformlySmooth E] :
    Continuous (fun p : E × E ↦ phi p.1 p.2) := by
  have hfun : (fun p : E × E ↦ phi p.1 p.2) = fun p : E × E ↦
      ‖p.1‖ ^ 2 - 2 * NormedSpace.dualityMap ℝ p.2 p.1 + ‖p.2‖ ^ 2 := by
    ext p; exact phi_def p.1 p.2
  rw [hfun]
  have hpair : Continuous (fun p : E × E ↦ NormedSpace.dualityMap ℝ p.2 p.1) :=
    isBoundedBilinearMap_apply.continuous.comp
      ((continuous_dualityMap_of_isUniformlySmooth.comp continuous_snd).prodMk continuous_fst)
  exact ((continuous_fst.norm.pow 2).sub (continuous_const.mul hpair)).add
    (continuous_snd.norm.pow 2)

/-- Dual cut identity: for `1 ≤ k`, the `dualityMap ℝ` image of `C_{k+1}`
equals the intersection of `dualityMap ℝ '' C_k` with the closed dual halfspace. -/
theorem image_dualityMap_inertialHybridC_succ {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace.IsSmoothNorm E] (T : ℕ → E → E) (ε α β : ℕ → ℝ) (v₀ : E)
    {k : ℕ} (hk : 1 ≤ k) :
    NormedSpace.dualityMap ℝ '' inertialHybridC T ε α β v₀ (k + 1) =
      (NormedSpace.dualityMap ℝ '' inertialHybridC T ε α β v₀ k) ∩
        {xStar : StrongDual ℝ E |
          xStar (inertialHybridW T ε α β v₀ k - inertialHybridY T ε α β v₀ k) ≤
            (‖inertialHybridW T ε α β v₀ k‖ ^ 2 - ‖inertialHybridY T ε α β v₀ k‖ ^ 2 +
              (1 - α k) * ε k) / 2} := by
  ext xStar
  simp only [mem_image, mem_inter_iff, mem_inertialHybridC_succ_iff hk, phi_cut_iff_dualityMap_le,
    mem_ofPred_eq]
  constructor
  · rintro ⟨v, ⟨hvC, hv_cut⟩, rfl⟩
    exact ⟨⟨v, hvC, rfl⟩, hv_cut⟩
  · rintro ⟨⟨v, hvC, rfl⟩, hx_cut⟩
    exact ⟨v, ⟨hvC, hx_cut⟩, rfl⟩

/-- **Step 1 (construction of the shrinking retracts)**: for every `k ≥ 1`, `commonFixedPoints Γ`
is contained in `C_k`, `C_k` is closed and nonempty, `dualityMap ℝ '' C_k` is closed and convex,
and `C_k` is a sunny generalized nonexpansive retract of `E`. -/
theorem inertialHybridC_props {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedSpace.IsUniformlySmooth E] [UniformConvexSpace E]
    {T : ℕ → E → E} {Γ : Set (E → E)} {ε : ℕ → ℝ}
    (hErr : HasVanishingPhiFejerError T (commonFixedPoints Γ) ε)
    {α : ℕ → ℝ} (hα : ∀ k : ℕ, 1 ≤ k → 0 ≤ α k ∧ α k ≤ 1)
    {β : ℕ → ℝ} {v₀ : E} {k : ℕ} (hk : 1 ≤ k) :
    commonFixedPoints Γ ⊆ inertialHybridC T ε α β v₀ k ∧
      IsClosed (inertialHybridC T ε α β v₀ k) ∧
      IsClosed (NormedSpace.dualityMap ℝ '' inertialHybridC T ε α β v₀ k) ∧
      Convex ℝ (NormedSpace.dualityMap ℝ '' inertialHybridC T ε α β v₀ k) ∧
      (inertialHybridC T ε α β v₀ k).Nonempty ∧
      IsSunnyGenNonexpRetract (inertialHybridC T ε α β v₀ k) := by
  have hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) :=
    NormedSpace.surjective_inclusionInDoubleDual_of_isUniformlySmooth
  have hF_ne : (commonFixedPoints Γ).Nonempty := (hasVanishingPhiFejerError_iff.mp hErr).1
  have hFejer := (hasVanishingPhiFejerError_iff.mp hErr).2.2.2
  induction k, hk using Nat.le_induction with
  | base =>
    have himg : NormedSpace.dualityMap ℝ '' inertialHybridC T ε α β v₀ 1 = Set.univ := by
      rw [inertialHybridC_one]
      exact Set.image_univ_of_surjective (dualityMap_bijective hRefl).2
    have hcl_img : IsClosed (NormedSpace.dualityMap ℝ '' inertialHybridC T ε α β v₀ 1) := by
      rw [himg]; exact isClosed_univ
    have hconv_img : Convex ℝ (NormedSpace.dualityMap ℝ '' inertialHybridC T ε α β v₀ 1) := by
      rw [himg]; exact convex_univ
    have hne : (inertialHybridC T ε α β v₀ 1).Nonempty := by
      rw [inertialHybridC_one]; exact Set.univ_nonempty
    refine ⟨subset_univ _, by rw [inertialHybridC_one]; exact isClosed_univ,
      hcl_img, hconv_img, hne, ?_⟩
    exact (isSunnyGenNonexpRetract_iff_isClosed_convex_image_dualityMap hRefl hne).mpr
      ⟨hcl_img, hconv_img⟩
  | succ m hm ih =>
    rcases ih with ⟨hF_sub, hC_cl, hImg_cl, hImg_conv, -, -⟩
    set w := inertialHybridW T ε α β v₀ m
    set y := inertialHybridY T ε α β v₀ m
    set δ := (1 - α m) * ε m
    set c := (‖w‖ ^ 2 - ‖y‖ ^ 2 + δ) / 2
    have hF_next : commonFixedPoints Γ ⊆ inertialHybridC T ε α β v₀ (m + 1) := by
      intro p hp
      rw [mem_inertialHybridC_succ_iff hm]
      refine ⟨hF_sub hp, ?_⟩
      obtain ⟨hα0, hα1⟩ := hα m hm
      have hconv := (convexOn_phi_left p).2 (mem_univ w) (mem_univ (T m w))
        hα0 (sub_nonneg.mpr hα1) (add_sub_cancel (α m) 1)
      have hconv' : phi y p ≤ α m * phi w p + (1 - α m) * phi (T m w) p := by
        simpa only [y, inertialHybridY_eq, smul_eq_mul] using hconv
      have hf := hFejer m hm w p hp
      nlinarith [sub_nonneg.mpr hα1]
    have hne_next : (inertialHybridC T ε α β v₀ (m + 1)).Nonempty := hF_ne.mono hF_next
    have hC_next_eq : inertialHybridC T ε α β v₀ (m + 1) =
        inertialHybridC T ε α β v₀ m ∩ {v : E | NormedSpace.dualityMap ℝ v (w - y) ≤ c} := by
      ext v
      simp only [mem_inertialHybridC_succ_iff hm, phi_cut_iff_dualityMap_le, mem_inter_iff,
        mem_ofPred_eq, w, y, δ, c]
    have hC_next_cl : IsClosed (inertialHybridC T ε α β v₀ (m + 1)) := by
      rw [hC_next_eq]
      refine hC_cl.inter (isClosed_le ?_ continuous_const)
      exact (ContinuousLinearMap.apply ℝ ℝ (w - y)).continuous.comp
        continuous_dualityMap_of_isUniformlySmooth
    have hH_cl : IsClosed {xStar : StrongDual ℝ E | xStar (w - y) ≤ c} :=
      isClosed_le (ContinuousLinearMap.apply ℝ ℝ (w - y)).continuous continuous_const
    have hH_conv : Convex ℝ {xStar : StrongDual ℝ E | xStar (w - y) ≤ c} := by
      intro uStar hu vStar hv a b ha hb hab
      rw [mem_ofPred_eq] at hu hv ⊢
      simp only [add_apply, smul_apply, smul_eq_mul]
      have ha' := mul_le_mul_of_nonneg_left hu ha
      have hb' := mul_le_mul_of_nonneg_left hv hb
      have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
      linarith
    have hImg_next_eq := image_dualityMap_inertialHybridC_succ T ε α β v₀ hm
    have hImg_next_cl :
        IsClosed (NormedSpace.dualityMap ℝ '' inertialHybridC T ε α β v₀ (m + 1)) := by
      rw [hImg_next_eq]; exact hImg_cl.inter hH_cl
    have hImg_next_conv :
        Convex ℝ (NormedSpace.dualityMap ℝ '' inertialHybridC T ε α β v₀ (m + 1)) := by
      rw [hImg_next_eq]; exact hImg_conv.inter hH_conv
    have hRetract_next : IsSunnyGenNonexpRetract (inertialHybridC T ε α β v₀ (m + 1)) :=
      (isSunnyGenNonexpRetract_iff_isClosed_convex_image_dualityMap hRefl hne_next).mpr
        ⟨hImg_next_cl, hImg_next_conv⟩
    exact ⟨hF_next, hC_next_cl, hImg_next_cl, hImg_next_conv, hne_next, hRetract_next⟩

end StepOne

/-! ### Step 2: Boundedness and Nested-Set Estimate -/

section StepTwo

/-- For every `k ≥ 1`, `v_k = phiProj (C_k) v_0`. -/
theorem inertialHybridV_eq_phiProj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace.IsSmoothNorm E] [StrictConvexSpace ℝ E]
    (T : ℕ → E → E) (ε α β : ℕ → ℝ) (v₀ : E) {k : ℕ} (hk : 1 ≤ k) :
    inertialHybridV T ε α β v₀ k = phiProj (inertialHybridC T ε α β v₀ k) v₀ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  cases m with
  | zero => simp
  | succ n => exact inertialHybridV_succ T ε α β v₀ (Nat.succ_pos n)

/-- Every iterate `v_k` (`k ≥ 1`) belongs to the constraint set `C_k`. -/
theorem inertialHybridV_mem_C {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedSpace.IsUniformlySmooth E] [UniformConvexSpace E]
    {T : ℕ → E → E} {Γ : Set (E → E)} {ε : ℕ → ℝ}
    (hErr : HasVanishingPhiFejerError T (commonFixedPoints Γ) ε)
    {α : ℕ → ℝ} (hα : ∀ k : ℕ, 1 ≤ k → 0 ≤ α k ∧ α k ≤ 1)
    {β : ℕ → ℝ} {v₀ : E} {k : ℕ} (hk : 1 ≤ k) :
    inertialHybridV T ε α β v₀ k ∈ inertialHybridC T ε α β v₀ k := by
  have hRet : IsSunnyGenNonexpRetract (inertialHybridC T ε α β v₀ k) :=
    (inertialHybridC_props hErr hα hk).2.2.2.2.2
  have hR := isSunnyGenNonexpRetractionOnto_phiProj hRet
  rw [inertialHybridV_eq_phiProj T ε α β v₀ hk]
  exact (isRetractionOnto_iff.mp (isSunnyRetractionOnto_iff.mp
    (isSunnyGenNonexpRetractionOnto_iff.mp hR).1).1).1 v₀

/-- **Step 2**: for every `k ≥ 1` and `p ∈ commonFixedPoints Γ`,
`phi v₀ (v_k) ≤ phi v₀ p`. -/
theorem phi_v₀_inertialHybridV_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedSpace.IsUniformlySmooth E] [UniformConvexSpace E]
    {T : ℕ → E → E} {Γ : Set (E → E)} {ε : ℕ → ℝ}
    (hErr : HasVanishingPhiFejerError T (commonFixedPoints Γ) ε)
    {α : ℕ → ℝ} (hα : ∀ k : ℕ, 1 ≤ k → 0 ≤ α k ∧ α k ≤ 1)
    {β : ℕ → ℝ} {v₀ : E} {k : ℕ} (hk : 1 ≤ k) {p : E} (hp : p ∈ commonFixedPoints Γ) :
    phi v₀ (inertialHybridV T ε α β v₀ k) ≤ phi v₀ p := by
  have hprops := inertialHybridC_props (T := T) (Γ := Γ) (ε := ε) hErr hα (β := β) (v₀ := v₀) hk
  have hR := isSunnyGenNonexpRetractionOnto_phiProj hprops.2.2.2.2.2
  rw [inertialHybridV_eq_phiProj T ε α β v₀ hk]
  linarith [retraction_pythagorean hR v₀ (hprops.1 hp),
    phi_nonneg (phiProj (inertialHybridC T ε α β v₀ k) v₀) p]

/-- The sequence `{v_k}` generated by the inertial hybrid algorithm is bounded. -/
theorem isBounded_range_inertialHybridV {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedSpace.IsUniformlySmooth E] [UniformConvexSpace E]
    {T : ℕ → E → E} {Γ : Set (E → E)} {ε : ℕ → ℝ}
    (hErr : HasVanishingPhiFejerError T (commonFixedPoints Γ) ε)
    {α : ℕ → ℝ} (hα : ∀ k : ℕ, 1 ≤ k → 0 ≤ α k ∧ α k ≤ 1)
    {β : ℕ → ℝ} {v₀ : E} :
    Bornology.IsBounded (Set.range (inertialHybridV T ε α β v₀)) := by
  obtain ⟨p, hp⟩ := (hasVanishingPhiFejerError_iff.mp hErr).1
  rw [isBounded_iff_forall_norm_le]
  refine ⟨‖v₀‖ + phi v₀ p + 1, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hphi : phi v₀ (inertialHybridV T ε α β v₀ k) ≤ phi v₀ p := by
    cases k with
    | zero => simpa [phi_self] using phi_nonneg v₀ p
    | succ m => exact phi_v₀_inertialHybridV_le hErr hα (Nat.succ_pos m) hp
  have hlow := (phi_bounds v₀ (inertialHybridV T ε α β v₀ k)).1
  have hnonneg : 0 ≤ phi v₀ p := phi_nonneg v₀ p
  by_contra hgt
  push Not at hgt
  have hdiff : 1 < ‖inertialHybridV T ε α β v₀ k‖ - ‖v₀‖ := by linarith
  have hsq : ‖inertialHybridV T ε α β v₀ k‖ - ‖v₀‖ <
      (‖v₀‖ - ‖inertialHybridV T ε α β v₀ k‖) ^ 2 := by nlinarith
  linarith

private lemma phi_v₀_inertialHybridV_pythagorean {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedSpace.IsUniformlySmooth E] [UniformConvexSpace E]
    {T : ℕ → E → E} {Γ : Set (E → E)} {ε : ℕ → ℝ}
    (hErr : HasVanishingPhiFejerError T (commonFixedPoints Γ) ε)
    {α : ℕ → ℝ} (hα : ∀ k : ℕ, 1 ≤ k → 0 ≤ α k ∧ α k ≤ 1)
    {β : ℕ → ℝ} {v₀ : E} {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    phi v₀ (inertialHybridV T ε α β v₀ n) +
        phi (inertialHybridV T ε α β v₀ n) (inertialHybridV T ε α β v₀ m) ≤
      phi v₀ (inertialHybridV T ε α β v₀ m) := by
  have hRet : IsSunnyGenNonexpRetract (inertialHybridC T ε α β v₀ n) :=
    (inertialHybridC_props hErr hα hn).2.2.2.2.2
  have hR := isSunnyGenNonexpRetractionOnto_phiProj hRet
  have hvm_mem : inertialHybridV T ε α β v₀ m ∈ inertialHybridC T ε α β v₀ n :=
    inertialHybridC_antitone hn hnm (inertialHybridV_mem_C hErr hα (hn.trans hnm))
  rw [inertialHybridV_eq_phiProj T ε α β v₀ hn]
  exact retraction_pythagorean hR v₀ hvm_mem

/-- **Step 2**: for `1 ≤ n ≤ m`,
`phi (v_n) (v_m) ≤ phi v₀ (v_m) - phi v₀ (v_n)`. -/
theorem phi_inertialHybridV_nested {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedSpace.IsUniformlySmooth E] [UniformConvexSpace E]
    {T : ℕ → E → E} {Γ : Set (E → E)} {ε : ℕ → ℝ}
    (hErr : HasVanishingPhiFejerError T (commonFixedPoints Γ) ε)
    {α : ℕ → ℝ} (hα : ∀ k : ℕ, 1 ≤ k → 0 ≤ α k ∧ α k ≤ 1)
    {β : ℕ → ℝ} {v₀ : E} {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    phi (inertialHybridV T ε α β v₀ n) (inertialHybridV T ε α β v₀ m) ≤
      phi v₀ (inertialHybridV T ε α β v₀ m) - phi v₀ (inertialHybridV T ε α β v₀ n) := by
  linarith [phi_v₀_inertialHybridV_pythagorean hErr hα (β := β) (v₀ := v₀) hn hnm]

/-- Monotonicity of `k ↦ phi v₀ (v_k)` on `1 ≤ k`. -/
theorem phi_v₀_inertialHybridV_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedSpace.IsUniformlySmooth E] [UniformConvexSpace E]
    {T : ℕ → E → E} {Γ : Set (E → E)} {ε : ℕ → ℝ}
    (hErr : HasVanishingPhiFejerError T (commonFixedPoints Γ) ε)
    {α : ℕ → ℝ} (hα : ∀ k : ℕ, 1 ≤ k → 0 ≤ α k ∧ α k ≤ 1)
    {β : ℕ → ℝ} {v₀ : E} {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    phi v₀ (inertialHybridV T ε α β v₀ n) ≤ phi v₀ (inertialHybridV T ε α β v₀ m) := by
  linarith [phi_v₀_inertialHybridV_pythagorean hErr hα (β := β) (v₀ := v₀) hn hnm,
    phi_nonneg (inertialHybridV T ε α β v₀ n) (inertialHybridV T ε α β v₀ m)]

end StepTwo

/-! ### Steps 3 and 4: Cauchy Convergence, Residual Decay, and Common Fixed-Point Limit -/

section StepsThreeAndFour

/-- **Step 3a**: the sequence `{v_k}` is Cauchy. -/
theorem cauchySeq_inertialHybridV {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedSpace.IsUniformlySmooth E] [UniformConvexSpace E]
    {T : ℕ → E → E} {Γ : Set (E → E)} {ε : ℕ → ℝ}
    (hErr : HasVanishingPhiFejerError T (commonFixedPoints Γ) ε)
    {α : ℕ → ℝ} (hα : ∀ k : ℕ, 1 ≤ k → 0 ≤ α k ∧ α k ≤ 1)
    {β : ℕ → ℝ} {v₀ : E} :
    CauchySeq (inertialHybridV T ε α β v₀) := by
  let v := inertialHybridV T ε α β v₀
  obtain ⟨p, hp⟩ := (hasVanishingPhiFejerError_iff.mp hErr).1
  have hmono : Monotone (fun k : ℕ ↦ phi v₀ (v (k + 1))) := fun i j hij ↦
    phi_v₀_inertialHybridV_mono hErr hα (Nat.succ_pos i) (Nat.add_le_add_right hij 1)
  have hbdd : BddAbove (Set.range (fun k : ℕ ↦ phi v₀ (v (k + 1)))) := by
    refine ⟨phi v₀ p, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact phi_v₀_inertialHybridV_le hErr hα (Nat.succ_pos k) hp
  have hlim : Tendsto (fun k : ℕ ↦ phi v₀ (v k)) atTop
      (𝓝 (⨆ k : ℕ, phi v₀ (v (k + 1)))) :=
    (tendsto_add_atTop_iff_nat 1).mp (tendsto_atTop_ciSup hmono hbdd)
  by_contra hnc
  rw [Metric.cauchySeq_iff] at hnc
  push Not at hnc
  obtain ⟨ρ, hρ, hstep⟩ := hnc
  have hpair : ∀ j : ℕ, ∃ a b : ℕ, j + 1 ≤ a ∧ a ≤ b ∧ ρ ≤ ‖v a - v b‖ := by
    intro j
    obtain ⟨m, hm, n, hn, hdist⟩ := hstep (j + 1)
    rcases le_total m n with hmn | hnm
    · exact ⟨m, n, hm, hmn, by rwa [← dist_eq_norm]⟩
    · exact ⟨n, m, hn, hnm, by rwa [← dist_eq_norm, dist_comm]⟩
  choose a b ha hab hdist using hpair
  have ha_top : Tendsto a atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun j hj ↦ le_trans (by omega) (ha j)⟩
  have hb_top : Tendsto b atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun j hj ↦
      le_trans (le_trans (by omega) (ha j)) (hab j)⟩
  have hdiff_tend : Tendsto (fun j ↦ phi v₀ (v (b j)) - phi v₀ (v (a j))) atTop (𝓝 0) := by
    have hsub := (hlim.comp hb_top).sub (hlim.comp ha_top)
    rw [sub_self] at hsub
    exact hsub
  have hphi_tend : Tendsto (fun j ↦ phi (v (a j)) (v (b j))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff_tend
      (fun j ↦ phi_nonneg _ _)
      (fun j ↦ phi_inertialHybridV_nested hErr hα (le_trans (Nat.succ_pos j) (ha j)) (hab j))
  have ha_bdd : Bornology.IsBounded (Set.range (fun j ↦ v (a j))) :=
    (isBounded_range_inertialHybridV hErr hα).subset (Set.range_comp_subset_range a v)
  have hnorm_tend := tendsto_norm_sub_zero_of_tendsto_phi (Or.inl ha_bdd) hphi_tend
  obtain ⟨j, hj⟩ := eventually_atTop.mp (hnorm_tend.eventually (Iio_mem_nhds hρ))
  exact (hj j le_rfl).not_ge (hdist j)

/-- **Step 3b**: `{v_k}` converges to a point `q ∈ ⋂ n ≥ 1, C_n`. -/
theorem tendsto_inertialHybridV_cauchy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedSpace.IsUniformlySmooth E] [UniformConvexSpace E]
    {T : ℕ → E → E} {Γ : Set (E → E)} {ε : ℕ → ℝ}
    (hErr : HasVanishingPhiFejerError T (commonFixedPoints Γ) ε)
    {α : ℕ → ℝ} (hα : ∀ k : ℕ, 1 ≤ k → 0 ≤ α k ∧ α k ≤ 1)
    {β : ℕ → ℝ} {v₀ : E} :
    ∃ q : E, Tendsto (inertialHybridV T ε α β v₀) atTop (𝓝 q) ∧
      q ∈ ⋂ (n : ℕ) (_ : 1 ≤ n), inertialHybridC T ε α β v₀ n := by
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete (cauchySeq_inertialHybridV hErr hα)
  refine ⟨q, hq, ?_⟩
  simp only [mem_iInter]
  intro n hn
  have hCn_cl : IsClosed (inertialHybridC T ε α β v₀ n) := (inertialHybridC_props hErr hα hn).2.1
  have hev : ∀ᶠ k in atTop, inertialHybridV T ε α β v₀ k ∈ inertialHybridC T ε α β v₀ n :=
    eventually_atTop.mpr ⟨n, fun k hk ↦
      inertialHybridC_antitone hn hk (inertialHybridV_mem_C hErr hα (hn.trans hk))⟩
  exact hCn_cl.mem_of_tendsto hq hev

/-- **Step 3c**: if `v_k → q` and `{β_k}_{k ≥ 1}` is bounded, then
`w_k → q`. -/
theorem tendsto_inertialHybridW_of_tendsto {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace.IsSmoothNorm E] {T : ℕ → E → E} {ε α β : ℕ → ℝ} {v₀ q : E}
    (hv : Tendsto (inertialHybridV T ε α β v₀) atTop (𝓝 q))
    (hβ : Bornology.IsBounded (β '' Set.Ici 1)) :
    Tendsto (inertialHybridW T ε α β v₀) atTop (𝓝 q) := by
  obtain ⟨C, hC⟩ := hβ.exists_norm_le
  set B : ℝ := max C 0
  have hv_prev : Tendsto (fun k : ℕ ↦ inertialHybridV T ε α β v₀ (k - 1)) atTop (𝓝 q) :=
    hv.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N + 1, fun k hk ↦ Nat.le_sub_of_add_le hk⟩)
  have hdiff_norm : Tendsto (fun k : ℕ ↦
      B * ‖inertialHybridV T ε α β v₀ k - inertialHybridV T ε α β v₀ (k - 1)‖) atTop (𝓝 0) := by
    have hdiff : Tendsto (fun k : ℕ ↦
        inertialHybridV T ε α β v₀ k - inertialHybridV T ε α β v₀ (k - 1)) atTop (𝓝 0) := by
      simpa only [sub_self] using hv.sub hv_prev
    simpa only [norm_zero, mul_zero] using hdiff.norm.const_mul B
  have hw_sub_v : Tendsto (fun k : ℕ ↦
      ‖inertialHybridW T ε α β v₀ k - inertialHybridV T ε α β v₀ k‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiff_norm
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hw_sub : inertialHybridW T ε α β v₀ k - inertialHybridV T ε α β v₀ k =
        β k • (inertialHybridV T ε α β v₀ k - inertialHybridV T ε α β v₀ (k - 1)) := by
      rw [inertialHybridW_eq]; abel
    rw [hw_sub, norm_smul, Real.norm_eq_abs]
    have hβ_le : |β k| ≤ B := (Real.norm_eq_abs (β k) ▸ hC (β k) ⟨k, hk, rfl⟩).trans
      (le_max_left _ _)
    exact mul_le_mul_of_nonneg_right hβ_le (norm_nonneg _)
  have hw_sub_zero : Tendsto (fun k : ℕ ↦
      inertialHybridW T ε α β v₀ k - inertialHybridV T ε α β v₀ k) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hw_sub_v
  have hsum := hw_sub_zero.add hv
  simpa only [sub_add_cancel, zero_add] using hsum

/-- **Step 3d**: `‖T_k (w_k) - w_k‖ → 0`. -/
theorem tendsto_norm_T_inertialHybridW_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedSpace.IsUniformlySmooth E] [UniformConvexSpace E]
    {T : ℕ → E → E} {Γ : Set (E → E)} {ε : ℕ → ℝ}
    (hErr : HasVanishingPhiFejerError T (commonFixedPoints Γ) ε)
    {α : ℕ → ℝ} {αBar : ℝ} (hαBar : αBar < 1)
    (hα : ∀ k : ℕ, 1 ≤ k → 0 ≤ α k ∧ α k ≤ αBar)
    {β : ℕ → ℝ} (hβ : Bornology.IsBounded (β '' Set.Ici 1)) {v₀ : E} :
    Tendsto (fun k : ℕ ↦ ‖T k (inertialHybridW T ε α β v₀ k) - inertialHybridW T ε α β v₀ k‖)
      atTop (𝓝 0) := by
  have hα_one : ∀ k : ℕ, 1 ≤ k → 0 ≤ α k ∧ α k ≤ 1 := fun k hk ↦
    ⟨(hα k hk).1, (hα k hk).2.trans hαBar.le⟩
  obtain ⟨q, hv, -⟩ := tendsto_inertialHybridV_cauchy (T := T) (Γ := Γ) (ε := ε) hErr hα_one
  have hv_succ : Tendsto (fun k : ℕ ↦ inertialHybridV T ε α β v₀ (k + 1)) atTop (𝓝 q) :=
    (tendsto_add_atTop_iff_nat 1).mpr hv
  have hw : Tendsto (inertialHybridW T ε α β v₀) atTop (𝓝 q) :=
    tendsto_inertialHybridW_of_tendsto hv hβ
  have hphi_w_tend : Tendsto (fun k : ℕ ↦
      phi (inertialHybridW T ε α β v₀ k) (inertialHybridV T ε α β v₀ (k + 1))) atTop (𝓝 0) := by
    have hpair : Tendsto (fun k : ℕ ↦
        (inertialHybridW T ε α β v₀ k, inertialHybridV T ε α β v₀ (k + 1))) atTop (𝓝 (q, q)) := by
      rw [nhds_prod_eq]
      exact hw.prodMk hv_succ
    have hcomp := (continuous_phi (E := E)).continuousAt.tendsto.comp hpair
    rw [phi_self] at hcomp
    exact hcomp
  have hε_nonneg := (hasVanishingPhiFejerError_iff.mp hErr).2.1
  have hε_tend := (hasVanishingPhiFejerError_iff.mp hErr).2.2.1
  have hδ_tend : Tendsto (fun k : ℕ ↦ (1 - α k) * ε k) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hε_tend ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with k hk
      exact mul_nonneg (sub_nonneg.mpr (hα_one k hk).2) (hε_nonneg k hk)
    · filter_upwards [eventually_ge_atTop 1] with k hk
      exact mul_le_of_le_one_left (hε_nonneg k hk) (by linarith [(hα k hk).1])
  have hphi_y_tend : Tendsto (fun k : ℕ ↦
      phi (inertialHybridY T ε α β v₀ k) (inertialHybridV T ε α β v₀ (k + 1))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using hphi_w_tend.add hδ_tend)
      (Eventually.of_forall fun _ ↦ phi_nonneg _ _) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hv_mem := inertialHybridV_mem_C hErr hα_one (β := β) (v₀ := v₀) (Nat.succ_pos k)
    exact ((mem_inertialHybridC_succ_iff hk).mp hv_mem).2
  have hv_succ_bdd : Bornology.IsBounded (Set.range (fun k : ℕ ↦
      inertialHybridV T ε α β v₀ (k + 1))) :=
    (isBounded_range_inertialHybridV hErr hα_one).subset
      (Set.range_comp_subset_range Nat.succ (inertialHybridV T ε α β v₀))
  have hy_sub_v : Tendsto (fun k : ℕ ↦
      ‖inertialHybridY T ε α β v₀ k - inertialHybridV T ε α β v₀ (k + 1)‖) atTop (𝓝 0) :=
    tendsto_norm_sub_zero_of_tendsto_phi (Or.inr hv_succ_bdd) hphi_y_tend
  have hv_sub_w : Tendsto (fun k : ℕ ↦
      ‖inertialHybridV T ε α β v₀ (k + 1) - inertialHybridW T ε α β v₀ k‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hv_succ.sub hw).norm
  have hy_sub_w : Tendsto (fun k : ℕ ↦
      ‖inertialHybridY T ε α β v₀ k - inertialHybridW T ε α β v₀ k‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hy_sub_v.add hv_sub_w)
      (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    simpa only [sub_add_sub_cancel] using norm_add_le
      (inertialHybridY T ε α β v₀ k - inertialHybridV T ε α β v₀ (k + 1))
      (inertialHybridV T ε α β v₀ (k + 1) - inertialHybridW T ε α β v₀ k)
  have hpos : 0 < 1 - αBar := sub_pos.mpr hαBar
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using hy_sub_w.const_mul (1 - αBar)⁻¹)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hy_sub_eq : inertialHybridY T ε α β v₀ k - inertialHybridW T ε α β v₀ k =
      (1 - α k) • (T k (inertialHybridW T ε α β v₀ k) - inertialHybridW T ε α β v₀ k) := by
    rw [inertialHybridY_eq, smul_sub, sub_smul, sub_smul, one_smul, one_smul]; abel
  have h1a : 1 - αBar ≤ 1 - α k := sub_le_sub_left (hα k hk).2 1
  have hnorm_eq : ‖inertialHybridY T ε α β v₀ k - inertialHybridW T ε α β v₀ k‖ =
      (1 - α k) * ‖T k (inertialHybridW T ε α β v₀ k) - inertialHybridW T ε α β v₀ k‖ := by
    rw [hy_sub_eq, norm_smul, Real.norm_of_nonneg (hpos.le.trans h1a)]
  have hmul_le : (1 - αBar) *
      ‖T k (inertialHybridW T ε α β v₀ k) - inertialHybridW T ε α β v₀ k‖ ≤
      ‖inertialHybridY T ε α β v₀ k - inertialHybridW T ε α β v₀ k‖ := by
    rw [hnorm_eq]
    exact mul_le_mul_of_nonneg_right h1a (norm_nonneg _)
  calc ‖T k (inertialHybridW T ε α β v₀ k) - inertialHybridW T ε α β v₀ k‖
      = (1 - αBar)⁻¹ * ((1 - αBar) *
          ‖T k (inertialHybridW T ε α β v₀ k) - inertialHybridW T ε α β v₀ k‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    _ ≤ (1 - αBar)⁻¹ * ‖inertialHybridY T ε α β v₀ k - inertialHybridW T ε α β v₀ k‖ :=
        mul_le_mul_of_nonneg_left hmul_le (inv_nonneg.mpr hpos.le)

/-- **Step 4a (NST transfer)**: for every `T₀ ∈ Γ`, `‖T₀ (w_k) - w_k‖ → 0`. -/
theorem tendsto_norm_mem_gamma_inertialHybridW_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedSpace.IsUniformlySmooth E] [UniformConvexSpace E]
    {T : ℕ → E → E} {Γ : Set (E → E)} (hNST : SatisfiesNSTCondition T Γ)
    {ε : ℕ → ℝ} (hErr : HasVanishingPhiFejerError T (commonFixedPoints Γ) ε)
    {α : ℕ → ℝ} {αBar : ℝ} (hαBar : αBar < 1)
    (hα : ∀ k : ℕ, 1 ≤ k → 0 ≤ α k ∧ α k ≤ αBar)
    {β : ℕ → ℝ} (hβ : Bornology.IsBounded (β '' Set.Ici 1)) {v₀ : E} :
    ∀ T₀ ∈ Γ,
      Tendsto (fun k : ℕ ↦ ‖T₀ (inertialHybridW T ε α β v₀ k) - inertialHybridW T ε α β v₀ k‖)
        atTop (𝓝 0) := by
  have hα_one : ∀ k : ℕ, 1 ≤ k → 0 ≤ α k ∧ α k ≤ 1 := fun k hk ↦
    ⟨(hα k hk).1, (hα k hk).2.trans hαBar.le⟩
  obtain ⟨q, hv, -⟩ := tendsto_inertialHybridV_cauchy (T := T) (Γ := Γ) (ε := ε) hErr hα_one
  have hw_bdd : Bornology.IsBounded (Set.range (inertialHybridW T ε α β v₀)) :=
    Metric.isBounded_range_of_tendsto _ (tendsto_inertialHybridW_of_tendsto hv hβ)
  have hres : Tendsto (fun k ↦ ‖inertialHybridW T ε α β v₀ k -
      T k (inertialHybridW T ε α β v₀ k)‖) atTop (𝓝 0) := by
    simpa only [norm_sub_rev] using
      tendsto_norm_T_inertialHybridW_sub hErr hαBar hα hβ (v₀ := v₀)
  intro T₀ hT₀
  have hnst := (satisfiesNSTCondition_iff.mp hNST).2.2 hw_bdd hres T₀ hT₀
  simpa only [norm_sub_rev] using hnst

/-- **Step 4b**: the limit `q` of `{v_k}` lies in `commonFixedPoints Γ`. -/
theorem inertialHybridV_limit_mem_commonFixedPoints {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedSpace.IsUniformlySmooth E] [UniformConvexSpace E]
    {T : ℕ → E → E} {Γ : Set (E → E)} (hΓ_closed : ∀ T₀ ∈ Γ, HasClosedGraph T₀)
    (hNST : SatisfiesNSTCondition T Γ) {ε : ℕ → ℝ}
    (hErr : HasVanishingPhiFejerError T (commonFixedPoints Γ) ε)
    {α : ℕ → ℝ} {αBar : ℝ} (hαBar : αBar < 1)
    (hα : ∀ k : ℕ, 1 ≤ k → 0 ≤ α k ∧ α k ≤ αBar)
    {β : ℕ → ℝ} (hβ : Bornology.IsBounded (β '' Set.Ici 1))
    {v₀ q : E} (hv : Tendsto (inertialHybridV T ε α β v₀) atTop (𝓝 q)) :
    q ∈ commonFixedPoints Γ := by
  rw [mem_commonFixedPoints_iff]
  intro T₀ hT₀
  have hw : Tendsto (inertialHybridW T ε α β v₀) atTop (𝓝 q) :=
    tendsto_inertialHybridW_of_tendsto hv hβ
  have hT₀_sub : Tendsto (fun k ↦ T₀ (inertialHybridW T ε α β v₀ k) -
      inertialHybridW T ε α β v₀ k) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_norm_mem_gamma_inertialHybridW_sub hNST hErr hαBar hα hβ T₀ hT₀)
  have hT₀w : Tendsto (fun k ↦ T₀ (inertialHybridW T ε α β v₀ k)) atTop (𝓝 q) := by
    simpa only [sub_add_cancel, zero_add] using hT₀_sub.add hw
  exact (hΓ_closed T₀ hT₀).fixedPt_of_tendsto hw hT₀w

end StepsThreeAndFour

/-! ### Main Theorem -/

section MainTheorem

/-- **Inertial hybrid retraction theorem**: in a uniformly smooth and
uniformly convex real Banach space, under the NST-condition, closed-graph generalized
nonexpansive family `Γ`, vanishing-error `phi`-Fejér property, `0 ≤ α_k ≤ αBar < 1`, and bounded
`{β_k}`, every constraint set `C_k` is a nonempty closed sunny generalized nonexpansive retract,
`v_{k+1}` agrees with the unique sunny generalized nonexpansive retraction onto `C_{k+1}`
evaluated at `v_0`, and `{v_k}` converges strongly to
`phiProj (commonFixedPoints Γ) v_0 = R_F v_0`. -/
theorem inertialHybridRetraction_main {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedSpace.IsUniformlySmooth E] [UniformConvexSpace E]
    {T : ℕ → E → E} {Γ : Set (E → E)}
    (hΓ_closed : ∀ T₀ ∈ Γ, HasClosedGraph T₀)
    (hΓ_nonexp : ∀ T₀ ∈ Γ, IsGenNonexpansive T₀)
    (hNST : SatisfiesNSTCondition T Γ)
    {ε : ℕ → ℝ} (hErr : HasVanishingPhiFejerError T (commonFixedPoints Γ) ε)
    {α : ℕ → ℝ} {αBar : ℝ} (hαBar : αBar < 1)
    (hα : ∀ k : ℕ, 1 ≤ k → 0 ≤ α k ∧ α k ≤ αBar)
    {β : ℕ → ℝ} (hβ : Bornology.IsBounded (β '' Set.Ici 1))
    (v₀ : E) :
    (∀ k : ℕ, 1 ≤ k →
        (inertialHybridC T ε α β v₀ k).Nonempty ∧
          IsClosed (inertialHybridC T ε α β v₀ k) ∧
          IsSunnyGenNonexpRetract (inertialHybridC T ε α β v₀ k)) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ R : E → E,
        IsSunnyGenNonexpRetractionOnto R (inertialHybridC T ε α β v₀ (k + 1)) →
          inertialHybridV T ε α β v₀ (k + 1) = R v₀) ∧
      Tendsto (inertialHybridV T ε α β v₀) atTop (𝓝 (phiProj (commonFixedPoints Γ) v₀)) ∧
      (∀ R_F : E → E, IsSunnyGenNonexpRetractionOnto R_F (commonFixedPoints Γ) →
        Tendsto (inertialHybridV T ε α β v₀) atTop (𝓝 (R_F v₀))) := by
  have hα_one : ∀ k : ℕ, 1 ≤ k → 0 ≤ α k ∧ α k ≤ 1 := fun k hk ↦
    ⟨(hα k hk).1, (hα k hk).2.trans hαBar.le⟩
  have hC_props : ∀ k : ℕ, 1 ≤ k →
      (inertialHybridC T ε α β v₀ k).Nonempty ∧
        IsClosed (inertialHybridC T ε α β v₀ k) ∧
        IsSunnyGenNonexpRetract (inertialHybridC T ε α β v₀ k) := fun k hk ↦ by
    have h := inertialHybridC_props (T := T) (Γ := Γ) (ε := ε) hErr hα_one (β := β) (v₀ := v₀) hk
    exact ⟨h.2.2.2.2.1, h.2.1, h.2.2.2.2.2⟩
  have hv_eq_R : ∀ k : ℕ, 1 ≤ k → ∀ R : E → E,
      IsSunnyGenNonexpRetractionOnto R (inertialHybridC T ε α β v₀ (k + 1)) →
        inertialHybridV T ε α β v₀ (k + 1) = R v₀ := fun k hk R hR ↦ by
    rw [inertialHybridV_succ T ε α β v₀ hk]
    exact (eq_phiProj_of_isSunnyGenNonexpRetractionOnto hR v₀).symm
  obtain ⟨q, hv_tend, -⟩ := tendsto_inertialHybridV_cauchy (T := T) (Γ := Γ) (ε := ε) hErr hα_one
  have hq_mem : q ∈ commonFixedPoints Γ :=
    inertialHybridV_limit_mem_commonFixedPoints hΓ_closed hNST hErr hαBar hα hβ hv_tend
  have hq_min : IsMinOn (fun z : E ↦ phi v₀ z) (commonFixedPoints Γ) q := by
    rw [isMinOn_iff]
    intro p hp
    have hphi_tend : Tendsto (fun k : ℕ ↦ phi v₀ (inertialHybridV T ε α β v₀ k)) atTop
        (𝓝 (phi v₀ q)) :=
      (continuous_phi_right v₀).continuousAt.tendsto.comp hv_tend
    have hle_ev : ∀ᶠ k in atTop, phi v₀ (inertialHybridV T ε α β v₀ k) ≤ phi v₀ p :=
      eventually_atTop.mpr ⟨1, fun k hk ↦ phi_v₀_inertialHybridV_le hErr hα_one hk hp⟩
    exact le_of_tendsto hphi_tend hle_ev
  have hconv_any : ∀ R_F : E → E, IsSunnyGenNonexpRetractionOnto R_F (commonFixedPoints Γ) →
      Tendsto (inertialHybridV T ε α β v₀) atTop (𝓝 (R_F v₀)) := fun R_F hR_F ↦ by
    have hq_eq : q = R_F v₀ := (retraction_uniqueMin hR_F v₀).2 q hq_mem hq_min
    rwa [← hq_eq]
  have hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) :=
    NormedSpace.surjective_inclusionInDoubleDual_of_isUniformlySmooth
  have hF_ret : IsSunnyGenNonexpRetract (commonFixedPoints Γ) :=
    (isSunnyGenNonexpRetract_commonFixedPoints hRefl hΓ_nonexp
      (hasVanishingPhiFejerError_iff.mp hErr).1).2
  have hconv_proj :
      Tendsto (inertialHybridV T ε α β v₀) atTop (𝓝 (phiProj (commonFixedPoints Γ) v₀)) :=
    hconv_any (phiProj (commonFixedPoints Γ)) (isSunnyGenNonexpRetractionOnto_phiProj hF_ret)
  exact ⟨hC_props, hv_eq_R, hconv_proj, hconv_any⟩

end MainTheorem

end Papers.arxiv_2606_00528
