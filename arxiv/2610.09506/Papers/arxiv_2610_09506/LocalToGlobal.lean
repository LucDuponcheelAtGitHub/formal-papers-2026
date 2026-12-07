module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sawyer Jack Robertson, "Mixing Times of
   Switch Chains via High-Dimensional Expansion", arXiv:2610.09506,
   https://arxiv.org/abs/2610.09506v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_09506.SimplicialWalks

/-!
# Dirichlet Energy Decomposition on Links and Local-to-Global Spectral Gaps

This module establishes the link-wise Dirichlet energy decomposition and the Alev–Rao
local-to-global spectral gap theorem from `v4.tex` (`arXiv:2610.09506`):

1. **Dirichlet energy decomposition on links**:
   `sdiff_mem_link_union_level`, `union_mem_link_level`, `liftSlice` ($g^{(\rho)}$),
   `dirichlet_energy_decomposition_prob`, `dirichlet_energy_decomposition_var`,
   `dirichlet_energy_decomposition_energy`, and the combined theorem
   `dirichlet_energy_decomposition`.
2. **Local-to-global spectral gap theorem (Alev–Rao)**:
   `SimplicialComplex.maxLinkSecondEigenvalue` ($\gamma_j$), the one-step local spectral comparison
   `dirichletEnergy_downUpWalk_pred_ge`, and the product bound `alev_rao_local_to_global`.

## Main declarations

- `Papers.arxiv_2610_09506.liftSlice`,
  `Papers.arxiv_2610_09506.dirichlet_energy_decomposition_prob`,
  `Papers.arxiv_2610_09506.dirichlet_energy_decomposition_var`,
  `Papers.arxiv_2610_09506.dirichlet_energy_decomposition_energy`,
  `Papers.arxiv_2610_09506.dirichlet_energy_decomposition`.
- `Papers.arxiv_2610_09506.SimplicialComplex.maxLinkSecondEigenvalue`,
  `Papers.arxiv_2610_09506.dirichletEnergy_downUpWalk_pred_ge`,
  `Papers.arxiv_2610_09506.alev_rao_local_to_global`.

## Source correspondence

- `v4.tex` (`arXiv:2610.09506`):
  - `\label{thm:alev-rao}`, `\label{eq:local-to-global-eigenvalue}`:
    `SimplicialComplex.maxLinkSecondEigenvalue`, `alev_rao_local_to_global`.
  - `\label{lem:dirichlet-energy-decomposition}`, `\label{eq:fact-1}`:
    `dirichlet_energy_decomposition_prob`, `dirichlet_energy_decomposition_var`,
    `dirichlet_energy_decomposition_energy`, `dirichlet_energy_decomposition`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix
open Finset ProbabilityTheory

namespace Papers.arxiv_2610_09506

/-! ### 1. Dirichlet Energy Decomposition on Links -/

section EnergyDecomposition
variable {α : Type*} [DecidableEq α]

/-- Set-difference face membership: if $\sigma \in \mathcal{X}(m - k)$, $\eta \in
\mathcal{X}^{(\sigma)}(k)$, and $\rho \in \mathcal{X}^{(\sigma)}(k - \ell)$ with $\rho \subseteq
\eta$, then $\eta \setminus \rho \in \mathcal{X}^{(\sigma \cup \rho)}(\ell)$. -/
theorem sdiff_mem_link_union_level {X : SimplicialComplex α} {m k ℓ : ℕ}
    {σ : Finset α} (hσ : σ ∈ X.level (m - k)) (hℓ : ℓ ≤ k)
    {η ρ : Finset α} (hη : η ∈ (X.link σ).level k) (hρ : ρ ∈ (X.link σ).level (k - ℓ))
    (hρη : ρ ⊆ η) :
    η \ ρ ∈ (X.link (σ ∪ ρ)).level ℓ := by
  have hσX := ((X.mem_level_iff (m - k) σ).mp hσ).1
  obtain ⟨hηL, hηcard⟩ := ((X.link σ).mem_level_iff k η).mp hη
  obtain ⟨hρL, hρcard⟩ := ((X.link σ).mem_level_iff (k - ℓ) ρ).mp hρ
  rw [← SimplicialComplex.link_link hσX hρL, SimplicialComplex.mem_link_level_iff hρL]
  refine ⟨disjoint_sdiff_self_right, ?_, ?_⟩
  · rwa [union_sdiff_of_subset hρη]
  · rw [card_sdiff_of_subset hρη, hηcard, hρcard, Nat.sub_sub_self hℓ]

/-- Disjoint-union face membership: if $\sigma \in \mathcal{X}(m - k)$, $\rho \in
\mathcal{X}^{(\sigma)}(k - \ell)$, and $\eta' \in \mathcal{X}^{(\sigma \cup \rho)}(\ell)$, then
$\rho \cup \eta' \in \mathcal{X}^{(\sigma)}(k)$. -/
theorem union_mem_link_level {X : SimplicialComplex α} {m k ℓ : ℕ}
    {σ : Finset α} (hσ : σ ∈ X.level (m - k)) (hℓ : ℓ ≤ k)
    {ρ η' : Finset α} (hρ : ρ ∈ (X.link σ).level (k - ℓ))
    (hη' : η' ∈ (X.link (σ ∪ ρ)).level ℓ) :
    ρ ∪ η' ∈ (X.link σ).level k := by
  have hσX := ((X.mem_level_iff (m - k) σ).mp hσ).1
  obtain ⟨hρL, hρcard⟩ := ((X.link σ).mem_level_iff (k - ℓ) ρ).mp hρ
  rw [← SimplicialComplex.link_link hσX hρL, SimplicialComplex.mem_link_level_iff hρL] at hη'
  obtain ⟨hdisj, hunion, hη'card⟩ := hη'
  exact ((X.link σ).mem_level_iff k (ρ ∪ η')).mpr
    ⟨hunion, by rw [card_union_of_disjoint hdisj, hρcard, hη'card, Nat.sub_add_cancel hℓ]⟩

/-- Slice restriction $g^{(\rho)}(\eta') = g(\rho \cup \eta')$ on $\mathcal{X}^{(\sigma \cup
\rho)}(\ell)$ for $\rho \in \mathcal{X}^{(\sigma)}(k - \ell)$ and $g :
\mathcal{X}^{(\sigma)}(k) \to \mathbb{R}$. -/
def liftSlice {X : SimplicialComplex α} {m k ℓ : ℕ} {σ : Finset α}
    (hσ : σ ∈ X.level (m - k)) (hℓ : ℓ ≤ k)
    (ρ : (X.link σ).Level (k - ℓ)) (g : (X.link σ).Level k → ℝ) :
    (X.link (σ ∪ ρ.1)).Level ℓ → ℝ :=
  fun η' ↦ g ⟨ρ.1 ∪ η'.1, union_mem_link_level hσ hℓ ρ.2 η'.2⟩

@[simp]
lemma liftSlice_apply {X : SimplicialComplex α} {m k ℓ : ℕ} {σ : Finset α}
    (hσ : σ ∈ X.level (m - k)) (hℓ : ℓ ≤ k)
    (ρ : (X.link σ).Level (k - ℓ)) (g : (X.link σ).Level k → ℝ)
    (η' : (X.link (σ ∪ ρ.1)).Level ℓ) :
    liftSlice hσ hℓ ρ g η' = g ⟨ρ.1 ∪ η'.1, union_mem_link_level hσ hℓ ρ.2 η'.2⟩ := by
  unfold liftSlice; rfl

private lemma probVar_faceProb_congr {X₁ X₂ : SimplicialComplex α} (h : X₁ = X₂) (ℓ : ℕ)
    (f₁ : X₁.Level ℓ → ℝ) (f₂ : X₂.Level ℓ → ℝ)
    (hf : ∀ (x₁ : X₁.Level ℓ) (x₂ : X₂.Level ℓ), x₁.1 = x₂.1 → f₁ x₁ = f₂ x₂) :
    probVar (X₁.faceProb ℓ ℓ) f₁ = probVar (X₂.faceProb ℓ ℓ) f₂ := by
  subst h
  have heq : f₁ = f₂ := funext fun x ↦ hf x x rfl
  rw [heq]

private lemma dirichletEnergy_downUpWalk_congr {X₁ X₂ : SimplicialComplex α} (h : X₁ = X₂)
    (ℓ j : ℕ) (f₁ : X₁.Level ℓ → ℝ) (f₂ : X₂.Level ℓ → ℝ)
    (hf : ∀ (x₁ : X₁.Level ℓ) (x₂ : X₂.Level ℓ), x₁.1 = x₂.1 → f₁ x₁ = f₂ x₂) :
    dirichletEnergy (X₁.faceProb ℓ ℓ) (X₁.downUpWalk ℓ j) f₁ =
      dirichletEnergy (X₂.faceProb ℓ ℓ) (X₂.downUpWalk ℓ j) f₂ := by
  subst h
  have heq : f₁ = f₂ := funext fun x ↦ hf x x rfl
  rw [heq]

/-- First claim of the Dirichlet energy decomposition lemma:
for $\sigma \in \mathcal{X}(m - k)$, $\eta \in \mathcal{X}^{(\sigma)}(k)$, and $\rho \in
\mathcal{X}^{(\sigma)}(k - \ell)$ with $\rho \subseteq \eta$,
$$\frac{\pi_k^\sigma(\eta)}{\binom{k}{k - \ell}} =
\pi_{k - \ell}^\sigma(\rho) \, \pi_\ell^{\sigma \cup \rho}(\eta \setminus \rho).$$ -/
theorem dirichlet_energy_decomposition_prob {X : SimplicialComplex α} {m k ℓ : ℕ}
    (hX : X.IsPureOfDim m) (hℓ : ℓ ≤ k) (hk : k ≤ m)
    {σ : Finset α} (hσ : σ ∈ X.level (m - k))
    (η : (X.link σ).Level k) (ρ : (X.link σ).Level (k - ℓ)) (hρη : ρ.1 ⊆ η.1) :
    (X.link σ).faceProb k k η / (Nat.choose k (k - ℓ) : ℝ) =
      (X.link σ).faceProb k (k - ℓ) ρ *
        (X.link (σ ∪ ρ.1)).faceProb ℓ ℓ
          ⟨η.1 \ ρ.1, sdiff_mem_link_union_level hσ hℓ η.2 ρ.2 hρη⟩ := by
  have hY : (X.link σ).IsPureOfDim k := by
    have hmk : m - (m - k) = k := Nat.sub_sub_self hk
    exact hmk ▸ X.isPureOfDim_link hX hσ (Nat.sub_le m k)
  have hσX := ((X.mem_level_iff (m - k) σ).mp hσ).1
  have hρL := (((X.link σ).mem_level_iff (k - ℓ) ρ.1).mp ρ.2).1
  have hll : (X.link σ).link ρ.1 = X.link (σ ∪ ρ.1) := SimplicialComplex.link_link hσX hρL
  have hkℓ : k - (k - ℓ) = ℓ := Nat.sub_sub_self hℓ
  rw [(X.link σ).faceProb_top k η,
    (X.link σ).faceProb_eq_card_link_div hY (Nat.sub_le k ℓ) ρ, hkℓ,
    (X.link (σ ∪ ρ.1)).faceProb_top ℓ]
  have hcard_eq : (((X.link σ).link ρ.1).level ℓ).card = ((X.link (σ ∪ ρ.1)).level ℓ).card := by
    rw [hll]
  rw [hcard_eq]
  have hc_pos : 0 < ((X.link (σ ∪ ρ.1)).level ℓ).card :=
    card_pos.mpr ⟨η.1 \ ρ.1, sdiff_mem_link_union_level hσ hℓ η.2 ρ.2 hρη⟩
  have htop_pos : 0 < ((X.link σ).level k).card := card_pos.mpr ⟨η.1, η.2⟩
  have hch_pos : 0 < Nat.choose k (k - ℓ) := Nat.choose_pos (Nat.sub_le k ℓ)
  have hc_ne : (((X.link (σ ∪ ρ.1)).level ℓ).card : ℝ) ≠ 0 := by positivity
  have htop_ne : (((X.link σ).level k).card : ℝ) ≠ 0 := by positivity
  have hch_ne : (Nat.choose k (k - ℓ) : ℝ) ≠ 0 := by positivity
  field_simp [hc_ne, htop_ne, hch_ne]

private theorem dirichletEnergy_eq_expect_link_var {Y : SimplicialComplex α} {k ℓ : ℕ}
    (hY : Y.IsPureOfDim k) (hℓ : ℓ ≤ k) (g : Y.Level k → ℝ) :
    dirichletEnergy (Y.faceProb k k) (Y.downUpWalk k ℓ) g =
      probExpect (Y.faceProb k (k - ℓ)) (fun ρ ↦
        probVar ((Y.link ρ.1).faceProb ℓ ℓ)
          (fun η' ↦ g ⟨ρ.1 ∪ η'.1, by
            obtain ⟨hρY, hρcard⟩ := (Y.mem_level_iff (k - ℓ) ρ.1).mp ρ.2
            obtain ⟨hdisj, hunion, hη'card⟩ :=
              (SimplicialComplex.mem_link_level_iff hρY ℓ η'.1).mp η'.2
            exact (Y.mem_level_iff k _).mpr
              ⟨hunion, by rw [card_union_of_disjoint hdisj, hρcard, hη'card,
                Nat.sub_add_cancel hℓ]⟩⟩)) := by
  rw [dirichletEnergy_def, probExpect_def]
  have htop_pos : 0 < (Y.level k).card := card_pos.mpr (Y.level_nonempty_of_isPureOfDim hY le_rfl)
  have hch_pos : 0 < Nat.choose k (k - ℓ) := Nat.choose_pos (Nat.sub_le k ℓ)
  calc (1 / 2 : ℝ) * ∑ η : Y.Level k, ∑ τ : Y.Level k,
          Y.faceProb k k η * Y.downUpWalk k ℓ η τ * (g η - g τ) ^ 2
      = ∑ ρ : Y.Level (k - ℓ), (1 / 2 : ℝ) *
          ∑ η : Y.Level k, ∑ τ : Y.Level k,
            if ρ.1 ⊆ η.1 ∧ ρ.1 ⊆ τ.1 then
              (Y.faceProb k k η / (Nat.choose k (k - ℓ) : ℝ)) *
                (1 / (((Y.link ρ.1).level ℓ).card : ℝ)) * (g η - g τ) ^ 2
            else 0 := by
        rw [mul_sum]
        have hstep1 :
            (∑ η : Y.Level k, (1 / 2 : ℝ) * ∑ τ : Y.Level k,
              Y.faceProb k k η * Y.downUpWalk k ℓ η τ * (g η - g τ) ^ 2) =
              ∑ η : Y.Level k, ∑ τ : Y.Level k, ∑ ρ : Y.Level (k - ℓ),
                if ρ.1 ⊆ η.1 ∧ ρ.1 ⊆ τ.1 then
                  (1 / 2 : ℝ) * ((Y.faceProb k k η / (Nat.choose k (k - ℓ) : ℝ)) *
                    (1 / (((Y.link ρ.1).level ℓ).card : ℝ)) * (g η - g τ) ^ 2)
                else 0 := by
          refine sum_congr rfl fun η _ ↦ ?_
          rw [mul_sum]
          refine sum_congr rfl fun τ _ ↦ ?_
          rw [Y.downUpWalk_apply]
          have hpull :
              (1 / 2 : ℝ) * (Y.faceProb k k η * ((1 / (Nat.choose k (k - ℓ) : ℝ)) *
                ∑ ρ : Y.Level (k - ℓ),
                  if ρ.1 ⊆ η.1 ∧ ρ.1 ⊆ τ.1 then 1 / (((Y.link ρ.1).level ℓ).card : ℝ) else 0) *
                (g η - g τ) ^ 2) =
                ∑ ρ : Y.Level (k - ℓ),
                  ((1 / 2 : ℝ) * (Y.faceProb k k η / (Nat.choose k (k - ℓ) : ℝ))) *
                    (if ρ.1 ⊆ η.1 ∧ ρ.1 ⊆ τ.1 then
                      1 / (((Y.link ρ.1).level ℓ).card : ℝ) else 0) *
                    (g η - g τ) ^ 2 := by
            rw [← sum_mul, ← mul_sum]; ring
          rw [hpull]
          exact sum_congr rfl fun ρ _ ↦ by split_ifs <;> ring
        rw [hstep1]
        conv_lhs => arg 2; ext η; rw [sum_comm]
        rw [sum_comm]
        refine sum_congr rfl fun ρ _ ↦ ?_
        rw [mul_sum]
        refine sum_congr rfl fun η _ ↦ ?_
        rw [mul_sum]
        exact sum_congr rfl fun τ _ ↦ by split_ifs <;> simp
    _ = ∑ ρ : Y.Level (k - ℓ),
          Y.faceProb k (k - ℓ) ρ *
            probVar ((Y.link ρ.1).faceProb ℓ ℓ)
              (fun η' ↦ g ⟨ρ.1 ∪ η'.1, by
                obtain ⟨hρY, hρcard⟩ := (Y.mem_level_iff (k - ℓ) ρ.1).mp ρ.2
                obtain ⟨hdisj, hunion, hη'card⟩ :=
                  (SimplicialComplex.mem_link_level_iff hρY ℓ η'.1).mp η'.2
                exact (Y.mem_level_iff k _).mpr
                  ⟨hunion, by rw [card_union_of_disjoint hdisj, hρcard, hη'card,
                    Nat.sub_add_cancel hℓ]⟩⟩) := by
        refine sum_congr rfl fun ρ _ ↦ ?_
        obtain ⟨hρY, hρcard⟩ := (Y.mem_level_iff (k - ℓ) ρ.1).mp ρ.2
        have hlink_pure : (Y.link ρ.1).IsPureOfDim ℓ := by
          have hp := Y.isPureOfDim_link hY ρ.2 (Nat.sub_le k ℓ)
          rwa [Nat.sub_sub_self hℓ] at hp
        rw [probVar_eq_half_sum_sq_sub ((Y.link ρ.1).isProbDist_faceProb hlink_pure le_rfl)]
        set gρ : (Y.link ρ.1).Level ℓ → ℝ := fun η' ↦ g ⟨ρ.1 ∪ η'.1, by
          obtain ⟨hdisj, hunion, hη'card⟩ :=
            (SimplicialComplex.mem_link_level_iff hρY ℓ η'.1).mp η'.2
          exact (Y.mem_level_iff k _).mpr
            ⟨hunion, by rw [card_union_of_disjoint hdisj, hρcard, hη'card,
              Nat.sub_add_cancel hℓ]⟩⟩
        have hbij1 : ∀ f : Y.Level k → ℝ,
            (∑ η : Y.Level k, if ρ.1 ⊆ η.1 then f η else 0) =
              ∑ η' : (Y.link ρ.1).Level ℓ, f ⟨ρ.1 ∪ η'.1, by
                obtain ⟨hdisj, hunion, hη'card⟩ :=
                  (SimplicialComplex.mem_link_level_iff hρY ℓ η'.1).mp η'.2
                exact (Y.mem_level_iff k _).mpr
                  ⟨hunion, by rw [card_union_of_disjoint hdisj, hρcard, hη'card,
                    Nat.sub_add_cancel hℓ]⟩⟩ := fun f ↦ by
          rw [← sum_filter]
          refine (sum_bij (fun (η' : (Y.link ρ.1).Level ℓ) _ ↦ (⟨ρ.1 ∪ η'.1, by
              obtain ⟨hdisj, hunion, hη'card⟩ :=
                (SimplicialComplex.mem_link_level_iff hρY ℓ η'.1).mp η'.2
              exact (Y.mem_level_iff k _).mpr
                ⟨hunion, by rw [card_union_of_disjoint hdisj, hρcard, hη'card,
                  Nat.sub_add_cancel hℓ]⟩⟩ : Y.Level k))
            ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
          · intro η' _; exact mem_filter.mpr ⟨mem_univ _, subset_union_left⟩
          · intro η₁ _ η₂ _ heq
            have hd1 := ((SimplicialComplex.mem_link_level_iff hρY ℓ η₁.1).mp η₁.2).1
            have hd2 := ((SimplicialComplex.mem_link_level_iff hρY ℓ η₂.1).mp η₂.2).1
            apply Subtype.ext
            rw [← union_sdiff_cancel_left hd1, Subtype.mk.inj heq,
              union_sdiff_cancel_left hd2]
          · intro η hη
            have hsub := (mem_filter.mp hη).2
            obtain ⟨hηY, hηcard⟩ := (Y.mem_level_iff k η.1).mp η.2
            have hmem : η.1 \ ρ.1 ∈ (Y.link ρ.1).level ℓ := by
              rw [SimplicialComplex.mem_link_level_iff hρY]
              exact ⟨disjoint_sdiff_self_right, by rwa [union_sdiff_of_subset hsub],
                by rw [card_sdiff_of_subset hsub, hηcard, hρcard, Nat.sub_sub_self hℓ]⟩
            exact ⟨⟨η.1 \ ρ.1, hmem⟩, mem_univ _, Subtype.ext (union_sdiff_of_subset hsub)⟩
        have hdouble :
            (∑ η : Y.Level k, ∑ τ : Y.Level k,
              if ρ.1 ⊆ η.1 ∧ ρ.1 ⊆ τ.1 then
                (Y.faceProb k k η / (Nat.choose k (k - ℓ) : ℝ)) *
                  (1 / (((Y.link ρ.1).level ℓ).card : ℝ)) * (g η - g τ) ^ 2
              else 0) =
              Y.faceProb k (k - ℓ) ρ *
                ∑ η' : (Y.link ρ.1).Level ℓ, ∑ τ' : (Y.link ρ.1).Level ℓ,
                  (Y.link ρ.1).faceProb ℓ ℓ η' * (Y.link ρ.1).faceProb ℓ ℓ τ' *
                    (gρ η' - gρ τ') ^ 2 := by
          have houter :
              (∑ η : Y.Level k, ∑ τ : Y.Level k,
                if ρ.1 ⊆ η.1 ∧ ρ.1 ⊆ τ.1 then
                  (Y.faceProb k k η / (Nat.choose k (k - ℓ) : ℝ)) *
                    (1 / (((Y.link ρ.1).level ℓ).card : ℝ)) * (g η - g τ) ^ 2
                else 0) =
                ∑ η : Y.Level k,
                  if ρ.1 ⊆ η.1 then
                    ∑ τ : Y.Level k,
                      if ρ.1 ⊆ τ.1 then
                        (Y.faceProb k k η / (Nat.choose k (k - ℓ) : ℝ)) *
                          (1 / (((Y.link ρ.1).level ℓ).card : ℝ)) * (g η - g τ) ^ 2
                      else 0
                  else 0 := by
            refine sum_congr rfl fun η _ ↦ ?_
            by_cases hρη : ρ.1 ⊆ η.1 <;> simp [hρη]
          rw [houter, hbij1, mul_sum]
          refine sum_congr rfl fun η' _ ↦ ?_
          rw [hbij1, mul_sum]
          refine sum_congr rfl fun τ' _ ↦ ?_
          rw [Y.faceProb_top k _, Y.faceProb_eq_card_link_div hY (Nat.sub_le k ℓ) ρ,
            Nat.sub_sub_self hℓ, (Y.link ρ.1).faceProb_top ℓ η',
            (Y.link ρ.1).faceProb_top ℓ τ']
          have hc_pos : 0 < ((Y.link ρ.1).level ℓ).card := card_pos.mpr ⟨η'.1, η'.2⟩
          have hc_ne : (((Y.link ρ.1).level ℓ).card : ℝ) ≠ 0 := by positivity
          have htop_ne : ((Y.level k).card : ℝ) ≠ 0 := by positivity
          have hch_ne : (Nat.choose k (k - ℓ) : ℝ) ≠ 0 := by positivity
          have hg1 : g ⟨ρ.1 ∪ η'.1, _⟩ = gρ η' := rfl
          have hg2 : g ⟨ρ.1 ∪ τ'.1, _⟩ = gρ τ' := rfl
          rw [hg1, hg2]
          field_simp [hc_ne, htop_ne, hch_ne]
        rw [hdouble]; ring

/-- Second claim of the Dirichlet energy decomposition lemma:
$$\mathcal{E}_{\mathbf{P}_\ell^{(\sigma)}}(g, g) =
\mathbb{E}_{\rho \sim \pi_{k - \ell}^\sigma}
\bigl[\mathrm{Var}_{\eta' \sim \pi_\ell^{\sigma \cup \rho}}(g^{(\rho)}(\eta'))\bigr].$$ -/
theorem dirichlet_energy_decomposition_var {X : SimplicialComplex α} {m k ℓ : ℕ}
    (hX : X.IsPureOfDim m) (hℓ : ℓ ≤ k) (hk : k ≤ m)
    {σ : Finset α} (hσ : σ ∈ X.level (m - k))
    (g : (X.link σ).Level k → ℝ) :
    dirichletEnergy ((X.link σ).faceProb k k) ((X.link σ).downUpWalk k ℓ) g =
      probExpect ((X.link σ).faceProb k (k - ℓ)) (fun ρ ↦
        probVar ((X.link (σ ∪ ρ.1)).faceProb ℓ ℓ) (liftSlice hσ hℓ ρ g)) := by
  have hY : (X.link σ).IsPureOfDim k := by
    have hp := X.isPureOfDim_link hX hσ (Nat.sub_le m k)
    rwa [Nat.sub_sub_self hk] at hp
  rw [dirichletEnergy_eq_expect_link_var hY hℓ g, probExpect_def, probExpect_def]
  refine sum_congr rfl fun ρ _ ↦ ?_
  congr 1
  have hσX := ((X.mem_level_iff (m - k) σ).mp hσ).1
  have hρL := (((X.link σ).mem_level_iff (k - ℓ) ρ.1).mp ρ.2).1
  exact probVar_faceProb_congr (SimplicialComplex.link_link hσX hρL) ℓ _ _
    fun x₁ x₂ hx ↦ by
      simp only [liftSlice_apply]
      exact congrArg g (Subtype.ext (congrArg (ρ.1 ∪ ·) hx))

private theorem dirichletEnergy_eq_expect_link_energy {Y : SimplicialComplex α} {k ℓ j : ℕ}
    (hY : Y.IsPureOfDim k) (hj : j ≤ ℓ) (hℓ : ℓ ≤ k) (g : Y.Level k → ℝ) :
    dirichletEnergy (Y.faceProb k k) (Y.downUpWalk k j) g =
      probExpect (Y.faceProb k (k - ℓ)) (fun ρ ↦
        dirichletEnergy ((Y.link ρ.1).faceProb ℓ ℓ) ((Y.link ρ.1).downUpWalk ℓ j)
          (fun η' ↦ g ⟨ρ.1 ∪ η'.1, by
            obtain ⟨hρY, hρcard⟩ := (Y.mem_level_iff (k - ℓ) ρ.1).mp ρ.2
            obtain ⟨hdisj, hunion, hη'card⟩ :=
              (SimplicialComplex.mem_link_level_iff hρY ℓ η'.1).mp η'.2
            exact (Y.mem_level_iff k _).mpr
              ⟨hunion, by rw [card_union_of_disjoint hdisj, hρcard, hη'card,
                Nat.sub_add_cancel hℓ]⟩⟩)) := by
  have hjk : j ≤ k := hj.trans hℓ
  rw [dirichletEnergy_eq_expect_link_var hY hjk g, probExpect_def, probExpect_def]
  have hrhs :
      (∑ ρ : Y.Level (k - ℓ), Y.faceProb k (k - ℓ) ρ *
        dirichletEnergy ((Y.link ρ.1).faceProb ℓ ℓ) ((Y.link ρ.1).downUpWalk ℓ j)
          (fun η' ↦ g ⟨ρ.1 ∪ η'.1, by
            obtain ⟨hρY, hρcard⟩ := (Y.mem_level_iff (k - ℓ) ρ.1).mp ρ.2
            obtain ⟨hdisj, hunion, hη'card⟩ :=
              (SimplicialComplex.mem_link_level_iff hρY ℓ η'.1).mp η'.2
            exact (Y.mem_level_iff k _).mpr
              ⟨hunion, by rw [card_union_of_disjoint hdisj, hρcard, hη'card,
                Nat.sub_add_cancel hℓ]⟩⟩)) =
        ∑ ρ : Y.Level (k - ℓ), ∑ τ : Y.Level (k - j),
          if ρ.1 ⊆ τ.1 then
            (Y.faceProb k (k - j) τ / (Nat.choose (k - j) (k - ℓ) : ℝ)) *
              probVar ((Y.link τ.1).faceProb j j)
                (fun η'' ↦ g ⟨τ.1 ∪ η''.1, by
                  obtain ⟨hτY, hτcard⟩ := (Y.mem_level_iff (k - j) τ.1).mp τ.2
                  obtain ⟨hdisj, hunion, hη''card⟩ :=
                    (SimplicialComplex.mem_link_level_iff hτY j η''.1).mp η''.2
                  exact (Y.mem_level_iff k _).mpr
                    ⟨hunion, by rw [card_union_of_disjoint hdisj, hτcard, hη''card,
                      Nat.sub_add_cancel hjk]⟩⟩)
          else 0 := by
    refine sum_congr rfl fun ρ _ ↦ ?_
    obtain ⟨hρY, hρcard⟩ := (Y.mem_level_iff (k - ℓ) ρ.1).mp ρ.2
    have hlink_pure : (Y.link ρ.1).IsPureOfDim ℓ := by
      have hp := Y.isPureOfDim_link hY ρ.2 (Nat.sub_le k ℓ)
      rwa [Nat.sub_sub_self hℓ] at hp
    rw [dirichletEnergy_eq_expect_link_var hlink_pure hj, probExpect_def, mul_sum, ← sum_filter]
    refine sum_bij
      (fun (τ' : (Y.link ρ.1).Level (ℓ - j)) _ ↦ (⟨ρ.1 ∪ τ'.1, by
        obtain ⟨hdisj, hunion, hτ'card⟩ :=
          (SimplicialComplex.mem_link_level_iff hρY (ℓ - j) τ'.1).mp τ'.2
        exact (Y.mem_level_iff (k - j) _).mpr
          ⟨hunion, by rw [card_union_of_disjoint hdisj, hρcard, hτ'card]; omega⟩⟩ :
        Y.Level (k - j)))
      ?_ ?_ ?_ ?_
    · intro τ' _; exact mem_filter.mpr ⟨mem_univ _, subset_union_left⟩
    · intro τ₁ _ τ₂ _ heq
      have hd1 := ((SimplicialComplex.mem_link_level_iff hρY (ℓ - j) τ₁.1).mp τ₁.2).1
      have hd2 := ((SimplicialComplex.mem_link_level_iff hρY (ℓ - j) τ₂.1).mp τ₂.2).1
      apply Subtype.ext
      rw [← union_sdiff_cancel_left hd1, Subtype.mk.inj heq, union_sdiff_cancel_left hd2]
    · intro τ hτ
      have hsub := (mem_filter.mp hτ).2
      obtain ⟨hτY, hτcard⟩ := (Y.mem_level_iff (k - j) τ.1).mp τ.2
      have hmem : τ.1 \ ρ.1 ∈ (Y.link ρ.1).level (ℓ - j) := by
        rw [SimplicialComplex.mem_link_level_iff hρY]
        exact ⟨disjoint_sdiff_self_right, by rwa [union_sdiff_of_subset hsub],
          by rw [card_sdiff_of_subset hsub, hτcard, hρcard]; omega⟩
      exact ⟨⟨τ.1 \ ρ.1, hmem⟩, mem_univ _, Subtype.ext (union_sdiff_of_subset hsub)⟩
    · intro τ' _
      have hτ'L := (((Y.link ρ.1).mem_level_iff (ℓ - j) τ'.1).mp τ'.2).1
      have hll : (Y.link ρ.1).link τ'.1 = Y.link (ρ.1 ∪ τ'.1) :=
        SimplicialComplex.link_link hρY hτ'L
      rw [← mul_assoc]
      refine congrArg₂ (· * ·) ?_
        (probVar_faceProb_congr hll j _ _ fun x₁ x₂ hx ↦
          congrArg g (Subtype.ext ((union_assoc ρ.1 τ'.1 x₁.1).symm.trans
            (congrArg ((ρ.1 ∪ τ'.1) ∪ ·) hx))))
      let τ_full : Y.Level (k - j) := ⟨ρ.1 ∪ τ'.1, by
        obtain ⟨hdisj, hunion, hτ'card⟩ :=
          (SimplicialComplex.mem_link_level_iff hρY (ℓ - j) τ'.1).mp τ'.2
        exact (Y.mem_level_iff (k - j) _).mpr
          ⟨hunion, by rw [card_union_of_disjoint hdisj, hρcard, hτ'card]; omega⟩⟩
      rw [Y.faceProb_eq_card_link_div hY (Nat.sub_le k ℓ) ρ,
        (Y.link ρ.1).faceProb_eq_card_link_div hlink_pure (Nat.sub_le ℓ j) τ',
        Y.faceProb_eq_card_link_div hY (Nat.sub_le k j) τ_full,
        Nat.sub_sub_self hℓ, Nat.sub_sub_self hj, Nat.sub_sub_self hjk]
      have hcard_ll : (((Y.link ρ.1).link τ'.1).level j).card =
          ((Y.link τ_full.1).level j).card := by
        change (((Y.link ρ.1).link τ'.1).level j).card = ((Y.link (ρ.1 ∪ τ'.1)).level j).card
        rw [hll]
      rw [hcard_ll]
      have hc_rho : 0 < ((Y.link ρ.1).level ℓ).card :=
        card_pos.mpr (SimplicialComplex.level_nonempty_of_isPureOfDim hlink_pure le_rfl)
      have htop_pos : 0 < (Y.level k).card :=
        card_pos.mpr (SimplicialComplex.level_nonempty_of_isPureOfDim hY le_rfl)
      have hbinom_nat :
          Nat.choose k (k - ℓ) * Nat.choose ℓ (ℓ - j) =
            Nat.choose k (k - j) * Nat.choose (k - j) (k - ℓ) := by
        have h := @Nat.choose_mul k (k - j) (k - ℓ) (by omega)
        have hsub1 : k - (k - ℓ) = ℓ := Nat.sub_sub_self hℓ
        have hsub2 : k - j - (k - ℓ) = ℓ - j := by omega
        rw [hsub1, hsub2] at h
        exact h.symm
      have hbinom :
          (Nat.choose k (k - ℓ) : ℝ) * (Nat.choose ℓ (ℓ - j) : ℝ) =
            (Nat.choose k (k - j) : ℝ) * (Nat.choose (k - j) (k - ℓ) : ℝ) := by
        exact_mod_cast hbinom_nat
      have hc_ne : (((Y.link ρ.1).level ℓ).card : ℝ) ≠ 0 := by positivity
      have htop_ne : ((Y.level k).card : ℝ) ≠ 0 := by positivity
      have hch1 : (Nat.choose k (k - ℓ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.sub_le k ℓ)).ne'
      have hch2 : (Nat.choose ℓ (ℓ - j) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.sub_le ℓ j)).ne'
      have hch3 : (Nat.choose k (k - j) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.sub_le k j)).ne'
      have hch4 : (Nat.choose (k - j) (k - ℓ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      field_simp [hc_ne, htop_ne, hch1, hch2, hch3, hch4]
      linear_combination (((Y.link τ_full.1).level j).card : ℝ) * hbinom.symm
  rw [hrhs, sum_comm]
  refine (sum_congr rfl fun τ _ ↦ ?_).symm
  have hcount :
      (∑ ρ : Y.Level (k - ℓ), if ρ.1 ⊆ τ.1 then (1 : ℝ) else 0) =
        (Nat.choose (k - j) (k - ℓ) : ℝ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    obtain ⟨hτY, hτcard⟩ := (Y.mem_level_iff (k - j) τ.1).mp τ.2
    have hbij : (univ.filter (fun ρ : Y.Level (k - ℓ) ↦ ρ.1 ⊆ τ.1)).card =
        (powersetCard (k - ℓ) τ.1).card := by
      refine card_bij (fun ρ _ ↦ ρ.1) ?_ ?_ ?_
      · intro ρ hρ
        exact mem_powersetCard.mpr ⟨(mem_filter.mp hρ).2,
          ((Y.mem_level_iff (k - ℓ) ρ.1).mp ρ.2).2⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro ζ hζ
        obtain ⟨hζτ, hζcard⟩ := mem_powersetCard.mp hζ
        exact ⟨⟨ζ, (Y.mem_level_iff (k - ℓ) ζ).mpr ⟨Y.down_closed hτY hζτ, hζcard⟩⟩,
          mem_filter.mpr ⟨mem_univ _, hζτ⟩, rfl⟩
    rw [Nat.cast_inj, hbij, card_powersetCard, hτcard]
  have hch_ne : (Nat.choose (k - j) (k - ℓ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  set Vτ : ℝ := probVar ((Y.link τ.1).faceProb j j)
    (fun η'' ↦ g ⟨τ.1 ∪ η''.1, by
      obtain ⟨hτY, hτcard⟩ := (Y.mem_level_iff (k - j) τ.1).mp τ.2
      obtain ⟨hdisj, hunion, hη''card⟩ :=
        (SimplicialComplex.mem_link_level_iff hτY j η''.1).mp η''.2
      exact (Y.mem_level_iff k _).mpr
        ⟨hunion, by rw [card_union_of_disjoint hdisj, hτcard, hη''card,
          Nat.sub_add_cancel hjk]⟩⟩)
  calc (∑ ρ : Y.Level (k - ℓ),
        if ρ.1 ⊆ τ.1 then
          (Y.faceProb k (k - j) τ / (Nat.choose (k - j) (k - ℓ) : ℝ)) * Vτ
        else 0)
      = (∑ ρ : Y.Level (k - ℓ), if ρ.1 ⊆ τ.1 then (1 : ℝ) else 0) *
          ((Y.faceProb k (k - j) τ / (Nat.choose (k - j) (k - ℓ) : ℝ)) * Vτ) := by
        rw [sum_mul]; exact sum_congr rfl fun ρ _ ↦ by split_ifs <;> ring
    _ = Y.faceProb k (k - j) τ * Vτ := by
        rw [hcount]; field_simp [hch_ne]

/-- Third claim of the Dirichlet energy decomposition lemma:
$$\mathcal{E}_{\mathbf{P}_j^{(\sigma)}}(g, g) =
\mathbb{E}_{\rho \sim \pi_{k - \ell}^\sigma}
\bigl[\mathcal{E}_{\mathbf{P}_j^{(\sigma \cup \rho)}}(g^{(\rho)}, g^{(\rho)})\bigr].$$ -/
theorem dirichlet_energy_decomposition_energy {X : SimplicialComplex α} {m k ℓ j : ℕ}
    (hX : X.IsPureOfDim m) (hj : j ≤ ℓ) (hℓ : ℓ ≤ k) (hk : k ≤ m)
    {σ : Finset α} (hσ : σ ∈ X.level (m - k))
    (g : (X.link σ).Level k → ℝ) :
    dirichletEnergy ((X.link σ).faceProb k k) ((X.link σ).downUpWalk k j) g =
      probExpect ((X.link σ).faceProb k (k - ℓ)) (fun ρ ↦
        dirichletEnergy ((X.link (σ ∪ ρ.1)).faceProb ℓ ℓ)
          ((X.link (σ ∪ ρ.1)).downUpWalk ℓ j) (liftSlice hσ hℓ ρ g)) := by
  have hY : (X.link σ).IsPureOfDim k := by
    have hp := X.isPureOfDim_link hX hσ (Nat.sub_le m k)
    rwa [Nat.sub_sub_self hk] at hp
  rw [dirichletEnergy_eq_expect_link_energy hY hj hℓ g, probExpect_def, probExpect_def]
  refine sum_congr rfl fun ρ _ ↦ ?_
  congr 1
  have hσX := ((X.mem_level_iff (m - k) σ).mp hσ).1
  have hρL := (((X.link σ).mem_level_iff (k - ℓ) ρ.1).mp ρ.2).1
  exact dirichletEnergy_downUpWalk_congr (SimplicialComplex.link_link hσX hρL) ℓ j _ _
    fun x₁ x₂ hx ↦ by
      simp only [liftSlice_apply]
      exact congrArg g (Subtype.ext (congrArg (ρ.1 ∪ ·) hx))

/-- Full bundled Dirichlet energy decomposition on links combining the probability factorization,
variance decomposition, and energy decomposition. -/
theorem dirichlet_energy_decomposition {X : SimplicialComplex α} {m k ℓ j : ℕ}
    (hX : X.IsPureOfDim m) (hj1 : 1 ≤ j) (hj : j ≤ ℓ) (hℓ : ℓ ≤ k) (hk : k ≤ m)
    {σ : Finset α} (hσ : σ ∈ X.level (m - k)) (g : (X.link σ).Level k → ℝ) :
    (∀ (η : (X.link σ).Level k) (ρ : (X.link σ).Level (k - ℓ)) (hρη : ρ.1 ⊆ η.1),
      (X.link σ).faceProb k k η / (Nat.choose k (k - ℓ) : ℝ) =
        (X.link σ).faceProb k (k - ℓ) ρ *
          (X.link (σ ∪ ρ.1)).faceProb ℓ ℓ
            ⟨η.1 \ ρ.1, sdiff_mem_link_union_level hσ hℓ η.2 ρ.2 hρη⟩) ∧
    dirichletEnergy ((X.link σ).faceProb k k) ((X.link σ).downUpWalk k ℓ) g =
      probExpect ((X.link σ).faceProb k (k - ℓ)) (fun ρ ↦
        probVar ((X.link (σ ∪ ρ.1)).faceProb ℓ ℓ) (liftSlice hσ hℓ ρ g)) ∧
    dirichletEnergy ((X.link σ).faceProb k k) ((X.link σ).downUpWalk k j) g =
      probExpect ((X.link σ).faceProb k (k - ℓ)) (fun ρ ↦
        dirichletEnergy ((X.link (σ ∪ ρ.1)).faceProb ℓ ℓ)
          ((X.link (σ ∪ ρ.1)).downUpWalk ℓ j) (liftSlice hσ hℓ ρ g)) := by
  have _ := hj1
  exact ⟨fun η ρ hρη ↦ dirichlet_energy_decomposition_prob hX hℓ hk hσ η ρ hρη,
    dirichlet_energy_decomposition_var hX hℓ hk hσ g,
    dirichlet_energy_decomposition_energy hX hj hℓ hk hσ g⟩

end EnergyDecomposition

/-! ### 2. Local-to-Global Spectral Gap Theorem (Alev–Rao) -/

section AlevRao
variable {α : Type*} [DecidableEq α]

/-- Maximum second eigenvalue $\gamma_j = \max_{\sigma \in \mathcal{X}(j)}
\lambda_2(\mathbf{P}^{(\sigma)})$ over all $j$-faces of $\mathcal{X}$. -/
noncomputable def SimplicialComplex.maxLinkSecondEigenvalue
    (X : SimplicialComplex α) (m j : ℕ) : ℝ :=
  if hne : (univ : Finset (X.Level j)).Nonempty then
    univ.sup' hne (fun σ ↦ (X.linkWalk m σ.1).secondEigenvalue)
  else 0

theorem le_maxLinkSecondEigenvalue {X : SimplicialComplex α} (m j : ℕ) (σ : X.Level j) :
    (X.linkWalk m σ.1).secondEigenvalue ≤ X.maxLinkSecondEigenvalue m j := by
  unfold SimplicialComplex.maxLinkSecondEigenvalue
  have hne : (univ : Finset (X.Level j)).Nonempty := ⟨σ, mem_univ σ⟩
  simp only [hne, ↓reduceDIte]
  exact le_sup' (fun τ : X.Level j ↦ (X.linkWalk m τ.1).secondEigenvalue) (mem_univ σ)

theorem maxLinkSecondEigenvalue_le {X : SimplicialComplex α} (m j : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ σ : X.Level j, (X.linkWalk m σ.1).secondEigenvalue ≤ B) :
    X.maxLinkSecondEigenvalue m j ≤ B := by
  unfold SimplicialComplex.maxLinkSecondEigenvalue
  split_ifs with hne
  · exact sup'_le hne _ fun σ _ ↦ h σ
  · exact hB

theorem maxLinkSecondEigenvalue_le_one {X : SimplicialComplex α} {m j : ℕ}
    (hX : X.IsPureOfDim m) (hj : j + 2 ≤ m) :
    X.maxLinkSecondEigenvalue m j ≤ 1 := by
  unfold SimplicialComplex.maxLinkSecondEigenvalue
  split_ifs with hne
  · refine sup'_le hne _ fun σ _ ↦ ?_
    rw [X.linkWalk_def, ((X.mem_level_iff j σ.1).mp σ.2).2]
    exact SimplicialComplex.secondEigenvalue_oneSkeletonWalk_le_one
      (X.isPureOfDim_link hX σ.2 (by omega)) (by omega)
  · norm_num

theorem weightedNormSq_up_one_eq {Y : SimplicialComplex α} {d : ℕ}
    (hY : Y.IsPureOfDim d) (hd : 2 ≤ d) (φ : Y.Level 1 → ℝ) :
    weightedNormSq (Y.faceProb d d)
        (fun τ ↦ (1 / (d : ℝ)) * ∑ v : Y.Level 1, if v.1 ⊆ τ.1 then φ v else 0) =
      (1 / (d : ℝ)) * weightedNormSq (Y.faceProb d 1) φ +
        (((d - 1 : ℕ) : ℝ) / (d : ℝ)) *
          l2Inner (Y.faceProb d 1) φ (Y.oneSkeletonWalk d *ᵥ φ) := by
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  have hpair : ∀ u v : Y.Level 1,
      (∑ τ : Y.Level d, if u.1 ⊆ τ.1 ∧ v.1 ⊆ τ.1 then Y.faceProb d d τ else 0) =
        (if u = v then (d : ℝ) * Y.faceProb d 1 u else 0) +
          (d : ℝ) * ((d - 1 : ℕ) : ℝ) * Y.faceProb d 1 u * Y.oneSkeletonWalk d u v := by
    intro u v
    by_cases huv : u = v
    · subst huv
      have hnot2 : u.1 ∪ u.1 ∉ Y.level 2 := by
        have huu : u.1 ∪ u.1 = u.1 := by ext; simp
        rw [huu, Y.mem_level_iff]
        rintro ⟨_, hc⟩
        have hc1 := ((Y.mem_level_iff 1 u.1).mp u.2).2
        omega
      rw [Y.oneSkeletonWalk_apply]
      simp only [hnot2, ↓reduceDIte, mul_zero, add_zero, ↓reduceIte]
      have hsimp : (∑ τ : Y.Level d, if u.1 ⊆ τ.1 ∧ u.1 ⊆ τ.1 then Y.faceProb d d τ else 0) =
          ∑ τ : Y.Level d, if u.1 ⊆ τ.1 then Y.faceProb d d τ else 0 :=
        sum_congr rfl fun _ _ ↦ by simp
      rw [hsimp, Y.sum_faceProb_top_superset hY (by omega) u, Nat.choose_one_right]
    · simp only [huv, ↓reduceIte, zero_add]
      have hcard_uv : (u.1 ∪ v.1).card = 2 := by
        have hc_u := ((Y.mem_level_iff 1 u.1).mp u.2).2
        have hc_v := ((Y.mem_level_iff 1 v.1).mp v.2).2
        obtain ⟨a, ha⟩ := card_eq_one.mp hc_u
        obtain ⟨b, hb⟩ := card_eq_one.mp hc_v
        have hab : a ≠ b := fun heq ↦ huv (Subtype.ext (by rw [ha, hb, heq]))
        rw [ha, hb, singleton_union, card_insert_of_notMem (mem_singleton.not.mpr hab),
          card_singleton]
      by_cases hmem2 : u.1 ∪ v.1 ∈ Y.level 2
      · rw [Y.oneSkeletonWalk_apply]
        simp only [hmem2, ↓reduceDIte]
        have hsum2 :
            (∑ τ : Y.Level d, if u.1 ⊆ τ.1 ∧ v.1 ⊆ τ.1 then Y.faceProb d d τ else 0) =
              ∑ τ : Y.Level d, if u.1 ∪ v.1 ⊆ τ.1 then Y.faceProb d d τ else 0 :=
          sum_congr rfl fun τ _ ↦ by simp [union_subset_iff]
        rw [hsum2, Y.sum_faceProb_top_superset hY hd ⟨u.1 ∪ v.1, hmem2⟩]
        have hπu_ne : Y.faceProb d 1 u ≠ 0 := (Y.faceProb_pos hY (by omega) u).ne'
        have hch2_nat : 2 * Nat.choose d 2 = d * (d - 1) := by
          rw [Nat.choose_two_right]
          exact Nat.mul_div_cancel' (Nat.even_mul_pred_self d).two_dvd
        have hch2 : (2 : ℝ) * (Nat.choose d 2 : ℝ) = (d : ℝ) * ((d - 1 : ℕ) : ℝ) := by
          exact_mod_cast hch2_nat
        field_simp [hπu_ne]
        linear_combination Y.faceProb d 2 ⟨u.1 ∪ v.1, hmem2⟩ * hch2
      · rw [Y.oneSkeletonWalk_apply]
        simp only [hmem2, ↓reduceDIte, mul_zero]
        refine sum_eq_zero fun τ _ ↦ ?_
        split_ifs with h1
        · exfalso; apply hmem2
          exact (Y.mem_level_iff 2 _).mpr
            ⟨Y.down_closed ((Y.mem_level_iff d τ.1).mp τ.2).1 (union_subset h1.1 h1.2), hcard_uv⟩
        · rfl
  have hexp :
      weightedNormSq (Y.faceProb d d)
        (fun τ ↦ (1 / (d : ℝ)) * ∑ v : Y.Level 1, if v.1 ⊆ τ.1 then φ v else 0) =
        (1 / (d : ℝ) ^ 2) *
          ∑ u : Y.Level 1, ∑ v : Y.Level 1,
            (φ u * φ v) *
              ∑ τ : Y.Level d, if u.1 ⊆ τ.1 ∧ v.1 ⊆ τ.1 then Y.faceProb d d τ else 0 := by
    rw [weightedNormSq_def, mul_sum]
    have h1 :
        (∑ τ : Y.Level d,
          Y.faceProb d d τ *
            ((1 / (d : ℝ)) * ∑ v : Y.Level 1, if v.1 ⊆ τ.1 then φ v else 0) ^ 2) =
          ∑ τ : Y.Level d, ∑ u : Y.Level 1, ∑ v : Y.Level 1,
            (1 / (d : ℝ) ^ 2) * (φ u * φ v) *
              (if u.1 ⊆ τ.1 ∧ v.1 ⊆ τ.1 then Y.faceProb d d τ else 0) := by
      refine sum_congr rfl fun τ _ ↦ ?_
      rw [mul_pow, ← mul_assoc, mul_comm (Y.faceProb d d τ), sq (∑ v : Y.Level 1, _),
        sum_mul, mul_sum]
      refine sum_congr rfl fun u _ ↦ ?_
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun v _ ↦ ?_
      (by_cases hu : u.1 ⊆ τ.1 <;> by_cases hv : v.1 ⊆ τ.1 <;> simp [hu, hv]); ring
    rw [h1, sum_comm]
    conv_lhs => arg 2; ext u; rw [sum_comm]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun τ _ ↦ by ring
  rw [hexp]
  have hsub_pair :
      (∑ u : Y.Level 1, ∑ v : Y.Level 1,
        (φ u * φ v) * ∑ τ : Y.Level d, if u.1 ⊆ τ.1 ∧ v.1 ⊆ τ.1 then Y.faceProb d d τ else 0) =
        (d : ℝ) * weightedNormSq (Y.faceProb d 1) φ +
          (d : ℝ) * ((d - 1 : ℕ) : ℝ) *
            l2Inner (Y.faceProb d 1) φ (Y.oneSkeletonWalk d *ᵥ φ) := by
    simp only [hpair, mul_add, sum_add_distrib]
    congr 1
    · rw [weightedNormSq_def, mul_sum]
      refine sum_congr rfl fun u _ ↦ ?_
      rw [sum_eq_single u]
      · simp; ring
      · intro v _ hvu; simp [Ne.symm hvu]
      · intro habs; exact absurd (mem_univ u) habs
    · rw [l2Inner_def, mul_sum]
      refine sum_congr rfl fun u _ ↦ ?_
      have hmv : (Y.oneSkeletonWalk d *ᵥ φ) u =
          ∑ v : Y.Level 1, Y.oneSkeletonWalk d u v * φ v := rfl
      rw [hmv, mul_sum, mul_sum, mul_sum]
      exact sum_congr rfl fun v _ ↦ by ring
  rw [hsub_pair]
  field_simp [hd_ne]

/-- One-step local spectral comparison on any pure $d$-dimensional complex ($d \ge 2$):
$$\frac{d - 1}{d} \bigl(1 - \lambda_2(\mathbf{P}_Y)\bigr) \mathrm{Var}_{\pi_d}(h) \le
\mathcal{E}_{\mathbf{P}_{d-1}}(h, h).$$ -/
theorem dirichletEnergy_downUpWalk_pred_ge {Y : SimplicialComplex α} {d : ℕ}
    (hY : Y.IsPureOfDim d) (hd : 2 ≤ d) (h : Y.Level d → ℝ) :
    (((d - 1 : ℕ) : ℝ) / (d : ℝ)) *
        (1 - (Y.oneSkeletonWalk d).secondEigenvalue) *
        probVar (Y.faceProb d d) h ≤
      dirichletEnergy (Y.faceProb d d) (Y.downUpWalk d (d - 1)) h := by
  have _ : Nontrivial (Y.Level 1) := SimplicialComplex.nontrivial_level_one_of_isPureOfDim hY hd
  have hπd := Y.isProbDist_faceProb hY le_rfl
  have hπ1 := Y.isProbDist_faceProb hY (by omega : 1 ≤ d)
  have hπ1_pos := Y.faceProb_pos hY (by omega : 1 ≤ d)
  have hQ1 := SimplicialComplex.isStochasticMatrix_oneSkeletonWalk hY hd
  have hrev1 := SimplicialComplex.isReversibleMeasure_oneSkeletonWalk hY hd
  set μ : ℝ := 1 - (((d - 1 : ℕ) : ℝ) / (d : ℝ)) * (1 - (Y.oneSkeletonWalk d).secondEigenvalue)
  have hμ_nn : 0 ≤ μ := by
    obtain ⟨ψ, hψ_ne, _, hψ_eig⟩ :=
      exists_meanZero_eigenvector_eq_secondEigenvalue hQ1 hrev1 hπ1 hπ1_pos
    have hψ_pos : 0 < weightedNormSq (Y.faceProb d 1) ψ :=
      weightedNormSq_pos_of_ne_zero hπ1_pos hψ_ne
    have hnn := weightedNormSq_nonneg hπd.nonneg
      (fun τ ↦ (1 / (d : ℝ)) * ∑ v : Y.Level 1, if v.1 ⊆ τ.1 then ψ v else 0)
    rw [weightedNormSq_up_one_eq hY hd ψ, hψ_eig, l2Inner_comm, l2Inner_smul_left,
      ← weightedNormSq_eq_l2Inner] at hnn
    have hmu_eq :
        (1 / (d : ℝ)) * weightedNormSq (Y.faceProb d 1) ψ +
          (((d - 1 : ℕ) : ℝ) / (d : ℝ)) *
            ((Y.oneSkeletonWalk d).secondEigenvalue * weightedNormSq (Y.faceProb d 1) ψ) =
          μ * weightedNormSq (Y.faceProb d 1) ψ := by
      dsimp only [μ]
      have hd_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      have hd_ne : (d : ℝ) ≠ 0 := by positivity
      rw [hd_cast]; field_simp [hd_ne]; ring
    rw [hmu_eq] at hnn
    exact nonneg_of_mul_nonneg_left hnn hψ_pos
  set f : Y.Level d → ℝ := fun τ ↦ h τ - probExpect (Y.faceProb d d) h
  have hf_mean : probExpect (Y.faceProb d d) f = 0 := by
    change probExpect (Y.faceProb d d) (h - fun _ ↦ probExpect (Y.faceProb d d) h) = 0
    rw [probExpect_sub, probExpect_const hπd, sub_self]
  have hvar_eq : probVar (Y.faceProb d d) h = weightedNormSq (Y.faceProb d d) f := by
    rw [← probVar_sub_const hπd h (probExpect (Y.faceProb d d) h)]
    exact probVar_eq_weightedNormSq_of_mean_zero hπd hf_mean
  have henergy_eq :
      dirichletEnergy (Y.faceProb d d) (Y.downUpWalk d (d - 1)) h =
        weightedNormSq (Y.faceProb d d) f -
          l2Inner (Y.faceProb d d) f (Y.downUpWalk d (d - 1) *ᵥ f) := by
    rw [← dirichletEnergy_sub_const _ _ h (probExpect (Y.faceProb d d) h)]
    exact dirichletEnergy_eq_weightedNormSq_sub
      (Y.isStochasticMatrix_downUpWalk hY (by omega))
      ((Y.isReversibleMeasure_downUpWalk d (d - 1)).isStationaryMeasure
        (Y.isStochasticMatrix_downUpWalk hY (by omega))) f
  have hd1 : d - (d - 1) = 1 := by omega
  have hmem_d1 : ∀ v : Y.Level 1, v.1 ∈ Y.level (d - (d - 1)) := fun v ↦ by
    let s := v.1; have hs : s ∈ Y.level 1 := v.2; rwa [← hd1] at hs
  have hmem_1 : ∀ w : Y.Level (d - (d - 1)), w.1 ∈ Y.level 1 := fun w ↦ by
    let s := w.1; have hs : s ∈ Y.level (d - (d - 1)) := w.2; rwa [hd1] at hs
  let φ : Y.Level 1 → ℝ := fun v ↦ Y.iteratedDown d (d - 1) f ⟨v.1, hmem_d1 v⟩
  have hφ_norm :
      l2Inner (Y.faceProb d d) f (Y.downUpWalk d (d - 1) *ᵥ f) =
        weightedNormSq (Y.faceProb d 1) φ := by
    rw [Y.l2Inner_downUpWalk_eq_weightedNormSq_iteratedDown hY (by omega) f,
      weightedNormSq_def, weightedNormSq_def]
    refine (sum_bij (fun (v : Y.Level 1) _ ↦ (⟨v.1, hmem_d1 v⟩ : Y.Level (d - (d - 1))))
      (fun _ _ ↦ mem_univ _)
      (fun _ _ _ _ h1 ↦ Subtype.ext (Subtype.mk.inj h1))
      (fun w _ ↦ ⟨⟨w.1, hmem_1 w⟩, mem_univ _, Subtype.ext rfl⟩)
      (fun v _ ↦ ?_)).symm
    have hp : Y.faceProb d 1 v = Y.faceProb d (d - (d - 1)) ⟨v.1, hmem_d1 v⟩ := by
      rw [Y.faceProb_eq_card_link_div hY (by omega) v,
        Y.faceProb_eq_card_link_div hY (by omega) ⟨v.1, hmem_d1 v⟩]
      change (((Y.link v.1).level (d - 1)).card : ℝ) /
          ((Nat.choose d 1 : ℝ) * ((Y.level d).card : ℝ)) =
        (((Y.link v.1).level (d - (d - (d - 1)))).card : ℝ) /
          ((Nat.choose d (d - (d - 1)) : ℝ) * ((Y.level d).card : ℝ))
      rw [hd1]
    rw [hp]
  have hφ_mean : probExpect (Y.faceProb d 1) φ = 0 := by
    rw [probExpect_def]
    have hterm : ∀ v : Y.Level 1,
        Y.faceProb d 1 v * φ v =
          (1 / (d : ℝ)) * ∑ τ : Y.Level d, if v.1 ⊆ τ.1 then Y.faceProb d d τ * f τ else 0 := by
      intro v; dsimp only [φ]
      rw [Y.iteratedDown_apply hY (by omega) f,
        Y.faceProb_eq_card_link_div hY (by omega : 1 ≤ d) v]
      have hc_pos : 0 < ((Y.link v.1).level (d - 1)).card :=
        card_pos.mpr (SimplicialComplex.level_nonempty_of_isPureOfDim
          (Y.isPureOfDim_link hY v.2 (by omega)) le_rfl)
      have htop_pos : 0 < (Y.level d).card :=
        card_pos.mpr (SimplicialComplex.level_nonempty_of_isPureOfDim hY le_rfl)
      have hc_ne : (((Y.link v.1).level (d - 1)).card : ℝ) ≠ 0 := by positivity
      have htop_ne : ((Y.level d).card : ℝ) ≠ 0 := by positivity
      have hd_ne : (d : ℝ) ≠ 0 := by positivity
      rw [Nat.choose_one_right]
      have hsum_top :
          (∑ τ : Y.Level d, if v.1 ⊆ τ.1 then Y.faceProb d d τ * f τ else 0) =
            (1 / ((Y.level d).card : ℝ)) * ∑ τ : Y.Level d, if v.1 ⊆ τ.1 then f τ else 0 := by
        rw [mul_sum]
        refine sum_congr rfl fun τ _ ↦ ?_
        rw [Y.faceProb_top d τ]; split_ifs <;> ring
      rw [hsum_top]; field_simp [hc_ne, htop_ne, hd_ne]
    simp only [hterm, ← mul_sum]
    rw [sum_comm]
    have hinner :
        (∑ τ : Y.Level d, ∑ v : Y.Level 1, if v.1 ⊆ τ.1 then Y.faceProb d d τ * f τ else 0) =
          (d : ℝ) * probExpect (Y.faceProb d d) f := by
      rw [probExpect_def, mul_sum]
      refine sum_congr rfl fun τ _ ↦ ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      obtain ⟨hτY, hτcard⟩ := (Y.mem_level_iff d τ.1).mp τ.2
      have hcard_v : (univ.filter (fun v : Y.Level 1 ↦ v.1 ⊆ τ.1)).card = d := by
        have hbij : (univ.filter (fun v : Y.Level 1 ↦ v.1 ⊆ τ.1)).card =
            (powersetCard 1 τ.1).card := by
          refine card_bij (fun v _ ↦ v.1) ?_ ?_ ?_
          · intro v hv
            exact mem_powersetCard.mpr ⟨(mem_filter.mp hv).2,
              ((Y.mem_level_iff 1 v.1).mp v.2).2⟩
          · intro _ _ _ _ h1; exact Subtype.ext h1
          · intro s hs
            obtain ⟨hsτ, hscard⟩ := mem_powersetCard.mp hs
            exact ⟨⟨s, (Y.mem_level_iff 1 s).mpr ⟨Y.down_closed hτY hsτ, hscard⟩⟩,
              mem_filter.mpr ⟨mem_univ _, hsτ⟩, rfl⟩
        rw [hbij, card_powersetCard, hτcard, Nat.choose_one_right]
      rw [hcard_v]
    rw [hinner, hf_mean, mul_zero, mul_zero]
  set Uφ : Y.Level d → ℝ := fun τ ↦ (1 / (d : ℝ)) * ∑ v : Y.Level 1, if v.1 ⊆ τ.1 then φ v else 0
  have hP_eq_Uφ : Y.downUpWalk d (d - 1) *ᵥ f = Uφ := by
    funext τ
    rw [Y.downUpWalk_mulVec_eq_iteratedUp_iteratedDown hY (by omega) f τ, Y.iteratedUp_apply]
    have hch : Nat.choose (d - (d - 1) + (d - 1)) (d - (d - 1)) = d := by
      rw [Nat.sub_add_cancel (by omega : d - 1 ≤ d), hd1, Nat.choose_one_right]
    rw [hch]; congr 1
    refine (sum_bij (fun (v : Y.Level 1) _ ↦ (⟨v.1, hmem_d1 v⟩ : Y.Level (d - (d - 1))))
      (fun _ _ ↦ mem_univ _)
      (fun _ _ _ _ h1 ↦ Subtype.ext (Subtype.mk.inj h1))
      (fun w _ ↦ ⟨⟨w.1, hmem_1 w⟩, mem_univ _, Subtype.ext rfl⟩)
      (fun _ _ ↦ rfl)).symm
  have hUφ_bound : weightedNormSq (Y.faceProb d d) Uφ ≤ μ * weightedNormSq (Y.faceProb d 1) φ := by
    rw [weightedNormSq_up_one_eq hY hd φ]
    have hray := l2Inner_mulVec_le_secondEigenvalue hQ1 hrev1 hπ1 hπ1_pos hφ_mean
    have hd_pos : (0 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) / (d : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hray hd_pos
    have hmu_id :
        (1 / (d : ℝ)) * weightedNormSq (Y.faceProb d 1) φ +
          (((d - 1 : ℕ) : ℝ) / (d : ℝ)) *
            ((Y.oneSkeletonWalk d).secondEigenvalue * weightedNormSq (Y.faceProb d 1) φ) =
          μ * weightedNormSq (Y.faceProb d 1) φ := by
      dsimp only [μ]
      have hd_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      have hd_ne : (d : ℝ) ≠ 0 := by positivity
      rw [hd_cast]; field_simp [hd_ne]; ring
    linarith
  have hinner_le :
      weightedNormSq (Y.faceProb d 1) φ ≤ μ * weightedNormSq (Y.faceProb d d) f := by
    rcases eq_or_lt_of_le (weightedNormSq_nonneg hπ1.nonneg φ) with h0 | hpos
    · rw [← h0]; exact mul_nonneg hμ_nn (weightedNormSq_nonneg hπd.nonneg f)
    · have hcs := abs_l2Inner_le_sqrt_weightedNormSq hπd.nonneg f Uφ
      have hinner_Uφ : l2Inner (Y.faceProb d d) f Uφ = weightedNormSq (Y.faceProb d 1) φ := by
        rw [← hP_eq_Uφ, hφ_norm]
      rw [hinner_Uφ, abs_of_nonneg hpos.le] at hcs
      have hsq := mul_self_le_mul_self hpos.le hcs
      rw [mul_mul_mul_comm, Real.mul_self_sqrt (weightedNormSq_nonneg hπd.nonneg f),
        Real.mul_self_sqrt (weightedNormSq_nonneg hπd.nonneg Uφ)] at hsq
      have hsq2 : weightedNormSq (Y.faceProb d 1) φ * weightedNormSq (Y.faceProb d 1) φ ≤
          (μ * weightedNormSq (Y.faceProb d d) f) * weightedNormSq (Y.faceProb d 1) φ := by
        calc weightedNormSq (Y.faceProb d 1) φ * weightedNormSq (Y.faceProb d 1) φ
            ≤ weightedNormSq (Y.faceProb d d) f * weightedNormSq (Y.faceProb d d) Uφ := hsq
          _ ≤ weightedNormSq (Y.faceProb d d) f * (μ * weightedNormSq (Y.faceProb d 1) φ) :=
              mul_le_mul_of_nonneg_left hUφ_bound (weightedNormSq_nonneg hπd.nonneg f)
          _ = (μ * weightedNormSq (Y.faceProb d d) f) * weightedNormSq (Y.faceProb d 1) φ := by ring
      exact le_of_mul_le_mul_right hsq2 hpos
  rw [hvar_eq, henergy_eq, hφ_norm]
  dsimp only [μ] at hinner_le
  linarith

/-- Alev–Rao local-to-global spectral gap theorem:
for any pure $m$-dimensional simplicial complex $\mathcal{X}$ with at least two facets and any
integer $1 \le k \le m$,
$$1 - \lambda_2(\mathbf{P}_k) \ge \frac{k}{m} \prod_{j=0}^{m-k-1} (1 - \gamma_j),$$
where $\gamma_j = \max_{\sigma \in \mathcal{X}(j)} \lambda_2(\mathbf{P}^{(\sigma)})$. -/
theorem alev_rao_local_to_global {X : SimplicialComplex α} {m k : ℕ}
    [Nontrivial (X.Level m)] (hX : X.IsPureOfDim m) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    ((k : ℝ) / (m : ℝ)) *
        (∏ j ∈ range (m - k), (1 - X.maxLinkSecondEigenvalue m j)) ≤
      1 - (X.downUpWalk m k).secondEigenvalue := by
  have hm_pos : 1 ≤ m := hk1.trans hkm
  have hpoincare : ∀ (r : ℕ), r ≤ m - 1 → ∀ f : X.Level m → ℝ,
      (((m - r : ℕ) : ℝ) / (m : ℝ)) *
          (∏ j ∈ range r, (1 - X.maxLinkSecondEigenvalue m j)) *
          probVar (X.faceProb m m) f ≤
        dirichletEnergy (X.faceProb m m) (X.downUpWalk m (m - r)) f := by
    intro r
    induction r with
    | zero =>
      intro _ f
      simp only [Nat.sub_zero, range_zero, prod_empty, mul_one]
      have hm_ne : (m : ℝ) ≠ 0 := by positivity
      rw [div_self hm_ne, one_mul, X.dirichletEnergy_downUpWalk_self hX f]
    | succ r ih =>
      intro hr f
      set q := m - (r + 1)
      have hq1 : 1 ≤ q := by omega
      have hq_succ : q + 1 = m - r := by omega
      have hmq : m - (q + 1) = r := by omega
      have hempty_lvl : (∅ : Finset α) ∈ X.level (m - m) := by simp
      let f₀ : (X.link ∅).Level m → ℝ :=
        fun η ↦ f ⟨η.1, by
          let s := η.1; have hs : s ∈ (X.link ∅).level m := η.2
          rwa [SimplicialComplex.link_empty X] at hs⟩
      have henergy_q :
          dirichletEnergy (X.faceProb m m) (X.downUpWalk m q) f =
            dirichletEnergy ((X.link ∅).faceProb m m) ((X.link ∅).downUpWalk m q) f₀ :=
        dirichletEnergy_downUpWalk_congr (SimplicialComplex.link_empty X).symm m q f f₀
          fun x₁ x₂ hx ↦ by dsimp only [f₀]; congr 1; exact Subtype.ext hx
      have henergy_q1 :
          dirichletEnergy (X.faceProb m m) (X.downUpWalk m (q + 1)) f =
            dirichletEnergy ((X.link ∅).faceProb m m) ((X.link ∅).downUpWalk m (q + 1)) f₀ :=
        dirichletEnergy_downUpWalk_congr (SimplicialComplex.link_empty X).symm m (q + 1) f f₀
          fun x₁ x₂ hx ↦ by dsimp only [f₀]; congr 1; exact Subtype.ext hx
      have hdec_e := dirichlet_energy_decomposition_energy hX
        (Nat.le_succ q) (by omega : q + 1 ≤ m) le_rfl hempty_lvl f₀
      have hdec_v := dirichlet_energy_decomposition_var hX
        (by omega : q + 1 ≤ m) le_rfl hempty_lvl f₀
      have hpt : ∀ ρ : (X.link ∅).Level (m - (q + 1)),
          ((q : ℝ) / ((q + 1 : ℕ) : ℝ)) * (1 - X.maxLinkSecondEigenvalue m r) *
              probVar ((X.link (∅ ∪ ρ.1)).faceProb (q + 1) (q + 1))
                (liftSlice hempty_lvl (by omega : q + 1 ≤ m) ρ f₀) ≤
            dirichletEnergy ((X.link (∅ ∪ ρ.1)).faceProb (q + 1) (q + 1))
              ((X.link (∅ ∪ ρ.1)).downUpWalk (q + 1) q)
              (liftSlice hempty_lvl (by omega : q + 1 ≤ m) ρ f₀) := by
        intro ρ
        have hρX : ρ.1 ∈ X.level r := by
          let s := ρ.1; have hs : s ∈ (X.link ∅).level (m - (q + 1)) := ρ.2
          rwa [SimplicialComplex.link_empty, hmq] at hs
        have hY_pure : (X.link (∅ ∪ ρ.1)).IsPureOfDim (q + 1) := by
          rw [empty_union]
          have hp := X.isPureOfDim_link hX hρX (by omega)
          have hsub : m - r = q + 1 := by omega
          rwa [hsub] at hp
        have hlocal := dirichletEnergy_downUpWalk_pred_ge hY_pure (by omega : 2 ≤ q + 1)
          (liftSlice hempty_lvl (by omega : q + 1 ≤ m) ρ f₀)
        simp only [Nat.add_sub_cancel] at hlocal
        have heig_le :
            ((X.link (∅ ∪ ρ.1)).oneSkeletonWalk (q + 1)).secondEigenvalue ≤
              X.maxLinkSecondEigenvalue m r := by
          have heq_walk :
              ((X.link (∅ ∪ ρ.1)).oneSkeletonWalk (q + 1)).secondEigenvalue =
                (X.linkWalk m ρ.1).secondEigenvalue := by
            rw [X.linkWalk_def]
            have hcard : m - ρ.1.card = q + 1 := by
              rw [((X.mem_level_iff r ρ.1).mp hρX).2]; omega
            rw [hcard]
            have hlink_eq : X.link (∅ ∪ ρ.1) = X.link ρ.1 := by rw [empty_union]
            revert hlink_eq
            generalize X.link (∅ ∪ ρ.1) = L₁
            intro hlink_eq; subst hlink_eq; rfl
          rw [heq_walk]
          exact le_maxLinkSecondEigenvalue m r ⟨ρ.1, hρX⟩
        have hvar_nn : 0 ≤ probVar ((X.link (∅ ∪ ρ.1)).faceProb (q + 1) (q + 1))
            (liftSlice hempty_lvl (by omega : q + 1 ≤ m) ρ f₀) :=
          probVar_nonneg ((X.link (∅ ∪ ρ.1)).isProbDist_faceProb hY_pure le_rfl).nonneg _
        refine (mul_le_mul_of_nonneg_right ?_ hvar_nn).trans hlocal
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hexp_le :
          ((q : ℝ) / ((q + 1 : ℕ) : ℝ)) * (1 - X.maxLinkSecondEigenvalue m r) *
              dirichletEnergy (X.faceProb m m) (X.downUpWalk m (q + 1)) f ≤
            dirichletEnergy (X.faceProb m m) (X.downUpWalk m q) f := by
        rw [henergy_q, henergy_q1, hdec_e, hdec_v, ← probExpect_smul]
        refine probExpect_mono ?_ hpt
        have h0_pure : (X.link ∅).IsPureOfDim m := by rwa [SimplicialComplex.link_empty]
        exact ((X.link ∅).isProbDist_faceProb h0_pure (by omega)).nonneg
      have h1_gamma_nn : 0 ≤ 1 - X.maxLinkSecondEigenvalue m r := by
        linarith [maxLinkSecondEigenvalue_le_one hX (by omega : r + 2 ≤ m)]
      have hih := ih (by omega : r ≤ m - 1) f
      rw [← hq_succ] at hih
      have hstep_comb := mul_le_mul_of_nonneg_left hih
        (mul_nonneg (by positivity : (0 : ℝ) ≤ (q : ℝ) / ((q + 1 : ℕ) : ℝ)) h1_gamma_nn)
      have hprod_id :
          ((q : ℝ) / ((q + 1 : ℕ) : ℝ)) * (1 - X.maxLinkSecondEigenvalue m r) *
            ((((q + 1 : ℕ) : ℝ) / (m : ℝ)) *
              (∏ j ∈ range r, (1 - X.maxLinkSecondEigenvalue m j)) *
              probVar (X.faceProb m m) f) =
            ((q : ℝ) / (m : ℝ)) *
              (∏ j ∈ range (r + 1), (1 - X.maxLinkSecondEigenvalue m j)) *
              probVar (X.faceProb m m) f := by
        rw [prod_range_succ]
        have hq1_ne : ((q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hm_ne : (m : ℝ) ≠ 0 := by positivity
        field_simp [hq1_ne, hm_ne]
      rw [hprod_id] at hstep_comb
      exact hstep_comb.trans hexp_le
  have hr_le : m - k ≤ m - 1 := by omega
  have hmk : m - (m - k) = k := Nat.sub_sub_self hkm
  refine le_one_sub_secondEigenvalue_of_poincare
    (X.isStochasticMatrix_downUpWalk hX hkm)
    (X.isReversibleMeasure_downUpWalk m k)
    (X.isProbDist_faceProb hX le_rfl)
    (X.faceProb_pos hX le_rfl)
    fun f ↦ ?_
  have h := hpoincare (m - k) hr_le f
  rwa [hmk] at h

end AlevRao

end Papers.arxiv_2610_09506
