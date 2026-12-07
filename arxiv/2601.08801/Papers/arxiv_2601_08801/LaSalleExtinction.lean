module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pranav Agarwal, Gheorghe Craciun, Abhishek
   Deshpande, Jiaxin Jin, "Extinction in Reaction Network Models", arXiv:2601.08801,
   https://arxiv.org/abs/2601.08801. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_08801.MassActionDynamics
public import Papers.arxiv_2601_08801.ReactionNetworks

import Mathlib.Analysis.Calculus.MeanValue

/-!
# LaSalle's Invariance Principle, Uniqueness of Limit Equilibria, and Example 3.8

Formalization of Section 3.1 (Remark 3.3(a), Theorem 3.4,
Theorem 3.5, Proposition 3.7, and Example 3.8) of Agarwal, Craciun, Deshpande, and Jin
(`arXiv:2601.08801`, 2026), delegating the general dynamical-systems principle to
`PaperLib.Analysis.ODE.LaSalleInvariance`.

## Source correspondence

- `final.tex` (`arXiv:2601.08801`):
  - Remark 3.3(a) (line 454): `ReactionNetwork.not_nonconst_periodic_of_strictLyapunov`.
  - Theorem 3.4: `largestInvariantSubset`,
    `lasalle_invariance_principle` (specialized from `ODE.lasalle_invariance_principle`).
  - Theorem 3.5:
    `ReactionNetwork.tendsto_equilibrium_of_strictLyapunov`.
  - Proposition 3.7 (lines 541–569):
    `ReactionNetwork.weak_extinction_of_forall_compatibilityClass_lyapunov` and
    `ReactionNetwork.weak_extinction_of_forall_compatibilityClass_lyapunov_of_invariant`.
  - Example 3.8: `example36Rate`, `example36Lyapunov`,
    `lieDeriv_example3_6Lyapunov`, `example3_6_erratum_counterexample`,
    `example3_6_strictLyapunov`, `example3_6_equilibria_iff`,
    `example3_6_existsUnique_globalForward`, `example3_6_tendsto_alpha_zero_zero`,
    `example3_6_proposition3_7_witness`.

## Formalization notes

1. **Example 3.8 (`final.tex` line 597, Eq. (6))**:
   For `V(x) = -x₁ + (1/2)(x₂ + x₃)`, direct computation gives
   `V̇(x) = -(3/2)(k₁ x₁ x₂ + k₂ x₂ x₃ + k₃ x₁ x₃)`, whereas Eq. (6) prints
   `-(1/2) k₃ x₁ x₃` for the third term (`example3_6_erratum_counterexample`). The strict
   Lyapunov property (`example3_6_strictLyapunov`) and convergence `x(t) → (α, 0, 0)`
   (`example3_6_tendsto_alpha_zero_zero`) hold as stated.
-/

public section

namespace Papers.arxiv_2601_08801

open Filter Finset Set Topology
open scoped Matrix

/-! ### 1. LaSalle's Invariance Principle (Remark 3.3(a) & Theorem 3.4) -/

section LaSalle

/-- The largest invariant subset `φ` contained in `Φ`. -/
abbrev largestInvariantSubset := @ODE.largestInvariantSubset

theorem largestInvariantSubset_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (Φ : Set E) : largestInvariantSubset f Φ ⊆ Φ :=
  ODE.largestInvariantSubset_subset f Φ

theorem isInvariant_largestInvariantSubset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (Φ : Set E) : IsInvariant f (largestInvariantSubset f Φ) :=
  ODE.isInvariant_largestInvariantSubset f Φ

theorem subset_largestInvariantSubset_of_isInvariant {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → E} {Φ S : Set E} (hS_sub : S ⊆ Φ) (hS_inv : IsInvariant f S) :
    S ⊆ largestInvariantSubset f Φ :=
  ODE.subset_largestInvariantSubset_of_isInvariant hS_sub hS_inv

/-- **LaSalle's Invariance Principle**: Let `Θ ⊂ ℝ_{≥0}^σ` be a compact forward-invariant set for
`ẋ = f(x)` (`f` continuous on `Θ`), and let `V : ℝ^σ → ℝ` be `C¹` with `V̇(z) ≤ 0` for all
`z ∈ Θ`. Let `Φ = {z ∈ Θ | V̇(z) = 0}` and `φ = largestInvariantSubset f Φ`. Then for every
global forward trajectory `x(t)` starting at `x₀ ∈ Θ`, `ω(x₀) ⊆ φ`. -/
theorem lasalle_invariance_principle
    {σ : Type*} [Fintype σ] {f : (σ → ℝ) → (σ → ℝ)} {Θ : Set (σ → ℝ)}
    (hΘ_sub : Θ ⊆ nonnegOrthant) (hΘ_comp : IsCompact Θ)
    (hΘ_inv : IsForwardInvariant f Θ) (hf_cont : ContinuousOn f Θ)
    {V : (σ → ℝ) → ℝ} (hV_cd : ContDiff ℝ 1 V) (hV_nonpos : ∀ z ∈ Θ, lieDeriv f V z ≤ 0)
    {x₀ : σ → ℝ} (hx₀ : x₀ ∈ Θ) {x : ℝ → σ → ℝ}
    (hx : IsGlobalForwardTrajectory f x₀ x) :
    omegaLimitSet x ⊆ largestInvariantSubset f {z ∈ Θ | lieDeriv f V z = 0} := by
  have hx_nn : ∀ t ≥ 0, ∀ i, 0 ≤ x t i := fun t ht ↦
    hΘ_sub ((isForwardInvariant_iff_forall_trajectory.mp hΘ_inv) x hx.2 (hx.1.symm ▸ hx₀) t ht)
  rw [omegaLimitSet_eq_ODE_omegaLimitSet_of_nonneg hx_nn]
  exact ODE.lasalle_invariance_principle hΘ_comp hΘ_inv hf_cont
    ⟨Set.univ, isOpen_univ, subset_univ Θ, hV_cd.contDiffOn⟩ hV_nonpos hx₀ hx

/-- A system admitting a strict Lyapunov function on `D` has no non-constant periodic
two-sided trajectory remaining in `D` (Remark 3.3(a)). -/
theorem ReactionNetwork.not_nonconst_periodic_of_strictLyapunov
    {σ : Type*} [Fintype σ] (G : ReactionNetwork σ) {k : G.E → ℝ} {D : Set (σ → ℝ)}
    {V : (σ → ℝ) → ℝ} (hV : IsStrictLyapunovFunctionOn (G.massActionDrift k) D V)
    {x : ℝ → σ → ℝ} (hx : IsTwoSidedTrajectory (G.massActionDrift k) x)
    (hxD : ∀ t : ℝ, x t ∈ D) {T : ℝ} (hT : 0 < T) (hper : Function.Periodic x T) :
    ∀ t : ℝ, x t = x 0 :=
  ODE.not_nonconst_periodic_of_strictLyapunov hV hx hxD hT hper

end LaSalle

/-! ### 2. Convergence to Unique Equilibria & Weak Extinction (Theorem 3.5 & Proposition 3.7) -/

section LaSalleApplications

variable {σ : Type*} [Fintype σ] (G : ReactionNetwork σ)

/-- Let `(G, k)` be a mass-action system and let `D ⊂ ℝ_{≥0}^σ` be a compact forward-invariant
set on which `(G, k)` admits a strict Lyapunov function `V`. If `cl(𝒮_{x̂})` contains only
finitely many nonnegative equilibria of `(G, k)`, then every trajectory `x(t)` starting at
`x₀ ∈ 𝒮_{x̂} ∩ D` converges to a nonnegative equilibrium `x* ∈ cl(𝒮_{x̂})`. -/
theorem ReactionNetwork.tendsto_equilibrium_of_strictLyapunov
    {k : G.E → ℝ} {D : Set (σ → ℝ)} (hD_sub : D ⊆ nonnegOrthant) (hD_comp : IsCompact D)
    (hD_inv : IsForwardInvariant (G.massActionDrift k) D)
    (hf_cont : ContinuousOn (G.massActionDrift k) D)
    {V : (σ → ℝ) → ℝ}
    (hV_strict : IsStrictLyapunovFunctionOn (G.massActionDrift k) D V)
    {xhat : σ → ℝ}
    (hfin : Set.Finite {z ∈ closure (G.stoichiometricCompatibilityClass xhat) |
      G.massActionDrift k z = 0})
    {x₀ : σ → ℝ} (hx₀_class : x₀ ∈ G.stoichiometricCompatibilityClass xhat)
    (hx₀_D : x₀ ∈ D)
    {x : ℝ → σ → ℝ} (hx : IsGlobalForwardTrajectory (G.massActionDrift k) x₀ x) :
    ∃ x_star : σ → ℝ,
      x_star ∈ closure (G.stoichiometricCompatibilityClass xhat) ∧
      x_star ∈ nonnegOrthant ∧
      G.massActionDrift k x_star = 0 ∧
      Tendsto x atTop (𝓝 x_star) := by
  have hxD : ∀ t ≥ 0, x t ∈ D :=
    (isForwardInvariant_iff_forall_trajectory.mp hD_inv) x hx.2 (hx.1.symm ▸ hx₀_D)
  have hx_nonneg : ∀ t ≥ 0, ∀ i, 0 ≤ x t i := fun t ht ↦ hD_sub (hxD t ht)
  have hbdd_traj : Bornology.IsBounded (x '' Ici 0) :=
    hD_comp.isBounded.subset (by rintro _ ⟨t, ht, rfl⟩; exact hxD t ht)
  have hx_cl : ∀ t ≥ 0, x t ∈ closure (G.stoichiometricCompatibilityClass xhat) := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact hx.1.symm ▸ subset_closure hx₀_class
    · have hdiff : x t - x 0 ∈ G.stoichiometricSubspace :=
        G.sub_mem_stoichiometricSubspace_of_Icc ht_pos
          (hx.2.continuousOn.mono Icc_subset_Ici_self)
          (fun s hs ↦ hx.hasDerivAt hs.1)
      have hsub_t : x t - xhat ∈ G.stoichiometricSubspace := by
        rw [show x t - xhat = (x t - x 0) + (x 0 - xhat) by abel]
        exact Submodule.add_mem _ hdiff (hx.1.symm ▸ hx₀_class.1)
      exact G.mem_closure_stoichiometricCompatibilityClass_of_nonneg hx₀_class hsub_t
        (hx_nonneg t ht)
  have homega_sub_cl : omegaLimitSet x ⊆ closure (G.stoichiometricCompatibilityClass xhat) := by
    intro z hz
    have hcl : z ∈ closure (x '' Ici 0) :=
      mem_iInter.mp (ODE.omegaLimitSet_eq_iInter_closure x ▸ (mem_omegaLimitSet_iff.mp hz).2) 0
    exact closure_minimal (by rintro _ ⟨t, ht, rfl⟩; exact hx_cl t ht) isClosed_closure hcl
  have homega_lasalle : omegaLimitSet x ⊆
      largestInvariantSubset (G.massActionDrift k)
        {z ∈ D | lieDeriv (G.massActionDrift k) V z = 0} := by
    rw [omegaLimitSet_eq_ODE_omegaLimitSet_of_nonneg hx_nonneg]
    exact ODE.lasalle_invariance_principle hD_comp hD_inv hf_cont
      hV_strict.1.1 hV_strict.1.2.2 hx₀_D hx
  have homega_eq_set : omegaLimitSet x ⊆
      {z ∈ closure (G.stoichiometricCompatibilityClass xhat) | G.massActionDrift k z = 0} := by
    intro z hz
    have hz_phi := largestInvariantSubset_subset _ _ (homega_lasalle hz)
    exact ⟨homega_sub_cl hz, (hV_strict.2 z hz_phi.1).mp hz_phi.2⟩
  have homega_ne : (omegaLimitSet x).Nonempty :=
    omegaLimitSet_nonempty_of_isBounded hx_nonneg hbdd_traj
  have homega_conn : IsConnected (omegaLimitSet x) :=
    omegaLimitSet_isConnected_of_isBounded hx_nonneg hx.2.continuousOn hbdd_traj
  have homega_fin : (omegaLimitSet x).Finite := hfin.subset homega_eq_set
  obtain ⟨x_star, hx_star_mem⟩ := homega_ne
  have homega_singleton : omegaLimitSet x = {x_star} := by
    refine Set.Subset.antisymm (fun z hz ↦ ?_) (Set.singleton_subset_iff.mpr hx_star_mem)
    by_contra hz_ne
    obtain ⟨_, hw_mem, hw_u, hw_v⟩ := homega_conn.isPreconnected
      ((omegaLimitSet x \ {x_star})ᶜ) (({x_star} : Set (σ → ℝ))ᶜ)
      (homega_fin.subset Set.sdiff_subset).isClosed.isOpen_compl isClosed_singleton.isOpen_compl
      (fun y _ ↦ if hyx : y = x_star then Or.inl fun h ↦ h.2 hyx else Or.inr hyx)
      ⟨x_star, hx_star_mem, fun h ↦ h.2 rfl⟩ ⟨z, hz, hz_ne⟩
    exact hw_u ⟨hw_mem, hw_v⟩
  obtain ⟨hx_star_cl, hx_star_eq⟩ := homega_eq_set hx_star_mem
  exact ⟨x_star, hx_star_cl, omegaLimitSet_subset_nonnegOrthant x hx_star_mem, hx_star_eq,
    tendsto_of_omegaLimitSet_eq_singleton hx_nonneg hbdd_traj homega_singleton⟩

/-- Suppose every stoichiometric compatibility class `𝒮_{x̂}` (`x̂ ∈ ℝ_{>0}^σ`) is bounded and
admits a `C¹` Lyapunov function `V` on `cl(𝒮_{x̂})` satisfying `V̇(z) < 0` for all
`z ∈ 𝒮_{x̂}`. Then every trajectory starting in `ℝ_{>0}^σ` exhibits weak extinction
(`liminf_{t → ∞} x_i(t) = 0` and `∀ ε > 0, ∃ᶠ t in atTop, x t i < ε` for some species `i`). -/
theorem ReactionNetwork.weak_extinction_of_forall_compatibilityClass_lyapunov
    (hnat : G.HasNatComplexes) {k : G.E → ℝ} (hk : ∀ e : G.E, 0 ≤ k e)
    (hbdd_all : ∀ xhat ∈ posOrthant,
      Bornology.IsBounded (G.stoichiometricCompatibilityClass xhat))
    (hlyap_all : ∀ xhat ∈ posOrthant, ∃ V : (σ → ℝ) → ℝ,
      IsLyapunovFunctionOn (G.massActionDrift k)
        (closure (G.stoichiometricCompatibilityClass xhat)) V ∧
      ∀ z ∈ G.stoichiometricCompatibilityClass xhat, lieDeriv (G.massActionDrift k) V z < 0)
    {x₀ : σ → ℝ} (hx₀ : x₀ ∈ posOrthant)
    {x : ℝ → σ → ℝ} (hx : IsGlobalForwardTrajectory (G.massActionDrift k) x₀ x) :
    ∃ i : σ, Filter.liminf (fun t ↦ x t i) atTop = 0 ∧
      ∀ ε > 0, ∃ᶠ t in atTop, x t i < ε := by
  let Θ : Set (σ → ℝ) := closure (G.stoichiometricCompatibilityClass x₀)
  have hΘ_sub : Θ ⊆ nonnegOrthant := fun z hz ↦
    (G.closure_stoichiometricCompatibilityClass_subset x₀ hz).2
  have hΘ_comp : IsCompact Θ := (hbdd_all x₀ hx₀).isCompact_closure
  have hΘ_inv : IsForwardInvariant (G.massActionDrift k) Θ :=
    G.closure_stoichiometricCompatibilityClass_forwardInvariant hnat hk x₀
  have hf_cont : ContinuousOn (G.massActionDrift k) Θ :=
    (G.continuous_massActionDrift_of_hasNatComplexes hnat k).continuousOn
  obtain ⟨V, hV_lyap, hV_strict_int⟩ := hlyap_all x₀ hx₀
  have hx₀_mem : x₀ ∈ G.stoichiometricCompatibilityClass x₀ :=
    G.mem_stoichiometricCompatibilityClass_self hx₀
  have hx_nonneg : ∀ t ≥ 0, ∀ i, 0 ≤ x t i := fun t ht ↦
    hΘ_sub ((isForwardInvariant_iff_forall_trajectory.mp hΘ_inv) x hx.2
      (hx.1.symm ▸ subset_closure hx₀_mem) t ht)
  have hbdd_traj : Bornology.IsBounded (x '' Ici 0) :=
    hΘ_comp.isBounded.subset (by
      rintro _ ⟨t, ht, rfl⟩
      exact (isForwardInvariant_iff_forall_trajectory.mp hΘ_inv) x hx.2
        (hx.1.symm ▸ subset_closure hx₀_mem) t ht)
  have homega_sub : omegaLimitSet x ⊆
      largestInvariantSubset (G.massActionDrift k)
        {z ∈ Θ | lieDeriv (G.massActionDrift k) V z = 0} := by
    rw [omegaLimitSet_eq_ODE_omegaLimitSet_of_nonneg hx_nonneg]
    exact ODE.lasalle_invariance_principle hΘ_comp hΘ_inv hf_cont
      hV_lyap.1 hV_lyap.2.2 (subset_closure hx₀_mem) hx
  obtain ⟨z, hz_omega⟩ := omegaLimitSet_nonempty_of_isBounded hx_nonneg hbdd_traj
  have hz_phi := largestInvariantSubset_subset _ _ (homega_sub hz_omega)
  have hz_not_pos : ¬ (∀ i, 0 < z i) := by
    intro hz_pos
    have hz_class : z ∈ G.stoichiometricCompatibilityClass x₀ :=
      ⟨(G.closure_stoichiometricCompatibilityClass_subset x₀ hz_phi.1).1, hz_pos⟩
    linarith [hV_strict_int z hz_class, hz_phi.2]
  push Not at hz_not_pos
  obtain ⟨i, hzi_le⟩ := hz_not_pos
  have hzi_eq : z i = 0 := le_antisymm hzi_le (omegaLimitSet_subset_nonnegOrthant x hz_omega i)
  have hlim : Filter.liminf (fun t ↦ x t i) atTop = 0 :=
    (liminf_coord_eq_zero_iff_exists_omegaLimitSet_coord_eq_zero hx_nonneg hbdd_traj i).mpr
      ⟨z, hz_omega, hzi_eq⟩
  exact ⟨i, hlim, liminf_coord_eq_zero_frequently_lt hx_nonneg hbdd_traj hlim⟩

/-- Dynamical-invariance variant of Proposition 3.7 without `G.HasNatComplexes`: assuming directly
that `cl(𝒮_{x₀})` is bounded and forward-invariant and that `G.massActionDrift k` is continuous
on `cl(𝒮_{x₀})`, a `C¹` Lyapunov function `V` on `cl(𝒮_{x₀})` with `V̇(z) < 0` on `𝒮_{x₀}`
forces weak extinction in some species `i` along any trajectory starting at `x₀ ∈ ℝ_{>0}^σ`. -/
theorem ReactionNetwork.weak_extinction_of_forall_compatibilityClass_lyapunov_of_invariant
    {k : G.E → ℝ} {x₀ : σ → ℝ} (hx₀ : x₀ ∈ posOrthant)
    (hbdd : Bornology.IsBounded (G.stoichiometricCompatibilityClass x₀))
    (hinv : IsForwardInvariant (G.massActionDrift k)
      (closure (G.stoichiometricCompatibilityClass x₀)))
    (hcont : ContinuousOn (G.massActionDrift k)
      (closure (G.stoichiometricCompatibilityClass x₀)))
    {V : (σ → ℝ) → ℝ}
    (hV_lyap : IsLyapunovFunctionOn (G.massActionDrift k)
      (closure (G.stoichiometricCompatibilityClass x₀)) V)
    (hV_strict_int : ∀ z ∈ G.stoichiometricCompatibilityClass x₀,
      lieDeriv (G.massActionDrift k) V z < 0)
    {x : ℝ → σ → ℝ} (hx : IsGlobalForwardTrajectory (G.massActionDrift k) x₀ x) :
    ∃ i : σ, Filter.liminf (fun t ↦ x t i) atTop = 0 ∧
      ∀ ε > 0, ∃ᶠ t in atTop, x t i < ε := by
  let Θ : Set (σ → ℝ) := closure (G.stoichiometricCompatibilityClass x₀)
  have hΘ_sub : Θ ⊆ nonnegOrthant := fun z hz ↦
    (G.closure_stoichiometricCompatibilityClass_subset x₀ hz).2
  have hΘ_comp : IsCompact Θ := hbdd.isCompact_closure
  have hx₀_mem : x₀ ∈ G.stoichiometricCompatibilityClass x₀ :=
    G.mem_stoichiometricCompatibilityClass_self hx₀
  have hx_nonneg : ∀ t ≥ 0, ∀ i, 0 ≤ x t i := fun t ht ↦
    hΘ_sub ((isForwardInvariant_iff_forall_trajectory.mp hinv) x hx.2
      (hx.1.symm ▸ subset_closure hx₀_mem) t ht)
  have hbdd_traj : Bornology.IsBounded (x '' Ici 0) :=
    hΘ_comp.isBounded.subset (by
      rintro _ ⟨t, ht, rfl⟩
      exact (isForwardInvariant_iff_forall_trajectory.mp hinv) x hx.2
        (hx.1.symm ▸ subset_closure hx₀_mem) t ht)
  have homega_sub : omegaLimitSet x ⊆
      largestInvariantSubset (G.massActionDrift k)
        {z ∈ Θ | lieDeriv (G.massActionDrift k) V z = 0} := by
    rw [omegaLimitSet_eq_ODE_omegaLimitSet_of_nonneg hx_nonneg]
    exact ODE.lasalle_invariance_principle hΘ_comp hinv hcont
      hV_lyap.1 hV_lyap.2.2 (subset_closure hx₀_mem) hx
  obtain ⟨z, hz_omega⟩ := omegaLimitSet_nonempty_of_isBounded hx_nonneg hbdd_traj
  have hz_phi := largestInvariantSubset_subset _ _ (homega_sub hz_omega)
  have hz_not_pos : ¬ (∀ i, 0 < z i) := by
    intro hz_pos
    have hz_class : z ∈ G.stoichiometricCompatibilityClass x₀ :=
      ⟨(G.closure_stoichiometricCompatibilityClass_subset x₀ hz_phi.1).1, hz_pos⟩
    linarith [hV_strict_int z hz_class, hz_phi.2]
  push Not at hz_not_pos
  obtain ⟨i, hzi_le⟩ := hz_not_pos
  have hzi_eq : z i = 0 := le_antisymm hzi_le (omegaLimitSet_subset_nonnegOrthant x hz_omega i)
  have hlim : Filter.liminf (fun t ↦ x t i) atTop = 0 :=
    (liminf_coord_eq_zero_iff_exists_omegaLimitSet_coord_eq_zero hx_nonneg hbdd_traj i).mpr
      ⟨z, hz_omega, hzi_eq⟩
  exact ⟨i, hlim, liminf_coord_eq_zero_frequently_lt hx_nonneg hbdd_traj hlim⟩

end LaSalleApplications

/-! ### 3. Example 3.8 -/

section Example36

/-- Rate constant assignment `(k₁, k₂, k₃)` on `ReactionNetwork.example24Network`
(`X₁ + X₂ → 2X₁`, `X₂ + X₃ → X₁ + X₃`, `X₁ + X₃ → 2X₁`). -/
noncomputable def example36Rate (k₁ k₂ k₃ : ℝ) :
    ReactionNetwork.example24Network.E → ℝ := fun e ↦
  if e.1 = ((![1, 1, 0] : Fin 3 → ℝ), ![2, 0, 0]) then k₁
  else if e.1 = ((![0, 1, 1] : Fin 3 → ℝ), ![1, 0, 1]) then k₂
  else k₃

private lemma example3_6Rate_nonneg {k₁ k₂ k₃ : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hk₃ : 0 ≤ k₃) :
    ∀ e : ReactionNetwork.example24Network.E, 0 ≤ example36Rate k₁ k₂ k₃ e := by
  intro e
  dsimp only [example36Rate]
  split_ifs <;> assumption

private lemma example3_6Rate_one :
    example36Rate 1 1 1 = (fun _ : ReactionNetwork.example24Network.E ↦ (1 : ℝ)) := by
  ext e
  dsimp only [example36Rate]
  split_ifs <;> rfl

/-- Exact mass-action ODE system for `ReactionNetwork.example24Network` with rate vector
`example36Rate k₁ k₂ k₃`. -/
theorem example3_6_massActionDrift_apply (k₁ k₂ k₃ : ℝ) (x : Fin 3 → ℝ) :
    ReactionNetwork.massActionDrift ReactionNetwork.example24Network
        (example36Rate k₁ k₂ k₃) x =
      ![k₁ * x 0 * x 1 + k₂ * x 1 * x 2 + k₃ * x 0 * x 2,
        -(k₁ * x 0 * x 1) - k₂ * x 1 * x 2,
        -(k₃ * x 0 * x 2)] := by
  ext i
  rw [ReactionNetwork.massActionDrift_apply]
  dsimp only [example36Rate]
  change (∑ e ∈ ReactionNetwork.example24Network.E.attach,
    (if e.1 = (![1, 1, 0], ![2, 0, 0]) then k₁
      else if e.1 = (![0, 1, 1], ![1, 0, 1]) then k₂ else k₃) *
      ReactionNetwork.complexPower x e.1.1 * (e.1.2 i - e.1.1 i)) = _
  rw [Finset.sum_attach ReactionNetwork.example24Network.E
    (fun e : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
      (if e = (![1, 1, 0], ![2, 0, 0]) then k₁
        else if e = (![0, 1, 1], ![1, 0, 1]) then k₂ else k₃) *
        ReactionNetwork.complexPower x e.1 * (e.2 i - e.1 i)),
    ReactionNetwork.example2_4Network_E,
    Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
  simp only [ReactionNetwork.complexPower_def, Fin.prod_univ_three]
  fin_cases i <;> simp <;> ring

/-- Candidate Lyapunov function `V(x) = -x₁ + (1/2)(x₂ + x₃)`. -/
noncomputable def example36Lyapunov (x : Fin 3 → ℝ) : ℝ :=
  -x 0 + (1 / 2) * (x 1 + x 2)

/-- Exact Lie derivative of `example36Lyapunov`:
`V̇(x) = -(3/2) * (k₁ x₁ x₂ + k₂ x₂ x₃ + k₃ x₁ x₃)`. -/
theorem lieDeriv_example3_6Lyapunov (k₁ k₂ k₃ : ℝ) (x : Fin 3 → ℝ) :
    lieDeriv
      (ReactionNetwork.massActionDrift ReactionNetwork.example24Network
        (example36Rate k₁ k₂ k₃))
      example36Lyapunov x =
      -(3 / 2) * (k₁ * x 0 * x 1 + k₂ * x 1 * x 2 + k₃ * x 0 * x 2) := by
  have hlin : example36Lyapunov = fun y : Fin 3 → ℝ ↦
      ∑ i : Fin 3, (![-1, 1 / 2, 1 / 2] : Fin 3 → ℝ) i * y i := by
    ext y
    simp [example36Lyapunov, Fin.sum_univ_three]
    ring
  rw [hlin, lieDeriv_linear, example3_6_massActionDrift_apply k₁ k₂ k₃ x]
  simp [Fin.sum_univ_three]
  ring

/-- At `k₁ = k₂ = k₃ = 1` and `x = (1, 0, 1) ∈ ℝ_{≥0}^3`, the true Lie derivative of
`V(x) = -x₁ + (1/2)(x₂ + x₃)` is `-3/2`, contrasting with the
`-(3/2)(k₁ x₁ x₂ + k₂ x₂ x₃) - (1/2) k₃ x₁ x₃` expression printed in Eq. (6)
(which evaluates to `-1/2 ≠ -3/2`). -/
theorem example3_6_erratum_counterexample :
    let x : Fin 3 → ℝ := ![1, 0, 1]
    lieDeriv
      (ReactionNetwork.massActionDrift ReactionNetwork.example24Network
        (example36Rate 1 1 1))
      example36Lyapunov x = -(3 / 2) ∧
    -(3 / 2) * (1 * x 0 * x 1 + 1 * x 1 * x 2) - (1 / 2) * (1 * x 0 * x 2) = -(1 / 2) ∧
    lieDeriv
      (ReactionNetwork.massActionDrift ReactionNetwork.example24Network
        (example36Rate 1 1 1))
      example36Lyapunov x ≠
      -(3 / 2) * (1 * x 0 * x 1 + 1 * x 1 * x 2) - (1 / 2) * (1 * x 0 * x 2) := by
  dsimp only
  have htrue := lieDeriv_example3_6Lyapunov 1 1 1 ![1, 0, 1]
  rw [show (![1, 0, 1] : Fin 3 → ℝ) 0 = 1 from rfl,
    show (![1, 0, 1] : Fin 3 → ℝ) 1 = 0 from rfl,
    show (![1, 0, 1] : Fin 3 → ℝ) 2 = 1 from rfl] at htrue ⊢
  refine ⟨by linarith, by norm_num, fun h ↦ by linarith⟩

private lemma example3_6_basis_mem_closure {xhat : Fin 3 → ℝ}
    (hα_pos : 0 < xhat 0 + xhat 1 + xhat 2) :
    (![xhat 0 + xhat 1 + xhat 2, 0, 0] : Fin 3 → ℝ) ∈
        closure (ReactionNetwork.stoichiometricCompatibilityClass
          ReactionNetwork.example24Network xhat) ∧
      (![0, xhat 0 + xhat 1 + xhat 2, 0] : Fin 3 → ℝ) ∈
        closure (ReactionNetwork.stoichiometricCompatibilityClass
          ReactionNetwork.example24Network xhat) ∧
      (![0, 0, xhat 0 + xhat 1 + xhat 2] : Fin 3 → ℝ) ∈
        closure (ReactionNetwork.stoichiometricCompatibilityClass
          ReactionNetwork.example24Network xhat) := by
  let α : ℝ := xhat 0 + xhat 1 + xhat 2
  have hy₀ : (![α / 3, α / 3, α / 3] : Fin 3 → ℝ) ∈
      ReactionNetwork.stoichiometricCompatibilityClass ReactionNetwork.example24Network xhat := by
    rw [ReactionNetwork.stoichiometricCompatibilityClass_example2_4Network]
    exact ⟨fun i ↦ by fin_cases i <;> exact div_pos hα_pos (by norm_num), by simp [α]; ring⟩
  have hmem : ∀ z : Fin 3 → ℝ, (∀ i, 0 ≤ z i) → z 0 + z 1 + z 2 = α →
      z ∈ closure (ReactionNetwork.stoichiometricCompatibilityClass
        ReactionNetwork.example24Network xhat) := by
    intro z hnn hz
    refine ReactionNetwork.mem_closure_stoichiometricCompatibilityClass_of_nonneg _ hy₀ ?_ hnn
    rw [ReactionNetwork.stoichiometricSubspace_example2_4Network]
    have hdecomp : z - xhat = (xhat 1 - z 1) • (![1, -1, 0] : Fin 3 → ℝ) +
        (xhat 2 - z 2) • (![1, 0, -1] : Fin 3 → ℝ) := by
      ext i; fin_cases i <;> dsimp <;> linarith
    rw [hdecomp]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  exact ⟨hmem ![α, 0, 0] (fun i ↦ by fin_cases i <;> [exact hα_pos.le; exact le_rfl; exact le_rfl])
      (by simp [α]),
    hmem ![0, α, 0] (fun i ↦ by fin_cases i <;> [exact le_rfl; exact hα_pos.le; exact le_rfl])
      (by simp [α]),
    hmem ![0, 0, α] (fun i ↦ by fin_cases i <;> [exact le_rfl; exact le_rfl; exact hα_pos.le])
      (by simp [α])⟩

private lemma example3_6_closure_sum_eq {xhat z : Fin 3 → ℝ}
    (hz : z ∈ closure (ReactionNetwork.stoichiometricCompatibilityClass
      ReactionNetwork.example24Network xhat)) :
    z 0 + z 1 + z 2 = xhat 0 + xhat 1 + xhat 2 := by
  have hz_sub := ReactionNetwork.closure_stoichiometricCompatibilityClass_subset
    ReactionNetwork.example24Network xhat hz
  have horth : ∀ v ∈ ReactionNetwork.stoichiometricSubspace ReactionNetwork.example24Network,
      v 0 + v 1 + v 2 = 0 := by
    intro v hv
    rw [ReactionNetwork.stoichiometricSubspace_example2_4Network] at hv
    induction hv using Submodule.span_induction with
    | mem _ hw => rcases hw with rfl | rfl <;> norm_num
    | zero => simp
    | add _ _ _ _ h1 h2 => simp only [Pi.add_apply]; linarith
    | smul a _ _ h1 => simp only [Pi.smul_apply, smul_eq_mul]; linear_combination a * h1
  have h0 := horth (z - xhat) hz_sub.1
  simp only [Pi.sub_apply] at h0
  linarith

/-- `example36Lyapunov` is a strict Lyapunov function on `cl(𝒮_{x̂})` for any `k₁, k₂, k₃ > 0`
whenever `x̂₁ + x̂₂ + x̂₃ > 0`. -/
theorem example3_6_strictLyapunov {k₁ k₂ k₃ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃)
    {xhat : Fin 3 → ℝ} (hα_pos : 0 < xhat 0 + xhat 1 + xhat 2) :
    IsStrictLyapunovFunctionOn
      (ReactionNetwork.massActionDrift ReactionNetwork.example24Network
        (example36Rate k₁ k₂ k₃))
      (closure (ReactionNetwork.stoichiometricCompatibilityClass
        ReactionNetwork.example24Network xhat))
      example36Lyapunov := by
  have hcd : ContDiff ℝ 1 example36Lyapunov := by
    let L : (Fin 3 → ℝ) →L[ℝ] ℝ :=
      (-1 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 +
      (1 / 2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 +
      (1 / 2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
    rw [show example36Lyapunov = L from by ext y; simp [example36Lyapunov, L]; ring]
    exact L.contDiff
  have hnonconst : ¬ ∃ c : ℝ, ∀ z ∈
      closure (ReactionNetwork.stoichiometricCompatibilityClass
        ReactionNetwork.example24Network xhat),
      example36Lyapunov z = c := by
    rintro ⟨c, hc⟩
    obtain ⟨hp1, hp2, _⟩ := example3_6_basis_mem_closure hα_pos
    have h1 := hc _ hp1; have h2 := hc _ hp2; simp [example36Lyapunov] at h1 h2; linarith
  refine ⟨IsLyapunovFunctionOn.of_contDiff hcd hnonconst fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hnn := (ReactionNetwork.closure_stoichiometricCompatibilityClass_subset
      ReactionNetwork.example24Network xhat hz).2
    rw [lieDeriv_example3_6Lyapunov k₁ k₂ k₃ z]
    nlinarith [hk₁.le, hk₂.le, hk₃.le, hnn 0, hnn 1, hnn 2,
      mul_nonneg (hnn 0) (hnn 1), mul_nonneg (hnn 1) (hnn 2), mul_nonneg (hnn 0) (hnn 2)]
  · have hnn := (ReactionNetwork.closure_stoichiometricCompatibilityClass_subset
      ReactionNetwork.example24Network xhat hz).2
    change lieDeriv (ReactionNetwork.massActionDrift ReactionNetwork.example24Network
      (example36Rate k₁ k₂ k₃)) example36Lyapunov z = 0 ↔ _
    rw [lieDeriv_example3_6Lyapunov k₁ k₂ k₃ z, example3_6_massActionDrift_apply k₁ k₂ k₃ z]
    have h01 : 0 ≤ k₁ * z 0 * z 1 := mul_nonneg (mul_nonneg hk₁.le (hnn 0)) (hnn 1)
    have h12 : 0 ≤ k₂ * z 1 * z 2 := mul_nonneg (mul_nonneg hk₂.le (hnn 1)) (hnn 2)
    have h02 : 0 ≤ k₃ * z 0 * z 2 := mul_nonneg (mul_nonneg hk₃.le (hnn 0)) (hnn 2)
    constructor
    · intro h0
      have ha : k₁ * z 0 * z 1 = 0 := by linarith
      have hb : k₂ * z 1 * z 2 = 0 := by linarith
      have hc : k₃ * z 0 * z 2 = 0 := by linarith
      ext i; fin_cases i <;> simp [ha, hb, hc]
    · intro hf0
      have hf0_0 := congrFun hf0 0
      simp only [Matrix.cons_val_zero, Pi.zero_apply] at hf0_0
      linarith

/-- Exact classification of nonnegative equilibria of Example 3.8 in `cl(𝒮_{x̂})`:
the equilibria in `cl(𝒮_{x̂})` are precisely `(α, 0, 0)`, `(0, α, 0)`, and `(0, 0, α)`, where
`α = x̂₁ + x̂₂ + x̂₃ > 0`. -/
theorem example3_6_equilibria_iff {k₁ k₂ k₃ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃)
    {xhat : Fin 3 → ℝ} (hα_pos : 0 < xhat 0 + xhat 1 + xhat 2) (z : Fin 3 → ℝ) :
    (z ∈ closure (ReactionNetwork.stoichiometricCompatibilityClass
        ReactionNetwork.example24Network xhat) ∧
      ReactionNetwork.massActionDrift ReactionNetwork.example24Network
        (example36Rate k₁ k₂ k₃) z = 0) ↔
      (z = ![xhat 0 + xhat 1 + xhat 2, 0, 0] ∨
        z = ![0, xhat 0 + xhat 1 + xhat 2, 0] ∨
        z = ![0, 0, xhat 0 + xhat 1 + xhat 2]) := by
  constructor
  · rintro ⟨hz, hf0⟩
    have hnn := (ReactionNetwork.closure_stoichiometricCompatibilityClass_subset
      ReactionNetwork.example24Network xhat hz).2
    have hsum_z := example3_6_closure_sum_eq hz
    rw [example3_6_massActionDrift_apply k₁ k₂ k₃ z] at hf0
    have hf0_0 := congrFun hf0 0
    simp only [Matrix.cons_val_zero, Pi.zero_apply] at hf0_0
    have h01 : 0 ≤ k₁ * z 0 * z 1 := mul_nonneg (mul_nonneg hk₁.le (hnn 0)) (hnn 1)
    have h12 : 0 ≤ k₂ * z 1 * z 2 := mul_nonneg (mul_nonneg hk₂.le (hnn 1)) (hnn 2)
    have h02 : 0 ≤ k₃ * z 0 * z 2 := mul_nonneg (mul_nonneg hk₃.le (hnn 0)) (hnn 2)
    have ha : z 0 * z 1 = 0 :=
      (mul_eq_zero.mp (show k₁ * (z 0 * z 1) = 0 by linarith)).resolve_left hk₁.ne'
    have hb : z 1 * z 2 = 0 :=
      (mul_eq_zero.mp (show k₂ * (z 1 * z 2) = 0 by linarith)).resolve_left hk₂.ne'
    have hc : z 0 * z 2 = 0 :=
      (mul_eq_zero.mp (show k₃ * (z 0 * z 2) = 0 by linarith)).resolve_left hk₃.ne'
    rcases mul_eq_zero.mp ha with hz0 | hz1
    · rcases mul_eq_zero.mp hb with hz1' | hz2
      · right; right; ext i; fin_cases i <;> simp <;> linarith
      · right; left; ext i; fin_cases i <;> simp <;> linarith
    · rcases mul_eq_zero.mp hc with hz0 | hz2
      · right; right; ext i; fin_cases i <;> simp <;> linarith
      · left; ext i; fin_cases i <;> simp <;> linarith
  · obtain ⟨hp1, hp2, hp3⟩ := example3_6_basis_mem_closure hα_pos
    rintro (rfl | rfl | rfl) <;>
      exact ⟨by assumption, by rw [example3_6_massActionDrift_apply]; ext i; fin_cases i <;> simp⟩

/-- Global forward existence and uniqueness on `[0, ∞)` for Example 3.8 starting at any
`x₀ ∈ ℝ_{>0}³`, staying in `𝒮_{x₀}` for all `t ≥ 0`. -/
theorem example3_6_existsUnique_globalForward {k₁ k₂ k₃ : ℝ}
    (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hk₃ : 0 ≤ k₃)
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ posOrthant) :
    ∃ x : ℝ → Fin 3 → ℝ,
      IsGlobalForwardTrajectory
        (ReactionNetwork.massActionDrift ReactionNetwork.example24Network
          (example36Rate k₁ k₂ k₃)) x₀ x ∧
      (∀ t ≥ 0, x t ∈ ReactionNetwork.stoichiometricCompatibilityClass
        ReactionNetwork.example24Network x₀) ∧
      ∀ y : ℝ → Fin 3 → ℝ,
        IsGlobalForwardTrajectory
          (ReactionNetwork.massActionDrift ReactionNetwork.example24Network
            (example36Rate k₁ k₂ k₃)) x₀ y →
        EqOn y x (Ici 0) :=
  ReactionNetwork.existsUnique_globalForward_of_bounded_compatibilityClass
    ReactionNetwork.example24Network ReactionNetwork.example2_4Network_hasNatComplexes
    (example3_6Rate_nonneg hk₁ hk₂ hk₃)
    (ReactionNetwork.mem_stoichiometricCompatibilityClass_self _ hx₀)
    (ReactionNetwork.example2_4Network_stoichiometricCompatibilityClass_isBounded x₀)

/-- For `k₁, k₂, k₃ > 0`, `α > 0`, and any global forward trajectory `x(t)` starting at
`x₀ ∈ 𝒮_α = {x ∈ ℝ_{>0}^3 | x₁ + x₂ + x₃ = α}`, `lim_{t → ∞} x(t) = (α, 0, 0)`. -/
theorem example3_6_tendsto_alpha_zero_zero
    {k₁ k₂ k₃ α : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hα : 0 < α)
    {x₀ : Fin 3 → ℝ} (hx₀_pos : ∀ i, 0 < x₀ i) (hx₀_sum : x₀ 0 + x₀ 1 + x₀ 2 = α)
    {x : ℝ → Fin 3 → ℝ}
    (hx : IsGlobalForwardTrajectory
      (ReactionNetwork.massActionDrift ReactionNetwork.example24Network
        (example36Rate k₁ k₂ k₃)) x₀ x) :
    Tendsto x atTop (𝓝 (![α, 0, 0] : Fin 3 → ℝ)) := by
  have hnat := ReactionNetwork.example2_4Network_hasNatComplexes
  have hk_nonneg := example3_6Rate_nonneg hk₁.le hk₂.le hk₃.le
  let xhat : Fin 3 → ℝ := ![α / 3, α / 3, α / 3]
  have hxhat_sum : 0 < xhat 0 + xhat 1 + xhat 2 := by simp [xhat]; linarith
  have hx₀_class : x₀ ∈ ReactionNetwork.stoichiometricCompatibilityClass
      ReactionNetwork.example24Network xhat := by
    rw [ReactionNetwork.stoichiometricCompatibilityClass_example2_4Network]
    exact ⟨hx₀_pos, by simp [xhat]; linarith⟩
  let D : Set (Fin 3 → ℝ) :=
    closure (ReactionNetwork.stoichiometricCompatibilityClass
      ReactionNetwork.example24Network xhat)
  have hD_sub : D ⊆ nonnegOrthant := fun z hz ↦
    (ReactionNetwork.closure_stoichiometricCompatibilityClass_subset
      ReactionNetwork.example24Network xhat hz).2
  have hD_comp : IsCompact D :=
    (ReactionNetwork.example2_4Network_stoichiometricCompatibilityClass_isBounded
      xhat).isCompact_closure
  have hf_cont : ContinuousOn
      (ReactionNetwork.massActionDrift ReactionNetwork.example24Network
        (example36Rate k₁ k₂ k₃)) D :=
    (ReactionNetwork.continuous_massActionDrift_of_hasNatComplexes
      ReactionNetwork.example24Network hnat _).continuousOn
  have hfin : Set.Finite {z ∈ D |
      ReactionNetwork.massActionDrift ReactionNetwork.example24Network
        (example36Rate k₁ k₂ k₃) z = 0} := by
    refine ({![xhat 0 + xhat 1 + xhat 2, 0, 0], ![0, xhat 0 + xhat 1 + xhat 2, 0],
        ![0, 0, xhat 0 + xhat 1 + xhat 2]} : Set (Fin 3 → ℝ)).toFinite.subset fun z hz ↦ ?_
    exact (example3_6_equilibria_iff hk₁ hk₂ hk₃ hxhat_sum z).mp hz
  obtain ⟨x_star, hx_star_D, _, hx_star_eq, hconv⟩ :=
    ReactionNetwork.tendsto_equilibrium_of_strictLyapunov ReactionNetwork.example24Network
      hD_sub hD_comp
      (ReactionNetwork.closure_stoichiometricCompatibilityClass_forwardInvariant
        ReactionNetwork.example24Network hnat hk_nonneg xhat)
      hf_cont (example3_6_strictLyapunov hk₁ hk₂ hk₃ hxhat_sum) hfin hx₀_class
      (subset_closure hx₀_class) hx
  have hx_class : ∀ t ≥ 0,
      x t ∈ ReactionNetwork.stoichiometricCompatibilityClass
        ReactionNetwork.example24Network xhat :=
    (isForwardInvariant_iff_forall_trajectory.mp
      (ReactionNetwork.stoichiometricCompatibilityClass_forwardInvariant
        ReactionNetwork.example24Network hnat hk_nonneg xhat))
      x hx.2 (hx.1.symm ▸ hx₀_class)
  have hstar_le : ∀ i : Fin 3,
      (∀ t ≥ 0, ReactionNetwork.massActionDrift ReactionNetwork.example24Network
        (example36Rate k₁ k₂ k₃) (x t) i ≤ 0) → x_star i ≤ x₀ i := by
    intro i hnonpos
    have hanti : AntitoneOn (fun t ↦ x t i) (Ici 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos
        (f' := fun t ↦ ReactionNetwork.massActionDrift ReactionNetwork.example24Network
          (example36Rate k₁ k₂ k₃) (x t) i)
        (convex_Ici 0) ((continuous_apply i).comp_continuousOn hx.2.continuousOn)
        (fun t ht ↦ by
          rw [interior_Ici] at ht
          simpa [Function.comp_def] using (HasFDerivAt.comp t
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt
            (hx.hasDerivAt ht)).hasDerivAt.hasDerivWithinAt)
        (fun t ht ↦ by rw [interior_Ici] at ht; exact hnonpos t ht.le)
    exact le_of_tendsto ((continuous_apply i).continuousAt.tendsto.comp hconv)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by rw [← hx.1]; exact hanti le_rfl ht ht)
  have hstar_le1 : x_star 1 ≤ x₀ 1 := hstar_le 1 fun t ht ↦ by
    have hpos := (hx_class t ht).2
    rw [example3_6_massActionDrift_apply]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    linarith [mul_nonneg (mul_nonneg hk₁.le (hpos 0).le) (hpos 1).le,
      mul_nonneg (mul_nonneg hk₂.le (hpos 1).le) (hpos 2).le]
  have hstar_le2 : x_star 2 ≤ x₀ 2 := hstar_le 2 fun t ht ↦ by
    have hpos := (hx_class t ht).2
    rw [example3_6_massActionDrift_apply]; simp only [Matrix.cons_val]
    linarith [mul_nonneg (mul_nonneg hk₃.le (hpos 0).le) (hpos 2).le]
  have hsum_eq : xhat 0 + xhat 1 + xhat 2 = α := by simp [xhat]; ring
  rcases (example3_6_equilibria_iff hk₁ hk₂ hk₃ hxhat_sum x_star).mp ⟨hx_star_D, hx_star_eq⟩ with
      h1 | h2 | h3
  · rw [hsum_eq] at h1; exact h1 ▸ hconv
  · exfalso; have hv1 := congrFun h2 1; simp at hv1; linarith [hx₀_pos 0, hx₀_pos 2]
  · exfalso; have hv2 := congrFun h3 2; simp at hv2; linarith [hx₀_pos 0, hx₀_pos 1]

/-- Unconditional joint-hypothesis witness instantiating Proposition 3.7
(`ReactionNetwork.weak_extinction_of_forall_compatibilityClass_lyapunov`) on
`ReactionNetwork.example24Network` with unit rate constants, `example36Lyapunov`, and positive
initial condition `x₀ = (1, 1, 1)`. -/
theorem example3_6_proposition3_7_witness :
    let k : ReactionNetwork.example24Network.E → ℝ := fun _ ↦ 1
    let x₀ : Fin 3 → ℝ := ![1, 1, 1]
    ReactionNetwork.example24Network.HasNatComplexes ∧
    (∀ e : ReactionNetwork.example24Network.E, 0 ≤ k e) ∧
    (∀ xhat ∈ posOrthant,
      Bornology.IsBounded
        (ReactionNetwork.example24Network.stoichiometricCompatibilityClass xhat)) ∧
    (∀ xhat ∈ posOrthant,
      IsLyapunovFunctionOn (ReactionNetwork.example24Network.massActionDrift k)
        (closure (ReactionNetwork.example24Network.stoichiometricCompatibilityClass xhat))
        example36Lyapunov ∧
      ∀ z ∈ ReactionNetwork.example24Network.stoichiometricCompatibilityClass xhat,
        lieDeriv (ReactionNetwork.example24Network.massActionDrift k)
          example36Lyapunov z < 0) ∧
    x₀ ∈ posOrthant ∧
    ∃ x : ℝ → Fin 3 → ℝ,
      IsGlobalForwardTrajectory (ReactionNetwork.example24Network.massActionDrift k) x₀ x ∧
      ∃ i : Fin 3,
        Filter.liminf (fun t ↦ x t i) atTop = 0 ∧ ∀ ε > 0, ∃ᶠ t in atTop, x t i < ε := by
  intro k x₀
  have hnat := ReactionNetwork.example2_4Network_hasNatComplexes
  have hk_nn : ∀ e : ReactionNetwork.example24Network.E, 0 ≤ k e := fun _ ↦ zero_le_one
  have hbdd_all : ∀ xhat ∈ posOrthant, Bornology.IsBounded
      (ReactionNetwork.example24Network.stoichiometricCompatibilityClass xhat) :=
    fun xhat _ ↦ ReactionNetwork.example2_4Network_stoichiometricCompatibilityClass_isBounded xhat
  have hlyap_all : ∀ xhat ∈ posOrthant,
      IsLyapunovFunctionOn (ReactionNetwork.example24Network.massActionDrift k)
        (closure (ReactionNetwork.example24Network.stoichiometricCompatibilityClass xhat))
        example36Lyapunov ∧
      ∀ z ∈ ReactionNetwork.example24Network.stoichiometricCompatibilityClass xhat,
        lieDeriv (ReactionNetwork.example24Network.massActionDrift k)
          example36Lyapunov z < 0 := by
    intro xhat hxhat
    have hα : 0 < xhat 0 + xhat 1 + xhat 2 := by linarith [hxhat 0, hxhat 1, hxhat 2]
    rw [show k = example36Rate 1 1 1 from example3_6Rate_one.symm]
    refine ⟨(example3_6_strictLyapunov zero_lt_one zero_lt_one zero_lt_one hα).1, fun z hz ↦ ?_⟩
    rw [lieDeriv_example3_6Lyapunov]
    nlinarith [hz.2 0, hz.2 1, hz.2 2]
  have hx₀_pos : x₀ ∈ posOrthant := fun i ↦ by fin_cases i <;> exact zero_lt_one
  obtain ⟨x, hx_traj, _⟩ :=
    example3_6_existsUnique_globalForward zero_le_one zero_le_one zero_le_one hx₀_pos
  rw [show example36Rate 1 1 1 = k from example3_6Rate_one] at hx_traj
  exact ⟨hnat, hk_nn, hbdd_all, hlyap_all, hx₀_pos, x, hx_traj,
    ReactionNetwork.weak_extinction_of_forall_compatibilityClass_lyapunov
      ReactionNetwork.example24Network hnat hk_nn hbdd_all
      (fun xhat hxhat ↦ ⟨example36Lyapunov, hlyap_all xhat hxhat⟩) hx₀_pos hx_traj⟩

end Example36

end Papers.arxiv_2601_08801
