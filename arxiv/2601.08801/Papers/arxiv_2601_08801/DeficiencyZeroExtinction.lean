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

public import Papers.arxiv_2601_08801.ConsistentLyapunov

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Linear Lyapunov Functions and Weak Extinction for Deficiency-Zero Networks

Formalization of Lemma 3.14, Proposition 1.1,
Theorem 3.15, and Theorem 1.2 of
Agarwal, Craciun, Deshpande, and Jin (`arXiv:2601.08801`, 2026).

## Main declarations

- `ReactionNetwork.exists_terminal_and_nonterminal_scc_of_not_stronglyConnected` (Lemma 3.14).
- `ReactionNetwork.exists_dotProduct_nonpos_lt_of_deficiency_zero_of_not_weaklyReversible` and
  `ReactionNetwork.exists_linear_lyapunov_of_deficiency_zero_of_not_weaklyReversible` (Prop. 1.1).
- `ReactionNetwork.not_exists_isPosEquilibrium_of_deficiency_zero_of_not_weaklyReversible`
  (Theorem 3.15, Horn 1972).
- `ReactionNetwork.weak_extinction_of_deficiency_zero_of_not_weaklyReversible_of_trajectory`,
  `ReactionNetwork.exhibitsWeakExtinction_of_deficiency_zero_of_not_weaklyReversible`, and
  `ReactionNetwork.exists_globalForward_weak_extinction_of_deficiency_zero_of_not_weaklyReversible`
  (Theorem 1.2).
- `deficiencyZero_weakExtinction_witness`: unconditional witness on `X₀ → X₁`.
- `deficiencyZero_nonNat_counterexample`: sharpness counterexample on `(1/2) X₀ → X₁` showing
  Theorem 1.2 fails without `G.HasNatComplexes` (Definition 2.3(b)).

## Source correspondence

- `final.tex` (`arXiv:2601.08801`):
  Lemma 3.14, Proposition 1.1,
  Theorem 3.15, and Theorem 1.2.

## Formalization notes

Theorem 1.2 (`weak_extinction_of_deficiency_zero_of_not_weaklyReversible_of_trajectory`,
`exhibitsWeakExtinction_of_deficiency_zero_of_not_weaklyReversible`, and
`exists_globalForward_weak_extinction_of_deficiency_zero_of_not_weaklyReversible`) explicitly
carries `G.HasNatComplexes` (`V ⊂ ℤ_{≥0}^σ`), matching the standing Definition 2.3(b) assumption
for Sontag's forward-invariance theorem; `deficiencyZero_nonNat_counterexample` proves its
necessity on `(1/2) X₀ → X₁`.
-/

public section

namespace Papers.arxiv_2601_08801

open Filter Finset Relation Set Topology
open scoped DirectSum Matrix

/-! ### 1. Terminal and Non-Terminal Strongly Connected Components (Lemma 3.14) -/

section TerminalSCC

variable {σ : Type*} (G : ReactionNetwork σ)

/-- If a linkage class `L` of `G` is not strongly connected, then `L` is partitioned into disjoint
strongly connected components and contains both a terminal strongly connected component and a
non-terminal strongly connected component. -/
theorem ReactionNetwork.exists_terminal_and_nonterminal_scc_of_not_stronglyConnected
    (L : G.LinkageClass) (hnot : ¬ G.IsStronglyConnectedLinkageClass L) :
    (L.carrier = ⋃ (SC : G.SCC) (_ : SC.toWCC = L), SC.carrier) ∧
      (∀ SC₁ SC₂ : G.SCC, SC₁ ≠ SC₂ → Disjoint SC₁.carrier SC₂.carrier) ∧
      (∃ SC_term : G.SCC, SC_term.toWCC = L ∧ G.IsTerminalSCC SC_term) ∧
      (∃ SC_nonterm : G.SCC, SC_nonterm.toWCC = L ∧ ¬ G.IsTerminalSCC SC_nonterm) := by
  refine ⟨?_, fun _ _ hne ↦ Digraph.SCC.disjoint_carrier_of_ne hne, ?_, ?_⟩
  · ext u
    simp only [Digraph.WCC.mem_carrier, mem_iUnion, Digraph.SCC.mem_carrier]
    refine ⟨fun hu ↦ ⟨G.toSCC u, hu, rfl⟩, ?_⟩
    rintro ⟨SC, hSC, rfl⟩
    exact hSC
  · obtain ⟨u, hu⟩ := L.carrier_nonempty
    obtain ⟨S, hS_sink, huS⟩ := G.toDigraph.exists_isSink_le (G.toSCC u)
    exact ⟨S, (Digraph.SCC.toWCC_eq_of_le huS).symm.trans hu, hS_sink⟩
  · rw [ReactionNetwork.isStronglyConnectedLinkageClass_def] at hnot; push Not at hnot
    obtain ⟨u, hu, v, _, huv, hno_ret⟩ := hnot
    refine ⟨G.toSCC u, hu, fun hsink ↦ ?_⟩
    exact hno_ret (Digraph.toSCC_eq_iff.mp
      ((Digraph.SCC.isSink_iff_forall_adj.mp hsink) u rfl v huv)).1

end TerminalSCC

/-! ### 2. Geometric Linear Lyapunov Function for Deficiency-Zero Networks (Proposition 1.1) -/

section DeficiencyZeroLyapunov

variable {σ : Type*} [Fintype σ] (G : ReactionNetwork σ)

/-- Every deficiency-zero reaction network `G` that is not weakly reversible admits a separating
vector `w ∈ ℝ^σ` with `w · (y' - y) ≤ 0` for every reaction `y → y' ∈ E` and `< 0` for at least one
reaction. -/
theorem ReactionNetwork.exists_dotProduct_nonpos_lt_of_deficiency_zero_of_not_weaklyReversible
    (hδ : G.deficiency = 0) (hnwr : ¬ G.IsWeaklyReversible) :
    ∃ w : σ → ℝ, (∀ e : G.E, dotProduct w (reactionVec e.1) ≤ 0) ∧
      ∃ e₀ : G.E, dotProduct w (reactionVec e₀.1) < 0 := by
  classical
  rw [ReactionNetwork.isWeaklyReversible_def] at hnwr; push Not at hnwr
  obtain ⟨L₁, hL₁_not⟩ := hnwr
  obtain ⟨_, _, ⟨SC₁, hSC₁_L, hSC₁_term⟩, ⟨SC₀, hSC₀_L, hSC₀_not⟩⟩ :=
    G.exists_terminal_and_nonterminal_scc_of_not_stronglyConnected L₁ hL₁_not
  have hSC_ne : SC₀ ≠ SC₁ := fun h ↦ hSC₀_not (h ▸ hSC₁_term)
  let R : Finset G.V := L₁.finset \ SC₁.finset
  have hR_nonempty : R.Nonempty := by
    obtain ⟨u₀, hu₀⟩ := SC₀.finset_nonempty
    refine ⟨u₀, Finset.mem_sdiff.mpr ⟨?_, fun hu₁ ↦ hSC_ne ?_⟩⟩
    · exact Digraph.WCC.mem_finset.mpr
        ((congrArg Digraph.SCC.toWCC
          (Digraph.SCC.mem_carrier.mp (Digraph.SCC.mem_finset.mp hu₀))).trans hSC₀_L)
    · exact (Digraph.SCC.mem_finset.mp hu₀).symm.trans (Digraph.SCC.mem_finset.mp hu₁)
  let DR : Digraph R := ⟨fun a b ↦ G.toDigraph.Adj a.1 b.1⟩
  obtain ⟨u₀, hu₀R⟩ := hR_nonempty
  let W₁ : DR.WCC := DR.toWCC ⟨u₀, hu₀R⟩
  let V₁ : Finset G.V := W₁.finset.image Subtype.val
  let V₂ : Finset G.V := Finset.univ \ V₁
  have hV₁_sub_R : V₁ ⊆ R := fun u hu ↦ by
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hu; exact r.2
  have hV₁_sub_L₁ : V₁ ⊆ L₁.finset := hV₁_sub_R.trans Finset.sdiff_subset
  have hSC₁_sub_V₂ : SC₁.finset ⊆ V₂ := fun u hu ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huV₁ ↦
      (Finset.mem_sdiff.mp (hV₁_sub_R huV₁)).2 hu⟩
  have hno_V₂_to_V₁ : ∀ e : G.E,
      (⟨e.1.1, G.source_mem e.1 e.2⟩ : G.V) ∈ V₂ →
      (⟨e.1.2, G.target_mem e.1 e.2⟩ : G.V) ∉ V₁ := by
    intro e hsV₂ htV₁
    let u : G.V := ⟨e.1.1, G.source_mem e.1 e.2⟩
    let v : G.V := ⟨e.1.2, G.target_mem e.1 e.2⟩
    have huv : G.toDigraph.Adj u v := e.2
    have huL₁ : u ∈ L₁.finset := Digraph.WCC.mem_finset_of_adj_right (hV₁_sub_L₁ htV₁) huv
    have hu_not_V₁ : u ∉ V₁ := (Finset.mem_sdiff.mp hsV₂).2
    by_cases huSC₁ : u ∈ SC₁.finset
    · have hvSC₁ : v ∈ SC₁.finset := by
        rw [Digraph.SCC.mem_finset] at huSC₁ ⊢
        exact (Digraph.SCC.isSink_iff_forall_adj.mp hSC₁_term) u huSC₁ v huv
      exact (Finset.mem_sdiff.mp (hV₁_sub_R htV₁)).2 hvSC₁
    · have huR : u ∈ R := Finset.mem_sdiff.mpr ⟨huL₁, huSC₁⟩
      have hvR : v ∈ R := hV₁_sub_R htV₁
      have hadjR : DR.Adj ⟨u, huR⟩ ⟨v, hvR⟩ := huv
      have hwcc_eq : DR.toWCC ⟨u, huR⟩ = W₁ := by
        obtain ⟨rv, hrv_mem, hrv_eq⟩ := Finset.mem_image.mp htV₁
        have hrv_sub : rv = ⟨v, hvR⟩ := Subtype.ext hrv_eq; subst hrv_sub
        exact (Digraph.toWCC_eq_of_adj hadjR).trans (Digraph.WCC.mem_finset.mp hrv_mem)
      exact hu_not_V₁ (Finset.mem_image.mpr ⟨⟨u, huR⟩, Digraph.WCC.mem_finset.mpr hwcc_eq, rfl⟩)
  have hex_V₁_to_V₂ : ∃ e₀ : G.E,
      (⟨e₀.1.1, G.source_mem e₀.1 e₀.2⟩ : G.V) ∈ V₁ ∧
      (⟨e₀.1.2, G.target_mem e₀.1 e₀.2⟩ : G.V) ∈ V₂ := by
    obtain ⟨s₁, hs₁⟩ := SC₁.finset_nonempty
    have hs₁_L₁ : s₁ ∈ L₁.finset :=
      Digraph.WCC.mem_finset.mpr
        ((congrArg Digraph.SCC.toWCC
          (Digraph.SCC.mem_carrier.mp (Digraph.SCC.mem_finset.mp hs₁))).trans hSC₁_L)
    have hreach : G.toDigraph.toSimpleGraphInclusive.Reachable u₀ s₁ :=
      Digraph.toWCC_eq_iff_reachable.mp
        ((Digraph.WCC.mem_finset.mp (hV₁_sub_L₁ (Finset.mem_image.mpr
          ⟨⟨u₀, hu₀R⟩, Digraph.WCC.mem_finset.mpr rfl, rfl⟩))).trans
          (Digraph.WCC.mem_finset.mp hs₁_L₁).symm)
    obtain ⟨p⟩ := hreach
    have hu₀_V₁ : u₀ ∈ V₁ :=
      Finset.mem_image.mpr ⟨⟨u₀, hu₀R⟩, Digraph.WCC.mem_finset.mpr rfl, rfl⟩
    have hp_cross : ∀ {a b : G.V}, G.toDigraph.toSimpleGraphInclusive.Walk a b →
        a ∈ V₁ → b ∈ V₂ → ∃ e₀ : G.E,
          (⟨e₀.1.1, G.source_mem e₀.1 e₀.2⟩ : G.V) ∈ V₁ ∧
          (⟨e₀.1.2, G.target_mem e₀.1 e₀.2⟩ : G.V) ∈ V₂ := by
      intro a b q
      induction q with
      | nil => intro ha hb; exact absurd ha (Finset.mem_sdiff.mp hb).2
      | @cons a x b hax _ ih =>
        intro ha hb
        by_cases hxV₁ : x ∈ V₁
        · exact ih hxV₁ hb
        · have hxV₂ : x ∈ V₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxV₁⟩
          rcases hax with ⟨_, hadj | hadj⟩
          · exact ⟨⟨(a.1, x.1), hadj⟩, ha, hxV₂⟩
          · exact absurd ha (hno_V₂_to_V₁ ⟨(x.1, a.1), hadj⟩ hxV₂)
    exact hp_cross p hu₀_V₁ (hSC₁_sub_V₂ hs₁)
  obtain ⟨e₀, he₀_src, he₀_tgt⟩ := hex_V₁_to_V₂
  obtain ⟨haff_all, hind_all⟩ := G.deficiency_eq_zero_iff.mp hδ
  let c : G.V → ℝ := fun u ↦ if u ∈ V₁ then 1 else 0
  have hex_psi_L : ∀ L : G.LinkageClass, ∃ ψL : G.linkageStoichiometricSubspace L →ₗ[ℝ] ℝ,
      ∀ u ∈ L.carrier, ∀ v ∈ L.carrier,
        (hmem : v.1 - u.1 ∈ G.linkageStoichiometricSubspace L) →
          ψL ⟨v.1 - u.1, hmem⟩ = c v - c u := by
    intro L
    obtain ⟨uL, huL⟩ := L.carrier_nonempty
    let p0 : L.carrier := ⟨uL, huL⟩
    let B_L := {x : L.carrier // x ≠ p0}
    let v_fam : B_L → σ → ℝ := fun x ↦ x.1.1.1 - uL.1
    have hli : LinearIndependent ℝ v_fam :=
      (affineIndependent_iff_linearIndependent_vsub ℝ (fun u : L.carrier ↦ u.1.1) p0).mp
        (haff_all L)
    let f_vals : B_L → ℝ := fun x ↦ c x.1.1 - c uL
    let ψ_span : Submodule.span ℝ (Set.range v_fam) →ₗ[ℝ] ℝ :=
      (Finsupp.linearCombination ℝ f_vals).comp hli.repr
    obtain ⟨ψ0, hψ0⟩ := LinearMap.exists_extend ψ_span
    have hψ0_shift : ∀ u ∈ L.carrier, ψ0 (u.1 - uL.1) = c u - c uL := by
      intro u hu
      by_cases hup : (⟨u, hu⟩ : L.carrier) = p0
      · have hu_eq : u = uL := congrArg Subtype.val hup; subst hu_eq; simp
      · let x : B_L := ⟨⟨u, hu⟩, hup⟩
        have hmem_span : v_fam x ∈ Submodule.span ℝ (Set.range v_fam) :=
          Submodule.subset_span ⟨x, rfl⟩
        have h1 : ψ0 (v_fam x) = ψ_span ⟨v_fam x, hmem_span⟩ :=
          LinearMap.congr_fun hψ0 ⟨v_fam x, hmem_span⟩
        have hrepr : hli.repr ⟨v_fam x, hmem_span⟩ = Finsupp.single x 1 :=
          hli.repr_eq_single x ⟨v_fam x, hmem_span⟩ rfl
        exact h1.trans (by simp [ψ_span, hrepr, f_vals, x])
    refine ⟨ψ0.domRestrict (G.linkageStoichiometricSubspace L), fun u hu v hv hmem ↦ ?_⟩
    simp only [LinearMap.domRestrict_apply]
    have hdecomp : v.1 - u.1 = (v.1 - uL.1) - (u.1 - uL.1) := by abel
    rw [hdecomp, map_sub, hψ0_shift v hv, hψ0_shift u hu]; ring
  choose ψL hψL using hex_psi_L
  let _ : DecidableEq G.LinkageClass := Classical.decEq G.LinkageClass
  let ψ_ds : (⨁ L : G.LinkageClass, G.linkageStoichiometricSubspace L) →ₗ[ℝ] ℝ :=
    DirectSum.toModule ℝ G.LinkageClass ℝ ψL
  let toSum : (⨁ L : G.LinkageClass, G.linkageStoichiometricSubspace L) →ₗ[ℝ] (σ → ℝ) :=
    DirectSum.coeLinearMap G.linkageStoichiometricSubspace
  have hinj_toSum : Function.Injective toSum := hind_all.dfinsupp_lsum_injective
  have hrange_toSum : LinearMap.range toSum = G.stoichiometricSubspace :=
    DirectSum.range_coeLinearMap.trans G.iSup_linkageStoichiometricSubspace_eq
  let e_iso : (⨁ L : G.LinkageClass, G.linkageStoichiometricSubspace L) ≃ₗ[ℝ]
      G.stoichiometricSubspace :=
    LinearEquiv.ofInjective toSum hinj_toSum ≪≫ₗ LinearEquiv.ofEq _ _ hrange_toSum
  let ψ_stoich : G.stoichiometricSubspace →ₗ[ℝ] ℝ := ψ_ds.comp e_iso.symm.toLinearMap
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend ψ_stoich
  let w : σ → ℝ := fun i ↦ φ (Pi.single i 1)
  have hφ_eq_dot : ∀ z : σ → ℝ, φ z = dotProduct w z := by
    intro z
    have hz_decomp : z = ∑ i : σ, z i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hz_decomp]
    rw [map_sum]; simp only [map_smul, smul_eq_mul, dotProduct, w]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hw_edge : ∀ e : G.E, dotProduct w (reactionVec e.1) =
      c ⟨e.1.2, G.target_mem e.1 e.2⟩ - c ⟨e.1.1, G.source_mem e.1 e.2⟩ := by
    intro e
    let u : G.V := ⟨e.1.1, G.source_mem e.1 e.2⟩
    let v : G.V := ⟨e.1.2, G.target_mem e.1 e.2⟩
    let L := G.toLinkageClass u
    have huL : u ∈ L.carrier := rfl
    have hvL : v ∈ L.carrier := Digraph.WCC.mem_carrier_of_adj_left huL e.2
    have hmem_L : reactionVec e.1 ∈ G.linkageStoichiometricSubspace L :=
      Submodule.subset_span ⟨e, huL, hvL, rfl⟩
    have hmem_S : reactionVec e.1 ∈ G.stoichiometricSubspace :=
      G.reactionVec_mem_stoichiometricSubspace e
    have h1 : φ (reactionVec e.1) = ψ_stoich ⟨reactionVec e.1, hmem_S⟩ :=
      LinearMap.congr_fun hφ ⟨reactionVec e.1, hmem_S⟩
    have h2 : e_iso (DirectSum.of (fun L' : G.LinkageClass ↦ G.linkageStoichiometricSubspace L') L
        ⟨reactionVec e.1, hmem_L⟩) = ⟨reactionVec e.1, hmem_S⟩ := by
      ext; simp [e_iso, toSum]
    have h3 : e_iso.symm ⟨reactionVec e.1, hmem_S⟩ =
        DirectSum.of (fun L' : G.LinkageClass ↦ G.linkageStoichiometricSubspace L') L
          ⟨reactionVec e.1, hmem_L⟩ :=
      e_iso.symm_apply_eq.mpr h2.symm
    rw [← hφ_eq_dot, h1]
    change ψ_ds (e_iso.symm ⟨reactionVec e.1, hmem_S⟩) = _
    rw [h3, ← DirectSum.lof_eq_of ℝ]; simp only [ψ_ds, DirectSum.toModule_lof]
    exact hψL L u huL v hvL hmem_L
  refine ⟨w, fun e ↦ ?_, ⟨e₀, ?_⟩⟩
  · rw [hw_edge e]
    by_cases hu : (⟨e.1.1, G.source_mem e.1 e.2⟩ : G.V) ∈ V₁ <;>
      by_cases hv : (⟨e.1.2, G.target_mem e.1 e.2⟩ : G.V) ∈ V₁
    · simp [c, hu, hv]
    · simp [c, hu, hv]
    · exact absurd hv (hno_V₂_to_V₁ e (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩))
    · simp [c, hu, hv]
  · rw [hw_edge e₀]
    have hv₀_not : (⟨e₀.1.2, G.target_mem e₀.1 e₀.2⟩ : G.V) ∉ V₁ :=
      (Finset.mem_sdiff.mp he₀_tgt).2
    simp [c, he₀_src, hv₀_not]

/-- Every deficiency-zero reaction network `G` that is not weakly reversible admits a linear
Lyapunov function `V(x) = ∑ i, w i * x i` for any positive rate vector `k` such that
`V̇(x) < 0` for all `x ∈ ℝ_{>0}^σ`. -/
theorem ReactionNetwork.exists_linear_lyapunov_of_deficiency_zero_of_not_weaklyReversible
    (hδ : G.deficiency = 0) (hnwr : ¬ G.IsWeaklyReversible)
    {k : G.E → ℝ} (hk : G.HasPosRates k) :
    ∃ w : σ → ℝ,
      let V : (σ → ℝ) → ℝ := fun x ↦ ∑ i : σ, w i * x i
      IsLyapunovFunctionOn (G.massActionDrift k) posOrthant V ∧
        IsLyapunovFunctionOn (G.massActionDrift k) nonnegOrthant V ∧
        ∀ x ∈ posOrthant, lieDeriv (G.massActionDrift k) V x < 0 := by
  obtain ⟨w, hw_le, e₀, hw_lt⟩ :=
    G.exists_dotProduct_nonpos_lt_of_deficiency_zero_of_not_weaklyReversible hδ hnwr
  exact ⟨w, G.exists_linear_lyapunov_of_exists_dotProduct_nonpos_lt hw_le hw_lt hk⟩

end DeficiencyZeroLyapunov

/-! ### 3. Absence of Positive Equilibria and Weak Extinction (Theorems 3.15 & 1.2) -/

section DeficiencyZeroExtinction

variable {σ : Type*} [Fintype σ] (G : ReactionNetwork σ)

/-- If `G` has deficiency zero and is not weakly reversible, then for any positive rate constants
`k`, `(G, k)` admits no positive equilibrium (Horn's theorem). -/
theorem ReactionNetwork.not_exists_isPosEquilibrium_of_deficiency_zero_of_not_weaklyReversible
    (hδ : G.deficiency = 0) (hnwr : ¬ G.IsWeaklyReversible)
    {k : G.E → ℝ} (hk : G.HasPosRates k) :
    ¬ ∃ x : σ → ℝ, G.IsPosEquilibrium k x := by
  rintro ⟨x, hx_pos, hdrift0⟩
  obtain ⟨w, _, _, hlt⟩ :=
    G.exists_linear_lyapunov_of_deficiency_zero_of_not_weaklyReversible hδ hnwr hk
  have hneg := hlt x hx_pos
  have hdrift0' : G.massActionDrift k x = 0 := hdrift0
  rw [lieDeriv_def, hdrift0', map_zero] at hneg
  exact lt_irrefl 0 hneg

/-- Let `G` be a deficiency-zero reaction network with `G.HasNatComplexes` that is not weakly
reversible. For any positive rate constants `k`, any initial condition `x₀ ∈ ℝ_{>0}^σ` whose
stoichiometric compatibility class `𝒮_{x₀}` is bounded, and any global forward trajectory `x(t)`
starting at `x₀`, there exists a species `i : σ` such that `liminf_{t → ∞} x_i(t) = 0` and
`x_i(t)` visits `(0, ε)` for arbitrarily large `t`. -/
theorem ReactionNetwork.weak_extinction_of_deficiency_zero_of_not_weaklyReversible_of_trajectory
    (hnat : G.HasNatComplexes) (hδ : G.deficiency = 0) (hnwr : ¬ G.IsWeaklyReversible)
    {k : G.E → ℝ} (hk : G.HasPosRates k) {x₀ : σ → ℝ} (hx₀ : x₀ ∈ posOrthant)
    (hbdd : Bornology.IsBounded (G.stoichiometricCompatibilityClass x₀))
    {x : ℝ → σ → ℝ} (hx : IsGlobalForwardTrajectory (G.massActionDrift k) x₀ x) :
    ∃ i : σ, Filter.liminf (fun t ↦ x t i) atTop = 0 ∧ ∀ ε > 0, ∃ᶠ t in atTop, x t i < ε := by
  classical
  have hx_mem : ∀ t ≥ 0, x t ∈ G.stoichiometricCompatibilityClass x₀ :=
    isForwardInvariant_iff_forall_trajectory.mp
      (G.stoichiometricCompatibilityClass_forwardInvariant hnat (fun e ↦ (hk e).le) x₀)
      x hx.2 (by rw [hx.1]; exact G.mem_stoichiometricCompatibilityClass_self hx₀)
  obtain ⟨w, _, _, hlie_pos⟩ :=
    G.exists_linear_lyapunov_of_deficiency_zero_of_not_weaklyReversible hδ hnwr hk
  let V : (σ → ℝ) → ℝ := fun z ↦ ∑ i : σ, w i * z i
  let L : (σ → ℝ) →L[ℝ] ℝ :=
    ∑ i : σ, w i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) i
  have hVL : V = L := by ext z; simp [V, L, sum_apply, smul_eq_mul]
  have hV_cont : Continuous V := hVL ▸ L.continuous
  have hV_diff : ∀ z, DifferentiableAt ℝ V z := fun z ↦ hVL ▸ L.differentiableAt
  let K : Set (σ → ℝ) := closure (G.stoichiometricCompatibilityClass x₀)
  have hK_compact : IsCompact K := hbdd.isCompact_closure
  have hbdd_traj : Bornology.IsBounded (x '' Ici 0) :=
    hbdd.subset (by rintro _ ⟨t, ht, rfl⟩; exact hx_mem t ht)
  have hnonneg : ∀ t ≥ 0, ∀ i, 0 ≤ x t i := fun t ht i ↦ ((hx_mem t ht).2 i).le
  have hV_anti : AntitoneOn (fun t ↦ V (x t)) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun t ↦ lieDeriv (G.massActionDrift k) V (x t)) (convex_Ici 0)
      (hV_cont.comp_continuousOn hx.2.continuousOn) ?_ ?_
    · intro t ht; rw [interior_Ici] at ht
      exact (hasDerivAt_comp_trajectory (hV_diff (x t)) (hx.hasDerivAt ht)).hasDerivWithinAt
    · intro t ht; rw [interior_Ici] at ht; exact (hlie_pos (x t) (hx_mem t ht.le).2).le
  have hV_bddBelow : BddBelow ((fun t ↦ V (x t)) '' Ici 0) := by
    obtain ⟨B, hB⟩ := (hK_compact.image hV_cont).isBounded.exists_norm_le
    refine ⟨-B, ?_⟩; rintro _ ⟨t, ht, rfl⟩
    have hnorm := hB (V (x t)) ⟨x t, subset_closure (hx_mem t ht), rfl⟩
    rw [Real.norm_eq_abs] at hnorm; linarith [neg_abs_le (V (x t))]
  have hdrift_cont : Continuous (G.massActionDrift k) :=
    G.continuous_massActionDrift_of_hasNatComplexes hnat k
  -- Pick `z ∈ omegaLimitSet x`; if `z ∈ posOrthant`, `V` would drop by a fixed positive amount near
  -- `z` along a sequence `t_m → ∞`, contradicting `hV_bddBelow`.
  obtain ⟨z, hzω⟩ := omegaLimitSet_nonempty_of_isBounded hnonneg hbdd_traj
  have hz_not_pos : ¬ (∀ i, 0 < z i) := by
    intro hz_pos
    have hc_neg : lieDeriv (G.massActionDrift k) V z < 0 := hlie_pos z hz_pos
    let c : ℝ := -(lieDeriv (G.massActionDrift k) V z) / 2
    have hc_pos : 0 < c := half_pos (neg_pos.mpr hc_neg)
    have hcont_lie : Continuous (fun y : σ → ℝ ↦ lieDeriv (G.massActionDrift k) V y) := by
      have heq : (fun y : σ → ℝ ↦ lieDeriv (G.massActionDrift k) V y) =
          fun y ↦ V (G.massActionDrift k y) :=
        funext fun y ↦ lieDeriv_linear w (G.massActionDrift k) y
      rw [heq]; exact hV_cont.comp hdrift_cont
    obtain ⟨δ, hδ_pos, hball_lie⟩ := Metric.continuousAt_iff.mp hcont_lie.continuousAt c hc_pos
    have hball_neg : ∀ y ∈ Metric.ball z δ, lieDeriv (G.massActionDrift k) V y ≤ -c := by
      intro y hy; have hd := hball_lie hy; rw [Real.dist_eq] at hd
      have h1 := (abs_lt.mp hd).2; dsimp [c] at h1 ⊢; linarith
    obtain ⟨M, hM⟩ := (hK_compact.image hdrift_cont).isBounded.exists_norm_le
    let M' : ℝ := max M 1
    have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    let τ : ℝ := (δ / 2) / M'
    have hτ_pos : 0 < τ := div_pos (half_pos hδ_pos) hM'_pos
    rw [mem_omegaLimitSet_iff_exists_seq] at hzω
    obtain ⟨_, t, ht_lim, hconv⟩ := hzω
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (ht_lim.eventually (eventually_ge_atTop (1 : ℝ)))
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hconv (δ / 2) (half_pos hδ_pos)
    obtain ⟨B, hB⟩ := hV_bddBelow
    have hstep_idx : ∀ a : ℕ, max N₀ N₁ ≤ a →
        ∃ b : ℕ, max N₀ N₁ ≤ b ∧ t a + τ ≤ t b ∧ V (x (t b)) ≤ V (x (t a)) - c * τ := by
      intro a ha
      have hta_ge1 : 1 ≤ t a := hN₀ a (le_trans (le_max_left _ _) ha)
      have hta_ball : x (t a) ∈ Metric.ball z (δ / 2) := hN₁ a (le_trans (le_max_right _ _) ha)
      have hstay : ∀ s ∈ Icc (t a) (t a + τ), x s ∈ Metric.ball z δ := by
        intro s hs
        have hlip : ‖x s - x (t a)‖ ≤ M' * |s - t a| := by
          have h1 := (convex_Icc (t a) (t a + τ)).norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun r hr ↦ (hx.hasDerivAt (by linarith [hr.1])).hasDerivWithinAt)
            (fun r hr ↦ (hM (G.massActionDrift k (x r))
              ⟨x r, subset_closure (hx_mem r (by linarith [hr.1])), rfl⟩).trans
                (le_max_left M 1))
            (left_mem_Icc.mpr (by linarith)) hs
          rwa [Real.norm_eq_abs] at h1
        have hdist_s : dist (x s) (x (t a)) ≤ δ / 2 := by
          rw [dist_eq_norm]
          have habs : |s - t a| ≤ τ := by
            rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2]
          calc ‖x s - x (t a)‖ ≤ M' * |s - t a| := hlip
            _ ≤ M' * τ := mul_le_mul_of_nonneg_left habs hM'_pos.le
            _ = δ / 2 := by dsimp [τ]; field_simp [hM'_pos.ne']
        rw [Metric.mem_ball] at hta_ball ⊢; linarith [dist_triangle (x s) (x (t a)) z]
      have hdrop : V (x (t a + τ)) ≤ V (x (t a)) - c * τ := by
        let g : ℝ → ℝ := fun s ↦ V (x s) + c * s
        have hg_anti : AntitoneOn g (Icc (t a) (t a + τ)) := by
          refine antitoneOn_of_hasDerivWithinAt_nonpos
            (f' := fun r ↦ lieDeriv (G.massActionDrift k) V (x r) + c)
            (convex_Icc (t a) (t a + τ)) ?_ ?_ ?_
          · exact ((hV_cont.comp_continuousOn hx.2.continuousOn).mono
              (fun _ hs ↦ Set.mem_Ici.mpr (by linarith [hs.1, hta_ge1]))).add
              (continuous_const.mul continuous_id).continuousOn
          · intro r hr; rw [interior_Icc] at hr
            have hdV : HasDerivAt (fun s ↦ V (x s)) (lieDeriv (G.massActionDrift k) V (x r)) r :=
              hasDerivAt_comp_trajectory (hV_diff (x r)) (hx.hasDerivAt (by linarith [hr.1]))
            have hdc : HasDerivAt (fun s ↦ c * s) c r := by
              simpa using (hasDerivAt_id r).const_mul c
            exact (hdV.add hdc).hasDerivWithinAt
          · intro r hr; rw [interior_Icc] at hr
            linarith [hball_neg (x r) (hstay r (Ioo_subset_Icc_self hr))]
        have hle := hg_anti (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
          (by linarith)
        dsimp [g] at hle; linarith
      obtain ⟨n, hn⟩ := eventually_atTop.mp (ht_lim.eventually (eventually_ge_atTop (t a + τ)))
      let b : ℕ := max a n
      have htb_ge : t a + τ ≤ t b := hn b (le_max_right _ _)
      have hV_mono : V (x (t b)) ≤ V (x (t a + τ)) :=
        hV_anti (show (0 : ℝ) ≤ t a + τ by linarith) (show (0 : ℝ) ≤ t b by linarith) htb_ge
      exact ⟨b, le_trans ha (le_max_left _ _), htb_ge, by linarith⟩
    let m₀ : ℕ := max N₀ N₁
    let idx : ℕ → ℕ := Nat.rec m₀ fun _ prev ↦
      if h : max N₀ N₁ ≤ prev then (hstep_idx prev h).choose else prev
    have hidx : ∀ j : ℕ,
        max N₀ N₁ ≤ idx j ∧ V (x (t (idx j))) ≤ V (x (t m₀)) - (j : ℝ) * (c * τ) := by
      intro j
      induction j with
      | zero => simp [idx, m₀]
      | succ j ih =>
        have hsucc : idx (j + 1) = (hstep_idx (idx j) ih.1).choose := by
          dsimp [idx]; split_ifs with h
          · rfl
          · exact absurd ih.1 h
        rw [hsucc]; have hstep := (hstep_idx (idx j) ih.1).choose_spec
        refine ⟨hstep.1, ?_⟩; push_cast; linarith [ih.2, hstep.2.2]
    obtain ⟨K_nat, hK_nat⟩ := exists_nat_gt ((V (x (t m₀)) - B) / (c * τ))
    have hV_lower : B ≤ V (x (t (idx K_nat))) :=
      hB ⟨t (idx K_nat),
        le_trans zero_le_one (hN₀ (idx K_nat) (le_trans (le_max_left _ _) (hidx K_nat).1)), rfl⟩
    have hV_upper : V (x (t (idx K_nat))) ≤ V (x (t m₀)) - (K_nat : ℝ) * (c * τ) :=
      (hidx K_nat).2
    have hmul : V (x (t m₀)) - B < (K_nat : ℝ) * (c * τ) :=
      (div_lt_iff₀ (mul_pos hc_pos hτ_pos)).mp hK_nat
    have h2 : B ≤ V (x (t m₀)) - (K_nat : ℝ) * (c * τ) := le_trans hV_lower hV_upper
    linarith [le_sub_comm.mp h2]
  push Not at hz_not_pos
  obtain ⟨i, hzi_le⟩ := hz_not_pos
  have hzi_eq : z i = 0 := le_antisymm hzi_le (omegaLimitSet_subset_nonnegOrthant x hzω i)
  have hlim : Filter.liminf (fun t ↦ x t i) atTop = 0 :=
    (liminf_coord_eq_zero_iff_exists_omegaLimitSet_coord_eq_zero hnonneg hbdd_traj i).mpr
      ⟨z, hzω, hzi_eq⟩
  exact ⟨i, hlim, liminf_coord_eq_zero_frequently_lt hnonneg hbdd_traj hlim⟩

/-- If `G` is a deficiency-zero reaction network with `G.HasNatComplexes` (`V ⊂ ℤ_{≥0}^σ`) that is
not weakly reversible, then for any positive rate vector `k` and any `x₀ ∈ ℝ_{>0}^σ` whose
stoichiometric compatibility class `𝒮_{x₀}` is bounded, `(G, k)` exhibits weak extinction. -/
theorem ReactionNetwork.exhibitsWeakExtinction_of_deficiency_zero_of_not_weaklyReversible
    (hnat : G.HasNatComplexes) (hδ : G.deficiency = 0) (hnwr : ¬ G.IsWeaklyReversible)
    {k : G.E → ℝ} (hk : G.HasPosRates k) {x₀ : σ → ℝ} (hx₀ : x₀ ∈ posOrthant)
    (hbdd : Bornology.IsBounded (G.stoichiometricCompatibilityClass x₀)) :
    G.ExhibitsWeakExtinction k := by
  obtain ⟨x, hx, hx_mem, _⟩ :=
    G.existsUnique_globalForward_of_bounded_compatibilityClass hnat
      (fun e ↦ (hk e).le) (G.mem_stoichiometricCompatibilityClass_self hx₀) hbdd
  obtain ⟨i, hliminf, hfreq⟩ :=
    G.weak_extinction_of_deficiency_zero_of_not_weaklyReversible_of_trajectory
      hnat hδ hnwr hk hx₀ hbdd hx
  exact G.exhibitsWeakExtinction_iff.mpr
    ⟨i, G.exhibitsWeakExtinctionIn_iff.mpr
      ⟨x₀, hx₀, x, hx, fun t ht ↦ (hx_mem t ht).2, hliminf, hfreq⟩⟩

/-- Existential-trajectory form of Theorem 1.2: for any initial condition `x₀ ∈ ℝ_{>0}^σ` whose
stoichiometric compatibility class `𝒮_{x₀}` is bounded, the unique global forward trajectory `x(t)`
starting at `x₀` stays in `ℝ_{>0}^σ` for all `t ≥ 0` and exhibits weak extinction in some species
`i : σ`. -/
theorem
    ReactionNetwork.exists_globalForward_weak_extinction_of_deficiency_zero_of_not_weaklyReversible
    (hnat : G.HasNatComplexes) (hδ : G.deficiency = 0) (hnwr : ¬ G.IsWeaklyReversible)
    {k : G.E → ℝ} (hk : G.HasPosRates k) {x₀ : σ → ℝ} (hx₀ : x₀ ∈ posOrthant)
    (hbdd : Bornology.IsBounded (G.stoichiometricCompatibilityClass x₀)) :
    ∃ x : ℝ → σ → ℝ,
      IsGlobalForwardTrajectory (G.massActionDrift k) x₀ x ∧
      (∀ t ≥ 0, ∀ j, 0 < x t j) ∧
      (∃ i : σ, Filter.liminf (fun t ↦ x t i) atTop = 0 ∧ ∀ ε > 0, ∃ᶠ t in atTop, x t i < ε) := by
  obtain ⟨x, hx, hx_mem, _⟩ :=
    G.existsUnique_globalForward_of_bounded_compatibilityClass hnat
      (fun e ↦ (hk e).le) (G.mem_stoichiometricCompatibilityClass_self hx₀) hbdd
  exact ⟨x, hx, fun t ht ↦ (hx_mem t ht).2,
    G.weak_extinction_of_deficiency_zero_of_not_weaklyReversible_of_trajectory
      hnat hδ hnwr hk hx₀ hbdd hx⟩

/-- Non-degenerate witness on the two-species irreversible isomerization network `X₀ → X₁`:
it has integer complexes, deficiency `0` (`|V| = 2`, `ℓ = 1`, `s = 1`), is not weakly reversible,
has bounded compatibility class at `x₀ = (1, 1)`, admits no positive equilibrium for any positive
rates, and exhibits weak extinction at unit rates. -/
theorem deficiencyZero_weakExtinction_witness :
    let G : ReactionNetwork (Fin 2) :=
      { V := ({(![1, 0] : Fin 2 → ℝ), ![0, 1]} : Finset (Fin 2 → ℝ))
        E := ({((![1, 0] : Fin 2 → ℝ), ![0, 1])} : Finset ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
        source_mem := by intro e he; rw [Finset.mem_singleton] at he; subst he; simp
        target_mem := by intro e he; rw [Finset.mem_singleton] at he; subst he; simp
        no_self_loop := by
          intro e he h; rw [Finset.mem_singleton] at he; subst he
          exact absurd (congrFun h 0) (by norm_num)
        no_isolated := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact ⟨(![1, 0], ![0, 1]), by simp, Or.inl rfl⟩
          · exact ⟨(![1, 0], ![0, 1]), by simp, Or.inr rfl⟩ }
    let x₀ : Fin 2 → ℝ := ![1, 1]
    G.HasNatComplexes ∧ G.deficiency = 0 ∧ ¬ G.IsWeaklyReversible ∧
      x₀ ∈ posOrthant ∧ Bornology.IsBounded (G.stoichiometricCompatibilityClass x₀) ∧
      (∀ k' : G.E → ℝ, G.HasPosRates k' → ¬ ∃ x : Fin 2 → ℝ, G.IsPosEquilibrium k' x) ∧
      G.ExhibitsWeakExtinction (fun _ ↦ 1) := by
  intro G x₀
  have hnat : G.HasNatComplexes := by
    intro y hy i; simp only [G, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> fin_cases i <;> first
      | exact ⟨0, Nat.cast_zero.symm⟩ | exact ⟨1, Nat.cast_one.symm⟩
  have hne : (![1, 0] : Fin 2 → ℝ) ≠ ![0, 1] := fun h ↦ by have := congrFun h 0; norm_num at this
  have hcard : G.V.card = 2 := by simp [G, hne]
  have hlink : G.linkageClassCount = 1 := by
    have : Finite G.LinkageClass := Finite.of_surjective _ G.toDigraph.toWCC_surjective
    let v₀ : G.V := ⟨![1, 0], by simp [G]⟩; let v₁ : G.V := ⟨![0, 1], by simp [G]⟩
    have hadj01 : G.toDigraph.Adj v₀ v₁ := by simp [G, v₀, v₁]
    have hsub : Subsingleton G.LinkageClass := ⟨fun W₁ W₂ ↦ by
      obtain ⟨u, rfl⟩ := G.toDigraph.toWCC_surjective W₁
      obtain ⟨v, rfl⟩ := G.toDigraph.toWCC_surjective W₂
      have hall : ∀ w : G.V, G.toDigraph.toWCC w = G.toDigraph.toWCC v₀ := fun w ↦ by
        rcases Finset.mem_insert.mp w.2 with hw | hw
        · exact congrArg _ (Subtype.ext hw)
        · rw [Finset.mem_singleton] at hw
          exact (Subtype.ext hw : w = v₁) ▸ (Digraph.toWCC_eq_of_adj hadj01).symm
      exact (hall u).trans (hall v).symm⟩
    have : Nonempty G.LinkageClass := ⟨G.toLinkageClass v₀⟩
    rw [ReactionNetwork.linkageClassCount_def]; exact Nat.card_unique
  have hvec : ReactionNetwork.reactionVec ((![1, 0] : Fin 2 → ℝ), ![0, 1]) = ![-1, 1] := by
    ext i; fin_cases i <;> norm_num [ReactionNetwork.reactionVec_apply]
  have hspan : G.stoichiometricSubspace =
      Submodule.span ℝ ({(![-1, 1] : Fin 2 → ℝ)} : Set (Fin 2 → ℝ)) := by
    apply le_antisymm
    · rw [ReactionNetwork.stoichiometricSubspace_def, Submodule.span_le]
      rintro _ ⟨⟨e, he⟩, rfl⟩; dsimp only; rw [Finset.mem_singleton] at he; subst he
      rw [hvec]; exact Submodule.subset_span rfl
    · rw [Submodule.span_le, Set.singleton_subset_iff, ← hvec]
      exact G.reactionVec_mem_stoichiometricSubspace ⟨(![1, 0], ![0, 1]), by simp [G]⟩
  have hdim : G.stoichiometricDim = 1 := by
    rw [ReactionNetwork.stoichiometricDim_def, hspan]
    refine finrank_span_singleton fun h0 ↦ by have := congrFun h0 0; norm_num at this
  have hδ : G.deficiency = 0 := by rw [ReactionNetwork.deficiency_def, hcard, hlink, hdim]
  have hnwr : ¬ G.IsWeaklyReversible := by
    intro hwr
    let v₀ : G.V := ⟨![1, 0], by simp [G]⟩; let v₁ : G.V := ⟨![0, 1], by simp [G]⟩
    have hret := (ReactionNetwork.isWeaklyReversible_iff_forall_adj G).mp
      hwr v₀ v₁ (by simp [G, v₀, v₁])
    rcases ReflTransGen.cases_head hret with hv | ⟨w, hw, _⟩
    · exact absurd (congrFun (congrArg Subtype.val hv) 0) (by norm_num [v₀, v₁])
    · simp only [ReactionNetwork.toDigraph_adj_iff, G, Finset.mem_singleton, v₁] at hw
      exact absurd (congrFun (congrArg Prod.fst hw) 0) (by norm_num)
  have hx₀ : x₀ ∈ posOrthant := fun i ↦ by fin_cases i <;> norm_num [x₀]
  have hbdd : Bornology.IsBounded (G.stoichiometricCompatibilityClass x₀) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨2, fun x hx ↦ ?_⟩
    have hsub : x - x₀ ∈ Submodule.span ℝ ({(![-1, 1] : Fin 2 → ℝ)} : Set (Fin 2 → ℝ)) := by
      simpa only [← hspan] using hx.1
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hsub
    have h0 : x 0 - x₀ 0 = -c := by have := congrFun hc.symm 0; simpa using this
    have h1 : x 1 - x₀ 1 = c := by have := congrFun hc.symm 1; simpa using this
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]; intro i
    rw [Real.norm_eq_abs, abs_of_pos (hx.2 i)]
    fin_cases i <;> dsimp [x₀] at h0 h1 ⊢ <;> linarith [hx.2 0, hx.2 1]
  exact ⟨hnat, hδ, hnwr, hx₀, hbdd,
    fun k' hk' ↦ G.not_exists_isPosEquilibrium_of_deficiency_zero_of_not_weaklyReversible
      hδ hnwr hk',
    G.exhibitsWeakExtinction_of_deficiency_zero_of_not_weaklyReversible
      hnat hδ hnwr (fun _ ↦ zero_lt_one) hx₀ hbdd⟩

/-- **Sharpness of `G.HasNatComplexes` (Definition 2.3(b)) in Theorem 1.2**: on the two-species
deficiency-zero, non-weakly-reversible network `(1/2) X₀ → X₁` (`V = {(1/2, 0), (0, 1)}`), every
stoichiometric compatibility class `𝒮_{x₀}` is bounded, yet `¬ G.HasNatComplexes` and along
any positive trajectory `√(x₀(t))' = -1/4`, forcing `x₀(t)` out of `ℝ_{>0}²` in finite time
`t = 4 √(x₀(0))`. Hence neither `G.ExhibitsWeakExtinction (fun _ ↦ 1)` nor global positive
weak-extinction trajectories exist without `G.HasNatComplexes`. -/
theorem deficiencyZero_nonNat_counterexample :
    let G : ReactionNetwork (Fin 2) :=
      { V := ({(![1 / 2, 0] : Fin 2 → ℝ), ![0, 1]} : Finset (Fin 2 → ℝ))
        E := ({((![1 / 2, 0] : Fin 2 → ℝ), ![0, 1])} : Finset ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
        source_mem := by intro e he; rw [Finset.mem_singleton] at he; subst he; simp
        target_mem := by intro e he; rw [Finset.mem_singleton] at he; subst he; simp
        no_self_loop := by
          intro e he h; rw [Finset.mem_singleton] at he; subst he
          exact absurd (congrFun h 0) (by norm_num)
        no_isolated := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact ⟨(![1 / 2, 0], ![0, 1]), by simp, Or.inl rfl⟩
          · exact ⟨(![1 / 2, 0], ![0, 1]), by simp, Or.inr rfl⟩ }
    ¬ G.HasNatComplexes ∧ G.deficiency = 0 ∧ ¬ G.IsWeaklyReversible ∧
      (∀ x₀ ∈ posOrthant, Bornology.IsBounded (G.stoichiometricCompatibilityClass x₀)) ∧
      ¬ G.ExhibitsWeakExtinction (fun _ ↦ 1) := by
  intro G
  have hnot_nat : ¬ G.HasNatComplexes := by
    intro hnat
    obtain ⟨n, hn⟩ := hnat (![1 / 2, 0] : Fin 2 → ℝ) (by simp [G]) 0
    simp only [Matrix.cons_val_zero] at hn
    have hlt0 : (0 : ℝ) < n := by linarith
    have h1 : 1 ≤ n := by exact_mod_cast (by linarith : (0 : ℝ) < n)
    have hle1 : (1 : ℝ) ≤ n := by exact_mod_cast h1
    linarith
  have hne : (![1 / 2, 0] : Fin 2 → ℝ) ≠ ![0, 1] := fun h ↦ by
    have := congrFun h 0; norm_num at this
  have hcard : G.V.card = 2 := by simp [G]
  have hlink : G.linkageClassCount = 1 := by
    have : Finite G.LinkageClass := Finite.of_surjective _ G.toDigraph.toWCC_surjective
    let v₀ : G.V := ⟨![1 / 2, 0], by simp [G]⟩
    let v₁ : G.V := ⟨![0, 1], by simp [G]⟩
    have hadj01 : G.toDigraph.Adj v₀ v₁ := by simp [G, v₀, v₁]
    have hsub : Subsingleton G.LinkageClass := ⟨fun W₁ W₂ ↦ by
      obtain ⟨u, rfl⟩ := G.toDigraph.toWCC_surjective W₁
      obtain ⟨v, rfl⟩ := G.toDigraph.toWCC_surjective W₂
      have hall : ∀ w : G.V, G.toDigraph.toWCC w = G.toDigraph.toWCC v₀ := fun w ↦ by
        rcases Finset.mem_insert.mp w.2 with hw | hw
        · exact congrArg _ (Subtype.ext hw)
        · rw [Finset.mem_singleton] at hw
          exact (Subtype.ext hw : w = v₁) ▸ (Digraph.toWCC_eq_of_adj hadj01).symm
      exact (hall u).trans (hall v).symm⟩
    have : Nonempty G.LinkageClass := ⟨G.toLinkageClass v₀⟩
    rw [ReactionNetwork.linkageClassCount_def]; exact Nat.card_unique
  have hvec : ReactionNetwork.reactionVec ((![1 / 2, 0] : Fin 2 → ℝ), ![0, 1]) =
      ![-1 / 2, 1] := by
    ext i; fin_cases i <;> norm_num [ReactionNetwork.reactionVec_apply]
  have hspan : G.stoichiometricSubspace =
      Submodule.span ℝ ({(![-1 / 2, 1] : Fin 2 → ℝ)} : Set (Fin 2 → ℝ)) := by
    apply le_antisymm
    · rw [ReactionNetwork.stoichiometricSubspace_def, Submodule.span_le]
      rintro _ ⟨⟨e, he⟩, rfl⟩; dsimp only; rw [Finset.mem_singleton] at he; subst he
      rw [hvec]; exact Submodule.subset_span rfl
    · rw [Submodule.span_le, Set.singleton_subset_iff, ← hvec]
      exact G.reactionVec_mem_stoichiometricSubspace ⟨(![1 / 2, 0], ![0, 1]), by simp [G]⟩
  have hdim : G.stoichiometricDim = 1 := by
    rw [ReactionNetwork.stoichiometricDim_def, hspan]
    refine finrank_span_singleton fun h0 ↦ by have := congrFun h0 0; norm_num at this
  have hδ : G.deficiency = 0 := by rw [ReactionNetwork.deficiency_def, hcard, hlink, hdim]
  have hnwr : ¬ G.IsWeaklyReversible := by
    intro hwr
    let v₀ : G.V := ⟨![1 / 2, 0], by simp [G]⟩
    let v₁ : G.V := ⟨![0, 1], by simp [G]⟩
    have hret := (ReactionNetwork.isWeaklyReversible_iff_forall_adj G).mp
      hwr v₀ v₁ (by simp [G, v₀, v₁])
    rcases ReflTransGen.cases_head hret with hv | ⟨w, hw, _⟩
    · exact absurd (congrFun (congrArg Subtype.val hv) 0) (by norm_num [v₀, v₁])
    · simp only [ReactionNetwork.toDigraph_adj_iff, G, Finset.mem_singleton, v₁] at hw
      exact absurd (congrFun (congrArg Prod.fst hw) 0) (by norm_num)
  have hbdd : ∀ x₀ ∈ posOrthant, Bornology.IsBounded (G.stoichiometricCompatibilityClass x₀) := by
    intro x₀ hx₀
    refine isBounded_iff_forall_norm_le.mpr ⟨2 * x₀ 0 + x₀ 1, fun x hx ↦ ?_⟩
    have hsub : x - x₀ ∈ Submodule.span ℝ ({(![-1 / 2, 1] : Fin 2 → ℝ)} : Set (Fin 2 → ℝ)) := by
      simpa only [← hspan] using hx.1
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hsub
    have h0 : x 0 - x₀ 0 = c * (-1 / 2) := by
      have := congrFun hc.symm 0; simpa using this
    have h1 : x 1 - x₀ 1 = c := by
      have := congrFun hc.symm 1; simpa using this
    have hinv : 2 * x 0 + x 1 = 2 * x₀ 0 + x₀ 1 := by linarith
    rw [pi_norm_le_iff_of_nonneg (by linarith [hx₀ 0, hx₀ 1])]; intro i
    rw [Real.norm_eq_abs, abs_of_pos (hx.2 i)]
    fin_cases i <;> simp <;> linarith [hx.2 0, hx.2 1]
  refine ⟨hnot_nat, hδ, hnwr, hbdd, ?_⟩
  intro hweak
  obtain ⟨i, hi⟩ := G.exhibitsWeakExtinction_iff.mp hweak
  obtain ⟨x₀, hx₀, x, hx, hx_pos, _, _⟩ := G.exhibitsWeakExtinctionIn_iff.mp hi
  let T : ℝ := 4 * Real.sqrt (x 0 0) + 1
  have hT_pos : 0 < T := by positivity
  let u : ℝ → ℝ := fun t ↦ Real.sqrt (x t 0)
  have hu_cont : ContinuousOn u (Icc 0 T) :=
    Real.continuous_sqrt.comp_continuousOn
      ((continuous_apply 0).comp_continuousOn (hx.2.continuousOn.mono Icc_subset_Ici_self))
  have hu_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt u (-1 / 4) t := by
    intro t ht
    have hxt_deriv : HasDerivAt (fun s ↦ x s 0) (G.massActionDrift (fun _ ↦ 1) (x t) 0) t := by
      simpa [Function.comp_def] using (HasFDerivAt.comp t
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
        (hx.hasDerivAt ht.1)).hasDerivAt
    have hdrift : G.massActionDrift (fun _ ↦ 1) (x t) 0 =
        -(1 / 2) * Real.sqrt (x t 0) := by
      rw [ReactionNetwork.massActionDrift_apply]
      change (∑ e ∈ G.E.attach,
        (1 : ℝ) * ReactionNetwork.complexPower (x t) e.1.1 * (e.1.2 0 - e.1.1 0)) = _
      rw [Finset.sum_attach G.E (fun e : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        (1 : ℝ) * ReactionNetwork.complexPower (x t) e.1 * (e.2 0 - e.1 0))]
      simp only [G, Finset.sum_singleton, one_mul, ReactionNetwork.complexPower_def,
        Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.rpow_zero, mul_one,
        zero_sub]
      rw [← Real.sqrt_eq_rpow (x t 0)]
      ring
    rw [hdrift] at hxt_deriv
    have hpos0 : x t 0 ≠ 0 := (hx_pos t ht.1.le 0).ne'
    have hsq_pos : 0 < Real.sqrt (x t 0) := Real.sqrt_pos.mpr (hx_pos t ht.1.le 0)
    refine ((Real.hasDerivAt_sqrt hpos0).comp t hxt_deriv).congr_deriv ?_
    field_simp [hsq_pos.ne']
    ring
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope u (fun _ ↦ -1 / 4) hT_pos hu_cont hu_deriv
  have huT_eq : u T = u 0 - T / 4 := by
    have hdiv : (u T - u 0) / T = -1 / 4 := by simpa [sub_zero] using hc.symm
    have hmul := (div_eq_iff hT_pos.ne').mp hdiv
    linarith
  have hneg : u T < 0 := by dsimp [T] at huT_eq; linarith
  exact (Real.sqrt_nonneg (x T 0)).not_gt hneg

end DeficiencyZeroExtinction

end Papers.arxiv_2601_08801
