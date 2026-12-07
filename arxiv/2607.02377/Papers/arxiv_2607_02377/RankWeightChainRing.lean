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

public import PaperLib.RingTheory.QuasiFrobenius.BilinearDuality
public import PaperLib.RingTheory.QuasiFrobenius.ChainRing
public import Papers.arxiv_2607_02377.GaloisDuality
public import Papers.arxiv_2607_02377.RankWeightPIR
public import Papers.arxiv_2607_02377.RingPreliminaries
import Mathlib.Tactic

/-!
# Generalized Rank Weight Duality and MRD-Type Families Over Chain Rings (`arXiv:2607.02377v4`)

Formalization of the one-sided left chain ring counterexample to Proposition 4.6, together with
Subsections 4.2--4.7 of Jianhua Zheng, Yang Xu, Yidan Chen, Haibin Kan, and Guangyue Han,
*Generalized Rank Weight and Extended Generalized Poset Weight Defined For Codes Over Rings:
A Galois Connection Approach* (`arXiv:2607.02377v4`), proved under standard Lean axioms.

Over a two-sided chain ring $R$ (`Ring.IsChainRing R`), a nondegenerate $(R, R)$-bilinear pairing
$f : P \times Q \to R$ between finitely generated free modules $P$ (left $R$-module) and $Q$
(right $R$-module), and a finite index set $\Omega$, the coordinatewise sum pairing
`Ring.piPairing Ω f` induces right and left dual operations `rankDualRight` ($A^\perp$) and
`rankDualLeft` (${}^\perp B$). For any free code $C \le_R P^\Omega$, we establish the Wei-type
duality theorem for rank profiles and generalized rank weights, derive duality characterizations
and explicit generalized rank weight hierarchies for MRD, QMRD, dually QMRD, NMRD, $i$-MRD, and
$(h, r)$-evasive codes, deduce the scattered rank lower bound for arbitrary (not necessarily free)
$(h, h)$-evasive submodules $D \le_R P^\Omega$ via two-sided chain-ring free hulls, and exhibit a
concrete non-field MRD code over $\mathbb{Z} / 4\mathbb{Z}$ (`ZMod 4`) jointly witnessing the
hypotheses and conclusions of the duality theory.

## Main declarations

- **One-sided left chain ring counterexample**:
  `skewDual_counterexample_rankProfile_free`,
  `exists_leftChainRing_counterexample_rankProfile_free`.
- **Coordinatewise bilinear duals and Wei-type duality**:
  `rankDualRight`, `rankDualLeft`, `instModuleFreeRankDualRight`, `spanFinrank_rankDualRight`,
  `rankProfile_rankDualRight`, `weiSetA_inter_weiSetB_genRankWeight`,
  `weiSetA_union_weiSetB_genRankWeight`.
- **MRD, QMRD, and dually QMRD duality**:
  `mul_minRankWeight_dual_sub_one_le`, `card_mul_minRankWeight_dual_sub_one_le`,
  `isMRDCode_rankDualRight_iff`, `minRankWeight_add_dual_le`, `isMRDCode_iff_add_eq_and_dual`,
  `IsDuallyQMRDCode`, `isQMRDCode_rankDualRight_iff`, `isDuallyQMRDCode_iff_minRankWeight_add`,
  `isMRDCode_or_isDuallyQMRDCode_tfae`, `genRankWeight_and_dual_of_isMRDCode_or_isDuallyQMRDCode`.
- **NMRD, $i$-MRD, and evasive rank-metric codes**:
  `isNMRDCode_iff_dvd_and_add_eq`, `genRankWeight_of_minRankWeight_add_eq_m`,
  `genRankWeight_and_dual_of_isNMRDCode`, `isIMRDCode_iff_le_dual_genRankWeight`,
  `dual_genRankWeight_bounds_and_isIMRDCode_ceil_iff`, `isLeast_isIMRDCode_of_two_le`,
  `isEvasiveRankCode_iff_le_dual_genRankWeight`,
  `isEvasiveRankCode_self_iff_le_dual_minRankWeight`,
  `mul_add_one_le_spanFinrank_of_isEvasiveRankCode_self`,
  `dual_minRankWeight_eq_of_isEvasiveRankCode_self`,
  `scattered_bound_of_isEvasiveRankCode_self`.
- **Concrete non-field chain-ring MRD witness**:
  `zmod4Pair`, `zmod4MRDMap`, `zmod4MRDCode`, `zmod4MRDCode_witness`.

## Source correspondence

- Subsection 4.1, Proposition 4.6 counterexample (lines 1134--1138):
  `skewDual_counterexample_rankProfile_free`,
  `exists_leftChainRing_counterexample_rankProfile_free`.
- Subsection 4.2, setup and Theorem 4.2 (lines 1150--1188):
  `rankDualRight`, `rankDualLeft`, `instModuleFreeRankDualRight`, `spanFinrank_rankDualRight`,
  `rankProfile_rankDualRight`, `weiSetA_inter_weiSetB_genRankWeight`,
  `weiSetA_union_weiSetB_genRankWeight`.
- Subsection 4.3, Lemma 4.2 and Theorem 4.3 (lines 1191--1226):
  `mul_minRankWeight_dual_sub_one_le`, `card_mul_minRankWeight_dual_sub_one_le`,
  `isMRDCode_rankDualRight_iff`, `minRankWeight_add_dual_le`, `isMRDCode_iff_add_eq_and_dual`.
- Subsection 4.4, dually QMRD definition, Theorem 4.4, Propositions 4.7--4.8 (lines 1228--1281):
  `IsDuallyQMRDCode`, `isQMRDCode_rankDualRight_iff`, `isDuallyQMRDCode_iff_minRankWeight_add`,
  `isMRDCode_or_isDuallyQMRDCode_tfae`, `genRankWeight_and_dual_of_isMRDCode_or_isDuallyQMRDCode`.
- Subsection 4.5, Theorem 4.5 (lines 1285--1320):
  `isNMRDCode_iff_dvd_and_add_eq`, `genRankWeight_of_minRankWeight_add_eq_m`,
  `genRankWeight_and_dual_of_isNMRDCode`.
- Subsection 4.6, Theorem 4.6 (lines 1323--1343):
  `isIMRDCode_iff_le_dual_genRankWeight`, `dual_genRankWeight_bounds_and_isIMRDCode_ceil_iff`,
  `isLeast_isIMRDCode_of_two_le`.
- Subsection 4.7, Theorems 4.7--4.8 and Corollary 4.3 (lines 1347--1388):
  `isEvasiveRankCode_iff_le_dual_genRankWeight`,
  `isEvasiveRankCode_self_iff_le_dual_minRankWeight`,
  `mul_add_one_le_spanFinrank_of_isEvasiveRankCode_self`,
  `dual_minRankWeight_eq_of_isEvasiveRankCode_self`,
  `scattered_bound_of_isEvasiveRankCode_self`.

## Formalization Notes

- In Subsection 4.1 (lines 1134--1138), Proposition 4.6 of `arXiv:2607.02377v4` assumes only that
  $R$ is a left chain ring (`Ring.IsLeftChainRing R`) and $M$ is a finitely generated free left
  $R$-module, claiming both that $\psi(l)$ is attained over free left $R$-submodules $V \le_R M$
  of rank $l$ and that every code $C \le_R M^\Omega$ embeds into a free code $E \le_R M^\Omega$ of
  the same generator rank. Its proof invokes the rank-preserving free-hull assertion of Lemma 2.4,
  which requires $R$ to be a two-sided chain ring (`Ring.IsChainRing R`, established in
  `RankWeightPIR.lean` via `rankProfile_eq_sSup_free` and
  `exists_free_hull_eq_genRankWeight_and_rankProfile`). Over the infinite noncommutative left
  chain ring $R_0 = \mathrm{SkewDual}\,\mathrm{SkewFieldCounterexample}\,\mathrm{skewEndo}$,
  `skewDual_counterexample_rankProfile_free` and
  `exists_leftChainRing_counterexample_rankProfile_free` disprove both assertions simultaneously:
  for $M_0 = \mathrm{Fin}\,2 \to R_0$, $\Omega_0 = \mathrm{Fin}\,1$, and
  $C_0 = B^{\Omega_0}$ with $B = R_0 \cdot ((0, 1), (0, \mathrm{skewElem}))$, one has
  $\mathrm{rank}_{R_0}(C_0) = 1$ and $\psi(1) = 1$, yet $C_0 \cap V^{\Omega_0} = \{0\}$ for every
  free submodule $V \le_{R_0} M_0$ of rank $1$, and $C_0$ admits no rank-$1$ free hull in
  $M_0^{\Omega_0}$.
-/

public section

namespace Papers.arxiv_2607_02377

universe u v w

/-! ### 1. Counterexample to the one-sided left chain ring free-profile claim -/

section LeftChainCounterexample

private abbrev SkewChainRing : Type :=
  SkewDual SkewFieldCounterexample skewEndo

private theorem spanFinrank_skewChainRing_self :
    (⊤ : Submodule SkewChainRing SkewChainRing).spanFinrank = 1 := by
  let e : SkewChainRing ≃ₗ[SkewChainRing] (Fin 1 → SkewChainRing) :=
    (LinearEquiv.funUnique (Fin 1) SkewChainRing SkewChainRing).symm
  rw [Submodule.spanFinrank_top_eq_of_linearEquiv e]
  exact SkewDual.spanFinrank_fin_pi_top skewEndo 1

/-- Explicit counterexample over the left chain ring
`R₀ = SkewDual SkewFieldCounterexample skewEndo` with `M₀ = Fin 2 → R₀`, `Ω₀ = Fin 1`, and
`C₀ = piConstSubmodule (Fin 1) (Submodule.span R₀ {![⟨0, 1⟩, ⟨0, skewElem⟩]})`:
`C₀` has generator rank `1` and `rankProfile C₀ 1 = 1`, yet the family of rank-`1` free
submodules `V ≤ M₀` is nonempty and every such `V` satisfies
`C₀ ⊓ piConstSubmodule (Fin 1) V = ⊥` (so the free-submodule supremum equals `0 ≠ 1`), and `C₀`
admits no free super-submodule of generator rank `1`. -/
theorem skewDual_counterexample_rankProfile_free :
    let R₀ := SkewDual SkewFieldCounterexample skewEndo
    let M₀ := Fin 2 → R₀
    let B : Submodule R₀ M₀ :=
      Submodule.span R₀ {![(⟨0, 1⟩ : R₀), (⟨0, skewElem⟩ : R₀)]}
    let C₀ : Submodule R₀ (Fin 1 → M₀) := piConstSubmodule (Fin 1) B
    C₀.spanFinrank = 1 ∧
      rankProfile C₀ 1 = 1 ∧
      {((C₀ ⊓ piConstSubmodule (Fin 1) V).spanFinrank : ℤ) |
        (V : Submodule R₀ M₀) (_ : Module.Free R₀ V) (_ : (V.spanFinrank : ℤ) = 1)}.Nonempty ∧
      (∀ V : Submodule R₀ M₀, Module.Free R₀ V → (V.spanFinrank : ℤ) = 1 →
        C₀ ⊓ piConstSubmodule (Fin 1) V = ⊥) ∧
      sSup {((C₀ ⊓ piConstSubmodule (Fin 1) V).spanFinrank : ℤ) |
        (V : Submodule R₀ M₀) (_ : Module.Free R₀ V) (_ : (V.spanFinrank : ℤ) = 1)} ≠
          rankProfile C₀ 1 ∧
      ¬ ∃ E : Submodule R₀ (Fin 1 → M₀),
        Module.Free R₀ E ∧ C₀ ≤ E ∧ E.spanFinrank = C₀.spanFinrank := by
  dsimp only
  let R₀ := SkewChainRing
  let M₀ := Fin 2 → R₀
  let B : Submodule R₀ M₀ :=
    Submodule.span R₀ {![(⟨0, 1⟩ : R₀), (⟨0, skewElem⟩ : R₀)]}
  let C₀ : Submodule R₀ (Fin 1 → M₀) := piConstSubmodule (Fin 1) B
  obtain ⟨hB1, hB_no_hull⟩ :=
    SkewDual.not_exists_free_hull_of_not_mem_range skewEndo skewElem_not_mem_range_skewEndo
  have hB1_int : (B.spanFinrank : ℤ) = 1 := by exact_mod_cast hB1
  let e₁ : (Fin 1 → M₀) ≃ₗ[R₀] M₀ := LinearEquiv.funUnique (Fin 1) R₀ M₀
  have hC₀_map : C₀.map e₁.toLinearMap = B := by
    ext x
    simp only [Submodule.mem_map, C₀, mem_piConstSubmodule, e₁,
      LinearEquiv.coe_coe, LinearEquiv.funUnique_apply]
    exact ⟨fun ⟨α, hα, hαx⟩ ↦ hαx ▸ hα 0, fun hx ↦ ⟨fun _ ↦ x, fun _ ↦ hx, rfl⟩⟩
  have hC₀_rank : C₀.spanFinrank = 1 := by
    rw [← Submodule.spanFinrank_map_eq_of_injective e₁.toLinearMap e₁.injective, hC₀_map]
    exact hB1
  have hm2 : (⊤ : Submodule R₀ M₀).spanFinrank = 2 :=
    SkewDual.spanFinrank_fin_pi_top skewEndo 2
  have h1_mem : (1 : ℤ) ∈ Set.Icc 0 ((⊤ : Submodule R₀ M₀).spanFinrank : ℤ) := by
    rw [hm2]; exact ⟨by omega, by omega⟩
  have hprof1 : rankProfile C₀ 1 = 1 := by
    have hgreat := isGreatest_rankProfile C₀ h1_mem
    have hle : rankProfile C₀ 1 ≤ 1 := by
      rcases hgreat.1 with ⟨U, _, hUeq⟩
      have hsub : (C₀ ⊓ piConstSubmodule (Fin 1) U).spanFinrank ≤ C₀.spanFinrank :=
        Submodule.spanFinrank_mono inf_le_left
      omega
    have hge : 1 ≤ rankProfile C₀ 1 := by
      have hBB : C₀ ⊓ piConstSubmodule (Fin 1) B = C₀ := inf_idem C₀
      have hmem := hgreat.2 ⟨B, hB1_int, rfl⟩
      rw [hBB, hC₀_rank] at hmem
      exact hmem
    omega
  let ι₀ : R₀ →ₗ[R₀] M₀ :=
    { toFun := fun r ↦ ![r, 0]
      map_add' := fun a b ↦ funext fun i ↦ by fin_cases i <;> simp [M₀, Pi.add_apply]
      map_smul' := fun c a ↦ funext fun i ↦ by fin_cases i <;> simp [M₀, Pi.smul_apply] }
  have hι₀_inj : Function.Injective ι₀ := fun a b hab ↦ congr_fun hab 0
  let V₀ : Submodule R₀ M₀ := LinearMap.range ι₀
  have hV₀_free : Module.Free R₀ V₀ :=
    Module.Free.of_equiv (LinearEquiv.ofInjective ι₀ hι₀_inj)
  have hV₀_rank : (V₀.spanFinrank : ℤ) = 1 := by
    have h1 : V₀.spanFinrank = 1 := by
      rw [← Submodule.spanFinrank_top V₀,
        Submodule.spanFinrank_top_eq_of_linearEquiv (LinearEquiv.ofInjective ι₀ hι₀_inj).symm]
      exact spanFinrank_skewChainRing_self
    exact_mod_cast h1
  have hinf_bot : ∀ V : Submodule R₀ M₀, Module.Free R₀ V → (V.spanFinrank : ℤ) = 1 →
      C₀ ⊓ piConstSubmodule (Fin 1) V = ⊥ := by
    intro V hVf hV1
    have : Module.Free R₀ V := hVf
    have hBV : B ⊓ V = ⊥ :=
      SkewDual.inf_eq_bot_of_free_rank_one skewEndo skewElem_not_mem_range_skewEndo V (by omega)
    rw [Submodule.eq_bot_iff]
    intro α ⟨hαC, hαV⟩
    refine funext fun i ↦ ?_
    have hi : α i ∈ B ⊓ V := ⟨mem_piConstSubmodule.mp hαC i, mem_piConstSubmodule.mp hαV i⟩
    rwa [hBV, Submodule.mem_bot] at hi
  let SF : Set ℤ := {((C₀ ⊓ piConstSubmodule (Fin 1) V).spanFinrank : ℤ) |
    (V : Submodule R₀ M₀) (_ : Module.Free R₀ V) (_ : (V.spanFinrank : ℤ) = 1)}
  have hSF_eq : SF = {0} := by
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨V₀, hV₀_free, hV₀_rank, ?_⟩, ?_⟩
    · rw [hinf_bot V₀ hV₀_free hV₀_rank, Submodule.spanFinrank_bot, Nat.cast_zero]
    · rintro _ ⟨V, hVf, hV1, rfl⟩
      rw [hinf_bot V hVf hV1, Submodule.spanFinrank_bot, Nat.cast_zero]
  have hSF_ne : SF.Nonempty := by rw [hSF_eq]; exact Set.singleton_nonempty 0
  have hsSup_ne : sSup SF ≠ rankProfile C₀ 1 := by
    rw [hSF_eq, csSup_singleton, hprof1]; omega
  have hno_E : ¬ ∃ E : Submodule R₀ (Fin 1 → M₀),
      Module.Free R₀ E ∧ C₀ ≤ E ∧ E.spanFinrank = C₀.spanFinrank := by
    rintro ⟨E, hE_free, hCE, hE_rank⟩
    have : Module.Free R₀ E := hE_free
    let H : Submodule R₀ M₀ := E.map e₁.toLinearMap
    have hH_free : Module.Free R₀ H := Module.Free.of_equiv (e₁.submoduleMap E)
    have hBH : B ≤ H := hC₀_map ▸ Submodule.map_mono hCE
    have hH_rank : H.spanFinrank = 1 := by
      dsimp [H]
      rw [Submodule.spanFinrank_map_eq_of_injective e₁.toLinearMap e₁.injective, hE_rank,
        hC₀_rank]
    exact hB_no_hull ⟨H, hH_free, hBH, hH_rank⟩
  exact ⟨hC₀_rank, hprof1, hSF_ne, hinf_bot, hsSup_ne, hno_E⟩

/-- Existential packaging of `skewDual_counterexample_rankProfile_free`: there exist a left chain
ring `R`, a finitely generated free left `R`-module `M`, a nonempty finite index set `Ω`, and a
code `C ≤ Ω → M` of generator rank `1` for which both the free-submodule rank-profile formula at
`l = 1` and the rank-preserving free-hull existence fail. -/
theorem exists_leftChainRing_counterexample_rankProfile_free :
    ∃ (R : Type) (_ : Ring R) (M : Type) (_ : AddCommGroup M) (_ : Module R M)
      (Ω : Type) (_ : Fintype Ω),
      Ring.IsLeftChainRing R ∧ Module.Free R M ∧ Module.Finite R M ∧ Nonempty Ω ∧
      (1 : ℤ) ∈ Set.Icc 0 ((⊤ : Submodule R M).spanFinrank : ℤ) ∧
      ∃ C : Submodule R (Ω → M),
        C.spanFinrank = 1 ∧
        rankProfile C 1 = 1 ∧
        {((C ⊓ piConstSubmodule Ω V).spanFinrank : ℤ) |
          (V : Submodule R M) (_ : Module.Free R V) (_ : (V.spanFinrank : ℤ) = 1)}.Nonempty ∧
        (∀ V : Submodule R M, Module.Free R V → (V.spanFinrank : ℤ) = 1 →
          C ⊓ piConstSubmodule Ω V = ⊥) ∧
        sSup {((C ⊓ piConstSubmodule Ω V).spanFinrank : ℤ) |
          (V : Submodule R M) (_ : Module.Free R V) (_ : (V.spanFinrank : ℤ) = 1)} ≠
            rankProfile C 1 ∧
        ¬ ∃ E : Submodule R (Ω → M),
          Module.Free R E ∧ C ≤ E ∧ E.spanFinrank = C.spanFinrank := by
  let R₀ := SkewDual SkewFieldCounterexample skewEndo
  let M₀ := Fin 2 → R₀
  let B : Submodule R₀ M₀ :=
    Submodule.span R₀ {![(⟨0, 1⟩ : R₀), (⟨0, skewElem⟩ : R₀)]}
  have hm2 : (⊤ : Submodule R₀ M₀).spanFinrank = 2 :=
    SkewDual.spanFinrank_fin_pi_top skewEndo 2
  refine ⟨R₀, inferInstance, M₀, inferInstance, inferInstance, Fin 1, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, ?_,
    piConstSubmodule (Fin 1) B, skewDual_counterexample_rankProfile_free⟩
  rw [hm2]; exact ⟨by omega, by omega⟩

end LeftChainCounterexample

/-! ### 2. Coordinatewise bilinear duals and Wei-type duality over chain rings -/

section RankDualDefs

variable {R : Type u} {P : Type v} {Q : Type w}
  [Ring R] [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module Rᵐᵒᵖ Q]
  {f : P → Q → R}

/-- The right dual code $A^\perp \le_{R^{\mathrm{op}}} Q^\Omega$ of $A \le_R P^\Omega$ with
respect to the coordinatewise bilinear pairing $\langle \alpha, \beta \rangle =
\sum_{i \in \Omega} f(\alpha_i, \beta_i)$. -/
def rankDualRight (Ω : Type*) [Fintype Ω] (hf : Ring.IsNondegeneratePairing R f)
    (A : Submodule R (Ω → P)) : Submodule Rᵐᵒᵖ (Ω → Q) :=
  Ring.rightOrthogonal (hf.piPairing (Ω := Ω)).isBilinearPairing (A : Set (Ω → P))

theorem rankDualRight_def (Ω : Type*) [Fintype Ω] (hf : Ring.IsNondegeneratePairing R f)
    (A : Submodule R (Ω → P)) :
    rankDualRight Ω hf A =
      Ring.rightOrthogonal (hf.piPairing (Ω := Ω)).isBilinearPairing (A : Set (Ω → P)) := by rfl

@[simp, grind =]
theorem mem_rankDualRight {Ω : Type*} [Fintype Ω] (hf : Ring.IsNondegeneratePairing R f)
    {A : Submodule R (Ω → P)} {β : Ω → Q} :
    β ∈ rankDualRight Ω hf A ↔ ∀ α ∈ A, ∑ i : Ω, f (α i) (β i) = 0 := by
  rw [rankDualRight_def, Ring.mem_rightOrthogonal]
  simp [Ring.piPairing_apply]

@[simp]
theorem rankDualRight_bot (Ω : Type*) [Fintype Ω] (hf : Ring.IsNondegeneratePairing R f) :
    rankDualRight Ω hf ⊥ = ⊤ := by
  rw [rankDualRight_def]
  exact Ring.rightOrthogonal_bot (hf.piPairing (Ω := Ω)).isBilinearPairing

@[simp]
theorem rankDualRight_top (Ω : Type*) [Fintype Ω] (hf : Ring.IsNondegeneratePairing R f) :
    rankDualRight Ω hf ⊤ = ⊥ := by
  rw [rankDualRight_def]
  exact (hf.piPairing (Ω := Ω)).rightOrthogonal_top

/-- The left dual code ${}^\perp B \le_R P^\Omega$ of $B \le_{R^{\mathrm{op}}} Q^\Omega$ with
respect to the coordinatewise bilinear pairing $\langle \alpha, \beta \rangle =
\sum_{i \in \Omega} f(\alpha_i, \beta_i)$. -/
def rankDualLeft (Ω : Type*) [Fintype Ω] (hf : Ring.IsNondegeneratePairing R f)
    (B : Submodule Rᵐᵒᵖ (Ω → Q)) : Submodule R (Ω → P) :=
  Ring.leftOrthogonal (hf.piPairing (Ω := Ω)).isBilinearPairing (B : Set (Ω → Q))

theorem rankDualLeft_def (Ω : Type*) [Fintype Ω] (hf : Ring.IsNondegeneratePairing R f)
    (B : Submodule Rᵐᵒᵖ (Ω → Q)) :
    rankDualLeft Ω hf B =
      Ring.leftOrthogonal (hf.piPairing (Ω := Ω)).isBilinearPairing (B : Set (Ω → Q)) := by rfl

@[simp, grind =]
theorem mem_rankDualLeft {Ω : Type*} [Fintype Ω] (hf : Ring.IsNondegeneratePairing R f)
    {B : Submodule Rᵐᵒᵖ (Ω → Q)} {α : Ω → P} :
    α ∈ rankDualLeft Ω hf B ↔ ∀ β ∈ B, ∑ i : Ω, f (α i) (β i) = 0 := by
  rw [rankDualLeft_def, Ring.mem_leftOrthogonal]
  simp [Ring.piPairing_apply]

@[simp]
theorem rankDualLeft_bot (Ω : Type*) [Fintype Ω] (hf : Ring.IsNondegeneratePairing R f) :
    rankDualLeft Ω hf ⊥ = ⊤ := by
  rw [rankDualLeft_def]
  exact Ring.leftOrthogonal_bot (hf.piPairing (Ω := Ω)).isBilinearPairing

@[simp]
theorem rankDualLeft_top (Ω : Type*) [Fintype Ω] (hf : Ring.IsNondegeneratePairing R f) :
    rankDualLeft Ω hf ⊤ = ⊥ := by
  rw [rankDualLeft_def]
  exact (hf.piPairing (Ω := Ω)).leftOrthogonal_top

/-- The left dual of a constant product submodule $W^\Omega$ equals $({}^\ddagger W)^\Omega$. -/
theorem rankDualLeft_piConstSubmodule (Ω : Type*) [Fintype Ω]
    (hf : Ring.IsNondegeneratePairing R f) (W : Submodule Rᵐᵒᵖ Q) :
    rankDualLeft Ω hf (piConstSubmodule Ω W) =
      piConstSubmodule Ω (Ring.leftOrthogonal hf.isBilinearPairing (W : Set Q)) := by
  rw [rankDualLeft_def, piConstSubmodule_def, piConstSubmodule_def]
  exact Ring.leftOrthogonal_piPairing hf.isBilinearPairing (fun _ : Ω ↦ W)

/-- The right dual of a constant product submodule $V^\Omega$ equals $(V^\ddagger)^\Omega$. -/
theorem rankDualRight_piConstSubmodule (Ω : Type*) [Fintype Ω]
    (hf : Ring.IsNondegeneratePairing R f) (V : Submodule R P) :
    rankDualRight Ω hf (piConstSubmodule Ω V) =
      piConstSubmodule Ω (Ring.rightOrthogonal hf.isBilinearPairing (V : Set P)) := by
  rw [rankDualRight_def, piConstSubmodule_def, piConstSubmodule_def]
  exact Ring.rightOrthogonal_piPairing hf.isBilinearPairing (fun _ : Ω ↦ V)

/-- A code $C \le_R P^\Omega$ is **dually QMRD** if both $C$ and its right dual $C^\perp$ are
quasi-MRD. -/
def IsDuallyQMRDCode (Ω : Type*) [Fintype Ω] (hf : Ring.IsNondegeneratePairing R f)
    (C : Submodule R (Ω → P)) : Prop :=
  IsQMRDCode Ω C ∧ IsQMRDCode Ω (rankDualRight Ω hf C)

theorem isDuallyQMRDCode_def (Ω : Type*) [Fintype Ω] (hf : Ring.IsNondegeneratePairing R f)
    (C : Submodule R (Ω → P)) :
    IsDuallyQMRDCode Ω hf C = (IsQMRDCode Ω C ∧ IsQMRDCode Ω (rankDualRight Ω hf C)) := by rfl

@[simp, grind =]
theorem isDuallyQMRDCode_iff {Ω : Type*} [Fintype Ω] {hf : Ring.IsNondegeneratePairing R f}
    {C : Submodule R (Ω → P)} :
    IsDuallyQMRDCode Ω hf C ↔ IsQMRDCode Ω C ∧ IsQMRDCode Ω (rankDualRight Ω hf C) := Iff.rfl

end RankDualDefs

section PiFreeHelpers

private theorem moduleFree_op_self (S : Type*) [Ring S] : Module.Free Sᵐᵒᵖ S :=
  Module.Free.of_equiv (MulOpposite.opLinearEquiv Sᵐᵒᵖ).symm

private def piConstSubmoduleEquiv (Ω : Type*) {S : Type*} {M : Type*} [Semiring S]
    [AddCommMonoid M] [Module S M] (W : Submodule S M) :
    piConstSubmodule Ω W ≃ₗ[S] (Ω → W) where
  toFun α i := ⟨α.1 i, mem_piConstSubmodule.mp α.2 i⟩
  invFun β := ⟨fun i ↦ (β i).1, mem_piConstSubmodule.mpr fun i ↦ (β i).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private theorem moduleFree_piConstSubmodule (Ω : Type*) [Finite Ω] {S : Type*} {M : Type*}
    [Ring S] [AddCommGroup M] [Module S M] (W : Submodule S M) [Module.Free S W] :
    Module.Free S (piConstSubmodule Ω W) :=
  Module.Free.of_equiv (piConstSubmoduleEquiv Ω W).symm

private theorem spanFinrank_pi_top_of_isChainRing {S : Type*} {M : Type*} {Ω : Type*}
    [Ring S] [Ring.IsChainRing S] [AddCommGroup M] [Module S M] [Module.Free S M]
    [Module.Finite S M] [Fintype Ω] :
    (⊤ : Submodule S (Ω → M)).spanFinrank =
      (⊤ : Submodule S M).spanFinrank * Fintype.card Ω := by
  classical
  by_cases hnt : Nontrivial S
  · have hM_len : IsFiniteLength S M :=
      isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
    obtain ⟨r, ⟨eM⟩⟩ := Module.exists_fin_pi_linearEquiv_of_projective M hM_len
    have hr : (⊤ : Submodule S M).spanFinrank = r := by
      rw [Submodule.spanFinrank_top_eq_of_linearEquiv eM]
      exact Submodule.spanFinrank_fin_pi_of_isChainRing r
    let e1 : (Ω → M) ≃ₗ[S] (Ω → Fin r → S) := LinearEquiv.piCongrRight fun _ ↦ eM
    let e2 : (Ω → Fin r → S) ≃ₗ[S] (Ω × Fin r → S) :=
      (LinearEquiv.curry S S Ω (Fin r)).symm
    let e3 : (Ω × Fin r → S) ≃ₗ[S] (Fin (Fintype.card (Ω × Fin r)) → S) :=
      LinearEquiv.piCongrLeft S (fun _ ↦ S) (Fintype.equivFin (Ω × Fin r))
    rw [Submodule.spanFinrank_top_eq_of_linearEquiv (e1.trans (e2.trans e3)),
      Submodule.spanFinrank_fin_pi_of_isChainRing, Fintype.card_prod, Fintype.card_fin, hr,
      Nat.mul_comm]
  · have : Subsingleton S := not_nontrivial_iff_subsingleton.mp hnt
    have : Subsingleton M := Module.subsingleton S M
    have : Subsingleton (Ω → M) := Module.subsingleton S (Ω → M)
    simp [Submodule.spanFinrank_subsingleton]

private theorem spanFinrank_piConstSubmodule_of_free {S : Type*} {M : Type*} {Ω : Type*}
    [Ring S] [Ring.IsChainRing S] [AddCommGroup M] [Module S M] [Module.Finite S M] [Fintype Ω]
    (W : Submodule S M) [Module.Free S W] :
    (piConstSubmodule Ω W).spanFinrank = W.spanFinrank * Fintype.card Ω := by
  have : Module.Finite S W := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian W)
  rw [← Submodule.spanFinrank_top (piConstSubmodule Ω W),
    Submodule.spanFinrank_top_eq_of_linearEquiv (piConstSubmoduleEquiv Ω W),
    spanFinrank_pi_top_of_isChainRing, Submodule.spanFinrank_top]

private theorem one_le_spanFinrank_of_bot_lt {S : Type*} {M : Type*} [Ring S] [IsNoetherianRing S]
    [AddCommGroup M] [Module S M] [Module.Finite S M] {C : Submodule S M} (hC_bot : ⊥ < C) :
    1 ≤ (C.spanFinrank : ℤ) := by
  have h0 : C.spanFinrank ≠ 0 := fun hz ↦
    hC_bot.ne' ((Submodule.spanFinrank_eq_zero_iff_eq_bot (IsNoetherian.noetherian C)).mp hz)
  omega

private theorem ceil_nat_div_eq_sub_one_div_add_one {k n : ℕ} (hn : (0 : ℤ) < (n : ℤ)) :
    ⌈(k : ℚ) / (n : ℚ)⌉ = ((k : ℤ) - 1) / (n : ℤ) + 1 := by
  have h1 := ceil_div_eq_add_sub_one_div (k : ℤ) hn
  simp only [Int.cast_natCast] at h1
  have heq : (k : ℤ) + (n : ℤ) - 1 = ((k : ℤ) - 1) + (n : ℤ) * 1 := by ring
  rw [h1, heq, Int.add_mul_ediv_left ((k : ℤ) - 1) 1 (by omega)]

private theorem imrd_rank_bounds {R P Ω : Type*} [Ring R] [AddCommGroup P] [Module R P]
    [Fintype Ω] {C : Submodule R (Ω → P)} (hk1 : 1 ≤ C.spanFinrank)
    (hkm : C.spanFinrank ≤ Fintype.card Ω * ((⊤ : Submodule R P).spanFinrank - 1)) :
    C ≠ ⊥ ∧ (0 : ℤ) < (Fintype.card Ω : ℤ) ∧
      (C.spanFinrank : ℤ) ≤
        (Fintype.card Ω : ℤ) * (((⊤ : Submodule R P).spanFinrank : ℤ) - 1) := by
  have hC_ne : C ≠ ⊥ := fun hbot ↦ by rw [hbot, Submodule.spanFinrank_bot] at hk1; omega
  have hm_pos : 1 ≤ (⊤ : Submodule R P).spanFinrank := by
    by_contra hm0
    have h0 : (⊤ : Submodule R P).spanFinrank = 0 := by omega
    rw [h0] at hkm; omega
  have hn_pos : (0 : ℤ) < (Fintype.card Ω : ℤ) := by
    by_contra hn0
    have h0 : Fintype.card Ω = 0 := by omega
    rw [h0, Nat.zero_mul] at hkm; omega
  have hcast : ((Fintype.card Ω * ((⊤ : Submodule R P).spanFinrank - 1) : ℕ) : ℤ) =
      (Fintype.card Ω : ℤ) * (((⊤ : Submodule R P).spanFinrank : ℤ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub hm_pos]; rfl
  exact ⟨hC_ne, hn_pos, hcast ▸ Int.ofNat_le.mpr hkm⟩

end PiFreeHelpers

section WeiDualityChainRing

variable {R : Type u} {P : Type v} {Q : Type w} {Ω : Type*}
  [Ring R] [Ring.IsChainRing R]
  [AddCommGroup P] [Module R P] [Module.Finite R P]
  [AddCommGroup Q] [Module Rᵐᵒᵖ Q] [Module.Finite Rᵐᵒᵖ Q]
  [Fintype Ω] {f : P → Q → R}

/-- Over a two-sided chain ring $R$, double-orthogonal closure ${}^\perp(A^\perp) = A$ holds on
$P^\Omega$. -/
@[simp]
theorem rankDualLeft_rankDualRight (hf : Ring.IsNondegeneratePairing R f)
    (A : Submodule R (Ω → P)) :
    rankDualLeft Ω hf (rankDualRight Ω hf A) = A := by
  have hPΩ : IsFiniteLength R (Ω → P) :=
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
  have hQΩ : IsFiniteLength Rᵐᵒᵖ (Ω → Q) :=
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
  rw [rankDualLeft_def, rankDualRight_def]
  exact Ring.leftOrthogonal_rightOrthogonal (hf.piPairing (Ω := Ω)) hPΩ hQΩ A

/-- Over a two-sided chain ring $R$, double-orthogonal closure $({}^\perp B)^\perp = B$ holds on
$Q^\Omega$. -/
@[simp]
theorem rankDualRight_rankDualLeft (hf : Ring.IsNondegeneratePairing R f)
    (B : Submodule Rᵐᵒᵖ (Ω → Q)) :
    rankDualRight Ω hf (rankDualLeft Ω hf B) = B := by
  have hPΩ : IsFiniteLength R (Ω → P) :=
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
  have hQΩ : IsFiniteLength Rᵐᵒᵖ (Ω → Q) :=
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
  rw [rankDualRight_def, rankDualLeft_def]
  exact Ring.rightOrthogonal_leftOrthogonal (hf.piPairing (Ω := Ω)) hPΩ hQΩ B

private theorem rankDualRight_ne_bot_of_lt_top (hf : Ring.IsNondegeneratePairing R f)
    {C : Submodule R (Ω → P)} (hC_top : C < ⊤) :
    rankDualRight Ω hf C ≠ ⊥ := by
  intro hbot
  have htop : C = ⊤ := by
    rw [← rankDualLeft_rankDualRight hf C, hbot, rankDualLeft_bot]
  exact hC_top.ne htop

variable [Module.Free Rᵐᵒᵖ Q]

/-- Over a two-sided chain ring $R$, the right dual $C^\perp$ of any free code
$C \le_R P^\Omega$ is a free right $R$-module (`Module.Free Rᵐᵒᵖ`). -/
instance instModuleFreeRankDualRight (hf : Ring.IsNondegeneratePairing R f)
    (C : Submodule R (Ω → P)) [Module.Free R C] :
    Module.Free Rᵐᵒᵖ (rankDualRight Ω hf C) := by
  rw [rankDualRight_def]
  exact moduleFree_rightOrthogonal (hf.piPairing (Ω := Ω)) C

variable [Module.Free R P]

/-- Over a two-sided chain ring $R$, the generator rank of the right dual $C^\perp$ of a free
code $C \le_R P^\Omega$ equals $\mathrm{rank}_R(P) \cdot |\Omega| - \mathrm{rank}_R(C)$. -/
theorem spanFinrank_rankDualRight (hf : Ring.IsNondegeneratePairing R f)
    (C : Submodule R (Ω → P)) [Module.Free R C] :
    (rankDualRight Ω hf C).spanFinrank =
      (⊤ : Submodule R P).spanFinrank * Fintype.card Ω - C.spanFinrank := by
  rw [rankDualRight_def, spanFinrank_rightOrthogonal (hf.piPairing (Ω := Ω)) C,
    spanFinrank_pi_top_of_isChainRing]

/-- Wei-type rank-profile duality over a two-sided chain ring: for any free code
$C \le_R P^\Omega$ and any $l \in [0, \mathrm{rank}_R(P)]$, the $l$-th rank profile $\eta(l)$ of
$C^\perp$ satisfies $\eta(l) = \psi(m - l) + |\Omega| l - \mathrm{rank}_R(C)$. -/
theorem rankProfile_rankDualRight (hf : Ring.IsNondegeneratePairing R f)
    (C : Submodule R (Ω → P)) [Module.Free R C] {l : ℤ}
    (hl : l ∈ Set.Icc 0 ((⊤ : Submodule R P).spanFinrank : ℤ)) :
    rankProfile (rankDualRight Ω hf C) l =
      rankProfile C (((⊤ : Submodule R P).spanFinrank : ℤ) - l) +
        (Fintype.card Ω : ℤ) * l - (C.spanFinrank : ℤ) := by
  have hmPQ : (⊤ : Submodule R P).spanFinrank = (⊤ : Submodule Rᵐᵒᵖ Q).spanFinrank :=
    spanFinrank_top_eq_of_isNondegeneratePairing hf
  have hlQ : l ∈ Set.Icc 0 ((⊤ : Submodule Rᵐᵒᵖ Q).spanFinrank : ℤ) := hmPQ ▸ hl
  rcases hl with ⟨hl0, hlm⟩
  have hml : ((⊤ : Submodule R P).spanFinrank : ℤ) - l ∈
      Set.Icc 0 ((⊤ : Submodule R P).spanFinrank : ℤ) := ⟨by omega, by omega⟩
  have hgreatQ := isGreatest_rankProfile (rankDualRight Ω hf C) hlQ
  have hgreatP := isGreatest_rankProfile C hml
  have hP_len : IsFiniteLength R P :=
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
  have hQ_len : IsFiniteLength Rᵐᵒᵖ Q :=
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨U₁, hU₁l, hU₁eq⟩ := hgreatQ.1
    obtain ⟨W₁, hW₁free, hU₁W₁, hW₁rank, _⟩ := Submodule.exists_free_hull_of_isChainRing U₁
    have : Module.Free Rᵐᵒᵖ W₁ := hW₁free
    have : Module.Free Rᵐᵒᵖ (piConstSubmodule Ω W₁) := moduleFree_piConstSubmodule Ω W₁
    have hmono : rankDualRight Ω hf C ⊓ piConstSubmodule Ω U₁ ≤
        rankDualRight Ω hf C ⊓ piConstSubmodule Ω W₁ :=
      inf_le_inf_left _ (piConstSubmodule_mono hU₁W₁)
    have hle1 : rankProfile (rankDualRight Ω hf C) l ≤
        ((rankDualRight Ω hf C ⊓ piConstSubmodule Ω W₁).spanFinrank : ℤ) :=
      hU₁eq ▸ Int.ofNat_le.mpr (Submodule.spanFinrank_mono hmono)
    let V₁ : Submodule R P := Ring.leftOrthogonal hf.isBilinearPairing (W₁ : Set Q)
    have hV₁_rank : V₁.spanFinrank = (⊤ : Submodule R P).spanFinrank - W₁.spanFinrank := by
      rw [hmPQ]; exact spanFinrank_leftOrthogonal hf W₁
    have hbal := spanFinrank_inf_leftOrthogonal_sub (hf.piPairing (Ω := Ω)) C
      (piConstSubmodule Ω W₁)
    rw [← rankDualLeft_def Ω hf, ← rankDualRight_def Ω hf, rankDualLeft_piConstSubmodule,
      spanFinrank_piConstSubmodule_of_free W₁] at hbal
    have hle2 : ((C ⊓ piConstSubmodule Ω V₁).spanFinrank : ℤ) ≤
        rankProfile C (((⊤ : Submodule R P).spanFinrank : ℤ) - l) :=
      hgreatP.2 ⟨V₁, by omega, rfl⟩
    have hW₁l : (W₁.spanFinrank : ℤ) = l := by omega
    have hmul : ((W₁.spanFinrank * Fintype.card Ω : ℕ) : ℤ) = (Fintype.card Ω : ℤ) * l := by
      rw [Nat.cast_mul, hW₁l, mul_comm]
    linarith
  · obtain ⟨U₀, hU₀ml, hU₀eq⟩ := hgreatP.1
    obtain ⟨V₀, hV₀free, hU₀V₀, hV₀rank, _⟩ := Submodule.exists_free_hull_of_isChainRing U₀
    have : Module.Free R V₀ := hV₀free
    have hmono : C ⊓ piConstSubmodule Ω U₀ ≤ C ⊓ piConstSubmodule Ω V₀ :=
      inf_le_inf_left C (piConstSubmodule_mono hU₀V₀)
    have hle1 : rankProfile C (((⊤ : Submodule R P).spanFinrank : ℤ) - l) ≤
        ((C ⊓ piConstSubmodule Ω V₀).spanFinrank : ℤ) :=
      hU₀eq ▸ Int.ofNat_le.mpr (Submodule.spanFinrank_mono hmono)
    let W₀ : Submodule Rᵐᵒᵖ Q := Ring.rightOrthogonal hf.isBilinearPairing (V₀ : Set P)
    have : Module.Free Rᵐᵒᵖ W₀ := moduleFree_rightOrthogonal hf V₀
    have hW₀_rank : W₀.spanFinrank = (⊤ : Submodule R P).spanFinrank - V₀.spanFinrank :=
      spanFinrank_rightOrthogonal hf V₀
    have hW₀_perp : Ring.leftOrthogonal hf.isBilinearPairing (W₀ : Set Q) = V₀ :=
      Ring.leftOrthogonal_rightOrthogonal hf hP_len hQ_len V₀
    have : Module.Free Rᵐᵒᵖ (piConstSubmodule Ω W₀) := moduleFree_piConstSubmodule Ω W₀
    have hbal := spanFinrank_inf_leftOrthogonal_sub (hf.piPairing (Ω := Ω)) C
      (piConstSubmodule Ω W₀)
    rw [← rankDualLeft_def Ω hf, ← rankDualRight_def Ω hf, rankDualLeft_piConstSubmodule,
      hW₀_perp, spanFinrank_piConstSubmodule_of_free W₀] at hbal
    have hW₀l : (W₀.spanFinrank : ℤ) = l := by omega
    have hle2 : ((rankDualRight Ω hf C ⊓ piConstSubmodule Ω W₀).spanFinrank : ℤ) ≤
        rankProfile (rankDualRight Ω hf C) l :=
      hgreatQ.2 ⟨W₀, hW₀l, rfl⟩
    have hmul : ((W₀.spanFinrank * Fintype.card Ω : ℕ) : ℤ) = (Fintype.card Ω : ℤ) * l := by
      rw [Nat.cast_mul, hW₀l, mul_comm]
    linarith

private theorem spanFinrank_rankDualRight_int (hf : Ring.IsNondegeneratePairing R f)
    (C : Submodule R (Ω → P)) [Module.Free R C] :
    ((rankDualRight Ω hf C).spanFinrank : ℤ) =
      (Fintype.card Ω : ℤ) * ((⊤ : Submodule R P).spanFinrank : ℤ) - (C.spanFinrank : ℤ) := by
  have hle : C.spanFinrank ≤ (⊤ : Submodule R P).spanFinrank * Fintype.card Ω := by
    rw [← spanFinrank_pi_top_of_isChainRing]
    exact Submodule.spanFinrank_le_top C
  rw [spanFinrank_rankDualRight hf C, Nat.cast_sub hle, Nat.cast_mul, mul_comm]

private theorem isIntGaloisConnection_dual_genRankWeight (hf : Ring.IsNondegeneratePairing R f)
    (C : Submodule R (Ω → P)) [Module.Free R C] :
    IsIntGaloisConnection
      (Set.Icc 0 ((Fintype.card Ω : ℤ) * ((⊤ : Submodule R P).spanFinrank : ℤ) -
        (C.spanFinrank : ℤ)))
      (Set.Icc 0 ((⊤ : Submodule R P).spanFinrank : ℤ))
      (genRankWeight (rankDualRight Ω hf C))
      (dualProfile ((⊤ : Submodule R P).spanFinrank : ℤ) (Fintype.card Ω : ℤ)
        (C.spanFinrank : ℤ) (rankProfile C)) := by
  have hgal := isIntGaloisConnection_genRankWeight (rankDualRight Ω hf C)
  rw [spanFinrank_rankDualRight_int hf C,
    ← spanFinrank_top_eq_of_isNondegeneratePairing hf] at hgal
  have heq : ∀ l ∈ Set.Icc 0 ((⊤ : Submodule R P).spanFinrank : ℤ),
      rankProfile (rankDualRight Ω hf C) l =
        dualProfile ((⊤ : Submodule R P).spanFinrank : ℤ) (Fintype.card Ω : ℤ)
          (C.spanFinrank : ℤ) (rankProfile C) l := fun l hl ↦ by
    rw [dualProfile_apply]
    exact rankProfile_rankDualRight hf C hl
  refine isIntGaloisConnection_iff.mpr
    ⟨hgal.mapsTo_left, fun l hl ↦ heq l hl ▸ hgal.mapsTo_right hl, fun a ha l hl ↦ ?_⟩
  rw [← heq l hl]
  exact hgal.le_iff_le ha hl

/-- Disjointness part of the Wei-type generalized rank weight partition over a chain ring:
for every $\gamma \in \mathbb{Z}$, $\mathcal{G}_\gamma \cap \mathcal{H}_\gamma = \emptyset$. -/
theorem weiSetA_inter_weiSetB_genRankWeight [Nonempty Ω] (hf : Ring.IsNondegeneratePairing R f)
    (C : Submodule R (Ω → P)) [Module.Free R C] (γ : ℤ) :
    weiSetA (C.spanFinrank : ℤ) (Fintype.card Ω : ℤ) (genRankWeight C) γ ∩
      weiSetB (C.spanFinrank : ℤ) ((⊤ : Submodule R P).spanFinrank : ℤ) (Fintype.card Ω : ℤ)
        (genRankWeight (rankDualRight Ω hf C)) γ = ∅ :=
  weiSetA_inter_weiSetB_eq_empty (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_pos.mpr Fintype.card_pos) (isIntGaloisConnection_genRankWeight C)
    (rankProfile_zero C) (rankProfile_step_le_card C)
    (isIntGaloisConnection_dual_genRankWeight hf C) γ

/-- Exhaustion part of the Wei-type generalized rank weight partition over a chain ring:
for every $\gamma \in \mathbb{Z}$, $\mathcal{G}_\gamma \cup \mathcal{H}_\gamma = [1, m]$. -/
theorem weiSetA_union_weiSetB_genRankWeight [Nonempty Ω] (hf : Ring.IsNondegeneratePairing R f)
    (C : Submodule R (Ω → P)) [Module.Free R C] (γ : ℤ) :
    weiSetA (C.spanFinrank : ℤ) (Fintype.card Ω : ℤ) (genRankWeight C) γ ∪
      weiSetB (C.spanFinrank : ℤ) ((⊤ : Submodule R P).spanFinrank : ℤ) (Fintype.card Ω : ℤ)
        (genRankWeight (rankDualRight Ω hf C)) γ =
      Set.Icc 1 ((⊤ : Submodule R P).spanFinrank : ℤ) :=
  weiSetA_union_weiSetB_eq_Icc (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_pos.mpr Fintype.card_pos) (isIntGaloisConnection_genRankWeight C)
    (rankProfile_zero C) (rankProfile_step_le_card C)
    (isIntGaloisConnection_dual_genRankWeight hf C) γ

/-! ### 3. Duality of MRD codes over chain rings -/

private theorem bounds_of_lt_top (hf : Ring.IsNondegeneratePairing R f)
    {C : Submodule R (Ω → P)} [Module.Free R C] (hC_top : C < ⊤) :
    (C.spanFinrank : ℤ) ≤
        (Fintype.card Ω : ℤ) * ((⊤ : Submodule R P).spanFinrank : ℤ) - 1 ∧
      1 ≤ ((⊤ : Submodule R P).spanFinrank : ℤ) ∧
      0 < (Fintype.card Ω : ℤ) := by
  have hne := rankDualRight_ne_bot_of_lt_top hf hC_top
  obtain ⟨β, _, hβ0⟩ := (Submodule.ne_bot_iff _).mp hne
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hβ0
  have hD0 : (rankDualRight Ω hf C).spanFinrank ≠ 0 := fun hz ↦
    hne ((Submodule.spanFinrank_eq_zero_iff_eq_bot (IsNoetherian.noetherian _)).mp hz)
  have hQ_ne : (⊤ : Submodule Rᵐᵒᵖ Q) ≠ ⊥ := fun hbot ↦
    hi₀ ((Submodule.eq_bot_iff _).mp hbot (β i₀) Submodule.mem_top)
  have hQ0 : (⊤ : Submodule Rᵐᵒᵖ Q).spanFinrank ≠ 0 := fun hz ↦
    hQ_ne ((Submodule.spanFinrank_eq_zero_iff_eq_bot Module.Finite.fg_top).mp hz)
  have hmPQ := spanFinrank_top_eq_of_isNondegeneratePairing hf
  have hD_int := spanFinrank_rankDualRight_int hf C
  have hcard : 0 < Fintype.card Ω := @Fintype.card_pos Ω _ ⟨i₀⟩
  exact ⟨by omega, by omega, Nat.cast_pos.mpr hcard⟩

/-- Coordinate-puncturing dual Singleton bound $m(e - 1) \le k$ for a proper free code
$C \subsetneq P^\Omega$, where $e$ is the minimal rank weight of $C^\perp$. -/
theorem mul_minRankWeight_dual_sub_one_le (hf : Ring.IsNondegeneratePairing R f)
    {C : Submodule R (Ω → P)} [Module.Free R C] (hC_top : C < ⊤) :
    ((⊤ : Submodule R P).spanFinrank : ℤ) *
      (minRankWeight (rankDualRight Ω hf C) - 1) ≤ (C.spanFinrank : ℤ) := by
  have hne := rankDualRight_ne_bot_of_lt_top hf hC_top
  have hpi := spanFinrank_le_pi_sub_minRankWeight hne
  have hbd := hpi.1.trans hpi.2
  rw [spanFinrank_rankDualRight_int hf C,
    ← spanFinrank_top_eq_of_isNondegeneratePairing hf] at hbd
  linarith

/-- Module-rank dual Singleton bound $|\Omega|(e - 1) \le k$ for a proper free code
$C \subsetneq P^\Omega$, where $e$ is the minimal rank weight of $C^\perp$. -/
theorem card_mul_minRankWeight_dual_sub_one_le (hf : Ring.IsNondegeneratePairing R f)
    {C : Submodule R (Ω → P)} [Module.Free R C] (hC_top : C < ⊤) :
    (Fintype.card Ω : ℤ) *
      (minRankWeight (rankDualRight Ω hf C) - 1) ≤ (C.spanFinrank : ℤ) := by
  have hne := rankDualRight_ne_bot_of_lt_top hf hC_top
  have hbd := spanFinrank_le_card_mul_sub_minRankWeight hne
  rw [spanFinrank_rankDualRight_int hf C,
    ← spanFinrank_top_eq_of_isNondegeneratePairing hf] at hbd
  linarith

/-- For a proper free code $C \subsetneq P^\Omega$, its right dual $C^\perp$ is MRD if and only if
$\mathrm{rank}_R(C) = |\Omega|(e - 1)$. -/
theorem isMRDCode_rankDualRight_iff (hf : Ring.IsNondegeneratePairing R f)
    {C : Submodule R (Ω → P)} [Module.Free R C] (hC_top : C < ⊤) :
    IsMRDCode Ω (rankDualRight Ω hf C) ↔
      (C.spanFinrank : ℤ) =
        (Fintype.card Ω : ℤ) * (minRankWeight (rankDualRight Ω hf C) - 1) := by
  have hne := rankDualRight_ne_bot_of_lt_top hf hC_top
  rw [isMRDCode_iff, spanFinrank_rankDualRight_int hf C,
    ← spanFinrank_top_eq_of_isNondegeneratePairing hf]
  exact ⟨fun ⟨_, heq⟩ ↦ by linarith, fun heq ↦ ⟨hne, by linarith⟩⟩

/-- Dual minimal-rank-weight sum bound $d + e \le m + 2$ for a nontrivial proper free code
$\{0\} \subsetneq C \subsetneq P^\Omega$. -/
theorem minRankWeight_add_dual_le (hf : Ring.IsNondegeneratePairing R f)
    {C : Submodule R (Ω → P)} [Module.Free R C] (hC_bot : ⊥ < C) (hC_top : C < ⊤) :
    minRankWeight C + minRankWeight (rankDualRight Ω hf C) ≤
      ((⊤ : Submodule R P).spanFinrank : ℤ) + 2 := by
  obtain ⟨hkm, _, hn⟩ := bounds_of_lt_top hf hC_top
  rw [minRankWeight_def, minRankWeight_def]
  exact apply_one_add_dual_one_le (one_le_spanFinrank_of_bot_lt hC_bot) (Nat.cast_nonneg _) hn
    hkm (isIntGaloisConnection_genRankWeight C) (rankProfile_zero C)
    (rankProfile_step_le_card C) (isIntGaloisConnection_dual_genRankWeight hf C)

/-- Three-way MRD duality equivalence for $\{0\} \subsetneq C \subsetneq P^\Omega$: $C$ is MRD if
and only if $d + e = m + 2$, if and only if $C^\perp$ is MRD. -/
theorem isMRDCode_iff_add_eq_and_dual (hf : Ring.IsNondegeneratePairing R f)
    {C : Submodule R (Ω → P)} [Module.Free R C] (hC_bot : ⊥ < C) (hC_top : C < ⊤) :
    (IsMRDCode Ω C ↔
      minRankWeight C + minRankWeight (rankDualRight Ω hf C) =
        ((⊤ : Submodule R P).spanFinrank : ℤ) + 2) ∧
    (minRankWeight C + minRankWeight (rankDualRight Ω hf C) =
        ((⊤ : Submodule R P).spanFinrank : ℤ) + 2 ↔
      IsMRDCode Ω (rankDualRight Ω hf C)) := by
  obtain ⟨hkm, _, hn⟩ := bounds_of_lt_top hf hC_top
  have h34 := singleton_eq_iff_dual_singleton_eq_and_add_eq
    (one_le_spanFinrank_of_bot_lt hC_bot) (Nat.cast_nonneg _) hn hkm
    (isIntGaloisConnection_genRankWeight C) (rankProfile_zero C)
    (rankProfile_step_le_card C) (isIntGaloisConnection_dual_genRankWeight hf C)
  rw [← minRankWeight_def, ← minRankWeight_def] at h34
  have hmrdC : IsMRDCode Ω C ↔
      (C.spanFinrank : ℤ) =
        (Fintype.card Ω : ℤ) * (((⊤ : Submodule R P).spanFinrank : ℤ) - minRankWeight C + 1) := by
    rw [isMRDCode_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hC_bot.ne', h⟩⟩
  rw [hmrdC, isMRDCode_rankDualRight_iff hf hC_top]
  exact ⟨h34.1.trans h34.2, h34.2.symm⟩

/-! ### 4. QMRD and dually QMRD codes over chain rings -/

/-- For a proper free code $C \subsetneq P^\Omega$, its right dual $C^\perp$ is QMRD if and only
if $|\Omega| \nmid \mathrm{rank}_R(C)$ and $\lceil \mathrm{rank}_R(C) / |\Omega| \rceil = e$. -/
theorem isQMRDCode_rankDualRight_iff (hf : Ring.IsNondegeneratePairing R f)
    {C : Submodule R (Ω → P)} [Module.Free R C] (hC_top : C < ⊤) :
    IsQMRDCode Ω (rankDualRight Ω hf C) ↔
      ¬ ((Fintype.card Ω : ℤ) ∣ (C.spanFinrank : ℤ)) ∧
        ⌈(C.spanFinrank : ℚ) / (Fintype.card Ω : ℚ)⌉ =
          minRankWeight (rankDualRight Ω hf C) := by
  have hne := rankDualRight_ne_bot_of_lt_top hf hC_top
  obtain ⟨_, _, hn⟩ := bounds_of_lt_top hf hC_top
  set n := (Fintype.card Ω : ℤ)
  set m := ((⊤ : Submodule R P).spanFinrank : ℤ)
  set k := (C.spanFinrank : ℤ)
  have hdvd_iff : (n ∣ n * m - k) ↔ (n ∣ k) :=
    ⟨fun ⟨q, hq⟩ ↦ ⟨m - q, by linarith⟩, fun ⟨q, hq⟩ ↦ ⟨m - q, by linarith⟩⟩
  have hceil_sum : ¬ (n ∣ k) →
      ⌈((n * m - k : ℤ) : ℚ) / (n : ℚ)⌉ = m + 1 - ⌈(k : ℚ) / (n : ℚ)⌉ := by
    intro hndvd
    have hrem_ne : k % n ≠ 0 := fun hz ↦ hndvd (Int.dvd_of_emod_eq_zero hz)
    have hrem0 : 0 ≤ k % n := Int.emod_nonneg k (by omega)
    have hrem1 : 1 ≤ k % n := by omega
    have hrem_lt : k % n < n := Int.emod_lt_of_pos k hn
    have hdiv := Int.mul_ediv_add_emod k n
    have h1 : n * (k / n + 1 - 1) = n * (k / n) := by ring
    have h2 : n * (k / n + 1) = n * (k / n) + n := by ring
    have h3 : n * (m - k / n - 1) = n * m - n * (k / n) - n := by ring
    have h4 : n * (m - k / n) = n * m - n * (k / n) := by ring
    have hck : ⌈(k : ℚ) / (n : ℚ)⌉ = k / n + 1 :=
      le_antisymm ((ceil_div_le_iff hn).mpr (by linarith))
        ((le_ceil_div_iff hn).mpr (by linarith))
    have hcd : ⌈((n * m - k : ℤ) : ℚ) / (n : ℚ)⌉ = m - k / n :=
      le_antisymm ((ceil_div_le_iff hn).mpr (by linarith))
        ((le_ceil_div_iff hn).mpr (by linarith))
    omega
  rw [isQMRDCode_iff]
  have hcast : (((rankDualRight Ω hf C).spanFinrank : ℚ) / (Fintype.card Ω : ℚ)) =
      (((n * m - k : ℤ) : ℚ) / (n : ℚ)) := by
    have h1 := spanFinrank_rankDualRight_int hf C
    simp only [n, m, k]; rw [← h1]; simp
  rw [spanFinrank_rankDualRight_int hf C,
    ← spanFinrank_top_eq_of_isNondegeneratePairing hf, hcast]
  change (rankDualRight Ω hf C ≠ ⊥ ∧ ¬ (n ∣ n * m - k) ∧
      ⌈((n * m - k : ℤ) : ℚ) / (n : ℚ)⌉ = m - minRankWeight (rankDualRight Ω hf C) + 1) ↔
    ¬ (n ∣ k) ∧ ⌈(C.spanFinrank : ℚ) / (Fintype.card Ω : ℚ)⌉ =
      minRankWeight (rankDualRight Ω hf C)
  have hcast2 : ((C.spanFinrank : ℚ) / (Fintype.card Ω : ℚ)) = ((k : ℚ) / (n : ℚ)) := by
    simp [k, n]
  rw [hcast2, hdvd_iff]
  refine ⟨fun ⟨_, hnd, hce⟩ ↦ ⟨hnd, ?_⟩, fun ⟨hnd, hce⟩ ↦ ⟨hne, hnd, ?_⟩⟩ <;>
    (have hs := hceil_sum hnd; omega)

/-- A nontrivial proper free code $\{0\} \subsetneq C \subsetneq P^\Omega$ is dually QMRD if and
only if $d + e = m + 1$. -/
theorem isDuallyQMRDCode_iff_minRankWeight_add (hf : Ring.IsNondegeneratePairing R f)
    {C : Submodule R (Ω → P)} [Module.Free R C] (hC_bot : ⊥ < C) (hC_top : C < ⊤) :
    IsDuallyQMRDCode Ω hf C ↔
      minRankWeight C + minRankWeight (rankDualRight Ω hf C) =
        ((⊤ : Submodule R P).spanFinrank : ℤ) + 1 := by
  obtain ⟨hkm, _, hn⟩ := bounds_of_lt_top hf hC_top
  have h39 := (apply_one_add_dual_one_eq_add_one_iff
    (one_le_spanFinrank_of_bot_lt hC_bot) (Nat.cast_nonneg _) hn hkm
    (isIntGaloisConnection_genRankWeight C) (rankProfile_zero C)
    (rankProfile_step_le_card C) (isIntGaloisConnection_dual_genRankWeight hf C)).1
  rw [← minRankWeight_def, ← minRankWeight_def] at h39
  simp only [Int.cast_natCast] at h39
  rw [isDuallyQMRDCode_iff, isQMRDCode_iff, isQMRDCode_rankDualRight_iff hf hC_top, h39]
  exact ⟨fun ⟨⟨_, hnd, hd⟩, _, he⟩ ↦ ⟨hnd, by omega, he.symm⟩,
    fun ⟨hnd, hd, he⟩ ↦ ⟨⟨hC_bot.ne', hnd, by omega⟩, hnd, he.symm⟩⟩

/-- Three-way characterization of codes $\{0\} \subsetneq C \subsetneq P^\Omega$ that are either
MRD or dually QMRD via $d + e \ge m + 1$ and the generalized rank weight condition at
$k - |\Omega|(m - d) + 1$. -/
theorem isMRDCode_or_isDuallyQMRDCode_tfae (hf : Ring.IsNondegeneratePairing R f)
    {C : Submodule R (Ω → P)} [Module.Free R C] (hC_bot : ⊥ < C) (hC_top : C < ⊤) :
    ((IsMRDCode Ω C ∨ IsDuallyQMRDCode Ω hf C) ↔
      ((⊤ : Submodule R P).spanFinrank : ℤ) + 1 ≤
        minRankWeight C + minRankWeight (rankDualRight Ω hf C)) ∧
    (((⊤ : Submodule R P).spanFinrank : ℤ) + 1 ≤
        minRankWeight C + minRankWeight (rankDualRight Ω hf C) ↔
      (Fintype.card Ω : ℤ) *
          (((⊤ : Submodule R P).spanFinrank : ℤ) - minRankWeight C) + 1 ≤
        (C.spanFinrank : ℤ) ∧
      (minRankWeight C ≤ ((⊤ : Submodule R P).spanFinrank : ℤ) - 1 →
        genRankWeight C
          ((C.spanFinrank : ℤ) -
            (Fintype.card Ω : ℤ) *
              (((⊤ : Submodule R P).spanFinrank : ℤ) - minRankWeight C) + 1) =
          minRankWeight C + 1)) := by
  obtain ⟨hkm, _, hn⟩ := bounds_of_lt_top hf hC_top
  have hsum_le := minRankWeight_add_dual_le hf hC_bot hC_top
  have hmrd := (isMRDCode_iff_add_eq_and_dual hf hC_bot hC_top).1
  have hqmrd := isDuallyQMRDCode_iff_minRankWeight_add hf hC_bot hC_top
  have h37 := apply_one_add_dual_one_ge_add_one_iff
    (one_le_spanFinrank_of_bot_lt hC_bot) (Nat.cast_nonneg _) hn hkm
    (isIntGaloisConnection_genRankWeight C) (rankProfile_zero C)
    (rankProfile_step_le_card C) (isIntGaloisConnection_dual_genRankWeight hf C)
  rw [← minRankWeight_def, ← minRankWeight_def] at h37
  exact ⟨by rw [hmrd, hqmrd]; omega, h37⟩

/-- Explicit generalized rank weight formulas for $C$ and $C^\perp$ whenever $\{0\} \subsetneq C
\subsetneq P^\Omega$ is either MRD or dually QMRD. -/
theorem genRankWeight_and_dual_of_isMRDCode_or_isDuallyQMRDCode
    (hf : Ring.IsNondegeneratePairing R f) {C : Submodule R (Ω → P)} [Module.Free R C]
    (hC_top : C < ⊤) (hC : IsMRDCode Ω C ∨ IsDuallyQMRDCode Ω hf C) :
    (∀ a ∈ Set.Icc 1 (C.spanFinrank : ℤ),
      genRankWeight C a =
        ((⊤ : Submodule R P).spanFinrank : ℤ) -
          ⌊(((C.spanFinrank : ℤ) - a : ℤ) : ℚ) / (Fintype.card Ω : ℚ)⌋) ∧
    (∀ c ∈ Set.Icc 1 (((⊤ : Submodule R P).spanFinrank : ℤ) * (Fintype.card Ω : ℤ) -
        (C.spanFinrank : ℤ)),
      genRankWeight (rankDualRight Ω hf C) c =
        ⌈((c + (C.spanFinrank : ℤ) : ℤ) : ℚ) / (Fintype.card Ω : ℚ)⌉) := by
  have hC_ne : C ≠ ⊥ := by
    rcases hC with hmrd | hdq
    · exact (isMRDCode_iff.mp hmrd).1
    · exact (isQMRDCode_iff.mp (isDuallyQMRDCode_iff.mp hdq).1).1
  have hC_bot : ⊥ < C := bot_lt_iff_ne_bot.mpr hC_ne
  obtain ⟨hkm, _, hn⟩ := bounds_of_lt_top hf hC_top
  have hsum := (isMRDCode_or_isDuallyQMRDCode_tfae hf hC_bot hC_top).1.mp hC
  rw [minRankWeight_def, minRankWeight_def] at hsum
  have h310 := profile_and_weight_of_add_ge_m_add_one
    (one_le_spanFinrank_of_bot_lt hC_bot) (Nat.cast_nonneg _) hn hkm
    (isIntGaloisConnection_genRankWeight C) (rankProfile_zero C)
    (rankProfile_step_le_card C) (isIntGaloisConnection_dual_genRankWeight hf C) hsum
  refine ⟨fun a ha ↦ ?_, fun c ⟨hc1, hcmn⟩ ↦ ?_⟩
  · have hfl := floor_div_eq_div ((C.spanFinrank : ℤ) - a) hn
    simp only [Int.cast_natCast] at hfl
    rw [hfl]
    exact h310.2.2.1 a ha
  · simpa only [Int.cast_natCast] using h310.2.2.2 c ⟨hc1, by linarith⟩

/-! ### 5. NMRD codes over chain rings -/

/-- Duality characterization of NMRD codes: $\{0\} \subsetneq C \subsetneq P^\Omega$ is NMRD if
and only if $|\Omega| \mid \mathrm{rank}_R(C)$ and $d + e = m$. -/
theorem isNMRDCode_iff_dvd_and_add_eq (hf : Ring.IsNondegeneratePairing R f)
    {C : Submodule R (Ω → P)} [Module.Free R C] (hC_bot : ⊥ < C) (hC_top : C < ⊤) :
    IsNMRDCode Ω C ↔
      (Fintype.card Ω : ℤ) ∣ (C.spanFinrank : ℤ) ∧
        minRankWeight C + minRankWeight (rankDualRight Ω hf C) =
          ((⊤ : Submodule R P).spanFinrank : ℤ) := by
  obtain ⟨hkm, _, hn⟩ := bounds_of_lt_top hf hC_top
  have h33 := dvd_and_apply_one_add_dual_one_eq_iff
    (one_le_spanFinrank_of_bot_lt hC_bot) (Nat.cast_nonneg _) hn hkm
    (isIntGaloisConnection_genRankWeight C) (rankProfile_zero C)
    (rankProfile_step_le_card C) (isIntGaloisConnection_dual_genRankWeight hf C)
  rw [← minRankWeight_def, ← minRankWeight_def] at h33
  rw [isNMRDCode_iff, h33]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hC_bot.ne', h1, h2⟩⟩

/-- Generalized rank weight formula for $\{0\} \subsetneq C \subsetneq P^\Omega$ in the
near-extremal regime $d + e = m$, expressed in terms of
$\theta = \max \{a \in [1, k] \mid \varphi(a) = d\}$. -/
theorem genRankWeight_of_minRankWeight_add_eq_m (hf : Ring.IsNondegeneratePairing R f)
    {C : Submodule R (Ω → P)} [Module.Free R C] (hC_bot : ⊥ < C) (hC_top : C < ⊤)
    (hsum : minRankWeight C + minRankWeight (rankDualRight Ω hf C) =
      ((⊤ : Submodule R P).spanFinrank : ℤ)) :
    let θ := sSup {a ∈ Set.Icc 1 (C.spanFinrank : ℤ) | genRankWeight C a = minRankWeight C}
    ∀ a ∈ Set.Icc 1 (C.spanFinrank : ℤ),
      genRankWeight C a =
        if a ≤ θ then minRankWeight C
        else ((⊤ : Submodule R P).spanFinrank : ℤ) -
          ⌊(((C.spanFinrank : ℤ) - a : ℤ) : ℚ) / (Fintype.card Ω : ℚ)⌋ := by
  obtain ⟨hkm, _, hn⟩ := bounds_of_lt_top hf hC_top
  rw [minRankWeight_def, minRankWeight_def] at hsum
  have h37 := profile_and_weight_of_add_eq_m
    (one_le_spanFinrank_of_bot_lt hC_bot) (Nat.cast_nonneg _) hn hkm
    (isIntGaloisConnection_genRankWeight C) (rankProfile_zero C)
    (rankProfile_step_le_card C) (isIntGaloisConnection_dual_genRankWeight hf C) hsum
  dsimp only at h37 ⊢
  intro a ⟨ha1, hak⟩
  rw [← minRankWeight_def] at h37
  by_cases haθ :
      a ≤ sSup {x ∈ Set.Icc 1 (C.spanFinrank : ℤ) | genRankWeight C x = minRankWeight C}
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd haθ h]
    exact h37.2.2.1 a ⟨ha1, haθ⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h haθ]
    have hfl := floor_div_eq_div ((C.spanFinrank : ℤ) - a) hn
    simp only [Int.cast_natCast] at hfl
    rw [hfl]
    exact h37.2.2.2 a ⟨by omega, hak⟩

/-- Explicit generalized rank weight formulas for an NMRD code $C \subsetneq P^\Omega$ and its
right dual $C^\perp$. -/
theorem genRankWeight_and_dual_of_isNMRDCode (hf : Ring.IsNondegeneratePairing R f)
    {C : Submodule R (Ω → P)} [Module.Free R C] (hC_top : C < ⊤) (hNMRD : IsNMRDCode Ω C) :
    let θ := sSup {a ∈ Set.Icc 1 (C.spanFinrank : ℤ) | genRankWeight C a = minRankWeight C}
    (∀ a ∈ Set.Icc (θ + 1) (C.spanFinrank : ℤ),
      genRankWeight C a = minRankWeight C + ⌈(a : ℚ) / (Fintype.card Ω : ℚ)⌉) ∧
    (∀ c ∈ Set.Icc 1 (((⊤ : Submodule R P).spanFinrank : ℤ) * (Fintype.card Ω : ℤ) -
        (C.spanFinrank : ℤ)),
      genRankWeight (rankDualRight Ω hf C) c =
        if c ≤ θ then minRankWeight (rankDualRight Ω hf C)
        else minRankWeight (rankDualRight Ω hf C) + ⌈(c : ℚ) / (Fintype.card Ω : ℚ)⌉) := by
  have hC_bot : ⊥ < C := bot_lt_iff_ne_bot.mpr (isNMRDCode_iff.mp hNMRD).1
  obtain ⟨hdvd, hsum⟩ := (isNMRDCode_iff_dvd_and_add_eq hf hC_bot hC_top).mp hNMRD
  obtain ⟨hkm, _, hn⟩ := bounds_of_lt_top hf hC_top
  rw [minRankWeight_def, minRankWeight_def] at hsum
  have h38 := profile_and_weight_of_dvd_of_add_eq_m
    (one_le_spanFinrank_of_bot_lt hC_bot) (Nat.cast_nonneg _) hn hkm
    (isIntGaloisConnection_genRankWeight C) (rankProfile_zero C)
    (rankProfile_step_le_card C) (isIntGaloisConnection_dual_genRankWeight hf C) hdvd hsum
  dsimp only at h38 ⊢
  rw [← minRankWeight_def, ← minRankWeight_def] at h38
  refine ⟨fun a ha ↦ ?_, fun c ⟨hc1, hcmn⟩ ↦ ?_⟩
  · simpa only [Int.cast_natCast] using h38.2.1.2 a ha
  · by_cases hcθ :
        c ≤ sSup {x ∈ Set.Icc 1 (C.spanFinrank : ℤ) | genRankWeight C x = minRankWeight C}
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcθ h]
      exact h38.2.2.2.1 c ⟨hc1, hcθ⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcθ]
      have hval := h38.2.2.2.2 c ⟨by omega, by linarith⟩
      simp only [Int.cast_natCast] at hval
      linarith

/-! ### 6. Duality characterizations of $i$-MRD codes over chain rings -/

/-- Dual generalized-rank-weight characterization of $i$-MRD codes: for a free code
$C \le_R P^\Omega$ with $1 \le \mathrm{rank}_R(C) \le |\Omega|(m - 1)$ and any
$i \in [1, \lceil k / |\Omega| \rceil]$, $C$ is $i$-MRD if and only if the
$(\lceil k / |\Omega| \rceil |\Omega| - k + 1)$-th generalized rank weight of $C^\perp$ is at
least $\lceil k / |\Omega| \rceil - i + 2$. -/
theorem isIMRDCode_iff_le_dual_genRankWeight (hf : Ring.IsNondegeneratePairing R f)
    {C : Submodule R (Ω → P)} [Module.Free R C] (hk1 : 1 ≤ C.spanFinrank)
    (hkm : C.spanFinrank ≤ Fintype.card Ω * ((⊤ : Submodule R P).spanFinrank - 1)) {i : ℤ}
    (hi : i ∈ Set.Icc 1 ⌈(C.spanFinrank : ℚ) / (Fintype.card Ω : ℚ)⌉) :
    IsIMRDCode Ω C i ↔
      ⌈(C.spanFinrank : ℚ) / (Fintype.card Ω : ℚ)⌉ - i + 2 ≤
        genRankWeight (rankDualRight Ω hf C)
          (⌈(C.spanFinrank : ℚ) / (Fintype.card Ω : ℚ)⌉ * (Fintype.card Ω : ℤ) -
            (C.spanFinrank : ℤ) + 1) := by
  obtain ⟨hC_ne, hn_pos, hkm_int⟩ := imrd_rank_bounds hk1 hkm
  have hq_eq := ceil_nat_div_eq_sub_one_div_add_one (k := C.spanFinrank) hn_pos
  set n := (Fintype.card Ω : ℤ)
  set m := ((⊤ : Submodule R P).spanFinrank : ℤ)
  set k := (C.spanFinrank : ℤ)
  set q := ⌈(C.spanFinrank : ℚ) / (Fintype.card Ω : ℚ)⌉
  rcases hi with ⟨hi1, hiq⟩
  set a := (i - 1) * n + 1
  have ha_mem : a ∈ Set.Icc 0 k := by
    have hge0 : 0 ≤ (i - 1) * n := Int.mul_nonneg (by omega) (by omega)
    have hlek : n * (i - 1) + 1 ≤ k :=
      (le_ceil_div_iff (z := k) hn_pos).mp (by simpa [q, k, n] using hiq)
    exact ⟨by dsimp [a]; omega, by dsimp [a]; linarith⟩
  have hmod : a ≡ 1 [ZMOD n] := Int.modEq_iff_dvd.mpr ⟨-(i - 1), by dsimp [a]; ring⟩
  have h36 := left_eq_generalized_singleton_iff_le_dual (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hn_pos (isIntGaloisConnection_genRankWeight C) (rankProfile_zero C)
    (rankProfile_step_le_card C) (isIntGaloisConnection_dual_genRankWeight hf C) 1
    ⟨le_rfl, by omega⟩ (by linarith) a ha_mem hmod
  have hdiv : (k - a) / n = q - i := by
    have heq : k - a = (k - 1) + n * (-(i - 1)) := by dsimp [a]; ring
    rw [heq, Int.add_mul_ediv_left (k - 1) (-(i - 1)) (by omega)]
    linarith
  have harg : ⌈((k - 1 + 1 : ℤ) : ℚ) / (n : ℚ)⌉ * n - k + 1 = q * n - k + 1 := by
    have hk11 : k - 1 + 1 = k := by ring
    rw [hk11]
    simp [q, k, n]
  rw [hdiv, harg] at h36
  rw [isIMRDCode_iff]
  change (C ≠ ⊥ ∧ i ∈ Set.Icc 1 q ∧ genRankWeight C a = m - q + i) ↔
    q - i + 2 ≤ genRankWeight (rankDualRight Ω hf C) (q * n - k + 1)
  have hrhs : m - (q - i) = m - q + i := by ring
  rw [hrhs] at h36
  exact ⟨fun ⟨_, _, heq⟩ ↦ h36.mp heq, fun hge ↦ ⟨hC_ne, ⟨hi1, hiq⟩, h36.mpr hge⟩⟩

/-- Bounds $1 \le p \le \lceil k / |\Omega| \rceil + 1$ on
$p = \tau(\lceil k / |\Omega| \rceil |\Omega| - k + 1)$ and characterization of
$\lceil k / |\Omega| \rceil$-MRD codes by $p \ge 2$. -/
theorem dual_genRankWeight_bounds_and_isIMRDCode_ceil_iff (hf : Ring.IsNondegeneratePairing R f)
    {C : Submodule R (Ω → P)} [Module.Free R C] (hk1 : 1 ≤ C.spanFinrank)
    (hkm : C.spanFinrank ≤ Fintype.card Ω * ((⊤ : Submodule R P).spanFinrank - 1)) :
    let q := ⌈(C.spanFinrank : ℚ) / (Fintype.card Ω : ℚ)⌉
    let p := genRankWeight (rankDualRight Ω hf C)
      (q * (Fintype.card Ω : ℤ) - (C.spanFinrank : ℤ) + 1)
    (1 ≤ p ∧ p ≤ q + 1) ∧ (IsIMRDCode Ω C q ↔ 2 ≤ p) := by
  dsimp only
  obtain ⟨_, hn_pos, hkm_int⟩ := imrd_rank_bounds hk1 hkm
  set n := (Fintype.card Ω : ℤ)
  set m := ((⊤ : Submodule R P).spanFinrank : ℤ)
  set k := (C.spanFinrank : ℤ)
  set q := ⌈(C.spanFinrank : ℚ) / (Fintype.card Ω : ℚ)⌉
  set idx := q * n - k + 1
  have hq_ge1 : 1 ≤ q :=
    (le_ceil_div_iff (z := k) hn_pos).mpr (by simpa [k] using Int.ofNat_le.mpr hk1)
  have hq_lem1 : q ≤ m - 1 :=
    (ceil_div_le_iff (z := k) hn_pos).mpr (by simpa [k, n] using hkm_int)
  have hk_le_qn : k ≤ n * q :=
    (ceil_div_le_iff (z := k) hn_pos).mp (by simp [q, k, n])
  have hqn_le : q * n ≤ (m - 1) * n := Int.mul_le_mul_of_nonneg_right hq_lem1 (by omega)
  have hidx_mem : idx ∈ Set.Icc 0 (n * m - k) := by
    exact ⟨by dsimp [idx]; linarith, by dsimp [idx]; linarith⟩
  have hidx_ge1 : 1 ≤ idx := by dsimp [idx]; linarith
  have hτ := isIntGaloisConnection_dual_genRankWeight hf C
  have hτ1 : 1 ≤ genRankWeight (rankDualRight Ω hf C) 1 :=
    one_le_dual_apply_one (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by linarith)
      (isIntGaloisConnection_genRankWeight C) hτ
  have hp_ge1 : 1 ≤ genRankWeight (rankDualRight Ω hf C) idx :=
    hτ1.trans (hτ.monotoneOn_left ⟨by omega, by linarith⟩ hidx_mem hidx_ge1)
  have hp_bd := dual_generalized_singleton_bound_ceil (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hn_pos (isIntGaloisConnection_genRankWeight C) (rankProfile_zero C)
    (rankProfile_step_le_card C) hτ idx hidx_mem
  have hp_le : genRankWeight (rankDualRight Ω hf C) idx ≤ q + 1 := by
    refine hp_bd.trans ?_
    have heq : k + idx = q * n + 1 := by dsimp [idx]; ring
    rw [heq, ceil_div_le_iff hn_pos]
    linarith
  have hceil_iff := isIMRDCode_iff_le_dual_genRankWeight hf hk1 hkm (i := q) ⟨hq_ge1, le_rfl⟩
  have hq_sub : q - q + 2 = 2 := by ring
  rw [hq_sub] at hceil_iff
  exact ⟨⟨hp_ge1, hp_le⟩, hceil_iff⟩

/-- When $p = \tau(\lceil k / |\Omega| \rceil |\Omega| - k + 1) \ge 2$, the least index
$i \in [1, \lceil k / |\Omega| \rceil]$ for which $C$ is $i$-MRD equals
$\lceil k / |\Omega| \rceil - p + 2$. -/
theorem isLeast_isIMRDCode_of_two_le (hf : Ring.IsNondegeneratePairing R f)
    {C : Submodule R (Ω → P)} [Module.Free R C] (hk1 : 1 ≤ C.spanFinrank)
    (hkm : C.spanFinrank ≤ Fintype.card Ω * ((⊤ : Submodule R P).spanFinrank - 1))
    (hp2 : 2 ≤ genRankWeight (rankDualRight Ω hf C)
      (⌈(C.spanFinrank : ℚ) / (Fintype.card Ω : ℚ)⌉ * (Fintype.card Ω : ℤ) -
        (C.spanFinrank : ℤ) + 1)) :
    let q := ⌈(C.spanFinrank : ℚ) / (Fintype.card Ω : ℚ)⌉
    let p := genRankWeight (rankDualRight Ω hf C)
      (q * (Fintype.card Ω : ℤ) - (C.spanFinrank : ℤ) + 1)
    IsLeast {i ∈ Set.Icc 1 q | IsIMRDCode Ω C i} (q - p + 2) := by
  dsimp only
  have hbd := (dual_genRankWeight_bounds_and_isIMRDCode_ceil_iff hf hk1 hkm).1
  let q := ⌈(C.spanFinrank : ℚ) / (Fintype.card Ω : ℚ)⌉
  let p := genRankWeight (rankDualRight Ω hf C)
    (q * (Fintype.card Ω : ℤ) - (C.spanFinrank : ℤ) + 1)
  have hi₀_mem : q - p + 2 ∈ Set.Icc 1 q := ⟨by dsimp [q, p]; omega, by dsimp [q, p]; omega⟩
  have hi₀_imrd : IsIMRDCode Ω C (q - p + 2) :=
    (isIMRDCode_iff_le_dual_genRankWeight hf hk1 hkm hi₀_mem).mpr (by dsimp [q, p]; omega)
  refine ⟨⟨hi₀_mem, hi₀_imrd⟩, ?_⟩
  rintro i ⟨hi_mem, hi_imrd⟩
  have hle := (isIMRDCode_iff_le_dual_genRankWeight hf hk1 hkm hi_mem).mp hi_imrd
  omega

/-! ### 7. Evasiveness of codes over chain rings -/

/-- Dual generalized-rank-weight characterization of $(h, r)$-evasive free codes: when
$0 \le h \le r$ and $|\Omega|(h + 1) \le k \le |\Omega|(m + h - r) - 1$, $C$ is $(h, r)$-evasive
if and only if the $(|\Omega|(r - h) + 1)$-th generalized rank weight of $C^\perp$ is at least
$r + 2$. -/
theorem isEvasiveRankCode_iff_le_dual_genRankWeight (hf : Ring.IsNondegeneratePairing R f)
    {C : Submodule R (Ω → P)} [Module.Free R C] {h r : ℤ} (hh0 : 0 ≤ h) (hhr : h ≤ r)
    (hhk : (Fintype.card Ω : ℤ) * (h + 1) ≤ (C.spanFinrank : ℤ))
    (hkr : (C.spanFinrank : ℤ) ≤
      (Fintype.card Ω : ℤ) * (((⊤ : Submodule R P).spanFinrank : ℤ) + h - r) - 1) :
    IsEvasiveRankCode Ω C h r ↔
      r + 2 ≤
        genRankWeight (rankDualRight Ω hf C) ((Fintype.card Ω : ℤ) * (r - h) + 1) := by
  have hn_pos : (0 : ℤ) < (Fintype.card Ω : ℤ) := by
    by_contra hn0
    have h0 : (Fintype.card Ω : ℤ) = 0 := by omega
    rw [h0, zero_mul] at hkr
    have hk_nn : (0 : ℤ) ≤ (C.spanFinrank : ℤ) := Nat.cast_nonneg _
    omega
  rw [isEvasiveRankCode_iff_isEvasiveGalois]
  exact isEvasiveGalois_iff_le_dual (Nat.cast_nonneg _) (Nat.cast_nonneg _) hn_pos
    (isIntGaloisConnection_genRankWeight C) (rankProfile_zero C)
    (rankProfile_step_le_card C) (isIntGaloisConnection_dual_genRankWeight hf C)
    hh0 hhr hhk hkr

/-- Dual minimal-rank-weight characterization of $(h, h)$-evasive free codes: for
$h \in [0, m - 2]$ and $|\Omega|(h + 1) \le k \le |\Omega| m - 1$, $C$ is $(h, h)$-evasive if and
only if the minimal rank weight of $C^\perp$ is at least $h + 2$. -/
theorem isEvasiveRankCode_self_iff_le_dual_minRankWeight (hf : Ring.IsNondegeneratePairing R f)
    {C : Submodule R (Ω → P)} [Module.Free R C] {h : ℤ}
    (hh : h ∈ Set.Icc 0 (((⊤ : Submodule R P).spanFinrank : ℤ) - 2))
    (hhk : (Fintype.card Ω : ℤ) * (h + 1) ≤ (C.spanFinrank : ℤ))
    (hkm : (C.spanFinrank : ℤ) ≤
      (Fintype.card Ω : ℤ) * ((⊤ : Submodule R P).spanFinrank : ℤ) - 1) :
    IsEvasiveRankCode Ω C h h ↔
      h + 2 ≤ minRankWeight (rankDualRight Ω hf C) := by
  have hn_pos : (0 : ℤ) < (Fintype.card Ω : ℤ) := by
    by_contra hn0
    have h0 : (Fintype.card Ω : ℤ) = 0 := by omega
    rw [h0, zero_mul] at hkm
    have hk_nn : (0 : ℤ) ≤ (C.spanFinrank : ℤ) := Nat.cast_nonneg _
    omega
  rw [isEvasiveRankCode_iff_isEvasiveGalois, minRankWeight_def]
  exact isEvasiveGalois_self_iff_le_dual_one (Nat.cast_nonneg _) (Nat.cast_nonneg _) hn_pos
    (isIntGaloisConnection_genRankWeight C) (rankProfile_zero C)
    (rankProfile_step_le_card C) (isIntGaloisConnection_dual_genRankWeight hf C)
    hh hhk hkm

private theorem mul_add_one_le_and_dual_eq_of_pairing (hf : Ring.IsNondegeneratePairing R f)
    {C : Submodule R (Ω → P)} [Module.Free R C] (hC_top : C < ⊤) {h : ℤ}
    (hh : h ∈ Set.Icc 0 (((⊤ : Submodule R P).spanFinrank : ℤ) - 2))
    (hev : IsEvasiveRankCode Ω C h h) :
    ((⊤ : Submodule R P).spanFinrank : ℤ) * (h + 1) ≤ (C.spanFinrank : ℤ) ∧
      (((⊤ : Submodule R P).spanFinrank : ℤ) * (h + 1) = (C.spanFinrank : ℤ) →
        minRankWeight (rankDualRight Ω hf C) = h + 2) := by
  obtain ⟨hkm, _, _⟩ := bounds_of_lt_top hf hC_top
  have hhk : (Fintype.card Ω : ℤ) * (h + 1) ≤ (C.spanFinrank : ℤ) :=
    (isEvasiveRankCode_iff.mp hev).1
  have he_ge : h + 2 ≤ minRankWeight (rankDualRight Ω hf C) :=
    (isEvasiveRankCode_self_iff_le_dual_minRankWeight hf hh hhk hkm).mp hev
  have hm_bd := mul_minRankWeight_dual_sub_one_le hf hC_top
  rcases hh with ⟨hh0, hhm2⟩
  have hmul_le : ((⊤ : Submodule R P).spanFinrank : ℤ) * (h + 1) ≤
      ((⊤ : Submodule R P).spanFinrank : ℤ) *
        (minRankWeight (rankDualRight Ω hf C) - 1) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  refine ⟨hmul_le.trans hm_bd, fun heq ↦ ?_⟩
  have hmul_eq : ((⊤ : Submodule R P).spanFinrank : ℤ) *
      (minRankWeight (rankDualRight Ω hf C) - 1) =
      ((⊤ : Submodule R P).spanFinrank : ℤ) * (h + 1) := by linarith
  have hsub := mul_left_cancel₀ (by omega : ((⊤ : Submodule R P).spanFinrank : ℤ) ≠ 0) hmul_eq
  omega

/-- If a proper free code $C \subsetneq P^\Omega$ is $(h, h)$-evasive with $h \in [0, m - 2]$ and
attains $\mathrm{rank}_R(P) \cdot (h + 1) = \mathrm{rank}_R(C)$, then the minimal rank weight of
$C^\perp$ equals $h + 2$. -/
theorem dual_minRankWeight_eq_of_isEvasiveRankCode_self (hf : Ring.IsNondegeneratePairing R f)
    {C : Submodule R (Ω → P)} [Module.Free R C] (hC_top : C < ⊤) {h : ℤ}
    (hh : h ∈ Set.Icc 0 (((⊤ : Submodule R P).spanFinrank : ℤ) - 2))
    (hev : IsEvasiveRankCode Ω C h h)
    (hk_eq : ((⊤ : Submodule R P).spanFinrank : ℤ) * (h + 1) = (C.spanFinrank : ℤ)) :
    minRankWeight (rankDualRight Ω hf C) = h + 2 :=
  (mul_add_one_le_and_dual_eq_of_pairing hf hC_top hh hev).2 hk_eq

end WeiDualityChainRing

section EvasiveScatteredBound

variable {R : Type u} {P : Type v} {Ω : Type*}
  [Ring R] [Ring.IsChainRing R]
  [AddCommGroup P] [Module R P] [Module.Free R P] [Module.Finite R P]
  [Fintype Ω]

private theorem exists_canonical_right_pairing [Nontrivial R] :
    ∃ (r : ℕ) (fP : P → (Fin r → R) → R), Ring.IsNondegeneratePairing R fP := by
  have hP_len : IsFiniteLength R P :=
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
  obtain ⟨r, ⟨eP⟩⟩ := Module.exists_fin_pi_linearEquiv_of_projective P hP_len
  let g := Ring.piPairing (Fin r) (Ring.mulPairing R)
  have hg : Ring.IsNondegeneratePairing R g :=
    (Ring.isNondegeneratePairing_mulPairing R).piPairing (Ω := Fin r)
  refine ⟨r, fun p q ↦ g (eP p) q, ?_⟩
  rw [Ring.isNondegeneratePairing_iff]
  obtain ⟨hgbil, hgL, hgR⟩ := Ring.isNondegeneratePairing_iff.mp hg
  refine ⟨⟨fun u v x ↦ ?_, fun u x y ↦ hgbil.add_right (eP u) x y,
    fun a b u x ↦ ?_⟩, fun y hy ↦ hgL y fun z ↦ ?_, fun x hx ↦ eP.injective ?_⟩
  · rw [map_add, hgbil.add_left]
  · rw [map_smul, hgbil.smul_smul]
  · simpa using hy (eP.symm z)
  · rw [map_zero]
    exact hgR (eP x) hx

/-- Lower bound $\mathrm{rank}_R(P) \cdot (h + 1) \le \mathrm{rank}_R(C)$ for any proper free
$(h, h)$-evasive code $C \subsetneq P^\Omega$ with $h \in [0, m - 2]$. -/
theorem mul_add_one_le_spanFinrank_of_isEvasiveRankCode_self
    {C : Submodule R (Ω → P)} [Module.Free R C] (hC_top : C < ⊤) {h : ℤ}
    (hh : h ∈ Set.Icc 0 (((⊤ : Submodule R P).spanFinrank : ℤ) - 2))
    (hev : IsEvasiveRankCode Ω C h h) :
    ((⊤ : Submodule R P).spanFinrank : ℤ) * (h + 1) ≤ (C.spanFinrank : ℤ) := by
  by_cases hnt : Nontrivial R
  · obtain ⟨r, fP, hfP⟩ := exists_canonical_right_pairing (R := R) (P := P)
    have : Module.Free Rᵐᵒᵖ R := moduleFree_op_self R
    have : Module.Finite Rᵐᵒᵖ R := Module.Finite.equiv (MulOpposite.opLinearEquiv Rᵐᵒᵖ).symm
    exact (mul_add_one_le_and_dual_eq_of_pairing hfP hC_top hh hev).1
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hnt
    have : Subsingleton P := Module.subsingleton R P
    rw [Submodule.spanFinrank_subsingleton] at hh
    rcases hh with ⟨_, _⟩
    omega

/-- Scattered-rank lower bound for an arbitrary (not necessarily free) $(h, h)$-evasive submodule
$D \le_R P^\Omega$ with $h \in [0, m - 2]$: either
$\mathrm{rank}_R(P) \cdot (h + 1) \le \mathrm{rank}_R(D)$ or
$\mathrm{rank}_R(D) = \mathrm{rank}_R(P) \cdot |\Omega|$. -/
theorem scattered_bound_of_isEvasiveRankCode_self
    (D : Submodule R (Ω → P)) {h : ℤ}
    (hh : h ∈ Set.Icc 0 (((⊤ : Submodule R P).spanFinrank : ℤ) - 2))
    (hev : IsEvasiveRankCode Ω D h h) :
    ((⊤ : Submodule R P).spanFinrank : ℤ) * (h + 1) ≤ (D.spanFinrank : ℤ) ∨
      D.spanFinrank = (⊤ : Submodule R P).spanFinrank * Fintype.card Ω := by
  obtain ⟨E, hE_free, _, hE_rank, hE_gw, _⟩ :=
    exists_free_hull_eq_genRankWeight_and_rankProfile D
  have : Module.Free R E := hE_free
  have hevE : IsEvasiveRankCode Ω E h h := by
    rw [isEvasiveRankCode_iff, hE_rank, hE_gw]
    exact isEvasiveRankCode_iff.mp hev
  by_cases hE_top : E = ⊤
  · right
    rw [← hE_rank, hE_top]
    exact spanFinrank_pi_top_of_isChainRing
  · left
    rw [← hE_rank]
    exact mul_add_one_le_spanFinrank_of_isEvasiveRankCode_self
      (lt_top_iff_ne_top.mpr hE_top) hh hevE

end EvasiveScatteredBound

/-! ### 8. Concrete non-field chain-ring MRD code witness over `ZMod 4` -/

section ZMod4Witness

private local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private local instance instIsChainRingZMod4 : Ring.IsChainRing (ZMod 4) :=
  Ring.instIsChainRingZModPrimePow 2 2

private local instance instFactOneLtFour : Fact (1 < 4) := ⟨by decide⟩

/-- Nondegenerate coordinatewise bilinear pairing on `Fin 2 → ZMod 4` over the non-semisimple
chain ring `ZMod 4`. -/
def zmod4Pair (x y : Fin 2 → ZMod 4) : ZMod 4 :=
  Ring.piPairing (Fin 2) (Ring.mulPairing (ZMod 4)) x y

theorem zmod4Pair_def :
    zmod4Pair = Ring.piPairing (Fin 2) (Ring.mulPairing (ZMod 4)) := by rfl

@[simp, grind =]
theorem zmod4Pair_apply (x y : Fin 2 → ZMod 4) :
    zmod4Pair x y = ∑ i : Fin 2, x i * y i := by
  rw [zmod4Pair_def, Ring.piPairing_apply]
  simp [Ring.mulPairing_apply]

/-- `zmod4Pair` is a nondegenerate `(ZMod 4, ZMod 4)`-bilinear pairing. -/
theorem isNondegeneratePairing_zmod4Pair :
    Ring.IsNondegeneratePairing (ZMod 4) zmod4Pair :=
  (Ring.isNondegeneratePairing_mulPairing (ZMod 4)).piPairing (Ω := Fin 2)

/-- Encoding `(ZMod 4)`-linear map $(a, b) \mapsto ((a, b), (b, a + b))$ into
`Fin 2 → Fin 2 → ZMod 4`. -/
def zmod4MRDMap : (Fin 2 → ZMod 4) →ₗ[ZMod 4] (Fin 2 → Fin 2 → ZMod 4) where
  toFun u := ![u, ![u 1, u 0 + u 1]]
  map_add' u v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [add_assoc, add_left_comm, add_comm]
  map_smul' c u := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_add]

theorem zmod4MRDMap_coe :
    ⇑zmod4MRDMap = fun u : Fin 2 → ZMod 4 ↦ ![u, ![u 1, u 0 + u 1]] := by rfl

@[simp, grind =]
theorem zmod4MRDMap_apply (u : Fin 2 → ZMod 4) :
    zmod4MRDMap u = ![u, ![u 1, u 0 + u 1]] := by rfl

/-- Concrete free rank-$2$ MRD code over the non-field chain ring `ZMod 4`, defined as the range
of `zmod4MRDMap` inside `Fin 2 → Fin 2 → ZMod 4`. -/
def zmod4MRDCode : Submodule (ZMod 4) (Fin 2 → Fin 2 → ZMod 4) :=
  LinearMap.range zmod4MRDMap

theorem zmod4MRDCode_def : zmod4MRDCode = LinearMap.range zmod4MRDMap := by rfl

@[simp, grind =]
theorem mem_zmod4MRDCode {α : Fin 2 → Fin 2 → ZMod 4} :
    α ∈ zmod4MRDCode ↔ ∃ u : Fin 2 → ZMod 4, zmod4MRDMap u = α :=
  LinearMap.mem_range

private theorem zmod4_no_common_gen :
    ∀ (w0 w1 r s : ZMod 4),
      r * w1 = s * w0 → r * w0 + r * w1 = s * w1 → r * w0 = 0 ∧ r * w1 = 0 := by
  decide

private theorem zmod4MRDMap_injective : Function.Injective zmod4MRDMap :=
  fun _ _ huv ↦ congr_fun huv 0

/-- Joint non-vacuity witness over the non-semisimple chain ring `ZMod 4`: `ZMod 4` is a chain
ring that is not a field, while `zmod4MRDCode` is a nontrivial proper free submodule of generator
rank `2` and minimal rank weight `2` such that both `zmod4MRDCode` and its right dual are MRD
codes and satisfy both halves of the Wei-type generalized rank weight partition. -/
theorem zmod4MRDCode_witness :
    Ring.IsChainRing (ZMod 4) ∧
      ¬ IsField (ZMod 4) ∧
      Module.Free (ZMod 4) zmod4MRDCode ∧
      ⊥ < zmod4MRDCode ∧
      zmod4MRDCode < ⊤ ∧
      zmod4MRDCode.spanFinrank = 2 ∧
      minRankWeight zmod4MRDCode = 2 ∧
      IsMRDCode (Fin 2) zmod4MRDCode ∧
      IsMRDCode (Fin 2) (rankDualRight (Fin 2) isNondegeneratePairing_zmod4Pair zmod4MRDCode) ∧
      (∀ γ : ℤ,
        weiSetA 2 2 (genRankWeight zmod4MRDCode) γ ∩
          weiSetB 2 2 2
            (genRankWeight (rankDualRight (Fin 2) isNondegeneratePairing_zmod4Pair zmod4MRDCode))
            γ = ∅) ∧
      (∀ γ : ℤ,
        weiSetA 2 2 (genRankWeight zmod4MRDCode) γ ∪
          weiSetB 2 2 2
            (genRankWeight (rankDualRight (Fin 2) isNondegeneratePairing_zmod4Pair zmod4MRDCode))
            γ = Set.Icc 1 2) := by
  have hmul2 : (2 : ZMod 4) * 2 = 0 := by decide
  have hne2 : (2 : ZMod 4) ≠ 0 := by decide
  have hnot_field : ¬ IsField (ZMod 4) := fun hf ↦ by
    obtain ⟨inv2, hinv2⟩ := hf.mul_inv_cancel hne2
    have h0 : (2 : ZMod 4) = 0 := by
      calc (2 : ZMod 4) = 2 * (2 * inv2) := by rw [hinv2, mul_one]
        _ = (2 * 2) * inv2 := (mul_assoc 2 2 inv2).symm
        _ = 0 := by rw [hmul2, zero_mul]
    exact hne2 h0
  have : Module.Free (ZMod 4)ᵐᵒᵖ (ZMod 4) := moduleFree_op_self (ZMod 4)
  let eC : (Fin 2 → ZMod 4) ≃ₗ[ZMod 4] zmod4MRDCode :=
    LinearEquiv.ofInjective zmod4MRDMap zmod4MRDMap_injective
  have hC_free : Module.Free (ZMod 4) zmod4MRDCode := Module.Free.of_equiv eC
  have hm2 : (⊤ : Submodule (ZMod 4) (Fin 2 → ZMod 4)).spanFinrank = 2 :=
    Submodule.spanFinrank_fin_pi_of_isChainRing 2
  have hk2 : zmod4MRDCode.spanFinrank = 2 := by
    rw [← Submodule.spanFinrank_top zmod4MRDCode,
      Submodule.spanFinrank_top_eq_of_linearEquiv eC.symm]
    exact hm2
  have htop4 : (⊤ : Submodule (ZMod 4) (Fin 2 → Fin 2 → ZMod 4)).spanFinrank = 4 := by
    rw [spanFinrank_pi_top_of_isChainRing, hm2, Fintype.card_fin]
  have hC_ne_bot : zmod4MRDCode ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Submodule.spanFinrank_bot] at hk2; omega
  have hC_ne_top : zmod4MRDCode ≠ ⊤ := fun htop ↦ by
    rw [htop, htop4] at hk2; omega
  have hC_bot : ⊥ < zmod4MRDCode := bot_lt_iff_ne_bot.mpr hC_ne_bot
  have hC_top : zmod4MRDCode < ⊤ := lt_top_iff_ne_top.mpr hC_ne_top
  have hd_bd := one_le_minRankWeight_and_le_card hC_ne_bot
  rw [Fintype.card_fin] at hd_bd
  have hd_ge2 : 2 ≤ minRankWeight zmod4MRDCode := by
    rw [minRankWeight_eq_sInf_elem hC_ne_bot]
    have hne_set : {((rankSupportElem (ZMod 4) α).spanFinrank : ℤ) |
        (α : Fin 2 → Fin 2 → ZMod 4) (_ : α ∈ zmod4MRDCode) (_ : α ≠ 0)}.Nonempty := by
      refine ⟨_, zmod4MRDMap ![1, 0], ⟨![1, 0], rfl⟩, ?_, rfl⟩
      intro h0
      have h10 := congr_fun (congr_fun h0 0) 0
      simp at h10
    refine le_csInf hne_set ?_
    rintro _ ⟨α, ⟨u, rfl⟩, hα0, rfl⟩
    have hu0 : u ≠ 0 := fun h0 ↦ hα0 (by rw [h0, map_zero])
    by_contra hlt
    have hle1 : (rankSupportElem (ZMod 4) (zmod4MRDMap u)).spanFinrank ≤ 1 := by omega
    obtain ⟨S, hScard, hSspan⟩ :=
      (IsNoetherian.noetherian
        (rankSupportElem (ZMod 4) (zmod4MRDMap u))).exists_span_finset_card_eq_spanFinrank
    have hScard_le1 : S.card ≤ 1 := hScard.trans_le hle1
    have h0_mem := apply_mem_rankSupportElem (R := ZMod 4) (zmod4MRDMap u) 0
    have h1_mem := apply_mem_rankSupportElem (R := ZMod 4) (zmod4MRDMap u) 1
    rw [← hSspan] at h0_mem h1_mem
    interval_cases hSc : S.card
    · rw [Finset.card_eq_zero.mp hSc, Finset.coe_empty, Submodule.span_empty,
        Submodule.mem_bot] at h0_mem
      exact hu0 h0_mem
    · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hSc
      rw [Finset.coe_singleton, Submodule.mem_span_singleton] at h0_mem h1_mem
      obtain ⟨r, hr⟩ := h0_mem
      obtain ⟨s, hs⟩ := h1_mem
      have hr0 : r * w 0 = u 0 := congr_fun hr 0
      have hr1 : r * w 1 = u 1 := congr_fun hr 1
      have hs0 : s * w 0 = u 1 := congr_fun hs 0
      have hs1 : s * w 1 = u 0 + u 1 := congr_fun hs 1
      obtain ⟨hz0, hz1⟩ := zmod4_no_common_gen (w 0) (w 1) r s
        (hr1.trans hs0.symm) ((congrArg₂ (· + ·) hr0 hr1).trans hs1.symm)
      apply hu0
      ext j
      fin_cases j
      · exact hr0.symm.trans hz0
      · exact hr1.symm.trans hz1
  have hd2 : minRankWeight zmod4MRDCode = 2 := by omega
  have hmrd : IsMRDCode (Fin 2) zmod4MRDCode := by
    rw [isMRDCode_iff, hk2, hm2, hd2, Fintype.card_fin]
    exact ⟨hC_ne_bot, by norm_num⟩
  have hmrd_dual :
      IsMRDCode (Fin 2)
        (rankDualRight (Fin 2) isNondegeneratePairing_zmod4Pair zmod4MRDCode) := by
    have h43 := isMRDCode_iff_add_eq_and_dual isNondegeneratePairing_zmod4Pair hC_bot hC_top
    exact h43.2.mp (h43.1.mp hmrd)
  have hwei_inter : ∀ γ : ℤ,
      weiSetA 2 2 (genRankWeight zmod4MRDCode) γ ∩
        weiSetB 2 2 2
          (genRankWeight (rankDualRight (Fin 2) isNondegeneratePairing_zmod4Pair zmod4MRDCode))
          γ = ∅ := by
    intro γ
    have hi := weiSetA_inter_weiSetB_genRankWeight isNondegeneratePairing_zmod4Pair zmod4MRDCode γ
    simpa [hk2, hm2, Fintype.card_fin] using hi
  have hwei_union : ∀ γ : ℤ,
      weiSetA 2 2 (genRankWeight zmod4MRDCode) γ ∪
        weiSetB 2 2 2
          (genRankWeight (rankDualRight (Fin 2) isNondegeneratePairing_zmod4Pair zmod4MRDCode))
          γ = Set.Icc 1 2 := by
    intro γ
    have hu := weiSetA_union_weiSetB_genRankWeight isNondegeneratePairing_zmod4Pair zmod4MRDCode γ
    simpa [hk2, hm2, Fintype.card_fin] using hu
  exact ⟨inferInstance, hnot_field, hC_free, hC_bot, hC_top, hk2, hd2, hmrd, hmrd_dual,
    hwei_inter, hwei_union⟩

end ZMod4Witness

end Papers.arxiv_2607_02377
