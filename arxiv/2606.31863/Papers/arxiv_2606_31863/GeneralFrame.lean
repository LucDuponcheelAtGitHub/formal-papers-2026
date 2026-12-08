module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Chen, Tenyo Takahashi, "Most
   Properties are Undecidable for Transitive Tense Logics", arXiv:2606.31863,
   https://arxiv.org/abs/2606.31863, DOI: https://doi.org/10.4204/EPTCS.447.11. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Halting.MinskyMachine
public import Papers.arxiv_2606_31863.Prerequisites.Logic.NeighborhoodModal.Tense

import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Relation

/-!
# Chagrov's General Frame for Two-Register Minsky Machines

This module formalizes the looping two-register Minsky machine example (Section 2.2), Kripke
and general-frame semantics of $\Delta^{\le k}$ (Section 3), the Chagrov general frame
$\mathfrak{F}(\mathcal{M}, s, n, m) = (W, R, A)$ associated with a finite-state two-register
Minsky machine $\mathcal{M}$ and initial configuration $c_0 = \langle s, n, m \rangle$, the exact
closed-form characterization of the transitive closure $R$, closure of the admissible algebra $A$,
diameter bound $5$ under $R_\sharp$, and Lemma `lem:FMsnm-basic` ($\mathfrak{F} \models
\Delta^{\le 6} p \to \Delta^{\le 5} p$).

## Main declarations

- `exampleOneMachine`, `exampleOneMachine_reachable_iff`: looping Minsky machine example
  (`main.tex`, Section 2.2).
- `ChagrovWorld`, `chagrovGenRel`, `chagrovRel`, `chagrovAdmissible`, `chagrovFrame`:
  Chagrov's general frame $\mathfrak{F}(\mathcal{M}, c_0)$ (`main.tex`, Section 3).
- `kripkeSatisfies_deltaIter_tense`, `generalFrame_satisfies_deltaIter`: $\Delta^{\le k}$
  satisfaction characterization (`main.tex`, Section 3).
- `chagrovFrame_relPow_tenseSharp_five`, `lem_FMsnm_basic`: diameter-$5$ bound and Lemma
  `lem:FMsnm-basic`.
-/

public section

namespace Papers.arxiv_2606_31863

open MultiModal Minsky

section ExampleOne

/-- Looping single-instruction Minsky machine (`main.tex`, Section 2.2):
$\mathcal{M} = \{s \to \langle s, 1, 0 \rangle\}$ over states `Fin q`. -/
def exampleOneMachine {q : ℕ} (s : Fin q) : Machine (Fin q) where
  trans t := if t = s then some (.incLeft s) else none

lemma exampleOneMachine_def {q : ℕ} (s : Fin q) :
    exampleOneMachine s = ⟨fun t ↦ if t = s then some (.incLeft s) else none⟩ := by
  unfold exampleOneMachine; rfl

private lemma exampleOneMachine_evalSteps {q : ℕ} (s : Fin q) (k n m : ℕ) :
    (exampleOneMachine s).evalSteps k ⟨s, n, m⟩ = some ⟨s, n + k, m⟩ := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have hstep : (exampleOneMachine s).step ⟨s, n, m⟩ = some ⟨s, n + 1, m⟩ :=
      Machine.step_of_trans_incLeft (by simp [exampleOneMachine_def])
    rw [Machine.evalSteps_succ, hstep, Option.bind_some, ih (n + 1)]
    congr 2
    omega

/-- Exact reachability set for `exampleOneMachine` (`main.tex`, Section 2.2):
$\{\langle t, k, l \rangle : \langle s, n, m \rangle \rightsquigarrow \langle t, k, l \rangle\}
= \{\langle s, n + i, m \rangle : i \in \omega\}$. -/
theorem exampleOneMachine_reachable_iff {q : ℕ} (s : Fin q) (n m : ℕ) (c : Config (Fin q)) :
    (exampleOneMachine s).Reachable ⟨s, n, m⟩ c ↔ ∃ i : ℕ, c = ⟨s, n + i, m⟩ := by
  rw [Machine.reachable_iff_exists_evalSteps]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨i, ?_⟩, fun ⟨i, hi⟩ ↦ ⟨i, ?_⟩⟩
  · rw [exampleOneMachine_evalSteps s i n m, Option.some.injEq] at hi
    exact hi.symm
  · rw [exampleOneMachine_evalSteps s i n m, hi]

end ExampleOne

section PropositionDeltaIter

/-- Kripke-frame bounded-radius semantics (`main.tex`, Section 3): for a tense Kripke frame `F`,
$(F, V), x \models \Delta^{\le k}\varphi \iff \exists y \in R_\sharp^k[x],\,
(F, V), y \models \varphi$. -/
theorem kripkeSatisfies_deltaIter_tense {P : Type*} (F : TenseKripkeFrame)
    (V : P → Set F.World) (x : F.World) (k : ℕ) (φ : Formula (Fin 2) P) :
    F.Satisfies V x (Formula.deltaIter k φ) ↔
      ∃ y : F.World, (x, y) ∈ relPow (tenseSharp F.rel) k ∧ F.Satisfies V y φ := by
  simp only [TenseKripkeFrame.satisfies_iff]
  exact Formula.kripkeSatisfies_deltaIter k φ

/-- General-frame bounded-radius semantics (`main.tex`, Section 3):
$(G, V), x \models \Delta^{\le k}\varphi \iff \exists y \in R_\sharp^k[x],\,
(G, V), y \models \varphi$. -/
theorem generalFrame_satisfies_deltaIter {P : Type*} (G : TenseGeneralFrame)
    (V : P → Set G.World) (x : G.World) (k : ℕ) (φ : Formula (Fin 2) P) :
    G.Satisfies V x (Formula.deltaIter k φ) ↔
      ∃ y : G.World, (x, y) ∈ relPow (tenseSharp G.rel) k ∧ G.Satisfies V y φ := by
  simp only [TenseGeneralFrame.satisfies_iff]
  exact Formula.kripkeSatisfies_deltaIter k φ

/-- Dual bounded-radius universal semantics on a tense general frame:
$(G, V), x \models \nabla^{\le k}\varphi \iff \forall y \in R_\sharp^k[x],\,
(G, V), y \models \varphi$. -/
theorem generalFrame_satisfies_nablaIter {P : Type*} (G : TenseGeneralFrame)
    (V : P → Set G.World) (x : G.World) (k : ℕ) (φ : Formula (Fin 2) P) :
    G.Satisfies V x (Formula.nablaIter k φ) ↔
      ∀ y : G.World, (x, y) ∈ relPow (tenseSharp G.rel) k → G.Satisfies V y φ := by
  simp only [TenseGeneralFrame.satisfies_iff]
  exact Formula.kripkeSatisfies_nablaIter k φ

end PropositionDeltaIter

section ChagrovGeneralFrame

/-- Underlying set of worlds $W$ of Chagrov's general frame $\mathfrak{F}(\mathcal{M}, c_0)$
(`main.tex`, Section 3): reachable configurations $\langle t, k, l \rangle$, chains
$c_n, a_n, b_n$ ($n \in \omega$), and auxiliary points $a', b', b''$. -/
inductive ChagrovWorld {t₀ : ℕ} (M : Machine (Fin t₀)) (c₀ : Config (Fin t₀)) : Type
  /-- Reachable configuration $\langle t, k, l \rangle$ from $c_0$. -/
  | cfg (c : Config (Fin t₀)) (hc : M.Reachable c₀ c)
  /-- Spine point $c_n$. -/
  | cNode (n : ℕ)
  /-- First-register chain point $a_n$. -/
  | aNode (n : ℕ)
  /-- Second-register chain point $b_n$. -/
  | bNode (n : ℕ)
  /-- Auxiliary point $a'$ above $a_0$. -/
  | aPrime
  /-- Auxiliary point $b'$ above $b_0$ and $b''$. -/
  | bPrime
  /-- Auxiliary dead-end point $b''$ below $b'$. -/
  | bDoublePrime

namespace ChagrovWorld

instance instNonempty {t₀ : ℕ} (M : Machine (Fin t₀)) (c₀ : Config (Fin t₀)) :
    Nonempty (ChagrovWorld M c₀) :=
  ⟨.cfg c₀ (Machine.Reachable.refl c₀)⟩

/-- Equality of reachable configuration worlds follows from configuration equality. -/
theorem cfg_eq_of_eq {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    {c₁ c₂ : Config (Fin t₀)} {h₁ : M.Reachable c₀ c₁} {h₂ : M.Reachable c₀ c₂}
    (heq : c₁ = c₂) : (cfg c₁ h₁ : ChagrovWorld M c₀) = cfg c₂ h₂ := by
  subst heq
  rfl

end ChagrovWorld

/-- Generating binary relation on `ChagrovWorld M c₀` (`main.tex`, Section 3), before taking
transitive closure. -/
inductive chagrovGenRel {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)} :
    ChagrovWorld M c₀ → ChagrovWorld M c₀ → Prop
  | c_step {i j : ℕ} (h : j < i) : chagrovGenRel (.cNode i) (.cNode j)
  | a_step {i j : ℕ} (h : j < i) : chagrovGenRel (.aNode i) (.aNode j)
  | aPrime_a0 : chagrovGenRel .aPrime (.aNode 0)
  | b_step {i j : ℕ} (h : j < i) : chagrovGenRel (.bNode i) (.bNode j)
  | bPrime_b0 : chagrovGenRel .bPrime (.bNode 0)
  | bPrime_b2 : chagrovGenRel .bPrime .bDoublePrime
  | cfg_c {c : Config (Fin t₀)} {hc : M.Reachable c₀ c} :
      chagrovGenRel (.cfg c hc) (.cNode c.state.1)
  | cfg_a {c : Config (Fin t₀)} {hc : M.Reachable c₀ c} :
      chagrovGenRel (.cfg c hc) (.aNode c.reg₁)
  | cfg_b {c : Config (Fin t₀)} {hc : M.Reachable c₀ c} :
      chagrovGenRel (.cfg c hc) (.bNode c.reg₂)
  | cfg_self {c : Config (Fin t₀)} {hc : M.Reachable c₀ c} :
      chagrovGenRel (.cfg c hc) (.cfg c hc)

/-- Transitive accessibility relation $R$ of $\mathfrak{F}(\mathcal{M}, c_0)$, defined as the
transitive closure of `chagrovGenRel`. -/
@[expose] def chagrovRel {t₀ : ℕ} (M : Machine (Fin t₀)) (c₀ : Config (Fin t₀)) :
    SetRel (ChagrovWorld M c₀) (ChagrovWorld M c₀) :=
  {p | Relation.TransGen chagrovGenRel p.1 p.2}

lemma chagrovRel_def {t₀ : ℕ} (M : Machine (Fin t₀)) (c₀ : Config (Fin t₀)) :
    chagrovRel M c₀ = {p | Relation.TransGen chagrovGenRel p.1 p.2} := rfl

private def chagrovRelPred {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)} :
    ChagrovWorld M c₀ → ChagrovWorld M c₀ → Prop
  | .cfg c _, .cfg c' _ => c = c'
  | .cfg c _, .cNode j => j ≤ c.state.1
  | .cfg c _, .aNode j => j ≤ c.reg₁
  | .cfg c _, .bNode j => j ≤ c.reg₂
  | .cNode i, .cNode j => j < i
  | .aNode i, .aNode j => j < i
  | .bNode i, .bNode j => j < i
  | .aPrime, .aNode 0 => True
  | .bPrime, .bNode 0 => True
  | .bPrime, .bDoublePrime => True
  | _, _ => False

private lemma chagrovRelPred_of_gen {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    {x y : ChagrovWorld M c₀} (h : chagrovGenRel x y) : chagrovRelPred x y := by
  cases h with
  | c_step h => exact h
  | a_step h => exact h
  | aPrime_a0 => trivial
  | b_step h => exact h
  | bPrime_b0 => trivial
  | bPrime_b2 => trivial
  | cfg_c => exact le_rfl
  | cfg_a => exact le_rfl
  | cfg_b => exact le_rfl
  | cfg_self => rfl

private lemma chagrovRelPred_trans {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    {x y z : ChagrovWorld M c₀} (h1 : chagrovRelPred x y) (h2 : chagrovRelPred y z) :
    chagrovRelPred x z := by
  cases x with
  | cfg c hc =>
    cases y with
    | cfg c' hc' =>
      obtain rfl : c = c' := h1
      exact h2
    | cNode j =>
      cases z with
      | cNode k =>
        change j ≤ c.state.1 at h1
        change k < j at h2
        change k ≤ c.state.1
        omega
      | cfg | aNode | bNode | aPrime | bPrime | bDoublePrime => cases h2
    | aNode j =>
      cases z with
      | aNode k =>
        change j ≤ c.reg₁ at h1
        change k < j at h2
        change k ≤ c.reg₁
        omega
      | cfg | cNode | bNode | aPrime | bPrime | bDoublePrime => cases h2
    | bNode j =>
      cases z with
      | bNode k =>
        change j ≤ c.reg₂ at h1
        change k < j at h2
        change k ≤ c.reg₂
        omega
      | cfg | cNode | aNode | aPrime | bPrime | bDoublePrime => cases h2
    | aPrime | bPrime | bDoublePrime => cases h1
  | cNode i =>
    cases y with
    | cNode j =>
      cases z with
      | cNode k => exact Nat.lt_trans h2 h1
      | cfg | aNode | bNode | aPrime | bPrime | bDoublePrime => cases h2
    | cfg | aNode | bNode | aPrime | bPrime | bDoublePrime => cases h1
  | aNode i =>
    cases y with
    | aNode j =>
      cases z with
      | aNode k => exact Nat.lt_trans h2 h1
      | cfg | cNode | bNode | aPrime | bPrime | bDoublePrime => cases h2
    | cfg | cNode | bNode | aPrime | bPrime | bDoublePrime => cases h1
  | bNode i =>
    cases y with
    | bNode j =>
      cases z with
      | bNode k => exact Nat.lt_trans h2 h1
      | cfg | cNode | aNode | aPrime | bPrime | bDoublePrime => cases h2
    | cfg | cNode | aNode | aPrime | bPrime | bDoublePrime => cases h1
  | aPrime =>
    cases y with
    | aNode j =>
      cases j with
      | zero =>
        cases z with
        | aNode k => exact absurd h2 (Nat.not_lt_zero k)
        | cfg | cNode | bNode | aPrime | bPrime | bDoublePrime => cases h2
      | succ _ => cases h1
    | cfg | cNode | bNode | aPrime | bPrime | bDoublePrime => cases h1
  | bPrime =>
    cases y with
    | bNode j =>
      cases j with
      | zero =>
        cases z with
        | bNode k => exact absurd h2 (Nat.not_lt_zero k)
        | cfg | cNode | aNode | aPrime | bPrime | bDoublePrime => cases h2
      | succ _ => cases h1
    | bDoublePrime =>
      cases z <;> cases h2
    | cfg | cNode | aNode | aPrime | bPrime => cases h1
  | bDoublePrime => cases h1

private lemma transGen_of_chagrovRelPred {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    {x y : ChagrovWorld M c₀} (h : chagrovRelPred x y) :
    Relation.TransGen chagrovGenRel x y := by
  cases x with
  | cfg c hc =>
    cases y with
    | cfg c' hc' =>
      obtain rfl : c = c' := h
      exact .single .cfg_self
    | cNode j =>
      rcases Nat.lt_or_eq_of_le h with hlt | heq
      · exact .tail (.single .cfg_c) (.c_step hlt)
      · exact heq ▸ .single .cfg_c
    | aNode j =>
      rcases Nat.lt_or_eq_of_le h with hlt | heq
      · exact .tail (.single .cfg_a) (.a_step hlt)
      · exact heq ▸ .single .cfg_a
    | bNode j =>
      rcases Nat.lt_or_eq_of_le h with hlt | heq
      · exact .tail (.single .cfg_b) (.b_step hlt)
      · exact heq ▸ .single .cfg_b
    | aPrime | bPrime | bDoublePrime => cases h
  | cNode i =>
    cases y with
    | cNode j => exact .single (.c_step h)
    | cfg | aNode | bNode | aPrime | bPrime | bDoublePrime => cases h
  | aNode i =>
    cases y with
    | aNode j => exact .single (.a_step h)
    | cfg | cNode | bNode | aPrime | bPrime | bDoublePrime => cases h
  | bNode i =>
    cases y with
    | bNode j => exact .single (.b_step h)
    | cfg | cNode | aNode | aPrime | bPrime | bDoublePrime => cases h
  | aPrime =>
    cases y with
    | aNode j =>
      cases j with
      | zero => exact .single .aPrime_a0
      | succ _ => cases h
    | cfg | cNode | bNode | aPrime | bPrime | bDoublePrime => cases h
  | bPrime =>
    cases y with
    | bNode j =>
      cases j with
      | zero => exact .single .bPrime_b0
      | succ _ => cases h
    | bDoublePrime => exact .single .bPrime_b2
    | cfg | cNode | aNode | aPrime | bPrime => cases h
  | bDoublePrime => cases h

private theorem mem_chagrovRel_iff_pred {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    {x y : ChagrovWorld M c₀} :
    (x, y) ∈ chagrovRel M c₀ ↔ chagrovRelPred x y := by
  rw [chagrovRel_def]
  change Relation.TransGen chagrovGenRel x y ↔ chagrovRelPred x y
  refine ⟨fun h ↦ ?_, transGen_of_chagrovRelPred⟩
  induction h with
  | single hg => exact chagrovRelPred_of_gen hg
  | tail _ hg ih => exact chagrovRelPred_trans ih (chagrovRelPred_of_gen hg)

/-- Admissible set algebra $A$ of $\mathfrak{F}(\mathcal{M}, c_0)$: subsets $U \subseteq W$ that
are either finite or cofinite on $\{c_i : i \in \omega\}$. -/
@[expose] def chagrovAdmissible {t₀ : ℕ} (M : Machine (Fin t₀)) (c₀ : Config (Fin t₀)) :
    Set (Set (ChagrovWorld M c₀)) :=
  {U | ({i : ℕ | ChagrovWorld.cNode i ∈ U}).Finite ∨
    ({i : ℕ | ChagrovWorld.cNode i ∉ U}).Finite}

lemma chagrovAdmissible_def {t₀ : ℕ} (M : Machine (Fin t₀)) (c₀ : Config (Fin t₀)) :
    chagrovAdmissible M c₀ = {U | ({i : ℕ | ChagrovWorld.cNode i ∈ U}).Finite ∨
      ({i : ℕ | ChagrovWorld.cNode i ∉ U}).Finite} := rfl

lemma chagrovAdmissible_empty {t₀ : ℕ} (M : Machine (Fin t₀)) (c₀ : Config (Fin t₀)) :
    (∅ : Set (ChagrovWorld M c₀)) ∈ chagrovAdmissible M c₀ :=
  Or.inl (by simp)

lemma chagrovAdmissible_compl {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    {U : Set (ChagrovWorld M c₀)} (hU : U ∈ chagrovAdmissible M c₀) :
    Uᶜ ∈ chagrovAdmissible M c₀ := by
  rcases hU with hfin | hcofin
  · exact Or.inr (by simpa using hfin)
  · exact Or.inl (by simpa using hcofin)

lemma chagrovAdmissible_inter {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    {U V : Set (ChagrovWorld M c₀)} (hU : U ∈ chagrovAdmissible M c₀)
    (hV : V ∈ chagrovAdmissible M c₀) : U ∩ V ∈ chagrovAdmissible M c₀ := by
  rcases hU with hUf | hUc
  · exact Or.inl (hUf.subset fun i hi ↦ hi.1)
  · rcases hV with hVf | hVc
    · exact Or.inl (hVf.subset fun i hi ↦ hi.2)
    · refine Or.inr ((hUc.union hVc).subset fun i hi ↦ ?_)
      rw [Set.mem_ofPred_eq, Set.mem_inter_iff, not_and_or] at hi
      exact hi

lemma chagrovAdmissible_preimage {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    (U : Set (ChagrovWorld M c₀)) :
    (chagrovRel M c₀).preimage U ∈ chagrovAdmissible M c₀ := by
  by_cases hem : (∃ j : ℕ, ChagrovWorld.cNode j ∈ U)
  · obtain ⟨j₀, hj₀⟩ := hem
    refine Or.inr ((Set.finite_le_nat j₀).subset fun i hi ↦ ?_)
    by_contra hgt
    have hgt' : j₀ < i := by simpa only [Set.mem_ofPred_eq, not_le] using hgt
    apply hi
    exact SetRel.mem_preimage.mpr ⟨.cNode j₀, hj₀, mem_chagrovRel_iff_pred.mpr hgt'⟩
  · refine Or.inl (Set.finite_empty.subset fun i hi ↦ ?_)
    rcases SetRel.mem_preimage.mp hi with ⟨y, hy, hrel⟩
    rw [mem_chagrovRel_iff_pred] at hrel
    cases y with
    | cNode j => exact absurd ⟨j, hy⟩ hem
    | cfg | aNode | bNode | aPrime | bPrime | bDoublePrime => cases hrel

lemma chagrovAdmissible_image {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    (U : Set (ChagrovWorld M c₀)) :
    (chagrovRel M c₀).image U ∈ chagrovAdmissible M c₀ := by
  by_cases hinf : ∀ N : ℕ, ∃ j > N, ChagrovWorld.cNode j ∈ U
  · refine Or.inr (Set.finite_empty.subset fun i hi ↦ ?_)
    obtain ⟨j, hj, hjU⟩ := hinf i
    exact False.elim (hi (SetRel.mem_image.mpr ⟨.cNode j, hjU, mem_chagrovRel_iff_pred.mpr hj⟩))
  · push Not at hinf
    obtain ⟨N, hN⟩ := hinf
    refine Or.inl ((Set.finite_lt_nat (max t₀ (N + 1))).subset fun i hi ↦ ?_)
    rcases SetRel.mem_image.mp hi with ⟨x, hxU, hrel⟩
    rw [mem_chagrovRel_iff_pred] at hrel
    cases x with
    | cfg c _ =>
      change i ≤ c.state.1 at hrel
      exact Set.mem_ofPred_eq.mpr
        (lt_of_le_of_lt hrel (lt_of_lt_of_le c.state.isLt (le_max_left _ _)))
    | cNode j =>
      change i < j at hrel
      by_contra hge
      have hge' : max t₀ (N + 1) ≤ i := by simpa only [Set.mem_ofPred_eq, not_lt] using hge
      exact hN j (by omega) hxU
    | aNode | bNode | aPrime | bPrime | bDoublePrime => cases hrel

/-- Chagrov's general frame $\mathfrak{F}(\mathcal{M}, c_0) = (W, R, A)$
(`main.tex`, Section 3). -/
@[expose] def chagrovFrame {t₀ : ℕ} (M : Machine (Fin t₀)) (c₀ : Config (Fin t₀)) :
    TenseGeneralFrame.{0} where
  World := ChagrovWorld M c₀
  nonempty := inferInstance
  rel := chagrovRel M c₀
  admissible := chagrovAdmissible M c₀
  empty_mem := chagrovAdmissible_empty M c₀
  compl_mem := chagrovAdmissible_compl
  inter_mem := chagrovAdmissible_inter
  preimage_mem _ := chagrovAdmissible_preimage _
  image_mem _ := chagrovAdmissible_image _

lemma chagrovFrame_world {t₀ : ℕ} (M : Machine (Fin t₀)) (c₀ : Config (Fin t₀)) :
    (chagrovFrame M c₀).World = ChagrovWorld M c₀ := rfl

lemma chagrovFrame_rel {t₀ : ℕ} (M : Machine (Fin t₀)) (c₀ : Config (Fin t₀)) :
    (chagrovFrame M c₀).rel = chagrovRel M c₀ := rfl

lemma chagrovFrame_admissible {t₀ : ℕ} (M : Machine (Fin t₀)) (c₀ : Config (Fin t₀)) :
    (chagrovFrame M c₀).admissible = chagrovAdmissible M c₀ := rfl

/-- The accessibility relation of `chagrovFrame M c₀` is transitive. -/
instance chagrovFrame_isTrans {t₀ : ℕ} (M : Machine (Fin t₀)) (c₀ : Config (Fin t₀)) :
    (chagrovFrame M c₀).rel.IsTrans :=
  ⟨fun _ _ _ h1 h2 ↦
    mem_chagrovRel_iff_pred.mpr
      (chagrovRelPred_trans (mem_chagrovRel_iff_pred.mp h1) (mem_chagrovRel_iff_pred.mp h2))⟩

/-- `chagrovFrame M c₀` validates $\mathbf{K4}_t$. -/
theorem chagrovFrame_logicK4t_subset {P : Type*} {t₀ : ℕ} (M : Machine (Fin t₀))
    (c₀ : Config (Fin t₀)) : (logicK4t : Set (Formula (Fin 2) P)) ⊆ (chagrovFrame M c₀).logic :=
  (chagrovFrame M c₀).logicK4t_subset_logic_of_trans

/-- The logic of `chagrovFrame M c₀` is consistent (`Formula.bot ∉ logic`). -/
theorem chagrovFrame_bot_notMem {P : Type*} {t₀ : ℕ} (M : Machine (Fin t₀))
    (c₀ : Config (Fin t₀)) : (Formula.bot : Formula (Fin 2) P) ∉ (chagrovFrame M c₀).logic := by
  intro hbot
  rw [TenseGeneralFrame.mem_logic_iff, TenseGeneralFrame.validOnFrame_iff] at hbot
  have hs : (chagrovFrame M c₀).Satisfies (fun _ ↦ ∅)
      (.cfg c₀ (Machine.Reachable.refl c₀)) .bot :=
    hbot (fun _ ↦ ∅) ((TenseGeneralFrame.isAdmissibleVal_def _ _).mpr
      fun _ ↦ (chagrovFrame M c₀).empty_mem) (.cfg c₀ (Machine.Reachable.refl c₀))
  exact Formula.kripkeSatisfies_bot.mp (TenseGeneralFrame.satisfies_iff.mp hs)

section RelCharLemmas

variable {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}

@[simp] theorem chagrovRel_cfg_cfg_iff {c₁ c₂ : Config (Fin t₀)}
    {h₁ : M.Reachable c₀ c₁} {h₂ : M.Reachable c₀ c₂} :
    ((.cfg c₁ h₁ : ChagrovWorld M c₀), .cfg c₂ h₂) ∈ (chagrovFrame M c₀).rel ↔ c₁ = c₂ :=
  mem_chagrovRel_iff_pred

@[simp] theorem chagrovRel_cfg_cNode_iff {c : Config (Fin t₀)} {hc : M.Reachable c₀ c} {j : ℕ} :
    ((.cfg c hc : ChagrovWorld M c₀), .cNode j) ∈ (chagrovFrame M c₀).rel ↔ j ≤ c.state.1 :=
  mem_chagrovRel_iff_pred

@[simp] theorem chagrovRel_cfg_aNode_iff {c : Config (Fin t₀)} {hc : M.Reachable c₀ c} {j : ℕ} :
    ((.cfg c hc : ChagrovWorld M c₀), .aNode j) ∈ (chagrovFrame M c₀).rel ↔ j ≤ c.reg₁ :=
  mem_chagrovRel_iff_pred

@[simp] theorem chagrovRel_cfg_bNode_iff {c : Config (Fin t₀)} {hc : M.Reachable c₀ c} {j : ℕ} :
    ((.cfg c hc : ChagrovWorld M c₀), .bNode j) ∈ (chagrovFrame M c₀).rel ↔ j ≤ c.reg₂ :=
  mem_chagrovRel_iff_pred

@[simp] theorem chagrovRel_cNode_cNode_iff {i j : ℕ} :
    ((.cNode i : ChagrovWorld M c₀), .cNode j) ∈ (chagrovFrame M c₀).rel ↔ j < i :=
  mem_chagrovRel_iff_pred

@[simp] theorem chagrovRel_aNode_aNode_iff {i j : ℕ} :
    ((.aNode i : ChagrovWorld M c₀), .aNode j) ∈ (chagrovFrame M c₀).rel ↔ j < i :=
  mem_chagrovRel_iff_pred

@[simp] theorem chagrovRel_bNode_bNode_iff {i j : ℕ} :
    ((.bNode i : ChagrovWorld M c₀), .bNode j) ∈ (chagrovFrame M c₀).rel ↔ j < i :=
  mem_chagrovRel_iff_pred

@[simp] theorem chagrovRel_aPrime_aNode_iff {j : ℕ} :
    ((.aPrime : ChagrovWorld M c₀), .aNode j) ∈ (chagrovFrame M c₀).rel ↔ j = 0 := by
  change ((.aPrime : ChagrovWorld M c₀), .aNode j) ∈ chagrovRel M c₀ ↔ j = 0
  rw [mem_chagrovRel_iff_pred]
  cases j <;> simp [chagrovRelPred]

@[simp] theorem chagrovRel_bPrime_bNode_iff {j : ℕ} :
    ((.bPrime : ChagrovWorld M c₀), .bNode j) ∈ (chagrovFrame M c₀).rel ↔ j = 0 := by
  change ((.bPrime : ChagrovWorld M c₀), .bNode j) ∈ chagrovRel M c₀ ↔ j = 0
  rw [mem_chagrovRel_iff_pred]
  cases j <;> simp [chagrovRelPred]

@[simp] theorem chagrovRel_bPrime_bDoublePrime :
    ((.bPrime : ChagrovWorld M c₀), .bDoublePrime) ∈ (chagrovFrame M c₀).rel :=
  mem_chagrovRel_iff_pred.mpr trivial

/-- Full closed-form characterization of outgoing edges from any world in `chagrovFrame M c₀`. -/
theorem mem_chagrovFrame_rel_iff {x y : ChagrovWorld M c₀} :
    (x, y) ∈ (chagrovFrame M c₀).rel ↔
      (∃ c hc c' hc', x = .cfg c hc ∧ y = .cfg c' hc' ∧ c = c') ∨
      (∃ c hc j, x = .cfg c hc ∧ y = .cNode j ∧ j ≤ c.state.1) ∨
      (∃ c hc j, x = .cfg c hc ∧ y = .aNode j ∧ j ≤ c.reg₁) ∨
      (∃ c hc j, x = .cfg c hc ∧ y = .bNode j ∧ j ≤ c.reg₂) ∨
      (∃ i j, x = .cNode i ∧ y = .cNode j ∧ j < i) ∨
      (∃ i j, x = .aNode i ∧ y = .aNode j ∧ j < i) ∨
      (∃ i j, x = .bNode i ∧ y = .bNode j ∧ j < i) ∨
      (x = .aPrime ∧ y = .aNode 0) ∨
      (x = .bPrime ∧ y = .bNode 0) ∨
      (x = .bPrime ∧ y = .bDoublePrime) := by
  change (x, y) ∈ chagrovRel M c₀ ↔ _
  rw [mem_chagrovRel_iff_pred]
  cases x with
  | cfg c hc =>
    cases y with
    | cfg c' hc' =>
      simp only [chagrovRelPred, ChagrovWorld.cfg.injEq, exists_and_left, exists_prop,
        ↓existsAndEq, true_and, exists_eq_left', reduceCtorEq, false_and, and_false,
        exists_const, exists_false, and_self, or_self, or_false]
      exact ⟨fun h ↦ ⟨hc', hc, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
    | cNode | aNode | bNode | aPrime | bPrime | bDoublePrime => simp [chagrovRelPred, hc]
  | cNode i => cases y <;> simp [chagrovRelPred]
  | aNode i => cases y <;> simp [chagrovRelPred]
  | bNode i => cases y <;> simp [chagrovRelPred]
  | aPrime =>
    cases y with
    | aNode j => cases j <;> simp [chagrovRelPred]
    | cfg | cNode | bNode | aPrime | bPrime | bDoublePrime => simp [chagrovRelPred]
  | bPrime =>
    cases y with
    | bNode j => cases j <;> simp [chagrovRelPred]
    | cfg | cNode | aNode | aPrime | bPrime | bDoublePrime => simp [chagrovRelPred]
  | bDoublePrime => cases y <;> simp [chagrovRelPred]

end RelCharLemmas

section DiameterFive

private lemma relPow_tenseSharp_mono {W : Type*} {R : SetRel W W} {m n : ℕ} (hmn : m ≤ n) :
    relPow (tenseSharp R) m ⊆ relPow (tenseSharp R) n :=
  relPow_mono_of_refl (tenseSharp_refl R) hmn

private lemma mem_relPow_tenseSharp_one_of_rel {W : Type*} {R : SetRel W W} {x y : W}
    (h : (x, y) ∈ R) : (x, y) ∈ relPow (tenseSharp R) 1 :=
  mem_relPow_succ_iff.mpr ⟨y, mem_tenseSharp_iff.mpr (Or.inr (Or.inl h)),
    (relPow_zero _).symm ▸ SetRel.mem_id.mpr rfl⟩

private lemma mem_relPow_tenseSharp_one_of_rel_inv {W : Type*} {R : SetRel W W} {x y : W}
    (h : (y, x) ∈ R) : (x, y) ∈ relPow (tenseSharp R) 1 :=
  mem_relPow_succ_iff.mpr ⟨y, mem_tenseSharp_iff.mpr (Or.inr (Or.inr h)),
    (relPow_zero _).symm ▸ SetRel.mem_id.mpr rfl⟩

private lemma mem_relPow_tenseSharp_two_of_step {W : Type*} {R : SetRel W W} {x z y : W}
    (h1 : (x, z) ∈ tenseSharp R) (h2 : (z, y) ∈ tenseSharp R) :
    (x, y) ∈ relPow (tenseSharp R) 2 :=
  mem_relPow_succ_iff.mpr ⟨z, h1, mem_relPow_succ_iff.mpr
    ⟨y, h2, (relPow_zero _).symm ▸ SetRel.mem_id.mpr rfl⟩⟩

private lemma relPow_tenseSharp_to_w0 {t₀ : ℕ} (M : Machine (Fin t₀)) (c₀ : Config (Fin t₀))
    (x : ChagrovWorld M c₀) (hx : x ≠ .bDoublePrime) :
    (x, ChagrovWorld.cfg c₀ (Machine.Reachable.refl c₀)) ∈
      relPow (tenseSharp (chagrovFrame M c₀).rel) 2 := by
  let w₀ : ChagrovWorld M c₀ := .cfg c₀ (Machine.Reachable.refl c₀)
  let R := (chagrovFrame M c₀).rel
  have h0_c : (w₀, .cNode 0) ∈ R := chagrovRel_cfg_cNode_iff.mpr (Nat.zero_le _)
  have h0_a : (w₀, .aNode 0) ∈ R := chagrovRel_cfg_aNode_iff.mpr (Nat.zero_le _)
  have h0_b : (w₀, .bNode 0) ∈ R := chagrovRel_cfg_bNode_iff.mpr (Nat.zero_le _)
  cases x with
  | cfg c hc =>
    exact mem_relPow_tenseSharp_two_of_step
      (mem_tenseSharp_iff.mpr (Or.inr (Or.inl (chagrovRel_cfg_cNode_iff.mpr (Nat.zero_le _)))))
      (mem_tenseSharp_iff.mpr (Or.inr (Or.inr h0_c)))
  | cNode n =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact relPow_tenseSharp_mono (by omega) (mem_relPow_tenseSharp_one_of_rel_inv h0_c)
    · exact mem_relPow_tenseSharp_two_of_step
        (mem_tenseSharp_iff.mpr (Or.inr (Or.inl (chagrovRel_cNode_cNode_iff.mpr hn))))
        (mem_tenseSharp_iff.mpr (Or.inr (Or.inr h0_c)))
  | aNode n =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact relPow_tenseSharp_mono (by omega) (mem_relPow_tenseSharp_one_of_rel_inv h0_a)
    · exact mem_relPow_tenseSharp_two_of_step
        (mem_tenseSharp_iff.mpr (Or.inr (Or.inl (chagrovRel_aNode_aNode_iff.mpr hn))))
        (mem_tenseSharp_iff.mpr (Or.inr (Or.inr h0_a)))
  | bNode n =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact relPow_tenseSharp_mono (by omega) (mem_relPow_tenseSharp_one_of_rel_inv h0_b)
    · exact mem_relPow_tenseSharp_two_of_step
        (mem_tenseSharp_iff.mpr (Or.inr (Or.inl (chagrovRel_bNode_bNode_iff.mpr hn))))
        (mem_tenseSharp_iff.mpr (Or.inr (Or.inr h0_b)))
  | aPrime =>
    exact mem_relPow_tenseSharp_two_of_step
      (mem_tenseSharp_iff.mpr (Or.inr (Or.inl (chagrovRel_aPrime_aNode_iff.mpr rfl))))
      (mem_tenseSharp_iff.mpr (Or.inr (Or.inr h0_a)))
  | bPrime =>
    exact mem_relPow_tenseSharp_two_of_step
      (mem_tenseSharp_iff.mpr (Or.inr (Or.inl (chagrovRel_bPrime_bNode_iff.mpr rfl))))
      (mem_tenseSharp_iff.mpr (Or.inr (Or.inr h0_b)))
  | bDoublePrime => exact absurd rfl hx

private lemma relPow_tenseSharp_w0_to_b2 {t₀ : ℕ} (M : Machine (Fin t₀)) (c₀ : Config (Fin t₀)) :
    (ChagrovWorld.cfg c₀ (Machine.Reachable.refl c₀),
      (ChagrovWorld.bDoublePrime : ChagrovWorld M c₀)) ∈
      relPow (tenseSharp (chagrovFrame M c₀).rel) 3 := by
  let w₀ : ChagrovWorld M c₀ := .cfg c₀ (Machine.Reachable.refl c₀)
  have h1 : (w₀, (.bNode 0 : ChagrovWorld M c₀)) ∈ relPow (tenseSharp (chagrovFrame M c₀).rel) 1 :=
    mem_relPow_tenseSharp_one_of_rel (chagrovRel_cfg_bNode_iff.mpr (Nat.zero_le _))
  have h2 : ((.bNode 0 : ChagrovWorld M c₀), .bDoublePrime) ∈
      relPow (tenseSharp (chagrovFrame M c₀).rel) 2 :=
    mem_relPow_tenseSharp_two_of_step
      (mem_tenseSharp_iff.mpr (Or.inr (Or.inr (chagrovRel_bPrime_bNode_iff.mpr rfl))))
      (mem_tenseSharp_iff.mpr (Or.inr (Or.inl chagrovRel_bPrime_bDoublePrime)))
  rw [show (3 : ℕ) = 1 + 2 by decide, relPow_add]
  exact SetRel.mem_comp.mpr ⟨.bNode 0, h1, h2⟩

/-- Any two worlds in `chagrovFrame M c₀` are connected by an $R_\sharp$-path of length at most
$5$ (`main.tex`, proof of Lemma `lem:FMsnm-basic`). -/
theorem chagrovFrame_relPow_tenseSharp_five {t₀ : ℕ} (M : Machine (Fin t₀))
    (c₀ : Config (Fin t₀)) (x y : ChagrovWorld M c₀) :
    (x, y) ∈ relPow (tenseSharp (chagrovFrame M c₀).rel) 5 := by
  let w₀ : ChagrovWorld M c₀ := .cfg c₀ (Machine.Reachable.refl c₀)
  by_cases hy : y = .bDoublePrime
  · subst hy
    by_cases hx : x = .bDoublePrime
    · subst hx
      exact relPow_tenseSharp_mono (Nat.zero_le 5) ((relPow_zero _).symm ▸ SetRel.mem_id.mpr rfl)
    · rw [show (5 : ℕ) = 2 + 3 by decide, relPow_add]
      exact SetRel.mem_comp.mpr ⟨w₀, relPow_tenseSharp_to_w0 M c₀ x hx,
        relPow_tenseSharp_w0_to_b2 M c₀⟩
  · by_cases hx : x = .bDoublePrime
    · subst hx
      refine mem_relPow_tenseSharp_symm ?_
      rw [show (5 : ℕ) = 2 + 3 by decide, relPow_add]
      exact SetRel.mem_comp.mpr ⟨w₀, relPow_tenseSharp_to_w0 M c₀ y hy,
        relPow_tenseSharp_w0_to_b2 M c₀⟩
    · refine relPow_tenseSharp_mono (by omega : 4 ≤ 5) ?_
      rw [show (4 : ℕ) = 2 + 2 by decide, relPow_add]
      exact SetRel.mem_comp.mpr ⟨w₀, relPow_tenseSharp_to_w0 M c₀ x hx,
        mem_relPow_tenseSharp_symm (relPow_tenseSharp_to_w0 M c₀ y hy)⟩

/-- Lemma `lem:FMsnm-basic` (`main.tex`, Section 3): $\mathfrak{F}(\mathcal{M}, c_0) \models
\Delta^{\le 6} p \to \Delta^{\le 5} p$ (valid for any formula $\varphi$). -/
theorem lem_FMsnm_basic {P : Type*} {t₀ : ℕ} (M : Machine (Fin t₀)) (c₀ : Config (Fin t₀))
    (φ : Formula (Fin 2) P) :
    (chagrovFrame M c₀).ValidOnFrame
      ((Formula.deltaIter 6 φ).imp (Formula.deltaIter 5 φ)) := by
  rw [TenseGeneralFrame.validOnFrame_iff]
  intro V _ w
  simp only [TenseGeneralFrame.satisfies_iff, Formula.kripkeSatisfies_imp]
  intro h6
  rw [Formula.kripkeSatisfies_deltaIter] at h6 ⊢
  obtain ⟨y, _, hy⟩ := h6
  exact ⟨y, chagrovFrame_relPow_tenseSharp_five M c₀ w y, hy⟩

/-- Specialization of `lem_FMsnm_basic` to a propositional variable `p`, matching Lemma
`lem:FMsnm-basic` verbatim. -/
theorem lem_FMsnm_basic_var {P : Type*} {t₀ : ℕ} (M : Machine (Fin t₀)) (c₀ : Config (Fin t₀))
    (p : P) :
    (chagrovFrame M c₀).ValidOnFrame
      ((Formula.deltaIter 6 (.var p)).imp (Formula.deltaIter 5 (.var p))) :=
  lem_FMsnm_basic M c₀ (.var p)

end DiameterFive

end ChagrovGeneralFrame

end Papers.arxiv_2606_31863
