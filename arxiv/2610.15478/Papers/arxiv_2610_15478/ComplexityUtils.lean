module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Dépernet, Engel Lefaucheux,
   "Execution-Time Opacity in (Controllable) Timed Automata is Hard", arXiv:2610.15478,
   https://arxiv.org/abs/2610.15478, DOI: https://doi.org/10.4204/EPTCS.454.7. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.EXPSPACE
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Computability.Complexity.Classes.Space.Quantitative
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complexity Class Definitions and Padding/Closure Utilities

This module defines `coNEXP`, hardness, and completeness for `NEXP`, `coNEXP`, and `EXPSPACE`
directly on top of `Cslib.Complexity.NEXP`, `Cslib.Complexity.EXPSPACE`, and
`Cslib.Complexity.PolyTimeHard` / `PolyTimeComplete`, together with the closure and exponential-
padding bridges used for the upper and lower bounds of `arXiv:2610.15478`:

- `coNEXP`, `NEXPHard`, `NEXPComplete`, `coNEXPHard`, `coNEXPComplete`, `EXPSPACEHard`,
  `EXPSPACEComplete`.
- Closure under polynomial-time many-one reductions (`polyTimeReducible_mem_NEXP`,
  `polyTimeReducible_mem_coNEXP`, `polyTimeReducible_mem_EXPSPACE`).
- Unconditional exponential-certificate `NEXP` membership (`setOf_exists_polyTime_mem_NEXP`).
- Unconditional exponential-padding `EXPSPACE` membership (`preimage_pad_pair_mem_EXPSPACE`).
-/

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

public section

namespace Papers.arxiv_2610_15478

/-! ### Complexity class definitions (`coNEXP`, hardness, completeness) -/

/-- The class `coNEXP`: problems whose complement lies in `Cslib.Complexity.NEXP`. -/
@[expose] def coNEXP {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  { A | Aᶜ ∈ NEXP enc }

theorem mem_coNEXP {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ coNEXP enc ↔ Aᶜ ∈ NEXP enc :=
  Iff.rfl

/-- Every problem in `NEXP` reduces to `B` in polynomial time. -/
abbrev NEXPHard {β : Type} (encB : β ↪ List Bool) (B : Set β) : Prop :=
  PolyTimeHard (fun {_} enc ↦ NEXP enc) encB B

/-- `B` is in `NEXP` and every problem in `NEXP` reduces to `B` in polynomial time. -/
abbrev NEXPComplete {β : Type} (encB : β ↪ List Bool) (B : Set β) : Prop :=
  PolyTimeComplete (fun {_} enc ↦ NEXP enc) encB B

/-- Every problem in `coNEXP` reduces to `B` in polynomial time. -/
abbrev coNEXPHard {β : Type} (encB : β ↪ List Bool) (B : Set β) : Prop :=
  PolyTimeHard @coNEXP encB B

/-- `B` is in `coNEXP` and every problem in `coNEXP` reduces to `B` in polynomial time. -/
abbrev coNEXPComplete {β : Type} (encB : β ↪ List Bool) (B : Set β) : Prop :=
  PolyTimeComplete @coNEXP encB B

/-- Every problem in `EXPSPACE` reduces to `B` in polynomial time. -/
abbrev EXPSPACEHard {β : Type} (encB : β ↪ List Bool) (B : Set β) : Prop :=
  PolyTimeHard (fun {_} enc ↦ EXPSPACE enc) encB B

/-- `B` is in `EXPSPACE` and every problem in `EXPSPACE` reduces to `B` in polynomial time. -/
abbrev EXPSPACEComplete {β : Type} (encB : β ↪ List Bool) (B : Set β) : Prop :=
  PolyTimeComplete (fun {_} enc ↦ EXPSPACE enc) encB B

/-- Complement of a `NEXP`-hard problem is `coNEXP`-hard. -/
theorem coNEXPHard_of_compl_NEXPHard {β : Type} {encB : β ↪ List Bool} {B : Set β}
    (h : NEXPHard encB Bᶜ) : coNEXPHard encB B := by
  intro α encA A hA
  have hred := h encA Aᶜ hA
  simpa only [compl_compl] using hred.compl

/-- `coNEXP`-hardness transfers along polynomial-time reductions. -/
theorem coNEXPHard_trans {β γ : Type} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {B : Set β} {C : Set γ} (hB : coNEXPHard encB B) (hBC : PolyTimeReducible encB encC B C) :
    coNEXPHard encC C :=
  PolyTimeHard.trans hB hBC

/-- `EXPSPACE`-hardness transfers along polynomial-time reductions. -/
theorem EXPSPACEHard_trans {β γ : Type} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {B : Set β} {C : Set γ} (hB : EXPSPACEHard encB B) (hBC : PolyTimeReducible encB encC B C) :
    EXPSPACEHard encC C :=
  PolyTimeHard.trans hB hBC

/-! ### Exponential padding and verifier helpers -/

/-- **Unconditional `NEXP` membership via an exponential-length polynomial-time verifier**:
if `V : α × List Bool → Bool` is polynomial-time computable in `(a, w)` and `f : ℕ → ℕ` is
polynomial-time in unary with `n ≤ f n`, then `{a | ∃ w, w.length = 2 ^ f |enc a| ∧ V (a, w)}`
lies in `NEXP enc`. -/
theorem setOf_exists_polyTime_mem_NEXP {α : Type} {enc : α ↪ List Bool}
    {V : α × List Bool → Bool} (hV : ComputableInPolyTime V (encPair enc encBits) encBool)
    {f : ℕ → ℕ} (hf : ComputableInPolyTime f encUnary encUnary) (hn : ∀ n, n ≤ f n) :
    { a : α | ∃ w : List Bool, w.length = 2 ^ f (enc a).length ∧ V (a, w) = true } ∈ NEXP enc := by
  obtain ⟨Cℓ, hℓ⟩ :=
    (hf.comp (ComputableInPolyTime.encoding_length enc)).exists_computableInO_unary_two_pow
  obtain ⟨TV, SV, hTV, -, hVO⟩ := hV.exists_computableInO
  obtain ⟨cV, dV, hcV⟩ := hTV.exists_le
  have hfp : PolynomiallyBounded f := hf.polynomiallyBounded
  let H : ℕ → ℕ := fun n ↦ 2 * f n + dV * (f n + 3) + 2
  have hH_poly : PolynomiallyBounded H := by
    dsimp only [H]; fun_prop
  refine NTIME_two_pow_subset_NEXP hH_poly ?_
  refine setOf_exists_mem_NTIME (C := Cℓ + cV + 3) hℓ hVO fun a w hw ↦ ?_
  set n := (enc a).length
  set m := f n
  have hnm : n ≤ m := hn n
  have hpow_m : m < 2 ^ m := Nat.lt_two_pow_self
  have hlen_pair : (encPair enc encBits (a, w)).length + 1 ≤ 2 ^ (m + 3) := by
    simp only [length_encPair, encBits_apply, hw]
    have : 2 * n + 2 ≤ 2 ^ (m + 2) := by
      have : n + 1 ≤ 2 ^ m := by omega
      calc 2 * n + 2 = 2 * (n + 1) := by ring
        _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 this
        _ ≤ 2 ^ (m + 2) := by
          rw [pow_add]; nlinarith [Nat.one_le_two_pow (n := m)]
    rw [pow_add]; nlinarith [Nat.one_le_two_pow (n := m)]
  have hTV_le : TV (a, w) ≤ cV * 2 ^ (dV * (m + 3)) := by
    refine (hcV (a, w)).trans (Nat.mul_le_mul_left cV ?_)
    calc ((encPair enc encBits (a, w)).length + 1) ^ dV
        ≤ (2 ^ (m + 3)) ^ dV := Nat.pow_le_pow_left hlen_pair dV
      _ = 2 ^ (dV * (m + 3)) := by rw [← pow_mul, Nat.mul_comm]
  have h4_eq : 4 ^ m = 2 ^ (2 * m) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have h2n_le : 2 ^ n ≤ 2 ^ H n :=
    Nat.pow_le_pow_right (by norm_num) (by dsimp [H]; nlinarith)
  have h22m_le : 2 ^ (2 * m) ≤ 2 ^ H n :=
    Nat.pow_le_pow_right (by norm_num) (by dsimp [H]; nlinarith)
  have h2dV_le : 2 ^ (dV * (m + 3)) ≤ 2 ^ H n :=
    Nat.pow_le_pow_right (by norm_num) (by dsimp [H]; nlinarith)
  have hTV_le' : TV (a, w) ≤ cV * 2 ^ H n := hTV_le.trans (Nat.mul_le_mul_left cV h2dV_le)
  have hn_le : n ≤ 2 ^ H n := le_trans (by omega : n ≤ 2 ^ m)
    (Nat.pow_le_pow_right (by norm_num) (by dsimp [H]; nlinarith))
  have hCℓ_le : Cℓ * 2 ^ n ≤ Cℓ * 2 ^ H n := Nat.mul_le_mul_left Cℓ h2n_le
  simp only [Function.comp_apply]
  change n + (Cℓ * 2 ^ n + 4 ^ m) + TV (a, w) ≤ _
  rw [h4_eq]
  nlinarith

/-- **Unconditional `EXPSPACE` membership via exponential padding of a `PSPACE` predicate on
paired inputs `(a, pad)`**: if `B ∈ PSPACE (encPair enc encBits)` and `f : ℕ → ℕ` is polynomial-time
in unary with `n ≤ f n`, then `{a | (a, List.replicate (2 ^ f |enc a|) true) ∈ B} ∈ EXPSPACE enc`.
-/
theorem preimage_pad_pair_mem_EXPSPACE {α : Type} {enc : α ↪ List Bool}
    {B : Set (α × List Bool)} (hB : B ∈ PSPACE (encPair enc encBits))
    {f : ℕ → ℕ} (hf : ComputableInPolyTime f encUnary encUnary) (hn : ∀ n, n ≤ f n) :
    { a : α | (a, List.replicate (2 ^ f (enc a).length) true) ∈ B } ∈ EXPSPACE enc := by
  obtain ⟨Cℓ, hℓ⟩ :=
    (hf.comp (ComputableInPolyTime.encoding_length enc)).exists_computableInO_unary_two_pow
  obtain ⟨hdec, T_B, S_B, hdecO, hSB, hBiff⟩ := mem_PSPACE_iff_computableInO.mp hB
  obtain ⟨cB, dB, hcB⟩ := hSB.exists_le
  have hcast : ComputableInO (fun n : ℕ ↦ List.replicate n true) encUnary encBits
      (fun n ↦ (encUnary n).length) (fun n ↦ (encUnary n).length) :=
    ComputableInO.of_linear (.of_eq (f := fun n ↦ List.replicate n true)
      (encIn := encUnary) (encMid := encBits) fun _ ↦ rfl)
  have hpadBits := hcast.comp hℓ
  let g : α → α × List Bool := fun a ↦ (a, List.replicate (2 ^ f (enc a).length) true)
  have hg := (ComputableInO.of_linear (.of_eq (f := id) (encIn := enc) (encMid := enc)
    fun _ ↦ rfl)).prod hpadBits
  have hcomp := hdecO.comp hg
  have hfp : PolynomiallyBounded f := hf.polynomiallyBounded
  let H : ℕ → ℕ := fun n ↦ f n + dB * (f n + 3) + 4
  have hH_poly : PolynomiallyBounded H := by
    dsimp only [H]; fun_prop
  have hset : { a : α | g a ∈ B } = { a : α | hdec (g a) = true } := by
    ext a; exact hBiff (g a)
  rw [hset]
  refine DSPACE_two_pow_subset_EXPSPACE hH_poly ?_
  refine DSPACE_mono_of_le_mul_add (C := Cℓ + cB + 4) (s₁ := fun n ↦ (Cℓ + cB + 4) * 2 ^ H n)
    (fun n ↦ Nat.le_add_right _ _) ?_
  refine setOf_mem_DSPACE_of_computableInO hcomp fun a ↦ ?_
  set n := (enc a).length
  set m := f n
  have hnm : n ≤ m := hn n
  have hpow_m : m < 2 ^ m := Nat.lt_two_pow_self
  have hlen_g : (encPair enc encBits (g a)).length + 1 ≤ 2 ^ (m + 3) := by
    simp only [g, length_encPair, encBits_apply, List.length_replicate]
    have : 2 * n + 2 ≤ 2 ^ (m + 2) := by
      have : n + 1 ≤ 2 ^ m := by omega
      calc 2 * n + 2 = 2 * (n + 1) := by ring
        _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 this
        _ ≤ 2 ^ (m + 2) := by
          rw [pow_add]; nlinarith [Nat.one_le_two_pow (n := m)]
    rw [pow_add]; nlinarith [Nat.one_le_two_pow (n := m)]
  have hSB_le : S_B (g a) ≤ cB * 2 ^ (dB * (m + 3)) := by
    refine (hcB (g a)).trans (Nat.mul_le_mul_left cB ?_)
    calc ((encPair enc encBits (g a)).length + 1) ^ dB
        ≤ (2 ^ (m + 3)) ^ dB := Nat.pow_le_pow_left hlen_g dB
      _ = 2 ^ (dB * (m + 3)) := by rw [← pow_mul, Nat.mul_comm]
  have h2n_le : 2 ^ n ≤ 2 ^ H n :=
    Nat.pow_le_pow_right (by norm_num) (by dsimp [H]; nlinarith)
  have h2m_le : 2 ^ m ≤ 2 ^ H n :=
    Nat.pow_le_pow_right (by norm_num) (by dsimp [H]; nlinarith)
  have h2dB_le : 2 ^ (dB * (m + 3)) ≤ 2 ^ H n :=
    Nat.pow_le_pow_right (by norm_num) (by dsimp [H]; nlinarith)
  have hSB_le' : S_B (g a) ≤ cB * 2 ^ H n := hSB_le.trans (Nat.mul_le_mul_left cB h2dB_le)
  have hCℓ_le : Cℓ * 2 ^ n ≤ Cℓ * 2 ^ H n := Nat.mul_le_mul_left Cℓ h2n_le
  have hn_le : n ≤ 2 ^ H n := le_trans (by omega : n ≤ 2 ^ m) h2m_le
  simp only [encUnary_apply, List.length_replicate, Function.comp_apply, id_eq]
  change n + (Cℓ * 2 ^ n + 2 ^ m + 2 ^ m) + S_B (g a) ≤ _
  nlinarith

/-! ### Closure under polynomial-time many-one reductions -/

/-- `NEXP` is closed under polynomial-time many-one reductions. -/
theorem polyTimeReducible_mem_NEXP {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} {B : Set β} (hAB : PolyTimeReducible encA encB A B) (hB : B ∈ NEXP encB) :
    A ∈ NEXP encA := by
  obtain ⟨f, hf, hred⟩ := hAB
  obtain ⟨k, hk⟩ := mem_NEXP_iff.mp hB
  obtain ⟨V, cV, hVO, hViff⟩ := exists_verifier_of_mem_NTIME hk
  obtain ⟨cL, dL, hcL⟩ := hf.polyBounded_length.exists_le
  let g : ℕ → ℕ := fun n ↦ n + (cL * (n + 1) ^ dL) ^ k + cV + 2
  have hg_pt : ComputableInPolyTime g encUnary encUnary := by
    dsimp only [g]; fun_prop
  have hV_pt : ComputableInPolyTime (fun p : α × List Bool ↦ V (f p.1, p.2))
      (encPair encA encBits) encBool := by
    have hV_poly : ComputableInPolyTime V (encPair encB encBits) encBool :=
      hVO.computableInPolyTime
        ⟨fun n ↦ n, by fun_prop, fun _ ↦ le_rfl⟩
        ⟨fun n ↦ n, by fun_prop, fun _ ↦ le_rfl⟩
    exact hV_poly.comp ((hf.comp (ComputableInPolyTime.fst encA encBits)).prod
      (ComputableInPolyTime.snd encA encBits))
  have hmem := setOf_exists_polyTime_mem_NEXP hV_pt hg_pt (fun n ↦ by dsimp [g]; omega)
  have hset : A = { a : α | ∃ w : List Bool,
      w.length = 2 ^ g (encA a).length ∧ V (f a, w) = true } := by
    ext a
    rw [hred a, Set.mem_ofPred_eq]
    have hL : cV * 2 ^ (encB (f a)).length ^ k + cV ≤ 2 ^ g (encA a).length := by
      have hlen : (encB (f a)).length ≤ cL * ((encA a).length + 1) ^ dL := hcL a
      have hpow1 : 2 ^ (encB (f a)).length ^ k ≤ 2 ^ (cL * ((encA a).length + 1) ^ dL) ^ k :=
        Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_left hlen k)
      have h2cV_le : 2 * cV ≤ 2 ^ (cV + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_left 2 Nat.lt_two_pow_self.le
      have h1 : 1 ≤ 2 ^ (cL * ((encA a).length + 1) ^ dL) ^ k := Nat.one_le_two_pow
      calc cV * 2 ^ (encB (f a)).length ^ k + cV
          ≤ cV * 2 ^ (cL * ((encA a).length + 1) ^ dL) ^ k +
              cV * 2 ^ (cL * ((encA a).length + 1) ^ dL) ^ k := by
            gcongr; exact Nat.le_mul_of_pos_right cV h1
        _ = (2 * cV) * 2 ^ (cL * ((encA a).length + 1) ^ dL) ^ k := by ring
        _ ≤ 2 ^ (cV + 1) * 2 ^ (cL * ((encA a).length + 1) ^ dL) ^ k :=
          Nat.mul_le_mul_right _ h2cV_le
        _ = 2 ^ ((cV + 1) + (cL * ((encA a).length + 1) ^ dL) ^ k) := (pow_add ..).symm
        _ ≤ 2 ^ g (encA a).length := Nat.pow_le_pow_right (by norm_num) (by dsimp [g]; omega)
    exact hViff (f a) (2 ^ g (encA a).length) hL
  rwa [hset]

/-- `coNEXP` is closed under polynomial-time many-one reductions. -/
theorem polyTimeReducible_mem_coNEXP {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} {B : Set β} (hAB : PolyTimeReducible encA encB A B) (hB : B ∈ coNEXP encB) :
    A ∈ coNEXP encA :=
  polyTimeReducible_mem_NEXP hAB.compl hB

/-- `EXPSPACE` is closed under polynomial-time many-one reductions. -/
theorem polyTimeReducible_mem_EXPSPACE {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} {B : Set β} (hAB : PolyTimeReducible encA encB A B) (hB : B ∈ EXPSPACE encB) :
    A ∈ EXPSPACE encA := by
  classical
  obtain ⟨f, hf, hred⟩ := hAB
  obtain ⟨k, hk⟩ := mem_EXPSPACE_iff.mp hB
  obtain ⟨T_B, hBO⟩ := computableInO_indicator_of_mem_DSPACE hk
  obtain ⟨T_f, S_f, -, hSf, hfO⟩ := hf.exists_computableInO
  obtain ⟨cL, dL, hcL⟩ := (hSf.add hf.polyBounded_length).exists_le
  have hcomp := hBO.comp hfO
  let H : ℕ → ℕ := fun n ↦ cL * (n + 1) ^ dL + (cL * (n + 1) ^ dL) ^ k + 2
  have hH_poly : PolynomiallyBounded H := by
    dsimp only [H]; fun_prop
  have hset : A = { a : α | indicator B (f a) = true } := by
    ext a; simp [hred a, indicator]
  rw [hset]
  refine DSPACE_two_pow_subset_EXPSPACE hH_poly ?_
  refine setOf_mem_DSPACE_of_computableInO hcomp fun a ↦ ?_
  have hca := hcL a
  set M := cL * ((encA a).length + 1) ^ dL
  have h1 : S_f a ≤ 2 ^ (M + M ^ k) :=
    (show S_f a ≤ M + M ^ k by omega).trans Nat.lt_two_pow_self.le
  have h2 : 2 ^ (encB (f a)).length ^ k ≤ 2 ^ (M + M ^ k) :=
    Nat.pow_le_pow_right (by norm_num)
      ((Nat.pow_le_pow_left (by omega : (encB (f a)).length ≤ M) k).trans (Nat.le_add_left ..))
  have h3 : 2 ^ (M + M ^ k) + 2 ^ (M + M ^ k) ≤ 2 ^ H (encA a).length := by
    have : 2 ^ (M + M ^ k) + 2 ^ (M + M ^ k) = 2 ^ (M + M ^ k + 1) := by
      rw [← two_mul, pow_succ']
    rw [this]; exact Nat.pow_le_pow_right (by norm_num) (by dsimp [H, M]; omega)
  omega

end Papers.arxiv_2610_15478
