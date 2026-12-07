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

public import Papers.arxiv_2604_15698.LossySourceCoding

/-!
# Operational Joint Source–Channel Coding Definitions

Core block-code, induced-channel, expected-distortion, and operational achievability definitions
for multi-letter `(m, n)` joint source–channel separation underlying Section VII.A and Appendix A.6
of Jianfeng Xu, *Rate-Distortion Theory for Deductive Sources under Closure Fidelity*
(`arXiv:2604.15698v4`):

- `JointSourceChannelCode`, `jscInducedChannel`, `jscBlockExpectedDistortion`,
  `IsDistortionAchievable`, and their definitional unfolding lemmas.

## Main declarations

- `Papers.arxiv_2604_15698.JointSourceChannelCode`,
  `Papers.arxiv_2604_15698.jscInducedChannel`,
  `Papers.arxiv_2604_15698.jscBlockExpectedDistortion`,
  `Papers.arxiv_2604_15698.IsDistortionAchievable`.

## Source correspondence

- Section VII.A (`main.tex:1723-1855`) and Appendix A.6 (`main.tex:2929-2974`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory ProbabilityTheory

namespace Papers.arxiv_2604_15698

/-! ### Multi-letter `(m, n)` joint source–channel codes and achievability -/

section OperationalCodingDefinitions

/-- Joint `(m, n)` source–channel block code mapping `m` source symbols to `n` channel inputs and
decoding `n` channel outputs back to `m` source reconstructions. -/
@[ext]
structure JointSourceChannelCode (X Y S : Type*) (m n : ℕ) where
  /-- Joint source–channel encoder `(Fin m → S) → (Fin n → X)`. -/
  encoder : (Fin m → S) → (Fin n → X)
  /-- Joint source–channel decoder `(Fin n → Y) → (Fin m → S)`. -/
  decoder : (Fin n → Y) → (Fin m → S)

/-- End-to-end `m`-letter block transition channel `(Fin m → S) → PMF (Fin m → S)` induced by
transmitting `C.encoder x` across `dmcExtend n W` and applying `C.decoder`. -/
def jscInducedChannel {X Y S : Type*} {m n : ℕ} (W : DiscreteChannel X Y)
    (C : JointSourceChannelCode X Y S m n) : DiscreteChannel (Fin m → S) (Fin m → S) :=
  fun x ↦ (dmcExtend n W (C.encoder x)).map C.decoder

theorem jscInducedChannel_def {X Y S : Type*} {m n : ℕ} (W : DiscreteChannel X Y)
    (C : JointSourceChannelCode X Y S m n) :
    jscInducedChannel W C = fun x ↦ (dmcExtend n W (C.encoder x)).map C.decoder := by
  cases C; unfold jscInducedChannel; rfl

/-- Expected per-letter distortion achieved by `C : JointSourceChannelCode X Y S m n` under i.i.d.
source `P_O^⊗m` and discrete memoryless channel `W^⊗n`. -/
def jscBlockExpectedDistortion {X Y S : Type*} [Fintype S] [Fintype Y] (d : S → S → ℝ)
    (P_O : PMF S) (W : DiscreteChannel X Y) {m n : ℕ} (C : JointSourceChannelCode X Y S m n) : ℝ :=
  ∑ x : Fin m → S, (PMF.pi (fun _ : Fin m ↦ P_O) x).toReal *
    ∑ y : Fin n → Y, (dmcExtend n W (C.encoder x) y).toReal * blockDistortion d m x (C.decoder y)

theorem jscBlockExpectedDistortion_def {X Y S : Type*} [Fintype S] [Fintype Y] (d : S → S → ℝ)
    (P_O : PMF S) (W : DiscreteChannel X Y) {m n : ℕ} (C : JointSourceChannelCode X Y S m n) :
    jscBlockExpectedDistortion d P_O W C =
      ∑ x : Fin m → S, (PMF.pi (fun _ : Fin m ↦ P_O) x).toReal *
        ∑ y : Fin n → Y, (dmcExtend n W (C.encoder x) y).toReal *
          blockDistortion d m x (C.decoder y) := by
  cases C; unfold jscBlockExpectedDistortion; rfl

/-- Operational achievability of distortion level `D` at channel-use ratio `κ = n / m` over channel
`W` for i.i.d. source `P_O`, reconstruction alphabet `S_hat`, and single-letter distortion `d`. -/
def IsDistortionAchievable {X Y S : Type*} [Fintype S] [Fintype Y] (W : DiscreteChannel X Y)
    (S_hat : Finset S) (d : S → S → ℝ) (P_O : PMF S) (κ D : ℝ) : Prop :=
  ∀ ε > 0, ∀ M₀ : ℕ, ∃ m n : ℕ, M₀ ≤ m ∧ 1 ≤ m ∧ (n : ℝ) ≤ κ * (m : ℝ) ∧
    ∃ C : JointSourceChannelCode X Y S m n,
      (∀ y i, C.decoder y i ∈ S_hat) ∧ jscBlockExpectedDistortion d P_O W C ≤ D + ε

theorem isDistortionAchievable_def {X Y S : Type*} [Fintype S] [Fintype Y] (W : DiscreteChannel X Y)
    (S_hat : Finset S) (d : S → S → ℝ) (P_O : PMF S) (κ D : ℝ) :
    IsDistortionAchievable W S_hat d P_O κ D =
      (∀ ε > 0, ∀ M₀ : ℕ, ∃ m n : ℕ, M₀ ≤ m ∧ 1 ≤ m ∧ (n : ℝ) ≤ κ * (m : ℝ) ∧
        ∃ C : JointSourceChannelCode X Y S m n,
          (∀ y i, C.decoder y i ∈ S_hat) ∧ jscBlockExpectedDistortion d P_O W C ≤ D + ε) := by
  unfold IsDistortionAchievable; rfl

end OperationalCodingDefinitions

end Papers.arxiv_2604_15698

end
