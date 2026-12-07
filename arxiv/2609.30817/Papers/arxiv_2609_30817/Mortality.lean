module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Chandelkar, Samrath Singh Chadha,
   "Quadratic bounds for uncompletable words and matrix mortality", arXiv:2609.30817 (v2),
   https://arxiv.org/abs/2609.30817. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30817.MortalityBridge
public import Papers.arxiv_2609_30817.HubLowerCode
public import Papers.arxiv_2609_30817.HubPaddingStates
import Mathlib.Tactic.Linarith

/-!
# Sharp Quadratic Bounds for Matrix Mortality (`arXiv:2609.30817v2`)

Combines the canonical `Matrix.jointSpectralRadius` and `supportDigraph` upper bound from
`MortalityBridge` with the explicit `(2k - 1)`-state partial deterministic lower-bound family and
its isolated-state zero-padded extensions for every dimension `n ≥ 3` (`padded_binary_family`,
`all_dimensions_quadratic_lower`, `mortality_upper_and_lower`), and links `returnCode` of
`matrices k` to `omittedUniform k` (`returnCode_eq_omitted`).

## Main declarations

* `Papers.arxiv_2609_30817.HubLower.returnCode_eq_omitted`
* `Papers.arxiv_2609_30817.HubLower.binary_cycle_hub`,
  `Papers.arxiv_2609_30817.HubLower.padded_binary_family`
* `Papers.arxiv_2609_30817.HubLower.DimensionState`,
  `Papers.arxiv_2609_30817.HubLower.DimensionState_def`,
  `Papers.arxiv_2609_30817.HubLower.dimensionMatrices`,
  `Papers.arxiv_2609_30817.HubLower.dimensionMatrices_def`,
  `Papers.arxiv_2609_30817.HubLower.all_dimensions_quadratic_lower`,
  `Papers.arxiv_2609_30817.HubLower.mortality_upper_and_lower`

## Source correspondence

* `code-bounds-proof.tex` (,
  , and Section 5).
* `anc/proof/Proof/Mortality.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817.HubLower

open Counter PrefixExtraction Hub

/-- The first-return code `Hub.returnCode (matrices k) (root k hk)` coincides with the uniform
binary code `omittedUniform k`. -/
theorem returnCode_eq_omitted (k : ℕ) (hk : 2 ≤ k) :
    returnCode (matrices k) (root k hk) = omittedUniform k := by
  classical
  ext w
  rw [mem_returnCode (matrices k) (root k hk) (hubHeight k) (isHubRank k hk),
    mem_omittedUniform]
  constructor
  · rintro ⟨t, hv, hf, rfl⟩
    have hlen := first_return_length k hk t hv hf
    have hp := valid_positive (matrices k) (root k hk) t hv
    rw [first_finish hf] at hp
    have hr := (matrix_positive_iff k hk _ _ _).mp hp
    refine ⟨by simpa [label_length] using hlen, ?_⟩
    intro he
    rw [he, root_val, root_block k hk (forbidden k) (forbidden_length k (by omega))] at hr
    simp at hr
  · rintro ⟨hw, hne⟩
    have hrun : run k (free 0) w = some (free 0) := by
      rw [root_block k hk w hw]
      split_ifs with hf
      · exact (hne hf).elim
      · rfl
    have hpos : 0 < wordMatrix (matrices k) w (root k hk) (root k hk) :=
      (matrix_positive_iff k hk w _ _).mpr hrun
    obtain ⟨t, hv, hl, hf⟩ := positive_trace (matrices k) w (root k hk) (root k hk) hpos
    have hlen : t.length = k := by
      rw [← label_length t, hl]
      exact hw
    have hne_t : t ≠ [] := by
      intro ht
      rw [ht, List.length_nil] at hlen
      omega
    obtain ⟨u, v, huv, hu⟩ := split_first t hne_t hf
    have huv_valid : Valid (matrices k) (root k hk) u ∧ Valid (matrices k) (root k hk) v := by
      simpa [huv, first_finish hu] using hv
    have hul := first_return_length k hk u huv_valid.1 hu
    have hvzero : v = [] := by
      have hsum := congrArg List.length huv
      rw [List.length_append, hlen, hul] at hsum
      exact List.length_eq_zero_iff.mp (by omega)
    have htu : t = u := by simpa [hvzero] using huv
    subst htu
    exact ⟨t, hv, hu, hl⟩

/-- The lower-bound matrix family `matrices k` satisfies `CycleHubProperty`. -/
theorem binary_cycle_hub (k : ℕ) (hk : 2 ≤ k) : CycleHubProperty (matrices k) :=
  hub_property_of_connected_rank (matrices k) (root k hk)
    (stronglyConnected k hk) (hubHeight k) (isHubRank k hk)

/-- Zero-padded lower-bound family on `(2k - 1) + extra` states satisfying finite monoid,
`CycleHubProperty`, `SpectralAtMostOne`, and exact lower bound `k^2 + k - 1`. -/
theorem padded_binary_family (k extra : ℕ) (hk : 2 ≤ k) :
    Fintype.card (State k ⊕ Fin extra) = 2 * k - 1 + extra ∧
    (Set.range (wordMatrix (zeroPad (P := Fin extra) (matrices k)))).Finite ∧
    CycleHubProperty (zeroPad (P := Fin extra) (matrices k)) ∧
    SpectralAtMostOne (zeroPad (P := Fin extra) (matrices k)) ∧
    wordMatrix (zeroPad (P := Fin extra) (matrices k)) (witness k) = 0 ∧
    (witness k).length = k ^ 2 + k - 1 ∧
    ∀ w, wordMatrix (zeroPad (P := Fin extra) (matrices k)) w = 0 →
      k ^ 2 + k - 1 ≤ w.length := by
  let _ : Nonempty (State k) := ⟨root k hk⟩
  have hf := zeroPad_finite (P := Fin extra) (matrices k) (finite_monoid k hk)
  have hbase := sharp_binary_family k hk
  refine ⟨?_, hf, zeroPad_graph _ (binary_cycle_hub k hk), finite_products_spectral _ hf,
    (zeroPad_zero_iff _ _).mpr hbase.2.2.2.2.1, hbase.2.2.2.2.2.1, ?_⟩
  · simp [Fintype.card_sum, card_states k (by omega)]
  · intro w hw
    exact hbase.2.2.2.2.2.2 w ((zeroPad_zero_iff _ _).mp hw)

/-- Explicit `n`-state carrier obtained by padding `State ((n + 1) / 2)` with at most one isolated
zero state. -/
abbrev DimensionState (n : ℕ) :=
  State ((n + 1) / 2) ⊕ Fin (n - (2 * ((n + 1) / 2) - 1))

/-- Definitional unfolding of `DimensionState`. -/
theorem DimensionState_def (n : ℕ) :
    DimensionState n = (State ((n + 1) / 2) ⊕ Fin (n - (2 * ((n + 1) / 2) - 1))) := rfl

/-- The explicit two-letter `n × n` matrix family padded by at most one isolated state. -/
def dimensionMatrices (n : ℕ) : Bool → Matrix (DimensionState n) (DimensionState n) ℕ :=
  zeroPad (matrices ((n + 1) / 2))

/-- Definitional unfolding of `dimensionMatrices`. -/
theorem dimensionMatrices_def (n : ℕ) :
    dimensionMatrices n = zeroPad (matrices ((n + 1) / 2)) := rfl

/-- Every dimension `n ≥ 3` has a binary-alphabet family satisfying all upper-bound hypotheses
whose shortest zero product has length at least `n^2 / 4`. -/
theorem all_dimensions_quadratic_lower (n : ℕ) (hn : 3 ≤ n) :
    Fintype.card (DimensionState n) = n ∧
    (Set.range (wordMatrix (dimensionMatrices n))).Finite ∧
    CycleHubProperty (dimensionMatrices n) ∧
    SpectralAtMostOne (dimensionMatrices n) ∧
    wordMatrix (dimensionMatrices n) (witness ((n + 1) / 2)) = 0 ∧
    (witness ((n + 1) / 2)).length = ((n + 1) / 2) ^ 2 + (n + 1) / 2 - 1 ∧
    ∀ w, wordMatrix (dimensionMatrices n) w = 0 → n ^ 2 ≤ 4 * w.length := by
  let k := (n + 1) / 2
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hsmall : 2 * k - 1 ≤ n := by dsimp [k]; omega
  have hlarge : n ≤ 2 * k := by dsimp [k]; omega
  have hpad := padded_binary_family k (n - (2 * k - 1)) hk
  refine ⟨?_, hpad.2.1, hpad.2.2.1, hpad.2.2.2.1, hpad.2.2.2.2.1, hpad.2.2.2.2.2.1, ?_⟩
  · change Fintype.card (State k ⊕ Fin (n - (2 * k - 1))) = n
    rw [hpad.1]
    omega
  · intro w hw
    have hl := hpad.2.2.2.2.2.2 w hw
    have hsquare : n ^ 2 ≤ (2 * k) ^ 2 := Nat.pow_le_pow_left hlarge 2
    have hpos : 1 ≤ k ^ 2 + k := by nlinarith
    have hsub : k ^ 2 + k - 1 + 1 = k ^ 2 + k := Nat.sub_add_cancel hpos
    nlinarith

/-- Combined quadratic mortality upper and lower bounds:
1. Any finite family of nonnegative matrices with `Matrix.jointSpectralRadius ≤ 1` and a cycle
   hub in every SCC of `supportDigraph` admits a zero product of length at most `4n^2 - 3n`.
2. Every dimension `n ≥ 3` admits an explicit binary-alphabet family `dimensionMatrices n`
   satisfying the exact same `supportDigraph` SCC and `Matrix.jointSpectralRadius ≤ 1` hypotheses
   whose shortest zero product has length at least `n^2 / 4`. -/
theorem mortality_upper_and_lower.{u, v} :
    (∀ {α : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q] [Finite α] [Nonempty α]
      (B : α → Matrix Q Q ℕ),
      (∀ C : (supportDigraph B).SCC,
        ∃ q ∈ C.carrier, ((supportDigraph B).induce (C.carrier \ {q})).IsAcyclic) →
      Matrix.jointSpectralRadius (realMatrixSet B) ≤ 1 →
      (∃ z : List α, wordMatrix B z = 0) →
      ∃ w : List α, w.length ≤ 4 * (Fintype.card Q) ^ 2 - 3 * Fintype.card Q ∧
        wordMatrix B w = 0) ∧
    (∀ n : ℕ, 3 ≤ n →
      Fintype.card (DimensionState n) = n ∧
      (Set.range (wordMatrix (dimensionMatrices n))).Finite ∧
      (∀ C : (supportDigraph (dimensionMatrices n)).SCC,
        ∃ q ∈ C.carrier,
          ((supportDigraph (dimensionMatrices n)).induce (C.carrier \ {q})).IsAcyclic) ∧
      Matrix.jointSpectralRadius (realMatrixSet (dimensionMatrices n)) ≤ 1 ∧
      wordMatrix (dimensionMatrices n) (witness ((n + 1) / 2)) = 0 ∧
      (witness ((n + 1) / 2)).length = ((n + 1) / 2) ^ 2 + (n + 1) / 2 - 1 ∧
      ∀ w, wordMatrix (dimensionMatrices n) w = 0 → n ^ 2 ≤ 4 * w.length) := by
  refine ⟨fun B hcycle hjsr hmortal ↦ mortality_quadratic_jsr B hcycle hjsr hmortal, fun n hn ↦ ?_⟩
  obtain ⟨hcard, hfin, hcy, hsp, hkill, hlen, hlower⟩ := all_dimensions_quadratic_lower n hn
  exact ⟨hcard, hfin, (cycleHubProperty_iff_scc_isAcyclic _).mp hcy,
    (jointSpectralRadius_realMatrixSet_le_one_iff _).mpr hsp, hkill, hlen, hlower⟩

end Papers.arxiv_2609_30817.HubLower
