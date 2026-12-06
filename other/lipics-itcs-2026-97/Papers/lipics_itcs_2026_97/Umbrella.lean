module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanyi Liu and Rafael Pass, "One-Way Functions
   and Boundary Hardness of Randomized Time-Bounded Kolmogorov Complexity", lipics-itcs-2026-97,
   DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.97. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2026_97.BoundaryDetToOWF
public import Papers.lipics_itcs_2026_97.BoundaryToOWF
public import Papers.lipics_itcs_2026_97.Defs
public import Papers.lipics_itcs_2026_97.Derandomization
public import Papers.lipics_itcs_2026_97.LanguageCompression
public import Papers.lipics_itcs_2026_97.OWFToBoundary
public import Papers.lipics_itcs_2026_97.RandomizedKolmogorov
public import Papers.lipics_itcs_2026_97.WorstToAvg

/-!
# One-Way Functions and Boundary Hardness of Randomized Time-Bounded Kolmogorov Complexity

Formalization of Yanyi Liu, *"One-Way Functions and Boundary Hardness of Randomized Time-Bounded
Kolmogorov Complexity"* (LIPIcs ITCS 2026, DOI `10.4230/LIPIcs.ITCS.2026.97`).

## Main Results

* **Theorem 1.1 (`theorem_1_1` / `theorem_4_2`)**: Assuming $\exists \varepsilon > 0,\ \mathrm{E}
  \nsubseteq \mathrm{ioSIZE}[2^{\varepsilon n}]$, one-way functions exist if and only if
  $\mathrm{boundary\text{-}MINK}^{\mathrm{poly}} \notin \mathrm{ioBPP}$.
* **Theorem 1.2 (`theorem_1_2` / `theorem_4_1`)**: Unconditionally, one-way functions exist if and
  only if $\mathrm{boundary\text{-}MINrK}^{\mathrm{poly}} \notin \mathrm{ioBPP}$.
* **Theorem 1.3 (`theorem_1_3` / `theorem_5_2`)**: Assuming $\exists \varepsilon > 0,\ \mathrm{E}
  \nsubseteq \mathrm{ioSIZE}[2^{\varepsilon n}]$, $\mathrm{MINK}^{\mathrm{poly}} \notin
  \mathrm{BPP}$ if and only if $\mathrm{MINK}^{\mathrm{poly}} \notin \mathrm{AvgBPP}$ (which in
  turn implies $\mathrm{NP} \nsubseteq \mathrm{AvgBPP}$).
* **Theorem 1.4 (`theorem_1_4` / `theorem_5_1`)**: Unconditionally,
  $\mathrm{MINrK}^{\mathrm{poly}} \notin \mathrm{P}$ if and only if
  $\mathrm{MINrK}^{\mathrm{poly}} \notin \mathrm{AvgP}$.
* **Theorem 2.3 (`theorem_2_3`)**: Yao's hardness amplification from weak to strong one-way
  functions (re-exported from `Cslib.Crypto.WeakOneWay.exists_oneWay`).
* **Theorem 2.5 (`theorem_2_5`)**: Language compression for `PromiseBPP` promise problems via
  randomized binary arithmetic coding.
* **Theorem 4.3 (`theorem_4_3`)**: `boundary-MINrK^{poly} ∉ ioPromiseBPP` implies a weak one-way
  function.
* **Theorem 4.6 (`theorem_4_6`)**: Under `E_not_subset_ioSIZE`, `boundary-MINK^{poly} ∉
  ioPromiseBPP` implies a weak one-way function.
* **Theorem 4.7 (`theorem_4_7`)**: Existence of one-way functions implies
  `boundary-MINrK^{poly} ∉ ioPromiseBPP` (and `boundaryMINKPolyNotIn_ioPromiseBPP_of_oneWay`
  establishes `boundary-MINK^{poly} ∉ ioPromiseBPP`).

All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.lipics_itcs_2026_97

open Turing.MultiTapeTM Cslib.Complexity Cslib.Kolmogorov

/-- **Theorem 1.1** (restated as Theorem 4.2): Assuming
`∃ ε > 0, E ⊈ ioSIZE[2^{ε n}]`, one-way functions exist if and only if
`boundary-MINK^{poly} ∉ ioPromiseBPP`. -/
theorem theorem_1_1 (hE : E_not_subset_ioSIZE) :
    (∃ f : List Bool → List Bool, OneWay f) ↔ boundaryMINKPolyNotIn ioPromiseBPP :=
  theorem_4_2 hE

/-- **Theorem 1.2** (restated as Theorem 4.1): Unconditionally, one-way functions exist if and only
if `boundary-MINrK^{poly} ∉ ioPromiseBPP`. -/
theorem theorem_1_2 :
    (∃ f : List Bool → List Bool, OneWay f) ↔ boundaryMINrKPolyNotIn ioPromiseBPP :=
  theorem_4_1

/-- **Theorem 1.3** (restated as Theorem 5.2, together with its `NP ⊈ AvgBPP` consequence):
Assuming `∃ ε > 0, E ⊈ ioSIZE[2^{ε n}]`, `MINK^{poly} ∉ PromiseBPP` if and only if
`MINK^{poly} ∉ AvgBPP`, and the latter implies `NP ⊈ AvgBPP`. -/
theorem theorem_1_3 (hE : E_not_subset_ioSIZE) :
    (MINKPolyNotIn (PromiseBPP encBits) ↔ MINKPolyNotIn AvgBPP) ∧
      (MINKPolyNotIn AvgBPP →
        ¬ ∀ L : Set (List Bool), L ∈ NP encBits → PromiseProblem.ofSet L ∈ AvgBPP) :=
  ⟨theorem_5_2 hE, not_NP_subset_AvgBPP_of_MINKPolyNotIn⟩

/-- **Theorem 1.4** (restated as Theorem 5.1): Unconditionally,
`MINrK^{poly} ∉ PromiseP` if and only if `MINrK^{poly} ∉ AvgP`. -/
theorem theorem_1_4 :
    MINrKPolyNotIn (PromiseP encBits) ↔ MINrKPolyNotIn AvgP :=
  theorem_5_1

/-- Non-vacuity witness for `boundaryMINrK`: for every valid polynomial pair `(t₁, t₂)` and every
length `n`, `(boundaryMINrK t₁ t₂ h₁₂).no` is nonempty. -/
theorem exists_mem_boundaryMINrK_no (t₁ t₂ : ℕ → ℕ) (h₁₂ : ∀ n, t₁ n ≤ t₂ n) (n : ℕ) :
    ∃ x : List Bool, x.length = n ∧ x ∈ (boundaryMINrK t₁ t₂ h₁₂).no :=
  exists_mem_MINrK_no t₁ t₂ h₁₂ n

/-- Non-vacuity witness for `boundaryMINK`: for every valid time-bound pair `(t₁, t₂)` and every
length `n`, `(boundaryMINK t₁ t₂ h₁₂).no` is nonempty. -/
theorem exists_mem_boundaryMINK_no (t₁ t₂ : ℕ → ℕ) (h₁₂ : ∀ n, t₁ n ≤ t₂ n) (n : ℕ) :
    ∃ x : List Bool, x.length = n ∧ x ∈ (boundaryMINK t₁ t₂ h₁₂).no := by
  obtain ⟨x, hx, hK⟩ := exists_length_eq_le_timeBounded t₂ n
  refine ⟨x, hx, ?_⟩
  rw [mem_boundaryMINK_no, hx]
  exact hK.trans le_self_add

end Papers.lipics_itcs_2026_97
