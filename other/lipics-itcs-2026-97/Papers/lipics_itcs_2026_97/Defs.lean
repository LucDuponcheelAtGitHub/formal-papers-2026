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

public import CslibFrontier.Computability.Complexity.Classes.BPP.WorstCaseHardness
public import CslibFrontier.Computability.Complexity.Classes.Promise.Probabilistic
public import CslibFrontier.Crypto.Computational.OneWay.Amplification
public import Papers.lipics_itcs_2026_97.RandomizedKolmogorov
import CslibFrontier.Computability.Complexity.Classes.BPP.Amplification
import CslibFrontier.Computability.Kolmogorov.MINKT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for One-Way Functions and Boundary Hardness of `(r)K^poly`

This module defines the paper's cryptographic, compression, average-case, and Kolmogorov complexity
notions on top of `CslibFrontier`:

* One-way functions (`OneWay`, `WeakOneWayAt`, `WeakOneWay`) and Yao's hardness amplification
  (`exists_oneWay_of_weakOneWay`, Theorem 2.3), directly reusing `Cslib.Crypto`.
* Sparsity and language compression schemes for promise problems (`IsSparseAt`,
  `AdmitsLanguageCompression`, Definition 2.4).
* Errorless average-case complexity classes with respect to the uniform distribution (`AvgBPP`,
  `AvgP`, Definition 2.6).
* Infinitely-often probabilistic polynomial time for promise problems (`ioPromiseBPP`).
* Time-bounded and randomized time-bounded Kolmogorov complexity promise problems (`MINK`,
  `boundaryMINK`, `MINrKAt`, `MINrK`, `boundaryMINrKAt`, `boundaryMINrK`, Section 3) and their
  polynomial-time-bound quantifications (`MINKPolyNotIn`, `boundaryMINKPolyNotIn`,
  `MINrKPolyNotIn`, `boundaryMINrKPolyNotIn`).
* The standard exponential circuit lower bound hypothesis `E_not_subset_ioSIZE`
  ($\exists \varepsilon > 0,\ \mathrm{E} \nsubseteq \mathrm{ioSIZE}[2^{\varepsilon n}]$).
-/

public section

namespace Papers.lipics_itcs_2026_97

open Filter Turing.MultiTapeTM Cslib Cslib.Complexity Cslib.Probability Cslib.Kolmogorov
open Cslib.Crypto Cslib.Circuits Cslib.Circuits.Boolean
open scoped BigOperators ENNReal

/-! ### Section 2.1: One-Way Functions and Yao Amplification -/

/-- Definition 2.1: One-way function (re-exported from `Cslib.Crypto.OneWay`). -/
abbrev OneWay := Cslib.Crypto.OneWay

/-- Definition 2.2: `α`-weak one-way function (re-exported from `Cslib.Crypto.WeakOneWayAt`). -/
abbrev WeakOneWayAt := Cslib.Crypto.WeakOneWayAt

/-- Definition 2.2: Weak one-way function (re-exported from `Cslib.Crypto.WeakOneWay`). -/
abbrev WeakOneWay := Cslib.Crypto.WeakOneWay

/-- Theorem 2.3 (Yao): Existence of a weak one-way function implies existence of a strong one-way
function. -/
theorem theorem_2_3 {f : List Bool → List Bool} (hf : WeakOneWay f) :
    ∃ g : List Bool → List Bool, OneWay g :=
  hf.exists_oneWay

/-! ### Section 2.2: Sparsity and Language Compression Schemes -/

/-- A promise problem `P` is `s`-sparse over inputs of length `n` if at most an `s`-fraction of
`{0, 1}^n` lies outside `P.no`. -/
@[expose] noncomputable def IsSparseAt (P : PromiseProblem (List Bool)) (s : ℝ) (n : ℕ) : Prop :=
  by
    classical
    exact (((Finset.univ : Finset (BitString n)).filter fun x => List.ofFn x ∉ P.no).card : ℝ) /
      (2 : ℝ) ^ n ≤ s

/-- Semantic characterization of `IsSparseAt P s n`. -/
theorem isSparseAt_iff (P : PromiseProblem (List Bool)) (s : ℝ) (n : ℕ)
    [DecidablePred fun x : BitString n => List.ofFn x ∉ P.no] :
    IsSparseAt P s n ↔
      (((Finset.univ : Finset (BitString n)).filter fun x =>
        List.ofFn x ∉ P.no).card : ℝ) / (2 : ℝ) ^ n ≤ s := by
  unfold IsSparseAt
  convert Iff.rfl

/-- Definition 2.4: A promise problem `P` admits an `(α, ℓ)`-language-compression scheme if there
exists a uniform strict PPT decompressor `Dec` such that for all sufficiently large `n`, whenever
`P` is `α(n)`-sparse at length `n`, every `x ∈ P.yes ∩ {0, 1}^n` admits a compressed string
`y ∈ {0, 1}^{ℓ(n)}` with `Pr[Dec(y) = x] ≥ 2 / 3`. -/
@[expose] def AdmitsLanguageCompression (P : PromiseProblem (List Bool))
    (α : ℕ → ℝ) (ℓ : ℕ → ℕ) : Prop :=
  ∃ Dec : List Bool → ProbComp (List Bool),
    IsPPTOn encBits encBits Dec ∧
    ∀ᶠ n : ℕ in atTop, IsSparseAt P (α n) n →
      ∀ x : List Bool, x.length = n → x ∈ P.yes →
        ∃ y : List Bool, y.length = ℓ n ∧
          (2 : ℝ) / 3 ≤ ((ProbComp.eval (Dec y)) x).toReal

/-! ### Section 2.3: Errorless Average-Case Complexity (`AvgBPP` and `AvgP`) -/

/-- Definition 2.6 (`AvgBPP`): A promise problem `P` admits randomized errorless average-case
heuristics with respect to the uniform distribution. Outputs are `Option Bool`, where `none`
denotes `⊥`, `some true` denotes `1`, and `some false` denotes `0`. -/
@[expose] def AvgBPP : Set (PromiseProblem (List Bool)) :=
  {P | ∀ p : Polynomial ℕ, (∀ n, 0 < p.eval n) →
    ∃ H : List Bool → ProbComp (Option Bool),
      IsPPTOn encBits (encOption encBool) H ∧
      ∀ᶠ n : ℕ in atTop,
        (∀ x : List Bool, x.length = n → x ∈ P.yes →
          (9 : ℝ) / 10 ≤
            ((ProbComp.eval (H x)) (some true)).toReal + ((ProbComp.eval (H x)) none).toReal) ∧
        (∀ x : List Bool, x.length = n → x ∈ P.no →
          (9 : ℝ) / 10 ≤
            ((ProbComp.eval (H x)) (some false)).toReal + ((ProbComp.eval (H x)) none).toReal) ∧
        (((BitString.uniformList n).bind fun x => ProbComp.eval (H x)) none).toReal ≤
          1 / ((p.eval n : ℕ) : ℝ)}

/-- Definition 2.6 (`AvgP`): A promise problem `P` admits deterministic errorless average-case
heuristics with respect to the uniform distribution. -/
@[expose] def AvgP : Set (PromiseProblem (List Bool)) :=
  {P | ∀ p : Polynomial ℕ, (∀ n, 0 < p.eval n) →
    ∃ H : List Bool → Option Bool,
      ComputableInPolyTime H encBits (encOption encBool) ∧
      ∀ᶠ n : ℕ in atTop,
        (∀ x : List Bool, x.length = n → x ∈ P.yes → H x = some true ∨ H x = none) ∧
        (∀ x : List Bool, x.length = n → x ∈ P.no → H x = some false ∨ H x = none) ∧
        (((BitString.uniformList n).map H) none).toReal ≤ 1 / ((p.eval n : ℕ) : ℝ)}

/-- Every promise problem in `PromiseP` lies in `AvgP`: a worst-case decider never outputs `⊥`. -/
theorem PromiseP_subset_AvgP : PromiseP encBits ⊆ AvgP := by
  intro P hP p _
  obtain ⟨f, hf, hsol⟩ := mem_PromiseP_iff.mp hP
  refine ⟨fun x => some (f x), (ComputableInPolyTime.optionSome encBool).comp hf,
    Eventually.of_forall fun n => ⟨fun x _ hx => Or.inl (congrArg some (hsol.1 x hx)),
      fun x _ hx => Or.inl (congrArg some (hsol.2 x hx)), ?_⟩⟩
  have hzero : ((BitString.uniformList n).map (fun x => (some (f x) : Option Bool))) none = 0 := by
    rw [PMF.map_apply]
    simp
  rw [hzero, ENNReal.toReal_zero]
  positivity

/-- Every promise problem in `PromiseBPP` lies in `AvgBPP`: amplifying the BPP error below `1/10`
gives an errorless heuristic that never outputs `⊥`. -/
theorem PromiseBPP_subset_AvgBPP : PromiseBPP encBits ⊆ AvgBPP := by
  intro P hP p _
  obtain ⟨r, V, hV, herr⟩ :=
    (mem_PromiseBPP_iff_forall_solvesWithErrorExponent.mp hP) (Polynomial.C 4)
  let M : List Bool → ProbComp Bool :=
    fun x => (fun w => V (x, w)) <$> BitString.sampleList (r.eval x.length)
  have hM : IsPPTOn encBits encBool M := by
    have hcount : ComputableInPolyTime (fun x : List Bool => r.eval x.length) encBits encUnary :=
      (show ComputableInPolyTime (fun n : ℕ => r.eval n) encUnary encUnary by fun_prop).comp
        ComputableInPolyTime.length_bits
    exact (isPPTOn_sampleList.preprocess hcount).map_with hV
  let H : List Bool → ProbComp (Option Bool) := fun x => Option.some <$> M x
  have hH : IsPPTOn encBits (encOption encBool) H :=
    hM.map_with ((ComputableInPolyTime.optionSome encBool).comp (.snd encBits encBool))
  refine ⟨H, hH, Eventually.of_forall fun n => ⟨?_, ?_, ?_⟩⟩
  · intro x _ hx
    have hprob : 1 - (1 : ℝ) / 16 ≤ ((ProbComp.eval (M x)) true).toReal := by
      have h1 := (errorExponentAt_true_iff.mp ((herr x).1 hx))
      have hpow : (Polynomial.C 4 : Polynomial ℕ).eval (encBits x).length = 4 := by simp
      rw [hpow] at h1
      have hacc : ((ProbComp.eval (M x)) true).toReal =
          (acceptCount V x (r.eval x.length) : ℝ) / (2 : ℝ) ^ (r.eval x.length) := by
        simpa [M] using probability_sampleList_verifier V x (r.eval x.length)
      rw [hacc]
      have hle_cnt : acceptCount V x (r.eval x.length) ≤ 2 ^ (r.eval x.length) := by
        simpa [acceptCount, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
          Finset.card_filter_le (Finset.univ : Finset (Fin (r.eval x.length) → Bool)) _
      have h1_r : (16 : ℝ) * ((2 : ℝ) ^ (r.eval x.length) -
          (acceptCount V x (r.eval x.length) : ℝ)) ≤ (2 : ℝ) ^ (r.eval x.length) := by
        have h1' : (2 ^ 4 : ℕ) * (2 ^ r.eval x.length - acceptCount V x (r.eval x.length)) ≤
            2 ^ r.eval x.length := by simpa using h1
        have hcast : ((2 ^ 4 * (2 ^ r.eval x.length - acceptCount V x (r.eval x.length)) : ℕ) : ℝ) ≤
            ((2 ^ r.eval x.length : ℕ) : ℝ) := by exact_mod_cast h1'
        rw [Nat.cast_mul, Nat.cast_sub hle_cnt] at hcast
        simpa using hcast
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (r.eval x.length) := by positivity
      rw [le_div_iff₀ hpos]
      linarith
    have hsome : (ProbComp.eval (H x)) (some true) = (ProbComp.eval (M x)) true := by
      simp only [H, ProbComp.eval_map, PMF.map_apply]
      rw [tsum_eq_single true]
      · simp
      · intro b hb; simp [hb]
    rw [hsome]
    linarith [ENNReal.toReal_nonneg (a := (ProbComp.eval (H x)) none)]
  · intro x _ hx
    have h1 := errorExponentAt_false_iff.mp ((herr x).2 hx)
    have hpow : (Polynomial.C 4 : Polynomial ℕ).eval (encBits x).length = 4 := by simp
    rw [hpow] at h1
    have hacc : ((ProbComp.eval (M x)) true).toReal =
        (acceptCount V x (r.eval x.length) : ℝ) / (2 : ℝ) ^ (r.eval x.length) := by
      simpa [M] using probability_sampleList_verifier V x (r.eval x.length)
    have hfalse : ((ProbComp.eval (M x)) false).toReal = 1 - ((ProbComp.eval (M x)) true).toReal :=
      PMF.toReal_false_eq_one_sub (ProbComp.eval (M x))
    have hle : ((ProbComp.eval (M x)) true).toReal ≤ (1 : ℝ) / 16 := by
      rw [hacc, div_le_iff₀ (by positivity)]
      have h1' : ((2 ^ 4 * acceptCount V x (r.eval x.length) : ℕ) : ℝ) ≤
          ((2 ^ r.eval x.length : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h1'
      linarith
    have hsome : (ProbComp.eval (H x)) (some false) = (ProbComp.eval (M x)) false := by
      simp only [H, ProbComp.eval_map, PMF.map_apply]
      rw [tsum_eq_single false]
      · simp
      · intro b hb; simp [hb]
    rw [hsome, hfalse]
    linarith [ENNReal.toReal_nonneg (a := (ProbComp.eval (H x)) none)]
  · have hzero : ((BitString.uniformList n).bind fun x => ProbComp.eval (H x)) none = 0 := by
      rw [PMF.bind_apply, tsum_eq_zero_iff]
      intro x
      have hnone : (ProbComp.eval (H x)) none = 0 := by
        simp only [H, ProbComp.eval_map, PMF.map_apply]
        simp
      simp [hnone]
    rw [hzero, ENNReal.toReal_zero]
    positivity

/-- Eventual monotonicity of `AvgBPP` under narrowing the promise for sufficiently large lengths. -/
theorem AvgBPP.mono_eventually {P₁ P₂ : PromiseProblem (List Bool)}
    (hevt : ∀ᶠ n : ℕ in atTop,
      (∀ x : List Bool, x.length = n → x ∈ P₁.yes → x ∈ P₂.yes) ∧
      (∀ x : List Bool, x.length = n → x ∈ P₁.no → x ∈ P₂.no))
    (h : P₂ ∈ AvgBPP) :
    P₁ ∈ AvgBPP := by
  intro p hp
  obtain ⟨H, hH, hev⟩ := h p hp
  refine ⟨H, hH, ?_⟩
  filter_upwards [hev, hevt] with n ⟨hy, hn, hbot⟩ ⟨hy', hn'⟩
  exact ⟨fun x hx hmem => hy x hx (hy' x hx hmem),
    fun x hx hmem => hn x hx (hn' x hx hmem), hbot⟩

/-- Monotonicity of `AvgBPP` under narrowing the promise (if `P₁.yes ⊆ P₂.yes` and
`P₁.no ⊆ P₂.no`, then `P₂ ∈ AvgBPP → P₁ ∈ AvgBPP`). -/
theorem AvgBPP.mono {P₁ P₂ : PromiseProblem (List Bool)}
    (hyes : P₁.yes ⊆ P₂.yes) (hno : P₁.no ⊆ P₂.no) (h : P₂ ∈ AvgBPP) :
    P₁ ∈ AvgBPP :=
  AvgBPP.mono_eventually (Eventually.of_forall fun _ => ⟨fun _ _ hmem => hyes hmem,
    fun _ _ hmem => hno hmem⟩) h

/-! ### Infinitely-often `PromiseBPP` (`ioPromiseBPP`) -/

/-- Infinitely-often `PromiseBPP` on binary strings: a promise problem `P` is in `ioPromiseBPP` if
there is a uniform strict PPT algorithm `M` that decides `P` with error at most `1 / 3` on all
instances of length `n` for infinitely many lengths `n`. -/
@[expose] def ioPromiseBPP : Set (PromiseProblem (List Bool)) :=
  {P | ∃ M : List Bool → ProbComp Bool,
    IsPPTOn encBits encBool M ∧
    ∃ᶠ n : ℕ in atTop,
      (∀ x : List Bool, x.length = n → x ∈ P.yes → (2 : ℝ) / 3 ≤ Pr[M x]) ∧
      (∀ x : List Bool, x.length = n → x ∈ P.no → (2 : ℝ) / 3 ≤ Pr[Bool.not <$> M x])}

theorem PromiseBPP_subset_ioPromiseBPP : PromiseBPP encBits ⊆ ioPromiseBPP := by
  intro P hP
  obtain ⟨M, hM, hyes, hno⟩ := mem_PromiseBPP_iff_exists_isPPTOn.mp hP
  exact ⟨M, hM, Eventually.frequently (Eventually.of_forall fun n =>
    ⟨fun x _ hx => hyes x hx, fun x _ hx => hno x hx⟩)⟩

/-- Length-wise error amplification for `ioPromiseBPP`: for any `P ∈ ioPromiseBPP` and any
polynomial `q`, there exists a uniform strict PPT algorithm `M'` solving `P` with error at most
`2 ^ (-q(n))` on all strings of length `n` for infinitely many `n`. -/
theorem ioPromiseBPP_amplification {P : PromiseProblem (List Bool)} (hP : P ∈ ioPromiseBPP)
    (q : Polynomial ℕ) :
    ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
      ComputableInPolyTime V (encPair encBits encBits) encBool ∧
      ∃ᶠ n : ℕ in atTop,
        (∀ x : List Bool, x.length = n → x ∈ P.yes → ErrorExponentAt encBits q p V x true) ∧
        (∀ x : List Bool, x.length = n → x ∈ P.no → ErrorExponentAt encBits q p V x false) := by
  obtain ⟨M, hM, hfreq⟩ := hP
  obtain ⟨c, d, evalM, hevalM, hlaw⟩ := hM.exists_seeded_evaluator
  let p₀ : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ d
  let V₀ : List Bool × List Bool → Bool := fun x => evalM x.1 x.2
  have hV₀ : ComputableInPolyTime V₀ (encPair encBits encBits) encBool := hevalM
  refine ⟨12 * q * p₀, repeatMajority encBits (6 * q) p₀ V₀,
    computableInPolyTime_repeatMajority hV₀ (6 * q) p₀, ?_⟩
  refine hfreq.mono fun n ⟨hyes, hno⟩ => ?_
  have hbd : ∀ x : List Bool, x.length = n →
      (x ∈ P.yes → BoundedErrorAt encBits p₀ V₀ x true) ∧
      (x ∈ P.no → BoundedErrorAt encBits p₀ V₀ x false) := by
    intro x hx
    have hp₀ : p₀.eval (encBits x).length = c * (x.length + 1) ^ d := by simp [p₀]
    refine ⟨fun hmem => ?_, fun hmem => ?_⟩
    · have hprob := hyes x hx hmem
      rw [BoundedErrorAt, hp₀]
      have hacc : Pr[M x] =
          (acceptCount V₀ x (c * (x.length + 1) ^ d) : ℝ) / (2 : ℝ) ^ (c * (x.length + 1) ^ d) := by
        have h1 := probability_sampleList_verifier V₀ x (c * (x.length + 1) ^ d)
        simpa [ProbComp.eval_map, BitString.eval_sampleList, hlaw x, V₀] using h1
      rw [hacc, le_div_iff₀ (by positivity)] at hprob
      have hcast : (2 * 2 ^ (c * (x.length + 1) ^ d) : ℝ) ≤
          3 * (acceptCount V₀ x (c * (x.length + 1) ^ d) : ℝ) := by linarith
      exact_mod_cast hcast
    · have hprob := hno x hx hmem
      rw [BoundedErrorAt, hp₀]
      have hacc : Pr[Bool.not <$> M x] =
          (acceptCount (fun p => !V₀ p) x (c * (x.length + 1) ^ d) : ℝ) /
            (2 : ℝ) ^ (c * (x.length + 1) ^ d) := by
        have h1 := probability_sampleList_verifier (fun p => !V₀ p) x (c * (x.length + 1) ^ d)
        simpa [ProbComp.eval_map, BitString.eval_sampleList, hlaw x, PMF.map_comp,
          Function.comp_def, V₀] using h1
      rw [hacc, le_div_iff₀ (by positivity)] at hprob
      have hcast : (2 * 2 ^ (c * (x.length + 1) ^ d) : ℝ) ≤
          3 * (acceptCount (fun p => !V₀ p) x (c * (x.length + 1) ^ d) : ℝ) := by linarith
      have hnat : 2 * 2 ^ (c * (x.length + 1) ^ d) ≤
          3 * acceptCount (fun p => !V₀ p) x (c * (x.length + 1) ^ d) := by exact_mod_cast hcast
      simpa only [acceptCount, Bool.not_eq_true'] using hnat
  exact ⟨fun x hx hmem => (hbd x hx).1 hmem |>.repeatMajority q,
    fun x hx hmem => (hbd x hx).2 hmem |>.repeatMajority q⟩

/-! ### Section 3: Time-Bounded and Randomized Time-Bounded Kolmogorov Complexity Problems -/

/-- The `MINK^{t₁, t₂}` promise problem (Section 3):
* YES: $K^{t_1}(x) \le |x| - 2$ (written without `ℕ`-truncation as $K^{t_1}(x) + 2 \le |x|$).
* NO: $K^{t_2}(x) \ge |x| - 1$ (written as $|x| \le K^{t_2}(x) + 1$). -/
@[expose] def MINK (t₁ t₂ : ℕ → ℕ) (h₁₂ : ∀ n, t₁ n ≤ t₂ n) : PromiseProblem (List Bool) where
  yes := {x | timeBounded t₁ x + 2 ≤ (x.length : ℕ∞)}
  no := {x | (x.length : ℕ∞) ≤ timeBounded t₂ x + 1}
  disjoint := Set.disjoint_left.mpr fun x hyes hno => by
    simp only [Set.mem_ofPred_eq] at hyes hno
    have hanti : timeBounded t₂ x ≤ timeBounded t₁ x := timeBounded_anti h₁₂ x
    have hne : timeBounded t₁ x ≠ ⊤ := by
      intro htop
      rw [htop] at hyes
      exact not_lt_of_ge hyes (by simp)
    have hne₂ : timeBounded t₂ x ≠ ⊤ := ne_top_of_le_ne_top hne hanti
    have hcomb : timeBounded t₂ x + 2 ≤ timeBounded t₂ x + 1 :=
      (add_le_add hanti le_rfl).trans (hyes.trans hno)
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hne₂
    have hk' : timeBounded t₂ x = (k : ℕ∞) := hk
    rw [hk'] at hcomb
    have hnat : k + 2 ≤ k + 1 := by exact_mod_cast hcomb
    omega

/-- The `boundary-MINK^{t₁, t₂}` promise problem (Section 3):
* YES: $K^{t_1}(x) \le |x| - 2$ and $K^{t_2}(x) > |x| - \lfloor \log_2 |x| \rfloor$.
* NO: $K^{t_2}(x) \ge |x| - 1$. -/
@[expose] def boundaryMINK (t₁ t₂ : ℕ → ℕ) (h₁₂ : ∀ n, t₁ n ≤ t₂ n) :
    PromiseProblem (List Bool) where
  yes := {x | timeBounded t₁ x + 2 ≤ (x.length : ℕ∞) ∧
    (x.length : ℕ∞) < timeBounded t₂ x + (Nat.log 2 x.length : ℕ∞)}
  no := {x | (x.length : ℕ∞) ≤ timeBounded t₂ x + 1}
  disjoint := Set.disjoint_left.mpr fun _ hyes hno =>
    Set.disjoint_left.mp (MINK t₁ t₂ h₁₂).disjoint (Set.mem_ofPred_eq.mpr hyes.1) hno

/-- Membership characterization for YES instances of `boundaryMINK`. -/
theorem mem_boundaryMINK_yes (t₁ t₂ : ℕ → ℕ) (h₁₂ : ∀ n, t₁ n ≤ t₂ n) (x : List Bool) :
    x ∈ (boundaryMINK t₁ t₂ h₁₂).yes ↔
      timeBounded t₁ x + 2 ≤ (x.length : ℕ∞) ∧
        (x.length : ℕ∞) < timeBounded t₂ x + (Nat.log 2 x.length : ℕ∞) := Iff.rfl

/-- Membership characterization for NO instances of `boundaryMINK`. -/
theorem mem_boundaryMINK_no (t₁ t₂ : ℕ → ℕ) (h₁₂ : ∀ n, t₁ n ≤ t₂ n) (x : List Bool) :
    x ∈ (boundaryMINK t₁ t₂ h₁₂).no ↔
      (x.length : ℕ∞) ≤ timeBounded t₂ x + 1 := Iff.rfl

/-- The generalized `MINrK_δ^{t₁, t₂}` promise problem (Section 3) with threshold shift `shift`
(matching `⌈log₂(1 / (1 - δ))⌉`, so `shift = 2` for `δ = 2/3`). -/
@[expose] def MINrKAt (δ : ℝ) (shift : ℕ) (t₁ t₂ : ℕ → ℕ)
    (hδ : 1 - δ ≤ δ) (h₁₂ : ∀ n, t₁ n ≤ t₂ n) : PromiseProblem (List Bool) where
  yes := {x | randTimeBounded δ t₁ x + ((shift + 2 : ℕ) : ℕ∞) ≤ (x.length : ℕ∞)}
  no := {x | (x.length : ℕ∞) ≤ randTimeBounded (1 - δ) t₂ x + ((shift + 1 : ℕ) : ℕ∞)}
  disjoint := Set.disjoint_left.mpr fun x hyes hno => by
    simp only [Set.mem_ofPred_eq] at hyes hno
    have hle : randTimeBounded (1 - δ) t₂ x ≤ randTimeBounded δ t₁ x :=
      (randTimeBounded_anti_time h₁₂ (1 - δ) x).trans (randTimeBounded_mono_prob hδ t₁ x)
    have hne : randTimeBounded δ t₁ x ≠ ⊤ := by
      intro htop
      rw [htop] at hyes
      exact not_lt_of_ge hyes (by simp)
    have hne₂ : randTimeBounded (1 - δ) t₂ x ≠ ⊤ := ne_top_of_le_ne_top hne hle
    have hcomb : randTimeBounded (1 - δ) t₂ x + ((shift + 2 : ℕ) : ℕ∞) ≤
        randTimeBounded (1 - δ) t₂ x + ((shift + 1 : ℕ) : ℕ∞) :=
      (add_le_add hle le_rfl).trans (hyes.trans hno)
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hne₂
    have hk' : randTimeBounded (1 - δ) t₂ x = (k : ℕ∞) := hk
    rw [hk'] at hcomb
    have hnat : k + (shift + 2) ≤ k + (shift + 1) := by exact_mod_cast hcomb
    omega

/-- The `MINrK^{t₁, t₂}` promise problem at `δ = 2 / 3` (`shift = ⌈log₂ 3⌉ = 2`, thresholds
`n - 4` and `n - 3`). -/
@[expose] noncomputable def MINrK (t₁ t₂ : ℕ → ℕ) (h₁₂ : ∀ n, t₁ n ≤ t₂ n) :
    PromiseProblem (List Bool) :=
  MINrKAt (2 / 3) 2 t₁ t₂ (by norm_num) h₁₂

/-- The generalized `boundary-MINrK_δ^{t₁, t₂}` promise problem (Section 3). -/
@[expose] def boundaryMINrKAt (δ : ℝ) (shift : ℕ) (t₁ t₂ : ℕ → ℕ)
    (hδ : 1 - δ ≤ δ) (h₁₂ : ∀ n, t₁ n ≤ t₂ n) : PromiseProblem (List Bool) where
  yes := {x | randTimeBounded δ t₁ x + ((shift + 2 : ℕ) : ℕ∞) ≤ (x.length : ℕ∞) ∧
    (x.length : ℕ∞) < randTimeBounded (1 - δ) t₂ x + (Nat.log 2 x.length : ℕ∞)}
  no := {x | (x.length : ℕ∞) ≤ randTimeBounded (1 - δ) t₂ x + ((shift + 1 : ℕ) : ℕ∞)}
  disjoint := Set.disjoint_left.mpr fun _ hyes hno =>
    Set.disjoint_left.mp (MINrKAt δ shift t₁ t₂ hδ h₁₂).disjoint (Set.mem_ofPred_eq.mpr hyes.1) hno

/-- The `boundary-MINrK^{t₁, t₂}` promise problem at `δ = 2 / 3`. -/
@[expose] noncomputable def boundaryMINrK (t₁ t₂ : ℕ → ℕ) (h₁₂ : ∀ n, t₁ n ≤ t₂ n) :
    PromiseProblem (List Bool) :=
  boundaryMINrKAt (2 / 3) 2 t₁ t₂ (by norm_num) h₁₂

/-- Membership characterization for YES instances of `boundaryMINrK`. -/
theorem mem_boundaryMINrK_yes (t₁ t₂ : ℕ → ℕ) (h₁₂ : ∀ n, t₁ n ≤ t₂ n) (x : List Bool) :
    x ∈ (boundaryMINrK t₁ t₂ h₁₂).yes ↔
      randTimeBounded (2 / 3) t₁ x + 4 ≤ (x.length : ℕ∞) ∧
        (x.length : ℕ∞) < randTimeBounded (1 / 3) t₂ x + (Nat.log 2 x.length : ℕ∞) := by
  simp only [boundaryMINrK, boundaryMINrKAt, Set.mem_ofPred_eq]
  norm_num

/-- Membership characterization for NO instances of `boundaryMINrK`. -/
theorem mem_boundaryMINrK_no (t₁ t₂ : ℕ → ℕ) (h₁₂ : ∀ n, t₁ n ≤ t₂ n) (x : List Bool) :
    x ∈ (boundaryMINrK t₁ t₂ h₁₂).no ↔
      (x.length : ℕ∞) ≤ randTimeBounded (1 / 3) t₂ x + 3 := by
  simp only [boundaryMINrK, boundaryMINrKAt, Set.mem_ofPred_eq]
  norm_num

/-- `MINK^{poly} ∉ C`: for all polynomials `t₁, t₂` with `2n ≤ t₁(n) ≤ t₂(n)`,
`MINK^{t₁, t₂} ∉ C`. -/
@[expose] def MINKPolyNotIn (C : Set (PromiseProblem (List Bool))) : Prop :=
  ∀ (t₁ t₂ : Polynomial ℕ),
    (∀ n, 2 * n ≤ t₁.eval n) →
    (h₁₂ : ∀ n, t₁.eval n ≤ t₂.eval n) →
    MINK t₁.eval t₂.eval h₁₂ ∉ C

/-- `boundary-MINK^{poly} ∉ C`: for all polynomials `t₁, t₂` with `2n ≤ t₁(n) ≤ t₂(n)`,
`boundary-MINK^{t₁, t₂} ∉ C`. -/
@[expose] def boundaryMINKPolyNotIn (C : Set (PromiseProblem (List Bool))) : Prop :=
  ∀ (t₁ t₂ : Polynomial ℕ),
    (∀ n, 2 * n ≤ t₁.eval n) →
    (h₁₂ : ∀ n, t₁.eval n ≤ t₂.eval n) →
    boundaryMINK t₁.eval t₂.eval h₁₂ ∉ C

/-- `MINrK^{poly} ∉ C`: for all polynomials `t₁, t₂` with `2n ≤ t₁(n) ≤ t₂(n)`,
`MINrK^{t₁, t₂} ∉ C`. -/
@[expose] def MINrKPolyNotIn (C : Set (PromiseProblem (List Bool))) : Prop :=
  ∀ (t₁ t₂ : Polynomial ℕ),
    (∀ n, 2 * n ≤ t₁.eval n) →
    (h₁₂ : ∀ n, t₁.eval n ≤ t₂.eval n) →
    MINrK t₁.eval t₂.eval h₁₂ ∉ C

/-- `boundary-MINrK^{poly} ∉ C`: for all polynomials `t₁, t₂` with `2n ≤ t₁(n) ≤ t₂(n)`,
`boundary-MINrK^{t₁, t₂} ∉ C`. -/
@[expose] def boundaryMINrKPolyNotIn (C : Set (PromiseProblem (List Bool))) : Prop :=
  ∀ (t₁ t₂ : Polynomial ℕ),
    (∀ n, 2 * n ≤ t₁.eval n) →
    (h₁₂ : ∀ n, t₁.eval n ≤ t₂.eval n) →
    boundaryMINrK t₁.eval t₂.eval h₁₂ ∉ C

/-! ### Standard Derandomization Assumption and Structural Consequences -/

/-- The standard worst-case circuit lower bound assumption
$\exists \varepsilon > 0,\ \mathrm{E} \nsubseteq \mathrm{ioSIZE}[2^{\varepsilon n}]$,
matching `Cslib.Complexity.BPP_subset_P_of_eventually_two_pow_le_complexity`. -/
@[expose] def E_not_subset_ioSIZE : Prop :=
  ∃ (L : Language Bool), (L : Set (List Bool)) ∈ E encBits ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (ε * n) ≤ complexity interpretation (single (L.slice n))

/-- Non-emptiness of `MINrK.no` at every length `n` (remark after Section 3 definition). -/
theorem exists_mem_MINrK_no (t₁ t₂ : ℕ → ℕ) (h₁₂ : ∀ n, t₁ n ≤ t₂ n) (n : ℕ) :
    ∃ x : List Bool, x.length = n ∧ x ∈ (MINrK t₁ t₂ h₁₂).no := by
  by_cases hn : n ≤ 3
  · refine ⟨List.replicate n false, List.length_replicate, ?_⟩
    simp only [MINrK, MINrKAt, Set.mem_ofPred_eq, List.length_replicate]
    have h3 : (n : ℕ∞) ≤ ((2 + 1 : ℕ) : ℕ∞) := by exact_mod_cast hn
    exact h3.trans le_add_self
  · have hlt := card_filter_randTimeBoundedAt_oneThird_le_lt n (t₂ n) (n - 4)
    have hpow : 3 * 2 ^ (n - 4 + 1) < 2 ^ n := by
      have h1 : n - 4 + 1 = n - 3 := by omega
      rw [h1]
      have h2 : 2 ^ n = 8 * 2 ^ (n - 3) := by
        conv_lhs => rw [show n = (n - 3) + 3 by omega]
        rw [pow_add]
        ring
      have hpos : 0 < 2 ^ (n - 3) := by positivity
      omega
    have hlt_univ : (Finset.univ.filter fun x : BitString n =>
        randTimeBoundedAt (1 / 3) (t₂ n) (List.ofFn x) ≤ ((n - 4 : ℕ) : ℕ∞)).card <
        (Finset.univ : Finset (BitString n)).card := by
      simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hlt.trans hpow
    obtain ⟨x, -, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
    refine ⟨List.ofFn x, List.length_ofFn, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx
    simp only [MINrK, MINrKAt, Set.mem_ofPred_eq, List.length_ofFn]
    rw [show (1 - 2 / 3 : ℝ) = 1 / 3 by norm_num, randTimeBounded_eq_at, List.length_ofFn]
    cases hval : randTimeBoundedAt (1 / 3) (t₂ n) (List.ofFn x) with
    | top => simp
    | coe m =>
      rw [hval] at hx
      have hm : n - 4 < m := by exact_mod_cast hx
      have hle : n ≤ m + (2 + 1) := by omega
      exact_mod_cast hle

/-- Corollary noted in Theorem 1.3: `MINK^{poly} ∉ AvgBPP` implies `NP ⊈ AvgBPP`. -/
theorem not_NP_subset_AvgBPP_of_MINKPolyNotIn (h : MINKPolyNotIn AvgBPP) :
    ¬ ∀ L : Set (List Bool), L ∈ NP encBits → PromiseProblem.ofSet L ∈ AvgBPP := by
  intro hNP
  let t₁ : Polynomial ℕ := Polynomial.C 2 * Polynomial.X
  have ht₁ : ∀ n, 2 * n ≤ t₁.eval n := fun n => by simp [t₁]
  have h12 : ∀ n, t₁.eval n ≤ t₁.eval n := fun _ => le_rfl
  have hL_NP : MINKTAt t₁.eval (fun n => n - 2) ∈ NP encBits :=
    MINKTAt.mem_NP_polynomial t₁
      (ComputableInPolyTime.unary_sub' ComputableInPolyTime.id' (.const 2))
  have hL_avg : PromiseProblem.ofSet (MINKTAt t₁.eval (fun n => n - 2)) ∈ AvgBPP :=
    hNP _ hL_NP
  refine h t₁ t₁ ht₁ h12
    (AvgBPP.mono_eventually (eventually_ge_atTop 2 |>.mono fun n hn => ?_) hL_avg)
  refine ⟨fun x _ hx => ?_, fun x hlen hx => ?_⟩
  · change timeBounded t₁.eval x ≤ (x.length - 2 : ℕ)
    change timeBounded t₁.eval x + 2 ≤ (x.length : ℕ∞) at hx
    cases hv : timeBounded t₁.eval x with
    | top =>
      rw [hv] at hx
      exact absurd hx (not_le_of_gt (by simp))
    | coe m =>
      rw [hv] at hx
      have hm : m + 2 ≤ x.length := by exact_mod_cast hx
      have : m ≤ x.length - 2 := by omega
      exact_mod_cast this
  · change ¬ (timeBounded t₁.eval x ≤ (x.length - 2 : ℕ))
    change (x.length : ℕ∞) ≤ timeBounded t₁.eval x + 1 at hx
    intro hle
    cases hv : timeBounded t₁.eval x with
    | top =>
      rw [hv] at hle
      exact not_lt_of_ge hle (ENat.natCast_lt_top (x.length - 2))
    | coe m =>
      rw [hv] at hx hle
      have h1 : x.length ≤ m + 1 := by exact_mod_cast hx
      have h2 : m ≤ x.length - 2 := by exact_mod_cast hle
      omega

end Papers.lipics_itcs_2026_97
