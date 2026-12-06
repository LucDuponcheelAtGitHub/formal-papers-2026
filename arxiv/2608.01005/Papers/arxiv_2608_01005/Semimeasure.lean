module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Young, "Hierarchical Solomonoff
   Induction: An Unbounded Machine Learning Model", arXiv:2608.01005 (v1),
   https://arxiv.org/abs/2608.01005v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.AlgorithmicRandomness.Basic
public import PaperLib.Computability.AlgorithmicRandomness.Supermartingale
public import PaperLib.Computability.AlgorithmicRandomness.TreeMartingale
public import PaperLib.Computability.TuringDegree.Enumeration.Basic
public import PaperLib.Computability.KolmogorovComplexity.PrefixCode

/-!
# Enumerable Semimeasures, Universal Mixtures, and Equivalence of Mixture Classes

This module formalizes the semimeasure and universal-mixture foundations of Hierarchical Solomonoff
Induction over binary strings `List Bool`:

- **Semimeasures and supermartingale duality**: `IsSemimeasure`, `toSupermartingale`, and
  `ofSupermartingale`, establishing the bijection between semimeasures $\mu$ on $\mathbb{B}^*$ and
  root-bounded tree supermartingales $d(\sigma) = 2^{|\sigma|} \mu(\sigma)$ ($d(\epsilon) \le 1$),
  prefix monotonicity, prefix-free Kraft sum bounds, nonempty-string equivalence `EqOnNonempty`, and
  root normalization `normalizeRoot`.
- **Enumerable (lower-semicomputable) semimeasures $\mathcal{M}$**: `IsEnumerableSemimeasure`,
  characterization via monotone computable rational approximations from below
  (`isEnumerableSemimeasure_iff_exists_computable_rat_approx`), universal enumeration
  `enumSemimeasure`, and concrete instances `zeroSemimeasure` and `uniformSemimeasure`.
- **Left-c.e. product/series closure and semimeasure mixtures**: closure of `Computability.IsLeftCE`
  under products of nonnegative functions (`isLeftCE_mul_of_nonneg`) and countable series of
  uniformly left-c.e. nonnegative functions (`isLeftCE_tsum_of_nonneg`), mixture weights
  `IsMixtureWeight` (`geomWeight`), enumerations `IsSemimeasureEnum`, and weighted mixtures
  `semimeasureMixture`.
- **Universal mixtures $\mathcal{U}_\xi$ and invariance of mixture classes**: both the exact
  pointwise version (`mixtureClassOf_eq_universalMixtureClass`,
  `biUnion_mixtureClassOf_eq_universalMixtureClass`, `umOfUmClass_eq_universalMixtureClass`) and the
  nonempty-string equivalence version (`mixtureClassOfNonempty_eq_universalMixtureClassNonempty`),
  showing $\mathcal{C}_\nu = \mathcal{U}_\xi$ for every enumeration $\nu$ containing all universal
  mixtures, together with Wood et al.'s universally dominant enumerable semimeasure
  `dominantNonMixtureSemimeasure` outside $\mathcal{U}_\xi$.

## Main declarations

- `Papers.arxiv_2608_01005.IsSemimeasure`, `Papers.arxiv_2608_01005.toSupermartingale`,
  `Papers.arxiv_2608_01005.ofSupermartingale`, `Papers.arxiv_2608_01005.EqOnNonempty`,
  `Papers.arxiv_2608_01005.normalizeRoot`.
- `Papers.arxiv_2608_01005.IsEnumerableSemimeasure`,
  `Papers.arxiv_2608_01005.enumSemimeasure`,
  `Papers.arxiv_2608_01005.isEnumerableSemimeasure_iff_exists_computable_rat_approx`,
  `Papers.arxiv_2608_01005.zeroSemimeasure`, `Papers.arxiv_2608_01005.uniformSemimeasure`.
- `Papers.arxiv_2608_01005.isLeftCE_mul_of_nonneg`,
  `Papers.arxiv_2608_01005.isLeftCE_tsum_of_nonneg`,
  `Papers.arxiv_2608_01005.IsMixtureWeight`, `Papers.arxiv_2608_01005.geomWeight`,
  `Papers.arxiv_2608_01005.IsSemimeasureEnum`, `Papers.arxiv_2608_01005.semimeasureMixture`.
- `Papers.arxiv_2608_01005.IsUniversalSemimeasureEnum`,
  `Papers.arxiv_2608_01005.mixtureClassOf`, `Papers.arxiv_2608_01005.IsUniversalMixture`,
  `Papers.arxiv_2608_01005.universalMixtureClass`,
  `Papers.arxiv_2608_01005.ContainsAllUniversalMixtures`,
  `Papers.arxiv_2608_01005.mixtureClassOf_eq_universalMixtureClass`,
  `Papers.arxiv_2608_01005.biUnion_mixtureClassOf_eq_universalMixtureClass`,
  `Papers.arxiv_2608_01005.umOfUmClass_eq_universalMixtureClass`,
  `Papers.arxiv_2608_01005.mixtureClassOfNonempty_eq_universalMixtureClassNonempty`.
- `Papers.arxiv_2608_01005.IsUniversallyDominantSemimeasure`,
  `Papers.arxiv_2608_01005.canonicalUniversalMixture`,
  `Papers.arxiv_2608_01005.dominantNonMixtureSemimeasure`,
  `Papers.arxiv_2608_01005.isUniversallyDominantSemimeasure_dominantNonMixtureSemimeasure`,
  `Papers.arxiv_2608_01005.not_mem_universalMixtureClass_dominantNonMixtureSemimeasure`,
  `Papers.arxiv_2608_01005.not_mem_universalMixtureClassNonempty_dominantNonMixtureSemimeasure`.

## Source correspondence

Corresponds to `arXiv_version_1.tex`:
- Section 2.1 (lines 79–80, Footnote 1 on line 95): `IsSemimeasure`, `IsEnumerableSemimeasure`,
  `isEnumerableSemimeasure_iff_exists_computable_rat_approx`, `EqOnNonempty`, `normalizeRoot`.
- Section 2.2 & 2.3 (lines 119–125, 187, Wood et al. 2013 Theorem 16):
  `IsUniversallyDominantSemimeasure`, `dominantNonMixtureSemimeasure`,
  `isUniversallyDominantSemimeasure_dominantNonMixtureSemimeasure`,
  `not_mem_universalMixtureClass_dominantNonMixtureSemimeasure`,
  `not_mem_universalMixtureClassNonempty_dominantNonMixtureSemimeasure`.
- Section 3.1 (lines 252–259): `IsUniversalMixtureEnum`, `umOfUmClass`, `canonicalUMEnum`,
  `umOfUmClass_eq_universalMixtureClass`.
- Section 3.2 Theorem 3.1 (lines 267–293) and Corollary 3.1.1 (lines 299–303):
  `mixtureClassOf_eq_universalMixtureClass`, `biUnion_mixtureClassOf_eq_universalMixtureClass`,
  `mixtureClassOfNonempty_eq_universalMixtureClassNonempty`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_01005

section Semimeasure
/-- A function `μ : List Bool → ℝ` on binary strings is a *semimeasure* if `0 ≤ μ x`, `μ [] ≤ 1`,
and `μ (x ++ [false]) + μ (x ++ [true]) ≤ μ x` for every `x : List Bool`. -/
@[expose, nolint defsWithUnderscore] def IsSemimeasure (μ : List Bool → ℝ) : Prop :=
  (∀ x : List Bool, 0 ≤ μ x) ∧ μ [] ≤ 1 ∧
    ∀ x : List Bool, μ (x ++ [false]) + μ (x ++ [true]) ≤ μ x
/-- Definitional unfolding of `IsSemimeasure`. -/
lemma isSemimeasure_def (μ : List Bool → ℝ) :
    IsSemimeasure μ = ((∀ x : List Bool, 0 ≤ μ x) ∧ μ [] ≤ 1 ∧
      ∀ x : List Bool, μ (x ++ [false]) + μ (x ++ [true]) ≤ μ x) := by rfl
/-- Logical characterization of `IsSemimeasure`. -/
@[simp, grind =] lemma isSemimeasure_iff {μ : List Bool → ℝ} :
    IsSemimeasure μ ↔ (∀ x : List Bool, 0 ≤ μ x) ∧ μ [] ≤ 1 ∧
      ∀ x : List Bool, μ (x ++ [false]) + μ (x ++ [true]) ≤ μ x := Iff.rfl
/-- Every semimeasure takes nonnegative values on all binary strings. -/
lemma IsSemimeasure.nonneg {μ : List Bool → ℝ} (hμ : IsSemimeasure μ) (x : List Bool) :
    0 ≤ μ x := hμ.1 x
/-- Every semimeasure assigns mass at most `1` to the empty string `[]`. -/
lemma IsSemimeasure.nil_le_one {μ : List Bool → ℝ} (hμ : IsSemimeasure μ) : μ [] ≤ 1 := hμ.2.1
/-- One-step cylinder subadditivity inequality for a semimeasure. -/
lemma IsSemimeasure.step_le {μ : List Bool → ℝ} (hμ : IsSemimeasure μ) (x : List Bool) :
    μ (x ++ [false]) + μ (x ++ [true]) ≤ μ x := hμ.2.2 x
/-- Appending any single bit `b : Bool` cannot increase a semimeasure. -/
lemma IsSemimeasure.append_singleton_le {μ : List Bool → ℝ} (hμ : IsSemimeasure μ)
    (x : List Bool) (b : Bool) : μ (x ++ [b]) ≤ μ x := by
  cases b
  · linarith [hμ.step_le x, hμ.nonneg (x ++ [true])]
  · linarith [hμ.step_le x, hμ.nonneg (x ++ [false])]
/-- Semimeasures are antitone with respect to the prefix relation `x <+: y`. -/
lemma IsSemimeasure.le_of_isPrefix {μ : List Bool → ℝ} (hμ : IsSemimeasure μ)
    {x y : List Bool} (h : x <+: y) : μ y ≤ μ x := by
  rcases h with ⟨z, rfl⟩
  induction z using List.reverseRecOn with
  | nil => simp
  | append_singleton z b ih =>
    rw [← List.append_assoc]; exact (hμ.append_singleton_le (x ++ z) b).trans ih
/-- Every semimeasure value `μ x` is bounded above by the root mass `μ []`. -/
lemma IsSemimeasure.le_nil {μ : List Bool → ℝ} (hμ : IsSemimeasure μ) (x : List Bool) :
    μ x ≤ μ [] := hμ.le_of_isPrefix List.nil_prefix
/-- Every semimeasure value `μ x` is bounded above by `1`. -/
lemma IsSemimeasure.le_one {μ : List Bool → ℝ} (hμ : IsSemimeasure μ) (x : List Bool) :
    μ x ≤ 1 := (hμ.le_nil x).trans hμ.nil_le_one
/-- Rescaling `μ : List Bool → ℝ` by `2 ^ x.length` to obtain a tree process. -/
@[nolint defsWithUnderscore]
def toSupermartingale (μ : List Bool → ℝ) (x : List Bool) : ℝ := (2 : ℝ) ^ x.length * μ x
/-- Definitional unfolding of `toSupermartingale`. -/
lemma toSupermartingale_def (μ : List Bool → ℝ) (x : List Bool) :
    toSupermartingale μ x = (2 : ℝ) ^ x.length * μ x := by rfl
/-- At the empty string `[]`, `toSupermartingale μ []` equals `μ []`. -/
@[simp, grind =] lemma toSupermartingale_nil (μ : List Bool → ℝ) :
    toSupermartingale μ [] = μ [] := by simp [toSupermartingale]
/-- Rescaling a tree process `d : List Bool → ℝ` by `2⁻¹ ^ x.length`. -/
@[nolint defsWithUnderscore]
noncomputable def ofSupermartingale (d : List Bool → ℝ) (x : List Bool) : ℝ :=
  (2 : ℝ)⁻¹ ^ x.length * d x
/-- Definitional unfolding of `ofSupermartingale`. -/
lemma ofSupermartingale_def (d : List Bool → ℝ) (x : List Bool) :
    ofSupermartingale d x = (2 : ℝ)⁻¹ ^ x.length * d x := by rfl
/-- At the empty string `[]`, `ofSupermartingale d []` equals `d []`. -/
@[simp, grind =] lemma ofSupermartingale_nil (d : List Bool → ℝ) :
    ofSupermartingale d [] = d [] := by simp [ofSupermartingale]
/-- `ofSupermartingale` is a left inverse to `toSupermartingale`. -/
@[simp, grind =] lemma ofSupermartingale_toSupermartingale (μ : List Bool → ℝ) :
    ofSupermartingale (toSupermartingale μ) = μ := by
  funext x; dsimp only [ofSupermartingale, toSupermartingale]
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]
/-- `toSupermartingale` is a left inverse to `ofSupermartingale`. -/
@[simp, grind =] lemma toSupermartingale_ofSupermartingale (d : List Bool → ℝ) :
    toSupermartingale (ofSupermartingale d) = d := by
  funext x; dsimp only [ofSupermartingale, toSupermartingale]
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]
/-- `μ` is a semimeasure iff `toSupermartingale μ` is a tree supermartingale with root `≤ 1`. -/
theorem isSemimeasure_iff_isSupermartingale {μ : List Bool → ℝ} :
    IsSemimeasure μ ↔
      Computability.IsSupermartingale (toSupermartingale μ) ∧ toSupermartingale μ [] ≤ 1 := by
  rw [isSemimeasure_iff, Computability.isSupermartingale_iff, toSupermartingale_nil]
  refine ⟨fun ⟨hnn, hnil, hstep⟩ ↦ ⟨⟨fun x ↦ ?_, fun x ↦ ?_⟩, hnil⟩,
    fun ⟨⟨hnn, hstep⟩, hnil⟩ ↦ ⟨fun x ↦ ?_, hnil, fun x ↦ ?_⟩⟩
  · exact mul_nonneg (by positivity) (hnn x)
  · dsimp only [toSupermartingale]
    simp only [List.length_append, List.length_singleton, pow_succ']
    have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ x.length := by positivity
    nlinarith [hstep x]
  · exact nonneg_of_mul_nonneg_right (hnn x) (by positivity)
  · have h := hstep x
    dsimp only [toSupermartingale] at h
    simp only [List.length_append, List.length_singleton, pow_succ'] at h
    have hpow : (0 : ℝ) < (2 : ℝ) ^ x.length := by positivity
    nlinarith
/-- For every semimeasure `μ`, `toSupermartingale μ` is a tree supermartingale. -/
theorem IsSemimeasure.isSupermartingale_toSupermartingale {μ : List Bool → ℝ}
    (hμ : IsSemimeasure μ) : Computability.IsSupermartingale (toSupermartingale μ) :=
  (isSemimeasure_iff_isSupermartingale.mp hμ).1
/-- Rescaling any tree supermartingale `d` with `d [] ≤ 1` via `ofSupermartingale` produces a
semimeasure. -/
theorem isSemimeasure_ofSupermartingale {d : List Bool → ℝ}
    (hd : Computability.IsSupermartingale d) (hnil : d [] ≤ 1) :
    IsSemimeasure (ofSupermartingale d) := by
  rw [isSemimeasure_iff_isSupermartingale, toSupermartingale_ofSupermartingale]; exact ⟨hd, hnil⟩
/-- Every semimeasure `μ` is summable over any prefix-free set `S` of binary strings. -/
theorem IsSemimeasure.summable_of_isPrefixFree {μ : List Bool → ℝ} (hμ : IsSemimeasure μ)
    {S : Set (List Bool)} (hS : InformationTheory.IsPrefixFree S) :
    Summable (fun x : S ↦ μ x.1) := by
  refine (hμ.isSupermartingale_toSupermartingale.summable_two_inv_pow_mul hS).congr fun x ↦ ?_
  simpa [ofSupermartingale_def] using congr_fun (ofSupermartingale_toSupermartingale μ) x.1
/-- For any semimeasure `μ` and prefix-free set `S`, `∑' x : S, μ x.1 ≤ μ []`. -/
theorem IsSemimeasure.tsum_le_nil_of_isPrefixFree {μ : List Bool → ℝ} (hμ : IsSemimeasure μ)
    {S : Set (List Bool)} (hS : InformationTheory.IsPrefixFree S) :
    (∑' x : S, μ x.1) ≤ μ [] := by
  have hEq : (fun x : S ↦ μ x.1) =
      fun x : S ↦ (2 : ℝ)⁻¹ ^ x.1.length * toSupermartingale μ x.1 := by
    funext x
    simpa [ofSupermartingale_def] using
      (congr_fun (ofSupermartingale_toSupermartingale μ) x.1).symm
  rw [hEq, ← toSupermartingale_nil μ]
  exact hμ.isSupermartingale_toSupermartingale.tsum_two_inv_pow_mul_le hS
/-- For any semimeasure `μ` and prefix-free set `S`, `∑' x : S, μ x.1 ≤ 1`. -/
theorem IsSemimeasure.tsum_le_one_of_isPrefixFree {μ : List Bool → ℝ} (hμ : IsSemimeasure μ)
    {S : Set (List Bool)} (hS : InformationTheory.IsPrefixFree S) :
    (∑' x : S, μ x.1) ≤ 1 :=
  (hμ.tsum_le_nil_of_isPrefixFree hS).trans hμ.nil_le_one
/-- Pointwise agreement of `μ₁ μ₂ : List Bool → ℝ` on all nonempty binary strings `x ≠ []`. -/
@[expose, nolint defsWithUnderscore]
def EqOnNonempty (μ₁ μ₂ : List Bool → ℝ) : Prop := ∀ x : List Bool, x ≠ [] → μ₁ x = μ₂ x
/-- Definitional unfolding of `EqOnNonempty`. -/
lemma eqOnNonempty_def (μ₁ μ₂ : List Bool → ℝ) :
    EqOnNonempty μ₁ μ₂ = (∀ x : List Bool, x ≠ [] → μ₁ x = μ₂ x) := by rfl
/-- Logical characterization of `EqOnNonempty`. -/
@[simp, grind =] lemma eqOnNonempty_iff {μ₁ μ₂ : List Bool → ℝ} :
    EqOnNonempty μ₁ μ₂ ↔ ∀ x : List Bool, x ≠ [] → μ₁ x = μ₂ x := Iff.rfl
/-- `EqOnNonempty` is reflexive. -/
lemma EqOnNonempty.refl (μ : List Bool → ℝ) : EqOnNonempty μ μ := fun _ _ ↦ rfl
/-- `EqOnNonempty` is symmetric. -/
lemma EqOnNonempty.symm {μ₁ μ₂ : List Bool → ℝ} (h : EqOnNonempty μ₁ μ₂) :
    EqOnNonempty μ₂ μ₁ := fun x hx ↦ (h x hx).symm
/-- `EqOnNonempty` is transitive. -/
lemma EqOnNonempty.trans {μ₁ μ₂ μ₃ : List Bool → ℝ} (h₁₂ : EqOnNonempty μ₁ μ₂)
    (h₂₃ : EqOnNonempty μ₂ μ₃) : EqOnNonempty μ₁ μ₃ :=
  fun x hx ↦ (h₁₂ x hx).trans (h₂₃ x hx)
/-- Root normalization of `μ : List Bool → ℝ`, setting `[] ↦ 1` and preserving `μ x` for `x ≠ []`.
-/
@[nolint defsWithUnderscore]
def normalizeRoot (μ : List Bool → ℝ) (x : List Bool) : ℝ := if x = [] then 1 else μ x
/-- Definitional unfolding of `normalizeRoot`. -/
lemma normalizeRoot_def (μ : List Bool → ℝ) (x : List Bool) :
    normalizeRoot μ x = if x = [] then 1 else μ x := by rfl
/-- At `[]`, `normalizeRoot μ [] = 1`. -/
@[simp, grind =] lemma normalizeRoot_nil (μ : List Bool → ℝ) : normalizeRoot μ [] = 1 := by rfl
/-- On any nonempty binary string `x ≠ []`, `normalizeRoot μ x = μ x`. -/
lemma normalizeRoot_of_ne_nil (μ : List Bool → ℝ) {x : List Bool} (hx : x ≠ []) :
    normalizeRoot μ x = μ x := ite_eq_right_iff.mpr fun h ↦ (hx h).elim
/-- `normalizeRoot μ` agrees with `μ` on all nonempty binary strings. -/
lemma eqOnNonempty_normalizeRoot (μ : List Bool → ℝ) : EqOnNonempty (normalizeRoot μ) μ :=
  fun _ hx ↦ normalizeRoot_of_ne_nil μ hx
/-- Normalizing the root value of a semimeasure to `1` preserves `IsSemimeasure`. -/
theorem IsSemimeasure.normalizeRoot {μ : List Bool → ℝ} (hμ : IsSemimeasure μ) :
    IsSemimeasure (Papers.arxiv_2608_01005.normalizeRoot μ) := by
  refine ⟨fun x ↦ ?_, by simp, fun x ↦ ?_⟩
  · rw [normalizeRoot_def]; split_ifs; exacts [zero_le_one, hμ.nonneg x]
  · have hf : x ++ [false] ≠ [] := List.append_ne_nil_of_right_ne_nil x (by decide)
    have ht : x ++ [true] ≠ [] := List.append_ne_nil_of_right_ne_nil x (by decide)
    rw [normalizeRoot_of_ne_nil μ hf, normalizeRoot_of_ne_nil μ ht, normalizeRoot_def]
    split_ifs with hx
    · subst hx; exact (hμ.step_le []).trans hμ.nil_le_one
    · exact hμ.step_le x
end Semimeasure

section EnumerableSemimeasure
private lemma computable_comp {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : β → γ} {g : α → β} (hf : Computable f) (hg : Computable g) :
    Computable (fun a ↦ f (g a)) := hf.comp hg
private lemma computable₂_comp {α β γ σ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable γ] [Primcodable σ] {f : β → γ → σ} {g : α → β} {h : α → γ}
    (hf : Computable₂ f) (hg : Computable g) (hh : Computable h) :
    Computable (fun a ↦ f (g a) (h a)) := hf.comp hg hh
private lemma computablePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} (hp : ComputablePred p) {f : α → β} (hf : Computable f) :
    ComputablePred (fun a ↦ p (f a)) :=
  ComputablePred.computable_of_manyOneReducible ⟨f, hf, fun _ ↦ Iff.rfl⟩ hp
private lemma rePred_rat_lt_comp {γ : Type*} [Primcodable γ] {r₁ r₂ : γ → ℚ}
    (hr₁ : Computable r₁) (hr₂ : Computable r₂) :
    REPred (fun c : γ ↦ r₁ c < r₂ c) :=
  (computablePred_comp Computability.computablePred_rat_lt (hr₁.pair hr₂)).to_re
private lemma isLeftCE_lt_comp {β γ : Type*} [Primcodable β] [Primcodable γ]
    {f : β → ℝ} (hf : Computability.IsLeftCE f) {g : γ → β} {r : γ → ℚ}
    (hg : Computable g) (hr : Computable r) :
    REPred (fun c : γ ↦ (r c : ℝ) < f (g c)) :=
  Partrec.comp hf (hg.pair hr)
private lemma isLeftCE_ite {α : Type*} [Primcodable α] {P : α → Prop} [DecidablePred P]
    (hP : ComputablePred P) {f g : α → ℝ}
    (hf : Computability.IsLeftCE f) (hg : Computability.IsLeftCE g) :
    Computability.IsLeftCE (fun a ↦ if P a then f a else g a) := by
  have hP₁ : REPred (fun p : α × ℚ ↦ P p.1) := (computablePred_comp hP Computable.fst).to_re
  have hP₂ : REPred (fun p : α × ℚ ↦ ¬ P p.1) := (computablePred_comp hP.not Computable.fst).to_re
  refine ((hP₁.and hf).or (hP₂.and hg)).of_eq fun ⟨a, q⟩ ↦ ?_
  dsimp only; by_cases h : P a <;> simp [h]
private lemma isLeftCE_rat_mul_of_pos {α : Type*} [Primcodable α] {c : α → ℚ}
    (hc : Computable c) (hpos : ∀ a, 0 < c a) {f : α → ℝ} (hf : Computability.IsLeftCE f) :
    Computability.IsLeftCE (fun a ↦ (c a : ℝ) * f a) := by
  have hmap : Computable (fun p : α × ℚ ↦ (p.1, p.2 / c p.1)) :=
    Computable.fst.pair
      (Computability.computable_rat_div.comp Computable.snd (hc.comp Computable.fst))
  refine (Partrec.comp hf hmap).of_eq fun ⟨a, q⟩ ↦ ?_
  dsimp only; rw [Rat.cast_div, div_lt_iff₀' (Rat.cast_pos.mpr (hpos a))]

/-- A semimeasure `μ : List Bool → ℝ` is *enumerable* (or *lower-semicomputable*) if it is both a
semimeasure and a left-c.e. function. -/
@[expose, nolint defsWithUnderscore] def IsEnumerableSemimeasure (μ : List Bool → ℝ) : Prop :=
  IsSemimeasure μ ∧ Computability.IsLeftCE μ
/-- Definitional unfolding of `IsEnumerableSemimeasure`. -/
lemma isEnumerableSemimeasure_def (μ : List Bool → ℝ) :
    IsEnumerableSemimeasure μ = (IsSemimeasure μ ∧ Computability.IsLeftCE μ) := by rfl
/-- Logical characterization of `IsEnumerableSemimeasure`. -/
@[simp, grind =] lemma isEnumerableSemimeasure_iff {μ : List Bool → ℝ} :
    IsEnumerableSemimeasure μ ↔ IsSemimeasure μ ∧ Computability.IsLeftCE μ := Iff.rfl
/-- Underlying semimeasure property of an enumerable semimeasure. -/
lemma IsEnumerableSemimeasure.isSemimeasure {μ : List Bool → ℝ}
    (hμ : IsEnumerableSemimeasure μ) : IsSemimeasure μ := hμ.1
/-- Underlying left-c.e. property of an enumerable semimeasure. -/
lemma IsEnumerableSemimeasure.isLeftCE {μ : List Bool → ℝ}
    (hμ : IsEnumerableSemimeasure μ) : Computability.IsLeftCE μ := hμ.2
/-- Normalizing the root value of an enumerable semimeasure to `1` preserves
`IsEnumerableSemimeasure`. -/
theorem IsEnumerableSemimeasure.normalizeRoot {μ : List Bool → ℝ}
    (hμ : IsEnumerableSemimeasure μ) :
    IsEnumerableSemimeasure (Papers.arxiv_2608_01005.normalizeRoot μ) := by
  refine ⟨hμ.isSemimeasure.normalizeRoot, ?_⟩
  have hnil : ComputablePred (fun x : List Bool ↦ x = []) :=
    (Primrec.eq.comp Primrec.id (Primrec.const ([] : List Bool))).computablePred
  exact isLeftCE_ite hnil
    (by simpa using (Computability.isLeftCEReal_ratCast 1).isLeftCE_const) hμ.isLeftCE
/-- Rescaling `d : List Bool → ℝ` by `ofSupermartingale` preserves `Computability.IsLeftCE`. -/
theorem isLeftCE_ofSupermartingale {d : List Bool → ℝ} (hd : Computability.IsLeftCE d) :
    Computability.IsLeftCE (ofSupermartingale d) := by
  have hc : Computable (fun x : List Bool ↦ (2 : ℚ)⁻¹ ^ x.length) :=
    Computability.computable_rat_pow.comp
      (Computable.const (2 : ℚ)⁻¹) Primrec.list_length.to_comp
  refine (isLeftCE_rat_mul_of_pos hc (fun _ ↦ by positivity) hd).of_eq fun ⟨x, q⟩ ↦ ?_
  dsimp only [ofSupermartingale]; rw [Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat]
/-- Rescaling `μ : List Bool → ℝ` by `toSupermartingale` preserves `Computability.IsLeftCE`. -/
theorem isLeftCE_toSupermartingale_iff {μ : List Bool → ℝ} :
    Computability.IsLeftCE (toSupermartingale μ) ↔ Computability.IsLeftCE μ := by
  refine ⟨fun h ↦ by simpa using isLeftCE_ofSupermartingale h, fun h ↦ ?_⟩
  have hc : Computable (fun x : List Bool ↦ (2 : ℚ) ^ x.length) :=
    Computability.computable_rat_pow.comp (Computable.const (2 : ℚ)) Primrec.list_length.to_comp
  refine (isLeftCE_rat_mul_of_pos hc (fun _ ↦ by positivity) h).of_eq fun ⟨x, q⟩ ↦ ?_
  dsimp only [toSupermartingale]; rw [Rat.cast_pow, Rat.cast_ofNat]
/-- `μ` is an enumerable semimeasure iff `toSupermartingale μ` is a left-c.e. tree supermartingale
with initial capital at most `1`. -/
theorem isEnumerableSemimeasure_iff_isCESupermartingale {μ : List Bool → ℝ} :
    IsEnumerableSemimeasure μ ↔
      Computability.IsCESupermartingale (toSupermartingale μ) ∧ toSupermartingale μ [] ≤ 1 := by
  rw [isEnumerableSemimeasure_iff, Computability.isCESupermartingale_iff,
    isSemimeasure_iff_isSupermartingale, isLeftCE_toSupermartingale_iff]
  tauto
/-- Canonical universal enumeration of all enumerable semimeasures, obtained by rescaling
`Computability.enumCESupermartingale`. -/
@[nolint defsWithUnderscore]
noncomputable def enumSemimeasure (e : ℕ) (x : List Bool) : ℝ :=
  ofSupermartingale (Computability.enumCESupermartingale e) x
/-- Definitional unfolding of `enumSemimeasure`. -/
lemma enumSemimeasure_def (e : ℕ) (x : List Bool) :
    enumSemimeasure e x = ofSupermartingale (Computability.enumCESupermartingale e) x := by rfl
/-- For every index `e : ℕ`, `enumSemimeasure e` is an enumerable semimeasure. -/
theorem isEnumerableSemimeasure_enumSemimeasure (e : ℕ) :
    IsEnumerableSemimeasure (enumSemimeasure e) := by
  have hd := Computability.isCESupermartingale_enumCESupermartingale e
  exact ⟨isSemimeasure_ofSupermartingale hd.isSupermartingale
    (Computability.enumCESupermartingale_nil_le_one e),
    isLeftCE_ofSupermartingale hd.isLeftCE⟩
private lemma isLeftCE_enumCESupermartingale_uncurried :
    Computability.IsLeftCE
      (fun p : ℕ × List Bool ↦ Computability.enumCESupermartingale p.1 p.2) := by
  let g : ℕ → ℕ × List Bool → ℚ :=
    fun s p ↦ Computability.superEnvelope (Computability.trimmedBetList p.1 s) p.2
  have hg : Computable₂ g := Computable₂.mk <|
    (Computability.computable_superEnvelope_trimmedBetList.comp
      (((Computable.fst.comp Computable.snd).pair Computable.fst).pair
        (Computable.snd.comp Computable.snd))).of_eq fun _ ↦ rfl
  exact Computability.isLeftCE_of_tendsto_computable_rat g hg
    (fun p ↦ Computability.monotone_superEnvelope_trimmedBetList p.1 p.2)
    (fun p ↦ Computability.tendsto_superEnvelope_trimmedBetList p.1 p.2)
/-- The uncurried universal semimeasure enumeration `(e, x) ↦ enumSemimeasure e x` is uniformly
left-c.e. on `ℕ × List Bool`. -/
theorem isLeftCE_enumSemimeasure :
    Computability.IsLeftCE (fun p : ℕ × List Bool ↦ enumSemimeasure p.1 p.2) := by
  have hc : Computable (fun p : ℕ × List Bool ↦ (2 : ℚ)⁻¹ ^ p.2.length) :=
    Computability.computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹)
      (Primrec.list_length.comp Primrec.snd).to_comp
  refine (isLeftCE_rat_mul_of_pos hc (fun _ ↦ by positivity)
    isLeftCE_enumCESupermartingale_uncurried).of_eq fun ⟨p, q⟩ ↦ ?_
  dsimp only [enumSemimeasure, ofSupermartingale]
  rw [Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat]
/-- Every enumerable semimeasure `μ` appears in `enumSemimeasure` at some index `e : ℕ`. -/
theorem exists_enumSemimeasure_eq {μ : List Bool → ℝ} (hμ : IsEnumerableSemimeasure μ) :
    ∃ e : ℕ, ∀ x : List Bool, enumSemimeasure e x = μ x := by
  rcases isEnumerableSemimeasure_iff_isCESupermartingale.mp hμ with ⟨hd, hnil⟩
  obtain ⟨e, he⟩ := Computability.exists_enumCESupermartingale_eq_of_nil_le_one hd hnil
  refine ⟨e, fun x ↦ ?_⟩
  rw [enumSemimeasure_def, ofSupermartingale_def, he x, ← ofSupermartingale_def,
    ofSupermartingale_toSupermartingale]
private def enumSemimeasureRatApprox (e s : ℕ) (x : List Bool) : ℚ :=
  (2 : ℚ)⁻¹ ^ x.length * Computability.superEnvelope (Computability.trimmedBetList e s) x
private lemma computable_enumSemimeasureRatApprox (e : ℕ) :
    Computable₂ (enumSemimeasureRatApprox e) :=
  Computable₂.mk <|
    (Computability.computable_rat_mul.comp
      (Computability.computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹)
        (Primrec.list_length.comp Primrec.snd).to_comp)
      (Computability.computable_superEnvelope_trimmedBetList.comp
        (((Computable.const e).pair Computable.fst).pair Computable.snd))).of_eq fun _ ↦ rfl
/-- A function `μ : List Bool → ℝ` is an enumerable semimeasure iff it is a semimeasure and admits a
computable, pointwise monotone rational approximation converging to `μ` from below. -/
theorem isEnumerableSemimeasure_iff_exists_computable_rat_approx {μ : List Bool → ℝ} :
    IsEnumerableSemimeasure μ ↔
      IsSemimeasure μ ∧ ∃ g : ℕ → List Bool → ℚ, Computable₂ g ∧
        (∀ x : List Bool, Monotone (fun s ↦ g s x)) ∧
        ∀ x : List Bool, Filter.Tendsto (fun s ↦ (g s x : ℝ)) Filter.atTop (nhds (μ x)) := by
  refine ⟨fun hμ ↦ ⟨hμ.isSemimeasure, ?_⟩, fun ⟨hsem, g, hg, hmono, htend⟩ ↦
    ⟨hsem, Computability.isLeftCE_of_tendsto_computable_rat g hg hmono htend⟩⟩
  obtain ⟨e, he⟩ := exists_enumSemimeasure_eq hμ
  refine ⟨enumSemimeasureRatApprox e, computable_enumSemimeasureRatApprox e,
    fun x _ _ hle ↦ mul_le_mul_of_nonneg_left
      (Computability.monotone_superEnvelope_trimmedBetList e x hle) (by positivity),
    fun x ↦ ?_⟩
  rw [← he x]
  refine ((Computability.tendsto_superEnvelope_trimmedBetList e x).const_mul
    ((2 : ℝ)⁻¹ ^ x.length)).congr fun s ↦ ?_
  dsimp only [enumSemimeasureRatApprox]
  rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat]
/-- The silent semimeasure assigning `1` to `[]` and `0` to every nonempty string `x ≠ []`. -/
@[nolint defsWithUnderscore]
def zeroSemimeasure (x : List Bool) : ℝ := if x = [] then 1 else 0
/-- Definitional unfolding of `zeroSemimeasure`. -/
lemma zeroSemimeasure_def (x : List Bool) : zeroSemimeasure x = if x = [] then 1 else 0 := by rfl
/-- At `[]`, `zeroSemimeasure [] = 1`. -/
@[simp, grind =] lemma zeroSemimeasure_nil : zeroSemimeasure [] = 1 := by rfl
/-- On any nonempty string `x ≠ []`, `zeroSemimeasure x = 0`. -/
lemma zeroSemimeasure_of_ne_nil {x : List Bool} (hx : x ≠ []) : zeroSemimeasure x = 0 :=
  ite_eq_right_iff.mpr fun h ↦ (hx h).elim
/-- `zeroSemimeasure` is a semimeasure. -/
theorem isSemimeasure_zeroSemimeasure : IsSemimeasure zeroSemimeasure := by
  have h0 : IsSemimeasure (fun _ : List Bool ↦ (0 : ℝ)) :=
    ⟨fun _ ↦ le_rfl, zero_le_one, fun _ ↦ by norm_num⟩
  exact h0.normalizeRoot
/-- `zeroSemimeasure` is an enumerable semimeasure. -/
theorem isEnumerableSemimeasure_zeroSemimeasure : IsEnumerableSemimeasure zeroSemimeasure := by
  have h0 : IsEnumerableSemimeasure (fun _ : List Bool ↦ (0 : ℝ)) :=
    ⟨⟨fun _ ↦ le_rfl, zero_le_one, fun _ ↦ by norm_num⟩,
      by simpa using (Computability.isLeftCEReal_ratCast 0).isLeftCE_const⟩
  exact h0.normalizeRoot
/-- The uniform fair-coin semimeasure `x ↦ 2⁻¹ ^ x.length`. -/
@[nolint defsWithUnderscore]
noncomputable def uniformSemimeasure (x : List Bool) : ℝ := (2 : ℝ)⁻¹ ^ x.length
/-- Definitional unfolding of `uniformSemimeasure`. -/
lemma uniformSemimeasure_def (x : List Bool) : uniformSemimeasure x = (2 : ℝ)⁻¹ ^ x.length := by rfl
/-- At `[]`, `uniformSemimeasure [] = 1`. -/
@[simp, grind =] lemma uniformSemimeasure_nil : uniformSemimeasure [] = 1 := by
  simp [uniformSemimeasure]
/-- `uniformSemimeasure` is a semimeasure. -/
theorem isSemimeasure_uniformSemimeasure : IsSemimeasure uniformSemimeasure := by
  have hEq : uniformSemimeasure = ofSupermartingale (fun _ ↦ 1) := by
    funext x; simp [uniformSemimeasure, ofSupermartingale]
  rw [hEq]
  exact isSemimeasure_ofSupermartingale
    (Computability.isMartingale_const zero_le_one).isSupermartingale le_rfl
/-- `uniformSemimeasure` is an enumerable semimeasure. -/
theorem isEnumerableSemimeasure_uniformSemimeasure :
    IsEnumerableSemimeasure uniformSemimeasure := by
  have hEq : uniformSemimeasure = ofSupermartingale (fun _ ↦ ((1 : ℚ) : ℝ)) := by
    funext x; simp [uniformSemimeasure, ofSupermartingale]
  refine ⟨isSemimeasure_uniformSemimeasure, ?_⟩
  rw [hEq]; exact isLeftCE_ofSupermartingale (Computability.isLeftCEReal_ratCast 1).isLeftCE_const
end EnumerableSemimeasure

section Mixtures
/-- The pointwise product of two nonnegative left-c.e. functions on `[Primcodable α]` is left-c.e.
-/
theorem isLeftCE_mul_of_nonneg {α : Type*} [Primcodable α] {f g : α → ℝ}
    (hf : Computability.IsLeftCE f) (hg : Computability.IsLeftCE g)
    (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ a, 0 ≤ g a) :
    Computability.IsLeftCE (fun a ↦ f a * g a) := by
  have hneg : REPred (fun p : α × ℚ ↦ p.2 < 0) :=
    (computablePred_comp Computability.computablePred_rat_lt
      (Computable.snd.pair (Computable.const (0 : ℚ)))).to_re
  have hrpos : REPred (fun x : (α × ℚ) × ℚ ↦ 0 < x.2) :=
    (computablePred_comp Computability.computablePred_rat_lt
      ((Computable.const (0 : ℚ)).pair Computable.snd)).to_re
  have hrf : REPred (fun x : (α × ℚ) × ℚ ↦ (x.2 : ℝ) < f x.1.1) :=
    Partrec.comp hf ((Computable.fst.comp Computable.fst).pair Computable.snd)
  have hdiv : Computable (fun x : (α × ℚ) × ℚ ↦ x.1.2 / x.2) :=
    Computability.computable_rat_div.comp (Computable.snd.comp Computable.fst) Computable.snd
  have hrg : REPred (fun x : (α × ℚ) × ℚ ↦ ((x.1.2 / x.2 : ℚ) : ℝ) < g x.1.1) :=
    Partrec.comp hg ((Computable.fst.comp Computable.fst).pair hdiv)
  have hex : REPred (fun p : α × ℚ ↦
      ∃ r : ℚ, 0 < r ∧ (r : ℝ) < f p.1 ∧ ((p.2 / r : ℚ) : ℝ) < g p.1) :=
    PaperLib.REPred.exists_primcodable (hrpos.and (hrf.and hrg))
  refine (hneg.or hex).of_eq fun ⟨a, q⟩ ↦ ⟨?_, ?_⟩
  · rintro (hq | ⟨r, hr, hrf', hrg'⟩)
    · exact (Rat.cast_lt_zero.mpr hq).trans_le (mul_nonneg (hf0 a) (hg0 a))
    · rw [Rat.cast_div, div_lt_iff₀' (Rat.cast_pos.mpr hr)] at hrg'
      exact hrg'.trans_le (mul_le_mul_of_nonneg_right hrf'.le (hg0 a))
  · intro hlt
    rcases lt_or_ge q 0 with hq | hq
    · exact Or.inl hq
    · have hqR : (0 : ℝ) ≤ (q : ℝ) := Rat.cast_nonneg.mpr hq
      have hpos_prod : 0 < f a * g a := hqR.trans_lt hlt
      have hg_pos : 0 < g a := by
        rcases (hg0 a).eq_or_lt with h0 | hpos
        · exfalso; rw [← h0, mul_zero] at hpos_prod; exact lt_irrefl 0 hpos_prod
        · exact hpos
      have hdiv_lt : (q : ℝ) / g a < f a := (div_lt_iff₀ hg_pos).mpr hlt
      obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn hdiv_lt
      have hr_pos : 0 < r := Rat.cast_pos.mp ((div_nonneg hqR hg_pos.le).trans_lt hr₁)
      have hqr : ((q / r : ℚ) : ℝ) < g a := by
        rw [Rat.cast_div, div_lt_iff₀' (Rat.cast_pos.mpr hr_pos)]
        exact (div_lt_iff₀ hg_pos).mp hr₁
      exact Or.inr ⟨r, hr_pos, hr₂, hqr⟩
private lemma list_sum_eq_sum_range_getD :
    ∀ L : List ℚ, L.sum = ∑ i ∈ Finset.range L.length, L.getD i 0
  | [] => by simp
  | r :: rs => by
    rw [List.sum_cons, List.length_cons, Finset.sum_range_succ', List.getD_cons_zero,
      list_sum_eq_sum_range_getD rs, add_comm]
    simp
private lemma computable_list_sum_rat : Computable (List.sum : List ℚ → ℚ) := by
  let rev (L : List ℚ) : List ℚ := L.reverse
  have hrev : Computable rev := Computable.list_reverse
  have hstep := Computable.option_casesOn (α := List ℚ × (ℕ × ℚ))
    (Computable.list_getElem?.comp (hrev.comp Computable.fst) (Computable.fst.comp Computable.snd))
    (Computable.snd.comp Computable.snd)
    (Computability.computable_rat_add.comp Computable.snd
      (Computable.snd.comp (Computable.snd.comp Computable.fst))).to₂
  refine (Computable.nat_rec (Computable.list_length.comp hrev)
    (Computable.const (0 : ℚ)) hstep.to₂).of_eq fun L ↦ ?_
  suffices ∀ k : ℕ,
      Nat.rec (0 : ℚ) (fun i ih ↦ Option.casesOn (rev L)[i]? ih fun r ↦ r + ih) k =
        ((rev L).take k).foldl (fun acc r ↦ r + acc) 0 by
    have hfin := this (rev L).length
    rw [List.take_length, List.foldl_reverse] at hfin
    exact hfin.trans List.sum_eq_foldr.symm
  intro k; induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only; rw [ih]
    by_cases hk : k < (rev L).length
    · rw [List.getElem?_eq_getElem hk, List.take_succ_eq_append_getElem hk, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
    · have hle : (rev L).length ≤ k := not_lt.mp hk
      rw [List.getElem?_eq_none hle, List.take_of_length_le hle,
        List.take_of_length_le (hle.trans (Nat.le_succ k))]
/-- The countable series `a ↦ ∑' i : ℕ, h (i, a)` of a uniformly left-c.e., nonnegative, pointwise
summable family `h : ℕ × α → ℝ` is left-c.e. -/
theorem isLeftCE_tsum_of_nonneg {α : Type*} [Primcodable α] {h : ℕ × α → ℝ}
    (hh : Computability.IsLeftCE h) (h0 : ∀ i a, 0 ≤ h (i, a))
    (hsum : ∀ a, Summable (fun i : ℕ ↦ h (i, a))) :
    Computability.IsLeftCE (fun a ↦ ∑' i : ℕ, h (i, a)) := by
  have hq : Computable (fun x : (α × ℚ) × List ℚ ↦ x.1.2) :=
    computable_comp Computable.snd Computable.fst
  have hsumL : Computable (fun x : (α × ℚ) × List ℚ ↦ x.2.sum) :=
    computable_comp computable_list_sum_rat Computable.snd
  have hlt_sum : REPred (fun x : (α × ℚ) × List ℚ ↦ x.1.2 < x.2.sum) :=
    rePred_rat_lt_comp hq hsumL
  have hlenL : Computable (fun x : (α × ℚ) × List ℚ ↦ x.2.length) :=
    computable_comp Primrec.list_length.to_comp Computable.snd
  have hrange : Computable (fun x : (α × ℚ) × List ℚ ↦ List.range x.2.length) :=
    computable_comp Primrec.list_range.to_comp hlenL
  have hfst3 : Computable (fun y : ((α × ℚ) × List ℚ) × ℕ ↦ y.1.1.1) :=
    computable_comp Computable.fst (computable_comp Computable.fst Computable.fst)
  have hL3 : Computable (fun y : ((α × ℚ) × List ℚ) × ℕ ↦ y.1.2) :=
    computable_comp Computable.snd Computable.fst
  have hgetD : Computable (fun y : ((α × ℚ) × List ℚ) × ℕ ↦ y.1.2.getD y.2 0) :=
    computable₂_comp (f := fun (l : List ℚ) (n : ℕ) ↦ l.getD n 0)
      (Primrec.list_getD (0 : ℚ)).to_comp hL3 Computable.snd
  have hterm : REPred (fun y : ((α × ℚ) × List ℚ) × ℕ ↦
      (y.1.2.getD y.2 0 : ℝ) < h (y.2, y.1.1.1)) :=
    isLeftCE_lt_comp hh (Computable.snd.pair hfst3) hgetD
  have hall : REPred (fun x : (α × ℚ) × List ℚ ↦
      ∀ i ∈ List.range x.2.length, (x.2.getD i 0 : ℝ) < h (i, x.1.1)) :=
    PaperLib.REPred.forall_mem_list hrange hterm
  refine (PaperLib.REPred.exists_primcodable (hlt_sum.and hall)).of_eq fun ⟨a, q⟩ ↦ ⟨?_, ?_⟩
  · rintro ⟨L, hqL, hL⟩
    have hqR : (q : ℝ) < (L.sum : ℝ) := Rat.cast_lt.mpr hqL
    rw [list_sum_eq_sum_range_getD L, Rat.cast_sum] at hqR
    refine hqR.trans_le ((Finset.sum_le_sum fun i hi ↦ ?_).trans
      ((hsum a).sum_le_tsum (Finset.range L.length) fun i _ ↦ h0 i a))
    exact (hL i (List.mem_range.mpr (Finset.mem_range.mp hi))).le
  · intro hlt
    obtain ⟨N, hN⟩ := (((hsum a).hasSum.tendsto_sum_nat).eventually (Ioi_mem_nhds hlt)).exists
    let S : ℝ := ∑ i ∈ Finset.range N, h (i, a)
    let δ : ℝ := (S - (q : ℝ)) / (N + 1 : ℝ)
    have hδ : 0 < δ := div_pos (sub_pos.mpr hN) (Nat.cast_add_one_pos N)
    have hex_r : ∀ i : ℕ, ∃ r : ℚ, h (i, a) - δ < (r : ℝ) ∧ (r : ℝ) < h (i, a) :=
      fun i ↦ exists_rat_btwn (sub_lt_self (h (i, a)) hδ)
    let r (i : ℕ) : ℚ := Classical.choose (hex_r i)
    have hr₁ (i : ℕ) : h (i, a) - δ < (r i : ℝ) := (Classical.choose_spec (hex_r i)).1
    have hr₂ (i : ℕ) : (r i : ℝ) < h (i, a) := (Classical.choose_spec (hex_r i)).2
    let L : List ℚ := List.ofFn (fun i : Fin N ↦ r i.1)
    have hL_len : L.length = N := List.length_ofFn
    have hL_get : ∀ i < N, L.getD i 0 = r i := fun i hi ↦ by
      have hi' : i < L.length := hL_len ▸ hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some,
        List.getElem_ofFn]
    refine ⟨L, (Rat.cast_lt (K := ℝ)).mp ?_, fun i hi ↦ ?_⟩
    · rw [list_sum_eq_sum_range_getD L, hL_len, Rat.cast_sum]
      have hsum_le : S - (N : ℝ) * δ ≤ ∑ i ∈ Finset.range N, (L.getD i 0 : ℝ) := by
        have hsub : S - (N : ℝ) * δ = ∑ i ∈ Finset.range N, (h (i, a) - δ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [hsub]; refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [hL_get i (Finset.mem_range.mp hi)]; exact (hr₁ i).le
      have hmul := mul_lt_mul_of_pos_right (lt_add_one (N : ℝ)) hδ
      have hcancel : ((N : ℝ) + 1) * δ = S - (q : ℝ) :=
        mul_div_cancel₀ _ (Nat.cast_add_one_pos N).ne'
      linarith only [hmul, hcancel, hsum_le]
    · rw [hL_get i (hL_len ▸ List.mem_range.mp hi)]; exact hr₂ i

/-- A sequence of weights `w : ℕ → ℝ` is a *mixture weight* if it is left-c.e., strictly positive
at every index `i : ℕ`, summable, and has total sum `∑' i : ℕ, w i ≤ 1`. -/
@[expose, nolint defsWithUnderscore] def IsMixtureWeight (w : ℕ → ℝ) : Prop :=
  Computability.IsLeftCE w ∧ (∀ i : ℕ, 0 < w i) ∧ Summable w ∧ (∑' i : ℕ, w i) ≤ 1
/-- Definitional unfolding of `IsMixtureWeight`. -/
lemma isMixtureWeight_def (w : ℕ → ℝ) : IsMixtureWeight w =
    (Computability.IsLeftCE w ∧ (∀ i : ℕ, 0 < w i) ∧ Summable w ∧ (∑' i : ℕ, w i) ≤ 1) := by rfl
/-- Logical characterization of `IsMixtureWeight`. -/
@[simp, grind =] lemma isMixtureWeight_iff {w : ℕ → ℝ} : IsMixtureWeight w ↔
    Computability.IsLeftCE w ∧ (∀ i : ℕ, 0 < w i) ∧ Summable w ∧ (∑' i : ℕ, w i) ≤ 1 := Iff.rfl
/-- Every mixture weight function is left-c.e. -/
lemma IsMixtureWeight.isLeftCE {w : ℕ → ℝ} (hw : IsMixtureWeight w) :
    Computability.IsLeftCE w := hw.1
/-- Every mixture weight is strictly positive at every index `i : ℕ`. -/
lemma IsMixtureWeight.pos {w : ℕ → ℝ} (hw : IsMixtureWeight w) (i : ℕ) : 0 < w i := hw.2.1 i
/-- Every mixture weight is nonnegative at every index `i : ℕ`. -/
lemma IsMixtureWeight.nonneg {w : ℕ → ℝ} (hw : IsMixtureWeight w) (i : ℕ) :
    0 ≤ w i := (hw.pos i).le
/-- Every mixture weight sequence is summable. -/
lemma IsMixtureWeight.summable {w : ℕ → ℝ} (hw : IsMixtureWeight w) : Summable w := hw.2.2.1
/-- The total sum of a mixture weight sequence is at most `1`. -/
lemma IsMixtureWeight.tsum_le_one {w : ℕ → ℝ} (hw : IsMixtureWeight w) :
    (∑' i : ℕ, w i) ≤ 1 := hw.2.2.2
/-- Every individual weight `w i` of a mixture weight sequence is at most `1`. -/
lemma IsMixtureWeight.le_one {w : ℕ → ℝ} (hw : IsMixtureWeight w) (i : ℕ) : w i ≤ 1 :=
  (by simpa using hw.summable.sum_le_tsum {i} fun j _ ↦ hw.nonneg j : w i ≤ ∑' j, w j).trans
    hw.tsum_le_one
/-- Canonical geometric mixture weight `i ↦ 2⁻¹ ^ (i + 1)`. -/
@[nolint defsWithUnderscore]
noncomputable def geomWeight (i : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ (i + 1)
/-- Definitional unfolding of `geomWeight`. -/
lemma geomWeight_def (i : ℕ) : geomWeight i = (2 : ℝ)⁻¹ ^ (i + 1) := by rfl
/-- `geomWeight` is summable over `ℕ`. -/
theorem summable_geomWeight : Summable geomWeight :=
  (summable_geometric_two.mul_left (2 : ℝ)⁻¹).congr fun i ↦ by
    rw [geomWeight_def, pow_succ', one_div]
/-- The geometric mixture weights sum to `1`. -/
theorem tsum_geomWeight : (∑' i : ℕ, geomWeight i) = 1 := by
  calc (∑' i : ℕ, geomWeight i)
      = ∑' i : ℕ, (2 : ℝ)⁻¹ * (1 / 2 : ℝ) ^ i := by
        congr 1; ext i; rw [geomWeight_def, pow_succ', one_div]
    _ = (2 : ℝ)⁻¹ * ∑' i : ℕ, (1 / 2 : ℝ) ^ i := tsum_mul_left
    _ = 1 := by rw [tsum_geometric_two]; norm_num
/-- `geomWeight` satisfies `IsMixtureWeight`. -/
theorem isMixtureWeight_geomWeight : IsMixtureWeight geomWeight := by
  refine ⟨?_, fun _ ↦ by rw [geomWeight_def]; positivity, summable_geomWeight, tsum_geomWeight.le⟩
  have hcomp : Computable (fun i : ℕ ↦ (2 : ℚ)⁻¹ ^ (i + 1)) :=
    Computability.computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹) Primrec.succ.to_comp
  refine (Computability.isLeftCE_ratCast.comp hcomp).of_eq fun ⟨i, q⟩ ↦ ?_
  dsimp only [geomWeight]; rw [Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat]
/-- An indexed family `ν : ℕ → List Bool → ℝ` is an *enumeration of enumerable semimeasures* if
each `ν i` is an enumerable semimeasure and `(i, x) ↦ ν i x` is uniformly left-c.e. -/
@[expose, nolint defsWithUnderscore] def IsSemimeasureEnum (ν : ℕ → List Bool → ℝ) : Prop :=
  (∀ i : ℕ, IsEnumerableSemimeasure (ν i)) ∧
    Computability.IsLeftCE (fun p : ℕ × List Bool ↦ ν p.1 p.2)
/-- Definitional unfolding of `IsSemimeasureEnum`. -/
lemma isSemimeasureEnum_def (ν : ℕ → List Bool → ℝ) : IsSemimeasureEnum ν =
    ((∀ i : ℕ, IsEnumerableSemimeasure (ν i)) ∧
      Computability.IsLeftCE (fun p : ℕ × List Bool ↦ ν p.1 p.2)) := by rfl
/-- Logical characterization of `IsSemimeasureEnum`. -/
@[simp, grind =] lemma isSemimeasureEnum_iff {ν : ℕ → List Bool → ℝ} : IsSemimeasureEnum ν ↔
    (∀ i : ℕ, IsEnumerableSemimeasure (ν i)) ∧
      Computability.IsLeftCE (fun p : ℕ × List Bool ↦ ν p.1 p.2) := Iff.rfl
/-- Every member `ν i` of a semimeasure enumeration is an enumerable semimeasure. -/
lemma IsSemimeasureEnum.isEnumerableSemimeasure {ν : ℕ → List Bool → ℝ}
    (hν : IsSemimeasureEnum ν) (i : ℕ) : IsEnumerableSemimeasure (ν i) := hν.1 i
/-- Every member `ν i` of a semimeasure enumeration is a semimeasure. -/
lemma IsSemimeasureEnum.isSemimeasure {ν : ℕ → List Bool → ℝ}
    (hν : IsSemimeasureEnum ν) (i : ℕ) : IsSemimeasure (ν i) := (hν.1 i).isSemimeasure
/-- Uniform left-c.e. property of a semimeasure enumeration `ν`. -/
lemma IsSemimeasureEnum.isLeftCE {ν : ℕ → List Bool → ℝ} (hν : IsSemimeasureEnum ν) :
    Computability.IsLeftCE (fun p : ℕ × List Bool ↦ ν p.1 p.2) := hν.2
/-- The canonical enumeration `enumSemimeasure` satisfies `IsSemimeasureEnum`. -/
theorem isSemimeasureEnum_enumSemimeasure : IsSemimeasureEnum enumSemimeasure :=
  ⟨isEnumerableSemimeasure_enumSemimeasure, isLeftCE_enumSemimeasure⟩
/-- The weighted semimeasure mixture `x ↦ ∑' i : ℕ, w i * ν i x` of `ν` with weights `w`. -/
@[nolint defsWithUnderscore]
noncomputable def semimeasureMixture (ν : ℕ → List Bool → ℝ) (w : ℕ → ℝ) (x : List Bool) : ℝ :=
  ∑' i : ℕ, w i * ν i x
/-- Definitional unfolding of `semimeasureMixture`. -/
lemma semimeasureMixture_def (ν : ℕ → List Bool → ℝ) (w : ℕ → ℝ) (x : List Bool) :
    semimeasureMixture ν w x = ∑' i : ℕ, w i * ν i x := by rfl
/-- For any family of semimeasures `ν` and mixture weight `w`, `i ↦ w i * ν i x` is summable. -/
theorem summable_semimeasureMixture {ν : ℕ → List Bool → ℝ} {w : ℕ → ℝ}
    (hν : ∀ i : ℕ, IsSemimeasure (ν i)) (hw : IsMixtureWeight w) (x : List Bool) :
    Summable (fun i : ℕ ↦ w i * ν i x) :=
  Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hw.nonneg i) ((hν i).nonneg x))
    (fun i ↦ mul_le_of_le_one_right (hw.nonneg i) ((hν i).le_one x)) hw.summable
/-- Any weighted mixture `semimeasureMixture ν w` of semimeasures with a mixture weight `w` is a
semimeasure. -/
theorem isSemimeasure_semimeasureMixture {ν : ℕ → List Bool → ℝ} {w : ℕ → ℝ}
    (hν : ∀ i : ℕ, IsSemimeasure (ν i)) (hw : IsMixtureWeight w) :
    IsSemimeasure (semimeasureMixture ν w) := by
  refine ⟨fun x ↦ tsum_nonneg fun i ↦ mul_nonneg (hw.nonneg i) ((hν i).nonneg x), ?_, fun x ↦ ?_⟩
  · exact ((summable_semimeasureMixture hν hw []).tsum_le_tsum
      (fun i ↦ mul_le_of_le_one_right (hw.nonneg i) (hν i).nil_le_one) hw.summable).trans
      hw.tsum_le_one
  · have hsf := summable_semimeasureMixture hν hw (x ++ [false])
    have hst := summable_semimeasureMixture hν hw (x ++ [true])
    rw [semimeasureMixture_def, semimeasureMixture_def, ← hsf.tsum_add hst]
    exact (hsf.add hst).tsum_le_tsum
      (fun i ↦ by rw [← mul_add]; exact mul_le_mul_of_nonneg_left ((hν i).step_le x) (hw.nonneg i))
      (summable_semimeasureMixture hν hw x)
/-- Any weighted mixture `semimeasureMixture ν w` of a uniformly left-c.e. enumeration `ν` of
enumerable semimeasures with a mixture weight `w` is an enumerable semimeasure. -/
theorem isEnumerableSemimeasure_semimeasureMixture {ν : ℕ → List Bool → ℝ} {w : ℕ → ℝ}
    (hν : IsSemimeasureEnum ν) (hw : IsMixtureWeight w) :
    IsEnumerableSemimeasure (semimeasureMixture ν w) :=
  ⟨isSemimeasure_semimeasureMixture hν.isSemimeasure hw,
    isLeftCE_tsum_of_nonneg
      (isLeftCE_mul_of_nonneg (hw.isLeftCE.comp Computable.fst) hν.isLeftCE
        (fun p ↦ hw.nonneg p.1) (fun p ↦ (hν.isSemimeasure p.1).nonneg p.2))
      (fun i x ↦ mul_nonneg (hw.nonneg i) ((hν.isSemimeasure i).nonneg x))
      (summable_semimeasureMixture hν.isSemimeasure hw)⟩
end Mixtures

section UniversalMixtures
/-- An enumeration `ν : ℕ → List Bool → ℝ` is a *universal semimeasure enumeration* if it is a
semimeasure enumeration in which every enumerable semimeasure appears. -/
@[expose, nolint defsWithUnderscore]
def IsUniversalSemimeasureEnum (ν : ℕ → List Bool → ℝ) : Prop :=
  IsSemimeasureEnum ν ∧ ∀ μ : List Bool → ℝ, IsEnumerableSemimeasure μ → ∃ i : ℕ, ν i = μ
/-- Definitional unfolding of `IsUniversalSemimeasureEnum`. -/
lemma isUniversalSemimeasureEnum_def (ν : ℕ → List Bool → ℝ) : IsUniversalSemimeasureEnum ν =
    (IsSemimeasureEnum ν ∧ ∀ μ : List Bool → ℝ, IsEnumerableSemimeasure μ → ∃ i : ℕ, ν i = μ) := by
  rfl
/-- Logical characterization of `IsUniversalSemimeasureEnum`. -/
@[simp, grind =] lemma isUniversalSemimeasureEnum_iff {ν : ℕ → List Bool → ℝ} :
    IsUniversalSemimeasureEnum ν ↔
      IsSemimeasureEnum ν ∧ ∀ μ : List Bool → ℝ, IsEnumerableSemimeasure μ → ∃ i : ℕ, ν i = μ :=
  Iff.rfl
/-- `enumSemimeasure` is a universal semimeasure enumeration. -/
theorem isUniversalSemimeasureEnum_enumSemimeasure : IsUniversalSemimeasureEnum enumSemimeasure :=
  ⟨isSemimeasureEnum_enumSemimeasure, fun _ hμ ↦
    let ⟨e, he⟩ := exists_enumSemimeasure_eq hμ; ⟨e, funext he⟩⟩
/-- The class $\mathcal{C}_\nu$ of all mixtures `semimeasureMixture ν w` with `IsMixtureWeight w`.
-/
@[expose, nolint defsWithUnderscore]
def mixtureClassOf (ν : ℕ → List Bool → ℝ) : Set (List Bool → ℝ) :=
  {c | ∃ w : ℕ → ℝ, IsMixtureWeight w ∧ c = semimeasureMixture ν w}
/-- Definitional unfolding of `mixtureClassOf`. -/
lemma mixtureClassOf_def (ν : ℕ → List Bool → ℝ) :
    mixtureClassOf ν = {c | ∃ w : ℕ → ℝ, IsMixtureWeight w ∧ c = semimeasureMixture ν w} := by rfl
/-- Membership characterization for `mixtureClassOf ν`. -/
@[simp, grind =] lemma mem_mixtureClassOf_iff {ν : ℕ → List Bool → ℝ} {c : List Bool → ℝ} :
    c ∈ mixtureClassOf ν ↔ ∃ w : ℕ → ℝ, IsMixtureWeight w ∧ c = semimeasureMixture ν w := Iff.rfl
/-- A semimeasure `ξ : List Bool → ℝ` is a *universal mixture* if it belongs to `mixtureClassOf ν`
for some universal semimeasure enumeration `ν`. -/
@[expose, nolint defsWithUnderscore] def IsUniversalMixture (ξ : List Bool → ℝ) : Prop :=
  ∃ ν : ℕ → List Bool → ℝ, IsUniversalSemimeasureEnum ν ∧ ξ ∈ mixtureClassOf ν
/-- Definitional unfolding of `IsUniversalMixture`. -/
lemma isUniversalMixture_def (ξ : List Bool → ℝ) : IsUniversalMixture ξ =
    (∃ ν : ℕ → List Bool → ℝ, IsUniversalSemimeasureEnum ν ∧ ξ ∈ mixtureClassOf ν) := by rfl
/-- Logical characterization of `IsUniversalMixture`. -/
@[simp, grind =] lemma isUniversalMixture_iff {ξ : List Bool → ℝ} : IsUniversalMixture ξ ↔
    ∃ ν : ℕ → List Bool → ℝ, IsUniversalSemimeasureEnum ν ∧ ξ ∈ mixtureClassOf ν := Iff.rfl
/-- The class $\mathcal{U}_\xi$ of all universal mixtures of enumerable semimeasures. -/
@[expose, nolint defsWithUnderscore]
def universalMixtureClass : Set (List Bool → ℝ) := {ξ | IsUniversalMixture ξ}
/-- Definitional unfolding of `universalMixtureClass`. -/
lemma universalMixtureClass_def : universalMixtureClass = {ξ | IsUniversalMixture ξ} := by rfl
/-- Membership characterization for `universalMixtureClass`. -/
@[simp, grind =] lemma mem_universalMixtureClass_iff {ξ : List Bool → ℝ} :
    ξ ∈ universalMixtureClass ↔ IsUniversalMixture ξ := Iff.rfl
/-- Every universal mixture is an enumerable semimeasure. -/
theorem isEnumerableSemimeasure_of_mem_universalMixtureClass {ξ : List Bool → ℝ}
    (hξ : ξ ∈ universalMixtureClass) : IsEnumerableSemimeasure ξ := by
  rcases hξ with ⟨ν, hν, w, hw, rfl⟩; exact isEnumerableSemimeasure_semimeasureMixture hν.1 hw
/-- Canonical universal mixture `semimeasureMixture enumSemimeasure geomWeight`. -/
@[nolint defsWithUnderscore]
noncomputable def canonicalUniversalMixture : List Bool → ℝ :=
  semimeasureMixture enumSemimeasure geomWeight
/-- Definitional unfolding of `canonicalUniversalMixture`. -/
lemma canonicalUniversalMixture_def :
    canonicalUniversalMixture = semimeasureMixture enumSemimeasure geomWeight := by rfl
/-- `canonicalUniversalMixture` belongs to `universalMixtureClass`. -/
theorem mem_universalMixtureClass_canonicalUniversalMixture :
    canonicalUniversalMixture ∈ universalMixtureClass :=
  ⟨enumSemimeasure, isUniversalSemimeasureEnum_enumSemimeasure,
    geomWeight, isMixtureWeight_geomWeight, rfl⟩
/-- `canonicalUniversalMixture` is an enumerable semimeasure. -/
theorem isEnumerableSemimeasure_canonicalUniversalMixture :
    IsEnumerableSemimeasure canonicalUniversalMixture :=
  isEnumerableSemimeasure_of_mem_universalMixtureClass
    mem_universalMixtureClass_canonicalUniversalMixture
/-- An enumeration `ν` of enumerable semimeasures *contains all universal mixtures* if every
`ξ ∈ universalMixtureClass` appears in `ν`. -/
@[expose, nolint defsWithUnderscore]
def ContainsAllUniversalMixtures (ν : ℕ → List Bool → ℝ) : Prop :=
  IsSemimeasureEnum ν ∧ ∀ ξ ∈ universalMixtureClass, ∃ i : ℕ, ν i = ξ
/-- Definitional unfolding of `ContainsAllUniversalMixtures`. -/
lemma containsAllUniversalMixtures_def (ν : ℕ → List Bool → ℝ) : ContainsAllUniversalMixtures ν =
    (IsSemimeasureEnum ν ∧ ∀ ξ ∈ universalMixtureClass, ∃ i : ℕ, ν i = ξ) := by rfl
/-- Logical characterization of `ContainsAllUniversalMixtures`. -/
@[simp, grind =] lemma containsAllUniversalMixtures_iff {ν : ℕ → List Bool → ℝ} :
    ContainsAllUniversalMixtures ν ↔
      IsSemimeasureEnum ν ∧ ∀ ξ ∈ universalMixtureClass, ∃ i : ℕ, ν i = ξ := Iff.rfl
/-- Every universal semimeasure enumeration contains all universal mixtures. -/
lemma IsUniversalSemimeasureEnum.containsAllUniversalMixtures {ν : ℕ → List Bool → ℝ}
    (hν : IsUniversalSemimeasureEnum ν) : ContainsAllUniversalMixtures ν :=
  ⟨hν.1, fun ξ hξ ↦ hν.2 ξ (isEnumerableSemimeasure_of_mem_universalMixtureClass hξ)⟩

private lemma tsum_ite_const (i₀ : ℕ) (c : ℝ) :
    (∑' i : ℕ, if i = i₀ then c else 0) = c := (hasSum_ite_eq i₀ c).tsum_eq
private def skipIdx (i₀ k : ℕ) : ℕ := if k < i₀ then k else k + 1
private lemma primrec_skipIdx (i₀ : ℕ) : Primrec (skipIdx i₀) :=
  Primrec.ite (Primrec.nat_lt.comp Primrec.id (Primrec.const i₀)) Primrec.id Primrec.succ
private lemma skipIdx_of_lt {i₀ k : ℕ} (h : k < i₀) : skipIdx i₀ k = k :=
  ite_eq_left_iff.mpr fun hnot ↦ (hnot h).elim
private lemma skipIdx_add (i₀ m : ℕ) : skipIdx i₀ (m + i₀) = m + (i₀ + 1) := by
  dsimp only [skipIdx]; rw [ite_eq_right_iff.mpr (by omega), add_assoc]
private lemma summable_comp_skipIdx {g : ℕ → ℝ} (hg : Summable g) (i₀ : ℕ) :
    Summable (fun k : ℕ ↦ g (skipIdx i₀ k)) := by
  rw [← summable_nat_add_iff i₀]
  exact ((summable_nat_add_iff (i₀ + 1)).mpr hg).congr fun m ↦ by rw [skipIdx_add]
private lemma add_tsum_comp_skipIdx {g : ℕ → ℝ} (hg : Summable g) (i₀ : ℕ) :
    g i₀ + (∑' k : ℕ, g (skipIdx i₀ k)) = ∑' i : ℕ, g i := by
  have hsk := summable_comp_skipIdx hg i₀
  rw [← hsk.sum_add_tsum_nat_add i₀, ← hg.sum_add_tsum_nat_add (i₀ + 1), Finset.sum_range_succ]
  have hfin : (∑ k ∈ Finset.range i₀, g (skipIdx i₀ k)) = ∑ k ∈ Finset.range i₀, g k :=
    Finset.sum_congr rfl fun k hk ↦ by rw [skipIdx_of_lt (Finset.mem_range.mp hk)]
  have htail : (∑' m : ℕ, g (skipIdx i₀ (m + i₀))) = ∑' m : ℕ, g (m + (i₀ + 1)) :=
    tsum_congr fun m ↦ by rw [skipIdx_add]
  rw [hfin, htail]; ring

private def altEnum (ν ν_ξ : ℕ → List Bool → ℝ) (i₀ : ℕ) (n : ℕ) (x : List Bool) : ℝ :=
  if n % 2 = 0 then ν (skipIdx i₀ (n / 2)) x else ν_ξ (n / 2) x
private def altWeight (w_c w_ξ : ℕ → ℝ) (i₀ : ℕ) (n : ℕ) : ℝ :=
  if n % 2 = 0 then w_c (skipIdx i₀ (n / 2)) else w_c i₀ * w_ξ (n / 2)
private lemma altEnum_even (ν ν_ξ : ℕ → List Bool → ℝ) (i₀ k : ℕ) (x : List Bool) :
    altEnum ν ν_ξ i₀ (2 * k) x = ν (skipIdx i₀ k) x := by
  dsimp only [altEnum]
  rw [ite_eq_left_iff.mpr fun h ↦ (h (Nat.mul_mod_right 2 k)).elim,
    Nat.mul_div_right k zero_lt_two]
private lemma altEnum_odd (ν ν_ξ : ℕ → List Bool → ℝ) (i₀ k : ℕ) :
    altEnum ν ν_ξ i₀ (2 * k + 1) = ν_ξ k := by
  funext x; dsimp only [altEnum]
  have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [ite_eq_right_iff.mpr fun h ↦ (hmod h).elim, hdiv]
private lemma altWeight_even (w_c w_ξ : ℕ → ℝ) (i₀ k : ℕ) :
    altWeight w_c w_ξ i₀ (2 * k) = w_c (skipIdx i₀ k) := by
  dsimp only [altWeight]
  rw [ite_eq_left_iff.mpr fun h ↦ (h (Nat.mul_mod_right 2 k)).elim,
    Nat.mul_div_right k zero_lt_two]
private lemma altWeight_odd (w_c w_ξ : ℕ → ℝ) (i₀ k : ℕ) :
    altWeight w_c w_ξ i₀ (2 * k + 1) = w_c i₀ * w_ξ k := by
  dsimp only [altWeight]
  have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [ite_eq_right_iff.mpr fun h ↦ (hmod h).elim, hdiv]
private lemma isSemimeasureEnum_altEnum {ν ν_ξ : ℕ → List Bool → ℝ}
    (hν : IsSemimeasureEnum ν) (hν_ξ : IsSemimeasureEnum ν_ξ) (i₀ : ℕ) :
    IsSemimeasureEnum (altEnum ν ν_ξ i₀) := by
  refine ⟨fun n ↦ ?_, ?_⟩
  · change IsEnumerableSemimeasure
      (fun x ↦ if n % 2 = 0 then ν (skipIdx i₀ (n / 2)) x else ν_ξ (n / 2) x)
    by_cases h : n % 2 = 0
    · simpa [h] using hν.isEnumerableSemimeasure (skipIdx i₀ (n / 2))
    · simpa [h] using hν_ξ.isEnumerableSemimeasure (n / 2)
  · have heven : ComputablePred (fun p : ℕ × List Bool ↦ p.1 % 2 = 0) :=
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2))
        (Primrec.const 0)).computablePred
    have hf₁ : Computable (fun p : ℕ × List Bool ↦ (skipIdx i₀ (p.1 / 2), p.2)) :=
      (((primrec_skipIdx i₀).comp (Primrec.nat_div2.comp Primrec.fst)).pair Primrec.snd).to_comp
    have hf₂ : Computable (fun p : ℕ × List Bool ↦ (p.1 / 2, p.2)) :=
      ((Primrec.nat_div2.comp Primrec.fst).pair Primrec.snd).to_comp
    exact isLeftCE_ite heven (hν.isLeftCE.comp hf₁) (hν_ξ.isLeftCE.comp hf₂)
private lemma isMixtureWeight_altWeight {w_c w_ξ : ℕ → ℝ}
    (hw_c : IsMixtureWeight w_c) (hw_ξ : IsMixtureWeight w_ξ) (i₀ : ℕ) :
    IsMixtureWeight (altWeight w_c w_ξ i₀) := by
  have heven_sum : Summable (fun k : ℕ ↦ altWeight w_c w_ξ i₀ (2 * k)) :=
    (summable_comp_skipIdx hw_c.summable i₀).congr fun k ↦ (altWeight_even w_c w_ξ i₀ k).symm
  have hodd_sum : Summable (fun k : ℕ ↦ altWeight w_c w_ξ i₀ (2 * k + 1)) :=
    (hw_ξ.summable.mul_left (w_c i₀)).congr fun k ↦ (altWeight_odd w_c w_ξ i₀ k).symm
  refine ⟨?_, fun n ↦ ?_, Summable.even_add_odd heven_sum hodd_sum, ?_⟩
  · have heven : ComputablePred (fun n : ℕ ↦ n % 2 = 0) :=
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
        (Primrec.const 0)).computablePred
    have hf₁ : Computable (fun n : ℕ ↦ skipIdx i₀ (n / 2)) :=
      ((primrec_skipIdx i₀).comp Primrec.nat_div2).to_comp
    have hf₂ : Computable (fun n : ℕ ↦ n / 2) := Primrec.nat_div2.to_comp
    have hright : Computability.IsLeftCE (fun n : ℕ ↦ w_c i₀ * w_ξ (n / 2)) :=
      isLeftCE_mul_of_nonneg (hw_c.isLeftCE.apply i₀).isLeftCE_const
        (hw_ξ.isLeftCE.comp hf₂) (fun _ ↦ hw_c.nonneg i₀) (fun n ↦ hw_ξ.nonneg (n / 2))
    exact isLeftCE_ite heven (hw_c.isLeftCE.comp hf₁) hright
  · dsimp only [altWeight]; split_ifs
    · exact hw_c.pos _
    · exact mul_pos (hw_c.pos i₀) (hw_ξ.pos _)
  · rw [← tsum_even_add_odd heven_sum hodd_sum]
    have heq_e : (∑' k : ℕ, altWeight w_c w_ξ i₀ (2 * k)) = ∑' k : ℕ, w_c (skipIdx i₀ k) :=
      tsum_congr fun k ↦ altWeight_even w_c w_ξ i₀ k
    have heq_o : (∑' k : ℕ, altWeight w_c w_ξ i₀ (2 * k + 1)) = w_c i₀ * ∑' k : ℕ, w_ξ k := by
      rw [← tsum_mul_left]; exact tsum_congr fun k ↦ altWeight_odd w_c w_ξ i₀ k
    rw [heq_e, heq_o]
    calc (∑' k : ℕ, w_c (skipIdx i₀ k)) + w_c i₀ * (∑' k : ℕ, w_ξ k)
        ≤ (∑' k : ℕ, w_c (skipIdx i₀ k)) + w_c i₀ * 1 :=
          add_le_add_right (mul_le_mul_of_nonneg_left hw_ξ.tsum_le_one (hw_c.nonneg i₀)) _
      _ = w_c i₀ + ∑' k : ℕ, w_c (skipIdx i₀ k) := by ring
      _ = ∑' i : ℕ, w_c i := add_tsum_comp_skipIdx hw_c.summable i₀
      _ ≤ 1 := hw_c.tsum_le_one
private lemma semimeasureMixture_altEnum_eq {ν ν_ξ : ℕ → List Bool → ℝ} {w_c w_ξ : ℕ → ℝ}
    (hν : IsSemimeasureEnum ν) (hν_ξ : IsSemimeasureEnum ν_ξ)
    (hw_c : IsMixtureWeight w_c) (hw_ξ : IsMixtureWeight w_ξ) (i₀ : ℕ)
    {x : List Bool} (hx : ν i₀ x = semimeasureMixture ν_ξ w_ξ x) :
    semimeasureMixture (altEnum ν ν_ξ i₀) (altWeight w_c w_ξ i₀) x =
      semimeasureMixture ν w_c x := by
  have hsum_c := summable_semimeasureMixture hν.isSemimeasure hw_c x
  have hsum_ξ := summable_semimeasureMixture hν_ξ.isSemimeasure hw_ξ x
  let f (n : ℕ) : ℝ := altWeight w_c w_ξ i₀ n * altEnum ν ν_ξ i₀ n x
  have hf_even : ∀ k : ℕ, f (2 * k) = w_c (skipIdx i₀ k) * ν (skipIdx i₀ k) x := fun k ↦ by
    dsimp only [f]; rw [altWeight_even, altEnum_even]
  have hf_odd : ∀ k : ℕ, f (2 * k + 1) = w_c i₀ * (w_ξ k * ν_ξ k x) := fun k ↦ by
    dsimp only [f]; rw [altWeight_odd, congr_fun (altEnum_odd ν ν_ξ i₀ k) x, mul_assoc]
  have heven : Summable (fun k : ℕ ↦ f (2 * k)) :=
    (summable_comp_skipIdx hsum_c i₀).congr fun k ↦ (hf_even k).symm
  have hodd : Summable (fun k : ℕ ↦ f (2 * k + 1)) :=
    (hsum_ξ.mul_left (w_c i₀)).congr fun k ↦ (hf_odd k).symm
  have hsplit : (∑' k : ℕ, f (2 * k)) + (∑' k : ℕ, f (2 * k + 1)) = ∑' n : ℕ, f n :=
    tsum_even_add_odd heven hodd
  change (∑' n : ℕ, f n) = ∑' i : ℕ, w_c i * ν i x
  rw [← hsplit]
  have heq_e : (∑' k : ℕ, f (2 * k)) = ∑' k : ℕ, w_c (skipIdx i₀ k) * ν (skipIdx i₀ k) x :=
    tsum_congr hf_even
  have heq_o : (∑' k : ℕ, f (2 * k + 1)) = w_c i₀ * ν i₀ x := by
    rw [hx, semimeasureMixture_def, ← tsum_mul_left]; exact tsum_congr hf_odd
  rw [heq_e, heq_o, add_comm]
  exact add_tsum_comp_skipIdx hsum_c i₀

private noncomputable def splitWeight₁ (w_ξ : ℕ → ℝ) (i_c : ℕ) (δ : ℚ) (i : ℕ) : ℝ :=
  ((1 - δ : ℚ) : ℝ)⁻¹ * (if i = i_c then w_ξ i - (δ : ℝ) else w_ξ i)
private noncomputable def splitWeight₂ (w_c : ℕ → ℝ) (i_ξ' : ℕ) (δ : ℚ) (i : ℕ) : ℝ :=
  (if i = i_ξ' then ((1 - δ : ℚ) : ℝ) else 0) + (δ : ℝ) * w_c i
private lemma isMixtureWeight_splitWeight₁ {w_ξ : ℕ → ℝ} (hw_ξ : IsMixtureWeight w_ξ)
    (i_c : ℕ) {δ : ℚ} (hδ_lt : (δ : ℝ) < w_ξ i_c) :
    IsMixtureWeight (splitWeight₁ w_ξ i_c δ) := by
  have hδ_lt_one : δ < 1 := by exact_mod_cast hδ_lt.trans_le (hw_ξ.le_one i_c)
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ_lt_one
  have h1δR_pos : (0 : ℝ) < ((1 - δ : ℚ) : ℝ) := Rat.cast_pos.mpr h1δ_pos
  have hsub_sum : Summable (fun i : ℕ ↦ if i = i_c then w_ξ i - (δ : ℝ) else w_ξ i) := by
    refine (hw_ξ.summable.sub (hasSum_ite_eq i_c (δ : ℝ)).summable).congr fun i ↦ ?_
    by_cases h : i = i_c <;> simp [h]
  refine ⟨?_, fun i ↦ ?_, hsub_sum.mul_left ((1 - δ : ℚ) : ℝ)⁻¹, ?_⟩
  · have heq : ComputablePred (fun i : ℕ ↦ i = i_c) :=
      (Primrec.eq.comp Primrec.id (Primrec.const i_c)).computablePred
    have hsub : Computability.IsLeftCE (fun i : ℕ ↦ w_ξ i - (δ : ℝ)) := by
      refine (hw_ξ.isLeftCE.add
        (Computability.isLeftCEReal_ratCast (-δ)).isLeftCE_const).of_eq fun ⟨i, q⟩ ↦ ?_
      dsimp only; rw [Rat.cast_neg, sub_eq_add_neg]
    have hite := isLeftCE_ite heq hsub hw_ξ.isLeftCE
    exact (hite.rat_mul_of_pos (inv_pos.mpr h1δ_pos)).of_eq fun ⟨i, q⟩ ↦ by
      dsimp only [splitWeight₁]; rw [Rat.cast_inv]
  · dsimp only [splitWeight₁]; refine mul_pos (inv_pos.mpr h1δR_pos) ?_
    split_ifs with h
    · subst h; exact sub_pos.mpr hδ_lt
    · exact hw_ξ.pos i
  · dsimp only [splitWeight₁]
    rw [tsum_mul_left, inv_mul_le_iff₀ h1δR_pos, mul_one]
    have hEq : (fun i : ℕ ↦ if i = i_c then w_ξ i - (δ : ℝ) else w_ξ i) =
        fun i : ℕ ↦ w_ξ i - if i = i_c then (δ : ℝ) else 0 := by
      funext i; by_cases h : i = i_c <;> simp [h]
    rw [hEq, hw_ξ.summable.tsum_sub (hasSum_ite_eq i_c (δ : ℝ)).summable,
      tsum_ite_const, Rat.cast_sub, Rat.cast_one]
    exact sub_le_sub_right hw_ξ.tsum_le_one (δ : ℝ)
private lemma isMixtureWeight_splitWeight₂ {w_c : ℕ → ℝ} (hw_c : IsMixtureWeight w_c)
    (i_ξ' : ℕ) {δ : ℚ} (hδ_pos : 0 < δ) (hδ_lt_one : δ < 1) :
    IsMixtureWeight (splitWeight₂ w_c i_ξ' δ) := by
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ_lt_one
  have hite_sum : Summable (fun i : ℕ ↦ if i = i_ξ' then ((1 - δ : ℚ) : ℝ) else 0) :=
    (hasSum_ite_eq i_ξ' ((1 - δ : ℚ) : ℝ)).summable
  have hmul_sum : Summable (fun i : ℕ ↦ (δ : ℝ) * w_c i) := hw_c.summable.mul_left (δ : ℝ)
  refine ⟨?_, fun i ↦ ?_, hite_sum.add hmul_sum, ?_⟩
  · have heq : ComputablePred (fun i : ℕ ↦ i = i_ξ') :=
      (Primrec.eq.comp Primrec.id (Primrec.const i_ξ')).computablePred
    have hmul : Computability.IsLeftCE (fun i : ℕ ↦ (δ : ℝ) * w_c i) :=
      hw_c.isLeftCE.rat_mul_of_pos hδ_pos
    have hadd : Computability.IsLeftCE (fun i : ℕ ↦ ((1 - δ : ℚ) : ℝ) + (δ : ℝ) * w_c i) :=
      (Computability.isLeftCEReal_ratCast (1 - δ)).isLeftCE_const.add hmul
    refine (isLeftCE_ite heq hadd hmul).of_eq fun ⟨i, q⟩ ↦ ?_
    dsimp only [splitWeight₂]; by_cases h : i = i_ξ' <;> simp [h]
  · dsimp only [splitWeight₂]
    have hmul_pos : 0 < (δ : ℝ) * w_c i := mul_pos (Rat.cast_pos.mpr hδ_pos) (hw_c.pos i)
    split_ifs
    · exact add_pos (Rat.cast_pos.mpr h1δ_pos) hmul_pos
    · simpa using hmul_pos
  · dsimp only [splitWeight₂]
    rw [hite_sum.tsum_add hmul_sum, tsum_ite_const, tsum_mul_left, Rat.cast_sub, Rat.cast_one]
    have hle : (δ : ℝ) * (∑' i : ℕ, w_c i) ≤ (δ : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hw_c.tsum_le_one (Rat.cast_nonneg.mpr hδ_pos.le)
    linarith
private lemma semimeasureMixture_splitWeight₂_eq {ν : ℕ → List Bool → ℝ} {w_c : ℕ → ℝ}
    (hν : ∀ i : ℕ, IsSemimeasure (ν i)) (hw_c : IsMixtureWeight w_c)
    (i_ξ' : ℕ) (δ : ℚ) (x : List Bool) :
    semimeasureMixture ν (splitWeight₂ w_c i_ξ' δ) x =
      ((1 - δ : ℚ) : ℝ) * ν i_ξ' x + (δ : ℝ) * semimeasureMixture ν w_c x := by
  have hsum_c := summable_semimeasureMixture hν hw_c x
  have hite₁ : Summable (fun i : ℕ ↦
      if i = i_ξ' then ((1 - δ : ℚ) : ℝ) * ν i_ξ' x else 0) :=
    (hasSum_ite_eq i_ξ' (((1 - δ : ℚ) : ℝ) * ν i_ξ' x)).summable
  have hmul₁ : Summable (fun i : ℕ ↦ (δ : ℝ) * (w_c i * ν i x)) := hsum_c.mul_left (δ : ℝ)
  rw [semimeasureMixture_def, semimeasureMixture_def, ← tsum_mul_left,
    ← tsum_ite_const i_ξ' (((1 - δ : ℚ) : ℝ) * ν i_ξ' x), ← hite₁.tsum_add hmul₁]
  refine tsum_congr fun i ↦ ?_
  dsimp only [splitWeight₂]; by_cases h : i = i_ξ' <;> simp [h] <;> ring
private lemma semimeasureMixture_splitWeight_eq {ν ν_ξ : ℕ → List Bool → ℝ}
    {w_c w_ξ : ℕ → ℝ} (hν : IsSemimeasureEnum ν) (hν_ξ : IsSemimeasureEnum ν_ξ)
    (hw_c : IsMixtureWeight w_c) (hw_ξ : IsMixtureWeight w_ξ)
    (i_c i_ξ' : ℕ) {δ : ℚ} (hδ_lt : (δ : ℝ) < w_ξ i_c)
    {x : List Bool} (hcx : ν_ξ i_c x = semimeasureMixture ν w_c x)
    (hξ'x : ν i_ξ' x = semimeasureMixture ν_ξ (splitWeight₁ w_ξ i_c δ) x) :
    semimeasureMixture ν (splitWeight₂ w_c i_ξ' δ) x = semimeasureMixture ν_ξ w_ξ x := by
  have hδ_lt_one : δ < 1 := by exact_mod_cast hδ_lt.trans_le (hw_ξ.le_one i_c)
  have h1δ_ne : ((1 - δ : ℚ) : ℝ) ≠ 0 := (Rat.cast_pos.mpr (sub_pos.mpr hδ_lt_one)).ne'
  have hw_ξ' := isMixtureWeight_splitWeight₁ hw_ξ i_c hδ_lt
  have hsum_ξ' := summable_semimeasureMixture hν_ξ.isSemimeasure hw_ξ' x
  have hite₂ : Summable (fun i : ℕ ↦ if i = i_c then (δ : ℝ) * ν_ξ i_c x else 0) :=
    (hasSum_ite_eq i_c ((δ : ℝ) * ν_ξ i_c x)).summable
  rw [semimeasureMixture_splitWeight₂_eq hν.isSemimeasure hw_c i_ξ' δ x,
    hξ'x, ← hcx, semimeasureMixture_def, semimeasureMixture_def, ← tsum_mul_left,
    ← tsum_ite_const i_c ((δ : ℝ) * ν_ξ i_c x), ← (hsum_ξ'.mul_left _).tsum_add hite₂]
  refine tsum_congr fun i ↦ ?_
  dsimp only [splitWeight₁]
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h1δ_ne, one_mul]
  by_cases h : i = i_c
  · subst h; simp; ring
  · simp [h]

/-- **Equivalence of universal-mixture-containing semimeasure mixture classes**: for any
enumeration `ν` of enumerable semimeasures in which every universal mixture appears, the mixture
class `mixtureClassOf ν` equals `universalMixtureClass` ($\mathcal{C}_\nu = \mathcal{U}_\xi$). -/
theorem mixtureClassOf_eq_universalMixtureClass {ν : ℕ → List Bool → ℝ}
    (hν : ContainsAllUniversalMixtures ν) : mixtureClassOf ν = universalMixtureClass := by
  refine Set.Subset.antisymm (fun c hc ↦ ?_) (fun ξ hξ ↦ ?_)
  · rcases hc with ⟨w_c, hw_c, rfl⟩
    obtain ⟨i₀, hi₀⟩ := hν.2 canonicalUniversalMixture
      mem_universalMixtureClass_canonicalUniversalMixture
    refine ⟨altEnum ν enumSemimeasure i₀,
      ⟨isSemimeasureEnum_altEnum hν.1 isSemimeasureEnum_enumSemimeasure i₀, fun μ hμ ↦ ?_⟩,
      altWeight w_c geomWeight i₀, isMixtureWeight_altWeight hw_c isMixtureWeight_geomWeight i₀,
      funext fun x ↦ (semimeasureMixture_altEnum_eq hν.1 isSemimeasureEnum_enumSemimeasure
        hw_c isMixtureWeight_geomWeight i₀ (congr_fun hi₀ x)).symm⟩
    obtain ⟨k, hk⟩ := isUniversalSemimeasureEnum_enumSemimeasure.2 μ hμ
    exact ⟨2 * k + 1, (altEnum_odd ν enumSemimeasure i₀ k).trans hk⟩
  · rcases hξ with ⟨ν_ξ, hν_ξ, w_ξ, hw_ξ, rfl⟩
    obtain ⟨i_c, hi_c⟩ := hν_ξ.2 (semimeasureMixture ν geomWeight)
      (isEnumerableSemimeasure_semimeasureMixture hν.1 isMixtureWeight_geomWeight)
    obtain ⟨δ, hδ₁, hδ₂⟩ := exists_rat_btwn (hw_ξ.pos i_c)
    have hδ_pos : 0 < δ := Rat.cast_pos.mp hδ₁
    have hw_ξ' := isMixtureWeight_splitWeight₁ hw_ξ i_c hδ₂
    obtain ⟨i_ξ', hi_ξ'⟩ := hν.2 (semimeasureMixture ν_ξ (splitWeight₁ w_ξ i_c δ))
      ⟨ν_ξ, hν_ξ, _, hw_ξ', rfl⟩
    have hδ_lt_one : δ < 1 := by exact_mod_cast hδ₂.trans_le (hw_ξ.le_one i_c)
    refine ⟨splitWeight₂ geomWeight i_ξ' δ,
      isMixtureWeight_splitWeight₂ isMixtureWeight_geomWeight i_ξ' hδ_pos hδ_lt_one,
      funext fun x ↦ (semimeasureMixture_splitWeight_eq hν.1 hν_ξ.1
        isMixtureWeight_geomWeight hw_ξ i_c i_ξ' hδ₂
        (congr_fun hi_c x) (congr_fun hi_ξ' x)).symm⟩
/-- **Union invariance over families of universal-mixture-containing enumerations**: for any
nonempty set `N` of semimeasure enumerations each containing all universal mixtures,
`⋃ ν ∈ N, mixtureClassOf ν = universalMixtureClass`. -/
theorem biUnion_mixtureClassOf_eq_universalMixtureClass {N : Set (ℕ → List Bool → ℝ)}
    (hN : N.Nonempty) (h : ∀ ν ∈ N, ContainsAllUniversalMixtures ν) :
    (⋃ ν ∈ N, mixtureClassOf ν) = universalMixtureClass := by
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun ν hν ↦ ?_) (fun ξ hξ ↦ ?_)
  · rw [mixtureClassOf_eq_universalMixtureClass (h ν hν)]
  · obtain ⟨ν₀, hν₀⟩ := hN; refine Set.mem_iUnion₂.mpr ⟨ν₀, hν₀, ?_⟩
    rw [mixtureClassOf_eq_universalMixtureClass (h ν₀ hν₀)]; exact hξ
/-- An enumeration `ξ : ℕ → List Bool → ℝ` is a *universal mixture enumeration* if it is a
semimeasure enumeration whose members are universal mixtures and in which every universal mixture
appears. -/
@[expose, nolint defsWithUnderscore] def IsUniversalMixtureEnum (ξ : ℕ → List Bool → ℝ) : Prop :=
  IsSemimeasureEnum ξ ∧ (∀ i : ℕ, ξ i ∈ universalMixtureClass) ∧
    ∀ μ ∈ universalMixtureClass, ∃ i : ℕ, ξ i = μ
/-- Definitional unfolding of `IsUniversalMixtureEnum`. -/
lemma isUniversalMixtureEnum_def (ξ : ℕ → List Bool → ℝ) :
    IsUniversalMixtureEnum ξ = (IsSemimeasureEnum ξ ∧ (∀ i : ℕ, ξ i ∈ universalMixtureClass) ∧
      ∀ μ ∈ universalMixtureClass, ∃ i : ℕ, ξ i = μ) := by rfl
/-- Logical characterization of `IsUniversalMixtureEnum`. -/
@[simp, grind =] lemma isUniversalMixtureEnum_iff {ξ : ℕ → List Bool → ℝ} :
    IsUniversalMixtureEnum ξ ↔ IsSemimeasureEnum ξ ∧ (∀ i : ℕ, ξ i ∈ universalMixtureClass) ∧
      ∀ μ ∈ universalMixtureClass, ∃ i : ℕ, ξ i = μ := Iff.rfl
/-- Every universal mixture enumeration contains all universal mixtures. -/
lemma IsUniversalMixtureEnum.containsAllUniversalMixtures {ξ : ℕ → List Bool → ℝ}
    (hξ : IsUniversalMixtureEnum ξ) : ContainsAllUniversalMixtures ξ := ⟨hξ.1, hξ.2.2⟩
/-- The class $\mathcal{U}_\Xi$ of all universal mixtures of universal mixtures. -/
@[expose, nolint defsWithUnderscore] def umOfUmClass : Set (List Bool → ℝ) :=
  {Ξ | ∃ ξ : ℕ → List Bool → ℝ, IsUniversalMixtureEnum ξ ∧ Ξ ∈ mixtureClassOf ξ}
/-- Definitional unfolding of `umOfUmClass`. -/
lemma umOfUmClass_def :
    umOfUmClass = {Ξ | ∃ ξ : ℕ → List Bool → ℝ, IsUniversalMixtureEnum ξ ∧ Ξ ∈ mixtureClassOf ξ} :=
  by rfl
/-- Membership characterization for `umOfUmClass`. -/
@[simp, grind =] lemma mem_umOfUmClass_iff {Ξ : List Bool → ℝ} : Ξ ∈ umOfUmClass ↔
    ∃ ξ : ℕ → List Bool → ℝ, IsUniversalMixtureEnum ξ ∧ Ξ ∈ mixtureClassOf ξ := Iff.rfl
/-- Canonical enumeration of all universal mixtures `canonicalUMEnum`. -/
@[nolint defsWithUnderscore]
noncomputable def canonicalUMEnum (n : ℕ) (x : List Bool) : ℝ :=
  ((1 - (2 : ℚ)⁻¹ ^ (n.unpair.2 + 1) : ℚ) : ℝ) * enumSemimeasure n.unpair.1 x +
    (((2 : ℚ)⁻¹ ^ (n.unpair.2 + 1) : ℚ) : ℝ) * canonicalUniversalMixture x
/-- Definitional unfolding of `canonicalUMEnum`. -/
lemma canonicalUMEnum_def (n : ℕ) (x : List Bool) : canonicalUMEnum n x =
    ((1 - (2 : ℚ)⁻¹ ^ (n.unpair.2 + 1) : ℚ) : ℝ) * enumSemimeasure n.unpair.1 x +
      (((2 : ℚ)⁻¹ ^ (n.unpair.2 + 1) : ℚ) : ℝ) * canonicalUniversalMixture x := by rfl
private lemma half_pow_succ_pos_rat (k : ℕ) : (0 : ℚ) < (2 : ℚ)⁻¹ ^ (k + 1) :=
  pow_pos (by norm_num) (k + 1)
private lemma half_pow_succ_lt_one_rat (k : ℕ) : (2 : ℚ)⁻¹ ^ (k + 1) < 1 := by
  rw [pow_succ']; have hle : (2 : ℚ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  linarith
private lemma canonicalUMEnum_eq_semimeasureMixture (n : ℕ) :
    canonicalUMEnum n = semimeasureMixture enumSemimeasure
      (splitWeight₂ geomWeight n.unpair.1 ((2 : ℚ)⁻¹ ^ (n.unpair.2 + 1))) := by
  funext x
  rw [semimeasureMixture_splitWeight₂_eq isSemimeasureEnum_enumSemimeasure.isSemimeasure
    isMixtureWeight_geomWeight n.unpair.1 ((2 : ℚ)⁻¹ ^ (n.unpair.2 + 1)) x,
    ← canonicalUniversalMixture_def, canonicalUMEnum_def]
/-- `canonicalUMEnum` is a universal mixture enumeration (`IsUniversalMixtureEnum`). -/
theorem isUniversalMixtureEnum_canonicalUMEnum : IsUniversalMixtureEnum canonicalUMEnum := by
  have hmem : ∀ n : ℕ, canonicalUMEnum n ∈ universalMixtureClass := fun n ↦ by
    rw [canonicalUMEnum_eq_semimeasureMixture n]
    exact ⟨enumSemimeasure, isUniversalSemimeasureEnum_enumSemimeasure, _,
      isMixtureWeight_splitWeight₂ isMixtureWeight_geomWeight n.unpair.1
        (half_pow_succ_pos_rat n.unpair.2) (half_pow_succ_lt_one_rat n.unpair.2), rfl⟩
  refine ⟨⟨fun n ↦ isEnumerableSemimeasure_of_mem_universalMixtureClass (hmem n), ?_⟩,
    hmem, fun μ hμ ↦ ?_⟩
  · have hδ : Computable (fun p : ℕ × List Bool ↦ (2 : ℚ)⁻¹ ^ (p.1.unpair.2 + 1)) :=
      Computability.computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹)
        (Primrec.succ.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))).to_comp
    have h1δ : Computable (fun p : ℕ × List Bool ↦ 1 - (2 : ℚ)⁻¹ ^ (p.1.unpair.2 + 1)) :=
      Computability.computable_rat_sub.comp (Computable.const (1 : ℚ)) hδ
    have hf₁ : Computable (fun p : ℕ × List Bool ↦ (p.1.unpair.1, p.2)) :=
      ((Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)).pair Primrec.snd).to_comp
    have hf₂ : Computable (fun p : ℕ × List Bool ↦ p.2) := Computable.snd
    exact (isLeftCE_rat_mul_of_pos h1δ
      (fun p ↦ sub_pos.mpr (half_pow_succ_lt_one_rat p.1.unpair.2))
      (isLeftCE_enumSemimeasure.comp hf₁)).add
      (isLeftCE_rat_mul_of_pos hδ (fun p ↦ half_pow_succ_pos_rat p.1.unpair.2)
        (isEnumerableSemimeasure_canonicalUniversalMixture.isLeftCE.comp hf₂))
  · rcases hμ with ⟨ν_ξ, hν_ξ, w_ξ, hw_ξ, rfl⟩
    obtain ⟨i_c, hi_c⟩ := hν_ξ.2 canonicalUniversalMixture
      isEnumerableSemimeasure_canonicalUniversalMixture
    have htend : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)).comp
        (Filter.tendsto_add_atTop_nat 1)
    obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds (hw_ξ.pos i_c))).exists
    let δ : ℚ := (2 : ℚ)⁻¹ ^ (k + 1)
    have hδ_lt : (δ : ℝ) < w_ξ i_c := by
      dsimp only [δ]; rw [Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat]; exact hk
    have hw_ξ' := isMixtureWeight_splitWeight₁ hw_ξ i_c hδ_lt
    obtain ⟨e, he⟩ := isUniversalSemimeasureEnum_enumSemimeasure.2
      (semimeasureMixture ν_ξ (splitWeight₁ w_ξ i_c δ))
      (isEnumerableSemimeasure_semimeasureMixture hν_ξ.1 hw_ξ')
    refine ⟨Nat.pair e k, funext fun x ↦ ?_⟩
    rw [canonicalUMEnum_eq_semimeasureMixture (Nat.pair e k), Nat.unpair_pair]
    exact semimeasureMixture_splitWeight_eq isSemimeasureEnum_enumSemimeasure hν_ξ.1
      isMixtureWeight_geomWeight hw_ξ i_c e hδ_lt (congr_fun hi_c x) (congr_fun he x)
/-- **Equivalence of universal mixtures of universal mixtures and universal mixtures**
($\mathcal{U}_\Xi = \mathcal{U}_\xi$). -/
theorem umOfUmClass_eq_universalMixtureClass : umOfUmClass = universalMixtureClass := by
  refine Set.Subset.antisymm (fun Ξ ⟨ξ, hξ, hmem⟩ ↦ ?_) (fun μ hμ ↦ ?_)
  · rwa [mixtureClassOf_eq_universalMixtureClass hξ.containsAllUniversalMixtures] at hmem
  · refine ⟨canonicalUMEnum, isUniversalMixtureEnum_canonicalUMEnum, ?_⟩
    rwa [mixtureClassOf_eq_universalMixtureClass
      isUniversalMixtureEnum_canonicalUMEnum.containsAllUniversalMixtures]
end UniversalMixtures

section NonemptyStringUniversalMixtures
/-- An enumeration `ν : ℕ → List Bool → ℝ` is a *universal semimeasure enumeration up to
nonempty-string equivalence* if it is a semimeasure enumeration and every enumerable semimeasure
agrees with some `ν i` on all nonempty strings. -/
@[expose, nolint defsWithUnderscore]
def IsUniversalSemimeasureEnumNonempty (ν : ℕ → List Bool → ℝ) : Prop :=
  IsSemimeasureEnum ν ∧ ∀ μ, IsEnumerableSemimeasure μ → ∃ i : ℕ, EqOnNonempty (ν i) μ
/-- Definitional unfolding of `IsUniversalSemimeasureEnumNonempty`. -/
lemma isUniversalSemimeasureEnumNonempty_def (ν : ℕ → List Bool → ℝ) :
    IsUniversalSemimeasureEnumNonempty ν = (IsSemimeasureEnum ν ∧
      ∀ μ : List Bool → ℝ, IsEnumerableSemimeasure μ → ∃ i : ℕ, EqOnNonempty (ν i) μ) := by rfl
/-- Logical characterization of `IsUniversalSemimeasureEnumNonempty`. -/
@[simp, grind =] lemma isUniversalSemimeasureEnumNonempty_iff {ν : ℕ → List Bool → ℝ} :
    IsUniversalSemimeasureEnumNonempty ν ↔ IsSemimeasureEnum ν ∧
      ∀ μ : List Bool → ℝ, IsEnumerableSemimeasure μ → ∃ i : ℕ, EqOnNonempty (ν i) μ := Iff.rfl
/-- Every exact universal semimeasure enumeration is universal up to nonempty-string equivalence. -/
lemma IsUniversalSemimeasureEnum.toNonempty {ν : ℕ → List Bool → ℝ}
    (hν : IsUniversalSemimeasureEnum ν) : IsUniversalSemimeasureEnumNonempty ν :=
  ⟨hν.1, fun μ hμ ↦ let ⟨i, hi⟩ := hν.2 μ hμ; ⟨i, fun x _ ↦ congr_fun hi x⟩⟩
/-- The class of enumerable semimeasures agreeing on all nonempty strings with a mixture
`semimeasureMixture ν w` for some mixture weight `w`. -/
@[expose, nolint defsWithUnderscore]
def mixtureClassOfNonempty (ν : ℕ → List Bool → ℝ) : Set (List Bool → ℝ) :=
  {c | IsEnumerableSemimeasure c ∧
    ∃ w : ℕ → ℝ, IsMixtureWeight w ∧ EqOnNonempty c (semimeasureMixture ν w)}
/-- Definitional unfolding of `mixtureClassOfNonempty`. -/
lemma mixtureClassOfNonempty_def (ν : ℕ → List Bool → ℝ) :
    mixtureClassOfNonempty ν = {c | IsEnumerableSemimeasure c ∧
      ∃ w : ℕ → ℝ, IsMixtureWeight w ∧ EqOnNonempty c (semimeasureMixture ν w)} := by rfl
/-- Membership characterization for `mixtureClassOfNonempty ν`. -/
@[simp, grind =] lemma mem_mixtureClassOfNonempty_iff {ν : ℕ → List Bool → ℝ}
    {c : List Bool → ℝ} : c ∈ mixtureClassOfNonempty ν ↔ IsEnumerableSemimeasure c ∧
      ∃ w : ℕ → ℝ, IsMixtureWeight w ∧ EqOnNonempty c (semimeasureMixture ν w) := Iff.rfl
/-- A semimeasure `ξ : List Bool → ℝ` is a *universal mixture up to nonempty-string equivalence* if
it belongs to `mixtureClassOfNonempty ν` for some `IsUniversalSemimeasureEnumNonempty ν`. -/
@[expose, nolint defsWithUnderscore] def IsUniversalMixtureNonempty (ξ : List Bool → ℝ) : Prop :=
  ∃ ν : ℕ → List Bool → ℝ, IsUniversalSemimeasureEnumNonempty ν ∧ ξ ∈ mixtureClassOfNonempty ν
/-- Definitional unfolding of `IsUniversalMixtureNonempty`. -/
lemma isUniversalMixtureNonempty_def (ξ : List Bool → ℝ) : IsUniversalMixtureNonempty ξ =
    (∃ ν, IsUniversalSemimeasureEnumNonempty ν ∧ ξ ∈ mixtureClassOfNonempty ν) := by rfl
/-- Logical characterization of `IsUniversalMixtureNonempty`. -/
@[simp, grind =] lemma isUniversalMixtureNonempty_iff {ξ : List Bool → ℝ} :
    IsUniversalMixtureNonempty ξ ↔ ∃ ν : ℕ → List Bool → ℝ,
      IsUniversalSemimeasureEnumNonempty ν ∧ ξ ∈ mixtureClassOfNonempty ν := Iff.rfl
/-- The class of all universal mixtures up to nonempty-string equivalence. -/
@[expose, nolint defsWithUnderscore]
def universalMixtureClassNonempty : Set (List Bool → ℝ) := {ξ | IsUniversalMixtureNonempty ξ}
/-- Definitional unfolding of `universalMixtureClassNonempty`. -/
lemma universalMixtureClassNonempty_def :
    universalMixtureClassNonempty = {ξ | IsUniversalMixtureNonempty ξ} := by rfl
/-- Membership characterization for `universalMixtureClassNonempty`. -/
@[simp, grind =] lemma mem_universalMixtureClassNonempty_iff {ξ : List Bool → ℝ} :
    ξ ∈ universalMixtureClassNonempty ↔ IsUniversalMixtureNonempty ξ := Iff.rfl
/-- Every exact universal mixture belongs to `universalMixtureClassNonempty`. -/
theorem subset_universalMixtureClassNonempty :
    universalMixtureClass ⊆ universalMixtureClassNonempty := by
  rintro ξ ⟨ν, hν, w, hw, rfl⟩
  exact ⟨ν, hν.toNonempty, isEnumerableSemimeasure_semimeasureMixture hν.1 hw,
    w, hw, EqOnNonempty.refl _⟩
/-- Every member of `universalMixtureClassNonempty` is an enumerable semimeasure. -/
theorem isEnumerableSemimeasure_of_mem_universalMixtureClassNonempty {ξ : List Bool → ℝ}
    (hξ : ξ ∈ universalMixtureClassNonempty) : IsEnumerableSemimeasure ξ := by
  rcases hξ with ⟨_, -, hξ, -⟩; exact hξ
/-- An enumeration `ν` of enumerable semimeasures *contains all universal mixtures up to
nonempty-string equivalence* if every `ξ ∈ universalMixtureClassNonempty` agrees on all nonempty
strings with some `ν i`. -/
@[expose, nolint defsWithUnderscore]
def ContainsAllUniversalMixturesNonempty (ν : ℕ → List Bool → ℝ) : Prop :=
  IsSemimeasureEnum ν ∧ ∀ ξ ∈ universalMixtureClassNonempty, ∃ i : ℕ, EqOnNonempty (ν i) ξ
/-- Definitional unfolding of `ContainsAllUniversalMixturesNonempty`. -/
lemma containsAllUniversalMixturesNonempty_def (ν : ℕ → List Bool → ℝ) :
    ContainsAllUniversalMixturesNonempty ν =
      (IsSemimeasureEnum ν ∧ ∀ ξ ∈ universalMixtureClassNonempty, ∃ i : ℕ, EqOnNonempty (ν i) ξ) :=
  by rfl
/-- Logical characterization of `ContainsAllUniversalMixturesNonempty`. -/
@[simp, grind =] lemma containsAllUniversalMixturesNonempty_iff {ν : ℕ → List Bool → ℝ} :
    ContainsAllUniversalMixturesNonempty ν ↔
      IsSemimeasureEnum ν ∧ ∀ ξ ∈ universalMixtureClassNonempty, ∃ i : ℕ, EqOnNonempty (ν i) ξ :=
  Iff.rfl
/-- Every `IsUniversalSemimeasureEnumNonempty` enumeration satisfies
`ContainsAllUniversalMixturesNonempty`. -/
lemma IsUniversalSemimeasureEnumNonempty.containsAllUniversalMixturesNonempty
    {ν : ℕ → List Bool → ℝ} (hν : IsUniversalSemimeasureEnumNonempty ν) :
    ContainsAllUniversalMixturesNonempty ν :=
  ⟨hν.1, fun ξ hξ ↦ hν.2 ξ (isEnumerableSemimeasure_of_mem_universalMixtureClassNonempty hξ)⟩
/-- **Nonempty-string equivalence form of mixture-class invariance**: for any semimeasure
enumeration `ν` containing all universal mixtures up to nonempty-string equivalence,
`mixtureClassOfNonempty ν = universalMixtureClassNonempty`. -/
theorem mixtureClassOfNonempty_eq_universalMixtureClassNonempty {ν : ℕ → List Bool → ℝ}
    (hν : ContainsAllUniversalMixturesNonempty ν) :
    mixtureClassOfNonempty ν = universalMixtureClassNonempty := by
  refine Set.Subset.antisymm (fun c hc ↦ ?_) (fun ξ hξ ↦ ?_)
  · rcases hc with ⟨hc_enum, w_c, hw_c, hc_eq⟩
    obtain ⟨i₀, hi₀⟩ := hν.2 canonicalUniversalMixture
      (subset_universalMixtureClassNonempty mem_universalMixtureClass_canonicalUniversalMixture)
    refine ⟨altEnum ν enumSemimeasure i₀,
      ⟨isSemimeasureEnum_altEnum hν.1 isSemimeasureEnum_enumSemimeasure i₀, fun μ hμ ↦ ?_⟩,
      hc_enum, altWeight w_c geomWeight i₀,
      isMixtureWeight_altWeight hw_c isMixtureWeight_geomWeight i₀, fun x hx ↦ ?_⟩
    · obtain ⟨k, hk⟩ := isUniversalSemimeasureEnum_enumSemimeasure.toNonempty.2 μ hμ
      exact ⟨2 * k + 1, fun x hx ↦ by rw [altEnum_odd, hk x hx]⟩
    · rw [hc_eq x hx]
      exact (semimeasureMixture_altEnum_eq hν.1 isSemimeasureEnum_enumSemimeasure
        hw_c isMixtureWeight_geomWeight i₀ (hi₀ x hx)).symm
  · rcases hξ with ⟨ν_ξ, hν_ξ, hξ_enum, w_ξ, hw_ξ, hξ_eq⟩
    obtain ⟨i_c, hi_c⟩ := hν_ξ.2 (semimeasureMixture ν geomWeight)
      (isEnumerableSemimeasure_semimeasureMixture hν.1 isMixtureWeight_geomWeight)
    obtain ⟨δ, hδ₁, hδ₂⟩ := exists_rat_btwn (hw_ξ.pos i_c)
    have hδ_pos : 0 < δ := Rat.cast_pos.mp hδ₁
    have hw_ξ' := isMixtureWeight_splitWeight₁ hw_ξ i_c hδ₂
    obtain ⟨i_ξ', hi_ξ'⟩ := hν.2 (semimeasureMixture ν_ξ (splitWeight₁ w_ξ i_c δ))
      ⟨ν_ξ, hν_ξ, isEnumerableSemimeasure_semimeasureMixture hν_ξ.1 hw_ξ',
        _, hw_ξ', EqOnNonempty.refl _⟩
    have hδ_lt_one : δ < 1 := by exact_mod_cast hδ₂.trans_le (hw_ξ.le_one i_c)
    refine ⟨hξ_enum, splitWeight₂ geomWeight i_ξ' δ,
      isMixtureWeight_splitWeight₂ isMixtureWeight_geomWeight i_ξ' hδ_pos hδ_lt_one,
      fun x hx ↦ ?_⟩
    rw [hξ_eq x hx]
    exact (semimeasureMixture_splitWeight_eq hν.1 hν_ξ.1
      isMixtureWeight_geomWeight hw_ξ i_c i_ξ' hδ₂ (hi_c x hx) (hi_ξ' x hx)).symm
/-- An enumerable semimeasure `ξ` belongs to `universalMixtureClassNonempty` iff it agrees on all
nonempty strings with some exact universal mixture `ξ₀ ∈ universalMixtureClass`. -/
theorem mem_universalMixtureClassNonempty_iff_normalizeRoot {ξ : List Bool → ℝ}
    (hξ : IsEnumerableSemimeasure ξ) :
    ξ ∈ universalMixtureClassNonempty ↔ ∃ ξ₀ ∈ universalMixtureClass, EqOnNonempty ξ ξ₀ := by
  have hcontains : ContainsAllUniversalMixturesNonempty enumSemimeasure :=
    isUniversalSemimeasureEnum_enumSemimeasure.toNonempty.containsAllUniversalMixturesNonempty
  rw [← mixtureClassOfNonempty_eq_universalMixtureClassNonempty hcontains]
  refine ⟨fun ⟨_, w, hw, heq⟩ ↦ ?_, fun ⟨ξ₀, hξ₀, heq⟩ ↦ ?_⟩
  · refine ⟨semimeasureMixture enumSemimeasure w, ?_, heq⟩
    rw [← mixtureClassOf_eq_universalMixtureClass
      isUniversalSemimeasureEnum_enumSemimeasure.containsAllUniversalMixtures]
    exact ⟨w, hw, rfl⟩
  · rw [← mixtureClassOf_eq_universalMixtureClass
      isUniversalSemimeasureEnum_enumSemimeasure.containsAllUniversalMixtures] at hξ₀
    rcases hξ₀ with ⟨w, hw, rfl⟩; exact ⟨hξ, w, hw, heq⟩
end NonemptyStringUniversalMixtures

section UniversallyDominant
/-- An enumerable semimeasure `δ : List Bool → ℝ` is *universally dominant* if for every enumerable
semimeasure `μ`, there exists `c > 0` such that `c * μ x ≤ δ x` for all `x ≠ []`. -/
@[expose, nolint defsWithUnderscore]
def IsUniversallyDominantSemimeasure (δ : List Bool → ℝ) : Prop :=
  IsEnumerableSemimeasure δ ∧ ∀ μ : List Bool → ℝ, IsEnumerableSemimeasure μ →
    ∃ c : ℝ, 0 < c ∧ ∀ x : List Bool, x ≠ [] → c * μ x ≤ δ x
/-- Definitional unfolding of `IsUniversallyDominantSemimeasure`. -/
lemma isUniversallyDominantSemimeasure_def (δ : List Bool → ℝ) :
    IsUniversallyDominantSemimeasure δ = (IsEnumerableSemimeasure δ ∧
      ∀ μ : List Bool → ℝ, IsEnumerableSemimeasure μ →
        ∃ c : ℝ, 0 < c ∧ ∀ x : List Bool, x ≠ [] → c * μ x ≤ δ x) := by rfl
/-- Logical characterization of `IsUniversallyDominantSemimeasure`. -/
@[simp, grind =] lemma isUniversallyDominantSemimeasure_iff {δ : List Bool → ℝ} :
    IsUniversallyDominantSemimeasure δ ↔ IsEnumerableSemimeasure δ ∧
      ∀ μ : List Bool → ℝ, IsEnumerableSemimeasure μ →
        ∃ c : ℝ, 0 < c ∧ ∀ x : List Bool, x ≠ [] → c * μ x ≤ δ x := Iff.rfl
/-- Every universal mixture up to nonempty-string equivalence is universally dominant. -/
theorem isUniversallyDominantSemimeasure_of_mem_universalMixtureClassNonempty
    {ξ : List Bool → ℝ} (hξ : ξ ∈ universalMixtureClassNonempty) :
    IsUniversallyDominantSemimeasure ξ := by
  rcases hξ with ⟨ν, hν, hξ_enum, w, hw, hξ_eq⟩
  refine ⟨hξ_enum, fun μ hμ ↦ ?_⟩
  obtain ⟨i, hi⟩ := hν.2 μ hμ
  refine ⟨w i, hw.pos i, fun x hx ↦ ?_⟩
  rw [hξ_eq x hx, ← hi x hx, semimeasureMixture_def]
  simpa using (summable_semimeasureMixture hν.1.isSemimeasure hw x).sum_le_tsum {i}
    fun j _ ↦ mul_nonneg (hw.nonneg j) ((hν.1.isSemimeasure j).nonneg x)
/-- Every exact universal mixture `ξ ∈ universalMixtureClass` is universally dominant. -/
theorem isUniversallyDominantSemimeasure_of_mem_universalMixtureClass
    {ξ : List Bool → ℝ} (hξ : ξ ∈ universalMixtureClass) : IsUniversallyDominantSemimeasure ξ :=
  isUniversallyDominantSemimeasure_of_mem_universalMixtureClassNonempty
    (subset_universalMixtureClassNonempty hξ)
/-- Every universal mixture up to nonempty-string equivalence `ξ ∈ universalMixtureClassNonempty`
satisfies `ξ [false] + ξ [true] < 1`, because `zeroSemimeasure` receives positive weight and assigns
`0` to `[false]` and `[true]`. -/
theorem add_false_true_lt_one_of_mem_universalMixtureClassNonempty
    {ξ : List Bool → ℝ} (hξ : ξ ∈ universalMixtureClassNonempty) :
    ξ [false] + ξ [true] < 1 := by
  rcases hξ with ⟨ν, hν, -, w, hw, hξ_eq⟩
  obtain ⟨i₀, hi₀⟩ := hν.2 zeroSemimeasure isEnumerableSemimeasure_zeroSemimeasure
  have hf_ne : ([false] : List Bool) ≠ [] := by decide
  have ht_ne : ([true] : List Bool) ≠ [] := by decide
  rw [hξ_eq [false] hf_ne, hξ_eq [true] ht_ne, semimeasureMixture_def, semimeasureMixture_def]
  have hsf := summable_semimeasureMixture hν.1.isSemimeasure hw [false]
  have hst := summable_semimeasureMixture hν.1.isSemimeasure hw [true]
  have hite : Summable (fun i : ℕ ↦ if i = i₀ then w i₀ else 0) :=
    (hasSum_ite_eq i₀ (w i₀)).summable
  have hle : (∑' i : ℕ, w i * ν i [false]) + (∑' i : ℕ, w i * ν i [true]) + w i₀ ≤ 1 := by
    rw [← hsf.tsum_add hst, ← tsum_ite_const i₀ (w i₀), ← (hsf.add hst).tsum_add hite]
    refine ((hsf.add hst |>.add hite).tsum_le_tsum (fun i ↦ ?_) hw.summable).trans hw.tsum_le_one
    by_cases h : i = i₀
    · subst h
      simp only [↓reduceIte, hi₀ [false] hf_ne, hi₀ [true] ht_ne,
        zeroSemimeasure_of_ne_nil hf_ne, zeroSemimeasure_of_ne_nil ht_ne, mul_zero, add_zero,
        zero_add, le_rfl]
    · simp only [h, ↓reduceIte, add_zero, ← mul_add]
      exact mul_le_of_le_one_right (hw.nonneg i)
        (((hν.1.isSemimeasure i).step_le []).trans (hν.1.isSemimeasure i).nil_le_one)
  linarith [hw.pos i₀]
/-- Every exact universal mixture `ξ ∈ universalMixtureClass` satisfies `ξ [false] + ξ [true] < 1`.
-/
theorem add_false_true_lt_one_of_mem_universalMixtureClass
    {ξ : List Bool → ℝ} (hξ : ξ ∈ universalMixtureClass) : ξ [false] + ξ [true] < 1 :=
  add_false_true_lt_one_of_mem_universalMixtureClassNonempty
    (subset_universalMixtureClassNonempty hξ)
/-- Wood et al.'s universally dominant enumerable semimeasure $\delta'$ outside $\mathcal{U}_\xi$,
assigning `1` to `[]`, `1 / 2` to `[false]` and `[true]`, and `(1 / 2) * canonicalUniversalMixture`
to all strings of length at least `2`. -/
@[nolint defsWithUnderscore]
noncomputable def dominantNonMixtureSemimeasure (x : List Bool) : ℝ :=
  if x.length = 0 then 1 else if x.length = 1 then 1 / 2
  else (1 / 2 : ℝ) * canonicalUniversalMixture x
/-- Definitional unfolding of `dominantNonMixtureSemimeasure`. -/
lemma dominantNonMixtureSemimeasure_def (x : List Bool) : dominantNonMixtureSemimeasure x =
    if x.length = 0 then 1 else if x.length = 1 then 1 / 2
    else (1 / 2 : ℝ) * canonicalUniversalMixture x := by rfl
/-- At `[]`, `dominantNonMixtureSemimeasure [] = 1`. -/
@[simp, grind =] lemma dominantNonMixtureSemimeasure_nil :
    dominantNonMixtureSemimeasure [] = 1 := by rfl
/-- At `[false]`, `dominantNonMixtureSemimeasure [false] = 1 / 2`. -/
@[simp, grind =] lemma dominantNonMixtureSemimeasure_false :
    dominantNonMixtureSemimeasure [false] = 1 / 2 := by rfl
/-- At `[true]`, `dominantNonMixtureSemimeasure [true] = 1 / 2`. -/
@[simp, grind =] lemma dominantNonMixtureSemimeasure_true :
    dominantNonMixtureSemimeasure [true] = 1 / 2 := by rfl
/-- `dominantNonMixtureSemimeasure` dominates `(1 / 2) * canonicalUniversalMixture` everywhere. -/
lemma half_mul_canonicalUniversalMixture_le_dominantNonMixtureSemimeasure (x : List Bool) :
    (1 / 2 : ℝ) * canonicalUniversalMixture x ≤ dominantNonMixtureSemimeasure x := by
  have hle_one := isEnumerableSemimeasure_canonicalUniversalMixture.isSemimeasure.le_one x
  rw [dominantNonMixtureSemimeasure_def]; split_ifs <;> linarith
/-- `dominantNonMixtureSemimeasure` is a semimeasure. -/
theorem isSemimeasure_dominantNonMixtureSemimeasure :
    IsSemimeasure dominantNonMixtureSemimeasure := by
  have hcan := isEnumerableSemimeasure_canonicalUniversalMixture.isSemimeasure
  refine ⟨fun x ↦ ?_, by simp, fun x ↦ ?_⟩
  · rw [dominantNonMixtureSemimeasure_def]; split_ifs
    · exact zero_le_one
    · norm_num
    · exact mul_nonneg (by norm_num) (hcan.nonneg x)
  · by_cases h0 : x.length = 0
    · obtain rfl := List.eq_nil_of_length_eq_zero h0; norm_num
    · by_cases h1 : x.length = 1
      · have hlen_f : (x ++ [false]).length = 2 := by
          rw [List.length_append, List.length_singleton, h1]
        have hlen_t : (x ++ [true]).length = 2 := by
          rw [List.length_append, List.length_singleton, h1]
        rw [dominantNonMixtureSemimeasure_def (x ++ [false]),
          dominantNonMixtureSemimeasure_def (x ++ [true]),
          dominantNonMixtureSemimeasure_def x, hlen_f, hlen_t, h1]
        have hstep := (hcan.step_le x).trans (hcan.le_one x)
        norm_num; linarith
      · have hlen_f0 : (x ++ [false]).length ≠ 0 := by
          rw [List.length_append, List.length_singleton]; omega
        have hlen_f1 : (x ++ [false]).length ≠ 1 := by
          rw [List.length_append, List.length_singleton]; omega
        have hlen_t0 : (x ++ [true]).length ≠ 0 := by
          rw [List.length_append, List.length_singleton]; omega
        have hlen_t1 : (x ++ [true]).length ≠ 1 := by
          rw [List.length_append, List.length_singleton]; omega
        rw [dominantNonMixtureSemimeasure_def (x ++ [false]),
          dominantNonMixtureSemimeasure_def (x ++ [true]),
          dominantNonMixtureSemimeasure_def x]
        simp only [hlen_f0, hlen_f1, hlen_t0, hlen_t1, h0, h1, ↓reduceIte]
        linarith [hcan.step_le x]
/-- `dominantNonMixtureSemimeasure` is an enumerable semimeasure. -/
theorem isEnumerableSemimeasure_dominantNonMixtureSemimeasure :
    IsEnumerableSemimeasure dominantNonMixtureSemimeasure := by
  refine ⟨isSemimeasure_dominantNonMixtureSemimeasure, ?_⟩
  have hlen0 : ComputablePred (fun x : List Bool ↦ x.length = 0) :=
    (Primrec.eq.comp Primrec.list_length (Primrec.const 0)).computablePred
  have hlen1 : ComputablePred (fun x : List Bool ↦ x.length = 1) :=
    (Primrec.eq.comp Primrec.list_length (Primrec.const 1)).computablePred
  have hhalf_can : Computability.IsLeftCE
      (fun x : List Bool ↦ (1 / 2 : ℝ) * canonicalUniversalMixture x) := by
    simpa using isEnumerableSemimeasure_canonicalUniversalMixture.isLeftCE.rat_mul_of_pos
      (c := (1 / 2 : ℚ)) (by norm_num)
  have hhalf_const : Computability.IsLeftCE (fun _ : List Bool ↦ (1 / 2 : ℝ)) := by
    simpa using (Computability.isLeftCEReal_ratCast (1 / 2 : ℚ)).isLeftCE_const
  have hone_const : Computability.IsLeftCE (fun _ : List Bool ↦ (1 : ℝ)) := by
    simpa using (Computability.isLeftCEReal_ratCast (1 : ℚ)).isLeftCE_const
  exact isLeftCE_ite hlen0 hone_const (isLeftCE_ite hlen1 hhalf_const hhalf_can)
/-- `dominantNonMixtureSemimeasure` is a universally dominant enumerable semimeasure. -/
theorem isUniversallyDominantSemimeasure_dominantNonMixtureSemimeasure :
    IsUniversallyDominantSemimeasure dominantNonMixtureSemimeasure := by
  refine ⟨isEnumerableSemimeasure_dominantNonMixtureSemimeasure, fun μ hμ ↦ ?_⟩
  obtain ⟨c, hc, hdom⟩ :=
    (isUniversallyDominantSemimeasure_of_mem_universalMixtureClass
      mem_universalMixtureClass_canonicalUniversalMixture).2 μ hμ
  refine ⟨(1 / 2 : ℝ) * c, mul_pos (by norm_num) hc, fun x hx ↦ ?_⟩
  calc ((1 / 2 : ℝ) * c) * μ x
      = (1 / 2 : ℝ) * (c * μ x) := by ring
    _ ≤ (1 / 2 : ℝ) * canonicalUniversalMixture x :=
        mul_le_mul_of_nonneg_left (hdom x hx) (by norm_num)
    _ ≤ dominantNonMixtureSemimeasure x :=
        half_mul_canonicalUniversalMixture_le_dominantNonMixtureSemimeasure x
/-- `dominantNonMixtureSemimeasure` is not equivalent on nonempty strings to any universal mixture.
-/
theorem not_mem_universalMixtureClassNonempty_dominantNonMixtureSemimeasure :
    dominantNonMixtureSemimeasure ∉ universalMixtureClassNonempty := by
  intro hmem
  have hlt := add_false_true_lt_one_of_mem_universalMixtureClassNonempty hmem
  rw [dominantNonMixtureSemimeasure_false, dominantNonMixtureSemimeasure_true] at hlt
  norm_num at hlt
/-- `dominantNonMixtureSemimeasure` does not belong to `universalMixtureClass`. -/
theorem not_mem_universalMixtureClass_dominantNonMixtureSemimeasure :
    dominantNonMixtureSemimeasure ∉ universalMixtureClass :=
  fun hmem ↦ not_mem_universalMixtureClassNonempty_dominantNonMixtureSemimeasure
    (subset_universalMixtureClassNonempty hmem)
end UniversallyDominant

end Papers.arxiv_2608_01005
