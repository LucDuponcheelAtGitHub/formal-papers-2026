module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "On the dependence of
   the zero-free region of a partition function on the external field", arXiv:2608.03687 (v2),
   https://arxiv.org/abs/2608.03687v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.InformationTheory.Hamming
public import PaperLib.Probability.Percolation.BernoulliProduct

import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Boolean Cube Setup, Hamming-Lipschitz Functions, and Bernoulli Product Integrals

Foundational definitions and reusable product-measure identities on the discrete Boolean cube
$\{0, 1\}^\iota \cong (\iota \to \mathrm{Bool})$ endowed with the Hamming metric `hammingDist` and
the homogeneous Bernoulli product measure `ProbabilityTheory.bernoulliHomMeasure`.

## Main declarations

* `Papers.arxiv_2608_03687.probParam`: packages `0 < p ≤ q`, `p + q = 1` as a `unitInterval`.
* `Papers.arxiv_2608_03687.IsHammingLipschitz`: $L$-Lipschitzness in the Hamming metric.
* `Papers.arxiv_2608_03687.DependsOnlyOn`,
  `Papers.arxiv_2608_03687.HasMinimalCoordSupport`,
  `Papers.arxiv_2608_03687.exists_hasMinimalCoordSupport`: coordinate dependence and minimal
  coordinate support on finite Boolean cubes.
* `Papers.arxiv_2608_03687.ApproxWithinRelError`: complex relative-error approximation via
  logarithmic branches.
* Expectation formulas for `ProbabilityTheory.bernoulliHomMeasure`:
  `integral_bernoulliHomMeasure_tsum`, `integral_bernoulliHomMeasure_fin_one`,
  `integral_bernoulliHomMeasure_fin_succ`, `integral_bernoulliHomMeasure_split`,
  `integral_bernoulliHomMeasure_pad`, `integral_bernoulliHomMeasure_norm_cexp_pos`.

## Source correspondence

* `fields.tex` (`\subhead (1.1) The setup`, `\subhead (1.5)`),
  `arXiv:2608.03687v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_03687

open MeasureTheory ProbabilityTheory
open scoped BigOperators unitInterval

section Parameters

/-- Package a probability parameter `p : ℝ` satisfying `0 < p ≤ q` and `p + q = 1` as an
element of `unitInterval`. -/
def probParam {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1) : unitInterval :=
  ⟨p, hp.le, by linarith⟩

@[simp, grind =]
theorem coe_probParam {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1) :
    (probParam hp hpq hsum : ℝ) = p := by
  rfl

/-- Complementary unit-interval parameter `1 - probParam = q`. -/
theorem coe_symm_probParam {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1) :
    (σ (probParam hp hpq hsum) : ℝ) = q := by
  change 1 - p = q
  linarith

end Parameters

section HammingLipschitz

variable {ι : Type*} [Fintype ι] {F : Type*} [SeminormedAddCommGroup F]

/-- A function `φ : (ι → Bool) → F` is `L`-Lipschitz in the Hamming metric when `0 ≤ L` and
`‖φ x - φ y‖ ≤ L * hammingDist x y` for all `x, y : ι → Bool`. -/
def IsHammingLipschitz (L : ℝ) (φ : (ι → Bool) → F) : Prop :=
  0 ≤ L ∧ ∀ x y : ι → Bool, ‖φ x - φ y‖ ≤ L * (hammingDist x y : ℝ)

/-- Definitional equation for `IsHammingLipschitz`. -/
theorem isHammingLipschitz_def (L : ℝ) (φ : (ι → Bool) → F) :
    IsHammingLipschitz L φ =
      (0 ≤ L ∧ ∀ x y : ι → Bool, ‖φ x - φ y‖ ≤ L * (hammingDist x y : ℝ)) := by
  rfl

/-- Characterization of `IsHammingLipschitz`. -/
@[grind =]
theorem isHammingLipschitz_iff {L : ℝ} {φ : (ι → Bool) → F} :
    IsHammingLipschitz L φ ↔
      0 ≤ L ∧ ∀ x y : ι → Bool, ‖φ x - φ y‖ ≤ L * (hammingDist x y : ℝ) := by
  rfl

theorem IsHammingLipschitz.nonneg {L : ℝ} {φ : (ι → Bool) → F}
    (h : IsHammingLipschitz L φ) : 0 ≤ L := h.1

theorem IsHammingLipschitz.norm_sub_le {L : ℝ} {φ : (ι → Bool) → F}
    (h : IsHammingLipschitz L φ) (x y : ι → Bool) :
    ‖φ x - φ y‖ ≤ L * (hammingDist x y : ℝ) := h.2 x y

theorem IsHammingLipschitz.mono {L L' : ℝ} {φ : (ι → Bool) → F}
    (hLL' : L ≤ L') (h : IsHammingLipschitz L φ) : IsHammingLipschitz L' φ :=
  ⟨h.1.trans hLL', fun x y ↦ (h.2 x y).trans (by gcongr)⟩

/-- Equivalence with `LipschitzWith` on Mathlib's `Hamming` metric space. -/
theorem isHammingLipschitz_iff_lipschitzWith {L : ℝ} (hL : 0 ≤ L) {φ : (ι → Bool) → F} :
    IsHammingLipschitz L φ ↔
      LipschitzWith (Real.toNNReal L)
        (fun x : Hamming (fun _ : ι ↦ Bool) ↦ φ (Hamming.ofHamming x)) := by
  constructor
  · intro h
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, Hamming.dist_eq_hammingDist, Real.coe_toNNReal L hL]
    exact h.2 (Hamming.ofHamming x) (Hamming.ofHamming y)
  · intro h
    refine ⟨hL, fun x y ↦ ?_⟩
    have hxy := h.dist_le_mul (Hamming.toHamming x) (Hamming.toHamming y)
    rwa [dist_eq_norm, Hamming.dist_eq_hammingDist, Hamming.ofHamming_toHamming,
      Hamming.ofHamming_toHamming, Real.coe_toNNReal L hL] at hxy

/-- Constant functions on the Boolean cube are `0`-Lipschitz. -/
theorem isHammingLipschitz_const (c : F) :
    IsHammingLipschitz 0 (fun _ : ι → Bool ↦ c) :=
  ⟨le_rfl, fun _ _ ↦ by simp⟩

theorem IsHammingLipschitz.neg {L : ℝ} {φ : (ι → Bool) → F}
    (h : IsHammingLipschitz L φ) : IsHammingLipschitz L (fun x ↦ -φ x) :=
  ⟨h.1, fun x y ↦ by simpa only [neg_sub_neg, norm_sub_rev] using h.2 x y⟩

theorem IsHammingLipschitz.add {L₁ L₂ : ℝ} {φ₁ φ₂ : (ι → Bool) → F}
    (h₁ : IsHammingLipschitz L₁ φ₁) (h₂ : IsHammingLipschitz L₂ φ₂) :
    IsHammingLipschitz (L₁ + L₂) (fun x ↦ φ₁ x + φ₂ x) := by
  refine ⟨add_nonneg h₁.1 h₂.1, fun x y ↦ ?_⟩
  have hsplit : φ₁ x + φ₂ x - (φ₁ y + φ₂ y) = (φ₁ x - φ₁ y) + (φ₂ x - φ₂ y) :=
    add_sub_add_comm (φ₁ x) (φ₂ x) (φ₁ y) (φ₂ y)
  calc ‖φ₁ x + φ₂ x - (φ₁ y + φ₂ y)‖
      = ‖(φ₁ x - φ₁ y) + (φ₂ x - φ₂ y)‖ := by rw [hsplit]
    _ ≤ ‖φ₁ x - φ₁ y‖ + ‖φ₂ x - φ₂ y‖ := norm_add_le _ _
    _ ≤ L₁ * hammingDist x y + L₂ * hammingDist x y := add_le_add (h₁.2 x y) (h₂.2 x y)
    _ = (L₁ + L₂) * hammingDist x y := by ring

theorem IsHammingLipschitz.sub {L₁ L₂ : ℝ} {φ₁ φ₂ : (ι → Bool) → F}
    (h₁ : IsHammingLipschitz L₁ φ₁) (h₂ : IsHammingLipschitz L₂ φ₂) :
    IsHammingLipschitz (L₁ + L₂) (fun x ↦ φ₁ x - φ₂ x) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

theorem IsHammingLipschitz.finset_sum {κ : Type*} (s : Finset κ) {L : κ → ℝ}
    {φ : κ → (ι → Bool) → F} (h : ∀ k ∈ s, IsHammingLipschitz (L k) (φ k)) :
    IsHammingLipschitz (∑ k ∈ s, L k) (fun x ↦ ∑ k ∈ s, φ k x) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact isHammingLipschitz_const (0 : F)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have haL := h a (Finset.mem_insert_self a s)
    have ihL := ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk)
    simpa only [Finset.sum_insert ha] using haL.add ihL

theorem IsHammingLipschitz.smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F]
    {L : ℝ} {φ : (ι → Bool) → F} (c : 𝕜) (h : IsHammingLipschitz L φ) :
    IsHammingLipschitz (‖c‖ * L) (fun x ↦ c • φ x) := by
  refine ⟨mul_nonneg (norm_nonneg c) h.1, fun x y ↦ ?_⟩
  calc ‖c • φ x - c • φ y‖
      = ‖c‖ * ‖φ x - φ y‖ := by rw [← smul_sub, norm_smul]
    _ ≤ ‖c‖ * (L * hammingDist x y) := mul_le_mul_of_nonneg_left (h.2 x y) (norm_nonneg c)
    _ = (‖c‖ * L) * hammingDist x y := by ring

theorem IsHammingLipschitz.const_mul_real {L : ℝ} {φ : (ι → Bool) → ℝ}
    (c : ℝ) (h : IsHammingLipschitz L φ) :
    IsHammingLipschitz (|c| * L) (fun x ↦ c * φ x) := by
  simpa only [Real.norm_eq_abs, smul_eq_mul] using h.smul c

theorem IsHammingLipschitz.const_mul_complex {L : ℝ} {φ : (ι → Bool) → ℂ}
    (c : ℂ) (h : IsHammingLipschitz L φ) :
    IsHammingLipschitz (‖c‖ * L) (fun x ↦ c * φ x) := by
  simpa only [smul_eq_mul] using h.smul c

theorem IsHammingLipschitz.re {L : ℝ} {φ : (ι → Bool) → ℂ}
    (h : IsHammingLipschitz L φ) : IsHammingLipschitz L (fun x ↦ (φ x).re) := by
  refine ⟨h.1, fun x y ↦ ?_⟩
  have h1 : ‖(φ x).re - (φ y).re‖ = |(φ x - φ y).re| := by simp [Real.norm_eq_abs]
  rw [h1]
  exact (Complex.abs_re_le_norm (φ x - φ y)).trans (h.2 x y)

theorem IsHammingLipschitz.im {L : ℝ} {φ : (ι → Bool) → ℂ}
    (h : IsHammingLipschitz L φ) : IsHammingLipschitz L (fun x ↦ (φ x).im) := by
  refine ⟨h.1, fun x y ↦ ?_⟩
  have h1 : ‖(φ x).im - (φ y).im‖ = |(φ x - φ y).im| := by simp [Real.norm_eq_abs]
  rw [h1]
  exact (Complex.abs_im_le_norm (φ x - φ y)).trans (h.2 x y)

theorem IsHammingLipschitz.convex_comb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ} {φ₁ φ₂ : (ι → Bool) → E}
    (h₁ : IsHammingLipschitz L φ₁) (h₂ : IsHammingLipschitz L φ₂)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    IsHammingLipschitz L (fun x ↦ (1 - s) • φ₁ x + s • φ₂ x) := by
  have h := (h₁.smul (1 - s)).add (h₂.smul s)
  have hL : ‖1 - s‖ * L + ‖s‖ * L = L := by
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hs1), Real.norm_of_nonneg hs0]
    ring
  simpa only [hL] using h

/-- A function on `ι → Bool` is `L`-Lipschitz iff `0 ≤ L` and setting any single coordinate to
`true` changes its value by at most `L` (`setCoord`). -/
theorem isHammingLipschitz_iff_setCoord {L : ℝ} {φ : (ι → Bool) → F} :
    IsHammingLipschitz L φ ↔
      0 ≤ L ∧ ∀ (x : ι → Bool) (i : ι), ‖φ (setCoord x i true) - φ x‖ ≤ L := by
  classical
  constructor
  · intro h
    refine ⟨h.1, fun x i ↦ ?_⟩
    have hhd : hammingDist (setCoord x i true) x ≤ 1 := by
      rw [hammingDist]
      calc (Finset.univ.filter (fun j : ι ↦ setCoord x i true j ≠ x j)).card
          ≤ ({i} : Finset ι).card := by
            refine Finset.card_le_card fun j hj ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hj
            rw [Finset.mem_singleton]
            by_contra hji
            exact hj (setCoord_of_ne x true hji)
        _ = 1 := Finset.card_singleton i
    have h1 : (hammingDist (setCoord x i true) x : ℝ) ≤ 1 := by exact_mod_cast hhd
    calc ‖φ (setCoord x i true) - φ x‖
        ≤ L * (hammingDist (setCoord x i true) x : ℝ) := h.2 _ _
      _ ≤ L * 1 := mul_le_mul_of_nonneg_left h1 h.1
      _ = L := mul_one L
  · rintro ⟨hL, hadj⟩
    refine ⟨hL, fun x y ↦ ?_⟩
    have hadj_any : ∀ (z : ι → Bool) (i : ι) (b : Bool),
        ‖φ (setCoord z i b) - φ z‖ ≤ L := by
      intro z i b
      cases hb : z i <;> cases b
      · have hself : setCoord z i false = z := by
          rw [← hb, setCoord_self]
        rw [hself, sub_self, norm_zero]
        exact hL
      · exact hadj z i
      · have htrue : setCoord z i true = z := by
          rw [← hb, setCoord_self]
        have h1 := hadj (setCoord z i false) i
        rw [setCoord_idem, htrue, norm_sub_rev] at h1
        exact h1
      · have hself : setCoord z i true = z := by
          rw [← hb, setCoord_self]
        rw [hself, sub_self, norm_zero]
        exact hL
    suffices hrec : ∀ (s : Finset ι) (u v : ι → Bool),
        (∀ i ∉ s, u i = v i) → ‖φ u - φ v‖ ≤ L * (hammingDist u v : ℝ) by
      exact hrec Finset.univ x y (fun i hi ↦ absurd (Finset.mem_univ i) hi)
    intro s
    induction s using Finset.induction with
    | empty =>
      intro u v huv
      have heq : u = v := funext fun i ↦ huv i (Finset.notMem_empty i)
      subst heq
      simp
    | insert a s ha ih =>
      intro u v huv
      by_cases hauv : u a = v a
      · refine ih u v fun i hi ↦ ?_
        by_cases hia : i = a
        · subst hia; exact hauv
        · exact huv i (fun hmem ↦ hi ((Finset.mem_insert.mp hmem).resolve_left hia))
      · let u' : ι → Bool := setCoord u a (v a)
        have hstep1 : ‖φ u - φ u'‖ ≤ L := by
          rw [norm_sub_rev]
          exact hadj_any u a (v a)
        have hstep2 : ‖φ u' - φ v‖ ≤ L * (hammingDist u' v : ℝ) := by
          refine ih u' v fun i hi ↦ ?_
          by_cases hia : i = a
          · subst hia; simp [u']
          · simp only [u', setCoord_of_ne u (v a) hia]
            exact huv i (fun hmem ↦ hi ((Finset.mem_insert.mp hmem).resolve_left hia))
        have hdist : hammingDist u' v + 1 = hammingDist u v := by
          simp only [hammingDist]
          have hsub : Finset.univ.filter (fun i ↦ u i ≠ v i) =
              insert a (Finset.univ.filter (fun i ↦ u' i ≠ v i)) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, ne_eq, u']
            by_cases hia : i = a
            · subst hia; simp [hauv]
            · simp [setCoord_of_ne u (v a) hia, hia]
          have ha_not : a ∉ Finset.univ.filter (fun i ↦ u' i ≠ v i) := by
            simp [u']
          rw [hsub, Finset.card_insert_of_notMem ha_not, add_comm]
        have hcast : (hammingDist u v : ℝ) = (hammingDist u' v : ℝ) + 1 := by
          rw [← hdist]; push_cast; ring
        have hsplit : φ u - φ v = (φ u - φ u') + (φ u' - φ v) :=
          (sub_add_sub_cancel (φ u) (φ u') (φ v)).symm
        calc ‖φ u - φ v‖
            = ‖(φ u - φ u') + (φ u' - φ v)‖ := by rw [hsplit]
          _ ≤ ‖φ u - φ u'‖ + ‖φ u' - φ v‖ := norm_add_le _ _
          _ ≤ L + L * (hammingDist u' v : ℝ) := add_le_add hstep1 hstep2
          _ = L * (hammingDist u v : ℝ) := by rw [hcast]; ring

/-- Precomposing with a coordinate projection along an embedding preserves `IsHammingLipschitz`. -/
theorem IsHammingLipschitz.comp_embedding {κ : Type*} [Fintype κ] {L : ℝ}
    {φ : (ι → Bool) → F} (h : IsHammingLipschitz L φ) (e : ι ↪ κ) :
    IsHammingLipschitz L (fun x : κ → Bool ↦ φ (fun i ↦ x (e i))) := by
  classical
  refine ⟨h.1, fun x y ↦ (h.2 _ _).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ h.1
  norm_cast
  simp only [hammingDist]
  have hinj : ∀ i ∈ Finset.univ.filter (fun i : ι ↦ x (e i) ≠ y (e i)),
      e i ∈ Finset.univ.filter (fun j : κ ↦ x j ≠ y j) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  exact Finset.card_le_card_of_injOn e hinj fun a _ b _ hab ↦ e.injective hab

/-- Reindexing coordinates preserves `IsHammingLipschitz`. -/
theorem IsHammingLipschitz.comp_equiv {κ : Type*} [Fintype κ] {L : ℝ}
    {φ : (ι → Bool) → F} (h : IsHammingLipschitz L φ) (e : ι ≃ κ) :
    IsHammingLipschitz L (fun x : κ → Bool ↦ φ (fun i ↦ x (e i))) :=
  h.comp_embedding e.toEmbedding

/-- Fixing coordinates outside `S` yields an `L`-Lipschitz function on `S → Bool`. -/
theorem IsHammingLipschitz.restrict_set {L : ℝ} {φ : (ι → Bool) → F}
    (h : IsHammingLipschitz L φ) (S : Set ι) [Fintype S] (z : ((Sᶜ : Set ι) → Bool)) :
    IsHammingLipschitz L (fun x : S → Bool ↦ φ (joinSetConfig S (x, z))) := by
  classical
  refine ⟨h.1, fun x y ↦ (h.2 _ _).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ h.1
  norm_cast
  simp only [hammingDist]
  have hmem : ∀ i : ι, joinSetConfig S (x, z) i ≠ joinSetConfig S (y, z) i → i ∈ S := by
    intro i hne
    by_contra hi
    rw [joinSetConfig_of_notMem S _ hi, joinSetConfig_of_notMem S _ hi] at hne
    exact hne rfl
  calc (Finset.univ.filter (fun i : ι ↦ joinSetConfig S (x, z) i ≠ joinSetConfig S (y, z) i)).card
      ≤ (Finset.image (fun j : S ↦ (j : ι))
          (Finset.univ.filter (fun j : S ↦ x j ≠ y j))).card := by
        refine Finset.card_le_card fun i hi ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hiS : i ∈ S := hmem i hi
        rw [Finset.mem_image]
        refine ⟨⟨i, hiS⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rwa [joinSetConfig_of_mem S _ hiS, joinSetConfig_of_mem S _ hiS] at hi
    _ ≤ (Finset.univ.filter (fun j : S ↦ x j ≠ y j)).card := Finset.card_image_le

end HammingLipschitz

section DependsOnlyOn

variable {ι α β : Type*}

/-- `DependsOnlyOn φ J` holds when `φ x` depends only on the coordinates `{x j | j ∈ J}`. -/
def DependsOnlyOn (φ : (ι → α) → β) (J : Set ι) : Prop :=
  ∀ x y : ι → α, (∀ j ∈ J, x j = y j) → φ x = φ y

theorem dependsOnlyOn_def (φ : (ι → α) → β) (J : Set ι) :
    DependsOnlyOn φ J = (∀ x y : ι → α, (∀ j ∈ J, x j = y j) → φ x = φ y) := by
  rfl

@[grind =]
theorem dependsOnlyOn_iff {φ : (ι → α) → β} {J : Set ι} :
    DependsOnlyOn φ J ↔ ∀ x y : ι → α, (∀ j ∈ J, x j = y j) → φ x = φ y := by
  rfl

theorem DependsOnlyOn.eq_of_eqOn {φ : (ι → α) → β} {J : Set ι}
    (h : DependsOnlyOn φ J) {x y : ι → α} (hxy : ∀ j ∈ J, x j = y j) :
    φ x = φ y := h x y hxy

theorem DependsOnlyOn.mono {φ : (ι → α) → β} {J J' : Set ι}
    (hsub : J ⊆ J') (h : DependsOnlyOn φ J) : DependsOnlyOn φ J' :=
  fun x y hxy ↦ h x y fun j hj ↦ hxy j (hsub hj)

theorem dependsOnlyOn_const (c : β) (J : Set ι) :
    DependsOnlyOn (fun _ : ι → α ↦ c) J := fun _ _ _ ↦ rfl

theorem dependsOnlyOn_univ (φ : (ι → α) → β) :
    DependsOnlyOn φ Set.univ := fun _ _ h ↦ congrArg φ (funext fun j ↦ h j trivial)

theorem DependsOnlyOn.add [Add β] {φ₁ φ₂ : (ι → α) → β} {J : Set ι}
    (h₁ : DependsOnlyOn φ₁ J) (h₂ : DependsOnlyOn φ₂ J) :
    DependsOnlyOn (fun x ↦ φ₁ x + φ₂ x) J := by
  intro x y hxy
  dsimp only
  rw [h₁ x y hxy, h₂ x y hxy]

theorem DependsOnlyOn.smul {R : Type*} [SMul R β] {φ : (ι → α) → β} {J : Set ι}
    (c : R) (h : DependsOnlyOn φ J) :
    DependsOnlyOn (fun x ↦ c • φ x) J := by
  intro x y hxy
  dsimp only
  rw [h x y hxy]

/-- `HasMinimalCoordSupport φ J` formalizes the minimal coordinate support of `(1.1)`:
`φ` depends only on `J`, and `J` is contained in every `J'` on which `φ` depends. -/
def HasMinimalCoordSupport (φ : (ι → α) → β) (J : Finset ι) : Prop :=
  DependsOnlyOn φ (J : Set ι) ∧ ∀ J' : Finset ι, DependsOnlyOn φ (J' : Set ι) → J ⊆ J'

theorem hasMinimalCoordSupport_def (φ : (ι → α) → β) (J : Finset ι) :
    HasMinimalCoordSupport φ J =
      (DependsOnlyOn φ (J : Set ι) ∧ ∀ J' : Finset ι, DependsOnlyOn φ (J' : Set ι) → J ⊆ J') := by
  rfl

@[grind =]
theorem hasMinimalCoordSupport_iff {φ : (ι → α) → β} {J : Finset ι} :
    HasMinimalCoordSupport φ J ↔
      DependsOnlyOn φ (J : Set ι) ∧ ∀ J' : Finset ι, DependsOnlyOn φ (J' : Set ι) → J ⊆ J' := by
  rfl

theorem HasMinimalCoordSupport.dependsOnlyOn {φ : (ι → α) → β} {J : Finset ι}
    (h : HasMinimalCoordSupport φ J) : DependsOnlyOn φ (J : Set ι) := h.1

/-- Two finite sets `J₁, J₂` on which `φ` depends imply `φ` depends on `J₁ ∩ J₂`. -/
theorem DependsOnlyOn.inter [DecidableEq ι] {φ : (ι → α) → β} {J₁ J₂ : Finset ι}
    (h₁ : DependsOnlyOn φ (J₁ : Set ι)) (h₂ : DependsOnlyOn φ (J₂ : Set ι)) :
    DependsOnlyOn φ ((J₁ ∩ J₂ : Finset ι) : Set ι) := by
  intro x y hxy
  let z : ι → α := fun j ↦ if j ∈ J₁ then x j else y j
  have hxz : ∀ j ∈ J₁, x j = z j := fun j hj ↦ by simp [z, hj]
  have hzy : ∀ j ∈ J₂, z j = y j := by
    intro j hj
    by_cases hj1 : j ∈ J₁
    · simp only [z, hj1, ↓reduceIte]
      exact hxy j (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hj1, hj⟩))
    · simp [z, hj1]
  exact (h₁ x z hxz).trans (h₂ z y hzy)

/-- Every function on a finite product admits a unique minimal coordinate support. -/
theorem exists_hasMinimalCoordSupport [Finite ι] (φ : (ι → α) → β) :
    ∃! J : Finset ι, HasMinimalCoordSupport φ J := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let supports : Finset (Finset ι) :=
    Finset.univ.filter (fun J : Finset ι ↦ DependsOnlyOn φ (J : Set ι))
  have huniv : DependsOnlyOn φ ((Finset.univ : Finset ι) : Set ι) := by
    simpa only [Finset.coe_univ] using dependsOnlyOn_univ φ
  have hne : supports.Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huniv⟩⟩
  let J₀ : Finset ι := supports.inf' hne id
  have hdep_inf : ∀ (S : Finset (Finset ι)) (hS : S.Nonempty),
      (∀ J ∈ S, DependsOnlyOn φ (J : Set ι)) →
        DependsOnlyOn φ ((S.inf' hS id : Finset ι) : Set ι) := by
    intro S
    induction S using Finset.induction with
    | empty => intro hS; exact absurd hS Finset.not_nonempty_empty
    | insert a s ha ih =>
      intro _ hall
      rcases s.eq_empty_or_nonempty with rfl | hs
      · simpa using hall a (Finset.mem_insert_self a ∅)
      · rw [Finset.inf'_insert hs]
        exact (hall a (Finset.mem_insert_self a s)).inter
          (ih hs fun J hJ ↦ hall J (Finset.mem_insert_of_mem hJ))
  have hJ₀_dep : DependsOnlyOn φ (J₀ : Set ι) :=
    hdep_inf supports hne fun J hJ ↦ (Finset.mem_filter.mp hJ).2
  have hJ₀_min : ∀ J' : Finset ι, DependsOnlyOn φ (J' : Set ι) → J₀ ⊆ J' := by
    intro J' hJ'
    exact Finset.inf'_le (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ J', hJ'⟩)
  refine ⟨J₀, ⟨hJ₀_dep, hJ₀_min⟩, fun J₁ hJ₁ ↦ ?_⟩
  exact Finset.Subset.antisymm (hJ₁.2 J₀ hJ₀_dep) (hJ₀_min J₁ hJ₁.1)

end DependsOnlyOn

section BernoulliExpectations

/-- Explicit finite-domain series formula for expectation under `bernoulliHomMeasure`. -/
theorem integral_bernoulliHomMeasure_tsum {ι : Type*} [Fintype ι] (p : unitInterval)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : (ι → Bool) → E) :
    ∫ x, F x ∂bernoulliHomMeasure ι p =
      ∑' x : ι → Bool,
        (∏ j : ι, (p : ℝ) ^ (x j).toNat * (1 - (p : ℝ)) ^ (1 - (x j).toNat)) • F x := by
  rw [integral_countable Integrable.of_finite]
  congr 1 with x
  rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton_pow]

/-- Exact formula for expectation on the 1-dimensional Boolean cube `Fin 1 → Bool`. -/
theorem integral_bernoulliHomMeasure_fin_one (p : unitInterval)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : (Fin 1 → Bool) → E) :
    ∫ x, f x ∂bernoulliHomMeasure (Fin 1) p =
      (p : ℝ) • f (fun _ ↦ true) + (1 - (p : ℝ)) • f (fun _ ↦ false) := by
  rw [integral_bernoulliHomMeasure_tsum, tsum_fintype]
  let equiv : (Fin 1 → Bool) ≃ Bool :=
    { toFun := fun x ↦ x 0
      invFun := fun b _ ↦ b
      left_inv := fun x ↦ funext fun i ↦ by fin_cases i; rfl
      right_inv := fun _ ↦ rfl }
  rw [← Equiv.sum_comp equiv.symm]
  simp [equiv, Bool.toNat]

/-- Martingale induction step for expectations on `Fin (n + 1) → Bool`: splitting off the
zeroth coordinate (`Fin.cons`). -/
theorem integral_bernoulliHomMeasure_fin_succ (n : ℕ) (p : unitInterval)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : (Fin (n + 1) → Bool) → E) :
    ∫ x, F x ∂bernoulliHomMeasure (Fin (n + 1)) p =
      ∫ y : Fin n → Bool,
        ((p : ℝ) • F (Fin.cons true y) + (1 - (p : ℝ)) • F (Fin.cons false y))
        ∂bernoulliHomMeasure (Fin n) p := by
  let ν : Measure Bool := bernoulliMeasure true false p
  have hpi : ∀ m : ℕ, bernoulliHomMeasure (Fin m) p = Measure.pi (fun _ : Fin m ↦ ν) := by
    intro m; rw [bernoulliHomMeasure_def, bernoulliProdMeasure_eq_pi]
  rw [hpi (n + 1), hpi n]
  rw [Measure.integral_pi_fin_succ_eq_integral_integral_finCons ν F Integrable.of_finite]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  exact integral_bernoulliMeasure true false p (fun a ↦ F (Fin.cons a y))

/-- Splitting expectation on `ι → Bool` along `S : Set ι` and `Sᶜ`. -/
theorem integral_bernoulliHomMeasure_split {ι : Type*} [Finite ι] (S : Set ι)
    (p : unitInterval) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : (ι → Bool) → E) :
    ∫ x, F x ∂bernoulliHomMeasure ι p =
      ∫ x₁ : S → Bool, (∫ x₂ : (Sᶜ : Set ι) → Bool, F (joinSetConfig S (x₁, x₂))
        ∂bernoulliHomMeasure (Sᶜ : Set ι) p) ∂bernoulliHomMeasure S p := by
  have hmp := measurePreserving_splitSetMeasurableEquiv (fun _ : ι ↦ p) S
  have hint : Integrable (fun z : (S → Bool) × ((Sᶜ : Set ι) → Bool) ↦ F (joinSetConfig S z))
      ((bernoulliHomMeasure S p).prod (bernoulliHomMeasure (Sᶜ : Set ι) p)) :=
    Integrable.of_finite
  have hsymm : ∀ x : ι → Bool,
      (splitSetMeasurableEquiv S).symm (splitSetMeasurableEquiv S x) = x :=
    (splitSetMeasurableEquiv S).left_inv
  have heq : ∫ x, F x ∂bernoulliHomMeasure ι p =
      ∫ z : (S → Bool) × ((Sᶜ : Set ι) → Bool), F (joinSetConfig S z)
        ∂((bernoulliHomMeasure S p).prod (bernoulliHomMeasure (Sᶜ : Set ι) p)) := by
    rw [bernoulliHomMeasure_def, bernoulliHomMeasure_def, bernoulliHomMeasure_def]
    calc ∫ x, F x ∂bernoulliProdMeasure (fun _ : ι ↦ p)
        = ∫ x, F ((splitSetMeasurableEquiv S).symm (splitSetMeasurableEquiv S x))
            ∂bernoulliProdMeasure (fun _ : ι ↦ p) := by
          congr 1 with x
          rw [hsymm x]
      _ = ∫ z, F ((splitSetMeasurableEquiv S).symm z)
            ∂((bernoulliProdMeasure (fun _ : S ↦ p)).prod
              (bernoulliProdMeasure (fun _ : (Sᶜ : Set ι) ↦ p))) :=
          hmp.integral_comp' (g := fun z ↦ F ((splitSetMeasurableEquiv S).symm z))
  rw [heq, integral_prod _ hint]

/-- Padding invariance: pulling a function back along an embedding `e : ι ↪ κ` preserves its
expectation under `bernoulliHomMeasure`. -/
theorem integral_bernoulliHomMeasure_pad {ι κ : Type*} [Finite ι] [Finite κ]
    (e : ι ↪ κ) (p : unitInterval) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : (ι → Bool) → E) :
    ∫ x : κ → Bool, ψ (fun i ↦ x (e i)) ∂bernoulliHomMeasure κ p =
      ∫ y : ι → Bool, ψ y ∂bernoulliHomMeasure ι p := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype κ := Fintype.ofFinite κ
  have hmp : MeasurePreserving (fun x : κ → Bool ↦ fun i ↦ x (e i))
      (bernoulliHomMeasure κ p) (bernoulliHomMeasure ι p) := by
    rw [bernoulliHomMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_eq_pi,
      bernoulliProdMeasure_eq_pi]
    exact TauCeti.measurePreserving_pi_comp_embedding _ e
  have hψ : Integrable ψ (bernoulliHomMeasure ι p) := Integrable.of_finite
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable]
  rw [hmp.map_eq]
  exact hψ.aestronglyMeasurable

/-- Reindexing invariance along an equivalence `e : ι ≃ κ`. -/
theorem integral_bernoulliHomMeasure_equiv {ι κ : Type*} [Finite ι] [Finite κ]
    (e : ι ≃ κ) (p : unitInterval) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : (ι → Bool) → E) :
    ∫ x : κ → Bool, ψ (fun i ↦ x (e i)) ∂bernoulliHomMeasure κ p =
      ∫ y : ι → Bool, ψ y ∂bernoulliHomMeasure ι p :=
  integral_bernoulliHomMeasure_pad e.toEmbedding p ψ

/-- If `φ` depends only on `∅`, its integral under `bernoulliHomMeasure` equals its constant
value. -/
theorem integral_bernoulliHomMeasure_of_dependsOnlyOn_empty {ι : Type*}
    (p : unitInterval) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {φ : (ι → Bool) → E} (hφ : DependsOnlyOn φ ∅) :
    ∫ x, φ x ∂bernoulliHomMeasure ι p = φ (fun _ ↦ false) := by
  have hconst : φ = fun _ ↦ φ (fun _ ↦ false) :=
    funext fun x ↦ hφ x (fun _ ↦ false) fun _ hj ↦ absurd hj (Set.notMem_empty _)
  rw [hconst, integral_const]
  simp

/-- Positivity of `∫ x, ‖Complex.exp (f x)‖ ∂bernoulliHomMeasure ι p` on any finite cube. -/
theorem integral_bernoulliHomMeasure_norm_cexp_pos {ι : Type*} [Finite ι]
    (p : unitInterval) (f : (ι → Bool) → ℂ) :
    0 < ∫ x, ‖Complex.exp (f x)‖ ∂bernoulliHomMeasure ι p := by
  classical
  let _ : Fintype (ι → Bool) := Fintype.ofFinite (ι → Bool)
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun x : ι → Bool ↦ ‖Complex.exp (f x)‖)
  have hm : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun x _ ↦
    norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hle : ∫ _ : ι → Bool, m ∂bernoulliHomMeasure ι p ≤
      ∫ x, ‖Complex.exp (f x)‖ ∂bernoulliHomMeasure ι p :=
    integral_mono_of_nonneg (ae_of_all _ fun _ ↦ hm.le) Integrable.of_finite
      (ae_of_all _ fun x ↦ Finset.inf'_le _ (Finset.mem_univ x))
  have hm_int : ∫ _ : ι → Bool, m ∂bernoulliHomMeasure ι p = m := by simp
  linarith

end BernoulliExpectations

section RelativeError

/-- Two complex numbers `z₁, z₂` approximate each other within relative error `ε` when
`z₁ = exp w₁`, `z₂ = exp w₂` for some `w₁, w₂ : ℂ` with `‖w₁ - w₂‖ ≤ ε` (Section 1.5). -/
def ApproxWithinRelError (ε : ℝ) (z₁ z₂ : ℂ) : Prop :=
  ∃ w₁ w₂ : ℂ, Complex.exp w₁ = z₁ ∧ Complex.exp w₂ = z₂ ∧ ‖w₁ - w₂‖ ≤ ε

theorem approxWithinRelError_def (ε : ℝ) (z₁ z₂ : ℂ) :
    ApproxWithinRelError ε z₁ z₂ =
      (∃ w₁ w₂ : ℂ, Complex.exp w₁ = z₁ ∧ Complex.exp w₂ = z₂ ∧ ‖w₁ - w₂‖ ≤ ε) := by
  rfl

@[grind =]
theorem approxWithinRelError_iff {ε : ℝ} {z₁ z₂ : ℂ} :
    ApproxWithinRelError ε z₁ z₂ ↔
      ∃ w₁ w₂ : ℂ, Complex.exp w₁ = z₁ ∧ Complex.exp w₂ = z₂ ∧ ‖w₁ - w₂‖ ≤ ε := by
  rfl

theorem ApproxWithinRelError.ne_zero_left {ε : ℝ} {z₁ z₂ : ℂ}
    (h : ApproxWithinRelError ε z₁ z₂) : z₁ ≠ 0 := by
  rcases h with ⟨w₁, -, rfl, -, -⟩
  exact Complex.exp_ne_zero w₁

theorem ApproxWithinRelError.ne_zero_right {ε : ℝ} {z₁ z₂ : ℂ}
    (h : ApproxWithinRelError ε z₁ z₂) : z₂ ≠ 0 := by
  rcases h with ⟨_, w₂, -, rfl, -⟩
  exact Complex.exp_ne_zero w₂

end RelativeError

end Papers.arxiv_2608_03687
