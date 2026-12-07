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

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Papers.arxiv_2608_03687.Defs

import Mathlib.Algebra.BigOperators.Fin
import Papers.arxiv_2608_03687.CubeLogInduction
import Papers.arxiv_2608_03687.PhaseLowerBound

/-!
# Zero-Free Regions for Partition Functions on Biased Boolean Cubes (Sections 4 and 5)

Inductive perturbation claims and main zero-free region theorems for partition functions
$\mathbb{E} \exp(\sum_i \phi_i)$ on biased Boolean cubes $\{0, 1\}^\iota$ under the
homogeneous Bernoulli product measure `ProbabilityTheory.bernoulliHomMeasure`, proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_03687.claim_4_1`: inductive perturbation bound in the sub-Gaussian
  regime ($r p \ge 12$, coordinate influence sum $\le \frac{1}{10\sqrt{r p}}$), yielding
  nonvanishing and a ratio $e^\alpha$ with $\|\alpha\| \le 2\tau$.
* `Papers.arxiv_2608_03687.theorem_1_2`,
  `Papers.arxiv_2608_03687.theorem_1_2_fin`,
  `Papers.arxiv_2608_03687.theorem_1_2_of_hasMinimalCoordSupport`: zero-freeness in the
  sub-Gaussian regime (polymorphic, `Fin n`, and minimal-support forms).
* `Papers.arxiv_2608_03687.claim_5_1`: inductive perturbation bound in the sparse-field
  regime ($p = e^{-6 L} / r$, coordinate influence sum $\le \frac{1}{5} L$), yielding
  nonvanishing and a ratio $e^\alpha$ with $\|\alpha\| \le 5\tau$.
* `Papers.arxiv_2608_03687.theorem_1_3`,
  `Papers.arxiv_2608_03687.theorem_1_3_fin`,
  `Papers.arxiv_2608_03687.theorem_1_3_of_hasMinimalCoordSupport`: zero-freeness in the
  sparse-field regime (polymorphic, `Fin n`, and minimal-support forms).

## Source correspondence

* `fields.tex` (`\proclaim{(1.2) Theorem}`,
  `\proclaim{(1.3) Theorem}`, `\head 4. Proof of Theorem 1.2`, `(4.1)–(4.3)`,
  `\head 5. Proof of Theorem 1.3`, `(5.1)`), `arXiv:2608.03687v2`.

## Formalization Notes

* In Section `(4.3)` (`fields.tex:549-552`), the paper claims that $\Psi(y)$ in `(4.3.4)` is
  affine in each coordinate $\eta_j$ and deduces $|\Im \psi(x') - \Im \psi(x'')| < \pi$ along
  each edge; in fact $\Psi(y)$ is an expectation of exponentials of multilinear functions (not
  affine in $\eta_j$), and in Section 5 when $L$ is large the imaginary part of $\psi$ can jump
  by more than $\pi$ across a single edge. Our proof replaces that argument with micro-step edge
  subdivision (`boolCubeLog_norm_sub_le`), establishing the Lipschitz bound unconditionally.
* In `(5.1) Claim` (`fields.tex:580`), the paper writes "1-Lipschitz" for $\widehat{\phi}_m$
  where "$L_m$-Lipschitz" is intended (as in `(4.1) Claim` and required when $L \ne 5$). We
  formalize `claim_5_1` with `IsHammingLipschitz (L_fn (Fin.last m)) φHat`.
-/

public section

namespace Papers.arxiv_2608_03687

open MeasureTheory ProbabilityTheory
open scoped BigOperators

section PaddingAndStep

/-- Sparse-field phase-coherence lower bound on `ι → Bool` when `Fintype.card ι ≤ r` and
`p * r ≤ exp (-6 * L)`, obtained by padding `ι` into `Fin r`. -/
private lemma one_fifth_mul_integral_norm_cexp_le_norm_integral_cexp_of_card_le
    {ι : Type*} [Fintype ι] {r : ℕ} {L p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1)
    (hcard : Fintype.card ι ≤ r) (hpr : p * (r : ℝ) ≤ Real.exp (-6 * L))
    {f : (ι → Bool) → ℂ} (hf : IsHammingLipschitz L f) :
    (1 / 5 : ℝ) * ∫ x, ‖Complex.exp (f x)‖ ∂bernoulliHomMeasure ι (probParam hp hpq hsum) ≤
      ‖∫ x, Complex.exp (f x) ∂bernoulliHomMeasure ι (probParam hp hpq hsum)‖ := by
  let pI : unitInterval := probParam hp hpq hsum
  let eCast : Fin (Fintype.card ι) ↪ Fin r :=
    ⟨Fin.castLE hcard, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  let e : ι ↪ Fin r := (Fintype.equivFin ι).toEmbedding.trans eCast
  let F : (Fin r → Bool) → ℂ := fun x ↦ f (fun i ↦ x (e i))
  have hF_lip : IsHammingLipschitz L F := hf.comp_embedding e
  have hbound :=
    one_fifth_mul_integral_norm_cexp_le_norm_integral_cexp_of_mul_le_fin hp hpq hsum hF_lip hpr
  have hnum : ∫ x : Fin r → Bool, Complex.exp (F x) ∂bernoulliHomMeasure (Fin r) pI =
      ∫ y : ι → Bool, Complex.exp (f y) ∂bernoulliHomMeasure ι pI :=
    integral_bernoulliHomMeasure_pad e pI (fun y ↦ Complex.exp (f y))
  have hden : ∫ x : Fin r → Bool, ‖Complex.exp (F x)‖ ∂bernoulliHomMeasure (Fin r) pI =
      ∫ y : ι → Bool, ‖Complex.exp (f y)‖ ∂bernoulliHomMeasure ι pI :=
    integral_bernoulliHomMeasure_pad e pI (fun y ↦ ‖Complex.exp (f y)‖)
  rwa [hnum, hden] at hbound

/-- Single inductive perturbation step on a coordinate support `J₀ : Finset ι`: reduces the ratio
between `exp (φ_m + g)` and `exp (φHat + g)` to a linear homotopy on `J₀ → Bool` using a
consistent conditional logarithm `ψ` and the phase-coherence lower bound. -/
private lemma homotopy_on_support_step.{u} {ι : Type u} [Fintype ι]
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1)
    {r : ℕ} {c B τ : ℝ} (hc : 0 < c) (hB : 0 ≤ B) (hτ : 0 ≤ τ)
    (hphase_bound : ∀ {κ : Type u} [Fintype κ], Fintype.card κ ≤ r →
      ∀ {f : (κ → Bool) → ℂ}, IsHammingLipschitz ((1 / c) * B) f →
        c * ∫ x, ‖Complex.exp (f x)‖ ∂bernoulliHomMeasure κ (probParam hp hpq hsum) ≤
          ‖∫ x, Complex.exp (f x) ∂bernoulliHomMeasure κ (probParam hp hpq hsum)‖)
    {φ_m φHat g : (ι → Bool) → ℂ} {L_m : ℝ}
    (hφ_lip : IsHammingLipschitz L_m φ_m) (hφHat_lip : IsHammingLipschitz L_m φHat)
    {J₀ : Finset ι} (hJ₀_card : J₀.card ≤ r)
    (hφ_dep : DependsOnlyOn φ_m (J₀ : Set ι)) (hφHat_dep : DependsOnlyOn φHat (J₀ : Set ι))
    (hdiff : ∀ x : ι → Bool, ‖φHat x - φ_m x‖ ≤ τ)
    {ψ : (↥(J₀ : Set ι) → Bool) → ℂ}
    (hψ_exp : ∀ x₁ : ↥(J₀ : Set ι) → Bool, Complex.exp (ψ x₁) =
      ∫ x₂ : (↥((J₀ : Set ι)ᶜ) → Bool),
        Complex.exp (g (joinSetConfig (J₀ : Set ι) (x₁, x₂)))
        ∂bernoulliHomMeasure ↥((J₀ : Set ι)ᶜ) (probParam hp hpq hsum))
    (hψ_bound : ∀ (x : ↥(J₀ : Set ι) → Bool) (k : ↥(J₀ : Set ι)),
      L_m + ‖ψ (setCoord x k true) - ψ x‖ ≤ (1 / c) * B) :
    ∫ x, Complex.exp (φ_m x + g x) ∂bernoulliHomMeasure ι (probParam hp hpq hsum) ≠ 0 ∧
      ∫ x, Complex.exp (φHat x + g x) ∂bernoulliHomMeasure ι (probParam hp hpq hsum) ≠ 0 ∧
      ∃ α : ℂ, ‖α‖ ≤ (1 / c) * τ ∧
        (∫ x, Complex.exp (φHat x + g x) ∂bernoulliHomMeasure ι (probParam hp hpq hsum)) /
          (∫ x, Complex.exp (φ_m x + g x) ∂bernoulliHomMeasure ι (probParam hp hpq hsum)) =
            Complex.exp α := by
  classical
  let pI : unitInterval := probParam hp hpq hsum
  let J_set : Set ι := (J₀ : Set ι)
  let _ : Fintype J_set := Fintype.ofFinite J_set
  let φ₁ : (J_set → Bool) → ℂ := projSetFun J_set φ_m
  let φ₂ : (J_set → Bool) → ℂ := projSetFun J_set φHat
  have hcard_J : Fintype.card J_set ≤ r := by
    rw [show Fintype.card J_set = J₀.card from Fintype.card_coe J₀]
    exact hJ₀_card
  have hfac₁ : ∫ x, Complex.exp (φ_m x + g x) ∂bernoulliHomMeasure ι pI =
      ∫ x₁ : J_set → Bool, Complex.exp (φ₁ x₁ + ψ x₁) ∂bernoulliHomMeasure J_set pI :=
    integral_bernoulliHomMeasure_exp_add_cond J_set pI hφ_dep hψ_exp
  have hfac₂ : ∫ x, Complex.exp (φHat x + g x) ∂bernoulliHomMeasure ι pI =
      ∫ x₁ : J_set → Bool, Complex.exp (φ₂ x₁ + ψ x₁) ∂bernoulliHomMeasure J_set pI :=
    integral_bernoulliHomMeasure_exp_add_cond J_set pI hφHat_dep hψ_exp
  have hhom := homotopy_exp_ratio pI hc hτ (norm_projSetFun_sub_le J_set hdiff) fun s hs ↦ by
    refine hphase_bound hcard_J ?_
    rw [isHammingLipschitz_iff_setCoord]
    refine ⟨mul_nonneg (one_div_nonneg.mpr hc.le) hB, fun x k ↦ ?_⟩
    have hmid_lip : IsHammingLipschitz (L_m + 0) (homotopyField φ₁ φ₂ (fun _ ↦ 0) s) :=
      isHammingLipschitz_homotopyField (isHammingLipschitz_projSetFun hφ_lip J_set)
        (isHammingLipschitz_projSetFun hφHat_lip J_set) (isHammingLipschitz_const 0) hs
    have hmid_step : ‖homotopyField φ₁ φ₂ (fun _ ↦ 0) s (setCoord x k true) -
        homotopyField φ₁ φ₂ (fun _ ↦ 0) s x‖ ≤ L_m := by
      have h := (isHammingLipschitz_iff_setCoord.mp hmid_lip).2 x k
      rwa [add_zero] at h
    have hsplit : homotopyField φ₁ φ₂ ψ s (setCoord x k true) - homotopyField φ₁ φ₂ ψ s x =
        (homotopyField φ₁ φ₂ (fun _ ↦ 0) s (setCoord x k true) -
          homotopyField φ₁ φ₂ (fun _ ↦ 0) s x) +
        (ψ (setCoord x k true) - ψ x) := by
      simp only [homotopyField_apply, add_zero]
      ring
    calc ‖homotopyField φ₁ φ₂ ψ s (setCoord x k true) - homotopyField φ₁ φ₂ ψ s x‖
        ≤ ‖homotopyField φ₁ φ₂ (fun _ ↦ 0) s (setCoord x k true) -
            homotopyField φ₁ φ₂ (fun _ ↦ 0) s x‖ + ‖ψ (setCoord x k true) - ψ x‖ := by
          rw [hsplit]
          exact norm_add_le _ _
      _ ≤ L_m + ‖ψ (setCoord x k true) - ψ x‖ := add_le_add hmid_step le_rfl
      _ ≤ (1 / c) * B := hψ_bound x k
  rcases hhom with ⟨hne₁, hne₂, α, hα, hdiv⟩
  rw [← hfac₁] at hne₁
  rw [← hfac₂] at hne₂
  rw [← hfac₁, ← hfac₂] at hdiv
  exact ⟨hne₁, hne₂, α, hα.trans_eq (by ring), hdiv⟩

end PaddingAndStep

section InductiveEngine

/-- Filter-sum identity permuting a `Fin (k + 1)` family via `Fin.snoc (i₀.succAbove) i₀`. -/
private lemma sum_filter_snoc_succAbove {k : ℕ} (i₀ : Fin (k + 1)) (P : Fin (k + 1) → Prop)
    [DecidablePred P] (w : Fin (k + 1) → ℝ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦
        P (Fin.snoc (α := fun _ ↦ Fin (k + 1)) (fun r : Fin k ↦ i₀.succAbove r) i₀ j)),
      Fin.snoc (α := fun _ ↦ ℝ) (fun r : Fin k ↦ w (i₀.succAbove r)) (w i₀) j =
      ∑ idx ∈ Finset.univ.filter P, w idx := by
  classical
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc]
  have hcast : ∑ r : Fin k,
      (if P (Fin.snoc (α := fun _ ↦ Fin (k + 1)) (fun r : Fin k ↦ i₀.succAbove r) i₀ r.castSucc)
        then Fin.snoc (α := fun _ ↦ ℝ) (fun r : Fin k ↦ w (i₀.succAbove r)) (w i₀) r.castSucc
        else 0) =
      ∑ r : Fin k, (if P (i₀.succAbove r) then w (i₀.succAbove r) else 0) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Fin.snoc_castSucc]
  have hlast :
      (if P (Fin.snoc (α := fun _ ↦ Fin (k + 1))
          (fun r : Fin k ↦ i₀.succAbove r) i₀ (Fin.last k)) then
        Fin.snoc (α := fun _ ↦ ℝ) (fun r : Fin k ↦ w (i₀.succAbove r)) (w i₀) (Fin.last k)
      else 0) =
      if P i₀ then w i₀ else 0 := by
    simp only [Fin.snoc_last]
  rw [hcast, hlast, add_comm, ← Fin.sum_univ_succAbove (fun idx ↦ if P idx then w idx else 0) i₀]

/-- Unified inductive perturbation engine for both the sub-Gaussian regime (`c = 1 / 2`,
`B = 1 / (10 √(r p))`) and the sparse-field regime (`c = 1 / 5`, `B = L / 5`). -/
private lemma inductive_perturbation_aux.{u} {r : ℕ} {p q c B : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1) (hc : 0 < c) (hc1 : c ≤ 1) (hB : 0 ≤ B)
    (hphase_bound : ∀ {κ : Type u} [Fintype κ], Fintype.card κ ≤ r →
      ∀ {f : (κ → Bool) → ℂ}, IsHammingLipschitz ((1 / c) * B) f →
        c * ∫ x, ‖Complex.exp (f x)‖ ∂bernoulliHomMeasure κ (probParam hp hpq hsum) ≤
          ‖∫ x, Complex.exp (f x) ∂bernoulliHomMeasure κ (probParam hp hpq hsum)‖)
    (m' : ℕ) :
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
      {φ : Fin (m' + 1) → (ι → Bool) → ℂ} {L : Fin (m' + 1) → ℝ} {J : Fin (m' + 1) → Finset ι}
      {φHat : (ι → Bool) → ℂ} {τ : ℝ}, 0 ≤ τ →
      (∀ i, IsHammingLipschitz (L i) (φ i)) →
      (∀ i, DependsOnlyOn (φ i) (J i : Set ι)) →
      (∀ i, (J i).card ≤ r) →
      (∀ j : ι, ∑ i ∈ Finset.univ.filter (fun i : Fin (m' + 1) ↦ j ∈ J i), L i ≤ B) →
      IsHammingLipschitz (L (Fin.last m')) φHat →
      DependsOnlyOn φHat (J (Fin.last m') : Set ι) →
      (∀ x : ι → Bool, ‖φHat x - φ (Fin.last m') x‖ ≤ τ) →
      ∫ x, Complex.exp (φ (Fin.last m') x + ∑ i : Fin m', φ i.castSucc x)
          ∂bernoulliHomMeasure ι (probParam hp hpq hsum) ≠ 0 ∧
        ∫ x, Complex.exp (φHat x + ∑ i : Fin m', φ i.castSucc x)
          ∂bernoulliHomMeasure ι (probParam hp hpq hsum) ≠ 0 ∧
        ∃ α : ℂ, ‖α‖ ≤ (1 / c) * τ ∧
          (∫ x, Complex.exp (φHat x + ∑ i : Fin m', φ i.castSucc x)
              ∂bernoulliHomMeasure ι (probParam hp hpq hsum)) /
            (∫ x, Complex.exp (φ (Fin.last m') x + ∑ i : Fin m', φ i.castSucc x)
              ∂bernoulliHomMeasure ι (probParam hp hpq hsum)) = Complex.exp α := by
  induction m' with
  | zero =>
    intro ι _ _ φ L J φHat τ hτ hφ_lip hφ_dep hJ_card hinf hφHat_lip hφHat_dep hdiff
    let pI : unitInterval := probParam hp hpq hsum
    let J₀ : Finset ι := J (Fin.last 0)
    let J_set : Set ι := (J₀ : Set ι)
    have h1_le_inv_c : 1 ≤ 1 / c := (one_le_div hc).mpr hc1
    simpa only [Finset.univ_eq_empty, Finset.sum_empty] using
      homotopy_on_support_step hp hpq hsum hc hB hτ hphase_bound
        (hφ_lip (Fin.last 0)) hφHat_lip (hJ_card (Fin.last 0))
        (hφ_dep (Fin.last 0)) hφHat_dep hdiff (g := fun _ ↦ 0)
        (ψ := fun _ : J_set → Bool ↦ 0)
        (fun _ ↦ by
          simp only [Complex.exp_zero, integral_const, probReal_univ, one_smul])
        (fun _ k ↦ by
          have hk : (k : ι) ∈ J (Fin.last 0) := k.2
          have hL_le : L (Fin.last 0) ≤ B := by
            have hfilt : Finset.univ.filter (fun i : Fin 1 ↦ (k : ι) ∈ J i) = {Fin.last 0} := by
              ext i
              fin_cases i
              simp
            have hinfk := hinf (k : ι)
            rwa [hfilt, Finset.sum_singleton] at hinfk
          rw [sub_self, norm_zero, add_zero]
          exact hL_le.trans (le_mul_of_one_le_left hB h1_le_inv_c))
  | succ k ih =>
    intro ι _ _ φ L J φHat τ hτ hφ_lip hφ_dep hJ_card hinf hφHat_lip hφHat_dep hdiff
    classical
    let pI : unitInterval := probParam hp hpq hsum
    let J₀ : Finset ι := J (Fin.last (k + 1))
    let J_set : Set ι := (J₀ : Set ι)
    let _ : Fintype J_set := Fintype.ofFinite J_set
    let _ : Fintype (J_setᶜ : Set ι) := Fintype.ofFinite (J_setᶜ : Set ι)
    let φ_sub : Fin (k + 1) → (ι → Bool) → ℂ := fun i ↦ φ i.castSucc
    let L_sub : Fin (k + 1) → ℝ := fun i ↦ L i.castSucc
    let J_sub : Fin (k + 1) → Finset ι := fun i ↦ J i.castSucc
    let K_of : Fin (k + 1) → Finset (J_setᶜ : Set ι) :=
      fun i ↦ Finset.univ.filter (fun u : (J_setᶜ : Set ι) ↦ (u : ι) ∈ J_sub i)
    have hK_coe : ∀ i : Fin (k + 1),
        (K_of i : Set (J_setᶜ : Set ι)) = Subtype.val ⁻¹' (J_sub i : Set ι) := by
      intro i
      ext u
      simp [K_of]
    have hK_card : ∀ i : Fin (k + 1), (K_of i).card ≤ r := by
      intro i
      have hle : (K_of i).card ≤ (J_sub i).card := by
        refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h ↦ Subtype.ext h)
        intro u hu
        exact (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
      exact hle.trans (hJ_card i.castSucc)
    have hK_inf : ∀ u : (J_setᶜ : Set ι),
        ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ u ∈ K_of i), L_sub i ≤ B := by
      intro u
      have hle_full :
          ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ u ∈ K_of i), L_sub i ≤
            ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 2) ↦ (u : ι) ∈ J i), L i := by
        rw [Finset.sum_filter, Finset.sum_filter]
        have hsplit : (∑ i : Fin (k + 2), if (u : ι) ∈ J i then L i else 0) =
            (∑ i : Fin (k + 1), if (u : ι) ∈ J i.castSucc then L i.castSucc else 0) +
              (if (u : ι) ∈ J (Fin.last (k + 1)) then L (Fin.last (k + 1)) else 0) :=
          Fin.sum_univ_castSucc _
        have hleft : ∑ i : Fin (k + 1), (if u ∈ K_of i then L_sub i else 0) =
            ∑ i : Fin (k + 1), (if (u : ι) ∈ J i.castSucc then L i.castSucc else 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hiff : u ∈ K_of i ↔ (u : ι) ∈ J i.castSucc := by simp [K_of, J_sub]
          simp [hiff, L_sub]
        have hright : 0 ≤
            (if (u : ι) ∈ J (Fin.last (k + 1)) then L (Fin.last (k + 1)) else 0) := by
          split_ifs
          · exact (hφ_lip (Fin.last (k + 1))).nonneg
          · exact le_rfl
        linarith
      exact hle_full.trans (hinf (u : ι))
    let Ψ : (J_set → ℝ) → ℂ := condCubePartition J_set pI φ_sub
    have hΨ_cont : ContinuousOn Ψ (Set.pi Set.univ (fun _ : J_set ↦ Set.Icc (0 : ℝ) 1)) :=
      (continuous_condCubePartition J_set pI φ_sub).continuousOn
    have hΨ_ne : ∀ y ∈ Set.pi Set.univ (fun _ : J_set ↦ Set.Icc (0 : ℝ) 1), Ψ y ≠ 0 := by
      intro y hy
      let ψ_y : Fin (k + 1) → ((J_setᶜ : Set ι) → Bool) → ℂ :=
        fun i ↦ condCubeExt J_set (φ_sub i) y
      have hcall := ih (ι := (J_setᶜ : Set ι)) (φ := ψ_y) (L := L_sub) (J := K_of)
        (φHat := ψ_y (Fin.last k)) (τ := 0) le_rfl
        (fun i ↦ isHammingLipschitz_condCubeExt (hφ_lip i.castSucc) J_set hy)
        (fun i ↦ by rw [hK_coe i]; exact dependsOnlyOn_condCubeExt (hφ_dep i.castSucc) J_set y)
        hK_card hK_inf
        (isHammingLipschitz_condCubeExt (hφ_lip (Fin.last k).castSucc) J_set hy)
        (by
          rw [hK_coe (Fin.last k)]
          exact dependsOnlyOn_condCubeExt (hφ_dep (Fin.last k).castSucc) J_set y)
        (fun z ↦ by simp)
      have hPsi_eq : Ψ y = ∫ z : (J_setᶜ : Set ι) → Bool,
          Complex.exp (ψ_y (Fin.last k) z + ∑ i : Fin k, ψ_y i.castSucc z)
          ∂bernoulliHomMeasure (J_setᶜ : Set ι) pI := by
        dsimp only [Ψ]
        rw [condCubePartition_apply]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
        dsimp only [ψ_y]
        rw [Fin.sum_univ_castSucc, add_comm]
      rw [hPsi_eq]
      exact hcall.1
    have hΨ_edge : ∀ (x : J_set → Bool) (k_J : J_set) {s t : ℝ},
        s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 → s ≤ t →
        ∃ α : ℂ, ‖α‖ ≤
          ((1 / c) * ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ (k_J : ι) ∈ J_sub i),
            L_sub i) * (t - s) ∧
          Ψ (cubeEdgePath x (setCoord x k_J true) t) /
            Ψ (cubeEdgePath x (setCoord x k_J true) s) = Complex.exp α := by
      intro x k_J s t hs ht hst
      let x' : J_set → Bool := setCoord x k_J true
      let γ : ℝ → J_set → ℝ := cubeEdgePath x x'
      have hoff_coord : ∀ j : J_set, j ≠ k_J → x' j = x j :=
        fun j hj ↦ setCoord_of_ne x true hj
      let φ₀ : Fin (k + 1) → ((J_setᶜ : Set ι) → Bool) → ℂ :=
        fun i ↦ condCubeExt J_set (φ_sub i) (γ s)
      let φ₁ : Fin (k + 1) → ((J_setᶜ : Set ι) → Bool) → ℂ :=
        fun i ↦ condCubeExt J_set (φ_sub i) (γ t)
      let E : (Fin (k + 1) → ((J_setᶜ : Set ι) → Bool) → ℂ) → ℂ :=
        fun F ↦ ∫ z : (J_setᶜ : Set ι) → Bool, Complex.exp (∑ i : Fin (k + 1), F i z)
          ∂bernoulliHomMeasure (J_setᶜ : Set ι) pI
      let S : Finset (Fin (k + 1)) :=
        Finset.univ.filter (fun i : Fin (k + 1) ↦ (k_J : ι) ∈ J_sub i)
      let B_step : Fin (k + 1) → ℝ := fun i ↦ ((1 / c) * L_sub i) * (t - s)
      have hE0_eq : E φ₀ = Ψ (γ s) := (condCubePartition_apply J_set pI φ_sub (γ s)).symm
      have hE1_eq : E φ₁ = Ψ (γ t) := (condCubePartition_apply J_set pI φ_sub (γ t)).symm
      have hE0 : E φ₀ ≠ 0 := by
        rw [hE0_eq]
        exact hΨ_ne (γ s) (cubeEdgePath_mem_Icc x x' hs)
      have hoff : ∀ i : Fin (k + 1), i ∉ S → φ₀ i = φ₁ i := by
        intro i hi
        have hk_notMem : (k_J : ι) ∉ (J_sub i : Set ι) := by
          intro hmem
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem⟩)
        exact condCubeExt_cubeEdgePath_eq_of_notMem J_set (hφ_dep i.castSucc) hoff_coord
          hk_notMem s t
      have hstep : ∀ i ∈ S, ∃ α : ℂ, ‖α‖ ≤ B_step i ∧
          E (hybridFamily φ₀ φ₁ ((i : ℕ) + 1)) / E (hybridFamily φ₀ φ₁ (i : ℕ)) =
            Complex.exp α := by
        intro i₀ _
        let rest : Fin k → ((J_setᶜ : Set ι) → Bool) → ℂ := hybridRest φ₀ φ₁ i₀
        let Φ : Fin (k + 1) → ((J_setᶜ : Set ι) → Bool) → ℂ := Fin.snoc rest (φ₀ i₀)
        let L_snoc : Fin (k + 1) → ℝ :=
          Fin.snoc (fun r : Fin k ↦ L_sub (i₀.succAbove r)) (L_sub i₀)
        let K_snoc : Fin (k + 1) → Finset (J_setᶜ : Set ι) :=
          Fin.snoc (fun r : Fin k ↦ K_of (i₀.succAbove r)) (K_of i₀)
        have hγs_mem := cubeEdgePath_mem_Icc x x' hs
        have hγt_mem := cubeEdgePath_mem_Icc x x' ht
        have hφ₀_lip : ∀ idx : Fin (k + 1), IsHammingLipschitz (L_sub idx) (φ₀ idx) :=
          fun idx ↦ isHammingLipschitz_condCubeExt (hφ_lip idx.castSucc) J_set hγs_mem
        have hφ₁_lip : ∀ idx : Fin (k + 1), IsHammingLipschitz (L_sub idx) (φ₁ idx) :=
          fun idx ↦ isHammingLipschitz_condCubeExt (hφ_lip idx.castSucc) J_set hγt_mem
        have hφ₀_dep : ∀ idx : Fin (k + 1), DependsOnlyOn (φ₀ idx) (K_of idx : Set _) :=
          fun idx ↦ by
            rw [hK_coe idx]; exact dependsOnlyOn_condCubeExt (hφ_dep idx.castSucc) J_set (γ s)
        have hφ₁_dep : ∀ idx : Fin (k + 1), DependsOnlyOn (φ₁ idx) (K_of idx : Set _) :=
          fun idx ↦ by
            rw [hK_coe idx]; exact dependsOnlyOn_condCubeExt (hφ_dep idx.castSucc) J_set (γ t)
        have hτ_snoc : 0 ≤ L_sub i₀ * (t - s) :=
          mul_nonneg (hφ_lip i₀.castSucc).nonneg (sub_nonneg.mpr hst)
        have hcall := ih (ι := (J_setᶜ : Set ι)) (φ := Φ) (L := L_snoc) (J := K_snoc)
          (φHat := φ₁ i₀) (τ := L_sub i₀ * (t - s)) hτ_snoc
          (Fin.lastCases (by simpa [Φ, L_snoc] using hφ₀_lip i₀)
            (fun r ↦ by
              simpa [Φ, L_snoc, rest] using
                isHammingLipschitz_hybridRest i₀ r (hφ₀_lip _) (hφ₁_lip _)))
          (Fin.lastCases (by simpa [Φ, K_snoc] using hφ₀_dep i₀)
            (fun r ↦ by
              have hdep := dependsOnlyOn_hybridRest (K := fun idx ↦ (K_of idx : Set _))
                (φ₀ := φ₀) (φ₁ := φ₁) i₀ r
                (hφ₀_dep (i₀.succAbove r)) (hφ₁_dep (i₀.succAbove r))
              simpa [Φ, K_snoc, rest] using hdep))
          (Fin.lastCases (by simpa [K_snoc] using hK_card i₀)
            (fun r ↦ by simpa [K_snoc] using hK_card (i₀.succAbove r)))
          (fun u ↦ by
            have hK_eq : K_snoc = fun j ↦
                K_of (Fin.snoc (α := fun _ ↦ Fin (k + 1))
                  (fun r : Fin k ↦ i₀.succAbove r) i₀ j) := by
              ext j : 1
              refine Fin.lastCases ?_ (fun r ↦ ?_) j <;> simp [K_snoc]
            have hL_eq : L_snoc =
                Fin.snoc (fun r : Fin k ↦ L_sub (i₀.succAbove r)) (L_sub i₀) := rfl
            rw [hK_eq, hL_eq, sum_filter_snoc_succAbove i₀ (fun idx ↦ u ∈ K_of idx) L_sub]
            exact hK_inf u)
          (by simpa [L_snoc] using hφ₁_lip i₀)
          (by simpa [K_snoc] using hφ₁_dep i₀)
          (fun z ↦ by
            simp only [Φ, Fin.snoc_last]
            have hsub :=
              norm_condCubeExt_cubeEdgePath_sub_le J_set (hφ_lip i₀.castSucc) hoff_coord t s z
            rwa [abs_of_nonneg (sub_nonneg.mpr hst), mul_comm] at hsub)
        obtain ⟨-, -, α, hα, hdiv⟩ := hcall
        have hsum0 : ∀ z : (J_setᶜ : Set ι) → Bool,
            Φ (Fin.last k) z + ∑ r : Fin k, Φ r.castSucc z =
              ∑ j : Fin (k + 1), hybridFamily φ₀ φ₁ (i₀ : ℕ) j z := by
          intro z
          simp only [Φ, Fin.snoc_last, Fin.snoc_castSucc, rest]
          exact (sum_hybridFamily_eq_add_hybridRest φ₀ φ₁ i₀ z).symm
        have hsum1 : ∀ z : (J_setᶜ : Set ι) → Bool,
            φ₁ i₀ z + ∑ r : Fin k, Φ r.castSucc z =
              ∑ j : Fin (k + 1), hybridFamily φ₀ φ₁ ((i₀ : ℕ) + 1) j z := by
          intro z
          simp only [Φ, Fin.snoc_castSucc, rest]
          exact (sum_hybridFamily_succ_eq_add_hybridRest φ₀ φ₁ i₀ z).symm
        simp_rw [hsum0, hsum1] at hdiv
        refine ⟨α, ?_, hdiv⟩
        simpa only [B_step, mul_assoc] using hα
      obtain ⟨-, α, hα, hdiv⟩ := hybridFamily_exp_ratio E S B_step hE0 hoff hstep
      refine ⟨α, ?_, ?_⟩
      · calc ‖α‖ ≤ ∑ i ∈ S, B_step i := hα
          _ = ((1 / c) * ∑ i ∈ S, L_sub i) * (t - s) := by
            simp only [B_step, ← Finset.sum_mul, ← Finset.mul_sum]
      · rw [← hE1_eq, ← hE0_eq]
        exact hdiv
    have hψ_edge_bound : ∀ (x : J_set → Bool) (k_J : J_set),
        ‖boolCubeLog Ψ (setCoord x k_J true) - boolCubeLog Ψ x‖ ≤
          (1 / c) * ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ (k_J : ι) ∈ J_sub i),
            L_sub i := fun x k_J ↦
      boolCubeLog_norm_sub_le hΨ_cont hΨ_ne (fun hs ht hst ↦ hΨ_edge x k_J hs ht hst)
    have hstep_final := homotopy_on_support_step hp hpq hsum hc hB hτ hphase_bound
      (hφ_lip (Fin.last (k + 1))) hφHat_lip (J₀ := J₀) (hJ_card (Fin.last (k + 1)))
      (hφ_dep (Fin.last (k + 1))) hφHat_dep hdiff (g := fun x ↦ ∑ i : Fin (k + 1), φ_sub i x)
      (ψ := boolCubeLog Ψ)
      (fun x₁ ↦ (exp_boolCubeLog hΨ_cont hΨ_ne x₁).trans (condCubePartition_boolToCube _ _ _ x₁))
      (fun (x : J_set → Bool) (k_J : J_set) ↦ by
        have h1_le_inv_c : 1 ≤ 1 / c := (one_le_div hc).mpr hc1
        have hLm_le : L (Fin.last (k + 1)) ≤ (1 / c) * L (Fin.last (k + 1)) :=
          le_mul_of_one_le_left (hφ_lip (Fin.last (k + 1))).nonneg h1_le_inv_c
        have hkJ : (k_J : ι) ∈ J (Fin.last (k + 1)) := k_J.2
        have hsum_eq :
            L (Fin.last (k + 1)) +
              ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ (k_J : ι) ∈ J_sub i), L_sub i =
              ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 2) ↦ (k_J : ι) ∈ J i), L i := by
          rw [Finset.sum_filter, Finset.sum_filter]
          have hsplit : (∑ i : Fin (k + 2), if (k_J : ι) ∈ J i then L i else 0) =
              (∑ i : Fin (k + 1), if (k_J : ι) ∈ J i.castSucc then L i.castSucc else 0) +
                (if (k_J : ι) ∈ J (Fin.last (k + 1)) then L (Fin.last (k + 1)) else 0) :=
            Fin.sum_univ_castSucc _
          simp only [hkJ, ↓reduceIte] at hsplit
          simp only [J_sub, L_sub]
          linarith
        calc L (Fin.last (k + 1)) + ‖boolCubeLog Ψ (setCoord x k_J true) - boolCubeLog Ψ x‖
            ≤ (1 / c) * L (Fin.last (k + 1)) +
                (1 / c) *
                  ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ (k_J : ι) ∈ J_sub i),
                    L_sub i := add_le_add hLm_le (hψ_edge_bound x k_J)
          _ = (1 / c) *
                (L (Fin.last (k + 1)) +
                  ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ (k_J : ι) ∈ J_sub i),
                    L_sub i) := by ring
          _ = (1 / c) *
                ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 2) ↦ (k_J : ι) ∈ J i), L i := by
              rw [hsum_eq]
          _ ≤ (1 / c) * B := mul_le_mul_of_nonneg_left (hinf (k_J : ι))
              (one_div_nonneg.mpr hc.le))
    simpa only [φ_sub] using hstep_final

end InductiveEngine

section SubGaussianRegime

/-- Inductive perturbation claim in the sub-Gaussian regime (`r * p ≥ 12`): replacing `φ_m` by
an `L_m`-Lipschitz function `φHat` depending on a subset of `J_m` within `τ` preserves
nonvanishing of both partition functions and bounds their logarithmic ratio by `2 * τ`. -/
theorem claim_4_1 {ι : Type*} [Fintype ι] [DecidableEq ι] {m r : ℕ} {p q τ : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1) (hτ : 0 ≤ τ)
    {φ : Fin (m + 1) → (ι → Bool) → ℂ} {L : Fin (m + 1) → ℝ} {J : Fin (m + 1) → Finset ι}
    {φHat : (ι → Bool) → ℂ}
    (hpr : 12 ≤ (r : ℝ) * p)
    (hφ_lip : ∀ i : Fin (m + 1), IsHammingLipschitz (L i) (φ i))
    (hφ_dep : ∀ i : Fin (m + 1), DependsOnlyOn (φ i) (J i : Set ι))
    (hJ_card : ∀ i : Fin (m + 1), (J i).card ≤ r)
    (hinf : ∀ j : ι,
      ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ j ∈ J i), L i ≤
        1 / (10 * Real.sqrt ((r : ℝ) * p)))
    (hφHat_lip : IsHammingLipschitz (L (Fin.last m)) φHat)
    (hφHat_dep : DependsOnlyOn φHat (J (Fin.last m) : Set ι))
    (hdiff : ∀ x : ι → Bool, ‖φHat x - φ (Fin.last m) x‖ ≤ τ) :
    ∫ x, Complex.exp (φ (Fin.last m) x + ∑ i : Fin m, φ i.castSucc x)
        ∂bernoulliHomMeasure ι (probParam hp hpq hsum) ≠ 0 ∧
      ∫ x, Complex.exp (φHat x + ∑ i : Fin m, φ i.castSucc x)
        ∂bernoulliHomMeasure ι (probParam hp hpq hsum) ≠ 0 ∧
      ∃ α : ℂ, ‖α‖ ≤ 2 * τ ∧
        (∫ x, Complex.exp (φHat x + ∑ i : Fin m, φ i.castSucc x)
            ∂bernoulliHomMeasure ι (probParam hp hpq hsum)) /
          (∫ x, Complex.exp (φ (Fin.last m) x + ∑ i : Fin m, φ i.castSucc x)
            ∂bernoulliHomMeasure ι (probParam hp hpq hsum)) = Complex.exp α := by
  have hB : 0 ≤ 1 / (10 * Real.sqrt ((r : ℝ) * p)) := by positivity
  have hres := inductive_perturbation_aux (c := 1 / 2) (B := 1 / (10 * Real.sqrt ((r : ℝ) * p)))
    hp hpq hsum (by norm_num) (by norm_num) hB
    (fun {κ} _ hcard {f} hf ↦ by
      refine half_mul_integral_norm_cexp_le_norm_integral_cexp_of_card_le hp hpq hsum hcard
        (by linarith) ?_ hf
      have hEq : (1 / (1 / 2 : ℝ)) * (1 / (10 * Real.sqrt ((r : ℝ) * p))) =
          1 / (5 * Real.sqrt (p * (r : ℝ))) := by
        rw [mul_comm (r : ℝ) p]
        ring
      exact hEq.le)
    m hτ hφ_lip hφ_dep hJ_card hinf hφHat_lip hφHat_dep hdiff
  simpa only [one_div_one_div] using hres

/-- Zero-freeness of partition functions in the sub-Gaussian regime on any finite Boolean cube
`ι → Bool`: if `0 < p ≤ q`, `p + q = 1`, each `φ i` is `L i`-Lipschitz and depends only on
`J i` with `(J i).card ≤ r`, `12 ≤ r * p`, and `∑_{i : j ∈ J i} L i ≤ 1 / (10 √(r p))` for
every coordinate `j : ι`, then `∫ x, exp (∑ i, φ i x) ∂μ ≠ 0`. -/
theorem theorem_1_2 {ι : Type*} [Fintype ι] [DecidableEq ι] {m r : ℕ} {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1)
    {φ : Fin m → (ι → Bool) → ℂ} {L : Fin m → ℝ} {J : Fin m → Finset ι}
    (hpr : 12 ≤ (r : ℝ) * p)
    (hφ_lip : ∀ i : Fin m, IsHammingLipschitz (L i) (φ i))
    (hφ_dep : ∀ i : Fin m, DependsOnlyOn (φ i) (J i : Set ι))
    (hJ_card : ∀ i : Fin m, (J i).card ≤ r)
    (hinf : ∀ j : ι,
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ j ∈ J i), L i ≤
        1 / (10 * Real.sqrt ((r : ℝ) * p))) :
    ∫ x, Complex.exp (∑ i : Fin m, φ i x) ∂bernoulliHomMeasure ι (probParam hp hpq hsum) ≠ 0 := by
  cases m with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Complex.exp_zero, integral_const,
      probReal_univ, one_smul, ne_eq, one_ne_zero, not_false_eq_true]
  | succ k =>
    have hclaim := claim_4_1 hp hpq hsum le_rfl hpr hφ_lip hφ_dep hJ_card hinf
      (hφ_lip (Fin.last k)) (hφ_dep (Fin.last k)) (fun x ↦ by simp)
    have hne := hclaim.1
    convert hne using 3 with x
    rw [Fin.sum_univ_castSucc, add_comm]

/-- Specialization of `theorem_1_2` to the standard `n`-dimensional Boolean cube
`Fin n → Bool`. -/
theorem theorem_1_2_fin {n m r : ℕ} {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1)
    {φ : Fin m → (Fin n → Bool) → ℂ} {L : Fin m → ℝ} {J : Fin m → Finset (Fin n)}
    (hpr : 12 ≤ (r : ℝ) * p)
    (hφ_lip : ∀ i : Fin m, IsHammingLipschitz (L i) (φ i))
    (hφ_dep : ∀ i : Fin m, DependsOnlyOn (φ i) (J i : Set (Fin n)))
    (hJ_card : ∀ i : Fin m, (J i).card ≤ r)
    (hinf : ∀ j : Fin n,
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ j ∈ J i), L i ≤
        1 / (10 * Real.sqrt ((r : ℝ) * p))) :
    ∫ x, Complex.exp (∑ i : Fin m, φ i x)
        ∂bernoulliHomMeasure (Fin n) (probParam hp hpq hsum) ≠ 0 :=
  theorem_1_2 hp hpq hsum hpr hφ_lip hφ_dep hJ_card hinf

/-- Formulation of `theorem_1_2` stated directly in terms of minimal coordinate supports
`HasMinimalCoordSupport`. -/
theorem theorem_1_2_of_hasMinimalCoordSupport {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m r : ℕ} {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1)
    {φ : Fin m → (ι → Bool) → ℂ} {L : Fin m → ℝ} {J : Fin m → Finset ι}
    (hpr : 12 ≤ (r : ℝ) * p)
    (hφ_lip : ∀ i : Fin m, IsHammingLipschitz (L i) (φ i))
    (hφ_min : ∀ i : Fin m, HasMinimalCoordSupport (φ i) (J i))
    (hJ_card : ∀ i : Fin m, (J i).card ≤ r)
    (hinf : ∀ j : ι,
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ j ∈ J i), L i ≤
        1 / (10 * Real.sqrt ((r : ℝ) * p))) :
    ∫ x, Complex.exp (∑ i : Fin m, φ i x) ∂bernoulliHomMeasure ι (probParam hp hpq hsum) ≠ 0 :=
  theorem_1_2 hp hpq hsum hpr hφ_lip (fun i ↦ (hφ_min i).dependsOnlyOn) hJ_card hinf

end SubGaussianRegime

section SparseFieldRegime

/-- Inductive perturbation claim in the sparse-field regime (`p = exp (-6 * L) / r`): replacing
`φ_m` by an `L_m`-Lipschitz function `φHat` depending on a subset of `J_m` within `τ` preserves
nonvanishing of both partition functions and bounds their logarithmic ratio by `5 * τ`. -/
theorem claim_5_1 {ι : Type*} [Fintype ι] [DecidableEq ι] {m r : ℕ} {p q L τ : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1) (hL : 0 < L) (hr : 1 ≤ r) (hτ : 0 ≤ τ)
    {φ : Fin (m + 1) → (ι → Bool) → ℂ} {L_fn : Fin (m + 1) → ℝ} {J : Fin (m + 1) → Finset ι}
    {φHat : (ι → Bool) → ℂ}
    (hφ_lip : ∀ i : Fin (m + 1), IsHammingLipschitz (L_fn i) (φ i))
    (hφ_dep : ∀ i : Fin (m + 1), DependsOnlyOn (φ i) (J i : Set ι))
    (hJ_card : ∀ i : Fin (m + 1), (J i).card ≤ r)
    (hinf : ∀ j : ι,
      ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ j ∈ J i), L_fn i ≤ (1 / 5 : ℝ) * L)
    (hp_eq : p = Real.exp (-6 * L) / (r : ℝ))
    (hφHat_lip : IsHammingLipschitz (L_fn (Fin.last m)) φHat)
    (hφHat_dep : DependsOnlyOn φHat (J (Fin.last m) : Set ι))
    (hdiff : ∀ x : ι → Bool, ‖φHat x - φ (Fin.last m) x‖ ≤ τ) :
    ∫ x, Complex.exp (φ (Fin.last m) x + ∑ i : Fin m, φ i.castSucc x)
        ∂bernoulliHomMeasure ι (probParam hp hpq hsum) ≠ 0 ∧
      ∫ x, Complex.exp (φHat x + ∑ i : Fin m, φ i.castSucc x)
        ∂bernoulliHomMeasure ι (probParam hp hpq hsum) ≠ 0 ∧
      ∃ α : ℂ, ‖α‖ ≤ 5 * τ ∧
        (∫ x, Complex.exp (φHat x + ∑ i : Fin m, φ i.castSucc x)
            ∂bernoulliHomMeasure ι (probParam hp hpq hsum)) /
          (∫ x, Complex.exp (φ (Fin.last m) x + ∑ i : Fin m, φ i.castSucc x)
            ∂bernoulliHomMeasure ι (probParam hp hpq hsum)) = Complex.exp α := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hr)
  have hpr_le : p * (r : ℝ) ≤ Real.exp (-6 * L) := by
    rw [hp_eq, div_mul_cancel₀ _ hr_pos.ne']
  have hB : 0 ≤ (1 / 5 : ℝ) * L := by positivity
  have hres := inductive_perturbation_aux (c := 1 / 5) (B := (1 / 5 : ℝ) * L)
    hp hpq hsum (by norm_num) (by norm_num) hB
    (fun {κ} _ hcard {f} hf ↦ by
      refine one_fifth_mul_integral_norm_cexp_le_norm_integral_cexp_of_card_le hp hpq hsum hcard
        hpr_le ?_
      simpa only [one_div_one_div, show (5 : ℝ) * ((1 / 5 : ℝ) * L) = L by ring] using hf)
    m hτ hφ_lip hφ_dep hJ_card hinf hφHat_lip hφHat_dep hdiff
  simpa only [one_div_one_div] using hres

/-- Zero-freeness of partition functions in the sparse-field regime on any finite Boolean cube
`ι → Bool`: if `0 < p ≤ q`, `p + q = 1`, `0 < L`, `1 ≤ r`, `p = exp (-6 * L) / r`, each `φ i`
is `L_fn i`-Lipschitz and depends only on `J i` with `(J i).card ≤ r`, and
`∑_{i : j ∈ J i} L_fn i ≤ (1 / 5) * L` for every coordinate `j : ι`, then
`∫ x, exp (∑ i, φ i x) ∂μ ≠ 0`. -/
theorem theorem_1_3 {ι : Type*} [Fintype ι] [DecidableEq ι] {m r : ℕ} {p q L : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1) (hL : 0 < L) (hr : 1 ≤ r)
    {φ : Fin m → (ι → Bool) → ℂ} {L_fn : Fin m → ℝ} {J : Fin m → Finset ι}
    (hφ_lip : ∀ i : Fin m, IsHammingLipschitz (L_fn i) (φ i))
    (hφ_dep : ∀ i : Fin m, DependsOnlyOn (φ i) (J i : Set ι))
    (hJ_card : ∀ i : Fin m, (J i).card ≤ r)
    (hinf : ∀ j : ι,
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ j ∈ J i), L_fn i ≤ (1 / 5 : ℝ) * L)
    (hp_eq : p = Real.exp (-6 * L) / (r : ℝ)) :
    ∫ x, Complex.exp (∑ i : Fin m, φ i x) ∂bernoulliHomMeasure ι (probParam hp hpq hsum) ≠ 0 := by
  cases m with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Complex.exp_zero, integral_const,
      probReal_univ, one_smul, ne_eq, one_ne_zero, not_false_eq_true]
  | succ k =>
    have hclaim := claim_5_1 hp hpq hsum hL hr le_rfl hφ_lip hφ_dep hJ_card hinf hp_eq
      (hφ_lip (Fin.last k)) (hφ_dep (Fin.last k)) (fun x ↦ by simp)
    have hne := hclaim.1
    convert hne using 3 with x
    rw [Fin.sum_univ_castSucc, add_comm]

/-- Specialization of `theorem_1_3` to the standard `n`-dimensional Boolean cube
`Fin n → Bool`. -/
theorem theorem_1_3_fin {n m r : ℕ} {p q L : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1) (hL : 0 < L) (hr : 1 ≤ r)
    {φ : Fin m → (Fin n → Bool) → ℂ} {L_fn : Fin m → ℝ} {J : Fin m → Finset (Fin n)}
    (hφ_lip : ∀ i : Fin m, IsHammingLipschitz (L_fn i) (φ i))
    (hφ_dep : ∀ i : Fin m, DependsOnlyOn (φ i) (J i : Set (Fin n)))
    (hJ_card : ∀ i : Fin m, (J i).card ≤ r)
    (hinf : ∀ j : Fin n,
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ j ∈ J i), L_fn i ≤ (1 / 5 : ℝ) * L)
    (hp_eq : p = Real.exp (-6 * L) / (r : ℝ)) :
    ∫ x, Complex.exp (∑ i : Fin m, φ i x)
        ∂bernoulliHomMeasure (Fin n) (probParam hp hpq hsum) ≠ 0 :=
  theorem_1_3 hp hpq hsum hL hr hφ_lip hφ_dep hJ_card hinf hp_eq

/-- Formulation of `theorem_1_3` stated directly in terms of minimal coordinate supports
`HasMinimalCoordSupport`. -/
theorem theorem_1_3_of_hasMinimalCoordSupport {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m r : ℕ} {p q L : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1)
    (hL : 0 < L) (hr : 1 ≤ r)
    {φ : Fin m → (ι → Bool) → ℂ} {L_fn : Fin m → ℝ} {J : Fin m → Finset ι}
    (hφ_lip : ∀ i : Fin m, IsHammingLipschitz (L_fn i) (φ i))
    (hφ_min : ∀ i : Fin m, HasMinimalCoordSupport (φ i) (J i))
    (hJ_card : ∀ i : Fin m, (J i).card ≤ r)
    (hinf : ∀ j : ι,
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ j ∈ J i), L_fn i ≤ (1 / 5 : ℝ) * L)
    (hp_eq : p = Real.exp (-6 * L) / (r : ℝ)) :
    ∫ x, Complex.exp (∑ i : Fin m, φ i x) ∂bernoulliHomMeasure ι (probParam hp hpq hsum) ≠ 0 :=
  theorem_1_3 hp hpq hsum hL hr hφ_lip (fun i ↦ (hφ_min i).dependsOnlyOn) hJ_card hinf hp_eq

end SparseFieldRegime

end Papers.arxiv_2608_03687
