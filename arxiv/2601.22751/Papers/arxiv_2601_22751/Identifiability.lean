module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gnankan Landry Regis N'guessan, Bum Jun
   Kim, "Discovering Scaling Exponents with Physics-Informed Müntz-Szász Networks",
   arXiv:2601.22751 (v1), https://arxiv.org/abs/2601.22751. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_22751.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Logic.Equiv.Fintype

/-!
# Scaling Exponent Identifiability and Logarithmic Non-Representability

This module formalizes scaling exponent identifiability, uniqueness up to permutation, and the
exact non-representability of logarithmic singularities for Müntz-Szász Networks (MSNs) from
Section 4.3, Appendix C, and Appendix I.7 of Gnankan Landry Regis N'guessan and Bum Jun Kim,
*Discovering Scaling Exponents with Physics-Informed Müntz-Szász Networks* (`arXiv:2601.22751v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_22751.supNormIoc`: extended supremum norm
  $\|g\|_{\infty, (0, 1]} \in [0, \infty]$ on $(0, 1]$, avoiding real supremum totalization on
  unbounded negative-exponent power laws.
* `Papers.arxiv_2601_22751.tendsto_sum_rpow_div_min_nhdsGT_zero`: asymptotic $x \to 0^+$
  dominance of the minimum exponent in a finite real power-law sum.
* `Papers.arxiv_2601_22751.eq_zero_of_sum_rpow_eq_zero_on_Ioc`,
  `Papers.arxiv_2601_22751.msnAnsatz_coeff_sum_eq_of_eq_on_Ioc`: linear independence of
  distinct real power functions on $(0, 1]$ and fiberwise coefficient-sum invariance across MSN
  representations.
* `Papers.arxiv_2601_22751.IsExponentIdentifiable`: scaling exponent identifiability predicate
  on $(0, 1]$ via `supNormIoc` and permutation recovery.
* `Papers.arxiv_2601_22751.exponent_identifiability`: identifiability of any $K^*$-term MSN
  with strictly increasing exponents and nonzero coefficients, together with unique permutation
  recovery when $K = K^*$.
* `Papers.arxiv_2601_22751.not_exists_msnAnsatz_eq_rpow_mul_log`,
  `Papers.arxiv_2601_22751.supNormIoc_rpow_mul_log_sub_msnAnsatz_ne_zero`: impossibility of
  representing logarithmic singularities $x^\alpha \log x$ on $(0, 1]$ by any finite pure
  power-law MSN ansatz.

## Source correspondence

* `msn_pinn_arxiv.tex`, Definition 4.3 (Exponent Identifiability) and Theorem 4.4
  (lines 557–570): `supNormIoc`, `IsExponentIdentifiable`,
  `isExponentIdentifiable_iff_exists_embedding`, `isExponentIdentifiable_msnAnsatz`,
  `msnAnsatz_identifiability_recovery`, `msnAnsatz_existsUnique_perm_of_supNormIoc_eq_zero`,
  `msnAnsatz_supNormIoc_sub_eq_zero_iff_exists_perm`, `exponent_identifiability`.
* `msn_pinn_arxiv.tex`, Appendix C (lines 865–878):
  `tendsto_sum_rpow_div_min_nhdsGT_zero`, `eq_zero_of_sum_rpow_eq_zero_on_Ioc`,
  `eq_zero_of_msnAnsatz_eq_zero_on_Ioc`, `msnAnsatz_coeff_sum_eq_of_eq_on_Ioc`.
* `msn_pinn_arxiv.tex`, Appendix I.7 (lines 1226–1232):
  `not_exists_msnAnsatz_eq_rpow_mul_log`, `not_exists_msnAnsatz_eq_mul_rpow_mul_log`,
  `supNormIoc_rpow_mul_log_sub_msnAnsatz_ne_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_22751

open Filter Topology
open scoped BigOperators ENNReal

/-! ### 1. Guarded Extended Supremum Norm on `(0, 1]` -/

section SupNormIoc

/-- Extended supremum norm $\|g\|_{\infty, (0, 1]} = \sup_{x \in (0, 1]} \|g(x)\| \in [0, \infty]$
on $(0, 1]$. Valuing the supremum in $\mathbb{R}_{\ge 0}^\infty$ avoids real `sSup` junk-value
totalization when negative scaling exponents make $g$ unbounded near $0^+$. -/
@[nolint defsWithUnderscore]
noncomputable def supNormIoc (g : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ x ∈ Set.Ioc (0 : ℝ) 1, (‖g x‖₊ : ℝ≥0∞)

/-- Definitional expansion of `supNormIoc`. -/
theorem supNormIoc_def (g : ℝ → ℝ) :
    supNormIoc g = ⨆ x ∈ Set.Ioc (0 : ℝ) 1, (‖g x‖₊ : ℝ≥0∞) := by rfl

/-- Pointwise upper bound by `supNormIoc` at every point of $(0, 1]$. -/
theorem le_supNormIoc {g : ℝ → ℝ} {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    (‖g x‖₊ : ℝ≥0∞) ≤ supNormIoc g := by
  rw [supNormIoc_def]; exact le_biSup (fun y ↦ (‖g y‖₊ : ℝ≥0∞)) hx

/-- Least-upper-bound characterization of `supNormIoc` on $(0, 1]$. -/
theorem supNormIoc_le_iff {g : ℝ → ℝ} {M : ℝ≥0∞} :
    supNormIoc g ≤ M ↔ ∀ x ∈ Set.Ioc (0 : ℝ) 1, (‖g x‖₊ : ℝ≥0∞) ≤ M := by
  rw [supNormIoc_def, iSup₂_le_iff]

/-- `supNormIoc g` vanishes if and only if $g$ vanishes identically on $(0, 1]$. -/
@[simp]
theorem supNormIoc_eq_zero_iff {g : ℝ → ℝ} :
    supNormIoc g = 0 ↔ ∀ x ∈ Set.Ioc (0 : ℝ) 1, g x = 0 := by
  rw [supNormIoc_def]; simp [ENNReal.iSup_eq_zero]

/-- Vanishing of the extended supremum distance between $f$ and $h$ on $(0, 1]$ is equivalent to
pointwise equality $f(x) = h(x)$ for all $x \in (0, 1]$. -/
theorem supNormIoc_sub_eq_zero_iff {f h : ℝ → ℝ} :
    supNormIoc (fun x ↦ f x - h x) = 0 ↔ ∀ x ∈ Set.Ioc (0 : ℝ) 1, f x = h x := by
  simp [sub_eq_zero]

/-- Symmetry of the extended supremum distance on $(0, 1]$. -/
theorem supNormIoc_sub_comm (f h : ℝ → ℝ) :
    supNormIoc (fun x ↦ f x - h x) = supNormIoc (fun x ↦ h x - f x) := by
  simp only [supNormIoc_def]
  exact iSup_congr fun x ↦ iSup_congr fun _ ↦ by rw [← neg_sub, nnNorm_neg]

/-- Subadditivity of `supNormIoc` on $(0, 1]$. -/
theorem supNormIoc_add_le (f h : ℝ → ℝ) :
    supNormIoc (fun x ↦ f x + h x) ≤ supNormIoc f + supNormIoc h := by
  rw [supNormIoc_le_iff]; intro x hx
  exact (ENNReal.coe_le_coe.mpr (nnNorm_add_le (f x) (h x))).trans
    (add_le_add (le_supNormIoc hx) (le_supNormIoc hx))

end SupNormIoc

/-! ### 2. Asymptotic $x \to 0^+$ Dominance and Linear Independence on `(0, 1]` -/

section PowerLawIndependence

private theorem tendsto_finset_sum_nhds {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {l : Filter ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Asymptotic $x \to 0^+$ dominance of the smallest exponent in a finite power-law sum: for any
nonempty finite set $S \subset \mathbb{R}$ of exponents with minimum $\gamma_0 = \min S$, dividing
$\sum_{\gamma \in S} a(\gamma) x^\gamma$ by $x^{\gamma_0}$ converges to $a(\gamma_0)$ as
$x \to 0^+$. -/
theorem tendsto_sum_rpow_div_min_nhdsGT_zero {S : Finset ℝ} (hS : S.Nonempty) (a : ℝ → ℝ) :
    Tendsto (fun x : ℝ ↦ (∑ γ ∈ S, a γ * x ^ γ) / x ^ S.min' hS)
      (𝓝[>] (0 : ℝ)) (𝓝 (a (S.min' hS))) := by
  let γ₀ : ℝ := S.min' hS
  have hmem : γ₀ ∈ S := Finset.min'_mem S hS
  have hlim_rem : Tendsto (fun x ↦ ∑ γ ∈ S.erase γ₀, a γ * x ^ (γ - γ₀)) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finset_sum_nhds (S.erase γ₀) (g := fun _ ↦ 0) fun γ hγ ↦ by
      have hpos : 0 < γ - γ₀ := sub_pos.mpr (Finset.min'_lt_of_mem_erase_min' S hS hγ)
      have hrpow : Tendsto (fun x : ℝ ↦ x ^ (γ - γ₀)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa [Real.zero_rpow hpos.ne'] using
          (((Real.continuous_rpow_const hpos.le).continuousAt (x := (0 : ℝ))).tendsto).mono_left
            nhdsWithin_le_nhds
      simpa using hrpow.const_mul (a γ)
  refine (by simpa using tendsto_const_nhds.add hlim_rem :
    Tendsto (fun x ↦ a γ₀ + ∑ γ ∈ S.erase γ₀, a γ * x ^ (γ - γ₀)) (𝓝[>] 0) (𝓝 (a γ₀))).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with x hx
  rw [← Finset.add_sum_erase S (fun γ ↦ a γ * x ^ γ) hmem, add_div,
    mul_div_cancel_right₀ (a γ₀) (Real.rpow_pos_of_pos hx γ₀).ne', Finset.sum_div]
  exact congrArg (a γ₀ + ·) (Finset.sum_congr rfl fun γ _ ↦ by
    rw [mul_div_assoc, ← Real.rpow_sub hx γ γ₀])

/-- Pointwise vanishing on $(0, 1]$ of a finite linear combination of real power functions with
distinct exponents forces every coefficient to vanish, proved by induction on the number of
exponents via $x \to 0^+$ dominant-exponent extraction. -/
theorem eq_zero_of_sum_rpow_eq_zero_on_Ioc {S : Finset ℝ} {a : ℝ → ℝ}
    (hzero : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∑ γ ∈ S, a γ * x ^ γ = 0) :
    ∀ γ ∈ S, a γ = 0 := by
  suffices ∀ n : ℕ, ∀ T : Finset ℝ, T.card = n →
      (∀ x ∈ Set.Ioc (0 : ℝ) 1, ∑ γ ∈ T, a γ * x ^ γ = 0) → ∀ γ ∈ T, a γ = 0 from
    this S.card S rfl hzero
  intro n; induction n with
  | zero =>
    intro T hcard _ γ hγ
    exact False.elim (Finset.notMem_empty γ (Finset.card_eq_zero.mp hcard ▸ hγ))
  | succ n ih =>
    intro T hcard hT γ hγ
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    let γ₀ : ℝ := T.min' hne
    have hγ₀_mem : γ₀ ∈ T := Finset.min'_mem T hne
    have htend_zero : Tendsto (fun x : ℝ ↦ (∑ β ∈ T, a β * x ^ β) / x ^ γ₀) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with x hx; rw [hT x hx, zero_div]
    have ha₀ : a γ₀ = 0 :=
      tendsto_nhds_unique (tendsto_sum_rpow_div_min_nhdsGT_zero hne a) htend_zero
    rcases eq_or_ne γ γ₀ with rfl | hne_γ
    · exact ha₀
    · refine ih (T.erase γ₀) (by rw [Finset.card_erase_of_mem hγ₀_mem, hcard]; rfl) ?_
        γ (Finset.mem_erase.mpr ⟨hne_γ, hγ⟩)
      intro x hx
      have hsplit := Finset.add_sum_erase T (fun β ↦ a β * x ^ β) hγ₀_mem
      rw [ha₀, zero_mul, zero_add] at hsplit; rw [hsplit, hT x hx]

private theorem msnAnsatz_eq_sum_fiberwise {K : ℕ} (μ c : Fin K → ℝ) {S : Finset ℝ}
    (hS : ∀ k : Fin K, μ k ∈ S) (x : ℝ) :
    msnAnsatz μ c x = ∑ γ ∈ S, (∑ k : Fin K with μ k = γ, c k) * x ^ γ := by
  rw [msnAnsatz_apply, ← Finset.sum_fiberwise_of_maps_to (g := μ) (fun k _ ↦ hS k)]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]

/-- If an MSN ansatz with injective exponent vector vanishes identically on $(0, 1]$, then all of
its linear coefficients vanish. -/
theorem eq_zero_of_msnAnsatz_eq_zero_on_Ioc {K : ℕ} {μ c : Fin K → ℝ}
    (hμ : Function.Injective μ) (hzero : ∀ x ∈ Set.Ioc (0 : ℝ) 1, msnAnsatz μ c x = 0) :
    c = 0 := by
  let S : Finset ℝ := Finset.univ.image μ
  have hS : ∀ k : Fin K, μ k ∈ S := fun k ↦ Finset.mem_image_of_mem μ (Finset.mem_univ k)
  have hcoeff := eq_zero_of_sum_rpow_eq_zero_on_Ioc (S := S)
    (a := fun γ ↦ ∑ k : Fin K with μ k = γ, c k) fun x hx ↦ by
      rw [← msnAnsatz_eq_sum_fiberwise μ c hS x, hzero x hx]
  ext k
  have hfilter : Finset.filter (fun j : Fin K ↦ μ j = μ k) Finset.univ = {k} := by
    ext j; simp [hμ.eq_iff]
  simpa [hfilter] using hcoeff (μ k) (hS k)

/-- Whenever two MSN expansions agree pointwise on $(0, 1]$, their aggregated coefficients over
every exponent fiber $\gamma \in \mathbb{R}$ are equal. -/
theorem msnAnsatz_coeff_sum_eq_of_eq_on_Ioc {KStar K : ℕ} {α cStar : Fin KStar → ℝ}
    {μTilde cTilde : Fin K → ℝ}
    (heq : ∀ x ∈ Set.Ioc (0 : ℝ) 1, msnAnsatz α cStar x = msnAnsatz μTilde cTilde x) (γ : ℝ) :
    (∑ k : Fin KStar with α k = γ, cStar k) = ∑ j : Fin K with μTilde j = γ, cTilde j := by
  let S : Finset ℝ := insert γ (Finset.univ.image α ∪ Finset.univ.image μTilde)
  have hαS : ∀ k : Fin KStar, α k ∈ S := fun k ↦ Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_image_of_mem α (Finset.mem_univ k)))
  have hμS : ∀ j : Fin K, μTilde j ∈ S := fun j ↦ Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem μTilde (Finset.mem_univ j)))
  have hdiff : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∑ β ∈ S,
      ((∑ k : Fin KStar with α k = β, cStar k) -
        (∑ j : Fin K with μTilde j = β, cTilde j)) * x ^ β = 0 := fun x hx ↦ by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← msnAnsatz_eq_sum_fiberwise α cStar hαS x,
      ← msnAnsatz_eq_sum_fiberwise μTilde cTilde hμS x, heq x hx, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_sum_rpow_eq_zero_on_Ioc hdiff γ (Finset.mem_insert_self γ _))

end PowerLawIndependence

/-! ### 3. Exponent Identifiability and Uniqueness up to Permutation -/

section ExponentIdentifiability

/-- A target function $f : \mathbb{R} \to \mathbb{R}$ has identifiable scaling exponents
$\alpha : \mathrm{Fin}\, K^* \to \mathbb{R}$ on $(0, 1]$ if every $K$-term MSN representation
$\sum_{j=1}^K \tilde{c}_j x^{\tilde{\mu}_j}$ achieving zero extended supremum error on $(0, 1]$
has $K^* \le K$ terms and, after a permutation $\pi$ of $\mathrm{Fin}\, K$, satisfies
$\tilde{\mu}_{\pi(k)} = \alpha_k$ for all $k \in \mathrm{Fin}\, K^*$. -/
@[nolint defsWithUnderscore]
def IsExponentIdentifiable {KStar : ℕ} (f : ℝ → ℝ) (α : Fin KStar → ℝ) : Prop :=
  ∀ (K : ℕ) (μTilde cTilde : Fin K → ℝ),
    supNormIoc (fun x ↦ f x - msnAnsatz μTilde cTilde x) = 0 →
      ∃ (hK : KStar ≤ K) (π : Equiv.Perm (Fin K)),
        ∀ k : Fin KStar, μTilde (π ⟨k.1, Nat.lt_of_lt_of_le k.2 hK⟩) = α k

/-- Definitional expansion of `IsExponentIdentifiable`. -/
theorem isExponentIdentifiable_def {KStar : ℕ} (f : ℝ → ℝ) (α : Fin KStar → ℝ) :
    IsExponentIdentifiable f α =
      ∀ (K : ℕ) (μTilde cTilde : Fin K → ℝ),
        supNormIoc (fun x ↦ f x - msnAnsatz μTilde cTilde x) = 0 →
          ∃ (hK : KStar ≤ K) (π : Equiv.Perm (Fin K)),
            ∀ k : Fin KStar, μTilde (π ⟨k.1, Nat.lt_of_lt_of_le k.2 hK⟩) = α k := by rfl

/-- Logical unfolding equivalence for `IsExponentIdentifiable`. -/
@[simp]
theorem isExponentIdentifiable_iff {KStar : ℕ} {f : ℝ → ℝ} {α : Fin KStar → ℝ} :
    IsExponentIdentifiable f α ↔
      ∀ (K : ℕ) (μTilde cTilde : Fin K → ℝ),
        supNormIoc (fun x ↦ f x - msnAnsatz μTilde cTilde x) = 0 →
          ∃ (hK : KStar ≤ K) (π : Equiv.Perm (Fin K)),
            ∀ k : Fin KStar, μTilde (π ⟨k.1, Nat.lt_of_lt_of_le k.2 hK⟩) = α k := by rfl

/-- Equivalence of `IsExponentIdentifiable` with the existence of an injective index map
$\iota : \mathrm{Fin}\, K^* \hookrightarrow \mathrm{Fin}\, K$ matching $\tilde{\mu}(\iota(k)) =
\alpha_k$ for every exact $K$-term MSN representation on $(0, 1]$. -/
theorem isExponentIdentifiable_iff_exists_embedding {KStar : ℕ} {f : ℝ → ℝ}
    {α : Fin KStar → ℝ} :
    IsExponentIdentifiable f α ↔
      ∀ (K : ℕ) (μTilde cTilde : Fin K → ℝ),
        supNormIoc (fun x ↦ f x - msnAnsatz μTilde cTilde x) = 0 →
          ∃ ι : Fin KStar ↪ Fin K, ∀ k : Fin KStar, μTilde (ι k) = α k := by
  rw [isExponentIdentifiable_iff]
  refine ⟨fun hid K μTilde cTilde herr ↦ ?_, fun hemb K μTilde cTilde herr ↦ ?_⟩
  · obtain ⟨hK, π, hπ⟩ := hid K μTilde cTilde herr
    exact ⟨⟨fun k ↦ π ⟨k.1, Nat.lt_of_lt_of_le k.2 hK⟩,
      fun _ _ h ↦ Fin.ext (Fin.mk.inj (π.injective h))⟩, hπ⟩
  · obtain ⟨ι, hι⟩ := hemb K μTilde cTilde herr
    have hK : KStar ≤ K := by simpa using Fintype.card_le_of_embedding ι
    let e₀ : Fin KStar → Fin K := fun k ↦ ⟨k.1, Nat.lt_of_lt_of_le k.2 hK⟩
    obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair e₀ ι
      (fun _ _ h ↦ Fin.ext (Fin.mk.inj h)) ι.injective
    exact ⟨hK, π, fun k ↦ by change μTilde (π (e₀ k)) = α k; rw [hπ k, hι k]⟩

/-- Any exact $K$-term MSN representation on $(0, 1]$ of an exponent-identifiable function has
$K^* \le K$ and contains all true exponents ($\mathrm{range}(\alpha) \subseteq
\mathrm{range}(\tilde{\mu})$). -/
theorem IsExponentIdentifiable.card_le_and_range_subset {KStar K : ℕ} {f : ℝ → ℝ}
    {α : Fin KStar → ℝ} {μTilde cTilde : Fin K → ℝ} (hid : IsExponentIdentifiable f α)
    (herr : supNormIoc (fun x ↦ f x - msnAnsatz μTilde cTilde x) = 0) :
    KStar ≤ K ∧ Set.range α ⊆ Set.range μTilde := by
  obtain ⟨ι, hι⟩ := (isExponentIdentifiable_iff_exists_embedding.mp hid) K μTilde cTilde herr
  refine ⟨by simpa using Fintype.card_le_of_embedding ι, ?_⟩
  rintro _ ⟨k, rfl⟩; exact ⟨ι k, hι k⟩

private theorem exists_embedding_and_fiber_sum_of_supNormIoc_eq_zero {KStar K : ℕ}
    {α cStar : Fin KStar → ℝ} {μTilde cTilde : Fin K → ℝ}
    (hα : Function.Injective α) (hc : ∀ k : Fin KStar, cStar k ≠ 0)
    (herr : supNormIoc (fun x ↦ msnAnsatz α cStar x - msnAnsatz μTilde cTilde x) = 0) :
    (∃ ι : Fin KStar ↪ Fin K, ∀ k : Fin KStar, μTilde (ι k) = α k) ∧
      ∀ k : Fin KStar, (∑ j : Fin K with μTilde j = α k, cTilde j) = cStar k := by
  have heq := supNormIoc_sub_eq_zero_iff.mp herr
  have hfiber : ∀ k : Fin KStar, (∑ j : Fin K with μTilde j = α k, cTilde j) = cStar k := fun k ↦ by
    have hfilter : Finset.filter (fun k' : Fin KStar ↦ α k' = α k) Finset.univ = {k} := by
      ext k'; simp [hα.eq_iff]
    simpa [hfilter] using (msnAnsatz_coeff_sum_eq_of_eq_on_Ioc heq (α k)).symm
  have hexists : ∀ k : Fin KStar, ∃ j : Fin K, μTilde j = α k := fun k ↦ by
    by_contra! hnone
    have hzero : (∑ j : Fin K with μTilde j = α k, cTilde j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ False.elim (hnone j (Finset.mem_filter.mp hj).2)
    exact hc k (hfiber k ▸ hzero)
  choose idx hidx using hexists
  exact ⟨⟨⟨idx, fun k₁ k₂ h ↦ hα (by rw [← hidx k₁, ← hidx k₂, h])⟩, hidx⟩, hfiber⟩

/-- Every $K^*$-term MSN ansatz with strictly increasing exponents and nonzero coefficients is
exponent-identifiable on $(0, 1]$. -/
theorem isExponentIdentifiable_msnAnsatz {KStar : ℕ} {α cStar : Fin KStar → ℝ}
    (hα : StrictMono α) (hc : ∀ k : Fin KStar, cStar k ≠ 0) :
    IsExponentIdentifiable (msnAnsatz α cStar) α := by
  rw [isExponentIdentifiable_iff_exists_embedding]
  exact fun _ _ _ herr ↦
    (exists_embedding_and_fiber_sum_of_supNormIoc_eq_zero hα.injective hc herr).1

/-- Any exact $K$-term MSN representation on $(0, 1]$ of $\mathrm{msnAnsatz}\, \alpha\, c^*$ with
strictly increasing exponents $\alpha$ and nonzero coefficients $c^*$ satisfies $K^* \le K$,
$\mathrm{range}(\alpha) \subseteq \mathrm{range}(\tilde{\mu})$, and fiberwise coefficient recovery
$\sum_{\tilde{\mu}_j = \alpha_k} \tilde{c}_j = c^*_k$ for all $k \in \mathrm{Fin}\, K^*$. -/
theorem msnAnsatz_identifiability_recovery {KStar K : ℕ} {α cStar : Fin KStar → ℝ}
    {μTilde cTilde : Fin K → ℝ} (hα : StrictMono α) (hc : ∀ k : Fin KStar, cStar k ≠ 0)
    (herr : supNormIoc (fun x ↦ msnAnsatz α cStar x - msnAnsatz μTilde cTilde x) = 0) :
    KStar ≤ K ∧ Set.range α ⊆ Set.range μTilde ∧
      ∀ k : Fin KStar, (∑ j : Fin K with μTilde j = α k, cTilde j) = cStar k := by
  obtain ⟨hK, hrange⟩ := (isExponentIdentifiable_msnAnsatz hα hc).card_le_and_range_subset herr
  exact ⟨hK, hrange, (exists_embedding_and_fiber_sum_of_supNormIoc_eq_zero hα.injective hc herr).2⟩

/-- When $K = K^*$, any exact MSN representation on $(0, 1]$ of
$\mathrm{msnAnsatz}\, \alpha\, c^*$ with strictly increasing $\alpha$ and nonzero $c^*$ determines
a unique permutation $\pi \in \mathrm{Perm}(\mathrm{Fin}\, K^*)$ satisfying
$\tilde{\mu} \circ \pi = \alpha$ and $\tilde{c} \circ \pi = c^*$. -/
theorem msnAnsatz_existsUnique_perm_of_supNormIoc_eq_zero {KStar : ℕ}
    {α cStar μTilde cTilde : Fin KStar → ℝ}
    (hα : StrictMono α) (hc : ∀ k : Fin KStar, cStar k ≠ 0)
    (herr : supNormIoc (fun x ↦ msnAnsatz α cStar x - msnAnsatz μTilde cTilde x) = 0) :
    ∃! π : Equiv.Perm (Fin KStar), μTilde ∘ π = α ∧ cTilde ∘ π = cStar := by
  obtain ⟨⟨ι, hι⟩, hfiber⟩ :=
    exists_embedding_and_fiber_sum_of_supNormIoc_eq_zero hα.injective hc herr
  let π : Equiv.Perm (Fin KStar) :=
    Equiv.ofBijective ι ⟨ι.injective, Finite.surjective_of_injective ι.injective⟩
  have hμπ : μTilde ∘ π = α := funext fun k ↦ hι k
  have hμ_inj : Function.Injective μTilde := fun j₁ j₂ hj ↦
    π.symm.injective <| hα.injective <| by
      rw [← congr_fun hμπ (π.symm j₁), ← congr_fun hμπ (π.symm j₂)]; simpa using hj
  have hcπ : cTilde ∘ π = cStar := by
    ext k
    have hfilter : Finset.filter (fun j : Fin KStar ↦ μTilde j = α k) Finset.univ = {π k} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, ← hι k]
      exact hμ_inj.eq_iff
    simpa [hfilter] using hfiber k
  refine ⟨π, ⟨hμπ, hcπ⟩, fun π' ⟨hμπ', _⟩ ↦ Equiv.ext fun k ↦ hμ_inj ?_⟩
  change (μTilde ∘ π') k = (μTilde ∘ π) k; rw [hμπ', hμπ]

/-- Exact same-size ($K = K^*$) MSN representations on $(0, 1]$ of
$\mathrm{msnAnsatz}\, \alpha\, c^*$ with strictly increasing $\alpha$ and nonzero $c^*$ are
characterized up to simultaneous permutation of exponents and coefficients. -/
theorem msnAnsatz_supNormIoc_sub_eq_zero_iff_exists_perm {KStar : ℕ}
    {α cStar μTilde cTilde : Fin KStar → ℝ}
    (hα : StrictMono α) (hc : ∀ k : Fin KStar, cStar k ≠ 0) :
    supNormIoc (fun x ↦ msnAnsatz α cStar x - msnAnsatz μTilde cTilde x) = 0 ↔
      ∃ π : Equiv.Perm (Fin KStar), μTilde ∘ π = α ∧ cTilde ∘ π = cStar := by
  refine ⟨fun herr ↦ (msnAnsatz_existsUnique_perm_of_supNormIoc_eq_zero hα hc herr).exists, ?_⟩
  rintro ⟨π, rfl, rfl⟩; rw [supNormIoc_sub_eq_zero_iff]
  exact fun x _ ↦ msnAnsatz_comp_perm μTilde cTilde π x

/-- Scaling exponent identifiability and uniqueness up to reordering for $K^*$-term Müntz-Szász
Networks: if $\alpha : \mathrm{Fin}\, K^* \to \mathbb{R}$ is strictly increasing and $c^*_k \ne 0$
for all $k$, then (i) $f = \mathrm{msnAnsatz}\, \alpha\, c^*$ is exponent-identifiable on
$(0, 1]$, with $K^* \le K$, $\mathrm{range}(\alpha) \subseteq \mathrm{range}(\tilde{\mu})$, and
fiberwise coefficient recovery $\sum_{\tilde{\mu}_j = \alpha_k} \tilde{c}_j = c^*_k$ for every
exact $K$-term MSN representation; and (ii) for $K = K^*$, zero extended supremum error on
$(0, 1]$ holds if and only if $(\tilde{\mu}, \tilde{c})$ agrees with $(\alpha, c^*)$ up to a
permutation of $\mathrm{Fin}\, K^*$, which is unique. -/
theorem exponent_identifiability {KStar : ℕ} {α cStar : Fin KStar → ℝ}
    (hα : StrictMono α) (hc : ∀ k : Fin KStar, cStar k ≠ 0) :
    IsExponentIdentifiable (msnAnsatz α cStar) α ∧
      (∀ (K : ℕ) (μTilde cTilde : Fin K → ℝ),
        supNormIoc (fun x ↦ msnAnsatz α cStar x - msnAnsatz μTilde cTilde x) = 0 →
          KStar ≤ K ∧ Set.range α ⊆ Set.range μTilde ∧
            ∀ k : Fin KStar, (∑ j : Fin K with μTilde j = α k, cTilde j) = cStar k) ∧
      ∀ μTilde cTilde : Fin KStar → ℝ,
        (supNormIoc (fun x ↦ msnAnsatz α cStar x - msnAnsatz μTilde cTilde x) = 0 ↔
          ∃ π : Equiv.Perm (Fin KStar), μTilde ∘ π = α ∧ cTilde ∘ π = cStar) ∧
        (supNormIoc (fun x ↦ msnAnsatz α cStar x - msnAnsatz μTilde cTilde x) = 0 →
          ∃! π : Equiv.Perm (Fin KStar), μTilde ∘ π = α ∧ cTilde ∘ π = cStar) :=
  ⟨isExponentIdentifiable_msnAnsatz hα hc,
    fun _ _ _ herr ↦ msnAnsatz_identifiability_recovery hα hc herr,
    fun _ _ ↦ ⟨msnAnsatz_supNormIoc_sub_eq_zero_iff_exists_perm hα hc,
      msnAnsatz_existsUnique_perm_of_supNormIoc_eq_zero hα hc⟩⟩

end ExponentIdentifiability

/-! ### 4. Non-Representability of Logarithmic Singularities -/

section LogarithmicSingularity

/-- No finite pure power-law MSN ansatz can exactly represent a logarithmically modified scaling
singularity $x^\alpha \log x$ on $(0, 1]$ for any real exponent $\alpha \in \mathbb{R}$. -/
theorem not_exists_msnAnsatz_eq_rpow_mul_log (α : ℝ) :
    ¬ ∃ (K : ℕ) (μ c : Fin K → ℝ),
      ∀ x ∈ Set.Ioc (0 : ℝ) 1, msnAnsatz μ c x = x ^ α * Real.log x := by
  rintro ⟨K, μ, c, heq_msn⟩
  let S₀ : Finset ℝ := Finset.univ.image μ
  let a : ℝ → ℝ := fun γ ↦ ∑ k : Fin K with μ k = γ, c k
  let S : Finset ℝ := S₀.filter fun γ ↦ a γ ≠ 0
  have heq : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∑ γ ∈ S, a γ * x ^ γ = x ^ α * Real.log x := fun x hx ↦ by
    have hS₀ : ∀ k : Fin K, μ k ∈ S₀ := fun k ↦ Finset.mem_image_of_mem μ (Finset.mem_univ k)
    have hsub : ∑ γ ∈ S, a γ * x ^ γ = ∑ γ ∈ S₀, a γ * x ^ γ :=
      Finset.sum_subset (Finset.filter_subset _ S₀) fun γ hγ hnot ↦ by
        rw [not_not.mp fun hne ↦ hnot (Finset.mem_filter.mpr ⟨hγ, hne⟩), zero_mul]
    rw [hsub, ← msnAnsatz_eq_sum_fiberwise μ c hS₀ x, heq_msn x hx]
  have hS : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hEmpty ↦ by
    have hval := heq (1 / 2) (by constructor <;> norm_num)
    rw [hEmpty, Finset.sum_empty] at hval
    have hneg : (1 / 2 : ℝ) ^ α * Real.log (1 / 2) < 0 :=
      mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (by norm_num) α)
        (Real.log_neg (by norm_num) (by norm_num))
    linarith
  let γ₀ : ℝ := S.min' hS
  have ha_ne : a γ₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  rcases lt_or_ge γ₀ α with hlt | hge
  · have htend_zero :
        Tendsto (fun x : ℝ ↦ (∑ γ ∈ S, a γ * x ^ γ) / x ^ γ₀) (𝓝[>] 0) (𝓝 0) := by
      refine (tendsto_log_mul_rpow_nhdsGT_zero (sub_pos.mpr hlt)).congr' ?_
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with x hx
      rw [heq x hx, mul_comm (x ^ α) (Real.log x), mul_div_assoc, ← Real.rpow_sub hx.1 α γ₀]
    exact ha_ne (tendsto_nhds_unique (tendsto_sum_rpow_div_min_nhdsGT_zero hS a) htend_zero)
  · let L : ℝ := ∑ γ ∈ S, a γ * (0 : ℝ) ^ (γ - α)
    have htend_sum : Tendsto (fun x : ℝ ↦ ∑ γ ∈ S, a γ * x ^ (γ - α)) (𝓝[>] 0) (𝓝 L) :=
      tendsto_finset_sum_nhds S fun γ hγ ↦ (((Real.continuous_rpow_const
        (sub_nonneg.mpr (hge.trans (Finset.min'_le S γ hγ)))).continuousAt.tendsto).mono_left
          nhdsWithin_le_nhds).const_mul (a γ)
    have htend_log : Tendsto Real.log (𝓝[>] (0 : ℝ)) (𝓝 L) := by
      refine htend_sum.congr' ?_
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with x hx
      calc
        ∑ γ ∈ S, a γ * x ^ (γ - α) = ∑ γ ∈ S, a γ * (x ^ γ / x ^ α) :=
          Finset.sum_congr rfl fun γ _ ↦ by rw [Real.rpow_sub hx.1 γ α]
        _ = (∑ γ ∈ S, a γ * x ^ γ) / x ^ α := by simp_rw [← mul_div_assoc, ← Finset.sum_div]
        _ = Real.log x := by
          rw [heq x hx, mul_div_cancel_left₀ (Real.log x) (Real.rpow_pos_of_pos hx.1 α).ne']
    obtain ⟨x, hx1, hx2⟩ := ((htend_log.eventually (lt_mem_nhds (sub_one_lt L))).and
      (Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (L - 1)))).exists
    linarith

/-- No finite pure power-law MSN ansatz can represent any nonzero scalar multiple
$C x^\alpha \log x$ ($C \ne 0$) on $(0, 1]$. -/
theorem not_exists_msnAnsatz_eq_mul_rpow_mul_log {C : ℝ} (hC : C ≠ 0) (α : ℝ) :
    ¬ ∃ (K : ℕ) (μ c : Fin K → ℝ),
      ∀ x ∈ Set.Ioc (0 : ℝ) 1, msnAnsatz μ c x = C * (x ^ α * Real.log x) := by
  rintro ⟨K, μ, c, heq⟩
  refine not_exists_msnAnsatz_eq_rpow_mul_log α ⟨K, μ, C⁻¹ • c, fun x hx ↦ ?_⟩
  rw [msnAnsatz_smul_coeff, heq x hx, inv_mul_cancel_left₀ hC]

/-- For every $\alpha \in \mathbb{R}$ and every $K$-term MSN ansatz, the extended supremum
approximation error on $(0, 1]$ against $x \mapsto x^\alpha \log x$ is strictly nonzero. -/
theorem supNormIoc_rpow_mul_log_sub_msnAnsatz_ne_zero (α : ℝ) {K : ℕ} (μ c : Fin K → ℝ) :
    supNormIoc (fun x ↦ x ^ α * Real.log x - msnAnsatz μ c x) ≠ 0 := by
  intro herr; rw [supNormIoc_sub_eq_zero_iff] at herr
  exact not_exists_msnAnsatz_eq_rpow_mul_log α ⟨K, μ, c, fun x hx ↦ (herr x hx).symm⟩

end LogarithmicSingularity

end Papers.arxiv_2601_22751
