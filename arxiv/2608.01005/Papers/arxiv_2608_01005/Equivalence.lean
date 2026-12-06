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

public import Papers.arxiv_2608_01005.MonotoneTM
public import Papers.arxiv_2608_01005.Semimeasure
public import Papers.arxiv_2608_01005.Universality

/-!
# Equivalence of Prior Classes and Canonical UTM Enumerations (Section 3.2)

This module formalizes Section 3.2 Corollaries 3.1.2–3.1.5 of Nathan Young, *"Hierarchical
Solomonoff Induction: An Unbounded Machine Learning Model"* (`arXiv:2608.01005v1`), together with
a computable UTM-only enumeration witnessing Corollary 3.1.2 domain equivalence:

- **Hyperprior domains and canonical UTM-only enumeration**: `ContainsAllUTMs`,
  `containsAllUTMs_enumMonotoneTM`, the computable strict-Wood-UTM enumeration `canonicalUTMEnum`
  (`isStrictWoodUTM_canonicalUTMEnum`, `isUniversalByAdjunction_canonicalUTMEnum`,
  `containsAllUTMs_canonicalUTMEnum`), and the pair-separation lemma
  `exists_ne_isSurjectiveTM_of_containsAllUTMs`.
- **Corollary 3.1.2**: `hsiPriorClassOf`, `hsiPriorClass`,
  `hsiPriorClassOf_eq_universalMixtureClassNonempty`, `hsiPriorClassOf_eq_hsiPriorClass`,
  explicit UTM-only vs. all-TMs equivalence `hsiPriorClassOf_canonicalUTMEnum_eq`, and conditioned
  hyperprior positivity `conditioned_weight_pos_of_isUniversalByAdjunction`.
- **Corollary 3.1.3**: `umOfUmClassNonempty`,
  `umOfUmClassNonempty_eq_universalMixtureClassNonempty`, and
  `universalMixture_umOfUm_solind_hsi_equiv` ($\mathcal{U}_\xi = \mathcal{U}_\Xi = \mathcal{U}_M =
  \mathcal{U}_\Eta$).
- **Corollary 3.1.4**:
  `universalMixtureClassNonempty_ssubset_optimalPriorClass`,
  `hsiPriorClass_ssubset_optimalPriorClass`, and `hsiPriorClassOf_ssubset_optimalPriorClass`
  ($\mathcal{U}_\Eta \subsetneq \mathcal{U}_\delta$).
- **Corollary 3.1.5**:
  `strictWoodUTMPriorClass_eq_solomonoffPriorClass`.

## Main declarations

- `Papers.arxiv_2608_01005.strictWoodUTMPriorClass_eq_solomonoffPriorClass`.
- `Papers.arxiv_2608_01005.ContainsAllUTMs`,
  `Papers.arxiv_2608_01005.containsAllUTMs_enumMonotoneTM`,
  `Papers.arxiv_2608_01005.canonicalUTMEnum`,
  `Papers.arxiv_2608_01005.isStrictWoodUTM_canonicalUTMEnum`,
  `Papers.arxiv_2608_01005.containsAllUTMs_canonicalUTMEnum`,
  `Papers.arxiv_2608_01005.exists_ne_isSurjectiveTM_of_containsAllUTMs`.
- `Papers.arxiv_2608_01005.hsiPriorClassOf`, `Papers.arxiv_2608_01005.hsiPriorClass`,
  `Papers.arxiv_2608_01005.hsiPriorClassOf_eq_universalMixtureClassNonempty`,
  `Papers.arxiv_2608_01005.hsiPriorClassOf_eq_hsiPriorClass`,
  `Papers.arxiv_2608_01005.hsiPriorClassOf_canonicalUTMEnum_eq`,
  `Papers.arxiv_2608_01005.conditioned_weight_pos_of_isUniversalByAdjunction`.
- `Papers.arxiv_2608_01005.umOfUmClassNonempty`,
  `Papers.arxiv_2608_01005.universalMixture_umOfUm_solind_hsi_equiv`,
  `Papers.arxiv_2608_01005.hsiPriorClass_ssubset_optimalPriorClass`,
  `Papers.arxiv_2608_01005.hsiPriorClassOf_ssubset_optimalPriorClass`.

## Source correspondence

Corresponds to `arXiv_version_1.tex` Section 3.2 (lines 308–331):
- Corollary 3.1.2: `ContainsAllUTMs`, `canonicalUTMEnum`,
  `containsAllUTMs_canonicalUTMEnum`, `hsiPriorClassOf_eq_universalMixtureClassNonempty`,
  `hsiPriorClassOf_eq_hsiPriorClass`, `hsiPriorClassOf_canonicalUTMEnum_eq`,
  `conditioned_weight_pos_of_isUniversalByAdjunction`.
- Corollary 3.1.3: `umOfUmClassNonempty`,
  `umOfUmClassNonempty_eq_universalMixtureClassNonempty`,
  `universalMixture_umOfUm_solind_hsi_equiv`.
- Corollary 3.1.4:
  `universalMixtureClassNonempty_ssubset_optimalPriorClass`,
  `hsiPriorClass_ssubset_optimalPriorClass`, `hsiPriorClassOf_ssubset_optimalPriorClass`.
- Corollary 3.1.5: `strictWoodUTMPriorClass_eq_solomonoffPriorClass`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_01005

/-! ### Corollary 3.1.5: Relaxing Wood et al.'s UTM Code Requirement -/

/-- **Corollary 3.1.5**: Relaxing Wood et al.'s requirement that a UTM
produce no output on inputs not beginning with any codeword `p i` does not change the class of
Solomonoff priors (`strictWoodUTMPriorClass = solomonoffPriorClass`). -/
theorem strictWoodUTMPriorClass_eq_solomonoffPriorClass :
    strictWoodUTMPriorClass = solomonoffPriorClass :=
  strictWoodUTMPriorClass_eq_universalMixtureClassNonempty.trans
    solomonoffPriorClass_eq_universalMixtureClassNonempty.symm

/-! ### Hyperprior Domains and Canonical UTM-Only Enumeration -/

/-- An indexed family `U : ℕ → MonotoneTM` of monotone Turing machines *contains all UTMs* (as a
hyperprior domain) if `i ↦ solomonoffSemimeasure (U i)` is a semimeasure enumeration and every UTM's
Solomonoff semimeasure appears in it up to nonempty-string equivalence. -/
@[expose, nolint defsWithUnderscore] def ContainsAllUTMs (U : ℕ → MonotoneTM) : Prop :=
  IsSemimeasureEnum (fun i ↦ solomonoffSemimeasure (U i)) ∧
    ∀ V : MonotoneTM, IsUniversalByAdjunction V →
      ∃ i : ℕ, EqOnNonempty (solomonoffSemimeasure (U i)) (solomonoffSemimeasure V)

/-- Definitional unfolding of `ContainsAllUTMs`. -/
lemma containsAllUTMs_def (U : ℕ → MonotoneTM) :
    ContainsAllUTMs U = (IsSemimeasureEnum (fun i ↦ solomonoffSemimeasure (U i)) ∧
      ∀ V : MonotoneTM, IsUniversalByAdjunction V →
        ∃ i : ℕ, EqOnNonempty (solomonoffSemimeasure (U i)) (solomonoffSemimeasure V)) := by rfl

/-- Logical characterization of `ContainsAllUTMs`. -/
@[simp, grind =] lemma containsAllUTMs_iff {U : ℕ → MonotoneTM} :
    ContainsAllUTMs U ↔ IsSemimeasureEnum (fun i ↦ solomonoffSemimeasure (U i)) ∧
      ∀ V : MonotoneTM, IsUniversalByAdjunction V →
        ∃ i : ℕ, EqOnNonempty (solomonoffSemimeasure (U i)) (solomonoffSemimeasure V) := Iff.rfl

/-- The canonical machine enumeration `enumMonotoneTM` contains all UTMs. -/
theorem containsAllUTMs_enumMonotoneTM : ContainsAllUTMs enumMonotoneTM := by
  refine ⟨isSemimeasureEnum_enumMonotoneTM, fun V _ ↦ ?_⟩
  obtain ⟨i, hi⟩ := exists_enumMonotoneTM_codingEquiv V
  exact ⟨i, fun x _ ↦ congr_fun (solomonoffSemimeasure_eq_of_codingEquiv hi) x⟩

/-- Every machine enumeration `U : ℕ → MonotoneTM` that contains all UTMs induces a semimeasure
enumeration containing all universal mixtures up to nonempty-string equivalence. -/
theorem ContainsAllUTMs.containsAllUniversalMixturesNonempty {U : ℕ → MonotoneTM}
    (hU : ContainsAllUTMs U) :
    ContainsAllUniversalMixturesNonempty (fun i ↦ solomonoffSemimeasure (U i)) := by
  refine ⟨hU.1, fun ξ hξ ↦ ?_⟩
  rw [← solomonoffPriorClass_eq_universalMixtureClassNonempty] at hξ
  rcases hξ with ⟨_, V, hV, heq⟩
  obtain ⟨i, hi⟩ := hU.2 V hV
  exact ⟨i, hi.trans heq.symm⟩

/-- Canonical UTM-only enumeration `canonicalUTMEnum : ℕ → MonotoneTM` whose `n`-th machine is the
padded strict Wood UTM `utmOfEnum (paddedEnumTM (enumMonotoneTM n.unpair.1) (n.unpair.2 + 1))`.
Every element of this enumeration is a strict Wood UTM, and every UTM's Solomonoff semimeasure
appears up to nonempty-string equivalence. -/
@[nolint defsWithUnderscore] def canonicalUTMEnum (n : ℕ) : MonotoneTM :=
  utmOfEnum (paddedEnumTM (enumMonotoneTM n.unpair.1) (n.unpair.2 + 1))
    (computable_paddedEnumTM_stepOutput (enumMonotoneTM n.unpair.1) (n.unpair.2 + 1))

/-- Definitional unfolding of `canonicalUTMEnum`. -/
lemma canonicalUTMEnum_def (n : ℕ) :
    canonicalUTMEnum n =
      utmOfEnum (paddedEnumTM (enumMonotoneTM n.unpair.1) (n.unpair.2 + 1))
        (computable_paddedEnumTM_stepOutput (enumMonotoneTM n.unpair.1) (n.unpair.2 + 1)) := by rfl

/-- Every machine `canonicalUTMEnum n` is a strict Wood et al. UTM. -/
theorem isStrictWoodUTM_canonicalUTMEnum (n : ℕ) : IsStrictWoodUTM (canonicalUTMEnum n) :=
  isStrictWoodUTM_utmOfEnum
    (computable_paddedEnumTM_stepOutput (enumMonotoneTM n.unpair.1) (n.unpair.2 + 1))
    (isTMEnumeration_paddedEnumTM (enumMonotoneTM n.unpair.1) (n.unpair.2 + 1))

/-- Every machine `canonicalUTMEnum n` is universal by adjunction. -/
theorem isUniversalByAdjunction_canonicalUTMEnum (n : ℕ) :
    IsUniversalByAdjunction (canonicalUTMEnum n) :=
  (isStrictWoodUTM_canonicalUTMEnum n).isUniversalByAdjunction

/-- Formula for `solomonoffSemimeasure (canonicalUTMEnum n) x` on nonempty binary strings `x ≠ []`.
-/
theorem solomonoffSemimeasure_canonicalUTMEnum_of_ne_nil (n : ℕ) {x : List Bool} (hx : x ≠ []) :
    solomonoffSemimeasure (canonicalUTMEnum n) x =
      (1 - (2 : ℝ)⁻¹ ^ (n.unpair.2 + 1)) * solomonoffSemimeasure (enumMonotoneTM n.unpair.1) x +
        (2 : ℝ)⁻¹ ^ (n.unpair.2 + 1) *
          semimeasureMixture (fun i ↦ solomonoffSemimeasure (enumMonotoneTM i)) geomWeight x := by
  rw [canonicalUTMEnum_def,
    solomonoffSemimeasure_utmOfEnum_of_ne_nil _ _ hx,
    semimeasureMixture_paddedEnumTM]

private lemma isLeftCE_ite_eq {α : Type*} [Primcodable α] {p : α → Prop} [DecidablePred p]
    {f g : α → ℝ} (hp : ComputablePred p) (hf : Computability.IsLeftCE f)
    (hg : Computability.IsLeftCE g) :
    Computability.IsLeftCE (fun a ↦ if p a then f a else g a) := by
  have hp_pair : ComputablePred (fun x : α × ℚ ↦ p x.1) := by
    rcases hp with ⟨_, hp_comp⟩
    exact ⟨inferInstance, hp_comp.comp Computable.fst⟩
  have h1 : REPred (fun x : α × ℚ ↦ p x.1 ∧ (x.2 : ℝ) < f x.1) := hp_pair.to_re.and hf
  have h2 : REPred (fun x : α × ℚ ↦ ¬ p x.1 ∧ (x.2 : ℝ) < g x.1) := hp_pair.not.to_re.and hg
  refine (h1.or h2).of_eq fun ⟨a, q⟩ ↦ ?_
  by_cases h : p a <;> simp [h]

private lemma isLeftCE_rat_mul_of_pos {α : Type*} [Primcodable α] {c : α → ℚ} {f : α → ℝ}
    (hc : Computable c) (hc_pos : ∀ a, 0 < c a) (hf : Computability.IsLeftCE f) :
    Computability.IsLeftCE (fun a ↦ (c a : ℝ) * f a) := by
  have hdiv : Computable (fun p : α × ℚ ↦ p.2 / c p.1) :=
    Computability.computable_rat_div.comp Computable.snd (hc.comp Computable.fst)
  refine (Partrec.comp hf (Computable.fst.pair hdiv)).of_eq fun ⟨a, q⟩ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Rat.cast_div, div_lt_iff₀' (Rat.cast_pos.mpr (hc_pos a))]

private lemma half_pow_succ_pos_rat (k : ℕ) : (0 : ℚ) < (2 : ℚ)⁻¹ ^ (k + 1) :=
  pow_pos (by norm_num) (k + 1)

private lemma half_pow_succ_lt_one_rat (k : ℕ) : (2 : ℚ)⁻¹ ^ (k + 1) < 1 := by
  rw [pow_succ']
  have hle : (2 : ℚ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  linarith

/-- The Solomonoff semimeasures of `canonicalUTMEnum` form a uniformly left-c.e. semimeasure
enumeration (`IsSemimeasureEnum`). -/
theorem isSemimeasureEnum_canonicalUTMEnum :
    IsSemimeasureEnum (fun n ↦ solomonoffSemimeasure (canonicalUTMEnum n)) := by
  rw [isSemimeasureEnum_iff]
  refine ⟨fun n ↦ isEnumerableSemimeasure_solomonoffSemimeasure (canonicalUTMEnum n), ?_⟩
  let ξ_TM := semimeasureMixture (fun i ↦ solomonoffSemimeasure (enumMonotoneTM i)) geomWeight
  have hξ_TM : IsEnumerableSemimeasure ξ_TM :=
    isEnumerableSemimeasure_semimeasureMixture isSemimeasureEnum_enumMonotoneTM
      isMixtureWeight_geomWeight
  have hδ_comp : Computable (fun p : ℕ × List Bool ↦ (2 : ℚ)⁻¹ ^ (p.1.unpair.2 + 1)) :=
    Computability.computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹)
      (Primrec.succ.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))).to_comp
  have h1δ_comp : Computable (fun p : ℕ × List Bool ↦ 1 - (2 : ℚ)⁻¹ ^ (p.1.unpair.2 + 1)) :=
    Computability.computable_rat_sub.comp (Computable.const (1 : ℚ)) hδ_comp
  have hf₁ : Computable (fun p : ℕ × List Bool ↦ (p.1.unpair.1, p.2)) :=
    ((Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)).pair Primrec.snd).to_comp
  have hterm₁ := isLeftCE_rat_mul_of_pos h1δ_comp
    (fun p ↦ sub_pos.mpr (half_pow_succ_lt_one_rat p.1.unpair.2))
    (isLeftCE_enumMonotoneTM_solomonoffSemimeasure.comp hf₁)
  have hterm₂ := isLeftCE_rat_mul_of_pos hδ_comp
    (fun p ↦ half_pow_succ_pos_rat p.1.unpair.2)
    (hξ_TM.isLeftCE.comp Computable.snd)
  have hnil : ComputablePred (fun p : ℕ × List Bool ↦ p.2 = []) :=
    (Primrec.eq.comp Primrec.snd (Primrec.const ([] : List Bool))).computablePred
  have hone : Computability.IsLeftCE (fun _ : ℕ × List Bool ↦ (1 : ℝ)) := by
    simpa using (Computability.isLeftCEReal_ratCast (1 : ℚ)).isLeftCE_const
  have hce := isLeftCE_ite_eq hnil hone (hterm₁.add hterm₂)
  refine hce.of_eq fun ⟨⟨n, x⟩, q⟩ ↦ ?_
  dsimp only [Function.comp_apply]
  by_cases hx : x = []
  · subst hx; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (hx h).elim,
      solomonoffSemimeasure_canonicalUTMEnum_of_ne_nil n hx]
    dsimp only [ξ_TM]
    push_cast
    rfl

/-- The UTM-only enumeration `canonicalUTMEnum` contains all UTMs up to nonempty-string equivalence
(`ContainsAllUTMs canonicalUTMEnum`). -/
theorem containsAllUTMs_canonicalUTMEnum : ContainsAllUTMs canonicalUTMEnum := by
  refine ⟨isSemimeasureEnum_canonicalUTMEnum, fun V hV ↦ ?_⟩
  have hmem :=
    solomonoffSemimeasure_mem_universalMixtureClassNonempty_of_isUniversalByAdjunction hV
  obtain ⟨e, k, heq⟩ := exists_paddedEnumTM_eqOnNonempty_of_mem_universalMixtureClassNonempty hmem
  refine ⟨Nat.pair e k, fun x hx ↦ ?_⟩
  have hpair : canonicalUTMEnum (Nat.pair e k) =
      utmOfEnum (paddedEnumTM (enumMonotoneTM e) (k + 1))
        (computable_paddedEnumTM_stepOutput (enumMonotoneTM e) (k + 1)) := by
    simp [canonicalUTMEnum_def]
  rw [hpair, heq x hx]

/-- Any machine enumeration `U : ℕ → MonotoneTM` containing all UTMs contains at least two
distinct indices whose machines are surjective; in particular, for any index `j₀ : ℕ`, there exists
`j₁ ≠ j₀` with `IsSurjectiveTM (U j₁)`. -/
theorem exists_ne_isSurjectiveTM_of_containsAllUTMs {U : ℕ → MonotoneTM}
    (hU : ContainsAllUTMs U) (j₀ : ℕ) :
    ∃ j₁ : ℕ, j₁ ≠ j₀ ∧ IsSurjectiveTM (U j₁) := by
  obtain ⟨e₀, he₀⟩ := exists_enumMonotoneTM_codingEquiv silentTM
  have hsilent : solomonoffSemimeasure (enumMonotoneTM e₀) [false] = 0 := by
    rw [congr_fun (solomonoffSemimeasure_eq_of_codingEquiv he₀) [false],
      solomonoffSemimeasure_silentTM_of_ne_nil (by decide)]
  let V₁ := canonicalUTMEnum (Nat.pair e₀ 0)
  let V₂ := canonicalUTMEnum (Nat.pair e₀ 1)
  have hV₁ : IsUniversalByAdjunction V₁ := isUniversalByAdjunction_canonicalUTMEnum _
  have hV₂ : IsUniversalByAdjunction V₂ := isUniversalByAdjunction_canonicalUTMEnum _
  obtain ⟨i₁, hi₁⟩ := hU.2 V₁ hV₁
  obtain ⟨i₂, hi₂⟩ := hU.2 V₂ hV₂
  have hξ_pos : 0 <
      semimeasureMixture (fun i ↦ solomonoffSemimeasure (enumMonotoneTM i)) geomWeight [false] := by
    obtain ⟨eid, heid⟩ := exists_enumMonotoneTM_codingEquiv identityTM
    have hterm : 0 < geomWeight eid * solomonoffSemimeasure (enumMonotoneTM eid) [false] := by
      rw [congr_fun (solomonoffSemimeasure_eq_of_codingEquiv heid) [false],
        solomonoffSemimeasure_identityTM]
      exact mul_pos (isMixtureWeight_geomWeight.pos eid) (by norm_num)
    have hle := (summable_semimeasureMixture
      (fun i ↦ isSemimeasure_solomonoffSemimeasure (enumMonotoneTM i))
      isMixtureWeight_geomWeight [false]).sum_le_tsum {eid}
      fun j _ ↦ mul_nonneg (isMixtureWeight_geomWeight.nonneg j)
        (solomonoffSemimeasure_nonneg _ _)
    rw [Finset.sum_singleton] at hle
    rw [semimeasureMixture_def]
    exact hterm.trans_le hle
  have hne : i₁ ≠ i₂ := by
    intro hEq
    have hf : ([false] : List Bool) ≠ [] := by decide
    have hval₁ : solomonoffSemimeasure V₁ [false] =
        (2 : ℝ)⁻¹ * semimeasureMixture
          (fun i ↦ solomonoffSemimeasure (enumMonotoneTM i)) geomWeight [false] := by
      rw [solomonoffSemimeasure_canonicalUTMEnum_of_ne_nil _ hf, Nat.unpair_pair, hsilent]
      ring
    have hval₂ : solomonoffSemimeasure V₂ [false] =
        (4 : ℝ)⁻¹ * semimeasureMixture
          (fun i ↦ solomonoffSemimeasure (enumMonotoneTM i)) geomWeight [false] := by
      rw [solomonoffSemimeasure_canonicalUTMEnum_of_ne_nil _ hf, Nat.unpair_pair, hsilent]
      ring
    have hsame : solomonoffSemimeasure V₁ [false] = solomonoffSemimeasure V₂ [false] := by
      rw [← hi₁ [false] hf, hEq, hi₂ [false] hf]
    rw [hval₁, hval₂] at hsame
    linarith
  have hsurj_of : ∀ {i : ℕ} {V : MonotoneTM}, IsUniversalByAdjunction V →
      EqOnNonempty (solomonoffSemimeasure (U i)) (solomonoffSemimeasure V) →
      IsSurjectiveTM (U i) := by
    intro i V hV heq
    rw [isSurjectiveTM_iff_solomonoffSemimeasure_pos]
    intro x
    by_cases hx : x = []
    · subst hx; simp
    · rw [heq x hx]
      exact isSurjectiveTM_iff_solomonoffSemimeasure_pos.mp hV.isOptimalTM.isSurjectiveTM x
  by_cases h1 : i₁ = j₀
  · exact ⟨i₂, fun h2 ↦ hne (h1.trans h2.symm), hsurj_of hV₂ hi₂⟩
  · exact ⟨i₁, h1, hsurj_of hV₁ hi₁⟩

/-! ### Corollaries 3.1.2, 3.1.3, and 3.1.4 -/

/-- The class of Hierarchical Solomonoff Induction (HSI) priors over a machine enumeration
`U : ℕ → MonotoneTM`, up to nonempty-string equivalence. -/
@[expose, nolint defsWithUnderscore]
noncomputable def hsiPriorClassOf (U : ℕ → MonotoneTM) : Set (List Bool → ℝ) :=
  mixtureClassOfNonempty (fun i ↦ solomonoffSemimeasure (U i))

/-- Definitional unfolding of `hsiPriorClassOf`. -/
lemma hsiPriorClassOf_def (U : ℕ → MonotoneTM) :
    hsiPriorClassOf U = mixtureClassOfNonempty (fun i ↦ solomonoffSemimeasure (U i)) := by rfl

/-- Membership characterization for `hsiPriorClassOf U`. -/
@[simp, grind =] lemma mem_hsiPriorClassOf_iff {U : ℕ → MonotoneTM} {μ : List Bool → ℝ} :
    μ ∈ hsiPriorClassOf U ↔
      μ ∈ mixtureClassOfNonempty (fun i ↦ solomonoffSemimeasure (U i)) := Iff.rfl

/-- The canonical class $\mathcal{U}_\Eta$ of HSI priors over `enumMonotoneTM`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def hsiPriorClass : Set (List Bool → ℝ) :=
  hsiPriorClassOf enumMonotoneTM

/-- Definitional unfolding of `hsiPriorClass`. -/
lemma hsiPriorClass_def : hsiPriorClass = hsiPriorClassOf enumMonotoneTM := by rfl

/-- Membership characterization for `hsiPriorClass`. -/
@[simp, grind =] lemma mem_hsiPriorClass_iff {μ : List Bool → ℝ} :
    μ ∈ hsiPriorClass ↔ μ ∈ hsiPriorClassOf enumMonotoneTM := Iff.rfl

/-- **Corollary 3.1.2 (universal mixture form)**: For any
machine enumeration `U : ℕ → MonotoneTM` whose domain includes all UTMs (`ContainsAllUTMs U`), the
class of HSI priors `hsiPriorClassOf U` equals `universalMixtureClassNonempty`. -/
theorem hsiPriorClassOf_eq_universalMixtureClassNonempty {U : ℕ → MonotoneTM}
    (hU : ContainsAllUTMs U) :
    hsiPriorClassOf U = universalMixtureClassNonempty :=
  mixtureClassOfNonempty_eq_universalMixtureClassNonempty hU.containsAllUniversalMixturesNonempty

/-- The canonical HSI prior class `hsiPriorClass` equals `universalMixtureClassNonempty`. -/
theorem hsiPriorClass_eq_universalMixtureClassNonempty :
    hsiPriorClass = universalMixtureClassNonempty :=
  hsiPriorClassOf_eq_universalMixtureClassNonempty containsAllUTMs_enumMonotoneTM

/-- **Corollary 3.1.2 (domain invariance form)**: The class of
HSI priors `hsiPriorClassOf U` is identical across all hyperprior domains `U : ℕ → MonotoneTM` that
include all UTMs (`hsiPriorClassOf U = hsiPriorClass`). -/
theorem hsiPriorClassOf_eq_hsiPriorClass {U : ℕ → MonotoneTM} (hU : ContainsAllUTMs U) :
    hsiPriorClassOf U = hsiPriorClass :=
  (hsiPriorClassOf_eq_universalMixtureClassNonempty hU).trans
    hsiPriorClass_eq_universalMixtureClassNonempty.symm

/-- **Corollary 3.1.2 (UTM-only vs. all-TMs non-vacuity witness)**: The HSI prior class over the
strict-Wood-UTM-only enumeration `canonicalUTMEnum` equals the HSI prior class over the enumeration
`enumMonotoneTM` of all monotone Turing machines. -/
theorem hsiPriorClassOf_canonicalUTMEnum_eq :
    hsiPriorClassOf canonicalUTMEnum = hsiPriorClassOf enumMonotoneTM :=
  hsiPriorClassOf_eq_hsiPriorClass containsAllUTMs_canonicalUTMEnum

/-- For any surjective monotone Turing machine `U` and finite dataset `X : List (List Bool)`, the
dataset likelihood $\prod_{x \in X} P_U(x)$ is strictly positive. -/
theorem dataset_prod_solomonoffSemimeasure_pos_of_isSurjectiveTM {U : MonotoneTM}
    (hU : IsSurjectiveTM U) (X : List (List Bool)) :
    0 < (X.map (solomonoffSemimeasure U)).prod := by
  induction X with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons]
    exact mul_pos (isSurjectiveTM_iff_solomonoffSemimeasure_pos.mp hU x) ih

/-- **Corollary 3.1.2 (conditioned hyperprior positivity)**:
For any UTM `U`, positive initial weight `η > 0`, and finite dataset `X : List (List Bool)`, the
conditioned weight $\Eta(U \mid X) = \eta \prod_{x \in X} P_U(x)$ is strictly positive. -/
theorem conditioned_weight_pos_of_isUniversalByAdjunction {U : MonotoneTM}
    (hU : IsUniversalByAdjunction U) {η : ℝ} (hη : 0 < η) (X : List (List Bool)) :
    0 < η * (X.map (solomonoffSemimeasure U)).prod :=
  mul_pos hη (dataset_prod_solomonoffSemimeasure_pos_of_isSurjectiveTM
    hU.isOptimalTM.isSurjectiveTM X)

/-- The class $\mathcal{U}_\Xi$ of universal mixtures of universal mixtures up to nonempty-string
equivalence. -/
@[expose, nolint defsWithUnderscore]
def umOfUmClassNonempty : Set (List Bool → ℝ) :=
  {Ξ | ∃ ν : ℕ → List Bool → ℝ, ContainsAllUniversalMixturesNonempty ν ∧
    (∀ i : ℕ, ν i ∈ universalMixtureClassNonempty) ∧ Ξ ∈ mixtureClassOfNonempty ν}

/-- Definitional unfolding of `umOfUmClassNonempty`. -/
lemma umOfUmClassNonempty_def :
    umOfUmClassNonempty = {Ξ | ∃ ν : ℕ → List Bool → ℝ, ContainsAllUniversalMixturesNonempty ν ∧
      (∀ i : ℕ, ν i ∈ universalMixtureClassNonempty) ∧ Ξ ∈ mixtureClassOfNonempty ν} := by rfl

/-- Membership characterization for `umOfUmClassNonempty`. -/
@[simp, grind =] lemma mem_umOfUmClassNonempty_iff {Ξ : List Bool → ℝ} :
    Ξ ∈ umOfUmClassNonempty ↔ ∃ ν : ℕ → List Bool → ℝ, ContainsAllUniversalMixturesNonempty ν ∧
      (∀ i : ℕ, ν i ∈ universalMixtureClassNonempty) ∧ Ξ ∈ mixtureClassOfNonempty ν := Iff.rfl

/-- The class $\mathcal{U}_\Xi$ of universal mixtures of universal mixtures up to nonempty-string
equivalence coincides with `universalMixtureClassNonempty`. -/
theorem umOfUmClassNonempty_eq_universalMixtureClassNonempty :
    umOfUmClassNonempty = universalMixtureClassNonempty := by
  refine Set.Subset.antisymm (fun Ξ ⟨ν, hν, _, hΞ⟩ ↦ ?_) (fun ξ hξ ↦ ?_)
  · rwa [mixtureClassOfNonempty_eq_universalMixtureClassNonempty hν] at hΞ
  · have hcan : ContainsAllUniversalMixturesNonempty canonicalUMEnum := by
      refine ⟨isUniversalMixtureEnum_canonicalUMEnum.1, fun μ hμ ↦ ?_⟩
      have hμ_enum := isEnumerableSemimeasure_of_mem_universalMixtureClassNonempty hμ
      rcases (mem_universalMixtureClassNonempty_iff_normalizeRoot hμ_enum).mp hμ with
        ⟨μ₀, hμ₀, heq₀⟩
      obtain ⟨i, hi⟩ := isUniversalMixtureEnum_canonicalUMEnum.2.2 μ₀ hμ₀
      exact ⟨i, fun x hx ↦ by rw [congr_fun hi x, heq₀ x hx]⟩
    refine ⟨canonicalUMEnum, hcan,
      fun i ↦ subset_universalMixtureClassNonempty (isUniversalMixtureEnum_canonicalUMEnum.2.1 i),
      ?_⟩
    rwa [mixtureClassOfNonempty_eq_universalMixtureClassNonempty hcan]

/-- **Corollary 3.1.3**: The classes $\mathcal{U}_\xi$ of
universal mixtures (`universalMixtureClassNonempty`), $\mathcal{U}_\Xi$ of universal mixtures of
universal mixtures (`umOfUmClassNonempty`), $\mathcal{U}_M$ of Solomonoff priors
(`solomonoffPriorClass`), and $\mathcal{U}_\Eta$ of HSI priors (`hsiPriorClass`) are all equal. -/
theorem universalMixture_umOfUm_solind_hsi_equiv :
    universalMixtureClassNonempty = umOfUmClassNonempty ∧
      universalMixtureClassNonempty = solomonoffPriorClass ∧
      universalMixtureClassNonempty = hsiPriorClass :=
  ⟨umOfUmClassNonempty_eq_universalMixtureClassNonempty.symm,
    solomonoffPriorClass_eq_universalMixtureClassNonempty.symm,
    hsiPriorClass_eq_universalMixtureClassNonempty.symm⟩

/-- `universalMixtureClassNonempty` ($\mathcal{U}_\xi$) is a strict subset of `optimalPriorClass`
($\mathcal{U}_\delta$). -/
theorem universalMixtureClassNonempty_ssubset_optimalPriorClass :
    universalMixtureClassNonempty ⊂ optimalPriorClass := by
  rw [optimalPriorClass_eq_setOf_isUniversallyDominantSemimeasure,
    Set.ssubset_iff_of_subset
      (fun _ h ↦ isUniversallyDominantSemimeasure_of_mem_universalMixtureClassNonempty h)]
  exact ⟨dominantNonMixtureSemimeasure,
    isUniversallyDominantSemimeasure_dominantNonMixtureSemimeasure,
    not_mem_universalMixtureClassNonempty_dominantNonMixtureSemimeasure⟩

/-- **Corollary 3.1.4**: The class $\mathcal{U}_\Eta$ of HSI
priors (`hsiPriorClass`) is a strict subset of the class $\mathcal{U}_\delta$ of Solomonoff
semimeasures over optimal monotone Turing machines (`optimalPriorClass`). -/
theorem hsiPriorClass_ssubset_optimalPriorClass :
    hsiPriorClass ⊂ optimalPriorClass := by
  rw [hsiPriorClass_eq_universalMixtureClassNonempty]
  exact universalMixtureClassNonempty_ssubset_optimalPriorClass

/-- **Corollary 3.1.4 (arbitrary hyperprior domain form)**: For
any machine enumeration `U : ℕ → MonotoneTM` containing all UTMs, `hsiPriorClassOf U` is a strict
subset of `optimalPriorClass`. -/
theorem hsiPriorClassOf_ssubset_optimalPriorClass {U : ℕ → MonotoneTM}
    (hU : ContainsAllUTMs U) :
    hsiPriorClassOf U ⊂ optimalPriorClass := by
  rw [hsiPriorClassOf_eq_universalMixtureClassNonempty hU]
  exact universalMixtureClassNonempty_ssubset_optimalPriorClass

end Papers.arxiv_2608_01005
