module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from:
   Moses Charikar, Prasanna Ramakrishnan, Kangning Wang,
   "An Exposition of Five Candidates Suffice for a Majority",
   arXiv:2606.14666 (v2), https://arxiv.org/abs/2606.14666.
   Original paper copyright (c) 2026 Moses Charikar, Prasanna Ramakrishnan, Kangning Wang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2606_14666.Election
public import Papers.arxiv_2606_14666.KeyLemma
public import Papers.arxiv_2606_14666.CommitteeBound
public import Papers.arxiv_2606_14666.StabilityRecurrence

/-!
# Approximately Stable Committees (`arXiv:2606.14666`)

Formalization of Theorem `thm:apx-stable` and the recursive committee-selection proof sketch from
Section 3 (`main.tex`, lines 399–415) of Moses Charikar, Prasanna Ramakrishnan, and Kangning Wang,
*An Exposition of Five Candidates Suffice for a Majority* (`arXiv:2606.14666v2`).

## Main declarations

- **Election minimax and worst-case stability**:
  - `Papers.arxiv_2606_14666.electionOptStability`,
    `Papers.arxiv_2606_14666.electionOptStability_def`,
    `Papers.arxiv_2606_14666.electionOptStability_attained`,
    `Papers.arxiv_2606_14666.worstCaseStability`,
    `Papers.arxiv_2606_14666.worstCaseStability_def`,
    `Papers.arxiv_2606_14666.worstCaseStability_zero`,
    `Papers.arxiv_2606_14666.electionOptStability_le_worstCaseStability`,
    `Papers.arxiv_2606_14666.worstCaseStability_rec_le`,
    `Papers.arxiv_2606_14666.worstCaseStability_rec_le_sInf`,
    `Papers.arxiv_2606_14666.worstCaseStability_le_alphaRec`.
- **Recursive committee existence (`thm:apx-stable`)**:
  - `Papers.arxiv_2606_14666.exists_committee_card_le_alphaRec`,
    `Papers.arxiv_2606_14666.exists_committee_card_le_optimalStabilityConst_div`,
    `Papers.arxiv_2606_14666.exists_committee_card_le_approx_bound`.

## Source correspondence

- Section 3 (`main.tex`, lines 407–413 — worst-case minimax function $\alpha(k)$, base value
  $\alpha(0) = 1$, and recursive committee construction establishing
  $\alpha(k) \le \min_{1 \le \ell \le k,\, t \in [0, 1]} (1 - t + \alpha(k - \ell) t^\ell)$):
  `Papers.arxiv_2606_14666.electionOptStability`,
  `Papers.arxiv_2606_14666.worstCaseStability`,
  `Papers.arxiv_2606_14666.worstCaseStability_zero`,
  `Papers.arxiv_2606_14666.worstCaseStability_rec_le`,
  `Papers.arxiv_2606_14666.worstCaseStability_rec_le_sInf`,
  `Papers.arxiv_2606_14666.worstCaseStability_le_alphaRec`,
  `Papers.arxiv_2606_14666.exists_committee_card_le_alphaRec`.
- Section 3 (`main.tex`, lines 399–402, `thm:apx-stable` — every election admits a committee $S$
  of size at most $k$ with $\frac{1}{n}|a \succ S| \le \frac{4.910\dots}{k}$):
  `Papers.arxiv_2606_14666.exists_committee_card_le_optimalStabilityConst_div`,
  `Papers.arxiv_2606_14666.exists_committee_card_le_approx_bound`.

## Formalization notes

- See `RecurrenceLowerBound.lean` and `README.md#formalization-notes` for the proof-sketch constant
  note at line 414:
  the recurrence yields $c^* / k$ with $c^* = (u^*)^2 / (u^* - 1) = 4.91081496\ldots \in
  (4.9108, 4.91085)$, matching the $\frac{4.910\dots}{k}$ bound of `thm:apx-stable`.
-/

@[expose] public section

namespace Papers.arxiv_2606_14666

section ElectionMinimax

private noncomputable def electionBeatSup {V C : Type*} [Fintype V] [Fintype C]
    (pref : V → LinearOrder C) (S : Finset C) : ℝ :=
  if h : (Finset.univ : Finset C).Nonempty
  then Finset.univ.sup' h (fun a ↦ committeeBeatFrac pref a S)
  else 0

private lemma electionBeatSup_nonneg {V C : Type*} [Fintype V] [Fintype C]
    (pref : V → LinearOrder C) (S : Finset C) :
    0 ≤ electionBeatSup pref S := by
  dsimp [electionBeatSup]
  split_ifs with h
  · obtain ⟨a, _⟩ := h
    exact (committeeBeatFrac_nonneg pref a S).trans
      (Finset.le_sup' (fun c ↦ committeeBeatFrac pref c S) (Finset.mem_univ a))
  · exact le_rfl

private lemma committeeBeatFrac_le_electionBeatSup {V C : Type*} [Fintype V] [Fintype C]
    (pref : V → LinearOrder C) (S : Finset C) (a : C) :
    committeeBeatFrac pref a S ≤ electionBeatSup pref S := by
  dsimp [electionBeatSup]
  split_ifs with h
  · exact Finset.le_sup' (fun c ↦ committeeBeatFrac pref c S) (Finset.mem_univ a)
  · exact False.elim (h ⟨a, Finset.mem_univ a⟩)

private lemma electionBeatSup_le_iff {V C : Type*} [Fintype V] [Fintype C]
    (pref : V → LinearOrder C) (S : Finset C) {x : ℝ} (hx : 0 ≤ x) :
    electionBeatSup pref S ≤ x ↔ ∀ a : C, committeeBeatFrac pref a S ≤ x := by
  constructor
  · intro h a
    exact (committeeBeatFrac_le_electionBeatSup pref S a).trans h
  · intro h
    dsimp [electionBeatSup]
    split_ifs with hne
    · exact Finset.sup'_le hne _ fun a _ ↦ h a
    · exact hx

/-- Optimal worst-candidate beat fraction achievable in an election `(V, C, pref)` by a
committee $S \subseteq C$ of size at most $k$. -/
noncomputable def electionOptStability {V C : Type*} [Fintype V]
    (pref : V → LinearOrder C) (k : ℕ) : ℝ :=
  sInf {x : ℝ | 0 ≤ x ∧ ∃ S : Finset C, S.card ≤ k ∧ ∀ a : C, committeeBeatFrac pref a S ≤ x}

/-- Definitional unfolding of `electionOptStability`. -/
lemma electionOptStability_def {V C : Type*} [Fintype V]
    (pref : V → LinearOrder C) (k : ℕ) :
    electionOptStability pref k =
      sInf {x : ℝ | 0 ≤ x ∧ ∃ S : Finset C, S.card ≤ k ∧
        ∀ a : C, committeeBeatFrac pref a S ≤ x} :=
  rfl

private lemma electionOptStability_nonneg {V C : Type*} [Fintype V]
    (pref : V → LinearOrder C) (k : ℕ) :
    0 ≤ electionOptStability pref k := by
  rw [electionOptStability_def]
  refine le_csInf ?_ fun x hx ↦ hx.1
  by_cases hV : Nonempty V
  · exact ⟨1, zero_le_one, ∅, by simp, fun a ↦ committeeBeatFrac_le_one pref a ∅⟩
  · rw [not_nonempty_iff] at hV
    refine ⟨0, le_rfl, ∅, by simp, fun a ↦ ?_⟩
    rw [committeeBeatFrac_def]
    simp [Fintype.card_eq_zero]

private lemma electionOptStability_le_of_exists {V C : Type*} [Fintype V]
    (pref : V → LinearOrder C) (k : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (hS : ∃ S : Finset C, S.card ≤ k ∧ ∀ a : C, committeeBeatFrac pref a S ≤ x) :
    electionOptStability pref k ≤ x := by
  rw [electionOptStability_def]
  exact csInf_le ⟨0, fun _ hy ↦ hy.1⟩ ⟨hx, hS⟩

private lemma electionOptStability_le_one {V C : Type*} [Fintype V] [Nonempty V]
    (pref : V → LinearOrder C) (k : ℕ) :
    electionOptStability pref k ≤ 1 :=
  electionOptStability_le_of_exists pref k zero_le_one
    ⟨∅, by simp, fun a ↦ committeeBeatFrac_le_one pref a ∅⟩

/-- Every finite election admits a committee of size at most $k$ attaining
`electionOptStability`. -/
theorem electionOptStability_attained {V C : Type*} [Fintype V] [Finite C]
    (pref : V → LinearOrder C) (k : ℕ) :
    ∃ S : Finset C, S.card ≤ k ∧
      ∀ a : C, committeeBeatFrac pref a S ≤ electionOptStability pref k := by
  classical
  let _ := Fintype.ofFinite C
  let F : Finset (Finset C) := Finset.univ.filter fun S ↦ S.card ≤ k
  have hF_ne : F.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, by simp⟩⟩
  obtain ⟨S₀, hS₀_mem, hS₀_min⟩ := Finset.exists_min_image F (electionBeatSup pref) hF_ne
  have hS₀_card : S₀.card ≤ k := (Finset.mem_filter.mp hS₀_mem).2
  have hle : electionBeatSup pref S₀ ≤ electionOptStability pref k := by
    rw [electionOptStability_def]
    refine le_csInf ⟨electionBeatSup pref S₀, electionBeatSup_nonneg pref S₀, S₀, hS₀_card,
      fun a ↦ committeeBeatFrac_le_electionBeatSup pref S₀ a⟩ ?_
    rintro x ⟨hx, S, hS_card, hS_le⟩
    have hS_mem : S ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS_card⟩
    exact (hS₀_min S hS_mem).trans ((electionBeatSup_le_iff pref S hx).mpr hS_le)
  exact ⟨S₀, hS₀_card, fun a ↦ (committeeBeatFrac_le_electionBeatSup pref S₀ a).trans hle⟩

@[instance_reducible]
private def mapPref {V₁ V₂ C₁ C₂ : Type*} (eV : V₁ ≃ V₂) (eC : C₁ ≃ C₂)
    (pref : V₁ → LinearOrder C₁) (v₂ : V₂) : LinearOrder C₂ :=
  let _ := pref (eV.symm v₂)
  LinearOrder.lift' eC.symm eC.symm.injective

private lemma committeeBeatFrac_mapPref {V₁ V₂ C₁ C₂ : Type*} [Fintype V₁] [Fintype V₂]
    (eV : V₁ ≃ V₂) (eC : C₁ ≃ C₂) (pref : V₁ → LinearOrder C₁)
    (a : C₁) (S : Finset C₂) :
    committeeBeatFrac pref a (S.map eC.symm.toEmbedding) =
      committeeBeatFrac (mapPref eV eC pref) (eC a) S := by
  rw [committeeBeatFrac_def, committeeBeatFrac_def, Fintype.card_congr eV]
  congr 1
  congr 1
  refine Finset.card_bij (fun v₁ _ ↦ eV v₁) ?_ ?_ ?_
  · intro v₁ hv₁
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, prefersCommittee_def] at hv₁ ⊢
    intro b₂ hb₂
    have h1 := hv₁ (eC.symm b₂) (Finset.mem_map.mpr ⟨b₂, hb₂, rfl⟩)
    unfold mapPref
    change @LT.lt C₁ (pref (eV.symm (eV v₁))).toLT (eC.symm b₂) (eC.symm (eC a))
    rw [eV.symm_apply_apply, eC.symm_apply_apply]
    exact h1
  · intro v₁ _ v₁' _ h
    exact eV.injective h
  · intro v₂ hv₂
    refine ⟨eV.symm v₂, ?_, eV.apply_symm_apply v₂⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, prefersCommittee_def] at hv₂ ⊢
    intro b₁ hb₁
    obtain ⟨b₂, hb₂, rfl⟩ := Finset.mem_map.mp hb₁
    have h2 := hv₂ b₂ hb₂
    unfold mapPref at h2
    change @LT.lt C₁ (pref (eV.symm v₂)).toLT (eC.symm b₂) (eC.symm (eC a)) at h2
    rw [eC.symm_apply_apply] at h2
    exact h2

private lemma electionOptStability_le_mapPref {V₁ V₂ C₁ C₂ : Type*} [Fintype V₁] [Fintype V₂]
    [Finite C₂] (eV : V₁ ≃ V₂) (eC : C₁ ≃ C₂)
    (pref : V₁ → LinearOrder C₁) (k : ℕ) :
    electionOptStability pref k ≤ electionOptStability (mapPref eV eC pref) k := by
  obtain ⟨S₂, hS₂_card, hS₂_le⟩ := electionOptStability_attained (mapPref eV eC pref) k
  refine electionOptStability_le_of_exists pref k
    (electionOptStability_nonneg (mapPref eV eC pref) k) ⟨S₂.map eC.symm.toEmbedding, ?_, ?_⟩
  · simpa using hS₂_card
  · intro a
    rw [committeeBeatFrac_mapPref eV eC pref a S₂]
    exact hS₂_le (eC a)

/-- The worst-case optimal beat fraction $\alpha(k)$ over all finite nonempty elections
(Section 3, `main.tex`, line 407). -/
noncomputable def worstCaseStability (k : ℕ) : ℝ :=
  ⨆ e : Σ (n : ℕ+) (m : ℕ), (Fin n → LinearOrder (Fin m)), electionOptStability e.2.2 k

/-- Definitional unfolding of `worstCaseStability`. -/
lemma worstCaseStability_def (k : ℕ) :
    worstCaseStability k =
      ⨆ e : Σ (n : ℕ+) (m : ℕ), (Fin n → LinearOrder (Fin m)), electionOptStability e.2.2 k :=
  rfl

private lemma bddAbove_worstCaseStability (k : ℕ) :
    BddAbove (Set.range fun e : Σ (n : ℕ+) (m : ℕ), (Fin n → LinearOrder (Fin m)) ↦
      electionOptStability e.2.2 k) :=
  ⟨1, Set.forall_mem_range.mpr fun _ ↦ electionOptStability_le_one _ k⟩

private lemma worstCaseStability_nonneg (k : ℕ) : 0 ≤ worstCaseStability k := by
  let e₀ : Σ (n : ℕ+) (m : ℕ), (Fin n → LinearOrder (Fin m)) :=
    ⟨1, 1, fun _ ↦ inferInstance⟩
  exact (electionOptStability_nonneg e₀.2.2 k).trans
    (le_ciSup (bddAbove_worstCaseStability k) e₀)

/-- Base value $\alpha(0) = 1$ (Section 3, `main.tex`, line 409). -/
theorem worstCaseStability_zero : worstCaseStability 0 = 1 := by
  let _ : Nonempty (Σ (n : ℕ+) (m : ℕ), (Fin n → LinearOrder (Fin m))) :=
    ⟨⟨1, 1, fun _ ↦ inferInstance⟩⟩
  refine le_antisymm (ciSup_le fun e ↦ electionOptStability_le_one e.2.2 0) ?_
  let pref₀ : Fin (1 : ℕ+) → LinearOrder (Fin 1) := fun _ ↦ inferInstance
  let e₀ : Σ (n : ℕ+) (m : ℕ), (Fin n → LinearOrder (Fin m)) := ⟨1, 1, pref₀⟩
  have h1 : 1 ≤ electionOptStability pref₀ 0 := by
    rw [electionOptStability_def]
    refine le_csInf ?_ ?_
    · refine ⟨1, zero_le_one, ∅, by simp, fun a ↦ committeeBeatFrac_le_one pref₀ a ∅⟩
    · rintro x ⟨_, S, hS_card, hS_le⟩
      have hS_empty : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS_card)
      have hbeat := hS_le 0
      rw [hS_empty, committeeBeatFrac_def] at hbeat
      have hfilt : (Finset.univ.filter fun v : Fin (1 : ℕ+) ↦ prefersCommittee pref₀ v 0 ∅) =
          Finset.univ := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, prefersCommittee_empty, and_self]
      rw [hfilt, Finset.card_univ, Fintype.card_fin] at hbeat
      norm_num at hbeat
      exact hbeat
  exact h1.trans (le_ciSup (bddAbove_worstCaseStability 0) e₀)

/-- Every finite nonempty election in any universe satisfies
`electionOptStability pref k ≤ worstCaseStability k`. -/
theorem electionOptStability_le_worstCaseStability {V C : Type*} [Fintype V] [Nonempty V]
    [Finite C] (pref : V → LinearOrder C) (k : ℕ) :
    electionOptStability pref k ≤ worstCaseStability k := by
  classical
  let _ := Fintype.ofFinite C
  let n : ℕ+ := ⟨Fintype.card V, Fintype.card_pos⟩
  let m : ℕ := Fintype.card C
  let eV : V ≃ Fin n := Fintype.equivFin V
  let eC : C ≃ Fin m := Fintype.equivFin C
  let e : Σ (n : ℕ+) (m : ℕ), (Fin n → LinearOrder (Fin m)) := ⟨n, m, mapPref eV eC pref⟩
  exact (electionOptStability_le_mapPref eV eC pref k).trans
    (le_ciSup (bddAbove_worstCaseStability k) e)

end ElectionMinimax

section RecursiveCovering

private lemma exists_committee_union_step {V C : Type*} [Fintype V] [Nonempty V] [Finite C]
    (pref : V → LinearOrder C) {k ℓ : ℕ} (hℓk : ℓ ≤ k)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {β : ℝ} (hβ : 0 ≤ β)
    (hsub : ∀ U : Finset V, U.Nonempty →
      ∃ T₂ : Finset C, T₂.card ≤ k - ℓ ∧
        ∀ a : C, committeeBeatFrac (fun u : U ↦ pref u.1) a T₂ ≤ β) :
    ∃ S : Finset C, S.card ≤ k ∧
      ∀ a : C, committeeBeatFrac pref a S ≤ 1 - t + β * t ^ ℓ := by
  classical
  by_cases hC : Nonempty C
  · let _ := Fintype.ofFinite C
    let _ := hC
    obtain ⟨D, hD⟩ := exists_pmf_rank_gt_le pref ht1
    obtain ⟨T₁, hT₁_card, hT₁_uncov⟩ := exists_committee_uncovered_le pref D ht0 ℓ
    let U : Finset V := Finset.univ.filter fun v ↦ ¬ coversCommittee pref D t v T₁
    have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    by_cases hU : U.Nonempty
    · obtain ⟨T₂, hT₂_card, hT₂_le⟩ := hsub U hU
      refine ⟨T₁ ∪ T₂, ?_, fun a ↦ ?_⟩
      · calc
          (T₁ ∪ T₂).card ≤ T₁.card + T₂.card := Finset.card_union_le T₁ T₂
          _ ≤ ℓ + (k - ℓ) := Nat.add_le_add hT₁_card hT₂_card
          _ = k := Nat.add_sub_cancel' hℓk
      · let A := Finset.univ.filter fun v : V ↦ prefersCommittee pref v a (T₁ ∪ T₂)
        let A_cov := Finset.univ.filter fun v : V ↦ t < candidateRank (pref v) a D
        let A_uncov := U.filter fun v : V ↦ prefersCommittee pref v a T₂
        have hsubA : A ⊆ A_cov ∪ A_uncov := by
          intro v hv
          simp only [A, A_cov, A_uncov, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_union] at hv ⊢
          have hpref1 : prefersCommittee pref v a T₁ :=
            prefersCommittee_mono Finset.subset_union_left hv
          have hpref2 : prefersCommittee pref v a T₂ :=
            prefersCommittee_mono Finset.subset_union_right hv
          by_cases hcov : coversCommittee pref D t v T₁
          · exact Or.inl (gt_candidateRank_of_prefersCommittee_of_coversCommittee hpref1 hcov)
          · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hcov⟩, hpref2⟩
        have hcard_uncov :
            (A_uncov.card : ℝ) ≤ β * (U.card : ℝ) := by
          have hbij :
              A_uncov.card =
                (Finset.univ.filter fun u : U ↦
                  prefersCommittee (fun x : U ↦ pref x.1) u a T₂).card := by
            refine Finset.card_bij (fun v hv ↦ ⟨v, (Finset.mem_filter.mp hv).1⟩) ?_ ?_ ?_
            · intro v hv
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
            · intro v₁ _ v₂ _ h
              exact congrArg Subtype.val h
            · intro u hu
              exact ⟨u.1, Finset.mem_filter.mpr ⟨u.2, (Finset.mem_filter.mp hu).2⟩, rfl⟩
          have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU.card_pos
          have hfrac := hT₂_le a
          rw [committeeBeatFrac_def, Fintype.card_coe] at hfrac
          have hmul := (div_le_iff₀ hU_pos).mp hfrac
          rw [hbij]
          exact hmul
        have hU_le : (U.card : ℝ) ≤ t ^ ℓ * (Fintype.card V : ℝ) :=
          (div_le_iff₀ hV_pos).mp hT₁_uncov
        have hcov_le : (A_cov.card : ℝ) ≤ (1 - t) * (Fintype.card V : ℝ) :=
          (div_le_iff₀ hV_pos).mp (hD a)
        have huncov_le : (A_uncov.card : ℝ) ≤ β * t ^ ℓ * (Fintype.card V : ℝ) := by
          calc
            (A_uncov.card : ℝ) ≤ β * (U.card : ℝ) := hcard_uncov
            _ ≤ β * (t ^ ℓ * (Fintype.card V : ℝ)) := mul_le_mul_of_nonneg_left hU_le hβ
            _ = β * t ^ ℓ * (Fintype.card V : ℝ) := by ring
        have hcardA : (A.card : ℝ) ≤ (A_cov.card : ℝ) + (A_uncov.card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsubA).trans (Finset.card_union_le A_cov A_uncov)
        rw [committeeBeatFrac_def]
        exact (div_le_iff₀ hV_pos).mpr (by
          change (A.card : ℝ) ≤ (1 - t + β * t ^ ℓ) * (Fintype.card V : ℝ)
          linarith)
    · rw [Finset.not_nonempty_iff_eq_empty] at hU
      refine ⟨T₁, hT₁_card.trans (by omega), fun a ↦ ?_⟩
      rw [committeeBeatFrac_def]
      have hsub :
          (Finset.univ.filter fun v ↦ prefersCommittee pref v a T₁) ⊆
            Finset.univ.filter fun v ↦ t < candidateRank (pref v) a D := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        have hv_cov : coversCommittee pref D t v T₁ := by
          by_contra hnot
          have hmem : v ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hnot⟩
          rw [hU] at hmem
          exact Finset.notMem_empty v hmem
        exact gt_candidateRank_of_prefersCommittee_of_coversCommittee hv hv_cov
      have hcard_le :
          ((Finset.univ.filter fun v ↦ prefersCommittee pref v a T₁).card : ℝ) /
              (Fintype.card V : ℝ) ≤
            1 - t := by
        have hcard_nat :
            (Finset.univ.filter fun v ↦ prefersCommittee pref v a T₁).card ≤
              (Finset.univ.filter fun v ↦ t < candidateRank (pref v) a D).card :=
          Finset.card_le_card hsub
        have hdiv :
            ((Finset.univ.filter fun v ↦ prefersCommittee pref v a T₁).card : ℝ) /
                (Fintype.card V : ℝ) ≤
              ((Finset.univ.filter fun v ↦ t < candidateRank (pref v) a D).card : ℝ) /
                (Fintype.card V : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hcard_nat) hV_pos.le
        exact hdiv.trans (hD a)
      have hpow_nn : 0 ≤ β * t ^ ℓ := mul_nonneg hβ (pow_nonneg ht0 ℓ)
      linarith
  · refine ⟨∅, by simp, fun a ↦ False.elim (hC ⟨a⟩)⟩

/-- Recurrence inequality for the worst-case election stability $\alpha(k)$ (Section 3,
`main.tex`, line 410): for all $0 \le \ell \le k$ and $t \in [0, 1]$,
$\alpha(k) \le 1 - t + \alpha(k - \ell) \cdot t^\ell$. -/
theorem worstCaseStability_rec_le {k ℓ : ℕ} (hℓk : ℓ ≤ k)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    worstCaseStability k ≤ 1 - t + worstCaseStability (k - ℓ) * t ^ ℓ := by
  let _ : Nonempty (Σ (n : ℕ+) (m : ℕ), (Fin n → LinearOrder (Fin m))) :=
    ⟨⟨1, 1, fun _ ↦ inferInstance⟩⟩
  refine ciSup_le fun e ↦ ?_
  have hsub : ∀ U : Finset (Fin e.1), U.Nonempty →
      ∃ T₂ : Finset (Fin e.2.1), T₂.card ≤ k - ℓ ∧
        ∀ a : Fin e.2.1,
          committeeBeatFrac (fun u : U ↦ e.2.2 u.1) a T₂ ≤ worstCaseStability (k - ℓ) := by
    intro U hU
    let _ : Nonempty U := hU.coe_sort
    obtain ⟨T₂, hT₂_card, hT₂_le⟩ :=
      electionOptStability_attained (fun u : U ↦ e.2.2 u.1) (k - ℓ)
    exact ⟨T₂, hT₂_card, fun a ↦ (hT₂_le a).trans
      (electionOptStability_le_worstCaseStability (fun u : U ↦ e.2.2 u.1) (k - ℓ))⟩
  obtain ⟨S, hS_card, hS_le⟩ :=
    exists_committee_union_step e.2.2 hℓk ht0 ht1 (worstCaseStability_nonneg (k - ℓ)) hsub
  have hrhs_nn : 0 ≤ 1 - t + worstCaseStability (k - ℓ) * t ^ ℓ := by
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have h2 : 0 ≤ worstCaseStability (k - ℓ) * t ^ ℓ :=
      mul_nonneg (worstCaseStability_nonneg (k - ℓ)) (pow_nonneg ht0 ℓ)
    linarith
  exact electionOptStability_le_of_exists e.2.2 k hrhs_nn ⟨S, hS_card, hS_le⟩

/-- Infimum form of the recurrence inequality for `worstCaseStability` (Section 3, `main.tex`,
line 410). -/
theorem worstCaseStability_rec_le_sInf {k : ℕ} (hk : 1 ≤ k) :
    worstCaseStability k ≤
      sInf {x : ℝ | ∃ ℓ ∈ Finset.Icc 1 k, ∃ t ∈ Set.Icc (0 : ℝ) 1,
        x = 1 - t + worstCaseStability (k - ℓ) * t ^ ℓ} := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  refine le_csInf ?_ ?_
  · refine ⟨1, 1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos m⟩, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  · rintro x ⟨ℓ, hℓ, t, ht, rfl⟩
    obtain ⟨_, hℓk⟩ := Finset.mem_Icc.mp hℓ
    exact worstCaseStability_rec_le hℓk ht.1 ht.2

private lemma alphaRec_succ_attained (m : ℕ) :
    ∃ ℓ ∈ Finset.Icc 1 (m + 1), ∃ t ∈ Set.Icc (0 : ℝ) 1,
      alphaRec (m + 1) = 1 - t + alphaRec (m + 1 - ℓ) * t ^ ℓ := by
  let f : ℕ → ℝ → ℝ := fun ℓ t ↦ 1 - t + alphaRec (m + 1 - ℓ) * t ^ ℓ
  have hmin_each : ∀ ℓ : ℕ, ∃ t ∈ Set.Icc (0 : ℝ) 1, IsMinOn (f ℓ) (Set.Icc 0 1) t := by
    intro ℓ
    have hcont : ContinuousOn (f ℓ) (Set.Icc 0 1) := Continuous.continuousOn (by fun_prop)
    exact isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), le_rfl, zero_le_one⟩ hcont
  let tOf : ℕ → ℝ := fun ℓ ↦ Classical.choose (hmin_each ℓ)
  have htOf_mem : ∀ ℓ, tOf ℓ ∈ Set.Icc (0 : ℝ) 1 := fun ℓ ↦ (Classical.choose_spec (hmin_each ℓ)).1
  have htOf_min : ∀ ℓ, IsMinOn (f ℓ) (Set.Icc 0 1) (tOf ℓ) :=
    fun ℓ ↦ (Classical.choose_spec (hmin_each ℓ)).2
  have hIcc_ne : (Finset.Icc 1 (m + 1)).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos m⟩⟩
  obtain ⟨ℓ₀, hℓ₀_mem, hℓ₀_min⟩ :=
    Finset.exists_min_image (Finset.Icc 1 (m + 1)) (fun ℓ ↦ f ℓ (tOf ℓ)) hIcc_ne
  refine ⟨ℓ₀, hℓ₀_mem, tOf ℓ₀, htOf_mem ℓ₀, le_antisymm ?_ ?_⟩
  · exact alphaRec_le (m + 1) (Nat.succ_pos m) ℓ₀ hℓ₀_mem (tOf ℓ₀) (htOf_mem ℓ₀)
  · rw [alphaRec_succ]
    refine le_csInf ⟨f ℓ₀ (tOf ℓ₀), ℓ₀, hℓ₀_mem, tOf ℓ₀, htOf_mem ℓ₀, rfl⟩ ?_
    rintro x ⟨ℓ, hℓ, t, ht, rfl⟩
    exact (hℓ₀_min ℓ hℓ).trans (htOf_min ℓ ht)

/-- Direct election committee existence with the recurrence bound `alphaRec k` for all $k \in
\mathbb{N}$ and all finite nonempty elections. -/
theorem exists_committee_card_le_alphaRec (k : ℕ) :
    ∀ {V C : Type*} [Fintype V] [Nonempty V] [Finite C] (pref : V → LinearOrder C),
      ∃ S : Finset C, S.card ≤ k ∧ ∀ a : C, committeeBeatFrac pref a S ≤ alphaRec k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      intro V C _ _ _ pref
      exact ⟨∅, by simp, fun a ↦ (committeeBeatFrac_le_one pref a ∅).trans_eq alphaRec_zero.symm⟩
    | succ m =>
      intro V C _ _ _ pref
      obtain ⟨ℓ, hℓ_mem, t, ht_mem, hrec_eq⟩ := alphaRec_succ_attained m
      obtain ⟨hℓ1, hℓk⟩ := Finset.mem_Icc.mp hℓ_mem
      have hsub : ∀ U : Finset V, U.Nonempty →
          ∃ T₂ : Finset C, T₂.card ≤ m + 1 - ℓ ∧
            ∀ a : C, committeeBeatFrac (fun u : U ↦ pref u.1) a T₂ ≤ alphaRec (m + 1 - ℓ) := by
        intro U hU
        let _ : Nonempty U := hU.coe_sort
        exact ih (m + 1 - ℓ) (by omega) (fun u : U ↦ pref u.1)
      obtain ⟨S, hS_card, hS_le⟩ :=
        exists_committee_union_step pref hℓk ht_mem.1 ht_mem.2
          (alphaRec_nonneg (m + 1 - ℓ)) hsub
      exact ⟨S, hS_card, fun a ↦ (hS_le a).trans_eq hrec_eq.symm⟩

/-- Pointwise comparison $\alpha(k) \le \alpha_{\mathrm{rec}}(k)$ between the election minimax
function and the recurrence sequence. -/
theorem worstCaseStability_le_alphaRec (k : ℕ) : worstCaseStability k ≤ alphaRec k := by
  let _ : Nonempty (Σ (n : ℕ+) (m : ℕ), (Fin n → LinearOrder (Fin m))) :=
    ⟨⟨1, 1, fun _ ↦ inferInstance⟩⟩
  refine ciSup_le fun e ↦ ?_
  obtain ⟨S, hS_card, hS_le⟩ := exists_committee_card_le_alphaRec k e.2.2
  exact electionOptStability_le_of_exists e.2.2 k (alphaRec_nonneg k) ⟨S, hS_card, hS_le⟩

/-- Main theorem of Section 3 (`thm:apx-stable`, sharp optimal-constant form): in every finite
nonempty election and for every $k \ge 1$, there exists a committee $S \subseteq C$ of size at
most $k$ such that every candidate $a \in C$ is preferred over $S$ by at most a $c^* / k$
fraction of voters, where $c^* = (u^*)^2 / (u^* - 1) = 4.91081496\ldots \in (4.9108, 4.91085)$. -/
theorem exists_committee_card_le_optimalStabilityConst_div {V C : Type*} [Fintype V] [Nonempty V]
    [Finite C] (pref : V → LinearOrder C) {k : ℕ} (hk : 1 ≤ k) :
    ∃ S : Finset C, S.card ≤ k ∧
      ∀ a : C, committeeBeatFrac pref a S ≤ optimalStabilityConst / k := by
  obtain ⟨S, hS_card, hS_le⟩ := exists_committee_card_le_alphaRec k pref
  exact ⟨S, hS_card, fun a ↦ (hS_le a).trans (alphaRec_le_optimalStabilityConst_div k hk)⟩

/-- Explicit rational upper-bound corollary of `thm:apx-stable`: in every finite nonempty
election and for every $k \ge 1$, there exists a committee $S \subseteq C$ of size at most $k$
such that every candidate $a \in C$ satisfies
$\frac{1}{|V|} |a \succ S| \le \frac{4.91085}{k}$. -/
theorem exists_committee_card_le_approx_bound {V C : Type*} [Fintype V] [Nonempty V]
    [Finite C] (pref : V → LinearOrder C) {k : ℕ} (hk : 1 ≤ k) :
    ∃ S : Finset C, S.card ≤ k ∧
      ∀ a : C, committeeBeatFrac pref a S ≤ (491085 / 100000 : ℝ) / k := by
  obtain ⟨S, hS_card, hS_le⟩ := exists_committee_card_le_optimalStabilityConst_div pref hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  exact ⟨S, hS_card, fun a ↦ (hS_le a).trans
    (div_le_div_of_nonneg_right optimalStabilityConst_lt.le hk_pos.le)⟩

end RecursiveCovering

end Papers.arxiv_2606_14666
