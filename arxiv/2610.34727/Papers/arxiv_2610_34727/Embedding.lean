module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuma Byakuno, "An isometric embedding of
   the space of non-increasing sequences with non-negative terms into the Gromov-Hausdorff
   space", arXiv:2610.34727v1, https://arxiv.org/abs/2610.34727. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34727.FiniteEmbedding

/-!
# Rank Stabilization, Limit Construction, and Isometric Embedding for `arXiv:2610.34727v1`

Formalizes Section 4 and Theorem 1.1:
1. Rank stabilization: extending $(a_k)_{k \in [n_0]} \in
   \overline{\mathbb{R}^{n_0}_+}$ by $0$ to $\overline{\mathbb{R}^{n_1}_+}$ ($n_0 \le n_1$)
   preserves the point $P_{n_0}(a) = P_{n_1}(a) \in \mathcal{M}$.
2. Truncation distance identity: for every $a \in \overline{\ell^\infty_+}$ and $n_0 < n_1$,
   $2\,d_{\mathrm{GH}}(P_{n_0}(a|_{[n_0]}), P_{n_1}(a|_{[n_1]})) = a_{n_0}$.
3. Sharp Cauchy criterion & counterexample: $(P_n(a|_{[n]}))_{n \in \mathbb{N}}$ is Cauchy in
   $\mathcal{M}$ if and only if $\lim_{n \to \infty} a_n = 0$ (failing for $a = (1, 1, 1, \dots)$).
4. Isometric embedding on $c_0 \cap \overline{\ell^\infty_+}$: the limit $P(a) = \lim_{n \to \infty}
   P_n(a|_{[n]}) \in \mathcal{M}$ satisfies $2\,d_{\mathrm{GH}}(P(a), P(b)) = \sup_{n \in
   \mathbb{N}} |a_n - b_n|$, so $\mathfrak{P}(a) = P(2a)$ is an isometric embedding of
   $c_0 \cap \overline{\ell^\infty_+}$ into $\mathcal{M}$.
5. Refutation of full Theorem 1.1 on $\overline{\ell^\infty_+}$: no isometric embedding
   $\mathfrak{P} : \overline{\ell^\infty_+} \to \mathcal{M}$ exists at all.

## Main declarations

- `Papers.arxiv_2610_34727.separationQuotientExtendZeroFinIsometryEquiv`: explicit isometry
  between the metric quotients of $(\mathfrak{P}_{n_0}, d_a)$ and $(\mathfrak{P}_{n_1},
  d_{\mathrm{ext}(a)})$ for $n_0 \le n_1$.
- `Papers.arxiv_2610_34727.powGHFinClosure_extendZeroFin_eq`: rank stabilization
  (Lemma 4.1) $P_{n_1}(a) = P_{n_0}(a)$ in `GromovHausdorff.GHSpace`.
- `Papers.arxiv_2610_34727.two_mul_dist_powGHFinClosure_truncate`: exact truncation step
  distance $2\,d_{\mathrm{GH}}(P_{n_0}(a), P_{n_1}(a)) = a_{n_0}$ for $n_0 < n_1$.
- `Papers.arxiv_2610_34727.not_cauchySeq_powGHFinClosure_constOne`: counterexample showing
  $(P_n(a|_{[n]}))_{n \in \mathbb{N}}$ is not Cauchy for $a = (1, 1, 1, \dots)$.
- `Papers.arxiv_2610_34727.cauchySeq_powGHFinClosure_truncate_iff`: characterization of Cauchy
  convergence of $(P_n(a|_{[n]}))_{n \in \mathbb{N}}$ by $\lim_{n \to \infty} a_n = 0$.
- `Papers.arxiv_2610_34727.VanishingNonincreasingNonnegSeq`,
  `Papers.arxiv_2610_34727.limitGH`, `Papers.arxiv_2610_34727.embedGH`,
  `Papers.arxiv_2610_34727.isometry_embedGH`: repaired limit map $P$ and isometric embedding
  $\mathfrak{P} : c_0 \cap \overline{\ell^\infty_+} \to \mathcal{M}$.
- `Papers.arxiv_2610_34727.nonincreasingNonnegSeq_nondegenerate`: non-vacuity witness for
  $\overline{\ell^\infty_+}$ and $c_0 \cap \overline{\ell^\infty_+}$.
- `Papers.arxiv_2610_34727.not_exists_isometry_nonincreasingNonnegSeq`,
  `Papers.arxiv_2610_34727.not_exists_dist_eq_nonincreasingNonnegSeq`: standard-Lean-axioms
  disproof of full Theorem 1.1 on $\overline{\ell^\infty_+}$.

## Source correspondence

- `ell2GHsp_20261026.tex`, Section 1 (lines 77–91, Theorem 1.1),
  Section 4 (lines 390–429, Lemma 4.1; lines 431–455, limit and embedding).

## Formalization Notes

- In `ell2GHsp_20261026.tex`, lines 441–442 infer from convergence of $(a_n)_{n \in \mathbb{N}}
  \in \overline{\ell^\infty_+}$ that $(P_n(a|_{[n]}))_{n \in \mathbb{N}}$ is Cauchy in
  $\mathcal{M}$; since $2\,d_{\mathrm{GH}}(P_{n_0}, P_{n_1}) = a_{n_0}$ for $n_0 < n_1$, this
  holds if and only if $\lim_{n \to \infty} a_n = 0$ (disproved for $a = (1, 1, \dots)$ in
  `not_cauchySeq_powGHFinClosure_constOne`, and repaired on $c_0 \cap \overline{\ell^\infty_+}$ in
  `isometry_embedGH`). Moreover, Theorem 1.1 (`ell2GHsp_20261026.tex`, lines 77–91) on all of
  $\overline{\ell^\infty_+}$ is false unconditionally (`not_exists_isometry_nonincreasingNonnegSeq`,
  `not_exists_dist_eq_nonincreasingNonnegSeq`): no isometric embedding of
  $\overline{\ell^\infty_+}$ into `GromovHausdorff.GHSpace` exists.
-/

public section

open scoped symmDiff Topology

namespace Papers.arxiv_2610_34727

/-! ### Lemma 4.1: rank stabilization under zero-extension -/

private def castEmb {n₀ n₁ : ℕ} (h : n₀ ≤ n₁) : Fin n₀ ↪ Fin n₁ :=
  ⟨Fin.castLE h, Fin.castLE_injective h⟩

private lemma map_symmDiff_castEmb {n₀ n₁ : ℕ} (h : n₀ ≤ n₁) (s t : Finset (Fin n₀)) :
    (s ∆ t).map (castEmb h) = s.map (castEmb h) ∆ t.map (castEmb h) := by
  ext k
  simp only [Finset.mem_map, Finset.mem_symmDiff]
  constructor
  · rintro ⟨x, hx | hx, rfl⟩
    · exact Or.inl ⟨⟨x, hx.1, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ hx.2 ((castEmb h).injective hyx ▸ hy)⟩
    · exact Or.inr ⟨⟨x, hx.1, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ hx.2 ((castEmb h).injective hyx ▸ hy)⟩
  · rintro (⟨⟨x, hx, rfl⟩, hnot⟩ | ⟨⟨x, hx, rfl⟩, hnot⟩)
    · exact ⟨x, Or.inl ⟨hx, fun hxt ↦ hnot ⟨x, hxt, rfl⟩⟩, rfl⟩
    · exact ⟨x, Or.inr ⟨hx, fun hxs ↦ hnot ⟨x, hxs, rfl⟩⟩, rfl⟩

private lemma finPairing_extendZeroFin_map {n₀ n₁ : ℕ} (h : n₀ ≤ n₁)
    (a : NonnegDecreasingFin n₀) (s : Finset (Fin n₀)) :
    finPairing (extendZeroFin n₁ a).1 (s.map (castEmb h)) = finPairing a.1 s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · have hs' : (s.map (castEmb h)).Nonempty := hs.map
    rw [finPairing_nonempty _ hs', finPairing_nonempty _ hs, extendZeroFin_apply]
    have hmin : ((s.map (castEmb h)).min' hs' : ℕ) = (s.min' hs : ℕ) := by
      apply le_antisymm
      · have hmem : castEmb h (s.min' hs) ∈ s.map (castEmb h) :=
          Finset.mem_map_of_mem _ (Finset.min'_mem s hs)
        exact Fin.le_def.mp (Finset.min'_le _ _ hmem)
      · obtain ⟨k, hk, hkeq⟩ := Finset.mem_map.mp (Finset.min'_mem (s.map (castEmb h)) hs')
        have hle : (s.min' hs : ℕ) ≤ (k : ℕ) := Fin.le_def.mp (Finset.min'_le s k hk)
        have hval : (k : ℕ) = ((s.map (castEmb h)).min' hs' : ℕ) := congrArg Fin.val hkeq
        omega
    have hklt : ((s.map (castEmb h)).min' hs' : ℕ) < n₀ := by
      rw [hmin]
      exact (s.min' hs).2
    rw [dite_eq_left hklt]
    exact congrArg a.1 (Fin.ext hmin)

private lemma finPairing_extendZeroFin_symmDiff_map_preimage {n₀ n₁ : ℕ} (h : n₀ ≤ n₁)
    (a : NonnegDecreasingFin n₀) (y : Finset (Fin n₁)) :
    finPairing (extendZeroFin n₁ a).1
      (((y.preimage (castEmb h) (castEmb h).injective.injOn).map (castEmb h)) ∆ y) = 0 := by
  set z : Finset (Fin n₁) := (y.preimage (castEmb h) (castEmb h).injective.injOn).map (castEmb h)
  rcases (z ∆ y).eq_empty_or_nonempty with hempty | hne
  · simp [hempty]
  · rw [finPairing_nonempty _ hne, extendZeroFin_apply]
    have hnotlt : ¬ (((z ∆ y).min' hne : ℕ) < n₀) := by
      intro hlt
      let k₀ : Fin n₀ := ⟨((z ∆ y).min' hne : ℕ), hlt⟩
      have hcast : castEmb h k₀ = (z ∆ y).min' hne := Fin.ext rfl
      have hmem_sd : castEmb h k₀ ∈ z ∆ y := by
        rw [hcast]
        exact Finset.min'_mem (z ∆ y) hne
      have hmem_iff : castEmb h k₀ ∈ z ↔ castEmb h k₀ ∈ y := by
        simp [z, castEmb]
      rw [Finset.mem_symmDiff] at hmem_sd
      tauto
    exact dite_eq_right hnotlt

/-- Explicit isometric equivalence between `SeparationQuotient (PowPseudoSpace a)` and
`SeparationQuotient (PowPseudoSpace (extendZeroFin n₁ a))` for $n_0 \le n_1$. -/
noncomputable def separationQuotientExtendZeroFinIsometryEquiv {n₀ n₁ : ℕ} (h : n₀ ≤ n₁)
    (a : NonnegDecreasingFin n₀) :
    SeparationQuotient (PowPseudoSpace a) ≃ᵢ
      SeparationQuotient (PowPseudoSpace (extendZeroFin n₁ a)) where
  toFun := SeparationQuotient.lift
    (fun x : PowPseudoSpace a ↦ SeparationQuotient.mk ⟨x.val.map (castEmb h)⟩)
    (fun x₁ x₂ hsep ↦ by
      apply SeparationQuotient.mk_eq_mk.mpr
      rw [Metric.inseparable_iff] at hsep ⊢
      change finPairing (extendZeroFin n₁ a).1
        ((x₁.val.map (castEmb h)) ∆ (x₂.val.map (castEmb h))) = 0
      rw [← map_symmDiff_castEmb, finPairing_extendZeroFin_map]
      exact hsep)
  invFun := SeparationQuotient.lift
    (fun y : PowPseudoSpace (extendZeroFin n₁ a) ↦
      SeparationQuotient.mk ⟨y.val.preimage (castEmb h) (castEmb h).injective.injOn⟩)
    (fun y₁ y₂ hsep ↦ by
      apply SeparationQuotient.mk_eq_mk.mpr
      rw [Metric.inseparable_iff] at hsep ⊢
      have hmap : finPairing (extendZeroFin n₁ a).1
          (((y₁.val.preimage (castEmb h) (castEmb h).injective.injOn) ∆
            (y₂.val.preimage (castEmb h) (castEmb h).injective.injOn)).map (castEmb h)) =
          finPairing a.1
            ((y₁.val.preimage (castEmb h) (castEmb h).injective.injOn) ∆
              (y₂.val.preimage (castEmb h) (castEmb h).injective.injOn)) :=
        finPairing_extendZeroFin_map h a _
      rw [PowPseudoSpace.dist_eq, ← hmap, map_symmDiff_castEmb]
      set z₁ : Finset (Fin n₁) :=
        (y₁.val.preimage (castEmb h) (castEmb h).injective.injOn).map (castEmb h)
      set z₂ : Finset (Fin n₁) :=
        (y₂.val.preimage (castEmb h) (castEmb h).injective.injOn).map (castEmb h)
      have h01 : finPairing (extendZeroFin n₁ a).1 (z₁ ∆ y₁.val) = 0 :=
        finPairing_extendZeroFin_symmDiff_map_preimage h a y₁.val
      have h02 : finPairing (extendZeroFin n₁ a).1 (y₂.val ∆ z₂) = 0 := by
        rw [symmDiff_comm]
        exact finPairing_extendZeroFin_symmDiff_map_preimage h a y₂.val
      have ha1 := (extendZeroFin n₁ a).antitone
      have ha2 := (extendZeroFin n₁ a).nonneg
      have ht1 := finPairing_symmDiff_triangle ha1 ha2 z₁ y₁.val z₂
      have ht2 := finPairing_symmDiff_triangle ha1 ha2 y₁.val y₂.val z₂
      have hdist12 : finPairing (extendZeroFin n₁ a).1 (y₁.val ∆ y₂.val) = 0 := hsep
      have hnonneg : 0 ≤ finPairing (extendZeroFin n₁ a).1 (z₁ ∆ z₂) :=
        finPairing_nonneg ha2 _
      linarith)
  left_inv q := by
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q
    simp only [SeparationQuotient.lift_mk]
    congr 1
    ext k
    simp [castEmb]
  right_inv q := by
    obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk q
    simp only [SeparationQuotient.lift_mk]
    apply SeparationQuotient.mk_eq_mk.mpr
    rw [Metric.inseparable_iff]
    exact finPairing_extendZeroFin_symmDiff_map_preimage h a y.val
  isometry_toFun := Isometry.of_dist_eq fun q₁ q₂ ↦ by
    obtain ⟨x₁, rfl⟩ := SeparationQuotient.surjective_mk q₁
    obtain ⟨x₂, rfl⟩ := SeparationQuotient.surjective_mk q₂
    simp only [SeparationQuotient.lift_mk, SeparationQuotient.dist_mk, PowPseudoSpace.dist_eq]
    rw [← map_symmDiff_castEmb, finPairing_extendZeroFin_map]

/-- Rank stabilization on $\overline{\mathbb{R}^{n_0}_+}$: extending
$a \in \overline{\mathbb{R}^{n_0}_+}$ by $0$ to $\overline{\mathbb{R}^{n_1}_+}$ ($n_0 \le n_1$)
leaves $P_{n_1}(a) = P_{n_0}(a)$ unchanged in `GromovHausdorff.GHSpace`. -/
theorem powGHFinClosure_extendZeroFin_eq {n₀ n₁ : ℕ} (h : n₀ ≤ n₁)
    (a : NonnegDecreasingFin n₀) :
    powGHFinClosure (extendZeroFin n₁ a) = powGHFinClosure a := by
  let _ : CompactSpace (SeparationQuotient (PowPseudoSpace a)) :=
    SeparationQuotient.surjective_mk.compactSpace SeparationQuotient.continuous_mk
  let _ : CompactSpace (SeparationQuotient (PowPseudoSpace (extendZeroFin n₁ a))) :=
    SeparationQuotient.surjective_mk.compactSpace SeparationQuotient.continuous_mk
  rw [← dist_eq_zero, dist_powGHFinClosure (extendZeroFin n₁ a) a, GromovHausdorff.ghDist,
    GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr
      ⟨(separationQuotientExtendZeroFinIsometryEquiv h a).symm⟩,
    dist_self]

/-- Lemma: for $n_0 < n_1$ and $a \in \mathbb{R}^{n_0}_+$, the zero-extended
space $P_{n_1}(a) \in \mathcal{M}$ coincides with $P_{n_0}(a) \in \mathcal{M}$ (i.e., their
representatives are isometric). -/
theorem powGHFinClosure_extendZeroFin_pos_eq {n₀ n₁ : ℕ} (h : n₀ < n₁)
    (a : PosDecreasingFin n₀) :
    powGHFinClosure (extendZeroFin n₁ a.toNonneg) = powGHFin a := by
  rw [powGHFinClosure_extendZeroFin_eq h.le a.toNonneg, powGHFinClosure_toNonneg]

/-! ### Truncation step distance, counterexample, and sharp Cauchy criterion -/

/-- Exact truncation distance (Section 4, line 437): for every $a \in \overline{\ell^\infty_+}$
and $n_0 < n_1$, $2\,d_{\mathrm{GH}}(P_{n_0}(a|_{[n_0]}), P_{n_1}(a|_{[n_1]})) = a_{n_0}$. -/
theorem two_mul_dist_powGHFinClosure_truncate {n₀ n₁ : ℕ} (h : n₀ < n₁)
    (a : NonincreasingNonnegSeq) :
    2 * dist (powGHFinClosure (truncateSeq n₀ a)) (powGHFinClosure (truncateSeq n₁ a)) =
      seqVal a n₀ := by
  rw [← powGHFinClosure_extendZeroFin_eq h.le (truncateSeq n₀ a),
    two_mul_dist_powGHFinClosure]
  let _ : Nonempty (Fin n₁) := ⟨⟨n₀, h⟩⟩
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun k ↦ ?_
    rw [extendZeroFin_apply, truncateSeq_apply]
    split_ifs with hk
    · simp
    · rw [zero_sub, abs_neg, abs_of_nonneg (seqVal_nonneg a k)]
      exact seqVal_antitone a (Nat.not_lt.mp hk)
  · have hstep := le_ciSup
      (f := fun k : Fin n₁ ↦ |(extendZeroFin n₁ (truncateSeq n₀ a)).1 k - (truncateSeq n₁ a).1 k|)
      (Set.toFinite _).bddAbove ⟨n₀, h⟩
    have hat : |(extendZeroFin n₁ (truncateSeq n₀ a)).1 ⟨n₀, h⟩ - (truncateSeq n₁ a).1 ⟨n₀, h⟩| =
        seqVal a n₀ := by
      rw [extendZeroFin_apply, dite_eq_right (Nat.lt_irrefl n₀), truncateSeq_apply, zero_sub,
        abs_neg, abs_of_nonneg (seqVal_nonneg a n₀)]
    rwa [hat] at hstep

/-- Distance upper bound for all $n_0 \le n_1$:
$2\,d_{\mathrm{GH}}(P_{n_0}(a|_{[n_0]}), P_{n_1}(a|_{[n_1]})) \le a_{n_0}$. -/
theorem two_mul_dist_powGHFinClosure_truncate_le {n₀ n₁ : ℕ} (h : n₀ ≤ n₁)
    (a : NonincreasingNonnegSeq) :
    2 * dist (powGHFinClosure (truncateSeq n₀ a)) (powGHFinClosure (truncateSeq n₁ a)) ≤
      seqVal a n₀ := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · simp
  · exact (two_mul_dist_powGHFinClosure_truncate hlt a).le

/-- Counterexample (`ell2GHsp_20261026.tex`, lines 441–442): for the constant sequence
$a = (1, 1, 1, \dots) \in \overline{\ell^\infty_+}$, $(P_n(a|_{[n]}))_{n \in \mathbb{N}}$ is not
a Cauchy sequence in `GromovHausdorff.GHSpace`. -/
theorem not_cauchySeq_powGHFinClosure_constOne :
    let a : NonincreasingNonnegSeq :=
      ofAntitoneNonneg (fun _ ↦ 1) (fun _ _ _ ↦ le_rfl) (fun _ ↦ zero_le_one)
    ¬ CauchySeq (fun n : ℕ ↦ powGHFinClosure (truncateSeq n a)) := by
  intro a hcauchy
  rw [Metric.cauchySeq_iff] at hcauchy
  obtain ⟨N, hN⟩ := hcauchy (1 / 2) (by norm_num)
  have hdist := hN N le_rfl (N + 1) (Nat.le_succ N)
  have heq := two_mul_dist_powGHFinClosure_truncate (Nat.lt_succ_self N) a
  have hval : seqVal a N = 1 := seqVal_ofAntitoneNonneg _ _ _ N
  rw [hval] at heq
  linarith

/-- Sharp Cauchy characterization: for $a \in \overline{\ell^\infty_+}$, the sequence
$(P_n(a|_{[n]}))_{n \in \mathbb{N}}$ is Cauchy in `GromovHausdorff.GHSpace` if and only if
$\lim_{n \to \infty} a_n = 0$. -/
theorem cauchySeq_powGHFinClosure_truncate_iff (a : NonincreasingNonnegSeq) :
    CauchySeq (fun n : ℕ ↦ powGHFinClosure (truncateSeq n a)) ↔
      Filter.Tendsto (seqVal a) Filter.atTop (𝓝 0) := by
  constructor
  · intro hcauchy
    rw [Metric.cauchySeq_iff] at hcauchy
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdist := hN n hn (n + 1) (hn.trans (Nat.le_succ n))
    have heq := two_mul_dist_powGHFinClosure_truncate (Nat.lt_succ_self n) a
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (seqVal_nonneg a n)]
    linarith
  · intro htendsto
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rw [Metric.tendsto_atTop] at htendsto
    obtain ⟨N, hN⟩ := htendsto ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hN' : seqVal a N < ε := by
      have h := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (seqVal_nonneg a N)] at h
      exact h
    have hNm := two_mul_dist_powGHFinClosure_truncate_le hm a
    have hNn := two_mul_dist_powGHFinClosure_truncate_le hn a
    have htri : dist (powGHFinClosure (truncateSeq m a)) (powGHFinClosure (truncateSeq n a)) ≤
        dist (powGHFinClosure (truncateSeq N a)) (powGHFinClosure (truncateSeq m a)) +
          dist (powGHFinClosure (truncateSeq N a)) (powGHFinClosure (truncateSeq n a)) := by
      rw [dist_comm (powGHFinClosure (truncateSeq N a)) (powGHFinClosure (truncateSeq m a))]
      exact dist_triangle _ _ _
    linarith

/-! ### Limit map $P$ and isometric embedding $\mathfrak{P} : c_0 \cap \overline{\ell^\infty_+}
\to \mathcal{M}$ -/

/-- The subspace $c_0 \cap \overline{\ell^\infty_+}$ of non-increasing non-negative sequences
converging to $0$. -/
def vanishingNonincreasingNonnegSet : Set NonincreasingNonnegSeq :=
  {a | Filter.Tendsto (seqVal a) Filter.atTop (𝓝 0)}

/-- Membership characterization of `vanishingNonincreasingNonnegSet`. -/
@[simp]
theorem mem_vanishingNonincreasingNonnegSet_iff {a : NonincreasingNonnegSeq} :
    a ∈ vanishingNonincreasingNonnegSet ↔ Filter.Tendsto (seqVal a) Filter.atTop (𝓝 0) :=
  Iff.rfl

/-- The metric subspace $c_0 \cap \overline{\ell^\infty_+} \subset \overline{\ell^\infty_+}$. -/
abbrev VanishingNonincreasingNonnegSeq : Type :=
  vanishingNonincreasingNonnegSet

/-- Construct an element of $c_0 \cap \overline{\ell^\infty_+}$ from a sequence in
$\overline{\ell^\infty_+}$ converging to $0$. -/
def ofTendstoZero (a : NonincreasingNonnegSeq)
    (ha : Filter.Tendsto (seqVal a) Filter.atTop (𝓝 0)) : VanishingNonincreasingNonnegSeq :=
  ⟨a, ha⟩

/-- Underlying sequence of `ofTendstoZero`. -/
@[simp]
theorem ofTendstoZero_val (a : NonincreasingNonnegSeq)
    (ha : Filter.Tendsto (seqVal a) Filter.atTop (𝓝 0)) :
    (ofTendstoZero a ha).1 = a := by
  dsimp only [ofTendstoZero]

/-- Every zero-extended finite tuple $a \in \overline{\mathbb{R}^n_+}$ belongs to
$c_0 \cap \overline{\ell^\infty_+}$. -/
theorem extendZero_mem_vanishing (n : ℕ) (a : NonnegDecreasingFin n) :
    extendZero n a ∈ vanishingNonincreasingNonnegSet := by
  rw [mem_vanishingNonincreasingNonnegSet_iff, Metric.tendsto_atTop]
  intro ε hε
  refine ⟨n, fun k hk ↦ ?_⟩
  rw [seqVal_extendZero, dite_eq_right (Nat.not_lt.mpr hk), Real.dist_eq, sub_zero, abs_zero]
  exact hε

/-- Double a sequence in $c_0 \cap \overline{\ell^\infty_+}$. -/
noncomputable def twoMulVanishingSeq (a : VanishingNonincreasingNonnegSeq) :
    VanishingNonincreasingNonnegSeq :=
  ⟨twoMulSeq a.1, by
    have ha : Filter.Tendsto (seqVal a.1) Filter.atTop (𝓝 0) := a.2
    have h2 : Filter.Tendsto (fun n : ℕ ↦ 2 * seqVal a.1 n) Filter.atTop (𝓝 (2 * 0)) :=
      ha.const_mul 2
    rw [mul_zero] at h2
    have hfun : seqVal (twoMulSeq a.1) = fun n : ℕ ↦ 2 * seqVal a.1 n :=
      funext (seqVal_twoMulSeq a.1)
    change Filter.Tendsto (seqVal (twoMulSeq a.1)) Filter.atTop (𝓝 0)
    rwa [hfun]⟩

/-- Underlying sequence of `twoMulVanishingSeq`. -/
@[simp]
theorem twoMulVanishingSeq_val (a : VanishingNonincreasingNonnegSeq) :
    (twoMulVanishingSeq a).1 = twoMulSeq a.1 := by
  dsimp only [twoMulVanishingSeq]

/-- Doubling scales distances in $c_0 \cap \overline{\ell^\infty_+}$ by $2$. -/
theorem dist_twoMulVanishingSeq (a b : VanishingNonincreasingNonnegSeq) :
    dist (twoMulVanishingSeq a) (twoMulVanishingSeq b) = 2 * dist a b :=
  dist_twoMulSeq a.1 b.1

/-- Limit $P(a) = \lim_{n \to \infty} P_n(a|_{[n]}) \in \mathcal{M}$ for
$a \in c_0 \cap \overline{\ell^\infty_+}$. -/
noncomputable def limitGH (a : VanishingNonincreasingNonnegSeq) : GromovHausdorff.GHSpace :=
  Filter.limUnder Filter.atTop (fun n : ℕ ↦ powGHFinClosure (truncateSeq n a.1))

/-- Convergence $P_n(a|_{[n]}) \to P(a)$ in `GromovHausdorff.GHSpace`. -/
theorem tendsto_powGHFinClosure_limitGH (a : VanishingNonincreasingNonnegSeq) :
    Filter.Tendsto (fun n : ℕ ↦ powGHFinClosure (truncateSeq n a.1)) Filter.atTop
      (𝓝 (limitGH a)) := by
  dsimp only [limitGH]
  exact ((cauchySeq_powGHFinClosure_truncate_iff a.1).mpr a.2).tendsto_limUnder

/-- Limit distortion identity (Section 4, line 453): for all
$a, b \in c_0 \cap \overline{\ell^\infty_+}$,
$2\,d_{\mathrm{GH}}(P(a), P(b)) = \sup_{n \in \mathbb{N}} |a_n - b_n|$. -/
theorem two_mul_dist_limitGH (a b : VanishingNonincreasingNonnegSeq) :
    2 * dist (limitGH a) (limitGH b) = ⨆ n : ℕ, |seqVal a.1 n - seqVal b.1 n| := by
  have hlim : Filter.Tendsto
      (fun n : ℕ ↦ 2 * dist (powGHFinClosure (truncateSeq n a.1))
        (powGHFinClosure (truncateSeq n b.1)))
      Filter.atTop (𝓝 (2 * dist (limitGH a) (limitGH b))) :=
    ((tendsto_powGHFinClosure_limitGH a).dist (tendsto_powGHFinClosure_limitGH b)).const_mul 2
  have hfin : ∀ n : ℕ,
      2 * dist (powGHFinClosure (truncateSeq n a.1)) (powGHFinClosure (truncateSeq n b.1)) =
        ⨆ k : Fin n, |seqVal a.1 k - seqVal b.1 k| := by
    intro n
    rw [two_mul_dist_powGHFinClosure]
    simp only [truncateSeq_apply]
  have hbdd : BddAbove (Set.range fun k : ℕ ↦ |seqVal a.1 k - seqVal b.1 k|) :=
    ⟨dist a.1 b.1, by rintro _ ⟨k, rfl⟩; exact abs_seqVal_sub_le_dist a.1 b.1 k⟩
  have hrhs : Filter.Tendsto (fun n : ℕ ↦ ⨆ k : Fin n, |seqVal a.1 k - seqVal b.1 k|)
      Filter.atTop (𝓝 (⨆ k : ℕ, |seqVal a.1 k - seqVal b.1 k|)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hex : ∃ k₀ : ℕ, (⨆ k : ℕ, |seqVal a.1 k - seqVal b.1 k|) - ε <
        |seqVal a.1 k₀ - seqVal b.1 k₀| := by
      have hlt : (⨆ k : ℕ, |seqVal a.1 k - seqVal b.1 k|) - ε <
          ⨆ k : ℕ, |seqVal a.1 k - seqVal b.1 k| := sub_lt_self _ hε
      exact exists_lt_of_lt_ciSup hlt
    obtain ⟨k₀, hk₀⟩ := hex
    refine ⟨k₀ + 1, fun n hn ↦ ?_⟩
    let _ : Nonempty (Fin n) := ⟨⟨k₀, Nat.lt_of_succ_le hn⟩⟩
    have hupper : (⨆ k : Fin n, |seqVal a.1 k - seqVal b.1 k|) ≤
        ⨆ k : ℕ, |seqVal a.1 k - seqVal b.1 k| :=
      ciSup_le fun k ↦ le_ciSup (f := fun m : ℕ ↦ |seqVal a.1 m - seqVal b.1 m|) hbdd k
    have hlower : |seqVal a.1 k₀ - seqVal b.1 k₀| ≤
        ⨆ k : Fin n, |seqVal a.1 k - seqVal b.1 k| :=
      le_ciSup (f := fun k : Fin n ↦ |seqVal a.1 k - seqVal b.1 k|)
        (Set.toFinite _).bddAbove ⟨k₀, Nat.lt_of_succ_le hn⟩
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hupper), neg_sub]
    linarith
  have hlim' : Filter.Tendsto (fun n : ℕ ↦ ⨆ k : Fin n, |seqVal a.1 k - seqVal b.1 k|)
      Filter.atTop (𝓝 (2 * dist (limitGH a) (limitGH b))) := by
    simpa only [hfin] using hlim
  exact tendsto_nhds_unique hlim' hrhs

/-- The isometric embedding $\mathfrak{P} : c_0 \cap \overline{\ell^\infty_+} \to \mathcal{M}$
defined by $\mathfrak{P}(a) = P(2a)$ (equivalently $2 P(a)$). -/
noncomputable def embedGH (a : VanishingNonincreasingNonnegSeq) : GromovHausdorff.GHSpace :=
  limitGH (twoMulVanishingSeq a)

/-- Distance identity for `embedGH` (Theorem 1.1, `ell2GHsp_20261026.tex`, lines 77–91, on
$c_0 \cap \overline{\ell^\infty_+}$):
$d_{\mathrm{GH}}(\mathfrak{P}(a), \mathfrak{P}(b)) = \sup_{n \in \mathbb{N}} |a_n - b_n|$. -/
theorem dist_embedGH (a b : VanishingNonincreasingNonnegSeq) :
    dist (embedGH a) (embedGH b) = ⨆ n : ℕ, |seqVal a.1 n - seqVal b.1 n| := by
  have h := two_mul_dist_limitGH (twoMulVanishingSeq a) (twoMulVanishingSeq b)
  have hrhs : (⨆ n : ℕ, |seqVal (twoMulVanishingSeq a).1 n - seqVal (twoMulVanishingSeq b).1 n|) =
      2 * ⨆ n : ℕ, |seqVal a.1 n - seqVal b.1 n| := by
    rw [← dist_nonincreasingNonnegSeq_eq_ciSup (twoMulVanishingSeq a).1 (twoMulVanishingSeq b).1,
      ← dist_nonincreasingNonnegSeq_eq_ciSup a.1 b.1]
    exact dist_twoMulSeq a.1 b.1
  rw [hrhs] at h
  change 2 * dist (embedGH a) (embedGH b) = _ at h
  linarith

/-- Theorem 1.1 (`ell2GHsp_20261026.tex`, lines 77–91, on $c_0 \cap \overline{\ell^\infty_+}$):
the map $\mathfrak{P} : c_0 \cap \overline{\ell^\infty_+} \to \mathcal{M}$ is an isometric embedding
into the Gromov–Hausdorff space. -/
theorem isometry_embedGH : Isometry embedGH := by
  refine Isometry.of_dist_eq fun a b ↦ ?_
  rw [dist_embedGH, Subtype.dist_eq, dist_nonincreasingNonnegSeq_eq_ciSup a.1 b.1]

/-- On any zero-extended finite tuple $a \in \overline{\mathbb{R}^n_+}$, the limit map `limitGH`
recovers $P_n(a) = \mathrm{powGHFinClosure}\,a$. -/
theorem limitGH_extendZero (n : ℕ) (a : NonnegDecreasingFin n) :
    limitGH ⟨extendZero n a, extendZero_mem_vanishing n a⟩ = powGHFinClosure a := by
  have hlim := tendsto_powGHFinClosure_limitGH ⟨extendZero n a, extendZero_mem_vanishing n a⟩
  have hev : ∀ m : ℕ, n ≤ m →
      powGHFinClosure (truncateSeq m (extendZero n a)) = powGHFinClosure a := by
    intro m hm
    have htr : truncateSeq m (extendZero n a) = extendZeroFin m a := by
      ext k
      simp
    rw [htr, powGHFinClosure_extendZeroFin_eq hm a]
  exact tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ (hev m hm).symm⟩))

/-- Every $a \in c_0 \cap \overline{\ell^\infty_+}$ is the $\ell^\infty$-limit of its zero-extended
finite truncations `(extendZero n (truncateSeq n a))`. -/
theorem tendsto_extendZero_truncateSeq (a : VanishingNonincreasingNonnegSeq) :
    Filter.Tendsto (fun n : ℕ ↦ extendZero n (truncateSeq n a.1)) Filter.atTop (𝓝 a.1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have ha : Filter.Tendsto (seqVal a.1) Filter.atTop (𝓝 0) := a.2
  rw [Metric.tendsto_atTop] at ha
  obtain ⟨N, hN⟩ := ha ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have haN : seqVal a.1 n < ε := by
    have h := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (seqVal_nonneg a.1 n)] at h
    exact h
  rw [dist_nonincreasingNonnegSeq_eq_ciSup]
  have hle : (⨆ k : ℕ, |seqVal (extendZero n (truncateSeq n a.1)) k - seqVal a.1 k|) ≤
      seqVal a.1 n := by
    refine ciSup_le fun k ↦ ?_
    rw [seqVal_extendZero]
    split_ifs with hk
    · simp
    · rw [zero_sub, abs_neg, abs_of_nonneg (seqVal_nonneg a.1 k)]
      exact seqVal_antitone a.1 (Nat.not_lt.mp hk)
  exact hle.trans_lt haN

/-! ### Non-vacuity and refutation of full Theorem 1.1 on $\overline{\ell^\infty_+}$ -/

/-- Non-vacuity witness: $\overline{\ell^\infty_+}$ contains distinct strictly positive elements at
strictly positive distance, and $c_0 \cap \overline{\ell^\infty_+}$ contains distinct elements at
strictly positive distance. -/
theorem nonincreasingNonnegSeq_nondegenerate :
    (∃ a b : NonincreasingNonnegSeq, a ≠ b ∧ 0 < dist a b ∧ ∀ n : ℕ, 0 < seqVal a n) ∧
      (∃ x y : VanishingNonincreasingNonnegSeq, x ≠ y ∧ 0 < dist x y) := by
  let a : NonincreasingNonnegSeq :=
    ofAntitoneNonneg (fun n : ℕ ↦ 1 + 1 / ((n : ℝ) + 1))
      (fun m n hmn ↦ by
        have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
        linarith [one_div_le_one_div_of_le hpos hle])
      (fun _ ↦ by positivity)
  let b : NonincreasingNonnegSeq :=
    ofAntitoneNonneg (fun n : ℕ ↦ 1 / ((n : ℝ) + 1))
      (fun m n hmn ↦ by
        have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
        exact one_div_le_one_div_of_le hpos hle)
      (fun _ ↦ by positivity)
  have hab_dist : 0 < dist a b := by
    have h0 : |seqVal a 0 - seqVal b 0| ≤ dist a b := abs_seqVal_sub_le_dist a b 0
    have hval : |seqVal a 0 - seqVal b 0| = 1 := by
      simp [a, b]
    linarith
  have hab_ne : a ≠ b := fun h ↦ by simp [h] at hab_dist
  let x : VanishingNonincreasingNonnegSeq :=
    ⟨extendZero 1 (truncateSeq 1 a), extendZero_mem_vanishing 1 _⟩
  let y : VanishingNonincreasingNonnegSeq :=
    ⟨extendZero 0 (truncateSeq 0 a), extendZero_mem_vanishing 0 _⟩
  have ha0 : seqVal a 0 = 2 := by
    simp [a]
    norm_num
  have hxy_dist : 0 < dist x y := by
    have h0 : |seqVal x.1 0 - seqVal y.1 0| ≤ dist x.1 y.1 := abs_seqVal_sub_le_dist x.1 y.1 0
    have hx0 : seqVal x.1 0 = 2 := by
      change seqVal (extendZero 1 (truncateSeq 1 a)) 0 = 2
      rw [seqVal_extendZero, dite_eq_left Nat.zero_lt_one, truncateSeq_apply]
      exact ha0
    have hy0 : seqVal y.1 0 = 0 := by
      change seqVal (extendZero 0 (truncateSeq 0 a)) 0 = 0
      rw [seqVal_extendZero, dite_eq_right (Nat.not_lt_zero 0)]
    have hval : |seqVal x.1 0 - seqVal y.1 0| = 2 := by
      rw [hx0, hy0]
      norm_num
    change 0 < dist x.1 y.1
    linarith
  have hxy_ne : x ≠ y := fun h ↦ by simp [h] at hxy_dist
  have ha_pos : ∀ n : ℕ, 0 < seqVal a n := fun n ↦ by
    suffices h : 0 < 1 + 1 / ((n : ℝ) + 1) by simpa [a] using h
    positivity
  exact ⟨⟨a, b, hab_ne, hab_dist, ha_pos⟩, ⟨x, y, hxy_ne, hxy_dist⟩⟩

private lemma diam_le_add_two_mul_ghDist {X Y : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    Metric.diam (Set.univ : Set X) ≤
      Metric.diam (Set.univ : Set Y) + 2 * GromovHausdorff.ghDist X Y := by
  have hgh_nonneg : 0 ≤ GromovHausdorff.ghDist X Y := by
    rw [GromovHausdorff.ghDist]
    exact dist_nonneg
  have hle :
      ENNReal.ofReal (|Metric.diam (Set.univ : Set X) - Metric.diam (Set.univ : Set Y)| / 2) ≤
        ENNReal.ofReal (GromovHausdorff.ghDist X Y) := by
    rw [← GromovHausdorff.correspondenceEGHDist_eq_ofReal_ghDist]
    exact Metric.ofReal_abs_diam_sub_div_two_le_correspondenceEGHDist
  have hreal :
      |Metric.diam (Set.univ : Set X) - Metric.diam (Set.univ : Set Y)| / 2 ≤
        GromovHausdorff.ghDist X Y :=
    (ENNReal.ofReal_le_ofReal_iff hgh_nonneg).mp hle
  have habs :
      |Metric.diam (Set.univ : Set X) - Metric.diam (Set.univ : Set Y)| ≤
        2 * GromovHausdorff.ghDist X Y := by
    linarith
  have hsub := le_of_abs_le habs
  linarith

/-- Disproof of Theorem 1.1 (`ell2GHsp_20261026.tex`, lines 77–91) on all of
$\overline{\ell^\infty_+}$: there does not exist an isometric embedding
$\mathfrak{P} : \overline{\ell^\infty_+} \to \mathcal{M}$ into the Gromov–Hausdorff space. -/
theorem not_exists_isometry_nonincreasingNonnegSeq :
    ¬ ∃ P : NonincreasingNonnegSeq → GromovHausdorff.GHSpace, Isometry P := by
  classical
  rintro ⟨P, hP⟩
  let zeroSeq : NonincreasingNonnegSeq :=
    ofAntitoneNonneg (fun _ ↦ 0) (fun _ _ _ ↦ le_rfl) (fun _ ↦ le_rfl)
  let D₀ : ℝ := Metric.diam (Set.univ : Set (P zeroSeq).Rep)
  have hD₀_nonneg : 0 ≤ D₀ := Metric.diam_nonneg
  let M : ℝ := 100 * (D₀ + 1)
  have hM_pos : 0 < M := by positivity
  have hD₀_bound : D₀ ≤ M / 100 := by
    change D₀ ≤ 100 * (D₀ + 1) / 100
    linarith
  let constSeq : NonincreasingNonnegSeq :=
    ofAntitoneNonneg (fun _ ↦ M) (fun _ _ _ ↦ le_rfl) (fun _ ↦ hM_pos.le)
  let stepSeq : ℕ → NonincreasingNonnegSeq := fun k ↦
    ofAntitoneNonneg (fun n ↦ if n < k + 1 then 2 * M else 0)
      (fun i j hij ↦ by
        dsimp only
        split_ifs with hj hi hi
        · exact le_rfl
        · omega
        · linarith
        · exact le_rfl)
      (fun n ↦ by
        split_ifs <;> linarith)
  have hzeroSeq : ∀ n : ℕ, seqVal zeroSeq n = 0 :=
    fun n ↦ seqVal_ofAntitoneNonneg _ _ _ n
  have hconstSeq : ∀ n : ℕ, seqVal constSeq n = M :=
    fun n ↦ seqVal_ofAntitoneNonneg _ _ _ n
  have hstepSeq : ∀ k n : ℕ, seqVal (stepSeq k) n = if n < k + 1 then 2 * M else 0 :=
    fun k n ↦ seqVal_ofAntitoneNonneg _ _ _ n
  have hdist_zero_step : ∀ k : ℕ, dist zeroSeq (stepSeq k) = 2 * M := by
    intro k
    rw [dist_nonincreasingNonnegSeq_eq_ciSup]
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun n ↦ ?_
      rw [hzeroSeq n, hstepSeq k n]
      split_ifs
      · rw [zero_sub, abs_neg, abs_of_pos (by positivity)]
      · simp [hM_pos.le]
    · have hbdd : BddAbove (Set.range fun n : ℕ ↦ |seqVal zeroSeq n - seqVal (stepSeq k) n|) := by
        refine ⟨2 * M, ?_⟩
        rintro _ ⟨n, rfl⟩
        dsimp only
        rw [hzeroSeq n, hstepSeq k n]
        split_ifs
        · rw [zero_sub, abs_neg, abs_of_pos (by positivity)]
        · simp [hM_pos.le]
      have h0 := le_ciSup hbdd 0
      rw [hzeroSeq 0, hstepSeq k 0, ite_eq_left (Nat.zero_lt_succ k), zero_sub, abs_neg,
        abs_of_pos (by positivity)] at h0
      exact h0
  have hdist_const_step : ∀ k : ℕ, dist constSeq (stepSeq k) = M := by
    intro k
    rw [dist_nonincreasingNonnegSeq_eq_ciSup]
    have hterm : (fun n : ℕ ↦ |seqVal constSeq n - seqVal (stepSeq k) n|) = fun _ ↦ M := by
      ext n
      rw [hconstSeq n, hstepSeq k n]
      split_ifs
      · have hsub : M - 2 * M = -M := by ring
        rw [hsub, abs_neg, abs_of_pos hM_pos]
      · rw [sub_zero, abs_of_pos hM_pos]
    rw [hterm, ciSup_const]
  have hdist_step_lt : ∀ {k m : ℕ}, k < m → dist (stepSeq k) (stepSeq m) = 2 * M := by
    intro k m hkm
    rw [dist_nonincreasingNonnegSeq_eq_ciSup]
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun n ↦ ?_
      rw [hstepSeq k n, hstepSeq m n]
      split_ifs <;> simp [abs_of_pos hM_pos, hM_pos.le]
    · have hbdd : BddAbove (Set.range fun n : ℕ ↦ |seqVal (stepSeq k) n - seqVal (stepSeq m) n|) :=
        ⟨2 * M, by
          rintro _ ⟨n, rfl⟩
          dsimp only
          rw [hstepSeq k n, hstepSeq m n]
          split_ifs <;> simp [abs_of_pos hM_pos, hM_pos.le]⟩
      have hat := le_ciSup hbdd (k + 1)
      have hnot : ¬ k + 1 < k + 1 := Nat.lt_irrefl _
      have hlt : k + 1 < m + 1 := Nat.add_lt_add_right hkm 1
      rw [hstepSeq k (k + 1), hstepSeq m (k + 1), ite_eq_right hnot, ite_eq_left hlt, zero_sub,
        abs_neg, abs_of_pos (by positivity)] at hat
      exact hat
  have hdist_step_step : ∀ {k m : ℕ}, k ≠ m → dist (stepSeq k) (stepSeq m) = 2 * M := by
    intro k m hne
    rcases lt_trichotomy k m with hkm | rfl | hmk
    · exact hdist_step_lt hkm
    · exact absurd rfl hne
    · rw [dist_comm]
      exact hdist_step_lt hmk
  let X := (P constSeq).Rep
  let Y : ℕ → Type := fun k ↦ (P (stepSeq k)).Rep
  have hdiam_Y : ∀ k : ℕ, Metric.diam (Set.univ : Set (Y k)) ≤ 4.01 * M := by
    intro k
    have hgh : GromovHausdorff.ghDist (Y k) (P zeroSeq).Rep = 2 * M := by
      rw [← GromovHausdorff.dist_ghDist, hP.dist_eq, dist_comm, hdist_zero_step k]
    have hle := diam_le_add_two_mul_ghDist (X := Y k) (Y := (P zeroSeq).Rep)
    change Metric.diam (Set.univ : Set (Y k)) ≤
      D₀ + 2 * GromovHausdorff.ghDist (Y k) (P zeroSeq).Rep at hle
    linarith
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    Metric.totallyBounded_iff.mp (isCompact_univ (X := X)).totallyBounded (M / 20) (by positivity)
  let _ : Fintype t := ht_fin.fintype
  have hcov_ball : ∀ x : X, ∃ u : t, dist x u.1 < M / 20 := by
    intro x
    have hx : x ∈ ⋃ y ∈ t, Metric.ball y (M / 20) := ht_cov (Set.mem_univ x)
    simp only [Set.mem_iUnion, Metric.mem_ball, exists_prop] at hx
    obtain ⟨u, hu, hdu⟩ := hx
    exact ⟨⟨u, hu⟩, hdu⟩
  have hlabel : ∀ k : ℕ, ∃ (Γ : Set (X × Y k)),
      Metric.IsCorrespondence Γ ∧ Metric.distortion Γ = 2 * M ∧
        Metric.edistortion Γ ≠ ⊤ := by
    intro k
    refine ⟨GromovHausdorff.optimalCorrespondence X (Y k),
      GromovHausdorff.isCorrespondence_optimalCorrespondence X (Y k), ?_, ?_⟩
    · rw [GromovHausdorff.distortion_optimalCorrespondence, ← GromovHausdorff.dist_ghDist,
        hP.dist_eq, hdist_const_step k]
    · exact Metric.edistortion_ne_top_of_compactSpace _
  choose Γ hΓ_corr hΓ_dist hΓ_fin using hlabel
  let pickX : ∀ (k : ℕ) (y : Y k), X := fun k y ↦ Classical.choose ((hΓ_corr k).2 y)
  have hpickX_mem : ∀ (k : ℕ) (y : Y k), (pickX k y, y) ∈ Γ k :=
    fun k y ↦ Classical.choose_spec ((hΓ_corr k).2 y)
  let uOf : ∀ (k : ℕ), Y k → t := fun k y ↦ Classical.choose (hcov_ball (pickX k y))
  have huOf_dist : ∀ (k : ℕ) (y : Y k), dist (pickX k y) (uOf k y).1 < M / 20 :=
    fun k y ↦ Classical.choose_spec (hcov_ball (pickX k y))
  have hfiber_diam : ∀ (k : ℕ) (y₁ y₂ : Y k), uOf k y₁ = uOf k y₂ →
      dist y₁ y₂ ≤ 2.1 * M := by
    intro k y₁ y₂ hu
    have hx₁ := huOf_dist k y₁
    have hx₂ := huOf_dist k y₂
    rw [hu] at hx₁
    have hdx : dist (pickX k y₁) (pickX k y₂) ≤ M / 10 := by
      have htri := dist_triangle (pickX k y₁) (uOf k y₂).1 (pickX k y₂)
      rw [dist_comm (uOf k y₂).1 (pickX k y₂)] at htri
      linarith
    have hsub := Metric.abs_dist_sub_le_distortion (hΓ_fin k) (hpickX_mem k y₁) (hpickX_mem k y₂)
    change |dist (pickX k y₁) (pickX k y₂) - dist y₁ y₂| ≤ Metric.distortion (Γ k) at hsub
    rw [hΓ_dist k] at hsub
    have hle := neg_le_of_abs_le hsub
    linarith
  let nearSet : ∀ (k : ℕ), Y k → Finset t := fun k y ↦
    Finset.univ.filter fun u : t ↦ ∃ a : Y k, uOf k a = u ∧ dist y a ≤ M / 2
  have huOf_mem_nearSet : ∀ (k : ℕ) (y : Y k), uOf k y ∈ nearSet k y := by
    intro k y
    dsimp only [nearSet]
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, ⟨y, rfl, by simp; linarith⟩⟩
  let sig : ℕ → Finset (Finset t) := fun k ↦
    Finset.univ.filter fun S : Finset t ↦ ∃ y : Y k, nearSet k y = S
  obtain ⟨k, m, hne, hsig⟩ := Finite.exists_ne_map_eq_of_infinite sig
  let R : Set (Y k × Y m) := {p | nearSet k p.1 = nearSet m p.2}
  have hR_corr : Metric.IsCorrespondence R := by
    constructor
    · intro y
      have hy : nearSet k y ∈ sig k := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, ⟨y, rfl⟩⟩
      rw [hsig, Finset.mem_filter] at hy
      obtain ⟨z, hz⟩ := hy.2
      exact ⟨z, hz.symm⟩
    · intro z
      have hz : nearSet m z ∈ sig m := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, ⟨z, rfl⟩⟩
      rw [← hsig, Finset.mem_filter] at hz
      obtain ⟨y, hy⟩ := hz.2
      exact ⟨y, hy⟩
  have hR_bound : ∀ p ∈ R, ∀ q ∈ R, |dist p.1 q.1 - dist p.2 q.2| ≤ 3.6 * M := by
    rintro ⟨y₁, z₁⟩ (h₁ : nearSet k y₁ = nearSet m z₁) ⟨y₂, z₂⟩ (h₂ : nearSet k y₂ = nearSet m z₂)
    by_cases hcommon : (nearSet k y₁ ∩ nearSet k y₂).Nonempty
    · obtain ⟨u, hu⟩ := hcommon
      rw [Finset.mem_inter] at hu
      have hy₁u : u ∈ nearSet k y₁ := hu.1
      have hy₂u : u ∈ nearSet k y₂ := hu.2
      have hz₁u : u ∈ nearSet m z₁ := h₁ ▸ hy₁u
      have hz₂u : u ∈ nearSet m z₂ := h₂ ▸ hy₂u
      rw [Finset.mem_filter] at hy₁u hy₂u hz₁u hz₂u
      obtain ⟨a₁, ha₁_u, ha₁_d⟩ := hy₁u.2
      obtain ⟨a₂, ha₂_u, ha₂_d⟩ := hy₂u.2
      obtain ⟨b₁, hb₁_u, hb₁_d⟩ := hz₁u.2
      obtain ⟨b₂, hb₂_u, hb₂_d⟩ := hz₂u.2
      have ha_d : dist a₁ a₂ ≤ 2.1 * M := hfiber_diam k a₁ a₂ (ha₁_u.trans ha₂_u.symm)
      have hb_d : dist b₁ b₂ ≤ 2.1 * M := hfiber_diam m b₁ b₂ (hb₁_u.trans hb₂_u.symm)
      have hdy : dist y₁ y₂ ≤ 3.1 * M := by
        have h1 := dist_triangle y₁ a₁ y₂
        have h2 := dist_triangle a₁ a₂ y₂
        rw [dist_comm a₂ y₂] at h2
        linarith
      have hdz : dist z₁ z₂ ≤ 3.1 * M := by
        have h1 := dist_triangle z₁ b₁ z₂
        have h2 := dist_triangle b₁ b₂ z₂
        rw [dist_comm b₂ z₂] at h2
        linarith
      have hdy0 : 0 ≤ dist y₁ y₂ := dist_nonneg
      have hdz0 : 0 ≤ dist z₁ z₂ := dist_nonneg
      rw [abs_le]
      constructor <;> linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hcommon
      have hy_far : M / 2 < dist y₁ y₂ := by
        by_contra hle
        push Not at hle
        have hu₂ : uOf k y₂ ∈ nearSet k y₂ := huOf_mem_nearSet k y₂
        have hu₁ : uOf k y₂ ∈ nearSet k y₁ := by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, ⟨y₂, rfl, hle⟩⟩
        have hinter : uOf k y₂ ∈ nearSet k y₁ ∩ nearSet k y₂ :=
          Finset.mem_inter.mpr ⟨hu₁, hu₂⟩
        rw [hcommon] at hinter
        exact Finset.notMem_empty _ hinter
      have hz_far : M / 2 < dist z₁ z₂ := by
        by_contra hle
        push Not at hle
        have hu₂ : uOf m z₂ ∈ nearSet m z₂ := huOf_mem_nearSet m z₂
        have hu₁ : uOf m z₂ ∈ nearSet m z₁ := by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, ⟨z₂, rfl, hle⟩⟩
        rw [← h₁] at hu₁
        rw [← h₂] at hu₂
        have hinter : uOf m z₂ ∈ nearSet k y₁ ∩ nearSet k y₂ :=
          Finset.mem_inter.mpr ⟨hu₁, hu₂⟩
        rw [hcommon] at hinter
        exact Finset.notMem_empty _ hinter
      have hdy_le : dist y₁ y₂ ≤ 4.01 * M :=
        (Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace (Set.mem_univ y₁)
          (Set.mem_univ y₂)).trans (hdiam_Y k)
      have hdz_le : dist z₁ z₂ ≤ 4.01 * M :=
        (Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace (Set.mem_univ z₁)
          (Set.mem_univ z₂)).trans (hdiam_Y m)
      rw [abs_le]
      constructor <;> linarith
  have hedist_le : Metric.edistortion R ≤ ENNReal.ofReal (3.6 * M) := by
    rw [Metric.edistortion_le_iff]
    intro p hp q hq
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (hR_bound p hp q hq)
  have hdist_le : Metric.distortion R ≤ 3.6 * M := by
    rw [Metric.distortion_def, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ 3.6 * M)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hedist_le
  have hgh_le : GromovHausdorff.ghDist (Y k) (Y m) ≤ 1.8 * M := by
    have hgh := GromovHausdorff.ghDist_le_half_distortion hR_corr
    linarith
  have hgh_eq : GromovHausdorff.ghDist (Y k) (Y m) = 2 * M := by
    rw [← GromovHausdorff.dist_ghDist, hP.dist_eq, hdist_step_step hne]
  linarith

/-- Explicit distance-equation form of the disproof of Theorem 1.1 (`ell2GHsp_20261026.tex`,
lines 85–90): there does not exist a map $\mathfrak{P} : \overline{\ell^\infty_+} \to \mathcal{M}$
satisfying $d_{\mathrm{GH}}(\mathfrak{P}(a), \mathfrak{P}(b)) = \sup_{n \in \mathbb{N}} |a_n - b_n|$
for all $a, b \in \overline{\ell^\infty_+}$. -/
theorem not_exists_dist_eq_nonincreasingNonnegSeq :
    ¬ ∃ P : NonincreasingNonnegSeq → GromovHausdorff.GHSpace,
      ∀ a b : NonincreasingNonnegSeq,
        dist (P a) (P b) = ⨆ n : ℕ, |seqVal a n - seqVal b n| := by
  rintro ⟨P, hP⟩
  apply not_exists_isometry_nonincreasingNonnegSeq
  refine ⟨P, Isometry.of_dist_eq fun a b ↦ ?_⟩
  rw [hP a b, dist_nonincreasingNonnegSeq_eq_ciSup]

end Papers.arxiv_2610_34727
