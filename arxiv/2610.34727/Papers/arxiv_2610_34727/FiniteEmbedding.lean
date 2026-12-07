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

public import Papers.arxiv_2610_34727.Combinatorics

/-!
# Finite-Dimensional Isometric Embedding for `arXiv:2610.34727v1`

Formalizes Section 3 and the closure extension in Section 4: for every $n \in \mathbb{N}$,
$$2\,d_{\mathrm{GH}}(P_n(a), P_n(b)) = \sup_{k \in [n]} |a_k - b_k|$$
for all $a, b \in \mathbb{R}^n_+$ and, by continuous extension, for all
$a, b \in \overline{\mathbb{R}^n_+}$.

## Main declarations

- `Papers.arxiv_2610_34727.diffCorr`: difference correspondence $\Phi \subseteq
  \mathfrak{P}_n^* \times \mathfrak{P}_n^*$ derived from a correspondence $\Gamma \subseteq
  \mathfrak{P}_n \times \mathfrak{P}_n$.
- `Papers.arxiv_2610_34727.exists_bijection_subset_diffCorr`: extraction of a bijection
  $\phi : \mathfrak{P}_n^* \simeq \mathfrak{P}_n^*$ contained in $\mathrm{diffCorr}(\Gamma)$.
- `Papers.arxiv_2610_34727.sup_abs_sub_le_distortion`: lower bound
  $\sup_{k \in [n]} |a_k - b_k| \le \mathrm{dis}(\Gamma, d_a, d_b)$.
- `Papers.arxiv_2610_34727.two_mul_ghDist_powGHFin`: exact identity
  $2\,d_{\mathrm{GH}}(P_n(a), P_n(b)) = \sup_{k \in [n]} |a_k - b_k|$ on $\mathbb{R}^n_+$.
- `Papers.arxiv_2610_34727.two_mul_dist_powGHFinClosure`: extension
  $2\,d_{\mathrm{GH}}(P_n(a), P_n(b)) = \sup_{k \in [n]} |a_k - b_k|$ to
  $\overline{\mathbb{R}^n_+}$.

## Source correspondence

- `ell2GHsp_20261026.tex`, Section 3 (lines 207–358),
  Section 4 (lines 385–389).

## Formalization Notes

None.
-/

public section

open scoped symmDiff Topology

namespace Papers.arxiv_2610_34727

/-! ### Difference correspondence $\Phi$ and distortion lower bound -/

/-- Difference correspondence $\Phi = \{e_0 \triangle e_1 \mid e_0, e_1 \in \Gamma,\,
s(e_0) \ne s(e_1),\, t(e_0) \ne t(e_1)\} \subseteq \mathfrak{P}_n^* \times \mathfrak{P}_n^*$
associated to $\Gamma \subseteq \mathfrak{P}_n \times \mathfrak{P}_n$. -/
def diffCorr {n : ℕ} {a b : PosDecreasingFin n}
    (Γ : Set (PowMetricSpace a × PowMetricSpace b)) :
    Set (NonemptyFinSubset n × NonemptyFinSubset n) :=
  {p | ∃ e₀ ∈ Γ, ∃ e₁ ∈ Γ,
    ∃ (hx : e₀.1.val ∆ e₁.1.val ≠ ∅) (hy : e₀.2.val ∆ e₁.2.val ≠ ∅),
      p = (⟨e₀.1.val ∆ e₁.1.val, hx⟩, ⟨e₀.2.val ∆ e₁.2.val, hy⟩)}

/-- Membership characterization of `diffCorr`. -/
@[simp]
theorem mem_diffCorr_iff {n : ℕ} {a b : PosDecreasingFin n}
    {Γ : Set (PowMetricSpace a × PowMetricSpace b)}
    {p : NonemptyFinSubset n × NonemptyFinSubset n} :
    p ∈ diffCorr Γ ↔
      ∃ e₀ ∈ Γ, ∃ e₁ ∈ Γ,
        ∃ (hx : e₀.1.val ∆ e₁.1.val ≠ ∅) (hy : e₀.2.val ∆ e₁.2.val ≠ ∅),
          p = (⟨e₀.1.val ∆ e₁.1.val, hx⟩, ⟨e₀.2.val ∆ e₁.2.val, hy⟩) :=
  Iff.rfl

/-- Every correspondence $\Gamma \in \mathrm{GHC}(\mathfrak{P}_n, \mathfrak{P}_n)$ induces a
bijection $\phi : \mathfrak{P}_n^* \simeq \mathfrak{P}_n^*$ contained in `diffCorr Γ`. -/
theorem exists_bijection_subset_diffCorr {n : ℕ} {a b : PosDecreasingFin n}
    {Γ : Set (PowMetricSpace a × PowMetricSpace b)} (hΓ : Metric.IsCorrespondence Γ) :
    ∃ φ : NonemptyFinSubset n ≃ NonemptyFinSubset n, ∀ x : NonemptyFinSubset n,
      (x, φ x) ∈ diffCorr Γ := by
  classical
  choose f hf using fun x : Finset (Fin n) ↦ hΓ.1 ⟨x⟩
  let y₀ : Finset (Fin n) := (f ∅).val
  have hy₀ : ((⟨∅⟩ : PowMetricSpace a), (⟨y₀⟩ : PowMetricSpace b)) ∈ Γ := hf ∅
  let g : Finset (Fin n) → Finset (Fin n) := fun y ↦
    if hy : y = y₀ then ∅ else (Classical.choose (hΓ.2 ⟨y⟩)).val
  have hg : ∀ y : Finset (Fin n), ((⟨g y⟩ : PowMetricSpace a), (⟨y⟩ : PowMetricSpace b)) ∈ Γ := by
    intro y
    dsimp only [g]
    split_ifs with hy
    · subst hy
      exact hy₀
    · exact Classical.choose_spec (hΓ.2 ⟨y⟩)
  have hgf : g (f ∅).val = ∅ := by
    dsimp only [g]
    exact dite_eq_left rfl
  obtain ⟨φ, hφ⟩ := exists_bijection_subset_inducedCorr (f := fun x ↦ (f x).val) (g := g) hgf
  refine ⟨φ, fun x ↦ ?_⟩
  obtain ⟨u, v, hu, hv, hp⟩ := (mem_inducedCorr_iff).mp (hφ x)
  rw [mem_diffCorr_iff]
  exact ⟨(⟨u⟩, f u), hf u, (⟨g v⟩, ⟨v⟩), hg v, hu, hv, hp⟩

/-- For any correspondence $\Gamma \in \mathrm{GHC}(P_n(a), P_n(b))$ and every $k \in [n]$,
$|a_k - b_k| \le \mathrm{dis}(\Gamma, d_a, d_b)$. -/
theorem abs_sub_le_distortion {n : ℕ} {a b : PosDecreasingFin n}
    {Γ : Set (PowMetricSpace a × PowMetricSpace b)} (hΓ : Metric.IsCorrespondence Γ)
    (k : Fin n) :
    |a.1 k - b.1 k| ≤ Metric.distortion Γ := by
  have hfin : Metric.edistortion Γ ≠ ⊤ := Metric.edistortion_ne_top_of_compactSpace Γ
  obtain ⟨φ, hφ⟩ := exists_bijection_subset_diffCorr hΓ
  have hpair : ∀ x : NonemptyFinSubset n,
      |a.1 x.minElem - b.1 (φ x).minElem| ≤ Metric.distortion Γ := by
    intro x
    obtain ⟨e₀, he₀, e₁, he₁, hx, hy, hp⟩ := (mem_diffCorr_iff).mp (hφ x)
    have hx_eq : x = ⟨e₀.1.val ∆ e₁.1.val, hx⟩ := congrArg Prod.fst hp
    have hy_eq : φ x = ⟨e₀.2.val ∆ e₁.2.val, hy⟩ := congrArg Prod.snd hp
    have hdx : dist e₀.1 e₁.1 = a.1 x.minElem := by
      rw [PowMetricSpace.dist_eq, hx_eq, finPairing_nonempty a.1
        (Finset.nonempty_iff_ne_empty.mpr hx), NonemptyFinSubset.minElem_def]
    have hdy : dist e₀.2 e₁.2 = b.1 (φ x).minElem := by
      rw [PowMetricSpace.dist_eq, hy_eq, finPairing_nonempty b.1
        (Finset.nonempty_iff_ne_empty.mpr hy), NonemptyFinSubset.minElem_def]
    rw [← hdx, ← hdy]
    exact Metric.abs_dist_sub_le_distortion hfin he₀ he₁
  obtain ⟨i, hi⟩ := exists_min_monotone_equiv n
  let M : ℕ := Fintype.card (NonemptyFinSubset n)
  let c : Fin M → ℝ := fun m ↦ a.1 (i.symm m).minElem
  let d : Fin M → ℝ := fun m ↦ b.1 (i.symm m).minElem
  have hc_ant : Antitone c := fun _ _ hm ↦ a.antitone (hi _ _ hm)
  have hd_ant : Antitone d := fun _ _ hm ↦ b.antitone (hi _ _ hm)
  let σ : Equiv.Perm (Fin M) := (i.symm.trans φ).trans i
  let x₀ : NonemptyFinSubset n := ⟨{k}, Finset.singleton_ne_empty k⟩
  let _ : Nonempty (Fin M) := ⟨i x₀⟩
  have hx₀_min : x₀.minElem = k := by
    rw [NonemptyFinSubset.minElem_def]
    simp [x₀]
  have hle_c : |a.1 k - b.1 k| ≤ ⨆ m : Fin M, |c m - d m| := by
    rw [← hx₀_min]
    have h1 : |a.1 x₀.minElem - b.1 x₀.minElem| = |c (i x₀) - d (i x₀)| := by
      simp [c, d]
    rw [h1]
    exact le_ciSup (f := fun m : Fin M ↦ |c m - d m|) (Set.toFinite _).bddAbove (i x₀)
  have hle_perm : (⨆ m : Fin M, |c m - d (σ m)|) ≤ Metric.distortion Γ := by
    refine ciSup_le fun m ↦ ?_
    have hσm : d (σ m) = b.1 (φ (i.symm m)).minElem := by
      simp [d, σ]
    rw [hσm]
    exact hpair (i.symm m)
  exact hle_c.trans ((sup_abs_sub_le_perm hc_ant hd_ant σ).trans hle_perm)

/-- Lower bound $\sup_{k \in [n]} |a_k - b_k| \le \mathrm{dis}(\Gamma, d_a, d_b)$ for any
correspondence $\Gamma \in \mathrm{GHC}(P_n(a), P_n(b))$. -/
theorem sup_abs_sub_le_distortion {n : ℕ} {a b : PosDecreasingFin n}
    {Γ : Set (PowMetricSpace a × PowMetricSpace b)} (hΓ : Metric.IsCorrespondence Γ) :
    (⨆ k : Fin n, |a.1 k - b.1 k|) ≤ Metric.distortion Γ := by
  rcases isEmpty_or_nonempty (Fin n) with hempty | hne
  · simp [Metric.distortion_nonneg Γ]
  · exact ciSup_le fun k ↦ abs_sub_le_distortion hΓ k

/-! ### Exact finite-dimensional identity on $\mathbb{R}^n_+$ and $\overline{\mathbb{R}^n_+}$ -/

/-- Section 3 main identity: for all $a, b \in \mathbb{R}^n_+$,
$2\,d_{\mathrm{GH}}(P_n(a), P_n(b)) = \sup_{k \in [n]} |a_k - b_k|$. -/
theorem two_mul_ghDist_powGHFin {n : ℕ} (a b : PosDecreasingFin n) :
    2 * GromovHausdorff.ghDist (PowMetricSpace a) (PowMetricSpace b) =
      ⨆ k : Fin n, |a.1 k - b.1 k| := by
  refine le_antisymm ?_ ?_
  · let R : Set (PowMetricSpace a × PowMetricSpace b) := {p | p.1.val = p.2.val}
    have hR : Metric.IsCorrespondence R :=
      ⟨fun x ↦ ⟨⟨x.val⟩, rfl⟩, fun y ↦ ⟨⟨y.val⟩, rfl⟩⟩
    have hdist_le : Metric.distortion R ≤ ⨆ k : Fin n, |a.1 k - b.1 k| := by
      have hsup_nonneg : 0 ≤ ⨆ k : Fin n, |a.1 k - b.1 k| := by
        rcases isEmpty_or_nonempty (Fin n) with hempty | hne
        · simp
        · obtain ⟨k₀⟩ := hne
          exact (abs_nonneg (a.1 k₀ - b.1 k₀)).trans
            (le_ciSup (f := fun k : Fin n ↦ |a.1 k - b.1 k|) (Set.toFinite _).bddAbove k₀)
      rw [Metric.distortion_def, ← ENNReal.toReal_ofReal hsup_nonneg]
      gcongr
      · exact ENNReal.ofReal_ne_top
      · rw [Metric.edistortion_le_iff]
        rintro ⟨x₁, y₁⟩ (h₁ : x₁.val = y₁.val) ⟨x₂, y₂⟩ (h₂ : x₂.val = y₂.val)
        rw [edist_dist, Real.dist_eq, PowMetricSpace.dist_eq, PowMetricSpace.dist_eq, ← h₁, ← h₂]
        apply ENNReal.ofReal_le_ofReal
        set s : Finset (Fin n) := x₁.val ∆ x₂.val
        rcases s.eq_empty_or_nonempty with hs | hs
        · simp [hs, hsup_nonneg]
        · rw [finPairing_nonempty a.1 hs, finPairing_nonempty b.1 hs]
          exact le_ciSup (f := fun k : Fin n ↦ |a.1 k - b.1 k|)
            (Set.toFinite _).bddAbove (s.min' hs)
    have hgh := GromovHausdorff.ghDist_le_half_distortion hR
    linarith
  · have hopt := sup_abs_sub_le_distortion
      (GromovHausdorff.isCorrespondence_optimalCorrespondence
        (PowMetricSpace a) (PowMetricSpace b))
    rwa [GromovHausdorff.distortion_optimalCorrespondence] at hopt

/-- Distance form of `two_mul_ghDist_powGHFin` in `GromovHausdorff.GHSpace`. -/
theorem two_mul_dist_powGHFin {n : ℕ} (a b : PosDecreasingFin n) :
    2 * dist (powGHFin a) (powGHFin b) = ⨆ k : Fin n, |a.1 k - b.1 k| := by
  rw [dist_powGHFin]
  exact two_mul_ghDist_powGHFin a b

private lemma dist_powGHFin_liftPosFin_powGHFinClosure_le {n : ℕ}
    (a : NonnegDecreasingFin n) (ε : ℝ) (hε : 0 < ε) :
    dist (powGHFin (liftPosFin a ε hε)) (powGHFinClosure a) ≤ ε / 2 := by
  let _ : CompactSpace (SeparationQuotient (PowPseudoSpace a)) :=
    SeparationQuotient.surjective_mk.compactSpace SeparationQuotient.continuous_mk
  let a' : PosDecreasingFin n := liftPosFin a ε hε
  let R : Set (PowMetricSpace a' × SeparationQuotient (PowPseudoSpace a)) :=
    {p | SeparationQuotient.mk ⟨p.1.val⟩ = p.2}
  have hR : Metric.IsCorrespondence R := by
    refine ⟨fun x ↦ ⟨SeparationQuotient.mk ⟨x.val⟩, rfl⟩, fun q ↦ ?_⟩
    obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk q
    exact ⟨⟨y.val⟩, rfl⟩
  have hdist_le : Metric.distortion R ≤ ε := by
    rw [Metric.distortion_def, ← ENNReal.toReal_ofReal hε.le]
    gcongr
    · exact ENNReal.ofReal_ne_top
    · rw [Metric.edistortion_le_iff]
      rintro ⟨x₁, q₁⟩ (h₁ : SeparationQuotient.mk ⟨x₁.val⟩ = q₁)
        ⟨x₂, q₂⟩ (h₂ : SeparationQuotient.mk ⟨x₂.val⟩ = q₂)
      subst h₁ h₂
      rw [edist_dist, Real.dist_eq, SeparationQuotient.dist_mk,
        PowMetricSpace.dist_eq, PowPseudoSpace.dist_eq]
      apply ENNReal.ofReal_le_ofReal
      set s : Finset (Fin n) := x₁.val ∆ x₂.val
      rcases s.eq_empty_or_nonempty with hs | hs
      · simp [hs, hε.le]
      · rw [finPairing_nonempty a'.1 hs, finPairing_nonempty a.1 hs, liftPosFin_apply]
        have hdiff : a.1 (s.min' hs) + ε - a.1 (s.min' hs) = ε := by ring
        rw [hdiff, abs_of_pos hε]
  have hgh : GromovHausdorff.ghDist (PowMetricSpace a')
      (SeparationQuotient (PowPseudoSpace a)) ≤ Metric.distortion R / 2 :=
    GromovHausdorff.ghDist_le_half_distortion hR
  rw [dist_powGHFin_powGHFinClosure]
  linarith

/-- Extension of the finite-dimensional isometric identity to the closure
$\overline{\mathbb{R}^n_+}$: for all $a, b \in \overline{\mathbb{R}^n_+}$,
$2\,d_{\mathrm{GH}}(P_n(a), P_n(b)) = \sup_{k \in [n]} |a_k - b_k|$. -/
theorem two_mul_dist_powGHFinClosure {n : ℕ} (a b : NonnegDecreasingFin n) :
    2 * dist (powGHFinClosure a) (powGHFinClosure b) = ⨆ k : Fin n, |a.1 k - b.1 k| := by
  let ε : ℕ → ℝ := fun m ↦ ((1 : ℝ) / 2) ^ m
  have hε_pos : ∀ m : ℕ, 0 < ε m := fun _ ↦ by positivity
  have hε_tendsto : Filter.Tendsto ε Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hε_half : Filter.Tendsto (fun m : ℕ ↦ ε m / 2) Filter.atTop (𝓝 0) := by
    simpa using hε_tendsto.div_const 2
  let aSeq : ℕ → GromovHausdorff.GHSpace := fun m ↦ powGHFin (liftPosFin a (ε m) (hε_pos m))
  let bSeq : ℕ → GromovHausdorff.GHSpace := fun m ↦ powGHFin (liftPosFin b (ε m) (hε_pos m))
  have ha_tendsto : Filter.Tendsto aSeq Filter.atTop (𝓝 (powGHFinClosure a)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg)
      (fun m ↦ dist_powGHFin_liftPosFin_powGHFinClosure_le a (ε m) (hε_pos m)) hε_half
  have hb_tendsto : Filter.Tendsto bSeq Filter.atTop (𝓝 (powGHFinClosure b)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg)
      (fun m ↦ dist_powGHFin_liftPosFin_powGHFinClosure_le b (ε m) (hε_pos m)) hε_half
  have hlim : Filter.Tendsto (fun m : ℕ ↦ 2 * dist (aSeq m) (bSeq m)) Filter.atTop
      (𝓝 (2 * dist (powGHFinClosure a) (powGHFinClosure b))) :=
    (ha_tendsto.dist hb_tendsto).const_mul 2
  have hconst : ∀ m : ℕ, 2 * dist (aSeq m) (bSeq m) = ⨆ k : Fin n, |a.1 k - b.1 k| := by
    intro m
    rw [two_mul_dist_powGHFin]
    congr 1 with k
    simp [liftPosFin_apply]
  have hlim' : Filter.Tendsto (fun _ : ℕ ↦ ⨆ k : Fin n, |a.1 k - b.1 k|) Filter.atTop
      (𝓝 (2 * dist (powGHFinClosure a) (powGHFinClosure b))) := by
    simpa only [hconst] using hlim
  exact tendsto_nhds_unique hlim' tendsto_const_nhds

end Papers.arxiv_2610_34727
