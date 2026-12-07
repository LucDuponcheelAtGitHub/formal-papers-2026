module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Peter Harremoës,
"An Information Theoretic Proof of the Radon-Nikodym Theorem",
arXiv:2601.09308 (v2), https://arxiv.org/abs/2601.09308.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2601_09308.LatticeDivergence

/-!
# General Lattice Divergences and $\sigma$-Finite Support Decomposition

Formalization of the first part of the second half of Section III ("Information divergences",
`RadonArXiv.tex` lines 450–505) of Peter Harremoës, *An Information Theoretic Proof of the
Radon-Nikodym Theorem* (`arXiv:2601.09308v2`), building on
`Papers.arxiv_2601_09308.LatticeDivergence`.

We formalize:
1. **General distributive lattice divergence, homogeneity, and Gibbs' inequality**
   (`RadonArXiv.tex` lines 450–463): `distribLatticeKLDiv`, `distribLatticeKLDiv_smul`, and
   `distribLatticeKLDiv_eq_zero_iff`.
2. **Proposition 10 (, `RadonArXiv.tex` lines 464–487)**
   (`IsSigmaFiniteValuation`, `exists_monotone_finSublattice_seq_of_distribLatticeKLDiv_ne_top`,
   `exists_sublattice_sigmaFinite_distribLatticeKLDiv_eq`): if $D(\mu \Vert \nu) < \infty$, there
   exists a sublattice $K \subseteq L$ containing $\bot$ on which both $\mu$ and $\nu$ are
   $\sigma$-finite and $D(\mu|_K \Vert \nu|_K) = D(\mu \Vert \nu)$.
3. **Corollary 11 (, `RadonArXiv.tex` lines 488–505)**
   (`measureLatticeKLDiv`, `ennrealScalarKLDiv_apply_le_measureLatticeKLDiv`,
   `measure_eq_top_iff_of_measureLatticeKLDiv_ne_top`,
   `absolutelyContinuous_of_measureLatticeKLDiv_ne_top`, `measureLatticeKLDiv_eq_zero_iff`,
   `exists_sigmaFinite_decomposition_of_measureLatticeKLDiv_ne_top`,
   `sFinite_iff_of_measureLatticeKLDiv_ne_top`): existence of a measurable set $B$ where $\mu|_B$
   and $\nu|_B$ are $\sigma$-finite and $\mu|_{B^c} = \nu|_{B^c}$, together with $s$-finiteness
   equivalence `SFinite μ ↔ SFinite ν`.

## Main declarations

* `Papers.arxiv_2601_09308.distribLatticeKLDiv`,
  `Papers.arxiv_2601_09308.distribLatticeKLDiv_smul`,
  `Papers.arxiv_2601_09308.distribLatticeKLDiv_eq_zero_iff`
* `Papers.arxiv_2601_09308.IsSigmaFiniteValuation`,
  `Papers.arxiv_2601_09308.exists_monotone_finSublattice_seq_of_distribLatticeKLDiv_ne_top`,
  `Papers.arxiv_2601_09308.exists_sublattice_sigmaFinite_distribLatticeKLDiv_eq`
* `Papers.arxiv_2601_09308.measureLatticeKLDiv`,
  `Papers.arxiv_2601_09308.exists_monotone_finSublattice_seq_of_measureLatticeKLDiv_ne_top`,
  `Papers.arxiv_2601_09308.ennrealScalarKLDiv_apply_le_measureLatticeKLDiv`,
  `Papers.arxiv_2601_09308.measure_eq_top_iff_of_measureLatticeKLDiv_ne_top`,
  `Papers.arxiv_2601_09308.absolutelyContinuous_of_measureLatticeKLDiv_ne_top`,
  `Papers.arxiv_2601_09308.measureLatticeKLDiv_eq_zero_iff`,
  `Papers.arxiv_2601_09308.exists_sigmaFinite_decomposition_of_measureLatticeKLDiv_ne_top`,
  `Papers.arxiv_2601_09308.sFinite_iff_of_measureLatticeKLDiv_ne_top`

## Source correspondence

* `RadonArXiv.tex` (`arXiv:2601.09308v2`, Section III,
  lines 450–505):
  - Lines 450–463: `distribLatticeKLDiv`, `distribLatticeKLDiv_smul`,
    `distribLatticeKLDiv_eq_zero_iff`.
  - Proposition 10 (, lines 464–487): `IsSigmaFiniteValuation`,
    `exists_monotone_finSublattice_seq_of_distribLatticeKLDiv_ne_top`,
    `exists_sublattice_sigmaFinite_distribLatticeKLDiv_eq`.
  - Corollary 11 (, lines 488–505): `measureLatticeKLDiv`,
    `exists_sigmaFinite_decomposition_of_measureLatticeKLDiv_ne_top`,
    `sFinite_iff_of_measureLatticeKLDiv_ne_top`.
-/

public section

open MeasureTheory InformationTheory Real Filter Set Function
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2601_09308

section GeneralDistribLatticeAndSFinite

/-- **Information divergence on a general distributive lattice** (`RadonArXiv.tex` lines 450–457):
$D(\mu \Vert \nu) = \sup_{\mathcal{K}} D(\mu|_{\mathcal{K}} \Vert \nu|_{\mathcal{K}})$ over all
finite sublattices $\mathcal{K} \subseteq L$ containing $\bot$. -/
@[expose] noncomputable def distribLatticeKLDiv {L : Type*} [DistribLattice L] [OrderBot L]
    (μ ν : L → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (K : Sublattice L) (_ : Finite K) (_ : ⊥ ∈ K),
    let _ : OrderBot K := { bot := ⟨⊥, ‹⊥ ∈ K›⟩, bot_le := fun x ↦ bot_le (a := x.1) }
    finDistribLatticeKLDiv (fun x : K ↦ μ x.1) (fun x : K ↦ ν x.1)

/-- Definitional unfolding of `distribLatticeKLDiv`. -/
theorem distribLatticeKLDiv_def {L : Type*} [DistribLattice L] [OrderBot L]
    (μ ν : L → ℝ≥0∞) :
    distribLatticeKLDiv μ ν =
      ⨆ (K : Sublattice L) (_ : Finite K) (_ : ⊥ ∈ K),
        let _ : OrderBot K := { bot := ⟨⊥, ‹⊥ ∈ K›⟩, bot_le := fun x ↦ bot_le (a := x.1) }
        finDistribLatticeKLDiv (fun x : K ↦ μ x.1) (fun x : K ↦ ν x.1) :=
  rfl

/-- **Homogeneity of lattice information divergence** (`RadonArXiv.tex` lines 459–460):
for any $t \ge 0$, $D(t \cdot \mu \Vert t \cdot \nu) = t \cdot D(\mu \Vert \nu)$. -/
theorem distribLatticeKLDiv_smul {L : Type*} [DistribLattice L] [OrderBot L]
    (t : ℝ≥0) (μ ν : L → ℝ≥0∞) :
    distribLatticeKLDiv (fun x ↦ (t : ℝ≥0∞) * μ x) (fun x ↦ (t : ℝ≥0∞) * ν x) =
      (t : ℝ≥0∞) * distribLatticeKLDiv μ ν := by
  by_cases ht : t = 0
  · subst ht; simp only [ENNReal.coe_zero, zero_mul]; rw [distribLatticeKLDiv_def]
    refine le_antisymm (iSup₂_le fun K _ ↦ iSup_le fun hbot ↦ ?_) bot_le
    let _ : OrderBot K := { bot := ⟨⊥, hbot⟩, bot_le := fun x ↦ bot_le (a := x.1) }
    exact (finDistribLatticeKLDiv_self (fun _ : K ↦ (0 : ℝ≥0∞))).le
  · rw [distribLatticeKLDiv_def, distribLatticeKLDiv_def, ENNReal.mul_iSup]
    refine iSup_congr fun K ↦ ?_; rw [ENNReal.mul_iSup]
    refine iSup_congr fun _ ↦ ?_; rw [ENNReal.mul_iSup]
    refine iSup_congr fun hbot ↦ ?_
    let _ : OrderBot K := { bot := ⟨⊥, hbot⟩, bot_le := fun x ↦ bot_le (a := x.1) }
    exact finDistribLatticeKLDiv_smul t (fun x : K ↦ μ x.1) (fun x : K ↦ ν x.1)

/-- **$\sigma$-finite valuation on a distributive lattice** (`RadonArXiv.tex` lines 464–468):
an extended valuation $\mu$ on $L$ admitting a sequence $A_n \in L$ with $\mu(A_n) < \infty$
such that $\mu(A_n \wedge B) \to \mu(B)$ for every $B \in L$. -/
@[expose] def IsSigmaFiniteValuation {L : Type*} [DistribLattice L] [OrderBot L]
    (μ : L → ℝ≥0∞) : Prop :=
  IsExtendedValuation μ ∧
    ∃ A : ℕ → L, (∀ n, μ (A n) ≠ ⊤) ∧
      ∀ B : L, Tendsto (fun n ↦ μ (A n ⊓ B)) atTop (𝓝 (μ B))

/-- Definitional unfolding of `IsSigmaFiniteValuation`. -/
theorem isSigmaFiniteValuation_def {L : Type*} [DistribLattice L] [OrderBot L]
    (μ : L → ℝ≥0∞) :
    IsSigmaFiniteValuation μ ↔
      IsExtendedValuation μ ∧
        ∃ A : ℕ → L, (∀ n, μ (A n) ≠ ⊤) ∧
          ∀ B : L, Tendsto (fun n ↦ μ (A n ⊓ B)) atTop (𝓝 (μ B)) :=
  Iff.rfl

/-- The two-element sublattice `{⊥, e}` generated by `⊥` and `e` in a distributive lattice with
bottom. -/
@[expose] def twoElemSublattice {L : Type*} [DistribLattice L] [OrderBot L] (e : L) :
    Sublattice L where
  carrier := {⊥, e}
  supClosed' := by rintro x (rfl | rfl) y (rfl | rfl) <;> simp
  infClosed' := by rintro x (rfl | rfl) y (rfl | rfl) <;> simp

lemma finite_twoElemSublattice {L : Type*} [DistribLattice L] [OrderBot L] (e : L) :
    Finite (twoElemSublattice e) :=
  ((Set.finite_singleton e).insert ⊥).to_subtype

theorem finDistribLatticeKLDiv_twoElem {L : Type*} [DistribLattice L] [OrderBot L]
    {μ ν : L → ℝ≥0∞} (hμ0 : μ ⊥ = 0) (hν0 : ν ⊥ = 0) (e : L) :
    let K := twoElemSublattice e
    let _ : Finite K := finite_twoElemSublattice e
    let _ : OrderBot K := { bot := ⟨⊥, Or.inl rfl⟩, bot_le := fun x ↦ bot_le (a := x.1) }
    finDistribLatticeKLDiv (fun x : K ↦ μ x.1) (fun x : K ↦ ν x.1) =
      ennrealScalarKLDiv (μ e) (ν e) := by
  classical
  let K := twoElemSublattice e
  let _ : Finite K := finite_twoElemSublattice e
  let _ : Fintype K := Fintype.ofFinite K
  let instBot : OrderBot K := { bot := ⟨⊥, Or.inl rfl⟩, bot_le := fun x ↦ bot_le (a := x.1) }
  by_cases he : e = ⊥
  · subst he
    have hemp : IsEmpty {x : K // SupIrred x} := ⟨by
      rintro ⟨⟨x, rfl | rfl⟩, hs⟩ <;> exact hs.1 isMin_bot⟩
    simp [finDistribLatticeKLDiv_def, hμ0, hν0]
  · let je : {x : K // SupIrred x} := ⟨⟨e, Or.inr rfl⟩,
      ⟨fun hmin ↦ he (congrArg Subtype.val (le_antisymm (hmin bot_le) bot_le)), by
        rintro ⟨a, rfl | rfl⟩ ⟨b, rfl | rfl⟩ hab
        · exact absurd ((congrArg Subtype.val hab).symm.trans (bot_sup_eq _)) he
        · exact Or.inr rfl
        · exact Or.inl rfl
        · exact Or.inl rfl⟩⟩
    have huniq : ∀ s : {x : K // SupIrred x}, s = je := by
      rintro ⟨⟨x, rfl | rfl⟩, hs⟩
      · exact absurd isMin_bot hs.1
      · rfl
    have hcov : irredLowerCover je.1 = (⊥ : K) := by
      refine (eq_irredLowerCover_of_covBy je.2
        ⟨lt_of_le_of_ne bot_le (fun h ↦ he (congrArg Subtype.val h.symm)), ?_⟩).symm
      rintro ⟨z, rfl | rfl⟩ h1 h2
      · exact h1.ne rfl
      · exact h2.ne rfl
    dsimp only
    rw [finDistribLatticeKLDiv_def,
      Fintype.sum_eq_single je (fun s hs ↦ absurd (huniq s) hs)]
    simp only [irredIncrement_def, hcov]
    change ennrealScalarKLDiv (μ e - μ ⊥) (ν e - ν ⊥) = _
    simp [hμ0, hν0]

/-- **Gibbs' inequality on a distributive lattice** (`RadonArXiv.tex` lines 461–462):
$D(\mu \Vert \nu) \ge 0$, and $D(\mu \Vert \nu) = 0$ if and only if $\mu = \nu$. -/
theorem distribLatticeKLDiv_eq_zero_iff {L : Type*} [DistribLattice L] [OrderBot L]
    {μ ν : L → ℝ≥0∞} (hμ : IsExtendedValuation μ) (hν : IsExtendedValuation ν) :
    distribLatticeKLDiv μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h0 ↦ funext fun B ↦ ?_, ?_⟩
  · let K := twoElemSublattice B
    have hK_fin : Finite K := finite_twoElemSublattice B
    have hbot : ⊥ ∈ K := Or.inl rfl
    have hle : ennrealScalarKLDiv (μ B) (ν B) ≤ distribLatticeKLDiv μ ν := by
      have h2 := @finDistribLatticeKLDiv_twoElem L _ _ μ ν hμ.1 hν.1 B
      dsimp only at h2; rw [← h2, distribLatticeKLDiv_def]
      exact le_iSup_of_le K (le_iSup_of_le hK_fin (le_iSup_of_le hbot le_rfl))
    rw [h0, nonpos_iff_eq_zero] at hle
    exact ennrealScalarKLDiv_eq_zero_iff.mp hle
  · rintro rfl; rw [distribLatticeKLDiv_def]
    refine le_antisymm (iSup₂_le fun K _ ↦ iSup_le fun hbot ↦ ?_) bot_le
    let _ : OrderBot K := { bot := ⟨⊥, hbot⟩, bot_le := fun x ↦ bot_le (a := x.1) }
    exact (finDistribLatticeKLDiv_self (fun x : K ↦ μ x.1)).le

private lemma finDistribLatticeKLDiv_congr_orderIso {L₁ L₂ : Type*}
    [DistribLattice L₁] [OrderBot L₁] [Finite L₁]
    [DistribLattice L₂] [OrderBot L₂] [Finite L₂]
    (e : L₁ ≃o L₂) (μ ν : L₂ → ℝ≥0∞) :
    finDistribLatticeKLDiv (fun x ↦ μ (e x)) (fun x ↦ ν (e x)) = finDistribLatticeKLDiv μ ν := by
  classical
  let _ : Fintype L₁ := Fintype.ofFinite L₁
  let _ : Fintype L₂ := Fintype.ofFinite L₂
  simp only [finDistribLatticeKLDiv_def, irredIncrement_def]
  have hmin_iff : ∀ x : L₁, IsMin (e x) ↔ IsMin x := fun x ↦
    ⟨fun h b hb ↦ e.le_iff_le.mp (h (e.le_iff_le.mpr hb)),
     fun h b hb ↦ by
       have hb' : e.symm b ≤ x := e.symm_apply_le.mpr hb
       exact e.le_symm_apply.mp (by simpa using h hb')⟩
  have hirr_iff : ∀ x : L₁, SupIrred (e x) ↔ SupIrred x := fun x ↦ by
    refine ⟨fun h ↦ ⟨fun hm ↦ h.1 ((hmin_iff x).mpr hm), fun a b hab ↦ ?_⟩,
      fun h ↦ ⟨fun hm ↦ h.1 ((hmin_iff x).mp hm), fun a b hab ↦ ?_⟩⟩
    · have hab' : e a ⊔ e b = e x := by rw [← e.map_sup a b, hab]
      rcases h.2 hab' with h1 | h2
      · exact Or.inl (e.injective h1)
      · exact Or.inr (e.injective h2)
    · have hab' : e.symm a ⊔ e.symm b = x := e.injective (by simp [e.map_sup, hab])
      rcases h.2 hab' with h1 | h2
      · exact Or.inl (e.symm.injective (by simpa using h1))
      · exact Or.inr (e.symm.injective (by simpa using h2))
  let eIrr : {x : L₁ // SupIrred x} ≃ {y : L₂ // SupIrred y} :=
    ⟨fun s ↦ ⟨e s.1, (hirr_iff s.1).mpr s.2⟩,
     fun s ↦ ⟨e.symm s.1, (hirr_iff _).mp (by simpa using s.2)⟩,
     fun s ↦ Subtype.ext (e.symm_apply_apply s.1),
     fun s ↦ Subtype.ext (e.apply_symm_apply s.1)⟩
  refine Fintype.sum_equiv eIrr _ _ fun s ↦ ?_
  have hcov : irredLowerCover (e s.1) = e (irredLowerCover s.1) := by
    refine (eq_irredLowerCover_of_covBy ((hirr_iff s.1).mpr s.2)
      ⟨e.lt_iff_lt.mpr (irredLowerCover_covBy s.2).lt, fun y h1 h2 ↦ ?_⟩).symm
    exact (irredLowerCover_covBy s.2).2 (by simpa using e.symm.lt_iff_lt.mpr h1)
      (by simpa using e.symm.lt_iff_lt.mpr h2)
  simp [eIrr, hcov]

/-- The sublattice of elements of `K` on which `μ` takes finite (non-`⊤`) values, given
monotonicity and binary subadditivity of `μ`. -/
@[expose] def neTopSublattice {L : Type*} [Lattice L]
    (μ : L → ℝ≥0∞) (hμ_mono : Monotone μ) (hμ_subadd : ∀ x y : L, μ (x ⊔ y) ≤ μ x + μ y)
    (K : Sublattice L) : Sublattice L where
  carrier := {x : L | x ∈ K ∧ μ x ≠ ⊤}
  supClosed' := fun _ hx _ hy ↦ ⟨K.supClosed hx.1 hy.1,
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hx.2, hy.2⟩) (hμ_subadd _ _)⟩
  infClosed' := fun _ hx _ hy ↦ ⟨K.infClosed hx.1 hy.1,
    ne_top_of_le_ne_top hx.2 (hμ_mono inf_le_left)⟩

lemma neTopSublattice_finite {L : Type*} [Lattice L]
    (μ : L → ℝ≥0∞) (hμ_mono : Monotone μ) (hμ_subadd : ∀ x y : L, μ (x ⊔ y) ≤ μ x + μ y)
    (K : Sublattice L) [Finite K] :
    Finite (neTopSublattice μ hμ_mono hμ_subadd K) :=
  Finite.of_injective (fun x ↦ (⟨x.1, x.2.1⟩ : K))
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : K → L) h)

theorem finDistribLatticeKLDiv_restrict_ne_top {L : Type*} [DistribLattice L] [OrderBot L]
    {μ ν : L → ℝ≥0∞} (K : Sublattice L) [Finite K] (hbot : ⊥ ∈ K)
    (hμ : IsExtendedValuation μ) (htop : ∀ x ∈ K, μ x = ⊤ ↔ ν x = ⊤) :
    let K_fin := neTopSublattice μ hμ.monotone hμ.subadditive K
    let _ : Finite K_fin := neTopSublattice_finite μ hμ.monotone hμ.subadditive K
    let _ : OrderBot K := { bot := ⟨⊥, hbot⟩, bot_le := fun x ↦ bot_le (a := x.1) }
    let _ : OrderBot K_fin :=
      { bot := ⟨⊥, ⟨hbot, hμ.1 ▸ ENNReal.zero_ne_top⟩⟩,
        bot_le := fun x ↦ bot_le (a := x.1) }
    finDistribLatticeKLDiv (fun x : K_fin ↦ μ x.1) (fun x : K_fin ↦ ν x.1) =
      finDistribLatticeKLDiv (fun x : K ↦ μ x.1) (fun x : K ↦ ν x.1) := by
  classical
  let K_fin := neTopSublattice μ hμ.monotone hμ.subadditive K
  let _ : Finite K_fin := neTopSublattice_finite μ hμ.monotone hμ.subadditive K
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype K_fin := Fintype.ofFinite K_fin
  let instBotK : OrderBot K := { bot := ⟨⊥, hbot⟩, bot_le := fun x ↦ bot_le (a := x.1) }
  let instBotFin : OrderBot K_fin :=
    { bot := ⟨⊥, ⟨hbot, hμ.1 ▸ ENNReal.zero_ne_top⟩⟩,
      bot_le := fun x ↦ bot_le (a := x.1) }
  let ι : K_fin → K := fun x ↦ ⟨x.1, x.2.1⟩
  have hι_inj : Function.Injective ι :=
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : K → L) h)
  have hι_le : ∀ {x y : K_fin}, ι x ≤ ι y ↔ x ≤ y := Iff.rfl
  have hdown : ∀ {y : K} {x : K_fin}, y ≤ ι x → y.1 ∈ K_fin := fun {y x} hyx ↦
    ⟨y.2, ne_top_of_le_ne_top x.2.2 (hμ.monotone hyx)⟩
  have hmin_iff : ∀ x : K_fin, IsMin (ι x) ↔ IsMin x := fun x ↦ by
    refine ⟨fun h y hy ↦ hι_le.mp (h (hι_le.mpr hy)), fun h y hy ↦ ?_⟩
    exact hι_le.mpr (h (show (⟨y.1, hdown hy⟩ : K_fin) ≤ x from hy))
  have hirr_iff : ∀ x : K_fin, SupIrred (ι x) ↔ SupIrred x := fun x ↦ by
    refine ⟨fun ⟨hmin, hsup⟩ ↦ ⟨fun hm ↦ hmin ((hmin_iff x).mpr hm), fun a b hab ↦ ?_⟩,
      fun ⟨hmin, hsup⟩ ↦ ⟨fun hm ↦ hmin ((hmin_iff x).mp hm), fun a b hab ↦ ?_⟩⟩
    · have hab' : ι a ⊔ ι b = ι x := Subtype.ext (congrArg (Subtype.val : K_fin → L) hab)
      rcases hsup hab' with h1 | h2
      · exact Or.inl (hι_inj h1)
      · exact Or.inr (hι_inj h2)
    · have ha_fin : a.1 ∈ K_fin := hdown (hab ▸ le_sup_left)
      have hb_fin : b.1 ∈ K_fin := hdown (hab ▸ le_sup_right)
      have hab' : (⟨a.1, ha_fin⟩ : K_fin) ⊔ ⟨b.1, hb_fin⟩ = x :=
        Subtype.ext (congrArg (Subtype.val : K → L) hab)
      rcases hsup hab' with h1 | h2
      · exact Or.inl (Subtype.ext (congrArg (Subtype.val : K_fin → L) h1))
      · exact Or.inr (Subtype.ext (congrArg (Subtype.val : K_fin → L) h2))
  have hcov_ι : ∀ {a b : K_fin}, a ⋖ b → ι a ⋖ ι b := fun {a b} hab ↦ by
    refine ⟨hab.lt, fun z haz hzb ↦ ?_⟩
    exact hab.2 (show a < (⟨z.1, hdown hzb.le⟩ : K_fin) from haz) hzb
  have hcov_eq : ∀ j : {j : K_fin // SupIrred j},
      ι (@irredLowerCover K_fin _ instBotFin _ j.1) =
        @irredLowerCover K _ instBotK _ (ι j.1) := fun j ↦
    @eq_irredLowerCover_of_covBy K _ instBotK _ (ι j.1)
      (ι (@irredLowerCover K_fin _ instBotFin _ j.1))
      ((hirr_iff j.1).mpr j.2)
      (hcov_ι (@irredLowerCover_covBy K_fin _ instBotFin _ j.1 j.2))
  have hsub_top : ∀ {x : ℝ≥0∞}, x ≠ ⊤ → (⊤ : ℝ≥0∞) - x = ⊤ := fun hx ↦
    by_contra fun hne ↦ ENNReal.add_ne_top.mpr ⟨hx, hne⟩ (add_tsub_cancel_of_le le_top)
  dsimp only
  rw [finDistribLatticeKLDiv_def, finDistribLatticeKLDiv_def]
  dsimp only
  rw [← Finset.sum_subset
    (Finset.filter_subset (fun k : {k : K // SupIrred k} ↦ μ k.1.1 ≠ ⊤) Finset.univ)
    fun k _ hk ↦ by
      have hμk : μ k.1.1 = ⊤ :=
        by_contra fun h ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hνk : ν k.1.1 = ⊤ := (htop k.1.1 k.1.2).mp hμk
      let c : K := @irredLowerCover K _ instBotK _ k.1
      change ennrealScalarKLDiv (μ k.1.1 - μ c.1) (ν k.1.1 - ν c.1) = 0
      by_cases hμc : μ c.1 = ⊤
      · have hνc : ν c.1 = ⊤ := (htop c.1 c.2).mp hμc
        rw [hμk, hνk, hμc, hνc, tsub_self, ennrealScalarKLDiv_self]
      · have hνc : ν c.1 ≠ ⊤ := fun h ↦ hμc ((htop c.1 c.2).mpr h)
        rw [hμk, hνk, hsub_top hμc, hsub_top hνc, ennrealScalarKLDiv_self]]
  refine Finset.sum_bij (fun j _ ↦ ⟨ι j.1, (hirr_iff j.1).mpr j.2⟩)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.1.2.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (hι_inj (congrArg Subtype.val h)))
    (fun k hk ↦ ?_) (fun j _ ↦ ?_)
  · have hk_fin : μ k.1.1 ≠ ⊤ := (Finset.mem_filter.mp hk).2
    let k' : K_fin := ⟨k.1.1, ⟨k.1.2, hk_fin⟩⟩
    exact ⟨⟨k', (hirr_iff k').mp k.2⟩, Finset.mem_univ _, Subtype.ext rfl⟩
  · have hcov_val : (@irredLowerCover K_fin _ instBotFin _ j.1).1 =
        (@irredLowerCover K _ instBotK _ (ι j.1)).1 := congrArg Subtype.val (hcov_eq j)
    change ennrealScalarKLDiv
      (μ j.1.1 - μ (@irredLowerCover K_fin _ instBotFin _ j.1).1)
      (ν j.1.1 - ν (@irredLowerCover K_fin _ instBotFin _ j.1).1) =
      ennrealScalarKLDiv
        (μ (ι j.1).1 - μ (@irredLowerCover K _ instBotK _ (ι j.1)).1)
        (ν (ι j.1).1 - ν (@irredLowerCover K _ instBotK _ (ι j.1)).1)
    rw [hcov_val]

theorem ennrealScalarKLDiv_add_le (a₁ a₂ b₁ b₂ : ℝ≥0∞) :
    ennrealScalarKLDiv (a₁ + a₂) (b₁ + b₂) ≤
      ennrealScalarKLDiv a₁ b₁ + ennrealScalarKLDiv a₂ b₂ := by
  by_cases heq : a₁ + a₂ = b₁ + b₂
  · rw [heq, ennrealScalarKLDiv_self]; exact bot_le
  by_cases h1_top : ennrealScalarKLDiv a₁ b₁ = ⊤
  · rw [h1_top, top_add]; exact le_top
  by_cases h2_top : ennrealScalarKLDiv a₂ b₂ = ⊤
  · rw [h2_top, add_top]; exact le_top
  have h1 := ennrealScalarKLDiv_ne_top_iff.mp h1_top
  have h2 := ennrealScalarKLDiv_ne_top_iff.mp h2_top
  have ha₁_top : a₁ ≠ ⊤ := fun h ↦ by
    rcases h1 with hab | ⟨ha, _⟩
    · exact heq (by rw [← hab, h, top_add, top_add])
    · exact ha h
  have hb₁_top : b₁ ≠ ⊤ := fun h ↦ by
    rcases h1 with hab | ⟨_, hb, _⟩
    · exact heq (by rw [hab, h, top_add, top_add])
    · exact hb h
  have ha₂_top : a₂ ≠ ⊤ := fun h ↦ by
    rcases h2 with hab | ⟨ha, _⟩
    · exact heq (by rw [← hab, h, add_top, add_top])
    · exact ha h
  have hb₂_top : b₂ ≠ ⊤ := fun h ↦ by
    rcases h2 with hab | ⟨_, hb, _⟩
    · exact heq (by rw [hab, h, add_top, add_top])
    · exact hb h
  by_cases hb₁0 : b₁ = 0
  · have ha₁0 : a₁ = 0 := by
      rcases h1 with hab | ⟨_, _, hb⟩
      · exact hab.trans hb₁0
      · exact absurd hb₁0 hb
    rw [ha₁0, hb₁0, zero_add, zero_add, ennrealScalarKLDiv_self, zero_add]
  by_cases hb₂0 : b₂ = 0
  · have ha₂0 : a₂ = 0 := by
      rcases h2 with hab | ⟨_, _, hb⟩
      · exact hab.trans hb₂0
      · exact absurd hb₂0 hb
    rw [ha₂0, hb₂0, add_zero, add_zero, ennrealScalarKLDiv_self, add_zero]
  have ha_top : a₁ + a₂ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ha₁_top, ha₂_top⟩
  have hb_top : b₁ + b₂ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hb₁_top, hb₂_top⟩
  have hb_ne0 : b₁ + b₂ ≠ 0 := fun h ↦ hb₁0 (add_eq_zero.mp h).1
  rw [ennrealScalarKLDiv_of_ne_top ha_top hb_top hb_ne0,
    ennrealScalarKLDiv_of_ne_top ha₁_top hb₁_top hb₁0,
    ennrealScalarKLDiv_of_ne_top ha₂_top hb₂_top hb₂0,
    ENNReal.toReal_add ha₁_top ha₂_top, ENNReal.toReal_add hb₁_top hb₂_top]
  have hx₁ : (0 : ℝ) ≤ a₁.toReal := ENNReal.toReal_nonneg
  have hx₂ : (0 : ℝ) ≤ a₂.toReal := ENNReal.toReal_nonneg
  have hy₁ : (0 : ℝ) < b₁.toReal := ENNReal.toReal_pos hb₁0 hb₁_top
  have hy₂ : (0 : ℝ) < b₂.toReal := ENNReal.toReal_pos hb₂0 hb₂_top
  have hy : 0 < b₁.toReal + b₂.toReal := add_pos hy₁ hy₂
  have hcomb : (a₁.toReal + a₂.toReal) / (b₁.toReal + b₂.toReal) =
      b₁.toReal / (b₁.toReal + b₂.toReal) * (a₁.toReal / b₁.toReal) +
        b₂.toReal / (b₁.toReal + b₂.toReal) * (a₂.toReal / b₂.toReal) := by
    have := hy.ne'; have := hy₁.ne'; have := hy₂.ne'; field_simp
  have hcvx := convexOn_klFun.2 (div_nonneg hx₁ hy₁.le) (div_nonneg hx₂ hy₂.le)
    (div_nonneg hy₁.le hy.le) (div_nonneg hy₂.le hy.le) (by rw [← add_div, div_self hy.ne'])
  simp only [smul_eq_mul, ← hcomb] at hcvx
  have hreal : (b₁.toReal + b₂.toReal) * klFun ((a₁.toReal + a₂.toReal) / (b₁.toReal + b₂.toReal)) ≤
      b₁.toReal * klFun (a₁.toReal / b₁.toReal) + b₂.toReal * klFun (a₂.toReal / b₂.toReal) := by
    calc (b₁.toReal + b₂.toReal) * klFun ((a₁.toReal + a₂.toReal) / (b₁.toReal + b₂.toReal))
        ≤ (b₁.toReal + b₂.toReal) * (b₁.toReal / (b₁.toReal + b₂.toReal) *
            klFun (a₁.toReal / b₁.toReal) + b₂.toReal / (b₁.toReal + b₂.toReal) *
            klFun (a₂.toReal / b₂.toReal)) := mul_le_mul_of_nonneg_left hcvx hy.le
      _ = b₁.toReal * klFun (a₁.toReal / b₁.toReal) +
            b₂.toReal * klFun (a₂.toReal / b₂.toReal) := by
          rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hy.ne',
            ← mul_assoc, mul_div_cancel₀ _ hy.ne']
  rw [← ENNReal.ofReal_add (mul_nonneg hy₁.le (klFun_nonneg (div_nonneg hx₁ hy₁.le)))
    (mul_nonneg hy₂.le (klFun_nonneg (div_nonneg hx₂ hy₂.le)))]
  exact ENNReal.ofReal_le_ofReal hreal

theorem ennrealScalarKLDiv_fin_sum_le :
    ∀ (t : ℕ) (a b : Fin t → ℝ≥0∞),
      ennrealScalarKLDiv (∑ i : Fin t, a i) (∑ i : Fin t, b i) ≤
        ∑ i : Fin t, ennrealScalarKLDiv (a i) (b i)
  | 0, _, _ => by simp
  | t + 1, a, b => by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    exact (ennrealScalarKLDiv_add_le _ _ _ _).trans
      (add_le_add (ennrealScalarKLDiv_fin_sum_le t _ _) le_rfl)

theorem exists_maximal_chain_Icc {α : Type*} [PartialOrder α] [Finite α]
    {a b : α} (hab : a ≤ b) :
    ∃ (r : ℕ) (c : Fin (r + 1) → α),
      c 0 = a ∧ c (Fin.last r) = b ∧ ∀ i : Fin r, c i.castSucc ⋖ c i.succ := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hwf : WellFounded (fun u v : α ↦ v < u) := Finite.wellFounded_of_trans_of_irrefl _
  induction a using hwf.induction generalizing b with
  | h a ih =>
    by_cases heq : a = b
    · exact ⟨0, fun _ ↦ a, rfl, heq, fun i ↦ Fin.elim0 i⟩
    · have hlt : a < b := lt_of_le_of_ne hab heq
      let S := Finset.univ.filter fun z : α ↦ a < z ∧ z ≤ b
      have hbS : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hlt, le_rfl⟩
      obtain ⟨z, hzS, hmin⟩ := S.exists_minimal ⟨b, hbS⟩
      obtain ⟨haz, hzb⟩ := (Finset.mem_filter.mp hzS).2
      have hcov_az : a ⋖ z := ⟨haz, fun w haw hwz ↦
        not_lt_of_ge (hmin (Finset.mem_filter.mpr ⟨Finset.mem_univ w, haw, hwz.le.trans hzb⟩)
          hwz.le) hwz⟩
      obtain ⟨r, c, hc0, hcr, hcov⟩ := ih z haz hzb
      refine ⟨r + 1, Fin.cons a c, rfl, by simpa using hcr, fun i ↦ ?_⟩
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simpa [hc0] using hcov_az
      · simpa using hcov j

theorem monotone_of_covBy_succ {L : Type*} [PartialOrder L] {r : ℕ} {m : Fin (r + 1) → L}
    (hcov : ∀ i : Fin r, m i.castSucc ⋖ m i.succ) : Monotone m := by
  intro i j hij
  rcases i with ⟨a, ha⟩
  rcases j with ⟨b, hb⟩
  simp only [Fin.mk_le_mk] at hij
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => simp
  | succ d ih =>
    have hbd : a + d < r := Nat.lt_of_succ_lt_succ hb
    let k : Fin r := ⟨a + d, hbd⟩
    exact (ih (Nat.lt_succ_of_lt hbd) (Nat.le_add_right a d)).trans (hcov k).le

private lemma ennreal_tsub_telescope (f : ℕ → ℝ≥0∞) (hf_mono : ∀ i j, i ≤ j → f i ≤ f j) :
    ∀ t : ℕ, f t ≠ ⊤ → ∑ i : Fin t, (f ((i : ℕ) + 1) - f (i : ℕ)) = f t - f 0 := by
  intro t
  induction t with
  | zero => intro _; simp only [Fin.sum_univ_zero, tsub_self]
  | succ t ih =>
    intro htop
    have ht_top : f t ≠ ⊤ := ne_top_of_le_ne_top htop (hf_mono t (t + 1) (Nat.le_succ t))
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih ht_top]
    have h0t : f 0 ≤ f t := hf_mono 0 t (Nat.zero_le t)
    have htt1 : f t ≤ f (t + 1) := hf_mono t (t + 1) (Nat.le_succ t)
    have h0_top : f 0 ≠ ⊤ := ne_top_of_le_ne_top ht_top h0t
    have hsum : f 0 + ((f t - f 0) + (f (t + 1) - f t)) = f 0 + (f (t + 1) - f 0) := calc
      f 0 + ((f t - f 0) + (f (t + 1) - f t)) = (f 0 + (f t - f 0)) + (f (t + 1) - f t) :=
        (add_assoc _ _ _).symm
      _ = f t + (f (t + 1) - f t) := by rw [add_tsub_cancel_of_le h0t]
      _ = f (t + 1) := add_tsub_cancel_of_le htt1
      _ = f 0 + (f (t + 1) - f 0) := (add_tsub_cancel_of_le (h0t.trans htt1)).symm
    exact (ENNReal.add_right_inj h0_top).mp hsum

private lemma chain_tsub_sum {L : Type*} [PartialOrder L] {v : L → ℝ≥0∞} (hv_mono : Monotone v)
    {t : ℕ} (p : Fin (t + 1) → L) (hp_mono : Monotone p) (htop : v (p (Fin.last t)) ≠ ⊤) :
    ∑ i : Fin t, (v (p i.succ) - v (p i.castSucc)) = v (p (Fin.last t)) - v (p 0) := by
  let f : ℕ → ℝ≥0∞ := fun k ↦
    if hk : k ≤ t then v (p ⟨k, Nat.lt_succ_of_le hk⟩) else v (p (Fin.last t))
  have hf_mono : ∀ i j, i ≤ j → f i ≤ f j := fun i j hij ↦ by
    dsimp [f]
    split_ifs with hi hj₁ hj₂
    · exact hv_mono (hp_mono (Fin.mk_le_mk.mpr hij))
    · exact hv_mono (hp_mono (Fin.le_last ⟨i, Nat.lt_succ_of_le hi⟩))
    · omega
    · exact le_rfl
  have hterm : ∀ i : Fin t, v (p i.succ) - v (p i.castSucc) = f ((i : ℕ) + 1) - f (i : ℕ) :=
    fun i ↦ by
      dsimp [f]
      rw [dite_eq_left (Nat.succ_le_of_lt i.isLt), dite_eq_left (Nat.le_of_lt i.isLt)]
      rfl
  simp_rw [hterm]
  have hf0 : f 0 = v (p 0) := dite_eq_left (Nat.zero_le t)
  have hft : f t = v (p (Fin.last t)) := dite_eq_left le_rfl
  rw [← hf0, ← hft]
  exact ennreal_tsub_telescope f hf_mono t (hft.symm ▸ htop)

private def chainAppend {L : Type*} {r₁ r₂ : ℕ}
    (c₁ : Fin (r₁ + 1) → L) (c₂ : Fin (r₂ + 1) → L) : Fin (r₁ + r₂ + 1) → L :=
  fun i ↦
    if h : (i : ℕ) ≤ r₁ then c₁ ⟨i, Nat.lt_succ_of_le h⟩
    else c₂ ⟨(i : ℕ) - r₁, by omega⟩

private lemma chainAppend_zero {L : Type*} {r₁ r₂ : ℕ}
    (c₁ : Fin (r₁ + 1) → L) (c₂ : Fin (r₂ + 1) → L) :
    chainAppend c₁ c₂ 0 = c₁ 0 :=
  dite_eq_left (Nat.zero_le r₁)

private lemma chainAppend_last {L : Type*} {r₁ r₂ : ℕ}
    (c₁ : Fin (r₁ + 1) → L) (c₂ : Fin (r₂ + 1) → L) (heq : c₁ (Fin.last r₁) = c₂ 0) :
    chainAppend c₁ c₂ (Fin.last (r₁ + r₂)) = c₂ (Fin.last r₂) := by
  dsimp [chainAppend]
  split_ifs with h
  · have hr₂ : r₂ = 0 := by omega
    subst hr₂
    exact heq
  · congr 1
    ext
    dsimp
    omega

private lemma chainAppend_covBy {L : Type*} [PartialOrder L] {r₁ r₂ : ℕ}
    {c₁ : Fin (r₁ + 1) → L} {c₂ : Fin (r₂ + 1) → L} (heq : c₁ (Fin.last r₁) = c₂ 0)
    (h₁ : ∀ i : Fin r₁, c₁ i.castSucc ⋖ c₁ i.succ)
    (h₂ : ∀ i : Fin r₂, c₂ i.castSucc ⋖ c₂ i.succ) :
    ∀ i : Fin (r₁ + r₂), chainAppend c₁ c₂ i.castSucc ⋖ chainAppend c₁ c₂ i.succ := by
  intro i
  dsimp [chainAppend]
  by_cases hlt : (i : ℕ) < r₁
  · have hle1 : (i : ℕ) ≤ r₁ := Nat.le_of_lt hlt
    have hle2 : (i : ℕ) + 1 ≤ r₁ := hlt
    rw [dite_eq_left hle1, dite_eq_left hle2]
    exact h₁ ⟨i, hlt⟩
  · by_cases heq_idx : (i : ℕ) = r₁
    · have hle1 : (i : ℕ) ≤ r₁ := Nat.le_of_eq heq_idx
      have hnle2 : ¬ ((i : ℕ) + 1 ≤ r₁) := by omega
      rw [dite_eq_left hle1, dite_eq_right hnle2]
      have hleft : (⟨(i : ℕ), Nat.lt_succ_of_le hle1⟩ : Fin (r₁ + 1)) = Fin.last r₁ :=
        Fin.ext heq_idx
      have hr₂_pos : 0 < r₂ := by omega
      have hright : (⟨(i : ℕ) + 1 - r₁, by omega⟩ : Fin (r₂ + 1)) =
          (⟨0, hr₂_pos⟩ : Fin r₂).succ := by
        ext; dsimp; omega
      rw [hleft, heq, hright]
      exact h₂ ⟨0, hr₂_pos⟩
    · have hnle1 : ¬ ((i : ℕ) ≤ r₁) := by omega
      have hnle2 : ¬ ((i : ℕ) + 1 ≤ r₁) := by omega
      rw [dite_eq_right hnle1, dite_eq_right hnle2]
      let k : Fin r₂ := ⟨(i : ℕ) - r₁, by omega⟩
      have hleft : (⟨(i : ℕ) - r₁, by omega⟩ : Fin (r₂ + 1)) = k.castSucc := rfl
      have hright : (⟨(i : ℕ) + 1 - r₁, by omega⟩ : Fin (r₂ + 1)) = k.succ := by
        ext; dsimp [k]; omega
      rw [hleft, hright]
      exact h₂ k

private lemma chainKLDiv_chainAppend {L : Type*} (μ ν : L → ℝ≥0∞) {r₁ r₂ : ℕ}
    (c₁ : Fin (r₁ + 1) → L) (c₂ : Fin (r₂ + 1) → L) (heq : c₁ (Fin.last r₁) = c₂ 0) :
    chainKLDiv μ ν (chainAppend c₁ c₂) = chainKLDiv μ ν c₁ + chainKLDiv μ ν c₂ := by
  rw [chainKLDiv_def, chainKLDiv_def, chainKLDiv_def, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [chainAppend, Fin.castAdd]
    rw [dite_eq_left (Nat.le_of_lt i.2), dite_eq_left (Nat.succ_le_of_lt i.2)]
    rfl
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk0 : (k : ℕ) = 0
    · dsimp [chainAppend]
      have hle1 : r₁ + (k : ℕ) ≤ r₁ := by omega
      have hnle2 : ¬ (r₁ + (k : ℕ) + 1 ≤ r₁) := by omega
      rw [dite_eq_left hle1, dite_eq_right hnle2]
      have h1 : (⟨r₁ + (k : ℕ), Nat.lt_succ_of_le hle1⟩ : Fin (r₁ + 1)) = Fin.last r₁ := by
        ext; dsimp; omega
      have h2 : (⟨r₁ + (k : ℕ) + 1 - r₁, by omega⟩ : Fin (r₂ + 1)) = k.succ := by
        ext; dsimp; omega
      have hk_cast : k.castSucc = 0 := Fin.ext hk0
      rw [h1, heq, ← hk_cast, h2]
    · dsimp [chainAppend]
      have hnle1 : ¬ (r₁ + (k : ℕ) ≤ r₁) := by omega
      have hnle2 : ¬ (r₁ + (k : ℕ) + 1 ≤ r₁) := by omega
      rw [dite_eq_right hnle1, dite_eq_right hnle2]
      have h1 : (⟨r₁ + (k : ℕ) - r₁, by omega⟩ : Fin (r₂ + 1)) = k.castSucc := by
        ext; dsimp; omega
      have h2 : (⟨r₁ + (k : ℕ) + 1 - r₁, by omega⟩ : Fin (r₂ + 1)) = k.succ := by
        ext; dsimp; omega
      rw [h1, h2]

theorem chainKLDiv_le_finDistribLatticeKLDiv_of_monotone {L : Type*} [DistribLattice L]
    [BoundedOrder L] [Finite L] {μ ν : L → ℝ≥0∞} (hμ : IsExtendedValuation μ)
    (hν : IsExtendedValuation ν) (hμ_top : μ ⊤ ≠ ⊤) (hν_top : ν ⊤ ≠ ⊤) :
    ∀ (r : ℕ) (d : Fin (r + 1) → L), Monotone d → d 0 = ⊥ →
      chainKLDiv μ ν d ≤ finDistribLatticeKLDiv μ ν := by
  have hprefix : ∀ (r : ℕ) (d : Fin (r + 1) → L), Monotone d → d 0 = ⊥ →
      ∃ (s : ℕ) (m : Fin (s + 1) → L),
        m 0 = ⊥ ∧ m (Fin.last s) = d (Fin.last r) ∧
        (∀ i : Fin s, m i.castSucc ⋖ m i.succ) ∧ chainKLDiv μ ν d ≤ chainKLDiv μ ν m := by
    intro r
    induction r with
    | zero =>
      intro d _ hd0
      exact ⟨0, fun _ ↦ ⊥, rfl, hd0.symm, fun i ↦ Fin.elim0 i, by simp [chainKLDiv_def]⟩
    | succ r ih =>
      intro d hd_mono hd0
      let d' : Fin (r + 1) → L := fun i ↦ d i.castSucc
      have hd'_mono : Monotone d' := fun _ _ h ↦ hd_mono (show _ ≤ _ from h)
      obtain ⟨s, m, hm0, hms, hcovm, hle⟩ := ih d' hd'_mono hd0
      obtain ⟨t, p, hp0, hpt, hcovp⟩ :=
        exists_maximal_chain_Icc (hd_mono (show (Fin.last r).castSucc ≤ (Fin.last r).succ from
          Nat.le_succ r))
      have hp_mono : Monotone p := monotone_of_covBy_succ hcovp
      have hsum_μ :
          ∑ j : Fin t, (μ (p j.succ) - μ (p j.castSucc)) =
            μ (d (Fin.last r).succ) - μ (d (Fin.last r).castSucc) := by
        rw [chain_tsub_sum hμ.monotone p hp_mono
          (ne_top_of_le_ne_top hμ_top (hμ.monotone le_top)), hp0, hpt]
      have hsum_ν :
          ∑ j : Fin t, (ν (p j.succ) - ν (p j.castSucc)) =
            ν (d (Fin.last r).succ) - ν (d (Fin.last r).castSucc) := by
        rw [chain_tsub_sum hν.monotone p hp_mono
          (ne_top_of_le_ne_top hν_top (hν.monotone le_top)), hp0, hpt]
      have hstep_le :
          ennrealScalarKLDiv (μ (d (Fin.last r).succ) - μ (d (Fin.last r).castSucc))
            (ν (d (Fin.last r).succ) - ν (d (Fin.last r).castSucc)) ≤ chainKLDiv μ ν p := by
        rw [← hsum_μ, ← hsum_ν, chainKLDiv_def]
        exact ennrealScalarKLDiv_fin_sum_le t _ _
      have heq_join : m (Fin.last s) = p 0 := hms.trans hp0.symm
      have hlast_eq : (Fin.last r).succ = Fin.last (r + 1) := Fin.ext rfl
      refine ⟨s + t, chainAppend m p, (chainAppend_zero m p).trans hm0,
        (chainAppend_last m p heq_join).trans (hlast_eq ▸ hpt),
        chainAppend_covBy heq_join hcovm hcovp, ?_⟩
      rw [chainKLDiv_chainAppend μ ν m p heq_join, chainKLDiv_def, Fin.sum_univ_castSucc]
      exact add_le_add hle hstep_le
  intro r d hd_mono hd0
  obtain ⟨s, m, hm0, hms, hcovm, hle⟩ := hprefix r d hd_mono hd0
  obtain ⟨t, w, hw0, hwt, hcovw⟩ := exists_maximal_chain_Icc (le_top : d (Fin.last r) ≤ ⊤)
  have heq_w : m (Fin.last s) = w 0 := hms.trans hw0.symm
  calc chainKLDiv μ ν d
      ≤ chainKLDiv μ ν m := hle
    _ ≤ chainKLDiv μ ν m + chainKLDiv μ ν w := le_self_add
    _ = chainKLDiv μ ν (chainAppend m w) := (chainKLDiv_chainAppend μ ν m w heq_w).symm
    _ = finDistribLatticeKLDiv μ ν :=
        (finDistribLatticeKLDiv_eq_chain hμ hν hμ_top hν_top (chainAppend m w)
          ((chainAppend_zero m w).trans hm0) ((chainAppend_last m w heq_w).trans hwt)
          (chainAppend_covBy heq_w hcovm hcovw)).symm

theorem finDistribLatticeKLDiv_mono {L : Type*} [DistribLattice L] [OrderBot L]
    {μ ν : L → ℝ≥0∞} (hμ : IsExtendedValuation μ) (hν : IsExtendedValuation ν)
    {K₁ K₂ : Sublattice L} [Finite K₁] [Finite K₂] (hK₁₂ : K₁ ≤ K₂) (hbot₁ : ⊥ ∈ K₁)
    (hμ₂ : ∀ x ∈ K₂, μ x ≠ ⊤) (hν₂ : ∀ x ∈ K₂, ν x ≠ ⊤) :
    let hbot₂ : ⊥ ∈ K₂ := hK₁₂ hbot₁
    let _ : OrderBot K₁ := { bot := ⟨⊥, hbot₁⟩, bot_le := fun x ↦ bot_le (a := x.1) }
    let _ : OrderBot K₂ := { bot := ⟨⊥, hbot₂⟩, bot_le := fun x ↦ bot_le (a := x.1) }
    finDistribLatticeKLDiv (fun x : K₁ ↦ μ x.1) (fun x : K₁ ↦ ν x.1) ≤
      finDistribLatticeKLDiv (fun x : K₂ ↦ μ x.1) (fun x : K₂ ↦ ν x.1) := by
  classical
  let _ : Fintype K₁ := Fintype.ofFinite K₁
  let _ : Fintype K₂ := Fintype.ofFinite K₂
  let hbot₂ : ⊥ ∈ K₂ := hK₁₂ hbot₁
  let instBot₁ : OrderBot K₁ := { bot := ⟨⊥, hbot₁⟩, bot_le := fun x ↦ bot_le (a := x.1) }
  let instBot₂ : OrderBot K₂ := { bot := ⟨⊥, hbot₂⟩, bot_le := fun x ↦ bot_le (a := x.1) }
  let top₁ : K₁ := Finset.univ.sup id
  let top₂ : K₂ := Finset.univ.sup id
  let instBdd₁ : BoundedOrder K₁ :=
    { toOrderBot := instBot₁, top := top₁,
      le_top := fun x ↦ Finset.le_sup (f := id) (Finset.mem_univ x) }
  let instBdd₂ : BoundedOrder K₂ :=
    { toOrderBot := instBot₂, top := top₂,
      le_top := fun x ↦ Finset.le_sup (f := id) (Finset.mem_univ x) }
  have hμ₁_val : @IsExtendedValuation K₁ _ instBot₁ (fun x : K₁ ↦ μ x.1) :=
    ⟨hμ.1, fun _ _ h ↦ hμ.monotone h, fun x y ↦ hμ.modular x.1 y.1⟩
  have hν₁_val : @IsExtendedValuation K₁ _ instBot₁ (fun x : K₁ ↦ ν x.1) :=
    ⟨hν.1, fun _ _ h ↦ hν.monotone h, fun x y ↦ hν.modular x.1 y.1⟩
  have hμ₂_val : @IsExtendedValuation K₂ _ instBot₂ (fun x : K₂ ↦ μ x.1) :=
    ⟨hμ.1, fun _ _ h ↦ hμ.monotone h, fun x y ↦ hμ.modular x.1 y.1⟩
  have hν₂_val : @IsExtendedValuation K₂ _ instBot₂ (fun x : K₂ ↦ ν x.1) :=
    ⟨hν.1, fun _ _ h ↦ hν.monotone h, fun x y ↦ hν.modular x.1 y.1⟩
  obtain ⟨r, c, hc0, hcr, hcov⟩ := exists_maximal_chain_Icc (bot_le : (⊥ : K₁) ≤ top₁)
  dsimp only
  rw [@finDistribLatticeKLDiv_eq_chain K₁ _ instBdd₁ _ (fun x : K₁ ↦ μ x.1)
    (fun x : K₁ ↦ ν x.1) hμ₁_val hν₁_val (hμ₂ _ (hK₁₂ top₁.2)) (hν₂ _ (hK₁₂ top₁.2))
    r c hc0 hcr hcov]
  let d : Fin (r + 1) → K₂ := fun i ↦ ⟨(c i).1, hK₁₂ (c i).2⟩
  have hd_mono : Monotone d := fun _ _ hij ↦ monotone_of_covBy_succ hcov hij
  have hd0 : d 0 = (⊥ : K₂) := Subtype.ext (congrArg (Subtype.val : K₁ → L) hc0)
  have hchain_eq :
      chainKLDiv (fun x : K₁ ↦ μ x.1) (fun x : K₁ ↦ ν x.1) c =
        chainKLDiv (fun x : K₂ ↦ μ x.1) (fun x : K₂ ↦ ν x.1) d := rfl
  rw [hchain_eq]
  exact @chainKLDiv_le_finDistribLatticeKLDiv_of_monotone K₂ _ instBdd₂ _
    (fun x : K₂ ↦ μ x.1) (fun x : K₂ ↦ ν x.1) hμ₂_val hν₂_val
    (hμ₂ _ top₂.2) (hν₂ _ top₂.2) r d hd_mono hd0

private noncomputable def finSublatticeJoin {L : Type*} [DistribLattice L] [OrderBot L]
    (K₁ K₂ : Sublattice L) : Sublattice L where
  carrier := {z : L | ∃ (x₁ : K₁) (x₂ : K₂) (S : Finset (K₁ × K₂)),
    z = x₁.1 ⊔ x₂.1 ⊔ S.sup fun p ↦ p.1.1 ⊓ p.2.1}
  supClosed' := by
    classical
    rintro _ ⟨x₁, x₂, S, rfl⟩ _ ⟨y₁, y₂, T, rfl⟩
    refine ⟨x₁ ⊔ y₁, x₂ ⊔ y₂, S ∪ T, ?_⟩
    rw [Sublattice.coe_sup, Sublattice.coe_sup, Finset.sup_union]; ac_rfl
  infClosed' := by
    classical
    rintro _ ⟨x₁, x₂, S, rfl⟩ _ ⟨y₁, y₂, T, rfl⟩
    let S₁ : Finset (K₁ × K₂) := T.image fun q ↦ (x₁ ⊓ q.1, q.2)
    let S₂ : Finset (K₁ × K₂) := T.image fun q ↦ (q.1, x₂ ⊓ q.2)
    let S₃ : Finset (K₁ × K₂) := S.image fun p ↦ (p.1 ⊓ y₁, p.2)
    let S₄ : Finset (K₁ × K₂) := S.image fun p ↦ (p.1, p.2 ⊓ y₂)
    let S₅ : Finset (K₁ × K₂) := (S ×ˢ T).image fun pq ↦ (pq.1.1 ⊓ pq.2.1, pq.1.2 ⊓ pq.2.2)
    refine ⟨x₁ ⊓ y₁, x₂ ⊓ y₂,
      insert (x₁, y₂) (insert (y₁, x₂) (S₁ ∪ S₂ ∪ S₃ ∪ S₄ ∪ S₅)), ?_⟩
    rw [Sublattice.coe_inf, Sublattice.coe_inf,
      Finset.sup_insert, Finset.sup_insert, Finset.sup_union, Finset.sup_union,
      Finset.sup_union, Finset.sup_union]
    simp only [S₁, S₂, S₃, S₄, S₅, Finset.sup_image, Function.comp_def,
      Finset.sup_product_left, Sublattice.coe_inf]
    simp_rw [inf_sup_left, inf_sup_right, Finset.sup_inf_distrib_left,
      Finset.sup_inf_distrib_right]
    have hS1 : (T.sup fun q ↦ x₁.1 ⊓ (q.1.1 ⊓ q.2.1)) =
        T.sup fun q ↦ x₁.1 ⊓ q.1.1 ⊓ q.2.1 :=
      Finset.sup_congr rfl fun q _ ↦ (inf_assoc _ _ _).symm
    have hS2 : (T.sup fun q ↦ x₂.1 ⊓ (q.1.1 ⊓ q.2.1)) =
        T.sup fun q ↦ q.1.1 ⊓ (x₂.1 ⊓ q.2.1) :=
      Finset.sup_congr rfl fun q _ ↦ inf_left_comm _ _ _
    have hS3 : (S.sup fun p ↦ p.1.1 ⊓ p.2.1 ⊓ y₁.1) =
        S.sup fun p ↦ p.1.1 ⊓ y₁.1 ⊓ p.2.1 :=
      Finset.sup_congr rfl fun p _ ↦ inf_right_comm _ _ _
    have hS4 : (S.sup fun p ↦ p.1.1 ⊓ p.2.1 ⊓ y₂.1) =
        S.sup fun p ↦ p.1.1 ⊓ (p.2.1 ⊓ y₂.1) :=
      Finset.sup_congr rfl fun p _ ↦ inf_assoc _ _ _
    have hS5 : (T.sup fun q ↦ S.sup fun p ↦ p.1.1 ⊓ p.2.1 ⊓ (q.1.1 ⊓ q.2.1)) =
        S.sup fun p ↦ T.sup fun q ↦ p.1.1 ⊓ q.1.1 ⊓ (p.2.1 ⊓ q.2.1) := by
      rw [Finset.sup_comm]
      exact Finset.sup_congr rfl fun p _ ↦ Finset.sup_congr rfl fun q _ ↦
        inf_inf_inf_comm _ _ _ _
    rw [hS1, hS2, hS3, hS4, hS5]
    ac_rfl

private lemma finite_finSublatticeJoin {L : Type*} [DistribLattice L] [OrderBot L]
    (K₁ K₂ : Sublattice L) [Finite K₁] [Finite K₂] :
    Finite (finSublatticeJoin K₁ K₂) := by
  let f : K₁ × K₂ × Finset (K₁ × K₂) → L :=
    fun t ↦ t.1.1 ⊔ t.2.1.1 ⊔ t.2.2.sup fun p ↦ p.1.1 ⊓ p.2.1
  exact (Set.finite_range f).subset (by rintro _ ⟨x₁, x₂, S, rfl⟩; exact ⟨⟨x₁, x₂, S⟩, rfl⟩)

private lemma le_finSublatticeJoin_left {L : Type*} [DistribLattice L] [OrderBot L]
    (K₁ K₂ : Sublattice L) (hbot₂ : ⊥ ∈ K₂) :
    K₁ ≤ finSublatticeJoin K₁ K₂ := fun x hx ↦ by
  classical
  exact ⟨⟨x, hx⟩, ⟨⊥, hbot₂⟩, {(⟨x, hx⟩, ⟨⊥, hbot₂⟩)}, by simp [Finset.sup_singleton]⟩

private lemma le_finSublatticeJoin_right {L : Type*} [DistribLattice L] [OrderBot L]
    (K₁ K₂ : Sublattice L) (hbot₁ : ⊥ ∈ K₁) :
    K₂ ≤ finSublatticeJoin K₁ K₂ := fun y hy ↦ by
  classical
  exact ⟨⟨⊥, hbot₁⟩, ⟨y, hy⟩, {(⟨⊥, hbot₁⟩, ⟨y, hy⟩)}, by simp [Finset.sup_singleton]⟩

/-- **Monotone approximating sequence of finite sublattices** (`RadonArXiv.tex` lines 476–486):
if $\mu, \nu$ are extended valuations on a distributive lattice $L$ with
$D(\mu \Vert \nu) < \infty$, there exists a monotone sequence $K_n \subseteq L$ of finite
sublattices containing $\bot$ on which $\mu$ and $\nu$ are finite and
$D(\mu|_{K_n} \Vert \nu|_{K_n}) \to D(\mu \Vert \nu)$. -/
theorem exists_monotone_finSublattice_seq_of_distribLatticeKLDiv_ne_top {L : Type*}
    [DistribLattice L] [OrderBot L] {μ ν : L → ℝ≥0∞} (hμ : IsExtendedValuation μ)
    (hν : IsExtendedValuation ν) (hfin : distribLatticeKLDiv μ ν ≠ ⊤) :
    ∃ (K : ℕ → Sublattice L)
      (hK : ∀ n, Finite (K n) ∧ ⊥ ∈ K n ∧ (∀ x ∈ K n, μ x ≠ ⊤) ∧ (∀ x ∈ K n, ν x ≠ ⊤)),
      Monotone K ∧
      Tendsto (fun n ↦
        let _ : Finite (K n) := (hK n).1
        let _ : OrderBot (K n) :=
          { bot := ⟨⊥, (hK n).2.1⟩, bot_le := fun x ↦ bot_le (a := x.1) }
        finDistribLatticeKLDiv (fun x : K n ↦ μ x.1) (fun x : K n ↦ ν x.1))
        atTop (𝓝 (distribLatticeKLDiv μ ν)) := by
  classical
  have htop_all : ∀ x : L, μ x = ⊤ ↔ ν x = ⊤ := fun x ↦ by
    have h2 := @finDistribLatticeKLDiv_twoElem L _ _ μ ν hμ.1 hν.1 x
    dsimp only at h2
    have hle : ennrealScalarKLDiv (μ x) (ν x) ≤ distribLatticeKLDiv μ ν := by
      rw [← h2, distribLatticeKLDiv_def]
      exact le_iSup_of_le (twoElemSublattice x)
        (le_iSup_of_le (finite_twoElemSublattice x) (le_iSup_of_le (Or.inl rfl) le_rfl))
    have hne : ennrealScalarKLDiv (μ x) (ν x) ≠ ⊤ := ne_top_of_le_ne_top hfin hle
    rw [ennrealScalarKLDiv_ne_top_iff] at hne
    rcases hne with h | ⟨h1, h2', _⟩
    · rw [h]
    · exact iff_of_false h1 h2'
  let P : Sublattice L → Prop := fun K ↦
    Finite K ∧ ⊥ ∈ K ∧ (∀ x ∈ K, μ x ≠ ⊤) ∧ (∀ x ∈ K, ν x ≠ ⊤)
  let valK : ∀ (K : Sublattice L), P K → ℝ≥0∞ := fun K hK ↦
    let _ : Finite K := hK.1
    let _ : OrderBot K := { bot := ⟨⊥, hK.2.1⟩, bot_le := fun x ↦ bot_le (a := x.1) }
    finDistribLatticeKLDiv (fun x : K ↦ μ x.1) (fun x : K ↦ ν x.1)
  let Kbot : Sublattice L :=
    { carrier := {⊥}, supClosed' := by rintro _ rfl _ rfl; simp,
      infClosed' := by rintro _ rfl _ rfl; simp }
  have hPbot : P Kbot :=
    ⟨(Set.finite_singleton (⊥ : L)).to_subtype, rfl,
     by rintro _ rfl; simp [hμ.1], by rintro _ rfl; simp [hν.1]⟩
  let S : Set ℝ≥0∞ := {r : ℝ≥0∞ | ∃ (K : Sublattice L) (hK : P K), r = valK K hK}
  have hS_sup : sSup S = distribLatticeKLDiv μ ν := by
    rw [distribLatticeKLDiv_def]
    refine le_antisymm (sSup_le ?_) ?_
    · rintro _ ⟨K, hK, rfl⟩
      have _ := hK.1
      exact le_iSup_of_le K (le_iSup_of_le hK.1 (le_iSup_of_le hK.2.1 le_rfl))
    · refine iSup₂_le fun K hfinK ↦ iSup_le fun hbotK ↦ ?_
      let K_fin := neTopSublattice μ hμ.monotone hμ.subadditive K
      have hKfin_fin : Finite K_fin := neTopSublattice_finite μ hμ.monotone hμ.subadditive K
      have hPK_fin : P K_fin :=
        ⟨hKfin_fin, ⟨hbotK, hμ.1 ▸ ENNReal.zero_ne_top⟩, fun _ hx ↦ hx.2,
         fun x hx hνx ↦ hx.2 ((htop_all x).mpr hνx)⟩
      have hrestrict := @finDistribLatticeKLDiv_restrict_ne_top L _ _ μ ν K hfinK hbotK hμ
        (fun x _ ↦ htop_all x)
      dsimp only at hrestrict
      rw [← hrestrict]
      exact le_sSup ⟨K_fin, hPK_fin, rfl⟩
  have hS_bdd : BddAbove S := ⟨distribLatticeKLDiv μ ν, fun _ hx ↦ hS_sup ▸ le_sSup hx⟩
  obtain ⟨u, _, hu_lim, huS⟩ :=
    exists_seq_tendsto_sSup (⟨valK Kbot hPbot, Kbot, hPbot, rfl⟩ : S.Nonempty) hS_bdd
  choose M hPM huM using huS
  have hfin_join : ∀ {f : L → ℝ≥0∞} (hf : IsExtendedValuation f)
      {K₁ K₂ : Sublattice L} [Finite K₁] [Finite K₂]
      (hf₁ : ∀ x ∈ K₁, f x ≠ ⊤) (hf₂ : ∀ x ∈ K₂, f x ≠ ⊤),
      ∀ z ∈ finSublatticeJoin K₁ K₂, f z ≠ ⊤ := by
    intro f hf K₁ K₂ _ _ hf₁ hf₂
    rintro _ ⟨x₁, x₂, T, rfl⟩
    have hT : f (T.sup fun p ↦ p.1.1 ⊓ p.2.1) ≠ ⊤ := by
      induction T using Finset.induction_on with
      | empty => simp [hf.1]
      | @insert p T' _ ih =>
        rw [Finset.sup_insert]
        exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
          ⟨ne_top_of_le_ne_top (hf₁ _ p.1.2) (hf.monotone inf_le_left), ih⟩) (hf.subadditive _ _)
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
      ⟨ENNReal.add_ne_top.mpr ⟨hf₁ _ x₁.2, hf₂ _ x₂.2⟩, hT⟩)
      ((hf.subadditive _ _).trans (add_le_add_left (hf.subadditive _ _) _))
  let seq : ℕ → {K : Sublattice L // P K} := fun n ↦
    Nat.rec ⟨M 0, hPM 0⟩
      (fun k prev ↦
        have _ := prev.2.1; have _ := (hPM (k + 1)).1
        ⟨finSublatticeJoin prev.1 (M (k + 1)),
         finite_finSublatticeJoin _ _,
         le_finSublatticeJoin_left _ _ (hPM (k + 1)).2.1 prev.2.2.1,
         hfin_join hμ prev.2.2.2.1 (hPM (k + 1)).2.2.1,
         hfin_join hν prev.2.2.2.2 (hPM (k + 1)).2.2.2⟩) n
  have hseq_mono : Monotone (fun n ↦ (seq n).1) := monotone_nat_of_le_succ fun n ↦ by
    have _ := (seq n).2.1; have _ := (hPM (n + 1)).1
    exact le_finSublatticeJoin_left (seq n).1 (M (n + 1)) (hPM (n + 1)).2.1
  have hM_le_seq : ∀ n, M n ≤ (seq n).1 := fun n ↦ by
    cases n with
    | zero => exact le_rfl
    | succ k =>
      have _ := (seq k).2.1; have _ := (hPM (k + 1)).1
      exact le_finSublatticeJoin_right (seq k).1 (M (k + 1)) (seq k).2.2.1
  rw [hS_sup] at hu_lim
  refine ⟨fun n ↦ (seq n).1, fun n ↦ (seq n).2, hseq_mono, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hu_lim tendsto_const_nhds
    (fun n ↦ ?_) (fun n ↦ ?_)
  · rw [huM n]
    have _ := (hPM n).1; have _ := (seq n).2.1
    exact finDistribLatticeKLDiv_mono hμ hν (hM_le_seq n) (hPM n).2.1
      (seq n).2.2.2.1 (seq n).2.2.2.2
  · exact hS_sup ▸ le_sSup ⟨(seq n).1, (seq n).2, rfl⟩

/-- **Proposition 10 (, `RadonArXiv.tex` lines 469–487)**:
if $\mu, \nu$ are extended valuations on a distributive lattice $L$ with
$D(\mu \Vert \nu) < \infty$, there exists a sublattice $K \subseteq L$ containing $\bot$ on which
both $\mu$ and $\nu$ are $\sigma$-finite and $D(\mu|_K \Vert \nu|_K) = D(\mu \Vert \nu)$. -/
theorem exists_sublattice_sigmaFinite_distribLatticeKLDiv_eq {L : Type*} [DistribLattice L]
    [OrderBot L] {μ ν : L → ℝ≥0∞} (hμ : IsExtendedValuation μ) (hν : IsExtendedValuation ν)
    (hfin : distribLatticeKLDiv μ ν ≠ ⊤) :
    ∃ (K : Sublattice L) (hbot : ⊥ ∈ K),
      let _ : OrderBot K := { bot := ⟨⊥, hbot⟩, bot_le := fun x ↦ bot_le (a := x.1) }
      IsSigmaFiniteValuation (fun x : K ↦ μ x.1) ∧
      IsSigmaFiniteValuation (fun x : K ↦ ν x.1) ∧
      distribLatticeKLDiv (fun x : K ↦ μ x.1) (fun x : K ↦ ν x.1) = distribLatticeKLDiv μ ν := by
  classical
  obtain ⟨seq, hseq, hseq_mono, hseq_tend⟩ :=
    exists_monotone_finSublattice_seq_of_distribLatticeKLDiv_ne_top hμ hν hfin
  let K : Sublattice L :=
    { carrier := ⋃ n : ℕ, (seq n : Set L)
      supClosed' := fun _ hx _ hy ↦ by
        obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp hx; obtain ⟨n, hyn⟩ := Set.mem_iUnion.mp hy
        exact Set.mem_iUnion.mpr ⟨max m n, (seq (max m n)).supClosed
          (hseq_mono (le_max_left m n) hxm) (hseq_mono (le_max_right m n) hyn)⟩
      infClosed' := fun _ hx _ hy ↦ by
        obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp hx; obtain ⟨n, hyn⟩ := Set.mem_iUnion.mp hy
        exact Set.mem_iUnion.mpr ⟨max m n, (seq (max m n)).infClosed
          (hseq_mono (le_max_left m n) hxm) (hseq_mono (le_max_right m n) hyn)⟩ }
  have hbotK : ⊥ ∈ K := Set.mem_iUnion.mpr ⟨0, (hseq 0).2.1⟩
  let instBotK : OrderBot K := { bot := ⟨⊥, hbotK⟩, bot_le := fun x ↦ bot_le (a := x.1) }
  have hseq_sup_mem : ∀ (n : ℕ) (s : Finset (seq n)), (s.sup Subtype.val : L) ∈ seq n := by
    intro n s; classical
    induction s using Finset.induction_on with
    | empty => exact (hseq n).2.1
    | @insert a s' _ ih => rw [Finset.sup_insert]; exact (seq n).supClosed a.2 ih
  let A : ℕ → K := fun n ↦
    have _ := (hseq n).1
    let _ : Fintype (seq n) := Fintype.ofFinite (seq n)
    ⟨(Finset.univ.sup Subtype.val : L), Set.mem_iUnion.mpr ⟨n, hseq_sup_mem n Finset.univ⟩⟩
  have hA_top : ∀ (n : ℕ) (x : seq n), x.1 ≤ (A n).1 := fun n x ↦ by
    have _ := (hseq n).1; let _ : Fintype (seq n) := Fintype.ofFinite (seq n)
    exact Finset.le_sup (f := Subtype.val) (Finset.mem_univ x)
  have ht_const : ∀ (f : L → ℝ≥0∞) (B : K),
      Tendsto (fun n ↦ f ((A n ⊓ B).1)) atTop (𝓝 (f B.1)) := fun f B ↦ by
    obtain ⟨N, hBN⟩ := Set.mem_iUnion.mp B.2
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hinf : (A n ⊓ B).1 = B.1 := inf_eq_right.mpr (hA_top n ⟨B.1, hseq_mono hn hBN⟩)
    rw [hinf]
  have hμK_sf : @IsSigmaFiniteValuation K _ instBotK (fun x : K ↦ μ x.1) :=
    ⟨⟨hμ.1, fun _ _ h ↦ hμ.monotone h, fun x y ↦ hμ.modular x.1 y.1⟩,
     A, fun n ↦ (hseq n).2.2.1 (A n).1 (by
       have _ := (hseq n).1; let _ : Fintype (seq n) := Fintype.ofFinite (seq n)
       exact hseq_sup_mem n Finset.univ), ht_const μ⟩
  have hνK_sf : @IsSigmaFiniteValuation K _ instBotK (fun x : K ↦ ν x.1) :=
    ⟨⟨hν.1, fun _ _ h ↦ hν.monotone h, fun x y ↦ hν.modular x.1 y.1⟩,
     A, fun n ↦ (hseq n).2.2.2 (A n).1 (by
       have _ := (hseq n).1; let _ : Fintype (seq n) := Fintype.ofFinite (seq n)
       exact hseq_sup_mem n Finset.univ), ht_const ν⟩
  refine ⟨K, hbotK, hμK_sf, hνK_sf, le_antisymm ?_ ?_⟩
  · rw [distribLatticeKLDiv_def, distribLatticeKLDiv_def]
    refine iSup₂_le fun J hfinJ ↦ iSup_le fun hbotJ ↦ ?_
    let J' : Sublattice L :=
      { carrier := Subtype.val '' (J : Set K)
        supClosed' := by rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact ⟨x ⊔ y, J.supClosed hx hy, rfl⟩
        infClosed' := by
          rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact ⟨x ⊓ y, J.infClosed hx hy, rfl⟩ }
    have hJ'_fin : Finite J' := ((Set.toFinite (J : Set K)).image Subtype.val).to_subtype
    have hbotJ' : ⊥ ∈ J' := ⟨⟨⊥, hbotK⟩, hbotJ, rfl⟩
    let instBotJ : OrderBot J := { bot := ⟨⊥, hbotJ⟩, bot_le := fun x ↦ bot_le (a := x.1) }
    let instBotJ' : OrderBot J' := { bot := ⟨⊥, hbotJ'⟩, bot_le := fun x ↦ bot_le (a := x.1) }
    have hex_J : ∀ x : J, ∃ a ∈ J, a.1 = x.1.1 := fun x ↦ ⟨x.1, x.2, rfl⟩
    let e : J ≃o J' :=
      { toFun := fun x ↦ ⟨x.1.1, hex_J x⟩
        invFun := fun y ↦ ⟨y.2.choose, y.2.choose_spec.1⟩
        left_inv := fun x ↦ Subtype.ext (Subtype.ext (hex_J x).choose_spec.2)
        right_inv := fun y ↦ Subtype.ext y.2.choose_spec.2
        map_rel_iff' := Iff.rfl }
    have hcongr :=
      @finDistribLatticeKLDiv_congr_orderIso J J' _ instBotJ hfinJ _ instBotJ' hJ'_fin e
        (fun x : J' ↦ μ x.1) (fun x : J' ↦ ν x.1)
    change finDistribLatticeKLDiv (fun x : J ↦ μ x.1.1) (fun x : J ↦ ν x.1.1) = _ at hcongr
    dsimp only; rw [hcongr]
    exact le_iSup_of_le J' (le_iSup_of_le hJ'_fin (le_iSup_of_le hbotJ' le_rfl))
  · refine le_of_tendsto_of_tendsto hseq_tend tendsto_const_nhds (Eventually.of_forall fun n ↦ ?_)
    have hMn_le_K : (seq n : Set L) ⊆ (K : Set L) :=
      Set.subset_iUnion (fun k ↦ (seq k : Set L)) n
    let Jn : Sublattice K :=
      { carrier := {x : K | x.1 ∈ seq n}
        supClosed' := fun _ hx _ hy ↦ (seq n).supClosed hx hy
        infClosed' := fun _ hx _ hy ↦ (seq n).infClosed hx hy }
    let e : seq n ≃o Jn :=
      { toFun := fun x ↦ ⟨⟨x.1, hMn_le_K x.2⟩, x.2⟩
        invFun := fun y ↦ ⟨y.1.1, y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    have hMn_fin : Finite (seq n) := (hseq n).1
    let instBotMn : OrderBot (seq n) :=
      { bot := ⟨⊥, (hseq n).2.1⟩, bot_le := fun x ↦ bot_le (a := x.1) }
    have hJn_fin : Finite Jn := Finite.of_equiv (seq n) e.toEquiv
    have hbotJn : (⊥ : K) ∈ Jn := (hseq n).2.1
    let instBotJn : OrderBot Jn := { bot := ⟨⊥, hbotJn⟩, bot_le := fun x ↦ bot_le (a := x.1) }
    have hcongr :=
      @finDistribLatticeKLDiv_congr_orderIso (seq n) Jn _ instBotMn hMn_fin _ instBotJn hJn_fin e
        (fun x : Jn ↦ μ x.1.1) (fun x : Jn ↦ ν x.1.1)
    change finDistribLatticeKLDiv (fun x : seq n ↦ μ x.1) (fun x : seq n ↦ ν x.1) = _ at hcongr
    dsimp only; rw [hcongr, distribLatticeKLDiv_def]
    exact le_iSup_of_le Jn (le_iSup_of_le hJn_fin (le_iSup_of_le hbotJn le_rfl))

/-- **Unrestricted lattice divergence on measurable sets** (`RadonArXiv.tex` lines 480–482):
supremum of `finDistribLatticeKLDiv` over all finite sublattices of measurable sets containing
$\emptyset$. -/
@[expose] noncomputable def measureLatticeKLDiv {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) : ℝ≥0∞ :=
  ⨆ (K : Sublattice {s : Set Ω // MeasurableSet s}) (_ : Finite K) (_ : ⊥ ∈ K),
    let _ : OrderBot K := { bot := ⟨⊥, ‹⊥ ∈ K›⟩, bot_le := fun x ↦ bot_le (a := x.1) }
    finDistribLatticeKLDiv (fun x : K ↦ μ x.1.1) (fun x : K ↦ ν x.1.1)

/-- Definitional unfolding of `measureLatticeKLDiv`. -/
lemma measureLatticeKLDiv_def {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) :
    measureLatticeKLDiv μ ν =
      ⨆ (K : Sublattice {s : Set Ω // MeasurableSet s}) (_ : Finite K) (_ : ⊥ ∈ K),
        let _ : OrderBot K := { bot := ⟨⊥, ‹⊥ ∈ K›⟩, bot_le := fun x ↦ bot_le (a := x.1) }
        finDistribLatticeKLDiv (fun x : K ↦ μ x.1.1) (fun x : K ↦ ν x.1.1) :=
  rfl

theorem measure_isExtendedValuation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    IsExtendedValuation (fun s : {s : Set Ω // MeasurableSet s} ↦ μ s.1) :=
  ⟨measure_empty, fun _ _ h ↦ measure_mono h, fun x y ↦ by
    change μ x.1 + μ y.1 = μ (x.1 ∩ y.1) + μ (x.1 ∪ y.1)
    exact (measure_union_add_inter x.1 y.2).symm.trans (add_comm _ _)⟩

/-- Monotone approximating sequence of finite sublattices of measurable sets on which $\mu$ and
$\nu$ are finite and the finite-lattice divergence converges to `measureLatticeKLDiv μ ν`. -/
theorem exists_monotone_finSublattice_seq_of_measureLatticeKLDiv_ne_top {Ω : Type*}
    [MeasurableSpace Ω] {μ ν : Measure Ω} (hfin : measureLatticeKLDiv μ ν ≠ ⊤) :
    ∃ (K : ℕ → Sublattice {s : Set Ω // MeasurableSet s})
      (hK : ∀ n, Finite (K n) ∧ ⊥ ∈ K n ∧
        (∀ x ∈ K n, μ x.1 ≠ ⊤) ∧ (∀ x ∈ K n, ν x.1 ≠ ⊤)),
      Monotone K ∧
      Tendsto (fun n ↦
        let _ : Finite (K n) := (hK n).1
        let _ : OrderBot (K n) :=
          { bot := ⟨⊥, (hK n).2.1⟩, bot_le := fun x ↦ bot_le (a := x.1) }
        finDistribLatticeKLDiv (fun x : K n ↦ μ x.1.1) (fun x : K n ↦ ν x.1.1))
        atTop (𝓝 (measureLatticeKLDiv μ ν)) :=
  exists_monotone_finSublattice_seq_of_distribLatticeKLDiv_ne_top
    (measure_isExtendedValuation μ) (measure_isExtendedValuation ν) hfin

/-- Scalar KL divergence on a single measurable set is bounded above by `measureLatticeKLDiv`. -/
theorem ennrealScalarKLDiv_apply_le_measureLatticeKLDiv {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) {A : Set Ω} (hA : MeasurableSet A) :
    ennrealScalarKLDiv (μ A) (ν A) ≤ measureLatticeKLDiv μ ν := by
  let L := {s : Set Ω // MeasurableSet s}
  let K : Sublattice L := twoElemSublattice (⟨A, hA⟩ : L)
  have h2 := @finDistribLatticeKLDiv_twoElem L _ _ (fun s : L ↦ μ s.1) (fun s : L ↦ ν s.1)
    measure_empty measure_empty (⟨A, hA⟩ : L)
  dsimp only at h2
  rw [← h2, measureLatticeKLDiv_def]
  exact le_iSup_of_le K
    (le_iSup_of_le (finite_twoElemSublattice (⟨A, hA⟩ : L)) (le_iSup_of_le (Or.inl rfl) le_rfl))

/-- When `measureLatticeKLDiv μ ν ≠ ⊤`, $\mu(E) = \infty \iff \nu(E) = \infty$ for every
measurable set $E$. -/
theorem measure_eq_top_iff_of_measureLatticeKLDiv_ne_top {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} (hfin : measureLatticeKLDiv μ ν ≠ ⊤)
    {E : Set Ω} (hE : MeasurableSet E) :
    μ E = ⊤ ↔ ν E = ⊤ := by
  have hne_top : ennrealScalarKLDiv (μ E) (ν E) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (ennrealScalarKLDiv_apply_le_measureLatticeKLDiv μ ν hE)
  rw [ennrealScalarKLDiv_ne_top_iff] at hne_top
  rcases hne_top with h | ⟨h1, h2, _⟩
  · rw [h]
  · exact iff_of_false h1 h2

/-- When `measureLatticeKLDiv μ ν ≠ ⊤`, $\mu$ is absolutely continuous with respect to $\nu$. -/
theorem absolutelyContinuous_of_measureLatticeKLDiv_ne_top {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} (hfin : measureLatticeKLDiv μ ν ≠ ⊤) :
    μ ≪ ν := by
  refine Measure.AbsolutelyContinuous.mk fun A hA hνA ↦ ?_
  have hne_top : ennrealScalarKLDiv (μ A) (ν A) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (ennrealScalarKLDiv_apply_le_measureLatticeKLDiv μ ν hA)
  rw [hνA, ennrealScalarKLDiv_ne_top_iff] at hne_top
  rcases hne_top with h | ⟨_, _, h0⟩
  · exact h
  · exact absurd rfl h0

/-- **Gibbs' inequality for `measureLatticeKLDiv`**: $D(\mu \Vert \nu) = 0 \iff \mu = \nu$. -/
theorem measureLatticeKLDiv_eq_zero_iff {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} :
    measureLatticeKLDiv μ ν = 0 ↔ μ = ν := by
  let L := {s : Set Ω // MeasurableSet s}
  have heq : measureLatticeKLDiv μ ν =
      distribLatticeKLDiv (fun s : L ↦ μ s.1) (fun s : L ↦ ν s.1) := rfl
  rw [heq, distribLatticeKLDiv_eq_zero_iff
    (measure_isExtendedValuation μ) (measure_isExtendedValuation ν)]
  refine ⟨fun h ↦ Measure.ext fun A hA ↦ congrFun h ⟨A, hA⟩, fun h ↦ ?_⟩
  subst h; rfl

/-- **Corollary 11 (, `RadonArXiv.tex` lines 488–501), decomposition form**:
if `measureLatticeKLDiv μ ν ≠ ⊤`, there exists a measurable set $B$ such that $\mu|_B$ and
$\nu|_B$ are $\sigma$-finite and $\mu|_{B^c} = \nu|_{B^c}$. -/
theorem exists_sigmaFinite_decomposition_of_measureLatticeKLDiv_ne_top {Ω : Type*}
    [MeasurableSpace Ω] {μ ν : Measure Ω} (hfin : measureLatticeKLDiv μ ν ≠ ⊤) :
    ∃ B : Set Ω, MeasurableSet B ∧
      SigmaFinite (μ.restrict B) ∧ SigmaFinite (ν.restrict B) ∧
      μ.restrict Bᶜ = ν.restrict Bᶜ := by
  let L := {s : Set Ω // MeasurableSet s}
  have hμ_val := measure_isExtendedValuation μ
  have hν_val := measure_isExtendedValuation ν
  have htop_iff : ∀ {E : Set Ω} (hE : MeasurableSet E), μ E = ⊤ ↔ ν E = ⊤ := fun {E} hE ↦
    measure_eq_top_iff_of_measureLatticeKLDiv_ne_top hfin hE
  have h_eq_m : distribLatticeKLDiv (fun s : L ↦ μ s.1) (fun s : L ↦ ν s.1) =
      measureLatticeKLDiv μ ν := rfl
  have hfinL : distribLatticeKLDiv (fun s : L ↦ μ s.1) (fun s : L ↦ ν s.1) ≠ ⊤ :=
    h_eq_m ▸ hfin
  obtain ⟨K, hbotK, hμK_sf, hνK_sf, hdivK⟩ :=
    exists_sublattice_sigmaFinite_distribLatticeKLDiv_eq hμ_val hν_val hfinL
  obtain ⟨_, Aμ, hμA, htμA⟩ := hμK_sf
  obtain ⟨_, Aν, hνA, htνA⟩ := hνK_sf
  let Eseq : ℕ → Set Ω := fun n ↦ (Aμ n).1.1 ∪ (Aν n).1.1
  let B : Set Ω := ⋃ n : ℕ, Eseq n
  have hB_meas : MeasurableSet B := MeasurableSet.iUnion fun n ↦ (Aμ n).1.2.union (Aν n).1.2
  have hE_fin_μ : ∀ n, μ (Eseq n) < ⊤ := fun n ↦
    (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr (hμA n),
      lt_top_iff_ne_top.mpr (fun h ↦ hνA n ((htop_iff (Aν n).1.2).mp h))⟩)
  have hE_fin_ν : ∀ n, ν (Eseq n) < ⊤ := fun n ↦
    (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr
      ⟨lt_top_iff_ne_top.mpr (fun h ↦ hμA n ((htop_iff (Aμ n).1.2).mpr h)),
       lt_top_iff_ne_top.mpr (hνA n)⟩)
  have hB_span : (⋃ n : ℕ, Bᶜ ∪ Eseq n) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
    exact (Classical.em (x ∈ B)).elim
      (fun hxB ↦ let ⟨n, hn⟩ := Set.mem_iUnion.mp hxB; ⟨n, Or.inr hn⟩)
      (fun hxB ↦ ⟨0, Or.inl hxB⟩)
  have hB_sf_μ : SigmaFinite (μ.restrict B) :=
    ⟨⟨⟨fun n ↦ Bᶜ ∪ Eseq n, fun _ ↦ trivial, fun n ↦ by
      rw [Measure.restrict_apply (hB_meas.compl.union ((Aμ n).1.2.union (Aν n).1.2)),
        Set.union_inter_distrib_right, Set.compl_inter_self, Set.empty_union]
      exact (measure_mono Set.inter_subset_left).trans_lt (hE_fin_μ n), hB_span⟩⟩⟩
  have hB_sf_ν : SigmaFinite (ν.restrict B) :=
    ⟨⟨⟨fun n ↦ Bᶜ ∪ Eseq n, fun _ ↦ trivial, fun n ↦ by
      rw [Measure.restrict_apply (hB_meas.compl.union ((Aμ n).1.2.union (Aν n).1.2)),
        Set.union_inter_distrib_right, Set.compl_inter_self, Set.empty_union]
      exact (measure_mono Set.inter_subset_left).trans_lt (hE_fin_ν n), hB_span⟩⟩⟩
  have hK_inter_B_μ : ∀ x : K, μ (x.1.1 ∩ B) = μ x.1.1 := fun x ↦
    le_antisymm (measure_mono Set.inter_subset_left)
      (le_of_tendsto_of_tendsto (htμA x) tendsto_const_nhds (Eventually.of_forall fun n ↦
        measure_mono (Set.subset_inter inf_le_right
          (inf_le_left.trans (Set.subset_union_left.trans (Set.subset_iUnion Eseq n))))))
  have hK_inter_B_ν : ∀ x : K, ν (x.1.1 ∩ B) = ν x.1.1 := fun x ↦
    le_antisymm (measure_mono Set.inter_subset_left)
      (le_of_tendsto_of_tendsto (htνA x) tendsto_const_nhds (Eventually.of_forall fun n ↦
        measure_mono (Set.subset_inter inf_le_right
          (inf_le_left.trans (Set.subset_union_right.trans (Set.subset_iUnion Eseq n))))))
  refine ⟨B, hB_meas, hB_sf_μ, hB_sf_ν, Measure.ext fun F hF ↦ ?_⟩
  rw [Measure.restrict_apply hF, Measure.restrict_apply hF]
  let G := F ∩ Bᶜ
  have hG_meas : MeasurableSet G := hF.inter hB_meas.compl
  have hG_sub : G ⊆ Bᶜ := Set.inter_subset_right
  by_cases hμG : μ G = ⊤
  · rw [hμG, ((htop_iff hG_meas).mp hμG).symm]
  · have hνG : ν G ≠ ⊤ := fun h ↦ hμG ((htop_iff hG_meas).mpr h)
    by_cases hG_emp : G = ∅
    · dsimp only [G] at hG_emp ⊢; rw [hG_emp]; simp
    · let instBotK : OrderBot K := { bot := ⟨⊥, hbotK⟩, bot_le := fun x ↦ bot_le (a := x.1) }
      have hJ_bound : ∀ (J : Sublattice K) (hfinJ : Finite J) (hbotJ : ⊥ ∈ J)
          (hμJ : ∀ x ∈ J, μ x.1.1 ≠ ⊤) (hνJ : ∀ x ∈ J, ν x.1.1 ≠ ⊤),
          let _ : OrderBot J := { bot := ⟨⊥, hbotJ⟩, bot_le := fun x ↦ bot_le (a := x.1) }
          finDistribLatticeKLDiv (fun x : J ↦ μ x.1.1.1) (fun x : J ↦ ν x.1.1.1) +
            ennrealScalarKLDiv (μ G) (ν G) ≤
              distribLatticeKLDiv (fun s : L ↦ μ s.1) (fun s : L ↦ ν s.1) := by
        classical
        intro J hfinJ hbotJ hμJ hνJ
        let _ : Fintype J := Fintype.ofFinite J
        let instBotJ : OrderBot J := { bot := ⟨⊥, hbotJ⟩, bot_le := fun x ↦ bot_le (a := x.1) }
        let topJ : J := Finset.univ.sup id
        let instBddJ : BoundedOrder J :=
          { toOrderBot := instBotJ, top := topJ,
            le_top := fun x ↦ Finset.le_sup (f := id) (Finset.mem_univ x) }
        let J_B : Sublattice L :=
          { carrier := {s : L | ∃ x ∈ J, s.1 = x.1.1 ∩ B}
            supClosed' := by
              rintro a ⟨x, hx, h1⟩ b ⟨y, hy, h2⟩
              refine ⟨x ⊔ y, J.supClosed hx hy, ?_⟩
              change a.1 ∪ b.1 = (x.1.1 ∪ y.1.1) ∩ B
              rw [h1, h2, Set.union_inter_distrib_right]
            infClosed' := by
              rintro a ⟨x, hx, h1⟩ b ⟨y, hy, h2⟩
              refine ⟨x ⊓ y, J.infClosed hx hy, ?_⟩
              change a.1 ∩ b.1 = (x.1.1 ∩ y.1.1) ∩ B
              rw [h1, h2]; ext z; simp only [Set.mem_inter_iff]; tauto }
        have hJB_fin : Finite J_B :=
          (Set.finite_range (fun x : J ↦ (⟨x.1.1.1 ∩ B, x.1.1.2.inter hB_meas⟩ : L))).subset
            (by rintro s ⟨x, hx, hs⟩; exact ⟨⟨x, hx⟩, Subtype.ext hs.symm⟩)
        have hbotJB : ⊥ ∈ J_B := ⟨⟨⊥, hbotK⟩, hbotJ, by change (∅ : Set Ω) = ∅ ∩ B; simp⟩
        let instBotJB : OrderBot J_B := { bot := ⟨⊥, hbotJB⟩, bot_le := fun x ↦ bot_le (a := x.1) }
        let topJB : J_B := ⟨⟨topJ.1.1.1 ∩ B, topJ.1.1.2.inter hB_meas⟩, ⟨topJ.1, topJ.2, rfl⟩⟩
        let instBddJB : BoundedOrder J_B :=
          { toOrderBot := instBotJB, top := topJB,
            le_top := by
              rintro ⟨s, x, hx, hs⟩
              change s.1 ⊆ topJ.1.1.1 ∩ B; rw [hs]
              let xJ : J := ⟨x, hx⟩
              have hle : xJ ≤ topJ := Finset.le_sup (f := id) (Finset.mem_univ xJ)
              exact Set.inter_subset_inter_left B hle }
        let J_G : Sublattice L :=
          { carrier := {s : L | ∃ x ∈ J_B, s.1 = x.1 ∨ s.1 = x.1 ∪ G}
            supClosed' := by
              rintro a ⟨x, hx, ha⟩ b ⟨y, hy, hb⟩
              refine ⟨x ⊔ y, J_B.supClosed hx hy, ?_⟩
              change a.1 ∪ b.1 = x.1 ∪ y.1 ∨ a.1 ∪ b.1 = (x.1 ∪ y.1) ∪ G
              rcases ha with ha | ha <;> rcases hb with hb | hb
              · left; rw [ha, hb]
              · right; rw [ha, hb, Set.union_assoc]
              · right; rw [ha, hb, Set.union_right_comm]
              · right; rw [ha, hb]; ext z; simp only [Set.mem_union]; tauto
            infClosed' := by
              rintro a ⟨x, hx, ha⟩ b ⟨y, hy, hb⟩
              refine ⟨x ⊓ y, J_B.infClosed hx hy, ?_⟩
              change a.1 ∩ b.1 = x.1 ∩ y.1 ∨ a.1 ∩ b.1 = (x.1 ∩ y.1) ∪ G
              rcases ha with ha | ha <;> rcases hb with hb | hb
              · left; rw [ha, hb]
              · left; ext z; obtain ⟨u, _, hu⟩ := hx
                rw [ha, hb, hu]; simp only [Set.mem_inter_iff, Set.mem_union]
                exact ⟨fun h ↦ ⟨h.1, h.2.elim id fun hG ↦ absurd h.1.2 (hG_sub hG)⟩,
                  fun h ↦ ⟨h.1, Or.inl h.2⟩⟩
              · left; ext z; obtain ⟨v, _, hv⟩ := hy
                rw [ha, hb, hv]; simp only [Set.mem_inter_iff, Set.mem_union]
                exact ⟨fun h ↦ ⟨h.1.elim id fun hG ↦ absurd h.2.2 (hG_sub hG), h.2⟩,
                  fun h ↦ ⟨Or.inl h.1, h.2⟩⟩
              · right; rw [ha, hb]; ext z; simp only [Set.mem_inter_iff, Set.mem_union]; tauto }
        have hJG_fin : Finite J_G :=
          (Set.finite_range (fun p : J_B × Bool ↦
            (⟨cond p.2 (p.1.1.1 ∪ G) p.1.1.1,
              by cases p.2 with
                | false => exact p.1.1.2
                | true => exact p.1.1.2.union hG_meas⟩ : L))).subset
            (by rintro s ⟨x, hx, hs | hs⟩
                · exact ⟨(⟨x, hx⟩, false), Subtype.ext hs.symm⟩
                · exact ⟨(⟨x, hx⟩, true), Subtype.ext hs.symm⟩)
        have hbotJG : ⊥ ∈ J_G := ⟨⊥, hbotJB, Or.inl rfl⟩
        let instBotJG : OrderBot J_G := { bot := ⟨⊥, hbotJG⟩, bot_le := fun x ↦ bot_le (a := x.1) }
        let topJG : J_G :=
          ⟨⟨topJB.1.1 ∪ G, topJB.1.2.union hG_meas⟩, ⟨topJB.1, topJB.2, Or.inr rfl⟩⟩
        let instBddJG : BoundedOrder J_G :=
          { toOrderBot := instBotJG, top := topJG,
            le_top := by
              rintro ⟨s, x, hx, hs | hs⟩
              · change s.1 ⊆ topJB.1.1 ∪ G; rw [hs]
                have hle : x.1 ⊆ topJB.1.1 := instBddJB.le_top ⟨x, hx⟩
                exact Set.Subset.trans hle Set.subset_union_left
              · change s.1 ⊆ topJB.1.1 ∪ G; rw [hs]
                have hle : x.1 ⊆ topJB.1.1 := instBddJB.le_top ⟨x, hx⟩
                exact Set.union_subset_union_left G hle }
        have hμJ_val : @IsExtendedValuation J _ instBotJ (fun x : J ↦ μ x.1.1.1) :=
          ⟨measure_empty, fun _ _ h ↦ measure_mono h, fun x y ↦ hμ_val.modular x.1.1 y.1.1⟩
        have hνJ_val : @IsExtendedValuation J _ instBotJ (fun x : J ↦ ν x.1.1.1) :=
          ⟨measure_empty, fun _ _ h ↦ measure_mono h, fun x y ↦ hν_val.modular x.1.1 y.1.1⟩
        have hμJB_val : @IsExtendedValuation J_B _ instBotJB (fun x : J_B ↦ μ x.1.1) :=
          ⟨measure_empty, fun _ _ h ↦ measure_mono h, fun x y ↦ hμ_val.modular x.1 y.1⟩
        have hνJB_val : @IsExtendedValuation J_B _ instBotJB (fun x : J_B ↦ ν x.1.1) :=
          ⟨measure_empty, fun _ _ h ↦ measure_mono h, fun x y ↦ hν_val.modular x.1 y.1⟩
        have hμJG_val : @IsExtendedValuation J_G _ instBotJG (fun x : J_G ↦ μ x.1.1) :=
          ⟨measure_empty, fun _ _ h ↦ measure_mono h, fun x y ↦ hμ_val.modular x.1 y.1⟩
        have hνJG_val : @IsExtendedValuation J_G _ instBotJG (fun x : J_G ↦ ν x.1.1) :=
          ⟨measure_empty, fun _ _ h ↦ measure_mono h, fun x y ↦ hν_val.modular x.1 y.1⟩
        obtain ⟨r, c, hc0, hcr, hcov⟩ := exists_maximal_chain_Icc (bot_le : (⊥ : J) ≤ topJ)
        let φ : J → J_B := fun x ↦ ⟨⟨x.1.1.1 ∩ B, x.1.1.2.inter hB_meas⟩, ⟨x.1, x.2, rfl⟩⟩
        have hφ_mono : Monotone (fun i ↦ φ (c i)) := fun _ _ hij ↦
          Set.inter_subset_inter_left B (monotone_of_covBy_succ hcov hij)
        have hchain_φ : chainKLDiv (fun x : J ↦ μ x.1.1.1) (fun x : J ↦ ν x.1.1.1) c =
            chainKLDiv (fun x : J_B ↦ μ x.1.1) (fun x : J_B ↦ ν x.1.1) (fun i ↦ φ (c i)) := by
          rw [chainKLDiv_def, chainKLDiv_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          change ennrealScalarKLDiv (μ (c i.succ).1.1.1 - μ (c i.castSucc).1.1.1)
            (ν (c i.succ).1.1.1 - ν (c i.castSucc).1.1.1) =
            ennrealScalarKLDiv (μ ((c i.succ).1.1.1 ∩ B) - μ ((c i.castSucc).1.1.1 ∩ B))
              (ν ((c i.succ).1.1.1 ∩ B) - ν ((c i.castSucc).1.1.1 ∩ B))
          rw [hK_inter_B_μ (c i.succ).1, hK_inter_B_μ (c i.castSucc).1,
            hK_inter_B_ν (c i.succ).1, hK_inter_B_ν (c i.castSucc).1]
        have hJ_le_JB :
            @finDistribLatticeKLDiv J _ instBotJ hfinJ
              (fun x : J ↦ μ x.1.1.1) (fun x : J ↦ ν x.1.1.1) ≤
            @finDistribLatticeKLDiv J_B _ instBotJB hJB_fin
              (fun x : J_B ↦ μ x.1.1) (fun x : J_B ↦ ν x.1.1) := by
          rw [@finDistribLatticeKLDiv_eq_chain J _ instBddJ hfinJ _ _ hμJ_val hνJ_val
            (hμJ _ topJ.2) (hνJ _ topJ.2) r c hc0 hcr hcov, hchain_φ]
          exact @chainKLDiv_le_finDistribLatticeKLDiv_of_monotone J_B _ instBddJB hJB_fin
            (fun x : J_B ↦ μ x.1.1) (fun x : J_B ↦ ν x.1.1) hμJB_val hνJB_val
            (by change μ (topJ.1.1.1 ∩ B) ≠ ⊤; rw [hK_inter_B_μ topJ.1]; exact hμJ _ topJ.2)
            (by change ν (topJ.1.1.1 ∩ B) ≠ ⊤; rw [hK_inter_B_ν topJ.1]; exact hνJ _ topJ.2)
            r (fun i ↦ φ (c i)) hφ_mono
            (by ext1; ext1; change (c 0).1.1.1 ∩ B = ∅; rw [hc0]; exact Set.empty_inter B)
        obtain ⟨s, mB, hmB0, hmBs, hcovB⟩ :=
          @exists_maximal_chain_Icc J_B _ hJB_fin (⊥ : J_B) topJB bot_le
        let mG : Fin (s + 2) → J_G :=
          Fin.snoc (fun i ↦ ⟨(mB i).1, ⟨(mB i).1, (mB i).2, Or.inl rfl⟩⟩) topJG
        have hcov_topG : (⟨topJB.1, ⟨topJB.1, topJB.2, Or.inl rfl⟩⟩ : J_G) ⋖ topJG := by
          have hdisj_topG : Disjoint topJB.1.1 G :=
            Set.disjoint_left.mpr fun z hz1 hz2 ↦ (hG_sub hz2) hz1.2
          refine ⟨lt_of_le_of_ne Set.subset_union_left (fun h ↦ hG_emp ?_), ?_⟩
          · ext z; simp only [Set.mem_empty_iff_false, iff_false]; intro hzG
            have htop_eq : topJB.1.1 = topJB.1.1 ∪ G := congrArg (fun u : J_G ↦ u.1.1) h
            exact Set.disjoint_left.mp hdisj_topG
              (htop_eq ▸ Set.mem_union_right topJB.1.1 hzG) hzG
          · rintro ⟨z, x, hx, hz | hz⟩ h1 h2
            · exfalso; apply h1.not_ge
              change z.1 ⊆ topJB.1.1; rw [hz]; exact instBddJB.le_top ⟨x, hx⟩
            · exfalso; apply h2.2
              exact Set.union_subset h1.1 (by change G ⊆ z.1; rw [hz]; exact Set.subset_union_right)
        have hcovG : ∀ i : Fin (s + 1), mG i.castSucc ⋖ mG i.succ := fun i ↦ by
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · have hj : (Fin.last s).succ = Fin.last (s + 1) := Fin.ext rfl
            simpa [mG, hj, hmBs] using hcov_topG
          · dsimp only [mG]
            have hj : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
            rw [Fin.snoc_castSucc, hj, Fin.snoc_castSucc]
            have h := hcovB j
            refine ⟨h.lt, fun z hxz hzy ↦ ?_⟩
            have hzJB : z.1 ∈ J_B := by
              rcases z with ⟨z, x, hx, hzx | hzx⟩
              · exact Subtype.ext hzx ▸ hx
              · exfalso; obtain ⟨g, hg⟩ := Set.nonempty_iff_ne_empty.mpr hG_emp
                obtain ⟨u, _, hu⟩ := (mB j.succ).2
                have hzy_sub : z.1 ⊆ (mB j.succ).1.1 := hzy.le
                have hmem : g ∈ (mB j.succ).1.1 := hzy_sub (hzx ▸ Or.inr hg)
                rw [hu] at hmem
                exact (hG_sub hg) hmem.2
            rcases (covBy_iff_lt_and_eq_or_eq.mp h).2 ⟨z.1, hzJB⟩ hxz.le hzy.le with heq' | heq'
            · exfalso; apply hxz.ne; exact Subtype.ext (congrArg (fun x : J_B ↦ x.1) heq'.symm)
            · exfalso; apply hzy.ne; exact Subtype.ext (congrArg (fun x : J_B ↦ x.1) heq')
        have hμ_topJG : μ (topJG.1.1) ≠ ⊤ :=
          ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
            ⟨by change μ (topJ.1.1.1 ∩ B) ≠ ⊤; rw [hK_inter_B_μ topJ.1]; exact hμJ _ topJ.2, hμG⟩)
            (measure_union_le _ _)
        have hν_topJG : ν (topJG.1.1) ≠ ⊤ :=
          ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
            ⟨by change ν (topJ.1.1.1 ∩ B) ≠ ⊤; rw [hK_inter_B_ν topJ.1]; exact hνJ _ topJ.2, hνG⟩)
            (measure_union_le _ _)
        have hmG0 : mG 0 = ⊥ := by
          ext1; ext1; exact congrArg (fun x : J_B ↦ x.1.1) hmB0
        have hJG_eq := @finDistribLatticeKLDiv_eq_chain J_G _ instBddJG hJG_fin
          (fun x : J_G ↦ μ x.1.1) (fun x : J_G ↦ ν x.1.1) hμJG_val hνJG_val
          hμ_topJG hν_topJG (s + 1) mG hmG0 (Fin.snoc_last _ _) hcovG
        have hJB_eq := @finDistribLatticeKLDiv_eq_chain J_B _ instBddJB hJB_fin
          (fun x : J_B ↦ μ x.1.1) (fun x : J_B ↦ ν x.1.1) hμJB_val hνJB_val
          (by change μ (topJ.1.1.1 ∩ B) ≠ ⊤; rw [hK_inter_B_μ topJ.1]; exact hμJ _ topJ.2)
          (by change ν (topJ.1.1.1 ∩ B) ≠ ⊤; rw [hK_inter_B_ν topJ.1]; exact hνJ _ topJ.2)
          s mB hmB0 hmBs hcovB
        have hmBs_val : (mB (Fin.last s)).1.1 = topJB.1.1 :=
          congrArg (fun x : J_B ↦ x.1.1) hmBs
        have hdisj_topJB : Disjoint topJB.1.1 G :=
          Set.disjoint_left.mpr fun z hz1 hz2 ↦ (hG_sub hz2) hz1.2
        have hlast_μ : μ (topJG.1.1) - μ (mB (Fin.last s)).1.1 = μ G := by
          change μ (topJB.1.1 ∪ G) - μ (mB (Fin.last s)).1.1 = μ G
          rw [hmBs_val, measure_union hdisj_topJB hG_meas,
            ENNReal.add_sub_cancel_left
              (by change μ (topJ.1.1.1 ∩ B) ≠ ⊤; rw [hK_inter_B_μ topJ.1]; exact hμJ _ topJ.2)]
        have hlast_ν : ν (topJG.1.1) - ν (mB (Fin.last s)).1.1 = ν G := by
          change ν (topJB.1.1 ∪ G) - ν (mB (Fin.last s)).1.1 = ν G
          rw [hmBs_val, measure_union hdisj_topJB hG_meas,
            ENNReal.add_sub_cancel_left
              (by change ν (topJ.1.1.1 ∩ B) ≠ ⊤; rw [hK_inter_B_ν topJ.1]; exact hνJ _ topJ.2)]
        have hchain_split :
            chainKLDiv (fun x : J_G ↦ μ x.1.1) (fun x : J_G ↦ ν x.1.1) mG =
            chainKLDiv (fun x : J_B ↦ μ x.1.1) (fun x : J_B ↦ ν x.1.1) mB +
              ennrealScalarKLDiv (μ G) (ν G) := by
          rw [chainKLDiv_def, Fin.sum_univ_castSucc, chainKLDiv_def]; congr 1
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            have h0 : mG j.castSucc.castSucc =
                ⟨(mB j.castSucc).1, ⟨(mB j.castSucc).1, (mB j.castSucc).2, Or.inl rfl⟩⟩ :=
              Fin.snoc_castSucc _ _ _
            have h1 : mG j.castSucc.succ =
                ⟨(mB j.succ).1, ⟨(mB j.succ).1, (mB j.succ).2, Or.inl rfl⟩⟩ := by
              have hj : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
              rw [hj]; exact Fin.snoc_castSucc _ _ _
            rw [h0, h1]
          · have hj : (Fin.last s).succ = Fin.last (s + 1) := Fin.ext rfl
            have h0 : mG (Fin.last s).castSucc =
                ⟨(mB (Fin.last s)).1, ⟨(mB (Fin.last s)).1, (mB (Fin.last s)).2, Or.inl rfl⟩⟩ :=
              Fin.snoc_castSucc _ _ _
            have h1 : mG (Fin.last s).succ = topJG := by rw [hj]; exact Fin.snoc_last _ _
            rw [h0, h1, hlast_μ, hlast_ν]
        calc @finDistribLatticeKLDiv J _ instBotJ hfinJ
              (fun x : J ↦ μ x.1.1.1) (fun x : J ↦ ν x.1.1.1) +
              ennrealScalarKLDiv (μ G) (ν G)
            ≤ @finDistribLatticeKLDiv J_B _ instBotJB hJB_fin
                (fun x : J_B ↦ μ x.1.1) (fun x : J_B ↦ ν x.1.1) +
              ennrealScalarKLDiv (μ G) (ν G) := add_le_add_left hJ_le_JB _
          _ = @finDistribLatticeKLDiv J_G _ instBotJG hJG_fin
                (fun x : J_G ↦ μ x.1.1) (fun x : J_G ↦ ν x.1.1) := by
              rw [hJB_eq, hJG_eq, hchain_split]
          _ ≤ distribLatticeKLDiv (fun s : L ↦ μ s.1) (fun s : L ↦ ν s.1) := by
              rw [distribLatticeKLDiv_def]
              exact le_iSup_of_le J_G (le_iSup_of_le hJG_fin (le_iSup_of_le hbotJG le_rfl))
      have hG_le_dL : ennrealScalarKLDiv (μ G) (ν G) ≤
          distribLatticeKLDiv (fun s : L ↦ μ s.1) (fun s : L ↦ ν s.1) :=
        h_eq_m.symm ▸ ennrealScalarKLDiv_apply_le_measureLatticeKLDiv μ ν hG_meas
      have hG_ne_top : ennrealScalarKLDiv (μ G) (ν G) ≠ ⊤ := ne_top_of_le_ne_top hfinL hG_le_dL
      have hμK_val : @IsExtendedValuation K _ instBotK (fun x : K ↦ μ x.1.1) :=
        ⟨measure_empty, fun _ _ h ↦ measure_mono h, fun x y ↦ hμ_val.modular x.1 y.1⟩
      have hK_le_m :
          @distribLatticeKLDiv K _ instBotK
            (fun x : K ↦ μ x.1.1) (fun x : K ↦ ν x.1.1) +
          ennrealScalarKLDiv (μ G) (ν G) ≤
            distribLatticeKLDiv (fun s : L ↦ μ s.1) (fun s : L ↦ ν s.1) := by
        let _ : OrderBot K := instBotK
        have hK_le_sub :
            @distribLatticeKLDiv K _ instBotK
              (fun x : K ↦ μ x.1.1) (fun x : K ↦ ν x.1.1) ≤
              distribLatticeKLDiv (fun s : L ↦ μ s.1) (fun s : L ↦ ν s.1) -
                ennrealScalarKLDiv (μ G) (ν G) := by
          rw [distribLatticeKLDiv_def]
          refine iSup₂_le fun J hfinJ ↦ iSup_le fun hbotJ ↦ ?_
          let J_fin := neTopSublattice (fun x : K ↦ μ x.1.1) hμK_val.monotone
            hμK_val.subadditive J
          have hJ_fin_fin : Finite J_fin := neTopSublattice_finite (fun x : K ↦ μ x.1.1)
            hμK_val.monotone hμK_val.subadditive J
          have hbot_Jfin : (⊥ : K) ∈ J_fin := ⟨hbotJ, hμK_val.1 ▸ ENNReal.zero_ne_top⟩
          have htop_J : ∀ x ∈ J, μ x.1.1 = ⊤ ↔ ν x.1.1 = ⊤ := fun x _ ↦ htop_iff x.1.2
          have hrestrict := @finDistribLatticeKLDiv_restrict_ne_top K _ instBotK
            (fun x : K ↦ μ x.1.1) (fun x : K ↦ ν x.1.1) J hfinJ hbotJ hμK_val htop_J
          dsimp only at hrestrict
          rw [← hrestrict]
          exact ENNReal.le_sub_of_add_le_right hG_ne_top
            (hJ_bound J_fin hJ_fin_fin hbot_Jfin (fun _ hx ↦ hx.2)
              (fun x hx hνx ↦ hx.2 ((htop_iff x.1.2).mpr hνx)))
        exact (add_le_add_left hK_le_sub _).trans (tsub_add_cancel_of_le hG_le_dL).le
      have hle_sum :
          distribLatticeKLDiv (fun s : L ↦ μ s.1) (fun s : L ↦ ν s.1) +
            ennrealScalarKLDiv (μ G) (ν G) ≤
          distribLatticeKLDiv (fun s : L ↦ μ s.1) (fun s : L ↦ ν s.1) :=
        (congrArg (· + ennrealScalarKLDiv (μ G) (ν G)) hdivK.symm).trans_le hK_le_m
      have h1 :
          distribLatticeKLDiv (fun s : L ↦ μ s.1) (fun s : L ↦ ν s.1) +
            ennrealScalarKLDiv (μ G) (ν G) ≤
          distribLatticeKLDiv (fun s : L ↦ μ s.1) (fun s : L ↦ ν s.1) + 0 := by
        rw [add_zero]; exact hle_sum
      exact ennrealScalarKLDiv_eq_zero_iff.mp
        (nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left hfinL).mp h1))

/-- **Corollary 11 (, `RadonArXiv.tex` lines 488–501), $s$-finiteness
equivalence**: if `measureLatticeKLDiv μ ν ≠ ⊤`, then `SFinite μ ↔ SFinite ν`. -/
theorem sFinite_iff_of_measureLatticeKLDiv_ne_top {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} (hfin : measureLatticeKLDiv μ ν ≠ ⊤) :
    SFinite μ ↔ SFinite ν := by
  obtain ⟨B, hB, _, _, hBc⟩ :=
    exists_sigmaFinite_decomposition_of_measureLatticeKLDiv_ne_top hfin
  have hμ_eq : μ = μ.restrict B + μ.restrict Bᶜ := (Measure.restrict_add_restrict_compl hB).symm
  have hν_eq : ν = ν.restrict B + ν.restrict Bᶜ := (Measure.restrict_add_restrict_compl hB).symm
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · rw [hν_eq, ← hBc]; infer_instance
  · rw [hμ_eq, hBc]; infer_instance

end GeneralDistribLatticeAndSFinite

end Papers.arxiv_2601_09308
