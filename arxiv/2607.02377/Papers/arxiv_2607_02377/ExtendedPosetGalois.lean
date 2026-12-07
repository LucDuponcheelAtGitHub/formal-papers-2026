module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianhua Zheng, Yang Xu, Yidan Chen, Haibin
   Kan, Guangyue Han, "Generalized Rank Weight and Extended Generalized Poset Weight Defined For
   Codes Over Rings: A Galois Connection Approach", arXiv:2607.02377 (v4),
   https://arxiv.org/abs/2607.02377. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.QuasiFrobenius.ChainRing
public import Papers.arxiv_2607_02377.ExtendedPosetBlocks
import Mathlib.Tactic

/-!
# Extended Generalized Poset Weights and Galois Connections (`arXiv:2607.02377v4`)

Formalization of Subsections 5.1 and 5.2 of Jianhua Zheng, Yang Xu, Yidan Chen, Haibin Kan, and
Guangyue Han, *Generalized Rank Weight and Extended Generalized Poset Weight Defined For Codes Over
Rings: A Galois Connection Approach* (`arXiv:2607.02377v4`), proved under standard Lean axioms.

## Main declarations

- **Principal right-ideal chain (`Remark 5.1`)**: `chainRightIdealTuple`,
  `antitone_chainRightIdealTuple`.
- **Left-submodule EGPWs and profiles**: `egpwStepBoundLeft`, `egpwLeft`, `egppLeft`,
  `egpwLeft_singleton_top`, `deltaSubmodule_singleton_top`, `egpwLeft_eq_sInf_chains`,
  `egppLeft_eq_sSup_le`, `isIntGaloisConnection_egpwLeft`, `egppLeft_step_le`,
  `egpwLeft_add_one_le_max`, `egppLeft_zero_of_zero_eq_top`, `egpwStepBoundLeft_eq_one_of_qf`,
  `egpwLeft_strictMonoOn_of_qf`.
- **Right-submodule EGPWs and profiles**: `egpwStepBoundRight`, `egpwRight`, `egppRight`,
  `egpwRight_eq_sInf_chains`, `egppRight_eq_sSup_le`, `isIntGaloisConnection_egpwRight`,
  `egppRight_step_le`, `egpwRight_add_one_le_max`, `egppRight_zero_of_zero_eq_top`.

## Source correspondence

- **Subsection 5.1**: Definition 5.1 (`egpwLeft`, `egppLeft`), Remark 5.1
  (`hammingSupport_rightSetMul_top`, `egpwLeft_singleton_top`, `deltaSubmodule_singleton_top`,
  `chainRightIdealTuple`, `antitone_chainRightIdealTuple`), Proposition 5.1
  (`egpwLeft_eq_sInf_chains`), Proposition 5.2 (`egppLeft_eq_sSup_le`), Theorem 5.1
  (`egpwStepBoundLeft`, `isIntGaloisConnection_egpwLeft`, `egppLeft_step_le`,
  `egpwLeft_add_one_le_max`), and Remark 5.2 (`egpwStepBoundLeft_eq_one_of_qf`,
  `egpwLeft_strictMonoOn_of_qf`).
- **Subsection 5.2**: `egpwRight`, `egppRight`, `egpwStepBoundRight`, `egpwRight_eq_sInf_chains`,
  `egppRight_eq_sSup_le`, `isIntGaloisConnection_egpwRight`, `egppRight_step_le`,
  `egpwRight_add_one_le_max`, `egppRight_zero_of_zero_eq_top`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_02377

/-! ### Abstract Galois-step engine for monotone block families -/

section BlockGaloisEngine

private lemma exists_le_submodule_toNat_length_eq {K Y : Type*} [Ring K] [AddCommGroup Y]
    [Module K Y] (hY : IsFiniteLength K Y) (C : Submodule K Y) {r : ℕ}
    (hr : r ≤ (Module.length K C).toNat) :
    ∃ D : Submodule K Y, D ≤ C ∧ (Module.length K D).toNat = r := by
  obtain ⟨D₀, hD₀⟩ := Submodule.exists_submodule_toNat_length_eq
    (IsFiniteLength.of_injective hY C.injective_subtype) hr
  refine ⟨D₀.map C.subtype, Submodule.map_subtype_le C D₀, ?_⟩
  rw [← (D₀.equivMapOfInjective C.subtype C.injective_subtype).length_eq, hD₀]

private lemma sub_toNat_length_inf_le {K Y : Type*} [Ring K] [AddCommGroup Y] [Module K Y]
    (hY : IsFiniteLength K Y) (C : Submodule K Y) {D₁ D₂ : Submodule K Y} (hD : D₁ ≤ D₂) :
    ((Module.length K ↥(C ⊓ D₂)).toNat : ℤ) - ((Module.length K ↥(C ⊓ D₁)).toNat : ℤ) ≤
      ((Module.length K D₂).toNat : ℤ) - ((Module.length K D₁).toNat : ℤ) := by
  have hmod := Submodule.toNat_length_sup_add_inf hY (C ⊓ D₂) D₁
  have hsup : (C ⊓ D₂) ⊔ D₁ ≤ D₂ := sup_le inf_le_right hD
  have hle := Submodule.toNat_length_le_of_le hY hsup
  rw [inf_assoc, inf_eq_right.mpr hD] at hmod; omega

private lemma isIntGaloisConnection_congr {P Q : Set ℤ} {φ₁ φ₂ ψ₁ ψ₂ : ℤ → ℤ}
    (h : IsIntGaloisConnection P Q φ₁ ψ₁) (hφ : Set.EqOn φ₁ φ₂ P) (hψ : Set.EqOn ψ₁ ψ₂ Q) :
    IsIntGaloisConnection P Q φ₂ ψ₂ :=
  isIntGaloisConnection_iff.mpr ⟨fun _ ha ↦ hφ ha ▸ h.mapsTo_left ha,
    fun _ hb ↦ hψ hb ▸ h.mapsTo_right hb,
    fun _ ha _ hb ↦ by rw [← hφ ha, ← hψ hb]; exact h.le_iff_le ha hb⟩

private lemma telescope_step_diff_le_max {Ω : Type*} {s : ℕ} (L_val : Fin (s + 1) → ℤ)
    (topVal : ℤ) {I L : Fin (s + 1) → Set Ω} {p : Fin (s + 1)}
    (hp_card : (L p).ncard + 1 = (I p).ncard) (hother : ∀ j ≠ p, L j = I j) :
    let Φ := fun X : Fin (s + 1) → Set Ω ↦
      (∑ i : Fin s, (L_val i.succ - L_val i.castSucc) * ((X i.castSucc).ncard : ℤ)) +
        (topVal - L_val (Fin.last s)) * ((X (Fin.last s)).ncard : ℤ)
    Φ I - Φ L ≤
      (insert (topVal - L_val (Fin.last s))
        (Finset.univ.image fun i : Fin s ↦ L_val i.succ - L_val i.castSucc)).max'
        (Finset.insert_nonempty _ _) := by
  classical dsimp only
  by_cases hplast : p = Fin.last s
  · subst hplast
    have hsum_eq : (∑ i : Fin s, (L_val i.succ - L_val i.castSucc) * ((I i.castSucc).ncard : ℤ)) =
        ∑ i : Fin s, (L_val i.succ - L_val i.castSucc) * ((L i.castSucc).ncard : ℤ) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [hother i.castSucc (ne_of_lt (Fin.castSucc_lt_last i))]
    have hmem := Finset.le_max' _ _ (Finset.mem_insert_self (topVal - L_val (Fin.last s))
      (Finset.univ.image fun i : Fin s ↦ L_val i.succ - L_val i.castSucc))
    have hsub : (topVal - L_val (Fin.last s)) * ((I (Fin.last s)).ncard : ℤ) -
        (topVal - L_val (Fin.last s)) * ((L (Fin.last s)).ncard : ℤ) =
        topVal - L_val (Fin.last s) := by
      rw [← mul_sub, show ((I (Fin.last s)).ncard : ℤ) - ((L (Fin.last s)).ncard : ℤ) = 1
        by omega, mul_one]
    rw [hsum_eq]; linarith
  · have hlast_eq : L (Fin.last s) = I (Fin.last s) := hother (Fin.last s) (Ne.symm hplast)
    let i₀ : Fin s := ⟨p.1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp p.2) fun h ↦ hplast (Fin.ext h)⟩
    have hi₀ : i₀.castSucc = p := Fin.ext rfl
    have hsum_diff :
        (∑ i : Fin s, (L_val i.succ - L_val i.castSucc) * ((I i.castSucc).ncard : ℤ)) -
          (∑ i : Fin s, (L_val i.succ - L_val i.castSucc) * ((L i.castSucc).ncard : ℤ)) =
        L_val i₀.succ - L_val i₀.castSucc := by
      rw [← Finset.sum_sub_distrib, Fintype.sum_eq_single i₀]
      · rw [← mul_sub, hi₀, show ((I p).ncard : ℤ) - ((L p).ncard : ℤ) = 1 by omega, mul_one]
      · intro i hi
        rw [hother i.castSucc fun heq ↦ hi (Fin.castSucc_injective s (heq.trans hi₀.symm)),
          sub_self]
    have hmem := Finset.le_max' (insert (topVal - L_val (Fin.last s))
        (Finset.univ.image fun i : Fin s ↦ L_val i.succ - L_val i.castSucc))
      _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i₀, Finset.mem_univ i₀, rfl⟩))
    rw [hlast_eq]; linarith

private lemma sInf_submodules_eq_sInf_chains {K Ω M : Type*} [Ring K] [AddCommGroup M]
    [Module K M] [Preorder Ω] [Finite Ω] (hM : IsFiniteLength K M) {s : ℕ}
    (act : Fin (s + 1) → Set (Ω → M) → Set (Ω → M))
    (block : (Fin (s + 1) → Set Ω) → Submodule K (Ω → M))
    (hact_anti : ∀ D : Set (Ω → M), Antitone fun i ↦ act i D)
    (hact_mono : ∀ i, Monotone (act i))
    (hmem_block : ∀ {α : Ω → M} {I : Fin (s + 1) → Set Ω},
      α ∈ block I ↔ ∀ i, hammingSupport (act i {α}) ⊆ I i)
    (hact_union : ∀ (D : Submodule K (Ω → M)) (i : Fin (s + 1)) (J : Set Ω),
      (∀ α ∈ D, hammingSupport (act i {α}) ⊆ J) → hammingSupport (act i (D : Set (Ω → M))) ⊆ J)
    (C : Submodule K (Ω → M)) {r : ℤ} (hr : r ∈ Set.Icc 0 ((Module.length K C).toNat : ℤ)) :
    sInf {∑ i : Fin (s + 1), ((posetSupport (act i (D : Set (Ω → M)))).ncard : ℤ) |
        (D : Submodule K (Ω → M)) (_ : D ≤ C) (_ : ((Module.length K D).toNat : ℤ) = r)} =
      sInf {∑ i : Fin (s + 1), ((I i).ncard : ℤ) |
        (I : Fin (s + 1) → Set Ω) (_ : I ∈ posetIdealChains Ω s)
        (_ : r ≤ ((Module.length K ↥(C ⊓ block I)).toNat : ℤ))} := by
  have hPi : IsFiniteLength K (Ω → M) := isFiniteLength_fun hM
  set S₁ : Set ℤ :=
    {∑ i : Fin (s + 1), ((posetSupport (act i (D : Set (Ω → M)))).ncard : ℤ) |
      (D : Submodule K (Ω → M)) (_ : D ≤ C) (_ : ((Module.length K D).toNat : ℤ) = r)}
  set S₂ : Set ℤ :=
    {∑ i : Fin (s + 1), ((I i).ncard : ℤ) |
      (I : Fin (s + 1) → Set Ω) (_ : I ∈ posetIdealChains Ω s)
      (_ : r ≤ ((Module.length K ↥(C ⊓ block I)).toNat : ℤ))}
  have hbdd₁ : BddBelow S₁ := ⟨0, by rintro _ ⟨D, -, -, rfl⟩; positivity⟩
  have hbdd₂ : BddBelow S₂ := ⟨0, by rintro _ ⟨I, -, -, rfl⟩; positivity⟩
  obtain ⟨r₀, rfl⟩ := Int.eq_ofNat_of_zero_le hr.1
  obtain ⟨D₀, hD₀C, hD₀len⟩ := exists_le_submodule_toNat_length_eq hPi C (Nat.cast_le.mp hr.2)
  have hfwd : ∀ D : Submodule K (Ω → M), D ≤ C → ((Module.length K D).toNat : ℤ) = (r₀ : ℤ) →
      ∑ i : Fin (s + 1), ((posetSupport (act i (D : Set (Ω → M)))).ncard : ℤ) ∈ S₂ := by
    intro D hDC hDlen
    let L : Fin (s + 1) → Set Ω := fun i ↦ posetSupport (act i (D : Set (Ω → M)))
    have hD_le : D ≤ C ⊓ block L := le_inf hDC fun α hα ↦ hmem_block.mpr fun i ↦
      ((hammingSupport_mono (hact_mono i (Set.singleton_subset_iff.mpr hα))).trans
        (subset_posetIdealClosure _)).trans_eq (posetSupport_def _).symm
    exact ⟨L, mem_posetIdealChains.mpr ⟨fun _ ↦ isPosetIdeal_posetSupport _, fun _ _ hij ↦
        posetSupport_mono (hact_anti D hij)⟩,
      by rw [← hDlen]; exact Nat.cast_le.mpr (Submodule.toNat_length_le_of_le hPi hD_le), rfl⟩
  refine le_antisymm ?_ (le_csInf ⟨_, D₀, hD₀C, by exact_mod_cast hD₀len, rfl⟩ ?_)
  · refine le_csInf ⟨_, hfwd D₀ hD₀C (by exact_mod_cast hD₀len)⟩ ?_
    rintro _ ⟨I, hI, hrI, rfl⟩
    obtain ⟨D, hDI, hDlen⟩ :=
      exists_le_submodule_toNat_length_eq hPi (C ⊓ block I) (Nat.cast_le.mp hrI)
    have hsum_le : ∑ i : Fin (s + 1), ((posetSupport (act i (D : Set (Ω → M)))).ncard : ℤ) ≤
        ∑ i : Fin (s + 1), ((I i).ncard : ℤ) := by
      refine Finset.sum_le_sum fun i _ ↦ Nat.cast_le.mpr (Set.ncard_le_ncard ?_ (Set.toFinite _))
      rw [posetSupport_def, posetIdealClosure_le_iff ((mem_posetIdealChains.mp hI).1 i)]
      exact hact_union D i (I i) fun α hα ↦ hmem_block.mp (hDI.trans inf_le_right hα) i
    exact (csInf_le hbdd₁ ⟨D, hDI.trans inf_le_left, by exact_mod_cast hDlen, rfl⟩).trans hsum_le
  · rintro _ ⟨D, hDC, hDlen, rfl⟩; exact csInf_le hbdd₂ (hfwd D hDC hDlen)

private lemma sSup_inf_block_eq_sSup_le {K Ω M : Type*} [Ring K] [AddCommGroup M] [Module K M]
    [PartialOrder Ω] [Fintype Ω] (hM : IsFiniteLength K M) {s : ℕ}
    (block : (Fin (s + 1) → Set Ω) → Submodule K (Ω → M))
    (hmono : ∀ {L I : Fin (s + 1) → Set Ω}, (∀ i, L i ⊆ I i) → block L ≤ block I)
    (C : Submodule K (Ω → M)) {l : ℤ}
    (hl : l ∈ Set.Icc 0 (((s + 1) * Fintype.card Ω : ℕ) : ℤ)) :
    sSup {((Module.length K ↥(C ⊓ block I)).toNat : ℤ) |
        (I : Fin (s + 1) → Set Ω) (_ : I ∈ posetIdealChains Ω s)
        (_ : ∑ i : Fin (s + 1), ((I i).ncard : ℤ) = l)} =
      sSup {((Module.length K ↥(C ⊓ block I)).toNat : ℤ) |
        (I : Fin (s + 1) → Set Ω) (_ : I ∈ posetIdealChains Ω s)
        (_ : ∑ i : Fin (s + 1), ((I i).ncard : ℤ) ≤ l)} := by
  have hPi : IsFiniteLength K (Ω → M) := isFiniteLength_fun hM
  have hbdd_eq : BddAbove {((Module.length K ↥(C ⊓ block I)).toNat : ℤ) |
      (I : Fin (s + 1) → Set Ω) (_ : I ∈ posetIdealChains Ω s)
      (_ : ∑ i : Fin (s + 1), ((I i).ncard : ℤ) = l)} := ⟨((Module.length K C).toNat : ℤ),
    by rintro _ ⟨I, -, -, rfl⟩
       exact Nat.cast_le.mpr (Submodule.toNat_length_le_of_le hPi inf_le_left)⟩
  have hbdd_le : BddAbove {((Module.length K ↥(C ⊓ block I)).toNat : ℤ) |
      (I : Fin (s + 1) → Set Ω) (_ : I ∈ posetIdealChains Ω s)
      (_ : ∑ i : Fin (s + 1), ((I i).ncard : ℤ) ≤ l)} := ⟨((Module.length K C).toNat : ℤ),
    by rintro _ ⟨I, -, -, rfl⟩
       exact Nat.cast_le.mpr (Submodule.toNat_length_le_of_le hPi inf_le_left)⟩
  obtain ⟨l₀, rfl⟩ := Int.eq_ofNat_of_zero_le hl.1
  obtain ⟨I₀, hI₀, -, hI₀_sum⟩ := exists_posetIdealChain_superset_sum_ncard_eq
    (const_empty_mem_posetIdealChains Ω s) (by simp) (Nat.cast_le.mp hl.2)
  have hI₀_eq : ∑ i : Fin (s + 1), ((I₀ i).ncard : ℤ) = (l₀ : ℤ) := by exact_mod_cast hI₀_sum
  refine le_antisymm (csSup_le ⟨_, I₀, hI₀, hI₀_eq, rfl⟩ ?_)
    (csSup_le ⟨_, I₀, hI₀, hI₀_eq.le, rfl⟩ ?_)
  · rintro _ ⟨I, hI, hsum, rfl⟩; exact le_csSup hbdd_le ⟨I, hI, hsum.le, rfl⟩
  · rintro _ ⟨L, hL, hsum, rfl⟩
    obtain ⟨I, hI, hLI, hI_sum⟩ := exists_posetIdealChain_superset_sum_ncard_eq hL
      (by exact_mod_cast hsum) (Nat.cast_le.mp hl.2)
    have hle : ((Module.length K ↥(C ⊓ block L)).toNat : ℤ) ≤
        ((Module.length K ↥(C ⊓ block I)).toNat : ℤ) :=
      Nat.cast_le.mpr (Submodule.toNat_length_le_of_le hPi (inf_le_inf_left C (hmono hLI)))
    exact hle.trans (le_csSup hbdd_eq ⟨I, hI, by exact_mod_cast hI_sum, rfl⟩)

private lemma isIntGaloisConnection_of_block {K Ω M : Type*} [Ring K] [AddCommGroup M]
    [Module K M] [PartialOrder Ω] [Fintype Ω] (hM : IsFiniteLength K M) {s : ℕ}
    (block : (Fin (s + 1) → Set Ω) → Submodule K (Ω → M))
    (huniv : block (fun _ ↦ Set.univ) = ⊤) (C : Submodule K (Ω → M)) {φ ψ : ℤ → ℤ}
    (hφ : ∀ r ∈ Set.Icc 0 ((Module.length K C).toNat : ℤ), φ r =
      sInf {∑ i : Fin (s + 1), ((I i).ncard : ℤ) |
        (I : Fin (s + 1) → Set Ω) (_ : I ∈ posetIdealChains Ω s)
        (_ : r ≤ ((Module.length K ↥(C ⊓ block I)).toNat : ℤ))})
    (hψ : ∀ l ∈ Set.Icc 0 (((s + 1) * Fintype.card Ω : ℕ) : ℤ), ψ l =
      sSup {((Module.length K ↥(C ⊓ block I)).toNat : ℤ) |
        (I : Fin (s + 1) → Set Ω) (_ : I ∈ posetIdealChains Ω s)
        (_ : ∑ i : Fin (s + 1), ((I i).ncard : ℤ) ≤ l)}) :
    IsIntGaloisConnection
      (Set.Icc 0 ((Module.length K C).toNat : ℤ))
      (Set.Icc 0 (((s + 1) * Fintype.card Ω : ℕ) : ℤ)) φ ψ := by
  have hPi : IsFiniteLength K (Ω → M) := isFiniteLength_fun hM
  let P : Finset ℤ := Finset.Icc 0 ((Module.length K C).toNat : ℤ)
  let Q : Finset ℤ := Finset.Icc 0 (((s + 1) * Fintype.card Ω : ℕ) : ℤ)
  have hP : P.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.cast_nonneg _⟩⟩
  have hQ : Q.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.cast_nonneg _⟩⟩
  let f : ↥(posetIdealChains Ω s) → ℤ := fun I ↦ ((Module.length K ↥(C ⊓ block I.1)).toNat : ℤ)
  let g : ↥(posetIdealChains Ω s) → ℤ := fun I ↦ ∑ i : Fin (s + 1), ((I.1 i).ncard : ℤ)
  have hmax : P.max' hP ∈ Set.range f := by
    have hPmax : P.max' hP = ((Module.length K C).toNat : ℤ) :=
      le_antisymm (Finset.max'_le P _ _ fun x hx ↦ (Finset.mem_Icc.mp hx).2)
        (Finset.le_max' P _ (Finset.mem_Icc.mpr ⟨Nat.cast_nonneg _, le_rfl⟩))
    refine ⟨⟨fun _ ↦ Set.univ, const_univ_mem_posetIdealChains Ω s⟩, ?_⟩
    dsimp only [f]; rw [huniv, inf_top_eq, hPmax]
  have hmin : Q.min' hQ ∈ Set.range g := by
    have hQmin : Q.min' hQ = 0 :=
      le_antisymm (Finset.min'_le Q _ (Finset.mem_Icc.mpr ⟨le_rfl, Nat.cast_nonneg _⟩))
        (Finset.le_min' Q _ _ fun x hx ↦ (Finset.mem_Icc.mp hx).1)
    refine ⟨⟨fun _ ↦ ∅, const_empty_mem_posetIdealChains Ω s⟩, ?_⟩; simp [g, hQmin]
  have hgal := isIntGaloisConnection_galoisOfMaps P Q f g hP hQ
    (fun _ ↦ Finset.mem_Icc.mpr
      ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (Submodule.toNat_length_le_of_le hPi inf_le_left)⟩)
    (fun u ↦ Finset.mem_Icc.mpr
      ⟨by positivity, by dsimp only [g]; exact_mod_cast sum_ncard_le_mul_card u.1⟩)
    hmax hmin
  rw [Finset.coe_Icc, Finset.coe_Icc] at hgal
  refine isIntGaloisConnection_congr hgal (fun r hr ↦ ?_) (fun l hl ↦ ?_)
  · rw [hφ r hr, galoisLeftOfMaps_apply]; congr 1; ext x
    simp only [Set.mem_ofPred_eq, Subtype.exists, f, g, mem_posetIdealChains]
  · rw [hψ l hl, galoisRightOfMaps_apply]; congr 1; ext x
    simp only [Set.mem_ofPred_eq, Subtype.exists, f, g, mem_posetIdealChains]

private lemma sSup_inf_block_step_le {K Ω M : Type*} [Ring K] [AddCommGroup M] [Module K M]
    [PartialOrder Ω] [Fintype Ω] (hM : IsFiniteLength K M) {s : ℕ}
    (block : (Fin (s + 1) → Set Ω) → Submodule K (Ω → M))
    (hmono : ∀ {L I : Fin (s + 1) → Set Ω}, (∀ i, L i ⊆ I i) → block L ≤ block I) (v : ℤ)
    (hstep_v : ∀ {I L : Fin (s + 1) → Set Ω} {p : Fin (s + 1)},
      I ∈ posetIdealChains Ω s → L ∈ posetIdealChains Ω s →
      (L p).ncard + 1 = (I p).ncard → (∀ j ≠ p, L j = I j) →
      ((Module.length K ↥(block I)).toNat : ℤ) - ((Module.length K ↥(block L)).toNat : ℤ) ≤ v)
    (C : Submodule K (Ω → M)) {l : ℤ}
    (hl : l ∈ Set.Icc 1 (((s + 1) * Fintype.card Ω : ℕ) : ℤ)) :
    sSup {((Module.length K ↥(C ⊓ block I)).toNat : ℤ) |
        (I : Fin (s + 1) → Set Ω) (_ : I ∈ posetIdealChains Ω s)
        (_ : ∑ i : Fin (s + 1), ((I i).ncard : ℤ) = l)} -
      sSup {((Module.length K ↥(C ⊓ block L)).toNat : ℤ) |
        (L : Fin (s + 1) → Set Ω) (_ : L ∈ posetIdealChains Ω s)
        (_ : ∑ i : Fin (s + 1), ((L i).ncard : ℤ) = l - 1)} ≤ v := by
  have hPi : IsFiniteLength K (Ω → M) := isFiniteLength_fun hM
  obtain ⟨l₀, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ l by linarith [hl.1])
  set S_l : Set ℤ := {((Module.length K ↥(C ⊓ block I)).toNat : ℤ) |
      (I : Fin (s + 1) → Set Ω) (_ : I ∈ posetIdealChains Ω s)
      (_ : ∑ i : Fin (s + 1), ((I i).ncard : ℤ) = (l₀ : ℤ))}
  have hbdd_l : BddAbove S_l := ⟨((Module.length K C).toNat : ℤ),
    by rintro _ ⟨I, -, -, rfl⟩
       exact Nat.cast_le.mpr (Submodule.toNat_length_le_of_le hPi inf_le_left)⟩
  have hbdd_pred : BddAbove {((Module.length K ↥(C ⊓ block L)).toNat : ℤ) |
      (L : Fin (s + 1) → Set Ω) (_ : L ∈ posetIdealChains Ω s)
      (_ : ∑ i : Fin (s + 1), ((L i).ncard : ℤ) = (l₀ : ℤ) - 1)} :=
    ⟨((Module.length K C).toNat : ℤ),
      by rintro _ ⟨L, -, -, rfl⟩
         exact Nat.cast_le.mpr (Submodule.toNat_length_le_of_le hPi inf_le_left)⟩
  obtain ⟨I₀, hI₀, -, hI₀_sum⟩ := exists_posetIdealChain_superset_sum_ncard_eq
    (const_empty_mem_posetIdealChains Ω s) (by simp) (Nat.cast_le.mp hl.2)
  have hne_l : S_l.Nonempty := ⟨_, I₀, hI₀, by exact_mod_cast hI₀_sum, rfl⟩
  obtain ⟨I, hI, hI_sum, hI_eq⟩ := Int.csSup_mem hne_l hbdd_l
  obtain ⟨L, hL, p, hLI, hp_card, hother⟩ := exists_posetIdealChain_subset_unique_pred hI
    (by exact_mod_cast (show (1 : ℤ) ≤ ∑ i : Fin (s + 1), ((I i).ncard : ℤ) by linarith [hl.1]))
  have hL_sum : ∑ i : Fin (s + 1), ((L i).ncard : ℤ) = (l₀ : ℤ) - 1 := by
    have hdiff : ∑ i : Fin (s + 1), ((I i).ncard : ℤ) -
        ∑ i : Fin (s + 1), ((L i).ncard : ℤ) = 1 := by
      rw [← Finset.sum_sub_distrib, Fintype.sum_eq_single p]
      · omega
      · intro i hip; rw [hother i hip, sub_self]
    linarith
  have hpred := le_csSup hbdd_pred ⟨L, hL, hL_sum, rfl⟩
  have hinf := sub_toNat_length_inf_le hPi C (hmono hLI)
  have hst := hstep_v hI hL hp_card hother
  linarith

end BlockGaloisEngine

/-! ### Extended generalized poset weights and profiles for left $R$-submodules -/

/-- Principal right-ideal power chain $B_i = \theta^i R$ generated by powers of $\theta \in R$. -/
def chainRightIdealTuple {R : Type*} [Semiring R] (θ : R) (s : ℕ) (i : Fin (s + 1)) :
    Submodule Rᵐᵒᵖ R :=
  Submodule.span Rᵐᵒᵖ {θ ^ (i : ℕ)}

@[simp] theorem chainRightIdealTuple_apply {R : Type*} [Semiring R] (θ : R) (s : ℕ)
    (i : Fin (s + 1)) :
    chainRightIdealTuple θ s i = Submodule.span Rᵐᵒᵖ {θ ^ (i : ℕ)} := by rfl

theorem chainRightIdealTuple_zero {R : Type*} [Semiring R] (θ : R) (s : ℕ) :
    chainRightIdealTuple θ s 0 = ⊤ := by
  rw [chainRightIdealTuple_apply, Fin.val_zero, pow_zero]
  refine top_unique fun x _ ↦ ?_
  simpa using Submodule.smul_mem (Submodule.span Rᵐᵒᵖ {(1 : R)}) (MulOpposite.op x)
    (Submodule.subset_span rfl)

/-- The principal right-ideal power tuple $i \mapsto \theta^i R$ is antitone on `Fin (s + 1)`. -/
theorem antitone_chainRightIdealTuple {R : Type*} [Semiring R] (θ : R) (s : ℕ) :
    Antitone (chainRightIdealTuple θ s) := by
  intro i j hij
  rw [chainRightIdealTuple_apply, chainRightIdealTuple_apply, Submodule.span_singleton_le_iff_mem]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hij)
  rw [hd, pow_add]
  have hmem := Submodule.smul_mem (Submodule.span Rᵐᵒᵖ {θ ^ (i : ℕ)}) (MulOpposite.op (θ ^ d))
    (Submodule.subset_span rfl)
  rwa [MulOpposite.smul_eq_mul_unop] at hmem

/-- Maximum single-coordinate step bound
$v = \max(\{\mathrm{len}_R({}^{\ddag}B_{i + 1}) - \mathrm{len}_R({}^{\ddag}B_i) \mid i\} \cup
\{\mathrm{len}_R(M) - \mathrm{len}_R({}^{\ddag}B_s)\})$ for left $R$-submodule profiles. -/
noncomputable def egpwStepBoundLeft (R M : Type*) {S : Type*} {s : ℕ}
    [Ring R] [Ring S] [AddCommGroup M] [Module R M] [Module Sᵐᵒᵖ M] [SMulCommClass R Sᵐᵒᵖ M]
    (B : Fin (s + 1) → Submodule Sᵐᵒᵖ S) : ℤ :=
  (insert (((Module.length R M).toNat : ℤ) -
      ((Module.length R ↥(bimodLeftAnn R (M := M) (B (Fin.last s) : Set S))).toNat : ℤ))
    (Finset.univ.image fun i : Fin s ↦
      ((Module.length R ↥(bimodLeftAnn R (M := M) (B i.succ : Set S))).toNat : ℤ) -
        ((Module.length R ↥(bimodLeftAnn R (M := M) (B i.castSucc : Set S))).toNat : ℤ))).max'
    (Finset.insert_nonempty _ _)

section RightSetMulSupport

variable {S Ω M : Type*} [Ring S] [AddCommGroup M] [Module Sᵐᵒᵖ M]

/-- Right multiplication by `Set.univ` preserves Hamming support. -/
@[simp] theorem hammingSupport_rightSetMul_univ (D : Set (Ω → M)) :
    hammingSupport (rightSetMul D (Set.univ : Set S)) = hammingSupport D := by
  ext t; rw [mem_hammingSupport_rightSetMul, mem_hammingSupport]
  exact ⟨fun ⟨α, hα, b, _, hne⟩ ↦ ⟨α, hα, fun h0 ↦ hne (by rw [h0, smul_zero])⟩,
    fun ⟨α, hα, hne⟩ ↦ ⟨α, hα, 1, Set.mem_univ _, by simpa using hne⟩⟩

/-- Right multiplication by the unit right ideal $\top$ preserves Hamming support. -/
theorem hammingSupport_rightSetMul_top (D : Set (Ω → M)) :
    hammingSupport (rightSetMul D ((⊤ : Submodule Sᵐᵒᵖ S) : Set S)) = hammingSupport D := by simp

/-- Right multiplication by `Set.univ` preserves poset support. -/
@[simp] theorem posetSupport_rightSetMul_univ [Preorder Ω] (D : Set (Ω → M)) :
    posetSupport (rightSetMul D (Set.univ : Set S)) = posetSupport D := by
  rw [posetSupport_def, hammingSupport_rightSetMul_univ, ← posetSupport_def]

end RightSetMulSupport

section LeftEGPWDefs

variable {R S Ω M : Type*} [Ring R] [Ring S] [AddCommGroup M] [Module R M] [Module Sᵐᵒᵖ M]

/-- The $r$-th extended generalized $\mathbf{P}$-weight $\varphi(r)$ of a left $R$-submodule
$C \le_R M^{\Omega}$ with respect to a right-ideal tuple $(B_0, \dots, B_s)$. -/
noncomputable def egpwLeft {s : ℕ} [Preorder Ω]
    (B : Fin (s + 1) → Submodule Sᵐᵒᵖ S) (C : Submodule R (Ω → M)) (r : ℤ) : ℤ :=
  sInf {∑ i : Fin (s + 1),
      ((posetSupport (rightSetMul (D : Set (Ω → M)) (B i : Set S))).ncard : ℤ) |
    (D : Submodule R (Ω → M)) (_ : D ≤ C) (_ : ((Module.length R D).toNat : ℤ) = r)}

theorem egpwLeft_apply {s : ℕ} [Preorder Ω]
    (B : Fin (s + 1) → Submodule Sᵐᵒᵖ S) (C : Submodule R (Ω → M)) (r : ℤ) :
    egpwLeft B C r =
      sInf {∑ i : Fin (s + 1),
          ((posetSupport (rightSetMul (D : Set (Ω → M)) (B i : Set S))).ncard : ℤ) |
        (D : Submodule R (Ω → M)) (_ : D ≤ C) (_ : ((Module.length R D).toNat : ℤ) = r)} := by rfl

/-- When $s = 0$ and $B_0 = \top$, `egpwLeft ![⊤] C r` recovers the generalized poset weight of
$C$. -/
theorem egpwLeft_singleton_top [Preorder Ω] (C : Submodule R (Ω → M)) (r : ℤ) :
    egpwLeft (![(⊤ : Submodule Sᵐᵒᵖ S)] : Fin 1 → Submodule Sᵐᵒᵖ S) C r =
      sInf {((posetSupport (D : Set (Ω → M))).ncard : ℤ) |
        (D : Submodule R (Ω → M)) (_ : D ≤ C) (_ : ((Module.length R D).toNat : ℤ) = r)} := by
  rw [egpwLeft_apply]; congr 1; ext; simp

end LeftEGPWDefs

section LeftEGPW

variable {R S Ω M : Type*} [Ring R] [Ring S] [AddCommGroup M]
  [Module R M] [Module Sᵐᵒᵖ M] [SMulCommClass R Sᵐᵒᵖ M]

/-- The $l$-th extended $\mathbf{P}$-profile $\psi(l)$ of a left $R$-submodule
$C \le_R M^{\Omega}$ with respect to a right-ideal tuple $(B_0, \dots, B_s)$. -/
noncomputable def egppLeft {s : ℕ} [Preorder Ω]
    (B : Fin (s + 1) → Submodule Sᵐᵒᵖ S) (C : Submodule R (Ω → M)) (l : ℤ) : ℤ :=
  sSup {((Module.length R ↥(C ⊓ deltaSubmodule R B I)).toNat : ℤ) |
    (I : Fin (s + 1) → Set Ω) (_ : I ∈ posetIdealChains Ω s)
    (_ : ∑ i : Fin (s + 1), ((I i).ncard : ℤ) = l)}

theorem egppLeft_apply {s : ℕ} [Preorder Ω]
    (B : Fin (s + 1) → Submodule Sᵐᵒᵖ S) (C : Submodule R (Ω → M)) (l : ℤ) :
    egppLeft B C l =
      sSup {((Module.length R ↥(C ⊓ deltaSubmodule R B I)).toNat : ℤ) |
        (I : Fin (s + 1) → Set Ω) (_ : I ∈ posetIdealChains Ω s)
        (_ : ∑ i : Fin (s + 1), ((I i).ncard : ℤ) = l)} := by rfl

/-- When $s = 0$, $B_0 = \top$, and $I_0$ is a poset ideal, $\delta_{(\top)}(I_0)$ consists of
all codewords whose poset support lies in $I_0$. -/
theorem deltaSubmodule_singleton_top [Preorder Ω] {I : Fin 1 → Set Ω}
    (hI : IsPosetIdeal (I 0)) :
    (deltaSubmodule R (M := M) (![(⊤ : Submodule Sᵐᵒᵖ S)] : Fin 1 → Submodule Sᵐᵒᵖ S) I :
      Set (Ω → M)) = {α : Ω → M | posetSupport ({α} : Set (Ω → M)) ⊆ I 0} := by
  ext α; simp [Fin.forall_fin_one, posetSupport_def, posetIdealClosure_le_iff hI]

/-- Alternative characterization of the extended generalized poset weight $\varphi(r)$ over
antitone chains of poset ideals. -/
theorem egpwLeft_eq_sInf_chains [Preorder Ω] [Finite Ω] (hMR : IsFiniteLength R M) {s : ℕ}
    {B : Fin (s + 1) → Submodule Sᵐᵒᵖ S} (hB : Antitone B) (C : Submodule R (Ω → M))
    {r : ℤ} (hr : r ∈ Set.Icc 0 ((Module.length R C).toNat : ℤ)) :
    egpwLeft B C r =
      sInf {∑ i : Fin (s + 1), ((I i).ncard : ℤ) |
        (I : Fin (s + 1) → Set Ω) (_ : I ∈ posetIdealChains Ω s)
        (_ : r ≤ ((Module.length R ↥(C ⊓ deltaSubmodule R B I)).toNat : ℤ))} :=
  sInf_submodules_eq_sInf_chains hMR (fun i D ↦ rightSetMul D (B i : Set S))
    (deltaSubmodule R B) (fun _ _ _ hij ↦ rightSetMul_mono Set.Subset.rfl (hB hij))
    (fun _ _ _ hD ↦ rightSetMul_mono hD Set.Subset.rfl) mem_deltaSubmodule
    (fun _ _ _ h _ ht ↦
      let ⟨α, hα, b, hb, hne⟩ := mem_hammingSupport_rightSetMul.mp ht
      h α hα (mem_hammingSupport_rightSetMul.mpr ⟨α, rfl, b, hb, hne⟩)) C hr

/-- Alternative characterization of the extended poset profile $\psi(l)$ via inequality
constraints $\sum_i |I_i| \le l$. -/
theorem egppLeft_eq_sSup_le [PartialOrder Ω] [Fintype Ω] (hMR : IsFiniteLength R M) {s : ℕ}
    (B : Fin (s + 1) → Submodule Sᵐᵒᵖ S) (C : Submodule R (Ω → M))
    {l : ℤ} (hl : l ∈ Set.Icc 0 (((s + 1) * Fintype.card Ω : ℕ) : ℤ)) :
    egppLeft B C l =
      sSup {((Module.length R ↥(C ⊓ deltaSubmodule R B I)).toNat : ℤ) |
        (I : Fin (s + 1) → Set Ω) (_ : I ∈ posetIdealChains Ω s)
        (_ : ∑ i : Fin (s + 1), ((I i).ncard : ℤ) ≤ l)} :=
  sSup_inf_block_eq_sSup_le hMR (deltaSubmodule R B) (fun h ↦ deltaSubmodule_mono_sets B h) C hl

theorem egpwStepBoundLeft_def {s : ℕ} (B : Fin (s + 1) → Submodule Sᵐᵒᵖ S) :
    egpwStepBoundLeft R M B =
      (insert (((Module.length R M).toNat : ℤ) -
          ((Module.length R ↥(bimodLeftAnn R (M := M) (B (Fin.last s) : Set S))).toNat : ℤ))
        (Finset.univ.image fun i : Fin s ↦
          ((Module.length R ↥(bimodLeftAnn R (M := M) (B i.succ : Set S))).toNat : ℤ) -
            ((Module.length R ↥(bimodLeftAnn R (M := M) (B i.castSucc : Set S))).toNat : ℤ))).max'
        (Finset.insert_nonempty _ _) := by rfl

/-- Nonnegativity of `egpwStepBoundLeft R M B` when $M$ has finite left composition length. -/
theorem egpwStepBoundLeft_nonneg (hMR : IsFiniteLength R M) {s : ℕ}
    (B : Fin (s + 1) → Submodule Sᵐᵒᵖ S) : 0 ≤ egpwStepBoundLeft R M B := by
  have hle := Submodule.toNat_length_le hMR (bimodLeftAnn R (M := M) (B (Fin.last s) : Set S))
  have hmem := Finset.le_max' (insert (((Module.length R M).toNat : ℤ) -
      ((Module.length R ↥(bimodLeftAnn R (M := M) (B (Fin.last s) : Set S))).toNat : ℤ))
    (Finset.univ.image fun i : Fin s ↦
      ((Module.length R ↥(bimodLeftAnn R (M := M) (B i.succ : Set S))).toNat : ℤ) -
        ((Module.length R ↥(bimodLeftAnn R (M := M) (B i.castSucc : Set S))).toNat : ℤ)))
    _ (Finset.mem_insert_self _ _)
  rw [egpwStepBoundLeft_def]; omega

/-- The extended generalized poset weight $\varphi$ and profile $\psi$ form a Galois connection
between $[0, k]$ and $[0, (s + 1) n]$. -/
theorem isIntGaloisConnection_egpwLeft [PartialOrder Ω] [Fintype Ω] (hMR : IsFiniteLength R M)
    {s : ℕ} {B : Fin (s + 1) → Submodule Sᵐᵒᵖ S} (hB : Antitone B)
    (C : Submodule R (Ω → M)) :
    IsIntGaloisConnection
      (Set.Icc 0 ((Module.length R C).toNat : ℤ))
      (Set.Icc 0 (((s + 1) * Fintype.card Ω : ℕ) : ℤ))
      (egpwLeft B C) (egppLeft B C) :=
  isIntGaloisConnection_of_block hMR (deltaSubmodule R B) (deltaSubmodule_univ B) C
    (fun _ hr ↦ egpwLeft_eq_sInf_chains hMR hB C hr)
    (fun _ hl ↦ egppLeft_eq_sSup_le hMR B C hl)

/-- Profile step bound $\psi(l) - \psi(l - 1) \le v$ for all $l \in [1, (s + 1) n]$. -/
theorem egppLeft_step_le [PartialOrder Ω] [Fintype Ω] (hMR : IsFiniteLength R M) {s : ℕ}
    {B : Fin (s + 1) → Submodule Sᵐᵒᵖ S} (hB : Antitone B) (C : Submodule R (Ω → M))
    {l : ℤ} (hl : l ∈ Set.Icc 1 (((s + 1) * Fintype.card Ω : ℕ) : ℤ)) :
    egppLeft B C l - egppLeft B C (l - 1) ≤ egpwStepBoundLeft R M B := by
  refine sSup_inf_block_step_le hMR (deltaSubmodule R B) (fun h ↦ deltaSubmodule_mono_sets B h)
    (egpwStepBoundLeft R M B) (fun hI hL hp_card hother ↦ ?_) C hl
  rw [toNat_length_deltaSubmodule hMR (mem_posetIdealChains.mp hI).2 hB,
    toNat_length_deltaSubmodule hMR (mem_posetIdealChains.mp hL).2 hB, egpwStepBoundLeft_def]
  have hstep := telescope_step_diff_le_max
    (fun j ↦ ((Module.length R ↥(bimodLeftAnn R (M := M) (B j : Set S))).toNat : ℤ))
    ((Module.length R M).toNat : ℤ) hp_card hother
  dsimp only at hstep; linarith

/-- Lower step inequality $\varphi(r) + 1 \le \max\{\varphi(r + v), 1\}$ for all
$r \in [0, k - v]$. -/
theorem egpwLeft_add_one_le_max [PartialOrder Ω] [Finite Ω] (hMR : IsFiniteLength R M) {s : ℕ}
    {B : Fin (s + 1) → Submodule Sᵐᵒᵖ S} (hB : Antitone B) (C : Submodule R (Ω → M))
    {r : ℤ} (hr : r ∈ Set.Icc 0 (((Module.length R C).toNat : ℤ) - egpwStepBoundLeft R M B)) :
    egpwLeft B C r + 1 ≤ max (egpwLeft B C (r + egpwStepBoundLeft R M B)) 1 := by
  let _ : Fintype Ω := Fintype.ofFinite Ω
  exact ((isIntGaloisConnection_egpwLeft hMR hB C).step_bound_iff_lower_step
    (egpwStepBoundLeft_nonneg hMR B)).mp (fun _ hl ↦ egppLeft_step_le hMR hB C hl) r hr

/-- When $B_0 = \top$ and $B$ is antitone, the zero-th extended poset profile vanishes:
$\psi(0) = 0$. -/
theorem egppLeft_zero_of_zero_eq_top [Preorder Ω] [Finite Ω] {s : ℕ}
    {B : Fin (s + 1) → Submodule Sᵐᵒᵖ S} (hB0 : B 0 = ⊤) (hB : Antitone B)
    (C : Submodule R (Ω → M)) : egppLeft B C 0 = 0 := by
  rw [egppLeft_apply]
  have hbot : deltaSubmodule R (M := M) B (fun _ ↦ (∅ : Set Ω)) = ⊥ := by
    rw [deltaSubmodule_eq_pi hB]
    ext α; simp only [Submodule.mem_pi, Set.mem_univ, forall_const, Submodule.mem_bot, funext_iff,
      Pi.zero_apply]
    exact forall_congr' fun t ↦ by
      rw [deltaFiber_of_notMem_zero B (Set.notMem_empty t), hB0, bimodLeftAnn_top,
        Submodule.mem_bot]
  have hset : {((Module.length R ↥(C ⊓ deltaSubmodule R B I)).toNat : ℤ) |
      (I : Fin (s + 1) → Set Ω) (_ : I ∈ posetIdealChains Ω s)
      (_ : ∑ i : Fin (s + 1), ((I i).ncard : ℤ) = 0)} = {0} := by
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨fun _ ↦ ∅,
      const_empty_mem_posetIdealChains Ω s, by simp, by rw [hbot, inf_bot_eq]; simp⟩, ?_⟩
    rintro _ ⟨I, -, hsum, rfl⟩
    have hI_empty : I = fun _ ↦ (∅ : Set Ω) :=
      funext fun i ↦ (Set.ncard_eq_zero (Set.toFinite _)).mp (by
        have hle := Finset.single_le_sum (f := fun j : Fin (s + 1) ↦ ((I j).ncard : ℤ))
          (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i)
        omega)
    rw [hI_empty, hbot, inf_bot_eq]; simp
  rw [hset, csSup_singleton]

end LeftEGPW

/-- When $R$ is quasi-Frobenius with $\mathrm{len}(R) = s + 1$ and $\mathrm{len}_R(B_i) =
\mathrm{len}(R) - i$, the step bound of `egpwLeft` on $M = R$ equals $1$. -/
theorem egpwStepBoundLeft_eq_one_of_qf {R : Type*} [Ring R] [Ring.IsQuasiFrobenius R] {s : ℕ}
    {B : Fin (s + 1) → Submodule Rᵐᵒᵖ R} (hlenR : (Module.length R R).toNat = s + 1)
    (hlenB : ∀ i : Fin (s + 1),
      (Module.length Rᵐᵒᵖ (B i)).toNat = (Module.length R R).toNat - i.1) :
    egpwStepBoundLeft R R B = 1 := by
  let _ : IsArtinianRing R := Ring.IsQuasiFrobenius.isArtinianRing
  let _ : IsArtinianRing Rᵐᵒᵖ := Ring.IsQuasiFrobenius.isArtinianRing_op
  have hfinL : IsFiniteLength R R := (isArtinianRing_iff_isFiniteLength R).mp inferInstance
  have hfinR : IsFiniteLength Rᵐᵒᵖ R := (MulOpposite.opLinearEquiv Rᵐᵒᵖ).symm.isFiniteLength
    ((isArtinianRing_iff_isFiniteLength Rᵐᵒᵖ).mp inferInstance)
  have hnd := Ring.isNondegeneratePairing_mulPairing R
  have hann_eq : ∀ i : Fin (s + 1),
      (Module.length R ↥(bimodLeftAnn R (M := R) (B i : Set R))).toNat = i.1 := fun i ↦ by
    have hsub : bimodLeftAnn R (M := R) (B i : Set R) = Ring.leftAnnihilator (B i : Set R) := by
      ext u; simp [MulOpposite.smul_eq_mul_unop]
    rw [hsub, ← Ring.leftOrthogonal_mulPairing (Ring.isBilinearPairing_mulPairing R),
      Ring.toNat_length_leftOrthogonal hnd hfinL hfinR,
      ← Module.toNat_length_self_eq_toNat_length_op_self R, hlenB i, hlenR]
    omega
  rw [egpwStepBoundLeft_def]
  refine le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ ?_) ?_
  · rcases Finset.mem_insert.mp hx with rfl | hx_img
    · rw [hann_eq (Fin.last s), hlenR]; simp
    · rcases Finset.mem_image.mp hx_img with ⟨i, -, rfl⟩
      rw [hann_eq i.succ, hann_eq i.castSucc]; simp
  · have h1 : ((Module.length R R).toNat : ℤ) - ((Module.length R
        ↥(bimodLeftAnn R (M := R) (B (Fin.last s) : Set R))).toNat : ℤ) = 1 := by
      rw [hann_eq (Fin.last s), hlenR]; simp
    rw [← h1]; exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)

/-- Strict monotonicity $\varphi(r) + 1 \le \varphi(r + 1)$ on $[1, k - 1]$ when $R$ is
quasi-Frobenius with $\mathrm{len}(R) = s + 1$ and $\mathrm{len}_R(B_i) = \mathrm{len}(R) - i$. -/
theorem egpwLeft_strictMonoOn_of_qf {R Ω : Type*} [Ring R] [Ring.IsQuasiFrobenius R]
    [PartialOrder Ω] [Finite Ω] {s : ℕ} {B : Fin (s + 1) → Submodule Rᵐᵒᵖ R}
    (hB : Antitone B) (hlenR : (Module.length R R).toNat = s + 1)
    (hlenB : ∀ i : Fin (s + 1),
      (Module.length Rᵐᵒᵖ (B i)).toNat = (Module.length R R).toNat - i.1)
    (C : Submodule R (Ω → R))
    {r : ℤ} (hr : r ∈ Set.Icc 1 (((Module.length R C).toNat : ℤ) - 1)) :
    egpwLeft B C r + 1 ≤ egpwLeft B C (r + 1) := by
  rcases hr with ⟨hr1, hr2⟩
  let _ : Fintype Ω := Fintype.ofFinite Ω
  let _ : IsArtinianRing R := Ring.IsQuasiFrobenius.isArtinianRing
  let _ : IsArtinianRing Rᵐᵒᵖ := Ring.IsQuasiFrobenius.isArtinianRing_op
  have hfinL : IsFiniteLength R R := (isArtinianRing_iff_isFiniteLength R).mp inferInstance
  have hfinR : IsFiniteLength Rᵐᵒᵖ R := (MulOpposite.opLinearEquiv Rᵐᵒᵖ).symm.isFiniteLength
    ((isArtinianRing_iff_isFiniteLength Rᵐᵒᵖ).mp inferInstance)
  have hv := egpwStepBoundLeft_eq_one_of_qf hlenR hlenB
  have hmax := egpwLeft_add_one_le_max hfinL hB C (r := r) (by rw [hv]; exact ⟨by omega, hr2⟩)
  rw [hv] at hmax
  have hB0 : B 0 = ⊤ := (Submodule.toNat_length_eq_iff_of_le hfinR (le_top : B 0 ≤ ⊤)).mp (by
    rw [Submodule.topEquiv.length_eq, ← Module.toNat_length_self_eq_toNat_length_op_self R,
      hlenB 0, Fin.val_zero, Nat.sub_zero])
  have hgal := isIntGaloisConnection_egpwLeft hfinL hB C
  have hφ1 : 1 ≤ egpwLeft B C 1 := one_le_apply_one_left (by omega)
    (Nat.cast_nonneg _) hgal (egppLeft_zero_of_zero_eq_top hB0 hB C)
  have hφr : 1 ≤ egpwLeft B C r :=
    hφ1.trans (hgal.monotoneOn_left ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hr1)
  rcases le_max_iff.mp hmax with hle | hle <;> omega

/-! ### Extended generalized poset weights and profiles for right $S$-submodules -/

/-- Maximum single-coordinate step bound for right $S$-submodule profiles. -/
noncomputable def egpwStepBoundRight (S M : Type*) {R : Type*} {s : ℕ}
    [Ring R] [Ring S] [AddCommGroup M] [Module R M] [Module Sᵐᵒᵖ M] [SMulCommClass R Sᵐᵒᵖ M]
    (A : Fin (s + 1) → Ideal R) : ℤ :=
  (insert (((Module.length Sᵐᵒᵖ M).toNat : ℤ) -
      ((Module.length Sᵐᵒᵖ ↥(bimodRightAnn S (M := M) (A (Fin.last s) : Set R))).toNat : ℤ))
    (Finset.univ.image fun i : Fin s ↦
      ((Module.length Sᵐᵒᵖ ↥(bimodRightAnn S (M := M) (A i.succ : Set R))).toNat : ℤ) -
        ((Module.length Sᵐᵒᵖ ↥(bimodRightAnn S (M := M) (A i.castSucc : Set R))).toNat :
          ℤ))).max'
    (Finset.insert_nonempty _ _)

section RightEGPWDefs

variable {R S Ω M : Type*} [Ring R] [Ring S] [AddCommGroup M] [Module R M] [Module Sᵐᵒᵖ M]

/-- The $r$-th extended generalized $\mathbf{P}$-weight $\varepsilon(r)$ of a right $S$-submodule
$E \le_S M^{\Omega}$ with respect to a left-ideal tuple $(A_0, \dots, A_s)$. -/
noncomputable def egpwRight {s : ℕ} [Preorder Ω]
    (A : Fin (s + 1) → Ideal R) (E : Submodule Sᵐᵒᵖ (Ω → M)) (r : ℤ) : ℤ :=
  sInf {∑ i : Fin (s + 1),
      ((posetSupport (leftSetMul (A i : Set R) (D : Set (Ω → M)))).ncard : ℤ) |
    (D : Submodule Sᵐᵒᵖ (Ω → M)) (_ : D ≤ E) (_ : ((Module.length Sᵐᵒᵖ D).toNat : ℤ) = r)}

theorem egpwRight_apply {s : ℕ} [Preorder Ω]
    (A : Fin (s + 1) → Ideal R) (E : Submodule Sᵐᵒᵖ (Ω → M)) (r : ℤ) :
    egpwRight A E r =
      sInf {∑ i : Fin (s + 1),
          ((posetSupport (leftSetMul (A i : Set R) (D : Set (Ω → M)))).ncard : ℤ) |
        (D : Submodule Sᵐᵒᵖ (Ω → M)) (_ : D ≤ E)
        (_ : ((Module.length Sᵐᵒᵖ D).toNat : ℤ) = r)} := by rfl

end RightEGPWDefs

section RightEGPW

variable {R S Ω M : Type*} [Ring R] [Ring S] [AddCommGroup M]
  [Module R M] [Module Sᵐᵒᵖ M] [SMulCommClass R Sᵐᵒᵖ M]

/-- The $l$-th extended $\mathbf{P}$-profile $\varpi(l)$ of a right $S$-submodule
$E \le_S M^{\Omega}$ with respect to a left-ideal tuple $(A_0, \dots, A_s)$. -/
noncomputable def egppRight {s : ℕ} [Preorder Ω]
    (A : Fin (s + 1) → Ideal R) (E : Submodule Sᵐᵒᵖ (Ω → M)) (l : ℤ) : ℤ :=
  sSup {((Module.length Sᵐᵒᵖ ↥(E ⊓ rhoSubmodule S A I)).toNat : ℤ) |
    (I : Fin (s + 1) → Set Ω) (_ : I ∈ posetIdealChains Ω s)
    (_ : ∑ i : Fin (s + 1), ((I i).ncard : ℤ) = l)}

theorem egppRight_apply {s : ℕ} [Preorder Ω]
    (A : Fin (s + 1) → Ideal R) (E : Submodule Sᵐᵒᵖ (Ω → M)) (l : ℤ) :
    egppRight A E l =
      sSup {((Module.length Sᵐᵒᵖ ↥(E ⊓ rhoSubmodule S A I)).toNat : ℤ) |
        (I : Fin (s + 1) → Set Ω) (_ : I ∈ posetIdealChains Ω s)
        (_ : ∑ i : Fin (s + 1), ((I i).ncard : ℤ) = l)} := by rfl

theorem egpwStepBoundRight_def {s : ℕ} (A : Fin (s + 1) → Ideal R) :
    egpwStepBoundRight S M A =
      (insert (((Module.length Sᵐᵒᵖ M).toNat : ℤ) -
          ((Module.length Sᵐᵒᵖ ↥(bimodRightAnn S (M := M) (A (Fin.last s) : Set R))).toNat : ℤ))
        (Finset.univ.image fun i : Fin s ↦
          ((Module.length Sᵐᵒᵖ ↥(bimodRightAnn S (M := M) (A i.succ : Set R))).toNat : ℤ) -
            ((Module.length Sᵐᵒᵖ ↥(bimodRightAnn S (M := M) (A i.castSucc : Set R))).toNat :
              ℤ))).max'
        (Finset.insert_nonempty _ _) := by rfl

/-- Nonnegativity of `egpwStepBoundRight S M A` when $M$ has finite right composition length. -/
theorem egpwStepBoundRight_nonneg (hMS : IsFiniteLength Sᵐᵒᵖ M) {s : ℕ}
    (A : Fin (s + 1) → Ideal R) : 0 ≤ egpwStepBoundRight S M A := by
  have hle := Submodule.toNat_length_le hMS (bimodRightAnn S (M := M) (A (Fin.last s) : Set R))
  have hmem := Finset.le_max' (insert (((Module.length Sᵐᵒᵖ M).toNat : ℤ) -
      ((Module.length Sᵐᵒᵖ ↥(bimodRightAnn S (M := M) (A (Fin.last s) : Set R))).toNat : ℤ))
    (Finset.univ.image fun i : Fin s ↦
      ((Module.length Sᵐᵒᵖ ↥(bimodRightAnn S (M := M) (A i.succ : Set R))).toNat : ℤ) -
        ((Module.length Sᵐᵒᵖ ↥(bimodRightAnn S (M := M) (A i.castSucc : Set R))).toNat : ℤ)))
    _ (Finset.mem_insert_self _ _)
  rw [egpwStepBoundRight_def]; omega

/-- Alternative characterization of the right extended generalized poset weight $\varepsilon(r)$
over antitone chains of poset ideals. -/
theorem egpwRight_eq_sInf_chains [Preorder Ω] [Finite Ω] (hMS : IsFiniteLength Sᵐᵒᵖ M) {s : ℕ}
    {A : Fin (s + 1) → Ideal R} (hA : Antitone A) (E : Submodule Sᵐᵒᵖ (Ω → M))
    {r : ℤ} (hr : r ∈ Set.Icc 0 ((Module.length Sᵐᵒᵖ E).toNat : ℤ)) :
    egpwRight A E r =
      sInf {∑ i : Fin (s + 1), ((I i).ncard : ℤ) |
        (I : Fin (s + 1) → Set Ω) (_ : I ∈ posetIdealChains Ω s)
        (_ : r ≤ ((Module.length Sᵐᵒᵖ ↥(E ⊓ rhoSubmodule S A I)).toNat : ℤ))} :=
  sInf_submodules_eq_sInf_chains hMS (fun i D ↦ leftSetMul (A i : Set R) D)
    (rhoSubmodule S A) (fun _ _ _ hij ↦ leftSetMul_mono (hA hij) Set.Subset.rfl)
    (fun _ _ _ hD ↦ leftSetMul_mono Set.Subset.rfl hD) mem_rhoSubmodule
    (fun _ _ _ h _ ht ↦
      let ⟨a, ha, α, hα, hne⟩ := mem_hammingSupport_leftSetMul.mp ht
      h α hα (mem_hammingSupport_leftSetMul.mpr ⟨a, ha, α, rfl, hne⟩)) E hr

/-- Alternative characterization of the right extended poset profile $\varpi(l)$ via inequality
constraints $\sum_i |I_i| \le l$. -/
theorem egppRight_eq_sSup_le [PartialOrder Ω] [Fintype Ω] (hMS : IsFiniteLength Sᵐᵒᵖ M) {s : ℕ}
    (A : Fin (s + 1) → Ideal R) (E : Submodule Sᵐᵒᵖ (Ω → M))
    {l : ℤ} (hl : l ∈ Set.Icc 0 (((s + 1) * Fintype.card Ω : ℕ) : ℤ)) :
    egppRight A E l =
      sSup {((Module.length Sᵐᵒᵖ ↥(E ⊓ rhoSubmodule S A I)).toNat : ℤ) |
        (I : Fin (s + 1) → Set Ω) (_ : I ∈ posetIdealChains Ω s)
        (_ : ∑ i : Fin (s + 1), ((I i).ncard : ℤ) ≤ l)} :=
  sSup_inf_block_eq_sSup_le hMS (rhoSubmodule S A) (fun h ↦ rhoSubmodule_mono_sets A h) E hl

/-- The right extended generalized poset weight $\varepsilon$ and profile $\varpi$ form a Galois
connection between $[0, k]$ and $[0, (s + 1) n]$. -/
theorem isIntGaloisConnection_egpwRight [PartialOrder Ω] [Fintype Ω] (hMS : IsFiniteLength Sᵐᵒᵖ M)
    {s : ℕ} {A : Fin (s + 1) → Ideal R} (hA : Antitone A) (E : Submodule Sᵐᵒᵖ (Ω → M)) :
    IsIntGaloisConnection
      (Set.Icc 0 ((Module.length Sᵐᵒᵖ E).toNat : ℤ))
      (Set.Icc 0 (((s + 1) * Fintype.card Ω : ℕ) : ℤ))
      (egpwRight A E) (egppRight A E) :=
  isIntGaloisConnection_of_block hMS (rhoSubmodule S A) (rhoSubmodule_univ A) E
    (fun _ hr ↦ egpwRight_eq_sInf_chains hMS hA E hr)
    (fun _ hl ↦ egppRight_eq_sSup_le hMS A E hl)

/-- Right profile step bound $\varpi(l) - \varpi(l - 1) \le v$ for all $l \in [1, (s + 1) n]$. -/
theorem egppRight_step_le [PartialOrder Ω] [Fintype Ω] (hMS : IsFiniteLength Sᵐᵒᵖ M) {s : ℕ}
    {A : Fin (s + 1) → Ideal R} (hA : Antitone A) (E : Submodule Sᵐᵒᵖ (Ω → M))
    {l : ℤ} (hl : l ∈ Set.Icc 1 (((s + 1) * Fintype.card Ω : ℕ) : ℤ)) :
    egppRight A E l - egppRight A E (l - 1) ≤ egpwStepBoundRight S M A := by
  refine sSup_inf_block_step_le hMS (rhoSubmodule S A) (fun h ↦ rhoSubmodule_mono_sets A h)
    (egpwStepBoundRight S M A) (fun hI hL hp_card hother ↦ ?_) E hl
  rw [toNat_length_rhoSubmodule hMS (mem_posetIdealChains.mp hI).2 hA,
    toNat_length_rhoSubmodule hMS (mem_posetIdealChains.mp hL).2 hA, egpwStepBoundRight_def]
  have hstep := telescope_step_diff_le_max
    (fun j ↦ ((Module.length Sᵐᵒᵖ ↥(bimodRightAnn S (M := M) (A j : Set R))).toNat : ℤ))
    ((Module.length Sᵐᵒᵖ M).toNat : ℤ) hp_card hother
  dsimp only at hstep; linarith

/-- Right lower step inequality $\varepsilon(r) + 1 \le \max\{\varepsilon(r + v), 1\}$ for all
$r \in [0, k - v]$. -/
theorem egpwRight_add_one_le_max [PartialOrder Ω] [Finite Ω] (hMS : IsFiniteLength Sᵐᵒᵖ M)
    {s : ℕ} {A : Fin (s + 1) → Ideal R} (hA : Antitone A) (E : Submodule Sᵐᵒᵖ (Ω → M)) {r : ℤ}
    (hr : r ∈ Set.Icc 0 (((Module.length Sᵐᵒᵖ E).toNat : ℤ) - egpwStepBoundRight S M A)) :
    egpwRight A E r + 1 ≤ max (egpwRight A E (r + egpwStepBoundRight S M A)) 1 := by
  let _ : Fintype Ω := Fintype.ofFinite Ω
  exact ((isIntGaloisConnection_egpwRight hMS hA E).step_bound_iff_lower_step
    (egpwStepBoundRight_nonneg hMS A)).mp (fun _ hl ↦ egppRight_step_le hMS hA E hl) r hr

/-- When $A_0 = \top$ and $A$ is antitone, the zero-th right extended poset profile vanishes:
$\varpi(0) = 0$. -/
theorem egppRight_zero_of_zero_eq_top [Preorder Ω] [Finite Ω] {s : ℕ}
    {A : Fin (s + 1) → Ideal R} (hA0 : A 0 = ⊤) (hA : Antitone A)
    (E : Submodule Sᵐᵒᵖ (Ω → M)) : egppRight A E 0 = 0 := by
  rw [egppRight_apply]
  have hbot : rhoSubmodule S (M := M) A (fun _ ↦ (∅ : Set Ω)) = ⊥ := by
    rw [rhoSubmodule_eq_pi hA]
    ext α; simp only [Submodule.mem_pi, Set.mem_univ, forall_const, Submodule.mem_bot, funext_iff,
      Pi.zero_apply]
    exact forall_congr' fun t ↦ by
      rw [rhoFiber_of_notMem_zero A (Set.notMem_empty t), hA0, bimodRightAnn_top,
        Submodule.mem_bot]
  have hset : {((Module.length Sᵐᵒᵖ ↥(E ⊓ rhoSubmodule S A I)).toNat : ℤ) |
      (I : Fin (s + 1) → Set Ω) (_ : I ∈ posetIdealChains Ω s)
      (_ : ∑ i : Fin (s + 1), ((I i).ncard : ℤ) = 0)} = {0} := by
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨fun _ ↦ ∅,
      const_empty_mem_posetIdealChains Ω s, by simp, by rw [hbot, inf_bot_eq]; simp⟩, ?_⟩
    rintro _ ⟨I, -, hsum, rfl⟩
    have hI_empty : I = fun _ ↦ (∅ : Set Ω) :=
      funext fun i ↦ (Set.ncard_eq_zero (Set.toFinite _)).mp (by
        have hle := Finset.single_le_sum (f := fun j : Fin (s + 1) ↦ ((I j).ncard : ℤ))
          (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i)
        omega)
    rw [hI_empty, hbot, inf_bot_eq]; simp
  rw [hset, csSup_singleton]

end RightEGPW

end Papers.arxiv_2607_02377
