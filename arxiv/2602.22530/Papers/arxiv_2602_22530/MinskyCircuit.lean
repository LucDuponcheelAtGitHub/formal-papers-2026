module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Stephen Fiske, "Dynamic Level
   Sets", arXiv:2602.22530 (v2), https://arxiv.org/abs/2602.22530. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22530.DynamicLevelSets
public import Papers.arxiv_2602_22530.MinskyAEM

/-!
# Minsky UTM $\eta_3$ Physical 14-Detector Circuit and Dynamic Level Set (Sections 3, 4 & 6)

This module constructs the concrete Active Element Machine physical circuit and 15-bit dynamic
level set decomposition for Minsky's Universal Turing Machine instruction $\eta_3$ from Sections 3,
4, and 6 of Michael Stephen Fiske, *Dynamic Level Sets* (`arXiv:2602.22530v2`):

- **Dynamic 14-detector circuit**: `minskyActiveElementOffset`, `minskyDetectorPerm`,
  `minskyActiveElementFires`, and `minskyEta3PhysicalCircuit`.
- **Reconfiguration sensitivity and correctness**: `minskyActiveElementOffset_update_ne`,
  `minskyActiveElementFires_bit_flip_ne`, `minskyActiveElementFires_reconfigures`, and
  `minskyEta3PhysicalCircuit_eq`.
- **Concrete dynamic level set decomposition**: `minskyEta3DynamicLevelSet`,
  `realizesLogicalLevelSets_minskyEta3PhysicalCircuit`,
  `physicalLevelSet_minskyEta3DynamicLevelSet`,
  `not_computable_realization_minskyEta3DynamicLevelSet`, and
  `not_computable_flattenedRealization_minskyEta3DynamicLevelSet`.

## Source correspondence

- `ms.tex`:
  Section 3 (lines 294–313, active elements $D_0, \ldots, D_{13}$),
  Section 4 (, lines 321–339),
  Section 6 (`ms.tex`, lines 404–424).
-/

public section

namespace Papers.arxiv_2602_22530

section MinskyCircuitSection

/-- Dynamic routing offset `Fin 14` driven by instruction state `s` and physical realization
`r : Fin 15 → Bool` via decoded AEM configuration `v := (minskyAEMBooleanEquiv s).symm r`.
Bit `14` carries weight `3` so flipping any single bit of `r` strictly shifts the assignment. -/
def minskyActiveElementOffset (s : UTMInstructionDomain) (r : Fin 15 → Bool) : Fin 14 :=
  let v := (minskyAEMBooleanEquiv s).symm r
  let randWeight := ∑ i : Fin 14, (if v i.castSucc then 1 else 0)
  let outWeight := if v 14 then 3 else 0
  ⟨(randWeight + outWeight + (utmInstructionIndex s).1) % 14, Nat.mod_lt _ (by decide)⟩

/-- Dynamic active-element permutation `Fin 14 ≃ Fin 14` assigning physical detectors
$D_0, \ldots, D_{13}$ to distinct tuples of $\eta_3^{-1}\{1\}$ as a function of `(s, r)`. -/
def minskyDetectorPerm (s : UTMInstructionDomain) (r : Fin 15 → Bool) : Fin 14 ≃ Fin 14 :=
  Equiv.addRight (minskyActiveElementOffset s r)

lemma minskyDetectorPerm_apply (s : UTMInstructionDomain) (r : Fin 15 → Bool) (k : Fin 14) :
    minskyDetectorPerm s r k = k + minskyActiveElementOffset s r := by
  rfl

/-- Physical firing predicate for active element `D_k` (`k : Fin 14`) under instruction `s`,
15-bit physical realization `r : Fin 15 → Bool`, and candidate UTM input `x`. -/
def minskyActiveElementFires
    (s : UTMInstructionDomain) (r : Fin 15 → Bool) (k : Fin 14) (x : UTMInstructionDomain) :
    Bool :=
  decide (x = minskyEta3SupportVec (minskyDetectorPerm s r k))

/-- Concrete physical 14-detector AEM evaluation circuit `evalPhys s r x` for Minsky UTM
$\eta_3$: active elements $D_0, \ldots, D_{13}$ are dynamically reassigned across
$\eta_3^{-1}\{1\}$ via `minskyDetectorPerm s r`, firing iff at least one detector matches `x`. -/
def minskyEta3PhysicalCircuit
    (s : UTMInstructionDomain) (r : Fin 15 → Bool) (x : UTMInstructionDomain) : Bool :=
  decide (∃ k : Fin 14, minskyActiveElementFires s r k x = true)

private lemma minskyAEM_symm_castSucc
    (s : UTMInstructionDomain) (w : Fin 15 → Bool) (i : Fin 14) :
    ((minskyAEMBooleanEquiv s).symm w) i.castSucc = xor (w i.castSucc) (minskyInstrMask s i) := by
  have hEq := congrArg (fun u : Fin 15 → Bool ↦ u i.castSucc)
    ((minskyAEMBooleanEquiv s).apply_symm_apply w)
  rw [minskyAEMBooleanEquiv_apply_castSucc] at hEq
  cases hL : ((minskyAEMBooleanEquiv s).symm w) i.castSucc <;>
    cases hM : minskyInstrMask s i <;> simp_all

private lemma minskyAEM_symm_last (s : UTMInstructionDomain) (w : Fin 15 → Bool) :
    ((minskyAEMBooleanEquiv s).symm w) 14 =
      xor (w 14)
        (xor (boolVecParity14 (fun k ↦ ((minskyAEMBooleanEquiv s).symm w) k.castSucc))
          (minskyEta3 s)) := by
  have hEq := congrArg (fun u : Fin 15 → Bool ↦ u 14)
    ((minskyAEMBooleanEquiv s).apply_symm_apply w)
  rw [minskyAEMBooleanEquiv_apply_last] at hEq
  cases hL : ((minskyAEMBooleanEquiv s).symm w) 14 <;>
    cases hP : xor (boolVecParity14 (fun k ↦ ((minskyAEMBooleanEquiv s).symm w) k.castSucc))
      (minskyEta3 s) <;>
    simp_all

private lemma foldl_xor_not {α : Type*} (L : List α) (f : α → Bool) (b : Bool) :
    L.foldl (fun acc i ↦ xor acc (f i)) (!b) = !(L.foldl (fun acc i ↦ xor acc (f i)) b) := by
  induction L generalizing b with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    have hnot : xor (!b) (f a) = !(xor b (f a)) := by cases b <;> cases f a <;> rfl
    rw [hnot]
    exact ih _

private lemma foldl_xor_congr {α : Type*} (L : List α) (f g : α → Bool)
    (hfg : ∀ x ∈ L, f x = g x) (b : Bool) :
    L.foldl (fun acc j ↦ xor acc (f j)) b = L.foldl (fun acc j ↦ xor acc (g j)) b := by
  induction L generalizing b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [hfg x (List.mem_cons_self ..)]
    exact ih (fun y hy ↦ hfg y (List.mem_cons_of_mem x hy)) _

private lemma foldl_xor_update_not {α : Type*} [DecidableEq α]
    (L : List α) (hL : L.Nodup) (f : α → Bool) (i₀ : α) (hi₀ : i₀ ∈ L) (b : Bool) :
    L.foldl (fun acc j ↦ xor acc (Function.update f i₀ (!f i₀) j)) b =
      !(L.foldl (fun acc j ↦ xor acc (f j)) b) := by
  induction L generalizing b with
  | nil => cases hi₀
  | cons a t ih =>
    rw [List.nodup_cons] at hL
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hi₀ with rfl | hmem
    · have htail : ∀ j ∈ t, Function.update f i₀ (!f i₀) j = f j := fun j hj ↦ by
        have hji : j ≠ i₀ := fun heq ↦ by
          rw [heq] at hj
          exact hL.1 hj
        exact Function.update_of_ne hji _ _
      have hfold : t.foldl (fun acc j ↦ xor acc (Function.update f i₀ (!f i₀) j))
            (xor b (Function.update f i₀ (!f i₀) i₀)) =
          t.foldl (fun acc j ↦ xor acc (f j)) (xor b (!f i₀)) := by
        rw [Function.update_self]
        exact foldl_xor_congr t _ f htail _
      have hflip : xor b (!f i₀) = !(xor b (f i₀)) := by cases b <;> cases f i₀ <;> rfl
      rw [hfold, hflip, foldl_xor_not]
    · have hne : a ≠ i₀ := fun hai ↦ by
        rw [hai] at hL
        exact hL.1 hmem
      rw [Function.update_of_ne hne]
      exact ih hL.2 hmem (xor b (f a))

private lemma boolVecParity14_update_not (x : Fin 14 → Bool) (i₀ : Fin 14) :
    boolVecParity14 (Function.update x i₀ (!x i₀)) = !(boolVecParity14 x) := by
  rw [boolVecParity14_def, boolVecParity14_def]
  exact foldl_xor_update_not (List.finRange 14) (List.nodup_finRange 14) x i₀
    (List.mem_finRange i₀) false

private lemma mod14_ne_of_flip_out (b : Bool) (R idx : ℕ) :
    (R + (if !b then 3 else 0) + idx) % 14 ≠ (R + (if b then 3 else 0) + idx) % 14 := by
  cases b <;> simp <;> omega

private lemma mod14_ne_of_flip (b₁ b₂ : Bool) (A idx : ℕ) :
    ((if !b₁ then 1 else 0) + A + (if !b₂ then 3 else 0) + idx) % 14 ≠
      ((if b₁ then 1 else 0) + A + (if b₂ then 3 else 0) + idx) % 14 := by
  cases b₁ <;> cases b₂ <;> simp <;> omega

/-- Single-bit reconfiguration sensitivity: flipping any bit `i : Fin 15` of the physical firing
vector `r` strictly shifts the detector routing `minskyActiveElementOffset s r`. -/
theorem minskyActiveElementOffset_update_ne
    (s : UTMInstructionDomain) (r : Fin 15 → Bool) (i : Fin 15) :
    minskyActiveElementOffset s (Function.update r i (!r i)) ≠ minskyActiveElementOffset s r := by
  set r' := Function.update r i (!r i)
  set v := (minskyAEMBooleanEquiv s).symm r
  set v' := (minskyAEMBooleanEquiv s).symm r'
  intro hEq
  have hmod := congrArg Fin.val hEq
  dsimp only [minskyActiveElementOffset] at hmod
  change ((∑ k : Fin 14, (if v' k.castSucc then 1 else 0)) +
      (if v' 14 then 3 else 0) + (utmInstructionIndex s).1) % 14 =
    ((∑ k : Fin 14, (if v k.castSucc then 1 else 0)) +
      (if v 14 then 3 else 0) + (utmInstructionIndex s).1) % 14 at hmod
  by_cases hi14 : i = 14
  · subst hi14
    have hv : ∀ k : Fin 14, v' k.castSucc = v k.castSucc := fun k ↦ by
      dsimp only [v, v']
      rw [minskyAEM_symm_castSucc, minskyAEM_symm_castSucc]
      have hne : k.castSucc ≠ (14 : Fin 15) := Fin.ne_of_lt k.isLt
      simp only [r', Function.update_of_ne hne]
    have hrand : (∑ k : Fin 14, (if v' k.castSucc then 1 else 0)) =
        ∑ k : Fin 14, (if v k.castSucc then 1 else 0) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hv k]
    have hv14 : v' 14 = !v 14 := by
      dsimp only [v, v']
      rw [minskyAEM_symm_last, minskyAEM_symm_last]
      have hpar : (fun k : Fin 14 ↦ ((minskyAEMBooleanEquiv s).symm r') k.castSucc) =
          (fun k : Fin 14 ↦ ((minskyAEMBooleanEquiv s).symm r) k.castSucc) := funext hv
      simp only [r', Function.update_self, hpar]
      cases r 14 <;>
        cases xor (boolVecParity14 (fun k ↦ v k.castSucc)) (minskyEta3 s) <;> rfl
    rw [hrand, hv14] at hmod
    exact mod14_ne_of_flip_out (v 14) _ _ hmod
  · have hi_lt : i.1 < 14 := by omega
    let i₀ : Fin 14 := ⟨i.1, hi_lt⟩
    have hi₀ : i₀.castSucc = i := Fin.ext rfl
    have hv_ne : ∀ k : Fin 14, k ≠ i₀ → v' k.castSucc = v k.castSucc := fun k hk ↦ by
      dsimp only [v, v']
      rw [minskyAEM_symm_castSucc, minskyAEM_symm_castSucc]
      have hne : k.castSucc ≠ i := fun h ↦ hk (Fin.ext (by simpa [i₀] using congrArg Fin.val h))
      simp only [r', Function.update_of_ne hne]
    have hv_eq : v' i₀.castSucc = !v i₀.castSucc := by
      dsimp only [v, v']
      rw [minskyAEM_symm_castSucc, minskyAEM_symm_castSucc, hi₀]
      simp only [r', Function.update_self]
      cases r i <;> cases minskyInstrMask s i₀ <;> rfl
    have hfun : (fun k : Fin 14 ↦ v' k.castSucc) =
        Function.update (fun k : Fin 14 ↦ v k.castSucc) i₀ (!v i₀.castSucc) := by
      funext k
      by_cases hk : k = i₀
      · subst hk; simp [hv_eq]
      · simp [hv_ne k hk, Function.update_of_ne hk]
    have hpar : boolVecParity14 (fun k ↦ v' k.castSucc) =
        !(boolVecParity14 (fun k ↦ v k.castSucc)) := by
      rw [hfun]
      exact boolVecParity14_update_not _ i₀
    have hv14 : v' 14 = !v 14 := by
      dsimp only [v, v']
      rw [minskyAEM_symm_last, minskyAEM_symm_last]
      have hne14 : (14 : Fin 15) ≠ i := fun h ↦ hi14 h.symm
      simp only [r', Function.update_of_ne hne14]
      change xor (r 14) (xor (boolVecParity14 (fun k ↦ v' k.castSucc)) (minskyEta3 s)) =
        !(xor (r 14) (xor (boolVecParity14 (fun k ↦ v k.castSucc)) (minskyEta3 s)))
      rw [hpar]
      cases r 14 <;> cases boolVecParity14 (fun k ↦ v k.castSucc) <;> cases minskyEta3 s <;> rfl
    have hsplit : ∀ f : Fin 14 → ℕ,
        (∑ k : Fin 14, f k) = f i₀ + ∑ k ∈ Finset.univ.erase i₀, f k := fun f ↦
      (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)).symm
    have hrest : (∑ k ∈ Finset.univ.erase i₀, (if v' k.castSucc then 1 else 0)) =
        ∑ k ∈ Finset.univ.erase i₀, (if v k.castSucc then 1 else 0) :=
      Finset.sum_congr rfl fun k hk ↦ by rw [hv_ne k (Finset.ne_of_mem_erase hk)]
    rw [hsplit (fun k ↦ if v' k.castSucc then 1 else 0),
      hsplit (fun k ↦ if v k.castSucc then 1 else 0), hrest, hv_eq, hv14] at hmod
    exact mod14_ne_of_flip (v i₀.castSucc) (v 14)
      (∑ k ∈ Finset.univ.erase i₀, (if v k.castSucc then 1 else 0)) (utmInstructionIndex s).1 hmod

/-- Every bit flip `r ↦ Function.update r i (!r i)` changes the firing behavior of every active
element `D_k` (`k : Fin 14`) on its previously matched support element. -/
theorem minskyActiveElementFires_bit_flip_ne
    (s : UTMInstructionDomain) (r : Fin 15 → Bool) (i : Fin 15) (k : Fin 14) :
    let x := minskyEta3SupportVec (minskyDetectorPerm s r k)
    minskyActiveElementFires s r k x = true ∧
      minskyActiveElementFires s (Function.update r i (!r i)) k x = false := by
  dsimp only [minskyActiveElementFires]
  refine ⟨decide_eq_true rfl, decide_eq_false fun hEq ↦ ?_⟩
  have hperm := minskyEta3SupportVec_injective hEq
  rw [minskyDetectorPerm_apply, minskyDetectorPerm_apply] at hperm
  have hsub := congrArg (fun z : Fin 14 ↦ z - k) hperm
  simp only [add_sub_cancel_left] at hsub
  exact minskyActiveElementOffset_update_ne s r i hsub.symm

/-- Reconfiguration witness across both `(r₁ ≠ r₂)` and `(s₁ ≠ s₂)`: individual active elements
`D_k` genuinely change their firing behavior under varying physical realization `r` and instruction
state `s`. -/
theorem minskyActiveElementFires_reconfigures :
    (∃ (s : UTMInstructionDomain) (r₁ r₂ : Fin 15 → Bool) (k : Fin 14) (x : UTMInstructionDomain),
      minskyActiveElementFires s r₁ k x ≠ minskyActiveElementFires s r₂ k x) ∧
    (∃ (s₁ s₂ : UTMInstructionDomain) (r : Fin 15 → Bool) (k : Fin 14) (x : UTMInstructionDomain),
      minskyActiveElementFires s₁ r k x ≠ minskyActiveElementFires s₂ r k x) := by
  refine ⟨⟨minskyInstructionTrace 0, fun _ ↦ false,
      Function.update (fun _ ↦ false) 14 true, 0,
      minskyEta3SupportVec (minskyDetectorPerm (minskyInstructionTrace 0) (fun _ ↦ false) 0),
      ?_⟩,
    ⟨minskyInstructionTrace 0, minskyInstructionTrace 4, fun _ ↦ false, 0,
      minskyEta3SupportVec ⟨4, by decide⟩, ?_⟩⟩
  · have h := minskyActiveElementFires_bit_flip_ne (minskyInstructionTrace 0)
      (fun _ ↦ false) 14 0
    simp only [Bool.not_false] at h
    rw [h.1, h.2]
    decide
  · have hs₀ : minskyInstructionTrace 0 = mkUTMInput false false false false false := by
      apply Prod.ext <;> ext j <;> fin_cases j <;> simp [minskyInstructionTrace_def]
    have hs₄ : minskyInstructionTrace 4 = mkUTMInput false false true false false := by
      rw [minskyInstructionTrace_def]
      congr 1
      · ext j
        fin_cases j
        · simp
        · simp [show Nat.testBit 4 1 = false by decide]
        · simp [show Nat.testBit 4 2 = true by decide]
      · ext j
        fin_cases j
        · simp [show Nat.testBit 4 3 = false by decide]
        · simp [show Nat.testBit 4 4 = false by decide]
    have hη₀ : minskyEta3 (minskyInstructionTrace 0) = false :=
      hs₀ ▸ minskyEta3_mkUTMInput_00000
    have hη₄ : minskyEta3 (minskyInstructionTrace 4) = false :=
      hs₄ ▸ minskyEta3_mkUTMInput_00100
    have hv₀ : (fun k : Fin 14 ↦
        ((minskyAEMBooleanEquiv (minskyInstructionTrace 0)).symm (fun _ ↦ false)) k.castSucc) =
        ![false, false, false, false, false, false, true, false, true, false, true, false,
          true, false] := by
      ext k
      rw [minskyAEM_symm_castSucc, hs₀]
      fin_cases k <;> simp [minskyEta3_mkUTMInput_00000, minskyInstrMask_of_five_le]
    have hv₄ : (fun k : Fin 14 ↦
        ((minskyAEMBooleanEquiv (minskyInstructionTrace 4)).symm (fun _ ↦ false)) k.castSucc) =
        ![false, false, true, false, false, false, true, false, true, false, true, false,
          true, false] := by
      ext k
      rw [minskyAEM_symm_castSucc, hs₄]
      fin_cases k <;> simp [minskyEta3_mkUTMInput_00100, minskyInstrMask_of_five_le]
    have hv₀14 : ((minskyAEMBooleanEquiv (minskyInstructionTrace 0)).symm (fun _ ↦ false)) 14 =
        false := by
      have h := minskyAEM_symm_last (minskyInstructionTrace 0) (fun _ ↦ false)
      rw [hv₀, hη₀, boolVecParity14_def] at h
      rw [h]
      decide
    have hv₄14 : ((minskyAEMBooleanEquiv (minskyInstructionTrace 4)).symm (fun _ ↦ false)) 14 =
        true := by
      have h := minskyAEM_symm_last (minskyInstructionTrace 4) (fun _ ↦ false)
      rw [hv₄, hη₄, boolVecParity14_def] at h
      rw [h]
      decide
    have hoff₀ : minskyActiveElementOffset (minskyInstructionTrace 0) (fun _ ↦ false) =
        ⟨4, by decide⟩ := by
      apply Fin.ext
      have heq₀ : ∀ k : Fin 14,
          ((minskyAEMBooleanEquiv (minskyInstructionTrace 0)).symm (fun _ ↦ false)) k.castSucc =
            (![false, false, false, false, false, false, true, false, true, false, true, false,
              true, false] : Fin 14 → Bool) k :=
        congr_fun hv₀
      dsimp only [minskyActiveElementOffset]
      rw [hv₀14, utmInstructionIndex_minskyInstructionTrace]
      simp_rw [heq₀]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      decide
    have hoff₄ : minskyActiveElementOffset (minskyInstructionTrace 4) (fun _ ↦ false) =
        ⟨12, by decide⟩ := by
      apply Fin.ext
      have heq₄ : ∀ k : Fin 14,
          ((minskyAEMBooleanEquiv (minskyInstructionTrace 4)).symm (fun _ ↦ false)) k.castSucc =
            (![false, false, true, false, false, false, true, false, true, false, true, false,
              true, false] : Fin 14 → Bool) k :=
        congr_fun hv₄
      dsimp only [minskyActiveElementOffset]
      rw [hv₄14, utmInstructionIndex_minskyInstructionTrace]
      simp_rw [heq₄]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      decide
    have hperm₀ : minskyDetectorPerm (minskyInstructionTrace 0) (fun _ ↦ false) 0 =
        ⟨4, by decide⟩ := by
      rw [minskyDetectorPerm_apply, hoff₀, zero_add]
    have hperm₄ : minskyDetectorPerm (minskyInstructionTrace 4) (fun _ ↦ false) 0 =
        ⟨12, by decide⟩ := by
      rw [minskyDetectorPerm_apply, hoff₄, zero_add]
    have htrue : minskyActiveElementFires (minskyInstructionTrace 0) (fun _ ↦ false) 0
        (minskyEta3SupportVec ⟨4, by decide⟩) = true := by
      simp [minskyActiveElementFires, hperm₀]
    have hfalse : minskyActiveElementFires (minskyInstructionTrace 4) (fun _ ↦ false) 0
        (minskyEta3SupportVec ⟨4, by decide⟩) = false := by
      rw [minskyActiveElementFires, decide_eq_false_iff_not, hperm₄]
      intro hEq
      exact absurd (minskyEta3SupportVec_injective hEq) (by decide)
    rw [htrue, hfalse]
    decide

/-- For every instruction state `s` and physical realization `r : Fin 15 → Bool`, the dynamically
reconfigured 14-detector circuit `minskyEta3PhysicalCircuit s r x` faithfully computes
`minskyEta3 x`. -/
@[simp]
theorem minskyEta3PhysicalCircuit_eq
    (s : UTMInstructionDomain) (r : Fin 15 → Bool) (x : UTMInstructionDomain) :
    minskyEta3PhysicalCircuit s r x = minskyEta3 x := by
  have hiff : minskyEta3PhysicalCircuit s r x = true ↔ minskyEta3 x = true := by
    simp only [minskyEta3PhysicalCircuit, minskyActiveElementFires, decide_eq_true_iff,
      minskyEta3_eq_true_iff, mem_minskyEta3Support_iff_exists_vec]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨minskyDetectorPerm s r k, hk.symm⟩
    · rintro ⟨m, hm⟩
      refine ⟨(minskyDetectorPerm s r).symm m, ?_⟩
      rw [(minskyDetectorPerm s r).apply_symm_apply m]
      exact hm.symm
  cases hL : minskyEta3PhysicalCircuit s r x <;> cases hR : minskyEta3 x
  · rfl
  · exact absurd (hiff.mpr hR) (by simp [hL])
  · exact absurd (hiff.mp hL) (by simp [hR])
  · rfl

/-- Concrete 15-bit dynamic level set decomposition for the Minsky Universal Turing Machine
instruction function `minskyEta3 : UTMInstructionDomain → Bool` (Sections 3 & 6). -/
noncomputable def minskyEta3DynamicLevelSet :
    DynamicLevelSetDecomposition UTMInstructionDomain UTMInstructionDomain 15 where
  f := minskyEta3
  B := minskyAEMBooleanEquiv
  ω := oneIndexedBlock 15 haltingBitSeq
  not_computable_ω := not_computable_oneIndexedBlock_haltingBitSeq 15
  h := minskyInstructionTrace
  computable_h := computable_minskyInstructionTrace

@[simp]
lemma minskyEta3DynamicLevelSet_f : minskyEta3DynamicLevelSet.f = minskyEta3 := by
  rfl

@[simp]
lemma minskyEta3DynamicLevelSet_B : minskyEta3DynamicLevelSet.B = minskyAEMBooleanEquiv := by
  rfl

@[simp]
lemma minskyEta3DynamicLevelSet_ω :
    minskyEta3DynamicLevelSet.ω = oneIndexedBlock 15 haltingBitSeq := by
  rfl

@[simp]
lemma minskyEta3DynamicLevelSet_h : minskyEta3DynamicLevelSet.h = minskyInstructionTrace := by
  rfl

/-- The dynamically reconfigured physical circuit `minskyEta3PhysicalCircuit` realizes
`minskyEta3`'s logical level sets across all steps `j : ℕ`. -/
theorem realizesLogicalLevelSets_minskyEta3PhysicalCircuit :
    minskyEta3DynamicLevelSet.RealizesLogicalLevelSets minskyEta3PhysicalCircuit := by
  rw [DynamicLevelSetDecomposition.realizesLogicalLevelSets_iff]
  intro _ x
  exact minskyEta3PhysicalCircuit_eq _ _ x

/-- At every step `j : ℕ`, the physical level set realized by `minskyEta3PhysicalCircuit` equals
`boolLevelSet minskyEta3 b`. -/
theorem physicalLevelSet_minskyEta3DynamicLevelSet (j : ℕ) (b : Bool) :
    minskyEta3DynamicLevelSet.physicalLevelSet minskyEta3PhysicalCircuit j b =
      boolLevelSet minskyEta3 b :=
  minskyEta3DynamicLevelSet.physicalLevelSet_eq realizesLogicalLevelSets_minskyEta3PhysicalCircuit
    j b

/-- The step-`j` 15-bit physical realization sequence of `minskyEta3DynamicLevelSet` is Turing
incomputable, while its realized $1$-level set has constant cardinality `14` at every step `j`. -/
theorem not_computable_realization_minskyEta3DynamicLevelSet :
    ¬ Computable minskyEta3DynamicLevelSet.realization ∧
      ∀ j : ℕ, (minskyEta3DynamicLevelSet.physicalLevelSet minskyEta3PhysicalCircuit j true).ncard =
        14 := by
  refine ⟨minskyEta3DynamicLevelSet.not_computable_realization, fun j ↦ ?_⟩
  rw [physicalLevelSet_minskyEta3DynamicLevelSet, ncard_boolLevelSet_minskyEta3_true]

/-- The flattened observable firing bitstream of `minskyEta3DynamicLevelSet` is Turing
incomputable. -/
theorem not_computable_flattenedRealization_minskyEta3DynamicLevelSet :
    ¬ Computable minskyEta3DynamicLevelSet.flattenedRealization :=
  minskyEta3DynamicLevelSet.not_computable_flattenedRealization

end MinskyCircuitSection

end Papers.arxiv_2602_22530
