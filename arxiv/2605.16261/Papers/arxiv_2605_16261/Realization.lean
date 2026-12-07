module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Milovanov, "Limit on the
   computational power of $\mathrm{C}$-random strings", arXiv:2605.16261v2,
   https://arxiv.org/abs/2605.16261v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16261.FighterAccounting
import Mathlib.Computability.Primrec.List

/-!
# Realization Lemma, Eligibility, and Lower-Level Freeze (`arXiv:2605.16261`, §3.2–3.3)

This module proves:

1. **Realization Volume Bound (`ncard_fighterU_le_two_pow_add`)**: for `d ≥ dRes` and any eligible
   level `l` (`n = levelN l`), at most `2 ^ (2 ^ n + cRealVol)` strings satisfy
   `C_{U_d}(y) ≤ 2^n + d` (with `cRealVol` independent of `d` and `l`).
2. **Complexity Translation (`complexity_baseV_le_of_fighterU_le`)** and **Realization Lemma
   (`lemma:realization`, `realization_lemma`)**: for `d ≥ max dKey (max dRes dReal)` and any
   eligible level `l`, every string `y` with `C_{U_d}(y) ≤ 2^n + d` satisfies
   `C_V(y) ≤ 2^n + Nat.sqrt d`; consequently, if a slot `(x, q)` accumulates at least
   `algAStep n (lastPairStep n) x (q - d)` distinct `U_d`-simple extensions of length `≤ 2^n + d`,
   then `C_V(x) ≤ q - d / 2`.
3. **Level Eligibility and Freeze (`exists_eligible_level_of_desc`, `level_le_lastPairStep_levelN`,
   `processLevelStep_eq_self_of_lt_after_lastPairStep`)**: every `OracleMachineDesc` occurs at an
   eligible level `l ≤ lastPairStep (levelN l)`, and strictly after `lastPairStep (levelN l)` no
   lower level `l' < l` ever acts.

## Main definitions

* `Papers.«arxiv-2605.16261».cRealVol`, `dReal`: realization volume and shift constants.

## Main results

* `Papers.«arxiv-2605.16261».complexity_baseV_le_of_fighterU_le`: `U_d` to `baseV` translation.
* `Papers.«arxiv-2605.16261».realization_lemma`: Lemma `lemma:realization`.
* `Papers.«arxiv-2605.16261».exists_eligible_level_of_desc`: eligible diagonalization levels.
* `Papers.«arxiv-2605.16261».level_le_lastPairStep_levelN`: active-window lower bound.
-/

public section

namespace Papers.arxiv_2605_16261

open Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Encodable Nat.Partrec

/-! ### Volume bound at scale `2 ^ levelN l + d` -/

/-- Additive volume constant for strings of `U_d`-complexity at most `2^n + d`. -/
@[expose] noncomputable def cRealVol : ℕ :=
  (3 + 2 * cExp).size

/-- At any eligible level `l` (`n = levelN l`) and `d ≥ dRes`, no directive in `fighterDirs d t`
has target complexity strictly between `2^n - 1` and `2^n + d`, and any directive at `2^n + d`
must be a Type-2 Fuel directive of level `l`. -/
theorem fighterDirs_gap_and_top {d l t : ℕ} {e : DirEntry}
    (hel : levelEligible d l = true) (he : e ∈ fighterDirs d t)
    (hge : 2 ^ levelN l ≤ e.2.2) (hle : e.2.2 ≤ 2 ^ levelN l + d) :
    e.1 = (2, l) ∧ e.2.2 = 2 ^ levelN l + d := by
  obtain ⟨hel', hbr⟩ := mem_fighterDirs_spec he
  have hs := levelEligible_spec hel
  have hs' := levelEligible_spec hel'
  have h1le_n : 4 ≤ levelN l := by
    have h2 : 2 ≤ 2 * l := by omega
    calc 4 = tower 2 := by rw [tower_succ, tower_succ, tower_zero]; decide
      _ ≤ tower (2 * l) := tower_strictMono.monotone h2
  have hn_le_log : levelN l ≤ levelN l ^ Nat.log 2 (levelN l) := by
    have hlog1 : 1 ≤ Nat.log 2 (levelN l) :=
      Nat.le_log_of_pow_le (by decide) (by omega)
    calc levelN l = levelN l ^ 1 := (pow_one _).symm
      _ ≤ levelN l ^ Nat.log 2 (levelN l) := Nat.pow_le_pow_right (by omega) hlog1
  have hl_eq : e.1.2 = l := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have htop : e.2.2 ≤ 2 ^ levelN e.1.2 + d := by
        rcases hbr with ⟨_, hq⟩ | ⟨_, hq⟩ | ⟨_, _, hhi, _⟩
        · rw [hq, levelM_eq]; have := Nat.lt_two_pow_self (n := levelN e.1.2); omega
        · omega
        · omega
      have htow : 2 ^ levelN e.1.2 ≤ tower (2 * l - 1) := by
        rw [levelN_eq, ← tower_succ]
        exact tower_strictMono.monotone (by omega)
      have := Nat.lt_two_pow_self (n := levelN l)
      omega
    · have hbot : levelM d e.1.2 ≤ e.2.2 := by
        rcases hbr with ⟨_, hq⟩ | ⟨_, hq⟩ | ⟨_, hlo, _, _⟩
        · omega
        · rw [hq, levelM_eq]; have := Nat.lt_two_pow_self (n := levelN e.1.2); omega
        · omega
      have htow : 2 ^ levelN l ≤ tower (2 * e.1.2 - 1) := by
        rw [levelN_eq, ← tower_succ]
        exact tower_strictMono.monotone (by omega)
      have hbig : 2 ^ levelN l + d < levelM d e.1.2 := by
        rw [levelM_eq]; omega
      omega
  rw [hl_eq] at hbr
  rcases hbr with ⟨h1, hq⟩ | ⟨h2, hq⟩ | ⟨_, _, hhi, _⟩
  · rw [levelM_eq] at hq; omega
  · exact ⟨Prod.ext h2 hl_eq, hq⟩
  · omega

/-- **Volume Bound for `fighterU d`**: for `d ≥ dRes` and any eligible level `l` (`n = levelN l`),
the set `{y | (fighterU d).complexity y ≤ 2 ^ n + d}` is finite and has cardinality strictly less
than `2 ^ (2 ^ n + cRealVol)`. -/
theorem ncard_fighterU_le_two_pow_add {d l : ℕ} (hd : dRes ≤ d) (hel : levelEligible d l = true) :
    let n := levelN l
    let S := {y : List Bool | (fighterU d).complexity y ≤ 2 ^ n + d}
    S.Finite ∧ S.ncard < 2 ^ (2 ^ n + cRealVol) := by
  classical
  have hd1 : 1 ≤ d := le_trans (by decide : 1 ≤ 5) (le_trans (le_max_left _ _) hd)
  set n := levelN l
  set S : Set (List Bool) := {y | (fighterU d).complexity y ≤ 2 ^ n + d}
  set S_V : Set (List Bool) := simpleStrings baseV (2 ^ n)
  set S_lt : Set (List Bool) := simpleStrings (fighterG d) (2 ^ n - 1)
  set S_F : Set (List Bool) := {y | ∃ t, ((2, l), (y, 2 ^ n + d)) ∈ fighterDirs d t}
  have h2n_pos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hSF_sub_G : S_F ⊆ simpleStrings (fighterG d) (2 ^ n + d - 1) := by
    rintro y ⟨t, ht⟩
    obtain ⟨p, hplen, hprod⟩ := exists_fighterG_produces_of_mem_fighterDirs (by omega) ht
      (length_dirsOfLen_le hd t (2 ^ n + d))
    change (fighterG d).ecomplexity y ≤ (2 ^ n + d - 1 : ℕ)
    exact (ecomplexity_le_length hprod).trans (by rw [hplen])
  have hSF_fin : S_F.Finite :=
    (finite_and_ncard_simpleStrings_lt (fighterG d) (2 ^ n + d - 1)).1.subset hSF_sub_G
  have hSF_card : S_F.ncard ≤ 2 * cExp * 2 ^ (2 ^ n) := by
    have hch : ∀ y ∈ hSF_fin.toFinset, ∃ t, ((2, l), (y, 2 ^ n + d)) ∈ fighterDirs d t :=
      fun y hy ↦ hSF_fin.mem_toFinset.mp hy
    choose Tof hTof using hch
    let Tmax := hSF_fin.toFinset.sup fun y ↦ if hy : y ∈ hSF_fin.toFinset then Tof y hy else 0
    set L2 := (fighterDirs d Tmax).filter fun e ↦ decide (e.1.1 = 2 ∧ e.1.2 = l)
    have hsubL : S_F ⊆ ↑((L2.map fun e ↦ e.2.1).toFinset) := by
      intro y hy
      have hmem : y ∈ hSF_fin.toFinset := hSF_fin.mem_toFinset.mpr hy
      have hleT : Tof y hmem ≤ Tmax := by
        have hsup :=
          Finset.le_sup (f := fun y ↦ if hy : y ∈ hSF_fin.toFinset then Tof y hy else 0) hmem
        simpa only [hmem, ↓reduceDIte] using hsup
      have hdir : ((2, l), (y, 2 ^ n + d)) ∈ fighterDirs d Tmax :=
        (fighterDirs_prefix hleT).subset (hTof y hmem)
      rw [Finset.mem_coe, List.mem_toFinset, List.mem_map]
      exact ⟨((2, l), (y, 2 ^ n + d)), List.mem_filter.mpr ⟨hdir, by simp⟩, rfl⟩
    calc S_F.ncard
        ≤ (↑((L2.map fun e ↦ e.2.1).toFinset) : Set (List Bool)).ncard :=
          Set.ncard_le_ncard hsubL (Finset.finite_toSet _)
      _ = (L2.map fun e ↦ e.2.1).toFinset.card := Set.ncard_coe_finset _
      _ ≤ (L2.map fun e ↦ e.2.1).length := List.toFinset_card_le _
      _ = L2.length := List.length_map _
      _ ≤ 2 * cExp * 2 ^ (2 ^ n) := length_filter_fuel_le d Tmax l
  have hS_sub : S ⊆ S_V ∪ (S_lt ∪ S_F) := by
    intro y hy
    have hle := (complexity_universalMachineStructure_le_iff hd1
      (ecomplexity_baseV_ne_top y)).mp hy
    rcases hle with hV | ⟨_, p, hplen, hprod⟩
    · left
      change baseV.ecomplexity y ≤ (2 ^ n : ℕ)
      rw [← natCast_complexity_baseV]; exact_mod_cast (show baseV.complexity y ≤ 2 ^ n by omega)
    · right
      by_cases hlt : p.length + 1 < 2 ^ n
      · left
        change (fighterG d).ecomplexity y ≤ (2 ^ n - 1 : ℕ)
        exact (ecomplexity_le_length hprod).trans
          (by exact_mod_cast (show p.length ≤ 2 ^ n - 1 by omega))
      · right
        obtain ⟨t, dType, l', hdir⟩ := exists_mem_fighterDirs_of_fighterG_produces hprod
        have hge' : 2 ^ levelN l ≤ ((dType, l'), (y, p.length + 1)).2.2 := by
          change 2 ^ n ≤ p.length + 1; omega
        have hle' : ((dType, l'), (y, p.length + 1)).2.2 ≤ 2 ^ levelN l + d := by
          change p.length + 1 ≤ 2 ^ n + d; omega
        have hgap := fighterDirs_gap_and_top hel hdir hge' hle'
        dsimp only at hgap
        rw [Prod.mk.injEq] at hgap
        obtain ⟨⟨rfl, rfl⟩, hqeq⟩ := hgap
        exact ⟨t, hqeq ▸ hdir⟩
  have hSV := finite_and_ncard_simpleStrings_lt baseV (2 ^ n)
  have hSlt := finite_and_ncard_simpleStrings_lt (fighterG d) (2 ^ n - 1)
  have hfinU : (S_V ∪ (S_lt ∪ S_F)).Finite := hSV.1.union (hSlt.1.union hSF_fin)
  refine ⟨hfinU.subset hS_sub, ?_⟩
  have hcard1 := Set.ncard_le_ncard hS_sub hfinU
  have hcard2 := (Set.ncard_union_le S_V (S_lt ∪ S_F)).trans
    (Nat.add_le_add_left (Set.ncard_union_le S_lt S_F) _)
  have hSlt_lt : S_lt.ncard < 2 ^ (2 ^ n) := by
    have : 2 ^ n - 1 + 1 = 2 ^ n := by omega
    simpa [this] using hSlt.2
  have hSV_lt : S_V.ncard < 2 * 2 ^ (2 ^ n) := by
    simpa [pow_succ'] using hSV.2
  have hsum_lt : S.ncard < (3 + 2 * cExp) * 2 ^ (2 ^ n) := by
    calc S.ncard ≤ S_V.ncard + (S_lt.ncard + S_F.ncard) := hcard1.trans hcard2
      _ < 2 * 2 ^ (2 ^ n) + (2 ^ (2 ^ n) + 2 * cExp * 2 ^ (2 ^ n)) := by omega
      _ = (3 + 2 * cExp) * 2 ^ (2 ^ n) := by ring
  have hsz : 3 + 2 * cExp ≤ 2 ^ cRealVol := le_of_lt (Nat.lt_size_self _)
  calc S.ncard < (3 + 2 * cExp) * 2 ^ (2 ^ n) := hsum_lt
    _ ≤ 2 ^ cRealVol * 2 ^ (2 ^ n) := Nat.mul_le_mul_right _ hsz
    _ = 2 ^ (2 ^ n + cRealVol) := by rw [← pow_add, add_comm]

/-! ### Uniform decoder and complexity translation -/

private def dedupAppend (prev add : List (List Bool)) : List (List Bool) :=
  add.foldl (fun acc x ↦ if x ∈ acc then acc else acc ++ [x]) prev

private theorem primrec₂_dedupAppend : Primrec₂ dedupAppend := by
  have hstep : Primrec₂ fun (_ : List (List Bool) × List (List Bool))
      (ax : List (List Bool) × List Bool) ↦
      if ax.2 ∈ ax.1 then ax.1 else ax.1 ++ [ax.2] :=
    Primrec₂.mk <| Primrec.ite
      (primrecRel_list_mem.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))
      (Primrec.fst.comp Primrec.snd)
      (Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.const [])))
  exact Primrec₂.mk <| (Primrec.list_foldl Primrec.snd Primrec.fst hstep).of_eq fun _ ↦ rfl

private theorem dedupAppend_prefix (prev add : List (List Bool)) :
    prev <+: dedupAppend prev add := by
  induction add generalizing prev with
  | nil => exact List.prefix_refl _
  | cons hd tl ih =>
    dsimp only [dedupAppend] at ih ⊢
    rw [List.foldl_cons]
    split_ifs
    · exact ih prev
    · exact (List.prefix_append prev [hd]).trans (ih (prev ++ [hd]))

private theorem mem_dedupAppend_iff (prev add : List (List Bool)) (x : List Bool) :
    x ∈ dedupAppend prev add ↔ x ∈ prev ∨ x ∈ add := by
  induction add generalizing prev with
  | nil => simp [dedupAppend]
  | cons hd tl ih =>
    dsimp only [dedupAppend] at ih ⊢
    rw [List.foldl_cons, ih]
    by_cases h : hd ∈ prev
    · simp only [h, ↓reduceIte, List.mem_cons]
      exact ⟨fun h1 ↦ h1.elim Or.inl (fun h2 ↦ Or.inr (Or.inr h2)),
        fun h1 ↦ h1.elim Or.inl fun h2 ↦ h2.elim (fun heq ↦ Or.inl (heq ▸ h)) Or.inr⟩
    · simp only [h, ↓reduceIte, List.mem_append, List.mem_cons]
      tauto

private theorem nodup_dedupAppend {prev : List (List Bool)} (hnd : prev.Nodup)
    (add : List (List Bool)) : (dedupAppend prev add).Nodup := by
  induction add generalizing prev with
  | nil => exact hnd
  | cons hd tl ih =>
    dsimp only [dedupAppend] at ih ⊢
    rw [List.foldl_cons]
    by_cases h : hd ∈ prev
    · simp only [h, ↓reduceIte]; exact ih hnd
    · simp only [h, ↓reduceIte]
      refine ih (List.nodup_append.mpr ⟨hnd, List.nodup_singleton hd, fun a ha b hb heq ↦ ?_⟩)
      rw [List.mem_singleton.mp hb] at heq; exact h (heq ▸ ha)

private noncomputable def realEnumList (d N : ℕ) : ℕ → List (List Bool)
  | 0 => []
  | t + 1 =>
    let addV := (baseVTable (t + 1)).flatMap fun p ↦ if p.2 ≤ N then [p.1] else []
    let addG := (fighterDirs d (t + 1)).flatMap fun e ↦ if e.2.2 ≤ N + d then [e.2.1] else []
    dedupAppend (realEnumList d N t) (addV ++ addG)

private theorem primrec_realEnumList :
    Primrec fun arg : (ℕ × ℕ) × ℕ ↦ realEnumList arg.1.1 arg.1.2 arg.2 := by
  let A := ℕ × ℕ
  have haddV : Primrec fun p : A × (ℕ × List (List Bool)) ↦
      (baseVTable (p.2.1 + 1)).flatMap fun q ↦ if q.2 ≤ p.1.2 then [q.1] else [] :=
    Primrec.list_flatMap
      (primrec_baseVTable.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec₂.mk <| Primrec.ite
        (Primrec.nat_le.comp (Primrec.snd.comp Primrec.snd)
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.const []))
        (Primrec.const []))
  have haddG : Primrec fun p : A × (ℕ × List (List Bool)) ↦
      (fighterDirs p.1.1 (p.2.1 + 1)).flatMap fun e ↦
        if e.2.2 ≤ p.1.2 + p.1.1 then [e.2.1] else [] :=
    Primrec.list_flatMap
      (primrec₂_fighterDirs.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec₂.mk <| Primrec.ite
        (Primrec.nat_le.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.nat_add.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
        (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.const []))
        (Primrec.const []))
  have hstep : Primrec₂ fun (a : A) (tL : ℕ × List (List Bool)) ↦
      dedupAppend tL.2
        (((baseVTable (tL.1 + 1)).flatMap fun q ↦ if q.2 ≤ a.2 then [q.1] else []) ++
         ((fighterDirs a.1 (tL.1 + 1)).flatMap fun e ↦
            if e.2.2 ≤ a.2 + a.1 then [e.2.1] else [])) :=
    Primrec₂.mk <| primrec₂_dedupAppend.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.list_append.comp haddV haddG)
  exact ((Primrec.nat_rec (Primrec.const ([] : List (List Bool))) hstep).comp
    Primrec.fst Primrec.snd).of_eq fun arg ↦ by
    rcases arg with ⟨⟨d, N⟩, t⟩
    induction t with
    | zero => rfl
    | succ t ih =>
      change dedupAppend _ _ = realEnumList d N (t + 1)
      rw [ih, realEnumList]

private theorem realEnumList_prefix {d N t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    realEnumList d N t₁ <+: realEnumList d N t₂ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction k with
  | zero => exact List.prefix_refl _
  | succ k ih => exact ih.trans (dedupAppend_prefix _ _)

private theorem nodup_realEnumList (d N t : ℕ) : (realEnumList d N t).Nodup := by
  induction t with
  | zero => exact List.nodup_nil
  | succ t ih => exact nodup_dedupAppend ih _

private theorem mem_realEnumList_iff {d N t : ℕ} {y : List Bool} :
    y ∈ realEnumList d N t ↔
      (∃ k ≤ N, (y, k) ∈ baseVTable t) ∨ (∃ e ∈ fighterDirs d t, e.2.2 ≤ N + d ∧ e.2.1 = y) := by
  induction t with
  | zero =>
    simp only [realEnumList, List.not_mem_nil, false_iff, not_or, not_exists, not_and]
    refine ⟨fun k _ hmem ↦ ?_,
      fun e he _ _ ↦ by simp [fighterDirs_eq, fighterState_zero] at he⟩
    obtain ⟨s, hs, _⟩ := mem_baseVTable_iff.mp hmem
    omega
  | succ t ih =>
    rw [realEnumList, mem_dedupAppend_iff, ih, List.mem_append, List.mem_flatMap, List.mem_flatMap]
    constructor
    · rintro ((⟨k, hk, hmem⟩ | ⟨e, he, hle, rfl⟩) |
        (⟨p, hp, hmem⟩ | ⟨e, he, hmem⟩))
      · exact Or.inl ⟨k, hk, (baseVTable_prefix t.le_succ).subset hmem⟩
      · exact Or.inr ⟨e, (fighterDirs_prefix_step d t).subset he, hle, rfl⟩
      · split_ifs at hmem with hle
        · simp only [List.mem_singleton] at hmem; subst hmem; exact Or.inl ⟨p.2, hle, hp⟩
        · simp at hmem
      · split_ifs at hmem with hle
        · simp only [List.mem_singleton] at hmem; exact Or.inr ⟨e, he, hle, hmem.symm⟩
        · simp at hmem
    · rintro (⟨k, hk, hmem⟩ | ⟨e, he, hle, rfl⟩)
      · exact Or.inr (Or.inl ⟨(y, k), hmem, by simp [hk]⟩)
      · exact Or.inr (Or.inr ⟨e, he, by simp [hle]⟩)

private noncomputable def realizationDec (prog : List Bool) : Part (List Bool) :=
  ((decodeSelfDelimiting? prog : Option (List Bool × List Bool)) :
      Part (List Bool × List Bool)).bind fun dr ↦
      let d := bitsToNat dr.1
      let N := dr.2.length - cRealVol
      let idx := bitsToNat dr.2
      (Nat.rfind fun t ↦ Part.some (decide (idx < (realEnumList d N t).length))).map fun t ↦
        (realEnumList d N t)[idx]?.getD []

private theorem partrec_realizationDec : Partrec realizationDec := by
  have hopt : Partrec fun prog : List Bool ↦
      ((decodeSelfDelimiting? prog : Option (List Bool × List Bool)) :
        Part (List Bool × List Bool)) :=
    Computable.ofOption primrec_decodeSelfDelimiting?.to_comp
  have hd : Primrec fun arg : List Bool × (List Bool × List Bool) ↦ bitsToNat arg.2.1 :=
    primrec_bitsToNat.comp (Primrec.fst.comp Primrec.snd)
  have hN : Primrec fun arg : List Bool × (List Bool × List Bool) ↦ arg.2.2.length - cRealVol :=
    Primrec.nat_sub.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.const cRealVol)
  have hidx : Primrec fun arg : List Bool × (List Bool × List Bool) ↦ bitsToNat arg.2.2 :=
    primrec_bitsToNat.comp (Primrec.snd.comp Primrec.snd)
  have hfind : Partrec fun arg : List Bool × (List Bool × List Bool) ↦
      Nat.rfind fun t ↦
        Part.some (decide (bitsToNat arg.2.2 <
          (realEnumList (bitsToNat arg.2.1) (arg.2.2.length - cRealVol) t).length)) :=
    Partrec.rfind (primrec_decide_of_pred (Primrec.nat_lt.comp (hidx.comp Primrec.fst)
      (Primrec.list_length.comp (primrec_realEnumList.comp
        (Primrec.pair (Primrec.pair (hd.comp Primrec.fst) (hN.comp Primrec.fst))
          Primrec.snd))))).to_comp
  have hpost : Primrec fun arg : (List Bool × (List Bool × List Bool)) × ℕ ↦
      (realEnumList (bitsToNat arg.1.2.1) (arg.1.2.2.length - cRealVol) arg.2)[
        bitsToNat arg.1.2.2]?.getD [] :=
    Primrec.option_getD.comp
      (Primrec.list_getElem?.comp
        (primrec_realEnumList.comp
          (Primrec.pair (Primrec.pair (hd.comp Primrec.fst) (hN.comp Primrec.fst)) Primrec.snd))
        (hidx.comp Primrec.fst))
      (Primrec.const [])
  exact Partrec.bind hopt (Partrec.map hfind hpost.to_comp.to₂)

private noncomputable def cRealDec : ℕ :=
  Classical.choose (exists_complexity_baseV_le_of_partrec partrec_realizationDec)

private theorem complexity_baseV_le_of_mem_realizationDec {p y : List Bool}
    (h : y ∈ realizationDec p) : baseV.complexity y ≤ p.length + cRealDec :=
  Classical.choose_spec (exists_complexity_baseV_le_of_partrec partrec_realizationDec) p y h

/-- Realization shift threshold `dReal`: guarantees `d.size + 2 * d.size.size + 1 + cRealVol +
cRealDec ≤ Nat.sqrt d` for every `d ≥ dReal`. -/
noncomputable def dReal : ℕ :=
  (max (Classical.choose (exists_quad_size_lt 1 (cRealVol + cRealDec + 30))) 4) ^ 2

private theorem real_overhead_le_sqrt {d : ℕ} (hd : dReal ≤ d) :
    d.size + 2 * d.size.size + 1 + cRealVol + cRealDec ≤ Nat.sqrt d := by
  set Nq := Classical.choose (exists_quad_size_lt 1 (cRealVol + cRealDec + 30))
  have hNq := Classical.choose_spec (exists_quad_size_lt 1 (cRealVol + cRealDec + 30))
  set k := Nat.sqrt d
  have hk_ge : max Nq 4 ≤ k := Nat.le_sqrt.mpr (by rw [← sq]; exact hd)
  have hk4 : 4 ≤ k := le_trans (le_max_right _ _) hk_ge
  have hkNq : Nq ≤ k := le_trans (le_max_left _ _) hk_ge
  have hquad : k.size ^ 2 + (cRealVol + cRealDec + 30) < k / 2 := by
    simpa only [one_mul] using hNq k hkNq
  have hd_lt : d < 2 ^ (2 * k.size + 2) := by
    have h1 : d < (k + 1) * (k + 1) := Nat.lt_succ_sqrt d
    have h2 : k + 1 ≤ 2 * k := by omega
    have h3 : k < 2 ^ k.size := Nat.lt_size_self k
    have h4 : (2 * k) * (2 * k) < 4 * (2 ^ k.size * 2 ^ k.size) := by nlinarith
    have h5 : 4 * (2 ^ k.size * 2 ^ k.size) = 2 ^ (2 * k.size + 2) := by
      rw [← pow_add, show 4 = 2 ^ 2 by decide, ← pow_add]; congr 1; omega
    have h6 : (k + 1) * (k + 1) ≤ (2 * k) * (2 * k) := Nat.mul_le_mul h2 h2
    omega
  have hdsz : d.size ≤ 2 * k.size + 2 := Nat.size_le.mpr hd_lt
  have hdssz : d.size.size ≤ d.size := Nat.size_le.mpr Nat.lt_two_pow_self
  have hlin : 6 * k.size ≤ k.size ^ 2 + 9 := by
    zify; nlinarith [sq_nonneg ((k.size : ℤ) - 3)]
  omega

private theorem bitsToNat_append_replicate_false' (L : List Bool) (k : ℕ) :
    bitsToNat (L ++ List.replicate k false) = bitsToNat L := by
  rw [bitsToNat_eq, bitsToNat_eq, List.foldr_append]
  have hzero : (List.replicate k false).foldr Nat.bit 0 = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, ih]
  rw [hzero]

/-- **Complexity Translation (`fighterU d` to `baseV`)**: for `d ≥ max dRes dReal` and any eligible
level `l` (`n = levelN l`), every string `y` satisfying `(fighterU d).complexity y ≤ 2 ^ n + d`
also satisfies `baseV.complexity y ≤ 2 ^ n + Nat.sqrt d`. -/
theorem complexity_baseV_le_of_fighterU_le {d l : ℕ} {y : List Bool}
    (hdRes : dRes ≤ d) (hdReal : dReal ≤ d) (hel : levelEligible d l = true)
    (hy : (fighterU d).complexity y ≤ 2 ^ levelN l + d) :
    baseV.complexity y ≤ 2 ^ levelN l + Nat.sqrt d := by
  classical
  have hd1 : 1 ≤ d := le_trans (by decide : 1 ≤ 5) (le_trans (le_max_left _ _) hdRes)
  set n := levelN l
  have hvol := ncard_fighterU_le_two_pow_add hdRes hel
  have hy_in_enum : ∃ t, y ∈ realEnumList d (2 ^ n) t := by
    have hle := (complexity_universalMachineStructure_le_iff hd1 (ecomplexity_baseV_ne_top y)).mp hy
    rcases hle with hV | ⟨_, p, hplen, hprod⟩
    · obtain ⟨t, k, hk, hmem⟩ :=
        exists_mem_baseVTable_of_complexity_le (show baseV.complexity y ≤ 2 ^ n by omega)
      exact ⟨t, mem_realEnumList_iff.mpr (Or.inl ⟨k, hk, hmem⟩)⟩
    · obtain ⟨t, dType, l', hdir⟩ := exists_mem_fighterDirs_of_fighterG_produces hprod
      exact ⟨t, mem_realEnumList_iff.mpr (Or.inr ⟨_, hdir, by dsimp only; omega, rfl⟩)⟩
  obtain ⟨t₀, ht₀⟩ := hy_in_enum
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem ht₀
  have hlen_lt : (realEnumList d (2 ^ n) t₀).length < 2 ^ (2 ^ n + cRealVol) := by
    have hsub : (↑(realEnumList d (2 ^ n) t₀).toFinset : Set (List Bool)) ⊆
        {z | (fighterU d).complexity z ≤ 2 ^ n + d} := by
      intro z hz
      rw [Finset.mem_coe, List.mem_toFinset, mem_realEnumList_iff] at hz
      rcases hz with ⟨k, hk, hmem⟩ | ⟨e, he, hle, rfl⟩
      · have hcv := (complexity_le_of_mem_baseVTable hmem).trans hk
        exact (complexity_universalMachineStructure_le_iff hd1 (ecomplexity_baseV_ne_top z)).mpr
          (Or.inl (by omega))
      · rcases e with ⟨⟨dType, l'⟩, ⟨z', q'⟩⟩
        dsimp only at hle ⊢
        exact (complexity_fighterU_le_of_mem_fighterDirs hdRes he).trans hle
    have hnc := (Set.ncard_le_ncard hsub hvol.1).trans_lt hvol.2
    rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup (nodup_realEnumList d (2 ^ n) t₀)] at hnc
    exact hnc
  have hidx_bound : idx < 2 ^ (2 ^ n + cRealVol) := lt_trans hidx_lt hlen_lt
  have hidx_bits_le : (natBits idx).length ≤ 2 ^ n + cRealVol := by
    rw [length_natBits]; exact Nat.size_le.mpr hidx_bound
  let idxBits : List Bool :=
    natBits idx ++ List.replicate (2 ^ n + cRealVol - (natBits idx).length) false
  have hidxBits_len : idxBits.length = 2 ^ n + cRealVol := by
    simp only [idxBits, List.length_append, List.length_replicate]; omega
  have hidxBits_val : bitsToNat idxBits = idx := by
    simpa [idxBits, bitsToNat_natBits] using bitsToNat_append_replicate_false' (natBits idx) _
  let prog := selfDelimitingCode (natBits d) ++ idxBits
  have hex : ∃ t, idx < (realEnumList d (2 ^ n) t).length := ⟨t₀, hidx_lt⟩
  let t₁ := Nat.find hex
  have ht₁_lt : idx < (realEnumList d (2 ^ n) t₁).length := Nat.find_spec hex
  have hy_eq : (realEnumList d (2 ^ n) t₁)[idx]?.getD [] = y := by
    have hmax := max t₀ t₁
    obtain ⟨r₀, hr₀⟩ := realEnumList_prefix (d := d) (N := 2 ^ n) (Nat.le_max_left t₀ t₁)
    obtain ⟨r₁, hr₁⟩ := realEnumList_prefix (d := d) (N := 2 ^ n) (Nat.le_max_right t₀ t₁)
    have h1 : (realEnumList d (2 ^ n) (max t₀ t₁))[idx]? = some y := by
      rw [← hr₀, List.getElem?_append_left hidx_lt, List.getElem?_eq_getElem hidx_lt, hidx_eq]
    have h2 : (realEnumList d (2 ^ n) (max t₀ t₁))[idx]? =
        some ((realEnumList d (2 ^ n) t₁)[idx]'ht₁_lt) := by
      rw [← hr₁, List.getElem?_append_left ht₁_lt, List.getElem?_eq_getElem ht₁_lt]
    rw [List.getElem?_eq_getElem ht₁_lt, Option.getD_some]
    exact Option.some.inj (h2.symm.trans h1)
  have hmem_dec : y ∈ realizationDec prog := by
    simp only [realizationDec, prog, Part.mem_bind_iff, Part.mem_coe, Option.mem_def,
      Part.mem_map_iff]
    refine ⟨(natBits d, idxBits), decodeSelfDelimiting?_selfDelimitingCode_append _ _, t₁, ?_, ?_⟩
    · simp only [bitsToNat_natBits, hidxBits_len, hidxBits_val, Nat.add_sub_cancel]
      refine (Nat.mem_rfind
        (p := fun t ↦ Part.some (decide (idx < (realEnumList d (2 ^ n) t).length)))
        (n := t₁)).mpr ⟨by simp [ht₁_lt], fun {j} hj ↦ ?_⟩
      rw [Part.mem_some_iff, eq_comm, decide_eq_false_iff_not]
      exact Nat.find_min hex hj
    · simp only [bitsToNat_natBits, hidxBits_len, hidxBits_val, Nat.add_sub_cancel, hy_eq]
  have hcv := complexity_baseV_le_of_mem_realizationDec hmem_dec
  have hsd : (selfDelimitingCode (natBits d)).length ≤ d.size + 2 * d.size.size + 1 := by
    rw [length_selfDelimitingCode, length_natBits]; omega
  have hover := real_overhead_le_sqrt hdReal
  have hplen : prog.length = (selfDelimitingCode (natBits d)).length + (2 ^ n + cRealVol) := by
    simp [prog, hidxBits_len]
  omega

/-- **Realization Lemma (`lemma:realization`)** (`arXiv:2605.16261`, §3.2):
for `d ≥ max dKey (max dRes dReal)`, eligible level `l` (`n = levelN l`), and mutable slot
`(x, q) ∈ levelSlots d l`, if at least `algAStep n (lastPairStep n) x (q - d)` distinct suffixes
`s` satisfy `C_{U_d}(⟨⟨x, q - d, w_n⟩, s⟩) ≤ 2^n + d`, then `C_V(x) ≤ q - d / 2`. -/
theorem realization_lemma {d l q : ℕ} {x : List Bool}
    (hdKey : dKey ≤ d) (hdRes : dRes ≤ d) (hdReal : dReal ≤ d)
    (hel : levelEligible d l = true) (hslot : (x, q) ∈ levelSlots d l)
    (hcnt : algAStep (levelN l) (lastPairStep (levelN l)) x (q - d) ≤
      ({s : List Bool |
        (fighterU d).complexity (bitPair (bitPair3 x (natBits (q - d)) (wPair (levelN l))) s) ≤
          2 ^ levelN l + d}).ncard) :
    baseV.complexity x ≤ q - d / 2 := by
  have hs := levelEligible_spec hel
  have hms := mem_levelSlots_iff.mp hslot
  set n := levelN l
  have hnq : n ≤ q - d := by rw [levelM_eq] at hms; omega
  have hqlt : q - d < n ^ Nat.log 2 n := by rw [levelMaxQ_eq] at hs; omega
  have hxlen : x.length ≤ n ^ Nat.log 2 n := by rw [levelMaxQ_eq] at hs; omega
  have hsub : {s : List Bool |
      (fighterU d).complexity (bitPair (bitPair3 x (natBits (q - d)) (wPair n)) s) ≤ 2 ^ n + d} ⊆
      extSetRelax n (Nat.sqrt d) (bitPair3 x (natBits (q - d)) (wPair n)) := by
    intro s hs_u
    exact mem_extSetRelax.mpr (complexity_baseV_le_of_fighterU_le hdRes hdReal hel hs_u)
  have hrel_cnt : algAStep n (lastPairStep n) x (q - d) ≤
      (extSetRelax n (Nat.sqrt d) (bitPair3 x (natBits (q - d)) (wPair n))).ncard :=
    hcnt.trans (Set.ncard_le_ncard hsub (finite_and_ncard_extSetRelax_lt n (Nat.sqrt d) _).1)
  have hkey := (key_lemma_at_params (2 * l) (q - d) d x hs.2.1 hdKey hnq hqlt hxlen).2 hrel_cnt
  have hdq : d ≤ q := by rw [levelM_eq] at hms; omega
  omega

/-! ### Eligible diagonalization levels and lower-level freeze -/

/-- Every `OracleMachineDesc` occurs at some eligible level `l` (`levelEligible d l = true`). -/
theorem exists_eligible_level_of_desc (d : ℕ) (desc : OracleMachineDesc) :
    ∃ l : ℕ, enumOracleDesc l = desc ∧ levelEligible d l = true := by
  set c := desc.1.2.1
  set deg := desc.1.2.2
  obtain ⟨N_exp, hN_exp⟩ := exists_mul_pow_log_add_lt_two_pow 1 0 d
  let N_min := max (max (max nKey N_exp) (max (c + cLenV + d + 4) (2 ^ (2 * deg + 2)))) 16
  let L₀ := max (max 2 (d + 4)) (max cLenV N_min)
  obtain ⟨l, hl_ge, hdesc⟩ := exists_ge_enumOracleDesc_eq desc L₀
  refine ⟨l, hdesc, ?_⟩
  have hl1 : 1 ≤ l := by omega
  have h2lm1 : 2 * l - 1 ≥ L₀ := by omega
  have htow_prev : L₀ < tower (2 * l - 1) := lt_of_le_of_lt h2lm1 (lt_tower (2 * l - 1))
  have htow_eq : levelN l = 2 ^ tower (2 * l - 1) := by
    rw [levelN_eq, ← tower_succ]; congr 1; omega
  have hn_ge_L₀ : L₀ < levelN l := lt_trans htow_prev (by rw [htow_eq]; exact Nat.lt_two_pow_self)
  have h1 : 1 ≤ l := hl1
  have h2 : nKey ≤ levelN l := by omega
  have h3 : l + cLenV ≤ levelN l := by
    have hlt := lt_tower (2 * l)
    have : l ≤ 2 * l - l := by omega
    have hprev_ge : cLenV ≤ tower (2 * l - 1) := by omega
    have h2l : 2 * l ≤ 2 * l := le_rfl
    have hpow_ge : 2 * tower (2 * l - 1) ≤ 2 ^ tower (2 * l - 1) := by
      have hm : 3 ≤ tower (2 * l - 1) := by omega
      have : ∀ m ≥ 3, 2 * m ≤ 2 ^ m := by
        intro m hm
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
        induction k with
        | zero => decide
        | succ k ih =>
          have := ih (by omega)
          rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ']; omega
      exact this _ hm
    have hl_le_prev : l ≤ tower (2 * l - 1) := by
      have := lt_tower (2 * l - 1); omega
    omega
  have h4 : tower (2 * l - 1) + d < levelN l := by
    have hm : 3 ≤ tower (2 * l - 1) := by omega
    have hd_lt_m : d < tower (2 * l - 1) := by omega
    have hpow_gt : 2 * tower (2 * l - 1) < 2 ^ tower (2 * l - 1) := by
      have : ∀ m ≥ 3, 2 * m < 2 ^ m := by
        intro m hm
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
        induction k with
        | zero => decide
        | succ k ih =>
          have := ih (by omega)
          rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ']; omega
      exact this _ hm
    rw [htow_eq]; omega
  have h5 : levelMaxQ d l < levelN l ^ Nat.log 2 (levelN l) := by
    set n := levelN l
    have hn16 : 16 ≤ n := by omega
    have hlog_ge : 2 * deg + 2 ≤ Nat.log 2 n :=
      Nat.le_log_of_pow_le (by decide) (by omega)
    have hbase : n + d + 1 ≤ n ^ 2 := by nlinarith
    have hclock : descClock desc (levelM d l) ≤ c * n ^ (2 * deg) := by
      rw [descClock_eq, levelM_eq]
      have hpow : (n + d + 1) ^ deg ≤ (n ^ 2) ^ deg := Nat.pow_le_pow_left hbase deg
      rw [← pow_mul] at hpow
      exact Nat.mul_le_mul_left c hpow
    have hmaxQ_le : levelMaxQ d l ≤ c * n ^ (2 * deg) + (1 + cLenV + d) := by
      rw [levelMaxQ_eq, levelQ_eq, hdesc]; omega
    have h1_le_pow : 1 ≤ n ^ (2 * deg) := Nat.one_le_pow _ _ (by omega)
    have hcoeff : c + (1 + cLenV + d) < n := by omega
    have hpow_lt : (c + (1 + cLenV + d)) * n ^ (2 * deg) < n ^ (2 * deg + 1) := by
      rw [pow_succ']
      exact Nat.mul_lt_mul_of_pos_right hcoeff (by omega)
    have hstep1 : c * n ^ (2 * deg) + (1 + cLenV + d) ≤ (c + (1 + cLenV + d)) * n ^ (2 * deg) := by
      rw [add_mul]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ h1_le_pow) _
    have hstep2 : n ^ (2 * deg + 1) ≤ n ^ Nat.log 2 n :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h6 : levelN l ^ Nat.log 2 (levelN l) + d < 2 ^ levelN l := by
    have := hN_exp (levelN l) (by omega)
    simpa using this
  exact levelEligible_eq_true_of h1 h2 h3 h4 h5 h6

/-- Every eligible level `l` satisfies `l ≤ lastPairStep (levelN l)`, so level `l` is included in
the loop `List.range (t + 1)` at `t = lastPairStep (levelN l)` and all subsequent steps. -/
theorem level_le_lastPairStep_levelN {d l : ℕ} (hel : levelEligible d l = true) :
    l ≤ lastPairStep (levelN l) := by
  have hs := levelEligible_spec hel
  set n := levelN l
  set T := lastPairStep n + 1
  have hlen_le : (baseVTable T).length ≤ T := by
    have : ∀ t, (baseVTable t).length ≤ t := by
      intro t
      induction t with
      | zero =>
        have hnil : baseVTable 0 = [] := by
          cases h : baseVTable 0 with
          | nil => rfl
          | cons hd tl =>
            have hmem : hd ∈ baseVTable 0 := by rw [h]; exact List.mem_cons_self
            obtain ⟨s, hs0, _⟩ := mem_baseVTable_iff.mp hmem
            omega
        simp [hnil]
      | succ t ih =>
        cases hnew : baseVTableNew t with
        | none => rw [baseVTable_succ_eq_of_none hnew]; omega
        | some p => rw [baseVTable_succ_eq_append hnew, List.length_append]; simp; omega
    exact this T
  have hsub : (allBoolLists l).toFinset ⊆ ((baseVTable T).map Prod.fst).toFinset := by
    intro x hx
    have hxlen : x.length = l := mem_allBoolLists_iff.mp (List.mem_toFinset.mp hx)
    have hcx : baseV.complexity x ≤ n :=
      (complexity_baseV_le_length_add_cLenV x).trans (by omega)
    obtain ⟨k, _, hmem⟩ := mem_baseVTable_lastPairStep_of_complexity_le hcx
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(x, k), hmem, rfl⟩)
  have hcard := Finset.card_le_card hsub
  have hnd := nodup_and_length_allBoolLists l
  rw [List.toFinset_card_of_nodup hnd.1, hnd.2] at hcard
  have hcard2 : ((baseVTable T).map Prod.fst).toFinset.card ≤ T :=
    (List.toFinset_card_le _).trans (by rw [List.length_map]; exact hlen_le)
  have hlt := Nat.lt_two_pow_self (n := l)
  omega

/-- Strictly after `lastPairStep (levelN l)`, any new `V`-event `(y_new, k_new)` leaves every lower
level `l' < l` untouched (`processLevelStep d t l' y_new k_new st = st`). -/
theorem processLevelStep_eq_self_of_lt_after_lastPairStep {d l l' t : ℕ}
    {y_new : List Bool} {k_new : ℕ} {st : FighterState}
    (hel : levelEligible d l = true) (hl' : l' < l)
    (ht : lastPairStep (levelN l) < t) (hnew : baseVTableNew t = some (y_new, k_new)) :
    processLevelStep d t l' y_new k_new st = st := by
  have hs := levelEligible_spec hel
  have hk_gt : levelN l < k_new := by
    by_contra hle
    exact no_new_pair_le_after_lastPairStep ht (by omega) hnew
  have htow : 2 ^ levelN l' ≤ tower (2 * l - 1) := by
    rw [levelN_eq, ← tower_succ]
    exact tower_strictMono.monotone (by omega)
  exact processLevelStep_of_gt_two_pow (by omega)

end Papers.arxiv_2605_16261
