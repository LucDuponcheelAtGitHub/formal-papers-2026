module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zidong Gao, Miaomiao Ren, Mengya Yue, "The
   Interval $[\mathsf{V}(S_7),\mathsf{V}(B_2^1)]$ of Semiring Varieties Has the Cardinality of
   the Continuum", arXiv:2601.07116, https://arxiv.org/abs/2601.07116. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07116.PActVertices
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# Ideal Realization Theorem for Closed Equivalence Relations on `AVertex`

Shows that any `evalQ`-compatible equivalence relation `R` on `AVertex` (`IsClosedRel R`) is
precisely `RelX (idealOfClosed hR)` for its associated ideal
`idealOfClosed hR = { w : LTerm | R (cA w) (dA w) }`. Together with `relX_c_d_iff` and
`evalQ_preserves_relX` from `PActVertices.lean`, this establishes an order isomorphism between
`IdealFL` and `evalQ`-compatible equivalence relations on `AVertex`.

## Main declarations

- `OptRel`, `IsClosedRel`, `idealOfClosed`
- `isClosedRel_relX`, `relX_le_of_closed`, `closed_le_relX`, `eq_relX_idealOfClosed`
-/

public section

namespace Papers.arxiv_2601_07116

/-- Extension of an `AVertex` relation `R` to `Option AVertex` (`none` is only related to
itself). -/
@[expose] def OptRel (R : AVertex → AVertex → Prop) :
    Option AVertex → Option AVertex → Prop
  | none, none => True
  | some a, some b => R a b
  | _, _ => False

theorem optRel_none_some {R : AVertex → AVertex → Prop} (b : AVertex) :
    ¬ OptRel R none (some b) := id

theorem optRel_some_none {R : AVertex → AVertex → Prop} (a : AVertex) :
    ¬ OptRel R (some a) none := id

theorem optRel_some_some {R : AVertex → AVertex → Prop} (a b : AVertex) :
    OptRel R (some a) (some b) ↔ R a b := Iff.rfl

/-- Equivalence relations on `AVertex` preserved by every action of `evalQ k`. -/
structure IsClosedRel (R : AVertex → AVertex → Prop) : Prop where
  /-- `R` is an equivalence relation on `AVertex`. -/
  equiv : Equivalence R
  /-- Every generator `evalQ k` maps `R`-related vertices to `OptRel R`-related outcomes. -/
  compat : ∀ (k : SigmaOp) {a b : AVertex}, R a b → OptRel R (evalQ k a) (evalQ k b)

theorem isClosedRel_relX (I : IdealFL) : IsClosedRel (RelX I) where
  equiv := Relation.EqvGen.is_equivalence _
  compat k _ _ h := evalQ_preserves_relX I k h

theorem IsClosedRel.base_eq {R : AVertex → AVertex → Prop} (hR : IsClosedRel R)
    {a b : AVertex} (hab : R a b) : a.1.base = b.1.base := by
  by_cases ha : a = starA
  · subst ha
    by_contra hne
    cases hb : b.1.base with
    | none =>
      have : b = starA := by
        rcases b with ⟨p, hwf⟩
        cases p with
        | star => rfl
        | c _ => cases hb
        | d _ => cases hb
        | m _ _ _ _ _ => cases hb
        | refine _ _ => cases hb
      rw [this] at hne
      exact hne rfl
    | some w =>
      have hc := hR.compat (.kdiff w) hab
      have hca : evalQ (.kdiff w) starA = none := by
        rw [evalQ_kdiff, starA_base]
        exact ite_eq_right_iff.mpr fun h ↦ by cases h
      have hcb : evalQ (.kdiff w) b = some starA := by
        rw [evalQ_kdiff, hb]
        exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      rw [hca, hcb] at hc
      exact absurd hc (optRel_none_some _)
  · obtain ⟨w, hw⟩ : ∃ w, a.1.base = some w := by
      rcases a with ⟨p, hwf⟩
      cases p with
      | star => exact absurd rfl ha
      | c w => exact ⟨w, rfl⟩
      | d w => exact ⟨w, rfl⟩
      | m _ w _ _ _ => exact ⟨w, rfl⟩
      | refine s _ => exact ⟨s.w, rfl⟩
    have hc := hR.compat (.kdiff w) hab
    by_cases hbw : b.1.base = some w
    · exact hw.trans hbw.symm
    · have hca : evalQ (.kdiff w) a = some starA := by
        rw [evalQ_kdiff]
        exact ite_eq_left_iff.mpr fun h ↦ absurd hw h
      have hcb : evalQ (.kdiff w) b = none := by
        rw [evalQ_kdiff]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hbw
      rw [hca, hcb] at hc
      exact absurd hc (optRel_some_none _)

/-- The `IdealFL` extracted from an `evalQ`-compatible equivalence relation `R`:
all lattice terms `w` for which `R (cA w) (dA w)`. -/
def idealOfClosed {R : AVertex → AVertex → Prop} (hR : IsClosedRel R) : IdealFL where
  carrier := { w : LTerm | R (cA w) (dA w) }
  downward := by
    intro x y hyx hx
    have hc := hR.compat (.korder x y hyx) hx
    rw [evalQ_korder, evalQ_korder, orderA_cA, orderA_dA] at hc
    exact (optRel_some_some _ _).mp hc
  sup_closed := by
    intro y z hy hz
    let w : LTerm := .sup y z
    by_cases hwy : leLTerm w y = true
    · have hc := hR.compat (.korder y w hwy) hy
      rw [evalQ_korder, evalQ_korder, orderA_cA, orderA_dA] at hc
      exact (optRel_some_some _ _).mp hc
    · by_cases hwz : leLTerm w z = true
      · have hc := hR.compat (.korder z w hwz) hz
        rw [evalQ_korder, evalQ_korder, orderA_cA, orderA_dA] at hc
        exact (optRel_some_some _ _).mp hc
      · have hcond : ChainCond w y z = true :=
          ChainCond.of_parts (leLTerm_refl w) (Bool.eq_false_iff.mpr hwy)
            (Bool.eq_false_iff.mpr hwz)
        have hstep : ∀ s : Fin 7,
            R (chainVertex w y z hcond ⟨s.1, by omega⟩)
              (chainVertex w y z hcond ⟨s.1 + 1, by omega⟩) := by
          intro s
          let st : PushStep := ⟨w, y, z, hcond, s⟩
          have hsrc : R (cA st.src) (dA st.src) := by
            dsimp only [st]
            rw [PushStep.src_mk]
            split_ifs
            · exact hy
            · exact hz
          have hc := hR.compat (.kpush st) hsrc
          rw [evalQ_kpush, evalQ_kpush, optRel_some_some, pushA_cA, pushA_dA] at hc
          exact hc
        change R (chainVertex w y z hcond 0) (chainVertex w y z hcond 7)
        exact hR.equiv.trans (hstep 0)
          (hR.equiv.trans (hstep 1)
            (hR.equiv.trans (hstep 2)
              (hR.equiv.trans (hstep 3)
                (hR.equiv.trans (hstep 4)
                  (hR.equiv.trans (hstep 5) (hstep 6))))))

theorem relX_le_of_closed {R : AVertex → AVertex → Prop} (hR : IsClosedRel R)
    {a b : AVertex} (hab : RelX (idealOfClosed hR) a b) : R a b := by
  have hEdge : ∀ {u v : AVertex}, EdgeX (idealOfClosed hR) u v → R u v := by
    intro u v huv
    induction huv with
    | cd hw => exact hw
    | @chain w y z h s hsrc =>
      let st : PushStep := ⟨w, y, z, h, s⟩
      have hsrc' : R (cA st.src) (dA st.src) := hsrc
      have hc := hR.compat (.kpush st) hsrc'
      rw [evalQ_kpush, evalQ_kpush, optRel_some_some, pushA_cA, pushA_dA] at hc
      exact hc
    | push s _ _ _ ih =>
      have hc := hR.compat (.kpush s) ih
      rw [evalQ_kpush, evalQ_kpush, optRel_some_some] at hc
      exact hc
  induction hab with
  | rel _ _ h => exact hEdge h
  | refl => exact hR.equiv.refl _
  | symm _ _ _ ih => exact hR.equiv.symm ih
  | trans _ _ _ _ _ ih1 ih2 => exact hR.equiv.trans ih1 ih2

private lemma extractOp_chainVertex_eq (w y z tgt : LTerm) (f : Fin 8 → Bool) (hf07 : f 0 = f 7)
    (k : Fin 8) (h : ChainCond w y z = true) :
    extractOp w y z tgt f (chainVertex w y z h k) = if f k then dA tgt else cA tgt := by
  fin_cases k
  · change extractOp w y z tgt f (chainVertex w y z h 0) = if f 0 then dA tgt else cA tgt
    rw [chainVertex_zero, extractOp_cA]
  · change extractOp w y z tgt f (chainVertex w y z h ⟨(0 : Fin 6).1 + 1, by omega⟩) =
      if f ⟨(0 : Fin 6).1 + 1, by omega⟩ then dA tgt else cA tgt
    rw [chainVertex_succ_mA, extractOp_mA_of_eq]
  · change extractOp w y z tgt f (chainVertex w y z h ⟨(1 : Fin 6).1 + 1, by omega⟩) =
      if f ⟨(1 : Fin 6).1 + 1, by omega⟩ then dA tgt else cA tgt
    rw [chainVertex_succ_mA, extractOp_mA_of_eq]
  · change extractOp w y z tgt f (chainVertex w y z h ⟨(2 : Fin 6).1 + 1, by omega⟩) =
      if f ⟨(2 : Fin 6).1 + 1, by omega⟩ then dA tgt else cA tgt
    rw [chainVertex_succ_mA, extractOp_mA_of_eq]
  · change extractOp w y z tgt f (chainVertex w y z h ⟨(3 : Fin 6).1 + 1, by omega⟩) =
      if f ⟨(3 : Fin 6).1 + 1, by omega⟩ then dA tgt else cA tgt
    rw [chainVertex_succ_mA, extractOp_mA_of_eq]
  · change extractOp w y z tgt f (chainVertex w y z h ⟨(4 : Fin 6).1 + 1, by omega⟩) =
      if f ⟨(4 : Fin 6).1 + 1, by omega⟩ then dA tgt else cA tgt
    rw [chainVertex_succ_mA, extractOp_mA_of_eq]
  · change extractOp w y z tgt f (chainVertex w y z h ⟨(5 : Fin 6).1 + 1, by omega⟩) =
      if f ⟨(5 : Fin 6).1 + 1, by omega⟩ then dA tgt else cA tgt
    rw [chainVertex_succ_mA, extractOp_mA_of_eq]
  · change extractOp w y z tgt f (chainVertex w y z h 7) = if f 7 then dA tgt else cA tgt
    rw [chainVertex_seven, extractOp_dA, ← hf07]

private lemma relX_chain_walk {I : IdealFL} {w y z : LTerm} (h : ChainCond w y z = true)
    (hy : y ∈ I.carrier) (hz : z ∈ I.carrier) :
    ∀ k : Fin 8, RelX I (chainVertex w y z h 0) (chainVertex w y z h k) := by
  intro k
  have hstep : ∀ s : Fin 7,
      RelX I (chainVertex w y z h ⟨s.1, by omega⟩)
        (chainVertex w y z h ⟨s.1 + 1, by omega⟩) := fun s ↦ by
    refine Relation.EqvGen.rel _ _ (EdgeX.chain h s ?_)
    split_ifs <;> assumption
  have t := @Relation.EqvGen.trans AVertex (EdgeX I)
  fin_cases k
  · exact Relation.EqvGen.refl _
  · exact hstep 0
  · exact t _ _ _ (hstep 0) (hstep 1)
  · exact t _ _ _ (t _ _ _ (hstep 0) (hstep 1)) (hstep 2)
  · exact t _ _ _ (t _ _ _ (t _ _ _ (hstep 0) (hstep 1)) (hstep 2)) (hstep 3)
  · exact t _ _ _ (t _ _ _ (t _ _ _ (t _ _ _ (hstep 0) (hstep 1)) (hstep 2)) (hstep 3)) (hstep 4)
  · exact t _ _ _
      (t _ _ _ (t _ _ _ (t _ _ _ (t _ _ _ (hstep 0) (hstep 1)) (hstep 2)) (hstep 3)) (hstep 4))
      (hstep 5)
  · exact t _ _ _
      (t _ _ _
        (t _ _ _ (t _ _ _ (t _ _ _ (t _ _ _ (hstep 0) (hstep 1)) (hstep 2)) (hstep 3)) (hstep 4))
        (hstep 5))
      (hstep 6)

private lemma chainVertex_succ (w y z : LTerm) (h : ChainCond w y z = true) (r : Fin 6) :
    chainVertex w y z h ⟨r.1 + 1, by omega⟩ = mA r w y z h := by
  fin_cases r <;> rfl

private lemma relX_chainVertex_of_closed {R : AVertex → AVertex → Prop} (hR : IsClosedRel R)
    {w y z : LTerm} (h : ChainCond w y z = true) {i j : Fin 8}
    (hRij : R (chainVertex w y z h i) (chainVertex w y z h j)) :
    RelX (idealOfClosed hR) (chainVertex w y z h i) (chainVertex w y z h j) := by
  let I := idealOfClosed hR
  have hq0_dec : ∀ (a b : Fin 8) (s : Fin 7),
      a.1 < b.1 → ¬(a.1 = 0 ∧ b.1 = 7) → a.1 ≤ s.1 → s.1 < b.1 → s.1 % 2 = 0 →
        ∃ k : Fin 4, q0Profile k a ≠ q0Profile k b := by decide
  have hq1_dec : ∀ (a b : Fin 8) (s : Fin 7),
      a.1 < b.1 → ¬(a.1 ≤ 1 ∧ 6 ≤ b.1) → a.1 ≤ s.1 → s.1 < b.1 → s.1 % 2 = 1 →
        ∃ k : Fin 3, q1Profile k a ≠ q1Profile k b := by decide
  have hq0_sep_fn : ∀ (a b : Fin 8) (k : Fin 4), q0Profile k a ≠ q0Profile k b →
      R (chainVertex w y z h a) (chainVertex w y z h b) → y ∈ I.carrier := by
    intro a b k hk hRab
    have hc := hR.compat (.kq0 k w y z h) hRab
    rw [evalQ_kq0, evalQ_kq0, optRel_some_some,
      extractOp_chainVertex_eq w y z y (q0Profile k) (q0Profile_07 k) _ h,
      extractOp_chainVertex_eq w y z y (q0Profile k) (q0Profile_07 k) _ h] at hc
    cases hka : q0Profile k a <;> cases hkb : q0Profile k b
    · exact absurd (hka.trans hkb.symm) hk
    · rw [hka, hkb] at hc; exact hc
    · rw [hka, hkb] at hc; exact hR.equiv.symm hc
    · exact absurd (hka.trans hkb.symm) hk
  have hordered : ∀ a b : Fin 8, a < b → R (chainVertex w y z h a) (chainVertex w y z h b) →
      RelX I (chainVertex w y z h a) (chainVertex w y z h b) := by
    intro a b hab hRab
    by_cases h07 : a = 0 ∧ b = 7
    · rcases h07 with ⟨rfl, rfl⟩
      have hw : w ∈ I.carrier := hRab
      exact Relation.EqvGen.rel _ _ (EdgeX.cd hw)
    · by_cases h16 : a.1 ≤ 1 ∧ 6 ≤ b.1
      · have hex0 : ∃ k : Fin 4, q0Profile k a ≠ q0Profile k b := by
          fin_cases a <;> fin_cases b <;> first | decide | (dsimp at *; omega)
        obtain ⟨k, hk⟩ := hex0
        have hyI : y ∈ I.carrier := hq0_sep_fn a b k hk hRab
        have hX0a : RelX I (cA w) (chainVertex w y z h a) := by
          have ha_cases : a = 0 ∨ a = 1 := by
            fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl | (dsimp at *; omega)
          rcases ha_cases with rfl | rfl
          · exact Relation.EqvGen.refl _
          · exact Relation.EqvGen.rel _ _ (EdgeX.chain h 0 hyI)
        have hXb7 : RelX I (chainVertex w y z h b) (dA w) := by
          have hb_cases : b = 6 ∨ b = 7 := by
            fin_cases b <;> first | exact Or.inl rfl | exact Or.inr rfl | (dsimp at *; omega)
          rcases hb_cases with rfl | rfl
          · exact Relation.EqvGen.rel _ _ (EdgeX.chain h 6 hyI)
          · exact Relation.EqvGen.refl _
        have hwI : w ∈ I.carrier :=
          hR.equiv.trans (relX_le_of_closed hR hX0a)
            (hR.equiv.trans hRab (relX_le_of_closed hR hXb7))
        exact Relation.EqvGen.trans _ _ _ hX0a.symm
          (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (EdgeX.cd hwI)) hXb7.symm)
      · have h07' : ¬(a.1 = 0 ∧ b.1 = 7) := fun ⟨h1, h2⟩ ↦ h07 ⟨Fin.ext h1, Fin.ext h2⟩
        have hq0_sep : ∀ s : Fin 7, a.1 ≤ s.1 → s.1 < b.1 → s.1 % 2 = 0 →
            y ∈ I.carrier := fun s has hsb heven ↦ by
          obtain ⟨k, hk⟩ := hq0_dec a b s hab h07' has hsb heven
          exact hq0_sep_fn a b k hk hRab
        have hq1_sep : ∀ s : Fin 7, a.1 ≤ s.1 → s.1 < b.1 → s.1 % 2 = 1 →
            z ∈ I.carrier := by
          intro s has hsb hodd
          obtain ⟨k, hk⟩ := hq1_dec a b s hab h16 has hsb hodd
          have hc := hR.compat (.kq1 k w y z h) hRab
          rw [evalQ_kq1, evalQ_kq1, optRel_some_some,
            extractOp_chainVertex_eq w y z z (q1Profile k) (q1Profile_07 k) _ h,
            extractOp_chainVertex_eq w y z z (q1Profile k) (q1Profile_07 k) _ h] at hc
          cases hka : q1Profile k a <;> cases hkb : q1Profile k b
          · exact absurd (hka.trans hkb.symm) hk
          · rw [hka, hkb] at hc; exact hc
          · rw [hka, hkb] at hc; exact hR.equiv.symm hc
          · exact absurd (hka.trans hkb.symm) hk
        have hstep : ∀ s : Fin 7, a.1 ≤ s.1 → s.1 < b.1 →
            RelX I (chainVertex w y z h ⟨s.1, by omega⟩)
              (chainVertex w y z h ⟨s.1 + 1, by omega⟩) := by
          intro s has hsb
          refine Relation.EqvGen.rel _ _ (EdgeX.chain h s ?_)
          split_ifs with heven
          · exact hq0_sep s has hsb heven
          · exact hq1_sep s has hsb (by omega)
        have hwalk : ∀ (d : ℕ) (k₁ k₂ : Fin 8), k₁.1 + d = k₂.1 → a.1 ≤ k₁.1 → k₂.1 ≤ b.1 →
            RelX I (chainVertex w y z h k₁) (chainVertex w y z h k₂) := by
          intro d
          induction d with
          | zero =>
            intro k₁ k₂ hsum _ _
            have hk : k₁ = k₂ := Fin.ext (by omega)
            subst hk; exact Relation.EqvGen.refl _
          | succ d ih =>
            intro k₁ k₂ hsum ha1 hk2
            have hk1_lt : k₁.1 < 7 := by omega
            let s : Fin 7 := ⟨k₁.1, hk1_lt⟩
            let kmid : Fin 8 := ⟨k₁.1 + 1, by omega⟩
            have hs_val : s.1 = k₁.1 := rfl
            have hkmid_val : kmid.1 = k₁.1 + 1 := rfl
            have h1 : RelX I (chainVertex w y z h k₁) (chainVertex w y z h kmid) :=
              hstep s (hs_val ▸ ha1) (by rw [hs_val]; omega)
            have h2 : RelX I (chainVertex w y z h kmid) (chainVertex w y z h k₂) :=
              ih kmid k₂ (by rw [hkmid_val]; omega) (by rw [hkmid_val]; omega) hk2
            exact Relation.EqvGen.trans _ _ _ h1 h2
        exact hwalk (b.1 - a.1) a b (by omega) le_rfl le_rfl
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hordered i j hij hRij
  · exact Relation.EqvGen.refl _
  · exact (hordered j i hji (hR.equiv.symm hRij)).symm

private lemma relX_mA_to_end_of_closed {R : AVertex → AVertex → Prop} (hR : IsClosedRel R)
    {w y z : LTerm} (h : ChainCond w y z = true) (r : Fin 6) {b : AVertex}
    (hb_base : b.1.base = some w) (hb_depth : b.1.depth = 0)
    (hb_not : ∀ r' : Fin 6, b ≠ mA r' w y z h)
    (hRmb : R (mA r w y z h) b) :
    ∃ e : AVertex, (e = cA w ∨ e = dA w) ∧ RelX (idealOfClosed hR) (mA r w y z h) e := by
  let I := idealOfClosed hR
  have hextract_b : ∀ (tgt : LTerm) (f : Fin 8 → Bool), f 0 = f 7 →
      extractOp w y z tgt f b = if f 0 then dA tgt else cA tgt := by
    intro tgt f hf07
    rcases b with ⟨p, hwf⟩
    cases p with
    | star => cases hb_base
    | c w' =>
      have hw : w' = w := Option.some.inj hb_base
      subst w'; exact extractOp_cA w y z tgt f
    | d w' =>
      have hw : w' = w := Option.some.inj hb_base
      subst w'; exact extractOp_dA w y z tgt f
    | m r' w' y' z' h' =>
      have hw : w' = w := Option.some.inj hb_base
      subst w'
      by_cases hyz : y' = y ∧ z' = z
      · rcases hyz with ⟨rfl, rfl⟩
        exact absurd (Subtype.ext rfl) (hb_not r')
      · exact extractOp_mA_of_ne w y z tgt f r' h' hyz
    | refine _ _ => cases hb_depth
  have hyI : y ∈ I.carrier := by
    have hc := hR.compat (.kq0 3 w y z h) hRmb
    have hm : extractOp w y z y (q0Profile 3) (mA r w y z h) = cA y := by
      have hne : q0Profile 3 ⟨r.1 + 1, by omega⟩ = false := by fin_cases r <;> rfl
      rw [extractOp_mA_of_eq, hne]; rfl
    have hb' : extractOp w y z y (q0Profile 3) b = dA y := by
      rw [hextract_b y (q0Profile 3) (q0Profile_07 3)]; rfl
    rw [evalQ_kq0, evalQ_kq0, optRel_some_some, hm, hb'] at hc
    exact hc
  rcases Nat.lt_or_ge r.1 5 with hr5 | hr5
  · by_cases hr0 : r.1 = 0
    · have hr0' : r = 0 := Fin.ext hr0
      subst hr0'
      refine ⟨cA w, Or.inl rfl, ?_⟩
      exact (Relation.EqvGen.rel _ _ (EdgeX.chain h 0 hyI)).symm
    · have hzI : z ∈ I.carrier := by
        have hc := hR.compat (.kq1 2 w y z h) hRmb
        have hm : extractOp w y z z (q1Profile 2) (mA r w y z h) = cA z := by
          have hne : q1Profile 2 ⟨r.1 + 1, by omega⟩ = false := by
            have : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
              fin_cases r <;> simp_all
            rcases this with rfl | rfl | rfl | rfl <;> rfl
          rw [extractOp_mA_of_eq, hne]; rfl
        have hb' : extractOp w y z z (q1Profile 2) b = dA z := by
          rw [hextract_b z (q1Profile 2) (q1Profile_07 2)]; rfl
        rw [evalQ_kq1, evalQ_kq1, optRel_some_some, hm, hb'] at hc
        exact hc
      refine ⟨cA w, Or.inl rfl, ?_⟩
      rw [← chainVertex_succ w y z h r]
      exact (relX_chain_walk h hyI hzI ⟨r.1 + 1, by omega⟩).symm
  · have hr5' : r = 5 := Fin.ext (by omega)
    subst hr5'
    refine ⟨dA w, Or.inr rfl, ?_⟩
    exact Relation.EqvGen.rel _ _ (EdgeX.chain h 6 hyI)

private lemma closed_le_relX_depth0 {R : AVertex → AVertex → Prop} (hR : IsClosedRel R)
    {w : LTerm} {a b : AVertex} (ha : a.1.base = some w) (hb : b.1.base = some w)
    (hda : a.1.depth = 0) (hdb : b.1.depth = 0) (hab : R a b) :
    RelX (idealOfClosed hR) a b := by
  let I := idealOfClosed hR
  have hbase_end : ∀ v : AVertex, v.1.base = some w → v.1.depth = 0 →
      (v = cA w ∨ v = dA w) ∨
        ∃ r y z h, v = mA r w y z h := by
    intro v hvb hvd
    rcases v with ⟨p, hwf⟩
    cases p with
    | star => cases hvb
    | c w' =>
      have hw : w' = w := Option.some.inj hvb
      subst hw; exact Or.inl (Or.inl rfl)
    | d w' =>
      have hw : w' = w := Option.some.inj hvb
      subst hw; exact Or.inl (Or.inr rfl)
    | m r w' y z h =>
      have hw : w' = w := Option.some.inj hvb
      subst hw; exact Or.inr ⟨r, y, z, h, rfl⟩
    | refine _ _ => cases hvd
  rcases hbase_end a ha hda with (rfl | rfl) | ⟨r, y, z, h, rfl⟩
  · rcases hbase_end b hb hdb with (rfl | rfl) | ⟨r', y', z', h', rfl⟩
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ (EdgeX.cd hab)
    · obtain ⟨e, he, hbe⟩ := relX_mA_to_end_of_closed hR h' r' ha hda
        (by rintro r₀ hEq; have := congrArg Subtype.val hEq; cases this)
        (hR.equiv.symm hab)
      rcases he with rfl | rfl
      · exact hbe.symm
      · have hRe : R (cA w) (dA w) := hR.equiv.trans hab (relX_le_of_closed hR hbe)
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (EdgeX.cd hRe)) hbe.symm
  · rcases hbase_end b hb hdb with (rfl | rfl) | ⟨r', y', z', h', rfl⟩
    · exact (Relation.EqvGen.rel _ _ (EdgeX.cd (hR.equiv.symm hab))).symm
    · exact Relation.EqvGen.refl _
    · obtain ⟨e, he, hbe⟩ := relX_mA_to_end_of_closed hR h' r' ha hda
        (by rintro r₀ hEq; have := congrArg Subtype.val hEq; cases this)
        (hR.equiv.symm hab)
      rcases he with rfl | rfl
      · have hRe : R (cA w) (dA w) :=
          hR.equiv.symm (hR.equiv.trans hab (relX_le_of_closed hR hbe))
        exact Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.rel _ _ (EdgeX.cd hRe)).symm hbe.symm
      · exact hbe.symm
  · rcases hbase_end b hb hdb with (rfl | rfl) | ⟨r', y', z', h', rfl⟩
    · obtain ⟨e, he, hae⟩ := relX_mA_to_end_of_closed hR h r hb hdb
        (by rintro r₀ hEq; have := congrArg Subtype.val hEq; cases this) hab
      rcases he with rfl | rfl
      · exact hae
      · have hRe : R (cA w) (dA w) :=
          hR.equiv.symm (hR.equiv.trans (hR.equiv.symm (relX_le_of_closed hR hae)) hab)
        exact Relation.EqvGen.trans _ _ _ hae (Relation.EqvGen.rel _ _ (EdgeX.cd hRe)).symm
    · obtain ⟨e, he, hae⟩ := relX_mA_to_end_of_closed hR h r hb hdb
        (by rintro r₀ hEq; have := congrArg Subtype.val hEq; cases this) hab
      rcases he with rfl | rfl
      · have hRe : R (cA w) (dA w) :=
          hR.equiv.trans (hR.equiv.symm (relX_le_of_closed hR hae)) hab
        exact Relation.EqvGen.trans _ _ _ hae (Relation.EqvGen.rel _ _ (EdgeX.cd hRe))
      · exact hae
    · by_cases hyz : y = y' ∧ z = z'
      · rcases hyz with ⟨rfl, rfl⟩
        rw [← chainVertex_succ w y z h r, ← chainVertex_succ w y z h r'] at hab ⊢
        exact relX_chainVertex_of_closed hR h hab
      · obtain ⟨e₁, he₁, hae⟩ := relX_mA_to_end_of_closed hR h r hb hdb
          (by
            rintro r₀ hEq
            have hv := congrArg Subtype.val hEq
            cases hv
            exact hyz ⟨rfl, rfl⟩) hab
        obtain ⟨e₂, he₂, hbe⟩ := relX_mA_to_end_of_closed hR h' r' ha hda
          (by
            rintro r₀ hEq
            have hv := congrArg Subtype.val hEq
            cases hv
            exact hyz ⟨rfl, rfl⟩) (hR.equiv.symm hab)
        have hRe : R e₁ e₂ :=
          hR.equiv.trans (hR.equiv.symm (relX_le_of_closed hR hae))
            (hR.equiv.trans hab (relX_le_of_closed hR hbe))
        have hXe : RelX I e₁ e₂ := by
          rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
          · exact Relation.EqvGen.refl _
          · exact Relation.EqvGen.rel _ _ (EdgeX.cd hRe)
          · exact (Relation.EqvGen.rel _ _ (EdgeX.cd (hR.equiv.symm hRe))).symm
          · exact Relation.EqvGen.refl _
        exact Relation.EqvGen.trans _ _ _ hae (Relation.EqvGen.trans _ _ _ hXe hbe.symm)

private lemma exists_extract_profile_avoiding (s : PushStep) (b : AVertex)
    (hb_base : b.1.base = some s.w)
    (hnb : ∀ b₀ : PreVertex, b.1 ≠ PreVertex.refine s b₀) :
    ∃ (op : SigmaOp) (keepFlip : Bool) (endpt : AVertex),
      (endpt = cA s.src ∨ endpt = dA s.src) ∧
      (∀ a₀ : AVertex, a₀.1.base = some s.src →
        evalQ op (pushA s a₀) = some (if keepFlip then flipA a₀ else a₀)) ∧
      evalQ op b = some endpt := by
  have hslot_case : ∀ (f₁ f₂ : Fin 8 → Bool) (tgt : LTerm)
      (op₁ op₂ : SigmaOp)
      (hop₁ : ∀ v, evalQ op₁ v = some (extractOp s.w s.y s.z tgt f₁ v))
      (hop₂ : ∀ v, evalQ op₂ v = some (extractOp s.w s.y s.z tgt f₂ v))
      (hf₁07 : f₁ 0 = f₁ 7) (hf₂07 : f₂ 0 = f₂ 7)
      (hf₁src : ∀ j : Fin 7, f₁ ⟨j.1, by omega⟩ ≠ f₁ ⟨j.1 + 1, by omega⟩ →
        (if j.1 % 2 = 0 then s.y else s.z) = tgt)
      (hf₂src : ∀ j : Fin 7, f₂ ⟨j.1, by omega⟩ ≠ f₂ ⟨j.1 + 1, by omega⟩ →
        (if j.1 % 2 = 0 then s.y else s.z) = tgt)
      (hs₁ : f₁ ⟨s.slot.1, by omega⟩ = true ∧ f₁ ⟨s.slot.1 + 1, by omega⟩ = false)
      (hs₂ : f₂ ⟨s.slot.1, by omega⟩ = false ∧ f₂ ⟨s.slot.1 + 1, by omega⟩ = true)
      (hdisj : ∀ j : Fin 7, j ≠ s.slot →
        f₁ ⟨j.1, by omega⟩ = f₁ ⟨j.1 + 1, by omega⟩ ∨
        f₂ ⟨j.1, by omega⟩ = f₂ ⟨j.1 + 1, by omega⟩),
      ∃ (op : SigmaOp) (keepFlip : Bool) (endpt : AVertex),
        (endpt = cA tgt ∨ endpt = dA tgt) ∧
        (∀ a₀ : AVertex, a₀.1.base = some s.src →
          evalQ op (pushA s a₀) = some (if keepFlip then flipA a₀ else a₀)) ∧
        evalQ op b = some endpt := by
    intro f₁ f₂ tgt op₁ op₂ hop₁ hop₂ hf₁07 hf₂07 hf₁src hf₂src hs₁ hs₂ hdisj
    have hact₁ : ∀ a₀ : AVertex, a₀.1.base = some s.src →
        evalQ op₁ (pushA s a₀) = some (flipA a₀) := fun a₀ ha₀ ↦ by
      rw [hop₁, extractOp_pushA f₁ hf₁07 hf₁src s ⟨rfl, rfl, rfl⟩ a₀ ha₀, hs₁.1, hs₁.2]
    have hact₂ : ∀ a₀ : AVertex, a₀.1.base = some s.src →
        evalQ op₂ (pushA s a₀) = some a₀ := fun a₀ ha₀ ↦ by
      rw [hop₂, extractOp_pushA f₂ hf₂07 hf₂src s ⟨rfl, rfl, rfl⟩ a₀ ha₀, hs₂.1, hs₂.2]
    rcases b with ⟨pb, hwfb⟩
    cases pb with
    | star => cases hb_base
    | c w' =>
      have hw : w' = s.w := Option.some.inj hb_base
      subst hw
      refine ⟨op₁, true, if f₁ 0 then dA tgt else cA tgt,
        by split_ifs <;> simp, fun a₀ ha₀ ↦ by simpa using hact₁ a₀ ha₀, ?_⟩
      rw [hop₁]; exact congrArg some (extractOp_cA s.w s.y s.z tgt f₁)
    | d w' =>
      have hw : w' = s.w := Option.some.inj hb_base
      subst hw
      refine ⟨op₁, true, if f₁ 0 then dA tgt else cA tgt,
        by split_ifs <;> simp, fun a₀ ha₀ ↦ by simpa using hact₁ a₀ ha₀, ?_⟩
      rw [hop₁]; exact congrArg some (extractOp_dA s.w s.y s.z tgt f₁)
    | m r w' y' z' h' =>
      have hw : w' = s.w := Option.some.inj hb_base
      subst hw
      refine ⟨op₁, true, extractOp s.w s.y s.z tgt f₁ (mA r s.w y' z' h'), ?_,
        fun a₀ ha₀ ↦ by simpa using hact₁ a₀ ha₀, ?_⟩
      · by_cases hyz : y' = s.y ∧ z' = s.z
        · rcases hyz with ⟨rfl, rfl⟩
          rw [extractOp_mA_of_eq]
          split_ifs <;> simp
        · rw [extractOp_mA_of_ne _ _ _ _ _ _ h' hyz]
          split_ifs <;> simp
      · rw [hop₁]; rfl
    | refine s' pb' =>
      have hw : s'.w = s.w := Option.some.inj hb_base
      have hwfb' : pb'.wf = true ∧ pb'.base = some s'.src ∧ pb'.isEndpoint = false :=
        PreVertex.wf_refine hwfb
      let b₀ : AVertex := ⟨pb', hwfb'.1⟩
      have hb₀_ne_c : b₀ ≠ cA s'.src := fun hEq ↦ by
        have hv : pb' = PreVertex.c s'.src := congrArg Subtype.val hEq
        have := hwfb'.2.2
        rw [hv] at this; cases this
      have hb₀_ne_d : b₀ ≠ dA s'.src := fun hEq ↦ by
        have hv : pb' = PreVertex.d s'.src := congrArg Subtype.val hEq
        have := hwfb'.2.2
        rw [hv] at this; cases this
      obtain ⟨_, hp⟩ := pushA_of_internal s' hb₀_ne_c hb₀_ne_d hwfb'.2.1
      have hsub : (⟨PreVertex.refine s' pb', hwfb⟩ : AVertex) = pushA s' b₀ := by
        rw [hp]
      by_cases hyz : s'.y = s.y ∧ s'.z = s.z
      · have hslot_ne : s'.slot ≠ s.slot := by
          intro hslot
          apply hnb pb'
          rcases s with ⟨w₁, y₁, z₁, h₁, sl₁⟩
          rcases s' with ⟨w₂, y₂, z₂, h₂, sl₂⟩
          dsimp at hw hyz hslot
          subst hw; subst hslot
          rcases hyz with ⟨rfl, rfl⟩
          rfl
        rcases hdisj s'.slot hslot_ne with h1 | h2
        · refine ⟨op₁, true, if f₁ ⟨s'.slot.1, by omega⟩ then dA tgt else cA tgt,
            by split_ifs <;> simp, fun a₀ ha₀ ↦ by simpa using hact₁ a₀ ha₀, ?_⟩
          rw [hop₁, hsub, extractOp_pushA f₁ hf₁07 hf₁src s' ⟨hw, hyz⟩ b₀ hwfb'.2.1]
          cases hf_a : f₁ ⟨s'.slot.1, by omega⟩ <;> cases hf_b : f₁ ⟨s'.slot.1 + 1, by omega⟩
          · simp
          · exact absurd (hf_a.symm.trans (h1.trans hf_b)) (by decide)
          · exact absurd (hf_a.symm.trans (h1.trans hf_b)) (by decide)
          · simp
        · refine ⟨op₂, false, if f₂ ⟨s'.slot.1, by omega⟩ then dA tgt else cA tgt,
            by split_ifs <;> simp, fun a₀ ha₀ ↦ by simpa using hact₂ a₀ ha₀, ?_⟩
          rw [hop₂, hsub, extractOp_pushA f₂ hf₂07 hf₂src s' ⟨hw, hyz⟩ b₀ hwfb'.2.1]
          cases hf_a : f₂ ⟨s'.slot.1, by omega⟩ <;> cases hf_b : f₂ ⟨s'.slot.1 + 1, by omega⟩
          · simp
          · exact absurd (hf_a.symm.trans (h2.trans hf_b)) (by decide)
          · exact absurd (hf_a.symm.trans (h2.trans hf_b)) (by decide)
          · simp
      · refine ⟨op₁, true, if f₁ 0 then dA tgt else cA tgt,
          by split_ifs <;> simp, fun a₀ ha₀ ↦ by simpa using hact₁ a₀ ha₀, ?_⟩
        rw [hop₁, hsub, extractOp_pushA_other f₁ hf₁07 s' hw hyz b₀ hwfb'.2.1]
  rcases s with ⟨w, y, z, h, slot⟩
  fin_cases slot
  · have hres := hslot_case (q0Profile 3) (q0Profile 0) y
      (.kq0 3 w y z h) (.kq0 0 w y z h) (fun _ ↦ rfl) (fun _ ↦ rfl) (q0Profile_07 3)
      (q0Profile_07 0) (q0Profile_src 3 y z) (q0Profile_src 0 y z) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      (fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | decide)
    rwa [PushStep.src_mk]
  · have hres := hslot_case (q1Profile 2) (q1Profile 0) z
      (.kq1 2 w y z h) (.kq1 0 w y z h) (fun _ ↦ rfl) (fun _ ↦ rfl) (q1Profile_07 2)
      (q1Profile_07 0) (q1Profile_src 2 y z) (q1Profile_src 0 y z) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      (fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | decide)
    rwa [PushStep.src_mk]
  · have hres := hslot_case (q0Profile 0) (q0Profile 1) y
      (.kq0 0 w y z h) (.kq0 1 w y z h) (fun _ ↦ rfl) (fun _ ↦ rfl) (q0Profile_07 0)
      (q0Profile_07 1) (q0Profile_src 0 y z) (q0Profile_src 1 y z) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      (fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | decide)
    rwa [PushStep.src_mk]
  · have hres := hslot_case (q1Profile 0) (q1Profile 1) z
      (.kq1 0 w y z h) (.kq1 1 w y z h) (fun _ ↦ rfl) (fun _ ↦ rfl) (q1Profile_07 0)
      (q1Profile_07 1) (q1Profile_src 0 y z) (q1Profile_src 1 y z) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      (fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | decide)
    rwa [PushStep.src_mk]
  · have hres := hslot_case (q0Profile 1) (q0Profile 2) y
      (.kq0 1 w y z h) (.kq0 2 w y z h) (fun _ ↦ rfl) (fun _ ↦ rfl) (q0Profile_07 1)
      (q0Profile_07 2) (q0Profile_src 1 y z) (q0Profile_src 2 y z) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      (fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | decide)
    rwa [PushStep.src_mk]
  · have hres := hslot_case (q1Profile 1) (q1Profile 2) z
      (.kq1 1 w y z h) (.kq1 2 w y z h) (fun _ ↦ rfl) (fun _ ↦ rfl) (q1Profile_07 1)
      (q1Profile_07 2) (q1Profile_src 1 y z) (q1Profile_src 2 y z) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      (fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | decide)
    rwa [PushStep.src_mk]
  · have hres := hslot_case (q0Profile 2) (q0Profile 3) y
      (.kq0 2 w y z h) (.kq0 3 w y z h) (fun _ ↦ rfl) (fun _ ↦ rfl) (q0Profile_07 2)
      (q0Profile_07 3) (q0Profile_src 2 y z) (q0Profile_src 3 y z) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      (fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | decide)
    rwa [PushStep.src_mk]

private lemma slot_extract_same (s : PushStep) :
    ∃ (op : SigmaOp) (keepFlip : Bool),
      ∀ a₀ : AVertex, a₀.1.base = some s.src →
        evalQ op (pushA s a₀) = some (if keepFlip then flipA a₀ else a₀) := by
  obtain ⟨op, kf, _, _, hact, _⟩ :=
    exists_extract_profile_avoiding s (cA s.w) rfl (fun b₀ he ↦ by cases he)
  exact ⟨op, kf, hact⟩

private lemma leftEnd_depth (s : PushStep) : s.leftEnd.1.depth = 0 := by
  rcases s with ⟨_, _, _, _, sl⟩; fin_cases sl <;> rfl

private lemma rightEnd_depth (s : PushStep) : s.rightEnd.1.depth = 0 := by
  rcases s with ⟨_, _, _, _, sl⟩; fin_cases sl <;> rfl

private lemma closed_le_relX_aux {R : AVertex → AVertex → Prop} (hR : IsClosedRel R) :
    ∀ (N : ℕ) (a b : AVertex), a.1.depth + b.1.depth ≤ N → R a b →
      RelX (idealOfClosed hR) a b := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro a b hdepth hab
    by_cases hstar : a = starA
    · subst hstar
      have hbase := hR.base_eq hab
      have hbstar : b = starA := by
        rcases b with ⟨p, hwf⟩
        cases p with
        | star => rfl
        | c _ => cases hbase
        | d _ => cases hbase
        | m _ _ _ _ _ => cases hbase
        | refine _ _ => cases hbase
      subst hbstar; exact Relation.EqvGen.refl _
    · obtain ⟨w, hwa⟩ : ∃ w, a.1.base = some w := by
        rcases a with ⟨p, hwf⟩
        cases p with
        | star => exact absurd rfl hstar
        | c w => exact ⟨w, rfl⟩
        | d w => exact ⟨w, rfl⟩
        | m _ w _ _ _ => exact ⟨w, rfl⟩
        | refine s _ => exact ⟨s.w, rfl⟩
      have hwb : b.1.base = some w := (hR.base_eq hab).symm.trans hwa
      have hda : a.1.depth = 0 ∨ ∃ (s : PushStep) (a₀ : AVertex),
          a₀.1.base = some s.src ∧ s.w = w ∧ a = pushA s a₀ ∧
          a₀.1.depth + 1 = a.1.depth := by
        rcases a with ⟨pa, hwfa⟩
        cases pa with
        | star => cases hwa
        | c _ => exact Or.inl rfl
        | d _ => exact Or.inl rfl
        | m _ _ _ _ _ => exact Or.inl rfl
        | refine sa pa'' =>
          have hsw : sa.w = w := Option.some.inj hwa
          have hwfb : pa''.wf = true ∧ pa''.base = some sa.src ∧ pa''.isEndpoint = false :=
            PreVertex.wf_refine hwfa
          let a₀ : AVertex := ⟨pa'', hwfb.1⟩
          have hne_c : a₀ ≠ cA sa.src := fun hEq ↦ by
            have hv : pa'' = PreVertex.c sa.src := congrArg Subtype.val hEq
            have := hwfb.2.2; rw [hv] at this; cases this
          have hne_d : a₀ ≠ dA sa.src := fun hEq ↦ by
            have hv : pa'' = PreVertex.d sa.src := congrArg Subtype.val hEq
            have := hwfb.2.2; rw [hv] at this; cases this
          obtain ⟨_, hp⟩ := pushA_of_internal sa hne_c hne_d hwfb.2.1
          exact Or.inr ⟨sa, a₀, hwfb.2.1, hsw, hp.symm, rfl⟩
      rcases hda with hda0 | ⟨s, a₀, ha₀_base, hsw, rfl, hda_eq⟩
      · have hdb : b.1.depth = 0 ∨ ∃ (s : PushStep) (b₀ : AVertex),
            b₀.1.base = some s.src ∧ s.w = w ∧ b = pushA s b₀ ∧
            b₀.1.depth + 1 = b.1.depth := by
          rcases b with ⟨pb, hwfb⟩
          cases pb with
          | star => cases hwb
          | c _ => exact Or.inl rfl
          | d _ => exact Or.inl rfl
          | m _ _ _ _ _ => exact Or.inl rfl
          | refine sb pb'' =>
            have hsw : sb.w = w := Option.some.inj hwb
            have hwf_b : pb''.wf = true ∧ pb''.base = some sb.src ∧ pb''.isEndpoint = false :=
              PreVertex.wf_refine hwfb
            let b₀ : AVertex := ⟨pb'', hwf_b.1⟩
            have hne_c : b₀ ≠ cA sb.src := fun hEq ↦ by
              have hv : pb'' = PreVertex.c sb.src := congrArg Subtype.val hEq
              have := hwf_b.2.2; rw [hv] at this; cases this
            have hne_d : b₀ ≠ dA sb.src := fun hEq ↦ by
              have hv : pb'' = PreVertex.d sb.src := congrArg Subtype.val hEq
              have := hwf_b.2.2; rw [hv] at this; cases this
            obtain ⟨_, hp⟩ := pushA_of_internal sb hne_c hne_d hwf_b.2.1
            exact Or.inr ⟨sb, b₀, hwf_b.2.1, hsw, hp.symm, rfl⟩
        rcases hdb with hdb0 | ⟨sb, b₀, hb₀_base, hsbw, rfl, hdb_eq⟩
        · exact closed_le_relX_depth0 hR hwa hwb hda0 hdb0 hab
        · have hna : ∀ a₀' : PreVertex, a.1 ≠ PreVertex.refine sb a₀' := by
            intro a₀' he
            rw [he] at hda0
            cases hda0
          have hwa_sb : a.1.base = some sb.w := hwa.trans (congrArg some hsbw.symm)
          obtain ⟨op, kf, endpt, hend, hact_b, hact_a⟩ :=
            exists_extract_profile_avoiding sb a hwa_sb hna
          have hc := hR.compat op (hR.equiv.symm hab)
          rw [hact_b b₀ hb₀_base, hact_a] at hc
          have hRend : R (if kf then flipA b₀ else b₀) endpt := hc
          have hd_endpt : endpt.1.depth = 0 := by
            rcases hend with rfl | rfl <;> rfl
          have hd_kf : (if kf then flipA b₀ else b₀).1.depth = b₀.1.depth := by
            cases kf <;> simp [flipA_depth]
          have hlt : (if kf then flipA b₀ else b₀).1.depth + endpt.1.depth < N := by
            rw [hd_kf, hd_endpt]; omega
          have hX_kf : RelX (idealOfClosed hR) (if kf then flipA b₀ else b₀) endpt :=
            ih _ hlt _ _ le_rfl hRend
          have hX_b₀ : ∃ endpt' : AVertex, (endpt' = cA sb.src ∨ endpt' = dA sb.src) ∧
              RelX (idealOfClosed hR) b₀ endpt' := by
            cases kf
            · exact ⟨endpt, hend, by simpa using hX_kf⟩
            · refine ⟨flipA endpt, ?_, ?_⟩
              · rcases hend with rfl | rfl <;> simp
              · have hfl := relX_flipA hX_kf
                simpa [flipA_flipA] using hfl
          obtain ⟨endpt', hend', hX_end'⟩ := hX_b₀
          have hX_push : RelX (idealOfClosed hR) (pushA sb b₀) (pushA sb endpt') :=
            relX_pushA sb hb₀_base (by rcases hend' with rfl | rfl <;> rfl) hX_end'
          have hRa_end : R a (pushA sb endpt') :=
            hR.equiv.trans hab (relX_le_of_closed hR hX_push)
          have hd_push_end : (pushA sb endpt').1.depth = 0 := by
            rcases hend' with rfl | rfl
            · rw [pushA_cA]; exact leftEnd_depth sb
            · rw [pushA_dA]; exact rightEnd_depth sb
          have hlt2 : a.1.depth + (pushA sb endpt').1.depth < N := by
            rw [hda0, hd_push_end]; omega
          exact Relation.EqvGen.trans _ _ _ (ih _ hlt2 _ _ le_rfl hRa_end) hX_push.symm
      · by_cases hb_ref : ∃ b₀' : PreVertex, b.1 = PreVertex.refine s b₀'
        · obtain ⟨b₀', hbp⟩ := hb_ref
          have hwf_b : b₀'.wf = true ∧ b₀'.base = some s.src ∧ b₀'.isEndpoint = false := by
            have hb_wf := b.2
            rw [hbp] at hb_wf
            exact PreVertex.wf_refine hb_wf
          let b₀ : AVertex := ⟨b₀', hwf_b.1⟩
          have hne_c : b₀ ≠ cA s.src := fun hEq ↦ by
            have hv : b₀' = PreVertex.c s.src := congrArg Subtype.val hEq
            have := hwf_b.2.2; rw [hv] at this; cases this
          have hne_d : b₀ ≠ dA s.src := fun hEq ↦ by
            have hv : b₀' = PreVertex.d s.src := congrArg Subtype.val hEq
            have := hwf_b.2.2; rw [hv] at this; cases this
          obtain ⟨_, hp⟩ := pushA_of_internal s hne_c hne_d hwf_b.2.1
          have hb_eq : b = pushA s b₀ := Subtype.ext (by rw [hbp, hp])
          have hdb_eq : b₀.1.depth + 1 = b.1.depth := by
            rw [hb_eq, hp]; rfl
          subst hb_eq
          obtain ⟨op, kf, hact⟩ := slot_extract_same s
          have hc := hR.compat op hab
          rw [hact a₀ ha₀_base, hact b₀ hwf_b.2.1] at hc
          have hR_kf : R (if kf then flipA a₀ else a₀) (if kf then flipA b₀ else b₀) := hc
          have hlt : (if kf then flipA a₀ else a₀).1.depth +
              (if kf then flipA b₀ else b₀).1.depth < N := by
            cases kf
            · simp; omega
            · simp [flipA_depth]; omega
          have hX_kf : RelX (idealOfClosed hR) (if kf then flipA a₀ else a₀)
              (if kf then flipA b₀ else b₀) := ih _ hlt _ _ le_rfl hR_kf
          have hX_a₀b₀ : RelX (idealOfClosed hR) a₀ b₀ := by
            cases kf
            · exact hX_kf
            · have hfl := relX_flipA hX_kf
              simpa [flipA_flipA] using hfl
          exact relX_pushA s ha₀_base hwf_b.2.1 hX_a₀b₀
        · push Not at hb_ref
          have hwb_s : b.1.base = some s.w := hwb.trans (congrArg some hsw.symm)
          obtain ⟨op, kf, endpt, hend, hact_a, hact_b⟩ :=
            exists_extract_profile_avoiding s b hwb_s hb_ref
          have hc := hR.compat op hab
          rw [hact_a a₀ ha₀_base, hact_b] at hc
          have hRend : R (if kf then flipA a₀ else a₀) endpt := hc
          have hd_endpt : endpt.1.depth = 0 := by
            rcases hend with rfl | rfl <;> rfl
          have hd_kf : (if kf then flipA a₀ else a₀).1.depth = a₀.1.depth := by
            cases kf <;> simp [flipA_depth]
          have hlt : (if kf then flipA a₀ else a₀).1.depth + endpt.1.depth < N := by
            rw [hd_kf, hd_endpt]; omega
          have hX_kf : RelX (idealOfClosed hR) (if kf then flipA a₀ else a₀) endpt :=
            ih _ hlt _ _ le_rfl hRend
          have hX_a₀ : ∃ endpt' : AVertex, (endpt' = cA s.src ∨ endpt' = dA s.src) ∧
              RelX (idealOfClosed hR) a₀ endpt' := by
            cases kf
            · exact ⟨endpt, hend, by simpa using hX_kf⟩
            · refine ⟨flipA endpt, ?_, ?_⟩
              · rcases hend with rfl | rfl <;> simp
              · have hfl := relX_flipA hX_kf
                simpa [flipA_flipA] using hfl
          obtain ⟨endpt', hend', hX_end'⟩ := hX_a₀
          have hX_push : RelX (idealOfClosed hR) (pushA s a₀) (pushA s endpt') :=
            relX_pushA s ha₀_base (by rcases hend' with rfl | rfl <;> rfl) hX_end'
          have hRend_b : R (pushA s endpt') b :=
            hR.equiv.trans (hR.equiv.symm (relX_le_of_closed hR hX_push)) hab
          have hd_push_end : (pushA s endpt').1.depth = 0 := by
            rcases hend' with rfl | rfl
            · rw [pushA_cA]; exact leftEnd_depth s
            · rw [pushA_dA]; exact rightEnd_depth s
          have hlt2 : (pushA s endpt').1.depth + b.1.depth < N := by
            rw [hd_push_end]; omega
          exact Relation.EqvGen.trans _ _ _ hX_push (ih _ hlt2 _ _ le_rfl hRend_b)

theorem closed_le_relX {R : AVertex → AVertex → Prop} (hR : IsClosedRel R)
    {a b : AVertex} (hab : R a b) : RelX (idealOfClosed hR) a b :=
  closed_le_relX_aux hR (a.1.depth + b.1.depth) a b le_rfl hab

theorem eq_relX_idealOfClosed {R : AVertex → AVertex → Prop} (hR : IsClosedRel R) :
    R = RelX (idealOfClosed hR) := by
  ext a b
  exact ⟨closed_le_relX hR, relX_le_of_closed hR⟩

theorem relX_le_iff (I₁ I₂ : IdealFL) :
    (∀ a b, RelX I₁ a b → RelX I₂ a b) ↔ I₁ ≤ I₂ := by
  refine ⟨fun h w hw ↦ ?_, fun h a b hab ↦ ?_⟩
  · exact (relX_c_d_iff I₂ w).mp (h (cA w) (dA w) ((relX_c_d_iff I₁ w).mpr hw))
  · induction hab with
    | rel u v huv =>
      induction huv with
      | cd hw => exact Relation.EqvGen.rel _ _ (EdgeX.cd (h hw))
      | chain hc s hsrc => exact Relation.EqvGen.rel _ _ (EdgeX.chain hc s (h hsrc))
      | push s ha hb _ ih => exact relX_pushA s ha hb ih
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

end Papers.arxiv_2601_07116
