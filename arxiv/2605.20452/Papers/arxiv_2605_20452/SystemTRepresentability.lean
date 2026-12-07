module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franziskus Wiesnet, "On the Limits of
   Recursive Characterizations in the Refined $A$-Translation", arXiv:2605.20452,
   https://arxiv.org/abs/2605.20452. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20452.TaitComputability
public import Mathlib.Computability.Primrec.Basic
import Mathlib.Tactic.Ring

/-!
# System T Representability of Primitive Recursive Functions

Closed, $\lambda$-well-typed System T arithmetic, Cantor pairing and unpairing combinators, and
constructive compilation of every unary primitive recursive function `Nat.Primrec f` into a closed
System T term `t : ℕ → ℕ` satisfying `ValidBetaIotaConv (.app t (.numeral n)) (.numeral (f n))`.

## Main declarations

- `Papers.arxiv_2605_20452.eqNatBoolT`, `eqNatBoolT_cl`, `eqNatBoolT_bwt`, `eqNatBoolT_ty`,
  `eqNatBoolT_conv`: System T boolean equality combinator on numerals.
- `Papers.arxiv_2605_20452.pairT`, `pairT_cl`, `pairT_bwt`, `pairT_ty`, `pairT_conv`:
  System T Cantor pairing combinator and $\beta\iota$-conversion correctness.
- `Papers.arxiv_2605_20452.primrec_representable`: every unary `Nat.Primrec` function is
  represented by a closed, $\lambda$-well-typed System T term.

## Source correspondence

- `ATrans.tex` (`arXiv:2605.20452v3`, Section 3.1, Proposition 3.3,
  lines 697--704; Section 3.2, Proposition 3.7, lines 891--900).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_20452

/-! ### System T Arithmetic Combinators and $\beta\iota$-Reduction Helpers -/

private lemma isClosed_mk {t : Term} (ht : t.isClosedAt 0 = true) : t.isClosed = true :=
  (Term.isClosed_def t).symm ▸ ht

private lemma isClosedAt_zero_of_isClosed {t : Term} (ht : t.isClosed = true) :
    t.isClosedAt 0 = true :=
  Term.isClosed_def t ▸ ht

private lemma isClosedAt_of_isClosed (k : ℕ) {t : Term} (ht : t.isClosed = true) :
    t.isClosedAt k = true :=
  Term.isClosedAt_mono (Nat.zero_le k) t (isClosedAt_zero_of_isClosed ht)

private lemma pair_isClosed {a b : Term} (ha : a.isClosed = true) (hb : b.isClosed = true) :
    (Term.pair a b).isClosed = true :=
  isClosed_mk (by simp [isClosedAt_zero_of_isClosed ha, isClosedAt_zero_of_isClosed hb])

lemma validConv_lam_app_closed {τ : Ty} {body s : Term} (hscl : s.isClosed = true)
    (hsty : s.typeOf = some τ) (hlam_bwt : (Term.lam τ body).bvarWellTyped = true)
    (hlam_cl : (Term.lam τ body).isClosed = true) :
    ValidBetaIotaConv (.app (.lam τ body) s) (body.openTerm 0 s) := by
  rw [Term.bvarWellTyped_lam, Bool.and_eq_true] at hlam_bwt
  rw [Term.isClosed_def, Term.isClosedAt_lam] at hlam_cl
  exact .step (.beta hsty (Term.isClosed_imp_noLooseBVar hscl) hlam_bwt.1
    (Term.isClosedAt_imp_noLooseBVar hlam_cl))

private lemma validConv_app_lam_beta {τ : Ty} {body s : Term} (hs : s.typeOf = some τ)
    (hsnl : s.noLooseBVar 0 = true) (hbv : body.bvarHasType 0 τ = true)
    (hbody : body.noLooseBVar 1 = true) :
    ValidBetaIotaConv (.app (.lam τ body) s) (body.openTerm 0 s) :=
  .step (.beta hs hsnl hbv hbody)

private lemma validConv_recNat_zero {τ : Ty} {b s : Term} (hb : b.typeOf = some τ)
    (hs : s.typeOf = some (.arrow .nat (.arrow τ τ))) :
    ValidBetaIotaConv (.app (.app (.app (.recNat τ) .zero) b) s) b :=
  .step (.recNatZero hb hs)

private lemma validConv_recNat_succ {τ : Ty} {n b s : Term} (hn : n.typeOf = some .nat)
    (hb : b.typeOf = some τ) (hs : s.typeOf = some (.arrow .nat (.arrow τ τ))) :
    ValidBetaIotaConv (.app (.app (.app (.recNat τ) (.app .succ n)) b) s)
      (.app (.app s n) (.app (.app (.app (.recNat τ) n) b) s)) :=
  .step (.recNatSucc hn hb hs)

private lemma validConv_cases_true {τ : Ty} {t s : Term} (ht : t.typeOf = some τ)
    (hs : s.typeOf = some τ) :
    ValidBetaIotaConv (.app (.app (.app (.cases τ) .tt) t) s) t :=
  .step (.casesTrue ht hs)

private lemma validConv_cases_false {τ : Ty} {t s : Term} (ht : t.typeOf = some τ)
    (hs : s.typeOf = some τ) :
    ValidBetaIotaConv (.app (.app (.app (.cases τ) .ff) t) s) s :=
  .step (.casesFalse ht hs)

private lemma validConv_split_pair {ρ σ τ : Ty} {a b f : Term} (ha : a.typeOf = some ρ)
    (hb : b.typeOf = some σ) (hf : f.typeOf = some (.arrow ρ (.arrow σ τ))) :
    ValidBetaIotaConv (.app (.app (.split ρ σ τ) (.pair a b)) f) (.app (.app f a) b) :=
  .step (.splitPair ha hb hf)

private def isZeroBoolT : Term :=
  .lam .nat (.app (.app (.app (.recNat .bool) (.bvar 0 .nat)) .tt)
    (.lam .nat (.lam .bool .ff)))

private lemma isZeroBoolT_cl : isZeroBoolT.isClosed = true :=
  isClosed_mk (by simp [isZeroBoolT])
private lemma isZeroBoolT_bwt : isZeroBoolT.bvarWellTyped = true := by simp [isZeroBoolT]
private lemma isZeroBoolT_ty : isZeroBoolT.typeOf = some (.arrow .nat .bool) := by
  simp [isZeroBoolT]

private lemma isZeroBoolT_conv : ∀ n : ℕ,
    ValidBetaIotaConv (.app isZeroBoolT (.numeral n)) (if n = 0 then .tt else .ff)
  | 0 => by
    have h1 := validConv_lam_app_closed (Term.isClosed_numeral 0) (Term.typeOf_numeral 0)
      isZeroBoolT_bwt isZeroBoolT_cl
    simp only [Term.openTerm_app, Term.openTerm_recNat, Term.openTerm_bvar, ↓reduceIte,
      Term.openTerm_tt, Term.openTerm_lam, Term.openTerm_ff, Term.numeral_zero] at h1
    rw [Term.numeral_zero]
    exact h1.trans (validConv_recNat_zero (τ := .bool) (b := .tt) (by simp) (by simp))
  | n + 1 => by
    have h1 := validConv_lam_app_closed (Term.isClosed_numeral (n + 1))
      (Term.typeOf_numeral (n + 1)) isZeroBoolT_bwt isZeroBoolT_cl
    simp only [Term.openTerm_app, Term.openTerm_recNat, Term.openTerm_bvar, ↓reduceIte,
      Term.openTerm_tt, Term.openTerm_lam, Term.openTerm_ff, Term.numeral_succ] at h1
    have h2 := validConv_recNat_succ (τ := .bool) (n := .numeral n) (b := .tt)
      (s := .lam .nat (.lam .bool .ff)) (Term.typeOf_numeral n) (by simp) (by simp)
    have h3a := validConv_lam_app_closed (Term.isClosed_numeral n) (Term.typeOf_numeral n)
      (τ := .nat) (body := .lam .bool .ff) (by simp) (isClosed_mk (by simp))
    simp only [Term.openTerm_lam, Term.openTerm_ff] at h3a
    have h3b := validConv_lam_app_closed (τ := .bool) (body := .ff)
      (s := .app (.app (.app (.recNat .bool) (.numeral n)) .tt) (.lam .nat (.lam .bool .ff)))
      (isClosed_mk (by simp [Term.isClosedAt_numeral])) (by simp [Term.typeOf_numeral])
      (by simp) (isClosed_mk (by simp))
    simp only [Term.openTerm_ff] at h3b
    simpa [isZeroBoolT, Term.numeral_succ] using
      h1.trans (h2.trans ((ValidBetaIotaConv.app_left h3a).trans h3b))

private def predT : Term :=
  .lam .nat (.app (.app (.app (.recNat .nat) (.bvar 0 .nat)) .zero)
    (.lam .nat (.lam .nat (.bvar 1 .nat))))

private lemma predT_cl : predT.isClosed = true := isClosed_mk (by simp [predT])
private lemma predT_bwt : predT.bvarWellTyped = true := by simp [predT]
private lemma predT_ty : predT.typeOf = some (.arrow .nat .nat) := by simp [predT]

private lemma predT_conv (n : ℕ) :
    ValidBetaIotaConv (.app predT (.numeral n)) (.numeral (n - 1)) := by
  have h1 := validConv_lam_app_closed (Term.isClosed_numeral n) (Term.typeOf_numeral n)
    predT_bwt predT_cl
  simp only [Term.openTerm_app, Term.openTerm_recNat, Term.openTerm_bvar, Nat.reduceAdd,
    show (1 : ℕ) = 2 ↔ False by decide, ↓reduceIte, Term.openTerm_zero, Term.openTerm_lam] at h1
  cases n with
  | zero =>
    rw [Term.numeral_zero] at h1 ⊢
    exact h1.trans (validConv_recNat_zero (τ := .nat) (b := .zero) (by simp) (by simp))
  | succ k =>
    rw [Term.numeral_succ] at h1
    have h2 := validConv_recNat_succ (τ := .nat) (n := .numeral k) (b := .zero)
      (s := .lam .nat (.lam .nat (.bvar 1 .nat))) (Term.typeOf_numeral k) (by simp) (by simp)
    have h3a := validConv_lam_app_closed (Term.isClosed_numeral k) (Term.typeOf_numeral k)
      (τ := .nat) (body := .lam .nat (.bvar 1 .nat)) (by simp) (isClosed_mk (by simp))
    simp only [Term.openTerm_lam, Term.openTerm_bvar, ↓reduceIte] at h3a
    have hk_nl : (Term.numeral k).noLooseBVar 0 = true :=
      Term.isClosed_imp_noLooseBVar (Term.isClosed_numeral k)
    have hk_bv : (Term.numeral k).bvarHasType 0 .nat = true :=
      Term.isClosed_imp_bvarHasType (Term.isClosed_numeral k) 0 .nat
    have hk_nl1 : (Term.numeral k).noLooseBVar 1 = true :=
      Term.noLooseBVar_mono (Nat.zero_le 1) _ hk_nl
    have h3b := validConv_app_lam_beta (τ := .nat) (body := .numeral k)
      (s := .app (.app (.app (.recNat .nat) (.numeral k)) .zero)
        (.lam .nat (.lam .nat (.bvar 1 .nat))))
      (by simp [Term.typeOf_numeral]) (Term.isClosed_imp_noLooseBVar (isClosed_mk (by
        simp [Term.isClosedAt_numeral]))) hk_bv hk_nl1
    rw [Term.openTerm_of_noLooseBVar hk_nl] at h3b
    simpa [predT, Term.numeral_succ] using
      h1.trans (h2.trans ((ValidBetaIotaConv.app_left h3a).trans h3b))

private def subT : Term :=
  .lam .nat (.lam .nat (.app (.app (.app (.recNat .nat) (.bvar 0 .nat)) (.bvar 1 .nat))
    (.lam .nat (.lam .nat (.app predT (.bvar 0 .nat))))))

private lemma subT_cl : subT.isClosed = true :=
  isClosed_mk (by simp [subT, isClosedAt_of_isClosed 4 predT_cl])
private lemma subT_bwt : subT.bvarWellTyped = true := by
  simp [subT, predT_bwt, Term.isClosed_imp_bvarHasType predT_cl]
private lemma subT_ty : subT.typeOf = some (.arrow .nat (.arrow .nat .nat)) := by
  simp [subT, predT_ty]

private lemma subT_conv (m n : ℕ) :
    ValidBetaIotaConv (.app (.app subT (.numeral m)) (.numeral n)) (.numeral (m - n)) := by
  have hm_cl := Term.isClosed_numeral m
  have hm_nl := Term.isClosed_imp_noLooseBVar hm_cl
  have hm_bv0 := Term.isClosed_imp_bvarHasType hm_cl 0 .nat
  have hp_nl := Term.isClosed_imp_noLooseBVar predT_cl
  have hp_bv : ∀ k : ℕ, predT.bvarHasType k .nat = true :=
    fun k ↦ Term.isClosed_imp_bvarHasType predT_cl k .nat
  have h1 := validConv_lam_app_closed hm_cl (Term.typeOf_numeral m) subT_bwt subT_cl
  simp only [Term.openTerm_lam, Term.openTerm_app, Term.openTerm_recNat, Term.openTerm_bvar,
    Term.openTerm_of_noLooseBVar (Term.noLooseBVar_mono (Nat.zero_le 3) _ hp_nl), Nat.reduceAdd,
    show (0 : ℕ) = 1 ↔ False by decide, show (0 : ℕ) = 3 ↔ False by decide, ↓reduceIte] at h1
  let lam2 : Term := .lam .nat (.app (.app (.app (.recNat .nat) (.bvar 0 .nat)) (.numeral m))
    (.lam .nat (.lam .nat (.app predT (.bvar 0 .nat)))))
  have hlam2_cl : lam2.isClosed = true := isClosed_mk (by
    simp [lam2, isClosedAt_of_isClosed 1 hm_cl, isClosedAt_of_isClosed 3 predT_cl])
  have hlam2_bwt : lam2.bvarWellTyped = true := by
    simp [lam2, hm_bv0, predT_bwt, hp_bv 0, hp_bv 1, hp_bv 2]
  have h2 := validConv_lam_app_closed (Term.isClosed_numeral n) (Term.typeOf_numeral n)
    hlam2_bwt hlam2_cl
  simp only [Term.openTerm_app, Term.openTerm_recNat, Term.openTerm_bvar,
    Term.openTerm_of_noLooseBVar hm_nl, Term.openTerm_lam,
    Term.openTerm_of_noLooseBVar (Term.noLooseBVar_mono (Nat.zero_le 2) _ hp_nl), Nat.reduceAdd,
    show (0 : ℕ) = 2 ↔ False by decide, ↓reduceIte] at h2
  have hpre : ValidBetaIotaConv (.app (.app subT (.numeral m)) (.numeral n))
      (.app (.app (.app (.recNat .nat) (.numeral n)) (.numeral m))
        (.lam .nat (.lam .nat (.app predT (.bvar 0 .nat))))) :=
    (ValidBetaIotaConv.app_left h1).trans h2
  refine hpre.trans ?_
  clear h1 h2 hlam2_cl hlam2_bwt hpre
  induction n with
  | zero =>
    rw [Term.numeral_zero]
    exact validConv_recNat_zero (τ := .nat) (b := .numeral m) (Term.typeOf_numeral m)
      (by simp [predT_ty])
  | succ k ih =>
    rw [Term.numeral_succ]
    have hstep := validConv_recNat_succ (τ := .nat) (n := .numeral k) (b := .numeral m)
      (s := .lam .nat (.lam .nat (.app predT (.bvar 0 .nat)))) (Term.typeOf_numeral k)
      (Term.typeOf_numeral m) (by simp [predT_ty])
    have hlamS_cl : (Term.lam .nat (.lam .nat (.app predT (.bvar 0 .nat)))).isClosed = true :=
      isClosed_mk (by simp [isClosedAt_of_isClosed 2 predT_cl])
    have hlamS_bwt : (Term.lam .nat (.lam .nat (.app predT (.bvar 0 .nat)))).bvarWellTyped =
        true := by simp [predT_bwt, hp_bv 0, hp_bv 1]
    have h3a := validConv_lam_app_closed (Term.isClosed_numeral k) (Term.typeOf_numeral k)
      hlamS_bwt hlamS_cl
    simp only [Term.openTerm_lam, Term.openTerm_app,
      Term.openTerm_of_noLooseBVar (Term.noLooseBVar_mono (Nat.zero_le 1) _ hp_nl),
      Term.openTerm_bvar, Nat.reduceAdd, show (0 : ℕ) = 1 ↔ False by decide, ↓reduceIte] at h3a
    have h3b := validConv_lam_app_closed (τ := .nat) (body := .app predT (.bvar 0 .nat))
      (s := .app (.app (.app (.recNat .nat) (.numeral k)) (.numeral m))
        (.lam .nat (.lam .nat (.app predT (.bvar 0 .nat)))))
      (isClosed_mk (by simp [Term.isClosedAt_numeral, isClosedAt_of_isClosed 2 predT_cl]))
      (by simp [Term.typeOf_numeral, predT_ty])
      (by simp [predT_bwt, hp_bv 0])
      (isClosed_mk (by simp [isClosedAt_of_isClosed 1 predT_cl]))
    simp only [Term.openTerm_app, Term.openTerm_of_noLooseBVar hp_nl, Term.openTerm_bvar,
      ↓reduceIte] at h3b
    have hrec_conv : ValidBetaIotaConv
        (.app predT (.app (.app (.app (.recNat .nat) (.numeral k)) (.numeral m))
          (.lam .nat (.lam .nat (.app predT (.bvar 0 .nat))))))
        (.app predT (.numeral (m - k))) := ValidBetaIotaConv.app_right ih
    rw [Nat.sub_succ]
    exact hstep.trans ((ValidBetaIotaConv.app_left h3a).trans
      (h3b.trans (hrec_conv.trans (predT_conv (m - k)))))

private def addT : Term :=
  .lam .nat (.lam .nat (.app (.app (.app (.recNat .nat) (.bvar 0 .nat)) (.bvar 1 .nat))
    (.lam .nat (.lam .nat (.app .succ (.bvar 0 .nat))))))

private lemma addT_cl : addT.isClosed = true := isClosed_mk (by simp [addT])
private lemma addT_bwt : addT.bvarWellTyped = true := by simp [addT]
private lemma addT_ty : addT.typeOf = some (.arrow .nat (.arrow .nat .nat)) := by simp [addT]

private lemma addT_conv (m n : ℕ) :
    ValidBetaIotaConv (.app (.app addT (.numeral m)) (.numeral n)) (.numeral (m + n)) := by
  have hm_cl := Term.isClosed_numeral m
  have hm_nl := Term.isClosed_imp_noLooseBVar hm_cl
  have hm_bv := Term.isClosed_imp_bvarHasType hm_cl 0 .nat
  have h1 := validConv_lam_app_closed hm_cl (Term.typeOf_numeral m) addT_bwt addT_cl
  simp only [Term.openTerm_lam, Term.openTerm_app, Term.openTerm_recNat, Term.openTerm_bvar,
    Term.openTerm_succ, Nat.reduceAdd, show (0 : ℕ) = 1 ↔ False by decide,
    show (0 : ℕ) = 3 ↔ False by decide, ↓reduceIte] at h1
  have h2 := validConv_lam_app_closed (Term.isClosed_numeral n) (Term.typeOf_numeral n)
    (τ := .nat) (body := .app (.app (.app (.recNat .nat) (.bvar 0 .nat)) (.numeral m))
      (.lam .nat (.lam .nat (.app .succ (.bvar 0 .nat)))))
    (by simp [hm_bv]) (isClosed_mk (by simp [isClosedAt_of_isClosed 1 hm_cl]))
  simp only [Term.openTerm_app, Term.openTerm_recNat, Term.openTerm_bvar,
    Term.openTerm_of_noLooseBVar hm_nl, Term.openTerm_lam, Term.openTerm_succ, Nat.reduceAdd,
    show (0 : ℕ) = 2 ↔ False by decide, ↓reduceIte] at h2
  refine ((ValidBetaIotaConv.app_left h1).trans h2).trans ?_
  clear h1 h2
  induction n with
  | zero =>
    rw [Term.numeral_zero]
    exact validConv_recNat_zero (τ := .nat) (b := .numeral m) (Term.typeOf_numeral m) (by simp)
  | succ k ih =>
    rw [Term.numeral_succ]
    have hstep := validConv_recNat_succ (τ := .nat) (n := .numeral k) (b := .numeral m)
      (s := .lam .nat (.lam .nat (.app .succ (.bvar 0 .nat)))) (Term.typeOf_numeral k)
      (Term.typeOf_numeral m) (by simp)
    have h3a := validConv_lam_app_closed (Term.isClosed_numeral k) (Term.typeOf_numeral k)
      (τ := .nat) (body := .lam .nat (.app .succ (.bvar 0 .nat))) (by simp) (isClosed_mk (by simp))
    simp only [Term.openTerm_lam, Term.openTerm_app, Term.openTerm_succ, Term.openTerm_bvar,
      Nat.reduceAdd, show (0 : ℕ) = 1 ↔ False by decide, ↓reduceIte] at h3a
    have h3b := validConv_lam_app_closed (τ := .nat) (body := .app .succ (.bvar 0 .nat))
      (s := .app (.app (.app (.recNat .nat) (.numeral k)) (.numeral m))
        (.lam .nat (.lam .nat (.app .succ (.bvar 0 .nat)))))
      (isClosed_mk (by simp [Term.isClosedAt_numeral])) (by simp [Term.typeOf_numeral])
      (by simp) (isClosed_mk (by simp))
    simp only [Term.openTerm_app, Term.openTerm_succ, Term.openTerm_bvar, ↓reduceIte] at h3b
    rw [Nat.add_succ, Term.numeral_succ]
    exact hstep.trans ((ValidBetaIotaConv.app_left h3a).trans
      (h3b.trans (ValidBetaIotaConv.app_right ih)))

private def leBoolT : Term :=
  .lam .nat (.lam .nat (.app isZeroBoolT (.app (.app subT (.bvar 1 .nat)) (.bvar 0 .nat))))

private lemma leBoolT_cl : leBoolT.isClosed = true := isClosed_mk (by
  simp [leBoolT, isClosedAt_of_isClosed 2 isZeroBoolT_cl, isClosedAt_of_isClosed 2 subT_cl])
private lemma leBoolT_bwt : leBoolT.bvarWellTyped = true := by
  simp [leBoolT, isZeroBoolT_bwt, subT_bwt,
    Term.isClosed_imp_bvarHasType isZeroBoolT_cl, Term.isClosed_imp_bvarHasType subT_cl]
private lemma leBoolT_ty : leBoolT.typeOf = some (.arrow .nat (.arrow .nat .bool)) := by
  simp [leBoolT, isZeroBoolT_ty, subT_ty]

private lemma leBoolT_conv (m n : ℕ) :
    ValidBetaIotaConv (.app (.app leBoolT (.numeral m)) (.numeral n))
      (if m ≤ n then .tt else .ff) := by
  have hm_cl := Term.isClosed_numeral m
  have hm_nl := Term.isClosed_imp_noLooseBVar hm_cl
  have hm_bv := Term.isClosed_imp_bvarHasType hm_cl 0 .nat
  have hiz_nl := Term.isClosed_imp_noLooseBVar isZeroBoolT_cl
  have hsub_nl := Term.isClosed_imp_noLooseBVar subT_cl
  have h1 := validConv_lam_app_closed hm_cl (Term.typeOf_numeral m) leBoolT_bwt leBoolT_cl
  simp only [Term.openTerm_lam, Term.openTerm_app,
    Term.openTerm_of_noLooseBVar (Term.noLooseBVar_mono (Nat.zero_le 1) _ hiz_nl),
    Term.openTerm_of_noLooseBVar (Term.noLooseBVar_mono (Nat.zero_le 1) _ hsub_nl),
    Term.openTerm_bvar, Nat.reduceAdd, show (0 : ℕ) = 1 ↔ False by decide, ↓reduceIte] at h1
  have h2 := validConv_lam_app_closed (Term.isClosed_numeral n) (Term.typeOf_numeral n)
    (τ := .nat) (body := .app isZeroBoolT (.app (.app subT (.numeral m)) (.bvar 0 .nat)))
    (by simp [isZeroBoolT_bwt, subT_bwt, hm_bv,
      Term.isClosed_imp_bvarHasType isZeroBoolT_cl, Term.isClosed_imp_bvarHasType subT_cl])
    (isClosed_mk (by
      simp [isClosedAt_of_isClosed 1 isZeroBoolT_cl, isClosedAt_of_isClosed 1 subT_cl,
        isClosedAt_of_isClosed 1 hm_cl]))
  simp only [Term.openTerm_app, Term.openTerm_of_noLooseBVar hiz_nl,
    Term.openTerm_of_noLooseBVar hsub_nl, Term.openTerm_of_noLooseBVar hm_nl,
    Term.openTerm_bvar, ↓reduceIte] at h2
  have hres := ((ValidBetaIotaConv.app_left h1).trans h2).trans
    ((ValidBetaIotaConv.app_right (subT_conv m n)).trans (isZeroBoolT_conv (m - n)))
  simpa [leBoolT, Nat.sub_eq_zero_iff_le] using hres

private def andBoolT : Term :=
  .lam .bool (.lam .bool (.app (.app (.app (.cases .bool) (.bvar 1 .bool)) (.bvar 0 .bool)) .ff))

private lemma andBoolT_cl : andBoolT.isClosed = true := isClosed_mk (by simp [andBoolT])
private lemma andBoolT_bwt : andBoolT.bvarWellTyped = true := by simp [andBoolT]
private lemma andBoolT_ty : andBoolT.typeOf = some (.arrow .bool (.arrow .bool .bool)) := by
  simp [andBoolT]

private lemma andBoolT_conv (b₁ b₂ : Bool) :
    ValidBetaIotaConv (.app (.app andBoolT (if b₁ then .tt else .ff)) (if b₂ then .tt else .ff))
      (if b₁ && b₂ then .tt else .ff) := by
  let t₁ := if b₁ then Term.tt else .ff
  let t₂ := if b₂ then Term.tt else .ff
  have h1cl : t₁.isClosed = true := by cases b₁ <;> exact isClosed_mk (by simp [t₁])
  have h2cl : t₂.isClosed = true := by cases b₂ <;> exact isClosed_mk (by simp [t₂])
  have h1ty : t₁.typeOf = some .bool := by cases b₁ <;> simp [t₁]
  have h2ty : t₂.typeOf = some .bool := by cases b₂ <;> simp [t₂]
  have h1nl : t₁.noLooseBVar 0 = true := Term.isClosed_imp_noLooseBVar h1cl
  have h1bv : t₁.bvarHasType 0 .bool = true := Term.isClosed_imp_bvarHasType h1cl 0 .bool
  have h1bwt : t₁.bvarWellTyped = true := by cases b₁ <;> simp [t₁]
  have h1 := validConv_lam_app_closed h1cl h1ty andBoolT_bwt andBoolT_cl
  simp only [Term.openTerm_lam, Term.openTerm_app, Term.openTerm_cases,
    Term.openTerm_bvar, Term.openTerm_ff, Nat.reduceAdd,
    show (0 : ℕ) = 1 ↔ False by decide, ↓reduceIte] at h1
  have h2 := validConv_lam_app_closed h2cl h2ty (τ := .bool)
    (body := .app (.app (.app (.cases .bool) t₁) (.bvar 0 .bool)) .ff)
    (by simp [h1bv, h1bwt]) (isClosed_mk (by simp [isClosedAt_of_isClosed 1 h1cl]))
  simp only [Term.openTerm_app, Term.openTerm_cases, Term.openTerm_of_noLooseBVar h1nl,
    Term.openTerm_bvar, ↓reduceIte, Term.openTerm_ff] at h2
  refine (ValidBetaIotaConv.app_left h1).trans (h2.trans ?_)
  cases b₁ <;> cases b₂ <;> simp [t₁, t₂, validConv_cases_true, validConv_cases_false]

/-- Closed, $\lambda$-well-typed boolean equality combinator `eqNatBoolT : ℕ → ℕ → 𝔹`. -/
def eqNatBoolT : Term :=
  .lam .nat (.lam .nat (.app (.app andBoolT (.app (.app leBoolT (.bvar 1 .nat)) (.bvar 0 .nat)))
    (.app (.app leBoolT (.bvar 0 .nat)) (.bvar 1 .nat))))

lemma eqNatBoolT_cl : eqNatBoolT.isClosed = true := isClosed_mk (by
  simp [eqNatBoolT, isClosedAt_of_isClosed 2 andBoolT_cl, isClosedAt_of_isClosed 2 leBoolT_cl])
lemma eqNatBoolT_bwt : eqNatBoolT.bvarWellTyped = true := by
  simp [eqNatBoolT, andBoolT_bwt, leBoolT_bwt, Term.isClosed_imp_bvarHasType andBoolT_cl,
    Term.isClosed_imp_bvarHasType leBoolT_cl]
lemma eqNatBoolT_ty : eqNatBoolT.typeOf = some (.arrow .nat (.arrow .nat .bool)) := by
  simp [eqNatBoolT, andBoolT_ty, leBoolT_ty]

lemma eqNatBoolT_conv (m n : ℕ) :
    ValidBetaIotaConv (.app (.app eqNatBoolT (.numeral m)) (.numeral n))
      (if m = n then .tt else .ff) := by
  have hm_cl := Term.isClosed_numeral m
  have hm_nl := Term.isClosed_imp_noLooseBVar hm_cl
  have hm_bv := Term.isClosed_imp_bvarHasType hm_cl 0 .nat
  have hand_nl := Term.isClosed_imp_noLooseBVar andBoolT_cl
  have hle_nl := Term.isClosed_imp_noLooseBVar leBoolT_cl
  have h1 := validConv_lam_app_closed hm_cl (Term.typeOf_numeral m) eqNatBoolT_bwt eqNatBoolT_cl
  simp only [Term.openTerm_lam, Term.openTerm_app,
    Term.openTerm_of_noLooseBVar (Term.noLooseBVar_mono (Nat.zero_le 1) _ hand_nl),
    Term.openTerm_of_noLooseBVar (Term.noLooseBVar_mono (Nat.zero_le 1) _ hle_nl),
    Term.openTerm_bvar, Nat.reduceAdd, show (0 : ℕ) = 1 ↔ False by decide, ↓reduceIte] at h1
  have h2 := validConv_lam_app_closed (Term.isClosed_numeral n) (Term.typeOf_numeral n)
    (τ := .nat) (body := .app (.app andBoolT (.app (.app leBoolT (.numeral m)) (.bvar 0 .nat)))
      (.app (.app leBoolT (.bvar 0 .nat)) (.numeral m)))
    (by simp [andBoolT_bwt, leBoolT_bwt, hm_bv,
      Term.isClosed_imp_bvarHasType andBoolT_cl, Term.isClosed_imp_bvarHasType leBoolT_cl])
    (isClosed_mk (by
      simp [isClosedAt_of_isClosed 1 andBoolT_cl, isClosedAt_of_isClosed 1 leBoolT_cl,
        isClosedAt_of_isClosed 1 hm_cl]))
  simp only [Term.openTerm_app, Term.openTerm_of_noLooseBVar hand_nl,
    Term.openTerm_of_noLooseBVar hle_nl, Term.openTerm_of_noLooseBVar hm_nl,
    Term.openTerm_bvar, ↓reduceIte] at h2
  have h3 := (ValidBetaIotaConv.app (ValidBetaIotaConv.app_right (leBoolT_conv m n))
    (leBoolT_conv n m)).trans (by simpa using andBoolT_conv (decide (m ≤ n)) (decide (n ≤ m)))
  simpa [eqNatBoolT, Nat.le_antisymm_iff] using
    (ValidBetaIotaConv.app_left h1).trans (h2.trans h3)

/-! ### System T Pairing (`Nat.pair`) and Unpairing (`Nat.unpair`) Combinators -/

private def mulT : Term :=
  .lam .nat (.lam .nat (.app (.app (.app (.recNat .nat) (.bvar 0 .nat)) .zero)
    (.lam .nat (.lam .nat (.app (.app addT (.bvar 3 .nat)) (.bvar 0 .nat))))))

private lemma mulT_cl : mulT.isClosed = true :=
  isClosed_mk (by simp [mulT, isClosedAt_of_isClosed 4 addT_cl])
private lemma mulT_bwt : mulT.bvarWellTyped = true := by
  simp [mulT, addT_bwt, Term.isClosed_imp_bvarHasType addT_cl]
private lemma mulT_ty : mulT.typeOf = some (.arrow .nat (.arrow .nat .nat)) := by
  simp [mulT, addT_ty]

private lemma mulT_conv (m n : ℕ) :
    ValidBetaIotaConv (.app (.app mulT (.numeral m)) (.numeral n)) (.numeral (m * n)) := by
  have hm_cl := Term.isClosed_numeral m
  have hm_nl := Term.isClosed_imp_noLooseBVar hm_cl
  have hm_bv0 := Term.isClosed_imp_bvarHasType hm_cl 0 .nat
  have hm_bv1 := Term.isClosed_imp_bvarHasType hm_cl 1 .nat
  have hm_bv2 := Term.isClosed_imp_bvarHasType hm_cl 2 .nat
  have hadd_nl := Term.isClosed_imp_noLooseBVar addT_cl
  have h1 := validConv_lam_app_closed hm_cl (Term.typeOf_numeral m) mulT_bwt mulT_cl
  simp only [Term.openTerm_lam, Term.openTerm_app, Term.openTerm_recNat, Term.openTerm_bvar,
    Term.openTerm_zero,
    Term.openTerm_of_noLooseBVar (Term.noLooseBVar_mono (Nat.zero_le 3) _ hadd_nl), Nat.reduceAdd,
    show (0 : ℕ) = 1 ↔ False by decide, show (0 : ℕ) = 3 ↔ False by decide, ↓reduceIte] at h1
  have h2 := validConv_lam_app_closed (Term.isClosed_numeral n) (Term.typeOf_numeral n)
    (τ := .nat) (body := .app (.app (.app (.recNat .nat) (.bvar 0 .nat)) .zero)
      (.lam .nat (.lam .nat (.app (.app addT (.numeral m)) (.bvar 0 .nat)))))
    (by simp [addT_bwt, hm_bv0, hm_bv1, hm_bv2, Term.isClosed_imp_bvarHasType addT_cl])
    (isClosed_mk (by simp [isClosedAt_of_isClosed 3 hm_cl, isClosedAt_of_isClosed 3 addT_cl]))
  simp only [Term.openTerm_app, Term.openTerm_recNat, Term.openTerm_bvar,
    Term.openTerm_zero, Term.openTerm_lam,
    Term.openTerm_of_noLooseBVar (Term.noLooseBVar_mono (Nat.zero_le 2) _ hadd_nl),
    Term.openTerm_of_noLooseBVar (Term.noLooseBVar_mono (Nat.zero_le 2) _ hm_nl), Nat.reduceAdd,
    show (0 : ℕ) = 2 ↔ False by decide, ↓reduceIte] at h2
  refine ((ValidBetaIotaConv.app_left h1).trans h2).trans ?_
  clear h1 h2
  induction n with
  | zero =>
    rw [Nat.mul_zero, Term.numeral_zero]
    exact validConv_recNat_zero (τ := .nat) (b := .zero) (by simp) (by simp [addT_ty])
  | succ k ih =>
    rw [Term.numeral_succ]
    let stepFn : Term := .lam .nat (.lam .nat (.app (.app addT (.numeral m)) (.bvar 0 .nat)))
    have hstep := validConv_recNat_succ (τ := .nat) (n := .numeral k) (b := .zero) (s := stepFn)
      (Term.typeOf_numeral k) (by simp) (by simp [stepFn, addT_ty])
    have hstep_cl : stepFn.isClosed = true := isClosed_mk (by
      simp [stepFn, isClosedAt_of_isClosed 2 addT_cl, isClosedAt_of_isClosed 2 hm_cl])
    have hstep_bwt : stepFn.bvarWellTyped = true := by
      simp [stepFn, addT_bwt, hm_bv0, hm_bv1, Term.isClosed_imp_bvarHasType addT_cl]
    have h3a := validConv_lam_app_closed (Term.isClosed_numeral k) (Term.typeOf_numeral k)
      hstep_bwt hstep_cl
    simp only [Term.openTerm_lam, Term.openTerm_app,
      Term.openTerm_of_noLooseBVar (Term.noLooseBVar_mono (Nat.zero_le 1) _ hadd_nl),
      Term.openTerm_of_noLooseBVar (Term.noLooseBVar_mono (Nat.zero_le 1) _ hm_nl),
      Term.openTerm_bvar, Nat.reduceAdd, show (0 : ℕ) = 1 ↔ False by decide, ↓reduceIte] at h3a
    have h3b := validConv_lam_app_closed (τ := .nat)
      (body := .app (.app addT (.numeral m)) (.bvar 0 .nat))
      (s := .app (.app (.app (.recNat .nat) (.numeral k)) .zero) stepFn)
      (isClosed_mk (by simp [stepFn, Term.isClosedAt_numeral, isClosedAt_of_isClosed 2 addT_cl,
        isClosedAt_of_isClosed 2 hm_cl]))
      (by simp [stepFn, Term.typeOf_numeral, addT_ty])
      (by simp [addT_bwt, hm_bv0, Term.isClosed_imp_bvarHasType addT_cl])
      (isClosed_mk (by simp [isClosedAt_of_isClosed 1 addT_cl, isClosedAt_of_isClosed 1 hm_cl]))
    simp only [Term.openTerm_app, Term.openTerm_of_noLooseBVar hadd_nl,
      Term.openTerm_of_noLooseBVar hm_nl, Term.openTerm_bvar, ↓reduceIte] at h3b
    have hmul : ValidBetaIotaConv (.app (.app addT (.numeral m)) (.numeral (m * k)))
        (.numeral (m * k + m)) := by
      simpa [Nat.add_comm] using addT_conv m (m * k)
    rw [Nat.mul_succ]
    exact hstep.trans ((ValidBetaIotaConv.app_left h3a).trans
      (h3b.trans ((ValidBetaIotaConv.app_right ih).trans hmul)))

private def ltBoolT : Term :=
  .lam .nat (.lam .nat (.app (.app leBoolT (.app .succ (.bvar 1 .nat))) (.bvar 0 .nat)))

private lemma ltBoolT_cl : ltBoolT.isClosed = true :=
  isClosed_mk (by simp [ltBoolT, isClosedAt_of_isClosed 2 leBoolT_cl])
private lemma ltBoolT_bwt : ltBoolT.bvarWellTyped = true := by
  simp [ltBoolT, leBoolT_bwt, Term.isClosed_imp_bvarHasType leBoolT_cl]
private lemma ltBoolT_ty : ltBoolT.typeOf = some (.arrow .nat (.arrow .nat .bool)) := by
  simp [ltBoolT, leBoolT_ty]

private lemma ltBoolT_conv (m n : ℕ) :
    ValidBetaIotaConv (.app (.app ltBoolT (.numeral m)) (.numeral n))
      (if m < n then .tt else .ff) := by
  have hm_cl := Term.isClosed_numeral m
  have hm_nl := Term.isClosed_imp_noLooseBVar hm_cl
  have hm_bv := Term.isClosed_imp_bvarHasType hm_cl 0 .nat
  have hle_nl := Term.isClosed_imp_noLooseBVar leBoolT_cl
  have h1 := validConv_lam_app_closed hm_cl (Term.typeOf_numeral m) ltBoolT_bwt ltBoolT_cl
  simp only [Term.openTerm_lam, Term.openTerm_app,
    Term.openTerm_of_noLooseBVar (Term.noLooseBVar_mono (Nat.zero_le 1) _ hle_nl),
    Term.openTerm_succ, Term.openTerm_bvar, Nat.reduceAdd,
    show (0 : ℕ) = 1 ↔ False by decide, ↓reduceIte] at h1
  have h2 := validConv_lam_app_closed (Term.isClosed_numeral n) (Term.typeOf_numeral n)
    (τ := .nat) (body := .app (.app leBoolT (.app .succ (.numeral m))) (.bvar 0 .nat))
    (by simp [leBoolT_bwt, hm_bv, Term.isClosed_imp_bvarHasType leBoolT_cl])
    (isClosed_mk (by simp [isClosedAt_of_isClosed 1 leBoolT_cl, isClosedAt_of_isClosed 1 hm_cl]))
  simp only [Term.openTerm_app, Term.openTerm_of_noLooseBVar hle_nl, Term.openTerm_succ,
    Term.openTerm_of_noLooseBVar hm_nl, Term.openTerm_bvar, ↓reduceIte] at h2
  have hc := leBoolT_conv (m + 1) n
  rw [Term.numeral_succ] at hc
  simpa [ltBoolT, Nat.succ_le_iff] using ((ValidBetaIotaConv.app_left h1).trans h2).trans hc

/-- System T combinator computing Cantor pairing
`Nat.pair a b = if a < b then b*b + a else a*a + a + b`. -/
def pairT : Term :=
  .lam .nat (.lam .nat (.app (.app (.app (.cases .nat)
      (.app (.app ltBoolT (.bvar 1 .nat)) (.bvar 0 .nat)))
    (.app (.app addT (.app (.app mulT (.bvar 0 .nat)) (.bvar 0 .nat))) (.bvar 1 .nat)))
    (.app (.app addT (.app (.app addT (.app (.app mulT (.bvar 1 .nat)) (.bvar 1 .nat)))
      (.bvar 1 .nat))) (.bvar 0 .nat))))

lemma pairT_cl : pairT.isClosed = true := isClosed_mk (by
  simp [pairT, isClosedAt_of_isClosed 2 ltBoolT_cl, isClosedAt_of_isClosed 2 addT_cl,
    isClosedAt_of_isClosed 2 mulT_cl])
lemma pairT_bwt : pairT.bvarWellTyped = true := by
  simp [pairT, ltBoolT_bwt, addT_bwt, mulT_bwt, Term.isClosed_imp_bvarHasType ltBoolT_cl,
    Term.isClosed_imp_bvarHasType addT_cl, Term.isClosed_imp_bvarHasType mulT_cl]
lemma pairT_ty : pairT.typeOf = some (.arrow .nat (.arrow .nat .nat)) := by
  simp [pairT, ltBoolT_ty, addT_ty, mulT_ty]

lemma pairT_conv (a b : ℕ) :
    ValidBetaIotaConv (.app (.app pairT (.numeral a)) (.numeral b))
      (.numeral (Nat.pair a b)) := by
  have ha_cl := Term.isClosed_numeral a
  have ha_nl := Term.isClosed_imp_noLooseBVar ha_cl
  have ha_bv := Term.isClosed_imp_bvarHasType ha_cl 0 .nat
  have hlt_nl := Term.isClosed_imp_noLooseBVar ltBoolT_cl
  have hadd_nl := Term.isClosed_imp_noLooseBVar addT_cl
  have hmul_nl := Term.isClosed_imp_noLooseBVar mulT_cl
  have h1 := validConv_lam_app_closed ha_cl (Term.typeOf_numeral a) pairT_bwt pairT_cl
  simp only [Term.openTerm_lam, Term.openTerm_app, Term.openTerm_cases,
    Term.openTerm_of_noLooseBVar (Term.noLooseBVar_mono (Nat.zero_le 1) _ hlt_nl),
    Term.openTerm_of_noLooseBVar (Term.noLooseBVar_mono (Nat.zero_le 1) _ hadd_nl),
    Term.openTerm_of_noLooseBVar (Term.noLooseBVar_mono (Nat.zero_le 1) _ hmul_nl),
    Term.openTerm_bvar, Nat.reduceAdd, show (0 : ℕ) = 1 ↔ False by decide, ↓reduceIte] at h1
  have h2 := validConv_lam_app_closed (Term.isClosed_numeral b) (Term.typeOf_numeral b)
    (τ := .nat) (body := .app (.app (.app (.cases .nat)
        (.app (.app ltBoolT (.numeral a)) (.bvar 0 .nat)))
      (.app (.app addT (.app (.app mulT (.bvar 0 .nat)) (.bvar 0 .nat))) (.numeral a)))
      (.app (.app addT (.app (.app addT (.app (.app mulT (.numeral a)) (.numeral a)))
        (.numeral a))) (.bvar 0 .nat)))
    (by simp [ltBoolT_bwt, addT_bwt, mulT_bwt, ha_bv, Term.isClosed_imp_bvarHasType ltBoolT_cl,
      Term.isClosed_imp_bvarHasType addT_cl, Term.isClosed_imp_bvarHasType mulT_cl])
    (isClosed_mk (by simp [isClosedAt_of_isClosed 1 ltBoolT_cl, isClosedAt_of_isClosed 1 addT_cl,
      isClosedAt_of_isClosed 1 mulT_cl, isClosedAt_of_isClosed 1 ha_cl]))
  simp only [Term.openTerm_app, Term.openTerm_cases, Term.openTerm_of_noLooseBVar hlt_nl,
    Term.openTerm_of_noLooseBVar hadd_nl, Term.openTerm_of_noLooseBVar hmul_nl,
    Term.openTerm_of_noLooseBVar ha_nl, Term.openTerm_bvar, ↓reduceIte] at h2
  have hc := ltBoolT_conv a b
  have hl1 : ValidBetaIotaConv
      (.app (.app addT (.app (.app mulT (.numeral b)) (.numeral b))) (.numeral a))
      (.numeral (b * b + a)) :=
    (ValidBetaIotaConv.app_left (ValidBetaIotaConv.app_right (mulT_conv b b))).trans
      (addT_conv (b * b) a)
  have hl2 : ValidBetaIotaConv
      (.app (.app addT (.app (.app addT (.app (.app mulT (.numeral a)) (.numeral a)))
        (.numeral a))) (.numeral b))
      (.numeral (a * a + a + b)) :=
    (ValidBetaIotaConv.app_left (ValidBetaIotaConv.app_right
      ((ValidBetaIotaConv.app_left (ValidBetaIotaConv.app_right (mulT_conv a a))).trans
        (addT_conv (a * a) a)))).trans (addT_conv (a * a + a) b)
  refine (ValidBetaIotaConv.app_left h1).trans (h2.trans ?_)
  by_cases hab : a < b
  · have hc' : ValidBetaIotaConv (.app (.app ltBoolT (.numeral a)) (.numeral b)) .tt := by
      simpa [hab] using hc
    have hcase := validConv_cases_true (τ := .nat)
      (t := .app (.app addT (.app (.app mulT (.numeral b)) (.numeral b))) (.numeral a))
      (s := .app (.app addT (.app (.app addT (.app (.app mulT (.numeral a)) (.numeral a)))
        (.numeral a))) (.numeral b))
      (by simp [addT_ty, mulT_ty]) (by simp [addT_ty, mulT_ty])
    simpa [Nat.pair, hab] using ((ValidBetaIotaConv.app_left
      (ValidBetaIotaConv.app_left (ValidBetaIotaConv.app_right hc'))).trans hcase).trans hl1
  · have hc' : ValidBetaIotaConv (.app (.app ltBoolT (.numeral a)) (.numeral b)) .ff := by
      simpa [hab] using hc
    have hcase := validConv_cases_false (τ := .nat)
      (t := .app (.app addT (.app (.app mulT (.numeral b)) (.numeral b))) (.numeral a))
      (s := .app (.app addT (.app (.app addT (.app (.app mulT (.numeral a)) (.numeral a)))
        (.numeral a))) (.numeral b))
      (by simp [addT_ty, mulT_ty]) (by simp [addT_ty, mulT_ty])
    simpa [Nat.pair, hab] using ((ValidBetaIotaConv.app_left
      (ValidBetaIotaConv.app_left (ValidBetaIotaConv.app_right hc'))).trans hcase).trans hl2

private def unpairSuccStep (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 < p.2 then
    if p.1 + 1 < p.2 then (p.1 + 1, p.2) else (p.2, 0)
  else
    if p.2 < p.1 then (p.1, p.2 + 1) else (0, p.1 + 1)

private lemma nat_pair_unpairSuccStep (p : ℕ × ℕ) :
    Nat.pair (unpairSuccStep p).1 (unpairSuccStep p).2 = Nat.pair p.1 p.2 + 1 := by
  rcases p with ⟨a, b⟩
  dsimp only [unpairSuccStep]
  by_cases h1 : a < b
  · simp only [h1, ↓reduceIte, Nat.pair]
    by_cases h2 : a + 1 < b
    · simp only [h2, ↓reduceIte]; omega
    · have heq : b = a + 1 := by omega
      subst heq; simp only [lt_self_iff_false, ↓reduceIte, Nat.not_lt_zero]; ring
  · simp only [h1, ↓reduceIte]
    by_cases h2 : b < a
    · simp only [h2, ↓reduceIte, Nat.pair]
      have h3 : ¬ a < b + 1 := by omega
      simp only [h1, h3, ↓reduceIte]; omega
    · have heq : b = a := by omega
      subst heq; simp only [h2, ↓reduceIte, Nat.pair, Nat.zero_lt_succ]; ring

private lemma iterate_unpairSuccStep (n : ℕ) : unpairSuccStep^[n] (0, 0) = n.unpair := by
  suffices h : Nat.pair (unpairSuccStep^[n] (0, 0)).1 (unpairSuccStep^[n] (0, 0)).2 = n by
    have h' := congrArg Nat.unpair h
    rwa [Nat.unpair_pair] at h'
  induction n with
  | zero => simp [Nat.pair]
  | succ k ih => rw [Function.iterate_succ_apply', nat_pair_unpairSuccStep, ih]

/-- One step of the inverse Cantor-pairing traversal `unpairSuccStep` in System T. -/
private def unpairStepT : Term :=
  .lam .nat (.lam (.prod .nat .nat)
    (.app (.app (.split .nat .nat (.prod .nat .nat)) (.bvar 0 (.prod .nat .nat)))
      (.lam .nat (.lam .nat
        (.app (.app (.app (.cases (.prod .nat .nat))
            (.app (.app ltBoolT (.bvar 1 .nat)) (.bvar 0 .nat)))
          (.app (.app (.app (.cases (.prod .nat .nat))
              (.app (.app ltBoolT (.app .succ (.bvar 1 .nat))) (.bvar 0 .nat)))
            (.pair (.app .succ (.bvar 1 .nat)) (.bvar 0 .nat)))
            (.pair (.bvar 0 .nat) .zero)))
        (.app (.app (.app (.cases (.prod .nat .nat))
            (.app (.app ltBoolT (.bvar 0 .nat)) (.bvar 1 .nat)))
          (.pair (.bvar 1 .nat) (.app .succ (.bvar 0 .nat))))
          (.pair .zero (.app .succ (.bvar 1 .nat)))))))))

private lemma unpairStepT_cl : unpairStepT.isClosed = true :=
  isClosed_mk (by simp [unpairStepT, isClosedAt_of_isClosed 4 ltBoolT_cl])
private lemma unpairStepT_bwt : unpairStepT.bvarWellTyped = true := by
  simp [unpairStepT, ltBoolT_bwt, Term.isClosed_imp_bvarHasType ltBoolT_cl]
private lemma unpairStepT_ty :
    unpairStepT.typeOf = some (.arrow .nat (.arrow (.prod .nat .nat) (.prod .nat .nat))) := by
  simp [unpairStepT, ltBoolT_ty]

private def unpairPairT : Term :=
  .lam .nat (.app (.app (.app (.recNat (.prod .nat .nat)) (.bvar 0 .nat))
    (.pair .zero .zero)) unpairStepT)

private lemma unpairPairT_cl : unpairPairT.isClosed = true :=
  isClosed_mk (by simp [unpairPairT, isClosedAt_of_isClosed 1 unpairStepT_cl])
private lemma unpairPairT_bwt : unpairPairT.bvarWellTyped = true := by
  simp [unpairPairT, unpairStepT_bwt, Term.isClosed_imp_bvarHasType unpairStepT_cl]
private lemma unpairPairT_ty : unpairPairT.typeOf = some (.arrow .nat (.prod .nat .nat)) := by
  simp [unpairPairT, unpairStepT_ty]

private def fstNatT : Term :=
  .lam (.prod .nat .nat) (.app (.app (.split .nat .nat .nat) (.bvar 0 (.prod .nat .nat)))
    (.lam .nat (.lam .nat (.bvar 1 .nat))))

private def sndNatT : Term :=
  .lam (.prod .nat .nat) (.app (.app (.split .nat .nat .nat) (.bvar 0 (.prod .nat .nat)))
    (.lam .nat (.lam .nat (.bvar 0 .nat))))

private def unpairLeftT : Term :=
  .lam .nat (.app fstNatT (.app unpairPairT (.bvar 0 .nat)))
private def unpairRightT : Term :=
  .lam .nat (.app sndNatT (.app unpairPairT (.bvar 0 .nat)))

private lemma fstNatT_cl : fstNatT.isClosed = true := isClosed_mk (by simp [fstNatT])
private lemma fstNatT_bwt : fstNatT.bvarWellTyped = true := by simp [fstNatT]
private lemma fstNatT_ty : fstNatT.typeOf = some (.arrow (.prod .nat .nat) .nat) := by
  simp [fstNatT]

private lemma sndNatT_cl : sndNatT.isClosed = true := isClosed_mk (by simp [sndNatT])
private lemma sndNatT_bwt : sndNatT.bvarWellTyped = true := by simp [sndNatT]
private lemma sndNatT_ty : sndNatT.typeOf = some (.arrow (.prod .nat .nat) .nat) := by
  simp [sndNatT]

private lemma unpairLeftT_cl : unpairLeftT.isClosed = true := isClosed_mk (by
  simp [unpairLeftT, isClosedAt_of_isClosed 1 fstNatT_cl, isClosedAt_of_isClosed 1 unpairPairT_cl])
private lemma unpairLeftT_bwt : unpairLeftT.bvarWellTyped = true := by
  simp [unpairLeftT, fstNatT_bwt, unpairPairT_bwt,
    Term.isClosed_imp_bvarHasType fstNatT_cl, Term.isClosed_imp_bvarHasType unpairPairT_cl]
private lemma unpairLeftT_ty : unpairLeftT.typeOf = some (.arrow .nat .nat) := by
  simp [unpairLeftT, fstNatT_ty, unpairPairT_ty]

private lemma unpairRightT_cl : unpairRightT.isClosed = true := isClosed_mk (by
  simp [unpairRightT, isClosedAt_of_isClosed 1 sndNatT_cl,
    isClosedAt_of_isClosed 1 unpairPairT_cl])
private lemma unpairRightT_bwt : unpairRightT.bvarWellTyped = true := by
  simp [unpairRightT, sndNatT_bwt, unpairPairT_bwt,
    Term.isClosed_imp_bvarHasType sndNatT_cl, Term.isClosed_imp_bvarHasType unpairPairT_cl]
private lemma unpairRightT_ty : unpairRightT.typeOf = some (.arrow .nat .nat) := by
  simp [unpairRightT, sndNatT_ty, unpairPairT_ty]

private lemma unpairStepT_conv (k a b : ℕ) :
    ValidBetaIotaConv
      (.app (.app unpairStepT (.numeral k)) (.pair (.numeral a) (.numeral b)))
      (.pair (.numeral (unpairSuccStep (a, b)).1) (.numeral (unpairSuccStep (a, b)).2)) := by
  have hk_cl := Term.isClosed_numeral k
  have ha_cl := Term.isClosed_numeral a
  have hb_cl := Term.isClosed_numeral b
  have ha_nl := Term.isClosed_imp_noLooseBVar ha_cl
  have ha_bv := Term.isClosed_imp_bvarHasType ha_cl 0 .nat
  have hlt_nl := Term.isClosed_imp_noLooseBVar ltBoolT_cl
  have h1 := validConv_lam_app_closed hk_cl (Term.typeOf_numeral k) unpairStepT_bwt unpairStepT_cl
  simp only [Term.openTerm_lam, Term.openTerm_app, Term.openTerm_split,
    Term.openTerm_bvar, Term.openTerm_cases, Term.openTerm_pair, Term.openTerm_succ,
    Term.openTerm_zero,
    Term.openTerm_of_noLooseBVar (Term.noLooseBVar_mono (Nat.zero_le 3) _ hlt_nl), Nat.reduceAdd,
    show (0 : ℕ) = 1 ↔ False by decide, show (0 : ℕ) = 3 ↔ False by decide, ↓reduceIte] at h1
  let stepBody : Term := .lam .nat (.lam .nat
    (.app (.app (.app (.cases (.prod .nat .nat))
        (.app (.app ltBoolT (.bvar 1 .nat)) (.bvar 0 .nat)))
      (.app (.app (.app (.cases (.prod .nat .nat))
          (.app (.app ltBoolT (.app .succ (.bvar 1 .nat))) (.bvar 0 .nat)))
        (.pair (.app .succ (.bvar 1 .nat)) (.bvar 0 .nat)))
        (.pair (.bvar 0 .nat) .zero)))
    (.app (.app (.app (.cases (.prod .nat .nat))
        (.app (.app ltBoolT (.bvar 0 .nat)) (.bvar 1 .nat)))
      (.pair (.bvar 1 .nat) (.app .succ (.bvar 0 .nat))))
      (.pair .zero (.app .succ (.bvar 1 .nat))))))
  have hstepBody_cl : stepBody.isClosed = true :=
    isClosed_mk (by simp [stepBody, isClosedAt_of_isClosed 2 ltBoolT_cl])
  have hstepBody_bwt : stepBody.bvarWellTyped = true := by
    simp [stepBody, ltBoolT_bwt, Term.isClosed_imp_bvarHasType ltBoolT_cl]
  have hstepBody_ty : stepBody.typeOf = some (.arrow .nat (.arrow .nat (.prod .nat .nat))) := by
    simp [stepBody, ltBoolT_ty]
  have h2 := validConv_lam_app_closed (pair_isClosed ha_cl hb_cl) (by simp [Term.typeOf_numeral])
    (τ := .prod .nat .nat)
    (body := .app (.app (.split .nat .nat (.prod .nat .nat)) (.bvar 0 (.prod .nat .nat))) stepBody)
    (by simp [hstepBody_bwt, Term.isClosed_imp_bvarHasType hstepBody_cl])
    (isClosed_mk (by simp [isClosedAt_of_isClosed 1 hstepBody_cl]))
  simp only [Term.openTerm_app, Term.openTerm_split, Term.openTerm_bvar, ↓reduceIte,
    Term.openTerm_of_noLooseBVar (Term.isClosed_imp_noLooseBVar hstepBody_cl)] at h2
  have hsp := validConv_split_pair (Term.typeOf_numeral a) (Term.typeOf_numeral b) hstepBody_ty
  have hfa := validConv_lam_app_closed ha_cl (Term.typeOf_numeral a) hstepBody_bwt hstepBody_cl
  simp only [Term.openTerm_lam, Term.openTerm_app, Term.openTerm_cases,
    Term.openTerm_of_noLooseBVar (Term.noLooseBVar_mono (Nat.zero_le 1) _ hlt_nl),
    Term.openTerm_bvar, Term.openTerm_pair, Term.openTerm_succ, Term.openTerm_zero, Nat.reduceAdd,
    show (0 : ℕ) = 1 ↔ False by decide, ↓reduceIte] at hfa
  have hfb := validConv_lam_app_closed hb_cl (Term.typeOf_numeral b) (τ := .nat)
    (body := .app (.app (.app (.cases (.prod .nat .nat))
        (.app (.app ltBoolT (.numeral a)) (.bvar 0 .nat)))
      (.app (.app (.app (.cases (.prod .nat .nat))
          (.app (.app ltBoolT (.app .succ (.numeral a))) (.bvar 0 .nat)))
        (.pair (.app .succ (.numeral a)) (.bvar 0 .nat)))
        (.pair (.bvar 0 .nat) .zero)))
    (.app (.app (.app (.cases (.prod .nat .nat))
        (.app (.app ltBoolT (.bvar 0 .nat)) (.numeral a)))
      (.pair (.numeral a) (.app .succ (.bvar 0 .nat))))
      (.pair .zero (.app .succ (.numeral a)))))
    (by simp [ltBoolT_bwt, ha_bv, Term.isClosed_imp_bvarHasType ltBoolT_cl])
    (isClosed_mk (by simp [isClosedAt_of_isClosed 1 ltBoolT_cl, isClosedAt_of_isClosed 1 ha_cl]))
  simp only [Term.openTerm_app, Term.openTerm_cases, Term.openTerm_of_noLooseBVar hlt_nl,
    Term.openTerm_of_noLooseBVar ha_nl, Term.openTerm_bvar, ↓reduceIte,
    Term.openTerm_pair, Term.openTerm_succ, Term.openTerm_zero] at hfb
  refine (ValidBetaIotaConv.app_left h1).trans
    (h2.trans (hsp.trans ((ValidBetaIotaConv.app_left hfa).trans (hfb.trans ?_))))
  let tThen := Term.app (.app (.app (.cases (.prod .nat .nat))
      (.app (.app ltBoolT (.app .succ (.numeral a))) (.numeral b)))
    (.pair (.app .succ (.numeral a)) (.numeral b))) (.pair (.numeral b) .zero)
  let tElse := Term.app (.app (.app (.cases (.prod .nat .nat))
      (.app (.app ltBoolT (.numeral b)) (.numeral a)))
    (.pair (.numeral a) (.app .succ (.numeral b)))) (.pair .zero (.app .succ (.numeral a)))
  have htThen_ty : tThen.typeOf = some (.prod .nat .nat) := by
    simp [tThen, ltBoolT_ty, Term.typeOf_numeral]
  have htElse_ty : tElse.typeOf = some (.prod .nat .nat) := by
    simp [tElse, ltBoolT_ty, Term.typeOf_numeral]
  by_cases hlt : a < b
  · have hc' : ValidBetaIotaConv (.app (.app ltBoolT (.numeral a)) (.numeral b)) .tt := by
      simpa [hlt] using ltBoolT_conv a b
    have houter := (ValidBetaIotaConv.app_left
        (ValidBetaIotaConv.app_left (ValidBetaIotaConv.app_right hc'))).trans
      (validConv_cases_true htThen_ty htElse_ty)
    by_cases hlt2 : a + 1 < b
    · have hc2 : ValidBetaIotaConv
          (.app (.app ltBoolT (.app .succ (.numeral a))) (.numeral b)) .tt := by
        simpa [Term.numeral_succ, hlt2] using ltBoolT_conv (a + 1) b
      have hinner := validConv_cases_true (τ := .prod .nat .nat)
        (t := .pair (.app .succ (.numeral a)) (.numeral b)) (s := .pair (.numeral b) .zero)
        (by simp [Term.typeOf_numeral]) (by simp [Term.typeOf_numeral])
      simpa [unpairSuccStep, hlt, hlt2, Term.numeral_succ, tThen] using
        houter.trans ((ValidBetaIotaConv.app_left (ValidBetaIotaConv.app_left
          (ValidBetaIotaConv.app_right hc2))).trans hinner)
    · have hc2 : ValidBetaIotaConv
          (.app (.app ltBoolT (.app .succ (.numeral a))) (.numeral b)) .ff := by
        simpa [Term.numeral_succ, hlt2] using ltBoolT_conv (a + 1) b
      have hinner := validConv_cases_false (τ := .prod .nat .nat)
        (t := .pair (.app .succ (.numeral a)) (.numeral b)) (s := .pair (.numeral b) .zero)
        (by simp [Term.typeOf_numeral]) (by simp [Term.typeOf_numeral])
      simpa [unpairSuccStep, hlt, hlt2, Term.numeral_zero, tThen] using
        houter.trans ((ValidBetaIotaConv.app_left (ValidBetaIotaConv.app_left
          (ValidBetaIotaConv.app_right hc2))).trans hinner)
  · have hc' : ValidBetaIotaConv (.app (.app ltBoolT (.numeral a)) (.numeral b)) .ff := by
      simpa [hlt] using ltBoolT_conv a b
    have houter := (ValidBetaIotaConv.app_left
        (ValidBetaIotaConv.app_left (ValidBetaIotaConv.app_right hc'))).trans
      (validConv_cases_false htThen_ty htElse_ty)
    by_cases hba : b < a
    · have hc2 : ValidBetaIotaConv (.app (.app ltBoolT (.numeral b)) (.numeral a)) .tt := by
        simpa [hba] using ltBoolT_conv b a
      have hinner := validConv_cases_true (τ := .prod .nat .nat)
        (t := .pair (.numeral a) (.app .succ (.numeral b)))
        (s := .pair .zero (.app .succ (.numeral a)))
        (by simp [Term.typeOf_numeral]) (by simp [Term.typeOf_numeral])
      simpa [unpairSuccStep, hlt, hba, Term.numeral_succ, tElse] using
        houter.trans ((ValidBetaIotaConv.app_left (ValidBetaIotaConv.app_left
          (ValidBetaIotaConv.app_right hc2))).trans hinner)
    · have hc2 : ValidBetaIotaConv (.app (.app ltBoolT (.numeral b)) (.numeral a)) .ff := by
        simpa [hba] using ltBoolT_conv b a
      have hinner := validConv_cases_false (τ := .prod .nat .nat)
        (t := .pair (.numeral a) (.app .succ (.numeral b)))
        (s := .pair .zero (.app .succ (.numeral a)))
        (by simp [Term.typeOf_numeral]) (by simp [Term.typeOf_numeral])
      simpa [unpairSuccStep, hlt, hba, Term.numeral_zero, Term.numeral_succ, tElse] using
        houter.trans ((ValidBetaIotaConv.app_left (ValidBetaIotaConv.app_left
          (ValidBetaIotaConv.app_right hc2))).trans hinner)

private lemma unpairPairT_conv (n : ℕ) :
    ValidBetaIotaConv (.app unpairPairT (.numeral n))
      (.pair (.numeral n.unpair.1) (.numeral n.unpair.2)) := by
  rw [← iterate_unpairSuccStep n]
  have hus_nl := Term.isClosed_imp_noLooseBVar unpairStepT_cl
  have h1 := validConv_lam_app_closed (Term.isClosed_numeral n) (Term.typeOf_numeral n)
    unpairPairT_bwt unpairPairT_cl
  simp only [Term.openTerm_app, Term.openTerm_recNat, Term.openTerm_bvar, ↓reduceIte,
    Term.openTerm_pair, Term.openTerm_zero, Term.openTerm_of_noLooseBVar hus_nl] at h1
  refine h1.trans ?_
  clear h1 hus_nl
  induction n with
  | zero =>
    rw [Term.numeral_zero]
    simpa [Term.numeral_zero] using validConv_recNat_zero (τ := .prod .nat .nat)
      (b := .pair .zero .zero) (s := unpairStepT) (by simp) unpairStepT_ty
  | succ k ih =>
    rw [Term.numeral_succ]
    have hstep := validConv_recNat_succ (τ := .prod .nat .nat) (n := .numeral k)
      (b := .pair .zero .zero) (s := unpairStepT) (Term.typeOf_numeral k) (by simp) unpairStepT_ty
    have hrec : ValidBetaIotaConv
        (.app (.app unpairStepT (.numeral k))
          (.app (.app (.app (.recNat (.prod .nat .nat)) (.numeral k)) (.pair .zero .zero))
            unpairStepT))
        (.app (.app unpairStepT (.numeral k))
          (.pair (.numeral (unpairSuccStep^[k] (0, 0)).1)
            (.numeral (unpairSuccStep^[k] (0, 0)).2))) := ValidBetaIotaConv.app_right ih
    have hconv := unpairStepT_conv k (unpairSuccStep^[k] (0, 0)).1
      (unpairSuccStep^[k] (0, 0)).2
    simpa [Function.iterate_succ_apply'] using hstep.trans (hrec.trans hconv)

private lemma fstNatT_conv (a b : ℕ) :
    ValidBetaIotaConv (.app fstNatT (.pair (.numeral a) (.numeral b))) (.numeral a) := by
  have ha_cl := Term.isClosed_numeral a
  have hb_cl := Term.isClosed_numeral b
  have ha_nl := Term.isClosed_imp_noLooseBVar ha_cl
  have h1 := validConv_lam_app_closed (pair_isClosed ha_cl hb_cl)
    (by simp [Term.typeOf_numeral]) fstNatT_bwt fstNatT_cl
  simp only [Term.openTerm_app, Term.openTerm_split, Term.openTerm_bvar, ↓reduceIte,
    Term.openTerm_lam, Nat.reduceAdd, show (1 : ℕ) = 2 ↔ False by decide] at h1
  have hsp := validConv_split_pair (Term.typeOf_numeral a) (Term.typeOf_numeral b)
    (τ := .nat) (f := .lam .nat (.lam .nat (.bvar 1 .nat))) (by simp)
  have hfa := validConv_lam_app_closed ha_cl (Term.typeOf_numeral a)
    (τ := .nat) (body := .lam .nat (.bvar 1 .nat)) (by simp) (isClosed_mk (by simp))
  simp only [Term.openTerm_lam, Term.openTerm_bvar, ↓reduceIte] at hfa
  have hfb := validConv_lam_app_closed hb_cl (Term.typeOf_numeral b)
    (τ := .nat) (body := .numeral a)
    (by simp [Term.isClosed_imp_bvarHasType ha_cl])
    (isClosed_mk (by simp [isClosedAt_of_isClosed 1 ha_cl]))
  rw [Term.openTerm_of_noLooseBVar ha_nl] at hfb
  exact h1.trans (hsp.trans ((ValidBetaIotaConv.app_left hfa).trans hfb))

private lemma sndNatT_conv (a b : ℕ) :
    ValidBetaIotaConv (.app sndNatT (.pair (.numeral a) (.numeral b))) (.numeral b) := by
  have ha_cl := Term.isClosed_numeral a
  have hb_cl := Term.isClosed_numeral b
  have h1 := validConv_lam_app_closed (pair_isClosed ha_cl hb_cl)
    (by simp [Term.typeOf_numeral]) sndNatT_bwt sndNatT_cl
  simp only [Term.openTerm_app, Term.openTerm_split, Term.openTerm_bvar, ↓reduceIte,
    Term.openTerm_lam, Nat.reduceAdd, show (0 : ℕ) = 2 ↔ False by decide] at h1
  have hsp := validConv_split_pair (Term.typeOf_numeral a) (Term.typeOf_numeral b)
    (τ := .nat) (f := .lam .nat (.lam .nat (.bvar 0 .nat))) (by simp)
  have hfa := validConv_lam_app_closed ha_cl (Term.typeOf_numeral a)
    (τ := .nat) (body := .lam .nat (.bvar 0 .nat)) (by simp) (isClosed_mk (by simp))
  simp only [Term.openTerm_lam, Term.openTerm_bvar, Nat.reduceAdd,
    show (0 : ℕ) = 1 ↔ False by decide, ↓reduceIte] at hfa
  have hfb := validConv_lam_app_closed hb_cl (Term.typeOf_numeral b)
    (τ := .nat) (body := .bvar 0 .nat) (by simp) (isClosed_mk (by simp))
  simp only [Term.openTerm_bvar, ↓reduceIte] at hfb
  exact h1.trans (hsp.trans ((ValidBetaIotaConv.app_left hfa).trans hfb))

private lemma unpairLeftT_conv (n : ℕ) :
    ValidBetaIotaConv (.app unpairLeftT (.numeral n)) (.numeral n.unpair.1) := by
  have hf_nl := Term.isClosed_imp_noLooseBVar fstNatT_cl
  have hu_nl := Term.isClosed_imp_noLooseBVar unpairPairT_cl
  have h1 := validConv_lam_app_closed (Term.isClosed_numeral n) (Term.typeOf_numeral n)
    unpairLeftT_bwt unpairLeftT_cl
  simp only [Term.openTerm_app, Term.openTerm_of_noLooseBVar hf_nl,
    Term.openTerm_of_noLooseBVar hu_nl, Term.openTerm_bvar, ↓reduceIte] at h1
  exact h1.trans ((ValidBetaIotaConv.app_right (unpairPairT_conv n)).trans (fstNatT_conv _ _))

private lemma unpairRightT_conv (n : ℕ) :
    ValidBetaIotaConv (.app unpairRightT (.numeral n)) (.numeral n.unpair.2) := by
  have hs_nl := Term.isClosed_imp_noLooseBVar sndNatT_cl
  have hu_nl := Term.isClosed_imp_noLooseBVar unpairPairT_cl
  have h1 := validConv_lam_app_closed (Term.isClosed_numeral n) (Term.typeOf_numeral n)
    unpairRightT_bwt unpairRightT_cl
  simp only [Term.openTerm_app, Term.openTerm_of_noLooseBVar hs_nl,
    Term.openTerm_of_noLooseBVar hu_nl, Term.openTerm_bvar, ↓reduceIte] at h1
  exact h1.trans ((ValidBetaIotaConv.app_right (unpairPairT_conv n)).trans (sndNatT_conv _ _))

/-! ### System T Compiler for `Nat.Primrec` -/

private def PrimrecRep (f : ℕ → ℕ) : Prop :=
  ∃ t : Term, t.isClosed = true ∧ t.bvarWellTyped = true ∧ t.typeOf = some (.arrow .nat .nat) ∧
    ∀ n : ℕ, ValidBetaIotaConv (.app t (.numeral n)) (.numeral (f n))

private lemma primrecRep_comp {f g : ℕ → ℕ} (hf : PrimrecRep f) (hg : PrimrecRep g) :
    PrimrecRep (fun n ↦ f (g n)) := by
  obtain ⟨tf, hfc, hfb, hft, hfconv⟩ := hf
  obtain ⟨tg, hgc, hgb, hgt, hgconv⟩ := hg
  let t : Term := .lam .nat (.app tf (.app tg (.bvar 0 .nat)))
  have hcl : t.isClosed = true :=
    isClosed_mk (by simp [t, isClosedAt_of_isClosed 1 hfc, isClosedAt_of_isClosed 1 hgc])
  have hbwt : t.bvarWellTyped = true := by
    simp [t, hfb, hgb, Term.isClosed_imp_bvarHasType hfc, Term.isClosed_imp_bvarHasType hgc]
  refine ⟨t, hcl, hbwt, by simp [t, hft, hgt], fun n ↦ ?_⟩
  have hf_nl := Term.isClosed_imp_noLooseBVar hfc
  have hg_nl := Term.isClosed_imp_noLooseBVar hgc
  have h1 := validConv_lam_app_closed (Term.isClosed_numeral n) (Term.typeOf_numeral n) hbwt hcl
  simp only [Term.openTerm_app, Term.openTerm_of_noLooseBVar hf_nl,
    Term.openTerm_of_noLooseBVar hg_nl, Term.openTerm_bvar, ↓reduceIte] at h1
  exact h1.trans ((ValidBetaIotaConv.app_right (hgconv n)).trans (hfconv (g n)))

private lemma primrecRep_pair {f g : ℕ → ℕ} (hf : PrimrecRep f) (hg : PrimrecRep g) :
    PrimrecRep (fun n ↦ Nat.pair (f n) (g n)) := by
  obtain ⟨tf, hfc, hfb, hft, hfconv⟩ := hf
  obtain ⟨tg, hgc, hgb, hgt, hgconv⟩ := hg
  let t : Term := .lam .nat (.app (.app pairT (.app tf (.bvar 0 .nat))) (.app tg (.bvar 0 .nat)))
  have hcl : t.isClosed = true := isClosed_mk (by
    simp [t, isClosedAt_of_isClosed 1 pairT_cl, isClosedAt_of_isClosed 1 hfc,
      isClosedAt_of_isClosed 1 hgc])
  have hbwt : t.bvarWellTyped = true := by
    simp [t, pairT_bwt, hfb, hgb, Term.isClosed_imp_bvarHasType pairT_cl,
      Term.isClosed_imp_bvarHasType hfc, Term.isClosed_imp_bvarHasType hgc]
  refine ⟨t, hcl, hbwt, by simp [t, pairT_ty, hft, hgt], fun n ↦ ?_⟩
  have hp_nl := Term.isClosed_imp_noLooseBVar pairT_cl
  have hf_nl := Term.isClosed_imp_noLooseBVar hfc
  have hg_nl := Term.isClosed_imp_noLooseBVar hgc
  have h1 := validConv_lam_app_closed (Term.isClosed_numeral n) (Term.typeOf_numeral n) hbwt hcl
  simp only [Term.openTerm_app, Term.openTerm_of_noLooseBVar hp_nl,
    Term.openTerm_of_noLooseBVar hf_nl, Term.openTerm_of_noLooseBVar hg_nl,
    Term.openTerm_bvar, ↓reduceIte] at h1
  exact h1.trans ((ValidBetaIotaConv.app (ValidBetaIotaConv.app_right (hfconv n))
    (hgconv n)).trans (pairT_conv (f n) (g n)))

private lemma primrecRep_prec {f g : ℕ → ℕ} (hf : PrimrecRep f) (hg : PrimrecRep g) :
    PrimrecRep (Nat.unpaired fun z n ↦ n.rec (f z) fun y IH ↦ g (Nat.pair z (Nat.pair y IH))) := by
  obtain ⟨tf, hfc, hfb, hft, hfconv⟩ := hf
  obtain ⟨tg, hgc, hgb, hgt, hgconv⟩ := hg
  let t : Term :=
    .lam .nat (.app (.app (.app (.recNat .nat) (.app unpairRightT (.bvar 0 .nat)))
        (.app tf (.app unpairLeftT (.bvar 0 .nat))))
      (.lam .nat (.lam .nat (.app tg (.app (.app pairT (.app unpairLeftT (.bvar 2 .nat)))
        (.app (.app pairT (.bvar 1 .nat)) (.bvar 0 .nat)))))))
  have hcl : t.isClosed = true := isClosed_mk (by
    simp [t, isClosedAt_of_isClosed 1 unpairRightT_cl, isClosedAt_of_isClosed 1 hfc,
      isClosedAt_of_isClosed 1 unpairLeftT_cl, isClosedAt_of_isClosed 3 hgc,
      isClosedAt_of_isClosed 3 pairT_cl, isClosedAt_of_isClosed 3 unpairLeftT_cl])
  have hbwt : t.bvarWellTyped = true := by
    simp [t, unpairRightT_bwt, unpairLeftT_bwt, hfb, hgb, pairT_bwt,
      Term.isClosed_imp_bvarHasType unpairRightT_cl,
      Term.isClosed_imp_bvarHasType unpairLeftT_cl,
      Term.isClosed_imp_bvarHasType hfc,
      Term.isClosed_imp_bvarHasType hgc,
      Term.isClosed_imp_bvarHasType pairT_cl]
  refine ⟨t, hcl, hbwt, by simp [t, unpairRightT_ty, unpairLeftT_ty, hft, hgt, pairT_ty],
    fun n ↦ ?_⟩
  have hur_nl := Term.isClosed_imp_noLooseBVar unpairRightT_cl
  have hul_nl := Term.isClosed_imp_noLooseBVar unpairLeftT_cl
  have hf_nl := Term.isClosed_imp_noLooseBVar hfc
  have hg_nl := Term.isClosed_imp_noLooseBVar hgc
  have hp_nl := Term.isClosed_imp_noLooseBVar pairT_cl
  let z := n.unpair.1
  let stepFn : Term := .lam .nat (.lam .nat (.app tg
    (.app (.app pairT (.app unpairLeftT (.numeral n)))
      (.app (.app pairT (.bvar 1 .nat)) (.bvar 0 .nat)))))
  have h1 := validConv_lam_app_closed (Term.isClosed_numeral n) (Term.typeOf_numeral n) hbwt hcl
  simp only [Term.openTerm_app, Term.openTerm_recNat,
    Term.openTerm_of_noLooseBVar hur_nl, Term.openTerm_of_noLooseBVar hul_nl,
    Term.openTerm_of_noLooseBVar hf_nl, Term.openTerm_bvar, ↓reduceIte,
    Term.openTerm_lam,
    Term.openTerm_of_noLooseBVar (Term.noLooseBVar_mono (Nat.zero_le 2) _ hg_nl),
    Term.openTerm_of_noLooseBVar (Term.noLooseBVar_mono (Nat.zero_le 2) _ hp_nl),
    Term.openTerm_of_noLooseBVar (Term.noLooseBVar_mono (Nat.zero_le 2) _ hul_nl),
    Nat.reduceAdd, show (1 : ℕ) = 2 ↔ False by decide, show (0 : ℕ) = 2 ↔ False by decide] at h1
  have hbase : ValidBetaIotaConv (.app tf (.app unpairLeftT (.numeral n))) (.numeral (f z)) :=
    (ValidBetaIotaConv.app_right (unpairLeftT_conv n)).trans (hfconv z)
  have hpre : ValidBetaIotaConv
      (.app (.app (.app (.recNat .nat) (.app unpairRightT (.numeral n)))
          (.app tf (.app unpairLeftT (.numeral n)))) stepFn)
      (.app (.app (.app (.recNat .nat) (.numeral n.unpair.2)) (.numeral (f z))) stepFn) :=
    ValidBetaIotaConv.app_left (ValidBetaIotaConv.app
      (ValidBetaIotaConv.app_right (unpairRightT_conv n)) hbase)
  refine h1.trans (hpre.trans ?_)
  clear h1 hbase hpre
  have hn_nl := Term.isClosed_imp_noLooseBVar (Term.isClosed_numeral n)
  have hn_bv : ∀ k : ℕ, (Term.numeral n).bvarHasType k .nat = true :=
    fun k ↦ Term.isClosed_imp_bvarHasType (Term.isClosed_numeral n) k .nat
  have hstep_ty : stepFn.typeOf = some (.arrow .nat (.arrow .nat .nat)) := by
    simp [stepFn, hgt, pairT_ty, unpairLeftT_ty, Term.typeOf_numeral]
  have hstep_cl : stepFn.isClosed = true := isClosed_mk (by
    simp [stepFn, isClosedAt_of_isClosed 2 (Term.isClosed_numeral n),
      isClosedAt_of_isClosed 2 hgc, isClosedAt_of_isClosed 2 pairT_cl,
      isClosedAt_of_isClosed 2 unpairLeftT_cl])
  have hstep_bwt : stepFn.bvarWellTyped = true := by
    simp [stepFn, hgb, pairT_bwt, unpairLeftT_bwt, hn_bv 0, hn_bv 1,
      Term.isClosed_imp_bvarHasType hgc, Term.isClosed_imp_bvarHasType pairT_cl,
      Term.isClosed_imp_bvarHasType unpairLeftT_cl]
  dsimp only [Nat.unpaired]
  generalize n.unpair.2 = m
  induction m with
  | zero =>
    rw [Term.numeral_zero]
    exact validConv_recNat_zero (τ := .nat) (b := .numeral (f z)) (s := stepFn)
      (Term.typeOf_numeral _) hstep_ty
  | succ k ih =>
    rw [Term.numeral_succ]
    have hst := validConv_recNat_succ (τ := .nat) (n := .numeral k) (b := .numeral (f z))
      (s := stepFn) (Term.typeOf_numeral k) (Term.typeOf_numeral _) hstep_ty
    have h3a := validConv_lam_app_closed (Term.isClosed_numeral k) (Term.typeOf_numeral k)
      hstep_bwt hstep_cl
    simp only [Term.openTerm_lam, Term.openTerm_app,
      Term.openTerm_of_noLooseBVar (Term.noLooseBVar_mono (Nat.zero_le 1) _ hg_nl),
      Term.openTerm_of_noLooseBVar (Term.noLooseBVar_mono (Nat.zero_le 1) _ hp_nl),
      Term.openTerm_of_noLooseBVar (Term.noLooseBVar_mono (Nat.zero_le 1) _ hul_nl),
      Term.openTerm_of_noLooseBVar (Term.noLooseBVar_mono (Nat.zero_le 1) _ hn_nl),
      Term.openTerm_bvar, ↓reduceIte, Nat.reduceAdd, show (0 : ℕ) = 1 ↔ False by decide] at h3a
    have h3b := validConv_lam_app_closed (τ := .nat) (body := .app tg
        (.app (.app pairT (.app unpairLeftT (.numeral n)))
          (.app (.app pairT (.numeral k)) (.bvar 0 .nat))))
      (s := .app (.app (.app (.recNat .nat) (.numeral k)) (.numeral (f z))) stepFn)
      (isClosed_mk (by
        simp [Term.isClosedAt_numeral, isClosedAt_of_isClosed 2 (Term.isClosed_numeral n),
          isClosedAt_of_isClosed 2 hgc, isClosedAt_of_isClosed 2 pairT_cl,
          isClosedAt_of_isClosed 2 unpairLeftT_cl, stepFn]))
      (by simp [stepFn, Term.typeOf_numeral, hgt, pairT_ty, unpairLeftT_ty])
      (by simp [hgb, pairT_bwt, unpairLeftT_bwt, hn_bv 0,
        Term.isClosed_imp_bvarHasType (Term.isClosed_numeral k),
        Term.isClosed_imp_bvarHasType hgc, Term.isClosed_imp_bvarHasType pairT_cl,
        Term.isClosed_imp_bvarHasType unpairLeftT_cl])
      (isClosed_mk (by
        simp [isClosedAt_of_isClosed 1 (Term.isClosed_numeral n),
          isClosedAt_of_isClosed 1 (Term.isClosed_numeral k),
          isClosedAt_of_isClosed 1 hgc, isClosedAt_of_isClosed 1 pairT_cl,
          isClosedAt_of_isClosed 1 unpairLeftT_cl]))
    simp only [Term.openTerm_app, Term.openTerm_of_noLooseBVar hg_nl,
      Term.openTerm_of_noLooseBVar hp_nl, Term.openTerm_of_noLooseBVar hul_nl,
      Term.openTerm_of_noLooseBVar hn_nl,
      Term.openTerm_of_noLooseBVar (Term.isClosed_imp_noLooseBVar (Term.isClosed_numeral k)),
      Term.openTerm_bvar, ↓reduceIte] at h3b
    let ihVal : ℕ :=
      Nat.rec (motive := fun _ ↦ ℕ) (f z) (fun y IH ↦ g (Nat.pair z (Nat.pair y IH))) k
    have hpair_rhs : ValidBetaIotaConv
        (.app (.app pairT (.numeral k))
          (.app (.app (.app (.recNat .nat) (.numeral k)) (.numeral (f z))) stepFn))
        (.numeral (Nat.pair k ihVal)) :=
      (ValidBetaIotaConv.app_right ih).trans (pairT_conv k ihVal)
    have hpair_full : ValidBetaIotaConv
        (.app (.app pairT (.app unpairLeftT (.numeral n)))
          (.app (.app pairT (.numeral k))
            (.app (.app (.app (.recNat .nat) (.numeral k)) (.numeral (f z))) stepFn)))
        (.numeral (Nat.pair z (Nat.pair k ihVal))) :=
      (ValidBetaIotaConv.app (ValidBetaIotaConv.app_right (unpairLeftT_conv n)) hpair_rhs).trans
        (pairT_conv z (Nat.pair k ihVal))
    exact hst.trans ((ValidBetaIotaConv.app_left h3a).trans
      (h3b.trans ((ValidBetaIotaConv.app_right hpair_full).trans (hgconv _))))

/-- Every unary primitive recursive function $f : \mathbb{N} \to \mathbb{N}$ is represented by a
closed, $\lambda$-well-typed System T term $t : \mathbb{N} \to \mathbb{N}$ satisfying
$t\,\overline{n} =_{\beta\iota} \overline{f(n)}$ for all $n \in \mathbb{N}$. -/
theorem primrec_representable {f : ℕ → ℕ} (hf : Nat.Primrec f) :
    ∃ t : Term, t.isClosed = true ∧ t.bvarWellTyped = true ∧ t.typeOf = some (.arrow .nat .nat) ∧
      ∀ n : ℕ, ValidBetaIotaConv (.app t (.numeral n)) (.numeral (f n)) := by
  change PrimrecRep f
  induction hf with
  | zero =>
    refine ⟨.lam .nat .zero, isClosed_mk (by simp), by simp, by simp, fun n ↦ ?_⟩
    rw [Term.numeral_zero]
    have h1 := validConv_lam_app_closed (Term.isClosed_numeral n) (Term.typeOf_numeral n)
      (τ := .nat) (body := .zero) (by simp) (isClosed_mk (by simp))
    simpa [Term.openTerm_zero] using h1
  | succ =>
    exact ⟨.succ, isClosed_mk (by simp), by simp, by simp,
      fun n ↦ by rw [Term.numeral_succ]; exact .refl _⟩
  | left => exact ⟨unpairLeftT, unpairLeftT_cl, unpairLeftT_bwt, unpairLeftT_ty, unpairLeftT_conv⟩
  | right =>
    exact ⟨unpairRightT, unpairRightT_cl, unpairRightT_bwt, unpairRightT_ty, unpairRightT_conv⟩
  | pair _ _ ihf ihg => exact primrecRep_pair ihf ihg
  | comp _ _ ihf ihg => exact primrecRep_comp ihf ihg
  | prec _ _ ihf ihg => exact primrecRep_prec ihf ihg

end Papers.arxiv_2605_20452
