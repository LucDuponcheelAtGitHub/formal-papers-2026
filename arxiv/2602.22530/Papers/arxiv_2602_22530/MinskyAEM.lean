module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Stephen Fiske, "Dynamic Level
   Sets", arXiv:2602.22530 (v2), https://arxiv.org/abs/2602.22530. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2602_22530.Defs

/-!
# Active Element Machine Boolean Level Sets and Minsky UTM $\eta_3$ (Section 3)

This module formalizes the Active Element Machine instantiation of Minsky's Universal Turing
Machine instruction function $\eta_3 : \{0, 1\}^3 \times \{0, 1\}^2 \to \{0, 1\}$ from Section 3
of Michael Stephen Fiske, *Dynamic Level Sets* (`arXiv:2602.22530v2`):

- **Instruction domain and logical level set $\eta_3^{-1}\{1\}$**: `UTMInstructionDomain`,
  `minskyEta3Support`, `minskyEta3`, `minskyEta3SupportVec`, exact cardinalities
  `card_utmInstructionDomain` (`32`), `ncard_boolLevelSet_minskyEta3_true` (`14`), and
  `ncard_boolLevelSet_minskyEta3_false` (`18`).
- **Invertible 15-bit physical encodings**: `minskyAEMBooleanEquiv`,
  `minskyAEMBooleanEquiv_injective`, and `minskyAEMMaskedEncrypt` /
  `minskyAEMMaskedEncrypt_bijective`.
- **Cyclic UTM instruction trace**: `minskyInstructionTrace`, `utmInstructionIndex`,
  `nextUTMInstruction`, `utmStepTrace`, computability (`computable_minskyInstructionTrace`,
  `computable_utmStepTrace`), surjectivity (`surjective_minskyInstructionTrace`), and step
  distinctness (`minskyInstructionTrace_ne_succ`, `utmStepTrace_ne_succ`).

## Source correspondence

- `ms.tex`:
  Section 3 (lines 272–314, $\eta_3^{-1}\{1\}$ displayed in lines 282–289, invertible
  $B_{(q,\alpha)} : \{0, 1\}^{15} \to \{0, 1\}^{15}$ in lines 304–313).
-/

public section

namespace Papers.arxiv_2602_22530

open Set

section MinskyUTMDefs

/-- Domain $Q \times A = \{0, 1\}^3 \times \{0, 1\}^2$ of the Minsky UTM instruction
functions $\eta_k : \{0, 1\}^3 \times \{0, 1\}^2 \to \{0, 1\}$ ($0 \le k \le 5$). -/
abbrev UTMInstructionDomain : Type :=
  (Fin 3 → Bool) × (Fin 2 → Bool)

/-- Helper constructor for a 3-bit tuple `(b₀, b₁, b₂) ∈ {0, 1}³`. -/
def mkBits3 (b₀ b₁ b₂ : Bool) : Fin 3 → Bool
  | ⟨0, _⟩ => b₀
  | ⟨1, _⟩ => b₁
  | ⟨2, _⟩ => b₂

/-- Helper constructor for a 2-bit tuple `(a₀, a₁) ∈ {0, 1}²`. -/
def mkBits2 (a₀ a₁ : Bool) : Fin 2 → Bool
  | ⟨0, _⟩ => a₀
  | ⟨1, _⟩ => a₁

/-- Helper constructor for an element of `UTMInstructionDomain`. -/
def mkUTMInput (b₀ b₁ b₂ a₀ a₁ : Bool) : UTMInstructionDomain :=
  (mkBits3 b₀ b₁ b₂, mkBits2 a₀ a₁)

@[simp]
lemma mkBits3_zero (b₀ b₁ b₂ : Bool) : mkBits3 b₀ b₁ b₂ 0 = b₀ := by rfl

@[simp]
lemma mkBits3_one (b₀ b₁ b₂ : Bool) : mkBits3 b₀ b₁ b₂ 1 = b₁ := by rfl

@[simp]
lemma mkBits3_two (b₀ b₁ b₂ : Bool) : mkBits3 b₀ b₁ b₂ 2 = b₂ := by rfl

@[simp]
lemma mkBits2_zero (a₀ a₁ : Bool) : mkBits2 a₀ a₁ 0 = a₀ := by rfl

@[simp]
lemma mkBits2_one (a₀ a₁ : Bool) : mkBits2 a₀ a₁ 1 = a₁ := by rfl

@[simp]
lemma mkUTMInput_fst (b₀ b₁ b₂ a₀ a₁ : Bool) :
    (mkUTMInput b₀ b₁ b₂ a₀ a₁).1 = mkBits3 b₀ b₁ b₂ := by
  rfl

@[simp]
lemma mkUTMInput_snd (b₀ b₁ b₂ a₀ a₁ : Bool) :
    (mkUTMInput b₀ b₁ b₂ a₀ a₁).2 = mkBits2 a₀ a₁ := by
  rfl

/-- The explicit 14-element finite support
$\eta_3^{-1}\{1\} \subseteq \{0, 1\}^3 \times \{0, 1\}^2$
of the Minsky UTM instruction function $\eta_3$ displayed in Section 3 (`ms.tex`,
lines 282–289). -/
def minskyEta3Support : Finset UTMInstructionDomain :=
  { mkUTMInput true  true  true  false false,
    mkUTMInput true  true  false false false,
    mkUTMInput true  true  false false true,
    mkUTMInput true  true  false true  false,
    mkUTMInput true  false true  false false,
    mkUTMInput true  false true  false true,
    mkUTMInput true  false true  true  false,
    mkUTMInput true  false false false false,
    mkUTMInput true  false false true  false,
    mkUTMInput false true  true  false true,
    mkUTMInput false true  true  true  false,
    mkUTMInput false true  false true  true,
    mkUTMInput false true  false false true,
    mkUTMInput false true  false false false }

/-- The Minsky UTM boolean instruction function
$\eta_3 : \{0, 1\}^3 \times \{0, 1\}^2 \to \{0, 1\}$. -/
def minskyEta3 (x : UTMInstructionDomain) : Bool :=
  decide (x ∈ minskyEta3Support)

lemma minskyEta3_def (x : UTMInstructionDomain) :
    minskyEta3 x = decide (x ∈ minskyEta3Support) := by
  rfl

@[simp]
lemma minskyEta3_eq_true_iff (x : UTMInstructionDomain) :
    minskyEta3 x = true ↔ x ∈ minskyEta3Support := by
  exact decide_eq_true_iff

@[simp]
lemma minskyEta3_eq_false_iff (x : UTMInstructionDomain) :
    minskyEta3 x = false ↔ x ∉ minskyEta3Support := by
  exact decide_eq_false_iff_not

/-- The support of the Minsky UTM instruction function `η₃` has cardinality `14` (`ms.tex`,
lines 286–289). -/
theorem card_minskyEta3Support : minskyEta3Support.card = 14 := by
  decide

/-- Explicit 14-element enumeration of $\eta_3^{-1}\{1\} \subseteq Q \times A$ (`ms.tex`,
lines 282–289). -/
def minskyEta3SupportVec : Fin 14 → UTMInstructionDomain
  | ⟨0, _⟩  => mkUTMInput true  true  true  false false
  | ⟨1, _⟩  => mkUTMInput true  true  false false false
  | ⟨2, _⟩  => mkUTMInput true  true  false false true
  | ⟨3, _⟩  => mkUTMInput true  true  false true  false
  | ⟨4, _⟩  => mkUTMInput true  false true  false false
  | ⟨5, _⟩  => mkUTMInput true  false true  false true
  | ⟨6, _⟩  => mkUTMInput true  false true  true  false
  | ⟨7, _⟩  => mkUTMInput true  false false false false
  | ⟨8, _⟩  => mkUTMInput true  false false true  false
  | ⟨9, _⟩  => mkUTMInput false true  true  false true
  | ⟨10, _⟩ => mkUTMInput false true  true  true  false
  | ⟨11, _⟩ => mkUTMInput false true  false true  true
  | ⟨12, _⟩ => mkUTMInput false true  false false true
  | ⟨13, _⟩ => mkUTMInput false true  false false false

/-- Membership characterization of `minskyEta3Support` via `minskyEta3SupportVec`. -/
lemma mem_minskyEta3Support_iff_exists_vec (x : UTMInstructionDomain) :
    x ∈ minskyEta3Support ↔ ∃ k : Fin 14, minskyEta3SupportVec k = x := by
  revert x
  decide

/-- The explicit 14-element enumeration `minskyEta3SupportVec` is injective. -/
lemma minskyEta3SupportVec_injective : Function.Injective minskyEta3SupportVec := by
  intro i j hij
  revert i j hij
  decide

/-- Reference evaluation `minskyEta3 (000, 00) = false`. -/
lemma minskyEta3_mkUTMInput_00000 :
    minskyEta3 (mkUTMInput false false false false false) = false := by
  decide

/-- Reference evaluation `minskyEta3 (001, 00) = false`. -/
lemma minskyEta3_mkUTMInput_00100 :
    minskyEta3 (mkUTMInput false false true false false) = false := by
  decide

/-- Concrete 14-bit instruction mask encoding `(q, α) ∈ UTMInstructionDomain` into the first
14 active-element coordinates `D₀, ..., D₁₃` (distinct for distinct `(q, α)`). -/
def minskyInstrMask (u : UTMInstructionDomain) (i : Fin 14) : Bool :=
  match i with
  | ⟨0, _⟩ => u.1 0
  | ⟨1, _⟩ => u.1 1
  | ⟨2, _⟩ => u.1 2
  | ⟨3, _⟩ => u.2 0
  | ⟨4, _⟩ => u.2 1
  | ⟨k, _⟩ => xor (minskyEta3 u) (decide (k % 2 = 0))

@[simp] lemma minskyInstrMask_zero (u : UTMInstructionDomain) :
    minskyInstrMask u 0 = u.1 0 := by rfl
@[simp] lemma minskyInstrMask_one (u : UTMInstructionDomain) :
    minskyInstrMask u 1 = u.1 1 := by rfl
@[simp] lemma minskyInstrMask_two (u : UTMInstructionDomain) :
    minskyInstrMask u 2 = u.1 2 := by rfl
@[simp] lemma minskyInstrMask_three (u : UTMInstructionDomain) :
    minskyInstrMask u 3 = u.2 0 := by rfl
@[simp] lemma minskyInstrMask_four (u : UTMInstructionDomain) :
    minskyInstrMask u 4 = u.2 1 := by rfl

@[simp] lemma minskyInstrMask_of_five_le (u : UTMInstructionDomain) {i : Fin 14} (hi : 5 ≤ i.1) :
    minskyInstrMask u i = xor (minskyEta3 u) (decide (i.1 % 2 = 0)) := by
  rcases i with ⟨k, hk⟩
  match k with
  | 0 | 1 | 2 | 3 | 4 => simp at hi
  | _ + 5 => rfl

/-- XOR parity of 14 boolean firing values `x₀, ..., x₁₃`. -/
def boolVecParity14 (x : Fin 14 → Bool) : Bool :=
  (List.finRange 14).foldl (fun acc i ↦ xor acc (x i)) false

lemma boolVecParity14_def (x : Fin 14 → Bool) :
    boolVecParity14 x = (List.finRange 14).foldl (fun acc i ↦ xor acc (x i)) false := by
  rfl

/-- Splits a 15-bit firing vector `(x₀, ..., x₁₃, b₃)` into the 14 random bits `x₀, ..., x₁₃`
and output bit `b₃`. -/
def fin15Split (v : Fin 15 → Bool) : (Fin 14 → Bool) × Bool :=
  (fun i ↦ v i.castSucc, v 14)

/-- Joins 14 active-element bits `x : Fin 14 → Bool` and output bit `b : Bool` into a
15-bit firing vector. -/
def fin15Join (xb : (Fin 14 → Bool) × Bool) (i : Fin 15) : Bool :=
  if h : i.1 < 14 then xb.1 ⟨i.1, h⟩ else xb.2

@[simp]
lemma fin15Join_castSucc (xb : (Fin 14 → Bool) × Bool) (i : Fin 14) :
    fin15Join xb i.castSucc = xb.1 i := by
  simp [fin15Join, i.isLt]

@[simp]
lemma fin15Join_last (xb : (Fin 14 → Bool) × Bool) :
    fin15Join xb 14 = xb.2 := by
  rfl

/-- Canonical equivalence `(Fin 15 → Bool) ≃ (Fin 14 → Bool) × Bool` separating the 14 random
active-element coordinates `(x₀, ..., x₁₃)` from the 15th output bit `b₃`. -/
def fin15SplitEquiv : (Fin 15 → Bool) ≃ (Fin 14 → Bool) × Bool where
  toFun := fin15Split
  invFun := fin15Join
  left_inv v := by
    ext i
    by_cases hi : i.1 < 14
    · simp [fin15Join, fin15Split, hi]
    · have hi14 : i = 14 := Fin.ext (by omega)
      subst hi14
      rfl
  right_inv xb := by
    ext i
    · simp [fin15Split]
    · simp [fin15Split]

@[simp]
lemma fin15SplitEquiv_apply (v : Fin 15 → Bool) :
    fin15SplitEquiv v = (fun i ↦ v i.castSucc, v 14) := by
  rfl

@[simp]
lemma fin15SplitEquiv_symm_apply (xb : (Fin 14 → Bool) × Bool) :
    fin15SplitEquiv.symm xb = fin15Join xb := by
  rfl

private lemma bool_xor_cancel_right (a b : Bool) : xor (xor a b) b = a := by
  cases a <;> cases b <;> rfl

private def minskyAEMForwardVec (u : UTMInstructionDomain) (v : Fin 15 → Bool) :
    Fin 15 → Bool :=
  let xb := fin15Split v
  let y : Fin 14 → Bool := fun i ↦ xor (xb.1 i) (minskyInstrMask u i)
  let p₃ : Bool := xor xb.2 (xor (boolVecParity14 xb.1) (minskyEta3 u))
  fin15Join (y, p₃)

private def minskyAEMInverseVec (u : UTMInstructionDomain) (w : Fin 15 → Bool) :
    Fin 15 → Bool :=
  let yp := fin15Split w
  let x : Fin 14 → Bool := fun i ↦ xor (yp.1 i) (minskyInstrMask u i)
  let b₃ : Bool := xor yp.2 (xor (boolVecParity14 x) (minskyEta3 u))
  fin15Join (x, b₃)

/-- Concrete invertible boolean family $B_{(q, \alpha)} : \{0, 1\}^{15} \to \{0, 1\}^{15}$
indexed by UTM instruction `(q, α) ∈ UTMInstructionDomain` (`ms.tex`, lines 304–311), mapping
`(x₀, ..., x₁₃, b₃)` bijectively to `(y₀, ..., y₁₃, p₃)`. -/
def minskyAEMBooleanEquiv (u : UTMInstructionDomain) :
    (Fin 15 → Bool) ≃ (Fin 15 → Bool) where
  toFun := minskyAEMForwardVec u
  invFun := minskyAEMInverseVec u
  left_inv v := by
    have hx : (fun i : Fin 14 ↦
        xor (xor (v i.castSucc) (minskyInstrMask u i)) (minskyInstrMask u i)) =
        fun i : Fin 14 ↦ v i.castSucc := by
      funext i
      exact bool_xor_cancel_right _ _
    ext i
    by_cases hi : i.1 < 14
    · have hi' : (⟨i.1, hi⟩ : Fin 14).castSucc = i := Fin.ext rfl
      simp only [minskyAEMInverseVec, minskyAEMForwardVec, fin15Split, fin15Join, hi,
        ↓reduceDIte, Fin.val_castSucc, hi']
      exact bool_xor_cancel_right _ _
    · have hi14 : i = 14 := Fin.ext (by omega)
      subst hi14
      simp only [minskyAEMInverseVec, minskyAEMForwardVec, fin15Split, fin15Join_castSucc,
        fin15Join_last, hx]
      exact bool_xor_cancel_right _ _
  right_inv w := by
    ext i
    by_cases hi : i.1 < 14
    · have hi' : (⟨i.1, hi⟩ : Fin 14).castSucc = i := Fin.ext rfl
      simp only [minskyAEMForwardVec, minskyAEMInverseVec, fin15Split, fin15Join, hi,
        ↓reduceDIte, Fin.val_castSucc, hi']
      exact bool_xor_cancel_right _ _
    · have hi14 : i = 14 := Fin.ext (by omega)
      subst hi14
      simp only [minskyAEMForwardVec, minskyAEMInverseVec, fin15Split, fin15Join_castSucc,
        fin15Join_last]
      exact bool_xor_cancel_right _ _

@[simp]
lemma minskyAEMBooleanEquiv_apply_castSucc (u : UTMInstructionDomain)
    (v : Fin 15 → Bool) (i : Fin 14) :
    minskyAEMBooleanEquiv u v i.castSucc = xor (v i.castSucc) (minskyInstrMask u i) := by
  change (minskyAEMForwardVec u v) i.castSucc = _
  simp [minskyAEMForwardVec, fin15Split]

@[simp]
lemma minskyAEMBooleanEquiv_apply_last (u : UTMInstructionDomain) (v : Fin 15 → Bool) :
    minskyAEMBooleanEquiv u v 14 =
      xor (v 14) (xor (boolVecParity14 (fun i ↦ v i.castSucc)) (minskyEta3 u)) := by
  change (minskyAEMForwardVec u v) 14 = _
  simp [minskyAEMForwardVec, fin15Split]

/-- Masked 15-bit AEM transformation on `(x, r) ∈ {0, 1}¹⁴ × {0, 1}` encrypting message pair
`((q, α), b₃) ∈ UTMInstructionDomain × Bool` as `B_{(q, α)}(x, xor b₃ r)`. -/
def minskyAEMMaskedEncrypt
    (kr : (Fin 14 → Bool) × Bool) (sb : UTMInstructionDomain × Bool) : Fin 15 → Bool :=
  minskyAEMBooleanEquiv sb.1 (fin15Join (kr.1, xor sb.2 kr.2))

lemma minskyAEMMaskedEncrypt_def
    (kr : (Fin 14 → Bool) × Bool) (sb : UTMInstructionDomain × Bool) :
    minskyAEMMaskedEncrypt kr sb =
      minskyAEMBooleanEquiv sb.1 (fin15Join (kr.1, xor sb.2 kr.2)) := by
  rfl

/-- Computable periodic UTM instruction trace cycling through all 32 states
`(q, α) ∈ Q × A`. -/
def minskyInstructionTrace (j : ℕ) : UTMInstructionDomain :=
  (mkBits3 (j.testBit 0) (j.testBit 1) (j.testBit 2),
    mkBits2 (j.testBit 3) (j.testBit 4))

lemma minskyInstructionTrace_def (j : ℕ) :
    minskyInstructionTrace j =
      (mkBits3 (j.testBit 0) (j.testBit 1) (j.testBit 2),
        mkBits2 (j.testBit 3) (j.testBit 4)) := by
  rfl

end MinskyUTMDefs

section MinskyUTMLemmas

/-- The logical $1$-level set $\eta_3^{-1}\{1\}$ coincides with `(minskyEta3Support : Set _)`. -/
lemma boolLevelSet_minskyEta3_true_eq :
    boolLevelSet minskyEta3 true = (minskyEta3Support : Set UTMInstructionDomain) := by
  ext x
  simp

/-- The domain `Q × A = {0, 1}³ × {0, 1}²` has cardinality `32`. -/
theorem card_utmInstructionDomain : Fintype.card UTMInstructionDomain = 32 := by
  decide

/-- The $1$-level set $\eta_3^{-1}\{1\}$ has cardinality `14`. -/
theorem ncard_boolLevelSet_minskyEta3_true :
    (boolLevelSet minskyEta3 true).ncard = 14 := by
  rw [boolLevelSet_minskyEta3_true_eq, Set.ncard_coe_finset, card_minskyEta3Support]

/-- The $0$-level set $\eta_3^{-1}\{0\}$ has cardinality `32 - 14 = 18`. -/
theorem ncard_boolLevelSet_minskyEta3_false :
    (boolLevelSet minskyEta3 false).ncard = 18 := by
  have hcompl :
      boolLevelSet minskyEta3 false = (minskyEta3Support : Set UTMInstructionDomain)ᶜ := by
    ext x
    simp
  rw [hcompl, Set.ncard_compl, Set.ncard_coe_finset, card_minskyEta3Support,
    Nat.card_eq_fintype_card, card_utmInstructionDomain]

/-- Distinct UTM instructions `(q, α) ∈ UTMInstructionDomain` induce distinct 15-bit
invertible transformations `minskyAEMBooleanEquiv (q, α)`. -/
theorem minskyAEMBooleanEquiv_injective :
    Function.Injective minskyAEMBooleanEquiv := by
  intro u₁ u₂ hEq
  have hv : ∀ i : Fin 14,
      minskyAEMBooleanEquiv u₁ (fun _ ↦ false) i.castSucc =
        minskyAEMBooleanEquiv u₂ (fun _ ↦ false) i.castSucc :=
    fun i ↦ congrArg (fun e ↦ e (fun _ ↦ false) i.castSucc) hEq
  have hm : ∀ i : Fin 14, minskyInstrMask u₁ i = minskyInstrMask u₂ i := fun i ↦ by
    simpa [minskyAEMBooleanEquiv_apply_castSucc] using hv i
  ext j
  · fin_cases j
    · simpa using hm 0
    · simpa using hm 1
    · simpa using hm 2
  · fin_cases j
    · simpa using hm 3
    · simpa using hm 4

private lemma bool_xor_inj_right (b : Bool) : Function.Injective (fun r : Bool ↦ xor b r) := by
  intro r₁ r₂ hr
  cases b <;> cases r₁ <;> cases r₂ <;> simp at hr <;> rfl

private lemma bool_xor_surj_right (b : Bool) : Function.Surjective (fun r : Bool ↦ xor b r) := by
  intro y
  cases b <;> cases y <;> first | exact ⟨false, rfl⟩ | exact ⟨true, rfl⟩

/-- For every instruction-output pair `(s, b₃) ∈ UTMInstructionDomain × Bool`, masking `b₃` by
the random mask bit `r` makes `(x, r) ↦ minskyAEMMaskedEncrypt (x, r) (s, b₃)` bijective. -/
theorem minskyAEMMaskedEncrypt_bijective (sb : UTMInstructionDomain × Bool) :
    Function.Bijective (fun kr ↦ minskyAEMMaskedEncrypt kr sb) := by
  have h1 : Function.Bijective (fun kr : (Fin 14 → Bool) × Bool ↦ (kr.1, xor sb.2 kr.2)) := by
    refine ⟨fun x y h ↦ ?_, fun p ↦ ?_⟩
    · have hfst : x.1 = y.1 := by simpa using congrArg Prod.fst h
      have hsnd : xor sb.2 x.2 = xor sb.2 y.2 := by simpa using congrArg Prod.snd h
      exact Prod.ext hfst (bool_xor_inj_right sb.2 hsnd)
    · obtain ⟨r, hr⟩ := bool_xor_surj_right sb.2 p.2
      exact ⟨(p.1, r), Prod.ext rfl hr⟩
  have hfun : (fun kr ↦ minskyAEMMaskedEncrypt kr sb) =
      (fun v ↦ minskyAEMBooleanEquiv sb.1 v) ∘ fin15SplitEquiv.symm ∘
        fun kr ↦ (kr.1, xor sb.2 kr.2) := by
    funext kr
    rw [Function.comp_apply, Function.comp_apply, fin15SplitEquiv_symm_apply,
      minskyAEMMaskedEncrypt_def]
  rw [hfun]
  exact (minskyAEMBooleanEquiv sb.1).bijective.comp (fin15SplitEquiv.symm.bijective.comp h1)

/-- The cyclic UTM instruction trace `minskyInstructionTrace : ℕ → UTMInstructionDomain` is
Turing computable. -/
theorem computable_minskyInstructionTrace : Computable minskyInstructionTrace := by
  have hfin : Primrec fun r : Fin 32 ↦ minskyInstructionTrace r.1 :=
    Primrec.dom_finite _
  have hmod : Primrec fun j : ℕ ↦ (⟨j % 32, Nat.mod_lt j (by decide)⟩ : Fin 32) :=
    Primrec.fin_val_iff.1 (Primrec.nat_mod.comp .id (.const 32))
  refine (hfin.comp hmod).to_comp.of_eq fun j ↦ ?_
  have hbit : ∀ k < 5, (j % 32).testBit k = j.testBit k := fun k hk ↦ by
    simpa [hk] using Nat.testBit_mod_two_pow j 5 k
  simp only [minskyInstructionTrace_def]
  congr 1
  · ext i; fin_cases i <;> simp [hbit 0 (by decide), hbit 1 (by decide), hbit 2 (by decide)]
  · ext i; fin_cases i <;> simp [hbit 3 (by decide), hbit 4 (by decide)]

private lemma mod32_testBit_sum (r : Fin 32) :
    (if r.1.testBit 0 then 1 else 0) + (if r.1.testBit 1 then 2 else 0) +
      (if r.1.testBit 2 then 4 else 0) + (if r.1.testBit 3 then 8 else 0) +
      (if r.1.testBit 4 then 16 else 0) = r.1 := by
  fin_cases r <;> decide

private lemma testBit_add5 (b₀ b₁ b₂ b₃ b₄ : Bool) :
    let w := (if b₀ then 1 else 0) + (if b₁ then 2 else 0) + (if b₂ then 4 else 0) +
      (if b₃ then 8 else 0) + (if b₄ then 16 else 0)
    w.testBit 0 = b₀ ∧ w.testBit 1 = b₁ ∧ w.testBit 2 = b₂ ∧
      w.testBit 3 = b₃ ∧ w.testBit 4 = b₄ := by
  cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> decide

/-- Every UTM instruction `(q, α) ∈ Q × A` is visited by `minskyInstructionTrace`. -/
theorem surjective_minskyInstructionTrace : Function.Surjective minskyInstructionTrace := by
  rintro ⟨q, α⟩
  let j := (if q 0 then 1 else 0) + (if q 1 then 2 else 0) + (if q 2 then 4 else 0) +
    (if α 0 then 8 else 0) + (if α 1 then 16 else 0)
  obtain ⟨h0, h1, h2, h3, h4⟩ := testBit_add5 (q 0) (q 1) (q 2) (α 0) (α 1)
  refine ⟨j, ?_⟩
  rw [minskyInstructionTrace_def]
  congr 1
  · ext i
    fin_cases i
    · exact (mkBits3_zero _ _ _).trans h0
    · exact (mkBits3_one _ _ _).trans h1
    · exact (mkBits3_two _ _ _).trans h2
  · ext i
    fin_cases i
    · exact (mkBits2_zero _ _).trans h3
    · exact (mkBits2_one _ _).trans h4

/-- Canonical 5-bit cyclic index `0..31` of a UTM instruction `(q, α) ∈ UTMInstructionDomain`. -/
def utmInstructionIndex (u : UTMInstructionDomain) : Fin 32 :=
  ⟨(if u.1 0 then 1 else 0) + (if u.1 1 then 2 else 0) + (if u.1 2 then 4 else 0) +
    (if u.2 0 then 8 else 0) + (if u.2 1 then 16 else 0),
    by cases u.1 0 <;> cases u.1 1 <;> cases u.1 2 <;> cases u.2 0 <;> cases u.2 1 <;> decide⟩

/-- The cyclic instruction trace `minskyInstructionTrace` has period `32`. -/
lemma minskyInstructionTrace_mod32 (k : ℕ) :
    minskyInstructionTrace (k % 32) = minskyInstructionTrace k := by
  have hbit : ∀ i < 5, (k % 32).testBit i = k.testBit i := fun i hi ↦ by
    simpa [hi] using Nat.testBit_mod_two_pow k 5 i
  rw [minskyInstructionTrace_def, minskyInstructionTrace_def]
  congr 1
  · ext i
    fin_cases i
    · exact (mkBits3_zero _ _ _).trans ((hbit 0 (by decide)).trans (mkBits3_zero _ _ _).symm)
    · exact (mkBits3_one _ _ _).trans ((hbit 1 (by decide)).trans (mkBits3_one _ _ _).symm)
    · exact (mkBits3_two _ _ _).trans ((hbit 2 (by decide)).trans (mkBits3_two _ _ _).symm)
  · ext i
    fin_cases i
    · exact (mkBits2_zero _ _).trans ((hbit 3 (by decide)).trans (mkBits2_zero _ _).symm)
    · exact (mkBits2_one _ _).trans ((hbit 4 (by decide)).trans (mkBits2_one _ _).symm)

/-- Evaluating `minskyInstructionTrace` at `utmInstructionIndex u` recovers `u`. -/
lemma minskyInstructionTrace_utmInstructionIndex (u : UTMInstructionDomain) :
    minskyInstructionTrace (utmInstructionIndex u).1 = u := by
  obtain ⟨q, α⟩ := u
  obtain ⟨h0, h1, h2, h3, h4⟩ := testBit_add5 (q 0) (q 1) (q 2) (α 0) (α 1)
  rw [minskyInstructionTrace_def]
  congr 1
  · ext i
    fin_cases i
    · exact (mkBits3_zero _ _ _).trans h0
    · exact (mkBits3_one _ _ _).trans h1
    · exact (mkBits3_two _ _ _).trans h2
  · ext i
    fin_cases i
    · exact (mkBits2_zero _ _).trans h3
    · exact (mkBits2_one _ _).trans h4

/-- `utmInstructionIndex` recovers `j % 32` along `minskyInstructionTrace`. -/
lemma utmInstructionIndex_minskyInstructionTrace (j : ℕ) :
    (utmInstructionIndex (minskyInstructionTrace j)).1 = j % 32 := by
  have h0 : (minskyInstructionTrace j).1 0 = (j % 32).testBit 0 := by
    rw [← minskyInstructionTrace_mod32, minskyInstructionTrace_def]
    dsimp only
    rw [mkBits3_zero]
  have h1 : (minskyInstructionTrace j).1 1 = (j % 32).testBit 1 := by
    rw [← minskyInstructionTrace_mod32, minskyInstructionTrace_def]
    dsimp only
    rw [mkBits3_one]
  have h2 : (minskyInstructionTrace j).1 2 = (j % 32).testBit 2 := by
    rw [← minskyInstructionTrace_mod32, minskyInstructionTrace_def]
    dsimp only
    rw [mkBits3_two]
  have h3 : (minskyInstructionTrace j).2 0 = (j % 32).testBit 3 := by
    rw [← minskyInstructionTrace_mod32, minskyInstructionTrace_def]
    dsimp only
    rw [mkBits2_zero]
  have h4 : (minskyInstructionTrace j).2 1 = (j % 32).testBit 4 := by
    rw [← minskyInstructionTrace_mod32, minskyInstructionTrace_def]
    dsimp only
    rw [mkBits2_one]
  change (if (minskyInstructionTrace j).1 0 then 1 else 0) +
      (if (minskyInstructionTrace j).1 1 then 2 else 0) +
      (if (minskyInstructionTrace j).1 2 then 4 else 0) +
      (if (minskyInstructionTrace j).2 0 then 8 else 0) +
      (if (minskyInstructionTrace j).2 1 then 16 else 0) = j % 32
  rw [h0, h1, h2, h3, h4]
  exact mod32_testBit_sum ⟨j % 32, Nat.mod_lt j (by decide)⟩

/-- Successor instruction along the cyclic Minsky UTM instruction trace. -/
def nextUTMInstruction (u : UTMInstructionDomain) : UTMInstructionDomain :=
  minskyInstructionTrace ((utmInstructionIndex u).1 + 1)

/-- Advancing `minskyInstructionTrace j` via `nextUTMInstruction` equals
`minskyInstructionTrace (j + 1)`. -/
lemma nextUTMInstruction_minskyInstructionTrace (j : ℕ) :
    nextUTMInstruction (minskyInstructionTrace j) = minskyInstructionTrace (j + 1) := by
  rw [nextUTMInstruction, utmInstructionIndex_minskyInstructionTrace,
    ← minskyInstructionTrace_mod32 (j % 32 + 1), ← minskyInstructionTrace_mod32 (j + 1)]
  simp only [Nat.mod_add_mod]

/-- Consecutive instructions along `minskyInstructionTrace` are always distinct. -/
lemma minskyInstructionTrace_ne_succ (j : ℕ) :
    minskyInstructionTrace j ≠ minskyInstructionTrace (j + 1) := by
  intro hEq
  have hbit := congrArg (fun u : UTMInstructionDomain ↦ u.1 0) hEq
  rw [minskyInstructionTrace_def, minskyInstructionTrace_def] at hbit
  dsimp only at hbit
  rw [mkBits3_zero, mkBits3_zero] at hbit
  rcases Nat.mod_two_eq_zero_or_one j with h | h <;>
    simp [Nat.testBit_zero, h, Nat.add_mod] at hbit

/-- Cyclic Minsky UTM instruction trace starting from `s₀ : UTMInstructionDomain`. -/
def utmStepTrace (s₀ : UTMInstructionDomain) (j : ℕ) : UTMInstructionDomain :=
  minskyInstructionTrace ((utmInstructionIndex s₀).1 + j)

/-- Initial step of `utmStepTrace s₀` is `s₀`. -/
lemma utmStepTrace_zero (s₀ : UTMInstructionDomain) : utmStepTrace s₀ 0 = s₀ := by
  rw [utmStepTrace, Nat.add_zero, minskyInstructionTrace_utmInstructionIndex]

/-- Advancing `utmStepTrace s₀ j` via `nextUTMInstruction` gives `utmStepTrace s₀ (j + 1)`. -/
lemma nextUTMInstruction_utmStepTrace (s₀ : UTMInstructionDomain) (j : ℕ) :
    nextUTMInstruction (utmStepTrace s₀ j) = utmStepTrace s₀ (j + 1) := by
  rw [utmStepTrace, nextUTMInstruction_minskyInstructionTrace, utmStepTrace, Nat.add_assoc]

/-- Consecutive instructions along `utmStepTrace s₀` are distinct at every step `j`. -/
lemma utmStepTrace_ne_succ (s₀ : UTMInstructionDomain) (j : ℕ) :
    utmStepTrace s₀ j ≠ utmStepTrace s₀ (j + 1) := by
  simpa [utmStepTrace, Nat.add_assoc] using
    minskyInstructionTrace_ne_succ ((utmInstructionIndex s₀).1 + j)

/-- Starting from `minskyInstructionTrace 31`, `utmStepTrace` shifts by one to
`minskyInstructionTrace j`. -/
lemma utmStepTrace_thirtyOne_succ (j : ℕ) :
    utmStepTrace (minskyInstructionTrace 31) (j + 1) = minskyInstructionTrace j := by
  rw [utmStepTrace, utmInstructionIndex_minskyInstructionTrace]
  have h31 : 31 % 32 = 31 := by decide
  rw [h31, ← minskyInstructionTrace_mod32 (31 + (j + 1)), ← minskyInstructionTrace_mod32 j]
  have hmod : (31 + (j + 1)) % 32 = j % 32 := by omega
  rw [hmod]

/-- The shifted instruction trace `utmStepTrace s₀` is Turing computable for every `s₀`. -/
lemma computable_utmStepTrace (s₀ : UTMInstructionDomain) : Computable (utmStepTrace s₀) :=
  computable_minskyInstructionTrace.comp
    (Primrec.nat_add.to_comp.comp (Computable.const (utmInstructionIndex s₀).1) Computable.id)

end MinskyUTMLemmas

end Papers.arxiv_2602_22530
