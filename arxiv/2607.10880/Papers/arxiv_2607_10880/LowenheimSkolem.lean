module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Benzmüller, Daniel Kirchner,
   "First-Order Modal Logic in HOL: Deep and Shallow Embeddings with Automated Faithfulness
   (Extended Preprint)", arXiv:2607.10880 (v2), https://arxiv.org/abs/2607.10880. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10880.Substitution
public import Mathlib.Data.Set.Countable

/-!
# Countable Downward Löwenheim–Skolem Theorem for First-Order Modal Logic

Mechanizes the countable downward Löwenheim–Skolem theorem for minimal first-order modal logic
under constant-domain Kripke semantics (`arXiv:2607.10880v2`, §8 and Appendix):

- $n$-step accessibility relation equivalence `accEquivN` and modal-depth locality (`L4`);
- countable partial assignments `restrictedAssigns` supported on finite free-variable sets;
- Hilbert-choice existential and modal witness operators and countable witness sets;
- simultaneous mutually recursive stage-wise saturation `nStage`/`wStage` and limits `nLimit`,
  `wLimit`;
- the Tarski–Vaught test `tarskiVaught`, elementary substructure predicate `ElementarySubstructure`,
  truth preservation `nLimit_valid`, and `downwardLowenheimSkolem`.

## Source correspondence

- `MinFMLinHOL_ElementarySubstructure.thy` (lines 4–268, Figures
  `fig:MinFMLinHOL_ElementarySubstructure_1`–`4`): `relPow`, `accEquivN`, `accEquivNI`,
  `relativeTruthD_eq_of_accEquivN` (`L4`), `restrictedAssigns`, `restrictAssign`, `unrestrict`,
  `witness`, `existentialWitness`, `modalWitness`, `existentialWitnesses`, `modalWitnesses`,
  `nStage`/`wStage` ($\mathcal{N}_i$/$\mathcal{W}_i$), `nLimit`/`wLimit`
  ($\mathcal{N}$/$\mathcal{W}$), `tarskiVaught`, `ElementarySubstructure`, `all_free_in_nStage`,
  `stageBound`, `ex_witness_in_limit`, `modal_witness_in_limit`, `nLimit_valid`,
  `elementarySubstructure_wLimit_nLimit`, and `downwardLowenheimSkolem`.
-/

public section

namespace Papers.arxiv_2607_10880

universe u v r

open Formula
open scoped SetRel

section ModalDepthLocality

/-- $n$-fold relational composition `R ^^ n` of an accessibility relation `R : SetRel w w`. -/
def relPow {w : Type u} (R : SetRel w w) : ℕ → SetRel w w
  | 0 => SetRel.id
  | n + 1 => relPow R n ○ R

/-- Zero-step relational power is the identity relation. -/
@[simp] theorem relPow_zero {w : Type u} (R : SetRel w w) :
    relPow R 0 = SetRel.id := by
  conv_lhs => unfold relPow

/-- Successor step of relational power composes with `R` on the right. -/
@[simp] theorem relPow_succ {w : Type u} (R : SetRel w w) (n : ℕ) :
    relPow R (n + 1) = relPow R n ○ R := by
  conv_lhs => unfold relPow

/-- Prepending a single `R`-step on the left of an `m`-step path yields an `(m + 1)`-step path.
-/
theorem relPow_succ_left {w : Type u} {R : SetRel w w} {u x y : w} {m : ℕ}
    (hux : (u, x) ∈ R) (hxy : (x, y) ∈ relPow R m) :
    (u, y) ∈ relPow R (m + 1) := by
  induction m generalizing y with
  | zero =>
    simp only [relPow_zero, SetRel.mem_id] at hxy
    subst hxy
    rw [relPow_succ, relPow_zero, SetRel.id_comp]
    exact hux
  | succ m ih =>
    rw [relPow_succ] at hxy ⊢
    rcases SetRel.mem_comp.mp hxy with ⟨z, hxz, hzy⟩
    exact SetRel.mem_comp.mpr ⟨z, ih hxz, hzy⟩

/-- Monotonicity of relational powers under inclusion of accessibility relations. -/
theorem relPow_mono {w : Type u} {R R' : SetRel w w} (hR : R ⊆ R') (n : ℕ) :
    relPow R n ⊆ relPow R' n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [relPow_succ, relPow_succ]
    exact SetRel.comp_subset_comp ih hR

/-- Two accessibility relations agree up to `n` modal steps from world `u`. -/
def accEquivN {w : Type u} (R R' : SetRel w w) (u : w) : ℕ → Prop
  | 0 => ∀ v, (u, v) ∈ R ↔ (u, v) ∈ R'
  | n + 1 =>
    accEquivN R R' u n ∧ ∀ v, ((u, v) ∈ R ∨ (u, v) ∈ R') → accEquivN R R' v n

/-- Base-case expansion of `accEquivN` at depth `0`. -/
@[simp] theorem accEquivN_zero {w : Type u} (R R' : SetRel w w) (u : w) :
    accEquivN R R' u 0 ↔ ∀ v, (u, v) ∈ R ↔ (u, v) ∈ R' := by
  conv_lhs => unfold accEquivN

/-- Step expansion of `accEquivN` at depth `n + 1`. -/
@[simp] theorem accEquivN_succ {w : Type u} (R R' : SetRel w w) (u : w) (n : ℕ) :
    accEquivN R R' u (n + 1) ↔
      accEquivN R R' u n ∧ ∀ v, ((u, v) ∈ R ∨ (u, v) ∈ R') → accEquivN R R' v n := by
  conv_lhs => unfold accEquivN

/-- Agreement up to `n` steps implies agreement up to any `m ≤ n` steps. -/
theorem accEquivN_of_le {w : Type u} {R R' : SetRel w w} {u : w} {m n : ℕ}
    (hmn : m ≤ n) (h : accEquivN R R' u n) : accEquivN R R' u m := by
  induction n generalizing u m with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hmn
    exact h
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact h
    · exact ih (Nat.lt_succ_iff.mp hlt) (accEquivN_succ R R' u n |>.mp h).1

/-- Sufficient condition for `accEquivN R R' u n`: `R` and `R'` have the same outgoing edges at
all worlds reachable from `u` within `n` steps along `R`. -/
theorem accEquivNI {w : Type u} {R R' : SetRel w w} {u : w} {n : ℕ}
    (h : ∀ m ≤ n, ∀ x y, (u, x) ∈ relPow R m → ((x, y) ∈ R ↔ (x, y) ∈ R')) :
    accEquivN R R' u n := by
  induction n generalizing u with
  | zero =>
    rw [accEquivN_zero]
    exact fun v ↦ h 0 (le_refl 0) u v (SetRel.mem_id.mpr rfl)
  | succ n ih =>
    rw [accEquivN_succ]
    refine ⟨ih fun m hm x y hux ↦ h m (Nat.le_succ_of_le hm) x y hux, fun v hv ↦ ?_⟩
    have huv_iff : (u, v) ∈ R ↔ (u, v) ∈ R' :=
      h 0 (Nat.zero_le _) u v (SetRel.mem_id.mpr rfl)
    have huv : (u, v) ∈ R := hv.elim id huv_iff.mpr
    exact ih fun m hm x y hvx ↦
      h (m + 1) (Nat.succ_le_succ hm) x y (relPow_succ_left huv hvx)

/-- Modal-depth locality (`L4`): deep relative truth at world `u` depends on the accessibility
relation only up to `φ.modalDepth` steps from `u`. -/
theorem relativeTruthD_eq_of_accEquivN {w : Type u} {D : Type v} {Sig : Type r} {W : Set w}
    {R R' : SetRel w w} {I : Sig → w → SetRel D D} {D₀ : Set D} {g : ℕ → D} {u : w}
    {φ : Formula Sig} (h : accEquivN R R' u φ.modalDepth) :
    φ.RelativeTruthD W R I D₀ g u ↔ φ.RelativeTruthD W R' I D₀ g u := by
  induction φ generalizing g u with
  | atm r x y => simp only [relativeTruthD_atm]
  | neg φ ih =>
    simp only [modalDepth_neg] at h
    simp only [relativeTruthD_neg]
    exact not_congr (ih h)
  | and φ ψ ihφ ihψ =>
    simp only [modalDepth_and] at h
    simp only [relativeTruthD_and]
    exact and_congr
      (ihφ (accEquivN_of_le (le_max_left _ _) h))
      (ihψ (accEquivN_of_le (le_max_right _ _) h))
  | ex x φ ih =>
    simp only [modalDepth_ex] at h
    simp only [relativeTruthD_ex]
    exact exists_congr fun d ↦ and_congr_right fun _ ↦ ih h
  | dia φ ih =>
    simp only [modalDepth_dia, accEquivN_succ] at h
    have h0 : ∀ v, (u, v) ∈ R ↔ (u, v) ∈ R' :=
      (accEquivN_zero R R' u).mp (accEquivN_of_le (Nat.zero_le _) h.1)
    simp only [relativeTruthD_dia]
    refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
    exact ⟨fun ⟨huv, hφ⟩ ↦ ⟨(h0 v).mp huv, (ih (h.2 v (Or.inl huv))).mp hφ⟩,
      fun ⟨huv', hφ'⟩ ↦ ⟨(h0 v).mpr huv', (ih (h.2 v (Or.inr huv'))).mpr hφ'⟩⟩

end ModalDepthLocality

section RestrictedAssignments

/-- Partial variable assignments supported on the free variables of `φ` with values in `S`. -/
def restrictedAssigns {D : Type v} {Sig : Type r} (φ : Formula Sig) (S : Set D) :
    Set (ℕ → Option D) :=
  {f | (∀ x ∈ φ.freeVars, ∃ d ∈ S, f x = some d) ∧ (∀ x ∉ φ.freeVars, f x = none)}

/-- Characterization of membership in `restrictedAssigns`. -/
@[simp] theorem mem_restrictedAssigns_iff {D : Type v} {Sig : Type r} {φ : Formula Sig}
    {S : Set D} {f : ℕ → Option D} :
    f ∈ restrictedAssigns φ S ↔
      (∀ x ∈ φ.freeVars, ∃ d ∈ S, f x = some d) ∧ (∀ x ∉ φ.freeVars, f x = none) := by
  unfold restrictedAssigns
  exact Iff.rfl

/-- Restriction of a total assignment `g : ℕ → D` to the free variables of `φ`. -/
noncomputable def restrictAssign {D : Type v} {Sig : Type r} (φ : Formula Sig) (g : ℕ → D) :
    ℕ → Option D :=
  fun x ↦ if φ.isFree x then some (g x) else none

/-- Definitional expansion of `restrictAssign`. -/
lemma restrictAssign_def {D : Type v} {Sig : Type r} (φ : Formula Sig) (g : ℕ → D)
    (x : ℕ) :
    restrictAssign φ g x = if φ.isFree x then some (g x) else none := by
  unfold restrictAssign
  rfl

/-- Restricting an assignment whose values on `φ`'s free variables lie in `S` yields an element
of `restrictedAssigns φ S`. -/
theorem restrictAssign_mem {D : Type v} {Sig : Type r} {φ : Formula Sig} {S : Set D}
    {g : ℕ → D} (hg : ∀ x, φ.isFree x → g x ∈ S) :
    restrictAssign φ g ∈ restrictedAssigns φ S := by
  rw [mem_restrictedAssigns_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hfx : φ.isFree x := mem_freeVars_iff.mp hx
    exact ⟨g x, hg x hfx, by simp [restrictAssign_def, hfx]⟩
  · have hnf : ¬ φ.isFree x := fun hf ↦ hx (mem_freeVars_iff.mpr hf)
    simp [restrictAssign_def, hnf]

/-- If `S : Set D` is countable, then the set `restrictedAssigns φ S` is countable. -/
theorem countable_restrictedAssigns {D : Type v} {Sig : Type r} (φ : Formula Sig) {S : Set D}
    (hS : S.Countable) : (restrictedAssigns φ S).Countable := by
  classical
  have : Countable S := hS.to_subtype
  let encode : restrictedAssigns φ S → (φ.freeVars → S) := fun f x ↦
    let h := (f.2.1 x.1 x.2)
    ⟨h.choose, h.choose_spec.1⟩
  have henc_spec : ∀ (f : restrictedAssigns φ S) (x : φ.freeVars),
      f.1 x.1 = some (encode f x).1 := fun f x ↦
    (f.2.1 x.1 x.2).choose_spec.2
  have hinj : Function.Injective encode := by
    intro f₁ f₂ hfeq
    ext x
    by_cases hx : x ∈ φ.freeVars
    · have h1 := henc_spec f₁ ⟨x, hx⟩
      have h2 := henc_spec f₂ ⟨x, hx⟩
      have hval : (encode f₁ ⟨x, hx⟩).1 = (encode f₂ ⟨x, hx⟩).1 :=
        congrArg Subtype.val (congrFun hfeq ⟨x, hx⟩)
      rw [h1, h2, hval]
    · rw [f₁.2.2 x hx, f₂.2.2 x hx]
  exact hinj.countable.to_set

/-- Extension of a partial assignment `ℕ → Option D` to a total assignment `ℕ → D` using
`Classical.arbitrary D` outside its support. -/
noncomputable def unrestrict {D : Type v} [Nonempty D] (f : ℕ → Option D) : ℕ → D :=
  fun x ↦ (f x).getD (Classical.arbitrary D)

/-- Definitional expansion of `unrestrict`. -/
lemma unrestrict_def {D : Type v} [Nonempty D] (f : ℕ → Option D) (x : ℕ) :
    unrestrict f x = (f x).getD (Classical.arbitrary D) := by
  unfold unrestrict
  rfl

/-- Evaluating `unrestrict (restrictAssign φ g)` agrees with `g` on all free variables of `φ`. -/
@[simp]
theorem unrestrict_restrictAssign_of_isFree {D : Type v} [Nonempty D] {Sig : Type r}
    (φ : Formula Sig) (g : ℕ → D) {x : ℕ} (hx : φ.isFree x) :
    unrestrict (restrictAssign φ g) x = g x := by
  simp [unrestrict_def, restrictAssign_def, hx]

/-- Evaluating `unrestrict (restrictAssign φ g)` gives `g x` when `x` is free in `φ` and the
arbitrary default otherwise. -/
theorem unrestrict_restrictAssign {D : Type v} [Nonempty D] {Sig : Type r}
    (φ : Formula Sig) (g : ℕ → D) (x : ℕ) :
    unrestrict (restrictAssign φ g) x =
      if φ.isFree x then g x else Classical.arbitrary D := by
  by_cases hx : φ.isFree x <;> simp [unrestrict_def, restrictAssign_def, hx]

end RestrictedAssignments

section Witnesses

/-- Generic Hilbert-choice witness selector: picks `some z` satisfying `P z` if one exists,
otherwise `none`. -/
noncomputable def witness {α : Type*} (P : α → Prop) : Option α := by
  classical
  exact if h : ∃ z, P z then some h.choose else none

/-- If `P` is satisfiable, `witness P` returns `some z` for some `z`. -/
theorem witness_exists {α : Type*} {P : α → Prop} (h : ∃ z, P z) :
    ∃ z, witness P = some z := by
  unfold witness
  refine ⟨h.choose, ?_⟩
  simp [h]

/-- Any element returned by `witness P` satisfies `P`. -/
theorem witness_spec {α : Type*} {P : α → Prop} {z : α} (h : witness P = some z) : P z := by
  unfold witness at h
  split_ifs at h with hex
  cases h
  exact hex.choose_spec

/-- Hilbert-choice selector picking an individual witness in `D'` for $\exists^d y.\, \varphi$. -/
noncomputable def existentialWitness {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    (W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D) (D' : Set D)
    (g : ℕ → Option D) (u : w) (y : ℕ) (φ : Formula Sig) : Option D :=
  witness fun d ↦ d ∈ D' ∧ φ.RelativeTruthD W R I D' (Function.update (unrestrict g) y d) u

/-- If $\exists^d y.\, \varphi$ holds at `unrestrict g` and `u`, an existential witness exists. -/
theorem existentialWitness_exists {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    {W : Set w} {R : SetRel w w} {I : Sig → w → SetRel D D} {D' : Set D}
    {g : ℕ → Option D} {u : w} {y : ℕ} {φ : Formula Sig}
    (h : (Formula.ex y φ).RelativeTruthD W R I D' (unrestrict g) u) :
    ∃ d, existentialWitness W R I D' g u y φ = some d := by
  unfold existentialWitness
  exact witness_exists ((relativeTruthD_ex W R I D' (unrestrict g) u y φ).mp h)

/-- Every value returned by `existentialWitness` lies in `D'` and satisfies `φ`. -/
theorem existentialWitness_spec {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    {W : Set w} {R : SetRel w w} {I : Sig → w → SetRel D D} {D' : Set D}
    {g : ℕ → Option D} {u : w} {y : ℕ} {φ : Formula Sig} {d : D}
    (h : existentialWitness W R I D' g u y φ = some d) :
    d ∈ D' ∧ φ.RelativeTruthD W R I D' (Function.update (unrestrict g) y d) u := by
  unfold existentialWitness at h
  exact witness_spec (P := fun d ↦
    d ∈ D' ∧ φ.RelativeTruthD W R I D' (Function.update (unrestrict g) y d) u) h

/-- Hilbert-choice selector picking an accessible world witness in `W` for $\Diamond^d \varphi$.
-/
noncomputable def modalWitness {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    (W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D) (D' : Set D)
    (g : ℕ → Option D) (u : w) (φ : Formula Sig) : Option w :=
  witness fun v ↦ v ∈ W ∧ (u, v) ∈ R ∧ φ.RelativeTruthD W R I D' (unrestrict g) v

/-- If $\Diamond^d \varphi$ holds at `unrestrict g` and `u`, a modal witness exists. -/
theorem modalWitness_exists {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    {W : Set w} {R : SetRel w w} {I : Sig → w → SetRel D D} {D' : Set D}
    {g : ℕ → Option D} {u : w} {φ : Formula Sig}
    (h : φ.dia.RelativeTruthD W R I D' (unrestrict g) u) :
    ∃ v, modalWitness W R I D' g u φ = some v := by
  unfold modalWitness
  exact witness_exists ((relativeTruthD_dia W R I D' (unrestrict g) u φ).mp h)

/-- Every value returned by `modalWitness` lies in `W`, is `R`-accessible, and satisfies `φ`. -/
theorem modalWitness_spec {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    {W : Set w} {R : SetRel w w} {I : Sig → w → SetRel D D} {D' : Set D}
    {g : ℕ → Option D} {u : w} {φ : Formula Sig} {v : w}
    (h : modalWitness W R I D' g u φ = some v) :
    v ∈ W ∧ (u, v) ∈ R ∧ φ.RelativeTruthD W R I D' (unrestrict g) v := by
  unfold modalWitness at h
  exact witness_spec (P := fun v ↦
    v ∈ W ∧ (u, v) ∈ R ∧ φ.RelativeTruthD W R I D' (unrestrict g) v) h

/-- Set of all existential witnesses generated from partial assignments into `D₀` at worlds in
`W₀`. -/
def existentialWitnesses {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    (D₀ : Set D) (W₀ W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D)
    (D' : Set D) : Set D :=
  {d | ∃ (φ : Formula Sig) (y : ℕ) (g : ℕ → Option D) (u : w),
    u ∈ W₀ ∧ g ∈ restrictedAssigns φ D₀ ∧
      existentialWitness W R I D' g u y φ = some d}

/-- Every existential witness lies in `D'`. -/
theorem existentialWitnesses_subset {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    (D₀ : Set D) (W₀ W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D)
    (D' : Set D) :
    existentialWitnesses D₀ W₀ W R I D' ⊆ D' := by
  rintro d ⟨φ, y, g, u, _, _, hd⟩
  exact (existentialWitness_spec hd).1

/-- If `D₀` and `W₀` are countable, then `existentialWitnesses D₀ W₀ W R I D'` is countable. -/
theorem existentialWitnesses_countable {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    [Countable Sig] {D₀ : Set D} {W₀ : Set w} (hD₀ : D₀.Countable) (hW₀ : W₀.Countable)
    (W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D) (D' : Set D) :
    (existentialWitnesses D₀ W₀ W R I D').Countable := by
  have : ∀ φ : Formula Sig, Countable (restrictedAssigns φ D₀) :=
    fun φ ↦ (countable_restrictedAssigns φ hD₀).to_subtype
  have : Countable W₀ := hW₀.to_subtype
  let idxFn :
      (Σ φ : Formula Sig, restrictedAssigns φ D₀ × ℕ × W₀) → Option D :=
    fun ⟨φ, g, y, u⟩ ↦ existentialWitness W R I D' g.1 u.1 y φ
  have hsub : existentialWitnesses D₀ W₀ W R I D' ⊆ Option.some ⁻¹' Set.range idxFn := by
    rintro d ⟨φ, y, g, u, hu, hg, hd⟩
    exact ⟨⟨φ, ⟨g, hg⟩, y, ⟨u, hu⟩⟩, hd⟩
  exact ((Set.countable_range idxFn).preimage (@Option.some_injective D)).mono hsub

/-- Set of all modal witnesses generated from partial assignments into `D₀` at worlds in `W₀`. -/
def modalWitnesses {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    (D₀ : Set D) (W₀ W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D)
    (D' : Set D) : Set w :=
  {v | ∃ (φ : Formula Sig) (g : ℕ → Option D) (u : w),
    u ∈ W₀ ∧ g ∈ restrictedAssigns φ D₀ ∧ modalWitness W R I D' g u φ = some v}

/-- Every modal witness lies in `W`. -/
theorem modalWitnesses_subset {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    (D₀ : Set D) (W₀ W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D)
    (D' : Set D) :
    modalWitnesses D₀ W₀ W R I D' ⊆ W := by
  rintro v ⟨φ, g, u, _, _, hv⟩
  exact (modalWitness_spec hv).1

/-- If `D₀` and `W₀` are countable, then `modalWitnesses D₀ W₀ W R I D'` is countable. -/
theorem modalWitnesses_countable {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    [Countable Sig] {D₀ : Set D} {W₀ : Set w} (hD₀ : D₀.Countable) (hW₀ : W₀.Countable)
    (W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D) (D' : Set D) :
    (modalWitnesses D₀ W₀ W R I D').Countable := by
  have : ∀ φ : Formula Sig, Countable (restrictedAssigns φ D₀) :=
    fun φ ↦ (countable_restrictedAssigns φ hD₀).to_subtype
  have : Countable W₀ := hW₀.to_subtype
  let idxFn : (Σ φ : Formula Sig, restrictedAssigns φ D₀ × W₀) → Option w :=
    fun ⟨φ, g, u⟩ ↦ modalWitness W R I D' g.1 u.1 φ
  have hsub : modalWitnesses D₀ W₀ W R I D' ⊆ Option.some ⁻¹' Set.range idxFn := by
    rintro v ⟨φ, g, u, hu, hg, hv⟩
    exact ⟨⟨φ, ⟨g, hg⟩, ⟨u, hu⟩⟩, hv⟩
  exact ((Set.countable_range idxFn).preimage (@Option.some_injective w)).mono hsub

end Witnesses

section Saturation

/-- Simultaneous mutually recursive stage pair `(nStage, wStage)` saturating the individual domain
and the world universe by existential and modal witnesses. -/
noncomputable def stagePair {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    (D₀ : Set D) (W₀ W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D)
    (D' : Set D) : ℕ → Set D × Set w
  | 0 => (D₀, W₀)
  | n + 1 =>
    let p := stagePair D₀ W₀ W R I D' n
    (p.1 ∪ existentialWitnesses p.1 p.2 W R I D',
     p.2 ∪ modalWitnesses p.1 p.2 W R I D')

/-- $n$-th domain saturation stage $\mathcal{N}_n$. -/
noncomputable def nStage {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    (D₀ : Set D) (W₀ W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D)
    (D' : Set D) (n : ℕ) : Set D :=
  (stagePair D₀ W₀ W R I D' n).1

/-- $n$-th world saturation stage $\mathcal{W}_n$. -/
noncomputable def wStage {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    (D₀ : Set D) (W₀ W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D)
    (D' : Set D) (n : ℕ) : Set w :=
  (stagePair D₀ W₀ W R I D' n).2

/-- Base stage $\mathcal{N}_0 = D_0$. -/
@[simp] theorem nStage_zero {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    (D₀ : Set D) (W₀ W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D)
    (D' : Set D) :
    nStage D₀ W₀ W R I D' 0 = D₀ := by
  unfold nStage
  conv_lhs => unfold stagePair

/-- Successor stage $\mathcal{N}_{n+1}$. -/
@[simp] theorem nStage_succ {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    (D₀ : Set D) (W₀ W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D)
    (D' : Set D) (n : ℕ) :
    nStage D₀ W₀ W R I D' (n + 1) =
      nStage D₀ W₀ W R I D' n ∪
        existentialWitnesses (nStage D₀ W₀ W R I D' n) (wStage D₀ W₀ W R I D' n) W R I D' := by
  unfold nStage wStage
  conv_lhs => unfold stagePair

/-- Base stage $\mathcal{W}_0 = W_0$. -/
@[simp] theorem wStage_zero {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    (D₀ : Set D) (W₀ W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D)
    (D' : Set D) :
    wStage D₀ W₀ W R I D' 0 = W₀ := by
  unfold wStage
  conv_lhs => unfold stagePair

/-- Successor stage $\mathcal{W}_{n+1}$. -/
@[simp] theorem wStage_succ {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    (D₀ : Set D) (W₀ W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D)
    (D' : Set D) (n : ℕ) :
    wStage D₀ W₀ W R I D' (n + 1) =
      wStage D₀ W₀ W R I D' n ∪
        modalWitnesses (nStage D₀ W₀ W R I D' n) (wStage D₀ W₀ W R I D' n) W R I D' := by
  unfold nStage wStage
  conv_lhs => unfold stagePair

/-- Every stage pair `(nStage n, wStage n)` consists of countable sets when `D₀` and `W₀` are
countable. -/
theorem countable_stagePair {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    [Countable Sig] {D₀ : Set D} {W₀ : Set w} (hD₀ : D₀.Countable) (hW₀ : W₀.Countable)
    (W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D) (D' : Set D) (n : ℕ) :
    (nStage D₀ W₀ W R I D' n).Countable ∧ (wStage D₀ W₀ W R I D' n).Countable := by
  induction n with
  | zero => simp [hD₀, hW₀]
  | succ n ih =>
    simp only [nStage_succ, wStage_succ]
    exact ⟨ih.1.union (existentialWitnesses_countable ih.1 ih.2 W R I D'),
      ih.2.union (modalWitnesses_countable ih.1 ih.2 W R I D')⟩

/-- Every domain stage $\mathcal{N}_n$ is countable when `D₀` and `W₀` are countable. -/
theorem countable_nStage {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    [Countable Sig] {D₀ : Set D} {W₀ : Set w} (hD₀ : D₀.Countable) (hW₀ : W₀.Countable)
    (W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D) (D' : Set D) (n : ℕ) :
    (nStage D₀ W₀ W R I D' n).Countable :=
  (countable_stagePair hD₀ hW₀ W R I D' n).1

/-- Every world stage $\mathcal{W}_n$ is countable when `D₀` and `W₀` are countable. -/
theorem countable_wStage {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    [Countable Sig] {D₀ : Set D} {W₀ : Set w} (hD₀ : D₀.Countable) (hW₀ : W₀.Countable)
    (W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D) (D' : Set D) (n : ℕ) :
    (wStage D₀ W₀ W R I D' n).Countable :=
  (countable_stagePair hD₀ hW₀ W R I D' n).2

/-- Step monotonicity of domain stages. -/
theorem nStage_mono_succ {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    (D₀ : Set D) (W₀ W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D)
    (D' : Set D) (n : ℕ) :
    nStage D₀ W₀ W R I D' n ⊆ nStage D₀ W₀ W R I D' (n + 1) := by
  rw [nStage_succ]
  exact Set.subset_union_left

/-- Step monotonicity of world stages. -/
theorem wStage_mono_succ {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    (D₀ : Set D) (W₀ W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D)
    (D' : Set D) (n : ℕ) :
    wStage D₀ W₀ W R I D' n ⊆ wStage D₀ W₀ W R I D' (n + 1) := by
  rw [wStage_succ]
  exact Set.subset_union_left

/-- Monotonicity of domain stages under `n ≤ m`. -/
theorem nStage_mono {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    (D₀ : Set D) (W₀ W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D)
    (D' : Set D) {n m : ℕ} (hnm : n ≤ m) :
    nStage D₀ W₀ W R I D' n ⊆ nStage D₀ W₀ W R I D' m := by
  induction m with
  | zero =>
    obtain rfl : n = 0 := Nat.le_zero.mp hnm
    exact Set.Subset.rfl
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hnm with rfl | hlt
    · exact Set.Subset.rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (nStage_mono_succ D₀ W₀ W R I D' m)

/-- Monotonicity of world stages under `n ≤ m`. -/
theorem wStage_mono {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    (D₀ : Set D) (W₀ W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D)
    (D' : Set D) {n m : ℕ} (hnm : n ≤ m) :
    wStage D₀ W₀ W R I D' n ⊆ wStage D₀ W₀ W R I D' m := by
  induction m with
  | zero =>
    obtain rfl : n = 0 := Nat.le_zero.mp hnm
    exact Set.Subset.rfl
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hnm with rfl | hlt
    · exact Set.Subset.rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (wStage_mono_succ D₀ W₀ W R I D' m)

/-- Every domain stage contains the initial seed `D₀`. -/
theorem base_subset_nStage {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    (D₀ : Set D) (W₀ W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D)
    (D' : Set D) (n : ℕ) :
    D₀ ⊆ nStage D₀ W₀ W R I D' n := by
  simpa using nStage_mono D₀ W₀ W R I D' (Nat.zero_le n)

/-- Every world stage contains the initial seed `W₀`. -/
theorem base_subset_wStage {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    (D₀ : Set D) (W₀ W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D)
    (D' : Set D) (n : ℕ) :
    W₀ ⊆ wStage D₀ W₀ W R I D' n := by
  simpa using wStage_mono D₀ W₀ W R I D' (Nat.zero_le n)

/-- Every domain stage is contained in `D₀ ∪ D'`. -/
theorem nStage_subset {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    (D₀ : Set D) (W₀ W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D)
    (D' : Set D) (n : ℕ) :
    nStage D₀ W₀ W R I D' n ⊆ D₀ ∪ D' := by
  induction n with
  | zero =>
    rw [nStage_zero]
    exact Set.subset_union_left
  | succ n ih =>
    rw [nStage_succ]
    refine Set.union_subset ih ?_
    exact (existentialWitnesses_subset _ _ W R I D').trans Set.subset_union_right

/-- Every world stage is contained in `W₀ ∪ W`. -/
theorem wStage_subset {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    (D₀ : Set D) (W₀ W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D)
    (D' : Set D) (n : ℕ) :
    wStage D₀ W₀ W R I D' n ⊆ W₀ ∪ W := by
  induction n with
  | zero =>
    rw [wStage_zero]
    exact Set.subset_union_left
  | succ n ih =>
    rw [wStage_succ]
    refine Set.union_subset ih ?_
    exact (modalWitnesses_subset _ _ W R I D').trans Set.subset_union_right

/-- Saturated individual domain limit $\mathcal{N} = \bigcup_{n \in \mathbb{N}} \mathcal{N}_n$. -/
noncomputable def nLimit {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    (D₀ : Set D) (W₀ W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D)
    (D' : Set D) : Set D :=
  ⋃ n : ℕ, nStage D₀ W₀ W R I D' n

/-- Saturated world universe limit $\mathcal{W} = \bigcup_{n \in \mathbb{N}} \mathcal{W}_n$. -/
noncomputable def wLimit {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    (D₀ : Set D) (W₀ W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D)
    (D' : Set D) : Set w :=
  ⋃ n : ℕ, wStage D₀ W₀ W R I D' n

/-- Membership characterization for `nLimit`. -/
@[simp] theorem mem_nLimit_iff {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    {D₀ : Set D} {W₀ W : Set w} {R : SetRel w w} {I : Sig → w → SetRel D D}
    {D' : Set D} {d : D} :
    d ∈ nLimit D₀ W₀ W R I D' ↔ ∃ n : ℕ, d ∈ nStage D₀ W₀ W R I D' n := by
  unfold nLimit
  exact Set.mem_iUnion

/-- Membership characterization for `wLimit`. -/
@[simp] theorem mem_wLimit_iff {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    {D₀ : Set D} {W₀ W : Set w} {R : SetRel w w} {I : Sig → w → SetRel D D}
    {D' : Set D} {u : w} :
    u ∈ wLimit D₀ W₀ W R I D' ↔ ∃ n : ℕ, u ∈ wStage D₀ W₀ W R I D' n := by
  unfold wLimit
  exact Set.mem_iUnion

/-- Countability of `nLimit` when `D₀` and `W₀` are countable. -/
theorem countable_nLimit {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    [Countable Sig] {D₀ : Set D} {W₀ : Set w} (hD₀ : D₀.Countable) (hW₀ : W₀.Countable)
    (W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D) (D' : Set D) :
    (nLimit D₀ W₀ W R I D').Countable :=
  Set.countable_iUnion fun n ↦ countable_nStage hD₀ hW₀ W R I D' n

/-- Countability of `wLimit` when `D₀` and `W₀` are countable. -/
theorem countable_wLimit {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    [Countable Sig] {D₀ : Set D} {W₀ : Set w} (hD₀ : D₀.Countable) (hW₀ : W₀.Countable)
    (W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D) (D' : Set D) :
    (wLimit D₀ W₀ W R I D').Countable :=
  Set.countable_iUnion fun n ↦ countable_wStage hD₀ hW₀ W R I D' n

/-- The initial domain `D₀` is contained in `nLimit`. -/
theorem base_subset_nLimit {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    (D₀ : Set D) (W₀ W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D)
    (D' : Set D) :
    D₀ ⊆ nLimit D₀ W₀ W R I D' := fun d hd ↦
  mem_nLimit_iff.mpr ⟨0, by simp [hd]⟩

/-- The initial world set `W₀` is contained in `wLimit`. -/
theorem base_subset_wLimit {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    (D₀ : Set D) (W₀ W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D)
    (D' : Set D) :
    W₀ ⊆ wLimit D₀ W₀ W R I D' := fun u hu ↦
  mem_wLimit_iff.mpr ⟨0, by simp [hu]⟩

/-- `nLimit` is contained in `D₀ ∪ D'`. -/
theorem nLimit_subset {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    (D₀ : Set D) (W₀ W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D)
    (D' : Set D) :
    nLimit D₀ W₀ W R I D' ⊆ D₀ ∪ D' := by
  rintro d hd
  rcases mem_nLimit_iff.mp hd with ⟨n, hn⟩
  exact nStage_subset D₀ W₀ W R I D' n hn

/-- `wLimit` is contained in `W₀ ∪ W`. -/
theorem wLimit_subset {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    (D₀ : Set D) (W₀ W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D)
    (D' : Set D) :
    wLimit D₀ W₀ W R I D' ⊆ W₀ ∪ W := by
  rintro u hu
  rcases mem_wLimit_iff.mp hu with ⟨n, hn⟩
  exact wStage_subset D₀ W₀ W R I D' n hn

end Saturation

section TarskiVaughtAndLowenheimSkolem

/-- Updating a `D'`-valued assignment by an element of `D'` yields a `D'`-valued assignment. -/
theorem update_mem_of_mem {D : Type v} {D' : Set D} {g : ℕ → D}
    (hg : ∀ x : ℕ, g x ∈ D') {x : ℕ} {d : D} (hd : d ∈ D') (y : ℕ) :
    Function.update g x d y ∈ D' := by
  by_cases hxy : y = x
  · subst hxy; simpa using hd
  · simpa [Function.update_of_ne hxy] using hg y

/-- Tarski–Vaught test for constant-domain FML Kripke models: a sub-model agrees with the ambient
model on all formulas whenever it contains individual witnesses for satisfiable existentials and
world witnesses for satisfiable modal diamonds. -/
theorem tarskiVaught {w : Type u} {D : Type v} {Sig : Type r} {W W' : Set w} {R : SetRel w w}
    {I : Sig → w → SetRel D D} {D₀ D' : Set D} {g : ℕ → D} {u : w} {φ : Formula Sig}
    (hD : D' ⊆ D₀) (hW : W' ⊆ W) (hg : ∀ x : ℕ, g x ∈ D') (hu : u ∈ W')
    (hex : ∀ (u₀ : w) (g₀ : ℕ → D) (x : ℕ) (ψ : Formula Sig),
      u₀ ∈ W' → (∀ y : ℕ, g₀ y ∈ D') → (ψ.ex x).RelativeTruthD W R I D₀ g₀ u₀ →
        ∃ d ∈ D', ψ.RelativeTruthD W R I D₀ (Function.update g₀ x d) u₀)
    (hdia : ∀ (u₀ : w) (g₀ : ℕ → D) (ψ : Formula Sig),
      u₀ ∈ W' → (∀ y : ℕ, g₀ y ∈ D') → ψ.dia.RelativeTruthD W R I D₀ g₀ u₀ →
        ∃ v ∈ W', (u₀, v) ∈ R ∧ ψ.RelativeTruthD W R I D₀ g₀ v) :
    φ.RelativeTruthD W R I D₀ g u ↔ φ.RelativeTruthD W' R I D' g u := by
  induction φ generalizing g u with
  | atm r x y => simp only [relativeTruthD_atm]
  | neg φ ih =>
    simp only [relativeTruthD_neg]
    exact not_congr (ih hg hu)
  | and φ ψ ihφ ihψ =>
    simp only [relativeTruthD_and]
    exact and_congr (ihφ hg hu) (ihψ hg hu)
  | ex x φ ih =>
    constructor
    · intro h
      rcases hex u g x φ hu hg h with ⟨d, hd', hφ⟩
      rw [relativeTruthD_ex]
      exact ⟨d, hd', (ih (update_mem_of_mem hg hd') hu).mp hφ⟩
    · intro h
      rw [relativeTruthD_ex] at h ⊢
      rcases h with ⟨d, hd', hφ⟩
      exact ⟨d, hD hd', (ih (update_mem_of_mem hg hd') hu).mpr hφ⟩
  | dia φ ih =>
    constructor
    · intro h
      rcases hdia u g φ hu hg h with ⟨v, hv', huv, hφ⟩
      rw [relativeTruthD_dia]
      exact ⟨v, hv', huv, (ih hg hv').mp hφ⟩
    · intro h
      rw [relativeTruthD_dia] at h ⊢
      rcases h with ⟨v, hv', huv, hφ⟩
      exact ⟨v, hW hv', huv, (ih hg hv').mpr hφ⟩

/-- Elementary substructure relation $\langle W', R', I', D' \rangle \subseteq_E
\langle W, R, I, D_0 \rangle$ for constant-domain FML Kripke models. -/
def ElementarySubstructure {w : Type u} {D : Type v} {Sig : Type r}
    (W' : Set w) (R' : SetRel w w) (I' : Sig → w → SetRel D D) (D' : Set D)
    (W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D) (D₀ : Set D) : Prop :=
  W' ⊆ W ∧ D' ⊆ D₀ ∧
    ∀ (u : w) (g : ℕ → D) (φ : Formula Sig), u ∈ W' → (∀ x : ℕ, g x ∈ D') →
      (φ.RelativeTruthD W R I D₀ g u ↔ φ.RelativeTruthD W' R' I' D' g u)

/-- Definitional expansion of `ElementarySubstructure`. -/
lemma elementarySubstructure_def {w : Type u} {D : Type v} {Sig : Type r}
    (W' : Set w) (R' : SetRel w w) (I' : Sig → w → SetRel D D) (D' : Set D)
    (W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D) (D₀ : Set D) :
    ElementarySubstructure W' R' I' D' W R I D₀ =
      (W' ⊆ W ∧ D' ⊆ D₀ ∧
        ∀ (u : w) (g : ℕ → D) (φ : Formula Sig), u ∈ W' → (∀ x : ℕ, g x ∈ D') →
          (φ.RelativeTruthD W R I D₀ g u ↔ φ.RelativeTruthD W' R' I' D' g u)) := by
  unfold ElementarySubstructure
  rfl

/-- Characterization of `ElementarySubstructure`. -/
@[simp]
theorem elementarySubstructure_iff {w : Type u} {D : Type v} {Sig : Type r}
    (W' : Set w) (R' : SetRel w w) (I' : Sig → w → SetRel D D) (D' : Set D)
    (W : Set w) (R : SetRel w w) (I : Sig → w → SetRel D D) (D₀ : Set D) :
    ElementarySubstructure W' R' I' D' W R I D₀ ↔
      W' ⊆ W ∧ D' ⊆ D₀ ∧
        ∀ (u : w) (g : ℕ → D) (φ : Formula Sig), u ∈ W' → (∀ x : ℕ, g x ∈ D') →
          (φ.RelativeTruthD W R I D₀ g u ↔ φ.RelativeTruthD W' R' I' D' g u) := Iff.rfl

/-- For any assignment `g` ranging into `nLimit` and any formula `φ`, all values of `g` on the
free variables of `φ` already lie in some finite stage `nStage ... n`. -/
theorem all_free_in_nStage {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    {D₀ : Set D} {W₀ W : Set w} {R : SetRel w w} {I : Sig → w → SetRel D D}
    {D' : Set D} {g : ℕ → D} (hg : ∀ x : ℕ, g x ∈ nLimit D₀ W₀ W R I D')
    (φ : Formula Sig) :
    ∃ n : ℕ, ∀ x : ℕ, φ.isFree x → g x ∈ nStage D₀ W₀ W R I D' n := by
  have hfin : ∀ s : Finset ℕ,
      (∀ x ∈ s, ∃ n : ℕ, g x ∈ nStage D₀ W₀ W R I D' n) →
        ∃ n : ℕ, ∀ x ∈ s, g x ∈ nStage D₀ W₀ W R I D' n := by
    intro s hs
    induction s using Finset.induction with
    | empty => exact ⟨0, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨na, hna⟩ := hs a (Finset.mem_insert_self a s)
      obtain ⟨ns, hns⟩ := ih fun x hx ↦ hs x (Finset.mem_insert_of_mem hx)
      refine ⟨max na ns, fun x hx ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact nStage_mono D₀ W₀ W R I D' (le_max_left na ns) hna
      · exact nStage_mono D₀ W₀ W R I D' (le_max_right na ns) (hns x hxs)
  obtain ⟨n, hn⟩ := hfin φ.freeVars fun x _ ↦ mem_nLimit_iff.mp (hg x)
  exact ⟨n, fun x hx ↦ hn x (mem_freeVars_iff.mpr hx)⟩

/-- Shared stage bound for both Tarski–Vaught cases: given `u ∈ wLimit` and `g` into `nLimit`,
some finite stage `n` contains both `u` and the restriction of `g` on `φ`'s free variables. -/
theorem stageBound {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    {D₀ : Set D} {W₀ W : Set w} {R : SetRel w w} {I : Sig → w → SetRel D D}
    {D' : Set D} {u : w} {g : ℕ → D}
    (hu : u ∈ wLimit D₀ W₀ W R I D') (hg : ∀ x : ℕ, g x ∈ nLimit D₀ W₀ W R I D')
    (φ : Formula Sig) :
    ∃ n : ℕ,
      restrictAssign φ g ∈ restrictedAssigns φ (nStage D₀ W₀ W R I D' n) ∧
        u ∈ wStage D₀ W₀ W R I D' n := by
  rcases mem_wLimit_iff.mp hu with ⟨nw, hnw⟩
  rcases all_free_in_nStage hg φ with ⟨nd, hnd⟩
  refine ⟨max nw nd, ?_, wStage_mono D₀ W₀ W R I D' (le_max_left nw nd) hnw⟩
  exact restrictAssign_mem fun x hx ↦
    nStage_mono D₀ W₀ W R I D' (le_max_right nw nd) (hnd x hx)

/-- Existential witness preservation in the limit (`Tarski–Vaught`, existential case). -/
theorem ex_witness_in_limit {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    {D₀ : Set D} {W₀ W : Set w} {R : SetRel w w} {I : Sig → w → SetRel D D}
    {D' : Set D} {u : w} {g : ℕ → D} {x : ℕ} {φ : Formula Sig}
    (hu : u ∈ wLimit D₀ W₀ W R I D') (hg : ∀ y : ℕ, g y ∈ nLimit D₀ W₀ W R I D')
    (hex : (φ.ex x).RelativeTruthD W R I D' g u) :
    ∃ d ∈ nLimit D₀ W₀ W R I D',
      φ.RelativeTruthD W R I D' (Function.update g x d) u := by
  obtain ⟨n, hres, hwu⟩ := stageBound hu hg φ
  have h1 : (φ.ex x).RelativeTruthD W R I D' (unrestrict (restrictAssign φ g)) u := by
    refine (relativeTruthD_eq_of_eqOn_freeVars fun y hy ↦ ?_).mpr hex
    exact unrestrict_restrictAssign_of_isFree φ g ((isFree_ex y x φ).mp hy).1
  obtain ⟨d, hd⟩ := existentialWitness_exists h1
  have hspec := existentialWitness_spec hd
  have hφ : φ.RelativeTruthD W R I D' (Function.update g x d) u := by
    refine (relativeTruthD_eq_of_eqOn_freeVars fun y hy ↦ ?_).mp hspec.2
    by_cases hyx : y = x
    · subst hyx; simp
    · simp [Function.update_of_ne hyx, unrestrict_restrictAssign_of_isFree φ g hy]
  have hdn : d ∈ nStage D₀ W₀ W R I D' (n + 1) := by
    rw [nStage_succ]
    exact Or.inr ⟨φ, x, restrictAssign φ g, u, hwu, hres, hd⟩
  exact ⟨d, mem_nLimit_iff.mpr ⟨n + 1, hdn⟩, hφ⟩

/-- Modal witness preservation in the limit (`Tarski–Vaught`, diamond case). -/
theorem modal_witness_in_limit {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    {D₀ : Set D} {W₀ W : Set w} {R : SetRel w w} {I : Sig → w → SetRel D D}
    {D' : Set D} {u : w} {g : ℕ → D} {φ : Formula Sig}
    (hu : u ∈ wLimit D₀ W₀ W R I D') (hg : ∀ y : ℕ, g y ∈ nLimit D₀ W₀ W R I D')
    (hdia : φ.dia.RelativeTruthD W R I D' g u) :
    ∃ v ∈ wLimit D₀ W₀ W R I D', (u, v) ∈ R ∧ φ.RelativeTruthD W R I D' g v := by
  obtain ⟨n, hres, hwu⟩ := stageBound hu hg φ
  have h1 : φ.dia.RelativeTruthD W R I D' (unrestrict (restrictAssign φ g)) u := by
    refine (relativeTruthD_eq_of_eqOn_freeVars fun y hy ↦ ?_).mpr hdia
    exact unrestrict_restrictAssign_of_isFree φ g ((isFree_dia y φ).mp hy)
  obtain ⟨v, hv⟩ := modalWitness_exists h1
  have hspec := modalWitness_spec hv
  have hφ : φ.RelativeTruthD W R I D' g v := by
    refine (relativeTruthD_eq_of_eqOn_freeVars fun y hy ↦ ?_).mpr hspec.2.2
    exact (unrestrict_restrictAssign_of_isFree φ g hy).symm
  have hvn : v ∈ wStage D₀ W₀ W R I D' (n + 1) := by
    rw [wStage_succ]
    exact Or.inr ⟨φ, restrictAssign φ g, u, hwu, hres, hv⟩
  exact ⟨v, mem_wLimit_iff.mpr ⟨n + 1, hvn⟩, hspec.2.1, hφ⟩

/-- Elementary core (`𝒩_valid`): deep relative truth in the saturated countable model
`⟨wLimit, R, I, nLimit⟩` coincides with deep relative truth in `⟨W, R, I, D'⟩`. -/
theorem nLimit_valid {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    {D₀ D' : Set D} {W₀ W : Set w} {R : SetRel w w} {I : Sig → w → SetRel D D}
    {g : ℕ → D} {u : w} (hD : D₀ ⊆ D') (hW : W₀ ⊆ W)
    (hg : ∀ x : ℕ, g x ∈ nLimit D₀ W₀ W R I D') (hu : u ∈ wLimit D₀ W₀ W R I D')
    (φ : Formula Sig) :
    φ.RelativeTruthD W R I D' g u ↔
      φ.RelativeTruthD (wLimit D₀ W₀ W R I D') R I (nLimit D₀ W₀ W R I D') g u := by
  have hN : nLimit D₀ W₀ W R I D' ⊆ D' :=
    (nLimit_subset D₀ W₀ W R I D').trans (Set.union_subset hD Set.Subset.rfl)
  have hWl : wLimit D₀ W₀ W R I D' ⊆ W :=
    (wLimit_subset D₀ W₀ W R I D').trans (Set.union_subset hW Set.Subset.rfl)
  refine tarskiVaught hN hWl hg hu ?_ ?_
  · intro u₀ g₀ x ψ hu₀ hg₀ hex
    exact ex_witness_in_limit hu₀ hg₀ hex
  · intro u₀ g₀ ψ hu₀ hg₀ hdia
    exact modal_witness_in_limit hu₀ hg₀ hdia

/-- The saturated pair `(wLimit, nLimit)` forms an elementary substructure of `⟨W, R, I, D'⟩`. -/
theorem elementarySubstructure_wLimit_nLimit {w : Type u} {D : Type v} {Sig : Type r}
    [Nonempty D] {D₀ D' : Set D} {W₀ W : Set w} {R : SetRel w w} {I : Sig → w → SetRel D D}
    (hD : D₀ ⊆ D') (hW : W₀ ⊆ W) :
    ElementarySubstructure
      (wLimit D₀ W₀ W R I D') R I (nLimit D₀ W₀ W R I D') W R I D' := by
  refine ⟨?_, ?_, fun u g φ hu hg ↦ nLimit_valid hD hW hg hu φ⟩
  · exact (wLimit_subset D₀ W₀ W R I D').trans (Set.union_subset hW Set.Subset.rfl)
  · exact (nLimit_subset D₀ W₀ W R I D').trans (Set.union_subset hD Set.Subset.rfl)

/-- Countable downward Löwenheim–Skolem theorem for constant-domain FML Kripke models:
any initial countable `D₀ ⊆ D'` and `W₀ ⊆ W` extend to a countable elementary sub-model
`⟨W', R, I, N⟩` preserving deep relative truth for all formulas, `N`-valued assignments, and
worlds in `W'`. -/
theorem downwardLowenheimSkolem {w : Type u} {D : Type v} {Sig : Type r} [Countable Sig]
    {D₀ D' : Set D} {W₀ W : Set w} (R : SetRel w w) (I : Sig → w → SetRel D D)
    (hD : D₀ ⊆ D') (hW : W₀ ⊆ W) (hcD : D₀.Countable) (hcW : W₀.Countable) :
    ∃ (N : Set D) (W' : Set w),
      D₀ ⊆ N ∧ N ⊆ D' ∧ N.Countable ∧
      W₀ ⊆ W' ∧ W' ⊆ W ∧ W'.Countable ∧
      ∀ (g : ℕ → D) (φ : Formula Sig) (u : w),
        u ∈ W' → (∀ x : ℕ, g x ∈ N) →
          (φ.RelativeTruthD W R I D' g u ↔ φ.RelativeTruthD W' R I N g u) := by
  by_cases hne : Nonempty D
  · refine ⟨nLimit D₀ W₀ W R I D', wLimit D₀ W₀ W R I D',
      base_subset_nLimit D₀ W₀ W R I D', ?_, countable_nLimit hcD hcW W R I D',
      base_subset_wLimit D₀ W₀ W R I D', ?_, countable_wLimit hcD hcW W R I D',
      fun g φ u hu hg ↦ nLimit_valid hD hW hg hu φ⟩
    · exact (nLimit_subset D₀ W₀ W R I D').trans (Set.union_subset hD Set.Subset.rfl)
    · exact (wLimit_subset D₀ W₀ W R I D').trans (Set.union_subset hW Set.Subset.rfl)
  · refine ⟨∅, W₀, ?_, Set.empty_subset D', Set.countable_empty, Set.Subset.rfl, hW, hcW,
      fun g ↦ False.elim (hne ⟨g 0⟩)⟩
    intro d _
    exact False.elim (hne ⟨d⟩)

end TarskiVaughtAndLowenheimSkolem

end Papers.arxiv_2607_10880
