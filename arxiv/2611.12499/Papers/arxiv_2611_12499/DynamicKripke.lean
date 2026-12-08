module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fernández-Duque, "Dynamic Topological
   Completeness for $\mathbb R^2$", arXiv:2611.12499, https://arxiv.org/abs/2611.12499v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2611_12499.Prerequisites.Logic.Modal.DynamicTopological

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Finite.Basic

/-!
# Dynamic Kripke Frames, Limit Maps, and Stratification

Formalization of Section 3 (limit maps for $R$-monotone sequences) and Section 4 (dynamic Kripke
frames and the stratification theorem) of David Fern\'andez-Duque, *Dynamic Topological
Completeness for $\mathbb R^2$* (`arXiv:2611.12499`):

- **Limit maps on locally finite preorders (`DTLR2.tex` Section 3)**: For any locally finite
  preorder $(W, R)$, every $R$-monotone sequence $\{w_n\}_{n=0}^\infty$ can be assigned a limit
  $w = \lim_{n\to\infty} w_n \in \{w_n : n \in \mathbb{N}\}$ satisfying $R w_n w$ for all $n$ and
  $R w w_n$ for all sufficiently large $n$.
- **Stratification Theorem (`DTLR2.tex` Section 4)**: Given a locally finite dynamic Kripke
  model $M = (W, R, g, V)$ and a base world $w_* \in W$, the stratified model
  $\tilde M = (\tilde W, \tilde R, \tilde g, \tilde V)$ is a locally finite dynamic preorder model
  equipped with a limit map commuting with $\tilde g$, and satisfying
  $\tilde w_* \models_{\tilde M} \varphi \iff w_* \models_M \varphi$ for every $\mathbf{DTL}$
  formula $\varphi$.

## Main declarations

- `Papers.arxiv_2611_12499.IsRMonotoneSeq`: $R$-monotone sequences $\mathbb{N} \to W$.
- `Papers.arxiv_2611_12499.HasLimitMap`: Mints limit-map specification on $(W, R)$.
- `Papers.arxiv_2611_12499.exists_limitMap_of_isLocallyFinite`: existence of limit maps on
  locally finite preorders.
- `Papers.arxiv_2611_12499.HasCommutingLimits`: limit maps commuting with $g$.
- `Papers.arxiv_2611_12499.StratifiedWorld`, `stratifiedRel`, `stratifiedG`, `stratifiedVal`,
  `stratifiedLim`, `basePoint`: components of the stratified dynamic Kripke model.
- `Papers.arxiv_2611_12499.stratified_satisfies_iff`: modal/temporal truth preservation.
- `Papers.arxiv_2611_12499.stratification_theorem`: full Section 4 stratification theorem.
-/

@[expose] public section

namespace Papers.arxiv_2611_12499

section LimitMaps

open DTLFormula

/-- A sequence `w : ℕ → W` is `R`-monotone if `R (w n) (w (n + 1))` holds for every `n`. -/
def IsRMonotoneSeq {W : Type*} (R : W → W → Prop) (w : ℕ → W) : Prop :=
  ∀ n : ℕ, R (w n) (w (n + 1))

/-- Definitional unfolding of `IsRMonotoneSeq`. -/
lemma isRMonotoneSeq_def {W : Type*} (R : W → W → Prop) (w : ℕ → W) :
    IsRMonotoneSeq R w = ∀ n : ℕ, R (w n) (w (n + 1)) := rfl

/-- Characterization of `IsRMonotoneSeq`. -/
@[simp, grind =] lemma isRMonotoneSeq_iff {W : Type*} (R : W → W → Prop) (w : ℕ → W) :
    IsRMonotoneSeq R w ↔ ∀ n : ℕ, R (w n) (w (n + 1)) := Iff.rfl

/-- An `R`-monotone sequence on a preorder satisfies `R (w m) (w n)` whenever `m ≤ n`. -/
theorem IsRMonotoneSeq.rel_of_le {W : Type*} {R : W → W → Prop} [IsPreorder W R]
    {w : ℕ → W} (hw : IsRMonotoneSeq R w) {m n : ℕ} (hmn : m ≤ n) : R (w m) (w n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction k with
  | zero => exact Std.Refl.refl (w m)
  | succ k ih => exact IsTrans.trans (w m) (w (m + k)) (w (m + k + 1)) ih (hw (m + k))

/-- A map `lim : (ℕ → W) → W` is a Mints limit map for `R` if for every `R`-monotone sequence
`w`, `lim w` lies in the range of `w`, dominates every `w n`, and is dominated by all
sufficiently late `w n`. -/
def HasLimitMap {W : Type*} (R : W → W → Prop) (lim : (ℕ → W) → W) : Prop :=
  ∀ w : ℕ → W, IsRMonotoneSeq R w →
    lim w ∈ Set.range w ∧ (∀ n : ℕ, R (w n) (lim w)) ∧
      ∃ N : ℕ, ∀ n ≥ N, R (lim w) (w n)

/-- Definitional unfolding of `HasLimitMap`. -/
lemma hasLimitMap_def {W : Type*} (R : W → W → Prop) (lim : (ℕ → W) → W) :
    HasLimitMap R lim =
      (∀ w : ℕ → W, IsRMonotoneSeq R w →
        lim w ∈ Set.range w ∧ (∀ n : ℕ, R (w n) (lim w)) ∧
          ∃ N : ℕ, ∀ n ≥ N, R (lim w) (w n)) := rfl

/-- Characterization of `HasLimitMap`. -/
lemma hasLimitMap_iff {W : Type*} (R : W → W → Prop) (lim : (ℕ → W) → W) :
    HasLimitMap R lim ↔
      ∀ w : ℕ → W, IsRMonotoneSeq R w →
        lim w ∈ Set.range w ∧ (∀ n : ℕ, R (w n) (lim w)) ∧
          ∃ N : ℕ, ∀ n ≥ N, R (lim w) (w n) := Iff.rfl

/-- Under `HasLimitMap R lim`, the limit of an `R`-monotone sequence belongs to its range. -/
theorem HasLimitMap.mem_range {W : Type*} {R : W → W → Prop} {lim : (ℕ → W) → W}
    (hlim : HasLimitMap R lim) {w : ℕ → W} (hw : IsRMonotoneSeq R w) :
    lim w ∈ Set.range w :=
  (hlim w hw).1

/-- Under `HasLimitMap R lim`, every term `w n` of an `R`-monotone sequence relates to `lim w`. -/
theorem HasLimitMap.rel_limit {W : Type*} {R : W → W → Prop} {lim : (ℕ → W) → W}
    (hlim : HasLimitMap R lim) {w : ℕ → W} (hw : IsRMonotoneSeq R w) (n : ℕ) :
    R (w n) (lim w) :=
  (hlim w hw).2.1 n

/-- Under `HasLimitMap R lim`, `lim w` relates to `w n` for all sufficiently large `n`. -/
theorem HasLimitMap.eventually_limit_rel {W : Type*} {R : W → W → Prop}
    {lim : (ℕ → W) → W} (hlim : HasLimitMap R lim) {w : ℕ → W} (hw : IsRMonotoneSeq R w) :
    ∃ N : ℕ, ∀ n ≥ N, R (lim w) (w n) :=
  (hlim w hw).2.2

/-- Every locally finite preorder `(W, R)` admits a limit map `lim : (ℕ → W) → W`. -/
theorem exists_limitMap_of_isLocallyFinite {W : Type*} (R : W → W → Prop) [IsPreorder W R]
    (hlf : IsLocallyFinite R) : ∃ lim : (ℕ → W) → W, HasLimitMap R lim := by
  classical
  have hex : ∀ w : ℕ → W, IsRMonotoneSeq R w →
      ∃ u : W, u ∈ Set.range w ∧ (∀ n : ℕ, R (w n) u) ∧
        ∃ N : ℕ, ∀ n ≥ N, R u (w n) := by
    intro w hw
    have hfin : Finite {v : W // R (w 0) v} := (hlf (w 0)).to_subtype
    let f : ℕ → {v : W // R (w 0) v} := fun n ↦ ⟨w n, hw.rel_of_le (Nat.zero_le n)⟩
    obtain ⟨u, huFin⟩ := Finite.exists_infinite_fiber f
    have hu : (f ⁻¹' {u}).Infinite := Set.infinite_coe_iff.mp huFin
    obtain ⟨N, hN⟩ := hu.nonempty
    have hNu : w N = u.1 := congrArg Subtype.val hN
    refine ⟨u.1, ⟨N, hNu⟩, fun n ↦ ?_, N, fun n hn ↦ ?_⟩
    · have hgt : ∃ k > n, w k = u.1 := by
        by_contra hne
        push Not at hne
        have hsub : f ⁻¹' {u} ⊆ ↑(Finset.range (n + 1)) := by
          intro k hk
          simp only [Set.mem_preimage, Set.mem_singleton_iff] at hk
          have hk' : w k = u.1 := congrArg Subtype.val hk
          have hle : k ≤ n := Nat.le_of_not_gt fun hgt ↦ hne k hgt hk'
          simpa [Finset.mem_coe, Finset.mem_range] using Nat.lt_succ_of_le hle
        exact hu ((Finset.range (n + 1)).finite_toSet.subset hsub)
      obtain ⟨k, hnk, hku⟩ := hgt
      simpa [hku] using hw.rel_of_le (Nat.le_of_lt hnk)
    · simpa [hNu] using hw.rel_of_le hn
  refine ⟨fun w ↦ if hw : IsRMonotoneSeq R w then (hex w hw).choose else w 0, fun w hw ↦ ?_⟩
  dsimp only
  split_ifs
  exact (hex w hw).choose_spec

/-- A limit map `lim` commutes with `g` if `HasLimitMap R lim` holds and `g (lim w) = lim (g ∘ w)`
for every `R`-monotone sequence `w`. -/
def HasCommutingLimits {W : Type*} (R : W → W → Prop) (g : W → W)
    (lim : (ℕ → W) → W) : Prop :=
  HasLimitMap R lim ∧
    ∀ w : ℕ → W, IsRMonotoneSeq R w → g (lim w) = lim (fun n ↦ g (w n))

/-- Definitional unfolding of `HasCommutingLimits`. -/
lemma hasCommutingLimits_def {W : Type*} (R : W → W → Prop) (g : W → W)
    (lim : (ℕ → W) → W) :
    HasCommutingLimits R g lim =
      (HasLimitMap R lim ∧
        ∀ w : ℕ → W, IsRMonotoneSeq R w → g (lim w) = lim (fun n ↦ g (w n))) := rfl

/-- Characterization of `HasCommutingLimits`. -/
lemma hasCommutingLimits_iff {W : Type*} (R : W → W → Prop) (g : W → W)
    (lim : (ℕ → W) → W) :
    HasCommutingLimits R g lim ↔
      HasLimitMap R lim ∧
        ∀ w : ℕ → W, IsRMonotoneSeq R w → g (lim w) = lim (fun n ↦ g (w n)) := Iff.rfl

end LimitMaps

section Stratification

open DTLFormula

/-- A world of the stratified Kripke frame built from `(W, R, g)` at base point `w₀`:
a finite non-empty chain `(w_0, ..., w_n)` with `R w₀ w_0` and `R (g w_i) w_{i+1}`. -/
structure StratifiedWorld {W : Type*} (R : W → W → Prop) (g : W → W) (w₀ : W) where
  /-- Length index `n` (the sequence has `n + 1` entries). -/
  level : ℕ
  /-- Underlying tuple `(w_0, ..., w_n)`. -/
  seq : Fin (level + 1) → W
  /-- Initial accessibility condition `R w₀ w_0`. -/
  head_rel : R w₀ (seq 0)
  /-- Step accessibility condition `R (g w_i) w_{i+1}`. -/
  step_rel : ∀ i : Fin level, R (g (seq i.castSucc)) (seq i.succ)

namespace StratifiedWorld

variable {W : Type*} {R : W → W → Prop} {g : W → W} {w₀ : W}

/-- Extensionality for `StratifiedWorld` along equal levels and pointwise equal sequences. -/
theorem ext_seq {x y : StratifiedWorld R g w₀} (hl : x.level = y.level)
    (hs : ∀ i : Fin (x.level + 1),
      x.seq i = y.seq (Fin.cast (congrArg (· + 1) hl) i)) : x = y := by
  cases x
  cases y
  simp only at hl
  subst hl
  simp only [Fin.cast_refl] at hs
  congr
  funext i
  exact hs i

/-- The final world `w_n` of a stratified tuple `(w_0, ..., w_n)`. -/
def last (x : StratifiedWorld R g w₀) : W :=
  x.seq (Fin.last x.level)

/-- Definitional equation for `StratifiedWorld.last`. -/
lemma last_def (x : StratifiedWorld R g w₀) : x.last = x.seq (Fin.last x.level) := rfl

/-- Natural-number-indexed coordinate projection (clamped to `x.last` beyond `x.level`). -/
def coord (x : StratifiedWorld R g w₀) (j : ℕ) : W :=
  if hj : j ≤ x.level then x.seq ⟨j, Nat.lt_succ_of_le hj⟩ else x.last

/-- `coord` at an index `j ≤ x.level`. -/
lemma coord_of_le {x : StratifiedWorld R g w₀} {j : ℕ} (hj : j ≤ x.level) :
    x.coord j = x.seq ⟨j, Nat.lt_succ_of_le hj⟩ := by
  dsimp only [coord]
  split_ifs
  rfl

/-- `coord` at `x.level` equals `x.last`. -/
@[simp] lemma coord_level (x : StratifiedWorld R g w₀) : x.coord x.level = x.last := by
  rw [coord_of_le le_rfl]
  rfl

/-- Extensionality for `StratifiedWorld` along equal levels and `coord` equality. -/
theorem ext_coord {x y : StratifiedWorld R g w₀} (hl : x.level = y.level)
    (hc : ∀ j : ℕ, j ≤ x.level → x.coord j = y.coord j) : x = y := by
  refine ext_seq hl fun i ↦ ?_
  have hi : i.1 ≤ x.level := Nat.lt_succ_iff.mp i.isLt
  have h1 := x.coord_of_le hi
  have h2 := y.coord_of_le (show i.1 ≤ y.level by omega)
  have heq := hc i.1 hi
  rw [h1, h2] at heq
  exact heq

/-- Truncate a stratified world `x` to prefix level `m ≤ x.level`. -/
def truncate (x : StratifiedWorld R g w₀) (m : ℕ) (hm : m ≤ x.level) :
    StratifiedWorld R g w₀ where
  level := m
  seq i := x.seq (Fin.castLE (Nat.succ_le_succ hm) i)
  head_rel := x.head_rel
  step_rel i := x.step_rel (Fin.castLE hm i)

@[simp] lemma truncate_level (x : StratifiedWorld R g w₀) {m : ℕ} (hm : m ≤ x.level) :
    (x.truncate m hm).level = m := rfl

@[simp] lemma truncate_seq (x : StratifiedWorld R g w₀) {m : ℕ} (hm : m ≤ x.level)
    (i : Fin (m + 1)) :
    (x.truncate m hm).seq i = x.seq (Fin.castLE (Nat.succ_le_succ hm) i) := rfl

lemma truncate_coord_of_le (x : StratifiedWorld R g w₀) {m j : ℕ} (hm : m ≤ x.level)
    (hj : j ≤ m) : (x.truncate m hm).coord j = x.coord j := by
  rw [coord_of_le (show j ≤ (x.truncate m hm).level from hj), coord_of_le (hj.trans hm)]
  rfl

/-- Replace the last entry of a stratified world `x` with an `R`-successor `v` of `x.last`. -/
def replaceLast [IsTrans W R] (x : StratifiedWorld R g w₀) (v : W) (hxv : R x.last v) :
    StratifiedWorld R g w₀ where
  level := x.level
  seq i := if i = Fin.last x.level then v else x.seq i
  head_rel := by
    by_cases h0 : (0 : Fin (x.level + 1)) = Fin.last x.level
    · have hlast0 : x.last = x.seq 0 := by
        simp [last, ← h0]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)]
      exact IsTrans.trans w₀ (x.seq 0) v x.head_rel (hlast0 ▸ hxv)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
      exact x.head_rel
  step_rel i := by
    have hcast : i.castSucc ≠ Fin.last x.level := by
      intro h
      have hv : i.1 = x.level := by simpa [Fin.ext_iff] using h
      omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcast)]
    by_cases hsucc : i.succ = Fin.last x.level
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsucc h)]
      have hxsucc : x.seq i.succ = x.last := by simp [last, hsucc]
      exact IsTrans.trans (g (x.seq i.castSucc)) x.last v (hxsucc ▸ x.step_rel i) hxv
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsucc)]
      exact x.step_rel i

@[simp] lemma replaceLast_level [IsTrans W R] (x : StratifiedWorld R g w₀) (v : W)
    (hxv : R x.last v) : (x.replaceLast v hxv).level = x.level := rfl

@[simp] lemma replaceLast_last [IsTrans W R] (x : StratifiedWorld R g w₀) (v : W)
    (hxv : R x.last v) : (x.replaceLast v hxv).last = v := by
  simp [last, replaceLast]

end StratifiedWorld

section StratifiedOps

variable {W : Type*} {R : W → W → Prop} {g : W → W} {w₀ : W}

/-- Accessibility relation `R̃` on `StratifiedWorld R g w₀`: two tuples are related iff they
have the same level and are componentwise `R`-related. -/
def stratifiedRel (R : W → W → Prop) (g : W → W) (w₀ : W)
    (x y : StratifiedWorld R g w₀) : Prop :=
  ∃ h : x.level = y.level,
    ∀ i : Fin (x.level + 1), R (x.seq i) (y.seq (Fin.cast (congrArg (· + 1) h) i))

/-- Definitional unfolding of `stratifiedRel`. -/
lemma stratifiedRel_def (x y : StratifiedWorld R g w₀) :
    stratifiedRel R g w₀ x y =
      (∃ h : x.level = y.level,
        ∀ i : Fin (x.level + 1),
          R (x.seq i) (y.seq (Fin.cast (congrArg (· + 1) h) i))) := rfl

/-- Characterization of `stratifiedRel`. -/
lemma stratifiedRel_iff {x y : StratifiedWorld R g w₀} :
    stratifiedRel R g w₀ x y ↔
      ∃ h : x.level = y.level,
        ∀ i : Fin (x.level + 1),
          R (x.seq i) (y.seq (Fin.cast (congrArg (· + 1) h) i)) := Iff.rfl

/-- Accessibility in `stratifiedRel` implies equality of levels. -/
lemma stratifiedRel.level_eq {x y : StratifiedWorld R g w₀} (h : stratifiedRel R g w₀ x y) :
    x.level = y.level := h.1

/-- Accessibility in `stratifiedRel` implies accessibility on the final coordinates. -/
lemma stratifiedRel.last_rel {x y : StratifiedWorld R g w₀} (h : stratifiedRel R g w₀ x y) :
    R x.last y.last := by
  obtain ⟨hl, hrel⟩ := h
  have hlast : Fin.cast (congrArg (· + 1) hl) (Fin.last x.level) = Fin.last y.level := by
    ext
    simp
  simpa [StratifiedWorld.last, hlast] using hrel (Fin.last x.level)

/-- `stratifiedRel` is a preorder whenever `R` is a preorder. -/
theorem stratifiedRel_isPreorder [IsPreorder W R] :
    IsPreorder (StratifiedWorld R g w₀) (stratifiedRel R g w₀) where
  refl x := ⟨rfl, fun i ↦ Std.Refl.refl (x.seq i)⟩
  trans x y z hxy hyz := by
    obtain ⟨h1, r1⟩ := hxy
    obtain ⟨h2, r2⟩ := hyz
    refine ⟨h1.trans h2, fun i ↦ ?_⟩
    have hcast :
        Fin.cast (congrArg (· + 1) h2) (Fin.cast (congrArg (· + 1) h1) i) =
          Fin.cast (congrArg (· + 1) (h1.trans h2)) i := rfl
    exact IsTrans.trans _ _ _ (r1 i) (hcast ▸ r2 (Fin.cast (congrArg (· + 1) h1) i))

/-- `stratifiedRel` is locally finite whenever `R` is locally finite. -/
theorem stratifiedRel_isLocallyFinite (hlf : IsLocallyFinite R) :
    IsLocallyFinite (stratifiedRel R g w₀) := by
  intro x
  have hfinPi : Finite (∀ i : Fin (x.level + 1), {w : W // R (x.seq i) w}) := by
    have : ∀ i : Fin (x.level + 1), Finite {w : W // R (x.seq i) w} :=
      fun i ↦ (hlf (x.seq i)).to_subtype
    infer_instance
  let embed : {y : StratifiedWorld R g w₀ // stratifiedRel R g w₀ x y} →
      (∀ i : Fin (x.level + 1), {w : W // R (x.seq i) w}) :=
    fun y i ↦ ⟨y.1.seq (Fin.cast (congrArg (· + 1) y.2.1) i), y.2.2 i⟩
  have hinj : Function.Injective embed := by
    intro y₁ y₂ heq
    apply Subtype.ext
    have h12 : y₁.1.level = y₂.1.level := y₁.2.1.symm.trans y₂.2.1
    refine StratifiedWorld.ext_seq h12 fun j ↦ ?_
    let i : Fin (x.level + 1) := Fin.cast (congrArg (· + 1) y₁.2.1.symm) j
    have hval := congrArg Subtype.val (congrFun heq i)
    dsimp [embed] at hval
    have hi1 : Fin.cast (congrArg (· + 1) y₁.2.1) i = j := by
      ext; simp [i]
    have hi2 : Fin.cast (congrArg (· + 1) y₂.2.1) i =
        Fin.cast (congrArg (· + 1) h12) j := by
      ext; simp [i]
    simpa [hi1, hi2] using hval
  exact Finite.of_injective embed hinj

/-- Replacing the last entry of `x` with `v` (`R x.last v`) yields an `R̃`-successor of `x`. -/
lemma stratifiedRel_replaceLast [IsPreorder W R] (x : StratifiedWorld R g w₀) (v : W)
    (hxv : R x.last v) : stratifiedRel R g w₀ x (x.replaceLast v hxv) := by
  refine ⟨rfl, fun i ↦ ?_⟩
  dsimp [StratifiedWorld.replaceLast]
  by_cases hi : i = Fin.last x.level
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
    simpa [StratifiedWorld.last, hi] using hxv
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
    exact Std.Refl.refl (x.seq i)

/-- The dynamic map `g̃` on `StratifiedWorld R g w₀`, appending `g x.last` to `x.seq`. -/
def stratifiedG [Std.Refl R] (x : StratifiedWorld R g w₀) : StratifiedWorld R g w₀ where
  level := x.level + 1
  seq := Fin.snoc x.seq (g x.last)
  head_rel := by
    rw [show (0 : Fin (x.level + 2)) = (0 : Fin (x.level + 1)).castSucc from rfl,
      Fin.snoc_castSucc]
    exact x.head_rel
  step_rel i := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Fin.snoc_castSucc,
        show (Fin.last x.level).succ = Fin.last (x.level + 1) from rfl, Fin.snoc_last]
      exact Std.Refl.refl (g x.last)
    · rw [show j.castSucc.castSucc = j.castSucc.castSucc from rfl,
        show j.castSucc.succ = j.succ.castSucc from rfl]
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact x.step_rel j

@[simp] lemma stratifiedG_level [Std.Refl R] (x : StratifiedWorld R g w₀) :
    (stratifiedG x).level = x.level + 1 := rfl

@[simp] lemma stratifiedG_last [Std.Refl R] (x : StratifiedWorld R g w₀) :
    (stratifiedG x).last = g x.last := by
  dsimp only [StratifiedWorld.last, stratifiedG]
  rw [Fin.snoc_last]

lemma stratifiedG_coord_le [Std.Refl R] (x : StratifiedWorld R g w₀) {j : ℕ}
    (hj : j ≤ x.level) : (stratifiedG x).coord j = x.coord j := by
  have hj' : j ≤ (stratifiedG x).level := by
    rw [stratifiedG_level]
    exact Nat.le_succ_of_le hj
  rw [StratifiedWorld.coord_of_le hj', StratifiedWorld.coord_of_le hj]
  dsimp only [stratifiedG]
  rw [show (⟨j, Nat.lt_succ_of_le hj'⟩ : Fin (x.level + 2)) =
    (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (x.level + 1)).castSucc from rfl, Fin.snoc_castSucc]

lemma stratifiedG_coord_succ [Std.Refl R] (x : StratifiedWorld R g w₀) :
    (stratifiedG x).coord (x.level + 1) = g (x.coord x.level) := by
  rw [← stratifiedG_level x, StratifiedWorld.coord_level, stratifiedG_last,
    StratifiedWorld.coord_level]

/-- Iterating `stratifiedG` commutes with taking the final entry `last`. -/
lemma stratifiedG_iterate_last [Std.Refl R] (x : StratifiedWorld R g w₀) (n : ℕ) :
    ((stratifiedG (R := R) (g := g) (w₀ := w₀))^[n] x).last = g^[n] x.last := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply' (stratifiedG (R := R) (g := g) (w₀ := w₀)),
      stratifiedG_last, ih, ← Function.iterate_succ_apply' g]

/-- Coordinatewise characterization of `stratifiedRel`. -/
lemma stratifiedRel_iff_coord {x y : StratifiedWorld R g w₀} :
    stratifiedRel R g w₀ x y ↔
      x.level = y.level ∧ ∀ j : ℕ, j ≤ x.level → R (x.coord j) (y.coord j) := by
  constructor
  · rintro ⟨hl, hrel⟩
    refine ⟨hl, fun j hj ↦ ?_⟩
    rw [x.coord_of_le hj, y.coord_of_le (hl ▸ hj)]
    exact hrel ⟨j, Nat.lt_succ_of_le hj⟩
  · rintro ⟨hl, hcoord⟩
    refine ⟨hl, fun i ↦ ?_⟩
    have hi : i.1 ≤ x.level := Nat.lt_succ_iff.mp i.isLt
    have h := hcoord i.1 hi
    rwa [x.coord_of_le hi, y.coord_of_le (hl ▸ hi)] at h

/-- `stratifiedG` is `stratifiedRel`-monotone whenever `g` is `R`-monotone. -/
theorem stratifiedG_mono [Std.Refl R] (hg : ∀ u v, R u v → R (g u) (g v))
    {x y : StratifiedWorld R g w₀} (hxy : stratifiedRel R g w₀ x y) :
    stratifiedRel R g w₀ (stratifiedG x) (stratifiedG y) := by
  obtain ⟨hl, hcoord⟩ := stratifiedRel_iff_coord.mp hxy
  rw [stratifiedRel_iff_coord]
  refine ⟨by rw [stratifiedG_level, stratifiedG_level, hl], fun j hj ↦ ?_⟩
  rw [stratifiedG_level] at hj
  rcases Nat.lt_or_eq_of_le hj with hlt | rfl
  · have hj_le : j ≤ x.level := Nat.lt_succ_iff.mp hlt
    rw [stratifiedG_coord_le x hj_le, stratifiedG_coord_le y (hl ▸ hj_le)]
    exact hcoord j hj_le
  · rw [stratifiedG_coord_succ, hl, stratifiedG_coord_succ, ← hl]
    exact hg _ _ (hcoord x.level le_rfl)

/-- Truncating `stratifiedG x` to level `m ≤ x.level` equals truncating `x` to `m`. -/
lemma truncate_stratifiedG [Std.Refl R] (x : StratifiedWorld R g w₀) {m : ℕ}
    (hm : m ≤ x.level) :
    (stratifiedG x).truncate m (by rw [stratifiedG_level]; exact Nat.le_succ_of_le hm) =
      x.truncate m hm := by
  refine StratifiedWorld.ext_coord rfl fun j hj ↦ ?_
  have hj_le : j ≤ m := hj
  rw [StratifiedWorld.truncate_coord_of_le _ _ hj_le,
    StratifiedWorld.truncate_coord_of_le _ _ hj_le]
  exact stratifiedG_coord_le x (hj_le.trans hm)

/-- Stratified valuation `Ṽ p = {x | x.last ∈ V p}`. -/
def stratifiedVal {P : Type*} (V : P → Set W) (p : P) : Set (StratifiedWorld R g w₀) :=
  {x | x.last ∈ V p}

/-- Characterization of `stratifiedVal`. -/
@[simp, grind =] lemma mem_stratifiedVal {P : Type*} (V : P → Set W) (p : P)
    (x : StratifiedWorld R g w₀) : x ∈ stratifiedVal V p ↔ x.last ∈ V p := Iff.rfl

/-- Base point `(w₀)` in `StratifiedWorld R g w₀`. -/
def basePoint [Std.Refl R] (w₀ : W) : StratifiedWorld R g w₀ where
  level := 0
  seq _ := w₀
  head_rel := Std.Refl.refl w₀
  step_rel i := Fin.elim0 i

@[simp] lemma basePoint_level [Std.Refl R] (w₀ : W) :
    (basePoint (R := R) (g := g) w₀).level = 0 := rfl

@[simp] lemma basePoint_last [Std.Refl R] (w₀ : W) :
    (basePoint (R := R) (g := g) w₀).last = w₀ := rfl

/-! ### Commuting limit map on `StratifiedWorld` -/

private lemma level_eq_of_isRMonotone {s : ℕ → StratifiedWorld R g w₀}
    (hs : IsRMonotoneSeq (stratifiedRel R g w₀) s) (k : ℕ) :
    (s k).level = (s 0).level := by
  induction k with
  | zero => rfl
  | succ k ih => exact (hs k).level_eq.symm.trans ih

private lemma truncate_seq_isRMonotone {s : ℕ → StratifiedWorld R g w₀}
    (hs : IsRMonotoneSeq (stratifiedRel R g w₀) s) {m : ℕ} (hm : m ≤ (s 0).level) :
    IsRMonotoneSeq (stratifiedRel R g w₀)
      (fun k ↦ (s k).truncate m (by rw [level_eq_of_isRMonotone hs k]; exact hm)) := by
  intro k
  obtain ⟨_, hcoord⟩ := stratifiedRel_iff_coord.mp (hs k)
  rw [stratifiedRel_iff_coord]
  refine ⟨rfl, fun j hj ↦ ?_⟩
  have hj_le : j ≤ m := hj
  rw [StratifiedWorld.truncate_coord_of_le _ _ hj_le,
    StratifiedWorld.truncate_coord_of_le _ _ hj_le]
  exact hcoord j (hj_le.trans (by rw [level_eq_of_isRMonotone hs k]; exact hm))

private lemma iterate_stratifiedG_truncate [Std.Refl R] (d : ℕ)
    (x : StratifiedWorld R g w₀) (m : ℕ) (hlev : x.level = m + d)
    (htail : ∀ i : ℕ, m ≤ i → i < x.level → x.coord (i + 1) = g (x.coord i)) :
    (stratifiedG (R := R) (g := g) (w₀ := w₀))^[d] (x.truncate m (by omega)) = x := by
  induction d generalizing x with
  | zero =>
    have hm : m = x.level := by omega
    refine StratifiedWorld.ext_coord hm fun j hj ↦ ?_
    simp only [Function.iterate_zero, id_eq]
    exact x.truncate_coord_of_le (by omega) hj
  | succ d ih =>
    let y : StratifiedWorld R g w₀ := x.truncate (m + d) (by omega)
    have hy_lev : y.level = m + d := rfl
    have hy_trunc : y.truncate m (by omega) = x.truncate m (by omega) := by
      refine StratifiedWorld.ext_coord rfl fun j hj ↦ ?_
      have hj_le : j ≤ m := hj
      rw [y.truncate_coord_of_le (by omega) hj_le, x.truncate_coord_of_le (by omega) hj_le]
      exact x.truncate_coord_of_le (by omega) (by omega)
    have hy_tail : ∀ i : ℕ, m ≤ i → i < y.level → y.coord (i + 1) = g (y.coord i) := by
      intro i hmi hid
      rw [hy_lev] at hid
      rw [x.truncate_coord_of_le (by omega) (by omega),
        x.truncate_coord_of_le (by omega) (by omega)]
      exact htail i hmi (by omega)
    have ih_y := ih y hy_lev hy_tail
    rw [hy_trunc] at ih_y
    rw [Function.iterate_succ_apply', ih_y]
    refine StratifiedWorld.ext_coord (by rw [stratifiedG_level, hy_lev, hlev]; omega)
      fun j hj ↦ ?_
    rw [stratifiedG_level, hy_lev] at hj
    rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · have hj_le : j ≤ y.level := by omega
      rw [stratifiedG_coord_le y hj_le]
      exact x.truncate_coord_of_le (by omega) hj_le
    · rw [← hy_lev, stratifiedG_coord_succ, hy_lev,
        x.truncate_coord_of_le (by omega) le_rfl]
      have hcoord := htail (m + d) (by omega) (by omega)
      rw [← hcoord]

private def tailGPred (s : ℕ → StratifiedWorld R g w₀) (m : ℕ) : Prop :=
  ∀ i : ℕ, m ≤ i → i < (s 0).level → ∀ k : ℕ, (s k).coord (i + 1) = g ((s k).coord i)

private lemma tailGPred_level (s : ℕ → StratifiedWorld R g w₀) :
    tailGPred s (s 0).level :=
  fun _ h1 h2 ↦ absurd h1 (not_le_of_gt h2)

private lemma tailGPred_stratifiedG [Std.Refl R] {s : ℕ → StratifiedWorld R g w₀}
    (hs : IsRMonotoneSeq (stratifiedRel R g w₀) s) (m : ℕ) :
    tailGPred (fun k ↦ stratifiedG (s k)) m ↔ tailGPred s m := by
  constructor
  · intro h i hmi hi k
    have hi' : i < (stratifiedG (s 0)).level := by
      rw [stratifiedG_level]
      exact Nat.lt_succ_of_lt hi
    have hk_eq : (s k).level = (s 0).level := level_eq_of_isRMonotone hs k
    have h1 := h i hmi hi' k
    rwa [stratifiedG_coord_le (s k) (by omega),
      stratifiedG_coord_le (s k) (by omega)] at h1
  · intro h i hmi hi k
    have hk_eq : (s k).level = (s 0).level := level_eq_of_isRMonotone hs k
    have hi' : i < (s 0).level + 1 := by
      change i < (stratifiedG (s 0)).level at hi
      rw [stratifiedG_level] at hi
      exact hi
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi') with hlt | heq
    · rw [stratifiedG_coord_le (s k) (by omega), stratifiedG_coord_le (s k) (by omega)]
      exact h i hmi hlt k
    · rw [heq, ← hk_eq, stratifiedG_coord_succ,
        stratifiedG_coord_le (s k) (hk_eq ▸ le_rfl)]

private lemma truncate_eq_of_level_eq {x : StratifiedWorld R g w₀} {m₁ m₂ : ℕ}
    (hm : m₁ = m₂) (h1 : m₁ ≤ x.level) (h2 : m₂ ≤ x.level) :
    x.truncate m₁ h1 = x.truncate m₂ h2 := by
  subst hm
  rfl

/-- Existence of a limit map on `StratifiedWorld R g w₀` commuting with `stratifiedG`. -/
theorem exists_commuting_limitMap_stratified [IsPreorder W R]
    (hg : ∀ u v, R u v → R (g u) (g v)) (hlf : IsLocallyFinite R) :
    ∃ lim : (ℕ → StratifiedWorld R g w₀) → StratifiedWorld R g w₀,
      HasCommutingLimits (stratifiedRel R g w₀) stratifiedG lim := by
  classical
  obtain ⟨baseLim, hbase⟩ :=
    @exists_limitMap_of_isLocallyFinite (StratifiedWorld R g w₀) (stratifiedRel R g w₀)
      stratifiedRel_isPreorder (stratifiedRel_isLocallyFinite hlf)
  have hgMono : ∀ u v : StratifiedWorld R g w₀, stratifiedRel R g w₀ u v →
      stratifiedRel R g w₀ (stratifiedG u) (stratifiedG v) :=
    fun u v huv ↦ stratifiedG_mono hg huv
  have hgIterMono : ∀ d (u v : StratifiedWorld R g w₀), stratifiedRel R g w₀ u v →
      stratifiedRel R g w₀ (stratifiedG^[d] u) (stratifiedG^[d] v) := by
    intro d
    induction d with
    | zero => intro u v huv; exact huv
    | succ d ih =>
      intro u v huv
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hgMono _ _ (ih u v huv)
  let lim : (ℕ → StratifiedWorld R g w₀) → StratifiedWorld R g w₀ := fun s ↦
    if hs : IsRMonotoneSeq (stratifiedRel R g w₀) s then
      let m := Nat.find ⟨(s 0).level, tailGPred_level s⟩
      have hm_le : m ≤ (s 0).level := Nat.find_min' _ (tailGPred_level s)
      stratifiedG^[(s 0).level - m]
        (baseLim (fun k ↦ (s k).truncate m (by rw [level_eq_of_isRMonotone hs k]; exact hm_le)))
    else s 0
  refine ⟨lim, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · dsimp only [lim]
    split_ifs
    let m := Nat.find ⟨(s 0).level, tailGPred_level s⟩
    have hm_spec : tailGPred s m := Nat.find_spec ⟨(s 0).level, tailGPred_level s⟩
    have hm_le : m ≤ (s 0).level := Nat.find_min' _ (tailGPred_level s)
    let t : ℕ → StratifiedWorld R g w₀ :=
      fun k ↦ (s k).truncate m (by rw [level_eq_of_isRMonotone hs k]; exact hm_le)
    have ht_mono : IsRMonotoneSeq (stratifiedRel R g w₀) t := truncate_seq_isRMonotone hs hm_le
    have hEq_s : ∀ k : ℕ, stratifiedG^[(s 0).level - m] (t k) = s k := by
      intro k
      have hk_lev : (s k).level = m + ((s 0).level - m) := by
        rw [level_eq_of_isRMonotone hs k]
        exact (Nat.add_sub_cancel' hm_le).symm
      exact iterate_stratifiedG_truncate ((s 0).level - m) (s k) m hk_lev
        (fun i hmi hi ↦ hm_spec i hmi (by rw [← level_eq_of_isRMonotone hs k]; exact hi) k)
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨k₀, hk₀⟩ := hbase.mem_range ht_mono
      refine ⟨k₀, ?_⟩
      change s k₀ = stratifiedG^[(s 0).level - m] (baseLim t)
      rw [← hk₀, hEq_s k₀]
    · intro k
      rw [← hEq_s k]
      exact hgIterMono ((s 0).level - m) (t k) (baseLim t) (hbase.rel_limit ht_mono k)
    · obtain ⟨N, hN⟩ := hbase.eventually_limit_rel ht_mono
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [← hEq_s k]
      exact hgIterMono ((s 0).level - m) (baseLim t) (t k) (hN k hk)
  · have hs' : IsRMonotoneSeq (stratifiedRel R g w₀) (fun k ↦ stratifiedG (s k)) :=
      fun k ↦ stratifiedG_mono hg (hs k)
    dsimp only [lim]
    split_ifs
    have hpred_eq : tailGPred (fun k ↦ stratifiedG (s k)) = tailGPred s :=
      funext (fun m ↦ propext (tailGPred_stratifiedG hs m))
    let m := Nat.find ⟨(s 0).level, tailGPred_level s⟩
    let m' :=
      Nat.find ⟨(stratifiedG (s 0)).level, tailGPred_level (fun k ↦ stratifiedG (s k))⟩
    have hm_eq : m' = m := by
      dsimp [m, m']
      simp_rw [hpred_eq]
    have hm_le : m ≤ (s 0).level := Nat.find_min' _ (tailGPred_level s)
    have hlev' : (stratifiedG (s 0)).level - m' = ((s 0).level - m) + 1 := by
      rw [hm_eq, stratifiedG_level]
      omega
    have ht_eq :
        (fun k ↦ (stratifiedG (s k)).truncate m'
          (by rw [level_eq_of_isRMonotone hs' k]; exact Nat.find_min' _ (tailGPred_level _))) =
        (fun k ↦ (s k).truncate m (by rw [level_eq_of_isRMonotone hs k]; exact hm_le)) := by
      funext k
      have hk_le : m ≤ (s k).level := by rw [level_eq_of_isRMonotone hs k]; exact hm_le
      have hk_le' : m' ≤ (s k).level := by rw [hm_eq]; exact hk_le
      exact (truncate_eq_of_level_eq rfl _
        (by rw [stratifiedG_level]; exact Nat.le_succ_of_le hk_le')).trans
        ((truncate_stratifiedG (s k) hk_le').trans
          (truncate_eq_of_level_eq hm_eq hk_le' hk_le))
    change stratifiedG (stratifiedG^[(s 0).level - m] (baseLim _)) =
      stratifiedG^[(stratifiedG (s 0)).level - m'] (baseLim _)
    rw [hlev', Function.iterate_succ_apply']
    congr 2
    exact congrArg baseLim ht_eq.symm

/-- A canonical limit map on `StratifiedWorld R g w₀` commuting with `stratifiedG`. -/
noncomputable def stratifiedLim [IsPreorder W R] (hg : ∀ u v, R u v → R (g u) (g v))
    (hlf : IsLocallyFinite R) :
    (ℕ → StratifiedWorld R g w₀) → StratifiedWorld R g w₀ :=
  (exists_commuting_limitMap_stratified (R := R) (g := g) (w₀ := w₀) hg hlf).choose

/-- `stratifiedLim` satisfies `HasCommutingLimits` for `(stratifiedRel, stratifiedG)`. -/
theorem stratifiedLim_hasCommutingLimits [IsPreorder W R] (hg : ∀ u v, R u v → R (g u) (g v))
    (hlf : IsLocallyFinite R) :
    HasCommutingLimits (stratifiedRel R g w₀) (stratifiedG (R := R) (g := g) (w₀ := w₀))
      (stratifiedLim (w₀ := w₀) hg hlf) :=
  (exists_commuting_limitMap_stratified (R := R) (g := g) (w₀ := w₀) hg hlf).choose_spec

/-! ### Satisfaction invariance and the Stratification Theorem -/

/-- Dynamic Kripke satisfaction in the stratified model at `x` agrees with satisfaction in the
original model at `x.last` for every `DTLFormula`. -/
theorem stratified_satisfies_iff {P : Type*} [IsPreorder W R] (V : P → Set W)
    (x : StratifiedWorld R g w₀) (φ : DTLFormula P) :
    φ.KripkeSatisfies (stratifiedRel R g w₀) stratifiedG (stratifiedVal V) x ↔
      φ.KripkeSatisfies R g V x.last := by
  induction φ generalizing x with
  | var _ | bot => rfl
  | imp _ _ ih1 ih2 => simp only [kripkeSatisfies_imp, ih1 x, ih2 x]
  | box _ ih =>
    simp only [kripkeSatisfies_box]
    refine ⟨fun h v hxv ↦ ?_, fun h y hxy ↦ (ih y).mpr (h y.last hxy.last_rel)⟩
    have hy := (ih (x.replaceLast v hxv)).mp
      (h (x.replaceLast v hxv) (stratifiedRel_replaceLast x v hxv))
    simpa using hy
  | next _ ih =>
    simp only [kripkeSatisfies_next]
    simpa [stratifiedG_last] using ih (stratifiedG x)
  | henceforth _ ih =>
    simp only [kripkeSatisfies_henceforth]
    refine ⟨fun h n ↦ ?_, fun h n ↦ ?_⟩
    · simpa [stratifiedG_iterate_last] using (ih (stratifiedG^[n] x)).mp (h n)
    · exact (ih (stratifiedG^[n] x)).mpr (by simpa [stratifiedG_iterate_last] using h n)

/-- **Stratification Theorem (`DTLR2.tex` Section 4)**: Every locally finite dynamic preorder
Kripke model `(W, R, g, V)` with base world `w₀` is bisimilar at `w₀` to a locally finite
dynamic preorder Kripke model `(W', R', g', V')` equipped with a limit map `lim'` commuting
with `g'`. -/
theorem stratification_theorem.{u, w} {P : Type u} {W : Type w} (R : W → W → Prop)
    [IsPreorder W R] (g : W → W) (hg : ∀ u v, R u v → R (g u) (g v))
    (hlf : IsLocallyFinite R) (V : P → Set W) (w₀ : W) :
    ∃ (W' : Type w) (R' : W' → W' → Prop) (_ : IsPreorder W' R') (g' : W' → W')
      (V' : P → Set W') (lim' : (ℕ → W') → W') (w₀' : W'),
      (∀ u v, R' u v → R' (g' u) (g' v)) ∧
        IsLocallyFinite R' ∧
        HasCommutingLimits R' g' lim' ∧
        ∀ φ : DTLFormula P,
          φ.KripkeSatisfies R g V w₀ ↔ φ.KripkeSatisfies R' g' V' w₀' := by
  refine ⟨StratifiedWorld R g w₀, stratifiedRel R g w₀, stratifiedRel_isPreorder,
    stratifiedG, stratifiedVal V, stratifiedLim (w₀ := w₀) hg hlf,
    basePoint (R := R) (g := g) w₀,
    fun u v huv ↦ stratifiedG_mono hg huv, stratifiedRel_isLocallyFinite hlf,
    stratifiedLim_hasCommutingLimits (w₀ := w₀) hg hlf, fun φ ↦ ?_⟩
  have hsat := (stratified_satisfies_iff V (basePoint (R := R) (g := g) w₀) φ).symm
  rwa [basePoint_last (R := R) (g := g) w₀] at hsat

end StratifiedOps

end Stratification

end Papers.arxiv_2611_12499
