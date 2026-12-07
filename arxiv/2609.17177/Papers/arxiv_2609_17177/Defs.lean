module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruijun Wang, "Finite Borel asymptotic
   dimension of bounded-to-one commutative monoid actions", arXiv:2609.17177,
   https://arxiv.org/abs/2609.17177. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Divisibility.GrothendieckRank
public import PaperLib.SetTheory.Descriptive.AsymptoticDimension
public import PaperLib.SetTheory.Descriptive.Defs
public import PaperLib.Topology.Coarse.AsymptoticDimension
public import PaperLib.Topology.Coarse.ExtendedMetric
public import PaperLib.Topology.Coarse.Invariance
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Bounded-to-One Commutative Monoid Actions

This module sets up the core objects of Ruijun Wang,
*Finite Borel asymptotic dimension of bounded-to-one commutative monoid actions*
(`arXiv:2609.17177`):

1. **Rank-dependent dimension bound `rankBound`**:
   $N_r = \sum_{j=1}^r 3^j = (3^{r+1} - 3)/2$.
2. **Bounded-to-one monoid actions (`IsBoundedToOneAction`)**:
   additive actions $M \curvearrowright X$ where each translation $x \mapsto m +ᵥ x$ has
   uniformly finite fiber bound $k_m \in \mathbb{N}$.
3. **Word length, undirected Schreier graphs, and Schreier extended metrics**: `wordLength`,
   `finWordLength`, `schreierGraph`, `schreierEMetricSpace`, and `HasSchreierAsymptoticDimLE`.
4. **Orbit equivalence relations and external preprint hypothesis**: `orbitSetoid`, together with
   `ShinkoWeilacherYuAsdimEqProp` (`arXiv:2608.18439`, Corollary 5.16), plus its definitional and
   equivalence characterizations (`shinkoWeilacherYuAsdimEqProp_def`,
   `shinkoWeilacherYuAsdimEqProp_iff`).
-/

public section

namespace Papers.arxiv_2609_17177

open scoped ENNReal NNReal

section RankBound

/-- The rank-dependent asymptotic dimension upper bound $N_r = \sum_{j=1}^{r} 3^j$. -/
@[expose] def rankBound (r : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 r, 3 ^ j

/-- Definitional unfolding of `rankBound`. -/
lemma rankBound_def (r : ℕ) : rankBound r = ∑ j ∈ Finset.Icc 1 r, 3 ^ j := rfl

/-- At rank $0$, $N_0 = 0$. -/
@[simp]
lemma rankBound_zero : rankBound 0 = 0 := by
  simp [rankBound]

/-- Recurrence $N_{r+1} = N_r + 3^{r+1}$. -/
@[simp]
lemma rankBound_succ (r : ℕ) : rankBound (r + 1) = rankBound r + 3 ^ (r + 1) := by
  unfold rankBound
  have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp), add_comm]

/-- Closed-form identity $2 N_r = 3^{r+1} - 3$. -/
theorem two_mul_rankBound (r : ℕ) : 2 * rankBound r = 3 ^ (r + 1) - 3 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hpow : 3 ≤ 3 ^ (r + 1) := by
      calc 3 = 3 ^ 1 := (pow_one 3).symm
        _ ≤ 3 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [rankBound_succ, mul_add, ih]
    have hexp : 3 ^ (r + 1 + 1) = 3 * 3 ^ (r + 1) := by ring
    omega

end RankBound

section BoundedToOneActions

/-- An additive action $M \curvearrowright X$ is **bounded-to-one** (`IsBoundedToOneAction M X`)
if for every $m \in M$, there exists $k_m \in \mathbb{N}$ such that $x \mapsto m +ᵥ x$ is
$k_m$-to-one (`Function.IsBoundedToOne k_m`). -/
@[expose]
def IsBoundedToOneAction (M : Type*) [AddCommMonoid M] (X : Type*) [AddAction M X] : Prop :=
  ∀ m : M, ∃ k : ℕ, Function.IsBoundedToOne k (fun x : X ↦ m +ᵥ x)

/-- Definitional unfolding of `IsBoundedToOneAction`. -/
lemma isBoundedToOneAction_def (M : Type*) [AddCommMonoid M] (X : Type*) [AddAction M X] :
    IsBoundedToOneAction M X ↔
      ∀ m : M, ∃ k : ℕ, Function.IsBoundedToOne k (fun x : X ↦ m +ᵥ x) :=
  Iff.rfl

/-- Restriction of a bounded-to-one action $M \curvearrowright X$ to an $M$-invariant subset
$A \subseteq X$ remains bounded-to-one. -/
theorem IsBoundedToOneAction.subtype {M X : Type*} [AddCommMonoid M] [AddAction M X]
    (hAct : IsBoundedToOneAction M X) (A : Set X)
    (hInv : ∀ (m : M) {x : X}, x ∈ A → m +ᵥ x ∈ A) :
    @IsBoundedToOneAction M _ A
      { vadd := fun m x ↦ ⟨m +ᵥ x.1, hInv m x.2⟩
        zero_vadd := fun x ↦ Subtype.ext (zero_vadd M x.1)
        add_vadd := fun m n x ↦ Subtype.ext (add_vadd m n x.1) } := by
  let instSub : AddAction M A :=
    { vadd := fun m x ↦ ⟨m +ᵥ x.1, hInv m x.2⟩
      zero_vadd := fun x ↦ Subtype.ext (zero_vadd M x.1)
      add_vadd := fun m n x ↦ Subtype.ext (add_vadd m n x.1) }
  intro m
  obtain ⟨k, hk⟩ := hAct m
  refine ⟨k, fun y ↦ ?_⟩
  have hsub : Subtype.val '' ((fun x : A ↦ @VAdd.vadd M A instSub.toVAdd m x) ⁻¹' {y}) ⊆
      (fun x : X ↦ m +ᵥ x) ⁻¹' {y.1} := by
    rintro _ ⟨x, hx, rfl⟩
    exact congrArg Subtype.val hx
  calc ((fun x : A ↦ @VAdd.vadd M A instSub.toVAdd m x) ⁻¹' {y}).encard
      = (Subtype.val ''
          ((fun x : A ↦ @VAdd.vadd M A instSub.toVAdd m x) ⁻¹' {y})).encard :=
        (Subtype.val_injective.encard_image _).symm
    _ ≤ ((fun x : X ↦ m +ᵥ x) ⁻¹' {y.1}).encard := Set.encard_mono hsub
    _ ≤ k := hk y.1

/-- An action of a finitely generated commutative monoid is bounded-to-one whenever every element of
a finite generating set `S` acts with uniformly bounded fibers. -/
theorem isBoundedToOneAction_of_fg {M X : Type*} [AddCommMonoid M] [AddAction M X]
    {S : Finset M} (hS : AddSubmonoid.closure (S : Set M) = ⊤)
    (hgen : ∀ s ∈ S, ∃ k : ℕ, Function.IsBoundedToOne k (fun x : X ↦ s +ᵥ x)) :
    IsBoundedToOneAction M X := by
  intro m
  have hm : m ∈ AddSubmonoid.closure (S : Set M) := hS ▸ trivial
  induction hm using AddSubmonoid.closure_induction with
  | mem s hs => exact hgen s hs
  | zero =>
    refine ⟨1, ?_⟩
    have hfun : (fun x : X ↦ (0 : M) +ᵥ x) = id := funext fun x ↦ zero_vadd M x
    rw [hfun]
    exact Function.isBoundedToOne_id
  | add a b _ _ iha ihb =>
    obtain ⟨ka, hka⟩ := iha
    obtain ⟨kb, hkb⟩ := ihb
    refine ⟨ka * kb, ?_⟩
    have hfun : (fun x : X ↦ (a + b) +ᵥ x) =
        (fun x : X ↦ a +ᵥ x) ∘ (fun x : X ↦ b +ᵥ x) :=
      funext fun x ↦ add_vadd a b x
    rw [hfun]
    exact hka.comp hkb

end BoundedToOneActions

section WordLengthAndSchreier

/-- Word length $\ell_S(p) \in \mathbb{N} \cup \{\infty\}$ of an element $p \in M$ with respect to
a finite set $S \subseteq M$, defined as the infimum of lengths of lists over $S$ summing to $p$. -/
@[expose] noncomputable def wordLength {M : Type*} [AddCommMonoid M] (S : Finset M) (p : M) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ l : List M, (∀ x ∈ l, x ∈ S) ∧ l.sum = p ∧ (l.length : ℕ∞) = n}

/-- Definitional unfolding of `wordLength`. -/
lemma wordLength_def {M : Type*} [AddCommMonoid M] (S : Finset M) (p : M) :
    wordLength S p =
      sInf {n : ℕ∞ | ∃ l : List M, (∀ x ∈ l, x ∈ S) ∧ l.sum = p ∧ (l.length : ℕ∞) = n} :=
  rfl

/-- `wordLength S 0 = 0`. -/
@[simp]
lemma wordLength_zero {M : Type*} [AddCommMonoid M] (S : Finset M) : wordLength S 0 = 0 := by
  apply le_antisymm _ zero_le
  exact sInf_le ⟨[], fun _ hx ↦ by simp at hx, rfl, rfl⟩

/-- Every element $s \in S$ has word length $\ell_S(s) \le 1$. -/
lemma wordLength_le_one_of_mem {M : Type*} [AddCommMonoid M] {S : Finset M} {s : M} (hs : s ∈ S) :
    wordLength S s ≤ 1 := by
  refine sInf_le ⟨[s], fun x hx ↦ ?_, by simp, by simp⟩
  rw [List.mem_singleton] at hx
  exact hx ▸ hs

private lemma exists_list_of_wordLength_ne_top {M : Type*} [AddCommMonoid M] {S : Finset M}
    {p : M} (hp : wordLength S p ≠ ⊤) :
    ∃ l : List M, (∀ x ∈ l, x ∈ S) ∧ l.sum = p ∧ (l.length : ℕ∞) = wordLength S p := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hp
  let L : Set ℕ∞ := {m : ℕ∞ | ∃ l : List M, (∀ x ∈ l, x ∈ S) ∧ l.sum = p ∧ (l.length : ℕ∞) = m}
  have hne : L.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have htop : wordLength S p = ⊤ := by
      change sInf L = ⊤
      rw [hemp, sInf_empty]
    exact hp htop
  exact csInf_mem hne

/-- Subadditivity of word length: $\ell_S(a + b) \le \ell_S(a) + \ell_S(b)$. -/
theorem wordLength_add_le {M : Type*} [AddCommMonoid M] (S : Finset M) (a b : M) :
    wordLength S (a + b) ≤ wordLength S a + wordLength S b := by
  by_cases ha : wordLength S a = ⊤
  · simp [ha]
  by_cases hb : wordLength S b = ⊤
  · simp [hb]
  obtain ⟨la, hlaS, hlasum, hlalen⟩ := exists_list_of_wordLength_ne_top ha
  obtain ⟨lb, hlbS, hlbsum, hlblen⟩ := exists_list_of_wordLength_ne_top hb
  have hle : wordLength S (a + b) ≤ ((la ++ lb).length : ℕ∞) := by
    refine sInf_le ⟨la ++ lb, fun x hx ↦ ?_, by simp [hlasum, hlbsum], rfl⟩
    rcases List.mem_append.mp hx with hxa | hxb
    · exact hlaS x hxa
    · exact hlbS x hxb
  calc wordLength S (a + b) ≤ ((la ++ lb).length : ℕ∞) := hle
    _ = (la.length : ℕ∞) + (lb.length : ℕ∞) := by simp
    _ = wordLength S a + wordLength S b := by rw [hlalen, hlblen]

/-- Scalar-multiple bound: $\ell_S(n \cdot a) \le n \cdot \ell_S(a)$. -/
theorem wordLength_nsmul_le {M : Type*} [AddCommMonoid M] (S : Finset M) (n : ℕ) (a : M) :
    wordLength S (n • a) ≤ (n : ℕ∞) * wordLength S a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    calc wordLength S (n • a + a) ≤ wordLength S (n • a) + wordLength S a :=
          wordLength_add_le S (n • a) a
      _ ≤ (n : ℕ∞) * wordLength S a + wordLength S a := add_le_add_left ih _

/-- Every element in `AddSubmonoid.closure (S : Set M)` has finite word length `< ⊤`. -/
theorem wordLength_lt_top_of_mem_closure {M : Type*} [AddCommMonoid M] {S : Finset M} {p : M}
    (hp : p ∈ AddSubmonoid.closure (S : Set M)) : wordLength S p < ⊤ := by
  induction hp using AddSubmonoid.closure_induction with
  | mem s hs => exact lt_of_le_of_lt (wordLength_le_one_of_mem hs) (by decide)
  | zero => simp
  | add a b _ _ iha ihb =>
    exact lt_of_le_of_lt (wordLength_add_le S a b) (ENat.add_lt_top.mpr ⟨iha, ihb⟩)

/-- Natural-number word length $\ell_S(p) \in \mathbb{N}$ (defined via `ENat.toNat`, equal to
`wordLength S p` whenever `p ∈ AddSubmonoid.closure (S : Set M)`). -/
noncomputable def finWordLength {M : Type*} [AddCommMonoid M] (S : Finset M) (p : M) : ℕ :=
  (wordLength S p).toNat

/-- For `p ∈ AddSubmonoid.closure (S : Set M)`, `(finWordLength S p : ℕ∞) = wordLength S p`. -/
lemma coe_finWordLength_of_mem_closure {M : Type*} [AddCommMonoid M] {S : Finset M} {p : M}
    (hp : p ∈ AddSubmonoid.closure (S : Set M)) :
    (finWordLength S p : ℕ∞) = wordLength S p :=
  ENat.natCast_toNat (wordLength_lt_top_of_mem_closure hp).ne

/-- The undirected Schreier graph of an additive action $M \curvearrowright X$ with respect to a
finite subset $S \subseteq M$, joining distinct $x \ne y$ when $s +ᵥ x = y$ or $s +ᵥ y = x$ for
some $s \in S$. -/
@[expose] def schreierGraph {M : Type*} [AddMonoid M] (S : Finset M) (X : Type*) [AddAction M X] :
    SimpleGraph X where
  Adj x y := x ≠ y ∧ ∃ s ∈ S, s +ᵥ x = y ∨ s +ᵥ y = x
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ ⟨hs, hor⟩ ↦ ⟨hs, hor.symm⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional characterization of adjacency in `schreierGraph S X`. -/
lemma schreierGraph_adj {M X : Type*} [AddMonoid M] [AddAction M X] {S : Finset M} {x y : X} :
    (schreierGraph S X).Adj x y ↔ x ≠ y ∧ ∃ s ∈ S, s +ᵥ x = y ∨ s +ᵥ y = x :=
  Iff.rfl

/-- The canonical `PseudoEMetricSpace X` induced by the path distance of `schreierGraph S X`. -/
@[expose, instance_reducible]
noncomputable def schreierEMetricSpace {M : Type*} [AddMonoid M] (S : Finset M) (X : Type*)
    [AddAction M X] : PseudoEMetricSpace X where
  edist x y := ((schreierGraph S X).edist x y).toENNReal
  edist_self x := by simp
  edist_comm x y := by simp [SimpleGraph.edist_comm]
  edist_triangle x y z := by
    calc (((schreierGraph S X).edist x z).toENNReal)
        ≤ (((schreierGraph S X).edist x y + (schreierGraph S X).edist y z).toENNReal) :=
          ENat.toENNReal_mono SimpleGraph.edist_triangle
      _ = ((schreierGraph S X).edist x y).toENNReal +
            ((schreierGraph S X).edist y z).toENNReal :=
          ENat.toENNReal_add _ _

/-- An action $M \curvearrowright X$ has **Schreier asymptotic dimension at most `n`**
(`HasSchreierAsymptoticDimLE M X n`) if there exists a finite generating set `S : Finset M` whose
Schreier extended metric space satisfies `CoarseSpace.HasAsymptoticDimLE n X`. -/
@[expose] def HasSchreierAsymptoticDimLE (M : Type*) [AddCommMonoid M] (X : Type*) [AddAction M X]
    (n : ℕ) : Prop :=
  ∃ S : Finset M, AddSubmonoid.closure (S : Set M) = ⊤ ∧
    @CoarseSpace.HasAsymptoticDimLE n X
      (@CoarseSpace.ofPseudoEMetricSpace X (schreierEMetricSpace S X))

end WordLengthAndSchreier

section QuasiIsometry

/-- A map `f : X → Y` between pseudo-extended metric spaces is an **`(a, b)`-quasi-isometric
embedding** if `1 ≤ a` and both distortion inequalities hold for all `x, x' ∈ X`. -/
@[expose] def IsQuasiIsometricEmbedding {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (a b : ℝ≥0) (f : X → Y) : Prop :=
  (1 : ℝ≥0) ≤ a ∧
    ∀ x x' : X,
      edist (f x) (f x') ≤ (a : ℝ≥0∞) * edist x x' + (b : ℝ≥0∞) ∧
      edist x x' ≤ (a : ℝ≥0∞) * edist (f x) (f x') + (b : ℝ≥0∞)

/-- Definitional characterization of `IsQuasiIsometricEmbedding`. -/
lemma isQuasiIsometricEmbedding_iff {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {a b : ℝ≥0} {f : X → Y} :
    IsQuasiIsometricEmbedding a b f ↔
      (1 : ℝ≥0) ≤ a ∧
        ∀ x x' : X,
          edist (f x) (f x') ≤ (a : ℝ≥0∞) * edist x x' + (b : ℝ≥0∞) ∧
          edist x x' ≤ (a : ℝ≥0∞) * edist (f x) (f x') + (b : ℝ≥0∞) :=
  Iff.rfl

/-- A map `f : X → Y` between pseudo-extended metric spaces is an **`(a, b, R)`-quasi-isometry**
if it is an `(a, b)`-quasi-isometric embedding and is `R`-coarsely surjective. -/
@[expose] def IsQuasiIsometry {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (a b R : ℝ≥0) (f : X → Y) : Prop :=
  IsQuasiIsometricEmbedding a b f ∧ ∀ y : Y, ∃ x : X, edist (f x) y ≤ (R : ℝ≥0∞)

/-- Definitional characterization of `IsQuasiIsometry`. -/
lemma isQuasiIsometry_iff {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {a b R : ℝ≥0} {f : X → Y} :
    IsQuasiIsometry a b R f ↔
      IsQuasiIsometricEmbedding a b f ∧ ∀ y : Y, ∃ x : X, edist (f x) y ≤ (R : ℝ≥0∞) :=
  Iff.rfl

/-- Two pseudo-extended metric spaces `X` and `Y` are **quasi-isometric** (`IsQuasiIsometric X Y`)
if there exist finite constants `a ≥ 1`, `b ≥ 0`, `R ≥ 0` and an `(a, b, R)`-quasi-isometry
`f : X → Y`. -/
@[expose] def IsQuasiIsometric (X Y : Type*) [PseudoEMetricSpace X] [PseudoEMetricSpace Y] : Prop :=
  ∃ (a b R : ℝ≥0) (f : X → Y), IsQuasiIsometry a b R f

/-- Definitional characterization of `IsQuasiIsometric`. -/
lemma isQuasiIsometric_iff {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] :
    IsQuasiIsometric X Y ↔ ∃ (a b R : ℝ≥0) (f : X → Y), IsQuasiIsometry a b R f :=
  Iff.rfl

/-- Symmetry of `IsQuasiIsometric`: choosing a uniformly close preimage for each point of `Y`
yields a coarse inverse quasi-isometry `Y → X`. -/
theorem IsQuasiIsometric.symm {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (h : IsQuasiIsometric X Y) : IsQuasiIsometric Y X := by
  classical
  rcases h with ⟨a, b, R, f, ⟨ha, hdist⟩, hsurj⟩
  let g : Y → X := fun y ↦ Classical.choose (hsurj y)
  have hg : ∀ y : Y, edist (f (g y)) y ≤ (R : ℝ≥0∞) := fun y ↦ Classical.choose_spec (hsurj y)
  refine ⟨a, 2 * a * R + b, a * R + b, g, ⟨ha, fun y y' ↦ ⟨?_, ?_⟩⟩, fun x ↦ ?_⟩
  · have htri : edist (f (g y)) (f (g y')) ≤ edist y y' + ((2 * R : ℝ≥0) : ℝ≥0∞) := by
      calc edist (f (g y)) (f (g y'))
          ≤ edist (f (g y)) y + edist y (f (g y')) := edist_triangle _ _ _
        _ ≤ edist (f (g y)) y + (edist y y' + edist y' (f (g y'))) :=
            add_le_add le_rfl (edist_triangle _ _ _)
        _ ≤ (R : ℝ≥0∞) + (edist y y' + (R : ℝ≥0∞)) :=
            add_le_add (hg y) (add_le_add le_rfl (edist_comm y' (f (g y')) ▸ hg y'))
        _ = edist y y' + ((2 * R : ℝ≥0) : ℝ≥0∞) := by
            simp only [two_mul, ENNReal.coe_add]
            ac_rfl
    calc edist (g y) (g y')
        ≤ (a : ℝ≥0∞) * edist (f (g y)) (f (g y')) + (b : ℝ≥0∞) := (hdist (g y) (g y')).2
      _ ≤ (a : ℝ≥0∞) * (edist y y' + ((2 * R : ℝ≥0) : ℝ≥0∞)) + (b : ℝ≥0∞) :=
          add_le_add (mul_le_mul_of_nonneg_left htri zero_le) le_rfl
      _ = (a : ℝ≥0∞) * edist y y' + ((2 * a * R + b : ℝ≥0) : ℝ≥0∞) := by
          rw [mul_add, add_assoc]
          congr 1
          rw [← ENNReal.coe_mul, ← ENNReal.coe_add]
          congr 1
          rw [← mul_assoc, mul_comm a 2]
  · have h2R : ((2 * R : ℝ≥0) : ℝ≥0∞) ≤ ((2 * a * R : ℝ≥0) : ℝ≥0∞) := by
      refine ENNReal.coe_le_coe.mpr ?_
      calc (2 : ℝ≥0) * R = 2 * 1 * R := by rw [mul_one]
        _ ≤ 2 * a * R :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha zero_le) zero_le
    calc edist y y'
        ≤ edist y (f (g y)) + edist (f (g y)) y' := edist_triangle _ _ _
      _ ≤ edist y (f (g y)) + (edist (f (g y)) (f (g y')) + edist (f (g y')) y') :=
          add_le_add le_rfl (edist_triangle _ _ _)
      _ ≤ (R : ℝ≥0∞) + (((a : ℝ≥0∞) * edist (g y) (g y') + (b : ℝ≥0∞)) + (R : ℝ≥0∞)) :=
          add_le_add (edist_comm y (f (g y)) ▸ hg y)
            (add_le_add (hdist (g y) (g y')).1 (hg y'))
      _ = (a : ℝ≥0∞) * edist (g y) (g y') + (((2 * R : ℝ≥0) : ℝ≥0∞) + (b : ℝ≥0∞)) := by
          simp only [two_mul, ENNReal.coe_add]
          ac_rfl
      _ ≤ (a : ℝ≥0∞) * edist (g y) (g y') + (((2 * a * R : ℝ≥0) : ℝ≥0∞) + (b : ℝ≥0∞)) :=
          add_le_add le_rfl (add_le_add h2R le_rfl)
      _ = (a : ℝ≥0∞) * edist (g y) (g y') + ((2 * a * R + b : ℝ≥0) : ℝ≥0∞) := by
          simp only [ENNReal.coe_add]
  · refine ⟨f x, ?_⟩
    calc edist (g (f x)) x
        ≤ (a : ℝ≥0∞) * edist (f (g (f x))) (f x) + (b : ℝ≥0∞) := (hdist (g (f x)) x).2
      _ ≤ (a : ℝ≥0∞) * (R : ℝ≥0∞) + (b : ℝ≥0∞) :=
          add_le_add (mul_le_mul_of_nonneg_left (hg (f x)) zero_le) le_rfl
      _ = ((a * R + b : ℝ≥0) : ℝ≥0∞) := by simp

/-- Transitivity of `IsQuasiIsometric`. -/
theorem IsQuasiIsometric.trans {X Y Z : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    [PseudoEMetricSpace Z] (h₁ : IsQuasiIsometric X Y) (h₂ : IsQuasiIsometric Y Z) :
    IsQuasiIsometric X Z := by
  rcases h₁ with ⟨a₁, b₁, R₁, f, ⟨ha₁, hdist₁⟩, hsurj₁⟩
  rcases h₂ with ⟨a₂, b₂, R₂, g, ⟨ha₂, hdist₂⟩, hsurj₂⟩
  have ha₁₂ : (1 : ℝ≥0) ≤ a₁ * a₂ := by
    calc (1 : ℝ≥0) = 1 * 1 := (one_mul 1).symm
      _ ≤ a₁ * a₂ := mul_le_mul' ha₁ ha₂
  refine ⟨a₁ * a₂, (a₂ * b₁ + b₂) + (a₁ * b₂ + b₁), a₂ * R₁ + b₂ + R₂, g ∘ f,
    ⟨ha₁₂, fun x x' ↦ ⟨?_, ?_⟩⟩, fun z ↦ ?_⟩
  · calc edist (g (f x)) (g (f x'))
        ≤ (a₂ : ℝ≥0∞) * edist (f x) (f x') + (b₂ : ℝ≥0∞) := (hdist₂ (f x) (f x')).1
      _ ≤ (a₂ : ℝ≥0∞) * ((a₁ : ℝ≥0∞) * edist x x' + (b₁ : ℝ≥0∞)) + (b₂ : ℝ≥0∞) :=
          add_le_add (mul_le_mul_of_nonneg_left (hdist₁ x x').1 zero_le) le_rfl
      _ = ((a₁ * a₂ : ℝ≥0) : ℝ≥0∞) * edist x x' + ((a₂ * b₁ + b₂ : ℝ≥0) : ℝ≥0∞) := by
          rw [mul_add, ← mul_assoc, add_assoc, mul_comm (a₂ : ℝ≥0∞) (a₁ : ℝ≥0∞)]
          simp only [ENNReal.coe_mul, ENNReal.coe_add]
      _ ≤ ((a₁ * a₂ : ℝ≥0) : ℝ≥0∞) * edist x x' +
            (((a₂ * b₁ + b₂) + (a₁ * b₂ + b₁) : ℝ≥0) : ℝ≥0∞) :=
          add_le_add le_rfl (ENNReal.coe_le_coe.mpr le_self_add)
  · calc edist x x'
        ≤ (a₁ : ℝ≥0∞) * edist (f x) (f x') + (b₁ : ℝ≥0∞) := (hdist₁ x x').2
      _ ≤ (a₁ : ℝ≥0∞) * ((a₂ : ℝ≥0∞) * edist (g (f x)) (g (f x')) + (b₂ : ℝ≥0∞)) + (b₁ : ℝ≥0∞) :=
          add_le_add (mul_le_mul_of_nonneg_left (hdist₂ (f x) (f x')).2 zero_le) le_rfl
      _ = ((a₁ * a₂ : ℝ≥0) : ℝ≥0∞) * edist (g (f x)) (g (f x')) +
            ((a₁ * b₂ + b₁ : ℝ≥0) : ℝ≥0∞) := by
          rw [mul_add, ← mul_assoc, add_assoc]
          simp only [ENNReal.coe_mul, ENNReal.coe_add]
      _ ≤ ((a₁ * a₂ : ℝ≥0) : ℝ≥0∞) * edist (g (f x)) (g (f x')) +
            (((a₂ * b₁ + b₂) + (a₁ * b₂ + b₁) : ℝ≥0) : ℝ≥0∞) :=
          add_le_add le_rfl (ENNReal.coe_le_coe.mpr le_add_self)
  · obtain ⟨y, hy⟩ := hsurj₂ z
    obtain ⟨x, hx⟩ := hsurj₁ y
    refine ⟨x, ?_⟩
    calc edist (g (f x)) z
        ≤ edist (g (f x)) (g y) + edist (g y) z := edist_triangle _ _ _
      _ ≤ ((a₂ : ℝ≥0∞) * edist (f x) y + (b₂ : ℝ≥0∞)) + (R₂ : ℝ≥0∞) :=
          add_le_add (hdist₂ (f x) y).1 hy
      _ ≤ ((a₂ : ℝ≥0∞) * (R₁ : ℝ≥0∞) + (b₂ : ℝ≥0∞)) + (R₂ : ℝ≥0∞) :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx zero_le) le_rfl) le_rfl
      _ = ((a₂ * R₁ + b₂ + R₂ : ℝ≥0) : ℝ≥0∞) := by
          simp only [ENNReal.coe_add, ENNReal.coe_mul]

end QuasiIsometry

section OrbitAndBorelHypotheses

/-- The orbit equivalence relation $E_M^X$ generated by an additive monoid action
$M \curvearrowright X$, defined as the equivalence closure of `∃ m : M, m +ᵥ x = y`. -/
@[expose] def orbitSetoid (M : Type*) [AddCommMonoid M] (X : Type*) [AddAction M X] : Setoid X :=
  ⟨Relation.EqvGen (fun x y ↦ ∃ m : M, m +ᵥ x = y), Relation.EqvGen.is_equivalence _⟩

/-- **Shinko–Weilacher–Yu equivalence of Borel and classical asymptotic dimension**
(F. Shinko, F. Weilacher, and J. Yu, *Hyperfiniteness of bounded-to-one actions of commutative
monoids*, `arXiv:2608.18439`, 2026, Corollary 5.16): for every finitely generated commutative monoid
$M$ with finite generating set $S$ and every bounded-to-one Borel action $M \curvearrowright X$ on a
standard Borel space $X$, if the Schreier extended metric of $S$ has asymptotic dimension at most
$n$, then its Schreier graph has Borel asymptotic dimension at most $n$. -/
@[expose] def ShinkoWeilacherYuAsdimEqProp.{u, v} : Prop :=
  ∀ (M : Type u) (X : Type v) [AddCommMonoid M] [AddAction M X] [MeasurableSpace X]
    [StandardBorelSpace X] (S : Finset M),
    AddSubmonoid.closure (S : Set M) = ⊤ →
    IsBoundedToOneAction M X →
    (∀ m : M, Measurable (fun x : X ↦ m +ᵥ x)) →
    ∀ n : ℕ,
      @CoarseSpace.HasAsymptoticDimLE n X
        (@CoarseSpace.ofPseudoEMetricSpace X (schreierEMetricSpace S X)) →
      (schreierGraph S X).HasBorelAsymptoticDimLe n

/-- Definitional unfolding of `ShinkoWeilacherYuAsdimEqProp`. -/
lemma shinkoWeilacherYuAsdimEqProp_def.{u, v} :
    ShinkoWeilacherYuAsdimEqProp.{u, v} =
      (∀ (M : Type u) (X : Type v) [AddCommMonoid M] [AddAction M X] [MeasurableSpace X]
        [StandardBorelSpace X] (S : Finset M),
        AddSubmonoid.closure (S : Set M) = ⊤ →
        IsBoundedToOneAction M X →
        (∀ m : M, Measurable (fun x : X ↦ m +ᵥ x)) →
        ∀ n : ℕ,
          @CoarseSpace.HasAsymptoticDimLE n X
            (@CoarseSpace.ofPseudoEMetricSpace X (schreierEMetricSpace S X)) →
          (schreierGraph S X).HasBorelAsymptoticDimLe n) :=
  rfl

/-- Equivalence characterization of `ShinkoWeilacherYuAsdimEqProp`. -/
@[simp, grind =]
lemma shinkoWeilacherYuAsdimEqProp_iff.{u, v} :
    ShinkoWeilacherYuAsdimEqProp.{u, v} ↔
      ∀ (M : Type u) (X : Type v) [AddCommMonoid M] [AddAction M X] [MeasurableSpace X]
        [StandardBorelSpace X] (S : Finset M),
        AddSubmonoid.closure (S : Set M) = ⊤ →
        IsBoundedToOneAction M X →
        (∀ m : M, Measurable (fun x : X ↦ m +ᵥ x)) →
        ∀ n : ℕ,
          @CoarseSpace.HasAsymptoticDimLE n X
            (@CoarseSpace.ofPseudoEMetricSpace X (schreierEMetricSpace S X)) →
          (schreierGraph S X).HasBorelAsymptoticDimLe n :=
  Iff.rfl

end OrbitAndBorelHypotheses

end Papers.arxiv_2609_17177
