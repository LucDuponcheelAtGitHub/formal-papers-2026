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

public import Papers.arxiv_2609_17177.Defs

/-!
# Schreier Metric Conventions and Coarse Reductions

This module formalizes the Schreier metric formulas and coarse-geometric reductions for
commutative monoid actions from Ruijun Wang, *Finite Borel asymptotic dimension of
bounded-to-one commutative monoid actions* (`arXiv:2609.17177`):

1. **Common-future distance formula (`schreierGraph_edist_eq_iInf_wordLength`)**:
   for an additive action $M \curvearrowright X$ of a commutative monoid and any $S \subseteq M$,
   $$d_X(x, y) = \inf\{\ell_S(a) + \ell_S(b) : a, b \in M,\ a +ᵥ x = b +ᵥ y\}.$$
2. **Forward-invariant subsets and forward images (`schreierGraph_edist_subtype_eq`,
   `subtypeVal_vadd_image_isQuasiIsometry`)**: any $M$-invariant subset $A \subseteq X$ is
   isometrically embedded with respect to its intrinsic Schreier metric, and for every
   $c \in \langle S \rangle$, the inclusion $c +ᵥ A \hookrightarrow A$ is a
   $(1, 0, \ell_S(c))$-quasi-isometry.
3. **Independence of the finite generating set (`id_isQuasiIsometry_schreier`)**: changing
   between two finite generating sets $S_1, S_2$ of $M$ induces a bi-Lipschitz equivalence
   (in particular, a quasi-isometry) on $X$.
4. **Bounded equivalence quotients (`quotientMk_isQuasiIsometry`,
   `IsBoundedToOneAction.quotient`)**: if $E$ is a $P$-invariant equivalence relation whose
   classes have uniformly bounded Schreier diameter $D$ and cardinality $C$, then the quotient
   map $X \to X/E$ is a $(D + 1, D, 0)$-quasi-isometry and the induced $P$-action on $X/E$
   remains bounded-to-one.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2609_17177

open scoped ENNReal

section SubtypeAndVaddImage

/-- The restricted additive action of `M` on an `M`-invariant subset `A ⊆ X`. -/
@[expose, instance_reducible]
def subtypeAddAction {M X : Type*} [AddMonoid M] [AddAction M X] (A : Set X)
    (hInv : ∀ (m : M) {x : X}, x ∈ A → m +ᵥ x ∈ A) : AddAction M A where
  vadd m x := ⟨m +ᵥ x.1, hInv m x.2⟩
  zero_vadd x := Subtype.ext (zero_vadd M x.1)
  add_vadd m n x := Subtype.ext (add_vadd m n x.1)

/-- Action of `m : M` on a subtype element in `subtypeAddAction A hInv`. -/
@[simp]
lemma subtypeAddAction_vadd {M X : Type*} [AddMonoid M] [AddAction M X] (A : Set X)
    (hInv : ∀ (m : M) {x : X}, x ∈ A → m +ᵥ x ∈ A) (m : M) (x : A) :
    (@VAdd.vadd M A (subtypeAddAction A hInv).toVAdd m x).1 = m +ᵥ x.1 :=
  rfl

/-- For a commutative monoid action $M \curvearrowright X$, the forward image
$c +ᵥ A = \{c +ᵥ x : x \in A\}$ of an $M$-invariant set $A$ is again $M$-invariant. -/
lemma vaddImage_invariant {M X : Type*} [AddCommMonoid M] [AddAction M X] {A : Set X}
    (hInv : ∀ (m : M) {x : X}, x ∈ A → m +ᵥ x ∈ A) (c : M) :
    ∀ (m : M) {y : X}, y ∈ (fun x : X ↦ c +ᵥ x) '' A → m +ᵥ y ∈ (fun x : X ↦ c +ᵥ x) '' A := by
  rintro m _ ⟨x, hx, rfl⟩
  refine ⟨m +ᵥ x, hInv m hx, ?_⟩
  dsimp only
  rw [← add_vadd, add_comm c m, add_vadd]

/-- Every forward image $c +ᵥ A$ of an $M$-invariant set $A$ is contained in $A$. -/
lemma vaddImage_subset {M X : Type*} [AddMonoid M] [AddAction M X] {A : Set X}
    (hInv : ∀ (m : M) {x : X}, x ∈ A → m +ᵥ x ∈ A) (c : M) :
    (fun x : X ↦ c +ᵥ x) '' A ⊆ A := by
  rintro _ ⟨x, hx, rfl⟩
  exact hInv c hx

end SubtypeAndVaddImage

section CommonFutureFormula

private lemma exists_list_of_wordLength_ne_top {M : Type*} [AddCommMonoid M] {S : Finset M}
    {p : M} (hp : wordLength S p ≠ ⊤) :
    ∃ l : List M, (∀ x ∈ l, x ∈ S) ∧ l.sum = p ∧ (l.length : ℕ∞) = wordLength S p := by
  let L : Set ℕ∞ :=
    {m : ℕ∞ | ∃ l : List M, (∀ x ∈ l, x ∈ S) ∧ l.sum = p ∧ (l.length : ℕ∞) = m}
  have hne : L.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have htop : wordLength S p = ⊤ := by
      change sInf L = ⊤
      rw [hemp, sInf_empty]
    exact hp htop
  exact csInf_mem hne

private lemma schreierGraph_edist_vadd_one_step {M X : Type*} [AddMonoid M] [AddAction M X]
    {S : Finset M} {s : M} (hs : s ∈ S) (x : X) :
    (schreierGraph S X).edist x (s +ᵥ x) ≤ 1 := by
  by_cases hxeq : x = s +ᵥ x
  · rw [← hxeq, SimpleGraph.edist_self]
    exact zero_le
  · have hadj : (schreierGraph S X).Adj x (s +ᵥ x) := ⟨hxeq, s, hs, Or.inl rfl⟩
    exact (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le

private lemma schreierGraph_edist_list_sum_vadd_le {M X : Type*} [AddMonoid M] [AddAction M X]
    {S : Finset M} (l : List M) (hl : ∀ s ∈ l, s ∈ S) (x : X) :
    (schreierGraph S X).edist x (l.sum +ᵥ x) ≤ (l.length : ℕ∞) := by
  induction l generalizing x with
  | nil =>
    simp [zero_vadd]
  | cons s tl ih =>
    have hs : s ∈ S := hl s (List.mem_cons_self ..)
    have htl : ∀ u ∈ tl, u ∈ S := fun u hu ↦ hl u (List.mem_cons_of_mem s hu)
    rw [List.sum_cons, add_vadd, List.length_cons, Nat.cast_add, Nat.cast_one]
    calc (schreierGraph S X).edist x (s +ᵥ (tl.sum +ᵥ x))
        ≤ (schreierGraph S X).edist x (tl.sum +ᵥ x) +
            (schreierGraph S X).edist (tl.sum +ᵥ x) (s +ᵥ (tl.sum +ᵥ x)) :=
          SimpleGraph.edist_triangle
      _ ≤ (tl.length : ℕ∞) + 1 :=
          add_le_add (ih htl x) (schreierGraph_edist_vadd_one_step hs (tl.sum +ᵥ x))

/-- Translating a point $x \in X$ by $p \in M$ moves it by at most $\ell_S(p)$ in the Schreier
graph metric. -/
theorem schreierGraph_edist_vadd_le_wordLength {M X : Type*} [AddCommMonoid M] [AddAction M X]
    (S : Finset M) (p : M) (x : X) :
    (schreierGraph S X).edist x (p +ᵥ x) ≤ wordLength S p := by
  by_cases hp : wordLength S p = ⊤
  · rw [hp]
    exact le_top
  · obtain ⟨l, hlS, hlsum, hllen⟩ := exists_list_of_wordLength_ne_top hp
    rw [← hllen, ← hlsum]
    exact schreierGraph_edist_list_sum_vadd_le l hlS x

private lemma exists_common_future_of_walk {M X : Type*} [AddCommMonoid M] [AddAction M X]
    {S : Finset M} {x y : X} (w : (schreierGraph S X).Walk x y) :
    ∃ a b : M, a +ᵥ x = b +ᵥ y ∧ wordLength S a + wordLength S b ≤ (w.length : ℕ∞) := by
  induction w with
  | nil =>
    refine ⟨0, 0, rfl, ?_⟩
    simp
  | cons hadj w' ih =>
    rename_i u z v
    obtain ⟨a', b', hab', hlen'⟩ := ih
    obtain ⟨_, s, hs, hstep⟩ := hadj
    rcases hstep with hfwd | hbwd
    · refine ⟨a' + s, b', ?_, ?_⟩
      · rw [add_vadd, hfwd, hab']
      · calc wordLength S (a' + s) + wordLength S b'
            ≤ (wordLength S a' + wordLength S s) + wordLength S b' :=
              add_le_add (wordLength_add_le S a' s) le_rfl
          _ ≤ (wordLength S a' + 1) + wordLength S b' :=
              add_le_add (add_le_add le_rfl (wordLength_le_one_of_mem hs)) le_rfl
          _ = (wordLength S a' + wordLength S b') + 1 := add_right_comm _ _ _
          _ ≤ (w'.length : ℕ∞) + 1 := add_le_add hlen' le_rfl
          _ = (w'.length + 1 : ℕ) := by simp
    · refine ⟨a', b' + s, ?_, ?_⟩
      · calc a' +ᵥ u = a' +ᵥ (s +ᵥ z) := by rw [hbwd]
          _ = (a' + s) +ᵥ z := (add_vadd a' s z).symm
          _ = (s + a') +ᵥ z := by rw [add_comm]
          _ = s +ᵥ (a' +ᵥ z) := add_vadd s a' z
          _ = s +ᵥ (b' +ᵥ v) := by rw [hab']
          _ = (s + b') +ᵥ v := (add_vadd s b' v).symm
          _ = (b' + s) +ᵥ v := by rw [add_comm]
      · calc wordLength S a' + wordLength S (b' + s)
            ≤ wordLength S a' + (wordLength S b' + wordLength S s) :=
              add_le_add le_rfl (wordLength_add_le S b' s)
          _ ≤ wordLength S a' + (wordLength S b' + 1) :=
              add_le_add le_rfl (add_le_add le_rfl (wordLength_le_one_of_mem hs))
          _ = (wordLength S a' + wordLength S b') + 1 := (add_assoc _ _ _).symm
          _ ≤ (w'.length : ℕ∞) + 1 := add_le_add hlen' le_rfl
          _ = (w'.length + 1 : ℕ) := by simp

/-- **Common-future distance formula**: for any action $M \curvearrowright X$ of a commutative
monoid and any finite subset $S \subseteq M$, the extended path distance in `schreierGraph S X`
equals the infimum of $\ell_S(a) + \ell_S(b)$ over all common futures $a +ᵥ x = b +ᵥ y$. -/
theorem schreierGraph_edist_eq_iInf_wordLength {M X : Type*} [AddCommMonoid M] [AddAction M X]
    (S : Finset M) (x y : X) :
    (schreierGraph S X).edist x y =
      sInf {n : ℕ∞ | ∃ a b : M, a +ᵥ x = b +ᵥ y ∧ wordLength S a + wordLength S b = n} := by
  apply le_antisymm
  · refine le_sInf ?_
    rintro n ⟨a, b, hab, rfl⟩
    have hsymm : (schreierGraph S X).edist (a +ᵥ x) y = (schreierGraph S X).edist y (b +ᵥ y) := by
      rw [hab, SimpleGraph.edist_comm]
    calc (schreierGraph S X).edist x y
        ≤ (schreierGraph S X).edist x (a +ᵥ x) + (schreierGraph S X).edist (a +ᵥ x) y :=
          SimpleGraph.edist_triangle
      _ = (schreierGraph S X).edist x (a +ᵥ x) + (schreierGraph S X).edist y (b +ᵥ y) := by
          rw [hsymm]
      _ ≤ wordLength S a + wordLength S b :=
          add_le_add (schreierGraph_edist_vadd_le_wordLength S a x)
            (schreierGraph_edist_vadd_le_wordLength S b y)
  · refine le_iInf fun w ↦ ?_
    obtain ⟨a, b, hab, hlen⟩ := exists_common_future_of_walk w
    exact le_trans (sInf_le ⟨a, b, hab, rfl⟩) hlen

/-- Every $M$-invariant subset $A \subseteq X$ is isometrically embedded in $X$ when equipped
with its intrinsic Schreier graph distance. -/
theorem schreierGraph_edist_subtype_eq {M X : Type*} [AddCommMonoid M] [AddAction M X]
    (S : Finset M) (A : Set X) (hInv : ∀ (m : M) {x : X}, x ∈ A → m +ᵥ x ∈ A)
    {x y : X} (hx : x ∈ A) (hy : y ∈ A) :
    (@schreierGraph M _ S A (subtypeAddAction A hInv)).edist ⟨x, hx⟩ ⟨y, hy⟩ =
      (schreierGraph S X).edist x y := by
  rw [@schreierGraph_edist_eq_iInf_wordLength M A _ (subtypeAddAction A hInv) S ⟨x, hx⟩ ⟨y, hy⟩,
    schreierGraph_edist_eq_iInf_wordLength S x y]
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq, Subtype.ext_iff]
  rfl

/-- The inclusion of the forward image $c +ᵥ A \hookrightarrow A$ is a
$(1, 0, \ell_S(c))$-quasi-isometry between their intrinsic Schreier extended metric spaces
whenever $A \subseteq X$ is $M$-invariant and $c \in \langle S \rangle$. -/
theorem subtypeVal_vadd_image_isQuasiIsometry {M X : Type*} [AddCommMonoid M] [AddAction M X]
    (S : Finset M) (A : Set X) (hInv : ∀ (m : M) {x : X}, x ∈ A → m +ᵥ x ∈ A)
    {c : M} (hc : c ∈ AddSubmonoid.closure (S : Set M)) :
    @IsQuasiIsometry
      ((fun x : X ↦ c +ᵥ x) '' A) A
      (@schreierEMetricSpace M _ S ((fun x : X ↦ c +ᵥ x) '' A)
        (subtypeAddAction _ (vaddImage_invariant hInv c)))
      (@schreierEMetricSpace M _ S A (subtypeAddAction A hInv))
      1 0 (finWordLength S c : NNReal)
      (Set.inclusion (vaddImage_subset hInv c)) := by
  let cA : Set X := (fun x : X ↦ c +ᵥ x) '' A
  let hInvC : ∀ (m : M) {y : X}, y ∈ cA → m +ᵥ y ∈ cA := vaddImage_invariant hInv c
  let hSub : cA ⊆ A := vaddImage_subset hInv c
  refine ⟨⟨le_rfl, fun y₁ y₂ ↦ ?_⟩, fun z ↦ ?_⟩
  · have hdist :
        @edist A (@PseudoEMetricSpace.toEDist A
          (@schreierEMetricSpace M _ S A (subtypeAddAction A hInv)))
          (Set.inclusion hSub y₁) (Set.inclusion hSub y₂) =
        @edist cA (@PseudoEMetricSpace.toEDist cA
          (@schreierEMetricSpace M _ S cA (subtypeAddAction cA hInvC))) y₁ y₂ := by
      change ((@schreierGraph M _ S A (subtypeAddAction A hInv)).edist
        ⟨y₁.1, hSub y₁.2⟩ ⟨y₂.1, hSub y₂.2⟩).toENNReal =
        ((@schreierGraph M _ S cA (subtypeAddAction cA hInvC)).edist
          ⟨y₁.1, y₁.2⟩ ⟨y₂.1, y₂.2⟩).toENNReal
      rw [schreierGraph_edist_subtype_eq S A hInv (hSub y₁.2) (hSub y₂.2),
        schreierGraph_edist_subtype_eq S cA hInvC y₁.2 y₂.2]
    rw [hdist]
    simp
  · refine ⟨⟨c +ᵥ z.1, ⟨z.1, z.2, rfl⟩⟩, ?_⟩
    change ((@schreierGraph M _ S A (subtypeAddAction A hInv)).edist
      ⟨c +ᵥ z.1, hInv c z.2⟩ ⟨z.1, z.2⟩).toENNReal ≤ ((finWordLength S c : NNReal) : ℝ≥0∞)
    rw [schreierGraph_edist_subtype_eq S A hInv (hInv c z.2) z.2, SimpleGraph.edist_comm]
    have hle : (schreierGraph S X).edist z.1 (c +ᵥ z.1) ≤ (finWordLength S c : ℕ∞) := by
      rw [coe_finWordLength_of_mem_closure hc]
      exact schreierGraph_edist_vadd_le_wordLength S c z.1
    simpa using ENat.toENNReal_mono hle

/-- Existential quasi-isometry corollary for the inclusion $c +ᵥ A \hookrightarrow A$. -/
theorem isEMetricQuasiIsometric_vadd_image {M X : Type*} [AddCommMonoid M] [AddAction M X]
    (S : Finset M) (A : Set X) (hInv : ∀ (m : M) {x : X}, x ∈ A → m +ᵥ x ∈ A)
    {c : M} (hc : c ∈ AddSubmonoid.closure (S : Set M)) :
    @IsQuasiIsometric
      ((fun x : X ↦ c +ᵥ x) '' A) A
      (@schreierEMetricSpace M _ S ((fun x : X ↦ c +ᵥ x) '' A)
        (subtypeAddAction _ (vaddImage_invariant hInv c)))
      (@schreierEMetricSpace M _ S A (subtypeAddAction A hInv)) :=
  ⟨1, 0, (finWordLength S c : NNReal), Set.inclusion (vaddImage_subset hInv c),
    subtypeVal_vadd_image_isQuasiIsometry S A hInv hc⟩

end CommonFutureFormula

section GeneratingSetInvariance

private lemma wordLength_list_sum_le_sup_mul {M : Type*} [AddCommMonoid M]
    (S₁ S₂ : Finset M) (hS₂ : AddSubmonoid.closure (S₂ : Set M) = ⊤)
    (l : List M) (hl : ∀ s ∈ l, s ∈ S₁) :
    wordLength S₂ l.sum ≤ (l.length : ℕ∞) * ((S₁.sup (finWordLength S₂) : ℕ) : ℕ∞) := by
  let supVal : ℕ := S₁.sup (finWordLength S₂)
  induction l with
  | nil => simp
  | cons s tl ih =>
    have hs : s ∈ S₁ := hl s (List.mem_cons_self ..)
    have htl : ∀ u ∈ tl, u ∈ S₁ := fun u hu ↦ hl u (List.mem_cons_of_mem s hu)
    have hs_mem : s ∈ AddSubmonoid.closure (S₂ : Set M) := hS₂ ▸ trivial
    have hs_le : wordLength S₂ s ≤ (supVal : ℕ∞) := by
      rw [← coe_finWordLength_of_mem_closure hs_mem]
      exact Nat.cast_le.mpr (Finset.le_sup hs)
    rw [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    calc wordLength S₂ (s + tl.sum)
        ≤ wordLength S₂ s + wordLength S₂ tl.sum := wordLength_add_le S₂ s tl.sum
      _ ≤ (supVal : ℕ∞) + (tl.length : ℕ∞) * (supVal : ℕ∞) := add_le_add hs_le (ih htl)
      _ = (tl.length : ℕ∞) * (supVal : ℕ∞) + (supVal : ℕ∞) := add_comm _ _

private lemma wordLength_le_const_mul_wordLength {M : Type*} [AddCommMonoid M]
    (S₁ S₂ : Finset M) (hS₂ : AddSubmonoid.closure (S₂ : Set M) = ⊤)
    {a : ℕ} (ha : S₁.sup (finWordLength S₂) + 1 ≤ a) (p : M) :
    wordLength S₂ p ≤ (a : ℕ∞) * wordLength S₁ p := by
  by_cases hp : wordLength S₁ p = ⊤
  · rw [hp]
    have ha_ne : (a : ℕ∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [ENat.mul_top ha_ne]
    exact le_top
  · obtain ⟨l, hlS, hlsum, hllen⟩ := exists_list_of_wordLength_ne_top hp
    have hsup : ((S₁.sup (finWordLength S₂) : ℕ) : ℕ∞) ≤ (a : ℕ∞) :=
      Nat.cast_le.mpr (by omega)
    calc wordLength S₂ p = wordLength S₂ l.sum := by rw [hlsum]
      _ ≤ (l.length : ℕ∞) * ((S₁.sup (finWordLength S₂) : ℕ) : ℕ∞) :=
          wordLength_list_sum_le_sup_mul S₁ S₂ hS₂ l hlS
      _ ≤ (l.length : ℕ∞) * (a : ℕ∞) := mul_le_mul_of_nonneg_left hsup zero_le
      _ = (a : ℕ∞) * wordLength S₁ p := by rw [mul_comm, hllen]

private lemma schreierGraph_edist_le_const_mul {M X : Type*} [AddCommMonoid M] [AddAction M X]
    (S₁ S₂ : Finset M) (hS₂ : AddSubmonoid.closure (S₂ : Set M) = ⊤)
    {a : ℕ} (ha : S₁.sup (finWordLength S₂) + 1 ≤ a) (x y : X) :
    (schreierGraph S₂ X).edist x y ≤ (a : ℕ∞) * (schreierGraph S₁ X).edist x y := by
  by_cases htop : (schreierGraph S₁ X).edist x y = ⊤
  · rw [htop]
    have ha_ne : (a : ℕ∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [ENat.mul_top ha_ne]
    exact le_top
  · obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top htop
    obtain ⟨u, v, huv, hlen⟩ := exists_common_future_of_walk w
    have hfuture : (schreierGraph S₂ X).edist x y ≤ wordLength S₂ u + wordLength S₂ v := by
      rw [schreierGraph_edist_eq_iInf_wordLength]
      exact sInf_le ⟨u, v, huv, rfl⟩
    calc (schreierGraph S₂ X).edist x y
        ≤ wordLength S₂ u + wordLength S₂ v := hfuture
      _ ≤ (a : ℕ∞) * wordLength S₁ u + (a : ℕ∞) * wordLength S₁ v :=
          add_le_add (wordLength_le_const_mul_wordLength S₁ S₂ hS₂ ha u)
            (wordLength_le_const_mul_wordLength S₁ S₂ hS₂ ha v)
      _ = (a : ℕ∞) * (wordLength S₁ u + wordLength S₁ v) := (mul_add _ _ _).symm
      _ ≤ (a : ℕ∞) * (w.length : ℕ∞) := mul_le_mul_of_nonneg_left hlen zero_le
      _ = (a : ℕ∞) * (schreierGraph S₁ X).edist x y := by rw [hw]

/-- Changing between two finite generating sets $S_1, S_2$ of a commutative monoid $M$ makes the
identity map `id : X → X` a quasi-isometry between the corresponding Schreier extended metric
spaces. -/
theorem id_isQuasiIsometry_schreier {M X : Type*} [AddCommMonoid M] [AddAction M X]
    (S₁ S₂ : Finset M)
    (hS₁ : AddSubmonoid.closure (S₁ : Set M) = ⊤)
    (hS₂ : AddSubmonoid.closure (S₂ : Set M) = ⊤) :
    @IsQuasiIsometry X X (schreierEMetricSpace S₁ X) (schreierEMetricSpace S₂ X)
      ((S₁.sup (finWordLength S₂) + S₂.sup (finWordLength S₁) + 1 : ℕ) : NNReal) 0 0 id := by
  let a : ℕ := S₁.sup (finWordLength S₂) + S₂.sup (finWordLength S₁) + 1
  refine ⟨⟨by exact_mod_cast (show 1 ≤ a by omega), fun x y ↦ ?_⟩, fun y ↦ ⟨y, ?_⟩⟩
  · have h12 : (schreierGraph S₂ X).edist x y ≤ (a : ℕ∞) * (schreierGraph S₁ X).edist x y :=
      schreierGraph_edist_le_const_mul S₁ S₂ hS₂ (by omega) x y
    have h21 : (schreierGraph S₁ X).edist x y ≤ (a : ℕ∞) * (schreierGraph S₂ X).edist x y :=
      schreierGraph_edist_le_const_mul S₂ S₁ hS₁ (by omega) x y
    constructor
    · simp only [id_eq, ENNReal.coe_zero, add_zero, ENNReal.coe_natCast]
      change ((schreierGraph S₂ X).edist x y).toENNReal ≤
        (a : ℝ≥0∞) * ((schreierGraph S₁ X).edist x y).toENNReal
      have hm := ENat.toENNReal_mono h12
      rw [ENat.toENNReal_mul, ENat.toENNReal_coe] at hm
      exact hm
    · simp only [id_eq, ENNReal.coe_zero, add_zero, ENNReal.coe_natCast]
      change ((schreierGraph S₁ X).edist x y).toENNReal ≤
        (a : ℝ≥0∞) * ((schreierGraph S₂ X).edist x y).toENNReal
      have hm := ENat.toENNReal_mono h21
      rw [ENat.toENNReal_mul, ENat.toENNReal_coe] at hm
      exact hm
  · simp only [id_eq, ENNReal.coe_zero]
    change ((schreierGraph S₂ X).edist y y).toENNReal ≤ 0
    simp

/-- Any two finite generating sets of a commutative monoid induce quasi-isometric Schreier
extended metric spaces on $X$. -/
theorem id_isEMetricQuasiIsometric_schreier {M X : Type*} [AddCommMonoid M] [AddAction M X]
    (S₁ S₂ : Finset M)
    (hS₁ : AddSubmonoid.closure (S₁ : Set M) = ⊤)
    (hS₂ : AddSubmonoid.closure (S₂ : Set M) = ⊤) :
    @IsQuasiIsometric X X (schreierEMetricSpace S₁ X) (schreierEMetricSpace S₂ X) :=
  ⟨((S₁.sup (finWordLength S₂) + S₂.sup (finWordLength S₁) + 1 : ℕ) : NNReal), 0, 0, id,
    id_isQuasiIsometry_schreier S₁ S₂ hS₁ hS₂⟩

end GeneratingSetInvariance

section BoundedEquivalenceQuotient

/-- The induced additive action of `P` on `Quotient E` for a `P`-invariant equivalence
relation `E`. -/
@[expose, instance_reducible]
def quotientAddAction {P X : Type*} [AddMonoid P] [AddAction P X] (E : Setoid X)
    (hInv : ∀ (p : P) {x y : X}, E x y → E (p +ᵥ x) (p +ᵥ y)) : AddAction P (Quotient E) where
  vadd p := Quotient.map (fun x ↦ p +ᵥ x) (fun _ _ hxy ↦ hInv p hxy)
  zero_vadd q := Quotient.inductionOn q fun x ↦ congrArg (Quotient.mk E) (zero_vadd P x)
  add_vadd p₁ p₂ q := Quotient.inductionOn q fun x ↦ congrArg (Quotient.mk E) (add_vadd p₁ p₂ x)

/-- Translation on `Quotient E` commutes with `Quotient.mk E`. -/
@[simp]
lemma quotientAddAction_vadd_mk {P X : Type*} [AddMonoid P] [AddAction P X] (E : Setoid X)
    (hInv : ∀ (p : P) {x y : X}, E x y → E (p +ᵥ x) (p +ᵥ y)) (p : P) (x : X) :
    @VAdd.vadd P (Quotient E) (quotientAddAction E hInv).toVAdd p (Quotient.mk E x) =
      Quotient.mk E (p +ᵥ x) :=
  rfl

/-- Edges of `schreierGraph S X` descend to paths of length at most `1` in `Quotient E`,
so the quotient map is $1$-Lipschitz in the Schreier graph extended metric. -/
theorem quotientMk_schreierGraph_edist_le {P X : Type*} [AddMonoid P] [AddAction P X]
    (S : Finset P) (E : Setoid X)
    (hInv : ∀ (p : P) {x y : X}, E x y → E (p +ᵥ x) (p +ᵥ y)) (x y : X) :
    (@schreierGraph P _ S (Quotient E) (quotientAddAction E hInv)).edist
      (Quotient.mk E x) (Quotient.mk E y) ≤ (schreierGraph S X).edist x y := by
  let instQ : AddAction P (Quotient E) := quotientAddAction E hInv
  refine le_iInf fun w ↦ ?_
  induction w with
  | nil => simp
  | cons hadj w' ih =>
    rename_i u z v
    obtain ⟨_, s, hs, hstep⟩ := hadj
    have hstepQ :
        @VAdd.vadd P (Quotient E) instQ.toVAdd s (Quotient.mk E u) = Quotient.mk E z ∨
          @VAdd.vadd P (Quotient E) instQ.toVAdd s (Quotient.mk E z) = Quotient.mk E u := by
      rcases hstep with hfwd | hbwd
      · exact Or.inl (congrArg (Quotient.mk E) hfwd)
      · exact Or.inr (congrArg (Quotient.mk E) hbwd)
    have hedge :
        (@schreierGraph P _ S (Quotient E) instQ).edist
          (Quotient.mk E u) (Quotient.mk E z) ≤ 1 := by
      by_cases heq : Quotient.mk E u = Quotient.mk E z
      · rw [heq, SimpleGraph.edist_self]
        exact zero_le
      · exact (SimpleGraph.edist_eq_one_iff_adj.mpr
          (show (@schreierGraph P _ S (Quotient E) instQ).Adj _ _ from
            ⟨heq, s, hs, hstepQ⟩)).le
    calc (@schreierGraph P _ S (Quotient E) instQ).edist (Quotient.mk E u) (Quotient.mk E v)
        ≤ (@schreierGraph P _ S (Quotient E) instQ).edist (Quotient.mk E u) (Quotient.mk E z) +
            (@schreierGraph P _ S (Quotient E) instQ).edist (Quotient.mk E z) (Quotient.mk E v) :=
          SimpleGraph.edist_triangle
      _ ≤ 1 + (w'.length : ℕ∞) := add_le_add hedge ih
      _ = (w'.length + 1 : ℕ) := by simp [add_comm]

private lemma walk_lift_edist_bound {P X : Type*} [AddMonoid P] [AddAction P X]
    (S : Finset P) (E : Setoid X)
    (hInv : ∀ (p : P) {x y : X}, E x y → E (p +ᵥ x) (p +ᵥ y))
    {D : ℕ} (hDiam : ∀ x y : X, E x y → (schreierGraph S X).edist x y ≤ (D : ℕ∞))
    {q₁ q₂ : Quotient E}
    (w : (@schreierGraph P _ S (Quotient E) (quotientAddAction E hInv)).Walk q₁ q₂) :
    ∀ x₁ x₂ : X, Quotient.mk E x₁ = q₁ → Quotient.mk E x₂ = q₂ →
      (schreierGraph S X).edist x₁ x₂ ≤ ((D + 1 : ℕ) : ℕ∞) * (w.length : ℕ∞) + (D : ℕ∞) := by
  let instQ : AddAction P (Quotient E) := quotientAddAction E hInv
  induction w with
  | nil =>
    intro x₁ x₂ hx₁ hx₂
    have hEx : E x₁ x₂ := Quotient.exact (hx₁.trans hx₂.symm)
    simpa using hDiam x₁ x₂ hEx
  | cons hadj w' ih =>
    rename_i q₁ q q₂
    intro x₁ x₂ hx₁ hx₂
    obtain ⟨_, s, hs, hstep⟩ := hadj
    have hstep_bound :
        ∃ z : X, Quotient.mk E z = q ∧ (schreierGraph S X).edist x₁ z ≤ ((D + 1 : ℕ) : ℕ∞) := by
      rcases hstep with hfwd | hbwd
      · refine ⟨s +ᵥ x₁, ?_, ?_⟩
        · change @VAdd.vadd P (Quotient E) instQ.toVAdd s (Quotient.mk E x₁) = q
          rw [hx₁]
          exact hfwd
        · calc (schreierGraph S X).edist x₁ (s +ᵥ x₁) ≤ 1 :=
                schreierGraph_edist_vadd_one_step hs x₁
            _ ≤ ((D + 1 : ℕ) : ℕ∞) := Nat.cast_le.mpr (by omega)
      · obtain ⟨z, hz⟩ := Quotient.exists_rep q
        have hEx : E x₁ (s +ᵥ z) := by
          apply Quotient.exact
          have hsz : Quotient.mk E (s +ᵥ z) = q₁ := by
            change @VAdd.vadd P (Quotient E) instQ.toVAdd s (Quotient.mk E z) = q₁
            rw [hz]
            exact hbwd
          exact hx₁.trans hsz.symm
        refine ⟨z, hz, ?_⟩
        have hsz : (schreierGraph S X).edist (s +ᵥ z) z ≤ 1 := by
          rw [SimpleGraph.edist_comm]
          exact schreierGraph_edist_vadd_one_step hs z
        calc (schreierGraph S X).edist x₁ z
            ≤ (schreierGraph S X).edist x₁ (s +ᵥ z) + (schreierGraph S X).edist (s +ᵥ z) z :=
              SimpleGraph.edist_triangle
          _ ≤ (D : ℕ∞) + 1 := add_le_add (hDiam x₁ (s +ᵥ z) hEx) hsz
          _ = ((D + 1 : ℕ) : ℕ∞) := by simp
    obtain ⟨z, hz, hxz⟩ := hstep_bound
    calc (schreierGraph S X).edist x₁ x₂
        ≤ (schreierGraph S X).edist x₁ z + (schreierGraph S X).edist z x₂ :=
          SimpleGraph.edist_triangle
      _ ≤ ((D + 1 : ℕ) : ℕ∞) + (((D + 1 : ℕ) : ℕ∞) * (w'.length : ℕ∞) + (D : ℕ∞)) :=
          add_le_add hxz (ih z x₂ hz hx₂)
      _ = ((D + 1 : ℕ) : ℕ∞) * (w'.length + 1 : ℕ) + (D : ℕ∞) := by
          simp only [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
          ac_rfl

/-- Lower metric distortion bound for a bounded-diameter equivalence quotient:
$d_X(x, y) \le (D + 1)\, d_{X/E}(\pi x, \pi y) + D$. -/
theorem schreierGraph_edist_le_quotientMk {P X : Type*} [AddMonoid P] [AddAction P X]
    (S : Finset P) (E : Setoid X)
    (hInv : ∀ (p : P) {x y : X}, E x y → E (p +ᵥ x) (p +ᵥ y))
    {D : ℕ} (hDiam : ∀ x y : X, E x y → (schreierGraph S X).edist x y ≤ (D : ℕ∞))
    (x y : X) :
    (schreierGraph S X).edist x y ≤
      ((D + 1 : ℕ) : ℕ∞) *
        (@schreierGraph P _ S (Quotient E) (quotientAddAction E hInv)).edist
          (Quotient.mk E x) (Quotient.mk E y) + (D : ℕ∞) := by
  let instQ : AddAction P (Quotient E) := quotientAddAction E hInv
  by_cases htop :
      (@schreierGraph P _ S (Quotient E) instQ).edist (Quotient.mk E x) (Quotient.mk E y) = ⊤
  · rw [htop]
    have hd_ne : ((D + 1 : ℕ) : ℕ∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [ENat.mul_top hd_ne, top_add]
    exact le_top
  · obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top htop
    rw [← hw]
    exact walk_lift_edist_bound S E hInv hDiam w x y rfl rfl

/-- **Bounded equivalence quotient (quasi-isometry)**: if $E$ is a $P$-invariant equivalence
relation whose classes have Schreier diameter at most $D$, then `Quotient.mk E : X → Quotient E`
is a $(D + 1, D, 0)$-quasi-isometry between the Schreier extended metric spaces. -/
theorem quotientMk_isQuasiIsometry {P X : Type*} [AddMonoid P] [AddAction P X]
    (S : Finset P) (E : Setoid X)
    (hInv : ∀ (p : P) {x y : X}, E x y → E (p +ᵥ x) (p +ᵥ y))
    {D : ℕ} (hDiam : ∀ x y : X, E x y → (schreierGraph S X).edist x y ≤ (D : ℕ∞)) :
    @IsQuasiIsometry X (Quotient E)
      (schreierEMetricSpace S X)
      (@schreierEMetricSpace P _ S (Quotient E) (quotientAddAction E hInv))
      ((D + 1 : ℕ) : NNReal) (D : NNReal) 0 (Quotient.mk E) := by
  let instQ : AddAction P (Quotient E) := quotientAddAction E hInv
  refine ⟨⟨by exact_mod_cast (show 1 ≤ D + 1 by omega), fun x y ↦ ?_⟩,
    fun q ↦ Quotient.inductionOn q fun x ↦ ⟨x, ?_⟩⟩
  · constructor
    · simp only [ENNReal.coe_natCast]
      change ((@schreierGraph P _ S (Quotient E) instQ).edist
          (Quotient.mk E x) (Quotient.mk E y)).toENNReal ≤
        ((D + 1 : ℕ) : ℝ≥0∞) * ((schreierGraph S X).edist x y).toENNReal + (D : ℝ≥0∞)
      have hle :
          (@schreierGraph P _ S (Quotient E) instQ).edist (Quotient.mk E x) (Quotient.mk E y) ≤
            ((D + 1 : ℕ) : ℕ∞) * (schreierGraph S X).edist x y + (D : ℕ∞) :=
        calc (@schreierGraph P _ S (Quotient E) instQ).edist (Quotient.mk E x) (Quotient.mk E y)
            ≤ (schreierGraph S X).edist x y :=
              quotientMk_schreierGraph_edist_le S E hInv x y
          _ = 1 * (schreierGraph S X).edist x y + 0 := by simp
          _ ≤ ((D + 1 : ℕ) : ℕ∞) * (schreierGraph S X).edist x y + (D : ℕ∞) :=
              add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) zero_le)
                zero_le
      have hm := ENat.toENNReal_mono hle
      rw [ENat.toENNReal_add, ENat.toENNReal_mul, ENat.toENNReal_coe, ENat.toENNReal_coe] at hm
      exact hm
    · simp only [ENNReal.coe_natCast]
      change ((schreierGraph S X).edist x y).toENNReal ≤
        ((D + 1 : ℕ) : ℝ≥0∞) *
          ((@schreierGraph P _ S (Quotient E) instQ).edist
            (Quotient.mk E x) (Quotient.mk E y)).toENNReal +
          (D : ℝ≥0∞)
      have hm := ENat.toENNReal_mono (schreierGraph_edist_le_quotientMk S E hInv hDiam x y)
      rw [ENat.toENNReal_add, ENat.toENNReal_mul, ENat.toENNReal_coe, ENat.toENNReal_coe] at hm
      exact hm
  · simp only [ENNReal.coe_zero]
    change ((@schreierGraph P _ S (Quotient E) instQ).edist
      (Quotient.mk E x) (Quotient.mk E x)).toENNReal ≤ 0
    simp

/-- Existential quasi-isometry corollary for a bounded-diameter equivalence quotient. -/
theorem isEMetricQuasiIsometric_quotient {P X : Type*} [AddMonoid P] [AddAction P X]
    (S : Finset P) (E : Setoid X)
    (hInv : ∀ (p : P) {x y : X}, E x y → E (p +ᵥ x) (p +ᵥ y))
    {D : ℕ} (hDiam : ∀ x y : X, E x y → (schreierGraph S X).edist x y ≤ (D : ℕ∞)) :
    @IsQuasiIsometric X (Quotient E)
      (schreierEMetricSpace S X)
      (@schreierEMetricSpace P _ S (Quotient E) (quotientAddAction E hInv)) :=
  ⟨((D + 1 : ℕ) : NNReal), (D : NNReal), 0, Quotient.mk E,
    quotientMk_isQuasiIsometry S E hInv hDiam⟩

/-- **Bounded equivalence quotient (bounded-to-one preservation)**: if $P \curvearrowright X$ is
bounded-to-one and every $E$-equivalence class has at most $C$ elements, then the induced
$P$-action on `Quotient E` is bounded-to-one (with fiber bound $k_p C$ for each $p \in P$). -/
theorem IsBoundedToOneAction.quotient {P X : Type*} [AddCommMonoid P] [AddAction P X]
    (hAct : IsBoundedToOneAction P X) (E : Setoid X)
    (hInv : ∀ (p : P) {x y : X}, E x y → E (p +ᵥ x) (p +ᵥ y))
    {C : ℕ} (hCard : ∀ x : X, {y : X | E x y}.encard ≤ (C : ℕ∞)) :
    @IsBoundedToOneAction P _ (Quotient E) (quotientAddAction E hInv) := by
  classical
  let instQ : AddAction P (Quotient E) := quotientAddAction E hInv
  intro p
  obtain ⟨k, hk⟩ := hAct p
  refine ⟨k * C, fun q₀ ↦ Quotient.inductionOn q₀ fun x₀ ↦ ?_⟩
  let F : Set (Quotient E) :=
    (fun q : Quotient E ↦ @VAdd.vadd P (Quotient E) instQ.toVAdd p q) ⁻¹' {Quotient.mk E x₀}
  let Cls : Set X := {y : X | E x₀ y}
  let U : Set X := (fun x : X ↦ p +ᵥ x) ⁻¹' Cls
  have hF_sub : F ⊆ (Quotient.mk E) '' U := by
    intro q hq
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    refine ⟨x, ?_, rfl⟩
    change E x₀ (p +ᵥ x)
    exact E.symm (Quotient.exact hq)
  have hCls_fin : Cls.Finite := Set.encard_lt_top_iff.mp
    (lt_of_le_of_lt (hCard x₀) (ENat.natCast_lt_top C))
  have hU_eq : U = ⋃ y ∈ hCls_fin.toFinset, (fun x : X ↦ p +ᵥ x) ⁻¹' {y} := by
    ext x
    simp [U, Cls]
  have hU_card : U.encard ≤ ((k * C : ℕ) : ℕ∞) := by
    rw [hU_eq]
    have hsum :
        (⋃ y ∈ hCls_fin.toFinset, (fun x : X ↦ p +ᵥ x) ⁻¹' {y}).encard ≤
          ∑ y ∈ hCls_fin.toFinset, ((fun x : X ↦ p +ᵥ x) ⁻¹' {y}).encard := by
      induction hCls_fin.toFinset using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
        exact le_trans (Set.encard_union_le _ _) (add_le_add le_rfl ih)
    have hcard_le : hCls_fin.toFinset.card ≤ C := by
      rw [← Nat.cast_le (α := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard, hCls_fin.coe_toFinset]
      exact hCard x₀
    calc (⋃ y ∈ hCls_fin.toFinset, (fun x : X ↦ p +ᵥ x) ⁻¹' {y}).encard
        ≤ ∑ y ∈ hCls_fin.toFinset, ((fun x : X ↦ p +ᵥ x) ⁻¹' {y}).encard := hsum
      _ ≤ ∑ _y ∈ hCls_fin.toFinset, (k : ℕ∞) :=
          Finset.sum_le_sum fun y _ ↦ hk y
      _ = (hCls_fin.toFinset.card : ℕ∞) * (k : ℕ∞) := by simp
      _ ≤ (C : ℕ∞) * (k : ℕ∞) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) zero_le
      _ = ((k * C : ℕ) : ℕ∞) := by rw [Nat.cast_mul, mul_comm]
  calc F.encard ≤ ((Quotient.mk E) '' U).encard := Set.encard_mono hF_sub
    _ ≤ U.encard := Set.encard_image_le _ _
    _ ≤ ((k * C : ℕ) : ℕ∞) := hU_card

end BoundedEquivalenceQuotient

end Papers.arxiv_2609_17177
