module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Jagiella,
   "On canonicity of almost linear minimal orders", arXiv:2609.36313 (v2),
   https://arxiv.org/abs/2609.36313v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Interpretation.ParameterizedInterpretation
public import PaperLib.ModelTheory.LinearOrder.StrictOrder
public import Mathlib.Combinatorics.Colex

/-!
# Colexicographical Inductive Dimension Reduction ($n \to 1$)

This module formalizes the inductive core of dimension reduction ($n \to 1$) from Section 5 of
Grzegorz Jagiella, *On canonicity of almost linear minimal orders* (`arXiv:2609.36313v2`) under
standard Lean axioms. Given an $n$-dimensional parameterized interpretation of an infinite linear
order in an arbitrary `L`-structure `M`, we extend the coordinate map from the definable domain
to all of `Fin I.dim → M` and induct on $n \ge 1$ using infinite fibers or the colexicographical
order on finite fibers to obtain a $1$-dimensional definable strict order on `M`.

## Main declarations

- `toColex_lt_toColex_iff_sdiff`: strict colexicographical inequality on `Finset`s characterized
  via strict inequality between set differences `X \ Y` and `Y \ X`.
- `dim_pos_of_infinite`: any interpretation onto an infinite target has positive dimension
  `0 < I.dim`.
- `extCoord`, `extCoord_def`, `extCoord_of_realize`, `extCoord_of_not_realize`,
  `surjective_extCoord`: extension of `I.coord` to the full Cartesian power `Fin I.dim → M`
  and its surjectivity onto `A`.
- `definable_extCoord_lt`, `definable_extCoord_lt_of_order`: `M`-definability of the strict-order
  pullback along `extCoord` for interpretations of `Language.strictOrder` and `Language.order`.
- `exists_definable₂_strictOrder_of_surjective_fin`: inductive reduction from an `n`-dimensional
  surjective definable pullback of an infinite linear order to a `1`-dimensional definable strict
  order on `M` with infinite linear quotient in `M`'s universe.
- `exists_definable₂_strictOrder_nat_of_surjective_fin`: inductive reduction preserving the order
  type `(ℕ, <)` from dimension `n > 0` to dimension `1`.

## Source correspondence

- Section 5, Proposition 5.2 (`minimal2.tex:445-458`):
  `toColex_lt_toColex_iff_sdiff`, `dim_pos_of_infinite`, `extCoord`, `surjective_extCoord`,
  `definable_extCoord_lt`, `definable_extCoord_lt_of_order`,
  `exists_definable₂_strictOrder_of_surjective_fin`,
  `exists_definable₂_strictOrder_nat_of_surjective_fin`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_36313

open Colex Finset.Colex FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe u v w w' u₁ v₁ u₂ v₂ w₁ w₂

/-- In a linear order `A`, colexicographical strict inequality `toColex X < toColex Y` on finite
sets holds if and only if `X ≠ Y` and every element of `X \ Y` is strictly less than some element
of `Y \ X`. -/
theorem toColex_lt_toColex_iff_sdiff {A : Type*} [LinearOrder A] [DecidableEq A]
    (X Y : Finset A) :
    toColex X < toColex Y ↔ X ≠ Y ∧ ∀ x ∈ X \ Y, ∃ y ∈ Y \ X, x < y := by
  rw [toColex_lt_toColex]
  refine and_congr_right' ⟨fun h x hx ↦ ?_, fun h x hxX hxY ↦ ?_⟩
  · rw [Finset.mem_sdiff] at hx
    obtain ⟨y, hyY, hyX, hxy⟩ := h hx.1 hx.2
    exact ⟨y, Finset.mem_sdiff.mpr ⟨hyY, hyX⟩,
      lt_of_le_of_ne hxy (fun heq ↦ hx.2 (heq ▸ hyY))⟩
  · obtain ⟨y, hy, hxy⟩ := h x (Finset.mem_sdiff.mpr ⟨hxX, hxY⟩)
    rw [Finset.mem_sdiff] at hy
    exact ⟨y, hy.1, hy.2, hxy.le⟩

section WholeDomainExtension

section DimAndExtCoord

variable {L₁ : Language.{u₁, v₁}} {A : Type w₁} [L₁.Structure A]
variable {L : Language.{u₂, v₂}} {M : Type w₂} [L.Structure M] {P : Set M}

/-- Any first-order interpretation `I` onto an infinite target carrier `A` has positive tuple
dimension `0 < I.dim`. -/
theorem dim_pos_of_infinite [Infinite A]
    (I : Interpretation L₁ A L M P) : 0 < I.dim := by
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  have hsub : Subsingleton {x : Fin I.dim → M // I.domainFormula.Realize x} := by
    refine ⟨fun x y ↦ Subtype.ext (funext fun i ↦ ?_)⟩
    exact Fin.elim0 (h0 ▸ i)
  have hfin : Finite A := Finite.of_surjective I.coord I.surjective_coord
  exact not_finite A

/-- Extends the coordinate map `I.coord` from the definable domain subtype of `I` to the full
Cartesian power `Fin I.dim → M`, sending any tuple outside `I.domain` to `I.coord d₀`. -/
@[expose]
noncomputable def extCoord (I : Interpretation L₁ A L M P)
    (d₀ : {x : Fin I.dim → M // I.domainFormula.Realize x}) (x : Fin I.dim → M) : A := by
  classical
  exact if hx : I.domainFormula.Realize x then I.coord ⟨x, hx⟩ else I.coord d₀

/-- Definitional unfolding of `extCoord`. -/
theorem extCoord_def (I : Interpretation L₁ A L M P)
    (d₀ : {x : Fin I.dim → M // I.domainFormula.Realize x}) (x : Fin I.dim → M) :
    extCoord I d₀ x =
      let _ := Classical.propDecidable (I.domainFormula.Realize x)
      if hx : I.domainFormula.Realize x then I.coord ⟨x, hx⟩ else I.coord d₀ := rfl

/-- On any tuple `x` realizing `I.domainFormula`, `extCoord I d₀ x` agrees with `I.coord ⟨x, hx⟩`.
-/
@[simp, grind =]
theorem extCoord_of_realize (I : Interpretation L₁ A L M P)
    (d₀ : {x : Fin I.dim → M // I.domainFormula.Realize x})
    {x : Fin I.dim → M} (hx : I.domainFormula.Realize x) :
    extCoord I d₀ x = I.coord ⟨x, hx⟩ := by
  classical
  simp [extCoord, hx]

/-- On any tuple `x` outside `I.domain`, `extCoord I d₀ x` evaluates to `I.coord d₀`. -/
@[simp, grind =]
theorem extCoord_of_not_realize (I : Interpretation L₁ A L M P)
    (d₀ : {x : Fin I.dim → M // I.domainFormula.Realize x})
    {x : Fin I.dim → M} (hx : ¬ I.domainFormula.Realize x) :
    extCoord I d₀ x = I.coord d₀ := by
  classical
  simp [extCoord, hx]

/-- Extending `I.coord` by any base point `d₀` in the domain remains surjective onto `A`. -/
theorem surjective_extCoord (I : Interpretation L₁ A L M P)
    (d₀ : {x : Fin I.dim → M // I.domainFormula.Realize x}) :
    Function.Surjective (extCoord I d₀) := by
  intro a
  obtain ⟨u, rfl⟩ := I.surjective_coord a
  exact ⟨u.1, extCoord_of_realize I d₀ u.2⟩

private lemma definable_univ_of_formula_withConstants {α : Type*}
    (φ : L[[P]].Formula α) :
    (Set.univ : Set M).Definable L {v : α → M | φ.Realize v} :=
  Set.Definable.mono ⟨φ, rfl⟩ (Set.subset_univ P)

private lemma definable_extCoord_rel_aux (I : Interpretation L₁ A L M P)
    (d₀ : {x : Fin I.dim → M // I.domainFormula.Realize x})
    (R : A → A → Prop) (φR : L₁.Formula (Fin 2))
    (hφR : ∀ a b : A, φR.Realize ![a, b] ↔ R a b) :
    (Set.univ : Set M).Definable L
      {p : Fin I.dim ⊕ Fin I.dim → M |
        R (extCoord I d₀ (p ∘ Sum.inl)) (extCoord I d₀ (p ∘ Sum.inr))} := by
  let domL : Set (Fin I.dim ⊕ Fin I.dim → M) :=
    {p | I.domainFormula.Realize (p ∘ Sum.inl)}
  let domR : Set (Fin I.dim ⊕ Fin I.dim → M) :=
    {p | I.domainFormula.Realize (p ∘ Sum.inr)}
  have hdomL : (Set.univ : Set M).Definable L domL :=
    (definable_univ_of_formula_withConstants I.domainFormula).preimage_comp Sum.inl
  have hdomR : (Set.univ : Set M).Definable L domR :=
    (definable_univ_of_formula_withConstants I.domainFormula).preimage_comp Sum.inr
  let ψ : L[[P]].Formula (Fin 2 × Fin I.dim) := I.translateUnaryFormula φR
  have hψ_def : (Set.univ : Set M).Definable L {w : Fin 2 × Fin I.dim → M | ψ.Realize w} :=
    definable_univ_of_formula_withConstants ψ
  let mapTT : (Fin I.dim ⊕ Fin I.dim → M) → (Fin 2 × Fin I.dim → M) :=
    fun p q ↦ Fin.cases (p (Sum.inl q.2)) (fun _ ↦ p (Sum.inr q.2)) q.1
  let mapTF : (Fin I.dim ⊕ Fin I.dim → M) → (Fin 2 × Fin I.dim → M) :=
    fun p q ↦ Fin.cases (p (Sum.inl q.2)) (fun _ ↦ d₀.1 q.2) q.1
  let mapFT : (Fin I.dim ⊕ Fin I.dim → M) → (Fin 2 × Fin I.dim → M) :=
    fun p q ↦ Fin.cases (d₀.1 q.2) (fun _ ↦ p (Sum.inr q.2)) q.1
  let mapFF : (Fin I.dim ⊕ Fin I.dim → M) → (Fin 2 × Fin I.dim → M) :=
    fun _ q ↦ Fin.cases (d₀.1 q.2) (fun _ ↦ d₀.1 q.2) q.1
  have hmapTT : (Set.univ : Set M).DefinableMap L mapTT := fun ⟨q₁, _⟩ ↦ by
    refine Fin.cases ?_ (fun _ ↦ ?_) q₁
    · exact Set.DefinableFun.proj (L := L)
    · exact Set.DefinableFun.proj (L := L)
  have hmapTF : (Set.univ : Set M).DefinableMap L mapTF := fun ⟨q₁, q₂⟩ ↦ by
    refine Fin.cases ?_ (fun _ ↦ ?_) q₁
    · exact Set.DefinableFun.proj (L := L)
    · exact L.definableFun_const _ (Set.mem_univ (d₀.1 q₂))
  have hmapFT : (Set.univ : Set M).DefinableMap L mapFT := fun ⟨q₁, q₂⟩ ↦ by
    refine Fin.cases ?_ (fun _ ↦ ?_) q₁
    · exact L.definableFun_const _ (Set.mem_univ (d₀.1 q₂))
    · exact Set.DefinableFun.proj (L := L)
  have hmapFF : (Set.univ : Set M).DefinableMap L mapFF := fun ⟨q₁, q₂⟩ ↦ by
    refine Fin.cases ?_ (fun _ ↦ ?_) q₁
    · exact L.definableFun_const _ (Set.mem_univ (d₀.1 q₂))
    · exact L.definableFun_const _ (Set.mem_univ (d₀.1 q₂))
  have hTT := hψ_def.preimage_map hmapTT
  have hTF := hψ_def.preimage_map hmapTF
  have hFT := hψ_def.preimage_map hmapFT
  have hFF := hψ_def.preimage_map hmapFF
  have hcomb : (Set.univ : Set M).Definable L
      ((domL ∩ domR ∩ (mapTT ⁻¹' {w | ψ.Realize w})) ∪
       (domL ∩ domRᶜ ∩ (mapTF ⁻¹' {w | ψ.Realize w})) ∪
       (domLᶜ ∩ domR ∩ (mapFT ⁻¹' {w | ψ.Realize w})) ∪
       (domLᶜ ∩ domRᶜ ∩ (mapFF ⁻¹' {w | ψ.Realize w}))) :=
    (((hdomL.inter hdomR).inter hTT).union ((hdomL.inter hdomR.compl).inter hTF)).union
      ((hdomL.compl.inter hdomR).inter hFT) |>.union
      ((hdomL.compl.inter hdomR.compl).inter hFF)
  have hpair (u₀ u₁ : {v : Fin I.dim → M // I.domainFormula.Realize v}) :
      ψ.Realize
          (fun q : Fin 2 × Fin I.dim ↦
            Fin.cases (motive := fun _ ↦ M) (u₀.1 q.2) (fun _ ↦ u₁.1 q.2) q.1) ↔
        R (I.coord u₀) (I.coord u₁) := by
    let x : Fin 2 → {v : Fin I.dim → M // I.domainFormula.Realize v} :=
      fun i ↦ Fin.cases u₀ (fun _ ↦ u₁) i
    have heq₁ :
        (fun q : Fin 2 × Fin I.dim ↦
          Fin.cases (motive := fun _ ↦ M) (u₀.1 q.2) (fun _ ↦ u₁.1 q.2) q.1) =
        fun q : Fin 2 × Fin I.dim ↦ (x q.1).1 q.2 := by
      ext ⟨⟨_ | _ | _, hq⟩, q₂⟩ <;> [rfl; rfl; omega]
    have heq₂ : (fun i : Fin 2 ↦ I.coord (x i)) = ![I.coord u₀, I.coord u₁] := by
      ext ⟨_ | _ | _, hi⟩ <;> [rfl; rfl; omega]
    rw [heq₁, I.realize_translateUnaryFormula_iff φR x, heq₂, hφR]
  convert hcomb using 1
  ext p
  by_cases hL : I.domainFormula.Realize (p ∘ Sum.inl) <;>
    by_cases hR : I.domainFormula.Realize (p ∘ Sum.inr)
  · simp [domL, domR, hL, hR, mapTT, ← hpair ⟨p ∘ Sum.inl, hL⟩ ⟨p ∘ Sum.inr, hR⟩]
  · simp [domL, domR, hL, hR, mapTF, ← hpair ⟨p ∘ Sum.inl, hL⟩ d₀]
  · simp [domL, domR, hL, hR, mapFT, ← hpair d₀ ⟨p ∘ Sum.inr, hR⟩]
  · simp [domL, domR, hL, hR, mapFF, ← hpair d₀ d₀]

end DimAndExtCoord

section StrictOrderExtCoord

variable {A : Type w₁} [LT A] [Language.strictOrder.Structure A]
  [StrictOrderedStructure Language.strictOrder A]
variable {L : Language.{u₂, v₂}} {M : Type w₂} [L.Structure M] {P : Set M}

/-- For any parameterized interpretation `I : Interpretation Language.strictOrder A L M P` and
base point `d₀` in the domain of `I`, the pullback of `<` along `extCoord I d₀` on the full
Cartesian power `Fin I.dim → M` is `M`-definable in `L`. -/
theorem definable_extCoord_lt
    (I : Interpretation Language.strictOrder A L M P)
    (d₀ : {x : Fin I.dim → M // I.domainFormula.Realize x}) :
    (Set.univ : Set M).Definable L
      {p : Fin I.dim ⊕ Fin I.dim → M |
        extCoord I d₀ (p ∘ Sum.inl) < extCoord I d₀ (p ∘ Sum.inr)} := by
  let φlt : Language.strictOrder.Formula (Fin 2) :=
    Relations.formula₂ (ltSymb : Language.strictOrder.Relations 2) (Term.var 0) (Term.var 1)
  refine definable_extCoord_rel_aux I d₀ (· < ·) φlt fun a b ↦ ?_
  simp [φlt]

end StrictOrderExtCoord

section OrderExtCoord

variable {A : Type w₁} [Preorder A] [Language.order.Structure A]
  [Language.order.OrderedStructure A]
variable {L : Language.{u₂, v₂}} {M : Type w₂} [L.Structure M] {P : Set M}

/-- For any parameterized interpretation `I : Interpretation Language.order A L M P` into a
preorder `A` and base point `d₀` in the domain of `I`, the pullback of strict inequality `<` along
`extCoord I d₀` on the full Cartesian power `Fin I.dim → M` is `M`-definable in `L`. -/
theorem definable_extCoord_lt_of_order
    (I : Interpretation Language.order A L M P)
    (d₀ : {x : Fin I.dim → M // I.domainFormula.Realize x}) :
    (Set.univ : Set M).Definable L
      {p : Fin I.dim ⊕ Fin I.dim → M |
        extCoord I d₀ (p ∘ Sum.inl) < extCoord I d₀ (p ∘ Sum.inr)} := by
  let φlt : Language.order.Formula (Fin 2) :=
    (Term.var (Sum.inl 0)).lt (Term.var (Sum.inl 1))
  refine definable_extCoord_rel_aux I d₀ (· < ·) φlt fun a b ↦ ?_
  simp [φlt, Formula.Realize]

end OrderExtCoord

end WholeDomainExtension

section InductiveDimensionReduction

section DefinablePullbackHelpers

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

private lemma definable_cons_lt_of_definable {n : ℕ} {A : Type w'} [LT A]
    {π : (Fin (n + 1) → M) → A}
    (hdef : (Set.univ : Set M).Definable L
      {p : Fin (n + 1) ⊕ Fin (n + 1) → M | π (p ∘ Sum.inl) < π (p ∘ Sum.inr)})
    (m₀ : M) :
    (Set.univ : Set M).Definable L
      {q : Fin n ⊕ Fin n → M |
        π (Fin.cons m₀ (q ∘ Sum.inl)) < π (Fin.cons m₀ (q ∘ Sum.inr))} := by
  let F : (Fin n ⊕ Fin n → M) → (Fin (n + 1) ⊕ Fin (n + 1) → M) := fun q s ↦
    match s with
    | Sum.inl i => Fin.cases m₀ (fun j ↦ q (Sum.inl j)) i
    | Sum.inr i => Fin.cases m₀ (fun j ↦ q (Sum.inr j)) i
  have hF : (Set.univ : Set M).DefinableMap L F := fun s ↦ by
    cases s with
    | inl i =>
      refine Fin.cases ?_ (fun _ ↦ ?_) i
      · exact L.definableFun_const _ (Set.mem_univ m₀)
      · exact Set.DefinableFun.proj (L := L)
    | inr i =>
      refine Fin.cases ?_ (fun _ ↦ ?_) i
      · exact L.definableFun_const _ (Set.mem_univ m₀)
      · exact Set.DefinableFun.proj (L := L)
  have hpre := hdef.preimage_map hF
  convert hpre using 1
  ext q
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  have hL : F q ∘ Sum.inl = Fin.cons m₀ (q ∘ Sum.inl) := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl
  have hR : F q ∘ Sum.inr = Fin.cons m₀ (q ∘ Sum.inr) := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl
  rw [hL, hR]

private lemma definable_eq_of_definable_lt {α : Type*} [Finite α] {A : Type w'} [LinearOrder A]
    {π : (α → M) → A}
    (hdef : (Set.univ : Set M).Definable L
      {p : α ⊕ α → M | π (p ∘ Sum.inl) < π (p ∘ Sum.inr)}) :
    (Set.univ : Set M).Definable L
      {p : α ⊕ α → M | π (p ∘ Sum.inl) = π (p ∘ Sum.inr)} := by
  let swapMap : (α ⊕ α → M) → (α ⊕ α → M) := fun p s ↦
    match s with
    | Sum.inl i => p (Sum.inr i)
    | Sum.inr i => p (Sum.inl i)
  have hswap : (Set.univ : Set M).DefinableMap L swapMap := fun s ↦ by
    cases s with
    | inl _ => exact Set.DefinableFun.proj (L := L)
    | inr _ => exact Set.DefinableFun.proj (L := L)
  have hgt : (Set.univ : Set M).Definable L
      {p : α ⊕ α → M | π (p ∘ Sum.inr) < π (p ∘ Sum.inl)} := by
    have hpre := hdef.preimage_map hswap
    refine (congrArg _ ?_).mp hpre
    ext p; rfl
  convert hdef.compl.inter hgt.compl using 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff]
  exact ⟨fun h ↦ ⟨by rw [h]; exact lt_irrefl _, by rw [h]; exact lt_irrefl _⟩,
    fun ⟨h₁, h₂⟩ ↦ le_antisymm (not_lt.mp h₂) (not_lt.mp h₁)⟩

private lemma definable₂_colex_step {n : ℕ} {A : Type w'} [LinearOrder A]
    {π : (Fin (n + 1) → M) → A}
    (hdef : (Set.univ : Set M).Definable L
      {p : Fin (n + 1) ⊕ Fin (n + 1) → M | π (p ∘ Sum.inl) < π (p ∘ Sum.inr)})
    (hfin : ∀ m : M, (Set.range (fun u : Fin n → M ↦ π (Fin.cons m u))).Finite) :
    (Set.univ : Set M).Definable₂ L
      {p : M × M |
        toColex (hfin p.1).toFinset < toColex (hfin p.2).toFinset} := by
  classical
  have heq_def := definable_eq_of_definable_lt hdef
  let mapEq₁ : ((Fin 2 ⊕ Fin n) ⊕ Fin n → M) → (Fin (n + 1) ⊕ Fin (n + 1) → M) := fun w s ↦
    match s with
    | Sum.inl i => Fin.cases (w (Sum.inl (Sum.inl 0))) (fun j ↦ w (Sum.inl (Sum.inr j))) i
    | Sum.inr i => Fin.cases (w (Sum.inl (Sum.inl 1))) (fun j ↦ w (Sum.inr j)) i
  have hmapEq₁ : (Set.univ : Set M).DefinableMap L mapEq₁ := fun s ↦ by
    cases s with
    | inl i =>
      refine Fin.cases ?_ (fun _ ↦ ?_) i
      · exact Set.DefinableFun.proj (L := L)
      · exact Set.DefinableFun.proj (L := L)
    | inr i =>
      refine Fin.cases ?_ (fun _ ↦ ?_) i
      · exact Set.DefinableFun.proj (L := L)
      · exact Set.DefinableFun.proj (L := L)
  have hmemR : (Set.univ : Set M).Definable L
      {r : Fin 2 ⊕ Fin n → M |
        ∃ v : Fin n → M,
          π (Fin.cons (r (Sum.inl 0)) (r ∘ Sum.inr)) = π (Fin.cons (r (Sum.inl 1)) v)} := by
    convert (heq_def.preimage_map hmapEq₁).exists_of_finite using 1
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    refine exists_congr fun v ↦ ?_
    have hL : mapEq₁ (Sum.elim r v) ∘ Sum.inl = Fin.cons (r (Sum.inl 0)) (r ∘ Sum.inr) := by
      ext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> rfl
    have hR : mapEq₁ (Sum.elim r v) ∘ Sum.inr = Fin.cons (r (Sum.inl 1)) v := by
      ext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> rfl
    rw [hL, hR]
  let swap01 : (Fin 2 ⊕ Fin n → M) → (Fin 2 ⊕ Fin n → M) := fun r s ↦
    match s with
    | Sum.inl k => Fin.cases (r (Sum.inl 1)) (fun _ ↦ r (Sum.inl 0)) k
    | Sum.inr j => r (Sum.inr j)
  have hswap01 : (Set.univ : Set M).DefinableMap L swap01 := fun s ↦ by
    cases s with
    | inl k =>
      refine Fin.cases ?_ (fun _ ↦ ?_) k
      · exact Set.DefinableFun.proj (L := L)
      · exact Set.DefinableFun.proj (L := L)
    | inr _ => exact Set.DefinableFun.proj (L := L)
  have hmemL : (Set.univ : Set M).Definable L
      {r : Fin 2 ⊕ Fin n → M |
        ∃ u : Fin n → M,
          π (Fin.cons (r (Sum.inl 1)) (r ∘ Sum.inr)) = π (Fin.cons (r (Sum.inl 0)) u)} := by
    refine (congrArg _ ?_).mp (hmemR.preimage_map hswap01)
    ext r; rfl
  have hsubLR : (Set.univ : Set M).Definable L
      {z : Fin 2 → M |
        ∀ u : Fin n → M, ∃ v : Fin n → M, π (Fin.cons (z 0) u) = π (Fin.cons (z 1) v)} := by
    refine (congrArg _ ?_).mp hmemR.forall_of_finite
    ext z; rfl
  have hsubRL : (Set.univ : Set M).Definable L
      {z : Fin 2 → M |
        ∀ v : Fin n → M, ∃ u : Fin n → M, π (Fin.cons (z 1) v) = π (Fin.cons (z 0) u)} := by
    refine (congrArg _ ?_).mp hmemL.forall_of_finite
    ext z; rfl
  have hneFib : (Set.univ : Set M).Definable L
      {z : Fin 2 → M | (hfin (z 0)).toFinset ≠ (hfin (z 1)).toFinset} := by
    convert (hsubLR.inter hsubRL).compl using 1
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_inter_iff, ne_eq, not_iff_not,
      Finset.ext_iff, Set.Finite.mem_toFinset, Set.mem_range]
    refine ⟨fun h ↦ ⟨fun u ↦ ?_, fun v ↦ ?_⟩, fun ⟨h₁, h₂⟩ a ↦ ⟨?_, ?_⟩⟩
    · obtain ⟨v, hv⟩ := (h (π (Fin.cons (z 0) u))).mp ⟨u, rfl⟩
      exact ⟨v, hv.symm⟩
    · obtain ⟨u, hu⟩ := (h (π (Fin.cons (z 1) v))).mpr ⟨v, rfl⟩
      exact ⟨u, hu.symm⟩
    · rintro ⟨u, rfl⟩
      obtain ⟨v, hv⟩ := h₁ u
      exact ⟨v, hv.symm⟩
    · rintro ⟨v, rfl⟩
      obtain ⟨u, hu⟩ := h₂ v
      exact ⟨u, hu.symm⟩
  let projZV : ((Fin 2 ⊕ Fin n) ⊕ Fin n → M) → (Fin 2 ⊕ Fin n → M) := fun w s ↦
    match s with
    | Sum.inl k => w (Sum.inl (Sum.inl k))
    | Sum.inr j => w (Sum.inr j)
  have hprojZV : (Set.univ : Set M).DefinableMap L projZV := fun s ↦ by
    cases s with
    | inl _ => exact Set.DefinableFun.proj (L := L)
    | inr _ => exact Set.DefinableFun.proj (L := L)
  have hnotMemL_V : (Set.univ : Set M).Definable L
      {w : (Fin 2 ⊕ Fin n) ⊕ Fin n → M |
        ¬ ∃ u' : Fin n → M,
          π (Fin.cons (w (Sum.inl (Sum.inl 1))) (w ∘ Sum.inr)) =
            π (Fin.cons (w (Sum.inl (Sum.inl 0))) u')} :=
    (hmemL.preimage_map hprojZV).compl
  have hltUV : (Set.univ : Set M).Definable L
      {w : (Fin 2 ⊕ Fin n) ⊕ Fin n → M |
        π (Fin.cons (w (Sum.inl (Sum.inl 0))) (w ∘ Sum.inl ∘ Sum.inr)) <
          π (Fin.cons (w (Sum.inl (Sum.inl 1))) (w ∘ Sum.inr))} := by
    convert hdef.preimage_map hmapEq₁ using 1
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    have hL : mapEq₁ w ∘ Sum.inl =
        Fin.cons (w (Sum.inl (Sum.inl 0))) (w ∘ Sum.inl ∘ Sum.inr) := by
      ext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> rfl
    have hR : mapEq₁ w ∘ Sum.inr =
        Fin.cons (w (Sum.inl (Sum.inl 1))) (w ∘ Sum.inr) := by
      ext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> rfl
    rw [hL, hR]
  have hexV : (Set.univ : Set M).Definable L
      {r : Fin 2 ⊕ Fin n → M |
        ∃ v : Fin n → M,
          (¬ ∃ u' : Fin n → M,
              π (Fin.cons (r (Sum.inl 1)) v) = π (Fin.cons (r (Sum.inl 0)) u')) ∧
            π (Fin.cons (r (Sum.inl 0)) (r ∘ Sum.inr)) < π (Fin.cons (r (Sum.inl 1)) v)} := by
    refine (congrArg _ ?_).mp (hnotMemL_V.inter hltUV).exists_of_finite
    ext r; rfl
  have hdomAllU : (Set.univ : Set M).Definable L
      {z : Fin 2 → M |
        ∀ u : Fin n → M,
          (¬ ∃ v' : Fin n → M, π (Fin.cons (z 0) u) = π (Fin.cons (z 1) v')) →
            ∃ v : Fin n → M,
              (¬ ∃ u' : Fin n → M, π (Fin.cons (z 1) v) = π (Fin.cons (z 0) u')) ∧
                π (Fin.cons (z 0) u) < π (Fin.cons (z 1) v)} := by
    convert (hmemR.union hexV).forall_of_finite using 1
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union, Sum.elim_inl, Sum.elim_comp_inr]
    exact forall_congr' fun u ↦
      ⟨fun h ↦ Classical.em _ |>.imp_right h,
        fun h hnot ↦ h.resolve_left hnot⟩
  rw [Set.Definable₂]
  convert hneFib.inter hdomAllU using 1
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, toColex_lt_toColex_iff_sdiff]
  refine and_congr_right fun _ ↦ ?_
  simp only [Finset.mem_sdiff, Set.Finite.mem_toFinset, Set.mem_range]
  constructor
  · intro h u hu
    have hx : (∃ y, π (Fin.cons (z 0) y) = π (Fin.cons (z 0) u)) ∧
        ¬ ∃ y, π (Fin.cons (z 1) y) = π (Fin.cons (z 0) u) := by
      refine ⟨⟨u, rfl⟩, ?_⟩
      rintro ⟨v', hv'⟩
      exact hu ⟨v', hv'.symm⟩
    obtain ⟨y, ⟨⟨v, rfl⟩, hynot⟩, hlt⟩ := h (π (Fin.cons (z 0) u)) hx
    refine ⟨v, ⟨?_, hlt⟩⟩
    rintro ⟨u', hu'⟩
    exact hynot ⟨u', hu'.symm⟩
  · rintro h x ⟨⟨u, rfl⟩, hxnot⟩
    have hu : ¬ ∃ v' : Fin n → M, π (Fin.cons (z 0) u) = π (Fin.cons (z 1) v') := by
      rintro ⟨v', hv'⟩
      exact hxnot ⟨v', hv'.symm⟩
    obtain ⟨v, hvnot, hlt⟩ := h u hu
    refine ⟨π (Fin.cons (z 1) v), ⟨⟨v, rfl⟩, ?_⟩, hlt⟩
    rintro ⟨u', hu'⟩
    exact hvnot ⟨u', hu'.symm⟩

private lemma transport_to_quotient {A : Type w'} [LinearOrder A] [Infinite A]
    {S : M → M → Prop}
    (hdef : (Set.univ : Set M).Definable₂ L {p : M × M | S p.1 p.2})
    {π₁ : M → A} (hsurj : Function.Surjective π₁)
    (hS : ∀ x y : M, S x y ↔ π₁ x < π₁ y) :
    ∃ (B : Type w) (instLO : LinearOrder B) (_ : @Infinite B)
      (S' : M → M → Prop) (q : M → B),
      (Set.univ : Set M).Definable₂ L {p : M × M | S' p.1 p.2} ∧
      IsStrictOrder M S' ∧
      Function.Surjective q ∧
      ∀ x y : M, S' x y ↔ @LT.lt B instLO.toLT (q x) (q y) := by
  let B : Type w := Quotient (Setoid.ker π₁)
  let e : B ≃ A := Setoid.quotientKerEquivOfSurjective π₁ hsurj
  let instLO : LinearOrder B := LinearOrder.lift' e e.injective
  have hinf : Infinite B := Infinite.of_injective e.symm e.symm.injective
  let q : M → B := Quotient.mk (Setoid.ker π₁)
  have hq_surj : Function.Surjective q := Quotient.mk_surjective
  have hstrict : IsStrictOrder M S :=
    { irrefl := fun x hx ↦ lt_irrefl (π₁ x) ((hS x x).mp hx)
      trans := fun x y z hxy hyz ↦ (hS x z).mpr (lt_trans ((hS x y).mp hxy) ((hS y z).mp hyz)) }
  exact ⟨B, instLO, hinf, S, q, hdef, hstrict, hq_surj, fun x y ↦ hS x y⟩

private lemma definable₂_of_dim_one {A : Type w'} [LT A]
    {π : (Fin 1 → M) → A}
    (hdef : (Set.univ : Set M).Definable L
      {p : Fin 1 ⊕ Fin 1 → M | π (p ∘ Sum.inl) < π (p ∘ Sum.inr)}) :
    (Set.univ : Set M).Definable₂ L
      {p : M × M | π (fun _ ↦ p.1) < π (fun _ ↦ p.2)} := by
  let G : (Fin 2 → M) → (Fin 1 ⊕ Fin 1 → M) := fun z s ↦
    match s with | Sum.inl _ => z 0 | Sum.inr _ => z 1
  have hG : (Set.univ : Set M).DefinableMap L G := fun s ↦ by
    cases s <;> exact Set.DefinableFun.proj (L := L)
  rw [Set.Definable₂]
  refine (congrArg _ ?_).mp (hdef.preimage_map hG)
  ext z; rfl

private lemma surjective_of_dim_one {A : Type w'}
    {π : (Fin 1 → M) → A} (hsurj : Function.Surjective π) :
    Function.Surjective (fun m : M ↦ π (fun _ ↦ m)) := fun a ↦ by
  obtain ⟨u, rfl⟩ := hsurj a
  exact ⟨u 0, congrArg π (funext fun i ↦ by rw [Fin.eq_zero i])⟩

private lemma infinite_range_colex_fibers {n : ℕ} {A : Type w'} [Infinite A]
    {π : (Fin (n + 1) → M) → A} (hsurj : Function.Surjective π)
    (hfin : ∀ m : M, (Set.range (fun u : Fin n → M ↦ π (Fin.cons m u))).Finite) :
    (Set.range (fun m : M ↦ toColex (hfin m).toFinset)).Infinite := by
  intro hB_fin
  have hU_fin :
      (⋃ b ∈ Set.range (fun m : M ↦ toColex (hfin m).toFinset),
        ((ofColex b : Finset A) : Set A)).Finite :=
    hB_fin.biUnion fun b _ ↦ Finset.finite_toSet (ofColex b)
  have hU_univ :
      (⋃ b ∈ Set.range (fun m : M ↦ toColex (hfin m).toFinset),
        ((ofColex b : Finset A) : Set A)) = Set.univ := by
    refine Set.eq_univ_of_forall fun a ↦ ?_
    obtain ⟨w, rfl⟩ := hsurj a
    exact Set.mem_iUnion₂.mpr ⟨_, ⟨w 0, rfl⟩,
      (hfin (w 0)).mem_toFinset.mpr ⟨Fin.tail w, congrArg π (Fin.cons_self_tail w)⟩⟩
  rw [hU_univ] at hU_fin
  exact Set.infinite_univ hU_fin

end DefinablePullbackHelpers

/-- Inductive dimension reduction ($n \to 1$) for arbitrary infinite linear orders: if an
`L`-structure `M : Type w` admits a surjective map `π : (Fin n → M) → A` (`n > 0`) onto an
infinite linear order `A` such that the pullback of `<` on `(Fin n → M)` is `M`-definable in `L`,
then `M` admits an `M`-definable strict partial order `S : M → M → Prop`, an infinite linear order
`B : Type w` in `M`'s universe, and a surjective map `π₁ : M → B` such that
`∀ x y : M, S x y ↔ π₁ x < π₁ y`. -/
theorem exists_definable₂_strictOrder_of_surjective_fin
    {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {n : ℕ} (hn : 0 < n) {A : Type w'} [LinearOrder A] [Infinite A]
    (π : (Fin n → M) → A) (hsurj : Function.Surjective π)
    (hdef : (Set.univ : Set M).Definable L
      {p : Fin n ⊕ Fin n → M | π (p ∘ Sum.inl) < π (p ∘ Sum.inr)}) :
    ∃ (B : Type w) (instLO : LinearOrder B) (_ : @Infinite B)
      (S : M → M → Prop) (π₁ : M → B),
      (Set.univ : Set M).Definable₂ L {p : M × M | S p.1 p.2} ∧
      IsStrictOrder M S ∧
      Function.Surjective π₁ ∧
      ∀ x y : M, S x y ↔ @LT.lt B instLO.toLT (π₁ x) (π₁ y) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  clear hn
  induction k generalizing A with
  | zero =>
    exact transport_to_quotient (definable₂_of_dim_one hdef)
      (surjective_of_dim_one hsurj) (fun _ _ ↦ Iff.rfl)
  | succ k ih =>
    classical
    let C : M → Set A := fun m ↦ Set.range (fun u : Fin (k + 1) → M ↦ π (Fin.cons m u))
    by_cases hinf_ex : ∃ m₀ : M, (C m₀).Infinite
    · obtain ⟨m₀, hm₀⟩ := hinf_ex
      have hinf_sub : Infinite ↥(C m₀) := hm₀.to_subtype
      let π' : (Fin (k + 1) → M) → ↥(C m₀) := fun u ↦ ⟨π (Fin.cons m₀ u), u, rfl⟩
      exact ih π' (fun ⟨_, u, hu⟩ ↦ ⟨u, Subtype.ext hu⟩)
        (definable_cons_lt_of_definable hdef m₀)
    · push Not at hinf_ex
      let cf : M → Colex (Finset A) := fun m ↦ toColex (hinf_ex m).toFinset
      have hinf_B : Infinite ↥(Set.range cf) :=
        (infinite_range_colex_fibers hsurj hinf_ex).to_subtype
      exact transport_to_quotient (π₁ := Set.rangeFactorization cf)
        (definable₂_colex_step hdef hinf_ex) Set.rangeFactorization_surjective (fun _ _ ↦ Iff.rfl)

/-- Inductive dimension reduction ($n \to 1$) preserving the order type $(\mathbb{N}, <)$: if an
`L`-structure `M` admits a surjective map `π : (Fin n → M) → ℕ` (`n > 0`) such that the pullback
of `<` on `(Fin n → M)` is `M`-definable in `L`, then `M` admits an `M`-definable strict partial
order `S : M → M → Prop` and a surjective map `π₁ : M → ℕ` such that
`∀ x y : M, S x y ↔ π₁ x < π₁ y`. -/
theorem exists_definable₂_strictOrder_nat_of_surjective_fin
    {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {n : ℕ} (hn : 0 < n)
    (π : (Fin n → M) → ℕ) (hsurj : Function.Surjective π)
    (hdef : (Set.univ : Set M).Definable L
      {p : Fin n ⊕ Fin n → M | π (p ∘ Sum.inl) < π (p ∘ Sum.inr)}) :
    ∃ (S : M → M → Prop) (π₁ : M → ℕ),
      (Set.univ : Set M).Definable₂ L {p : M × M | S p.1 p.2} ∧
      IsStrictOrder M S ∧
      Function.Surjective π₁ ∧
      ∀ x y : M, S x y ↔ π₁ x < π₁ y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  clear hn
  induction k with
  | zero =>
    let π₁ : M → ℕ := fun m ↦ π (fun _ ↦ m)
    exact ⟨fun x y ↦ π₁ x < π₁ y, π₁, definable₂_of_dim_one hdef,
      { irrefl := fun x hx ↦ lt_irrefl (π₁ x) hx
        trans := fun _ _ _ hxy hyz ↦ lt_trans hxy hyz },
      surjective_of_dim_one hsurj, fun _ _ ↦ Iff.rfl⟩
  | succ k ih =>
    let C : M → Set ℕ := fun m ↦ Set.range (fun u : Fin (k + 1) → M ↦ π (Fin.cons m u))
    by_cases hinf_ex : ∃ m₀ : M, (C m₀).Infinite
    · obtain ⟨m₀, hm₀⟩ := hinf_ex
      have hinf_sub : Infinite ↥(C m₀) := hm₀.to_subtype
      let iso : ↥(C m₀) ≃o ℕ := (Nat.Subtype.orderIsoOfNat (C m₀)).symm
      let π' : (Fin (k + 1) → M) → ℕ := fun u ↦ iso ⟨π (Fin.cons m₀ u), u, rfl⟩
      have hsurj' : Function.Surjective π' :=
        iso.surjective.comp (fun ⟨_, u, hu⟩ ↦ ⟨u, Subtype.ext hu⟩)
      have hdef' : (Set.univ : Set M).Definable L
          {q : Fin (k + 1) ⊕ Fin (k + 1) → M | π' (q ∘ Sum.inl) < π' (q ∘ Sum.inr)} := by
        convert definable_cons_lt_of_definable hdef m₀ using 1
        ext q; exact iso.lt_iff_lt
      exact ih π' hsurj' hdef'
    · push Not at hinf_ex
      let cf : M → Colex (Finset ℕ) := fun m ↦ toColex (hinf_ex m).toFinset
      let code : M → ℕ := fun m ↦ Finset.orderIsoColex.symm (cf m)
      have hB_inf : (Set.range cf).Infinite := infinite_range_colex_fibers hsurj hinf_ex
      have hD_inf : (Set.range code).Infinite := by
        have hcomp : Set.range code = ⇑Finset.orderIsoColex.symm '' Set.range cf :=
          Set.range_comp _ _
        rw [hcomp]
        exact hB_inf.image Finset.orderIsoColex.symm.injective.injOn
      have hinf_D : Infinite ↥(Set.range code) := hD_inf.to_subtype
      let isoD : ↥(Set.range code) ≃o ℕ := (Nat.Subtype.orderIsoOfNat (Set.range code)).symm
      let codeSub : M → ↥(Set.range code) := fun m ↦ ⟨code m, m, rfl⟩
      let π₁ : M → ℕ := fun m ↦ isoD (codeSub m)
      have hsurj₁ : Function.Surjective π₁ :=
        isoD.surjective.comp (fun ⟨_, m, hm⟩ ↦ ⟨m, Subtype.ext hm⟩)
      refine ⟨fun m₁ m₂ ↦ cf m₁ < cf m₂, π₁, definable₂_colex_step hdef hinf_ex,
        { irrefl := fun x hx ↦ lt_irrefl (cf x) hx
          trans := fun _ _ _ hxy hyz ↦ lt_trans hxy hyz },
        hsurj₁, fun x y ↦ ?_⟩
      change cf x < cf y ↔ isoD (codeSub x) < isoD (codeSub y)
      rw [isoD.lt_iff_lt, ← Subtype.coe_lt_coe]
      exact Finset.orderIsoColex.symm.lt_iff_lt.symm

end InductiveDimensionReduction

end Papers.arxiv_2609_36313
