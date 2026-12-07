module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrey Mikhovich, "Continuous Comparison of Free Simplicial Prounipotent and Pro-p Resolutions",
arXiv:2609.21513 (v2), https://arxiv.org/abs/2609.21513. Original paper copyright (c) 2026 Andrey
Mikhovich, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Geometry.ScatteringDiagram.NilpotentBCH
public import Mathlib.Algebra.Lie.Free
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Lie.Quotient
public import Papers.arxiv_2609_21513.LinearlyCompact
public import TauCeti.Algebra.Lie.Free.Grading

/-!
# Completed Free Lie Algebras, Prounipotent Groups, and Projective Lifting

Formalizes free nilpotent Lie algebras `FreeNilpotentLie k V c`, pronilpotent `k`-Lie algebras
`IsPronilpotentLieAlg k 𝔲`, the completed free Lie algebra `CompletedFreeLie k E`
(`\widehat{\mathbb L}(E)`), its universal property (Lemma 2.2), the prounipotent BCH
group `ProunipotentExp k 𝔲` in characteristic zero, projective lifting (Proposition 2.3),
and finite coproducts on Cartesian power spaces (Equation (1)).
-/

public section

namespace Papers.arxiv_2609_21513

noncomputable section

universe u v w

section FreeNilpotent

/-- Descend an `R`-Lie homomorphism `f : L →ₗ⁅R⁆ L'` vanishing on `I` to `L ⧸ I →ₗ⁅R⁆ L'`. -/
@[expose]
def lieIdealLift {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing L'] [LieAlgebra R L'] (I : LieIdeal R L) (f : L →ₗ⁅R⁆ L')
    (hf : ∀ x ∈ I, f x = 0) : (L ⧸ I) →ₗ⁅R⁆ L' :=
  { I.toSubmodule.liftQ f.toLinearMap hf with
    map_lie' := @fun x y ↦ Quotient.inductionOn₂' x y fun a b ↦ f.map_lie (x := a) (y := b) }

/-- Map `L ⧸ I` to `L' ⧸ J` along `f : L →ₗ⁅R⁆ L'` when `I ≤ J.comap f`. -/
@[expose]
def lieIdealMapQ {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing L'] [LieAlgebra R L'] (I : LieIdeal R L) (J : LieIdeal R L') (f : L →ₗ⁅R⁆ L')
    (hf : I ≤ J.comap f) : (L ⧸ I) →ₗ⁅R⁆ (L' ⧸ J) :=
  lieIdealLift I (J.mkQ.comp f) fun _ hx ↦ (LieIdeal.mkQ_eq_zero J).mpr (hf hx)

/-- Lie ideal in `FreeLieAlgebra k V` enforcing `k`-linearity of generators from `V`. -/
@[expose]
def freeLieLinearIdeal (k : Type u) [CommRing k] (V : Type v) [AddCommGroup V] [Module k V] :
    LieIdeal k (FreeLieAlgebra k V) :=
  LieSubmodule.lieSpan k (FreeLieAlgebra k V)
    ({ FreeLieAlgebra.of k (x + y) - (FreeLieAlgebra.of k x + FreeLieAlgebra.of k y) |
        (x : V) (y : V) } ∪
      { FreeLieAlgebra.of k (r • x) - r • FreeLieAlgebra.of k x | (r : k) (x : V) })

/-- The free `k`-Lie algebra `\mathbb L(V)` on a `k`-vector space `V`. -/
abbrev FreeVectLie (k : Type u) [CommRing k] (V : Type v) [AddCommGroup V] [Module k V] :
    Type max u v := FreeLieAlgebra k V ⧸ freeLieLinearIdeal k V

namespace FreeVectLie

variable (k : Type u) [CommRing k] (V : Type v) [AddCommGroup V] [Module k V]

/-- Canonical `k`-linear inclusion `V →ₗ[k] FreeVectLie k V`. -/
@[expose]
def of : V →ₗ[k] FreeVectLie k V where
  toFun v := LieSubmodule.Quotient.mk (FreeLieAlgebra.of k v)
  map_add' x y := (Submodule.Quotient.eq _).mpr (LieSubmodule.subset_lieSpan (Or.inl ⟨x, y, rfl⟩))
  map_smul' r x := (Submodule.Quotient.eq _).mpr (LieSubmodule.subset_lieSpan (Or.inr ⟨r, x, rfl⟩))

/-- Universal extension of `a : V →ₗ[k] L` to `FreeVectLie k V →ₗ⁅k⁆ L`. -/
@[expose]
def lift {L : Type*} [LieRing L] [LieAlgebra k L] (a : V →ₗ[k] L) : FreeVectLie k V →ₗ⁅k⁆ L :=
  lieIdealLift (freeLieLinearIdeal k V) (FreeLieAlgebra.lift k a) fun z hz ↦ by
    change z ∈ (FreeLieAlgebra.lift k a).ker
    have hle : freeLieLinearIdeal k V ≤ (FreeLieAlgebra.lift k a).ker := by
      rw [freeLieLinearIdeal, LieSubmodule.lieSpan_le]
      rintro _ (⟨x, y, rfl⟩ | ⟨r, x, rfl⟩) <;> simp [map_add, map_smul]
    exact hle hz

@[simp]
theorem lift_of {L : Type*} [LieRing L] [LieAlgebra k L] (a : V →ₗ[k] L) (v : V) :
    lift k V a (of k V v) = a v := FreeLieAlgebra.lift_of_apply a v

theorem hom_ext {L : Type*} [LieRing L] [LieAlgebra k L] {f g : FreeVectLie k V →ₗ⁅k⁆ L}
    (h : ∀ v : V, f (of k V v) = g (of k V v)) : f = g := by
  refine LieHom.ext fun z ↦ ?_
  obtain ⟨x, rfl⟩ := LieIdeal.surjective_mkQ (freeLieLinearIdeal k V) z
  have hcomp : f.comp (freeLieLinearIdeal k V).mkQ =
      g.comp (freeLieLinearIdeal k V).mkQ := FreeLieAlgebra.hom_ext h
  exact DFunLike.congr_fun hcomp x

/-- Functorial action of `FreeVectLie` on `f : V →ₗ[k] W`. -/
@[expose]
def map {W : Type*} [AddCommGroup W] [Module k W] (f : V →ₗ[k] W) :
    FreeVectLie k V →ₗ⁅k⁆ FreeVectLie k W := lift k V ((of k W).comp f)

@[simp]
theorem map_of {W : Type*} [AddCommGroup W] [Module k W] (f : V →ₗ[k] W) (v : V) :
    map k V f (of k V v) = of k W (f v) := lift_of k V ((of k W).comp f) v

/-- A basis `b : Module.Basis ι k V` identifies `FreeVectLie k V` with `FreeLieAlgebra k ι`. -/
def basisEquivFreeLieAlgebra {ι : Type*} (b : Module.Basis ι k V) :
    FreeVectLie k V ≃ₗ⁅k⁆ FreeLieAlgebra k ι where
  toLieHom := lift k V (b.constr k (FreeLieAlgebra.of k))
  invFun := FreeLieAlgebra.lift k (fun i ↦ of k V (b i))
  left_inv z := by
    have hid : (FreeLieAlgebra.lift k (fun i ↦ of k V (b i))).comp
        (lift k V (b.constr k (FreeLieAlgebra.of k))) = LieHom.id :=
      hom_ext k V fun v ↦ by
        have hlin : (FreeLieAlgebra.lift k (fun i ↦ of k V (b i))).toLinearMap.comp
            (b.constr k (FreeLieAlgebra.of k)) = of k V := b.ext fun i ↦ by simp
        rw [LieHom.comp_apply, lift_of, LieHom.id_apply]
        exact DFunLike.congr_fun hlin v
    exact DFunLike.congr_fun hid z
  right_inv w := DFunLike.congr_fun (FreeLieAlgebra.hom_ext fun i ↦ by simp :
    (lift k V (b.constr k (FreeLieAlgebra.of k))).comp
      (FreeLieAlgebra.lift k (fun i ↦ of k V (b i))) = LieHom.id) w

end FreeVectLie

/-- The free nilpotent `k`-Lie algebra `\mathbb L(V) / \gamma_{c+1}\mathbb L(V)`. -/
abbrev FreeNilpotentLie (k : Type u) [Field k] (V : Type v) [AddCommGroup V] [Module k V]
    (c : ℕ) : Type max u v :=
  FreeVectLie k V ⧸ LieModule.lowerCentralSeries k (FreeVectLie k V) (FreeVectLie k V) c

namespace FreeNilpotentLie

variable (k : Type u) [Field k] (V : Type v) [AddCommGroup V] [Module k V]

/-- Canonical `k`-linear inclusion `V →ₗ[k] FreeNilpotentLie k V c`. -/
@[expose]
def of (c : ℕ) : V →ₗ[k] FreeNilpotentLie k V c :=
  (LieModule.lowerCentralSeries k (FreeVectLie k V) (FreeVectLie k V) c).mkQ.comp
    (FreeVectLie.of k V)

theorem lowerCentralSeries_eq_bot (c : ℕ) :
    LieModule.lowerCentralSeries k (FreeNilpotentLie k V c) (FreeNilpotentLie k V c) c = ⊥ := by
  let I := LieModule.lowerCentralSeries k (FreeVectLie k V) (FreeVectLie k V) c
  rw [← LieIdeal.lowerCentralSeries_map_eq c (LieIdeal.surjective_mkQ I),
    LieIdeal.map_eq_bot_iff, LieIdeal.mkQ_ker]

instance instIsNilpotent (c : ℕ) : LieRing.IsNilpotent (FreeNilpotentLie k V c) :=
  (LieModule.isNilpotent_iff k _ _).mpr ⟨c, lowerCentralSeries_eq_bot k V c⟩

/-- Universal extension of `a : V →ₗ[k] L` into `L` with `lowerCentralSeries k L L c = ⊥`. -/
@[expose]
def lift {L : Type*} [LieRing L] [LieAlgebra k L] {c : ℕ} (a : V →ₗ[k] L)
    (hc : LieModule.lowerCentralSeries k L L c = ⊥) : FreeNilpotentLie k V c →ₗ⁅k⁆ L :=
  lieIdealLift _ (FreeVectLie.lift k V a) fun z hz ↦ by
    change z ∈ (FreeVectLie.lift k V a).ker
    have hmap := LieIdeal.map_lowerCentralSeries_le c (f := FreeVectLie.lift k V a)
    rw [hc, le_bot_iff, LieIdeal.map_eq_bot_iff] at hmap; exact hmap hz

@[simp]
theorem lift_of {L : Type*} [LieRing L] [LieAlgebra k L] {c : ℕ} (a : V →ₗ[k] L)
    (hc : LieModule.lowerCentralSeries k L L c = ⊥) (v : V) :
    lift k V a hc (of k V c v) = a v := FreeVectLie.lift_of k V a v

/-- Quotient transition map `FreeNilpotentLie k V c' →ₗ⁅k⁆ FreeNilpotentLie k V c` for `c ≤ c'`. -/
@[expose]
def proj {c c' : ℕ} (h : c ≤ c') : FreeNilpotentLie k V c' →ₗ⁅k⁆ FreeNilpotentLie k V c :=
  lieIdealMapQ _ _ LieHom.id fun _ hz ↦
    LieModule.antitone_lowerCentralSeries k (FreeVectLie k V) (FreeVectLie k V) h hz

@[simp]
theorem proj_of {c c' : ℕ} (h : c ≤ c') (v : V) :
    proj k V h (of k V c' v) = of k V c v := rfl

/-- Functorial action `FreeNilpotentLie k V c →ₗ⁅k⁆ FreeNilpotentLie k W c` of `f : V →ₗ[k] W`. -/
@[expose]
def map {W : Type*} [AddCommGroup W] [Module k W] (f : V →ₗ[k] W) (c : ℕ) :
    FreeNilpotentLie k V c →ₗ⁅k⁆ FreeNilpotentLie k W c :=
  lieIdealMapQ _ _ (FreeVectLie.map k V f) fun _ hz ↦
    LieIdeal.map_lowerCentralSeries_le c (f := FreeVectLie.map k V f) (LieIdeal.mem_map hz)

@[simp]
theorem map_of {W : Type*} [AddCommGroup W] [Module k W] (f : V →ₗ[k] W) (c : ℕ) (v : V) :
    map k V f c (of k V c v) = of k W c (f v) :=
  congrArg LieSubmodule.Quotient.mk (FreeVectLie.map_of k V f v)

private def wordsUpTo (ι : Type*) [Fintype ι] : ℕ → Finset (FreeMagma ι)
  | 0 => ∅
  | n + 1 => by
      classical
      exact wordsUpTo ι n ∪ (Finset.univ.image FreeMagma.of) ∪
        (wordsUpTo ι n ×ˢ wordsUpTo ι n).image (fun p ↦ FreeMagma.mul p.1 p.2)

private lemma mem_wordsUpTo {ι : Type*} [Fintype ι] (w : FreeMagma ι) {n : ℕ}
    (hw : w.length ≤ n) : w ∈ wordsUpTo ι n := by
  classical
  induction w generalizing n with
  | ih1 s => cases n with | zero => simp [FreeMagma.length] at hw | succ m =>
      simp only [wordsUpTo, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inl (Or.inr ⟨s, rfl⟩)
  | ih2 u v ihu ihv => cases n with
    | zero =>
      have := u.length_pos; simp only [FreeMagma.length, nonpos_iff_eq_zero,
        Nat.add_eq_zero_iff] at hw; omega
    | succ m =>
      have := u.length_pos; have := v.length_pos; simp only [FreeMagma.length] at hw
      simp only [wordsUpTo, Finset.mem_union, Finset.mem_image, Finset.mem_product]
      exact Or.inr ⟨(u, v), ⟨ihu (by omega), ihv (by omega)⟩, rfl⟩

private lemma lie_mem_lcs_add {L : Type*} [LieRing L] [LieAlgebra k L] :
    ∀ (a b : ℕ) {x y : L},
      x ∈ LieModule.lowerCentralSeries k L L a →
      y ∈ LieModule.lowerCentralSeries k L L b →
      ⁅x, y⁆ ∈ LieModule.lowerCentralSeries k L L (a + b + 1)
  | 0, b, x, y, _, hy => by
    rw [zero_add, LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) hy
  | a + 1, b, x, y, hx, hy => by
    rw [LieModule.lowerCentralSeries_succ, ← LieSubmodule.mem_toSubmodule,
      LieSubmodule.lieIdeal_oper_eq_linear_span] at hx
    refine Submodule.span_induction
      (p := fun z _ ↦ ⁅z, y⁆ ∈ LieModule.lowerCentralSeries k L L (a + 1 + b + 1))
      ?_ (by simp) (fun u v _ _ hu hv ↦ by rw [add_lie]; exact add_mem hu hv)
      (fun c u _ hu ↦ by rw [smul_lie]; exact Submodule.smul_mem _ c hu) hx
    rintro _ ⟨⟨u, _⟩, ⟨v, hv⟩, rfl⟩
    have hjac : ⁅⁅u, v⁆, y⁆ = ⁅u, ⁅v, y⁆⁆ + ⁅v, ⁅y, u⁆⁆ := by
      rw [leibniz_lie u v y, ← lie_skew y u, lie_neg, add_neg_cancel_right]
    rw [hjac, show a + 1 + b + 1 = (a + b + 1) + 1 by omega]
    refine add_mem ?_ ?_
    · rw [LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top u) (lie_mem_lcs_add a b hv hy)
    · have hyu : ⁅y, u⁆ ∈ LieModule.lowerCentralSeries k L L (b + 1) := by
        rw [← lie_skew y u]
        refine neg_mem ?_
        rw [LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top u) hy
      rw [show (a + b + 1) + 1 = a + (b + 1) + 1 by omega]
      exact lie_mem_lcs_add a (b + 1) hv hyu

private lemma word_mem_lcs {ι : Type*} (w : FreeMagma ι) {m : ℕ} (hw : m + 1 ≤ w.length) :
    TauCeti.FreeLieAlgebra.word k w ∈
      LieModule.lowerCentralSeries k (FreeLieAlgebra k ι) (FreeLieAlgebra k ι) m := by
  induction w generalizing m with
  | ih1 s =>
    have hm : m = 0 := by simp only [FreeMagma.length] at hw; omega
    subst hm; rw [LieModule.lowerCentralSeries_zero]; exact LieSubmodule.mem_top _
  | ih2 u v ihu ihv =>
    cases m with
    | zero => rw [LieModule.lowerCentralSeries_zero]; exact LieSubmodule.mem_top _
    | succ m' =>
      have hu1 : 1 ≤ u.length := u.length_pos
      have hv1 : 1 ≤ v.length := v.length_pos
      have hlen : m' + 2 ≤ u.length + v.length := hw
      let a := min m' (u.length - 1)
      let b := m' - a
      have ha : a + 1 ≤ u.length := by omega
      have hb : b + 1 ≤ v.length := by omega
      have hab : a + b + 1 = m' + 1 := by omega
      change TauCeti.FreeLieAlgebra.word k (u * v) ∈ _
      rw [TauCeti.FreeLieAlgebra.word_mul, ← hab]
      exact lie_mem_lcs_add k a b (ihu ha) (ihv hb)

instance finiteDimensional [FiniteDimensional k V] (c : ℕ) :
    FiniteDimensional k (FreeNilpotentLie k V c) := by
  classical
  let ι := Module.Free.ChooseBasisIndex k V
  have _ : Fintype ι := Module.Free.ChooseBasisIndex.fintype k V
  let e := FreeVectLie.basisEquivFreeLieAlgebra k V (Module.Free.chooseBasis k V)
  let I := LieModule.lowerCentralSeries k (FreeVectLie k V) (FreeVectLie k V) c
  let J := LieModule.lowerCentralSeries k (FreeLieAlgebra k ι) (FreeLieAlgebra k ι) c
  let eQ : FreeNilpotentLie k V c ≃ₗ[k] (FreeLieAlgebra k ι ⧸ J) :=
    { (lieIdealMapQ I J e.toLieHom fun _ hz ↦
        LieIdeal.map_lowerCentralSeries_le c (LieIdeal.mem_map hz)).toLinearMap with
      invFun := (lieIdealMapQ J I e.symm.toLieHom fun _ hw ↦
        LieIdeal.map_lowerCentralSeries_le c (LieIdeal.mem_map hw)).toLinearMap
      left_inv := fun z ↦ by induction z using Quotient.inductionOn' with
        | h x => rw [LieSubmodule.Quotient.is_quotient_mk]; exact congrArg _ (e.symm_apply_apply x)
      right_inv := fun w ↦ by induction w using Quotient.inductionOn' with
        | h y =>
          rw [LieSubmodule.Quotient.is_quotient_mk]
          exact congrArg LieSubmodule.Quotient.mk (e.apply_symm_apply y) }
  have hfg : (⊤ : Submodule k (FreeLieAlgebra k ι ⧸ J)).FG := by
    refine ⟨(wordsUpTo ι c).image fun w ↦ J.mkQ (TauCeti.FreeLieAlgebra.word k w), ?_⟩
    rw [Finset.coe_image, eq_top_iff]; intro z htop; clear htop
    induction z using Quotient.inductionOn' with
    | h y =>
      rw [LieSubmodule.Quotient.is_quotient_mk]
      have hy : y ∈ Submodule.span k (Set.range (TauCeti.FreeLieAlgebra.word k)) := by
        rw [TauCeti.FreeLieAlgebra.span_range_word k ι]; exact Submodule.mem_top
      induction hy using Submodule.span_induction with
      | mem _ hmem =>
        obtain ⟨w, rfl⟩ := hmem
        by_cases hlen : w.length ≤ c
        · exact Submodule.subset_span ⟨w, Finset.mem_coe.mpr (mem_wordsUpTo w hlen), rfl⟩
        · change (Submodule.Quotient.mk (TauCeti.FreeLieAlgebra.word k w) :
            FreeLieAlgebra k ι ⧸ J.toSubmodule) ∈ _
          rw [(Submodule.Quotient.mk_eq_zero J.toSubmodule).mpr (word_mem_lcs k w (by omega))]
          exact Submodule.zero_mem _
      | zero => exact Submodule.zero_mem _
      | add u v _ _ ha hb =>
        change (Submodule.Quotient.mk (u + v) : FreeLieAlgebra k ι ⧸ J.toSubmodule) ∈ _
        rw [Submodule.Quotient.mk_add]; exact Submodule.add_mem _ ha hb
      | smul r u _ ha =>
        change (Submodule.Quotient.mk (r • u) : FreeLieAlgebra k ι ⧸ J.toSubmodule) ∈ _
        rw [Submodule.Quotient.mk_smul]; exact Submodule.smul_mem _ r ha
  have hfinQ : FiniteDimensional k (FreeLieAlgebra k ι ⧸ J) := ⟨hfg⟩
  exact LinearEquiv.finiteDimensional eQ.symm

end FreeNilpotentLie

end FreeNilpotent

section Pronilpotent

/-- Open `k`-Lie ideal `J` of `𝔲` with finite-dimensional nilpotent quotient `𝔲 ⧸ J`. -/
structure OpenNilpotentIdeal (k : Type u) [Field k] (𝔲 : Type w)
    [LieRing 𝔲] [LieAlgebra k 𝔲] [TopologicalSpace 𝔲] where
  /-- Underlying Lie ideal of `𝔲`. -/
  ideal : LieIdeal k 𝔲
  isOpen : IsOpen (ideal : Set 𝔲)
  finiteDimensional : FiniteDimensional k (𝔲 ⧸ ideal)
  isNilpotent : LieRing.IsNilpotent (𝔲 ⧸ ideal)

@[ext]
theorem OpenNilpotentIdeal.ext {k : Type u} [Field k] {𝔲 : Type w}
    [LieRing 𝔲] [LieAlgebra k 𝔲] [TopologicalSpace 𝔲]
    {J₁ J₂ : OpenNilpotentIdeal k 𝔲} (h : J₁.ideal = J₂.ideal) : J₁ = J₂ := by
  cases J₁; cases J₂; cases h; rfl

/-- Transition Lie homomorphism `(𝔲 ⧸ J₁) →ₗ⁅k⁆ (𝔲 ⧸ J₂)` for `J₁ ≤ J₂`. -/
@[expose]
def OpenNilpotentIdeal.transition {k : Type u} [Field k] {𝔲 : Type w}
    [LieRing 𝔲] [LieAlgebra k 𝔲] [TopologicalSpace 𝔲]
    {J₁ J₂ : OpenNilpotentIdeal k 𝔲} (h : J₁.ideal ≤ J₂.ideal) :
    (𝔲 ⧸ J₁.ideal) →ₗ⁅k⁆ (𝔲 ⧸ J₂.ideal) := lieIdealMapQ J₁.ideal J₂.ideal LieHom.id h

/-- Inverse limit `\varprojlim_J \mathfrak u / J` over open finite-dimensional nilpotent
ideals `J`. -/
@[expose]
def PronilpotentLimit (k : Type u) [Field k] (𝔲 : Type w)
    [LieRing 𝔲] [LieAlgebra k 𝔲] [TopologicalSpace 𝔲] : Type w :=
  { x : ∀ J : OpenNilpotentIdeal k 𝔲, 𝔲 ⧸ J.ideal //
    ∀ (J₁ J₂ : OpenNilpotentIdeal k 𝔲) (h : J₁.ideal ≤ J₂.ideal),
      OpenNilpotentIdeal.transition h (x J₁) = x J₂ }

section PronilpotentLimitInstances

variable {k : Type u} [Field k] {𝔲 : Type w} [LieRing 𝔲] [LieAlgebra k 𝔲] [TopologicalSpace 𝔲]

@[ext]
theorem PronilpotentLimit.ext {a b : PronilpotentLimit k 𝔲} (h : ∀ J, a.1 J = b.1 J) : a = b :=
  Subtype.ext (funext h)

instance : Zero (PronilpotentLimit k 𝔲) := ⟨⟨0, fun _ _ _ ↦ map_zero _⟩⟩
instance : Add (PronilpotentLimit k 𝔲) :=
  ⟨fun a b ↦ ⟨a.1 + b.1, fun J₁ J₂ h ↦ by simp [a.2 J₁ J₂ h, b.2 J₁ J₂ h]⟩⟩
instance : Neg (PronilpotentLimit k 𝔲) :=
  ⟨fun a ↦ ⟨-a.1, fun J₁ J₂ h ↦ by simp [a.2 J₁ J₂ h]⟩⟩
instance : Sub (PronilpotentLimit k 𝔲) :=
  ⟨fun a b ↦ ⟨a.1 - b.1, fun J₁ J₂ h ↦ by simp [a.2 J₁ J₂ h, b.2 J₁ J₂ h]⟩⟩
instance : AddCommGroup (PronilpotentLimit k 𝔲) where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc _ _ _ := by ext J; exact add_assoc _ _ _
  zero_add _ := by ext J; exact zero_add _
  add_zero _ := by ext J; exact add_zero _
  neg_add_cancel _ := by ext J; exact neg_add_cancel _
  add_comm _ _ := by ext J; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext J; exact sub_eq_add_neg _ _
instance : Module k (PronilpotentLimit k 𝔲) where
  smul c a := ⟨c • a.1, fun J₁ J₂ h ↦ by simp [a.2 J₁ J₂ h]⟩
  one_smul _ := by ext J; exact one_smul k _
  mul_smul c d a := by ext J; exact mul_smul c d (a.1 J)
  smul_zero c := by ext J; exact smul_zero c
  smul_add c a b := by ext J; exact smul_add c (a.1 J) (b.1 J)
  add_smul c d a := by ext J; exact add_smul c d (a.1 J)
  zero_smul a := by ext J; exact zero_smul k (a.1 J)
instance : LieRing (PronilpotentLimit k 𝔲) where
  bracket a b := ⟨fun J ↦ ⁅a.1 J, b.1 J⁆, fun J₁ J₂ h ↦ by simp [a.2 J₁ J₂ h, b.2 J₁ J₂ h]⟩
  add_lie a b c := by ext J; exact add_lie (a.1 J) (b.1 J) (c.1 J)
  lie_add a b c := by ext J; exact lie_add (a.1 J) (b.1 J) (c.1 J)
  lie_self a := by ext J; exact lie_self (a.1 J)
  leibniz_lie a b c := by ext J; exact leibniz_lie (a.1 J) (b.1 J) (c.1 J)
instance : LieAlgebra k (PronilpotentLimit k 𝔲) where
  lie_smul c a b := by ext J; exact lie_smul c (a.1 J) (b.1 J)
instance instTopologicalSpacePronilpotentLimit : TopologicalSpace (PronilpotentLimit k 𝔲) :=
  @TopologicalSpace.induced _ (∀ J : OpenNilpotentIdeal k 𝔲, 𝔲 ⧸ J.ideal) Subtype.val
    (@Pi.topologicalSpace _ _ (fun _ ↦ ⊥))

end PronilpotentLimitInstances

/-- Canonical `k`-Lie algebra homomorphism `𝔲 →ₗ⁅k⁆ PronilpotentLimit k 𝔲`. -/
@[expose]
def toPronilpotentLimit (k : Type u) [Field k] (𝔲 : Type w)
    [LieRing 𝔲] [LieAlgebra k 𝔲] [TopologicalSpace 𝔲] : 𝔲 →ₗ⁅k⁆ PronilpotentLimit k 𝔲 where
  toFun x := ⟨fun _ ↦ LieSubmodule.Quotient.mk x, fun _ _ _ ↦ rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ rfl)
  map_lie' := rfl

private lemma continuous_submodule_mkQ_of_isOpen {k : Type u} [Field k] {𝔲 : Type w}
    [AddCommGroup 𝔲] [Module k 𝔲] [TopologicalSpace 𝔲] [IsTopologicalAddGroup 𝔲]
    {W : Submodule k 𝔲} (hW : IsOpen (W : Set 𝔲)) :
    @Continuous 𝔲 (𝔲 ⧸ W) _ ⊥ W.mkQ := by
  let _ : TopologicalSpace (𝔲 ⧸ W) := ⊥; have _ : DiscreteTopology (𝔲 ⧸ W) := ⟨rfl⟩
  rw [continuous_iff_continuousAt]; intro x₀
  rw [ContinuousAt, nhds_discrete (α := 𝔲 ⧸ W), Filter.tendsto_pure]
  have hopen : IsOpen ((fun y : 𝔲 ↦ y - x₀) ⁻¹' (W : Set 𝔲)) :=
    hW.preimage (continuous_id.sub continuous_const)
  exact Filter.mem_of_superset (hopen.mem_nhds (by simp [W.zero_mem])) fun y hy ↦
    (Submodule.Quotient.eq _).mpr hy

private lemma continuous_toPronilpotentLimit (k : Type u) [Field k] (𝔲 : Type w)
    [LieRing 𝔲] [LieAlgebra k 𝔲] [TopologicalSpace 𝔲] [IsTopologicalAddGroup 𝔲] :
    Continuous (toPronilpotentLimit k 𝔲) := by
  let _ : ∀ J : OpenNilpotentIdeal k 𝔲, TopologicalSpace (𝔲 ⧸ J.ideal) := fun _ ↦ ⊥
  rw [continuous_induced_rng, continuous_pi_iff]
  exact fun J ↦ continuous_submodule_mkQ_of_isOpen (W := J.ideal.toSubmodule) J.isOpen

/-- Pronilpotent topological `k`-Lie algebras over discrete `k`. -/
@[expose]
def IsPronilpotentLieAlg (k : Type u) [Field k] (𝔲 : Type w)
    [LieRing 𝔲] [LieAlgebra k 𝔲] [TopologicalSpace 𝔲] : Prop :=
  IsTopologicalAddGroup 𝔲 ∧ ContinuousConstSMul k 𝔲 ∧ T2Space 𝔲 ∧
    (∀ U ∈ nhds (0 : 𝔲), ∃ J : OpenNilpotentIdeal k 𝔲, (J.ideal : Set 𝔲) ⊆ U) ∧
    IsHomeomorph (toPronilpotentLimit k 𝔲)

namespace IsPronilpotentLieAlg

variable {k : Type u} [Field k] {𝔲 : Type w} [LieRing 𝔲] [LieAlgebra k 𝔲] [TopologicalSpace 𝔲]

/-- Canonical topological `k`-Lie algebra isomorphism `𝔲 ≃ₗ⁅k⁆ PronilpotentLimit k 𝔲`. -/
@[expose]
def toLimitLieEquiv (h𝔲 : IsPronilpotentLieAlg k 𝔲) : 𝔲 ≃ₗ⁅k⁆ PronilpotentLimit k 𝔲 :=
  { toPronilpotentLimit k 𝔲 with
    invFun := h𝔲.2.2.2.2.homeomorph.symm, left_inv := h𝔲.2.2.2.2.homeomorph.left_inv,
    right_inv := h𝔲.2.2.2.2.homeomorph.right_inv }

/-- Canonical homeomorphism `𝔲 ≃ₜ PronilpotentLimit k 𝔲`. -/
@[expose]
def toLimitHomeomorph (h𝔲 : IsPronilpotentLieAlg k 𝔲) : 𝔲 ≃ₜ PronilpotentLimit k 𝔲 :=
  h𝔲.2.2.2.2.homeomorph

private lemma isLinearlyCompact_of_linearHomeomorph {V W : Type*} [AddCommGroup V] [Module k V]
    [TopologicalSpace V] [AddCommGroup W] [Module k W] [TopologicalSpace W]
    (hW : IsLinearlyCompact k W) (e : V ≃ₗ[k] W) (he : IsHomeomorph e) :
    IsLinearlyCompact k V := by
  have _ : IsTopologicalAddGroup W := hW.1; have _ : ContinuousConstSMul k W := hW.2.1
  let hVW : V ≃ₜ W := he.homeomorph
  let eLin : V ≃ₗ[k] W :=
    { e with invFun := hVW.symm, left_inv := hVW.left_inv, right_inv := hVW.right_inv }
  let eDual : CtsDual k W ≃ₗ[k] CtsDual k V :=
    { toFun := ctsDualMap k eLin.toLinearMap hVW.continuous,
      invFun := ctsDualMap k eLin.symm.toLinearMap hVW.symm.continuous,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun φ ↦ by ext w; exact congrArg φ.1 (eLin.apply_symm_apply w),
      right_inv := fun ψ ↦ by ext v; exact congrArg ψ.1 (eLin.symm_apply_apply v) }
  let hDual : AlgDual k (CtsDual k W) ≃ₜ AlgDual k (CtsDual k V) :=
    { toFun := algDualMap k eDual.symm.toLinearMap, invFun := algDualMap k eDual.toLinearMap,
      left_inv := fun α ↦ by ext φ; exact congrArg α (eDual.symm_apply_apply φ),
      right_inv := fun β ↦ by ext ψ; exact congrArg β (eDual.apply_symm_apply ψ),
      continuous_toFun := continuous_algDualMap k eDual.symm.toLinearMap,
      continuous_invFun := continuous_algDualMap k eDual.toLinearMap }
  have hadd_eq : (fun p : V × V ↦ p.1 + p.2) =
      hVW.symm ∘ ((hVW ∘ Prod.fst) + (hVW ∘ Prod.snd)) := funext fun p ↦ by
    simp only [Function.comp_apply, Pi.add_apply]
    exact (hVW.symm_apply_eq.mpr (eLin.map_add p.1 p.2).symm).symm
  have hneg_eq : (fun a : V ↦ -a) = hVW.symm ∘ Neg.neg ∘ hVW :=
    funext fun a ↦ (hVW.symm_apply_eq.mpr (eLin.map_neg a).symm).symm
  refine ⟨{ continuous_add := hadd_eq ▸ hVW.symm.continuous.comp
              ((hVW.continuous.comp continuous_fst).add (hVW.continuous.comp continuous_snd)),
            continuous_neg := hneg_eq ▸
              hVW.symm.continuous.comp (continuous_neg.comp hVW.continuous) },
    { continuous_const_smul := fun c ↦ by
        have hsmul_eq : (fun x : V ↦ c • x) = hVW.symm ∘ (fun w : W ↦ c • w) ∘ hVW :=
          funext fun x ↦ (hVW.symm_apply_eq.mpr (eLin.map_smul c x).symm).symm
        exact hsmul_eq ▸
          hVW.symm.continuous.comp ((continuous_const_smul c).comp hVW.continuous) }, ?_⟩
  rw [show evalToBidual k V = algDualMap k eDual.symm.toLinearMap ∘ evalToBidual k W ∘ eLin from
    funext fun v ↦ by ext ψ; exact congrArg ψ.1 (eLin.symm_apply_apply v).symm]
  exact hDual.isHomeomorph.comp (hW.2.2.comp hVW.isHomeomorph)

/-- Every pronilpotent `k`-Lie algebra is linearly compact. -/
theorem isLinearlyCompact (h𝔲 : IsPronilpotentLieAlg k 𝔲) : IsLinearlyCompact k 𝔲 := by
  let _ : ∀ J : OpenNilpotentIdeal k 𝔲, TopologicalSpace (𝔲 ⧸ J.ideal) := fun _ ↦ ⊥
  have _ : ∀ J : OpenNilpotentIdeal k 𝔲, DiscreteTopology (𝔲 ⧸ J.ideal) := fun _ ↦ ⟨rfl⟩
  have _ : ∀ J : OpenNilpotentIdeal k 𝔲, FiniteDimensional k (𝔲 ⧸ J.ideal) :=
    fun J ↦ J.finiteDimensional
  have hPi := isLinearlyCompact_pi_finiteDimensional k
    (fun J : OpenNilpotentIdeal k 𝔲 ↦ 𝔲 ⧸ J.ideal)
  let limSub : Submodule k (∀ J : OpenNilpotentIdeal k 𝔲, 𝔲 ⧸ J.ideal) :=
    { carrier := { x | ∀ (J₁ J₂ : OpenNilpotentIdeal k 𝔲) (h : J₁.ideal ≤ J₂.ideal),
        OpenNilpotentIdeal.transition h (x J₁) = x J₂ },
      zero_mem' := fun _ _ _ ↦ map_zero _,
      add_mem' := fun hx hy J₁ J₂ h ↦ by simp [hx J₁ J₂ h, hy J₁ J₂ h],
      smul_mem' := fun c _ hx J₁ J₂ h ↦ by simp [hx J₁ J₂ h] }
  have hClosed : IsClosed (limSub : Set (∀ J : OpenNilpotentIdeal k 𝔲, 𝔲 ⧸ J.ideal)) := by
    have hEq : (limSub : Set (∀ J : OpenNilpotentIdeal k 𝔲, 𝔲 ⧸ J.ideal)) =
        ⋂ (J₁ : OpenNilpotentIdeal k 𝔲) (J₂ : OpenNilpotentIdeal k 𝔲)
          (h : J₁.ideal ≤ J₂.ideal),
          { x | OpenNilpotentIdeal.transition h (x J₁) = x J₂ } := by ext x; simp [limSub]
    rw [hEq]; exact isClosed_iInter fun J₁ ↦ isClosed_iInter fun J₂ ↦ isClosed_iInter fun h ↦
      isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply J₁)) (continuous_apply J₂)
  let eSub : PronilpotentLimit k 𝔲 ≃ₗ[k] limSub :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ Subtype.ext rfl,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have heSub : IsHomeomorph eSub := Homeomorph.isHomeomorph
    { toFun := eSub, invFun := eSub.symm, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      continuous_toFun := continuous_induced_rng.mpr continuous_induced_dom,
      continuous_invFun := continuous_induced_rng.mpr continuous_induced_dom }
  exact isLinearlyCompact_of_linearHomeomorph
    (isLinearlyCompact_of_linearHomeomorph
      (isLinearlyCompact_of_isClosed_submodule k hPi limSub hClosed) eSub heSub)
    h𝔲.toLimitLieEquiv.toLinearEquiv h𝔲.2.2.2.2

end IsPronilpotentLieAlg

end Pronilpotent

section CompletedFreeLieSection

/-- Open `k`-subspace `W ≤ E` of finite codimension. -/
structure OpenFinCodimSubspace (k : Type u) [Field k] (E : Type v)
    [AddCommGroup E] [Module k E] [TopologicalSpace E] where
  /-- Underlying open finite-codimensional subspace of `E`. -/
  subspace : Submodule k E
  isOpen : IsOpen (subspace : Set E)
  finiteDimensional : FiniteDimensional k (E ⧸ subspace)

/-- Indexing pair `(W, c)` for `\widehat{\mathbb L}(E)` with `1 ≤ c`. -/
structure FreeLieStage (k : Type u) [Field k] (E : Type v)
    [AddCommGroup E] [Module k E] [TopologicalSpace E] where
  /-- Open subspace of finite codimension. -/
  W : OpenFinCodimSubspace k E
  /-- Nilpotency class bound `c ≥ 1`. -/
  c : ℕ
  hc : 1 ≤ c

/-- The finite-dimensional nilpotent Lie quotient `\mathbb L(E/W) / \gamma_{c+1}\mathbb L(E/W)`. -/
abbrev FreeLieFactor (k : Type u) [Field k] (E : Type v)
    [AddCommGroup E] [Module k E] [TopologicalSpace E] (i : FreeLieStage k E) : Type max u v :=
  FreeNilpotentLie k (E ⧸ i.W.subspace) i.c

/-- Transition Lie homomorphism `FreeLieFactor k E i' →ₗ⁅k⁆ FreeLieFactor k E i`. -/
@[expose]
def FreeLieStage.transition {k : Type u} [Field k] {E : Type v}
    [AddCommGroup E] [Module k E] [TopologicalSpace E]
    {i' i : FreeLieStage k E} (hW : i'.W.subspace ≤ i.W.subspace) (hc : i.c ≤ i'.c) :
    FreeLieFactor k E i' →ₗ⁅k⁆ FreeLieFactor k E i :=
  (FreeNilpotentLie.proj k (E ⧸ i.W.subspace) hc).comp
    (FreeNilpotentLie.map k (E ⧸ i'.W.subspace)
      (Submodule.mapQ i'.W.subspace i.W.subspace LinearMap.id hW) i'.c)

@[simp]
theorem FreeLieStage.transition_of {k : Type u} [Field k] {E : Type v}
    [AddCommGroup E] [Module k E] [TopologicalSpace E]
    {i' i : FreeLieStage k E} (hW : i'.W.subspace ≤ i.W.subspace)
    (hc : i.c ≤ i'.c) (x : E) :
    FreeLieStage.transition hW hc (FreeNilpotentLie.of k _ i'.c (Submodule.Quotient.mk x)) =
      FreeNilpotentLie.of k _ i.c (i.W.subspace.mkQ x) := by
  unfold FreeLieStage.transition
  rw [LieHom.comp_apply, FreeNilpotentLie.map_of, Submodule.mkQ_apply, Submodule.mapQ_apply,
    LinearMap.id_apply, ← Submodule.mkQ_apply, FreeNilpotentLie.proj_of]

/-- The completed free Lie algebra
`\widehat{\mathbb L}(E) = \varprojlim_{W,c} \mathbb L(E/W) / \gamma_{c+1}\mathbb L(E/W)`. -/
@[expose]
def CompletedFreeLie (k : Type u) [Field k] (E : Type v)
    [AddCommGroup E] [Module k E] [TopologicalSpace E] : Type max u v :=
  { x : ∀ i : FreeLieStage k E, FreeLieFactor k E i //
    ∀ (i' i : FreeLieStage k E) (hW : i'.W.subspace ≤ i.W.subspace) (hc : i.c ≤ i'.c),
      FreeLieStage.transition hW hc (x i') = x i }

section CompletedFreeLieInstances

variable {k : Type u} [Field k] {E : Type v} [AddCommGroup E] [Module k E] [TopologicalSpace E]

@[ext]
theorem CompletedFreeLie.ext {a b : CompletedFreeLie k E} (h : ∀ i, a.1 i = b.1 i) : a = b :=
  Subtype.ext (funext h)

instance : Zero (CompletedFreeLie k E) := ⟨⟨0, fun _ _ _ _ ↦ map_zero _⟩⟩
instance : Add (CompletedFreeLie k E) :=
  ⟨fun a b ↦ ⟨a.1 + b.1, fun i' i hW hc ↦ by simp [a.2 i' i hW hc, b.2 i' i hW hc]⟩⟩
instance : Neg (CompletedFreeLie k E) :=
  ⟨fun a ↦ ⟨-a.1, fun i' i hW hc ↦ by simp [a.2 i' i hW hc]⟩⟩
instance : Sub (CompletedFreeLie k E) :=
  ⟨fun a b ↦ ⟨a.1 - b.1, fun i' i hW hc ↦ by simp [a.2 i' i hW hc, b.2 i' i hW hc]⟩⟩
instance : AddCommGroup (CompletedFreeLie k E) where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc _ _ _ := by ext i; exact add_assoc _ _ _
  zero_add _ := by ext i; exact zero_add _
  add_zero _ := by ext i; exact add_zero _
  neg_add_cancel _ := by ext i; exact neg_add_cancel _
  add_comm _ _ := by ext i; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext i; exact sub_eq_add_neg _ _
instance : Module k (CompletedFreeLie k E) where
  smul c a := ⟨c • a.1, fun i' i hW hc ↦ by simp [a.2 i' i hW hc]⟩
  one_smul _ := by ext i; exact one_smul k _
  mul_smul c d a := by ext i; exact mul_smul c d (a.1 i)
  smul_zero c := by ext i; exact smul_zero c
  smul_add c a b := by ext i; exact smul_add c (a.1 i) (b.1 i)
  add_smul c d a := by ext i; exact add_smul c d (a.1 i)
  zero_smul a := by ext i; exact zero_smul k (a.1 i)
instance : LieRing (CompletedFreeLie k E) where
  bracket a b :=
    ⟨fun i ↦ ⁅a.1 i, b.1 i⁆, fun i' i hW hc ↦ by simp [a.2 i' i hW hc, b.2 i' i hW hc]⟩
  add_lie a b c := by ext i; exact add_lie (a.1 i) (b.1 i) (c.1 i)
  lie_add a b c := by ext i; exact lie_add (a.1 i) (b.1 i) (c.1 i)
  lie_self a := by ext i; exact lie_self (a.1 i)
  leibniz_lie a b c := by ext i; exact leibniz_lie (a.1 i) (b.1 i) (c.1 i)
instance : LieAlgebra k (CompletedFreeLie k E) where
  lie_smul c a b := by ext i; exact lie_smul c (a.1 i) (b.1 i)
instance instTopologicalSpaceCompletedFreeLie : TopologicalSpace (CompletedFreeLie k E) :=
  @TopologicalSpace.induced _ (∀ i : FreeLieStage k E, FreeLieFactor k E i) Subtype.val
    (@Pi.topologicalSpace _ _ (fun _ ↦ ⊥))

end CompletedFreeLieInstances

namespace CompletedFreeLie

variable (k : Type u) [Field k] (E : Type v) [AddCommGroup E] [Module k E] [TopologicalSpace E]

/-- Coordinate projection `CompletedFreeLie k E →ₗ⁅k⁆ FreeLieFactor k E i`. -/
@[expose]
def proj (i : FreeLieStage k E) : CompletedFreeLie k E →ₗ⁅k⁆ FreeLieFactor k E i where
  toFun x := x.1 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

lemma continuous_proj (i : FreeLieStage k E) :
    @Continuous (CompletedFreeLie k E) (FreeLieFactor k E i) _ ⊥ (proj k E i) := by
  let _ : ∀ j : FreeLieStage k E, TopologicalSpace (FreeLieFactor k E j) := fun _ ↦ ⊥
  exact (continuous_apply i).comp continuous_induced_dom

/-- Canonical `k`-linear inclusion `of : E →ₗ[k] CompletedFreeLie k E`. -/
@[expose]
def of : E →ₗ[k] CompletedFreeLie k E where
  toFun x := ⟨fun i ↦ FreeNilpotentLie.of k (E ⧸ i.W.subspace) i.c (i.W.subspace.mkQ x),
    fun _ _ hW hc ↦ FreeLieStage.transition_of hW hc x⟩
  map_add' x y := by
    ext i
    exact map_add (FreeNilpotentLie.of k (E ⧸ i.W.subspace) i.c)
      (i.W.subspace.mkQ x) (i.W.subspace.mkQ y)
  map_smul' c x := by
    ext i
    exact map_smul (FreeNilpotentLie.of k (E ⧸ i.W.subspace) i.c) c (i.W.subspace.mkQ x)

@[simp]
theorem of_apply (x : E) (i : FreeLieStage k E) :
    (of k E x).1 i = FreeNilpotentLie.of k (E ⧸ i.W.subspace) i.c (i.W.subspace.mkQ x) := rfl

theorem continuous_of [IsTopologicalAddGroup E] : Continuous (of k E) := by
  let _ : ∀ i : FreeLieStage k E, TopologicalSpace (FreeLieFactor k E i) := fun _ ↦ ⊥
  have _ : ∀ i : FreeLieStage k E, DiscreteTopology (FreeLieFactor k E i) := fun _ ↦ ⟨rfl⟩
  let _ : ∀ i : FreeLieStage k E, TopologicalSpace (E ⧸ i.W.subspace) := fun _ ↦ ⊥
  have _ : ∀ i : FreeLieStage k E, DiscreteTopology (E ⧸ i.W.subspace) := fun _ ↦ ⟨rfl⟩
  rw [continuous_induced_rng, continuous_pi_iff]
  exact fun i ↦ (continuous_of_discreteTopology
    (f := FreeNilpotentLie.of k (E ⧸ i.W.subspace) i.c)).comp
    (continuous_submodule_mkQ_of_isOpen i.W.isOpen)

private lemma exists_common_stage (F : Finset (FreeLieStage k E)) :
    ∃ i₀ : FreeLieStage k E, ∀ i ∈ F, i₀.W.subspace ≤ i.W.subspace ∧ i.c ≤ i₀.c := by
  classical
  let toPi : E →ₗ[k] (∀ i : F, E ⧸ i.1.W.subspace) :=
    { toFun := fun x i ↦ i.1.W.subspace.mkQ x,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hker : LinearMap.ker toPi = ⨅ i ∈ F, i.W.subspace := by
    ext x; simp [toPi, Submodule.mem_iInf, Submodule.Quotient.mk_eq_zero, funext_iff]
  have hW₀_open : IsOpen ((LinearMap.ker toPi : Submodule k E) : Set E) := by
    rw [hker, show (↑(⨅ i ∈ F, i.W.subspace) : Set E) = ⋂ i ∈ F, (i.W.subspace : Set E) by
      ext x; simp]
    exact F.finite_toSet.isOpen_biInter fun i _ ↦ i.W.isOpen
  have _ : ∀ i : F, FiniteDimensional k (E ⧸ i.1.W.subspace) := fun i ↦ i.1.W.finiteDimensional
  refine ⟨⟨⟨LinearMap.ker toPi, hW₀_open,
    LinearEquiv.finiteDimensional toPi.quotKerEquivRange.symm⟩,
    max 1 (F.sup fun i ↦ i.c), le_max_left 1 _⟩,
    fun i hi ↦ ⟨by change toPi.ker ≤ i.W.subspace; rw [hker]; exact iInf₂_le i hi,
      (Finset.le_sup hi).trans (le_max_right 1 _)⟩⟩

private lemma exists_stage_of_isOpen {U : Set (CompletedFreeLie k E)} (hU : IsOpen U)
    (h0U : (0 : CompletedFreeLie k E) ∈ U) :
    ∃ i₀ : FreeLieStage k E, ∀ x : CompletedFreeLie k E, x.1 i₀ = 0 → x ∈ U := by
  let _ : ∀ i : FreeLieStage k E, TopologicalSpace (FreeLieFactor k E i) := fun _ ↦ ⊥
  rw [isOpen_induced_iff] at hU; obtain ⟨W, hWopen, rfl⟩ := hU
  rw [isOpen_pi_iff] at hWopen
  obtain ⟨F, P, hP0, hFP⟩ := hWopen (0 : CompletedFreeLie k E).1 h0U
  obtain ⟨i₀, hi₀⟩ := exists_common_stage k E F
  refine ⟨i₀, fun x hxi₀ ↦ hFP fun i hi ↦ ?_⟩
  change x.1 i ∈ P i; rw [← x.2 i₀ i (hi₀ i hi).1 (hi₀ i hi).2, hxi₀, map_zero]; exact (hP0 i hi).2

private def factorMk (i : FreeLieStage k E) (w : FreeLieAlgebra k (E ⧸ i.W.subspace)) :
    FreeLieFactor k E i :=
  LieSubmodule.Quotient.mk (LieSubmodule.Quotient.mk w)

private lemma factorMk_add (i : FreeLieStage k E)
    (w₁ w₂ : FreeLieAlgebra k (E ⧸ i.W.subspace)) :
    factorMk k E i (w₁ + w₂) = factorMk k E i w₁ + factorMk k E i w₂ := rfl

private lemma factorMk_smul (i : FreeLieStage k E) (c : k)
    (w : FreeLieAlgebra k (E ⧸ i.W.subspace)) :
    factorMk k E i (c • w) = c • factorMk k E i w := rfl

private lemma factorMk_lie (i : FreeLieStage k E)
    (w₁ w₂ : FreeLieAlgebra k (E ⧸ i.W.subspace)) :
    factorMk k E i ⁅w₁, w₂⁆ = ⁅factorMk k E i w₁, factorMk k E i w₂⁆ := rfl

private lemma surjective_mk_factor (i : FreeLieStage k E) (z : FreeLieFactor k E i) :
    ∃ w : FreeLieAlgebra k (E ⧸ i.W.subspace), factorMk k E i w = z := by
  induction z using Quotient.inductionOn' with
  | h y => induction y using Quotient.inductionOn' with
    | h w => exact ⟨w, rfl⟩

/-- Density of the Lie subalgebra generated by `Set.range (CompletedFreeLie.of k E)`. -/
theorem dense_lieSpan_range_of :
    Dense (LieSubalgebra.lieSpan k (CompletedFreeLie k E) (Set.range (of k E)) :
      Set (CompletedFreeLie k E)) := by
  let _ : ∀ i : FreeLieStage k E, TopologicalSpace (FreeLieFactor k E i) := fun _ ↦ ⊥
  have _ : ∀ i : FreeLieStage k E, DiscreteTopology (FreeLieFactor k E i) := fun _ ↦ ⟨rfl⟩
  rw [dense_iff_inter_open]; intro U hU ⟨x₀, hx₀⟩
  rw [isOpen_induced_iff] at hU; obtain ⟨V, hVopen, rfl⟩ := hU
  rw [isOpen_pi_iff] at hVopen
  obtain ⟨F, P, hP0, hFP⟩ := hVopen x₀.1 hx₀
  obtain ⟨i₀, hi₀⟩ := exists_common_stage k E F
  let L₀ := LieSubalgebra.lieSpan k (CompletedFreeLie k E) (Set.range (of k E))
  have hproj_top : L₀.map (proj k E i₀) = ⊤ := by
    rw [eq_top_iff]; intro z htop; clear htop
    obtain ⟨w, rfl⟩ := surjective_mk_factor k E i₀ z
    have hw : w ∈ LieSubalgebra.lieSpan k (FreeLieAlgebra k (E ⧸ i₀.W.subspace))
        (Set.range (FreeLieAlgebra.of k)) := by
      rw [TauCeti.FreeLieAlgebra.lieSpan_range_of_eq_top (R := k) (X := E ⧸ i₀.W.subspace)]
      exact LieSubalgebra.mem_top w
    induction hw using LieSubalgebra.lieSpan_induction with
    | mem _ hmem =>
      obtain ⟨q, rfl⟩ := hmem
      obtain ⟨e, rfl⟩ := Submodule.mkQ_surjective i₀.W.subspace q
      exact ⟨of k E e, LieSubalgebra.subset_lieSpan ⟨e, rfl⟩,
        (rfl : proj k E i₀ (of k E e) =
          factorMk k E i₀ (FreeLieAlgebra.of k (i₀.W.subspace.mkQ e)))⟩
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => rw [factorMk_add]; exact Submodule.add_mem _ ha hb
    | smul c _ _ ha => rw [factorMk_smul]; exact Submodule.smul_mem _ c ha
    | lie _ _ _ _ ha hb => rw [factorMk_lie]; exact LieSubalgebra.lie_mem _ ha hb
  obtain ⟨y, hyL₀, hyi₀⟩ :=
    (LieSubalgebra.mem_map (proj k E i₀) L₀ (x₀.1 i₀)).mp (hproj_top ▸ LieSubalgebra.mem_top _)
  refine ⟨y, ⟨hFP fun i hi ↦ ?_, hyL₀⟩⟩
  change y.1 i ∈ P i
  rw [← y.2 i₀ i (hi₀ i hi).1 (hi₀ i hi).2]
  change FreeLieStage.transition (hi₀ i hi).1 (hi₀ i hi).2 (proj k E i₀ y) ∈ P i
  rw [hyi₀, x₀.2 i₀ i (hi₀ i hi).1 (hi₀ i hi).2]; exact (hP0 i hi).2

/-- Two continuous `k`-Lie homomorphisms out of `CompletedFreeLie k E` into a Hausdorff Lie
algebra agree everywhere if they agree on `Set.range (CompletedFreeLie.of k E)`. -/
theorem eq_of_eq_on_of {L : Type*} [LieRing L] [LieAlgebra k L] [TopologicalSpace L] [T2Space L]
    {f g : CompletedFreeLie k E →ₗ⁅k⁆ L} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x : E, f (of k E x) = g (of k E x)) : f = g := by
  let eqSub : LieSubalgebra k (CompletedFreeLie k E) :=
    { carrier := { z | f z = g z }, zero_mem' := by simp,
      add_mem' := fun {a b} ha hb ↦ by change f (a + b) = g (a + b); rw [map_add, map_add, ha, hb],
      smul_mem' := fun c {a} ha ↦ by change f (c • a) = g (c • a); rw [map_smul, map_smul, ha],
      lie_mem' := fun {a b} ha hb ↦ by
        change f ⁅a, b⁆ = g ⁅a, b⁆; rw [LieHom.map_lie, LieHom.map_lie, ha, hb] }
  have hle : LieSubalgebra.lieSpan k (CompletedFreeLie k E) (Set.range (of k E)) ≤ eqSub := by
    rw [LieSubalgebra.lieSpan_le]; rintro _ ⟨x, rfl⟩; exact h x
  have hcl : closure (LieSubalgebra.lieSpan k (CompletedFreeLie k E) (Set.range (of k E)) :
      Set (CompletedFreeLie k E)) ⊆ eqSub := (isClosed_eq hf hg).closure_subset_iff.mpr hle
  have huniv : (eqSub : Set (CompletedFreeLie k E)) = Set.univ :=
    Set.eq_univ_of_subset hcl (by rw [(dense_lieSpan_range_of k E).closure_eq])
  ext z; exact (huniv ▸ Set.mem_univ z : z ∈ (eqSub : Set (CompletedFreeLie k E)))

private def stageIdeal (i : FreeLieStage k E) :
    OpenNilpotentIdeal k (CompletedFreeLie k E) :=
  let _ : TopologicalSpace (FreeLieFactor k E i) := ⊥
  have _ : DiscreteTopology (FreeLieFactor k E i) := ⟨rfl⟩
  have _ : FiniteDimensional k (E ⧸ i.W.subspace) := i.W.finiteDimensional
  have _ : FiniteDimensional k (FreeLieFactor k E i) :=
    FreeNilpotentLie.finiteDimensional k (E ⧸ i.W.subspace) i.c
  have _ : LieRing.IsNilpotent (FreeLieFactor k E i) := FreeNilpotentLie.instIsNilpotent k _ i.c
  let qEmb : (CompletedFreeLie k E ⧸ (proj k E i).ker) →ₗ⁅k⁆ FreeLieFactor k E i :=
    lieIdealLift (proj k E i).ker (proj k E i) fun _ h ↦ h
  have hqEmb : Function.Injective qEmb := fun q₁ q₂ hq ↦ by
    induction q₁, q₂ using Quotient.inductionOn₂' with
    | _ x₁ x₂ =>
      rw [LieSubmodule.Quotient.is_quotient_mk, LieSubmodule.Quotient.is_quotient_mk] at hq ⊢
      rw [Submodule.Quotient.eq]; change proj k E i (x₁ - x₂) = 0
      rw [map_sub, sub_eq_zero]; exact hq
  { ideal := (proj k E i).ker,
    isOpen := (isOpen_discrete {0}).preimage (continuous_proj k E i),
    finiteDimensional := FiniteDimensional.of_injective qEmb.toLinearMap hqEmb,
    isNilpotent := Function.Injective.lieAlgebra_isNilpotent hqEmb }

/-- `CompletedFreeLie k E` is a pronilpotent `k`-Lie algebra. -/
theorem isPronilpotentLieAlg : IsPronilpotentLieAlg k (CompletedFreeLie k E) := by
  let _ : ∀ i : FreeLieStage k E, TopologicalSpace (FreeLieFactor k E i) := fun _ ↦ ⊥
  have _ : ∀ i : FreeLieStage k E, DiscreteTopology (FreeLieFactor k E i) := fun _ ↦ ⟨rfl⟩
  have hAdd : IsTopologicalAddGroup (CompletedFreeLie k E) :=
    { continuous_add := by
        rw [continuous_induced_rng, continuous_pi_iff]; intro i
        exact (continuous_of_discreteTopology
          (f := fun p : FreeLieFactor k E i × FreeLieFactor k E i ↦ p.1 + p.2)).comp
          (((continuous_proj k E i).comp continuous_fst).prodMk
            ((continuous_proj k E i).comp continuous_snd)),
      continuous_neg := by
        rw [continuous_induced_rng, continuous_pi_iff]; intro i
        exact (continuous_of_discreteTopology (f := fun z : FreeLieFactor k E i ↦ -z)).comp
          (continuous_proj k E i) }
  have hSmul : ContinuousConstSMul k (CompletedFreeLie k E) :=
    { continuous_const_smul := fun c ↦ by
        rw [continuous_induced_rng, continuous_pi_iff]; intro i
        exact (continuous_of_discreteTopology (f := fun z : FreeLieFactor k E i ↦ c • z)).comp
          (continuous_proj k E i) }
  have hT2 : T2Space (CompletedFreeLie k E) :=
    ⟨fun a b h ↦ by
      obtain ⟨U, V, hU, hV, ha, hb, hUV⟩ := t2_separation (Subtype.coe_ne_coe.mpr h)
      exact ⟨Subtype.val ⁻¹' U, Subtype.val ⁻¹' V,
        hU.preimage continuous_induced_dom, hV.preimage continuous_induced_dom,
        ha, hb, hUV.preimage Subtype.val⟩⟩
  have hBasis : ∀ U ∈ nhds (0 : CompletedFreeLie k E),
      ∃ J : OpenNilpotentIdeal k (CompletedFreeLie k E),
        (J.ideal : Set (CompletedFreeLie k E)) ⊆ U := by
    intro U hU; obtain ⟨V, hVU, hVopen, h0V⟩ := mem_nhds_iff.mp hU
    obtain ⟨i₀, hi₀⟩ := exists_stage_of_isOpen k E hVopen h0V
    exact ⟨stageIdeal k E i₀, fun x hx ↦ hVU (hi₀ x hx)⟩
  let pick (J : OpenNilpotentIdeal k (CompletedFreeLie k E))
      (q : CompletedFreeLie k E ⧸ J.ideal) : CompletedFreeLie k E :=
    Classical.choose ((LieIdeal.surjective_mkQ J.ideal) q)
  have hpick (J : OpenNilpotentIdeal k (CompletedFreeLie k E))
      (q : CompletedFreeLie k E ⧸ J.ideal) : J.ideal.mkQ (pick J q) = q :=
    Classical.choose_spec ((LieIdeal.surjective_mkQ J.ideal) q)
  let invFun : PronilpotentLimit k (CompletedFreeLie k E) → CompletedFreeLie k E := fun t ↦
    ⟨fun i ↦ (pick (stageIdeal k E i) (t.1 (stageIdeal k E i))).1 i, fun i' i hW hc ↦ by
      let g' := pick (stageIdeal k E i') (t.1 (stageIdeal k E i'))
      let g := pick (stageIdeal k E i) (t.1 (stageIdeal k E i))
      have hJ : (stageIdeal k E i').ideal ≤ (stageIdeal k E i).ideal := fun z hz ↦ by
        change z.1 i = 0; rw [← z.2 i' i hW hc, show z.1 i' = 0 from hz, map_zero]
      have heqQ : (stageIdeal k E i).ideal.mkQ g' = (stageIdeal k E i).ideal.mkQ g := by
        change OpenNilpotentIdeal.transition hJ ((stageIdeal k E i').ideal.mkQ g') = _
        rw [hpick, t.2 (stageIdeal k E i') (stageIdeal k E i) hJ, hpick]
      have hsub : g' - g ∈ (stageIdeal k E i).ideal :=
        (LieIdeal.mkQ_eq_zero _).mp (by rw [map_sub, sub_eq_zero, heqQ])
      exact (g'.2 i' i hW hc).trans (sub_eq_zero.mp hsub)⟩
  have hright : Function.RightInverse invFun (toPronilpotentLimit k (CompletedFreeLie k E)) := by
    intro t; ext J
    obtain ⟨i₀, hi₀⟩ := exists_stage_of_isOpen k E J.isOpen J.ideal.zero_mem
    have hle : (stageIdeal k E i₀).ideal ≤ J.ideal := fun x hx ↦ hi₀ x hx
    let g := pick (stageIdeal k E i₀) (t.1 (stageIdeal k E i₀))
    have hsub : invFun t - g ∈ J.ideal := hle (sub_self (g.1 i₀))
    have heqJ : J.ideal.mkQ (invFun t) = J.ideal.mkQ g :=
      sub_eq_zero.mp ((map_sub J.ideal.mkQ (invFun t) g).symm.trans
        ((LieIdeal.mkQ_eq_zero J.ideal).mpr hsub))
    change J.ideal.mkQ (invFun t) = t.1 J; rw [heqJ]
    change OpenNilpotentIdeal.transition hle ((stageIdeal k E i₀).ideal.mkQ g) = t.1 J
    rw [hpick, t.2 (stageIdeal k E i₀) J hle]
  have hinj : Function.Injective (toPronilpotentLimit k (CompletedFreeLie k E)) := by
    intro x y hxy; rw [← sub_eq_zero]; by_contra hne
    obtain ⟨U, V, _, hV, hxU, hyV, hdisj⟩ := t2_separation hne
    obtain ⟨J, hJ⟩ := hBasis V (hV.mem_nhds hyV)
    have hmem : x - y ∈ J.ideal := (LieIdeal.mkQ_eq_zero _).mp (by
      rw [map_sub, sub_eq_zero]; exact congrFun (congrArg Subtype.val hxy) J)
    exact Set.disjoint_left.mp hdisj hxU (hJ hmem)
  let _ : ∀ J : OpenNilpotentIdeal k (CompletedFreeLie k E),
      TopologicalSpace (CompletedFreeLie k E ⧸ J.ideal) := fun _ ↦ ⊥
  have _ : ∀ J : OpenNilpotentIdeal k (CompletedFreeLie k E),
      DiscreteTopology (CompletedFreeLie k E ⧸ J.ideal) := fun _ ↦ ⟨rfl⟩
  let homeo : CompletedFreeLie k E ≃ₜ PronilpotentLimit k (CompletedFreeLie k E) :=
    { toFun := toPronilpotentLimit k (CompletedFreeLie k E), invFun := invFun,
      left_inv := fun _ ↦ hinj (hright _), right_inv := hright,
      continuous_toFun := continuous_toPronilpotentLimit k (CompletedFreeLie k E),
      continuous_invFun := by
        rw [continuous_induced_rng, continuous_pi_iff]; intro i
        exact (continuous_of_discreteTopology (f := fun q ↦ (pick (stageIdeal k E i) q).1 i)).comp
          ((continuous_apply (stageIdeal k E i)).comp continuous_induced_dom) }
  exact ⟨hAdd, hSmul, hT2, hBasis, homeo.isHomeomorph⟩

section UniversalAndFunctoriality

variable {k E} {𝔲 : Type w} [LieRing 𝔲] [LieAlgebra k 𝔲] [TopologicalSpace 𝔲]

/-- **Universal property of `\widehat{\mathbb L}(E)` (Lemma 2.2).** -/
theorem existsUnique_lift (h𝔲 : IsPronilpotentLieAlg k 𝔲) (a : E →ₗ[k] 𝔲) (ha : Continuous a) :
    ∃! Φ : CompletedFreeLie k E →ₗ⁅k⁆ 𝔲,
      Continuous Φ ∧ ∀ x : E, Φ (of k E x) = a x := by
  have _ : IsTopologicalAddGroup 𝔲 := h𝔲.1; have _ : T2Space 𝔲 := h𝔲.2.2.1
  let _ : ∀ J : OpenNilpotentIdeal k 𝔲, TopologicalSpace (𝔲 ⧸ J.ideal) := fun _ ↦ ⊥
  have _ : ∀ J : OpenNilpotentIdeal k 𝔲, DiscreteTopology (𝔲 ⧸ J.ideal) := fun _ ↦ ⟨rfl⟩
  let aJ (J : OpenNilpotentIdeal k 𝔲) : E →ₗ[k] (𝔲 ⧸ J.ideal) := J.ideal.mkQ.toLinearMap.comp a
  have haJ_cont (J : OpenNilpotentIdeal k 𝔲) : Continuous (aJ J) :=
    (continuous_submodule_mkQ_of_isOpen (W := J.ideal.toSubmodule) J.isOpen).comp ha
  let WJ (J : OpenNilpotentIdeal k 𝔲) : OpenFinCodimSubspace k E :=
    { subspace := LinearMap.ker (aJ J), isOpen := (isOpen_discrete {0}).preimage (haJ_cont J),
      finiteDimensional := by
        have _ : FiniteDimensional k (𝔲 ⧸ J.ideal) := J.finiteDimensional
        exact LinearEquiv.finiteDimensional (aJ J).quotKerEquivRange.symm }
  let cJ (J : OpenNilpotentIdeal k 𝔲) : ℕ :=
    max 1 (Classical.choose ((LieModule.isNilpotent_iff k (𝔲 ⧸ J.ideal) (𝔲 ⧸ J.ideal)).mp
      J.isNilpotent))
  have hcJ_bot (J : OpenNilpotentIdeal k 𝔲) :
      LieModule.lowerCentralSeries k (𝔲 ⧸ J.ideal) (𝔲 ⧸ J.ideal) (cJ J) = ⊥ :=
    le_bot_iff.mp ((LieModule.antitone_lowerCentralSeries k (𝔲 ⧸ J.ideal) (𝔲 ⧸ J.ideal)
      (le_max_right 1 _)).trans (le_of_eq (Classical.choose_spec
        ((LieModule.isNilpotent_iff k (𝔲 ⧸ J.ideal) (𝔲 ⧸ J.ideal)).mp J.isNilpotent))))
  let gJ (J : OpenNilpotentIdeal k 𝔲) :
      FreeLieFactor k E ⟨WJ J, cJ J, le_max_left 1 _⟩ →ₗ⁅k⁆ (𝔲 ⧸ J.ideal) :=
    FreeNilpotentLie.lift k (E ⧸ (WJ J).subspace) ((WJ J).subspace.liftQ (aJ J) le_rfl)
      (hcJ_bot J)
  let ΦJ (J : OpenNilpotentIdeal k 𝔲) : CompletedFreeLie k E →ₗ⁅k⁆ (𝔲 ⧸ J.ideal) :=
    (gJ J).comp (proj k E ⟨WJ J, cJ J, le_max_left 1 _⟩)
  have hΦJ_cont (J : OpenNilpotentIdeal k 𝔲) : Continuous (ΦJ J) := by
    let _ : TopologicalSpace (FreeLieFactor k E ⟨WJ J, cJ J, le_max_left 1 _⟩) := ⊥
    have _ : DiscreteTopology (FreeLieFactor k E ⟨WJ J, cJ J, le_max_left 1 _⟩) := ⟨rfl⟩
    exact (continuous_of_discreteTopology (f := gJ J)).comp (continuous_proj k E _)
  let ΦLim : CompletedFreeLie k E →ₗ⁅k⁆ PronilpotentLimit k 𝔲 :=
    { toFun := fun z ↦ ⟨fun J ↦ ΦJ J z, fun J₁ J₂ h ↦ DFunLike.congr_fun
        (eq_of_eq_on_of k E (f := (OpenNilpotentIdeal.transition h).comp (ΦJ J₁)) (g := ΦJ J₂)
          ((continuous_of_discreteTopology (f := OpenNilpotentIdeal.transition h)).comp
            (hΦJ_cont J₁))
          (hΦJ_cont J₂) (fun x ↦ by
            have h1 : ΦJ J₁ (of k E x) = (LieSubmodule.Quotient.mk (a x) : 𝔲 ⧸ J₁.ideal) :=
              (FreeNilpotentLie.lift_of k (E ⧸ (WJ J₁).subspace) _ (hcJ_bot J₁) _).trans rfl
            have h2 : ΦJ J₂ (of k E x) = (LieSubmodule.Quotient.mk (a x) : 𝔲 ⧸ J₂.ideal) :=
              (FreeNilpotentLie.lift_of k (E ⧸ (WJ J₂).subspace) _ (hcJ_bot J₂) _).trans rfl
            rw [LieHom.comp_apply, h1, h2]; rfl)) z⟩,
      map_add' := fun _ _ ↦ by ext J; exact map_add (ΦJ J) _ _,
      map_smul' := fun _ _ ↦ by ext J; exact map_smul (ΦJ J) _ _,
      map_lie' := @fun x y ↦ by ext J; exact (ΦJ J).map_lie (x := x) (y := y) }
  have hΦLim_cont : Continuous ΦLim := by
    rw [continuous_induced_rng, continuous_pi_iff]; exact hΦJ_cont
  let Φ : CompletedFreeLie k E →ₗ⁅k⁆ 𝔲 := h𝔲.toLimitLieEquiv.symm.toLieHom.comp ΦLim
  have hΦ_of : ∀ x : E, Φ (of k E x) = a x := fun x ↦ by
    apply h𝔲.toLimitHomeomorph.injective
    change h𝔲.toLimitHomeomorph (h𝔲.toLimitHomeomorph.symm (ΦLim (of k E x))) =
      h𝔲.toLimitHomeomorph (a x)
    rw [h𝔲.toLimitHomeomorph.apply_symm_apply]
    ext J
    exact FreeNilpotentLie.lift_of k (E ⧸ (WJ J).subspace) _ (hcJ_bot J) _
  refine ⟨Φ, ⟨h𝔲.toLimitHomeomorph.symm.continuous.comp hΦLim_cont, hΦ_of⟩, ?_⟩
  rintro Ψ ⟨hΨcont, hΨof⟩
  exact eq_of_eq_on_of k E hΨcont (h𝔲.toLimitHomeomorph.symm.continuous.comp hΦLim_cont)
    fun x ↦ (hΨof x).trans (hΦ_of x).symm

/-- Universal continuous Lie extension `CompletedFreeLie k E →ₗ⁅k⁆ 𝔲` of `a : E →ₗ[k] 𝔲`. -/
@[expose]
def lift (h𝔲 : IsPronilpotentLieAlg k 𝔲) (a : E →ₗ[k] 𝔲) (ha : Continuous a) :
    CompletedFreeLie k E →ₗ⁅k⁆ 𝔲 := (existsUnique_lift h𝔲 a ha).choose

theorem continuous_lift (h𝔲 : IsPronilpotentLieAlg k 𝔲) (a : E →ₗ[k] 𝔲) (ha : Continuous a) :
    Continuous (lift h𝔲 a ha) := (existsUnique_lift h𝔲 a ha).choose_spec.1.1

@[simp]
theorem lift_of (h𝔲 : IsPronilpotentLieAlg k 𝔲) (a : E →ₗ[k] 𝔲) (ha : Continuous a) (x : E) :
    lift h𝔲 a ha (of k E x) = a x := (existsUnique_lift h𝔲 a ha).choose_spec.1.2 x

/-- Functorial action `CompletedFreeLie k E →ₗ⁅k⁆ CompletedFreeLie k F` of `T : E →ₗ[k] F`. -/
@[expose]
def map {F : Type w} [AddCommGroup F] [Module k F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] (T : E →ₗ[k] F) (hT : Continuous T) :
    CompletedFreeLie k E →ₗ⁅k⁆ CompletedFreeLie k F :=
  lift (isPronilpotentLieAlg k F)
    { toFun := fun x ↦ of k F (T x), map_add' := fun x y ↦ by simp,
      map_smul' := fun c x ↦ by simp }
    ((continuous_of k F).comp hT)

theorem continuous_map {F : Type w} [AddCommGroup F] [Module k F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] (T : E →ₗ[k] F) (hT : Continuous T) :
    Continuous (map T hT) := continuous_lift _ _ _

@[simp]
theorem map_of {F : Type w} [AddCommGroup F] [Module k F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] (T : E →ₗ[k] F) (hT : Continuous T) (x : E) :
    map T hT (of k E x) = of k F (T x) :=
  lift_of (isPronilpotentLieAlg k F)
    { toFun := fun y ↦ of k F (T y), map_add' := fun y z ↦ by simp,
      map_smul' := fun c y ↦ by simp }
    ((continuous_of k F).comp hT) x

end UniversalAndFunctoriality

end CompletedFreeLie

end CompletedFreeLieSection

section ProunipotentAndProjective

/-- Canonical `ℚ`-module structure on `𝔲 ⧸ I` compatible with `LieQuotientLieRing`. -/
@[expose, instance_reducible]
def ratModuleOfLieIdeal {k : Type u} [Field k] [CharZero k] {𝔲 : Type w}
    [LieRing 𝔲] [LieAlgebra k 𝔲] (I : LieIdeal k 𝔲) : Module ℚ (𝔲 ⧸ I) :=
  let _ : LieRing (𝔲 ⧸ I) := LieSubmodule.Quotient.lieQuotientLieRing I
  let _ : LieAlgebra k (𝔲 ⧸ I) := LieSubmodule.Quotient.lieQuotientLieAlgebra I
  { smul := fun q x ↦ (algebraMap ℚ k q) • x,
    one_smul := fun x ↦ show (algebraMap ℚ k 1) • x = x by rw [map_one, one_smul],
    mul_smul := fun q₁ q₂ x ↦
      show (algebraMap ℚ k (q₁ * q₂)) • x = (algebraMap ℚ k q₁) • ((algebraMap ℚ k q₂) • x) by
        rw [map_mul, mul_smul],
    smul_zero := fun q ↦ show (algebraMap ℚ k q) • (0 : 𝔲 ⧸ I) = 0 from smul_zero _,
    smul_add := fun q x y ↦
      show (algebraMap ℚ k q) • (x + y) = (algebraMap ℚ k q) • x + (algebraMap ℚ k q) • y from
        smul_add _ x y,
    add_smul := fun q₁ q₂ x ↦
      show (algebraMap ℚ k (q₁ + q₂)) • x = (algebraMap ℚ k q₁) • x + (algebraMap ℚ k q₂) • x by
        rw [map_add, add_smul],
    zero_smul := fun x ↦ show (algebraMap ℚ k 0) • x = 0 by rw [map_zero, zero_smul] }

/-- Canonical BCH group structure on `TauCeti.NilpotentBCHGroup (𝔲 ⧸ I)`. -/
@[expose, instance_reducible]
def bchGroupOfLieIdeal {k : Type u} [Field k] [CharZero k] {𝔲 : Type w}
    [LieRing 𝔲] [LieAlgebra k 𝔲] (I : LieIdeal k 𝔲)
    (hnil : LieRing.IsNilpotent (𝔲 ⧸ I)) : Group (TauCeti.NilpotentBCHGroup (𝔲 ⧸ I)) :=
  @TauCeti.NilpotentBCHGroup.instGroup (𝔲 ⧸ I) (LieSubmodule.Quotient.lieQuotientLieRing I)
    (ratModuleOfLieIdeal I) hnil

/-- Nilpotent BCH group on the quotient `𝔲 ⧸ J.ideal` over a characteristic-zero field `k`. -/
abbrev NilpotentQuotBCH {k : Type u} [Field k] {𝔲 : Type w}
    [LieRing 𝔲] [LieAlgebra k 𝔲] [TopologicalSpace 𝔲] (J : OpenNilpotentIdeal k 𝔲) : Type w :=
  TauCeti.NilpotentBCHGroup (𝔲 ⧸ J.ideal)

/-- Transition group homomorphism `NilpotentQuotBCH J →* NilpotentQuotBCH K`. -/
@[expose]
def nilpotentQuotBCHMap {k : Type u} [Field k] [CharZero k] {𝔲 𝔳 : Type*}
    [LieRing 𝔲] [LieAlgebra k 𝔲] [TopologicalSpace 𝔲]
    [LieRing 𝔳] [LieAlgebra k 𝔳] [TopologicalSpace 𝔳]
    {J : OpenNilpotentIdeal k 𝔲} {K : OpenNilpotentIdeal k 𝔳}
    (φ : (𝔲 ⧸ J.ideal) →ₗ⁅k⁆ (𝔳 ⧸ K.ideal)) :
    let _ : Group (TauCeti.NilpotentBCHGroup (𝔲 ⧸ J.ideal)) :=
      bchGroupOfLieIdeal J.ideal J.isNilpotent
    let _ : Group (TauCeti.NilpotentBCHGroup (𝔳 ⧸ K.ideal)) :=
      bchGroupOfLieIdeal K.ideal K.isNilpotent
    TauCeti.NilpotentBCHGroup (𝔲 ⧸ J.ideal) →* TauCeti.NilpotentBCHGroup (𝔳 ⧸ K.ideal) :=
  @TauCeti.NilpotentBCHGroup.map k _ (𝔲 ⧸ J.ideal) (𝔳 ⧸ K.ideal)
    (LieSubmodule.Quotient.lieQuotientLieRing J.ideal)
    (ratModuleOfLieIdeal J.ideal) J.isNilpotent
    (LieSubmodule.Quotient.lieQuotientLieAlgebra J.ideal)
    (LieSubmodule.Quotient.lieQuotientLieRing K.ideal)
    (ratModuleOfLieIdeal K.ideal) K.isNilpotent
    (LieSubmodule.Quotient.lieQuotientLieAlgebra K.ideal) φ

@[simp]
theorem log_nilpotentQuotBCHMap {k : Type u} [Field k] [CharZero k] {𝔲 𝔳 : Type*}
    [LieRing 𝔲] [LieAlgebra k 𝔲] [TopologicalSpace 𝔲]
    [LieRing 𝔳] [LieAlgebra k 𝔳] [TopologicalSpace 𝔳]
    {J : OpenNilpotentIdeal k 𝔲} {K : OpenNilpotentIdeal k 𝔳}
    (φ : (𝔲 ⧸ J.ideal) →ₗ⁅k⁆ (𝔳 ⧸ K.ideal))
    (g : TauCeti.NilpotentBCHGroup (𝔲 ⧸ J.ideal)) :
    (nilpotentQuotBCHMap φ g).log = φ g.log :=
  @TauCeti.NilpotentBCHGroup.log_map k _ (𝔲 ⧸ J.ideal) (𝔳 ⧸ K.ideal)
    (LieSubmodule.Quotient.lieQuotientLieRing J.ideal)
    (ratModuleOfLieIdeal J.ideal) J.isNilpotent
    (LieSubmodule.Quotient.lieQuotientLieAlgebra J.ideal)
    (LieSubmodule.Quotient.lieQuotientLieRing K.ideal)
    (ratModuleOfLieIdeal K.ideal) K.isNilpotent
    (LieSubmodule.Quotient.lieQuotientLieAlgebra K.ideal) φ g

/-- The prounipotent group `\exp(\mathfrak u) = \varprojlim_J \mathrm{Exp}(\mathfrak u / J)` over
a field `k` of characteristic zero. -/
@[expose]
def ProunipotentExp (k : Type u) [Field k] [CharZero k] (𝔲 : Type w)
    [LieRing 𝔲] [LieAlgebra k 𝔲] [TopologicalSpace 𝔲] : Type w :=
  { g : ∀ J : OpenNilpotentIdeal k 𝔲, TauCeti.NilpotentBCHGroup (𝔲 ⧸ J.ideal) //
    ∀ (J₁ J₂ : OpenNilpotentIdeal k 𝔲) (h : J₁.ideal ≤ J₂.ideal),
      nilpotentQuotBCHMap (OpenNilpotentIdeal.transition h) (g J₁) = g J₂ }

instance instGroupProunipotentExp {k : Type u} [Field k] [CharZero k] {𝔲 : Type w}
    [LieRing 𝔲] [LieAlgebra k 𝔲] [TopologicalSpace 𝔲] : Group (ProunipotentExp k 𝔲) := by
  let _ : ∀ J : OpenNilpotentIdeal k 𝔲,
      Group (TauCeti.NilpotentBCHGroup (𝔲 ⧸ J.ideal)) :=
    fun J ↦ bchGroupOfLieIdeal J.ideal J.isNilpotent
  refine
    { one := ⟨fun _ ↦ 1, fun _ _ _ ↦ map_one _⟩,
      mul := fun a b ↦ ⟨fun J ↦ a.1 J * b.1 J, fun J₁ J₂ h ↦ by simp [a.2 J₁ J₂ h, b.2 J₁ J₂ h]⟩,
      inv := fun a ↦ ⟨fun J ↦ (a.1 J)⁻¹, fun J₁ J₂ h ↦ by simp [a.2 J₁ J₂ h]⟩,
      mul_assoc := fun a b c ↦ Subtype.ext (funext fun J ↦ mul_assoc (a.1 J) (b.1 J) (c.1 J)),
      one_mul := fun a ↦ Subtype.ext (funext fun J ↦ one_mul (a.1 J)),
      mul_one := fun a ↦ Subtype.ext (funext fun J ↦ mul_one (a.1 J)),
      inv_mul_cancel := fun a ↦ Subtype.ext (funext fun J ↦ inv_mul_cancel (a.1 J)) }

instance instTopologicalSpaceProunipotentExp {k : Type u} [Field k] [CharZero k] {𝔲 : Type w}
    [LieRing 𝔲] [LieAlgebra k 𝔲] [TopologicalSpace 𝔲] :
    TopologicalSpace (ProunipotentExp k 𝔲) :=
  @TopologicalSpace.induced _
    (∀ J : OpenNilpotentIdeal k 𝔲, TauCeti.NilpotentBCHGroup (𝔲 ⧸ J.ideal)) Subtype.val
    (@Pi.topologicalSpace _ _ (fun _ ↦ ⊥))

namespace ProunipotentExp

variable (k : Type u) [Field k] [CharZero k] (𝔲 : Type w)
  [LieRing 𝔲] [LieAlgebra k 𝔲] [TopologicalSpace 𝔲]

/-- Canonical homeomorphism `expEquiv : 𝔲 ≃ₜ ProunipotentExp k 𝔲`. -/
@[expose]
def expEquiv (h𝔲 : IsPronilpotentLieAlg k 𝔲) : 𝔲 ≃ₜ ProunipotentExp k 𝔲 := by
  let _ : ∀ J : OpenNilpotentIdeal k 𝔲,
      Group (TauCeti.NilpotentBCHGroup (𝔲 ⧸ J.ideal)) :=
    fun J ↦ bchGroupOfLieIdeal J.ideal J.isNilpotent
  let _ : ∀ J : OpenNilpotentIdeal k 𝔲,
      TopologicalSpace (TauCeti.NilpotentBCHGroup (𝔲 ⧸ J.ideal)) := fun _ ↦ ⊥
  have _ : ∀ J : OpenNilpotentIdeal k 𝔲,
      DiscreteTopology (TauCeti.NilpotentBCHGroup (𝔲 ⧸ J.ideal)) := fun _ ↦ ⟨rfl⟩
  let _ : ∀ J : OpenNilpotentIdeal k 𝔲, TopologicalSpace (𝔲 ⧸ J.ideal) := fun _ ↦ ⊥
  have _ : ∀ J : OpenNilpotentIdeal k 𝔲, DiscreteTopology (𝔲 ⧸ J.ideal) := fun _ ↦ ⟨rfl⟩
  refine h𝔲.toLimitHomeomorph.trans
    { toFun := fun x ↦ ⟨fun J ↦ TauCeti.NilpotentBCHGroup.exp (x.1 J),
        fun J₁ J₂ h ↦ congrArg TauCeti.NilpotentBCHGroup.exp (x.2 J₁ J₂ h)⟩,
      invFun := fun g ↦ ⟨fun J ↦ (g.1 J).log,
        fun J₁ J₂ h ↦ congrArg TauCeti.NilpotentBCHGroup.log (g.2 J₁ J₂ h)⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      continuous_toFun := continuous_induced_rng.mpr (continuous_pi fun J ↦
        (continuous_of_discreteTopology (f := fun y : 𝔲 ⧸ J.ideal ↦
          (⟨y⟩ : TauCeti.NilpotentBCHGroup (𝔲 ⧸ J.ideal)))).comp
          ((continuous_apply J).comp continuous_induced_dom)),
      continuous_invFun := continuous_induced_rng.mpr (continuous_pi fun J ↦
        (continuous_of_discreteTopology (f := TauCeti.NilpotentBCHGroup.log)).comp
          ((continuous_apply J).comp
            (continuous_induced_dom :
              Continuous (Subtype.val : ProunipotentExp k 𝔲 →
                ∀ J : OpenNilpotentIdeal k 𝔲, TauCeti.NilpotentBCHGroup (𝔲 ⧸ J.ideal))))) }

/-- Exponential map `exp : 𝔲 → ProunipotentExp k 𝔲`. -/
@[expose]
def exp (h𝔲 : IsPronilpotentLieAlg k 𝔲) (x : 𝔲) : ProunipotentExp k 𝔲 := expEquiv k 𝔲 h𝔲 x

/-- Logarithm map `log : ProunipotentExp k 𝔲 → 𝔲`. -/
@[expose]
def log (h𝔲 : IsPronilpotentLieAlg k 𝔲) (g : ProunipotentExp k 𝔲) : 𝔲 := (expEquiv k 𝔲 h𝔲).symm g

variable {k 𝔲}

/-- Pullback of an open nilpotent ideal along a continuous Lie homomorphism. -/
@[expose]
def pullbackIdeal {𝔳 : Type*} [LieRing 𝔳] [LieAlgebra k 𝔳] [TopologicalSpace 𝔳]
    (f : 𝔲 →ₗ⁅k⁆ 𝔳) (hf : Continuous f) (K : OpenNilpotentIdeal k 𝔳) :
    OpenNilpotentIdeal k 𝔲 where
  ideal := K.ideal.comap f
  isOpen := K.isOpen.preimage hf
  finiteDimensional := by
    have : FiniteDimensional k (𝔳 ⧸ K.ideal) := K.finiteDimensional
    refine FiniteDimensional.of_injective
      (lieIdealMapQ (K.ideal.comap f) K.ideal f le_rfl).toLinearMap ?_
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro q hq
    obtain ⟨x, rfl⟩ := LieIdeal.surjective_mkQ (K.ideal.comap f) q
    rw [LinearMap.mem_ker] at hq
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((LieIdeal.mkQ_eq_zero K.ideal).mp hq)
  isNilpotent := by
    have : LieRing.IsNilpotent (𝔳 ⧸ K.ideal) := K.isNilpotent
    refine Function.Injective.lieAlgebra_isNilpotent
      (f := lieIdealMapQ (K.ideal.comap f) K.ideal f le_rfl) fun q₁ q₂ hq ↦ ?_
    induction q₁, q₂ using Quotient.inductionOn₂' with
    | _ x₁ x₂ =>
      rw [LieSubmodule.Quotient.is_quotient_mk, LieSubmodule.Quotient.is_quotient_mk] at hq ⊢
      rw [Submodule.Quotient.eq]; change f (x₁ - x₂) ∈ K.ideal
      exact (Submodule.Quotient.mk_eq_zero K.ideal.toSubmodule).mp
        (by rw [map_sub]
            change (Submodule.Quotient.mk (f x₁ - f x₂) : 𝔳 ⧸ K.ideal.toSubmodule) = 0
            rw [Submodule.Quotient.mk_sub, sub_eq_zero]; exact hq)

/-- Functorial group homomorphism `ProunipotentExp k 𝔲 →* ProunipotentExp k 𝔳`. -/
@[expose]
def map {𝔳 : Type*} [LieRing 𝔳] [LieAlgebra k 𝔳] [TopologicalSpace 𝔳]
    (f : 𝔲 →ₗ⁅k⁆ 𝔳) (hf : Continuous f) : ProunipotentExp k 𝔲 →* ProunipotentExp k 𝔳 := by
  let _ : ∀ J : OpenNilpotentIdeal k 𝔲,
      Group (TauCeti.NilpotentBCHGroup (𝔲 ⧸ J.ideal)) :=
    fun J ↦ bchGroupOfLieIdeal J.ideal J.isNilpotent
  let _ : ∀ K : OpenNilpotentIdeal k 𝔳,
      Group (TauCeti.NilpotentBCHGroup (𝔳 ⧸ K.ideal)) :=
    fun K ↦ bchGroupOfLieIdeal K.ideal K.isNilpotent
  refine
    { toFun := fun g ↦
        ⟨fun K ↦ nilpotentQuotBCHMap
            (lieIdealMapQ (pullbackIdeal f hf K).ideal K.ideal f le_rfl)
            (g.1 (pullbackIdeal f hf K)),
          fun K₁ K₂ hK ↦ by
            have hP : (pullbackIdeal f hf K₁).ideal ≤ (pullbackIdeal f hf K₂).ideal :=
              fun _ hx ↦ hK hx
            have hcomp :
                (OpenNilpotentIdeal.transition hK).comp
                  (lieIdealMapQ (pullbackIdeal f hf K₁).ideal K₁.ideal f le_rfl) =
                (lieIdealMapQ (pullbackIdeal f hf K₂).ideal K₂.ideal f le_rfl).comp
                  (OpenNilpotentIdeal.transition hP) := by
              refine LieHom.ext fun q ↦ ?_
              induction q using Quotient.inductionOn' with
              | h x => rw [LieSubmodule.Quotient.is_quotient_mk]; rfl
            exact TauCeti.NilpotentBCHGroup.ext
              ((DFunLike.congr_fun hcomp (g.1 (pullbackIdeal f hf K₁)).log).trans
                (congrArg (lieIdealMapQ (pullbackIdeal f hf K₂).ideal K₂.ideal f le_rfl)
                  (congrArg TauCeti.NilpotentBCHGroup.log
                    (g.2 (pullbackIdeal f hf K₁) (pullbackIdeal f hf K₂) hP))))⟩,
      map_one' := Subtype.ext (funext fun K ↦ map_one _),
      map_mul' := fun _ _ ↦ Subtype.ext (funext fun K ↦ map_mul _ _ _) }

@[simp]
theorem map_apply {𝔳 : Type*} [LieRing 𝔳] [LieAlgebra k 𝔳] [TopologicalSpace 𝔳]
    (f : 𝔲 →ₗ⁅k⁆ 𝔳) (hf : Continuous f) (g : ProunipotentExp k 𝔲)
    (K : OpenNilpotentIdeal k 𝔳) :
    (map f hf g).1 K =
      nilpotentQuotBCHMap (lieIdealMapQ (pullbackIdeal f hf K).ideal K.ideal f le_rfl)
        (g.1 (pullbackIdeal f hf K)) := rfl

@[simp]
theorem map_exp {𝔳 : Type*} [LieRing 𝔳] [LieAlgebra k 𝔳] [TopologicalSpace 𝔳]
    (h𝔲 : IsPronilpotentLieAlg k 𝔲) (h𝔳 : IsPronilpotentLieAlg k 𝔳)
    (f : 𝔲 →ₗ⁅k⁆ 𝔳) (hf : Continuous f) (x : 𝔲) :
    map f hf (exp k 𝔲 h𝔲 x) = exp k 𝔳 h𝔳 (f x) := by
  refine Subtype.ext (funext fun K ↦ TauCeti.NilpotentBCHGroup.ext ?_)
  change (lieIdealMapQ (pullbackIdeal f hf K).ideal K.ideal f le_rfl)
    ((h𝔲.toLimitHomeomorph x).1 (pullbackIdeal f hf K)) =
    (h𝔳.toLimitHomeomorph (f x)).1 K
  have hx : h𝔲.toLimitHomeomorph x = toPronilpotentLimit k 𝔲 x := rfl
  have hfx : h𝔳.toLimitHomeomorph (f x) = toPronilpotentLimit k 𝔳 (f x) := rfl
  rw [hx, hfx]; rfl

theorem map_surjective {𝔳 : Type*} [LieRing 𝔳] [LieAlgebra k 𝔳] [TopologicalSpace 𝔳]
    (h𝔲 : IsPronilpotentLieAlg k 𝔲) (h𝔳 : IsPronilpotentLieAlg k 𝔳)
    (f : 𝔲 →ₗ⁅k⁆ 𝔳) (hf : Continuous f) (hsurj : Function.Surjective f) :
    Function.Surjective (map f hf) := by
  intro g; obtain ⟨x, hx⟩ := hsurj (log k 𝔳 h𝔳 g)
  refine ⟨exp k 𝔲 h𝔲 x, ?_⟩
  rw [map_exp h𝔲 h𝔳 f hf x, hx]; exact (expEquiv k 𝔳 h𝔳).apply_symm_apply g

end ProunipotentExp

private theorem linearSectionOfSurjective {k : Type u} [Field k]
    {V : Type*} [AddCommGroup V] [Module k V] [TopologicalSpace V] (hV : IsLinearlyCompact k V)
    {W : Type*} [AddCommGroup W] [Module k W] [TopologicalSpace W] (hW : IsLinearlyCompact k W)
    (q : V →ₗ[k] W) (hq : Continuous q) (hsurj : Function.Surjective q) :
    ∃ s : W →ₗ[k] V, Continuous s ∧ ∀ w : W, q (s w) = w := by
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective (ctsDualMap k q hq)
    ((Submodule.eq_bot_iff _).mpr fun φ hφ ↦
      ctsDualMap_injective_of_surjective k q hq hsurj (by simpa using hφ))
  let eV := hV.2.2.homeomorph
  let eVLin : V ≃ₗ[k] AlgDual k (CtsDual k V) :=
    { evalToBidual k V with invFun := eV.symm, left_inv := eV.left_inv, right_inv := eV.right_inv }
  let s : W →ₗ[k] V := eVLin.symm.toLinearMap.comp ((algDualMap k r).comp (evalToBidual k W))
  refine ⟨s, eV.symm.continuous.comp ((continuous_algDualMap k r).comp hW.2.2.continuous), ?_⟩
  intro w; apply hW.2.2.injective
  have h1 : evalToBidual k V (s w) = algDualMap k r (evalToBidual k W w) := eV.apply_symm_apply _
  rw [← algDualMap_ctsDualMap_evalToBidual k q hq (s w), h1]
  ext ψ; exact congrArg (evalToBidual k W w) (LinearMap.congr_fun hr ψ)

/-- **Projective lifting (Proposition 2.3, Lie algebra case).** -/
theorem CompletedFreeLie.exists_lift_of_surjective {k : Type u} [Field k]
    {E : Type v} [AddCommGroup E] [Module k E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    {𝔲 : Type w} [LieRing 𝔲] [LieAlgebra k 𝔲] [TopologicalSpace 𝔲] (h𝔲 : IsPronilpotentLieAlg k 𝔲)
    {𝔳 : Type*} [LieRing 𝔳] [LieAlgebra k 𝔳] [TopologicalSpace 𝔳] (h𝔳 : IsPronilpotentLieAlg k 𝔳)
    (q : 𝔲 →ₗ⁅k⁆ 𝔳) (hq : Continuous q) (hsurj : Function.Surjective q)
    (f : CompletedFreeLie k E →ₗ⁅k⁆ 𝔳) (hf : Continuous f) :
    ∃ fTilde : CompletedFreeLie k E →ₗ⁅k⁆ 𝔲, Continuous fTilde ∧ q.comp fTilde = f := by
  have _ : T2Space 𝔳 := h𝔳.2.2.1
  obtain ⟨s, hs_cont, hs_sec⟩ := linearSectionOfSurjective
    h𝔲.isLinearlyCompact h𝔳.isLinearlyCompact q.toLinearMap hq hsurj
  let a : E →ₗ[k] 𝔲 :=
    { toFun := fun x ↦ s (f (CompletedFreeLie.of k E x)),
      map_add' := fun x y ↦ by rw [map_add, map_add, map_add],
      map_smul' := fun c x ↦ by rw [map_smul, map_smul, map_smul, RingHom.id_apply] }
  have ha : Continuous a := hs_cont.comp (hf.comp (CompletedFreeLie.continuous_of k E))
  refine ⟨CompletedFreeLie.lift h𝔲 a ha, CompletedFreeLie.continuous_lift h𝔲 a ha, ?_⟩
  refine CompletedFreeLie.eq_of_eq_on_of k E
    (hq.comp (CompletedFreeLie.continuous_lift h𝔲 a ha)) hf fun x ↦ ?_
  rw [LieHom.comp_apply, CompletedFreeLie.lift_of]
  exact hs_sec (f (CompletedFreeLie.of k E x))

/-- **Projective lifting (Proposition 2.3, prounipotent group case).** -/
theorem ProunipotentExp.exists_lift_of_surjective {k : Type u} [Field k] [CharZero k]
    {E : Type v} [AddCommGroup E] [Module k E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    {𝔲 : Type w} [LieRing 𝔲] [LieAlgebra k 𝔲] [TopologicalSpace 𝔲] (h𝔲 : IsPronilpotentLieAlg k 𝔲)
    {𝔳 : Type*} [LieRing 𝔳] [LieAlgebra k 𝔳] [TopologicalSpace 𝔳] (h𝔳 : IsPronilpotentLieAlg k 𝔳)
    (q : 𝔲 →ₗ⁅k⁆ 𝔳) (hq : Continuous q) (hsurj : Function.Surjective q)
    (f : CompletedFreeLie k E →ₗ⁅k⁆ 𝔳) (hf : Continuous f) :
    ∃ (fTilde : CompletedFreeLie k E →ₗ⁅k⁆ 𝔲) (hfTilde : Continuous fTilde),
      (ProunipotentExp.map q hq).comp (ProunipotentExp.map fTilde hfTilde) =
        ProunipotentExp.map f hf := by
  obtain ⟨fTilde, hfTilde, hcomp⟩ :=
    CompletedFreeLie.exists_lift_of_surjective h𝔲 h𝔳 q hq hsurj f hf
  refine ⟨fTilde, hfTilde, ?_⟩
  have hideal : ∀ K : OpenNilpotentIdeal k 𝔳,
      pullbackIdeal fTilde hfTilde (pullbackIdeal q hq K) = pullbackIdeal f hf K := by
    intro K; apply OpenNilpotentIdeal.ext; ext x
    change q (fTilde x) ∈ K.ideal ↔ f x ∈ K.ideal
    rw [← LieHom.comp_apply q fTilde, hcomp]
  refine MonoidHom.ext fun g ↦ Subtype.ext (funext fun K ↦ TauCeti.NilpotentBCHGroup.ext ?_)
  rw [MonoidHom.comp_apply, ProunipotentExp.map_apply, ProunipotentExp.map_apply,
    ProunipotentExp.map_apply, log_nilpotentQuotBCHMap, log_nilpotentQuotBCHMap,
    log_nilpotentQuotBCHMap]
  have hLe : (pullbackIdeal f hf K).ideal ≤
      (pullbackIdeal fTilde hfTilde (pullbackIdeal q hq K)).ideal :=
    le_of_eq (congrArg OpenNilpotentIdeal.ideal (hideal K).symm)
  have hgCompat := congrArg TauCeti.NilpotentBCHGroup.log
    (g.2 (pullbackIdeal f hf K) (pullbackIdeal fTilde hfTilde (pullbackIdeal q hq K)) hLe)
  rw [log_nilpotentQuotBCHMap] at hgCompat
  rw [← hgCompat]
  set z : CompletedFreeLie k E ⧸ (pullbackIdeal f hf K).ideal :=
    (g.1 (pullbackIdeal f hf K)).log
  induction z using Quotient.inductionOn' with
  | h x =>
    change (LieIdeal.mkQ K.ideal) (q (fTilde x)) = (LieIdeal.mkQ K.ideal) (f x)
    exact congrArg (LieIdeal.mkQ K.ideal) (DFunLike.congr_fun hcomp x)

end ProunipotentAndProjective

section Coproducts

variable (k : Type u) [Field k]

/-- Finite indexed coproduct of `CompletedFreeLie k (S j → k)` (`[Finite ι]`) in pronilpotent
`k`-Lie algebras (Equation (1)). -/
theorem CompletedFreeLie.existsUnique_sigma {ι : Type*} [Finite ι] {S : ι → Type v}
    {𝔲 : Type w} [LieRing 𝔲] [LieAlgebra k 𝔲] [TopologicalSpace 𝔲]
    (h𝔲 : IsPronilpotentLieAlg k 𝔲) :
    let _ : TopologicalSpace k := discreteFieldTopology k
    ∃ inj : ∀ j : ι, CompletedFreeLie k (S j → k) →ₗ⁅k⁆ CompletedFreeLie k ((Σ j : ι, S j) → k),
      (∀ j : ι, Continuous (inj j)) ∧
      ∀ (f : ∀ j : ι, CompletedFreeLie k (S j → k) →ₗ⁅k⁆ 𝔲),
        (∀ j : ι, Continuous (f j)) →
        ∃! F : CompletedFreeLie k ((Σ j : ι, S j) → k) →ₗ⁅k⁆ 𝔲,
          Continuous F ∧ ∀ j : ι, F.comp (inj j) = f j := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  let _ : TopologicalSpace k := discreteFieldTopology k
  have _ : DiscreteTopology k := discreteTopology_discreteFieldTopology k
  have _ : IsTopologicalAddGroup 𝔲 := h𝔲.1; have _ : T2Space 𝔲 := h𝔲.2.2.1
  let e : ((Σ j : ι, S j) → k) ≃ₗ[k] (∀ j : ι, S j → k) :=
    { toFun := fun g j s ↦ g ⟨j, s⟩, invFun := fun h p ↦ h p.1 p.2,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun g ↦ by ext ⟨j, s⟩; rfl, right_inv := fun h ↦ by ext j s; rfl }
  have he_cont : Continuous e :=
    continuous_pi fun j ↦ continuous_pi fun s ↦ continuous_apply (⟨j, s⟩ : Σ j : ι, S j)
  have he_symm_cont : Continuous e.symm :=
    continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1)
  let singleLin (j : ι) : (S j → k) →ₗ[k] ((Σ i : ι, S i) → k) :=
    e.symm.toLinearMap.comp (LinearMap.single k (fun i : ι ↦ S i → k) j)
  have hsingle_cont (j : ι) : Continuous (singleLin j) := by
    refine he_symm_cont.comp (continuous_pi fun i ↦ ?_)
    by_cases hij : i = j
    · subst hij; simp only [LinearMap.single_apply, Pi.single_eq_same]; exact continuous_id
    · simp [LinearMap.single_apply, Pi.single_eq_of_ne hij, continuous_const]
  refine ⟨fun j ↦ CompletedFreeLie.map (singleLin j) (hsingle_cont j),
    fun j ↦ CompletedFreeLie.continuous_map (singleLin j) (hsingle_cont j), ?_⟩
  intro f hf
  let a : ((Σ j : ι, S j) → k) →ₗ[k] 𝔲 :=
    ∑ j : ι, (f j).toLinearMap.comp
      ((CompletedFreeLie.of k (S j → k)).comp ((LinearMap.proj j).comp e.toLinearMap))
  have ha : Continuous a := by
    rw [show (a : ((Σ j : ι, S j) → k) → 𝔲) =
      fun x ↦ ∑ j ∈ Finset.univ, f j (CompletedFreeLie.of k (S j → k) (e x j)) from
      funext fun x ↦ LinearMap.sum_apply Finset.univ _ x]
    refine Finset.induction_on Finset.univ continuous_const fun j s hj ih ↦ ?_
    have hstep : Continuous fun x ↦
        f j (CompletedFreeLie.of k (S j → k) (e x j)) +
          ∑ i ∈ s, f i (CompletedFreeLie.of k (S i → k) (e x i)) :=
      ((hf j).comp ((CompletedFreeLie.continuous_of k _).comp
        ((continuous_apply j).comp he_cont))).add ih
    simpa only [Finset.sum_insert hj] using hstep
  refine ⟨CompletedFreeLie.lift h𝔲 a ha, ⟨CompletedFreeLie.continuous_lift h𝔲 a ha, fun j ↦ ?_⟩, ?_⟩
  · refine CompletedFreeLie.eq_of_eq_on_of k (S j → k)
      ((CompletedFreeLie.continuous_lift h𝔲 a ha).comp
        (CompletedFreeLie.continuous_map (singleLin j) (hsingle_cont j))) (hf j) fun x ↦ ?_
    simp only [LieHom.comp_apply, CompletedFreeLie.map_of, CompletedFreeLie.lift_of]
    have hterm : ∀ i : ι, f i (CompletedFreeLie.of k (S i → k) (e (singleLin j x) i)) =
        if i = j then f j (CompletedFreeLie.of k (S j → k) x) else 0 := fun i ↦ by
      by_cases hij : i = j
      · subst hij; simp [singleLin, e]
      · have h0 : e (singleLin j x) i = 0 := by
          ext s; simp [singleLin, e, Pi.single_eq_of_ne hij]
        simp [hij, h0, map_zero]
    rw [LinearMap.sum_apply]; simp [hterm]
  · rintro F ⟨hF, hFcomp⟩
    refine CompletedFreeLie.eq_of_eq_on_of k ((Σ j : ι, S j) → k) hF
      (CompletedFreeLie.continuous_lift h𝔲 a ha) fun x ↦ ?_
    have hx : x = ∑ j : ι, singleLin j (e x j) := by
      ext ⟨i, s⟩
      rw [Finset.sum_apply]
      have hsingle : (∑ j : ι,
          (Pi.single (M := fun j : ι ↦ S j → k) j (fun s' : S j ↦ x ⟨j, s'⟩)) i s) = x ⟨i, s⟩ := by
        rw [← Finset.sum_apply, ← Finset.sum_apply, Finset.univ_sum_single]
      exact hsingle.symm
    calc
      F (CompletedFreeLie.of k _ x) =
          ∑ j : ι, (F.comp (CompletedFreeLie.map (singleLin j) (hsingle_cont j)))
            (CompletedFreeLie.of k _ (e x j)) := by
        conv_lhs => rw [hx, map_sum, map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by simp
      _ = a x := by
        rw [LinearMap.sum_apply]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hFcomp j]; rfl
      _ = CompletedFreeLie.lift h𝔲 a ha (CompletedFreeLie.of k _ x) :=
        (CompletedFreeLie.lift_of h𝔲 a ha x).symm

/-- Binary coproduct of `CompletedFreeLie k (S₁ → k)` and `CompletedFreeLie k (S₂ → k)` in
pronilpotent `k`-Lie algebras (Equation (1)). -/
theorem CompletedFreeLie.existsUnique_coprod {S₁ S₂ : Type v}
    {𝔲 : Type w} [LieRing 𝔲] [LieAlgebra k 𝔲] [TopologicalSpace 𝔲]
    (h𝔲 : IsPronilpotentLieAlg k 𝔲) :
    let _ : TopologicalSpace k := discreteFieldTopology k
    ∃ (ι₁ : CompletedFreeLie k (S₁ → k) →ₗ⁅k⁆ CompletedFreeLie k (S₁ ⊕ S₂ → k))
      (ι₂ : CompletedFreeLie k (S₂ → k) →ₗ⁅k⁆ CompletedFreeLie k (S₁ ⊕ S₂ → k)),
      Continuous ι₁ ∧ Continuous ι₂ ∧
      ∀ (f₁ : CompletedFreeLie k (S₁ → k) →ₗ⁅k⁆ 𝔲)
        (f₂ : CompletedFreeLie k (S₂ → k) →ₗ⁅k⁆ 𝔲),
        Continuous f₁ → Continuous f₂ →
        ∃! f : CompletedFreeLie k (S₁ ⊕ S₂ → k) →ₗ⁅k⁆ 𝔲,
          Continuous f ∧ f.comp ι₁ = f₁ ∧ f.comp ι₂ = f₂ := by
  let _ : TopologicalSpace k := discreteFieldTopology k
  have _ : DiscreteTopology k := discreteTopology_discreteFieldTopology k
  have _ : T2Space (CompletedFreeLie k (S₁ ⊕ S₂ → k)) :=
    (CompletedFreeLie.isPronilpotentLieAlg k _).2.2.1
  let S : Bool → Type v := fun b ↦ bif b then S₂ else S₁
  have _ : T2Space (CompletedFreeLie k ((Σ b : Bool, S b) → k)) :=
    (CompletedFreeLie.isPronilpotentLieAlg k _).2.2.1
  let eqSum : (S₁ ⊕ S₂) ≃ Σ b : Bool, S b := Equiv.sumEquivSigmaBool S₁ S₂
  let pre : ((Σ b : Bool, S b) → k) ≃ₗ[k] (S₁ ⊕ S₂ → k) :=
    { toFun := fun g ↦ g ∘ eqSum, invFun := fun h ↦ h ∘ eqSum.symm,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun g ↦ funext fun p ↦ congrArg g (eqSum.apply_symm_apply p),
      right_inv := fun h ↦ funext fun s ↦ congrArg h (eqSum.symm_apply_apply s) }
  have hpre : Continuous pre := continuous_pi fun s ↦ continuous_apply (eqSum s)
  have hpre_symm : Continuous pre.symm := continuous_pi fun p ↦ continuous_apply (eqSum.symm p)
  obtain ⟨inj, hinj_cont, huniv⟩ := CompletedFreeLie.existsUnique_sigma k (S := S) h𝔲
  let Φ : CompletedFreeLie k ((Σ b : Bool, S b) → k) →ₗ⁅k⁆ CompletedFreeLie k (S₁ ⊕ S₂ → k) :=
    CompletedFreeLie.map pre.toLinearMap hpre
  let Ψ : CompletedFreeLie k (S₁ ⊕ S₂ → k) →ₗ⁅k⁆ CompletedFreeLie k ((Σ b : Bool, S b) → k) :=
    CompletedFreeLie.map pre.symm.toLinearMap hpre_symm
  have hΨΦ : Ψ.comp Φ = LieHom.id :=
    CompletedFreeLie.eq_of_eq_on_of k _
      ((CompletedFreeLie.continuous_map _ hpre_symm).comp (CompletedFreeLie.continuous_map _ hpre))
      continuous_id fun x ↦ by simp [Φ, Ψ, pre, Function.comp_def]
  have hΦΨ : Φ.comp Ψ = LieHom.id :=
    CompletedFreeLie.eq_of_eq_on_of k _
      ((CompletedFreeLie.continuous_map _ hpre).comp (CompletedFreeLie.continuous_map _ hpre_symm))
      continuous_id fun x ↦ by simp [Φ, Ψ, pre, Function.comp_def]
  refine ⟨Φ.comp (inj false), Φ.comp (inj true),
    (CompletedFreeLie.continuous_map _ hpre).comp (hinj_cont false),
    (CompletedFreeLie.continuous_map _ hpre).comp (hinj_cont true), ?_⟩
  intro f₁ f₂ hf₁ hf₂
  obtain ⟨F, ⟨hF, hF_eq⟩, hF_uniq⟩ := huniv (Bool.rec f₁ f₂) (Bool.rec hf₁ hf₂)
  refine ⟨F.comp Ψ, ⟨hF.comp (CompletedFreeLie.continuous_map _ hpre_symm), ?_, ?_⟩, ?_⟩
  · ext x; change F (Ψ (Φ (inj false x))) = f₁ x
    rw [← LieHom.comp_apply Ψ Φ, hΨΦ, LieHom.id_apply, ← LieHom.comp_apply F (inj false),
      hF_eq false]
  · ext x; change F (Ψ (Φ (inj true x))) = f₂ x
    rw [← LieHom.comp_apply Ψ Φ, hΨΦ, LieHom.id_apply, ← LieHom.comp_apply F (inj true),
      hF_eq true]
  · rintro g ⟨hg, hg₁, hg₂⟩
    have huniq := hF_uniq (g.comp Φ)
      ⟨hg.comp (CompletedFreeLie.continuous_map _ hpre), Bool.rec hg₁ hg₂⟩
    ext x
    calc
      g x = g (LieHom.id x) := rfl
      _ = g (Φ (Ψ x)) := by rw [← hΦΨ]; rfl
      _ = (g.comp Φ) (Ψ x) := rfl
      _ = F (Ψ x) := by rw [huniq]

end Coproducts

end

end Papers.arxiv_2609_21513
