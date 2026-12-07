module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Gripaios, "Millicharged particles and
   the degree-3 Prouhet-Tarry-Escott problem", arXiv:2610.26092 (v2),
   https://arxiv.org/abs/2610.26092. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Papers.arxiv_2610_26092.OrbitVariety

import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Small-$m$ Cases ($1 \le m < 4$): Emptiness of $X_1$ and Reducibility of $X_2$ and $X_3$

This module formalizes the $m < 4$ direction of the rationality criterion (lines 265–269) of
Ben Gripaios, *Millicharged particles and the degree-3 Prouhet-Tarry-Escott problem*
(`arXiv:2610.26092v2`), under standard Lean axioms: schemes rational over `Spec K` for a field `K`
are irreducible (`irreducibleSpace_of_isRationalOver`), while $\mathbb{P}^n_K$ is integral and
rational (`isIntegral_projectiveSpace`, `isRationalOver_projectiveSpace`); $X_1$ is empty
(`isEmpty_affineOrbitScheme_one`); for $m \ge 2$, each $\sigma \in S_m$ defines a closed immersion
$\mathbb{P}^{m-2}_K \hookrightarrow X_m$ (`permComponentImmersionOver`, `permComponentImmersion`);
and for $2 \le m \le 3$, these $m!$ components cover $X_m$ and form its `irreducibleComponents`,
proving $X_2, X_3$ are reducible and $X_m$ is not rational for $1 \le m < 4$
(`not_isRationalOver_affineOrbitScheme_of_lt_four`).

## Main declarations

* `Papers.«arxiv-2610.26092».irreducibleSpace_of_isRationalOver`,
  `Papers.«arxiv-2610.26092».isIntegral_projectiveSpace`,
  `Papers.«arxiv-2610.26092».isRationalOver_projectiveSpace`
* `Papers.«arxiv-2610.26092».isEmpty_affineOrbitScheme_one`,
  `Papers.«arxiv-2610.26092».permGradedHom`, `Papers.«arxiv-2610.26092».permComponentImmersion`
* `Papers.«arxiv-2610.26092».iUnion_range_permComponentImmersion_eq_univ`,
  `Papers.«arxiv-2610.26092».irreducibleComponents_affineOrbitScheme`,
  `Papers.«arxiv-2610.26092».disjoint_range_permComponentImmersion_two`,
  `Papers.«arxiv-2610.26092».not_isRationalOver_affineOrbitScheme_of_lt_four`

## Source correspondence

* `millicharge.tex` (`arXiv:2610.26092v2`), lines 265–269.
-/

public section

universe u

namespace Papers.arxiv_2610_26092

open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace
open scoped AlgebraicGeometry

/-! ### 1. Irreducibility of rational schemes and rationality of $\mathbb{P}^n_K$ -/

section RationalityAndProjectiveSpace

/-- Every scheme `X` rational over `Spec K` for a field `K` has an irreducible underlying space. -/
theorem irreducibleSpace_of_isRationalOver {K : Type u} [Field K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of K)) [Scheme.IsRationalOver sX] : IrreducibleSpace X := by
  obtain ⟨n, f, _⟩ := Scheme.IsRationalOver.exists_birationalOver_affineSpace sX
  have : Nonempty f.target.toScheme := f.dense_target.nonempty.to_subtype
  have : IrreducibleSpace f.target.toScheme := f.target.ι.isOpenEmbedding.irreducibleSpace
  have : IrreducibleSpace f.source.toScheme := f.iso.hom.homeomorph.irreducibleSpace_iff.mpr ‹_›
  refine (irreducibleSpace_def X).mpr ?_
  rw [Set.top_eq_univ, ← f.dense_source.closure_eq,
    ← Set.image_univ.trans (congrArg SetLike.coe f.source.opensRange_ι)]
  exact ((IrreducibleSpace.isIrreducible_univ f.source.toScheme).image f.source.ι
    f.source.ι.continuous.continuousOn).closure

/-- An empty scheme over `Spec K` for a field `K` is not rational over `Spec K`. -/
theorem not_isRationalOver_of_isEmpty {K : Type u} [Field K] {X : Scheme.{u}} [IsEmpty X]
    (sX : X ⟶ Spec (.of K)) : ¬ Scheme.IsRationalOver sX := fun _ ↦
  let _ := irreducibleSpace_of_isRationalOver sX; not_isEmpty_of_nonempty X ‹_›

/-- A scheme over `Spec K` for a field `K` that is not preirreducible is not rational. -/
theorem not_isRationalOver_of_not_preirreducibleSpace {K : Type u} [Field K] {X : Scheme.{u}}
    (h : ¬ PreirreducibleSpace X) (sX : X ⟶ Spec (.of K)) : ¬ Scheme.IsRationalOver sX :=
  fun _ ↦ h (irreducibleSpace_of_isRationalOver sX).toPreirreducibleSpace

attribute [local instance] MvPolynomial.gradedAlgebra in
private theorem quotientBot_isDomain_and_not_irr_le_bot (K : Type u) [Field K] (n : ℕ) :
    let botI : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) K) := ⊥
    IsDomain (MvPolynomial (Fin (n + 1)) K ⧸ botI.toIdeal) ∧
      ¬ HomogeneousIdeal.irrelevant botI.quotientGrading ≤ ⊥ := by
  let botI : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) K) := ⊥
  let eBot := (AlgEquiv.quotientBot K (MvPolynomial (Fin (n + 1)) K)).toRingEquiv
  refine ⟨Function.Injective.isDomain eBot.toRingHom eBot.injective, fun hirr ↦ ?_⟩
  have hm := hirr (HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.one_pos
    (botI.mk_X_mem_quotientGrading 0))
  exact X_ne_zero 0 (Ideal.mem_bot.mp (Ideal.Quotient.eq_zero_iff_mem.mp
    (Ideal.mem_bot.mp (show Ideal.Quotient.mk botI.toIdeal (X 0) ∈ (⊥ : Ideal _) from hm))))

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Over a field `K`, projective `n`-space `projectiveSpace K n` is an integral scheme. -/
theorem isIntegral_projectiveSpace (K : Type u) [Field K] (n : ℕ) :
    IsIntegral (projectiveSpace K n) := by
  rw [projectiveSpace_def]; have ⟨_, hnot⟩ := quotientBot_isDomain_and_not_irr_le_bot K n
  exact Proj.isIntegral_of_isDomain _ fun hirr ↦ hnot (hirr ▸ le_rfl)

/-- Over a field `K`, `projectiveSpace K n` has an irreducible underlying space. -/
theorem irreducibleSpace_projectiveSpace (K : Type u) [Field K] (n : ℕ) :
    IrreducibleSpace (projectiveSpace K n) :=
  let _ := isIntegral_projectiveSpace K n; inferInstance

/-- Over a field `K`, projective `n`-space `projectiveSpace K n` is rational over `Spec K`. -/
theorem isRationalOver_projectiveSpace (K : Type u) [Field K] (n : ℕ) :
    Scheme.IsRationalOver (projectiveSpace K n ↘ Spec (.of K)) := by
  let ιIdx := ULift.{u} (Fin n)
  let eRing : MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial ιIdx K := renameEquiv K Equiv.ulift.symm
  let fSpec : Spec (.of (MvPolynomial ιIdx K)) ⟶ Spec (.of (MvPolynomial (Fin n) K)) :=
    Spec.map (CommRingCat.ofHom eRing.toRingHom)
  have : IsIso fSpec := ⟨Spec.map (CommRingCat.ofHom eRing.symm.toRingHom),
    by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, show eRing.toRingHom.comp eRing.symm.toRingHom
         = RingHom.id _ from RingHom.ext eRing.apply_symm_apply, CommRingCat.ofHom_id, Spec.map_id],
    by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, show eRing.symm.toRingHom.comp eRing.toRingHom
         = RingHom.id _ from RingHom.ext eRing.symm_apply_apply, CommRingCat.ofHom_id, Spec.map_id]⟩
  let sIso := AffineSpace.SpecIso ιIdx (.of K)
  let j : 𝔸(ιIdx; Spec (.of K)) ⟶ projectiveSpace K n :=
    sIso.hom ≫ fSpec ≫ (projectiveSpaceChartIsoSpec K n 0).inv ≫ projectiveSpaceChartι K n 0
  have : IsOpenImmersion j := inferInstance
  have _ : IrreducibleSpace (projectiveSpace K n) := irreducibleSpace_projectiveSpace K n
  have : IsDominant j := ⟨j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j⟩
  have hj : j ≫ (projectiveSpace K n ↘ Spec (.of K)) = (𝔸(ιIdx; Spec (.of K)) ↘ Spec (.of K)) := by
    dsimp [j, fSpec]; rw [Category.assoc, Category.assoc, Category.assoc,
      comp_over (projectiveSpaceChartι K n 0) (Spec (.of K)),
      comp_over (projectiveSpaceChartIsoSpec K n 0).inv (Spec (.of K)),
      specOverSpec_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact Eq.trans (b := sIso.hom ≫ Spec.map (CommRingCat.ofHom C))
      (congrArg (sIso.hom ≫ ·)
        (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext eRing.commutes))))
      (by dsimp [sIso]; rw [← AffineSpace.SpecIso_inv_over (.of K), Iso.hom_inv_id_assoc])
  exact ⟨ιIdx, (Scheme.Hom.birationalOver j _ _ hj).symm⟩

end RationalityAndProjectiveSpace

/-! ### 2. Case $m = 1$: emptiness and non-rationality of $X_1$ -/

section CaseOne

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Over any commutative ring `K`, $X_1$ (`m = 1`) is empty because $u_1$ and $v_1$ vanish. -/
theorem isEmpty_affineOrbitSchemeOver_one (K : Type u) [CommRing K] :
    IsEmpty (affineOrbitSchemeOver K (by decide : 1 ≤ 1)) := by
  let hm1 : 1 ≤ 1 := Nat.le_refl 1; rw [affineOrbitSchemeOver_def]; let I := affineOrbitIdeal K hm1
  have hpte (k : Fin 4) : pteForm K hm1 k ∈ I.toIdeal := by
    rw [toIdeal_affineOrbitIdeal]; exact Ideal.subset_span ⟨k, rfl⟩
  have hX (j : Fin (2 * 1 - 1 + 1)) : X j ∈ I.toIdeal := by
    fin_cases j
    · have h0 := hpte 0; rwa [pteForm_apply, pteFormPoly_zero, Fin.sum_univ_one, rename_X,
        show projCoordEquiv hm1 (uCoord 0) = 0 by
          apply Fin.ext; rw [val_projCoordEquiv, val_uCoord]; rfl] at h0
    · have h1 := hpte 1; rwa [pteForm_apply, pteFormPoly_one, Fin.sum_univ_one, rename_X,
        show projCoordEquiv hm1 (vCoord 0) = 1 by
          apply Fin.ext; rw [val_projCoordEquiv, val_vCoord]; rfl] at h1
  refine ⟨fun q ↦ ?_⟩
  have htop : (⊤ : (Proj I.quotientGrading).Opens) = ⊥ := I.iSup_basicOpen_eq_top ▸
    iSup_eq_bot.mpr fun j ↦ by
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hX j), Proj.basicOpen_zero]
  have hq : q ∈ (⊤ : (Proj I.quotientGrading).Opens) := trivial; rwa [htop] at hq

/-- The affine-orbit variety $X_1$ over $\mathbb{Q}$ is empty. -/
theorem isEmpty_affineOrbitScheme_one : IsEmpty (affineOrbitScheme (by decide : 1 ≤ 1)) :=
  isEmpty_affineOrbitSchemeOver_one ℚ

/-- The variety $X_1$ over $\mathbb{Q}$ is not rational over $\mathrm{Spec}\,\mathbb{Q}$. -/
theorem not_isRationalOver_affineOrbitScheme_one :
    ¬ Scheme.IsRationalOver (affineOrbitScheme (by decide : 1 ≤ 1) ↘ Spec (.of ℚ)) :=
  have := isEmpty_affineOrbitScheme_one; not_isRationalOver_of_isEmpty _

end CaseOne

/-! ### 3. Permutation linear forms and algebraic covering helpers -/

section PermPolynomials

/-- Zero-sum linear forms $x_0, \dots, x_{m-1}$ in `MvPolynomial (Fin (m - 2 + 1)) K`. -/
noncomputable def permXForm (K : Type*) [CommRing K] (m : ℕ) (i : Fin m) :
    MvPolynomial (Fin (m - 2 + 1)) K :=
  if hi : i.1 < m - 2 + 1 then X ⟨i.1, hi⟩ else -∑ j : Fin (m - 2 + 1), X j

private theorem permXForm_of_lt (K : Type*) [CommRing K] (m : ℕ) {i : Fin m}
    (hi : i.1 < m - 2 + 1) : permXForm K m i = X ⟨i.1, hi⟩ := by simp [permXForm, hi]
private theorem permXForm_of_not_lt (K : Type*) [CommRing K] (m : ℕ) {i : Fin m}
    (hi : ¬ i.1 < m - 2 + 1) : permXForm K m i = -∑ j : Fin (m - 2 + 1), X j := by
  simp [permXForm, hi]
private theorem isHomogeneous_sub {K β : Type*} [CommRing K] {d : ℕ} {p q : MvPolynomial β K}
    (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous d) : (p - q).IsHomogeneous d := by
  rw [sub_eq_add_neg, show -q = C (-1 : K) * q by simp]
  exact hp.add (by simpa using (isHomogeneous_C (σ := β) (-1 : K)).mul hq)
private theorem isHomogeneous_permXForm (K : Type*) [CommRing K] (m : ℕ) (i : Fin m) :
    (permXForm K m i).IsHomogeneous 1 := by
  by_cases hi : i.1 < m - 2 + 1
  · rw [permXForm_of_lt K m hi]; exact isHomogeneous_X K (⟨i.1, hi⟩ : Fin (m - 2 + 1))
  · rw [permXForm_of_not_lt K m hi, show -∑ j : Fin (m - 2 + 1), X j = (0 : MvPolynomial _ K) -
      ∑ j, X j from (zero_sub _).symm]
    exact isHomogeneous_sub (isHomogeneous_zero _ K 1)
      (IsHomogeneous.sum _ _ _ fun j _ ↦ isHomogeneous_X K j)

/-- For $m \ge 2$, the `m` linear forms `permXForm K m i` sum to zero. -/
theorem sum_permXForm (K : Type*) [CommRing K] {m : ℕ} (hm2 : 2 ≤ m) :
    ∑ i : Fin m, permXForm K m i = 0 := by
  let e : Fin ((m - 2 + 1) + 1) ≃ Fin m := finCongr (by omega)
  rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc,
    show ∑ j : Fin (m - 2 + 1), permXForm K m (e j.castSucc) = ∑ j, X j from
      Finset.sum_congr rfl fun j _ ↦ by
        rw [permXForm_of_lt K m (show (e j.castSucc).1 < m - 2 + 1 from j.isLt)]; congr 1,
    permXForm_of_not_lt K m (show ¬ (e (Fin.last _)).1 < m - 2 + 1 by simp [e]), add_neg_cancel]

private theorem permXForm_injective (K : Type*) [Field K] [CharZero K] {m : ℕ} (hm2 : 2 ≤ m) :
    Function.Injective (permXForm K m) := fun i₁ i₂ h ↦ by
  have hev (i : Fin m) : aeval (fun _ ↦ (1 : K)) (permXForm K m i) =
      if i.1 < m - 2 + 1 then 1 else -((m - 2 + 1 : ℕ) : K) := by
    split_ifs with hi
    · rw [permXForm_of_lt K m hi, aeval_X]
    · rw [permXForm_of_not_lt K m hi, map_neg, map_sum]; simp
  have h1 := (hev i₁).symm.trans ((congrArg (aeval fun _ ↦ (1 : K)) h).trans (hev i₂))
  have hne : (1 : K) ≠ -((m - 2 + 1 : ℕ) : K) := fun heq ↦
    (Nat.cast_ne_zero (R := K)).mpr (by omega : m - 2 + 1 + 1 ≠ 0)
      (by rw [Nat.cast_add, Nat.cast_one, add_comm]; exact eq_neg_iff_add_eq_zero.mp heq)
  by_cases hi₁ : i₁.1 < m - 2 + 1 <;> by_cases hi₂ : i₂.1 < m - 2 + 1
  · rw [permXForm_of_lt K m hi₁, permXForm_of_lt K m hi₂] at h; by_contra hne_i
    have h01 := congrArg (aeval (Pi.single (⟨i₁.1, hi₁⟩ : Fin (m - 2 + 1)) (1 : K))) h
    simp [Pi.single_eq_of_ne (fun he : (⟨i₂.1, hi₂⟩ : Fin _) = ⟨i₁.1, hi₁⟩ ↦
      hne_i (Fin.ext (congrArg Fin.val he).symm))] at h01
  · simp only [hi₁, hi₂, ↓reduceIte] at h1; exact False.elim (hne h1)
  · simp only [hi₁, hi₂, ↓reduceIte] at h1; exact False.elim (hne h1.symm)
  · exact Fin.ext (by omega)

/-- Half-sum linear forms $u_i = \frac{1}{2}(x_i + x_{\sigma(i)})$ on $\mathbb{P}^{m-2}_K$. -/
noncomputable def permUForm (K : Type*) [Field K] (m : ℕ) (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    MvPolynomial (Fin (m - 2 + 1)) K := C (2⁻¹ : K) * (permXForm K m i + permXForm K m (σ i))

/-- Half-difference forms $v_i = \frac{1}{2}(x_i - x_{\sigma(i)})$ on $\mathbb{P}^{m-2}_K$. -/
noncomputable def permVForm (K : Type*) [Field K] (m : ℕ) (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    MvPolynomial (Fin (m - 2 + 1)) K := C (2⁻¹ : K) * (permXForm K m i - permXForm K m (σ i))

private theorem C_inv_two_add (K β : Type*) [Field K] [CharZero K] :
    (C (2⁻¹ : K) : MvPolynomial β K) + C 2⁻¹ = 1 := by
  rw [← map_add, show (2⁻¹ : K) + 2⁻¹ = 1 by norm_num, map_one]
private theorem permUForm_add_permVForm (K : Type*) [Field K] [CharZero K] (m : ℕ)
    (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    permUForm K m σ i + permVForm K m σ i = permXForm K m i := by
  rw [show permUForm K m σ i + permVForm K m σ i = (C (2⁻¹ : K) + C 2⁻¹) * permXForm K m i by
    dsimp [permUForm, permVForm]; ring, C_inv_two_add, one_mul]
private theorem permUForm_sub_permVForm (K : Type*) [Field K] [CharZero K] (m : ℕ)
    (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    permUForm K m σ i - permVForm K m σ i = permXForm K m (σ i) := by
  rw [show permUForm K m σ i - permVForm K m σ i = (C (2⁻¹ : K) + C 2⁻¹) * permXForm K m (σ i) by
    dsimp [permUForm, permVForm]; ring, C_inv_two_add, one_mul]

/-- For $m \ge 2$, `(permUForm K m σ, permVForm K m σ)` satisfies `IsPTEUV`. -/
theorem isPTEUV_permUVForm (K : Type*) [Field K] {m : ℕ} (hm2 : 2 ≤ m)
    (σ : Equiv.Perm (Fin m)) : IsPTEUV (permUForm K m σ) (permVForm K m σ) := by
  set x := permXForm K m; set c : MvPolynomial (Fin (m - 2 + 1)) K := C (2⁻¹ : K)
  have hx1 : ∑ i : Fin m, x i = 0 := sum_permXForm K hm2
  have hy1 : ∑ i : Fin m, x (σ i) = 0 := (Equiv.sum_comp σ x).trans hx1
  refine isPTEUV_iff.mpr ⟨by dsimp only [permUForm, c, x]; rw [← Finset.mul_sum,
      Finset.sum_add_distrib, hx1, hy1, add_zero, mul_zero],
    by dsimp only [permVForm, c, x]; rw [← Finset.mul_sum, Finset.sum_sub_distrib, hx1, hy1,
      sub_self, mul_zero],
    by rw [show ∑ i, permUForm K m σ i * permVForm K m σ i = ∑ i, c ^ 2 * (x i ^ 2 - x (σ i) ^ 2)
        from Finset.sum_congr rfl fun i _ ↦ by dsimp [permUForm, permVForm, c, x]; ring,
        ← Finset.mul_sum, Finset.sum_sub_distrib, (Equiv.sum_comp σ fun i ↦ x i ^ 2).symm,
        sub_self, mul_zero],
    by rw [show ∑ i, (3 * permUForm K m σ i ^ 2 * permVForm K m σ i + permVForm K m σ i ^ 3) =
        ∑ i, 4 * c ^ 3 * (x i ^ 3 - x (σ i) ^ 3) from
        Finset.sum_congr rfl fun i _ ↦ by dsimp [permUForm, permVForm, c, x]; ring,
        ← Finset.mul_sum, Finset.sum_sub_distrib, (Equiv.sum_comp σ fun i ↦ x i ^ 3).symm,
        sub_self, mul_zero]⟩

private noncomputable def permPolyAlgHom (K : Type*) [Field K] {m : ℕ} (hm2 : 2 ≤ m)
    (σ : Equiv.Perm (Fin m)) :
    MvPolynomial (Fin (2 * m - 1 + 1)) K →ₐ[K] MvPolynomial (Fin (m - 2 + 1)) K :=
  aeval fun k ↦
    joinUV (permUForm K m σ) (permVForm K m σ) ((projCoordEquiv (Nat.one_le_of_lt hm2)).symm k)
private theorem permPolyAlgHom_u (K : Type*) [Field K] {m : ℕ} (hm2 : 2 ≤ m)
    (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    permPolyAlgHom K hm2 σ (X (projCoordEquiv (Nat.one_le_of_lt hm2) (uCoord i))) =
      permUForm K m σ i := by simp [permPolyAlgHom]
private theorem permPolyAlgHom_v (K : Type*) [Field K] {m : ℕ} (hm2 : 2 ≤ m)
    (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    permPolyAlgHom K hm2 σ (X (projCoordEquiv (Nat.one_le_of_lt hm2) (vCoord i))) =
      permVForm K m σ i := by simp [permPolyAlgHom]
private noncomputable def permSectionPoly (K : Type*) [CommRing K] {m : ℕ} (hm2 : 2 ≤ m) :
    MvPolynomial (Fin (m - 2 + 1)) K →ₐ[K] MvPolynomial (Fin (2 * m - 1 + 1)) K :=
  aeval fun j ↦ X (projCoordEquiv (Nat.one_le_of_lt hm2) (uCoord ⟨j.1, by omega⟩)) +
    X (projCoordEquiv (Nat.one_le_of_lt hm2) (vCoord ⟨j.1, by omega⟩))
private theorem permPolyAlgHom_comp_permSectionPoly (K : Type*) [Field K] [CharZero K] {m : ℕ}
    (hm2 : 2 ≤ m) (σ : Equiv.Perm (Fin m)) :
    (permPolyAlgHom K hm2 σ).comp (permSectionPoly K hm2) = AlgHom.id K _ :=
  algHom_ext fun j ↦ by
    simp only [AlgHom.comp_apply, AlgHom.id_apply, permSectionPoly, aeval_X, map_add,
      permPolyAlgHom_u, permPolyAlgHom_v, permUForm_add_permVForm]
    exact permXForm_of_lt K m (show (⟨j.1, by omega⟩ : Fin m).1 < m - 2 + 1 from j.isLt)
private theorem aeval_isHomogeneous_of_linear {K β : Type*} [CommRing K] {N d : ℕ}
    {f : Fin N → MvPolynomial β K} (hf : ∀ a, (f a).IsHomogeneous 1)
    {p : MvPolynomial (Fin N) K} (hp : p.IsHomogeneous d) : (aeval f p).IsHomogeneous d := by
  rw [hp.aeval_eq_sum_finsuppAntidiag f]; refine IsHomogeneous.sum _ _ _ fun l hl ↦ ?_
  have hprod (s : Finset (Fin N)) : (∏ a ∈ s, f a ^ l a).IsHomogeneous (∑ a ∈ s, l a) := by
    induction s using Finset.induction_on with
    | empty => simpa using isHomogeneous_one β K
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (by simpa using (hf a).pow (l a) : (f a ^ l a).IsHomogeneous (l a)).mul ih
  simpa [(Finset.mem_finsuppAntidiag.mp hl).1] using
    (isHomogeneous_C (σ := β) (p.coeff l)).mul (hprod Finset.univ)
private theorem exists_perm_ringHom_agree {K R : Type*} [Field K] [CharZero K] [CommRing R]
    [IsDomain R] {m : ℕ} (hm2 : 2 ≤ m) (hm3 : m ≤ 3)
    (π : MvPolynomial (Fin (2 * m - 1 + 1)) K →+* R)
    (hpte : ∀ j : Fin 4, π (pteForm K (Nat.one_le_of_lt hm2) j) = 0) :
    ∃ σ : Equiv.Perm (Fin m),
      π.comp ((permSectionPoly K hm2).comp (permPolyAlgHom K hm2 σ)).toRingHom = π := by
  let hm := Nat.one_le_of_lt hm2; let ι := algebraMap R (FractionRing R); let πL := ι.comp π
  have hι : Function.Injective ι := IsFractionRing.injective R (FractionRing R)
  have : CharZero (FractionRing R) := ⟨fun {a b} hab ↦ Nat.cast_injective (R := K)
    ((πL.comp C).injective (by rw [map_natCast, map_natCast]; exact hab))⟩
  let uR (i : Fin m) := π (X (projCoordEquiv hm (uCoord i)))
  let vR (i : Fin m) := π (X (projCoordEquiv hm (vCoord i)))
  let uL (i : Fin m) := ι (uR i); let vL (i : Fin m) := ι (vR i)
  have hpteL (j : Fin 4) : πL (pteForm K hm j) = 0 := by
    change ι (π (pteForm K hm j)) = 0; rw [hpte j, map_zero]
  have huvL : IsPTEUV uL vL := isPTEUV_iff.mpr
    ⟨by simpa [pteForm_apply, pteFormPoly_zero, uL, uR, πL] using hpteL 0,
     by simpa [pteForm_apply, pteFormPoly_one, vL, vR, πL] using hpteL 1,
     by simpa [pteForm_apply, pteFormPoly_two, uL, vL, uR, vR, πL] using hpteL 2, by
       have h3 := hpteL 3
       simp only [pteForm_apply, pteFormPoly_three, map_sum, map_add, map_mul, map_pow, rename_X,
         rename_C, πL, RingHom.comp_apply] at h3
       simpa only [show ι (π (C 3)) = 3 from map_ofNat ((ι.comp π).comp C) 3, uL, vL, uR, vR]
         using h3⟩
  obtain ⟨hpte3, hsumxL⟩ := isPTEUV_iff_isDegreeThreePTE_fromUV.mp huvL
  rw [isDegreeThreePTE_def] at hpte3; obtain ⟨σ, hσL⟩ := exists_perm_of_isPTE_of_le hm3 hpte3
  let xR (i : Fin m) := uR i + vR i
  have hsumxR : ∑ i : Fin m, xR i = 0 := hι <| by
    rw [map_sum, show (∑ i, ι (xR i)) = ∑ i, fromUVX uL vL i from
      Finset.sum_congr rfl fun i _ ↦ by rw [map_add, fromUVX_apply], hsumxL, map_zero]
  have hyxR (i : Fin m) : uR i - vR i = xR (σ i) := hι <| by
    rw [map_sub, map_add]
    exact (fromUVY_apply uL vL i).symm.trans ((congrFun hσL i).trans (fromUVX_apply uL vL (σ i)))
  have hsec_x (i : Fin m) : π (permSectionPoly K hm2 (permXForm K m i)) = xR i := by
    have hj (j : Fin (m - 2 + 1)) : π (permSectionPoly K hm2 (X j)) = xR ⟨j.1, by omega⟩ := by
      simp only [permSectionPoly, aeval_X, map_add, xR, uR, vR]
    by_cases hi : i.1 < m - 2 + 1
    · rw [permXForm_of_lt K m hi, hj ⟨i.1, hi⟩]
    · rw [permXForm_of_not_lt K m hi, map_neg, map_neg, map_sum, map_sum]
      let e : Fin ((m - 2 + 1) + 1) ≃ Fin m := finCongr (by omega)
      have hse : ∑ r, xR (e r) = 0 := (Equiv.sum_comp e xR).trans hsumxR
      rw [Fin.sum_univ_castSucc, show e (Fin.last (m - 2 + 1)) = i by ext; dsimp [e]; omega] at hse
      rw [show ∑ j, π (permSectionPoly K hm2 (X j)) = ∑ j, xR (e j.castSucc) from
        Finset.sum_congr rfl fun j _ ↦ by rw [hj j]; congr 1]
      exact neg_eq_iff_add_eq_zero.mpr hse
  let c := π (C (2⁻¹ : K))
  have hc_sec : π (permSectionPoly K hm2 (C (2⁻¹ : K))) = c := by simp [permSectionPoly, c]
  have hc2 : c + c = 1 := by dsimp [c]; rw [← map_add, C_inv_two_add, map_one]
  refine ⟨σ, ringHom_ext (fun r ↦ by simp [permSectionPoly, permPolyAlgHom]) fun k ↦ ?_⟩
  obtain ⟨k', rfl⟩ := (projCoordEquiv hm).surjective k
  by_cases hk : k'.1 < m
  · rw [show k' = uCoord ⟨k'.1, hk⟩ from Fin.ext (val_uCoord ⟨k'.1, hk⟩).symm]
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply,
      permPolyAlgHom_u, permUForm, map_mul, map_add, hc_sec, hsec_x]
    calc c * (xR ⟨k'.1, hk⟩ + xR (σ ⟨k'.1, hk⟩)) = (c + c) * uR ⟨k'.1, hk⟩ := by
          rw [← hyxR]; dsimp [xR]; ring
      _ = uR ⟨k'.1, hk⟩ := by rw [hc2, one_mul]
  · set i : Fin m := ⟨k'.1 - m, by omega⟩
    rw [show k' = vCoord i from Fin.ext (by rw [val_vCoord]; dsimp [i]; omega)]
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply,
      permPolyAlgHom_v, permVForm, map_mul, map_sub, hc_sec, hsec_x]
    calc c * (xR i - xR (σ i)) = (c + c) * vR i := by rw [← hyxR]; dsimp [xR]; ring
      _ = vR i := by rw [hc2, one_mul]

end PermPolynomials

/-! ### 4. Permutation closed immersions, covering, and non-rationality for $1 \le m < 4$ -/

section GradedProj

attribute [local instance] MvPolynomial.gradedAlgebra
local notation3 "botHomIdeal" K:arg n:arg =>
  (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K))
local notation3 "orbitIdeal" K:arg hm2:arg => affineOrbitIdeal K (Nat.one_le_of_lt hm2)
local notation3 "orbitScheme" K:arg hm2:arg => affineOrbitSchemeOver K (Nat.one_le_of_lt hm2)

private noncomputable def mkLinearQuotientGradedHom {K : Type u} [CommRing K] {N M : ℕ}
    (I : HomogeneousIdeal (homogeneousSubmodule (Fin N) K))
    (J : HomogeneousIdeal (homogeneousSubmodule (Fin M) K))
    (f : Fin N → MvPolynomial (Fin M) K) (hf : ∀ a, (f a).IsHomogeneous 1)
    (hker : I.toIdeal ≤ RingHom.ker (aeval f).toRingHom) :
    I.quotientGrading →+*ᵍ J.quotientGrading where
  toRingHom := Ideal.Quotient.lift I.toIdeal
    ((Ideal.Quotient.mk J.toIdeal).comp (aeval f).toRingHom) fun p hp ↦ by
      have h0 : aeval f p = 0 := RingHom.mem_ker.mp (hker hp)
      change Ideal.Quotient.mk J.toIdeal (aeval f p) = 0; rw [h0, map_zero]
  map_mem {d x} hx := by
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ J.toIdeal ((mem_homogeneousSubmodule d _).mpr
      (aeval_isHomogeneous_of_linear hf ((mem_homogeneousSubmodule d p).mp hp)))

/-- Graded ring homomorphism from the coordinate ring of $X_m$ to that of $\mathbb{P}^{m-2}_K$. -/
noncomputable def permGradedHom (K : Type u) [Field K] {m : ℕ} (hm2 : 2 ≤ m)
    (σ : Equiv.Perm (Fin m)) :
    (orbitIdeal K hm2).quotientGrading →+*ᵍ (botHomIdeal K (m - 2)).quotientGrading :=
  mkLinearQuotientGradedHom (orbitIdeal K hm2) (botHomIdeal K (m - 2))
    (fun k ↦ joinUV (permUForm K m σ) (permVForm K m σ)
      ((projCoordEquiv (Nat.one_le_of_lt hm2)).symm k))
    (fun k ↦ by
      set idx := (projCoordEquiv (Nat.one_le_of_lt hm2)).symm k
      rw [joinUV_def]; dsimp only; split_ifs with hk
      · simpa [permUForm] using (isHomogeneous_C (σ := _) (2⁻¹ : K)).mul
          ((isHomogeneous_permXForm K m ⟨idx.1, hk⟩).add
            (isHomogeneous_permXForm K m (σ ⟨idx.1, hk⟩)))
      · simpa [permVForm] using (isHomogeneous_C (σ := _) (2⁻¹ : K)).mul
          (isHomogeneous_sub (isHomogeneous_permXForm K m ⟨idx.1 - m, by omega⟩)
            (isHomogeneous_permXForm K m (σ ⟨idx.1 - m, by omega⟩))))
    (by
      let hm := Nat.one_le_of_lt hm2; rw [toIdeal_affineOrbitIdeal, Ideal.span_le,
        Set.range_subset_iff]
      obtain ⟨hu, hv, huv, hc⟩ := isPTEUV_iff.mp (isPTEUV_permUVForm K hm2 σ); intro j
      rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        pteForm_apply, aeval_rename,
        show (fun k ↦ joinUV (permUForm K m σ) (permVForm K m σ) ((projCoordEquiv hm).symm k)) ∘
            projCoordEquiv hm = joinUV (permUForm K m σ) (permVForm K m σ) by ext k; simp]
      fin_cases j
      · simpa [pteFormPoly_zero] using hu
      · simpa [pteFormPoly_one] using hv
      · simpa [pteFormPoly_two] using huv
      · simp only [Fin.reduceFinMk, pteFormPoly_three, map_sum, map_add, map_mul, map_pow,
          aeval_X, map_ofNat, joinUV_uCoord, joinUV_vCoord]; exact hc)

private theorem permGradedHom_mk (K : Type u) [Field K] {m : ℕ} (hm2 : 2 ≤ m)
    (σ : Equiv.Perm (Fin m)) (p : MvPolynomial (Fin (2 * m - 1 + 1)) K) :
    permGradedHom K hm2 σ (Ideal.Quotient.mk (orbitIdeal K hm2).toIdeal p) =
      Ideal.Quotient.mk (botHomIdeal K (m - 2)).toIdeal (permPolyAlgHom K hm2 σ p) := rfl

/-- Image of the $i$-th $u$-coordinate generator under `permGradedHom`. -/
theorem permGradedHom_mk_X_uCoord (K : Type u) [Field K] {m : ℕ} (hm2 : 2 ≤ m)
    (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    permGradedHom K hm2 σ (Ideal.Quotient.mk (orbitIdeal K hm2).toIdeal
      (X (projCoordEquiv (Nat.one_le_of_lt hm2) (uCoord i)))) =
      Ideal.Quotient.mk (botHomIdeal K (m - 2)).toIdeal (permUForm K m σ i) := by
  rw [permGradedHom_mk, permPolyAlgHom_u]

/-- Image of the $i$-th $v$-coordinate generator under `permGradedHom`. -/
theorem permGradedHom_mk_X_vCoord (K : Type u) [Field K] {m : ℕ} (hm2 : 2 ≤ m)
    (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    permGradedHom K hm2 σ (Ideal.Quotient.mk (orbitIdeal K hm2).toIdeal
      (X (projCoordEquiv (Nat.one_le_of_lt hm2) (vCoord i)))) =
      Ideal.Quotient.mk (botHomIdeal K (m - 2)).toIdeal (permVForm K m σ i) := by
  rw [permGradedHom_mk, permPolyAlgHom_v]

private noncomputable def permSectionGradedHom (K : Type u) [CommRing K] {m : ℕ} (hm2 : 2 ≤ m) :
    (botHomIdeal K (m - 2)).quotientGrading →+*ᵍ (orbitIdeal K hm2).quotientGrading :=
  mkLinearQuotientGradedHom (botHomIdeal K (m - 2)) (orbitIdeal K hm2)
    (fun j ↦ X (projCoordEquiv (Nat.one_le_of_lt hm2) (uCoord ⟨j.1, by omega⟩)) +
      X (projCoordEquiv (Nat.one_le_of_lt hm2) (vCoord ⟨j.1, by omega⟩)))
    (fun _ ↦ (isHomogeneous_X K _).add (isHomogeneous_X K _)) bot_le
private theorem permSectionGradedHom_mk (K : Type u) [CommRing K] {m : ℕ} (hm2 : 2 ≤ m)
    (p : MvPolynomial (Fin (m - 2 + 1)) K) :
    permSectionGradedHom K hm2 (Ideal.Quotient.mk (botHomIdeal K (m - 2)).toIdeal p) =
      Ideal.Quotient.mk (orbitIdeal K hm2).toIdeal (permSectionPoly K hm2 p) := rfl
private noncomputable def projGenericPoint (K : Type u) [Field K] (n : ℕ) : projectiveSpace K n :=
  have ⟨_, hnot⟩ := quotientBot_isDomain_and_not_irr_le_bot K n
  (⟨⊥, Ideal.isPrime_bot, hnot⟩ : ProjectiveSpectrum (botHomIdeal K n).quotientGrading)

section OverCharZeroField

variable (K : Type u) [Field K] [CharZero K] {m : ℕ} (hm2 : 2 ≤ m)

/-- Over any characteristic-zero field `K`, `permGradedHom K hm2 σ` is surjective. -/
theorem permGradedHom_surjective (σ : Equiv.Perm (Fin m)) :
    Function.Surjective (permGradedHom K hm2 σ) := fun y ↦ by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨permSectionGradedHom K hm2 (Ideal.Quotient.mk (botHomIdeal K (m - 2)).toIdeal p), ?_⟩
  rw [permSectionGradedHom_mk, permGradedHom_mk]
  exact congrArg _ (DFunLike.congr_fun (permPolyAlgHom_comp_permSectionPoly K hm2 σ) p)

private noncomputable abbrev permProjImmersionOver (σ : Equiv.Perm (Fin m)) :
    projectiveSpace K (m - 2) ⟶ Proj (orbitIdeal K hm2).quotientGrading :=
  Proj.map (permGradedHom K hm2 σ)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (permGradedHom_surjective K hm2 σ))

/-- Closed immersion $\mathbb{P}^{m-2}_K \hookrightarrow X_m$ cut out by $y = x \circ \sigma$. -/
noncomputable def permComponentImmersionOver (σ : Equiv.Perm (Fin m)) :
    projectiveSpace K (m - 2) ⟶ orbitScheme K hm2 :=
  permProjImmersionOver K hm2 σ ≫ eqToHom (affineOrbitSchemeOver_def K (Nat.one_le_of_lt hm2)).symm

/-- `permComponentImmersionOver K hm2 σ` is a closed immersion. -/
instance instIsClosedImmersionPermComponentImmersionOver (σ : Equiv.Perm (Fin m)) :
    IsClosedImmersion (permComponentImmersionOver K hm2 σ) := by
  have : IsClosedImmersion (permProjImmersionOver K hm2 σ) :=
    Proj.isClosedImmersion_map (permGradedHom K hm2 σ) _ (permGradedHom_surjective K hm2 σ)
  rw [permComponentImmersionOver]; infer_instance

private theorem isIrreducible_range_permComponentImmersionOver (σ : Equiv.Perm (Fin m)) :
    IsIrreducible (Set.range (permComponentImmersionOver K hm2 σ)) := by
  have _ : IrreducibleSpace (projectiveSpace K (m - 2)) :=
    irreducibleSpace_projectiveSpace K (m - 2)
  rw [← Set.image_univ]
  exact (IrreducibleSpace.isIrreducible_univ (projectiveSpace K (m - 2))).image _
    (permComponentImmersionOver K hm2 σ).continuous.continuousOn
private theorem mem_range_permComponentImmersionOver_iff (σ : Equiv.Perm (Fin m))
    (q : orbitScheme K hm2) :
    q ∈ Set.range (permComponentImmersionOver K hm2 σ) ↔
      eqToHom (affineOrbitSchemeOver_def K (Nat.one_le_of_lt hm2)) q ∈
        Set.range (permProjImmersionOver K hm2 σ) := by
  have key : ∀ (Y : Scheme.{u}) (hY : Y = Proj (orbitIdeal K hm2).quotientGrading) (y : Y),
      y ∈ Set.range (permProjImmersionOver K hm2 σ ≫ eqToHom hY.symm) ↔
        eqToHom hY y ∈ Set.range (permProjImmersionOver K hm2 σ) := by rintro _ rfl y; simp
  exact key _ (affineOrbitSchemeOver_def K (Nat.one_le_of_lt hm2)) q
private theorem iUnion_range_permProjImmersionOver_eq_univ (hm3 : m ≤ 3) :
    (⋃ σ : Equiv.Perm (Fin m), Set.range (permProjImmersionOver K hm2 σ)) = Set.univ := by
  let hm := Nat.one_le_of_lt hm2; let I := orbitIdeal K hm2
  ext q; simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
  let qProj : ProjectiveSpectrum I.quotientGrading := q
  have : IsDomain ((MvPolynomial (Fin (2 * m - 1 + 1)) K ⧸ I.toIdeal) ⧸
    qProj.asHomogeneousIdeal.toIdeal) := Ideal.Quotient.isDomain qProj.asHomogeneousIdeal.toIdeal
  let π := (Ideal.Quotient.mk qProj.asHomogeneousIdeal.toIdeal).comp (Ideal.Quotient.mk I.toIdeal)
  obtain ⟨σ, hπ_agree⟩ := exists_perm_ringHom_agree hm2 hm3 π fun j ↦ by
    have hmem : pteForm K hm j ∈ I.toIdeal := by
      rw [toIdeal_affineOrbitIdeal]; exact Ideal.subset_span ⟨j, rfl⟩
    change Ideal.Quotient.mk _ (Ideal.Quotient.mk I.toIdeal (pteForm K hm j)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
  let qIdeal := qProj.asHomogeneousIdeal.comap (permSectionGradedHom K hm2)
  have hcomap_eq : qIdeal.comap (permGradedHom K hm2 σ) = qProj.asHomogeneousIdeal := by
    ext z; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    change permSectionGradedHom K hm2 (permGradedHom K hm2 σ (Ideal.Quotient.mk I.toIdeal p)) ∈
        qProj.asHomogeneousIdeal.toIdeal ↔ Ideal.Quotient.mk I.toIdeal p ∈ _
    rw [permGradedHom_mk, permSectionGradedHom_mk, ← Ideal.Quotient.eq_zero_iff_mem,
      ← Ideal.Quotient.eq_zero_iff_mem]
    exact Eq.congr_left (RingHom.congr_fun hπ_agree p)
  have hnot_irr : ¬ HomogeneousIdeal.irrelevant (botHomIdeal K (m - 2)).quotientGrading ≤ qIdeal :=
    fun hirr ↦ qProj.not_irrelevant_le ((HomogeneousIdeal.irrelevant_le _).mpr fun d hd z hz ↦ by
      have hz_mem : z ∈ qIdeal.comap (permGradedHom K hm2 σ) :=
        hirr (HomogeneousIdeal.mem_irrelevant_of_mem _ hd ((permGradedHom K hm2 σ).map_mem hz))
      rwa [hcomap_eq] at hz_mem)
  exact ⟨σ, ⟨qIdeal, qProj.isPrime.comap _, hnot_irr⟩, ProjectiveSpectrum.ext hcomap_eq⟩

/-- **Covering theorem for $2 \le m \le 3$**: over any characteristic-zero field `K`, the union of
the $m!$ permutation components `Set.range (permComponentImmersionOver K hm2 σ)` equals $X_m$. -/
theorem iUnion_range_permComponentImmersionOver_eq_univ (hm3 : m ≤ 3) :
    (⋃ σ : Equiv.Perm (Fin m), Set.range (permComponentImmersionOver K hm2 σ)) = Set.univ := by
  ext q; simp only [Set.mem_iUnion, mem_range_permComponentImmersionOver_iff, Set.mem_univ,
    iff_true]
  exact Set.mem_iUnion.mp ((iUnion_range_permProjImmersionOver_eq_univ K hm2 hm3).ge ⟨⟩)

private theorem range_permComponentImmersionOver_subset_iff {σ τ : Equiv.Perm (Fin m)} :
    Set.range (permComponentImmersionOver K hm2 σ) ⊆
      Set.range (permComponentImmersionOver K hm2 τ) ↔ σ = τ := by
  refine ⟨fun hsub ↦ ?_, fun h ↦ h ▸ Set.Subset.rfl⟩; let hm := Nat.one_le_of_lt hm2
  have hproj_sub : Set.range (permProjImmersionOver K hm2 σ) ⊆
      Set.range (permProjImmersionOver K hm2 τ) := by
    have key : ∀ (Y : Scheme.{u}) (hY : Y = Proj (orbitIdeal K hm2).quotientGrading),
        Set.range (permProjImmersionOver K hm2 σ ≫ eqToHom hY.symm) ⊆
          Set.range (permProjImmersionOver K hm2 τ ≫ eqToHom hY.symm) →
        Set.range (permProjImmersionOver K hm2 σ) ⊆ Set.range (permProjImmersionOver K hm2 τ) := by
      rintro _ rfl h; simpa only [eqToHom_refl, Category.comp_id] using h
    exact key _ (affineOrbitSchemeOver_def K hm) hsub
  obtain ⟨q', hq'⟩ := hproj_sub ⟨projGenericPoint K (m - 2), rfl⟩
  ext i; suffices hval : σ i = τ i from congrArg Fin.val hval
  apply permXForm_injective K hm2
  let relPoly := (X (projCoordEquiv hm (uCoord i)) - X (projCoordEquiv hm (vCoord i))) -
    permSectionPoly K hm2 (permXForm K m (τ i))
  have heval (ρ : Equiv.Perm (Fin m)) :
      permPolyAlgHom K hm2 ρ relPoly = permXForm K m (ρ i) - permXForm K m (τ i) := by
    have hsec := DFunLike.congr_fun (permPolyAlgHom_comp_permSectionPoly K hm2 ρ)
      (permXForm K m (τ i))
    rw [AlgHom.comp_apply, AlgHom.id_apply] at hsec
    simp only [relPoly, map_sub, permPolyAlgHom_u, permPolyAlgHom_v, permUForm_sub_permVForm, hsec]
  have hmem_σ : Ideal.Quotient.mk (orbitIdeal K hm2).toIdeal relPoly ∈
      (permProjImmersionOver K hm2 σ (projGenericPoint K (m - 2))).asHomogeneousIdeal := by
    rw [← hq']; change permGradedHom K hm2 τ (Ideal.Quotient.mk _ relPoly) ∈ q'.asHomogeneousIdeal
    rw [permGradedHom_mk, heval τ, sub_self, map_zero]; exact zero_mem _
  change permGradedHom K hm2 σ (Ideal.Quotient.mk _ relPoly) ∈
    (⊥ : HomogeneousIdeal (botHomIdeal K (m - 2)).quotientGrading) at hmem_σ
  rw [permGradedHom_mk, heval σ] at hmem_σ
  exact sub_eq_zero.mp (Ideal.mem_bot.mp (Ideal.Quotient.eq_zero_iff_mem.mp
    (Ideal.mem_bot.mp (show Ideal.Quotient.mk _ _ ∈ (⊥ : Ideal _) from hmem_σ))))

/-- For $m \ge 2$ over a characteristic-zero field `K`,
`σ ↦ Set.range (permComponentImmersionOver K hm2 σ)` is injective. -/
theorem injective_range_permComponentImmersionOver :
    Function.Injective (fun σ ↦ Set.range (permComponentImmersionOver K hm2 σ)) :=
  fun _ _ h ↦ (range_permComponentImmersionOver_subset_iff K hm2).mp h.le

/-- **Exact irreducible components for $2 \le m \le 3$** over any characteristic-zero field `K`. -/
theorem irreducibleComponents_affineOrbitSchemeOver (hm3 : m ≤ 3) :
    irreducibleComponents (orbitScheme K hm2) =
      Set.range (fun σ : Equiv.Perm (Fin m) ↦ Set.range (permComponentImmersionOver K hm2 σ)) := by
  classical
  let C := fun σ : Equiv.Perm (Fin m) ↦ Set.range (permComponentImmersionOver K hm2 σ)
  have hcover {T : Set (orbitScheme K hm2)} (hT : IsIrreducible T) : ∃ τ, T ⊆ C τ := by
    let tFin := Finset.univ.image C
    have hclosed (z : Set _) (hz : z ∈ tFin) : IsClosed z := by
      obtain ⟨τ, -, rfl⟩ := Finset.mem_image.mp hz
      exact (permComponentImmersionOver K hm2 τ).isClosedEmbedding.isClosed_range
    have hsub : T ⊆ ⋃₀ (tFin : Set _) := fun x _ ↦ by
      have hx : x ∈ ⋃ τ : Equiv.Perm (Fin m), C τ := by
        rw [iUnion_range_permComponentImmersionOver_eq_univ K hm2 hm3]; exact Set.mem_univ x
      obtain ⟨τ, hxτ⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_sUnion.mpr
        ⟨C τ, Finset.mem_coe.mpr (Finset.mem_image_of_mem C (Finset.mem_univ τ)), hxτ⟩
    obtain ⟨z, hz, hTz⟩ := isIrreducible_iff_sUnion_isClosed.mp hT tFin hclosed hsub
    obtain ⟨τ, -, rfl⟩ := Finset.mem_image.mp hz; exact ⟨τ, hTz⟩
  ext Z; simp only [irreducibleComponents, Set.mem_ofPred_eq, Set.mem_range]
  refine ⟨fun hZ ↦ ?_, fun ⟨σ, hσ⟩ ↦ hσ ▸ ⟨isIrreducible_range_permComponentImmersionOver K hm2 σ,
      fun T hT hσT ↦ let ⟨τ, hTτ⟩ := hcover hT;
        ((range_permComponentImmersionOver_subset_iff K hm2).mp (hσT.trans hTτ)) ▸ hTτ⟩⟩
  obtain ⟨τ, hZτ⟩ := hcover hZ.1
  exact ⟨τ, (Set.Subset.antisymm hZτ
    (hZ.2 (isIrreducible_range_permComponentImmersionOver K hm2 τ) hZτ)).symm⟩

private theorem not_preirreducibleSpace_affineOrbitSchemeOver_of_two_le_of_le_three
    (hm3 : m ≤ 3) : ¬ PreirreducibleSpace (orbitScheme K hm2) := fun hpre ↦ by
  have : IrreducibleSpace (orbitScheme K hm2) :=
    ⟨(isIrreducible_range_permComponentImmersionOver K hm2 1).nonempty.nonempty⟩
  have hsingle := irreducibleComponents_eq_singleton (X := orbitScheme K hm2)
  rw [irreducibleComponents_affineOrbitSchemeOver K hm2 hm3] at hsingle
  let i0 : Fin m := ⟨0, by omega⟩; let i1 : Fin m := ⟨1, by omega⟩
  have h1_mem : Set.range (permComponentImmersionOver K hm2 1) ∈ ({Set.univ} : Set _) :=
    hsingle ▸ ⟨1, rfl⟩
  have hsw_mem : Set.range (permComponentImmersionOver K hm2 (Equiv.swap i0 i1)) ∈
      ({Set.univ} : Set _) := hsingle ▸ ⟨Equiv.swap i0 i1, rfl⟩
  have heq := (Set.mem_singleton_iff.mp h1_mem).trans (Set.mem_singleton_iff.mp hsw_mem).symm
  have hval := congrArg Fin.val
    (Equiv.Perm.ext_iff.mp (injective_range_permComponentImmersionOver K hm2 heq).symm i0)
  rw [Equiv.swap_apply_left] at hval; dsimp [i0, i1] at hval; omega

end OverCharZeroField

/-- Closed immersion $\mathbb{P}^{m-2}_{\mathbb{Q}} \hookrightarrow X_m$ over `Spec ℚ`. -/
noncomputable abbrev permComponentImmersion {m : ℕ} (hm2 : 2 ≤ m) (σ : Equiv.Perm (Fin m)) :
    projectiveSpace ℚ (m - 2) ⟶ affineOrbitScheme (Nat.one_le_of_lt hm2) :=
  permComponentImmersionOver ℚ hm2 σ

/-- `permComponentImmersion hm2 σ` is a morphism of schemes over $\mathrm{Spec}\,\mathbb{Q}$. -/
instance instIsOverPermComponentImmersion {m : ℕ} (hm2 : 2 ≤ m) (σ : Equiv.Perm (Fin m)) :
    Scheme.Hom.IsOver (permComponentImmersion hm2 σ) (Spec (.of ℚ)) where
  comp_over := (ΓSpec.adjunction.homEquiv _ _).symm.injective
    (Quiver.Hom.unop_inj (CommRingCat.hom_ext (RingHom.ext_rat _ _)))

/-- **Covering theorem over $\mathbb{Q}$ for $2 \le m \le 3$**: the $m!$ permutation components
cover `affineOrbitScheme _`. -/
theorem iUnion_range_permComponentImmersion_eq_univ {m : ℕ} (hm2 : 2 ≤ m) (hm3 : m ≤ 3) :
    (⋃ σ : Equiv.Perm (Fin m), Set.range (permComponentImmersion hm2 σ)) = Set.univ :=
  iUnion_range_permComponentImmersionOver_eq_univ ℚ hm2 hm3

/-- Over $\mathbb{Q}$, `σ ↦ Set.range (permComponentImmersion hm2 σ)` is injective for $m \ge 2$. -/
theorem injective_range_permComponentImmersion {m : ℕ} (hm2 : 2 ≤ m) :
    Function.Injective (fun σ : Equiv.Perm (Fin m) ↦ Set.range (permComponentImmersion hm2 σ)) :=
  injective_range_permComponentImmersionOver ℚ hm2

/-- **Exact irreducible components over $\mathbb{Q}$ for $2 \le m \le 3$**. -/
theorem irreducibleComponents_affineOrbitScheme {m : ℕ} (hm2 : 2 ≤ m) (hm3 : m ≤ 3) :
    irreducibleComponents (affineOrbitScheme (Nat.one_le_of_lt hm2)) =
      Set.range (fun σ : Equiv.Perm (Fin m) ↦ Set.range (permComponentImmersion hm2 σ)) :=
  irreducibleComponents_affineOrbitSchemeOver ℚ hm2 hm3

/-- **Disjointness of the two components of $X_2$** over any characteristic-zero field `K`. -/
theorem disjoint_range_permComponentImmersionOver_two (K : Type u) [Field K] [CharZero K] :
    Disjoint (Set.range (permComponentImmersionOver K (by decide : 2 ≤ 2) 1))
      (Set.range (permComponentImmersionOver K (by decide : 2 ≤ 2) (Equiv.swap 0 1))) := by
  let hm2 : 2 ≤ 2 := Nat.le_refl 2; let hm1 : 1 ≤ 2 := Nat.one_le_of_lt hm2
  let v0 : MvPolynomial (Fin (2 * 2 - 1 + 1)) K := X (projCoordEquiv hm1 (vCoord 0))
  rw [Set.disjoint_iff]; rintro q ⟨hq1, hq2⟩
  obtain ⟨q₁, hq₁⟩ := (mem_range_permComponentImmersionOver_iff K hm2 1 q).mp hq1
  obtain ⟨q₂, hq₂⟩ := (mem_range_permComponentImmersionOver_iff K hm2 (Equiv.swap 0 1) q).mp hq2
  have hv_mem : Ideal.Quotient.mk (orbitIdeal K hm2).toIdeal v0 ∈
      (permProjImmersionOver K hm2 (Equiv.swap 0 1) q₂).asHomogeneousIdeal := by
    rw [hq₂, ← hq₁]; change permGradedHom K hm2 1 (Ideal.Quotient.mk _ v0) ∈ q₁.asHomogeneousIdeal
    rw [permGradedHom_mk_X_vCoord K hm2 1 0, show permVForm K 2 1 0 = 0 by simp [permVForm],
      map_zero]; exact zero_mem _
  change permGradedHom K hm2 (Equiv.swap 0 1) (Ideal.Quotient.mk _ v0) ∈
    (q₂ : ProjectiveSpectrum _).asHomogeneousIdeal at hv_mem
  let X0 : MvPolynomial (Fin (2 - 2 + 1)) K := X 0
  have hv_swap : permVForm K 2 (Equiv.swap 0 1) 0 = X0 := by
    rw [permVForm, Equiv.swap_apply_left 0 1, permXForm_of_lt K 2 (by decide),
      permXForm_of_not_lt K 2 (by decide), Fin.sum_univ_one]
    change C (2⁻¹ : K) * (X0 - -X0) = X0
    rw [show C (2⁻¹ : K) * (X0 - -X0) = (C (2⁻¹ : K) + C 2⁻¹) * X0 by ring, C_inv_two_add, one_mul]
  rw [permGradedHom_mk_X_vCoord K hm2 (Equiv.swap 0 1) 0, hv_swap] at hv_mem
  refine (q₂ : ProjectiveSpectrum (botHomIdeal K 0).quotientGrading).not_irrelevant_le
    ((botHomIdeal K 0).irrelevant_le_span_range_mk_X.trans ?_)
  rw [Ideal.span_le, Set.range_subset_iff]; exact fun j ↦ (Fin.ext (by omega) : j = 0) ▸ hv_mem

/-- Over $\mathbb{Q}$, the two irreducible components of $X_2$ are disjoint. -/
theorem disjoint_range_permComponentImmersion_two :
    Disjoint (Set.range (permComponentImmersion (by decide : 2 ≤ 2) 1))
      (Set.range (permComponentImmersion (by decide : 2 ≤ 2) (Equiv.swap 0 1))) :=
  disjoint_range_permComponentImmersionOver_two ℚ

/-- $X_2$ over $\mathbb{Q}$ is reducible (`¬ PreirreducibleSpace`). -/
theorem not_preirreducibleSpace_affineOrbitScheme_two :
    ¬ PreirreducibleSpace (affineOrbitScheme (by decide : 1 ≤ 2)) :=
  not_preirreducibleSpace_affineOrbitSchemeOver_of_two_le_of_le_three ℚ (by decide) (by decide)

/-- $X_3$ over $\mathbb{Q}$ is reducible (`¬ PreirreducibleSpace`). -/
theorem not_preirreducibleSpace_affineOrbitScheme_three :
    ¬ PreirreducibleSpace (affineOrbitScheme (by decide : 1 ≤ 3)) :=
  not_preirreducibleSpace_affineOrbitSchemeOver_of_two_le_of_le_three ℚ (by decide) (by decide)

/-- $X_2$ over $\mathbb{Q}$ is not rational over $\mathrm{Spec}\,\mathbb{Q}$. -/
theorem not_isRationalOver_affineOrbitScheme_two :
    ¬ Scheme.IsRationalOver (affineOrbitScheme (by decide : 1 ≤ 2) ↘ Spec (.of ℚ)) :=
  not_isRationalOver_of_not_preirreducibleSpace not_preirreducibleSpace_affineOrbitScheme_two _

/-- $X_3$ over $\mathbb{Q}$ is not rational over $\mathrm{Spec}\,\mathbb{Q}$. -/
theorem not_isRationalOver_affineOrbitScheme_three :
    ¬ Scheme.IsRationalOver (affineOrbitScheme (by decide : 1 ≤ 3) ↘ Spec (.of ℚ)) :=
  not_isRationalOver_of_not_preirreducibleSpace not_preirreducibleSpace_affineOrbitScheme_three _

/-- **Small-$m$ non-rationality over any characteristic-zero field `K`** ($1 \le m < 4$). -/
theorem not_isRationalOver_affineOrbitSchemeOver_of_lt_four (K : Type u) [Field K] [CharZero K]
    {m : ℕ} (hm1 : 1 ≤ m) (hm4 : m < 4) :
    ¬ Scheme.IsRationalOver (affineOrbitSchemeOver K hm1 ↘ Spec (.of K)) := by
  rcases eq_or_lt_of_le hm1 with rfl | hm2
  · have := isEmpty_affineOrbitSchemeOver_one K; exact not_isRationalOver_of_isEmpty _
  · exact not_isRationalOver_of_not_preirreducibleSpace
      (not_preirreducibleSpace_affineOrbitSchemeOver_of_two_le_of_le_three K hm2 (by omega)) _

/-- **Small-$m$ direction of the rationality criterion over $\mathbb{Q}$**: for $1 \le m < 4$, the
variety of affine orbits $X_m$ is not rational over $\mathrm{Spec}\,\mathbb{Q}$. -/
theorem not_isRationalOver_affineOrbitScheme_of_lt_four {m : ℕ} (hm1 : 1 ≤ m) (hm4 : m < 4) :
    ¬ Scheme.IsRationalOver (affineOrbitScheme hm1 ↘ Spec (.of ℚ)) :=
  not_isRationalOver_affineOrbitSchemeOver_of_lt_four ℚ hm1 hm4

end GradedProj

end Papers.arxiv_2610_26092

end
