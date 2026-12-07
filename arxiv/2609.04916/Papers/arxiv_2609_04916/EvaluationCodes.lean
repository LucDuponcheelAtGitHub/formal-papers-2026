module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muskan Khaneja, Prasant Singh, "Minimum
   Schubert Codewords and Second-Minimum Grassmann Codewords", arXiv:2609.04916 (v2),
   https://arxiv.org/abs/2609.04916v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2609_04916.SchubertVarieties

import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing

/-!
# Plücker Representatives, Grassmann and Schubert Evaluation Maps, and Codes

This module formalizes the evaluation maps, Grassmann codes $C(\ell, m)$, Schubert codes
$C_\alpha(\ell, m)$, codeword supports $W(f)$ and $W_\alpha(f)$, and the kernel subspace
$E \le A_\ell$ from Sections 2–3 of Muskan Khaneja and Prasant Singh, *Minimum Schubert Codewords
and Second-Minimum Grassmann Codewords* (`arXiv:2609.04916v2`):

1. **Plücker representatives**: `pluckerRep L` for $L \in G(\ell, V)$, decomposability,
   $V_{\mathrm{pluckerRep}\,L} = L$, and scalar proportionality for any basis of $L$.
2. **Grassmann evaluation map and code**: `evalOnBasis`, `grassmannEval` ($\mathrm{Ev}$),
   `grassmannCode` ($C(\ell, m)$), `grassmannSupport` ($W(f)$), injectivity of $\mathrm{Ev}$,
   length $\binom{m}{\ell}_q$, dimension $\binom{m}{\ell}$, and decomposable codeword weight
   $q^{\ell(m-\ell)}$.
3. **Schubert evaluation map, code, and kernel subspace**: `schubertEval` ($\mathrm{Ev}_\alpha$),
   `schubertCode` ($C_\alpha(\ell, m)$), `schubertSupport` ($W_\alpha(f)$), and
   `schubertKernelSubspace` ($E = \{x \in A_{\ell+1} : c_{f \wedge x} = 0\}$).

## Main declarations

- `Papers.arxiv_2609_04916.pluckerRep`, `Papers.arxiv_2609_04916.evalOnBasis`,
  `Papers.arxiv_2609_04916.grassmannEval`, `Papers.arxiv_2609_04916.grassmannCode`,
  `Papers.arxiv_2609_04916.grassmannSupport`,
  `Papers.arxiv_2609_04916.grassmannEval_injective`,
  `Papers.arxiv_2609_04916.natCard_grassmannian`,
  `Papers.arxiv_2609_04916.finrank_grassmannCode`,
  `Papers.arxiv_2609_04916.hammingNorm_grassmannEval_of_isDecomposable`.
- `Papers.arxiv_2609_04916.schubertEval`, `Papers.arxiv_2609_04916.schubertCode`,
  `Papers.arxiv_2609_04916.schubertSupport`,
  `Papers.arxiv_2609_04916.schubertKernelSubspace`.

## Source correspondence

- Section 2 (`main.tex`, lines 102–191): Plücker representatives,
  evaluation map $\mathrm{Ev}$, Grassmann code $C(\ell, m)$, Schubert code $C_\alpha(\ell, m)$,
  and the subspace $E \le A_\ell$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_04916

open scoped BigOperators

section PluckerAndEvaluation

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The canonical Plücker representative $u_1 \wedge \dots \wedge u_\ell \in \bigwedge^\ell V$ of
$L \in G(\ell, V)$, defined as the exterior product of `Module.finBasisOfFinrankEq`. -/
noncomputable def pluckerRep {ℓ : ℕ} (L : Grassmannian F ℓ V) : ⋀[F]^ℓ V :=
  exteriorPower.ιMulti F ℓ
    (L.submodule.subtype ∘ Module.finBasisOfFinrankEq F L.submodule L.finrank_submodule)

/-- Definitional unfolding of `pluckerRep`. -/
theorem pluckerRep_def {ℓ : ℕ} (L : Grassmannian F ℓ V) :
    pluckerRep L =
      exteriorPower.ιMulti F ℓ
        (L.submodule.subtype ∘ Module.finBasisOfFinrankEq F L.submodule L.finrank_submodule) := by
  rfl

/-- For every $L \in G(\ell, V)$, `pluckerRep L` is completely decomposable. -/
theorem isDecomposable_pluckerRep {ℓ : ℕ} (L : Grassmannian F ℓ V) :
    IsDecomposable (pluckerRep L) := by
  let bL := Module.finBasisOfFinrankEq F L.submodule L.finrank_submodule
  exact isDecomposable_ιMulti_of_linearIndependent
    (bL.linearIndependent.map' L.submodule.subtype L.submodule.ker_subtype)

/-- For every $L \in G(\ell, V)$, `pluckerRep L` is nonzero. -/
theorem pluckerRep_ne_zero {ℓ : ℕ} (L : Grassmannian F ℓ V) : pluckerRep L ≠ 0 :=
  (isDecomposable_pluckerRep L).ne_zero

/-- The annihilator subspace of `pluckerRep L` is $L$ itself. -/
@[simp, grind =]
theorem annihilatorSubspace_pluckerRep {ℓ : ℕ} (L : Grassmannian F ℓ V) :
    annihilatorSubspace (pluckerRep L) = L.submodule := by
  let bL := Module.finBasisOfFinrankEq F L.submodule L.finrank_submodule
  have hli := bL.linearIndependent.map' L.submodule.subtype L.submodule.ker_subtype
  rw [pluckerRep_def, annihilatorSubspace_ιMulti hli, Set.range_comp, ← Submodule.map_span,
    bL.span_eq, Submodule.map_top, Submodule.range_subtype]

/-- Any exterior product `ιMulti F ℓ u` of vectors $u_1, \dots, u_\ell \in L$ is a scalar multiple
of `pluckerRep L`, and a nonzero scalar multiple if $u_1, \dots, u_\ell$ are linearly independent.
-/
theorem exists_smul_pluckerRep_of_mem {ℓ : ℕ} (L : Grassmannian F ℓ V) {u : Fin ℓ → V}
    (hu : ∀ i : Fin ℓ, u i ∈ L.submodule) :
    ∃ c : F, exteriorPower.ιMulti F ℓ u = c • pluckerRep L ∧
      (LinearIndependent F u → c ≠ 0) := by
  let bL := Module.finBasisOfFinrankEq F L.submodule L.finrank_submodule
  let uL : Fin ℓ → L.submodule := fun i ↦ ⟨u i, hu i⟩
  have hu_eq : u = L.submodule.subtype ∘ uL := rfl
  refine ⟨bL.det uL, ?_, fun hli h0 ↦ (exteriorPower.ιMulti_ne_zero_iff u).mpr hli ?_⟩
  · rw [hu_eq, ← exteriorPower.map_apply_ιMulti, bL.exteriorPower_ιMulti_eq_det_smul uL,
      map_smul, exteriorPower.map_apply_ιMulti]; rfl
  · rw [hu_eq, ← exteriorPower.map_apply_ιMulti, bL.exteriorPower_ιMulti_eq_det_smul uL,
      h0, zero_smul, map_zero]

/-- The volume-normalized bilinear evaluation pairing
$\bigwedge^{m-\ell} V \times \bigwedge^\ell V \to F$ induced by a basis $b$ of $V$. -/
noncomputable def evalOnBasis {ℓ m : ℕ} (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m) :
    ⋀[F]^(m - ℓ) V →ₗ[F] ⋀[F]^ℓ V →ₗ[F] F :=
  (exteriorPower.wedge F V (m - ℓ) ℓ).compr₂
    ((LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) (Nat.sub_add_cancel hℓ))).trans
      b.exteriorPowerTopEquiv).toLinearMap

/-- Definitional unfolding of `evalOnBasis`. -/
theorem evalOnBasis_def {ℓ m : ℕ} (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m) :
    evalOnBasis b hℓ =
      (exteriorPower.wedge F V (m - ℓ) ℓ).compr₂
        ((LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) (Nat.sub_add_cancel hℓ))).trans
          b.exteriorPowerTopEquiv).toLinearMap := by
  rfl

/-- `evalOnBasis b hℓ f P` vanishes iff $f \wedge P = 0$ in $\bigwedge^{(m-\ell)+\ell} V$. -/
theorem evalOnBasis_eq_zero_iff {ℓ m : ℕ} (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m)
    (f : ⋀[F]^(m - ℓ) V) (P : ⋀[F]^ℓ V) :
    evalOnBasis b hℓ f P = 0 ↔ exteriorPower.wedge F V (m - ℓ) ℓ f P = 0 := by
  simp [evalOnBasis]

/-- `evalOnBasis b hℓ f P` vanishes iff $(f : \mathrm{ExteriorAlgebra}\,F\,V) * P = 0$. -/
theorem evalOnBasis_eq_zero_iff_coe_mul_eq_zero {ℓ m : ℕ} (b : Module.Basis (Fin m) F V)
    (hℓ : ℓ ≤ m) (f : ⋀[F]^(m - ℓ) V) (P : ⋀[F]^ℓ V) :
    evalOnBasis b hℓ f P = 0 ↔
      (f : ExteriorAlgebra F V) * (P : ExteriorAlgebra F V) = 0 := by
  rw [evalOnBasis_eq_zero_iff, ← Subtype.coe_inj, exteriorPower.coe_wedge, ZeroMemClass.coe_zero]

/-- For a completely decomposable $f \in \bigwedge^{m-\ell} V$ and $L \in G(\ell, V)$, the
evaluation `evalOnBasis b hℓ f (pluckerRep L)` vanishes if and only if $V_f \cap L \ne \{0\}$. -/
theorem evalOnBasis_pluckerRep_eq_zero_iff_of_isDecomposable {ℓ m : ℕ}
    (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m) {f : ⋀[F]^(m - ℓ) V} (hf : IsDecomposable f)
    (L : Grassmannian F ℓ V) :
    evalOnBasis b hℓ f (pluckerRep L) = 0 ↔ annihilatorSubspace f ⊓ L.submodule ≠ ⊥ := by
  obtain ⟨c, v, hv, rfl⟩ := (isDecomposable_iff_exists_units_smul_linearIndependent f).mp hf
  rw [annihilatorSubspace_units_smul, map_smul, LinearMap.smul_apply, smul_eq_zero,
    or_iff_right c.ne_zero]
  let bL := Module.finBasisOfFinrankEq F L.submodule L.finrank_submodule
  let u : Fin ℓ → V := L.submodule.subtype ∘ bL
  have hu := bL.linearIndependent.map' L.submodule.subtype L.submodule.ker_subtype
  have hAf := annihilatorSubspace_ιMulti hv
  have hL : L.submodule = Submodule.span F (Set.range u) := by
    rw [← annihilatorSubspace_pluckerRep L, pluckerRep_def, annihilatorSubspace_ιMulti hu]
  rw [evalOnBasis_eq_zero_iff, pluckerRep_def, exteriorPower.wedge_ιMulti,
    ← not_iff_not, ← ne_eq, exteriorPower.ιMulti_ne_zero_iff, not_ne_iff]
  refine ⟨fun hli ↦ ?_, fun hbot ↦ ?_⟩
  · have hrange : Set.range (Fin.append v u) = Set.range v ∪ Set.range u := by
      ext x; simp only [Set.mem_range, Set.mem_union]
      refine ⟨fun ⟨i, hi⟩ ↦ ?_, ?_⟩
      · induction i using Fin.addCases with
        | left i => exact Or.inl ⟨i, by simpa using hi⟩
        | right i => exact Or.inr ⟨i, by simpa using hi⟩
      · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
        · exact ⟨Fin.castAdd ℓ i, by simp⟩
        · exact ⟨Fin.natAdd (m - ℓ) i, by simp⟩
    have hsup : Submodule.span F (Set.range (Fin.append v u)) =
        annihilatorSubspace (exteriorPower.ιMulti F (m - ℓ) v) ⊔ L.submodule := by
      rw [hrange, Submodule.span_union, hAf, ← hL]
    have : FiniteDimensional F (annihilatorSubspace (exteriorPower.ιMulti F (m - ℓ) v)) :=
      (isDecomposable_ιMulti_of_linearIndependent hv).finiteDimensional_annihilatorSubspace
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq
      (annihilatorSubspace (exteriorPower.ιMulti F (m - ℓ) v)) L.submodule
    have hcard := (finrank_span_eq_card hli).trans (Fintype.card_fin (m - ℓ + ℓ))
    rw [hsup] at hcard
    rw [hcard, finrank_annihilatorSubspace_ιMulti hv, L.finrank_submodule] at hmod
    rw [← Submodule.finrank_eq_zero]; omega
  · rw [Fintype.linearIndependent_iff]; intro g hg
    rw [Fin.sum_univ_add] at hg; simp only [Fin.append_left, Fin.append_right] at hg
    set x := ∑ i : Fin (m - ℓ), g (Fin.castAdd ℓ i) • v i
    set y := ∑ i : Fin ℓ, g (Fin.natAdd (m - ℓ) i) • u i
    have hxA : x ∈ annihilatorSubspace (exteriorPower.ιMulti F (m - ℓ) v) := by
      rw [hAf]; exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    have hyL : y ∈ L.submodule := by
      rw [hL]; exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    have hxy : x = -y := eq_neg_of_add_eq_zero_left hg
    have hx0 : x = 0 :=
      (Submodule.mem_bot F).mp (hbot ▸ ⟨hxA, hxy ▸ Submodule.neg_mem _ hyL⟩)
    have hy0 : y = 0 := by rw [hx0, zero_eq_neg] at hxy; exact hxy
    intro k
    exact k.addCases (fun i ↦ Fintype.linearIndependent_iff.mp hv _ hx0 i)
      (fun i ↦ Fintype.linearIndependent_iff.mp hu _ hy0 i)

/-- The Grassmann evaluation linear map $\mathrm{Ev} : \bigwedge^{m-\ell} V \to (G(\ell, V) \to F)$
sending $f$ to $L \mapsto f(\mathrm{pluckerRep}\,L)$ with respect to a basis $b$ of $V$. -/
noncomputable def grassmannEval {ℓ m : ℕ} (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m) :
    ⋀[F]^(m - ℓ) V →ₗ[F] (Grassmannian F ℓ V → F) :=
  LinearMap.pi fun L ↦ (evalOnBasis b hℓ).flip (pluckerRep L)

/-- Definitional unfolding of `grassmannEval`. -/
theorem grassmannEval_def {ℓ m : ℕ} (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m) :
    grassmannEval b hℓ = LinearMap.pi fun L ↦ (evalOnBasis b hℓ).flip (pluckerRep L) := by
  rfl

/-- Pointwise evaluation of `grassmannEval`. -/
@[simp, grind =]
theorem grassmannEval_apply {ℓ m : ℕ} (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m)
    (f : ⋀[F]^(m - ℓ) V) (L : Grassmannian F ℓ V) :
    grassmannEval b hℓ f L = evalOnBasis b hℓ f (pluckerRep L) := by
  rfl

/-- The Grassmann code $C(\ell, m) \le (G(\ell, V) \to F)$, defined as the range of
`grassmannEval b hℓ`. -/
noncomputable def grassmannCode {ℓ m : ℕ} (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m) :
    Submodule F (Grassmannian F ℓ V → F) :=
  LinearMap.range (grassmannEval b hℓ)

/-- Definitional unfolding of `grassmannCode`. -/
theorem grassmannCode_def {ℓ m : ℕ} (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m) :
    grassmannCode b hℓ = LinearMap.range (grassmannEval b hℓ) := by
  rfl

/-- The support $W(f) = \{L \in G(\ell, V) : c_f(L) \ne 0\}$ of a Grassmann codeword $c_f$. -/
def grassmannSupport {ℓ m : ℕ} (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m)
    (f : ⋀[F]^(m - ℓ) V) : Set (Grassmannian F ℓ V) :=
  {L : Grassmannian F ℓ V | grassmannEval b hℓ f L ≠ 0}

/-- Definitional unfolding of `grassmannSupport`. -/
theorem grassmannSupport_def {ℓ m : ℕ} (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m)
    (f : ⋀[F]^(m - ℓ) V) :
    grassmannSupport b hℓ f = {L : Grassmannian F ℓ V | grassmannEval b hℓ f L ≠ 0} := by
  rfl

/-- Membership characterization for `grassmannSupport`. -/
@[simp, grind =]
theorem mem_grassmannSupport_iff {ℓ m : ℕ} (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m)
    (f : ⋀[F]^(m - ℓ) V) (L : Grassmannian F ℓ V) :
    L ∈ grassmannSupport b hℓ f ↔ grassmannEval b hℓ f L ≠ 0 := Iff.rfl

/-- The Grassmann evaluation map `grassmannEval b hℓ` is injective. -/
theorem grassmannEval_injective {ℓ m : ℕ} (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m) :
    Function.Injective (grassmannEval b hℓ) := by
  have : Module.Finite F V := Module.Finite.of_basis b
  have : Module.Free F V := Module.Free.of_basis b
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro f hf; rw [LinearMap.mem_ker] at hf
  have heval_zero : evalOnBasis b hℓ f = 0 := by
    refine (b.exteriorPower ℓ).ext fun t ↦ ?_
    let u : Fin ℓ → V := b ∘ Set.powersetCard.ofFinEmbEquiv.symm t
    have hu := b.linearIndependent.comp _ (Set.powersetCard.ofFinEmbEquiv.symm t).injective
    let L : Grassmannian F ℓ V :=
      ⟨Submodule.span F (Set.range u), inferInstance,
        (finrank_span_eq_card hu).trans (Fintype.card_fin ℓ)⟩
    obtain ⟨c, hc_eq, -⟩ := exists_smul_pluckerRep_of_mem L (fun i ↦ Submodule.subset_span ⟨i, rfl⟩)
    have hbt : b.exteriorPower ℓ t = exteriorPower.ιMulti F ℓ u := by
      rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    have hL0 : evalOnBasis b hℓ f (pluckerRep L) = 0 := congr_fun hf L
    rw [hbt, hc_eq, map_smul, hL0, smul_zero, LinearMap.zero_apply]
  have hfin : Module.finrank F V = m := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hdeg : m - ℓ + ℓ = m := Nat.sub_add_cancel hℓ
  have hvol : ∀ {k : ℕ} (hk : k = m),
      ((LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) hk)).trans b.exteriorPowerTopEquiv).toLinearMap =
        (hk ▸ (b.exteriorPowerTopEquiv : ⋀[F]^m V →ₗ[F] F)) := by rintro k rfl; rfl
  have hpair : evalOnBasis b hℓ =
      exteriorPower.wedgePairing
        ((LinearEquiv.ofEq (⋀[F]^(Module.finrank F V) V) (⋀[F]^m V)
          (congrArg (⋀[F]^· V) hfin)).trans b.exteriorPowerTopEquiv)
        (hdeg.trans hfin.symm) := by
    rw [exteriorPower.wedgePairing_eq_compr₂_of_finrank_eq m hfin hdeg b.exteriorPowerTopEquiv,
      evalOnBasis_def, hvol hdeg]
  rw [hpair] at heval_zero
  exact (LinearMap.IsPerfPair.bijective_left _).injective (by simpa using heval_zero)

/-- Finite `Fintype` instance on `Grassmannian F ℓ V` over a finite field $F$. -/
noncomputable scoped instance instFintypeGrassmannian [Finite F] [FiniteDimensional F V]
    (ℓ : ℕ) : Fintype (Grassmannian F ℓ V) :=
  have : Finite V := Module.finite_of_finite F
  Fintype.ofFinite (Grassmannian F ℓ V)

/-- Finite `Fintype` instance on `schubertVariety A` over a finite field $F$. -/
noncomputable scoped instance instFintypeSchubertVariety [Finite F] [FiniteDimensional F V]
    {ℓ m : ℕ} {α : DimensionSeq ℓ m} (A : PartialFlag F V α) :
    Fintype (schubertVariety A) :=
  Fintype.ofFinite (schubertVariety A)

open scoped Papers.arxiv_2609_04916

/-- Over a finite field $F$ of cardinality $q$, the length $n = |G(\ell, V)|$ of the Grassmann code
on an $m$-dimensional vector space $V$ is $\binom{m}{\ell}_q$. -/
theorem natCard_grassmannian [Fintype F] [FiniteDimensional F V] {ℓ m : ℕ}
    (hdim : Module.finrank F V = m) :
    Nat.card (Grassmannian F ℓ V) = qBinom (Fintype.card F) m ℓ := by
  have heq : Grassmannian F ℓ V ≃ {U : Submodule F V // Module.finrank F U = ℓ} :=
    Equiv.subtypeEquivRight fun U ↦ by
      simp only [Submodule.isGrassmannianSubspace_iff, and_iff_right_iff_imp]
      exact fun _ ↦ inferInstance
  rw [Nat.card_congr heq, Submodule.natCard_finrank_eq ℓ, Nat.card_eq_fintype_card, hdim]

/-- The dimension $k = \dim_F C(\ell, m)$ of the Grassmann code `grassmannCode b hℓ` is
$\binom{m}{\ell}$. -/
theorem finrank_grassmannCode {ℓ m : ℕ} (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m) :
    Module.finrank F (grassmannCode b hℓ) = m.choose ℓ := by
  have : Module.Finite F V := Module.Finite.of_basis b
  have : Module.Free F V := Module.Free.of_basis b
  rw [grassmannCode_def, LinearMap.finrank_range_of_inj (grassmannEval_injective b hℓ),
    exteriorPower.finrank_eq, Module.finrank_eq_card_basis b, Fintype.card_fin,
    Nat.choose_symm hℓ]

private def mkGrassmannian [FiniteDimensional F V] {ℓ : ℕ} (U : Submodule F V)
    (h : Module.finrank F U = ℓ) : Grassmannian F ℓ V :=
  ⟨U, inferInstance, h⟩

@[simp]
private lemma submodule_mkGrassmannian [FiniteDimensional F V] {ℓ : ℕ} (U : Submodule F V)
    (h : Module.finrank F U = ℓ) : (mkGrassmannian U h).submodule = U := rfl

/-- Over a finite field $F$ of cardinality $q$, the Hamming weight of the Grassmann codeword
`grassmannEval b hℓ f` associated to any completely decomposable $f \in \bigwedge^{m-\ell} V$ is
$q^{\ell(m-\ell)}$. -/
theorem hammingNorm_grassmannEval_of_isDecomposable [Fintype F] [DecidableEq F]
    [FiniteDimensional F V] {ℓ m : ℕ} (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m)
    {f : ⋀[F]^(m - ℓ) V} (hf : IsDecomposable f) :
    hammingNorm (grassmannEval b hℓ f) = Fintype.card F ^ (ℓ * (m - ℓ)) := by
  classical
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  have hdimV : Module.finrank F V = m := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  rw [hammingNorm, Finset.filter_congr_decidable]
  have hbij :
      (Finset.univ.filter (fun L : Grassmannian F ℓ V ↦ grassmannEval b hℓ f L ≠ 0)).card =
        (Finset.univ.filter
          (fun U : Submodule F V ↦
            Module.finrank F U = Module.finrank F (⊥ : Submodule F V) + ℓ ∧
              U ⊓ annihilatorSubspace f = ⊥)).card := by
    refine Finset.card_bij' (fun L _ ↦ L.submodule)
      (fun U hU ↦ mkGrassmannian U (by
        have h1 := (Finset.mem_filter.mp hU).2.1; rwa [finrank_bot, zero_add] at h1))
      ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    · intro L hL
      rw [Finset.mem_filter] at hL ⊢
      refine ⟨Finset.mem_univ _, L.finrank_submodule.trans (zero_add ℓ).symm |>.trans
        (congrArg (· + ℓ) (finrank_bot F V).symm), ?_⟩
      have h1 : evalOnBasis b hℓ f (pluckerRep L) ≠ 0 := hL.2
      rwa [ne_eq, evalOnBasis_pluckerRep_eq_zero_iff_of_isDecomposable b hℓ hf L, not_not,
        inf_comm] at h1
    · intro U hU
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [grassmannEval_apply, ne_eq,
        evalOnBasis_pluckerRep_eq_zero_iff_of_isDecomposable b hℓ hf, not_not,
        submodule_mkGrassmannian, inf_comm]
      exact (Finset.mem_filter.mp hU).2.2
  rw [hbij, Submodule.card_finrank_eq_add_and_inf_eq (annihilatorSubspace f) ⊥ bot_le ℓ,
    hdimV, hf.finrank_annihilatorSubspace, finrank_bot, Nat.sub_sub_self hℓ, qBinom_self,
    one_mul, Nat.sub_zero, mul_comm]

/-- The Schubert evaluation linear map
$\mathrm{Ev}_\alpha : \bigwedge^{m-\ell} V \to (\Omega_\alpha(\ell, m) \to F)$ obtained by
restricting `grassmannEval b hℓ` to `schubertVariety A`. -/
noncomputable def schubertEval {ℓ m : ℕ} {α : DimensionSeq ℓ m} (A : PartialFlag F V α)
    (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m) :
    ⋀[F]^(m - ℓ) V →ₗ[F] (schubertVariety A → F) :=
  LinearMap.pi fun L ↦ (evalOnBasis b hℓ).flip (pluckerRep L.1)

/-- Definitional unfolding of `schubertEval`. -/
theorem schubertEval_def {ℓ m : ℕ} {α : DimensionSeq ℓ m} (A : PartialFlag F V α)
    (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m) :
    schubertEval A b hℓ = LinearMap.pi fun L ↦ (evalOnBasis b hℓ).flip (pluckerRep L.1) := by
  rfl

/-- Pointwise evaluation of `schubertEval`. -/
@[simp, grind =]
theorem schubertEval_apply {ℓ m : ℕ} {α : DimensionSeq ℓ m} (A : PartialFlag F V α)
    (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m) (f : ⋀[F]^(m - ℓ) V)
    (L : schubertVariety A) :
    schubertEval A b hℓ f L = evalOnBasis b hℓ f (pluckerRep L.1) := by
  rfl

/-- The Schubert code $C_\alpha(\ell, m) \le (\Omega_\alpha(\ell, m) \to F)$, defined as the range
of `schubertEval A b hℓ`. -/
noncomputable def schubertCode {ℓ m : ℕ} {α : DimensionSeq ℓ m} (A : PartialFlag F V α)
    (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m) :
    Submodule F (schubertVariety A → F) :=
  LinearMap.range (schubertEval A b hℓ)

/-- Definitional unfolding of `schubertCode`. -/
theorem schubertCode_def {ℓ m : ℕ} {α : DimensionSeq ℓ m} (A : PartialFlag F V α)
    (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m) :
    schubertCode A b hℓ = LinearMap.range (schubertEval A b hℓ) := by
  rfl

/-- The support $W_\alpha(f) = \{L \in \Omega_\alpha(\ell, m) : c_f(L) \ne 0\}$ of a Schubert
codeword $c_f$ inside $G(\ell, V)$. -/
def schubertSupport {ℓ m : ℕ} {α : DimensionSeq ℓ m} (A : PartialFlag F V α)
    (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m) (f : ⋀[F]^(m - ℓ) V) :
    Set (Grassmannian F ℓ V) :=
  {L ∈ schubertVariety A | evalOnBasis b hℓ f (pluckerRep L) ≠ 0}

/-- Definitional unfolding of `schubertSupport`. -/
theorem schubertSupport_def {ℓ m : ℕ} {α : DimensionSeq ℓ m} (A : PartialFlag F V α)
    (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m) (f : ⋀[F]^(m - ℓ) V) :
    schubertSupport A b hℓ f =
      {L ∈ schubertVariety A | evalOnBasis b hℓ f (pluckerRep L) ≠ 0} := by
  rfl

/-- Membership characterization for `schubertSupport`. -/
@[simp, grind =]
theorem mem_schubertSupport_iff {ℓ m : ℕ} {α : DimensionSeq ℓ m} (A : PartialFlag F V α)
    (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m) (f : ⋀[F]^(m - ℓ) V)
    (L : Grassmannian F ℓ V) :
    L ∈ schubertSupport A b hℓ f ↔
      L ∈ schubertVariety A ∧ evalOnBasis b hℓ f (pluckerRep L) ≠ 0 := Iff.rfl

/-- For $\alpha \in I(\ell + 1, m)$ and $f \in \bigwedge^{m - (\ell + 1)} V$, the subspace
$E = \{x \in A_{\ell + 1} : c_{f \wedge x} = 0 \in C_{\alpha'}(\ell, m)\} \le V$. -/
noncomputable def schubertKernelSubspace {ℓ m : ℕ} {α : DimensionSeq (ℓ + 1) m}
    (A : PartialFlag F V α) (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m)
    (f : ⋀[F]^(m - (ℓ + 1)) V) : Submodule F V :=
  A.subspace (Fin.last ℓ) ⊓
    LinearMap.ker
      ((schubertEval (partialFlagTruncate A) b hℓ) ∘ₗ
        ((LinearEquiv.ofEq _ _
          (congrArg (⋀[F]^· V)
            (by have := α.le_of_dimensionSeq; omega : m - (ℓ + 1) + 1 = m - ℓ))).toLinearMap ∘ₗ
          wedgeVec f))

/-- Membership characterization for `schubertKernelSubspace`. -/
@[simp, grind =]
theorem mem_schubertKernelSubspace_iff {ℓ m : ℕ} {α : DimensionSeq (ℓ + 1) m}
    (A : PartialFlag F V α) (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m)
    (f : ⋀[F]^(m - (ℓ + 1)) V) (x : V) :
    x ∈ schubertKernelSubspace A b hℓ f ↔
      x ∈ A.subspace (Fin.last ℓ) ∧
        schubertEval (partialFlagTruncate A) b hℓ
          (LinearEquiv.ofEq _ _
            (congrArg (⋀[F]^· V)
              (by have := α.le_of_dimensionSeq; omega : m - (ℓ + 1) + 1 = m - ℓ))
            (wedgeVec f x)) = 0 := by
  simp [schubertKernelSubspace]

theorem schubertKernelSubspace_le_last {ℓ m : ℕ} {α : DimensionSeq (ℓ + 1) m}
    (A : PartialFlag F V α) (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m)
    (f : ⋀[F]^(m - (ℓ + 1)) V) :
    schubertKernelSubspace A b hℓ f ≤ A.subspace (Fin.last ℓ) :=
  fun _ hx ↦ (mem_schubertKernelSubspace_iff A b hℓ f _).mp hx |>.1

theorem annihilatorSubspace_inf_last_le_schubertKernelSubspace {ℓ m : ℕ}
    {α : DimensionSeq (ℓ + 1) m} (A : PartialFlag F V α) (b : Module.Basis (Fin m) F V)
    (hℓ : ℓ ≤ m) (f : ⋀[F]^(m - (ℓ + 1)) V) :
    annihilatorSubspace f ⊓ A.subspace (Fin.last ℓ) ≤ schubertKernelSubspace A b hℓ f := by
  rintro x ⟨hxf, hxA⟩
  rw [mem_schubertKernelSubspace_iff]
  refine ⟨hxA, ?_⟩
  rw [SetLike.mem_coe, mem_annihilatorSubspace_iff] at hxf
  simp [hxf]

end PluckerAndEvaluation

end Papers.arxiv_2609_04916
