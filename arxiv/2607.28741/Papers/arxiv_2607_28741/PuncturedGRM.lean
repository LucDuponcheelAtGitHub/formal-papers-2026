module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Run Zheng, Yaoran Yang, Yutong Zhang, Haode
   Yan, Maosheng Xiong, "Counterexamples to Charpin's Conjecture on BCH codes", arXiv:2607.28741
   (v3), https://arxiv.org/abs/2607.28741v3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ReedMuller.Basic
public import Papers.arxiv_2607_28741.BCHCode
public import TauCeti.InformationTheory.Coding.Puncture.Basic

import PaperLib.InformationTheory.Coding.CyclicEvaluation
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Punctured Generalized Reed–Muller Codes and Cyclic Identification (Section II-C)

This module formalizes Section II-C (Equation (7) `\label{eqdef}`) of Run Zheng, Yaoran Yang,
Yutong Zhang, Haode Yan, and Maosheng Xiong, *Counterexamples to Charpin's Conjecture on BCH codes*
(`arXiv:2607.28741v3`):

1. **Punctured Generalized Reed–Muller codes (Section II-C)**:
   * `punctureZeroMap`, `puncturedGRMCode`, `puncturedGRMCode_eq_punctureAt`:
     $\mathrm{PGRM}_q(\ell, m)$ obtained from $\mathrm{GRM}_q(\ell, m)$
     (`TauCeti.reedMullerCode F (ℓ : ℤ) m`) by deleting $\mathbf{0}$ (`TauCeti.punctureAt`).
   * `pgrmDefiningSetSpec`, `pgrmGenPoly`, `pgrmCyclicCode`, and `definingSet_pgrmGenPoly`
     (Eq. 7 `\label{eqdef}`):
     $T(\mathrm{PGRM}_q(\ell, m)) = \{a \in [1, n-1] : \mathrm{wt}_q(a) < m(q - 1) - \ell\}$.
2. **Two-way Delsarte–Goethals–MacWilliams cyclic-to-evaluation identification (Eq. 7)**:
   * `pgrmCoordVec`, `pgrmCoordEquiv`: explicit polynomial-basis coordinate bijection
     $\iota : \mathrm{Fin}(q^m - 1) \simeq F^m \setminus \{\mathbf{0}\}$ sending $\iota(j)$ to the
     unique nonzero vector whose $\beta$-evaluation equals $\beta^j$.
   * `mem_pgrmCyclicCode_iff_exists_mvPolynomial`, `mem_pgrmCyclicCode_iff_mem_puncturedGRMCode`,
     and `map_puncturedGRMCode_eq_pgrmCyclicCode`: two-way linear-code identification between
     `puncturedGRMCode F ℓ m` and `pgrmCyclicCode F m β ℓ` along `pgrmCoordEquiv`.

## Main declarations

* `Papers.arxiv_2607_28741.puncturedGRMCode`, `Papers.arxiv_2607_28741.pgrmCyclicCode`
* `Papers.arxiv_2607_28741.definingSet_pgrmGenPoly`
* `Papers.arxiv_2607_28741.pgrmCoordEquiv`
* `Papers.arxiv_2607_28741.mem_pgrmCyclicCode_iff_exists_mvPolynomial`
* `Papers.arxiv_2607_28741.mem_pgrmCyclicCode_iff_mem_puncturedGRMCode`
* `Papers.arxiv_2607_28741.map_puncturedGRMCode_eq_pgrmCyclicCode`

## Source correspondence

* Section II-C (Equation (7) `\label{eqdef}`) of `arXiv:2607.28741v3`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_28741

open Finset Polynomial

private lemma two_le_pow {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) : 2 ≤ q ^ m := by
  calc 2 ≤ q ^ 1 := by simp [hq]
    _ ≤ q ^ m := Nat.pow_le_pow_right (by omega) hm

/-! ### 1. Punctured Generalized Reed–Muller codes and cyclic defining set (Section II-C) -/

/-- The coordinate restriction linear map from `(Fin m → F) → F` to `{x : Fin m → F // x ≠ 0} → F`
that deletes the coordinate indexed by $\mathbf{0} \in F^m$ (Section II-C). -/
def punctureZeroMap (F : Type*) [Semiring F] (m : ℕ) :
    ((Fin m → F) → F) →ₗ[F] ({x : Fin m → F // x ≠ 0} → F) where
  toFun c x := c x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `punctureZeroMap` at a nonzero vector `x`. -/
@[simp]
theorem punctureZeroMap_apply {F : Type*} [Semiring F] {m : ℕ} (c : (Fin m → F) → F)
    (x : {x : Fin m → F // x ≠ 0}) :
    punctureZeroMap F m c x = c x.1 := by rfl

/-- The punctured generalized Reed–Muller code $\mathrm{PGRM}_q(\ell, m)$ of order $\ell$, obtained
from $\mathrm{GRM}_q(\ell, m)$ (`TauCeti.reedMullerCode F (ℓ : ℤ) m`) by deleting the zero vector
$\mathbf{0} \in F^m$ (Section II-C). -/
noncomputable def puncturedGRMCode (F : Type*) [Field F] [Fintype F] (ℓ m : ℕ) :
    TauCeti.LinearCode F {x : Fin m → F // x ≠ 0} :=
  (TauCeti.reedMullerCode F (ℓ : ℤ) m).map (punctureZeroMap F m)

/-- Definitional expansion of `puncturedGRMCode`. -/
theorem puncturedGRMCode_def (F : Type*) [Field F] [Fintype F] (ℓ m : ℕ) :
    puncturedGRMCode F ℓ m = (TauCeti.reedMullerCode F (ℓ : ℤ) m).map (punctureZeroMap F m) := by
  rfl

/-- Identification of `puncturedGRMCode` with `TauCeti.punctureAt` at $\mathbf{0} \in F^m$. -/
theorem puncturedGRMCode_eq_punctureAt (F : Type*) [Field F] [Fintype F] (ℓ m : ℕ) :
    puncturedGRMCode F ℓ m = TauCeti.punctureAt (TauCeti.reedMullerCode F (ℓ : ℤ) m) 0 := by
  rw [puncturedGRMCode_def, TauCeti.punctureAt_def, TauCeti.puncture_def]
  rfl

/-- Characterization of codewords in $\mathrm{GRM}_q(\ell, m)$ via reduced polynomials of total
degree at most $\ell$. -/
theorem mem_reedMullerCode_iff_exists_reducedMvPoly {F : Type*} [Field F] [Fintype F]
    (ℓ m : ℕ) (c : (Fin m → F) → F) :
    c ∈ TauCeti.reedMullerCode F (ℓ : ℤ) m ↔
      ∃ f ∈ TauCeti.reducedMvPolySubmodule F m, f.totalDegree ≤ ℓ ∧
        c = fun x ↦ MvPolynomial.eval x f := by
  classical
  constructor
  · intro hc
    let f₀ := (TauCeti.reducedMvPolyEvalEquiv F m).symm c
    refine ⟨f₀.1, f₀.2, ?_, ?_⟩
    · let S : Submodule F (MvPolynomial (Fin m) F) :=
        { carrier := {p | p ∈ TauCeti.reducedMvPolySubmodule F m ∧ p.totalDegree ≤ ℓ}
          zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
          add_mem' := fun {p q} hp hq ↦
            ⟨Submodule.add_mem _ hp.1 hq.1,
              (MvPolynomial.totalDegree_add p q).trans (max_le hp.2 hq.2)⟩
          smul_mem' := fun a {p} hp ↦
            ⟨Submodule.smul_mem _ a hp.1, (MvPolynomial.totalDegree_smul_le a p).trans hp.2⟩ }
      have hmap_le : TauCeti.reedMullerCode F (ℓ : ℤ) m ≤
          S.map (TauCeti.evalFuncLinearMap F m) := by
        rw [TauCeti.reedMullerCode_def, Submodule.span_le]
        rintro _ ⟨i, hi, rfl⟩
        rcases TauCeti.mem_reducedExponentsLE_iff.mp hi with ⟨hilt, hisum⟩
        let d_i : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm i
        refine ⟨MvPolynomial.monomial d_i 1, ⟨?_, ?_⟩,
          TauCeti.evalFuncLinearMap_monomial_one F d_i⟩
        · rw [TauCeti.mem_reducedMvPolySubmodule_iff]
          intro d' hd' j
          have hd'_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd')
          subst hd'_eq
          exact hilt j
        · rw [MvPolynomial.totalDegree_monomial _ one_ne_zero,
            Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
          change (∑ j : Fin m, i j) ≤ ℓ
          exact_mod_cast hisum
      obtain ⟨p, ⟨hp_red, hp_deg⟩, hp_eval⟩ := hmap_le hc
      have hf₀_eq : f₀ = ⟨p, hp_red⟩ := by
        apply (TauCeti.reducedMvPolyEvalEquiv F m).injective
        ext x
        change TauCeti.reducedMvPolyEvalEquiv F m f₀ x =
          TauCeti.reducedMvPolyEvalEquiv F m ⟨p, hp_red⟩ x
        rw [LinearEquiv.apply_symm_apply, TauCeti.reducedMvPolyEvalEquiv_apply, ← hp_eval,
          TauCeti.evalFuncLinearMap_apply]
      rw [congrArg Subtype.val hf₀_eq]
      exact hp_deg
    · ext x
      exact (TauCeti.eval_reducedMvPolyEvalEquiv_symm F m c x).symm
  · rintro ⟨f, _, hf_deg, rfl⟩
    have hmem := TauCeti.eval_mem_reedMullerCode_of_totalDegree_le F hf_deg
    have heq : (fun x ↦ MvPolynomial.eval x f) = TauCeti.evalFuncLinearMap F m f := by
      ext x; exact (TauCeti.evalFuncLinearMap_apply F m f x).symm
    rwa [heq]

/-- Characterization of codewords in $\mathrm{PGRM}_q(\ell, m)$ as evaluations of multivariate
polynomials of total degree at most $\ell$ on $F^m \setminus \{\mathbf{0}\}$. -/
theorem mem_puncturedGRMCode_iff_exists_mvPolynomial {F : Type*} [Field F] [Fintype F]
    (ℓ m : ℕ) (c : {x : Fin m → F // x ≠ 0} → F) :
    c ∈ puncturedGRMCode F ℓ m ↔
      ∃ f : MvPolynomial (Fin m) F, f.totalDegree ≤ ℓ ∧
        c = fun x ↦ MvPolynomial.eval x.1 f := by
  rw [puncturedGRMCode, Submodule.mem_map]
  refine ⟨?_, ?_⟩
  · rintro ⟨cFull, hcFull, rfl⟩
    obtain ⟨f, _, hf_deg, rfl⟩ := (mem_reedMullerCode_iff_exists_reducedMvPoly ℓ m cFull).mp hcFull
    exact ⟨f, hf_deg, rfl⟩
  · rintro ⟨f, hf_deg, rfl⟩
    refine ⟨TauCeti.evalFuncLinearMap F m f,
      TauCeti.eval_mem_reedMullerCode_of_totalDegree_le F hf_deg, ?_⟩
    ext x; exact TauCeti.evalFuncLinearMap_apply F m f x.1

/-- Literal reduced-polynomial characterization of $\mathrm{PGRM}_q(\ell, m)$ (Section II-C):
a vector on $F^m \setminus \{\mathbf{0}\}$ belongs to $\mathrm{PGRM}_q(\ell, m)$ if and only if it
is the evaluation of a reduced polynomial $f \in \mathcal{P}_q(\ell, m)$ with
$\deg(f) \le \ell$. -/
theorem mem_puncturedGRMCode_iff_exists_reducedMvPoly {F : Type*} [Field F] [Fintype F]
    (ℓ m : ℕ) (c : {x : Fin m → F // x ≠ 0} → F) :
    c ∈ puncturedGRMCode F ℓ m ↔
      ∃ f ∈ TauCeti.reducedMvPolySubmodule F m, f.totalDegree ≤ ℓ ∧
        c = fun x ↦ MvPolynomial.eval x.1 f := by
  rw [puncturedGRMCode, Submodule.mem_map]
  refine ⟨?_, ?_⟩
  · rintro ⟨cFull, hcFull, rfl⟩
    obtain ⟨f, hf_red, hf_deg, rfl⟩ :=
      (mem_reedMullerCode_iff_exists_reducedMvPoly ℓ m cFull).mp hcFull
    exact ⟨f, hf_red, hf_deg, rfl⟩
  · rintro ⟨f, hf_red, hf_deg, rfl⟩
    exact ⟨fun x ↦ MvPolynomial.eval x f,
      (mem_reedMullerCode_iff_exists_reducedMvPoly ℓ m _).mpr ⟨f, hf_red, hf_deg, rfl⟩, rfl⟩

/-- The defining set specification of the cyclic punctured generalized Reed–Muller code
$\mathrm{PGRM}_q(\ell, m)$ of length $n = q^m - 1$ (Section II-C, Eq. 7 `\label{eqdef}`):
$$T(\mathrm{PGRM}_q(\ell, m)) = \{a : 1 \le a \le n - 1,\ \mathrm{wt}_q(a) < m(q - 1) - \ell\}.$$ -/
def pgrmDefiningSetSpec (q m ℓ : ℕ) : Finset ℕ :=
  (Finset.Ico 1 (q ^ m - 1)).filter fun a ↦ qWeight q m a < m * (q - 1) - ℓ

/-- Membership characterization for `pgrmDefiningSetSpec`. -/
@[simp]
theorem mem_pgrmDefiningSetSpec {q m ℓ a : ℕ} :
    a ∈ pgrmDefiningSetSpec q m ℓ ↔
      (1 ≤ a ∧ a < q ^ m - 1) ∧ qWeight q m a < m * (q - 1) - ℓ := by
  simp [pgrmDefiningSetSpec]

/-- Generator polynomial of the cyclic representation of $\mathrm{PGRM}_q(\ell, m)$ with respect to
a primitive element $\beta \in E$ (Section II-C, Eq. 7 `\label{eqdef}`). -/
noncomputable def pgrmGenPoly (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (m : ℕ) (β : E) (ℓ : ℕ) : F[X] :=
  lcmMinpolyPow F β (pgrmDefiningSetSpec (Fintype.card F) m ℓ)

/-- Definitional expansion of `pgrmGenPoly`. -/
theorem pgrmGenPoly_def (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (m : ℕ) (β : E) (ℓ : ℕ) :
    pgrmGenPoly F m β ℓ = lcmMinpolyPow F β (pgrmDefiningSetSpec (Fintype.card F) m ℓ) := by rfl

/-- The cyclic punctured generalized Reed–Muller code $\mathrm{PGRM}_q(\ell, m)$ of length
$n = q^m - 1$ with respect to $\beta \in E$ (Section II-C, Eq. 7 `\label{eqdef}`). -/
noncomputable def pgrmCyclicCode (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (m : ℕ) (β : E) (ℓ : ℕ) :
    TauCeti.LinearCode F (Fin (Fintype.card F ^ m - 1)) :=
  TauCeti.cyclicCodeOfGenPoly (Fintype.card F ^ m - 1) (pgrmGenPoly F m β ℓ)

/-- Definitional expansion of `pgrmCyclicCode`. -/
theorem pgrmCyclicCode_def (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (m : ℕ) (β : E) (ℓ : ℕ) :
    pgrmCyclicCode F m β ℓ =
      TauCeti.cyclicCodeOfGenPoly (Fintype.card F ^ m - 1) (pgrmGenPoly F m β ℓ) := by rfl

/-- The generator polynomial `pgrmGenPoly F m β ℓ` divides $X^{q^m - 1} - 1$. -/
theorem pgrmGenPoly_dvd_X_pow_sub_one {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {β : E} {m : ℕ} (hβ : IsPrimitiveRoot β (Fintype.card F ^ m - 1)) (ℓ : ℕ) :
    pgrmGenPoly F m β ℓ ∣ (X ^ (Fintype.card F ^ m - 1) - 1 : F[X]) :=
  lcm_minpoly_pow_dvd_X_pow_sub_one hβ (pgrmDefiningSetSpec (Fintype.card F) m ℓ)

/-- **Equation (7)**: The defining set of `pgrmCyclicCode F m β ℓ` with respect to
$\beta$ is
$$T(\mathrm{PGRM}_q(\ell, m)) = \{a : 1 \le a \le n - 1,\ \mathrm{wt}_q(a) < m(q - 1) - \ell\}.$$ -/
theorem definingSet_pgrmGenPoly {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {m : ℕ} (hm : 1 ≤ m) {β : E} (hβ : IsPrimitiveRoot β (Fintype.card F ^ m - 1)) (ℓ : ℕ) :
    definingSet (Fintype.card F ^ m - 1) β (pgrmGenPoly F m β ℓ) =
      pgrmDefiningSetSpec (Fintype.card F) m ℓ := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rw [pgrmGenPoly,
    definingSet_lcm_minpoly_pow hm hβ (fun a ha ↦ (mem_pgrmDefiningSetSpec.mp ha).1.2)]
  refine Subset.antisymm (fun x hx ↦ ?_) (fun a ha ↦ ?_)
  · rcases Finset.mem_biUnion.mp hx with ⟨a, haSpec, hxa⟩
    rcases mem_pgrmDefiningSetSpec.mp haSpec with ⟨⟨ha1, han⟩, hwt⟩
    obtain ⟨k, _, rfl⟩ := mem_cyclotomicCosetNat.mp hxa
    have hx_lt : (a * Fintype.card F ^ k) % (Fintype.card F ^ m - 1) < Fintype.card F ^ m - 1 :=
      lt_of_mem_cyclotomicCosetNat hq hm hxa
    have hx_pos : 1 ≤ (a * Fintype.card F ^ k) % (Fintype.card F ^ m - 1) := by
      have hcl_pos := pos_cosetLeader_of_pos hq hm ha1 han
      have hcl_le := cosetLeader_le_of_mem hxa
      omega
    have hwt_eq : qWeight (Fintype.card F) m
        ((a * Fintype.card F ^ k) % (Fintype.card F ^ m - 1)) = qWeight (Fintype.card F) m a :=
      qWeight_mul_pow_mod hq hm han k
    exact mem_pgrmDefiningSetSpec.mpr ⟨⟨hx_pos, hx_lt⟩, hwt_eq.symm ▸ hwt⟩
  · have han : a < Fintype.card F ^ m - 1 := (mem_pgrmDefiningSetSpec.mp ha).1.2
    exact Finset.mem_biUnion.mpr ⟨a, ha, self_mem_cyclotomicCosetNat hm han⟩

/-! ### 2. Two-Way Delsarte–Goethals–MacWilliams Identification (Section II-C, Eq. 7) -/

/-- For a finite field $F$ ($q = |F|$), $m \ge 1$, and a primitive $(q^m - 1)$-st root of unity
$\beta \in E$, the minimal polynomial of $\beta$ over $F$ has degree $m$. -/
lemma natDegree_minpoly_of_isPrimitiveRoot_pow_sub_one {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {m : ℕ} (hm : 1 ≤ m) {β : E}
    (hβ : IsPrimitiveRoot β (Fintype.card F ^ m - 1)) :
    (minpoly F β).natDegree = m := by
  classical
  set q := Fintype.card F
  set n := q ^ m - 1
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hpow : 2 ≤ q ^ m := two_le_pow hq hm
  have : NeZero n := ⟨by omega⟩
  set g := minpoly F β; set d := g.natDegree
  have hint : IsIntegral F β := by simpa using isIntegral_pow_of_isPrimitiveRoot (F := F) hβ 1
  have hg_mon : g.Monic := minpoly.monic hint
  have hd_pos : 0 < d := minpoly.natDegree_pos hint
  have : NeZero d := ⟨by omega⟩
  let ψ : (Fin d → F) →ₗ[F] E :=
    (Polynomial.aeval β).toLinearMap.comp (TauCeti.codewordToPoly (R := F) (n := d))
  have hψ_inj : Function.Injective ψ := fun v w hvw ↦ by
    have hsub : Polynomial.aeval β (TauCeti.codewordToPoly (v - w)) = 0 := by
      rw [map_sub, map_sub]; exact sub_eq_zero.mpr hvw
    have hdvd : g ∣ TauCeti.codewordToPoly (v - w) := minpoly.dvd F β hsub
    have hdeg_lt := TauCeti.natDegree_codewordToPoly_lt (v - w)
    by_contra hne
    have hpoly_ne : TauCeti.codewordToPoly (v - w) ≠ 0 := fun h0 ↦
      sub_ne_zero.mpr hne (TauCeti.codewordToPoly_injective (by simpa using h0))
    have hle := Polynomial.natDegree_le_of_dvd hdvd hpoly_ne
    omega
  let Rβ : Finset E := Finset.univ.image ψ
  have hcard_Rβ : #Rβ = q ^ d := by
    rw [Finset.card_image_of_injective _ hψ_inj, Finset.card_univ, Fintype.card_pi,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h_aeval_mem : ∀ p : F[X], Polynomial.aeval β p ∈ Rβ := fun p ↦ by
    let r := p %ₘ g
    have hr_deg : r.degree < (d : WithBot ℕ) := by
      rw [← Polynomial.degree_eq_natDegree hg_mon.ne_zero]
      exact Polynomial.degree_modByMonic_lt p hg_mon
    have hdiv : p = g * (p /ₘ g) + r :=
      (Polynomial.modByMonic_add_div p g).symm.trans (add_comm _ _)
    have hev : Polynomial.aeval β p = Polynomial.aeval β r := by
      conv_lhs => rw [hdiv]; rw [map_add, map_mul, minpoly.aeval, zero_mul, zero_add]
    rw [hev, ← TauCeti.codewordToPoly_polyToCodeword_of_degree_lt hr_deg]
    exact Finset.mem_image_of_mem ψ (Finset.mem_univ (TauCeti.polyToCodeword d r))
  let Sβ : Finset E := insert 0 ((Finset.range n).image fun k : ℕ ↦ β ^ k)
  have h0_not_mem : (0 : E) ∉ (Finset.range n).image (fun k : ℕ ↦ β ^ k) := by
    rw [Finset.mem_image]; rintro ⟨k, _, hk⟩
    exact pow_ne_zero k (hβ.ne_zero (NeZero.ne n)) hk
  have hinj_pow : Set.InjOn (fun k : ℕ ↦ β ^ k) (Finset.range n : Set ℕ) :=
    fun i hi j hj hij ↦ hβ.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
  have hcard_Sβ : #Sβ = q ^ m := by
    rw [Finset.card_insert_of_notMem h0_not_mem, Finset.card_image_of_injOn hinj_pow,
      Finset.card_range]; dsimp [n]; omega
  have hS_sub_R : Sβ ⊆ Rβ := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · simpa using h_aeval_mem 0
    · rcases Finset.mem_image.mp hx' with ⟨k, _, rfl⟩; simpa using h_aeval_mem (X ^ k)
  have hqm_le_qd : q ^ m ≤ q ^ d := by
    rw [← hcard_Sβ, ← hcard_Rβ]; exact Finset.card_le_card hS_sub_R
  let K := IntermediateField.adjoin F ({β} : Set E)
  have : FiniteDimensional F K :=
    IntermediateField.finiteDimensional_adjoin fun x hx ↦ by
      rw [Set.mem_singleton_iff.mp hx]; exact hint
  let βK : K := ⟨β, IntermediateField.mem_adjoin_simple_self F β⟩
  have hβK_pow : βK ^ (q ^ m) = βK := by
    ext; push_cast; rw [show q ^ m = n + 1 by omega, pow_succ, hβ.pow_eq_one, one_mul]
  let σ : K →ₐ[F] K := (FiniteField.frobeniusAlgEquivOfAlgebraic F K ^ m).toAlgHom
  have hσ_apply : ∀ z : K, σ z = z ^ (q ^ m) := fun z ↦ by
    change ((FiniteField.frobeniusAlgEquivOfAlgebraic F K ^ m) z) = z ^ (q ^ m)
    rw [AlgEquiv.coe_pow]
    exact congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate (K := F) (L := K) m) z
  have hR_roots : Rβ ⊆ (X ^ (q ^ m) - X : E[X]).roots.toFinset := fun z hz ↦ by
    rcases Finset.mem_image.mp hz with ⟨v, _, rfl⟩
    let p := TauCeti.codewordToPoly v
    have hp_eq : Polynomial.aeval β p = (IntermediateField.val K) (Polynomial.aeval βK p) := by
      rw [← Polynomial.aeval_algHom_apply]; rfl
    have hzK : (Polynomial.aeval βK p) ^ (q ^ m) = Polynomial.aeval βK p := by
      rw [← hσ_apply, ← Polynomial.aeval_algHom_apply, hσ_apply, hβK_pow]
    have hz_pow : (Polynomial.aeval β p) ^ (q ^ m) = Polynomial.aeval β p := by
      rw [hp_eq, ← map_pow, hzK]
    have hpoly_ne : (X ^ (q ^ m) - X : E[X]) ≠ 0 := Polynomial.X_pow_sub_X_ne_zero (by omega)
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    exact sub_eq_zero.mpr hz_pow
  have hqd_le_qm : q ^ d ≤ q ^ m := by
    rw [← hcard_Rβ]
    calc #Rβ ≤ #((X ^ (q ^ m) - X : E[X]).roots.toFinset) := Finset.card_le_card hR_roots
      _ ≤ Multiset.card (X ^ (q ^ m) - X : E[X]).roots := Multiset.toFinset_card_le _
      _ ≤ (X ^ (q ^ m) - X : E[X]).natDegree := Polynomial.card_roots' _
      _ ≤ q ^ m := by
        have h1 : (X ^ (q ^ m) : E[X]).natDegree ≤ q ^ m := by rw [Polynomial.natDegree_X_pow]
        have h2 : (X : E[X]).natDegree ≤ q ^ m := by rw [Polynomial.natDegree_X]; omega
        exact (Polynomial.natDegree_sub_le _ _).trans (max_le h1 h2)
  exact Nat.pow_right_injective hq (le_antisymm hqd_le_qm hqm_le_qd)

/-- The polynomial-basis coordinate vector in $F^m$ of $\beta^k \in E$, obtained by reducing
$X^k \in F[X]$ modulo $\mathrm{minpoly}_F(\beta)$ (Section II-C). -/
noncomputable def pgrmCoordVec (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    (m : ℕ) (β : E) (k : ℕ) : Fin m → F :=
  TauCeti.polyToCodeword m ((X ^ k : F[X]) %ₘ minpoly F β)

/-- Definitional expansion of `pgrmCoordVec`. -/
theorem pgrmCoordVec_def (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    (m : ℕ) (β : E) (k : ℕ) :
    pgrmCoordVec F m β k = TauCeti.polyToCodeword m ((X ^ k : F[X]) %ₘ minpoly F β) := by rfl

/-- Evaluating the polynomial of `pgrmCoordVec F m β k` at $\beta$ recovers $\beta^k$. -/
@[simp]
theorem aeval_codewordToPoly_pgrmCoordVec {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {m : ℕ} (hm : 1 ≤ m) {β : E}
    (hβ : IsPrimitiveRoot β (Fintype.card F ^ m - 1)) (k : ℕ) :
    Polynomial.aeval β (TauCeti.codewordToPoly (pgrmCoordVec F m β k)) = β ^ k := by
  have hpow : 2 ≤ Fintype.card F ^ m := two_le_pow Fintype.one_lt_card hm
  have : NeZero (Fintype.card F ^ m - 1) := ⟨by omega⟩
  have hint : IsIntegral F β := by simpa using isIntegral_pow_of_isPrimitiveRoot (F := F) hβ 1
  have hg_mon : (minpoly F β).Monic := minpoly.monic hint
  have hdeg_min : (minpoly F β).natDegree = m :=
    natDegree_minpoly_of_isPrimitiveRoot_pow_sub_one hm hβ
  let r := (X ^ k : F[X]) %ₘ minpoly F β
  have hr_deg : r.degree < (m : WithBot ℕ) := by
    rw [← hdeg_min, ← Polynomial.degree_eq_natDegree hg_mon.ne_zero]
    exact Polynomial.degree_modByMonic_lt (X ^ k) hg_mon
  have hdiv : (X ^ k : F[X]) = minpoly F β * ((X ^ k) /ₘ minpoly F β) + r :=
    (Polynomial.modByMonic_add_div (X ^ k) (minpoly F β)).symm.trans (add_comm _ _)
  rw [pgrmCoordVec_def, TauCeti.codewordToPoly_polyToCodeword_of_degree_lt hr_deg]
  have hev : Polynomial.aeval β (X ^ k : F[X]) = Polynomial.aeval β r := by
    conv_lhs => rw [hdiv]
    rw [map_add, map_mul, minpoly.aeval, zero_mul, zero_add]
  simpa using hev.symm

/-- For every $k \in \mathbb{N}$, `pgrmCoordVec F m β k` is a nonzero vector in $F^m$. -/
theorem pgrmCoordVec_ne_zero {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {m : ℕ} (hm : 1 ≤ m) {β : E} (hβ : IsPrimitiveRoot β (Fintype.card F ^ m - 1)) (k : ℕ) :
    pgrmCoordVec F m β k ≠ 0 := fun h0 ↦ by
  have hpow : 2 ≤ Fintype.card F ^ m := two_le_pow Fintype.one_lt_card hm
  have : NeZero (Fintype.card F ^ m - 1) := ⟨by omega⟩
  have hev := aeval_codewordToPoly_pgrmCoordVec hm hβ k
  rw [h0, map_zero, map_zero] at hev
  exact pow_ne_zero k (hβ.ne_zero (NeZero.ne _)) hev.symm

/-- Canonical coordinate bijection
$\iota : \mathrm{Fin}(q^m - 1) \simeq F^m \setminus \{\mathbf{0}\}$ sending
$j \mapsto \mathrm{pgrmCoordVec}\ F\ m\ \beta\ j$, under which evaluating at $\beta$ identifies
$\iota(j)$ with $\beta^j$ (Section II-C). -/
noncomputable def pgrmCoordEquiv (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] {m : ℕ} (hm : 1 ≤ m) {β : E}
    (hβ : IsPrimitiveRoot β (Fintype.card F ^ m - 1)) :
    Fin (Fintype.card F ^ m - 1) ≃ {x : Fin m → F // x ≠ 0} := by
  classical
  let f : Fin (Fintype.card F ^ m - 1) → {x : Fin m → F // x ≠ 0} :=
    fun j ↦ ⟨pgrmCoordVec F m β (j : ℕ), pgrmCoordVec_ne_zero hm hβ (j : ℕ)⟩
  have hf_inj : Function.Injective f := fun j₁ j₂ h ↦ by
    have hpow : 2 ≤ Fintype.card F ^ m := two_le_pow Fintype.one_lt_card hm
    have : NeZero (Fintype.card F ^ m - 1) := ⟨by omega⟩
    have h1 := congrArg (fun x : {x : Fin m → F // x ≠ 0} ↦
      Polynomial.aeval β (TauCeti.codewordToPoly x.1)) h
    dsimp [f] at h1
    rw [aeval_codewordToPoly_pgrmCoordVec hm hβ, aeval_codewordToPoly_pgrmCoordVec hm hβ] at h1
    exact Fin.ext (hβ.pow_inj j₁.2 j₂.2 h1)
  have hcard_zero : Fintype.card {x : Fin m → F // x = 0} = 1 := by
    rw [Fintype.card_of_subtype ({0} : Finset (Fin m → F)) (by simp)]; rfl
  have hcard_eq : Fintype.card (Fin (Fintype.card F ^ m - 1)) =
      Fintype.card {x : Fin m → F // x ≠ 0} := by
    rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, hcard_zero]
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩)

/-- Underlying vector of `pgrmCoordEquiv F hm hβ j`. -/
@[simp]
theorem pgrmCoordEquiv_coe {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {m : ℕ} (hm : 1 ≤ m) {β : E} (hβ : IsPrimitiveRoot β (Fintype.card F ^ m - 1))
    (j : Fin (Fintype.card F ^ m - 1)) :
    (pgrmCoordEquiv F hm hβ j).1 = pgrmCoordVec F m β (j : ℕ) := by
  simp [pgrmCoordEquiv]

/-- Evaluating the polynomial of `(pgrmCoordEquiv F hm hβ j).1` at $\beta$ recovers $\beta^j$. -/
theorem aeval_codewordToPoly_pgrmCoordEquiv {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {m : ℕ} (hm : 1 ≤ m) {β : E}
    (hβ : IsPrimitiveRoot β (Fintype.card F ^ m - 1))
    (j : Fin (Fintype.card F ^ m - 1)) :
    Polynomial.aeval β (TauCeti.codewordToPoly (pgrmCoordEquiv F hm hβ j).1) = β ^ (j : ℕ) := by
  rw [pgrmCoordEquiv_coe, aeval_codewordToPoly_pgrmCoordVec hm hβ]

/-- Orthogonality of character sums $\sum_{a=0}^{n-1} \beta^{a(n - i + j)}$ for a primitive $n$-th
root of unity $\beta \in E$. -/
lemma sum_pow_eq_ite_of_isPrimitiveRoot {n : ℕ} {E : Type*} [Field E]
    {β : E} (hβ : IsPrimitiveRoot β n) {i j : ℕ} (hi : i < n) (hj : j < n) :
    (∑ a ∈ Finset.range n, β ^ (a * (n - i + j))) = if i = j then (n : E) else 0 := by
  have hterm : ∀ a ∈ Finset.range n, β ^ (a * (n - i + j)) = (β ^ (n - i + j)) ^ a :=
    fun a _ ↦ by rw [← pow_mul, mul_comm]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hij
  · subst hij
    rw [show β ^ (n - i + i) = 1 by rw [Nat.sub_add_cancel (le_of_lt hi), hβ.pow_eq_one]]
    simp
  · set γ := β ^ (n - i + j)
    have hγ1 : γ ≠ 1 := fun h1 ↦ by
      obtain ⟨k, hk⟩ := hβ.dvd_of_pow_eq_one (n - i + j) h1
      have hk1 : k = 1 := by
        have hpos : 0 < n - i + j := by omega
        have hlt : n - i + j < n * 2 := by omega
        rcases eq_or_ne k 0 with rfl | hk0; · omega
        · have : k < 2 := by nlinarith
          omega
      rw [hk1, mul_one] at hk; omega
    have hmul : (γ - 1) * ∑ a ∈ Finset.range n, γ ^ a = 0 := by
      rw [mul_comm, geom_sum_mul, ← pow_mul, mul_comm _ n, pow_mul, hβ.pow_eq_one, one_pow,
        sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hγ1)

private def mapCoeffMvPoly {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    (π : E →ₗ[F] F) {m : ℕ} (P : MvPolynomial (Fin m) E) : MvPolynomial (Fin m) F :=
  ∑ d ∈ P.support, MvPolynomial.monomial d (π (P.coeff d))

private lemma totalDegree_mapCoeffMvPoly_le {F E : Type*} [CommSemiring F] [CommSemiring E]
    [Algebra F E] (π : E →ₗ[F] F) {m : ℕ} (P : MvPolynomial (Fin m) E) :
    (mapCoeffMvPoly π P).totalDegree ≤ P.totalDegree := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd ↦ ?_)
  exact (MvPolynomial.totalDegree_monomial_le d (π (P.coeff d))).trans
    (MvPolynomial.le_totalDegree hd)

private lemma eval_mapCoeffMvPoly {F E : Type*} [CommSemiring F] [CommSemiring E]
    [Algebra F E] (π : E →ₗ[F] F) {m : ℕ} (P : MvPolynomial (Fin m) E) (x : Fin m → F) :
    MvPolynomial.eval x (mapCoeffMvPoly π P) =
      π (MvPolynomial.eval (fun r ↦ algebraMap F E (x r)) P) := by
  classical
  dsimp [mapCoeffMvPoly]
  rw [map_sum, MvPolynomial.eval_eq', map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [MvPolynomial.eval_monomial,
    Finsupp.prod_fintype d (fun i e ↦ x i ^ e) (fun _ ↦ pow_zero _)]
  have hprod : (∏ i : Fin m, algebraMap F E (x i) ^ d i) =
      algebraMap F E (∏ i : Fin m, x i ^ d i) := by
    simp
  rw [hprod, mul_comm (P.coeff d), ← Algebra.smul_def, π.map_smul, smul_eq_mul, mul_comm]

private lemma sum_eval_algebraMap_eq_zero_of_totalDegree_lt {F K : Type*} [Field F] [Fintype F]
    [CommRing K] [Algebra F K] {m : ℕ} {P : MvPolynomial (Fin m) K}
    (hP : P.totalDegree < m * (Fintype.card F - 1)) :
    (∑ v : Fin m → F, MvPolynomial.eval (fun r ↦ algebraMap F K (v r)) P) = 0 := by
  classical
  simp_rw [MvPolynomial.eval_eq']
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  rw [← Finset.mul_sum]
  have hdeg_d : (∑ i : Fin m, d i) < m * (Fintype.card F - 1) := by
    have hd_le : d.sum (fun _ e ↦ e) ≤ P.totalDegree := MvPolynomial.le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hd_le
    exact hd_le.trans_lt hP
  have hex_lt : ∃ i₀ : Fin m, d i₀ < Fintype.card F - 1 := by
    by_contra hall
    push Not at hall
    have hge : m * (Fintype.card F - 1) ≤ ∑ i : Fin m, d i := by
      calc m * (Fintype.card F - 1) = ∑ _i : Fin m, (Fintype.card F - 1) := by simp
        _ ≤ ∑ i : Fin m, d i := Finset.sum_le_sum fun i _ ↦ hall i
    omega
  obtain ⟨i₀, hi₀⟩ := hex_lt
  have hsum_F : (∑ v : Fin m → F, ∏ i : Fin m, v i ^ d i) = 0 := by
    rw [← Fintype.prod_sum (fun (i : Fin m) (y : F) ↦ y ^ d i)]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀)
      (FiniteField.sum_pow_lt_card_sub_one F (d i₀) hi₀)
  have hcast : (∑ v : Fin m → F, ∏ i : Fin m, algebraMap F K (v i) ^ d i) =
      algebraMap F K (∑ v : Fin m → F, ∏ i : Fin m, v i ^ d i) := by
    simp
  rw [hcast, hsum_F, map_zero, mul_zero]

/-- **Delsarte–Goethals–MacWilliams Two-Way Polynomial Characterization (Section II-C, Eq. 7
`\label{eqdef}`)**:
For a finite field $F$ ($q = |F|$), $m \ge 1$, a primitive $(q^m - 1)$-st root of unity
$\beta \in E$, $\ell \in \mathbb{N}$, and $c : \mathrm{Fin}(q^m - 1) \to F$,
$c \in \mathrm{pgrmCyclicCode}\ F\ m\ \beta\ \ell$ if and only if there exists a multivariate
polynomial $f \in F[x_0, \dots, x_{m-1}]$ of total degree $\deg(f) \le \ell$ such that
$c_j = f(\iota(j))$ for all $j \in \mathrm{Fin}(q^m - 1)$, where
$\iota = \mathrm{pgrmCoordEquiv}\ F\ hm\ h\beta$. -/
theorem mem_pgrmCyclicCode_iff_exists_mvPolynomial {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {m : ℕ} (hm : 1 ≤ m) {β : E}
    (hβ : IsPrimitiveRoot β (Fintype.card F ^ m - 1)) (ℓ : ℕ)
    (c : Fin (Fintype.card F ^ m - 1) → F) :
    c ∈ pgrmCyclicCode F m β ℓ ↔
      ∃ f : MvPolynomial (Fin m) F, f.totalDegree ≤ ℓ ∧
        ∀ j : Fin (Fintype.card F ^ m - 1),
          c j = MvPolynomial.eval (pgrmCoordEquiv F hm hβ j).1 f := by
  classical
  let q := Fintype.card F; let n := q ^ m - 1
  let ι := pgrmCoordEquiv F hm hβ
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hpow : 2 ≤ q ^ m := two_le_pow hq hm
  have : NeZero n := ⟨by omega⟩; have : NeZero m := ⟨by omega⟩
  let K := IntermediateField.adjoin F ({β} : Set E)
  have hint : IsIntegral F β := by simpa using isIntegral_pow_of_isPrimitiveRoot (F := F) hβ 1
  have : FiniteDimensional F K :=
    IntermediateField.finiteDimensional_adjoin fun x hx ↦ by
      rw [Set.mem_singleton_iff.mp hx]; exact hint
  let βK : K := ⟨β, IntermediateField.mem_adjoin_simple_self F β⟩
  have hβK : IsPrimitiveRoot βK n :=
    ⟨by ext; exact hβ.pow_eq_one, fun l hl ↦ hβ.dvd_of_pow_eq_one l (congrArg Subtype.val hl)⟩
  let ψ : (Fin m → F) →ₗ[F] K :=
    (Polynomial.aeval βK).toLinearMap.comp (TauCeti.codewordToPoly (R := F) (n := m))
  have hψ_ι : ∀ j : Fin n, ψ (ι j).1 = βK ^ (j : ℕ) := fun j ↦ by
    apply Subtype.ext
    have halg : (IntermediateField.val K)
        (Polynomial.aeval βK (TauCeti.codewordToPoly (ι j).1)) =
          Polynomial.aeval β (TauCeti.codewordToPoly (ι j).1) := by
      rw [← Polynomial.aeval_algHom_apply]; rfl
    exact halg.trans (aeval_codewordToPoly_pgrmCoordEquiv hm hβ j)
  let L : ℕ → MvPolynomial (Fin m) K := fun k ↦
    ∑ r : Fin m, MvPolynomial.C ((βK ^ (r : ℕ)) ^ (q ^ k)) * MvPolynomial.X r
  have hL_deg : ∀ k : ℕ, (L k).totalDegree ≤ 1 := fun k ↦ by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun r _ ↦ ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X]
  have hL_eval : ∀ (k : ℕ) (v : Fin m → F),
      MvPolynomial.eval (fun r ↦ algebraMap F K (v r)) (L k) = (ψ v) ^ (q ^ k) := fun k v ↦ by
    let σ : K →ₐ[F] K := (FiniteField.frobeniusAlgEquivOfAlgebraic F K ^ k).toAlgHom
    have hσ_apply : ∀ z : K, σ z = z ^ (q ^ k) := fun z ↦ by
      change ((FiniteField.frobeniusAlgEquivOfAlgebraic F K ^ k) z) = z ^ (q ^ k)
      rw [AlgEquiv.coe_pow]
      exact congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate (K := F) (L := K) k) z
    have hψ_sum : ψ v = ∑ r : Fin m, algebraMap F K (v r) * βK ^ (r : ℕ) :=
      TauCeti.aeval_codewordToPoly v βK
    rw [hψ_sum, ← hσ_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hsmul : algebraMap F K (v r) * βK ^ (r : ℕ) = v r • βK ^ (r : ℕ) :=
      (Algebra.smul_def (v r) (βK ^ (r : ℕ))).symm
    rw [hsmul, map_smul, Algebra.smul_def, hσ_apply, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, mul_comm]
  let M : ℕ → MvPolynomial (Fin m) K := fun a ↦
    ∏ i : Fin m, (L (m - 1 - (i : ℕ))) ^ (qAdicVec q m a i)
  have hM_deg : ∀ a : ℕ, (M a).totalDegree ≤ qWeight q m a := fun a ↦ by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    rw [qWeight_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc
      ((L (m - 1 - (i : ℕ))) ^ (qAdicVec q m a i)).totalDegree
          ≤ qAdicVec q m a i * (L (m - 1 - (i : ℕ))).totalDegree :=
            MvPolynomial.totalDegree_pow _ _
      _ ≤ qAdicVec q m a i * 1 := Nat.mul_le_mul_left _ (hL_deg _)
      _ = qAdicVec q m a i := mul_one _
  have hM_eval : ∀ {a : ℕ} (ha : a < q ^ m) (v : Fin m → F),
      MvPolynomial.eval (fun r ↦ algebraMap F K (v r)) (M a) = (ψ v) ^ a := fun {a} ha v ↦ by
    dsimp [M]
    rw [map_prod]
    have hprod_eq : (∏ i : Fin m,
        MvPolynomial.eval (fun r ↦ algebraMap F K (v r))
          (L (m - 1 - (i : ℕ)) ^ qAdicVec q m a i)) =
        ∏ i : Fin m, (ψ v) ^ (qAdicVec q m a i * q ^ (m - 1 - (i : ℕ))) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [map_pow, hL_eval, ← pow_mul, mul_comm]
    rw [hprod_eq, Finset.prod_pow_eq_pow_sum, ← vecToNat_def, vecToNat_qAdicVec ha]
  constructor
  · intro hc
    have hT_c : ∀ b ∈ pgrmDefiningSetSpec q m ℓ,
        Polynomial.aeval (βK ^ b) (TauCeti.codewordToPoly c) = 0 := fun b hb ↦ by
      rw [← definingSet_pgrmGenPoly hm hβ ℓ, mem_definingSet] at hb
      obtain ⟨q_poly, hq_poly⟩ := TauCeti.mem_cyclicCodeOfGenPoly.mp hc
      have hrootE : Polynomial.aeval (β ^ b) (TauCeti.codewordToPoly c) = 0 := by
        rw [hq_poly, map_mul, hb.2, zero_mul]
      have halg : (IntermediateField.val K)
          (Polynomial.aeval (βK ^ b) (TauCeti.codewordToPoly c)) =
            Polynomial.aeval (β ^ b) (TauCeti.codewordToPoly c) := by
        rw [← Polynomial.aeval_algHom_apply]; rfl
      exact Subtype.ext (halg.trans hrootE)
    let p : ℕ → K := fun a ↦ -Polynomial.aeval (βK ^ (n - a)) (TauCeti.codewordToPoly c)
    have hn_cast : (n : K) = -1 := by
      have hq_cast : (q : F) = 0 := FiniteField.cast_card_eq_zero (K := F)
      have hqm_cast : ((q ^ m : ℕ) : F) = 0 := by rw [Nat.cast_pow, hq_cast, zero_pow (by omega)]
      have hn_F : (n : F) = -1 := by
        dsimp [n]; rw [Nat.cast_sub (by omega), hqm_cast, zero_sub, Nat.cast_one]
      simpa using congrArg (algebraMap F K) hn_F
    have hc_fourier : ∀ j : Fin n, algebraMap F K (c j) =
        ∑ a ∈ (Finset.range n).filter (fun a ↦ qWeight q m a ≤ ℓ), p a * (βK ^ (j : ℕ)) ^ a := by
      intro j
      have hsum_all : ∑ a ∈ Finset.range n, p a * (βK ^ (j : ℕ)) ^ a = algebraMap F K (c j) := by
        dsimp [p]
        simp_rw [neg_mul, Finset.sum_neg_distrib, TauCeti.aeval_codewordToPoly, Finset.sum_mul]
        rw [Finset.sum_comm]
        have hinner : ∀ i : Fin n,
            (∑ x ∈ Finset.range n,
                algebraMap F K (c i) * (βK ^ (n - x)) ^ (i : ℕ) * (βK ^ (j : ℕ)) ^ x) =
              algebraMap F K (c i) * if (i : ℕ) = (j : ℕ) then (n : K) else 0 := fun i ↦ by
          simp_rw [mul_assoc]
          rw [← Finset.mul_sum, ← sum_pow_eq_ite_of_isPrimitiveRoot hβK i.2 j.2]
          congr 1; refine Finset.sum_congr rfl fun a ha ↦ ?_
          have han : a < n := Finset.mem_range.mp ha
          rw [← pow_mul, ← pow_mul, ← pow_add]
          have hmod : ((n - a) * (i : ℕ) + (j : ℕ) * a) % n =
              (a * (n - (i : ℕ) + (j : ℕ))) % n := by
            have h1 : (n - a) * (i : ℕ) + (j : ℕ) * a + a * n =
                (i : ℕ) * n + a * (n - (i : ℕ) + (j : ℕ)) := by
              zify [le_of_lt han, le_of_lt i.2]; ring
            have h2 := congrArg (· % n) h1
            rwa [Nat.add_mul_mod_self_right, Nat.mul_add_mod_self_right] at h2
          have hpow_mod : ∀ k : ℕ, βK ^ k = βK ^ (k % n) := fun k ↦ by
            conv_lhs => rw [← Nat.div_add_mod k n]
            rw [pow_add, pow_mul, hβK.pow_eq_one, one_pow, one_mul]
          rw [hpow_mod ((n - a) * (i : ℕ) + (j : ℕ) * a),
            hpow_mod (a * (n - (i : ℕ) + (j : ℕ))), hmod]
        simp_rw [hinner]
        rw [Finset.sum_eq_single j (fun i _ hij ↦ by
          have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h); simp [hne])
          (fun hj_not ↦ absurd (Finset.mem_univ j) hj_not)]
        simp [hn_cast]
      rw [← hsum_all]
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun a ha hnot ↦ ?_).symm
      rw [Finset.mem_filter] at hnot
      have han : a < n := Finset.mem_range.mp ha
      have hgt : ℓ < qWeight q m a := Nat.lt_of_not_ge (not_and.mp hnot ha)
      have ha_pos : 1 ≤ a := by
        by_contra ha0
        have ha_eq : a = 0 := by omega
        rw [ha_eq, qWeight_zero] at hgt; omega
      have hsub_mem : n - a ∈ pgrmDefiningSetSpec q m ℓ := by
        refine mem_pgrmDefiningSetSpec.mpr ⟨⟨by dsimp [n]; omega, by dsimp [n]; omega⟩, ?_⟩
        rw [qWeight_sub_pow_sub_one (by omega) (le_of_lt han)]
        have hle_max : qWeight q m a ≤ m * (q - 1) := by
          rw [qWeight_def]
          calc
            ∑ i : Fin m, qAdicVec q m a i ≤ ∑ _i : Fin m, (q - 1) :=
              Finset.sum_le_sum fun i _ ↦
                Nat.le_sub_one_of_lt (isQAdicVec_iff.mp (isQAdicVec_qAdicVec (by omega) a) i)
            _ = m * (q - 1) := by simp
        omega
      dsimp [p]; rw [hT_c (n - a) hsub_mem, neg_zero, zero_mul]
    let FK : MvPolynomial (Fin m) K :=
      ∑ a ∈ (Finset.range n).filter (fun a ↦ qWeight q m a ≤ ℓ),
        MvPolynomial.C (p a) * M a
    have hFK_deg : FK.totalDegree ≤ ℓ := by
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha ↦ ?_)
      have hwt : qWeight q m a ≤ ℓ := (Finset.mem_filter.mp ha).2
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (hM_deg a).trans hwt
    have hFK_eval : ∀ j : Fin n,
        MvPolynomial.eval (fun r ↦ algebraMap F K ((ι j).1 r)) FK = algebraMap F K (c j) := by
      intro j
      rw [hc_fourier j]
      dsimp [FK]
      rw [map_sum]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have han : a < q ^ m := lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
        (Nat.sub_le _ _)
      rw [map_mul, MvPolynomial.eval_C, hM_eval han, hψ_ι]
    have halg_ker : LinearMap.ker (Algebra.linearMap F K) = ⊥ :=
      LinearMap.ker_eq_bot.mpr (algebraMap F K).injective
    obtain ⟨π, hπ_id⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap F K) halg_ker
    have hπ_apply : ∀ y : F, π (algebraMap F K y) = y := fun y ↦
      congrFun (congrArg DFunLike.coe hπ_id) y
    let f : MvPolynomial (Fin m) F := mapCoeffMvPoly π FK
    refine ⟨f, (totalDegree_mapCoeffMvPoly_le π FK).trans hFK_deg, fun j ↦ ?_⟩
    rw [eval_mapCoeffMvPoly π FK (ι j).1, hFK_eval j, hπ_apply]
  · rintro ⟨f, hf_deg, hcf⟩
    rw [pgrmCyclicCode_def, TauCeti.mem_cyclicCodeOfGenPoly,
      dvd_iff_definingSet_subset hβ (pgrmGenPoly_dvd_X_pow_sub_one hβ ℓ),
      definingSet_pgrmGenPoly hm hβ ℓ]
    intro b hb
    rcases mem_pgrmDefiningSetSpec.mp hb with ⟨⟨hb1, hbn⟩, hwt⟩
    refine mem_definingSet.mpr ⟨hbn, ?_⟩
    have halg : Polynomial.aeval (β ^ b) (TauCeti.codewordToPoly c) =
        (IntermediateField.val K) (Polynomial.aeval (βK ^ b) (TauCeti.codewordToPoly c)) := by
      rw [← Polynomial.aeval_algHom_apply]; rfl
    rw [halg]
    suffices h0 : Polynomial.aeval (βK ^ b) (TauCeti.codewordToPoly c) = 0 by
      rw [h0, map_zero]
    rw [TauCeti.aeval_codewordToPoly]
    have hterm : ∀ j : Fin n,
        algebraMap F K (c j) * (βK ^ b) ^ (j : ℕ) =
          algebraMap F K (MvPolynomial.eval (ι j).1 f) * (ψ (ι j).1) ^ b := fun j ↦ by
      rw [hcf j, hψ_ι j, ← pow_mul, ← pow_mul, mul_comm b]
    simp_rw [hterm]
    rw [Equiv.sum_comp ι (fun x : {x : Fin m → F // x ≠ 0} ↦
      algebraMap F K (MvPolynomial.eval x.1 f) * ψ x.1 ^ b)]
    have hsplit_zero : (∑ x : {x : Fin m → F // x ≠ 0},
          algebraMap F K (MvPolynomial.eval x.1 f) * (ψ x.1) ^ b) =
        ∑ v : Fin m → F, algebraMap F K (MvPolynomial.eval v f) * (ψ v) ^ b := by
      have hbij : (∑ x : {x : Fin m → F // x ≠ 0},
            algebraMap F K (MvPolynomial.eval x.1 f) * (ψ x.1) ^ b) =
          ∑ v ∈ Finset.univ.erase (0 : Fin m → F),
            algebraMap F K (MvPolynomial.eval v f) * (ψ v) ^ b :=
        Finset.sum_bij (fun x _ ↦ x.1)
          (fun x _ ↦ Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun v hv ↦ ⟨⟨v, (Finset.mem_erase.mp hv).1⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hbij]
      conv_rhs => rw [← Finset.insert_erase (Finset.mem_univ (0 : Fin m → F))]
      rw [Finset.sum_insert (Finset.notMem_erase _ _), map_zero, zero_pow (by omega),
        mul_zero, zero_add]
    rw [hsplit_zero]
    let P : MvPolynomial (Fin m) K := MvPolynomial.map (algebraMap F K) f * M b
    have hP_eval : ∀ v : Fin m → F,
        algebraMap F K (MvPolynomial.eval v f) * (ψ v) ^ b =
          MvPolynomial.eval (fun r ↦ algebraMap F K (v r)) P := fun v ↦ by
      dsimp [P]
      rw [map_mul, MvPolynomial.map_eval, hM_eval (lt_of_lt_of_le hbn (Nat.sub_le _ _))]
      rfl
    simp_rw [hP_eval]
    refine sum_eval_algebraMap_eq_zero_of_totalDegree_lt ?_
    have hmap_deg : (MvPolynomial.map (algebraMap F K) f).totalDegree ≤ f.totalDegree :=
      Finset.sup_mono (MvPolynomial.support_map_subset (algebraMap F K) f)
    have hP_deg : P.totalDegree ≤ ℓ + qWeight (Fintype.card F) m b :=
      (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hmap_deg.trans hf_deg) (hM_deg b))
    omega

/-- **Equation (7) — Two-Way Code Membership Identification**:
Under the coordinate bijection $\iota = \mathrm{pgrmCoordEquiv}\ F\ hm\ h\beta$, a vector
$c : \mathrm{Fin}(q^m - 1) \to F$ belongs to `pgrmCyclicCode F m β ℓ` if and only if
$(x \mapsto c(\iota^{-1}(x)))$ belongs to `puncturedGRMCode F ℓ m`. -/
theorem mem_pgrmCyclicCode_iff_mem_puncturedGRMCode {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {m : ℕ} (hm : 1 ≤ m) {β : E}
    (hβ : IsPrimitiveRoot β (Fintype.card F ^ m - 1)) (ℓ : ℕ)
    (c : Fin (Fintype.card F ^ m - 1) → F) :
    c ∈ pgrmCyclicCode F m β ℓ ↔
      (fun x ↦ c ((pgrmCoordEquiv F hm hβ).symm x)) ∈ puncturedGRMCode F ℓ m := by
  rw [mem_pgrmCyclicCode_iff_exists_mvPolynomial hm hβ ℓ c,
    mem_puncturedGRMCode_iff_exists_mvPolynomial ℓ m]
  let ι := pgrmCoordEquiv F hm hβ
  refine ⟨fun ⟨f, hf, hc⟩ ↦ ⟨f, hf, funext fun x ↦ ?_⟩,
    fun ⟨f, hf, hc⟩ ↦ ⟨f, hf, fun j ↦ ?_⟩⟩
  · change c (ι.symm x) = MvPolynomial.eval x.1 f
    rw [hc (ι.symm x), ι.apply_symm_apply]
  · have h := congrFun hc (ι j)
    dsimp at h
    rwa [ι.symm_apply_apply] at h

/-- **Equation (7) — Linear Code Isomorphism Identification**:
Mapping `puncturedGRMCode F ℓ m` along the coordinate reindexing
`LinearEquiv.funCongrLeft F F (pgrmCoordEquiv F hm hβ)` yields `pgrmCyclicCode F m β ℓ`. -/
theorem map_puncturedGRMCode_eq_pgrmCyclicCode {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {m : ℕ} (hm : 1 ≤ m) {β : E}
    (hβ : IsPrimitiveRoot β (Fintype.card F ^ m - 1)) (ℓ : ℕ) :
    (puncturedGRMCode F ℓ m).map
        (LinearEquiv.funCongrLeft F F (pgrmCoordEquiv F hm hβ)).toLinearMap =
      pgrmCyclicCode F m β ℓ := by
  let ι := pgrmCoordEquiv F hm hβ
  ext c
  rw [Submodule.mem_map, mem_pgrmCyclicCode_iff_mem_puncturedGRMCode hm hβ ℓ c]
  constructor
  · rintro ⟨g, hg, rfl⟩
    have heq : (fun x ↦ (LinearEquiv.funCongrLeft F F ι).toLinearMap g (ι.symm x)) = g :=
      funext fun x ↦ by
        change g (ι (ι.symm x)) = g x
        rw [ι.apply_symm_apply]
    rwa [heq]
  · intro hc
    refine ⟨fun x ↦ c (ι.symm x), hc, funext fun j ↦ ?_⟩
    change c (ι.symm (ι j)) = c j
    rw [ι.symm_apply_apply]

end Papers.arxiv_2607_28741
