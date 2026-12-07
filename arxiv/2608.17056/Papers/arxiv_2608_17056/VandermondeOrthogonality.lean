module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trajano Pires da Nóbrega Neto, Antonio
   Aparecido de Andrade, Jéfferson Luiz Rocha Bastos, Robson Ricardo de Araujo, José Carmelo
   Interlando, "Algebraic Lattices Arising from Congruence Submodules in Subfields of $p$-th
   Cyclotomic Fields", arXiv:2608.17056 (v1), https://arxiv.org/abs/2608.17056v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_2608_17056.SubfieldDiscriminant

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Vandermonde Orthogonality over $\mathbb{F}_p$ and Congruence Submodule Definitions

This module formalizes the opening of Section 5 of *Algebraic Lattices Arising
from Congruence Submodules in Subfields of $p$-th Cyclotomic Fields* (`arXiv:2608.17056v1`) under
standard Lean axioms:

- dot-product congruence homomorphisms and submodules $\mathcal{M}_{\mathbf{v}} \le \mathbb{Z}^s$;
- $(p - 1)$-th and $s$-th primitive roots modulo $p$, the Vandermonde vectors
  $\boldsymbol{\mu}_i$ and $\overline{\boldsymbol{\mu}_i}$, the Vandermonde matrix $M$ over
  $\mathbb{F}_p$, the orthogonality relation in Equation (6) (`first-paper_versao_17_ago.tex:239`),
  and the $\mathbb{F}_p$-basis $\{\overline{\boldsymbol{\mu}_0}, \dots,
  \overline{\boldsymbol{\mu}_{s-1}}\}$ of $\mathbb{F}_p^s$;
- the subspace $W \le \mathbb{F}_p^s$ and its dot-product orthogonal complement $W^\perp$, proving
  Proposition 9 (`first-paper_versao_17_ago.tex:245`, $s$ odd) and Proposition 10
  (`first-paper_versao_17_ago.tex:252`, $s$ even);
- the congruence submodules $\mathcal{N}_i$, $\mathcal{M}_p$, and $\tilde{\mathcal{M}}_p$
  together with finite
  quotient instances.

## Main declarations

- `Papers.arxiv_2608_17056.dotModHom`, `Papers.arxiv_2608_17056.dotModSubmodule`,
  `Papers.arxiv_2608_17056.mem_dotModSubmodule_iff`,
  `Papers.arxiv_2608_17056.mem_dotModSubmodule_iff_zmod`.
- `Papers.arxiv_2608_17056.exists_int_primitiveRoot_mod`,
  `Papers.arxiv_2608_17056.isPrimitiveRoot_pow_div`,
  `Papers.arxiv_2608_17056.natCast_ne_zero_of_dvd_pred`.
- `Papers.arxiv_2608_17056.muVec`, `Papers.arxiv_2608_17056.muModVec`,
  `Papers.arxiv_2608_17056.vandermondeMod`, `Papers.arxiv_2608_17056.det_vandermondeMod_eq`,
  `Papers.arxiv_2608_17056.counterexample_det_vandermondeMod_sign`,
  `Papers.arxiv_2608_17056.det_vandermondeMod_ne_zero`,
  `Papers.arxiv_2608_17056.dotProduct_muModVec`, `Papers.arxiv_2608_17056.muModBasis`.
- `Papers.arxiv_2608_17056.subspaceW`, `Papers.arxiv_2608_17056.orthCompMod`,
  `Papers.arxiv_2608_17056.orthCompMod_subspaceW_odd`,
  `Papers.arxiv_2608_17056.orthCompMod_subspaceW_even`,
  `Papers.arxiv_2608_17056.orthCompMod_subspaceW_le_subspaceW`,
  `Papers.arxiv_2608_17056.dotProduct_self_eq_zero_of_mem_orthCompMod_subspaceW`.
- `Papers.arxiv_2608_17056.submoduleNi`, `Papers.arxiv_2608_17056.prefixInterN`,
  `Papers.arxiv_2608_17056.vecSubmoduleMp`, `Papers.arxiv_2608_17056.vecSubmoduleMtilde`,
  `Papers.arxiv_2608_17056.submoduleMp`, `Papers.arxiv_2608_17056.submoduleMtilde`.

## Source correspondence

Corresponds to Section 5 and Subsection 5.1 of
`first-paper_versao_17_ago.tex` (`arXiv:2608.17056v1`):
- Congruence submodule $\mathcal{M}_{\mathbf{v}}$: `dotModHom`, `dotModSubmodule`,
  `mem_dotModSubmodule_iff`, `mem_dotModSubmodule_iff_zmod`.
- Equations (5) and (6) (`first-paper_versao_17_ago.tex:237-240`): `muVec`, `muModVec`,
  `vandermondeMod`, `det_vandermondeMod_eq`, `counterexample_det_vandermondeMod_sign`,
  `det_vandermondeMod_ne_zero`, `dotProduct_muModVec`, `muModBasis`.
- Proposition 9 (`first-paper_versao_17_ago.tex:245`): `orthCompMod_subspaceW_odd`.
- Proposition 10 (`first-paper_versao_17_ago.tex:252`): `orthCompMod_subspaceW_even`.
- Equations (8), (10), and (14) (`first-paper_versao_17_ago.tex:265,275,335`): `vecSubmoduleMp`,
  `vecSubmoduleMtilde`, `submoduleMp`, `submoduleMtilde`.

## Formalization Notes

Line 238 of `first-paper_versao_17_ago.tex` prints the Vandermonde determinant as
$\prod_{0 \le i < j < s} (\overline{\alpha}^i - \overline{\alpha}^j)$ rather than
$\prod_{0 \le i < j < s} (\overline{\alpha}^j - \overline{\alpha}^i)$, omitting the sign
$(-1)^{s(s-1)/2}$ (which differs modulo $p$ whenever $p \ne 2$ and $s \equiv 2, 3 \pmod 4$;
nonvanishing $\det(M) \ne 0$ is unaffected). `det_vandermondeMod_eq` states the exact formula, and
`counterexample_det_vandermondeMod_sign` certifies the sign discrepancy at $p = 3, s = 2,
\alpha = 2$.
-/

public section

open Algebra IntermediateField IsCyclotomicExtension Module NumberField

namespace Papers.arxiv_2608_17056

section DotModSubmodules

/-- The $\mathbb{Z}$-linear map $\pi_{m,\mathbf{v}} : \mathbb{Z}^s \to \mathbb{Z}/m\mathbb{Z}$
sending $\mathbf{x}$ to the residue class of $\mathbf{x} \cdot \mathbf{v}$ modulo $m$. -/
def dotModHom (m : ℕ) {s : ℕ} (v : Fin s → ℤ) : (Fin s → ℤ) →ₗ[ℤ] ZMod m where
  toFun x := ((x ⬝ᵥ v : ℤ) : ZMod m)
  map_add' x y := by simp [add_dotProduct]
  map_smul' c x := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
      ← Finset.mul_sum, Int.cast_mul, zsmul_eq_mul]

@[simp]
theorem dotModHom_apply (m : ℕ) {s : ℕ} (v x : Fin s → ℤ) :
    dotModHom m v x = ((x ⬝ᵥ v : ℤ) : ZMod m) := by rfl

/-- The congruence submodule
$\mathcal{M}_{\mathbf{v}} = \{\mathbf{x} \in \mathbb{Z}^s : \mathbf{x} \cdot \mathbf{v} \equiv 0
\pmod{m}\}$. -/
def dotModSubmodule (m : ℕ) {s : ℕ} (v : Fin s → ℤ) : Submodule ℤ (Fin s → ℤ) :=
  LinearMap.ker (dotModHom m v)

theorem dotModSubmodule_def (m : ℕ) {s : ℕ} (v : Fin s → ℤ) :
    dotModSubmodule m v = LinearMap.ker (dotModHom m v) := by rfl

@[simp]
theorem mem_dotModSubmodule_iff {m s : ℕ} {v x : Fin s → ℤ} :
    x ∈ dotModSubmodule m v ↔ (m : ℤ) ∣ x ⬝ᵥ v := by
  rw [dotModSubmodule_def, LinearMap.mem_ker, dotModHom_apply, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Characterization of `dotModSubmodule` via dot-product orthogonality in
$(\mathbb{Z}/m\mathbb{Z})^s$. -/
theorem mem_dotModSubmodule_iff_zmod {m s : ℕ} {v x : Fin s → ℤ} :
    x ∈ dotModSubmodule m v ↔
      (fun k ↦ (x k : ZMod m)) ⬝ᵥ (fun k ↦ (v k : ZMod m)) = 0 := by
  rw [dotModSubmodule_def, LinearMap.mem_ker, dotModHom_apply]
  have hcast : ((x ⬝ᵥ v : ℤ) : ZMod m) =
      (fun k ↦ (x k : ZMod m)) ⬝ᵥ (fun k ↦ (v k : ZMod m)) := by
    simp [dotProduct]
  rw [hcast]

/-- Finite-quotient instance for `dotModSubmodule m v` when $m \ne 0$. -/
instance finite_quot_dotModSubmodule {m s : ℕ} [NeZero m] (v : Fin s → ℤ) :
    Finite ((Fin s → ℤ) ⧸ dotModSubmodule m v) := by
  rw [dotModSubmodule_def]
  exact Finite.of_equiv _ (dotModHom m v).quotKerEquivRange.symm.toEquiv

end DotModSubmodules

section PrimitiveRootsAndVandermonde

/-- Existence of a $(p - 1)$-th primitive root $\beta \in \mathbb{Z}$ modulo a prime $p$. -/
theorem exists_int_primitiveRoot_mod (p : ℕ) [Fact p.Prime] :
    ∃ β : ℤ, orderOf (β : ZMod p) = p - 1 ∧ β ^ (p - 1) ≡ 1 [ZMOD p] ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ p - 2 → ¬ β ^ j ≡ 1 [ZMOD p] := by
  obtain ⟨u0, hu0⟩ := (@ZMod.isCyclic_units_prime p Fact.out).exists_generator
  let u : ℕ := (u0 : ZMod p).val
  have hord : orderOf (u : ZMod p) = p - 1 := by
    rw [ZMod.natCast_zmod_val, ← Units.coeHom_apply u0,
      orderOf_injective (Units.coeHom (ZMod p)) Units.coeHom_injective,
      (ZMod.orderOf_eq_pred_iff_zpowers_eq_top u0).mpr]
    ext x
    simpa using hu0 x
  refine ⟨(u : ℤ), by simpa using hord, ?_, ?_⟩
  · rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    rw [← hord, pow_orderOf_eq_one]
  · intro j hj1 hjp2 hmod
    rw [← ZMod.intCast_eq_intCast_iff] at hmod
    push_cast at hmod
    have hdvd : orderOf (u : ZMod p) ∣ j := orderOf_dvd_iff_pow_eq_one.mpr hmod
    rw [hord] at hdvd
    have hle : p - 1 ≤ j := Nat.le_of_dvd (by omega) hdvd
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega

/-- If $\beta$ is a $(p - 1)$-th primitive root modulo $p$ and $s \mid p - 1$, then
$\alpha = \beta^{(p - 1) / s}$ reduces modulo $p$ to a primitive $s$-th root of unity in
$\mathbb{F}_p$. -/
theorem isPrimitiveRoot_pow_div {p s : ℕ} [Fact p.Prime] (hs_dvd : s ∣ p - 1)
    {β : ℤ} (hβ : orderOf (β : ZMod p) = p - 1) :
    IsPrimitiveRoot (((β ^ ((p - 1) / s) : ℤ) : ZMod p)) s := by
  rw [Int.cast_pow, IsPrimitiveRoot.iff_orderOf, orderOf_pow', hβ]
  · set q := (p - 1) / s
    have hmul : q * s = p - 1 := Nat.div_mul_cancel hs_dvd
    have hq_pos : 0 < q := by
      have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
      nlinarith
    have hgcd : Nat.gcd (p - 1) q = q := Nat.gcd_eq_right ⟨s, hmul.symm⟩
    rw [hgcd, ← hmul, Nat.mul_div_cancel_left _ hq_pos]
  · have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
    have hmul : (p - 1) / s * s = p - 1 := Nat.div_mul_cancel hs_dvd
    intro h0
    rw [h0, zero_mul] at hmul
    omega

/-- Any positive divisor $s$ of $p - 1$ is invertible (nonzero) in $\mathbb{F}_p$. -/
theorem natCast_ne_zero_of_dvd_pred {p s : ℕ} [Fact p.Prime] (hs_pos : 0 < s)
    (hs_dvd : s ∣ p - 1) : (s : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hp_dvd
  have hle1 : s ≤ p - 1 :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt) hs_dvd
  have hle2 : p ≤ s := Nat.le_of_dvd hs_pos hp_dvd
  omega

/-- The integer Vandermonde vector $\boldsymbol{\mu}_i = (1, \alpha^i, \alpha^{2i}, \dots,
\alpha^{(s-1)i}) \in \mathbb{Z}^s$. -/
def muVec (s : ℕ) (α : ℤ) (i : Fin s) : Fin s → ℤ :=
  fun k ↦ α ^ ((k : ℕ) * (i : ℕ))

theorem muVec_def (s : ℕ) (α : ℤ) (i : Fin s) :
    muVec s α i = fun k : Fin s ↦ α ^ ((k : ℕ) * (i : ℕ)) := by rfl

@[simp]
theorem muVec_apply (s : ℕ) (α : ℤ) (i k : Fin s) :
    muVec s α i k = α ^ ((k : ℕ) * (i : ℕ)) := by rfl

/-- Evaluation of `muVec` at coordinate $0$ gives $1$. -/
theorem muVec_zero_coord {s : ℕ} (hs : 0 < s) (α : ℤ) (i : Fin s) :
    muVec s α i ⟨0, hs⟩ = 1 := by
  simp [muVec_apply]

@[simp]
theorem muVec_zero_idx {s : ℕ} (hs : 0 < s) (α : ℤ) :
    muVec s α ⟨0, hs⟩ = fun _ ↦ 1 := by
  ext k
  simp [muVec_apply]

/-- The reduced Vandermonde vector $\overline{\boldsymbol{\mu}_i} =
(1, \overline{\alpha}^i, \overline{\alpha}^{2i}, \dots, \overline{\alpha}^{(s-1)i}) \in
\mathbb{F}_p^s$. -/
def muModVec (p s : ℕ) (α : ℤ) (i : Fin s) : Fin s → ZMod p :=
  fun k ↦ (α : ZMod p) ^ ((k : ℕ) * (i : ℕ))

theorem muModVec_def (p s : ℕ) (α : ℤ) (i : Fin s) :
    muModVec p s α i = fun k : Fin s ↦ (α : ZMod p) ^ ((k : ℕ) * (i : ℕ)) := by rfl

@[simp]
theorem muModVec_apply (p s : ℕ) (α : ℤ) (i k : Fin s) :
    muModVec p s α i k = (α : ZMod p) ^ ((k : ℕ) * (i : ℕ)) := by rfl

/-- Reduction modulo $p$ of `muVec` at coordinate $k$ equals `muModVec`. -/
theorem intCast_muVec_apply (p s : ℕ) (α : ℤ) (i k : Fin s) :
    (muVec s α i k : ZMod p) = muModVec p s α i k := by
  simp [muVec_apply, muModVec_apply]

theorem intCast_muVec (p s : ℕ) (α : ℤ) (i : Fin s) :
    (fun k ↦ (muVec s α i k : ZMod p)) = muModVec p s α i := by
  ext k
  exact intCast_muVec_apply p s α i k

/-- The $s \times s$ Vandermonde matrix $M = [(\overline{\alpha}^i)^k]_{0 \le i, k < s}$ over
$\mathbb{F}_p$. -/
def vandermondeMod (p s : ℕ) (α : ℤ) : Matrix (Fin s) (Fin s) (ZMod p) :=
  Matrix.vandermonde (fun i : Fin s ↦ (α : ZMod p) ^ (i : ℕ))

theorem vandermondeMod_def (p s : ℕ) (α : ℤ) :
    vandermondeMod p s α = Matrix.vandermonde (fun i : Fin s ↦ (α : ZMod p) ^ (i : ℕ)) := by rfl

@[simp]
theorem vandermondeMod_apply (p s : ℕ) (α : ℤ) (i k : Fin s) :
    vandermondeMod p s α i k = muModVec p s α i k := by
  rw [vandermondeMod_def, Matrix.vandermonde_apply, muModVec_apply, ← pow_mul, mul_comm]

/-- Vandermonde determinant formula for `vandermondeMod`. -/
theorem det_vandermondeMod_eq (p s : ℕ) (α : ℤ) :
    (vandermondeMod p s α).det =
      ∏ i : Fin s, ∏ j ∈ Finset.Ioi i, ((α : ZMod p) ^ (j : ℕ) - (α : ZMod p) ^ (i : ℕ)) := by
  rw [vandermondeMod_def, Matrix.det_vandermonde]

/-- Counterexample at $p = 3, s = 2, \alpha = 2$ certifying that the reversed-factor product
$\prod_{0 \le i < j < s} (\overline{\alpha}^i - \overline{\alpha}^j)$ differs by sign from
$\det(M)$ in $\mathbb{F}_p$. -/
theorem counterexample_det_vandermondeMod_sign :
    Nat.Prime 3 ∧ 2 ∣ 3 - 1 ∧ IsPrimitiveRoot ((2 : ℤ) : ZMod 3) 2 ∧
      (vandermondeMod 3 2 2).det ≠
        ∏ i : Fin 2, ∏ j ∈ Finset.Ioi i, ((2 : ZMod 3) ^ (i : ℕ) - (2 : ZMod 3) ^ (j : ℕ)) := by
  refine ⟨by decide, by decide, ?_, by decide⟩
  refine IsPrimitiveRoot.mk_of_lt ((2 : ℤ) : ZMod 3) (by decide) (by decide) fun l hl0 hl2 ↦ ?_
  interval_cases l
  decide

/-- Nonvanishing of $\det(M)$ when $\overline{\alpha}$ is a primitive $s$-th root of unity in
$\mathbb{F}_p$. -/
theorem det_vandermondeMod_ne_zero {p s : ℕ} [Fact p.Prime] {α : ℤ}
    (hα : IsPrimitiveRoot (α : ZMod p) s) :
    (vandermondeMod p s α).det ≠ 0 := by
  rw [vandermondeMod_def, Matrix.det_vandermonde_ne_zero_iff]
  intro i j hij
  exact Fin.ext ((hα.pow_inj i.2 j.2) hij)

/-- Vandermonde dot-product orthogonality in $\mathbb{F}_p^s$:
$\overline{\boldsymbol{\mu}_i} \cdot \overline{\boldsymbol{\mu}_j} = s$ if
$i + j \equiv 0 \pmod{s}$, and $0$ otherwise. -/
theorem dotProduct_muModVec {p s : ℕ} [Fact p.Prime] {α : ℤ}
    (hα : IsPrimitiveRoot (α : ZMod p) s) (i j : Fin s) :
    muModVec p s α i ⬝ᵥ muModVec p s α j =
      if s ∣ (i : ℕ) + (j : ℕ) then (s : ZMod p) else 0 := by
  have hsum : muModVec p s α i ⬝ᵥ muModVec p s α j =
      ∑ k ∈ Finset.range s, (((α : ZMod p) ^ ((i : ℕ) + (j : ℕ))) ^ k) := by
    rw [dotProduct, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [muModVec_apply, muModVec_apply, ← pow_add, ← pow_mul]
    congr 1
    ring
  rw [hsum]
  split_ifs with hdvd
  · obtain ⟨q, hq⟩ := hdvd
    have h1 : (α : ZMod p) ^ ((i : ℕ) + (j : ℕ)) = 1 := by
      rw [hq, pow_mul, hα.pow_eq_one, one_pow]
    simp [h1]
  · let r : ZMod p := (α : ZMod p) ^ ((i : ℕ) + (j : ℕ))
    have hr_ne : r - 1 ≠ 0 := by
      refine sub_ne_zero.mpr fun hr1 ↦ hdvd ?_
      exact hα.dvd_of_pow_eq_one ((i : ℕ) + (j : ℕ)) hr1
    have hrs : r ^ s = 1 := by
      dsimp only [r]
      rw [← pow_mul, mul_comm, pow_mul, hα.pow_eq_one, one_pow]
    have hgeom : (∑ k ∈ Finset.range s, r ^ k) * (r - 1) = 0 := by
      rw [geom_sum_mul, hrs, sub_self]
    exact (mul_eq_zero.mp hgeom).resolve_right hr_ne

private lemma neg_fin_mod {s : ℕ} (hs_pos : 0 < s) (j : Fin s) : ((s - (j : ℕ)) % s) < s :=
  Nat.mod_lt _ hs_pos

private lemma dvd_neg_fin_mod_add_iff {s : ℕ} (i j : Fin s) :
    s ∣ (s - (j : ℕ)) % s + (i : ℕ) ↔ i = j := by
  have hi := i.2
  have hj := j.2
  by_cases hj0 : (j : ℕ) = 0
  · have hm : (s - (j : ℕ)) % s = 0 := by simp [hj0]
    rw [hm, zero_add]
    constructor
    · intro hdvd
      have hi0 : (i : ℕ) = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hi
      exact Fin.ext (hi0.trans hj0.symm)
    · rintro rfl
      simp [hj0]
  · have hm : (s - (j : ℕ)) % s = s - (j : ℕ) := Nat.mod_eq_of_lt (by omega)
    rw [hm]
    constructor
    · intro ⟨q, hq⟩
      have hpos : 0 < s - (j : ℕ) + (i : ℕ) := by omega
      have hlt : s - (j : ℕ) + (i : ℕ) < 2 * s := by omega
      have hq1 : q = 1 := by nlinarith
      subst hq1
      exact Fin.ext (by omega)
    · rintro rfl
      exact ⟨1, by omega⟩

/-- Linear independence of $\{\overline{\boldsymbol{\mu}_0}, \dots,
\overline{\boldsymbol{\mu}_{s-1}}\}$ over $\mathbb{F}_p$. -/
theorem linearIndependent_muModVec {p s : ℕ} [Fact p.Prime] (hs_pos : 0 < s)
    (hs_dvd : s ∣ p - 1) {α : ℤ} (hα : IsPrimitiveRoot (α : ZMod p) s) :
    LinearIndependent (ZMod p) (muModVec p s α) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  let k : Fin s := ⟨(s - (j : ℕ)) % s, neg_fin_mod hs_pos j⟩
  have hdot : (∑ i : Fin s, c i • muModVec p s α i) ⬝ᵥ muModVec p s α k = 0 := by
    rw [hc, zero_dotProduct]
  rw [sum_dotProduct] at hdot
  have hterm : ∀ i : Fin s, (c i • muModVec p s α i) ⬝ᵥ muModVec p s α k =
      if i = j then c j * (s : ZMod p) else 0 := fun i ↦ by
    rw [smul_dotProduct, smul_eq_mul, dotProduct_comm, dotProduct_muModVec hα k i]
    have hdvd_iff : s ∣ (k : ℕ) + (i : ℕ) ↔ i = j := dvd_neg_fin_mod_add_iff i j
    by_cases hij : i = j
    · subst hij
      simp [hdvd_iff.mpr rfl]
    · have hndvd : ¬ s ∣ (k : ℕ) + (i : ℕ) := mt hdvd_iff.mp hij
      simp [hij, hndvd]
  simp_rw [hterm] at hdot
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hdot
  exact (mul_eq_zero.mp hdot).resolve_right (natCast_ne_zero_of_dvd_pred hs_pos hs_dvd)

/-- The $\mathbb{F}_p$-basis $\{\overline{\boldsymbol{\mu}_0}, \dots,
\overline{\boldsymbol{\mu}_{s-1}}\}$ of $\mathbb{F}_p^s$. -/
noncomputable def muModBasis {p s : ℕ} [Fact p.Prime] (hs_pos : 0 < s) (hs_dvd : s ∣ p - 1)
    {α : ℤ} (hα : IsPrimitiveRoot (α : ZMod p) s) :
    Module.Basis (Fin s) (ZMod p) (Fin s → ZMod p) :=
  have : Nonempty (Fin s) := Fin.pos_iff_nonempty.mp hs_pos
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_muModVec hs_pos hs_dvd hα)
    (by simp)

@[simp]
theorem muModBasis_apply {p s : ℕ} [Fact p.Prime] (hs_pos : 0 < s) (hs_dvd : s ∣ p - 1)
    {α : ℤ} (hα : IsPrimitiveRoot (α : ZMod p) s) (i : Fin s) :
    muModBasis hs_pos hs_dvd hα i = muModVec p s α i := by
  have : Nonempty (Fin s) := Fin.pos_iff_nonempty.mp hs_pos
  simp [muModBasis]

end PrimitiveRootsAndVandermonde

section SubspaceWAndOrthComp

/-- The $\mathbb{F}_p$-subspace $W = \langle \overline{\boldsymbol{\mu}_0}, \dots,
\overline{\boldsymbol{\mu}_{\lfloor s/2 \rfloor}} \rangle_{\mathbb{F}_p} \le \mathbb{F}_p^s$. -/
def subspaceW (p s : ℕ) (α : ℤ) : Submodule (ZMod p) (Fin s → ZMod p) :=
  Submodule.span (ZMod p) (muModVec p s α '' {i : Fin s | (i : ℕ) ≤ s / 2})

theorem subspaceW_def (p s : ℕ) (α : ℤ) :
    subspaceW p s α =
      Submodule.span (ZMod p) (muModVec p s α '' {i : Fin s | (i : ℕ) ≤ s / 2}) := by rfl

/-- When $s$ is odd, $\lfloor s / 2 \rfloor = (s - 1) / 2$ so
$W = \langle \overline{\boldsymbol{\mu}_0}, \dots, \overline{\boldsymbol{\mu}_{(s-1)/2}}
\rangle_{\mathbb{F}_p}$. -/
theorem subspaceW_eq_odd (p : ℕ) {s : ℕ} (hodd : Odd s) (α : ℤ) :
    subspaceW p s α =
      Submodule.span (ZMod p) (muModVec p s α '' {i : Fin s | (i : ℕ) ≤ (s - 1) / 2}) := by
  obtain ⟨k, rfl⟩ := hodd
  have hdiv : (2 * k + 1) / 2 = (2 * k + 1 - 1) / 2 := by omega
  rw [subspaceW_def, hdiv]

/-- The dot-product orthogonal complement $U^\perp = \{\mathbf{x} \in \mathbb{F}_p^s :
\forall \mathbf{y} \in U, \mathbf{x} \cdot \mathbf{y} = 0\}$. -/
def orthCompMod {p s : ℕ} (U : Submodule (ZMod p) (Fin s → ZMod p)) :
    Submodule (ZMod p) (Fin s → ZMod p) where
  carrier := {x | ∀ y ∈ U, x ⬝ᵥ y = 0}
  zero_mem' _ _ := zero_dotProduct _
  add_mem' {x₁ x₂} hx₁ hx₂ y hy := by rw [add_dotProduct, hx₁ y hy, hx₂ y hy, add_zero]
  smul_mem' c {x} hx y hy := by rw [smul_dotProduct, hx y hy, smul_zero]

@[simp]
theorem mem_orthCompMod_iff {p s : ℕ} {U : Submodule (ZMod p) (Fin s → ZMod p)}
    {x : Fin s → ZMod p} :
    x ∈ orthCompMod U ↔ ∀ y ∈ U, x ⬝ᵥ y = 0 := Iff.rfl

/-- Characterization of membership in $W^\perp$ via the generators
$\overline{\boldsymbol{\mu}_j}$ ($0 \le j \le \lfloor s / 2 \rfloor$). -/
theorem mem_orthCompMod_subspaceW_iff {p s : ℕ} {α : ℤ} {x : Fin s → ZMod p} :
    x ∈ orthCompMod (subspaceW p s α) ↔
      ∀ j : Fin s, (j : ℕ) ≤ s / 2 → x ⬝ᵥ muModVec p s α j = 0 := by
  rw [mem_orthCompMod_iff, subspaceW_def]
  constructor
  · intro h j hj
    exact h _ (Submodule.subset_span ⟨j, hj, rfl⟩)
  · intro h y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨j, hj, rfl⟩
      exact h j hj
    · exact dotProduct_zero x
    · intro u v _ _ hu hv
      rw [dotProduct_add, hu, hv, add_zero]
    · intro c u _ hu
      rw [dotProduct_smul, hu, smul_zero]

private lemma orthCompMod_subspaceW_eq_span_pred {p s : ℕ} [Fact p.Prime] (hs_pos : 0 < s)
    (hs_dvd : s ∣ p - 1) {α : ℤ} (hα : IsPrimitiveRoot (α : ZMod p) s) :
    orthCompMod (subspaceW p s α) =
      Submodule.span (ZMod p)
        (muModVec p s α '' {i : Fin s | 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ (s - 1) / 2}) := by
  let b := muModBasis hs_pos hs_dvd hα
  have hs_ne : (s : ZMod p) ≠ 0 := natCast_ne_zero_of_dvd_pred hs_pos hs_dvd
  ext x
  rw [mem_orthCompMod_subspaceW_iff]
  constructor
  · intro hx
    have hcoeff : ∀ i : Fin s, ¬ (1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ (s - 1) / 2) → b.repr x i = 0 := by
      intro i hi_out
      have hi_lt := i.2
      let j : Fin s := ⟨(s - (i : ℕ)) % s, neg_fin_mod hs_pos i⟩
      have hj_le : (j : ℕ) ≤ s / 2 := by
        dsimp only [j]
        by_cases hi0 : (i : ℕ) = 0
        · simp [hi0]
        · have hm : (s - (i : ℕ)) % s = s - (i : ℕ) := Nat.mod_eq_of_lt (by omega)
          rw [hm]
          omega
      have hxj := hx j hj_le
      conv_lhs at hxj => rw [← b.sum_repr x]
      rw [sum_dotProduct] at hxj
      have hterm : ∀ l : Fin s, (b.repr x l • b l) ⬝ᵥ muModVec p s α j =
          if l = i then b.repr x i * (s : ZMod p) else 0 := fun l ↦ by
        change (b.repr x l • muModBasis hs_pos hs_dvd hα l) ⬝ᵥ muModVec p s α j = _
        rw [muModBasis_apply, smul_dotProduct, smul_eq_mul, dotProduct_comm,
          dotProduct_muModVec hα j l]
        have hdvd_iff : s ∣ (j : ℕ) + (l : ℕ) ↔ l = i := dvd_neg_fin_mod_add_iff l i
        by_cases hli : l = i
        · subst hli
          simp [hdvd_iff.mpr rfl]
        · have hndvd : ¬ s ∣ (j : ℕ) + (l : ℕ) := mt hdvd_iff.mp hli
          simp [hli, hndvd]
      simp_rw [hterm] at hxj
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hxj
      exact (mul_eq_zero.mp hxj).resolve_right hs_ne
    rw [← b.sum_repr x]
    refine sum_mem fun i _ ↦ ?_
    by_cases hi_in : 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ (s - 1) / 2
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi_in, ?_⟩)
      exact (muModBasis_apply hs_pos hs_dvd hα i).symm
    · rw [hcoeff i hi_in, zero_smul]
      exact Submodule.zero_mem _
  · intro hx j hj
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, ⟨hi1, hi2⟩, rfl⟩
      rw [dotProduct_muModVec hα i j]
      have hi_lt := i.2
      have hj_lt := j.2
      have hndvd : ¬ s ∣ (i : ℕ) + (j : ℕ) := by
        intro ⟨q, hq⟩
        have hpos : 0 < (i : ℕ) + (j : ℕ) := by omega
        have hlt : (i : ℕ) + (j : ℕ) < s := by omega
        have hle : s ≤ (i : ℕ) + (j : ℕ) := Nat.le_of_dvd hpos ⟨q, hq⟩
        omega
      simp [hndvd]
    · exact zero_dotProduct _
    · intro u v _ _ hu hv
      rw [add_dotProduct, hu, hv, add_zero]
    · intro c u _ hu
      rw [smul_dotProduct, hu, smul_zero]

/-- Proposition 9 (`first-paper_versao_17_ago.tex:245`): when $s$ is odd,
$W^\perp = \langle \overline{\boldsymbol{\mu}_1}, \dots,
\overline{\boldsymbol{\mu}_{(s-1)/2}} \rangle_{\mathbb{F}_p}$. -/
theorem orthCompMod_subspaceW_odd {p s : ℕ} [Fact p.Prime] (hs_pos : 0 < s) (hs_dvd : s ∣ p - 1)
    (_hodd : Odd s) {α : ℤ} (hα : IsPrimitiveRoot (α : ZMod p) s) :
    orthCompMod (subspaceW p s α) =
      Submodule.span (ZMod p)
        (muModVec p s α '' {i : Fin s | 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ (s - 1) / 2}) :=
  orthCompMod_subspaceW_eq_span_pred hs_pos hs_dvd hα

/-- Proposition 10 (`first-paper_versao_17_ago.tex:252`): when $s$ is even,
$W^\perp = \langle \overline{\boldsymbol{\mu}_1}, \dots,
\overline{\boldsymbol{\mu}_{s/2 - 1}} \rangle_{\mathbb{F}_p}$. -/
theorem orthCompMod_subspaceW_even {p s : ℕ} [Fact p.Prime] (hs_pos : 0 < s) (hs_dvd : s ∣ p - 1)
    (heven : Even s) {α : ℤ} (hα : IsPrimitiveRoot (α : ZMod p) s) :
    orthCompMod (subspaceW p s α) =
      Submodule.span (ZMod p)
        (muModVec p s α '' {i : Fin s | 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ s / 2 - 1}) := by
  obtain ⟨k, rfl⟩ := heven
  have hk_pos : 0 < k := by omega
  have hdiv : (k + k - 1) / 2 = (k + k) / 2 - 1 := by omega
  rw [orthCompMod_subspaceW_eq_span_pred hs_pos hs_dvd hα, hdiv]

/-- In both parities of $s$, $W^\perp \le W$. -/
theorem orthCompMod_subspaceW_le_subspaceW {p s : ℕ} [Fact p.Prime] (hs_pos : 0 < s)
    (hs_dvd : s ∣ p - 1) {α : ℤ} (hα : IsPrimitiveRoot (α : ZMod p) s) :
    orthCompMod (subspaceW p s α) ≤ subspaceW p s α := by
  rw [orthCompMod_subspaceW_eq_span_pred hs_pos hs_dvd hα, subspaceW_def]
  refine Submodule.span_mono (Set.image_mono fun i hi ↦ ?_)
  change (i : ℕ) ≤ s / 2
  have : (i : ℕ) ≤ (s - 1) / 2 := hi.2
  omega

/-- Self-orthogonality of elements of $W^\perp$: every $\mathbf{x} \in W^\perp$ satisfies
$\mathbf{x} \cdot \mathbf{x} = 0$ in $\mathbb{F}_p$. -/
theorem dotProduct_self_eq_zero_of_mem_orthCompMod_subspaceW {p s : ℕ} [Fact p.Prime]
    (hs_pos : 0 < s) (hs_dvd : s ∣ p - 1) {α : ℤ} (hα : IsPrimitiveRoot (α : ZMod p) s)
    {x : Fin s → ZMod p} (hx : x ∈ orthCompMod (subspaceW p s α)) :
    x ⬝ᵥ x = 0 :=
  (mem_orthCompMod_iff.mp hx) x (orthCompMod_subspaceW_le_subspaceW hs_pos hs_dvd hα hx)

end SubspaceWAndOrthComp

section CongruenceSubmoduleDefs

/-- The congruence hyperplane submodule
$\mathcal{N}_i = \{\mathbf{x} \in \mathbb{Z}^s : \mathbf{x} \cdot \boldsymbol{\mu}_i \equiv 0
\pmod{p}\}$. -/
def submoduleNi (p s : ℕ) (α : ℤ) (i : Fin s) : Submodule ℤ (Fin s → ℤ) :=
  dotModSubmodule p (muVec s α i)

theorem submoduleNi_def (p s : ℕ) (α : ℤ) (i : Fin s) :
    submoduleNi p s α i = dotModSubmodule p (muVec s α i) := by rfl

@[simp]
theorem mem_submoduleNi_iff {p s : ℕ} {α : ℤ} {i : Fin s} {x : Fin s → ℤ} :
    x ∈ submoduleNi p s α i ↔ (p : ℤ) ∣ x ⬝ᵥ muVec s α i := by
  rw [submoduleNi_def, mem_dotModSubmodule_iff]

/-- Finite-quotient instance for `submoduleNi`. -/
instance finite_quot_submoduleNi {p s : ℕ} [NeZero p] (α : ℤ) (i : Fin s) :
    Finite ((Fin s → ℤ) ⧸ submoduleNi p s α i) := by
  rw [submoduleNi_def]
  infer_instance

/-- The prefix intersection
$\mathcal{N}_0 \cap \mathcal{N}_1 \cap \dots \cap \mathcal{N}_m \le \mathbb{Z}^s$. -/
def prefixInterN (p s : ℕ) (α : ℤ) (m : ℕ) : Submodule ℤ (Fin s → ℤ) :=
  ⨅ (i : Fin s) (_ : (i : ℕ) ≤ m), submoduleNi p s α i

theorem prefixInterN_def (p s : ℕ) (α : ℤ) (m : ℕ) :
    prefixInterN p s α m = ⨅ (i : Fin s) (_ : (i : ℕ) ≤ m), submoduleNi p s α i := by rfl

@[simp]
theorem mem_prefixInterN_iff {p s : ℕ} {α : ℤ} {m : ℕ} {x : Fin s → ℤ} :
    x ∈ prefixInterN p s α m ↔ ∀ i : Fin s, (i : ℕ) ≤ m → (p : ℤ) ∣ x ⬝ᵥ muVec s α i := by
  simp [prefixInterN_def]

/-- Finite-quotient instance for `prefixInterN`. -/
instance finite_quot_prefixInterN {p s : ℕ} [NeZero p] (α : ℤ) (m : ℕ) :
    Finite ((Fin s → ℤ) ⧸ prefixInterN p s α m) := by
  let f : (Fin s → ℤ) →ₗ[ℤ] ∀ i : Fin s, ((Fin s → ℤ) ⧸ submoduleNi p s α i) :=
    LinearMap.pi fun i ↦ if (i : ℕ) ≤ m then (submoduleNi p s α i).mkQ else 0
  have hker_eq : LinearMap.ker f = prefixInterN p s α m := by
    ext x
    rw [LinearMap.mem_ker, mem_prefixInterN_iff]
    constructor
    · intro hx i hi
      have hfi := congrFun hx i
      simp only [LinearMap.pi_apply, hi, ↓reduceIte, Pi.zero_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, mem_submoduleNi_iff, f] at hfi
      exact hfi
    · intro hx
      ext i
      simp only [LinearMap.pi_apply, Pi.zero_apply, f]
      split_ifs with hi
      · rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_submoduleNi_iff]
        exact hx i hi
      · rfl
  rw [← hker_eq]
  exact Finite.of_equiv _ f.quotKerEquivRange.symm.toEquiv

/-- The coordinate congruence submodule
$\{\mathbf{x} \in \mathbb{Z}^s : \forall i \le \lfloor s/2 \rfloor,\;
\mathbf{x} \cdot \boldsymbol{\mu}_i \equiv 0 \pmod{p}\}$. -/
def vecSubmoduleMp (p s : ℕ) (α : ℤ) : Submodule ℤ (Fin s → ℤ) :=
  prefixInterN p s α (s / 2)

theorem vecSubmoduleMp_def (p s : ℕ) (α : ℤ) :
    vecSubmoduleMp p s α = prefixInterN p s α (s / 2) := by rfl

@[simp]
theorem mem_vecSubmoduleMp_iff {p s : ℕ} {α : ℤ} {x : Fin s → ℤ} :
    x ∈ vecSubmoduleMp p s α ↔ ∀ i : Fin s, (i : ℕ) ≤ s / 2 → (p : ℤ) ∣ x ⬝ᵥ muVec s α i := by
  rw [vecSubmoduleMp_def, mem_prefixInterN_iff]

/-- Finite-quotient instance for `vecSubmoduleMp`. -/
instance finite_quot_vecSubmoduleMp {p s : ℕ} [NeZero p] (α : ℤ) :
    Finite ((Fin s → ℤ) ⧸ vecSubmoduleMp p s α) := by
  rw [vecSubmoduleMp_def]
  infer_instance

/-- The even-sum coordinate congruence submodule
$\{\mathbf{x} \in \mathrm{vecSubmoduleMp} : \sum_{k=0}^{s-1} x_k \equiv 0 \pmod{2}\}$. -/
def vecSubmoduleMtilde (p s : ℕ) (α : ℤ) : Submodule ℤ (Fin s → ℤ) :=
  vecSubmoduleMp p s α ⊓ dotModSubmodule 2 (fun _ ↦ 1)

theorem vecSubmoduleMtilde_def (p s : ℕ) (α : ℤ) :
    vecSubmoduleMtilde p s α = vecSubmoduleMp p s α ⊓ dotModSubmodule 2 (fun _ ↦ 1) := by rfl

@[simp]
theorem mem_vecSubmoduleMtilde_iff {p s : ℕ} {α : ℤ} {x : Fin s → ℤ} :
    x ∈ vecSubmoduleMtilde p s α ↔ x ∈ vecSubmoduleMp p s α ∧ (2 : ℤ) ∣ ∑ k : Fin s, x k := by
  rw [vecSubmoduleMtilde_def, Submodule.mem_inf, mem_dotModSubmodule_iff]
  simp [dotProduct]

theorem vecSubmoduleMtilde_le_vecSubmoduleMp (p s : ℕ) (α : ℤ) :
    vecSubmoduleMtilde p s α ≤ vecSubmoduleMp p s α := by
  rw [vecSubmoduleMtilde_def]
  exact inf_le_left

/-- Finite-quotient instance for `vecSubmoduleMtilde`. -/
instance finite_quot_vecSubmoduleMtilde {p s : ℕ} [NeZero p] (α : ℤ) :
    Finite ((Fin s → ℤ) ⧸ vecSubmoduleMtilde p s α) := by
  let P := dotModSubmodule 2 (fun _ : Fin s ↦ (1 : ℤ))
  let f : (Fin s → ℤ) →ₗ[ℤ] ((Fin s → ℤ) ⧸ vecSubmoduleMp p s α) × ((Fin s → ℤ) ⧸ P) :=
    LinearMap.prod (vecSubmoduleMp p s α).mkQ P.mkQ
  have hker_eq : LinearMap.ker f = vecSubmoduleMtilde p s α := by
    ext x
    simp [f, vecSubmoduleMtilde_def, P]
  rw [← hker_eq]
  exact Finite.of_equiv _ f.quotKerEquivRange.symm.toEquiv

section RingOfIntegersSubmodules

variable {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [NumberField L]
  [hL : IsCyclotomicExtension {p} ℚ L]

private lemma finite_quot_map_linearEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (M : Submodule ℤ A) [Finite (A ⧸ M)] (e : A ≃ₗ[ℤ] B) :
    Finite (B ⧸ M.map e.toLinearMap) := by
  let g : (A ⧸ M) →ₗ[ℤ] (B ⧸ M.map e.toLinearMap) :=
    M.mapQ (M.map e.toLinearMap) e.toLinearMap (Submodule.le_comap_map _ _)
  refine Finite.of_surjective g fun q ↦ ?_
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  refine ⟨Submodule.Quotient.mk (e.symm y), ?_⟩
  simp [g]

/-- The congruence $\mathbb{Z}$-submodule $\mathcal{M}_p \le \mathcal{O}_K$ defined in
Equation (8) (`first-paper_versao_17_ago.tex:265`) for odd $s$ and Equation (10)
(`first-paper_versao_17_ago.tex:275`) for even $s$. -/
noncomputable def submoduleMp (K : IntermediateField ℚ L) {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) (α : ℤ) : Submodule ℤ (𝓞 K) :=
  (vecSubmoduleMp p (Module.finrank ℚ K) α).map (coordIso K hζ u hu).toLinearMap

theorem submoduleMp_def (K : IntermediateField ℚ L) {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) (α : ℤ) :
    submoduleMp K hζ u hu α =
      (vecSubmoduleMp p (Module.finrank ℚ K) α).map (coordIso K hζ u hu).toLinearMap := by rfl

@[simp]
theorem mem_submoduleMp_iff (K : IntermediateField ℚ L) {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) (α : ℤ) {x : 𝓞 K} :
    x ∈ submoduleMp K hζ u hu α ↔
      (coordIso K hζ u hu).symm x ∈ vecSubmoduleMp p (Module.finrank ℚ K) α := by
  rw [submoduleMp_def, Submodule.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro hx
    exact ⟨(coordIso K hζ u hu).symm x, hx, (coordIso K hζ u hu).apply_symm_apply x⟩

/-- Odd-degree characterization of membership in `submoduleMp`. -/
theorem mem_submoduleMp_iff_odd (K : IntermediateField ℚ L) {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) (α : ℤ) (hodd : Odd (Module.finrank ℚ K))
    {x : 𝓞 K} :
    x ∈ submoduleMp K hζ u hu α ↔
      ∀ i : Fin (Module.finrank ℚ K),
        (i : ℕ) ≤ (Module.finrank ℚ K - 1) / 2 →
          (p : ℤ) ∣ (coordIso K hζ u hu).symm x ⬝ᵥ muVec (Module.finrank ℚ K) α i := by
  obtain ⟨k, hk⟩ := hodd
  have hdiv : Module.finrank ℚ K / 2 = (Module.finrank ℚ K - 1) / 2 := by omega
  rw [mem_submoduleMp_iff, mem_vecSubmoduleMp_iff, hdiv]

/-- Even-degree characterization of membership in `submoduleMp`. -/
theorem mem_submoduleMp_iff_even (K : IntermediateField ℚ L) {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) (α : ℤ) (_heven : Even (Module.finrank ℚ K))
    {x : 𝓞 K} :
    x ∈ submoduleMp K hζ u hu α ↔
      ∀ i : Fin (Module.finrank ℚ K),
        (i : ℕ) ≤ Module.finrank ℚ K / 2 →
          (p : ℤ) ∣ (coordIso K hζ u hu).symm x ⬝ᵥ muVec (Module.finrank ℚ K) α i := by
  rw [mem_submoduleMp_iff, mem_vecSubmoduleMp_iff]

/-- The even-coordinate-sum congruence $\mathbb{Z}$-submodule
$\tilde{\mathcal{M}}_p \le \mathcal{M}_p \le \mathcal{O}_K$. -/
noncomputable def submoduleMtilde (K : IntermediateField ℚ L) {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) (α : ℤ) : Submodule ℤ (𝓞 K) :=
  (vecSubmoduleMtilde p (Module.finrank ℚ K) α).map (coordIso K hζ u hu).toLinearMap

theorem submoduleMtilde_def (K : IntermediateField ℚ L) {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) (α : ℤ) :
    submoduleMtilde K hζ u hu α =
      (vecSubmoduleMtilde p (Module.finrank ℚ K) α).map (coordIso K hζ u hu).toLinearMap := by rfl

@[simp]
theorem mem_submoduleMtilde_iff (K : IntermediateField ℚ L) {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) (α : ℤ) {x : 𝓞 K} :
    x ∈ submoduleMtilde K hζ u hu α ↔
      x ∈ submoduleMp K hζ u hu α ∧
        (2 : ℤ) ∣ ∑ k : Fin (Module.finrank ℚ K), (coordIso K hζ u hu).symm x k := by
  rw [submoduleMtilde_def, Submodule.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [mem_vecSubmoduleMtilde_iff] at ha
    simpa using ha
  · rintro ⟨hx, h2⟩
    refine ⟨(coordIso K hζ u hu).symm x, ?_, (coordIso K hζ u hu).apply_symm_apply x⟩
    exact mem_vecSubmoduleMtilde_iff.mpr ⟨(mem_submoduleMp_iff K hζ u hu α).mp hx, h2⟩

theorem submoduleMtilde_le_submoduleMp (K : IntermediateField ℚ L) {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) (α : ℤ) :
    submoduleMtilde K hζ u hu α ≤ submoduleMp K hζ u hu α :=
  Submodule.map_mono (vecSubmoduleMtilde_le_vecSubmoduleMp p (Module.finrank ℚ K) α)

/-- Finite-quotient instance for `submoduleMp`. -/
instance finite_quot_submoduleMp (K : IntermediateField ℚ L) {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) (α : ℤ) :
    Finite (𝓞 K ⧸ submoduleMp K hζ u hu α) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [submoduleMp_def]
  exact finite_quot_map_linearEquiv _ (coordIso K hζ u hu)

/-- Finite-quotient instance for `submoduleMtilde`. -/
instance finite_quot_submoduleMtilde (K : IntermediateField ℚ L) {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) (α : ℤ) :
    Finite (𝓞 K ⧸ submoduleMtilde K hζ u hu α) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [submoduleMtilde_def]
  exact finite_quot_map_linearEquiv _ (coordIso K hζ u hu)

end RingOfIntegersSubmodules

end CongruenceSubmoduleDefs

end Papers.arxiv_2608_17056
