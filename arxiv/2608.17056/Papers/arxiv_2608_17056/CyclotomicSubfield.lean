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
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Cyclotomic.GaussianPeriod
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.NumberTheory.Cyclotomic.Aut

/-!
# Subfields of the $p$-th Cyclotomic Field and Integral Normal Bases

This module formalizes Section 2 of *Algebraic Lattices Arising from Congruence Submodules in
Subfields of $p$-th Cyclotomic Fields* (`arXiv:2608.17056v1`). For a prime $p$, a level-$p$
cyclotomic extension $L / \mathbb{Q}$, a primitive $p$-th root of unity $\zeta \in L$, and a
primitive root $u$ modulo $p$, it establishes:

- the integral closure $\mathcal{O}_L = \mathbb{Z}[\zeta]$ and explicit integral bases
  $\{1, \zeta, \dots, \zeta^{p-2}\}$ and $\{\zeta, \zeta^2, \dots, \zeta^{p-1}\}$ of
  $\mathcal{O}_L$;
- for odd prime $p$, the maximal real subfield $\mathbb{Q}(\zeta + \zeta^{-1})$ with
  $\mathcal{O}_{\mathbb{Q}(\zeta + \zeta^{-1})} = \mathbb{Z}[\zeta + \zeta^{-1}]$ and explicit
  integral basis $\{1, \zeta + \zeta^{-1}, \dots, \zeta^{(p-3)/2} + \zeta^{-(p-3)/2}\}$;
- existence and uniqueness of the subfield $K \subseteq L$ of degree $s \mid p - 1$, cyclicity of
  $\mathrm{Gal}(K/\mathbb{Q})$ and $\mathrm{Gal}(L/K)$, and the primitive-generator theorem
  $K = \mathbb{Q}(t)$ for $t = \mathrm{Tr}_{L/K}(\zeta)$;
- injectivity and $\mathbb{Q}$-linear independence of $\{\zeta^{u^{is+j}}\}$, yielding the
  $\mathbb{Q}$-normal basis $\{t, \theta(t), \dots, \theta^{s-1}(t)\}$ of $K$ and the integral
  normal basis $\{t, \theta(t), \dots, \theta^{s-1}(t)\}$ of $\mathcal{O}_K$ for
  $\theta = \sigma_u|_K$.

## Main declarations

- `Papers.arxiv_2608_17056.ringOfIntegers_cyclotomic_eq_adjoin`,
  `Papers.arxiv_2608_17056.cyclotomicPowerBasisZ`,
  `Papers.arxiv_2608_17056.cyclotomicShiftedBasisZ`,
  `Papers.arxiv_2608_17056.linearIndependent_shifted_zeta`.
- `Papers.arxiv_2608_17056.maxRealCyclotomicSubfield`,
  `Papers.arxiv_2608_17056.finrank_maxRealCyclotomicSubfield`,
  `Papers.arxiv_2608_17056.ringOfIntegers_maxReal_eq_adjoin`,
  `Papers.arxiv_2608_17056.maxRealCyclotomicBasis`.
- `Papers.arxiv_2608_17056.sigmaGen`, `Papers.arxiv_2608_17056.thetaGen`,
  `Papers.arxiv_2608_17056.traceGen`, `Papers.arxiv_2608_17056.traceGenInt`.
- `Papers.arxiv_2608_17056.isGalois_subfield`,
  `Papers.arxiv_2608_17056.existsUnique_subfield_finrank_eq`,
  `Papers.arxiv_2608_17056.isCyclic_aut_subfield`,
  `Papers.arxiv_2608_17056.isCyclic_aut_over_subfield`,
  `Papers.arxiv_2608_17056.fixingSubgroup_eq_zpowers_sigmaGen_pow`.
- `Papers.arxiv_2608_17056.coe_traceGen_eq_sum`,
  `Papers.arxiv_2608_17056.coe_thetaGen_pow_traceGen`,
  `Papers.arxiv_2608_17056.isIntegral_traceGen`,
  `Papers.arxiv_2608_17056.zeta_pow_u_inj_one_based`,
  `Papers.arxiv_2608_17056.zeta_pow_u_inj_zero_based`,
  `Papers.arxiv_2608_17056.linearIndependent_zeta_pow_u_set`,
  `Papers.arxiv_2608_17056.linearIndependent_zeta_pow_u_prod`,
  `Papers.arxiv_2608_17056.trace_traceGen_eq_neg_one`.
- `Papers.arxiv_2608_17056.normalBasisQ`, `Papers.arxiv_2608_17056.coe_normalBasisQ`,
  `Papers.arxiv_2608_17056.adjoin_traceGen_eq_top`,
  `Papers.arxiv_2608_17056.subfield_eq_adjoin_traceGen`,
  `Papers.arxiv_2608_17056.normalBasisZ`,
  `Papers.arxiv_2608_17056.HasIntegralNormalBasis`,
  `Papers.arxiv_2608_17056.hasIntegralNormalBasis_subfield`.

## Source correspondence

Corresponds to Section 2 of `first-paper_versao_17_ago.tex`
(`arXiv:2608.17056v1`):
- Cyclotomic & maximal real integer bases: `ringOfIntegers_cyclotomic_eq_adjoin`,
  `cyclotomicPowerBasisZ`, `maxRealCyclotomicSubfield`, `ringOfIntegers_maxReal_eq_adjoin`,
  `maxRealCyclotomicBasis`.
- Galois correspondence & cyclic subfields: `existsUnique_subfield_finrank_eq`,
  `isCyclic_aut_subfield`, `isCyclic_aut_over_subfield`, `fixingSubgroup_eq_zpowers_sigmaGen_pow`.
- Proposition 1 (`first-paper_versao_17_ago.tex:112`, $K = \mathbb{Q}(t)$):
  `coe_traceGen_eq_sum`, `trace_traceGen_eq_neg_one`, `adjoin_traceGen_eq_top`,
  `subfield_eq_adjoin_traceGen`.
- Proposition 2 (`first-paper_versao_17_ago.tex:126`): `zeta_pow_u_inj_one_based`,
  `zeta_pow_u_inj_zero_based`.
- Proposition 3 (`first-paper_versao_17_ago.tex:129`): `linearIndependent_zeta_pow_u_set`,
  `linearIndependent_zeta_pow_u_prod`.
- Theorem 4 (`first-paper_versao_17_ago.tex:144`): `normalBasisQ`, `coe_normalBasisQ`.
- Corollary 5 (`first-paper_versao_17_ago.tex:154`): `normalBasisZ`.
- Remark 6 (`first-paper_versao_17_ago.tex:171`): `HasIntegralNormalBasis`,
  `hasIntegralNormalBasis_subfield`.

## Formalization Notes

None.
-/

public section

open Algebra IntermediateField IsCyclotomicExtension Module NumberField Polynomial

namespace Papers.arxiv_2608_17056

private lemma pow_mod_eq_pow {M : Type*} [Monoid M] {p : ℕ} {ζ : M} (hζ : ζ ^ p = 1) (n : ℕ) :
    ζ ^ (n % p) = ζ ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, hζ, one_pow, one_mul]

private lemma isCyclotomicExtension_pow_one {p : ℕ} {L : Type*} [Field L] [Algebra ℚ L]
    [hL : IsCyclotomicExtension {p} ℚ L] : IsCyclotomicExtension {p ^ 1} ℚ L := by
  simpa only [pow_one] using hL

private lemma sum_dite_eq_sum_filter {M : Type*} [AddCommMonoid M] {n : ℕ} (P : Fin n → Prop)
    [DecidablePred P] (f : ∀ j : Fin n, P j → M) :
    (∑ j : Fin n, if h : P j then f j h else 0) =
      ∑ j ∈ Finset.univ.filter P, if h : P j then f j h else 0 := by
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ ↦ by by_cases h : P j <;> simp [h]

section PrimeHelpers

variable {p : ℕ} [Fact p.Prime]

private lemma prime_pos : 0 < p := (Fact.out : p.Prime).pos

private lemma prime_ne_zero : p ≠ 0 := (Fact.out : p.Prime).ne_zero

private lemma pred_prime_pos : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt

private lemma cyclotomic_irr : Irreducible (cyclotomic p ℚ) :=
  Polynomial.cyclotomic.irreducible_rat (prime_pos (p := p))

private lemma isIntegral_pow_zeta {L : Type*} [Field L] {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (k : ℕ) : IsIntegral ℤ (ζ ^ k) :=
  (hζ.isIntegral (prime_pos (p := p))).pow k

private lemma inv_pow_zeta {L : Type*} [Field L] {ζ : L} (hζ : IsPrimitiveRoot ζ p) {k : ℕ}
    (hk : k ≤ p) : ζ⁻¹ ^ k = ζ ^ (p - k) := by
  have hne : ζ ≠ 0 := hζ.ne_zero (prime_ne_zero (p := p))
  apply mul_left_cancel₀ (pow_ne_zero k hne)
  rw [← mul_pow, mul_inv_cancel₀ hne, one_pow, ← pow_add, Nat.add_sub_cancel' hk, hζ.pow_eq_one]

private lemma one_eq_neg_sum_shifted_zeta {L : Type*} [Field L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) :
    (1 : L) = -∑ i : Fin (p - 1), ζ ^ ((i : ℕ) + 1) := by
  have hgeom := hζ.geom_sum_eq_zero (Fact.out : p.Prime).one_lt
  rw [← Nat.sub_add_cancel (prime_pos (p := p)), Finset.sum_range_succ', pow_zero,
    ← Fin.sum_univ_eq_sum_range] at hgeom
  linear_combination hgeom

private lemma zeta_pow_inj_mod {L : Type*} [Field L] {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    {a b : ℕ} (heq : ζ ^ a = ζ ^ b) : a ≡ b [MOD p] := by
  rw [Nat.ModEq, ← ZMod.natCast_eq_natCast_iff']
  have h1 : a % p < p := Nat.mod_lt _ (prime_pos (p := p))
  have h2 : b % p < p := Nat.mod_lt _ (prime_pos (p := p))
  have hpow := hζ.pow_inj h1 h2
    (by rw [pow_mod_eq_pow hζ.pow_eq_one, pow_mod_eq_pow hζ.pow_eq_one]; exact heq)
  simpa [ZMod.natCast_mod] using congrArg (Nat.cast (R := ZMod p)) hpow

private lemma isIntegral_maxReal_of_mem_adjoin {L : Type*} [Field L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) {x : L}
    (hx : x ∈ Algebra.adjoin ℤ ({ζ + ζ⁻¹} : Set L)) : IsIntegral ℤ x := by
  have hinv : ζ⁻¹ = ζ ^ (p - 1) := by
    simpa only [pow_one] using inv_pow_zeta hζ (Fact.out : p.Prime).one_lt.le
  have hgen : IsIntegral ℤ (ζ + ζ⁻¹) := by
    rw [hinv]
    exact (hζ.isIntegral prime_pos).add (isIntegral_pow_zeta hζ (p - 1))
  refine Algebra.adjoin_induction (fun z hz ↦ ?_) (fun r ↦ isIntegral_algebraMap)
    (fun _ _ _ _ ha hb ↦ ha.add hb) (fun _ _ _ _ ha hb ↦ ha.mul hb) hx
  rw [Set.mem_singleton_iff.mp hz]
  exact hgen

end PrimeHelpers

section ConjAut

private noncomputable def conjLAut (p : ℕ) [Fact p.Prime] (L : Type*) [Field L] [Algebra ℚ L]
    [IsCyclotomicExtension {p} ℚ L] : L ≃ₐ[ℚ] L :=
  (IsCyclotomicExtension.autEquivPow L (cyclotomic_irr (p := p))).symm (-1)

private lemma conjLAut_zeta {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [Algebra ℚ L]
    [IsCyclotomicExtension {p} ℚ L] {ζ : L} (hζ : IsPrimitiveRoot ζ p) :
    conjLAut p L ζ = ζ⁻¹ := by
  have hneg : ((-1 : (ZMod p)ˣ) : ZMod p).val = p - 1 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (prime_ne_zero (p := p))
    subst hm
    rw [Units.val_neg, Units.val_one, ZMod.val_neg_one, Nat.succ_sub_one]
  dsimp only [conjLAut]
  rw [IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one L (cyclotomic_irr (p := p)) _
    hζ.pow_eq_one, MulEquiv.apply_symm_apply, hneg]
  simpa only [pow_one] using (inv_pow_zeta hζ (Fact.out : p.Prime).one_lt.le).symm

end ConjAut

section CyclotomicSetup

variable {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [NumberField L]
  [hL : IsCyclotomicExtension {p} ℚ L]

/-- Every algebraic integer in a level-$p$ cyclotomic extension $L / \mathbb{Q}$ belongs to
$\mathbb{Z}[\zeta]$, and conversely ($\mathcal{O}_L = \mathbb{Z}[\zeta]$). -/
theorem ringOfIntegers_cyclotomic_eq_adjoin {ζ : L} (hζ : IsPrimitiveRoot ζ p) (x : L) :
    IsIntegral ℤ x ↔ x ∈ Algebra.adjoin ℤ ({ζ} : Set L) := by
  have hc := IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton_of_prime (K := L) hζ
  rw [hc.isIntegral_iff]
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

omit hL in
private lemma integralPowerBasis_dim_eq {ζ : L} (hζ1 : IsPrimitiveRoot ζ (p ^ 1))
    [IsCyclotomicExtension {p ^ 1} ℚ L] :
    hζ1.integralPowerBasisOfPrimePow.dim = p - 1 := by
  rw [IsPrimitiveRoot.integralPowerBasisOfPrimePow_dim hζ1, pow_one,
    Nat.totient_prime Fact.out]

/-- The integral power basis $\{1, \zeta, \zeta^2, \dots, \zeta^{p-2}\}$ of $\mathcal{O}_L$. -/
noncomputable def cyclotomicPowerBasisZ {ζ : L} (hζ : IsPrimitiveRoot ζ p) :
    Basis (Fin (p - 1)) ℤ (𝓞 L) := by
  have : IsCyclotomicExtension {p ^ 1} ℚ L := isCyclotomicExtension_pow_one (p := p) (L := L)
  let hζ1 : IsPrimitiveRoot ζ (p ^ 1) := by simpa only [pow_one] using hζ
  exact hζ1.integralPowerBasisOfPrimePow.basis.reindex
    (finCongr (integralPowerBasis_dim_eq (p := p) hζ1))

/-- Evaluation of `cyclotomicPowerBasisZ` in $L$. -/
@[simp]
theorem coe_cyclotomicPowerBasisZ {ζ : L} (hζ : IsPrimitiveRoot ζ p) (i : Fin (p - 1)) :
    ((cyclotomicPowerBasisZ hζ i : 𝓞 L) : L) = ζ ^ (i : ℕ) := by
  have : IsCyclotomicExtension {p ^ 1} ℚ L := isCyclotomicExtension_pow_one (p := p) (L := L)
  change algebraMap (𝓞 L) L ((cyclotomicPowerBasisZ hζ i : 𝓞 L)) = ζ ^ (i : ℕ)
  dsimp only [cyclotomicPowerBasisZ]
  rw [Basis.reindex_apply, PowerBasis.coe_basis]
  dsimp only
  rw [finCongr_symm_apply_coe, map_pow, IsPrimitiveRoot.integralPowerBasisOfPrimePow_gen]
  rfl

private noncomputable def mulUnitEquiv {ζ : L} (hζ : IsPrimitiveRoot ζ p) : 𝓞 L ≃ₗ[ℤ] 𝓞 L where
  toFun x := ⟨ζ, (mem_integralClosure_iff ℤ L).mpr (hζ.isIntegral prime_pos)⟩ * x
  invFun y := ⟨ζ ^ (p - 1),
    (mem_integralClosure_iff ℤ L).mpr (isIntegral_pow_zeta hζ (p - 1))⟩ * y
  map_add' x y := mul_add _ x y
  map_smul' c x := mul_smul_comm c
    ⟨ζ, (mem_integralClosure_iff ℤ L).mpr (hζ.isIntegral prime_pos)⟩ x
  left_inv x := Subtype.ext <| by
    change ζ ^ (p - 1) * (ζ * (x : L)) = (x : L)
    rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le,
      hζ.pow_eq_one, one_mul]
  right_inv y := Subtype.ext <| by
    change ζ * (ζ ^ (p - 1) * (y : L)) = (y : L)
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le,
      hζ.pow_eq_one, one_mul]

omit [NumberField L] hL in
private lemma coe_mulUnitEquiv {ζ : L} (hζ : IsPrimitiveRoot ζ p) (x : 𝓞 L) :
    ((mulUnitEquiv hζ x : 𝓞 L) : L) = ζ * (x : L) := rfl

/-- The shifted integral basis $\{\zeta, \zeta^2, \dots, \zeta^{p-1}\}$ of $\mathcal{O}_L$. -/
noncomputable def cyclotomicShiftedBasisZ {ζ : L} (hζ : IsPrimitiveRoot ζ p) :
    Basis (Fin (p - 1)) ℤ (𝓞 L) :=
  (cyclotomicPowerBasisZ hζ).map (mulUnitEquiv hζ)

/-- Evaluation of `cyclotomicShiftedBasisZ` in $L$. -/
@[simp]
theorem coe_cyclotomicShiftedBasisZ {ζ : L} (hζ : IsPrimitiveRoot ζ p) (i : Fin (p - 1)) :
    ((cyclotomicShiftedBasisZ hζ i : 𝓞 L) : L) = ζ ^ ((i : ℕ) + 1) := by
  rw [cyclotomicShiftedBasisZ, Basis.map_apply, coe_mulUnitEquiv, coe_cyclotomicPowerBasisZ,
    pow_succ']

/-- The shifted basis $\{\zeta, \zeta^2, \dots, \zeta^{p-1}\}$ is $\mathbb{Q}$-linearly
independent in $L$. -/
theorem linearIndependent_shifted_zeta {ζ : L} (hζ : IsPrimitiveRoot ζ p) :
    LinearIndependent ℚ (fun i : Fin (p - 1) ↦ ζ ^ ((i : ℕ) + 1)) := by
  have hli : LinearIndependent ℤ (fun i : Fin (p - 1) ↦
      ((cyclotomicShiftedBasisZ hζ i : 𝓞 L) : L)) :=
    (cyclotomicShiftedBasisZ hζ).linearIndependent.map'
      (IsScalarTower.toAlgHom ℤ (𝓞 L) L).toLinearMap
      (LinearMap.ker_eq_bot.mpr (FaithfulSMul.algebraMap_injective (𝓞 L) L))
  have heq : (fun i : Fin (p - 1) ↦ ζ ^ ((i : ℕ) + 1)) =
      fun i : Fin (p - 1) ↦ ((cyclotomicShiftedBasisZ hζ i : 𝓞 L) : L) :=
    funext fun i ↦ (coe_cyclotomicShiftedBasisZ hζ i).symm
  rw [heq, Fintype.linearIndependent_iff]
  intro c hc
  let D : ℕ := ∏ i : Fin (p - 1), (c i).den
  have hDpos : 0 < D := Finset.prod_pos fun i _ ↦ (c i).pos
  let m : Fin (p - 1) → ℤ := fun i ↦
    (c i).num * ∏ j ∈ Finset.univ.erase i, ((c j).den : ℤ)
  have hm_eq : ∀ i : Fin (p - 1), (m i : ℚ) = (D : ℚ) * c i := fun i ↦ by
    have hD_split : D = (c i).den * ∏ j ∈ Finset.univ.erase i, (c j).den :=
      (Finset.mul_prod_erase Finset.univ (fun j ↦ (c j).den) (Finset.mem_univ i)).symm
    calc (m i : ℚ)
        = ((c i).num : ℚ) * ∏ j ∈ Finset.univ.erase i, ((c j).den : ℚ) := by
          simp [m]
      _ = (c i * ((c i).den : ℚ)) * ∏ j ∈ Finset.univ.erase i, ((c j).den : ℚ) := by
          rw [Rat.mul_den_eq_num]
      _ = (((c i).den * ∏ j ∈ Finset.univ.erase i, (c j).den : ℕ) : ℚ) * c i := by
          push_cast; ring
      _ = (D : ℚ) * c i := by rw [hD_split]
  have hzeroZ : ∑ i : Fin (p - 1), m i • ((cyclotomicShiftedBasisZ hζ i : 𝓞 L) : L) = 0 := by
    have hDhc := congrArg (fun x : L ↦ (D : ℚ) • x) hc
    simp only [smul_zero, Finset.smul_sum, smul_smul] at hDhc
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hDhc
    rw [← Int.cast_smul_eq_zsmul ℚ (m i), hm_eq i]
  have hm0 := Fintype.linearIndependent_iff.mp hli m hzeroZ
  intro i
  have hmi0 : (m i : ℚ) = 0 := by exact_mod_cast hm0 i
  rw [hm_eq i] at hmi0
  exact (mul_eq_zero.mp hmi0).resolve_left (Nat.cast_ne_zero.mpr hDpos.ne')

private lemma shifted_zeta_coeff_eq_zero {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (c : Fin (p - 1) → ℚ) (hc : ∑ i : Fin (p - 1), c i • ζ ^ ((i : ℕ) + 1) = 0) :
    ∀ i, c i = 0 := by
  have h := linearIndependent_shifted_zeta hζ
  rw [Fintype.linearIndependent_iff] at h
  exact h c hc

/-- The maximal real subfield $\mathbb{Q}(\zeta + \zeta^{-1}) \subseteq L$. -/
@[expose] noncomputable def maxRealCyclotomicSubfield (ζ : L) : IntermediateField ℚ L :=
  IntermediateField.adjoin ℚ {ζ + ζ⁻¹}

/-- Unfolding identity for `maxRealCyclotomicSubfield`. -/
theorem maxRealCyclotomicSubfield_def (ζ : L) :
    maxRealCyclotomicSubfield ζ = IntermediateField.adjoin ℚ {ζ + ζ⁻¹} := rfl

section MaxRealBasis

private lemma conjLAut_apply_eq_self_of_mem_maxReal {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    {x : L} (hx : x ∈ maxRealCyclotomicSubfield ζ) : conjLAut p L x = x := by
  have hgen : conjLAut p L (ζ + ζ⁻¹) = ζ + ζ⁻¹ := by
    rw [map_add, map_inv₀, conjLAut_zeta hζ, inv_inv, add_comm]
  rw [maxRealCyclotomicSubfield_def, IntermediateField.mem_adjoin_simple_iff] at hx
  obtain ⟨f, g, _, rfl⟩ := hx
  have hmap : ∀ q : ℚ[X], conjLAut p L (aeval (ζ + ζ⁻¹) q) = aeval (ζ + ζ⁻¹) q := fun q ↦ by
    rw [← aeval_algHom_apply, hgen]
  rw [map_div₀, hmap f, hmap g]

omit [NumberField L] hL in
private lemma zeta_pow_add_inv_mem_adjoin_int {ζ : L} (hζ : IsPrimitiveRoot ζ p) :
    ∀ k : ℕ, ζ ^ k + ζ⁻¹ ^ k ∈ Algebra.adjoin ℤ ({ζ + ζ⁻¹} : Set L) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · have h2 : (2 : L) = ((2 : ℤ) : L) := by norm_num
      simpa only [pow_zero, inv_one, one_add_one_eq_two, h2] using
        intCast_mem (Algebra.adjoin ℤ ({ζ + ζ⁻¹} : Set L)) 2
    · simp [Algebra.self_mem_adjoin_singleton]
    · have hne : ζ ≠ 0 := hζ.ne_zero prime_ne_zero
      have hrec : ζ ^ (k + 2) + ζ⁻¹ ^ (k + 2) =
          (ζ + ζ⁻¹) * (ζ ^ (k + 1) + ζ⁻¹ ^ (k + 1)) - (ζ ^ k + ζ⁻¹ ^ k) := by
        rw [inv_pow, inv_pow, inv_pow]
        field_simp [hne]
        ring
      rw [hrec]
      exact Subalgebra.sub_mem _
        (Subalgebra.mul_mem _ (Algebra.self_mem_adjoin_singleton ℤ _) (ih (k + 1) (by omega)))
        (ih k (by omega))

omit hL in
private lemma zeta_pow_add_inv_mem_maxReal {ζ : L} (hζ : IsPrimitiveRoot ζ p) (k : ℕ) :
    ζ ^ k + ζ⁻¹ ^ k ∈ maxRealCyclotomicSubfield ζ := by
  have hmem := zeta_pow_add_inv_mem_adjoin_int hζ k
  have hle : (Algebra.adjoin ℤ ({ζ + ζ⁻¹} : Set L) : Set L) ⊆
      (maxRealCyclotomicSubfield ζ : Set L) := by
    intro y hy
    refine Algebra.adjoin_induction (fun z hz ↦ ?_) (fun r ↦ ?_)
      (fun _ _ _ _ hx hy ↦ (maxRealCyclotomicSubfield ζ).add_mem hx hy)
      (fun _ _ _ _ hx hy ↦ (maxRealCyclotomicSubfield ζ).mul_mem hx hy) hy
    · rw [Set.mem_singleton_iff.mp hz, maxRealCyclotomicSubfield_def]
      exact IntermediateField.mem_adjoin_simple_self ℚ (ζ + ζ⁻¹)
    · exact show (r : L) ∈ maxRealCyclotomicSubfield ζ from intCast_mem _ r
  exact hle hmem


private noncomputable def maxRealVec (ζ : L) (i : ℕ) : L :=
  if i = 0 then 1 else ζ ^ i + ζ⁻¹ ^ i

private noncomputable def maxRealToShiftedCoeff (p : ℕ) (hm : 0 < (p - 1) / 2)
    (c : Fin ((p - 1) / 2) → ℚ) : Fin (p - 1) → ℚ := fun j ↦
  -c ⟨0, hm⟩ +
    if hkm : (j : ℕ) + 1 < (p - 1) / 2 then c ⟨(j : ℕ) + 1, hkm⟩
    else if hku : p - (p - 1) / 2 < (j : ℕ) + 1 then
      c ⟨p - ((j : ℕ) + 1), by have := j.2; omega⟩
    else 0

omit hL in
private lemma maxReal_sum_eq_shifted_sum {ζ : L} (hζ : IsPrimitiveRoot ζ p) (hp2 : p ≠ 2)
    (hm : 0 < (p - 1) / 2) (c : Fin ((p - 1) / 2) → ℚ) :
    ∑ i : Fin ((p - 1) / 2), c i • maxRealVec ζ (i : ℕ) =
      ∑ j : Fin (p - 1), maxRealToShiftedCoeff p hm c j • ζ ^ ((j : ℕ) + 1) := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  obtain ⟨t, ht⟩ := hp_odd
  have hm2 : 2 * ((p - 1) / 2) = p - 1 := by omega
  have hsplit_d : ∀ j : Fin (p - 1),
      maxRealToShiftedCoeff p hm c j • ζ ^ ((j : ℕ) + 1) =
        ((-c ⟨0, hm⟩) • ζ ^ ((j : ℕ) + 1) +
          (if hkm : (j : ℕ) + 1 < (p - 1) / 2 then
            c ⟨(j : ℕ) + 1, hkm⟩ • ζ ^ ((j : ℕ) + 1) else 0)) +
          (if hku : p - (p - 1) / 2 < (j : ℕ) + 1 then
            c ⟨p - ((j : ℕ) + 1), by have := j.2; omega⟩ • ζ ^ ((j : ℕ) + 1) else 0) := by
    intro j
    dsimp only [maxRealToShiftedCoeff]
    by_cases hkm : (j : ℕ) + 1 < (p - 1) / 2
    · have hn : ¬(p - (p - 1) / 2 < (j : ℕ) + 1) := by omega
      simp only [dite_eq_left hkm, dite_eq_right hn, neg_smul, add_smul, add_zero]
    · by_cases hku : p - (p - 1) / 2 < (j : ℕ) + 1
      · simp only [dite_eq_right hkm, dite_eq_left hku, neg_smul, add_smul, add_zero]
      · simp only [dite_eq_right hkm, dite_eq_right hku, add_zero, neg_smul]
  simp_rw [hsplit_d, Finset.sum_add_distrib]
  have hzero_term : ∑ j : Fin (p - 1), (-c ⟨0, hm⟩) • ζ ^ ((j : ℕ) + 1) =
      c ⟨0, hm⟩ • (1 : L) := by
    rw [← Finset.smul_sum, neg_smul, ← smul_neg, ← one_eq_neg_sum_shifted_zeta hζ]
  let S : Finset (Fin ((p - 1) / 2)) := Finset.univ.erase ⟨0, hm⟩
  have hpos_term :
      (∑ j : Fin (p - 1),
        if hkm : (j : ℕ) + 1 < (p - 1) / 2 then
          c ⟨(j : ℕ) + 1, hkm⟩ • ζ ^ ((j : ℕ) + 1) else 0) =
        ∑ i ∈ S, c i • ζ ^ (i : ℕ) := by
    rw [sum_dite_eq_sum_filter (fun j ↦ (j : ℕ) + 1 < (p - 1) / 2)]
    refine Finset.sum_bij (fun j hj ↦ ⟨(j : ℕ) + 1, (Finset.mem_filter.mp hj).2⟩)
      (fun j hj ↦ ?_) ?_ ?_ ?_
    · rw [Finset.mem_filter] at hj
      exact Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp; omega), Finset.mem_univ _⟩
    · intro a _ b _ hab
      exact Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
    · intro i hi
      have hi0 : (i : ℕ) ≠ 0 := fun h0 ↦
        (Finset.mem_erase.mp hi).1 (Fin.ext (by simpa using h0))
      refine ⟨⟨(i : ℕ) - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · dsimp; have := i.2; omega
      · ext; dsimp; omega
    · intro j hj
      rw [Finset.mem_filter] at hj
      rw [dite_eq_left hj.2]
  have hneg_term :
      (∑ j : Fin (p - 1),
        if hku : p - (p - 1) / 2 < (j : ℕ) + 1 then
          c ⟨p - ((j : ℕ) + 1), by have := j.2; omega⟩ • ζ ^ ((j : ℕ) + 1) else 0) =
        ∑ i ∈ S, c i • ζ⁻¹ ^ (i : ℕ) := by
    rw [sum_dite_eq_sum_filter (fun j ↦ p - (p - 1) / 2 < (j : ℕ) + 1)]
    refine Finset.sum_bij
      (fun j hj ↦ ⟨p - ((j : ℕ) + 1), by
        have hj' := (Finset.mem_filter.mp hj).2; have := j.2; omega⟩)
      (fun j hj ↦ ?_) ?_ ?_ ?_
    · rw [Finset.mem_filter] at hj
      exact Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp; omega), Finset.mem_univ _⟩
    · intro a ha b hb hab
      rw [Finset.mem_filter] at ha hb
      have := congrArg Fin.val hab; dsimp at this
      exact Fin.ext (by omega)
    · intro i hi
      have hi0 : (i : ℕ) ≠ 0 := fun h0 ↦
        (Finset.mem_erase.mp hi).1 (Fin.ext (by simpa using h0))
      refine ⟨⟨p - (i : ℕ) - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · dsimp; have := i.2; omega
      · ext; dsimp; have := i.2; omega
    · intro j hj
      rw [Finset.mem_filter] at hj
      rw [dite_eq_left hj.2, inv_pow_zeta hζ (by omega)]
      have hsub : p - (p - ((j : ℕ) + 1)) = (j : ℕ) + 1 := by omega
      rw [hsub]
  rw [hzero_term, hpos_term, hneg_term]
  have hL : ∑ i : Fin ((p - 1) / 2), c i • maxRealVec ζ (i : ℕ) =
      c ⟨0, hm⟩ • (1 : L) + ∑ i ∈ S, (c i • ζ ^ (i : ℕ) + c i • ζ⁻¹ ^ (i : ℕ)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, hm⟩)]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i hi ↦ ?_)
    · simp [maxRealVec]
    · have hi0 : (i : ℕ) ≠ 0 := fun h0 ↦
        (Finset.mem_erase.mp hi).1 (Fin.ext (by simpa using h0))
      simp only [maxRealVec, ite_eq_right hi0, smul_add]
  rw [hL, Finset.sum_add_distrib, add_assoc]

private lemma maxReal_basisVec_linearIndependent {ζ : L} (hζ : IsPrimitiveRoot ζ p) (hp2 : p ≠ 2) :
    LinearIndependent ℚ (fun i : Fin ((p - 1) / 2) ↦ maxRealVec ζ (i : ℕ)) := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  obtain ⟨t, ht⟩ := hp_odd
  have hp3 : 3 ≤ p := Nat.succ_le_of_lt ((Fact.out : p.Prime).two_le.lt_of_ne hp2.symm)
  have hm_pos : 0 < (p - 1) / 2 := by omega
  have hm2 : 2 * ((p - 1) / 2) = p - 1 := by omega
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [maxReal_sum_eq_shifted_sum hζ hp2 hm_pos c] at hc
  have hd := shifted_zeta_coeff_eq_zero hζ (maxRealToShiftedCoeff p hm_pos c) hc
  have hc0 : c ⟨0, hm_pos⟩ = 0 := by
    have hm_lt : (p - 1) / 2 - 1 < p - 1 := by omega
    have h0 := hd ⟨(p - 1) / 2 - 1, hm_lt⟩
    dsimp only [maxRealToShiftedCoeff] at h0
    have h1 : ¬((p - 1) / 2 - 1 + 1 < (p - 1) / 2) := by omega
    have h2 : ¬(p - (p - 1) / 2 < (p - 1) / 2 - 1 + 1) := by omega
    rw [dite_eq_right h1, dite_eq_right h2, add_zero] at h0
    linarith
  intro i
  by_cases hi0 : (i : ℕ) = 0
  · exact (congrArg c (Fin.ext (by simpa using hi0))).trans hc0
  · have hk_lt : (i : ℕ) - 1 < p - 1 := by have := i.2; omega
    have hi := hd ⟨(i : ℕ) - 1, hk_lt⟩
    dsimp only [maxRealToShiftedCoeff] at hi
    have h1 : (i : ℕ) - 1 + 1 < (p - 1) / 2 := by have := i.2; omega
    rw [dite_eq_left h1, hc0, neg_zero, zero_add] at hi
    exact (congrArg c (Fin.ext (by dsimp; omega))).symm.trans hi

/-- For an odd prime $p$, $[\mathbb{Q}(\zeta_p + \zeta_p^{-1}) : \mathbb{Q}] = (p - 1) / 2$. -/
theorem finrank_maxRealCyclotomicSubfield {ζ : L} (hζ : IsPrimitiveRoot ζ p) (hp2 : p ≠ 2) :
    Module.finrank ℚ (maxRealCyclotomicSubfield ζ) = (p - 1) / 2 := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  obtain ⟨t, ht⟩ := hp_odd
  have hm2 : 2 * ((p - 1) / 2) = p - 1 := by omega
  let K := maxRealCyclotomicSubfield ζ
  have hζ_mem : ζ + ζ⁻¹ ∈ K := by
    change ζ + ζ⁻¹ ∈ maxRealCyclotomicSubfield ζ
    rw [maxRealCyclotomicSubfield_def]
    exact IntermediateField.mem_adjoin_simple_self ℚ (ζ + ζ⁻¹)
  have hle2 : Module.finrank K L ≤ 2 := by
    let P : K[X] := X ^ 2 - C ⟨ζ + ζ⁻¹, hζ_mem⟩ * X + 1
    have hP_monic : P.Monic := by
      rw [show P = X ^ 2 + (-C ⟨ζ + ζ⁻¹, hζ_mem⟩ * X + 1) by dsimp [P]; ring]
      exact Polynomial.monic_X_pow_add (by compute_degree!)
    have haeval : Polynomial.aeval ζ P = 0 := by
      have hne : ζ ≠ 0 := hζ.ne_zero prime_ne_zero
      simp only [P, map_add, map_sub, map_mul, map_pow, map_one, aeval_C, aeval_X]
      change ζ ^ 2 - (ζ + ζ⁻¹) * ζ + 1 = 0
      field_simp [hne]; ring
    have hKtop : IntermediateField.adjoin K ({ζ} : Set L) = ⊤ := by
      rw [_root_.eq_top_iff]
      intro x _
      have hxQ : x ∈ Algebra.adjoin ℚ ({ζ} : Set L) := by
        rw [IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ]; trivial
      refine Algebra.adjoin_induction (fun z hz ↦ ?_) (fun q ↦ ?_)
        (fun _ _ _ _ ha hb ↦ (IntermediateField.adjoin K {ζ}).add_mem ha hb)
        (fun _ _ _ _ ha hb ↦ (IntermediateField.adjoin K {ζ}).mul_mem ha hb) hxQ
      · rw [Set.mem_singleton_iff.mp hz]
        exact IntermediateField.mem_adjoin_simple_self K ζ
      · exact IntermediateField.algebraMap_mem (IntermediateField.adjoin K {ζ})
          (algebraMap ℚ K q)
    rw [← IntermediateField.finrank_top', ← hKtop,
      IntermediateField.adjoin.finrank ⟨P, hP_monic, haeval⟩]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd K ζ haeval) hP_monic.ne_zero).trans
      (by dsimp [P]; compute_degree!)
  have hne_top : K ≠ ⊤ := by
    intro htop
    have hζK : ζ ∈ K := htop ▸ IntermediateField.mem_top
    have hfix := conjLAut_apply_eq_self_of_mem_maxReal hζ hζK
    rw [conjLAut_zeta hζ] at hfix
    have hsq : ζ ^ 2 = 1 := by
      have hne : ζ ≠ 0 := hζ.ne_zero prime_ne_zero
      calc ζ ^ 2 = ζ * ζ := sq ζ
        _ = ζ * ζ⁻¹ := by nth_rw 2 [← hfix]
        _ = 1 := mul_inv_cancel₀ hne
    have hdvd := hζ.dvd_of_pow_eq_one 2 hsq
    have : p = 2 := by
      rcases Nat.dvd_prime (by decide : Nat.Prime 2) |>.mp hdvd with h1 | h2
      · exact absurd h1 (Fact.out : p.Prime).ne_one
      · exact h2
    exact hp2 this
  have hgt1 : 1 < Module.finrank K L := by
    by_contra hle1
    have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {p} ℚ L
    have : FiniteDimensional ℚ K := Module.Finite.left ℚ K L
    have : FiniteDimensional K L := Module.Finite.right ℚ K L
    have h1 : Module.finrank K L = 1 := by
      have hpos : 0 < Module.finrank K L := Module.finrank_pos
      omega
    have hmul := Module.finrank_mul_finrank ℚ K L
    rw [h1, mul_one] at hmul
    have htop : K.toSubalgebra.toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq hmul
    exact hne_top (_root_.eq_top_iff.mpr fun x _ ↦
      show x ∈ K.toSubalgebra.toSubmodule from htop ▸ Submodule.mem_top)
  have hKL : Module.finrank K L = 2 := by omega
  have hmul := Module.finrank_mul_finrank ℚ K L
  have hLdim : Module.finrank ℚ L = p - 1 := by
    rw [IsCyclotomicExtension.finrank L (cyclotomic_irr (p := p)), Nat.totient_prime Fact.out]
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by
    calc 2 * Module.finrank ℚ (maxRealCyclotomicSubfield ζ)
        = Module.finrank ℚ K * Module.finrank K L := by rw [hKL, mul_comm]
      _ = Module.finrank ℚ L := hmul
      _ = p - 1 := hLdim
      _ = 2 * ((p - 1) / 2) := hm2.symm)

omit [NumberField L] hL in
private lemma maxRealVec_mem_adjoin_int {ζ : L} (hζ : IsPrimitiveRoot ζ p) (i : ℕ) :
    maxRealVec ζ i ∈ Algebra.adjoin ℤ ({ζ + ζ⁻¹} : Set L) := by
  dsimp only [maxRealVec]
  split_ifs
  · exact Subalgebra.one_mem _
  · exact zeta_pow_add_inv_mem_adjoin_int hζ i

omit hL in
private lemma maxRealVec_mem_maxReal {ζ : L} (hζ : IsPrimitiveRoot ζ p) (i : ℕ) :
    maxRealVec ζ i ∈ maxRealCyclotomicSubfield ζ := by
  dsimp only [maxRealVec]
  split_ifs
  · exact (maxRealCyclotomicSubfield ζ).one_mem
  · exact zeta_pow_add_inv_mem_maxReal hζ i

private noncomputable def maxRealBasisQ {ζ : L} (hζ : IsPrimitiveRoot ζ p) (hp2 : p ≠ 2) :
    Basis (Fin ((p - 1) / 2)) ℚ (maxRealCyclotomicSubfield ζ) :=
  let vecK : Fin ((p - 1) / 2) → maxRealCyclotomicSubfield ζ :=
    fun i ↦ ⟨maxRealVec ζ (i : ℕ), maxRealVec_mem_maxReal hζ (i : ℕ)⟩
  let hliK : LinearIndependent ℚ vecK :=
    (maxReal_basisVec_linearIndependent hζ hp2).of_comp
      (maxRealCyclotomicSubfield ζ).val.toLinearMap
  let hcard : Fintype.card (Fin ((p - 1) / 2)) =
      Module.finrank ℚ (maxRealCyclotomicSubfield ζ) := by
    rw [Fintype.card_fin, finrank_maxRealCyclotomicSubfield hζ hp2]
  basisOfLinearIndependentOfCardEqFinrank' vecK hliK hcard

private lemma maxRealBasisQ_apply {ζ : L} (hζ : IsPrimitiveRoot ζ p) (hp2 : p ≠ 2)
    (i : Fin ((p - 1) / 2)) :
    (maxRealBasisQ hζ hp2 i : L) = maxRealVec ζ (i : ℕ) := by
  simp [maxRealBasisQ]

private lemma exists_int_coords_of_isIntegral_maxReal {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (hp2 : p ≠ 2) {x : maxRealCyclotomicSubfield ζ} (hx : IsIntegral ℤ (x : L)) :
    ∃ z : Fin ((p - 1) / 2) → ℤ, (x : L) = ∑ i, z i • maxRealVec ζ (i : ℕ) := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  obtain ⟨t, ht⟩ := hp_odd
  have hp3 : 3 ≤ p := Nat.succ_le_of_lt ((Fact.out : p.Prime).two_le.lt_of_ne hp2.symm)
  have hm_pos : 0 < (p - 1) / 2 := by omega
  have hm2 : 2 * ((p - 1) / 2) = p - 1 := by omega
  let bK := maxRealBasisQ hζ hp2
  let c : Fin ((p - 1) / 2) → ℚ := fun i ↦ bK.repr x i
  have hx_eq : (x : L) = ∑ i : Fin ((p - 1) / 2), c i • maxRealVec ζ (i : ℕ) := by
    have hsum := congrArg (maxRealCyclotomicSubfield ζ).val.toLinearMap (bK.sum_repr x).symm
    rw [map_sum] at hsum
    refine hsum.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [map_smul]
    exact congrArg (c i • ·) (maxRealBasisQ_apply hζ hp2 i)
  have hx_shift := hx_eq.trans (maxReal_sum_eq_shifted_sum hζ hp2 hm_pos c)
  let xO : 𝓞 L := ⟨(x : L), hx⟩
  let zL : Fin (p - 1) → ℤ := fun j ↦ (cyclotomicShiftedBasisZ hζ).repr xO j
  have hxO : (x : L) = ∑ j : Fin (p - 1), (zL j : ℚ) • ζ ^ ((j : ℕ) + 1) := by
    have hsum := congrArg (algebraMap (𝓞 L) L) ((cyclotomicShiftedBasisZ hζ).sum_repr xO).symm
    rw [map_sum] at hsum
    refine hsum.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [map_zsmul, show algebraMap (𝓞 L) L (cyclotomicShiftedBasisZ hζ j) =
      ζ ^ ((j : ℕ) + 1) from coe_cyclotomicShiftedBasisZ hζ j, Int.cast_smul_eq_zsmul ℚ]
  have hdz : ∀ j : Fin (p - 1), maxRealToShiftedCoeff p hm_pos c j = (zL j : ℚ) := by
    have heq : ∑ j : Fin (p - 1),
        (maxRealToShiftedCoeff p hm_pos c j - (zL j : ℚ)) • ζ ^ ((j : ℕ) + 1) = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, ← hx_shift, ← hxO, sub_self]
    exact fun j ↦ sub_eq_zero.mp (shifted_zeta_coeff_eq_zero hζ
      (fun k ↦ maxRealToShiftedCoeff p hm_pos c k - (zL k : ℚ)) heq j)
  have hz0 := hdz ⟨(p - 1) / 2 - 1, by omega⟩
  dsimp only [maxRealToShiftedCoeff] at hz0
  have h1 : ¬((p - 1) / 2 - 1 + 1 < (p - 1) / 2) := by omega
  have h2 : ¬(p - (p - 1) / 2 < (p - 1) / 2 - 1 + 1) := by omega
  rw [dite_eq_right h1, dite_eq_right h2, add_zero] at hz0
  have hc0 : c ⟨0, hm_pos⟩ = (-zL ⟨(p - 1) / 2 - 1, by omega⟩ : ℤ) := by
    push_cast; linarith
  let z : Fin ((p - 1) / 2) → ℤ := fun i ↦
    if (i : ℕ) = 0 then -zL ⟨(p - 1) / 2 - 1, by omega⟩
    else zL ⟨(i : ℕ) - 1, by have := i.2; omega⟩ - zL ⟨(p - 1) / 2 - 1, by omega⟩
  refine ⟨z, ?_⟩
  rw [hx_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hci : c i = (z i : ℚ) := by
    by_cases hi0 : (i : ℕ) = 0
    · simp only [z, ite_eq_left hi0]
      exact (congrArg c (Fin.ext (by simpa))).trans hc0
    · have hzi := hdz ⟨(i : ℕ) - 1, by have := i.2; omega⟩
      dsimp only [maxRealToShiftedCoeff] at hzi
      have hlt : (i : ℕ) - 1 + 1 < (p - 1) / 2 := by have := i.2; omega
      rw [dite_eq_left hlt, hc0] at hzi
      simp only [z, ite_eq_right hi0]
      rw [show i = ⟨(i : ℕ) - 1 + 1, hlt⟩ from Fin.ext (by dsimp; omega)]
      push_cast; linarith
  rw [hci, Int.cast_smul_eq_zsmul]

/-- For any prime $p$, the ring of algebraic integers of the maximal real subfield
$\mathbb{Q}(\zeta_p + \zeta_p^{-1})$ equals $\mathbb{Z}[\zeta_p + \zeta_p^{-1}]$. -/
theorem ringOfIntegers_maxReal_eq_adjoin {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (x : L) (hx : x ∈ maxRealCyclotomicSubfield ζ) :
    IsIntegral ℤ x ↔ x ∈ Algebra.adjoin ℤ ({ζ + ζ⁻¹} : Set L) := by
  refine ⟨fun hint ↦ ?_, fun hmem ↦ isIntegral_maxReal_of_mem_adjoin hζ hmem⟩
  rcases eq_or_ne p 2 with rfl | hp2
  · have hζ_eq : ζ = -1 := by
      have hsq : (ζ - 1) * (ζ + 1) = 0 := by linear_combination hζ.pow_eq_one
      exact eq_neg_iff_add_eq_zero.mpr
        ((mul_eq_zero.mp hsq).resolve_left (sub_ne_zero.mpr (hζ.ne_one (by decide))))
    refine Algebra.adjoin_le ?_ ((ringOfIntegers_cyclotomic_eq_adjoin hζ x).mp hint)
    rintro y hy; rw [Set.mem_singleton_iff.mp hy, hζ_eq]; exact neg_mem (one_mem _)
  · obtain ⟨z, hz⟩ := exists_int_coords_of_isIntegral_maxReal hζ hp2 (x := ⟨x, hx⟩) hint
    change ((⟨x, hx⟩ : maxRealCyclotomicSubfield ζ) : L) ∈ _; rw [hz]
    exact Subalgebra.sum_mem _ fun i _ ↦
      Subalgebra.zsmul_mem _ (maxRealVec_mem_adjoin_int hζ (i : ℕ)) (z i)

private noncomputable def maxRealVecO {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (i : Fin ((p - 1) / 2)) : 𝓞 (maxRealCyclotomicSubfield ζ) :=
  ⟨⟨maxRealVec ζ (i : ℕ), maxRealVec_mem_maxReal hζ (i : ℕ)⟩,
    (mem_integralClosure_iff ℤ (maxRealCyclotomicSubfield ζ)).mpr <|
      (isIntegral_algHom_iff
        (IsScalarTower.toAlgHom ℤ (maxRealCyclotomicSubfield ζ) L) Subtype.val_injective).mp
        (isIntegral_maxReal_of_mem_adjoin hζ (maxRealVec_mem_adjoin_int hζ (i : ℕ)))⟩

private lemma maxRealVecO_li {ζ : L} (hζ : IsPrimitiveRoot ζ p) (hp2 : p ≠ 2) :
    LinearIndependent ℤ (maxRealVecO hζ) := by
  have hliQ := (maxRealBasisQ hζ hp2).linearIndependent.restrict_scalars' ℤ
  have heq : (IsScalarTower.toAlgHom ℤ (𝓞 (maxRealCyclotomicSubfield ζ))
      (maxRealCyclotomicSubfield ζ)).toLinearMap ∘ maxRealVecO hζ = maxRealBasisQ hζ hp2 :=
    funext fun i ↦ Subtype.ext (maxRealBasisQ_apply hζ hp2 i).symm
  rw [← heq] at hliQ
  exact hliQ.of_comp (IsScalarTower.toAlgHom ℤ (𝓞 (maxRealCyclotomicSubfield ζ))
    (maxRealCyclotomicSubfield ζ)).toLinearMap

private lemma maxRealVecO_span {ζ : L} (hζ : IsPrimitiveRoot ζ p) (hp2 : p ≠ 2) :
    ⊤ ≤ Submodule.span ℤ (Set.range (maxRealVecO hζ)) := by
  intro y _
  have hyL : IsIntegral ℤ ((y : maxRealCyclotomicSubfield ζ) : L) :=
    (RingOfIntegers.isIntegral_coe y).map (maxRealCyclotomicSubfield ζ).val.toIntAlgHom
  obtain ⟨z, hz⟩ := exists_int_coords_of_isIntegral_maxReal hζ hp2 hyL
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨z, Subtype.ext (Subtype.ext ?_)⟩
  change (IsScalarTower.toAlgHom ℤ (𝓞 (maxRealCyclotomicSubfield ζ)) L)
    (∑ i, z i • maxRealVecO hζ i) = ((y : maxRealCyclotomicSubfield ζ) : L)
  rw [map_sum, hz]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_zsmul]; rfl

/-- The integral basis $\{1, \zeta + \zeta^{-1}, \dots, \zeta^{(p-3)/2} + \zeta^{-(p-3)/2}\}$
of $\mathcal{O}_{\mathbb{Q}(\zeta_p + \zeta_p^{-1})}$ for an odd prime $p$. -/
noncomputable def maxRealCyclotomicBasis {ζ : L} (hζ : IsPrimitiveRoot ζ p) (hp2 : p ≠ 2) :
    Basis (Fin ((p - 1) / 2)) ℤ (𝓞 (maxRealCyclotomicSubfield ζ)) :=
  Basis.mk (maxRealVecO_li hζ hp2) (maxRealVecO_span hζ hp2)

/-- Evaluation of `maxRealCyclotomicBasis` in $L$. -/
@[simp]
theorem coe_maxRealCyclotomicBasis {ζ : L} (hζ : IsPrimitiveRoot ζ p) (hp2 : p ≠ 2)
    (i : Fin ((p - 1) / 2)) :
    (((maxRealCyclotomicBasis hζ hp2 i : 𝓞 (maxRealCyclotomicSubfield ζ)) :
      maxRealCyclotomicSubfield ζ) : L) =
      if (i : ℕ) = 0 then 1 else ζ ^ (i : ℕ) + (ζ ^ (i : ℕ))⁻¹ := by
  change ((algebraMap (𝓞 (maxRealCyclotomicSubfield ζ)) (maxRealCyclotomicSubfield ζ)
    (maxRealCyclotomicBasis hζ hp2 i) : maxRealCyclotomicSubfield ζ) : L) = _
  rw [maxRealCyclotomicBasis, Basis.mk_apply, maxRealVecO, RingOfIntegers.map_mk]
  simp [maxRealVec, inv_pow]

end MaxRealBasis

section SubfieldsAndNormalBasis

private lemma cyclic_aut_cyclotomic :
    have : NeZero p := ⟨prime_ne_zero⟩
    IsCyclic (L ≃ₐ[ℚ] L) := by
  have : NeZero p := ⟨prime_ne_zero⟩
  have : IsCyclic (ZMod p)ˣ := @ZMod.isCyclic_units_prime p Fact.out
  exact IsCyclotomicExtension.isCyclic_aut (n := p) ℚ L

private lemma exists_primitive_root_mod (q : ℕ) [Fact q.Prime] :
    ∃ u : ℕ, orderOf (u : ZMod q) = q - 1 := by
  obtain ⟨u0, hu0⟩ := (@ZMod.isCyclic_units_prime q Fact.out).exists_generator
  refine ⟨(u0 : ZMod q).val, ?_⟩
  rw [ZMod.natCast_zmod_val, ← Units.coeHom_apply u0,
    orderOf_injective (Units.coeHom (ZMod q)) Units.coeHom_injective,
    (ZMod.orderOf_eq_pred_iff_zpowers_eq_top u0).mpr]
  ext x; simpa using hu0 x

include hL in
private lemma card_aut_cyclotomic : Nat.card (L ≃ₐ[ℚ] L) = p - 1 := by
  have : NeZero p := ⟨prime_ne_zero⟩
  rw [IsCyclotomicExtension.card_aut_eq_totient ℚ L (cyclotomic_irr (p := p)),
    Nat.totient_prime Fact.out]

include hL in
private lemma comm_aut_cyclotomic (σ τ : L ≃ₐ[ℚ] L) : σ * τ = τ * σ := by
  let χ := IsCyclotomicExtension.autEquivPow L (cyclotomic_irr (p := p))
  exact χ.injective (by rw [map_mul, map_mul, mul_comm])

include hL in
private lemma normal_fixingSubgroup (K : IntermediateField ℚ L) : K.fixingSubgroup.Normal :=
  ⟨fun g hg x ↦ by
    rw [show x * g * x⁻¹ = g from by
      rw [comm_aut_cyclotomic (p := p) x g, mul_assoc, mul_inv_cancel, mul_one]]
    exact hg⟩

include hL in
/-- Every intermediate field $K \subseteq L$ is Galois over $\mathbb{Q}$. -/
theorem isGalois_subfield (K : IntermediateField ℚ L) : IsGalois ℚ K := by
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {p} ℚ L
  have : IsGalois ℚ L := IsCyclotomicExtension.isGalois {p} ℚ L
  have : K.fixingSubgroup.Normal := normal_fixingSubgroup (p := p) K
  rw [← IsGalois.fixedField_fixingSubgroup K]
  exact inferInstance

include hL in
private lemma isNormal_subfield (K : IntermediateField ℚ L) : Normal ℚ K :=
  (isGalois_subfield (p := p) K).to_normal

/-- Generator $\sigma_u \in \mathrm{Gal}(L/\mathbb{Q})$ satisfying $\sigma_u(\zeta) = \zeta^u$
for a primitive root $u$ modulo $p$. -/
@[expose] noncomputable def sigmaGen (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) : L ≃ₐ[ℚ] L :=
  (IsCyclotomicExtension.autEquivPow L
    (Polynomial.cyclotomic.irreducible_rat (Fact.out : p.Prime).pos)).symm
      (ZMod.isUnit_natCast_of_orderOf_eq_pred hu).unit

/-- Unfolding identity for `sigmaGen`. -/
theorem sigmaGen_def (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) :
    sigmaGen (L := L) u hu = (IsCyclotomicExtension.autEquivPow L
      (Polynomial.cyclotomic.irreducible_rat (Fact.out : p.Prime).pos)).symm
        (ZMod.isUnit_natCast_of_orderOf_eq_pred hu).unit := rfl

/-- Action of $\sigma_u$ on a primitive $p$-th root of unity: $\sigma_u(\zeta) = \zeta^u$. -/
@[simp]
theorem sigmaGen_zeta {ζ : L} (hζ : IsPrimitiveRoot ζ p) (u : ℕ)
    (hu : orderOf (u : ZMod p) = p - 1) :
    sigmaGen u hu ζ = ζ ^ u := by
  dsimp only [sigmaGen]
  rw [IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one L (cyclotomic_irr (p := p)) _
    hζ.pow_eq_one, MulEquiv.apply_symm_apply, IsUnit.unit_spec, ZMod.val_natCast,
    pow_mod_eq_pow hζ.pow_eq_one]

/-- The order of $\sigma_u$ in $\mathrm{Gal}(L/\mathbb{Q})$ is $p - 1$. -/
theorem orderOf_sigmaGen (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) :
    orderOf (sigmaGen (L := L) u hu) = p - 1 := by
  let χ := IsCyclotomicExtension.autEquivPow L (cyclotomic_irr (p := p))
  rw [sigmaGen_def, ← orderOf_injective χ.toMonoidHom χ.injective, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply]
  exact ZMod.orderOf_unit_eq_pred_of_natCast hu

/-- $\sigma_u$ generates $\mathrm{Gal}(L/\mathbb{Q})$. -/
theorem zpowers_sigmaGen_eq_top (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) :
    Subgroup.zpowers (sigmaGen (L := L) u hu) = ⊤ :=
  Subgroup.eq_top_of_card_eq _ <| by
    rw [Nat.card_zpowers, orderOf_sigmaGen u hu, card_aut_cyclotomic (p := p)]

/-- For any subfield $K \subseteq L$, $[K:\mathbb{Q}] \mid p - 1$. -/
theorem finrank_subfield_dvd (K : IntermediateField ℚ L) : Module.finrank ℚ K ∣ p - 1 := by
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {p} ℚ L
  have : NeZero p := ⟨prime_ne_zero⟩
  have hmul := Module.finrank_mul_finrank ℚ K L
  rw [IsCyclotomicExtension.finrank L (cyclotomic_irr (p := p)),
    Nat.totient_prime Fact.out] at hmul
  exact ⟨Module.finrank K L, hmul.symm⟩

/-- For any subfield $K \subseteq L$, $[L:K] = (p - 1) / [K:\mathbb{Q}]$. -/
theorem finrank_over_subfield_eq (K : IntermediateField ℚ L) :
    Module.finrank K L = (p - 1) / Module.finrank ℚ K := by
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {p} ℚ L
  have : FiniteDimensional ℚ K := Module.Finite.left ℚ K L
  have : NeZero p := ⟨prime_ne_zero⟩
  have hmul := Module.finrank_mul_finrank ℚ K L
  rw [IsCyclotomicExtension.finrank L (cyclotomic_irr (p := p)),
    Nat.totient_prime Fact.out] at hmul
  have hk : 0 < Module.finrank ℚ K := Module.finrank_pos
  exact (Nat.div_eq_of_eq_mul_right hk hmul.symm).symm

/-- For every divisor $s \mid p - 1$, there exists a unique subfield $K \subseteq L$ with
$[K : \mathbb{Q}] = s$. -/
theorem existsUnique_subfield_finrank_eq {s : ℕ} (hs : s ∣ p - 1) :
    ∃! K : IntermediateField ℚ L, Module.finrank ℚ K = s := by
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {p} ℚ L
  have : IsGalois ℚ L := IsCyclotomicExtension.isGalois {p} ℚ L
  have : NeZero p := ⟨prime_ne_zero⟩
  have : IsCyclic (L ≃ₐ[ℚ] L) := cyclic_aut_cyclotomic (p := p)
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := L ≃ₐ[ℚ] L)
  have hσ_ord : orderOf σ = p - 1 := hσ.trans (card_aut_cyclotomic (p := p))
  let r := (p - 1) / s
  have hrs : r * s = p - 1 := Nat.div_mul_cancel hs
  let H : Subgroup (L ≃ₐ[ℚ] L) := Subgroup.zpowers (σ ^ s)
  have hcardH : Nat.card H = r := by
    rw [Nat.card_zpowers, orderOf_pow, hσ_ord, Nat.gcd_eq_right hs]
  let K₀ := IntermediateField.fixedField H
  have hfinK₀ : Module.finrank ℚ K₀ = s := by
    have hmul := Module.finrank_mul_finrank ℚ K₀ L
    rw [IsCyclotomicExtension.finrank L (cyclotomic_irr (p := p)), Nat.totient_prime Fact.out,
      IntermediateField.finrank_fixedField_eq_card, hcardH] at hmul
    have hr_pos : 0 < r := Nat.div_pos (Nat.le_of_dvd pred_prime_pos hs)
      (Nat.pos_of_dvd_of_pos hs pred_prime_pos)
    exact Nat.eq_of_mul_eq_mul_right hr_pos (hmul.trans (mul_comm r s ▸ hrs).symm)
  refine ⟨K₀, hfinK₀, fun K hK ↦ ?_⟩
  have hmul := Module.finrank_mul_finrank ℚ K L
  rw [IsCyclotomicExtension.finrank L (cyclotomic_irr (p := p)), Nat.totient_prime Fact.out,
    hK] at hmul
  have hs_pos : 0 < s := Nat.pos_of_dvd_of_pos hs pred_prime_pos
  have hcardK : Nat.card K.fixingSubgroup = r := by
    rw [← IntermediateField.finrank_fixedField_eq_card, IsGalois.fixedField_fixingSubgroup K]
    exact Nat.eq_of_mul_eq_mul_left hs_pos (hmul.trans (mul_comm r s ▸ hrs).symm)
  have hH_eq : K.fixingSubgroup = H :=
    IsCyclic.subgroup_eq_iff_card_eq.mpr (hcardK.trans hcardH.symm)
  rw [← IsGalois.fixedField_fixingSubgroup K, hH_eq]

include hL in
/-- $\mathrm{Gal}(K/\mathbb{Q})$ is cyclic for every intermediate field $K \subseteq L$. -/
theorem isCyclic_aut_subfield (K : IntermediateField ℚ L) : IsCyclic (K ≃ₐ[ℚ] K) := by
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {p} ℚ L
  have : IsGalois ℚ L := IsCyclotomicExtension.isGalois {p} ℚ L
  have : Normal ℚ K := isNormal_subfield (p := p) K
  have : IsCyclic (L ≃ₐ[ℚ] L) := cyclic_aut_cyclotomic (p := p)
  exact isCyclic_of_surjective (AlgEquiv.restrictNormalHom K)
    (AlgEquiv.restrictNormalHom_surjective L)

include hL in
/-- $\mathrm{Gal}(L/K)$ is cyclic for every intermediate field $K \subseteq L$. -/
theorem isCyclic_aut_over_subfield (K : IntermediateField ℚ L) : IsCyclic (L ≃ₐ[K] L) := by
  have : IsCyclic (L ≃ₐ[ℚ] L) := cyclic_aut_cyclotomic (p := p)
  exact isCyclic_of_injective K.fixingSubgroupEquiv.symm.toMonoidHom
    K.fixingSubgroupEquiv.symm.injective

include hL in
/-- $\mathrm{Gal}(L/K)$ fixes $K$, corresponding to the subgroup $\langle \sigma_u^s \rangle$. -/
theorem fixingSubgroup_eq_zpowers_sigmaGen_pow (K : IntermediateField ℚ L) (u : ℕ)
    (hu : orderOf (u : ZMod p) = p - 1) :
    K.fixingSubgroup = Subgroup.zpowers ((sigmaGen (L := L) u hu) ^ (Module.finrank ℚ K)) := by
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {p} ℚ L
  have : IsGalois ℚ L := IsCyclotomicExtension.isGalois {p} ℚ L
  have : IsCyclic (L ≃ₐ[ℚ] L) := cyclic_aut_cyclotomic (p := p)
  have hs := finrank_subfield_dvd (p := p) (L := L) K
  apply IsCyclic.subgroup_eq_iff_card_eq.mpr
  rw [← IntermediateField.finrank_fixedField_eq_card, IsGalois.fixedField_fixingSubgroup K,
    finrank_over_subfield_eq (p := p) K, Nat.card_zpowers, orderOf_pow, orderOf_sigmaGen u hu,
    Nat.gcd_eq_right hs]

/-- The restricted automorphism $\theta = \sigma_u|_K \in \mathrm{Gal}(K/\mathbb{Q})$. -/
noncomputable def thetaGen (K : IntermediateField ℚ L) (u : ℕ)
    (hu : orderOf (u : ZMod p) = p - 1) : K ≃ₐ[ℚ] K := by
  have : Normal ℚ K := isNormal_subfield (p := p) K
  exact (sigmaGen (L := L) u hu).restrictNormal K

/-- Compatibility of `thetaGen` with `sigmaGen` inside $L$. -/
@[simp]
theorem coe_thetaGen_apply (K : IntermediateField ℚ L) (u : ℕ)
    (hu : orderOf (u : ZMod p) = p - 1) (x : K) :
    ((thetaGen K u hu x : K) : L) = sigmaGen (L := L) u hu (x : L) := by
  have : Normal ℚ K := isNormal_subfield (p := p) K
  exact AlgEquiv.restrictNormal_commutes (sigmaGen (L := L) u hu) K x

/-- Compatibility of powers of `thetaGen` with powers of `sigmaGen` inside $L$. -/
theorem coe_thetaGen_pow_apply (K : IntermediateField ℚ L) (u : ℕ)
    (hu : orderOf (u : ZMod p) = p - 1) (k : ℕ) (x : K) :
    (((thetaGen K u hu ^ k) x : K) : L) = ((sigmaGen (L := L) u hu) ^ k) (x : L) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ', AlgEquiv.mul_apply, coe_thetaGen_apply, ih]

/-- The order of $\theta = \sigma_u|_K$ in $\mathrm{Gal}(K/\mathbb{Q})$ equals $[K:\mathbb{Q}]$. -/
theorem orderOf_thetaGen (K : IntermediateField ℚ L) (u : ℕ)
    (hu : orderOf (u : ZMod p) = p - 1) :
    orderOf (thetaGen K u hu) = Module.finrank ℚ K := by
  have : Normal ℚ K := isNormal_subfield (p := p) K
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {p} ℚ L
  have : IsGalois ℚ L := IsCyclotomicExtension.isGalois {p} ℚ L
  have : FiniteDimensional ℚ K := Module.Finite.left ℚ K L
  have hs_pos : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hpow : ∀ n : ℕ, (thetaGen K u hu) ^ n = 1 ↔ Module.finrank ℚ K ∣ n := by
    intro n
    change ((AlgEquiv.restrictNormalHom K) (sigmaGen u hu)) ^ n = 1 ↔ Module.finrank ℚ K ∣ n
    rw [← map_pow]
    change ((sigmaGen (L := L) u hu) ^ n).restrictNormal K = 1 ↔ Module.finrank ℚ K ∣ n
    rw [AlgEquiv.restrictNormal_eq_one_iff, ← IntermediateField.mem_fixingSubgroup_iff,
      fixingSubgroup_eq_zpowers_sigmaGen_pow K u hu, Subgroup.mem_zpowers_iff]
    constructor
    · rintro ⟨a, ha⟩
      have heq : (sigmaGen (L := L) u hu) ^ (a * Module.finrank ℚ K) =
          (sigmaGen (L := L) u hu) ^ (n : ℤ) := by
        rw [mul_comm a _, zpow_mul, zpow_natCast, ha, zpow_natCast]
      have hd := zpow_eq_zpow_iff_modEq.mp heq
      rw [orderOf_sigmaGen u hu] at hd
      have hdvd_mod : (Module.finrank ℚ K : ℤ) ∣ ((p - 1 : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr (finrank_subfield_dvd K)
      have hdiv : (Module.finrank ℚ K : ℤ) ∣ (a * Module.finrank ℚ K - n) :=
        hdvd_mod.trans hd.symm.dvd
      have hdivn : (Module.finrank ℚ K : ℤ) ∣ (n : ℤ) := by
        have := dvd_sub (dvd_mul_left (Module.finrank ℚ K : ℤ) a) hdiv
        simpa using this
      exact Int.natCast_dvd_natCast.mp hdivn
    · rintro ⟨k, rfl⟩
      exact ⟨(k : ℤ), by rw [zpow_natCast, ← pow_mul, mul_comm]⟩
  rw [orderOf_eq_iff hs_pos]
  exact ⟨(hpow _).mpr dvd_rfl, fun d hd h0 h ↦ Nat.not_dvd_of_pos_of_lt h0 hd ((hpow d).mp h)⟩

/-- $\theta = \sigma_u|_K$ generates $\mathrm{Gal}(K/\mathbb{Q})$. -/
theorem zpowers_thetaGen_eq_top (K : IntermediateField ℚ L) (u : ℕ)
    (hu : orderOf (u : ZMod p) = p - 1) :
    Subgroup.zpowers (thetaGen K u hu) = ⊤ := by
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {p} ℚ L
  have : FiniteDimensional ℚ K := Module.Finite.left ℚ K L
  have : IsGalois ℚ K := isGalois_subfield (p := p) K
  exact Subgroup.eq_top_of_card_eq _ <| by
    rw [Nat.card_zpowers, orderOf_thetaGen K u hu, IsGalois.card_aut_eq_finrank]

/-- The relative trace generator $t = \mathrm{Tr}_{L/K}(\zeta) \in K$. -/
@[expose] noncomputable def traceGen (K : IntermediateField ℚ L) (ζ : L) : K :=
  Algebra.trace K L ζ

/-- Unfolding identity for `traceGen`. -/
theorem traceGen_def (K : IntermediateField ℚ L) (ζ : L) :
    traceGen K ζ = Algebra.trace K L ζ := rfl

private lemma algebraMap_trace_congr {K₁ K₂ : IntermediateField ℚ L} (h : K₁ = K₂) (x : L) :
    algebraMap K₁ L (Algebra.trace K₁ L x) = algebraMap K₂ L (Algebra.trace K₂ L x) := by
  subst h; rfl

/-- Inside $L$, $t = \mathrm{Tr}_{L/K}(\zeta)$ equals the Gaussian period
$\sum_{j=0}^{r-1} \zeta^{u^{j s}}$. -/
theorem coe_traceGen_eq_sum (K : IntermediateField ℚ L) {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) :
    (traceGen K ζ : L) = ∑ j ∈ Finset.range ((p - 1) / Module.finrank ℚ K),
      ζ ^ (u ^ (j * Module.finrank ℚ K)) := by
  have hm := ZMod.orderOf_unit_eq_pred_of_natCast hu
  have hgp := ZMod.algebraMap_trace_fixedField_zeta (K := L) (finrank_subfield_dvd K) hζ hm
  have hK_eq : K = IntermediateField.fixedField
      (Subgroup.zpowers ((sigmaGen (L := L) u hu) ^ (Module.finrank ℚ K))) := by
    have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {p} ℚ L
    have : IsGalois ℚ L := IsCyclotomicExtension.isGalois {p} ℚ L
    rw [← fixingSubgroup_eq_zpowers_sigmaGen_pow K u hu, IsGalois.fixedField_fixingSubgroup K]
  have htrace : (traceGen K ζ : L) = ZMod.gaussianPeriod ζ p (Module.finrank ℚ K)
      (ZMod.isUnit_natCast_of_orderOf_eq_pred hu).unit :=
    (algebraMap_trace_congr hK_eq ζ).trans hgp
  rw [htrace]
  exact ZMod.gaussianPeriod_eq_sum_pow_natCast hζ.pow_eq_one _ (IsUnit.unit_spec _)

/-- Action of $\theta^i$ on $t$ inside $L$:
$\theta^i(t) = \sum_{j=0}^{r-1} \zeta^{u^{j s + i}}$. -/
theorem coe_thetaGen_pow_traceGen (K : IntermediateField ℚ L) {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) (i : ℕ) :
    (((thetaGen K u hu ^ i) (traceGen K ζ) : K) : L) =
      ∑ j ∈ Finset.range ((p - 1) / Module.finrank ℚ K),
        ζ ^ (u ^ (j * Module.finrank ℚ K + i)) := by
  rw [coe_thetaGen_pow_apply, coe_traceGen_eq_sum K hζ u hu, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsig : ∀ k : ℕ, (sigmaGen (L := L) u hu ^ k) ζ = ζ ^ (u ^ k) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, AlgEquiv.mul_apply, sigmaGen_zeta hζ u hu, map_pow, ih, ← pow_mul, pow_succ]
  rw [map_pow, hsig i, ← pow_mul, ← pow_add, add_comm]

/-- $t = \mathrm{Tr}_{L/K}(\zeta)$ is an algebraic integer in $\mathcal{O}_K$. -/
theorem isIntegral_traceGen (K : IntermediateField ℚ L) {ζ : L} (hζ : IsPrimitiveRoot ζ p) :
    IsIntegral ℤ (traceGen K ζ) := by
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {p} ℚ L
  have : IsGalois ℚ L := IsCyclotomicExtension.isGalois {p} ℚ L
  have : FiniteDimensional ℚ K := Module.Finite.left ℚ K L
  have : FiniteDimensional K L := Module.Finite.right ℚ K L
  have : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L
  have hintL : IsIntegral ℤ ((traceGen K ζ : K) : L) := by
    rw [traceGen_def, show ((Algebra.trace K L ζ : K) : L) = algebraMap K L (Algebra.trace K L ζ)
      from rfl, trace_eq_sum_automorphisms]
    exact IsIntegral.sum _ fun τ _ ↦ (hζ.map_of_injective τ.injective).isIntegral prime_pos
  exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ K L) Subtype.val_injective).mp hintL

/-- The integral trace generator $t = \mathrm{Tr}_{L/K}(\zeta)$ as an element of $\mathcal{O}_K$. -/
@[expose] noncomputable def traceGenInt (K : IntermediateField ℚ L) {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) : 𝓞 K :=
  ⟨traceGen K ζ, isIntegral_traceGen K hζ⟩

/-- Coercion of `traceGenInt` to $K$. -/
@[simp]
theorem coe_traceGenInt (K : IntermediateField ℚ L) {ζ : L} (hζ : IsPrimitiveRoot ζ p) :
    ((traceGenInt K hζ : 𝓞 K) : K) = traceGen K ζ := rfl

private lemma one_based_u_pow_modEq_iff {u : ℕ} (hu : orderOf (u : ZMod p) = p - 1)
    (a b : ℕ) : (u ^ a : ZMod p) = (u ^ b : ZMod p) ↔ a ≡ b [MOD p - 1] := by
  let uU : (ZMod p)ˣ := (ZMod.isUnit_natCast_of_orderOf_eq_pred hu).unit
  have hu_spec : (uU : ZMod p) = (u : ZMod p) := IsUnit.unit_spec _
  have hord : orderOf uU = p - 1 := ZMod.orderOf_unit_eq_pred_of_natCast hu
  rw [← hu_spec, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.ext_iff,
    ← zpow_natCast uU a, ← zpow_natCast uU b, zpow_eq_zpow_iff_modEq, hord, Int.natCast_modEq_iff]

omit [NumberField L] hL in
/-- Injectivity of $\zeta^{u^{i s + j}}$ for $1 \le i \le r$ and $1 \le j \le s$. -/
theorem zeta_pow_u_inj_one_based {ζ : L} (hζ : IsPrimitiveRoot ζ p) (u : ℕ)
    (hu : orderOf (u : ZMod p) = p - 1) {s r i₁ i₂ j₁ j₂ : ℕ} (hrs : r * s = p - 1)
    (hi₁ : 1 ≤ i₁ ∧ i₁ ≤ r) (hi₂ : 1 ≤ i₂ ∧ i₂ ≤ r)
    (hj₁ : 1 ≤ j₁ ∧ j₁ ≤ s) (hj₂ : 1 ≤ j₂ ∧ j₂ ≤ s)
    (heq : ζ ^ (u ^ (i₁ * s + j₁)) = ζ ^ (u ^ (i₂ * s + j₂))) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hmod_p : u ^ (i₁ * s + j₁) ≡ u ^ (i₂ * s + j₂) [MOD p] := zeta_pow_inj_mod hζ heq
  have hmod : i₁ * s + j₁ ≡ i₂ * s + j₂ [MOD p - 1] := by
    rw [← one_based_u_pow_modEq_iff hu]
    simpa [Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ p).mpr hmod_p
  have hdvd : (p - 1 : ℤ) ∣ (i₁ * s + j₁ : ℤ) - (i₂ * s + j₂ : ℤ) := by
    have hZ := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod.symm)
    rw [Int.natCast_sub hp1, Nat.cast_one] at hZ
    exact_mod_cast hZ
  have hrsZ : (p : ℤ) - 1 = (r : ℤ) * (s : ℤ) := by zify [hp1] at hrs; exact hrs.symm
  have hsdvd : (s : ℤ) ∣ ((j₁ : ℤ) - (j₂ : ℤ)) := by
    obtain ⟨t, ht⟩ := hdvd; refine ⟨r * t - (i₁ - i₂), ?_⟩; rw [hrsZ] at ht; linarith
  have hj_eq : j₁ = j₂ := by
    have hbd : |(j₁ : ℤ) - (j₂ : ℤ)| < (s : ℤ) := abs_sub_lt_iff.mpr ⟨by omega, by omega⟩
    have hzero : (j₁ : ℤ) - (j₂ : ℤ) = 0 := Int.eq_zero_of_abs_lt_dvd hsdvd hbd
    omega
  subst hj_eq
  have hrdvd : (r : ℤ) ∣ ((i₁ : ℤ) - (i₂ : ℤ)) := by
    obtain ⟨t, ht⟩ := hdvd
    have hs_pos : (0 : ℤ) < (s : ℤ) := by omega
    rw [hrsZ] at ht
    have hmul : (s : ℤ) * ((i₁ : ℤ) - (i₂ : ℤ)) = (s : ℤ) * ((r : ℤ) * t) := by linarith
    exact ⟨t, mul_left_cancel₀ hs_pos.ne' hmul⟩
  have hi_eq : i₁ = i₂ := by
    have hbd : |(i₁ : ℤ) - (i₂ : ℤ)| < (r : ℤ) := abs_sub_lt_iff.mpr ⟨by omega, by omega⟩
    have hzero : (i₁ : ℤ) - (i₂ : ℤ) = 0 := Int.eq_zero_of_abs_lt_dvd hrdvd hbd
    omega
  exact ⟨hi_eq, rfl⟩

omit [NumberField L] hL in
/-- Injectivity of $\zeta^{u^{i s + j}}$ for $0 \le i < r$ and $0 \le j < s$. -/
theorem zeta_pow_u_inj_zero_based {ζ : L} (hζ : IsPrimitiveRoot ζ p) (u : ℕ)
    (hu : orderOf (u : ZMod p) = p - 1) {s r i₁ i₂ j₁ j₂ : ℕ} (hrs : r * s = p - 1)
    (hi₁ : i₁ < r) (hi₂ : i₂ < r) (hj₁ : j₁ < s) (hj₂ : j₂ < s)
    (heq : ζ ^ (u ^ (i₁ * s + j₁)) = ζ ^ (u ^ (i₂ * s + j₂))) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have heq' : ζ ^ (u ^ ((i₁ + 1) * s + (j₁ + 1))) = ζ ^ (u ^ ((i₂ + 1) * s + (j₂ + 1))) := by
    have hmod_p : u ^ (i₁ * s + j₁) ≡ u ^ (i₂ * s + j₂) [MOD p] := zeta_pow_inj_mod hζ heq
    have hmul_eq : (u ^ ((i₁ + 1) * s + (j₁ + 1)) : ZMod p) =
        (u ^ ((i₂ + 1) * s + (j₂ + 1)) : ZMod p) := by
      have hmod_Z : (u : ZMod p) ^ (i₁ * s + j₁) = (u : ZMod p) ^ (i₂ * s + j₂) := by
        simpa only [Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ p).mpr hmod_p
      rw [show (i₁ + 1) * s + (j₁ + 1) = (i₁ * s + j₁) + (s + 1) by ring,
        show (i₂ + 1) * s + (j₂ + 1) = (i₂ * s + j₂) + (s + 1) by ring,
        pow_add (u : ZMod p) (i₁ * s + j₁), pow_add (u : ZMod p) (i₂ * s + j₂), hmod_Z]
    have hmod_eq : u ^ ((i₁ + 1) * s + (j₁ + 1)) ≡ u ^ ((i₂ + 1) * s + (j₂ + 1)) [MOD p] :=
      (ZMod.natCast_eq_natCast_iff _ _ p).mp (by push_cast; exact hmul_eq)
    rw [← pow_mod_eq_pow hζ.pow_eq_one,
      ← pow_mod_eq_pow hζ.pow_eq_one (u ^ ((i₂ + 1) * s + (j₂ + 1))), hmod_eq]
  have h1 := zeta_pow_u_inj_one_based hζ u hu hrs ⟨Nat.succ_pos _, hi₁⟩ ⟨Nat.succ_pos _, hi₂⟩
    ⟨Nat.succ_pos _, hj₁⟩ ⟨Nat.succ_pos _, hj₂⟩ heq'
  omega

omit [NumberField L] hL in
private lemma zeta_pow_u_ne_one {ζ : L} (hζ : IsPrimitiveRoot ζ p) (u : ℕ)
    (hu : orderOf (u : ZMod p) = p - 1) (k : ℕ) : ζ ^ (u ^ k) ≠ 1 := by
  intro h1
  have hdvd : p ∣ u ^ k := hζ.dvd_of_pow_eq_one (u ^ k) h1
  have hu0 : (u : ZMod p) = 0 := by
    have hzk : (u ^ k : ZMod p) = 0 := by
      rw [← Nat.cast_pow]; exact (ZMod.natCast_eq_zero_iff (u ^ k) p).mpr hdvd
    by_contra hu_ne; exact pow_ne_zero k hu_ne hzk
  have hord := congrArg orderOf hu0
  rw [hu, orderOf_zero] at hord
  have := (Fact.out : p.Prime).two_le
  omega

omit [NumberField L] hL in
private lemma u_pow_mod_ne_zero {ζ : L} (hζ : IsPrimitiveRoot ζ p) (u : ℕ)
    (hu : orderOf (u : ZMod p) = p - 1) (k : ℕ) : (u ^ k) % p ≠ 0 := fun h0 ↦
  zeta_pow_u_ne_one hζ u hu k (by rw [← pow_mod_eq_pow hζ.pow_eq_one, h0, pow_zero])

private noncomputable def shiftPowFin {ζ : L} (hζ : IsPrimitiveRoot ζ p) (u : ℕ)
    (hu : orderOf (u : ZMod p) = p - 1) (k : ℕ) : Fin (p - 1) :=
  ⟨(u ^ k) % p - 1, by
    have hne := u_pow_mod_ne_zero hζ u hu k
    have hlt := Nat.mod_lt (u ^ k) (prime_pos (p := p))
    omega⟩

omit [NumberField L] hL in
private lemma zeta_pow_shiftPowFin {ζ : L} (hζ : IsPrimitiveRoot ζ p) (u : ℕ)
    (hu : orderOf (u : ZMod p) = p - 1) (k : ℕ) :
    ζ ^ ((shiftPowFin hζ u hu k : ℕ) + 1) = ζ ^ (u ^ k) := by
  have hne := u_pow_mod_ne_zero hζ u hu k
  dsimp only [shiftPowFin]
  rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hne), pow_mod_eq_pow hζ.pow_eq_one]

private noncomputable def shiftPowEquiv {ζ : L} (hζ : IsPrimitiveRoot ζ p) (u : ℕ)
    (hu : orderOf (u : ZMod p) = p - 1) {s r : ℕ} (hrs : r * s = p - 1) :
    Fin r × Fin s ≃ Fin (p - 1) :=
  let g : Fin r × Fin s → Fin (p - 1) :=
    fun x ↦ shiftPowFin hζ u hu ((x.1 : ℕ) * s + (x.2 : ℕ))
  have hg_inj : Function.Injective g := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hij
    have heq : ζ ^ (u ^ ((i₁ : ℕ) * s + (j₁ : ℕ))) = ζ ^ (u ^ ((i₂ : ℕ) * s + (j₂ : ℕ))) := by
      rw [← zeta_pow_shiftPowFin hζ u hu ((i₁ : ℕ) * s + (j₁ : ℕ)),
        ← zeta_pow_shiftPowFin hζ u hu ((i₂ : ℕ) * s + (j₂ : ℕ))]
      exact congrArg (fun k : Fin (p - 1) ↦ ζ ^ ((k : ℕ) + 1)) hij
    have hres := zeta_pow_u_inj_zero_based hζ u hu hrs i₁.2 i₂.2 j₁.2 j₂.2 heq
    exact Prod.ext (Fin.ext hres.1) (Fin.ext hres.2)
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨hg_inj, by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, hrs]⟩
  Equiv.ofBijective g hg_bij

/-- The family $\{\zeta^{u^{i s + j}} : 0 \le i < r,\, 0 \le j < s\}$ is $\mathbb{Q}$-linearly
independent in $L$. -/
theorem linearIndependent_zeta_pow_u_prod {ζ : L} (hζ : IsPrimitiveRoot ζ p) (u : ℕ)
    (hu : orderOf (u : ZMod p) = p - 1) {s r : ℕ} (hrs : r * s = p - 1) :
    LinearIndependent ℚ (fun x : Fin r × Fin s ↦ ζ ^ (u ^ ((x.1 : ℕ) * s + (x.2 : ℕ)))) := by
  let e := shiftPowEquiv hζ u hu hrs
  have hcomp : (fun x : Fin r × Fin s ↦ ζ ^ (u ^ ((x.1 : ℕ) * s + (x.2 : ℕ)))) =
      (fun k : Fin (p - 1) ↦ ζ ^ ((k : ℕ) + 1)) ∘ e :=
    funext fun x ↦ (zeta_pow_shiftPowFin hζ u hu ((x.1 : ℕ) * s + (x.2 : ℕ))).symm
  rw [hcomp]
  exact (linearIndependent_shifted_zeta hζ).comp e e.injective

/-- The set $\{\zeta^{u^{i s + j}} : 0 \le i \le r - 1,\, 1 \le j \le s\}$ is $\mathbb{Q}$-linearly
independent in $L$. -/
theorem linearIndependent_zeta_pow_u_set {ζ : L} (hζ : IsPrimitiveRoot ζ p) (u : ℕ)
    (hu : orderOf (u : ZMod p) = p - 1) {s r : ℕ} (hrs : r * s = p - 1) :
    LinearIndependent ℚ ((↑) :
      { z : L | ∃ i < r, ∃ j ∈ Set.Icc 1 s, z = ζ ^ (u ^ (i * s + j)) } → L) := by
  let ψ : { z : L | ∃ i < r, ∃ j ∈ Set.Icc 1 s, z = ζ ^ (u ^ (i * s + j)) } →
      Fin r × Fin s := fun z ↦
    (⟨z.2.choose, z.2.choose_spec.1⟩,
      ⟨z.2.choose_spec.2.choose - 1, by
        rcases z.2.choose_spec.2.choose_spec.1 with ⟨_, hs⟩; omega⟩)
  let σ : L ≃ₗ[ℚ] L := (sigmaGen (L := L) u hu).toLinearEquiv
  have hlin_prod : LinearIndependent ℚ
      (fun x : Fin r × Fin s ↦ ζ ^ (u ^ ((x.1 : ℕ) * s + ((x.2 : ℕ) + 1)))) := by
    have hmap : (fun x : Fin r × Fin s ↦ ζ ^ (u ^ ((x.1 : ℕ) * s + ((x.2 : ℕ) + 1)))) =
        σ ∘ (fun x : Fin r × Fin s ↦ ζ ^ (u ^ ((x.1 : ℕ) * s + (x.2 : ℕ)))) := by
      ext x; dsimp only [Function.comp_apply, σ, AlgEquiv.coe_toLinearEquiv]
      rw [map_pow, sigmaGen_zeta hζ u hu, ← pow_mul, ← pow_succ', add_assoc]
    rw [hmap]
    exact (linearIndependent_zeta_pow_u_prod hζ u hu hrs).map' σ.toLinearMap
      (LinearMap.ker_eq_bot.mpr σ.injective)
  have hval : ((↑) : { z : L | ∃ i < r, ∃ j ∈ Set.Icc 1 s, z = ζ ^ (u ^ (i * s + j)) } → L) =
      (fun x : Fin r × Fin s ↦ ζ ^ (u ^ ((x.1 : ℕ) * s + ((x.2 : ℕ) + 1)))) ∘ ψ := by
    ext z; dsimp only [Function.comp_apply, ψ]
    rw [Nat.sub_add_cancel z.2.choose_spec.2.choose_spec.1.1]
    exact z.2.choose_spec.2.choose_spec.2
  have hψ : Function.Injective ψ := fun a b hab ↦ Subtype.ext <| by
    have ha := congrArg (fun x : Fin r × Fin s ↦ ζ ^ (u ^ ((x.1 : ℕ) * s + ((x.2 : ℕ) + 1)))) hab
    exact (congrFun hval a).trans (ha.trans (congrFun hval b).symm)
  rw [hval]
  exact hlin_prod.comp ψ hψ

/-- $\mathrm{Tr}_{K/\mathbb{Q}}(\mathrm{Tr}_{L/K}(\zeta)) = -1$. -/
theorem trace_traceGen_eq_neg_one (K : IntermediateField ℚ L) {ζ : L} (hζ : IsPrimitiveRoot ζ p) :
    Algebra.trace ℚ K (traceGen K ζ) = -1 := by
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {p} ℚ L
  have : FiniteDimensional ℚ K := Module.Finite.left ℚ K L
  have : FiniteDimensional K L := Module.Finite.right ℚ K L
  have htrans := Algebra.trace_trace (R := ℚ) (S := K) (T := L) ζ
  rw [← traceGen_def K ζ] at htrans
  have htrL : algebraMap ℚ L (Algebra.trace ℚ L ζ) = algebraMap ℚ L (-1) := by
    have : IsGalois ℚ L := IsCyclotomicExtension.isGalois {p} ℚ L
    have : NeZero p := ⟨prime_ne_zero⟩
    let χ := IsCyclotomicExtension.Rat.galEquivZMod p L
    rw [trace_eq_sum_automorphisms, map_neg, map_one, one_eq_neg_sum_shifted_zeta hζ, neg_neg]
    refine Finset.sum_bij
      (fun σ _ ↦ ⟨(χ σ : ZMod p).val - 1, by
        have hpos : 0 < (χ σ : ZMod p).val := Nat.pos_of_ne_zero fun h0 ↦
          (χ σ).ne_zero ((ZMod.val_eq_zero _).mp h0)
        have hlt := ZMod.val_lt (χ σ : ZMod p)
        omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun σ₁ _ σ₂ _ h ↦ χ.injective <| Units.ext <| ZMod.val_injective p <| by
        have hv1 : 0 < (χ σ₁ : ZMod p).val := Nat.pos_of_ne_zero fun h0 ↦
          (χ σ₁).ne_zero ((ZMod.val_eq_zero _).mp h0)
        have hv2 : 0 < (χ σ₂ : ZMod p).val := Nat.pos_of_ne_zero fun h0 ↦
          (χ σ₂).ne_zero ((ZMod.val_eq_zero _).mp h0)
        have := congrArg Fin.val h; dsimp at this; omega)
      (fun i _ ↦ by
        have hlt : (i : ℕ) + 1 < p := by have := i.2; omega
        have hne0 : (((i : ℕ) + 1 : ℕ) : ZMod p) ≠ 0 := fun h0 ↦
          Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) hlt ((ZMod.natCast_eq_zero_iff _ p).mp h0)
        refine ⟨χ.symm (Units.mk0 (((i : ℕ) + 1 : ℕ) : ZMod p) hne0), Finset.mem_univ _,
          Fin.ext ?_⟩
        dsimp only; rw [MulEquiv.apply_symm_apply, Units.val_mk0, ZMod.val_natCast_of_lt hlt,
          Nat.add_sub_cancel])
      fun σ _ ↦ by
        have hpos : 0 < (χ σ : ZMod p).val := Nat.pos_of_ne_zero fun h0 ↦
          (χ σ).ne_zero ((ZMod.val_eq_zero _).mp h0)
        dsimp only; rw [Nat.sub_add_cancel hpos]
        exact IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq p L σ hζ.pow_eq_one
  exact htrans.trans ((algebraMap ℚ L).injective htrL)

/-- The $\mathbb{Q}$-normal basis $\{t, \theta(t), \theta^2(t), \dots, \theta^{s-1}(t)\}$ of $K$,
where $t = \mathrm{Tr}_{L/K}(\zeta)$ and $\theta = \sigma_u|_K$. -/
noncomputable def normalBasisQ (K : IntermediateField ℚ L) {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) : Basis (Fin (Module.finrank ℚ K)) ℚ K := by
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {p} ℚ L
  have : FiniteDimensional ℚ K := Module.Finite.left ℚ K L
  let s := Module.finrank ℚ K
  let r := (p - 1) / s
  have hrs : r * s = p - 1 := Nat.div_mul_cancel (finrank_subfield_dvd K)
  let vec : Fin s → K := fun i ↦ (thetaGen K u hu ^ (i : ℕ)) (traceGen K ζ)
  have hli : LinearIndependent ℚ vec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcL : ∑ i : Fin s, c i • ((vec i : K) : L) = 0 := by
      have h0 := congrArg (algebraMap K L) hc
      simp only [map_sum, IntermediateField.algebraMap_apply, IntermediateField.coe_smul,
        map_zero] at h0
      exact h0
    have hsum : ∑ i : Fin s, ∑ j : Fin r,
        c i • ζ ^ (u ^ ((j : ℕ) * s + (i : ℕ))) = 0 := by
      rw [← hcL]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [vec]
      rw [coe_thetaGen_pow_traceGen K hζ u hu (i : ℕ), ← Finset.smul_sum]
      congr 1
      exact Fin.sum_univ_eq_sum_range (fun j ↦ ζ ^ (u ^ (j * s + (i : ℕ)))) r
    have hsum' : ∑ x : Fin r × Fin s,
        c x.2 • ζ ^ (u ^ ((x.1 : ℕ) * s + (x.2 : ℕ))) = 0 := by
      rw [← hsum, Finset.sum_comm]
      exact Fintype.sum_prod_type
        (fun x : Fin r × Fin s ↦ c x.2 • ζ ^ (u ^ ((x.1 : ℕ) * s + (x.2 : ℕ))))
    have hd := Fintype.linearIndependent_iff.mp (linearIndependent_zeta_pow_u_prod hζ u hu hrs)
      (fun x : Fin r × Fin s ↦ c x.2) hsum'
    have hr_pos : 0 < r := Nat.div_pos (Nat.le_of_dvd pred_prime_pos (finrank_subfield_dvd K))
      Module.finrank_pos
    exact fun i ↦ hd (⟨0, hr_pos⟩, i)
  exact basisOfLinearIndependentOfCardEqFinrank' vec hli (Fintype.card_fin s)

/-- Evaluation of `normalBasisQ`: its $i$-th element is $\theta^i(t)$. -/
@[simp]
theorem normalBasisQ_apply (K : IntermediateField ℚ L) {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) (i : Fin (Module.finrank ℚ K)) :
    normalBasisQ K hζ u hu i = (thetaGen K u hu ^ (i : ℕ)) (traceGen K ζ) := by
  simp [normalBasisQ]

/-- Coercion of `normalBasisQ` to $L$ as a Gaussian period sum. -/
theorem coe_normalBasisQ (K : IntermediateField ℚ L) {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) (i : Fin (Module.finrank ℚ K)) :
    ((normalBasisQ K hζ u hu i : K) : L) =
      ∑ j ∈ Finset.range ((p - 1) / Module.finrank ℚ K),
        ζ ^ (u ^ (j * Module.finrank ℚ K + (i : ℕ))) := by
  rw [normalBasisQ_apply, coe_thetaGen_pow_traceGen K hζ u hu]

/-- The primitive generator property in $K$: $\mathbb{Q}(t) = K$ for
$t = \mathrm{Tr}_{L/K}(\zeta)$. -/
theorem adjoin_traceGen_eq_top (K : IntermediateField ℚ L) {ζ : L} (hζ : IsPrimitiveRoot ζ p) :
    IntermediateField.adjoin ℚ ({traceGen K ζ} : Set K) = ⊤ := by
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {p} ℚ L
  have : FiniteDimensional ℚ K := Module.Finite.left ℚ K L
  have : IsGalois ℚ K := isGalois_subfield (p := p) K
  obtain ⟨u, hu⟩ := exists_primitive_root_mod p
  let b := normalBasisQ K hζ u hu
  have hfix : (IntermediateField.adjoin ℚ ({traceGen K ζ} : Set K)).fixingSubgroup = ⊥ := by
    rw [eq_bot_iff]
    intro σ hσ
    have hmem : σ ∈ Subgroup.zpowers (thetaGen K u hu) := by
      rw [zpowers_thetaGen_eq_top K u hu]; trivial
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    let s := Module.finrank ℚ K
    have hs_pos : 0 < s := Module.finrank_pos
    have hm0 : 0 ≤ k % (s : ℤ) := Int.emod_nonneg k (Nat.cast_ne_zero.mpr hs_pos.ne')
    let m : Fin s := ⟨(k % (s : ℤ)).toNat,
      (Int.toNat_lt hm0).mpr (Int.emod_lt_of_pos k (Nat.cast_pos.mpr hs_pos))⟩
    have hm_eq : σ = thetaGen K u hu ^ (m : ℕ) := by
      rw [← hk, ← zpow_natCast, Int.toNat_of_nonneg hm0,
        show s = Module.finrank ℚ K from rfl, ← orderOf_thetaGen K u hu, zpow_mod_orderOf]
    have hσt : σ (traceGen K ζ) = traceGen K ζ :=
      hσ ⟨traceGen K ζ, IntermediateField.mem_adjoin_simple_self ℚ _⟩
    have hbm : b m = b ⟨0, hs_pos⟩ := by
      simpa only [b, normalBasisQ_apply, Fin.val_zero, pow_zero, AlgEquiv.one_apply] using
        (hm_eq ▸ hσt)
    have hmeq : m = ⟨0, hs_pos⟩ := b.injective hbm
    rw [hm_eq, hmeq]
    change (thetaGen K u hu ^ 0) ∈ ⊥
    rw [pow_zero]; rfl
  rw [← IsGalois.fixedField_fixingSubgroup (IntermediateField.adjoin ℚ ({traceGen K ζ} : Set K)),
    hfix]
  exact IntermediateField.fixedField_bot

/-- Inside $L$, $\mathbb{K} = \mathbb{Q}(t)$ where $t = \mathrm{Tr}_{L/K}(\zeta)$. -/
theorem subfield_eq_adjoin_traceGen (K : IntermediateField ℚ L) {ζ : L} (hζ : IsPrimitiveRoot ζ p) :
    K = IntermediateField.adjoin ℚ ({(traceGen K ζ : L)} : Set L) := by
  have ht_mem : (traceGen K ζ : L) ∈ K := (traceGen K ζ).2
  apply le_antisymm
  · intro x hx
    have hxK : (⟨x, hx⟩ : K) ∈ IntermediateField.adjoin ℚ ({traceGen K ζ} : Set K) := by
      rw [adjoin_traceGen_eq_top K hζ]; trivial
    have hsub : IntermediateField.adjoin ℚ ({traceGen K ζ} : Set K) ≤
        IntermediateField.comap K.val
          (IntermediateField.adjoin ℚ ({(traceGen K ζ : L)} : Set L)) := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact IntermediateField.mem_adjoin_simple_self ℚ (traceGen K ζ : L)
    exact hsub hxK
  · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact ht_mem

private noncomputable def normalVecO (K : IntermediateField ℚ L) {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) (i : Fin (Module.finrank ℚ K)) : 𝓞 K :=
  ⟨(thetaGen K u hu ^ (i : ℕ)) (traceGen K ζ), (mem_integralClosure_iff ℤ K).mpr <| by
    have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {p} ℚ L
    have : FiniteDimensional ℚ K := Module.Finite.left ℚ K L
    exact (isIntegral_traceGen K hζ).map ((thetaGen K u hu ^ (i : ℕ)).toAlgHom.restrictScalars ℤ)⟩

private lemma normalVecO_li (K : IntermediateField ℚ L) {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) :
    LinearIndependent ℤ (normalVecO K hζ u hu) := by
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {p} ℚ L
  have : FiniteDimensional ℚ K := Module.Finite.left ℚ K L
  have hliQ := (normalBasisQ K hζ u hu).linearIndependent.restrict_scalars' ℤ
  have heq : (IsScalarTower.toAlgHom ℤ (𝓞 K) K).toLinearMap ∘ normalVecO K hζ u hu =
      normalBasisQ K hζ u hu := funext fun i ↦ (normalBasisQ_apply K hζ u hu i).symm
  rw [← heq] at hliQ
  exact hliQ.of_comp (IsScalarTower.toAlgHom ℤ (𝓞 K) K).toLinearMap

private lemma normalVecO_span (K : IntermediateField ℚ L) {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) :
    ⊤ ≤ Submodule.span ℤ (Set.range (normalVecO K hζ u hu)) := by
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {p} ℚ L
  have : FiniteDimensional ℚ K := Module.Finite.left ℚ K L
  let s := Module.finrank ℚ K
  let r := (p - 1) / s
  have hrs : r * s = p - 1 := Nat.div_mul_cancel (finrank_subfield_dvd K)
  intro α _
  let a : Fin s → ℚ := (normalBasisQ K hζ u hu).repr (α : K)
  have hα_sum : (α : K) = ∑ i : Fin s, a i • (thetaGen K u hu ^ (i : ℕ)) (traceGen K ζ) := by
    simpa only [a, normalBasisQ_apply] using ((normalBasisQ K hζ u hu).sum_repr (α : K)).symm
  have hα_L : ((α : K) : L) =
      ∑ i : Fin s, ∑ j : Fin r, a i • ζ ^ (u ^ ((j : ℕ) * s + (i : ℕ))) := by
    have h1 := congrArg (algebraMap K L) hα_sum
    simp only [map_sum, IntermediateField.algebraMap_apply, IntermediateField.coe_smul] at h1
    refine h1.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [coe_thetaGen_pow_traceGen K hζ u hu (i : ℕ),
      ← Fin.sum_univ_eq_sum_range (fun j ↦ ζ ^ (u ^ (j * s + (i : ℕ)))) r, Finset.smul_sum]
  let αL : 𝓞 L := ⟨((α : K) : L),
    (mem_integralClosure_iff ℤ L).mpr
      ((RingOfIntegers.isIntegral_coe α).map (IsScalarTower.toAlgHom ℤ K L))⟩
  let zL : Fin (p - 1) → ℤ := (cyclotomicShiftedBasisZ hζ).repr αL
  have hαL_sum : ((α : K) : L) = ∑ k : Fin (p - 1), (zL k : ℚ) • ζ ^ ((k : ℕ) + 1) := by
    have hsr := congrArg (algebraMap (𝓞 L) L) ((cyclotomicShiftedBasisZ hζ).sum_repr αL).symm
    rw [map_sum] at hsr
    refine hsr.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [map_zsmul, show algebraMap (𝓞 L) L ((cyclotomicShiftedBasisZ hζ) k) =
      ζ ^ ((k : ℕ) + 1) from coe_cyclotomicShiftedBasisZ hζ k, Int.cast_smul_eq_zsmul ℚ]
  let e := shiftPowEquiv hζ u hu hrs
  have hα_shift : ((α : K) : L) = ∑ k : Fin (p - 1), a (e.symm k).2 • ζ ^ ((k : ℕ) + 1) := by
    rw [hα_L, Finset.sum_comm, ← Fintype.sum_prod_type
      (fun x : Fin r × Fin s ↦ a x.2 • ζ ^ (u ^ ((x.1 : ℕ) * s + (x.2 : ℕ))))]
    refine Fintype.sum_equiv e _ _ fun x ↦ ?_
    simp only [Equiv.symm_apply_apply]
    exact congrArg (a x.2 • ·) (zeta_pow_shiftPowFin hζ u hu ((x.1 : ℕ) * s + (x.2 : ℕ))).symm
  have hzero : ∑ k : Fin (p - 1), (a (e.symm k).2 - (zL k : ℚ)) • ζ ^ ((k : ℕ) + 1) = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, ← hα_shift, ← hαL_sum, sub_self]
  have hcoef := shifted_zeta_coeff_eq_zero hζ (fun k ↦ a (e.symm k).2 - (zL k : ℚ)) hzero
  have hr_pos : 0 < r := Nat.div_pos (Nat.le_of_dvd pred_prime_pos (finrank_subfield_dvd K))
    Module.finrank_pos
  let z : Fin s → ℤ := fun i ↦ zL (e (⟨0, hr_pos⟩, i))
  have hz : ∀ i : Fin s, a i = (z i : ℚ) := fun i ↦ by
    simpa only [z, Equiv.symm_apply_apply] using sub_eq_zero.mp (hcoef (e (⟨0, hr_pos⟩, i)))
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨z, Subtype.ext ?_⟩
  change algebraMap (𝓞 K) K (∑ i : Fin s, z i • normalVecO K hζ u hu i) = (α : K)
  rw [map_sum, hα_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_zsmul, hz i, Int.cast_smul_eq_zsmul]; rfl

/-- The integral normal basis $\{t, \theta(t), \theta^2(t), \dots, \theta^{s-1}(t)\}$ of
$\mathcal{O}_K$, where $t = \mathrm{Tr}_{L/K}(\zeta)$ and $\theta = \sigma_u|_K$. -/
noncomputable def normalBasisZ (K : IntermediateField ℚ L) {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) : Basis (Fin (Module.finrank ℚ K)) ℤ (𝓞 K) :=
  Basis.mk (normalVecO_li K hζ u hu) (normalVecO_span K hζ u hu)

/-- Coercion of `normalBasisZ` to $K$: its $i$-th element is $\theta^i(t)$. -/
@[simp]
theorem coe_normalBasisZ (K : IntermediateField ℚ L) {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) (i : Fin (Module.finrank ℚ K)) :
    ((normalBasisZ K hζ u hu i : 𝓞 K) : K) = (thetaGen K u hu ^ (i : ℕ)) (traceGen K ζ) := by
  change algebraMap (𝓞 K) K (normalBasisZ K hζ u hu i) = _
  rw [normalBasisZ, Basis.mk_apply, normalVecO, RingOfIntegers.map_mk]

end SubfieldsAndNormalBasis

end CyclotomicSetup

section IntegralNormalBasis

/-- A number field $K$ (with cyclic Galois group over $\mathbb{Q}$) admits an integral normal basis
when there exist $t \in \mathcal{O}_K$ and a generator $\theta \in \mathrm{Gal}(K/\mathbb{Q})$ such
that $\{t, \theta(t), \dots, \theta^{s-1}(t)\}$ is a $\mathbb{Z}$-basis of $\mathcal{O}_K$. -/
@[expose] def HasIntegralNormalBasis (K : Type*) [Field K] [NumberField K] : Prop :=
  ∃ (t : 𝓞 K) (θ : K ≃ₐ[ℚ] K), Subgroup.zpowers θ = ⊤ ∧
    ∃ b : Basis (Fin (Module.finrank ℚ K)) ℤ (𝓞 K),
      ∀ i : Fin (Module.finrank ℚ K), ((b i : 𝓞 K) : K) = (θ ^ (i : ℕ)) (t : K)

/-- Unfolding identity for `HasIntegralNormalBasis`. -/
theorem hasIntegralNormalBasis_def (K : Type*) [Field K] [NumberField K] :
    HasIntegralNormalBasis K ↔
      ∃ (t : 𝓞 K) (θ : K ≃ₐ[ℚ] K), Subgroup.zpowers θ = ⊤ ∧
        ∃ b : Basis (Fin (Module.finrank ℚ K)) ℤ (𝓞 K),
          ∀ i : Fin (Module.finrank ℚ K), ((b i : 𝓞 K) : K) = (θ ^ (i : ℕ)) (t : K) :=
  Iff.rfl

section

variable {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [NumberField L]
  [hL : IsCyclotomicExtension {p} ℚ L]

include hL in
/-- Every subfield $K \subseteq L$ admits an integral normal basis generated by
$t = \mathrm{Tr}_{L/K}(\zeta)$ and $\theta = \sigma_u|_K$. -/
theorem hasIntegralNormalBasis_subfield (K : IntermediateField ℚ L) :
    HasIntegralNormalBasis K := by
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {p} ℚ L
  have : FiniteDimensional ℚ K := Module.Finite.left ℚ K L
  have hζ := IsCyclotomicExtension.zeta_spec p ℚ L
  obtain ⟨u, hu⟩ := exists_primitive_root_mod p
  exact ⟨traceGenInt K hζ, thetaGen K u hu, zpowers_thetaGen_eq_top K u hu,
    normalBasisZ K hζ u hu, coe_normalBasisZ K hζ u hu⟩

end

end IntegralNormalBasis

end Papers.arxiv_2608_17056
