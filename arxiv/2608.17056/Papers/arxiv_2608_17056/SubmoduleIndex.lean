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

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Papers.arxiv_2608_17056.VandermondeOrthogonality

import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Quotient Indices of Congruence Submodules in Cyclotomic Subfields

This module formalizes Subsection 5.2 (*The index $[\mathcal{O}_{\mathbb{K}} : \mathcal{M}_p]$*)
of *Algebraic Lattices Arising from Congruence Submodules in Subfields of $p$-th Cyclotomic
Fields* (`arXiv:2608.17056v1`) under standard Lean axioms:

- general $\mathbb{Z}$-submodule relative-index identities;
- greatest-common-divisor principal ideals in $\mathbb{Z}$ and the quotient
  index $[\mathbb{Z}^s : \mathcal{M}_{\mathbf{v}}] = m / \gcd(m, d)$;
- pairwise distinctness of the Vandermonde congruence hyperplanes $\mathcal{N}_i$, the
  successive relative index $p$, and the repaired prefix-intersection
  index $[\mathbb{Z}^s : \mathcal{N}_0 \cap \dots \cap \mathcal{N}_i] = p^{i+1}$;
- the exact ring-of-integers indices $[\mathcal{O}_K : \mathcal{M}_p]$ and
  $[\mathcal{O}_K : \tilde{\mathcal{M}}_p]$.

## Main declarations

- `Papers.arxiv_2608_17056.ker_mkQ_domRestrict`,
  `Papers.arxiv_2608_17056.mem_ker_mkQ_domRestrict_iff`,
  `Papers.arxiv_2608_17056.quotInterEquivRangeMkQ`,
  `Papers.arxiv_2608_17056.relIndex_inf_dvd_cardQuot`,
  `Papers.arxiv_2608_17056.relIndex_inf_eq_prime`,
  `Papers.arxiv_2608_17056.relIndex_mul_relIndex_submodule`,
  `Papers.arxiv_2608_17056.cardQuot_eq_cardQuot_mul_relIndex`.
- `Papers.arxiv_2608_17056.vecGcd`, `Papers.arxiv_2608_17056.vecGcd_def`,
  `Papers.arxiv_2608_17056.span_vecGcd_eq_iSup_span`,
  `Papers.arxiv_2608_17056.range_dotProduct_eq_zmultiples_vecGcd`,
  `Papers.arxiv_2608_17056.quotDotModSubmoduleEquivRange`,
  `Papers.arxiv_2608_17056.cardQuot_dotModSubmodule`,
  `Papers.arxiv_2608_17056.surjective_dotModHom_of_coprime`,
  `Papers.arxiv_2608_17056.quotDotModSubmoduleEquivOfCoprime`,
  `Papers.arxiv_2608_17056.cardQuot_dotModSubmodule_of_coprime`.
- `Papers.arxiv_2608_17056.vecGcd_muVec`, `Papers.arxiv_2608_17056.cardQuot_submoduleNi`,
  `Papers.arxiv_2608_17056.not_submoduleNi_le_submoduleNi`,
  `Papers.arxiv_2608_17056.submoduleNi_ne_submoduleNi`,
  `Papers.arxiv_2608_17056.relIndex_prefixInterN_succ`,
  `Papers.arxiv_2608_17056.cardQuot_prefixInterN`,
  `Papers.arxiv_2608_17056.counterexample_eq_nova2`.
- `Papers.arxiv_2608_17056.cardQuot_vecSubmoduleMp`,
  `Papers.arxiv_2608_17056.cardQuot_submoduleMp`,
  `Papers.arxiv_2608_17056.cardQuot_submoduleMp_odd`,
  `Papers.arxiv_2608_17056.cardQuot_submoduleMp_even`,
  `Papers.arxiv_2608_17056.relIndex_submoduleMtilde_submoduleMp`,
  `Papers.arxiv_2608_17056.cardQuot_submoduleMtilde`,
  `Papers.arxiv_2608_17056.cardQuot_submoduleMtilde_odd`,
  `Papers.arxiv_2608_17056.cardQuot_submoduleMtilde_even`,
  `Papers.arxiv_2608_17056.counterexample_corol_indice_two`.

## Source correspondence

Corresponds to Subsection 5.2 of `first-paper_versao_17_ago.tex` (`arXiv:2608.17056v1`):
- Lemma 11 (`first-paper_versao_17_ago.tex:290`): `ker_mkQ_domRestrict`,
  `mem_ker_mkQ_domRestrict_iff`, `quotInterEquivRangeMkQ`, `relIndex_inf_dvd_cardQuot`.
- Lemma 12 (`first-paper_versao_17_ago.tex:292`): `relIndex_inf_eq_prime`.
- Lemma 13 (`first-paper_versao_17_ago.tex:294`): `relIndex_mul_relIndex_submodule`,
  `cardQuot_eq_cardQuot_mul_relIndex`.
- Lemma 14 (`first-paper_versao_17_ago.tex:296`): `vecGcd`, `span_vecGcd_eq_iSup_span`,
  `range_dotProduct_eq_zmultiples_vecGcd`.
- Lemma 15 (`first-paper_versao_17_ago.tex:298-303`) and Equation (12)
  (`first-paper_versao_17_ago.tex:306-309`): `quotDotModSubmoduleEquivRange`,
  `cardQuot_dotModSubmodule`, `surjective_dotModHom_of_coprime`,
  `quotDotModSubmoduleEquivOfCoprime`, `cardQuot_dotModSubmodule_of_coprime`.
- Lemma 16 (`first-paper_versao_17_ago.tex:314`): `cardQuot_submoduleNi`,
  `not_submoduleNi_le_submoduleNi`, `submoduleNi_ne_submoduleNi`.
- Equation (13) (`first-paper_versao_17_ago.tex:319`): `relIndex_prefixInterN_succ`,
  `cardQuot_prefixInterN`, `counterexample_eq_nova2`.
- Theorem 17 (`first-paper_versao_17_ago.tex:326`): `cardQuot_submoduleMp`,
  `cardQuot_submoduleMp_odd`, `cardQuot_submoduleMp_even`.
- Corollary 18 (`first-paper_versao_17_ago.tex:347`): `relIndex_submoduleMtilde_submoduleMp`,
  `cardQuot_submoduleMtilde`, `cardQuot_submoduleMtilde_odd`, `cardQuot_submoduleMtilde_even`,
  `counterexample_corol_indice_two`.

## Formalization Notes

1. In Equation (13) (`first-paper_versao_17_ago.tex:319`), the intermediate prefix-intersection
   index is printed as $[\mathbb{Z}^s : \mathcal{N}_0 \cap \dots \cap \mathcal{N}_i] = p^i$,
   whereas multiplying $[\mathbb{Z}^s : \mathcal{N}_0] = p$ by $i$ successive relative indices
   equal to $p$ yields $p^{i+1}$ (`cardQuot_prefixInterN`; note Theorem 17 already evaluates
   $p^{i+1}$ at $i = \lfloor s / 2 \rfloor$). A concrete counterexample to $p^i$ at $p = 3, s = 2,
   \alpha = 2, i = 1$ is verified in `counterexample_eq_nova2`.
2. In Corollary 18 (`first-paper_versao_17_ago.tex:347`), surjectivity of
   $\psi : \mathcal{M}_p \to \mathbb{Z}/2\mathbb{Z}$ requires $p \ne 2$ in the odd-degree branch
   $s \equiv 1 \pmod{2}$ (for even $s$, $s \mid p - 1$ already implies $p \ne 2$, as formalized in
   `cardQuot_submoduleMtilde_even`). At $p = 2$, $L = \mathbb{Q}$, $K = \mathbb{Q}$ ($s = 1$),
   one has $\tilde{\mathcal{M}}_2 = \mathcal{M}_2 = 2\mathbb{Z}$ of index $2 \ne 2 \cdot 2^1 = 4$,
   verified in `counterexample_corol_indice_two`.
-/

public section

open Algebra IntermediateField IsCyclotomicExtension Module NumberField

namespace Papers.arxiv_2608_17056

section SubmoduleIndexLemmas

/-- The kernel of the restricted quotient projection $N_1 \to N / N_2$ is the preimage
$N_1 \cap N_2$ inside $N_1$. -/
theorem ker_mkQ_domRestrict {N : Type*} [AddCommGroup N] (N₁ N₂ : Submodule ℤ N) :
    LinearMap.ker (N₂.mkQ.domRestrict N₁) = N₂.comap N₁.subtype := by
  ext x; simp

/-- An element $x \in N_1$ lies in the kernel of $N_1 \to N / N_2$ if and only if its ambient
value lies in $N_1 \cap N_2$. -/
theorem mem_ker_mkQ_domRestrict_iff {N : Type*} [AddCommGroup N] (N₁ N₂ : Submodule ℤ N)
    (x : N₁) :
    x ∈ LinearMap.ker (N₂.mkQ.domRestrict N₁) ↔ (x : N) ∈ N₁ ⊓ N₂ := by
  rw [ker_mkQ_domRestrict, Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_inf]
  exact ⟨fun hx ↦ ⟨x.2, hx⟩, fun hx ↦ hx.2⟩

/-- First isomorphism theorem for the restricted quotient map $N_1 \to N / N_2$, identifying
$N_1 / (N_1 \cap N_2)$ with the image of $N_1$ inside $N / N_2$. -/
noncomputable def quotInterEquivRangeMkQ {N : Type*} [AddCommGroup N]
    (N₁ N₂ : Submodule ℤ N) :
    (N₁ ⧸ N₂.comap N₁.subtype) ≃ₗ[ℤ] LinearMap.range (N₂.mkQ.domRestrict N₁) :=
  (Submodule.quotEquivOfEq _ _ (ker_mkQ_domRestrict N₁ N₂).symm).trans
    (N₂.mkQ.domRestrict N₁).quotKerEquivRange

private lemma relIndex_inf_eq_card_range_mkQ {N : Type*} [AddCommGroup N]
    (N₁ N₂ : Submodule ℤ N) :
    (N₁ ⊓ N₂).toAddSubgroup.relIndex N₁.toAddSubgroup =
      Nat.card (LinearMap.range (N₂.mkQ.domRestrict N₁)) := by
  have hinf : (N₁ ⊓ N₂).toAddSubgroup = N₁.toAddSubgroup ⊓ N₂.toAddSubgroup := rfl
  rw [hinf, AddSubgroup.inf_relIndex_left]
  change (N₂.toAddSubgroup.addSubgroupOf N₁.toAddSubgroup).index = _
  have hsub : N₂.toAddSubgroup.addSubgroupOf N₁.toAddSubgroup =
      (N₂.comap N₁.subtype).toAddSubgroup := rfl
  rw [hsub, AddSubgroup.index_eq_card]
  exact Nat.card_congr (quotInterEquivRangeMkQ N₁ N₂).toEquiv

/-- If $N / N_2$ is finite, then the relative index $[N_1 : N_1 \cap N_2]$ is finite (nonzero)
and divides $[N : N_2]$. -/
theorem relIndex_inf_dvd_cardQuot {N : Type*} [AddCommGroup N] (N₁ N₂ : Submodule ℤ N)
    [Finite (N ⧸ N₂)] :
    (N₁ ⊓ N₂).toAddSubgroup.relIndex N₁.toAddSubgroup ≠ 0 ∧
      (N₁ ⊓ N₂).toAddSubgroup.relIndex N₁.toAddSubgroup ∣ N₂.cardQuot := by
  rw [relIndex_inf_eq_card_range_mkQ, Submodule.cardQuot_apply]
  exact ⟨Nat.card_pos.ne', ⟨(LinearMap.range (N₂.mkQ.domRestrict N₁)).toAddSubgroup.index,
    (LinearMap.range (N₂.mkQ.domRestrict N₁)).toAddSubgroup.card_mul_index.symm⟩⟩

/-- For a prime $p$, if two distinct $\mathbb{Z}$-submodules $N_1 \ne N_2$ both have quotient
index $p$ in $N$, then $[N_1 : N_1 \cap N_2] = p$. -/
theorem relIndex_inf_eq_prime {N : Type*} [AddCommGroup N] {p : ℕ} (hp : p.Prime)
    {N₁ N₂ : Submodule ℤ N} (hN₁ : N₁.cardQuot = p) (hN₂ : N₂.cardQuot = p) (hne : N₁ ≠ N₂) :
    (N₁ ⊓ N₂).toAddSubgroup.relIndex N₁.toAddSubgroup = p := by
  have : Finite (N ⧸ N₂) :=
    Nat.finite_of_card_ne_zero (by rw [← Submodule.cardQuot_apply, hN₂]; exact hp.ne_zero)
  have hdvd : (N₁ ⊓ N₂).toAddSubgroup.relIndex N₁.toAddSubgroup ∣ p :=
    hN₂ ▸ (relIndex_inf_dvd_cardQuot N₁ N₂).2
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
  · exfalso
    have hle₁₂ : N₁ ≤ N₂ := fun x hx ↦ (AddSubgroup.relIndex_eq_one.mp h1 hx).2
    have hmul : N₁.toAddSubgroup.relIndex N₂.toAddSubgroup * N₂.cardQuot = N₁.cardQuot :=
      AddSubgroup.relIndex_mul_index hle₁₂
    rw [hN₁, hN₂] at hmul
    have hr1 : N₁.toAddSubgroup.relIndex N₂.toAddSubgroup = 1 :=
      Nat.eq_of_mul_eq_mul_right hp.pos (hmul.trans (one_mul p).symm)
    exact hne (le_antisymm hle₁₂ (AddSubgroup.relIndex_eq_one.mp hr1))
  · exact hp_eq

/-- Multiplicativity of finite relative indices across a chain $N_1 \le N_2 \le N_3$ of
$\mathbb{Z}$-submodules: $[N_3 : N_1] = [N_3 : N_2][N_2 : N_1]$. -/
theorem relIndex_mul_relIndex_submodule {N : Type*} [AddCommGroup N]
    {N₁ N₂ N₃ : Submodule ℤ N} (h₁₂ : N₁ ≤ N₂) (h₂₃ : N₂ ≤ N₃)
    (hfin₂₃ : N₂.toAddSubgroup.relIndex N₃.toAddSubgroup ≠ 0)
    (hfin₁₂ : N₁.toAddSubgroup.relIndex N₂.toAddSubgroup ≠ 0) :
    N₁.toAddSubgroup.relIndex N₃.toAddSubgroup ≠ 0 ∧
      N₁.toAddSubgroup.relIndex N₃.toAddSubgroup =
        N₂.toAddSubgroup.relIndex N₃.toAddSubgroup *
          N₁.toAddSubgroup.relIndex N₂.toAddSubgroup := by
  have hmul : N₁.toAddSubgroup.relIndex N₃.toAddSubgroup =
      N₂.toAddSubgroup.relIndex N₃.toAddSubgroup *
        N₁.toAddSubgroup.relIndex N₂.toAddSubgroup := by
    rw [mul_comm]
    exact (AddSubgroup.relIndex_mul_relIndex N₁.toAddSubgroup N₂.toAddSubgroup
      N₃.toAddSubgroup h₁₂ h₂₃).symm
  exact ⟨hmul ▸ mul_ne_zero hfin₂₃ hfin₁₂, hmul⟩

/-- Multiplicativity of full quotient indices for nested $\mathbb{Z}$-submodules $N_1 \le N_2$:
$[N : N_1] = [N : N_2][N_2 : N_1]$. -/
theorem cardQuot_eq_cardQuot_mul_relIndex {N : Type*} [AddCommGroup N]
    {N₁ N₂ : Submodule ℤ N} (h₁₂ : N₁ ≤ N₂) :
    N₁.cardQuot = N₂.cardQuot * N₁.toAddSubgroup.relIndex N₂.toAddSubgroup := by
  change N₁.toAddSubgroup.index =
    N₂.toAddSubgroup.index * N₁.toAddSubgroup.relIndex N₂.toAddSubgroup
  rw [mul_comm]; exact (AddSubgroup.relIndex_mul_index h₁₂).symm

end SubmoduleIndexLemmas

section VecGcdAndDotModIndex

/-- The greatest common divisor $\gcd(|v_0|, \dots, |v_{s-1}|) \in \mathbb{N}$ of the coordinates
of an integer vector $\mathbf{v} \in \mathbb{Z}^s$. -/
def vecGcd {s : ℕ} (v : Fin s → ℤ) : ℕ :=
  Finset.univ.gcd (fun i ↦ (v i).natAbs)

/-- Unfolding identity for `vecGcd`. -/
theorem vecGcd_def {s : ℕ} (v : Fin s → ℤ) :
    vecGcd v = Finset.univ.gcd (fun i ↦ (v i).natAbs) := by rfl

/-- In $\mathbb{Z}$, the principal ideal generated by $d = \gcd(|v_0|, \dots, |v_{s-1}|)$ equals
the sum $v_0 \mathbb{Z} + \dots + v_{s-1} \mathbb{Z}$. -/
theorem span_vecGcd_eq_iSup_span {s : ℕ} (v : Fin s → ℤ) :
    Ideal.span {(vecGcd v : ℤ)} = ⨆ i : Fin s, Ideal.span {v i} := by
  let I : Ideal ℤ := ⨆ i : Fin s, Ideal.span {v i}
  let g : ℤ := Submodule.IsPrincipal.generator I
  have hg : Ideal.span {(g.natAbs : ℤ)} = I :=
    (Ideal.span_singleton_eq_span_singleton.mpr (Int.associated_natAbs g).symm).trans
      (Submodule.IsPrincipal.span_singleton_generator I)
  have hdvd_iff : ∀ k : ℕ, k ∣ g.natAbs ↔ k ∣ vecGcd v := fun k ↦ by
    rw [← Int.ofNat_dvd, ← Ideal.span_singleton_le_span_singleton, hg, iSup_le_iff,
      vecGcd_def, Finset.dvd_gcd_iff]
    exact ⟨fun h i _ ↦ Int.ofNat_dvd_left.mp (Ideal.span_singleton_le_span_singleton.mp (h i)),
      fun h i ↦ Ideal.span_singleton_le_span_singleton.mpr
        (Int.ofNat_dvd_left.mpr (h i (Finset.mem_univ i)))⟩
  have heq : g.natAbs = vecGcd v :=
    Nat.dvd_antisymm ((hdvd_iff g.natAbs).mp dvd_rfl) ((hdvd_iff (vecGcd v)).mpr dvd_rfl)
  rw [← heq, hg]

/-- The set of integer dot products
$\{\mathbf{x} \cdot \mathbf{v} : \mathbf{x} \in \mathbb{Z}^s\}$ equals the subgroup $d\mathbb{Z}$
generated by $d = \mathrm{vecGcd}(\mathbf{v})$. -/
theorem range_dotProduct_eq_zmultiples_vecGcd {s : ℕ} (v : Fin s → ℤ) :
    Set.range (fun x : Fin s → ℤ ↦ x ⬝ᵥ v) =
      (AddSubgroup.zmultiples (vecGcd v : ℤ) : Set ℤ) := by
  let φ : (Fin s → ℤ) →ₗ[ℤ] ℤ :=
    { toFun := fun x ↦ x ⬝ᵥ v
      map_add' := fun x y ↦ add_dotProduct x y v
      map_smul' := fun c x ↦ by rw [smul_dotProduct, RingHom.id_apply, smul_eq_mul] }
  have hrange : LinearMap.range φ = ⨆ i : Fin s, Ideal.span {v i} := by
    refine le_antisymm ?_ (iSup_le fun i ↦ ?_)
    · rintro _ ⟨x, rfl⟩
      change ∑ i : Fin s, x i * v i ∈ ⨆ i : Fin s, Ideal.span {v i}
      exact sum_mem fun i _ ↦
        Submodule.mem_iSup_of_mem i (Ideal.mem_span_singleton.mpr ⟨x i, mul_comm _ _⟩)
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact ⟨Pi.single i 1, by change Pi.single i (1 : ℤ) ⬝ᵥ v = v i; simp⟩
  have hspan : LinearMap.range φ = Ideal.span {(vecGcd v : ℤ)} := by
    rw [hrange, span_vecGcd_eq_iSup_span]
  ext z
  change z ∈ (LinearMap.range φ : Set ℤ) ↔ z ∈ (AddSubgroup.zmultiples (vecGcd v : ℤ) : Set ℤ)
  rw [hspan, SetLike.mem_coe, SetLike.mem_coe, Ideal.mem_span_singleton, Int.mem_zmultiples_iff]

/-- First isomorphism theorem for `dotModHom`: $\mathbb{Z}^s / \mathcal{M}_{\mathbf{v}}$ is
isomorphic as a $\mathbb{Z}$-module to
$\mathrm{Im}(\pi_{m,\mathbf{v}}) \le \mathbb{Z}/m\mathbb{Z}$. -/
noncomputable def quotDotModSubmoduleEquivRange (m : ℕ) {s : ℕ} (v : Fin s → ℤ) :
    ((Fin s → ℤ) ⧸ dotModSubmodule m v) ≃ₗ[ℤ] LinearMap.range (dotModHom m v) :=
  (Submodule.quotEquivOfEq _ _ (dotModSubmodule_def m v)).trans
    (dotModHom m v).quotKerEquivRange

private lemma range_dotModHom_toAddSubgroup_eq (m : ℕ) {s : ℕ} (v : Fin s → ℤ) :
    (LinearMap.range (dotModHom m v)).toAddSubgroup =
      AddSubgroup.zmultiples ((vecGcd v : ℕ) : ZMod m) := by
  ext y
  change y ∈ LinearMap.range (dotModHom m v) ↔
    y ∈ AddSubgroup.zmultiples ((vecGcd v : ℕ) : ZMod m)
  rw [LinearMap.mem_range, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨x, rfl⟩
    have hmem : x ⬝ᵥ v ∈ Set.range (fun u : Fin s → ℤ ↦ u ⬝ᵥ v) := ⟨x, rfl⟩
    rw [range_dotProduct_eq_zmultiples_vecGcd, SetLike.mem_coe,
      AddSubgroup.mem_zmultiples_iff] at hmem
    obtain ⟨k, hk⟩ := hmem
    exact ⟨k, by simp [dotModHom_apply, ← hk, zsmul_eq_mul]⟩
  · rintro ⟨k, rfl⟩
    have hmem : k • (vecGcd v : ℤ) ∈ (AddSubgroup.zmultiples (vecGcd v : ℤ) : Set ℤ) :=
      AddSubgroup.mem_zmultiples_iff.mpr ⟨k, rfl⟩
    rw [← range_dotProduct_eq_zmultiples_vecGcd] at hmem
    obtain ⟨x, hx⟩ := hmem
    dsimp only at hx
    exact ⟨x, by simp [dotModHom_apply, hx, zsmul_eq_mul]⟩

/-- For every $m > 0$ and $\mathbf{v} \in \mathbb{Z}^s$, the quotient index of
$\mathcal{M}_{\mathbf{v}}$ in $\mathbb{Z}^s$ equals $m / \gcd(m, \mathrm{vecGcd}(\mathbf{v}))$. -/
theorem cardQuot_dotModSubmodule {m s : ℕ} (hm : 0 < m) (v : Fin s → ℤ) :
    (dotModSubmodule m v).cardQuot = m / Nat.gcd m (vecGcd v) := by
  rw [Submodule.cardQuot_apply, Nat.card_congr (quotDotModSubmoduleEquivRange m v).toEquiv]
  have hcard : Nat.card (LinearMap.range (dotModHom m v)) =
      Nat.card (AddSubgroup.zmultiples ((vecGcd v : ℕ) : ZMod m)) := by
    change Nat.card (LinearMap.range (dotModHom m v)).toAddSubgroup = _
    rw [range_dotModHom_toAddSubgroup_eq]
  rw [hcard, Nat.card_zmultiples, ZMod.addOrderOf_coe (vecGcd v) hm.ne']

/-- When $\gcd(m, \mathrm{vecGcd}(\mathbf{v})) = 1$, the dot-product reduction map
$\pi_{m,\mathbf{v}} : \mathbb{Z}^s \to \mathbb{Z}/m\mathbb{Z}$ is surjective. -/
theorem surjective_dotModHom_of_coprime {m s : ℕ} {v : Fin s → ℤ}
    (hcop : Nat.Coprime m (vecGcd v)) :
    Function.Surjective (dotModHom m v) := by
  have hmem : (vecGcd v : ℤ) ∈ (AddSubgroup.zmultiples (vecGcd v : ℤ) : Set ℤ) :=
    AddSubgroup.mem_zmultiples (vecGcd v : ℤ)
  rw [← range_dotProduct_eq_zmultiples_vecGcd] at hmem
  obtain ⟨x₀, hx₀⟩ := hmem
  dsimp only at hx₀
  have hbez := Nat.gcd_eq_gcd_ab m (vecGcd v)
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  let y₀ : Fin s → ℤ := Nat.gcdB m (vecGcd v) • x₀
  have hy₀ : dotModHom m v y₀ = 1 := by
    rw [dotModHom_apply]
    have hdot : y₀ ⬝ᵥ v = (vecGcd v : ℤ) * Nat.gcdB m (vecGcd v) := by
      dsimp only [y₀]; rw [smul_dotProduct, smul_eq_mul, hx₀, mul_comm]
    have h1 : ((y₀ ⬝ᵥ v : ℤ) : ZMod m) =
        (1 : ZMod m) - (m : ZMod m) * (Nat.gcdA m (vecGcd v) : ZMod m) := by
      have hc := congrArg (Int.cast (R := ZMod m)) hbez
      push_cast at hc; rw [hdot]; push_cast; linear_combination -hc
    simpa using h1
  intro z
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
  exact ⟨k • y₀, by rw [map_smul, hy₀, zsmul_eq_mul, mul_one]⟩

/-- When $\gcd(m, \mathrm{vecGcd}(\mathbf{v})) = 1$, the quotient
$\mathbb{Z}^s / \mathcal{M}_{\mathbf{v}}$ is isomorphic as a $\mathbb{Z}$-module to
$\mathbb{Z}/m\mathbb{Z}$. -/
noncomputable def quotDotModSubmoduleEquivOfCoprime {m s : ℕ} {v : Fin s → ℤ}
    (hcop : Nat.Coprime m (vecGcd v)) :
    ((Fin s → ℤ) ⧸ dotModSubmodule m v) ≃ₗ[ℤ] ZMod m :=
  (Submodule.quotEquivOfEq _ _ (dotModSubmodule_def m v)).trans
    ((dotModHom m v).quotKerEquivOfSurjective (surjective_dotModHom_of_coprime hcop))

/-- When $m > 0$ and $\gcd(m, \mathrm{vecGcd}(\mathbf{v})) = 1$, the congruence submodule
$\mathcal{M}_{\mathbf{v}}$ has index $m$ in $\mathbb{Z}^s$. -/
theorem cardQuot_dotModSubmodule_of_coprime {m s : ℕ} (hm : 0 < m) {v : Fin s → ℤ}
    (hcop : Nat.Coprime m (vecGcd v)) :
    (dotModSubmodule m v).cardQuot = m := by
  rw [cardQuot_dotModSubmodule hm v, hcop.gcd_eq_one, Nat.div_one]

end VecGcdAndDotModIndex

section PrefixIntersectionIndex

/-- Every Vandermonde vector $\boldsymbol{\mu}_i = (1, \alpha^i, \dots, \alpha^{(s-1)i})$ with
$s > 0$ has coordinate greatest common divisor equal to $1$. -/
theorem vecGcd_muVec {s : ℕ} (hs_pos : 0 < s) (α : ℤ) (i : Fin s) :
    vecGcd (muVec s α i) = 1 := by
  apply Nat.dvd_one.mp
  have hdvd := Finset.gcd_dvd (f := fun k : Fin s ↦ (muVec s α i k).natAbs)
    (Finset.mem_univ ⟨0, hs_pos⟩)
  rwa [← vecGcd_def, muVec_zero_coord hs_pos α i, Int.natAbs_one] at hdvd

/-- Each Vandermonde congruence hyperplane $\mathcal{N}_i$ has index $p$ in $\mathbb{Z}^s$. -/
theorem cardQuot_submoduleNi {p s : ℕ} [Fact p.Prime] (hs_pos : 0 < s) (α : ℤ) (i : Fin s) :
    (submoduleNi p s α i).cardQuot = p := by
  rw [submoduleNi_def]
  refine cardQuot_dotModSubmodule_of_coprime (Fact.out : p.Prime).pos ?_
  rw [vecGcd_muVec hs_pos α i]; exact Nat.coprime_one_right p

private lemma dvd_neg_mod_add_iff {s : ℕ} (l j : Fin s) :
    s ∣ (s - (j : ℕ)) % s + (l : ℕ) ↔ l = j := by
  have hl := l.2; have hj := j.2
  by_cases hj0 : (j : ℕ) = 0
  · simp only [hj0, Nat.sub_zero, Nat.mod_self, zero_add]
    exact ⟨fun hdvd ↦ Fin.ext ((Nat.eq_zero_of_dvd_of_lt hdvd hl).trans hj0.symm),
      fun h ↦ by simp [congrArg Fin.val h, hj0]⟩
  · rw [Nat.mod_eq_of_lt (by omega)]
    refine ⟨?_, fun h ↦ by subst h; exact ⟨1, by omega⟩⟩
    rintro ⟨q, hq⟩
    have hpos : 0 < s - (j : ℕ) + (l : ℕ) := by omega
    have hlt : s - (j : ℕ) + (l : ℕ) < 2 * s := by omega
    have hq1 : q = 1 := by nlinarith
    subst hq1; exact Fin.ext (by omega)

private lemma mem_submoduleNi_muVec_neg_iff {p s : ℕ} [Fact p.Prime] (hs_dvd : s ∣ p - 1)
    {α : ℤ} (hα : IsPrimitiveRoot (α : ZMod p) s) (j l : Fin s) :
    muVec s α ⟨(s - (j : ℕ)) % s, Nat.mod_lt _ (Fin.pos j)⟩ ∈ submoduleNi p s α l ↔ l ≠ j := by
  let k : Fin s := ⟨(s - (j : ℕ)) % s, Nat.mod_lt _ (Fin.pos j)⟩
  rw [submoduleNi_def, mem_dotModSubmodule_iff_zmod, intCast_muVec, intCast_muVec,
    dotProduct_muModVec hα k l]
  have hdvd_iff : s ∣ (k : ℕ) + (l : ℕ) ↔ l = j := dvd_neg_mod_add_iff l j
  have hs_ne : (s : ZMod p) ≠ 0 := natCast_ne_zero_of_dvd_pred (Fin.pos j) hs_dvd
  by_cases hlj : l = j
  · subst hlj; simp [hdvd_iff.mpr rfl, hs_ne]
  · simp [hlj, mt hdvd_iff.mp hlj]

/-- For distinct indices $i \ne j$, the congruence hyperplane $\mathcal{N}_i$ is not contained in
$\mathcal{N}_j$. -/
theorem not_submoduleNi_le_submoduleNi {p s : ℕ} [Fact p.Prime] (hs_dvd : s ∣ p - 1)
    {α : ℤ} (hα : IsPrimitiveRoot (α : ZMod p) s) {i j : Fin s} (hij : i ≠ j) :
    ¬ submoduleNi p s α i ≤ submoduleNi p s α j := fun hle ↦
  (mem_submoduleNi_muVec_neg_iff hs_dvd hα j j).not.mpr (not_not.mpr rfl)
    (hle ((mem_submoduleNi_muVec_neg_iff hs_dvd hα j i).mpr hij))

/-- Distinct indices $i \ne j$ in $\{0, \dots, s - 1\}$ define distinct congruence hyperplanes
$\mathcal{N}_i \ne \mathcal{N}_j$. -/
theorem submoduleNi_ne_submoduleNi {p s : ℕ} [Fact p.Prime] (hs_dvd : s ∣ p - 1)
    {α : ℤ} (hα : IsPrimitiveRoot (α : ZMod p) s) {i j : Fin s} (hij : i ≠ j) :
    submoduleNi p s α i ≠ submoduleNi p s α j :=
  fun heq ↦ not_submoduleNi_le_submoduleNi hs_dvd hα hij heq.le

private lemma prefixInterN_zero {p s : ℕ} (hs_pos : 0 < s) (α : ℤ) :
    prefixInterN p s α 0 = submoduleNi p s α ⟨0, hs_pos⟩ := by
  ext x; rw [mem_prefixInterN_iff, mem_submoduleNi_iff]
  refine ⟨fun h ↦ h ⟨0, hs_pos⟩ le_rfl, fun hx i hi ↦ ?_⟩
  rwa [show i = ⟨0, hs_pos⟩ from Fin.ext (Nat.le_zero.mp hi)]

private lemma prefixInterN_eq_inf_pred {p s : ℕ} (α : ℤ) {i : ℕ} (hi1 : 1 ≤ i) (hi : i < s) :
    prefixInterN p s α i = prefixInterN p s α (i - 1) ⊓ submoduleNi p s α ⟨i, hi⟩ := by
  ext x
  rw [Submodule.mem_inf, mem_prefixInterN_iff, mem_prefixInterN_iff, mem_submoduleNi_iff]
  refine ⟨fun hx ↦ ⟨fun l hl ↦ hx l (by omega), hx ⟨i, hi⟩ le_rfl⟩, ?_⟩
  rintro ⟨hprev, hlast⟩ l hl
  rcases eq_or_lt_of_le hl with hli | hlt
  · rwa [show l = ⟨i, hi⟩ from Fin.ext hli]
  · exact hprev l (by omega)

/-- Each step in the prefix intersection chain $\mathcal{N}_0 \cap \dots \cap \mathcal{N}_{i-1}
\supseteq \mathcal{N}_0 \cap \dots \cap \mathcal{N}_i$ ($1 \le i < s$) has relative index $p$. -/
theorem relIndex_prefixInterN_succ {p s : ℕ} [Fact p.Prime] (hs_dvd : s ∣ p - 1)
    {α : ℤ} (hα : IsPrimitiveRoot (α : ZMod p) s) {i : ℕ} (hi1 : 1 ≤ i) (hi : i < s) :
    (prefixInterN p s α i).toAddSubgroup.relIndex
      (prefixInterN p s α (i - 1)).toAddSubgroup = p := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let idx : Fin s := ⟨i, hi⟩
  rw [prefixInterN_eq_inf_pred α hi1 hi]
  have hdvd : (prefixInterN p s α (i - 1) ⊓ submoduleNi p s α idx).toAddSubgroup.relIndex
      (prefixInterN p s α (i - 1)).toAddSubgroup ∣ p := by
    have h := (relIndex_inf_dvd_cardQuot (prefixInterN p s α (i - 1))
      (submoduleNi p s α idx)).2
    rwa [cardQuot_submoduleNi (by omega) α idx] at h
  rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
  · exfalso
    have hle : prefixInterN p s α (i - 1) ≤ submoduleNi p s α idx :=
      fun x hx ↦ (AddSubgroup.relIndex_eq_one.mp h1 hx).2
    let w := muVec s α ⟨(s - (idx : ℕ)) % s, Nat.mod_lt _ (Fin.pos idx)⟩
    have hw_prev : w ∈ prefixInterN p s α (i - 1) := by
      rw [mem_prefixInterN_iff]; intro l hl; rw [← mem_submoduleNi_iff]
      exact (mem_submoduleNi_muVec_neg_iff hs_dvd hα idx l).mpr fun h_eq ↦ by
        have hval : (l : ℕ) = i := congrArg Fin.val h_eq; omega
    exact (mem_submoduleNi_muVec_neg_iff hs_dvd hα idx idx).not.mpr (not_not.mpr rfl)
      (hle hw_prev)
  · exact hp_eq

/-- For every $i < s$, the prefix intersection $\mathcal{N}_0 \cap \dots \cap \mathcal{N}_i$ has
index $p^{i+1}$ in $\mathbb{Z}^s$. -/
theorem cardQuot_prefixInterN {p s : ℕ} [Fact p.Prime] (hs_dvd : s ∣ p - 1)
    {α : ℤ} (hα : IsPrimitiveRoot (α : ZMod p) s) {i : ℕ} (hi : i < s) :
    (prefixInterN p s α i).cardQuot = p ^ (i + 1) := by
  induction i with
  | zero =>
    rw [prefixInterN_zero hi α, zero_add, pow_one]
    exact cardQuot_submoduleNi hi α ⟨0, hi⟩
  | succ k ih =>
    have hle : prefixInterN p s α (k + 1) ≤ prefixInterN p s α k := by
      rw [prefixInterN_eq_inf_pred α (by omega) hi]; exact inf_le_left
    rw [cardQuot_eq_cardQuot_mul_relIndex hle, ih (by omega)]
    have hrel := relIndex_prefixInterN_succ hs_dvd hα (i := k + 1) (by omega) hi
    simp only [Nat.add_sub_cancel] at hrel
    rw [hrel, ← pow_succ]

/-- Concrete verification at $p = 3, s = 2, \alpha = 2, i = 1$ that
$[\mathbb{Z}^2 : \mathcal{N}_0 \cap \mathcal{N}_1] = 3^2 = 9 \ne 3^1$, demonstrating the
off-by-one exponent in the un-repaired formula $p^i$. -/
theorem counterexample_eq_nova2 :
    IsPrimitiveRoot ((2 : ℤ) : ZMod 3) 2 ∧
      (prefixInterN 3 2 2 1).cardQuot = 9 ∧
      (prefixInterN 3 2 2 1).cardQuot ≠ 3 ^ 1 := by
  have hsq : ((2 : ℤ) : ZMod 3) ^ 2 = 1 := by decide
  have hne1 : ((2 : ℤ) : ZMod 3) ≠ 1 := by decide
  have hα : IsPrimitiveRoot ((2 : ℤ) : ZMod 3) 2 := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨hsq, fun l hl ↦ ?_⟩
    rcases Nat.even_or_odd l with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k, by ring⟩
    · exfalso
      rw [pow_add, pow_mul, hsq, one_pow, one_mul, pow_one] at hl
      exact hne1 hl
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hcard : (prefixInterN 3 2 2 1).cardQuot = 9 := by
    have h := cardQuot_prefixInterN (p := 3) (s := 2) (by decide) hα (i := 1) (by omega)
    norm_num at h; exact h
  exact ⟨hα, hcard, by omega⟩

end PrefixIntersectionIndex

section SubmoduleMpAndMtildeIndex

private lemma cardQuot_map_linearEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (M : Submodule ℤ A) (e : A ≃ₗ[ℤ] B) :
    (M.map e.toLinearMap).cardQuot = M.cardQuot := by
  change (M.map e.toLinearMap).toAddSubgroup.index = M.toAddSubgroup.index
  have hmap : (M.map e.toLinearMap).toAddSubgroup =
      M.toAddSubgroup.map e.toAddEquiv.toAddMonoidHom := rfl
  rw [hmap]; exact AddSubgroup.index_map_equiv M.toAddSubgroup e.toAddEquiv

private lemma relIndex_map_linearEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (M₁ M₂ : Submodule ℤ A) (e : A ≃ₗ[ℤ] B) :
    (M₁.map e.toLinearMap).toAddSubgroup.relIndex (M₂.map e.toLinearMap).toAddSubgroup =
      M₁.toAddSubgroup.relIndex M₂.toAddSubgroup := by
  have h1 : (M₁.map e.toLinearMap).toAddSubgroup =
      M₁.toAddSubgroup.map e.toAddEquiv.toAddMonoidHom := rfl
  have h2 : (M₂.map e.toLinearMap).toAddSubgroup =
      M₂.toAddSubgroup.map e.toAddEquiv.toAddMonoidHom := rfl
  rw [h1, h2]; exact AddSubgroup.relIndex_map_map_of_injective M₁.toAddSubgroup
    M₂.toAddSubgroup e.injective

/-- Quotient index of the coordinate congruence submodule `vecSubmoduleMp` in $\mathbb{Z}^s$:
$p^{(s+1)/2}$ when $s$ is odd, and $p^{(s+2)/2}$ when $s$ is even. -/
theorem cardQuot_vecSubmoduleMp {p s : ℕ} [Fact p.Prime] (hs_pos : 0 < s) (hs_dvd : s ∣ p - 1)
    {α : ℤ} (hα : IsPrimitiveRoot (α : ZMod p) s) :
    (vecSubmoduleMp p s α).cardQuot =
      if Odd s then p ^ ((s + 1) / 2) else p ^ ((s + 2) / 2) := by
  rw [vecSubmoduleMp_def, cardQuot_prefixInterN hs_dvd hα (Nat.div_lt_self hs_pos (by decide))]
  split_ifs with hodd
  · obtain ⟨k, rfl⟩ := hodd; congr 1; omega
  · obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp hodd; congr 1; omega

private lemma relIndex_vecSubmoduleMtilde_vecSubmoduleMp {p s : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hs_pos : 0 < s) (α : ℤ) :
    (vecSubmoduleMtilde p s α).toAddSubgroup.relIndex
      (vecSubmoduleMp p s α).toAddSubgroup = 2 := by
  let P : Submodule ℤ (Fin s → ℤ) := dotModSubmodule 2 (fun _ ↦ 1)
  have hP_card : P.cardQuot = 2 := by
    refine cardQuot_dotModSubmodule_of_coprime (by decide) ?_
    have hgcd : vecGcd (fun _ : Fin s ↦ (1 : ℤ)) = 1 := by
      apply Nat.dvd_one.mp
      have hd := Finset.gcd_dvd (f := fun _ : Fin s ↦ (1 : ℤ).natAbs)
        (Finset.mem_univ ⟨0, hs_pos⟩)
      rwa [← vecGcd_def, Int.natAbs_one] at hd
    rw [hgcd]; exact Nat.coprime_one_right 2
  rw [vecSubmoduleMtilde_def]
  have hdvd : (vecSubmoduleMp p s α ⊓ P).toAddSubgroup.relIndex
      (vecSubmoduleMp p s α).toAddSubgroup ∣ 2 :=
    hP_card ▸ (relIndex_inf_dvd_cardQuot (vecSubmoduleMp p s α) P).2
  rcases Nat.prime_two.eq_one_or_self_of_dvd _ hdvd with h1 | h2
  · exfalso
    have hle : vecSubmoduleMp p s α ≤ P :=
      fun x hx ↦ (AddSubgroup.relIndex_eq_one.mp h1 hx).2
    let w : Fin s → ℤ := Pi.single ⟨0, hs_pos⟩ (p : ℤ)
    have hw_mp : w ∈ vecSubmoduleMp p s α := by
      rw [mem_vecSubmoduleMp_iff]; intro i _
      exact ⟨muVec s α i ⟨0, hs_pos⟩, by simp [w]⟩
    have hw_P : ((2 : ℕ) : ℤ) ∣ w ⬝ᵥ (fun _ : Fin s ↦ (1 : ℤ)) :=
      mem_dotModSubmodule_iff.mp (hle hw_mp)
    have hdot : w ⬝ᵥ (fun _ : Fin s ↦ (1 : ℤ)) = (p : ℤ) := by simp [w]
    rw [hdot, Int.ofNat_dvd] at hw_P
    rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd 2 hw_P with h21 | h2p
    · omega
    · exact hp2 h2p.symm
  · exact h2

section CyclotomicSubfieldIndices

variable {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [NumberField L]
  [hL : IsCyclotomicExtension {p} ℚ L]

/-- The quotient index $[\mathcal{O}_K : \mathcal{M}_p]$ equals $p^{(s+1)/2}$ if
$s = [K : \mathbb{Q}]$ is odd and $p^{(s+2)/2}$ if $s$ is even. -/
theorem cardQuot_submoduleMp (K : IntermediateField ℚ L) {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) {α : ℤ}
    (hα : IsPrimitiveRoot (α : ZMod p) (Module.finrank ℚ K)) :
    (submoduleMp K hζ u hu α).cardQuot =
      if Odd (Module.finrank ℚ K) then p ^ ((Module.finrank ℚ K + 1) / 2)
      else p ^ ((Module.finrank ℚ K + 2) / 2) := by
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {p} ℚ L
  have : FiniteDimensional ℚ K := Module.Finite.left ℚ K L
  rw [submoduleMp_def, cardQuot_map_linearEquiv]
  exact cardQuot_vecSubmoduleMp Module.finrank_pos (finrank_subfield_dvd K) hα

/-- Odd-degree formula for $[\mathcal{O}_K : \mathcal{M}_p]$: when $s = [K : \mathbb{Q}]$ is odd,
$[\mathcal{O}_K : \mathcal{M}_p] = p^{(s+1)/2}$. -/
theorem cardQuot_submoduleMp_odd (K : IntermediateField ℚ L) {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) {α : ℤ}
    (hα : IsPrimitiveRoot (α : ZMod p) (Module.finrank ℚ K))
    (hodd : Odd (Module.finrank ℚ K)) :
    (submoduleMp K hζ u hu α).cardQuot = p ^ ((Module.finrank ℚ K + 1) / 2) := by
  rw [cardQuot_submoduleMp K hζ u hu hα, ite_eq_left_iff.mpr fun h ↦ (h hodd).elim]

/-- Even-degree formula for $[\mathcal{O}_K : \mathcal{M}_p]$: when $s = [K : \mathbb{Q}]$ is
even, $[\mathcal{O}_K : \mathcal{M}_p] = p^{(s+2)/2}$. -/
theorem cardQuot_submoduleMp_even (K : IntermediateField ℚ L) {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) {α : ℤ}
    (hα : IsPrimitiveRoot (α : ZMod p) (Module.finrank ℚ K))
    (heven : Even (Module.finrank ℚ K)) :
    (submoduleMp K hζ u hu α).cardQuot = p ^ ((Module.finrank ℚ K + 2) / 2) := by
  have hnot_odd : ¬ Odd (Module.finrank ℚ K) := Nat.not_odd_iff_even.mpr heven
  rw [cardQuot_submoduleMp K hζ u hu hα, ite_eq_right_iff.mpr fun h ↦ (hnot_odd h).elim]

/-- For every odd prime $p \ne 2$, the even-sum congruence submodule $\tilde{\mathcal{M}}_p$ has
relative index $2$ inside $\mathcal{M}_p$. -/
theorem relIndex_submoduleMtilde_submoduleMp (K : IntermediateField ℚ L) {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) (α : ℤ)
    (hp2 : p ≠ 2) :
    (submoduleMtilde K hζ u hu α).toAddSubgroup.relIndex
      (submoduleMp K hζ u hu α).toAddSubgroup = 2 := by
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {p} ℚ L
  have : FiniteDimensional ℚ K := Module.Finite.left ℚ K L
  rw [submoduleMtilde_def, submoduleMp_def, relIndex_map_linearEquiv]
  exact relIndex_vecSubmoduleMtilde_vecSubmoduleMp hp2 Module.finrank_pos α

/-- For every odd prime $p \ne 2$, the index $[\mathcal{O}_K : \tilde{\mathcal{M}}_p]$ equals
$2 p^{(s+1)/2}$ if $s = [K : \mathbb{Q}]$ is odd and $2 p^{(s+2)/2}$ if $s$ is even. -/
theorem cardQuot_submoduleMtilde (K : IntermediateField ℚ L) {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) {α : ℤ}
    (hα : IsPrimitiveRoot (α : ZMod p) (Module.finrank ℚ K)) (hp2 : p ≠ 2) :
    (submoduleMtilde K hζ u hu α).cardQuot =
      if Odd (Module.finrank ℚ K) then 2 * p ^ ((Module.finrank ℚ K + 1) / 2)
      else 2 * p ^ ((Module.finrank ℚ K + 2) / 2) := by
  rw [cardQuot_eq_cardQuot_mul_relIndex (submoduleMtilde_le_submoduleMp K hζ u hu α),
    relIndex_submoduleMtilde_submoduleMp K hζ u hu α hp2,
    cardQuot_submoduleMp K hζ u hu hα, mul_comm]
  split_ifs <;> rfl

/-- Odd-degree formula for $[\mathcal{O}_K : \tilde{\mathcal{M}}_p]$ when $p \ne 2$:
$[\mathcal{O}_K : \tilde{\mathcal{M}}_p] = 2 p^{(s+1)/2}$. -/
theorem cardQuot_submoduleMtilde_odd (K : IntermediateField ℚ L) {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) {α : ℤ}
    (hα : IsPrimitiveRoot (α : ZMod p) (Module.finrank ℚ K)) (hp2 : p ≠ 2)
    (hodd : Odd (Module.finrank ℚ K)) :
    (submoduleMtilde K hζ u hu α).cardQuot = 2 * p ^ ((Module.finrank ℚ K + 1) / 2) := by
  rw [cardQuot_submoduleMtilde K hζ u hu hα hp2, ite_eq_left_iff.mpr fun h ↦ (h hodd).elim]

/-- Even-degree formula for $[\mathcal{O}_K : \tilde{\mathcal{M}}_p]$: when
$s = [K : \mathbb{Q}]$ is even (which automatically forces $p \ne 2$),
$[\mathcal{O}_K : \tilde{\mathcal{M}}_p] = 2 p^{(s+2)/2}$. -/
theorem cardQuot_submoduleMtilde_even (K : IntermediateField ℚ L) {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) {α : ℤ}
    (hα : IsPrimitiveRoot (α : ZMod p) (Module.finrank ℚ K))
    (heven : Even (Module.finrank ℚ K)) :
    (submoduleMtilde K hζ u hu α).cardQuot = 2 * p ^ ((Module.finrank ℚ K + 2) / 2) := by
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {p} ℚ L
  have : FiniteDimensional ℚ K := Module.Finite.left ℚ K L
  have hs_dvd : Module.finrank ℚ K ∣ p - 1 := finrank_subfield_dvd K
  have hp2 : p ≠ 2 := by
    rintro rfl
    have h1 : Module.finrank ℚ K = 1 := Nat.dvd_one.mp hs_dvd
    obtain ⟨k, hk⟩ := heven; omega
  have hnot_odd : ¬ Odd (Module.finrank ℚ K) := Nat.not_odd_iff_even.mpr heven
  rw [cardQuot_submoduleMtilde K hζ u hu hα hp2, ite_eq_right_iff.mpr fun h ↦ (hnot_odd h).elim]

end CyclotomicSubfieldIndices

/-- Concrete verification at $p = 2$, $L = \mathbb{Q}$, $K = \top$ ($[K : \mathbb{Q}] = 1$),
$\zeta = -1$, $u = 1$, $\alpha = 1$ that $[\mathcal{O}_K : \tilde{\mathcal{M}}_2] = 2 \ne
2 \cdot 2^{(1+1)/2} = 4$, showing that $p \ne 2$ is necessary in the odd-degree branch of the
index formula for $\tilde{\mathcal{M}}_p$. -/
theorem counterexample_corol_indice_two :
    ∃ (hL : IsCyclotomicExtension {2} ℚ ℚ)
      (hζ : IsPrimitiveRoot (-1 : ℚ) 2)
      (hu : orderOf ((1 : ℕ) : ZMod 2) = 2 - 1),
      Odd (Module.finrank ℚ (⊤ : IntermediateField ℚ ℚ)) ∧
      IsPrimitiveRoot ((1 : ℤ) : ZMod 2) (Module.finrank ℚ (⊤ : IntermediateField ℚ ℚ)) ∧
      (submoduleMtilde (p := 2) (hL := hL) (⊤ : IntermediateField ℚ ℚ) hζ 1 hu 1).cardQuot = 2 ∧
      (submoduleMtilde (p := 2) (hL := hL) (⊤ : IntermediateField ℚ ℚ) hζ 1 hu 1).cardQuot ≠
        2 * 2 ^ ((Module.finrank ℚ (⊤ : IntermediateField ℚ ℚ) + 1) / 2) := by
  have hζ : IsPrimitiveRoot (-1 : ℚ) 2 := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by norm_num, fun l hl ↦ ?_⟩
    rcases Nat.even_or_odd l with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k, by ring⟩
    · exfalso
      linarith [show (-1 : ℚ) ^ (2 * k + 1) = -1 from Odd.neg_one_pow ⟨k, rfl⟩]
  have hL : IsCyclotomicExtension {2} ℚ ℚ :=
    (IsCyclotomicExtension.iff_singleton 2 ℚ ℚ).mpr ⟨⟨-1, hζ⟩, Subalgebra.algebraMap_mem _⟩
  have hu : orderOf ((1 : ℕ) : ZMod 2) = 2 - 1 := by simp
  have hfin : Module.finrank ℚ (⊤ : IntermediateField ℚ ℚ) = 1 :=
    Nat.dvd_one.mp (finrank_subfield_dvd (p := 2) (hL := hL) (⊤ : IntermediateField ℚ ℚ))
  have hodd : Odd (Module.finrank ℚ (⊤ : IntermediateField ℚ ℚ)) := hfin ▸ odd_one
  have hα : IsPrimitiveRoot ((1 : ℤ) : ZMod 2)
      (Module.finrank ℚ (⊤ : IntermediateField ℚ ℚ)) := hfin ▸ IsPrimitiveRoot.one
  have heq : vecSubmoduleMtilde 2 1 1 = dotModSubmodule 2 (fun _ : Fin 1 ↦ (1 : ℤ)) := by
    ext x
    rw [mem_vecSubmoduleMtilde_iff, mem_vecSubmoduleMp_iff, mem_dotModSubmodule_iff,
      Fin.forall_fin_one]
    simp [dotProduct, muVec_apply]
  have hcard :
      (submoduleMtilde (p := 2) (hL := hL) (⊤ : IntermediateField ℚ ℚ) hζ 1 hu 1).cardQuot =
        2 := by
    rw [submoduleMtilde_def, cardQuot_map_linearEquiv]
    have hcard1 :
        (vecSubmoduleMtilde 2 (Module.finrank ℚ (⊤ : IntermediateField ℚ ℚ)) 1).cardQuot =
          (vecSubmoduleMtilde 2 1 1).cardQuot := by rw [hfin]
    rw [hcard1, heq]
    refine cardQuot_dotModSubmodule_of_coprime (by decide) ?_
    have hgcd : vecGcd (fun _ : Fin 1 ↦ (1 : ℤ)) = 1 := by decide
    rw [hgcd]; exact Nat.coprime_one_right 2
  refine ⟨hL, hζ, hu, hodd, hα, hcard, ?_⟩
  rw [hcard, hfin]; decide

end SubmoduleMpAndMtildeIndex

end Papers.arxiv_2608_17056
