module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Zeng, Hangyang Meng, "Hall complement
   numbers", arXiv:2607.15010 (v1), https://arxiv.org/abs/2607.15010. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2

import Mathlib.LinearAlgebra.Projectivization.Cardinality
import PaperLib.GroupTheory.TriangleGroup.Macbeath

/-!
# Borel Containment for Sylow-$p$ Overgroups in $\mathrm{PSL}_2(\mathbb{F}_p)$

Structural subgroup properties of $\mathrm{PSL}_2(\mathbb{F}_p) =
\mathrm{Matrix.ProjectiveSpecialLinearGroup}\, (\mathrm{Fin}\, 2)\, (\mathrm{ZMod}\, p)$
for odd primes $p > 2$, used in `Papers.arxiv_2607_15010`:

- **Projective line cardinality (`natCard_projectivization_fin_two_zmod`)**:
  $|\mathbb{P}^1(\mathbb{F}_p)| = p + 1$.
- **Borel stabilizer cardinality (`natCard_stabilizer_psl2_zmod_prime`)**: the point stabilizer
  $B = \mathrm{Stab}_{\mathrm{PSL}_2(\mathbb{F}_p)}([1 : 0])$ has order $p(p - 1) / 2$.
- **Sylow-$p$ unipotent subgroup and two-point generation (`iwasawaT_sup_eq_top_of_ne`)**: any
  two distinct points $x \neq y$ of $\mathbb{P}^1(\mathbb{F}_p)$ satisfy $U_x \sqcup U_y = \top$.
- **Dickson's Sylow-$p$ overgroup theorem (`card_dvd_borel_of_sylow_le_psl2`)**: for any odd
  prime $p > 2$, every proper subgroup $H < \mathrm{PSL}_2(\mathbb{F}_p)$ containing a Sylow
  $p$-subgroup of $\mathrm{PSL}_2(\mathbb{F}_p)$ is conjugate to a subgroup of $B$, and hence
  $|H| \mid p(p - 1) / 2$.

## Main declarations

- `Papers.arxiv_2607_15010.projInf`
- `Papers.arxiv_2607_15010.natCard_psl2_zmod_prime_eq`
- `Papers.arxiv_2607_15010.natCard_projectivization_fin_two_zmod`
- `Papers.arxiv_2607_15010.natCard_stabilizer_psl2_zmod_prime`
- `Papers.arxiv_2607_15010.iwasawaT_sup_eq_top_of_ne`
- `Papers.arxiv_2607_15010.card_dvd_borel_of_sylow_le_psl2`

## Source correspondence

- `Hall_complement_number.tex` (`arXiv:2607.15010v1`):
  - Section 2, proof of Theorem A: order formula $|\mathrm{PSL}_2(p)| =
    p(p - 1)(p + 1) / 2$ and Borel divisibility $|H| \mid p(p - 1) / 2$ for proper subgroups
    $H < \mathrm{PSL}_2(p)$ containing a Sylow $p$-subgroup.

## Formalization notes

None.
-/

public section

open scoped LinearAlgebra.Projectivization Pointwise

namespace Papers.arxiv_2607_15010

/-- The distinguished point $[1 : 0] \in \mathbb{P}^1(\mathbb{F}_p)$. -/
@[expose] def projInf (p : ℕ) [Fact p.Prime] : ℙ (ZMod p) (Fin 2 → ZMod p) :=
  Projectivization.mk (ZMod p) (Pi.single 0 1) (Pi.single_ne_zero_iff.2 one_ne_zero)

private def projZero (p : ℕ) [Fact p.Prime] : ℙ (ZMod p) (Fin 2 → ZMod p) :=
  Projectivization.mk (ZMod p) (Pi.single 1 1) (Pi.single_ne_zero_iff.2 one_ne_zero)

private lemma projInf_ne_projZero (p : ℕ) [Fact p.Prime] : projInf p ≠ projZero p := by
  intro h
  rw [projInf, projZero, Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨a, ha⟩ := h
  have h0 := congrFun ha 0
  simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.reduceEq, ↓reduceIte,
    mul_zero] at h0
  exact one_ne_zero h0.symm

/-- For every prime $p$, the projective line $\mathbb{P}^1(\mathbb{F}_p)$ has cardinality
$p + 1$. -/
theorem natCard_projectivization_fin_two_zmod (p : ℕ) [Fact p.Prime] :
    Nat.card (ℙ (ZMod p) (Fin 2 → ZMod p)) = p + 1 := by
  rw [Projectivization.card_of_finrank_two (ZMod p) (Fin 2 → ZMod p)
    (by rw [Module.finrank_fin_fun]), Nat.card_zmod]

/-- For every odd prime $p > 2$, $|\mathrm{PSL}_2(\mathbb{F}_p)| = p(p - 1)(p + 1) / 2$. -/
theorem natCard_psl2_zmod_prime_eq (p : ℕ) [hp_prime : Fact p.Prime] (hp : 2 < p) :
    Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)) =
      p * (p - 1) * (p + 1) / 2 := by
  rw [TauCeti.TriangleGroup.natCard_psl2_zmod_prime p hp]
  have hsq : p ^ 2 - 1 = (p - 1) * (p + 1) := by
    have h1 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp_prime.out.pos
    zify [h1, show 1 ≤ p by omega]
    ring
  rw [hsq, mul_assoc]

private lemma exists_smul_pair_psl2 (p : ℕ) [Fact p.Prime]
    {x₁ x₂ y₁ y₂ : ℙ (ZMod p) (Fin 2 → ZMod p)} (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂) :
    ∃ g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p), g • x₁ = y₁ ∧ g • x₂ = y₂ := by
  have h2 : MulAction.IsMultiplyPretransitive
      (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) (ℙ (ZMod p) (Fin 2 → ZMod p)) 2 :=
    inferInstance
  obtain ⟨g_SL, h1, h2'⟩ := MulAction.is_two_pretransitive_iff.mp h2 hx hy
  exact ⟨(g_SL : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)), h1, h2'⟩

private lemma psl2_isPretransitive (p : ℕ) [Fact p.Prime] :
    MulAction.IsPretransitive
      (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p))
      (ℙ (ZMod p) (Fin 2 → ZMod p)) := by
  refine ⟨fun x y ↦ ?_⟩
  have _ : Nontrivial (ℙ (ZMod p) (Fin 2 → ZMod p)) :=
    ⟨⟨projInf p, projZero p, projInf_ne_projZero p⟩⟩
  obtain ⟨z, hxz⟩ := exists_ne x
  obtain ⟨w, hyw⟩ := exists_ne y
  obtain ⟨g, hg, _⟩ := exists_smul_pair_psl2 p hxz.symm hyw.symm
  exact ⟨g, hg⟩

/-- In $\mathrm{PSL}_2(\mathbb{F}_p)$, the unipotent root subgroups `PSL.iwasawaT x` and
`PSL.iwasawaT y` attached to any two distinct points $x \neq y$ of $\mathbb{P}^1(\mathbb{F}_p)$
generate the entire group $\mathrm{PSL}_2(\mathbb{F}_p)$. -/
theorem iwasawaT_sup_eq_top_of_ne (p : ℕ) [Fact p.Prime]
    {x y : ℙ (ZMod p) (Fin 2 → ZMod p)} (hxy : x ≠ y) :
    PSL.iwasawaT x ⊔ PSL.iwasawaT y = ⊤ := by
  have hbase : PSL.iwasawaT (projInf p) ⊔ PSL.iwasawaT (projZero p) = ⊤ := by
    rw [PSL.iwasawaT, PSL.iwasawaT, projInf, projZero, Projectivization.submodule_mk,
      Projectivization.submodule_mk, ← Subgroup.map_sup, SL2Gen.SL_card_two_lineStab_sup_eq_top,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)]
  obtain ⟨g, hgx, hgy⟩ := exists_smul_pair_psl2 p (projInf_ne_projZero p) hxy
  have hconj (z : ℙ (ZMod p) (Fin 2 → ZMod p)) :
      PSL.iwasawaT (g • z) = MulAut.conj g • PSL.iwasawaT z := by
    change (PSL2.Iwasawa (F := ZMod p)).T (g • z) =
      MulAut.conj g • (PSL2.Iwasawa (F := ZMod p)).T z
    exact (PSL2.Iwasawa (F := ZMod p)).is_conj g z
  rw [← hgx, ← hgy, hconj (projInf p), hconj (projZero p)]
  change (PSL.iwasawaT (projInf p)).map (MulAut.conj g).toMonoidHom ⊔
      (PSL.iwasawaT (projZero p)).map (MulAut.conj g).toMonoidHom = ⊤
  rw [← Subgroup.map_sup, hbase, Subgroup.map_top_of_surjective _ (MulAut.conj g).surjective]

/-- For every odd prime $p > 2$, the point stabilizer
$B = \mathrm{Stab}_{\mathrm{PSL}_2(\mathbb{F}_p)}([1 : 0])$ has cardinality $p(p - 1) / 2$. -/
theorem natCard_stabilizer_psl2_zmod_prime (p : ℕ) [hp_prime : Fact p.Prime] (hp : 2 < p) :
    Nat.card (MulAction.stabilizer
      (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)) (projInf p)) =
      p * (p - 1) / 2 := by
  let G := Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)
  let _ : Fintype G := Fintype.ofFinite G
  let _ : MulAction.IsPretransitive G (ℙ (ZMod p) (Fin 2 → ZMod p)) :=
    psl2_isPretransitive p
  have horb : Nat.card (MulAction.orbit G (projInf p)) = p + 1 := by
    rw [MulAction.orbit_eq_univ G (projInf p), Nat.card_coe_set_eq, Set.ncard_univ,
      natCard_projectivization_fin_two_zmod p]
  let _ : Fintype (MulAction.orbit G (projInf p)) := Fintype.ofFinite _
  let _ : Fintype (MulAction.stabilizer G (projInf p)) := Fintype.ofFinite _
  have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G (projInf p)
  simp only [← Nat.card_eq_fintype_card] at hos
  rw [horb, natCard_psl2_zmod_prime_eq p hp] at hos
  have hp_odd : Odd p := hp_prime.out.odd_of_ne_two (by omega)
  have h2_dvd : 2 ∣ p - 1 := by
    obtain ⟨m, rfl⟩ := hp_odd
    exact ⟨m, by omega⟩
  obtain ⟨k, hk⟩ := h2_dvd
  have hdiv_eq : p * (p - 1) * (p + 1) / 2 = (p + 1) * (p * k) := by
    have hmul : p * (p - 1) * (p + 1) = (p + 1) * (p * k) * 2 := by
      rw [hk]
      ring
    rw [hmul, Nat.mul_div_left _ (by decide)]
  have hborel_eq : p * (p - 1) / 2 = p * k := by
    have hmul : p * (p - 1) = (p * k) * 2 := by
      rw [hk]
      ring
    rw [hmul, Nat.mul_div_left _ (by decide)]
  rw [hborel_eq]
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p + 1) (hos.trans hdiv_eq)

private def unipotentSL (p : ℕ) (t : ZMod p) : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) :=
  ⟨Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else t) else (if j = 0 then 0 else 1),
    by simp only [Matrix.det_fin_two, Matrix.of_apply, ↓reduceIte, Fin.reduceEq, one_mul,
      mul_zero, sub_zero]⟩

private lemma sl2_smul_apply {p : ℕ} (A : Matrix.SpecialLinearGroup (Fin 2) (ZMod p))
    (w : Fin 2 → ZMod p) (i : Fin 2) :
    (A • w) i = A.1 i 0 * w 0 + A.1 i 1 * w 1 := by
  change Matrix.mulVec A.1 w i = A.1 i 0 * w 0 + A.1 i 1 * w 1
  rw [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_two]; rfl

private lemma unipotentSL_mem_lineStab (p : ℕ) [Fact p.Prime] (t : ZMod p) :
    unipotentSL p t ∈ Matrix.SpecialLinearGroup.lineStab (projInf p).submodule := by
  rw [projInf, Projectivization.submodule_mk, Matrix.SpecialLinearGroup.mem_lineStab_iff]
  intro w
  rw [Submodule.mem_span_singleton]
  refine ⟨t * w 1, funext fun i ↦ ?_⟩
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same,
      smul_eq_mul]
    rw [sl2_smul_apply]
    simp only [Fin.isValue, unipotentSL, Matrix.of_apply, ↓reduceIte, Fin.reduceEq, one_mul]
    ring
  · rw [Pi.sub_apply, sl2_smul_apply]
    simp only [Fin.mk_one, Fin.isValue, unipotentSL, Matrix.of_apply, Fin.reduceEq, ↓reduceIte,
      zero_mul, one_mul, zero_add, sub_self, Pi.smul_apply, Pi.single_eq_of_ne, smul_zero,
      ne_eq, not_false_eq_true]

private lemma eq_unipotentSL_of_mem_lineStab (p : ℕ) [Fact p.Prime]
    {A : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)}
    (hA : A ∈ Matrix.SpecialLinearGroup.lineStab (projInf p).submodule) :
    A = unipotentSL p (A.1 0 1) := by
  rw [projInf, Projectivization.submodule_mk] at hA
  have hfix : A • (Pi.single 0 (1 : ZMod p) : Fin 2 → ZMod p) = Pi.single 0 1 :=
    Matrix.SpecialLinearGroup.lineStab_fix_of_span _ A hA
  have h00 : A.1 0 0 = 1 := by
    have h := congrFun hfix 0
    simpa [sl2_smul_apply] using h
  have h10 : A.1 1 0 = 0 := by
    have h := congrFun hfix 1
    simpa [sl2_smul_apply] using h
  have hdet : A.1.det = 1 := A.2
  rw [Matrix.det_fin_two, h00, h10, one_mul, mul_zero, sub_zero] at hdet
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, unipotentSL, Matrix.of_apply, ↓reduceIte,
      Fin.reduceEq, h00, h10, hdet]

private lemma unipotentSL_inv (p : ℕ) (t : ZMod p) :
    (unipotentSL p t)⁻¹ = unipotentSL p (-t) := by
  apply inv_eq_of_mul_eq_one_right
  refine Subtype.ext ?_
  change (unipotentSL p t).1 * (unipotentSL p (-t)).1 = 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, unipotentSL, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, ↓reduceIte, Fin.reduceEq, one_mul, mul_zero, add_zero,
      mul_one, neg_add_cancel, zero_mul, zero_add, Matrix.one_apply_eq, Matrix.one_apply_ne,
      ne_eq, not_false_eq_true]

private lemma natCard_iwasawaT_projInf (p : ℕ) [Fact p.Prime] :
    Nat.card (PSL.iwasawaT (projInf p)) = p := by
  let G := Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)
  let f : ZMod p → PSL.iwasawaT (projInf p) := fun t ↦
    ⟨(unipotentSL p t : G), ⟨unipotentSL p t, unipotentSL_mem_lineStab p t, rfl⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun t₁ t₂ ht ↦ ?_, fun ⟨g, A, hA, hgA⟩ ↦ ?_⟩
    · have hmk : ((unipotentSL p t₁ : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) : G) =
          ((unipotentSL p t₂ : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) : G) :=
        congrArg Subtype.val ht
      rw [QuotientGroup.eq_iff_div_mem] at hmk
      obtain ⟨r, _, hmat⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hmk
      have h01 := congrFun (congrFun hmat 0) 1
      have hdiv : (unipotentSL p t₁ / unipotentSL p t₂ :
          Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) =
          unipotentSL p t₁ * unipotentSL p (-t₂) := by
        rw [div_eq_mul_inv, unipotentSL_inv]
      rw [hdiv] at h01
      have hscal01 : Matrix.scalar (Fin 2) r 0 1 = 0 := by
        rw [Matrix.scalar_apply]
        exact Matrix.diagonal_apply_ne _ (by decide)
      have hmul01 : ((unipotentSL p t₁ * unipotentSL p (-t₂) :
          Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 =
          t₁ - t₂ := by
        change ((unipotentSL p t₁).1 * (unipotentSL p (-t₂)).1) 0 1 = t₁ - t₂
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        simp only [Fin.isValue, unipotentSL, Matrix.of_apply, ↓reduceIte, Fin.reduceEq, one_mul,
          mul_one]
        ring
      have hdiff : t₁ - t₂ = 0 := hmul01.symm.trans (h01.symm.trans hscal01)
      exact sub_eq_zero.mp hdiff
    · subst hgA
      refine ⟨A.1 0 1, Subtype.ext ?_⟩
      change ((unipotentSL p (A.1 0 1) : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) : G) =
        ((A : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) : G)
      rw [← eq_unipotentSL_of_mem_lineStab p hA]
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_zmod]

private lemma sylowIwasawaProjInf_not_dvd_index (p : ℕ) [hp_prime : Fact p.Prime] (hp : 2 < p) :
    ¬ p ∣ (PSL.iwasawaT (projInf p)).index := by
  intro hdvd
  let U := PSL.iwasawaT (projInf p)
  have hUcard : Nat.card U = p := natCard_iwasawaT_projInf p
  have hmul : Nat.card U * U.index =
      Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)) := U.card_mul_index
  rw [hUcard, natCard_psl2_zmod_prime_eq p hp] at hmul
  have hp_odd : Odd p := hp_prime.out.odd_of_ne_two (by omega)
  obtain ⟨m, hm⟩ := hp_odd
  have hp1 : p - 1 = 2 * m := by omega
  let k : ℕ := 2 * m * (m + 1)
  have hk : (p - 1) * (p + 1) = 2 * k := by
    rw [hp1, hm]
    dsimp [k]
    ring
  have hdiv_eq : p * (p - 1) * (p + 1) / 2 = p * k := by
    have hmul2 : p * (p - 1) * (p + 1) = (p * k) * 2 := by
      calc p * (p - 1) * (p + 1) = p * ((p - 1) * (p + 1)) := by ring
        _ = p * (2 * k) := by rw [hk]
        _ = (p * k) * 2 := by ring
    rw [hmul2, Nat.mul_div_left _ (by decide)]
  rw [hdiv_eq] at hmul
  have hidx : U.index = k := Nat.eq_of_mul_eq_mul_left hp_prime.out.pos hmul
  rw [hidx] at hdvd
  have hpdvd1 : p ∣ (p - 1) * (p + 1) := hk ▸ dvd_mul_of_dvd_right hdvd 2
  rcases hp_prime.out.dvd_mul.mp hpdvd1 with hp1 | hp1
  · have hle := Nat.le_of_dvd (by omega) hp1
    omega
  · have h1 : p ∣ (p + 1) - p := Nat.dvd_sub hp1 (dvd_refl p)
    rw [Nat.add_sub_cancel_left] at h1
    exact hp_prime.out.not_dvd_one h1

private noncomputable def sylowIwasawaProjInf (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    Sylow p (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)) :=
  (IsPGroup.of_card ((natCard_iwasawaT_projInf p).trans (pow_one p).symm)).toSylow
    (sylowIwasawaProjInf_not_dvd_index p hp)

private lemma coe_sylowIwasawaProjInf (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    ((sylowIwasawaProjInf p hp :
      Sylow p (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p))) :
      Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p))) =
      PSL.iwasawaT (projInf p) :=
  IsPGroup.toSylow_coe _ _

/-- **Dickson's Sylow-$p$ Overgroup Lemma for $\mathrm{PSL}_2(\mathbb{F}_p)$**: for any odd prime
$p > 2$, if $H \le \mathrm{PSL}_2(\mathbb{F}_p)$ is a proper subgroup (`H ≠ ⊤`) containing a
Sylow $p$-subgroup $P$ of $\mathrm{PSL}_2(\mathbb{F}_p)$, then $|H|$ divides $p(p - 1) / 2$. -/
theorem card_dvd_borel_of_sylow_le_psl2 (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    {H : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p))} (hH : H ≠ ⊤)
    (P : Sylow p (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)))
    (hPH : (P : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p))) ≤ H) :
    Nat.card H ∣ p * (p - 1) / 2 := by
  classical
  let G := Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)
  let P₀ : Sylow p G := sylowIwasawaProjInf p hp
  obtain ⟨g, hg⟩ := (Sylow.isPretransitive_of_finite (p := p) (G := G)).exists_smul_eq P P₀
  let H' : Subgroup G := MulAut.conj g • H
  have hU_le_H' : PSL.iwasawaT (projInf p) ≤ H' := by
    rw [← coe_sylowIwasawaProjInf p hp]
    change (P₀ : Subgroup G) ≤ H'
    rw [← hg, Sylow.coe_subgroup_smul]
    exact Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hPH
  have hH'_ne_top : H' ≠ ⊤ := by
    intro htop
    apply hH
    have hinv : (MulAut.conj g)⁻¹ • H' = H := inv_smul_smul (MulAut.conj g) H
    rw [htop] at hinv
    have htop' : (MulAut.conj g)⁻¹ • (⊤ : Subgroup G) = ⊤ :=
      Subgroup.map_top_of_surjective _ (MulAut.conj g).symm.surjective
    exact hinv.symm.trans htop'
  have hH'_le_stab : H' ≤ MulAction.stabilizer G (projInf p) := by
    intro h hh
    by_contra hnot
    have hne : h • projInf p ≠ projInf p := hnot
    have hconj_le : PSL.iwasawaT (h • projInf p) ≤ H' := by
      have hconj : PSL.iwasawaT (h • projInf p) = MulAut.conj h • PSL.iwasawaT (projInf p) := by
        change (PSL2.Iwasawa (F := ZMod p)).T (h • projInf p) =
          MulAut.conj h • (PSL2.Iwasawa (F := ZMod p)).T (projInf p)
        exact (PSL2.Iwasawa (F := ZMod p)).is_conj h (projInf p)
      rw [hconj]
      exact Subgroup.conj_smul_le_of_le hU_le_H' ⟨h, hh⟩
    have htop_le : (⊤ : Subgroup G) ≤ H' := by
      rw [← iwasawaT_sup_eq_top_of_ne p hne.symm]
      exact sup_le hU_le_H' hconj_le
    exact hH'_ne_top (top_unique htop_le)
  have hdvd_stab : Nat.card H' ∣ Nat.card (MulAction.stabilizer G (projInf p)) :=
    Subgroup.card_dvd_of_le hH'_le_stab
  have hcard_eq : Nat.card H = Nat.card H' := by
    let e : H ≃ H' :=
      (Subgroup.equivMapOfInjective H (MulAut.conj g).toMonoidHom
        (MulAut.conj g).injective).toEquiv
    exact Nat.card_congr e
  rw [hcard_eq]
  exact hdvd_stab.trans (by rw [natCard_stabilizer_psl2_zmod_prime p hp])

end Papers.arxiv_2607_15010
