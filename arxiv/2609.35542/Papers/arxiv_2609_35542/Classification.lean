module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Damele, "Classification of finite
   left-simple skew braces", arXiv:2609.35542, https://arxiv.org/abs/2609.35542. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.FieldTheory.Galois.HopfGalois.SkewBraceBridge
public import Papers.arxiv_2609_35542.Preliminaries

import PaperLib.GroupTheory.Finite.PCriterion
import PaperLib.GroupTheory.Finite.UpperPSeries
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Sylow

/-!
# Classification of Finite Left-Simple Skew Braces and Corollaries

This module formalizes Section 3 and Theorem A of Marco Damele, *Classification of finite
left-simple skew braces* (`arXiv:2609.35542`), completely inside `Papers.arxiv_2609_35542`:

1. **Exclusion of proper direct powers (`prop:no-power`)**:
   `not_isLeftSimple_of_multiplicative_mulEquiv_finPi` rules out finite left-simple skew braces
   whose additive group is a direct power $S^n$ ($n \ge 2$) of a finite non-abelian simple group
   $S$, following the five-step proof via `M := conj⁻¹(Im ρ)`, coordinate projection uniformity,
   index equality `[(A, +) : M] = |Im λ| ∣ |Out(S)|^n n!`, `p`-adic valuation bounds with
   Holt–Tracey / Scott / Fawcett estimates, and Burnside's normal `2`-complement theorem.
2. **Prime-power abelian and single non-abelian simple cases (Tsang)**:
   - `exists_skewLeftBraceEquiv_trivial_zmod_of_isLeftSimple_of_prime_power` proves directly under
     standard Lean axioms (using `SkewLeftBrace.lambdaFixedAddCenterSubbrace_ne_bot_of_isPGroup`)
     that any finite left-simple skew brace with additive group `(Z/pZ)^n` is isomorphic to
     `TrivialSkewLeftBrace (ZMod p)`.
   - `isAlmostTrivial_of_isLeftSimple_of_isNonabelianSimple` proves via Tsang's canonical left
     ideals $J_1, J_2$, Rowley's fixed-point-free automorphism theorem, and Holt–Tracey's index
     bound that any finite left-simple skew brace with non-abelian simple additive group is almost
     trivial.
3. **Main classification theorem (`Theorem A`)**:
   `classification_leftSimple_skewLeftBrace` and
   `isLeftSimple_iff_exists_equiv_trivial_zmod_or_almostTrivial` classify all finite left-simple
   skew left braces as either `Triv(Z/pZ)` ($p$ prime) or `aTriv(S)` ($S$ finite non-abelian
   simple), mutually exclusively.
4. **Corollaries and witnesses (`cor:subbracefree`, `cor:HG`)**:
   `exists_skewLeftBraceEquiv_trivial_zmod_of_subbraceFree` recovers the Ballester-Bolinches et al.
   classification of subbrace-free finite skew braces, and
   `isMinimalFieldHopfGalois_iff_classical_zmod_xor_canonicalNonclassical_simple` /
   `isMinimalFieldHopfGalois_iff` classify minimal Hopf–Galois structures on finite Galois field
   extensions via `PaperLib.FieldTheory.Galois.HopfGalois.SkewBraceBridge`, accompanied by explicit
   positive and negative non-vacuity witnesses.

## Main declarations

- `Papers.arxiv_2609_35542.not_isLeftSimple_of_multiplicative_mulEquiv_finPi`
- `Papers.arxiv_2609_35542.exists_skewLeftBraceEquiv_trivial_zmod_of_isLeftSimple_of_prime_power`
- `Papers.arxiv_2609_35542.isAlmostTrivial_of_isLeftSimple_of_isNonabelianSimple`
- `Papers.arxiv_2609_35542.classification_leftSimple_skewLeftBrace`
- `Papers.arxiv_2609_35542.isLeftSimple_iff_exists_equiv_trivial_zmod_or_almostTrivial`
- `Papers.arxiv_2609_35542.exists_skewLeftBraceEquiv_trivial_zmod_of_subbraceFree`
- `Papers.arxiv_2609_35542.`
  `isMinimalFieldHopfGalois_iff_classical_zmod_xor_canonicalNonclassical_simple`
- `Papers.arxiv_2609_35542.isMinimalFieldHopfGalois_iff`
- `Papers.arxiv_2609_35542.isMinimalFieldHopfGalois_canonicalNonclassical_of_isNonabelianSimple`
- Concrete positive/negative witnesses: `witness_isLeftSimple_trivialZModFive`,
  `witness_isLeftSimple_almostTrivialAlternatingFive`,
  `witness_not_isLeftSimple_trivialProdAlternatingFive`,
  `witness_isMinimalFieldHopfGalois_real_complex`.

## Source correspondence

- Proposition 3.1 (`\label{prop:no-power}`, `mainA.tex`, lines 271–409):
  `not_isLeftSimple_of_multiplicative_mulEquiv_finPi`.
- Theorem A (`Theorem~A`, `mainA.tex`, lines 86–92 and 411–416):
  `exists_skewLeftBraceEquiv_trivial_zmod_of_isLeftSimple_of_prime_power`,
  `isAlmostTrivial_of_isLeftSimple_of_isNonabelianSimple`,
  `classification_leftSimple_skewLeftBrace`,
  `isLeftSimple_iff_exists_equiv_trivial_zmod_or_almostTrivial`.
- Corollary 3.2 (`\label{cor:subbracefree}`, `mainA.tex`, lines 420–426):
  `exists_skewLeftBraceEquiv_trivial_zmod_of_subbraceFree`.
- Corollary 3.3 (`\label{cor:HG}`, `mainA.tex`, lines 430–440):
  `isMinimalFieldHopfGalois_iff_classical_zmod_xor_canonicalNonclassical_simple`,
  `isMinimalFieldHopfGalois_iff`,
  `isMinimalFieldHopfGalois_canonicalNonclassical_of_isNonabelianSimple`,
  `witness_isMinimalFieldHopfGalois_real_complex`.

## Formalization notes

None beyond the proof-step inequality note on Lemma 2.2 (`mainA.tex`, line 209) documented in
`Papers/arxiv_2609_35542/Preliminaries.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2609_35542

open PaperLib
open scoped AlmostTrivialSkewLeftBrace

/-! ### 1. Exclusion of Direct Powers of Non-Abelian Simple Groups (Proposition 3.1) -/

section NoProperDirectPower

private lemma noPower_step1_map_eq {S : Type*} [Group S] {n : ℕ}
    (K : Subgroup (MulAut (Fin n → S))) :
    let M : Subgroup (Fin n → S) := K.comap (MulAut.conj (G := Fin n → S))
    ∀ k ∈ K, M.map k.toMonoidHom = M := by
  intro M k hk
  ext y
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change MulAut.conj (k x) ∈ K
    rw [← MulAut.mul_conj_mul_inv k x]
    exact K.mul_mem (K.mul_mem hk hx) (K.inv_mem hk)
  · intro hy
    refine ⟨k⁻¹ y, ?_, k.apply_symm_apply y⟩
    change MulAut.conj (k⁻¹ y) ∈ K
    rw [← MulAut.mul_conj_mul_inv k⁻¹ y]
    exact K.mul_mem (K.mul_mem (K.inv_mem hk) hy) (K.inv_mem (K.inv_mem hk))

private lemma noPower_step2_proj_equiv {S : Type*} [Group S] [Group.IsNonabelianSimple S] {n : ℕ}
    (K : Subgroup (MulAut (Fin n → S)))
    (hTrans : MulAction.IsPretransitive (K.map (MulAut.coordPermHom (T := S) (k := n))) (Fin n))
    (M : Subgroup (Fin n → S)) (hM : ∀ k ∈ K, M.map k.toMonoidHom = M) (i j : Fin n) :
    Nonempty ((M.map (Pi.evalMonoidHom (fun _ : Fin n ↦ S) i)) ≃*
      (M.map (Pi.evalMonoidHom (fun _ : Fin n ↦ S) j))) := by
  obtain ⟨⟨σ, hσ⟩, hσij⟩ := hTrans.exists_smul_eq i j
  rw [Subgroup.mem_map] at hσ
  rcases hσ with ⟨k, hkK, rfl⟩
  have hperm : MulAut.coordPermHom k i = j := hσij
  let α : MulAut S := MulAut.coordAut k i
  have hEq : (M.map (Pi.evalMonoidHom (fun _ : Fin n ↦ S) i)).map α.toMonoidHom =
      M.map (Pi.evalMonoidHom (fun _ : Fin n ↦ S) j) := by
    ext y
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, Pi.evalMonoidHom_apply]
    constructor
    · rintro ⟨_, ⟨m, hmM, rfl⟩, rfl⟩
      refine ⟨k m, ?_, ?_⟩
      · rw [← hM k hkK]
        exact ⟨m, hmM, rfl⟩
      · rw [← hperm, MulAut.apply_coordPermHom]
    · rintro ⟨m, hmM, rfl⟩
      have hkm : k⁻¹ m ∈ M := by
        rw [← hM k⁻¹ (K.inv_mem hkK)]
        exact ⟨m, hmM, rfl⟩
      refine ⟨(k⁻¹ m) i, ⟨k⁻¹ m, hkm, rfl⟩, ?_⟩
      rw [← MulAut.apply_coordPermHom k (k⁻¹ m) i, hperm]
      change (k * k⁻¹) m j = m j
      rw [mul_inv_cancel, MulAut.one_apply]
  exact ⟨(α.subgroupMap _).trans (MulEquiv.subgroupCongr hEq)⟩

private lemma noPower_step3_index_eq_and_dvd {S : Type*} [Group S] [Finite S]
    [Group.IsNonabelianSimple S] {n : ℕ}
    (H K : Subgroup (MulAut (Fin n → S)))
    (hInf : H ⊓ MulAut.innerAut (Fin n → S) = ⊥)
    (hSup : H ⊔ MulAut.innerAut (Fin n → S) = K ⊔ MulAut.innerAut (Fin n → S))
    (hCardK : Nat.card K = Nat.card S ^ n) :
    let M : Subgroup (Fin n → S) := K.comap (MulAut.conj (G := Fin n → S))
    M.index = Nat.card H ∧ M.index ∣ Nat.card (MulAut.OutAut S) ^ n * n.factorial := by
  intro M
  let G := Fin n → S
  let I : Subgroup (MulAut G) := MulAut.innerAut G
  have hI_norm : I.Normal := inferInstance
  let φ : G ≃* I :=
    QuotientGroup.quotientBot.symm.trans <|
      (QuotientGroup.quotientMulEquivOfEq (by rw [Subgroup.center_finPi_eq_bot])).trans
        (MulAut.quotientCenterMulEquivInnerAut G)
  have hφ_apply : ∀ g : G, (φ g : MulAut G) = MulAut.conj g := fun _ ↦ rfl
  let eMI : M ≃ I.subgroupOf K :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨⟨MulAut.conj x, hx⟩, ⟨x, rfl⟩⟩
      invFun := fun ⟨⟨α, hαK⟩, hαI⟩ ↦ ⟨φ.symm ⟨α, hαI⟩, by
        change MulAut.conj (φ.symm ⟨α, hαI⟩) ∈ K
        rw [← hφ_apply, φ.apply_symm_apply]
        exact hαK⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext <| φ.injective <| Subtype.ext <| by
        rw [φ.apply_symm_apply]
        exact (hφ_apply x).symm
      right_inv := fun ⟨⟨α, _⟩, hαI⟩ ↦ Subtype.ext <| Subtype.ext <| by
        change MulAut.conj (φ.symm ⟨α, hαI⟩) = α
        rw [← hφ_apply, φ.apply_symm_apply] }
  have hcardM : Nat.card M = Nat.card ↥(I.subgroupOf K) := Nat.card_congr eMI
  have hsubH : I.subgroupOf H = ⊥ := by
    rw [eq_bot_iff]
    intro ⟨α, hαH⟩ hαI
    rw [Subgroup.mem_bot]
    exact Subtype.ext (Subgroup.mem_bot.mp (hInf ▸ Subgroup.mem_inf.mpr ⟨hαH, hαI⟩))
  have hqH : Nat.card (↥(H ⊔ I) ⧸ I.subgroupOf (H ⊔ I)) = Nat.card H := by
    let e₁ := QuotientGroup.quotientInfEquivProdNormalQuotient H I
    let e₂ : H ⧸ I.subgroupOf H ≃* H :=
      (QuotientGroup.quotientMulEquivOfEq hsubH).trans QuotientGroup.quotientBot
    rw [← Nat.card_congr e₁.toEquiv, Nat.card_congr e₂.toEquiv]
  have hqK : Nat.card (K ⧸ I.subgroupOf K) = Nat.card H := by
    let e₁ := QuotientGroup.quotientInfEquivProdNormalQuotient K I
    rw [Nat.card_congr e₁.toEquiv, ← hSup, hqH]
  have hLagK : Nat.card ↥(I.subgroupOf K) * Nat.card H = Nat.card K := by
    have hL := (I.subgroupOf K).card_mul_index
    rw [Subgroup.index_eq_card, hqK] at hL
    exact hL
  have hLagM : Nat.card ↥(I.subgroupOf K) * M.index = Nat.card K := by
    have hL := M.card_mul_index
    have hG : Nat.card G = Nat.card S ^ n := by rw [Nat.card_pi]; simp [Finset.prod_const]
    rw [hcardM, hG, ← hCardK] at hL
    exact hL
  have hIdx : M.index = Nat.card H :=
    Nat.eq_of_mul_eq_mul_left Nat.card_pos (hLagM.trans hLagK.symm)
  refine ⟨hIdx, ?_⟩
  have hinj : Function.Injective ((MulAut.outAutMk G).comp H.subtype) := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro ⟨α, hαH⟩ hker
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
      ← MonoidHom.mem_ker (f := MulAut.outAutMk G), MulAut.ker_outAutMk] at hker
    rw [Subgroup.mem_bot]
    exact Subtype.ext (Subgroup.mem_bot.mp (hInf ▸ Subgroup.mem_inf.mpr ⟨hαH, hker⟩))
  have hdvdOut : Nat.card H ∣ Nat.card (MulAut.OutAut G) := by
    have hcardMap : Nat.card H = Nat.card (H.map (MulAut.outAutMk G)) := by
      let eH : H ≃ H.map (MulAut.outAutMk G) :=
        Equiv.ofBijective (fun x ↦ ⟨MulAut.outAutMk G x.1, x.1, x.2, rfl⟩)
          ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
            fun ⟨_, x, hx, hy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩
      exact Nat.card_congr eH
    rw [hcardMap]
    exact Subgroup.card_subgroup_dvd_card (H.map (MulAut.outAutMk G))
  rw [MulAut.natCard_outAut_finPi S n] at hdvdOut
  exact hIdx ▸ hdvdOut

private lemma noPower_step4_proper_proj {S : Type*} [Group S] [Finite S]
    [Group.IsNonabelianSimple S] {n : ℕ} (hn : 1 ≤ n)
    (M : Subgroup (Fin n → S))
    (hCardProj : ∀ i j : Fin n,
      Nat.card (M.map (Pi.evalMonoidHom (fun _ : Fin n ↦ S) i)) =
        Nat.card (M.map (Pi.evalMonoidHom (fun _ : Fin n ↦ S) j)))
    (hDvd : M.index ∣ Nat.card (MulAut.OutAut S) ^ n * n.factorial)
    (hProper : ∃ i₀ : Fin n, M.map (Pi.evalMonoidHom (fun _ : Fin n ↦ S) i₀) < ⊤) :
    False := by
  obtain ⟨i₀, hi₀⟩ := hProper
  let Mproj : Fin n → Subgroup S := fun i ↦ M.map (Pi.evalMonoidHom (fun _ : Fin n ↦ S) i)
  let d : ℕ := (Mproj i₀).index
  let q : ℕ := Nat.card (MulAut.OutAut S)
  let P := Subgroup.pi Set.univ Mproj
  have hM_le : M ≤ P := fun m hm i _ ↦ ⟨m, hm, rfl⟩
  let eP : P ≃ ∀ i : Fin n, Mproj i :=
    { toFun := fun ⟨f, hf⟩ i ↦ ⟨f i, hf i trivial⟩
      invFun := fun g ↦ ⟨fun i ↦ (g i).1, fun i _ ↦ (g i).2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hCardP : Nat.card P = Nat.card (Mproj i₀) ^ n := by
    rw [Nat.card_congr eP, Nat.card_pi]
    have hprod : (∏ i : Fin n, Nat.card (Mproj i)) = ∏ _ : Fin n, Nat.card (Mproj i₀) :=
      Finset.prod_congr rfl fun i _ ↦ hCardProj i i₀
    rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hIdxP : P.index = d ^ n := by
    have h1 := P.card_mul_index
    have h2 : Nat.card (Mproj i₀) * d = Nat.card S := (Mproj i₀).card_mul_index
    have h3 : Nat.card (Fin n → S) = Nat.card S ^ n := by rw [Nat.card_pi]; simp
    rw [hCardP, h3, ← h2, mul_pow] at h1
    exact Nat.eq_of_mul_eq_mul_left (pow_pos Nat.card_pos n) h1
  have hd_dvd : d ^ n ∣ q ^ n * n.factorial :=
    hIdxP ▸ (Subgroup.index_dvd_of_le hM_le).trans hDvd
  have hd_pos : 0 < d := Subgroup.index_pos
  have hq_pos : 0 < q := Nat.card_pos
  have hfac_le : d.factorization ≤ q.factorization := fun p ↦ by
    by_cases hp : p.Prime
    · have hpFact : Fact p.Prime := ⟨hp⟩
      have hv_lhs : padicValNat p (d ^ n) = n * padicValNat p d := padicValNat_pow hp
      have hv_rhs : padicValNat p (q ^ n * n.factorial) =
          n * padicValNat p q + padicValNat p n.factorial := by
        rw [padicValNat_mul hp (pow_ne_zero n hq_pos.ne') (Nat.factorial_ne_zero n),
          padicValNat_pow hp]
      have hv_dvd : padicValNat p (d ^ n) ≤ padicValNat p (q ^ n * n.factorial) := by
        have hfac_dvd := (Nat.factorization_le_iff_dvd (pow_ne_zero n hd_pos.ne')
          (Nat.mul_ne_zero (pow_ne_zero n hq_pos.ne') (Nat.factorial_ne_zero n))).mpr hd_dvd p
        rwa [Nat.factorization_def _ hp, Nat.factorization_def _ hp,
          ← Nat.padicValNat_def, ← Nat.padicValNat_def] at hfac_dvd
      rw [hv_lhs, hv_rhs] at hv_dvd
      have hvp_lt := padicValNat_factorial_lt (n := n) hp hn
      by_contra hgt
      rw [Nat.factorization_def d hp, Nat.factorization_def q hp,
        ← Nat.padicValNat_def, ← Nat.padicValNat_def] at hgt
      have h1 : padicValNat p q + 1 ≤ padicValNat p d := by omega
      have h2 : n * padicValNat p q + n ≤ n * padicValNat p d := by
        calc n * padicValNat p q + n = n * (padicValNat p q + 1) := by ring
          _ ≤ n * padicValNat p d := Nat.mul_le_mul_left n h1
      omega
    · rw [Nat.factorization_eq_zero_of_not_prime d hp]
      exact Nat.zero_le _
  have hd_dvd_q : d ∣ q :=
    (Nat.factorization_le_iff_dvd hd_pos.ne' hq_pos.ne').mp hfac_le
  have hlt : q < d := Group.card_outAut_lt_index_of_lt_top hi₀
  exact Nat.not_lt_of_ge (Nat.le_of_dvd hq_pos hd_dvd_q) hlt

private lemma noPower_step5_surj_proj {S : Type*} [Group S]
    [Finite S] [hS : Group.IsNonabelianSimple S] {n : ℕ} (hn : 2 ≤ n)
    (H K : Subgroup (MulAut (Fin n → S))) (M : Subgroup (Fin n → S))
    (hM_stab : ∀ k ∈ K, M.map k.toMonoidHom = M) (hCardM : M.index = Nat.card H)
    (hDvd : M.index ∣ Nat.card (MulAut.OutAut S) ^ n * n.factorial)
    (hPermEq : H.map (MulAut.coordPermHom (T := S) (k := n)) =
      K.map (MulAut.coordPermHom (T := S) (k := n)))
    (hPermTrans : MulAction.IsPretransitive
      (K.map (MulAut.coordPermHom (T := S) (k := n))) (Fin n))
    (hSurj : ∀ i : Fin n, Function.Surjective (fun m : M ↦ m.1 i)) : False := by
  obtain ⟨r, Ω, D, eL, hΩ_ne, hΩ_disj, hΩ_biUnion, hD⟩ :=
    scott_subdirect_diagonal_decomposition M hSurj
  have hNtS : Nontrivial S := hS.toIsSimpleGroup.toNontrivial
  have hr_pos : 0 < r := by
    by_contra hr0
    have h0 : (⟨0, by omega⟩ : Fin n) ∈ Finset.univ.biUnion Ω := by
      rw [hΩ_biUnion]; exact Finset.mem_univ _
    rw [Finset.mem_biUnion] at h0
    rcases h0 with ⟨j, _, _⟩
    have hj : r = 0 := by omega
    exact Fin.elim0 (hj ▸ j)
  have hcard_blocks : ∀ a b : Fin r, (Ω a).card = (Ω b).card := fun a b ↦ by
    obtain ⟨ia, hia⟩ := hΩ_ne a
    obtain ⟨ib, hib⟩ := hΩ_ne b
    obtain ⟨⟨σ, hσ⟩, hσab⟩ := hPermTrans.exists_smul_eq ia ib
    rw [Subgroup.mem_map] at hσ
    rcases hσ with ⟨k, hkK, rfl⟩
    have hσab' : MulAut.coordPermHom k ia = ib := hσab
    obtain ⟨l, _, hIm⟩ := exists_scott_factor_eq_of_map_eq_self eL (fun j ↦ (hD j).1)
      (fun j ↦ (hD j).2.1) (fun j ↦ (hD j).2.2) k (hM_stab k hkK) a
    have hib_l : ib ∈ Ω l := by rw [← hIm]; exact Finset.mem_image.mpr ⟨ia, hia, hσab'⟩
    have hlb : l = b := by
      by_contra hne
      exact Finset.disjoint_left.mp (hΩ_disj hne) hib_l hib
    subst hlb
    rw [← hIm, Finset.card_image_of_injective _ (MulAut.coordPermHom k).injective]
  let j₀ : Fin r := ⟨0, hr_pos⟩
  let c : ℕ := (Ω j₀).card
  have hc_pos : 0 < c := Finset.card_pos.mpr (hΩ_ne j₀)
  have hrc : r * c = n := by
    have hsum : (Finset.univ.biUnion Ω).card = ∑ j : Fin r, (Ω j).card :=
      Finset.card_biUnion fun a _ b _ hab ↦ hΩ_disj hab
    rw [hΩ_biUnion, Finset.card_univ, Fintype.card_fin] at hsum
    have hsum_const : ∑ j : Fin r, (Ω j).card = r * c := by
      have heq : ∑ j : Fin r, (Ω j).card = ∑ _ : Fin r, c :=
        Finset.sum_congr rfl fun j _ ↦ hcard_blocks j j₀
      rw [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact (hsum.trans hsum_const).symm
  have hc_ge_two : 2 ≤ c := by
    by_contra hlt
    have hc1 : c = 1 := by omega
    have hrn : r = n := by rw [hc1, mul_one] at hrc; exact hrc
    have hCardM' : Nat.card M = Nat.card S ^ n := by rw [natCard_of_mulEquiv_finPi eL, hrn]
    have hCardG : Nat.card (Fin n → S) = Nat.card S ^ n := by rw [Nat.card_pi]; simp
    have hM_idx : M.index = 1 := by
      have hLag := M.card_mul_index
      rw [hCardM', hCardG] at hLag
      exact Nat.eq_of_mul_eq_mul_left (pow_pos Nat.card_pos n) (hLag.trans (mul_one _).symm)
    have hH_bot : H = ⊥ := Subgroup.card_eq_one.mp (hCardM.symm.trans hM_idx)
    have hK_bot : K.map (MulAut.coordPermHom (T := S) (k := n)) = ⊥ := by
      rw [← hPermEq, hH_bot, Subgroup.map_bot]
    obtain ⟨⟨σ, hσ⟩, hσ01⟩ := hPermTrans.exists_smul_eq (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩
    rw [hK_bot, Subgroup.mem_bot] at hσ
    have h01 : (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ :=
      (congrArg (fun τ : Equiv.Perm (Fin n) ↦ τ ⟨0, by omega⟩) hσ).symm.trans hσ01
    exact Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 1) h01
  have hr_le : r ≤ n := by nlinarith
  have hn_le_sub : n ≤ 2 * (n - r) := by
    have h2r : 2 * r ≤ n := by nlinarith
    omega
  have hCardM' : Nat.card M = Nat.card S ^ r := natCard_of_mulEquiv_finPi eL
  have hM_idx : M.index = Nat.card S ^ (n - r) := by
    have hLag := M.card_mul_index
    have hCardG : Nat.card (Fin n → S) = Nat.card S ^ n := by rw [Nat.card_pi]; simp
    have hPow : Nat.card S ^ n = Nat.card S ^ r * Nat.card S ^ (n - r) := by
      rw [← pow_add, Nat.add_sub_of_le hr_le]
    rw [hCardM', hCardG, hPow] at hLag
    exact Nat.eq_of_mul_eq_mul_left (pow_pos Nat.card_pos r) hLag
  let q : ℕ := Nat.card (MulAut.OutAut S)
  have hPow_dvd : Nat.card S ^ (n - r) ∣ q ^ n * n.factorial := hM_idx ▸ hDvd
  obtain ⟨p, hp, hp_dvd, hvp_gt⟩ := Group.exists_prime_dvd_card_padicValNat_gt_three_mul_outAut S
  have hpFact : Fact p.Prime := ⟨hp⟩
  let a : ℕ := padicValNat p (Nat.card S)
  let b : ℕ := padicValNat p q
  have hq_pos : 0 < q := Nat.card_pos
  have hS_pos : 0 < Nat.card S := Nat.card_pos
  have hv_dvd : (n - r) * a ≤ n * b + padicValNat p n.factorial := by
    have h1 := (Nat.factorization_le_iff_dvd (pow_ne_zero (n - r) hS_pos.ne')
      (Nat.mul_ne_zero (pow_ne_zero n hq_pos.ne') (Nat.factorial_ne_zero n))).mpr hPow_dvd p
    rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp,
      ← Nat.padicValNat_def, ← Nat.padicValNat_def] at h1
    rwa [padicValNat_pow hp, padicValNat_mul hp (pow_ne_zero n hq_pos.ne')
      (Nat.factorial_ne_zero n), padicValNat_pow hp] at h1
  have hna_le : n * a ≤ 2 * (n * b) + 2 * padicValNat p n.factorial := by
    have hmul : n * a ≤ 2 * ((n - r) * a) := by
      calc n * a ≤ (2 * (n - r)) * a := Nat.mul_le_mul_right a hn_le_sub
        _ = 2 * ((n - r) * a) := mul_assoc 2 (n - r) a
    omega
  by_cases hb : b = 0
  · rw [hb, mul_zero, mul_zero, zero_add] at hna_le
    have ha_pos : 1 ≤ a := by omega
    by_cases hp2 : p = 2
    · subst hp2
      have ha2 : 2 ≤ a := by
        by_contra hlt2
        have ha1 : a = 1 := by omega
        obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 S))
        have hCardP : Nat.card P = 2 := by
          rw [Sylow.card_eq_multiplicity, Nat.factorization_def (Nat.card S) Nat.prime_two,
            ← Nat.padicValNat_def]
          change 2 ^ a = 2
          rw [ha1, pow_one]
        have hP_prime : Fact (Nat.card P).Prime := ⟨by rw [hCardP]; exact Nat.prime_two⟩
        have hP_cyc : IsCyclic P := isCyclic_of_prime_card (α := P) rfl
        have h2Nil : Group.IsPNilpotent 2 S := Group.isPNilpotent_two_of_isCyclic_sylow ⟨P, hP_cyc⟩
        obtain ⟨N, hN_norm, _, hN_comp⟩ :=
          (Group.isPNilpotent_iff_exists_normal_isComplement'_sylow Nat.prime_two).mp h2Nil
        rcases hS.toIsSimpleGroup.eq_bot_or_eq_top_of_normal N with hbot | htop
        · have hP_top : (P : Subgroup S) = ⊤ := by
            have hsup := (hN_comp P).sup_eq_top
            rwa [hbot, bot_sup_eq] at hsup
          let ePS : P ≃* S := (MulEquiv.subgroupCongr hP_top).trans Subgroup.topEquiv
          have hS_cyc : IsCyclic S := isCyclic_of_surjective ePS ePS.surjective
          exact hS.not_isMulCommutative IsCyclic.isMulCommutative
        · have hP_bot : (P : Subgroup S) = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
            have heq : ((⟨x, htop ▸ Subgroup.mem_top x⟩, (1 : P)) : N × P) = (1, ⟨x, hx⟩) :=
              (hN_comp P).1 (by simp)
            exact Subgroup.mem_bot.mpr (congrArg (fun p : N × P ↦ (p.2 : S)) heq).symm
          have hP1 : Nat.card P = 1 := by rw [Subgroup.card_eq_one]; exact hP_bot
          omega
      have hn2 : 2 * n ≤ n * a := by
        calc 2 * n = n * 2 := mul_comm 2 n
          _ ≤ n * a := Nat.mul_le_mul_left n ha2
      have hlt := padicValNat_factorial_lt (n := n) Nat.prime_two (by omega)
      omega
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hlt_real := padicValNat_factorial_lt_div (n := n) hp (by omega)
      have hp_sub : (2 : ℝ) ≤ (p : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
        linarith
      have hdiv_le : (n : ℝ) / ((p : ℝ) - 1) ≤ (n : ℝ) / 2 :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by norm_num) hp_sub
      have hvp_lt_real : (2 : ℝ) * (padicValNat p n.factorial : ℝ) < (n : ℝ) := by linarith
      have hn_le_2vp : n ≤ 2 * padicValNat p n.factorial := by
        have : n ≤ n * a := Nat.le_mul_of_pos_right n ha_pos
        omega
      have hn_real : (n : ℝ) ≤ 2 * (padicValNat p n.factorial : ℝ) := by exact_mod_cast hn_le_2vp
      linarith
  · have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb
    have h3b : 3 * b < a := hvp_gt
    have h2b2 : 2 * b + 2 ≤ a := by omega
    have hmul : 2 * (n * b) + 2 * n ≤ n * a := by
      calc 2 * (n * b) + 2 * n = n * (2 * b + 2) := by ring
        _ ≤ n * a := Nat.mul_le_mul_left n h2b2
    have hn_le_vp : n ≤ padicValNat p n.factorial := by omega
    exact absurd hn_le_vp (not_le_of_gt (padicValNat_factorial_lt (n := n) hp (by omega)))

/-- There is no finite left-simple skew left brace $A$ whose additive group `Multiplicative A` is
isomorphic to a proper direct power $S^n$ ($n \ge 2$) of a finite non-abelian simple group $S$. -/
theorem not_isLeftSimple_of_multiplicative_mulEquiv_finPi {A S : Type*} [SkewLeftBrace A]
    [Finite A] [Group S] [Finite S] [Group.IsNonabelianSimple S] {n : ℕ} (hn : 2 ≤ n)
    (e : Multiplicative A ≃* (Fin n → S)) : ¬ IsLeftSimple A := by
  intro hA
  obtain ⟨hInf, ⟨_, _, hA_card, _⟩, ⟨hSup, _⟩, ⟨hPermEq, hPermTrans⟩⟩ := tsang_setup hn hA e
  let H : Subgroup (MulAut (Fin n → S)) := (lambdaMulAutHom e).range
  let K : Subgroup (MulAut (Fin n → S)) := (rhoMulAutHom e).range
  let M : Subgroup (Fin n → S) := K.comap (MulAut.conj (G := Fin n → S))
  have hM_stab : ∀ k ∈ K, M.map k.toMonoidHom = M := noPower_step1_map_eq K
  have hCardK : Nat.card K = Nat.card S ^ n := by
    have hK := (rhoMulAutHom_injective_and_card_eq hn hA e).2.1
    rw [hK, hA_card]
  obtain ⟨hIdx, hDvd⟩ := noPower_step3_index_eq_and_dvd H K hInf hSup hCardK
  have hProjEqv : ∀ i j : Fin n,
      Nonempty ((M.map (Pi.evalMonoidHom (fun _ : Fin n ↦ S) i)) ≃*
        (M.map (Pi.evalMonoidHom (fun _ : Fin n ↦ S) j))) :=
    noPower_step2_proj_equiv K hPermTrans M hM_stab
  have hCardProj : ∀ i j : Fin n,
      Nat.card (M.map (Pi.evalMonoidHom (fun _ : Fin n ↦ S) i)) =
        Nat.card (M.map (Pi.evalMonoidHom (fun _ : Fin n ↦ S) j)) :=
    fun i j ↦ Nat.card_congr (hProjEqv i j).some.toEquiv
  let i₀ : Fin n := ⟨0, by omega⟩
  by_cases hTop : M.map (Pi.evalMonoidHom (fun _ : Fin n ↦ S) i₀) = ⊤
  · have hAllTop : ∀ i : Fin n, M.map (Pi.evalMonoidHom (fun _ : Fin n ↦ S) i) = ⊤ := fun i ↦ by
      refine Subgroup.eq_top_of_card_eq _ ?_
      rw [hCardProj i i₀, hTop, Subgroup.card_top]
    have hSurj : ∀ i : Fin n, Function.Surjective (fun m : M ↦ m.1 i) := fun i s ↦ by
      have hs : s ∈ M.map (Pi.evalMonoidHom (fun _ : Fin n ↦ S) i) := by
        rw [hAllTop i]; exact Subgroup.mem_top s
      obtain ⟨m, hm, hms⟩ := hs
      exact ⟨⟨m, hm⟩, hms⟩
    exact noPower_step5_surj_proj hn H K M hM_stab hIdx hDvd hPermEq hPermTrans hSurj
  · exact noPower_step4_proper_proj (by omega) M hCardProj hDvd
      ⟨i₀, lt_top_iff_ne_top.mpr hTop⟩

end NoProperDirectPower

/-! ### 2. Abelian Prime-Power Case and Single Non-Abelian Simple Case (Tsang) -/

section TsangClassificationCases

/-- If $A$ is a finite left-simple skew left brace whose additive group `Multiplicative A` is an
elementary abelian $p$-group $(\mathbb{Z}/p\mathbb{Z})^n$, then $A$ is isomorphic as a skew left
brace to `TrivialSkewLeftBrace (ZMod p)`. -/
theorem exists_skewLeftBraceEquiv_trivial_zmod_of_isLeftSimple_of_prime_power
    {A : Type*} [SkewLeftBrace A] [Finite A] (hA : IsLeftSimple A) {p n : ℕ} (hp : p.Prime)
    (e : Multiplicative A ≃* (Fin n → Multiplicative (ZMod p))) :
    Nonempty (SkewLeftBraceEquiv A (TrivialSkewLeftBrace (ZMod p))) := by
  have hNtA : Nontrivial A := hA.nontrivial
  have hpFact : Fact p.Prime := ⟨hp⟩
  have hcardA : Nat.card A = p ^ n := by
    rw [Nat.card_congr Multiplicative.ofAdd, Nat.card_congr e.toEquiv, Nat.card_pi,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hMul : IsPGroup p A := IsPGroup.of_card hcardA
  have hAdd : IsPGroup p (Multiplicative A) :=
    IsPGroup.of_card ((Nat.card_congr Multiplicative.toAdd).trans hcardA)
  let Z := SkewLeftBrace.lambdaFixedAddCenterSubbrace A
  have hZ_ideal : Z.IsLeftIdeal := fun a z hz ↦ by
    rw [(SkewLeftBrace.mem_lambdaFixedAddCenterSubbrace.mp hz).2 a]
    exact hz
  have hZ_ne : Z ≠ ⊥ := SkewLeftBrace.lambdaFixedAddCenterSubbrace_ne_bot_of_isPGroup hp hMul hAdd
  have hZ_top : Z = ⊤ := (hA.eq_bot_or_eq_top hZ_ideal).resolve_left hZ_ne
  have hTriv : SkewLeftBrace.IsTrivial A := fun a b ↦ by
    have hb : b ∈ Z := hZ_top ▸ SkewLeftBrace.Subbrace.mem_top b
    rw [SkewLeftBrace.mul_eq_add_lambdaFun,
      (SkewLeftBrace.mem_lambdaFixedAddCenterSubbrace.mp hb).2 a]
  obtain ⟨x, hx⟩ := exists_ne (0 : A)
  have hx_mult : Multiplicative.ofAdd x ≠ 1 := fun h ↦ hx (Multiplicative.ofAdd.injective h)
  have hp_dvd_ord : p ∣ addOrderOf x := by
    rw [← orderOf_ofAdd_eq_addOrderOf]
    exact hAdd.dvd_orderOf hx_mult
  have hord_ne : addOrderOf x ≠ 0 := (addOrderOf_pos x).ne'
  let y : A := (addOrderOf x / p) • x
  have hy_ord : addOrderOf y = p := by
    rw [addOrderOf_nsmul, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hp_dvd_ord),
      Nat.div_div_self hp_dvd_ord hord_ne]
  let H : AddSubgroup A := AddSubgroup.zmultiples y
  let S : SkewLeftBrace.Subbrace A := SkewLeftBrace.Subbrace.ofAddSubgroupOfIsTrivial hTriv H
  have hS_ideal : S.IsLeftIdeal := fun a z hz ↦ by
    have hlam : SkewLeftBrace.lambdaFun a z = z := by
      rw [SkewLeftBrace.lambdaFun_apply, hTriv a z, neg_add_cancel_left]
    rwa [hlam]
  have hcardS : Nat.card S = p := by
    have heq : Nat.card S = Nat.card H := Nat.card_congr (Equiv.refl (S : Set A))
    rw [heq, Nat.card_zmultiples y, hy_ord]
  have hS_ne : S ≠ ⊥ := fun hbot ↦ by
    rw [hbot] at hcardS
    let uBot : Unique (⊥ : SkewLeftBrace.Subbrace A) :=
      ⟨⟨⟨0, SkewLeftBrace.Subbrace.mem_bot.mpr rfl⟩⟩,
        fun u ↦ Subtype.ext (SkewLeftBrace.Subbrace.mem_bot.mp u.2)⟩
    have h1 : Nat.card (⊥ : SkewLeftBrace.Subbrace A) = 1 := Nat.card_unique
    exact hp.ne_one (hcardS.symm.trans h1)
  have hS_top : S = ⊤ := (hA.eq_bot_or_eq_top hS_ideal).resolve_left hS_ne
  have hcard_p : Nat.card A = p := by
    have heqTop : Nat.card (⊤ : SkewLeftBrace.Subbrace A) = Nat.card A :=
      Nat.card_congr (Equiv.Set.univ A)
    rw [← heqTop, ← hS_top, hcardS]
  exact ⟨hcard_p ▸ SkewLeftBraceEquiv.ofIsTrivialOfPrimeCard hTriv (hcard_p ▸ hp)⟩

private lemma not_isLeftSimple_of_isTrivial_of_isNonabelianSimple {A S : Type*} [SkewLeftBrace A]
    [Group S] [hS : Group.IsNonabelianSimple S] (hTriv : SkewLeftBrace.IsTrivial A)
    (e : Multiplicative A ≃* S) : ¬ IsLeftSimple A := by
  intro hA
  have hNtS : Nontrivial S := hS.toIsSimpleGroup.toNontrivial
  obtain ⟨s, hs⟩ := exists_ne (1 : S)
  let H : Subgroup S := Subgroup.zpowers s
  have hH_ne_bot : H ≠ ⊥ := fun hbot ↦ hs (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_zpowers s))
  have hH_ne_top : H ≠ ⊤ := fun htop ↦ by
    let eH : H ≃* S := (MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv
    have : IsCyclic S := isCyclic_of_surjective eH eH.surjective
    exact hS.not_isMulCommutative IsCyclic.isMulCommutative
  let L : AddSubgroup A := AddSubgroup.toSubgroup.symm (H.comap e.toMonoidHom)
  let I : SkewLeftBrace.Subbrace A := SkewLeftBrace.Subbrace.ofAddSubgroupOfIsTrivial hTriv L
  have hI_ideal : I.IsLeftIdeal := fun a z hz ↦ by
    have hlam : SkewLeftBrace.lambdaFun a z = z := by
      rw [SkewLeftBrace.lambdaFun_apply, hTriv a z, neg_add_cancel_left]
    rwa [hlam]
  have hSubEq : AddSubgroup.toSubgroup I.toAddSubgroup = H.comap e.toMonoidHom := by
    rw [SkewLeftBrace.Subbrace.toAddSubgroup_ofAddSubgroupOfIsTrivial]
    exact AddSubgroup.toSubgroup.apply_symm_apply _
  rcases hA.eq_bot_or_eq_top hI_ideal with hbot | htop
  · have hcomap : H.comap e.toMonoidHom = ⊥ := by
      rw [← hSubEq, hbot, SkewLeftBrace.Subbrace.toAddSubgroup_bot, map_bot]
    have hmap := Subgroup.map_comap_eq_self_of_surjective (f := e.toMonoidHom) e.surjective H
    rw [hcomap, Subgroup.map_bot] at hmap
    exact hH_ne_bot hmap.symm
  · have hcomap : H.comap e.toMonoidHom = ⊤ := by
      rw [← hSubEq, htop, SkewLeftBrace.Subbrace.toAddSubgroup_top, map_top]
    have hmap := Subgroup.map_comap_eq_self_of_surjective (f := e.toMonoidHom) e.surjective H
    rw [hcomap, Subgroup.map_top_of_surjective _ e.surjective] at hmap
    exact hH_ne_top hmap.symm

/-- Any finite left-simple skew left brace $A$ whose additive group `Multiplicative A` is
non-abelian simple is almost trivial (`IsAlmostTrivial A`). -/
theorem isAlmostTrivial_of_isLeftSimple_of_isNonabelianSimple {A S : Type*} [SkewLeftBrace A]
    [Finite A] [Group S] [Finite S] [hS : Group.IsNonabelianSimple S] (hA : IsLeftSimple A)
    (e : Multiplicative A ≃* S) : IsAlmostTrivial A := by
  classical
  rcases hA.eq_bot_or_eq_top (isLeftIdeal_tsangSecondLeftIdeal A) with hJ₂_bot | hJ₂_top
  · exfalso
    have hRho_inj : Function.Injective (rhoMulAutHom e) :=
      (autMulEquiv e).injective.comp (tsangSecondLeftIdeal_eq_bot_iff.mp hJ₂_bot)
    have hCardA : Nat.card A = Nat.card S :=
      (Nat.card_congr Multiplicative.ofAdd).trans (Nat.card_congr e.toEquiv)
    let ψ : S ≃* MulAut.innerAut S :=
      QuotientGroup.quotientBot.symm.trans <|
        (QuotientGroup.quotientMulEquivOfEq
          (by rw [Group.IsNonabelianSimple.center_eq_bot])).trans
            (MulAut.quotientCenterMulEquivInnerAut S)
    have hψ_apply : ∀ s : S, (ψ s : MulAut S) = MulAut.conj s := fun _ ↦ rfl
    rcases hA.eq_bot_or_eq_top (isLeftIdeal_tsangFirstLeftIdeal A) with hJ₁_bot | hJ₁_top
    · have hInf : (lambdaMulAutHom e).range ⊓ MulAut.innerAut S = ⊥ := by
        rw [eq_bot_iff]
        rintro α ⟨⟨b, hb⟩, hα_inn⟩
        rw [← map_autMulEquiv_addConj_range e] at hα_inn
        obtain ⟨_, ⟨x, rfl⟩, hx_eq⟩ := hα_inn
        have hx_mem : x.toAdd ∈ tsangFirstLeftIdeal A :=
          mem_tsangFirstLeftIdeal.mpr ⟨b, (autMulEquiv e).injective (hb.trans hx_eq.symm)⟩
        rw [hJ₁_bot, SkewLeftBrace.Subbrace.mem_bot] at hx_mem
        have hx1 : x = 1 := Multiplicative.toAdd.injective hx_mem
        rw [← hx_eq, hx1, map_one, map_one]
        exact Subgroup.one_mem ⊥
      let K : Subgroup A := (lambdaMulAutHom e).ker
      have hkerOut : ((MulAut.outAutMk S).comp (lambdaMulAutHom e)).ker = K := by
        ext a
        simp only [MonoidHom.mem_ker, MonoidHom.comp_apply]
        rw [← MonoidHom.mem_ker (f := MulAut.outAutMk S), MulAut.ker_outAutMk]
        refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
        · have hbot : lambdaMulAutHom e a ∈ (lambdaMulAutHom e).range ⊓ MulAut.innerAut S :=
            ⟨⟨a, rfl⟩, ha⟩
          rw [hInf, Subgroup.mem_bot] at hbot
          exact hbot
        · rw [ha]; exact Subgroup.one_mem _
      have hdvdOut : K.index ∣ Nat.card (MulAut.OutAut S) := by
        have hq :=
          QuotientGroup.quotientKerEquivRange ((MulAut.outAutMk S).comp (lambdaMulAutHom e))
        have hq2 := QuotientGroup.quotientMulEquivOfEq hkerOut
        rw [Subgroup.index_eq_card, Nat.card_congr (hq2.symm.trans hq).toEquiv]
        exact Subgroup.card_subgroup_dvd_card _
      have hIdx_le : K.index ≤ Nat.card (MulAut.OutAut S) := Nat.le_of_dvd Nat.card_pos hdvdOut
      have hK_add_inv : ∀ k ∈ K, ∀ x : A, SkewLeftBrace.lambdaFun k x = x := fun k hk x ↦ by
        have hlam1 : SkewLeftBrace.lambda k = 1 :=
          (autMulEquiv e).injective ((MonoidHom.mem_ker.mp hk).trans (map_one _).symm)
        exact congrArg (fun φ : Multiplicative (AddAut A) ↦ φ.toAdd x) hlam1
      let KAdd : AddSubgroup A :=
        { carrier := K
          zero_mem' := by change (0 : A) ∈ K; rw [← SkewLeftBrace.one_eq_zero]; exact K.one_mem
          add_mem' := fun {x y} hx hy ↦ by
            have hxy : x + y = x * y := by
              rw [SkewLeftBrace.mul_eq_add_lambdaFun, hK_add_inv x hx y]
            exact hxy ▸ K.mul_mem hx hy
          neg_mem' := fun {x} hx ↦ by
            have hneg : -x = x⁻¹ := by
              have hmul : x⁻¹ * x = x⁻¹ + x := by
                rw [SkewLeftBrace.mul_eq_add_lambdaFun, hK_add_inv x⁻¹ (K.inv_mem hx) x]
              rw [inv_mul_cancel, SkewLeftBrace.one_eq_zero] at hmul
              have hsub := congrArg (· - x) hmul.symm
              rw [add_sub_cancel_right, zero_sub] at hsub
              exact hsub.symm
            exact hneg ▸ K.inv_mem hx }
      let H : Subgroup S := KAdd.toSubgroup.map e.toMonoidHom
      have hCardH : Nat.card H = Nat.card K := by
        let eKH : K ≃ H :=
          { toFun := fun ⟨x, hx⟩ ↦ ⟨e (Multiplicative.ofAdd x),
              Subgroup.mem_map.mpr ⟨Multiplicative.ofAdd x, hx, rfl⟩⟩
            invFun := fun ⟨s, hs⟩ ↦ ⟨(e.symm s).toAdd, by
              rcases Subgroup.mem_map.mp hs with ⟨y, hy, rfl⟩
              change (e.symm (e y)).toAdd ∈ K
              rw [e.symm_apply_apply]
              exact hy⟩
            left_inv := fun ⟨x, _⟩ ↦ Subtype.ext <|
              congrArg Multiplicative.toAdd (e.symm_apply_apply (Multiplicative.ofAdd x))
            right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (e.apply_symm_apply _) }
        exact (Nat.card_congr eKH).symm
      have hIdxH : H.index = K.index := by
        have h1 := H.card_mul_index
        have h2 := K.card_mul_index
        rw [hCardH, ← hCardA] at h1
        exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h1.trans h2.symm)
      have hH_ne_top : H ≠ ⊤ := fun htop ↦ by
        have hCardK : Nat.card K = Nat.card A := by
          rw [← hCardH, htop, Subgroup.card_top, hCardA]
        have hK_top : K = ⊤ := Subgroup.eq_top_of_card_eq K hCardK
        have hTriv : SkewLeftBrace.IsTrivial A :=
          SkewLeftBrace.isTrivial_iff_lambda_eq_one.mpr fun a ↦
            (autMulEquiv e).injective
              ((MonoidHom.mem_ker.mp (hK_top ▸ Subgroup.mem_top a)).trans (map_one _).symm)
        exact not_isLeftSimple_of_isTrivial_of_isNonabelianSimple hTriv e hA
      have hlt : Nat.card (MulAut.OutAut S) < H.index :=
        Group.card_outAut_lt_index_of_lt_top (lt_top_iff_ne_top.mpr hH_ne_top)
      omega
    · have hInn_le : MulAut.innerAut S ≤ (lambdaMulAutHom e).range := by
        rw [← map_autMulEquiv_addConj_range e]
        rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
        have hx : x.toAdd ∈ tsangFirstLeftIdeal A :=
          hJ₁_top ▸ SkewLeftBrace.Subbrace.mem_top x.toAdd
        obtain ⟨b, hb⟩ := mem_tsangFirstLeftIdeal.mp hx
        exact ⟨b, by change autMulEquiv e (SkewLeftBrace.lambda b) = _; rw [hb]; rfl⟩
      have hCardLamLe : Nat.card (lambdaMulAutHom e).range ≤ Nat.card (MulAut.innerAut S) := by
        rw [MulAut.natCard_innerAut_of_isNonabelianSimple S, ← hCardA]
        exact Nat.card_le_card_of_surjective _ (lambdaMulAutHom e).rangeRestrict_surjective
      have hLamEq : (lambdaMulAutHom e).range = MulAut.innerAut S :=
        (Subgroup.eq_of_le_of_card_ge hInn_le hCardLamLe).symm
      have hCardA_eq_lam : Nat.card A = Nat.card (lambdaMulAutHom e).range := by
        rw [hLamEq, MulAut.natCard_innerAut_of_isNonabelianSimple S, hCardA]
      let _ : Fintype A := Fintype.ofFinite A
      let _ : Fintype (lambdaMulAutHom e).range := Fintype.ofFinite _
      have hBijLam : Function.Bijective (lambdaMulAutHom e).rangeRestrict :=
        (Fintype.bijective_iff_surjective_and_card (lambdaMulAutHom e).rangeRestrict).mpr
          ⟨(lambdaMulAutHom e).rangeRestrict_surjective,
            by simpa only [Nat.card_eq_fintype_card] using hCardA_eq_lam⟩
      let f : A ≃* S :=
        (MulEquiv.ofBijective (lambdaMulAutHom e).rangeRestrict hBijLam).trans
          ((MulEquiv.subgroupCongr hLamEq).trans ψ.symm)
      have hf_conj : ∀ a : A, MulAut.conj (f a) = lambdaMulAutHom e a := fun a ↦ by
        change (ψ (ψ.symm ⟨lambdaMulAutHom e a, hLamEq ▸ ⟨a, rfl⟩⟩) : MulAut S) = _
        rw [ψ.apply_symm_apply]
      have hRhoLe : (rhoMulAutHom e).range ≤ MulAut.innerAut S := by
        rintro _ ⟨a, rfl⟩
        rw [rhoMulAutHom_eq_conj_mul_lambdaMulAutHom, ← hf_conj a, ← map_mul]
        exact ⟨e (Multiplicative.ofAdd a) * f a, rfl⟩
      have hCardRho : Nat.card (rhoMulAutHom e).range = Nat.card (MulAut.innerAut S) := by
        rw [MulAut.natCard_innerAut_of_isNonabelianSimple S, ← hCardA]
        exact (Nat.card_congr (Equiv.ofBijective (rhoMulAutHom e).rangeRestrict
          ⟨fun _ _ h ↦ hRho_inj (congrArg Subtype.val h),
            (rhoMulAutHom e).rangeRestrict_surjective⟩)).symm
      have hRhoEq : (rhoMulAutHom e).range = MulAut.innerAut S :=
        Subgroup.eq_of_le_of_card_ge hRhoLe hCardRho.ge
      have hBijRho : Function.Bijective (rhoMulAutHom e).rangeRestrict :=
        ⟨fun _ _ h ↦ hRho_inj (congrArg Subtype.val h), (rhoMulAutHom e).rangeRestrict_surjective⟩
      let g : A ≃* S :=
        (MulEquiv.ofBijective (rhoMulAutHom e).rangeRestrict hBijRho).trans
          ((MulEquiv.subgroupCongr hRhoEq).trans ψ.symm)
      have hg_conj : ∀ a : A, MulAut.conj (g a) = rhoMulAutHom e a := fun a ↦ by
        change (ψ (ψ.symm ⟨rhoMulAutHom e a, hRhoEq ▸ ⟨a, rfl⟩⟩) : MulAut S) = _
        rw [ψ.apply_symm_apply]
      have hconj_inj : Function.Injective (MulAut.conj (G := S)) := by
        rw [← MonoidHom.ker_eq_bot_iff, MulAut.ker_conj_eq_center,
          Group.IsNonabelianSimple.center_eq_bot]
      have hg_eq : ∀ a : A, g a = e (Multiplicative.ofAdd a) * f a := fun a ↦ hconj_inj <| by
        rw [hg_conj a, map_mul, hf_conj a, rhoMulAutHom_eq_conj_mul_lambdaMulAutHom]
      let α : MulAut S := f.symm.trans g
      have hFPF : MonoidHom.FixedPointFree α := fun s hs ↦ by
        let a : A := f.symm s
        have hga : g a = f a := by
          change α s = f (f.symm s)
          rw [hs, f.apply_symm_apply]
        have he1 : e (Multiplicative.ofAdd a) = 1 := by
          apply mul_right_cancel (b := f a)
          rw [← hg_eq a, one_mul, hga]
        have ha0 : a = 0 :=
          Multiplicative.ofAdd.injective (e.injective (he1.trans (map_one e).symm))
        have hfa : f a = 1 := by
          rw [ha0, ← SkewLeftBrace.one_eq_zero, map_one]
        simpa [a] using hfa
      exact Group.not_fixedPointFree_mulAut_of_isNonabelianSimple α hFPF
  · exact tsangSecondLeftIdeal_eq_top_iff.mp hJ₂_top

end TsangClassificationCases

/-! ### 3. Main Classification Theorem (Theorem A) and Corollaries -/

section TheoremAAndCorollaries

universe u v

private theorem not_both_trivial_zmod_and_almostTrivial {A : Type u} [SkewLeftBrace A]
    (h₁ : ∃ p : ℕ, p.Prime ∧ Nonempty (SkewLeftBraceEquiv A (TrivialSkewLeftBrace (ZMod p))))
    (h₂ : ∃ (S : Type v) (_ : Group S) (_ : Finite S) (_ : Group.IsNonabelianSimple S),
      Nonempty (SkewLeftBraceEquiv A (AlmostTrivialSkewLeftBrace S))) : False := by
  rcases h₁ with ⟨p, _, ⟨e₁⟩⟩
  rcases h₂ with ⟨S, _, _, hS, ⟨e₂⟩⟩
  have hAddComm : IsMulCommutative (Multiplicative (TrivialSkewLeftBrace (ZMod p))) :=
    .of_comm fun x y ↦ Multiplicative.toAdd.injective
      (congrArg TrivialSkewLeftBrace.ofAdd (add_comm x.toAdd.toAdd y.toAdd.toAdd))
  let eAdd₁ : Multiplicative A ≃* Multiplicative (TrivialSkewLeftBrace (ZMod p)) :=
    e₁.toAddEquiv.toMultiplicative
  have hCommA : IsMulCommutative (Multiplicative A) :=
    .of_comm fun a b ↦ eAdd₁.injective (by rw [map_mul, map_mul, mul_comm'])
  let eAdd₂ : Multiplicative A ≃* S :=
    e₂.toAddEquiv.toMultiplicative.trans (AlmostTrivialSkewLeftBrace.toAddGroupMulEquiv S)
  exact hS.not_isMulCommutative
    (.of_comm fun x y ↦ eAdd₂.symm.injective (by rw [map_mul, map_mul, mul_comm']))

/-- **Exclusive classification of finite left-simple skew braces**: a finite skew left brace $A$
is left-simple if and only if **exactly one** of the following holds:
1. $A \simeq \mathrm{Triv}(C_p)$ for some prime $p$;
2. $A \simeq \mathrm{aTriv}(S)$ for some finite non-abelian simple group $S$. -/
theorem classification_leftSimple_skewLeftBrace (A : Type u) [SkewLeftBrace A] [Finite A] :
    IsLeftSimple A ↔
      Xor
        (∃ p : ℕ, p.Prime ∧ Nonempty (SkewLeftBraceEquiv A (TrivialSkewLeftBrace (ZMod p))))
        (∃ (S : Type u) (_ : Group S) (_ : Finite S) (_ : Group.IsNonabelianSimple S),
          Nonempty (SkewLeftBraceEquiv A (AlmostTrivialSkewLeftBrace S))) := by
  constructor
  · intro hA
    have hChar : Group.IsCharacteristicallySimple (Multiplicative A) :=
      isCharacteristicallySimple_multiplicative_of_isLeftSimple hA
    obtain ⟨n, T, hn, hT_sim, ⟨eT⟩⟩ :=
      Group.IsCharacteristicallySimple.exists_isSimpleGroup_finPi (N := Multiplicative A)
    have hT_fin : Finite T := Subtype.finite
    rcases IsSimpleGroup.isPrimeCyclicSimple_or_isNonabelianSimple T with hPrim | hNonAb
    · obtain ⟨p, hp, ⟨eTp⟩⟩ := hPrim
      let eP : Multiplicative A ≃* (Fin n → Multiplicative (ZMod p)) :=
        eT.trans (MulEquiv.piCongrRight fun _ ↦ eTp)
      have h1 : ∃ p : ℕ, p.Prime ∧
          Nonempty (SkewLeftBraceEquiv A (TrivialSkewLeftBrace (ZMod p))) :=
        ⟨p, hp, exists_skewLeftBraceEquiv_trivial_zmod_of_isLeftSimple_of_prime_power hA hp eP⟩
      exact Or.inl ⟨h1, fun h2 ↦ not_both_trivial_zmod_and_almostTrivial h1 h2⟩
    · by_cases hn2 : 2 ≤ n
      · exact False.elim (not_isLeftSimple_of_multiplicative_mulEquiv_finPi hn2 eT hA)
      · have hn1 : n = 1 := by omega
        subst hn1
        let e1 : (Fin 1 → T) ≃* T :=
          { toFun := fun f ↦ f 0
            invFun := fun t _ ↦ t
            left_inv := fun f ↦ funext fun i ↦ Subsingleton.elim 0 i ▸ rfl
            right_inv := fun _ ↦ rfl
            map_mul' := fun _ _ ↦ rfl }
        let eS : Multiplicative A ≃* T := eT.trans e1
        have hAT : IsAlmostTrivial A :=
          isAlmostTrivial_of_isLeftSimple_of_isNonabelianSimple hA eS
        have hMA_fin : Finite (Multiplicative A) := Finite.of_equiv A Multiplicative.ofAdd
        have hMA_nonab : Group.IsNonabelianSimple (Multiplicative A) :=
          (MulEquiv.isNonabelianSimple_iff eS).mpr hNonAb
        have h2 : ∃ (S : Type u) (_ : Group S) (_ : Finite S) (_ : Group.IsNonabelianSimple S),
            Nonempty (SkewLeftBraceEquiv A (AlmostTrivialSkewLeftBrace S)) :=
          ⟨Multiplicative A, inferInstance, hMA_fin, hMA_nonab,
            ⟨equivAlmostTrivialAddOfIsAlmostTrivial hAT⟩⟩
        exact Or.inr ⟨h2, fun h1 ↦ not_both_trivial_zmod_and_almostTrivial h1 h2⟩
  · rintro (⟨⟨p, hp, ⟨e⟩⟩, _⟩ | ⟨⟨S, _, _, _, ⟨e⟩⟩, _⟩)
    · exact (isLeftSimple_congr e).mpr (isLeftSimple_trivialSkewLeftBrace_zmod hp)
    · exact (isLeftSimple_congr e).mpr (isLeftSimple_almostTrivialSkewLeftBrace S)

/-- Disjunctive classification of finite left-simple skew left braces: $A$ is left-simple if and
only if either $A \simeq \mathrm{Triv}(C_p)$ for some prime $p$, or $A \simeq \mathrm{aTriv}(S)$ for
some finite non-abelian simple group $S$. -/
theorem isLeftSimple_iff_exists_equiv_trivial_zmod_or_almostTrivial (A : Type u)
    [SkewLeftBrace A] [Finite A] :
    IsLeftSimple A ↔
      (∃ p : ℕ, p.Prime ∧ Nonempty (SkewLeftBraceEquiv A (TrivialSkewLeftBrace (ZMod p)))) ∨
        (∃ (S : Type u) (_ : Group S) (_ : Finite S) (_ : Group.IsNonabelianSimple S),
          Nonempty (SkewLeftBraceEquiv A (AlmostTrivialSkewLeftBrace S))) := by
  rw [classification_leftSimple_skewLeftBrace A]
  exact ⟨fun h ↦ h.elim (fun x ↦ Or.inl x.1) (fun x ↦ Or.inr x.1),
    fun h ↦ h.elim (fun h1 ↦ Or.inl ⟨h1, fun h2 ↦ not_both_trivial_zmod_and_almostTrivial h1 h2⟩)
      (fun h2 ↦ Or.inr ⟨h2, fun h1 ↦ not_both_trivial_zmod_and_almostTrivial h1 h2⟩)⟩

/-- Any nontrivial finite skew left brace $A$ with no proper nontrivial subbraces is isomorphic to
`TrivialSkewLeftBrace (ZMod p)` for a prime $p$. -/
theorem exists_skewLeftBraceEquiv_trivial_zmod_of_subbraceFree {A : Type*} [SkewLeftBrace A]
    [Finite A] [Nontrivial A] (hsub : ∀ S : SkewLeftBrace.Subbrace A, S = ⊥ ∨ S = ⊤) :
    ∃ p : ℕ, p.Prime ∧ Nonempty (SkewLeftBraceEquiv A (TrivialSkewLeftBrace (ZMod p))) := by
  have hA : IsLeftSimple A := ⟨inferInstance, fun I _ ↦ hsub I⟩
  rcases (isLeftSimple_iff_exists_equiv_trivial_zmod_or_almostTrivial A).mp hA with h1 | h2
  · exact h1
  · exfalso
    rcases h2 with ⟨S, _, _, hS, ⟨e⟩⟩
    have hNtS : Nontrivial S := hS.toIsSimpleGroup.toNontrivial
    obtain ⟨s, hs⟩ := exists_ne (1 : S)
    let H : Subgroup S := Subgroup.zpowers s
    let T : SkewLeftBrace.Subbrace (AlmostTrivialSkewLeftBrace S) :=
      AlmostTrivialSkewLeftBrace.subbraceOfSubgroup H
    have hT_ne_bot : T ≠ ⊥ := fun hbot ↦ by
      rw [← AlmostTrivialSkewLeftBrace.subbraceOfSubgroup_bot] at hbot
      have hH_bot : H = ⊥ := AlmostTrivialSkewLeftBrace.subbraceOfSubgroup_injective hbot
      exact hs (Subgroup.mem_bot.mp (hH_bot ▸ Subgroup.mem_zpowers s))
    have hT_ne_top : T ≠ ⊤ := fun htop ↦ by
      rw [← AlmostTrivialSkewLeftBrace.subbraceOfSubgroup_top] at htop
      have hH_top : H = ⊤ := AlmostTrivialSkewLeftBrace.subbraceOfSubgroup_injective htop
      let eH : H ≃* S := (MulEquiv.subgroupCongr hH_top).trans Subgroup.topEquiv
      have : IsCyclic S := isCyclic_of_surjective eH eH.surjective
      exact hS.not_isMulCommutative IsCyclic.isMulCommutative
    let T' : SkewLeftBrace.Subbrace A := T.comap e.toSkewLeftBraceHom
    rcases hsub T' with hbot | htop
    · apply hT_ne_bot
      refine eq_bot_iff.mpr fun x hx ↦ ?_
      have hx' : e.symm x ∈ T' := by simpa [T'] using hx
      rw [hbot, SkewLeftBrace.Subbrace.mem_bot] at hx'
      rw [SkewLeftBrace.Subbrace.mem_bot, ← e.apply_symm_apply x, hx', e.map_zero]
    · apply hT_ne_top
      refine eq_top_iff.mpr fun x _ ↦ ?_
      have hx' : e.symm x ∈ T' := htop ▸ SkewLeftBrace.Subbrace.mem_top _
      simpa [T'] using hx'

/-- Exclusive classification of minimal field Hopf–Galois structures: $H$ is minimal on a finite
Galois extension $L/K$ if and only if **exactly one** of the following holds:
1. `Gal(L/K) ≃* Multiplicative (ZMod p)` for some prime $p$, and $H$ is classical;
2. `Gal(L/K)` is non-abelian simple, and $H$ is canonical non-classical. -/
theorem isMinimalFieldHopfGalois_iff_classical_zmod_xor_canonicalNonclassical_simple
    (K L H : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Ring H] [HopfAlgebra K H] [Module H L] [IsScalarTower K H L]
    [Bialgebra.LeftModuleAlgebra K H L] [HopfAlgebra.IsFieldHopfGalois K L H] :
    HopfAlgebra.IsMinimalFieldHopfGalois K L H ↔
      Xor
        ((∃ p : ℕ, p.Prime ∧ Nonempty ((L ≃ₐ[K] L) ≃* Multiplicative (ZMod p))) ∧
          HopfAlgebra.IsClassicalFieldHopfGalois K L H)
        (Group.IsNonabelianSimple (L ≃ₐ[K] L) ∧
          HopfAlgebra.IsCanonicalNonclassicalFieldHopfGalois K L H) := by
  let N := HopfAlgebra.greitherPareigisSubgroup K L H
  let B := HopfAlgebra.GreitherPareigisSkewBrace (L ≃ₐ[K] L) N
  have hnot_both :
      ¬ (((∃ p : ℕ, p.Prime ∧ Nonempty ((L ≃ₐ[K] L) ≃* Multiplicative (ZMod p))) ∧
          HopfAlgebra.IsClassicalFieldHopfGalois K L H) ∧
        (Group.IsNonabelianSimple (L ≃ₐ[K] L) ∧
          HopfAlgebra.IsCanonicalNonclassicalFieldHopfGalois K L H)) := by
    rintro ⟨⟨⟨p, _, ⟨eG⟩⟩, _⟩, ⟨hNonAb, _⟩⟩
    have hComm : IsMulCommutative (Multiplicative (ZMod p)) := IsCyclic.isMulCommutative
    exact hNonAb.not_isMulCommutative
      (.of_comm fun a b ↦ eG.injective (by rw [map_mul, map_mul, mul_comm']))
  have hB_left_iff : HopfAlgebra.IsMinimalFieldHopfGalois K L H ↔ IsLeftSimple B :=
    (HopfAlgebra.isMinimalFieldHopfGalois_iff_leftSimple K L H).trans (isLeftSimple_iff).symm
  constructor
  · intro hmin
    have hB : IsLeftSimple B := hB_left_iff.mp hmin
    rcases (isLeftSimple_iff_exists_equiv_trivial_zmod_or_almostTrivial B).mp hB with
      ⟨p, hp, ⟨e⟩⟩ | ⟨S, _, _, hS, ⟨e⟩⟩
    · have hTriv : SkewLeftBrace.IsTrivial B :=
        (SkewLeftBrace.isTrivial_congr e).mpr TrivialSkewLeftBrace.isTrivial
      have hClass : HopfAlgebra.IsClassicalFieldHopfGalois K L H :=
        (HopfAlgebra.isClassicalFieldHopfGalois_iff_isTrivial_greitherPareigisSkewBrace K L H).mpr
          hTriv
      let eZMod : TrivialSkewLeftBrace (ZMod p) ≃* Multiplicative (ZMod p) :=
        { toFun := fun x ↦ Multiplicative.ofAdd x.toAdd
          invFun := fun z ↦ TrivialSkewLeftBrace.ofAdd z.toAdd
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl }
      let eG : (L ≃ₐ[K] L) ≃* Multiplicative (ZMod p) :=
        (HopfAlgebra.GreitherPareigisSkewBrace.toMulGroupMulEquiv (L ≃ₐ[K] L) N).symm.trans
          (e.toMulEquiv.trans eZMod)
      have h1 : (∃ p : ℕ, p.Prime ∧ Nonempty ((L ≃ₐ[K] L) ≃* Multiplicative (ZMod p))) ∧
          HopfAlgebra.IsClassicalFieldHopfGalois K L H := ⟨⟨p, hp, ⟨eG⟩⟩, hClass⟩
      exact Or.inl ⟨h1, fun h2 ↦ hnot_both ⟨h1, h2⟩⟩
    · have hAT : IsAlmostTrivial B :=
        (isAlmostTrivial_congr e).mpr AlmostTrivialSkewLeftBrace.isAlmostTrivial
      have hCan : HopfAlgebra.IsCanonicalNonclassicalFieldHopfGalois K L H :=
        open HopfAlgebra in
        (isCanonicalNonclassicalFieldHopfGalois_iff_mul_eq_add_rev_greitherPareigisSkewBrace
          K L H).mpr hAT
      let eG : (L ≃ₐ[K] L) ≃* S :=
        (HopfAlgebra.GreitherPareigisSkewBrace.toMulGroupMulEquiv (L ≃ₐ[K] L) N).symm.trans
          (e.toMulEquiv.trans (AlmostTrivialSkewLeftBrace.toMulGroupMulEquiv S))
      have hNonAb : Group.IsNonabelianSimple (L ≃ₐ[K] L) :=
        (MulEquiv.isNonabelianSimple_iff eG).mpr hS
      have h2 : Group.IsNonabelianSimple (L ≃ₐ[K] L) ∧
          HopfAlgebra.IsCanonicalNonclassicalFieldHopfGalois K L H := ⟨hNonAb, hCan⟩
      exact Or.inr ⟨h2, fun h1 ↦ hnot_both ⟨h1, h2⟩⟩
  · rintro (⟨⟨⟨p, hp, ⟨eG⟩⟩, hClass⟩, _⟩ | ⟨⟨hNonAb, hCan⟩, _⟩)
    · have hTriv : SkewLeftBrace.IsTrivial B :=
        (HopfAlgebra.isClassicalFieldHopfGalois_iff_isTrivial_greitherPareigisSkewBrace K L H).mp
          hClass
      have hCardB : Nat.card B = p := by
        have hpFact : Fact p.Prime := ⟨hp⟩
        rw [Nat.card_congr (HopfAlgebra.GreitherPareigisSkewBrace.toMulGroupMulEquiv
            (L ≃ₐ[K] L) N).toEquiv, Nat.card_congr eG.toEquiv, Nat.card_congr Multiplicative.toAdd,
          Nat.card_zmod]
      have hpCardB : (Nat.card B).Prime := hCardB.symm ▸ hp
      have hB : IsLeftSimple B :=
        ⟨(Finite.one_lt_card_iff_nontrivial.mp (hCardB ▸ hp.one_lt)), fun I _ ↦
          SkewLeftBrace.subbrace_eq_bot_or_eq_top_of_prime_card hpCardB I⟩
      exact hB_left_iff.mpr hB
    · have hAT : IsAlmostTrivial B :=
        open HopfAlgebra in
        (isCanonicalNonclassicalFieldHopfGalois_iff_mul_eq_add_rev_greitherPareigisSkewBrace
          K L H).mp hCan
      let eB : SkewLeftBraceEquiv B (AlmostTrivialSkewLeftBrace (L ≃ₐ[K] L)) :=
        (equivAlmostTrivialMulOfIsAlmostTrivial hAT).trans
          (AlmostTrivialSkewLeftBrace.congr
            (HopfAlgebra.GreitherPareigisSkewBrace.toMulGroupMulEquiv (L ≃ₐ[K] L) N))
      have hB : IsLeftSimple B :=
        (isLeftSimple_congr eB).mpr (isLeftSimple_almostTrivialSkewLeftBrace (L ≃ₐ[K] L))
      exact hB_left_iff.mpr hB

/-- Disjunctive classification of minimal field Hopf–Galois structures: a field Hopf–Galois
structure $H$ on a finite Galois extension $L/K$ is minimal if and only if either
`Gal(L/K) ≃* Multiplicative (ZMod p)` for some prime $p$ and $H$ is classical, or `Gal(L/K)` is
non-abelian simple and $H$ is canonical non-classical. -/
theorem isMinimalFieldHopfGalois_iff
    (K L H : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Ring H] [HopfAlgebra K H] [Module H L] [IsScalarTower K H L]
    [Bialgebra.LeftModuleAlgebra K H L] [HopfAlgebra.IsFieldHopfGalois K L H] :
    HopfAlgebra.IsMinimalFieldHopfGalois K L H ↔
      ((∃ p : ℕ, p.Prime ∧ Nonempty ((L ≃ₐ[K] L) ≃* Multiplicative (ZMod p))) ∧
        HopfAlgebra.IsClassicalFieldHopfGalois K L H) ∨
      (Group.IsNonabelianSimple (L ≃ₐ[K] L) ∧
        HopfAlgebra.IsCanonicalNonclassicalFieldHopfGalois K L H) := by
  rw [isMinimalFieldHopfGalois_iff_classical_zmod_xor_canonicalNonclassical_simple]
  constructor
  · rintro (⟨h1, _⟩ | ⟨h2, _⟩)
    · exact Or.inl h1
    · exact Or.inr h2
  · rintro (h1 | h2)
    · refine Or.inl ⟨h1, ?_⟩
      rintro ⟨hNonAb, _⟩
      rcases h1 with ⟨⟨p, _, ⟨eG⟩⟩, _⟩
      have hComm : IsMulCommutative (Multiplicative (ZMod p)) := IsCyclic.isMulCommutative
      exact hNonAb.not_isMulCommutative
        (.of_comm fun a b ↦ eG.injective (by rw [map_mul, map_mul, mul_comm']))
    · refine Or.inr ⟨h2, ?_⟩
      rintro ⟨⟨p, _, ⟨eG⟩⟩, _⟩
      have hComm : IsMulCommutative (Multiplicative (ZMod p)) := IsCyclic.isMulCommutative
      exact h2.1.not_isMulCommutative
        (.of_comm fun a b ↦ eG.injective (by rw [map_mul, map_mul, mul_comm']))

/-- Specialization of the minimal field Hopf–Galois classification to the canonical non-classical
Hopf–Galois structure on any finite Galois extension with non-abelian simple Galois group. -/
theorem isMinimalFieldHopfGalois_canonicalNonclassical_of_isNonabelianSimple
    (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Group.IsNonabelianSimple (L ≃ₐ[K] L)] :
    HopfAlgebra.IsMinimalFieldHopfGalois K L (HopfAlgebra.CanonicalNonclassicalHopfAlgebra K L) :=
  (isMinimalFieldHopfGalois_iff K L (HopfAlgebra.CanonicalNonclassicalHopfAlgebra K L)).mpr
    (Or.inr ⟨inferInstance,
      HopfAlgebra.isCanonicalNonclassicalFieldHopfGalois_canonicalNonclassical K L⟩)

end TheoremAAndCorollaries

/-! ### 4. Concrete Positive and Negative Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- **Positive witness**: `TrivialSkewLeftBrace (ZMod 5)` is left-simple (and subbrace-free). -/
theorem witness_isLeftSimple_trivialZModFive :
    IsLeftSimple (TrivialSkewLeftBrace (ZMod 5)) :=
  isLeftSimple_trivialSkewLeftBrace_zmod (by decide : (5 : ℕ).Prime)

/-- **Positive witness**: `AlmostTrivialSkewLeftBrace (alternatingGroup (Fin 5))` is left-simple,
not isomorphic to `TrivialSkewLeftBrace (ZMod p)` for any prime `p`, and is not subbrace-free. -/
theorem witness_isLeftSimple_almostTrivialAlternatingFive :
    IsLeftSimple (AlmostTrivialSkewLeftBrace (alternatingGroup (Fin 5))) ∧
      (∀ p : ℕ, p.Prime →
        IsEmpty (SkewLeftBraceEquiv (AlmostTrivialSkewLeftBrace (alternatingGroup (Fin 5)))
          (TrivialSkewLeftBrace (ZMod p)))) ∧
      ¬ (∀ S : SkewLeftBrace.Subbrace (AlmostTrivialSkewLeftBrace (alternatingGroup (Fin 5))),
        S = ⊥ ∨ S = ⊤) := by
  have hLeft := isLeftSimple_almostTrivialSkewLeftBrace (alternatingGroup (Fin 5))
  refine ⟨hLeft, fun p hp ↦ ⟨fun e ↦ ?_⟩, fun hsub ↦ ?_⟩
  · exact not_both_trivial_zmod_and_almostTrivial ⟨p, hp, ⟨e⟩⟩
      ⟨alternatingGroup (Fin 5), inferInstance, inferInstance, inferInstance,
        ⟨SkewLeftBraceEquiv.refl _⟩⟩
  · obtain ⟨p, hp, ⟨e⟩⟩ := exists_skewLeftBraceEquiv_trivial_zmod_of_subbraceFree hsub
    exact not_both_trivial_zmod_and_almostTrivial ⟨p, hp, ⟨e⟩⟩
      ⟨alternatingGroup (Fin 5), inferInstance, inferInstance, inferInstance,
        ⟨SkewLeftBraceEquiv.refl _⟩⟩

/-- **Negative witness**: `TrivialSkewLeftBrace (Additive (Fin 2 → alternatingGroup (Fin 5)))` is
not left-simple. -/
theorem witness_not_isLeftSimple_trivialProdAlternatingFive :
    ¬ IsLeftSimple (TrivialSkewLeftBrace (Additive (Fin 2 → alternatingGroup (Fin 5)))) := by
  let A := TrivialSkewLeftBrace (Additive (Fin 2 → alternatingGroup (Fin 5)))
  let e : Multiplicative A ≃* (Fin 2 → alternatingGroup (Fin 5)) :=
    { toFun := fun x ↦ Additive.toMul x.toAdd.toAdd
      invFun := fun f ↦ Multiplicative.ofAdd (TrivialSkewLeftBrace.ofAdd (Additive.ofMul f))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  exact not_isLeftSimple_of_multiplicative_mulEquiv_finPi (by omega) e

/-- **Positive witness**: the classical Hopf–Galois structure on `ℂ / ℝ` is both minimal and
classical. -/
theorem witness_isMinimalFieldHopfGalois_real_complex :
    HopfAlgebra.IsMinimalFieldHopfGalois ℝ ℂ (HopfAlgebra.ClassicalHopfAlgebra ℝ ℂ) ∧
      HopfAlgebra.IsClassicalFieldHopfGalois ℝ ℂ (HopfAlgebra.ClassicalHopfAlgebra ℝ ℂ) :=
  ⟨HopfAlgebra.isMinimalFieldHopfGalois_classicalHopfAlgebra_real_complex,
    HopfAlgebra.isClassicalFieldHopfGalois_classicalHopfAlgebra ℝ ℂ⟩

end ConcreteWitnesses

end Papers.arxiv_2609_35542
