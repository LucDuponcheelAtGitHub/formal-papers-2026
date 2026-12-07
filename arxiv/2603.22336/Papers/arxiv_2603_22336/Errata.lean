module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eliseo Sarmiento Rosales, Egor Maximenko,
   Dionisio Manuel Tun Molina, Juan Carlos Jimenez Cervantes, Jose Alberto Guzman Vega, Rodrigo
   Leon Morales, "Geometric Classification of Biased Quantum Capacity via Harmonic Translation",
   arXiv:2603.22336 (v1), https://arxiv.org/abs/2603.22336. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CoveringRate
public import PaperLib.InformationTheory.Coding.JohnsonElias
public import PaperLib.InformationTheory.Coding.MDSDefect
public import PaperLib.InformationTheory.Coding.SpherePacking
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2603_22336.Classification
public import Papers.arxiv_2603_22336.Defs
public import Papers.arxiv_2603_22336.DualTradeoffs
public import Papers.arxiv_2603_22336.Kerdock
public import Papers.arxiv_2603_22336.KnillLaflamme
public import Papers.arxiv_2603_22336.SpectralCodes
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases

/-!
# Counterexamples and Witness Verifications for Source Discrepancies
(`README.md#formalization-notes`)

Compiling Lean 4 counterexamples on genuine carriers for every mathematical discrepancy documented
in `README.md#formalization-notes` for `arXiv:2603.22336v1`:

1. **Section 2.2, Eq. (5) (`main_quantum.tex:332-338`)**:
   `errata_eq_conjugation_counterexample` — over `F = ZMod 3`, `n = 1`, `ω = ![1]`, forward QFT
   conjugation `ℱ_V Z^ω ℱ_V†` equals `bitOp (-ω) ≠ bitOp ω`, whereas inverse conjugation
   `ℱ_V† Z^ω ℱ_V` equals `bitOp ω`.
2. **Section 4.2, Theorem 4.2 (`main_quantum.tex:721-731`)**:
   `errata_strict_separation_even_distance_counterexample` — at `(F, n, d) = (ZMod 3, 12, 10)`
   (`t = ⌊(10 - 1) / 2⌋ = 4`), `TauCeti.maxLinearCodeCard (ZMod 3) 12 10 = 3 < 4 ≤
   TauCeti.maxHammingCodeCard 3 12 10`, yet for `t = 4` phase-error correction (`2 * t + 1 = 9`)
   there is no Fourier-support code strictly outperforming every affine Fourier-support code, since
   `maxUniformPhaseCapacity (ZMod 3) 12 4 = TauCeti.maxLinearCodeCard (ZMod 3) 12 9 = 9`.
3. **Section 4.3 (`main_quantum.tex:789-799`) & Section 8.5, Theorem 8.7(i) Table
   (`main_quantum.tex:1959-1963`)**:
   `errata_sixteen_two_affine_code_256` — for `(n, t) = (16, 2)`, the required distance for `t = 2`
   phase-error correction is `2 * t + 1 = 5` (rather than `6`), and an explicit `[16, 8, 5]_2`
   binary linear code achieves `256 ≤ TauCeti.maxLinearCodeCard (ZMod 2) 16 5` and exact `t = 2`
   phase-error correction with logical dimension `256`.
4. **Section 4.4, Kerdock Family Hypothesis (`main_quantum.tex:821-823`)**:
   `errata_kerdock_all_nondegenerate_impossible_m2` — on `G = Fin 2 → ZMod 2` (`m = 2`), there do
   not exist `2 = 2 ^ (2 - 1)` quadratic forms `Q₁, Q₂ : G → ZMod 2` such that `Q₁`, `Q₂`, and
   `Q₁ + Q₂` all have nondegenerate polarizations.
5. **Section 6.2, Theorem 6.3 Proof Step (`main_quantum.tex:1270-1274`)**:
   `errata_minimal_support_packing_counterexample` — on `Fin 3 → ZMod 2`, the 3-qubit repetition
   code `C = span{|000⟩, |111⟩}` (`dim C = 2`) has unique minimal Fourier support
   `S_Z = Finset.univ` (`|S_Z| = 8`), and exactly corrects `mixedErrorFamily Ω_X Ω_Z` for
   `Ω_X = TauCeti.hammingBall (0 : Fin 3 → ZMod 2) 1` (`|Ω_X| = 4`) and even-weight
   `Ω_Z = {000, 011}` (`|Ω_Z| = 2`), yet for every `S_Z` with `C ≤ fourierSupportCode S_Z` the
   translates `{S_Z + b : b ∈ Ω_Z}` overlap and `|S_Z| * |Ω_Z| = 16 > 8 = 2 ^ 3`.
6. **Section 6.2, Corollary 6.5 (`main_quantum.tex:1322-1326, 1342-1349`)**:
   `errata_strict_dual_penalty_equal_rate_counterexample` — when `|Ω_X| ≤ |Ω_Z|` (`γ_X ≤ γ_Z`),
   `1 - (γ_X + γ_Z) / 2 < 1 - γ_Z` fails; on `Fin 3 → ZMod 2`, `C = span{|000⟩, |111⟩}` corrects
   `Ω_X = {000, 100}` (`|Ω_X| = 2`) and even-weight `Ω_Z = {000, 011, 101, 110}` (`|Ω_Z| = 4`)
   with exact rate equality `log_2 K / 3 = 1 / 3 = 1 - log_2 |Ω_Z| / 3`.
7. **Section 6.3, Theorem 6.6 (`main_quantum.tex:1376-1403`)**:
   `errata_rate_tradeoff_without_noncollision_counterexample` — without Theorem 6.2's support
   non-collision hypothesis, for `δ_X = δ_Z = 1 / 3 ∈ [0, 1 - 1 / 2]` over `F = ZMod 2`, the
   nontrivial dual-isolated stabilizer family `C n = span{|0⟩}` (`C n ≠ ⊥`, `dim C_n = 1`) corrects
   `mixedErrorFamily (TauCeti.hammingBall 0 ⌊(1 / 3) * n⌋₊)
   (TauCeti.hammingBall 0 ⌊(1 / 3) * n⌋₊)` for every `n`, violates
   `|S_Z| * |E_{t_Z}| ≤ 2 ^ n` even for its unique minimal Fourier support `S_Z = Finset.univ` as
   soon as `n ≥ 3`, and satisfies
   `1 - H_2(1 / 3) - H_2(1 / 3) < 0 = limsup_{n → ∞} (log_2 K_n / n)`.
8. **Section 8.4, Remark 8.6 (`main_quantum.tex:1899-1903`)**:
   `errata_uniform_diff_contains_two_dim_subspace` — for `n = 8` and `t = 1` over `ZMod 2`,
   `noiseDiffSet (TauCeti.hammingBall (0 : Fin 8 → ZMod 2) 1) = E_2 \ {0}` contains all nonzero
   elements of a `2`-dimensional subspace `W = span{e_0, e_1}` (`HasPositiveNoiseSubspace` and
   `¬ HasNoPositiveSubspace`).
9. **Section 4.4 (`main_quantum.tex:816, 844-845, 871-874`)**:
   `errata_kerdock_m2_affine_counterexample` — at the `m = 2` (`k = 1`) boundary,
   `kerdockCodeSet (by decide : 1 ≤ 1)` equals all of `Fin 4 → ZMod 2` (`card = 16`,
   `IsAffineSupport`, `hammingMinDist = 1`), matching `TauCeti.maxLinearCodeCard (ZMod 2) 4 1 = 16`
   rather than forming a strictly nonlinear separating code (which holds for all even `m ≥ 4`).
-/

public section

namespace Papers.arxiv_2603_22336

open scoped BigOperators ComplexConjugate InnerProductSpace Matrix Pointwise Topology

/-! ### 1. Section 2.2, Eq. (5): Forward vs Inverse QFT Conjugation -/

/-- Counterexample to Eq. (5) (`main_quantum.tex:332-338`):
over `F = ZMod 3`, `n = 1`, and `ω = ![1]`, forward QFT conjugation `ℱ_V Z^ω ℱ_V†` equals
`bitOp (-ω)` and is strictly distinct from `bitOp ω`, whereas `ℱ_V† Z^ω ℱ_V = bitOp ω`. -/
theorem errata_eq_conjugation_counterexample :
    let ω : Fin 1 → ZMod 3 := ![1]
    qftV (F := ZMod 3) (n := 1).toLinearIsometry.toContinuousLinearMap.comp
        ((phaseOp ω).comp qftV.symm.toLinearIsometry.toContinuousLinearMap) ≠ bitOp ω ∧
      qftV (F := ZMod 3) (n := 1).symm.toLinearIsometry.toContinuousLinearMap.comp
        ((phaseOp ω).comp qftV.toLinearIsometry.toContinuousLinearMap) = bitOp ω := by
  intro ω
  refine ⟨?_, qftV_symm_conj_phaseOp ω⟩
  rw [qftV_conj_phaseOp]
  intro heq
  have happ : (bitOp (-ω) (compKet (0 : Fin 1 → ZMod 3))).ofLp ω =
      (bitOp ω (compKet (0 : Fin 1 → ZMod 3))).ofLp ω :=
    congrArg (fun L : EuclideanSpace ℂ (Fin 1 → ZMod 3) →L[ℂ] _ ↦
      (L (compKet (0 : Fin 1 → ZMod 3))).ofLp ω) heq
  have hneq : ω ≠ -ω := by
    intro h
    have h0 := congrFun h 0
    revert h0; decide
  simp only [bitOp_compKet, zero_add] at happ
  change compKet (-ω) ω = compKet ω ω at happ
  rw [compKet_apply, compKet_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hneq] at happ
  simp only [↓reduceIte] at happ
  exact zero_ne_one happ

/-! ### 2. Section 4.2, Theorem 4.2: Even Distance `d = 10` -/

section StrictSeparationEvenCounterexample

private def ternary12Nonlinear : Fin 4 → Fin 12 → ZMod 3
  | 0 => ![0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1]
  | 1 => ![0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 2, 2]
  | 2 => ![1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0]
  | 3 => ![2, 2, 2, 2, 0, 0, 2, 2, 0, 0, 0, 0]

private lemma ternary12Nonlinear_dist :
    ∀ i j : Fin 4, i ≠ j → 10 ≤ hammingDist (ternary12Nonlinear i) (ternary12Nonlinear j) := by
  decide

private lemma ternary12Nonlinear_injective : Function.Injective ternary12Nonlinear := by
  intro i j heq
  by_contra hne
  have hd := ternary12Nonlinear_dist i j hne
  rw [heq, hammingDist_self] at hd
  omega

private def ternarySimplex12Gen : Matrix (Fin 2) (Fin 12) (ZMod 3) :=
  !![1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1;
     0, 1, 1, 2, 0, 1, 1, 2, 0, 1, 1, 2]

private lemma ternarySimplex12_wt :
    ∀ u : Fin 2 → ZMod 3, u ≠ 0 → 9 ≤ hammingNorm (u ᵥ* ternarySimplex12Gen) := by
  decide

private lemma ternary_col_diff_pairs_le_66 {S : Finset (Fin 12 → ZMod 3)} (hcard : S.card = 10)
    (j : Fin 12) :
    ((S ×ˢ S).filter fun p ↦ p.1 j ≠ p.2 j).card ≤ 66 := by
  let c : ZMod 3 → ℕ := fun a ↦ (S.filter fun x ↦ x j = a).card
  have hsum_c : c 0 + c 1 + c 2 = 10 := by
    have hpart : S.card = ∑ a : ZMod 3, (S.filter fun x ↦ x j = a).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x; simp
      · intro a _ b _ hab
        exact Finset.disjoint_filter.mpr fun _ _ ha hb ↦ hab (ha.symm.trans hb)
    have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
    rw [hcard, huniv,
      Finset.sum_insert (by decide : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3))),
      Finset.sum_pair (by decide : (1 : ZMod 3) ≠ 2), ← add_assoc] at hpart
    exact hpart.symm
  have heq_pairs : ((S ×ˢ S).filter fun p ↦ p.1 j = p.2 j).card =
      c 0 * c 0 + c 1 * c 1 + c 2 * c 2 := by
    have hbi : ((S ×ˢ S).filter fun p ↦ p.1 j = p.2 j) =
        ({0, 1, 2} : Finset (ZMod 3)).biUnion
          (fun a ↦ (S.filter fun x ↦ x j = a) ×ˢ (S.filter fun x ↦ x j = a)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hx, hy⟩, hxy⟩
        have hx3 : x j = 0 ∨ x j = 1 ∨ x j = 2 := by generalize x j = z; revert z; decide
        rcases hx3 with h0 | h1 | h2
        · exact ⟨0, Or.inl rfl, ⟨hx, h0⟩, ⟨hy, hxy.symm.trans h0⟩⟩
        · exact ⟨1, Or.inr (Or.inl rfl), ⟨hx, h1⟩, ⟨hy, hxy.symm.trans h1⟩⟩
        · exact ⟨2, Or.inr (Or.inr rfl), ⟨hx, h2⟩, ⟨hy, hxy.symm.trans h2⟩⟩
      · rintro ⟨a, _, ⟨hx, hxa⟩, ⟨hy, hya⟩⟩
        exact ⟨⟨hx, hy⟩, hxa.trans hya.symm⟩
    rw [hbi, Finset.card_biUnion]
    · simp only [Finset.sum_insert (by decide : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3))),
        Finset.sum_pair (by decide : (1 : ZMod 3) ≠ 2), Finset.card_product, c, add_assoc]
    · intro a _ b _ hab
      refine Finset.disjoint_left.mpr fun ⟨x, _⟩ h1 h2 ↦ ?_
      simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
      exact hab (h1.1.2.symm.trans h2.1.2)
  have htot : ((S ×ˢ S).filter fun p ↦ p.1 j ≠ p.2 j).card +
      ((S ×ˢ S).filter fun p ↦ p.1 j = p.2 j).card = 100 := by
    have h := Finset.card_filter_add_card_filter_not
      (s := S ×ˢ S) (p := fun p : (Fin 12 → ZMod 3) × _ ↦ p.1 j ≠ p.2 j)
    simpa [not_ne_iff, Finset.card_product, hcard] using h
  have hcs : 34 ≤ c 0 * c 0 + c 1 * c 1 + c 2 * c 2 := by
    have hsq : 0 ≤ ((c 0 : ℤ) - c 1) ^ 2 + ((c 0 : ℤ) - c 2) ^ 2 + ((c 1 : ℤ) - c 2) ^ 2 := by
      positivity
    -- Over `ℤ`, `a + b + d = 10` gives `3 * (a^2 + b^2 + d^2) ≥ 100`, so `a^2 + b^2 + d^2 ≥ 34`.
    have h3 : 100 ≤ 3 * ((c 0 : ℤ) * c 0 + (c 1 : ℤ) * c 1 + (c 2 : ℤ) * c 2) := by
      have hsZ : (c 0 : ℤ) + c 1 + c 2 = 10 := by exact_mod_cast hsum_c
      nlinarith
    omega
  omega

/-- Counterexample to Theorem 4.2 (`main_quantum.tex:721-731`) for even `d`:
at `(F, n, d) = (ZMod 3, 12, 10)` (`t = ⌊(10 - 1) / 2⌋ = 4`), `A_3(12, 10) > B_3(12, 10)` holds
(`B_3(12, 10) = 3 < 4 ≤ A_3(12, 10)`), yet for `t = 4` phase-error correction (`2 * t + 1 = 9`)
the maximal achievable dimension `maxUniformPhaseCapacity (ZMod 3) 12 4` equals `9` and is matched
by an affine (linear) `[12, 2, 9]_3` code (`TauCeti.maxLinearCodeCard (ZMod 3) 12 9 = 9`). -/
theorem errata_strict_separation_even_distance_counterexample :
    TauCeti.maxLinearCodeCard (ZMod 3) 12 10 < TauCeti.maxHammingCodeCard 3 12 10 ∧
      (10 - 1) / 2 = 4 ∧
      maxUniformPhaseCapacity (ZMod 3) 12 4 = 9 ∧
      TauCeti.maxLinearCodeCard (ZMod 3) 12 9 = 9 ∧
      ¬ (∃ S : Finset (Fin 12 → ZMod 3),
          S.Nonempty ∧
          Corrects (fourierSupportCode S)
            (phaseErrorFamily (TauCeti.hammingBall (0 : Fin 12 → ZMod 3) 4)) ∧
          ∀ S_aff : Finset (Fin 12 → ZMod 3),
            IsAffineSupport S_aff →
            Corrects (fourierSupportCode S_aff)
              (phaseErrorFamily (TauCeti.hammingBall (0 : Fin 12 → ZMod 3) 4)) →
            S_aff.card < S.card) := by
  classical
  have hB10_le : TauCeti.maxLinearCodeCard (ZMod 3) 12 10 ≤ 3 := by
    obtain ⟨C, hdist, hcard⟩ :=
      TauCeti.exists_linearCode_natCard_eq_maxLinearCodeCard (ZMod 3) 12 10
    rw [← hcard]
    let _ : Fintype C := Fintype.ofFinite C
    have hpow : Nat.card C = 3 ^ Module.finrank (ZMod 3) C := by
      rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 3) (V := C), ZMod.card 3]
    have hrk : Module.finrank (ZMod 3) C ≤ 1 := by
      by_contra hgt
      have hk2 : 2 ≤ Module.finrank (ZMod 3) C := by omega
      have hne_bot : C ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hk2; omega
      obtain ⟨x₀, hx₀, hx₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      have hnt : (C : Set (Fin 12 → ZMod 3)).Nontrivial := ⟨0, C.zero_mem, x₀, hx₀, hx₀0.symm⟩
      have hd10 : 10 ≤ (C : Set (Fin 12 → ZMod 3)).hammingMinDist :=
        (Set.le_hammingMinDist_iff hnt).mpr hdist
      have hgr := TauCeti.griesmerBound_le_card hne_bot
      simp only [ZMod.card 3, Fintype.card_fin] at hgr
      have hgr210 : 14 ≤ TauCeti.griesmerBound 3 2 10 := by
        rw [TauCeti.griesmerBound_def]; decide
      have h14 : 14 ≤ TauCeti.griesmerBound 3 (Module.finrank (ZMod 3) C)
          (C : Set (Fin 12 → ZMod 3)).hammingMinDist :=
        hgr210.trans ((TauCeti.griesmerBound_mono_middle hk2 3 10).trans
          (TauCeti.griesmerBound_mono_right hd10 3 _))
      omega
    calc Nat.card C = 3 ^ Module.finrank (ZMod 3) C := hpow
      _ ≤ 3 ^ 1 := Nat.pow_le_pow_right (by decide) hrk
      _ = 3 := rfl
  have hA10_ge : 4 ≤ TauCeti.maxHammingCodeCard 3 12 10 := by
    let S₄ : Finset (Fin 12 → ZMod 3) := Finset.univ.image ternary12Nonlinear
    have hcard4 : S₄.card = 4 := by
      rw [Finset.card_image_of_injective _ ternary12Nonlinear_injective,
        Finset.card_univ, Fintype.card_fin]
    have hdist4 : ∀ x ∈ S₄, ∀ y ∈ S₄, x ≠ y → 10 ≤ hammingDist x y := by
      intro x hx y hy hne
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      exact ternary12Nonlinear_dist i j fun hij ↦ hne (congrArg _ hij)
    have hle := TauCeti.card_le_maxHammingCodeCard hdist4 (Fintype.card_fin 12) (ZMod.card 3)
    rwa [hcard4] at hle
  let U₉ : TauCeti.LinearCode (ZMod 3) (Fin 12) := ternarySimplex12Gen.generatedBy
  have hinj9 : Function.Injective (fun u : Fin 2 → ZMod 3 ↦ u ᵥ* ternarySimplex12Gen) := by
    intro u₁ u₂ heq
    ext i
    fin_cases i
    · simpa [Matrix.vecMul, dotProduct, ternarySimplex12Gen] using congrFun heq 0
    · simpa [Matrix.vecMul, dotProduct, ternarySimplex12Gen] using congrFun heq 1
  have hU9_card : Nat.card U₉ = 9 := by
    let φ : (Fin 2 → ZMod 3) → U₉ := fun u ↦ ⟨u ᵥ* ternarySimplex12Gen,
      Matrix.mem_generatedBy_iff.mpr ⟨u, rfl⟩⟩
    have hbij : Function.Bijective φ :=
      ⟨fun u₁ u₂ h ↦ hinj9 (Subtype.ext_iff.mp h), fun ⟨x, hx⟩ ↦ by
        obtain ⟨u, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx; exact ⟨u, rfl⟩⟩
    rw [← Nat.card_eq_of_bijective φ hbij, Nat.card_eq_fintype_card,
      Fintype.card_fun, ZMod.card 3, Fintype.card_fin]
    rfl
  have hU9_dist : ∀ x ∈ U₉, ∀ y ∈ U₉, x ≠ y → 9 ≤ hammingDist x y := by
    intro x hx y hy hne
    obtain ⟨u₁, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
    obtain ⟨u₂, rfl⟩ := Matrix.mem_generatedBy_iff.mp hy
    rw [hammingDist_comm, hammingDist_eq_hammingNorm, ← sub_eq_neg_add, ← Matrix.sub_vecMul]
    exact ternarySimplex12_wt (u₁ - u₂) fun h0 ↦ hne (by rw [sub_eq_zero.mp h0])
  have hB9_ge : 9 ≤ TauCeti.maxLinearCodeCard (ZMod 3) 12 9 := by
    calc 9 = Nat.card U₉ := hU9_card.symm
      _ ≤ TauCeti.maxLinearCodeCard (ZMod 3) 12 9 := TauCeti.natCard_le_maxLinearCodeCard hU9_dist
  have hA9_le : TauCeti.maxHammingCodeCard 3 12 9 ≤ 9 := by
    obtain ⟨C, hC_dist, hC_card⟩ := TauCeti.exists_hammingCode_card_eq_maxHammingCodeCard 3 12 9
    rw [← hC_card]
    by_contra hgt
    have hge10 : 10 ≤ C.card := by omega
    obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := Finset.exists_subset_card_eq hge10
    let emb : (Fin 12 → Fin 3) ↪ (Fin 12 → ZMod 3) :=
      ⟨fun x j ↦ ((x j).val : ZMod 3), fun x y hxy ↦ funext fun j ↦ by
        have hj := congrFun hxy j
        have hx_lt : (x j).val < 3 := (x j).isLt
        have hy_lt : (y j).val < 3 := (y j).isLt
        have hv : ((x j).val : ZMod 3).val = ((y j).val : ZMod 3).val := congrArg ZMod.val hj
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hx_lt,
          Nat.mod_eq_of_lt hy_lt] at hv
        exact Fin.ext hv⟩
    let S : Finset (Fin 12 → ZMod 3) := S₀.map emb
    have hS_card : S.card = 10 := by rw [Finset.card_map, hS₀_card]
    have hS_dist : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 9 ≤ hammingDist x y := by
      intro x hx y hy hne
      rcases Finset.mem_map.mp hx with ⟨x', hx', rfl⟩
      rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
      have hd_eq : hammingDist (emb x') (emb y') = hammingDist x' y' := by
        simp only [hammingDist]
        congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change ((x' j).val : ZMod 3) ≠ ((y' j).val : ZMod 3) ↔ x' j ≠ y' j
        refine not_congr ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
        have hx_lt : (x' j).val < 3 := (x' j).isLt
        have hy_lt : (y' j).val < 3 := (y' j).isLt
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hx_lt,
          Nat.mod_eq_of_lt hy_lt] at hv
        exact Fin.ext hv
      rw [hd_eq]
      exact hC_dist x' (hS₀_sub hx') y' (hS₀_sub hy') fun h ↦ hne (congrArg emb h)
    have hlow : 810 ≤ ∑ p ∈ S ×ˢ S, hammingDist p.1 p.2 := by
      have hsub_off : ((S ×ˢ S).filter fun p ↦ p.1 ≠ p.2) ⊆ S ×ˢ S := Finset.filter_subset _ _
      have hcard_off : ((S ×ˢ S).filter fun p ↦ p.1 ≠ p.2).card = 90 := by
        have htot : ((S ×ˢ S).filter fun p ↦ p.1 ≠ p.2).card +
            ((S ×ˢ S).filter fun p ↦ p.1 = p.2).card = 100 := by
          have h := Finset.card_filter_add_card_filter_not
            (s := S ×ˢ S) (p := fun p : _ × _ ↦ p.1 ≠ p.2)
          simpa [not_ne_iff, Finset.card_product, hS_card] using h
        have hdiag : ((S ×ˢ S).filter fun p ↦ p.1 = p.2) = S.image fun x ↦ (x, x) := by
          ext ⟨x, y⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
          exact ⟨fun ⟨⟨hx, _⟩, hxy⟩ ↦ ⟨x, hx, Prod.ext rfl hxy⟩,
            fun ⟨z, hz, heq⟩ ↦ by cases heq; exact ⟨⟨hz, hz⟩, rfl⟩⟩
        have hdiag_card : ((S ×ˢ S).filter fun p ↦ p.1 = p.2).card = 10 := by
          rw [hdiag, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), hS_card]
        omega
      calc 810 = 90 * 9 := rfl
        _ = ((S ×ˢ S).filter fun p ↦ p.1 ≠ p.2).card * 9 := by rw [hcard_off]
        _ = ∑ _p ∈ (S ×ˢ S).filter fun p ↦ p.1 ≠ p.2, 9 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ p ∈ (S ×ˢ S).filter fun p ↦ p.1 ≠ p.2, hammingDist p.1 p.2 := by
              refine Finset.sum_le_sum fun p hp ↦ ?_
              simp only [Finset.mem_filter, Finset.mem_product] at hp
              exact hS_dist p.1 hp.1.1 p.2 hp.1.2 hp.2
        _ ≤ ∑ p ∈ S ×ˢ S, hammingDist p.1 p.2 := Finset.sum_le_sum_of_subset hsub_off
    have hupp : ∑ p ∈ S ×ˢ S, hammingDist p.1 p.2 ≤ 792 := by
      have hswap : ∑ p ∈ S ×ˢ S, hammingDist p.1 p.2 =
          ∑ j : Fin 12, ((S ×ˢ S).filter fun p ↦ p.1 j ≠ p.2 j).card := by
        calc ∑ p ∈ S ×ˢ S, hammingDist p.1 p.2
            = ∑ p ∈ S ×ˢ S, ∑ j : Fin 12, if p.1 j ≠ p.2 j then 1 else 0 := by
                refine Finset.sum_congr rfl fun p _ ↦ ?_
                rw [hammingDist, Finset.card_filter]
          _ = ∑ j : Fin 12, ∑ p ∈ S ×ˢ S, if p.1 j ≠ p.2 j then 1 else 0 := Finset.sum_comm
          _ = ∑ j : Fin 12, ((S ×ˢ S).filter fun p ↦ p.1 j ≠ p.2 j).card := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Finset.card_filter]
      rw [hswap]
      calc ∑ j : Fin 12, ((S ×ˢ S).filter fun p ↦ p.1 j ≠ p.2 j).card
          ≤ ∑ _j : Fin 12, 66 := Finset.sum_le_sum fun j _ ↦ ternary_col_diff_pairs_le_66 hS_card j
        _ = 792 := by simp
    omega
  have hB_le_A : TauCeti.maxLinearCodeCard (ZMod 3) 12 9 ≤ TauCeti.maxHammingCodeCard 3 12 9 := by
    simpa [ZMod.card 3] using TauCeti.maxLinearCodeCard_le_maxHammingCodeCard (ZMod 3) 12 9
  have hcap9 : maxUniformPhaseCapacity (ZMod 3) 12 4 = 9 := by
    rw [maxUniformPhaseCapacity_eq_maxHammingCodeCard, ZMod.card 3,
      show 2 * 4 + 1 = 9 from rfl]
    omega
  have hB9_eq : TauCeti.maxLinearCodeCard (ZMod 3) 12 9 = 9 := by omega
  refine ⟨by omega, by decide, hcap9, hB9_eq, ?_⟩
  rintro ⟨S, _, hS_corr, hS_gt⟩
  let S_aff : Finset (Fin 12 → ZMod 3) := Finset.univ.filter (· ∈ U₉)
  have hSaff_card : S_aff.card = 9 := by
    let _ : Fintype U₉ := Fintype.ofFinite U₉
    have hcard_eq : S_aff.card = Fintype.card U₉ :=
      Finset.card_bij (fun x hx ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
        (fun ⟨x, hx⟩ _ ↦ ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
    rw [hcard_eq, ← Nat.card_eq_fintype_card, hU9_card]
  have hSaff_aff : IsAffineSupport S_aff := by
    rw [isAffineSupport_def]; refine ⟨0, U₉, ?_⟩; ext x; simp [S_aff]
  have hSaff_corr : Corrects (fourierSupportCode S_aff)
      (phaseErrorFamily (TauCeti.hammingBall (0 : Fin 12 → ZMod 3) 4)) :=
    (corrects_uniform_iff_pairwise_dist S_aff).mpr fun x hx y hy hne ↦
      hU9_dist x (Finset.mem_filter.mp hx).2 y (Finset.mem_filter.mp hy).2 hne
  have hlt := hS_gt S_aff hSaff_aff hSaff_corr
  have hS_le : S.card ≤ 9 := by
    have hd := (corrects_uniform_iff_pairwise_dist S).mp hS_corr
    have hle := TauCeti.card_le_maxHammingCodeCard hd (Fintype.card_fin 12) (ZMod.card 3)
    rw [show 2 * 4 + 1 = 9 from rfl] at hle
    omega
  omega

end StrictSeparationEvenCounterexample

/-! ### 3. Section 4.3 & Theorem 8.7(i) Table: `[16, 8, 5]_2` Linear Code of Size `256` -/

section SixteenTwoLinear256

private def qr16Masks : Fin 8 → ℕ :=
  ![0x7201, 0xe402, 0xf104, 0xdb08, 0x8f10, 0x2720, 0x4e40, 0x9c80]

private def qr16Gen : Matrix (Fin 8) (Fin 16) (ZMod 2) :=
  Matrix.of fun r j ↦ if (qr16Masks r).testBit j.val then 1 else 0

private def maskWord8 (m : ℕ) : Fin 8 → ZMod 2 :=
  fun i ↦ if m.testBit i.val then 1 else 0

private lemma qr16Gen_wt_block (b : Fin 16) :
    ∀ a : Fin 16, a.val + 16 * b.val ≠ 0 →
      5 ≤ hammingNorm (maskWord8 (a.val + 16 * b.val) ᵥ* qr16Gen) := by
  fin_cases b <;> decide

/-- Discrepancy in Section 4.3 (`main_quantum.tex:789-799`) and Theorem 8.7(i) Table
(`main_quantum.tex:1959-1963`): for `(n, t) = (16, 2)`, `t = 2` phase-error correction requires
minimum distance `2 * 2 + 1 = 5` (not `6`), and the shortened quadratic-residue `[16, 8, 5]_2`
linear code provides an affine spectral support of size `256` correcting all `t = 2` phase errors
(`256 ≤ TauCeti.maxLinearCodeCard (ZMod 2) 16 5`). -/
theorem errata_sixteen_two_affine_code_256 :
    256 ≤ TauCeti.maxLinearCodeCard (ZMod 2) 16 5 ∧
      ∃ S_aff : Finset (Fin 16 → ZMod 2),
        IsAffineSupport S_aff ∧
        S_aff.card = 256 ∧
        Corrects (fourierSupportCode S_aff)
          (phaseErrorFamily (TauCeti.hammingBall (0 : Fin 16 → ZMod 2) 2)) := by
  classical
  let U : TauCeti.LinearCode (ZMod 2) (Fin 16) := qr16Gen.generatedBy
  have hsys : ∀ r i : Fin 8, qr16Gen r (Fin.castLE (by decide : 8 ≤ 16) i) =
      if r = i then 1 else 0 := by decide
  have hinj : Function.Injective (fun u : Fin 8 → ZMod 2 ↦ u ᵥ* qr16Gen) := by
    intro u₁ u₂ heq; ext i
    have happ := congrFun heq (Fin.castLE (by decide : 8 ≤ 16) i)
    simpa [Matrix.vecMul, dotProduct, hsys] using happ
  have hU_card : Nat.card U = 256 := by
    let φ : (Fin 8 → ZMod 2) → U := fun u ↦ ⟨u ᵥ* qr16Gen,
      Matrix.mem_generatedBy_iff.mpr ⟨u, rfl⟩⟩
    have hbij : Function.Bijective φ :=
      ⟨fun u₁ u₂ h ↦ hinj (Subtype.ext_iff.mp h), fun ⟨x, hx⟩ ↦ by
        obtain ⟨u, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx; exact ⟨u, rfl⟩⟩
    rw [← Nat.card_eq_of_bijective φ hbij, Nat.card_eq_fintype_card,
      Fintype.card_fun, ZMod.card 2, Fintype.card_fin]
    rfl
  have hmask_surj : ∀ u : Fin 8 → ZMod 2, ∃ m : Fin 256, maskWord8 m.val = u := by
    let f : Fin 256 → (Fin 8 → ZMod 2) := fun m ↦ maskWord8 m.val
    have hfinj : Function.Injective f := by
      intro m₁ m₂ heq
      apply Fin.ext; apply Nat.eq_of_testBit_eq; intro i
      by_cases hi : i < 8
      · have h := congrFun heq ⟨i, hi⟩
        simp only [f, maskWord8] at h
        cases hm₁ : m₁.val.testBit i <;> cases hm₂ : m₂.val.testBit i <;>
          simp_all
      · have hge : 256 ≤ 2 ^ i :=
          (show 256 = 2 ^ 8 from rfl) ▸ Nat.pow_le_pow_right (by decide) (by omega)
        have h1 : m₁.val.testBit i = false := Nat.testBit_lt_two_pow (m₁.isLt.trans_le hge)
        have h2 : m₂.val.testBit i = false := Nat.testBit_lt_two_pow (m₂.isLt.trans_le hge)
        rw [h1, h2]
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hfinj, by simp [ZMod.card 2, Fintype.card_fin]⟩
    exact hbij.surjective
  have hU_dist : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → 5 ≤ hammingDist x y := by
    intro x hx y hy hne
    obtain ⟨u₁, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
    obtain ⟨u₂, rfl⟩ := Matrix.mem_generatedBy_iff.mp hy
    rw [hammingDist_comm, hammingDist_eq_hammingNorm, ← sub_eq_neg_add, ← Matrix.sub_vecMul]
    obtain ⟨m, hm⟩ := hmask_surj (u₁ - u₂)
    have hm_ne : m.val ≠ 0 := by
      intro h0; apply hne
      have hu0 : u₁ - u₂ = 0 := by rw [← hm, h0]; ext i; simp [maskWord8]
      rw [sub_eq_zero.mp hu0]
    rw [← hm]
    let a : Fin 16 := ⟨m.val % 16, Nat.mod_lt _ (by decide)⟩
    let b : Fin 16 := ⟨m.val / 16, by omega⟩
    have heq : a.val + 16 * b.val = m.val := Nat.mod_add_div m.val 16
    rw [← heq] at hm_ne ⊢
    exact qr16Gen_wt_block b a hm_ne
  have hB5 : 256 ≤ TauCeti.maxLinearCodeCard (ZMod 2) 16 5 :=
    hU_card ▸ TauCeti.natCard_le_maxLinearCodeCard hU_dist
  let S_aff : Finset (Fin 16 → ZMod 2) := Finset.univ.filter (· ∈ U)
  have hS_aff : IsAffineSupport S_aff := by
    rw [isAffineSupport_def]; refine ⟨0, U, ?_⟩; ext x; simp [S_aff]
  have hS_card : S_aff.card = 256 := by
    let _ : Fintype U := Fintype.ofFinite U
    have hc : S_aff.card = Fintype.card U :=
      Finset.card_bij (fun x hx ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
        (fun ⟨x, hx⟩ _ ↦ ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
    rw [hc, ← Nat.card_eq_fintype_card, hU_card]
  have hS_corr : Corrects (fourierSupportCode S_aff)
      (phaseErrorFamily (TauCeti.hammingBall (0 : Fin 16 → ZMod 2) 2)) :=
    (corrects_uniform_iff_pairwise_dist S_aff).mpr fun x hx y hy hne ↦
      hU_dist x (Finset.mem_filter.mp hx).2 y (Finset.mem_filter.mp hy).2 hne
  exact ⟨hB5, S_aff, hS_aff, hS_card, hS_corr⟩

end SixteenTwoLinear256

/-! ### 4. Section 4.4: Non-Existence of Two Pairwise-Nondegenerate Quadratic Forms on `𝔽₂^2` -/

/-- Counterexample to the literal phrasing in Section 4.4 (`main_quantum.tex:821-823`) that all
`2 ^ (m - 1)` forms in `𝒬` are individually nondegenerate: for `m = 2` (`G = Fin 2 → ZMod 2`),
there do not exist two functions `Q₁, Q₂ : (Fin 2 → ZMod 2) → ZMod 2` with `Q₁ 0 = Q₂ 0 = 0` such
that the polarizations of `Q₁`, `Q₂`, and `Q₁ + Q₂` all have trivial radical. -/
theorem errata_kerdock_all_nondegenerate_impossible_m2 :
    ¬ ∃ Q₁ Q₂ : (Fin 2 → ZMod 2) → ZMod 2,
        Q₁ 0 = 0 ∧ Q₂ 0 = 0 ∧
        (∀ u : Fin 2 → ZMod 2, (∀ v, Q₁ (u + v) + Q₁ u + Q₁ v = 0) → u = 0) ∧
        (∀ u : Fin 2 → ZMod 2, (∀ v, Q₂ (u + v) + Q₂ u + Q₂ v = 0) → u = 0) ∧
        (∀ u : Fin 2 → ZMod 2,
          (∀ v, (Q₁ + Q₂) (u + v) + (Q₁ + Q₂) u + (Q₁ + Q₂) v = 0) → u = 0) := by
  rintro ⟨Q₁, Q₂, hQ10, hQ20, h1, h2, h12⟩
  let e₀ : Fin 2 → ZMod 2 := ![1, 0]
  let e₁ : Fin 2 → ZMod 2 := ![0, 1]
  have hchar2 : ∀ x : ZMod 2, x + x = 0 := by decide
  have hB1 : Q₁ (e₀ + e₁) + Q₁ e₀ + Q₁ e₁ = 1 := by
    by_contra hne1
    have h0 : Q₁ (e₀ + e₁) + Q₁ e₀ + Q₁ e₁ = 0 := by
      generalize Q₁ (e₀ + e₁) + Q₁ e₀ + Q₁ e₁ = z at hne1 ⊢; revert z hne1; decide
    have he0 : e₀ = 0 := h1 e₀ fun v ↦ by
      have hv : v = 0 ∨ v = e₀ ∨ v = e₁ ∨ v = e₀ + e₁ := by revert v; decide
      rcases hv with rfl | rfl | rfl | rfl
      · rw [add_zero, hQ10, add_zero, hchar2]
      · have he₀e₀ : e₀ + e₀ = 0 := by decide
        rw [he₀e₀, hQ10, zero_add, hchar2]
      · exact h0
      · have he : e₀ + (e₀ + e₁) = e₁ := by decide
        rw [he]; revert h0
        generalize Q₁ (e₀ + e₁) = a; generalize Q₁ e₀ = b; generalize Q₁ e₁ = c
        revert a b c; decide
    exact (by decide : e₀ ≠ 0) he0
  have hB2 : Q₂ (e₀ + e₁) + Q₂ e₀ + Q₂ e₁ = 1 := by
    by_contra hne1
    have h0 : Q₂ (e₀ + e₁) + Q₂ e₀ + Q₂ e₁ = 0 := by
      generalize Q₂ (e₀ + e₁) + Q₂ e₀ + Q₂ e₁ = z at hne1 ⊢; revert z hne1; decide
    have he0 : e₀ = 0 := h2 e₀ fun v ↦ by
      have hv : v = 0 ∨ v = e₀ ∨ v = e₁ ∨ v = e₀ + e₁ := by revert v; decide
      rcases hv with rfl | rfl | rfl | rfl
      · rw [add_zero, hQ20, add_zero, hchar2]
      · have he₀e₀ : e₀ + e₀ = 0 := by decide
        rw [he₀e₀, hQ20, zero_add, hchar2]
      · exact h0
      · have he : e₀ + (e₀ + e₁) = e₁ := by decide
        rw [he]; revert h0
        generalize Q₂ (e₀ + e₁) = a; generalize Q₂ e₀ = b; generalize Q₂ e₁ = c
        revert a b c; decide
    exact (by decide : e₀ ≠ 0) he0
  have hQ120 : (Q₁ + Q₂) 0 = 0 := by simp [hQ10, hQ20]
  have hB12 : (Q₁ + Q₂) (e₀ + e₁) + (Q₁ + Q₂) e₀ + (Q₁ + Q₂) e₁ = 0 := by
    simp only [Pi.add_apply]
    calc Q₁ (e₀ + e₁) + Q₂ (e₀ + e₁) + (Q₁ e₀ + Q₂ e₀) + (Q₁ e₁ + Q₂ e₁)
        = (Q₁ (e₀ + e₁) + Q₁ e₀ + Q₁ e₁) + (Q₂ (e₀ + e₁) + Q₂ e₀ + Q₂ e₁) := by ring
      _ = 1 + 1 := by rw [hB1, hB2]
      _ = 0 := rfl
  have he0 : e₀ = 0 := h12 e₀ fun v ↦ by
    have hv : v = 0 ∨ v = e₀ ∨ v = e₁ ∨ v = e₀ + e₁ := by revert v; decide
    rcases hv with rfl | rfl | rfl | rfl
    · rw [add_zero, hQ120, add_zero, hchar2]
    · have he₀e₀ : e₀ + e₀ = 0 := by decide
      rw [he₀e₀, hQ120, zero_add, hchar2]
    · exact hB12
    · have he : e₀ + (e₀ + e₁) = e₁ := by decide
      rw [he]; revert hB12
      generalize (Q₁ + Q₂) (e₀ + e₁) = a; generalize (Q₁ + Q₂) e₀ = b; generalize (Q₁ + Q₂) e₁ = c
      revert a b c; decide
  exact (by decide : e₀ ≠ 0) he0

/-! ### 5. Section 6.2–6.3: Dual-Isolated Support Overlaps, Equal Rate & High-Noise Examples -/

section DualDomainErrata

private lemma starProjection_eq_self_of_mem_err {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {C : Submodule ℂ H} {u : H} (hu : u ∈ C) : C.starProjection u = u :=
  Submodule.eq_starProjection_of_mem_of_inner_eq_zero hu fun _ _ ↦ by
    rw [sub_self, inner_zero_left]

private lemma inner_starProjection_symm_err {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (C : Submodule ℂ H) (x y : H) : ⟪C.starProjection x, y⟫_ℂ = ⟪x, C.starProjection y⟫_ℂ := by
  have h1 := (Submodule.mem_orthogonal' C _).mp (Submodule.sub_starProjection_mem_orthogonal x) _
    (Submodule.starProjection_apply_mem C y)
  have h2 : ⟪C.starProjection x, y - C.starProjection y⟫_ℂ = 0 := by
    rw [← inner_conj_symm]
    simp [(Submodule.mem_orthogonal' C _).mp (Submodule.sub_starProjection_mem_orthogonal y) _
      (Submodule.starProjection_apply_mem C x)]
  rw [inner_sub_left, sub_eq_zero] at h1; rw [inner_sub_right, sub_eq_zero] at h2
  exact h2.trans h1.symm

private lemma kl_comp_of_inner_err {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [CompleteSpace H] {C : Submodule ℂ H}
    {E₁ E₂ : H →L[ℂ] H} {c : ℂ} (h : ∀ u ∈ C, ∀ v ∈ C, ⟪E₁ u, E₂ v⟫_ℂ = c * ⟪u, v⟫_ℂ) :
    C.starProjection.comp (E₁.adjoint.comp (E₂.comp C.starProjection)) = c • C.starProjection := by
  ext x : 1; refine ext_inner_right ℂ fun y ↦ ?_
  have hPx : C.starProjection x ∈ C := Submodule.starProjection_apply_mem C x
  have hPy : C.starProjection y ∈ C := Submodule.starProjection_apply_mem C y
  simp only [ContinuousLinearMap.comp_apply, smul_apply, inner_smul_left]
  rw [inner_starProjection_symm_err C, ContinuousLinearMap.adjoint_inner_left,
    ← inner_conj_symm (E₂ (C.starProjection x)) (E₁ (C.starProjection y)), h _ hPy _ hPx,
    map_mul, inner_conj_symm]
  congr 1
  rw [← inner_starProjection_symm_err C (C.starProjection x) y,
    starProjection_eq_self_of_mem_err hPx]

private noncomputable def repCode3 : Submodule ℂ (EuclideanSpace ℂ (Fin 3 → ZMod 2)) :=
  compSupportCode ({0, ![1, 1, 1]} : Finset (Fin 3 → ZMod 2))

private lemma repCode3_finrank : Module.finrank ℂ repCode3 = 2 := by
  have hlin : LinearIndependent ℂ
      (fun x : ({0, ![1, 1, 1]} : Finset (Fin 3 → ZMod 2)) ↦ compKet x.1) :=
    orthonormal_compKet.linearIndependent.comp Subtype.val Subtype.val_injective
  have hset : (Set.range fun x : ({0, ![1, 1, 1]} : Finset (Fin 3 → ZMod 2)) ↦ compKet x.1) =
      compKet '' (({0, ![1, 1, 1]} : Finset (Fin 3 → ZMod 2)) : Set (Fin 3 → ZMod 2)) := by
    ext ψ
    simp only [Set.mem_range, Subtype.exists, Set.mem_image, Finset.mem_coe, exists_prop]
  rw [repCode3, compSupportCode_def, ← hset, finrank_span_eq_card hlin, Fintype.card_coe]
  exact Finset.card_pair (by decide)

private lemma compKet_zero_in_fourierSupport_imp_univ {n : ℕ}
    {S_Z : Finset (Fin n → ZMod 2)}
    (h0 : compKet (0 : Fin n → ZMod 2) ∈ fourierSupportCode S_Z) :
    S_Z = Finset.univ := by
  ext s
  simp only [Finset.mem_univ, iff_true]
  by_contra hs
  have hin0 : ⟪fourierVec s, compKet (0 : Fin n → ZMod 2)⟫_ℂ = 0 := by
    rw [fourierSupportCode_def] at h0
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
      (fun c _ _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) h0
    rintro _ ⟨t, ht, rfl⟩
    rw [inner_fourierVec]
    have hne : s ≠ t := fun heq ↦ hs (heq ▸ Finset.mem_coe.mp ht)
    simp [hne]
  have hin_val : ⟪fourierVec s, compKet (0 : Fin n → ZMod 2)⟫_ℂ =
      star (fourierNormFactor (ZMod 2) n) := by
    rw [← inner_conj_symm, inner_compKet_left, starRingEnd_apply, fourierVec_apply,
      dotProduct_zero, AddChar.map_zero_eq_one, mul_one]
  rw [hin_val] at hin0
  have hfnz : fourierNormFactor (ZMod 2) n = 0 := star_eq_zero.mp hin0
  have hsq := fourierNormFactor_sq (F := ZMod 2) n
  rw [hfnz, zero_mul, ZMod.card 2] at hsq
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  exact (by exact_mod_cast hpos.ne' : ((2 : ℂ) ^ n) ≠ 0) (inv_eq_zero.mp hsq.symm)

private lemma repCode3_corrects_evenZ {Ω_X Ω_Z : Finset (Fin 3 → ZMod 2)}
    (hX : ∀ a₁ ∈ Ω_X, ∀ a₂ ∈ Ω_X, a₁ - a₂ ≠ ![1, 1, 1])
    (hZ : ∀ b ∈ Ω_Z, b ⬝ᵥ (![1, 1, 1] : Fin 3 → ZMod 2) = 0) :
    Corrects repCode3 (mixedErrorFamily Ω_X Ω_Z) := by
  rw [knill_laflamme_correction]
  intro p q
  refine ⟨if p.1 = q.1 then 1 else 0, kl_comp_of_inner_err fun u hu v hv ↦ ?_⟩
  have hspan_pauli : ∀ w ∈ repCode3,
      mixedErrorFamily Ω_X Ω_Z p w = bitOp p.1.1 w ∧
      mixedErrorFamily Ω_X Ω_Z q w = bitOp q.1.1 w := by
    intro w hw
    rw [repCode3, compSupportCode_def] at hw
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ ⟨by rw [map_add, map_add, hx.1, hy.1],
        by rw [map_add, map_add, hx.2, hy.2]⟩)
      (fun c x _ hx ↦ ⟨by rw [map_smul, map_smul, hx.1],
        by rw [map_smul, map_smul, hx.2]⟩) hw
    rintro _ ⟨x, hx, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · simp [pauliOp_apply]
    · simp only [mixedErrorFamily_apply, pauliOp_apply, phaseOp_compKet,
        hZ p.2.1 p.2.2, hZ q.2.1 q.2.2, AddChar.map_zero_eq_one, one_smul, and_self]
  rw [(hspan_pauli u hu).1, (hspan_pauli v hv).2]
  by_cases hpq : p.1 = q.1
  · rw [hpq]
    simp only [↓reduceIte, one_mul]
    have hadj := ContinuousLinearMap.adjoint_inner_right (bitOp (-q.1.1)) (bitOp q.1.1 u) v
    rw [bitOp_adjoint, neg_neg] at hadj
    have hcomp : bitOp (-q.1.1) (bitOp q.1.1 u) = u := by
      change ((bitOp (-q.1.1)).comp (bitOp q.1.1)) u = u
      rw [bitOp_comp_bitOp, neg_add_cancel, bitOp_zero]
      rfl
    rw [hcomp] at hadj
    exact hadj
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpq, zero_mul]
    have ha_ne : p.1.1 ≠ q.1.1 := fun h ↦ hpq (Subtype.ext h)
    rw [repCode3, compSupportCode_def] at hu
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add, inner_add_left, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [map_smul, inner_smul_left, hx, mul_zero]) hu
    rintro _ ⟨x, hx, rfl⟩
    rw [repCode3, compSupportCode_def] at hv
    refine Submodule.span_induction ?_ (by simp)
      (fun y₁ y₂ _ _ hy₁ hy₂ ↦ by rw [map_add, inner_add_right, hy₁, hy₂, add_zero])
      (fun c y _ hy ↦ by rw [map_smul, inner_smul_right, hy, mul_zero]) hv
    rintro _ ⟨y, hy, rfl⟩
    rw [bitOp_compKet, bitOp_compKet, inner_compKet]
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    have hsub_zmod2 : ∀ a b : ZMod 2, a = 1 + b → a - b = 1 := by decide
    have hne_sum : x + p.1.1 ≠ y + q.1.1 := by
      intro heq
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact ha_ne (by simpa using heq)
      · apply hX p.1.1 p.1.2 q.1.1 q.1.2
        ext i
        have hi : p.1.1 i = 1 + q.1.1 i := by
          have h0 := congrFun heq i
          have h1 : (![1, 1, 1] : Fin 3 → ZMod 2) i = 1 := by fin_cases i <;> rfl
          simpa [h1] using h0
        rw [Pi.sub_apply, hsub_zmod2 _ _ hi]
        fin_cases i <;> rfl
      · apply hX q.1.1 q.1.2 p.1.1 p.1.2
        ext i
        have hi : q.1.1 i = 1 + p.1.1 i := by
          have h0 := (congrFun heq i).symm
          have h1 : (![1, 1, 1] : Fin 3 → ZMod 2) i = 1 := by fin_cases i <;> rfl
          simpa [h1] using h0
        rw [Pi.sub_apply, hsub_zmod2 _ _ hi]
        fin_cases i <;> rfl
      · exact ha_ne (add_left_cancel heq)
    simp [hne_sum]

private lemma compSupportCode_isDualIsolated_univ {n : ℕ} (S_X : Finset (Fin n → ZMod 2)) :
    IsDualIsolated (compSupportCode S_X) S_X Finset.univ := by
  rw [isDualIsolated_def]
  refine ⟨le_rfl, fun ψ _ ↦ ?_⟩
  rw [← fourierBasis.sum_repr ψ]
  refine Submodule.sum_mem _ fun s _ ↦ ?_
  rw [fourierBasis_apply]
  exact Submodule.smul_mem _ _ (fourierVec_mem_fourierSupportCode (Finset.mem_univ s))

/-- Counterexample to the intermediate proof claim of Theorem 6.3
(`main_quantum.tex:1270-1274`): on `Fin 3 → ZMod 2`, the `2`-dimensional repetition code `repCode3`
is dual-isolated and exactly corrects `mixedErrorFamily Ω_X Ω_Z` for `Ω_X = E_1` (`|Ω_X| = 4`) and
`Ω_Z = {000, 011}` (`|Ω_Z| = 2`), yet for **every** Fourier support `S_Z` satisfying
`IsDualIsolated repCode3 S_X S_Z` one has `S_Z = Finset.univ` and
`Ω_Z.card * S_Z.card = 16 > 8 = 2 ^ 3` (even though Theorem 6.3's conclusion
`K * Ω_Z.card = 4 ≤ 8` holds). -/
theorem errata_minimal_support_packing_counterexample :
    ∃ (C : Submodule ℂ (EuclideanSpace ℂ (Fin 3 → ZMod 2)))
      (S_X₀ Ω_X Ω_Z : Finset (Fin 3 → ZMod 2)),
      Module.finrank ℂ C = 2 ∧
      Ω_X.card = 4 ∧
      Ω_Z.card = 2 ∧
      IsDualIsolated C S_X₀ Finset.univ ∧
      Corrects C (mixedErrorFamily Ω_X Ω_Z) ∧
      ∀ S_X S_Z : Finset (Fin 3 → ZMod 2),
        IsDualIsolated C S_X S_Z →
        S_Z = Finset.univ ∧
        ¬ (Ω_Z.card * S_Z.card ≤ (Fintype.card (ZMod 2)) ^ 3) := by
  let S_X₀ : Finset (Fin 3 → ZMod 2) := {0, ![1, 1, 1]}
  let Ω_X : Finset (Fin 3 → ZMod 2) := TauCeti.hammingBall (0 : Fin 3 → ZMod 2) 1
  let Ω_Z : Finset (Fin 3 → ZMod 2) := {0, ![0, 1, 1]}
  have hdual₀ : IsDualIsolated repCode3 S_X₀ Finset.univ := compSupportCode_isDualIsolated_univ S_X₀
  have hcorr : Corrects repCode3 (mixedErrorFamily Ω_X Ω_Z) := by
    refine repCode3_corrects_evenZ ?_ ?_
    · intro a₁ ha₁ a₂ ha₂
      rw [TauCeti.mem_hammingBall, hammingDist_zero_left] at ha₁ ha₂
      revert a₁ a₂ ha₁ ha₂; decide
    · intro b hb; revert b hb; decide
  have hcardX : Ω_X.card = 4 := by
    change (TauCeti.hammingBall (0 : Fin 3 → ZMod 2) 1).card = 4
    rw [TauCeti.card_hammingBall, ZMod.card 2, Fintype.card_fin, TauCeti.hammingBallVolume_def]
    decide
  have hcardZ : Ω_Z.card = 2 := by decide
  refine ⟨repCode3, S_X₀, Ω_X, Ω_Z, repCode3_finrank, hcardX, hcardZ, hdual₀, hcorr, ?_⟩
  intro S_X S_Z hdual
  rw [isDualIsolated_def] at hdual
  have hSZ_univ : S_Z = Finset.univ :=
    compKet_zero_in_fourierSupport_imp_univ (hdual.2 (compKet_mem_compSupportCode (by simp)))
  refine ⟨hSZ_univ, ?_⟩
  rw [hSZ_univ, ZMod.card 2, hcardZ, Finset.card_univ, Fintype.card_fun, ZMod.card 2,
    Fintype.card_fin]
  decide

/-- Counterexample to the strict inequality `R < 1 - γ_Z` claimed in Corollary 6.5
(`main_quantum.tex:1322-1326, 1342-1349`) when `|Ω_X| ≤ |Ω_Z|`
(`γ_X ≤ γ_Z`): on `Fin 3 → ZMod 2`, `repCode3` (`K = 2`) is dual-isolated, corrects `Ω_X = {0, 100}`
(`|Ω_X| = 2 > 1`) and `Ω_Z = {000, 011, 101, 110}` (`|Ω_Z| = 4`), and satisfies exact equality
`log_2 K / 3 = 1 / 3 = 1 - log_2 |Ω_Z| / 3`. -/
theorem errata_strict_dual_penalty_equal_rate_counterexample :
    ∃ (C : Submodule ℂ (EuclideanSpace ℂ (Fin 3 → ZMod 2)))
      (S_X S_Z Ω_X Ω_Z : Finset (Fin 3 → ZMod 2)),
      Module.finrank ℂ C = 2 ∧
      2 ≤ Ω_X.card ∧
      2 ≤ Ω_Z.card ∧
      IsDualIsolated C S_X S_Z ∧
      Corrects C (mixedErrorFamily Ω_X Ω_Z) ∧
      Real.logb 2 (Module.finrank ℂ C) / 3 = 1 - Real.logb 2 Ω_Z.card / 3 := by
  let S_X : Finset (Fin 3 → ZMod 2) := {0, ![1, 1, 1]}
  let Ω_X : Finset (Fin 3 → ZMod 2) := {0, ![1, 0, 0]}
  let Ω_Z : Finset (Fin 3 → ZMod 2) := {0, ![0, 1, 1], ![1, 0, 1], ![1, 1, 0]}
  have hdual : IsDualIsolated repCode3 S_X Finset.univ := compSupportCode_isDualIsolated_univ S_X
  have hcorr : Corrects repCode3 (mixedErrorFamily Ω_X Ω_Z) := by
    refine repCode3_corrects_evenZ ?_ ?_
    · intro a₁ ha₁ a₂ ha₂; revert a₁ a₂ ha₁ ha₂; decide
    · intro b hb; revert b hb; decide
  have hcardZ : Ω_Z.card = 4 := by decide
  refine ⟨repCode3, S_X, Finset.univ, Ω_X, Ω_Z, repCode3_finrank, by decide, by decide, hdual,
    hcorr, ?_⟩
  rw [repCode3_finrank, hcardZ]
  have hl2 : Real.logb 2 (2 : ℕ) = 1 := by simp
  have hl4 : Real.logb 2 (4 : ℕ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    norm_num
  rw [hl2, hl4]
  ring

/-- Counterexample to Theorem 6.6 (`main_quantum.tex:1376-1403`)
without the support non-collision hypothesis of Theorem 6.2: for `δ_X = δ_Z = 1 / 3 ∈ [0, 1 / 2]`
over `F = ZMod 2`, the nontrivial dual-isolated family `C n = compSupportCode {0}` (`C n ≠ ⊥`,
`Module.finrank ℂ (C n) = 1`) exactly corrects uniform `⌊(1 / 3) * n⌋₊`-bit and
`⌊(1 / 3) * n⌋₊`-phase errors for every `n`, violates `|S_Z| * |E_{t_Z}| ≤ 2 ^ n` even for its
unique minimal Fourier support `S_Z = Finset.univ` for every `n ≥ 3`, and satisfies
`1 - H_2(1 / 3) - H_2(1 / 3) < 0 = limsup_{n → ∞} (log_2 (dim C_n) / n)`. -/
theorem errata_rate_tradeoff_without_noncollision_counterexample :
    let δ : ℝ := 1 / 3
    let C : (n : ℕ) → Submodule ℂ (EuclideanSpace ℂ (Fin n → ZMod 2)) :=
      fun n ↦ compSupportCode ({0} : Finset (Fin n → ZMod 2))
    δ ∈ Set.Icc (0 : ℝ) (1 - 1 / (Fintype.card (ZMod 2) : ℝ)) ∧
      (∀ n : ℕ, C n ≠ ⊥ ∧
        IsDualIsolated (C n) ({0} : Finset (Fin n → ZMod 2)) Finset.univ ∧
        Corrects (C n)
          (mixedErrorFamily (TauCeti.hammingBall (0 : Fin n → ZMod 2) ⌊δ * n⌋₊)
            (TauCeti.hammingBall (0 : Fin n → ZMod 2) ⌊δ * n⌋₊))) ∧
      (∀ (n : ℕ), 3 ≤ n → ∀ S_X S_Z : Finset (Fin n → ZMod 2),
        IsDualIsolated (C n) S_X S_Z →
        ¬ (S_Z.card * (TauCeti.hammingBall (0 : Fin n → ZMod 2) ⌊δ * n⌋₊).card ≤ 2 ^ n)) ∧
      1 - Real.qaryEntropyBase 2 δ - Real.qaryEntropyBase 2 δ <
        Filter.limsup (fun n : ℕ ↦ Real.logb 2 (Module.finrank ℂ (C n)) / n) Filter.atTop := by
  intro δ C
  have hδ : δ ∈ Set.Icc (0 : ℝ) (1 - 1 / (Fintype.card (ZMod 2) : ℝ)) := by
    rw [ZMod.card 2]; refine ⟨by norm_num [δ], by norm_num [δ]⟩
  have hC_rk : ∀ n : ℕ, Module.finrank ℂ (C n) = 1 := fun n ↦ by
    have hnz : compKet (0 : Fin n → ZMod 2) ≠ 0 := by
      intro h0
      have h1 := norm_compKet (0 : Fin n → ZMod 2)
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1
    change Module.finrank ℂ (compSupportCode ({0} : Finset (Fin n → ZMod 2))) = 1
    rw [compSupportCode_def, Finset.coe_singleton, Set.image_singleton]
    exact finrank_span_singleton (K := ℂ) hnz
  refine ⟨hδ, fun n ↦ ?_, fun n hn S_X S_Z hdual ↦ ?_, ?_⟩
  · refine ⟨fun hbot ↦ by have hr := hC_rk n; rw [hbot, finrank_bot] at hr; omega,
      compSupportCode_isDualIsolated_univ _, ?_⟩
    · rw [knill_laflamme_correction]
      intro p q
      refine ⟨if p.1 = q.1 then 1 else 0, kl_comp_of_inner_err fun u hu v hv ↦ ?_⟩
      have hact : ∀ (r : TauCeti.hammingBall (0 : Fin n → ZMod 2) ⌊δ * n⌋₊ ×
          TauCeti.hammingBall (0 : Fin n → ZMod 2) ⌊δ * n⌋₊)
          (w : EuclideanSpace ℂ (Fin n → ZMod 2)),
          w ∈ C n → mixedErrorFamily _ _ r w = bitOp r.1.1 w := by
        intro r w hw
        change w ∈ compSupportCode ({0} : Finset (Fin n → ZMod 2)) at hw
        rw [compSupportCode_def] at hw
        refine Submodule.span_induction ?_ (by simp)
          (fun x y _ _ hx hy ↦ by rw [map_add, map_add, hx, hy])
          (fun c x _ hx ↦ by rw [map_smul, map_smul, hx]) hw
        rintro _ ⟨x, hx, rfl⟩
        simp only [Finset.mem_coe, Finset.mem_singleton] at hx
        subst hx
        simp [pauliOp_apply]
      rw [hact p u hu, hact q v hv]
      change u ∈ compSupportCode ({0} : Finset (Fin n → ZMod 2)) at hu
      change v ∈ compSupportCode ({0} : Finset (Fin n → ZMod 2)) at hv
      rw [compSupportCode_def, Finset.coe_singleton, Set.image_singleton,
        Submodule.mem_span_singleton] at hu hv
      rcases hu with ⟨c₁, rfl⟩
      rcases hv with ⟨c₂, rfl⟩
      rw [map_smul, map_smul, inner_smul_left, inner_smul_right, inner_smul_left,
        inner_smul_right, bitOp_compKet, bitOp_compKet, zero_add, zero_add, inner_compKet,
        inner_compKet]
      by_cases hpq : p.1 = q.1
      · simp [hpq]
      · have hne : p.1.1 ≠ q.1.1 := fun h ↦ hpq (Subtype.ext h)
        simp [hpq, hne]
  · rw [isDualIsolated_def] at hdual
    have hSZ : S_Z = Finset.univ :=
      compKet_zero_in_fourierSupport_imp_univ (hdual.2 (compKet_mem_compSupportCode (by simp)))
    rw [hSZ, Finset.card_univ, Fintype.card_fun, ZMod.card 2, Fintype.card_fin]
    have ht1 : 1 ≤ ⌊δ * n⌋₊ := by
      refine Nat.le_floor ?_
      have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
      norm_num [δ]; linarith
    have he₀_ne : (fun i : Fin n ↦ if i.val = 0 then (1 : ZMod 2) else 0) ≠ 0 := by
      intro h0
      have h1 := congrFun h0 ⟨0, by omega⟩
      simp at h1
    have hball2 : 2 ≤ (TauCeti.hammingBall (0 : Fin n → ZMod 2) ⌊δ * n⌋₊).card := by
      let e₀ : Fin n → ZMod 2 := fun i ↦ if i.val = 0 then 1 else 0
      have hsub : ({0, e₀} : Finset (Fin n → ZMod 2)) ⊆
          TauCeti.hammingBall (0 : Fin n → ZMod 2) ⌊δ * n⌋₊ := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rw [TauCeti.mem_hammingBall, hammingDist_zero_left]
        rcases hv with rfl | rfl
        · simp
        · have hle1 : hammingNorm e₀ ≤ 1 := by
            let i₀ : Fin n := ⟨0, by omega⟩
            have hsub1 : (Finset.univ.filter fun i : Fin n ↦ e₀ i ≠ 0) ⊆ {i₀} := by
              intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, e₀] at hi
              rw [Finset.mem_singleton]
              ext
              by_contra hi0
              exact hi (ite_eq_right_iff.mpr fun h ↦ absurd h hi0)
            exact (Finset.card_le_card hsub1).trans_eq (Finset.card_singleton i₀)
          omega
      calc 2 = ({0, e₀} : Finset (Fin n → ZMod 2)).card := (Finset.card_pair he₀_ne.symm).symm
        _ ≤ (TauCeti.hammingBall (0 : Fin n → ZMod 2) ⌊δ * n⌋₊).card := Finset.card_le_card hsub
    have hpow_pos : 0 < 2 ^ n := by positivity
    nlinarith
  · have hlim0 : (fun n : ℕ ↦ Real.logb 2 (Module.finrank ℂ (C n)) / n) = fun _ ↦ 0 := by
      ext n; rw [hC_rk n]; simp
    rw [hlim0, Filter.limsup_const]
    have hgt : (1 / 2 : ℝ) < Real.qaryEntropyBase 2 δ := by
      rw [Real.qaryEntropyBase_eq_logb]
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h89 : Real.log ((2 : ℝ) ^ (3 : ℕ)) < Real.log ((3 : ℝ) ^ (2 : ℕ)) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      rw [Real.log_pow, Real.log_pow] at h89
      norm_num at h89
      have hl1 : Real.logb 2 ((2 : ℝ) - 1) = 0 := by norm_num
      have hl13 : Real.logb 2 (1 / 3 : ℝ) = -Real.logb 2 3 := by
        rw [Real.logb, Real.logb, one_div, Real.log_inv, neg_div]
      have hl23 : Real.logb 2 (1 - (1 / 3 : ℝ)) = 1 - Real.logb 2 3 := by
        rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, Real.logb_div (by norm_num) (by norm_num),
          Real.logb_self_eq_one (by norm_num)]
      simp only [δ, Nat.cast_ofNat]
      rw [hl1, hl13, hl23]
      have h32 : (3 / 2 : ℝ) < Real.logb 2 3 := by
        rw [Real.logb, lt_div_iff₀ hlog2_pos]
        linarith
      linarith
    linarith

end DualDomainErrata

/-! ### 6. Section 8.4, Remark 8.6: `D_unif` Subspace -/

/-- Counterexample to the prose claim in Remark 8.6
(`main_quantum.tex:1899-1903`) that for `n = 8, t = 1` over `ZMod 2`,
`D_unif = E_2 \ {0}` contains no additive subspace of positive dimension: the `2`-dimensional
subspace `W = span{e_0, e_1} ≤ Fin 8 → ZMod 2` has `Module.finrank (ZMod 2) W = 2` and satisfies
`(W : Set _) \ {0} ⊆ noiseDiffSet (TauCeti.hammingBall (0 : Fin 8 → ZMod 2) 1)`, so
`HasPositiveNoiseSubspace (TauCeti.hammingBall (0 : Fin 8 → ZMod 2) 1)` holds and
`HasNoPositiveSubspace (TauCeti.hammingBall (0 : Fin 8 → ZMod 2) 1)` is false. -/
theorem errata_uniform_diff_contains_two_dim_subspace :
    HasPositiveNoiseSubspace (TauCeti.hammingBall (0 : Fin 8 → ZMod 2) 1) ∧
      ¬ HasNoPositiveSubspace (TauCeti.hammingBall (0 : Fin 8 → ZMod 2) 1) ∧
      ∃ W : Submodule (ZMod 2) (Fin 8 → ZMod 2),
        Module.finrank (ZMod 2) W = 2 ∧
        (W : Set (Fin 8 → ZMod 2)) \ {0} ⊆
          noiseDiffSet (TauCeti.hammingBall (0 : Fin 8 → ZMod 2) 1) := by
  let e₀ : Fin 8 → ZMod 2 := ![1, 0, 0, 0, 0, 0, 0, 0]
  let e₁ : Fin 8 → ZMod 2 := ![0, 1, 0, 0, 0, 0, 0, 0]
  let v : Fin 2 → (Fin 8 → ZMod 2) := ![e₀, e₁]
  let W : Submodule (ZMod 2) (Fin 8 → ZMod 2) := Submodule.span (ZMod 2) (Set.range v)
  have hli : LinearIndependent (ZMod 2) v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, v, e₀, e₁,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_one, mul_zero, add_zero,
      zero_add] at h0 h1
    fin_cases i
    · exact h0
    · exact h1
  have hrk : Module.finrank (ZMod 2) W = 2 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hsub : (W : Set (Fin 8 → ZMod 2)) \ {0} ⊆
      noiseDiffSet (TauCeti.hammingBall (0 : Fin 8 → ZMod 2) 1) := by
    rintro x ⟨hxW, hx0⟩
    change x ∈ W at hxW
    rw [Submodule.mem_span_range_iff_exists_fun] at hxW
    rcases hxW with ⟨c, rfl⟩
    rw [noiseDiffSet_def, hammingBall_zero_sub_hammingBall_zero, Set.mem_sdiff, Finset.mem_coe,
      TauCeti.mem_hammingBall, hammingDist_zero_left]
    refine ⟨?_, hx0⟩
    have hrew : ∑ i : Fin 2, c i • v i = c 0 • e₀ + c 1 • e₁ := Fin.sum_univ_two _
    rw [hrew]
    have hc0 : c 0 = 0 ∨ c 0 = 1 := by generalize c 0 = z; revert z; decide
    have hc1 : c 1 = 0 ∨ c 1 = 1 := by generalize c 1 = z; revert z; decide
    rcases hc0 with h0 | h0 <;> rcases hc1 with h1 | h1 <;> rw [h0, h1] <;> decide
  have hpos : HasPositiveNoiseSubspace (TauCeti.hammingBall (0 : Fin 8 → ZMod 2) 1) := by
    rw [hasPositiveNoiseSubspace_def]
    exact ⟨W, by omega, hsub⟩
  have hno : ¬ HasNoPositiveSubspace (TauCeti.hammingBall (0 : Fin 8 → ZMod 2) 1) := by
    rw [(disp_or_subspace_dichotomy (TauCeti.hammingBall (0 : Fin 8 → ZMod 2) 1)).1]
    exact not_not.mpr hpos
  exact ⟨hpos, hno, W, hrk, hsub⟩

/-! ### 7. Section 4.4: Kerdock Set Boundary at `m = 2` (`k = 1`) -/

/-- Counterexample to universal non-affinity and linear separation of the Kerdock set for all even
`m ≥ 2` (`main_quantum.tex:816, 844-845, 871-874`): at `k = 1` (`m = 2`, block length `2 ^ 2 = 4`),
`kerdockCodeSet hk` has cardinality `16 = 2 ^ 4`, equals `Finset.univ : Finset (Fin 4 → ZMod 2)`,
satisfies `IsAffineSupport`, has minimum Hamming distance `1` (`2 ^ (2 - 1) - 2 ^ 0 = 1`), and
merely matches the linear code optimum `TauCeti.maxLinearCodeCard (ZMod 2) 4 1 = 16`. -/
theorem errata_kerdock_m2_affine_counterexample :
    let hk : 1 ≤ 1 := le_rfl
    (kerdockCodeSet hk).card = 16 ∧
      kerdockCodeSet hk = Finset.univ ∧
      IsAffineSupport (kerdockCodeSet hk) ∧
      (kerdockCodeSet hk : Set (Fin 4 → ZMod 2)).hammingMinDist = 1 ∧
      TauCeti.maxLinearCodeCard (ZMod 2) 4 1 = 16 := by
  intro hk
  have hcard : (kerdockCodeSet hk).card = 16 := by
    simpa using card_kerdockCodeSet hk
  have huniv : kerdockCodeSet hk = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true]
    by_contra hx
    have hle := Finset.card_le_univ (insert x (kerdockCodeSet hk))
    rw [Finset.card_insert_of_notMem hx, hcard, Fintype.card_fun, ZMod.card 2,
      Fintype.card_fin] at hle
    omega
  have haff : IsAffineSupport (kerdockCodeSet hk) := by
    rw [isAffineSupport_def, huniv]
    exact ⟨0, (⊤ : TauCeti.LinearCode (ZMod 2) (Fin 4)), by ext x; simp⟩
  have hdist : (kerdockCodeSet hk : Set (Fin 4 → ZMod 2)).hammingMinDist = 1 := by
    simpa using hammingMinDist_kerdockCodeSet hk
  have hlin : TauCeti.maxLinearCodeCard (ZMod 2) 4 1 = 16 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨U, _, hU_card⟩ :=
        TauCeti.exists_linearCode_natCard_eq_maxLinearCodeCard (ZMod 2) 4 1
      rw [← hU_card]
      let _ : Fintype U := Fintype.ofFinite U
      have hle : Nat.card U ≤ Nat.card (Fin 4 → ZMod 2) := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_subtype_le (fun x : Fin 4 → ZMod 2 ↦ x ∈ U)
      simpa [Nat.card_eq_fintype_card, ZMod.card 2] using hle
    · have htop_card : Nat.card (⊤ : TauCeti.LinearCode (ZMod 2) (Fin 4)) = 16 := by
        rw [Nat.card_congr (Submodule.topEquiv (R := ZMod 2)
          (M := Fin 4 → ZMod 2)).toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun,
          ZMod.card 2, Fintype.card_fin]
        norm_num
      have htop_dist : ∀ x ∈ (⊤ : TauCeti.LinearCode (ZMod 2) (Fin 4)),
          ∀ y ∈ (⊤ : TauCeti.LinearCode (ZMod 2) (Fin 4)), x ≠ y → 1 ≤ hammingDist x y :=
        fun _ _ _ _ hne ↦ hammingDist_pos.mpr hne
      calc 16 = Nat.card (⊤ : TauCeti.LinearCode (ZMod 2) (Fin 4)) := htop_card.symm
        _ ≤ TauCeti.maxLinearCodeCard (ZMod 2) 4 1 :=
          TauCeti.natCard_le_maxLinearCodeCard htop_dist
  exact ⟨hcard, huniv, haff, hdist, hlin⟩

end Papers.arxiv_2603_22336
