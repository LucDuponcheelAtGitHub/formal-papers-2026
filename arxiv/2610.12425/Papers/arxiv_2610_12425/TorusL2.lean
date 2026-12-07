module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain-Sol Sznitman, Klaus Widmayer, "On
   Large Drift Enhancement for the Relaxation Time of Averages", arXiv:2610.12425,
   https://arxiv.org/abs/2610.12425v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Zero-Average `L²(𝕋²)` and Real Trigonometric Hilbert Basis

Constructs the canonical tori `𝕋¹ = ℝ / 2πℤ`, `𝕋² = 𝕋¹ × 𝕋¹`, `𝕋³ = 𝕋¹ × 𝕋²` with normalized Haar
probability measures `haarTorus1` and `haarTorus2`, the closed zero-average subspace
`L2ZeroTorus2 = L²_0(𝕋²; ℝ)`, the positive frequency half-space `IsPosFreq2` with energy-ordered
shell enumeration `freq2 : ℕ → ℤ × ℤ`, and the real trigonometric orthonormal Hilbert basis
`torus2FourierBasis : HilbertBasis ℕ ℝ L2ZeroTorus2` (density proved via Stone–Weierstrass on
`C(𝕋², ℂ)` and `ContinuousMap.toLp_denseRange`).

## Main declarations

- `Papers.arxiv_2610_12425.Torus1`, `Torus2`, `Torus3`: canonical tori `(ℝ / 2πℤ)^d`.
- `Papers.arxiv_2610_12425.haarTorus1`, `haarTorus2`, `L2Torus2`, `L2ZeroTorus2Submodule`,
  `L2ZeroTorus2`: normalized Haar measures and zero-average Hilbert space `L²_0(𝕋²; ℝ)`.
- `Papers.arxiv_2610_12425.IsPosFreq2`, `Shell2`, `shellIndex2`, `freq2`: positive half-space
  frequency enumeration ordered by `|k|²`.
- `Papers.arxiv_2610_12425.cosModeFun`, `sinModeFun`, `cosModeLp`, `sinModeLp`, `cosModeZero`,
  `sinModeZero`, `torus2BasisVec`, `torus2FourierBasis`: real trigonometric orthonormal Hilbert
  basis of `L²_0(𝕋²; ℝ)`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Topology MeasureTheory
open scoped InnerProductSpace Real ComplexConjugate

namespace Papers.arxiv_2610_12425

/-! ### Canonical Tori `𝕋¹`, `𝕋²`, `𝕋³` and `L²_0(𝕋²)` -/

/-- The one-dimensional torus `𝕋¹ = ℝ / 2πℤ`. -/
abbrev Torus1 : Type := AddCircle (2 * Real.pi)

/-- The two-dimensional torus `𝕋² = (ℝ / 2πℤ)²`. -/
abbrev Torus2 : Type := Torus1 × Torus1

/-- The three-dimensional torus `𝕋³ = 𝕋¹ × 𝕋²`. -/
abbrev Torus3 : Type := Torus1 × Torus2

local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Normalized Haar probability measure on `𝕋¹`. -/
def haarTorus1 : Measure Torus1 := AddCircle.haarAddCircle

/-- Normalized Haar probability measure on `𝕋² = 𝕋¹ × 𝕋¹`. -/
def haarTorus2 : Measure Torus2 := haarTorus1.prod haarTorus1

local instance instIsProbabilityMeasureHaarTorus1 : IsProbabilityMeasure haarTorus1 :=
  inferInstanceAs (IsProbabilityMeasure (AddCircle.haarAddCircle : Measure Torus1))

local instance instIsProbabilityMeasureHaarTorus2 : IsProbabilityMeasure haarTorus2 :=
  inferInstanceAs (IsProbabilityMeasure (haarTorus1.prod haarTorus1))

lemma isProbabilityMeasure_haarTorus1 : IsProbabilityMeasure haarTorus1 :=
  instIsProbabilityMeasureHaarTorus1

lemma isProbabilityMeasure_haarTorus2 : IsProbabilityMeasure haarTorus2 :=
  instIsProbabilityMeasureHaarTorus2

/-- The real Hilbert space `L²(𝕋²; ℝ)` with respect to `haarTorus2`. -/
abbrev L2Torus2 : Type := Lp ℝ 2 haarTorus2

/-- The constant function `1` in `L²(𝕋²; ℝ)`. -/
def constOneL2 : L2Torus2 :=
  (ContinuousMap.const Torus2 (1 : ℝ)).toLp 2 haarTorus2 ℝ

/-- The closed subspace `L²_0(𝕋²; ℝ)` of zero-average `L²` functions on `𝕋²`. -/
def L2ZeroTorus2Submodule : Submodule ℝ L2Torus2 :=
  LinearMap.ker (innerSL ℝ constOneL2 : L2Torus2 →L[ℝ] ℝ).toLinearMap

lemma mem_L2ZeroTorus2Submodule_iff (f : L2Torus2) :
    f ∈ L2ZeroTorus2Submodule ↔ ∫ p : Torus2, f p ∂haarTorus2 = 0 := by
  change (innerSL ℝ constOneL2 : L2Torus2 →L[ℝ] ℝ).toLinearMap f = 0 ↔ _
  rw [ContinuousLinearMap.coe_coe, innerSL_apply_apply, L2.inner_def]
  have h1 : constOneL2 =ᵐ[haarTorus2] fun _ ↦ (1 : ℝ) :=
    ContinuousMap.coeFn_toLp haarTorus2 (ContinuousMap.const Torus2 (1 : ℝ))
  have hint :
      ∫ p : Torus2, inner ℝ (constOneL2 p) (f p) ∂haarTorus2 =
        ∫ p : Torus2, f p ∂haarTorus2 := by
    refine integral_congr_ae (h1.mono fun p hp ↦ ?_)
    simp [hp]
  rw [hint]

lemma isClosed_L2ZeroTorus2Submodule : IsClosed (L2ZeroTorus2Submodule : Set L2Torus2) :=
  (isClosed_singleton : IsClosed ({0} : Set ℝ)).preimage
    (innerSL ℝ constOneL2 : L2Torus2 →L[ℝ] ℝ).continuous

/-- The zero-average real Hilbert space `L²_0(𝕋²; ℝ)` as a subtype of `L²(𝕋²; ℝ)`. -/
abbrev L2ZeroTorus2 : Type := ↥L2ZeroTorus2Submodule

local instance instCompleteSpaceL2ZeroTorus2 : CompleteSpace L2ZeroTorus2 :=
  isClosed_L2ZeroTorus2Submodule.completeSpace_coe

/-! ### Positive Frequency Half-Space and Energy-Ordered Shell Enumeration -/

/-- Positive frequency half-space in `ℤ² \ {(0, 0)}` avoiding double-counting `k` and `-k`. -/
@[expose] def IsPosFreq2 (k : ℤ × ℤ) : Prop :=
  0 < k.1 ∨ (k.1 = 0 ∧ 0 < k.2)

/-- Decidability instance for `IsPosFreq2`. -/
local instance instDecidableIsPosFreq2 (k : ℤ × ℤ) : Decidable (IsPosFreq2 k) :=
  inferInstanceAs (Decidable (0 < k.1 ∨ (k.1 = 0 ∧ 0 < k.2)))

lemma isPosFreq2_ne_zero {k : ℤ × ℤ} (hk : IsPosFreq2 k) : k ≠ (0, 0) := by
  intro h0; rcases hk with hk1 | ⟨_, hk2⟩ <;> simp_all

lemma isPosFreq2_add {j k : ℤ × ℤ} (hj : IsPosFreq2 j) (hk : IsPosFreq2 k) :
    IsPosFreq2 (j + k) := by
  rcases hj with hj1 | ⟨hj1, hj2⟩ <;> rcases hk with hk1 | ⟨hk1, hk2⟩
  · exact Or.inl (by simp [Prod.fst_add]; omega)
  · exact Or.inl (by simp [Prod.fst_add]; omega)
  · exact Or.inl (by simp [Prod.fst_add]; omega)
  · exact Or.inr ⟨by simp [Prod.fst_add, hj1, hk1], by simp [Prod.snd_add]; omega⟩

lemma isPosFreq2_add_ne_zero {j k : ℤ × ℤ} (hj : IsPosFreq2 j) (hk : IsPosFreq2 k) :
    j + k ≠ (0, 0) :=
  isPosFreq2_ne_zero (isPosFreq2_add hj hk)

lemma eq_zero_or_isPosFreq2_or_neg (k : ℤ × ℤ) :
    k = (0, 0) ∨ IsPosFreq2 k ∨ IsPosFreq2 (-k) := by
  rcases lt_trichotomy 0 k.1 with h1 | h1 | h1
  · exact Or.inr (Or.inl (Or.inl h1))
  · rcases lt_trichotomy 0 k.2 with h2 | h2 | h2
    · exact Or.inr (Or.inl (Or.inr ⟨h1.symm, h2⟩))
    · exact Or.inl (Prod.ext h1.symm h2.symm)
    · exact Or.inr (Or.inr (Or.inr ⟨by simp [← h1], by simp; omega⟩))
  · exact Or.inr (Or.inr (Or.inl (by simp; omega)))

/-- Positive half-space integer frequency pairs `k = (k₁, k₂) ∈ IsPosFreq2` with
`k₁² + k₂² = R + 1`, represented inside the finite box `[-R - 1, R + 1]²`. -/
abbrev Shell2 (R : ℕ) : Type :=
  {k : Finset.Icc (-(R + 1 : ℤ)) (R + 1) × Finset.Icc (-(R + 1 : ℤ)) (R + 1) //
    IsPosFreq2 (k.1.1, k.2.1) ∧ k.1.1.natAbs ^ 2 + k.2.1.natAbs ^ 2 = R + 1}

lemma shell2_nonempty_sq (m : ℕ) : Nonempty (Shell2 ((m + 1) ^ 2 - 1)) := by
  let R := (m + 1) ^ 2 - 1
  have hpos : 1 ≤ (m + 1) ^ 2 := Nat.succ_le_of_lt (by positivity)
  have hR1 : R + 1 = (m + 1) ^ 2 := Nat.sub_add_cancel hpos
  have hm_le : (m + 1 : ℤ) ≤ (R + 1 : ℤ) := by
    have : m + 1 ≤ R + 1 := by rw [hR1]; nlinarith
    exact_mod_cast this
  have h0_le : (0 : ℤ) ≤ (R + 1 : ℤ) := Nat.cast_nonneg (R + 1)
  refine ⟨⟨(⟨(m + 1 : ℤ), Finset.mem_Icc.mpr ⟨by linarith, hm_le⟩⟩,
    ⟨0, Finset.mem_Icc.mpr ⟨by linarith, h0_le⟩⟩), Or.inl (by positivity), ?_⟩⟩
  simp only [Int.natAbs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  have habs : ((m + 1 : ℤ)).natAbs = m + 1 := by exact_mod_cast Int.natAbs_natCast (m + 1)
  rw [habs, hR1]

/-- Cumulative count of positive half-space frequency pairs in shells `0, ..., R - 1`. -/
def cumShell2 : ℕ → ℕ
  | 0 => 0
  | R + 1 => cumShell2 R + Fintype.card (Shell2 R)

lemma cumShell2_mono : Monotone cumShell2 := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (Nat.le_add_right _ _)

lemma exists_shell2_gt (n : ℕ) : ∃ R : ℕ, n < cumShell2 (R + 1) := by
  induction n with
  | zero =>
      refine ⟨0, ?_⟩
      have hcard : 0 < Fintype.card (Shell2 0) :=
        Fintype.card_pos_iff.mpr (by simpa using shell2_nonempty_sq 0)
      simp [cumShell2, hcard]
  | succ n ih =>
      obtain ⟨R, hR⟩ := ih
      let m := R + 1; let R' := (m + 1) ^ 2 - 1
      have hsq : R + 2 ≤ (m + 1) ^ 2 := by dsimp [m]; nlinarith
      have hR_lt : R < R' := by dsimp [R']; omega
      have hcard : 1 ≤ Fintype.card (Shell2 R') :=
        Fintype.card_pos_iff.mpr (shell2_nonempty_sq m)
      have hmono : cumShell2 (R + 1) ≤ cumShell2 R' := cumShell2_mono (Nat.succ_le_of_lt hR_lt)
      refine ⟨R', ?_⟩
      simp only [cumShell2]; omega

/-- Shell index of the `n`-th positive half-space frequency pair. -/
def shellIndex2 (n : ℕ) : ℕ :=
  Nat.find (exists_shell2_gt n)

lemma lt_cumShell2_succ (n : ℕ) : n < cumShell2 (shellIndex2 n + 1) :=
  Nat.find_spec (exists_shell2_gt n)

lemma cumShell2_le (n : ℕ) : cumShell2 (shellIndex2 n) ≤ n := by
  by_contra hlt; push Not at hlt
  have hpos : 0 < shellIndex2 n := by
    by_contra h0; simp only [Nat.eq_zero_of_not_pos h0, cumShell2] at hlt; omega
  obtain ⟨R, hR⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [Nat.succ_eq_add_one] at hR; rw [hR] at hlt
  exact Nat.find_min (exists_shell2_gt n) (by change R < shellIndex2 n; rw [hR]; omega) hlt

lemma shellIndex2_mono : Monotone shellIndex2 := by
  intro a b hab; by_contra hlt; push Not at hlt
  have h1 : cumShell2 (shellIndex2 b + 1) ≤ cumShell2 (shellIndex2 a) := by
    simpa [Nat.succ_eq_add_one] using cumShell2_mono (Nat.succ_le_of_lt hlt)
  have h2 := lt_cumShell2_succ b; have h3 := cumShell2_le a; omega

lemma shellIndex2_tendsto : Tendsto shellIndex2 atTop atTop := by
  rw [tendsto_atTop]; intro B
  refine Filter.eventually_atTop.mpr ⟨cumShell2 B, fun n hn ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have h1 : cumShell2 (shellIndex2 n + 1) ≤ cumShell2 B := by
    simpa [Nat.succ_eq_add_one] using cumShell2_mono (Nat.succ_le_of_lt hlt)
  have h2 := lt_cumShell2_succ n; omega

lemma sub_cumShell2_lt (n : ℕ) :
    n - cumShell2 (shellIndex2 n) < Fintype.card (Shell2 (shellIndex2 n)) := by
  have h1 := lt_cumShell2_succ n; have h2 := cumShell2_le n
  simp only [cumShell2] at h1; omega

/-- The `n`-th positive half-space integer frequency pair `k_n = (k_{n,1}, k_{n,2})`,
ordered with non-decreasing `|k_n|² = shellIndex2 n + 1`. -/
def freq2 (n : ℕ) : ℤ × ℤ :=
  let p := ((Fintype.equivFin (Shell2 (shellIndex2 n))).symm
    ⟨n - cumShell2 (shellIndex2 n), sub_cumShell2_lt n⟩).1
  (p.1.1, p.2.1)

lemma freq2_isPos (n : ℕ) : IsPosFreq2 (freq2 n) :=
  ((Fintype.equivFin (Shell2 (shellIndex2 n))).symm _).2.1

lemma freq2_norm_sq (n : ℕ) :
    (freq2 n).1.natAbs ^ 2 + (freq2 n).2.natAbs ^ 2 = shellIndex2 n + 1 :=
  ((Fintype.equivFin (Shell2 (shellIndex2 n))).symm _).2.2

lemma freq2_ne_zero (n : ℕ) : freq2 n ≠ (0, 0) :=
  isPosFreq2_ne_zero (freq2_isPos n)

lemma freq2_injective : Function.Injective freq2 := by
  intro a b hab
  have hidx : shellIndex2 a = shellIndex2 b := by
    have ha := freq2_norm_sq a; have hb := freq2_norm_sq b; rw [hab] at ha; omega
  have h1 : ∀ (R₁ R₂ : ℕ) (hR : R₁ = R₂) (i₁ : Fin (Fintype.card (Shell2 R₁)))
      (i₂ : Fin (Fintype.card (Shell2 R₂))),
      (let p₁ := ((Fintype.equivFin (Shell2 R₁)).symm i₁).1; (p₁.1.1, p₁.2.1)) =
      (let p₂ := ((Fintype.equivFin (Shell2 R₂)).symm i₂).1; (p₂.1.1, p₂.2.1)) →
      i₁.1 = i₂.1 := by
    rintro R _ rfl i₁ i₂ hp
    have hs : (Fintype.equivFin (Shell2 R)).symm i₁ =
        (Fintype.equivFin (Shell2 R)).symm i₂ :=
      Subtype.ext (Prod.ext (Subtype.ext (congr_arg Prod.fst hp))
        (Subtype.ext (congr_arg Prod.snd hp)))
    exact Fin.ext_iff.mp ((Fintype.equivFin (Shell2 R)).symm.injective hs)
  have hsub := h1 _ _ hidx
    ⟨a - cumShell2 (shellIndex2 a), sub_cumShell2_lt a⟩
    ⟨b - cumShell2 (shellIndex2 b), sub_cumShell2_lt b⟩ hab
  have hsub' : a - cumShell2 (shellIndex2 a) = b - cumShell2 (shellIndex2 b) := hsub
  rw [← hidx] at hsub'
  have ha_le := cumShell2_le a
  have hb_le : cumShell2 (shellIndex2 a) ≤ b := by rw [hidx]; exact cumShell2_le b
  omega

lemma freq2_surjective {k : ℤ × ℤ} (hk : IsPosFreq2 k) : ∃ n : ℕ, freq2 n = k := by
  have hk_ne := isPosFreq2_ne_zero hk
  have hsq_pos : 1 ≤ k.1.natAbs ^ 2 + k.2.natAbs ^ 2 := by
    by_contra h0; have hz : k.1.natAbs ^ 2 + k.2.natAbs ^ 2 = 0 := by omega
    have h1 : k.1.natAbs = 0 := by nlinarith
    have h2 : k.2.natAbs = 0 := by nlinarith
    exact hk_ne (Prod.ext (Int.natAbs_eq_zero.mp h1) (Int.natAbs_eq_zero.mp h2))
  let R := k.1.natAbs ^ 2 + k.2.natAbs ^ 2 - 1
  have hR1 : R + 1 = k.1.natAbs ^ 2 + k.2.natAbs ^ 2 := Nat.sub_add_cancel hsq_pos
  have hk1_abs : k.1.natAbs ≤ R + 1 := by rw [hR1]; nlinarith [sq_nonneg k.1.natAbs]
  have hk2_abs : k.2.natAbs ≤ R + 1 := by rw [hR1]; nlinarith [sq_nonneg k.2.natAbs]
  have hk1_mem : k.1 ∈ Finset.Icc (-(R + 1 : ℤ)) (R + 1) := by
    rw [Finset.mem_Icc]
    have hle : |k.1| ≤ (R + 1 : ℤ) := by
      simpa [Int.natCast_natAbs] using Int.ofNat_le.mpr hk1_abs
    exact abs_le.mp hle
  have hk2_mem : k.2 ∈ Finset.Icc (-(R + 1 : ℤ)) (R + 1) := by
    rw [Finset.mem_Icc]
    have hle : |k.2| ≤ (R + 1 : ℤ) := by
      simpa [Int.natCast_natAbs] using Int.ofNat_le.mpr hk2_abs
    exact abs_le.mp hle
  let s : Shell2 R := ⟨(⟨k.1, hk1_mem⟩, ⟨k.2, hk2_mem⟩), hk, hR1.symm⟩
  let idx := Fintype.equivFin (Shell2 R) s
  let n := cumShell2 R + idx.1
  have hlt : n < cumShell2 (R + 1) := by simp only [cumShell2, n]; exact Nat.add_lt_add_left idx.2 _
  have hidx_le : shellIndex2 n ≤ R := Nat.find_min' (exists_shell2_gt n) hlt
  have hidx_ge : R ≤ shellIndex2 n := by
    by_contra hlt'; have h1 : shellIndex2 n + 1 ≤ R := by omega
    have h2 := cumShell2_mono h1; have h3 := lt_cumShell2_succ n; omega
  have hidx_eq : shellIndex2 n = R := le_antisymm hidx_le hidx_ge
  have hback : ∀ (R₁ R₂ : ℕ) (hR : R₁ = R₂) (i : Fin (Fintype.card (Shell2 R₁)))
      (t : Shell2 R₂), i.1 = ((Fintype.equivFin (Shell2 R₂)) t).1 →
      (let p := ((Fintype.equivFin (Shell2 R₁)).symm i).1; (p.1.1, p.2.1)) =
      (t.1.1.1, t.1.2.1) := by
    rintro R₀ _ rfl i t hi
    have hi' : i = (Fintype.equivFin (Shell2 R₀)) t := Fin.ext hi
    rw [hi', Equiv.symm_apply_apply]
  refine ⟨n, hback (shellIndex2 n) R hidx_eq
    ⟨n - cumShell2 (shellIndex2 n), sub_cumShell2_lt n⟩ s ?_⟩
  change n - cumShell2 (shellIndex2 n) = idx.1
  rw [hidx_eq]; exact Nat.add_sub_cancel_left _ _

/-! ### Real Trigonometric Modes and Orthonormal Hilbert Basis on `L²_0(𝕋²)` -/

private lemma fourier_twoPi_coe (k : ℤ) (t : ℝ) :
    _root_.fourier (T := 2 * Real.pi) k (t : Torus1) =
      Complex.exp (((k : ℝ) * t : ℝ) * Complex.I) := by
  rw [_root_.fourier_coe_apply]
  congr 1
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast; field_simp [hpi]

/-- The cosine mode `p ↦ √2 Re(fourier k₁ p₁ * fourier k₂ p₂)` on `𝕋²`. -/
@[expose] def cosModeFun (k : ℤ × ℤ) : C(Torus2, ℝ) where
  toFun p := Real.sqrt 2 * (_root_.fourier k.1 p.1 * _root_.fourier k.2 p.2).re
  continuous_toFun := continuous_const.mul (Complex.continuous_re.comp
    (((_root_.fourier k.1).continuous.comp continuous_fst).mul
      ((_root_.fourier k.2).continuous.comp continuous_snd)))

/-- The sine mode `p ↦ √2 Im(fourier k₁ p₁ * fourier k₂ p₂)` on `𝕋²`. -/
@[expose] def sinModeFun (k : ℤ × ℤ) : C(Torus2, ℝ) where
  toFun p := Real.sqrt 2 * (_root_.fourier k.1 p.1 * _root_.fourier k.2 p.2).im
  continuous_toFun := continuous_const.mul (Complex.continuous_im.comp
    (((_root_.fourier k.1).continuous.comp continuous_fst).mul
      ((_root_.fourier k.2).continuous.comp continuous_snd)))

@[simp]
lemma cosModeFun_coe (k : ℤ × ℤ) (x y : ℝ) :
    cosModeFun k ((x : Torus1), (y : Torus1)) =
      Real.sqrt 2 * Real.cos ((k.1 : ℝ) * x + (k.2 : ℝ) * y) := by
  change Real.sqrt 2 * (_root_.fourier k.1 (x : Torus1) * _root_.fourier k.2 (y : Torus1)).re = _
  rw [fourier_twoPi_coe, fourier_twoPi_coe, ← Complex.exp_add,
    show (((k.1 : ℝ) * x : ℝ) * Complex.I + ((k.2 : ℝ) * y : ℝ) * Complex.I) =
      (((k.1 : ℝ) * x + (k.2 : ℝ) * y : ℝ) * Complex.I) by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

@[simp]
lemma sinModeFun_coe (k : ℤ × ℤ) (x y : ℝ) :
    sinModeFun k ((x : Torus1), (y : Torus1)) =
      Real.sqrt 2 * Real.sin ((k.1 : ℝ) * x + (k.2 : ℝ) * y) := by
  change Real.sqrt 2 * (_root_.fourier k.1 (x : Torus1) * _root_.fourier k.2 (y : Torus1)).im = _
  rw [fourier_twoPi_coe, fourier_twoPi_coe, ← Complex.exp_add,
    show (((k.1 : ℝ) * x : ℝ) * Complex.I + ((k.2 : ℝ) * y : ℝ) * Complex.I) =
      (((k.1 : ℝ) * x + (k.2 : ℝ) * y : ℝ) * Complex.I) by push_cast; ring,
    Complex.exp_ofReal_mul_I_im]

/-- The `L²(𝕋²; ℝ)` class of `cosModeFun k`. -/
@[expose] def cosModeLp (k : ℤ × ℤ) : L2Torus2 :=
  (cosModeFun k).toLp 2 haarTorus2 ℝ

/-- The `L²(𝕋²; ℝ)` class of `sinModeFun k`. -/
@[expose] def sinModeLp (k : ℤ × ℤ) : L2Torus2 :=
  (sinModeFun k).toLp 2 haarTorus2 ℝ

lemma cosModeLp_eq_toLp (k : ℤ × ℤ) :
    cosModeLp k = (cosModeFun k).toLp 2 haarTorus2 ℝ := rfl

lemma sinModeLp_eq_toLp (k : ℤ × ℤ) :
    sinModeLp k = (sinModeFun k).toLp 2 haarTorus2 ℝ := rfl

private lemma integral_fourier_haarTorus1 (n : ℤ) :
    ∫ t : Torus1, _root_.fourier n t ∂haarTorus1 = if n = 0 then (1 : ℂ) else 0 := by
  split_ifs with hn
  · subst hn; simp
  · change ∫ t : Torus1, _root_.fourier n t ∂AddCircle.haarAddCircle = 0
    exact integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
      (fun x ↦ _root_.fourier_add_half_inv_index hn Real.two_pi_pos x)

private lemma integral_fourier2 (k : ℤ × ℤ) :
    ∫ p : Torus2, _root_.fourier k.1 p.1 * _root_.fourier k.2 p.2 ∂haarTorus2 =
      if k = (0, 0) then (1 : ℂ) else 0 := by
  change ∫ p : Torus1 × Torus1,
      _root_.fourier k.1 p.1 * _root_.fourier k.2 p.2 ∂haarTorus1.prod haarTorus1 = _
  rw [integral_prod_mul (L := ℂ) (_root_.fourier k.1) (_root_.fourier k.2)]
  change (∫ t : Torus1, _root_.fourier k.1 t ∂haarTorus1) *
      (∫ t : Torus1, _root_.fourier k.2 t ∂haarTorus1) = _
  rw [integral_fourier_haarTorus1 k.1, integral_fourier_haarTorus1 k.2]
  by_cases h1 : k.1 = 0 <;> by_cases h2 : k.2 = 0 <;> simp [h1, h2, Prod.ext_iff]

private lemma integrable_fourier2 (k : ℤ × ℤ) :
    Integrable (fun p : Torus2 ↦ _root_.fourier k.1 p.1 * _root_.fourier k.2 p.2) haarTorus2 :=
  (((_root_.fourier k.1).continuous.comp continuous_fst).mul
    ((_root_.fourier k.2).continuous.comp continuous_snd)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma integral_fourier2_re (k : ℤ × ℤ) :
    ∫ p : Torus2, (_root_.fourier k.1 p.1 * _root_.fourier k.2 p.2).re ∂haarTorus2 =
      if k = (0, 0) then 1 else 0 := by
  change (∫ p : Torus2, RCLike.re (_root_.fourier k.1 p.1 * _root_.fourier k.2 p.2) ∂haarTorus2) = _
  rw [integral_re (integrable_fourier2 k), integral_fourier2]; split_ifs <;> simp

private lemma integral_fourier2_im (k : ℤ × ℤ) :
    ∫ p : Torus2, (_root_.fourier k.1 p.1 * _root_.fourier k.2 p.2).im ∂haarTorus2 = 0 := by
  change (∫ p : Torus2, RCLike.im (_root_.fourier k.1 p.1 * _root_.fourier k.2 p.2) ∂haarTorus2) = _
  rw [integral_im (integrable_fourier2 k), integral_fourier2]; split_ifs <;> simp

lemma cosModeLp_mem_L2Zero {k : ℤ × ℤ} (hk : IsPosFreq2 k) :
    cosModeLp k ∈ L2ZeroTorus2Submodule := by
  rw [mem_L2ZeroTorus2Submodule_iff]
  change ∫ p : Torus2, ((cosModeFun k).toLp 2 haarTorus2 ℝ) p ∂haarTorus2 = 0
  rw [integral_congr_ae (ContinuousMap.coeFn_toLp haarTorus2 (cosModeFun k))]
  change ∫ p : Torus2,
      Real.sqrt 2 * (_root_.fourier k.1 p.1 * _root_.fourier k.2 p.2).re ∂haarTorus2 = 0
  rw [integral_const_mul, integral_fourier2_re]
  simp [isPosFreq2_ne_zero hk]

lemma sinModeLp_mem_L2Zero {k : ℤ × ℤ} (_hk : IsPosFreq2 k) :
    sinModeLp k ∈ L2ZeroTorus2Submodule := by
  rw [mem_L2ZeroTorus2Submodule_iff]
  change ∫ p : Torus2, ((sinModeFun k).toLp 2 haarTorus2 ℝ) p ∂haarTorus2 = 0
  rw [integral_congr_ae (ContinuousMap.coeFn_toLp haarTorus2 (sinModeFun k))]
  change ∫ p : Torus2,
      Real.sqrt 2 * (_root_.fourier k.1 p.1 * _root_.fourier k.2 p.2).im ∂haarTorus2 = 0
  rw [integral_const_mul, integral_fourier2_im, mul_zero]

/-- Cosine basis vector in `L²_0(𝕋²; ℝ)` for `k ∈ IsPosFreq2`. -/
def cosModeZero (k : ℤ × ℤ) (hk : IsPosFreq2 k) : L2ZeroTorus2 :=
  ⟨cosModeLp k, cosModeLp_mem_L2Zero hk⟩

/-- Sine basis vector in `L²_0(𝕋²; ℝ)` for `k ∈ IsPosFreq2`. -/
def sinModeZero (k : ℤ × ℤ) (hk : IsPosFreq2 k) : L2ZeroTorus2 :=
  ⟨sinModeLp k, sinModeLp_mem_L2Zero hk⟩

/-- The `m`-th real trigonometric basis vector on `L²_0(𝕋²; ℝ)`:
`2 * n ↦ cosModeZero (freq2 n)` and `2 * n + 1 ↦ sinModeZero (freq2 n)`. -/
def torus2BasisVec (m : ℕ) : L2ZeroTorus2 :=
  if m % 2 = 0 then cosModeZero (freq2 (m / 2)) (freq2_isPos (m / 2))
  else sinModeZero (freq2 (m / 2)) (freq2_isPos (m / 2))

@[simp]
lemma torus2BasisVec_two_mul (n : ℕ) :
    torus2BasisVec (2 * n) = cosModeZero (freq2 n) (freq2_isPos n) := by
  simp [torus2BasisVec]

@[simp]
lemma torus2BasisVec_two_mul_add_one (n : ℕ) :
    torus2BasisVec (2 * n + 1) = sinModeZero (freq2 n) (freq2_isPos n) := by
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp [torus2BasisVec, hdiv]

lemma inner_toLp_real_eq (F G : C(Torus2, ℝ)) :
    ⟪F.toLp 2 haarTorus2 ℝ, G.toLp 2 haarTorus2 ℝ⟫_ℝ = ∫ p : Torus2, F p * G p ∂haarTorus2 := by
  rw [ContinuousMap.inner_toLp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  simp [mul_comm]

@[simp]
lemma coe_cosModeZero (k : ℤ × ℤ) (hk : IsPosFreq2 k) :
    ((cosModeZero k hk : L2ZeroTorus2) : L2Torus2) = cosModeLp k := by rfl

@[simp]
lemma coe_sinModeZero (k : ℤ × ℤ) (hk : IsPosFreq2 k) :
    ((sinModeZero k hk : L2ZeroTorus2) : L2Torus2) = sinModeLp k := by rfl

lemma integral_Torus2_eq (F : C(Torus2, ℝ)) :
    ∫ p : Torus2, F p ∂haarTorus2 =
      (2 * Real.pi)⁻¹ * (2 * Real.pi)⁻¹ *
        ∫ x in (0 : ℝ)..(2 * Real.pi),
          ∫ y in (0 : ℝ)..(2 * Real.pi), F ((x : Torus1), (y : Torus1)) := by
  have hF : Integrable F haarTorus2 :=
    F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change ∫ p : Torus1 × Torus1, F p ∂haarTorus1.prod haarTorus1 = _
  rw [integral_prod F hF]
  have hinner : ∀ a : Torus1, ∫ b : Torus1, F (a, b) ∂haarTorus1 =
      (2 * Real.pi)⁻¹ * ∫ y in (0 : ℝ)..(2 * Real.pi), F (a, (y : Torus1)) := fun a ↦ by
    change ∫ b : Torus1, F (a, b) ∂AddCircle.haarAddCircle = _
    rw [AddCircle.integral_haarAddCircle, smul_eq_mul,
      ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0 (fun b ↦ F (a, b)), zero_add]
  simp_rw [hinner]
  rw [integral_const_mul]
  change (2 * Real.pi)⁻¹ *
      ∫ a : Torus1, (∫ y in (0 : ℝ)..(2 * Real.pi), F (a, (y : Torus1)))
        ∂AddCircle.haarAddCircle = _
  rw [AddCircle.integral_haarAddCircle, smul_eq_mul,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0
      (fun a ↦ ∫ y in (0 : ℝ)..(2 * Real.pi), F (a, (y : Torus1))),
    zero_add]
  ring

private lemma fourier2_mul_eq (j k : ℤ × ℤ) (p : Torus2) :
    (_root_.fourier j.1 p.1 * _root_.fourier j.2 p.2) *
      (_root_.fourier k.1 p.1 * _root_.fourier k.2 p.2) =
      _root_.fourier (j + k).1 p.1 * _root_.fourier (j + k).2 p.2 := by
  simp only [Prod.fst_add, Prod.snd_add, _root_.fourier_add]; ring

private lemma fourier2_mul_conj_eq (j k : ℤ × ℤ) (p : Torus2) :
    (_root_.fourier j.1 p.1 * _root_.fourier j.2 p.2) *
      conj (_root_.fourier k.1 p.1 * _root_.fourier k.2 p.2) =
      _root_.fourier (j - k).1 p.1 * _root_.fourier (j - k).2 p.2 := by
  simp only [map_mul, ← _root_.fourier_neg]
  rw [mul_mul_mul_comm, ← _root_.fourier_add, ← _root_.fourier_add,
    ← sub_eq_add_neg, ← sub_eq_add_neg]; rfl

private lemma inner_cosModeLp_cosModeLp {j k : ℤ × ℤ} (hj : IsPosFreq2 j) (hk : IsPosFreq2 k) :
    ⟪cosModeLp j, cosModeLp k⟫_ℝ = if j = k then 1 else 0 := by
  dsimp [cosModeLp]; rw [inner_toLp_real_eq]
  have hfun : (fun p : Torus2 ↦ cosModeFun j p * cosModeFun k p) = fun p : Torus2 ↦
      (_root_.fourier (j + k).1 p.1 * _root_.fourier (j + k).2 p.2).re +
      (_root_.fourier (j - k).1 p.1 * _root_.fourier (j - k).2 p.2).re := by
    ext p
    set z := _root_.fourier j.1 p.1 * _root_.fourier j.2 p.2
    set w := _root_.fourier k.1 p.1 * _root_.fourier k.2 p.2
    calc cosModeFun j p * cosModeFun k p
        = (Real.sqrt 2 * z.re) * (Real.sqrt 2 * w.re) := rfl
      _ = (Real.sqrt 2 * Real.sqrt 2) * (z.re * w.re) := by ring
      _ = 2 * (z.re * w.re) := by rw [Real.mul_self_sqrt (by norm_num)]
      _ = (z * w).re + (z * conj w).re := by
          simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      _ = (_root_.fourier (j + k).1 p.1 * _root_.fourier (j + k).2 p.2).re +
          (_root_.fourier (j - k).1 p.1 * _root_.fourier (j - k).2 p.2).re := by
          rw [fourier2_mul_eq, fourier2_mul_conj_eq]
  rw [hfun]
  change (∫ p : Torus2, RCLike.re (_root_.fourier (j + k).1 p.1 * _root_.fourier (j + k).2 p.2) +
    RCLike.re (_root_.fourier (j - k).1 p.1 * _root_.fourier (j - k).2 p.2) ∂haarTorus2) = _
  rw [integral_add (integrable_fourier2 (j + k)).re (integrable_fourier2 (j - k)).re]
  change (∫ p : Torus2, (_root_.fourier (j + k).1 p.1 * _root_.fourier (j + k).2 p.2).re
      ∂haarTorus2) +
    (∫ p : Torus2, (_root_.fourier (j - k).1 p.1 * _root_.fourier (j - k).2 p.2).re
      ∂haarTorus2) = _
  rw [integral_fourier2_re, integral_fourier2_re]
  by_cases h : j = k
  · subst h; simp [isPosFreq2_add_ne_zero hj hk]; rfl
  · have hne : j - k ≠ (0, 0) := fun h0 ↦ h (sub_eq_zero.mp h0)
    simp [isPosFreq2_add_ne_zero hj hk, hne, h]

private lemma inner_sinModeLp_sinModeLp {j k : ℤ × ℤ} (hj : IsPosFreq2 j) (hk : IsPosFreq2 k) :
    ⟪sinModeLp j, sinModeLp k⟫_ℝ = if j = k then 1 else 0 := by
  dsimp [sinModeLp]; rw [inner_toLp_real_eq]
  have hfun : (fun p : Torus2 ↦ sinModeFun j p * sinModeFun k p) = fun p : Torus2 ↦
      (_root_.fourier (j - k).1 p.1 * _root_.fourier (j - k).2 p.2).re -
      (_root_.fourier (j + k).1 p.1 * _root_.fourier (j + k).2 p.2).re := by
    ext p
    set z := _root_.fourier j.1 p.1 * _root_.fourier j.2 p.2
    set w := _root_.fourier k.1 p.1 * _root_.fourier k.2 p.2
    calc sinModeFun j p * sinModeFun k p
        = (Real.sqrt 2 * z.im) * (Real.sqrt 2 * w.im) := rfl
      _ = (Real.sqrt 2 * Real.sqrt 2) * (z.im * w.im) := by ring
      _ = 2 * (z.im * w.im) := by rw [Real.mul_self_sqrt (by norm_num)]
      _ = (z * conj w).re - (z * w).re := by
          simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      _ = (_root_.fourier (j - k).1 p.1 * _root_.fourier (j - k).2 p.2).re -
          (_root_.fourier (j + k).1 p.1 * _root_.fourier (j + k).2 p.2).re := by
          rw [fourier2_mul_eq, fourier2_mul_conj_eq]
  rw [hfun]
  change (∫ p : Torus2, RCLike.re (_root_.fourier (j - k).1 p.1 * _root_.fourier (j - k).2 p.2) -
    RCLike.re (_root_.fourier (j + k).1 p.1 * _root_.fourier (j + k).2 p.2) ∂haarTorus2) = _
  rw [integral_sub (integrable_fourier2 (j - k)).re (integrable_fourier2 (j + k)).re]
  change (∫ p : Torus2, (_root_.fourier (j - k).1 p.1 * _root_.fourier (j - k).2 p.2).re
      ∂haarTorus2) -
    (∫ p : Torus2, (_root_.fourier (j + k).1 p.1 * _root_.fourier (j + k).2 p.2).re
      ∂haarTorus2) = _
  rw [integral_fourier2_re, integral_fourier2_re]
  by_cases h : j = k
  · subst h; simp [isPosFreq2_add_ne_zero hj hk]; rfl
  · have hne : j - k ≠ (0, 0) := fun h0 ↦ h (sub_eq_zero.mp h0)
    simp [isPosFreq2_add_ne_zero hj hk, hne, h]

private lemma inner_cosModeLp_sinModeLp (j k : ℤ × ℤ) :
    ⟪cosModeLp j, sinModeLp k⟫_ℝ = 0 := by
  dsimp [cosModeLp, sinModeLp]; rw [inner_toLp_real_eq]
  have hfun : (fun p : Torus2 ↦ cosModeFun j p * sinModeFun k p) = fun p : Torus2 ↦
      (_root_.fourier (j + k).1 p.1 * _root_.fourier (j + k).2 p.2).im -
      (_root_.fourier (j - k).1 p.1 * _root_.fourier (j - k).2 p.2).im := by
    ext p
    set z := _root_.fourier j.1 p.1 * _root_.fourier j.2 p.2
    set w := _root_.fourier k.1 p.1 * _root_.fourier k.2 p.2
    calc cosModeFun j p * sinModeFun k p
        = (Real.sqrt 2 * z.re) * (Real.sqrt 2 * w.im) := rfl
      _ = (Real.sqrt 2 * Real.sqrt 2) * (z.re * w.im) := by ring
      _ = 2 * (z.re * w.im) := by rw [Real.mul_self_sqrt (by norm_num)]
      _ = (z * w).im - (z * conj w).im := by
          simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
      _ = (_root_.fourier (j + k).1 p.1 * _root_.fourier (j + k).2 p.2).im -
          (_root_.fourier (j - k).1 p.1 * _root_.fourier (j - k).2 p.2).im := by
          rw [fourier2_mul_eq, fourier2_mul_conj_eq]
  rw [hfun]
  change (∫ p : Torus2, RCLike.im (_root_.fourier (j + k).1 p.1 * _root_.fourier (j + k).2 p.2) -
    RCLike.im (_root_.fourier (j - k).1 p.1 * _root_.fourier (j - k).2 p.2) ∂haarTorus2) = _
  rw [integral_sub (integrable_fourier2 (j + k)).im (integrable_fourier2 (j - k)).im]
  change (∫ p : Torus2, (_root_.fourier (j + k).1 p.1 * _root_.fourier (j + k).2 p.2).im
      ∂haarTorus2) -
    (∫ p : Torus2, (_root_.fourier (j - k).1 p.1 * _root_.fourier (j - k).2 p.2).im
      ∂haarTorus2) = _
  rw [integral_fourier2_im, integral_fourier2_im, sub_zero]

lemma orthonormal_torus2BasisVec : Orthonormal ℝ torus2BasisVec := by
  rw [orthonormal_iff_ite]; intro m₁ m₂
  rcases Nat.even_or_odd' m₁ with ⟨n₁, rfl | rfl⟩ <;>
    rcases Nat.even_or_odd' m₂ with ⟨n₂, rfl | rfl⟩
  · simp only [torus2BasisVec_two_mul, Submodule.coe_inner, cosModeZero,
      inner_cosModeLp_cosModeLp (freq2_isPos n₁) (freq2_isPos n₂)]
    by_cases h : n₁ = n₂
    · subst h; simp
    · simp [h, freq2_injective.ne h]
  · simp [show 2 * n₁ ≠ 2 * n₂ + 1 by omega, cosModeZero, sinModeZero, inner_cosModeLp_sinModeLp]
  · simp [show 2 * n₁ + 1 ≠ 2 * n₂ by omega, cosModeZero, sinModeZero, real_inner_comm,
      inner_cosModeLp_sinModeLp]
  · simp only [torus2BasisVec_two_mul_add_one, Submodule.coe_inner, sinModeZero,
      inner_sinModeLp_sinModeLp (freq2_isPos n₁) (freq2_isPos n₂)]
    by_cases h : n₁ = n₂
    · subst h; simp
    · simp [h, freq2_injective.ne h]

/-! ### Density of `torus2BasisVec` via Stone–Weierstrass on `C(𝕋², ℂ)` -/

private def fourier2 (k : ℤ × ℤ) : C(Torus2, ℂ) where
  toFun p := _root_.fourier k.1 p.1 * _root_.fourier k.2 p.2
  continuous_toFun :=
    ((_root_.fourier k.1).continuous.comp continuous_fst).mul
      ((_root_.fourier k.2).continuous.comp continuous_snd)

private lemma fourier2_zero : fourier2 (0, 0) = 1 := by
  ext p; simp [fourier2]

private lemma fourier2_add (j k : ℤ × ℤ) : fourier2 (j + k) = fourier2 j * fourier2 k := by
  ext p; simp [fourier2]; ring

private lemma fourier2_neg (k : ℤ × ℤ) : fourier2 (-k) = star (fourier2 k) := by
  ext p; simp [fourier2]

private def fourier2Subalgebra : StarSubalgebra ℂ C(Torus2, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (Set.range fourier2)
  star_mem' := by
    change Algebra.adjoin ℂ (Set.range fourier2) ≤ star (Algebra.adjoin ℂ (Set.range fourier2))
    refine Algebra.adjoin_le ?_
    rintro _ ⟨k, rfl⟩
    exact Algebra.subset_adjoin ⟨-k, fourier2_neg k⟩

private lemma fourier2Subalgebra_coe :
    Subalgebra.toSubmodule fourier2Subalgebra.toSubalgebra =
      Submodule.span ℂ (Set.range fourier2) := by
  apply Algebra.adjoin_eq_span_of_subset
  refine Set.Subset.trans ?_ Submodule.subset_span
  intro x hx
  refine Submonoid.closure_induction (fun _ ↦ id) ⟨(0, 0), fourier2_zero⟩ ?_ hx
  rintro - - - - ⟨j, rfl⟩ ⟨k, rfl⟩
  exact ⟨j + k, fourier2_add j k⟩

private lemma fourier2Subalgebra_separatesPoints : fourier2Subalgebra.SeparatesPoints := by
  intro p q hpq
  by_cases h1 : p.1 ≠ q.1
  · refine ⟨_, ⟨fourier2 (1, 0), Algebra.subset_adjoin ⟨(1, 0), rfl⟩, rfl⟩, ?_⟩
    simp only [fourier2, ContinuousMap.coe_mk, _root_.fourier_zero, mul_one, _root_.fourier_one]
    contrapose h1; rw [Circle.coe_inj] at h1
    exact AddCircle.injective_toCircle Real.two_pi_pos.ne' h1
  · push Not at h1
    have h2 : p.2 ≠ q.2 := fun h2' ↦ hpq (Prod.ext h1 h2')
    refine ⟨_, ⟨fourier2 (0, 1), Algebra.subset_adjoin ⟨(0, 1), rfl⟩, rfl⟩, ?_⟩
    simp only [fourier2, ContinuousMap.coe_mk, _root_.fourier_zero, one_mul, _root_.fourier_one]
    contrapose h2; rw [Circle.coe_inj] at h2
    exact AddCircle.injective_toCircle Real.two_pi_pos.ne' h2

private lemma span_fourier2_closure_eq_top :
    (Submodule.span ℂ (Set.range fourier2)).topologicalClosure = ⊤ := by
  rw [← fourier2Subalgebra_coe]
  exact congr_arg (Subalgebra.toSubmodule <| StarSubalgebra.toSubalgebra ·)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
      fourier2Subalgebra fourier2Subalgebra_separatesPoints)

private def continuousMapRe (h : C(Torus2, ℂ)) : C(Torus2, ℝ) where
  toFun p := (h p).re
  continuous_toFun := Complex.continuous_re.comp h.continuous

private def continuousMapIm (h : C(Torus2, ℂ)) : C(Torus2, ℝ) where
  toFun p := (h p).im
  continuous_toFun := Complex.continuous_im.comp h.continuous

private def continuousMapOfReal (g : C(Torus2, ℝ)) : C(Torus2, ℂ) where
  toFun p := (g p : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp g.continuous

private lemma continuousMapRe_and_Im_mem_span (h : C(Torus2, ℂ))
    (hh : h ∈ Submodule.span ℂ (Set.range fourier2)) :
    continuousMapRe h ∈
        Submodule.span ℝ (insert (ContinuousMap.const Torus2 (1 : ℝ))
          (Set.range (fun m : ℕ ↦
            if m % 2 = 0 then cosModeFun (freq2 (m / 2)) else sinModeFun (freq2 (m / 2))))) ∧
      continuousMapIm h ∈
        Submodule.span ℝ (insert (ContinuousMap.const Torus2 (1 : ℝ))
          (Set.range (fun m : ℕ ↦
            if m % 2 = 0 then cosModeFun (freq2 (m / 2))
            else sinModeFun (freq2 (m / 2))))) := by
  set S := Submodule.span ℝ (insert (ContinuousMap.const Torus2 (1 : ℝ))
    (Set.range (fun m : ℕ ↦
      if m % 2 = 0 then cosModeFun (freq2 (m / 2)) else sinModeFun (freq2 (m / 2)))))
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  induction hh using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨k, rfl⟩
      rcases eq_zero_or_isPosFreq2_or_neg k with rfl | hk | hneg
      · constructor
        · rw [show continuousMapRe (fourier2 (0, 0)) = ContinuousMap.const Torus2 (1 : ℝ) by
            ext p; simp [continuousMapRe, fourier2_zero]]
          exact Submodule.subset_span (Set.mem_insert _ _)
        · rw [show continuousMapIm (fourier2 (0, 0)) = 0 by
            ext p; simp [continuousMapIm, fourier2_zero]]
          exact S.zero_mem
      · obtain ⟨n, rfl⟩ := freq2_surjective hk
        have hdiv : (2 * n + 1) / 2 = n := by omega
        constructor
        · rw [show continuousMapRe (fourier2 (freq2 n)) = (Real.sqrt 2)⁻¹ • cosModeFun (freq2 n) by
            ext p; change (_root_.fourier _ _ * _root_.fourier _ _).re =
              (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * (_root_.fourier _ _ * _root_.fourier _ _).re)
            rw [← mul_assoc, inv_mul_cancel₀ hsqrt_ne, one_mul]]
          exact S.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨2 * n, by simp⟩))
        · rw [show continuousMapIm (fourier2 (freq2 n)) = (Real.sqrt 2)⁻¹ • sinModeFun (freq2 n) by
            ext p; change (_root_.fourier _ _ * _root_.fourier _ _).im =
              (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * (_root_.fourier _ _ * _root_.fourier _ _).im)
            rw [← mul_assoc, inv_mul_cancel₀ hsqrt_ne, one_mul]]
          exact S.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _
            ⟨2 * n + 1, by simp [hdiv]⟩))
      · obtain ⟨n, hn⟩ := freq2_surjective hneg
        have hkn : k = -freq2 n := by rw [hn, neg_neg]
        subst hkn; rw [fourier2_neg]
        have hdiv : (2 * n + 1) / 2 = n := by omega
        constructor
        · rw [show continuousMapRe (star (fourier2 (freq2 n))) =
              (Real.sqrt 2)⁻¹ • cosModeFun (freq2 n) by
            ext p; change ((star (fourier2 (freq2 n))) p).re =
              (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * ((fourier2 (freq2 n)) p).re)
            rw [← mul_assoc, inv_mul_cancel₀ hsqrt_ne, one_mul]; simp]
          exact S.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨2 * n, by simp⟩))
        · rw [show continuousMapIm (star (fourier2 (freq2 n))) =
              -(Real.sqrt 2)⁻¹ • sinModeFun (freq2 n) by
            ext p; change ((star (fourier2 (freq2 n))) p).im =
              -(Real.sqrt 2)⁻¹ * (Real.sqrt 2 * ((fourier2 (freq2 n)) p).im)
            rw [neg_mul, ← mul_assoc, inv_mul_cancel₀ hsqrt_ne, one_mul]; simp]
          exact S.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _
            ⟨2 * n + 1, by simp [hdiv]⟩))
  | zero =>
      exact ⟨by rw [show continuousMapRe 0 = 0 by ext; simp [continuousMapRe]]; exact S.zero_mem,
        by rw [show continuousMapIm 0 = 0 by ext; simp [continuousMapIm]]; exact S.zero_mem⟩
  | add x y _ _ hx hy =>
      exact ⟨by rw [show continuousMapRe (x + y) = continuousMapRe x + continuousMapRe y by
          ext; simp [continuousMapRe]]; exact S.add_mem hx.1 hy.1,
        by rw [show continuousMapIm (x + y) = continuousMapIm x + continuousMapIm y by
          ext; simp [continuousMapIm]]; exact S.add_mem hx.2 hy.2⟩
  | smul c x _ hx =>
      constructor
      · rw [show continuousMapRe (c • x) =
            c.re • continuousMapRe x - c.im • continuousMapIm x by
          ext; simp [continuousMapRe, continuousMapIm, Complex.mul_re, sub_eq_add_neg]]
        exact S.sub_mem (S.smul_mem _ hx.1) (S.smul_mem _ hx.2)
      · rw [show continuousMapIm (c • x) =
            c.re • continuousMapIm x + c.im • continuousMapRe x by
          ext; simp [continuousMapRe, continuousMapIm, Complex.mul_im]]
        exact S.add_mem (S.smul_mem _ hx.2) (S.smul_mem _ hx.1)

private lemma toLp_re_decomp (h : C(Torus2, ℂ)) (hh : h ∈ Submodule.span ℂ (Set.range fourier2)) :
    ∃ (c : ℝ) (w : L2ZeroTorus2), w ∈ Submodule.span ℝ (Set.range torus2BasisVec) ∧
      (ContinuousMap.toLp 2 haarTorus2 ℝ) (continuousMapRe h) =
        c • constOneL2 + (w : L2Torus2) := by
  have hspan_re := (continuousMapRe_and_Im_mem_span h hh).1
  set v : L2Torus2 := (ContinuousMap.toLp 2 haarTorus2 ℝ) (continuousMapRe h)
  have hv_mem : v ∈ Submodule.span ℝ
      (insert constOneL2 (Set.range (fun m : ℕ ↦ (torus2BasisVec m : L2Torus2)))) := by
    have hmap : v ∈ Submodule.map (ContinuousMap.toLp 2 haarTorus2 ℝ).toLinearMap _ :=
      Submodule.mem_map_of_mem hspan_re
    rw [Submodule.map_span] at hmap
    refine Set.mem_of_mem_of_subset hmap (Submodule.span_mono ?_)
    rintro - ⟨φ, hφ, rfl⟩
    rcases hφ with rfl | ⟨m, rfl⟩
    · exact Set.mem_insert constOneL2 _
    · refine Set.mem_insert_of_mem _ ⟨m, ?_⟩
      rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
      · simp [torus2BasisVec, cosModeZero, cosModeLp]
      · have hdiv : (2 * n + 1) / 2 = n := by omega
        simp [torus2BasisVec, sinModeZero, sinModeLp, hdiv]
  have hv' : v ∈ Submodule.span ℝ {constOneL2} ⊔
      Submodule.map L2ZeroTorus2Submodule.subtype
        (Submodule.span ℝ (Set.range torus2BasisVec)) := by
    refine Set.mem_of_mem_of_subset hv_mem (Submodule.span_le.mpr ?_)
    rintro x (rfl | ⟨m, rfl⟩)
    · exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _))
    · exact Submodule.mem_sup_right ⟨torus2BasisVec m, Submodule.subset_span ⟨m, rfl⟩, rfl⟩
  obtain ⟨u₁, hu₁, u₂, hu₂, hsum⟩ := Submodule.mem_sup.mp hv'
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
  obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hu₂
  exact ⟨c, w, hw, hsum.symm⟩

private lemma inner_constOneL2_eq_zero (f : L2ZeroTorus2) :
    ⟪constOneL2, (f : L2Torus2)⟫_ℝ = 0 := by
  have hf := LinearMap.mem_ker.mp f.2
  rwa [ContinuousLinearMap.coe_coe, innerSL_apply_apply] at hf

private lemma toLp_norm_le_continuousMap (g : C(Torus2, ℝ)) :
    ‖g.toLp 2 haarTorus2 ℝ‖ ≤ ‖g‖ := by
  have hsq : ‖g.toLp 2 haarTorus2 ℝ‖ ^ 2 ≤ ‖g‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_toLp_real_eq]
    have hle : ∀ p : Torus2, g p * g p ≤ ‖g‖ ^ 2 := fun p ↦ by
      have hp : |g p| ≤ ‖g‖ := by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm g p
      calc g p * g p = |g p| ^ 2 := by rw [← sq, sq_abs]
        _ ≤ ‖g‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hp 2
    have hg_int : Integrable (fun p : Torus2 ↦ g p * g p) haarTorus2 :=
      (g.continuous.mul g.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc ∫ p : Torus2, g p * g p ∂haarTorus2
        ≤ ∫ _ : Torus2, ‖g‖ ^ 2 ∂haarTorus2 :=
          integral_mono hg_int (integrable_const _) hle
      _ = ‖g‖ ^ 2 := by simp
  nlinarith [norm_nonneg (g.toLp 2 haarTorus2 ℝ), norm_nonneg g]

private lemma dist_continuousMapRe_le (g : C(Torus2, ℝ)) (h : C(Torus2, ℂ)) :
    dist g (continuousMapRe h) ≤ dist (continuousMapOfReal g) h := by
  rw [dist_eq_norm, dist_eq_norm, ContinuousMap.norm_le _ (norm_nonneg _)]
  intro p
  have hle1 : ‖g p - (h p).re‖ ≤ ‖continuousMapOfReal g p - h p‖ := by
    simpa [continuousMapOfReal, continuousMapRe] using
      Complex.abs_re_le_norm (continuousMapOfReal g p - h p)
  exact hle1.trans (ContinuousMap.norm_coe_le_norm (continuousMapOfReal g - h) p)

lemma span_torus2BasisVec_closure_eq_top :
    (Submodule.span ℝ (Set.range torus2BasisVec)).topologicalClosure = ⊤ := by
  rw [eq_top_iff]; intro f _
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  intro ε hε
  have hdense_C : DenseRange (ContinuousMap.toLp 2 haarTorus2 ℝ : C(Torus2, ℝ) →L[ℝ] L2Torus2) :=
    ContinuousMap.toLp_denseRange ℝ haarTorus2 ℝ (by simp)
  obtain ⟨g, hg_dist⟩ := hdense_C.exists_dist_lt (f : L2Torus2) (half_pos hε)
  have hgℂ : continuousMapOfReal g ∈
      (Submodule.span ℂ (Set.range fourier2)).topologicalClosure := by
    rw [span_fourier2_closure_eq_top]; trivial
  obtain ⟨h, hh_mem, hh_dist⟩ := Metric.mem_closure_iff.mp hgℂ (ε / 2) (half_pos hε)
  have hre_dist : dist g (continuousMapRe h) < ε / 2 :=
    (dist_continuousMapRe_le g h).trans_lt hh_dist
  obtain ⟨c, w, hw_mem, hv_eq⟩ := toLp_re_decomp h hh_mem
  have hdiff_norm : dist ((ContinuousMap.toLp 2 haarTorus2 ℝ) g)
      ((ContinuousMap.toLp 2 haarTorus2 ℝ) (continuousMapRe h)) ≤ ‖g - continuousMapRe h‖ := by
    rw [dist_eq_norm, ← map_sub]
    exact toLp_norm_le_continuousMap (g - continuousMapRe h)
  have hf_dist_v : dist (f : L2Torus2) ((ContinuousMap.toLp 2 haarTorus2 ℝ) (continuousMapRe h)) <
      ε := by
    calc dist (f : L2Torus2) ((ContinuousMap.toLp 2 haarTorus2 ℝ) (continuousMapRe h))
        ≤ dist (f : L2Torus2) ((ContinuousMap.toLp 2 haarTorus2 ℝ) g) +
          dist ((ContinuousMap.toLp 2 haarTorus2 ℝ) g)
            ((ContinuousMap.toLp 2 haarTorus2 ℝ) (continuousMapRe h)) := dist_triangle _ _ _
      _ ≤ dist (f : L2Torus2) ((ContinuousMap.toLp 2 haarTorus2 ℝ) g) +
          ‖g - continuousMapRe h‖ := add_le_add le_rfl hdiff_norm
      _ < ε / 2 + ε / 2 := add_lt_add hg_dist (by simpa [dist_eq_norm] using hre_dist)
      _ = ε := add_halves ε
  have horth : ⟪(f : L2Torus2) - (w : L2Torus2), c • constOneL2⟫_ℝ = 0 := by
    have hf0 : ⟪(f : L2Torus2), constOneL2⟫_ℝ = 0 :=
      (real_inner_comm _ _).trans (inner_constOneL2_eq_zero f)
    have hw0 : ⟪(w : L2Torus2), constOneL2⟫_ℝ = 0 :=
      (real_inner_comm _ _).trans (inner_constOneL2_eq_zero w)
    rw [inner_sub_left, inner_smul_right, inner_smul_right, hf0, hw0, mul_zero, sub_zero]
  have hsq : ‖(f : L2Torus2) - (w : L2Torus2)‖ ^ 2 ≤
      ‖(f : L2Torus2) - (ContinuousMap.toLp 2 haarTorus2 ℝ) (continuousMapRe h)‖ ^ 2 := by
    have hsub : (f : L2Torus2) - (ContinuousMap.toLp 2 haarTorus2 ℝ) (continuousMapRe h) =
        ((f : L2Torus2) - (w : L2Torus2)) - c • constOneL2 := by
      rw [hv_eq]; abel
    rw [hsub, norm_sub_sq_real ((f : L2Torus2) - (w : L2Torus2)) (c • constOneL2),
      horth, mul_zero, sub_zero]
    linarith [sq_nonneg ‖c • constOneL2‖]
  have hdist_w : dist f w < ε := by
    rw [Subtype.dist_eq, dist_eq_norm]
    exact (le_of_sq_le_sq hsq (norm_nonneg _)).trans_lt (by simpa [dist_eq_norm] using hf_dist_v)
  exact ⟨w, hw_mem, by simpa [dist_comm] using hdist_w⟩

/-- The real trigonometric orthonormal Hilbert basis of `L²_0(𝕋²; ℝ)`. -/
def torus2FourierBasis : HilbertBasis ℕ ℝ L2ZeroTorus2 :=
  HilbertBasis.mk orthonormal_torus2BasisVec span_torus2BasisVec_closure_eq_top.ge

@[simp]
lemma coe_torus2FourierBasis : ⇑torus2FourierBasis = torus2BasisVec :=
  HilbertBasis.coe_mk _ _

end Papers.arxiv_2610_12425
