module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Wildt, Wolfgang Nowak, "Fast
   Karhunen-Loève Expansions via FFT-Accelerated Toeplitz Operators", arXiv:2609.26459,
   https://arxiv.org/abs/2609.26459v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CooleyTukey

/-!
# Constructive Mixed-Radix Cooley--Tukey FFT and 2-3-5-Smooth Arithmetic Complexity

Formalizes constructive 1D and separable `d`-dimensional mixed-radix decimation-in-time
Cooley--Tukey FFT and IFFT over arbitrary positive radix lists `rs : List ℕ` (in particular
2-3-5-smooth lengths `M = 2^a * 3^b * 5^c` from Section 2, line 199 of `arXiv:2609.26459`),
proves exact equality with `ZMod.dft` / `ZMod.dft.symm` and `ZMod.piVarDFT` / `ZMod.piVarIDFT`,
and establishes explicit `O(M log M)` arithmetic operation-count bounds.

## Main declarations

- `IsSmooth235Factors`, `isSmooth235Factors_pos`, `isSmooth235Factors_pos_lt`,
  `two_pow_length_le_prod`
- `mixedRadixFFT`, `mixedRadixIFFTSum`, `mixedRadixIFFT`, `mixedRadixFFT_eq_dft`,
  `mixedRadixIFFT_eq_invDFT`
- `piVarMixedRadixFFT`, `piVarMixedRadixIFFT`, `piVarMixedRadixFFT_eq_piVarDFT`,
  `piVarMixedRadixIFFT_eq_piVarIDFT`
- `mixedRadixFFTOpCount`, `piVarMixedRadixSize`, `piVarMixedRadixOpCount`,
  `mixedRadixFFTOpCount_le_ten_mul_length_mul_prod`, `piVarMixedRadixOpCount_le_real_logb`

## Source correspondence

- `fft_kld.tex` (`arXiv:2609.26459`): Section 2 (lines 199--200, 236--243) and Table 2
  (lines 383--405).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_26459

open scoped BigOperators ZMod

/-- Predicate characterizing 2-3-5-smooth radix factor lists (`lines 199--200`, `236--243`). -/
@[expose] def IsSmooth235Factors (rs : List ℕ) : Prop :=
  ∀ r ∈ rs, r = 2 ∨ r = 3 ∨ r = 5

theorem isSmooth235Factors_pos {rs : List ℕ} (hrs : IsSmooth235Factors rs) :
    ∀ r ∈ rs, 2 ≤ r := fun r hr ↦ by
  rcases hrs r hr with rfl | rfl | rfl <;> decide

theorem isSmooth235Factors_pos_lt {rs : List ℕ} (hrs : IsSmooth235Factors rs) :
    ∀ r ∈ rs, 0 < r := fun r hr ↦ lt_of_lt_of_le (by decide) (isSmooth235Factors_pos hrs r hr)

private lemma prod_pos_of_pos {rs : List ℕ} (hrs : ∀ r ∈ rs, 0 < r) : 0 < rs.prod :=
  List.prod_pos hrs

private def mixedRadixSplitEquiv (r q : ℕ) (hr : 0 < r) (hq : 0 < q) :
    Fin r × ZMod q ≃ ZMod (r * q) where
  toFun p := ((r * p.2.val + p.1.val : ℕ) : ZMod (r * q))
  invFun j := (⟨j.val % r, Nat.mod_lt _ hr⟩, ((j.val / r : ℕ) : ZMod q))
  left_inv p := by
    have : NeZero (r * q) := ⟨Nat.mul_ne_zero hr.ne' hq.ne'⟩
    have : NeZero q := ⟨hq.ne'⟩
    have hlt : r * p.2.val + p.1.val < r * q := by
      have hp1 := p.1.isLt; have hp2 := p.2.val_lt; nlinarith
    dsimp only
    rw [ZMod.val_natCast_of_lt hlt]
    refine Prod.ext (Fin.ext ?_) ?_
    · change (r * p.2.val + p.1.val) % r = p.1.val
      rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt p.1.isLt]
    · change ((r * p.2.val + p.1.val) / r : ZMod q) = p.2
      rw [Nat.mul_add_div hr, Nat.div_eq_of_lt p.1.isLt, add_zero, ZMod.natCast_zmod_val]
  right_inv j := by
    have : NeZero (r * q) := ⟨Nat.mul_ne_zero hr.ne' hq.ne'⟩
    have : NeZero q := ⟨hq.ne'⟩
    have hj : j.val / r < q := by
      have hlt : j.val < r * q := j.val_lt
      exact (Nat.div_lt_iff_lt_mul hr).mpr (by simpa [mul_comm] using hlt)
    dsimp only
    rw [ZMod.val_natCast_of_lt hj, Nat.div_add_mod, ZMod.natCast_zmod_val]

private lemma stdAddChar_mul_left_mul_val {r q : ℕ} (hr : 0 < r) (hq : 0 < q)
    [NeZero (r * q)] [NeZero q] (j' : ZMod q) (m : ZMod (r * q)) :
    ZMod.stdAddChar (((r * j'.val : ℕ) : ZMod (r * q)) * m) =
      ZMod.stdAddChar (j' * (m.val : ZMod q)) := by
  have hL : ((r * j'.val : ℕ) : ZMod (r * q)) * m =
      ((r * (j'.val : ℤ) * (m.val : ℤ) : ℤ) : ZMod (r * q)) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  have hR : j' * (m.val : ZMod q) = (((j'.val : ℤ) * (m.val : ℤ) : ℤ) : ZMod q) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [hL, hR, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]; congr 1
  have hr_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  push_cast; field_simp

private lemma stdAddChar_mul_right_mul_val {r q : ℕ} (hr : 0 < r) (hq : 0 < q)
    [NeZero (r * q)] [NeZero r] (s : Fin r) (t : ℕ) :
    ZMod.stdAddChar (((q * (s.val * t) : ℕ) : ZMod (r * q))) =
      ZMod.stdAddChar ((s.val : ZMod r) * (t : ZMod r)) := by
  have hR : (s.val : ZMod r) * (t : ZMod r) = (((s.val : ℤ) * (t : ℤ) : ℤ) : ZMod r) := by
    push_cast; rfl
  rw [show ((q * (s.val * t) : ℕ) : ZMod (r * q)) =
      (((q : ℤ) * ((s.val : ℤ) * (t : ℤ)) : ℤ) : ZMod (r * q)) by push_cast; rfl,
    hR, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]; congr 1
  have hr_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  push_cast; field_simp

private lemma stdAddChar_mixedRadix_neg {r q : ℕ} (hr : 0 < r) (hq : 0 < q)
    [NeZero (r * q)] [NeZero q] [NeZero r] (s : Fin r) (j' : ZMod q) (m : ZMod (r * q)) :
    ZMod.stdAddChar (-(((r * j'.val + s.val : ℕ) : ZMod (r * q)) * m)) =
      ZMod.stdAddChar (-((s.val : ZMod r) * ((m.val / q : ℕ) : ZMod r))) *
        ZMod.stdAddChar (-(((s.val * (m.val : ZMod q).val : ℕ) : ZMod (r * q)))) *
          ZMod.stdAddChar (-(j' * (m.val : ZMod q))) := by
  have hsplit1 : -(((r * j'.val + s.val : ℕ) : ZMod (r * q)) * m) =
      -(((r * j'.val : ℕ) : ZMod (r * q)) * m) + -(((s.val : ℕ) : ZMod (r * q)) * m) := by
    push_cast; ring
  have h1 : ZMod.stdAddChar (-(((r * j'.val : ℕ) : ZMod (r * q)) * m)) =
      ZMod.stdAddChar (-(j' * (m.val : ZMod q))) := by
    rw [AddChar.map_neg_eq_inv, AddChar.map_neg_eq_inv, stdAddChar_mul_left_mul_val hr hq]
  have hm_decomp : m.val = q * (m.val / q) + (m.val : ZMod q).val := by
    rw [ZMod.val_natCast, Nat.div_add_mod]
  have hsplit2 : -(((s.val : ℕ) : ZMod (r * q)) * m) =
      -((q * (s.val * (m.val / q)) : ℕ) : ZMod (r * q)) +
        -((s.val * (m.val : ZMod q).val : ℕ) : ZMod (r * q)) := by
    nth_rw 1 [← ZMod.natCast_zmod_val m, hm_decomp]
    push_cast; ring
  have h2 : ZMod.stdAddChar (-((q * (s.val * (m.val / q)) : ℕ) : ZMod (r * q))) =
      ZMod.stdAddChar (-((s.val : ZMod r) * ((m.val / q : ℕ) : ZMod r))) := by
    rw [AddChar.map_neg_eq_inv, AddChar.map_neg_eq_inv, stdAddChar_mul_right_mul_val hr hq]
  rw [hsplit1, AddChar.map_add_eq_mul, h1, hsplit2, AddChar.map_add_eq_mul, h2]; ring

private lemma stdAddChar_mixedRadix_pos {r q : ℕ} (hr : 0 < r) (hq : 0 < q)
    [NeZero (r * q)] [NeZero q] [NeZero r] (s : Fin r) (j' : ZMod q) (x : ZMod (r * q)) :
    ZMod.stdAddChar (((r * j'.val + s.val : ℕ) : ZMod (r * q)) * x) =
      ZMod.stdAddChar ((s.val : ZMod r) * ((x.val / q : ℕ) : ZMod r)) *
        ZMod.stdAddChar (((s.val * (x.val : ZMod q).val : ℕ) : ZMod (r * q))) *
          ZMod.stdAddChar (j' * (x.val : ZMod q)) := by
  have hsplit1 : (((r * j'.val + s.val : ℕ) : ZMod (r * q)) * x) =
      (((r * j'.val : ℕ) : ZMod (r * q)) * x) + (((s.val : ℕ) : ZMod (r * q)) * x) := by
    push_cast; ring
  have hm_decomp : x.val = q * (x.val / q) + (x.val : ZMod q).val := by
    rw [ZMod.val_natCast, Nat.div_add_mod]
  have hsplit2 : (((s.val : ℕ) : ZMod (r * q)) * x) =
      ((q * (s.val * (x.val / q)) : ℕ) : ZMod (r * q)) +
        ((s.val * (x.val : ZMod q).val : ℕ) : ZMod (r * q)) := by
    nth_rw 1 [← ZMod.natCast_zmod_val x, hm_decomp]
    push_cast; ring
  rw [hsplit1, AddChar.map_add_eq_mul, stdAddChar_mul_left_mul_val hr hq, hsplit2,
    AddChar.map_add_eq_mul, stdAddChar_mul_right_mul_val hr hq]; ring

/-- Constructive 1D mixed-radix decimation-in-time Cooley--Tukey FFT on `ZMod rs.prod` for any
factor list `rs : List ℕ` with positive factors (e.g. 2-3-5-smooth lengths). -/
noncomputable def mixedRadixFFT :
    (rs : List ℕ) → (∀ r ∈ rs, 0 < r) → (ZMod rs.prod → ℂ) → (ZMod rs.prod → ℂ)
  | [], _, f => fun _ ↦ f 0
  | r :: rs', hrs, f =>
    have hr : 0 < r := hrs r (by simp)
    have hrs' : ∀ x ∈ rs', 0 < x := fun x hx ↦ hrs x (by simp [hx])
    have hq : 0 < rs'.prod := List.prod_pos hrs'
    have : NeZero (r * rs'.prod) := ⟨Nat.mul_ne_zero hr.ne' hq.ne'⟩
    have : NeZero r := ⟨hr.ne'⟩
    let q := rs'.prod
    let sub : Fin r → ZMod q → ℂ := fun s ↦
      mixedRadixFFT rs' hrs' (fun j' ↦ f ((r * j'.val + s.val : ℕ) : ZMod (r * q)))
    fun m : ZMod (r * q) ↦
      let u : ZMod q := (m.val : ZMod q)
      let t : ZMod r := ((m.val / q : ℕ) : ZMod r)
      ∑ s : Fin r, ZMod.stdAddChar (-((s.val : ZMod r) * t)) *
        (ZMod.stdAddChar (-(((s.val * u.val : ℕ) : ZMod (r * q)))) * sub s u)

/-- Unnormalized constructive 1D mixed-radix Cooley--Tukey inverse sum on `ZMod rs.prod`. -/
noncomputable def mixedRadixIFFTSum :
    (rs : List ℕ) → (∀ r ∈ rs, 0 < r) → (ZMod rs.prod → ℂ) → (ZMod rs.prod → ℂ)
  | [], _, g => fun _ ↦ g 0
  | r :: rs', hrs, g =>
    have hr : 0 < r := hrs r (by simp)
    have hrs' : ∀ x ∈ rs', 0 < x := fun x hx ↦ hrs x (by simp [hx])
    have hq : 0 < rs'.prod := List.prod_pos hrs'
    have : NeZero (r * rs'.prod) := ⟨Nat.mul_ne_zero hr.ne' hq.ne'⟩
    have : NeZero r := ⟨hr.ne'⟩
    let q := rs'.prod
    let sub : Fin r → ZMod q → ℂ := fun s ↦
      mixedRadixIFFTSum rs' hrs' (fun j' ↦ g ((r * j'.val + s.val : ℕ) : ZMod (r * q)))
    fun x : ZMod (r * q) ↦
      let u : ZMod q := (x.val : ZMod q)
      let t : ZMod r := ((x.val / q : ℕ) : ZMod r)
      ∑ s : Fin r, ZMod.stdAddChar ((s.val : ZMod r) * t) *
        (ZMod.stdAddChar (((s.val * u.val : ℕ) : ZMod (r * q))) * sub s u)

/-- Normalized constructive 1D mixed-radix Cooley--Tukey IFFT on `ZMod rs.prod`. -/
noncomputable def mixedRadixIFFT (rs : List ℕ) (hrs : ∀ r ∈ rs, 0 < r)
    (g : ZMod rs.prod → ℂ) : ZMod rs.prod → ℂ :=
  ((rs.prod : ℂ)⁻¹) • mixedRadixIFFTSum rs hrs g

private lemma dft_mul_step_eq {r q : ℕ} (hr : 0 < r) (hq : 0 < q)
    [NeZero r] [NeZero q] [NeZero (r * q)] (f : ZMod (r * q) → ℂ) (m : ZMod (r * q)) :
    (∑ s : Fin r, ZMod.stdAddChar (-((s.val : ZMod r) * ((m.val / q : ℕ) : ZMod r))) *
        (ZMod.stdAddChar (-(((s.val * (m.val : ZMod q).val : ℕ) : ZMod (r * q)))) *
          𝓕 (fun j' : ZMod q ↦ f ((r * j'.val + s.val : ℕ) : ZMod (r * q))) (m.val : ZMod q))) =
      𝓕 f m := by
  symm
  rw [ZMod.dft_apply, ← (mixedRadixSplitEquiv r q hr hq).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [ZMod.dft_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  change ZMod.stdAddChar (-(((r * j'.val + s.val : ℕ) : ZMod (r * q)) * m)) *
      f ((r * j'.val + s.val : ℕ) : ZMod (r * q)) = _
  rw [stdAddChar_mixedRadix_neg hr hq s j' m, smul_eq_mul]; ring

private lemma invDFTSum_mul_step_eq {r q : ℕ} (hr : 0 < r) (hq : 0 < q)
    [NeZero r] [NeZero q] [NeZero (r * q)] (g : ZMod (r * q) → ℂ) (x : ZMod (r * q)) :
    (∑ s : Fin r, ZMod.stdAddChar ((s.val : ZMod r) * ((x.val / q : ℕ) : ZMod r)) *
        (ZMod.stdAddChar (((s.val * (x.val : ZMod q).val : ℕ) : ZMod (r * q))) *
          ∑ j' : ZMod q, ZMod.stdAddChar (j' * (x.val : ZMod q)) *
            g ((r * j'.val + s.val : ℕ) : ZMod (r * q)))) =
      ∑ j : ZMod (r * q), ZMod.stdAddChar (j * x) * g j := by
  symm
  rw [← (mixedRadixSplitEquiv r q hr hq).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  change ZMod.stdAddChar (((r * j'.val + s.val : ℕ) : ZMod (r * q)) * x) *
      g ((r * j'.val + s.val : ℕ) : ZMod (r * q)) = _
  rw [stdAddChar_mixedRadix_pos hr hq s j' x]; ring

private lemma dft_zmod_one_eq (f : ZMod 1 → ℂ) (m : ZMod 1) : f 0 = 𝓕 f m := by
  have hm : m = 0 := Subsingleton.elim m 0
  subst hm
  rw [ZMod.dft_apply, Finset.sum_eq_single (0 : ZMod 1)
    (fun b _ hb ↦ absurd (Subsingleton.elim b 0) hb)
    (fun h ↦ absurd (Finset.mem_univ (0 : ZMod 1)) h)]
  simp

private lemma sum_zmod_one_eq (g : ZMod 1 → ℂ) (x : ZMod 1) :
    g 0 = ∑ j : ZMod 1, ZMod.stdAddChar (j * x) * g j := by
  have hx : x = 0 := Subsingleton.elim x 0
  subst hx
  rw [Finset.sum_eq_single (0 : ZMod 1)
    (fun b _ hb ↦ absurd (Subsingleton.elim b 0) hb)
    (fun h ↦ absurd (Finset.mem_univ (0 : ZMod 1)) h)]
  simp

/-- Exact correctness of `mixedRadixFFT`: for any list of positive radices `rs`,
`mixedRadixFFT rs hrs f = 𝓕 f`. -/
theorem mixedRadixFFT_eq_dft :
    ∀ (rs : List ℕ) (hrs : ∀ r ∈ rs, 0 < r) [NeZero rs.prod] (f : ZMod rs.prod → ℂ),
      mixedRadixFFT rs hrs f = 𝓕 f
  | [], _, _, f => by
    ext m; exact dft_zmod_one_eq f m
  | r :: rs', hrs, _, f => by
    have hr : 0 < r := hrs r (by simp)
    have hrs' : ∀ x ∈ rs', 0 < x := fun x hx ↦ hrs x (by simp [hx])
    have hq : 0 < rs'.prod := List.prod_pos hrs'
    have : NeZero (r * rs'.prod) := ⟨Nat.mul_ne_zero hr.ne' hq.ne'⟩
    have : NeZero rs'.prod := ⟨hq.ne'⟩
    have : NeZero r := ⟨hr.ne'⟩
    ext m
    have ih : ∀ s : Fin r,
        mixedRadixFFT rs' hrs' (fun j' ↦ f ((r * j'.val + s.val : ℕ) : ZMod (r * rs'.prod))) =
          𝓕 (fun j' ↦ f ((r * j'.val + s.val : ℕ) : ZMod (r * rs'.prod))) :=
      fun s ↦ mixedRadixFFT_eq_dft rs' hrs' _
    change (∑ s : Fin r,
        ZMod.stdAddChar (-((s.val : ZMod r) * ((m.val / rs'.prod : ℕ) : ZMod r))) *
          (ZMod.stdAddChar
              (-(((s.val * (m.val : ZMod rs'.prod).val : ℕ) : ZMod (r * rs'.prod)))) *
            mixedRadixFFT rs' hrs'
              (fun j' ↦ f ((r * j'.val + s.val : ℕ) : ZMod (r * rs'.prod)))
              (m.val : ZMod rs'.prod))) = _
    simp_rw [ih]
    exact dft_mul_step_eq hr hq f m

private lemma mixedRadixIFFTSum_eq_sum :
    ∀ (rs : List ℕ) (hrs : ∀ r ∈ rs, 0 < r) [NeZero rs.prod]
      (g : ZMod rs.prod → ℂ) (x : ZMod rs.prod),
      mixedRadixIFFTSum rs hrs g x = ∑ j : ZMod rs.prod, ZMod.stdAddChar (j * x) * g j
  | [], _, _, g, x => sum_zmod_one_eq g x
  | r :: rs', hrs, _, g, x => by
    have hr : 0 < r := hrs r (by simp)
    have hrs' : ∀ y ∈ rs', 0 < y := fun y hy ↦ hrs y (by simp [hy])
    have hq : 0 < rs'.prod := List.prod_pos hrs'
    have : NeZero (r * rs'.prod) := ⟨Nat.mul_ne_zero hr.ne' hq.ne'⟩
    have : NeZero rs'.prod := ⟨hq.ne'⟩
    have : NeZero r := ⟨hr.ne'⟩
    have ih : ∀ s : Fin r,
        ∀ u : ZMod rs'.prod,
          mixedRadixIFFTSum rs' hrs'
              (fun j' ↦ g ((r * j'.val + s.val : ℕ) : ZMod (r * rs'.prod))) u =
            ∑ j' : ZMod rs'.prod, ZMod.stdAddChar (j' * u) *
              g ((r * j'.val + s.val : ℕ) : ZMod (r * rs'.prod)) :=
      fun s u ↦ mixedRadixIFFTSum_eq_sum rs' hrs' _ u
    change (∑ s : Fin r,
        ZMod.stdAddChar ((s.val : ZMod r) * ((x.val / rs'.prod : ℕ) : ZMod r)) *
          (ZMod.stdAddChar
              (((s.val * (x.val : ZMod rs'.prod).val : ℕ) : ZMod (r * rs'.prod))) *
            mixedRadixIFFTSum rs' hrs'
              (fun j' ↦ g ((r * j'.val + s.val : ℕ) : ZMod (r * rs'.prod)))
              (x.val : ZMod rs'.prod))) = _
    simp_rw [ih]
    exact invDFTSum_mul_step_eq hr hq g x

/-- Exact correctness of `mixedRadixIFFT`: `mixedRadixIFFT rs hrs g = 𝓕⁻ g`. -/
theorem mixedRadixIFFT_eq_invDFT {rs : List ℕ} (hrs : ∀ r ∈ rs, 0 < r) [NeZero rs.prod]
    (g : ZMod rs.prod → ℂ) : mixedRadixIFFT rs hrs g = 𝓕⁻ g := by
  ext x
  rw [mixedRadixIFFT, Pi.smul_apply, smul_eq_mul, mixedRadixIFFTSum_eq_sum rs hrs,
    ZMod.invDFT_apply, smul_eq_mul]
  simp_rw [smul_eq_mul]

/-- Separable `d`-dimensional mixed-radix Cooley--Tukey FFT on `(k : Fin d) → ZMod (rs k).prod`. -/
noncomputable def piVarMixedRadixFFT {d : ℕ} (rs : Fin d → List ℕ)
    (hrs : ∀ k r, r ∈ rs k → 0 < r)
    (f : ((k : Fin d) → ZMod (rs k).prod) → ℂ) : ((k : Fin d) → ZMod (rs k).prod) → ℂ :=
  (List.finRange d).foldl
    (fun acc k ↦ ZMod.axisTransform (fun j ↦ (rs j).prod) k (mixedRadixFFT (rs k) (hrs k)) acc) f

/-- Separable `d`-dimensional mixed-radix Cooley--Tukey IFFT on
`(k : Fin d) → ZMod (rs k).prod`. -/
noncomputable def piVarMixedRadixIFFT {d : ℕ} (rs : Fin d → List ℕ)
    (hrs : ∀ k r, r ∈ rs k → 0 < r)
    (g : ((k : Fin d) → ZMod (rs k).prod) → ℂ) : ((k : Fin d) → ZMod (rs k).prod) → ℂ :=
  (List.finRange d).foldl
    (fun acc k ↦
      ZMod.axisTransform (fun j ↦ (rs j).prod) k (mixedRadixIFFT (rs k) (hrs k)) acc) g

/-- Correctness of the separable `d`-dimensional mixed-radix FFT against `ZMod.piVarDFT`. -/
theorem piVarMixedRadixFFT_eq_piVarDFT {d : ℕ} (rs : Fin d → List ℕ)
    (hrs : ∀ k r, r ∈ rs k → 0 < r) [∀ k, NeZero (rs k).prod]
    (f : ((k : Fin d) → ZMod (rs k).prod) → ℂ) :
    piVarMixedRadixFFT rs hrs f = ZMod.piVarDFT (fun j ↦ (rs j).prod) f :=
  ZMod.foldl_axisTransform_eq_piVarDFT (fun j ↦ (rs j).prod)
    (fun k ↦ mixedRadixFFT (rs k) (hrs k)) (fun k g ↦ mixedRadixFFT_eq_dft (rs k) (hrs k) g) f

/-- Correctness of the separable `d`-dimensional mixed-radix IFFT against `ZMod.piVarIDFT`. -/
theorem piVarMixedRadixIFFT_eq_piVarIDFT {d : ℕ} (rs : Fin d → List ℕ)
    (hrs : ∀ k r, r ∈ rs k → 0 < r) [∀ k, NeZero (rs k).prod]
    (g : ((k : Fin d) → ZMod (rs k).prod) → ℂ) :
    piVarMixedRadixIFFT rs hrs g = ZMod.piVarIDFT (fun j ↦ (rs j).prod) g :=
  ZMod.foldl_axisTransform_eq_piVarIDFT (fun j ↦ (rs j).prod)
    (fun k ↦ mixedRadixIFFT (rs k) (hrs k)) (fun k g' ↦ mixedRadixIFFT_eq_invDFT (hrs k) g') g

/-- Exact complex arithmetic operation count of `mixedRadixFFT rs`: at stage `r :: rs'`, executes
`r` recursive sub-DFTs plus `(r - 1) * q` twiddle mults and `q` size-`r` DFTs (`r * (2 * r - 1)`
ops each), totaling `(2 * r ^ 2 - 1) * rs'.prod`. -/
@[expose] def mixedRadixFFTOpCount : List ℕ → ℕ
  | [] => 0
  | r :: rs' => r * mixedRadixFFTOpCount rs' + (2 * r ^ 2 - 1) * rs'.prod

/-- Total padded array cardinality `M = ∏ k, (rs k).prod` for mixed-radix padding `rs`. -/
@[expose] def piVarMixedRadixSize {d : ℕ} (rs : Fin d → List ℕ) : ℕ := ∏ k : Fin d, (rs k).prod
theorem piVarMixedRadixSize_def {d : ℕ} (rs : Fin d → List ℕ) :
    piVarMixedRadixSize rs = ∏ k : Fin d, (rs k).prod := rfl

/-- Total complex arithmetic operation count of `piVarMixedRadixFFT rs`. -/
@[expose] def piVarMixedRadixOpCount {d : ℕ} (rs : Fin d → List ℕ) : ℕ :=
  ∑ k : Fin d, (∏ j ∈ Finset.univ.erase k, (rs j).prod) * mixedRadixFFTOpCount (rs k)

/-- For any 2-3-5-smooth factorization `rs`, `2 ^ rs.length ≤ rs.prod`. -/
theorem two_pow_length_le_prod {rs : List ℕ} (hrs : ∀ r ∈ rs, 2 ≤ r) : 2 ^ rs.length ≤ rs.prod := by
  induction rs with
  | nil => simp
  | cons r rs' ih =>
    have hr : 2 ≤ r := hrs r (by simp)
    have ih' := ih fun x hx ↦ hrs x (by simp [hx])
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul hr ih'

/-- Linear-logarithmic upper bound for 1D 2-3-5-smooth FFT:
`mixedRadixFFTOpCount rs ≤ 10 * rs.length * rs.prod`. -/
theorem mixedRadixFFTOpCount_le_ten_mul_length_mul_prod {rs : List ℕ}
    (hrs : IsSmooth235Factors rs) :
    mixedRadixFFTOpCount rs ≤ 10 * rs.length * rs.prod := by
  induction rs with
  | nil => simp [mixedRadixFFTOpCount]
  | cons r rs' ih =>
    have hr_mem : r = 2 ∨ r = 3 ∨ r = 5 := hrs r (by simp)
    have hstage : 2 * r ^ 2 - 1 ≤ 10 * r := by rcases hr_mem with rfl | rfl | rfl <;> decide
    have ih' := ih fun x hx ↦ hrs x (by simp [hx])
    rw [mixedRadixFFTOpCount, List.length_cons, List.prod_cons]
    calc r * mixedRadixFFTOpCount rs' + (2 * r ^ 2 - 1) * rs'.prod
        ≤ r * (10 * rs'.length * rs'.prod) + (10 * r) * rs'.prod :=
          Nat.add_le_add (Nat.mul_le_mul_left r ih') (Nat.mul_le_mul_right _ hstage)
      _ = 10 * (rs'.length + 1) * (r * rs'.prod) := by ring

/-- Multi-axis `O(M log M)` bound for 2-3-5-smooth FFT:
`piVarMixedRadixOpCount rs ≤ 10 * (∑ k, (rs k).length) * piVarMixedRadixSize rs` and
`(piVarMixedRadixOpCount rs : ℝ) ≤ 10 * M * Real.logb 2 M`. -/
theorem piVarMixedRadixOpCount_le_real_logb {d : ℕ} (rs : Fin d → List ℕ)
    (hrs : ∀ k, IsSmooth235Factors (rs k)) :
    piVarMixedRadixOpCount rs ≤ 10 * (∑ k : Fin d, (rs k).length) * piVarMixedRadixSize rs ∧
      (piVarMixedRadixOpCount rs : ℝ) ≤
        10 * (piVarMixedRadixSize rs : ℝ) * Real.logb 2 (piVarMixedRadixSize rs : ℝ) := by
  have hterm : ∀ k : Fin d,
      (∏ j ∈ Finset.univ.erase k, (rs j).prod) * (rs k).prod = piVarMixedRadixSize rs :=
    fun k ↦ by
      rw [piVarMixedRadixSize, mul_comm]
      exact Finset.mul_prod_erase Finset.univ (fun j ↦ (rs j).prod) (Finset.mem_univ k)
  have hnat : piVarMixedRadixOpCount rs ≤
      10 * (∑ k : Fin d, (rs k).length) * piVarMixedRadixSize rs := by
    calc piVarMixedRadixOpCount rs
        ≤ ∑ k : Fin d, (∏ j ∈ Finset.univ.erase k, (rs j).prod) *
            (10 * (rs k).length * (rs k).prod) :=
          Finset.sum_le_sum fun k _ ↦
            Nat.mul_le_mul_left _ (mixedRadixFFTOpCount_le_ten_mul_length_mul_prod (hrs k))
      _ = ∑ k : Fin d, (10 * (rs k).length) * piVarMixedRadixSize rs :=
          Finset.sum_congr rfl fun k _ ↦ by
            calc (∏ j ∈ Finset.univ.erase k, (rs j).prod) * (10 * (rs k).length * (rs k).prod)
                = (10 * (rs k).length) * ((∏ j ∈ Finset.univ.erase k, (rs j).prod) * (rs k).prod) :=
                  by ring
              _ = (10 * (rs k).length) * piVarMixedRadixSize rs := by rw [hterm k]
      _ = (∑ k : Fin d, 10 * (rs k).length) * piVarMixedRadixSize rs :=
          (Finset.sum_mul Finset.univ (fun k ↦ 10 * (rs k).length) _).symm
      _ = 10 * (∑ k : Fin d, (rs k).length) * piVarMixedRadixSize rs := by
          rw [← Finset.mul_sum]
  have hpow : 2 ^ (∑ k : Fin d, (rs k).length) ≤ piVarMixedRadixSize rs := by
    rw [← Finset.prod_pow_eq_pow_sum, piVarMixedRadixSize]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun k _ ↦
      two_pow_length_le_prod (isSmooth235Factors_pos (hrs k))
  have hMpos : (0 : ℝ) < (piVarMixedRadixSize rs : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun k _ ↦ prod_pos_of_pos (isSmooth235Factors_pos_lt (hrs k)))
  have hlog : ((∑ k : Fin d, (rs k).length : ℕ) : ℝ) ≤
      Real.logb 2 (piVarMixedRadixSize rs : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hMpos, Real.rpow_natCast]
    exact_mod_cast hpow
  refine ⟨hnat, ?_⟩
  calc (piVarMixedRadixOpCount rs : ℝ)
      ≤ ((10 * (∑ k : Fin d, (rs k).length) * piVarMixedRadixSize rs : ℕ) : ℝ) := by
        exact_mod_cast hnat
    _ = 10 * (piVarMixedRadixSize rs : ℝ) * ((∑ k : Fin d, (rs k).length : ℕ) : ℝ) := by
        push_cast; ring
    _ ≤ 10 * (piVarMixedRadixSize rs : ℝ) * Real.logb 2 (piVarMixedRadixSize rs : ℝ) := by
        gcongr

end Papers.arxiv_2609_26459
