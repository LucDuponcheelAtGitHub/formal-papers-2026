module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pravesh K. Kothari, Andrew D. Lin, "An
   Approximate Cauchy-Schwarz Inequality and Improved Bounds for Sherali-Adams Refutation of
   Semirandom CSPs", arXiv:2608.18048v1, https://arxiv.org/abs/2608.18048. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18048.KikuchiMatrices
import Papers.arxiv_2608_18048.ReadKChernoff
public import Papers.arxiv_2608_18048.TraceMethod

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Existence of Induced 2-XOR Spectral Certificates (Lemma 4.12)

This module formalizes Lemma 4.12 of `arXiv:2608.18048v1` under
standard Lean axioms, in both the exact no-double-edge form (for the odd-$k$ partitions
$\mathcal{H}'$ and $\mathcal{H}''$) and a general form (allowing opposing pairs
$(S, T), (T, S) \in \mathcal{B}$, as in `evenInducedTwoXOR`).

## Main declarations

- `exists_induced_spectral_certificate_whp_of_no_double_edges`: Lemma 4.12 under
  `(S, T) ∈ φ.pairs → (T, S) ∉ φ.pairs`.
- `exists_induced_spectral_certificate_whp`: general Lemma 4.12 for arbitrary `InducedTwoXOR H`.

## Source correspondence

- `main.tex` (`arXiv:2608.18048v1`), Section 4.1 & Section 4.3,
  Lemma 4.12 (lines 600–603, 673–686).
-/

public section
noncomputable section

namespace Papers.arxiv_2608_18048

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal Matrix.Norms.L2Operator

private lemma five_ninths_le_log_two_ic : (5 / 9 : ℝ) ≤ Real.log 2 := by
  have h1 : Real.exp (2 / 3 : ℝ) ≤ 2 := by
    have h3 : Real.exp (2 / 3 : ℝ) ^ 3 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    have hlt : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have h2 : Real.exp 2 < 8 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 1]
    nlinarith [Real.exp_pos (2 / 3), sq_nonneg (Real.exp (2 / 3 : ℝ) - 2)]
  have h2 := Real.log_le_log (Real.exp_pos _) h1
  rw [Real.log_exp] at h2
  linarith

private lemma exp_four_thirds_mul_le_four_mul {u : ℝ} (hu : u ∈ Set.Icc (5 / 9 : ℝ) (10 / 9 : ℝ)) :
    Real.exp ((4 / 3 : ℝ) * u) ≤ 4 * u := by
  have hexp_inv : ∀ t : ℝ, t < 1 → Real.exp t ≤ (1 - t)⁻¹ := fun t ht ↦ by
    have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
    calc Real.exp t = (Real.exp (-t))⁻¹ := by rw [Real.exp_neg, inv_inv]
      _ ≤ (1 - t)⁻¹ := inv_anti₀ (by linarith) h1
  have hL : Real.exp (20 / 27 : ℝ) ≤ 20 / 9 := by
    have hstep : Real.exp (5 / 54 : ℝ) ≤ 54 / 49 := by
      simpa [show (1 - (5 / 54 : ℝ))⁻¹ = 54 / 49 by norm_num] using
        hexp_inv (5 / 54) (by norm_num)
    calc Real.exp (20 / 27 : ℝ) = Real.exp (5 / 54 : ℝ) ^ 8 := by
          rw [← Real.exp_nat_mul]; congr 1; norm_num
      _ ≤ (54 / 49 : ℝ) ^ 8 := pow_le_pow_left₀ (Real.exp_pos _).le hstep 8
      _ ≤ 20 / 9 := by norm_num
  have hR : Real.exp (40 / 27 : ℝ) ≤ 40 / 9 := by
    have hstep : Real.exp (13 / 432 : ℝ) ≤ 432 / 419 := by
      simpa [show (1 - (13 / 432 : ℝ))⁻¹ = 432 / 419 by norm_num] using
        hexp_inv (13 / 432) (by norm_num)
    have h13 : Real.exp (13 / 27 : ℝ) ≤ (432 / 419 : ℝ) ^ 16 := by
      calc Real.exp (13 / 27 : ℝ) = Real.exp (13 / 432 : ℝ) ^ 16 := by
            rw [← Real.exp_nat_mul]; congr 1; norm_num
        _ ≤ (432 / 419 : ℝ) ^ 16 := pow_le_pow_left₀ (Real.exp_pos _).le hstep 16
    calc Real.exp (40 / 27 : ℝ) = Real.exp 1 * Real.exp (13 / 27 : ℝ) := by
          rw [← Real.exp_add]; congr 1; norm_num
      _ ≤ 2.7182818286 * (432 / 419 : ℝ) ^ 16 :=
          mul_le_mul Real.exp_one_lt_d9.le h13 (Real.exp_pos _).le (by norm_num)
      _ ≤ 40 / 9 := by norm_num
  let a : ℝ := (10 / 9 - u) / (5 / 9)
  let b : ℝ := (u - 5 / 9) / (5 / 9)
  have ha : 0 ≤ a := by dsimp [a]; linarith [hu.2]
  have hb : 0 ≤ b := by dsimp [b]; linarith [hu.1]
  have hab : a + b = 1 := by dsimp [a, b]; ring
  have hconv := convexOn_exp.2 (Set.mem_univ (20 / 27 : ℝ)) (Set.mem_univ (40 / 27 : ℝ)) ha hb hab
  have hx_eq : a • (20 / 27 : ℝ) + b • (40 / 27 : ℝ) = (4 / 3 : ℝ) * u := by
    dsimp [a, b]; ring
  have hrhs_eq : a • (20 / 9 : ℝ) + b • (40 / 9 : ℝ) = 4 * u := by
    dsimp [a, b]; ring
  rw [hx_eq] at hconv
  calc Real.exp ((4 / 3 : ℝ) * u) ≤ a • Real.exp (20 / 27 : ℝ) + b • Real.exp (40 / 27 : ℝ) :=
        hconv
    _ ≤ a • (20 / 9 : ℝ) + b • (40 / 9 : ℝ) := by
        simp only [smul_eq_mul]; gcongr
    _ = 4 * u := hrhs_eq

private lemma induced_trace_markov_bound {n k r : ℕ} (hn2 : 2 ≤ n) (hk1 : 1 ≤ k)
    (hr_def : r = max 1 ⌊(9 / 5 : ℝ) * ((k : ℝ) * Real.log (n : ℝ))⌋₊)
    {C0 t_thr : ℝ}
    (hratio_sq : (2 * C0 / t_thr) ^ 2 ≤ (r : ℝ) / (4 * ((k : ℝ) * Real.log (n : ℝ)))) :
    (n : ℝ) ^ k * (2 * C0) ^ (2 * r) / t_thr ^ (2 * r) ≤
      (n : ℝ) ^ (-((1 / 3 : ℝ) * (k : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let x : ℝ := (k : ℝ) * Real.log (n : ℝ)
  have hx_ge : (5 / 9 : ℝ) ≤ x := by
    have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    nlinarith [five_ninths_le_log_two_ic.trans
      (Real.log_le_log (by norm_num) (by exact_mod_cast hn2 : (2 : ℝ) ≤ (n : ℝ)))]
  have hx_pos : 0 < x := by linarith
  have hfloor_ge1 : 1 ≤ ⌊(9 / 5 : ℝ) * x⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hr_eq : r = ⌊(9 / 5 : ℝ) * x⌋₊ := by rw [hr_def, max_eq_right hfloor_ge1]
  have hr_pos : (0 : ℝ) < (r : ℝ) := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_eq ▸ hfloor_ge1
    linarith
  have hr_le : (r : ℝ) ≤ (9 / 5 : ℝ) * x := hr_eq ▸ Nat.floor_le (by positivity)
  have hr_ge : (9 / 5 : ℝ) * x ≤ 2 * (r : ℝ) := by
    have h1 : (9 / 5 : ℝ) * x < (r : ℝ) + 1 := hr_eq ▸ Nat.lt_floor_add_one _
    have h2 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_eq ▸ hfloor_ge1
    linarith
  have hu_mem : x / (r : ℝ) ∈ Set.Icc (5 / 9 : ℝ) (10 / 9 : ℝ) := by
    refine ⟨(le_div_iff₀ hr_pos).mpr (by linarith), (div_le_iff₀ hr_pos).mpr (by linarith)⟩
  have hexp_u := exp_four_thirds_mul_le_four_mul hu_mem
  have hbase : (r : ℝ) / (4 * x) ≤ Real.exp (-(4 / 3 : ℝ) * (x / (r : ℝ))) := by
    have h4u_pos : 0 < 4 * (x / (r : ℝ)) := by positivity
    have hinv := inv_anti₀ (Real.exp_pos _) hexp_u
    rw [← Real.exp_neg] at hinv
    calc (r : ℝ) / (4 * x) = (4 * (x / (r : ℝ)))⁻¹ := by field_simp
      _ ≤ Real.exp (-((4 / 3 : ℝ) * (x / (r : ℝ)))) := hinv
      _ = Real.exp (-(4 / 3 : ℝ) * (x / (r : ℝ))) := by congr 1; ring
  have hpow_r : ((2 * C0 / t_thr) ^ 2) ^ r ≤ (n : ℝ) ^ (-((4 / 3 : ℝ) * (k : ℝ))) := by
    calc ((2 * C0 / t_thr) ^ 2) ^ r
        ≤ ((r : ℝ) / (4 * x)) ^ r :=
          pow_le_pow_left₀ (sq_nonneg _) hratio_sq r
      _ ≤ (Real.exp (-(4 / 3 : ℝ) * (x / (r : ℝ)))) ^ r :=
          pow_le_pow_left₀ (by positivity) hbase r
      _ = Real.exp ((r : ℝ) * (-(4 / 3 : ℝ) * (x / (r : ℝ)))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (-((4 / 3 : ℝ) * (k : ℝ)) * Real.log (n : ℝ)) := by
          congr 1; dsimp [x]; field_simp [hr_pos.ne']
      _ = (n : ℝ) ^ (-((4 / 3 : ℝ) * (k : ℝ))) := by
          rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
  calc (n : ℝ) ^ k * (2 * C0) ^ (2 * r) / t_thr ^ (2 * r)
      = (n : ℝ) ^ k * ((2 * C0 / t_thr) ^ 2) ^ r := by
        rw [div_pow, div_pow, ← pow_mul, ← pow_mul]; ring
    _ ≤ (n : ℝ) ^ k * (n : ℝ) ^ (-((4 / 3 : ℝ) * (k : ℝ))) :=
        mul_le_mul_of_nonneg_left hpow_r (by positivity)
    _ = (n : ℝ) ^ (-((1 / 3 : ℝ) * (k : ℝ))) := by
        rw [← Real.rpow_natCast (n : ℝ) k, ← Real.rpow_add hn_pos]; congr 1; ring

/-- **Lemma 4.12 (no-double-edge form)**: for any induced $2$-XOR
instance $\phi$ with $|\mathcal{S}| \le n^{-\delta} |\mathcal{H}|$ and no opposing pair
$(S, T), (T, S) \in \mathcal{B}$ (satisfied by the odd-$k$ partitions $\mathcal{H}'$ and
$\mathcal{H}''$), there exists a deterministic subset `keep` such that
`zeroPadSubmatrix keep (inducedAdjMatrix φ (b ω))` is an induced $(\gamma, \delta / 5)$-spectral
certificate with failure probability at most $n^{-k / 3}$ under
$\gamma \ge n^{-\delta / 2}$ and $4 \sqrt{k \log n} \le n^{\delta / 20}$. -/
theorem exists_induced_spectral_certificate_whp_of_no_double_edges {Ω : Type*} [MeasurableSpace Ω]
    {P_meas : Measure Ω} {n k : ℕ} (hk1 : 1 ≤ k) (hn2 : 2 ≤ n)
    {H : Finset (Fin k → Fin n)} (φ : InducedTwoXOR H) {b : Ω → (Fin k → Fin n) → ℝ}
    (hSR : IsSemirandomKXOR P_meas H b) {γ δ : ℝ} (hδ0 : 0 < δ)
    (hnd : ∀ S T : List (Fin n), (S, T) ∈ φ.pairs → (T, S) ∉ φ.pairs)
    (hvars : (φ.vars.card : ℝ) ≤ (n : ℝ) ^ (-δ) * (H.card : ℝ))
    (hγ : (n : ℝ) ^ (-δ / 2) ≤ γ)
    (hlog : 4 * Real.sqrt ((k : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) ^ (δ / 20)) :
    ∃ keep : Finset ↥φ.vars,
      P_meas.real {ω | ¬ IsInducedSpectralCertificateAt φ (b ω) γ (δ / 5) keep} ≤
        (n : ℝ) ^ (-((1 / 3 : ℝ) * (k : ℝ))) := by
  classical
  obtain ⟨hProb, hIndep_b, hLaw_b⟩ := (isSemirandomKXOR_def P_meas H b).mp hSR
  have : IsProbabilityMeasure P_meas := hProb
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hvars_nk : φ.vars.card ≤ n ^ k := by
    have hH_nk : (H.card : ℝ) ≤ (n : ℝ) ^ k := by
      exact_mod_cast (Finset.card_le_univ H).trans_eq (by simp [Fintype.card_fin])
    have hnd_le1 : (n : ℝ) ^ (-δ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
    have hle : (φ.vars.card : ℝ) ≤ ((n ^ k : ℕ) : ℝ) := by
      push_cast
      exact hvars.trans ((mul_le_of_le_one_left (Nat.cast_nonneg _) hnd_le1).trans hH_nk)
    exact_mod_cast hle
  let A1 : Matrix ↥φ.vars ↥φ.vars ℝ := inducedAdjMatrix φ (fun _ ↦ 1)
  have hA1_symm : A1.IsSymm := inducedAdjMatrix_isSymm φ (fun _ ↦ 1)
  have habs_eq : ∀ ω, (∀ U ∈ H, b ω U = 1 ∨ b ω U = -1) →
      ∀ S T : ↥φ.vars, |inducedAdjMatrix φ (b ω) S T| = A1 S T := by
    intro ω hb S T
    simp only [A1, inducedAdjMatrix_apply]
    by_cases h1 : (S.1, T.1) ∈ φ.pairs <;> by_cases h2 : (T.1, S.1) ∈ φ.pairs
    · exact absurd h2 (hnd S.1 T.1 h1)
    · simp only [h1, h2, ↓reduceDIte, add_zero]
      rcases hb _ (φ.equiv ⟨(S.1, T.1), h1⟩).2 with h | h <;> simp [h]
    · simp only [h1, h2, ↓reduceDIte, zero_add]
      rcases hb _ (φ.equiv ⟨(T.1, S.1), h2⟩).2 with h | h <;> simp [h]
    · simp [h1, h2]
  have hL1_A1 : matrixL1Norm A1 = 2 * (H.card : ℝ) := by
    rw [matrixL1Norm_def]
    have hpt : ∀ S T : ↥φ.vars, |A1 S T| =
        (if (S.1, T.1) ∈ φ.pairs then (1 : ℝ) else 0) +
        (if (T.1, S.1) ∈ φ.pairs then (1 : ℝ) else 0) := fun S T ↦ by
      simp only [A1, inducedAdjMatrix_apply]; split_ifs <;> norm_num
    simp_rw [hpt, Finset.sum_add_distrib]
    have h1 : (∑ S : ↥φ.vars, ∑ T : ↥φ.vars,
        if (S.1, T.1) ∈ φ.pairs then (1 : ℝ) else 0) = (H.card : ℝ) := by
      have hsub : φ.pairs ⊆ φ.vars ×ˢ φ.vars :=
        fun p hp ↦ Finset.mem_product.mpr (φ.pairs_mem_vars p hp)
      have hin : ∀ S : ↥φ.vars,
          (∑ T : ↥φ.vars, if (S.1, T.1) ∈ φ.pairs then (1 : ℝ) else 0) =
          ∑ T ∈ φ.vars, if (S.1, T) ∈ φ.pairs then (1 : ℝ) else 0 := fun S ↦ by
        rw [Finset.univ_eq_attach, ← Finset.sum_attach φ.vars]
      simp_rw [hin]
      rw [Finset.univ_eq_attach,
        Finset.sum_attach φ.vars (fun S ↦ ∑ T ∈ φ.vars, if (S, T) ∈ φ.pairs then (1 : ℝ) else 0),
        ← Finset.sum_product', ← Finset.sum_subset hsub (fun q _ hq ↦ by simp [hq]),
        show (∑ x ∈ φ.pairs, if (x.1, x.2) ∈ φ.pairs then (1 : ℝ) else 0) =
          ∑ _x ∈ φ.pairs, (1 : ℝ) from Finset.sum_congr rfl (fun q hq ↦ by simp [hq]),
        Finset.sum_const, nsmul_eq_mul, mul_one, φ.card_pairs_eq]
    have h2 : (∑ S : ↥φ.vars, ∑ T : ↥φ.vars,
        if (T.1, S.1) ∈ φ.pairs then (1 : ℝ) else 0) = (H.card : ℝ) := by
      rw [Finset.sum_comm, h1]
    rw [h1, h2]; ring
  obtain ⟨keep, _, hkeep_row, hkeep_del⟩ :=
    exists_peel_keep_le hA1_symm ((n : ℝ) ^ (δ / 2)) (Finset.univ : Finset ↥φ.vars)
  by_cases hH_ne : H.Nonempty
  · obtain ⟨U_def, hU_def⟩ := hH_ne
    let e_def : ↥H := ⟨U_def, hU_def⟩
    let D_diag : ↥φ.vars → ℝ := fun u ↦ rowL1Norm (zeroPadSubmatrix keep A1) u
    let s_diag : ↥φ.vars → ℝ := fun u ↦ if u ∈ keep then (Real.sqrt (D_diag u))⁻¹ else 0
    let Γ : Ω → Matrix ↥φ.vars ↥φ.vars ℝ := fun ω ↦
      Matrix.diagonal s_diag * zeroPadSubmatrix keep (inducedAdjMatrix φ (b ω)) *
        Matrix.diagonal s_diag
    let r : ℕ := max 1 ⌊(9 / 5 : ℝ) * ((k : ℝ) * Real.log (n : ℝ))⌋₊
    let ℓ : ℕ := 2 * r
    have hr_ge1 : 1 ≤ r := le_max_left 1 _
    let StepA := ↥φ.vars × Bool
    let next : ↥φ.vars → StepA → ↥φ.vars := fun _ a ↦ a.1
    let active : ↥φ.vars → StepA → Prop := fun u a ↦
      u ∈ keep ∧ a.1 ∈ keep ∧ (if a.2 then (a.1.1, u.1) ∈ φ.pairs else (u.1, a.1.1) ∈ φ.pairs)
    let w : ↥φ.vars → StepA → ℝ := fun u a ↦ if active u a then (D_diag u)⁻¹ else 0
    let cl : ↥φ.vars → StepA → ↥H := fun u a ↦
      if h : active u a then
        if hdir : a.2 then φ.equiv ⟨(a.1.1, u.1), by simpa [hdir] using h.2.2⟩
        else φ.equiv ⟨(u.1, a.1.1), by simpa [hdir] using h.2.2⟩
      else e_def
    have hmat_eq : ∀ ω,
        Matrix.diagonal (fun u ↦ s_diag u ^ 2) * zeroPadSubmatrix keep (inducedAdjMatrix φ (b ω)) =
          singleStepMatrix next w cl (fun (U : ↥H) ω' ↦ b ω' U.1) ω := fun ω ↦ by
      ext u v
      simp only [Matrix.diagonal_mul, singleStepMatrix_apply, zeroPadSubmatrix_apply,
        inducedAdjMatrix_apply]
      by_cases huk : u ∈ keep
      · by_cases hvk : v ∈ keep
        · have hs2 : s_diag u ^ 2 = (D_diag u)⁻¹ := by
            simp only [s_diag, huk, ↓reduceIte, inv_pow]
            rw [Real.sq_sqrt (rowL1Norm_nonneg _ u)]
          rw [hs2]; simp only [huk, hvk, and_self, ↓reduceIte]
          have hsum_v :
              (∑ a : StepA with a.1 = v, w u a * b ω (cl u a).1) =
              w u (v, false) * b ω (cl u (v, false)).1 +
                w u (v, true) * b ω (cl u (v, true)).1 := by
            rw [show (Finset.univ.filter fun a : StepA ↦ a.1 = v) = {(v, false), (v, true)} by
                ext ⟨v', dir⟩
                dsimp only [StepA]
                cases dir <;> simp [eq_comm],
              Finset.sum_pair (by rintro h; exact Bool.false_ne_true (congrArg Prod.snd h))]
          rw [hsum_v, mul_add]
          congr 1
          · by_cases h1 : (u.1, v.1) ∈ φ.pairs
            · have hact : active u (v, false) := ⟨huk, hvk, h1⟩; simp [w, cl, hact, h1]
            · have hna : ¬ active u (v, false) := fun h ↦ h1 h.2.2; simp [w, hna, h1]
          · by_cases h2 : (v.1, u.1) ∈ φ.pairs
            · have hact : active u (v, true) := ⟨huk, hvk, h2⟩; simp [w, cl, hact, h2]
            · have hna : ¬ active u (v, true) := fun h ↦ h2 h.2.2; simp [w, hna, h2]
        · simp only [hvk, and_false, ↓reduceIte, mul_zero]
          symm; refine Finset.sum_eq_zero fun a ha ↦ ?_
          have hna : ¬ active u a := fun h ↦ hvk ((Finset.mem_filter.mp ha).2 ▸ h.2.1)
          simp [w, hna]
      · simp only [s_diag, huk, ↓reduceIte, zero_pow two_ne_zero, zero_mul]
        symm; refine Finset.sum_eq_zero fun a _ ↦ ?_
        have hna : ¬ active u a := fun h ↦ huk h.1
        simp [w, hna]
    have hB_fresh : ∀ u : ↥φ.vars, (∑ a : StepA, w u a) ≤ 1 := fun u ↦ by
      by_cases huk : u ∈ keep
      · have hD_pos : 0 < D_diag u := lt_of_le_of_lt (by positivity) (hkeep_row u huk)
        have hsum : (∑ a : StepA, w u a) = (D_diag u)⁻¹ * D_diag u := by
          conv_rhs => arg 2; rw [show D_diag u = rowL1Norm (zeroPadSubmatrix keep A1) u from rfl,
            rowL1Norm_def]
          rw [Finset.mul_sum, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Fintype.sum_bool, zeroPadSubmatrix_apply]
          by_cases hvk : v ∈ keep
          · simp only [huk, hvk, and_self, ↓reduceIte]
            have habs : |A1 u v| =
                (if (u.1, v.1) ∈ φ.pairs then (1 : ℝ) else 0) +
                (if (v.1, u.1) ∈ φ.pairs then (1 : ℝ) else 0) := by
              simp only [A1, inducedAdjMatrix_apply]; split_ifs <;> norm_num
            rw [habs, mul_add]
            have h1 : w u (v, true) = (D_diag u)⁻¹ * (if (v.1, u.1) ∈ φ.pairs then 1 else 0) := by
              by_cases h : (v.1, u.1) ∈ φ.pairs <;> simp [w, active, huk, hvk, h]
            have h2 : w u (v, false) = (D_diag u)⁻¹ * (if (u.1, v.1) ∈ φ.pairs then 1 else 0) := by
              by_cases h : (u.1, v.1) ∈ φ.pairs <;> simp [w, active, huk, hvk, h]
            rw [h1, h2]; ring
          · simp only [hvk, and_false, ↓reduceIte, abs_zero, mul_zero]; simp [w, active, hvk]
        rw [hsum, inv_mul_cancel₀ hD_pos.ne']
      · rw [Finset.sum_eq_zero fun a _ ↦ by simp [w, active, huk]]; norm_num
    have hB_reuse : ∀ (u : ↥φ.vars) (e₀ : ↥H),
        (∑ a : StepA with cl u a = e₀, w u a) ≤ (n : ℝ) ^ (-δ / 2) := fun u e₀ ↦ by
      by_cases huk : u ∈ keep
      · have hD_inv : (D_diag u)⁻¹ ≤ (n : ℝ) ^ (-δ / 2) := by
          calc (D_diag u)⁻¹ ≤ ((n : ℝ) ^ (δ / 2))⁻¹ :=
            inv_anti₀ (by positivity) (hkeep_row u huk).le
            _ = (n : ℝ) ^ (-δ / 2) := by rw [← Real.rpow_neg hn_pos.le]; congr 1; ring
        have hcard1 : (Finset.univ.filter fun a : StepA ↦ cl u a = e₀ ∧ active u a).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun a₁ ha₁ a₂ ha₂ ↦ ?_
          obtain ⟨h1, hact1⟩ := (Finset.mem_filter.mp ha₁).2
          obtain ⟨h2, hact2⟩ := (Finset.mem_filter.mp ha₂).2
          have hp : (if a₁.2 then (a₁.1.1, u.1) else (u.1, a₁.1.1)) =
              (if a₂.2 then (a₂.1.1, u.1) else (u.1, a₂.1.1)) := by
            have heq := h1.trans h2.symm
            simp only [cl, hact1, hact2, ↓reduceDIte] at heq
            cases hd1 : a₁.2 <;> cases hd2 : a₂.2 <;> simp only [hd1, hd2, ↓reduceDIte,
              Bool.false_eq_true] at heq ⊢ <;> exact congrArg Subtype.val (φ.equiv.injective heq)
          cases hd1 : a₁.2 <;> cases hd2 : a₂.2
          · rw [hd1, hd2] at hp
            exact Prod.ext
              (Subtype.ext (by
                simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hp; exact hp.2))
              (hd1.trans hd2.symm)
          · rw [hd1, hd2] at hp
            have h1p : (u.1, a₁.1.1) ∈ φ.pairs := by simpa [hd1] using hact1.2.2
            have hs : a₁.1.1 = u.1 ∧ u.1 = a₂.1.1 := by simpa [and_comm] using hp
            exact (hnd u.1 u.1 (hs.1 ▸ h1p) (hs.1 ▸ h1p)).elim
          · rw [hd1, hd2] at hp
            have h1p : (a₁.1.1, u.1) ∈ φ.pairs := by simpa [hd1] using hact1.2.2
            have hs : a₁.1.1 = u.1 ∧ u.1 = a₂.1.1 := by simpa using hp
            exact (hnd u.1 u.1 (hs.1 ▸ h1p) (hs.1 ▸ h1p)).elim
          · rw [hd1, hd2] at hp
            exact Prod.ext
              (Subtype.ext (by simp only [↓reduceIte, Prod.mk.injEq] at hp; exact hp.1))
              (hd1.trans hd2.symm)
        calc (∑ a : StepA with cl u a = e₀, w u a)
            = ∑ a : StepA with cl u a = e₀ ∧ active u a, (D_diag u)⁻¹ := by
              rw [show (∑ a : StepA with cl u a = e₀, w u a) =
                  ∑ a : StepA with cl u a = e₀ ∧ active u a, w u a by
                symm; refine Finset.sum_subset (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (Finset.mem_filter.mp ha).2.1⟩) fun a ha hnot ↦ ?_
                have hna : ¬ active u a :=
                  fun hact ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (Finset.mem_filter.mp ha).2, hact⟩)
                simp [w, hna]]
              exact Finset.sum_congr rfl fun a ha ↦ by simp [w, (Finset.mem_filter.mp ha).2.2]
          _ = ((Finset.univ.filter fun a : StepA ↦ cl u a = e₀ ∧
            active u a).card : ℝ) * (D_diag u)⁻¹ := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 1 * (n : ℝ) ^ (-δ / 2) :=
            mul_le_mul (by exact_mod_cast hcard1) hD_inv
              (inv_nonneg.mpr (rowL1Norm_nonneg _ u)) (by positivity)
          _ = (n : ℝ) ^ (-δ / 2) := one_mul _
      · rw [Finset.sum_eq_zero fun a _ ↦ by simp [w, active, huk]]; positivity
    let C0 : ℝ := Real.sqrt (r : ℝ) * (n : ℝ) ^ (-δ / 4)
    have hℓ2 : (ℓ : ℝ) / 2 = (r : ℝ) := by dsimp only [ℓ]; push_cast; ring
    have hr_le : (r : ℝ) ≤ 4 * ((k : ℝ) * Real.log (n : ℝ)) := by
      have hx_ge : (5 / 9 : ℝ) ≤ (k : ℝ) * Real.log (n : ℝ) := by
        have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        nlinarith [five_ninths_le_log_two_ic.trans
          (Real.log_le_log (by norm_num) (by exact_mod_cast hn2 : (2 : ℝ) ≤ (n : ℝ)))]
      have hr_eq : r = ⌊(9 / 5 : ℝ) * ((k : ℝ) * Real.log (n : ℝ))⌋₊ :=
        max_eq_right (Nat.floor_pos.mpr (by linarith))
      have h1 : (r : ℝ) ≤ (9 / 5 : ℝ) * ((k : ℝ) * Real.log (n : ℝ)) :=
        hr_eq ▸ Nat.floor_le (by positivity)
      linarith
    have hsq_le : Real.sqrt (r : ℝ) ≤ 2 * Real.sqrt ((k : ℝ) * Real.log (n : ℝ)) := by
      calc Real.sqrt (r : ℝ) ≤ Real.sqrt (4 * ((k : ℝ) * Real.log (n : ℝ))) :=
            Real.sqrt_le_sqrt hr_le
        _ = 2 * Real.sqrt ((k : ℝ) * Real.log (n : ℝ)) := by
            rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hpair_c : (1 : ℝ) * (((ℓ : ℝ) / 2) * (n : ℝ) ^ (-δ / 2)) ≤ C0 ^ 2 := by
      dsimp only [C0]
      rw [hℓ2, mul_pow, Real.sq_sqrt (by positivity),
        ← Real.rpow_natCast ((n : ℝ) ^ (-δ / 4)) 2, ← Real.rpow_mul hn_pos.le]
      have hrew : (-δ / 4) * (2 : ℕ) = -δ / 2 := by push_cast; ring
      rw [hrew, one_mul]
    have hsingle_c : ((ℓ : ℝ) / 2) * (n : ℝ) ^ (-δ / 2) ≤ C0 := by
      have h1 : ((ℓ : ℝ) / 2) * (n : ℝ) ^ (-δ / 2) = C0 ^ 2 := by
        dsimp only [C0]
        rw [hℓ2, mul_pow, Real.sq_sqrt (by positivity),
          ← Real.rpow_natCast ((n : ℝ) ^ (-δ / 4)) 2, ← Real.rpow_mul hn_pos.le]
        have hrew : (-δ / 4) * (2 : ℕ) = -δ / 2 := by push_cast; ring
        rw [hrew]
      have hC_le1 : C0 ≤ 1 := by
        have hnd_le : (n : ℝ) ^ (δ / 20) * (n : ℝ) ^ (-δ / 4) ≤ 1 := by
          rw [← Real.rpow_add hn_pos]
          exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ n))
            (by linarith)
        calc C0 ≤ (2 * Real.sqrt ((k : ℝ) * Real.log (n : ℝ))) * (n : ℝ) ^ (-δ / 4) :=
              mul_le_mul_of_nonneg_right hsq_le (by positivity)
          _ ≤ (n : ℝ) ^ (δ / 20) * (n : ℝ) ^ (-δ / 4) :=
              mul_le_mul_of_nonneg_right
                (by linarith [Real.sqrt_nonneg ((k : ℝ) * Real.log (n : ℝ))]) (by positivity)
          _ ≤ 1 := hnd_le
      rw [h1]; nlinarith [show (0 : ℝ) ≤ C0 by positivity]
    have htrace_le : ∫ ω, Matrix.trace (Γ ω ^ ℓ) ∂P_meas ≤ (n : ℝ) ^ k * (2 * C0) ^ ℓ := by
      have htr_eq : ∀ ω, Matrix.trace (Γ ω ^ ℓ) =
          Matrix.trace (singleStepMatrix next w cl (fun (U : ↥H) ω' ↦ b ω' U.1) ω ^ ℓ) := fun ω ↦ by
        rw [trace_symmDiag_pow_eq_trace_sqDiag_pow s_diag _ (by omega : 1 ≤ ℓ), hmat_eq ω]
      simp_rw [htr_eq]
      have hcard_le : (Fintype.card ↥φ.vars : ℝ) ≤ (n : ℝ) ^ k := by
        rw [Fintype.card_coe]; exact_mod_cast hvars_nk
      exact (expected_trace_bound_single_half hIndep_b (fun U : ↥H ↦ hLaw_b U.1 U.2) next w cl
        (fun u a ↦ by
          dsimp only [w]; split_ifs
          · exact inv_nonneg.mpr (rowL1Norm_nonneg _ u)
          · exact le_rfl) (by norm_num) (by positivity)
        (by positivity) hB_fresh hB_reuse hpair_c hsingle_c).trans
        (mul_le_mul_of_nonneg_right hcard_le (by positivity))
    let t_thr : ℝ := (n : ℝ) ^ (-δ / 5)
    have hratio_sq : (2 * C0 / t_thr) ^ 2 ≤ (r : ℝ) / (4 * ((k : ℝ) * Real.log (n : ℝ))) := by
      have hpow : (n : ℝ) ^ (-δ / 4) / (n : ℝ) ^ (-δ / 5) = ((n : ℝ) ^ (δ / 20))⁻¹ := by
        rw [← Real.rpow_sub hn_pos, ← Real.rpow_neg hn_pos.le]; congr 1; ring
      have hle : 2 * C0 / t_thr ≤
          Real.sqrt (r : ℝ) / (2 * Real.sqrt ((k : ℝ) * Real.log (n : ℝ))) := by
        have h1 : 2 * C0 / t_thr = 2 * Real.sqrt (r : ℝ) / (n : ℝ) ^ (δ / 20) := by
          dsimp only [C0, t_thr]; rw [mul_div_assoc, mul_div_assoc, hpow]; ring
        rw [h1]
        calc 2 * Real.sqrt (r : ℝ) / (n : ℝ) ^ (δ / 20)
            ≤ 2 * Real.sqrt (r : ℝ) / (4 * Real.sqrt ((k : ℝ) * Real.log (n : ℝ))) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hlog
          _ = Real.sqrt (r : ℝ) / (2 * Real.sqrt ((k : ℝ) * Real.log (n : ℝ))) := by ring
      calc (2 * C0 / t_thr) ^ 2
          ≤ (Real.sqrt (r : ℝ) / (2 * Real.sqrt ((k : ℝ) * Real.log (n : ℝ)))) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hle 2
        _ = (r : ℝ) / (4 * ((k : ℝ) * Real.log (n : ℝ))) := by
            rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
            norm_num
    have hΓ_symm : ∀ ω, (Γ ω).IsSymm := fun ω ↦ by
      ext u v
      have hA_symm := (IsSymm_zeroPadSubmatrix keep (inducedAdjMatrix_isSymm φ (b ω))).apply v u
      simp only [Γ, Matrix.transpose_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
      rw [hA_symm]; ring
    have hΓ_int : Integrable (fun ω ↦ Matrix.trace (Γ ω ^ ℓ)) P_meas := by
      have hmeas : ∀ u v : ↥φ.vars, AEMeasurable (fun ω ↦ Γ ω u v) P_meas := fun u v ↦ by
        simp only [Γ, Matrix.diagonal_mul, Matrix.mul_diagonal, zeroPadSubmatrix_apply,
          inducedAdjMatrix_apply]
        refine (aemeasurable_const.mul ?_).mul aemeasurable_const
        by_cases hk' : u ∈ keep ∧ v ∈ keep
        · simp only [hk']
          have h1 : AEMeasurable (fun ω ↦ if h : (u.1, v.1) ∈ φ.pairs then b ω (φ.equiv ⟨_,
            h⟩).1 else 0) P_meas := by
            by_cases h : (u.1, v.1) ∈ φ.pairs
            · simpa [h] using (hLaw_b _ (φ.equiv ⟨_, h⟩).2).aemeasurable
            · simp only [h, ↓reduceDIte]; exact aemeasurable_const
          have h2 : AEMeasurable (fun ω ↦ if h : (v.1, u.1) ∈ φ.pairs then b ω (φ.equiv ⟨_,
            h⟩).1 else 0) P_meas := by
            by_cases h : (v.1, u.1) ∈ φ.pairs
            · simpa [h] using (hLaw_b _ (φ.equiv ⟨_, h⟩).2).aemeasurable
            · simp only [h, ↓reduceDIte]; exact aemeasurable_const
          exact h1.add h2
        · simp only [hk', ↓reduceIte]; exact aemeasurable_const
      have hbdd : ∀ u v : ↥φ.vars, ∀ᵐ ω ∂P_meas, |Γ ω u v| ≤ 2 := by
        intro u v
        filter_upwards
          [(Filter.eventually_all_finset H).mpr fun U hU ↦ hSR.ae_eq_one_or_neg_one hU] with ω hω
        simp only [Γ, Matrix.diagonal_mul, Matrix.mul_diagonal, abs_mul]
        have hs_le : ∀ z, |s_diag z| ≤ 1 := fun z ↦ by
          dsimp only [s_diag]; split_ifs with hzk
          · rw [abs_of_nonneg (by positivity)]
            have h1 : (1 : ℝ) ≤ Real.sqrt (D_diag z) := by
              have hnd : (1 : ℝ) ≤ (n : ℝ) ^ (δ / 2) :=
                Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by positivity)
              calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
                _ ≤ Real.sqrt (D_diag z) := Real.sqrt_le_sqrt (hnd.trans (hkeep_row z hzk).le)
            exact inv_le_one_of_one_le₀ h1
          · simp
        have hA_le : |zeroPadSubmatrix keep (inducedAdjMatrix φ (b ω)) u v| ≤ 2 := by
          rw [zeroPadSubmatrix_apply]; split_ifs
          · rw [habs_eq ω hω u v]
            simp only [A1, inducedAdjMatrix_apply]; split_ifs <;> norm_num
          · norm_num
        calc |s_diag u| * |zeroPadSubmatrix keep (inducedAdjMatrix φ (b ω)) u v| * |s_diag v|
            ≤ 1 * 2 * 1 := by
              gcongr
              · exact hs_le u
              · exact hs_le v
          _ = 2 := by ring
      exact integrable_trace_pow_of_ae_bound hmeas (by norm_num) hbdd ℓ
    have hmarkov_tail : P_meas.real {ω | t_thr ≤ ‖Γ ω‖} ≤ (n : ℝ) ^ (-((1 / 3 : ℝ) * (k : ℝ))) := by
      have hm := measureReal_norm_ge_le_of_expected_trace hΓ_symm hr_ge1
        (show 0 < t_thr by positivity) hΓ_int htrace_le
      exact hm.trans (induced_trace_markov_bound hn2 hk1 rfl hratio_sq)
    refine ⟨keep, ?_⟩
    have hae_signs : P_meas.real {ω | ¬ ∀ U ∈ H, b ω U = 1 ∨ b ω U = -1} = 0 := by
      have h0 : P_meas {ω | ¬ ∀ U ∈ H, b ω U = 1 ∨ b ω U = -1} = 0 :=
        ae_iff.mp ((Filter.eventually_all_finset H).mpr fun U hU ↦ hSR.ae_eq_one_or_neg_one hU)
      rw [measureReal_def, h0, ENNReal.toReal_zero]
    have hsub : {ω | ¬ IsInducedSpectralCertificateAt φ (b ω) γ (δ / 5) keep} ⊆
        {ω | ¬ ∀ U ∈ H, b ω U = 1 ∨ b ω U = -1} ∪ {ω | t_thr ≤ ‖Γ ω‖} := by
      intro ω hω
      by_cases hsigns : ∀ U ∈ H, b ω U = 1 ∨ b ω U = -1
      · right; by_contra hlt
        simp only [Set.mem_ofPred_eq, not_le] at hlt
        apply hω
        rw [isInducedSpectralCertificateAt_def]
        refine ⟨?_, ?_⟩
        · have hA_eq : matrixL1Norm (inducedAdjMatrix φ (b ω)) = matrixL1Norm A1 := by
            rw [matrixL1Norm_def, matrixL1Norm_def]
            refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun T _ ↦ ?_
            rw [habs_eq ω hsigns S T, abs_of_nonneg (by
              simp only [A1, inducedAdjMatrix_apply]; split_ifs <;> norm_num)]
          have hdiff_eq :
              matrixL1Norm (inducedAdjMatrix φ (b ω) -
                zeroPadSubmatrix keep (inducedAdjMatrix φ (b ω))) =
              matrixL1Norm (zeroPadSubmatrix Finset.univ A1 - zeroPadSubmatrix keep A1) := by
            rw [matrixL1Norm_sub_zeroPadSubmatrix_eq, zeroPadSubmatrix_univ,
              matrixL1Norm_sub_zeroPadSubmatrix_eq]
            refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun T _ ↦ ?_
            split_ifs
            · rfl
            · rw [habs_eq ω hsigns S T, abs_of_nonneg (by
                simp only [A1, inducedAdjMatrix_apply]; split_ifs <;> norm_num)]
          rw [hdiff_eq, hA_eq]
          have hsub_card : (((Finset.univ : Finset ↥φ.vars).card - keep.card : ℕ) : ℝ) ≤
              (φ.vars.card : ℝ) := by
            simp
          calc matrixL1Norm (zeroPadSubmatrix Finset.univ A1 - zeroPadSubmatrix keep A1)
              ≤ 2 * (n : ℝ) ^ (δ / 2) * ((Finset.univ.card - keep.card : ℕ) : ℝ) := hkeep_del
            _ ≤ 2 * (n : ℝ) ^ (δ / 2) * (φ.vars.card : ℝ) :=
                mul_le_mul_of_nonneg_left hsub_card (by positivity)
            _ ≤ 2 * (n : ℝ) ^ (δ / 2) * ((n : ℝ) ^ (-δ) * (H.card : ℝ)) :=
                mul_le_mul_of_nonneg_left hvars (by positivity)
            _ = (n : ℝ) ^ (-δ / 2) * (2 * (H.card : ℝ)) := by
                have hpow : (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (-δ) = (n : ℝ) ^ (-δ / 2) := by
                  rw [← Real.rpow_add hn_pos]; congr 1; ring
                rw [← hpow]; ring
            _ = (n : ℝ) ^ (-δ / 2) * matrixL1Norm A1 := by rw [hL1_A1]
            _ ≤ γ * matrixL1Norm A1 := mul_le_mul_of_nonneg_right hγ (matrixL1Norm_nonneg A1)
        · have hrow_eq : ∀ u : ↥φ.vars,
              rowL1Norm (zeroPadSubmatrix keep (inducedAdjMatrix φ (b ω))) u = D_diag u :=
                fun u ↦ by
            simp only [D_diag, rowL1Norm_def, zeroPadSubmatrix_apply]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            split_ifs
            · rw [habs_eq ω hsigns u v, abs_of_nonneg (by
                simp only [A1, inducedAdjMatrix_apply]; split_ifs <;> norm_num)]
            · simp
          have hrad := realMatrixSpectralRadius_normWalkMatrix_zeroPadSubmatrix_le_norm keep
            (inducedAdjMatrix φ (b ω))
          simp_rw [hrow_eq] at hrad
          exact hrad.trans (by simpa only [Γ, s_diag, t_thr, neg_div] using hlt.le)
      · exact Or.inl hsigns
    exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
      (by rw [hae_signs, zero_add]; exact hmarkov_tail))
  · have hH0 : H = ∅ := Finset.not_nonempty_iff_eq_empty.mp hH_ne
    refine ⟨∅, ?_⟩
    have hcert : ∀ ω, IsInducedSpectralCertificateAt φ (b ω) γ (δ / 5) ∅ := fun ω ↦ by
      have h0 : inducedAdjMatrix φ (b ω) = 0 := by
        ext S T; simp only [inducedAdjMatrix_apply, Matrix.zero_apply]
        have hmt : φ.pairs = ∅ := Finset.card_eq_zero.mp (φ.card_pairs_eq.trans (by simp [hH0]))
        simp [hmt]
      rw [isInducedSpectralCertificateAt_def]
      refine ⟨by simp [h0, matrixL1Norm_def], by
        simp only [zeroPadSubmatrix_empty, normWalkMatrix_zero, realMatrixSpectralRadius_zero]
        positivity⟩
    have hmt : {ω | ¬ IsInducedSpectralCertificateAt φ (b ω) γ (δ / 5) ∅} = ∅ := by
      ext ω; simp [hcert ω]
    rw [hmt, measureReal_empty]; positivity

/-- **Lemma 4.12 (general form)**: for ANY induced $2$-XOR
instance $\phi$ (including those with opposing pairs $(S, T), (T, S) \in \mathcal{B}$, such as
`evenInducedTwoXOR`), if $|\mathcal{S}| \le n^{-\delta} |\mathcal{H}|$,
$\gamma \ge n^{-\delta / 2}$, and $96 \sqrt{k \log n} \le n^{\delta / 20}$, then there exists a
deterministic subset `keep` such that `zeroPadSubmatrix keep (inducedAdjMatrix φ (b ω))` is an
induced $(\gamma, \delta / 5)$-spectral certificate with failure probability at most
$n^k \exp(-n^{\delta / 2} / 288) + n^{-k / 3}$. -/
theorem exists_induced_spectral_certificate_whp {Ω : Type*} [MeasurableSpace Ω]
    {P_meas : Measure Ω} {n k : ℕ} (hk1 : 1 ≤ k) (hn2 : 2 ≤ n)
    {H : Finset (Fin k → Fin n)} (φ : InducedTwoXOR H) {b : Ω → (Fin k → Fin n) → ℝ}
    (hSR : IsSemirandomKXOR P_meas H b) {γ δ : ℝ} (hδ0 : 0 < δ)
    (hvars : (φ.vars.card : ℝ) ≤ (n : ℝ) ^ (-δ) * (H.card : ℝ))
    (hγ : (n : ℝ) ^ (-δ / 2) ≤ γ)
    (hlog : 96 * Real.sqrt ((k : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) ^ (δ / 20)) :
    ∃ keep : Finset ↥φ.vars,
      P_meas.real {ω | ¬ IsInducedSpectralCertificateAt φ (b ω) γ (δ / 5) keep} ≤
        (n : ℝ) ^ k * Real.exp (-(n : ℝ) ^ (δ / 2) / 288) +
          (n : ℝ) ^ (-((1 / 3 : ℝ) * (k : ℝ))) := by
  classical
  obtain ⟨hProb, hIndep_b, hLaw_b⟩ := (isSemirandomKXOR_def P_meas H b).mp hSR
  have : IsProbabilityMeasure P_meas := hProb
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hvars_nk : φ.vars.card ≤ n ^ k := by
    have hH_nk : (H.card : ℝ) ≤ (n : ℝ) ^ k := by
      exact_mod_cast (Finset.card_le_univ H).trans_eq (by simp [Fintype.card_fin])
    have hnd_le1 : (n : ℝ) ^ (-δ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
    have hle : (φ.vars.card : ℝ) ≤ ((n ^ k : ℕ) : ℝ) := by
      push_cast
      exact hvars.trans ((mul_le_of_le_one_left (Nat.cast_nonneg _) hnd_le1).trans hH_nk)
    exact_mod_cast hle
  let A1 : Matrix ↥φ.vars ↥φ.vars ℝ := inducedAdjMatrix φ (fun _ ↦ 1)
  have hA1_symm : A1.IsSymm := inducedAdjMatrix_isSymm φ (fun _ ↦ 1)
  have hA1_nn : ∀ S T : ↥φ.vars, 0 ≤ A1 S T := fun S T ↦ by
    simp only [A1, inducedAdjMatrix_apply]; split_ifs <;> norm_num
  have hA1_le2 : ∀ S T : ↥φ.vars, A1 S T ≤ 2 := fun S T ↦ by
    simp only [A1, inducedAdjMatrix_apply]; split_ifs <;> norm_num
  have hL1_A1 : matrixL1Norm A1 = 2 * (H.card : ℝ) := by
    rw [matrixL1Norm_def]
    have hpt : ∀ S T : ↥φ.vars, |A1 S T| =
        (if (S.1, T.1) ∈ φ.pairs then (1 : ℝ) else 0) +
        (if (T.1, S.1) ∈ φ.pairs then (1 : ℝ) else 0) := fun S T ↦ by
      simp only [A1, inducedAdjMatrix_apply]; split_ifs <;> norm_num
    simp_rw [hpt, Finset.sum_add_distrib]
    have h1 : (∑ S : ↥φ.vars, ∑ T : ↥φ.vars,
        if (S.1, T.1) ∈ φ.pairs then (1 : ℝ) else 0) = (H.card : ℝ) := by
      have hsub : φ.pairs ⊆ φ.vars ×ˢ φ.vars :=
        fun p hp ↦ Finset.mem_product.mpr (φ.pairs_mem_vars p hp)
      have hin : ∀ S : ↥φ.vars,
          (∑ T : ↥φ.vars, if (S.1, T.1) ∈ φ.pairs then (1 : ℝ) else 0) =
          ∑ T ∈ φ.vars, if (S.1, T) ∈ φ.pairs then (1 : ℝ) else 0 := fun S ↦ by
        rw [Finset.univ_eq_attach, ← Finset.sum_attach φ.vars]
      simp_rw [hin]
      rw [Finset.univ_eq_attach,
        Finset.sum_attach φ.vars (fun S ↦ ∑ T ∈ φ.vars, if (S, T) ∈ φ.pairs then (1 : ℝ) else 0),
        ← Finset.sum_product', ← Finset.sum_subset hsub (fun q _ hq ↦ by simp [hq]),
        show (∑ x ∈ φ.pairs, if (x.1, x.2) ∈ φ.pairs then (1 : ℝ) else 0) =
          ∑ _x ∈ φ.pairs, (1 : ℝ) from Finset.sum_congr rfl (fun q hq ↦ by simp [hq]),
        Finset.sum_const, nsmul_eq_mul, mul_one, φ.card_pairs_eq]
    have h2 : (∑ S : ↥φ.vars, ∑ T : ↥φ.vars,
        if (T.1, S.1) ∈ φ.pairs then (1 : ℝ) else 0) = (H.card : ℝ) := by
      rw [Finset.sum_comm, h1]
    rw [h1, h2]; ring
  obtain ⟨keep, _, hkeep_row, hkeep_del⟩ :=
    exists_peel_keep_le hA1_symm ((1 / 8 : ℝ) * (n : ℝ) ^ (δ / 2)) (Finset.univ : Finset ↥φ.vars)
  by_cases hH_ne : H.Nonempty
  · obtain ⟨U_def, hU_def⟩ := hH_ne
    let e_def : ↥H := ⟨U_def, hU_def⟩
    let D_diag : ↥φ.vars → ℝ := fun u ↦ rowL1Norm (zeroPadSubmatrix keep A1) u
    let s_diag : ↥φ.vars → ℝ := fun u ↦ if u ∈ keep then (Real.sqrt (D_diag u))⁻¹ else 0
    let Γ : Ω → Matrix ↥φ.vars ↥φ.vars ℝ := fun ω ↦
      Matrix.diagonal s_diag * zeroPadSubmatrix keep (inducedAdjMatrix φ (b ω)) *
        Matrix.diagonal s_diag
    let r : ℕ := max 1 ⌊(9 / 5 : ℝ) * ((k : ℝ) * Real.log (n : ℝ))⌋₊
    let ℓ : ℕ := 2 * r
    have hr_ge1 : 1 ≤ r := le_max_left 1 _
    -- Step 1: Per-row `K = 1` read-`K` Chernoff showing `D_diag u ≤ 6 * rowL1Norm A(φ) u` w.h.p.
    have hrow_tail :
        P_meas.real {ω | ¬ ∀ u ∈ keep,
          D_diag u ≤ 6 * rowL1Norm (zeroPadSubmatrix keep (inducedAdjMatrix φ (b ω))) u} ≤
        (n : ℝ) ^ k * Real.exp (-(n : ℝ) ^ (δ / 2) / 288) := by
      have hsub_r :
          {ω | ¬ ∀ u ∈ keep,
            D_diag u ≤ 6 * rowL1Norm (zeroPadSubmatrix keep (inducedAdjMatrix φ (b ω))) u} ⊆
          ⋃ u : ↥keep,
            {ω | rowL1Norm (zeroPadSubmatrix keep (inducedAdjMatrix φ (b ω))) u.1 ≤
              (1 / 6 : ℝ) * D_diag u.1} := by
        intro ω hω; push Not at hω; obtain ⟨u, hu, hlt⟩ := hω
        exact Set.mem_iUnion.mpr ⟨⟨u, hu⟩, by dsimp only [Set.mem_ofPred_eq]; linarith⟩
      have hper : ∀ u : ↥keep,
          P_meas.real {ω | rowL1Norm (zeroPadSubmatrix keep (inducedAdjMatrix φ (b ω))) u.1 ≤
            (1 / 6 : ℝ) * D_diag u.1} ≤
          Real.exp (-(n : ℝ) ^ (δ / 2) / 288) := by
        intro u
        let N_u : Finset ↥φ.vars := keep.filter fun v ↦ A1 u.1 v ≠ 0
        have hD_le_2Nu : D_diag u.1 ≤ 2 * (N_u.card : ℝ) := by
          dsimp only [D_diag]; rw [rowL1Norm_def]
          calc (∑ v : ↥φ.vars, |zeroPadSubmatrix keep A1 u.1 v|)
              = ∑ v ∈ N_u, |zeroPadSubmatrix keep A1 u.1 v| := by
                symm; refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
                by_cases hvk : v ∈ keep
                · have h0 : A1 u.1 v = 0 := by
                    by_contra hne; exact hv (Finset.mem_filter.mpr ⟨hvk, hne⟩)
                  simp [zeroPadSubmatrix_apply, u.2, hvk, h0]
                · simp [zeroPadSubmatrix_apply, hvk]
            _ = ∑ v ∈ N_u, |A1 u.1 v| :=
                Finset.sum_congr rfl fun v hv ↦ by
                  simp [zeroPadSubmatrix_apply, u.2, (Finset.mem_filter.mp hv).1]
            _ ≤ ∑ _v ∈ N_u, (2 : ℝ) :=
                Finset.sum_le_sum fun v _ ↦ by
                  rw [abs_of_nonneg (hA1_nn u.1 v)]; exact hA1_le2 u.1 v
            _ = 2 * (N_u.card : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
        have hNu_ge : (1 / 16 : ℝ) * (n : ℝ) ^ (δ / 2) ≤ (N_u.card : ℝ) := by
          linarith [hkeep_row u.1 u.2, hD_le_2Nu]
        let T : ↥φ.vars → Finset ↥H := fun v ↦
          Finset.univ.filter fun U : ↥H ↦
            (∃ h : (u.1.1, v.1) ∈ φ.pairs, φ.equiv ⟨(u.1.1, v.1), h⟩ = U) ∨
            (∃ h : (v.1, u.1.1) ∈ φ.pairs, φ.equiv ⟨(v.1, u.1.1), h⟩ = U)
        let Y : ↥φ.vars → (↥H → ℝ) → ℝ := fun v f ↦
          if ((if h₁ : (u.1.1, v.1) ∈ φ.pairs then f (φ.equiv ⟨(u.1.1, v.1), h₁⟩) else 0) +
              (if h₂ : (v.1, u.1.1) ∈ φ.pairs then f (φ.equiv ⟨(v.1, u.1.1), h₂⟩) else 0)) ≠ 0
          then 1 else 0
        let W : ↥φ.vars → Ω → ℝ := fun v ω ↦
          if inducedAdjMatrix φ (b ω) u.1 v ≠ 0 then 1 else 0
        have hm_dite : ∀ (p : Prop) [Decidable p] (g : p → (↥H → ℝ) → ℝ),
            (∀ hp, Measurable (g hp)) → Measurable (fun f ↦ if hp : p then g hp f else 0) := by
          intro p _ g hg; by_cases hp : p
          · simp only [hp, ↓reduceDIte]; exact hg hp
          · simp only [hp, ↓reduceDIte]; exact measurable_const
        have hY_meas : ∀ v ∈ N_u, Measurable (Y v) := fun v _ ↦
          Measurable.ite (measurableSet_eq_fun
            ((hm_dite _ _ fun _ ↦ measurable_pi_apply _).add
             (hm_dite _ _ fun _ ↦ measurable_pi_apply _))
            measurable_const).compl measurable_const measurable_const
        have hY_bdd : ∀ v ∈ N_u, ∀ f, Y v f ∈ Set.Icc (0 : ℝ) 1 := fun v _ f ↦ by
          dsimp only [Y]; split_ifs <;> simp
        have hY_dep : ∀ v ∈ N_u, DependsOn (Y v) (T v : Set ↥H) := by
          intro v _ f₁ f₂ hag
          refine congrArg (fun x ↦ if x ≠ 0 then (1 : ℝ) else 0) (congrArg₂ (· + ·) ?_ ?_)
          · split_ifs with h₁
            · exact hag _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨h₁, rfl⟩⟩)
            · rfl
          · split_ifs with h₂
            · exact hag _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨h₂, rfl⟩⟩)
            · rfl
        have hCov : ∀ U₀ : ↥H, ((N_u.filter fun v ↦ U₀ ∈ T v).card : ℝ) ≤ 1 := fun U₀ ↦ by
          have hc1 : (N_u.filter fun v ↦ U₀ ∈ T v).card ≤ 1 := by
            refine Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ ↦ ?_
            have ht1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv₁).2).2
            have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv₂).2).2
            rcases ht1 with ⟨h1, heq1⟩ | ⟨h1, heq1⟩ <;> rcases ht2 with ⟨h2, heq2⟩ | ⟨h2, heq2⟩
            · have hp := congrArg Subtype.val (φ.equiv.injective (heq1.trans heq2.symm))
              exact Subtype.ext (by simpa using congrArg Prod.snd hp)
            · have hp := congrArg Subtype.val (φ.equiv.injective (heq1.trans heq2.symm))
              exact Subtype.ext (by
                have hfst := congrArg Prod.fst hp; have hsnd := congrArg Prod.snd hp
                dsimp at hfst hsnd; exact hsnd.trans hfst)
            · have hp := congrArg Subtype.val (φ.equiv.injective (heq1.trans heq2.symm))
              exact Subtype.ext (by
                have hfst := congrArg Prod.fst hp; have hsnd := congrArg Prod.snd hp
                dsimp at hfst hsnd; exact hfst.trans hsnd)
            · have hp := congrArg Subtype.val (φ.equiv.injective (heq1.trans heq2.symm))
              exact Subtype.ext (by simpa using congrArg Prod.fst hp)
          exact_mod_cast hc1
        have hW_eq : ∀ v ∈ N_u, W v =ᵐ[P_meas] fun ω ↦ Y v (fun U ↦ b ω U.1) := fun v _ ↦
          Filter.Eventually.of_forall fun ω ↦ by simp [W, Y, inducedAdjMatrix_apply]
        have hmean : ∀ v ∈ N_u, (1 / 2 : ℝ) ≤ ∫ ω, W v ω ∂P_meas := by
          intro v hv
          have hvA1 : A1 u.1 v ≠ 0 := (Finset.mem_filter.mp hv).2
          have hzero : P_meas.real {ω | inducedAdjMatrix φ (b ω) u.1 v = 0} ≤ 1 / 2 := by
            simp only [inducedAdjMatrix_apply]
            by_cases h1 : (u.1.1, v.1) ∈ φ.pairs
            · by_cases h2 : (v.1, u.1.1) ∈ φ.pairs
              · by_cases huv : u.1 = v
                · have heq_p : (⟨(u.1.1, v.1), h1⟩ : ↥φ.pairs) = ⟨(v.1, u.1.1), h2⟩ :=
                    Subtype.ext (Prod.ext (congrArg Subtype.val huv)
                      (congrArg Subtype.val huv.symm))
                  have hset : {ω | (if h : (u.1.1, v.1) ∈ φ.pairs then b ω (φ.equiv ⟨_,
                    h⟩).1 else 0) +
                      (if h : (v.1, u.1.1) ∈ φ.pairs then b ω (φ.equiv ⟨_, h⟩).1 else 0) = 0} =
                      {ω | b ω (φ.equiv ⟨(u.1.1, v.1), h1⟩).1 = 0} := by
                    ext ω; simp only [Set.mem_ofPred_eq, h1, h2, ↓reduceDIte, heq_p]
                    constructor <;> intro h <;> linarith
                  rw [hset]
                  exact measureReal_rademacher_eq_le_half (hLaw_b _ (φ.equiv ⟨_, h1⟩).2) 0
                · have hne_e : φ.equiv ⟨(u.1.1, v.1), h1⟩ ≠ φ.equiv ⟨(v.1, u.1.1), h2⟩ := fun h ↦ by
                    have hp := congrArg Subtype.val (φ.equiv.injective h)
                    exact huv (Subtype.ext (congrArg Prod.fst hp))
                  have hind12 := hIndep_b.indepFun hne_e
                  have hlaw1 := hLaw_b _ (φ.equiv ⟨(u.1.1, v.1), h1⟩).2
                  have hlaw2 := hLaw_b _ (φ.equiv ⟨(v.1, u.1.1), h2⟩).2
                  have hset : {ω | (if h : (u.1.1, v.1) ∈ φ.pairs then b ω (φ.equiv ⟨_,
                    h⟩).1 else 0) +
                      (if h : (v.1, u.1.1) ∈ φ.pairs then b ω (φ.equiv ⟨_, h⟩).1 else 0) = 0} =
                      {ω | b ω (φ.equiv ⟨(u.1.1, v.1), h1⟩).1 + b ω (φ.equiv ⟨(v.1, u.1.1), h2⟩).1 =
                        0} := by
                    ext ω; simp [h1, h2]
                  rw [hset]
                  exact measureReal_rademacher_add_eq_le_half hlaw1 hlaw2.aemeasurable hind12 0
              · have hset : {ω | (if h : (u.1.1, v.1) ∈ φ.pairs then b ω (φ.equiv ⟨_,
                h⟩).1 else 0) +
                    (if h : (v.1, u.1.1) ∈ φ.pairs then b ω (φ.equiv ⟨_, h⟩).1 else 0) = 0} =
                    {ω | b ω (φ.equiv ⟨(u.1.1, v.1), h1⟩).1 = 0} := by
                  ext ω; simp [h1, h2]
                rw [hset]
                exact measureReal_rademacher_eq_le_half (hLaw_b _ (φ.equiv ⟨_, h1⟩).2) 0
            · have h2 : (v.1, u.1.1) ∈ φ.pairs := by
                by_contra h2; exact hvA1 (by simp [A1, inducedAdjMatrix_apply, h1, h2])
              have hset : {ω | (if h : (u.1.1, v.1) ∈ φ.pairs then b ω (φ.equiv ⟨_, h⟩).1 else 0) +
                  (if h : (v.1, u.1.1) ∈ φ.pairs then b ω (φ.equiv ⟨_, h⟩).1 else 0) = 0} =
                  {ω | b ω (φ.equiv ⟨(v.1, u.1.1), h2⟩).1 = 0} := by
                ext ω; simp [h1, h2]
              rw [hset]
              exact measureReal_rademacher_eq_le_half (hLaw_b _ (φ.equiv ⟨_, h2⟩).2) 0
          have hY_comp : AEMeasurable (fun ω ↦ Y v (fun U : ↥H ↦ b ω U.1)) P_meas :=
            (hY_meas v hv).comp_aemeasurable
              (AEMeasurable.of_eval fun U ↦ (hLaw_b U.1 U.2).aemeasurable)
          let S_nz : Set Ω := {ω | Y v (fun U : ↥H ↦ b ω U.1) = 1}
          have hS_nz : S_nz = {ω | inducedAdjMatrix φ (b ω) u.1 v ≠ 0} := by
            ext ω
            simp only [S_nz, Y, Set.mem_ofPred_eq, inducedAdjMatrix_apply]
            by_cases h :
                ((if h₁ : (u.1.1, v.1) ∈ φ.pairs then b ω (φ.equiv ⟨(u.1.1, v.1), h₁⟩).1 else 0) +
                 (if h₂ : (v.1, u.1.1) ∈ φ.pairs then b ω (φ.equiv ⟨(v.1, u.1.1), h₂⟩).1 else 0)) ≠
                  0
            · simp [h]
            · simp [h]
          have hS_null : NullMeasurableSet S_nz P_meas :=
            hY_comp.nullMeasurable (measurableSet_singleton (1 : ℝ))
          have hprob : P_meas.real S_nz + P_meas.real S_nzᶜ = 1 := by
            rw [probReal_compl_eq_one_sub₀ hS_null]; ring
          have hW_ind : W v = Set.indicator S_nz (1 : Ω → ℝ) := funext fun ω ↦ by
            dsimp only [W]; rw [hS_nz]
            simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
          have hint_ind : ∫ ω, Set.indicator S_nz (1 : Ω → ℝ) ω ∂P_meas =
            P_meas.real S_nz := by
            obtain ⟨S', hS'm, hS'ae⟩ := hS_null
            have hcongr : Set.indicator S_nz (1 : Ω → ℝ) =ᵐ[P_meas]
                Set.indicator S' (1 : Ω → ℝ) :=
              hS'ae.mono fun ω hω ↦ by simp [Set.indicator, show (ω ∈ S_nz) ↔ (ω ∈ S') from hω]
            rw [integral_congr_ae hcongr, integral_indicator_one hS'm,
              measureReal_def, measure_congr hS'ae.symm, ← measureReal_def]
          rw [hW_ind, hint_ind]
          have hcompl_eq : S_nzᶜ = {ω | inducedAdjMatrix φ (b ω) u.1 v = 0} := by
            rw [hS_nz]; ext ω; simp
          linarith [hprob, hcompl_eq ▸ hzero]
        have htail := readK_chernoff_sum_le_of_mean_ge_onProbSpace
          (fun U : ↥H ↦ (hLaw_b U.1 U.2).aemeasurable) hIndep_b
          (K := 1) (μ₀ := 1 / 2) (ε := 1 / 6) (by norm_num) (by norm_num)
          hY_meas hY_bdd hY_dep hCov hW_eq hmean
        have hset_sub :
            {ω | rowL1Norm (zeroPadSubmatrix keep (inducedAdjMatrix φ (b ω))) u.1 ≤
              (1 / 6 : ℝ) * D_diag u.1} ⊆
            {ω | ¬ ∀ U ∈ H, b ω U = 1 ∨ b ω U = -1} ∪
            {ω | ∑ v ∈ N_u, W v ω ≤ (1 / 2 - 1 / 6) * (N_u.card : ℝ)} := by
          intro ω hω
          by_cases hsigns : ∀ U ∈ H, b ω U = 1 ∨ b ω U = -1
          · right; dsimp only [Set.mem_ofPred_eq] at hω ⊢
            have hsum_le : (∑ v ∈ N_u, W v ω) ≤
                rowL1Norm (zeroPadSubmatrix keep (inducedAdjMatrix φ (b ω))) u.1 := by
              rw [rowL1Norm_def]
              calc (∑ v ∈ N_u, W v ω)
                  ≤ ∑ v ∈ N_u, |zeroPadSubmatrix keep (inducedAdjMatrix φ (b ω)) u.1 v| := by
                    refine Finset.sum_le_sum fun v hv ↦ ?_
                    have hvk : v ∈ keep := (Finset.mem_filter.mp hv).1
                    dsimp only [W]; split_ifs with hnz
                    · obtain ⟨z, hz⟩ := exists_int_inducedAdjMatrix_apply φ hsigns u.1 v
                      have hz0 : z ≠ 0 := fun h0 ↦ hnz (by rw [hz, h0, Int.cast_zero])
                      simp only [zeroPadSubmatrix_apply, u.2, hvk, and_self, ↓reduceIte, hz,
                        ← Int.cast_abs]
                      exact_mod_cast Int.one_le_abs hz0
                    · exact abs_nonneg _
                _ ≤ ∑ v : ↥φ.vars, |zeroPadSubmatrix keep (inducedAdjMatrix φ (b ω)) u.1 v| :=
                    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
            linarith [hsum_le, hD_le_2Nu]
          · exact Or.inl hsigns
        have hae0 : P_meas.real {ω | ¬ ∀ U ∈ H, b ω U = 1 ∨ b ω U = -1} = 0 := by
          have h0 : P_meas {ω | ¬ ∀ U ∈ H, b ω U = 1 ∨ b ω U = -1} = 0 :=
            ae_iff.mp ((Filter.eventually_all_finset H).mpr fun U hU ↦ hSR.ae_eq_one_or_neg_one hU)
          rw [measureReal_def, h0, ENNReal.toReal_zero]
        have hexp_le : Real.exp (-2 * (1 / 6 : ℝ) ^ 2 * (N_u.card : ℝ) / 1) ≤
            Real.exp (-(n : ℝ) ^ (δ / 2) / 288) :=
          Real.exp_le_exp.mpr (by linarith [hNu_ge])
        exact (measureReal_mono hset_sub).trans ((measureReal_union_le _ _).trans
          (by rw [hae0, zero_add]; exact htail.trans hexp_le))
      calc P_meas.real {ω | ¬ ∀ u ∈ keep,
              D_diag u ≤ 6 * rowL1Norm (zeroPadSubmatrix keep (inducedAdjMatrix φ (b ω))) u}
          ≤ ∑ u : ↥keep, P_meas.real {ω |
              rowL1Norm (zeroPadSubmatrix keep (inducedAdjMatrix φ (b ω))) u.1 ≤
                (1 / 6 : ℝ) * D_diag u.1} :=
            (measureReal_mono hsub_r).trans (measureReal_iUnion_fintype_le _)
        _ ≤ (keep.card : ℝ) * Real.exp (-(n : ℝ) ^ (δ / 2) / 288) := by
            calc (∑ u : ↥keep, _) ≤ ∑ _u : ↥keep, Real.exp (-(n : ℝ) ^ (δ / 2) / 288) :=
                  Finset.sum_le_sum fun u _ ↦ hper u
              _ = (keep.card : ℝ) * Real.exp (-(n : ℝ) ^ (δ / 2) / 288) := by
                  simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) ^ k * Real.exp (-(n : ℝ) ^ (δ / 2) / 288) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            have hle : keep.card ≤ n ^ k := (Finset.card_le_univ keep).trans
              (by simpa [Fintype.card_coe] using hvars_nk)
            exact_mod_cast hle
    -- Step 2: Single-clause trace method on `Γ` with `B_fresh = 1`, `B_reuse = 16 * n^{-δ/2}`:
    let StepA := ↥φ.vars × Bool
    let next : ↥φ.vars → StepA → ↥φ.vars := fun _ a ↦ a.1
    let active : ↥φ.vars → StepA → Prop := fun u a ↦
      u ∈ keep ∧ a.1 ∈ keep ∧ (if a.2 then (a.1.1, u.1) ∈ φ.pairs else (u.1, a.1.1) ∈ φ.pairs)
    let w : ↥φ.vars → StepA → ℝ := fun u a ↦ if active u a then (D_diag u)⁻¹ else 0
    let cl : ↥φ.vars → StepA → ↥H := fun u a ↦
      if h : active u a then
        if hdir : a.2 then φ.equiv ⟨(a.1.1, u.1), by simpa [hdir] using h.2.2⟩
        else φ.equiv ⟨(u.1, a.1.1), by simpa [hdir] using h.2.2⟩
      else e_def
    have hmat_eq : ∀ ω,
        Matrix.diagonal (fun u ↦ s_diag u ^ 2) * zeroPadSubmatrix keep (inducedAdjMatrix φ (b ω)) =
          singleStepMatrix next w cl (fun (U : ↥H) ω' ↦ b ω' U.1) ω := fun ω ↦ by
      ext u v
      simp only [Matrix.diagonal_mul, singleStepMatrix_apply, zeroPadSubmatrix_apply,
        inducedAdjMatrix_apply]
      by_cases huk : u ∈ keep
      · by_cases hvk : v ∈ keep
        · have hs2 : s_diag u ^ 2 = (D_diag u)⁻¹ := by
            simp only [s_diag, huk, ↓reduceIte, inv_pow]
            rw [Real.sq_sqrt (rowL1Norm_nonneg _ u)]
          rw [hs2]; simp only [huk, hvk, and_self, ↓reduceIte]
          have hsum_v :
              (∑ a : StepA with a.1 = v, w u a * b ω (cl u a).1) =
              w u (v, false) * b ω (cl u (v, false)).1 +
                w u (v, true) * b ω (cl u (v, true)).1 := by
            rw [show (Finset.univ.filter fun a : StepA ↦ a.1 = v) = {(v, false), (v, true)} by
                ext ⟨v', dir⟩
                dsimp only [StepA]
                cases dir <;> simp [eq_comm],
              Finset.sum_pair (by rintro h; exact Bool.false_ne_true (congrArg Prod.snd h))]
          rw [hsum_v, mul_add]
          congr 1
          · by_cases h1 : (u.1, v.1) ∈ φ.pairs
            · have hact : active u (v, false) := ⟨huk, hvk, h1⟩; simp [w, cl, hact, h1]
            · have hna : ¬ active u (v, false) := fun h ↦ h1 h.2.2; simp [w, hna, h1]
          · by_cases h2 : (v.1, u.1) ∈ φ.pairs
            · have hact : active u (v, true) := ⟨huk, hvk, h2⟩; simp [w, cl, hact, h2]
            · have hna : ¬ active u (v, true) := fun h ↦ h2 h.2.2; simp [w, hna, h2]
        · simp only [hvk, and_false, ↓reduceIte, mul_zero]
          symm; refine Finset.sum_eq_zero fun a ha ↦ ?_
          have hna : ¬ active u a := fun h ↦ hvk ((Finset.mem_filter.mp ha).2 ▸ h.2.1)
          simp [w, hna]
      · simp only [s_diag, huk, ↓reduceIte, zero_pow two_ne_zero, zero_mul]
        symm; refine Finset.sum_eq_zero fun a _ ↦ ?_
        have hna : ¬ active u a := fun h ↦ huk h.1
        simp [w, hna]
    have hB_fresh : ∀ u : ↥φ.vars, (∑ a : StepA, w u a) ≤ 1 := fun u ↦ by
      by_cases huk : u ∈ keep
      · have hD_pos : 0 < D_diag u := lt_of_le_of_lt (by positivity) (hkeep_row u huk)
        have hsum : (∑ a : StepA, w u a) = (D_diag u)⁻¹ * D_diag u := by
          conv_rhs => arg 2; rw [show D_diag u = rowL1Norm (zeroPadSubmatrix keep A1) u from rfl,
            rowL1Norm_def]
          rw [Finset.mul_sum, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Fintype.sum_bool, zeroPadSubmatrix_apply]
          by_cases hvk : v ∈ keep
          · simp only [huk, hvk, and_self, ↓reduceIte, abs_of_nonneg (hA1_nn u v)]
            simp only [A1, inducedAdjMatrix_apply, dite_eq_ite, mul_add]
            have h1 : w u (v, true) = (D_diag u)⁻¹ * (if (v.1, u.1) ∈ φ.pairs then 1 else 0) := by
              by_cases h : (v.1, u.1) ∈ φ.pairs <;> simp [w, active, huk, hvk, h]
            have h2 : w u (v, false) = (D_diag u)⁻¹ * (if (u.1, v.1) ∈ φ.pairs then 1 else 0) := by
              by_cases h : (u.1, v.1) ∈ φ.pairs <;> simp [w, active, huk, hvk, h]
            rw [h1, h2]; ring
          · simp only [hvk, and_false, ↓reduceIte, abs_zero, mul_zero]; simp [w, active, hvk]
        rw [hsum, inv_mul_cancel₀ hD_pos.ne']
      · rw [Finset.sum_eq_zero fun a _ ↦ by simp [w, active, huk]]; norm_num
    have hB_reuse : ∀ (u : ↥φ.vars) (e₀ : ↥H),
        (∑ a : StepA with cl u a = e₀, w u a) ≤ 16 * (n : ℝ) ^ (-δ / 2) := fun u e₀ ↦ by
      by_cases huk : u ∈ keep
      · have hD_inv : (D_diag u)⁻¹ ≤ 8 * (n : ℝ) ^ (-δ / 2) := by
          have h1 : ((1 / 8 : ℝ) * (n : ℝ) ^ (δ / 2))⁻¹ = 8 * (n : ℝ) ^ (-δ / 2) := by
            rw [mul_inv, show ((1 / 8 : ℝ)⁻¹) = 8 by norm_num, ← Real.rpow_neg hn_pos.le, neg_div]
          rw [← h1]
          exact inv_anti₀ (by positivity) (hkeep_row u huk).le
        let p₀ := φ.equiv.symm e₀
        have hsub2 : (Finset.univ.filter fun a : StepA ↦ cl u a = e₀ ∧ active u a) ⊆
            (Finset.univ.filter fun a : StepA ↦ a.1.1 = p₀.1.2 ∧ a.2 = false) ∪
            (Finset.univ.filter fun a : StepA ↦ a.1.1 = p₀.1.1 ∧ a.2 = true) := by
          intro a ha
          obtain ⟨h1, hact⟩ := (Finset.mem_filter.mp ha).2
          have hp : (if a.2 then (a.1.1, u.1) else (u.1, a.1.1)) = p₀.1 := by
            have heq := congrArg (fun x ↦ (φ.equiv.symm x).1) h1
            simp only [cl, hact, ↓reduceDIte] at heq
            cases hd : a.2 <;> simp only [hd, ↓reduceDIte, Bool.false_eq_true,
              Equiv.symm_apply_apply] at heq ⊢ <;> exact heq
          cases hd : a.2
          · rw [hd] at hp; exact Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using congrArg Prod.snd hp, hd⟩)
          · rw [hd] at hp; exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using congrArg Prod.fst hp, hd⟩)
        have hcard2 : (Finset.univ.filter fun a : StepA ↦ cl u a = e₀ ∧ active u a).card ≤ 2 := by
          have hc_f : (Finset.univ.filter fun a : StepA ↦ a.1.1 = p₀.1.2 ∧ a.2 = false).card ≤ 1 :=
            Finset.card_le_one.mpr fun a₁ ha₁ a₂ ha₂ ↦ by
              have h1 := (Finset.mem_filter.mp ha₁).2; have h2 := (Finset.mem_filter.mp ha₂).2
              exact Prod.ext (Subtype.ext (h1.1.trans h2.1.symm)) (h1.2.trans h2.2.symm)
          have hc_t : (Finset.univ.filter fun a : StepA ↦ a.1.1 = p₀.1.1 ∧ a.2 = true).card ≤ 1 :=
            Finset.card_le_one.mpr fun a₁ ha₁ a₂ ha₂ ↦ by
              have h1 := (Finset.mem_filter.mp ha₁).2; have h2 := (Finset.mem_filter.mp ha₂).2
              exact Prod.ext (Subtype.ext (h1.1.trans h2.1.symm)) (h1.2.trans h2.2.symm)
          exact (Finset.card_le_card hsub2).trans ((Finset.card_union_le _ _).trans (by omega))
        calc (∑ a : StepA with cl u a = e₀, w u a)
            = ∑ a : StepA with cl u a = e₀ ∧ active u a, (D_diag u)⁻¹ := by
              rw [show (∑ a : StepA with cl u a = e₀, w u a) =
                  ∑ a : StepA with cl u a = e₀ ∧ active u a, w u a by
                symm; refine Finset.sum_subset (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (Finset.mem_filter.mp ha).2.1⟩) fun a ha hnot ↦ ?_
                have hna : ¬ active u a :=
                  fun hact ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (Finset.mem_filter.mp ha).2, hact⟩)
                simp [w, hna]]
              exact Finset.sum_congr rfl fun a ha ↦ by simp [w, (Finset.mem_filter.mp ha).2.2]
          _ = ((Finset.univ.filter fun a : StepA ↦ cl u a = e₀ ∧
            active u a).card : ℝ) * (D_diag u)⁻¹ := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 2 * (8 * (n : ℝ) ^ (-δ / 2)) :=
            mul_le_mul (by exact_mod_cast hcard2) hD_inv
              (inv_nonneg.mpr (rowL1Norm_nonneg _ u)) (by positivity)
          _ = 16 * (n : ℝ) ^ (-δ / 2) := by ring
      · rw [Finset.sum_eq_zero fun a _ ↦ by simp [w, active, huk]]; positivity
    let C0 : ℝ := 4 * Real.sqrt (r : ℝ) * (n : ℝ) ^ (-δ / 4)
    have hℓ2 : (ℓ : ℝ) / 2 = (r : ℝ) := by dsimp only [ℓ]; push_cast; ring
    have hr_le : (r : ℝ) ≤ 4 * ((k : ℝ) * Real.log (n : ℝ)) := by
      have hx_ge : (5 / 9 : ℝ) ≤ (k : ℝ) * Real.log (n : ℝ) := by
        have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        nlinarith [five_ninths_le_log_two_ic.trans
          (Real.log_le_log (by norm_num) (by exact_mod_cast hn2 : (2 : ℝ) ≤ (n : ℝ)))]
      have hr_eq : r = ⌊(9 / 5 : ℝ) * ((k : ℝ) * Real.log (n : ℝ))⌋₊ :=
        max_eq_right (Nat.floor_pos.mpr (by linarith))
      have h1 : (r : ℝ) ≤ (9 / 5 : ℝ) * ((k : ℝ) * Real.log (n : ℝ)) :=
        hr_eq ▸ Nat.floor_le (by positivity)
      linarith
    have hsq_le : Real.sqrt (r : ℝ) ≤ 2 * Real.sqrt ((k : ℝ) * Real.log (n : ℝ)) := by
      calc Real.sqrt (r : ℝ) ≤ Real.sqrt (4 * ((k : ℝ) * Real.log (n : ℝ))) :=
            Real.sqrt_le_sqrt hr_le
        _ = 2 * Real.sqrt ((k : ℝ) * Real.log (n : ℝ)) := by
            rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    let t_thr : ℝ := (1 / 6 : ℝ) * (n : ℝ) ^ (-δ / 5)
    have hratio_sq : (2 * C0 / t_thr) ^ 2 ≤ (r : ℝ) / (4 * ((k : ℝ) * Real.log (n : ℝ))) := by
      have hpow : (n : ℝ) ^ (-δ / 4) / (n : ℝ) ^ (-δ / 5) = ((n : ℝ) ^ (δ / 20))⁻¹ := by
        rw [← Real.rpow_sub hn_pos, ← Real.rpow_neg hn_pos.le]; congr 1; ring
      have hle : 2 * C0 / t_thr ≤
          Real.sqrt (r : ℝ) / (2 * Real.sqrt ((k : ℝ) * Real.log (n : ℝ))) := by
        have h1 : 2 * C0 / t_thr = 48 * Real.sqrt (r : ℝ) / (n : ℝ) ^ (δ / 20) := by
          dsimp only [C0, t_thr]
          rw [show 2 * (4 * Real.sqrt (r : ℝ) * (n : ℝ) ^ (-δ / 4)) /
              ((1 / 6 : ℝ) * (n : ℝ) ^ (-δ / 5)) =
            48 * Real.sqrt (r : ℝ) * ((n : ℝ) ^ (-δ / 4) / (n : ℝ) ^ (-δ / 5)) by ring, hpow]
          ring
        rw [h1]
        calc 48 * Real.sqrt (r : ℝ) / (n : ℝ) ^ (δ / 20)
            ≤ 48 * Real.sqrt (r : ℝ) / (96 * Real.sqrt ((k : ℝ) * Real.log (n : ℝ))) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hlog
          _ = Real.sqrt (r : ℝ) / (2 * Real.sqrt ((k : ℝ) * Real.log (n : ℝ))) := by ring
      calc (2 * C0 / t_thr) ^ 2
          ≤ (Real.sqrt (r : ℝ) / (2 * Real.sqrt ((k : ℝ) * Real.log (n : ℝ)))) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hle 2
        _ = (r : ℝ) / (4 * ((k : ℝ) * Real.log (n : ℝ))) := by
            rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
            norm_num
    have hpair_c : (1 : ℝ) * (((ℓ : ℝ) / 2) * (16 * (n : ℝ) ^ (-δ / 2))) ≤ C0 ^ 2 := by
      dsimp only [C0]
      rw [hℓ2, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
        ← Real.rpow_natCast ((n : ℝ) ^ (-δ / 4)) 2, ← Real.rpow_mul hn_pos.le]
      have hrew : (-δ / 4) * (2 : ℕ) = -δ / 2 := by push_cast; ring
      rw [hrew]; linarith
    have hsingle_c : ((ℓ : ℝ) / 2) * (16 * (n : ℝ) ^ (-δ / 2)) ≤ C0 := by
      have hC_le1 : C0 ≤ 1 := by
        have hnd : (n : ℝ) ^ (δ / 20) * (n : ℝ) ^ (-δ / 4) ≤ 1 := by
          rw [← Real.rpow_add hn_pos]
          exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ n))
            (by linarith)
        calc C0 ≤ 4 * (2 * Real.sqrt ((k : ℝ) * Real.log (n : ℝ))) * (n : ℝ) ^ (-δ / 4) := by
              dsimp only [C0]; gcongr
          _ = (8 * Real.sqrt ((k : ℝ) * Real.log (n : ℝ))) * (n : ℝ) ^ (-δ / 4) := by ring
          _ ≤ (96 * Real.sqrt ((k : ℝ) * Real.log (n : ℝ))) * (n : ℝ) ^ (-δ / 4) := by
              have := Real.sqrt_nonneg ((k : ℝ) * Real.log (n : ℝ))
              gcongr; norm_num
          _ ≤ (n : ℝ) ^ (δ / 20) * (n : ℝ) ^ (-δ / 4) := by gcongr
          _ ≤ 1 := hnd
      have h1 : ((ℓ : ℝ) / 2) * (16 * (n : ℝ) ^ (-δ / 2)) = C0 ^ 2 := by
        dsimp only [C0]
        rw [hℓ2, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
          ← Real.rpow_natCast ((n : ℝ) ^ (-δ / 4)) 2, ← Real.rpow_mul hn_pos.le]
        have hrew : (-δ / 4) * (2 : ℕ) = -δ / 2 := by push_cast; ring
        rw [hrew]; ring
      rw [h1]; nlinarith [show (0 : ℝ) ≤ C0 by positivity]
    have htrace_le : ∫ ω, Matrix.trace (Γ ω ^ ℓ) ∂P_meas ≤ (n : ℝ) ^ k * (2 * C0) ^ ℓ := by
      have htr_eq : ∀ ω, Matrix.trace (Γ ω ^ ℓ) =
          Matrix.trace (singleStepMatrix next w cl (fun (U : ↥H) ω' ↦ b ω' U.1) ω ^ ℓ) := fun ω ↦ by
        rw [trace_symmDiag_pow_eq_trace_sqDiag_pow s_diag _ (by omega : 1 ≤ ℓ), hmat_eq ω]
      simp_rw [htr_eq]
      have hcard_le : (Fintype.card ↥φ.vars : ℝ) ≤ (n : ℝ) ^ k := by
        rw [Fintype.card_coe]; exact_mod_cast hvars_nk
      exact (expected_trace_bound_single_half hIndep_b (fun U : ↥H ↦ hLaw_b U.1 U.2) next w cl
        (fun u a ↦ by
          dsimp only [w]; split_ifs
          · exact inv_nonneg.mpr (rowL1Norm_nonneg _ u)
          · exact le_rfl) (by norm_num) (by positivity)
        (by positivity) hB_fresh hB_reuse hpair_c hsingle_c).trans
        (mul_le_mul_of_nonneg_right hcard_le (by positivity))
    have hΓ_symm : ∀ ω, (Γ ω).IsSymm := fun ω ↦ by
      ext u v
      have hA_symm := (IsSymm_zeroPadSubmatrix keep (inducedAdjMatrix_isSymm φ (b ω))).apply v u
      simp only [Γ, Matrix.transpose_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
      rw [hA_symm]; ring
    have hΓ_int : Integrable (fun ω ↦ Matrix.trace (Γ ω ^ ℓ)) P_meas := by
      have hmeas : ∀ u v : ↥φ.vars, AEMeasurable (fun ω ↦ Γ ω u v) P_meas := fun u v ↦ by
        simp only [Γ, Matrix.diagonal_mul, Matrix.mul_diagonal, zeroPadSubmatrix_apply,
          inducedAdjMatrix_apply]
        refine (aemeasurable_const.mul ?_).mul aemeasurable_const
        by_cases hk' : u ∈ keep ∧ v ∈ keep
        · simp only [hk']
          have h1 : AEMeasurable (fun ω ↦ if h : (u.1, v.1) ∈ φ.pairs then b ω (φ.equiv ⟨_,
            h⟩).1 else 0) P_meas := by
            by_cases h : (u.1, v.1) ∈ φ.pairs
            · simpa [h] using (hLaw_b _ (φ.equiv ⟨_, h⟩).2).aemeasurable
            · simp only [h, ↓reduceDIte]; exact aemeasurable_const
          have h2 : AEMeasurable (fun ω ↦ if h : (v.1, u.1) ∈ φ.pairs then b ω (φ.equiv ⟨_,
            h⟩).1 else 0) P_meas := by
            by_cases h : (v.1, u.1) ∈ φ.pairs
            · simpa [h] using (hLaw_b _ (φ.equiv ⟨_, h⟩).2).aemeasurable
            · simp only [h, ↓reduceDIte]; exact aemeasurable_const
          exact h1.add h2
        · simp only [hk', ↓reduceIte]; exact aemeasurable_const
      have hbdd : ∀ u v : ↥φ.vars, ∀ᵐ ω ∂P_meas, |Γ ω u v| ≤ 16 := by
        intro u v
        filter_upwards
          [(Filter.eventually_all_finset H).mpr fun U hU ↦ hSR.ae_eq_one_or_neg_one hU] with ω hω
        simp only [Γ, Matrix.diagonal_mul, Matrix.mul_diagonal, abs_mul]
        have hs_le : ∀ z, |s_diag z| ≤ Real.sqrt 8 := fun z ↦ by
          dsimp only [s_diag]; split_ifs with hzk
          · rw [abs_of_nonneg (by positivity)]
            have h1 : (1 / 8 : ℝ) ≤ D_diag z := by
              have hnd : (1 : ℝ) ≤ (n : ℝ) ^ (δ / 2) :=
                Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by positivity)
              linarith [hkeep_row z hzk]
            have hsq : Real.sqrt (1 / 8) ≤ Real.sqrt (D_diag z) := Real.sqrt_le_sqrt h1
            have hinv := inv_anti₀ (Real.sqrt_pos.mpr (by norm_num)) hsq
            rwa [Real.sqrt_div (by norm_num), Real.sqrt_one, one_div, inv_inv] at hinv
          · simp
        have hA_le : |zeroPadSubmatrix keep (inducedAdjMatrix φ (b ω)) u v| ≤ 2 := by
          rw [zeroPadSubmatrix_apply]; split_ifs
          · simp only [inducedAdjMatrix_apply]
            refine (abs_add_le _ _).trans ?_
            have hb1 : ∀ p : ↥φ.pairs, |b ω (φ.equiv p).1| ≤ 1 := fun p ↦ by
              rcases hω _ (φ.equiv p).2 with h | h <;> simp [h]
            have h1 : |if h : (u.1, v.1) ∈ φ.pairs then b ω (φ.equiv ⟨(u.1, v.1), h⟩).1 else 0| ≤
              1 := by
              split_ifs with h
              · exact hb1 ⟨(u.1, v.1), h⟩
              · simp
            have h2 : |if h : (v.1, u.1) ∈ φ.pairs then b ω (φ.equiv ⟨(v.1, u.1), h⟩).1 else 0| ≤
              1 := by
              split_ifs with h
              · exact hb1 ⟨(v.1, u.1), h⟩
              · simp
            linarith
          · norm_num
        calc |s_diag u| * |zeroPadSubmatrix keep (inducedAdjMatrix φ (b ω)) u v| * |s_diag v|
            ≤ Real.sqrt 8 * 2 * Real.sqrt 8 := by
              gcongr
              · exact hs_le u
              · exact hs_le v
          _ = 2 * (Real.sqrt 8 * Real.sqrt 8) := by ring
          _ = 16 := by rw [Real.mul_self_sqrt (by norm_num)]; norm_num
      exact integrable_trace_pow_of_ae_bound hmeas (by norm_num) hbdd ℓ
    have hmarkov_tail : P_meas.real {ω | t_thr ≤ ‖Γ ω‖} ≤ (n : ℝ) ^ (-((1 / 3 : ℝ) * (k : ℝ))) := by
      have hm := measureReal_norm_ge_le_of_expected_trace hΓ_symm hr_ge1
        (show 0 < t_thr by positivity) hΓ_int htrace_le
      exact hm.trans (induced_trace_markov_bound hn2 hk1 rfl hratio_sq)
    refine ⟨keep, ?_⟩
    have hae_signs : P_meas.real {ω | ¬ ∀ U ∈ H, b ω U = 1 ∨ b ω U = -1} = 0 := by
      have h0 : P_meas {ω | ¬ ∀ U ∈ H, b ω U = 1 ∨ b ω U = -1} = 0 :=
        ae_iff.mp ((Filter.eventually_all_finset H).mpr fun U hU ↦ hSR.ae_eq_one_or_neg_one hU)
      rw [measureReal_def, h0, ENNReal.toReal_zero]
    have hsub_all :
        {ω | ¬ IsInducedSpectralCertificateAt φ (b ω) γ (δ / 5) keep} ⊆
          {ω | ¬ ∀ U ∈ H, b ω U = 1 ∨ b ω U = -1} ∪
          ({ω | ¬ ∀ u ∈ keep,
            D_diag u ≤ 6 * rowL1Norm (zeroPadSubmatrix keep (inducedAdjMatrix φ (b ω))) u} ∪
          {ω | t_thr ≤ ‖Γ ω‖}) := by
      intro ω hω
      by_cases hsigns : ∀ U ∈ H, b ω U = 1 ∨ b ω U = -1
      · right
        by_cases hrow : ∀ u ∈ keep,
            D_diag u ≤ 6 * rowL1Norm (zeroPadSubmatrix keep (inducedAdjMatrix φ (b ω))) u
        · right; by_contra hlt
          simp only [Set.mem_ofPred_eq, not_le] at hlt
          apply hω
          rw [isInducedSpectralCertificateAt_def]
          have hb_abs : ∀ U ∈ H, |b ω U| ≤ 1 :=
            fun U hU ↦ by rcases hsigns U hU with h | h <;> simp [h]
          refine ⟨?_, ?_⟩
          · have hdom : matrixL1Norm (inducedAdjMatrix φ (b ω) -
                zeroPadSubmatrix keep (inducedAdjMatrix φ (b ω))) ≤
                matrixL1Norm (zeroPadSubmatrix Finset.univ A1 - zeroPadSubmatrix keep A1) := by
              rw [matrixL1Norm_sub_zeroPadSubmatrix_eq, zeroPadSubmatrix_univ,
                matrixL1Norm_sub_zeroPadSubmatrix_eq]
              refine Finset.sum_le_sum fun S _ ↦ Finset.sum_le_sum fun T _ ↦ ?_
              split_ifs
              · exact le_rfl
              · rw [abs_of_nonneg (hA1_nn S T)]
                simp only [A1, inducedAdjMatrix_apply]
                refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;>
                  (split_ifs with h <;> [exact hb_abs _ (φ.equiv ⟨_, h⟩).2; simp])
            have hdel_le : matrixL1Norm (zeroPadSubmatrix Finset.univ A1 -
              zeroPadSubmatrix keep A1) ≤
                (1 / 4 : ℝ) * (n : ℝ) ^ (-δ / 2) * (H.card : ℝ) := by
              have hsub_card : (((Finset.univ : Finset ↥φ.vars).card - keep.card : ℕ) : ℝ) ≤
                  (φ.vars.card : ℝ) := by
                simp
              have hpow : (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (-δ) = (n : ℝ) ^ (-δ / 2) := by
                rw [← Real.rpow_add hn_pos]; congr 1; ring
              calc matrixL1Norm (zeroPadSubmatrix Finset.univ A1 - zeroPadSubmatrix keep A1)
                  ≤ 2 * ((1 / 8 : ℝ) * (n : ℝ) ^ (δ / 2)) * ((Finset.univ.card -
                    keep.card : ℕ) : ℝ) := hkeep_del
                _ ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (δ / 2) * (φ.vars.card : ℝ) := by
                    have := mul_le_mul_of_nonneg_left hsub_card (by positivity : (0 : ℝ) ≤
                      (1 / 4 : ℝ) * (n : ℝ) ^ (δ / 2))
                    linarith
                _ ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (δ / 2) * ((n : ℝ) ^ (-δ) * (H.card : ℝ)) :=
                    mul_le_mul_of_nonneg_left hvars (by positivity)
                _ = (1 / 4 : ℝ) * (n : ℝ) ^ (-δ / 2) * (H.card : ℝ) := by
                    rw [← hpow]; ring
            have hA1_keep_ge : (3 / 2 : ℝ) * (H.card : ℝ) ≤
              matrixL1Norm (zeroPadSubmatrix keep A1) := by
              have hsplit : matrixL1Norm A1 =
                  matrixL1Norm (zeroPadSubmatrix keep A1) +
                  matrixL1Norm (zeroPadSubmatrix Finset.univ A1 - zeroPadSubmatrix keep A1) := by
                rw [matrixL1Norm_def, matrixL1Norm_def, zeroPadSubmatrix_univ,
                  matrixL1Norm_sub_zeroPadSubmatrix_eq, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun S _ ↦ ?_
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun T _ ↦ ?_
                simp only [zeroPadSubmatrix_apply]; split_ifs <;> simp
              have hnd : (n : ℝ) ^ (-δ / 2) ≤ 1 :=
                Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤
                  n)) (by linarith)
              linarith [hsplit, hL1_A1, hdel_le,
                mul_le_mul_of_nonneg_right hnd (Nat.cast_nonneg H.card)]
            have hA'_ge : (1 / 4 : ℝ) * (H.card : ℝ) ≤ matrixL1Norm (inducedAdjMatrix φ (b ω)) := by
              have h1 : matrixL1Norm (zeroPadSubmatrix keep A1) ≤
                  6 * matrixL1Norm (zeroPadSubmatrix keep (inducedAdjMatrix φ (b ω))) := by
                rw [matrixL1Norm_eq_sum_rowL1Norm, matrixL1Norm_eq_sum_rowL1Norm, Finset.mul_sum]
                refine Finset.sum_le_sum fun u _ ↦ ?_
                by_cases hu : u ∈ keep
                · exact hrow u hu
                · simp [rowL1Norm_def, zeroPadSubmatrix_apply, hu]
              have h2 := matrixL1Norm_zeroPadSubmatrix_le keep (inducedAdjMatrix φ (b ω))
              linarith
            have hnd_mul : (1 / 4 : ℝ) * (n : ℝ) ^ (-δ / 2) * (H.card : ℝ) ≤
                (n : ℝ) ^ (-δ / 2) * matrixL1Norm (inducedAdjMatrix φ (b ω)) := by
              have := mul_le_mul_of_nonneg_left hA'_ge (Real.rpow_nonneg hn_pos.le (-δ / 2))
              linarith
            exact hdom.trans (hdel_le.trans (hnd_mul.trans
              (mul_le_mul_of_nonneg_right hγ (matrixL1Norm_nonneg _))))
          · have hrad := realMatrixSpectralRadius_normWalkMatrix_zeroPadSubmatrix_le keep
              (inducedAdjMatrix φ (b ω)) (by norm_num : (0 : ℝ) ≤ 6)
              (fun u hu ↦ lt_of_le_of_lt (by positivity) (hkeep_row u hu)) hrow
            calc
              realMatrixSpectralRadius
                  (normWalkMatrix (zeroPadSubmatrix keep (inducedAdjMatrix φ (b ω))))
                ≤ 6 * ‖Γ ω‖ := hrad
              _ ≤ 6 * t_thr := mul_le_mul_of_nonneg_left hlt.le (by norm_num)
              _ = (n : ℝ) ^ (-(δ / 5)) := by dsimp only [t_thr]; rw [neg_div]; ring
        · exact Or.inl hrow
      · exact Or.inl hsigns
    calc P_meas.real {ω | ¬ IsInducedSpectralCertificateAt φ (b ω) γ (δ / 5) keep}
        ≤ P_meas.real {ω | ¬ ∀ U ∈ H, b ω U = 1 ∨ b ω U = -1} +
            (P_meas.real {ω | ¬ ∀ u ∈ keep,
              D_diag u ≤ 6 * rowL1Norm (zeroPadSubmatrix keep (inducedAdjMatrix φ (b ω))) u} +
            P_meas.real {ω | t_thr ≤ ‖Γ ω‖}) :=
          (measureReal_mono hsub_all).trans ((measureReal_union_le _ _).trans
            (add_le_add le_rfl (measureReal_union_le _ _)))
      _ ≤ 0 + ((n : ℝ) ^ k * Real.exp (-(n : ℝ) ^ (δ / 2) / 288) +
            (n : ℝ) ^ (-((1 / 3 : ℝ) * (k : ℝ)))) := by rw [hae_signs]; gcongr
      _ = (n : ℝ) ^ k * Real.exp (-(n : ℝ) ^ (δ / 2) / 288) +
            (n : ℝ) ^ (-((1 / 3 : ℝ) * (k : ℝ))) := zero_add _
  · have hH0 : H = ∅ := Finset.not_nonempty_iff_eq_empty.mp hH_ne
    refine ⟨∅, ?_⟩
    have hcert : ∀ ω, IsInducedSpectralCertificateAt φ (b ω) γ (δ / 5) ∅ := fun ω ↦ by
      have h0 : inducedAdjMatrix φ (b ω) = 0 := by
        ext S T; simp only [inducedAdjMatrix_apply, Matrix.zero_apply]
        have hmt : φ.pairs = ∅ := Finset.card_eq_zero.mp (φ.card_pairs_eq.trans (by simp [hH0]))
        simp [hmt]
      rw [isInducedSpectralCertificateAt_def]
      refine ⟨by simp [h0, matrixL1Norm_def], by
        simp only [zeroPadSubmatrix_empty, normWalkMatrix_zero, realMatrixSpectralRadius_zero]
        positivity⟩
    have hmt : {ω | ¬ IsInducedSpectralCertificateAt φ (b ω) γ (δ / 5) ∅} = ∅ := by
      ext ω; simp [hcert ω]
    rw [hmt, measureReal_empty]; positivity

end Papers.arxiv_2608_18048
