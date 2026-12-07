module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dustin G. Mixon, Tom Needham, Nathan
   Willey, "Certifiably Correct Fréchet Means in Orbit Spaces", arXiv:2610.24191 (v2),
   https://arxiv.org/abs/2610.24191. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_24191.SDPCertificates
public import Papers.arxiv_2610_24191.Relaxations

import TauCeti.Analysis.InnerProductSpace.KyFan
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Sign-Invariant Relaxations and k-Fréchet Mean Clustering

This file formalizes Section 4.3 (`sec:pm`, `Relaxations.tex`) and Section 6.5 (`sec:applications`,
`Numerics.tex`) of Mixon, Needham, and Willey, *Certifiably Correct Fréchet Means in Orbit Spaces*
(`arXiv:2610.24191v2`), under standard Lean axioms:

* **Section 4.3 (Sign Invariance)**: `signSyncObjective` equivalence with `syncBlockObjective`
  on `orthSignSubgroup d`, spectral relaxation and `signRound`, rank-1 feasibility equivalence for
  `IsSignSDPFeasible`, and exact objective and supremum equivalence with `eqn:fullSDP`.
* **Section 6.5 ($k$-Fréchet Mean Clustering)**: `kFrechetClusteringCost` and monotone descent
  under alternating Voronoi orbit assignment and per-cluster Fréchet mean updates.

Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2610_24191

open scoped Matrix Kronecker InnerProductSpace Topology

/-! ## Section 4.3: Relaxations for Sign Invariance -/

/-- Sign-invariant synchronization objective $\langle X^\top X, \epsilon \epsilon^\top \rangle_F$
from `eqn:frechet_pm`. -/
noncomputable def signSyncObjective {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (ε : Fin n → ℝ) : ℝ :=
  frobInner (signGramMatrix x) (Matrix.vecMulVec ε ε)

theorem signSyncObjective_def {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    signSyncObjective x = fun ε ↦ frobInner (signGramMatrix x) (Matrix.vecMulVec ε ε) := by rfl

@[simp, grind =]
theorem signSyncObjective_apply {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (ε : Fin n → ℝ) :
    signSyncObjective x ε = frobInner (signGramMatrix x) (Matrix.vecMulVec ε ε) := by rfl

theorem signSyncObjective_eq_sum {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (ε : Fin n → ℝ) :
    signSyncObjective x ε = ∑ i : Fin n, ∑ j : Fin n, ⟪x i, x j⟫_ℝ * (ε i * ε j) := by
  rw [signSyncObjective_apply, frobInner_eq_sum]
  simp only [signGramMatrix_apply, Matrix.vecMulVec_apply]

theorem signSyncObjective_eq_norm_sum_smul_sq {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (ε : Fin n → ℝ) :
    signSyncObjective x ε = ‖∑ i : Fin n, ε i • x i‖ ^ 2 := by
  rw [signSyncObjective_eq_sum, ← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_left, inner_smul_right]
  simp only [conj_trivial]
  ring

theorem signSyncObjective_eq_inner_toEuclideanLin {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (ε : Fin n → ℝ) :
    signSyncObjective x ε =
      ⟪WithLp.toLp 2 ε, (signGramMatrix x).toEuclideanLin (WithLp.toLp 2 ε)⟫_ℝ := by
  rw [signSyncObjective_apply,
    frobInner_vecMulVec_right (signGramMatrix x) (WithLp.toLp 2 ε) (WithLp.toLp 2 ε)]
  rfl

/-- Map a sign vector coordinate $\epsilon_i \in \{\pm 1\}$ into `orthSignSubgroup d`. -/
noncomputable def signToOrthSignSubgroup {d : ℕ} (s : ℝ) : orthSignSubgroup d :=
  if 0 ≤ s then 1
  else ⟨⟨-1, (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mpr (by simp)⟩,
    mem_orthSignSubgroup_iff.mpr (Or.inr rfl)⟩

theorem signToOrthSignSubgroup_coe {d : ℕ} {s : ℝ} (hs : s ^ 2 = 1) :
    (signToOrthSignSubgroup (d := d) s).1.1 = s • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hdisj : s = 1 ∨ s = -1 := sq_eq_one_iff.mp hs
  dsimp [signToOrthSignSubgroup]
  rcases hdisj with rfl | rfl
  · simp
  · norm_num [neg_one_smul]

theorem orthMatToLIE_signToOrthSignSubgroup {d : ℕ} {s : ℝ} (hs : s ^ 2 = 1)
    (v : EuclideanSpace ℝ (Fin d)) :
    orthMatToLIE (signToOrthSignSubgroup (d := d) s).1 v = s • v := by
  ext a
  simp [signToOrthSignSubgroup_coe (d := d) hs, Matrix.smul_mulVec]

/-- Recover a $\{\pm 1\}$-valued sign scalar from an element of `orthSignSubgroup d`. -/
noncomputable def orthSignToSign {d : ℕ} (g : orthSignSubgroup d) : ℝ :=
  if g.1 = 1 then 1 else -1

theorem orthSignToSign_sq {d : ℕ} (g : orthSignSubgroup d) : (orthSignToSign g) ^ 2 = 1 := by
  dsimp [orthSignToSign]
  split_ifs <;> norm_num

theorem orthSignToSign_coe {d : ℕ} (g : orthSignSubgroup d) :
    g.1.1 = orthSignToSign g • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  dsimp [orthSignToSign]
  rcases mem_orthSignSubgroup_iff.mp g.2 with h1 | hneg
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, h1]
    simp
  · split_ifs with h1
    · rw [h1]; simp
    · rw [hneg, neg_one_smul]

theorem orthMatToLIE_orthSignSubgroup {d : ℕ} (g : orthSignSubgroup d)
    (v : EuclideanSpace ℝ (Fin d)) :
    orthMatToLIE g.1 v = orthSignToSign g • v := by
  ext a
  simp [orthSignToSign_coe g, Matrix.smul_mulVec]

/-- Exact equivalence (`eqn:frechet_pm`) between `syncBlockObjective` on `orthSignSubgroup d` and
`signSyncObjective` for any sign vector $\epsilon \in \{\pm 1\}^n$. -/
theorem syncBlockObjective_signToOrthSignSubgroup {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {ε : Fin n → ℝ} (hε : ∀ i : Fin n, ε i ^ 2 = 1) :
    syncBlockObjective x (fun i ↦ (signToOrthSignSubgroup (d := d) (ε i)).1.1) =
      signSyncObjective x ε := by
  rw [syncBlockObjective_apply, signSyncObjective_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [signToOrthSignSubgroup_coe (hε i), signToOrthSignSubgroup_coe (hε j),
    Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, smul_smul, frobInner_smul_right, frobInner_vecMulVec_left]
  have h1x : WithLp.toLp 2 ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ (x j).ofLp) = x j := by
    ext a; simp
  rw [h1x]
  ring

theorem syncBlockObjective_orthSignSubgroup_eq {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (g : Fin n → orthSignSubgroup d) :
    syncBlockObjective x (fun i ↦ (g i).1.1) =
      signSyncObjective x (fun i ↦ orthSignToSign (g i)) := by
  rw [syncBlockObjective_apply, signSyncObjective_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [orthSignToSign_coe (g i), orthSignToSign_coe (g j), Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
    frobInner_smul_right, frobInner_vecMulVec_left]
  have h1x : WithLp.toLp 2 ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ (x j).ofLp) = x j := by
    ext a; simp
  rw [h1x]
  ring

/-- Exact characterization of sign-invariant Fréchet means in $\mathbb{R}^d / \{\pm I\}$ via
maximizers of `signSyncObjective` over $\{\pm 1\}^n$. -/
theorem isFrechetMeanMetric_signGroup_iff_max_signSyncObjective {d n : ℕ} (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (q : OrbitSpace (signGroup (EuclideanSpace ℝ (Fin d))) (EuclideanSpace ℝ (Fin d))) :
    IsFrechetMeanMetric (fun i ↦ orbitMk (signGroup (EuclideanSpace ℝ (Fin d))) (x i)) q ↔
      ∃ ε : Fin n → ℝ,
        (∀ i : Fin n, ε i ^ 2 = 1) ∧
        (∀ δ : Fin n → ℝ, (∀ i : Fin n, δ i ^ 2 = 1) →
          signSyncObjective x δ ≤ signSyncObjective x ε) ∧
        q = orbitMk (signGroup (EuclideanSpace ℝ (Fin d)))
          (euclideanMean fun i ↦ ε i • x i) := by
  have hsub := orthMatSubgroup_orthSignSubgroup d
  revert q
  rw [← hsub]
  intro q
  rw [isFrechetMeanMetric_orthMatSubgroup_iff_of_finite (orthSignSubgroup d) hn x]
  constructor
  · rintro ⟨g, hgmax, rfl⟩
    refine ⟨fun i ↦ orthSignToSign (g i), fun i ↦ orthSignToSign_sq (g i), fun δ hδ ↦ ?_, ?_⟩
    · rw [← syncBlockObjective_signToOrthSignSubgroup x hδ,
        ← syncBlockObjective_orthSignSubgroup_eq x g]
      exact hgmax fun i ↦ signToOrthSignSubgroup (δ i)
    · congr 1
      refine congrArg euclideanMean (funext fun i ↦ ?_)
      exact orthMatToLIE_orthSignSubgroup (g i) (x i)
  · rintro ⟨ε, hε, hmax, rfl⟩
    refine ⟨fun i ↦ signToOrthSignSubgroup (ε i), fun h ↦ ?_, ?_⟩
    · rw [syncBlockObjective_orthSignSubgroup_eq x h,
        syncBlockObjective_signToOrthSignSubgroup x hε]
      exact hmax _ fun i ↦ orthSignToSign_sq (h i)
    · congr 1
      refine congrArg euclideanMean (funext fun i ↦ ?_)
      exact (orthMatToLIE_signToOrthSignSubgroup (hε i) (x i)).symm

/-! ### Section 4.3.1: Spectral Relaxation for Sign Invariance -/

theorem isSymmetric_signGramMatrix {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (signGramMatrix x).toEuclideanLin.IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_signGramMatrix x))

/-- Spectral upper bound for sign invariance (`sec:pm_spec`): for any $\epsilon \in \mathbb{R}^n$
with $\|\epsilon\|^2 = n$, `signSyncObjective x ε` is at most $n \cdot \lambda_1(X^\top X)$. -/
theorem signSyncObjective_le_card_mul_topEigenvalue {d n : ℕ} (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (ε : Fin n → ℝ)
    (hnorm : ‖WithLp.toLp 2 ε‖ ^ 2 = n) :
    let hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
    signSyncObjective x ε ≤
      (n : ℝ) * (isSymmetric_signGramMatrix x).eigenvalues hcard ⟨0, hn⟩ := by
  intro hcard
  let v := WithLp.toLp 2 ε
  have hv0 : v ≠ 0 := by
    intro h0
    have hzero : ‖v‖ ^ 2 = 0 := by rw [h0]; simp
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    linarith [hnorm]
  have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let w : Fin 1 → EuclideanSpace ℝ (Fin n) := fun _ ↦ ‖v‖⁻¹ • v
  have hw : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subsingleton.elim i j
    subst hij
    simp only [↓reduceIte, w, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
      conj_trivial]
    field_simp [hvnorm.ne']
  let S := (signGramMatrix x).toEuclideanLin
  let hS := isSymmetric_signGramMatrix x
  have hkf := hS.sum_re_inner_apply_self_le_sum_eigenvalues hcard hw
  have hfilter : Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < Fintype.card (Fin 1)) =
      {⟨0, hn⟩} := by
    ext j
    simp [Fin.ext_iff]
  simp only [hfilter, Finset.sum_singleton, Finset.univ_unique, Fin.default_eq_zero,
    RCLike.re_to_real] at hkf
  have hinner : ⟪S (w 0), w 0⟫_ℝ = (n : ℝ)⁻¹ * signSyncObjective x ε := by
    rw [signSyncObjective_eq_inner_toEuclideanLin]
    change ⟪S (‖v‖⁻¹ • v), ‖v‖⁻¹ • v⟫_ℝ = _
    rw [map_smul, inner_smul_left, inner_smul_right, hS v v]
    simp only [conj_trivial]
    rw [show ‖v‖⁻¹ * (‖v‖⁻¹ * ⟪v, S v⟫_ℝ) = (‖v‖ ^ 2)⁻¹ * ⟪v, S v⟫_ℝ by ring, hnorm]
  rw [hinner] at hkf
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact (inv_mul_le_iff₀ hnpos).mp hkf

/-- Spectral attainment for sign invariance (`sec:pm_spec`): taking $\epsilon = \sqrt{n} v_1$,
where $v_1$ is a unit top eigenvector of $X^\top X$, satisfies $\|\epsilon\|^2 = n$ and achieves
$n \cdot \lambda_1(X^\top X)$. -/
theorem exists_signSyncObjective_eq_card_mul_topEigenvalue {d n : ℕ} (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    let hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
    ∃ ε : Fin n → ℝ,
      ‖WithLp.toLp 2 ε‖ ^ 2 = n ∧
      signSyncObjective x ε =
        (n : ℝ) * (isSymmetric_signGramMatrix x).eigenvalues hcard ⟨0, hn⟩ := by
  intro hcard
  let hS := isSymmetric_signGramMatrix x
  let v₁ := hS.eigenvectorBasis hcard ⟨0, hn⟩
  let ε : Fin n → ℝ := fun i ↦ Real.sqrt n * v₁.ofLp i
  have hvec : WithLp.toLp 2 ε = Real.sqrt n • v₁ := by
    ext i; rfl
  refine ⟨ε, ?_, ?_⟩
  · rw [hvec, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Nat.cast_nonneg n),
      (hS.eigenvectorBasis hcard).orthonormal.norm_eq_one, one_pow, mul_one]
  · rw [signSyncObjective_eq_inner_toEuclideanLin, hvec, map_smul,
      hS.apply_eigenvectorBasis hcard ⟨0, hn⟩, inner_smul_left, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, (hS.eigenvectorBasis hcard).orthonormal.norm_eq_one]
    have hsqrt : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
    calc Real.sqrt n * (Real.sqrt n * (hS.eigenvalues hcard ⟨0, hn⟩ * 1 ^ 2))
        = (Real.sqrt n * Real.sqrt n) * hS.eigenvalues hcard ⟨0, hn⟩ := by ring
      _ = (n : ℝ) * hS.eigenvalues hcard ⟨0, hn⟩ := by rw [hsqrt]

/-- Sign rounding map $\epsilon_i = \mathrm{sign}(v_i) \in \{\pm 1\}$ from `sec:pm_spec` and
`sec:pm_sdp`. -/
noncomputable def signRound {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  if 0 ≤ v i then 1 else -1

theorem signRound_def {n : ℕ} (v : Fin n → ℝ) :
    signRound v = fun i ↦ if 0 ≤ v i then 1 else -1 := by rfl

@[simp, grind =]
theorem signRound_apply {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    signRound v i = if 0 ≤ v i then 1 else -1 := by rfl

theorem signRound_sq {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : (signRound v i) ^ 2 = 1 := by
  dsimp [signRound]; split_ifs <;> norm_num

theorem signRound_eq_one_or_neg_one {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    signRound v i = 1 ∨ signRound v i = -1 :=
  sq_eq_one_iff.mp (signRound_sq v i)

/-! ### Section 4.3.2: Semidefinite Relaxation for Sign Invariance -/

/-- Exact rank-1 equivalence (`sec:pm_sdp`): $Z$ is feasible for `eqn:pm_sdp` with rank $\le 1$ if
and only if $Z = \epsilon \epsilon^\top$ for some $\epsilon \in \{\pm 1\}^n$. -/
theorem isSignSDPFeasible_and_finrank_le_one_iff {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) :
    (IsSignSDPFeasible Z ∧ Module.finrank ℝ (LinearMap.range Z.toEuclideanLin) ≤ 1) ↔
      ∃ ε : Fin n → ℝ, (∀ i : Fin n, ε i ^ 2 = 1) ∧ Z = Matrix.vecMulVec ε ε := by
  rw [isSignSDPFeasible_iff]
  constructor
  · rintro ⟨⟨hZpsd, hZdiag⟩, hfin⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, by ext i; exact Fin.elim0 i⟩
    · let hZ : Z.IsHermitian := hZpsd.isHermitian
      have hrank : Z.rank ≤ 1 := by
        rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
        exact hfin
      rw [hZ.rank_eq_card_non_zero_eigs] at hrank
      have hne_zero : Z ≠ 0 := fun h0 ↦ by
        have h1 := hZdiag ⟨0, hn⟩
        rw [h0, Matrix.zero_apply] at h1
        norm_num at h1
      have hex_eig : ∃ k₀ : Fin n, hZ.eigenvalues k₀ ≠ 0 := by
        by_contra hnot
        push Not at hnot
        exact hne_zero (hZ.eigenvalues_eq_zero_iff.mp (funext hnot))
      obtain ⟨k₀, hk₀⟩ := hex_eig
      have hsub : Subsingleton {k : Fin n // hZ.eigenvalues k ≠ 0} :=
        Fintype.card_le_one_iff_subsingleton.mp hrank
      have hk_zero : ∀ k : Fin n, k ≠ k₀ → hZ.eigenvalues k = 0 := fun k hkne ↦ by
        by_contra hk
        have heq := Subsingleton.elim (⟨k, hk⟩ : {i : Fin n // hZ.eigenvalues i ≠ 0}) ⟨k₀, hk₀⟩
        exact hkne (congrArg Subtype.val heq)
      have hk₀_nn : 0 ≤ hZ.eigenvalues k₀ := hZpsd.eigenvalues_nonneg k₀
      let U : Matrix (Fin n) (Fin n) ℝ := (hZ.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
      let ε : Fin n → ℝ := fun i ↦ Real.sqrt (hZ.eigenvalues k₀) * U i k₀
      have hZeq : Z = Matrix.vecMulVec ε ε := by
        ext i j
        rw [hZ.apply_eq_sum_eigenvalues i j, Finset.sum_eq_single k₀]
        · simp only [star_trivial, Matrix.vecMulVec_apply, ε, U]
          have hsq : Real.sqrt (hZ.eigenvalues k₀) * Real.sqrt (hZ.eigenvalues k₀) =
              hZ.eigenvalues k₀ := Real.mul_self_sqrt hk₀_nn
          calc hZ.eigenvalues k₀ * (hZ.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) i k₀ *
                (hZ.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) j k₀
              = (Real.sqrt (hZ.eigenvalues k₀) * Real.sqrt (hZ.eigenvalues k₀)) *
                  ((hZ.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) i k₀ *
                    (hZ.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) j k₀) := by
                rw [hsq]; ring
            _ = _ := by ring
        · intro k _ hk
          simp [hk_zero k hk]
        · intro hk0
          exact absurd (Finset.mem_univ k₀) hk0
      refine ⟨ε, fun i ↦ ?_, hZeq⟩
      have hdiag := hZdiag i
      rw [hZeq, Matrix.vecMulVec_apply, ← sq] at hdiag
      exact hdiag
  · rintro ⟨ε, hε, rfl⟩
    refine ⟨⟨?_, fun i ↦ ?_⟩, ?_⟩
    · simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star ε
    · simp [Matrix.vecMulVec_apply, ← sq, hε i]
    · have hle : LinearMap.range (Matrix.vecMulVec ε ε).toEuclideanLin ≤
          Submodule.span ℝ {WithLp.toLp 2 ε} := by
        rintro _ ⟨v, rfl⟩
        have hvec : (Matrix.vecMulVec ε ε).toEuclideanLin v =
            (∑ j : Fin n, ε j * v.ofLp j) • WithLp.toLp 2 ε := by
          ext i
          change ((Matrix.vecMulVec ε ε) *ᵥ v.ofLp) i = (∑ j : Fin n, ε j * v.ofLp j) * ε i
          simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hvec]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      by_cases hv : WithLp.toLp 2 ε = 0
      · exact (Submodule.finrank_mono hle).trans (by rw [hv, Submodule.span_zero_singleton]; simp)
      · exact (Submodule.finrank_mono hle).trans (finrank_span_singleton hv).le

/-- Rank-1 equality form of `isSignSDPFeasible_and_finrank_le_one_iff` when $n > 0$. -/
theorem isSignSDPFeasible_and_rank_eq_one_iff {n : ℕ} (hn : 0 < n)
    (Z : Matrix (Fin n) (Fin n) ℝ) :
    (IsSignSDPFeasible Z ∧ Z.rank = 1) ↔
      ∃ ε : Fin n → ℝ, (∀ i : Fin n, ε i ^ 2 = 1) ∧ Z = Matrix.vecMulVec ε ε := by
  constructor
  · rintro ⟨hZ, hr⟩
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin] at hr
    exact (isSignSDPFeasible_and_finrank_le_one_iff Z).mp ⟨hZ, hr.le⟩
  · rintro ⟨ε, hε, rfl⟩
    have h := (isSignSDPFeasible_and_finrank_le_one_iff _).mpr ⟨ε, hε, rfl⟩
    refine ⟨h.1, le_antisymm ?_ ?_⟩
    · rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
      exact h.2
    · rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
      by_contra h0
      have hzero : Module.finrank ℝ (LinearMap.range (Matrix.vecMulVec ε ε).toEuclideanLin) = 0 :=
        by omega
      have hbot : LinearMap.range (Matrix.vecMulVec ε ε).toEuclideanLin = ⊥ :=
        (Submodule.finrank_eq_zero.mp hzero)
      have hzero_mat : (Matrix.vecMulVec ε ε).toEuclideanLin
          (WithLp.toLp 2 (Pi.single ⟨0, hn⟩ (1 : ℝ))) = 0 := by
        have hmem : (Matrix.vecMulVec ε ε).toEuclideanLin
            (WithLp.toLp 2 (Pi.single ⟨0, hn⟩ (1 : ℝ))) ∈
            LinearMap.range (Matrix.vecMulVec ε ε).toEuclideanLin := LinearMap.mem_range_self _ _
        rw [hbot] at hmem
        exact hmem
      have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp ⟨0, hn⟩) hzero_mat
      have hmul : ((Matrix.vecMulVec ε ε) *ᵥ
          (Pi.single ⟨0, hn⟩ (1 : ℝ) : Fin n → ℝ)) ⟨0, hn⟩ = 0 := hcoord
      rw [Matrix.mulVec_single] at hmul
      simp only [Pi.smul_apply, Matrix.col_apply, Matrix.vecMulVec_apply, ← sq,
        hε ⟨0, hn⟩] at hmul
      norm_num at hmul

/-- Rank-1 SDP tightness (`sec:pm_sdp`): when a solution $Z$ to `eqn:pm_sdp` has rank $1$, it
decomposes as $Z = \epsilon \epsilon^\top$ for a sign vector $\epsilon \in \{\pm 1\}^n$ solving
`eqn:frechet_pm` and determining a Fréchet mean in $\mathbb{R}^d / \{\pm I\}$. -/
theorem isFrechetMeanMetric_signGroup_of_isSignSDPOptimal_rank_eq_one {d n : ℕ} (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : IsSignSDPFeasible Z) (hrank : Z.rank = 1)
    (hOpt : ∀ W : Matrix (Fin n) (Fin n) ℝ, IsSignSDPFeasible W →
      frobInner (signGramMatrix x) W ≤ frobInner (signGramMatrix x) Z) :
    ∃ ε : Fin n → ℝ, (∀ i : Fin n, ε i ^ 2 = 1) ∧ Z = Matrix.vecMulVec ε ε ∧
      (∀ δ : Fin n → ℝ, (∀ i : Fin n, δ i ^ 2 = 1) →
        signSyncObjective x δ ≤ signSyncObjective x ε) ∧
      IsFrechetMeanMetric (fun i ↦ orbitMk (signGroup (EuclideanSpace ℝ (Fin d))) (x i))
        (orbitMk (signGroup (EuclideanSpace ℝ (Fin d))) (euclideanMean fun i ↦ ε i • x i)) := by
  obtain ⟨ε, hε, rfl⟩ := (isSignSDPFeasible_and_rank_eq_one_iff hn Z).mp ⟨hZ, hrank⟩
  have hmax : ∀ δ : Fin n → ℝ, (∀ i : Fin n, δ i ^ 2 = 1) →
      signSyncObjective x δ ≤ signSyncObjective x ε := fun δ hδ ↦ by
    rw [signSyncObjective_apply, signSyncObjective_apply]
    exact hOpt _ ((isSignSDPFeasible_and_rank_eq_one_iff hn _).mpr ⟨δ, hδ, rfl⟩).1
  exact ⟨ε, hε, rfl, hmax,
    (isFrechetMeanMetric_signGroup_iff_max_signSyncObjective hn x _).mpr ⟨ε, hε, hmax, rfl⟩⟩

/-- Exact objective agreement between `eqn:fullSDP` and `eqn:pm_sdp` under $Y = Z \otimes I_d$. -/
theorem frobInner_stackedDataGram_kronecker_one {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (Z : Matrix (Fin n) (Fin n) ℝ) :
    frobInner (stackedDataGram x) (Z ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) =
      frobInner (signGramMatrix x) Z := by
  rw [frobInner_eq_sum_blockExtract, frobInner_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [blockExtract_stackedDataGram, blockExtract_kronecker, frobInner_smul_right,
    frobInner_vecMulVec_left, signGramMatrix_apply]
  have h1x : WithLp.toLp 2 ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ (x j).ofLp) = x j := by
    ext a; simp
  rw [h1x, mul_comm]

private theorem abs_le_one_of_isSignSDPFeasible {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : IsSignSDPFeasible Z) (i j : Fin n) : |Z i j| ≤ 1 := by
  rw [isSignSDPFeasible_iff] at hZ
  have hsingle : ∀ a b : Fin n,
      (Pi.single a (1 : ℝ) : Fin n → ℝ) ⬝ᵥ (Z *ᵥ Pi.single b (1 : ℝ)) = Z a b := fun a b ↦ by
    rw [Matrix.mulVec_single, single_dotProduct]
    simp
  have hpos := hZ.1.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))
  have hneg := hZ.1.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))
  have hsym : Z j i = Z i j := by
    have hs := Matrix.isHermitian_iff_isSymm.mp hZ.1.isHermitian
    exact congrFun (congrFun hs i) j
  simp only [star_trivial, Matrix.mulVec_add, Matrix.mulVec_sub,
    dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct, hsingle] at hpos hneg
  rw [hZ.2 i, hZ.2 j, hsym] at hpos hneg
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Feasibility correspondence under $Y = Z \otimes I_d$ for $d > 0$: $Z \otimes I_d$ is feasible
for `IsFrechetSDPFeasible (orthSignSubgroup d)` if and only if $Z$ is feasible for
`IsSignSDPFeasible`. -/
theorem isFrechetSDPFeasible_orthSignSubgroup_kronecker_one_iff {d n : ℕ} (hd : 0 < d)
    (Z : Matrix (Fin n) (Fin n) ℝ) :
    IsFrechetSDPFeasible (orthSignSubgroup d) (Z ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) ↔
      IsSignSDPFeasible Z := by
  rw [isFrechetSDPFeasible_iff, isSignSDPFeasible_iff]
  constructor
  · rintro ⟨hYpsd, hYdiag, _⟩
    have hYsymm : (Z ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)).IsSymm :=
      Matrix.isHermitian_iff_isSymm.mp hYpsd.isHermitian
    let a₀ : Fin d := ⟨0, hd⟩
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v ↦ ?_⟩
      · ext i j
        have h := congrFun (congrFun hYsymm (j, a₀)) (i, a₀)
        simp only [Matrix.transpose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_eq,
          mul_one] at h
        exact h.symm
      · let w : Fin n × Fin d → ℝ := fun p ↦ if p.2 = a₀ then v p.1 else 0
        have hq : star v ⬝ᵥ (Z *ᵥ v) =
            star w ⬝ᵥ ((Z ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ w) := by
          simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
            Matrix.kroneckerMap_apply, Matrix.one_apply, w]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single a₀]
          · simp only [↓reduceIte, mul_ite, mul_one, mul_zero]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_eq_single a₀]
            · simp
            · intro b _ hb; simp [hb]
            · intro ha; exact absurd (Finset.mem_univ a₀) ha
          · intro a _ ha; simp [ha]
          · intro ha; exact absurd (Finset.mem_univ a₀) ha
        rw [hq]
        exact hYpsd.dotProduct_mulVec_nonneg w
    · have h1 := congrFun (congrFun (hYdiag i) a₀) a₀
      simpa [blockExtract_kronecker] using h1
  · rintro ⟨hZpsd, hZdiag⟩
    refine ⟨posSemidef_kronecker_one hZpsd, fun i ↦ ?_, fun i j ↦ ?_⟩
    · simp [blockExtract_kronecker, hZdiag i]
    · rw [blockExtract_kronecker]
      have hbd : |Z i j| ≤ 1 :=
        abs_le_one_of_isSignSDPFeasible ((isSignSDPFeasible_iff Z).mpr ⟨hZpsd, hZdiag⟩) i j
      have hab : -1 ≤ Z i j ∧ Z i j ≤ 1 := abs_le.mp hbd
      let gPos : orthSignSubgroup d := 1
      let gNeg : orthSignSubgroup d :=
        ⟨⟨-1, (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mpr (by simp)⟩,
          mem_orthSignSubgroup_iff.mpr (Or.inr rfl)⟩
      let S : Set (Matrix (Fin d) (Fin d) ℝ) :=
        (fun g : orthSignSubgroup d ↦ g.1.1) '' Set.univ
      have hm1 : (1 : Matrix (Fin d) (Fin d) ℝ) ∈ convexHull ℝ S :=
        subset_convexHull ℝ S ⟨gPos, Set.mem_univ _, rfl⟩
      have hm2 : (-1 : Matrix (Fin d) (Fin d) ℝ) ∈ convexHull ℝ S :=
        subset_convexHull ℝ S ⟨gNeg, Set.mem_univ _, rfl⟩
      have heq : Z i j • (1 : Matrix (Fin d) (Fin d) ℝ) =
          ((1 + Z i j) / 2) • (1 : Matrix (Fin d) (Fin d) ℝ) +
            ((1 - Z i j) / 2) • (-1 : Matrix (Fin d) (Fin d) ℝ) := by
        ext a b
        simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]
        ring
      rw [heq]
      exact (convex_convexHull ℝ S) hm1 hm2 (by linarith) (by linarith) (by ring)

/-- Every primal feasible matrix $Y$ of `eqn:fullSDP` for $G = \{\pm I_d\}$ ($d > 0$) has the
Kronecker product form $Y = Z \otimes I_d$ for a primal feasible matrix $Z$ of `eqn:pm_sdp`. -/
theorem exists_isSignSDPFeasible_eq_kronecker_one {d n : ℕ} (hd : 0 < d)
    {Y : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ}
    (hY : IsFrechetSDPFeasible (orthSignSubgroup d) Y) :
    ∃ Z : Matrix (Fin n) (Fin n) ℝ,
      IsSignSDPFeasible Z ∧ Y = Z ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  let Z : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (d : ℝ)⁻¹ * (blockExtract Y i j).trace
  have hscalar : ∀ i j : Fin n,
      blockExtract Y i j = Z i j • (1 : Matrix (Fin d) (Fin d) ℝ) := fun i j ↦ by
    let S : Set (Matrix (Fin d) (Fin d) ℝ) :=
      (fun g : orthSignSubgroup d ↦ g.1.1) '' Set.univ
    let C : Set (Matrix (Fin d) (Fin d) ℝ) :=
      {M | ∃ c : ℝ, M = c • (1 : Matrix (Fin d) (Fin d) ℝ)}
    have hCconv : Convex ℝ C := by
      rintro A ⟨a, rfl⟩ B ⟨b, rfl⟩ u v _ _ _
      exact ⟨u * a + v * b, by ext p q; simp; ring⟩
    have hsub : S ⊆ C := by
      rintro _ ⟨g, -, rfl⟩
      exact ⟨orthSignToSign g, orthSignToSign_coe g⟩
    have hmem : blockExtract Y i j ∈ C :=
      convexHull_min hsub hCconv (((isFrechetSDPFeasible_iff _ Y).mp hY).2.2 i j)
    rcases hmem with ⟨c, hc⟩
    have hZeq : Z i j = c := by
      simp only [Z, Matrix.of_apply, hc, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one,
        Fintype.card_fin]
      field_simp [hd0]
    rw [hZeq, hc]
  have hYeq : Y = Z ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by
    apply blockMatrix_ext
    intro i j
    rw [hscalar i j, blockExtract_kronecker]
  refine ⟨Z, ?_, hYeq⟩
  exact (isFrechetSDPFeasible_orthSignSubgroup_kronecker_one_iff hd Z).mp (hYeq ▸ hY)

/-- Exact equivalence of optimal SDP values between `eqn:fullSDP` for $G = \{\pm I_d\}$ and
`eqn:pm_sdp`. -/
theorem sSup_frechetSDP_orthSignSubgroup_eq_sSup_signSDP (d n : ℕ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    sSup ((frobInner (stackedDataGram x)) '' {Y | IsFrechetSDPFeasible (orthSignSubgroup d) Y}) =
      sSup ((frobInner (signGramMatrix x)) '' {Z | IsSignSDPFeasible Z}) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hS0 : stackedDataGram x = 0 := by ext ⟨i, a⟩; exact Fin.elim0 a
    have hG0 : signGramMatrix x = 0 := by ext i j; simp [PiLp.inner_apply]
    have hL : (frobInner (stackedDataGram x)) ''
        {Y | IsFrechetSDPFeasible (orthSignSubgroup 0) Y} = {0} := by
      ext r
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨Y, -, rfl⟩
        rw [hS0, frobInner_zero_left]
      · rintro rfl
        exact ⟨allOnesBlockId n 0, isFrechetSDPFeasible_allOnesBlockId _,
          by rw [hS0, frobInner_zero_left]⟩
    have hR : (frobInner (signGramMatrix x)) '' {Z | IsSignSDPFeasible Z} = {0} := by
      ext r
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨Z, -, rfl⟩
        rw [hG0, frobInner_zero_left]
      · rintro rfl
        exact ⟨allOnesMatrix n, isSignSDPFeasible_allOnesMatrix n,
          by rw [hG0, frobInner_zero_left]⟩
    rw [hL, hR]
  · congr 1
    ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨Y, hY, rfl⟩
      obtain ⟨Z, hZ, hYeq⟩ := exists_isSignSDPFeasible_eq_kronecker_one hd hY
      refine ⟨Z, hZ, ?_⟩
      rw [hYeq, frobInner_stackedDataGram_kronecker_one]
    · rintro ⟨Z, hZ, rfl⟩
      refine ⟨Z ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ),
        (isFrechetSDPFeasible_orthSignSubgroup_kronecker_one_iff hd Z).mpr hZ, ?_⟩
      exact frobInner_stackedDataGram_kronecker_one x Z

/-! ## Section 6.5: $k$-Fréchet Mean Clustering in Orbit Spaces -/

/-- Canonical tuple of sample points in cluster `i : Fin k` under `assign : Fin n → Fin k`. -/
noncomputable def clusterTuple {V : Type*} {n k : ℕ} (x : Fin n → V) (assign : Fin n → Fin k)
    (i : Fin k) :
    Fin (Finset.univ.filter (fun j : Fin n ↦ assign j = i)).card → V :=
  fun t ↦ x ((Finset.univ.filter (fun j : Fin n ↦ assign j = i)).equivFin.symm t).1

theorem clusterTuple_def {V : Type*} {n k : ℕ} (x : Fin n → V) (assign : Fin n → Fin k)
    (i : Fin k) :
    clusterTuple x assign i =
      fun t ↦ x ((Finset.univ.filter (fun j : Fin n ↦ assign j = i)).equivFin.symm t).1 := by
  rfl

@[simp, grind =]
theorem clusterTuple_apply {V : Type*} {n k : ℕ} (x : Fin n → V) (assign : Fin n → Fin k)
    (i : Fin k) (t : Fin (Finset.univ.filter (fun j : Fin n ↦ assign j = i)).card) :
    clusterTuple x assign i t =
      x ((Finset.univ.filter (fun j : Fin n ↦ assign j = i)).equivFin.symm t).1 := by rfl

/-- The $k$-Fréchet mean clustering objective `eqn:kfrechet`:
$\sum_{i=1}^k \sum_{j \in C_i} d([\mu_i], [x_j])^2$ for cluster assignment `assign` and
orbit-space cluster centers `centers`. -/
noncomputable def kFrechetClusteringCost {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {n k : ℕ} (x : Fin n → V)
    (assign : Fin n → Fin k) (centers : Fin k → OrbitSpace G V) : ℝ :=
  ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ assign j = i),
    dist (centers i) (orbitMk G (x j)) ^ 2

theorem kFrechetClusteringCost_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {n k : ℕ} (x : Fin n → V) :
    kFrechetClusteringCost G x = fun (assign : Fin n → Fin k) centers ↦
      ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ assign j = i),
        dist (centers i) (orbitMk G (x j)) ^ 2 := by rfl

@[simp, grind =]
theorem kFrechetClusteringCost_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {n k : ℕ} (x : Fin n → V)
    (assign : Fin n → Fin k) (centers : Fin k → OrbitSpace G V) :
    kFrechetClusteringCost G x assign centers =
      ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ assign j = i),
        dist (centers i) (orbitMk G (x j)) ^ 2 := by rfl

theorem kFrechetClusteringCost_eq_sum {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {n k : ℕ} (x : Fin n → V)
    (assign : Fin n → Fin k) (centers : Fin k → OrbitSpace G V) :
    kFrechetClusteringCost G x assign centers =
      ∑ j : Fin n, dist (centers (assign j)) (orbitMk G (x j)) ^ 2 := by
  rw [kFrechetClusteringCost_apply]
  have hcongr : ∀ i : Fin k,
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ assign j = i),
        dist (centers i) (orbitMk G (x j)) ^ 2) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ assign j = i),
        dist (centers (assign j)) (orbitMk G (x j)) ^ 2 := fun i ↦ by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [(Finset.mem_filter.mp hj).2]
  simp_rw [hcongr]
  exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun j ↦ dist (centers (assign j)) (orbitMk G (x j)) ^ 2)

theorem kFrechetClusteringCost_nonneg {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {n k : ℕ} (x : Fin n → V)
    (assign : Fin n → Fin k) (centers : Fin k → OrbitSpace G V) :
    0 ≤ kFrechetClusteringCost G x assign centers := by
  rw [kFrechetClusteringCost_eq_sum]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Monotonicity under Voronoi orbit reassignment: assigning each $[x_j]$ to the nearest center
$[\mu_i]$ in the quotient metric does not increase the $k$-Fréchet clustering cost. -/
theorem kFrechetClusteringCost_mono_assign {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {n k : ℕ} (x : Fin n → V)
    {assign assign' : Fin n → Fin k} {centers : Fin k → OrbitSpace G V}
    (hvor : ∀ j : Fin n,
      dist (centers (assign' j)) (orbitMk G (x j)) ≤
        dist (centers (assign j)) (orbitMk G (x j))) :
    kFrechetClusteringCost G x assign' centers ≤
      kFrechetClusteringCost G x assign centers := by
  rw [kFrechetClusteringCost_eq_sum, kFrechetClusteringCost_eq_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact pow_le_pow_left₀ dist_nonneg (hvor j) 2

/-- Existence of a Voronoi cluster assignment into $k > 0$ clusters minimizing quotient distance to
the centers. -/
theorem exists_voronoiAssign {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {n k : ℕ} (hk : 0 < k) (x : Fin n → V)
    (centers : Fin k → OrbitSpace G V) :
    ∃ assign' : Fin n → Fin k, ∀ (j : Fin n) (i : Fin k),
      dist (centers (assign' j)) (orbitMk G (x j)) ≤
        dist (centers i) (orbitMk G (x j)) := by
  have hex : ∀ j : Fin n, ∃ i₀ : Fin k, ∀ i : Fin k,
      dist (centers i₀) (orbitMk G (x j)) ≤ dist (centers i) (orbitMk G (x j)) := fun j ↦ by
    obtain ⟨i₀, -, hi₀⟩ := Set.exists_min_image Set.univ
      (fun i : Fin k ↦ dist (centers i) (orbitMk G (x j)))
      Set.finite_univ ⟨⟨0, hk⟩, Set.mem_univ _⟩
    exact ⟨i₀, fun i ↦ hi₀ i (Set.mem_univ i)⟩
  choose assign' hassign' using hex
  exact ⟨assign', hassign'⟩

private theorem sum_cluster_eq_sum_clusterTuple {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {n k : ℕ} (x : Fin n → V)
    (assign : Fin n → Fin k) (i : Fin k) (m : OrbitSpace G V) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ assign j = i),
        dist m (orbitMk G (x j)) ^ 2) =
      ∑ t : Fin (Finset.univ.filter (fun j : Fin n ↦ assign j = i)).card,
        dist m (orbitMk G (clusterTuple x assign i t)) ^ 2 := by
  let C := Finset.univ.filter (fun j : Fin n ↦ assign j = i)
  let e := C.equivFin
  refine Finset.sum_bij (fun j hj ↦ e ⟨j, hj⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun j₁ hj₁ j₂ hj₂ h ↦ by
      have h' := congrArg (fun u ↦ (e.symm u).1) h
      simpa using h')
    (fun t _ ↦ ⟨(e.symm t).1, (e.symm t).2, by simp⟩)
    (fun j hj ↦ ?_)
  rw [clusterTuple_apply]
  have hinv : (C.equivFin.symm (e ⟨j, hj⟩)).1 = j := by
    change ((e.symm (e ⟨j, hj⟩)) : Fin n) = j
    rw [Equiv.symm_apply_apply]
  rw [hinv]

/-- Monotonicity under per-cluster Fréchet mean updates: replacing each cluster center with a
Fréchet mean of its assigned orbit cluster does not increase the $k$-Fréchet clustering cost. -/
theorem kFrechetClusteringCost_mono_centers_of_isFrechetMeanMetric {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (G : Subgroup (V ≃ₗᵢ[ℝ] V))
    {n k : ℕ} (x : Fin n → V) (assign : Fin n → Fin k)
    {centers centers' : Fin k → OrbitSpace G V}
    (hmean : ∀ i : Fin k,
      IsFrechetMeanMetric (fun t ↦ orbitMk G (clusterTuple x assign i t)) (centers' i)) :
    kFrechetClusteringCost G x assign centers' ≤
      kFrechetClusteringCost G x assign centers := by
  rw [kFrechetClusteringCost_apply, kFrechetClusteringCost_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [sum_cluster_eq_sum_clusterTuple, sum_cluster_eq_sum_clusterTuple]
  let C := Finset.univ.filter (fun j : Fin n ↦ assign j = i)
  rcases Nat.eq_zero_or_pos C.card with h0 | hpos
  · simp [C, h0]
  · have hc_pos : (0 : ℝ) < C.card := Nat.cast_pos.mpr hpos
    have hle := (isFrechetMeanMetric_iff _ _).mp (hmean i) (centers i)
    simp only [frechetFunctionalMetric_apply] at hle
    exact le_of_mul_le_mul_left hle (inv_pos.mpr hc_pos)

/-- Alternating minimization descent for $k$-Fréchet mean clustering: a Voronoi assignment update
followed by a per-cluster Fréchet mean update monotonically decreases `kFrechetClusteringCost`. -/
theorem kFrechetClusteringCost_alternating_descent {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {n k : ℕ} (x : Fin n → V)
    {assign assign' : Fin n → Fin k} {centers centers' : Fin k → OrbitSpace G V}
    (hvor : ∀ j : Fin n,
      dist (centers (assign' j)) (orbitMk G (x j)) ≤
        dist (centers (assign j)) (orbitMk G (x j)))
    (hmean : ∀ i : Fin k,
      IsFrechetMeanMetric (fun t ↦ orbitMk G (clusterTuple x assign' i t)) (centers' i)) :
    kFrechetClusteringCost G x assign' centers' ≤
      kFrechetClusteringCost G x assign' centers ∧
    kFrechetClusteringCost G x assign' centers ≤
      kFrechetClusteringCost G x assign centers :=
  ⟨kFrechetClusteringCost_mono_centers_of_isFrechetMeanMetric G x assign' hmean,
    kFrechetClusteringCost_mono_assign G x hvor⟩

/-- Existence of a cost-decreasing alternating clustering iteration for any finite orthogonal
group $G \le O(V)$ and $k > 0$. -/
theorem exists_kFrechetStep {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (G : Subgroup (V ≃ₗᵢ[ℝ] V)) [Finite G] {n k : ℕ} (hk : 0 < k) (x : Fin n → V)
    (assign : Fin n → Fin k) (centers : Fin k → OrbitSpace G V) :
    ∃ (assign' : Fin n → Fin k) (centers' : Fin k → OrbitSpace G V),
      (∀ i : Fin k,
        IsFrechetMeanMetric (fun t ↦ orbitMk G (clusterTuple x assign' i t)) (centers' i)) ∧
      kFrechetClusteringCost G x assign' centers' ≤
        kFrechetClusteringCost G x assign' centers ∧
      kFrechetClusteringCost G x assign' centers ≤
        kFrechetClusteringCost G x assign centers := by
  obtain ⟨assign', hvor⟩ := exists_voronoiAssign G hk x centers
  have hex : ∀ i : Fin k, ∃ μ : OrbitSpace G V,
      IsFrechetMeanMetric (fun t ↦ orbitMk G (clusterTuple x assign' i t)) μ := fun i ↦ by
    let C := Finset.univ.filter (fun j : Fin n ↦ assign' j = i)
    rcases Nat.eq_zero_or_pos C.card with h0 | hpos
    · refine ⟨centers i, (isFrechetMeanMetric_iff _ _).mpr fun m ↦ ?_⟩
      simp only [frechetFunctionalMetric_apply, C, h0, Nat.cast_zero, inv_zero, zero_mul, le_rfl]
    · exact exists_isFrechetMeanMetric G hpos (clusterTuple x assign' i)
  choose centers' hmean using hex
  exact ⟨assign', centers', hmean,
    kFrechetClusteringCost_alternating_descent G x (fun j ↦ hvor j (assign j)) hmean⟩

end Papers.arxiv_2610_24191
