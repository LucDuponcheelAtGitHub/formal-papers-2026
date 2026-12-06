module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cailing Yao, Bingzhe Hou, Yue Xin, "The
   $ϕ$-conjugation of quaternionic matrices and generalized Autonne-Takagi factorization",
   arXiv:2609.22825, https://arxiv.org/abs/2609.22825. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_22825.Defs
public import PaperLib.LinearAlgebra.Quaternion.RightSpectrum
public import Mathlib.Analysis.Matrix.Spectrum


import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

/-!
# $\phi$-Similarity, Sylvester Equations, Triangular Spectra, and $\phi$-Hermitian Diagonalization

This module formalizes Section 3 (Part 1) of Cailing Yao, Bingzhe Hou, and Yue Xin,
*The $\phi$-conjugation of quaternionic matrices and generalized Autonne-Takagi factorization*
(`arXiv:2609.22825`), covering scalar $\phi$-similarity, quaternionic Sylvester equations,
right $\phi$-eigenvalues of triangular matrices, the centralizer subalgebra $\mathbb{C}_{I_\phi}$,
unitary $\phi$-diagonalization of $\phi$-Hermitian matrices for $\phi \in \mathbb{S}'$, and
counterexamples to two false scalar $\phi$-similarity claims in the source text.

## Main declarations

* `isQuatSimilar_iff_norm_eq_and_re_eq`: Lemma 3.2 characterizing similarity of nonzero
  quaternions via norm and real part.
* `exists_quatPhiSimilar_iff`, `exists_quatPhiSimilar_iff_re_mul_left`,
  `exists_quatPhiSimilar_iff_of_mem_pure_or_pm_one`, `counterexample_lemma_1154`: repaired
  Lemma 3.3 characterizing scalar $\phi$-similarity via
  $\mathrm{Re}(a\overline{\phi}) = \mathrm{Re}(b\overline{\phi})$ (equivalently
  $\mathrm{Re}(\overline{\phi} a) = \mathrm{Re}(\overline{\phi} b)$), its specialization to
  $\phi \in \mathbb{S} \cup \{\pm 1\}$, and an explicit counterexample for
  $\phi \in \mathbb{S}'$ to the paper's claim using $\mathrm{Re}(\phi a) = \mathrm{Re}(\phi b)$.
* `exists_quat_sylvester_sol`, `isQuatSimilar_mul_left_iff_exists_quatPhiSimilar_star`,
  `exists_quatPhi_sylvester_sol`, `exists_quatPhi_sylvester_sol_of_mem_pure_or_pm_one`,
  `counterexample_lemma_815`: Roth's quaternionic Sylvester theorem (`\cite{RE1944}`), repaired
  Lemma 3.4 for $a x + b = \overline{x}^{\phi} c$ under $a \nsim_{\overline{\phi}} c$,
  its specialization to $\phi \in \mathbb{S} \cup \{\pm 1\}$, and an explicit counterexample for
  $\phi \in \mathbb{S}'$.
* `mem_rightPhiEigenvalues_iff_of_upperTriangular`,
  `diag_mem_rightPhiEigenvalues_of_upperTriangular`: Theorem 3.5 characterizing right
  $\phi$-eigenvalues of upper triangular quaternionic matrices for all $\phi \in \mathbb{S}^3$.
* `quatCommutant`, `imagUnit`, `subalgebraC_Iphi`, `mem_subalgebraC_Iphi_of_commute`,
  `mem_range_coe_of_quatPhiConj_eq_star`, `entries_mem_subalgebraC_Iphi_of_isPhiHermitian`,
  `isHermitian_and_exists_unitary_diag_of_isPhiHermitian`: Lemmas 3.11 and
  3.12, Proposition 3.13, and Theorem 3.14 on unitary
  $\phi$-diagonalization of $\phi$-Hermitian matrices for $\phi \in \mathbb{S}'$.
* `eq_zero_of_quatPhiConj_eq_neg_of_re_ne_zero`, `eq_zero_of_quatPhiConj_eq_neg`,
  `example_1163_neg_one_mem_rightPhiEigenvalues`, `example_1163_one_notMem_rightPhiEigenvalues`,
  `example_1163_real_diag_sum_eq_neg_three`, `example_1163_not_areUnitaryPhiCongruent_nonneg_diag`:
  Lemma 3.16 and Example 3.17 on $\mathbb{S}^3 \setminus \mathbb{S}$.

## Source correspondence

* `The_phi-conjugation_of_quaternionic_matrices.tex`:
  - Section 3, Part 1 (`lines 581–880`): Lemmas 3.2, 3.3, 3.4,
    Theorem 3.5, Lemmas 3.11, 3.12, Proposition 3.13,
    Theorem 3.14, Lemma 3.16, and Example 3.17.

## Formalization notes

* Lemma 3.3 (`line 586`): for $\phi \in \mathbb{S}'$, $a \sim_{\phi} b$ is equivalent
  to $|a| = |b|$ and $\mathrm{Re}(a\overline{\phi}) = \mathrm{Re}(b\overline{\phi})$, not
  $\mathrm{Re}(\phi a) = \mathrm{Re}(\phi b)$ (`counterexample_lemma_1154`).
* Lemma 3.4 (`line 598`): for $\phi \in \mathbb{S}'$, solvability of
  $a x + b = \overline{x}^{\phi} c$ requires $\phi a \nsim \phi c$ (equivalently
  $a \nsim_{\overline{\phi}} c$), whereas $a \nsim_{\phi} c$ does not suffice
  (`counterexample_lemma_815`).
-/

public section

open scoped Quaternion Matrix

namespace Papers.arxiv_2609_22825

/-! ### Scalar quaternion similarity and $\phi$-similarity (Lemmas 3.2 and 3.3) -/

section ScalarPhiSimilarity

/-- Helper: for `φ ∈ unitQuaternions` and any `p : ℍ[ℝ]`,
`(quatPhiConj φ p)⁻¹ = star φ * p⁻¹ * φ`. -/
private theorem inv_quatPhiConj_of_mem_unitQuaternions {φ : ℍ[ℝ]}
    (hφ : φ ∈ unitQuaternions) (p : ℍ[ℝ]) :
    (quatPhiConj φ p)⁻¹ = star φ * p⁻¹ * φ := by
  have hφ0 : φ ≠ 0 := ne_zero_of_mem_unitQuaternions hφ
  have hsφ0 : star φ ≠ 0 := star_ne_zero.mpr hφ0
  have hinvφ : φ⁻¹ = star φ := inv_eq_star_of_mem_unitQuaternions hφ
  have hinvsφ : (star φ)⁻¹ = φ := by
    calc
      (star φ)⁻¹ = (star φ)⁻¹ * (star φ * φ) := by
        rw [star_mul_self_of_mem_unitQuaternions hφ, mul_one]
      _ = ((star φ)⁻¹ * star φ) * φ := by rw [mul_assoc]
      _ = φ := by rw [inv_mul_cancel₀ hsφ0, one_mul]
  rw [quatPhiConj_def, mul_inv_rev, mul_inv_rev, hinvφ, hinvsφ, mul_assoc]

/-- Helper: `(quatPhiConj φ p)⁻¹ = quatPhiConj φ p⁻¹` when `φ ∈ unitQuaternions`. -/
private theorem inv_quatPhiConj_eq_quatPhiConj_inv {φ : ℍ[ℝ]}
    (hφ : φ ∈ unitQuaternions) (p : ℍ[ℝ]) :
    (quatPhiConj φ p)⁻¹ = quatPhiConj φ p⁻¹ := by
  rw [inv_quatPhiConj_of_mem_unitQuaternions hφ, quatPhiConj_def]

/-- Helper: `quatPhiConj (star φ) p = quatPhiConj φ p` when
`φ ∈ pureUnitQuaternions ∨ φ = 1 ∨ φ = -1`. -/
private theorem quatPhiConj_star_eq_of_mem_pure_or_pm_one {φ : ℍ[ℝ]}
    (hφ : φ ∈ pureUnitQuaternions ∨ φ = 1 ∨ φ = -1) (p : ℍ[ℝ]) :
    quatPhiConj (star φ) p = quatPhiConj φ p := by
  rcases hφ with hpure | rfl | rfl
  · have hstar : star φ = -φ := star_eq_neg_of_mem_pureUnitQuaternions hpure
    simp [quatPhiConj_def, hstar]
  · simp [quatPhiConj_def]
  · simp [quatPhiConj_def]

/-- Helper: if `φ ∈ pureUnitQuaternions ∨ φ = 1 ∨ φ = -1`, then `φ ∈ unitQuaternions`. -/
private theorem mem_unitQuaternions_of_mem_pure_or_pm_one {φ : ℍ[ℝ]}
    (hφ : φ ∈ pureUnitQuaternions ∨ φ = 1 ∨ φ = -1) :
    φ ∈ unitQuaternions := by
  rcases hφ with hpure | rfl | rfl
  · exact hpure.1
  · simp [mem_unitQuaternions_iff]
  · simp [mem_unitQuaternions_iff]

/-- Helper: for any two quaternions `x y : ℍ[ℝ]`, `(x * y).re = (y * x).re`. -/
private theorem re_mul_comm (x y : ℍ[ℝ]) : (x * y).re = (y * x).re := by
  simp only [QuaternionAlgebra.re_mul]
  ring

/-- Lemma 3.2 (`\cite{Z}`): two nonzero real quaternions `a, b : ℍ[ℝ]` are similar
(`Quaternion.IsQuatSimilar a b`) if and only if `‖a‖ = ‖b‖` and `a.re = b.re`. -/
theorem isQuatSimilar_iff_norm_eq_and_re_eq {a b : ℍ[ℝ]} (ha : a ≠ 0) (hb : b ≠ 0) :
    Quaternion.IsQuatSimilar a b ↔ ‖a‖ = ‖b‖ ∧ a.re = b.re := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  rw [Quaternion.isQuatSimilar_iff_re_eq_and_normSq_eq, and_comm,
    Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_eq_norm_mul_self]
  refine and_congr_left' ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  nlinarith

/-- Bridge characterization of scalar $\phi$-similarity: for `φ ∈ unitQuaternions`,
`a` is $\phi$-similar to `b` if and only if `a * star φ` is similar to `b * star φ`. -/
private theorem exists_quatPhiSimilar_iff_isQuatSimilar_mul_star {φ : ℍ[ℝ]}
    (hφ : φ ∈ unitQuaternions) (a b : ℍ[ℝ]) :
    (∃ p : ℍ[ℝ], p ≠ 0 ∧ p * a * (quatPhiConj φ p)⁻¹ = b) ↔
      Quaternion.IsQuatSimilar (a * star φ) (b * star φ) := by
  rw [Quaternion.isQuatSimilar_iff]
  constructor
  · rintro ⟨p, hp, hpb⟩
    refine ⟨p⁻¹, inv_ne_zero hp, ?_⟩
    rw [inv_inv, ← hpb, inv_quatPhiConj_of_mem_unitQuaternions hφ]
    calc
      (p * a * (star φ * p⁻¹ * φ)) * star φ
          = (p * (a * star φ) * p⁻¹) * (φ * star φ) := by simp only [mul_assoc]
      _ = p * (a * star φ) * p⁻¹ := by
          rw [mul_star_self_of_mem_unitQuaternions hφ, mul_one]
  · rintro ⟨u, hu, hub⟩
    refine ⟨u⁻¹, inv_ne_zero hu, ?_⟩
    rw [inv_quatPhiConj_of_mem_unitQuaternions hφ, inv_inv]
    calc
      u⁻¹ * a * (star φ * u * φ) = (u⁻¹ * (a * star φ) * u) * φ := by simp only [mul_assoc]
      _ = (b * star φ) * φ := by rw [hub]
      _ = b * (star φ * φ) := by rw [mul_assoc]
      _ = b := by rw [star_mul_self_of_mem_unitQuaternions hφ, mul_one]

/-- Repaired Lemma 3.3 (first form): for `φ ∈ unitQuaternions` and nonzero
`a b : ℍ[ℝ]`, $a \sim_{\phi} b$ if and only if `‖a‖ = ‖b‖` and
`(a * star φ).re = (b * star φ).re`. -/
theorem exists_quatPhiSimilar_iff {φ : ℍ[ℝ]} (hφ : φ ∈ unitQuaternions)
    {a b : ℍ[ℝ]} (ha : a ≠ 0) (hb : b ≠ 0) :
    (∃ p : ℍ[ℝ], p ≠ 0 ∧ p * a * (quatPhiConj φ p)⁻¹ = b) ↔
      ‖a‖ = ‖b‖ ∧ (a * star φ).re = (b * star φ).re := by
  have hsφ0 : star φ ≠ 0 := star_ne_zero.mpr (ne_zero_of_mem_unitQuaternions hφ)
  have hnormφ : ‖star φ‖ = 1 := by
    rw [norm_star]
    have hns : Quaternion.normSq φ = 1 := hφ
    rw [Quaternion.normSq_eq_norm_mul_self] at hns
    nlinarith [norm_nonneg φ]
  rw [exists_quatPhiSimilar_iff_isQuatSimilar_mul_star hφ,
    isQuatSimilar_iff_norm_eq_and_re_eq (mul_ne_zero ha hsφ0) (mul_ne_zero hb hsφ0),
    norm_mul, norm_mul, hnormφ, mul_one, mul_one]

/-- Repaired Lemma 3.3 (equivalent left-multiplication form): for
`φ ∈ unitQuaternions` and nonzero `a b : ℍ[ℝ]`, $a \sim_{\phi} b$ if and only if `‖a‖ = ‖b‖` and
`(star φ * a).re = (star φ * b).re`. -/
theorem exists_quatPhiSimilar_iff_re_mul_left {φ : ℍ[ℝ]} (hφ : φ ∈ unitQuaternions)
    {a b : ℍ[ℝ]} (ha : a ≠ 0) (hb : b ≠ 0) :
    (∃ p : ℍ[ℝ], p ≠ 0 ∧ p * a * (quatPhiConj φ p)⁻¹ = b) ↔
      ‖a‖ = ‖b‖ ∧ (star φ * a).re = (star φ * b).re := by
  rw [exists_quatPhiSimilar_iff hφ ha hb, re_mul_comm a (star φ), re_mul_comm b (star φ)]

/-- Specialization of Lemma 3.3 to $\phi \in \mathbb{S} \cup \{\pm 1\}$:
for `φ ∈ pureUnitQuaternions ∨ φ = 1 ∨ φ = -1` and nonzero `a b : ℍ[ℝ]`, $a \sim_{\phi} b$ if and
only if `‖a‖ = ‖b‖` and `(φ * a).re = (φ * b).re`. -/
theorem exists_quatPhiSimilar_iff_of_mem_pure_or_pm_one {φ : ℍ[ℝ]}
    (hφ : φ ∈ pureUnitQuaternions ∨ φ = 1 ∨ φ = -1) {a b : ℍ[ℝ]} (ha : a ≠ 0) (hb : b ≠ 0) :
    (∃ p : ℍ[ℝ], p ≠ 0 ∧ p * a * (quatPhiConj φ p)⁻¹ = b) ↔
      ‖a‖ = ‖b‖ ∧ (φ * a).re = (φ * b).re := by
  rw [exists_quatPhiSimilar_iff_re_mul_left (mem_unitQuaternions_of_mem_pure_or_pm_one hφ) ha hb]
  refine and_congr_right' ?_
  rcases hφ with hpure | rfl | rfl
  · have hstar : star φ = -φ := star_eq_neg_of_mem_pureUnitQuaternions hpure
    simp only [hstar, neg_mul]
    exact neg_inj
  · simp
  · simp

/-- Counterexample to Lemma 3.3 for $\phi \in \mathbb{S}'$: for
$\phi = \frac{1}{\sqrt{2}}(1 + \mathbf{i}) \in \mathbb{S}'$, $a = 1$, and $b = \mathbf{i}$,
we have $a \sim_{\phi} b$ (via $p = \mathbf{j}$) even though $\mathrm{Re}(\phi a) \neq
\mathrm{Re}(\phi b)$. -/
theorem counterexample_lemma_1154 :
    ∃ (φ a b : ℍ[ℝ]),
      φ ∈ nonPureUnitQuaternions ∧ a ≠ 0 ∧ b ≠ 0 ∧
      (∃ p : ℍ[ℝ], p ≠ 0 ∧ p * a * (quatPhiConj φ p)⁻¹ = b) ∧
      (φ * a).re ≠ (φ * b).re := by
  let s : ℝ := 1 / Real.sqrt 2
  let φ : ℍ[ℝ] := ⟨s, s, 0, 0⟩
  let a : ℍ[ℝ] := 1
  let b : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  let p : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
  have hs_pos : 0 < s := by positivity
  have hs_sq : s * s = (2 : ℝ)⁻¹ := by
    dsimp [s]
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hφ : φ ∈ nonPureUnitQuaternions := by
    rw [mem_nonPureUnitQuaternions_iff, Quaternion.normSq_def]
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [φ]
      linarith
    · exact ne_of_gt hs_pos
    · intro h1
      have him := congrArg QuaternionAlgebra.imI h1
      simp [φ] at him
      linarith
    · intro hm1
      have him := congrArg QuaternionAlgebra.imI hm1
      simp [φ] at him
      linarith
  have ha : a ≠ 0 := one_ne_zero
  have hb : b ≠ 0 := by
    intro h0
    have him := congrArg QuaternionAlgebra.imI h0
    simp [b] at him
  have hp : p ≠ 0 := by
    intro h0
    have him := congrArg QuaternionAlgebra.imJ h0
    simp [p] at him
  have hconj : quatPhiConj φ p = ⟨0, 0, 0, -1⟩ := by
    rw [quatPhiConj_def]
    ext <;> simp [φ, p]
    linarith
  have hinv : (quatPhiConj φ p)⁻¹ = ⟨0, 0, 0, 1⟩ := by
    rw [hconj]
    refine inv_eq_of_mul_eq_one_right ?_
    ext <;> simp
  refine ⟨φ, a, b, hφ, ha, hb, ⟨p, hp, ?_⟩, ?_⟩
  · rw [hinv]
    ext <;> simp [a, b, p]
  · simp only [φ, a, b, mul_one, QuaternionAlgebra.re_mul]
    linarith

end ScalarPhiSimilarity

/-! ### Quaternionic Sylvester equations (Lemma 3.4) -/

section SylvesterEquations

/-- `ℝ`-linear Sylvester operator $x \mapsto a x - x c$ on $\mathbb{H}$. -/
private def quatSylvesterLinearMap (a c : ℍ[ℝ]) : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] where
  toFun x := a * x - x * c
  map_add' x y := by
    rw [mul_add, add_mul]
    abel
  map_smul' r x := by
    simp only [RingHom.id_apply, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]

/-- Roth's theorem (`\cite{RE1944}`): for `a b c : ℍ[ℝ]`, if `a` is not similar to `c`, then the
quaternionic Sylvester equation `a * x + b = x * c` admits a solution `x : ℍ[ℝ]`. -/
theorem exists_quat_sylvester_sol {a c : ℍ[ℝ]}
    (hnot : ¬ Quaternion.IsQuatSimilar a c) (b : ℍ[ℝ]) :
    ∃ x : ℍ[ℝ], a * x + b = x * c := by
  have hinj : Function.Injective (quatSylvesterLinearMap a c) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    apply hnot
    rw [Quaternion.isQuatSimilar_iff]
    refine ⟨x, hx0, ?_⟩
    have hax : a * x = x * c := sub_eq_zero.mp hx
    calc
      c = (x⁻¹ * x) * c := by rw [inv_mul_cancel₀ hx0, one_mul]
      _ = x⁻¹ * (a * x) := by rw [mul_assoc, hax]
      _ = x⁻¹ * a * x := by rw [mul_assoc]
  have hsurj : Function.Surjective (quatSylvesterLinearMap a c) :=
    LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨x, hx⟩ := hsurj (-b)
  refine ⟨x, ?_⟩
  change a * x - x * c = -b at hx
  calc
    a * x + b = (a * x - x * c) + x * c + b := by abel
    _ = -b + x * c + b := by rw [hx]
    _ = x * c := by abel

/-- Equivalence between `Quaternion.IsQuatSimilar (φ * a) (φ * c)` and
$(star\ \phi)$-similarity of `a` and `c` when `φ ∈ unitQuaternions`. -/
theorem isQuatSimilar_mul_left_iff_exists_quatPhiSimilar_star {φ : ℍ[ℝ]}
    (hφ : φ ∈ unitQuaternions) (a c : ℍ[ℝ]) :
    Quaternion.IsQuatSimilar (φ * a) (φ * c) ↔
      ∃ p : ℍ[ℝ], p ≠ 0 ∧ p * a * (quatPhiConj (star φ) p)⁻¹ = c := by
  have hφ0 : φ ≠ 0 := ne_zero_of_mem_unitQuaternions hφ
  have hsφ : star φ ∈ unitQuaternions := by
    rw [mem_unitQuaternions_iff, Quaternion.normSq_star]
    exact hφ
  have hsim_a : Quaternion.IsQuatSimilar (φ * a) (a * φ) := by
    rw [Quaternion.isQuatSimilar_iff]
    exact ⟨φ, hφ0, by rw [← mul_assoc, inv_mul_cancel₀ hφ0, one_mul]⟩
  have hsim_c : Quaternion.IsQuatSimilar (φ * c) (c * φ) := by
    rw [Quaternion.isQuatSimilar_iff]
    exact ⟨φ, hφ0, by rw [← mul_assoc, inv_mul_cancel₀ hφ0, one_mul]⟩
  rw [exists_quatPhiSimilar_iff_isQuatSimilar_mul_star hsφ, star_star]
  exact ⟨fun h ↦ hsim_a.symm.trans (h.trans hsim_c), fun h ↦ hsim_a.trans (h.trans hsim_c.symm)⟩

/-- Repaired Lemma 3.4: for `φ ∈ unitQuaternions` and `a b c : ℍ[ℝ]`, if
`¬ Quaternion.IsQuatSimilar (φ * a) (φ * c)` (equivalently
`¬ ∃ p : ℍ[ℝ], p ≠ 0 ∧ p * a * (quatPhiConj (star φ) p)⁻¹ = c`), then
`a * x + b = quatPhiConj φ x * c` admits a solution `x : ℍ[ℝ]`. -/
theorem exists_quatPhi_sylvester_sol {φ : ℍ[ℝ]} (hφ : φ ∈ unitQuaternions)
    {a c : ℍ[ℝ]} (hnot : ¬ Quaternion.IsQuatSimilar (φ * a) (φ * c)) (b : ℍ[ℝ]) :
    ∃ x : ℍ[ℝ], a * x + b = quatPhiConj φ x * c := by
  obtain ⟨x, hx⟩ := exists_quat_sylvester_sol hnot (φ * b)
  refine ⟨x, ?_⟩
  have hmul := congrArg (star φ * ·) hx
  rw [mul_add, ← mul_assoc, ← mul_assoc, star_mul_self_of_mem_unitQuaternions hφ, one_mul,
    ← mul_assoc, ← mul_assoc, star_mul_self_of_mem_unitQuaternions hφ, one_mul,
    ← mul_assoc, ← quatPhiConj_def] at hmul
  exact hmul

/-- Equivalent form of repaired Lemma 3.4 stated via $(star\ \phi)$-similarity. -/
theorem exists_quatPhi_sylvester_sol_of_not_quatPhiSimilar_star {φ : ℍ[ℝ]}
    (hφ : φ ∈ unitQuaternions) {a c : ℍ[ℝ]}
    (hnot : ¬ ∃ p : ℍ[ℝ], p ≠ 0 ∧ p * a * (quatPhiConj (star φ) p)⁻¹ = c) (b : ℍ[ℝ]) :
    ∃ x : ℍ[ℝ], a * x + b = quatPhiConj φ x * c :=
  exists_quatPhi_sylvester_sol hφ
    (mt (isQuatSimilar_mul_left_iff_exists_quatPhiSimilar_star hφ a c).mp hnot) b

/-- Specialization of Lemma 3.4 to $\phi \in \mathbb{S} \cup \{\pm 1\}$:
if `φ ∈ pureUnitQuaternions ∨ φ = 1 ∨ φ = -1` and `a` is not $\phi$-similar to `c`, then
`a * x + b = quatPhiConj φ x * c` admits a solution `x : ℍ[ℝ]`. -/
theorem exists_quatPhi_sylvester_sol_of_mem_pure_or_pm_one {φ : ℍ[ℝ]}
    (hφ : φ ∈ pureUnitQuaternions ∨ φ = 1 ∨ φ = -1) {a c : ℍ[ℝ]}
    (hnot : ¬ ∃ p : ℍ[ℝ], p ≠ 0 ∧ p * a * (quatPhiConj φ p)⁻¹ = c) (b : ℍ[ℝ]) :
    ∃ x : ℍ[ℝ], a * x + b = quatPhiConj φ x * c := by
  refine exists_quatPhi_sylvester_sol_of_not_quatPhiSimilar_star
    (mem_unitQuaternions_of_mem_pure_or_pm_one hφ) ?_ b
  simpa only [quatPhiConj_star_eq_of_mem_pure_or_pm_one hφ] using hnot

/-- Counterexample to Lemma 3.4 for $\phi \in \mathbb{S}'$: for
$\phi = \frac{1}{\sqrt{2}}(1 - \mathbf{i}) \in \mathbb{S}'$, $a = 1$, $b = \mathbf{j}$, and
$c = \mathbf{i}$, we have $a \nsim_{\phi} c$ yet $a x + b = \overline{x}^{\phi} c$ has no
solution $x \in \mathbb{H}$. -/
theorem counterexample_lemma_815 :
    ∃ (φ a b c : ℍ[ℝ]),
      φ ∈ nonPureUnitQuaternions ∧
      (¬ ∃ p : ℍ[ℝ], p ≠ 0 ∧ p * a * (quatPhiConj φ p)⁻¹ = c) ∧
      ∀ x : ℍ[ℝ], a * x + b ≠ quatPhiConj φ x * c := by
  let s : ℝ := 1 / Real.sqrt 2
  let φ : ℍ[ℝ] := ⟨s, -s, 0, 0⟩
  let a : ℍ[ℝ] := 1
  let b : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
  let c : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  have hs_pos : 0 < s := by positivity
  have hs_sq : s * s = (2 : ℝ)⁻¹ := by
    dsimp [s]
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hφ : φ ∈ nonPureUnitQuaternions := by
    rw [mem_nonPureUnitQuaternions_iff, Quaternion.normSq_def]
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [φ]
      linarith
    · exact ne_of_gt hs_pos
    · intro h1
      have him := congrArg QuaternionAlgebra.imI h1
      simp [φ] at him
      linarith
    · intro hm1
      have him := congrArg QuaternionAlgebra.imI hm1
      simp [φ] at him
      linarith
  have ha : a ≠ 0 := one_ne_zero
  have hc : c ≠ 0 := by
    intro h0
    have him := congrArg QuaternionAlgebra.imI h0
    simp [c] at him
  refine ⟨φ, a, b, c, hφ, ?_, ?_⟩
  · rw [exists_quatPhiSimilar_iff hφ.1 ha hc]
    rintro ⟨_, hre⟩
    simp [a, c, φ] at hre
    linarith
  · intro x hx
    have hJ := congrArg QuaternionAlgebra.imJ hx
    have hJ' : x.imJ + 1 =
        (s * x.imJ - s * x.imK) * s + (s * x.imK + s * x.imJ) * s := by
      simpa [a, b, c, φ, quatPhiConj_def] using hJ
    have hcalc : (s * x.imJ - s * x.imK) * s + (s * x.imK + s * x.imJ) * s = x.imJ := by
      calc
        (s * x.imJ - s * x.imK) * s + (s * x.imK + s * x.imJ) * s
            = 2 * (s * s) * x.imJ := by ring
        _ = 2 * (2 : ℝ)⁻¹ * x.imJ := by rw [hs_sq]
        _ = x.imJ := by ring
    linarith

end SylvesterEquations

/-! ### Right $\phi$-eigenvalues of upper triangular matrices (Theorem 3.5) -/

section UpperTriangularSpectrum

/-- Right-scaling a right $\phi$-eigenpair `(v, μ)` by `p⁻¹` transforms the right
$\phi$-eigenvalue `μ` to `p * μ * (quatPhiConj φ p)⁻¹` for any `φ ∈ unitQuaternions` and `p ≠ 0`. -/
theorem IsRightPhiEigenpair.smul_right_phi {n : Type*} [Fintype n] {φ : ℍ[ℝ]}
    (hφ : φ ∈ unitQuaternions) {A : Matrix n n ℍ[ℝ]} {v : n → ℍ[ℝ]} {μ p : ℍ[ℝ]}
    (hv : IsRightPhiEigenpair φ A v μ) (hp : p ≠ 0) :
    IsRightPhiEigenpair φ A (fun j ↦ v j * p⁻¹) (p * μ * (quatPhiConj φ p)⁻¹) := by
  rw [isRightPhiEigenpair_iff] at hv ⊢
  obtain ⟨hv0, hAv⟩ := hv
  refine ⟨fun h0 ↦ hv0 (funext fun j ↦ ?_), funext fun i ↦ ?_⟩
  · have hj := congr_fun h0 j
    calc
      v j = (v j * p⁻¹) * p := by rw [mul_assoc, inv_mul_cancel₀ hp, mul_one]
      _ = 0 := by rw [hj, Pi.zero_apply, zero_mul]
  · have hvec : vecPhiConj φ (fun j ↦ v j * p⁻¹) =
        fun j ↦ vecPhiConj φ v j * (quatPhiConj φ p)⁻¹ := by
      funext j
      rw [vecPhiConj_apply, vecPhiConj_apply, inv_quatPhiConj_of_mem_unitQuaternions hφ,
        quatPhiConj_def, quatPhiConj_def]
      calc
        star φ * (v j * p⁻¹) * φ = star φ * v j * (1 * p⁻¹) * φ := by
          simp only [one_mul, mul_assoc]
        _ = star φ * v j * ((φ * star φ) * p⁻¹) * φ := by
          rw [mul_star_self_of_mem_unitQuaternions hφ]
        _ = (star φ * v j * φ) * (star φ * p⁻¹ * φ) := by simp only [mul_assoc]
    have hi := congr_fun hAv i
    simp only [Matrix.mulVec, dotProduct] at hi ⊢
    rw [hvec]
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, hi]
    calc
      (v i * μ) * (quatPhiConj φ p)⁻¹ = v i * (p⁻¹ * p) * μ * (quatPhiConj φ p)⁻¹ := by
        rw [inv_mul_cancel₀ hp, mul_one]
      _ = v i * p⁻¹ * p * μ * (quatPhiConj φ p)⁻¹ := by
        rw [← mul_assoc (v i) p⁻¹ p]

/-- `ℝ`-linear operator $x \mapsto a \overline{x}^{\phi} - x c$ on $\mathbb{H}$ arising in the
upper triangular right $\phi$-eigenvector recursion. -/
private def quatPhiLeftSylvesterLinearMap (φ a c : ℍ[ℝ]) : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] where
  toFun x := a * quatPhiConj φ x - x * c
  map_add' x y := by
    simp only [quatPhiConj_def, mul_add, add_mul]
    abel
  map_smul' r x := by
    simp only [RingHom.id_apply, quatPhiConj_def, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      smul_sub]

/-- Solvability of $a \overline{x}^{\phi} + b = x c$ for all `φ ∈ unitQuaternions` whenever `a`
is not $\phi$-similar to `c`. -/
private theorem exists_quatPhi_left_sylvester_sol {φ : ℍ[ℝ]} (hφ : φ ∈ unitQuaternions)
    {a c : ℍ[ℝ]} (hnot : ¬ ∃ p : ℍ[ℝ], p ≠ 0 ∧ p * a * (quatPhiConj φ p)⁻¹ = c) (b : ℍ[ℝ]) :
    ∃ x : ℍ[ℝ], a * quatPhiConj φ x + b = x * c := by
  have hinj : Function.Injective (quatPhiLeftSylvesterLinearMap φ a c) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    apply hnot
    refine ⟨x⁻¹, inv_ne_zero hx0, ?_⟩
    have hax : a * quatPhiConj φ x = x * c := sub_eq_zero.mp hx
    rw [inv_quatPhiConj_eq_quatPhiConj_inv hφ, inv_inv]
    calc
      x⁻¹ * a * quatPhiConj φ x = x⁻¹ * (a * quatPhiConj φ x) := by rw [mul_assoc]
      _ = x⁻¹ * (x * c) := by rw [hax]
      _ = (x⁻¹ * x) * c := by rw [mul_assoc]
      _ = c := by rw [inv_mul_cancel₀ hx0, one_mul]
  have hsurj : Function.Surjective (quatPhiLeftSylvesterLinearMap φ a c) :=
    LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨x, hx⟩ := hsurj (-b)
  refine ⟨x, ?_⟩
  change a * quatPhiConj φ x - x * c = -b at hx
  calc
    a * quatPhiConj φ x + b = (a * quatPhiConj φ x - x * c) + x * c + b := by abel
    _ = -b + x * c + b := by rw [hx]
    _ = x * c := by abel

/-- Forward direction of Theorem 3.5: for any `φ ∈ unitQuaternions` and upper
triangular `A : Matrix (Fin n) (Fin n) ℍ[ℝ]`, every right $\phi$-eigenvalue of `A` is
$\phi$-similar to a diagonal entry of `A`. -/
theorem mem_rightPhiEigenvalues_imp_exists_quatPhiSimilar_diag {n : ℕ} {φ : ℍ[ℝ]}
    (hφ : φ ∈ unitQuaternions) {A : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hA : ∀ i j : Fin n, j < i → A i j = 0) {lam : ℍ[ℝ]}
    (hlam : lam ∈ rightPhiEigenvalues φ A) :
    ∃ (i : Fin n) (p : ℍ[ℝ]), p ≠ 0 ∧ p * A i i * (quatPhiConj φ p)⁻¹ = lam := by
  classical
  obtain ⟨v, hv0, hv⟩ := hlam
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ v i ≠ 0
  have hS : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hv0
    funext i
    by_contra hvi
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩
    rw [hempty] at hiS
    exact Finset.notMem_empty i hiS
  obtain ⟨i₀, hi₀_eq⟩ : ∃ i₀ : Fin n, S.max' hS = i₀ := ⟨S.max' hS, rfl⟩
  have hi₀_mem : i₀ ∈ S := hi₀_eq ▸ Finset.max'_mem S hS
  have hvi₀ : v i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
  have hv_above : ∀ j : Fin n, i₀ < j → v j = 0 := by
    intro j hj
    by_contra hvj
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hvj⟩
    have hle : j ≤ i₀ := hi₀_eq ▸ Finset.le_max' S j hjS
    exact not_le_of_gt hj hle
  have hrow := congr_fun hv i₀
  simp only [Matrix.mulVec, dotProduct] at hrow
  have hsum : ∑ j : Fin n, A i₀ j * vecPhiConj φ v j = A i₀ i₀ * vecPhiConj φ v i₀ := by
    refine Finset.sum_eq_single i₀ ?_ (fun h ↦ absurd (Finset.mem_univ i₀) h)
    intro j _ hne
    rcases lt_trichotomy j i₀ with hlt | rfl | hgt
    · rw [hA i₀ j hlt, zero_mul]
    · exact absurd rfl hne
    · have hvj0 : vecPhiConj φ v j = 0 := by
        rw [vecPhiConj_apply, hv_above j hgt, quatPhiConj_def, mul_zero, zero_mul]
      rw [hvj0, mul_zero]
  rw [hsum, vecPhiConj_apply] at hrow
  refine ⟨i₀, (v i₀)⁻¹, inv_ne_zero hvi₀, ?_⟩
  rw [inv_quatPhiConj_eq_quatPhiConj_inv hφ, inv_inv]
  calc
    (v i₀)⁻¹ * A i₀ i₀ * quatPhiConj φ (v i₀)
        = (v i₀)⁻¹ * (A i₀ i₀ * quatPhiConj φ (v i₀)) := by rw [mul_assoc]
    _ = (v i₀)⁻¹ * (v i₀ * lam) := by rw [hrow]
    _ = ((v i₀)⁻¹ * v i₀) * lam := by rw [mul_assoc]
    _ = lam := by rw [inv_mul_cancel₀ hvi₀, one_mul]

/-- Every diagonal entry of an upper triangular quaternionic matrix `A` is a right
$\phi$-eigenvalue of `A` for any `φ ∈ unitQuaternions`. -/
theorem diag_mem_rightPhiEigenvalues_of_upperTriangular {n : ℕ} {φ : ℍ[ℝ]}
    (hφ : φ ∈ unitQuaternions) {A : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hA : ∀ i j : Fin n, j < i → A i j = 0) (i₀ : Fin n) :
    A i₀ i₀ ∈ rightPhiEigenvalues φ A := by
  obtain ⟨k, hk⟩ := i₀
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hsim : ∃ (r : Fin n) (p : ℍ[ℝ]),
        r < ⟨k, hk⟩ ∧ p ≠ 0 ∧ p * A r r * (quatPhiConj φ p)⁻¹ = A ⟨k, hk⟩ ⟨k, hk⟩
    · obtain ⟨r, p, hr, hp, hp_eq⟩ := hsim
      obtain ⟨w, hw⟩ := ih r.1 hr r.2
      have hw' := hw.smul_right_phi hφ hp
      rw [hp_eq] at hw'
      exact ⟨_, hw'⟩
    · push Not at hsim
      have hstep : ∀ (r₀ : Fin n) (w : Fin n → ℍ[ℝ]),
          r₀ < ⟨k, hk⟩ →
          w ⟨k, hk⟩ = 1 →
          (∀ j : Fin n, (⟨k, hk⟩ : Fin n) < j → w j = 0) →
          (∀ r : Fin n, r₀ < r → r < ⟨k, hk⟩ →
            (A *ᵥ vecPhiConj φ w) r = w r * A ⟨k, hk⟩ ⟨k, hk⟩) →
          ∃ w' : Fin n → ℍ[ℝ],
            w' ⟨k, hk⟩ = 1 ∧
            (∀ j : Fin n, (⟨k, hk⟩ : Fin n) < j → w' j = 0) ∧
            (∀ r : Fin n, r₀ ≤ r → r < ⟨k, hk⟩ →
              (A *ᵥ vecPhiConj φ w') r = w' r * A ⟨k, hk⟩ ⟨k, hk⟩) := by
        intro r₀ w hr₀_lt hw_idx hw_above hw_below
        obtain ⟨x, hx⟩ := exists_quatPhi_left_sylvester_sol hφ
          (fun ⟨p, hp, hpeq⟩ ↦ hsim r₀ p hr₀_lt hp hpeq)
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ r₀ < j), A r₀ j * vecPhiConj φ w j)
        refine ⟨Function.update w r₀ x, ?_, ?_, ?_⟩
        · simp [Function.update_of_ne (ne_of_gt hr₀_lt), hw_idx]
        · intro j hj
          simp [Function.update_of_ne (ne_of_gt (lt_trans hr₀_lt hj)), hw_above j hj]
        · intro r hr_ge hr_lt
          rcases eq_or_lt_of_le hr_ge with rfl | hrgt
          · simp only [Matrix.mulVec, dotProduct]
            have hsplit :
                ∑ j : Fin n, A r₀ j * vecPhiConj φ (Function.update w r₀ x) j =
                  A r₀ r₀ * vecPhiConj φ (Function.update w r₀ x) r₀ +
                    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ r₀ < j),
                      A r₀ j * vecPhiConj φ (Function.update w r₀ x) j := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ r₀ < j),
                add_comm]
              congr 1
              refine Finset.sum_eq_single r₀ ?_ ?_
              · intro j hj hne
                have hjlt : j < r₀ := lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hj).2) hne
                rw [hA r₀ j hjlt, zero_mul]
              · intro hnotmem
                exfalso
                exact hnotmem (Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, lt_irrefl r₀⟩)
            have htail_eq :
                ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ r₀ < j),
                  A r₀ j * vecPhiConj φ (Function.update w r₀ x) j =
                ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ r₀ < j),
                  A r₀ j * vecPhiConj φ w j := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hjgt : r₀ < j := (Finset.mem_filter.mp hj).2
              simp [Function.update_of_ne (ne_of_gt hjgt)]
            rw [hsplit, htail_eq, vecPhiConj_apply, Function.update_self]
            exact hx
          · have hrow_eq : (A *ᵥ vecPhiConj φ (Function.update w r₀ x)) r =
                (A *ᵥ vecPhiConj φ w) r := by
              simp only [Matrix.mulVec, dotProduct]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rcases lt_or_ge j r with hjlt | hjge
              · rw [hA r j hjlt, zero_mul, zero_mul]
              · have hj_ne_r₀ : j ≠ r₀ := ne_of_gt (lt_of_lt_of_le hrgt hjge)
                simp [Function.update_of_ne hj_ne_r₀]
            rw [hrow_eq, hw_below r hrgt hr_lt]
            simp [Function.update_of_ne (ne_of_gt hrgt)]
      have hbuild : ∀ d ≤ k, ∃ w : Fin n → ℍ[ℝ],
          w ⟨k, hk⟩ = 1 ∧
          (∀ j : Fin n, (⟨k, hk⟩ : Fin n) < j → w j = 0) ∧
          (∀ r : Fin n, k - d ≤ r.1 → r < ⟨k, hk⟩ →
            (A *ᵥ vecPhiConj φ w) r = w r * A ⟨k, hk⟩ ⟨k, hk⟩) := by
        intro d hd
        induction d with
        | zero =>
          refine ⟨Pi.single (⟨k, hk⟩ : Fin n) (1 : ℍ[ℝ]), Pi.single_eq_same _ _, ?_, ?_⟩
          · intro j hj
            exact Pi.single_eq_of_ne (ne_of_gt hj) 1
          · intro r hr1 hr2
            have hrk : r.1 < k := hr2
            omega
        | succ d ihd =>
          obtain ⟨w, hw_idx, hw_above, hw_below⟩ := ihd (Nat.le_of_succ_le hd)
          have hr₀_lt : (⟨k - (d + 1), by omega⟩ : Fin n) < ⟨k, hk⟩ := by
            change k - (d + 1) < k
            omega
          obtain ⟨w', hw'_idx, hw'_above, hw'_below⟩ :=
            hstep ⟨k - (d + 1), by omega⟩ w hr₀_lt hw_idx hw_above (fun r hr_gt hr_lt ↦
              hw_below r (by change k - (d + 1) < r.1 at hr_gt; omega) hr_lt)
          exact ⟨w', hw'_idx, hw'_above, fun r hr_ge hr_lt ↦
            hw'_below r (Fin.le_def.mpr hr_ge) hr_lt⟩
      obtain ⟨w, hw_idx, hw_above, hw_below⟩ := hbuild k (le_refl k)
      refine ⟨w, ?_, ?_⟩
      · intro h0
        have := congr_fun h0 ⟨k, hk⟩
        rw [hw_idx] at this
        exact one_ne_zero this
      · funext r
        rcases lt_trichotomy r (⟨k, hk⟩ : Fin n) with hlt | rfl | hgt
        · exact hw_below r (by simp) hlt
        · simp only [Matrix.mulVec, dotProduct]
          have hsum : ∑ j : Fin n, A ⟨k, hk⟩ j * vecPhiConj φ w j =
              A ⟨k, hk⟩ ⟨k, hk⟩ * vecPhiConj φ w ⟨k, hk⟩ := by
            refine Finset.sum_eq_single (⟨k, hk⟩ : Fin n) ?_
              (fun h ↦ absurd (Finset.mem_univ _) h)
            intro j _ hne
            rcases lt_trichotomy j (⟨k, hk⟩ : Fin n) with hjlt | rfl | hjgt
            · rw [hA ⟨k, hk⟩ j hjlt, zero_mul]
            · exact absurd rfl hne
            · have hwj0 : vecPhiConj φ w j = 0 := by
                rw [vecPhiConj_apply, hw_above j hjgt, quatPhiConj_def, mul_zero, zero_mul]
              rw [hwj0, mul_zero]
          have hone : quatPhiConj φ (1 : ℍ[ℝ]) = 1 := quatPhiConj_coe hφ 1
          rw [hsum, vecPhiConj_apply, hw_idx, hone, mul_one, one_mul]
        · simp only [Matrix.mulVec, dotProduct, hw_above r hgt, zero_mul]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rcases lt_or_ge j r with hjlt | hjge
          · rw [hA r j hjlt, zero_mul]
          · have hwj0 : vecPhiConj φ w j = 0 := by
              rw [vecPhiConj_apply, hw_above j (lt_of_lt_of_le hgt hjge), quatPhiConj_def,
                mul_zero, zero_mul]
            rw [hwj0, mul_zero]

/-- Theorem 3.5: for any `φ ∈ unitQuaternions` and any upper triangular
`A : Matrix (Fin n) (Fin n) ℍ[ℝ]`, a quaternion `lam` is a right $\phi$-eigenvalue of `A` if and
only if `lam` is $\phi$-similar to some diagonal entry `A i i`. -/
theorem mem_rightPhiEigenvalues_iff_of_upperTriangular {n : ℕ} {φ : ℍ[ℝ]}
    (hφ : φ ∈ unitQuaternions) {A : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hA : ∀ i j : Fin n, j < i → A i j = 0) (lam : ℍ[ℝ]) :
    lam ∈ rightPhiEigenvalues φ A ↔
      ∃ (i : Fin n) (p : ℍ[ℝ]), p ≠ 0 ∧ p * A i i * (quatPhiConj φ p)⁻¹ = lam := by
  constructor
  · exact mem_rightPhiEigenvalues_imp_exists_quatPhiSimilar_diag hφ hA
  · rintro ⟨i, p, hp, rfl⟩
    obtain ⟨w, hw⟩ := diag_mem_rightPhiEigenvalues_of_upperTriangular hφ hA i
    exact ⟨_, hw.smul_right_phi hφ hp⟩

/-- Specialization of Theorem 3.5 to $\phi \in \mathbb{S} \cup \{\pm 1\}$. -/
theorem mem_rightPhiEigenvalues_iff_of_upperTriangular_of_mem_pure_or_pm_one {n : ℕ} {φ : ℍ[ℝ]}
    (hφ : φ ∈ pureUnitQuaternions ∨ φ = 1 ∨ φ = -1) {A : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hA : ∀ i j : Fin n, j < i → A i j = 0) (lam : ℍ[ℝ]) :
    lam ∈ rightPhiEigenvalues φ A ↔
      ∃ (i : Fin n) (p : ℍ[ℝ]), p ≠ 0 ∧ p * A i i * (quatPhiConj φ p)⁻¹ = lam :=
  mem_rightPhiEigenvalues_iff_of_upperTriangular
    (mem_unitQuaternions_of_mem_pure_or_pm_one hφ) hA lam

/-- Lower-triangular counterpart of Theorem 3.5: for any
`φ ∈ unitQuaternions` and any lower triangular `A : Matrix (Fin n) (Fin n) ℍ[ℝ]`, a quaternion
`lam` is a right $\phi$-eigenvalue of `A` if and only if `lam` is $\phi$-similar to some
diagonal entry `A i i`. -/
theorem mem_rightPhiEigenvalues_iff_of_lowerTriangular {n : ℕ} {φ : ℍ[ℝ]}
    (hφ : φ ∈ unitQuaternions) {A : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hA : ∀ i j : Fin n, i < j → A i j = 0) (lam : ℍ[ℝ]) :
    lam ∈ rightPhiEigenvalues φ A ↔
      ∃ (i : Fin n) (p : ℍ[ℝ]), p ≠ 0 ∧ p * A i i * (quatPhiConj φ p)⁻¹ = lam := by
  let rev : Fin n ≃ Fin n := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  let A' : Matrix (Fin n) (Fin n) ℍ[ℝ] := Matrix.of fun i j ↦ A (rev i) (rev j)
  have hA' : ∀ i j : Fin n, j < i → A' i j = 0 := fun i j hji ↦
    hA (rev i) (rev j) (Fin.rev_lt_rev.mpr hji)
  have hspec : lam ∈ rightPhiEigenvalues φ A ↔ lam ∈ rightPhiEigenvalues φ A' := by
    have hmul : ∀ (v : Fin n → ℍ[ℝ]) (i : Fin n),
        (A' *ᵥ vecPhiConj φ (v ∘ rev)) i = (A *ᵥ vecPhiConj φ v) (rev i) := fun v i ↦ by
      simp only [Matrix.mulVec, dotProduct, A', Matrix.of_apply, Function.comp_apply,
        vecPhiConj_apply]
      exact Equiv.sum_comp rev fun k ↦ A (rev i) k * quatPhiConj φ (v k)
    constructor
    · rintro ⟨v, hv0, hv⟩
      refine ⟨v ∘ rev, fun h0 ↦ hv0 (funext fun k ↦ ?_), funext fun i ↦ ?_⟩
      · have hk := congr_fun h0 (rev k)
        simpa [rev, Fin.rev_rev] using hk
      · rw [hmul v i, congr_fun hv (rev i)]
        rfl
    · rintro ⟨w, hw0, hw⟩
      refine ⟨w ∘ rev, fun h0 ↦ hw0 (funext fun k ↦ ?_), funext fun i ↦ ?_⟩
      · have hk := congr_fun h0 (rev k)
        simpa [rev, Fin.rev_rev] using hk
      · have hi := congr_fun hw (rev i)
        have hcomp : (w ∘ rev) ∘ rev = w := funext fun k ↦ by simp [rev, Fin.rev_rev]
        have hmul' := hmul (w ∘ rev) (rev i)
        rw [hcomp] at hmul'
        simpa [rev, Fin.rev_rev] using hmul'.symm.trans hi
  rw [hspec, mem_rightPhiEigenvalues_iff_of_upperTriangular hφ hA']
  constructor
  · rintro ⟨i, p, hp, hpeq⟩
    exact ⟨rev i, p, hp, hpeq⟩
  · rintro ⟨i, p, hp, hpeq⟩
    refine ⟨rev i, p, hp, ?_⟩
    simpa [A', rev, Fin.rev_rev] using hpeq

end UpperTriangularSpectrum

/-! ### Commutant, $\mathbb{C}_{I_\phi}$, and $\phi$-Hermitian diagonalization for
$\phi \in \mathbb{S}'$ -/

section CentralizerAndNonPureSpectral

/-- The commutant $\{\psi\}' = \{q \in \mathbb{H} \mid q \psi = \psi q\}$ of
$\psi \in \mathbb{H}$. -/
@[nolint defsWithUnderscore]
def quatCommutant (ψ : ℍ[ℝ]) : Set ℍ[ℝ] :=
  {q : ℍ[ℝ] | q * ψ = ψ * q}

/-- Defining formula for `quatCommutant`. -/
theorem quatCommutant_def (ψ : ℍ[ℝ]) :
    quatCommutant ψ = {q : ℍ[ℝ] | q * ψ = ψ * q} := by rfl

@[simp, grind =]
theorem mem_quatCommutant_iff (ψ q : ℍ[ℝ]) :
    q ∈ quatCommutant ψ ↔ q * ψ = ψ * q := Iff.rfl

/-- The imaginary unit $I_\psi = \|\mathrm{Im}(\psi)\|^{-1} \mathrm{Im}(\psi)$ of a quaternion
$\psi \in \mathbb{H}$. -/
@[nolint defsWithUnderscore]
noncomputable def imagUnit (ψ : ℍ[ℝ]) : ℍ[ℝ] :=
  (‖ψ.im‖⁻¹ : ℝ) • ψ.im

/-- Defining formula for `imagUnit`. -/
theorem imagUnit_def (ψ : ℍ[ℝ]) :
    imagUnit ψ = (‖ψ.im‖⁻¹ : ℝ) • ψ.im := by rfl

/-- The complex subalgebra $\mathbb{C}_{I_\psi} = \{a + b I_\psi \mid a, b \in \mathbb{R}\}$
generated by $I_\psi$. -/
@[nolint defsWithUnderscore]
def subalgebraC_Iphi (ψ : ℍ[ℝ]) : Set ℍ[ℝ] :=
  {q : ℍ[ℝ] | ∃ a b : ℝ, q = (a : ℍ[ℝ]) + (b : ℍ[ℝ]) * imagUnit ψ}

/-- Defining formula for `subalgebraC_Iphi`. -/
theorem subalgebraC_Iphi_def (ψ : ℍ[ℝ]) :
    subalgebraC_Iphi ψ = {q : ℍ[ℝ] | ∃ a b : ℝ, q = (a : ℍ[ℝ]) + (b : ℍ[ℝ]) * imagUnit ψ} := by rfl

@[simp, grind =]
theorem mem_subalgebraC_Iphi_iff (ψ q : ℍ[ℝ]) :
    q ∈ subalgebraC_Iphi ψ ↔ ∃ a b : ℝ, q = (a : ℍ[ℝ]) + (b : ℍ[ℝ]) * imagUnit ψ := Iff.rfl

/-- Helper: if `ψ ∉ Set.range (algebraMap ℝ ℍ[ℝ])`, then `ψ.im ≠ 0`. -/
private theorem im_ne_zero_of_notMem_range_algebraMap {ψ : ℍ[ℝ]}
    (hψ : ψ ∉ Set.range (algebraMap ℝ ℍ[ℝ])) : ψ.im ≠ 0 := by
  intro him
  apply hψ
  refine ⟨ψ.re, ?_⟩
  rw [← Quaternion.re_add_im ψ, him, add_zero]
  rfl

/-- Helper: if `ψ ∉ Set.range (algebraMap ℝ ℍ[ℝ])`, then `imagUnit ψ ∈ pureUnitQuaternions`. -/
private theorem imagUnit_mem_pureUnitQuaternions {ψ : ℍ[ℝ]}
    (hψ : ψ ∉ Set.range (algebraMap ℝ ℍ[ℝ])) :
    imagUnit ψ ∈ pureUnitQuaternions := by
  have him0 : ψ.im ≠ 0 := im_ne_zero_of_notMem_range_algebraMap hψ
  have hnorm0 : ‖ψ.im‖ ≠ 0 := norm_ne_zero_iff.mpr him0
  rw [mem_pureUnitQuaternions_iff, imagUnit_def]
  refine ⟨?_, by simp⟩
  rw [Quaternion.normSq_smul, Quaternion.normSq_eq_norm_mul_self]
  have hmul : ‖ψ.im‖⁻¹ * ‖ψ.im‖ = 1 := inv_mul_cancel₀ hnorm0
  calc
    ‖ψ.im‖⁻¹ ^ 2 * (‖ψ.im‖ * ‖ψ.im‖) = (‖ψ.im‖⁻¹ * ‖ψ.im‖) ^ 2 := by ring
    _ = 1 := by rw [hmul, one_pow]

/-- Helper: if `ψ ∉ Set.range (algebraMap ℝ ℍ[ℝ])`, then
`ψ = (ψ.re : ℍ[ℝ]) + (‖ψ.im‖ : ℍ[ℝ]) * imagUnit ψ`. -/
private theorem eq_re_add_norm_im_mul_imagUnit {ψ : ℍ[ℝ]}
    (hψ : ψ ∉ Set.range (algebraMap ℝ ℍ[ℝ])) :
    ψ = (ψ.re : ℍ[ℝ]) + (‖ψ.im‖ : ℍ[ℝ]) * imagUnit ψ := by
  have him0 : ψ.im ≠ 0 := im_ne_zero_of_notMem_range_algebraMap hψ
  have hnorm0 : ‖ψ.im‖ ≠ 0 := norm_ne_zero_iff.mpr him0
  ext <;> simp [imagUnit_def] <;> field_simp [hnorm0]

/-- Lemma 3.11: if `ψ ∉ Set.range (algebraMap ℝ ℍ[ℝ])` and `ψ * ν = ν * ψ`, then
`ν ∈ subalgebraC_Iphi ψ`. -/
theorem mem_subalgebraC_Iphi_of_commute {ψ ν : ℍ[ℝ]}
    (hψ : ψ ∉ Set.range (algebraMap ℝ ℍ[ℝ])) (hcomm : ψ * ν = ν * ψ) :
    ν ∈ subalgebraC_Iphi ψ := by
  have him0 : ψ.im ≠ 0 := im_ne_zero_of_notMem_range_algebraMap hψ
  have hnorm0 : ‖ψ.im‖ ≠ 0 := norm_ne_zero_iff.mpr him0
  have hI_pure : imagUnit ψ ∈ pureUnitQuaternions := imagUnit_mem_pureUnitQuaternions hψ
  have hψ_decomp := eq_re_add_norm_im_mul_imagUnit hψ
  have hI_comm : imagUnit ψ * ν = ν * imagUnit ψ := by
    have h1 := hcomm
    rw [hψ_decomp, add_mul, mul_add] at h1
    have hre_comm : (ψ.re : ℍ[ℝ]) * ν = ν * (ψ.re : ℍ[ℝ]) := by
      ext <;> simp <;> ring
    have hnorm_comm : (‖ψ.im‖ : ℍ[ℝ]) * ν = ν * (‖ψ.im‖ : ℍ[ℝ]) := by
      ext <;> simp <;> ring
    rw [hre_comm] at h1
    have h2 := add_left_cancel h1
    rw [← mul_assoc, ← hnorm_comm, mul_assoc (‖ψ.im‖ : ℍ[ℝ]) ν, mul_assoc] at h2
    have hcoe0 : (‖ψ.im‖ : ℍ[ℝ]) ≠ 0 := fun h0 ↦ hnorm0 (Quaternion.coe_inj.mp h0)
    exact mul_left_cancel₀ hcoe0 h2
  have hI_re : (imagUnit ψ).re = 0 := hI_pure.2
  have hI_ns : Quaternion.normSq (imagUnit ψ) = 1 := hI_pure.1
  rw [Quaternion.normSq_def'] at hI_ns
  simp only [hI_re, zero_pow two_ne_zero, zero_add] at hI_ns
  have hI1 : (imagUnit ψ * ν).imI = (ν * imagUnit ψ).imI :=
    congrArg QuaternionAlgebra.imI hI_comm
  have hI2 : (imagUnit ψ * ν).imJ = (ν * imagUnit ψ).imJ :=
    congrArg QuaternionAlgebra.imJ hI_comm
  have hI3 : (imagUnit ψ * ν).imK = (ν * imagUnit ψ).imK :=
    congrArg QuaternionAlgebra.imK hI_comm
  have hI1' :
      (imagUnit ψ).imI * ν.re + (imagUnit ψ).imJ * ν.imK - (imagUnit ψ).imK * ν.imJ =
        ν.re * (imagUnit ψ).imI + ν.imJ * (imagUnit ψ).imK - ν.imK * (imagUnit ψ).imJ := by
    simpa [hI_re] using hI1
  have hI2' :
      -((imagUnit ψ).imI * ν.imK) + (imagUnit ψ).imJ * ν.re + (imagUnit ψ).imK * ν.imI =
        ν.re * (imagUnit ψ).imJ - ν.imI * (imagUnit ψ).imK + ν.imK * (imagUnit ψ).imI := by
    simpa [hI_re] using hI2
  have hI3' :
      (imagUnit ψ).imI * ν.imJ - (imagUnit ψ).imJ * ν.imI + (imagUnit ψ).imK * ν.re =
        ν.re * (imagUnit ψ).imK + ν.imI * (imagUnit ψ).imJ - ν.imJ * (imagUnit ψ).imI := by
    simpa [hI_re] using hI3
  refine ⟨ν.re, (imagUnit ψ).imI * ν.imI + (imagUnit ψ).imJ * ν.imJ +
    (imagUnit ψ).imK * ν.imK, ?_⟩
  ext <;> simp [hI_re]
  · linear_combination -ν.imI * hI_ns - (1 / 2 : ℝ) * (imagUnit ψ).imJ * hI3' +
      (1 / 2 : ℝ) * (imagUnit ψ).imK * hI2'
  · linear_combination -ν.imJ * hI_ns - (1 / 2 : ℝ) * (imagUnit ψ).imK * hI1' +
      (1 / 2 : ℝ) * (imagUnit ψ).imI * hI3'
  · linear_combination -ν.imK * hI_ns - (1 / 2 : ℝ) * (imagUnit ψ).imI * hI2' +
      (1 / 2 : ℝ) * (imagUnit ψ).imJ * hI1'

/-- Helper: every element of `subalgebraC_Iphi ψ` commutes with `ψ` when
`ψ ∉ Set.range (algebraMap ℝ ℍ[ℝ])`. -/
private theorem commute_of_mem_subalgebraC_Iphi {ψ ν : ℍ[ℝ]}
    (hψ : ψ ∉ Set.range (algebraMap ℝ ℍ[ℝ])) (hν : ν ∈ subalgebraC_Iphi ψ) :
    ν * ψ = ψ * ν := by
  obtain ⟨a, b, rfl⟩ := hν
  have hdecomp : ψ = (ψ.re : ℍ[ℝ]) + (‖ψ.im‖ : ℍ[ℝ]) * imagUnit ψ :=
    eq_re_add_norm_im_mul_imagUnit hψ
  have hcoe_comm : ∀ (r : ℝ) (q : ℍ[ℝ]), (r : ℍ[ℝ]) * q = q * (r : ℍ[ℝ]) := fun r q ↦ by
    ext <;> simp <;> ring
  set I := imagUnit ψ
  have h1 : (a : ℍ[ℝ]) * (ψ.re : ℍ[ℝ]) = (ψ.re : ℍ[ℝ]) * (a : ℍ[ℝ]) :=
    hcoe_comm a (ψ.re : ℍ[ℝ])
  have h2 : (a : ℍ[ℝ]) * ((‖ψ.im‖ : ℍ[ℝ]) * I) = ((‖ψ.im‖ : ℍ[ℝ]) * I) * (a : ℍ[ℝ]) :=
    hcoe_comm a _
  have h3 : ((b : ℍ[ℝ]) * I) * (ψ.re : ℍ[ℝ]) = (ψ.re : ℍ[ℝ]) * ((b : ℍ[ℝ]) * I) :=
    (hcoe_comm ψ.re _).symm
  have h4 : ((b : ℍ[ℝ]) * I) * ((‖ψ.im‖ : ℍ[ℝ]) * I) =
      ((‖ψ.im‖ : ℍ[ℝ]) * I) * ((b : ℍ[ℝ]) * I) := by
    calc
      ((b : ℍ[ℝ]) * I) * ((‖ψ.im‖ : ℍ[ℝ]) * I)
          = (b : ℍ[ℝ]) * (I * (‖ψ.im‖ : ℍ[ℝ])) * I := by simp only [mul_assoc]
      _ = (b : ℍ[ℝ]) * ((‖ψ.im‖ : ℍ[ℝ]) * I) * I := by rw [← hcoe_comm ‖ψ.im‖ I]
      _ = ((b : ℍ[ℝ]) * (‖ψ.im‖ : ℍ[ℝ])) * (I * I) := by simp only [mul_assoc]
      _ = ((‖ψ.im‖ : ℍ[ℝ]) * (b : ℍ[ℝ])) * (I * I) := by
            rw [hcoe_comm b (‖ψ.im‖ : ℍ[ℝ])]
      _ = (‖ψ.im‖ : ℍ[ℝ]) * ((b : ℍ[ℝ]) * I) * I := by simp only [mul_assoc]
      _ = (‖ψ.im‖ : ℍ[ℝ]) * (I * (b : ℍ[ℝ])) * I := by rw [← hcoe_comm b I]
      _ = ((‖ψ.im‖ : ℍ[ℝ]) * I) * ((b : ℍ[ℝ]) * I) := by simp only [mul_assoc]
  conv_lhs => rw [hdecomp]
  conv_rhs => rw [hdecomp]
  calc
    ((a : ℍ[ℝ]) + (b : ℍ[ℝ]) * I) * ((ψ.re : ℍ[ℝ]) + (‖ψ.im‖ : ℍ[ℝ]) * I)
        = (a : ℍ[ℝ]) * (ψ.re : ℍ[ℝ]) + (a : ℍ[ℝ]) * ((‖ψ.im‖ : ℍ[ℝ]) * I) +
            ((b : ℍ[ℝ]) * I) * (ψ.re : ℍ[ℝ]) + ((b : ℍ[ℝ]) * I) * ((‖ψ.im‖ : ℍ[ℝ]) * I) := by
          noncomm_ring
    _ = (ψ.re : ℍ[ℝ]) * (a : ℍ[ℝ]) + (ψ.re : ℍ[ℝ]) * ((b : ℍ[ℝ]) * I) +
          ((‖ψ.im‖ : ℍ[ℝ]) * I) * (a : ℍ[ℝ]) + ((‖ψ.im‖ : ℍ[ℝ]) * I) * ((b : ℍ[ℝ]) * I) := by
          rw [h1, h2, h3, h4]
          abel
    _ = ((ψ.re : ℍ[ℝ]) + (‖ψ.im‖ : ℍ[ℝ]) * I) * ((a : ℍ[ℝ]) + (b : ℍ[ℝ]) * I) := by
          noncomm_ring

/-- Lemma 3.12: if `ψ.re ≠ 0` and `star ψ * a * ψ = star a`, then
`a ∈ Set.range (algebraMap ℝ ℍ[ℝ])`. -/
theorem mem_range_coe_of_quatPhiConj_eq_star {ψ a : ℍ[ℝ]}
    (hψ : ψ.re ≠ 0) (ha : star ψ * a * ψ = star a) :
    a ∈ Set.range (algebraMap ℝ ℍ[ℝ]) := by
  by_cases ha0 : a = 0
  · subst ha0
    exact ⟨0, map_zero _⟩
  · have hns_a : Quaternion.normSq a ≠ 0 := mt Quaternion.normSq_eq_zero.mp ha0
    have hns_eq := congrArg Quaternion.normSq ha
    simp only [map_mul, Quaternion.normSq_star] at hns_eq
    have hsq1 : Quaternion.normSq ψ ^ 2 = 1 :=
      mul_right_cancel₀ hns_a (by linear_combination hns_eq)
    have hns_nonneg : 0 ≤ Quaternion.normSq ψ := Quaternion.normSq_nonneg
    have hns_ψ : Quaternion.normSq ψ = 1 := by nlinarith
    have hunit : ψ ∈ unitQuaternions := hns_ψ
    have hcomm : a * ψ = ψ * star a := by
      calc
        a * ψ = (ψ * star ψ) * a * ψ := by
          rw [mul_star_self_of_mem_unitQuaternions hunit, one_mul]
        _ = ψ * (star ψ * a * ψ) := by simp only [mul_assoc]
        _ = ψ * star a := by rw [ha]
    have h1 : (a * ψ).imI = (ψ * star a).imI := congrArg QuaternionAlgebra.imI hcomm
    have h2 : (a * ψ).imJ = (ψ * star a).imJ := congrArg QuaternionAlgebra.imJ hcomm
    have h3 : (a * ψ).imK = (ψ * star a).imK := congrArg QuaternionAlgebra.imK hcomm
    simp only [QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
      QuaternionAlgebra.imK_mul] at h1 h2 h3
    have hstar : star a = ⟨a.re, -a.imI, -a.imJ, -a.imK⟩ := by ext <;> simp
    rw [hstar] at h1 h2 h3
    have ha1 : a.imI = 0 := by
      have hprod : 2 * ψ.re * a.imI = 0 := by linarith
      exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero two_ne_zero hψ)
    have ha2 : a.imJ = 0 := by
      have hprod : 2 * ψ.re * a.imJ = 0 := by linarith
      exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero two_ne_zero hψ)
    have ha3 : a.imK = 0 := by
      have hprod : 2 * ψ.re * a.imK = 0 := by linarith
      exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero two_ne_zero hψ)
    refine ⟨a.re, ?_⟩
    ext <;> simp [ha1, ha2, ha3]

/-- Helper: for `φ ∈ nonPureUnitQuaternions`, `φ ^ 2 ∉ Set.range (algebraMap ℝ ℍ[ℝ])`. -/
private theorem sq_notMem_range_algebraMap_of_mem_nonPure {φ : ℍ[ℝ]}
    (hφ : φ ∈ nonPureUnitQuaternions) :
    φ ^ 2 ∉ Set.range (algebraMap ℝ ℍ[ℝ]) := by
  rintro ⟨r, hr⟩
  change (r : ℍ[ℝ]) = φ ^ 2 at hr
  have hns : Quaternion.normSq (φ ^ 2) = 1 := by
    rw [sq, map_mul, hφ.1, mul_one]
  rw [← hr, Quaternion.normSq_coe] at hns
  rcases mul_self_eq_one_iff.mp (by simpa [sq] using hns) with rfl | rfl
  · have hfac : (φ - 1) * (φ + 1) = 0 := by
      calc
        (φ - 1) * (φ + 1) = φ ^ 2 - 1 := by noncomm_ring
        _ = 0 := by rw [← hr]; simp
    rcases mul_eq_zero.mp hfac with h1 | hm1
    · exact hφ.2.2.1 (sub_eq_zero.mp h1)
    · exact hφ.2.2.2 (eq_neg_of_add_eq_zero_left hm1)
  · have hre := congrArg QuaternionAlgebra.re hr
    have hns1 : Quaternion.normSq φ = 1 := hφ.1
    rw [Quaternion.normSq_def', sq] at hns1
    simp [sq] at hre
    have hre0 : φ.re = 0 := by nlinarith
    exact hφ.2.1 hre0

/-- Helper: for `φ ∈ nonPureUnitQuaternions`, `subalgebraC_Iphi (φ ^ 2) ⊆ subalgebraC_Iphi φ`. -/
private theorem subalgebraC_Iphi_sq_subset {φ : ℍ[ℝ]} (hφ : φ ∈ nonPureUnitQuaternions) :
    subalgebraC_Iphi (φ ^ 2) ⊆ subalgebraC_Iphi φ := by
  have him0 : φ.im ≠ 0 :=
    im_ne_zero_of_notMem_range_algebraMap (notMem_range_coe_of_mem_nonPureUnitQuaternions hφ)
  have hnorm0 : ‖φ.im‖ ≠ 0 := norm_ne_zero_iff.mpr him0
  have hsq_im : (φ ^ 2).im = (2 * φ.re) • φ.im := by
    ext <;> simp [sq] <;> ring
  have him_eq : imagUnit (φ ^ 2) = (‖(φ ^ 2).im‖⁻¹ * (2 * φ.re) * ‖φ.im‖) • imagUnit φ := by
    rw [imagUnit_def, imagUnit_def, hsq_im, smul_smul, smul_smul]
    congr 1
    field_simp [hnorm0]
  have him_mul : (((‖(φ ^ 2).im‖⁻¹ * (2 * φ.re) * ‖φ.im‖ : ℝ) : ℍ[ℝ]) * imagUnit φ) =
      imagUnit (φ ^ 2) := by
    ext <;> simp [him_eq, Algebra.smul_def]
  intro q hq
  obtain ⟨a, b, rfl⟩ := hq
  refine ⟨a, b * (‖(φ ^ 2).im‖⁻¹ * (2 * φ.re) * ‖φ.im‖), ?_⟩
  calc
    (a : ℍ[ℝ]) + (b : ℍ[ℝ]) * imagUnit (φ ^ 2)
        = (a : ℍ[ℝ]) + (b : ℍ[ℝ]) *
            (((‖(φ ^ 2).im‖⁻¹ * (2 * φ.re) * ‖φ.im‖ : ℝ) : ℍ[ℝ]) * imagUnit φ) := by
          rw [him_mul]
    _ = (a : ℍ[ℝ]) + ((b * (‖(φ ^ 2).im‖⁻¹ * (2 * φ.re) * ‖φ.im‖) : ℝ) : ℍ[ℝ]) * imagUnit φ := by
          rw [← mul_assoc, ← Quaternion.coe_mul]

/-- Proposition 3.13: if `φ ∈ nonPureUnitQuaternions` and `A : Matrix n n ℍ[ℝ]` is
$\phi$-Hermitian (`IsPhiHermitian φ A`), then every entry `A i j` belongs to
`subalgebraC_Iphi φ`. -/
theorem entries_mem_subalgebraC_Iphi_of_isPhiHermitian {n : Type*} {φ : ℍ[ℝ]}
    (hφ : φ ∈ nonPureUnitQuaternions) {A : Matrix n n ℍ[ℝ]} (hA : IsPhiHermitian φ A)
    (i j : n) :
    A i j ∈ subalgebraC_Iphi φ := by
  have hconj : phiConj φ A = Aᴴ := (isPhiHermitian_iff_phiConj_eq_conjTranspose φ A).mp hA
  have hij : star φ * A i j * φ = star (A j i) := congr_fun₂ hconj i j
  have hji : star φ * A j i * φ = star (A i j) := congr_fun₂ hconj j i
  have hcomm_sq : φ ^ 2 * A i j = A i j * φ ^ 2 := by
    have hstar_ji := congrArg star hji
    simp only [star_mul, star_star] at hstar_ji
    rw [← mul_assoc] at hstar_ji
    have h1 : star φ * (star φ * A i j * φ) * φ = A i j := by
      rw [hij]
      exact hstar_ji
    calc
      φ ^ 2 * A i j = (φ * φ) * (star φ * (star φ * A i j * φ) * φ) := by rw [sq, h1]
      _ = φ * ((φ * star φ) * (star φ * A i j * φ)) * φ := by simp only [mul_assoc]
      _ = φ * (star φ * A i j * φ) * φ := by
          rw [mul_star_self_of_mem_unitQuaternions hφ.1, one_mul]
      _ = (φ * star φ) * A i j * (φ * φ) := by simp only [mul_assoc]
      _ = A i j * φ ^ 2 := by
          rw [mul_star_self_of_mem_unitQuaternions hφ.1, one_mul, sq]
  have hmem_sq : A i j ∈ subalgebraC_Iphi (φ ^ 2) :=
    mem_subalgebraC_Iphi_of_commute (sq_notMem_range_algebraMap_of_mem_nonPure hφ) hcomm_sq
  exact subalgebraC_Iphi_sq_subset hφ hmem_sq

/-- `ℝ`-linear `⋆`-embedding `ℂ → ℍ[ℝ]` sending `z ↦ z.re + z.im * imagUnit φ`. -/
private noncomputable def embedSubalgebraC (φ : ℍ[ℝ]) (z : ℂ) : ℍ[ℝ] :=
  (z.re : ℍ[ℝ]) + (z.im : ℍ[ℝ]) * imagUnit φ

/-- Left inverse `ℍ[ℝ] → ℂ` to `embedSubalgebraC φ` on `subalgebraC_Iphi φ`. -/
private noncomputable def projSubalgebraC (φ : ℍ[ℝ]) (q : ℍ[ℝ]) : ℂ :=
  ⟨q.re, -(q * imagUnit φ).re⟩

private theorem embedSubalgebraC_zero (φ : ℍ[ℝ]) : embedSubalgebraC φ 0 = 0 := by
  simp [embedSubalgebraC]

private theorem embedSubalgebraC_one (φ : ℍ[ℝ]) : embedSubalgebraC φ 1 = 1 := by
  simp [embedSubalgebraC]

private theorem embedSubalgebraC_add (φ : ℍ[ℝ]) (z w : ℂ) :
    embedSubalgebraC φ (z + w) = embedSubalgebraC φ z + embedSubalgebraC φ w := by
  simp only [embedSubalgebraC, Complex.add_re, Complex.add_im]
  ext <;> simp <;> ring

private theorem embedSubalgebraC_mul {φ : ℍ[ℝ]} (hφ : φ ∈ nonPureUnitQuaternions) (z w : ℂ) :
    embedSubalgebraC φ (z * w) = embedSubalgebraC φ z * embedSubalgebraC φ w := by
  have hI_pure : imagUnit φ ∈ pureUnitQuaternions :=
    imagUnit_mem_pureUnitQuaternions (notMem_range_coe_of_mem_nonPureUnitQuaternions hφ)
  have hI_ns : Quaternion.normSq (imagUnit φ) = 1 := hI_pure.1
  rw [Quaternion.normSq_def'] at hI_ns
  simp only [hI_pure.2, zero_pow two_ne_zero, zero_add] at hI_ns
  ext <;> simp [embedSubalgebraC, hI_pure.2]
  · linear_combination z.im * w.im * hI_ns
  · ring
  · ring
  · ring

private theorem embedSubalgebraC_star {φ : ℍ[ℝ]} (hφ : φ ∈ nonPureUnitQuaternions) (z : ℂ) :
    embedSubalgebraC φ (star z) = star (embedSubalgebraC φ z) := by
  have hI_pure : imagUnit φ ∈ pureUnitQuaternions :=
    imagUnit_mem_pureUnitQuaternions (notMem_range_coe_of_mem_nonPureUnitQuaternions hφ)
  have hI_star : star (imagUnit φ) = -imagUnit φ :=
    star_eq_neg_of_mem_pureUnitQuaternions hI_pure
  have hcomm : (z.im : ℍ[ℝ]) * imagUnit φ = imagUnit φ * (z.im : ℍ[ℝ]) := by
    ext <;> simp <;> ring
  simp [embedSubalgebraC, star_mul, hI_star, hcomm]

private theorem embedSubalgebraC_ofReal (φ : ℍ[ℝ]) (r : ℝ) :
    embedSubalgebraC φ (r : ℂ) = (r : ℍ[ℝ]) := by
  simp [embedSubalgebraC]

private theorem embedSubalgebraC_mem (φ : ℍ[ℝ]) (z : ℂ) :
    embedSubalgebraC φ z ∈ subalgebraC_Iphi φ :=
  ⟨z.re, z.im, rfl⟩

private theorem projSubalgebraC_embedSubalgebraC {φ : ℍ[ℝ]}
    (hφ : φ ∈ nonPureUnitQuaternions) (z : ℂ) :
    projSubalgebraC φ (embedSubalgebraC φ z) = z := by
  have hI_pure : imagUnit φ ∈ pureUnitQuaternions :=
    imagUnit_mem_pureUnitQuaternions (notMem_range_coe_of_mem_nonPureUnitQuaternions hφ)
  have hI_sq : imagUnit φ * imagUnit φ = -1 := by
    simpa [sq] using sq_eq_neg_one_of_mem_pureUnitQuaternions hI_pure
  apply Complex.ext
  · simp [projSubalgebraC, embedSubalgebraC, hI_pure.2]
  · simp only [projSubalgebraC, embedSubalgebraC, add_mul, mul_assoc, hI_sq]
    simp [hI_pure.2]

private theorem embedSubalgebraC_projSubalgebraC {φ : ℍ[ℝ]}
    (hφ : φ ∈ nonPureUnitQuaternions) {q : ℍ[ℝ]} (hq : q ∈ subalgebraC_Iphi φ) :
    embedSubalgebraC φ (projSubalgebraC φ q) = q := by
  obtain ⟨a, b, rfl⟩ := hq
  have h := projSubalgebraC_embedSubalgebraC hφ ⟨a, b⟩
  simpa [embedSubalgebraC] using congrArg (embedSubalgebraC φ) h

/-- Theorem 3.14: if `φ ∈ nonPureUnitQuaternions` and `A : Matrix (Fin n) (Fin n) ℍ[ℝ]`
is $\phi$-Hermitian (`IsPhiHermitian φ A`), then `A` is Hermitian (`A.IsHermitian`) and there
exist a unitary matrix `U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])` with entries in
`subalgebraC_Iphi φ` and a real vector `d : Fin n → ℝ` such that
`Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ])) = U * A * phiConjTranspose φ U`. -/
theorem isHermitian_and_exists_unitary_diag_of_isPhiHermitian {n : ℕ} {φ : ℍ[ℝ]}
    (hφ : φ ∈ nonPureUnitQuaternions) {A : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hA : IsPhiHermitian φ A) :
    A.IsHermitian ∧
      ∃ (U : Matrix (Fin n) (Fin n) ℍ[ℝ]) (d : Fin n → ℝ),
        U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) ∧
        (∀ i j, U i j ∈ subalgebraC_Iphi φ) ∧
        Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ])) = U * A * phiConjTranspose φ U := by
  have hφ_not_real : φ ∉ Set.range (algebraMap ℝ ℍ[ℝ]) :=
    notMem_range_coe_of_mem_nonPureUnitQuaternions hφ
  have hA_mem : ∀ i j, A i j ∈ subalgebraC_Iphi φ :=
    entries_mem_subalgebraC_Iphi_of_isPhiHermitian hφ hA
  have hA_conj : phiConj φ A = A := by
    refine Matrix.ext fun i j ↦ ?_
    have hcomm_A := commute_of_mem_subalgebraC_Iphi hφ_not_real (hA_mem i j)
    calc
      phiConj φ A i j = star φ * (A i j * φ) := by rw [phiConj_apply, mul_assoc]
      _ = star φ * (φ * A i j) := by rw [hcomm_A]
      _ = (star φ * φ) * A i j := by rw [← mul_assoc]
      _ = A i j := by rw [star_mul_self_of_mem_unitQuaternions hφ.1, one_mul]
  have hA_herm : A.IsHermitian := by
    have h1 : phiConj φ A = Aᴴ := (isPhiHermitian_iff_phiConj_eq_conjTranspose φ A).mp hA
    rw [hA_conj] at h1
    exact h1.symm
  let A_C : Matrix (Fin n) (Fin n) ℂ := A.map (projSubalgebraC φ)
  have hAC_map : A_C.map (embedSubalgebraC φ) = A := by
    refine Matrix.ext fun i j ↦ ?_
    exact embedSubalgebraC_projSubalgebraC hφ (hA_mem i j)
  have hAC_herm : A_C.IsHermitian := by
    refine Matrix.ext fun i j ↦ ?_
    have hinj : Function.Injective (embedSubalgebraC φ) :=
      Function.LeftInverse.injective (projSubalgebraC_embedSubalgebraC hφ)
    apply hinj
    have hij := congr_fun₂ hA_herm i j
    simp only [Matrix.conjTranspose_apply] at hij ⊢
    change embedSubalgebraC φ (star (projSubalgebraC φ (A j i))) =
      embedSubalgebraC φ (projSubalgebraC φ (A i j))
    rw [embedSubalgebraC_star hφ, embedSubalgebraC_projSubalgebraC hφ (hA_mem j i), hij,
      embedSubalgebraC_projSubalgebraC hφ (hA_mem i j)]
  let W_C : Matrix (Fin n) (Fin n) ℂ := (hAC_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  have hWC_unit : W_C ∈ unitary (Matrix (Fin n) (Fin n) ℂ) := hAC_herm.eigenvectorUnitary.prop
  have hWC_mul_left : W_Cᴴ * W_C = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp hWC_unit).1
  have hWC_mul_right : W_C * W_Cᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp hWC_unit).2
  let d : Fin n → ℝ := hAC_herm.eigenvalues
  have hspec : A_C = W_C * Matrix.diagonal (fun i ↦ (d i : ℂ)) * W_Cᴴ := by
    simpa [W_C, d, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hAC_herm.spectral_theorem
  let U_C : Matrix (Fin n) (Fin n) ℂ := W_Cᴴ
  have hdiag_C : Matrix.diagonal (fun i ↦ (d i : ℂ)) = U_C * A_C * U_Cᴴ := by
    simp only [U_C, Matrix.conjTranspose_conjTranspose]
    calc
      Matrix.diagonal (fun i ↦ (d i : ℂ))
          = 1 * Matrix.diagonal (fun i ↦ (d i : ℂ)) * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (W_Cᴴ * W_C) * Matrix.diagonal (fun i ↦ (d i : ℂ)) * (W_Cᴴ * W_C) := by
          rw [hWC_mul_left]
      _ = W_Cᴴ * (W_C * Matrix.diagonal (fun i ↦ (d i : ℂ)) * W_Cᴴ) * W_C := by
          simp only [Matrix.mul_assoc]
      _ = W_Cᴴ * A_C * W_C := by rw [← hspec]
  have hmap_one : (1 : Matrix (Fin n) (Fin n) ℂ).map (embedSubalgebraC φ) = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp [embedSubalgebraC_one]
    · simp [hij, embedSubalgebraC_zero]
  have hmap_mul : ∀ (M N : Matrix (Fin n) (Fin n) ℂ),
      (M * N).map (embedSubalgebraC φ) =
        M.map (embedSubalgebraC φ) * N.map (embedSubalgebraC φ) := fun M N ↦ by
    refine Matrix.ext fun i k ↦ ?_
    simp only [Matrix.map_apply, Matrix.mul_apply]
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp [embedSubalgebraC_zero]
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha, embedSubalgebraC_add, embedSubalgebraC_mul hφ, ih]
  have hmap_conjTranspose : ∀ (M : Matrix (Fin n) (Fin n) ℂ),
      Mᴴ.map (embedSubalgebraC φ) = (M.map (embedSubalgebraC φ))ᴴ := fun M ↦ by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.map_apply, Matrix.conjTranspose_apply, embedSubalgebraC_star hφ]
  let U : Matrix (Fin n) (Fin n) ℍ[ℝ] := U_C.map (embedSubalgebraC φ)
  have hU_unit : U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) := by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose]
    refine ⟨?_, ?_⟩
    · rw [← hmap_conjTranspose, ← hmap_mul]
      have hUC1 : U_Cᴴ * U_C = 1 := by simpa [U_C] using hWC_mul_right
      rw [hUC1, hmap_one]
    · rw [← hmap_conjTranspose, ← hmap_mul]
      have hUC2 : U_C * U_Cᴴ = 1 := by simpa [U_C] using hWC_mul_left
      rw [hUC2, hmap_one]
  have hU_mem : ∀ i j, U i j ∈ subalgebraC_Iphi φ := fun i j ↦ embedSubalgebraC_mem φ (U_C i j)
  have hU_phiConjTranspose : phiConjTranspose φ U = Uᴴ := by
    refine Matrix.ext fun i j ↦ ?_
    have hcomm_star : star φ * star (U j i) = star (U j i) * star φ := by
      have h1 := congrArg star (commute_of_mem_subalgebraC_Iphi hφ_not_real (hU_mem j i))
      simpa only [star_mul] using h1
    rw [phiConjTranspose_apply, hcomm_star, mul_assoc, star_mul_self_of_mem_unitQuaternions hφ.1,
      mul_one, Matrix.conjTranspose_apply]
  have hdiag_H : Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ])) = U * A * phiConjTranspose φ U := by
    have hmap_diag : (Matrix.diagonal (fun i ↦ (d i : ℂ))).map (embedSubalgebraC φ) =
        Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ])) := by
      refine Matrix.ext fun i j ↦ ?_
      by_cases hij : i = j
      · subst hij
        simp [embedSubalgebraC_ofReal]
      · simp [hij, embedSubalgebraC_zero]
    have hU_conj : U_Cᴴ.map (embedSubalgebraC φ) = Uᴴ := hmap_conjTranspose U_C
    rw [← hmap_diag, hdiag_C, hmap_mul, hmap_mul, hU_conj, hAC_map, hU_phiConjTranspose]
  exact ⟨hA_herm, U, d, hU_unit, hU_mem, hdiag_H⟩

end CentralizerAndNonPureSpectral

/-! ### Lemma 3.16 and Example 3.17 -/

section Lemma11201AndExample1163

/-- Lemma 3.16 (for all $\phi \in \mathbb{S}^3 \setminus \mathbb{S}$, i.e. unit
quaternions with `φ.re ≠ 0`, including `φ = ±1`): if `star φ * a * φ = -a`, then `a = 0`. -/
theorem eq_zero_of_quatPhiConj_eq_neg_of_re_ne_zero {φ a : ℍ[ℝ]}
    (hφ : φ ∈ unitQuaternions) (hre : φ.re ≠ 0) (ha : star φ * a * φ = -a) :
    a = 0 := by
  have hanti : a * φ + φ * a = 0 := by
    calc
      a * φ + φ * a = (φ * star φ) * a * φ + φ * a := by
        rw [mul_star_self_of_mem_unitQuaternions hφ, one_mul]
      _ = φ * (star φ * a * φ) + φ * a := by simp only [mul_assoc]
      _ = φ * (-a) + φ * a := by rw [ha]
      _ = 0 := by rw [mul_neg, neg_add_cancel]
  have h0 :
      (a.re * φ.re - a.imI * φ.imI - a.imJ * φ.imJ - a.imK * φ.imK) +
        (φ.re * a.re - φ.imI * a.imI - φ.imJ * a.imJ - φ.imK * a.imK) = 0 := by
    have h := congrArg QuaternionAlgebra.re hanti
    simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.re_mul] at h
    change _ = (0 : ℝ) at h
    linarith
  have h1 :
      (a.re * φ.imI + a.imI * φ.re + a.imJ * φ.imK - a.imK * φ.imJ) +
        (φ.re * a.imI + φ.imI * a.re + φ.imJ * a.imK - φ.imK * a.imJ) = 0 := by
    have h := congrArg QuaternionAlgebra.imI hanti
    simp only [QuaternionAlgebra.imI_add, QuaternionAlgebra.imI_mul] at h
    change _ = (0 : ℝ) at h
    linarith
  have h2 :
      (a.re * φ.imJ - a.imI * φ.imK + a.imJ * φ.re + a.imK * φ.imI) +
        (φ.re * a.imJ - φ.imI * a.imK + φ.imJ * a.re + φ.imK * a.imI) = 0 := by
    have h := congrArg QuaternionAlgebra.imJ hanti
    simp only [QuaternionAlgebra.imJ_add, QuaternionAlgebra.imJ_mul] at h
    change _ = (0 : ℝ) at h
    linarith
  have h3 :
      (a.re * φ.imK + a.imI * φ.imJ - a.imJ * φ.imI + a.imK * φ.re) +
        (φ.re * a.imK + φ.imI * a.imJ - φ.imJ * a.imI + φ.imK * a.re) = 0 := by
    have h := congrArg QuaternionAlgebra.imK hanti
    simp only [QuaternionAlgebra.imK_add, QuaternionAlgebra.imK_mul] at h
    change _ = (0 : ℝ) at h
    linarith
  have ha1 : a.imI * φ.re = -a.re * φ.imI := by linarith
  have ha2 : a.imJ * φ.re = -a.re * φ.imJ := by linarith
  have ha3 : a.imK * φ.re = -a.re * φ.imK := by linarith
  have hns : Quaternion.normSq φ = 1 := hφ
  rw [Quaternion.normSq_def'] at hns
  have hare0 : a.re = 0 := by
    have hcomb : a.re * (φ.re ^ 2 + φ.imI ^ 2 + φ.imJ ^ 2 + φ.imK ^ 2) = 0 := by
      linear_combination (1 / 2 : ℝ) * φ.re * h0 + φ.imI * ha1 + φ.imJ * ha2 + φ.imK * ha3
    rw [hns, mul_one] at hcomb
    exact hcomb
  have haimI : a.imI = 0 := (mul_eq_zero.mp (by rw [ha1, hare0]; ring)).resolve_right hre
  have haimJ : a.imJ = 0 := (mul_eq_zero.mp (by rw [ha2, hare0]; ring)).resolve_right hre
  have haimK : a.imK = 0 := (mul_eq_zero.mp (by rw [ha3, hare0]; ring)).resolve_right hre
  ext <;> simp [hare0, haimI, haimJ, haimK]

/-- Lemma 3.16: if `φ ∈ nonPureUnitQuaternions` and `star φ * a * φ = -a`, then
`a = 0`. -/
theorem eq_zero_of_quatPhiConj_eq_neg {φ a : ℍ[ℝ]}
    (hφ : φ ∈ nonPureUnitQuaternions) (ha : star φ * a * φ = -a) :
    a = 0 :=
  eq_zero_of_quatPhiConj_eq_neg_of_re_ne_zero hφ.1 hφ.2.1 ha

/-- Example 3.17 (part 1): for `φ ∈ unitQuaternions` and
$A = \mathrm{diag}(-1, -2)$, `-1` is a right $\phi$-eigenvalue of `A`. -/
theorem example_1163_neg_one_mem_rightPhiEigenvalues_of_mem_unit {φ : ℍ[ℝ]}
    (hφ : φ ∈ unitQuaternions) :
    (-1 : ℍ[ℝ]) ∈ rightPhiEigenvalues φ
      (Matrix.of fun i j : Fin 2 ↦
        if i = j then (if i = 0 then (-1 : ℍ[ℝ]) else (-2 : ℍ[ℝ])) else 0) := by
  refine ⟨![1, 0], ?_, ?_⟩
  · intro h0
    have := congr_fun h0 0
    simp at this
  · funext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, vecPhiConj_apply, quatPhiConj_def,
        star_mul_self_of_mem_unitQuaternions hφ]

/-- Example 3.17 (part 1): for `φ ∈ nonPureUnitQuaternions` and
$A = \mathrm{diag}(-1, -2)$, `-1` is a right $\phi$-eigenvalue of `A`. -/
theorem example_1163_neg_one_mem_rightPhiEigenvalues {φ : ℍ[ℝ]}
    (hφ : φ ∈ nonPureUnitQuaternions) :
    (-1 : ℍ[ℝ]) ∈ rightPhiEigenvalues φ
      (Matrix.of fun i j : Fin 2 ↦
        if i = j then (if i = 0 then (-1 : ℍ[ℝ]) else (-2 : ℍ[ℝ])) else 0) :=
  example_1163_neg_one_mem_rightPhiEigenvalues_of_mem_unit hφ.1

/-- Example 3.17 (part 2, for all $\phi \in \mathbb{S}^3 \setminus \mathbb{S}$):
for `φ ∈ unitQuaternions` with `φ.re ≠ 0` and $A = \mathrm{diag}(-1, -2)$, `1` is not a right
$\phi$-eigenvalue of `A`. -/
theorem example_1163_one_notMem_rightPhiEigenvalues_of_re_ne_zero {φ : ℍ[ℝ]}
    (hφ : φ ∈ unitQuaternions) (hre : φ.re ≠ 0) :
    (1 : ℍ[ℝ]) ∉ rightPhiEigenvalues φ
      (Matrix.of fun i j : Fin 2 ↦
        if i = j then (if i = 0 then (-1 : ℍ[ℝ]) else (-2 : ℍ[ℝ])) else 0) := by
  rintro ⟨v, hv0, hv⟩
  let A : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
    Matrix.of fun i j : Fin 2 ↦
      if i = j then (if i = 0 then (-1 : ℍ[ℝ]) else (-2 : ℍ[ℝ])) else 0
  have hA00 : A 0 0 = -1 := rfl
  have hA01 : A 0 1 = 0 := rfl
  have hA10 : A 1 0 = 0 := rfl
  have hA11 : A 1 1 = -2 := rfl
  have hrow0 := congr_fun hv 0
  have hrow1 := congr_fun hv 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, vecPhiConj_apply,
    quatPhiConj_def, mul_one] at hrow0 hrow1
  change A 0 0 * (star φ * v 0 * φ) + A 0 1 * (star φ * v 1 * φ) = v 0 at hrow0
  change A 1 0 * (star φ * v 0 * φ) + A 1 1 * (star φ * v 1 * φ) = v 1 at hrow1
  rw [hA00, hA01, zero_mul, add_zero] at hrow0
  rw [hA10, hA11, zero_mul, zero_add] at hrow1
  have hv1 : v 1 = 0 := by
    have hns := congrArg Quaternion.normSq hrow1
    have hns2 : Quaternion.normSq (-2 : ℍ[ℝ]) = 4 := by
      rw [Quaternion.normSq_def]
      norm_num
      rfl
    rw [map_mul, map_mul, map_mul, Quaternion.normSq_star, hφ, mul_one, one_mul, hns2] at hns
    have hnonneg : 0 ≤ Quaternion.normSq (v 1) := Quaternion.normSq_nonneg
    exact Quaternion.normSq_eq_zero.mp (by linarith)
  have hv0_comp : v 0 = 0 := by
    refine eq_zero_of_quatPhiConj_eq_neg_of_re_ne_zero hφ hre ?_
    calc
      star φ * v 0 * φ = -((-1 : ℍ[ℝ]) * (star φ * v 0 * φ)) := by simp
      _ = -(v 0) := by rw [hrow0]
  apply hv0
  funext i
  fin_cases i <;> assumption

/-- Example 3.17 (part 2): for `φ ∈ nonPureUnitQuaternions` and
$A = \mathrm{diag}(-1, -2)$, `1` is not a right $\phi$-eigenvalue of `A`. -/
theorem example_1163_one_notMem_rightPhiEigenvalues {φ : ℍ[ℝ]}
    (hφ : φ ∈ nonPureUnitQuaternions) :
    (1 : ℍ[ℝ]) ∉ rightPhiEigenvalues φ
      (Matrix.of fun i j : Fin 2 ↦
        if i = j then (if i = 0 then (-1 : ℍ[ℝ]) else (-2 : ℍ[ℝ])) else 0) :=
  example_1163_one_notMem_rightPhiEigenvalues_of_re_ne_zero hφ.1 hφ.2.1

/-- Helper: for any unitary matrix `U` and square matrix `M` over `ℍ[ℝ]`, the real part of the
trace is invariant under `U * M * Uᴴ`. -/
private theorem trace_re_unitary_conj {n : Type*} [Fintype n] [DecidableEq n]
    {U M : Matrix n n ℍ[ℝ]} (hU : U ∈ unitary (Matrix n n ℍ[ℝ])) :
    ((U * M * Uᴴ).trace).re = (M.trace).re := by
  have hU_mul : Uᴴ * U = 1 := by
    simpa [Unitary.mem_iff, Matrix.star_eq_conjTranspose] using hU.1
  have hsum_re : ∀ (s : Finset n) (g : n → ℍ[ℝ]), (∑ i ∈ s, g i).re = ∑ i ∈ s, (g i).re :=
    fun s g ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  calc
    ((U * M * Uᴴ).trace).re
        = ∑ i : n, ∑ l : n, ∑ k : n, (U i k * M k l * Uᴴ l i).re := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hsum_re, Finset.sum_mul]
    _ = ∑ l : n, ∑ i : n, ∑ k : n, (M k l * (Uᴴ l i * U i k)).re := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_assoc, re_mul_comm (U i k), mul_assoc]
    _ = ∑ k : n, ∑ l : n, ∑ i : n, (M k l * (Uᴴ l i * U i k)).re :=
          (Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm).trans Finset.sum_comm
    _ = ∑ k : n, ∑ l : n, (M k l * (Uᴴ * U) l k).re := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [Matrix.mul_apply, Finset.mul_sum, hsum_re]
    _ = ∑ k : n, (M k k).re := Finset.sum_congr rfl fun k _ ↦ by
          have hite : ∀ x : n,
              (if x = k then M k x else (0 : ℍ[ℝ])).re = if x = k then (M k x).re else 0 :=
            fun x ↦ by split_ifs <;> simp
          simp [hU_mul, Matrix.one_apply, hite]
    _ = (M.trace).re := by simp only [Matrix.trace, Matrix.diag, hsum_re]

private theorem trace_re_rightScalarMul_diag2 (a : Fin 2 → ℝ) (φ : ℍ[ℝ]) :
    (rightScalarMul (Matrix.diagonal fun i ↦ (a i : ℍ[ℝ])) (star φ)).trace.re =
      (a 0 + a 1) * φ.re := by
  have hcoe : ∀ r : ℝ, ((r : ℍ[ℝ]) * star φ).re = r * φ.re := fun r ↦ by
    have h : (r : ℍ[ℝ]) = ⟨r, 0, 0, 0⟩ := rfl
    rw [h]; simp
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, rightScalarMul_apply,
    Matrix.diagonal_apply_eq, QuaternionAlgebra.re_add, hcoe]
  ring

private theorem example_1163_mat_eq_diag :
    (Matrix.of fun i j : Fin 2 ↦
        if i = j then (if i = 0 then (-1 : ℍ[ℝ]) else (-2 : ℍ[ℝ])) else 0) =
      Matrix.diagonal (fun i : Fin 2 ↦ ((if i = 0 then (-1 : ℝ) else (-2 : ℝ) : ℝ) : ℍ[ℝ])) := by
  refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp; norm_cast

private theorem real_diag2_sum_eq_of_unitary_conj {φ : ℍ[ℝ]}
    (hφ : φ ∈ unitQuaternions \ pureUnitQuaternions)
    {U : Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hU : U ∈ unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]))
    {a b : Fin 2 → ℝ}
    (hconj : U * rightScalarMul (Matrix.diagonal fun i ↦ (a i : ℍ[ℝ])) (star φ) * Uᴴ =
      rightScalarMul (Matrix.diagonal fun i ↦ (b i : ℍ[ℝ])) (star φ)) :
    a 0 + a 1 = b 0 + b 1 := by
  have htr := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℍ[ℝ] ↦ (M.trace).re) hconj
  rw [trace_re_unitary_conj hU, trace_re_rightScalarMul_diag2,
    trace_re_rightScalarMul_diag2] at htr
  exact mul_right_cancel₀ (fun h0 ↦ hφ.2 ⟨hφ.1, h0⟩) htr

/-- Example 3.17 (trace obstruction on
$\mathbb{S}^3 \setminus \mathbb{S}$): for every $\phi \in \mathbb{S}^3 \setminus \mathbb{S}$
(including $\phi = \pm 1$), any real diagonal matrix $D = \mathrm{diag}(d_0, d_1)$ satisfying
$D = U A U^{*\phi}$ for $A = \mathrm{diag}(-1, -2)$ and unitary $U \in \mathrm{U}_2(\mathbb{H})$ has
$d_0 + d_1 = -3$. -/
theorem example_1163_real_diag_sum_eq_neg_three {φ : ℍ[ℝ]}
    (hφ : φ ∈ unitQuaternions \ pureUnitQuaternions)
    {U : Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hU : U ∈ unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]))
    {d : Fin 2 → ℝ}
    (hD : U * (Matrix.of fun i j : Fin 2 ↦
        if i = j then (if i = 0 then (-1 : ℍ[ℝ]) else (-2 : ℍ[ℝ])) else 0) *
        phiConjTranspose φ U =
      Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ]))) :
    d 0 + d 1 = -3 := by
  rw [example_1163_mat_eq_diag] at hD
  have hconj := congrArg (fun M ↦ rightScalarMul M (star φ)) hD
  rw [mul_phiConjTranspose_eq_rightScalarMul hφ.1] at hconj
  have hsum := real_diag2_sum_eq_of_unitary_conj hφ hU hconj
  norm_num at hsum; exact hsum.symm

/-- Symmetric form of `example_1163_real_diag_sum_eq_neg_three`: if
$A = U \mathrm{diag}(d_0, d_1) U^{*\phi}$ for $\phi \in \mathbb{S}^3 \setminus \mathbb{S}$ and
unitary $U \in \mathrm{U}_2(\mathbb{H})$, then $d_0 + d_1 = -3$. -/
theorem example_1163_real_diag_sum_eq_neg_three_symm {φ : ℍ[ℝ]}
    (hφ : φ ∈ unitQuaternions \ pureUnitQuaternions)
    {U : Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hU : U ∈ unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]))
    {d : Fin 2 → ℝ}
    (hD : (Matrix.of fun i j : Fin 2 ↦
        if i = j then (if i = 0 then (-1 : ℍ[ℝ]) else (-2 : ℍ[ℝ])) else 0) =
      U * Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ])) * phiConjTranspose φ U) :
    d 0 + d 1 = -3 := by
  rw [example_1163_mat_eq_diag] at hD
  have hconj := congrArg (fun M ↦ rightScalarMul M (star φ)) hD
  rw [mul_phiConjTranspose_eq_rightScalarMul hφ.1] at hconj
  have hsum := real_diag2_sum_eq_of_unitary_conj hφ hU hconj.symm
  norm_num at hsum; exact hsum

/-- Example 3.17 (main conclusion): for every
$\phi \in \mathbb{S}^3 \setminus \mathbb{S}$ (including $\phi = \pm 1$), the $\phi$-Hermitian
matrix $A = \mathrm{diag}(-1, -2)$ cannot be transformed into a nonnegative real diagonal matrix
under unitary $\phi$-congruence (in either direction). -/
theorem example_1163_not_areUnitaryPhiCongruent_nonneg_diag {φ : ℍ[ℝ]}
    (hφ : φ ∈ unitQuaternions \ pureUnitQuaternions) :
    let A : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
      Matrix.of fun i j : Fin 2 ↦
        if i = j then (if i = 0 then (-1 : ℍ[ℝ]) else (-2 : ℍ[ℝ])) else 0
    IsPhiHermitian φ A ∧
      (¬ ∃ d : Fin 2 → ℝ, (∀ i : Fin 2, 0 ≤ d i) ∧
        AreUnitaryPhiCongruent φ A (Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ])))) ∧
      (¬ ∃ d : Fin 2 → ℝ, (∀ i : Fin 2, 0 ≤ d i) ∧
        AreUnitaryPhiCongruent φ (Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ]))) A) := by
  intro A
  refine ⟨?_, ?_, ?_⟩
  · rw [isPhiHermitian_iff, show A = Matrix.diagonal (fun k : Fin 2 ↦
        ((if k = 0 then (-1 : ℝ) else (-2 : ℝ) : ℝ) : ℍ[ℝ])) from example_1163_mat_eq_diag]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [phiConjTranspose_apply, Quaternion.star_coe, ← quatPhiConj_def,
        quatPhiConj_coe hφ.1, star_mul_self_of_mem_unitQuaternions hφ.1]
  · rintro ⟨d, hd, U, hU, hD⟩
    linarith [hd 0, hd 1, example_1163_real_diag_sum_eq_neg_three hφ hU hD]
  · rintro ⟨d, hd, U, hU, hD⟩
    linarith [hd 0, hd 1, example_1163_real_diag_sum_eq_neg_three_symm hφ hU hD.symm]

end Lemma11201AndExample1163

end Papers.arxiv_2609_22825
