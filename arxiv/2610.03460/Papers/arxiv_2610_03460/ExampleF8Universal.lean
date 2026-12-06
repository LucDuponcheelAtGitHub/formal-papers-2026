module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianira N. Alfarano, Rakhi Pratihar, Adrien
   Vinçotte, "Code distances of matrix rank-metric codes under Add-and-Remove transformations",
   arXiv:2610.03460 (v1), https://arxiv.org/abs/2610.03460. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_03460.ExampleF8
import Papers.arxiv_2610_03460.GabidulinAddRemove
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Universal Quantification for Example 13 and Proposition 11 Witness over $\mathbb{F}_8$

This module extends `Papers.arxiv_2610_03460.ExampleF8` with two results for
*"Code distances of matrix rank-metric codes under Add-and-Remove transformations"*
(`arXiv:2610.03460v1`) by Gianira N. Alfarano, Rakhi Pratihar, and Adrien Vinçotte, proved under
standard Lean axioms:

1. **Universal Example 13**: for every matrix
   $A' \in \mathbb{F}_2^{3 \times 3} \setminus \mathcal{C}$, the code
   $\mathcal{C}_0' \oplus \langle A' \rangle_{\mathbb{F}_2} \in \mathrm{AddRemove}(\mathcal{C},
   1, 1)$ contains no $3$-dimensional subcode of minimum rank distance $3$, and satisfies
   $\alpha_3(\mathcal{C}_0' \oplus \langle A' \rangle_{\mathbb{F}_2}) = 2$.
2. **Concrete non-vacuity witness for Proposition 11**: the
   $3$-dimensional column-$0$ subspace
   $\mathcal{A} = \langle E_{11}, E_{21}, E_{31} \rangle_{\mathbb{F}_2} \le
   \mathbb{F}_2^{3 \times 3}$ satisfies $\dim_{\mathbb{F}_2}(\mathcal{A}) = 3$ and
   $\mathcal{A} \cap \mathcal{C} = \{0\}$, witnessing all hypotheses and conclusions of
   Proposition 11 at $(m, n, \kappa) = (3, 3, 2)$ over $\mathbb{F}_2$.
-/

public section

namespace Papers.arxiv_2610_03460

open Module Matrix RankMetric

/-! ### 1. The $3$-Dimensional Column-$0$ Complement $\mathcal{A}$ of $\mathcal{C}$ -/

/-- The single-entry matrix $E_{i, 0} \in \mathbb{F}_2^{3 \times 3}$ with $1$ at $(i, 0)$ and
$0$ elsewhere. Note that `f8Col0Mat 0 = f8E11`. -/
@[nolint defsWithUnderscore]
def f8Col0Mat (i : Fin 3) : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of fun r c : Fin 3 ↦ if r = i ∧ c = 0 then 1 else 0

theorem f8Col0Mat_def (i : Fin 3) :
    f8Col0Mat i = Matrix.of (fun r c : Fin 3 ↦ if r = i ∧ c = 0 then 1 else 0) := by
  rfl

@[simp]
theorem f8Col0Mat_apply (i r c : Fin 3) :
    f8Col0Mat i r c = if r = i ∧ c = 0 then 1 else 0 := by
  rfl

@[simp]
theorem f8Col0Mat_zero : f8Col0Mat 0 = f8E11 := by
  rfl

/-- The $3$-dimensional subspace $\mathcal{A} = \langle E_{0,0}, E_{1,0}, E_{2,0}
\rangle_{\mathbb{F}_2} \le \mathbb{F}_2^{3 \times 3}$ of matrices supported in column $0$. -/
@[nolint defsWithUnderscore]
def f8Col0Subspace : Submodule (ZMod 2) (Matrix (Fin 3) (Fin 3) (ZMod 2)) :=
  Submodule.span (ZMod 2) (Set.range f8Col0Mat)

theorem f8Col0Subspace_def :
    f8Col0Subspace = Submodule.span (ZMod 2) (Set.range f8Col0Mat) := by
  rfl

theorem f8Col0Subspace_eq_span_triple :
    f8Col0Subspace = Submodule.span (ZMod 2) {f8Col0Mat 0, f8Col0Mat 1, f8Col0Mat 2} := by
  rw [f8Col0Subspace_def]
  congr 1
  ext M
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

/-- The matrices $E_{0,0}, E_{1,0}, E_{2,0}$ are $\mathbb{F}_2$-linearly independent. -/
theorem f8Col0Mat_linearIndependent : LinearIndependent (ZMod 2) f8Col0Mat := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h := congrFun (congrFun hc i) 0
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
    f8Col0Mat_apply, and_true] at h
  fin_cases i <;> simpa [Fin.sum_univ_three] using h

/-- $\dim_{\mathbb{F}_2}(\mathcal{A}) = 3$. -/
theorem finrank_f8Col0Subspace : Module.finrank (ZMod 2) f8Col0Subspace = 3 := by
  rw [f8Col0Subspace_def, finrank_span_eq_card f8Col0Mat_linearIndependent, Fintype.card_fin]

/-- For every $a \in \mathbb{F}_8$, $\Psi_\gamma(a, 0, 0) = a_0 E_{0,0} + a_1 E_{1,0} +
a_2 E_{2,0}$. -/
theorem basisCoordMatrix_single_zero_eq (a : F8) :
    basisCoordMatrix f8Basis (![a, 0, 0] : Fin 3 → F8) =
      a.c0 • f8Col0Mat 0 + a.c1 • f8Col0Mat 1 + a.c2 • f8Col0Mat 2 := by
  ext r c
  change f8Basis.repr ((![a, 0, 0] : Fin 3 → F8) c) r = _
  rw [f8Basis_repr_apply]
  fin_cases r <;> fin_cases c <;> simp [f8Col0Mat] <;> rfl

private lemma no_qPolyEval_two_theta_zero_one_ne_zero {a : F8} (ha : a ≠ 0) :
    ¬ ∃ f : Fin 2 → F8,
      qPolyEval (ZMod 2) f 1 = a ∧
      qPolyEval (ZMod 2) f f8Theta = 0 ∧
      qPolyEval (ZMod 2) f (f8Theta ^ 2) = 0 := by
  rintro ⟨f, hf1, hfθ, hfθ2⟩
  have : FiniteDimensional (ZMod 2) F8 := Module.Finite.of_basis f8Basis
  have hf_ne : f ≠ 0 := by
    rintro rfl
    rw [qPolyEval_zero, LinearMap.zero_apply] at hf1
    exact ha hf1.symm
  have hker_le : Module.finrank (ZMod 2) (LinearMap.ker (qPolyEval (ZMod 2) f)) ≤ 1 :=
    finrank_ker_qPolyEval_le (by decide : 1 ≤ 2) hf_ne
  let emb : Fin 2 ↪ Fin 3 := ⟨Fin.succ, Fin.succ_injective 2⟩
  have hli : LinearIndependent (ZMod 2) (f8Basis ∘ emb) :=
    f8Basis_linearIndependent.comp emb emb.injective
  have hspan_le :
      Submodule.span (ZMod 2) (Set.range (f8Basis ∘ emb)) ≤
        LinearMap.ker (qPolyEval (ZMod 2) f) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    fin_cases i
    · simpa [emb] using hfθ
    · simpa [emb] using hfθ2
  have hdim_span :
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (f8Basis ∘ emb))) = 2 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have h2_le_1 : 2 ≤ 1 :=
    hdim_span ▸ (Submodule.finrank_mono hspan_le).trans hker_le
  omega

/-- Every nonzero matrix supported in column $0$ lies outside $\mathcal{C}$, so
$\mathcal{A} \cap \mathcal{C} = \{0\}$. -/
theorem disjoint_f8Col0Subspace_f8GabidulinC :
    Disjoint f8Col0Subspace f8GabidulinC := by
  rw [disjoint_iff_inf_le]
  rintro M ⟨hMcol, hMC⟩
  rw [f8Col0Subspace_def, SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun] at hMcol
  rcases hMcol with ⟨c, rfl⟩
  let a : F8 := ⟨c 0, c 1, c 2⟩
  have hMeq : ∑ i : Fin 3, c i • f8Col0Mat i =
      basisCoordMatrix f8Basis (![a, 0, 0] : Fin 3 → F8) :=
    (Fin.sum_univ_three (fun i : Fin 3 ↦ c i • f8Col0Mat i)).trans
      (basisCoordMatrix_single_zero_eq a).symm
  by_cases ha : a = 0
  · have ha0 : c 0 = 0 := congrArg F8.c0 ha
    have ha1 : c 1 = 0 := congrArg F8.c1 ha
    have ha2 : c 2 = 0 := congrArg F8.c2 ha
    rw [Fin.sum_univ_three, ha0, ha1, ha2, zero_smul, zero_smul, zero_smul, add_zero, add_zero]
    exact Submodule.zero_mem _
  · exfalso
    rw [SetLike.mem_coe, hMeq, f8GabidulinC_def, mem_matrixGabidulinCode_iff] at hMC
    rcases hMC with ⟨x, hx, hEq⟩
    have hx_eq : x = ![a, 0, 0] := (basisCoordMatrixLinearEquiv f8Basis).injective hEq
    subst hx_eq
    rcases mem_gabidulinCode_iff.mp hx with ⟨f, hf⟩
    exact no_qPolyEval_two_theta_zero_one_ne_zero ha
      ⟨f, by simpa using hf 0, by simpa using hf 1, by simpa using hf 2⟩

/-! ### 2. Coset Decomposition Modulo $\mathcal{C}_0'$ -/

private lemma f8GabidulinParamMap_one_zero :
    f8GabidulinParamMap (![1, 0] : Fin 2 → F8) = (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) := by
  ext i j
  rw [f8GabidulinParamMap_apply]
  have heval : qPolyEval (ZMod 2) (![1, 0] : Fin 2 → F8) (f8Basis j) = f8Basis j := by
    rw [qPolyEval_apply, Fin.sum_univ_two]
    simp
  rw [heval, Module.Basis.repr_self, Finsupp.single_apply, Matrix.one_apply]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

private lemma one_mem_f8GabidulinC :
    (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) ∈ f8GabidulinC := by
  rw [← range_f8GabidulinParamMap]
  exact ⟨![1, 0], f8GabidulinParamMap_one_zero⟩

private lemma entry_zero_zero_eq_zero_of_mem_f8CodeC0Prime
    {M : Matrix (Fin 3) (Fin 3) (ZMod 2)} (hM : M ∈ f8CodeC0Prime) : M 0 0 = 0 := by
  rcases mem_f8CodeC0Prime_iff.mp hM with ⟨f, hf0, rfl⟩
  rw [f8GabidulinParamMap_apply]
  have heval : qPolyEval (ZMod 2) f (f8Basis 0) = f 0 + f 1 := by
    rw [qPolyEval_apply, Fin.sum_univ_two, f8Basis_zero]
    simp
  rw [heval, f8Basis_repr_apply]
  change (f 0).c0 + (f 1).c0 = 0
  rw [hf0]
  exact (by decide : ∀ x : ZMod 2, x + x = 0) _

private lemma one_notMem_f8CodeC0Prime :
    (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) ∉ f8CodeC0Prime := by
  intro hmem
  have h0 := entry_zero_zero_eq_zero_of_mem_f8CodeC0Prime hmem
  simp at h0

private lemma f8CodeC0Prime_sup_span_one :
    f8CodeC0Prime ⊔ Submodule.span (ZMod 2) {(1 : Matrix (Fin 3) (Fin 3) (ZMod 2))} =
      f8GabidulinC := by
  have hle :
      f8CodeC0Prime ⊔ Submodule.span (ZMod 2) {(1 : Matrix (Fin 3) (Fin 3) (ZMod 2))} ≤
        f8GabidulinC :=
    sup_le f8CodeC0Prime_le_f8GabidulinC
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr one_mem_f8GabidulinC))
  have hdisj :
      Disjoint f8CodeC0Prime
        (Submodule.span (ZMod 2) {(1 : Matrix (Fin 3) (Fin 3) (ZMod 2))}) := by
    rw [disjoint_iff_inf_le]
    rintro M ⟨hMC0, hMspan⟩
    rcases Submodule.mem_span_singleton.mp hMspan with ⟨c, rfl⟩
    by_cases hc : c = 0
    · subst hc; simp
    · have hc1 : c = 1 := (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) c hc
      subst hc1
      rw [one_smul] at hMC0
      exact (one_notMem_f8CodeC0Prime hMC0).elim
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq f8CodeC0Prime
    (Submodule.span (ZMod 2) {(1 : Matrix (Fin 3) (Fin 3) (ZMod 2))})
  have hinf :
      f8CodeC0Prime ⊓ Submodule.span (ZMod 2) {(1 : Matrix (Fin 3) (Fin 3) (ZMod 2))} = ⊥ :=
    hdisj.eq_bot
  rw [hinf, finrank_bot, add_zero, finrank_f8CodeC0Prime,
    finrank_span_singleton (one_ne_zero (α := Matrix (Fin 3) (Fin 3) (ZMod 2)))] at hdim
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim, finrank_f8GabidulinC])

private lemma f8GabidulinC_sup_f8Col0Subspace :
    f8GabidulinC ⊔ f8Col0Subspace = ⊤ := by
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq f8GabidulinC f8Col0Subspace
  have hinf : f8GabidulinC ⊓ f8Col0Subspace = ⊥ :=
    disjoint_f8Col0Subspace_f8GabidulinC.symm.eq_bot
  rw [hinf, finrank_bot, add_zero, finrank_f8GabidulinC, finrank_f8Col0Subspace] at hdim
  apply Submodule.eq_top_of_finrank_eq
  rw [hdim, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self]

/-- Canonical coset representative $B(c_0, c_1, c_2, c_3) = c_0 I_3 + c_1 E_{0,0} + c_2 E_{1,0} +
c_3 E_{2,0}$ modulo $\mathcal{C}_0'$. -/
private def f8ReducedB (c0 c1 c2 c3 : ZMod 2) : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  c0 • (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) +
    c1 • f8Col0Mat 0 + c2 • f8Col0Mat 1 + c3 • f8Col0Mat 2

private lemma exists_coset_rep_of_notMem_f8GabidulinC
    {A' : Matrix (Fin 3) (Fin 3) (ZMod 2)} (hA' : A' ∉ f8GabidulinC) :
    ∃ c0 c1 c2 c3 : ZMod 2, (c1 ≠ 0 ∨ c2 ≠ 0 ∨ c3 ≠ 0) ∧
      f8CodeC0Prime ⊔ Submodule.span (ZMod 2) {A'} =
        f8CodeC0Prime ⊔ Submodule.span (ZMod 2) {f8ReducedB c0 c1 c2 c3} := by
  have hmem_top : A' ∈ f8GabidulinC ⊔ f8Col0Subspace := by
    rw [f8GabidulinC_sup_f8Col0Subspace]; trivial
  rcases Submodule.mem_sup.mp hmem_top with ⟨X, hXC, Y, hYcol, hXY⟩
  rw [← f8CodeC0Prime_sup_span_one] at hXC
  rcases Submodule.mem_sup.mp hXC with ⟨S, hSC0, W, hWspan, hSW⟩
  rcases Submodule.mem_span_singleton.mp hWspan with ⟨c0, rfl⟩
  rw [f8Col0Subspace_def, Submodule.mem_span_range_iff_exists_fun] at hYcol
  rcases hYcol with ⟨c, rfl⟩
  refine ⟨c0, c 0, c 1, c 2, ?_, ?_⟩
  · by_contra hzero
    push Not at hzero
    rcases hzero with ⟨hc0, hc1, hc2⟩
    have hY0 : ∑ i : Fin 3, c i • f8Col0Mat i = 0 := by
      rw [Fin.sum_univ_three, hc0, hc1, hc2]; simp
    rw [hY0, add_zero] at hXY
    rw [← hXY, ← hSW] at hA'
    exact hA' (f8GabidulinC.add_mem (f8CodeC0Prime_le_f8GabidulinC hSC0)
      (f8GabidulinC.smul_mem c0 one_mem_f8GabidulinC))
  · have hAeq : A' = S + f8ReducedB c0 (c 0) (c 1) (c 2) := by
      rw [← hXY, ← hSW, Fin.sum_univ_three, f8ReducedB]
      abel
    have hBeq : f8ReducedB c0 (c 0) (c 1) (c 2) = -S + A' := by
      rw [hAeq]; abel
    apply le_antisymm
    · refine sup_le le_sup_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
      rw [SetLike.mem_coe, hAeq]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hSC0)
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    · refine sup_le le_sup_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
      rw [SetLike.mem_coe, hBeq]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (f8CodeC0Prime.neg_mem hSC0))
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))

/-! ### 3. Exhaustive Verification Across All $14$ Non-$\mathcal{C}$ Cosets -/

private def f8GabidulinExplicit (f : Fin 2 → F8) : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of fun i j : Fin 3 ↦
    let y : F8 := f 0 * f8Gamma j + f 1 * (f8Gamma j * f8Gamma j)
    (![y.c0, y.c1, y.c2] : Fin 3 → ZMod 2) i

private lemma f8GabidulinParamMap_eq_explicit' (f : Fin 2 → F8) :
    f8GabidulinParamMap f = f8GabidulinExplicit f := by
  ext i j
  rw [f8GabidulinParamMap_apply]
  have heval : qPolyEval (ZMod 2) f (f8Basis j) =
      f 0 * f8Gamma j + f 1 * (f8Gamma j * f8Gamma j) := by
    rw [qPolyEval_apply, Fin.sum_univ_two, f8Basis_eq_f8Gamma]
    simp [sq]
  rw [heval, f8Basis_repr_apply]
  rfl

private lemma f8DPrimeCol0_e1_eq (x : F8) :
    f8DPrimeCol0_e1 x = f8GabidulinExplicit ![x, x + f8Theta] := by
  rw [f8DPrimeCol0_e1_def, f8DPrimeExplicit_def]; simp [f8GabidulinExplicit]

private lemma f8DPrimeCol0_e2_eq (x : F8) :
    f8DPrimeCol0_e2 x = f8GabidulinExplicit ![x, x + f8Theta ^ 2] := by
  rw [f8DPrimeCol0_e2_def, f8DPrimeExplicit_def]; simp [f8GabidulinExplicit]

private def f8Col0_e0_for (c0 c1 c2 c3 : ZMod 2) (x : F8) :
    Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  f8GabidulinExplicit ![x, x + ⟨0, c2, c3⟩] + f8ReducedB c0 c1 c2 c3

private lemma mem_f8CodeC0Prime_sup_reducedB_iff {c0 c1 c2 c3 : ZMod 2}
    {M : Matrix (Fin 3) (Fin 3) (ZMod 2)} :
    M ∈ f8CodeC0Prime ⊔ Submodule.span (ZMod 2) {f8ReducedB c0 c1 c2 c3} ↔
      ∃ f : Fin 2 → F8, ∃ d : ZMod 2,
        (f 0).c0 = (f 1).c0 ∧ f8GabidulinExplicit f + d • f8ReducedB c0 c1 c2 c3 = M := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨S, hS, B, hB, rfl⟩
    rcases mem_f8CodeC0Prime_iff.mp hS with ⟨f, hf0, rfl⟩
    rcases Submodule.mem_span_singleton.mp hB with ⟨d, rfl⟩
    exact ⟨f, d, hf0, by rw [f8GabidulinParamMap_eq_explicit']⟩
  · rintro ⟨f, d, hf0, rfl⟩
    refine ⟨f8GabidulinParamMap f, mem_f8CodeC0Prime_iff.mpr ⟨f, hf0, rfl⟩,
      d • f8ReducedB c0 c1 c2 c3, Submodule.mem_span_singleton.mpr ⟨d, rfl⟩, ?_⟩
    rw [f8GabidulinParamMap_eq_explicit']

private lemma f8GabidulinExplicit_col0 (f : Fin 2 → F8) :
    (f8GabidulinExplicit f).mulVec (![1, 0, 0]) =
      ![(f 0).c0 + (f 1).c0, (f 0).c1 + (f 1).c1, (f 0).c2 + (f 1).c2] := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one, mul_zero, add_zero, f8GabidulinExplicit, Matrix.of_apply,
    f8Gamma_def]
  fin_cases i <;> simp <;> rfl

private lemma f8ReducedB_col0 (c0 c1 c2 c3 : ZMod 2) :
    (f8ReducedB c0 c1 c2 c3).mulVec (![1, 0, 0]) = ![c0 + c1, c2, c3] := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one, mul_zero, add_zero, f8ReducedB, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, f8Col0Mat_apply]
  fin_cases i <;> simp [Matrix.one_apply]

private lemma zmod2_add_eq_iff (a b t : ZMod 2) : a + b = t ↔ b = a + t := by
  revert a b t; decide

private lemma zmod2_add_add_eq_zero {a b c : ZMod 2} (h : a + b + c = 0) : b = a + c := by
  revert a b c; decide

private lemma f8Reduced_col0_eq_e0 {c0 c1 c2 c3 : ZMod 2} (hc01 : c0 + c1 = 1)
    (f : Fin 2 → F8) (d : ZMod 2) (hf : (f 0).c0 = (f 1).c0)
    (hcol : (f8GabidulinExplicit f + d • f8ReducedB c0 c1 c2 c3).mulVec (![1, 0, 0]) =
      ![1, 0, 0]) :
    f8GabidulinExplicit f + d • f8ReducedB c0 c1 c2 c3 =
      f8Col0_e0_for c0 c1 c2 c3 (f 0) := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, f8GabidulinExplicit_col0, f8ReducedB_col0,
    hc01] at hcol
  have h0 : (f 0).c0 + (f 1).c0 + d = 1 := by
    simpa using congrFun hcol 0
  have h1 : (f 0).c1 + (f 1).c1 + d * c2 = 0 := by
    simpa using congrFun hcol 1
  have h2 : (f 0).c2 + (f 1).c2 + d * c3 = 0 := by
    simpa using congrFun hcol 2
  have hd : d = 1 := by
    rw [hf, (by decide : ∀ x : ZMod 2, x + x = 0), zero_add] at h0
    exact h0
  subst hd
  simp only [one_mul, one_smul] at h1 h2 ⊢
  have hf1_eq : f 1 = f 0 + ⟨0, c2, c3⟩ := by
    ext
    · change (f 1).c0 = (f 0).c0 + 0
      rw [hf, add_zero]
    · exact zmod2_add_add_eq_zero h1
    · exact zmod2_add_add_eq_zero h2
  have hfeq : f = ![f 0, f 0 + ⟨0, c2, c3⟩] := by
    ext j : 1
    fin_cases j
    · rfl
    · exact hf1_eq
  rw [f8Col0_e0_for]
  conv_lhs => rw [hfeq]

private lemma f8Reduced_col0_eq_e1 {c0 c1 c2 c3 : ZMod 2} (hc01 : c0 + c1 = 1)
    (f : Fin 2 → F8) (d : ZMod 2) (hf : (f 0).c0 = (f 1).c0)
    (hcol : (f8GabidulinExplicit f + d • f8ReducedB c0 c1 c2 c3).mulVec (![1, 0, 0]) =
      ![0, 1, 0]) :
    f8GabidulinExplicit f + d • f8ReducedB c0 c1 c2 c3 = f8DPrimeCol0_e1 (f 0) := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, f8GabidulinExplicit_col0, f8ReducedB_col0,
    hc01] at hcol
  have h0 : (f 0).c0 + (f 1).c0 + d = 0 := by
    simpa using congrFun hcol 0
  have h1 : (f 0).c1 + (f 1).c1 + d * c2 = 1 := by
    simpa using congrFun hcol 1
  have h2 : (f 0).c2 + (f 1).c2 + d * c3 = 0 := by
    simpa using congrFun hcol 2
  have hd : d = 0 := by
    rw [hf, (by decide : ∀ x : ZMod 2, x + x = 0), zero_add] at h0
    exact h0
  subst hd
  simp only [zero_mul, add_zero, zero_smul] at h1 h2 ⊢
  have hf1_eq : f 1 = f 0 + f8Theta := by
    ext
    · change (f 1).c0 = (f 0).c0 + 0
      rw [hf, add_zero]
    · change (f 1).c1 = (f 0).c1 + 1
      exact (zmod2_add_eq_iff _ _ _).mp h1
    · change (f 1).c2 = (f 0).c2 + 0
      exact (zmod2_add_eq_iff _ _ _).mp h2
  have hfeq : f = ![f 0, f 0 + f8Theta] := by
    ext j : 1
    fin_cases j
    · rfl
    · exact hf1_eq
  rw [f8DPrimeCol0_e1_eq]
  conv_lhs => rw [hfeq]

private lemma f8Reduced_col0_eq_e2 {c0 c1 c2 c3 : ZMod 2} (hc01 : c0 + c1 = 1)
    (f : Fin 2 → F8) (d : ZMod 2) (hf : (f 0).c0 = (f 1).c0)
    (hcol : (f8GabidulinExplicit f + d • f8ReducedB c0 c1 c2 c3).mulVec (![1, 0, 0]) =
      ![0, 0, 1]) :
    f8GabidulinExplicit f + d • f8ReducedB c0 c1 c2 c3 = f8DPrimeCol0_e2 (f 0) := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, f8GabidulinExplicit_col0, f8ReducedB_col0,
    hc01] at hcol
  have h0 : (f 0).c0 + (f 1).c0 + d = 0 := by
    simpa using congrFun hcol 0
  have h1 : (f 0).c1 + (f 1).c1 + d * c2 = 0 := by
    simpa using congrFun hcol 1
  have h2 : (f 0).c2 + (f 1).c2 + d * c3 = 1 := by
    simpa using congrFun hcol 2
  have hd : d = 0 := by
    rw [hf, (by decide : ∀ x : ZMod 2, x + x = 0), zero_add] at h0
    exact h0
  subst hd
  simp only [zero_mul, add_zero, zero_smul] at h1 h2 ⊢
  have hf1_eq : f 1 = f 0 + f8Theta ^ 2 := by
    have hθ2 : f8Theta ^ 2 = ⟨0, 0, 1⟩ := by decide
    rw [hθ2]
    ext
    · change (f 1).c0 = (f 0).c0 + 0
      rw [hf, add_zero]
    · change (f 1).c1 = (f 0).c1 + 0
      exact (zmod2_add_eq_iff _ _ _).mp h1
    · change (f 1).c2 = (f 0).c2 + 1
      exact (zmod2_add_eq_iff _ _ _).mp h2
  have hfeq : f = ![f 0, f 0 + f8Theta ^ 2] := by
    ext j : 1
    fin_cases j
    · rfl
    · exact hf1_eq
  rw [f8DPrimeCol0_e2_eq]
  conv_lhs => rw [hfeq]

/-- Closed-form $3 \times 3$ determinant over $\mathbb{F}_2$ for fast kernel evaluation. -/
private def f8Det3 (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) : ZMod 2 :=
  M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2 +
    M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0

private lemma f8Det3_eq_det (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
    f8Det3 M = M.det :=
  (Matrix.det_fin_three M).symm

/-- Predicate asserting that for every triple $(x_0, x_1, x_2) \in \mathbb{F}_8^3$, some nonzero
$\mathbb{F}_2$-linear combination of `f8Col0_e0_for c0 c1 c2 c3 x₀`, `f8DPrimeCol0_e1 x₁`, and
`f8DPrimeCol0_e2 x₂` is singular (determinant $0$). -/
private def HasSingularCombFor (c0 c1 c2 c3 : ZMod 2) : Prop :=
  ∀ x₀ x₁ x₂ : F8, ∃ v0 v1 v2 : ZMod 2, (v0 ≠ 0 ∨ v1 ≠ 0 ∨ v2 ≠ 0) ∧
    f8Det3 (v0 • f8Col0_e0_for c0 c1 c2 c3 x₀ +
      v1 • f8DPrimeCol0_e1 x₁ + v2 • f8DPrimeCol0_e2 x₂) = 0

private lemma hasSingularComb_0100 : HasSingularCombFor 0 1 0 0 := by
  unfold HasSingularCombFor; decide

private lemma hasSingularComb_0101 : HasSingularCombFor 0 1 0 1 := by
  unfold HasSingularCombFor; decide

private lemma hasSingularComb_0110 : HasSingularCombFor 0 1 1 0 := by
  unfold HasSingularCombFor; decide

private lemma hasSingularComb_0111 : HasSingularCombFor 0 1 1 1 := by
  unfold HasSingularCombFor; decide

private lemma hasSingularComb_1001 : HasSingularCombFor 1 0 0 1 := by
  unfold HasSingularCombFor; decide

private lemma hasSingularComb_1010 : HasSingularCombFor 1 0 1 0 := by
  unfold HasSingularCombFor; decide

private lemma hasSingularComb_1011 : HasSingularCombFor 1 0 1 1 := by
  unfold HasSingularCombFor; decide

private lemma hasSingularComb_of_active {c0 c1 c2 c3 : ZMod 2}
    (hc01 : c0 + c1 = 1) (hactive : c1 ≠ 0 ∨ c2 ≠ 0 ∨ c3 ≠ 0) :
    HasSingularCombFor c0 c1 c2 c3 := by
  by_cases hc1 : c1 = 0
  · subst hc1
    rw [add_zero] at hc01
    subst hc01
    by_cases hc2 : c2 = 0
    · subst hc2
      have hc3 : c3 = 1 := by
        rcases hactive with h | h | h
        · exact (h rfl).elim
        · exact (h rfl).elim
        · exact (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) c3 h
      subst hc3
      exact hasSingularComb_1001
    · have hc2' : c2 = 1 := (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) c2 hc2
      subst hc2'
      by_cases hc3 : c3 = 0
      · subst hc3
        exact hasSingularComb_1010
      · have hc3' : c3 = 1 := (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) c3 hc3
        subst hc3'
        exact hasSingularComb_1011
  · have hc1' : c1 = 1 := (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) c1 hc1
    subst hc1'
    have hc0 : c0 = 0 := (zmod2_add_eq_iff 1 c0 1).mp (by simpa [add_comm] using hc01)
    subst hc0
    by_cases hc2 : c2 = 0
    · subst hc2
      by_cases hc3 : c3 = 0
      · subst hc3
        exact hasSingularComb_0100
      · have hc3' : c3 = 1 := (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) c3 hc3
        subst hc3'
        exact hasSingularComb_0101
    · have hc2' : c2 = 1 := (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) c2 hc2
      subst hc2'
      by_cases hc3 : c3 = 0
      · subst hc3
        exact hasSingularComb_0110
      · have hc3' : c3 = 1 := (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) c3 hc3
        subst hc3'
        exact hasSingularComb_0111

private lemma mulVec_ne_zero_of_rank_ge_three'
    {M : Matrix (Fin 3) (Fin 3) (ZMod 2)} (hrk : 3 ≤ M.rank)
    {u : Fin 3 → ZMod 2} (hu : u ≠ 0) : M.mulVec u ≠ 0 := by
  intro hmul
  have hker : u ∈ LinearMap.ker M.mulVecLin := LinearMap.mem_ker.mpr hmul
  have hpos : 0 < Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin) := by
    apply Nat.pos_of_ne_zero
    intro h0
    have hbot : LinearMap.ker M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h0
    rw [hbot, Submodule.mem_bot] at hker
    exact hu hker
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
  change M.rank + Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin) = 3 at hrn
  omega

private lemma det_ne_zero_of_rank_ge_three {M : Matrix (Fin 3) (Fin 3) (ZMod 2)}
    (hrk : 3 ≤ M.rank) : M.det ≠ 0 := by
  intro hdet
  obtain ⟨u, hu_ne, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact mulVec_ne_zero_of_rank_ge_three' hrk hu_ne hmul

/-! ### 4. Main Theorems for Example 13 (All $A' \notin \mathcal{C}$) -/

/-- For every matrix $A' \in \mathbb{F}_2^{3 \times 3} \setminus \mathcal{C}$, the code
$\mathcal{C}_0' \oplus \langle A' \rangle_{\mathbb{F}_2}$ lies in
$\mathrm{AddRemove}(\mathcal{C}, 1, 1)$. -/
theorem f8CodeC0Prime_sup_inAddRemove
    (A' : Matrix (Fin 3) (Fin 3) (ZMod 2)) (hA' : A' ∉ f8GabidulinC) :
    InAddRemove f8GabidulinC 1 1 (f8CodeC0Prime ⊔ Submodule.span (ZMod 2) {A'}) := by
  have hA'_ne : A' ≠ 0 := fun h0 ↦ hA' (h0 ▸ f8GabidulinC.zero_mem)
  have hdisj : Disjoint (Submodule.span (ZMod 2) {A'}) f8GabidulinC := by
    rw [disjoint_iff_inf_le]
    rintro X ⟨hXspan, hXC⟩
    rcases Submodule.mem_span_singleton.mp hXspan with ⟨c, rfl⟩
    by_cases hc : c = 0
    · subst hc; simp
    · have hc1 : c = 1 := (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) c hc
      subst hc1
      rw [one_smul] at hXC
      exact (hA' hXC).elim
  exact ⟨{
    Cs := f8CodeC0Prime
    A := Submodule.span (ZMod 2) {A'}
    Cs_le_C := f8CodeC0Prime_le_f8GabidulinC
    finrank_Cs_add_ls := by rw [finrank_f8CodeC0Prime, finrank_f8GabidulinC]
    finrank_A := finrank_span_singleton hA'_ne
    disjoint_A_C := hdisj
    sup_eq_D := rfl
  }⟩

/-- **Example 13 (Universal Statement)**: for every
$A' \in \mathbb{F}_2^{3 \times 3} \setminus \mathcal{C}$, the code
$\mathcal{C}_0' \oplus \langle A' \rangle_{\mathbb{F}_2}$ contains no $3$-dimensional subcode of
minimum rank distance $3$. -/
theorem no_three_dim_dist_three_subcode_in_f8CodeC0Prime_sup
    (A' : Matrix (Fin 3) (Fin 3) (ZMod 2)) (hA' : A' ∉ f8GabidulinC) :
    ¬ ∃ E ≤ f8CodeC0Prime ⊔ Submodule.span (ZMod 2) {A'},
      Module.finrank (ZMod 2) E = 3 ∧
      3 ≤ RankMetric.minRankDist (E : Set (Matrix (Fin 3) (Fin 3) (ZMod 2))) := by
  obtain ⟨c0, c1, c2, c3, hactive, hcoset⟩ := exists_coset_rep_of_notMem_f8GabidulinC hA'
  rw [hcoset]
  rintro ⟨E, hED, hdimE, hdE⟩
  let π₀ : E →ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
    { toFun := fun M ↦ M.1.mulVec (![1, 0, 0])
      map_add' := fun M₁ M₂ ↦ Matrix.add_mulVec M₁.1 M₂.1 (![1, 0, 0])
      map_smul' := fun c M ↦ Matrix.smul_mulVec c M.1 (![1, 0, 0]) }
  have hπ_inj : Function.Injective π₀ := by
    rw [injective_iff_map_eq_zero]
    intro ⟨M, hME⟩ h0
    apply Subtype.ext
    by_contra hMne
    have hrk : 3 ≤ M.rank := hdE.trans (minRankDist_le_rank_of_mem hME hMne)
    exact mulVec_ne_zero_of_rank_ge_three' hrk (by decide : (![1, 0, 0] : Fin 3 → ZMod 2) ≠ 0) h0
  have hdim_eq : Module.finrank (ZMod 2) E = Module.finrank (ZMod 2) (Fin 3 → ZMod 2) := by
    rw [hdimE, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hπ_surj : Function.Surjective π₀ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hπ_inj
  obtain ⟨⟨M₀, hM₀E⟩, hM₀⟩ := hπ_surj (![1, 0, 0])
  by_cases hc01 : c0 + c1 = 0
  · rcases mem_f8CodeC0Prime_sup_reducedB_iff.mp (hED hM₀E) with ⟨f₀, d₀, hf₀, rfl⟩
    have hcol0 :
        ((f8GabidulinExplicit f₀ + d₀ • f8ReducedB c0 c1 c2 c3).mulVec (![1, 0, 0])) 0 = 1 :=
      congrFun hM₀ 0
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, f8GabidulinExplicit_col0, f8ReducedB_col0,
      hc01] at hcol0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_zero,
      add_zero] at hcol0
    rw [hf₀, (by decide : ∀ x : ZMod 2, x + x = 0)] at hcol0
    exact zero_ne_one hcol0
  · have hc01_one : c0 + c1 = 1 := (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ hc01
    obtain ⟨⟨M₁, hM₁E⟩, hM₁⟩ := hπ_surj (![0, 1, 0])
    obtain ⟨⟨M₂, hM₂E⟩, hM₂⟩ := hπ_surj (![0, 0, 1])
    rcases mem_f8CodeC0Prime_sup_reducedB_iff.mp (hED hM₀E) with ⟨f₀, d₀, hf₀, rfl⟩
    rcases mem_f8CodeC0Prime_sup_reducedB_iff.mp (hED hM₁E) with ⟨f₁, d₁, hf₁, rfl⟩
    rcases mem_f8CodeC0Prime_sup_reducedB_iff.mp (hED hM₂E) with ⟨f₂, d₂, hf₂, rfl⟩
    have hEq₀ := f8Reduced_col0_eq_e0 hc01_one f₀ d₀ hf₀ hM₀
    have hEq₁ := f8Reduced_col0_eq_e1 hc01_one f₁ d₁ hf₁ hM₁
    have hEq₂ := f8Reduced_col0_eq_e2 hc01_one f₂ d₂ hf₂ hM₂
    obtain ⟨v0, v1, v2, hv_ne, hdet0⟩ :=
      hasSingularComb_of_active hc01_one hactive (f₀ 0) (f₁ 0) (f₂ 0)
    let Mv : E :=
      v0 • ⟨f8GabidulinExplicit f₀ + d₀ • f8ReducedB c0 c1 c2 c3, hM₀E⟩ +
        v1 • ⟨f8GabidulinExplicit f₁ + d₁ • f8ReducedB c0 c1 c2 c3, hM₁E⟩ +
        v2 • ⟨f8GabidulinExplicit f₂ + d₂ • f8ReducedB c0 c1 c2 c3, hM₂E⟩
    have hMv_col : π₀ Mv = ![v0, v1, v2] := by
      change π₀ (v0 • _ + v1 • _ + v2 • _) = ![v0, v1, v2]
      rw [map_add, map_add, map_smul, map_smul, map_smul, hM₀, hM₁, hM₂]
      ext i; fin_cases i <;> simp
    have hMv_ne : (Mv : Matrix (Fin 3) (Fin 3) (ZMod 2)) ≠ 0 := by
      intro h0
      have hMv0 : Mv = 0 := Subtype.ext h0
      rw [hMv0, map_zero] at hMv_col
      rcases hv_ne with h | h | h
      · exact h (congrFun hMv_col.symm 0)
      · exact h (congrFun hMv_col.symm 1)
      · exact h (congrFun hMv_col.symm 2)
    have hMv_rk : 3 ≤ (Mv : Matrix (Fin 3) (Fin 3) (ZMod 2)).rank :=
      hdE.trans (minRankDist_le_rank_of_mem Mv.2 hMv_ne)
    have hMv_val : (Mv : Matrix (Fin 3) (Fin 3) (ZMod 2)) =
        v0 • f8Col0_e0_for c0 c1 c2 c3 (f₀ 0) +
          v1 • f8DPrimeCol0_e1 (f₁ 0) + v2 • f8DPrimeCol0_e2 (f₂ 0) := by
      change v0 • (f8GabidulinExplicit f₀ + d₀ • f8ReducedB c0 c1 c2 c3) +
        v1 • (f8GabidulinExplicit f₁ + d₁ • f8ReducedB c0 c1 c2 c3) +
        v2 • (f8GabidulinExplicit f₂ + d₂ • f8ReducedB c0 c1 c2 c3) = _
      rw [hEq₀, hEq₁, hEq₂]
    rw [f8Det3_eq_det, ← hMv_val] at hdet0
    exact det_ne_zero_of_rank_ge_three hMv_rk hdet0

/-- **Example 13 (Universal Subcode Distance)**: for every
$A' \in \mathbb{F}_2^{3 \times 3} \setminus \mathcal{C}$,
$\alpha_3(\mathcal{C}_0' \oplus \langle A' \rangle_{\mathbb{F}_2}) = 2$. -/
theorem subcodeDist_f8CodeC0Prime_sup_eq_two
    (A' : Matrix (Fin 3) (Fin 3) (ZMod 2)) (hA' : A' ∉ f8GabidulinC) :
    subcodeDist (f8CodeC0Prime ⊔ Submodule.span (ZMod 2) {A'}) 3 = 2 := by
  have hκn : 2 ≤ Fintype.card (Fin 3) := by simp
  have hAR := f8CodeC0Prime_sup_inAddRemove A' hA'
  rw [f8GabidulinC_def] at hAR
  have hcases :
      subcodeDist (f8CodeC0Prime ⊔ Submodule.span (ZMod 2) {A'}) 3 = 3 ∨
      subcodeDist (f8CodeC0Prime ⊔ Submodule.span (ZMod 2) {A'}) 3 = 2 := by
    simpa using cor_blocks_exceptional f8Basis f8Basis_linearIndependent hκn
      (by simp : 1 < Fintype.card (Fin 3)) hAR
      (a := 1) (t := 3) (by decide) (by simp) (by simp) (by simp)
  rcases hcases with h3 | h2
  · exfalso
    rcases hAR with ⟨d⟩
    have hdim :
        Module.finrank (ZMod 2) ↥(f8CodeC0Prime ⊔ Submodule.span (ZMod 2) {A'}) = 6 := by
      rw [d.finrank_D, ← f8GabidulinC_def, finrank_f8GabidulinC]
    have hle :
        3 ≤ Module.finrank (ZMod 2) ↥(f8CodeC0Prime ⊔ Submodule.span (ZMod 2) {A'}) := by
      omega
    obtain ⟨E, hED, hdimE, hdE⟩ :=
      exists_subcode_finrank_eq_and_minRankDist_eq_subcodeDist hle
    exact no_three_dim_dist_three_subcode_in_f8CodeC0Prime_sup A' hA'
      ⟨E, hED, hdimE, by omega⟩
  · exact h2

/-! ### 5. Explicit Non-Vacuity Witness for Proposition 11 -/

/-- Explicit non-vacuity witness for Proposition 11 over
$\mathbb{F}_8/\mathbb{F}_2$ with $(m, n, \kappa) = (3, 3, 2)$,
$\mathcal{C}_0 = \Psi_\gamma(\mathrm{Gab}(g, 1))$, and
$\mathcal{A} = \langle E_{0,0}, E_{1,0}, E_{2,0} \rangle_{\mathbb{F}_2}$: verifies both
hypotheses $\dim_{\mathbb{F}_2}(\mathcal{A}) = 3$ and $\mathcal{A} \cap \mathcal{C} = \{0\}$ and
instantiates `prop_fqm_removal_subcodeDist`, `prop_fqm_removal_minRankDist`, and
`prop_fqm_removal_isMRD_iff`. -/
theorem prop_fqm_removal_witness_f8 :
    Module.finrank (ZMod 2) f8Col0Subspace = Fintype.card (Fin 3) ∧
    Disjoint f8Col0Subspace (matrixGabidulinCode f8Basis f8Basis 2) ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ Fintype.card (Fin 3) * 1 →
      subcodeDist (matrixGabidulinCode f8Basis f8Basis 1 ⊔ f8Col0Subspace) i =
        Fintype.card (Fin 3) - (i + Fintype.card (Fin 3) - 1) / Fintype.card (Fin 3) + 1) ∧
    (RankMetric.minRankDist
        ((matrixGabidulinCode f8Basis f8Basis 1 ⊔ f8Col0Subspace :
          Submodule (ZMod 2) (Matrix (Fin 3) (Fin 3) (ZMod 2))) :
          Set (Matrix (Fin 3) (Fin 3) (ZMod 2))) =
        subspaceRankDeltaNat f8Col0Subspace (matrixGabidulinCode f8Basis f8Basis 1) ∧
      subspaceRankDeltaNat f8Col0Subspace (matrixGabidulinCode f8Basis f8Basis 1) ≤
        Fintype.card (Fin 3) - 2 + 1) ∧
    (IsMRD (matrixGabidulinCode f8Basis f8Basis 1 ⊔ f8Col0Subspace) ↔
      subspaceRankDeltaNat f8Col0Subspace (matrixGabidulinCode f8Basis f8Basis 1) =
        Fintype.card (Fin 3) - 2 + 1) := by
  have hdimA : Module.finrank (ZMod 2) f8Col0Subspace = Fintype.card (Fin 3) := by
    rw [finrank_f8Col0Subspace, Fintype.card_fin]
  have hdisj : Disjoint f8Col0Subspace (matrixGabidulinCode f8Basis f8Basis 2) := by
    rw [← f8GabidulinC_def]
    exact disjoint_f8Col0Subspace_f8GabidulinC
  refine ⟨hdimA, hdisj, ?_, ?_, ?_⟩
  · intro i hi hi_le
    exact prop_fqm_removal_subcodeDist f8Basis f8Basis_linearIndependent
      (κ := 2) (by decide) (by simp) hi hi_le
  · exact prop_fqm_removal_minRankDist f8Basis f8Basis_linearIndependent
      (κ := 2) (by decide) (by simp) hdimA hdisj
  · exact prop_fqm_removal_isMRD_iff f8Basis f8Basis_linearIndependent
      (κ := 2) (by decide) (by simp) hdimA hdisj

/-- Concrete invariant values for the Proposition 11 witness code
$\mathcal{D}_{\mathrm{col}} = \Psi_\gamma(\mathrm{Gab}(g, 1)) \oplus \mathcal{A}$:
$\alpha_1 = \alpha_2 = \alpha_3 = 3$, $d(\mathcal{D}_{\mathrm{col}}) =
\Delta_{\mathbb{N}}(\mathcal{A}, \mathcal{C}_0) = 1$, and $\mathcal{D}_{\mathrm{col}}$ is not
MRD. -/
theorem prop_fqm_removal_witness_f8_values :
    subcodeDist (matrixGabidulinCode f8Basis f8Basis 1 ⊔ f8Col0Subspace) 1 = 3 ∧
    subcodeDist (matrixGabidulinCode f8Basis f8Basis 1 ⊔ f8Col0Subspace) 2 = 3 ∧
    subcodeDist (matrixGabidulinCode f8Basis f8Basis 1 ⊔ f8Col0Subspace) 3 = 3 ∧
    RankMetric.minRankDist
      ((matrixGabidulinCode f8Basis f8Basis 1 ⊔ f8Col0Subspace :
        Submodule (ZMod 2) (Matrix (Fin 3) (Fin 3) (ZMod 2))) :
        Set (Matrix (Fin 3) (Fin 3) (ZMod 2))) = 1 ∧
    subspaceRankDeltaNat f8Col0Subspace (matrixGabidulinCode f8Basis f8Basis 1) = 1 ∧
    ¬ IsMRD (matrixGabidulinCode f8Basis f8Basis 1 ⊔ f8Col0Subspace) := by
  obtain ⟨_, _, hsub, ⟨hd_eq, _⟩, hmrd⟩ := prop_fqm_removal_witness_f8
  have h1 : subcodeDist (matrixGabidulinCode f8Basis f8Basis 1 ⊔ f8Col0Subspace) 1 = 3 := by
    simpa using hsub 1 (by decide) (by simp)
  have h2 : subcodeDist (matrixGabidulinCode f8Basis f8Basis 1 ⊔ f8Col0Subspace) 2 = 3 := by
    simpa using hsub 2 (by decide) (by simp)
  have h3 : subcodeDist (matrixGabidulinCode f8Basis f8Basis 1 ⊔ f8Col0Subspace) 3 = 3 := by
    simpa using hsub 3 (by decide) (by simp)
  have hE11_mem :
      f8E11 ∈ (matrixGabidulinCode f8Basis f8Basis 1 ⊔ f8Col0Subspace :
        Submodule (ZMod 2) (Matrix (Fin 3) (Fin 3) (ZMod 2))) :=
    Submodule.mem_sup_right (Submodule.subset_span ⟨0, f8Col0Mat_zero⟩)
  have hD_ne :
      (matrixGabidulinCode f8Basis f8Basis 1 ⊔ f8Col0Subspace :
        Submodule (ZMod 2) (Matrix (Fin 3) (Fin 3) (ZMod 2))) ≠ ⊥ := by
    intro hbot
    rw [hbot, Submodule.mem_bot] at hE11_mem
    exact f8E11_ne_zero hE11_mem
  have hd1 :
      RankMetric.minRankDist
        ((matrixGabidulinCode f8Basis f8Basis 1 ⊔ f8Col0Subspace :
          Submodule (ZMod 2) (Matrix (Fin 3) (Fin 3) (ZMod 2))) :
          Set (Matrix (Fin 3) (Fin 3) (ZMod 2))) = 1 := by
    apply le_antisymm
    · exact (minRankDist_le_rank_of_mem hE11_mem f8E11_ne_zero).trans_eq rank_f8E11
    · exact minRankDist_pos_of_ne_bot hD_ne
  have hΔ1 : subspaceRankDeltaNat f8Col0Subspace (matrixGabidulinCode f8Basis f8Basis 1) = 1 := by
    simpa [hd1] using hd_eq.symm
  have hnotMRD : ¬ IsMRD (matrixGabidulinCode f8Basis f8Basis 1 ⊔ f8Col0Subspace) := by
    rw [hmrd]
    simp [hΔ1]
  exact ⟨h1, h2, h3, hd1, hΔ1, hnotMRD⟩

end Papers.arxiv_2610_03460
