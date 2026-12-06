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

public import PaperLib.InformationTheory.Coding.Gabidulin
public import Mathlib.RingTheory.Trace.Basic
import PaperLib.FieldTheory.Finite.NormalBasis
import Mathlib.FieldTheory.Finite.Basic

/-!
# Delsarte Dual of Matrix Gabidulin Codes and Finite-Field Extension Bases

This module proves two foundational results used in Section 5 of
*"Code distances of matrix rank-metric codes under Add-and-Remove transformations"*
(`arXiv:2610.03460v1`) by Gianira N. Alfarano, Rakhi Pratihar, and Adrien Vinçotte:

1. **Delsarte dual of a matrix Gabidulin code**: for any finite field $F$, finite extension
   $E / F$ with basis $\gamma : m \to E$, and $F$-linearly independent evaluation vector
   $g : n \to E$, the Delsarte dual of the matrix Gabidulin code
   $\Psi_\gamma(\mathrm{Gab}(g, \kappa))$ is again a matrix Gabidulin code
   $\Psi_{\gamma^*}(\mathrm{Gab}(h, |n| - \kappa))$ with respect to the trace-dual basis
   $\gamma^*$ of $\gamma$ (`exists_delsarteDual_matrixGabidulinCode`,
   `delsarteDual_matrixGabidulinCode_traceDual`,
   `exists_delsarteDual_matrixGabidulinCode_eq`, and
   `delsarteDual_matrixGabidulinCode_minRankDist_and_isMRD`).
2. **Existence of a degree-$|m|$ finite field extension** (`exists_finiteField_extension_basis`):
   for every finite field $F$ and nonempty finite index type $m$, there exists a finite field
   extension $E / F$ admitting an $F$-basis indexed by $m$.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_03460

open Module Matrix RankMetric

/-! ### Trace-Dual Bases and Delsarte Duality of Matrix Expansions -/

section TraceDualExpansion

variable {m n F E : Type*} [Field F] [Field E] [Algebra F E]

/-- If $\gamma$ and $\gamma^*$ are trace-dual $F$-bases of $E$, then the trace map
$\mathrm{Tr}_{E/F}$ is nondegenerate in the sense that
$(\forall c \in E,\ \mathrm{Tr}_{E/F}(c u) = 0) \iff u = 0$. -/
private lemma trace_mul_eq_zero_iff_of_traceDual [DecidableEq m]
    {γ γStar : Module.Basis m F E}
    (hdual : ∀ i j : m, Algebra.trace F E (γ i * γStar j) = if i = j then 1 else 0)
    {u : E} :
    (∀ c : E, Algebra.trace F E (c * u) = 0) ↔ u = 0 := by
  constructor
  · intro h
    by_contra hu
    have hm : Nonempty m := by
      by_contra hempty
      have : IsEmpty m := not_nonempty_iff.mp hempty
      have h1 : (1 : E) = 0 := by
        rw [← γ.repr.symm_apply_apply (1 : E), Subsingleton.elim (γ.repr 1) 0, map_zero]
      exact one_ne_zero h1
    obtain ⟨i₀⟩ := hm
    have h1 := h (γ i₀ * γStar i₀ * u⁻¹)
    rw [mul_assoc, inv_mul_cancel₀ hu, mul_one, hdual i₀ i₀] at h1
    simp at h1
  · rintro rfl c
    simp

variable [Fintype m] [Fintype n]

/-- For a pair of trace-dual $F$-bases $\gamma, \gamma^*$ of $E$, the trace inner product of the
coordinate matrices $M_\gamma(x)$ and $M_{\gamma^*}(y)$ equals
$\sum_{j \in n} \mathrm{Tr}_{E/F}(x_j y_j)$. -/
theorem traceInner_basisCoordMatrix_of_traceDual [DecidableEq m]
    {γ γStar : Module.Basis m F E}
    (hdual : ∀ i j : m, Algebra.trace F E (γ i * γStar j) = if i = j then 1 else 0)
    (x y : n → E) :
    traceInner (basisCoordMatrix γ x) (basisCoordMatrix γStar y) =
      ∑ j : n, Algebra.trace F E (x j * y j) := by
  rw [traceInner_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hx : x j = ∑ r : m, γ.repr (x j) r • γ r := (γ.sum_repr (x j)).symm
  have hy : y j = ∑ s : m, γStar.repr (y j) s • γStar s := (γStar.sum_repr (y j)).symm
  conv_rhs => rw [hx, hy]
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum, map_sum, basisCoordMatrix_apply, basisCoordMatrix_apply]
  have hterm : ∀ s : m,
      Algebra.trace F E ((γ.repr (x j) r • γ r) * (γStar.repr (y j) s • γStar s)) =
        if r = s then γ.repr (x j) r * γStar.repr (y j) s else 0 := by
    intro s
    rw [smul_mul_smul_comm, map_smul, hdual r s, smul_eq_mul]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun s _ ↦ hterm s]
  simp

/-- For any $E$-linear code $C \le E^n$ and trace-dual $F$-bases $\gamma, \gamma^*$ of $E$, the
Delsarte dual of the matrix expansion $M_\gamma(C)$ equals the matrix expansion
$M_{\gamma^*}(C^\perp)$ of the Euclidean dual of $C$. -/
theorem delsarteDual_map_basisCoordMatrixLinearEquiv [DecidableEq m]
    {γ γStar : Module.Basis m F E}
    (hdual : ∀ i j : m, Algebra.trace F E (γ i * γStar j) = if i = j then 1 else 0)
    (C : Submodule E (n → E)) :
    delsarteDual
        ((C.restrictScalars F).map (basisCoordMatrixLinearEquiv γ).toLinearMap) =
      ((C.euclideanDual).restrictScalars F).map
        (basisCoordMatrixLinearEquiv γStar).toLinearMap := by
  ext Y
  set y : n → E := (basisCoordMatrixLinearEquiv γStar).symm Y
  have hY : Y = basisCoordMatrix γStar y :=
    ((basisCoordMatrixLinearEquiv γStar).apply_symm_apply Y).symm
  rw [mem_delsarteDual_iff, Submodule.mem_map]
  constructor
  · intro h
    refine ⟨y, ?_, ?_⟩
    · change y ∈ C.euclideanDual
      rw [Submodule.mem_euclideanDual]
      intro x hx
      rw [← trace_mul_eq_zero_iff_of_traceDual hdual]
      intro c
      have hcx : c • x ∈ C := C.smul_mem c hx
      have hX : basisCoordMatrix γ (c • x) ∈
          (C.restrictScalars F).map (basisCoordMatrixLinearEquiv γ).toLinearMap :=
        ⟨c • x, hcx, rfl⟩
      have htr := h (basisCoordMatrix γ (c • x)) hX
      rw [hY, traceInner_basisCoordMatrix_of_traceDual hdual] at htr
      have hsum : ∑ j : n, Algebra.trace F E ((c • x) j * y j) =
          Algebra.trace F E (c * (x ⬝ᵥ y)) := by
        rw [← map_sum]
        congr 1
        simp [dotProduct, mul_assoc, Finset.mul_sum]
      rwa [hsum] at htr
    · exact hY.symm
  · rintro ⟨y', hy', hEq⟩
    have hy'eq : y' = y := by
      apply (basisCoordMatrixLinearEquiv γStar).injective
      simpa [y] using hEq
    subst hy'eq
    rintro X ⟨x, hx, rfl⟩
    change traceInner (basisCoordMatrix γ x) Y = 0
    rw [hY, traceInner_basisCoordMatrix_of_traceDual hdual, ← map_sum]
    have hdot : x ⬝ᵥ y = 0 := (Submodule.mem_euclideanDual.mp hy') x hx
    change Algebra.trace F E (x ⬝ᵥ y) = 0
    rw [hdot, map_zero]

end TraceDualExpansion

/-! ### Euclidean Dual of Vector Gabidulin Codes -/

section EuclideanDualGabidulin

variable {n F E : Type*} [Fintype n] [Field F] [Fintype F] [Field E] [Algebra F E]

/-- Evaluation of `qPolyEval` expressed via powers of an $F$-algebra equivalence extending the
$F$-Frobenius endomorphism. -/
private lemma qPolyEval_eq_sum_algEquiv_pow {e : E ≃ₐ[F] E}
    (he : ∀ x : E, e x = x ^ Fintype.card F) {κ : ℕ} (f : Fin κ → E) (x : E) :
    qPolyEval F f x = ∑ i : Fin κ, f i * (e ^ (i : ℕ)) x := by
  rw [qPolyEval_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  have hpow : ∀ k : ℕ, (e ^ k) x = x ^ (Fintype.card F ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, he, ← pow_mul, ← pow_succ]
  exact (hpow i.1).symm

omit [Fintype F] in
/-- Powers of an algebra equivalence and its inverse cancel on elements. -/
private lemma algEquiv_pow_symm_pow_apply (e : E ≃ₐ[F] E) (k : ℕ) (x : E) :
    (e ^ k) ((e.symm ^ k) x) = x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.apply_symm_apply, ih]

/-- The Euclidean dual of a vector Gabidulin code $\mathrm{Gab}(g, \kappa) \le E^n$ is again a
vector Gabidulin code $\mathrm{Gab}(h, |n| - \kappa)$ for an $F$-linearly independent vector
$h : n \to E$. -/
theorem exists_euclideanDual_gabidulinCode_eq [FiniteDimensional F E]
    {g : n → E} (hg : LinearIndependent F g) {κ : ℕ} (hκn : κ ≤ Fintype.card n) :
    ∃ h : n → E, LinearIndependent F h ∧
      (gabidulinCode F g κ).euclideanDual = gabidulinCode F h (Fintype.card n - κ) := by
  by_cases hκ0 : κ = 0
  · subst hκ0
    refine ⟨g, hg, ?_⟩
    have hbot : gabidulinCode F g 0 = ⊥ := by
      rw [← Submodule.finrank_eq_zero, finrank_gabidulinCode hg (Nat.zero_le _)]
    have htop : gabidulinCode F g (Fintype.card n) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_gabidulinCode hg le_rfl, Module.finrank_pi]
    rw [hbot, Submodule.euclideanDual_bot_eq_top, Nat.sub_zero, htop]
  · by_cases hκtop : κ = Fintype.card n
    · subst hκtop
      refine ⟨g, hg, ?_⟩
      have htop : gabidulinCode F g (Fintype.card n) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_gabidulinCode hg le_rfl, Module.finrank_pi]
      have hbot : gabidulinCode F g 0 = ⊥ := by
        rw [← Submodule.finrank_eq_zero, finrank_gabidulinCode hg (Nat.zero_le _)]
      rw [htop, Submodule.euclideanDual_top_eq_bot, Nat.sub_self, hbot]
    · have hκ_pos : 1 ≤ κ := Nat.pos_of_ne_zero hκ0
      have hκ_lt : κ < Fintype.card n := lt_of_le_of_ne hκn hκtop
      have hn_ge2 : 2 ≤ Fintype.card n := by omega
      set C₁ : Submodule E (n → E) := gabidulinCode F g (Fintype.card n - 1)
      have hdimC₁ : Module.finrank E C₁ = Fintype.card n - 1 :=
        finrank_gabidulinCode hg (Nat.sub_le _ _)
      have hdimDual₁ : Module.finrank E C₁.euclideanDual = 1 := by
        have hadd := Submodule.finrank_add_finrank_euclideanDual C₁
        omega
      have hDual₁_ne : C₁.euclideanDual ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot] at hdimDual₁
        omega
      obtain ⟨h₀, hh₀_mem, hh₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hDual₁_ne
      have hspan_eq : Submodule.span E ({h₀} : Set (n → E)) = C₁.euclideanDual := by
        apply Submodule.eq_of_le_of_finrank_eq
        · rwa [Submodule.span_singleton_le_iff_mem]
        · rw [finrank_span_singleton hh₀_ne, hdimDual₁]
      have hh₀_indep : LinearIndependent F h₀ := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        by_contra hne
        push Not at hne
        obtain ⟨j₀, hj₀⟩ := hne
        let v : n → E := fun j ↦ algebraMap F E (c j)
        have hv_ne : v ≠ 0 := by
          intro hv0
          have h0 : algebraMap F E (c j₀) = 0 := congr_fun hv0 j₀
          exact hj₀ ((map_eq_zero_iff (algebraMap F E) (algebraMap F E).injective).mp h0)
        have hv_dot : h₀ ⬝ᵥ v = 0 := by
          change ∑ j : n, h₀ j * algebraMap F E (c j) = 0
          have hcomm : ∑ j : n, h₀ j * algebraMap F E (c j) = ∑ j : n, c j • h₀ j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Algebra.smul_def, mul_comm]
          rw [hcomm, hc]
        have hv_mem_dual : v ∈ (Submodule.span E ({h₀} : Set (n → E))).euclideanDual := by
          rw [Submodule.mem_euclideanDual_span]
          rintro x rfl
          exact hv_dot
        have hv_mem_C₁ : v ∈ C₁ := by
          rw [hspan_eq, Submodule.euclideanDual_euclideanDual] at hv_mem_dual
          exact hv_mem_dual
        obtain ⟨f, hf_eq⟩ := hv_mem_C₁
        have hf_ne : f ≠ 0 := by
          rintro rfl
          exact hv_ne (by simpa using hf_eq.symm)
        have hwt_ge : 2 ≤ vectorRankWeight F v := by
          have h := le_vectorRankWeight_gabidulinEvalMap hg (by omega : 1 ≤ Fintype.card n - 1)
            (Nat.sub_le _ _) hf_ne
          rw [hf_eq] at h
          omega
        have hwt_le : vectorRankWeight F v ≤ 1 := by
          rw [vectorRankWeight_def]
          have hle : Submodule.span F (Set.range v) ≤ Submodule.span F ({(1 : E)} : Set E) := by
            rw [Submodule.span_le]
            rintro _ ⟨j, rfl⟩
            change algebraMap F E (c j) ∈ Submodule.span F ({(1 : E)} : Set E)
            rw [Submodule.mem_span_singleton]
            exact ⟨c j, by simp [Algebra.smul_def]⟩
          calc Module.finrank F (Submodule.span F (Set.range v))
            _ ≤ Module.finrank F (Submodule.span F ({(1 : E)} : Set E)) :=
              Submodule.finrank_mono hle
            _ = 1 := finrank_span_singleton one_ne_zero
        omega
      have : Finite E := Module.finite_of_finite F
      let σ : E →ₐ[F] E := FiniteField.frobeniusAlgHom F E
      have hσ_bij : Function.Bijective σ :=
        Finite.injective_iff_bijective.mp σ.toRingHom.injective
      let e : E ≃ₐ[F] E := AlgEquiv.ofBijective σ hσ_bij
      have he_apply : ∀ x : E, e x = x ^ Fintype.card F := fun x ↦
        FiniteField.frobeniusAlgHom_apply F E x
      set d : ℕ := Fintype.card n - κ - 1
      let h : n → E := fun j ↦ (e.symm ^ d) (h₀ j)
      have hh_indep : LinearIndependent F h :=
        hh₀_indep.map' (e.symm ^ d).toLinearMap (LinearMap.ker_eq_bot.mpr (e.symm ^ d).injective)
      refine ⟨h, hh_indep, ?_⟩
      have hle : gabidulinCode F h (Fintype.card n - κ) ≤ (gabidulinCode F g κ).euclideanDual := by
        rintro y ⟨f₂, rfl⟩
        rw [Submodule.mem_euclideanDual]
        rintro x ⟨f₁, rfl⟩
        have hpair : ∀ (i : Fin κ) (t : Fin (Fintype.card n - κ)),
            ∑ j : n, (e ^ (i : ℕ)) (g j) * (e ^ (t : ℕ)) (h j) = 0 := by
          intro i t
          set r : ℕ := d - t.1
          have htr : r + t.1 = d := by omega
          have hlt : r + i.1 < Fintype.card n - 1 := by omega
          apply (e ^ r).injective
          rw [map_zero, map_sum]
          have hterm : ∀ j : n,
              (e ^ r) ((e ^ (i : ℕ)) (g j) * (e ^ (t : ℕ)) (h j)) =
                (e ^ (r + i.1)) (g j) * h₀ j := by
            intro j
            rw [map_mul, ← AlgEquiv.mul_apply, ← pow_add, ← AlgEquiv.mul_apply, ← pow_add, htr]
            congr 1
            exact algEquiv_pow_symm_pow_apply e d (h₀ j)
          simp_rw [hterm]
          let idx : Fin (Fintype.card n - 1) := ⟨r + i.1, hlt⟩
          have hmemC₁ : (fun j : n ↦ (e ^ (r + i.1)) (g j)) ∈ C₁ := by
            refine ⟨Pi.single idx (1 : E), ?_⟩
            ext j
            rw [gabidulinEvalMap_apply, qPolyEval_eq_sum_algEquiv_pow he_apply]
            simp [idx, Pi.single_apply]
          exact (Submodule.mem_euclideanDual.mp hh₀_mem) _ hmemC₁
        change ∑ j : n, gabidulinEvalMap F g κ f₁ j *
            gabidulinEvalMap F h (Fintype.card n - κ) f₂ j = 0
        simp_rw [gabidulinEvalMap_apply, qPolyEval_eq_sum_algEquiv_pow he_apply,
          Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        have hfactor : ∑ j : n, f₁ i * (e ^ (i : ℕ)) (g j) * (f₂ t * (e ^ (t : ℕ)) (h j)) =
            (f₁ i * f₂ t) * ∑ j : n, (e ^ (i : ℕ)) (g j) * (e ^ (t : ℕ)) (h j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hfactor, hpair i t, mul_zero]
      apply (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
      rw [finrank_gabidulinCode hh_indep (Nat.sub_le _ _)]
      have hadd := Submodule.finrank_add_finrank_euclideanDual (gabidulinCode F g κ)
      rw [finrank_gabidulinCode hg hκn] at hadd
      omega

end EuclideanDualGabidulin

/-! ### Delsarte Dual of Matrix Gabidulin Codes -/

section DelsarteDualMatrixGabidulin

variable {m n F E : Type*} [Fintype m] [Fintype n] [Field F] [Fintype F] [Field E] [Algebra F E]

/-- Section 5: given any trace-dual basis $\gamma^*$ of $\gamma$, the Delsarte dual of the matrix
Gabidulin code $\Psi_\gamma(\mathrm{Gab}(g, \kappa))$ is $\Psi_{\gamma^*}(\mathrm{Gab}(h, |n| -
\kappa))$ for some $F$-linearly independent vector $h : n \to E$. -/
theorem exists_delsarteDual_matrixGabidulinCode_of_traceDual [DecidableEq m]
    {γ γStar : Module.Basis m F E}
    (hdual : ∀ i j : m, Algebra.trace F E (γ i * γStar j) = if i = j then 1 else 0)
    {g : n → E} (hg : LinearIndependent F g) {κ : ℕ} (hκn : κ ≤ Fintype.card n) :
    ∃ h : n → E, LinearIndependent F h ∧
      delsarteDual (matrixGabidulinCode γ g κ) =
        matrixGabidulinCode γStar h (Fintype.card n - κ) := by
  have : FiniteDimensional F E := Module.Finite.of_basis γ
  obtain ⟨h, hh, heuc⟩ := exists_euclideanDual_gabidulinCode_eq hg hκn
  refine ⟨h, hh, ?_⟩
  rw [matrixGabidulinCode_def, delsarteDual_map_basisCoordMatrixLinearEquiv hdual, heuc,
    ← matrixGabidulinCode_def]

/-- Section 5: the Delsarte dual of a matrix Gabidulin code
$\Psi_\gamma(\mathrm{Gab}(g, \kappa))$ is a matrix Gabidulin code
$\Psi_{\gamma^*}(\mathrm{Gab}(h, |n| - \kappa))$ with respect to Mathlib's trace-dual basis
`γ.traceDual`. -/
theorem delsarteDual_matrixGabidulinCode_traceDual [DecidableEq m]
    [FiniteDimensional F E] [Algebra.IsSeparable F E]
    (γ : Module.Basis m F E) {g : n → E} (hg : LinearIndependent F g)
    {κ : ℕ} (hκn : κ ≤ Fintype.card n) :
    ∃ h : n → E, LinearIndependent F h ∧
      delsarteDual (matrixGabidulinCode γ g κ) =
        matrixGabidulinCode γ.traceDual h (Fintype.card n - κ) :=
  exists_delsarteDual_matrixGabidulinCode_of_traceDual γ.trace_mul_traceDual hg hκn

/-- Section 5: the Delsarte dual of a matrix Gabidulin code
$\Psi_\gamma(\mathrm{Gab}(g, \kappa))$ is a matrix Gabidulin code
$\Psi_{\gamma^*}(\mathrm{Gab}(h, |n| - \kappa))$ for a trace-dual basis $\gamma^*$ of $\gamma$
and an $F$-linearly independent vector $h : n \to E$ (without requiring callers to supply
`[FiniteDimensional F E]` or `[Algebra.IsSeparable F E]`). -/
theorem exists_delsarteDual_matrixGabidulinCode [DecidableEq m]
    (γ : Module.Basis m F E) {g : n → E} (hg : LinearIndependent F g)
    {κ : ℕ} (hκn : κ ≤ Fintype.card n) :
    ∃ (γStar : Module.Basis m F E) (h : n → E),
      (∀ i j : m, Algebra.trace F E (γ i * γStar j) = if i = j then 1 else 0) ∧
      LinearIndependent F h ∧
      delsarteDual (matrixGabidulinCode γ g κ) =
        matrixGabidulinCode γStar h (Fintype.card n - κ) := by
  have : FiniteDimensional F E := Module.Finite.of_basis γ
  obtain ⟨h, hh, hEq⟩ := delsarteDual_matrixGabidulinCode_traceDual γ hg hκn
  exact ⟨γ.traceDual, h, γ.trace_mul_traceDual, hh, hEq⟩

/-- Section 5 (basis-existence form without `[DecidableEq m]`): the Delsarte dual of a matrix
Gabidulin code $\Psi_\gamma(\mathrm{Gab}(g, \kappa))$ is a matrix Gabidulin code
$\Psi_{\gamma^*}(\mathrm{Gab}(h, |n| - \kappa))$. -/
theorem exists_delsarteDual_matrixGabidulinCode_eq
    (γ : Module.Basis m F E) {g : n → E} (hg : LinearIndependent F g)
    {κ : ℕ} (hκn : κ ≤ Fintype.card n) :
    ∃ (γStar : Module.Basis m F E) (h : n → E),
      LinearIndependent F h ∧
      delsarteDual (matrixGabidulinCode γ g κ) =
        matrixGabidulinCode γStar h (Fintype.card n - κ) := by
  classical
  obtain ⟨γStar, h, -, hh, hEq⟩ := exists_delsarteDual_matrixGabidulinCode γ hg hκn
  exact ⟨γStar, h, hh, hEq⟩

/-- Section 5: the Delsarte dual of a matrix Gabidulin code
$\Psi_\gamma(\mathrm{Gab}(g, \kappa))$ ($\kappa < |n|$) has minimum rank distance $\kappa + 1$
and is an MRD code. -/
theorem delsarteDual_matrixGabidulinCode_minRankDist_and_isMRD
    (γ : Module.Basis m F E) {g : n → E} (hg : LinearIndependent F g)
    {κ : ℕ} (hκn : κ < Fintype.card n) :
    minRankDist (delsarteDual (matrixGabidulinCode γ g κ) : Set (Matrix m n F)) = κ + 1 ∧
      IsMRD (delsarteDual (matrixGabidulinCode γ g κ)) := by
  obtain ⟨γStar, h, hh, hEq⟩ := exists_delsarteDual_matrixGabidulinCode_eq γ hg hκn.le
  rw [hEq]
  have h1 : 1 ≤ Fintype.card n - κ := by omega
  have h2 : Fintype.card n - κ ≤ Fintype.card n := Nat.sub_le _ _
  refine ⟨?_, isMRD_matrixGabidulinCode γStar hh h1 h2⟩
  rw [minRankDist_matrixGabidulinCode γStar hh h1 h2]
  omega

end DelsarteDualMatrixGabidulin

/-! ### Existence of a Degree-$|m|$ Finite-Field Extension -/

section FiniteFieldExtension

universe u v

/-- For every finite field $F$ and nonempty finite index type $m$, there exists a finite field
extension $E / F$ admitting an $F$-basis indexed by $m$. -/
theorem exists_finiteField_extension_basis (m : Type u) (F : Type v) [Finite m] [Nonempty m]
    [Field F] [Finite F] :
    ∃ (E : Type v) (_ : Field E) (_ : Fintype E) (_ : Algebra F E),
      Nonempty (Module.Basis m F E) := by
  classical
  have : Fintype m := Fintype.ofFinite m
  obtain ⟨E, _, _, _, hfinrank⟩ :=
    FiniteField.exists_finiteField_extension F (n := Fintype.card m) Fintype.card_pos
  have : Module.Finite F E := Module.Finite.of_finite
  exact ⟨E, inferInstance, inferInstance, inferInstance,
    ⟨((Module.finBasis F E).reindex (finCongr hfinrank)).reindex (Fintype.equivFin m).symm⟩⟩

end FiniteFieldExtension

end Papers.arxiv_2610_03460
