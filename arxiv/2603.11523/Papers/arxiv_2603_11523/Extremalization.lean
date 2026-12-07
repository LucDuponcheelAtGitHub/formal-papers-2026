module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingen Pan, "Strict Optimality of Frequency
   and Distribution Estimation Under Local Differential Privacy", arXiv:2603.11523 (v2),
   https://arxiv.org/abs/2603.11523v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_11523.Configurations

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constructive Extremalization of LDP Mechanisms (`arXiv:2603.11523v2`)

This module formalizes the extremalization theorem in Section 2.4 (`usenix.tex:269-278`) of Mingen
Pan, *"Strict Optimality of Frequency and Distribution Estimation Under Local Differential Privacy"*
(`arXiv:2603.11523v2`):

## Main declarations
- `extremalAlphabetEquiv`, `extremalizeProj`, `extremalizeBaseProb`, `extremalizeSupportMat`,
  `extremalizeCollapseMat`, `extremalizePerturb`, `extremalizeRecon`, `extremalizeEstimator`.
- `extremalization_exists`: constructive Kairouz–Oh–Viswanath decomposition of any $\varepsilon$-LDP
  mechanism $M : \mathrm{Fin}\,d \to \mathrm{Fin}\,m$ ($d \ge 1, \varepsilon \ge 0$) into an
  extremal $\varepsilon$-LDP perturbation matrix $P_{\mathrm{ext}}$ with $R P_{\mathrm{ext}} = P$.
- `extremalizeEstimator_preserves_risks`: lifting any estimator via `extremalizeProj` preserves
  expectations, pointwise $L_1$/$L_2$ losses, and worst-case $\mathcal{L}_1$/$\mathcal{L}_2$ losses.

## Source correspondence
- `usenix.tex` lines 269–278 (`arXiv:2603.11523v2`).

## Formalization Notes
None.
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Convexity TauCeti.Probability

namespace Papers.arxiv_2603_11523

section Extremalization

variable {d m n : ℕ}

private noncomputable def extremalVertexCoeff (ε : ℝ) (v : Fin d → Bool) (r : Fin d → ℝ) : ℝ :=
  ∏ x : Fin d,
    if v x then (r x - 1) / (Real.exp ε - 1) else (Real.exp ε - r x) / (Real.exp ε - 1)

private lemma extremalVertexCoeff_nonneg {ε : ℝ} (hε : 0 < ε) (v : Fin d → Bool)
    {r : Fin d → ℝ} (hr : ∀ x, 1 ≤ r x ∧ r x ≤ Real.exp ε) :
    0 ≤ extremalVertexCoeff ε v r := by
  have hexp_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  refine Finset.prod_nonneg fun x _ ↦ ?_
  by_cases hv : v x = true
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hv h]
    exact div_nonneg (sub_nonneg.mpr (hr x).1) hexp_pos.le
  · simp only [hv]
    exact div_nonneg (sub_nonneg.mpr (hr x).2) hexp_pos.le

private lemma sum_extremalVertexCoeff_mul_vertex {ε : ℝ} (hε : 0 < ε) (r : Fin d → ℝ)
    (x₀ : Fin d) :
    ∑ v : Fin d → Bool,
      extremalVertexCoeff ε v r * (if v x₀ then Real.exp ε else 1) = r x₀ := by
  have hexp_ne : Real.exp ε - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)).ne'
  let f : Fin d → Bool → ℝ := fun x b ↦
    if b then (r x - 1) / (Real.exp ε - 1) else (Real.exp ε - r x) / (Real.exp ε - 1)
  have hprod : ∀ v : Fin d → Bool,
      extremalVertexCoeff ε v r * (if v x₀ then Real.exp ε else 1) =
        ∏ x : Fin d,
          if x = x₀ then (if v x then Real.exp ε else 1) * f x (v x) else f x (v x) :=
    fun v ↦ by
      have hite : (if v x₀ then Real.exp ε else 1) =
          ∏ x : Fin d, if x = x₀ then (if v x then Real.exp ε else 1) else 1 := by
        simp [Finset.prod_ite_eq']
      have hsub : extremalVertexCoeff ε v r = ∏ x : Fin d, f x (v x) := rfl
      rw [hsub, hite, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      by_cases hx : x = x₀
      · simp [hx, mul_comm]
      · simp [hx]
  have hswap :
      (∑ v : Fin d → Bool, ∏ x : Fin d,
          if x = x₀ then (if v x then Real.exp ε else 1) * f x (v x) else f x (v x)) =
        ∏ x : Fin d, ∑ b : Bool,
          (if x = x₀ then (if b then Real.exp ε else 1) * f x b else f x b) := by
    symm
    exact Fintype.prod_sum fun x b ↦
      if x = x₀ then (if b then Real.exp ε else 1) * f x b else f x b
  calc
    ∑ v : Fin d → Bool, extremalVertexCoeff ε v r * (if v x₀ then Real.exp ε else 1)
        = ∑ v : Fin d → Bool, ∏ x : Fin d,
            if x = x₀ then (if v x then Real.exp ε else 1) * f x (v x) else f x (v x) :=
      Finset.sum_congr rfl fun v _ ↦ hprod v
    _ = ∏ x : Fin d, ∑ b : Bool,
          (if x = x₀ then (if b then Real.exp ε else 1) * f x b else f x b) := hswap
    _ = ∏ x : Fin d, (if x = x₀ then r x₀ else 1) := by
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      rw [Fintype.sum_bool]
      by_cases hx : x = x₀
      · subst hx
        simp only [↓reduceIte, Bool.false_eq_true, one_mul, f]
        field_simp [hexp_ne]; ring
      · simp only [hx, ↓reduceIte, Bool.false_eq_true, f]
        field_simp [hexp_ne]; ring
    _ = r x₀ := by simp

/-- Constructive extremalization output alphabet (`Fin m × (Fin d → Bool)`) encoded as
`Fin (m * 2 ^ d)`. -/
noncomputable def extremalAlphabetEquiv (m d : ℕ) : Fin (m * 2 ^ d) ≃ Fin m × (Fin d → Bool) :=
  ((Equiv.prodCongr (Equiv.refl (Fin m))
    (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin d → Bool) = 2 ^ d))).trans
    finProdFinEquiv).symm

/-- Projection map collapsing each extremal sub-response `k : Fin (m * 2 ^ d)` to its original
output index `o : Fin m`. -/
noncomputable def extremalizeProj (m d : ℕ) (k : Fin (m * 2 ^ d)) : Fin m :=
  (extremalAlphabetEquiv m d k).1

/-- Pointwise evaluation of `extremalizeProj`. -/
@[simp]
lemma extremalizeProj_apply (m d : ℕ) (k : Fin (m * 2 ^ d)) :
    extremalizeProj m d k = (extremalAlphabetEquiv m d k).1 := by rfl

/-- Base probability vector of the constructive extremalization of an $\varepsilon$-LDP mechanism
$M : \mathrm{Fin}\,d \to \mathrm{Fin}\,m$ ($\varepsilon \ge 0$) indexed by `Fin (m * 2 ^ d)`. -/
noncomputable def extremalizeBaseProb (hd : 1 ≤ d) {M : Fin d → Fin m → ℝ} (ε : ℝ)
    (k : Fin (m * 2 ^ d)) : ℝ :=
  let p := extremalAlphabetEquiv m d k
  let o := p.1
  let v := p.2
  let hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  let minCol := Finset.univ.inf' hne fun x : Fin d ↦ M x o
  if 0 < ε then
    if 0 < minCol then
      minCol * extremalVertexCoeff ε v (fun x ↦ M x o / minCol)
    else
      if v = (fun _ ↦ false) then minCol else 0
  else
    if v = (fun _ ↦ false) then M ⟨0, hd⟩ o else 0

/-- Binary support matrix of the constructive extremalization indexed by `Fin (m * 2 ^ d)`. -/
noncomputable def extremalizeSupportMat (d m : ℕ) : Matrix (Fin (m * 2 ^ d)) (Fin d) ℝ :=
  Matrix.of fun k x ↦ if (extremalAlphabetEquiv m d k).2 x then 1 else 0

/-- Entrywise evaluation of `extremalizeSupportMat`. -/
@[simp, grind =]
lemma extremalizeSupportMat_apply (d m : ℕ) (k : Fin (m * 2 ^ d)) (x : Fin d) :
    extremalizeSupportMat d m k x = if (extremalAlphabetEquiv m d k).2 x then 1 else 0 := by rfl

/-- Post-processing reconstruction lift matrix $R \in \mathbb{R}^{m \times (m \cdot 2^d)}$
collapsing every extremal sub-response `(o, v)` back to `o`. -/
noncomputable def extremalizeCollapseMat (m d : ℕ) : Matrix (Fin m) (Fin (m * 2 ^ d)) ℝ :=
  Matrix.of fun o k ↦ if extremalizeProj m d k = o then 1 else 0

/-- Entrywise evaluation of `extremalizeCollapseMat`. -/
@[simp, grind =]
lemma extremalizeCollapseMat_apply (m d : ℕ) (o : Fin m) (k : Fin (m * 2 ^ d)) :
    extremalizeCollapseMat m d o k = if extremalizeProj m d k = o then 1 else 0 := by rfl

/-- Perturbation matrix of the constructive extremalization of $M$. -/
noncomputable def extremalizePerturb (hd : 1 ≤ d) (M : Fin d → Fin m → ℝ) (ε : ℝ) :
    Matrix (Fin (m * 2 ^ d)) (Fin d) ℝ :=
  Matrix.diagonal (extremalizeBaseProb hd (M := M) ε) *
    ((Real.exp ε - 1) • extremalizeSupportMat d m + allOnesMat (m * 2 ^ d) d)

/-- Lifted unbiased reconstruction matrix $Q_{\mathrm{ext}} = Q R$ after extremalization. -/
noncomputable def extremalizeRecon (Q : Matrix (Fin d) (Fin m) ℝ) :
    Matrix (Fin d) (Fin (m * 2 ^ d)) ℝ :=
  Q * extremalizeCollapseMat m d

/-- Unfolding formula for `extremalizeRecon`. -/
lemma extremalizeRecon_def (Q : Matrix (Fin d) (Fin m) ℝ) :
    extremalizeRecon Q = Q * extremalizeCollapseMat m d := by rfl

/-- Lifted estimator on `Fin n → Fin (m * 2 ^ d)` obtained by projecting each coordinate via
`extremalizeProj m d` before applying `est`. -/
noncomputable def extremalizeEstimator (est : (Fin n → Fin m) → Fin d → ℝ)
    (O : Fin n → Fin (m * 2 ^ d)) : Fin d → ℝ :=
  est fun i ↦ extremalizeProj m d (O i)

/-- Pointwise evaluation of `extremalizeEstimator`. -/
@[simp]
lemma extremalizeEstimator_apply (est : (Fin n → Fin m) → Fin d → ℝ)
    (O : Fin n → Fin (m * 2 ^ d)) (x : Fin d) :
    extremalizeEstimator est O x = est (fun i ↦ extremalizeProj m d (O i)) x := by rfl

/-- Theorem (unnumbered, `usenix.tex:269`): Any $\varepsilon$-pure LDP mechanism
$M : \mathrm{Fin}\,d \to \mathrm{Fin}\,m$ with $d \ge 1$ and $\varepsilon \ge 0$ constructively
decomposes into an extremal $\varepsilon$-LDP perturbation matrix $P_{\mathrm{ext}}$ with base
probabilities `extremalizeBaseProb` and support `extremalizeSupportMat d m`, together with the
binary collapse matrix `extremalizeCollapseMat m d` satisfying $R P_{\mathrm{ext}} = P$ and
$Q_{\mathrm{ext}} P_{\mathrm{ext}} = Q P$. -/
theorem extremalization_exists (hd : 1 ≤ d) {M : Fin d → Fin m → ℝ} {ε : ℝ}
    (hM : IsLDPMechanism M ε) (hε : 0 ≤ ε) :
    let Pext := extremalizePerturb hd M ε
    Nonempty (ExtremalMechanism Pext ε) ∧
      IsLDPMechanism (kernelOfMatrix Pext) ε ∧
      extremalizeCollapseMat m d * Pext = perturbMatrix M ∧
      ∀ Q : Matrix (Fin d) (Fin m) ℝ,
        extremalizeRecon Q * Pext = Q * perturbMatrix M := by
  let Pext := extremalizePerturb hd M ε
  let hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hM_ker : IsDiscreteMarkovKernel M := (isLDPMechanism_iff.mp hM).1
  have hM_ldp := (isLDPMechanism_iff.mp hM).2
  have hrow_sum : ∀ (o : Fin m) (x : Fin d),
      ∑ v : Fin d → Bool,
        Pext ((extremalAlphabetEquiv m d).symm (o, v)) x = M x o := by
    intro o x
    let minCol : ℝ := Finset.univ.inf' hne fun y : Fin d ↦ M y o
    have hmin_nonneg : 0 ≤ minCol := by
      obtain ⟨y₀, _, hy₀⟩ := Finset.exists_mem_eq_inf' hne (fun y : Fin d ↦ M y o)
      rw [show minCol = M y₀ o from hy₀]
      exact hM_ker.nonneg y₀ o
    have h_entry : ∀ v : Fin d → Bool,
        Pext ((extremalAlphabetEquiv m d).symm (o, v)) x =
          extremalizeBaseProb hd (M := M) ε ((extremalAlphabetEquiv m d).symm (o, v)) *
            (if v x then Real.exp ε else 1) := by
      intro v
      dsimp only [Pext, extremalizePerturb]
      rw [Matrix.mul_apply, Fintype.sum_eq_single ((extremalAlphabetEquiv m d).symm (o, v))]
      · simp only [Matrix.diagonal_apply_eq, Matrix.add_apply, Matrix.smul_apply,
          extremalizeSupportMat_apply, allOnesMat_apply, Equiv.apply_symm_apply, smul_eq_mul]
        by_cases hv : v x = true <;> simp [hv]
      · intro j hj
        rw [Matrix.diagonal_apply_ne _ hj.symm, zero_mul]
    simp_rw [h_entry]
    by_cases hε_pos : 0 < ε
    · have hbase_eq : ∀ v : Fin d → Bool,
          extremalizeBaseProb hd (M := M) ε ((extremalAlphabetEquiv m d).symm (o, v)) =
            if 0 < minCol then
              minCol * extremalVertexCoeff ε v (fun y ↦ M y o / minCol)
            else
              if v = (fun _ ↦ false) then minCol else 0 := by
        intro v
        dsimp only [extremalizeBaseProb]
        rw [Equiv.apply_symm_apply]
        simp only [hε_pos, ↓reduceIte]
        rfl
      simp_rw [hbase_eq]
      by_cases hmin_pos : 0 < minCol
      · simp only [hmin_pos, ↓reduceIte]
        calc
          ∑ v : Fin d → Bool,
              minCol * extremalVertexCoeff ε v (fun y ↦ M y o / minCol) *
                (if v x then Real.exp ε else 1)
              = minCol * ∑ v : Fin d → Bool,
                  extremalVertexCoeff ε v (fun y ↦ M y o / minCol) *
                    (if v x then Real.exp ε else 1) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ ↦ by ring
          _ = minCol * (M x o / minCol) := by
            rw [sum_extremalVertexCoeff_mul_vertex hε_pos (fun y ↦ M y o / minCol) x]
          _ = M x o := mul_div_cancel₀ _ hmin_pos.ne'
      · have hmin0 : minCol = 0 := le_antisymm (le_of_not_gt hmin_pos) hmin_nonneg
        obtain ⟨y₀, _, hy₀⟩ := Finset.exists_mem_eq_inf' hne (fun y : Fin d ↦ M y o)
        have hMy0 : M y₀ o = 0 := hy₀.symm.trans hmin0
        have hMx0 : M x o = 0 := by
          have hle := hM_ldp x y₀ o
          rw [hMy0, mul_zero] at hle
          exact le_antisymm hle (hM_ker.nonneg x o)
        simp only [hmin0, ite_self, zero_mul, Finset.sum_const_zero, hMx0]
    · have hε0 : ε = 0 := le_antisymm (le_of_not_gt hε_pos) hε
      have hconst : ∀ y : Fin d, M y o = M ⟨0, hd⟩ o := fun y ↦ by
        have h1 := hM_ldp y ⟨0, hd⟩ o
        have h2 := hM_ldp ⟨0, hd⟩ y o
        rw [hε0, Real.exp_zero, one_mul] at h1 h2
        exact le_antisymm h1 h2
      have hbase_eq : ∀ v : Fin d → Bool,
          extremalizeBaseProb hd (M := M) ε ((extremalAlphabetEquiv m d).symm (o, v)) =
            if v = (fun _ ↦ false) then M ⟨0, hd⟩ o else 0 := fun v ↦ by
        dsimp only [extremalizeBaseProb]
        rw [Equiv.apply_symm_apply]
        simp only [hε_pos, ↓reduceIte]
      simp_rw [hbase_eq]
      rw [Finset.sum_eq_single (fun _ ↦ false)]
      · simp [hconst x]
      · intro v _ hv
        simp [hv]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
  have hE : ExtremalMechanism Pext ε :=
    { baseProb := extremalizeBaseProb hd (M := M) ε
      supportMat := extremalizeSupportMat d m
      baseProb_nonneg := fun k ↦ by
        dsimp only [extremalizeBaseProb]
        set o := (extremalAlphabetEquiv m d k).1
        set v := (extremalAlphabetEquiv m d k).2
        set minCol := Finset.univ.inf' hne fun x : Fin d ↦ M x o
        have hmin_nonneg : 0 ≤ minCol := by
          obtain ⟨y₀, _, hy₀⟩ := Finset.exists_mem_eq_inf' hne (fun x : Fin d ↦ M x o)
          rw [show minCol = M y₀ o from hy₀]
          exact hM_ker.nonneg y₀ o
        split_ifs with hε_pos hmin_pos
        · refine mul_nonneg hmin_nonneg (extremalVertexCoeff_nonneg hε_pos v fun x ↦ ?_)
          have h1 : minCol ≤ M x o := Finset.inf'_le (fun y : Fin d ↦ M y o) (Finset.mem_univ x)
          have h2 : M x o ≤ Real.exp ε * minCol := by
            obtain ⟨y₀, _, hy₀⟩ := Finset.exists_mem_eq_inf' hne (fun y : Fin d ↦ M y o)
            calc
              M x o ≤ Real.exp ε * M y₀ o := hM_ldp x y₀ o
              _ = Real.exp ε * minCol := by rw [← hy₀]
          refine ⟨(le_div_iff₀ hmin_pos).mpr (by linarith), (div_le_iff₀ hmin_pos).mpr h2⟩
        · exact hmin_nonneg
        · exact le_rfl
        · exact hM_ker.nonneg ⟨0, hd⟩ o
        · exact le_rfl
      supportMat_binary := fun k x ↦ by
        rw [extremalizeSupportMat_apply]
        split_ifs <;> simp
      matrix_eq := rfl }
  have hcol_sum : ∀ x : Fin d, ∑ k : Fin (m * 2 ^ d), Pext k x = 1 := fun x ↦ by
    calc
      ∑ k : Fin (m * 2 ^ d), Pext k x
          = ∑ p : Fin m × (Fin d → Bool), Pext ((extremalAlphabetEquiv m d).symm p) x := by
        refine Fintype.sum_equiv (extremalAlphabetEquiv m d) _ _ fun k ↦ ?_
        simp
      _ = ∑ o : Fin m, ∑ v : Fin d → Bool,
            Pext ((extremalAlphabetEquiv m d).symm (o, v)) x := by
        rw [Fintype.sum_prod_type]
      _ = ∑ o : Fin m, M x o := Finset.sum_congr rfl fun o _ ↦ hrow_sum o x
      _ = 1 := hM_ker.sum_eq_one x
  have hcollapse : extremalizeCollapseMat m d * Pext = perturbMatrix M := by
    ext o x
    rw [Matrix.mul_apply, perturbMatrix_apply]
    calc
      ∑ k : Fin (m * 2 ^ d), extremalizeCollapseMat m d o k * Pext k x
          = ∑ p : Fin m × (Fin d → Bool),
              (if p.1 = o then (1 : ℝ) else 0) * Pext ((extremalAlphabetEquiv m d).symm p) x := by
        refine Fintype.sum_equiv (extremalAlphabetEquiv m d) _ _ fun k ↦ ?_
        simp
      _ = ∑ o' : Fin m, ∑ v : Fin d → Bool,
            (if o' = o then (1 : ℝ) else 0) *
              Pext ((extremalAlphabetEquiv m d).symm (o', v)) x := by
        rw [Fintype.sum_prod_type]
      _ = ∑ v : Fin d → Bool, Pext ((extremalAlphabetEquiv m d).symm (o, v)) x := by
        rw [Finset.sum_eq_single o]
        · simp
        · intro o' _ ho'
          simp [ho']
        · intro hmem
          exact absurd (Finset.mem_univ o) hmem
      _ = M x o := hrow_sum o x
  refine ⟨⟨hE⟩, hE.isLDPMechanism hcol_sum hε, hcollapse, fun Q ↦ ?_⟩
  rw [extremalizeRecon_def, Matrix.mul_assoc, hcollapse]

private lemma measure_ext_of_measureReal_singleton {α : Type*} [Countable α] [MeasurableSpace α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a : α, μ.real {a} = ν.real {a}) : μ = ν := by
  refine Measure.ext_of_singleton fun a ↦ ?_
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ {a}) (measure_ne_top ν {a})).mp (h a)

/-- Estimator-level extremalization (`usenix.tex:269-278`): for any $\varepsilon$-LDP mechanism $M$
($d \ge 1$, $\varepsilon \ge 0$) and any estimator `est : (Fin n → Fin m) → Fin d → ℝ`, the lifted
estimator `extremalizeEstimator est` on `extremalizePerturb hd M ε` has identical expectation,
pointwise $L_1$/$L_2$ losses, and worst-case $\mathcal{L}_1$/$\mathcal{L}_2$ losses for both
frequency and distribution estimation. -/
theorem extremalizeEstimator_preserves_risks (hd : 1 ≤ d) {M : Fin d → Fin m → ℝ} {ε : ℝ}
    (hM : IsLDPMechanism M ε) (hε : 0 ≤ ε) (est : (Fin n → Fin m) → Fin d → ℝ) :
    let Pext := extremalizePerturb hd M ε
    let hM_ker : IsDiscreteMarkovKernel M := (isLDPMechanism_iff.mp hM).1
    let hPext_ker : IsDiscreteMarkovKernel (kernelOfMatrix Pext) :=
      (isLDPMechanism_iff.mp (extremalization_exists hd hM hε).2.1).1
    (∀ (X : Fin n → Fin d) (x : Fin d),
      ∫ O, extremalizeEstimator est O x ∂clientResponseMeasure hPext_ker X =
        ∫ O, est O x ∂clientResponseMeasure hM_ker X) ∧
    (∀ X : Fin n → Fin d,
      freqL1Loss hPext_ker (extremalizeEstimator est) X = freqL1Loss hM_ker est X ∧
      freqL2Loss hPext_ker (extremalizeEstimator est) X = freqL2Loss hM_ker est X) ∧
    (∀ (θ : StdSimplex NNReal (Fin d)) (x : Fin d),
      ∫ O, extremalizeEstimator est O x ∂distResponseMeasure hPext_ker θ n =
        ∫ O, est O x ∂distResponseMeasure hM_ker θ n) ∧
    (∀ θ : StdSimplex NNReal (Fin d),
      distL1Loss hPext_ker (extremalizeEstimator est) θ = distL1Loss hM_ker est θ ∧
      distL2Loss hPext_ker (extremalizeEstimator est) θ = distL2Loss hM_ker est θ) ∧
    worstFreqL1Loss hPext_ker (extremalizeEstimator est) = worstFreqL1Loss hM_ker est ∧
    worstFreqL2Loss hPext_ker (extremalizeEstimator est) = worstFreqL2Loss hM_ker est ∧
    worstDistL1Loss hPext_ker (extremalizeEstimator est) = worstDistL1Loss hM_ker est ∧
    worstDistL2Loss hPext_ker (extremalizeEstimator est) = worstDistL2Loss hM_ker est := by
  intro Pext hM_ker hPext_ker
  have hcollapse : extremalizeCollapseMat m d * Pext = perturbMatrix M :=
    (extremalization_exists hd hM hε).2.2.1
  let π : Fin (m * 2 ^ d) → Fin m := extremalizeProj m d
  let projN : (Fin n → Fin (m * 2 ^ d)) → (Fin n → Fin m) := fun O i ↦ π (O i)
  have hrow : ∀ (o : Fin m) (x : Fin d),
      ∑ k ∈ Finset.univ.filter (fun k ↦ π k = o), Pext k x = M x o := fun o x ↦ by
    have hc := congr_fun (congr_fun hcollapse o) x
    rw [Matrix.mul_apply, perturbMatrix_apply] at hc
    rw [← hc, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [π]
  have hmp_client_one : ∀ x : Fin d,
      MeasurePreserving π (hPext_ker.toMeasure x) (hM_ker.toMeasure x) := fun x ↦ by
    refine ⟨measurable_of_finite π, measure_ext_of_measureReal_singleton _ _ fun o ↦ ?_⟩
    rw [map_measureReal_apply (measurable_of_finite π) (MeasurableSet.singleton o),
      hM_ker.measureReal_toMeasure_singleton x o, ← hrow o x]
    have hpre : π ⁻¹' {o} = ↑(Finset.univ.filter fun k ↦ π k = o) := by
      ext k; simp
    rw [hpre, ← sum_measureReal_singleton]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hPext_ker.measureReal_toMeasure_singleton x k, kernelOfMatrix_apply]
  have hmp_client : ∀ X : Fin n → Fin d,
      MeasurePreserving projN
        (clientResponseMeasure hPext_ker X) (clientResponseMeasure hM_ker X) :=
    fun X ↦ by
      refine ⟨measurable_of_finite projN, ?_⟩
      rw [clientResponseMeasure_def, clientResponseMeasure_def,
        Measure.pi_map_pi (fun i ↦ (measurable_of_finite π).aemeasurable)]
      congr 1
      funext i
      exact (hmp_client_one (X i)).map_eq
  have hmp_dist_one : ∀ θ : StdSimplex NNReal (Fin d),
      MeasurePreserving π (categoricalMeasure (pushSimplex hPext_ker θ))
        (categoricalMeasure (pushSimplex hM_ker θ)) := fun θ ↦ by
    refine ⟨measurable_of_finite π, measure_ext_of_measureReal_singleton _ _ fun o ↦ ?_⟩
    rw [map_measureReal_apply (measurable_of_finite π) (MeasurableSet.singleton o)]
    have hpre : π ⁻¹' {o} = ↑(Finset.univ.filter fun k ↦ π k = o) := by
      ext k; simp
    rw [hpre, ← sum_measureReal_singleton]
    have hcat_single : ∀ {a : ℕ} (s : StdSimplex NNReal (Fin a)) (j : Fin a),
        (categoricalMeasure s).real {j} = (s.weights j : ℝ) := fun s j ↦ by
      have h := integral_categoricalMeasure (fun i ↦ if i = j then (1 : ℝ) else 0) s
      have hint : ∫ i, (if i = j then (1 : ℝ) else 0) ∂categoricalMeasure s =
          (categoricalMeasure s).real {j} := by
        rw [integral_fintype]
        · simp
        · exact Integrable.of_finite
      rw [← hint, h]
      simp
    rw [hcat_single (pushSimplex hM_ker θ) o]
    simp_rw [hcat_single (pushSimplex hPext_ker θ), pushSimplex_weights,
      perturbMatrix_kernelOfMatrix, perturbMatrix_apply]
    calc
      ∑ k ∈ Finset.univ.filter (fun k ↦ π k = o), ∑ x : Fin d, Pext k x * (θ.weights x : ℝ)
          = ∑ x : Fin d, (∑ k ∈ Finset.univ.filter (fun k ↦ π k = o), Pext k x) *
              (θ.weights x : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ∑ x : Fin d, M x o * (θ.weights x : ℝ) :=
        Finset.sum_congr rfl fun x _ ↦ by rw [hrow o x]
  have hmp_dist : ∀ θ : StdSimplex NNReal (Fin d),
      MeasurePreserving projN
        (distResponseMeasure hPext_ker θ n) (distResponseMeasure hM_ker θ n) :=
    fun θ ↦ by
      refine ⟨measurable_of_finite projN, ?_⟩
      rw [distResponseMeasure_def, distResponseMeasure_def, sampleMeasure_def, sampleMeasure_def,
        Measure.pi_map_pi (fun _ ↦ (measurable_of_finite π).aemeasurable)]
      congr 1
      funext _
      exact (hmp_dist_one θ).map_eq
  have hint_client : ∀ (X : Fin n → Fin d) (g : (Fin n → Fin m) → ℝ),
      ∫ O, g (projN O) ∂clientResponseMeasure hPext_ker X =
        ∫ O, g O ∂clientResponseMeasure hM_ker X := fun X g ↦ by
    rw [← (hmp_client X).map_eq,
      integral_map (measurable_of_finite projN).aemeasurable
        (measurable_of_finite g).aestronglyMeasurable]
  have hint_dist : ∀ (θ : StdSimplex NNReal (Fin d)) (g : (Fin n → Fin m) → ℝ),
      ∫ O, g (projN O) ∂distResponseMeasure hPext_ker θ n =
        ∫ O, g O ∂distResponseMeasure hM_ker θ n := fun θ g ↦ by
    rw [← (hmp_dist θ).map_eq,
      integral_map (measurable_of_finite projN).aemeasurable
        (measurable_of_finite g).aestronglyMeasurable]
  have hf_exp : ∀ (X : Fin n → Fin d) (x : Fin d),
      ∫ O, extremalizeEstimator est O x ∂clientResponseMeasure hPext_ker X =
        ∫ O, est O x ∂clientResponseMeasure hM_ker X := fun X x ↦
    hint_client X (fun O ↦ est O x)
  have hf_loss : ∀ X : Fin n → Fin d,
      freqL1Loss hPext_ker (extremalizeEstimator est) X = freqL1Loss hM_ker est X ∧
      freqL2Loss hPext_ker (extremalizeEstimator est) X = freqL2Loss hM_ker est X := fun X ↦ by
    rw [freqL1Loss_def, freqL1Loss_def, freqL2Loss_def, freqL2Loss_def]
    exact ⟨hint_client X (fun O ↦ ∑ x : Fin d, |est O x - empiricalFreq X x|),
      hint_client X (fun O ↦ ∑ x : Fin d, (est O x - empiricalFreq X x) ^ 2)⟩
  have hd_exp : ∀ (θ : StdSimplex NNReal (Fin d)) (x : Fin d),
      ∫ O, extremalizeEstimator est O x ∂distResponseMeasure hPext_ker θ n =
        ∫ O, est O x ∂distResponseMeasure hM_ker θ n := fun θ x ↦
    hint_dist θ (fun O ↦ est O x)
  have hd_loss : ∀ θ : StdSimplex NNReal (Fin d),
      distL1Loss hPext_ker (extremalizeEstimator est) θ = distL1Loss hM_ker est θ ∧
      distL2Loss hPext_ker (extremalizeEstimator est) θ = distL2Loss hM_ker est θ := fun θ ↦ by
    rw [distL1Loss_def, distL1Loss_def, distL2Loss_def, distL2Loss_def]
    exact ⟨hint_dist θ (fun O ↦ ∑ x : Fin d, |est O x - (θ.weights x : ℝ)|),
      hint_dist θ (fun O ↦ ∑ x : Fin d, (est O x - (θ.weights x : ℝ)) ^ 2)⟩
  refine ⟨hf_exp, hf_loss, hd_exp, hd_loss, ?_, ?_, ?_, ?_⟩
  · rw [worstFreqL1Loss_def, worstFreqL1Loss_def]
    simp only [(fun X ↦ (hf_loss X).1)]
  · rw [worstFreqL2Loss_def, worstFreqL2Loss_def]
    simp only [(fun X ↦ (hf_loss X).2)]
  · rw [worstDistL1Loss_def, worstDistL1Loss_def]
    simp only [(fun θ ↦ (hd_loss θ).1)]
  · rw [worstDistL2Loss_def, worstDistL2Loss_def]
    simp only [(fun θ ↦ (hd_loss θ).2)]

end Extremalization

end Papers.arxiv_2603_11523
