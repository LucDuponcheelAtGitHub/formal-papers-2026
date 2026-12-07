module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Martin and Giuseppe Belgioioso, "Learning to accelerate Krasnosel'skii-Mann fixed-point
iterations with guarantees", arXiv:2601.07665 (v1), https://arxiv.org/abs/2601.07665. Original
paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.MonotoneOperator.ThreeOperatorSplitting
public import PaperLib.Optimization.Convex.FenchelRockafellar
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2601_07665.Characterization

/-!
# Perturbed Three-Operator Davis–Yin Splitting and ADMM Dual Inclusion

This module formalizes Section 3.2 (Application to operator splitting methods) of Andrea Martin
and Giuseppe Belgioioso, *Learning to accelerate Krasnosel'skii–Mann fixed-point iterations with
guarantees* (`arXiv:2601.07665v2`):

- **Structured three-operator monotone inclusion and Davis–Yin splitting** (Section 3.2):
  `threeOpSum`, `davisYinX`, `davisYinY`, and `davisYinOp` ($T_{DY}$, aliased to
  `MonotoneOperator.davisYinOp`), together with:
  1. Special-case reductions to backward–forward splitting ($A = 0$), forward–backward splitting
     ($B = 0$), and Douglas–Rachford splitting ($C = 0$) (`davisYinOp_zero_left`,
     `davisYinOp_zero_mid`, `davisYinOp_zero_right`);
  2. Exact correspondence between zeros of $A + B + C$ and fixed points of $T_{DY}$ via
     $x^\star = J_{\gamma B}(z^\star)$
     (`mem_zeroSet_threeOpSum_iff_exists_fixedPoint_davisYinOp`);
  3. $\alpha$-averagedness of $T_{DY}$ with $\alpha = \frac{2\beta}{4\beta - \gamma} \in (0, 1)$
     for $\gamma \in (0, 2\beta)$ (`isAveraged_davisYinOp`).
- **Theorem 2 (Convergence of $\ell_1$-perturbed Davis–Yin splitting)**:
  `perturbedDavisYinZ`, `perturbedDavisYinX`, `perturbedDavisYinY`, the compact fixed-point
  perturbation `perturbedDavisYinCompactV`, pointwise norm bounds
  (`norm_perturbedDavisYinCompactV_le` and sharp `norm_perturbedDavisYinCompactV_le_sharp` for
  $\gamma \le 4\beta$), $\ell_1$ summability, weak Hilbert-space convergence
  (`existsUnique_mem_and_tendsto_toWeakSpace_perturbedDavisYinZ`), and strong finite-dimensional
  convergence to a unique fixed point $z^\star \in \mathrm{fix}_{T_{DY}}$ with shadow sequences
  $x^t, y^t \to x^\star = J_{\gamma B}(z^\star) \in \mathrm{zer}_{A + B + C}$
  (`davis_yin_plus_v_convergence`).
- **Remark 1 (ADMM dual monotone inclusion)**:
  `admmPrimalFeasible`, `admmDualObj`, `admmDualOpA`, `admmDualOpB`, weak duality, primal-dual KKT
  optimality, and Douglas–Rachford splitting on the dual inclusion.
- **Source discrepancy disproofs (`main.tex:275`, `278–280`, `306`)**:
  disproofs of the erroneous factor `2` in $T_{DY}$ (`Erratum B`), the miswritten `v_x^t` /
  `J_{\gamma B}(z^t + v_x^t)` terms in `v^t` (`Erratum C`), and the missing `-F`, `-G` linear maps
  in Remark 1's dual monotone inclusion (`Erratum D`).

## Main declarations

- `threeOpSum`, `threeOpSum_eq_opAdd_right`, `davisYinX`, `davisYinY`, `davisYinOp`
- `davisYinOp_zero_left`, `davisYinOp_zero_mid`, `davisYinOp_zero_right`
- `mem_zeroSet_threeOpSum_iff_exists_fixedPoint_davisYinOp`, `isAveraged_davisYinOp`
- `perturbedDavisYinZ`, `perturbedDavisYinX`, `perturbedDavisYinY`, `perturbedDavisYinCompactV`
- `perturbedDavisYinZ_succ_eq_davisYinOp_add`, `norm_perturbedDavisYinCompactV_le`,
  `norm_perturbedDavisYinCompactV_le_sharp`, `isSummableSeq_perturbedDavisYinCompactV`
- `existsUnique_mem_and_tendsto_toWeakSpace_perturbedDavisYinZ`, `davis_yin_plus_v_convergence`
- `paperLiteralDavisYinOp`, `exists_paperLiteralDavisYinOp_ne_davisYinOp`
- `paperLiteralCompactV`, `exists_perturbedDavisYinZ_succ_ne_davisYinOp_add_paperLiteralCompactV`
- `admmDualObj`, `admmDualOpA`, `admmDualOpB`, `admm_weak_duality`,
  `admm_kkt_of_zero_mem_opAdd`, `paperLiteralADMMDualInclusion`,
  `exists_admm_dualMin_not_mem_paperLiteralADMMDualInclusion`

## Source correspondence

Read against `main.tex` (`arXiv:2601.07665v2`), Section 3.2:

- Equations `\label{eq:monotone-inclusion}`, line 251:
  `threeOpSum`, `davisYinX`, `davisYinY`, `davisYinOp`, `davisYinOp_zero_left`,
  `davisYinOp_zero_mid`, `davisYinOp_zero_right`,
  `mem_zeroSet_threeOpSum_iff_exists_fixedPoint_davisYinOp`, `isAveraged_davisYinOp`.
- Theorem 2:
  `perturbedDavisYinZ`, `perturbedDavisYinX`, `perturbedDavisYinY`, `perturbedDavisYinCompactV`,
  `perturbedDavisYinZ_succ_eq_davisYinOp_add`, `norm_perturbedDavisYinCompactV_le`,
  `norm_perturbedDavisYinCompactV_le_sharp`, `isSummableSeq_perturbedDavisYinCompactV`,
  `existsUnique_mem_and_tendsto_toWeakSpace_perturbedDavisYinZ`, `davis_yin_plus_v_convergence`.
- Remark 1 (`main.tex:300–312`):
  `admmDualObj`, `admmDualOpA`, `admmDualOpB`, `admm_weak_duality`,
  `admm_kkt_of_zero_mem_opAdd`.

## Formalization Notes

- **Erratum B (`main.tex:275`, `arXiv:2601.07665v2`)**: `main.tex:275` writes
  $T_{DY} = \mathrm{Id} - J_{\gamma B} + J_{\gamma A} \circ (2 R_{\gamma B} - \gamma C \circ
  J_{\gamma B})$ with an extraneous factor of `2` before $R_{\gamma B}$, instead of
  $R_{\gamma B} - \gamma C \circ J_{\gamma B}$; disproved by
  `exists_paperLiteralDavisYinOp_ne_davisYinOp`.
- **Erratum C (`main.tex:278–280`, `arXiv:2601.07665v2`)**: `main.tex:278–280` writes $v_x^t$
  instead of $2 v_x^t$ inside $J_{\gamma A}(\cdot)$ and $C(J_{\gamma B}(z^t + v_x^t))$ instead of
  $C(J_{\gamma B}(z^t) + v_x^t)$ in `\eqref{eq:dys-v-compact}`; disproved by
  `exists_perturbedDavisYinZ_succ_ne_davisYinOp_add_paperLiteralCompactV`.
- **Erratum D (`main.tex:306`, `arXiv:2601.07665v2`)**: Remark 1 writes
  $0 \in \partial f^*(-F^\top u) + \partial g^*(-G^\top u) + h$, omitting the outer linear maps
  $-F$ and $-G$ required by the chain rule; repaired by `admm_kkt_of_zero_mem_opAdd` and disproved
  as literally written by `exists_admm_dualMin_not_mem_paperLiteralADMMDualInclusion`.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2601_07665

/-! ### Section 3.2: Three-Operator Monotone Inclusion and Davis–Yin Splitting Operator -/

section DavisYinOperator

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- The three-operator sum $(A + B + C)(x) = A(x) + B(x) + \{C(x)\}$ for set-valued operators
$A, B : H \to \mathrm{Set}\, H$ and a single-valued operator $C : H \to H$. -/
def threeOpSum (A B : H → Set H) (C : H → H) : H → Set H :=
  MonotoneOperator.opAdd (MonotoneOperator.opAdd A B) (MonotoneOperator.ofFun C)

omit [Module ℝ H] in
/-- Definitional formula for `threeOpSum`. -/
theorem threeOpSum_def (A B : H → Set H) (C : H → H) :
    threeOpSum A B C =
      MonotoneOperator.opAdd (MonotoneOperator.opAdd A B) (MonotoneOperator.ofFun C) := by
  unfold threeOpSum
  rfl

omit [Module ℝ H] in
/-- Reassociation `(A + B) + C = A + (B + C)` matching `MonotoneOperator.ThreeOperatorSplitting`.
-/
theorem threeOpSum_eq_opAdd_right (A B : H → Set H) (C : H → H) :
    threeOpSum A B C =
      MonotoneOperator.opAdd A (MonotoneOperator.opAdd B (MonotoneOperator.ofFun C)) := by
  rw [threeOpSum_def, MonotoneOperator.opAdd_assoc]

omit [Module ℝ H] in
@[simp, grind =]
theorem mem_threeOpSum_iff {A B : H → Set H} {C : H → H} {x w : H} :
    w ∈ threeOpSum A B C x ↔ ∃ u ∈ A x, ∃ v ∈ B x, u + v + C x = w := by
  simp only [threeOpSum_def, MonotoneOperator.mem_opAdd_iff, MonotoneOperator.mem_ofFun_iff]
  constructor
  · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, _, rfl, rfl⟩
    exact ⟨u, hu, v, hv, rfl⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨u + v, ⟨u, hu, v, hv, rfl⟩, C x, rfl, rfl⟩

omit [Module ℝ H] in
/-- Zero-set membership characterization for `threeOpSum`:
$x \in \mathrm{zer}_{A + B + C} \iff 0 \in A(x) + B(x) + C(x)$.
-/
@[grind =]
theorem mem_zeroSet_threeOpSum_iff {A B : H → Set H} {C : H → H} {x : H} :
    x ∈ MonotoneOperator.zeroSet (threeOpSum A B C) ↔
      ∃ u ∈ A x, ∃ v ∈ B x, u + v + C x = 0 := by
  rw [MonotoneOperator.mem_zeroSet_iff, mem_threeOpSum_iff]

/-- First shadow evaluation $x = J_{\gamma B}(z)$ of the unperturbed Davis–Yin splitting. -/
noncomputable def davisYinX (B : H → Set H) (γ : ℝ) (z : H) : H :=
  MonotoneOperator.resolvent B γ z

/-- Definitional formula for `davisYinX`. -/
theorem davisYinX_def (B : H → Set H) (γ : ℝ) (z : H) :
    davisYinX B γ z = MonotoneOperator.resolvent B γ z := by
  unfold davisYinX
  rfl

@[simp, grind =]
theorem davisYinX_apply (B : H → Set H) (γ : ℝ) (z : H) :
    davisYinX B γ z = MonotoneOperator.resolvent B γ z := by
  unfold davisYinX
  rfl

/-- Second shadow evaluation $y = J_{\gamma A}(2 x - z - \gamma C(x))$ of the unperturbed
Davis–Yin splitting. -/
noncomputable def davisYinY (A B : H → Set H) (C : H → H) (γ : ℝ) (z : H) : H :=
  let x := davisYinX B γ z
  MonotoneOperator.resolvent A γ ((2 : ℝ) • x - z - γ • C x)

/-- Definitional formula for `davisYinY`. -/
theorem davisYinY_def (A B : H → Set H) (C : H → H) (γ : ℝ) (z : H) :
    davisYinY A B C γ z =
      MonotoneOperator.resolvent A γ
        ((2 : ℝ) • MonotoneOperator.resolvent B γ z - z -
          γ • C (MonotoneOperator.resolvent B γ z)) := by
  unfold davisYinY davisYinX
  rfl

@[simp, grind =]
theorem davisYinY_apply (A B : H → Set H) (C : H → H) (γ : ℝ) (z : H) :
    davisYinY A B C γ z =
      MonotoneOperator.resolvent A γ
        ((2 : ℝ) • MonotoneOperator.resolvent B γ z - z -
          γ • C (MonotoneOperator.resolvent B γ z)) := by
  unfold davisYinY davisYinX
  rfl

/-- The Davis–Yin fixed-point operator
$T_{DY}(z) = z + J_{\gamma A}(2 J_{\gamma B}(z) - z - \gamma C(J_{\gamma B}(z))) -
J_{\gamma B}(z)$ associated with `\label{eq:davis-yin-splitting}`, re-exported directly from
`MonotoneOperator.davisYinOp`. -/
noncomputable abbrev davisYinOp :
    (H → Set H) → (H → Set H) → (H → H) → ℝ → H → H :=
  MonotoneOperator.davisYinOp

/-- Definitional representation `davisYinOp A B C γ z = z + davisYinY A B C γ z - davisYinX B γ z`.
-/
theorem davisYinOp_def (A B : H → Set H) (C : H → H) (γ : ℝ) (z : H) :
    davisYinOp A B C γ z = z + davisYinY A B C γ z - davisYinX B γ z := by
  rw [davisYinOp, MonotoneOperator.davisYinOp_apply, davisYinY_apply, davisYinX_apply]
  abel

@[grind =]
theorem davisYinOp_apply (A B : H → Set H) (C : H → H) (γ : ℝ) (z : H) :
    davisYinOp A B C γ z =
      z +
        MonotoneOperator.resolvent A γ
          ((2 : ℝ) • MonotoneOperator.resolvent B γ z - z -
            γ • C (MonotoneOperator.resolvent B γ z)) -
        MonotoneOperator.resolvent B γ z := by
  rw [davisYinOp, MonotoneOperator.davisYinOp_apply]
  abel

/-- **Section 3.2, Special Case $A = 0$ (line 251)**: when $A = 0$, the Davis–Yin splitting
operator reduces to the backward–forward splitting operator
$z \mapsto J_{\gamma B}(z) - \gamma C(J_{\gamma B}(z))$. -/
theorem davisYinOp_zero_left (B : H → Set H) (C : H → H) (γ : ℝ) (z : H) :
    davisYinOp (MonotoneOperator.ofFun 0) B C γ z =
      MonotoneOperator.resolvent B γ z - γ • C (MonotoneOperator.resolvent B γ z) := by
  rw [davisYinOp_apply, MonotoneOperator.resolvent_ofFun_zero, two_smul]
  abel

/-- **Section 3.2, Special Case $B = 0$ (line 251)**: when $B = 0$, `davisYinOp` reduces to
`MonotoneOperator.forwardBackwardOp A C γ`. -/
theorem davisYinOp_zero_mid (A : H → Set H) (C : H → H) (γ : ℝ) :
    davisYinOp A (MonotoneOperator.ofFun (0 : H → H)) C γ =
      MonotoneOperator.forwardBackwardOp A C γ :=
  MonotoneOperator.davisYinOp_zero_mid A C γ

/-- **Section 3.2, Special Case $C = 0$ (line 251 and Remark 1)**: when $C = 0$, `davisYinOp`
reduces to `MonotoneOperator.douglasRachfordOp A B γ`. -/
@[grind =]
theorem davisYinOp_zero_right (A B : H → Set H) (γ : ℝ) :
    davisYinOp A B (0 : H → H) γ = MonotoneOperator.douglasRachfordOp A B γ :=
  MonotoneOperator.davisYinOp_zero_right A B γ

/-- Fixed-point characterization of `davisYinOp`:
$z^\star \in \mathrm{fix}_{T_{DY}} \iff \mathrm{davisYinY}\, A\, B\, C\, \gamma\, z^\star =
\mathrm{davisYinX}\, B\, \gamma\, z^\star$. -/
theorem mem_fixedPoints_davisYinOp_iff (A B : H → Set H) (C : H → H) (γ : ℝ) (z : H) :
    z ∈ Function.fixedPoints (davisYinOp A B C γ) ↔
      davisYinY A B C γ z = davisYinX B γ z := by
  rw [Function.mem_fixedPoints_iff, davisYinOp_def]
  constructor
  · intro h
    calc davisYinY A B C γ z
        = (z + davisYinY A B C γ z - davisYinX B γ z) - z + davisYinX B γ z := by abel
      _ = z - z + davisYinX B γ z := by rw [h]
      _ = davisYinX B γ z := by abel
  · intro h
    rw [h]
    abel

end DavisYinOperator

/-! ### Averagedness and Fixed-Point / Zero-Set Correspondence -/

section DavisYinHilbertTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Reflected-resolvent representation of `davisYinOp`:
$T_{DY}(z) = z - J_{\gamma B}(z) + J_{\gamma A}(R_{\gamma B}(z) -
\gamma C(J_{\gamma B}(z)))$ where $R_{\gamma B} = 2 J_{\gamma B} - \mathrm{Id}$. -/
theorem davisYinOp_eq_sub_add_reflectedResolvent (A B : H → Set H) (C : H → H) (γ : ℝ)
    (z : H) :
    davisYinOp A B C γ z =
      z - MonotoneOperator.resolvent B γ z +
        MonotoneOperator.resolvent A γ
          (reflectedResolvent B γ z - γ • C (MonotoneOperator.resolvent B γ z)) := by
  rw [davisYinOp_apply, reflectedResolvent_apply]
  abel

/-- Every fixed point $z^\star \in \mathrm{fix}_{T_{DY}}$ projects via $J_{\gamma B}$ to a solution
$x^\star = J_{\gamma B}(z^\star) \in \mathrm{zer}_{A + B + C}$ of the monotone inclusion
`\label{eq:monotone-inclusion}`. -/
theorem davisYinX_mem_zeroSet_threeOpSum_of_mem_fixedPoints {A B : H → Set H} {C : H → H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (hB : MonotoneOperator.IsMaximalMonotone B)
    {γ : ℝ} (hγ : 0 < γ) {zStar : H}
    (hz : zStar ∈ Function.fixedPoints (davisYinOp A B C γ)) :
    davisYinX B γ zStar ∈ MonotoneOperator.zeroSet (threeOpSum A B C) := by
  rw [threeOpSum_eq_opAdd_right, davisYinX_apply]
  exact MonotoneOperator.mem_zeroSet_opAdd_of_isFixedPt_davisYinOp hA hB C hγ hz

/-- **Exact zero-set / fixed-point correspondence for Davis–Yin splitting**: for maximally monotone
$A, B : H \to \mathrm{Set}\, H$, single-valued $C : H \to H$, and $\gamma > 0$,
$x^\star \in \mathrm{zer}_{A + B + C}$ if and only if $x^\star = J_{\gamma B}(z^\star)$ for some
fixed point $z^\star \in \mathrm{fix}_{T_{DY}}$. -/
theorem mem_zeroSet_threeOpSum_iff_exists_fixedPoint_davisYinOp {A B : H → Set H} {C : H → H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (hB : MonotoneOperator.IsMaximalMonotone B)
    {γ : ℝ} (hγ : 0 < γ) {xStar : H} :
    xStar ∈ MonotoneOperator.zeroSet (threeOpSum A B C) ↔
      ∃ zStar ∈ Function.fixedPoints (davisYinOp A B C γ),
        xStar = MonotoneOperator.resolvent B γ zStar := by
  rw [threeOpSum_eq_opAdd_right,
    MonotoneOperator.zeroSet_opAdd_eq_image_fixedPoints_davisYinOp hA hB C hγ,
    Set.mem_image]
  exact ⟨fun ⟨zStar, hz, hzx⟩ ↦ ⟨zStar, hz, hzx.symm⟩,
    fun ⟨zStar, hz, hxz⟩ ↦ ⟨zStar, hz, hxz.symm⟩⟩

/-- **Averagedness of the Davis–Yin splitting operator** (Section 3.2, line 282, citing [20,
Theorem 28 in \S 10]): for maximally monotone $A, B : H \to \mathrm{Set}\, H$, $\beta$-cocoercive
$C : H \to H$ ($\beta > 0$), and $\gamma \in (0, 2\beta)$, `davisYinOp A B C γ` is
$\alpha$-averaged with $\alpha = \frac{2\beta}{4\beta - \gamma} \in (0, 1)$. -/
theorem isAveraged_davisYinOp {A B : H → Set H} {C : H → H} {β γ : ℝ}
    (hA : MonotoneOperator.IsMaximalMonotone A) (hB : MonotoneOperator.IsMaximalMonotone B)
    (hβ : 0 < β) (hC : IsCocoercive β C) (hγ : γ ∈ Set.Ioo (0 : ℝ) (2 * β)) :
    IsAveraged (2 * β / (4 * β - γ)) (davisYinOp A B C γ) :=
  MonotoneOperator.isAveraged_davisYinOp_of_lt hA hB hC hβ hγ.1 hγ.2

end DavisYinHilbertTheory

/-! ### Theorem 2: Convergence of $\ell_1$-Perturbed Davis–Yin Splitting -/

section PerturbedDavisYin

section AlgebraicRecursion

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Governing sequence $z^t$ of the perturbed Davis–Yin splitting iteration
`\label{eq:davis-yin-splitting-plus-v}` initialized at $z^0 = z_0$. -/
noncomputable def perturbedDavisYinZ (A B : H → Set H) (C : H → H) (γ : ℝ)
    (v_x v_y v_z : ℕ → H) (z₀ : H) : ℕ → H
  | 0 => z₀
  | t + 1 =>
      let zt := perturbedDavisYinZ A B C γ v_x v_y v_z z₀ t
      let xt := MonotoneOperator.resolvent B γ zt + v_x t
      let yt := MonotoneOperator.resolvent A γ ((2 : ℝ) • xt - zt - γ • C xt) + v_y t
      zt + yt - xt + v_z t

/-- Definitional recursion for `perturbedDavisYinZ`. -/
theorem perturbedDavisYinZ_def (A B : H → Set H) (C : H → H) (γ : ℝ)
    (v_x v_y v_z : ℕ → H) (z₀ : H) :
    ∀ t : ℕ,
      perturbedDavisYinZ A B C γ v_x v_y v_z z₀ t =
        match t with
        | 0 => z₀
        | k + 1 =>
            let zk := perturbedDavisYinZ A B C γ v_x v_y v_z z₀ k
            let xk := MonotoneOperator.resolvent B γ zk + v_x k
            let yk := MonotoneOperator.resolvent A γ ((2 : ℝ) • xk - zk - γ • C xk) + v_y k
            zk + yk - xk + v_z k
  | 0 => by rw [perturbedDavisYinZ]
  | _ + 1 => by rw [perturbedDavisYinZ]

@[simp, grind =]
theorem perturbedDavisYinZ_zero (A B : H → Set H) (C : H → H) (γ : ℝ)
    (v_x v_y v_z : ℕ → H) (z₀ : H) :
    perturbedDavisYinZ A B C γ v_x v_y v_z z₀ 0 = z₀ := by
  rw [perturbedDavisYinZ]

/-- First shadow sequence $x^t = J_{\gamma B}(z^t) + v_x^t$ of the perturbed Davis–Yin splitting
iteration `\label{eq:davis-yin-splitting-plus-v}`. -/
noncomputable def perturbedDavisYinX (A B : H → Set H) (C : H → H) (γ : ℝ)
    (v_x v_y v_z : ℕ → H) (z₀ : H) (t : ℕ) : H :=
  MonotoneOperator.resolvent B γ (perturbedDavisYinZ A B C γ v_x v_y v_z z₀ t) + v_x t

/-- Definitional formula for `perturbedDavisYinX`. -/
theorem perturbedDavisYinX_def (A B : H → Set H) (C : H → H) (γ : ℝ)
    (v_x v_y v_z : ℕ → H) (z₀ : H) (t : ℕ) :
    perturbedDavisYinX A B C γ v_x v_y v_z z₀ t =
      MonotoneOperator.resolvent B γ (perturbedDavisYinZ A B C γ v_x v_y v_z z₀ t) + v_x t := by
  unfold perturbedDavisYinX
  rfl

@[simp, grind =]
theorem perturbedDavisYinX_apply (A B : H → Set H) (C : H → H) (γ : ℝ)
    (v_x v_y v_z : ℕ → H) (z₀ : H) (t : ℕ) :
    perturbedDavisYinX A B C γ v_x v_y v_z z₀ t =
      MonotoneOperator.resolvent B γ (perturbedDavisYinZ A B C γ v_x v_y v_z z₀ t) + v_x t := by
  unfold perturbedDavisYinX
  rfl

/-- Second shadow sequence $y^t = J_{\gamma A}(2 x^t - z^t - \gamma C(x^t)) + v_y^t$ of the
perturbed Davis–Yin splitting iteration `\label{eq:davis-yin-splitting-plus-v}`. -/
noncomputable def perturbedDavisYinY (A B : H → Set H) (C : H → H) (γ : ℝ)
    (v_x v_y v_z : ℕ → H) (z₀ : H) (t : ℕ) : H :=
  let zt := perturbedDavisYinZ A B C γ v_x v_y v_z z₀ t
  let xt := perturbedDavisYinX A B C γ v_x v_y v_z z₀ t
  MonotoneOperator.resolvent A γ ((2 : ℝ) • xt - zt - γ • C xt) + v_y t

/-- Definitional formula for `perturbedDavisYinY`. -/
theorem perturbedDavisYinY_def (A B : H → Set H) (C : H → H) (γ : ℝ)
    (v_x v_y v_z : ℕ → H) (z₀ : H) (t : ℕ) :
    perturbedDavisYinY A B C γ v_x v_y v_z z₀ t =
      MonotoneOperator.resolvent A γ
        ((2 : ℝ) • perturbedDavisYinX A B C γ v_x v_y v_z z₀ t -
          perturbedDavisYinZ A B C γ v_x v_y v_z z₀ t -
          γ • C (perturbedDavisYinX A B C γ v_x v_y v_z z₀ t)) + v_y t := by
  unfold perturbedDavisYinY
  rfl

@[simp, grind =]
theorem perturbedDavisYinY_apply (A B : H → Set H) (C : H → H) (γ : ℝ)
    (v_x v_y v_z : ℕ → H) (z₀ : H) (t : ℕ) :
    perturbedDavisYinY A B C γ v_x v_y v_z z₀ t =
      MonotoneOperator.resolvent A γ
        ((2 : ℝ) • perturbedDavisYinX A B C γ v_x v_y v_z z₀ t -
          perturbedDavisYinZ A B C γ v_x v_y v_z z₀ t -
          γ • C (perturbedDavisYinX A B C γ v_x v_y v_z z₀ t)) + v_y t := by
  unfold perturbedDavisYinY
  rfl

/-- One-step recursion $z^{t+1} = z^t + y^t - x^t + v_z^t$ for `perturbedDavisYinZ` in terms of
`perturbedDavisYinX` and `perturbedDavisYinY`. -/
@[simp, grind =]
theorem perturbedDavisYinZ_succ (A B : H → Set H) (C : H → H) (γ : ℝ)
    (v_x v_y v_z : ℕ → H) (z₀ : H) (t : ℕ) :
    perturbedDavisYinZ A B C γ v_x v_y v_z z₀ (t + 1) =
      perturbedDavisYinZ A B C γ v_x v_y v_z z₀ t +
        perturbedDavisYinY A B C γ v_x v_y v_z z₀ t -
        perturbedDavisYinX A B C γ v_x v_y v_z z₀ t + v_z t := by
  rw [perturbedDavisYinZ, perturbedDavisYinY_apply, perturbedDavisYinX_apply]

/-- The corrected compact lumped perturbation $v^t$ (repairing `\label{eq:dys-v-compact}`) such
that $z^{t+1} = T_{DY}(z^t) + v^t$:
$$v^t = v_z^t + v_y^t - v_x^t + J_{\gamma A}(2(J_{\gamma B}(z^t) + v_x^t) - z^t -
\gamma C(J_{\gamma B}(z^t) + v_x^t)) - J_{\gamma A}(2 J_{\gamma B}(z^t) - z^t -
\gamma C(J_{\gamma B}(z^t))).$$ -/
noncomputable def perturbedDavisYinCompactV (A B : H → Set H) (C : H → H) (γ : ℝ)
    (v_x v_y v_z : ℕ → H) (z₀ : H) (t : ℕ) : H :=
  let zt := perturbedDavisYinZ A B C γ v_x v_y v_z z₀ t
  let xt := perturbedDavisYinX A B C γ v_x v_y v_z z₀ t
  let xBar := MonotoneOperator.resolvent B γ zt
  v_z t + v_y t - v_x t +
    (MonotoneOperator.resolvent A γ ((2 : ℝ) • xt - zt - γ • C xt) -
      MonotoneOperator.resolvent A γ ((2 : ℝ) • xBar - zt - γ • C xBar))

/-- Definitional formula for `perturbedDavisYinCompactV`. -/
theorem perturbedDavisYinCompactV_def (A B : H → Set H) (C : H → H) (γ : ℝ)
    (v_x v_y v_z : ℕ → H) (z₀ : H) (t : ℕ) :
    perturbedDavisYinCompactV A B C γ v_x v_y v_z z₀ t =
      let zt := perturbedDavisYinZ A B C γ v_x v_y v_z z₀ t
      let xt := perturbedDavisYinX A B C γ v_x v_y v_z z₀ t
      let xBar := MonotoneOperator.resolvent B γ zt
      v_z t + v_y t - v_x t +
        (MonotoneOperator.resolvent A γ ((2 : ℝ) • xt - zt - γ • C xt) -
          MonotoneOperator.resolvent A γ ((2 : ℝ) • xBar - zt - γ • C xBar)) := by
  unfold perturbedDavisYinCompactV
  rfl

/-- **Compact fixed-point recursion** (`\label{eq:davis-yin-splitting-plus-v-compact}`,
repaired `\label{eq:dys-v-compact}`): the perturbed Davis–Yin governing sequence satisfies
$z^{t+1} = T_{DY}(z^t) + v^t$. -/
theorem perturbedDavisYinZ_succ_eq_davisYinOp_add (A B : H → Set H) (C : H → H) (γ : ℝ)
    (v_x v_y v_z : ℕ → H) (z₀ : H) (t : ℕ) :
    perturbedDavisYinZ A B C γ v_x v_y v_z z₀ (t + 1) =
      davisYinOp A B C γ (perturbedDavisYinZ A B C γ v_x v_y v_z z₀ t) +
        perturbedDavisYinCompactV A B C γ v_x v_y v_z z₀ t := by
  rw [perturbedDavisYinZ_succ, perturbedDavisYinY_apply, davisYinOp_apply,
    perturbedDavisYinCompactV_def]
  simp only [perturbedDavisYinX_apply]
  abel

end AlgebraicRecursion

section Theorem2Convergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **General pointwise norm bound on the lumped Davis–Yin perturbation $v^t$** for any
$\gamma > 0$:
$$\|v^t\| \le \|v_z^t\| + \|v_y^t\| + \left(3 + \frac{\gamma}{\beta}\right) \|v_x^t\|.$$ -/
theorem norm_perturbedDavisYinCompactV_le {A : H → Set H} (B : H → Set H) {C : H → H} {β γ : ℝ}
    (hA : MonotoneOperator.IsMaximalMonotone A) (hβ : 0 < β) (hC : IsCocoercive β C)
    (hγ : 0 < γ) (v_x v_y v_z : ℕ → H) (z₀ : H) (t : ℕ) :
    ‖perturbedDavisYinCompactV A B C γ v_x v_y v_z z₀ t‖ ≤
      ‖v_z t‖ + ‖v_y t‖ + (3 + γ / β) * ‖v_x t‖ := by
  set zt := perturbedDavisYinZ A B C γ v_x v_y v_z z₀ t
  set xBar := MonotoneOperator.resolvent B γ zt
  set xt := xBar + v_x t
  set u₁ := (2 : ℝ) • xt - zt - γ • C xt
  set u₂ := (2 : ℝ) • xBar - zt - γ • C xBar
  have hJA_lip : LipschitzWith 1 (MonotoneOperator.resolvent A γ) :=
    (hA.isFirmlyNonexpansive_resolvent hγ).lipschitzWith_one
  have hJA_diff : ‖MonotoneOperator.resolvent A γ u₁ - MonotoneOperator.resolvent A γ u₂‖ ≤
      ‖u₁ - u₂‖ := by
    simpa [dist_eq_norm] using hJA_lip.dist_le_mul u₁ u₂
  have hu_diff : u₁ - u₂ = (2 : ℝ) • v_x t - γ • (C xt - C xBar) := by
    dsimp only [u₁, u₂, xt]
    module
  have hC_diff : ‖C xt - C xBar‖ ≤ β⁻¹ * ‖v_x t‖ := by
    have h := hC.norm_sub_le hβ xt xBar
    rwa [show xt - xBar = v_x t by dsimp only [xt]; abel] at h
  have hu_norm : ‖u₁ - u₂‖ ≤ (2 + γ / β) * ‖v_x t‖ := by
    rw [hu_diff]
    calc ‖(2 : ℝ) • v_x t - γ • (C xt - C xBar)‖
        ≤ ‖(2 : ℝ) • v_x t‖ + ‖γ • (C xt - C xBar)‖ := norm_sub_le _ _
      _ = 2 * ‖v_x t‖ + γ * ‖C xt - C xBar‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg zero_le_two, Real.norm_of_nonneg hγ.le]
      _ ≤ 2 * ‖v_x t‖ + γ * (β⁻¹ * ‖v_x t‖) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hC_diff hγ.le)
      _ = (2 + γ / β) * ‖v_x t‖ := by ring
  rw [perturbedDavisYinCompactV_def]
  change ‖(v_z t + v_y t - v_x t) +
    (MonotoneOperator.resolvent A γ u₁ - MonotoneOperator.resolvent A γ u₂)‖ ≤ _
  calc ‖(v_z t + v_y t - v_x t) +
          (MonotoneOperator.resolvent A γ u₁ - MonotoneOperator.resolvent A γ u₂)‖
      ≤ ‖v_z t + v_y t - v_x t‖ +
          ‖MonotoneOperator.resolvent A γ u₁ - MonotoneOperator.resolvent A γ u₂‖ :=
        norm_add_le _ _
    _ ≤ (‖v_z t + v_y t‖ + ‖v_x t‖) + ‖u₁ - u₂‖ :=
        add_le_add (norm_sub_le _ _) hJA_diff
    _ ≤ (‖v_z t‖ + ‖v_y t‖ + ‖v_x t‖) + (2 + γ / β) * ‖v_x t‖ :=
        add_le_add (add_le_add (norm_add_le _ _) le_rfl) hu_norm
    _ = ‖v_z t‖ + ‖v_y t‖ + (3 + γ / β) * ‖v_x t‖ := by ring

/-- **Sharp pointwise norm bound on $v^t$ for $\gamma \in (0, 4\beta]$** (recovering the paper's
$(2 + \gamma/\beta)$ bound of `main.tex:291` on the corrected formula): using the reflected
resolvent $R_{\gamma A} = 2 J_{\gamma A} - \mathrm{Id}$ (`1`-Lipschitz) and cocoercivity of $C$,
$$\|v^t\| \le \|v_z^t\| + \|v_y^t\| + \left(1 + \frac{\gamma}{2\beta}\right)\|v_x^t\|
\le \|v_z^t\| + \|v_y^t\| + \left(2 + \frac{\gamma}{\beta}\right)\|v_x^t\|.$$ -/
theorem norm_perturbedDavisYinCompactV_le_sharp {A : H → Set H} (B : H → Set H) {C : H → H}
    {β γ : ℝ} (hA : MonotoneOperator.IsMaximalMonotone A) (hβ : 0 < β)
    (hC : IsCocoercive β C) (hγ0 : 0 < γ) (hγ4 : γ ≤ 4 * β)
    (v_x v_y v_z : ℕ → H) (z₀ : H) (t : ℕ) :
    ‖perturbedDavisYinCompactV A B C γ v_x v_y v_z z₀ t‖ ≤
      ‖v_z t‖ + ‖v_y t‖ + (1 + γ / (2 * β)) * ‖v_x t‖ ∧
    ‖perturbedDavisYinCompactV A B C γ v_x v_y v_z z₀ t‖ ≤
      ‖v_z t‖ + ‖v_y t‖ + (2 + γ / β) * ‖v_x t‖ := by
  set zt := perturbedDavisYinZ A B C γ v_x v_y v_z z₀ t
  set xBar := MonotoneOperator.resolvent B γ zt
  set xt := xBar + v_x t
  set u₁ := (2 : ℝ) • xt - zt - γ • C xt
  set u₂ := (2 : ℝ) • xBar - zt - γ • C xBar
  set R_A := reflectedResolvent A γ
  have hR_lip : LipschitzWith 1 R_A :=
    lipschitzWith_one_reflectedResolvent hA hγ0
  have hR_diff : ‖R_A u₁ - R_A u₂‖ ≤ ‖u₁ - u₂‖ := by
    simpa [dist_eq_norm] using hR_lip.dist_le_mul u₁ u₂
  have hC_diff : ‖C xt - C xBar‖ ≤ β⁻¹ * ‖v_x t‖ := by
    have h := hC.norm_sub_le hβ xt xBar
    rwa [show xt - xBar = v_x t by dsimp only [xt]; abel] at h
  have hu_diff : u₁ - u₂ = (2 : ℝ) • v_x t - γ • (C xt - C xBar) := by
    dsimp only [u₁, u₂, xt]
    module
  have hu_sq : ‖u₁ - u₂‖ ^ 2 ≤ 4 * ‖v_x t‖ ^ 2 := by
    have hcoco : β * ‖C xt - C xBar‖ ^ 2 ≤ ⟪C xt - C xBar, v_x t⟫_ℝ := by
      have h := hC xt xBar
      rwa [show xt - xBar = v_x t by dsimp only [xt]; abel] at h
    rw [hu_diff, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg zero_le_two, Real.norm_of_nonneg hγ0.le, mul_pow, mul_pow,
      real_inner_smul_left, real_inner_smul_right,
      show ⟪v_x t, C xt - C xBar⟫_ℝ = ⟪C xt - C xBar, v_x t⟫_ℝ from real_inner_comm _ _]
    have hrem : 0 ≤ γ * (4 * β - γ) * ‖C xt - C xBar‖ ^ 2 := by
      have hsub : 0 ≤ 4 * β - γ := sub_nonneg.mpr hγ4
      positivity
    have hmul : 4 * γ * (β * ‖C xt - C xBar‖ ^ 2) ≤ 4 * γ * ⟪C xt - C xBar, v_x t⟫_ℝ :=
      mul_le_mul_of_nonneg_left hcoco (by positivity)
    linarith
  have hu_le : ‖u₁ - u₂‖ ≤ 2 * ‖v_x t‖ := by
    have hsq : ‖u₁ - u₂‖ ^ 2 ≤ (2 * ‖v_x t‖) ^ 2 := by linarith
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hsplit : -v_x t +
      (MonotoneOperator.resolvent A γ u₁ - MonotoneOperator.resolvent A γ u₂) =
      (-(γ / 2) • (C xt - C xBar)) + (1 / 2 : ℝ) • (R_A u₁ - R_A u₂) := by
    have h1 : (2 : ℝ) • (MonotoneOperator.resolvent A γ u₁ - MonotoneOperator.resolvent A γ u₂) =
        (u₁ - u₂) + (R_A u₁ - R_A u₂) := by
      dsimp only [R_A]
      rw [reflectedResolvent_apply, reflectedResolvent_apply]
      module
    have h2 : (2 : ℝ) • (-v_x t +
        (MonotoneOperator.resolvent A γ u₁ - MonotoneOperator.resolvent A γ u₂)) =
        (2 : ℝ) • (-(γ / 2) • (C xt - C xBar) + (1 / 2 : ℝ) • (R_A u₁ - R_A u₂)) := by
      rw [smul_add, h1, hu_diff]
      module
    exact smul_right_injective H two_ne_zero h2
  have hmid_le : ‖-v_x t +
      (MonotoneOperator.resolvent A γ u₁ - MonotoneOperator.resolvent A γ u₂)‖ ≤
      (1 + γ / (2 * β)) * ‖v_x t‖ := by
    rw [hsplit]
    calc ‖-(γ / 2) • (C xt - C xBar) + (1 / 2 : ℝ) • (R_A u₁ - R_A u₂)‖
        ≤ ‖-(γ / 2) • (C xt - C xBar)‖ + ‖(1 / 2 : ℝ) • (R_A u₁ - R_A u₂)‖ := norm_add_le _ _
      _ = (γ / 2) * ‖C xt - C xBar‖ + (1 / 2 : ℝ) * ‖R_A u₁ - R_A u₂‖ := by
          rw [neg_smul, norm_neg, norm_smul, norm_smul,
            Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      _ ≤ (γ / 2) * (β⁻¹ * ‖v_x t‖) + (1 / 2 : ℝ) * (2 * ‖v_x t‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hC_diff (by positivity))
            (mul_le_mul_of_nonneg_left (hR_diff.trans hu_le) (by positivity))
      _ = (1 + γ / (2 * β)) * ‖v_x t‖ := by ring
  have hsharp : ‖perturbedDavisYinCompactV A B C γ v_x v_y v_z z₀ t‖ ≤
      ‖v_z t‖ + ‖v_y t‖ + (1 + γ / (2 * β)) * ‖v_x t‖ := by
    rw [perturbedDavisYinCompactV_def]
    change ‖(v_z t + v_y t - v_x t) +
      (MonotoneOperator.resolvent A γ u₁ - MonotoneOperator.resolvent A γ u₂)‖ ≤ _
    rw [show (v_z t + v_y t - v_x t) +
        (MonotoneOperator.resolvent A γ u₁ - MonotoneOperator.resolvent A γ u₂) =
        (v_z t + v_y t) + (-v_x t +
          (MonotoneOperator.resolvent A γ u₁ - MonotoneOperator.resolvent A γ u₂)) by abel]
    calc ‖(v_z t + v_y t) + (-v_x t +
            (MonotoneOperator.resolvent A γ u₁ - MonotoneOperator.resolvent A γ u₂))‖
        ≤ ‖v_z t + v_y t‖ + ‖-v_x t +
            (MonotoneOperator.resolvent A γ u₁ - MonotoneOperator.resolvent A γ u₂)‖ :=
          norm_add_le _ _
      _ ≤ (‖v_z t‖ + ‖v_y t‖) + (1 + γ / (2 * β)) * ‖v_x t‖ :=
          add_le_add (norm_add_le _ _) hmid_le
      _ = ‖v_z t‖ + ‖v_y t‖ + (1 + γ / (2 * β)) * ‖v_x t‖ := by ring
  have hcoef : (1 + γ / (2 * β)) * ‖v_x t‖ ≤ (2 + γ / β) * ‖v_x t‖ := by
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hdiv : γ / (2 * β) ≤ γ / β := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      have hinv : (2 * β)⁻¹ ≤ β⁻¹ := inv_anti₀ hβ (by linarith)
      exact mul_le_mul_of_nonneg_left hinv hγ0.le
    linarith
  exact ⟨hsharp, hsharp.trans (by linarith)⟩

/-- **Summability of the lumped Davis–Yin perturbation $v^t$** (proof of Theorem 2, line 293):
if $\bm{v}_x, \bm{v}_y, \bm{v}_z \in \ell_1$, then
`perturbedDavisYinCompactV A B C γ v_x v_y v_z z₀` belongs to $\ell_1$. -/
theorem isSummableSeq_perturbedDavisYinCompactV {A : H → Set H} (B : H → Set H) {C : H → H}
    {β γ : ℝ} (hA : MonotoneOperator.IsMaximalMonotone A) (hβ : 0 < β) (hC : IsCocoercive β C)
    (hγ : 0 < γ) {v_x v_y v_z : ℕ → H}
    (hv_x : IsSummableSeq v_x) (hv_y : IsSummableSeq v_y) (hv_z : IsSummableSeq v_z) (z₀ : H) :
    IsSummableSeq (perturbedDavisYinCompactV A B C γ v_x v_y v_z z₀) := by
  have hdom : Summable (fun t ↦ ‖v_z t‖ + ‖v_y t‖ + (3 + γ / β) * ‖v_x t‖) :=
    Summable.add (Summable.add (isSummableSeq_iff.mp hv_z) (isSummableSeq_iff.mp hv_y))
      ((isSummableSeq_iff.mp hv_x).mul_left (3 + γ / β))
  exact IsSummableSeq.of_norm_le hdom
    (norm_perturbedDavisYinCompactV_le B hA hβ hC hγ v_x v_y v_z z₀)

omit [CompleteSpace H] in
/-- Any recursion $z^{t+1} = T(z^t) + v^t$ driven by an $\alpha$-averaged operator $T : H \to H$
($\alpha \in (0, 1)$) coincides with `perturbedKMIter N α v (z 0)` for a $1$-Lipschitz operator
$N : H \to H$ satisfying $\mathrm{fix}_N = \mathrm{fix}_T$. -/
theorem exists_lipschitzWith_one_perturbedKMIter_of_isAveraged {T : H → H} {α : ℝ}
    (hT : IsAveraged α T) {z v : ℕ → H} (hz : ∀ t : ℕ, z (t + 1) = T (z t) + v t) :
    ∃ N : H → H,
      LipschitzWith 1 N ∧
      Function.fixedPoints N = Function.fixedPoints T ∧
      z = perturbedKMIter N α v (z 0) := by
  obtain ⟨⟨hα0, _⟩, N, hN, hTN⟩ := isAveraged_iff.mp hT
  have hfix : Function.fixedPoints N = Function.fixedPoints T := by
    ext x
    simp only [Function.mem_fixedPoints_iff]
    rw [hTN x]
    constructor
    · intro hNx
      rw [hNx]
      module
    · intro hTx
      have hsmul : α • (N x - x) = 0 := by
        calc α • (N x - x) = ((1 - α) • x + α • N x) - x := by module
          _ = x - x := by rw [hTx]
          _ = 0 := sub_self x
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsmul).resolve_left hα0.ne')
  have heq : z = perturbedKMIter N α v (z 0) := by
    funext t
    induction t with
    | zero => rw [perturbedKMIter_zero]
    | succ t ih =>
      rw [hz t, perturbedKMIter_succ, ← ih, hTN (z t)]
      module
  exact ⟨N, hN, hfix, heq⟩

/-- **Theorem 2, Hilbert-Space Weak Convergence of $z^t$ and Shadow Residual Decay**: for
maximally monotone $A, B : H \to \mathrm{Set}\, H$
and $\beta$-cocoercive $C : H \to H$ ($\beta > 0$) on a real Hilbert space $H$ with
$\mathrm{zer}_{A + B + C} \neq \emptyset$, step size $\gamma \in (0, 2\beta)$, and summable
perturbations $\bm{v}_x, \bm{v}_y, \bm{v}_z \in \ell_1$, the governing sequence
`perturbedDavisYinZ A B C γ v_x v_y v_z z₀` is asymptotically regular, satisfies
$\|y^t - x^t\| \to 0$, and converges weakly to a unique fixed point
$z^\star \in \mathrm{fix}_{T_{DY}}$ whose resolvent projection $x^\star = J_{\gamma B}(z^\star)$
belongs to $\mathrm{zer}_{A + B + C}$. -/
theorem existsUnique_mem_and_tendsto_toWeakSpace_perturbedDavisYinZ
    {A B : H → Set H} {C : H → H} {β γ : ℝ}
    (hA : MonotoneOperator.IsMaximalMonotone A) (hB : MonotoneOperator.IsMaximalMonotone B)
    (hβ : 0 < β) (hC : IsCocoercive β C)
    (hzer : (MonotoneOperator.zeroSet (threeOpSum A B C)).Nonempty)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) (2 * β))
    {v_x v_y v_z : ℕ → H}
    (hv_x : IsSummableSeq v_x) (hv_y : IsSummableSeq v_y) (hv_z : IsSummableSeq v_z) (z₀ : H) :
    IsAsymptoticallyRegularSeq (perturbedDavisYinZ A B C γ v_x v_y v_z z₀) ∧
      Tendsto (fun t ↦ ‖perturbedDavisYinY A B C γ v_x v_y v_z z₀ t -
        perturbedDavisYinX A B C γ v_x v_y v_z z₀ t‖) atTop (𝓝 0) ∧
      ∃! zStar : H, zStar ∈ Function.fixedPoints (davisYinOp A B C γ) ∧
        MonotoneOperator.resolvent B γ zStar ∈ MonotoneOperator.zeroSet (threeOpSum A B C) ∧
        Tendsto (fun t ↦ toWeakSpace ℝ H (perturbedDavisYinZ A B C γ v_x v_y v_z z₀ t))
          atTop (𝓝 (toWeakSpace ℝ H zStar)) := by
  have havg : IsAveraged (2 * β / (4 * β - γ)) (davisYinOp A B C γ) :=
    isAveraged_davisYinOp hA hB hβ hC hγ
  have hα : 2 * β / (4 * β - γ) ∈ Set.Ioo (0 : ℝ) 1 := (isAveraged_iff.mp havg).1
  obtain ⟨x₀Star, hx₀Star⟩ := hzer
  obtain ⟨z₀Star, hz₀Star, -⟩ :=
    (mem_zeroSet_threeOpSum_iff_exists_fixedPoint_davisYinOp hA hB hγ.1).mp hx₀Star
  have hfix : (Function.fixedPoints (davisYinOp A B C γ)).Nonempty := ⟨z₀Star, hz₀Star⟩
  set z := perturbedDavisYinZ A B C γ v_x v_y v_z z₀
  set v := perturbedDavisYinCompactV A B C γ v_x v_y v_z z₀
  have hv : IsSummableSeq v :=
    isSummableSeq_perturbedDavisYinCompactV B hA hβ hC hγ.1 hv_x hv_y hv_z z₀
  obtain ⟨N, hN_lip, hN_fix, hz_eq⟩ :=
    exists_lipschitzWith_one_perturbedKMIter_of_isAveraged havg
      (perturbedDavisYinZ_succ_eq_davisYinOp_add A B C γ v_x v_y v_z z₀)
  have hz_eq' : z = perturbedKMIter N (2 * β / (4 * β - γ)) v z₀ := hz_eq
  have hfixN : (Function.fixedPoints N).Nonempty := hN_fix.symm ▸ hfix
  have hasymp : IsAsymptoticallyRegularSeq z := by
    rw [hz_eq']
    exact isAsymptoticallyRegularSeq_perturbedKMIter hN_lip hfixN hα hv z₀
  have hyx_lim : Tendsto (fun t ↦ ‖perturbedDavisYinY A B C γ v_x v_y v_z z₀ t -
      perturbedDavisYinX A B C γ v_x v_y v_z z₀ t‖) atTop (𝓝 0) := by
    have hbound : ∀ t, ‖perturbedDavisYinY A B C γ v_x v_y v_z z₀ t -
        perturbedDavisYinX A B C γ v_x v_y v_z z₀ t‖ ≤
        ‖z t - z (t + 1)‖ + ‖v_z t‖ := fun t ↦ by
      have hid : perturbedDavisYinY A B C γ v_x v_y v_z z₀ t -
          perturbedDavisYinX A B C γ v_x v_y v_z z₀ t =
          (z (t + 1) - z t) - v_z t := by
        rw [show z (t + 1) = z t + perturbedDavisYinY A B C γ v_x v_y v_z z₀ t -
          perturbedDavisYinX A B C γ v_x v_y v_z z₀ t + v_z t from
          perturbedDavisYinZ_succ A B C γ v_x v_y v_z z₀ t]
        abel
      rw [hid]
      calc ‖(z (t + 1) - z t) - v_z t‖
          ≤ ‖z (t + 1) - z t‖ + ‖v_z t‖ := norm_sub_le _ _
        _ = ‖z t - z (t + 1)‖ + ‖v_z t‖ := by rw [norm_sub_rev]
    have hrhs : Tendsto (fun t ↦ ‖z t - z (t + 1)‖ + ‖v_z t‖) atTop (𝓝 0) := by
      simpa using (isAsymptoticallyRegularSeq_iff.mp hasymp).add hv_z.tendsto_norm_atTop_zero
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hrhs
  have hweak : ∃! zStar : H, zStar ∈ Function.fixedPoints (davisYinOp A B C γ) ∧
      MonotoneOperator.resolvent B γ zStar ∈ MonotoneOperator.zeroSet (threeOpSum A B C) ∧
      Tendsto (fun t ↦ toWeakSpace ℝ H (z t)) atTop (𝓝 (toWeakSpace ℝ H zStar)) := by
    obtain ⟨zStar, ⟨hz_memN, hz_lim⟩, hz_uniq⟩ :=
      existsUnique_mem_and_tendsto_toWeakSpace_perturbedKMIter hN_lip hfixN hα hv z₀
    rw [← hz_eq'] at hz_lim
    have hz_mem : zStar ∈ Function.fixedPoints (davisYinOp A B C γ) := hN_fix ▸ hz_memN
    have hx_mem :
        MonotoneOperator.resolvent B γ zStar ∈ MonotoneOperator.zeroSet (threeOpSum A B C) :=
      davisYinX_mem_zeroSet_threeOpSum_of_mem_fixedPoints hA hB hγ.1 hz_mem
    refine ⟨zStar, ⟨hz_mem, hx_mem, hz_lim⟩, ?_⟩
    rintro w ⟨hw_mem, -, hw_lim⟩
    rw [hz_eq'] at hw_lim
    exact hz_uniq w ⟨hN_fix.symm ▸ hw_mem, hw_lim⟩
  exact ⟨hasymp, hyx_lim, hweak⟩

/-- **Theorem 2**: in a finite-dimensional real inner
product space $H$, let $A, B : H \to \mathrm{Set}\, H$ be maximally monotone and $C : H \to H$ be
$\beta$-cocoercive ($\beta > 0$) such that $\mathrm{zer}_{A + B + C} \neq \emptyset$. Then for any
$\gamma \in (0, 2\beta)$, any initial condition $z^0 \in H$, and any perturbation sequences
$\bm{v}_x, \bm{v}_y, \bm{v}_z \in \ell_1$, the governing sequence $z^t$ converges to a unique fixed
point $z^\star \in \mathrm{fix}_{T_{DY}}$, and both shadow sequences $x^t$ and $y^t$ generated by
`\label{eq:davis-yin-splitting-plus-v}` converge to the solution
$x^\star = J_{\gamma B}(z^\star) \in \mathrm{zer}_{A + B + C}$ of the monotone inclusion problem
`\label{eq:monotone-inclusion}`. -/
theorem davis_yin_plus_v_convergence [FiniteDimensional ℝ H]
    {A B : H → Set H} {C : H → H} {β γ : ℝ}
    (hA : MonotoneOperator.IsMaximalMonotone A) (hB : MonotoneOperator.IsMaximalMonotone B)
    (hβ : 0 < β) (hC : IsCocoercive β C)
    (hzer : (MonotoneOperator.zeroSet (threeOpSum A B C)).Nonempty)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) (2 * β))
    {v_x v_y v_z : ℕ → H}
    (hv_x : IsSummableSeq v_x) (hv_y : IsSummableSeq v_y) (hv_z : IsSummableSeq v_z) (z₀ : H) :
    ∃! zStar : H, zStar ∈ Function.fixedPoints (davisYinOp A B C γ) ∧
      MonotoneOperator.resolvent B γ zStar ∈ MonotoneOperator.zeroSet (threeOpSum A B C) ∧
      Tendsto (perturbedDavisYinZ A B C γ v_x v_y v_z z₀) atTop (𝓝 zStar) ∧
      Tendsto (perturbedDavisYinX A B C γ v_x v_y v_z z₀) atTop
        (𝓝 (MonotoneOperator.resolvent B γ zStar)) ∧
      Tendsto (perturbedDavisYinY A B C γ v_x v_y v_z z₀) atTop
        (𝓝 (MonotoneOperator.resolvent B γ zStar)) := by
  have havg : IsAveraged (2 * β / (4 * β - γ)) (davisYinOp A B C γ) :=
    isAveraged_davisYinOp hA hB hβ hC hγ
  have hα : 2 * β / (4 * β - γ) ∈ Set.Ioo (0 : ℝ) 1 := (isAveraged_iff.mp havg).1
  obtain ⟨x₀Star, hx₀Star⟩ := hzer
  obtain ⟨z₀Star, hz₀Star, -⟩ :=
    (mem_zeroSet_threeOpSum_iff_exists_fixedPoint_davisYinOp hA hB hγ.1).mp hx₀Star
  have hfix : (Function.fixedPoints (davisYinOp A B C γ)).Nonempty := ⟨z₀Star, hz₀Star⟩
  set z := perturbedDavisYinZ A B C γ v_x v_y v_z z₀
  set v := perturbedDavisYinCompactV A B C γ v_x v_y v_z z₀
  have hv : IsSummableSeq v :=
    isSummableSeq_perturbedDavisYinCompactV B hA hβ hC hγ.1 hv_x hv_y hv_z z₀
  obtain ⟨N, hN_lip, hN_fix, hz_eq⟩ :=
    exists_lipschitzWith_one_perturbedKMIter_of_isAveraged havg
      (perturbedDavisYinZ_succ_eq_davisYinOp_add A B C γ v_x v_y v_z z₀)
  have hz_eq' : z = perturbedKMIter N (2 * β / (4 * β - γ)) v z₀ := hz_eq
  have hfixN : (Function.fixedPoints N).Nonempty := hN_fix.symm ▸ hfix
  obtain ⟨zStar, ⟨hzStar_memN, hzStar_lim⟩, hzStar_uniq⟩ :=
    existsUnique_mem_and_tendsto_perturbedKMIter hN_lip hfixN hα hv z₀
  have hzStar_mem : zStar ∈ Function.fixedPoints (davisYinOp A B C γ) := hN_fix ▸ hzStar_memN
  have hz_lim : Tendsto z atTop (𝓝 zStar) := by
    rw [hz_eq']
    exact hzStar_lim
  set xStar := MonotoneOperator.resolvent B γ zStar
  have hxStar_mem : xStar ∈ MonotoneOperator.zeroSet (threeOpSum A B C) :=
    davisYinX_mem_zeroSet_threeOpSum_of_mem_fixedPoints hA hB hγ.1 hzStar_mem
  have hJB_cont : Continuous (MonotoneOperator.resolvent B γ) :=
    (hB.isFirmlyNonexpansive_resolvent hγ.1).lipschitzWith_one.continuous
  have hx_lim : Tendsto (perturbedDavisYinX A B C γ v_x v_y v_z z₀) atTop (𝓝 xStar) := by
    have h1 : Tendsto (fun t ↦ MonotoneOperator.resolvent B γ (z t) + v_x t)
        atTop (𝓝 (xStar + 0)) :=
      ((hJB_cont.tendsto zStar).comp hz_lim).add hv_x.tendsto_atTop_zero
    rw [add_zero] at h1
    exact h1
  have hy_lim : Tendsto (perturbedDavisYinY A B C γ v_x v_y v_z z₀) atTop (𝓝 xStar) := by
    have hdiff_lim : Tendsto (fun t ↦ z (t + 1) - z t) atTop (𝓝 (zStar - zStar)) :=
      (hz_lim.comp (tendsto_add_atTop_nat 1)).sub hz_lim
    rw [sub_self] at hdiff_lim
    have hcomb : Tendsto
        (fun t ↦ perturbedDavisYinX A B C γ v_x v_y v_z z₀ t + (z (t + 1) - z t) - v_z t)
        atTop (𝓝 (xStar + 0 - 0)) :=
      (hx_lim.add hdiff_lim).sub hv_z.tendsto_atTop_zero
    rw [add_zero, sub_zero] at hcomb
    refine hcomb.congr fun t ↦ ?_
    rw [show z (t + 1) = z t + perturbedDavisYinY A B C γ v_x v_y v_z z₀ t -
      perturbedDavisYinX A B C γ v_x v_y v_z z₀ t + v_z t from
      perturbedDavisYinZ_succ A B C γ v_x v_y v_z z₀ t]
    abel
  refine ⟨zStar, ⟨hzStar_mem, hxStar_mem, hz_lim, hx_lim, hy_lim⟩, ?_⟩
  rintro w ⟨hw_mem, -, hw_lim, -, -⟩
  rw [hz_eq'] at hw_lim
  exact hzStar_uniq w ⟨hN_fix.symm ▸ hw_mem, hw_lim⟩

end Theorem2Convergence

end PerturbedDavisYin

/-! ### Errata B & C: Literal Formula Discrepancies in Proof of Theorem 2 -/

section DavisYinProofErrata

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Literal formula written at `main.tex:275` (`arXiv:2601.07665v2`):
$\mathrm{Id} - J_{\gamma B} + J_{\gamma A} \circ (2 R_{\gamma B} - \gamma C \circ J_{\gamma B})$,
containing an extraneous factor of `2` before $R_{\gamma B}$. -/
noncomputable def paperLiteralDavisYinOp (A B : H → Set H) (C : H → H) (γ : ℝ) (z : H) : H :=
  z - MonotoneOperator.resolvent B γ z +
    MonotoneOperator.resolvent A γ
      ((2 : ℝ) • reflectedResolvent B γ z - γ • C (MonotoneOperator.resolvent B γ z))

/-- Definitional formula for `paperLiteralDavisYinOp`. -/
theorem paperLiteralDavisYinOp_def (A B : H → Set H) (C : H → H) (γ : ℝ) (z : H) :
    paperLiteralDavisYinOp A B C γ z =
      z - MonotoneOperator.resolvent B γ z +
        MonotoneOperator.resolvent A γ
          ((2 : ℝ) • reflectedResolvent B γ z - γ • C (MonotoneOperator.resolvent B γ z)) := by
  unfold paperLiteralDavisYinOp
  rfl

/-- **Erratum B counterexample (`main.tex:275`, `arXiv:2601.07665v2`)**: even for maximally monotone
$A = B = 0$, $1$-cocoercive $C = 0$, and $\gamma = 1 \in (0, 2)$ on $\mathbb{R}$, the literal
formula at `main.tex:275` evaluates at $z = 1$ to $2 \neq 1 = T_{DY}(1)$ (failing both to equal
`davisYinOp` and to fix zeros of $A + B + C$). -/
theorem exists_paperLiteralDavisYinOp_ne_davisYinOp :
    ∃ (A B : ℝ → Set ℝ) (C : ℝ → ℝ) (γ z : ℝ),
      MonotoneOperator.IsMaximalMonotone A ∧
      MonotoneOperator.IsMaximalMonotone B ∧
      IsCocoercive 1 C ∧
      γ ∈ Set.Ioo (0 : ℝ) (2 * 1) ∧
      z ∈ MonotoneOperator.zeroSet (threeOpSum A B C) ∧
      z ∈ Function.fixedPoints (davisYinOp A B C γ) ∧
      paperLiteralDavisYinOp A B C γ z ≠ davisYinOp A B C γ z ∧
      paperLiteralDavisYinOp A B C γ z ≠ z := by
  let Z : ℝ → Set ℝ := MonotoneOperator.ofFun (0 : ℝ → ℝ)
  have hZ : MonotoneOperator.IsMaximalMonotone Z := MonotoneOperator.isMaximalMonotone_zero
  have hC : IsCocoercive 1 (0 : ℝ → ℝ) := fun x y ↦ by simp
  have hγ : (1 : ℝ) ∈ Set.Ioo (0 : ℝ) (2 * 1) := ⟨zero_lt_one, by norm_num⟩
  have hzer : (1 : ℝ) ∈ MonotoneOperator.zeroSet (threeOpSum Z Z 0) := by
    rw [mem_zeroSet_threeOpSum_iff]
    exact ⟨0, rfl, 0, rfl, by simp⟩
  have hfix : (1 : ℝ) ∈ Function.fixedPoints (davisYinOp Z Z 0 1) := by
    rw [Function.mem_fixedPoints_iff, davisYinOp_apply]
    simp only [Z, MonotoneOperator.resolvent_ofFun_zero, Pi.zero_apply, smul_zero, sub_zero]
    norm_num
  have hlit : paperLiteralDavisYinOp Z Z 0 1 1 = 2 := by
    rw [paperLiteralDavisYinOp_def, reflectedResolvent_apply]
    simp only [Z, MonotoneOperator.resolvent_ofFun_zero, Pi.zero_apply, smul_zero, sub_zero]
    norm_num
  have hdy : davisYinOp Z Z 0 1 1 = 1 := Function.mem_fixedPoints_iff.mp hfix
  exact ⟨Z, Z, 0, 1, 1, hZ, hZ, hC, hγ, hzer, hfix, by rw [hlit, hdy]; norm_num,
    by rw [hlit]; norm_num⟩

/-- Literal lumped perturbation formula written in `\eqref{eq:dys-v-compact}`
(`main.tex:278–280`, `arXiv:2601.07665v2`), with $v_x^t$ instead of $2 v_x^t$ and
$C(J_{\gamma B}(z^t + v_x^t))$ instead of $C(J_{\gamma B}(z^t) + v_x^t)$. -/
noncomputable def paperLiteralCompactV (A B : H → Set H) (C : H → H) (γ : ℝ)
    (v_x v_y v_z : ℕ → H) (z₀ : H) (t : ℕ) : H :=
  let zt := perturbedDavisYinZ A B C γ v_x v_y v_z z₀ t
  let xBar := MonotoneOperator.resolvent B γ zt
  v_z t + v_y t - v_x t -
    MonotoneOperator.resolvent A γ (reflectedResolvent B γ zt - γ • C xBar) +
    MonotoneOperator.resolvent A γ (reflectedResolvent B γ zt +
      v_x t - γ • C (MonotoneOperator.resolvent B γ (zt + v_x t)))

/-- Definitional formula for `paperLiteralCompactV`. -/
theorem paperLiteralCompactV_def (A B : H → Set H) (C : H → H) (γ : ℝ)
    (v_x v_y v_z : ℕ → H) (z₀ : H) (t : ℕ) :
    paperLiteralCompactV A B C γ v_x v_y v_z z₀ t =
      let zt := perturbedDavisYinZ A B C γ v_x v_y v_z z₀ t
      let xBar := MonotoneOperator.resolvent B γ zt
      v_z t + v_y t - v_x t -
        MonotoneOperator.resolvent A γ (reflectedResolvent B γ zt - γ • C xBar) +
        MonotoneOperator.resolvent A γ (reflectedResolvent B γ zt +
          v_x t - γ • C (MonotoneOperator.resolvent B γ (zt + v_x t))) := by
  unfold paperLiteralCompactV
  rfl

/-- **Erratum C counterexample (`main.tex:278–280`, `arXiv:2601.07665v2`)**: on $\mathbb{R}$ with
$A = B = 0$, $C = 0$, $\gamma = 1 \in (0, 2)$, $0 \in \mathrm{zer}_{A+B+C}$, $z^0 = 0$,
$v_x^0 = 1$ and $v_x^t = 0$ for $t \ge 1$, and $v_y^t = v_z^t \equiv 0$ (all in $\ell_1$), the true
iterate satisfies $z^1 = 1$, whereas $T_{DY}(z^0) + v^0_{\mathrm{lit}} = 0$ under
`\eqref{eq:dys-v-compact}` as written. -/
theorem exists_perturbedDavisYinZ_succ_ne_davisYinOp_add_paperLiteralCompactV :
    ∃ (A B : ℝ → Set ℝ) (C : ℝ → ℝ) (γ : ℝ) (v_x v_y v_z : ℕ → ℝ) (z₀ : ℝ) (t : ℕ),
      MonotoneOperator.IsMaximalMonotone A ∧
      MonotoneOperator.IsMaximalMonotone B ∧
      IsCocoercive 1 C ∧
      (MonotoneOperator.zeroSet (threeOpSum A B C)).Nonempty ∧
      γ ∈ Set.Ioo (0 : ℝ) (2 * 1) ∧
      IsSummableSeq v_x ∧ IsSummableSeq v_y ∧ IsSummableSeq v_z ∧
      perturbedDavisYinZ A B C γ v_x v_y v_z z₀ (t + 1) ≠
        davisYinOp A B C γ (perturbedDavisYinZ A B C γ v_x v_y v_z z₀ t) +
          paperLiteralCompactV A B C γ v_x v_y v_z z₀ t := by
  let Z : ℝ → Set ℝ := MonotoneOperator.ofFun (0 : ℝ → ℝ)
  have hZ : MonotoneOperator.IsMaximalMonotone Z := MonotoneOperator.isMaximalMonotone_zero
  have hC : IsCocoercive 1 (0 : ℝ → ℝ) := fun x y ↦ by simp
  have hzer : (MonotoneOperator.zeroSet (threeOpSum Z Z (0 : ℝ → ℝ))).Nonempty := by
    refine ⟨0, ?_⟩
    rw [mem_zeroSet_threeOpSum_iff]
    exact ⟨0, by simp [Z], 0, by simp [Z], by simp⟩
  have hγ : (1 : ℝ) ∈ Set.Ioo (0 : ℝ) (2 * 1) := ⟨zero_lt_one, by norm_num⟩
  let vx : ℕ → ℝ := fun t ↦ if t = 0 then 1 else 0
  have hvx : IsSummableSeq vx := by
    rw [isSummableSeq_iff]
    refine summable_of_ne_finset_zero (s := {0}) fun t ht ↦ ?_
    have ht0 : t ≠ 0 := by simpa using ht
    simp [vx, ht0]
  have hz1 : perturbedDavisYinZ Z Z (0 : ℝ → ℝ) 1 vx (0 : ℕ → ℝ) (0 : ℕ → ℝ) (0 : ℝ) 1 = 1 := by
    rw [perturbedDavisYinZ_succ, perturbedDavisYinZ_zero, perturbedDavisYinY_apply,
      perturbedDavisYinX_apply]
    simp [Z, MonotoneOperator.resolvent_ofFun_zero, vx]
    norm_num
  have hrhs : davisYinOp Z Z (0 : ℝ → ℝ) 1
        (perturbedDavisYinZ Z Z (0 : ℝ → ℝ) 1 vx (0 : ℕ → ℝ) (0 : ℕ → ℝ) (0 : ℝ) 0) +
      paperLiteralCompactV Z Z (0 : ℝ → ℝ) 1 vx (0 : ℕ → ℝ) (0 : ℕ → ℝ) (0 : ℝ) 0 = 0 := by
    rw [perturbedDavisYinZ_zero, davisYinOp_apply, paperLiteralCompactV_def,
      perturbedDavisYinZ_zero]
    simp [Z, MonotoneOperator.resolvent_ofFun_zero, reflectedResolvent_apply, vx]
  exact ⟨Z, Z, 0, 1, vx, 0, 0, 0, 0, hZ, hZ, hC, hzer, hγ, hvx, isSummableSeq_zero,
    isSummableSeq_zero, by rw [hz1, hrhs]; norm_num⟩

end DavisYinProofErrata

/-! ### Remark 1 & Erratum D: ADMM Dual Monotone Inclusion (`main.tex:300–312`) -/

section ADMMDualRemark

/-- Primal feasibility predicate $F x + G z = h$ for the ADMM optimization problem
(`main.tex:302`). -/
def admmPrimalFeasible {H₁ H₂ H₃ : Type*} [TopologicalSpace H₁] [AddCommMonoid H₁]
    [Module ℝ H₁] [TopologicalSpace H₂] [AddCommMonoid H₂] [Module ℝ H₂]
    [TopologicalSpace H₃] [AddCommGroup H₃] [Module ℝ H₃]
    (F : H₁ →L[ℝ] H₃) (G : H₂ →L[ℝ] H₃) (h : H₃) (x : H₁) (z : H₂) : Prop :=
  F x + G z = h

/-- Definitional unfolding of `admmPrimalFeasible`. -/
theorem admmPrimalFeasible_def {H₁ H₂ H₃ : Type*} [TopologicalSpace H₁] [AddCommMonoid H₁]
    [Module ℝ H₁] [TopologicalSpace H₂] [AddCommMonoid H₂] [Module ℝ H₂]
    [TopologicalSpace H₃] [AddCommGroup H₃] [Module ℝ H₃]
    (F : H₁ →L[ℝ] H₃) (G : H₂ →L[ℝ] H₃) (h : H₃) (x : H₁) (z : H₂) :
    admmPrimalFeasible F G h x z = (F x + G z = h) := by
  unfold admmPrimalFeasible
  rfl

/-- Dual objective function
$u \mapsto f^*(-F^\top u) + g^*(-G^\top u) + \langle h, u \rangle$ from Remark 1
(`main.tex:310`). -/
noncomputable def admmDualObj {H₁ H₂ H₃ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃] [CompleteSpace H₃]
    (f : H₁ → EReal) (g : H₂ → EReal) (F : H₁ →L[ℝ] H₃) (G : H₂ →L[ℝ] H₃)
    (h u : H₃) : EReal :=
  TauCeti.fenchelConjugate (innerₗ H₁) f (-(F.adjoint u)) +
    TauCeti.fenchelConjugate (innerₗ H₂) g (-(G.adjoint u)) +
    ((⟪h, u⟫_ℝ : ℝ) : EReal)

/-- Definitional formula for `admmDualObj`. -/
theorem admmDualObj_def {H₁ H₂ H₃ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃] [CompleteSpace H₃]
    (f : H₁ → EReal) (g : H₂ → EReal) (F : H₁ →L[ℝ] H₃) (G : H₂ →L[ℝ] H₃)
    (h u : H₃) :
    admmDualObj f g F G h u =
      TauCeti.fenchelConjugate (innerₗ H₁) f (-(F.adjoint u)) +
        TauCeti.fenchelConjugate (innerₗ H₂) g (-(G.adjoint u)) +
        ((⟪h, u⟫_ℝ : ℝ) : EReal) := by
  unfold admmDualObj
  rfl

/-- First maximal-monotone candidate operator $A_{\mathrm{ADMM}}(u) = (-F)(\partial f^*(-F^\top u))$
in the repaired dual monotone inclusion of Remark 1 (`main.tex:306`). -/
noncomputable def admmDualOpA {H₁ H₃ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃] [CompleteSpace H₃]
    (f : H₁ → EReal) (F : H₁ →L[ℝ] H₃) (u : H₃) : Set H₃ :=
  (fun x : H₁ ↦ -F x) ''
    TauCeti.subdifferential (innerₗ H₁) (TauCeti.fenchelConjugate (innerₗ H₁) f) (-(F.adjoint u))

/-- Definitional formula for `admmDualOpA`. -/
theorem admmDualOpA_def {H₁ H₃ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃] [CompleteSpace H₃]
    (f : H₁ → EReal) (F : H₁ →L[ℝ] H₃) (u : H₃) :
    admmDualOpA f F u =
      (fun x : H₁ ↦ -F x) ''
        TauCeti.subdifferential (innerₗ H₁) (TauCeti.fenchelConjugate (innerₗ H₁) f)
          (-(F.adjoint u)) := by
  unfold admmDualOpA
  rfl

/-- Second candidate operator $B_{\mathrm{ADMM}}(u) = (-G)(\partial g^*(-G^\top u)) + h$ in the
repaired dual monotone inclusion of Remark 1 (`main.tex:306`). -/
noncomputable def admmDualOpB {H₂ H₃ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃] [CompleteSpace H₃]
    (g : H₂ → EReal) (G : H₂ →L[ℝ] H₃) (h u : H₃) : Set H₃ :=
  (fun z : H₂ ↦ -G z + h) ''
    TauCeti.subdifferential (innerₗ H₂) (TauCeti.fenchelConjugate (innerₗ H₂) g) (-(G.adjoint u))

/-- Definitional formula for `admmDualOpB`. -/
theorem admmDualOpB_def {H₂ H₃ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃] [CompleteSpace H₃]
    (g : H₂ → EReal) (G : H₂ →L[ℝ] H₃) (h u : H₃) :
    admmDualOpB g G h u =
      (fun z : H₂ ↦ -G z + h) ''
        TauCeti.subdifferential (innerₗ H₂) (TauCeti.fenchelConjugate (innerₗ H₂) g)
          (-(G.adjoint u)) := by
  unfold admmDualOpB
  rfl

private theorem inner_sub_nonneg_of_mem_subdifferential {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : H → EReal} {w₁ w₂ y₁ y₂ : H}
    (hy₁ : y₁ ∈ TauCeti.subdifferential (innerₗ H) φ w₁)
    (hy₂ : y₂ ∈ TauCeti.subdifferential (innerₗ H) φ w₂) :
    0 ≤ ⟪y₁ - y₂, w₁ - w₂⟫_ℝ := by
  rw [TauCeti.mem_subdifferential_iff] at hy₁ hy₂
  set r₁ : ℝ := (φ w₁).toReal
  set r₂ : ℝ := (φ w₂).toReal
  have hr₁ : φ w₁ = (r₁ : EReal) := (EReal.coe_toReal hy₁.2.1 hy₁.1).symm
  have hr₂ : φ w₂ = (r₂ : EReal) := (EReal.coe_toReal hy₂.2.1 hy₂.1).symm
  have h1 := hy₁.2.2 w₂
  have h2 := hy₂.2.2 w₁
  rw [hr₁, hr₂, innerₗ_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
  rw [hr₂, hr₁, innerₗ_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff] at h2
  have hsum : ⟪w₂ - w₁, y₁⟫_ℝ + ⟪w₁ - w₂, y₂⟫_ℝ ≤ 0 := by linarith
  have hrew : ⟪y₁ - y₂, w₁ - w₂⟫_ℝ = -(⟪w₂ - w₁, y₁⟫_ℝ + ⟪w₁ - w₂, y₂⟫_ℝ) := by
    calc ⟪y₁ - y₂, w₁ - w₂⟫_ℝ
        = ⟪y₁, w₁ - w₂⟫_ℝ - ⟪y₂, w₁ - w₂⟫_ℝ := inner_sub_left _ _ _
      _ = ⟪w₁ - w₂, y₁⟫_ℝ - ⟪w₁ - w₂, y₂⟫_ℝ := by
          nth_rw 1 [real_inner_comm]
          nth_rw 2 [real_inner_comm]
      _ = -⟪w₂ - w₁, y₁⟫_ℝ - ⟪w₁ - w₂, y₂⟫_ℝ := by
          rw [show w₂ - w₁ = -(w₁ - w₂) by abel, inner_neg_left, neg_neg]
      _ = -(⟪w₂ - w₁, y₁⟫_ℝ + ⟪w₁ - w₂, y₂⟫_ℝ) := by ring
  linarith

/-- Unconditional monotonicity of `admmDualOpA f F` for arbitrary $f$ and continuous linear $F$. -/
theorem isSetMonotone_admmDualOpA {H₁ H₃ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃]
    [CompleteSpace H₃] (f : H₁ → EReal) (F : H₁ →L[ℝ] H₃) :
    MonotoneOperator.IsSetMonotone (admmDualOpA f F) := by
  intro u₁ u₂ v₁ v₂ hv₁ hv₂
  rw [admmDualOpA_def, Set.mem_image] at hv₁ hv₂
  obtain ⟨x₁, hx₁, rfl⟩ := hv₁
  obtain ⟨x₂, hx₂, rfl⟩ := hv₂
  have hsub := inner_sub_nonneg_of_mem_subdifferential hx₁ hx₂
  have hid :
      ⟪u₁ - u₂, (-F x₁) - (-F x₂)⟫_ℝ = ⟪x₁ - x₂, -(F.adjoint u₁) - -(F.adjoint u₂)⟫_ℝ := by
    calc ⟪u₁ - u₂, (-F x₁) - (-F x₂)⟫_ℝ
        = -⟪u₁ - u₂, F (x₁ - x₂)⟫_ℝ := by
            rw [show (-F x₁) - (-F x₂) = -F (x₁ - x₂) by rw [map_sub]; abel, inner_neg_right]
      _ = -⟪F (x₁ - x₂), u₁ - u₂⟫_ℝ := by rw [real_inner_comm]
      _ = -⟪x₁ - x₂, F.adjoint (u₁ - u₂)⟫_ℝ := by rw [ContinuousLinearMap.adjoint_inner_right]
      _ = ⟪x₁ - x₂, -(F.adjoint u₁) - -(F.adjoint u₂)⟫_ℝ := by
            rw [← inner_neg_right, show -(F.adjoint (u₁ - u₂)) = -(F.adjoint u₁) - -(F.adjoint u₂)
              by rw [map_sub]; abel]
  rw [hid]
  exact hsub

/-- Unconditional monotonicity of `admmDualOpB g G h` for arbitrary $g$, $h$, and continuous
linear $G$. -/
theorem isSetMonotone_admmDualOpB {H₂ H₃ : Type*} [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂] [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃]
    [CompleteSpace H₃] (g : H₂ → EReal) (G : H₂ →L[ℝ] H₃) (h : H₃) :
    MonotoneOperator.IsSetMonotone (admmDualOpB g G h) := by
  intro u₁ u₂ w₁ w₂ hw₁ hw₂
  rw [admmDualOpB_def, Set.mem_image] at hw₁ hw₂
  obtain ⟨z₁, hz₁, rfl⟩ := hw₁
  obtain ⟨z₂, hz₂, rfl⟩ := hw₂
  have hsub := inner_sub_nonneg_of_mem_subdifferential hz₁ hz₂
  have hid :
      ⟪u₁ - u₂, (-G z₁ + h) - (-G z₂ + h)⟫_ℝ =
        ⟪z₁ - z₂, -(G.adjoint u₁) - -(G.adjoint u₂)⟫_ℝ := by
    calc ⟪u₁ - u₂, (-G z₁ + h) - (-G z₂ + h)⟫_ℝ
        = -⟪u₁ - u₂, G (z₁ - z₂)⟫_ℝ := by
            rw [show (-G z₁ + h) - (-G z₂ + h) = -G (z₁ - z₂) by rw [map_sub]; abel,
              inner_neg_right]
      _ = -⟪G (z₁ - z₂), u₁ - u₂⟫_ℝ := by rw [real_inner_comm]
      _ = -⟪z₁ - z₂, G.adjoint (u₁ - u₂)⟫_ℝ := by rw [ContinuousLinearMap.adjoint_inner_right]
      _ = ⟪z₁ - z₂, -(G.adjoint u₁) - -(G.adjoint u₂)⟫_ℝ := by
            rw [← inner_neg_right, show -(G.adjoint (u₁ - u₂)) = -(G.adjoint u₁) - -(G.adjoint u₂)
              by rw [map_sub]; abel]
  rw [hid]
  exact hsub

/-- **Weak duality for the ADMM primal–dual pair** (Remark 1, `main.tex:302–310`): whenever
$Fx + Gz = h$ and all terms avoid $\bot + \top$, $-\mathrm{admmDualObj}(u) \le f(x) + g(z)$. -/
theorem admm_weak_duality {H₁ H₂ H₃ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃] [CompleteSpace H₃]
    {f : H₁ → EReal} {g : H₂ → EReal} {F : H₁ →L[ℝ] H₃} {G : H₂ →L[ℝ] H₃} {h : H₃}
    (hf_bot : ∀ x', f x' ≠ ⊥) (hg_bot : ∀ z', g z' ≠ ⊥)
    {x : H₁} {z : H₂} (hfeas : admmPrimalFeasible F G h x z) (u : H₃) :
    -(admmDualObj f g F G h u) ≤ f x + g z := by
  rw [admmDualObj_def]
  rcases eq_or_ne (f x) ⊤ with hfx | hfx
  · rw [hfx, EReal.top_add_of_ne_bot (hg_bot z)]
    exact le_top
  rcases eq_or_ne (g z) ⊤ with hgz | hgz
  · rw [hgz, EReal.add_top_of_ne_bot (hf_bot x)]
    exact le_top
  set rx : ℝ := (f x).toReal
  set rz : ℝ := (g z).toReal
  have hrx : f x = (rx : EReal) := (EReal.coe_toReal hfx (hf_bot x)).symm
  have hrz : g z = (rz : EReal) := (EReal.coe_toReal hgz (hg_bot z)).symm
  have hfx_le : ((⟪x, -(F.adjoint u)⟫_ℝ - rx : ℝ) : EReal) ≤
      TauCeti.fenchelConjugate (innerₗ H₁) f (-(F.adjoint u)) := by
    rw [TauCeti.fenchelConjugate_apply]
    refine le_iSup_of_le x ?_
    rw [hrx, innerₗ_apply_apply, EReal.coe_sub]
  have hgz_le : ((⟪z, -(G.adjoint u)⟫_ℝ - rz : ℝ) : EReal) ≤
      TauCeti.fenchelConjugate (innerₗ H₂) g (-(G.adjoint u)) := by
    rw [TauCeti.fenchelConjugate_apply]
    refine le_iSup_of_le z ?_
    rw [hrz, innerₗ_apply_apply, EReal.coe_sub]
  have hsum_le : (((⟪x, -(F.adjoint u)⟫_ℝ - rx) + (⟪z, -(G.adjoint u)⟫_ℝ - rz) + ⟪h, u⟫_ℝ : ℝ) :
      EReal) ≤
      TauCeti.fenchelConjugate (innerₗ H₁) f (-(F.adjoint u)) +
        TauCeti.fenchelConjugate (innerₗ H₂) g (-(G.adjoint u)) + ((⟪h, u⟫_ℝ : ℝ) : EReal) := by
    rw [EReal.coe_add, EReal.coe_add]
    exact add_le_add (add_le_add hfx_le hgz_le) le_rfl
  have hid : (⟪x, -(F.adjoint u)⟫_ℝ - rx) + (⟪z, -(G.adjoint u)⟫_ℝ - rz) + ⟪h, u⟫_ℝ =
      -(rx + rz) := by
    have hF : ⟪x, -(F.adjoint u)⟫_ℝ = -⟪F x, u⟫_ℝ := by
      rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right]
    have hG : ⟪z, -(G.adjoint u)⟫_ℝ = -⟪G z, u⟫_ℝ := by
      rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right]
    have hh : ⟪h, u⟫_ℝ = ⟪F x, u⟫_ℝ + ⟪G z, u⟫_ℝ := by
      rw [← hfeas, inner_add_left]
    linarith
  rw [hid, EReal.coe_neg, EReal.coe_add] at hsum_le
  have hneg := EReal.neg_le_neg_iff.mpr hsum_le
  rw [neg_neg, ← hrx, ← hrz] at hneg
  exact hneg

/-- **Repaired Remark 1 (Dual Optimality & Primal Recovery from Dual Monotone Inclusion)**:
if $u \in \mathrm{zer}(A_{\mathrm{ADMM}} + B_{\mathrm{ADMM}})$, i.e.
$0 \in (-F)(\partial f^*(-F^\top u)) + (-G)(\partial g^*(-G^\top u)) + h$, then $u$ globally
minimizes the dual objective `admmDualObj f g F G h` on $H_3$, and there exist subgradients
$x \in \partial f^*(-F^\top u)$ and $z \in \partial g^*(-G^\top u)$ satisfying $Fx + Gz = h$.
Moreover, whenever $f^{**} = f$ and $g^{**} = g$ (e.g., for proper convex lsc $f, g$ by
Fenchel–Moreau), $(x, z)$ globally minimizes $f(x') + g(z')$ subject to $Fx' + Gz' = h$. -/
theorem admm_kkt_of_zero_mem_opAdd {H₁ H₂ H₃ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃] [CompleteSpace H₃]
    {f : H₁ → EReal} {g : H₂ → EReal} {F : H₁ →L[ℝ] H₃} {G : H₂ →L[ℝ] H₃} {h u : H₃}
    (hu : u ∈ MonotoneOperator.zeroSet
      (MonotoneOperator.opAdd (admmDualOpA f F) (admmDualOpB g G h))) :
    IsMinOn (admmDualObj f g F G h) Set.univ u ∧
      ∃ (x : H₁) (z : H₂),
        x ∈ TauCeti.subdifferential (innerₗ H₁) (TauCeti.fenchelConjugate (innerₗ H₁) f)
          (-(F.adjoint u)) ∧
        z ∈ TauCeti.subdifferential (innerₗ H₂) (TauCeti.fenchelConjugate (innerₗ H₂) g)
          (-(G.adjoint u)) ∧
        admmPrimalFeasible F G h x z ∧
        (TauCeti.fenchelConjugate (innerₗ H₁) (TauCeti.fenchelConjugate (innerₗ H₁) f) x = f x →
         TauCeti.fenchelConjugate (innerₗ H₂) (TauCeti.fenchelConjugate (innerₗ H₂) g) z = g z →
         (∀ x', f x' ≠ ⊥) → (∀ z', g z' ≠ ⊥) →
         ∀ x' z', admmPrimalFeasible F G h x' z' → f x + g z ≤ f x' + g z') := by
  rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff] at hu
  obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨z, hz, rfl⟩, hsum⟩ := hu
  have hfeas : admmPrimalFeasible F G h x z := by
    rw [admmPrimalFeasible_def]
    calc F x + G z = h - (-F x + (-G z + h)) := by abel
      _ = h - 0 := by rw [hsum]
      _ = h := sub_zero h
  have hx' := hx
  have hz' := hz
  rw [TauCeti.mem_subdifferential_iff] at hx' hz'
  set rf : ℝ := (TauCeti.fenchelConjugate (innerₗ H₁) f (-(F.adjoint u))).toReal
  set rg : ℝ := (TauCeti.fenchelConjugate (innerₗ H₂) g (-(G.adjoint u))).toReal
  have hrf : TauCeti.fenchelConjugate (innerₗ H₁) f (-(F.adjoint u)) = (rf : EReal) :=
    (EReal.coe_toReal hx'.2.1 hx'.1).symm
  have hrg : TauCeti.fenchelConjugate (innerₗ H₂) g (-(G.adjoint u)) = (rg : EReal) :=
    (EReal.coe_toReal hz'.2.1 hz'.1).symm
  have hmin : IsMinOn (admmDualObj f g F G h) Set.univ u := by
    intro u' _
    change admmDualObj f g F G h u ≤ admmDualObj f g F G h u'
    rw [admmDualObj_def, admmDualObj_def]
    have h1 := hx'.2.2 (-(F.adjoint u'))
    have h2 := hz'.2.2 (-(G.adjoint u'))
    rw [hrf, innerₗ_apply_apply] at h1
    rw [hrg, innerₗ_apply_apply] at h2
    have hcancel : ⟪-(F.adjoint u') - -(F.adjoint u), x⟫_ℝ +
        ⟪-(G.adjoint u') - -(G.adjoint u), z⟫_ℝ + (⟪h, u'⟫_ℝ - ⟪h, u⟫_ℝ) = 0 := by
      have hF : ⟪-(F.adjoint u') - -(F.adjoint u), x⟫_ℝ = ⟪F x, u - u'⟫_ℝ := by
        rw [show -(F.adjoint u') - -(F.adjoint u) = F.adjoint (u - u') by rw [map_sub]; abel,
          ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
      have hG : ⟪-(G.adjoint u') - -(G.adjoint u), z⟫_ℝ = ⟪G z, u - u'⟫_ℝ := by
        rw [show -(G.adjoint u') - -(G.adjoint u) = G.adjoint (u - u') by rw [map_sub]; abel,
          ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
      have hh : ⟪h, u'⟫_ℝ - ⟪h, u⟫_ℝ = -⟪h, u - u'⟫_ℝ := by
        rw [← inner_sub_right, ← inner_neg_right, neg_sub]
      rw [hF, hG, hh, ← hfeas, inner_add_left]
      ring
    have hsum_eq : (rf : EReal) + (rg : EReal) + ((⟪h, u⟫_ℝ : ℝ) : EReal) =
        ((rf : EReal) + ((⟪-(F.adjoint u') - -(F.adjoint u), x⟫_ℝ : ℝ) : EReal)) +
          ((rg : EReal) + ((⟪-(G.adjoint u') - -(G.adjoint u), z⟫_ℝ : ℝ) : EReal)) +
          ((⟪h, u'⟫_ℝ : ℝ) : EReal) := by
      rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff]
      linarith
    rw [hrf, hrg, hsum_eq]
    exact add_le_add (add_le_add h1 h2) le_rfl
  refine ⟨hmin, x, z, hx, hz, hfeas, ?_⟩
  intro hf_biconj hg_biconj hf_bot hg_bot x' z' hfeas'
  have hfx_eq := hx
  have hgz_eq := hz
  rw [TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq] at hfx_eq hgz_eq
  rw [hf_biconj, hrf, innerₗ_apply_apply] at hfx_eq
  rw [hg_biconj, hrg, innerₗ_apply_apply] at hgz_eq
  have hfx_ne_top : f x ≠ ⊤ := by
    intro htop
    rw [htop, EReal.coe_add_top] at hfx_eq
    exact EReal.top_ne_coe _ hfx_eq
  have hgz_ne_top : g z ≠ ⊤ := by
    intro htop
    rw [htop, EReal.coe_add_top] at hgz_eq
    exact EReal.top_ne_coe _ hgz_eq
  set rfx : ℝ := (f x).toReal
  set rgz : ℝ := (g z).toReal
  have hrfx : f x = (rfx : EReal) := (EReal.coe_toReal hfx_ne_top (hf_bot x)).symm
  have hrgz : g z = (rgz : EReal) := (EReal.coe_toReal hgz_ne_top (hg_bot z)).symm
  rw [hrfx, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hfx_eq
  rw [hrgz, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hgz_eq
  have hF : ⟪-(F.adjoint u), x⟫_ℝ = -⟪F x, u⟫_ℝ := by
    rw [inner_neg_left, ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
  have hG : ⟪-(G.adjoint u), z⟫_ℝ = -⟪G z, u⟫_ℝ := by
    rw [inner_neg_left, ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
  have hweak := admm_weak_duality hf_bot hg_bot hfeas' u
  have hobj_eq : f x + g z = -(admmDualObj f g F G h u) := by
    rw [hrfx, hrgz, admmDualObj_def, hrf, hrg, ← EReal.coe_add, ← EReal.coe_add,
      ← EReal.coe_add, ← EReal.coe_neg, EReal.coe_eq_coe_iff]
    have hh : ⟪h, u⟫_ℝ = ⟪F x, u⟫_ℝ + ⟪G z, u⟫_ℝ := by
      rw [← hfeas, inner_add_left]
    linarith
  rw [hobj_eq]
  exact hweak

/-- Helper identity: three-operator sum with $C = 0$ equals two-operator sum. -/
theorem threeOpSum_zero_eq_opAdd {H : Type*} [AddCommGroup H] (A B : H → Set H) :
    threeOpSum A B 0 = MonotoneOperator.opAdd A B := by
  funext x
  ext w
  rw [mem_threeOpSum_iff, MonotoneOperator.mem_opAdd_iff]
  simp

/-- **Remark 1 (Perturbed Douglas–Rachford Splitting for the Repaired ADMM Dual Inclusion)**
(`main.tex:300–312`): for maximally monotone dual operators $A_{\mathrm{ADMM}}$ and
$B_{\mathrm{ADMM}}$ on a finite-dimensional space $H_3$ with nonempty zero set, applying
$\ell_1$-perturbed Davis–Yin splitting with $C = 0$ (i.e., Douglas–Rachford splitting with
operator `MonotoneOperator.douglasRachfordOp`) for any $\gamma > 0$ produces shadow sequences
converging to a global minimizer $u^\star$ of the dual objective `admmDualObj f g F G h`, along
with KKT primal variables $(x^\star, z^\star)$ satisfying $Fx^\star + Gz^\star = h$. -/
theorem admm_douglasRachford_convergence {H₁ H₂ H₃ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃] [CompleteSpace H₃]
    [FiniteDimensional ℝ H₃] {f : H₁ → EReal} {g : H₂ → EReal}
    {F : H₁ →L[ℝ] H₃} {G : H₂ →L[ℝ] H₃} {h : H₃} {γ : ℝ}
    (hA : MonotoneOperator.IsMaximalMonotone (admmDualOpA f F))
    (hB : MonotoneOperator.IsMaximalMonotone (admmDualOpB g G h))
    (hzer : (MonotoneOperator.zeroSet
      (MonotoneOperator.opAdd (admmDualOpA f F) (admmDualOpB g G h))).Nonempty)
    (hγ : 0 < γ) {v_x v_y v_z : ℕ → H₃}
    (hv_x : IsSummableSeq v_x) (hv_y : IsSummableSeq v_y) (hv_z : IsSummableSeq v_z) (z₀ : H₃) :
    ∃! zStar : H₃,
      zStar ∈ Function.fixedPoints
        (MonotoneOperator.douglasRachfordOp (admmDualOpA f F) (admmDualOpB g G h) γ) ∧
      let uStar := MonotoneOperator.resolvent (admmDualOpB g G h) γ zStar
      uStar ∈ MonotoneOperator.zeroSet
        (MonotoneOperator.opAdd (admmDualOpA f F) (admmDualOpB g G h)) ∧
      IsMinOn (admmDualObj f g F G h) Set.univ uStar ∧
      Tendsto (perturbedDavisYinZ (admmDualOpA f F) (admmDualOpB g G h) 0 γ v_x v_y v_z z₀)
        atTop (𝓝 zStar) ∧
      Tendsto (perturbedDavisYinX (admmDualOpA f F) (admmDualOpB g G h) 0 γ v_x v_y v_z z₀)
        atTop (𝓝 uStar) ∧
      Tendsto (perturbedDavisYinY (admmDualOpA f F) (admmDualOpB g G h) 0 γ v_x v_y v_z z₀)
        atTop (𝓝 uStar) := by
  have hC0 : IsCocoercive γ (0 : H₃ → H₃) := fun _ _ ↦ by simp
  have hγ_mem : γ ∈ Set.Ioo (0 : ℝ) (2 * γ) := ⟨hγ, by linarith⟩
  have hzer3 : (MonotoneOperator.zeroSet
      (threeOpSum (admmDualOpA f F) (admmDualOpB g G h) 0)).Nonempty := by
    rwa [threeOpSum_zero_eq_opAdd]
  obtain ⟨zStar, ⟨hz_fix, hz_zer, hz_lim, hx_lim, hy_lim⟩, -⟩ :=
    davis_yin_plus_v_convergence hA hB hγ hC0 hzer3 hγ_mem hv_x hv_y hv_z z₀
  rw [← MonotoneOperator.davisYinOp_zero_right]
  rw [threeOpSum_zero_eq_opAdd] at hz_zer
  refine ⟨zStar, ⟨hz_fix, hz_zer, (admm_kkt_of_zero_mem_opAdd hz_zer).1,
    hz_lim, hx_lim, hy_lim⟩, ?_⟩
  rintro w ⟨-, -, -, hw_lim, -, -⟩
  exact tendsto_nhds_unique hw_lim hz_lim

/-- Literal ADMM dual inclusion $0 \in \partial f^*(-F^\top u) + \partial g^*(-G^\top u) + h$
written in Remark 1 (`main.tex:306`, `arXiv:2601.07665v2`), omitting the outer linear maps
$-F$ and $-G$ (typed when domain and constraint spaces coincide as $H$). -/
def paperLiteralADMMDualInclusion {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (f g : H → EReal) (F G : H →L[ℝ] H) (h u : H) : Prop :=
  (0 : H) ∈ MonotoneOperator.opAdd
    (MonotoneOperator.opAdd
      (fun u' ↦ TauCeti.subdifferential (innerₗ H)
        (TauCeti.fenchelConjugate (innerₗ H) f) (-(F.adjoint u')))
      (fun u' ↦ TauCeti.subdifferential (innerₗ H)
        (TauCeti.fenchelConjugate (innerₗ H) g) (-(G.adjoint u'))))
    (MonotoneOperator.ofFun (fun _ : H ↦ h)) u

/-- Definitional unfolding of `paperLiteralADMMDualInclusion`. -/
theorem paperLiteralADMMDualInclusion_def {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (f g : H → EReal) (F G : H →L[ℝ] H) (h u : H) :
    paperLiteralADMMDualInclusion f g F G h u =
      ((0 : H) ∈ MonotoneOperator.opAdd
        (MonotoneOperator.opAdd
          (fun u' ↦ TauCeti.subdifferential (innerₗ H)
            (TauCeti.fenchelConjugate (innerₗ H) f) (-(F.adjoint u')))
          (fun u' ↦ TauCeti.subdifferential (innerₗ H)
            (TauCeti.fenchelConjugate (innerₗ H) g) (-(G.adjoint u'))))
        (MonotoneOperator.ofFun (fun _ : H ↦ h)) u) := by
  unfold paperLiteralADMMDualInclusion
  rfl

private theorem halfSqEReal_fenchelConjugate (w : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun x : ℝ ↦ ((x ^ 2 / 2 : ℝ) : EReal)) w =
      ((w ^ 2 / 2 : ℝ) : EReal) := by
  rw [TauCeti.fenchelConjugate_apply]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun x ↦ ?_
    rw [innerₗ_apply_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial, ← EReal.coe_sub,
      EReal.coe_le_coe_iff]
    nlinarith [sq_nonneg (x - w)]
  · refine le_iSup_of_le w ?_
    rw [innerₗ_apply_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial, ← EReal.coe_sub,
      EReal.coe_le_coe_iff]
    nlinarith

private theorem halfSqEReal_subdifferential_fenchelConjugate {w y : ℝ}
    (hy : y ∈ TauCeti.subdifferential (innerₗ ℝ)
      (TauCeti.fenchelConjugate (innerₗ ℝ) (fun x : ℝ ↦ ((x ^ 2 / 2 : ℝ) : EReal))) w) :
    y = w := by
  rw [TauCeti.mem_subdifferential_iff] at hy
  have h := hy.2.2 y
  rw [halfSqEReal_fenchelConjugate w, halfSqEReal_fenchelConjugate y, innerₗ_apply_apply,
    RCLike.inner_apply, starRingEnd_apply, star_trivial, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at h
  nlinarith [sq_nonneg (y - w)]

/-- **Erratum D counterexample (`main.tex:306`, `arXiv:2601.07665v2`)**: on $H = \mathbb{R}$
with the closed convex proper functions $f(x) = g(x) = x^2 / 2$, $F = G = 2 \mathrm{Id}$, and
$h = 1$, the unique dual minimizer $u = -1/8$ solves the repaired inclusion
$0 \in (-F)(\partial f^*(-F^\top u)) + (-G)(\partial g^*(-G^\top u)) + h$ and recovers the primal
solution $(1/4, 1/4)$, yet fails the literal inclusion written at `main.tex:306` because
$\partial f^*(-F^\top u) + \partial g^*(-G^\top u) + h = \{1/4 + 1/4 + 1\} = \{3/2\} \not\ni 0$. -/
theorem exists_admm_dualMin_not_mem_paperLiteralADMMDualInclusion :
    ∃ (f g : ℝ → EReal) (F G : ℝ →L[ℝ] ℝ) (h u : ℝ),
      (∀ x, f x ≠ ⊥) ∧ (∃ x₀, f x₀ ≠ ⊤) ∧
      Convex ℝ {q : ℝ × ℝ | f q.1 ≤ (q.2 : EReal)} ∧ Continuous f ∧
      (∀ z, g z ≠ ⊥) ∧ (∃ z₀, g z₀ ≠ ⊤) ∧
      Convex ℝ {q : ℝ × ℝ | g q.1 ≤ (q.2 : EReal)} ∧ Continuous g ∧
      IsMinOn (admmDualObj f g F G h) Set.univ u ∧
      u ∈ MonotoneOperator.zeroSet
        (MonotoneOperator.opAdd (admmDualOpA f F) (admmDualOpB g G h)) ∧
      ¬ paperLiteralADMMDualInclusion f g F G h u := by
  let f : ℝ → EReal := fun x ↦ ((x ^ 2 / 2 : ℝ) : EReal)
  let F : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  let h : ℝ := 1
  let u : ℝ := -1 / 8
  have hf_bot : ∀ x, f x ≠ ⊥ := fun x ↦ EReal.coe_ne_bot _
  have hf_top : ∃ x₀, f x₀ ≠ ⊤ := ⟨0, EReal.coe_ne_top _⟩
  have hf_conv : Convex ℝ {q : ℝ × ℝ | f q.1 ≤ (q.2 : EReal)} := by
    intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, f, EReal.coe_le_coe_iff] at hq₁ hq₂ ⊢
    change (a * q₁.1 + b * q₂.1) ^ 2 / 2 ≤ a * q₁.2 + b * q₂.2
    have hquad : (a * q₁.1 + b * q₂.1) ^ 2 / 2 ≤ a * (q₁.1 ^ 2 / 2) + b * (q₂.1 ^ 2 / 2) := by
      have hmul : 2 * (a * (q₁.1 ^ 2 / 2) + b * (q₂.1 ^ 2 / 2)) - (a * q₁.1 + b * q₂.1) ^ 2 =
          a * b * (q₁.1 - q₂.1) ^ 2 := by
        calc 2 * (a * (q₁.1 ^ 2 / 2) + b * (q₂.1 ^ 2 / 2)) - (a * q₁.1 + b * q₂.1) ^ 2
            = (a + b) * (a * q₁.1 ^ 2 + b * q₂.1 ^ 2) - (a * q₁.1 + b * q₂.1) ^ 2 := by
                rw [hab, one_mul]; ring
          _ = a * b * (q₁.1 - q₂.1) ^ 2 := by ring
      have hnn : 0 ≤ a * b * (q₁.1 - q₂.1) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      linarith
    have hlin : a * (q₁.1 ^ 2 / 2) + b * (q₂.1 ^ 2 / 2) ≤ a * q₁.2 + b * q₂.2 :=
      add_le_add (mul_le_mul_of_nonneg_left hq₁ ha) (mul_le_mul_of_nonneg_left hq₂ hb)
    linarith
  have hf_cont : Continuous f := continuous_coe_real_ereal.comp (by continuity)
  have hF_adj : F.adjoint u = 2 * u := by
    apply eq_of_sub_eq_zero
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    have h1 : ⟪F.adjoint u, F.adjoint u - 2 * u⟫_ℝ = ⟪u, F (F.adjoint u - 2 * u)⟫_ℝ :=
      ContinuousLinearMap.adjoint_inner_left F (F.adjoint u - 2 * u) u
    simp only [F, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      RCLike.inner_apply, starRingEnd_apply, star_trivial] at h1 ⊢
    nlinarith
  have hFu_val : -(F.adjoint u) = (1 / 4 : ℝ) := by
    rw [hF_adj]
    norm_num [u]
  have hsub_mem : (1 / 4 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ)
      (TauCeti.fenchelConjugate (innerₗ ℝ) f) (-(F.adjoint u)) := by
    rw [TauCeti.mem_subdifferential_iff, hFu_val, halfSqEReal_fenchelConjugate]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun w' ↦ ?_⟩
    rw [halfSqEReal_fenchelConjugate, innerₗ_apply_apply, RCLike.inner_apply, starRingEnd_apply,
      star_trivial, ← EReal.coe_add, EReal.coe_le_coe_iff]
    nlinarith [sq_nonneg (w' - 1 / 4)]
  have hzer : u ∈ MonotoneOperator.zeroSet
      (MonotoneOperator.opAdd (admmDualOpA f F) (admmDualOpB f F h)) := by
    rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff]
    refine ⟨-F (1 / 4), ⟨1 / 4, hsub_mem, rfl⟩, -F (1 / 4) + h, ⟨1 / 4, hsub_mem, rfl⟩, ?_⟩
    simp [F, h]
    norm_num
  have hnot_lit : ¬ paperLiteralADMMDualInclusion f f F F h u := by
    intro hlit
    rw [paperLiteralADMMDualInclusion_def, MonotoneOperator.mem_opAdd_iff] at hlit
    obtain ⟨s, hs, t, ht, hst⟩ := hlit
    rw [MonotoneOperator.mem_opAdd_iff] at hs
    obtain ⟨x, hx, z, hz, hxz⟩ := hs
    rw [MonotoneOperator.mem_ofFun_iff] at ht
    have hx_eq : x = 1 / 4 := by
      have := halfSqEReal_subdifferential_fenchelConjugate hx
      rwa [hFu_val] at this
    have hz_eq : z = 1 / 4 := by
      have := halfSqEReal_subdifferential_fenchelConjugate hz
      rwa [hFu_val] at this
    rw [← hxz, hx_eq, hz_eq, ht] at hst
    norm_num [h] at hst
  exact ⟨f, f, F, F, h, u, hf_bot, hf_top, hf_conv, hf_cont, hf_bot, hf_top, hf_conv, hf_cont,
    (admm_kkt_of_zero_mem_opAdd hzer).1, hzer, hnot_lit⟩

end ADMMDualRemark

end Papers.arxiv_2601_07665
