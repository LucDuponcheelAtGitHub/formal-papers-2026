module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Djordjević, "Solving the Sylvester
   equation in Banach modules", arXiv:2605.13419, https://arxiv.org/abs/2605.13419v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13419.InhomogeneousMatrix

/-!
# Consistency System for the Matrix Parameters `(u, v)` and `v - u`

This module formalizes Section 4 and Subsection 4.1 of Bogdan D. Djordjević,
*Solving the Sylvester equation in Banach modules* (`arXiv:2605.13419v1`):

* The companion element $r = a^{-1} \bar{c} b + a \bar{c} b^{-1}$ (eq. (37)) and the four
  relations (eqs. (38)–(41)) for parameters $u, v \in M$.
* **Lemma 4.1 (eq. (42))**: Any two of the four relations except `(39) ∧ (41)` are mutually
  equivalent and imply all four when $\sigma_{\mathbb{C}}(a) \cup \sigma_{\mathbb{C}}(b)
  \subset \mathbb{H}_r$ (`sylvesterParam_two_of_four_tfae`).
* **Lemma 4.2 — Erratum & Sharp Repair**: As stated in the source for arbitrary
  unconstrained $(u, v) \in M \times M$, the equivalence between $(u, v)$ solving two relations
  in (42) and the uncoupled equations $au - ub = a\bar{c}b^{-1}$ or $av - vb = -a^{-1}\bar{c}b$
  does not hold (`not_uvsyl_literal_counterexample`). Coupling $(u, v)$ via
  $u + v = a^{-1} c b^{-1}$ (or projecting existentially over the second variable) restores the
  exact equivalence (`uvsyl_repaired_tfae`, `exists_v_uvsyl_iff`, `exists_u_uvsyl_iff`).
* **Theorem 4.1**: When $\sigma_{\mathbb{C}}(a) \cup \sigma_{\mathbb{C}}(b) \subset
  \Lambda_{\pi/3}$, any two of the four relations (38)–(41) imply all four
  (`sylvesterParam_four_of_two_sector_pi_div_three`).
* **Subsection 4.1 & Theorem 4.2**: Existence and invertibility of Banach-algebra square roots
  $\sqrt{a}, \sqrt{b}$ for spectra in $\mathbb{H}_r$ (`banachSqrtSet`,
  `exists_commuting_sqrt_of_spectrum_subset_openRightHalfPlane`), the setwise identity
  $\sqrt{-b} = i\sqrt{b}$ (`banachSqrtSet_neg_eq`), Roth's removal factorizations of $N_1, N_2$
  (`paramMatrixN1_roth_eq`, `paramMatrixN2_roth_eq`), the square-root families $N_i^{1/2}(k_1, k_2)
  \in \mathcal{M}_0^{-1}$ (`paramMatrixN1SqrtUnit`, `paramMatrixN2SqrtUnit`), nonemptiness of
  $\sqrt{N_i} \subseteq \mathcal{M}_0^{-1}$
  (`commutantUpper_unitBanachSqrtSet_paramMatrixN1_nonempty`,
  `commutantUpper_unitBanachSqrtSet_paramMatrixN2_nonempty`), unconditional solvability of
  $Y N_1 Y = N_2$ in $\mathcal{M}_0^{-1}$ (`exists_paramMatrix_quad_eq`), the quadratic equivalence
  in $\mathcal{M}_0^{-1}$ (`quadratic_matrix_eq_iff_sqrt`, `commutantUpper_quadratic_eq_iff_sqrt`,
  `paramMatrix_quadratic_eq_iff_sqrt`), and the complete characterization of solvability of
  $ax - xb = c$ for $\sigma_{\mathbb{C}}(a) \cup \sigma_{\mathbb{C}}(b) \subset \Lambda_{\pi/4}$
  via $(u, v)$ and $q = v - u$ (`sylvester_solvable_uv_tfae`,
  `particular_solution_of_unipotent_quad_eq`).
-/

public section

namespace Papers.arxiv_2605_13419

open Filter MeasureTheory NormedSpace Set Topology
open scoped NNReal RightActions

section FourRelations

variable {A₁ A₂ M : Type*}
variable [NormedRing A₁] [NormedAlgebra ℂ A₁] [CompleteSpace A₁]
variable [NormedRing A₂] [NormedAlgebra ℂ A₂] [CompleteSpace A₂]
variable [NormedAddCommGroup M] [NormedSpace ℂ M] [CompleteSpace M]
variable [Module A₁ M] [IsBoundedSMul A₁ M] [IsScalarTower ℂ A₁ M]
variable [Module A₂ᵐᵒᵖ M] [IsBoundedSMul A₂ᵐᵒᵖ M] [IsScalarTower ℂ A₂ᵐᵒᵖ M]
variable [SMulCommClass A₁ A₂ᵐᵒᵖ M]

/-- The companion element $r = a^{-1} \bar{c} b + a \bar{c} b^{-1} \in M$ (eq. (37)), where
$\bar{c}$ is the regular Sylvester integral solving $a\bar{c} + \bar{c}b = c$. -/
@[nolint defsWithUnderscore] noncomputable def regularCompanion (a : A₁ˣ) (b : A₂ˣ) (c : M) : M :=
  let barc := regularSylvesterIntegral (a : A₁) (b : A₂) c
  (↑a⁻¹ : A₁) • (barc <• (b : A₂)) + ((a : A₁) • barc) <• (↑b⁻¹ : A₂)

/-- Relation (38): $a v + u b = \bar{c}$. -/
@[nolint defsWithUnderscore]
noncomputable def sylvesterParamRel1 (a : A₁ˣ) (b : A₂ˣ) (c u v : M) : Prop :=
  (a : A₁) • v + u <• (b : A₂) = regularSylvesterIntegral (a : A₁) (b : A₂) c

/-- Relation (39):
$a u + v b = \bar{c} + a^{-1} \bar{c} b + a \bar{c} b^{-1}$. -/
@[nolint defsWithUnderscore]
noncomputable def sylvesterParamRel2 (a : A₁ˣ) (b : A₂ˣ) (c u v : M) : Prop :=
  (a : A₁) • u + v <• (b : A₂) =
    regularSylvesterIntegral (a : A₁) (b : A₂) c + regularCompanion a b c

/-- Relation (40): $u + v = a^{-1} c b^{-1}$. -/
@[nolint defsWithUnderscore] def sylvesterParamRel3 (a : A₁ˣ) (b : A₂ˣ) (c u v : M) : Prop :=
  u + v = (↑a⁻¹ : A₁) • (c <• (↑b⁻¹ : A₂))

/-- Relation (41): $a^3 v + a^2 v b + u b^3 + a u b^2 = 0$. -/
@[nolint defsWithUnderscore] def sylvesterParamRel4 (a : A₁ˣ) (b : A₂ˣ) (u v : M) : Prop :=
  (a : A₁) ^ 3 • v + (a : A₁) ^ 2 • (v <• (b : A₂)) +
    u <• (b : A₂) ^ 3 + ((a : A₁) • u) <• (b : A₂) ^ 2 = 0

private lemma sylvester_regularCompanion_eq {a : A₁ˣ} {b : A₂ˣ}
    (ha : spectrum ℂ (a : A₁) ⊆ openRightHalfPlane)
    (hb : spectrum ℂ (b : A₂) ⊆ openRightHalfPlane) (c : M) :
    (a : A₁) • regularCompanion a b c + regularCompanion a b c <• (b : A₂) =
      (↑a⁻¹ : A₁) • (c <• (b : A₂)) + ((a : A₁) • c) <• (↑b⁻¹ : A₂) := by
  set barc : M := regularSylvesterIntegral (a : A₁) (b : A₂) c
  have hbarc : (a : A₁) • barc + barc <• (b : A₂) = c :=
    regularSylvesterIntegral_spec ha hb c
  dsimp only [regularCompanion]
  change (a : A₁) • ((↑a⁻¹ : A₁) • (barc <• (b : A₂)) + ((a : A₁) • barc) <• (↑b⁻¹ : A₂)) +
      ((↑a⁻¹ : A₁) • (barc <• (b : A₂)) + ((a : A₁) • barc) <• (↑b⁻¹ : A₂)) <• (b : A₂) =
    (↑a⁻¹ : A₁) • (c <• (b : A₂)) + ((a : A₁) • c) <• (↑b⁻¹ : A₂)
  rw [smul_add, smul_add, ← mul_smul, Units.mul_inv, one_smul]
  have ht1 : (a : A₁) • (((a : A₁) • barc) <• (↑b⁻¹ : A₂)) =
      (((a : A₁) • ((a : A₁) • barc)) <• (↑b⁻¹ : A₂)) :=
    smul_comm (a : A₁) (MulOpposite.op (↑b⁻¹ : A₂)) ((a : A₁) • barc)
  have ht2 : ((↑a⁻¹ : A₁) • (barc <• (b : A₂))) <• (b : A₂) =
      (↑a⁻¹ : A₁) • ((barc <• (b : A₂)) <• (b : A₂)) :=
    (smul_comm (↑a⁻¹ : A₁) (MulOpposite.op (b : A₂)) (barc <• (b : A₂))).symm
  have ht3 : (((a : A₁) • barc) <• (↑b⁻¹ : A₂)) <• (b : A₂) = (a : A₁) • barc := by
    rw [← mul_smul, ← MulOpposite.op_mul, Units.inv_mul, MulOpposite.op_one, one_smul]
  rw [ht1, ht2, ht3, ← hbarc]
  simp only [smul_add, smul_comm (a : A₁) (MulOpposite.op (b : A₂)),
    smul_comm (↑a⁻¹ : A₁) (MulOpposite.op (b : A₂)),
    ← mul_smul, ← MulOpposite.op_mul, Units.inv_mul, Units.mul_inv,
    MulOpposite.op_one, one_smul]
  abel

private lemma two_smul_barc_add_regularCompanion_eq {a : A₁ˣ} {b : A₂ˣ}
    (ha : spectrum ℂ (a : A₁) ⊆ openRightHalfPlane)
    (hb : spectrum ℂ (b : A₂) ⊆ openRightHalfPlane) (c : M) :
    (2 : ℂ) • regularSylvesterIntegral (a : A₁) (b : A₂) c + regularCompanion a b c =
      (a : A₁) • ((↑a⁻¹ : A₁) • (c <• (↑b⁻¹ : A₂))) +
        ((↑a⁻¹ : A₁) • (c <• (↑b⁻¹ : A₂))) <• (b : A₂) := by
  set barc : M := regularSylvesterIntegral (a : A₁) (b : A₂) c
  have hbarc : (a : A₁) • barc + barc <• (b : A₂) = c :=
    regularSylvesterIntegral_spec ha hb c
  have hrhs :
      (a : A₁) • ((↑a⁻¹ : A₁) • (c <• (↑b⁻¹ : A₂))) +
        ((↑a⁻¹ : A₁) • (c <• (↑b⁻¹ : A₂))) <• (b : A₂) =
      c <• (↑b⁻¹ : A₂) + (↑a⁻¹ : A₁) • c := by
    rw [← mul_smul, Units.mul_inv, one_smul,
      (smul_comm (↑a⁻¹ : A₁) (MulOpposite.op (b : A₂)) (c <• (↑b⁻¹ : A₂))).symm,
      ← mul_smul, ← MulOpposite.op_mul, Units.inv_mul, MulOpposite.op_one, one_smul]
  unfold regularCompanion
  dsimp only
  rw [hrhs]
  have h1 : c <• (↑b⁻¹ : A₂) = ((a : A₁) • barc) <• (↑b⁻¹ : A₂) + barc := by
    rw [← hbarc, smul_add, ← mul_smul, ← MulOpposite.op_mul,
      Units.mul_inv, MulOpposite.op_one, one_smul]
  have h2 : (↑a⁻¹ : A₁) • c = barc + (↑a⁻¹ : A₁) • (barc <• (b : A₂)) := by
    rw [← hbarc, smul_add, ← mul_smul, Units.inv_mul, one_smul]
  rw [h1, h2, two_smul]
  abel

private lemma sylvesterParamRel4_iff_quad_zero {a : A₁ˣ} {b : A₂ˣ}
    (ha : spectrum ℂ (a : A₁) ⊆ openRightHalfPlane)
    (hb : spectrum ℂ (b : A₂) ⊆ openRightHalfPlane) (u v : M) :
    sylvesterParamRel4 a b u v ↔
      (a : A₁) ^ 2 • v + u <• (b : A₂) ^ 2 = 0 := by
  have hfactor :
      (a : A₁) ^ 3 • v + (a : A₁) ^ 2 • (v <• (b : A₂)) +
        u <• (b : A₂) ^ 3 + ((a : A₁) • u) <• (b : A₂) ^ 2 =
      (a : A₁) • ((a : A₁) ^ 2 • v + u <• (b : A₂) ^ 2) +
        ((a : A₁) ^ 2 • v + u <• (b : A₂) ^ 2) <• (b : A₂) := by
    rw [smul_add, smul_add, ← mul_smul, ← pow_succ',
      smul_comm ((a : A₁) ^ 2) (MulOpposite.op (b : A₂)) v,
      ← smul_comm (a : A₁) (MulOpposite.op ((b : A₂) ^ 2)) u,
      ← mul_smul (MulOpposite.op (b : A₂)) (MulOpposite.op ((b : A₂) ^ 2)) u,
      ← MulOpposite.op_mul, ← pow_succ]
    abel
  constructor
  · intro h4
    unfold sylvesterParamRel4 at h4
    rw [hfactor] at h4
    calc
      (a : A₁) ^ 2 • v + u <• (b : A₂) ^ 2 =
          regularSylvesterIntegral (a : A₁) (b : A₂) 0 :=
        regularSylvester_unique ha hb h4
      _ = 0 := by simp
  · intro h0
    unfold sylvesterParamRel4
    rw [hfactor, h0, smul_zero, smul_zero, add_zero]

/-- **Lemma 4.1 (eq. (42))**: Let $a \in A_1^\times$ and $b \in A_2^\times$ have
spectra in $\mathbb{H}_r$, and let $c \in M$. For any $u, v \in M$, the five pairwise
conjunctions among the relations (38)–(41) listed in eq. (42) are equivalent; in particular,
if $(u, v)$ satisfies any of those five pairs, it satisfies all four relations (38)–(41). -/
theorem sylvesterParam_two_of_four_tfae {a : A₁ˣ} {b : A₂ˣ}
    (ha : spectrum ℂ (a : A₁) ⊆ openRightHalfPlane)
    (hb : spectrum ℂ (b : A₂) ⊆ openRightHalfPlane) (c u v : M) :
    List.TFAE [
      sylvesterParamRel1 a b c u v ∧ sylvesterParamRel2 a b c u v,
      sylvesterParamRel3 a b c u v ∧ sylvesterParamRel2 a b c u v,
      sylvesterParamRel1 a b c u v ∧ sylvesterParamRel3 a b c u v,
      sylvesterParamRel4 a b u v ∧ sylvesterParamRel3 a b c u v,
      sylvesterParamRel1 a b c u v ∧ sylvesterParamRel4 a b u v
    ] := by
  set barc : M := regularSylvesterIntegral (a : A₁) (b : A₂) c
  have hbarc : (a : A₁) • barc + barc <• (b : A₂) = c :=
    regularSylvesterIntegral_spec ha hb c
  have h2barc :
      (2 : ℂ) • barc + regularCompanion a b c =
        (a : A₁) • ((↑a⁻¹ : A₁) • (c <• (↑b⁻¹ : A₂))) +
          ((↑a⁻¹ : A₁) • (c <• (↑b⁻¹ : A₂))) <• (b : A₂) :=
    two_smul_barc_add_regularCompanion_eq ha hb c
  have hsum_rel :
      ((a : A₁) • v + u <• (b : A₂)) + ((a : A₁) • u + v <• (b : A₂)) =
        (a : A₁) • (u + v) + (u + v) <• (b : A₂) := by
    rw [smul_add, smul_add]
    abel
  have h12_iff_13 :
      (sylvesterParamRel1 a b c u v ∧ sylvesterParamRel2 a b c u v) ↔
        (sylvesterParamRel1 a b c u v ∧ sylvesterParamRel3 a b c u v) := by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have htot :
          (a : A₁) • (u + v) + (u + v) <• (b : A₂) =
            (a : A₁) • ((↑a⁻¹ : A₁) • (c <• (↑b⁻¹ : A₂))) +
              ((↑a⁻¹ : A₁) • (c <• (↑b⁻¹ : A₂))) <• (b : A₂) := by
        calc
          (a : A₁) • (u + v) + (u + v) <• (b : A₂) =
              ((a : A₁) • v + u <• (b : A₂)) + ((a : A₁) • u + v <• (b : A₂)) := hsum_rel.symm
          _ = barc + (barc + regularCompanion a b c) := by rw [h1, h2]
          _ = (2 : ℂ) • barc + regularCompanion a b c := by
              rw [two_smul]
              abel
          _ = (a : A₁) • ((↑a⁻¹ : A₁) • (c <• (↑b⁻¹ : A₂))) +
                ((↑a⁻¹ : A₁) • (c <• (↑b⁻¹ : A₂))) <• (b : A₂) := h2barc
      calc
        u + v = regularSylvesterIntegral (a : A₁) (b : A₂)
            ((a : A₁) • (u + v) + (u + v) <• (b : A₂)) :=
          regularSylvester_unique ha hb rfl
        _ = regularSylvesterIntegral (a : A₁) (b : A₂)
              ((a : A₁) • ((↑a⁻¹ : A₁) • (c <• (↑b⁻¹ : A₂))) +
                ((↑a⁻¹ : A₁) • (c <• (↑b⁻¹ : A₂))) <• (b : A₂)) := by
          rw [htot]
        _ = (↑a⁻¹ : A₁) • (c <• (↑b⁻¹ : A₂)) :=
          (regularSylvester_unique ha hb rfl).symm
    · rintro ⟨h1, h3⟩
      refine ⟨h1, ?_⟩
      unfold sylvesterParamRel2
      have htot := hsum_rel
      rw [h1, h3, ← h2barc, two_smul, add_assoc] at htot
      exact add_left_cancel htot
  have h32_iff_13 :
      (sylvesterParamRel3 a b c u v ∧ sylvesterParamRel2 a b c u v) ↔
        (sylvesterParamRel1 a b c u v ∧ sylvesterParamRel3 a b c u v) := by
    constructor
    · rintro ⟨h3, h2⟩
      refine ⟨?_, h3⟩
      unfold sylvesterParamRel1
      have htot := hsum_rel
      rw [h2, h3, ← h2barc, two_smul] at htot
      have htot' :
          ((a : A₁) • v + u <• (b : A₂)) + (barc + regularCompanion a b c) =
            barc + (barc + regularCompanion a b c) := by
        simpa [add_assoc] using htot
      exact add_right_cancel htot'
    · intro h13
      exact ⟨h13.2, (h12_iff_13.mpr h13).2⟩
  have h13_iff_14 :
      (sylvesterParamRel1 a b c u v ∧ sylvesterParamRel3 a b c u v) ↔
        (sylvesterParamRel1 a b c u v ∧ sylvesterParamRel4 a b u v) := by
    have hident :
        (a : A₁) • ((a : A₁) • v + u <• (b : A₂)) +
          ((a : A₁) • v + u <• (b : A₂)) <• (b : A₂) =
        ((a : A₁) ^ 2 • v + u <• (b : A₂) ^ 2) +
          ((a : A₁) • (u + v)) <• (b : A₂) := by
      simp only [smul_add, ← mul_smul, ← sq,
        smul_comm (a : A₁) (MulOpposite.op (b : A₂))]
      abel
    constructor
    · rintro ⟨h1, h3⟩
      refine ⟨h1, (sylvesterParamRel4_iff_quad_zero ha hb u v).mpr ?_⟩
      have h1' := hident
      rw [h1, hbarc, h3] at h1'
      have hterm :
          ((a : A₁) • ((↑a⁻¹ : A₁) • (c <• (↑b⁻¹ : A₂)))) <• (b : A₂) = c := by
        rw [← mul_smul, Units.mul_inv, one_smul,
          ← mul_smul (MulOpposite.op (b : A₂)) (MulOpposite.op (↑b⁻¹ : A₂)) c,
          ← MulOpposite.op_mul, Units.inv_mul, MulOpposite.op_one, one_smul]
      rw [hterm] at h1'
      have h0 : ((a : A₁) ^ 2 • v + u <• (b : A₂) ^ 2) + c = 0 + c := by
        simpa using h1'.symm
      exact add_right_cancel h0
    · rintro ⟨h1, h4⟩
      refine ⟨h1, ?_⟩
      have hq0 := (sylvesterParamRel4_iff_quad_zero ha hb u v).mp h4
      have h1' := hident
      rw [h1, hbarc, hq0, zero_add] at h1'
      calc
        u + v = (↑a⁻¹ : A₁) • (((a : A₁) • (u + v)) <• (b : A₂) <• (↑b⁻¹ : A₂)) := by
          rw [← mul_smul (MulOpposite.op (↑b⁻¹ : A₂)) (MulOpposite.op (b : A₂))
              ((a : A₁) • (u + v)),
            ← MulOpposite.op_mul, Units.mul_inv, MulOpposite.op_one, one_smul,
            ← mul_smul, Units.inv_mul, one_smul]
        _ = (↑a⁻¹ : A₁) • (c <• (↑b⁻¹ : A₂)) := by rw [h1']
  have h43_iff_13 :
      (sylvesterParamRel4 a b u v ∧ sylvesterParamRel3 a b c u v) ↔
        (sylvesterParamRel1 a b c u v ∧ sylvesterParamRel3 a b c u v) := by
    have hident :
        (a : A₁) • ((a : A₁) • v + u <• (b : A₂)) +
          ((a : A₁) • v + u <• (b : A₂)) <• (b : A₂) =
        ((a : A₁) ^ 2 • v + u <• (b : A₂) ^ 2) +
          ((a : A₁) • (u + v)) <• (b : A₂) := by
      simp only [smul_add, ← mul_smul, ← sq,
        smul_comm (a : A₁) (MulOpposite.op (b : A₂))]
      abel
    constructor
    · rintro ⟨h4, h3⟩
      refine ⟨?_, h3⟩
      have hq0 := (sylvesterParamRel4_iff_quad_zero ha hb u v).mp h4
      have h1' := hident
      rw [hq0, zero_add, h3] at h1'
      have hterm :
          ((a : A₁) • ((↑a⁻¹ : A₁) • (c <• (↑b⁻¹ : A₂)))) <• (b : A₂) = c := by
        rw [← mul_smul, Units.mul_inv, one_smul,
          ← mul_smul (MulOpposite.op (b : A₂)) (MulOpposite.op (↑b⁻¹ : A₂)) c,
          ← MulOpposite.op_mul, Units.inv_mul, MulOpposite.op_one, one_smul]
      rw [hterm, ← hbarc] at h1'
      calc
        (a : A₁) • v + u <• (b : A₂) =
            regularSylvesterIntegral (a : A₁) (b : A₂)
              ((a : A₁) • ((a : A₁) • v + u <• (b : A₂)) +
                ((a : A₁) • v + u <• (b : A₂)) <• (b : A₂)) :=
          regularSylvester_unique ha hb rfl
        _ = regularSylvesterIntegral (a : A₁) (b : A₂) ((a : A₁) • barc + barc <• (b : A₂)) := by
          rw [h1']
        _ = barc := (regularSylvester_unique ha hb rfl).symm
    · intro h13
      exact ⟨(h13_iff_14.mp h13).2, h13.2⟩
  tfae_have 1 ↔ 3 := h12_iff_13
  tfae_have 2 ↔ 3 := h32_iff_13
  tfae_have 4 ↔ 3 := h43_iff_13
  tfae_have 3 ↔ 5 := h13_iff_14
  tfae_finish

/-- Any of the five pairs in Lemma 4.1 implies all four relations (38)–(41). -/
theorem sylvesterParam_all_of_two {a : A₁ˣ} {b : A₂ˣ}
    (ha : spectrum ℂ (a : A₁) ⊆ openRightHalfPlane)
    (hb : spectrum ℂ (b : A₂) ⊆ openRightHalfPlane) {c u v : M}
    (h : (sylvesterParamRel1 a b c u v ∧ sylvesterParamRel2 a b c u v) ∨
      (sylvesterParamRel3 a b c u v ∧ sylvesterParamRel2 a b c u v) ∨
      (sylvesterParamRel1 a b c u v ∧ sylvesterParamRel3 a b c u v) ∨
      (sylvesterParamRel4 a b u v ∧ sylvesterParamRel3 a b c u v) ∨
      (sylvesterParamRel1 a b c u v ∧ sylvesterParamRel4 a b u v)) :
    sylvesterParamRel1 a b c u v ∧ sylvesterParamRel2 a b c u v ∧
      sylvesterParamRel3 a b c u v ∧ sylvesterParamRel4 a b u v := by
  have htfae := sylvesterParam_two_of_four_tfae ha hb c u v
  have h12 : sylvesterParamRel1 a b c u v ∧ sylvesterParamRel2 a b c u v := by
    rcases h with h12 | h32 | h13 | h43 | h14
    · exact h12
    · exact (htfae.out 2 1).mp h32
    · exact (htfae.out 3 1).mp h13
    · exact (htfae.out 4 1).mp h43
    · exact (htfae.out 5 1).mp h14
  have h13 := (htfae.out 1 3).mp h12
  have h14 := (htfae.out 1 5).mp h12
  exact ⟨h12.1, h12.2, h13.2, h14.2⟩

end FourRelations

section LemmaUvsylErratumAndRepair

/-- **Counterexample to the literal statement of Lemma 4.2** (`arXiv:2605.13419v1`,
Section 4): taking $A_1 = A_2 = M = \mathbb{C}$, $a = b = 1$, $c = 0$, $u = 0$, and $v = 1$,
both uncoupled Sylvester equations (b) $au - ub = a\bar{c}b^{-1}$ and
(c) $av - vb = -a^{-1}\bar{c}b$ hold trivially ($0 = 0$), yet $(u, v) = (0, 1)$ violates
$u + v = a^{-1} c b^{-1}$ and $a v + u b = \bar{c}$ and therefore satisfies none of the four
relations (38)–(41). -/
theorem not_uvsyl_literal_counterexample :
    ∃ (a b : ℂˣ) (c u v : ℂ),
      (spectrum ℂ (a : ℂ) ∩ spectrum ℂ (b : ℂ)).Nonempty ∧
      spectrum ℂ (a : ℂ) ⊆ openRightHalfPlane ∧
      spectrum ℂ (b : ℂ) ⊆ openRightHalfPlane ∧
      ((a : ℂ) • u - u <• (b : ℂ) =
        ((a : ℂ) • regularSylvesterIntegral (a : ℂ) (b : ℂ) c) <• (↑b⁻¹ : ℂ)) ∧
      ((a : ℂ) • v - v <• (b : ℂ) =
        -((↑a⁻¹ : ℂ) • (regularSylvesterIntegral (a : ℂ) (b : ℂ) c <• (b : ℂ)))) ∧
      ¬sylvesterParamRel1 a b c u v ∧
      ¬sylvesterParamRel2 a b c u v ∧
      ¬sylvesterParamRel3 a b c u v ∧
      ¬sylvesterParamRel4 a b u v := by
  have hspec1 : spectrum ℂ (1 : ℂ) = {1} := by
    simp
  have hsub1 : spectrum ℂ (1 : ℂ) ⊆ openRightHalfPlane := by
    rw [hspec1]
    intro z hz
    rw [Set.mem_singleton_iff.mp hz, mem_openRightHalfPlane_iff]
    norm_num
  have hbarc0 : regularSylvesterIntegral (1 : ℂ) (1 : ℂ) (0 : ℂ) = 0 := by
    simp
  refine ⟨1, 1, 0, 0, 1, ⟨1, by simp [hspec1]⟩, hsub1, hsub1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hbarc0]
  · simp [hbarc0]
  · simp [sylvesterParamRel1, hbarc0]
  · simp [sylvesterParamRel2, regularCompanion, hbarc0]
  · simp [sylvesterParamRel3]
  · simp [sylvesterParamRel4]

variable {A₁ A₂ M : Type*}
variable [NormedRing A₁] [NormedAlgebra ℂ A₁] [CompleteSpace A₁]
variable [NormedRing A₂] [NormedAlgebra ℂ A₂] [CompleteSpace A₂]
variable [NormedAddCommGroup M] [NormedSpace ℂ M] [CompleteSpace M]
variable [Module A₁ M] [IsBoundedSMul A₁ M] [IsScalarTower ℂ A₁ M]
variable [Module A₂ᵐᵒᵖ M] [IsBoundedSMul A₂ᵐᵒᵖ M] [IsScalarTower ℂ A₂ᵐᵒᵖ M]
variable [SMulCommClass A₁ A₂ᵐᵒᵖ M]

private lemma rel1_iff_u_eq_of_rel3 {a : A₁ˣ} {b : A₂ˣ}
    (ha : spectrum ℂ (a : A₁) ⊆ openRightHalfPlane)
    (hb : spectrum ℂ (b : A₂) ⊆ openRightHalfPlane)
    {c u v : M} (h3 : sylvesterParamRel3 a b c u v) :
    sylvesterParamRel1 a b c u v ↔
      (a : A₁) • u - u <• (b : A₂) =
        ((a : A₁) • regularSylvesterIntegral (a : A₁) (b : A₂) c) <• (↑b⁻¹ : A₂) := by
  set barc : M := regularSylvesterIntegral (a : A₁) (b : A₂) c
  have hbarc : (a : A₁) • barc + barc <• (b : A₂) = c :=
    regularSylvesterIntegral_spec ha hb c
  have hv_eq : v = (↑a⁻¹ : A₁) • (c <• (↑b⁻¹ : A₂)) - u :=
    eq_sub_of_add_eq' h3
  have hid :
      (a : A₁) • v + u <• (b : A₂) - barc =
        ((a : A₁) • barc) <• (↑b⁻¹ : A₂) - ((a : A₁) • u - u <• (b : A₂)) := by
    rw [hv_eq, smul_sub, ← mul_smul, Units.mul_inv, one_smul, ← hbarc]
    simp only [smul_add, ← mul_smul, ← MulOpposite.op_mul, Units.mul_inv,
      MulOpposite.op_one, one_smul]
    abel
  constructor
  · intro h1
    have h0 : (a : A₁) • v + u <• (b : A₂) - barc = 0 := sub_eq_zero.mpr h1
    rw [hid] at h0
    exact (sub_eq_zero.mp h0).symm
  · intro hu
    have h0 : ((a : A₁) • barc) <• (↑b⁻¹ : A₂) - ((a : A₁) • u - u <• (b : A₂)) = 0 :=
      sub_eq_zero.mpr hu.symm
    rw [← hid] at h0
    exact sub_eq_zero.mp h0

private lemma rel1_iff_v_eq_of_rel3 {a : A₁ˣ} {b : A₂ˣ}
    (ha : spectrum ℂ (a : A₁) ⊆ openRightHalfPlane)
    (hb : spectrum ℂ (b : A₂) ⊆ openRightHalfPlane)
    {c u v : M} (h3 : sylvesterParamRel3 a b c u v) :
    sylvesterParamRel1 a b c u v ↔
      (a : A₁) • v - v <• (b : A₂) =
        -((↑a⁻¹ : A₁) • (regularSylvesterIntegral (a : A₁) (b : A₂) c <• (b : A₂))) := by
  set barc : M := regularSylvesterIntegral (a : A₁) (b : A₂) c
  have hbarc : (a : A₁) • barc + barc <• (b : A₂) = c :=
    regularSylvesterIntegral_spec ha hb c
  have hu_eq : u = (↑a⁻¹ : A₁) • (c <• (↑b⁻¹ : A₂)) - v :=
    eq_sub_of_add_eq h3
  have hid :
      (a : A₁) • v + u <• (b : A₂) - barc =
        ((a : A₁) • v - v <• (b : A₂)) +
          (↑a⁻¹ : A₁) • (barc <• (b : A₂)) := by
    rw [hu_eq, smul_sub,
      (smul_comm (↑a⁻¹ : A₁) (MulOpposite.op (b : A₂)) (c <• (↑b⁻¹ : A₂))).symm,
      ← mul_smul (MulOpposite.op (b : A₂)) (MulOpposite.op (↑b⁻¹ : A₂)) c,
      ← MulOpposite.op_mul, Units.inv_mul, MulOpposite.op_one, one_smul, ← hbarc]
    simp only [smul_add, ← mul_smul, Units.inv_mul, one_smul]
    abel
  constructor
  · intro h1
    have h0 : (a : A₁) • v + u <• (b : A₂) - barc = 0 := sub_eq_zero.mpr h1
    rw [hid] at h0
    exact eq_neg_of_add_eq_zero_left h0
  · intro hv
    have h0 : ((a : A₁) • v - v <• (b : A₂)) + (↑a⁻¹ : A₁) • (barc <• (b : A₂)) = 0 :=
      add_eq_zero_iff_eq_neg.mpr hv
    rw [← hid] at h0
    exact sub_eq_zero.mp h0

/-- **Sharp repair of Lemma 4.2**: When $(u, v) \in M \times M$ is coupled by
$u + v = a^{-1} c b^{-1}$, the pair $(u, v)$ satisfies all four relations (38)–(41) if and
only if $au - ub = a\bar{c}b^{-1}$, and if and only if $av - vb = -a^{-1}\bar{c}b$. -/
theorem uvsyl_repaired_tfae {a : A₁ˣ} {b : A₂ˣ}
    (ha : spectrum ℂ (a : A₁) ⊆ openRightHalfPlane)
    (hb : spectrum ℂ (b : A₂) ⊆ openRightHalfPlane) (c u v : M) :
    List.TFAE [
      sylvesterParamRel1 a b c u v ∧ sylvesterParamRel2 a b c u v ∧
        sylvesterParamRel3 a b c u v ∧ sylvesterParamRel4 a b u v,
      sylvesterParamRel3 a b c u v ∧
        (a : A₁) • u - u <• (b : A₂) =
          ((a : A₁) • regularSylvesterIntegral (a : A₁) (b : A₂) c) <• (↑b⁻¹ : A₂),
      sylvesterParamRel3 a b c u v ∧
        (a : A₁) • v - v <• (b : A₂) =
          -((↑a⁻¹ : A₁) • (regularSylvesterIntegral (a : A₁) (b : A₂) c <• (b : A₂)))
    ] := by
  tfae_have 1 ↔ 2 := by
    constructor
    · rintro ⟨h1, _, h3, _⟩
      exact ⟨h3, (rel1_iff_u_eq_of_rel3 ha hb h3).mp h1⟩
    · rintro ⟨h3, hu⟩
      have h1 := (rel1_iff_u_eq_of_rel3 ha hb h3).mpr hu
      exact sylvesterParam_all_of_two ha hb (Or.inr (Or.inr (Or.inl ⟨h1, h3⟩)))
  tfae_have 1 ↔ 3 := by
    constructor
    · rintro ⟨h1, _, h3, _⟩
      exact ⟨h3, (rel1_iff_v_eq_of_rel3 ha hb h3).mp h1⟩
    · rintro ⟨h3, hv⟩
      have h1 := (rel1_iff_v_eq_of_rel3 ha hb h3).mpr hv
      exact sylvesterParam_all_of_two ha hb (Or.inr (Or.inr (Or.inl ⟨h1, h3⟩)))
  tfae_finish

/-- Existential projection of Lemma 4.2 onto $u$: there exists $v \in M$ such that
$(u, v)$ solves the four-equation system (38)–(41) if and only if $a u - u b = a \bar{c} b^{-1}$. -/
theorem exists_v_uvsyl_iff {a : A₁ˣ} {b : A₂ˣ}
    (ha : spectrum ℂ (a : A₁) ⊆ openRightHalfPlane)
    (hb : spectrum ℂ (b : A₂) ⊆ openRightHalfPlane) (c u : M) :
    (∃ v : M, sylvesterParamRel1 a b c u v ∧ sylvesterParamRel2 a b c u v ∧
      sylvesterParamRel3 a b c u v ∧ sylvesterParamRel4 a b u v) ↔
      (a : A₁) • u - u <• (b : A₂) =
        ((a : A₁) • regularSylvesterIntegral (a : A₁) (b : A₂) c) <• (↑b⁻¹ : A₂) := by
  constructor
  · rintro ⟨v, hall⟩
    have h12 := (uvsyl_repaired_tfae ha hb c u v).out 1 2
    exact (h12.mp hall).2
  · intro hu
    let v : M := (↑a⁻¹ : A₁) • (c <• (↑b⁻¹ : A₂)) - u
    have h3 : sylvesterParamRel3 a b c u v := add_sub_cancel u _
    have h21 := (uvsyl_repaired_tfae ha hb c u v).out 2 1
    exact ⟨v, h21.mp ⟨h3, hu⟩⟩

/-- Existential projection of Lemma 4.2 onto $v$: there exists $u \in M$ such that
$(u, v)$ solves the four-equation system (38)–(41) if and only if
$a v - v b = -a^{-1} \bar{c} b$. -/
theorem exists_u_uvsyl_iff {a : A₁ˣ} {b : A₂ˣ}
    (ha : spectrum ℂ (a : A₁) ⊆ openRightHalfPlane)
    (hb : spectrum ℂ (b : A₂) ⊆ openRightHalfPlane) (c v : M) :
    (∃ u : M, sylvesterParamRel1 a b c u v ∧ sylvesterParamRel2 a b c u v ∧
      sylvesterParamRel3 a b c u v ∧ sylvesterParamRel4 a b u v) ↔
      (a : A₁) • v - v <• (b : A₂) =
        -((↑a⁻¹ : A₁) • (regularSylvesterIntegral (a : A₁) (b : A₂) c <• (b : A₂))) := by
  constructor
  · rintro ⟨u, hall⟩
    have h13 := (uvsyl_repaired_tfae ha hb c u v).out 1 3
    exact (h13.mp hall).2
  · intro hv
    let u : M := (↑a⁻¹ : A₁) • (c <• (↑b⁻¹ : A₂)) - v
    have h3 : sylvesterParamRel3 a b c u v := sub_add_cancel _ v
    have h31 := (uvsyl_repaired_tfae ha hb c u v).out 3 1
    exact ⟨u, h31.mp ⟨h3, hv⟩⟩

end LemmaUvsylErratumAndRepair

section Theorem4of2

variable {A₁ A₂ M : Type*}
variable [NormedRing A₁] [NormedAlgebra ℂ A₁] [CompleteSpace A₁]
variable [NormedRing A₂] [NormedAlgebra ℂ A₂] [CompleteSpace A₂]
variable [NormedAddCommGroup M] [NormedSpace ℂ M] [CompleteSpace M]
variable [Module A₁ M] [IsBoundedSMul A₁ M] [IsScalarTower ℂ A₁ M]
variable [Module A₂ᵐᵒᵖ M] [IsBoundedSMul A₂ᵐᵒᵖ M] [IsScalarTower ℂ A₂ᵐᵒᵖ M]
variable [SMulCommClass A₁ A₂ᵐᵒᵖ M]

/-- **Theorem 4.1 (System for $u$ and $v$)**: When
$\sigma_{\mathbb{C}}(a) \cup \sigma_{\mathbb{C}}(b) \subset \Lambda_{\pi/3}$, if $u, v \in M$
solve any two of the four equations (38)–(41), then $(u, v)$ solves all four. -/
theorem sylvesterParam_four_of_two_sector_pi_div_three {a : A₁ˣ} {b : A₂ˣ}
    (ha : spectrum ℂ (a : A₁) ⊆ openSector (Real.pi / 3))
    (hb : spectrum ℂ (b : A₂) ⊆ openSector (Real.pi / 3)) {c u v : M}
    (htwo :
      (sylvesterParamRel1 a b c u v ∧ sylvesterParamRel2 a b c u v) ∨
      (sylvesterParamRel1 a b c u v ∧ sylvesterParamRel3 a b c u v) ∨
      (sylvesterParamRel1 a b c u v ∧ sylvesterParamRel4 a b u v) ∨
      (sylvesterParamRel2 a b c u v ∧ sylvesterParamRel3 a b c u v) ∨
      (sylvesterParamRel2 a b c u v ∧ sylvesterParamRel4 a b u v) ∨
      (sylvesterParamRel3 a b c u v ∧ sylvesterParamRel4 a b u v)) :
    sylvesterParamRel1 a b c u v ∧ sylvesterParamRel2 a b c u v ∧
      sylvesterParamRel3 a b c u v ∧ sylvesterParamRel4 a b u v := by
  have ha' : spectrum ℂ (a : A₁) ⊆ openRightHalfPlane :=
    ha.trans openSector_pi_div_three_subset_openRightHalfPlane
  have hb' : spectrum ℂ (b : A₂) ⊆ openRightHalfPlane :=
    hb.trans openSector_pi_div_three_subset_openRightHalfPlane
  rcases htwo with h12 | h13 | h14 | h23 | h24 | h34
  · exact sylvesterParam_all_of_two ha' hb' (Or.inl h12)
  · exact sylvesterParam_all_of_two ha' hb' (Or.inr (Or.inr (Or.inl h13)))
  · exact sylvesterParam_all_of_two ha' hb' (Or.inr (Or.inr (Or.inr (Or.inr h14))))
  · exact sylvesterParam_all_of_two ha' hb' (Or.inr (Or.inl h23.symm))
  · rcases h24 with ⟨h2, h4⟩
    set barc : M := regularSylvesterIntegral (a : A₁) (b : A₂) c
    have hq0 : (a : A₁) ^ 2 • v + u <• (b : A₂) ^ 2 = 0 :=
      (sylvesterParamRel4_iff_quad_zero ha' hb' u v).mp h4
    have hv_eq : v = -((↑a⁻¹ : A₁) ^ 2 • (u <• (b : A₂) ^ 2)) := by
      have hv1 : (a : A₁) ^ 2 • v = -(u <• (b : A₂) ^ 2) := eq_neg_of_add_eq_zero_left hq0
      calc
        v = (↑a⁻¹ : A₁) ^ 2 • ((a : A₁) ^ 2 • v) := by
          rw [← mul_smul, sq, sq, mul_assoc, ← mul_assoc (↑a⁻¹ : A₁) (a : A₁),
            Units.inv_mul, one_mul, Units.inv_mul, one_smul]
        _ = -((↑a⁻¹ : A₁) ^ 2 • (u <• (b : A₂) ^ 2)) := by rw [hv1, smul_neg]
    have hcubic :
        (a : A₁) ^ 3 • u - u <• (b : A₂) ^ 3 =
          (a : A₁) ^ 2 • barc + (a : A₁) • (barc <• (b : A₂)) +
            ((a : A₁) ^ 3 • barc) <• (↑b⁻¹ : A₂) := by
      have h2' : (a : A₁) • u - ((↑a⁻¹ : A₁) ^ 2 • (u <• (b : A₂) ^ 3)) =
          barc + regularCompanion a b c := by
        have hvb : v <• (b : A₂) = -((↑a⁻¹ : A₁) ^ 2 • (u <• (b : A₂) ^ 3)) := by
          rw [hv_eq, smul_neg,
            ← smul_comm ((↑a⁻¹ : A₁) ^ 2) (MulOpposite.op (b : A₂)) (u <• (b : A₂) ^ 2),
            ← mul_smul, ← MulOpposite.op_mul, ← pow_succ]
        unfold sylvesterParamRel2 at h2
        simpa [sub_eq_add_neg, hvb] using h2
      have hmul := congrArg ((a : A₁) ^ 2 • ·) h2'
      simp only [smul_sub, ← mul_smul] at hmul
      have hr_expand :
          (a : A₁) ^ 2 • (barc + regularCompanion a b c) =
            (a : A₁) ^ 2 • barc + (a : A₁) • (barc <• (b : A₂)) +
              ((a : A₁) ^ 3 • barc) <• (↑b⁻¹ : A₂) := by
        dsimp only [regularCompanion]
        change (a : A₁) ^ 2 • (barc + ((↑a⁻¹ : A₁) • (barc <• (b : A₂)) +
            ((a : A₁) • barc) <• (↑b⁻¹ : A₂))) = _
        rw [smul_add, smul_add, sq,
          mul_smul (a : A₁) (a : A₁) ((↑a⁻¹ : A₁) • (barc <• (b : A₂))),
          ← mul_smul (a : A₁) (↑a⁻¹ : A₁) (barc <• (b : A₂)), Units.mul_inv, one_smul,
          smul_comm ((a : A₁) * (a : A₁)) (MulOpposite.op (↑b⁻¹ : A₂)) ((a : A₁) • barc),
          ← mul_smul, ← sq, ← pow_succ]
        abel
      have ha3 : (a : A₁) ^ 2 * (a : A₁) = (a : A₁) ^ 3 := by rw [← pow_succ]
      have ha2inv : (a : A₁) ^ 2 * (↑a⁻¹ : A₁) ^ 2 = 1 := by
        rw [sq, sq, mul_assoc, ← mul_assoc (a : A₁) (↑a⁻¹ : A₁),
          Units.mul_inv, one_mul, Units.mul_inv]
      simpa [ha3, ha2inv, one_smul, hr_expand] using hmul
    set xi : M := (a : A₁) • u - u <• (b : A₂)
    set eta : M := ((a : A₁) • barc) <• (↑b⁻¹ : A₂)
    have hquad_xi :
        (a : A₁) ^ 2 • xi + ((a : A₁) • xi) <• (b : A₂) + xi <• (b : A₂) ^ 2 =
          (a : A₁) ^ 3 • u - u <• (b : A₂) ^ 3 := by
      dsimp only [xi]
      simp only [smul_sub, ← mul_smul, ← sq, ← pow_succ, ← pow_succ',
        ← MulOpposite.op_mul, ← MulOpposite.op_pow,
        smul_comm (a : A₁) (MulOpposite.op (b : A₂)),
        smul_comm ((a : A₁) ^ 2) (MulOpposite.op (b : A₂))]
      abel_nf
    have hquad_eta :
        (a : A₁) ^ 2 • eta + ((a : A₁) • eta) <• (b : A₂) + eta <• (b : A₂) ^ 2 =
          (a : A₁) ^ 2 • barc + (a : A₁) • (barc <• (b : A₂)) +
            ((a : A₁) ^ 3 • barc) <• (↑b⁻¹ : A₂) := by
      dsimp only [eta]
      have ht1 :
          (a : A₁) ^ 2 • (((a : A₁) • barc) <• (↑b⁻¹ : A₂)) =
            ((a : A₁) ^ 3 • barc) <• (↑b⁻¹ : A₂) := by
        rw [smul_comm ((a : A₁) ^ 2) (MulOpposite.op (↑b⁻¹ : A₂)),
          ← mul_smul, ← pow_succ]
      have ht2 :
          ((a : A₁) • (((a : A₁) • barc) <• (↑b⁻¹ : A₂))) <• (b : A₂) =
            (a : A₁) ^ 2 • barc := by
        rw [← smul_comm (a : A₁) (MulOpposite.op (b : A₂)),
          ← mul_smul, ← MulOpposite.op_mul, Units.inv_mul, MulOpposite.op_one, one_smul,
          ← mul_smul, ← sq]
      have ht3 :
          (((a : A₁) • barc) <• (↑b⁻¹ : A₂)) <• (b : A₂) ^ 2 =
            (a : A₁) • (barc <• (b : A₂)) := by
        rw [sq, MulOpposite.op_mul,
          mul_smul (MulOpposite.op (b : A₂)) (MulOpposite.op (b : A₂))
            (((a : A₁) • barc) <• (↑b⁻¹ : A₂)),
          ← mul_smul (MulOpposite.op (b : A₂)) (MulOpposite.op (↑b⁻¹ : A₂)) ((a : A₁) • barc),
          ← MulOpposite.op_mul, Units.inv_mul, MulOpposite.op_one, one_smul,
          (smul_comm (a : A₁) (MulOpposite.op (b : A₂)) barc).symm]
      rw [ht1, ht2, ht3]
      abel
    obtain ⟨_, huniq⟩ := existsUnique_quadratic_sylvester_of_sector_pi_div_three ha hb
      ((a : A₁) ^ 3 • u - u <• (b : A₂) ^ 3)
    dsimp only at huniq
    have hxi_eq_eta : xi = eta :=
      (huniq.2 xi hquad_xi).trans (huniq.2 eta (hquad_eta.trans hcubic.symm)).symm
    obtain ⟨v', hall'⟩ := (exists_v_uvsyl_iff ha' hb' c u).mpr hxi_eq_eta
    have hv_eq_v' : v = v' := by
      have hvb : v <• (b : A₂) = v' <• (b : A₂) := by
        have h1 := h2
        have h1' := hall'.2.1
        unfold sylvesterParamRel2 at h1 h1'
        exact add_left_cancel (h1.trans h1'.symm)
      calc
        v = (v <• (b : A₂)) <• (↑b⁻¹ : A₂) := by
          rw [← mul_smul, ← MulOpposite.op_mul, Units.mul_inv, MulOpposite.op_one, one_smul]
        _ = (v' <• (b : A₂)) <• (↑b⁻¹ : A₂) := by rw [hvb]
        _ = v' := by
          rw [← mul_smul, ← MulOpposite.op_mul, Units.mul_inv, MulOpposite.op_one, one_smul]
    simpa [hv_eq_v'] using hall'
  · exact sylvesterParam_all_of_two ha' hb' (Or.inr (Or.inr (Or.inr (Or.inl h34.symm))))

end Theorem4of2

section QuadraticMatrixAndUpMv

variable {A₁ A₂ M : Type*}
variable [NormedRing A₁] [NormedAlgebra ℂ A₁] [CompleteSpace A₁]
variable [NormedRing A₂] [NormedAlgebra ℂ A₂] [CompleteSpace A₂]
variable [NormedAddCommGroup M] [NormedSpace ℂ M] [CompleteSpace M]
variable [Module A₁ M] [IsBoundedSMul A₁ M] [IsScalarTower ℂ A₁ M]
variable [Module A₂ᵐᵒᵖ M] [IsBoundedSMul A₂ᵐᵒᵖ M] [IsScalarTower ℂ A₂ᵐᵒᵖ M]
variable [SMulCommClass A₁ A₂ᵐᵒᵖ M]

/-- The upper-triangular matrix $N_1 = \begin{bmatrix} a & -\bar{c} \\ 0 & -b \end{bmatrix}$
in $\mathcal{M}_0^{-1}$ (Section 4.1). -/
@[nolint defsWithUnderscore] noncomputable def paramMatrixN1 (a : A₁) (b : A₂) (c : M) :
    BimoduleMatrix A₁ M PUnit A₂ :=
  ⟨a, -regularSylvesterIntegral a b c, PUnit.unit, -b⟩

/-- The upper-triangular matrix
$N_2 = \begin{bmatrix} a & -\bar{c} - r \\ 0 & -b \end{bmatrix}$ in $\mathcal{M}_0^{-1}$
(Section 4.1). -/
@[nolint defsWithUnderscore] noncomputable def paramMatrixN2 (a : A₁ˣ) (b : A₂ˣ) (c : M) :
    BimoduleMatrix A₁ M PUnit A₂ :=
  ⟨(a : A₁), -(regularSylvesterIntegral (a : A₁) (b : A₂) c + regularCompanion a b c),
    PUnit.unit, -(b : A₂)⟩

/-- $N_1$ is invertible in $\mathcal{M}$ whenever $a \in A_1^\times$ and $b \in A_2^\times$. -/
@[nolint defsWithUnderscore]
noncomputable def paramMatrixN1Unit (a : A₁ˣ) (b : A₂ˣ) (c : M) :
    (BimoduleMatrix A₁ M PUnit A₂)ˣ :=
  BimoduleMatrix.unitOfDiagUnits a (-regularSylvesterIntegral (a : A₁) (b : A₂) c)
    PUnit.unit (-b)

/-- $N_2$ is invertible in $\mathcal{M}$ whenever $a \in A_1^\times$ and $b \in A_2^\times$. -/
@[nolint defsWithUnderscore]
noncomputable def paramMatrixN2Unit (a : A₁ˣ) (b : A₂ˣ) (c : M) :
    (BimoduleMatrix A₁ M PUnit A₂)ˣ :=
  BimoduleMatrix.unitOfDiagUnits a
    (-(regularSylvesterIntegral (a : A₁) (b : A₂) c + regularCompanion a b c))
    PUnit.unit (-b)

omit [CompleteSpace A₁] [CompleteSpace A₂] [CompleteSpace M]
  [IsBoundedSMul A₁ M] [IsScalarTower ℂ A₁ M]
  [IsBoundedSMul A₂ᵐᵒᵖ M] [IsScalarTower ℂ A₂ᵐᵒᵖ M] in
@[simp]
theorem coe_paramMatrixN1Unit (a : A₁ˣ) (b : A₂ˣ) (c : M) :
    (paramMatrixN1Unit a b c : BimoduleMatrix A₁ M PUnit A₂) =
      paramMatrixN1 (a : A₁) (b : A₂) c := by
  ext <;> simp [paramMatrixN1Unit, paramMatrixN1]

omit [CompleteSpace A₁] [CompleteSpace A₂] [CompleteSpace M]
  [IsBoundedSMul A₁ M] [IsScalarTower ℂ A₁ M]
  [IsBoundedSMul A₂ᵐᵒᵖ M] [IsScalarTower ℂ A₂ᵐᵒᵖ M] in
@[simp]
theorem coe_paramMatrixN2Unit (a : A₁ˣ) (b : A₂ˣ) (c : M) :
    (paramMatrixN2Unit a b c : BimoduleMatrix A₁ M PUnit A₂) =
      paramMatrixN2 a b c := by
  ext <;> simp [paramMatrixN2Unit, paramMatrixN2]

/-- **Quadratic equation $Y N_1 Y = N_2$ (eqs. (47)–(51))**: In any ring $R$, if $S \in R^\times$
is an invertible square root of $N_1$ ($S^2 = N_1$), then $Y N_1 Y = N_2$ holds if and only if
$(S Y S)^2 = S N_2 S$, equivalently $Y = S^{-1} Z S^{-1}$ for a square root $Z$ of $S N_2 S$. -/
theorem quadratic_matrix_eq_iff_sqrt {R : Type*} [Ring R]
    {N₁ N₂ : R} {S : Rˣ} (hS : (S : R) ^ 2 = N₁) (Y : R) :
    Y * N₁ * Y = N₂ ↔
      ∃ Z : R, Z ^ 2 = (S : R) * N₂ * (S : R) ∧ Y = (↑S⁻¹ : R) * Z * (↑S⁻¹ : R) := by
  have hN₁ : N₁ = (S : R) * (S : R) := by simpa [sq] using hS.symm
  constructor
  · intro hY
    refine ⟨(S : R) * Y * (S : R), ?_, ?_⟩
    · calc
        ((S : R) * Y * (S : R)) ^ 2 =
            (S : R) * (Y * ((S : R) * (S : R)) * Y) * (S : R) := by
          simp only [sq, mul_assoc]
        _ = (S : R) * (Y * N₁ * Y) * (S : R) := by rw [← hN₁]
        _ = (S : R) * N₂ * (S : R) := by rw [hY]
    · calc
        Y = ((↑S⁻¹ : R) * (S : R)) * Y * ((S : R) * (↑S⁻¹ : R)) := by
          rw [Units.inv_mul, Units.mul_inv, one_mul, mul_one]
        _ = (↑S⁻¹ : R) * ((S : R) * Y * (S : R)) * (↑S⁻¹ : R) := by
          simp only [mul_assoc]
  · rintro ⟨Z, hZ, rfl⟩
    calc
      ((↑S⁻¹ : R) * Z * (↑S⁻¹ : R)) * N₁ * ((↑S⁻¹ : R) * Z * (↑S⁻¹ : R)) =
          ((↑S⁻¹ : R) * Z * (↑S⁻¹ : R)) * ((S : R) * (S : R)) *
            ((↑S⁻¹ : R) * Z * (↑S⁻¹ : R)) := by
        rw [hN₁]
      _ = (↑S⁻¹ : R) * (Z * (((↑S⁻¹ : R) * (S : R)) * ((S : R) * (↑S⁻¹ : R))) * Z) *
            (↑S⁻¹ : R) := by
        simp only [mul_assoc]
      _ = (↑S⁻¹ : R) * (Z ^ 2) * (↑S⁻¹ : R) := by
        rw [Units.inv_mul, Units.mul_inv, one_mul, mul_one, sq]
      _ = ((↑S⁻¹ : R) * (S : R)) * N₂ * ((S : R) * (↑S⁻¹ : R)) := by
        rw [hZ]
        simp only [mul_assoc]
      _ = N₂ := by
        rw [Units.inv_mul, Units.mul_inv, one_mul, mul_one]

/-- The unipotent upper-triangular matrix
$Y_q = \begin{bmatrix} 1_{A_1} & q \\ 0 & 1_{A_2} \end{bmatrix} \in \mathcal{M}_0^{-1}$
(Section 4.1, eq. (56)). -/
@[nolint defsWithUnderscore]
def unipotentUpperMatrix (q : M) : BimoduleMatrix A₁ M PUnit A₂ :=
  ⟨1, q, PUnit.unit, 1⟩

omit [CompleteSpace A₁] [CompleteSpace A₂] [CompleteSpace M]
  [IsBoundedSMul A₁ M] [IsScalarTower ℂ A₁ M]
  [IsBoundedSMul A₂ᵐᵒᵖ M] [IsScalarTower ℂ A₂ᵐᵒᵖ M]
  [SMulCommClass A₁ A₂ᵐᵒᵖ M] in
/-- The unipotent upper-triangular matrix $Y_q$ as a unit in $\mathcal{M}_0^{-1}$. -/
@[nolint defsWithUnderscore]
def unipotentUpperUnit (q : M) : (BimoduleMatrix A₁ M PUnit A₂)ˣ where
  val := unipotentUpperMatrix q
  inv := unipotentUpperMatrix (-q)
  val_inv := by ext <;> simp [unipotentUpperMatrix]
  inv_val := by ext <;> simp [unipotentUpperMatrix]

omit [NormedAlgebra ℂ A₁] [CompleteSpace A₁] [NormedAlgebra ℂ A₂] [CompleteSpace A₂]
  [NormedSpace ℂ M] [CompleteSpace M] [IsBoundedSMul A₁ M] [IsScalarTower ℂ A₁ M]
  [IsBoundedSMul A₂ᵐᵒᵖ M] [IsScalarTower ℂ A₂ᵐᵒᵖ M] [SMulCommClass A₁ A₂ᵐᵒᵖ M] in
private lemma rothConjugate_negDiagMatrix (a : A₁ˣ) (b : A₂ˣ) {rhs e : M}
    (he : (a : A₁) • e + e <• (b : A₂) = rhs) :
    unipotentUpperMatrix (-e) * negDiagMatrix (a : A₁) (b : A₂) * unipotentUpperMatrix e =
      ⟨(a : A₁), rhs, PUnit.unit, -(b : A₂)⟩ := by
  ext
  · simp [unipotentUpperMatrix]
  · simp only [unipotentUpperMatrix, BimoduleMatrix.mul_a11, BimoduleMatrix.mul_a12,
      negDiagMatrix_a11, negDiagMatrix_a12, negDiagMatrix_a22,
      one_mul, zero_add, one_smul, MulOpposite.op_one, MulOpposite.op_neg,
      neg_smul, smul_neg, neg_neg]
    exact he
  · simp [unipotentUpperMatrix]

/-- **Roth's removal theorem for $N_1$ and $N_2$** (Section 4.1): since
$\sigma_{\mathbb{C}}(a) \cap \sigma_{\mathbb{C}}(-b) = \emptyset$, there exist unique
$e_1, e_2 \in M$ solving $a e_1 + e_1 b = -\bar{c}$ and $a e_2 + e_2 b = -\bar{c} - r$, and
$N_i = \begin{bmatrix} 1 & -e_i \\ 0 & 1 \end{bmatrix}
\begin{bmatrix} a & 0 \\ 0 & -b \end{bmatrix}
\begin{bmatrix} 1 & e_i \\ 0 & 1 \end{bmatrix}$. -/
theorem paramMatrixN1_roth_eq {a : A₁ˣ} {b : A₂ˣ}
    (ha : spectrum ℂ (a : A₁) ⊆ openRightHalfPlane)
    (hb : spectrum ℂ (b : A₂) ⊆ openRightHalfPlane) (c : M) :
    ∃! e₁ : M, (a : A₁) • e₁ + e₁ <• (b : A₂) = -regularSylvesterIntegral (a : A₁) (b : A₂) c ∧
      paramMatrixN1 (a : A₁) (b : A₂) c =
        unipotentUpperMatrix (-e₁) * negDiagMatrix (a : A₁) (b : A₂) *
          unipotentUpperMatrix e₁ := by
  set barc := regularSylvesterIntegral (a : A₁) (b : A₂) c
  refine ⟨regularSylvesterIntegral (a : A₁) (b : A₂) (-barc), ⟨?_, ?_⟩, fun e he ↦ ?_⟩
  · exact regularSylvesterIntegral_spec ha hb (-barc)
  · exact (rothConjugate_negDiagMatrix a b (regularSylvesterIntegral_spec ha hb (-barc))).symm
  · exact regularSylvester_unique ha hb he.1

theorem paramMatrixN2_roth_eq {a : A₁ˣ} {b : A₂ˣ}
    (ha : spectrum ℂ (a : A₁) ⊆ openRightHalfPlane)
    (hb : spectrum ℂ (b : A₂) ⊆ openRightHalfPlane) (c : M) :
    ∃! e₂ : M, (a : A₁) • e₂ + e₂ <• (b : A₂) =
        -(regularSylvesterIntegral (a : A₁) (b : A₂) c + regularCompanion a b c) ∧
      paramMatrixN2 a b c =
        unipotentUpperMatrix (-e₂) * negDiagMatrix (a : A₁) (b : A₂) *
          unipotentUpperMatrix e₂ := by
  set rhs := -(regularSylvesterIntegral (a : A₁) (b : A₂) c + regularCompanion a b c)
  refine ⟨regularSylvesterIntegral (a : A₁) (b : A₂) rhs, ⟨?_, ?_⟩, fun e he ↦ ?_⟩
  · exact regularSylvesterIntegral_spec ha hb rhs
  · exact (rothConjugate_negDiagMatrix a b (regularSylvesterIntegral_spec ha hb rhs)).symm
  · exact regularSylvester_unique ha hb he.1

private noncomputable def unitSmul (c : ℂˣ) {A : Type*} [Ring A] [Algebra ℂ A] (u : Aˣ) : Aˣ where
  val := (c : ℂ) • (u : A)
  inv := (↑c⁻¹ : ℂ) • (↑u⁻¹ : A)
  val_inv := by rw [smul_mul_smul_comm, Units.mul_inv, Units.mul_inv, one_smul]
  inv_val := by rw [smul_mul_smul_comm, Units.inv_mul, Units.inv_mul, one_smul]

private noncomputable def signCUnit (k : ℤ) : ℂˣ :=
  ⟨(-1 : ℂ) ^ k, (-1 : ℂ) ^ k, by rw [← mul_zpow]; norm_num, by rw [← mul_zpow]; norm_num⟩

private noncomputable def iCUnit : ℂˣ :=
  ⟨Complex.I, -Complex.I, by simp [Complex.I_mul_I], by simp [Complex.I_mul_I]⟩

/-- The explicit square-root family $N_1^{1/2}(k_1, k_2) \in \mathcal{M}_0^{-1}$ indexed by
$k_1, k_2 \in \mathbb{Z}$, built from invertible square roots $\xi \in \sqrt{a}$ and
$\eta \in \sqrt{b}$ (Section 4.1). -/
@[nolint defsWithUnderscore]
noncomputable def paramMatrixN1SqrtUnit (a : A₁ˣ) (b : A₂ˣ) (c : M)
    (uξ : A₁ˣ) (uη : A₂ˣ) (k₁ k₂ : ℤ) : (BimoduleMatrix A₁ M PUnit A₂)ˣ :=
  let e₁ := regularSylvesterIntegral (a : A₁) (b : A₂)
    (-regularSylvesterIntegral (a : A₁) (b : A₂) c)
  unipotentUpperUnit (-e₁) *
    BimoduleMatrix.unitOfDiagUnits (unitSmul (signCUnit k₁) uξ) 0 PUnit.unit
      (unitSmul (signCUnit k₂ * iCUnit) uη) *
    unipotentUpperUnit e₁

/-- The explicit square-root family $N_2^{1/2}(k_1, k_2) \in \mathcal{M}_0^{-1}$ (Section 4.1). -/
@[nolint defsWithUnderscore]
noncomputable def paramMatrixN2SqrtUnit (a : A₁ˣ) (b : A₂ˣ) (c : M)
    (uξ : A₁ˣ) (uη : A₂ˣ) (k₁ k₂ : ℤ) : (BimoduleMatrix A₁ M PUnit A₂)ˣ :=
  let e₂ := regularSylvesterIntegral (a : A₁) (b : A₂)
    (-(regularSylvesterIntegral (a : A₁) (b : A₂) c + regularCompanion a b c))
  unipotentUpperUnit (-e₂) *
    BimoduleMatrix.unitOfDiagUnits (unitSmul (signCUnit k₁) uξ) 0 PUnit.unit
      (unitSmul (signCUnit k₂ * iCUnit) uη) *
    unipotentUpperUnit e₂

private lemma unitSmul_sq_pos (k : ℤ) {A : Type*} [Ring A] [Algebra ℂ A] {a : A}
    {u : Aˣ} (hu : (u : A) ^ 2 = a) : ((unitSmul (signCUnit k) u : Aˣ) : A) ^ 2 = a := by
  dsimp only [unitSmul, signCUnit]
  have hu' : (u : A) * (u : A) = a := by simpa [sq] using hu
  rw [sq, smul_mul_smul_comm, hu', ← mul_zpow]
  norm_num

private lemma unitSmul_sq_neg_i (k : ℤ) {A : Type*} [Ring A] [Algebra ℂ A] {b : A}
    {u : Aˣ} (hu : (u : A) ^ 2 = b) :
    ((unitSmul (signCUnit k * iCUnit) u : Aˣ) : A) ^ 2 = -b := by
  dsimp only [unitSmul, signCUnit, iCUnit]
  have hu' : (u : A) * (u : A) = b := by simpa [sq] using hu
  rw [sq, smul_mul_smul_comm, hu']
  have hscalar : (((-1 : ℂ) ^ k * Complex.I) * ((-1 : ℂ) ^ k * Complex.I)) = -1 := by
    calc
      ((-1 : ℂ) ^ k * Complex.I) * ((-1 : ℂ) ^ k * Complex.I) =
          ((-1 : ℂ) * (-1 : ℂ)) ^ k * (Complex.I * Complex.I) := by rw [mul_zpow]; ring
      _ = -1 := by simp [Complex.I_mul_I]
  change (((-1 : ℂ) ^ k * Complex.I) * ((-1 : ℂ) ^ k * Complex.I)) • b = -b
  rw [hscalar, neg_one_smul]

omit [CompleteSpace A₁] [CompleteSpace A₂] [NormedSpace ℂ M] [CompleteSpace M]
  [IsBoundedSMul A₁ M] [IsScalarTower ℂ A₁ M] [IsBoundedSMul A₂ᵐᵒᵖ M]
  [IsScalarTower ℂ A₂ᵐᵒᵖ M] in
private lemma rothSqrtConjugate_sq (a : A₁ˣ) (b : A₂ˣ) {rhs e : M}
    (he : (a : A₁) • e + e <• (b : A₂) = rhs)
    {uξ : A₁ˣ} {uη : A₂ˣ} (hξ : (uξ : A₁) ^ 2 = (a : A₁)) (hη : (uη : A₂) ^ 2 = (b : A₂))
    (k₁ k₂ : ℤ) :
    ((unipotentUpperUnit (-e) *
        BimoduleMatrix.unitOfDiagUnits (unitSmul (signCUnit k₁) uξ) 0 PUnit.unit
          (unitSmul (signCUnit k₂ * iCUnit) uη) *
        unipotentUpperUnit e : (BimoduleMatrix A₁ M PUnit A₂)ˣ) :
      BimoduleMatrix A₁ M PUnit A₂) ^ 2 = ⟨(a : A₁), rhs, PUnit.unit, -(b : A₂)⟩ := by
  set U : (BimoduleMatrix A₁ M PUnit A₂)ˣ := unipotentUpperUnit e
  set D : (BimoduleMatrix A₁ M PUnit A₂)ˣ :=
    BimoduleMatrix.unitOfDiagUnits (unitSmul (signCUnit k₁) uξ) 0 PUnit.unit
      (unitSmul (signCUnit k₂ * iCUnit) uη)
  have hUinv : (unipotentUpperUnit (-e) : (BimoduleMatrix A₁ M PUnit A₂)ˣ) = U⁻¹ := by
    apply Units.ext
    rfl
  have hconj : (U⁻¹ * D * U) ^ 2 = U⁻¹ * D ^ 2 * U := by
    simp only [sq]
    calc
      U⁻¹ * D * U * (U⁻¹ * D * U) = U⁻¹ * D * (U * U⁻¹) * D * U := by simp only [mul_assoc]
      _ = U⁻¹ * (D * D) * U := by simp [mul_assoc]
  have hDsq : (D ^ 2 : (BimoduleMatrix A₁ M PUnit A₂)ˣ).1 = negDiagMatrix (a : A₁) (b : A₂) := by
    ext
    · simpa [D, sq] using unitSmul_sq_pos k₁ hξ
    · simp [D, sq]
    · simpa [D, sq] using unitSmul_sq_neg_i k₂ hη
  rw [hUinv, ← Units.val_pow_eq_pow_val, hconj]
  simp only [Units.val_mul, hDsq]
  exact rothConjugate_negDiagMatrix a b he

theorem paramMatrixN1SqrtUnit_sq {a : A₁ˣ} {b : A₂ˣ}
    (ha : spectrum ℂ (a : A₁) ⊆ openRightHalfPlane)
    (hb : spectrum ℂ (b : A₂) ⊆ openRightHalfPlane) (c : M)
    {uξ : A₁ˣ} {uη : A₂ˣ} (hξ : (uξ : A₁) ^ 2 = (a : A₁)) (hη : (uη : A₂) ^ 2 = (b : A₂))
    (k₁ k₂ : ℤ) :
    ((paramMatrixN1SqrtUnit a b c uξ uη k₁ k₂ : (BimoduleMatrix A₁ M PUnit A₂)ˣ) :
      BimoduleMatrix A₁ M PUnit A₂) ^ 2 = paramMatrixN1 (a : A₁) (b : A₂) c :=
  rothSqrtConjugate_sq a b (regularSylvesterIntegral_spec ha hb _) hξ hη k₁ k₂

theorem paramMatrixN2SqrtUnit_sq {a : A₁ˣ} {b : A₂ˣ}
    (ha : spectrum ℂ (a : A₁) ⊆ openRightHalfPlane)
    (hb : spectrum ℂ (b : A₂) ⊆ openRightHalfPlane) (c : M)
    {uξ : A₁ˣ} {uη : A₂ˣ} (hξ : (uξ : A₁) ^ 2 = (a : A₁)) (hη : (uη : A₂) ^ 2 = (b : A₂))
    (k₁ k₂ : ℤ) :
    ((paramMatrixN2SqrtUnit a b c uξ uη k₁ k₂ : (BimoduleMatrix A₁ M PUnit A₂)ˣ) :
      BimoduleMatrix A₁ M PUnit A₂) ^ 2 = paramMatrixN2 a b c :=
  rothSqrtConjugate_sq a b (regularSylvesterIntegral_spec ha hb _) hξ hη k₁ k₂

omit [CompleteSpace A₁] [CompleteSpace A₂] [CompleteSpace M]
  [IsBoundedSMul A₁ M] [IsBoundedSMul A₂ᵐᵒᵖ M] in
private lemma rothSqrt_mem_commutantUpper {a : A₁ˣ} {b : A₂ˣ} (e : M)
    {uξ : A₁ˣ} {uη : A₂ˣ}
    (hcommξ : Commute (uξ : A₁) (a : A₁)) (hcommη : Commute (b : A₂) (uη : A₂))
    (k₁ k₂ : ℤ) :
    ((unipotentUpperUnit (-e) *
        BimoduleMatrix.unitOfDiagUnits (unitSmul (signCUnit k₁) uξ) 0 PUnit.unit
          (unitSmul (signCUnit k₂ * iCUnit) uη) *
        unipotentUpperUnit e : (BimoduleMatrix A₁ M PUnit A₂)ˣ) :
      BimoduleMatrix A₁ M PUnit A₂) ∈ commutantUpperSubalgebra (M := M) (a : A₁) (b : A₂) := by
  rw [mem_commutantUpperSubalgebra_iff]
  simp only [Units.val_mul, unipotentUpperUnit, unipotentUpperMatrix, BimoduleMatrix.mul_a11,
    BimoduleMatrix.mul_a22, BimoduleMatrix.unitOfDiagUnits_val_a11,
    BimoduleMatrix.unitOfDiagUnits_val_a22, one_mul, mul_one, unitSmul, signCUnit, iCUnit]
  exact ⟨hcommξ.smul_left _, hcommη.smul_right _⟩

omit [CompleteSpace A₁] [CompleteSpace A₂] [CompleteSpace M]
  [IsBoundedSMul A₁ M] [IsBoundedSMul A₂ᵐᵒᵖ M] in
/-- Every $N_1^{1/2}(k_1, k_2)$ built from square roots $\xi, \eta$ commuting with $a, b$
belongs to $\mathcal{M}_0^{-1}$. -/
theorem paramMatrixN1SqrtUnit_mem_commutantUpper (a : A₁ˣ) (b : A₂ˣ) (c : M)
    {uξ : A₁ˣ} {uη : A₂ˣ}
    (hcommξ : Commute (uξ : A₁) (a : A₁)) (hcommη : Commute (b : A₂) (uη : A₂))
    (k₁ k₂ : ℤ) :
    ((paramMatrixN1SqrtUnit a b c uξ uη k₁ k₂ : (BimoduleMatrix A₁ M PUnit A₂)ˣ) :
      BimoduleMatrix A₁ M PUnit A₂) ∈ commutantUpperSubalgebra (M := M) (a : A₁) (b : A₂) :=
  rothSqrt_mem_commutantUpper _ hcommξ hcommη k₁ k₂

omit [CompleteSpace A₁] [CompleteSpace A₂] [CompleteSpace M]
  [IsBoundedSMul A₁ M] [IsBoundedSMul A₂ᵐᵒᵖ M] in
/-- Every $N_2^{1/2}(k_1, k_2)$ built from square roots $\xi, \eta$ commuting with $a, b$
belongs to $\mathcal{M}_0^{-1}$. -/
theorem paramMatrixN2SqrtUnit_mem_commutantUpper (a : A₁ˣ) (b : A₂ˣ) (c : M)
    {uξ : A₁ˣ} {uη : A₂ˣ}
    (hcommξ : Commute (uξ : A₁) (a : A₁)) (hcommη : Commute (b : A₂) (uη : A₂))
    (k₁ k₂ : ℤ) :
    ((paramMatrixN2SqrtUnit a b c uξ uη k₁ k₂ : (BimoduleMatrix A₁ M PUnit A₂)ˣ) :
      BimoduleMatrix A₁ M PUnit A₂) ∈ commutantUpperSubalgebra (M := M) (a : A₁) (b : A₂) :=
  rothSqrt_mem_commutantUpper _ hcommξ hcommη k₁ k₂

omit [CompleteSpace A₁] [CompleteSpace A₂] [CompleteSpace M]
  [IsBoundedSMul A₁ M] [IsScalarTower ℂ A₁ M]
  [IsBoundedSMul A₂ᵐᵒᵖ M] [IsScalarTower ℂ A₂ᵐᵒᵖ M] in
/-- $N_1$ viewed as an element of $\mathcal{M}_0$. -/
@[nolint defsWithUnderscore]
noncomputable def paramMatrixN1Sub (a : A₁ˣ) (b : A₂ˣ) (c : M) :
    commutantUpperSubalgebra (M := M) (a : A₁) (b : A₂) :=
  ⟨paramMatrixN1 (a : A₁) (b : A₂) c, Commute.refl _, (Commute.refl (b : A₂)).neg_right⟩

omit [CompleteSpace A₁] [CompleteSpace A₂] [CompleteSpace M]
  [IsBoundedSMul A₁ M] [IsScalarTower ℂ A₁ M]
  [IsBoundedSMul A₂ᵐᵒᵖ M] [IsScalarTower ℂ A₂ᵐᵒᵖ M] in
/-- $N_2$ viewed as an element of $\mathcal{M}_0$. -/
@[nolint defsWithUnderscore]
noncomputable def paramMatrixN2Sub (a : A₁ˣ) (b : A₂ˣ) (c : M) :
    commutantUpperSubalgebra (M := M) (a : A₁) (b : A₂) :=
  ⟨paramMatrixN2 a b c, Commute.refl _, (Commute.refl (b : A₂)).neg_right⟩

/-- Both square-root sets $\sqrt{N_1}, \sqrt{N_2} \subseteq \mathcal{M}^\times$ are non-empty
whenever $\sigma_{\mathbb{C}}(a) \cup \sigma_{\mathbb{C}}(b) \subset \mathbb{H}_r$ (see
`commutantUpper_unitBanachSqrtSet_paramMatrixN1_nonempty` for $\mathcal{M}_0^{-1}$). -/
theorem unitBanachSqrtSet_paramMatrixN1_nonempty {a : A₁ˣ} {b : A₂ˣ}
    (ha : spectrum ℂ (a : A₁) ⊆ openRightHalfPlane)
    (hb : spectrum ℂ (b : A₂) ⊆ openRightHalfPlane) (c : M) :
    (unitBanachSqrtSet (paramMatrixN1 (a : A₁) (b : A₂) c)).Nonempty := by
  obtain ⟨ξ, hξ, _, ⟨uξ, rfl⟩⟩ := exists_commuting_sqrt_of_spectrum_subset_openRightHalfPlane ha
  obtain ⟨η, hη, _, ⟨uη, rfl⟩⟩ := exists_commuting_sqrt_of_spectrum_subset_openRightHalfPlane hb
  exact ⟨paramMatrixN1SqrtUnit a b c uξ uη 0 0, paramMatrixN1SqrtUnit_sq ha hb c hξ hη 0 0⟩

theorem unitBanachSqrtSet_paramMatrixN2_nonempty {a : A₁ˣ} {b : A₂ˣ}
    (ha : spectrum ℂ (a : A₁) ⊆ openRightHalfPlane)
    (hb : spectrum ℂ (b : A₂) ⊆ openRightHalfPlane) (c : M) :
    (unitBanachSqrtSet (paramMatrixN2 a b c)).Nonempty := by
  obtain ⟨ξ, hξ, _, ⟨uξ, rfl⟩⟩ := exists_commuting_sqrt_of_spectrum_subset_openRightHalfPlane ha
  obtain ⟨η, hη, _, ⟨uη, rfl⟩⟩ := exists_commuting_sqrt_of_spectrum_subset_openRightHalfPlane hb
  exact ⟨paramMatrixN2SqrtUnit a b c uξ uη 0 0, paramMatrixN2SqrtUnit_sq ha hb c hξ hη 0 0⟩

private noncomputable def rothSqrtCommUnit (a : A₁ˣ) (b : A₂ˣ) (e : M)
    {uξ : A₁ˣ} {uη : A₂ˣ} (hcommξ : Commute (uξ : A₁) (a : A₁))
    (hcommη : Commute (uη : A₂) (b : A₂)) :
    (commutantUpperSubalgebra (M := M) (a : A₁) (b : A₂))ˣ :=
  let U := commutantUpperUnitOfUnits (M := M) 1 e 1 (Commute.one_left _) (Commute.one_right _)
  let D := commutantUpperUnitOfUnits (M := M) uξ 0 (unitSmul iCUnit uη)
    hcommξ (hcommη.symm.smul_right _)
  U⁻¹ * D * U

omit [CompleteSpace A₁] [CompleteSpace A₂] [CompleteSpace M]
  [IsBoundedSMul A₁ M] [IsBoundedSMul A₂ᵐᵒᵖ M] in
private lemma rothSqrtCommUnit_val_eq (a : A₁ˣ) (b : A₂ˣ) (e : M)
    {uξ : A₁ˣ} {uη : A₂ˣ} (hcommξ : Commute (uξ : A₁) (a : A₁))
    (hcommη : Commute (uη : A₂) (b : A₂)) :
    ((rothSqrtCommUnit a b e hcommξ hcommη).1 : BimoduleMatrix A₁ M PUnit A₂) =
      ((unipotentUpperUnit (-e) *
        BimoduleMatrix.unitOfDiagUnits (unitSmul (signCUnit 0) uξ) 0 PUnit.unit
          (unitSmul (signCUnit 0 * iCUnit) uη) *
        unipotentUpperUnit e : (BimoduleMatrix A₁ M PUnit A₂)ˣ) :
        BimoduleMatrix A₁ M PUnit A₂) := by
  ext <;> simp [rothSqrtCommUnit, unipotentUpperUnit, unipotentUpperMatrix, unitSmul, signCUnit]

/-- Both square-root sets $\sqrt{N_1}, \sqrt{N_2} \subseteq \mathcal{M}_0^{-1}$ are non-empty
whenever $\sigma_{\mathbb{C}}(a) \cup \sigma_{\mathbb{C}}(b) \subset \mathbb{H}_r$
(Section 4.1). -/
theorem commutantUpper_unitBanachSqrtSet_paramMatrixN1_nonempty {a : A₁ˣ} {b : A₂ˣ}
    (ha : spectrum ℂ (a : A₁) ⊆ openRightHalfPlane)
    (hb : spectrum ℂ (b : A₂) ⊆ openRightHalfPlane) (c : M) :
    (unitBanachSqrtSet (paramMatrixN1Sub (M := M) a b c)).Nonempty := by
  obtain ⟨ξ, hξ, hcommξ, ⟨uξ, rfl⟩⟩ :=
    exists_commuting_sqrt_of_spectrum_subset_openRightHalfPlane ha
  obtain ⟨η, hη, hcommη, ⟨uη, rfl⟩⟩ :=
    exists_commuting_sqrt_of_spectrum_subset_openRightHalfPlane hb
  let e₁ := regularSylvesterIntegral (a : A₁) (b : A₂)
    (-regularSylvesterIntegral (a : A₁) (b : A₂) c)
  refine ⟨rothSqrtCommUnit a b e₁ hcommξ hcommη, Subtype.ext ?_⟩
  change ((rothSqrtCommUnit a b e₁ hcommξ hcommη).1 : BimoduleMatrix A₁ M PUnit A₂) ^ 2 =
    paramMatrixN1 (a : A₁) (b : A₂) c
  rw [rothSqrtCommUnit_val_eq]
  exact paramMatrixN1SqrtUnit_sq ha hb c hξ hη 0 0

theorem commutantUpper_unitBanachSqrtSet_paramMatrixN2_nonempty {a : A₁ˣ} {b : A₂ˣ}
    (ha : spectrum ℂ (a : A₁) ⊆ openRightHalfPlane)
    (hb : spectrum ℂ (b : A₂) ⊆ openRightHalfPlane) (c : M) :
    (unitBanachSqrtSet (paramMatrixN2Sub (M := M) a b c)).Nonempty := by
  obtain ⟨ξ, hξ, hcommξ, ⟨uξ, rfl⟩⟩ :=
    exists_commuting_sqrt_of_spectrum_subset_openRightHalfPlane ha
  obtain ⟨η, hη, hcommη, ⟨uη, rfl⟩⟩ :=
    exists_commuting_sqrt_of_spectrum_subset_openRightHalfPlane hb
  let e₂ := regularSylvesterIntegral (a : A₁) (b : A₂)
    (-(regularSylvesterIntegral (a : A₁) (b : A₂) c + regularCompanion a b c))
  refine ⟨rothSqrtCommUnit a b e₂ hcommξ hcommη, Subtype.ext ?_⟩
  change ((rothSqrtCommUnit a b e₂ hcommξ hcommη).1 : BimoduleMatrix A₁ M PUnit A₂) ^ 2 =
    paramMatrixN2 a b c
  rw [rothSqrtCommUnit_val_eq]
  exact paramMatrixN2SqrtUnit_sq ha hb c hξ hη 0 0

/-- **Unconditional solvability of $Y N_1 Y = N_2$ in $\mathcal{M}_0^{-1}$** (Section 4.1,
eqs. (47)–(51)): whenever $\sigma_{\mathbb{C}}(a) \cup \sigma_{\mathbb{C}}(b) \subset \mathbb{H}_r$,
the quadratic equation $Y N_1 Y = N_2$ admits an invertible solution $Y \in \mathcal{M}_0^{-1}$. -/
theorem exists_paramMatrix_quad_eq {a : A₁ˣ} {b : A₂ˣ}
    (ha : spectrum ℂ (a : A₁) ⊆ openRightHalfPlane)
    (hb : spectrum ℂ (b : A₂) ⊆ openRightHalfPlane) (c : M) :
    ∃ Y : (commutantUpperSubalgebra (M := M) (a : A₁) (b : A₂))ˣ,
      (Y.1 : BimoduleMatrix A₁ M PUnit A₂) * paramMatrixN1 (a : A₁) (b : A₂) c *
        (Y.1 : BimoduleMatrix A₁ M PUnit A₂) = paramMatrixN2 a b c := by
  obtain ⟨ξ, hξ, hcommξ, ⟨uξ, rfl⟩⟩ :=
    exists_commuting_sqrt_of_spectrum_subset_openRightHalfPlane ha
  obtain ⟨η, hη, hcommη, ⟨uη, rfl⟩⟩ :=
    exists_commuting_sqrt_of_spectrum_subset_openRightHalfPlane hb
  let e₁ := regularSylvesterIntegral (a : A₁) (b : A₂)
    (-regularSylvesterIntegral (a : A₁) (b : A₂) c)
  let S₀ := rothSqrtCommUnit (M := M) a b e₁ hcommξ hcommη
  have hS_eq : (S₀.1 : BimoduleMatrix A₁ M PUnit A₂) =
      (paramMatrixN1SqrtUnit a b c uξ uη 0 0 : BimoduleMatrix A₁ M PUnit A₂) :=
    rothSqrtCommUnit_val_eq a b e₁ hcommξ hcommη
  have hS : (S₀ : commutantUpperSubalgebra (M := M) (a : A₁) (b : A₂)) ^ 2 =
      paramMatrixN1Sub a b c := Subtype.ext (by
    change (S₀.1 : BimoduleMatrix A₁ M PUnit A₂) ^ 2 = paramMatrixN1 (a : A₁) (b : A₂) c
    rw [hS_eq]; exact paramMatrixN1SqrtUnit_sq ha hb c hξ hη 0 0)
  let W : BimoduleMatrix A₁ M PUnit A₂ :=
    (S₀.1 : BimoduleMatrix A₁ M PUnit A₂) * paramMatrixN2 a b c *
      (S₀.1 : BimoduleMatrix A₁ M PUnit A₂)
  have hW11 : W.a11 = (a : A₁) ^ 2 := by
    dsimp only [W]; rw [hS_eq]
    simp only [paramMatrixN1SqrtUnit, Units.val_mul, unipotentUpperUnit, unipotentUpperMatrix,
      BimoduleMatrix.mul_a11, BimoduleMatrix.unitOfDiagUnits_val_a11, unitSmul, signCUnit,
      zpow_zero, one_smul, one_mul, mul_one, paramMatrixN2]
    have h4 : (uξ : A₁) * (a : A₁) * (uξ : A₁) = (uξ : A₁) ^ 2 * (uξ : A₁) ^ 2 := by
      rw [← hξ]; simp only [sq, mul_assoc]
    rw [h4, hξ, sq]
  have hW22 : W.a22 = (b : A₂) ^ 2 := by
    dsimp only [W]; rw [hS_eq]
    simp only [paramMatrixN1SqrtUnit, Units.val_mul, unipotentUpperUnit, unipotentUpperMatrix,
      BimoduleMatrix.mul_a22, BimoduleMatrix.unitOfDiagUnits_val_a22, unitSmul, signCUnit, iCUnit,
      zpow_zero, one_mul, mul_one, paramMatrixN2]
    have hiη_sq : (Complex.I • (uη : A₂)) * (Complex.I • (uη : A₂)) = -(b : A₂) := by
      rw [smul_mul_smul_comm, Complex.I_mul_I, neg_one_smul, ← sq, hη]
    calc (Complex.I • (uη : A₂)) * -(b : A₂) * (Complex.I • (uη : A₂)) =
          (Complex.I • (uη : A₂)) * ((Complex.I • (uη : A₂)) * (Complex.I • (uη : A₂))) *
            (Complex.I • (uη : A₂)) := by rw [hiη_sq]
      _ = ((Complex.I • (uη : A₂)) * (Complex.I • (uη : A₂))) *
            ((Complex.I • (uη : A₂)) * (Complex.I • (uη : A₂))) := by simp only [mul_assoc]
      _ = (b : A₂) ^ 2 := by rw [hiη_sq, neg_mul_neg, sq]
  let z₁₂ : M := regularSylvesterIntegral (a : A₁) (b : A₂) W.a12
  let Z := commutantUpperUnitOfUnits (M := M) a z₁₂ b (Commute.refl _) (Commute.refl _)
  have hZ : (Z : commutantUpperSubalgebra (M := M) (a : A₁) (b : A₂)) ^ 2 =
      (S₀ : commutantUpperSubalgebra (M := M) (a : A₁) (b : A₂)) * paramMatrixN2Sub a b c *
        (S₀ : commutantUpperSubalgebra (M := M) (a : A₁) (b : A₂)) :=
    Subtype.ext (by
      have h12 : (a : A₁) • z₁₂ + z₁₂ <• (b : A₂) = W.a12 :=
        regularSylvesterIntegral_spec ha hb W.a12
      ext <;> simp [Z, W, paramMatrixN2Sub, sq, hW11, hW22, h12])
  refine ⟨S₀⁻¹ * Z * S₀⁻¹, congrArg Subtype.val ((quadratic_matrix_eq_iff_sqrt hS
    ((S₀⁻¹ * Z * S₀⁻¹ : (commutantUpperSubalgebra (M := M) (a : A₁) (b : A₂))ˣ) :
      commutantUpperSubalgebra (M := M) (a : A₁) (b : A₂))).mpr ⟨Z, hZ, by simp⟩)⟩

private lemma units_quadratic_eq_iff_sqrt {R : Type*} [Ring R]
    {N₁ N₂ : R} {S : Rˣ} (hS : S ∈ unitBanachSqrtSet N₁) (Y : Rˣ) :
    (Y : R) * N₁ * (Y : R) = N₂ ↔
      ∃ Z ∈ unitBanachSqrtSet ((S : R) * N₂ * (S : R)), Y = S⁻¹ * Z * S⁻¹ := by
  have hS' : (S : R) ^ 2 = N₁ := hS
  constructor
  · intro hY
    refine ⟨S * Y * S, ?_, by simp [mul_assoc]⟩
    change (↑(S * Y * S) : R) ^ 2 = _
    rcases (quadratic_matrix_eq_iff_sqrt hS' (Y : R)).mp hY with ⟨Z₀, hZ₀, hY₀⟩
    have hZ₀_eq : (S : R) * (Y : R) * (S : R) = Z₀ := by
      calc (S : R) * (Y : R) * (S : R) =
          ((S : R) * (↑S⁻¹ : R)) * Z₀ * ((↑S⁻¹ : R) * (S : R)) := by
            rw [hY₀]; simp only [mul_assoc]
        _ = Z₀ := by simp
    simpa [hZ₀_eq] using hZ₀
  · rintro ⟨Z, hZ, rfl⟩
    exact (quadratic_matrix_eq_iff_sqrt hS' _).mpr ⟨Z, hZ, by simp⟩

omit [CompleteSpace A₁] [CompleteSpace A₂] [CompleteSpace M]
  [IsBoundedSMul A₁ M] [IsBoundedSMul A₂ᵐᵒᵖ M] in
/-- **Characterization (eq. (51)) in $\mathcal{M}_0^{-1}$**: Given $S \in \sqrt{N_1} \subseteq
\mathcal{M}_0^{-1}$ and $Y \in \mathcal{M}_0^{-1}$, $Y N_1 Y = N_2$ holds if and only if
$Y = S^{-1} Z S^{-1}$ for some $Z \in \sqrt{S N_2 S} \subseteq \mathcal{M}_0^{-1}$. -/
theorem commutantUpper_quadratic_eq_iff_sqrt {a : A₁ˣ} {b : A₂ˣ} (c : M)
    {S : (commutantUpperSubalgebra (M := M) (a : A₁) (b : A₂))ˣ}
    (hS : S ∈ unitBanachSqrtSet (paramMatrixN1Sub (M := M) a b c))
    (Y : (commutantUpperSubalgebra (M := M) (a : A₁) (b : A₂))ˣ) :
    (Y.1 : BimoduleMatrix A₁ M PUnit A₂) * paramMatrixN1 (a : A₁) (b : A₂) c *
        (Y.1 : BimoduleMatrix A₁ M PUnit A₂) = paramMatrixN2 a b c ↔
      ∃ Z ∈ unitBanachSqrtSet
          ((S : commutantUpperSubalgebra (M := M) (a : A₁) (b : A₂)) *
            paramMatrixN2Sub (M := M) a b c *
            (S : commutantUpperSubalgebra (M := M) (a : A₁) (b : A₂))),
        Y = S⁻¹ * Z * S⁻¹ := by
  have hiff := units_quadratic_eq_iff_sqrt (N₂ := paramMatrixN2Sub (M := M) a b c) hS Y
  refine Iff.trans ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩ hiff

omit [CompleteSpace A₁] [CompleteSpace A₂] [CompleteSpace M]
  [IsBoundedSMul A₁ M] [IsScalarTower ℂ A₁ M]
  [IsBoundedSMul A₂ᵐᵒᵖ M] [IsScalarTower ℂ A₂ᵐᵒᵖ M] in
/-- **Characterization (eq. (51)) in $\mathcal{M}^\times$**: Given
$S \in \sqrt{N_1} \subseteq \mathcal{M}^\times$ and $Y \in \mathcal{M}^\times$,
$Y N_1 Y = N_2$ holds if and only if $Y = S^{-1} Z S^{-1}$ for some
$Z \in \sqrt{S N_2 S} \subseteq \mathcal{M}^\times$. -/
theorem paramMatrix_quadratic_eq_iff_sqrt {a : A₁ˣ} {b : A₂ˣ} (c : M)
    {S : (BimoduleMatrix A₁ M PUnit A₂)ˣ}
    (hS : S ∈ unitBanachSqrtSet (paramMatrixN1 (a : A₁) (b : A₂) c))
    (Y : (BimoduleMatrix A₁ M PUnit A₂)ˣ) :
    (Y : BimoduleMatrix A₁ M PUnit A₂) * paramMatrixN1 (a : A₁) (b : A₂) c *
        (Y : BimoduleMatrix A₁ M PUnit A₂) = paramMatrixN2 a b c ↔
      ∃ Z ∈ unitBanachSqrtSet
          ((↑S : BimoduleMatrix A₁ M PUnit A₂) * paramMatrixN2 a b c *
            (↑S : BimoduleMatrix A₁ M PUnit A₂)),
        Y = S⁻¹ * Z * S⁻¹ :=
  units_quadratic_eq_iff_sqrt (S := S) hS Y

omit [CompleteSpace A₁] [CompleteSpace A₂] [CompleteSpace M]
  [IsBoundedSMul A₁ M] [IsScalarTower ℂ A₁ M]
  [IsBoundedSMul A₂ᵐᵒᵖ M] [IsScalarTower ℂ A₂ᵐᵒᵖ M]
  [SMulCommClass A₁ A₂ᵐᵒᵖ M] in
private lemma unipotentUpperMatrix_quad_iff (a : A₁ˣ) (b : A₂ˣ) (c q : M) :
    unipotentUpperMatrix q * paramMatrixN1 (a : A₁) (b : A₂) c * unipotentUpperMatrix q =
      paramMatrixN2 a b c ↔
    q <• (b : A₂) - (a : A₁) • q = regularCompanion a b c := by
  have ha11 :
      (unipotentUpperMatrix q * paramMatrixN1 (a : A₁) (b : A₂) c *
        unipotentUpperMatrix q).a11 = (paramMatrixN2 a b c).a11 := by
    simp [unipotentUpperMatrix, paramMatrixN1, paramMatrixN2]
  have ha22 :
      (unipotentUpperMatrix q * paramMatrixN1 (a : A₁) (b : A₂) c *
        unipotentUpperMatrix q).a22 = (paramMatrixN2 a b c).a22 := by
    simp [unipotentUpperMatrix, paramMatrixN1, paramMatrixN2]
  have ha12 :
      (unipotentUpperMatrix q * paramMatrixN1 (a : A₁) (b : A₂) c *
        unipotentUpperMatrix q).a12 =
      -regularSylvesterIntegral (a : A₁) (b : A₂) c -
        (q <• (b : A₂) - (a : A₁) • q) := by
    simp only [unipotentUpperMatrix, paramMatrixN1, BimoduleMatrix.mul_a11,
      BimoduleMatrix.mul_a12, one_mul, one_smul,
      MulOpposite.op_one, MulOpposite.op_neg, neg_smul]
    abel_nf
  constructor
  · intro hmat
    have h12 := congrArg BimoduleMatrix.a12 hmat
    rw [ha12] at h12
    dsimp only [paramMatrixN2] at h12
    have h12' :
        -(regularSylvesterIntegral (a : A₁) (b : A₂) c + (q <• (b : A₂) - (a : A₁) • q)) =
          -(regularSylvesterIntegral (a : A₁) (b : A₂) c + regularCompanion a b c) := by
      simpa [sub_eq_add_neg, add_assoc, add_left_comm] using h12
    exact add_left_cancel (neg_inj.mp h12')
  · intro hq
    ext
    · exact ha11
    · rw [ha12, hq]
      dsimp only [paramMatrixN2]
      abel
    · exact ha22

private lemma openSector_pi_div_four_subset_pi_div_three :
    openSector (Real.pi / 4) ⊆ openSector (Real.pi / 3) := by
  intro z hz
  rw [mem_openSector_iff] at hz ⊢
  have hpi : Real.pi / 4 < Real.pi / 3 := by linarith [Real.pi_pos]
  exact ⟨hz.1, by linarith [hz.2.1], lt_trans hz.2.2 hpi⟩

/-- **Theorem 4.2 (Solvability and particular solution: $u$ and $v$ version)**:
Let $a \in A_1^\times$, $b \in A_2^\times$ satisfy
$\sigma_{\mathbb{C}}(a) \cup \sigma_{\mathbb{C}}(b) \subset \Lambda_{\pi/4}$ (generalizing the
paper's intersecting-spectrum regime $\sigma_{\mathbb{C}}(a) \cap \sigma_{\mathbb{C}}(b) \neq
\emptyset$), and let $c \in M$. Then the following are equivalent:
- (a) The Sylvester equation $a x - x b = c$ has a solution $x \in M$.
- (b) There exist $u, v \in M$ solving all four equations (52)–(55) (equivalently any two).
- (c) There exist $u, v \in M$ solving at least one of the equations (52)–(55) whose
  difference $q = v - u$ solves the quadratic matrix equation
  $Y_q N_1 Y_q = N_2$ (eq. (56)). -/
theorem sylvester_solvable_uv_tfae {a : A₁ˣ} {b : A₂ˣ}
    (ha : spectrum ℂ (a : A₁) ⊆ openSector (Real.pi / 4))
    (hb : spectrum ℂ (b : A₂) ⊆ openSector (Real.pi / 4)) (c : M) :
    List.TFAE [
      ∃ x : M, (a : A₁) • x - x <• (b : A₂) = c,
      ∃ u v : M,
        sylvesterParamRel1 a b c u v ∧ sylvesterParamRel2 a b c u v ∧
        sylvesterParamRel3 a b c u v ∧ sylvesterParamRel4 a b u v,
      ∃ u v : M,
        (sylvesterParamRel1 a b c u v ∨ sylvesterParamRel2 a b c u v ∨
          sylvesterParamRel3 a b c u v ∨ sylvesterParamRel4 a b u v) ∧
        unipotentUpperMatrix (v - u) * paramMatrixN1 (a : A₁) (b : A₂) c *
          unipotentUpperMatrix (v - u) = paramMatrixN2 a b c
    ] := by
  have ha_rhp := ha.trans openSector_pi_div_four_subset_openRightHalfPlane
  have hb_rhp := hb.trans openSector_pi_div_four_subset_openRightHalfPlane
  tfae_have 1 ↔ 2 := by
    rw [sylvester_solvable_iff_exists_uv_system ha_rhp hb_rhp c]
    constructor
    · rintro ⟨u, v, h1, h4⟩
      have h4' : sylvesterParamRel4 a b u v := by
        simpa [sylvesterParamRel4, smul_comm ((a : A₁) ^ 2) (MulOpposite.op (b : A₂)) v] using h4
      exact ⟨u, v, sylvesterParam_all_of_two ha_rhp hb_rhp
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h4'⟩))))⟩
    · rintro ⟨u, v, h1, _, _, h4⟩
      refine ⟨u, v, h1, ?_⟩
      simpa [sylvesterParamRel4, smul_comm ((a : A₁) ^ 2) (MulOpposite.op (b : A₂)) v] using h4
  tfae_have 2 → 3 := by
    rintro ⟨u, v, h1, h2, _, _⟩
    refine ⟨u, v, Or.inl h1, (unipotentUpperMatrix_quad_iff a b c (v - u)).mpr ?_⟩
    have hd : (a : A₁) • (v - u) - (v - u) <• (b : A₂) =
        ((a : A₁) • v + u <• (b : A₂)) - ((a : A₁) • u + v <• (b : A₂)) := by
      rw [smul_sub, smul_sub]; abel
    rw [h1, h2] at hd
    have hsub : (a : A₁) • (v - u) - (v - u) <• (b : A₂) = -regularCompanion a b c := by
      rw [hd]; abel
    calc (v - u) <• (b : A₂) - (a : A₁) • (v - u) =
        -(((a : A₁) • (v - u) - (v - u) <• (b : A₂))) := by abel
      _ = regularCompanion a b c := by rw [hsub, neg_neg]
  tfae_have 3 → 2 := by
    rintro ⟨u, v, hor, hmat⟩
    have hq := (unipotentUpperMatrix_quad_iff a b c (v - u)).mp hmat
    set q : M := v - u
    have hv_eq : v = u + q := (add_sub_cancel u v).symm
    have hu_eq : u = v - q := (sub_sub_self v u).symm
    rcases hor with h1 | h2 | h3 | h4
    · have h2 : sylvesterParamRel2 a b c u v := by
        unfold sylvesterParamRel2
        calc (a : A₁) • u + v <• (b : A₂) =
            ((a : A₁) • v + u <• (b : A₂)) + (q <• (b : A₂) - (a : A₁) • q) := by
              rw [hv_eq, hu_eq, smul_sub, smul_add]; abel_nf
          _ = regularSylvesterIntegral (a : A₁) (b : A₂) c + regularCompanion a b c := by
              rw [h1, hq]
      exact ⟨u, v, sylvesterParam_all_of_two ha_rhp hb_rhp (Or.inl ⟨h1, h2⟩)⟩
    · have h1 : sylvesterParamRel1 a b c u v := by
        unfold sylvesterParamRel1
        calc (a : A₁) • v + u <• (b : A₂) =
            ((a : A₁) • u + v <• (b : A₂)) - (q <• (b : A₂) - (a : A₁) • q) := by
              rw [hv_eq, hu_eq, smul_sub, smul_add]; abel_nf
          _ = regularSylvesterIntegral (a : A₁) (b : A₂) c := by
              rw [h2, hq, add_sub_cancel_right]
      exact ⟨u, v, sylvesterParam_all_of_two ha_rhp hb_rhp (Or.inl ⟨h1, h2⟩)⟩
    · set barc : M := regularSylvesterIntegral (a : A₁) (b : A₂) c
      have hbarc : (a : A₁) • barc + barc <• (b : A₂) = c :=
        regularSylvesterIntegral_spec ha_rhp hb_rhp c
      have h2v : (2 : ℂ) • v = (↑a⁻¹ : A₁) • (c <• (↑b⁻¹ : A₂)) + q := by
        rw [two_smul, ← h3, hv_eq]; abel
      have hv_syl : (a : A₁) • v - v <• (b : A₂) = -((↑a⁻¹ : A₁) • (barc <• (b : A₂))) := by
        have h2diff : (2 : ℂ) • ((a : A₁) • v - v <• (b : A₂)) =
            (2 : ℂ) • (-((↑a⁻¹ : A₁) • (barc <• (b : A₂)))) := by
          calc (2 : ℂ) • ((a : A₁) • v - v <• (b : A₂)) =
                (a : A₁) • ((2 : ℂ) • v) - ((2 : ℂ) • v) <• (b : A₂) := by
                  rw [smul_sub, smul_comm (a : A₁) (2 : ℂ) v,
                    smul_comm (MulOpposite.op (b : A₂)) (2 : ℂ) v]
            _ = (a : A₁) • ((↑a⁻¹ : A₁) • (c <• (↑b⁻¹ : A₂)) + q) -
                  ((↑a⁻¹ : A₁) • (c <• (↑b⁻¹ : A₂)) + q) <• (b : A₂) := by rw [h2v]
            _ = c <• (↑b⁻¹ : A₂) - (↑a⁻¹ : A₁) • c - (q <• (b : A₂) - (a : A₁) • q) := by
                  rw [smul_add, smul_add, ← mul_smul, Units.mul_inv, one_smul,
                    (smul_comm (↑a⁻¹ : A₁) (MulOpposite.op (b : A₂)) (c <• (↑b⁻¹ : A₂))).symm,
                    ← mul_smul (MulOpposite.op (b : A₂)) (MulOpposite.op (↑b⁻¹ : A₂)) c,
                    ← MulOpposite.op_mul, Units.inv_mul, MulOpposite.op_one, one_smul]; abel
            _ = (((a : A₁) • barc + barc <• (b : A₂)) <• (↑b⁻¹ : A₂) -
                  (↑a⁻¹ : A₁) • ((a : A₁) • barc + barc <• (b : A₂))) -
                  regularCompanion a b c := by rw [hbarc, hq]
            _ = (2 : ℂ) • (-((↑a⁻¹ : A₁) • (barc <• (b : A₂)))) := by
                  dsimp only [regularCompanion]
                  simp only [smul_add, smul_comm (↑a⁻¹ : A₁) (MulOpposite.op (b : A₂)),
                    ← mul_smul, ← MulOpposite.op_mul, Units.inv_mul, Units.mul_inv,
                    MulOpposite.op_one, one_smul, two_smul]; abel
        exact (smul_right_injective M (by norm_num : (2 : ℂ) ≠ 0)) h2diff
      have h_all :
          (sylvesterParamRel3 a b c u v ∧
            (a : A₁) • v - v <• (b : A₂) =
              -((↑a⁻¹ : A₁) • (regularSylvesterIntegral (a : A₁) (b : A₂) c <• (b : A₂)))) ↔
          (sylvesterParamRel1 a b c u v ∧ sylvesterParamRel2 a b c u v ∧
            sylvesterParamRel3 a b c u v ∧ sylvesterParamRel4 a b u v) :=
        (uvsyl_repaired_tfae ha_rhp hb_rhp c u v).out 3 1
      exact ⟨u, v, h_all.mp ⟨h3, hv_syl⟩⟩
    · have hq0 := (sylvesterParamRel4_iff_quad_zero ha_rhp hb_rhp u v).mp h4
      have hu_quad : (a : A₁) ^ 2 • u + u <• (b : A₂) ^ 2 = -((a : A₁) ^ 2 • q) := by
        have h1 : (a : A₁) ^ 2 • u + (a : A₁) ^ 2 • q + u <• (b : A₂) ^ 2 = 0 := by
          simpa [hv_eq, smul_add] using hq0
        rw [add_right_comm] at h1; exact eq_neg_of_add_eq_zero_left h1
      have hq_sq : q <• (b : A₂) ^ 2 - (a : A₁) ^ 2 • q =
          (↑a⁻¹ : A₁) • (c <• (b : A₂)) + ((a : A₁) • c) <• (↑b⁻¹ : A₂) := by
        have hr_syl := sylvester_regularCompanion_eq ha_rhp hb_rhp c
        rw [← hq] at hr_syl
        have hexp : (a : A₁) • (q <• (b : A₂) - (a : A₁) • q) +
            (q <• (b : A₂) - (a : A₁) • q) <• (b : A₂) = q <• (b : A₂) ^ 2 - (a : A₁) ^ 2 • q := by
          simp only [smul_sub, ← mul_smul, ← sq, smul_comm (a : A₁) (MulOpposite.op (b : A₂))]; abel
        exact hexp.symm.trans hr_syl
      have hsum_sq : (a : A₁) ^ 2 • (u + v) + (u + v) <• (b : A₂) ^ 2 =
          (a : A₁) ^ 2 • ((↑a⁻¹ : A₁) • (c <• (↑b⁻¹ : A₂))) +
            ((↑a⁻¹ : A₁) • (c <• (↑b⁻¹ : A₂))) <• (b : A₂) ^ 2 := by
        have hl : (a : A₁) ^ 2 • (u + v) + (u + v) <• (b : A₂) ^ 2 =
            q <• (b : A₂) ^ 2 - (a : A₁) ^ 2 • q := by
          calc (a : A₁) ^ 2 • (u + v) + (u + v) <• (b : A₂) ^ 2 =
                (2 : ℂ) • ((a : A₁) ^ 2 • u + u <• (b : A₂) ^ 2) +
                  ((a : A₁) ^ 2 • q + q <• (b : A₂) ^ 2) := by
                  rw [hv_eq, ← add_assoc, ← two_smul ℂ u, smul_add, smul_add,
                    smul_comm ((a : A₁) ^ 2) (2 : ℂ) u,
                    smul_comm (MulOpposite.op ((b : A₂) ^ 2)) (2 : ℂ) u,
                    smul_add (2 : ℂ) ((a : A₁) ^ 2 • u) (u <• (b : A₂) ^ 2)]; abel
            _ = q <• (b : A₂) ^ 2 - (a : A₁) ^ 2 • q := by rw [hu_quad, two_smul]; abel
        have hr : (a : A₁) ^ 2 • ((↑a⁻¹ : A₁) • (c <• (↑b⁻¹ : A₂))) +
            ((↑a⁻¹ : A₁) • (c <• (↑b⁻¹ : A₂))) <• (b : A₂) ^ 2 =
            ((a : A₁) • c) <• (↑b⁻¹ : A₂) + (↑a⁻¹ : A₁) • (c <• (b : A₂)) := by
          rw [sq, mul_smul (a : A₁) (a : A₁) ((↑a⁻¹ : A₁) • (c <• (↑b⁻¹ : A₂))),
            ← mul_smul (a : A₁) (↑a⁻¹ : A₁) (c <• (↑b⁻¹ : A₂)), Units.mul_inv, one_smul,
            smul_comm (a : A₁) (MulOpposite.op (↑b⁻¹ : A₂)) c, sq, MulOpposite.op_mul,
            mul_smul (MulOpposite.op (b : A₂)) (MulOpposite.op (b : A₂)),
            (smul_comm (↑a⁻¹ : A₁) (MulOpposite.op (b : A₂)) (c <• (↑b⁻¹ : A₂))).symm,
            ← mul_smul (MulOpposite.op (b : A₂)) (MulOpposite.op (↑b⁻¹ : A₂)) c,
            ← MulOpposite.op_mul, Units.inv_mul, MulOpposite.op_one, one_smul,
            smul_comm (↑a⁻¹ : A₁) (MulOpposite.op (b : A₂)) c]
        rw [hl, hq_sq, hr, add_comm]
      have ha_sq_rhp := spectrum_sq_subset_openRightHalfPlane_of_sector_pi_div_four ha
      have hb_sq_rhp := spectrum_sq_subset_openRightHalfPlane_of_sector_pi_div_four hb
      have h3 : sylvesterParamRel3 a b c u v := by
        unfold sylvesterParamRel3
        calc u + v = regularSylvesterIntegral ((a : A₁) ^ 2) ((b : A₂) ^ 2)
              ((a : A₁) ^ 2 • (u + v) + (u + v) <• (b : A₂) ^ 2) :=
              regularSylvester_unique ha_sq_rhp hb_sq_rhp rfl
          _ = regularSylvesterIntegral ((a : A₁) ^ 2) ((b : A₂) ^ 2)
                ((a : A₁) ^ 2 • ((↑a⁻¹ : A₁) • (c <• (↑b⁻¹ : A₂))) +
                  ((↑a⁻¹ : A₁) • (c <• (↑b⁻¹ : A₂))) <• (b : A₂) ^ 2) := by rw [hsum_sq]
          _ = (↑a⁻¹ : A₁) • (c <• (↑b⁻¹ : A₂)) :=
              (regularSylvester_unique ha_sq_rhp hb_sq_rhp rfl).symm
      exact ⟨u, v, sylvesterParam_all_of_two ha_rhp hb_rhp
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, h3⟩))))⟩
  tfae_finish

/-- **Explicit particular solution from a unipotent solution $Y_q$ to $Y N_1 Y = N_2$**
(Theorem 4.2, eq. (57)): if $Y_q = \begin{bmatrix} 1 & q \\ 0 & 1 \end{bmatrix}$
satisfies $Y_q N_1 Y_q = N_2$, then setting $u = \frac{1}{2}(a^{-1} c b^{-1} - q)$ and
$v = \frac{1}{2}(a^{-1} c b^{-1} + q)$ yields $x_u = x_v$ solving $a x - x b = c$. -/
theorem particular_solution_of_unipotent_quad_eq {a : A₁ˣ} {b : A₂ˣ}
    (ha : spectrum ℂ (a : A₁) ⊆ openSector (Real.pi / 4))
    (hb : spectrum ℂ (b : A₂) ⊆ openSector (Real.pi / 4)) {c q : M}
    (hq : unipotentUpperMatrix q * paramMatrixN1 (a : A₁) (b : A₂) c *
      unipotentUpperMatrix q = paramMatrixN2 a b c) :
    let u : M := (2⁻¹ : ℂ) • ((↑a⁻¹ : A₁) • (c <• (↑b⁻¹ : A₂)) - q)
    let v : M := (2⁻¹ : ℂ) • ((↑a⁻¹ : A₁) • (c <• (↑b⁻¹ : A₂)) + q)
    (-(((a : A₁) ^ 2 • v) <• (↑b⁻¹ : A₂) + (a : A₁) • v) =
      ((↑a⁻¹ : A₁) • (u <• (b : A₂) ^ 2)) + u <• (b : A₂)) ∧
    ((a : A₁) • (((↑a⁻¹ : A₁) • (u <• (b : A₂) ^ 2)) + u <• (b : A₂)) -
      (((↑a⁻¹ : A₁) • (u <• (b : A₂) ^ 2)) + u <• (b : A₂)) <• (b : A₂) = c) := by
  have ha_rhp := ha.trans openSector_pi_div_four_subset_openRightHalfPlane
  have hb_rhp := hb.trans openSector_pi_div_four_subset_openRightHalfPlane
  intro u v
  have hdiff : v - u = q := by
    dsimp only [u, v]; rw [← smul_sub]
    have h2q : ((↑a⁻¹ : A₁) • (c <• (↑b⁻¹ : A₂)) + q) -
        ((↑a⁻¹ : A₁) • (c <• (↑b⁻¹ : A₂)) - q) = (2 : ℂ) • q := by rw [two_smul]; abel
    rw [h2q, smul_smul]; norm_num
  have h3 : sylvesterParamRel3 a b c u v := by
    unfold sylvesterParamRel3; dsimp only [u, v]; rw [← smul_add]
    have h2sum : ((↑a⁻¹ : A₁) • (c <• (↑b⁻¹ : A₂)) - q) +
        ((↑a⁻¹ : A₁) • (c <• (↑b⁻¹ : A₂)) + q) =
        (2 : ℂ) • ((↑a⁻¹ : A₁) • (c <• (↑b⁻¹ : A₂))) := by rw [two_smul]; abel
    rw [h2sum, smul_smul]; norm_num
  have hmat' : unipotentUpperMatrix (v - u) * paramMatrixN1 (a : A₁) (b : A₂) c *
      unipotentUpperMatrix (v - u) = paramMatrixN2 a b c := by simpa [hdiff] using hq
  have hq_rel := (unipotentUpperMatrix_quad_iff a b c (v - u)).mp hmat'
  have hv_eq : v = u + (v - u) := (add_sub_cancel u v).symm
  have hu_eq : u = v - (v - u) := (sub_sub_self v u).symm
  have hsum_uv : ((a : A₁) • v + u <• (b : A₂)) + ((a : A₁) • u + v <• (b : A₂)) =
      (2 : ℂ) • regularSylvesterIntegral (a : A₁) (b : A₂) c + regularCompanion a b c := by
    calc ((a : A₁) • v + u <• (b : A₂)) + ((a : A₁) • u + v <• (b : A₂)) =
          (a : A₁) • (u + v) + (u + v) <• (b : A₂) := by rw [smul_add, smul_add]; abel
      _ = (a : A₁) • ((↑a⁻¹ : A₁) • (c <• (↑b⁻¹ : A₂))) +
            ((↑a⁻¹ : A₁) • (c <• (↑b⁻¹ : A₂))) <• (b : A₂) := by rw [h3]
      _ = _ := (two_smul_barc_add_regularCompanion_eq ha_rhp hb_rhp c).symm
  have hdiff_uv : ((a : A₁) • v + u <• (b : A₂)) - ((a : A₁) • u + v <• (b : A₂)) =
      -regularCompanion a b c := by
    have hd : ((a : A₁) • v + u <• (b : A₂)) - ((a : A₁) • u + v <• (b : A₂)) =
        -((v - u) <• (b : A₂) - (a : A₁) • (v - u)) := by
      rw [hv_eq, hu_eq, smul_sub, smul_add]; abel_nf
    rw [hd, hq_rel]
  have h1 : sylvesterParamRel1 a b c u v := by
    unfold sylvesterParamRel1
    have h2rel1 : (2 : ℂ) • ((a : A₁) • v + u <• (b : A₂)) =
        (2 : ℂ) • regularSylvesterIntegral (a : A₁) (b : A₂) c := by
      calc (2 : ℂ) • ((a : A₁) • v + u <• (b : A₂)) =
            (((a : A₁) • v + u <• (b : A₂)) + ((a : A₁) • u + v <• (b : A₂))) +
              (((a : A₁) • v + u <• (b : A₂)) - ((a : A₁) • u + v <• (b : A₂))) := by
              rw [two_smul]; abel
        _ = (2 : ℂ) • regularSylvesterIntegral (a : A₁) (b : A₂) c := by
              rw [hsum_uv, hdiff_uv]; abel
    exact (smul_right_injective M (by norm_num : (2 : ℂ) ≠ 0)) h2rel1
  have hall := sylvesterParam_all_of_two ha_rhp hb_rhp (Or.inr (Or.inr (Or.inl ⟨h1, h3⟩)))
  have h4' : (a : A₁) ^ 3 • v + ((a : A₁) ^ 2 • v) <• (b : A₂) +
      u <• (b : A₂) ^ 3 + ((a : A₁) • u) <• (b : A₂) ^ 2 = 0 := by
    simpa [sylvesterParamRel4, smul_comm ((a : A₁) ^ 2) (MulOpposite.op (b : A₂)) v]
      using hall.2.2.2
  have hsol := particular_solution_uv_eq_and_solves ha_rhp hb_rhp hall.1 h4'
  refine ⟨hsol.1, ?_⟩
  rw [hsol.1] at hsol
  exact hsol.2

end QuadraticMatrixAndUpMv

end Papers.arxiv_2605_13419
