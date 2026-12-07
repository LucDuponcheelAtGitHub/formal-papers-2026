module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zak Sattar, "Geometric desingularisation of
the sharp-to-smooth travelling wave transition", arXiv:2608.23489 (v2),
https://arxiv.org/abs/2608.23489. Original paper copyright (c) 2026 Zak Sattar, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Dynamics.CenterManifoldReduction.Localization
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2608_23489.ChartLinearization

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Local $C^1$ Center Manifold at $Q_3^+$, Lemma 10, and Proposition 12 Reduction

Local $C^1$ center manifold graph $r_3(u_3, \varepsilon_3)$ at $Q_3^+$ solving the quasilinear
invariance PDE of chart $K_3$, its $\varepsilon_3 = 0$ power-series expansion (Lemma 10), and
its reduction on invariant level surfaces $r_3^{1+n}\varepsilon_3 = \varepsilon$ (Proposition 12)
from Zak Sattar, *Geometric desingularisation of the sharp-to-smooth travelling wave transition*
(`arXiv:2608.23489v2`, Sections 2.4–2.5).

## Main declarations

- `Papers.arxiv_2608_23489.IsLocalC1CenterManifoldQ3Plus`
- `Papers.arxiv_2608_23489.exists_local_c1_centerManifold_equilQ3Plus`
- `Papers.arxiv_2608_23489.centerManifoldQ3Plus_eps_zero_isBigO` (Lemma 10)
- `Papers.arxiv_2608_23489.exists_centerManifoldQ3Plus_invariantLevelSet_isBigO` (Proposition 12)

## Source correspondence

- Sections 2.4–2.5 (Lemma 10, line 435; Proposition 12, line 481):
  `IsLocalC1CenterManifoldQ3Plus`, `exists_local_c1_centerManifold_equilQ3Plus`,
  `centerManifoldQ3Plus_eps_zero_isBigO`, `exists_centerManifoldQ3Plus_invariantLevelSet_isBigO`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_23489

open Asymptotics Filter Set
open scoped Topology

private lemma one_add_natCast_pos_cm (n : ℕ) : (0 : ℝ) < 1 + (n : ℝ) := by positivity

/-! ### 4. Local $C^1$ Center Manifold at $Q_3^+$, Lemma 10, and Proposition 12 Reduction -/

/-- A local $C^1$ center manifold graph $r_3 = r_3(u_3, \varepsilon_3)$ at $Q_3^+$ on an open
neighborhood $U \subseteq \mathbb{R}^2$ of $(0, 0)$, tangent to $E^c(Q_3^+)$ and solving the
quasilinear invariance PDE of `chartK3Field n` on $U$. -/
def IsLocalC1CenterManifoldQ3Plus (n : ℕ) (U : Set (ℝ × ℝ)) (r₃ : ℝ × ℝ → ℝ) : Prop :=
  IsOpen U ∧ (0, 0) ∈ U ∧ ContDiff ℝ 1 r₃ ∧
    r₃ (0, 0) = 1 / (1 + (n : ℝ)) ^ (1 / (2 * (n : ℝ))) ∧
    fderiv ℝ r₃ (0, 0) (1, 0) = (if n = 1 then -1 else 0) ∧
    fderiv ℝ r₃ (0, 0) (0, 1) = 0 ∧
    ∀ p ∈ U,
      fderiv ℝ r₃ p
        ((chartK3Field n (p.1, r₃ p, p.2)).1,
         (chartK3Field n (p.1, r₃ p, p.2)).2.2) =
        (chartK3Field n (p.1, r₃ p, p.2)).2.1

/-- Definitional unfolding of `IsLocalC1CenterManifoldQ3Plus`. -/
theorem isLocalC1CenterManifoldQ3Plus_def (n : ℕ) (U : Set (ℝ × ℝ)) (r₃ : ℝ × ℝ → ℝ) :
    IsLocalC1CenterManifoldQ3Plus n U r₃ ↔
      IsOpen U ∧ (0, 0) ∈ U ∧ ContDiff ℝ 1 r₃ ∧
        r₃ (0, 0) = 1 / (1 + (n : ℝ)) ^ (1 / (2 * (n : ℝ))) ∧
        fderiv ℝ r₃ (0, 0) (1, 0) = (if n = 1 then -1 else 0) ∧
        fderiv ℝ r₃ (0, 0) (0, 1) = 0 ∧
        ∀ p ∈ U,
          fderiv ℝ r₃ p
            ((chartK3Field n (p.1, r₃ p, p.2)).1,
             (chartK3Field n (p.1, r₃ p, p.2)).2.2) =
            (chartK3Field n (p.1, r₃ p, p.2)).2.1 := Iff.rfl

@[simp, grind =] theorem isLocalC1CenterManifoldQ3Plus_iff {n : ℕ} {U : Set (ℝ × ℝ)}
    {r₃ : ℝ × ℝ → ℝ} :
    IsLocalC1CenterManifoldQ3Plus n U r₃ ↔
      IsOpen U ∧ (0, 0) ∈ U ∧ ContDiff ℝ 1 r₃ ∧
        r₃ (0, 0) = 1 / (1 + (n : ℝ)) ^ (1 / (2 * (n : ℝ))) ∧
        fderiv ℝ r₃ (0, 0) (1, 0) = (if n = 1 then -1 else 0) ∧
        fderiv ℝ r₃ (0, 0) (0, 1) = 0 ∧
        ∀ p ∈ U,
          fderiv ℝ r₃ p
            ((chartK3Field n (p.1, r₃ p, p.2)).1,
             (chartK3Field n (p.1, r₃ p, p.2)).2.2) =
            (chartK3Field n (p.1, r₃ p, p.2)).2.1 := Iff.rfl

private noncomputable def r3Star (n : ℕ) : ℝ :=
  1 / (1 + (n : ℝ)) ^ (1 / (2 * (n : ℝ)))

private lemma r3Star_pos (n : ℕ) : 0 < r3Star n :=
  one_div_pos.mpr (Real.rpow_pos_of_pos (one_add_natCast_pos_cm n) _)

private noncomputable def pairToE2 : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ WithLp.toLp 2 ![p.1, p.2]
      map_add' := fun p q ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c p ↦ by ext i; fin_cases i <;> simp }

private noncomputable def e2ToPair : EuclideanSpace ℝ (Fin 2) →L[ℝ] (ℝ × ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ (x 0, x 1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

@[simp] private lemma pairToE2_apply_zero (p : ℝ × ℝ) : pairToE2 p 0 = p.1 := rfl

@[simp] private lemma pairToE2_apply_one (p : ℝ × ℝ) : pairToE2 p 1 = p.2 := rfl

@[simp] private lemma e2ToPair_pairToE2 (p : ℝ × ℝ) : e2ToPair (pairToE2 p) = p := rfl

@[simp] private lemma pairToE2_e2ToPair (x : EuclideanSpace ℝ (Fin 2)) :
    pairToE2 (e2ToPair x) = x := by
  ext i; fin_cases i <;> rfl

/-- Existence of a local $C^1$ center manifold graph $r_3 = r_3(u_3, \varepsilon_3)$ at $Q_3^+$
for every $n \ge 1$, obtained from `Dynamics.exists_local_c1_centerManifold`. -/
theorem exists_local_c1_centerManifold_equilQ3Plus {n : ℕ} (hn : 1 ≤ n) :
    ∃ (U : Set (ℝ × ℝ)) (r₃ : ℝ × ℝ → ℝ), IsLocalC1CenterManifoldQ3Plus n U r₃ := by
  let c₁ : ℝ := if n = 1 then 1 else 0
  let lift : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ × ℝ × ℝ :=
    fun z ↦ (z.1 0, r3Star n - c₁ * z.1 0 + z.2, z.1 1)
  have hlift_0 : lift 0 = equilQ3Plus n := by
    ext <;> simp [lift, r3Star]
  let coord0 : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)
  let coord1 : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)
  let coord2 : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
  let liftLin : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
    coord0.prod (((-c₁) • coord0 + coord2).prod coord1)
  have hlift_cd : ContDiff ℝ 1 lift :=
    coord0.contDiff.prodMk
      (((contDiff_const.sub (contDiff_const.mul coord0.contDiff)).add coord2.contDiff).prodMk
        coord1.contDiff)
  have hlift_fderiv : HasFDerivAt lift liftLin 0 := by
    refine (coord0.hasFDerivAt.prodMk
      ((((hasFDerivAt_const (r3Star n) 0).sub (coord0.hasFDerivAt.const_mul c₁)).add
        coord2.hasFDerivAt).prodMk coord1.hasFDerivAt)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    ext <;> simp [liftLin, sub_eq_add_neg]
  have hK3_cd : ContDiff ℝ 1 (chartK3Field n) := by
    have hu : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ q.1) := contDiff_fst
    have hr : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ q.2.1) := contDiff_fst.comp contDiff_snd
    have he : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ q.2.2) := contDiff_snd.comp contDiff_snd
    have hF : ContDiff ℝ 1 (chartK3AuxF n) := by
      rw [show chartK3AuxF n = fun q : ℝ × ℝ × ℝ ↦
        minWaveSpeed n - q.2.1 ^ n + minWaveSpeed n * q.2.1 * q.2.2 -
          q.2.1 ^ (1 + n) * q.2.2 - q.1 ^ n * (1 - q.2.1 ^ n * q.1 ^ n) from rfl]
      exact ((((contDiff_const.sub (hr.pow n)).add
        ((contDiff_const.mul hr).mul he)).sub ((hr.pow (1 + n)).mul he)).sub
        ((hu.pow n).mul (contDiff_const.sub ((hr.pow n).mul (hu.pow n)))))
    rw [show chartK3Field n = fun q : ℝ × ℝ × ℝ ↦
      (q.1 * (q.2.1 ^ n - minWaveSpeed n - (1 / (n : ℝ)) * chartK3AuxF n q),
        (q.2.1 / (n : ℝ)) * chartK3AuxF n q,
        -((1 + (n : ℝ)) / (n : ℝ)) * q.2.2 * chartK3AuxF n q) from rfl]
    exact (hu.mul (((hr.pow n).sub contDiff_const).sub (contDiff_const.mul hF))).prodMk
      (((hr.div_const (n : ℝ)).mul hF).prodMk ((contDiff_const.mul he).mul hF))
  let fc : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ pairToE2 ((chartK3Field n (lift z)).1, (chartK3Field n (lift z)).2.2)
  let fh : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
    fun z ↦ (chartK3Field n (lift z)).2.1 + c₁ * (chartK3Field n (lift z)).1 +
      minWaveSpeed n * z.2
  have hfc_diff : ContDiffOn ℝ 1 fc univ :=
    (pairToE2.contDiff.comp (((contDiff_fst.comp (hK3_cd.comp hlift_cd))).prodMk
      (contDiff_snd.comp (contDiff_snd.comp (hK3_cd.comp hlift_cd))))).contDiffOn
  have hfh_diff : ContDiffOn ℝ 1 fh univ :=
    ((((contDiff_fst.comp (contDiff_snd.comp (hK3_cd.comp hlift_cd))).add
      (contDiff_const.mul (contDiff_fst.comp (hK3_cd.comp hlift_cd)))).add
      (contDiff_const.mul contDiff_snd))).contDiffOn
  have hK3_eq0 : chartK3Field n (lift 0) = 0 := by rw [hlift_0, chartK3Field_equilQ3Plus hn]
  have hfc0 : fc 0 = 0 := by
    simp only [fc, hK3_eq0, Prod.fst_zero, Prod.snd_zero]
    ext i; fin_cases i <;> simp [pairToE2]
  have hfh0 : fh 0 = 0 := by dsimp only [fh]; rw [hK3_eq0]; simp
  have hcomp_deriv : HasFDerivAt (fun z ↦ chartK3Field n (lift z))
      ((jacobianK3Q3Plus n).comp liftLin) 0 := by
    have h1 := hasFDerivAt_chartK3Field_equilQ3Plus hn
    rw [← hlift_0] at h1
    exact h1.comp 0 hlift_fderiv
  have hfc' : HasFDerivAt (𝕜 := ℝ) fc 0 0 := by
    have h1 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp 0 hcomp_deriv
    have h2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp 0 hcomp_deriv
    have hfc_eq : fc = fun z ↦
        (chartK3Field n (lift z)).1 • pairToE2 (1, 0) +
          (chartK3Field n (lift z)).2.2 • pairToE2 (0, 1) := by
      funext z; ext i; fin_cases i <;> simp [fc, pairToE2]
    rw [hfc_eq]
    refine ((h1.smul_const (pairToE2 (1, 0))).add
      (h2.smul_const (pairToE2 (0, 1)))).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [jacobianK3Q3Plus_apply]
  have hfh' : HasFDerivAt (𝕜 := ℝ) fh 0 0 := by
    have h1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp 0 hcomp_deriv
    have h2 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp 0 hcomp_deriv
    have h3 := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).hasFDerivAt (x := 0)
    refine ((h1.add (h2.const_mul c₁)).add (h3.const_mul (minWaveSpeed n))).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hc1_eq : (if n = 1 then 1 / √2 else 0) = c₁ * minWaveSpeed n := by
      rcases eq_or_lt_of_le hn with rfl | hgt
      · simp [c₁]; norm_num
      · simp [c₁, Nat.ne_of_gt hgt]
    have hlift1 : (liftLin v).1 = v.1 0 := rfl
    have hlift2 : (liftLin v).2.1 = -c₁ * v.1 0 + v.2 := by
      simp only [liftLin, ContinuousLinearMap.prod_apply, add_apply, smul_apply, smul_eq_mul]
      rfl
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', jacobianK3Q3Plus_apply,
      smul_eq_mul, zero_apply]
    rw [hc1_eq, hlift1, hlift2, minWaveSpeed_def]
    ring
  let Ac : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := 0
  let Ah : ℝ →L[ℝ] ℝ := (-minWaveSpeed n) • ContinuousLinearMap.id ℝ ℝ
  let Ps : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  obtain ⟨_, _, _, h, U_ec, _, _, _, _, hh_cd, hh0, hh', hU_ec_open, h0_ec, hdef⟩ :=
    Dynamics.exists_local_c1_centerManifold Ac Ah Ps (Commute.one_right _)
      one_pos one_pos le_rfl (minWaveSpeed_pos n)
      (fun t ↦ by simp [Ac])
      (fun t _ w ↦ by
        have hid : t • Ah = algebraMap ℝ (ℝ →L[ℝ] ℝ) (-minWaveSpeed n * t) := by
          refine ContinuousLinearMap.ext fun x ↦ ?_
          simp [Ah, Algebra.algebraMap_eq_smul_one]; ring
        rw [ContinuousLinearMap.id_apply, hid, ← NormedSpace.algebraMap_exp_comm,
          ← Real.exp_eq_exp_ℝ, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
          norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]; simp)
      (fun t _ w ↦ by
        have hw0 : w - Ps w = 0 := by simp [Ps]
        rw [hw0, map_zero, norm_zero]; positivity)
      isOpen_univ (mem_univ 0) hfc_diff hfh_diff hfc0 hfh0 hfc' hfh'
  let U : Set (ℝ × ℝ) := pairToE2 ⁻¹' U_ec
  let r₃ : ℝ × ℝ → ℝ := fun p ↦ r3Star n - c₁ * p.1 + h (pairToE2 p)
  have hU_open : IsOpen U := hU_ec_open.preimage pairToE2.continuous
  have h0_mem : (0, 0) ∈ U := by
    change pairToE2 (0, 0) ∈ U_ec
    have hp0 : pairToE2 (0, 0) = 0 := by ext i; fin_cases i <;> simp [pairToE2]
    rwa [hp0]
  have hr₃_cd : ContDiff ℝ 1 r₃ :=
    (contDiff_const.sub (contDiff_const.mul contDiff_fst)).add (hh_cd.comp pairToE2.contDiff)
  have hr₃_0 : r₃ (0, 0) = 1 / (1 + (n : ℝ)) ^ (1 / (2 * (n : ℝ))) := by
    have hp0 : pairToE2 (0, 0) = 0 := by ext i; fin_cases i <;> simp [pairToE2]
    simp [r₃, hp0, hh0, r3Star]
  have hr₃_fd :=
    (((((hasFDerivAt_const (r3Star n) (0, 0)).sub
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul c₁)).add
      ((by
        have hp0 : pairToE2 (0, 0) = 0 := by ext i; fin_cases i <;> simp [pairToE2]
        exact (hp0 ▸ hh').comp (0, 0) pairToE2.hasFDerivAt))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).fderiv)
  change fderiv ℝ r₃ (0, 0) = _ at hr₃_fd
  refine ⟨U, r₃, hU_open, h0_mem, hr₃_cd, hr₃_0, ?_, ?_, ?_⟩
  · rw [hr₃_fd]; simp [c₁]; split_ifs <;> norm_num
  · rw [hr₃_fd]; simp
  · intro p hp
    have hlift_eq : lift (pairToE2 p, h (pairToE2 p)) = (p.1, r₃ p, p.2) := by
      ext <;> simp [lift, r₃]
    have hinv := (hdef (pairToE2 p) hp).2
    simp only [Dynamics.invarianceDefect_apply, Ac, Ah, zero_apply, zero_add,
      smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, fc, fh, hlift_eq] at hinv
    have hh_deriv_p : HasFDerivAt (fun q ↦ h (pairToE2 q))
        ((fderiv ℝ h (pairToE2 p)).comp pairToE2) p :=
      ((hh_cd.differentiable one_ne_zero (pairToE2 p)).hasFDerivAt).comp p pairToE2.hasFDerivAt
    have hr₃_deriv_p : HasFDerivAt r₃
        ((-c₁) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (fderiv ℝ h (pairToE2 p)).comp pairToE2) p := by
      refine (((hasFDerivAt_const (r3Star n) p).sub
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul c₁)).add hh_deriv_p).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v ↦ ?_; simp [sub_eq_add_neg]
    rw [hr₃_deriv_p.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.comp_apply, smul_eq_mul]
    linarith

private lemma isBigO_real_sub_id_of_hasDerivAt {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0) :
    (fun u ↦ f u - f 0) =O[𝓝 0] id := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨|f'| + 1, ?_⟩
  have hsl : ∀ᶠ u in 𝓝[≠] (0 : ℝ), |slope f 0 u - f'| < 1 :=
    (hasDerivAt_iff_tendsto_slope.mp hf).eventually (Metric.ball_mem_nhds f' zero_lt_one)
  rw [eventually_nhdsWithin_iff] at hsl
  filter_upwards [hsl] with u hu
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq]
  rcases eq_or_ne u 0 with rfl | hne
  · simp
  · have hlt := hu hne
    rw [slope_def_field, sub_zero] at hlt
    have hbd : |f u - f 0| / |u| ≤ |f'| + 1 := by
      rw [← abs_div]
      linarith [abs_sub_abs_le_abs_sub ((f u - f 0) / u) f']
    exact (div_le_iff₀ (abs_pos.mpr hne)).mp hbd

private lemma isBigO_real_one_of_tendsto {f : ℝ → ℝ} {c : ℝ} {l : Filter ℝ}
    (hf : Tendsto f l (𝓝 c)) : f =O[l] (1 : ℝ → ℝ) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨|c| + 1, ?_⟩
  filter_upwards [hf.eventually (Metric.ball_mem_nhds c zero_lt_one)] with u hu
  rw [Real.dist_eq] at hu
  simp only [Real.norm_eq_abs, Pi.one_apply, abs_one, mul_one]
  linarith [abs_sub_abs_le_abs_sub (f u) c]

private lemma isBigO_real_add {f₁ f₂ g : ℝ → ℝ} {l : Filter ℝ}
    (h₁ : f₁ =O[l] g) (h₂ : f₂ =O[l] g) : (fun u ↦ f₁ u + f₂ u) =O[l] g := by
  rw [Asymptotics.isBigO_iff] at h₁ h₂ ⊢
  obtain ⟨C₁, hC₁⟩ := h₁; obtain ⟨C₂, hC₂⟩ := h₂
  refine ⟨C₁ + C₂, ?_⟩
  filter_upwards [hC₁, hC₂] with u hu₁ hu₂
  simp only [Real.norm_eq_abs] at hu₁ hu₂ ⊢
  calc |f₁ u + f₂ u| ≤ |f₁ u| + |f₂ u| := abs_add_le _ _
    _ ≤ C₁ * |g u| + C₂ * |g u| := add_le_add hu₁ hu₂
    _ = (C₁ + C₂) * |g u| := by ring

private lemma isBigO_real_sub {f₁ f₂ g : ℝ → ℝ} {l : Filter ℝ}
    (h₁ : f₁ =O[l] g) (h₂ : f₂ =O[l] g) : (fun u ↦ f₁ u - f₂ u) =O[l] g := by
  rw [Asymptotics.isBigO_iff] at h₁ h₂ ⊢
  obtain ⟨C₁, hC₁⟩ := h₁; obtain ⟨C₂, hC₂⟩ := h₂
  refine ⟨C₁ + C₂, ?_⟩
  filter_upwards [hC₁, hC₂] with u hu₁ hu₂
  simp only [Real.norm_eq_abs] at hu₁ hu₂ ⊢
  calc |f₁ u - f₂ u| ≤ |f₁ u| + |f₂ u| := abs_sub _ _
    _ ≤ C₁ * |g u| + C₂ * |g u| := add_le_add hu₁ hu₂
    _ = (C₁ + C₂) * |g u| := by ring

private lemma isBigO_real_const_mul {c : ℝ} {f g : ℝ → ℝ} {l : Filter ℝ}
    (h : f =O[l] g) : (fun u ↦ c * f u) =O[l] g := by
  rw [Asymptotics.isBigO_iff] at h ⊢
  obtain ⟨C, hC⟩ := h
  refine ⟨|c| * max C 0, ?_⟩
  filter_upwards [hC] with u hu
  simp only [Real.norm_eq_abs] at hu ⊢
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left
    (hu.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (abs_nonneg _)))
    (abs_nonneg c)).trans_eq (by ring)

private lemma isBigO_real_mul {f₁ f₂ g₁ g₂ : ℝ → ℝ} {l : Filter ℝ}
    (h₁ : f₁ =O[l] g₁) (h₂ : f₂ =O[l] g₂) :
    (fun u ↦ f₁ u * f₂ u) =O[l] (fun u ↦ g₁ u * g₂ u) := by
  rw [Asymptotics.isBigO_iff] at h₁ h₂ ⊢
  obtain ⟨C₁, hC₁⟩ := h₁; obtain ⟨C₂, hC₂⟩ := h₂
  refine ⟨max C₁ 0 * max C₂ 0, ?_⟩
  filter_upwards [hC₁, hC₂] with u hu₁ hu₂
  simp only [Real.norm_eq_abs] at hu₁ hu₂ ⊢
  have hb₁ : |f₁ u| ≤ max C₁ 0 * |g₁ u| :=
    hu₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  have hb₂ : |f₂ u| ≤ max C₂ 0 * |g₂ u| :=
    hu₂.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  rw [abs_mul, abs_mul]
  exact (mul_le_mul hb₁ hb₂ (abs_nonneg _)
    (mul_nonneg (le_max_right _ _) (abs_nonneg _))).trans_eq (by ring)

private lemma isBigO_real_pow_one {f : ℝ → ℝ} {l : Filter ℝ} (k : ℕ)
    (h : f =O[l] (1 : ℝ → ℝ)) : (fun u ↦ f u ^ k) =O[l] (1 : ℝ → ℝ) := by
  rw [Asymptotics.isBigO_iff] at h ⊢
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0 ^ k, ?_⟩
  filter_upwards [hC] with u hu
  simp only [Real.norm_eq_abs, Pi.one_apply, abs_one, mul_one] at hu ⊢
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hu.trans (le_max_left _ _)) k

private lemma levelSet_curve_isBigO {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε)
    {U : Set (ℝ × ℝ)} {r₃ : ℝ × ℝ → ℝ} (hcm : IsLocalC1CenterManifoldQ3Plus n U r₃)
    {V : Set ℝ} (hV_open : IsOpen V) (h0V : (0 : ℝ) ∈ V) {ε₃_of : ℝ → ℝ}
    (hε₃_cd : ContDiffOn ℝ 1 ε₃_of V)
    (hε₃_0 : ε₃_of 0 = ε / (r3Star n) ^ (1 + n))
    (hR0 : r₃ (0, ε₃_of 0) = r3Star n)
    (hlevel : ∀ u ∈ V, (u, ε₃_of u) ∈ U ∧ r₃ (u, ε₃_of u) ^ (1 + n) * ε₃_of u = ε)
    (hpart_e0 : fderiv ℝ r₃ (0, ε₃_of 0) (0, 1) = 0) :
    (fun u₃ : ℝ ↦
      r₃ (u₃, ε₃_of u₃) - 1 / (1 + (n : ℝ)) ^ (1 / (2 * (n : ℝ))) +
        ((1 + (n : ℝ)) ^ (((n : ℝ) - 1) / (2 * (n : ℝ))) /
          ((n : ℝ) * (1 + √(1 + (n : ℝ)) * ε))) * u₃ ^ n)
      =O[𝓝[>] 0] (fun u₃ : ℝ ↦ u₃ ^ (1 + n)) ∧
    (fun u₃ : ℝ ↦
      (chartK3Field n (u₃, r₃ (u₃, ε₃_of u₃), ε₃_of u₃)).1 +
        (1 / (1 + √(1 + (n : ℝ)) * ε)) * u₃ ^ (1 + n))
      =O[𝓝[>] 0] (fun u₃ : ℝ ↦ u₃ ^ (2 + n)) := by
  obtain ⟨_, _, hr₃_cd, _, _, _, hpde⟩ := hcm
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1n_pos : (0 : ℝ) < 1 + (n : ℝ) := one_add_natCast_pos_cm n
  have hr0_pos : 0 < r3Star n := r3Star_pos n
  have hr0_pow_n : (r3Star n) ^ n = minWaveSpeed n := equilK3Plus_r3_pow hn
  have hr0_pow_1n : (r3Star n) ^ (1 + n) = r3Star n * minWaveSpeed n := by
    rw [pow_add, pow_one, hr0_pow_n]
  have hR_cd : ContDiffOn ℝ 1 (fun u ↦ r₃ (u, ε₃_of u)) V :=
    hr₃_cd.comp_contDiffOn (contDiffOn_id.prodMk hε₃_cd)
  have hRe0_prod : r3Star n * ε₃_of 0 = √(1 + (n : ℝ)) * ε := by
    rw [hε₃_0, hr0_pow_1n, mul_div_assoc', mul_div_mul_left _ _ hr0_pos.ne',
      div_eq_iff (minWaveSpeed_ne_zero n)]
    calc
      ε = (√(1 + (n : ℝ)) * minWaveSpeed n) * ε := by rw [sqrt_mul_minWaveSpeed n, one_mul]
      _ = √(1 + (n : ℝ)) * ε * minWaveSpeed n := by ring
  have hden_eps_pos : 0 < 1 + √(1 + (n : ℝ)) * ε := by positivity
  let R : ℝ → ℝ := fun u ↦ r₃ (u, ε₃_of u)
  let partU : ℝ → ℝ := fun u ↦ fderiv ℝ r₃ (u, ε₃_of u) (1, 0)
  let partE : ℝ → ℝ := fun u ↦ fderiv ℝ r₃ (u, ε₃_of u) (0, 1)
  have hV_nhds : V ∈ 𝓝 (0 : ℝ) := hV_open.mem_nhds h0V
  have hR_cont : ContinuousAt R 0 := hR_cd.continuousOn.continuousAt hV_nhds
  have hε₃_cont : ContinuousAt ε₃_of 0 := hε₃_cd.continuousOn.continuousAt hV_nhds
  have hR'_cont : ContinuousAt (deriv R) 0 :=
    (hR_cd.deriv_of_isOpen hV_open (by decide : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn.continuousAt
      hV_nhds
  have hε'_cont : ContinuousAt (deriv ε₃_of) 0 :=
    (hε₃_cd.deriv_of_isOpen hV_open
      (by decide : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn.continuousAt hV_nhds
  have hpartE_cont : ContinuousAt partE 0 := by
    have hfcont : Continuous (fderiv ℝ r₃) := hr₃_cd.continuous_fderiv one_ne_zero
    exact ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous.continuousAt.comp
      (hfcont.continuousAt.comp (continuousAt_id.prodMk hε₃_cont)))
  have hcancel_lim : Tendsto (fun u ↦ R u + (1 + (n : ℝ)) * ε₃_of u * partE u) (𝓝 0)
      (𝓝 (r3Star n)) := by
    have h1 := hR_cont.tendsto.add
      (((tendsto_const_nhds (x := 1 + (n : ℝ))).mul hε₃_cont.tendsto).mul hpartE_cont.tendsto)
    simpa [R, partE, hR0, hpart_e0] using h1
  let D : ℝ → ℝ := fun u ↦
    R u * (1 + R u * ε₃_of u) + u * deriv R u * (1 + (n : ℝ) + R u * ε₃_of u)
  let N : ℝ → ℝ := fun u ↦ (R u + u * deriv R u) * (1 - R u ^ n * u ^ n)
  let S : ℝ → ℝ := fun u ↦ ∑ k ∈ Finset.range n, R u ^ k * (r3Star n) ^ (n - 1 - k)
  have hRe_lim : Tendsto (fun u ↦ R u * ε₃_of u) (𝓝 0) (𝓝 (√(1 + (n : ℝ)) * ε)) := by
    simpa [R, hR0, hRe0_prod] using hR_cont.tendsto.mul hε₃_cont.tendsto
  have hD_lim : Tendsto D (𝓝 0) (𝓝 (r3Star n * (1 + √(1 + (n : ℝ)) * ε))) := by
    have huR' : Tendsto (fun u ↦ u * deriv R u) (𝓝 0) (𝓝 0) := by
      simpa using tendsto_id.mul hR'_cont.tendsto
    have h1 := hR_cont.tendsto.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hRe_lim)
    have h2 := huR'.mul ((tendsto_const_nhds (x := 1 + (n : ℝ))).add hRe_lim)
    simpa [D, R, hR0] using h1.add h2
  have hN_lim : Tendsto N (𝓝 0) (𝓝 (r3Star n)) := by
    have huR' : Tendsto (fun u ↦ u * deriv R u) (𝓝 0) (𝓝 0) := by
      simpa using tendsto_id.mul hR'_cont.tendsto
    have hpow0 : Tendsto (fun u : ℝ ↦ (1 : ℝ) - R u ^ n * u ^ n) (𝓝 0) (𝓝 1) := by
      have hun : Tendsto (fun u : ℝ ↦ u ^ n) (𝓝 0) (𝓝 0) := by
        simpa [zero_pow (by omega : n ≠ 0)] using (continuous_pow n).tendsto (0 : ℝ)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ((hR_cont.tendsto.pow n).mul hun)
    simpa [N, R, hR0] using (hR_cont.tendsto.add huR').mul hpow0
  have hS_cont : ContinuousAt S 0 := by
    have hs : ContinuousAt (fun u ↦ ∑ k ∈ Finset.range n, R u ^ k * (r3Star n) ^ (n - 1 - k))
        0 := by fun_prop
    exact hs
  have hS0 : S 0 = (n : ℝ) * (r3Star n) ^ (n - 1) := by
    simp only [S, R, hR0]
    have hterm : ∀ k ∈ Finset.range n,
        (r3Star n) ^ k * (r3Star n) ^ (n - 1 - k) = (r3Star n) ^ (n - 1) := fun k hk ↦ by
      rw [← pow_add, Nat.add_sub_of_le (by have := Finset.mem_range.mp hk; omega)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hS0_pos : 0 < S 0 := by rw [hS0]; positivity
  have hD0 : D 0 = r3Star n * (1 + √(1 + (n : ℝ)) * ε) := by
    simp [D, R, hR0, hRe0_prod]
  have hD0_pos : 0 < D 0 := by rw [hD0]; positivity
  have hR_deriv : HasDerivAt R (deriv R 0) 0 :=
    (((hR_cd.differentiableOn one_ne_zero) 0 h0V).differentiableAt hV_nhds).hasDerivAt
  have hε_deriv : HasDerivAt ε₃_of (deriv ε₃_of 0) 0 :=
    (((hε₃_cd.differentiableOn one_ne_zero) 0 h0V).differentiableAt hV_nhds).hasDerivAt
  have hR_O : (fun u ↦ R u - r3Star n) =O[𝓝 0] id := by
    simpa [R, hR0] using isBigO_real_sub_id_of_hasDerivAt hR_deriv
  have hε_O : (fun u ↦ ε₃_of u - ε₃_of 0) =O[𝓝 0] id :=
    isBigO_real_sub_id_of_hasDerivAt hε_deriv
  have hR_O1 : R =O[𝓝 0] (1 : ℝ → ℝ) := isBigO_real_one_of_tendsto hR_cont.tendsto
  have hε_O1 : ε₃_of =O[𝓝 0] (1 : ℝ → ℝ) := isBigO_real_one_of_tendsto hε₃_cont.tendsto
  have hR'_O1 : deriv R =O[𝓝 0] (1 : ℝ → ℝ) := isBigO_real_one_of_tendsto hR'_cont.tendsto
  have hRe_O : (fun u ↦ R u * ε₃_of u - √(1 + (n : ℝ)) * ε) =O[𝓝 0] id := by
    have h1 : (fun u ↦ (R u - r3Star n) * ε₃_of u) =O[𝓝 0] id :=
      (isBigO_real_mul hR_O hε_O1).congr_right fun _ ↦ mul_one _
    have h2 : (fun u ↦ r3Star n * (ε₃_of u - ε₃_of 0)) =O[𝓝 0] id :=
      isBigO_real_const_mul hε_O
    have heq : (fun u ↦ R u * ε₃_of u - √(1 + (n : ℝ)) * ε) =
        fun u ↦ (R u - r3Star n) * ε₃_of u + r3Star n * (ε₃_of u - ε₃_of 0) := by
      ext u; rw [← hRe0_prod]; ring
    rw [heq]; exact isBigO_real_add h1 h2
  have hD_O : (fun u ↦ D u - D 0) =O[𝓝 0] id := by
    have hRe_O1 : (fun u ↦ 1 + R u * ε₃_of u) =O[𝓝 0] (1 : ℝ → ℝ) :=
      isBigO_real_one_of_tendsto ((tendsto_const_nhds (x := (1 : ℝ))).add hRe_lim)
    have h1 : (fun u ↦ (R u - r3Star n) * (1 + R u * ε₃_of u)) =O[𝓝 0] id :=
      (isBigO_real_mul hR_O hRe_O1).congr_right fun _ ↦ mul_one _
    have h2 : (fun u ↦ r3Star n * (R u * ε₃_of u - √(1 + (n : ℝ)) * ε)) =O[𝓝 0] id :=
      isBigO_real_const_mul hRe_O
    have h3 : (fun u ↦ u * (deriv R u * (1 + (n : ℝ) + R u * ε₃_of u))) =O[𝓝 0] id := by
      have hbd : (fun u ↦ deriv R u * (1 + (n : ℝ) + R u * ε₃_of u)) =O[𝓝 0] (1 : ℝ → ℝ) :=
        isBigO_real_one_of_tendsto
          (hR'_cont.tendsto.mul ((tendsto_const_nhds (x := 1 + (n : ℝ))).add hRe_lim))
      exact (isBigO_real_mul (isBigO_refl id (𝓝 0)) hbd).congr_right fun _ ↦ mul_one _
    have heq : (fun u ↦ D u - D 0) = fun u ↦
        (R u - r3Star n) * (1 + R u * ε₃_of u) +
          r3Star n * (R u * ε₃_of u - √(1 + (n : ℝ)) * ε) +
          u * (deriv R u * (1 + (n : ℝ) + R u * ε₃_of u)) := by
      ext u; rw [hD0]; dsimp only [D]; ring
    rw [heq]; exact isBigO_real_add (isBigO_real_add h1 h2) h3
  have hN_O : (fun u ↦ N u - r3Star n) =O[𝓝 0] id := by
    have hu_O : (fun u ↦ u * deriv R u) =O[𝓝 0] id :=
      (isBigO_real_mul (isBigO_refl id (𝓝 0)) hR'_O1).congr_right fun _ ↦ mul_one _
    have hun_O : (fun u : ℝ ↦ u ^ n) =O[𝓝 0] id := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨1, ?_⟩
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with u hu
      rw [Metric.mem_ball, dist_zero_right] at hu
      rw [Real.norm_eq_abs, abs_pow, Real.norm_eq_abs, id_eq, one_mul]
      exact pow_le_of_le_one (abs_nonneg u) hu.le (by omega)
    have hprod_O : (fun u ↦ (R u + u * deriv R u) * R u ^ n * u ^ n) =O[𝓝 0] id := by
      have hbd : (fun u ↦ (R u + u * deriv R u) * R u ^ n) =O[𝓝 0] (1 : ℝ → ℝ) :=
        isBigO_real_one_of_tendsto
          ((hR_cont.tendsto.add (by simpa using tendsto_id.mul hR'_cont.tendsto)).mul
            (hR_cont.tendsto.pow n))
      exact ((isBigO_real_mul hbd hun_O).congr_left fun u ↦ by ring).congr_right
        fun _ ↦ one_mul _
    have heq : (fun u ↦ N u - r3Star n) = fun u ↦
        (R u - r3Star n) + u * deriv R u - (R u + u * deriv R u) * R u ^ n * u ^ n := by
      ext u; dsimp only [N]; ring
    rw [heq]; exact isBigO_real_sub (isBigO_real_add hR_O hu_O) hprod_O
  have hS_O : (fun u ↦ S u - S 0) =O[𝓝 0] id := by
    have hs_deriv : HasDerivAt S (deriv S 0) 0 := by
      have hdiff : DifferentiableAt ℝ S 0 := by
        refine DifferentiableAt.fun_sum fun k _ ↦ ?_
        exact ((hR_deriv.differentiableAt.pow k).mul_const _)
      exact hdiff.hasDerivAt
    exact isBigO_real_sub_id_of_hasDerivAt hs_deriv
  have h_ode_ev : ∀ᶠ u in 𝓝 0, D u * (R u ^ n - minWaveSpeed n) = -N u * u ^ n := by
    have hV_ev := Filter.inter_mem hV_nhds
      (Filter.inter_mem
        (hcancel_lim.eventually (lt_mem_nhds (by linarith : r3Star n / 2 < r3Star n)))
        (hR_cont.tendsto.eventually (lt_mem_nhds (by rw [show R 0 = r3Star n from hR0]; linarith :
          r3Star n / 2 < R 0))))
    filter_upwards [hV_ev] with u ⟨huV, hcancel_gt, hR_gt⟩
    have hR_pos : 0 < R u := by change r3Star n / 2 < R u at hR_gt; linarith
    have hcancel_ne : R u + (1 + (n : ℝ)) * ε₃_of u * partE u ≠ 0 := by
      change r3Star n / 2 < R u + (1 + (n : ℝ)) * ε₃_of u * partE u at hcancel_gt; linarith
    have hR_at : HasDerivAt R (deriv R u) u :=
      (((hR_cd.differentiableOn one_ne_zero) u huV).differentiableAt
        (hV_open.mem_nhds huV)).hasDerivAt
    have hε_at : HasDerivAt ε₃_of (deriv ε₃_of u) u :=
      (((hε₃_cd.differentiableOn one_ne_zero) u huV).differentiableAt
        (hV_open.mem_nhds huV)).hasDerivAt
    have hconst_at : HasDerivAt (fun s ↦ R s ^ (1 + n) * ε₃_of s) 0 u := by
      refine (hasDerivAt_const u ε).congr_of_eventuallyEq ?_
      filter_upwards [hV_open.mem_nhds huV] with s hs; exact (hlevel s hs).2
    have hdiff_0 := hconst_at.unique ((hR_at.fun_pow (1 + n)).mul hε_at)
    have hpow_1n_sub : ((1 + n : ℕ) : ℝ) * R u ^ (1 + n - 1) = (1 + (n : ℝ)) * R u ^ n := by
      rw [Nat.add_sub_cancel_left]; push_cast; ring
    have hpow_1n_split : R u ^ (1 + n) = R u ^ n * R u := by rw [add_comm, pow_succ]
    rw [hpow_1n_sub, hpow_1n_split] at hdiff_0
    have hε'_rel : R u * deriv ε₃_of u = -(1 + (n : ℝ)) * ε₃_of u * deriv R u := by
      have hmul0 : R u ^ n *
          ((1 + (n : ℝ)) * deriv R u * ε₃_of u + R u * deriv ε₃_of u) = 0 := by linarith
      linarith [(mul_eq_zero.mp hmul0).resolve_left (pow_ne_zero n hR_pos.ne')]
    have hr₃_at := ((hr₃_cd.differentiable one_ne_zero (u, ε₃_of u)).hasFDerivAt).comp u
      ((hasDerivAt_id u).prodMk hε_at).hasFDerivAt
    have hR_chain : deriv R u = partU u + partE u * deriv ε₃_of u := by
      have hd := hR_at.unique hr₃_at.hasDerivAt
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        one_smul] at hd
      have h_split : ((1 : ℝ), deriv ε₃_of u) = (1, 0) + deriv ε₃_of u • (0, 1) := by
        ext <;> simp
      rw [hd, h_split, map_add, map_smul, smul_eq_mul]
      dsimp only [partU, partE]; ring
    have hR'_eq : (R u + (1 + (n : ℝ)) * ε₃_of u * partE u) * deriv R u = R u * partU u := by
      calc
        (R u + (1 + (n : ℝ)) * ε₃_of u * partE u) * deriv R u
            = R u * deriv R u - partE u * (-(1 + (n : ℝ)) * ε₃_of u * deriv R u) := by ring
        _ = R u * (partU u + partE u * deriv ε₃_of u) -
              partE u * (R u * deriv ε₃_of u) := by rw [← hε'_rel, ← hR_chain]
        _ = R u * partU u := by ring
    let V1 := (chartK3Field n (u, R u, ε₃_of u)).1
    let V2 := (chartK3Field n (u, R u, ε₃_of u)).2.1
    let V3 := (chartK3Field n (u, R u, ε₃_of u)).2.2
    have hpde_decomp : V1 * partU u + V3 * partE u = V2 := by
      have hp' : fderiv ℝ r₃ (u, ε₃_of u) (V1, V3) = V2 := hpde (u, ε₃_of u) (hlevel u huV).1
      have hV_split : (V1, V3) = V1 • (1, 0) + V3 • (0, 1) := by ext <;> simp
      rw [hV_split, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hp'; exact hp'
    have hV3_rel : R u * V3 = -(1 + (n : ℝ)) * ε₃_of u * V2 := by
      dsimp only [V2, V3, R]; simp only [chartK3Field_def]; field_simp [hnr]
    have h1d_ode : deriv R u * V1 = V2 := by
      apply mul_left_cancel₀ hcancel_ne
      calc
        (R u + (1 + (n : ℝ)) * ε₃_of u * partE u) * (deriv R u * V1)
            = (R u * partU u) * V1 := by rw [← mul_assoc, hR'_eq]
        _ = R u * (V1 * partU u + V3 * partE u) - partE u * (R u * V3) := by ring
        _ = (R u + (1 + (n : ℝ)) * ε₃_of u * partE u) * V2 := by
            rw [hpde_decomp, hV3_rel]; ring
    have hmul_n : (n : ℝ) * (deriv R u * V1 - V2) = 0 := by rw [h1d_ode, sub_self, mul_zero]
    dsimp only [V1, V2, D, N, R] at hmul_n ⊢
    simp only [chartK3Field_def, chartK3AuxF_def, pow_add, pow_one] at hmul_n
    field_simp [hnr] at hmul_n; linarith
  let α_ε : ℝ := 1 / (1 + √(1 + (n : ℝ)) * ε)
  have hD_ne : ∀ᶠ u in 𝓝 0, D u ≠ 0 := by
    have hlim' : Tendsto D (𝓝 0) (𝓝 (D 0)) := by rw [hD0]; exact hD_lim
    exact (hlim'.eventually (lt_mem_nhds (half_lt_self hD0_pos))).mono fun u h ↦
      (lt_trans (half_pos hD0_pos) h).ne'
  have hRn_exp : (fun u ↦ R u ^ n - minWaveSpeed n + α_ε * u ^ n) =O[𝓝 0] fun u ↦ u ^ (1 + n) := by
    have hnum_O : (fun u ↦ (1 + √(1 + (n : ℝ)) * ε) * (r3Star n - N u) + (D u - D 0)) =O[𝓝 0] id :=
      isBigO_real_add
        ((isBigO_real_const_mul (c := -(1 + √(1 + (n : ℝ)) * ε)) hN_O).congr_left
          fun u ↦ by ring)
        hD_O
    have hinv_O : (fun u ↦ ((1 + √(1 + (n : ℝ)) * ε) * D u)⁻¹) =O[𝓝 0] (1 : ℝ → ℝ) :=
      isBigO_real_one_of_tendsto
        (((tendsto_const_nhds (x := 1 + √(1 + (n : ℝ)) * ε)).mul hD_lim).inv₀
          (mul_ne_zero hden_eps_pos.ne' (by rw [← hD0]; exact hD0_pos.ne')))
    have hquo_O : (fun u ↦ (((1 + √(1 + (n : ℝ)) * ε) * (r3Star n - N u) + (D u - D 0)) /
        ((1 + √(1 + (n : ℝ)) * ε) * D u)) * u ^ n) =O[𝓝 0] fun u ↦ u ^ (1 + n) := by
      have h1 := isBigO_real_mul (isBigO_real_mul hnum_O hinv_O)
        (isBigO_refl (fun u : ℝ ↦ u ^ n) (𝓝 0))
      exact h1.congr' (Eventually.of_forall fun u ↦ by simp [div_eq_mul_inv])
        (Eventually.of_forall fun u ↦ by simp [add_comm 1 n, pow_succ'])
    refine hquo_O.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [h_ode_ev, hD_ne] with u h1 hDu
    dsimp only [α_ε]; rw [hD0]; field_simp [hden_eps_pos.ne', hDu]
    linear_combination -(1 + √(1 + (n : ℝ)) * ε) * h1
  have hS_ne : ∀ᶠ u in 𝓝 0, S u ≠ 0 :=
    (hS_cont.tendsto.eventually (lt_mem_nhds (half_lt_self hS0_pos))).mono
      fun u h ↦ (lt_trans (half_pos hS0_pos) h).ne'
  have hcoeff_eq : α_ε / S 0 =
      (1 + (n : ℝ)) ^ (((n : ℝ) - 1) / (2 * (n : ℝ))) /
        ((n : ℝ) * (1 + √(1 + (n : ℝ)) * ε)) := by
    rw [hS0]; dsimp only [α_ε, r3Star]
    have hpow_r3 : (1 / (1 + (n : ℝ)) ^ (1 / (2 * (n : ℝ)))) ^ (n - 1) =
        1 / (1 + (n : ℝ)) ^ (((n : ℝ) - 1) / (2 * (n : ℝ))) := by
      rw [one_div_pow, ← Real.rpow_natCast, ← Real.rpow_mul h1n_pos.le, Nat.cast_sub hn,
        Nat.cast_one]; ring_nf
    rw [hpow_r3]
    have hp1_ne : (1 + (n : ℝ)) ^ (((n : ℝ) - 1) / (2 * (n : ℝ))) ≠ 0 :=
      (Real.rpow_pos_of_pos h1n_pos _).ne'
    field_simp [hnr, hden_eps_pos.ne', hp1_ne]
  have hR_exp_nhds : (fun u ↦ R u - r3Star n + (α_ε / S 0) * u ^ n) =O[𝓝 0]
      fun u ↦ u ^ (1 + n) := by
    have h1 := isBigO_real_const_mul (c := S 0) hRn_exp
    have h2 : (fun u ↦ α_ε * (S u - S 0) * u ^ n) =O[𝓝 0] fun u ↦ u ^ (1 + n) := by
      have h := isBigO_real_mul (isBigO_real_const_mul (c := α_ε) hS_O)
        (isBigO_refl (fun u : ℝ ↦ u ^ n) (𝓝 0))
      exact h.congr' (Eventually.of_forall fun u ↦ by ring)
        (Eventually.of_forall fun u ↦ by simp [add_comm 1 n, pow_succ'])
    have hinv : (fun u ↦ (S 0 * S u)⁻¹) =O[𝓝 0] (1 : ℝ → ℝ) :=
      isBigO_real_one_of_tendsto
        (((tendsto_const_nhds (x := S 0)).mul hS_cont.tendsto).inv₀
          (mul_ne_zero hS0_pos.ne' hS0_pos.ne'))
    have hquo := isBigO_real_mul (isBigO_real_add h1 h2) hinv
    refine hquo.congr' ?_ (Eventually.of_forall fun u ↦ by simp)
    filter_upwards [hS_ne] with u hSu
    have hgeom : (R u - r3Star n) * S u = R u ^ n - minWaveSpeed n := by
      rw [← hr0_pow_n, mul_comm]; exact geom_sum₂_mul (R u) (r3Star n) n
    field_simp [hS0_pos.ne', hSu]; rw [← hgeom]; ring
  refine ⟨?_, ?_⟩
  · refine (hR_exp_nhds.mono nhdsWithin_le_nhds).congr_left fun u ↦ ?_
    rw [← hcoeff_eq]; rfl
  · let K_lin : ℝ := 1 + (n : ℝ) + √(1 + (n : ℝ)) * ε
    have hK_err : (fun u ↦ 1 + (n : ℝ) + R u * ε₃_of u - K_lin) =O[𝓝 0] id :=
      hRe_O.congr_left fun u ↦ by dsimp only [K_lin]; ring
    have hK_O1 : (fun u ↦ 1 + (n : ℝ) + R u * ε₃_of u) =O[𝓝 0] (1 : ℝ → ℝ) :=
      isBigO_real_one_of_tendsto ((tendsto_const_nhds (x := 1 + (n : ℝ))).add hRe_lim)
    have hαK : α_ε * K_lin - 1 = α_ε * (n : ℝ) := by
      dsimp only [α_ε, K_lin]; field_simp [hden_eps_pos.ne']; ring
    have hinner1 : (fun u ↦ (R u ^ n - minWaveSpeed n + α_ε * u ^ n) *
        (1 + (n : ℝ) + R u * ε₃_of u)) =O[𝓝 0] fun u ↦ u ^ (1 + n) :=
      (isBigO_real_mul hRn_exp hK_O1).congr_right fun _ ↦ mul_one _
    have hinner2 : (fun u ↦ α_ε * u ^ n * (1 + (n : ℝ) + R u * ε₃_of u - K_lin)) =O[𝓝 0]
        fun u ↦ u ^ (1 + n) := by
      have h := isBigO_real_mul
        (isBigO_real_const_mul (c := α_ε) (isBigO_refl (fun u : ℝ ↦ u ^ n) (𝓝 0))) hK_err
      exact h.congr_right fun u ↦ by simp only [id_eq]; rw [add_comm 1 n, pow_succ]
    have hu2n_O : (fun u : ℝ ↦ u ^ (2 * n)) =O[𝓝 0] fun u ↦ u ^ (1 + n) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨1, ?_⟩
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with u hu
      rw [Metric.mem_ball, dist_zero_right] at hu
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, one_mul]
      exact pow_le_pow_of_le_one (abs_nonneg u) hu.le (by omega)
    have hinner3 : (fun u ↦ R u ^ n * u ^ (2 * n)) =O[𝓝 0] fun u ↦ u ^ (1 + n) :=
      (isBigO_real_mul (isBigO_real_pow_one n hR_O1) hu2n_O).congr_right fun _ ↦ one_mul _
    have hfull := isBigO_real_mul
      (isBigO_real_const_mul (c := 1 / (n : ℝ)) (isBigO_refl id (𝓝 0)))
      (isBigO_real_sub (isBigO_real_sub hinner1 hinner2) hinner3)
    refine (hfull.mono nhdsWithin_le_nhds).congr' (Eventually.of_forall fun u ↦ ?_)
      (Eventually.of_forall fun u ↦ ?_)
    · simp only [id, chartK3Field_def, chartK3AuxF_def, pow_add, pow_one, R, α_ε]
      have h2n : u ^ (2 * n) = u ^ n * u ^ n := by rw [two_mul, pow_add]
      have h1n : u * u ^ n = u ^ (1 + n) := by rw [add_comm, pow_succ']
      rw [h2n]; field_simp [hnr, hden_eps_pos.ne']; linarith [hαK, h1n]
    · simp only [id_eq, show 2 + n = 1 + (1 + n) by omega, pow_add, pow_one]

/-- Along $\varepsilon_3 = 0$, any local $C^1$ center manifold graph $r_3(u_3, \varepsilon_3)$
at $Q_3^+$ satisfies
$$r_3(u_3, 0) = \frac{1}{(1+n)^{1/(2n)}} - \frac{(1+n)^{(n-1)/(2n)}}{n} u_3^n +
\mathcal{O}(u_3^{1+n}) \qquad (u_3 \to 0^+).$$ -/
theorem centerManifoldQ3Plus_eps_zero_isBigO {n : ℕ} (hn : 1 ≤ n)
    {U : Set (ℝ × ℝ)} {r₃ : ℝ × ℝ → ℝ} (hcm : IsLocalC1CenterManifoldQ3Plus n U r₃) :
    (fun u₃ : ℝ ↦
      r₃ (u₃, 0) - 1 / (1 + (n : ℝ)) ^ (1 / (2 * (n : ℝ))) +
        ((1 + (n : ℝ)) ^ (((n : ℝ) - 1) / (2 * (n : ℝ))) / (n : ℝ)) * u₃ ^ n)
      =O[𝓝[>] 0] (fun u₃ : ℝ ↦ u₃ ^ (1 + n)) := by
  let V : Set ℝ := {u | (u, 0) ∈ U}
  have hV_open : IsOpen V := hcm.1.preimage (continuous_id.prodMk continuous_const)
  have hres := (levelSet_curve_isBigO hn le_rfl hcm hV_open hcm.2.1 contDiffOn_const (by simp)
    (by simpa [r3Star] using hcm.2.2.2.1) (fun u hu ↦ ⟨hu, by simp⟩)
    (by simpa using hcm.2.2.2.2.2.1)).1
  simpa using hres

/-- Invariant-surface center-manifold reduction at $Q_3^+$: for every sufficiently small
$\varepsilon \ge 0$, intersecting a local $C^1$ center manifold $W^c(Q_3^+)$ with the invariant
surface $r_3^{1+n}\varepsilon_3 = \varepsilon$ yields a $C^1$ parametrization $\varepsilon_3(u_3)$
near $u_3 = 0$ along which
$$r_3 = \frac{1}{(1+n)^{1/(2n)}} - \frac{(1+n)^{(n-1)/(2n)}}{n(1 + \sqrt{1+n}\,\varepsilon)} u_3^n
+ \mathcal{O}(u_3^{1+n}), \qquad
\dot{u}_3 = -\frac{u_3^{1+n}}{1 + \sqrt{1+n}\,\varepsilon} + \mathcal{O}(u_3^{2+n}).$$ -/
theorem exists_centerManifoldQ3Plus_invariantLevelSet_isBigO {n : ℕ} (hn : 1 ≤ n)
    {U : Set (ℝ × ℝ)} {r₃ : ℝ × ℝ → ℝ} (hcm : IsLocalC1CenterManifoldQ3Plus n U r₃) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ico (0 : ℝ) ε₀,
      ∃ (V : Set ℝ) (ε₃_of : ℝ → ℝ),
        IsOpen V ∧ (0 : ℝ) ∈ V ∧ ContDiffOn ℝ 1 ε₃_of V ∧
        (∀ u₃ ∈ V, (u₃, ε₃_of u₃) ∈ U ∧
          r₃ (u₃, ε₃_of u₃) ^ (1 + n) * ε₃_of u₃ = ε) ∧
        (fun u₃ : ℝ ↦
          r₃ (u₃, ε₃_of u₃) - 1 / (1 + (n : ℝ)) ^ (1 / (2 * (n : ℝ))) +
            ((1 + (n : ℝ)) ^ (((n : ℝ) - 1) / (2 * (n : ℝ))) /
              ((n : ℝ) * (1 + √(1 + (n : ℝ)) * ε))) * u₃ ^ n)
          =O[𝓝[>] 0] (fun u₃ : ℝ ↦ u₃ ^ (1 + n)) ∧
        (fun u₃ : ℝ ↦
          (chartK3Field n (u₃, r₃ (u₃, ε₃_of u₃), ε₃_of u₃)).1 +
            (1 / (1 + √(1 + (n : ℝ)) * ε)) * u₃ ^ (1 + n))
          =O[𝓝[>] 0] (fun u₃ : ℝ ↦ u₃ ^ (2 + n)) := by
  have ⟨hU_open, h0U, hr₃_cd, hr₃_00, _, hpart_e0, hpde⟩ := hcm
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr0_pos : 0 < r3Star n := r3Star_pos n
  let g_e : ℝ → ℝ := fun e ↦ r₃ (0, e)
  have hg_e_cd : ContDiff ℝ 1 g_e := hr₃_cd.comp (contDiff_const.prodMk contDiff_id)
  have hg_e_0 : g_e 0 = r3Star n := hr₃_00
  have hg_e'_0 : deriv g_e 0 = 0 := by
    have hcomp := ((hr₃_cd.differentiable one_ne_zero (0, 0)).hasFDerivAt).comp (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))).hasFDerivAt
    have hd := hcomp.hasDerivAt.deriv
    simp only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hd
    exact hd.trans hpart_e0
  have hcond_cont : Continuous
      (fun e : ℝ ↦ r₃ (0, e) + (1 + (n : ℝ)) * e * deriv g_e e) :=
    hg_e_cd.continuous.add
      ((continuous_const.mul continuous_id).mul (hg_e_cd.continuous_deriv le_rfl))
  have hpos1_cont : Continuous (fun e : ℝ ↦ 1 + r₃ (0, e) * e) :=
    continuous_const.add (hg_e_cd.continuous.mul continuous_id)
  let condSet : Set ℝ :=
    {e | (0, e) ∈ U ∧ 0 < r₃ (0, e) ∧ 0 < 1 + r₃ (0, e) * e ∧
      0 < r₃ (0, e) + (1 + (n : ℝ)) * e * deriv g_e e}
  have hcond_open : IsOpen condSet :=
    (hU_open.preimage (continuous_const.prodMk continuous_id)).inter
      ((isOpen_lt continuous_const hg_e_cd.continuous).inter
        ((isOpen_lt continuous_const hpos1_cont).inter
          (isOpen_lt continuous_const hcond_cont)))
  have h0_cond : (0 : ℝ) ∈ condSet :=
    ⟨h0U, by change 0 < g_e 0; rw [hg_e_0]; exact hr0_pos, by simp,
      by simp [show r₃ (0, 0) = r3Star n from hg_e_0, hr0_pos]⟩
  obtain ⟨δ_e, hδ_e_pos, hδ_e_sub⟩ := Metric.mem_nhds_iff.mp (hcond_open.mem_nhds h0_cond)
  have hr₃_line : ∀ e ∈ Metric.ball (0 : ℝ) δ_e, r₃ (0, e) = r3Star n := by
    intro e he
    obtain ⟨heU, hr_pos, h1_pos, hfac_pos⟩ := hδ_e_sub he
    have hpde_e := hpde (0, e) heU
    have hV1_0 : (chartK3Field n (0, r₃ (0, e), e)).1 = 0 := by simp
    have hV2_e : (chartK3Field n (0, r₃ (0, e), e)).2.1 =
        (r₃ (0, e) / (n : ℝ)) * chartK3AuxF n (0, r₃ (0, e), e) := by simp
    have hV3_e : (chartK3Field n (0, r₃ (0, e), e)).2.2 =
        -((1 + (n : ℝ)) / (n : ℝ)) * e * chartK3AuxF n (0, r₃ (0, e), e) := by simp
    have hpair_eq : ((0 : ℝ), (chartK3Field n (0, r₃ (0, e), e)).2.2) =
        (chartK3Field n (0, r₃ (0, e), e)).2.2 • (0, 1) := by ext <;> simp
    have hder_e : fderiv ℝ r₃ (0, e) (0, 1) = deriv g_e e := by
      have hcomp := ((hr₃_cd.differentiable one_ne_zero (0, e)).hasFDerivAt).comp e
        ((hasDerivAt_const e (0 : ℝ)).prodMk (hasDerivAt_id e)).hasFDerivAt
      have hd := hcomp.hasDerivAt.deriv
      simp only [Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hd
      exact hd.symm
    rw [hV1_0, hpair_eq, map_smul, smul_eq_mul, hder_e, hV3_e, hV2_e] at hpde_e
    have hprod_0 : (r₃ (0, e) + (1 + (n : ℝ)) * e * deriv g_e e) *
        chartK3AuxF n (0, r₃ (0, e), e) = 0 := by
      have hmul_n : (n : ℝ) * ((-((1 + (n : ℝ)) / (n : ℝ)) * e *
          chartK3AuxF n (0, r₃ (0, e), e)) * deriv g_e e -
          (r₃ (0, e) / (n : ℝ)) * chartK3AuxF n (0, r₃ (0, e), e)) = 0 := by
        rw [hpde_e, sub_self, mul_zero]
      field_simp [hnr] at hmul_n
      linarith
    have hF_0 : chartK3AuxF n (0, r₃ (0, e), e) = 0 :=
      (mul_eq_zero.mp hprod_0).resolve_left hfac_pos.ne'
    have h0n : (0 : ℝ) ^ n = 0 := zero_pow (by omega)
    have hF_fact : chartK3AuxF n (0, r₃ (0, e), e) =
        (minWaveSpeed n - r₃ (0, e) ^ n) * (1 + r₃ (0, e) * e) := by
      simp only [chartK3AuxF_def, h0n, pow_add, pow_one]; ring
    rw [hF_fact] at hF_0
    have hpow_eq : r₃ (0, e) ^ n = (r3Star n) ^ n := by
      have hm := (mul_eq_zero.mp hF_0).resolve_right h1_pos.ne'
      dsimp only [r3Star]; rw [equilK3Plus_r3_pow hn]; linarith
    exact (pow_left_inj₀ hr_pos.le hr0_pos.le (by omega : n ≠ 0)).mp hpow_eq
  let ε₀ : ℝ := δ_e * (r3Star n) ^ (1 + n)
  refine ⟨ε₀, mul_pos hδ_e_pos (pow_pos hr0_pos _), fun ε hε ↦ ?_⟩
  let eStar : ℝ := ε / (r3Star n) ^ (1 + n)
  have heStar_nonneg : 0 ≤ eStar := div_nonneg hε.1 (pow_nonneg hr0_pos.le _)
  have heStar_lt : eStar < δ_e := by
    rw [div_lt_iff₀ (pow_pos hr0_pos _)]; exact hε.2
  have heStar_ball : eStar ∈ Metric.ball (0 : ℝ) δ_e := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg heStar_nonneg]; exact heStar_lt
  have hpart_e_star : fderiv ℝ r₃ (0, eStar) (0, 1) = 0 := by
    have hev : g_e =ᶠ[𝓝 eStar] fun _ ↦ r3Star n := by
      filter_upwards [Metric.isOpen_ball.mem_nhds heStar_ball] with e he; exact hr₃_line e he
    have hder := (hev.deriv_eq).trans (deriv_const eStar (r3Star n))
    have hcomp := ((hr₃_cd.differentiable one_ne_zero (0, eStar)).hasFDerivAt).comp eStar
      ((hasDerivAt_const eStar (0 : ℝ)).prodMk (hasDerivAt_id eStar)).hasFDerivAt
    have hd := hcomp.hasDerivAt.deriv
    simp only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hd
    exact hd.symm.trans hder
  let G : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, r₃ p ^ (1 + n) * p.2 - ε)
  have hG_cd : ContDiff ℝ 1 G :=
    contDiff_fst.prodMk (((hr₃_cd.pow (1 + n)).mul contDiff_snd).sub contDiff_const)
  have hG_pt : G (0, eStar) = (0, 0) := by
    ext
    · rfl
    · simp only [G, hr₃_line eStar heStar_ball, eStar]
      rw [mul_div_cancel₀ _ (pow_ne_zero _ hr0_pos.ne'), sub_self]
  let a_u : ℝ :=
    ((1 + n : ℕ) : ℝ) * (r3Star n) ^ (1 + n - 1) * fderiv ℝ r₃ (0, eStar) (1, 0) * eStar
  let b_e : ℝ := (r3Star n) ^ (1 + n)
  have hb_ne : b_e ≠ 0 := pow_ne_zero _ hr0_pos.ne'
  let dG_equiv : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    { toFun := fun v ↦ (v.1, a_u * v.1 + b_e * v.2)
      invFun := fun w ↦ (w.1, (w.2 - a_u * w.1) / b_e)
      left_inv := fun v ↦ by
        ext
        · rfl
        · dsimp only; field_simp [hb_ne]; ring
      right_inv := fun w ↦ by
        ext
        · rfl
        · dsimp only; field_simp [hb_ne]; ring
      map_add' := fun v w ↦ by
        ext
        · rfl
        · simp; ring
      map_smul' := fun c v ↦ by
        ext
        · rfl
        · simp; ring
      continuous_toFun := continuous_fst.prodMk
        ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
      continuous_invFun := continuous_fst.prodMk
        (((continuous_snd.sub (continuous_const.mul continuous_fst)).div_const b_e)) }
  have hG_deriv : HasFDerivAt G (dG_equiv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, eStar) := by
    have hr_at := (hr₃_cd.differentiable one_ne_zero (0, eStar)).hasFDerivAt
    have h2 := ((hr_at.pow (1 + n)).mul
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).sub (hasFDerivAt_const ε (0, eStar))
    refine ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk h2).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hv_split : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
    have hr_v : fderiv ℝ r₃ (0, eStar) v = v.1 * fderiv ℝ r₃ (0, eStar) (1, 0) := by
      conv_lhs => rw [hv_split]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hpart_e_star, mul_zero, add_zero]
    have hpow_1n_split : r3Star n ^ (1 + n) = r3Star n * r3Star n ^ n := by
      rw [add_comm 1 n, pow_succ']
    ext
    · rfl
    · simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_snd', zero_apply,
        nsmul_eq_mul, smul_eq_mul, ContinuousLinearMap.prod_apply, ContinuousLinearEquiv.coe_coe,
        dG_equiv, a_u, b_e, hr₃_line eStar heStar_ball]
      rw [hr_v]
      change b_e * v.2 + eStar * (↑(1 + n) * r3Star n ^ (1 + n - 1) *
          (v.1 * (fderiv ℝ r₃ (0, eStar)) (1, 0))) - 0 =
        a_u * v.1 + b_e * v.2
      dsimp only [a_u, b_e]; ring
  let φ := hG_cd.contDiffAt.toOpenPartialHomeomorph G hG_deriv one_ne_zero
  let ε₃_of : ℝ → ℝ := fun u ↦ (φ.symm (u, 0)).2
  let detFn : ℝ × ℝ → ℝ := fun p ↦
    ((1 + n : ℕ) : ℝ) * r₃ p ^ n * fderiv ℝ r₃ p (0, 1) * p.2 + r₃ p ^ (1 + n)
  have hdet_cont : Continuous detFn := by
    have hfcont := (hr₃_cd.continuous_fderiv one_ne_zero).comp continuous_id
    have hpe : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ r₃ p (0, 1)) :=
      (ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous.comp hfcont
    exact ((((continuous_const.mul (hr₃_cd.continuous.pow n)).mul hpe).mul continuous_snd).add
      (hr₃_cd.continuous.pow (1 + n)))
  have hdet_0 : detFn (0, eStar) = b_e := by
    simp [detFn, hr₃_line eStar heStar_ball, hpart_e_star, b_e]
  let invSet : Set (ℝ × ℝ) := {p | detFn p ≠ 0}
  have hinvSet_open : IsOpen invSet := isOpen_ne.preimage hdet_cont
  let V : Set ℝ := {u | (u, 0) ∈ φ.target ∧ φ.symm (u, 0) ∈ U ∩ invSet}
  have h0_target : (0, 0) ∈ φ.target := by
    rw [← hG_pt]
    exact hG_cd.contDiffAt.image_mem_toOpenPartialHomeomorph_target hG_deriv one_ne_zero
  have h0_symm : φ.symm (0, 0) = (0, eStar) := by
    rw [← hG_pt]
    exact (hG_cd.contDiffAt.hasStrictFDerivAt hG_deriv one_ne_zero).localInverse_apply_image
  have hpre1 : IsOpen {u : ℝ | (u, 0) ∈ φ.target} :=
    φ.open_target.preimage (continuous_id.prodMk continuous_const)
  have hcont_symm : ContinuousOn (fun u : ℝ ↦ φ.symm (u, 0)) {u : ℝ | (u, 0) ∈ φ.target} :=
    φ.continuousOn_symm.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hu ↦ hu
  have hV_open : IsOpen V := by
    change IsOpen ({u : ℝ | (u, 0) ∈ φ.target} ∩ (fun u : ℝ ↦ φ.symm (u, 0)) ⁻¹' (U ∩ invSet))
    exact hcont_symm.isOpen_inter_preimage hpre1 (hU_open.inter hinvSet_open)
  have h0V : (0 : ℝ) ∈ V := by
    refine ⟨h0_target, ?_⟩
    rw [h0_symm]
    refine ⟨(hδ_e_sub heStar_ball).1, ?_⟩
    rw [show invSet = {p | detFn p ≠ 0} from rfl, mem_ofPred_eq, hdet_0]
    exact hb_ne
  have hε₃_0 : ε₃_of 0 = eStar := by dsimp only [ε₃_of]; rw [h0_symm]
  have hG_inv_cd : ∀ u ∈ V, ContDiffAt ℝ 1 φ.symm (u, 0) := fun u hu ↦ by
    set p : ℝ × ℝ := φ.symm (u, 0)
    have hdet_ne : detFn p ≠ 0 := hu.2.2
    have hc₂_ne : detFn p ≠ 0 := hdet_ne
    have hr_at := (hr₃_cd.differentiable one_ne_zero p).hasFDerivAt
    let c₁ : ℝ :=
      ((1 + n : ℕ) : ℝ) * r₃ p ^ n * fderiv ℝ r₃ p (1, 0) * p.2
    let c₂ : ℝ := detFn p
    have hG_at : HasFDerivAt G
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (c₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + c₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
      have h2 := ((hr_at.pow (1 + n)).mul (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).sub
        (hasFDerivAt_const ε p)
      refine ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk h2).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v ↦ ?_
      have hv_split : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
      have hr_v : fderiv ℝ r₃ p v =
          v.1 * fderiv ℝ r₃ p (1, 0) + v.2 * fderiv ℝ r₃ p (0, 1) := by
        conv_lhs => rw [hv_split]
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hpow_1n_split : r₃ p ^ (1 + n) = r₃ p ^ n * r₃ p := by rw [add_comm, pow_succ]
      have hsub_eq : 1 + n - 1 = n := Nat.add_sub_cancel_left 1 n
      ext
      · rfl
      · simp only [add_apply, sub_apply, smul_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          zero_apply, ContinuousLinearMap.prod_apply,
          nsmul_eq_mul, smul_eq_mul, hsub_eq, hr_v, c₁, c₂, detFn]
        rw [hpow_1n_split]
        ring
    let dGp_equiv : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
      { toFun := fun v ↦ (v.1, c₁ * v.1 + c₂ * v.2)
        invFun := fun w ↦ (w.1, (w.2 - c₁ * w.1) / c₂)
        left_inv := fun v ↦ by
          ext
          · rfl
          · dsimp only
            have hc₂' : c₂ ≠ 0 := hc₂_ne
            field_simp [hc₂']; ring
        right_inv := fun w ↦ by
          ext
          · rfl
          · dsimp only
            have hc₂' : c₂ ≠ 0 := hc₂_ne
            field_simp [hc₂']; ring
        map_add' := fun v w ↦ by
          ext
          · rfl
          · simp; ring
        map_smul' := fun c v ↦ by
          ext
          · rfl
          · simp; ring
        continuous_toFun := continuous_fst.prodMk
          ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
        continuous_invFun := continuous_fst.prodMk
          (((continuous_snd.sub (continuous_const.mul continuous_fst)).div_const c₂)) }
    have hG_at_eq : HasFDerivAt G (dGp_equiv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p := by
      refine hG_at.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v ↦ ?_
      ext <;> simp [dGp_equiv]
    exact φ.contDiffAt_symm hu.1 hG_at_eq hG_cd.contDiffAt
  have hε₃_cd : ContDiffOn ℝ 1 ε₃_of V := fun u hu ↦ by
    have h2 : ContDiffWithinAt ℝ 1 (fun s : ℝ ↦ (s, (0 : ℝ))) V u :=
      (contDiffOn_id.prodMk contDiffOn_const) u hu
    exact ((hG_inv_cd u hu).comp_contDiffWithinAt u h2).snd
  have hlevel : ∀ u ∈ V, (u, ε₃_of u) ∈ U ∧ r₃ (u, ε₃_of u) ^ (1 + n) * ε₃_of u = ε := by
    intro u hu
    have hinv := φ.right_inv hu.1
    have h1 : (φ.symm (u, 0)).1 = u := congrArg Prod.fst hinv
    have h2 : r₃ (φ.symm (u, 0)) ^ (1 + n) * (φ.symm (u, 0)).2 - ε = 0 := congrArg Prod.snd hinv
    have hpair : φ.symm (u, 0) = (u, ε₃_of u) := Prod.ext h1 rfl
    rw [hpair] at h2
    exact ⟨hpair ▸ hu.2.1, sub_eq_zero.mp h2⟩
  obtain ⟨hexp_r, hexp_u⟩ := levelSet_curve_isBigO hn hε.1 hcm hV_open h0V hε₃_cd hε₃_0
    (hε₃_0 ▸ hr₃_line eStar heStar_ball) hlevel (hε₃_0 ▸ hpart_e_star)
  exact ⟨V, ε₃_of, hV_open, h0V, hε₃_cd, hlevel, hexp_r, hexp_u⟩

end Papers.arxiv_2608_23489
