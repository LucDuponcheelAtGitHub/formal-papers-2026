module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhibo Cheng, Yuchao He, Sunan Wang, Yonghui Xia, "Finite inverse nodal problems for singular
weighted Sturm--Liouville equations: variational selection and spectral matching",
arXiv:2609.16481 (v2), https://arxiv.org/abs/2609.16481. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_16481.BallRadialInvariance
public import Papers.arxiv_2609_16481.BenchmarkRigidity

/-!
# Main Introduction Theorems and Intended-Domain Witnesses (`arXiv:2609.16481`)

Top-level main theorems from Section 1 of Zhibo Cheng, Yuchao He, Sunan
Wang, and Yonghui Xia, *Finite inverse nodal problems for singular weighted Sturm--Liouville
equations: variational selection and spectral matching* (`arXiv:2609.16481v2`,
`radial_inverse_nodal260916.tex`), unifying the PDE radial
formulation (`radial_invariance_ball`, `isWeakRadialEigenSol_iff_forall_w1p0`), constraint
geometry, variational selection and dissipative radial energy laws, and benchmark spectral
matching rigidity under standard Lean axioms, together with concrete intended-domain non-vacuity
checks in the Hilbert (`n = 3`, `p = 2`), Banach (`n = 2`, `p = 3`), and non-constant
`W^{1,1}_{loc}` regimes.

## Main declarations

- **PDE formulation**: `thm_PDE_formulation`.
- **Constraint geometry**:
  `thm_constraint_geometry_main`.
- **Variational selection & radial energy**:
  `thm_variational_selection_main`.
- **Benchmark rigidity & spectral matching**:
  `thm_benchmark_matching_main`.
- **Intended-domain non-vacuity witnesses**: `witness_hilbert_ball_3d`, `witness_banach_2d`,
  `witness_nonconst_w11_selection`.

## Source correspondence & errata

Corresponds to `radial_inverse_nodal260916.tex`
(`arXiv:2609.16481v2`), Section 1 (`\label{thm:PDE-formulation}`, lines 455--526). Source
discrepancies: None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16481

open Filter MeasureTheory Metric Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Manifold NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### 1. PDE Formulation and Radial Equivalence -/

section PDEFormulation

private lemma radialLpEquiv_symm_embed {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 1 ≤ n)
    (q : Lp ℝ p (radialMeasure n R)) :
    (radialLpEquiv n R p hn).symm ⟨radialLpEmbed n R p hn q,
      radialLpEmbed_mem_radialLpSubspace hn q⟩ = q := by
  apply (radialLpEquiv n R p hn).injective
  ext1
  rw [ContinuousLinearEquiv.apply_symm_apply, coe_radialLpEquiv_apply]

private lemma pde_potential_inner_eq {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 2 ≤ n)
    (q : Lp ℝ p (radialMeasure n R)) (u v : RadialH10 n R) :
    ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
        (radialLpEmbed n R p (by omega) q : EuclideanSpace ℝ (Fin n) → ℝ) x *
          (TauCeti.W1p.value ((u : TauCeti.W1p0 volume (radialBall n R) 2) :
              TauCeti.W1p volume (radialBall n R) 2) x *
            TauCeti.W1p.value ((v : TauCeti.W1p0 volume (radialBall n R) 2) :
              TauCeti.W1p volume (radialBall n R) 2) x) =
      sphereArea n * ∫ r, q r * (radialValL n R (by omega) u r *
        radialValL n R (by omega) v r) ∂(radialMeasure n R) := by
  have hQ_ae := radialLpEmbed_ae (n := n) (R := R) (p := p) (by omega) q
  have hu_ae := radialValL_ae (n := n) (R := R) (hn := by omega) u
  have hv_ae := radialValL_ae (n := n) (R := R) (hn := by omega) v
  have hae : (fun x : EuclideanSpace ℝ (Fin n) ↦
      (radialLpEmbed n R p (by omega) q : EuclideanSpace ℝ (Fin n) → ℝ) x *
        (TauCeti.W1p.value ((u : TauCeti.W1p0 volume (radialBall n R) 2) :
            TauCeti.W1p volume (radialBall n R) 2) x *
          TauCeti.W1p.value ((v : TauCeti.W1p0 volume (radialBall n R) 2) :
            TauCeti.W1p volume (radialBall n R) 2) x)) =ᵐ[
      volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ q ‖x‖ * (radialValL n R (by omega) u ‖x‖ * radialValL n R (by omega) v ‖x‖) := by
    filter_upwards [hQ_ae, hu_ae, hv_ae] with x hQx hux hvx
    rw [hQx, hux, hvx]
  rw [MeasureTheory.integral_congr_ae hae]
  exact setIntegral_ball_comp_norm_eq (by omega) R
    (fun r ↦ q r * (radialValL n R (by omega) u r * radialValL n R (by omega) v r))

private lemma pde_bilinear_eq {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R))
    (u v : RadialH10 n R) :
    ⟪radialGradL n R u, radialGradL n R v⟫_ℝ +
        ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
          (radialLpEmbed n R p (by omega) q : EuclideanSpace ℝ (Fin n) → ℝ) x *
            (TauCeti.W1p.value ((u : TauCeti.W1p0 volume (radialBall n R) 2) :
                TauCeti.W1p volume (radialBall n R) 2) x *
              TauCeti.W1p.value ((v : TauCeti.W1p0 volume (radialBall n R) 2) :
                TauCeti.W1p volume (radialBall n R) 2) x) =
      sphereArea n * radialForm hn hR hp hpn q u v := by
  have hspos : 0 < sphereArea n := sphereArea_pos (by omega)
  have hgrad : ⟪radialGradL n R u, radialGradL n R v⟫_ℝ =
      sphereArea n * radialDirichletForm n R u v := by
    rw [radialDirichletForm_def, ← mul_assoc, mul_inv_cancel₀ hspos.ne', one_mul]
  rw [hgrad, pde_potential_inner_eq hn q u v, radialForm_apply, mul_add]

private lemma pde_formulation_part1 {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 2 ≤ n)
    (q : Lp ℝ p (radialMeasure n R)) :
    let Q := radialLpEmbed n R p (by omega) q
    Q ∈ radialLpSubspace n R p ∧
    ((Q : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))] fun x ↦ q ‖x‖) ∧
    (radialLpEquiv n R p (by omega)).symm ⟨Q, radialLpEmbed_mem_radialLpSubspace (by omega) q⟩ =
      q ∧
    ∀ q₀ : Lp ℝ p (radialMeasure n R),
      ‖Q - radialLpEmbed n R p (by omega) q₀‖ = sphereArea n ^ (1 / p.toReal) * ‖q - q₀‖ := by
  refine ⟨radialLpEmbed_mem_radialLpSubspace (by omega) q, radialLpEmbed_ae (by omega) q,
    radialLpEquiv_symm_embed (by omega) q, fun q₀ ↦ ?_⟩
  rw [← map_sub, norm_radialLpEmbed (by omega) (q - q₀)]

private lemma pde_formulation_part2 {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    (q : Lp ℝ p (radialMeasure n R)) :
    let Q := radialLpEmbed n R p (by omega) q
    (∀ u v : RadialH10 n R,
      let u_val :=
        ((u : TauCeti.W1p0 volume (radialBall n R) 2) : TauCeti.W1p volume (radialBall n R) 2)
      let v_val :=
        ((v : TauCeti.W1p0 volume (radialBall n R) 2) : TauCeti.W1p volume (radialBall n R) 2)
      ⟪radialGradL n R u, radialGradL n R v⟫_ℝ +
          ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
            (Q : EuclideanSpace ℝ (Fin n) → ℝ) x *
              (TauCeti.W1p.value u_val x * TauCeti.W1p.value v_val x) =
        sphereArea n * radialForm hn hR hp hpn q u v ∧
      ⟪TauCeti.W1p.value u_val, TauCeti.W1p.value v_val⟫_ℝ =
        sphereArea n * ⟪radialValL n R (by omega) u, radialValL n R (by omega) v⟫_ℝ) ∧
    (∀ (u : RadialH10 n R)
      (v : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) (radialBall n R) 2),
      let u_val :=
        ((u : TauCeti.W1p0 volume (radialBall n R) 2) : TauCeti.W1p volume (radialBall n R) 2)
      let v_val := (v : TauCeti.W1p volume (radialBall n R) 2)
      ⟪TauCeti.W1p.gradient u_val, TauCeti.W1p.gradient v_val⟫_ℝ +
          ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
            (Q : EuclideanSpace ℝ (Fin n) → ℝ) x *
              (TauCeti.W1p.value u_val x * TauCeti.W1p.value v_val x) =
        sphereArea n * radialForm hn hR hp hpn q u (radialProj n R v) ∧
      ⟪TauCeti.W1p.value u_val, TauCeti.W1p.value v_val⟫_ℝ =
        sphereArea n *
          ⟪radialValL n R (by omega) u, radialValL n R (by omega) (radialProj n R v)⟫_ℝ) ∧
    (∀ (u : RadialH10 n R)
      {v : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) (radialBall n R) 2},
      v ∈ (radialH10Submodule n R).toSubmoduleᗮ →
      let u_val :=
        ((u : TauCeti.W1p0 volume (radialBall n R) 2) : TauCeti.W1p volume (radialBall n R) 2)
      let v_val := (v : TauCeti.W1p volume (radialBall n R) 2)
      ⟪TauCeti.W1p.gradient u_val, TauCeti.W1p.gradient v_val⟫_ℝ = 0 ∧
      ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
          (Q : EuclideanSpace ℝ (Fin n) → ℝ) x *
            (TauCeti.W1p.value u_val x * TauCeti.W1p.value v_val x) = 0 ∧
      (⟪TauCeti.W1p.gradient u_val, TauCeti.W1p.gradient v_val⟫_ℝ +
        ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
          (Q : EuclideanSpace ℝ (Fin n) → ℝ) x *
            (TauCeti.W1p.value u_val x * TauCeti.W1p.value v_val x) = 0) ∧
      ⟪TauCeti.W1p.value u_val, TauCeti.W1p.value v_val⟫_ℝ = 0) ∧
    (∀ (lam : ℝ) (u : RadialH10 n R),
      (∀ v : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) (radialBall n R) 2,
        let u_val :=
          ((u : TauCeti.W1p0 volume (radialBall n R) 2) : TauCeti.W1p volume (radialBall n R) 2)
        let v_val := (v : TauCeti.W1p volume (radialBall n R) 2)
        ⟪TauCeti.W1p.gradient u_val, TauCeti.W1p.gradient v_val⟫_ℝ +
            ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
              (Q : EuclideanSpace ℝ (Fin n) → ℝ) x *
                (TauCeti.W1p.value u_val x * TauCeti.W1p.value v_val x) =
          lam * ⟪TauCeti.W1p.value u_val, TauCeti.W1p.value v_val⟫_ℝ) ↔
        IsWeakRadialEigenSol hn hR hp hpn q lam u) ∧
    (∀ (lam : ℝ) (u : RadialH10 n R),
      (∀ v : RadialH10 n R,
        let u_val :=
          ((u : TauCeti.W1p0 volume (radialBall n R) 2) : TauCeti.W1p volume (radialBall n R) 2)
        let v_val :=
          ((v : TauCeti.W1p0 volume (radialBall n R) 2) : TauCeti.W1p volume (radialBall n R) 2)
        ⟪radialGradL n R u, radialGradL n R v⟫_ℝ +
            ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
              (Q : EuclideanSpace ℝ (Fin n) → ℝ) x *
                (TauCeti.W1p.value u_val x * TauCeti.W1p.value v_val x) =
          lam * ⟪TauCeti.W1p.value u_val, TauCeti.W1p.value v_val⟫_ℝ) ↔
        IsWeakRadialEigenSol hn hR hp hpn q lam u) := by
  have hspos : 0 < sphereArea n := sphereArea_pos (by omega)
  refine ⟨fun u v ↦ ?_, fun u v ↦ ?_, fun u v hv ↦ ?_, fun lam u ↦ ?_, fun lam u ↦ ?_⟩
  · dsimp only
    exact ⟨pde_bilinear_eq hn hR hp hpn q u v,
      inner_value_eq_sphereArea_mul_inner_radialValL (hn := by omega) u v⟩
  · dsimp only
    exact ⟨ball_schrodingerForm_eq_sphereArea_mul_radialForm hn hR hp hpn q u v,
      ball_inner_value_eq_radialProj hn hR hp hpn q u v⟩
  · dsimp only
    exact radial_invariance_ball hn hR hp hpn q u hv
  · exact isWeakRadialEigenSol_iff_forall_w1p0 hn hR hp hpn q lam u
  · rw [isWeakRadialEigenSol_iff]
    refine forall_congr' fun v ↦ ?_
    dsimp only
    rw [pde_bilinear_eq hn hR hp hpn q u v,
      inner_value_eq_sphereArea_mul_inner_radialValL (hn := by omega) u v,
      show lam * (sphereArea n * ⟪radialValL n R (by omega) u, radialValL n R (by omega) v⟫_ℝ) =
        sphereArea n * (lam * ⟪radialValL n R (by omega) u, radialValL n R (by omega) v⟫_ℝ) by
        ring]
    exact mul_right_inj' hspos.ne'

private lemma pde_formulation_part3 {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) :
    (∀ {m₁ m₂ : ℕ}, 1 ≤ m₁ → m₁ < m₂ →
      radialEigval hn hR hp hpn q m₁ < radialEigval hn hR hp hpn q m₂) ∧
    Tendsto (radialEigval hn hR hp hpn q) atTop atTop ∧
    ∀ (m : ℕ), 1 ≤ m →
      (∀ u : RadialH10 n R,
        IsWeakRadialEigenSol hn hR hp hpn q (radialEigval hn hR hp hpn q m) u →
        ∃ c : ℝ, u = c • radialEigFun hn hR hp hpn q m) ∧
      let E_m := radialEigFun hn hR hp hpn q m
      let u_m := radialUnitaryL2 n R (by omega) (radialValL n R (by omega) E_m)
      ‖u_m‖ = 1 ∧
      ((u_m : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))]
        fun x ↦ (Real.sqrt (sphereArea n))⁻¹ * radialRep n R (by omega) E_m ‖x‖) ∧
      radialRep n R (by omega) E_m R = 0 ∧
      {r ∈ Ioo 0 R | radialRep n R (by omega) E_m r = 0}.ncard = m - 1 ∧
      StrictMono (nodalVec hn hR hp hpn q m) ∧
      (∀ j : Fin (m - 1), nodalRadius hn hR hp hpn q m j ∈ Ioo 0 R) ∧
      (∀ x ∈ (radialBall n R : Set (EuclideanSpace ℝ (Fin n))), x ≠ 0 →
        ((Real.sqrt (sphereArea n))⁻¹ * radialRep n R (by omega) E_m ‖x‖ = 0 ↔
          ∃ j : Fin (m - 1), ‖x‖ = nodalRadius hn hR hp hpn q m j)) := by
  have hspos : 0 < sphereArea n := sphereArea_pos (by omega)
  have hsqrt_ne : (Real.sqrt (sphereArea n))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr hspos).ne'
  obtain ⟨hmono, htend, hsimp, hzeros, _⟩ := prop_radial_oscillation hn hR hp hpn q
  refine ⟨fun hm₁ hlt ↦ hmono hm₁ hlt, htend, fun m hm ↦ ?_⟩
  let E_m := radialEigFun hn hR hp hpn q m
  have hum_ae : (radialUnitaryL2 n R (by omega) (radialValL n R (by omega) E_m) :
      EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ (Real.sqrt (sphereArea n))⁻¹ * radialRep n R (by omega) E_m ‖x‖ := by
    have hn1 : 1 ≤ n := by omega
    have hrep := (ae_comp_norm_ball_iff hn1 R
      (fun r ↦ radialRep n R hn1 E_m r = radialValL n R hn1 E_m r)).mpr
      (radialRep_ae_eq_radialValL (hn := hn1) E_m)
    filter_upwards [radialUnitaryL2_ae hn1 (radialValL n R hn1 E_m), hrep] with
      x hx1 hx2
    rw [hx1, hx2]
  refine ⟨fun u hu ↦ hsimp m hu,
    (norm_radialUnitaryL2 (by omega) _).trans (norm_radialValL_radialEigFun hn hR hp hpn q m),
    hum_ae, radialRep_R E_m, hzeros hm, strictMono_nodalVec hn hR hp hpn q m,
    fun j ↦ nodalRadius_mem_Ioo hn hR hp hpn q m j, fun x hxB hx0 ↦ ?_⟩
  have hx_mem : ‖x‖ ∈ Ioo 0 R := ⟨norm_pos_iff.mpr hx0, mem_radialBall_iff.mp hxB⟩
  rw [mul_eq_zero, or_iff_right hsqrt_ne]
  exact radialRep_radialEigFun_eq_zero_iff hn hR hp hpn q hm hx_mem

private lemma pde_constraint_opt_equiv {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 2 ≤ n)
    (q q₀ : Lp ℝ p (radialMeasure n R)) (S_rad : Set (Lp ℝ p (radialMeasure n R))) :
    let Q := radialLpEmbed n R p (by omega) q
    let Q₀ := radialLpEmbed n R p (by omega) q₀
    let S_pde :
        Set (Lp ℝ p (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n))))) :=
      {Q' | ∃ hQ' : Q' ∈ radialLpSubspace n R p,
        (radialLpEquiv n R p (by omega)).symm ⟨Q', hQ'⟩ ∈ S_rad}
    (Q ∈ S_pde ↔ q ∈ S_rad) ∧
    (IsMinOn (fun Q' ↦ ‖Q' - Q₀‖) S_pde Q ↔ IsMinOn (fun q' ↦ ‖q' - q₀‖) S_rad q) ∧
    (∀ (Q' : Lp ℝ p (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))))
      (hQ' : Q' ∈ radialLpSubspace n R p),
      let q' := (radialLpEquiv n R p (by omega)).symm ⟨Q', hQ'⟩
      radialLpEmbed n R p (by omega) q' = Q' ∧
      (Q' ∈ S_pde ↔ q' ∈ S_rad) ∧
      (IsMinOn (fun Q'' ↦ ‖Q'' - Q₀‖) S_pde Q' ↔ IsMinOn (fun q'' ↦ ‖q'' - q₀‖) S_rad q')) := by
  intro Q Q₀ S_pde
  have hcoeff : 0 < sphereArea n ^ (1 / p.toReal) :=
    Real.rpow_pos_of_pos (sphereArea_pos (by omega)) _
  have hsymm_q : (radialLpEquiv n R p (by omega)).symm
      ⟨Q, radialLpEmbed_mem_radialLpSubspace (by omega) q⟩ = q :=
    radialLpEquiv_symm_embed (by omega) q
  have hmem_iff : ∀ (Q' : Lp ℝ p (volume.restrict (radialBall n R : Set _)))
      (hQ' : Q' ∈ radialLpSubspace n R p),
      Q' ∈ S_pde ↔ (radialLpEquiv n R p (by omega)).symm ⟨Q', hQ'⟩ ∈ S_rad := fun Q' hQ' ↦ by
    constructor
    · rintro ⟨_, h⟩; exact h
    · exact fun h ↦ ⟨hQ', h⟩
  have hmin_iff : ∀ (Q' : Lp ℝ p (volume.restrict (radialBall n R : Set _)))
      (hQ' : Q' ∈ radialLpSubspace n R p),
      IsMinOn (fun Q'' ↦ ‖Q'' - Q₀‖) S_pde Q' ↔
        IsMinOn (fun q'' ↦ ‖q'' - q₀‖) S_rad
          ((radialLpEquiv n R p (by omega)).symm ⟨Q', hQ'⟩) := by
    intro Q' hQ'
    let q' := (radialLpEquiv n R p (by omega)).symm ⟨Q', hQ'⟩
    have hQ'_eq : radialLpEmbed n R p (by omega) q' = Q' :=
      radialLpEmbed_radialLpEquiv_symm (by omega) ⟨Q', hQ'⟩
    constructor
    · intro hmin q'' hq''
      have hQ'' : radialLpEmbed n R p (by omega) q'' ∈ S_pde :=
        ⟨radialLpEmbed_mem_radialLpSubspace (by omega) q'',
          by rwa [radialLpEquiv_symm_embed (by omega) q'']⟩
      have hle : ‖Q' - Q₀‖ ≤ ‖radialLpEmbed n R p (by omega) q'' - Q₀‖ := hmin hQ''
      change ‖q' - q₀‖ ≤ ‖q'' - q₀‖
      rw [← hQ'_eq, ← map_sub, ← map_sub, norm_radialLpEmbed, norm_radialLpEmbed] at hle
      exact le_of_mul_le_mul_left hle hcoeff
    · rintro hmin Q'' ⟨hQ'', hq''⟩
      let q'' := (radialLpEquiv n R p (by omega)).symm ⟨Q'', hQ''⟩
      have hQ''_eq : radialLpEmbed n R p (by omega) q'' = Q'' :=
        radialLpEmbed_radialLpEquiv_symm (by omega) ⟨Q'', hQ''⟩
      have hle : ‖q' - q₀‖ ≤ ‖q'' - q₀‖ := hmin hq''
      change ‖Q' - Q₀‖ ≤ ‖Q'' - Q₀‖
      rw [← hQ'_eq, ← hQ''_eq, ← map_sub, ← map_sub, norm_radialLpEmbed, norm_radialLpEmbed]
      exact mul_le_mul_of_nonneg_left hle hcoeff.le
  refine ⟨?_, ?_, fun Q' hQ' ↦ ?_⟩
  · rw [hmem_iff Q (radialLpEmbed_mem_radialLpSubspace (by omega) q), hsymm_q]
  · rw [hmin_iff Q (radialLpEmbed_mem_radialLpSubspace (by omega) q), hsymm_q]
  · exact ⟨radialLpEmbed_radialLpEquiv_symm (by omega) ⟨Q', hQ'⟩, hmem_iff Q' hQ',
      hmin_iff Q' hQ'⟩

/-- **PDE formulation and radial equivalence**:
for `n ≥ 2`, `R > 0`, `p > n / 2` (`p ≠ ∞`), and `q ∈ L^p_w(0, R)` with radial PDE potential
`Q(x) = q(|x|)` (`Q = radialLpEmbed n R p _ q ∈ radialLpSubspace n R p`):
1. `Q` represents `q` on `B_R`, `(radialLpEquiv ...).symm ⟨Q, _⟩ = q`, and
   `‖Q - Q₀‖_{L^p(B_R)} = |S^{n-1}|^{1/p} ‖q - q₀‖_{L^p_w(0, R)}`.
2. Radial invariance of `-Δ + Q` on `H¹₀(B_R)`: for any `u : RadialH10 n R` and every
   `v : TauCeti.W1p0 volume (radialBall n R) 2`, the ball Dirichlet + potential form and `L²(B_R)`
   inner product reduce via `radialProj` to `|S^{n-1}|` times `radialForm` and
   `⟪radialValL u, radialValL (radialProj v)⟫_ℝ` (and vanish on `(radialH10Submodule n R)ᗮ`), so the
   full-ball PDE weak eigenvalue problem tested against **all** `v ∈ H¹₀(B_R)` is equivalent to
   `IsWeakRadialEigenSol`.
3. Radial eigenvalues are strictly increasing, tend to `+∞`, and are simple; each unitary
   `L²(B_R)`-normalized PDE eigenfunction `u_m` vanishes on the `m - 1` concentric spheres
   `|x| = T_{j,m}(q)` (`0 < T_{1,m}(q) < ⋯ < T_{m-1,m}(q) < R`) in `B_R \ {0}` (note: by
   convention `radialRep ... 0 = 0` outside `(0, R]`, hence the `x ≠ 0` guard in the nodal-sphere
   equivalence).
4. Both the full-vector and single-node PDE optimization problems over `radialLpSubspace n R p` are
   equivalent to the weighted variational problems on `fullNodalLevelSet` and
   `singleNodalLevelSet`. -/
theorem thm_PDE_formulation {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) :
    let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
    let Q := radialLpEmbed n R p (by omega) q
    (Q ∈ radialLpSubspace n R p ∧
      ((Q : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))] fun x ↦ q ‖x‖) ∧
      (radialLpEquiv n R p (by omega)).symm ⟨Q, radialLpEmbed_mem_radialLpSubspace (by omega) q⟩ =
        q ∧
      ∀ q₀ : Lp ℝ p (radialMeasure n R),
        ‖Q - radialLpEmbed n R p (by omega) q₀‖ = sphereArea n ^ (1 / p.toReal) * ‖q - q₀‖) ∧
    ((∀ u v : RadialH10 n R,
      let u_val :=
        ((u : TauCeti.W1p0 volume (radialBall n R) 2) : TauCeti.W1p volume (radialBall n R) 2)
      let v_val :=
        ((v : TauCeti.W1p0 volume (radialBall n R) 2) : TauCeti.W1p volume (radialBall n R) 2)
      ⟪radialGradL n R u, radialGradL n R v⟫_ℝ +
          ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
            (Q : EuclideanSpace ℝ (Fin n) → ℝ) x *
              (TauCeti.W1p.value u_val x * TauCeti.W1p.value v_val x) =
        sphereArea n * radialForm hn hR hp hpn q u v ∧
      ⟪TauCeti.W1p.value u_val, TauCeti.W1p.value v_val⟫_ℝ =
        sphereArea n * ⟪radialValL n R (by omega) u, radialValL n R (by omega) v⟫_ℝ) ∧
      (∀ (u : RadialH10 n R)
        (v : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) (radialBall n R) 2),
        let u_val :=
          ((u : TauCeti.W1p0 volume (radialBall n R) 2) : TauCeti.W1p volume (radialBall n R) 2)
        let v_val := (v : TauCeti.W1p volume (radialBall n R) 2)
        ⟪TauCeti.W1p.gradient u_val, TauCeti.W1p.gradient v_val⟫_ℝ +
            ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
              (Q : EuclideanSpace ℝ (Fin n) → ℝ) x *
                (TauCeti.W1p.value u_val x * TauCeti.W1p.value v_val x) =
          sphereArea n * radialForm hn hR hp hpn q u (radialProj n R v) ∧
        ⟪TauCeti.W1p.value u_val, TauCeti.W1p.value v_val⟫_ℝ =
          sphereArea n *
            ⟪radialValL n R (by omega) u, radialValL n R (by omega) (radialProj n R v)⟫_ℝ) ∧
      (∀ (u : RadialH10 n R)
        {v : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) (radialBall n R) 2},
        v ∈ (radialH10Submodule n R).toSubmoduleᗮ →
        let u_val :=
          ((u : TauCeti.W1p0 volume (radialBall n R) 2) : TauCeti.W1p volume (radialBall n R) 2)
        let v_val := (v : TauCeti.W1p volume (radialBall n R) 2)
        ⟪TauCeti.W1p.gradient u_val, TauCeti.W1p.gradient v_val⟫_ℝ = 0 ∧
        ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
            (Q : EuclideanSpace ℝ (Fin n) → ℝ) x *
              (TauCeti.W1p.value u_val x * TauCeti.W1p.value v_val x) = 0 ∧
        (⟪TauCeti.W1p.gradient u_val, TauCeti.W1p.gradient v_val⟫_ℝ +
          ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
            (Q : EuclideanSpace ℝ (Fin n) → ℝ) x *
              (TauCeti.W1p.value u_val x * TauCeti.W1p.value v_val x) = 0) ∧
        ⟪TauCeti.W1p.value u_val, TauCeti.W1p.value v_val⟫_ℝ = 0) ∧
      (∀ (lam : ℝ) (u : RadialH10 n R),
        (∀ v : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) (radialBall n R) 2,
          let u_val :=
            ((u : TauCeti.W1p0 volume (radialBall n R) 2) : TauCeti.W1p volume (radialBall n R) 2)
          let v_val := (v : TauCeti.W1p volume (radialBall n R) 2)
          ⟪TauCeti.W1p.gradient u_val, TauCeti.W1p.gradient v_val⟫_ℝ +
              ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
                (Q : EuclideanSpace ℝ (Fin n) → ℝ) x *
                  (TauCeti.W1p.value u_val x * TauCeti.W1p.value v_val x) =
            lam * ⟪TauCeti.W1p.value u_val, TauCeti.W1p.value v_val⟫_ℝ) ↔
          IsWeakRadialEigenSol hn hR hp hpn q lam u) ∧
      ∀ (lam : ℝ) (u : RadialH10 n R),
        (∀ v : RadialH10 n R,
          let u_val :=
            ((u : TauCeti.W1p0 volume (radialBall n R) 2) : TauCeti.W1p volume (radialBall n R) 2)
          let v_val :=
            ((v : TauCeti.W1p0 volume (radialBall n R) 2) : TauCeti.W1p volume (radialBall n R) 2)
          ⟪radialGradL n R u, radialGradL n R v⟫_ℝ +
              ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
                (Q : EuclideanSpace ℝ (Fin n) → ℝ) x *
                  (TauCeti.W1p.value u_val x * TauCeti.W1p.value v_val x) =
            lam * ⟪TauCeti.W1p.value u_val, TauCeti.W1p.value v_val⟫_ℝ) ↔
          IsWeakRadialEigenSol hn hR hp hpn q lam u) ∧
    ((∀ {m₁ m₂ : ℕ}, 1 ≤ m₁ → m₁ < m₂ →
        radialEigval hn hR hp hpn q m₁ < radialEigval hn hR hp hpn q m₂) ∧
      Tendsto (radialEigval hn hR hp hpn q) atTop atTop ∧
      ∀ (m : ℕ), 1 ≤ m →
        (∀ u : RadialH10 n R,
          IsWeakRadialEigenSol hn hR hp hpn q (radialEigval hn hR hp hpn q m) u →
          ∃ c : ℝ, u = c • radialEigFun hn hR hp hpn q m) ∧
        let E_m := radialEigFun hn hR hp hpn q m
        let u_m := radialUnitaryL2 n R (by omega) (radialValL n R (by omega) E_m)
        ‖u_m‖ = 1 ∧
        ((u_m : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
          volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))]
          fun x ↦ (Real.sqrt (sphereArea n))⁻¹ * radialRep n R (by omega) E_m ‖x‖) ∧
        radialRep n R (by omega) E_m R = 0 ∧
        {r ∈ Ioo 0 R | radialRep n R (by omega) E_m r = 0}.ncard = m - 1 ∧
        StrictMono (nodalVec hn hR hp hpn q m) ∧
        (∀ j : Fin (m - 1), nodalRadius hn hR hp hpn q m j ∈ Ioo 0 R) ∧
        (∀ x ∈ (radialBall n R : Set (EuclideanSpace ℝ (Fin n))), x ≠ 0 →
          ((Real.sqrt (sphereArea n))⁻¹ * radialRep n R (by omega) E_m ‖x‖ = 0 ↔
            ∃ j : Fin (m - 1), ‖x‖ = nodalRadius hn hR hp hpn q m j))) ∧
    ((∀ (m : ℕ) (tau : Fin (m - 1) → ℝ) (q₀ : Lp ℝ p (radialMeasure n R)),
      let Q₀ := radialLpEmbed n R p (by omega) q₀
      let S_pde :
          Set (Lp ℝ p (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n))))) :=
        {Q' | ∃ hQ' : Q' ∈ radialLpSubspace n R p,
          (radialLpEquiv n R p (by omega)).symm ⟨Q', hQ'⟩ ∈ fullNodalLevelSet hn hR hp hpn m tau}
      (Q ∈ S_pde ↔ q ∈ fullNodalLevelSet hn hR hp hpn m tau) ∧
      (IsMinOn (fun Q' ↦ ‖Q' - Q₀‖) S_pde Q ↔
        IsMinOn (fun q' ↦ ‖q' - q₀‖) (fullNodalLevelSet hn hR hp hpn m tau) q) ∧
      (∀ (Q' : Lp ℝ p (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))))
        (hQ' : Q' ∈ radialLpSubspace n R p),
        let q' := (radialLpEquiv n R p (by omega)).symm ⟨Q', hQ'⟩
        radialLpEmbed n R p (by omega) q' = Q' ∧
        (Q' ∈ S_pde ↔ q' ∈ fullNodalLevelSet hn hR hp hpn m tau) ∧
        (IsMinOn (fun Q'' ↦ ‖Q'' - Q₀‖) S_pde Q' ↔
          IsMinOn (fun q'' ↦ ‖q'' - q₀‖) (fullNodalLevelSet hn hR hp hpn m tau) q'))) ∧
      (∀ (m : ℕ) (j : Fin (m - 1)) (Tstar : ℝ) (q₀ : Lp ℝ p (radialMeasure n R)),
        let Q₀ := radialLpEmbed n R p (by omega) q₀
        let S_pde :
            Set (Lp ℝ p (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n))))) :=
          {Q' | ∃ hQ' : Q' ∈ radialLpSubspace n R p,
            (radialLpEquiv n R p (by omega)).symm ⟨Q', hQ'⟩ ∈
              singleNodalLevelSet hn hR hp hpn m j Tstar}
        (Q ∈ S_pde ↔ q ∈ singleNodalLevelSet hn hR hp hpn m j Tstar) ∧
        (IsMinOn (fun Q' ↦ ‖Q' - Q₀‖) S_pde Q ↔
          IsMinOn (fun q' ↦ ‖q' - q₀‖) (singleNodalLevelSet hn hR hp hpn m j Tstar) q) ∧
        (∀ (Q' : Lp ℝ p (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))))
          (hQ' : Q' ∈ radialLpSubspace n R p),
          let q' := (radialLpEquiv n R p (by omega)).symm ⟨Q', hQ'⟩
          radialLpEmbed n R p (by omega) q' = Q' ∧
          (Q' ∈ S_pde ↔ q' ∈ singleNodalLevelSet hn hR hp hpn m j Tstar) ∧
          (IsMinOn (fun Q'' ↦ ‖Q'' - Q₀‖) S_pde Q' ↔
            IsMinOn (fun q'' ↦ ‖q'' - q₀‖) (singleNodalLevelSet hn hR hp hpn m j Tstar) q')))) := by
  intro _ _
  exact ⟨pde_formulation_part1 hn q,
    pde_formulation_part2 hn hR hp hpn q,
    pde_formulation_part3 hn hR hp hpn q,
    ⟨fun m tau q₀ ↦ pde_constraint_opt_equiv hn q q₀ (fullNodalLevelSet hn hR hp hpn m tau),
      fun m j Tstar q₀ ↦
        pde_constraint_opt_equiv hn q q₀ (singleNodalLevelSet hn hR hp hpn m j Tstar)⟩⟩

end PDEFormulation

/-! ### 2. Constraint Geometry Main Theorem -/

section ConstraintGeometryMain

/-- **Constraint geometry main theorem**:
for `n ≥ 2`, `R > 0`, and `p > n / 2` (`p ≠ ∞`):
- `(i)` Each nodal map `q ↦ T_{j,m}(q)` is `C¹` on `L^p_w(0, R)` and weakly sequentially continuous
  on bounded sets.
- `(ii)` Every admissible nodal vector `τ ∈ Ω_m` is realized by an `L^∞` piecewise-constant
  potential, and both `S^{(m)}_τ` and `S_{j,m}(T^*)` are nonempty.
- `(iii)` `S^{(m)}_τ` is a `C¹` embedded Banach submanifold of codimension `m - 1`, and
  `S_{j,m}(T^*)` is a `C¹` embedded Banach hypersurface.
- `(iv)` Finite nodal maps and level sets are invariant under constant shifts `q ↦ q + a`, and at
  every regular point of any finite nodal map `T_I` (and unconditionally for `S_{j,m}`), the level
  set is locally infinite-dimensional with nonconstant tangent kernel perturbations. -/
theorem thm_constraint_geometry_main {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) :
    let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
    (∀ (m : ℕ) (j : Fin (m - 1)),
      ContDiff ℝ 1 (fun q : Lp ℝ p (radialMeasure n R) ↦ nodalRadius hn hR hp hpn q m j) ∧
      (∀ q₀ : Lp ℝ p (radialMeasure n R),
        ContDiffAt ℝ 1 (fun q ↦ nodalRadius hn hR hp hpn q m j) q₀) ∧
      (∀ (M : ℝ) (q_seq : ℕ → Lp ℝ p (radialMeasure n R)) (q : Lp ℝ p (radialMeasure n R)),
        (∀ k, ‖q_seq k‖ ≤ M) →
        (∀ g : Lp ℝ (ENNReal.conjExponent p) (radialMeasure n R),
          Tendsto (fun k ↦ ∫ r, q_seq k r * g r ∂(radialMeasure n R)) atTop
            (𝓝 (∫ r, q r * g r ∂(radialMeasure n R)))) →
        Tendsto (fun k ↦ nodalRadius hn hR hp hpn (q_seq k) m j) atTop
          (𝓝 (nodalRadius hn hR hp hpn q m j)))) ∧
    ((∀ {m : ℕ}, 2 ≤ m → ∀ {tau : Fin (m - 1) → ℝ}, tau ∈ admissibleNodalSet R (m - 1) →
      (∃ (q_fn : ℝ → ℝ) (q : Lp ℝ p (radialMeasure n R)) (c : Fin m → ℝ),
        MemLp q_fn ∞ (radialMeasure n R) ∧
        MemLp (q : ℝ → ℝ) ∞ (radialMeasure n R) ∧
        (q : ℝ → ℝ) =ᵐ[radialMeasure n R] q_fn ∧
        (let tauExt : Fin (m + 1) → ℝ := fun i ↦
          if _ : i.1 = 0 then 0 else if _ : i.1 = m then R else tau ⟨i.1 - 1, by omega⟩
         ∀ k : Fin m, ∀ r ∈ Ioo (tauExt k.castSucc) (tauExt k.succ), q_fn r = c k) ∧
        q ∈ fullNodalLevelSet hn hR hp hpn m tau) ∧
      (fullNodalLevelSet hn hR hp hpn m tau).Nonempty) ∧
      (∀ {m : ℕ}, 2 ≤ m → ∀ (j : Fin (m - 1)) {Tstar : ℝ}, Tstar ∈ Ioo 0 R →
        (singleNodalLevelSet hn hR hp hpn m j Tstar).Nonempty)) ∧
    ((∀ {m : ℕ} (_hm : 2 ≤ m) {tau : Fin (m - 1) → ℝ}
        (_htau : tau ∈ admissibleNodalSet R (m - 1)) {q₀ : Lp ℝ p (radialMeasure n R)},
        q₀ ∈ fullNodalLevelSet hn hR hp hpn m tau →
        Module.finrank ℝ
            (Lp ℝ p (radialMeasure n R) ⧸
              (fderiv ℝ (fun q ↦ nodalVec hn hR hp hpn q m) q₀).ker) = m - 1 ∧
        ∃ C : ChartedSpace (fderiv ℝ (fun q ↦ nodalVec hn hR hp hpn q m) q₀).ker
            (fullNodalLevelSet hn hR hp hpn m tau),
          let := C
          IsManifold 𝓘(ℝ, (fderiv ℝ (fun q ↦ nodalVec hn hR hp hpn q m) q₀).ker) 1
            (fullNodalLevelSet hn hR hp hpn m tau) ∧
          Manifold.IsSmoothEmbedding
            𝓘(ℝ, (fderiv ℝ (fun q ↦ nodalVec hn hR hp hpn q m) q₀).ker)
            𝓘(ℝ, Lp ℝ p (radialMeasure n R)) 1
            (Subtype.val : fullNodalLevelSet hn hR hp hpn m tau → Lp ℝ p (radialMeasure n R))) ∧
      (∀ {m : ℕ} (_hm : 2 ≤ m) (j : Fin (m - 1)) {Tstar : ℝ} (_hT : Tstar ∈ Ioo 0 R)
        {q₀ : Lp ℝ p (radialMeasure n R)},
        q₀ ∈ singleNodalLevelSet hn hR hp hpn m j Tstar →
        Module.finrank ℝ
            (Lp ℝ p (radialMeasure n R) ⧸
              (fderiv ℝ (fun q ↦ nodalRadius hn hR hp hpn q m j) q₀).ker) = 1 ∧
        ∃ C : ChartedSpace (fderiv ℝ (fun q ↦ nodalRadius hn hR hp hpn q m j) q₀).ker
            (singleNodalLevelSet hn hR hp hpn m j Tstar),
          let := C
          IsManifold 𝓘(ℝ, (fderiv ℝ (fun q ↦ nodalRadius hn hR hp hpn q m j) q₀).ker) 1
            (singleNodalLevelSet hn hR hp hpn m j Tstar) ∧
          Manifold.IsSmoothEmbedding
            𝓘(ℝ, (fderiv ℝ (fun q ↦ nodalRadius hn hR hp hpn q m j) q₀).ker)
            𝓘(ℝ, Lp ℝ p (radialMeasure n R)) 1
            (Subtype.val : singleNodalLevelSet hn hR hp hpn m j Tstar →
              Lp ℝ p (radialMeasure n R)))) ∧
    ((∀ {N : ℕ} (I : Fin N → Σ m : ℕ, Fin (m - 1)) {tau : Fin N → ℝ}
        (q : Lp ℝ p (radialMeasure n R)) (a : ℝ),
        finiteNodalMap hn hR hp hpn I (q + Lp.const p (radialMeasure n R) a) =
          finiteNodalMap hn hR hp hpn I q ∧
        (q ∈ finiteNodalLevelSet hn hR hp hpn I tau →
          q + Lp.const p (radialMeasure n R) a ∈ finiteNodalLevelSet hn hR hp hpn I tau)) ∧
      (∀ {N : ℕ} (I : Fin N → Σ m : ℕ, Fin (m - 1)) {tau : Fin N → ℝ}
        {q₀ : Lp ℝ p (radialMeasure n R)},
        q₀ ∈ finiteNodalLevelSet hn hR hp hpn I tau →
        IsRegularNodalPoint hn hR hp hpn I q₀ →
        Module.finrank ℝ
            (Lp ℝ p (radialMeasure n R) ⧸ (fderiv ℝ (finiteNodalMap hn hR hp hpn I) q₀).ker) = N ∧
        ¬ FiniteDimensional ℝ (fderiv ℝ (finiteNodalMap hn hR hp hpn I) q₀).ker ∧
        (∃ U : Set (Lp ℝ p (radialMeasure n R)), IsOpen U ∧ q₀ ∈ U ∧
          ∃ C : ChartedSpace (fderiv ℝ (finiteNodalMap hn hR hp hpn I) q₀).ker
              (U ∩ finiteNodalLevelSet hn hR hp hpn I tau : Set (Lp ℝ p (radialMeasure n R))),
            let := C
            IsManifold 𝓘(ℝ, (fderiv ℝ (finiteNodalMap hn hR hp hpn I) q₀).ker) 1
              (U ∩ finiteNodalLevelSet hn hR hp hpn I tau : Set (Lp ℝ p (radialMeasure n R))) ∧
            Manifold.IsSmoothEmbedding
              𝓘(ℝ, (fderiv ℝ (finiteNodalMap hn hR hp hpn I) q₀).ker)
              𝓘(ℝ, Lp ℝ p (radialMeasure n R)) 1
              (Subtype.val : (U ∩ finiteNodalLevelSet hn hR hp hpn I tau :
                Set (Lp ℝ p (radialMeasure n R))) → Lp ℝ p (radialMeasure n R))) ∧
        (∀ U ∈ 𝓝 q₀, (U ∩ finiteNodalLevelSet hn hR hp hpn I tau).Infinite) ∧
        (∃ v ∈ (fderiv ℝ (finiteNodalMap hn hR hp hpn I) q₀).ker,
          v ∉ Submodule.span ℝ {Lp.const p (radialMeasure n R) (1 : ℝ)}))) := by
  let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
  refine ⟨fun m j ↦ ⟨contDiff_one_nodalRadius hn hR hp hpn m j,
      fun q₀ ↦ contDiffAt_nodalRadius hn hR hp hpn m q₀ j,
      fun M q_seq q hbd hweak ↦ tendsto_nodalRadius_of_weak hn hR hp hpn m j hbd hweak⟩,
    ⟨fun {m} hm {tau} htau ↦ thm_nonempty_full hn hm hR hp hpn htau,
      fun {m} hm j {Tstar} hT ↦ thm_nonempty_single hn hm hR hp hpn j hT⟩,
    ⟨fun {m} hm {tau} htau {q₀} hq₀ ↦
        exists_isManifold_fullNodalLevelSet hn hR hp hpn hm htau hq₀,
      fun {m} hm j {Tstar} hT {q₀} hq₀ ↦
        exists_isManifold_singleNodalLevelSet hn hR hp hpn hm j hT hq₀⟩,
    ⟨fun {N} I {tau} q a ↦ thm_global_nonunique hn hR hp hpn I q a,
      fun {N} I {tau} {q₀} hq₀ hreg ↦ thm_local_nonunique hn hR hp hpn I hq₀ hreg⟩⟩

end ConstraintGeometryMain

/-! ### 3. Variational Selection Main Theorem -/

section VariationalSelectionMain

private lemma exists_ne_of_left_nodal_interval {n m : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) {q_hat : Lp ℝ p (radialMeasure n R)}
    (j : Fin (m - 1)) {Tstar scale : ℝ} (hscale : 0 < scale)
    (hT : Tstar = nodalRadius hn hR hp hpn q_hat m j)
    {U : ℝ → ℝ} (hU : ∀ r ∈ Ioo 0 Tstar,
      U r = scale * radialRep n R (by omega) (radialEigFun hn hR hp hpn q_hat m) r) :
    ∃ r₁ ∈ Ioo 0 Tstar, ∃ r₂ ∈ Ioo 0 Tstar, U r₁ ≠ U r₂ := by
  have hm : 1 ≤ m := by have := j.isLt; omega
  have hm2 : 2 ≤ m := by have := j.isLt; omega
  have hT_mem : Tstar ∈ Ioo 0 R := hT ▸ nodalRadius_mem_Ioo hn hR hp hpn q_hat m j
  let E := radialEigFun hn hR hp hpn q_hat m
  let T₁ := nodalRadius hn hR hp hpn q_hat m ⟨0, by omega⟩
  have hT₁_pos : 0 < T₁ := (nodalRadius_mem_Ioo hn hR hp hpn q_hat m ⟨0, by omega⟩).1
  have hT₁_le : T₁ ≤ Tstar := by
    dsimp only [T₁]
    rw [hT, nodalRadius_apply, nodalRadius_apply]
    exact (strictMono_nodalVec hn hR hp hpn q_hat m).monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
  let r₁ : ℝ := T₁ / 2
  have hr₁_mem : r₁ ∈ Ioo 0 Tstar := ⟨half_pos hT₁_pos, (half_lt_self hT₁_pos).trans_le hT₁_le⟩
  have hE_r₁ : 0 < radialRep n R (by omega) E r₁ :=
    radialRep_radialEigFun_pos_first hn hR hp hpn q_hat hm (half_pos hT₁_pos)
      (by rw [dite_eq_left hm2]; exact half_lt_self hT₁_pos)
  have hU_r₁ : 0 < U r₁ := by rw [hU r₁ hr₁_mem]; exact mul_pos hscale hE_r₁
  have hE_T : radialRep n R (by omega) E Tstar = 0 :=
    (radialRep_radialEigFun_eq_zero_iff hn hR hp hpn q_hat hm hT_mem).mpr ⟨j, hT⟩
  have hcont : ContinuousWithinAt (radialRep n R (by omega) E) (Ioo 0 Tstar) Tstar :=
    ((continuousOn_radialRep E) Tstar ⟨hT_mem.1, hT_mem.2.le⟩).mono_left
      (nhdsWithin_mono Tstar fun _ hr ↦ ⟨hr.1, hr.2.le.trans hT_mem.2.le⟩)
  have htend : Tendsto (fun r ↦ scale * radialRep n R (by omega) E r) (𝓝[Ioo 0 Tstar] Tstar)
      (𝓝 0) := by
    have h0 := hcont.tendsto.const_mul scale
    rwa [hE_T, mul_zero] at h0
  let _ : (𝓝[Ioo 0 Tstar] Tstar).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsLT hT_mem.1]; infer_instance
  obtain ⟨r₂, hr₂_lt, hr₂_mem⟩ :=
    ((htend.eventually (gt_mem_nhds hU_r₁)).and self_mem_nhdsWithin).exists
  exact ⟨r₁, hr₁_mem, r₂, hr₂_mem, ((hU r₂ hr₂_mem).trans_lt hr₂_lt).ne'⟩

private lemma exists_ne_of_right_nodal_interval {n m : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) {q_hat : Lp ℝ p (radialMeasure n R)}
    (j : Fin (m - 1)) {Tstar scale : ℝ} (hscale : 0 < scale)
    (hT : Tstar = nodalRadius hn hR hp hpn q_hat m j)
    {U : ℝ → ℝ} (hU : ∀ r ∈ Ioo Tstar R,
      U r = scale * radialRep n R (by omega) (radialEigFun hn hR hp hpn q_hat m) r) :
    ∃ r₁ ∈ Ioo Tstar R, ∃ r₂ ∈ Ioo Tstar R, U r₁ ≠ U r₂ := by
  have hm : 1 ≤ m := by have := j.isLt; omega
  have hT_mem : Tstar ∈ Ioo 0 R := hT ▸ nodalRadius_mem_Ioo hn hR hp hpn q_hat m j
  let E := radialEigFun hn hR hp hpn q_hat m
  let b₁ : ℝ := if h : j.1 + 1 < m - 1 then nodalRadius hn hR hp hpn q_hat m ⟨j.1 + 1, h⟩ else R
  have hb₁_le : b₁ ≤ R := by
    dsimp only [b₁]
    split_ifs with h
    · exact (nodalRadius_mem_Ioo hn hR hp hpn q_hat m ⟨j.1 + 1, h⟩).2.le
    · exact le_rfl
  have hT_lt_b₁ : Tstar < b₁ := by
    dsimp only [b₁]
    split_ifs with h
    · rw [hT, nodalRadius_apply, nodalRadius_apply]
      exact strictMono_nodalVec hn hR hp hpn q_hat m (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
    · exact hT_mem.2
  let r₁ : ℝ := (Tstar + b₁) / 2
  have hr₁_mem : r₁ ∈ Ioo Tstar R :=
    ⟨by dsimp only [r₁]; linarith, (by dsimp only [r₁]; linarith : r₁ < b₁).trans_le hb₁_le⟩
  have hE_r₁ : radialRep n R (by omega) E r₁ ≠ 0 := by
    intro h0
    obtain ⟨k, hk⟩ := (radialRep_radialEigFun_eq_zero_iff hn hR hp hpn q_hat hm
      ⟨hT_mem.1.trans hr₁_mem.1, hr₁_mem.2⟩).mp h0
    rcases le_or_gt k.1 j.1 with hkj | hjk
    · have hle : nodalRadius hn hR hp hpn q_hat m k ≤ Tstar := by
        rw [hT, nodalRadius_apply, nodalRadius_apply]
        exact (strictMono_nodalVec hn hR hp hpn q_hat m).monotone (Fin.mk_le_mk.mpr hkj)
      linarith [hr₁_mem.1, hk]
    · have hj1 : j.1 + 1 < m - 1 := lt_of_le_of_lt hjk k.isLt
      have hb₁_eq : b₁ = nodalRadius hn hR hp hpn q_hat m ⟨j.1 + 1, hj1⟩ := dite_eq_left hj1
      have hle : b₁ ≤ nodalRadius hn hR hp hpn q_hat m k := by
        rw [hb₁_eq, nodalRadius_apply, nodalRadius_apply]
        exact (strictMono_nodalVec hn hR hp hpn q_hat m).monotone (Fin.mk_le_mk.mpr hjk)
      have hr₁_lt : r₁ < b₁ := by dsimp only [r₁]; linarith
      linarith [hk, hle, hr₁_lt]
  have hU_r₁ : U r₁ ≠ 0 := by rw [hU r₁ hr₁_mem]; exact mul_ne_zero hscale.ne' hE_r₁
  have hcont : ContinuousWithinAt (radialRep n R (by omega) E) (Ioo Tstar R) R :=
    ((continuousOn_radialRep E) R ⟨hR, le_rfl⟩).mono_left
      (nhdsWithin_mono R fun _ hr ↦ ⟨hT_mem.1.trans hr.1, hr.2.le⟩)
  have htend : Tendsto (fun r ↦ scale * radialRep n R (by omega) E r) (𝓝[Ioo Tstar R] R)
      (𝓝 0) := by
    have h0 := hcont.tendsto.const_mul scale
    rwa [radialRep_R E, mul_zero] at h0
  let _ : (𝓝[Ioo Tstar R] R).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsLT hT_mem.2]; infer_instance
  obtain ⟨r₂, hr₂_lt, hr₂_mem⟩ :=
    ((htend.eventually (Metric.ball_mem_nhds (0 : ℝ) (abs_pos.mpr hU_r₁))).and
      self_mem_nhdsWithin).exists
  refine ⟨r₁, hr₁_mem, r₂, hr₂_mem, fun heq ↦ ?_⟩
  rw [dist_zero_right, Real.norm_eq_abs, ← hU r₂ hr₂_mem, ← heq] at hr₂_lt
  exact lt_irrefl _ hr₂_lt

/-- **Variational selection and radial energy**:
for `n ≥ 2`, `R > 0`, `p > n / 2` (`p ≠ ∞`), and any `q₀ ∈ L^p_w(0, R)`:
1. Both the full-vector and single-node optimization problems admit minimizers.
2. Any full-vector minimizer `q_hat ≠ q₀` satisfies the Lagrange multiplier equation and
   piecewise radial Lane--Emden / linear ODEs of `thm_EL_full`.
3. Any single-node minimizer `q_hat ≠ q₀` satisfies the opposing-sign critical equations,
   boundary regularity, cross-node mass balance (`thm_single_critical`), and the `L^{2p†}_w` norm
   identity (`cor_norm_identity`).
4. Any `W^{1,1}_{loc}` solution of the radial critical equation satisfies the radial energy balance
   law (`thm:energy`); for constant target `q₀ ≡ c`, the radial energy is strictly decreasing
   (`cor:phase-obstruction`), including unconditionally on `(0, T^*)` and `(T^*, R)` for every
   nontrivial single-node minimizer around `q₀ ≡ c`. -/
theorem thm_variational_selection_main {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q₀ : Lp ℝ p (radialMeasure n R)) :
    (∀ {m : ℕ}, 2 ≤ m → ∀ {tau : Fin (m - 1) → ℝ}, tau ∈ admissibleNodalSet R (m - 1) →
      ∃ q_hat ∈ fullNodalLevelSet hn hR hp hpn m tau,
        IsMinOn (fun q ↦ ‖q - q₀‖) (fullNodalLevelSet hn hR hp hpn m tau) q_hat) ∧
    (∀ {m : ℕ} (j : Fin (m - 1)) {Tstar : ℝ}, Tstar ∈ Ioo 0 R →
      ∃ q_hat ∈ singleNodalLevelSet hn hR hp hpn m j Tstar,
        IsMinOn (fun q ↦ ‖q - q₀‖) (singleNodalLevelSet hn hR hp hpn m j Tstar) q_hat) ∧
    (∀ {m : ℕ} (_hm : 2 ≤ m) {tau : Fin (m - 1) → ℝ} {q_hat : Lp ℝ p (radialMeasure n R)},
      q_hat ∈ fullNodalLevelSet hn hR hp hpn m tau → q_hat ≠ q₀ →
      IsMinOn (fun q ↦ ‖q - q₀‖) (fullNodalLevelSet hn hR hp hpn m tau) q_hat →
      let E_hat := radialRep n R (by omega) (radialEigFun hn hR hp hpn q_hat m)
      let E_hat' := radialEigDerivRep n R (by omega) (radialEigFun hn hR hp hpn q_hat m)
      let lam_hat := radialEigval hn hR hp hpn q_hat m
      let τExt := nodalPartitionExt R tau
      ∃ (c : Fin (m - 1) → ℝ) (Γ : Fin m → ℝ),
        (∀ᵐ r ∂(radialMeasure n R),
          ‖q_hat - q₀‖ ^ (1 - p.toReal) * phiP p.toReal (q_hat r - q₀ r) =
            ∑ j : Fin (m - 1), c j * nodalKernel hn hR hp hpn q_hat m j r * E_hat r ^ 2) ∧
        ∀ k : Fin m,
          let I_k := Ioo (τExt k.castSucc) (τExt k.succ)
          (∀ r ∈ I_k, ∑ j : Fin (m - 1), c j * nodalKernel hn hR hp hpn q_hat m j r = Γ k) ∧
          (∀ᵐ r, r ∈ I_k →
            q_hat r - q₀ r = ‖q_hat - q₀‖ * Real.sign (Γ k) * |Γ k| ^ (conjugateExp p.toReal - 1) *
              |E_hat r| ^ (2 * conjugateExp p.toReal - 2)) ∧
          (Γ k ≠ 0 →
            let scale_k :=
              (‖q_hat - q₀‖ * |Γ k| ^ (conjugateExp p.toReal - 1)) ^
                (1 / (2 * conjugateExp p.toReal - 2))
            let U_k : ℝ → ℝ := fun r ↦ scale_k * E_hat r
            let U_k' : ℝ → ℝ := fun r ↦ scale_k * E_hat' r
            (∀ r ∈ I_k, HasDerivAt U_k (U_k' r) r) ∧
            (∀ᵐ r, r ∈ I_k → HasDerivAt (fun s ↦ radialWeight n s * U_k' s)
              (radialWeight n r * ((q₀ r - lam_hat) * U_k r +
                Real.sign (Γ k) * |U_k r| ^ (2 * conjugateExp p.toReal - 2) * U_k r)) r) ∧
            IsLocalW11On U_k'
              (radialCriticalAccel n p.toReal lam_hat (Real.sign (Γ k)) q₀ U_k U_k') I_k ∧
            (∀ q₀_fn q₀' : ℝ → ℝ, (∀ᵐ r, r ∈ I_k → q₀ r = q₀_fn r) →
              IsLocalW11On q₀_fn q₀' I_k →
              IsRadialCriticalSolOn n p.toReal lam_hat (Real.sign (Γ k))
                q₀_fn q₀' I_k U_k U_k')) ∧
          (Γ k = 0 →
            (∀ᵐ r, r ∈ I_k → q_hat r = q₀ r) ∧
            (∀ r ∈ I_k, HasDerivAt E_hat (E_hat' r) r) ∧
            (∀ᵐ r, r ∈ I_k → HasDerivAt (fun s ↦ radialWeight n s * E_hat' s)
              (radialWeight n r * ((q₀ r - lam_hat) * E_hat r)) r) ∧
            IsLocalW11On E_hat'
              (radialCriticalAccel n p.toReal lam_hat 0 q₀ E_hat E_hat') I_k)) ∧
    (∀ {m : ℕ} (j : Fin (m - 1)) {Tstar : ℝ} {q_hat : Lp ℝ p (radialMeasure n R)},
      q_hat ∈ singleNodalLevelSet hn hR hp hpn m j Tstar → q_hat ≠ q₀ →
      IsMinOn (fun q ↦ ‖q - q₀‖) (singleNodalLevelSet hn hR hp hpn m j Tstar) q_hat →
      let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
      let _ : Fact (1 ≤ (twoMulConjExp p : ℝ≥0∞)) :=
        ⟨by exact_mod_cast (le_trans one_le_two (two_le_twoMulConjExp hn hp hpn))⟩
      let E_hat_fun := radialEigFun hn hR hp hpn q_hat m
      let E_hat := radialRep n R (by omega) E_hat_fun
      let E_hat' := radialEigDerivRep n R (by omega) E_hat_fun
      let lam_hat := radialEigval hn hR hp hpn q_hat m
      let IL := Ioo 0 Tstar
      let IR := Ioo Tstar R
      ∃ (hT : Tstar ∈ Ioo 0 R) (hE_T : E_hat Tstar = 0) (ε a b : ℝ) (U U' : ℝ → ℝ)
        (hU : MemLp U (twoMulConjExp p) (radialMeasure n R)),
        (ε = -1 ∨ ε = 1) ∧ 0 < a ∧ 0 < b ∧
        (∀ r ∈ IL, U r = a ^ (1 / (2 * conjugateExp p.toReal - 2)) * E_hat r ∧
          U' r = a ^ (1 / (2 * conjugateExp p.toReal - 2)) * E_hat' r) ∧
        (∀ r ∈ IR, U r = b ^ (1 / (2 * conjugateExp p.toReal - 2)) * E_hat r ∧
          U' r = b ^ (1 / (2 * conjugateExp p.toReal - 2)) * E_hat' r) ∧
        (∀ᵐ r, r ∈ IL →
          q_hat r - q₀ r = ε * a * |E_hat r| ^ (2 * conjugateExp p.toReal - 2) ∧
          q_hat r = q₀ r + ε * |U r| ^ (2 * conjugateExp p.toReal - 2)) ∧
        (∀ᵐ r, r ∈ IR →
          q_hat r - q₀ r = -(ε * b * |E_hat r| ^ (2 * conjugateExp p.toReal - 2)) ∧
          q_hat r = q₀ r - ε * |U r| ^ (2 * conjugateExp p.toReal - 2)) ∧
        (∀ r ∈ IL, HasDerivAt U (U' r) r) ∧
        (∀ᵐ r, r ∈ IL → HasDerivAt (fun s ↦ radialWeight n s * U' s)
          (radialWeight n r * ((q₀ r - lam_hat) * U r +
            ε * |U r| ^ (2 * conjugateExp p.toReal - 2) * U r)) r) ∧
        IsLocalW11On U' (radialCriticalAccel n p.toReal lam_hat ε q₀ U U') IL ∧
        (∀ q₀_fn q₀' : ℝ → ℝ, (∀ᵐ r, r ∈ IL → q₀ r = q₀_fn r) →
          IsLocalW11On q₀_fn q₀' IL →
          IsRadialCriticalSolOn n p.toReal lam_hat ε q₀_fn q₀' IL U U') ∧
        (∀ r ∈ IR, HasDerivAt U (U' r) r) ∧
        (∀ᵐ r, r ∈ IR → HasDerivAt (fun s ↦ radialWeight n s * U' s)
          (radialWeight n r * ((q₀ r - lam_hat) * U r -
            ε * |U r| ^ (2 * conjugateExp p.toReal - 2) * U r)) r) ∧
        IsLocalW11On U' (radialCriticalAccel n p.toReal lam_hat (-ε) q₀ U U') IR ∧
        (∀ q₀_fn q₀' : ℝ → ℝ, (∀ᵐ r, r ∈ IR → q₀ r = q₀_fn r) →
          IsLocalW11On q₀_fn q₀' IR →
          IsRadialCriticalSolOn n p.toReal lam_hat (-ε) q₀_fn q₀' IR U U') ∧
        Tendsto (fun r ↦ radialWeight n r * U' r) (𝓝[>] 0) (𝓝 0) ∧
        U Tstar = 0 ∧ U R = 0 ∧
        ∫ r in IL, U r ^ 2 * radialWeight n r = ∫ r in IR, U r ^ 2 * radialWeight n r ∧
        ‖q_hat - q₀‖ = ‖hU.toLp U‖ ^ (2 / (p.toReal - 1)) ∧
        (∀ c : ℝ, q₀ = Lp.const p (radialMeasure n R) c →
          IsRadialCriticalSolOn n p.toReal lam_hat ε (fun _ ↦ c) (fun _ ↦ 0) IL U U' ∧
          IsRadialCriticalSolOn n p.toReal lam_hat (-ε) (fun _ ↦ c) (fun _ ↦ 0) IR U U' ∧
          StrictAntiOn (radialEnergy p.toReal lam_hat ε (fun _ ↦ c) U U') IL ∧
          StrictAntiOn (radialEnergy p.toReal lam_hat (-ε) (fun _ ↦ c) U U') IR)) ∧
    ((∀ {lam η s t : ℝ} {q₀f q₀' U U' : ℝ → ℝ} {I : Set ℝ},
        IsRadialCriticalSolOn n p.toReal lam η q₀f q₀' I U U' → uIcc s t ⊆ I →
        ∫ r in s..t, (-(((n : ℝ) - 1) / r) * U' r ^ 2 - (1 / 2 : ℝ) * q₀' r * U r ^ 2) =
          radialEnergy p.toReal lam η q₀f U U' t - radialEnergy p.toReal lam η q₀f U U' s) ∧
      (∀ {lam η c a b : ℝ} {U U' : ℝ → ℝ},
        IsRadialCriticalSolOn n p.toReal lam η (fun _ ↦ c) (fun _ ↦ 0) (Ioo a b) U U' →
        (∃ r₁ ∈ Ioo a b, ∃ r₂ ∈ Ioo a b, U r₁ ≠ U r₂) →
        StrictAntiOn (radialEnergy p.toReal lam η (fun _ ↦ c) U U') (Ioo a b))) := by
  have hp_gt : 1 < p.toReal := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  refine ⟨fun {m} hm {tau} htau ↦ exists_minimizer_fullNodalLevelSet hn hm hR hp hpn htau q₀,
    fun {m} j {Tstar} hT ↦ exists_minimizer_singleNodalLevelSet hn hR hp hpn j hT q₀,
    fun {m} hm {tau} {q_hat} hmem hne hmin ↦ thm_EL_full hn hm hR hp hpn hmem hne hmin,
    fun {m} j {Tstar} {q_hat} hmem hne hmin ↦ ?_,
    ⟨fun hsol hsub ↦ hsol.integral_energy_balance hp_gt hsub,
      fun hsol hnc ↦ hsol.strictAntiOn_radialEnergy (by omega) hp_gt hnc⟩⟩
  obtain ⟨hT, hE_T, ε, a, b, U, U', hε, ha, hb, hUL, hUR, hrecL, hrecR,
      hL_deriv, hL_wderiv, hL_w11, hL_sol, hR_deriv, hR_wderiv, hR_w11, hR_sol,
      hbd, hUT, hUR0, _, _, _, hmass, hU⟩ :=
    thm_single_critical hn hR hp hpn j hmem hne hmin
  let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
  let _ : Fact (1 ≤ (twoMulConjExp p : ℝ≥0∞)) :=
    ⟨by exact_mod_cast (le_trans one_le_two (two_le_twoMulConjExp hn hp hpn))⟩
  have hnorm_id := norm_sub_eq_of_singleCritical_recovery hn hp hpn hε
    (hrecL.mono fun r hr hrI ↦ (hr hrI).2) (hrecR.mono fun r hr hrI ↦ (hr hrI).2) hU
  refine ⟨hT, hE_T, ε, a, b, U, U', hU, hε, ha, hb, hUL, hUR, hrecL, hrecR,
    hL_deriv, hL_wderiv, hL_w11, hL_sol, hR_deriv, hR_wderiv, hR_w11, hR_sol,
    hbd, hUT, hUR0, hmass, hnorm_id.2, fun c hc ↦ ?_⟩
  have hc_ae : ∀ᵐ r : ℝ ∂volume, r ∈ Ioo 0 R → q₀ r = c := by
    rw [hc]
    exact ae_radialMeasure_iff.mp (Lp.coeFn_const p (radialMeasure n R) c)
  have hc_L : ∀ᵐ r : ℝ ∂volume, r ∈ Ioo 0 Tstar → q₀ r = (fun _ ↦ c) r :=
    hc_ae.mono fun r hr hrI ↦ hr ⟨hrI.1, hrI.2.trans hT.2⟩
  have hc_R : ∀ᵐ r : ℝ ∂volume, r ∈ Ioo Tstar R → q₀ r = (fun _ ↦ c) r :=
    hc_ae.mono fun r hr hrI ↦ hr ⟨hT.1.trans hrI.1, hrI.2⟩
  have hL_const := hL_sol (fun _ ↦ c) (fun _ ↦ 0) hc_L (isLocalW11On_const c (Ioo 0 Tstar))
  have hR_const := hR_sol (fun _ ↦ c) (fun _ ↦ 0) hc_R (isLocalW11On_const c (Ioo Tstar R))
  have hT_eq : Tstar = nodalRadius hn hR hp hpn q_hat m j :=
    ((mem_singleNodalLevelSet_iff hn hR hp hpn).mp hmem).symm
  have hncL := exists_ne_of_left_nodal_interval hn hR hp hpn j
    (Real.rpow_pos_of_pos ha _) hT_eq fun r hr ↦ (hUL r hr).1
  have hncR := exists_ne_of_right_nodal_interval hn hR hp hpn j
    (Real.rpow_pos_of_pos hb _) hT_eq fun r hr ↦ (hUR r hr).1
  exact ⟨hL_const, hR_const, hL_const.strictAntiOn_radialEnergy (by omega) hp_gt hncL,
    hR_const.strictAntiOn_radialEnergy (by omega) hp_gt hncR⟩

end VariationalSelectionMain

/-! ### 4. Benchmark Rigidity and Spectral Matching -/

section BenchmarkMatchingMain

/-- **Benchmark rigidity & spectral matching**:
for `n ≥ 2`, `R > 0`, `p > n / 2` (`p ≠ ∞`), and constant benchmark `q₀ ≡ c` with node
`T_c = T_{1,2}(c)`:
- `(i)` Constant potential `c` is the unique global minimizer iff `T^* = T_c`; for `T^* ≠ T_c` in
  `(0, R)`, `d_c(T^*) > 0` and every minimizer is nonconstant, while `S_{1,2}(T^*)` is
  shift-invariant and infinite.
- `(ii)` For arbitrary `p > n / 2`, any sequence of global minimizers as `T_j → T_c` (`T_j ≠ T_c`)
  obeys `d_c(T_j) = |T_j - T_c| / ‖G‖_{p†,w} + o(|T_j - T_c|)` and first-order profile
  convergence `(T_j - T_c)⁻¹ (q_j - c) → Θ` in `L^p_w(0, R)`.
- `(iii)` In the Hilbert regime `p = 2`, `n ∈ {2, 3}`, `BenchmarkC2Hypothesis`
  and `prop:C2-sufficient` hold unconditionally, yielding near-benchmark uniqueness and quadratic
  remainder `O(|T^* - T_c|²)` in `L²_w(0, R)` as well as uniqueness of the matched value and
  glued extremal.
- `(iv)` In the Hilbert benchmark regime, both the multi-node (`thm:multi-node-matching`) and
  single-node (`prop:spectral-matching`) distance problems reduce to principal-eigenvalue spectral
  matching functionals, yielding exact uniqueness/multiplicity criteria
  (`cor:matching-criterion`, `cor:strict-matching`). -/
theorem thm_benchmark_matching_main {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (c : ℝ) :
    let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
    let T_c := benchmarkNode hn hR hp hpn
    let cLp := Lp.const p (radialMeasure n R) c
    let G := benchmarkDualGrad hn hR hp hpn c
    let Θ := benchmarkExtremal hn hR hp hpn c
    (∀ Tstar : ℝ,
      let S := singleNodalLevelSet hn hR hp hpn 2 ⟨0, by norm_num⟩ Tstar
      (Tstar = T_c →
        benchmarkDist hn hR hp hpn c Tstar = 0 ∧
        (∃! q : Lp ℝ p (radialMeasure n R),
          q ∈ S ∧ IsMinOn (fun x ↦ ‖x - cLp‖) S q) ∧
        cLp ∈ S ∧ IsMinOn (fun x ↦ ‖x - cLp‖) S cLp) ∧
      (Tstar ∈ Ioo 0 R → Tstar ≠ T_c →
        0 < benchmarkDist hn hR hp hpn c Tstar ∧
        (∃ q_hat ∈ S, IsMinOn (fun x ↦ ‖x - cLp‖) S q_hat) ∧
        (∀ q_hat ∈ S, IsMinOn (fun x ↦ ‖x - cLp‖) S q_hat →
          ∀ a : ℝ, q_hat ≠ Lp.const p (radialMeasure n R) a)) ∧
      (Tstar ∈ Ioo 0 R →
        (∀ q ∈ S, ∀ a : ℝ, q + Lp.const p (radialMeasure n R) a ∈ S) ∧ S.Infinite)) ∧
    (∀ {T_seq : ℕ → ℝ} {q_seq : ℕ → Lp ℝ p (radialMeasure n R)},
      Tendsto T_seq atTop (𝓝 T_c) →
      (∀ j, T_seq j ≠ T_c) →
      (∀ j, q_seq j ∈ singleNodalLevelSet hn hR hp hpn 2 ⟨0, by norm_num⟩ (T_seq j)) →
      (∀ j, IsMinOn (fun q ↦ ‖q - cLp‖)
        (singleNodalLevelSet hn hR hp hpn 2 ⟨0, by norm_num⟩ (T_seq j)) (q_seq j)) →
      Tendsto (fun j ↦ (benchmarkDist hn hR hp hpn c (T_seq j) - |T_seq j - T_c| / ‖G‖) /
          |T_seq j - T_c|) atTop (𝓝 0) ∧
        Tendsto (fun j ↦ (T_seq j - T_c)⁻¹ • (q_seq j - cLp)) atTop (𝓝 Θ)) ∧
    (∀ hpn2 : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal,
      let T_c2 := benchmarkNode hn hR ENNReal.ofNat_ne_top hpn2
      let cLp2 := Lp.const 2 (radialMeasure n R) c
      let g := conjTwoToTwo n R (benchmarkDualGrad hn hR ENNReal.ofNat_ne_top hpn2 c)
      BenchmarkC2Hypothesis hn hR hpn2 c ∧
      (∃ η > 0, ∃ C > 0, 0 < T_c2 - η ∧ T_c2 + η < R ∧
        ∀ Tstar : ℝ, |Tstar - T_c2| < η →
          Tstar ∈ Ioo 0 R ∧
          (∃! q_T : Lp ℝ 2 (radialMeasure n R),
            q_T ∈ singleNodalLevelSet hn hR ENNReal.ofNat_ne_top hpn2 2 ⟨0, by norm_num⟩ Tstar ∧
            IsMinOn (fun x ↦ (1 / 2 : ℝ) * ‖x - cLp2‖ ^ 2)
              (singleNodalLevelSet hn hR ENNReal.ofNat_ne_top hpn2 2 ⟨0, by norm_num⟩ Tstar)
              q_T) ∧
          (∃! q_T : Lp ℝ 2 (radialMeasure n R),
            q_T ∈ singleNodalLevelSet hn hR ENNReal.ofNat_ne_top hpn2 2 ⟨0, by norm_num⟩ Tstar ∧
            IsMinOn (fun x ↦ ‖x - cLp2‖)
              (singleNodalLevelSet hn hR ENNReal.ofNat_ne_top hpn2 2 ⟨0, by norm_num⟩ Tstar)
              q_T) ∧
          (∀ q_T : Lp ℝ 2 (radialMeasure n R),
            q_T ∈ singleNodalLevelSet hn hR ENNReal.ofNat_ne_top hpn2 2 ⟨0, by norm_num⟩ Tstar →
            IsMinOn (fun x ↦ (1 / 2 : ℝ) * ‖x - cLp2‖ ^ 2)
              (singleNodalLevelSet hn hR ENNReal.ofNat_ne_top hpn2 2 ⟨0, by norm_num⟩ Tstar) q_T →
            ‖q_T - (cLp2 + ((Tstar - T_c2) / ‖g‖ ^ 2) • g)‖ ≤ C * |Tstar - T_c2| ^ 2)) ∧
      (∃ η > 0, 0 < T_c2 - η ∧ T_c2 + η < R ∧
        ∀ (T : ℝ), 0 < |T - T_c2| → |T - T_c2| < η →
          ∀ (hT0 : 0 < T) (hTR : T < R),
            (∃! tau : ℝ, IsMinOn (matchingFunctional hn hpn2 c hT0 hTR) Set.univ tau) ∧
            (∀ (tau : ℝ) (qL : Lp ℝ 2 (radialMeasure n T))
              (qR : Lp ℝ 2 (radialMeasureOn n T R)),
              IsMinOn (matchingFunctional hn hpn2 c hT0 hTR) Set.univ tau →
              qL ∈ leftEigLevelSet hn hT0 ENNReal.ofNat_ne_top hpn2 tau →
              IsMinOn (fun q ↦ ‖q - Lp.const 2 (radialMeasure n T) c‖)
                (leftEigLevelSet hn hT0 ENNReal.ofNat_ne_top hpn2 tau) qL →
              qR ∈ annulusEigLevelSet (p := 2) n hT0 hTR tau →
              IsMinOn (fun q ↦ ‖q - Lp.const 2 (radialMeasureOn n T R) c‖)
                (annulusEigLevelSet (p := 2) n hT0 hTR tau) qR →
              twoPiecePot hT0 hTR qL qR ∈
                singleNodalLevelSet hn hR ENNReal.ofNat_ne_top hpn2 2 ⟨0, by norm_num⟩ T ∧
              IsMinOn (fun x ↦ ‖x - cLp2‖)
                (singleNodalLevelSet hn hR ENNReal.ofNat_ne_top hpn2 2 ⟨0, by norm_num⟩ T)
                (twoPiecePot hT0 hTR qL qR) ∧
              (∀ q_T : Lp ℝ 2 (radialMeasure n R),
                q_T ∈ singleNodalLevelSet hn hR ENNReal.ofNat_ne_top hpn2 2 ⟨0, by norm_num⟩ T →
                IsMinOn (fun x ↦ ‖x - cLp2‖)
                  (singleNodalLevelSet hn hR ENNReal.ofNat_ne_top hpn2 2 ⟨0, by norm_num⟩ T) q_T →
                twoPiecePot hT0 hTR qL qR = q_T)))) ∧
    (∀ hpn2 : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal,
      (∀ {m : ℕ} (hm : 2 ≤ m) {τ : Fin (m - 1) → ℝ} (hτ : τ ∈ admissibleNodalSet R (m - 1)),
        sInf {r : ℝ | ∃ q : Lp ℝ 2 (radialMeasure n R),
            nodalVec hn hR ENNReal.ofNat_ne_top hpn2 q m = τ ∧
            r = ‖q - Lp.const 2 (radialMeasure n R) c‖ ^ 2} =
          ⨅ σ : ℝ, (leftEigMinDist hn (nodalPartitionExt_one_pos (by omega) hR hτ)
              ENNReal.ofNat_ne_top hpn2 c σ ^ 2 +
            ∑ k : Fin (m - 1), annulusEigMinDist (p := 2) n
              (nodalPartitionExt_pos (by omega) hR hτ k)
              (nodalPartitionExt_lt (by omega) hR hτ k) c σ ^ 2)) ∧
      (∀ {T : ℝ} (hT0 : 0 < T) (hTR : T < R),
        (∀ q : Lp ℝ 2 (radialMeasure n R),
          nodalRadius hn (hT0.trans hTR) ENNReal.ofNat_ne_top hpn2 q 2 ⟨0, Nat.zero_lt_one⟩ = T ↔
            radialFirstEig hn hT0 ENNReal.ofNat_ne_top hpn2 (radialRestrictMeasure hTR.le q) =
              annulusFirstEig hT0 hTR (radialRestrictLp hT0.le le_rfl q)) ∧
        sInf {r : ℝ | ∃ q : Lp ℝ 2 (radialMeasure n R),
            nodalRadius hn (hT0.trans hTR) ENNReal.ofNat_ne_top hpn2 q 2 ⟨0, Nat.zero_lt_one⟩ =
              T ∧ r = ‖q - Lp.const 2 (radialMeasure n R) c‖ ^ 2} =
          ⨅ τ : ℝ, matchingFunctional hn hpn2 c hT0 hTR τ ∧
        ((∀ τ : ℝ, IsMinOn (matchingFunctional hn hpn2 c hT0 hTR) Set.univ τ →
              (∃! qL : Lp ℝ 2 (radialMeasure n T),
                qL ∈ leftEigLevelSet hn hT0 ENNReal.ofNat_ne_top hpn2 τ ∧
                IsMinOn (fun q ↦ ‖q - Lp.const 2 (radialMeasure n T) c‖)
                  (leftEigLevelSet hn hT0 ENNReal.ofNat_ne_top hpn2 τ) qL) ∧
              (∃! qR : Lp ℝ 2 (radialMeasureOn n T R),
                qR ∈ annulusEigLevelSet (p := 2) n hT0 hTR τ ∧
                IsMinOn (fun q ↦ ‖q - Lp.const 2 (radialMeasureOn n T R) c‖)
                  (annulusEigLevelSet (p := 2) n hT0 hTR τ) qR)) →
          (∃! τ : ℝ, IsMinOn (matchingFunctional hn hpn2 c hT0 hTR) Set.univ τ) →
          ∃! q : Lp ℝ 2 (radialMeasure n R), q ∈ nodalTwoLevelSet hn hpn2 hT0 hTR ∧
            IsMinOn (fun x ↦ ‖x - Lp.const 2 (radialMeasure n R) c‖)
              (nodalTwoLevelSet hn hpn2 hT0 hTR) q) ∧
        (((∃ τ₀ τ₁ : ℝ, τ₀ ≠ τ₁ ∧
              IsMinOn (matchingFunctional hn hpn2 c hT0 hTR) Set.univ τ₀ ∧
              IsMinOn (matchingFunctional hn hpn2 c hT0 hTR) Set.univ τ₁) ∨
            (∃ τ : ℝ, IsMinOn (matchingFunctional hn hpn2 c hT0 hTR) Set.univ τ ∧
              ((∃ qL₁ qL₂ : Lp ℝ 2 (radialMeasure n T), qL₁ ≠ qL₂ ∧
                  qL₁ ∈ leftEigLevelSet hn hT0 ENNReal.ofNat_ne_top hpn2 τ ∧
                  IsMinOn (fun q ↦ ‖q - Lp.const 2 (radialMeasure n T) c‖)
                    (leftEigLevelSet hn hT0 ENNReal.ofNat_ne_top hpn2 τ) qL₁ ∧
                  qL₂ ∈ leftEigLevelSet hn hT0 ENNReal.ofNat_ne_top hpn2 τ ∧
                  IsMinOn (fun q ↦ ‖q - Lp.const 2 (radialMeasure n T) c‖)
                    (leftEigLevelSet hn hT0 ENNReal.ofNat_ne_top hpn2 τ) qL₂) ∨
               (∃ qR₁ qR₂ : Lp ℝ 2 (radialMeasureOn n T R), qR₁ ≠ qR₂ ∧
                  qR₁ ∈ annulusEigLevelSet (p := 2) n hT0 hTR τ ∧
                  IsMinOn (fun q ↦ ‖q - Lp.const 2 (radialMeasureOn n T R) c‖)
                    (annulusEigLevelSet (p := 2) n hT0 hTR τ) qR₁ ∧
                  qR₂ ∈ annulusEigLevelSet (p := 2) n hT0 hTR τ ∧
                  IsMinOn (fun q ↦ ‖q - Lp.const 2 (radialMeasureOn n T R) c‖)
                    (annulusEigLevelSet (p := 2) n hT0 hTR τ) qR₂)))) →
          ∃ q₁ q₂ : Lp ℝ 2 (radialMeasure n R), q₁ ≠ q₂ ∧ q₁ ∈ nodalTwoLevelSet hn hpn2 hT0 hTR ∧
            IsMinOn (fun q ↦ ‖q - Lp.const 2 (radialMeasure n R) c‖)
              (nodalTwoLevelSet hn hpn2 hT0 hTR) q₁ ∧ q₂ ∈ nodalTwoLevelSet hn hpn2 hT0 hTR ∧
            IsMinOn (fun q ↦ ‖q - Lp.const 2 (radialMeasure n R) c‖)
              (nodalTwoLevelSet hn hpn2 hT0 hTR) q₂))) := by
  let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
  refine ⟨fun Tstar ↦ ?_, fun hT_tend hT_ne hq_mem hq_min ↦
      thm_banach_first_order hn hR hp hpn c hT_tend hT_ne hq_mem hq_min,
    fun hpn2 ↦ ⟨benchmarkC2Hypothesis_holds hn hR hpn2 c,
      thm_near_global_unique_unconditional hn hR hpn2 c,
      thm_near_matching_unique_unconditional hn hR hpn2 c⟩,
    fun hpn2 ↦ ⟨fun {m} hm {τ} hτ ↦ sInf_norm_sub_sq_nodalVec_eq_iInf_sum hn hm hR hpn2 c hτ,
      fun {T} hT0 hTR ↦ ⟨fun q ↦ nodalRadius_two_eq_iff_principalEigs_eq hn hT0 hTR hpn2 q,
        sInf_norm_sub_sq_nodalRadius_two_eq hn hT0 hTR hpn2 c,
        fun hOneSided hM_uniq ↦ cor_matching_criterion_unique hn hT0 hTR hpn2 c hOneSided hM_uniq,
        fun hmult ↦ cor_matching_criterion_multiplicity hn hT0 hTR hpn2 c hmult⟩⟩⟩
  obtain ⟨h1, h2, h3⟩ := thm_benchmark hn hR hp hpn c Tstar
  exact ⟨h1, fun hT hne ↦ let ⟨hd, hex, hall⟩ := h2 hT hne
      ⟨hd, hex, fun q hmem hmin ↦ (hall q hmem hmin).1⟩, h3⟩

end BenchmarkMatchingMain

/-! ### 5. Concrete Intended-Domain Non-Vacuity Witnesses -/

section IntendedDomainWitnesses

/-- **Concrete Hilbert-regime intended-domain witness (`n = 3`, `R = 1`, `p = 2`, `c = 0`)**:
simultaneously inhabits the PDE formulation (`thm_PDE_formulation`), constraint geometry,
benchmark zero-distance vs positive-distance nonconstant minimizer (`T^* = T_0 / 2 ≠ T_0`),
single-node Euler--Lagrange and norm identity (`‖q_hat‖ = ‖U‖_{4,w}^2`), unconditional strict
radial energy dissipation on `(0, T^*)` and `(T^*, 1)`, near-benchmark uniqueness, and the
spectral-matching witness. -/
theorem witness_hilbert_ball_3d :
    let hn : 2 ≤ (3 : ℕ) := by norm_num
    let hR : 0 < (1 : ℝ) := by norm_num
    let hp : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
    let hpn : ((3 : ℕ) : ℝ) / 2 < (2 : ℝ≥0∞).toReal := by norm_num
    let T₀ := benchmarkNode hn hR hp hpn
    let Tstar := T₀ / 2
    T₀ ∈ Ioo 0 1 ∧ Tstar ∈ Ioo 0 1 ∧ Tstar ≠ T₀ ∧
    benchmarkDist hn hR hp hpn 0 T₀ = 0 ∧
    0 < benchmarkDist hn hR hp hpn 0 Tstar ∧
    (∃ (q_hat : Lp ℝ 2 (radialMeasure 3 1)),
      q_hat ∈ singleNodalLevelSet hn hR hp hpn 2 ⟨0, by norm_num⟩ Tstar ∧
      q_hat ≠ 0 ∧
      IsMinOn (fun q ↦ ‖q - 0‖)
        (singleNodalLevelSet hn hR hp hpn 2 ⟨0, by norm_num⟩ Tstar) q_hat ∧
      radialLpEmbed 3 1 2 (by omega) q_hat ∈ radialLpSubspace 3 1 2 ∧
      ‖radialLpEmbed 3 1 2 (by omega) q_hat‖ = Real.sqrt (sphereArea 3) * ‖q_hat‖ ∧
      0 < ‖radialLpEmbed 3 1 2 (by omega) q_hat‖ ∧
      ∃ (ε : ℝ) (U U' : ℝ → ℝ) (hU : MemLp U (twoMulConjExp 2) (radialMeasure 3 1)),
        (ε = -1 ∨ ε = 1) ∧
        IsRadialCriticalSolOn 3 2 (radialEigval hn hR hp hpn q_hat 2) ε
          (fun _ ↦ 0) (fun _ ↦ 0) (Ioo 0 Tstar) U U' ∧
        IsRadialCriticalSolOn 3 2 (radialEigval hn hR hp hpn q_hat 2) (-ε)
          (fun _ ↦ 0) (fun _ ↦ 0) (Ioo Tstar 1) U U' ∧
        StrictAntiOn
          (radialEnergy 2 (radialEigval hn hR hp hpn q_hat 2) ε (fun _ ↦ 0) U U') (Ioo 0 Tstar) ∧
        StrictAntiOn
          (radialEnergy 2 (radialEigval hn hR hp hpn q_hat 2) (-ε) (fun _ ↦ 0) U U') (Ioo Tstar 1) ∧
        ‖q_hat‖ = ‖hU.toLp U‖ ^ 2) ∧
    (∃ (η : ℝ), 0 < η ∧ 0 < T₀ - η ∧ T₀ + η < 1 ∧
      ∀ T ∈ Ioo (T₀ - η) (T₀ + η),
        ∃! q_T : Lp ℝ 2 (radialMeasure 3 1),
          q_T ∈ singleNodalLevelSet hn hR hp hpn 2 ⟨0, by norm_num⟩ T ∧
          IsMinOn (fun x ↦ ‖x - 0‖)
            (singleNodalLevelSet hn hR hp hpn 2 ⟨0, by norm_num⟩ T) q_T) := by
  have hn : 2 ≤ (3 : ℕ) := by norm_num
  have hR : 0 < (1 : ℝ) := by norm_num
  have hp : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  have hpn : ((3 : ℕ) : ℝ) / 2 < (2 : ℝ≥0∞).toReal := by norm_num
  let T₀ := benchmarkNode hn hR hp hpn
  let Tstar := T₀ / 2
  have hT₀ : T₀ ∈ Ioo 0 1 := benchmarkNode_mem_Ioo hn hR hp hpn
  have hTstar : Tstar ∈ Ioo 0 1 := ⟨half_pos hT₀.1, (half_lt_self hT₀.1).trans hT₀.2⟩
  have hTne : Tstar ≠ T₀ := (half_lt_self hT₀.1).ne
  obtain ⟨hbench, _, hhilb, _⟩ := thm_benchmark_matching_main hn hR hp hpn 0
  have h0_eq : Lp.const 2 (radialMeasure 3 1) (0 : ℝ) = 0 := map_zero _
  have hd0 : benchmarkDist hn hR hp hpn 0 T₀ = 0 := (hbench T₀).1 rfl |>.1
  obtain ⟨hdist_pos, ⟨q_hat, hmem, hmin⟩, hnonconst⟩ := (hbench Tstar).2.1 hTstar hTne
  have hq_ne : q_hat ≠ 0 := h0_eq ▸ (hnonconst q_hat hmem hmin 0)
  have hmin0 : IsMinOn (fun q ↦ ‖q - 0‖)
      (singleNodalLevelSet hn hR hp hpn 2 ⟨0, by norm_num⟩ Tstar) q_hat := by
    simpa only [h0_eq] using hmin
  obtain ⟨hpde1, _, _, _⟩ := thm_PDE_formulation hn hR hp hpn q_hat
  have hpde_norm : ‖radialLpEmbed 3 1 2 (by omega) q_hat‖ =
      Real.sqrt (sphereArea 3) * ‖q_hat‖ := by
    simpa only [map_zero, sub_zero, ENNReal.toReal_ofNat 2, ← Real.sqrt_eq_rpow] using
      hpde1.2.2.2 0
  have hpde_pos : 0 < ‖radialLpEmbed 3 1 2 (by omega) q_hat‖ := by
    rw [hpde_norm]
    exact mul_pos (Real.sqrt_pos.mpr (sphereArea_pos (by omega)))
      (norm_pos_iff.mpr hq_ne)
  obtain ⟨_, _, _, hsingle, _⟩ := thm_variational_selection_main hn hR hp hpn (0 : Lp ℝ 2 _)
  obtain ⟨_, _, ε, _, _, U, U', hU, hε, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hnorm_id, hconst⟩ :=
    hsingle ⟨0, by norm_num⟩ hmem hq_ne hmin0
  obtain ⟨hL_sol, hR_sol, hL_anti, hR_anti⟩ := hconst 0 h0_eq.symm
  have hp_val : (2 : ℝ≥0∞).toReal = 2 := ENNReal.toReal_ofNat 2
  have hnorm_sq : ‖q_hat‖ = ‖hU.toLp U‖ ^ 2 := by
    rw [sub_zero, hp_val] at hnorm_id
    simpa [show (2 : ℝ) / (2 - 1) = (2 : ℝ) by norm_num] using hnorm_id
  have hL_sol' : IsRadialCriticalSolOn 3 2 (radialEigval hn hR hp hpn q_hat 2) ε
      (fun _ ↦ 0) (fun _ ↦ 0) (Ioo 0 Tstar) U U' := by simpa only [hp_val] using hL_sol
  have hR_sol' : IsRadialCriticalSolOn 3 2 (radialEigval hn hR hp hpn q_hat 2) (-ε)
      (fun _ ↦ 0) (fun _ ↦ 0) (Ioo Tstar 1) U U' := by simpa only [hp_val] using hR_sol
  have hL_anti' : StrictAntiOn
      (radialEnergy 2 (radialEigval hn hR hp hpn q_hat 2) ε (fun _ ↦ 0) U U') (Ioo 0 Tstar) := by
    simpa only [hp_val] using hL_anti
  have hR_anti' : StrictAntiOn
      (radialEnergy 2 (radialEigval hn hR hp hpn q_hat 2) (-ε) (fun _ ↦ 0) U U') (Ioo Tstar 1) := by
    simpa only [hp_val] using hR_anti
  obtain ⟨_, ⟨η, hη, _, _, hlow, hhigh, hnear⟩, _⟩ := hhilb hpn
  refine ⟨hT₀, hTstar, hTne, hd0, hdist_pos,
    ⟨q_hat, hmem, hq_ne, hmin0, hpde1.1, hpde_norm, hpde_pos,
      ε, U, U', hU, hε, hL_sol', hR_sol', hL_anti', hR_anti', hnorm_sq⟩,
    η, hη, hlow, hhigh, fun T hT ↦ ?_⟩
  have habs : |T - T₀| < η := abs_lt.mpr ⟨by linarith [hT.1], by linarith [hT.2]⟩
  simpa only [h0_eq] using (hnear T habs).2.2.1

/-- **Concrete Banach-regime intended-domain witness (`n = 2`, `R = 2`, `p = 3`, `m = 3`)**:
inhabits `admissibleNodalSet 2 2` via `τ = (1/2, 1)`, piecewise-constant `L^∞` realization in
`fullNodalLevelSet`, codimension-2 `C¹` submanifold geometry, infinite-dimensional local
non-uniqueness at regular points, full-vector variational minimizer existence around `q₀ ≡ 1`,
and nontrivial single-node energy dissipation for `p = 3 > 2 / 2`. -/
theorem witness_banach_2d :
    let hn : 2 ≤ (2 : ℕ) := by norm_num
    let hR : 0 < (2 : ℝ) := by norm_num
    let hp : (3 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
    let hpn : ((2 : ℕ) : ℝ) / 2 < (3 : ℝ≥0∞).toReal := by norm_num
    let _ : Fact (1 ≤ (3 : ℝ≥0∞)) := fact_one_le_of_nat_div_two_lt hn hp hpn
    let tau : Fin (3 - 1) → ℝ := ![1 / 2, 1]
    let q₀ : Lp ℝ 3 (radialMeasure 2 2) := Lp.const 3 (radialMeasure 2 2) 1
    let I : Fin (3 - 1) → Σ m : ℕ, Fin (m - 1) := fun j ↦ ⟨3, j⟩
    tau ∈ admissibleNodalSet 2 (3 - 1) ∧
    (∃ q_τ ∈ fullNodalLevelSet hn hR hp hpn 3 tau,
      MemLp (q_τ : ℝ → ℝ) ∞ (radialMeasure 2 2) ∧
      Module.finrank ℝ (Lp ℝ 3 (radialMeasure 2 2) ⧸
        (fderiv ℝ (fun q ↦ nodalVec hn hR hp hpn q 3) q_τ).ker) = 2 ∧
      IsRegularNodalPoint hn hR hp hpn I q_τ ∧
      ¬ FiniteDimensional ℝ (fderiv ℝ (finiteNodalMap hn hR hp hpn I) q_τ).ker ∧
      (∀ U ∈ 𝓝 q_τ, (U ∩ finiteNodalLevelSet hn hR hp hpn I tau).Infinite)) ∧
    (∃ q_hat ∈ fullNodalLevelSet hn hR hp hpn 3 tau,
      IsMinOn (fun q ↦ ‖q - q₀‖) (fullNodalLevelSet hn hR hp hpn 3 tau) q_hat) ∧
    (let Tstar := benchmarkNode hn hR hp hpn / 2
     ∃ q_s ∈ singleNodalLevelSet hn hR hp hpn 2 ⟨0, by norm_num⟩ Tstar,
      q_s ≠ 0 ∧
      ∃ (ε : ℝ) (U U' : ℝ → ℝ) (hU : MemLp U (twoMulConjExp 3) (radialMeasure 2 2)),
        (ε = -1 ∨ ε = 1) ∧
        StrictAntiOn
          (radialEnergy 3 (radialEigval hn hR hp hpn q_s 2) ε (fun _ ↦ 0) U U') (Ioo 0 Tstar) ∧
        ‖q_s‖ = ‖hU.toLp U‖) := by
  have hn : 2 ≤ (2 : ℕ) := by norm_num
  have hR : 0 < (2 : ℝ) := by norm_num
  have hp : (3 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  have hpn : ((2 : ℕ) : ℝ) / 2 < (3 : ℝ≥0∞).toReal := by norm_num
  let _ : Fact (1 ≤ (3 : ℝ≥0∞)) := fact_one_le_of_nat_div_two_lt hn hp hpn
  let tau : Fin (3 - 1) → ℝ := ![1 / 2, 1]
  let q₀ : Lp ℝ 3 (radialMeasure 2 2) := Lp.const 3 (radialMeasure 2 2) 1
  let I : Fin (3 - 1) → Σ m : ℕ, Fin (m - 1) := fun j ↦ ⟨3, j⟩
  have htau : tau ∈ admissibleNodalSet 2 (3 - 1) := by
    rw [mem_admissibleNodalSet_iff]
    refine ⟨fun i j hij ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp at hij
      norm_num [tau]
    · fin_cases j <;> norm_num [tau]
  obtain ⟨_, ⟨hreal, _⟩, ⟨hman_full, _⟩, ⟨_, hloc⟩⟩ := thm_constraint_geometry_main hn hR hp hpn
  obtain ⟨⟨_, q_τ, _, _, hqτ_inf, _, _, hqτ_mem⟩, _⟩ := hreal (by norm_num : 2 ≤ 3) htau
  obtain ⟨hfinrank, _⟩ := hman_full (by norm_num : 2 ≤ 3) htau hqτ_mem
  have hmap_eq : finiteNodalMap hn hR hp hpn I = fun q ↦ nodalVec hn hR hp hpn q 3 := by
    ext q j; simp [I]
  have hreg : IsRegularNodalPoint hn hR hp hpn I q_τ := by
    rw [isRegularNodalPoint_iff, hmap_eq]
    exact surjective_fderiv_nodalVec hn hR hp hpn q_τ 3
  have hqτ_mem' : q_τ ∈ finiteNodalLevelSet hn hR hp hpn I tau := by
    rw [mem_finiteNodalLevelSet_iff, hmap_eq]
    exact (mem_fullNodalLevelSet_iff hn hR hp hpn).mp hqτ_mem
  obtain ⟨_, hnotfin, _, hinf, _⟩ := hloc I hqτ_mem' hreg
  obtain ⟨_, _, _, hsingle, _⟩ := thm_variational_selection_main hn hR hp hpn
    (0 : Lp ℝ 3 (radialMeasure 2 2))
  obtain ⟨hfull_ex_q0, _, _, _, _⟩ := thm_variational_selection_main hn hR hp hpn q₀
  have hmin_q0 := hfull_ex_q0 (by norm_num : 2 ≤ 3) htau
  let T₀ := benchmarkNode hn hR hp hpn
  let Tstar := T₀ / 2
  have hT₀ := benchmarkNode_mem_Ioo hn hR hp hpn
  have hTstar : Tstar ∈ Ioo 0 2 := ⟨half_pos hT₀.1, (half_lt_self hT₀.1).trans hT₀.2⟩
  have hTne : Tstar ≠ T₀ := (half_lt_self hT₀.1).ne
  obtain ⟨hbench, _, _, _⟩ := thm_benchmark_matching_main hn hR hp hpn 0
  have h0_eq : Lp.const 3 (radialMeasure 2 2) (0 : ℝ) = 0 := map_zero _
  obtain ⟨_, ⟨q_s, hqs_mem, hqs_min⟩, hqs_nc⟩ := (hbench Tstar).2.1 hTstar hTne
  have hqs_ne : q_s ≠ 0 := h0_eq ▸ (hqs_nc q_s hqs_mem hqs_min 0)
  have hqs_min0 : IsMinOn (fun q ↦ ‖q - 0‖)
      (singleNodalLevelSet hn hR hp hpn 2 ⟨0, by norm_num⟩ Tstar) q_s := by
    simpa only [h0_eq] using hqs_min
  obtain ⟨_, _, ε, _, _, U, U', hU, hε, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hnorm_id, hconst⟩ :=
    hsingle ⟨0, by norm_num⟩ hqs_mem hqs_ne hqs_min0
  obtain ⟨_, _, hL_anti, _⟩ := hconst 0 h0_eq.symm
  have hp_val : (3 : ℝ≥0∞).toReal = 3 := ENNReal.toReal_ofNat 3
  have hnorm1 : ‖q_s‖ = ‖hU.toLp U‖ := by
    rw [sub_zero, hp_val] at hnorm_id
    simpa [show (2 : ℝ) / (3 - 1) = (1 : ℝ) by norm_num] using hnorm_id
  have hL_anti' : StrictAntiOn
      (radialEnergy 3 (radialEigval hn hR hp hpn q_s 2) ε (fun _ ↦ 0) U U') (Ioo 0 Tstar) := by
    simpa only [hp_val] using hL_anti
  exact ⟨htau, ⟨q_τ, hqτ_mem, hqτ_inf, hfinrank, hreg, hnotfin, hinf⟩, hmin_q0,
    q_s, hqs_mem, hqs_ne, ε, U, U', hU, hε, hL_anti', hnorm1⟩

/-- **Non-constant `W^{1,1}_{loc}` variational selection witness (`n = 3`, `R = 1`, `p = 2`)**:
instantiates `thm_variational_selection_main` on the non-constant smooth potential `q₀(r) = r`
at `T^* = T_{1,2}(q₀) / 2`, producing a single-node minimizer `q_hat ≠ q₀` whose critical profile
`(U, U')` satisfies `IsRadialCriticalSolOn` for `q₀(r) = r`, `q₀'(r) = 1` on `(0, T^*)` and
`(T^*, 1)` and satisfies the exact integral radial energy balance law (`thm:energy`). -/
theorem witness_nonconst_w11_selection :
    let hn : 2 ≤ (3 : ℕ) := by norm_num
    let hR : 0 < (1 : ℝ) := by norm_num
    let hp : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
    let hpn : ((3 : ℕ) : ℝ) / 2 < (2 : ℝ≥0∞).toReal := by norm_num
    ∃ (q₀ : Lp ℝ 2 (radialMeasure 3 1)),
      (∀ᵐ r, r ∈ Ioo (0 : ℝ) 1 → q₀ r = r) ∧
      (∀ c : ℝ, q₀ ≠ Lp.const 2 (radialMeasure 3 1) c) ∧
      (let Tstar := nodalRadius hn hR hp hpn q₀ 2 ⟨0, by norm_num⟩ / 2
       Tstar ∈ Ioo 0 1 ∧
       ∃ q_hat ∈ singleNodalLevelSet hn hR hp hpn 2 ⟨0, by norm_num⟩ Tstar,
         q_hat ≠ q₀ ∧
         IsMinOn (fun q ↦ ‖q - q₀‖)
           (singleNodalLevelSet hn hR hp hpn 2 ⟨0, by norm_num⟩ Tstar) q_hat ∧
         ∃ (ε : ℝ) (U U' : ℝ → ℝ),
           (ε = -1 ∨ ε = 1) ∧
           IsRadialCriticalSolOn 3 2 (radialEigval hn hR hp hpn q_hat 2) ε
             (fun r ↦ r) (fun _ ↦ 1) (Ioo 0 Tstar) U U' ∧
           IsRadialCriticalSolOn 3 2 (radialEigval hn hR hp hpn q_hat 2) (-ε)
             (fun r ↦ r) (fun _ ↦ 1) (Ioo Tstar 1) U U' ∧
           uIcc (Tstar / 4) (Tstar / 2) ⊆ Ioo 0 Tstar ∧
           ∫ r in (Tstar / 4)..(Tstar / 2),
               (-(((3 : ℝ) - 1) / r) * U' r ^ 2 - (1 / 2 : ℝ) * 1 * U r ^ 2) =
             radialEnergy 2 (radialEigval hn hR hp hpn q_hat 2) ε (fun r ↦ r) U U'
                 (Tstar / 2) -
               radialEnergy 2 (radialEigval hn hR hp hpn q_hat 2) ε (fun r ↦ r) U U'
                 (Tstar / 4)) := by
  have hn : 2 ≤ (3 : ℕ) := by norm_num
  have hR : 0 < (1 : ℝ) := by norm_num
  have hp : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  have hpn : ((3 : ℕ) : ℝ) / 2 < (2 : ℝ≥0∞).toReal := by norm_num
  have hq₀_mem : MemLp (fun r : ℝ ↦ r) 2 (radialMeasure 3 1) :=
    MemLp.of_bound continuous_id.aestronglyMeasurable 1
      (ae_radialMeasure_iff.mpr (ae_of_all _ fun r hr ↦ by
        rw [Real.norm_eq_abs, abs_of_pos hr.1]; exact hr.2.le))
  let q₀ : Lp ℝ 2 (radialMeasure 3 1) := hq₀_mem.toLp (fun r ↦ r)
  have hq_ae : ∀ᵐ r, r ∈ Ioo (0 : ℝ) 1 → q₀ r = r :=
    ae_radialMeasure_iff.mp hq₀_mem.coeFn_toLp
  have hq_nonconst : ∀ c : ℝ, q₀ ≠ Lp.const 2 (radialMeasure 3 1) c := by
    intro c hc
    have hconst_ae : ∀ᵐ r, r ∈ Ioo (0 : ℝ) 1 → r = c := by
      filter_upwards [hq_ae, ae_radialMeasure_iff.mp (Lp.coeFn_const 2 (radialMeasure 3 1) c)]
        with r hr1 hr2 hrI
      rw [← hr1 hrI, hc, hr2 hrI]; rfl
    have hsub : Ioo (0 : ℝ) 1 ⊆ {r : ℝ | ¬ (r ∈ Ioo (0 : ℝ) 1 → r = c)} ∪ {c} := by
      intro r hr
      by_cases hrc : r = c
      · exact Or.inr hrc
      · exact Or.inl fun hfun ↦ hrc (hfun hr)
    have hle : volume (Ioo (0 : ℝ) 1) ≤
        volume {r : ℝ | ¬ (r ∈ Ioo (0 : ℝ) 1 → r = c)} + volume ({c} : Set ℝ) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    rw [ae_iff.mp hconst_ae, measure_singleton, zero_add, Real.volume_Ioo, sub_zero,
      ENNReal.ofReal_one] at hle
    exact absurd hle (by simp)
  let T₀ := nodalRadius hn hR hp hpn q₀ 2 ⟨0, by norm_num⟩
  let Tstar := T₀ / 2
  have hT₀ : T₀ ∈ Ioo 0 1 := nodalRadius_mem_Ioo hn hR hp hpn q₀ 2 ⟨0, by norm_num⟩
  have hTstar : Tstar ∈ Ioo 0 1 := ⟨half_pos hT₀.1, (half_lt_self hT₀.1).trans hT₀.2⟩
  have hTne : Tstar ≠ T₀ := (half_lt_self hT₀.1).ne
  obtain ⟨_, hex_single, _, hsingle, henergy⟩ := thm_variational_selection_main hn hR hp hpn q₀
  obtain ⟨q_hat, hmem, hmin⟩ := hex_single (m := 2) ⟨0, by norm_num⟩ hTstar
  have hq_ne : q_hat ≠ q₀ := by
    intro heq
    apply hTne
    rw [← (mem_singleNodalLevelSet_iff hn hR hp hpn).mp hmem, heq]
  obtain ⟨_, _, ε, _, _, U, U', _, hε, _, _, _, _, _, _, _, _, _, hL_sol, _, _, _, hR_sol,
      _, _, _, _, _, _⟩ :=
    hsingle ⟨0, by norm_num⟩ hmem hq_ne hmin
  have hq_ae_L : ∀ᵐ r, r ∈ Ioo 0 Tstar → q₀ r = (fun r ↦ r) r :=
    hq_ae.mono fun r hr hrI ↦ hr ⟨hrI.1, hrI.2.trans hTstar.2⟩
  have hq_ae_R : ∀ᵐ r, r ∈ Ioo Tstar 1 → q₀ r = (fun r ↦ r) r :=
    hq_ae.mono fun r hr hrI ↦ hr ⟨hTstar.1.trans hrI.1, hrI.2⟩
  have hw11_L : IsLocalW11On (fun r : ℝ ↦ r) (fun _ ↦ 1) (Ioo 0 Tstar) :=
    isLocalW11On_of_hasDerivAt_continuousOn (fun r _ ↦ hasDerivAt_id r) continuousOn_const
  have hw11_R : IsLocalW11On (fun r : ℝ ↦ r) (fun _ ↦ 1) (Ioo Tstar 1) :=
    isLocalW11On_of_hasDerivAt_continuousOn (fun r _ ↦ hasDerivAt_id r) continuousOn_const
  have hL_sol' := hL_sol (fun r ↦ r) (fun _ ↦ 1) hq_ae_L hw11_L
  have hR_sol' := hR_sol (fun r ↦ r) (fun _ ↦ 1) hq_ae_R hw11_R
  have hsub : uIcc (Tstar / 4) (Tstar / 2) ⊆ Ioo 0 Tstar := by
    rw [uIcc_of_le (by linarith [hTstar.1])]
    exact fun r hr ↦ ⟨by linarith [hTstar.1, hr.1], by linarith [hTstar.1, hr.2]⟩
  have hbal := henergy.1 hL_sol' hsub
  have hp_val : (2 : ℝ≥0∞).toReal = 2 := ENNReal.toReal_ofNat 2
  have hL_sol'' : IsRadialCriticalSolOn 3 2 (radialEigval hn hR hp hpn q_hat 2) ε
      (fun r ↦ r) (fun _ ↦ 1) (Ioo 0 Tstar) U U' := by
    simpa only [hp_val] using hL_sol'
  have hR_sol'' : IsRadialCriticalSolOn 3 2 (radialEigval hn hR hp hpn q_hat 2) (-ε)
      (fun r ↦ r) (fun _ ↦ 1) (Ioo Tstar 1) U U' := by
    simpa only [hp_val] using hR_sol'
  have hbal' : ∫ r in (Tstar / 4)..(Tstar / 2),
        (-(((3 : ℝ) - 1) / r) * U' r ^ 2 - (1 / 2 : ℝ) * 1 * U r ^ 2) =
      radialEnergy 2 (radialEigval hn hR hp hpn q_hat 2) ε (fun r ↦ r) U U' (Tstar / 2) -
        radialEnergy 2 (radialEigval hn hR hp hpn q_hat 2) ε (fun r ↦ r) U U'
          (Tstar / 4) := by
    simpa only [hp_val, Nat.cast_ofNat] using hbal
  exact ⟨q₀, hq_ae, hq_nonconst, hTstar, q_hat, hmem, hq_ne, hmin, ε, U, U', hε,
    hL_sol'', hR_sol'', hsub, hbal'⟩

end IntendedDomainWitnesses

end Papers.arxiv_2609_16481

end
