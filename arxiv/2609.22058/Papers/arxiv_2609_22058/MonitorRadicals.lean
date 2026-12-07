module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Korda, "Lyapunov stability of
   polynomial vector fields is undecidable", arXiv:2609.22058 (v2),
   https://arxiv.org/abs/2609.22058. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
public import PaperLib.Computability.EffectiveAlgebra.Polynomial.Multivariate
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2609_22058.FormulaSmooth
public import Papers.arxiv_2609_22058.MonitorBase
public import Papers.arxiv_2609_22058.ParamFormula
public import Papers.arxiv_2609_22058.RadicalChain
public import Papers.arxiv_2609_22058.RegisterMachine
public import Papers.arxiv_2609_22058.SymbolicPoly

import Mathlib.Algebra.MvPolynomial.PDeriv
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Monitor Radical Compilation, Agreement on `{R = 0}`, and Effective Bounds

Instantiation of `RadSystem` to the monitor vector field and output (`compileMonitorRadSystem`),
agreement with `(f̂, ô)` on `{w_j^2 = ξ^*_j(x)}`
(`tildeF_eq_smoothedMonitorField_of_sq_w_eq_xiStar`,
`tildeO_eq_smoothedMonitorOutput_of_sq_w_eq_xiStar`), exact global clock equations
(`tildeF_clock_eq`), and computability plus uniform degree bounds
(`compileMonitorRadSystem_effective`) from Sections 5–6 of Milan Korda,
*"Lyapunov stability of polynomial vector fields is undecidable"* (`arXiv:2609.22058v2`).

## Main declarations

* **Monitor radical compilation**: `monitorNumRads`, `compileMonitorRadSystem`.
* **Agreement on `{R = 0}` & exact clock**:
  `tildeF_eq_smoothedMonitorField_of_sq_w_eq_xiStar`,
  `tildeO_eq_smoothedMonitorOutput_of_sq_w_eq_xiStar`, `tildeF_clock_eq`.
* **Effective uniformity**: `compileFormulaAux_param_spec`, `compileMonitorRadSystem_effective`.

## Source correspondence

- `arnold_arxiv_v2.tex` (`arXiv:2609.22058v2`), Section 5 &
  Section 6 (`\eqref{eq:radicals}`, `\eqref{eq:G}`, `\label{lem:integrals}`, uniform degree /
  computability in `\label{sec:proof}`).

-/

@[expose] public section

open Filter Function Real Set Topology
open scoped BigOperators

namespace Papers.arxiv_2609_22058

/-! ### 1. Monitor `RadSystem` Construction -/

section MonitorRadDef

/-- Total number of radicals extracted from the monitor vector field and monitor output formulas. -/
def monitorNumRads {k S : ℕ} (U : RegMachine k S) : ℕ :=
  ((List.ofFn (monitorFieldPF U) ++ [monitorOutputPF k]).map ParamFormula.numAbs).sum

/-- Compile the monitor vector field and output formulas into a `RadSystem`. -/
noncomputable def compileMonitorRadSystem {k S : ℕ} (U : RegMachine k S) (n : ℕ) :
    RadSystem (3 + 2 * (k + 3)) (monitorNumRads U) :=
  let d₀ := 3 + 2 * (k + 3)
  let J := monitorNumRads U
  let fs : List (Formula d₀) :=
    List.ofFn (fun idx ↦ monitorFieldFormula U n idx) ++ [monitorOutputFormula k]
  let res := compileFormulaList d₀ J 0 (monitorScalePoly U n) fs
  have hfs_numAbs : (fs.map Formula.numAbs).sum = J := by
    have hmap : fs.map Formula.numAbs =
        (List.ofFn (monitorFieldPF U) ++ [monitorOutputPF k]).map ParamFormula.numAbs := by
      simp only [fs, List.map_append, List.map_ofFn, List.map_cons, List.map_nil]
      congr 1
      · exact congr_arg List.ofFn (funext fun idx ↦ by
          dsimp [Function.comp_def]
          rw [← monitorFieldPF_atNat U n idx, ParamFormula.numAbs_atNat])
    rw [hmap]; rfl
  have hlen_e : res.1.length = d₀ + 1 := by
    rw [length_compileFormulaList_exprs]
    dsimp [fs]
    rw [List.length_append, List.length_ofFn, List.length_singleton]
  have hlen_r : res.2.length = J := by
    rw [length_compileFormulaList_rads, hfs_numAbs]
  { scaleL := monitorScalePoly U n
    radK := fun j ↦ (res.2[j.val]'(by omega)).1
    radNum := fun j ↦ (res.2[j.val]'(by omega)).2
    fieldNum := fun α ↦ (res.1[α.val]'(by omega)).1
    fieldPowL := fun α ↦ (res.1[α.val]'(by omega)).2
    outNum := (res.1[d₀]'(by omega)).1
    outPowL := (res.1[d₀]'(by omega)).2
    radK_pos := fun j ↦ compileFormulaList_radK_pos d₀ J 0 (monitorScalePoly U n) fs
      (by rw [length_compileFormulaList_rads, hfs_numAbs]; exact j.isLt)
    radNum_vars := fun j v hv ↦ by
      have h := compileFormulaList_vars d₀ J 0 (monitorScalePoly U n) fs
        (by rw [length_compileFormulaList_rads, hfs_numAbs]; exact j.isLt) hv
      simpa only [Nat.zero_add] using h }

end MonitorRadDef

/-! ### 2. Agreement with `(f̂, ô)` on `{w_j^2 = ξ^*_j}` and Exact Clock Equations -/

section SmoothedAgreement

private lemma compileFormulaAux_smooth_eq {d₀ J : ℕ} {rs : RadSystem d₀ J}
    (hL : ∀ x : Fin d₀ → ℝ, 1 ≤ MvPolynomial.aeval x rs.scaleL) :
    ∀ {e : Formula d₀} {cur : ℕ}, (hcur : cur + e.numAbs ≤ J) →
      (∀ (t : ℕ) (ht : t < e.numAbs),
        let r := (compileFormulaAux d₀ J cur rs.scaleL e).2.2[t]'(by simp [ht])
        rs.radK ⟨cur + t, Nat.lt_of_lt_of_le (Nat.add_lt_add_left ht cur) hcur⟩ = r.1 ∧
        rs.radNum ⟨cur + t, Nat.lt_of_lt_of_le (Nat.add_lt_add_left ht cur) hcur⟩ = r.2) →
      ∀ x : Fin d₀ → ℝ,
        e.smooth (fun y ↦ MvPolynomial.aeval y rs.scaleL) x =
          MvPolynomial.aeval (RadSystem.joinXY x (rs.xiStar x))
              (compileFormulaAux d₀ J cur rs.scaleL e).1 /
            (MvPolynomial.aeval x rs.scaleL) ^
              (compileFormulaAux d₀ J cur rs.scaleL e).2.1
  | .var i, cur, _, _, x => by
    simp
  | .const c, cur, _, _, x => by
    simp
  | .add e₁ e₂, cur, hcur, hrad, x => by
    have hcur₁ : cur + e₁.numAbs ≤ J := by simp only [Formula.numAbs_add] at hcur; omega
    have hcur₂ : cur + e₁.numAbs + e₂.numAbs ≤ J := by simp only [Formula.numAbs_add] at hcur; omega
    have ih₁ := compileFormulaAux_smooth_eq hL hcur₁ (fun t ht ↦ by
      have h := hrad t (by simp only [Formula.numAbs_add]; omega)
      simp only [compileFormulaAux_add] at h
      rwa [List.getElem_append_left (by simp [ht])] at h) x
    have ih₂ := compileFormulaAux_smooth_eq hL hcur₂ (fun t ht ↦ by
      have h := hrad (e₁.numAbs + t) (by simp only [Formula.numAbs_add]; omega)
      simp only [compileFormulaAux_add] at h
      rw [List.getElem_append_right (by simp)] at h
      simp only [length_compileFormulaAux, Nat.add_sub_cancel_left] at h
      simpa only [Nat.add_assoc] using h) x
    set Lx := MvPolynomial.aeval x rs.scaleL
    have hLx : 1 ≤ Lx := hL x
    have hLx_pos : 0 < Lx := zero_lt_one.trans_le hLx
    set r₁ := compileFormulaAux d₀ J cur rs.scaleL e₁
    set r₂ := compileFormulaAux d₀ J (cur + e₁.numAbs) rs.scaleL e₂
    set k := max r₁.2.1 r₂.2.1
    change e₁.smooth (fun y ↦ MvPolynomial.aeval y rs.scaleL) x +
        e₂.smooth (fun y ↦ MvPolynomial.aeval y rs.scaleL) x =
      MvPolynomial.aeval (RadSystem.joinXY x (rs.xiStar x))
          (r₁.1 * liftBase J rs.scaleL ^ (k - r₁.2.1) +
            r₂.1 * liftBase J rs.scaleL ^ (k - r₂.2.1)) / Lx ^ k
    rw [ih₁, ih₂, map_add, map_mul, map_mul, map_pow, map_pow, liftBase_def,
      MvPolynomial.aeval_rename]
    have hcomp : RadSystem.joinXY x (rs.xiStar x) ∘ Fin.castAdd J = x :=
      funext (RadSystem.joinXY_castAdd x (rs.xiStar x))
    rw [hcomp]
    have hk₁ : k = r₁.2.1 + (k - r₁.2.1) := (Nat.add_sub_of_le (le_max_left _ _)).symm
    have hk₂ : k = r₂.2.1 + (k - r₂.2.1) := (Nat.add_sub_of_le (le_max_right _ _)).symm
    have hpow₁ : Lx ^ k = Lx ^ r₁.2.1 * Lx ^ (k - r₁.2.1) := by conv_lhs => rw [hk₁, pow_add]
    have hpow₂ : Lx ^ k = Lx ^ r₂.2.1 * Lx ^ (k - r₂.2.1) := by conv_lhs => rw [hk₂, pow_add]
    rw [add_div]
    congr 1
    · rw [hpow₁]; field_simp [hLx_pos.ne']; rfl
    · rw [hpow₂]; field_simp [hLx_pos.ne']; rfl
  | .mul e₁ e₂, cur, hcur, hrad, x => by
    have hcur₁ : cur + e₁.numAbs ≤ J := by simp only [Formula.numAbs_mul] at hcur; omega
    have hcur₂ : cur + e₁.numAbs + e₂.numAbs ≤ J := by simp only [Formula.numAbs_mul] at hcur; omega
    have ih₁ := compileFormulaAux_smooth_eq hL hcur₁ (fun t ht ↦ by
      have h := hrad t (by simp only [Formula.numAbs_mul]; omega)
      simp only [compileFormulaAux_mul] at h
      rwa [List.getElem_append_left (by simp [ht])] at h) x
    have ih₂ := compileFormulaAux_smooth_eq hL hcur₂ (fun t ht ↦ by
      have h := hrad (e₁.numAbs + t) (by simp only [Formula.numAbs_mul]; omega)
      simp only [compileFormulaAux_mul] at h
      rw [List.getElem_append_right (by simp)] at h
      simp only [length_compileFormulaAux, Nat.add_sub_cancel_left] at h
      simpa only [Nat.add_assoc] using h) x
    simp only [Formula.smooth_mul, compileFormulaAux_mul]
    rw [ih₁, ih₂, map_mul, pow_add]; ring
  | .abs e₁, cur, hcur, hrad, x => by
    have hcur₁ : cur + e₁.numAbs ≤ J := by simp only [Formula.numAbs_abs] at hcur; omega
    have ih₁ := compileFormulaAux_smooth_eq hL hcur₁ (fun t ht ↦ by
      have h := hrad t (by simp only [Formula.numAbs_abs]; omega)
      simp only [compileFormulaAux_abs] at h
      rwa [List.getElem_append_left (by simp [ht])] at h) x
    have hlast := hrad e₁.numAbs (by simp)
    simp only [compileFormulaAux_abs] at hlast
    rw [List.getElem_append_right (by simp)] at hlast
    simp only [length_compileFormulaAux, Nat.sub_self, List.getElem_cons_zero] at hlast
    set r₁ := compileFormulaAux d₀ J cur rs.scaleL e₁
    set j : Fin J := ⟨cur + e₁.numAbs, by simp only [Formula.numAbs_abs] at hcur; omega⟩
    set Lx := MvPolynomial.aeval x rs.scaleL
    have hLx : 1 ≤ Lx := hL x
    have hLx_pos : 0 < Lx := zero_lt_one.trans_le hLx
    have hj_lt : cur + e₁.numAbs < J := j.isLt
    change Real.sqrt (e₁.smooth (fun y ↦ MvPolynomial.aeval y rs.scaleL) x ^ 2 + Lx⁻¹ ^ 2) =
      MvPolynomial.aeval (RadSystem.joinXY x (rs.xiStar x))
          (if hj : cur + e₁.numAbs < J then MvPolynomial.X (Fin.natAdd d₀ ⟨cur + e₁.numAbs, hj⟩)
            else 0) / Lx ^ (max r₁.2.1 1)
    simp only [hj_lt, ↓reduceDIte]
    rw [MvPolynomial.aeval_X, RadSystem.joinXY_natAdd]
    have ha_eq : e₁.smooth (fun y ↦ MvPolynomial.aeval y rs.scaleL) x =
        MvPolynomial.aeval (RadSystem.joinXY x (rs.xiStar x)) (rs.radNum j) / Lx ^ rs.radK j := by
      rw [ih₁, hlast.1, hlast.2]
      by_cases hk0 : r₁.2.1 = 0
      · simp only [hk0, ↓reduceIte, pow_zero, div_one, Nat.zero_max, pow_one, map_mul,
          liftBase_def, MvPolynomial.aeval_rename]
        have hcomp : RadSystem.joinXY x (rs.xiStar x) ∘ Fin.castAdd J = x :=
          funext (RadSystem.joinXY_castAdd x (rs.xiStar x))
        rw [hcomp]; field_simp [hLx_pos.ne']; rfl
      · have hkmax : max r₁.2.1 1 = r₁.2.1 := Nat.max_eq_left (Nat.pos_of_ne_zero hk0)
        simp only [hk0, ↓reduceIte, hkmax]
    set a' := MvPolynomial.aeval (RadSystem.joinXY x (rs.xiStar x)) (rs.radNum j)
    have hD_eq : MvPolynomial.aeval (RadSystem.joinXY x (rs.xiStar x)) (rs.DPoly j) =
        a' ^ 2 + Lx ^ (2 * rs.radK j - 2) := by
      rw [RadSystem.DPoly_def, map_add, map_pow, map_pow, liftBase_def, MvPolynomial.aeval_rename]
      have hcomp : RadSystem.joinXY x (rs.xiStar x) ∘ Fin.castAdd J = x :=
        funext (RadSystem.joinXY_castAdd x (rs.xiStar x))
      rw [hcomp]
    have hk_ge : 1 ≤ rs.radK j := rs.radK_pos j
    have hpow_eq : Lx ^ (2 * rs.radK j) = Lx ^ 2 * Lx ^ (2 * rs.radK j - 2) := by
      rw [← pow_add, show 2 + (2 * rs.radK j - 2) = 2 * rs.radK j by omega]
    have hrad_eq : (a' / Lx ^ rs.radK j) ^ 2 + Lx⁻¹ ^ 2 =
        (rs.xiStar x j / Lx ^ max r₁.2.1 1) ^ 2 := by
      rw [← hlast.1, div_pow, div_pow, ← pow_mul, mul_comm (rs.radK j) 2,
        inv_pow, ← one_div, rs.xiStar_sq hL, hD_eq, hpow_eq]
      field_simp [hLx_pos.ne', pow_ne_zero _ hLx_pos.ne']
    have hxi_nn : 0 ≤ rs.xiStar x j / Lx ^ max r₁.2.1 1 :=
      div_nonneg (zero_le_one.trans (rs.one_le_xiStar hL x j)) (pow_nonneg hLx_pos.le _)
    rw [ha_eq, hrad_eq, Real.sqrt_sq hxi_nn]

private lemma compileFormulaList_smooth_eq {d₀ J : ℕ} {rs : RadSystem d₀ J}
    (hL : ∀ x : Fin d₀ → ℝ, 1 ≤ MvPolynomial.aeval x rs.scaleL) :
    ∀ (fs : List (Formula d₀)) (cur : ℕ),
      (hcur : cur + (fs.map Formula.numAbs).sum ≤ J) →
      (∀ (t : ℕ) (ht : t < (fs.map Formula.numAbs).sum),
        let r := (compileFormulaList d₀ J cur rs.scaleL fs).2[t]'(by
          rw [length_compileFormulaList_rads]; exact ht)
        rs.radK ⟨cur + t, Nat.lt_of_lt_of_le (Nat.add_lt_add_left ht cur) hcur⟩ = r.1 ∧
        rs.radNum ⟨cur + t, Nat.lt_of_lt_of_le (Nat.add_lt_add_left ht cur) hcur⟩ = r.2) →
      ∀ (idx : ℕ) (hidx : idx < fs.length) (x : Fin d₀ → ℝ),
        fs[idx].smooth (fun y ↦ MvPolynomial.aeval y rs.scaleL) x =
          MvPolynomial.aeval (RadSystem.joinXY x (rs.xiStar x))
              ((compileFormulaList d₀ J cur rs.scaleL fs).1[idx]'(by
                rw [length_compileFormulaList_exprs]; exact hidx)).1 /
            (MvPolynomial.aeval x rs.scaleL) ^
              ((compileFormulaList d₀ J cur rs.scaleL fs).1[idx]'(by
                rw [length_compileFormulaList_exprs]; exact hidx)).2
  | [], _, _, _, idx, hidx, _ => by simp at hidx
  | e :: es, cur, hcur, hrad, idx, hidx, x => by
    cases idx with
    | zero =>
      have hcur₁ : cur + e.numAbs ≤ J := by simp at hcur; omega
      exact compileFormulaAux_smooth_eq hL hcur₁ (fun t ht ↦ by
        have h := hrad t (by simp; omega)
        simp only [compileFormulaList_cons] at h
        rwa [List.getElem_append_left (by simp [ht])] at h) x
    | succ idx' =>
      have hcur₂ : cur + e.numAbs + (es.map Formula.numAbs).sum ≤ J := by simp at hcur; omega
      exact compileFormulaList_smooth_eq hL es (cur + e.numAbs) hcur₂ (fun t ht ↦ by
        have h := hrad (e.numAbs + t) (by simp; omega)
        simp only [compileFormulaList_cons] at h
        rw [List.getElem_append_right (by simp [length_compileFormulaAux])] at h
        simp only [length_compileFormulaAux, Nat.add_sub_cancel_left] at h
        simpa only [Nat.add_assoc] using h) idx' (by simp at hidx; omega) x

private lemma sum_numAbs_monitorFormulas {k S : ℕ} (U : RegMachine k S) (n : ℕ) :
    ((List.ofFn (fun idx ↦ monitorFieldFormula U n idx) ++ [monitorOutputFormula k]).map
      Formula.numAbs).sum = monitorNumRads U := by
  have hmap :
      (List.ofFn (fun idx ↦ monitorFieldFormula U n idx) ++ [monitorOutputFormula k]).map
        Formula.numAbs =
      (List.ofFn (monitorFieldPF U) ++ [monitorOutputPF k]).map ParamFormula.numAbs := by
    simp only [List.map_append, List.map_ofFn, List.map_cons, List.map_nil]
    congr 1
    exact congr_arg List.ofFn (funext fun idx ↦ by
      dsimp [Function.comp_def]
      rw [← monitorFieldPF_atNat U n idx, ParamFormula.numAbs_atNat])
  rw [hmap]; rfl

private lemma compileMonitorRadSystem_rads {k S : ℕ} (U : RegMachine k S) (n : ℕ) :
    let d₀ := 3 + 2 * (k + 3)
    let J := monitorNumRads U
    let fs : List (Formula d₀) :=
      List.ofFn (fun idx ↦ monitorFieldFormula U n idx) ++ [monitorOutputFormula k]
    ∀ (t : ℕ) (ht : t < (fs.map Formula.numAbs).sum),
      let r := (compileFormulaList d₀ J 0 (monitorScalePoly U n) fs).2[t]'(by
        rw [length_compileFormulaList_rads]; exact ht)
      (compileMonitorRadSystem U n).radK ⟨0 + t, by
        have hsum : (fs.map Formula.numAbs).sum = J := sum_numAbs_monitorFormulas U n
        omega⟩ = r.1 ∧
      (compileMonitorRadSystem U n).radNum ⟨0 + t, by
        have hsum : (fs.map Formula.numAbs).sum = J := sum_numAbs_monitorFormulas U n
        omega⟩ = r.2 := by
  intro d₀ J fs t ht
  simp only [Nat.zero_add]
  exact ⟨rfl, rfl⟩

/-- Along any point `z` where `w_j^2 = ξ^*_j(x)`, the rational field `f̃(z)` agrees with the
smoothed monitor field `smoothedMonitorField U n x`. -/
theorem tildeF_eq_smoothedMonitorField_of_sq_w_eq_xiStar {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    {z : EuclideanSpace ℝ (Fin (3 + 2 * (k + 3) + monitorNumRads U))}
    (hz : ∀ j, z (Fin.natAdd (3 + 2 * (k + 3)) j) ^ 2 =
      (compileMonitorRadSystem U n).xiStar (RadSystem.projX z) j) :
    WithLp.toLp 2 ((compileMonitorRadSystem U n).tildeF z) =
      smoothedMonitorField U n (WithLp.toLp 2 (RadSystem.projX z)) := by
  let rs := compileMonitorRadSystem U n
  let d₀ := 3 + 2 * (k + 3)
  let J := monitorNumRads U
  let fs : List (Formula d₀) :=
    List.ofFn (fun idx ↦ monitorFieldFormula U n idx) ++ [monitorOutputFormula k]
  have hsum_J : (fs.map Formula.numAbs).sum = J := sum_numAbs_monitorFormulas U n
  ext α
  rw [smoothedMonitorField_apply, WithLp.ofLp_toLp]
  have hL : ∀ x : Fin d₀ → ℝ, 1 ≤ MvPolynomial.aeval x rs.scaleL := fun x ↦
    one_le_aeval_monitorScalePoly U n x
  have hlen : α.val < fs.length := by
    dsimp [fs]; rw [List.length_append, List.length_ofFn, List.length_singleton]; omega
  have hsm := compileFormulaList_smooth_eq hL fs 0 (by omega)
    (fun t ht ↦ compileMonitorRadSystem_rads U n t ht) α.val hlen (RadSystem.projX z)
  have hfs_get : fs[α.val]'hlen = monitorFieldFormula U n α := by
    dsimp [fs]; rw [List.getElem_append_left (by rw [List.length_ofFn]; exact α.isLt),
      List.getElem_ofFn]
  rw [hfs_get] at hsm
  change rs.tildeF z α =
    Formula.smooth (fun y ↦ MvPolynomial.aeval y rs.scaleL) (monitorFieldFormula U n α)
      (RadSystem.projX z)
  rw [RadSystem.tildeF_def, RadSystem.tildeNumF_def, RadSystem.aeval_subSq, hsm]
  have hjoin : RadSystem.joinXY (fun α ↦ z (Fin.castAdd J α))
      (fun j ↦ z (Fin.natAdd d₀ j) ^ 2) =
      RadSystem.joinXY (RadSystem.projX z) (rs.xiStar (RadSystem.projX z)) := by
    dsimp only [d₀, J]
    ext v; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) v
    · simp [RadSystem.projX_def]
    · simp [hz j]; rfl
  rw [hjoin]; rfl

/-- Along any point `z` where `w_j^2 = ξ^*_j(x)`, the rational output `õ(z)` agrees with the
smoothed monitor output `smoothedMonitorOutput U n x`. -/
theorem tildeO_eq_smoothedMonitorOutput_of_sq_w_eq_xiStar {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    {z : EuclideanSpace ℝ (Fin (3 + 2 * (k + 3) + monitorNumRads U))}
    (hz : ∀ j, z (Fin.natAdd (3 + 2 * (k + 3)) j) ^ 2 =
      (compileMonitorRadSystem U n).xiStar (RadSystem.projX z) j) :
    (compileMonitorRadSystem U n).tildeO z =
      smoothedMonitorOutput U n (WithLp.toLp 2 (RadSystem.projX z)) := by
  let rs := compileMonitorRadSystem U n
  let d₀ := 3 + 2 * (k + 3)
  let J := monitorNumRads U
  let fs : List (Formula d₀) :=
    List.ofFn (fun idx ↦ monitorFieldFormula U n idx) ++ [monitorOutputFormula k]
  have hsum_J : (fs.map Formula.numAbs).sum = J := sum_numAbs_monitorFormulas U n
  rw [smoothedMonitorOutput_def, WithLp.ofLp_toLp]
  have hL : ∀ x : Fin d₀ → ℝ, 1 ≤ MvPolynomial.aeval x rs.scaleL := fun x ↦
    one_le_aeval_monitorScalePoly U n x
  have hlen : d₀ < fs.length := by
    dsimp [fs]; rw [List.length_append, List.length_ofFn, List.length_singleton]; omega
  have hsm := compileFormulaList_smooth_eq hL fs 0 (by omega)
    (fun t ht ↦ compileMonitorRadSystem_rads U n t ht) d₀ hlen (RadSystem.projX z)
  have hfs_get : fs[d₀]'hlen = monitorOutputFormula k := by
    dsimp [fs]; rw [List.getElem_append_right (by rw [List.length_ofFn])]
    simp [List.length_ofFn]
  rw [hfs_get] at hsm
  change rs.tildeO z =
    Formula.smooth (fun y ↦ MvPolynomial.aeval y rs.scaleL) (monitorOutputFormula k)
      (RadSystem.projX z)
  rw [RadSystem.tildeO_def, RadSystem.tildeNumO_def, RadSystem.aeval_subSq, hsm]
  have hjoin : RadSystem.joinXY (fun α ↦ z (Fin.castAdd J α))
      (fun j ↦ z (Fin.natAdd d₀ j) ^ 2) =
      RadSystem.joinXY (RadSystem.projX z) (rs.xiStar (RadSystem.projX z)) := by
    dsimp only [d₀, J]
    ext v; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) v
    · simp [RadSystem.projX_def]
    · simp [hz j]; rfl
  rw [hjoin]; rfl

private lemma compileFormulaAux_eval_of_numAbs_zero {d₀ J cur : ℕ}
    (L₀ : MvPolynomial (Fin d₀) ℚ) :
    ∀ {e : Formula d₀}, e.numAbs = 0 →
      ∀ (x : Fin d₀ → ℝ) (η : Fin J → ℝ),
        MvPolynomial.aeval (RadSystem.joinXY x η) (compileFormulaAux d₀ J cur L₀ e).1 =
          e.eval x
  | .var i, _, x, η => by simp
  | .const c, _, x, η => by simp
  | .add e₁ e₂, h, x, η => by
    simp only [Formula.numAbs_add, Nat.add_eq_zero_iff] at h
    have hk₁ := compileFormulaAux_powL_eq_zero_of_numAbs_zero d₀ J cur L₀ h.1
    have hk₂ := compileFormulaAux_powL_eq_zero_of_numAbs_zero d₀ J (cur + e₁.numAbs) L₀ h.2
    simp only [compileFormulaAux_add, hk₁, hk₂, Nat.max_self, Nat.sub_self, pow_zero, mul_one,
      map_add, Formula.eval_add]
    rw [compileFormulaAux_eval_of_numAbs_zero L₀ h.1 x η,
      compileFormulaAux_eval_of_numAbs_zero L₀ h.2 x η]
  | .mul e₁ e₂, h, x, η => by
    simp only [Formula.numAbs_mul, Nat.add_eq_zero_iff] at h
    simp only [compileFormulaAux_mul, map_mul, Formula.eval_mul]
    rw [compileFormulaAux_eval_of_numAbs_zero L₀ h.1 x η,
      compileFormulaAux_eval_of_numAbs_zero L₀ h.2 x η]
  | .abs _, h, _, _ => by simp at h

private lemma compileFormulaList_expr_eq_compileFormulaAux_of_lt {d₀ J : ℕ}
    (L₀ : MvPolynomial (Fin d₀) ℚ) :
    ∀ (fs : List (Formula d₀)) (cur idx : ℕ) (hidx : idx < fs.length),
      ∃ c : ℕ, (compileFormulaList d₀ J cur L₀ fs).1[idx]'(by
          rw [length_compileFormulaList_exprs]; exact hidx) =
        ((compileFormulaAux d₀ J c L₀ fs[idx]).1, (compileFormulaAux d₀ J c L₀ fs[idx]).2.1)
  | [], _, _, hidx => by simp at hidx
  | _ :: _, cur, 0, _ => ⟨cur, rfl⟩
  | e :: es, cur, idx' + 1, hidx =>
    compileFormulaList_expr_eq_compileFormulaAux_of_lt L₀ es (cur + e.numAbs) idx'
      (by simp at hidx; omega)

/-- The clock coordinates `0, 1, 2` of `tildeF` are exact globally on all of `ℝ^{d₀ + J}`
(regardless of defects `R`). -/
theorem tildeF_clock_eq {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (z : EuclideanSpace ℝ (Fin (3 + 2 * (k + 3) + monitorNumRads U))) :
    (compileMonitorRadSystem U n).tildeF z ⟨0, by omega⟩ = 1 ∧
    (compileMonitorRadSystem U n).tildeF z ⟨1, by omega⟩ = -RadSystem.projX z ⟨2, by omega⟩ ∧
    (compileMonitorRadSystem U n).tildeF z ⟨2, by omega⟩ = RadSystem.projX z ⟨1, by omega⟩ := by
  let d₀ := 3 + 2 * (k + 3)
  let J := monitorNumRads U
  let fs : List (Formula d₀) :=
    List.ofFn (fun idx ↦ monitorFieldFormula U n idx) ++ [monitorOutputFormula k]
  have hclock : ∀ (idx : Fin d₀), idx.val < 3 →
      (compileMonitorRadSystem U n).tildeF z idx =
        (monitorFieldFormula U n idx).eval (RadSystem.projX z) := fun idx hidx ↦ by
    have hidx_len : idx.val < fs.length := by
      dsimp [fs]; rw [List.length_append, List.length_ofFn, List.length_singleton]
      exact idx.isLt.trans (Nat.lt_succ_self d₀)
    obtain ⟨c, hc⟩ := compileFormulaList_expr_eq_compileFormulaAux_of_lt
      (d₀ := d₀) (J := J) (monitorScalePoly U n) fs 0 idx.val hidx_len
    have hfs : fs[idx.val]'hidx_len = monitorFieldFormula U n idx := by
      dsimp [fs]; rw [List.getElem_append_left (by rw [List.length_ofFn]; exact idx.isLt),
        List.getElem_ofFn]
    have hnum0 : (fs[idx.val]'hidx_len).numAbs = 0 := by
      rw [hfs]; exact numAbs_monitorFieldFormula_lt_three U n hidx
    have hpow0 := compileFormulaAux_powL_eq_zero_of_numAbs_zero d₀ J c (monitorScalePoly U n) hnum0
    have heq_f : (compileMonitorRadSystem U n).fieldNum idx =
        (compileFormulaAux d₀ J c (monitorScalePoly U n) (monitorFieldFormula U n idx)).1 := by
      dsimp only [compileMonitorRadSystem]
      rw [hc, hfs]
    have heq_p : (compileMonitorRadSystem U n).fieldPowL idx = 0 := by
      dsimp only [compileMonitorRadSystem]
      rw [hc, hpow0]
    rw [RadSystem.tildeF_def, RadSystem.tildeNumF_def, heq_f, heq_p, pow_zero, div_one,
      RadSystem.aeval_subSq]
    exact compileFormulaAux_eval_of_numAbs_zero (monitorScalePoly U n)
      (numAbs_monitorFieldFormula_lt_three U n hidx) _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [hclock ⟨0, by omega⟩ (Nat.zero_lt_succ 2)]
    exact (eval_monitorFieldFormula U n (WithLp.toLp 2 (RadSystem.projX z)) ⟨0, by omega⟩).trans
      (by rw [← monTheta_def]; exact monTheta_monitorForcedField U n (fun _ ↦ (0, 0)) 0 _)
  · rw [hclock ⟨1, by omega⟩ (Nat.one_lt_succ_succ 1)]
    exact (eval_monitorFieldFormula U n (WithLp.toLp 2 (RadSystem.projX z)) ⟨1, by omega⟩).trans
      (by
        rw [← monU_def]
        exact (monU_monitorForcedField U n (fun _ ↦ (0, 0)) 0 _).trans (by
          simp [monV_def, RadSystem.projX_def]))
  · rw [hclock ⟨2, by omega⟩ (Nat.lt_succ_self 2)]
    exact (eval_monitorFieldFormula U n (WithLp.toLp 2 (RadSystem.projX z)) ⟨2, by omega⟩).trans
      (by
        rw [← monV_def]
        exact (monV_monitorForcedField U n (fun _ ↦ (0, 0)) 0 _).trans (by
          simp [monU_def, RadSystem.projX_def]))

end SmoothedAgreement

/-! ### 3. Computability and Uniform Degree Bounds -/

section EffectiveMonitorRads

private lemma append_rads_spec {d₀ J : ℕ}
    {r₁ r₂ : ℕ → MvPolynomial (Fin (d₀ + J)) ℚ × ℕ × List (ℕ × MvPolynomial (Fin (d₀ + J)) ℚ)}
    (m₁ m₂ : ℕ)
    (hlen₁ : ∀ n, (r₁ n).2.2.length = m₁) (hlen₂ : ∀ n, (r₂ n).2.2.length = m₂)
    (hr₁ : ∀ (t : ℕ) (ht : t < m₁),
      (∀ n, ((r₁ n).2.2[t]'(by rw [hlen₁ n]; exact ht)).1 =
        ((r₁ 0).2.2[t]'(by rw [hlen₁ 0]; exact ht)).1) ∧
      Computable (fun n ↦ ((r₁ n).2.2[t]'(by rw [hlen₁ n]; exact ht)).2) ∧
      (∃ B : ℕ, ∀ n, ((r₁ n).2.2[t]'(by rw [hlen₁ n]; exact ht)).2.totalDegree ≤ B))
    (hr₂ : ∀ (t : ℕ) (ht : t < m₂),
      (∀ n, ((r₂ n).2.2[t]'(by rw [hlen₂ n]; exact ht)).1 =
        ((r₂ 0).2.2[t]'(by rw [hlen₂ 0]; exact ht)).1) ∧
      Computable (fun n ↦ ((r₂ n).2.2[t]'(by rw [hlen₂ n]; exact ht)).2) ∧
      (∃ B : ℕ, ∀ n, ((r₂ n).2.2[t]'(by rw [hlen₂ n]; exact ht)).2.totalDegree ≤ B))
    (t : ℕ) (ht : t < m₁ + m₂) :
    (∀ n, (((r₁ n).2.2 ++ (r₂ n).2.2)[t]'(by
        rw [List.length_append, hlen₁ n, hlen₂ n]; exact ht)).1 =
      (((r₁ 0).2.2 ++ (r₂ 0).2.2)[t]'(by
        rw [List.length_append, hlen₁ 0, hlen₂ 0]; exact ht)).1) ∧
    Computable (fun n ↦ (((r₁ n).2.2 ++ (r₂ n).2.2)[t]'(by
        rw [List.length_append, hlen₁ n, hlen₂ n]; exact ht)).2) ∧
    (∃ B : ℕ, ∀ n, (((r₁ n).2.2 ++ (r₂ n).2.2)[t]'(by
        rw [List.length_append, hlen₁ n, hlen₂ n]; exact ht)).2.totalDegree ≤ B) := by
  rcases lt_or_ge t m₁ with hlt | hge
  · obtain ⟨hk, hc, B, hB⟩ := hr₁ t hlt
    refine ⟨fun n ↦ ?_, hc.of_eq fun n ↦ ?_, ⟨B, fun n ↦ ?_⟩⟩
    · rw [List.getElem_append_left (by rw [hlen₁ n]; exact hlt),
        List.getElem_append_left (by rw [hlen₁ 0]; exact hlt)]; exact hk n
    · rw [List.getElem_append_left (by rw [hlen₁ n]; exact hlt)]
    · rw [List.getElem_append_left (by rw [hlen₁ n]; exact hlt)]; exact hB n
  · obtain ⟨hk, hc, B, hB⟩ := hr₂ (t - m₁) (by omega)
    refine ⟨fun n ↦ ?_, hc.of_eq fun n ↦ ?_, ⟨B, fun n ↦ ?_⟩⟩
    · rw [List.getElem_append_right (by rw [hlen₁ n]; exact hge),
        List.getElem_append_right (by rw [hlen₁ 0]; exact hge)]
      simpa only [hlen₁ n, hlen₁ 0] using hk n
    · rw [List.getElem_append_right (by rw [hlen₁ n]; exact hge)]
      simp only [hlen₁ n]
    · rw [List.getElem_append_right (by rw [hlen₁ n]; exact hge)]
      simpa only [hlen₁ n] using hB n

/-- Parametric computability and uniform degree bound for `compileFormulaAux`. -/
theorem compileFormulaAux_param_spec {d₀ J : ℕ} (L : ℕ → MvPolynomial (Fin d₀) ℚ)
    (hLc : Computable L) (hLdeg : ∃ B_L : ℕ, ∀ n, (L n).totalDegree ≤ B_L)
    {pf : ParamFormula d₀} (hpf : pf.IsComputable) (cur : ℕ) :
    (∀ n, (compileFormulaAux d₀ J cur (L n) (pf.atNat n)).2.1 =
      (compileFormulaAux d₀ J cur (L 0) (pf.atNat 0)).2.1) ∧
    Computable (fun n ↦ (compileFormulaAux d₀ J cur (L n) (pf.atNat n)).1) ∧
    (∃ B : ℕ, ∀ n, (compileFormulaAux d₀ J cur (L n) (pf.atNat n)).1.totalDegree ≤ B) ∧
    (∀ t (ht : t < pf.numAbs),
      (∀ n, ((compileFormulaAux d₀ J cur (L n) (pf.atNat n)).2.2[t]'(by simp [ht])).1 =
        ((compileFormulaAux d₀ J cur (L 0) (pf.atNat 0)).2.2[t]'(by simp [ht])).1) ∧
      Computable (fun n ↦
        ((compileFormulaAux d₀ J cur (L n) (pf.atNat n)).2.2[t]'(by simp [ht])).2) ∧
      (∃ B : ℕ, ∀ n,
        ((compileFormulaAux d₀ J cur (L n) (pf.atNat n)).2.2[t]'(by simp [ht])).2.totalDegree ≤
          B)) := by
  obtain ⟨B_L, hB_L⟩ := hLdeg
  have hLlift_c : Computable (fun n ↦ liftBase J (L n)) :=
    (MvPolynomial.computable_rename_fin (Fin.castAdd J)).comp hLc
  have hLlift_deg : ∀ n, (liftBase J (L n)).totalDegree ≤ B_L := fun n ↦
    (MvPolynomial.totalDegree_rename_le _ _).trans (hB_L n)
  induction pf generalizing cur with
  | var i =>
    refine ⟨fun _ ↦ rfl, Computable.const _, ⟨1, fun _ ↦ ?_⟩,
      fun _ ht ↦ by simp at ht⟩
    simp [MvPolynomial.totalDegree_X]
  | const c =>
    refine ⟨fun _ ↦ rfl, ?_, ⟨0, fun _ ↦ ?_⟩,
      fun _ ht ↦ by simp at ht⟩
    · exact ((MvPolynomial.computable_C_fin (d₀ + J)).comp hpf).of_eq fun _ ↦ rfl
    · simp
  | add pf₁ pf₂ ih₁ ih₂ =>
    obtain ⟨hk₁, hc₁, ⟨B₁, hB₁⟩, hr₁⟩ := ih₁ hpf.1 cur
    obtain ⟨hk₂, hc₂, ⟨B₂, hB₂⟩, hr₂⟩ := ih₂ hpf.2 (cur + pf₁.numAbs)
    set k₁ := (compileFormulaAux d₀ J cur (L 0) (pf₁.atNat 0)).2.1
    set k₂ := (compileFormulaAux d₀ J (cur + pf₁.numAbs) (L 0) (pf₂.atNat 0)).2.1
    have hk_eq : ∀ n, (compileFormulaAux d₀ J cur (L n) ((pf₁.add pf₂).atNat n)).2.1 =
        max k₁ k₂ := fun n ↦ by
      simp [ParamFormula.atNat_add, hk₁ n, hk₂ n]
    refine ⟨fun n ↦ (hk_eq n).trans (hk_eq 0).symm, ?_,
      ⟨max (B₁ + (max k₁ k₂ - k₁) * B_L) (B₂ + (max k₁ k₂ - k₂) * B_L), fun n ↦ ?_⟩,
      fun t ht ↦ ?_⟩
    · have hpow₁ : Computable (fun n ↦ liftBase J (L n) ^ (max k₁ k₂ - k₁)) :=
        Computable.pow hLlift_c (Computable.const _)
      have hpow₂ : Computable (fun n ↦ liftBase J (L n) ^ (max k₁ k₂ - k₂)) :=
        Computable.pow hLlift_c (Computable.const _)
      exact ((hc₁.mul hpow₁).add (hc₂.mul hpow₂)).of_eq fun n ↦ by
        simp [ParamFormula.atNat_add, hk₁ n, hk₂ n]
    · simp only [ParamFormula.atNat_add, compileFormulaAux_add, ParamFormula.numAbs_atNat,
        hk₁ n, hk₂ n]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le_max ?_ ?_)
      · exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hB₁ n)
          ((MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hLlift_deg n))))
      · exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hB₂ n)
          ((MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hLlift_deg n))))
    · simp only [ParamFormula.atNat_add, compileFormulaAux_add, ParamFormula.numAbs_atNat]
      exact append_rads_spec pf₁.numAbs pf₂.numAbs
        (fun n ↦ by simp) (fun n ↦ by simp) hr₁ hr₂ t ht
  | mul pf₁ pf₂ ih₁ ih₂ =>
    obtain ⟨hk₁, hc₁, ⟨B₁, hB₁⟩, hr₁⟩ := ih₁ hpf.1 cur
    obtain ⟨hk₂, hc₂, ⟨B₂, hB₂⟩, hr₂⟩ := ih₂ hpf.2 (cur + pf₁.numAbs)
    set k₁ := (compileFormulaAux d₀ J cur (L 0) (pf₁.atNat 0)).2.1
    set k₂ := (compileFormulaAux d₀ J (cur + pf₁.numAbs) (L 0) (pf₂.atNat 0)).2.1
    have hk_eq : ∀ n, (compileFormulaAux d₀ J cur (L n) ((pf₁.mul pf₂).atNat n)).2.1 =
        k₁ + k₂ := fun n ↦ by
      simp [ParamFormula.atNat_mul, hk₁ n, hk₂ n]
    refine ⟨fun n ↦ (hk_eq n).trans (hk_eq 0).symm, ?_, ⟨B₁ + B₂, fun n ↦ ?_⟩,
      fun t ht ↦ ?_⟩
    · exact (hc₁.mul hc₂).of_eq fun n ↦ by simp [ParamFormula.atNat_mul]
    · simp only [ParamFormula.atNat_mul, compileFormulaAux_mul, ParamFormula.numAbs_atNat]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hB₁ n) (hB₂ n))
    · simp only [ParamFormula.atNat_mul, compileFormulaAux_mul, ParamFormula.numAbs_atNat]
      exact append_rads_spec pf₁.numAbs pf₂.numAbs
        (fun n ↦ by simp) (fun n ↦ by simp) hr₁ hr₂ t ht
  | abs pf₁ ih₁ =>
    obtain ⟨hk₁, hc₁, ⟨B₁, hB₁⟩, hr₁⟩ := ih₁ hpf cur
    set k₁ := (compileFormulaAux d₀ J cur (L 0) (pf₁.atNat 0)).2.1
    have hk_eq : ∀ n, (compileFormulaAux d₀ J cur (L n) (pf₁.abs.atNat n)).2.1 =
        max k₁ 1 := fun n ↦ by
      simp [ParamFormula.atNat_abs, hk₁ n]
    let p_abs : MvPolynomial (Fin (d₀ + J)) ℚ :=
      if h : cur + pf₁.numAbs < J then MvPolynomial.X (Fin.natAdd d₀ ⟨cur + pf₁.numAbs, h⟩) else 0
    refine ⟨fun n ↦ (hk_eq n).trans (hk_eq 0).symm, ?_, ⟨1, fun n ↦ ?_⟩, fun t ht ↦ ?_⟩
    · refine (Computable.const p_abs).of_eq fun n ↦ ?_
      simp [p_abs, ParamFormula.atNat_abs, compileFormulaAux_abs, ParamFormula.numAbs_atNat]
    · simp only [ParamFormula.atNat_abs, compileFormulaAux_abs, ParamFormula.numAbs_atNat]
      split_ifs <;> simp
    · rcases lt_or_ge t pf₁.numAbs with hlt | hge
      · obtain ⟨hk_t, hc_t, ⟨B_t, hB_t⟩⟩ := hr₁ t hlt
        refine ⟨fun n ↦ ?_, hc_t.of_eq fun n ↦ ?_, ⟨B_t, fun n ↦ ?_⟩⟩
        · simp only [ParamFormula.atNat_abs, compileFormulaAux_abs, ParamFormula.numAbs_atNat]
          rw [List.getElem_append_left (by simp [hlt]),
            List.getElem_append_left (by simp [hlt])]
          exact hk_t n
        · simp only [ParamFormula.atNat_abs, compileFormulaAux_abs, ParamFormula.numAbs_atNat]
          rw [List.getElem_append_left (by simp [hlt])]
        · simp only [ParamFormula.atNat_abs, compileFormulaAux_abs, ParamFormula.numAbs_atNat]
          rw [List.getElem_append_left (by simp [hlt])]; exact hB_t n
      · have heq : t = pf₁.numAbs := by simp only [ParamFormula.numAbs_abs] at ht; omega
        subst heq
        have hcomp_N' : Computable (fun n ↦
            if k₁ = 0 then (compileFormulaAux d₀ J cur (L n) (pf₁.atNat n)).1 * liftBase J (L n)
            else (compileFormulaAux d₀ J cur (L n) (pf₁.atNat n)).1) := by
          split_ifs
          · exact hc₁.mul hLlift_c
          · exact hc₁
        refine ⟨fun n ↦ ?_, hcomp_N'.of_eq fun n ↦ ?_, ⟨B₁ + B_L, fun n ↦ ?_⟩⟩
        · simp only [ParamFormula.atNat_abs, compileFormulaAux_abs, ParamFormula.numAbs_atNat]
          rw [List.getElem_append_right (by simp), List.getElem_append_right (by simp)]
          simp only [length_compileFormulaAux, ParamFormula.numAbs_atNat, Nat.sub_self,
            List.getElem_cons_zero, hk₁ n]
          rfl
        · simp only [ParamFormula.atNat_abs, compileFormulaAux_abs, ParamFormula.numAbs_atNat]
          rw [List.getElem_append_right (by simp)]
          simp [length_compileFormulaAux, hk₁ n]
        · simp only [ParamFormula.atNat_abs, compileFormulaAux_abs, ParamFormula.numAbs_atNat]
          rw [List.getElem_append_right (by simp)]
          simp only [length_compileFormulaAux, ParamFormula.numAbs_atNat, Nat.sub_self,
            List.getElem_cons_zero, hk₁ n]
          split_ifs
          · exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hB₁ n) (hLlift_deg n))
          · exact (hB₁ n).trans (Nat.le_add_right B₁ B_L)

private lemma map_numAbs_atNat {d : ℕ} (n : ℕ) :
    (l : List (ParamFormula d)) →
      (l.map (·.atNat n)).map Formula.numAbs = l.map ParamFormula.numAbs
  | [] => rfl
  | pf :: l' => by simp [map_numAbs_atNat n l']

private lemma numW_param_spec {d₀ J : ℕ} (rs : ℕ → RadSystem d₀ J)
    (hfp : ∀ (n : ℕ) (α : Fin d₀), (rs n).fieldPowL α = (rs 0).fieldPowL α)
    (hLlift_c : Computable (fun n ↦ liftBase J (rs n).scaleL))
    (hLlift_deg : ∃ BL : ℕ, ∀ n, (liftBase J (rs n).scaleL).totalDegree ≤ BL)
    (hsD : ∀ j : Fin J,
      Computable (fun n ↦ (rs n).scriptD j) ∧
      ∃ B : ℕ, ∀ n, ((rs n).scriptD j).totalDegree ≤ B)
    (htF : ∀ α : Fin d₀,
      Computable (fun n ↦ (rs n).tildeNumF α) ∧
      ∃ B : ℕ, ∀ n, ((rs n).tildeNumF α).totalDegree ≤ B) :
    ∀ (m : ℕ) (hm : m < J),
      Computable (fun n ↦ (rs n).numW ⟨m, hm⟩) ∧
      ∃ B : ℕ, ∀ n, ((rs n).numW ⟨m, hm⟩).totalDegree ≤ B := by
  obtain ⟨BL, hBL⟩ := hLlift_deg
  have hK_eq : ∀ n, (rs n).maxFieldPowL = (rs 0).maxFieldPowL := fun n ↦ by
    simp only [RadSystem.maxFieldPowL_def]
    exact Finset.sup_congr rfl fun α _ ↦ hfp n α
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    obtain ⟨hcProd, Bprod, hBprod⟩ := computable_degree_fin_prod
      (g := fun (r : Fin m) n ↦ (rs n).scriptD ⟨r.val, lt_trans r.isLt hm⟩)
      (fun r ↦ (hsD _).1) (fun r ↦ (hsD _).2)
    obtain ⟨hcX, BX, hBX⟩ := computable_degree_fin_sum
      (g := fun (α : Fin d₀) n ↦
        MvPolynomial.pderiv (Fin.castAdd J α) ((rs n).scriptD ⟨m, hm⟩) *
          (rs n).tildeNumF α *
          liftBase J (rs n).scaleL ^ ((rs 0).maxFieldPowL - (rs 0).fieldPowL α) *
          ∏ r : Fin m, (rs n).scriptD ⟨r.val, lt_trans r.isLt hm⟩)
      (fun α ↦ (((computable_pderiv _).comp (hsD _).1).mul (htF α).1 |>.mul
        (hLlift_c.pow (Computable.const _))).mul hcProd)
      (fun α ↦ by
        obtain ⟨BsD, hBsD⟩ := (hsD ⟨m, hm⟩).2
        obtain ⟨BtF, hBtF⟩ := (htF α).2
        refine ⟨BsD + BtF + ((rs 0).maxFieldPowL - (rs 0).fieldPowL α) * BL + Bprod, fun n ↦ ?_⟩
        refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ?_ (hBprod n))
        refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ?_
          ((MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hBL n))))
        exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add
          ((MvPolynomial.totalDegree_pderiv_le _ _).trans (Nat.le_trans (Nat.sub_le _ _)
            (hBsD n))) (hBtF n)))
    obtain ⟨hcW, BW, hBW⟩ := computable_degree_fin_sum
      (g := fun (i : Fin m) n ↦
        MvPolynomial.pderiv (Fin.natAdd d₀ ⟨i.val, lt_trans i.isLt hm⟩)
          ((rs n).scriptD ⟨m, hm⟩) *
          (rs n).numW ⟨i.val, lt_trans i.isLt hm⟩ *
          ∏ r : Fin m, if i.val < r.val then (rs n).scriptD ⟨r.val, lt_trans r.isLt hm⟩ else 1)
      (fun i ↦ by
        obtain ⟨hci, _, _⟩ := ih i.val i.isLt (lt_trans i.isLt hm)
        obtain ⟨hcp, _, _⟩ := computable_degree_fin_prod
          (g := fun (r : Fin m) n ↦ if i.val < r.val then
            (rs n).scriptD ⟨r.val, lt_trans r.isLt hm⟩ else 1)
          (fun r ↦ by
            split_ifs
            · exact (hsD _).1
            · exact Computable.const 1)
          (fun r ↦ by
            split_ifs
            · exact (hsD _).2
            · exact ⟨0, fun _ ↦ by simp⟩)
        exact (((computable_pderiv _).comp (hsD _).1).mul hci).mul hcp)
      (fun i ↦ by
        obtain ⟨_, Bi, hBi⟩ := ih i.val i.isLt (lt_trans i.isLt hm)
        obtain ⟨_, Bp, hBp⟩ := computable_degree_fin_prod
          (g := fun (r : Fin m) n ↦ if i.val < r.val then
            (rs n).scriptD ⟨r.val, lt_trans r.isLt hm⟩ else 1)
          (fun r ↦ by
            split_ifs
            · exact (hsD _).1
            · exact Computable.const 1)
          (fun r ↦ by
            split_ifs
            · exact (hsD _).2
            · exact ⟨0, fun _ ↦ by simp⟩)
        obtain ⟨BsD, hBsD⟩ := (hsD ⟨m, hm⟩).2
        refine ⟨BsD + Bi + Bp, fun n ↦ ?_⟩
        refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ?_ (hBp n))
        exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add
          ((MvPolynomial.totalDegree_pderiv_le _ _).trans (Nat.le_trans (Nat.sub_le _ _)
            (hBsD n))) (hBi n)))
    refine ⟨(((Computable.const (MvPolynomial.C (1 / 4 : ℚ) *
        MvPolynomial.X (Fin.natAdd d₀ ⟨m, hm⟩))).mul (hcX.add hcW))).of_eq fun n ↦ ?_,
      ⟨1 + max BX BW, fun n ↦ ?_⟩⟩
    · rw [RadSystem.numW_def, RadSystem.numWRec_def, dite_eq_left hm]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [hK_eq n, hfp n α]
    · rw [RadSystem.numW_def, RadSystem.numWRec_def, dite_eq_left hm]
      refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X]
      · refine (MvPolynomial.totalDegree_add _ _).trans (max_le_max ?_ (hBW n))
        have hsum_eq : (∑ α : Fin d₀,
            MvPolynomial.pderiv (Fin.castAdd J α) ((rs n).scriptD ⟨m, hm⟩) *
              (rs n).tildeNumF α *
              liftBase J (rs n).scaleL ^ ((rs n).maxFieldPowL - (rs n).fieldPowL α) *
              ∏ r : Fin m, (rs n).scriptD ⟨r.val, lt_trans r.isLt hm⟩) =
            ∑ α : Fin d₀,
              MvPolynomial.pderiv (Fin.castAdd J α) ((rs n).scriptD ⟨m, hm⟩) *
                (rs n).tildeNumF α *
                liftBase J (rs n).scaleL ^ ((rs 0).maxFieldPowL - (rs 0).fieldPowL α) *
                ∏ r : Fin m, (rs n).scriptD ⟨r.val, lt_trans r.isLt hm⟩ :=
          Finset.sum_congr rfl fun α _ ↦ by rw [hK_eq n, hfp n α]
        rw [hsum_eq]; exact hBX n

/-- Effective specification for `compileMonitorRadSystem U`: radical counts and exponents are
independent of `n`, and every polynomial component is computable with uniform degree bound. -/
theorem compileMonitorRadSystem_effective {k S : ℕ} (U : RegMachine k S) :
    (∀ (n : ℕ) (α : Fin (3 + 2 * (k + 3))),
      (compileMonitorRadSystem U n).fieldPowL α =
        (compileMonitorRadSystem U 0).fieldPowL α) ∧
    (∀ n : ℕ, (compileMonitorRadSystem U n).outPowL =
      (compileMonitorRadSystem U 0).outPowL) ∧
    (∀ (n : ℕ) (j : Fin (monitorNumRads U)),
      (compileMonitorRadSystem U n).radK j = (compileMonitorRadSystem U 0).radK j) ∧
    (Computable (fun n ↦ (compileMonitorRadSystem U n).scaleL) ∧
      ∃ B : ℕ, ∀ n, (compileMonitorRadSystem U n).scaleL.totalDegree ≤ B) ∧
    (∀ α : Fin (3 + 2 * (k + 3)),
      Computable (fun n ↦ (compileMonitorRadSystem U n).fieldNum α) ∧
      ∃ B : ℕ, ∀ n, ((compileMonitorRadSystem U n).fieldNum α).totalDegree ≤ B) ∧
    (Computable (fun n ↦ (compileMonitorRadSystem U n).outNum) ∧
      ∃ B : ℕ, ∀ n, (compileMonitorRadSystem U n).outNum.totalDegree ≤ B) ∧
    (∀ j : Fin (monitorNumRads U),
      Computable (fun n ↦ (compileMonitorRadSystem U n).radNum j) ∧
      ∃ B : ℕ, ∀ n, ((compileMonitorRadSystem U n).radNum j).totalDegree ≤ B) ∧
    (∀ j : Fin (monitorNumRads U),
      Computable (fun n ↦ (compileMonitorRadSystem U n).DPoly j) ∧
      ∃ B : ℕ, ∀ n, ((compileMonitorRadSystem U n).DPoly j).totalDegree ≤ B) ∧
    (∀ j : Fin (monitorNumRads U),
      Computable (fun n ↦ (compileMonitorRadSystem U n).scriptD j) ∧
      ∃ B : ℕ, ∀ n, ((compileMonitorRadSystem U n).scriptD j).totalDegree ≤ B) ∧
    (∀ α : Fin (3 + 2 * (k + 3)),
      Computable (fun n ↦ (compileMonitorRadSystem U n).tildeNumF α) ∧
      ∃ B : ℕ, ∀ n, ((compileMonitorRadSystem U n).tildeNumF α).totalDegree ≤ B) ∧
    (Computable (fun n ↦ (compileMonitorRadSystem U n).tildeNumO) ∧
      ∃ B : ℕ, ∀ n, (compileMonitorRadSystem U n).tildeNumO.totalDegree ≤ B) ∧
    (∀ j : Fin (monitorNumRads U),
      Computable (fun n ↦ (compileMonitorRadSystem U n).numW j) ∧
      ∃ B : ℕ, ∀ n, ((compileMonitorRadSystem U n).numW j).totalDegree ≤ B) := by
  let d₀ := 3 + 2 * (k + 3)
  let J := monitorNumRads U
  obtain ⟨hLc, BL, hBL⟩ := computable_monitorScalePoly U
  let pfs : List (ParamFormula d₀) :=
    List.ofFn (monitorFieldPF U) ++ [monitorOutputPF k]
  have hpfs_comp : ∀ pf ∈ pfs, pf.IsComputable := by
    intro pf hpf
    simp only [pfs, List.mem_append, List.mem_ofFn, List.mem_singleton] at hpf
    rcases hpf with ⟨idx, rfl⟩ | rfl
    · exact isComputable_monitorFieldPF U idx
    · exact isComputable_monitorOutputPF k
  have hlist : ∀ (l : List (ParamFormula d₀)) (cur : ℕ),
      (∀ pf ∈ l, pf.IsComputable) →
      (∀ (n : ℕ) (r : ℕ) (hr : r < l.length),
        ((compileFormulaList d₀ J cur (monitorScalePoly U n) (l.map (·.atNat n))).1[r]'(by
          rw [length_compileFormulaList_exprs, List.length_map]; exact hr)).2 =
        ((compileFormulaList d₀ J cur (monitorScalePoly U 0) (l.map (·.atNat 0))).1[r]'(by
          rw [length_compileFormulaList_exprs, List.length_map]; exact hr)).2) ∧
      (∀ (r : ℕ) (hr : r < l.length),
        Computable (fun n ↦ ((compileFormulaList d₀ J cur (monitorScalePoly U n)
          (l.map (·.atNat n))).1[r]'(by
            rw [length_compileFormulaList_exprs, List.length_map]; exact hr)).1) ∧
        ∃ B : ℕ, ∀ n, ((compileFormulaList d₀ J cur (monitorScalePoly U n)
          (l.map (·.atNat n))).1[r]'(by
            rw [length_compileFormulaList_exprs, List.length_map]; exact hr)).1.totalDegree ≤
          B) ∧
      (∀ (t : ℕ) (ht : t < (l.map ParamFormula.numAbs).sum),
        (∀ n, ((compileFormulaList d₀ J cur (monitorScalePoly U n) (l.map (·.atNat n))).2[t]'(by
          rw [length_compileFormulaList_rads, map_numAbs_atNat]; exact ht)).1 =
          ((compileFormulaList d₀ J cur (monitorScalePoly U 0) (l.map (·.atNat 0))).2[t]'(by
          rw [length_compileFormulaList_rads, map_numAbs_atNat]; exact ht)).1) ∧
        Computable (fun n ↦ ((compileFormulaList d₀ J cur (monitorScalePoly U n)
          (l.map (·.atNat n))).2[t]'(by
            rw [length_compileFormulaList_rads, map_numAbs_atNat]; exact ht)).2) ∧
        ∃ B : ℕ, ∀ n, ((compileFormulaList d₀ J cur (monitorScalePoly U n)
          (l.map (·.atNat n))).2[t]'(by
            rw [length_compileFormulaList_rads, map_numAbs_atNat]; exact ht)).2.totalDegree ≤
          B) := by
    intro l; induction l with
    | nil =>
      intro cur _
      exact ⟨fun _ _ hr ↦ by simp at hr, fun _ hr ↦ by simp at hr, fun _ ht ↦ by simp at ht⟩
    | cons pf l' ih =>
      intro cur hl
      obtain ⟨hk_pf, hc_pf, hB_pf, hr_pf⟩ :=
        compileFormulaAux_param_spec (monitorScalePoly U) hLc ⟨BL, hBL⟩
          (hl pf List.mem_cons_self) cur
      obtain ⟨hk_l', hcomp_l', hrad_l'⟩ := ih (cur + pf.numAbs) fun q hq ↦
        hl q (List.mem_cons_of_mem pf hq)
      refine ⟨fun n r hr ↦ ?_, fun r hr ↦ ?_, fun t ht ↦ ?_⟩
      · cases r with
        | zero => exact hk_pf n
        | succ r' =>
          simp only [List.map_cons, compileFormulaList_cons, ParamFormula.numAbs_atNat,
            List.getElem_cons_succ]
          exact hk_l' n r' (by simp at hr; omega)
      · cases r with
        | zero => exact ⟨hc_pf, hB_pf⟩
        | succ r' =>
          simp only [List.map_cons, compileFormulaList_cons, ParamFormula.numAbs_atNat,
            List.getElem_cons_succ]
          exact hcomp_l' r' (by simp at hr; omega)
      · rcases lt_or_ge t pf.numAbs with hlt | hge
        · obtain ⟨hkt, hct, ⟨B, hB⟩⟩ := hr_pf t hlt
          refine ⟨fun n ↦ ?_, hct.of_eq fun n ↦ ?_, ⟨B, fun n ↦ ?_⟩⟩
          · simp only [List.map_cons, compileFormulaList_cons]
            rw [List.getElem_append_left (by simp [hlt]),
              List.getElem_append_left (by simp [hlt])]
            exact hkt n
          · simp only [List.map_cons, compileFormulaList_cons]
            rw [List.getElem_append_left (by simp [hlt])]
          · simp only [List.map_cons, compileFormulaList_cons]
            rw [List.getElem_append_left (by simp [hlt])]; exact hB n
        · have ht' : t - pf.numAbs < (l'.map ParamFormula.numAbs).sum := by
            simp only [List.map_cons, List.sum_cons] at ht; omega
          obtain ⟨hkt, hct, ⟨B, hB⟩⟩ := hrad_l' (t - pf.numAbs) ht'
          refine ⟨fun n ↦ ?_, hct.of_eq fun n ↦ ?_, ⟨B, fun n ↦ ?_⟩⟩
          · simp only [List.map_cons, compileFormulaList_cons]
            rw [List.getElem_append_right (by simp [hge]),
              List.getElem_append_right (by simp [hge])]
            simpa [length_compileFormulaAux] using hkt n
          · simp only [List.map_cons, compileFormulaList_cons]
            rw [List.getElem_append_right (by simp [hge])]
            simp [length_compileFormulaAux]
          · simp only [List.map_cons, compileFormulaList_cons]
            rw [List.getElem_append_right (by simp [hge])]
            simpa [length_compileFormulaAux] using hB n
  obtain ⟨hpow_list, hcomp_list, hrad_list⟩ := hlist pfs 0 hpfs_comp
  have hmap_fs : ∀ n, List.ofFn (fun idx ↦ monitorFieldFormula U n idx) ++
      [monitorOutputFormula k] = pfs.map (·.atNat n) := fun n ↦ by
    simp only [pfs, List.map_append, List.map_ofFn, List.map_cons, List.map_nil]
    congr 1
    exact congr_arg List.ofFn (funext fun idx ↦ (monitorFieldPF_atNat U n idx).symm)
  have hpfs_len : pfs.length = d₀ + 1 := by
    dsimp [pfs]; rw [List.length_append, List.length_ofFn, List.length_singleton]
  have hfp : ∀ n α, (compileMonitorRadSystem U n).fieldPowL α =
      (compileMonitorRadSystem U 0).fieldPowL α := fun n α ↦ by
    have hα : α.val < pfs.length := by rw [hpfs_len]; exact α.isLt.trans (Nat.lt_succ_self d₀)
    dsimp only [compileMonitorRadSystem]
    simp only [hmap_fs]
    exact hpow_list n α.val hα
  have hop : ∀ n, (compileMonitorRadSystem U n).outPowL =
      (compileMonitorRadSystem U 0).outPowL := fun n ↦ by
    have hd : d₀ < pfs.length := by rw [hpfs_len]; omega
    dsimp only [compileMonitorRadSystem]
    simp only [hmap_fs]
    exact hpow_list n d₀ hd
  have hrk : ∀ n j, (compileMonitorRadSystem U n).radK j =
      (compileMonitorRadSystem U 0).radK j := fun n j ↦ by
    dsimp only [compileMonitorRadSystem]
    simp only [hmap_fs]
    exact (hrad_list j.val j.isLt).1 n
  have hfn : ∀ α : Fin d₀,
      Computable (fun n ↦ (compileMonitorRadSystem U n).fieldNum α) ∧
      ∃ B : ℕ, ∀ n, ((compileMonitorRadSystem U n).fieldNum α).totalDegree ≤ B := fun α ↦ by
    have hα : α.val < pfs.length := by rw [hpfs_len]; exact α.isLt.trans (Nat.lt_succ_self d₀)
    obtain ⟨hc, ⟨B, hB⟩⟩ := hcomp_list α.val hα
    refine ⟨hc.of_eq fun n ↦ ?_, ⟨B, fun n ↦ ?_⟩⟩
    · dsimp only [compileMonitorRadSystem]; simp only [hmap_fs]; rfl
    · dsimp only [compileMonitorRadSystem]; simp only [hmap_fs]; exact hB n
  have hon : Computable (fun n ↦ (compileMonitorRadSystem U n).outNum) ∧
      ∃ B : ℕ, ∀ n, (compileMonitorRadSystem U n).outNum.totalDegree ≤ B := by
    have hd : d₀ < pfs.length := by rw [hpfs_len]; omega
    obtain ⟨hc, ⟨B, hB⟩⟩ := hcomp_list d₀ hd
    refine ⟨hc.of_eq fun n ↦ ?_, ⟨B, fun n ↦ ?_⟩⟩
    · dsimp only [compileMonitorRadSystem]; simp only [hmap_fs]; rfl
    · dsimp only [compileMonitorRadSystem]; simp only [hmap_fs]; exact hB n
  have hrn : ∀ j : Fin J,
      Computable (fun n ↦ (compileMonitorRadSystem U n).radNum j) ∧
      ∃ B : ℕ, ∀ n, ((compileMonitorRadSystem U n).radNum j).totalDegree ≤ B := fun j ↦ by
    obtain ⟨_, hc, ⟨B, hB⟩⟩ := hrad_list j.val j.isLt
    refine ⟨hc.of_eq fun n ↦ ?_, ⟨B, fun n ↦ ?_⟩⟩
    · dsimp only [compileMonitorRadSystem]; simp only [hmap_fs]; rfl
    · dsimp only [compileMonitorRadSystem]; simp only [hmap_fs]; exact hB n
  have hLlift_c : Computable (fun n ↦ liftBase J (monitorScalePoly U n)) :=
    (MvPolynomial.computable_rename_fin (Fin.castAdd J)).comp hLc
  have hD : ∀ j : Fin J,
      Computable (fun n ↦ (compileMonitorRadSystem U n).DPoly j) ∧
      ∃ B : ℕ, ∀ n, ((compileMonitorRadSystem U n).DPoly j).totalDegree ≤ B := fun j ↦ by
    obtain ⟨hcN, BN, hBN⟩ := hrn j
    set kj := (compileMonitorRadSystem U 0).radK j
    refine ⟨((hcN.pow (Computable.const 2)).add
        (hLlift_c.pow (Computable.const (2 * kj - 2)))).of_eq fun n ↦ ?_,
      ⟨max (2 * BN) ((2 * kj - 2) * BL), fun n ↦ ?_⟩⟩
    · rw [RadSystem.DPoly_def, hrk n j]; rfl
    · rw [RadSystem.DPoly_def, hrk n j]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le_max ?_ ?_)
      · exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 (hBN n))
      · exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _
          ((MvPolynomial.totalDegree_rename_le _ _).trans (hBL n)))
  have hsubSq : Computable (fun p : MvPolynomial (Fin (d₀ + J)) ℚ ↦
      MvPolynomial.eval₂ MvPolynomial.C (RadSystem.subSq d₀ J) p) :=
    (MvPolynomial.computable₂_eval₂_fin (d₀ + J) (MvPolynomial.computable_C_fin (d₀ + J))).comp
      (Computable.const (RadSystem.subSq d₀ J)) Computable.id
  have haeval_subSq : ∀ (f : ℕ → MvPolynomial (Fin (d₀ + J)) ℚ),
      Computable f → (∃ B : ℕ, ∀ n, (f n).totalDegree ≤ B) →
      Computable (fun n ↦ MvPolynomial.aeval (RadSystem.subSq d₀ J) (f n)) ∧
      ∃ B : ℕ, ∀ n, (MvPolynomial.aeval (RadSystem.subSq d₀ J) (f n)).totalDegree ≤ B := by
    intro f hfc ⟨B, hB⟩
    refine ⟨(hsubSq.comp hfc).of_eq fun n ↦ by
      simp [MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq], ⟨B * 2, fun n ↦ ?_⟩⟩
    refine (totalDegree_aeval_le _ _ 2 fun v ↦ ?_).trans (Nat.mul_le_mul_right 2 (hB n))
    refine Fin.addCases (fun α ↦ ?_) (fun j ↦ ?_) v
    · simp
    · simp
  have hsD : ∀ j : Fin J,
      Computable (fun n ↦ (compileMonitorRadSystem U n).scriptD j) ∧
      ∃ B : ℕ, ∀ n, ((compileMonitorRadSystem U n).scriptD j).totalDegree ≤ B := fun j ↦
    haeval_subSq _ (hD j).1 (hD j).2
  have htF : ∀ α : Fin d₀,
      Computable (fun n ↦ (compileMonitorRadSystem U n).tildeNumF α) ∧
      ∃ B : ℕ, ∀ n, ((compileMonitorRadSystem U n).tildeNumF α).totalDegree ≤ B := fun α ↦
    haeval_subSq _ (hfn α).1 (hfn α).2
  have htO : Computable (fun n ↦ (compileMonitorRadSystem U n).tildeNumO) ∧
      ∃ B : ℕ, ∀ n, (compileMonitorRadSystem U n).tildeNumO.totalDegree ≤ B :=
    haeval_subSq _ hon.1 hon.2
  have hnumW := numW_param_spec (compileMonitorRadSystem U) hfp hLlift_c
    ⟨BL, fun n ↦ (MvPolynomial.totalDegree_rename_le _ _).trans (hBL n)⟩ hsD htF
  exact ⟨hfp, hop, hrk, ⟨hLc, BL, hBL⟩, hfn, hon, hrn, hD, hsD, htF, htO,
    fun j ↦ hnumW j.val j.isLt⟩

end EffectiveMonitorRads

end Papers.arxiv_2609_22058
