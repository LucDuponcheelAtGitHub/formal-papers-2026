module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Klein, Mario Ohlberger, Thomas
   Schuster, "Adaptive Reduced-Basis Trust-Region Methods for Defect Identification in Elastic
   Materials", arXiv:2605.19896 (v1), https://arxiv.org/abs/2605.19896. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19896.StoredEnergy

/-!
# Aluminum Thin-Plate Geometry, Trilinear B-Splines, and Stored Energy (`arXiv:2605.19896v1`)

Formalization of the Section 5.1 aluminum thin-plate geometry, physical parameters, admissible
box `\mathscr{Q}_{\mathrm{ad}}`, trilinear hat/B-spline partition of unity `\nu_{ijk}`, and
induced stored-energy and affine elasticity systems from *Adaptive Reduced-Basis Trust-Region
Methods for Defect Identification in Elastic Materials* (`arXiv:2605.19896v1`) under standard
Lean axioms:

* Thin-plate spatial domain `\Omega = (-0.1, 0.1) \times (-15, 15) \times (-15, 15)` clamped on
  `y = \pm 15 \lor z = \pm 15` (`plateConfig`), Lamé parameters `\lambda = 2.18 \cdot 10^{10}`,
  `\mu = 1.12 \cdot 10^{10}`, density `\rho = 2700`, time horizon `T = 16`, `K = 64`,
  `\Delta t = 1/4`, `\zeta = 1/2`, finite-element dimension `N_h = 55815`, and parameter dimension
  `N_Q = 3721 = 61 \times 61`.
* Trilinear tensor-product hat/B-spline basis `\nu_{ijk}` forming a partition of unity on `\Omega`
  and inducing `plateStoredEnergySystem` and `plateAffineSystem`.

## Main declarations

* `Papers.arxiv_2605_19896.plateBoxMin`, `Papers.arxiv_2605_19896.plateBoxMax`,
  `Papers.arxiv_2605_19896.plateOmega`, `Papers.arxiv_2605_19896.plateClampingSet`,
  `Papers.arxiv_2605_19896.plateConfig`, `Papers.arxiv_2605_19896.plateLam`,
  `Papers.arxiv_2605_19896.plateMu`, `Papers.arxiv_2605_19896.plateAdmissibleSet`.
* `Papers.arxiv_2605_19896.hat1D`, `Papers.arxiv_2605_19896.plateSplineWeight`,
  `Papers.arxiv_2605_19896.sum_plateSplineWeight_eq_one`,
  `Papers.arxiv_2605_19896.plateBasisWeight`,
  `Papers.arxiv_2605_19896.plateStoredEnergySystem`,
  `Papers.arxiv_2605_19896.plateAffineSystem`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.19896v1`), Section 5.1
(`main.tex:1150-1199`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_19896

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix NNReal

/-! ### 1. Aluminum Plate Geometry, Physical Constants, and Clamping Boundary -/

section PlateGeometry

/-- Lower coordinate bounds `(-0.1, -15, -15)` for the thin-plate domain `\Omega`. -/
def plateBoxMin : Fin 3 → ℝ := ![(-0.1 : ℝ), -15, -15]

/-- Upper coordinate bounds `(0.1, 15, 15)` for the thin-plate domain `\Omega`. -/
def plateBoxMax : Fin 3 → ℝ := ![(0.1 : ℝ), 15, 15]

lemma plateBoxMin_def : plateBoxMin = ![(-0.1 : ℝ), -15, -15] := by
  unfold plateBoxMin; rfl

lemma plateBoxMax_def : plateBoxMax = ![(0.1 : ℝ), 15, 15] := by
  unfold plateBoxMax; rfl

lemma plateBoxMin_lt_plateBoxMax (i : Fin 3) : plateBoxMin i < plateBoxMax i := by
  fin_cases i <;> simp [plateBoxMin, plateBoxMax]; norm_num

/-- Open thin-plate domain `\Omega = (-0.1, 0.1) \times (-15, 15) \times (-15, 15)`. -/
def plateOmega : Opens (EuclideanSpace ℝ (Fin 3)) :=
  TauCeti.polyhedronBox plateBoxMin plateBoxMax

lemma plateOmega_def : plateOmega = TauCeti.polyhedronBox plateBoxMin plateBoxMax := by
  unfold plateOmega; rfl

/-- Clamped lateral boundary `\Gamma = \{ (x, y, z) \in \partial\Omega \mid y = \pm 15 \lor
z = \pm 15 \}` (`main.tex:1154-1156`). -/
def plateClampingSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x ∈ frontier (plateOmega : Set (EuclideanSpace ℝ (Fin 3))) | |x 1| = 15 ∨ |x 2| = 15}

lemma plateClampingSet_measurable : MeasurableSet plateClampingSet := by
  have h1 : MeasurableSet {x : EuclideanSpace ℝ (Fin 3) | |x 1| = 15} :=
    (isClosed_eq ((PiLp.continuous_apply 2 _ 1).abs) continuous_const).measurableSet
  have h2 : MeasurableSet {x : EuclideanSpace ℝ (Fin 3) | |x 2| = 15} :=
    (isClosed_eq ((PiLp.continuous_apply 2 _ 2).abs) continuous_const).measurableSet
  exact isClosed_frontier.measurableSet.inter (h1.union h2)

lemma plateClampingSet_surface_pos :
    0 < TauCeti.PDE.euclideanSurfaceMeasure
      (plateOmega : Set (EuclideanSpace ℝ (Fin 3))) plateClampingSet := by
  have hface := MeasureTheory.euclideanSurfaceMeasure_polyhedronBox_face_pos
    (d := 3) (by omega) plateBoxMin_lt_plateBoxMax 1 (v := -15)
    (Or.inl (by simp [plateBoxMin]))
  refine hface.trans_le (measure_mono ?_)
  rintro x ⟨hx_fr, hx1⟩
  refine ⟨hx_fr, Or.inl ?_⟩
  rw [hx1]; norm_num

/-- Thin-plate mass density `\rho = 2700\,\mathrm{kg/m}^3` (`main.tex:1175`). -/
@[expose] def plateDensity : ℝ := 2700

/-- First Lamé parameter `\lambda = 2.18 \times 10^{10}\,\mathrm{N/m}^2` (`main.tex:1175`). -/
@[expose] def plateLam : ℝ := 2.18e10

/-- Second Lamé parameter (shear modulus) `\mu = 1.12 \times 10^{10}\,\mathrm{N/m}^2`
(`main.tex:1175`). -/
@[expose] def plateMu : ℝ := 1.12e10

/-- Rescaled time horizon `T = 16` (`main.tex:1157`). -/
@[expose] def plateTimeHorizon : ℝ := 16

/-- Number of uniform time steps `K = 64` (`main.tex:1157`). -/
@[expose] def plateSteps : ℕ := 64

/-- Uniform time-step size `\Delta t = 16 / 64 = 1/4` (`main.tex:1157`). -/
@[expose] def plateDt : ℝ := 1 / 4

/-- Crank--Nicolson temporal integration weight `\zeta = 1/2` (`main.tex:1157`). -/
@[expose] def plateZeta : ℝ := 1 / 2

/-- Number of mesh nodes in the thickness (`x`) direction: `N_x = 5` (`4` intervals). -/
@[expose] def plateNx : ℕ := 5

/-- Number of mesh nodes in the `y` direction: `N_y = 61` (`60` intervals). -/
@[expose] def plateNy : ℕ := 61

/-- Number of mesh nodes in the `z` direction: `N_z = 61` (`60` intervals). -/
@[expose] def plateNz : ℕ := 61

/-- Total vector-valued finite-element degrees of freedom `N_h = 3 \cdot 5 \cdot 61 \cdot 61 =
55815` (`main.tex:1157`). -/
@[expose] def plateVDoF : ℕ := 55815

/-- Number of upper-layer delamination parameters `N_Q = N_y N_z = 3721` (`main.tex:1181`). -/
@[expose] def plateNQ : ℕ := 3721

/-- Lower admissible parameter bound `q_a = 10^{-20}` (`main.tex:1189`). -/
@[expose] def plateQa : ℝ := 1e-20

/-- Upper admissible parameter bound `q_b = 10^{20}` (`main.tex:1189`). -/
@[expose] def plateQb : ℝ := 1e20

lemma plateDensity_def : plateDensity = 2700 := rfl
lemma plateLam_def : plateLam = 2.18e10 := rfl
lemma plateMu_def : plateMu = 1.12e10 := rfl
lemma plateTimeHorizon_def : plateTimeHorizon = 16 := rfl
lemma plateSteps_def : plateSteps = 64 := rfl
lemma plateDt_def : plateDt = 1 / 4 := rfl
lemma plateZeta_def : plateZeta = 1 / 2 := rfl
lemma plateQa_def : plateQa = 1e-20 := rfl
lemma plateQb_def : plateQb = 1e20 := rfl

lemma plateDoF_counts :
    3 * plateNx * plateNy * plateNz = plateVDoF ∧ plateNy * plateNz = plateNQ := by
  norm_num [plateNx, plateNy, plateNz, plateVDoF, plateNQ]

lemma plateT_pos : (0 : ℝ) < plateTimeHorizon := by
  norm_num [plateTimeHorizon]

/-- Concrete `ElasticBodyConfig` for the thin aluminum plate of Section 5.1. -/
def plateConfig : ElasticBodyConfig where
  Ω := plateOmega
  hbdd_lipschitz := MeasureTheory.isBoundedLipschitzDomain_polyhedronBox (by norm_num) _ _
  hconn := MeasureTheory.isConnected_polyhedronBox plateBoxMin_lt_plateBoxMax
  ΓD := plateClampingSet
  hΓD_meas := plateClampingSet_measurable
  hΓD_sub := fun _ hx ↦ hx.1
  hΓD_pos := plateClampingSet_surface_pos
  ρ := plateDensity
  hρ_pos := by norm_num [plateDensity]

lemma plateConfig_Omega : plateConfig.Ω = plateOmega := by unfold plateConfig; rfl

lemma plateConfig_rho : plateConfig.ρ = plateDensity := by unfold plateConfig; rfl

/-- Admissible parameter box `\mathscr{Q}_{\mathrm{ad}} = [10^{-20}, 10^{20}]^{3721}`
(`main.tex:1189`). -/
def plateAdmissibleSet : Set (ParamQ plateNQ) :=
  Qad (fun _ ↦ plateQa) (fun _ ↦ plateQb)

lemma plateAdmissibleSet_def :
    plateAdmissibleSet = Qad (fun _ ↦ plateQa) (fun _ ↦ plateQb) := by
  unfold plateAdmissibleSet; rfl

@[simp]
lemma mem_plateAdmissibleSet_iff {q : ParamQ plateNQ} :
    q ∈ plateAdmissibleSet ↔ ∀ p, plateQa ≤ q p ∧ q p ≤ plateQb := by
  rw [plateAdmissibleSet, mem_Qad_iff]

end PlateGeometry

/-! ### 2. Trilinear B-Spline Partition of Unity & Plate Stored-Energy System -/

section BSplineStoredEnergy

/-- 1D piecewise-linear nodal hat function on a uniform grid of `n` intervals (`n + 1` nodes)
over `[a, b]`. -/
def hat1D (a b : ℝ) (n : ℕ) (i : Fin (n + 1)) (t : ℝ) : ℝ :=
  if n = 0 then 1 else
    let h := (b - a) / (n : ℝ)
    let x := a + (i : ℝ) * h
    max 0 (1 - |t - x| / h)

lemma hat1D_nonneg (a b : ℝ) (n : ℕ) (i : Fin (n + 1)) (t : ℝ) : 0 ≤ hat1D a b n i t := by
  unfold hat1D
  split_ifs
  · exact zero_le_one
  · exact le_max_left _ _

lemma hat1D_le_one {a b : ℝ} (hab : a ≤ b) (n : ℕ) (i : Fin (n + 1)) (t : ℝ) :
    hat1D a b n i t ≤ 1 := by
  unfold hat1D
  split_ifs with hn
  · exact le_rfl
  · refine max_le zero_le_one ?_
    have hh : 0 ≤ (b - a) / (n : ℝ) := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg n)
    have hdiv : 0 ≤ |t - (a + (i : ℝ) * ((b - a) / (n : ℝ)))| / ((b - a) / (n : ℝ)) :=
      div_nonneg (abs_nonneg _) hh
    linarith

lemma continuous_hat1D (a b : ℝ) (n : ℕ) (i : Fin (n + 1)) :
    Continuous (hat1D a b n i) := by
  unfold hat1D
  split_ifs
  · exact continuous_const
  · exact continuous_const.max (continuous_const.sub
      (((continuous_id.sub continuous_const).abs).div_const _))

/-- Sum of adjacent nodal hat functions over `t ∈ [a, b]` equals `1`. -/
lemma sum_hat1D_eq_one {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : t ∈ Icc a b) : ∑ i : Fin (n + 1), hat1D a b n i t = 1 := by
  have hn_ne : n ≠ 0 := hn.ne'
  set h : ℝ := (b - a) / (n : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hn)
  have hh_ne : h ≠ 0 := hh_pos.ne'
  let k : ℕ := min (Nat.floor ((t - a) / h)) (n - 1)
  have hk_lt : k < n := lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hn zero_lt_one)
  have hk_lo : a + (k : ℝ) * h ≤ t := by
    have hk_le : (k : ℝ) ≤ (t - a) / h := by
      have hk_nat : k ≤ Nat.floor ((t - a) / h) := Nat.min_le_left _ _
      exact (Nat.cast_le.mpr hk_nat).trans
        (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht.1) hh_pos.le))
    have hmul := (le_div_iff₀ hh_pos).mp hk_le
    linarith
  have hk_hi : t ≤ a + ((k + 1 : ℕ) : ℝ) * h := by
    by_cases hfl : Nat.floor ((t - a) / h) ≤ n - 1
    · have hk_eq : k = Nat.floor ((t - a) / h) := Nat.min_eq_left hfl
      have hlt : (t - a) / h < ((k + 1 : ℕ) : ℝ) := by
        rw [hk_eq]; exact Nat.lt_succ_floor ((t - a) / h)
      have hmul := (div_lt_iff₀ hh_pos).mp hlt
      linarith
    · have hk_eq : k = n - 1 := Nat.min_eq_right (Nat.le_of_not_ge hfl)
      have hkn : k + 1 = n := by omega
      rw [hkn]
      calc t ≤ b := ht.2
        _ = a + (n : ℝ) * h := by
          dsimp [h]; field_simp [(Nat.cast_pos.mpr hn).ne']; ring
  let k0 : Fin (n + 1) := ⟨k, Nat.lt_succ_of_lt hk_lt⟩
  let k1 : Fin (n + 1) := ⟨k + 1, Nat.succ_lt_succ hk_lt⟩
  have hne_01 : k0 ≠ k1 := by
    intro h0
    have hval : k = k + 1 := congrArg Fin.val h0
    omega
  have hzero : ∀ i : Fin (n + 1), i ≠ k0 → i ≠ k1 → hat1D a b n i t = 0 := by
    intro i hi0 hi1
    simp only [hat1D, hn_ne, ↓reduceIte]
    change max 0 (1 - |t - (a + (i.1 : ℝ) * h)| / h) = 0
    rw [max_eq_left_iff, sub_nonpos, one_le_div hh_pos]
    have hi0' : i.1 ≠ k := fun heq ↦ hi0 (Fin.ext heq)
    have hi1' : i.1 ≠ k + 1 := fun heq ↦ hi1 (Fin.ext heq)
    have hcases : i.1 + 1 ≤ k ∨ k + 1 + 1 ≤ i.1 := by omega
    rcases hcases with hleft | hright
    · have hil : ((i.1 : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast hleft
      have hdiff : h ≤ t - (a + (i.1 : ℝ) * h) := by nlinarith
      exact hdiff.trans (le_abs_self _)
    · have hir : ((k + 1 : ℕ) : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast hright
      push_cast at hir hk_hi
      have hdiff : h ≤ a + (i.1 : ℝ) * h - t := by
        have h1 : (k : ℝ) * h + 2 * h ≤ (i.1 : ℝ) * h := by nlinarith
        linarith
      exact hdiff.trans (by rw [abs_sub_comm]; exact le_abs_self _)
  rw [Finset.sum_eq_add k0 k1 hne_01]
  · have h0val : hat1D a b n k0 t = 1 - (t - (a + (k : ℝ) * h)) / h := by
      simp only [hat1D, hn_ne, ↓reduceIte, k0]
      change max 0 (1 - |t - (a + (k : ℝ) * h)| / h) = _
      rw [abs_of_nonneg (sub_nonneg.mpr hk_lo), max_eq_right]
      rw [sub_nonneg, div_le_one hh_pos]; push_cast at hk_hi; linarith
    have h1val : hat1D a b n k1 t = 1 - ((a + ((k + 1 : ℕ) : ℝ) * h) - t) / h := by
      simp only [hat1D, hn_ne, ↓reduceIte, k1]
      change max 0 (1 - |t - (a + ((k + 1 : ℕ) : ℝ) * h)| / h) = _
      rw [abs_of_nonpos (sub_nonpos.mpr hk_hi), neg_sub, max_eq_right]
      rw [sub_nonneg, div_le_one hh_pos]; push_cast at hk_lo ⊢; linarith
    rw [h0val, h1val]
    push_cast
    field_simp [hh_ne]
    ring
  · intro i _ hi
    exact hzero i hi.1 hi.2
  · intro hk0; exact absurd (Finset.mem_univ k0) hk0
  · intro hk1; exact absurd (Finset.mem_univ k1) hk1

/-- Trilinear B-spline basis weight `\nu_{ijk}(x)` on `\Omega = [-0.1, 0.1] \times [-15, 15]^2`
(`4 \times 60 \times 60` trilinear grid, `main.tex:1157-1166`). -/
def plateSplineWeight (i : Fin 5) (j : Fin 61) (k : Fin 61)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  hat1D (-0.1) 0.1 4 i (x 0) * hat1D (-15) 15 60 j (x 1) * hat1D (-15) 15 60 k (x 2)

lemma plateSplineWeight_nonneg (i : Fin 5) (j k : Fin 61)
    (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ plateSplineWeight i j k x :=
  mul_nonneg (mul_nonneg (hat1D_nonneg _ _ _ _ _) (hat1D_nonneg _ _ _ _ _))
    (hat1D_nonneg _ _ _ _ _)

lemma plateSplineWeight_le_one (i : Fin 5) (j k : Fin 61)
    (x : EuclideanSpace ℝ (Fin 3)) : plateSplineWeight i j k x ≤ 1 := by
  have h0 := hat1D_le_one (by norm_num : (-0.1 : ℝ) ≤ 0.1) 4 i (x 0)
  have h1 := hat1D_le_one (by norm_num : (-15 : ℝ) ≤ 15) 60 j (x 1)
  have h2 := hat1D_le_one (by norm_num : (-15 : ℝ) ≤ 15) 60 k (x 2)
  have h01 : hat1D (-0.1) 0.1 4 i (x 0) * hat1D (-15) 15 60 j (x 1) ≤ 1 :=
    (mul_le_mul h0 h1 (hat1D_nonneg _ _ _ _ _) zero_le_one).trans_eq (one_mul 1)
  exact (mul_le_mul h01 h2 (hat1D_nonneg _ _ _ _ _) zero_le_one).trans_eq (one_mul 1)

lemma continuous_plateSplineWeight (i : Fin 5) (j k : Fin 61) :
    Continuous (plateSplineWeight i j k) :=
  ((continuous_hat1D (-0.1) 0.1 4 i).comp (PiLp.continuous_apply 2 _ 0)).mul
    ((continuous_hat1D (-15) 15 60 j).comp (PiLp.continuous_apply 2 _ 1)) |>.mul
    ((continuous_hat1D (-15) 15 60 k).comp (PiLp.continuous_apply 2 _ 2))

/-- Trilinear partition-of-unity identity `\sum_{i,j,k} \nu_{ijk}(x) = 1` on `\Omega`
(`main.tex:1164-1166`). -/
lemma sum_plateSplineWeight_eq_one {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ (plateOmega : Set (EuclideanSpace ℝ (Fin 3)))) :
    ∑ i : Fin 5, ∑ j : Fin 61, ∑ k : Fin 61, plateSplineWeight i j k x = 1 := by
  have hmem := TauCeti.mem_polyhedronBox_iff.mp hx
  have hx0 : x 0 ∈ Icc (-0.1 : ℝ) 0.1 :=
    ⟨(hmem 0).1.le.trans_eq (by rfl), (hmem 0).2.le.trans_eq (by rfl)⟩
  have hx1 : x 1 ∈ Icc (-15 : ℝ) 15 :=
    ⟨(hmem 1).1.le.trans_eq (by rfl), (hmem 1).2.le.trans_eq (by rfl)⟩
  have hx2 : x 2 ∈ Icc (-15 : ℝ) 15 :=
    ⟨(hmem 2).1.le.trans_eq (by rfl), (hmem 2).2.le.trans_eq (by rfl)⟩
  have hs0 : ∑ i : Fin 5, hat1D (-0.1) 0.1 4 i (x 0) = 1 :=
    sum_hat1D_eq_one (by norm_num) (by omega) hx0
  have hs1 : ∑ j : Fin 61, hat1D (-15) 15 60 j (x 1) = 1 :=
    sum_hat1D_eq_one (by norm_num) (by omega) hx1
  have hs2 : ∑ k : Fin 61, hat1D (-15) 15 60 k (x 2) = 1 :=
    sum_hat1D_eq_one (by norm_num) (by omega) hx2
  calc ∑ i : Fin 5, ∑ j : Fin 61, ∑ k : Fin 61, plateSplineWeight i j k x
      = ∑ i : Fin 5, ∑ j : Fin 61,
          (hat1D (-0.1) 0.1 4 i (x 0) * hat1D (-15) 15 60 j (x 1)) *
            ∑ k : Fin 61, hat1D (-15) 15 60 k (x 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]; rfl
    _ = ∑ i : Fin 5, hat1D (-0.1) 0.1 4 i (x 0) * ∑ j : Fin 61, hat1D (-15) 15 60 j (x 1) := by
          simp_rw [hs2, mul_one, ← Finset.mul_sum]
    _ = 1 := by simp_rw [hs1, mul_one, hs0]

/-- Equivalence between `Fin 3721` and `Fin 61 × Fin 61` indexing upper-layer `(j, k)` nodes. -/
def plateParamEquiv : Fin plateNQ ≃ Fin 61 × Fin 61 :=
  (Fin.castOrderIso (by norm_num [plateNQ] : plateNQ = 61 * 61)).toEquiv.trans finProdFinEquiv.symm

/-- Background (`i ≥ 1`) spatial weight `w_0(x) = \sum_{i=1}^4 \sum_{j,k} \nu_{ijk}(x)`. -/
def plateBgWeight (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 61, ∑ k : Fin 61, plateSplineWeight i.succ j k x

/-- Upper-layer (`i = 0`) basis weight `w_p(x) = \nu_{0, j(p), k(p)}(x)` for `p : Fin plateNQ`
(`main.tex:1176-1182`). -/
def plateBasisWeight (p : Fin plateNQ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  plateSplineWeight 0 (plateParamEquiv p).1 (plateParamEquiv p).2 x

lemma plateBgWeight_nonneg (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ plateBgWeight x :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ plateSplineWeight_nonneg _ _ _ _

lemma plateBgWeight_le_one (x : EuclideanSpace ℝ (Fin 3))
    (hmem : x ∈ (plateOmega : Set (EuclideanSpace ℝ (Fin 3)))) : plateBgWeight x ≤ 1 := by
  have hsum := sum_plateSplineWeight_eq_one hmem
  rw [Fin.sum_univ_succ] at hsum
  have h0_nn : 0 ≤ ∑ j : Fin 61, ∑ k : Fin 61, plateSplineWeight 0 j k x :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ plateSplineWeight_nonneg _ _ _ _
  dsimp [plateBgWeight]
  linarith

lemma continuous_plateBgWeight : Continuous plateBgWeight :=
  continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    continuous_finsetSum _ fun k _ ↦ continuous_plateSplineWeight i.succ j k

lemma plateBasisWeight_nonneg (p : Fin plateNQ) (x : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ plateBasisWeight p x :=
  plateSplineWeight_nonneg _ _ _ _

lemma plateBasisWeight_le_one (p : Fin plateNQ) (x : EuclideanSpace ℝ (Fin 3)) :
    plateBasisWeight p x ≤ 1 :=
  plateSplineWeight_le_one _ _ _ _

lemma continuous_plateBasisWeight (p : Fin plateNQ) : Continuous (plateBasisWeight p) :=
  continuous_plateSplineWeight _ _ _

lemma plateBgWeight_add_sum_plateBasisWeight {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ (plateOmega : Set (EuclideanSpace ℝ (Fin 3)))) :
    plateBgWeight x + ∑ p : Fin plateNQ, plateBasisWeight p x = 1 := by
  have hsum := sum_plateSplineWeight_eq_one hx
  rw [Fin.sum_univ_succ] at hsum
  have hprod : (∑ p : Fin plateNQ, plateBasisWeight p x) =
      ∑ j : Fin 61, ∑ k : Fin 61, plateSplineWeight 0 j k x := by
    rw [← Fintype.sum_prod_type',
      ← Equiv.sum_comp plateParamEquiv.symm (fun p : Fin plateNQ ↦ plateBasisWeight p x)]
    refine Finset.sum_congr rfl fun jk _ ↦ ?_
    dsimp [plateBasisWeight]
    rw [Equiv.apply_symm_apply]
  rw [hprod]; dsimp [plateBgWeight]; linarith

/-- Coercivity lower bound `\kappa_p = 2\mu` of the isotropic stored energy `\hat{C}(Y)`
(`main.tex:1185`). -/
def plateHatKappa : ℝ := 2 * plateMu

/-- Essential upper bound `\mu_p = 3\lambda + 2\mu` of the isotropic stored energy `\hat{C}(Y)`
(`main.tex:1185`). -/
def plateHatMu : ℝ := 3 * plateLam + 2 * plateMu

private lemma plateHatIso_nonneg (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    0 ≤ frobeniusInner (isotropicTensor plateMu plateLam Y) Y := by
  simp only [isotropicTensor_apply, frobeniusInner_add_left, frobeniusInner_smul_left,
    frobeniusInner_one_left]
  rw [← frobeniusInner_symPart3_right (symPart3_transpose Y), ← trace_symPart3 Y,
    ← frobeniusNormSq_def]
  have hlam : 0 ≤ plateLam := by norm_num [plateLam]
  have hmu : 0 ≤ 2 * plateMu := by norm_num [plateMu]
  have htr_sq : 0 ≤ (Matrix.trace (symPart3 Y)) ^ 2 := sq_nonneg (Matrix.trace (symPart3 Y))
  have hterm1 : 0 ≤ 2 * plateMu * frobeniusNormSq (symPart3 Y) :=
    mul_nonneg hmu (frobeniusNormSq_nonneg _)
  have hterm2 : 0 ≤ plateLam * (Matrix.trace (symPart3 Y)) ^ 2 := mul_nonneg hlam htr_sq
  nlinarith

/-- Spatial-weight scaling of a scalar continuous weight `0 ≤ w(x) ≤ w_max` on `plateConfig`
multiplying the isotropic Hooke--Lamé tensor `isotropicTensor plateMu plateLam`. -/
def plateWeightedIsoComponent (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hw_cont : Continuous w) (hw_nn : ∀ x, 0 ≤ w x) (w_max : ℝ) (hw_max_nn : 0 ≤ w_max)
    (hw_le : ∀ x ∈ (plateConfig.Ω : Set (EuclideanSpace ℝ (Fin 3))), w x ≤ w_max) :
    StoredEnergyComponent plateConfig where
  tensor x := w x • isotropicTensor plateMu plateLam
  aestronglyMeasurable_entry Y i j :=
    ((hw_cont.mul continuous_const).aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun x ↦ by
        simp only [LinearMap.smul_apply, Matrix.smul_apply, smul_eq_mul]
        rfl)
  minorSymmLeft x Y := by
    simp only [LinearMap.smul_apply, isotropicTensor_apply, symPart3_idem, trace_symPart3]
  minorSymmRight x Y := by
    simp only [LinearMap.smul_apply, isotropicTensor_apply, Matrix.transpose_smul,
      Matrix.transpose_add, symPart3_transpose, Matrix.transpose_one]
  majorSymm x Y Z := by
    simp only [LinearMap.smul_apply, isotropicTensor_apply, frobeniusInner_smul_left,
      frobeniusInner_smul_right, frobeniusInner_add_left, frobeniusInner_add_right,
      frobeniusInner_one_left, frobeniusInner_one_right]
    conv_lhs => rw [← frobeniusInner_symPart3_right (symPart3_transpose Y)]
    conv_rhs => rw [← frobeniusInner_symPart3_left (symPart3_transpose Z)]
    rw [frobeniusInner_comm (symPart3 Y) (symPart3 Z)]; ring
  α := 0
  β := w_max * plateHatMu
  hα_nonneg := le_rfl
  hβ_nonneg := mul_nonneg hw_max_nn (by norm_num [plateHatMu, plateLam, plateMu])
  coercive_ae := by
    filter_upwards with x Y
    rw [zero_mul, LinearMap.smul_apply, frobeniusInner_smul_left]
    exact mul_nonneg (hw_nn x) (plateHatIso_nonneg Y)
  bounded_ae := by
    rw [ae_restrict_iff' plateConfig.Ω.isOpen.measurableSet]
    filter_upwards with x hx Y
    rw [LinearMap.smul_apply, frobeniusInner_smul_left]
    have hle_hat : frobeniusInner (isotropicTensor plateMu plateLam Y) Y ≤
        plateHatMu * frobeniusNormSq (symPart3 Y) := by
      simp only [isotropicTensor_apply, frobeniusInner_add_left, frobeniusInner_smul_left,
        frobeniusInner_one_left, plateHatMu]
      rw [← frobeniusInner_symPart3_right (symPart3_transpose Y), ← trace_symPart3 Y,
        ← frobeniusNormSq_def]
      have htr := trace_sq_le_three_mul_frobeniusNormSq (symPart3 Y)
      have hlam : 0 ≤ plateLam := by norm_num [plateLam]
      nlinarith [mul_le_mul_of_nonneg_left htr hlam]
    exact (mul_le_mul_of_nonneg_right (hw_le x hx) (plateHatIso_nonneg Y)).trans
      ((mul_le_mul_of_nonneg_left hle_hat hw_max_nn).trans_eq (by ring))

private lemma plate_total_coercive_ae :
    ∀ q ∈ Qad (fun _ : Fin plateNQ ↦ plateQa) (fun _ ↦ plateQb),
      ∀ᵐ x ∂volume.restrict (plateConfig.Ω : Set (EuclideanSpace ℝ (Fin 3))),
        ∀ Y : Matrix (Fin 3) (Fin 3) ℝ, (plateHatKappa * plateQa) * frobeniusNormSq (symPart3 Y) ≤
          frobeniusInner ((plateWeightedIsoComponent plateBgWeight continuous_plateBgWeight
            plateBgWeight_nonneg 1 zero_le_one (fun _ hx ↦ plateBgWeight_le_one _ hx)).tensor x Y +
            ∑ p : Fin plateNQ, q p • (plateWeightedIsoComponent (plateBasisWeight p)
              (continuous_plateBasisWeight p) (plateBasisWeight_nonneg p) 1 zero_le_one
              (fun _ _ ↦ plateBasisWeight_le_one p _)).tensor x Y) Y := by
  intro q hq
  rw [mem_Qad_iff] at hq
  rw [ae_restrict_iff' plateConfig.Ω.isOpen.measurableSet]
  filter_upwards with x hx Y
  have hiso : plateHatKappa * frobeniusNormSq (symPart3 Y) ≤
      frobeniusInner (isotropicTensor plateMu plateLam Y) Y := by
    simp only [isotropicTensor_apply, frobeniusInner_add_left, frobeniusInner_smul_left,
      frobeniusInner_one_left, plateHatKappa]
    rw [← frobeniusInner_symPart3_right (symPart3_transpose Y), ← trace_symPart3 Y,
      ← frobeniusNormSq_def]
    nlinarith [sq_nonneg (Matrix.trace (symPart3 Y)),
      show (0 : ℝ) ≤ plateLam by norm_num [plateLam]]
  have hiso_nn : 0 ≤ frobeniusInner (isotropicTensor plateMu plateLam Y) Y :=
    (mul_nonneg (by norm_num [plateHatKappa, plateMu]) (frobeniusNormSq_nonneg _)).trans hiso
  have hqa_le_one : plateQa ≤ 1 := by norm_num [plateQa]
  have hx_om : x ∈ (plateOmega : Set (EuclideanSpace ℝ (Fin 3))) := hx
  have hsum_w : plateQa ≤ plateBgWeight x + ∑ p : Fin plateNQ, q p * plateBasisWeight p x := by
    calc plateQa = plateQa * 1 := (mul_one _).symm
      _ = plateQa * (plateBgWeight x + ∑ p : Fin plateNQ, plateBasisWeight p x) := by
          rw [plateBgWeight_add_sum_plateBasisWeight hx_om]
      _ = plateQa * plateBgWeight x + ∑ p : Fin plateNQ, plateQa * plateBasisWeight p x := by
          rw [mul_add, Finset.mul_sum]
      _ ≤ 1 * plateBgWeight x + ∑ p : Fin plateNQ, q p * plateBasisWeight p x := by
          refine add_le_add
            (mul_le_mul_of_nonneg_right hqa_le_one (plateBgWeight_nonneg x))
            (Finset.sum_le_sum fun p _ ↦
              mul_le_mul_of_nonneg_right (hq p).1 (plateBasisWeight_nonneg p x))
      _ = plateBgWeight x + ∑ p : Fin plateNQ, q p * plateBasisWeight p x := by rw [one_mul]
  let c₀ := plateWeightedIsoComponent plateBgWeight continuous_plateBgWeight
    plateBgWeight_nonneg 1 zero_le_one (fun _ hx' ↦ plateBgWeight_le_one _ hx')
  let cp : Fin plateNQ → StoredEnergyComponent plateConfig := fun p ↦
    plateWeightedIsoComponent (plateBasisWeight p) (continuous_plateBasisWeight p)
      (plateBasisWeight_nonneg p) 1 zero_le_one (fun _ _ ↦ plateBasisWeight_le_one p _)
  have hterm : ∀ p : Fin plateNQ,
      frobeniusInner ((q p • (cp p).tensor x) Y) Y =
        (q p * plateBasisWeight p x) * frobeniusInner (isotropicTensor plateMu plateLam Y) Y :=
    fun p ↦ by
      rw [LinearMap.smul_apply, frobeniusInner_smul_left]
      have hcpt :
          (cp p).tensor x Y = plateBasisWeight p x • isotropicTensor plateMu plateLam Y := rfl
      rw [hcpt, frobeniusInner_smul_left, mul_assoc]
  have hc0t : c₀.tensor x Y = plateBgWeight x • isotropicTensor plateMu plateLam Y := rfl
  change (plateHatKappa * plateQa) * frobeniusNormSq (symPart3 Y) ≤
    frobeniusInner (c₀.tensor x Y + ∑ p : Fin plateNQ, (q p • (cp p).tensor x) Y) Y
  rw [frobeniusInner_add_left, frobeniusInner_sum_left, hc0t, frobeniusInner_smul_left]
  simp_rw [hterm]
  rw [← Finset.sum_mul, ← add_mul]
  calc (plateHatKappa * plateQa) * frobeniusNormSq (symPart3 Y)
      = plateQa * (plateHatKappa * frobeniusNormSq (symPart3 Y)) := by ring
    _ ≤ plateQa * frobeniusInner (isotropicTensor plateMu plateLam Y) Y :=
        mul_le_mul_of_nonneg_left hiso (by norm_num [plateQa])
    _ ≤ (plateBgWeight x + ∑ p : Fin plateNQ, q p * plateBasisWeight p x) *
          frobeniusInner (isotropicTensor plateMu plateLam Y) Y :=
        mul_le_mul_of_nonneg_right hsum_w hiso_nn

/-- **Section 5.1 Stored-Energy System** for the thin aluminum plate:
`C_0` combines all `i ≥ 1` background layers (`q_{ijk} = 1`), `C_p` weights the upper-layer
(`i = 0`) node `p = (j, k)` against `\hat{C}(Y)`, and `\alpha_{\min} = 2\mu \cdot 10^{-20} > 0`
on `\mathscr{Q}_{\mathrm{ad}}` (`main.tex:1160-1190`). -/
def plateStoredEnergySystem : StoredEnergySystem plateConfig plateNQ where
  C0 := plateWeightedIsoComponent plateBgWeight continuous_plateBgWeight
    plateBgWeight_nonneg 1 zero_le_one (fun _ hx ↦ plateBgWeight_le_one _ hx)
  Cp p := plateWeightedIsoComponent (plateBasisWeight p) (continuous_plateBasisWeight p)
    (plateBasisWeight_nonneg p) 1 zero_le_one (fun _ _ ↦ plateBasisWeight_le_one p _)
  qa _ := plateQa
  qb _ := plateQb
  hqa_nonneg _ := by norm_num [plateQa]
  hqa_le_qb _ := by norm_num [plateQa, plateQb]
  αMin := plateHatKappa * plateQa
  hαMin_pos := by norm_num [plateHatKappa, plateMu, plateQa]
  total_coercive_ae := plate_total_coercive_ae

/-- Induced affine elasticity stiffness system `plateAffineSystem` on `StateV plateConfig`. -/
def plateAffineSystem : AffineElasticSystem plateConfig plateNQ :=
  plateStoredEnergySystem.toAffineElasticSystem

lemma plateAffineSystem_def :
    plateAffineSystem = plateStoredEnergySystem.toAffineElasticSystem := by
  unfold plateAffineSystem; rfl

lemma plateAdmissibleSet_eq_sysQad :
    plateAdmissibleSet = Qad plateAffineSystem.qa plateAffineSystem.qb := by
  have hqa : plateAffineSystem.qa = fun _ ↦ plateQa :=
    plateStoredEnergySystem.toAffineElasticSystem_qa
  have hqb : plateAffineSystem.qb = fun _ ↦ plateQb :=
    plateStoredEnergySystem.toAffineElasticSystem_qb
  rw [hqa, hqb]; rfl

end BSplineStoredEnergy

end Papers.arxiv_2605_19896

end
