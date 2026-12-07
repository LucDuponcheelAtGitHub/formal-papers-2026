module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhibo Cheng, Yuchao He, Sunan Wang, Yonghui Xia, "Finite inverse nodal problems for singular
weighted Sturm--Liouville equations: variational selection and spectral matching",
arXiv:2609.16481 (v2), https://arxiv.org/abs/2609.16481. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2609_16481.RadialEigenRegularity
public import Papers.arxiv_2609_16481.SubintervalEndpointCont
public import Papers.arxiv_2609_16481.SubintervalGluing
public import Papers.arxiv_2609_16481.SubintervalGroundState
public import Papers.arxiv_2609_16481.SubintervalMonotonicity
public import Papers.arxiv_2609_16481.SubintervalWeakCont

import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sturm Nodal Oscillation, Canonical Eigendata, and Shift Invariance (`arXiv:2609.16481`)

Sturm oscillation theory, discrete simple spectral ordering, canonical normalized eigenfunctions,
ordered interior nodal radii, nodal-count uniqueness, and constant-shift invariance for
the singular weighted radial Sturm--Liouville problem on $(0, R)$ under standard Lean axioms, from
Zhibo Cheng, Yuchao He, Sunan Wang, and Yonghui Xia, *Finite inverse nodal problems for singular
weighted Sturm--Liouville equations: variational selection and spectral matching*
(`arXiv:2609.16481v2`, `radial_inverse_nodal260916.tex`).

## Main declarations

- **Sturm nodal oscillation**: `finite_interior_zeros_of_isWeakRadialEigenSol`,
  `zeroCount_lt_of_eigval_lt`, `exists_isWeakRadialEigenSol_of_zeroCount`.
- **Canonical eigendata & nodal radii**: `radialEigvalSeq`, `radialEigvalEigvec`,
  `strictMono_radialEigvalSeq`, `zeroCount_radialEigvalEigvec`, `radialEigval`, `radialEigFun`,
  `admissibleNodalSet`, `nodalVec`, `nodalRadius`, `prop_radial_oscillation`,
  `eq_radialEigval_and_smul_of_nodal_count`, `nodalVec_eq_of_isWeakRadialEigenSol`.
- **Constant-shift translation invariance**: `isWeakRadialEigenSol_add_const`,
  `radialEigval_add_const`, `radialEigFun_add_const`, `nodalVec_add_const`,
  `nodalRadius_add_const`.

## Source correspondence & errata

Corresponds to `radial_inverse_nodal260916.tex`
(`arXiv:2609.16481v2`), Section 2 (`\label{prop:radial-oscillation}`, lines 740--785) and
Section 3 (`\label{thm:global-nonunique}`, lines 1581--1600). Source discrepancies: None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16481

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Interior Zero Finiteness, Ordered Nodal Partition, and Oscillation Comparison -/

private lemma radialEigDerivRep_eq_ballEigDerivRep {n : ℕ} {b : ℝ} (hn : 1 ≤ n)
    (u : RadialH10 n b) (r : ℝ) :
    radialEigDerivRep n b hn u r = ballEigDerivRep hn u r := by
  rw [radialEigDerivRep_apply, radialInhomDerivRep_def, ballEigDerivRep_def]

private lemma radialFirstEig_congr_right {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R))
    {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₁R : b₁ ≤ R) (hb₂R : b₂ ≤ R)
    (hbeq : b₁ = b₂) :
    let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
    radialFirstEig hn hb₁ hp hpn (radialRestrictMeasure hb₁R q) =
      radialFirstEig hn hb₂ hp hpn (radialRestrictMeasure hb₂R q) := by
  subst hbeq; rfl

private lemma annulusFirstEig_congr_endpoints {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (q : Lp ℝ p (radialMeasure n R)) {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    (hb₁R : b₁ ≤ R) (hb₂R : b₂ ≤ R) (haeq : a₁ = a₂) (hbeq : b₁ = b₂) :
    annulusFirstEig ha₁ hab₁ (radialRestrictLp ha₁.le hb₁R q) =
      annulusFirstEig ha₂ hab₂ (radialRestrictLp ha₂.le hb₂R q) := by
  subst haeq; subst hbeq; rfl

private lemma exists_ne_zero_Ioo_left_of_isWeakRadialEigenSol {n : ℕ} {R : ℝ} {p : ℝ≥0∞}
    (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    {q : Lp ℝ p (radialMeasure n R)} {lam : ℝ} {u : RadialH10 n R} (hu_ne : u ≠ 0)
    (heig : IsWeakRadialEigenSol hn hR hp hpn q lam u) {b : ℝ} (hb : 0 < b) (hbR : b ≤ R) :
    ∃ r ∈ Ioo 0 b, radialRep n R (by omega) u r ≠ 0 := by
  by_contra! h0
  have hmid : b / 2 ∈ Ioc 0 R := ⟨half_pos hb, (half_lt_self hb).le.trans hbR⟩
  have hev : radialRep n R (by omega) u =ᶠ[𝓝 (b / 2)] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (Ioo_mem_nhds (half_pos hb) (half_lt_self hb)) fun s hs ↦ h0 s hs
  have hder : HasDerivAt (radialRep n R (by omega) u)
      (radialEigDerivRep n R (by omega) u (b / 2)) (b / 2) :=
    heig.hasDerivAt_radialRep ⟨half_pos hb, (half_lt_self hb).trans_le hbR⟩
  have hd0 : radialEigDerivRep n R (by omega) u (b / 2) = 0 :=
    hder.unique ((hasDerivAt_const (b / 2) (0 : ℝ)).congr_of_eventuallyEq hev)
  exact radialEigDerivRep_ne_zero_of_eq_zero heig hu_ne hmid
    (h0 (b / 2) ⟨half_pos hb, half_lt_self hb⟩) hd0

/-- Every nonzero weak radial eigenfunction has finitely many interior zeros in `(0, R)`. -/
theorem finite_interior_zeros_of_isWeakRadialEigenSol {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) {q : Lp ℝ p (radialMeasure n R)}
    {lam : ℝ} {u : RadialH10 n R} (hu_ne : u ≠ 0)
    (heig : IsWeakRadialEigenSol hn hR hp hpn q lam u) :
    {r ∈ Ioo 0 R | radialRep n R (by omega) u r = 0}.Finite := by
  let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
  let Z : Set ℝ := {r ∈ Ioo 0 R | radialRep n R (by omega) u r = 0}
  obtain ⟨δ, hδ, hgt⟩ := tendsto_radialFirstEig_atTop_nhdsGT_zero hn hp hpn q lam
  let a : ℝ := min (δ / 2) (R / 2)
  have ha_pos : 0 < a := lt_min (half_pos hδ) (half_pos hR)
  have ha_δ : a < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hZ_sub : Z ⊆ Icc a R := by
    intro b ⟨hbI, hb0⟩
    refine ⟨not_lt.mp fun hba ↦ ?_, hbI.2.le⟩
    have hne := exists_ne_zero_Ioo_left_of_isWeakRadialEigenSol hn hR hp hpn hu_ne heig
      hbI.1 hbI.2.le
    let u_b := ballNodalRestrict (by omega) hbI.1 hbI.2.le u hb0
    have hub_ne : u_b ≠ 0 := ballNodalRestrict_ne_zero (by omega) hbI.1 hbI.2.le hne
    have hray := radialFirstEig_mul_norm_radialValL_sq_le hn hbI.1 hp hpn
      (radialRestrictMeasure hbI.2.le q) u_b
    have heq := (isWeakRadialEigenSol_iff.mp
      (isWeakRadialEigenSol_ballNodalRestrict hn hbI.1 hbI.2.le hp hpn heig hb0)) u_b
    rw [real_inner_self_eq_norm_sq] at heq
    have hnorm_pos : 0 < ‖radialValL n b (by omega) u_b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr
      fun h ↦ hub_ne (radialValL_injective (by omega) (h.trans (map_zero _).symm)))
    exact (hgt b hbI.1 hbI.2.le (hba.trans ha_δ)).not_ge
      (le_of_mul_le_mul_right (heq ▸ hray) hnorm_pos)
  by_contra hinf
  let _ : Infinite Z := Set.Infinite.to_subtype hinf
  let z : ℕ → ℝ := fun k ↦ (Infinite.natEmbedding Z k : ℝ)
  have hz_inj : Function.Injective z :=
    Subtype.coe_injective.comp (Infinite.natEmbedding Z).injective
  have hz_mem : ∀ k, z k ∈ Z := fun k ↦ (Infinite.natEmbedding Z k).2
  obtain ⟨z₀, hz₀_mem, φ, hφ_mono, hz_lim⟩ :=
    (isCompact_Icc (a := a) (b := R)).tendsto_subseq (fun k ↦ hZ_sub (hz_mem k))
  have hz₀_Ioc : z₀ ∈ Ioc 0 R := ⟨ha_pos.trans_le hz₀_mem.1, hz₀_mem.2⟩
  have hcont : ContinuousOn (radialRep n R (by omega) u) (Icc a R) :=
    (continuousOn_radialRep u).mono fun _ hr ↦ ⟨ha_pos.trans_le hr.1, hr.2⟩
  have hz₀_val : radialRep n R (by omega) u z₀ = 0 :=
    tendsto_nhds_unique ((hcont z₀ hz₀_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz_lim
        (Eventually.of_forall fun k ↦ hZ_sub (hz_mem (φ k)))))
      (tendsto_const_nhds.congr fun k ↦ (hz_mem (φ k)).2.symm)
  have heig' := heig; rw [isWeakRadialEigenSol_def] at heig'
  have hder := hasDerivWithinAt_iff_tendsto_slope.mp
    (heig'.hasDerivWithinAt_radialRep_Ioc (integrable_zero _ _ _) hz₀_Ioc)
  have hev_ne : ∀ᶠ k in atTop, z (φ k) ≠ z₀ := by
    by_cases h_ex : ∃ k₀, z (φ k₀) = z₀
    · obtain ⟨k₀, hk₀⟩ := h_ex
      exact eventually_atTop.mpr ⟨k₀ + 1, fun k hk heq ↦
        Nat.ne_of_gt hk (hφ_mono.injective (hz_inj (heq.trans hk₀.symm)))⟩
    · push Not at h_ex; exact Eventually.of_forall h_ex
  have hslope_lim : Tendsto (fun k ↦ slope (radialRep n R (by omega) u) z₀ (z (φ k))) atTop
      (𝓝 (radialEigDerivRep n R (by omega) u z₀)) := by
    simpa only [radialEigDerivRep_apply, Function.comp_def] using
      hder.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz_lim
        (hev_ne.mono fun k hne ↦ ⟨Ioo_subset_Ioc_self (hz_mem (φ k)).1, hne⟩))
  have hslope_zero : Tendsto (fun k ↦ slope (radialRep n R (by omega) u) z₀ (z (φ k))) atTop
      (𝓝 0) :=
    tendsto_const_nhds.congr' (hev_ne.mono fun k _ ↦ by simp [slope, (hz_mem (φ k)).2, hz₀_val])
  exact radialEigDerivRep_ne_zero_of_eq_zero heig hu_ne hz₀_Ioc hz₀_val
    (tendsto_nhds_unique hslope_lim hslope_zero)

private lemma exists_nodalPartition_of_isWeakRadialEigenSol {n : ℕ} {R : ℝ} {p : ℝ≥0∞}
    (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    {q : Lp ℝ p (radialMeasure n R)} {lam : ℝ} {u : RadialH10 n R} (hu_ne : u ≠ 0)
    (heig : IsWeakRadialEigenSol hn hR hp hpn q lam u) :
    let k := {r ∈ Ioo 0 R | radialRep n R (by omega) u r = 0}.ncard
    ∃ τ : Fin (k + 2) → ℝ,
      τ 0 = 0 ∧ τ (Fin.last (k + 1)) = R ∧ StrictMono τ ∧
      (∀ r ∈ Ioo 0 R, radialRep n R (by omega) u r = 0 ↔
        ∃ j : Fin k, r = τ ⟨j.1 + 1, by omega⟩) ∧
      (∀ j : Fin (k + 1), radialRep n R (by omega) u (τ j.succ) = 0) ∧
      (∀ j : Fin (k + 1), ∀ r ∈ Ioo (τ j.castSucc) (τ j.succ),
        radialRep n R (by omega) u r ≠ 0) := by
  let Z : Set ℝ := {r ∈ Ioo 0 R | radialRep n R (by omega) u r = 0}
  have hfin : Z.Finite := finite_interior_zeros_of_isWeakRadialEigenSol hn hR hp hpn hu_ne heig
  let k := Z.ncard
  have hcard : hfin.toFinset.card = k := (Set.ncard_eq_toFinset_card Z hfin).symm
  let iso : Fin k ≃o hfin.toFinset := hfin.toFinset.orderIsoOfFin hcard
  let τ : Fin (k + 2) → ℝ := fun i ↦
    if hi0 : i.1 = 0 then 0 else if hik : i.1 = k + 1 then R
    else (iso ⟨i.1 - 1, by have := i.isLt; omega⟩ : ℝ)
  have hτ0 : τ 0 = 0 := by simp [τ]
  have hτR : τ (Fin.last (k + 1)) = R := by simp [τ]
  have hτ_node : ∀ j : Fin k, τ ⟨j.1 + 1, by omega⟩ = (iso j : ℝ) := fun j ↦ by
    have hlt := j.isLt; dsimp [τ]; split_ifs with h <;> first | omega | rfl
  have hiso_mem : ∀ j : Fin k, (iso j : ℝ) ∈ Z := fun j ↦ hfin.mem_toFinset.mp (iso j).2
  have hτ_mono : StrictMono τ := fun i j hij ↦ by
    have hij' : i.1 < j.1 := hij
    dsimp [τ]; split_ifs <;> try omega
    · exact (hiso_mem _).1.1
    · exact (hiso_mem _).1.2
    · exact Subtype.coe_lt_coe.mpr (iso.strictMono (Fin.mk_lt_mk.mpr (by omega)))
  have hτ_zero_iff : ∀ r ∈ Ioo 0 R, radialRep n R (by omega) u r = 0 ↔
      ∃ j : Fin k, r = τ ⟨j.1 + 1, by omega⟩ := fun r hr ↦ by
    constructor
    · intro hr0
      let y : hfin.toFinset := ⟨r, hfin.mem_toFinset.mpr ⟨hr, hr0⟩⟩
      exact ⟨iso.symm y,
        by rw [hτ_node]; exact (congrArg Subtype.val (iso.apply_symm_apply y)).symm⟩
    · rintro ⟨j, rfl⟩; exact (hτ_node j).symm ▸ (hiso_mem j).2
  have hτ_eq_zero : ∀ j : Fin (k + 1), radialRep n R (by omega) u (τ j.succ) = 0 := fun j ↦ by
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ j.isLt) with hj | hj
    · exact (hτ_node ⟨j.1, hj⟩) ▸ (hiso_mem ⟨j.1, hj⟩).2
    · rw [show j.succ = Fin.last (k + 1) from Fin.ext (by simp [hj]), hτR, radialRep_R]
  have hτ_nz : ∀ j : Fin (k + 1), ∀ r ∈ Ioo (τ j.castSucc) (τ j.succ),
      radialRep n R (by omega) u r ≠ 0 := fun j r hr hz ↦ by
    have hr_Ioo : r ∈ Ioo 0 R :=
      ⟨(hτ0.symm.trans_le (hτ_mono.monotone (Fin.zero_le _))).trans_lt hr.1,
        hr.2.trans_le ((hτ_mono.monotone (Fin.le_last _)).trans_eq hτR)⟩
    obtain ⟨i, hi⟩ := (hτ_zero_iff r hr_Ioo).mp hz
    rw [hi] at hr
    have hlt1 := hτ_mono.lt_iff_lt.mp hr.1
    have hlt2 := hτ_mono.lt_iff_lt.mp hr.2
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hlt1 hlt2; omega
  exact ⟨τ, hτ0, hτR, hτ_mono, hτ_zero_iff, hτ_eq_zero, hτ_nz⟩

private lemma subinterval_firstEig_eq_of_isWeakRadialEigenSol {n : ℕ} {R : ℝ} {p : ℝ≥0∞}
    (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    {q : Lp ℝ p (radialMeasure n R)} {lam : ℝ} {u : RadialH10 n R}
    (heig : IsWeakRadialEigenSol hn hR hp hpn q lam u) {k : ℕ} {τ : Fin (k + 2) → ℝ}
    (hτ0 : τ 0 = 0)
    (hτ_eq_zero : ∀ j : Fin (k + 1), radialRep n R (by omega) u (τ j.succ) = 0)
    (hτ_nz : ∀ j : Fin (k + 1), ∀ r ∈ Ioo (τ j.castSucc) (τ j.succ),
      radialRep n R (by omega) u r ≠ 0) :
    let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
    (∀ (hb : 0 < τ ⟨1, by omega⟩) (hbR : τ ⟨1, by omega⟩ ≤ R),
      lam = radialFirstEig hn hb hp hpn (radialRestrictMeasure hbR q)) ∧
    (∀ (j : Fin k) (ha : 0 < τ ⟨j.1 + 1, by omega⟩)
      (hab : τ ⟨j.1 + 1, by omega⟩ < τ ⟨j.1 + 2, by omega⟩)
      (hbR : τ ⟨j.1 + 2, by omega⟩ ≤ R),
      lam = annulusFirstEig ha hab (radialRestrictLp ha.le hbR q)) := by
  intro _
  refine ⟨fun hb hbR ↦ ?_, fun j ha hab hbR ↦ ?_⟩
  · refine eq_radialFirstEig_of_eigfun_ne_zero hn hb hp hpn (radialRestrictMeasure hbR q)
      (isWeakRadialEigenSol_iff.mp
        (isWeakRadialEigenSol_ballNodalRestrict hn hb hbR hp hpn heig (hτ_eq_zero 0)))
      fun r hr ↦ ?_
    rw [radialRep_ballNodalRestrict (by omega) hb hbR u (hτ_eq_zero 0) (Ioo_subset_Ioc_self hr)]
    exact hτ_nz 0 r (by simpa [Fin.castSucc_zero, Fin.succ, hτ0] using hr)
  · refine (eq_annulusFirstEig_of_nodal_eigfun hn ha hab hbR hp hpn heig
      (hτ_eq_zero ⟨j.1, by omega⟩) (hτ_eq_zero ⟨j.1 + 1, by omega⟩) fun r hr ↦ ?_).2
    exact hτ_nz ⟨j.1 + 1, by omega⟩ r (by simpa [Fin.castSucc, Fin.succ] using hr)

/-- **Sturm nodal oscillation comparison**: if `lam₁ < lam₂` are eigenvalues of nonzero weak
radial eigenfunctions `u₁, u₂` for the same `q`, then `u₁` has strictly fewer interior zeros in
`(0, R)` than `u₂`. -/
theorem zeroCount_lt_of_eigval_lt {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) {q : Lp ℝ p (radialMeasure n R)}
    {lam₁ lam₂ : ℝ} {u₁ u₂ : RadialH10 n R} (hu₁_ne : u₁ ≠ 0) (hu₂_ne : u₂ ≠ 0)
    (heig₁ : IsWeakRadialEigenSol hn hR hp hpn q lam₁ u₁)
    (heig₂ : IsWeakRadialEigenSol hn hR hp hpn q lam₂ u₂) (hlam : lam₁ < lam₂) :
    {r ∈ Ioo 0 R | radialRep n R (by omega) u₁ r = 0}.ncard <
      {r ∈ Ioo 0 R | radialRep n R (by omega) u₂ r = 0}.ncard := by
  let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
  set k₁ := {r ∈ Ioo 0 R | radialRep n R (by omega) u₁ r = 0}.ncard
  set k₂ := {r ∈ Ioo 0 R | radialRep n R (by omega) u₂ r = 0}.ncard
  obtain ⟨τ₁, hτ₁0, hτ₁R, hτ₁_mono, _, hτ₁_eq0, hτ₁_nz⟩ :=
    exists_nodalPartition_of_isWeakRadialEigenSol hn hR hp hpn hu₁_ne heig₁
  obtain ⟨τ₂, hτ₂0, hτ₂R, hτ₂_mono, _, hτ₂_eq0, hτ₂_nz⟩ :=
    exists_nodalPartition_of_isWeakRadialEigenSol hn hR hp hpn hu₂_ne heig₂
  have h1 :=
    subinterval_firstEig_eq_of_isWeakRadialEigenSol hn hR hp hpn heig₁ hτ₁0 hτ₁_eq0 hτ₁_nz
  have h2 :=
    subinterval_firstEig_eq_of_isWeakRadialEigenSol hn hR hp hpn heig₂ hτ₂0 hτ₂_eq0 hτ₂_nz
  by_contra hle; have hk₂₁ : k₂ ≤ k₁ := not_lt.mp hle
  have hstep : ∀ j : ℕ, (hj : j ≤ k₂) → τ₂ ⟨j + 1, by omega⟩ < τ₁ ⟨j + 1, by omega⟩ := by
    intro j; induction j with
    | zero =>
      intro _
      have hb₁ : 0 < τ₁ ⟨1, by omega⟩ :=
        hτ₁0.symm.trans_lt (hτ₁_mono (Fin.mk_lt_mk.mpr Nat.zero_lt_one))
      have hb₁R : τ₁ ⟨1, by omega⟩ ≤ R := (hτ₁_mono.monotone (Fin.le_last _)).trans_eq hτ₁R
      have hb₂ : 0 < τ₂ ⟨1, by omega⟩ :=
        hτ₂0.symm.trans_lt (hτ₂_mono (Fin.mk_lt_mk.mpr Nat.zero_lt_one))
      have hb₂R : τ₂ ⟨1, by omega⟩ ≤ R := (hτ₂_mono.monotone (Fin.le_last _)).trans_eq hτ₂R
      by_contra! hle12
      rcases hle12.eq_or_lt with heq | hlt
      · have := radialFirstEig_congr_right hn hp hpn q hb₁ hb₂ hb₁R hb₂R heq
        linarith [h1.1 hb₁ hb₁R, h2.1 hb₂ hb₂R]
      · have := radialFirstEig_strictAnti_right hn hb₁ hlt hb₂R hp hpn q
        linarith [h1.1 hb₁ hb₁R, h2.1 hb₂ hb₂R]
    | succ j ih =>
      intro hj; have hj_prev := ih (by omega)
      have ha₁ : 0 < τ₁ ⟨j + 1, by omega⟩ :=
        hτ₁0.symm.trans_lt (hτ₁_mono (Fin.lt_def.mpr (Nat.zero_lt_succ j)))
      have ha₂ : 0 < τ₂ ⟨j + 1, by omega⟩ :=
        hτ₂0.symm.trans_lt (hτ₂_mono (Fin.lt_def.mpr (Nat.zero_lt_succ j)))
      have hab₁ : τ₁ ⟨j + 1, by omega⟩ < τ₁ ⟨j + 2, by omega⟩ :=
        hτ₁_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self (j + 1)))
      have hab₂ : τ₂ ⟨j + 1, by omega⟩ < τ₂ ⟨j + 2, by omega⟩ :=
        hτ₂_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self (j + 1)))
      have hb₁R : τ₁ ⟨j + 2, by omega⟩ ≤ R := (hτ₁_mono.monotone (Fin.le_last _)).trans_eq hτ₁R
      have hb₂R : τ₂ ⟨j + 2, by omega⟩ ≤ R := (hτ₂_mono.monotone (Fin.le_last _)).trans_eq hτ₂R
      by_contra! hle12
      have := annulusFirstEig_lt_of_ssubset ha₂ hj_prev.le hab₁ hle12 hb₂R (Or.inl hj_prev) q
      linarith [h1.2 ⟨j, by omega⟩ ha₁ hab₁ hb₁R, h2.2 ⟨j, by omega⟩ ha₂ hab₂ hb₂R]
  have hfinal := hstep k₂ le_rfl
  have h2R : τ₂ ⟨k₂ + 1, by omega⟩ = R := (congrArg τ₂ (Fin.ext rfl)).trans hτ₂R
  have h1R : τ₁ ⟨k₂ + 1, by omega⟩ ≤ R :=
    (hτ₁_mono.monotone (Fin.mk_le_mk.mpr (by omega))).trans_eq hτ₁R
  linarith

/-! ### 2. Shooting Construction for Arbitrary Nodal Counts -/

private def ballEigFn {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (b : ℝ) : ℝ :=
  let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
  if hb : 0 < b ∧ b ≤ R then radialFirstEig hn hb.1 hp hpn (radialRestrictMeasure hb.2 q) else 0

private lemma ballEigFn_of_mem {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) {b : ℝ} (hb : b ∈ Ioc 0 R) :
    let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
    ballEigFn hn hp hpn q b = radialFirstEig hn hb.1 hp hpn (radialRestrictMeasure hb.2 q) := by
  intro _; dsimp [ballEigFn]; rw [dite_eq_left ⟨hb.1, hb.2⟩]

private lemma continuousOn_ballEigFn {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) :
    ContinuousOn (ballEigFn hn hp hpn q) (Ioc 0 R) :=
  continuousOn_radialFirstEig_endpoint hn hp hpn q

private lemma strictAntiOn_ballEigFn {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) :
    StrictAntiOn (ballEigFn hn hp hpn q) (Ioc 0 R) := by
  let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
  intro b₁ hb₁ b₂ hb₂ hlt
  rw [ballEigFn_of_mem hn hp hpn q hb₁, ballEigFn_of_mem hn hp hpn q hb₂]
  exact radialFirstEig_strictAnti_right hn hb₁.1 hlt hb₂.2 hp hpn q

private def annulusEigFn {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (q : Lp ℝ p (radialMeasure n R)) (x : ℝ × ℝ) : ℝ :=
  if hx : 0 < x.1 ∧ x.1 < x.2 ∧ x.2 ≤ R then
    annulusFirstEig hx.1 hx.2.1 (radialRestrictLp hx.1.le hx.2.2 q)
  else 0

private lemma annulusEigFn_of_mem {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (q : Lp ℝ p (radialMeasure n R)) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hbR : b ≤ R) :
    annulusEigFn q (a, b) = annulusFirstEig ha hab (radialRestrictLp ha.le hbR q) := by
  dsimp [annulusEigFn]; rw [dite_eq_left ⟨ha, hab, hbR⟩]

private lemma continuousOn_annulusEigFn {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (q : Lp ℝ p (radialMeasure n R)) :
    ContinuousOn (annulusEigFn q) {x : ℝ × ℝ | 0 < x.1 ∧ x.1 < x.2 ∧ x.2 ≤ R} :=
  continuousOn_annulusFirstEig_endpoints q

private lemma annulusEigFn_lt_of_ssubset {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (q : Lp ℝ p (radialMeasure n R)) {a₁ a₂ b₁ b₂ : ℝ}
    (ha₂ : 0 < a₂) (ha₂₁ : a₂ ≤ a₁) (hab₁ : a₁ < b₁) (hb₁₂ : b₁ ≤ b₂) (hb₂R : b₂ ≤ R)
    (hstrict : a₂ < a₁ ∨ b₁ < b₂) :
    annulusEigFn q (a₂, b₂) < annulusEigFn q (a₁, b₁) := by
  have ha₁ : 0 < a₁ := ha₂.trans_le ha₂₁
  have hab₂ : a₂ < b₂ := ha₂₁.trans_lt (hab₁.trans_le hb₁₂)
  rw [annulusEigFn_of_mem q ha₂ hab₂ hb₂R, annulusEigFn_of_mem q ha₁ hab₁ (hb₁₂.trans hb₂R)]
  exact annulusFirstEig_lt_of_ssubset ha₂ ha₂₁ hab₁ hb₁₂ hb₂R hstrict q

private lemma annulusEigFn_le_of_subset {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (q : Lp ℝ p (radialMeasure n R)) {a₁ a₂ b₁ b₂ : ℝ}
    (ha₂ : 0 < a₂) (ha₂₁ : a₂ ≤ a₁) (hab₁ : a₁ < b₁) (hb₁₂ : b₁ ≤ b₂) (hb₂R : b₂ ≤ R) :
    annulusEigFn q (a₂, b₂) ≤ annulusEigFn q (a₁, b₁) := by
  rcases eq_or_lt_of_le ha₂₁ with rfl | ha_lt
  · rcases eq_or_lt_of_le hb₁₂ with rfl | hb_lt
    · exact le_rfl
    · exact (annulusEigFn_lt_of_ssubset q ha₂ le_rfl hab₁ hb₁₂ hb₂R (Or.inr hb_lt)).le
  · exact (annulusEigFn_lt_of_ssubset q ha₂ ha₂₁ hab₁ hb₁₂ hb₂R (Or.inl ha_lt)).le

private lemma exists_isWeakRadialEigenSol_of_matching_nodes {n : ℕ} {R : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    (q : Lp ℝ p (radialMeasure n R)) {k : ℕ} {Λ : ℝ} {τ : Fin (k + 2) → ℝ}
    (hτ0 : τ 0 = 0) (hτR : τ (Fin.last (k + 1)) = R) (hτ_mono : StrictMono τ)
    (hball : radialFirstEig hn
      (hτ0.symm.trans_lt (hτ_mono (Fin.mk_lt_mk.mpr Nat.zero_lt_one :
        (0 : Fin (k + 2)) < ⟨1, by omega⟩)))
      hp hpn (radialRestrictMeasure ((hτ_mono.monotone (Fin.le_last
        (⟨1, by omega⟩ : Fin (k + 2)))).trans_eq hτR) q) = Λ)
    (hann : ∀ j : Fin k, annulusEigFn q (τ ⟨j.1 + 1, by omega⟩, τ ⟨j.1 + 2, by omega⟩) = Λ) :
    ∃ (lam : ℝ) (u : RadialH10 n R), u ≠ 0 ∧
      IsWeakRadialEigenSol hn hR hp hpn q lam u ∧
      {r ∈ Ioo 0 R | radialRep n R (by omega) u r = 0}.ncard = k := by
  have hn1 : 1 ≤ n := by omega
  have hm : 1 ≤ k + 1 := Nat.succ_pos k
  have hb₁ : 0 < τ ⟨1, by omega⟩ :=
    hτ0.symm.trans_lt (hτ_mono (Fin.lt_def.mpr Nat.zero_lt_one))
  have hb₁R : τ ⟨1, by omega⟩ ≤ R := (hτ_mono.monotone (Fin.le_last _)).trans_eq hτR
  have ha : ∀ j : Fin k, 0 < τ ⟨j.1 + 1, by omega⟩ := fun j ↦
    hτ0.symm.trans_lt (hτ_mono (Fin.lt_def.mpr (Nat.zero_lt_succ j.1)))
  have hab : ∀ j : Fin k, τ ⟨j.1 + 1, by omega⟩ < τ ⟨j.1 + 2, by omega⟩ := fun j ↦
    hτ_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self (j.1 + 1)))
  have hbR : ∀ j : Fin k, τ ⟨j.1 + 2, by omega⟩ ≤ R := fun j ↦
    (hτ_mono.monotone (Fin.le_last _)).trans_eq hτR
  let φ₀ := ballGroundState hn hb₁ hp hpn (radialRestrictMeasure hb₁R q)
  let φ : ∀ j : Fin k, AnnulusH10 (τ ⟨j.1 + 1, by omega⟩) (τ ⟨j.1 + 2, by omega⟩) :=
    fun j ↦ annulusGroundState (ha j) (hab j) (radialRestrictLp (ha j).le (hbR j) q)
  have hφ₀_eig : IsWeakRadialEigenSol hn hb₁ hp hpn (radialRestrictMeasure hb₁R q) Λ φ₀ := by
    rw [isWeakRadialEigenSol_iff]; intro v
    exact (radialForm_ballGroundState hn hb₁ hp hpn (radialRestrictMeasure hb₁R q) v).trans
      (congrArg (· * _) hball)
  have hφ_eig : ∀ (j : Fin k)
      (v : AnnulusH10 (τ ⟨j.1 + 1, by omega⟩) (τ ⟨j.1 + 2, by omega⟩)),
      annulusForm (ha j) (hab j) (radialRestrictLp (ha j).le (hbR j) q) (φ j) v =
        Λ * ⟪annulusValL n (τ ⟨j.1 + 1, by omega⟩) (τ ⟨j.1 + 2, by omega⟩) (ha j) (hab j) (φ j),
          annulusValL n (τ ⟨j.1 + 1, by omega⟩) (τ ⟨j.1 + 2, by omega⟩) (ha j) (hab j) v⟫_ℝ :=
    fun j v ↦ (annulusForm_annulusGroundState (ha j) (hab j)
      (radialRestrictLp (ha j).le (hbR j) q) v).trans
      (congrArg (· * _) ((annulusEigFn_of_mem q (ha j) (hab j) (hbR j)).symm.trans (hann j)))
  have hd₀ : radialEigDerivRep n (τ ⟨1, by omega⟩) hn1 φ₀ (τ ⟨1, by omega⟩) < 0 :=
    (radialEigDerivRep_eq_ballEigDerivRep hn1 φ₀ _).trans_lt
      (ballGroundState_deriv_right_neg hn hb₁ hp hpn _)
  have hd_left : ∀ j : Fin k, 0 < fluxGlueRightDeriv hτ_mono φ j := fun j ↦ by
    rw [fluxGlueRightDeriv_def]; exact annulusGroundState_deriv_left_pos (ha j) (hab j) _
  have hd_right : ∀ j : Fin k,
      annulusEigDerivRep (hτ_mono (Fin.lt_def.mpr (Nat.lt_succ_self (j.1 + 1))))
        (φ j) (τ ⟨j.1 + 2, by omega⟩) < 0 := fun j ↦
    annulusGroundState_deriv_right_neg (ha j) (hab j) _
  have hφ₀_pos : ∀ r ∈ Ioo 0 (τ ⟨1, by omega⟩), 0 < radialRep n (τ ⟨1, by omega⟩) hn1 φ₀ r :=
    fun _ hr ↦ ballGroundState_pos hn hb₁ hp hpn _ hr
  have hφ_pos : ∀ j : Fin k,
      ∀ r ∈ Ioo (τ ⟨j.1 + 1, by omega⟩) (τ ⟨j.1 + 2, by omega⟩),
        0 < annulusRep (hτ_mono (Fin.lt_def.mpr (Nat.lt_succ_self (j.1 + 1)))) (φ j) r :=
    fun j _ hr ↦ annulusGroundState_pos (ha j) (hab j) _ hr
  let u := fluxGluedEigenfun hn1 hm hτ0 hτR hτ_mono φ₀ φ
  refine ⟨Λ, u, fluxGluedEigenfun_ne_zero hn1 hm hτ0 hτR hτ_mono φ
      (ballGroundState_ne_zero hn hb₁ hp hpn _),
    isWeakRadialEigenSol_fluxGluedEigenfun hn hm hR hp hpn q hτ0 hτR hτ_mono hφ₀_eig hφ_eig
      fun j ↦ (hd_left j).ne', ?_⟩
  have hZ_eq : {r ∈ Ioo 0 R | radialRep n R (by omega) u r = 0} =
      Set.range (fun j : Fin k ↦ τ ⟨j.1 + 1, by omega⟩) := by
    have hiff := fun r (hr : r ∈ Ioo 0 R) ↦ radialRep_fluxGluedEigenfun_eq_zero_iff hn1 hm hτ0
      hτR hτ_mono hφ₀_pos hφ_pos hd₀ hd_left hd_right hr
    ext r; constructor
    · rintro ⟨hr, hz⟩; exact ((hiff r hr).mp hz).imp fun _ h ↦ h.symm
    · rintro ⟨j, rfl⟩
      have hj : τ ⟨j.1 + 1, by omega⟩ ∈ Ioo 0 R := ⟨ha j, (hab j).trans_le (hbR j)⟩
      exact ⟨hj, (hiff _ hj).mpr ⟨j, rfl⟩⟩
  rw [hZ_eq, Set.ncard_range_of_injective (fun j₁ j₂ h ↦
    Fin.ext (by simpa using Fin.mk.inj (hτ_mono.injective h))), Nat.card_fin]

private def appendNode {k : ℕ} (f : Fin (k + 1) → ℝ) (b : ℝ) : Fin (k + 2) → ℝ :=
  fun i ↦ if hi : i.1 < k + 1 then f ⟨i.1, hi⟩ else b

private lemma appendNode_castSucc {k : ℕ} (f : Fin (k + 1) → ℝ) (b : ℝ) (j : Fin (k + 1)) :
    appendNode f b j.castSucc = f j := by
  simp [appendNode, j.isLt]

private lemma appendNode_last {k : ℕ} (f : Fin (k + 1) → ℝ) (b : ℝ) :
    appendNode f b (Fin.last (k + 1)) = b := by
  simp [appendNode]

private lemma appendNode_strictMono {k : ℕ} {f : Fin (k + 1) → ℝ} {b : ℝ}
    (hf : StrictMono f) (hb : f (Fin.last k) < b) : StrictMono (appendNode f b) := by
  intro i j hij; have hij' : i.1 < j.1 := hij; dsimp [appendNode]
  rcases lt_or_ge i.1 (k + 1) with hi | hi
  · rw [dite_eq_left hi]
    rcases lt_or_ge j.1 (k + 1) with hj | hj
    · rw [dite_eq_left hj]; exact hf (Fin.mk_lt_mk.mpr hij')
    · rw [dite_eq_right (not_lt.mpr hj)]; exact (hf.monotone (Fin.le_last ⟨i.1, hi⟩)).trans_lt hb
  · have := j.isLt; omega

private lemma shoot_nextB_cont_tendsto {Λ R : ℝ} {a nextB : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (ha_lt_R : ∀ {lam}, Λ ≤ lam → a lam < R)
    (ha_cont : ContinuousOn a (Ici Λ))
    (hnextB_mem : ∀ {lam}, Λ < lam → nextB lam ∈ Ioo (a lam) R)
    (hnextB_eq : ∀ {lam}, Λ < lam → F lam (nextB lam) = lam)
    (hF_strict : ∀ {lam b₁ b₂}, Λ < lam → a lam < b₁ → b₁ < b₂ → b₂ ≤ R → F lam b₂ < F lam b₁)
    (hF_anti : ∀ {lam b₁ b₂}, Λ < lam → a lam < b₁ → b₁ ≤ b₂ → b₂ ≤ R → F lam b₂ ≤ F lam b₁)
    (hF_cont : ∀ {lam₀ b}, Λ ≤ lam₀ → a lam₀ < b → b ≤ R →
      ContinuousWithinAt (fun lam ↦ F lam b) (Ici Λ) lam₀)
    (hF_at_Λ : ∀ {b}, a Λ < b → b < R → Λ < F Λ b) :
    ContinuousOn nextB (Ioi Λ) ∧ Tendsto nextB (𝓝[>] Λ) (𝓝 R) := by
  refine ⟨fun lam₀ hlam₀ ↦ Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_,
    Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  · have hb₀ := hnextB_mem hlam₀
    let ε' : ℝ := min (ε / 2) (min ((nextB lam₀ - a lam₀) / 2) ((R - nextB lam₀) / 2))
    have hε' : 0 < ε' := lt_min (half_pos hε)
      (lt_min (half_pos (sub_pos.mpr hb₀.1)) (half_pos (sub_pos.mpr hb₀.2)))
    have hmin := min_le_right (ε / 2) (min ((nextB lam₀ - a lam₀) / 2) ((R - nextB lam₀) / 2))
    have ha₀_lt_lo : a lam₀ < nextB lam₀ - ε' := by linarith [hmin.trans (min_le_left _ _)]
    have hhi_le_R : nextB lam₀ + ε' ≤ R := by linarith [hmin.trans (min_le_right _ _)]
    have hlo_gt : lam₀ < F lam₀ (nextB lam₀ - ε') := by
      simpa [hnextB_eq hlam₀] using hF_strict hlam₀ ha₀_lt_lo (by linarith) hb₀.2.le
    have hhi_lt : F lam₀ (nextB lam₀ + ε') < lam₀ := by
      simpa [hnextB_eq hlam₀] using hF_strict hlam₀ hb₀.1 (by linarith) hhi_le_R
    have hev_lo : ∀ᶠ lam in 𝓝[Ioi Λ] lam₀, lam < F lam (nextB lam₀ - ε') :=
      (((hF_cont hlam₀.le ha₀_lt_lo (by linarith [hb₀.2, hε'])).mono Ioi_subset_Ici_self).sub
        continuousWithinAt_id).eventually (Ioi_mem_nhds (sub_pos.mpr hlo_gt)) |>.mono
        fun _ h ↦ sub_pos.mp h
    have hev_hi : ∀ᶠ lam in 𝓝[Ioi Λ] lam₀, F lam (nextB lam₀ + ε') < lam :=
      (((hF_cont hlam₀.le (by linarith [hb₀.1, hε']) hhi_le_R).mono Ioi_subset_Ici_self).sub
        continuousWithinAt_id).eventually (Iio_mem_nhds (sub_neg.mpr hhi_lt)) |>.mono
        fun _ h ↦ sub_neg.mp h
    have hev_a : ∀ᶠ lam in 𝓝[Ioi Λ] lam₀, a lam < nextB lam₀ - ε' :=
      ((ha_cont lam₀ hlam₀.le).mono Ioi_subset_Ici_self).eventually (Iio_mem_nhds ha₀_lt_lo)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (hev_lo.and (hev_hi.and hev_a)))
    refine ⟨δ, hδ, fun lam hlam hdist ↦ ?_⟩
    obtain ⟨_, _, h3⟩ := hball hdist hlam
    have hgt_lo : nextB lam₀ - ε' < nextB lam := by
      by_contra! hle
      have := hF_anti hlam (hnextB_mem hlam).1 hle (by linarith [hb₀.2, hε'])
      rw [hnextB_eq hlam] at this; linarith
    have hlt_hi : nextB lam < nextB lam₀ + ε' := by
      by_contra! hle
      have := hF_anti hlam (by linarith [h3, hε']) hle (hnextB_mem hlam).2.le
      rw [hnextB_eq hlam] at this; linarith
    have := (min_le_left (ε / 2)
      (min ((nextB lam₀ - a lam₀) / 2) ((R - nextB lam₀) / 2))).trans_lt (half_lt_self hε)
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  · rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    let b₀ : ℝ := max ((a Λ + R) / 2) (R - ε / 2)
    have hb₀_gt : a Λ < b₀ := lt_of_lt_of_le (by linarith [ha_lt_R le_rfl]) (le_max_left _ _)
    have hb₀_R : b₀ < R := max_lt (by linarith [ha_lt_R le_rfl]) (sub_lt_self R (half_pos hε))
    have hcont_b₀ : Tendsto (fun lam ↦ F lam b₀ - lam) (𝓝[>] Λ) (𝓝 (F Λ b₀ - Λ)) :=
      (((hF_cont le_rfl hb₀_gt hb₀_R.le).tendsto.mono_left
        (nhdsWithin_mono _ Ioi_subset_Ici_self)).sub continuousWithinAt_id.tendsto)
    have ha' : Tendsto a (𝓝[>] Λ) (𝓝 (a Λ)) :=
      (ha_cont Λ le_rfl).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    have hev : ∀ᶠ lam in 𝓝[>] Λ, a lam < b₀ ∧ lam < F lam b₀ :=
      (ha'.eventually (Iio_mem_nhds hb₀_gt)).and
        ((hcont_b₀.eventually (Ioi_mem_nhds (sub_pos.mpr (hF_at_Λ hb₀_gt hb₀_R)))).mono
          fun _ h ↦ sub_pos.mp h)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
    refine ⟨δ, hδ, fun {lam} hdist hmem ↦ ?_⟩
    obtain ⟨_, hlt⟩ := hball hdist hmem
    have hb₀_lt : b₀ < nextB lam := by
      by_contra! hle
      have := hF_anti hmem (hnextB_mem hmem).1 hle hb₀_R.le
      rw [hnextB_eq hmem] at this; linarith
    have := le_max_right ((a Λ + R) / 2) (R - ε / 2)
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (hnextB_mem hmem).2)]; linarith

private structure ShootState {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 2 ≤ n) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (k : ℕ) where
  Λ : ℝ
  node : ℝ → Fin (k + 1) → ℝ
  node_pos : ∀ {lam}, Λ < lam → 0 < node lam 0
  node_strictMono : ∀ {lam}, Λ < lam → StrictMono (node lam)
  node_last_lt : ∀ {lam}, Λ < lam → node lam (Fin.last k) < R
  ball_eq : ∀ {lam}, Λ < lam → ballEigFn hn hp hpn q (node lam 0) = lam
  ann_eq : ∀ {lam}, Λ < lam → ∀ j : Fin k,
    annulusEigFn q (node lam j.castSucc, node lam j.succ) = lam
  last_strictAnti : StrictAntiOn (fun lam ↦ node lam (Fin.last k)) (Ioi Λ)
  last_cont : ContinuousOn (fun lam ↦ node lam (Fin.last k)) (Ioi Λ)
  last_tendsto_R : Tendsto (fun lam ↦ node lam (Fin.last k)) (𝓝[>] Λ) (𝓝 R)

private noncomputable def shootBase {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) :
    ShootState hn hp hpn q 0 := by
  let Λ₀ : ℝ := ballEigFn hn hp hpn q R
  have hex : ∀ {lam : ℝ}, Λ₀ < lam →
      ∃ b ∈ Ioo 0 R, ballEigFn hn hp hpn q b = lam := fun {lam} hlam ↦ by
    obtain ⟨δ, hδ, hgt⟩ := tendsto_radialFirstEig_atTop_nhdsGT_zero hn hp hpn q lam
    let b₀ : ℝ := min (δ / 2) (R / 2)
    have hb₀ : b₀ ∈ Ioc 0 R :=
      ⟨lt_min (half_pos hδ) (half_pos hR), (min_le_right _ _).trans (half_le_self hR.le)⟩
    have hb₀_gt : lam < ballEigFn hn hp hpn q b₀ := by
      rw [ballEigFn_of_mem hn hp hpn q hb₀]
      exact hgt b₀ hb₀.1 hb₀.2 ((min_le_left _ _).trans_lt (half_lt_self hδ))
    obtain ⟨b, hb_mem, hb_eq⟩ := intermediate_value_Icc' hb₀.2
      ((continuousOn_ballEigFn hn hp hpn q).mono fun _ hr ↦ ⟨hb₀.1.trans_le hr.1, hr.2⟩)
      ⟨hlam.le, hb₀_gt.le⟩
    exact ⟨b, ⟨hb₀.1.trans_le hb_mem.1, lt_of_le_of_ne hb_mem.2 fun h ↦
      hlam.ne ((congrArg (ballEigFn hn hp hpn q) h.symm).trans hb_eq)⟩, hb_eq⟩
  let t₁ : ℝ → Fin 1 → ℝ := fun lam _ ↦ if h : Λ₀ < lam then (hex h).choose else R / 2
  have ht₁_mem : ∀ {lam}, Λ₀ < lam → t₁ lam 0 ∈ Ioo 0 R :=
    fun h ↦ by dsimp [t₁]; rw [dite_eq_left h]; exact (hex h).choose_spec.1
  have ht₁_eq : ∀ {lam}, Λ₀ < lam → ballEigFn hn hp hpn q (t₁ lam 0) = lam :=
    fun h ↦ by dsimp [t₁]; rw [dite_eq_left h]; exact (hex h).choose_spec.2
  have ht₁_anti : StrictAntiOn (fun lam ↦ t₁ lam (Fin.last 0)) (Ioi Λ₀) := by
    intro lam₁ h₁ lam₂ h₂ hlt; change t₁ lam₂ 0 < t₁ lam₁ 0
    by_contra! hle; rcases hle.eq_or_lt with heq | hlt'
    · have := (ht₁_eq h₁).symm.trans ((congrArg _ heq).trans (ht₁_eq h₂)); linarith
    · have := strictAntiOn_ballEigFn hn hp hpn q
        (Ioo_subset_Ioc_self (ht₁_mem h₁)) (Ioo_subset_Ioc_self (ht₁_mem h₂)) hlt'
      linarith [ht₁_eq h₁, ht₁_eq h₂]
  obtain ⟨ht₁_cont, ht₁_tend⟩ := shoot_nextB_cont_tendsto (Λ := Λ₀) (R := R) (a := fun _ ↦ 0)
    (nextB := fun lam ↦ t₁ lam (Fin.last 0)) (F := fun _ b ↦ ballEigFn hn hp hpn q b)
    (fun _ ↦ hR) continuousOn_const (fun h ↦ ht₁_mem h) (fun h ↦ ht₁_eq h)
    (fun _ hb₁ h12 hb₂ ↦ strictAntiOn_ballEigFn hn hp hpn q ⟨hb₁, (h12.trans_le hb₂).le⟩
      ⟨hb₁.trans h12, hb₂⟩ h12)
    (fun _ hb₁ h12 hb₂ ↦ (strictAntiOn_ballEigFn hn hp hpn q).antitoneOn
      ⟨hb₁, h12.trans hb₂⟩ ⟨hb₁.trans_le h12, hb₂⟩ h12)
    (fun _ _ _ ↦ continuousWithinAt_const)
    (fun hb hR' ↦ strictAntiOn_ballEigFn hn hp hpn q ⟨hb, hR'.le⟩ ⟨hR, le_rfl⟩ hR')
  exact ⟨Λ₀, t₁, fun h ↦ (ht₁_mem h).1, fun _ _ _ hij ↦ absurd hij (by omega),
    fun h ↦ (ht₁_mem h).2, ht₁_eq, fun _ j ↦ Fin.elim0 j, ht₁_anti, ht₁_cont, ht₁_tend⟩

private lemma exists_shootRoot {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R))
    {k : ℕ} (S : ShootState hn hp hpn q k) :
    ∃ lam_next : ℝ, S.Λ < lam_next ∧
      annulusEigFn q (S.node lam_next (Fin.last k), R) = lam_next := by
  let last : ℝ → ℝ := fun lam ↦ S.node lam (Fin.last k)
  obtain ⟨δ, hδ, hgt⟩ := annulusFirstEig_gt_of_sub_lt (n := n) (R := R) (half_pos hR) q (S.Λ + 2)
  have hev1 : ∀ᶠ lam in 𝓝[>] S.Λ, lam ∈ Ioo S.Λ (S.Λ + 1) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_add_one S.Λ))] with lam h1 h2; exact ⟨h1, h2⟩
  have hev2 : ∀ᶠ lam in 𝓝[>] S.Λ, max (R / 2) (R - δ / 2) < last lam :=
    S.last_tendsto_R.eventually (Ioi_mem_nhds
      (max_lt (half_lt_self hR) (sub_lt_self R (half_pos hδ))))
  obtain ⟨lam_lo, hlo_I, hlo_last⟩ := (hev1.and hev2).exists
  have hlo_half : R / 2 ≤ last lam_lo := (le_max_left _ _).trans hlo_last.le
  have hlo_lt_R : last lam_lo < R := S.node_last_lt hlo_I.1
  have hlo_eig_gt : S.Λ + 2 < annulusEigFn q (last lam_lo, R) := by
    rw [annulusEigFn_of_mem q ((half_pos hR).trans_le hlo_half) hlo_lt_R le_rfl]
    exact hgt (last lam_lo) R hlo_half hlo_lt_R le_rfl
      (by linarith [(le_max_right (R / 2) (R - δ / 2)).trans_lt hlo_last])
  let lam_hi : ℝ := max lam_lo (annulusEigFn q (last lam_lo, R) + 1)
  have hhi_Λ : S.Λ < lam_hi := hlo_I.1.trans_le (le_max_left _ _)
  have hhi_pos : 0 < last lam_hi :=
    (S.node_pos hhi_Λ).trans_le ((S.node_strictMono hhi_Λ).monotone (Fin.zero_le _))
  have hhi_le_lo : last lam_hi ≤ last lam_lo :=
    (le_max_left lam_lo _).eq_or_lt.elim (fun h ↦ (congrArg last h).ge) fun h ↦
      (S.last_strictAnti hlo_I.1 hhi_Λ h).le
  have hhi_eig_lt : annulusEigFn q (last lam_hi, R) < lam_hi :=
    (annulusEigFn_le_of_subset q hhi_pos hhi_le_lo hlo_lt_R le_rfl le_rfl).trans_lt
      (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _))
  let F : ℝ → ℝ := fun lam ↦ annulusEigFn q (last lam, R) - lam
  have hF_cont : ContinuousOn F (Icc lam_lo lam_hi) := by
    have hsub : Icc lam_lo lam_hi ⊆ Ioi S.Λ := fun _ h ↦ hlo_I.1.trans_le h.1
    exact ((continuousOn_annulusEigFn q).comp ((S.last_cont.mono hsub).prodMk continuousOn_const)
      fun lam h ↦ ⟨(S.node_pos (hsub h)).trans_le ((S.node_strictMono (hsub h)).monotone
        (Fin.zero_le _)), S.node_last_lt (hsub h), le_rfl⟩).sub continuousOn_id
  obtain ⟨lam_next, hnext_mem, hnext_eq⟩ := intermediate_value_Icc' (le_max_left _ _) hF_cont
    ⟨show F lam_hi ≤ (0 : ℝ) by dsimp [F]; linarith,
      show (0 : ℝ) ≤ F lam_lo by dsimp [F]; linarith [hlo_I.2]⟩
  exact ⟨lam_next, hlo_I.1.trans_le hnext_mem.1, sub_eq_zero.mp hnext_eq⟩

private noncomputable def shootStep {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R))
    {k : ℕ} (S : ShootState hn hp hpn q k) : ShootState hn hp hpn q (k + 1) := by
  let last : ℝ → ℝ := fun lam ↦ S.node lam (Fin.last k)
  let Λ₁ : ℝ := (exists_shootRoot hn hR hp hpn q S).choose
  have ⟨hΛ₁, hΛ₁_eq⟩ := (exists_shootRoot hn hR hp hpn q S).choose_spec
  have hex : ∀ {lam : ℝ}, Λ₁ < lam →
      ∃ b ∈ Ioo (last lam) R, annulusEigFn q (last lam, b) = lam := fun {lam} hlam ↦ by
    have hΛlam : S.Λ < lam := hΛ₁.trans hlam
    let a : ℝ := last lam
    have ha_pos : 0 < a := (S.node_pos hΛlam).trans_le
      ((S.node_strictMono hΛlam).monotone (Fin.zero_le _))
    have ha_lt_Λ₁ : a < last Λ₁ := S.last_strictAnti hΛ₁ hΛlam hlam
    have heig_R_lt : annulusEigFn q (a, R) < lam := by
      have := annulusEigFn_lt_of_ssubset q ha_pos ha_lt_Λ₁.le
        (S.node_last_lt hΛ₁) le_rfl le_rfl (Or.inl ha_lt_Λ₁); linarith
    obtain ⟨δ, hδ, hgt⟩ := annulusFirstEig_gt_of_sub_lt (n := n) (R := R) ha_pos q lam
    let b₀ : ℝ := min ((a + R) / 2) (a + δ / 2)
    have hb₀_gt_a : a < b₀ := lt_min (by linarith [S.node_last_lt hΛlam]) (by linarith)
    have hb₀_lt_R : b₀ < R := (min_le_left _ _).trans_lt (by linarith [S.node_last_lt hΛlam])
    have hb₀_gt : lam < annulusEigFn q (a, b₀) := by
      rw [annulusEigFn_of_mem q ha_pos hb₀_gt_a hb₀_lt_R.le]
      exact hgt a b₀ le_rfl hb₀_gt_a hb₀_lt_R.le
        (by linarith [min_le_right ((a + R) / 2) (a + δ / 2)])
    obtain ⟨b, hb_mem, hb_eq⟩ := intermediate_value_Icc' hb₀_lt_R.le
      ((continuousOn_annulusEigFn q).comp (continuousOn_const.prodMk continuousOn_id)
        fun b hb ↦ ⟨ha_pos, hb₀_gt_a.trans_le hb.1, hb.2⟩) ⟨heig_R_lt.le, hb₀_gt.le⟩
    exact ⟨b, ⟨hb₀_gt_a.trans_le hb_mem.1, lt_of_le_of_ne hb_mem.2 fun h ↦
      heig_R_lt.ne (h ▸ hb_eq)⟩, hb_eq⟩
  let nextB : ℝ → ℝ := fun lam ↦ if h : Λ₁ < lam then (hex h).choose else R
  have hnextB_mem : ∀ {lam}, Λ₁ < lam → nextB lam ∈ Ioo (last lam) R := fun {lam} h ↦ by
    dsimp [nextB]; rw [dite_eq_left h]; exact (hex h).choose_spec.1
  have hnextB_eq : ∀ {lam}, Λ₁ < lam → annulusEigFn q (last lam, nextB lam) = lam :=
    fun {lam} h ↦ by dsimp [nextB]; rw [dite_eq_left h]; exact (hex h).choose_spec.2
  let node' : ℝ → Fin (k + 2) → ℝ := fun lam ↦ appendNode (S.node lam) (nextB lam)
  have hnode'_last : ∀ lam, node' lam (Fin.last (k + 1)) = nextB lam := fun lam ↦
    appendNode_last (S.node lam) (nextB lam)
  have hnode'_mono : ∀ {lam}, Λ₁ < lam → StrictMono (node' lam) := fun {lam} h ↦
    appendNode_strictMono (S.node_strictMono (hΛ₁.trans h)) (hnextB_mem h).1
  have hnode'_pos : ∀ {lam}, Λ₁ < lam → 0 < node' lam 0 := fun h ↦ by
    dsimp [node']; rw [← Fin.castSucc_zero, appendNode_castSucc]; exact S.node_pos (hΛ₁.trans h)
  have hnode'_ball : ∀ {lam}, Λ₁ < lam → ballEigFn hn hp hpn q (node' lam 0) = lam := fun h ↦ by
    dsimp [node']; rw [← Fin.castSucc_zero, appendNode_castSucc]; exact S.ball_eq (hΛ₁.trans h)
  have hnode'_ann : ∀ {lam}, Λ₁ < lam → ∀ j : Fin (k + 1),
      annulusEigFn q (node' lam j.castSucc, node' lam j.succ) = lam := fun h j ↦ by
    by_cases hj : j.1 = k
    · rw [show j = Fin.last k from Fin.ext hj, show (Fin.last k).succ = Fin.last (k + 1) from rfl]
      dsimp [node']; rw [appendNode_castSucc, appendNode_last]; exact hnextB_eq h
    · let j₀ : Fin k := ⟨j.1, by omega⟩
      dsimp [node']; rw [show j.castSucc = j₀.castSucc.castSucc from Fin.ext rfl,
        show j.succ = j₀.succ.castSucc from Fin.ext rfl, appendNode_castSucc,
        appendNode_castSucc]
      exact S.ann_eq (hΛ₁.trans h) j₀
  have ha_pos : ∀ {lam}, Λ₁ ≤ lam → 0 < last lam := fun h ↦
    (S.node_pos (hΛ₁.trans_le h)).trans_le
      ((S.node_strictMono (hΛ₁.trans_le h)).monotone (Fin.zero_le _))
  have hnextB_anti : StrictAntiOn (fun lam ↦ node' lam (Fin.last (k + 1))) (Ioi Λ₁) := by
    intro lam₁ h₁ lam₂ h₂ hlt; dsimp only; rw [hnode'_last, hnode'_last]
    have ha₂₁ : last lam₂ < last lam₁ := S.last_strictAnti (hΛ₁.trans h₁) (hΛ₁.trans h₂) hlt
    by_contra! hle
    have := annulusEigFn_lt_of_ssubset q (ha_pos h₂.le) ha₂₁.le (hnextB_mem h₁).1 hle
      (hnextB_mem h₂).2.le (Or.inl ha₂₁)
    linarith [hnextB_eq h₁, hnextB_eq h₂]
  obtain ⟨hnextB_cont, hnextB_tend⟩ := shoot_nextB_cont_tendsto (Λ := Λ₁) (R := R) (a := last)
    (nextB := fun lam ↦ node' lam (Fin.last (k + 1)))
    (F := fun lam b ↦ annulusEigFn q (last lam, b))
    (fun h ↦ S.node_last_lt (hΛ₁.trans_le h)) (S.last_cont.mono (Ici_subset_Ioi.mpr hΛ₁))
    (fun h ↦ by rw [hnode'_last]; exact hnextB_mem h)
    (fun h ↦ by rw [hnode'_last]; exact hnextB_eq h)
    (fun hlam hb₁ h12 hb₂ ↦ annulusEigFn_lt_of_ssubset q (ha_pos hlam.le) le_rfl hb₁ h12.le hb₂
      (Or.inr h12))
    (fun hlam hb₁ h12 hb₂ ↦ annulusEigFn_le_of_subset q (ha_pos hlam.le) le_rfl hb₁ h12 hb₂)
    (fun {lam₀ b} hlam₀ hlb hbR ↦ by
      have hsub := (S.last_cont lam₀ (hΛ₁.trans_le hlam₀)).mono (Ici_subset_Ioi.mpr hΛ₁)
      have hev : ∀ᶠ lam in 𝓝[Ici Λ₁] lam₀,
          (last lam, b) ∈ {x : ℝ × ℝ | 0 < x.1 ∧ x.1 < x.2 ∧ x.2 ≤ R} := by
        filter_upwards [self_mem_nhdsWithin, hsub.eventually (Iio_mem_nhds hlb)] with lam h1 h2
        exact ⟨ha_pos h1, h2, hbR⟩
      exact (continuousOn_annulusEigFn q (last lam₀, b) ⟨ha_pos hlam₀, hlb, hbR⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨(hsub.prodMk continuousWithinAt_const).tendsto, hev⟩))
    (fun {b} hb₁ hb₂ ↦ by
      have h := annulusEigFn_lt_of_ssubset q (ha_pos le_rfl) le_rfl hb₁ hb₂.le le_rfl (Or.inr hb₂)
      rwa [hΛ₁_eq] at h)
  exact ⟨Λ₁, node', hnode'_pos, hnode'_mono, fun h ↦ hnode'_last _ ▸ (hnextB_mem h).2,
    hnode'_ball, hnode'_ann, hnextB_anti, hnextB_cont, hnextB_tend⟩

private noncomputable def shootSeq {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) :
    ∀ k : ℕ, ShootState hn hp hpn q k
  | 0 => shootBase hn hR hp hpn q
  | k + 1 => shootStep hn hR hp hpn q (shootSeq hn hR hp hpn q k)

/-- **Existence of radial eigenfunctions with prescribed interior zero count**: for every `k : ℕ`,
there exist an eigenvalue `lam : ℝ` and a nonzero `u ∈ RadialH10 n R` solving
`IsWeakRadialEigenSol hn hR hp hpn q lam u` with `{r ∈ Ioo 0 R | radialRep u r = 0}.ncard = k`. -/
theorem exists_isWeakRadialEigenSol_of_zeroCount {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R))
    (k : ℕ) :
    ∃ (lam : ℝ) (u : RadialH10 n R), u ≠ 0 ∧
      IsWeakRadialEigenSol hn hR hp hpn q lam u ∧
      {r ∈ Ioo 0 R | radialRep n R (by omega) u r = 0}.ncard = k := by
  let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
  rcases k with _ | k'
  · refine ⟨radialFirstEig hn hR hp hpn q, ballGroundState hn hR hp hpn q,
      ballGroundState_ne_zero hn hR hp hpn q,
      isWeakRadialEigenSol_iff.mpr (radialForm_ballGroundState hn hR hp hpn q), ?_⟩
    have hZ : {r ∈ Ioo 0 R |
        radialRep n R (by omega) (ballGroundState hn hR hp hpn q) r = 0} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ hr ↦
        (ballGroundState_pos hn hR hp hpn q hr.1).ne' hr.2
    rw [hZ, Set.ncard_empty]
  · let S := shootSeq hn hR hp hpn q k'
    obtain ⟨Λ, hΛ, hΛ_eq⟩ := exists_shootRoot hn hR hp hpn q S
    let f : Fin (k' + 2) → ℝ := appendNode (S.node Λ) R
    let τ : Fin (k' + 3) → ℝ := fun i ↦
      if hi : i.1 = 0 then 0 else f ⟨i.1 - 1, by have := i.isLt; omega⟩
    have hτ0 : τ 0 = 0 := rfl
    have hτ_succ : ∀ j : Fin (k' + 2), τ j.succ = f j := fun _ ↦ rfl
    have hτR : τ (Fin.last (k' + 2)) = R := appendNode_last (S.node Λ) R
    have hf_mono : StrictMono f :=
      appendNode_strictMono (S.node_strictMono hΛ) (S.node_last_lt hΛ)
    have hf0 : 0 < f 0 := by simpa [f, appendNode] using S.node_pos hΛ
    have hτ_mono : StrictMono τ := fun i j hij ↦ by
      have hij' : i.1 < j.1 := hij
      dsimp [τ]; split_ifs with h1 h2
      · omega
      · exact hf0.trans_le (hf_mono.monotone (Fin.zero_le _))
      · omega
      · exact hf_mono (Fin.mk_lt_mk.mpr (by omega))
    have hball : radialFirstEig hn (hτ0.symm.trans_lt (hτ_mono
        (Fin.mk_lt_mk.mpr Nat.zero_lt_one : (0 : Fin (k' + 3)) < ⟨1, by omega⟩))) hp hpn
        (radialRestrictMeasure ((hτ_mono.monotone (Fin.le_last _)).trans_eq hτR) q) = Λ := by
      have hb₁_eq : τ ⟨1, by omega⟩ = S.node Λ 0 := appendNode_castSucc (S.node Λ) R 0
      have hsub := S.ball_eq hΛ
      rw [ballEigFn_of_mem hn hp hpn q ⟨S.node_pos hΛ,
        (S.node_last_lt hΛ).le.trans' ((S.node_strictMono hΛ).monotone (Fin.zero_le _))⟩] at hsub
      exact (radialFirstEig_congr_right hn hp hpn q _ (S.node_pos hΛ) _ _ hb₁_eq).trans hsub
    have hann : ∀ j : Fin (k' + 1),
        annulusEigFn q (τ ⟨j.1 + 1, by omega⟩, τ ⟨j.1 + 2, by omega⟩) = Λ := fun j ↦ by
      rw [show (⟨j.1 + 1, by omega⟩ : Fin (k' + 3)) = j.castSucc.succ from rfl,
        show (⟨j.1 + 2, by omega⟩ : Fin (k' + 3)) = j.succ.succ from rfl, hτ_succ, hτ_succ]
      by_cases hj : j.1 = k'
      · rw [show j = Fin.last k' from Fin.ext hj,
          show (Fin.last k').succ = Fin.last (k' + 1) from rfl]
        dsimp [f]; rw [appendNode_castSucc, appendNode_last]; exact hΛ_eq
      · let j₀ : Fin k' := ⟨j.1, by omega⟩
        dsimp [f]; rw [show j.castSucc = j₀.castSucc.castSucc from Fin.ext rfl,
          show j.succ = j₀.succ.castSucc from Fin.ext rfl, appendNode_castSucc,
          appendNode_castSucc]; exact S.ann_eq hΛ j₀
    exact exists_isWeakRadialEigenSol_of_matching_nodes hn hR hp hpn q hτ0 hτR hτ_mono hball hann

/-! ### 3. Spectral Ordering, Canonical 1-Indexed Eigendata, and Nodal Radii -/

private lemma radialSpecData {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) :
    let μ := radialFormBoundConst n R p (1 / 2) ‖q‖ + 1 / 2
    ∃ (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (radialMeasure n R))) (lam : ℕ → ℝ)
      (e : ℕ → RadialH10 n R), Monotone lam ∧ Tendsto lam atTop atTop ∧
        (∀ k, -μ < lam k) ∧ (∀ k, radialValL n R (by omega) (e k) = b k) ∧
        (∀ k v, radialForm hn hR hp hpn q (e k) v =
          lam k * ⟪radialValL n R (by omega) (e k), radialValL n R (by omega) v⟫_ℝ) :=
  radialForm_exists_spectral_sequence hn hR hp hpn (le_refl ‖q‖)

private noncomputable def radialBasisSeq {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (radialMeasure n R)) :=
  (radialSpecData hn hR hp hpn q).choose

/-- `0`-indexed nondecreasing Dirichlet spectral sequence `λ_k^{seq}(q)` (`k : ℕ`). -/
def radialEigvalSeq {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) : ℕ → ℝ :=
  (radialSpecData hn hR hp hpn q).choose_spec.choose

/-- Definitional formula for `radialEigvalSeq`. -/
theorem radialEigvalSeq_def {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) :
    radialEigvalSeq hn hR hp hpn q =
      (radialForm_exists_spectral_sequence hn hR hp hpn (le_refl ‖q‖)).choose_spec.choose := by
  rw [radialEigvalSeq]

/-- `0`-indexed orthonormal eigenfunctions corresponding to `radialEigvalSeq`. -/
def radialEigvalEigvec {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) : ℕ → RadialH10 n R :=
  (radialSpecData hn hR hp hpn q).choose_spec.choose_spec.choose

/-- Definitional formula for `radialEigvalEigvec`. -/
theorem radialEigvalEigvec_def {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) :
    radialEigvalEigvec hn hR hp hpn q =
      (radialForm_exists_spectral_sequence hn hR hp hpn
        (le_refl ‖q‖)).choose_spec.choose_spec.choose := by
  rw [radialEigvalEigvec]

private lemma radialValL_radialEigvalEigvec {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (k : ℕ) :
    radialValL n R (by omega) (radialEigvalEigvec hn hR hp hpn q k) =
      radialBasisSeq hn hR hp hpn q k :=
  (radialSpecData hn hR hp hpn q).choose_spec.choose_spec.choose_spec.2.2.2.1 k

/-- Each `radialEigvalEigvec q k` has unit `L²_w(0, R)` norm. -/
theorem norm_radialValL_radialEigvalEigvec {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (k : ℕ) :
    ‖radialValL n R (by omega) (radialEigvalEigvec hn hR hp hpn q k)‖ = 1 := by
  rw [radialValL_radialEigvalEigvec]; exact (radialBasisSeq hn hR hp hpn q).orthonormal.1 k

/-- Each `radialEigvalEigvec q k` is nonzero. -/
theorem radialEigvalEigvec_ne_zero {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (k : ℕ) :
    radialEigvalEigvec hn hR hp hpn q k ≠ 0 := fun h ↦ by
  simpa [h] using norm_radialValL_radialEigvalEigvec hn hR hp hpn q k

/-- Each `radialEigvalEigvec q k` is a weak radial eigenfunction with eigenvalue
`radialEigvalSeq q k`. -/
theorem isWeakRadialEigenSol_radialEigvalEigvec {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R))
    (k : ℕ) :
    IsWeakRadialEigenSol hn hR hp hpn q (radialEigvalSeq hn hR hp hpn q k)
      (radialEigvalEigvec hn hR hp hpn q k) := by
  rw [isWeakRadialEigenSol_iff, radialEigvalSeq_def, radialEigvalEigvec_def]
  exact (radialSpecData hn hR hp hpn q).choose_spec.choose_spec.choose_spec.2.2.2.2 k

/-- Strict monotonicity of the `0`-indexed eigenvalue sequence `radialEigvalSeq q`. -/
theorem strictMono_radialEigvalSeq {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) :
    StrictMono (radialEigvalSeq hn hR hp hpn q) := by
  have hmono : Monotone (radialEigvalSeq hn hR hp hpn q) :=
    (radialSpecData hn hR hp hpn q).choose_spec.choose_spec.choose_spec.1
  intro i j hij
  refine lt_of_le_of_ne (hmono hij.le) fun heq ↦ ?_
  have hi := isWeakRadialEigenSol_radialEigvalEigvec hn hR hp hpn q i
  have hj := isWeakRadialEigenSol_radialEigvalEigvec hn hR hp hpn q j
  rw [heq] at hi
  obtain ⟨c, hc⟩ := radial_eigenvalue_simple hi (radialEigvalEigvec_ne_zero hn hR hp hpn q i) hj
  have h0 := (radialBasisSeq hn hR hp hpn q).orthonormal.2 hij.ne
  have h1 : ‖radialBasisSeq hn hR hp hpn q j‖ ^ 2 = 1 := by
    rw [(radialBasisSeq hn hR hp hpn q).orthonormal.1 j, one_pow]
  have h2 : ‖radialBasisSeq hn hR hp hpn q j‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, ← radialValL_radialEigvalEigvec]; nth_rw 2 [hc]
    rw [map_smul, real_inner_smul_right, radialValL_radialEigvalEigvec,
      radialValL_radialEigvalEigvec, real_inner_comm, h0, mul_zero]
  linarith

/-- Divergent spectral asymptotics `radialEigvalSeq q k → +∞`. -/
theorem radialEigvalSeq_tendsto_atTop {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) :
    Tendsto (radialEigvalSeq hn hR hp hpn q) atTop atTop :=
  (radialSpecData hn hR hp hpn q).choose_spec.choose_spec.choose_spec.2.1

/-- Spectral completeness: every eigenvalue `lam` admitting a nonzero weak radial eigenfunction
lies in `Set.range (radialEigvalSeq q)`. -/
theorem mem_range_radialEigvalSeq_of_isWeakRadialEigenSol {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) {q : Lp ℝ p (radialMeasure n R)}
    {lam : ℝ} {u : RadialH10 n R} (hu_ne : u ≠ 0)
    (heig : IsWeakRadialEigenSol hn hR hp hpn q lam u) :
    lam ∈ Set.range (radialEigvalSeq hn hR hp hpn q) := by
  by_contra hnot
  have hne : ∀ k : ℕ, radialEigvalSeq hn hR hp hpn q k ≠ lam := fun k hk ↦ hnot ⟨k, hk⟩
  have hortho : ∀ k : ℕ,
      ⟪radialBasisSeq hn hR hp hpn q k, radialValL n R (by omega) u⟫_ℝ = 0 := by
    intro k
    have hk := isWeakRadialEigenSol_iff.mp
      (isWeakRadialEigenSol_radialEigvalEigvec hn hR hp hpn q k) u
    have hu := isWeakRadialEigenSol_iff.mp heig (radialEigvalEigvec hn hR hp hpn q k)
    rw [radialForm_symm, hk] at hu
    nth_rw 2 [real_inner_comm] at hu
    have hmul : (lam - radialEigvalSeq hn hR hp hpn q k) *
        ⟪radialValL n R (by omega) (radialEigvalEigvec hn hR hp hpn q k),
          radialValL n R (by omega) u⟫_ℝ = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hsub | hinn
    · exact absurd (sub_eq_zero.mp hsub).symm (hne k)
    · rwa [radialValL_radialEigvalEigvec] at hinn
  have hrepr : (radialBasisSeq hn hR hp hpn q).repr (radialValL n R (by omega) u) = 0 := by
    ext k; simp only [HilbertBasis.repr_apply_apply, lp.coeFn_zero, Pi.zero_apply]; exact hortho k
  have hu0 : radialValL n R (by omega) u = 0 :=
    (radialBasisSeq hn hR hp hpn q).repr.injective (hrepr.trans (map_zero _).symm)
  exact hu_ne (radialValL_injective (by omega) (hu0.trans (map_zero _).symm))

private lemma interiorZeros_smul {n : ℕ} {R : ℝ} (hn : 1 ≤ n) {c : ℝ} (hc : c ≠ 0)
    (u : RadialH10 n R) :
    {r ∈ Ioo 0 R | radialRep n R hn (c • u) r = 0} =
      {r ∈ Ioo 0 R | radialRep n R hn u r = 0} := by
  ext r; simp only [Set.mem_ofPred_eq, radialRep_smul, mul_eq_zero, or_iff_right hc]

/-- Exact zero count along the spectral sequence: `radialEigvalEigvec q k` has `k` interior
zeros in `(0, R)`. -/
theorem zeroCount_radialEigvalEigvec {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (k : ℕ) :
    {r ∈ Ioo 0 R |
      radialRep n R (by omega) (radialEigvalEigvec hn hR hp hpn q k) r = 0}.ncard = k := by
  let z : ℕ → ℕ := fun j ↦ {r ∈ Ioo 0 R |
    radialRep n R (by omega) (radialEigvalEigvec hn hR hp hpn q j) r = 0}.ncard
  have hz_mono : StrictMono z := fun i j hij ↦
    zeroCount_lt_of_eigval_lt hn hR hp hpn (radialEigvalEigvec_ne_zero hn hR hp hpn q i)
      (radialEigvalEigvec_ne_zero hn hR hp hpn q j)
      (isWeakRadialEigenSol_radialEigvalEigvec hn hR hp hpn q i)
      (isWeakRadialEigenSol_radialEigvalEigvec hn hR hp hpn q j)
      (strictMono_radialEigvalSeq hn hR hp hpn q hij)
  have hz_surj : Function.Surjective z := fun m ↦ by
    obtain ⟨lam, u, hu_ne, heig, hcard⟩ :=
      exists_isWeakRadialEigenSol_of_zeroCount hn hR hp hpn q m
    obtain ⟨j, hj⟩ := mem_range_radialEigvalSeq_of_isWeakRadialEigenSol hn hR hp hpn hu_ne heig
    have heig_j := isWeakRadialEigenSol_radialEigvalEigvec hn hR hp hpn q j
    rw [hj] at heig_j
    obtain ⟨c, hc⟩ := radial_eigenvalue_simple heig_j
      (radialEigvalEigvec_ne_zero hn hR hp hpn q j) heig
    have hc_ne : c ≠ 0 := fun h0 ↦ hu_ne (by simpa [h0] using hc)
    exact ⟨j, by dsimp [z]; rw [← interiorZeros_smul (by omega) hc_ne, ← hc, hcard]⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    obtain ⟨j, hj⟩ := hz_surj k
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · exact absurd ((ih j hjk).symm.trans hj) hjk.ne
    · exact hj
    · have hlt : k < z j := lt_of_le_of_lt (hz_mono.id_le k) (hz_mono hkj)
      simp only [hj] at hlt; exact absurd hlt (lt_irrefl k)

/-- Canonical `1`-indexed radial eigenvalue `λ_m(q)` (`m ≥ 1`). -/
def radialEigval {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (m : ℕ) : ℝ :=
  radialEigvalSeq hn hR hp hpn q (m - 1)

/-- Definitional formula for `radialEigval`. -/
theorem radialEigval_def {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (m : ℕ) :
    radialEigval hn hR hp hpn q m = radialEigvalSeq hn hR hp hpn q (m - 1) := by rw [radialEigval]

/-- Canonical `1`-indexed `L²_w`-normalized radial eigenfunction `E_m(·; q)` with sign chosen so
`(-1)^m E_m'(R) > 0` (`E_m > 0` near `0`). -/
def radialEigFun {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (m : ℕ) : RadialH10 n R :=
  let u₀ := radialEigvalEigvec hn hR hp hpn q (m - 1)
  let sgn : ℝ := if 0 < (-1 : ℝ) ^ m * radialEigDerivRep n R (by omega) u₀ R then 1 else -1
  sgn • u₀

/-- Definitional formula for `radialEigFun`. -/
theorem radialEigFun_def {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (m : ℕ) :
    radialEigFun hn hR hp hpn q m =
      let u₀ := radialEigvalEigvec hn hR hp hpn q (m - 1)
      let sgn : ℝ := if 0 < (-1 : ℝ) ^ m * radialEigDerivRep n R (by omega) u₀ R then 1 else -1
      sgn • u₀ := by
  rw [radialEigFun]

/-- `radialEigFun hn hR hp hpn q m` has unit `L²_w(0, R)` norm. -/
theorem norm_radialValL_radialEigFun {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (m : ℕ) :
    ‖radialValL n R (by omega) (radialEigFun hn hR hp hpn q m)‖ = 1 := by
  rw [radialEigFun_def, map_smul, norm_smul, Real.norm_eq_abs,
    norm_radialValL_radialEigvalEigvec, mul_one]
  split_ifs <;> simp

/-- `radialEigFun hn hR hp hpn q m` is nonzero. -/
theorem radialEigFun_ne_zero {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (m : ℕ) :
    radialEigFun hn hR hp hpn q m ≠ 0 := fun h ↦ by
  simpa [h] using norm_radialValL_radialEigFun hn hR hp hpn q m

/-- `radialEigFun hn hR hp hpn q m` solves `IsWeakRadialEigenSol` at `radialEigval ... q m`. -/
theorem isWeakRadialEigenSol_radialEigFun {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (m : ℕ) :
    IsWeakRadialEigenSol hn hR hp hpn q (radialEigval hn hR hp hpn q m)
      (radialEigFun hn hR hp hpn q m) := by
  rw [radialEigval_def, radialEigFun_def]
  exact (isWeakRadialEigenSol_radialEigvalEigvec hn hR hp hpn q (m - 1)).smul _

private lemma radialEigDerivRep_smul_of_eigen {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) {q : Lp ℝ p (radialMeasure n R)}
    {lam : ℝ} {u : RadialH10 n R} (hu : IsWeakRadialEigenSol hn hR hp hpn q lam u)
    (c : ℝ) {r : ℝ} (hr : r ∈ Ioc 0 R) :
    radialEigDerivRep n R (by omega) (c • u) r = c * radialEigDerivRep n R (by omega) u r := by
  have hu' : IsWeakRadialInhomSol hn hR hp hpn q (fun _ ↦ 0) lam u := by
    rwa [isWeakRadialEigenSol_def] at hu
  have hcu' : IsWeakRadialInhomSol hn hR hp hpn q (fun _ ↦ 0) lam (c • u) := by
    have hcu := hu.smul c; rwa [isWeakRadialEigenSol_def] at hcu
  rw [radialEigDerivRep_apply, radialEigDerivRep_apply]
  exact (uniqueDiffOn_Ioc 0 R r hr).eq_deriv (Ioc 0 R)
    (hcu'.hasDerivWithinAt_radialRep_Ioc (integrable_zero _ _ _) hr)
    (((hu'.hasDerivWithinAt_radialRep_Ioc (integrable_zero _ _ _) hr).const_mul c).congr
      (fun s _ ↦ radialRep_smul c u s) (radialRep_smul c u r))

/-- Canonical boundary derivative sign: `0 < (-1)^m * radialEigDerivRep (radialEigFun q m) R`. -/
theorem radialEigDerivRep_R_radialEigFun_sign {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (m : ℕ) :
    0 < (-1 : ℝ) ^ m * radialEigDerivRep n R (by omega) (radialEigFun hn hR hp hpn q m) R := by
  rw [radialEigFun_def]
  set u₀ := radialEigvalEigvec hn hR hp hpn q (m - 1)
  have hu₀_eig := isWeakRadialEigenSol_radialEigvalEigvec hn hR hp hpn q (m - 1)
  have hprod_ne : (-1 : ℝ) ^ m * radialEigDerivRep n R (by omega) u₀ R ≠ 0 := mul_ne_zero
    (pow_ne_zero m (by norm_num))
    (radialEigDerivRep_R_ne_zero hu₀_eig (radialEigvalEigvec_ne_zero hn hR hp hpn q (m - 1)))
  rw [radialEigDerivRep_smul_of_eigen hn hR hp hpn hu₀_eig _ ⟨hR, le_rfl⟩]
  split_ifs with hpos
  · linarith
  · have := lt_of_le_of_ne (not_lt.mp hpos) hprod_ne; nlinarith

/-- `radialEigFun hn hR hp hpn q m` has `m - 1` zeros in `(0, R)`. -/
theorem zeroCount_radialEigFun {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (m : ℕ) :
    {r ∈ Ioo 0 R |
      radialRep n R (by omega) (radialEigFun hn hR hp hpn q m) r = 0}.ncard = m - 1 := by
  rw [radialEigFun_def, interiorZeros_smul (by omega) (by split_ifs <;> norm_num),
    zeroCount_radialEigvalEigvec]

/-- Admissible set `Ω_N(R)` of strictly increasing nodal vectors `0 < τ₀ < ⋯ < τ_{N-1} < R`. -/
def admissibleNodalSet (R : ℝ) (N : ℕ) : Set (Fin N → ℝ) :=
  {τ | StrictMono τ ∧ ∀ j : Fin N, τ j ∈ Ioo 0 R}

/-- Definitional formula for `admissibleNodalSet`. -/
theorem admissibleNodalSet_def (R : ℝ) (N : ℕ) :
    admissibleNodalSet R N = {τ : Fin N → ℝ | StrictMono τ ∧ ∀ j : Fin N, τ j ∈ Ioo 0 R} := by
  rw [admissibleNodalSet]

/-- Membership characterization for `admissibleNodalSet`. -/
@[simp]
theorem mem_admissibleNodalSet_iff {R : ℝ} {N : ℕ} {τ : Fin N → ℝ} :
    τ ∈ admissibleNodalSet R N ↔ StrictMono τ ∧ ∀ j : Fin N, τ j ∈ Ioo 0 R := by
  rw [admissibleNodalSet_def, Set.mem_ofPred_eq]

/-- Canonical strictly increasing vector `T_m(q) : Fin (m - 1) → ℝ` of interior zeros of
`radialEigFun ... q m` (`m ≥ 2`; empty when `m < 2`). -/
def nodalVec {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (m : ℕ) : Fin (m - 1) → ℝ :=
  if hm : 1 ≤ m then
    (finite_interior_zeros_of_isWeakRadialEigenSol hn hR hp hpn
      (radialEigFun_ne_zero hn hR hp hpn q m)
      (isWeakRadialEigenSol_radialEigFun hn hR hp hpn q m)).toFinset.orderEmbOfFin
      ((Set.ncard_eq_toFinset_card _ _).symm.trans (zeroCount_radialEigFun hn hR hp hpn q m))
  else fun j ↦ absurd j.isLt (by omega)

/-- Definitional formula for `nodalVec` (`m ≥ 1`). -/
theorem nodalVec_def {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) {m : ℕ} (hm : 1 ≤ m) :
    nodalVec hn hR hp hpn q m =
      (finite_interior_zeros_of_isWeakRadialEigenSol hn hR hp hpn
        (radialEigFun_ne_zero hn hR hp hpn q m)
        (isWeakRadialEigenSol_radialEigFun hn hR hp hpn q m)).toFinset.orderEmbOfFin
        ((Set.ncard_eq_toFinset_card _ _).symm.trans
          (zeroCount_radialEigFun hn hR hp hpn q m)) := by
  rw [nodalVec, dite_eq_left hm]

/-- Canonical `j`-th interior nodal radius `T_{j,m}(q)` (`j : Fin (m - 1)`). -/
def nodalRadius {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (m : ℕ)
    (j : Fin (m - 1)) : ℝ :=
  nodalVec hn hR hp hpn q m j

/-- Definitional evaluation lemma for `nodalRadius`. -/
@[simp]
theorem nodalRadius_apply {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (m : ℕ)
    (j : Fin (m - 1)) :
    nodalRadius hn hR hp hpn q m j = nodalVec hn hR hp hpn q m j := by rw [nodalRadius]

/-- Strict monotonicity of `nodalVec hn hR hp hpn q m`. -/
theorem strictMono_nodalVec {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (m : ℕ) :
    StrictMono (nodalVec hn hR hp hpn q m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact fun i ↦ Fin.elim0 i
  · rw [nodalVec_def hn hR hp hpn q hm]; exact (Finset.orderEmbOfFin _ _).strictMono

/-- Every nodal radius `nodalRadius q m j` lies in `Ioo 0 R`. -/
theorem nodalRadius_mem_Ioo {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (m : ℕ)
    (j : Fin (m - 1)) :
    nodalRadius hn hR hp hpn q m j ∈ Ioo 0 R := by
  have hm : 1 ≤ m := by have := j.isLt; omega
  let hfin := finite_interior_zeros_of_isWeakRadialEigenSol hn hR hp hpn
    (radialEigFun_ne_zero hn hR hp hpn q m) (isWeakRadialEigenSol_radialEigFun hn hR hp hpn q m)
  have hcard : hfin.toFinset.card = m - 1 :=
    (Set.ncard_eq_toFinset_card _ hfin).symm.trans (zeroCount_radialEigFun hn hR hp hpn q m)
  rw [nodalRadius_apply, nodalVec_def hn hR hp hpn q hm]
  exact (hfin.mem_toFinset.mp (Finset.orderEmbOfFin_mem hfin.toFinset hcard j)).1

/-- For `m ≥ 2`, `nodalVec hn hR hp hpn q m ∈ admissibleNodalSet R (m - 1)`. -/
theorem nodalVec_mem_admissibleNodalSet {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (m : ℕ) :
    nodalVec hn hR hp hpn q m ∈ admissibleNodalSet R (m - 1) :=
  mem_admissibleNodalSet_iff.mpr
    ⟨strictMono_nodalVec hn hR hp hpn q m, fun j ↦ nodalRadius_mem_Ioo hn hR hp hpn q m j⟩

/-- Exact characterization of the interior zeros of `radialEigFun q m` for `m ≥ 1`. -/
theorem radialRep_radialEigFun_eq_zero_iff {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R))
    {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : r ∈ Ioo 0 R) :
    radialRep n R (by omega) (radialEigFun hn hR hp hpn q m) r = 0 ↔
      ∃ j : Fin (m - 1), r = nodalRadius hn hR hp hpn q m j := by
  let hfin := finite_interior_zeros_of_isWeakRadialEigenSol hn hR hp hpn
    (radialEigFun_ne_zero hn hR hp hpn q m) (isWeakRadialEigenSol_radialEigFun hn hR hp hpn q m)
  have hcard : hfin.toFinset.card = m - 1 :=
    (Set.ncard_eq_toFinset_card _ hfin).symm.trans (zeroCount_radialEigFun hn hR hp hpn q m)
  constructor
  · intro hz
    have hmem : r ∈ (hfin.toFinset : Set ℝ) := by rw [Set.Finite.coe_toFinset]; exact ⟨hr, hz⟩
    rw [← Finset.range_orderEmbOfFin hfin.toFinset hcard] at hmem
    obtain ⟨j, hj⟩ := hmem
    exact ⟨j, by rw [nodalRadius_apply, nodalVec_def hn hR hp hpn q hm, hj]⟩
  · rintro ⟨j, rfl⟩
    simpa [nodalRadius_apply, nodalVec_def hn hR hp hpn q hm] using
      (hfin.mem_toFinset.mp (Finset.orderEmbOfFin_mem hfin.toFinset hcard j)).2

private lemma radialEigFun_sign_left_of_deriv {f : ℝ → ℝ} {a z dz : ℝ} {i : ℕ}
    (haz : a < z) (ha0 : 0 ≤ a) (hf_cont : ContinuousOn f (Ioo a z))
    (hf_ne : ∀ r ∈ Ioo a z, f r ≠ 0) (hfz : f z = 0)
    (hder : HasDerivWithinAt f dz (Ioc 0 z) z) (hd_neg : (-1 : ℝ) ^ i * dz < 0) :
    ∀ r ∈ Ioo a z, 0 < (-1 : ℝ) ^ i * f r := by
  have hcont_sgn : ContinuousOn (fun r ↦ (-1 : ℝ) ^ i * f r) (Ioo a z) :=
    continuousOn_const.mul hf_cont
  have hne_sgn : ∀ r ∈ Ioo a z, (-1 : ℝ) ^ i * f r ≠ 0 := fun r hr ↦
    mul_ne_zero (pow_ne_zero i (by norm_num)) (hf_ne r hr)
  rcases strict_sign_of_continuousOn_Ioo haz hcont_sgn hne_sgn with hpos | hneg
  · exact hpos
  · exfalso
    let _ : (𝓝[Ioo a z] z).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsLT haz]; infer_instance
    have hsub : Ioo a z ⊆ Ioc 0 z := fun s hs ↦ ⟨ha0.trans_lt hs.1, hs.2.le⟩
    have hslope : Tendsto (fun s ↦ (-1 : ℝ) ^ i * slope f z s) (𝓝[Ioo a z] z)
        (𝓝 ((-1 : ℝ) ^ i * dz)) :=
      ((hasDerivWithinAt_iff_tendsto_slope.mp (hder.mono hsub)).mono_left
        (nhdsWithin_mono (s := Ioo a z) z fun s hs ↦ ⟨hs, hs.2.ne⟩)).const_mul ((-1 : ℝ) ^ i)
    have hge : 0 ≤ (-1 : ℝ) ^ i * dz := ge_of_tendsto hslope
      (eventually_nhdsWithin_of_forall fun s hs ↦ by
        rw [slope_def_field, hfz, sub_zero, div_eq_mul_inv, ← mul_assoc]
        exact mul_nonneg_of_nonpos_of_nonpos (hneg s hs).le
          (inv_nonpos.mpr (sub_neg.mpr hs.2).le))
    linarith

/-- Canonical alternating-sign partition of `radialEigFun q m` (`m ≥ 1`): on each subinterval
`(τ_i, τ_{i+1})` between consecutive extended nodal points `0 = τ_0 < τ_1 < ⋯ < τ_m = R`,
`0 < (-1)^i E_m(r; q)`. -/
theorem radialRep_radialEigFun_sign_on_subinterval {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R))
    {m : ℕ} (hm : 1 ≤ m) :
    let τ : Fin (m + 1) → ℝ := fun i ↦
      if hi0 : i.1 = 0 then 0 else if him : i.1 = m then R
      else nodalRadius hn hR hp hpn q m ⟨i.1 - 1, by omega⟩
    ∀ i : Fin m, ∀ r ∈ Ioo (τ i.castSucc) (τ i.succ),
      0 < (-1 : ℝ) ^ i.1 * radialRep n R (by omega) (radialEigFun hn hR hp hpn q m) r := by
  intro τ
  let E := radialEigFun hn hR hp hpn q m
  have hE_ne : E ≠ 0 := radialEigFun_ne_zero hn hR hp hpn q m
  have hE_eig : IsWeakRadialEigenSol hn hR hp hpn q (radialEigval hn hR hp hpn q m) E :=
    isWeakRadialEigenSol_radialEigFun hn hR hp hpn q m
  have hτ_mono : StrictMono τ := fun i j hij ↦ by
    have hij' : i.1 < j.1 := hij
    dsimp [τ]; split_ifs <;> try omega
    · exact (nodalRadius_mem_Ioo hn hR hp hpn q m _).1
    · exact (nodalRadius_mem_Ioo hn hR hp hpn q m _).2
    · exact strictMono_nodalVec hn hR hp hpn q m (Fin.mk_lt_mk.mpr (by omega))
  have hτ0 : τ 0 = 0 := rfl
  have hτR : τ (Fin.last m) = R := by dsimp [τ]; rw [dite_eq_right (by omega), dite_eq_left rfl]
  have hτ_nonneg : ∀ j : Fin (m + 1), 0 ≤ τ j := fun j ↦
    hτ0.symm.trans_le (hτ_mono.monotone (Fin.zero_le j))
  have hτ_le_R : ∀ j : Fin (m + 1), τ j ≤ R := fun j ↦
    (hτ_mono.monotone (Fin.le_last j)).trans_eq hτR
  have hno_zero : ∀ i : Fin m, ∀ r ∈ Ioo (τ i.castSucc) (τ i.succ),
      radialRep n R (by omega) E r ≠ 0 := fun i r hr hz ↦ by
    obtain ⟨j, rfl⟩ := (radialRep_radialEigFun_eq_zero_iff hn hR hp hpn q hm
      ⟨(hτ_nonneg _).trans_lt hr.1, hr.2.trans_le (hτ_le_R _)⟩).mp hz
    have hτj : τ ⟨j.1 + 1, by omega⟩ = nodalRadius hn hR hp hpn q m j := by
      dsimp [τ]; exact dite_eq_right (by omega)
    rw [← hτj] at hr
    have h1 := hτ_mono.lt_iff_lt.mp hr.1
    have h2 := hτ_mono.lt_iff_lt.mp hr.2
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2; omega
  have hcont : ∀ i : Fin m, ContinuousOn (radialRep n R (by omega) E)
      (Ioo (τ i.castSucc) (τ i.succ)) := fun i ↦
    (continuousOn_radialRep E).mono fun s hs ↦
      ⟨(hτ_nonneg _).trans_lt hs.1, (hs.2.trans_le (hτ_le_R _)).le⟩
  have hstep_all : ∀ d : ℕ, d ≤ m - 1 →
      ∀ r ∈ Ioo (τ ⟨m - 1 - d, by omega⟩) (τ ⟨m - d, by omega⟩),
        0 < (-1 : ℝ) ^ (m - 1 - d) * radialRep n R (by omega) E r := by
    intro d hd
    induction d with
    | zero =>
      simp only [Nat.sub_zero]
      let iL : Fin m := ⟨m - 1, by omega⟩
      have hsucc : iL.succ = ⟨m, by omega⟩ := Fin.ext (by dsimp [iL]; omega)
      have heig' := hE_eig; rw [isWeakRadialEigenSol_def] at heig'
      have hd_neg : (-1 : ℝ) ^ (m - 1) * radialEigDerivRep n R (by omega) E R < 0 := by
        have h := radialEigDerivRep_R_radialEigFun_sign hn hR hp hpn q m
        have hpow : (-1 : ℝ) ^ m = -((-1 : ℝ) ^ (m - 1)) := by
          conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ, mul_neg_one]
        rw [hpow, neg_mul] at h; exact neg_pos.mp h
      have hτ_m : τ ⟨m, by omega⟩ = R := hτR
      rw [hτ_m]
      exact radialEigFun_sign_left_of_deriv (hτ_m ▸ hτ_mono (Fin.mk_lt_mk.mpr (by omega)))
        (hτ_nonneg _) (by simpa [iL, hsucc, hτ_m] using hcont iL)
        (by simpa [iL, hsucc, hτ_m] using hno_zero iL) (radialRep_R E)
        (by rw [radialEigDerivRep_apply]
            exact heig'.hasDerivWithinAt_radialRep_Ioc (integrable_zero _ _ _) ⟨hR, le_rfl⟩)
        hd_neg
    | succ d' ih =>
      let z := τ ⟨m - (d' + 1), by omega⟩
      have hz_eq_idx : τ ⟨m - 1 - d', by omega⟩ = z := congrArg τ (Fin.ext (by dsimp; omega))
      have ih' : ∀ r ∈ Ioo z (τ ⟨m - d', by omega⟩),
          0 < (-1 : ℝ) ^ (m - 1 - d') * radialRep n R (by omega) E r := by
        simpa only [hz_eq_idx] using ih (by omega)
      let iL : Fin m := ⟨m - 1 - (d' + 1), by omega⟩
      have hsucc : iL.succ = ⟨m - (d' + 1), by omega⟩ := Fin.ext (by dsimp [iL]; omega)
      have haz : τ ⟨m - 1 - (d' + 1), by omega⟩ < z := hτ_mono (Fin.mk_lt_mk.mpr (by omega))
      have hzb : z < τ ⟨m - d', by omega⟩ := hτ_mono (Fin.mk_lt_mk.mpr (by omega))
      have hz_mem : z ∈ Ioo 0 R := ⟨(hτ_nonneg _).trans_lt haz, hzb.trans_le (hτ_le_R _)⟩
      have hz_eq : radialRep n R (by omega) E z = 0 := by
        have hτj : z = nodalRadius hn hR hp hpn q m ⟨m - 1 - d' - 1, by omega⟩ := by
          rw [← hz_eq_idx]; dsimp [τ]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        rw [hτj]; exact (radialRep_radialEigFun_eq_zero_iff hn hR hp hpn q hm
          (nodalRadius_mem_Ioo hn hR hp hpn q m _)).mpr ⟨_, rfl⟩
      have hd_ne := radialEigDerivRep_ne_zero_of_eq_zero hE_eig hE_ne
        (Ioo_subset_Ioc_self hz_mem) hz_eq
      let dz := radialEigDerivRep n R (by omega) E z
      have hder := hE_eig.hasDerivAt_radialRep hz_mem
      let _ : (𝓝[Ioo z (τ ⟨m - d', by omega⟩)] z).NeBot := by
        rw [nhdsWithin_Ioo_eq_nhdsGT hzb]; infer_instance
      have hslopeR : Tendsto (fun s ↦ (-1 : ℝ) ^ (m - 1 - d') *
          slope (radialRep n R (by omega) E) z s) (𝓝[Ioo z (τ ⟨m - d', by omega⟩)] z)
          (𝓝 ((-1 : ℝ) ^ (m - 1 - d') * dz)) :=
        ((hasDerivAt_iff_tendsto_slope.mp hder).mono_left
          (nhdsWithin_mono (s := Ioo z (τ ⟨m - d', by omega⟩)) z
            fun s hs ↦ hs.1.ne')).const_mul ((-1 : ℝ) ^ (m - 1 - d'))
      have hd_pos : 0 < (-1 : ℝ) ^ (m - 1 - d') * dz := lt_of_le_of_ne
        (ge_of_tendsto hslopeR (eventually_nhdsWithin_of_forall fun s hs ↦ by
          rw [slope_def_field, hz_eq, sub_zero, div_eq_mul_inv, ← mul_assoc]
          exact mul_nonneg (ih' s hs).le (inv_nonneg.mpr (sub_pos.mpr hs.1).le)))
        (mul_ne_zero (pow_ne_zero _ (by norm_num)) hd_ne).symm
      have hd_neg : (-1 : ℝ) ^ (m - 1 - (d' + 1)) * dz < 0 := by
        have hpow : (-1 : ℝ) ^ (m - 1 - d') = -((-1 : ℝ) ^ (m - 1 - (d' + 1))) := by
          conv_lhs => rw [show m - 1 - d' = m - 1 - (d' + 1) + 1 from by omega,
            pow_succ, mul_neg_one]
        rw [hpow, neg_mul] at hd_pos; exact neg_pos.mp hd_pos
      exact radialEigFun_sign_left_of_deriv haz (hτ_nonneg _)
        (by simpa [iL, hsucc] using hcont iL) (by simpa [iL, hsucc] using hno_zero iL)
        hz_eq hder.hasDerivWithinAt hd_neg
  intro i r hr
  have h1 := hstep_all (m - 1 - i.1) (by omega) r
  have hidx1 : (⟨m - 1 - (m - 1 - i.1), by omega⟩ : Fin (m + 1)) = i.castSucc :=
    Fin.ext (by simp only [Fin.val_castSucc]; omega)
  have hidx2 : (⟨m - (m - 1 - i.1), by omega⟩ : Fin (m + 1)) = i.succ :=
    Fin.ext (by simp only [Fin.val_succ]; omega)
  rw [hidx1, hidx2, show m - 1 - (m - 1 - i.1) = i.1 from by omega] at h1
  exact h1 hr

/-- Positivity of `radialEigFun ... q m` on the first nodal subinterval `(0, T_{1,m}(q))`
(or `(0, R)` when `m = 1`). -/
theorem radialRep_radialEigFun_pos_first {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R))
    {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < if hm2 : 2 ≤ m then nodalRadius hn hR hp hpn q m ⟨0, by omega⟩ else R) :
    0 < radialRep n R (by omega) (radialEigFun hn hR hp hpn q m) r := by
  have hsign := radialRep_radialEigFun_sign_on_subinterval hn hR hp hpn q hm (⟨0, hm⟩ : Fin m) r
  dsimp only [Fin.val_castSucc, Fin.val_succ, Nat.add_sub_cancel] at hsign
  rw [dite_eq_left (rfl : (0 : ℕ) = 0), pow_zero, one_mul,
    dite_eq_right (by norm_num : ¬(0 + 1 = 0))] at hsign
  by_cases hm2 : 2 ≤ m
  · rw [dite_eq_right (by omega : ¬(0 + 1 = m))] at hsign
    rw [dite_eq_left hm2] at hr1; exact hsign ⟨hr0, hr1⟩
  · rw [dite_eq_left (by omega : 0 + 1 = m)] at hsign
    rw [dite_eq_right hm2] at hr1; exact hsign ⟨hr0, hr1⟩

/-- **Sturm Radial Oscillation Theorem**:
1. `radialEigval q` is strictly increasing on `m ≥ 1` and tends to `+∞` as `m → ∞`;
2. Every eigenspace is 1-dimensional (simple);
3. For every `m ≥ 1`, `radialEigFun q m` has exactly `m - 1` simple interior zeros
   `0 < T_{1,m}(q) < ⋯ < T_{m-1,m}(q) < R`;
4. `radialEigFun q m` is strictly positive on `(0, T_{1,m}(q))` (or `(0, R)` when `m = 1`). -/
theorem prop_radial_oscillation {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) :
    (∀ {m₁ m₂ : ℕ}, 1 ≤ m₁ → m₁ < m₂ →
      radialEigval hn hR hp hpn q m₁ < radialEigval hn hR hp hpn q m₂) ∧
    Tendsto (radialEigval hn hR hp hpn q) atTop atTop ∧
    (∀ (m : ℕ) {u : RadialH10 n R},
      IsWeakRadialEigenSol hn hR hp hpn q (radialEigval hn hR hp hpn q m) u →
      ∃ c : ℝ, u = c • radialEigFun hn hR hp hpn q m) ∧
    (∀ {m : ℕ}, 1 ≤ m →
      {r ∈ Ioo 0 R | radialRep n R (by omega) (radialEigFun hn hR hp hpn q m) r = 0}.ncard =
        m - 1) ∧
    (∀ {m : ℕ}, 1 ≤ m → ∀ {r : ℝ}, 0 < r →
      r < (if hm2 : 2 ≤ m then nodalRadius hn hR hp hpn q m ⟨0, by omega⟩ else R) →
      0 < radialRep n R (by omega) (radialEigFun hn hR hp hpn q m) r) := by
  refine ⟨fun {m₁ m₂} hm₁ hlt ↦ ?_, ?_, fun m {u} hu ↦ ?_,
    fun {m} _ ↦ zeroCount_radialEigFun hn hR hp hpn q m,
    fun {m} hm {r} hr0 hr1 ↦ radialRep_radialEigFun_pos_first hn hR hp hpn q hm hr0 hr1⟩
  · rw [radialEigval_def, radialEigval_def]
    exact strictMono_radialEigvalSeq hn hR hp hpn q (by omega)
  · have hcomp : radialEigval hn hR hp hpn q = fun m ↦ radialEigvalSeq hn hR hp hpn q (m - 1) :=
      funext (radialEigval_def hn hR hp hpn q)
    rw [hcomp]
    exact (radialEigvalSeq_tendsto_atTop hn hR hp hpn q).comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun a ha ↦ by omega⟩)
  · exact radial_eigenvalue_simple (isWeakRadialEigenSol_radialEigFun hn hR hp hpn q m)
      (radialEigFun_ne_zero hn hR hp hpn q m) hu

/-- **Nodal-count uniqueness**: any nonzero weak radial eigenfunction `(lam, u)` with `m - 1`
interior zeros (`m ≥ 1`) has `lam = radialEigval q m` and `u = c • radialEigFun q m` for some
`c ≠ 0`. -/
theorem eq_radialEigval_and_smul_of_nodal_count {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) {q : Lp ℝ p (radialMeasure n R)}
    {m : ℕ} (_hm : 1 ≤ m) {lam : ℝ} {u : RadialH10 n R} (hu_ne : u ≠ 0)
    (heig : IsWeakRadialEigenSol hn hR hp hpn q lam u)
    (hcard : {r ∈ Ioo 0 R | radialRep n R (by omega) u r = 0}.ncard = m - 1) :
    lam = radialEigval hn hR hp hpn q m ∧
      ∃ c : ℝ, c ≠ 0 ∧ u = c • radialEigFun hn hR hp hpn q m := by
  obtain ⟨k, hk⟩ := mem_range_radialEigvalSeq_of_isWeakRadialEigenSol hn hR hp hpn hu_ne heig
  have heig_k := isWeakRadialEigenSol_radialEigvalEigvec hn hR hp hpn q k; rw [hk] at heig_k
  obtain ⟨d, hd⟩ :=
    radial_eigenvalue_simple heig_k (radialEigvalEigvec_ne_zero hn hR hp hpn q k) heig
  have hd_ne : d ≠ 0 := fun h0 ↦ hu_ne (by rw [hd, h0, zero_smul])
  have hk_eq : k = m - 1 := by
    rw [← zeroCount_radialEigvalEigvec hn hR hp hpn q k,
      ← interiorZeros_smul (by omega) hd_ne, ← hd, hcard]
  subst hk_eq
  have hlam : lam = radialEigval hn hR hp hpn q m := by rw [radialEigval_def, hk]
  rw [hlam] at heig
  obtain ⟨c, hc⟩ := radial_eigenvalue_simple (isWeakRadialEigenSol_radialEigFun hn hR hp hpn q m)
    (radialEigFun_ne_zero hn hR hp hpn q m) heig
  exact ⟨hlam, c, fun hc0 ↦ hu_ne (by simpa [hc0] using hc), hc⟩

/-- **Nodal-set uniqueness (`m ≥ 2`)**: if `u ≠ 0` is a weak radial eigenfunction whose interior
zeros in `(0, R)` match an admissible nodal vector `τ ∈ admissibleNodalSet R (m - 1)`, then
`lam = radialEigval q m`, `u = c • radialEigFun q m` (`c ≠ 0`), and `nodalVec q m = τ`. -/
theorem nodalVec_eq_of_isWeakRadialEigenSol {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) {q : Lp ℝ p (radialMeasure n R)}
    {m : ℕ} (hm : 2 ≤ m) {lam : ℝ} {u : RadialH10 n R} (hu_ne : u ≠ 0)
    (heig : IsWeakRadialEigenSol hn hR hp hpn q lam u)
    {τ : Fin (m - 1) → ℝ} (hτ : τ ∈ admissibleNodalSet R (m - 1))
    (hzeros : ∀ r ∈ Ioo 0 R, radialRep n R (by omega) u r = 0 ↔ ∃ j, r = τ j) :
    lam = radialEigval hn hR hp hpn q m ∧
      (∃ c : ℝ, c ≠ 0 ∧ u = c • radialEigFun hn hR hp hpn q m) ∧
      nodalVec hn hR hp hpn q m = τ := by
  obtain ⟨hτ_mono, hτ_mem⟩ := mem_admissibleNodalSet_iff.mp hτ
  have hZ_eq : {r ∈ Ioo 0 R | radialRep n R (by omega) u r = 0} = Set.range τ := by
    ext r; constructor
    · rintro ⟨hr, hz⟩; exact ((hzeros r hr).mp hz).imp fun _ h ↦ h.symm
    · rintro ⟨j, rfl⟩; exact ⟨hτ_mem j, (hzeros _ (hτ_mem j)).mpr ⟨j, rfl⟩⟩
  obtain ⟨hlam, c, hc_ne, hc⟩ := eq_radialEigval_and_smul_of_nodal_count hn hR hp hpn
    (m := m) (by omega) hu_ne heig
    (by rw [hZ_eq, Set.ncard_range_of_injective hτ_mono.injective, Nat.card_fin])
  refine ⟨hlam, ⟨c, hc_ne, hc⟩, ?_⟩
  let hfin := finite_interior_zeros_of_isWeakRadialEigenSol hn hR hp hpn
    (radialEigFun_ne_zero hn hR hp hpn q m) (isWeakRadialEigenSol_radialEigFun hn hR hp hpn q m)
  have hcard' : hfin.toFinset.card = m - 1 :=
    (Set.ncard_eq_toFinset_card _ hfin).symm.trans (zeroCount_radialEigFun hn hR hp hpn q m)
  have hτ_mem_fin : ∀ j : Fin (m - 1), τ j ∈ hfin.toFinset := fun j ↦
    hfin.mem_toFinset.mpr ⟨hτ_mem j, by
      have hz := (hzeros _ (hτ_mem j)).mpr ⟨j, rfl⟩
      rw [hc, radialRep_smul] at hz; exact (mul_eq_zero.mp hz).resolve_left hc_ne⟩
  rw [nodalVec_def hn hR hp hpn q (by omega)]
  exact (Finset.orderEmbOfFin_unique hcard' hτ_mem_fin hτ_mono).symm

/-! ### 4. Constant-Shift Translation Invariance -/

private lemma radialForm_add_const {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R))
    (a : ℝ) (u v : RadialH10 n R) :
    radialForm hn hR hp hpn (q + Lp.const p (radialMeasure n R) a) u v =
      radialForm hn hR hp hpn q u v +
        a * ⟪radialValL n R (by omega) u, radialValL n R (by omega) v⟫_ℝ := by
  let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
  rw [radialForm_apply, radialForm_apply, ← radialPotentialForm_apply hn hR hp hpn q,
    ← radialPotentialForm_apply hn hR hp hpn (q + Lp.const p (radialMeasure n R) a),
    ← radialPotentialFormOp_apply hn hR hp hpn q,
    ← radialPotentialFormOp_apply hn hR hp hpn (q + Lp.const p (radialMeasure n R) a),
    map_add, add_apply, add_apply, radialPotentialFormOp_apply, radialPotentialFormOp_apply,
    radialPotentialForm_apply, radialPotentialForm_apply, add_assoc]
  refine congrArg (_ + ·) (congrArg (_ + ·) ?_)
  rw [L2.inner_def, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const p (radialMeasure n R) a] with r ha
  rw [ha, Function.const_apply, RCLike.inner_apply, conj_trivial]; ring

/-- Translation invariance of weak radial eigenfunctions under constant potential shift
`q ↦ q + a`. -/
theorem isWeakRadialEigenSol_add_const {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R))
    (a lam : ℝ) (u : RadialH10 n R) :
    IsWeakRadialEigenSol hn hR hp hpn (q + Lp.const p (radialMeasure n R) a) (lam + a) u ↔
      IsWeakRadialEigenSol hn hR hp hpn q lam u := by
  rw [isWeakRadialEigenSol_iff, isWeakRadialEigenSol_iff]
  exact forall_congr' fun v ↦ by
    rw [radialForm_add_const, add_mul]; constructor <;> intro h <;> linarith

/-- Translation invariance of `radialEigval`: `λ_m(q + a) = λ_m(q) + a`. -/
theorem radialEigval_add_const {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (a : ℝ) (m : ℕ) :
    radialEigval hn hR hp hpn (q + Lp.const p (radialMeasure n R) a) m =
      radialEigval hn hR hp hpn q m + a := by
  let m₁ : ℕ := max 1 m
  have hm₁_sub : m₁ - 1 = m - 1 := by omega
  have heig := (isWeakRadialEigenSol_add_const hn hR hp hpn q a _ _).mpr
    (isWeakRadialEigenSol_radialEigFun hn hR hp hpn q m)
  obtain ⟨hlam, _⟩ := eq_radialEigval_and_smul_of_nodal_count hn hR hp hpn (le_max_left 1 m)
    (radialEigFun_ne_zero hn hR hp hpn q m) heig
    ((zeroCount_radialEigFun hn hR hp hpn q m).trans hm₁_sub.symm)
  have heq_m : radialEigval hn hR hp hpn (q + Lp.const p (radialMeasure n R) a) m =
      radialEigval hn hR hp hpn (q + Lp.const p (radialMeasure n R) a) m₁ := by
    rw [radialEigval_def, radialEigval_def, hm₁_sub]
  exact heq_m.trans hlam.symm

/-- Translation invariance of `radialEigFun`: `E_m(·; q + a) = E_m(·; q)`. -/
theorem radialEigFun_add_const {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (a : ℝ) (m : ℕ) :
    radialEigFun hn hR hp hpn (q + Lp.const p (radialMeasure n R) a) m =
      radialEigFun hn hR hp hpn q m := by
  let q' := q + Lp.const p (radialMeasure n R) a
  have heig : IsWeakRadialEigenSol hn hR hp hpn q' (radialEigval hn hR hp hpn q' m)
      (radialEigFun hn hR hp hpn q m) := by
    rw [radialEigval_add_const]
    exact (isWeakRadialEigenSol_add_const hn hR hp hpn q a _ _).mpr
      (isWeakRadialEigenSol_radialEigFun hn hR hp hpn q m)
  obtain ⟨c, hc⟩ := radial_eigenvalue_simple (isWeakRadialEigenSol_radialEigFun hn hR hp hpn q' m)
    (radialEigFun_ne_zero hn hR hp hpn q' m) heig
  have hnorm : |c| = 1 := by
    have h1 := norm_radialValL_radialEigFun hn hR hp hpn q m
    rwa [hc, map_smul, norm_smul, Real.norm_eq_abs,
      norm_radialValL_radialEigFun hn hR hp hpn q' m, mul_one] at h1
  have hs1 := radialEigDerivRep_R_radialEigFun_sign hn hR hp hpn q m
  have hs2 := radialEigDerivRep_R_radialEigFun_sign hn hR hp hpn q' m
  rw [hc, radialEigDerivRep_smul_of_eigen hn hR hp hpn
    (isWeakRadialEigenSol_radialEigFun hn hR hp hpn q' m) c ⟨hR, le_rfl⟩,
    ← mul_assoc, mul_comm ((-1 : ℝ) ^ m) c, mul_assoc] at hs1
  rw [hc, show c = 1 by rwa [abs_of_pos (pos_of_mul_pos_left hs1 hs2.le)] at hnorm, one_smul]

/-- Translation invariance of `nodalVec`: `T_m(q + a) = T_m(q)`. -/
theorem nodalVec_add_const {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (a : ℝ) (m : ℕ) :
    nodalVec hn hR hp hpn (q + Lp.const p (radialMeasure n R) a) m =
      nodalVec hn hR hp hpn q m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext j; exact Fin.elim0 j
  · let q' := q + Lp.const p (radialMeasure n R) a
    let hfin := finite_interior_zeros_of_isWeakRadialEigenSol hn hR hp hpn
      (radialEigFun_ne_zero hn hR hp hpn q' m)
      (isWeakRadialEigenSol_radialEigFun hn hR hp hpn q' m)
    have hcard : hfin.toFinset.card = m - 1 :=
      (Set.ncard_eq_toFinset_card _ hfin).symm.trans (zeroCount_radialEigFun hn hR hp hpn q' m)
    have hmem : ∀ j : Fin (m - 1), nodalVec hn hR hp hpn q m j ∈ hfin.toFinset := fun j ↦
      hfin.mem_toFinset.mpr ⟨nodalRadius_mem_Ioo hn hR hp hpn q m j, by
        change radialRep n R (by omega) (radialEigFun hn hR hp hpn q' m)
          (nodalRadius hn hR hp hpn q m j) = 0
        rw [radialEigFun_add_const]
        exact (radialRep_radialEigFun_eq_zero_iff hn hR hp hpn q hm
          (nodalRadius_mem_Ioo hn hR hp hpn q m j)).mpr ⟨j, rfl⟩⟩
    rw [nodalVec_def hn hR hp hpn q' hm]
    exact (Finset.orderEmbOfFin_unique hcard hmem (strictMono_nodalVec hn hR hp hpn q m)).symm

/-- Translation invariance of `nodalRadius`: `T_{j,m}(q + a) = T_{j,m}(q)`. -/
theorem nodalRadius_add_const {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (a : ℝ) (m : ℕ)
    (j : Fin (m - 1)) :
    nodalRadius hn hR hp hpn (q + Lp.const p (radialMeasure n R) a) m j =
      nodalRadius hn hR hp hpn q m j := by
  rw [nodalRadius_apply, nodalRadius_apply, nodalVec_add_const]

end Papers.arxiv_2609_16481

end
