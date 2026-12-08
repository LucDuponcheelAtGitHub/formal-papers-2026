module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fernández-Duque, "Dynamic Topological
   Completeness for $\mathbb R^2$", arXiv:2611.12499, https://arxiv.org/abs/2611.12499v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2611_12499.Bisimulation
public import Papers.arxiv_2611_12499.DynamicKripke
public import Papers.arxiv_2611_12499.LimitConstruction
import Papers.arxiv_2611_12499.TreeCommutativity
public import Mathlib.Topology.TietzeExtension
import Papers.arxiv_2611_12499.Prerequisites.Logic.Modal.DynamicTopologicalCompleteness

/-!
# Main Completeness Results for $\mathbf{DTL}$ on $\mathbb{R}^2$

Formalization of the main theorem and corollary of David Fernández-Duque, *Dynamic Topological
Completeness for $\mathbb R^2$* (`arXiv:2611.12499`, `DTLR2.tex` lines 88–98, 1088–1187):

- **$\mathrm{DTL}_1$ Kripke Completeness
  (`dtl1_topSatisfiable_iff_locallyFiniteKripkeSatisfiable`)**:
  Every topologically satisfiable $\mathrm{DTL}_1$ formula is satisfiable in a locally finite
  dynamic preorder Kripke model (`DTLR2.tex` Theorem `\ref{aleks}`), proved unconditionally
  under standard Lean axioms via `PaperLib.Logic.Modal.DynamicTopologicalCompleteness`.
- **Main Theorem (`dtl_locallyFinite_satisfiable_plane`,
  `dtl_locallyFinite_kripke_complete_plane`)**:
  Every world `w₀` in a locally finite dynamic preorder Kripke model `(W, R, g, V)` is realized
  by a single continuous dynamical system `(Plane, f, V_plane, x₀)` preserving satisfaction of
  *all* `DTLFormula`s simultaneously; hence every locally-finite-Kripke-satisfiable `DTL` formula
  is satisfiable on `Plane` (`EuclideanSpace ℝ (Fin 2)`).
- **Corollary (`dtlO_topValidOn_plane_iff_provable`, `dtl1_topSatisfiableOn_plane_iff`,
  `dtl1_topValidOn_plane_iff`)**:
  $\mathrm{DTL}_0$ completeness for `Plane` (`DtlOProvable`) and unconditional completeness of
  $\mathrm{DTL}_1$ (and every fragment complete for locally finite dynamic Kripke frames) for
  `Plane`, all proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2611_12499

section BaseDynamicSequence

private noncomputable def baseBall (n : ℕ) : OpenBall :=
  ⟨mkPlane (3 * (n : ℝ)) 0, 1, zero_lt_one⟩

private noncomputable def baseSeg (n : ℕ) : AxisSegment :=
  ⟨true, 0, 3 * ((n : ℝ) + 1) - 1 / 2, 3 * ((n : ℝ) + 1), by linarith⟩

/-- Counterexample for `DTLR2.tex:1115`: the closed segment `[3(n+1) - 1, 3(n+1)] × {0}` has
endpoint `(3(n+1) - 1, 0)` on the boundary of `B_1((3(n+1), 0))`, not inside the open ball. -/
theorem baseSeg_source_endpoint_not_mem_baseBall (n : ℕ) :
    let b_src : AxisSegment :=
      ⟨true, 0, 3 * ((n : ℝ) + 1) - 1, 3 * ((n : ℝ) + 1), by linarith⟩
    let B_next : OpenBall := ⟨mkPlane (3 * ((n + 1 : ℕ) : ℝ)) 0, 1, zero_lt_one⟩
    mkPlane (3 * ((n : ℝ) + 1) - 1) 0 ∈ b_src.toSet ∧
      mkPlane (3 * ((n : ℝ) + 1) - 1) 0 ∉ B_next.toSet := by
  intro b_src B_next
  refine ⟨?_, ?_⟩
  · rw [b_src.mem_toSet_of_horiz rfl]
    simp only [mkPlane_zero, mkPlane_one]
    exact ⟨rfl, by linarith, by linarith⟩
  · rw [OpenBall.mem_toSet, dist_eq_norm]
    have hnorm : ‖mkPlane (3 * ((n : ℝ) + 1) - 1) 0 - B_next.center‖ = 1 := by
      have h0 : (mkPlane (3 * ((n : ℝ) + 1) - 1) 0 - B_next.center) 0 = -1 := by
        simp only [B_next, PiLp.sub_apply, mkPlane_zero, Nat.cast_succ]
        ring
      have h1 : (mkPlane (3 * ((n : ℝ) + 1) - 1) 0 - B_next.center) 1 = 0 := by
        simp only [B_next, PiLp.sub_apply, mkPlane_one, sub_self]
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, h0, h1]
      simp
    simp only [B_next]
    linarith

private lemma baseSeg_subset_baseBall (n : ℕ) :
    (baseSeg n).toSet ⊆ (baseBall (n + 1)).toSet := by
  intro y hy
  rw [(baseSeg n).mem_toSet_of_horiz rfl] at hy
  rw [OpenBall.mem_toSet, dist_eq_norm, baseBall]
  have hnorm : ‖y - mkPlane (3 * ((n + 1 : ℕ) : ℝ)) 0‖ =
      |y 0 - 3 * ((n : ℝ) + 1)| := by
    have h1 : y 1 = 0 := hy.1
    have h0 : (y - mkPlane (3 * ((n + 1 : ℕ) : ℝ)) 0) 0 = y 0 - 3 * ((n : ℝ) + 1) := by
      simp only [PiLp.sub_apply, mkPlane_zero, Nat.cast_succ]
    have h2 : (y - mkPlane (3 * ((n + 1 : ℕ) : ℝ)) 0) 1 = 0 := by
      simp only [PiLp.sub_apply, mkPlane_one, h1, sub_self]
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, h0, h2]
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  rw [hnorm, abs_lt]
  have hlo : 3 * ((n : ℝ) + 1) - 1 / 2 ≤ y 0 := hy.2.1
  have hhi : y 0 ≤ 3 * ((n : ℝ) + 1) := hy.2.2
  constructor <;> linarith

private lemma baseBall_root_disjoint {m n : ℕ} (hmn : m ≠ n) :
    Disjoint (closure (baseBall m).toSet) (closure (baseBall n).toSet) := by
  rw [Set.disjoint_left]
  intro x hxm hxn
  rw [OpenBall.closure_toSet, Metric.mem_closedBall, dist_eq_norm] at hxm hxn
  have hdiff : |(3 * (m : ℝ)) - 3 * (n : ℝ)| ≥ 3 := by
    rcases Nat.lt_or_gt_of_ne hmn with h | h
    · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]; linarith
    · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith
  have h0_m : |x 0 - 3 * (m : ℝ)| ≤ 1 := by
    have hsq : (x 0 - 3 * (m : ℝ)) ^ 2 ≤ 1 ^ 2 := by
      have hn := norm_sq_plane (x - (baseBall m).center)
      have h0 : (x - (baseBall m).center) 0 = x 0 - 3 * (m : ℝ) := by
        simp [baseBall, PiLp.sub_apply]
      have h1 : 0 ≤ ((x - (baseBall m).center) 1) ^ 2 := sq_nonneg _
      have hxm' : ‖x - (baseBall m).center‖ ≤ 1 := hxm
      have hnm : ‖x - (baseBall m).center‖ ^ 2 ≤ 1 ^ 2 := by
        nlinarith [norm_nonneg (x - (baseBall m).center)]
      have hle : (x 0 - 3 * (m : ℝ)) ^ 2 ≤ ‖x - (baseBall m).center‖ ^ 2 := by
        rw [hn, h0]; linarith
      exact hle.trans hnm
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq zero_le_one)
  have h0_n : |x 0 - 3 * (n : ℝ)| ≤ 1 := by
    have hsq : (x 0 - 3 * (n : ℝ)) ^ 2 ≤ 1 ^ 2 := by
      have hn := norm_sq_plane (x - (baseBall n).center)
      have h0 : (x - (baseBall n).center) 0 = x 0 - 3 * (n : ℝ) := by
        simp [baseBall, PiLp.sub_apply]
      have h1 : 0 ≤ ((x - (baseBall n).center) 1) ^ 2 := sq_nonneg _
      have hxn' : ‖x - (baseBall n).center‖ ≤ 1 := hxn
      have hnm : ‖x - (baseBall n).center‖ ^ 2 ≤ 1 ^ 2 := by
        nlinarith [norm_nonneg (x - (baseBall n).center)]
      have hle : (x 0 - 3 * (n : ℝ)) ^ 2 ≤ ‖x - (baseBall n).center‖ ^ 2 := by
        rw [hn, h0]; linarith
      exact hle.trans hnm
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq zero_le_one)
  have htri := abs_sub_le (3 * (m : ℝ)) (x 0) (3 * (n : ℝ))
  rw [abs_sub_comm (3 * (m : ℝ)) (x 0)] at htri
  linarith

private lemma continuous_mkPlane {X : Type*} [TopologicalSpace X] {u v : X → ℝ}
    (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x ↦ mkPlane (u x) (v x)) := by
  change Continuous (fun x ↦ WithLp.toLp 2 ![u x, v x])
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · simpa using hu
  · simpa using hv

private noncomputable def baseTheta (n : ℕ) : OpenBallTree where
  balls := {baseBall n}
  root := baseBall n
  root_mem := rfl
  subset_root _ hB := by rw [Set.mem_singleton_iff] at hB; rw [hB]
  disjoint_frontier B₁ h₁ B₂ h₂ := by
    rw [Set.mem_singleton_iff] at h₁ h₂; subst h₁ h₂
    intro _; rfl
  finite_diam_ge _ _ := (Set.finite_singleton _).subset (Set.sep_subset _ _)

private noncomputable def basePhi (n : ℕ) : SegmentTree where
  branches := {baseSeg n}
  root := baseSeg n
  root_mem := rfl
  seg1 b hb hne := absurd (Set.mem_singleton_iff.mp hb) hne
  seg2 b₀ hb₀ b₁ hb₁ hne := by
    rw [Set.mem_singleton_iff] at hb₀ hb₁
    exact absurd (hb₀.trans hb₁.symm) hne
  seg3 b hb hne := absurd (Set.mem_singleton_iff.mp hb) hne
  seg4 := by
    rintro ⟨seq, hmem, hatt⟩
    have h0 := Set.mem_singleton_iff.mp (hmem 0)
    have h1 := Set.mem_singleton_iff.mp (hmem 1)
    exact (hatt 0).1 (h0.trans h1.symm)

private noncomputable def baseF (x : Plane) : Plane :=
  let _ := Classical.propDecidable
  if h : ∃ n, x ∈ closure (baseBall n).toSet then
    mkPlane (3 * ((h.choose : ℝ) + 1) - (1 / 2) * dist x (baseBall h.choose).center) 0
  else x

private lemma baseF_eq_of_mem {n : ℕ} {x : Plane} (hx : x ∈ closure (baseBall n).toSet) :
    baseF x = mkPlane (3 * ((n : ℝ) + 1) - (1 / 2) * dist x (baseBall n).center) 0 := by
  classical
  have hex : ∃ k, x ∈ closure (baseBall k).toSet := ⟨n, hx⟩
  dsimp only [baseF]; rw [dite_eq_left hex]
  have hk_eq : hex.choose = n := by
    by_contra hne
    exact Set.disjoint_left.mp (baseBall_root_disjoint hne) hex.choose_spec hx
  rw [hk_eq]

private noncomputable def baseDynamicSequence {W : Type*} {R : W → W → Prop} [IsPreorder W R]
    (g : W → W) (w₀ : W) : DynamicSequence W R g :=
  let Theta : ℕ → OpenBallTree := baseTheta
  let Phi : ℕ → SegmentTree := basePhi
  let f_ : ℕ → OpenBall → AxisSegment := fun n _ ↦ baseSeg n
  let iota : ℕ → AxisSegment → OpenBall := fun n _ ↦ baseBall (n + 1)
  let omega : OpenBall → W := fun B ↦ g^[Nat.floor (B.center 0 / 3)] w₀
  have hω_eq : ∀ n, omega (baseBall n) = g^[n] w₀ := fun n ↦ by
    dsimp only [omega, baseBall]
    rw [mkPlane_zero, mul_div_cancel_left₀ _ (by norm_num : (3 : ℝ) ≠ 0), Nat.floor_natCast]
  have hlf : LocallyFinite (fun n : ℕ ↦ closure (Theta n).root.toSet) := by
    intro x
    refine ⟨Metric.ball x 1, Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one), ?_⟩
    have hsub : {n : ℕ | (closure (Theta n).root.toSet ∩ Metric.ball x 1).Nonempty} ⊆
        {n : ℕ | |(x 0) - 3 * (n : ℝ)| < 2} := by
      rintro n ⟨y, hy_cl, hy_ball⟩
      change y ∈ closure (baseBall n).toSet at hy_cl
      rw [OpenBall.closure_toSet, Metric.mem_closedBall] at hy_cl
      rw [Metric.mem_ball] at hy_ball
      have hy0 : |y 0 - 3 * (n : ℝ)| ≤ 1 := by
        have hsq : (y 0 - 3 * (n : ℝ)) ^ 2 ≤ 1 ^ 2 := by
          have hn := norm_sq_plane (y - (baseBall n).center)
          have h0 : (y - (baseBall n).center) 0 = y 0 - 3 * (n : ℝ) := by
            simp [baseBall, PiLp.sub_apply]
          have h1 : 0 ≤ ((y - (baseBall n).center) 1) ^ 2 := sq_nonneg _
          have hyn : ‖y - (baseBall n).center‖ ≤ 1 := by
            rw [← dist_eq_norm]; exact hy_cl
          have hnm : ‖y - (baseBall n).center‖ ^ 2 ≤ 1 ^ 2 := by
            nlinarith [norm_nonneg (y - (baseBall n).center)]
          have hle : (y 0 - 3 * (n : ℝ)) ^ 2 ≤ ‖y - (baseBall n).center‖ ^ 2 := by
            rw [hn, h0]; linarith
          exact hle.trans hnm
        exact abs_le.mpr (abs_le_of_sq_le_sq' hsq zero_le_one)
      have hxy0 : |x 0 - y 0| < 1 := by
        have hsq : (x 0 - y 0) ^ 2 < 1 ^ 2 := by
          have hn := norm_sq_plane (x - y)
          have h0 : (x - y) 0 = x 0 - y 0 := rfl
          have h1 : 0 ≤ ((x - y) 1) ^ 2 := sq_nonneg _
          have hxy : ‖x - y‖ < 1 := by
            rw [← dist_eq_norm, dist_comm]; exact hy_ball
          have hnm : ‖x - y‖ ^ 2 < 1 ^ 2 := by
            nlinarith [norm_nonneg (x - y)]
          have hle : (x 0 - y 0) ^ 2 ≤ ‖x - y‖ ^ 2 := by
            rw [hn, h0]; linarith
          exact hle.trans_lt hnm
        exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hsq zero_le_one)
      have htri := abs_sub_le (x 0) (y 0) (3 * (n : ℝ))
      change |x 0 - 3 * (n : ℝ)| < 2
      linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (|x 0| + 2)
    refine (Set.finite_lt_nat N).subset fun n hn ↦ ?_
    have hn' := hsub hn
    change |(x 0) - 3 * (n : ℝ)| < 2 at hn'
    have h3 : (3 * (n : ℝ)) < |x 0| + 2 := by
      have := le_abs_self (3 * (n : ℝ) - x 0)
      rw [abs_sub_comm] at hn'
      linarith [le_abs_self (x 0), neg_le_abs (x 0)]
    have hlt : (n : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast hlt
  have hf_cont : ContinuousOn baseF (⋃ n, closure (Theta n).root.toSet) := by
    refine continuousOn_of_locallyFinite_disjoint _ (fun _ ↦ isClosed_closure)
      (fun _ _ hmn ↦ baseBall_root_disjoint hmn) hlf baseF fun n ↦ ?_
    have heq : Set.EqOn baseF
        (fun x ↦ mkPlane (3 * ((n : ℝ) + 1) - (1 / 2) * dist x (baseBall n).center) 0)
        (closure (Theta n).root.toSet) := fun x hx ↦ baseF_eq_of_mem hx
    refine ContinuousOn.congr ?_ heq
    exact (continuous_mkPlane (continuous_const.sub
      (continuous_const.mul (continuous_id.dist continuous_const))) continuous_const).continuousOn
  { Theta := Theta
    Phi := Phi
    f := baseF
    f_ := f_
    iota := iota
    omega := omega
    root_radius_one := fun _ ↦ rfl
    root_disjoint := fun _ _ hmn ↦ baseBall_root_disjoint hmn
    f_cont := hf_cont
    tree_map := fun n ↦
      { cont := hf_cont.mono (subset_closure.trans
          (Set.subset_iUnion (fun k ↦ closure (Theta k).root.toSet) n))
        bijOn := ⟨fun _ _ ↦ Set.mem_singleton (baseSeg n),
          fun B₁ h1 B₂ h2 _ ↦ by
            simp only [Theta, baseTheta, Set.mem_singleton_iff] at h1 h2
            exact h1.trans h2.symm,
          fun b hb ↦ ⟨baseBall n, rfl, by
            simp only [Phi, basePhi, Set.mem_singleton_iff] at hb; exact hb.symm⟩⟩
        order_iso := fun B₁ h1 B₂ h2 ↦ by
          simp only [Theta, baseTheta, Set.mem_singleton_iff] at h1 h2
          subst h1 h2
          exact ⟨fun _ ↦ Relation.ReflTransGen.refl, fun _ ↦ Set.Subset.rfl⟩
        maps_dom := fun x hx ↦ by
          have hx_root : x ∈ (baseBall n).toSet := hx.1
          rw [baseF_eq_of_mem (subset_closure hx_root)]
          refine SegmentTree.mem_im_iff.mpr ⟨baseSeg n, rfl, ?_⟩
          rw [(baseSeg n).mem_toSet_of_horiz rfl]
          rw [OpenBall.mem_toSet] at hx_root
          have hx_d : dist x (baseBall n).center < 1 := hx_root
          have hd_nn : 0 ≤ dist x (baseBall n).center := dist_nonneg
          simp only [mkPlane_zero, mkPlane_one, baseSeg]
          exact ⟨trivial, by linarith, by linarith⟩
        commutes_dom := fun x hx ↦ by
          have hyim : baseF x ∈ (Phi n).im := by
            have hx_r : x ∈ (baseBall n).toSet := hx.1
            rw [baseF_eq_of_mem (subset_closure hx_r)]
            refine SegmentTree.mem_im_iff.mpr ⟨baseSeg n, rfl, ?_⟩
            rw [(baseSeg n).mem_toSet_of_horiz rfl]
            rw [OpenBall.mem_toSet] at hx_r
            have hx_d : dist x (baseBall n).center < 1 := hx_r
            have hd_nn : 0 ≤ dist x (baseBall n).center := dist_nonneg
            simp only [mkPlane_zero, mkPlane_one, baseSeg]
            exact ⟨trivial, by linarith, by linarith⟩
          have hmem := (Phi n).branchAt_mem hyim
          simp only [Phi, basePhi, Set.mem_singleton_iff] at hmem
          exact hmem }
    embedded := fun n ↦
      { im_subset := fun y hy ↦ by
          rw [SegmentTree.mem_im_iff] at hy
          obtain ⟨b, hb, hyb⟩ := hy
          simp only [Phi, basePhi, Set.mem_singleton_iff] at hb
          subst hb
          exact (Theta (n + 1)).mem_dom_of_finite (Set.finite_singleton _)
            (baseSeg_subset_baseBall n hyb)
        commutes := fun y hy ↦ by
          have him : (Phi n).im ⊆ (Theta (n + 1)).dom := fun z hz ↦ by
            rw [SegmentTree.mem_im_iff] at hz
            obtain ⟨b, hb, hzb⟩ := hz
            simp only [Phi, basePhi, Set.mem_singleton_iff] at hb
            subst hb
            exact (Theta (n + 1)).mem_dom_of_finite (Set.finite_singleton _)
              (baseSeg_subset_baseBall n hzb)
          have hmin := ((Theta (n + 1)).minBall_mem_ancestors (him hy)).1
          simp only [Theta, baseTheta, Set.mem_singleton_iff] at hmin
          exact hmin
        lift_superset := fun b hb B hB hss ↦ by
          simp only [Phi, basePhi, Set.mem_singleton_iff] at hb
          simp only [Theta, baseTheta, Set.mem_singleton_iff] at hB
          subst hb hB
          exact absurd hss (by simp [iota]) }
    injOn_iota := fun n b₁ hb1 b₂ hb2 _ ↦ by
      simp only [Phi, basePhi, Set.mem_singleton_iff] at hb1 hb2
      exact hb1.trans hb2.symm
    omega_cont := fun n B₁ h1 B₂ h2 _ ↦ by
      simp only [Theta, baseTheta, Set.mem_singleton_iff] at h1 h2
      subst h1 h2; exact Std.Refl.refl _
    comm_omega := fun n B hB ↦ by
      simp only [Theta, baseTheta, Set.mem_singleton_iff] at hB
      subst hB
      simp only [f_, iota, hω_eq n, hω_eq (n + 1), Function.iterate_succ_apply'] }

private lemma baseDynamicSequence_isFinite {W : Type*} {R : W → W → Prop} [IsPreorder W R]
    (g : W → W) (w₀ : W) : (baseDynamicSequence (R := R) g w₀).IsFinite := fun n ↦ by
  simp only [baseDynamicSequence, baseTheta]
  exact Set.finite_singleton (baseBall n)

private lemma baseDynamicSequence_omega_root {W : Type*} {R : W → W → Prop} [IsPreorder W R]
    (g : W → W) (w₀ : W) :
    (baseDynamicSequence (R := R) g w₀).omega ((baseDynamicSequence (R := R) g w₀).Theta 0).root =
      w₀ := by
  simp [baseDynamicSequence, baseTheta, baseBall]

end BaseDynamicSequence

section MainCompleteness

/-- **Full-Theory Dynamic Realizability on $\mathbb{R}^2$ (`DTLR2.tex` Theorem at lines
1089–1181)**: every world `w₀` in a locally finite dynamic preorder Kripke model `(W, R, g, V)`
is bisimilar to a single continuous dynamical system `(Plane, f, V_plane, x₀)` satisfying the
*exact same* `DTLFormula`s for all `φ : DTLFormula P` simultaneously. -/
theorem dtl_locallyFinite_satisfiable_plane {P : Type*} {W : Type*}
    (R : W → W → Prop) [IsPreorder W R] (g : W → W) (hg : ∀ u v, R u v → R (g u) (g v))
    (hlf : DTLFormula.IsLocallyFinite R) (V : P → Set W) (w₀ : W) :
    ∃ (f : C(Plane, Plane)) (V_plane : P → Set Plane) (x₀ : Plane),
      ∀ φ : DTLFormula P,
        φ.TopSatisfies f V_plane x₀ ↔ φ.KripkeSatisfies R g V w₀ := by
  classical
  obtain ⟨W', R', _, g', V', lim', w₀', hg', hlf', hlim', hstrat⟩ :=
    stratification_theorem R g hg hlf V w₀
  let Ω₀ : DynamicSequence W' R' g' := baseDynamicSequence g' w₀'
  have hfin₀ : Ω₀.IsFinite := baseDynamicSequence_isFinite g' w₀'
  have hstep : ∀ (m : ℕ) (Ω : DynamicSequence W' R' g') (hfin : Ω.IsFinite),
      {Ω' : DynamicSequence W' R' g' //
        Ω'.IsFinite ∧
        (∀ n, IsStrongEpsDense R' (Ω.Theta n) (Ω'.Theta n) Ω'.omega ((1 / 2 : ℝ) ^ (m + 1))) ∧
        (∀ n, ∀ B ∈ (Ω.Theta n).balls, Ω'.omega B = Ω.omega B) ∧
        (∀ n, IsEpsExtension (Ω.Theta n) (Ω.Theta (n + 1)) (Ω.Phi n) Ω.f (Ω.f_ n) (Ω.iota n)
          (Ω'.Theta n) (Ω'.Theta (n + 1)) (Ω'.Phi n) Ω'.f (Ω'.f_ n) (Ω'.iota n)
          ((1 / 2 : ℝ) ^ (m + 1)))} := fun m Ω hfin ↦
    let h_ex := exists_epsDense_dynamicSequence hg' hlf' Ω hfin
      (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1))
    ⟨h_ex.choose, h_ex.choose_spec⟩
  let seq : ℕ → {Ω : DynamicSequence W' R' g' // Ω.IsFinite} :=
    Nat.rec ⟨Ω₀, hfin₀⟩ fun m p ↦ ⟨(hstep m p.1 p.2).1, (hstep m p.1 p.2).2.1⟩
  let Ω_seq (m : ℕ) : DynamicSequence W' R' g' := (seq m).1
  have hfin_seq : ∀ m, (Ω_seq m).IsFinite := fun m ↦ (seq m).2
  have hdense_seq : ∀ m n, IsStrongEpsDense R' ((Ω_seq m).Theta n) ((Ω_seq (m + 1)).Theta n)
      (Ω_seq (m + 1)).omega ((1 / 2 : ℝ) ^ (m + 1)) := fun m n ↦
    (hstep m (seq m).1 (seq m).2).2.2.1 n
  have hω_seq : ∀ m n, ∀ B ∈ ((Ω_seq m).Theta n).balls,
      (Ω_seq (m + 1)).omega B = (Ω_seq m).omega B := fun m n B hB ↦
    (hstep m (seq m).1 (seq m).2).2.2.2.1 n B hB
  have hext_seq : ∀ m n, IsEpsExtension ((Ω_seq m).Theta n) ((Ω_seq m).Theta (n + 1))
      ((Ω_seq m).Phi n) (Ω_seq m).f ((Ω_seq m).f_ n) ((Ω_seq m).iota n)
      ((Ω_seq (m + 1)).Theta n) ((Ω_seq (m + 1)).Theta (n + 1))
      ((Ω_seq (m + 1)).Phi n) (Ω_seq (m + 1)).f ((Ω_seq (m + 1)).f_ n)
      ((Ω_seq (m + 1)).iota n) ((1 / 2 : ℝ) ^ (m + 1)) := fun m n ↦
    (hstep m (seq m).1 (seq m).2).2.2.2.2 n
  obtain ⟨Ω_lim, hlim_balls, hlim_root, hstrong_dense, hlim_ω, _, _, _⟩ :=
    dynamicSequence_limit Ω_seq hfin_seq hdense_seq hω_seq hext_seq
  have hroot_eq : ∀ n, (Ω_lim.Theta n).root = (Ω₀.Theta n).root := hlim_root
  have hdense_eq : ∀ n, IsStrongDenseSeq R' (fun m ↦ (Ω_seq m).Theta n) Ω_lim.omega :=
    hstrong_dense
  have h_tree_eq : ∀ n, (hdense_eq n).union = Ω_lim.Theta n := by
    intro n
    have hb : (hdense_eq n).union.balls = (Ω_lim.Theta n).balls := (hlim_balls n).symm
    have hr : (hdense_eq n).union.root = (Ω_lim.Theta n).root := (hlim_root n).symm
    cases hU : (hdense_eq n).union; cases hO : Ω_lim.Theta n
    simp only [hU, hO] at hb hr
    simp [hb, hr]
  have h_open_dot : ∀ n,
      @Continuous (Ω_lim.Theta n).root.toSet W' _ (KripkeFrame.alexandrovTopology R')
        (dotOmega lim' (Ω_lim.Theta n) Ω_lim.omega) ∧
      @IsOpenMap (Ω_lim.Theta n).root.toSet W' _ (KripkeFrame.alexandrovTopology R')
        (dotOmega lim' (Ω_lim.Theta n) Ω_lim.omega) := fun n ↦ by
    have hdot := dotOmega_isOpenMap hlim'.1 (hdense_eq n)
    rwa [h_tree_eq n] at hdot
  -- Tietze extension of `Ω_lim.f` from `⋃ n, closure (Ω_lim.Theta n).root.toSet` to `Plane`
  let Z_cl : Set Plane := ⋃ n : ℕ, closure (Ω_lim.Theta n).root.toSet
  have hZ_cl_closed : IsClosed Z_cl :=
    (locallyFinite_root_closures Ω_lim).isClosed_iUnion fun _ ↦ isClosed_closure
  have hZ_cl_emb : Topology.IsClosedEmbedding (Subtype.val : Z_cl → Plane) :=
    hZ_cl_closed.isClosedEmbedding_subtypeVal
  have hf_cont_Zcl : Continuous (fun z : Z_cl ↦ Ω_lim.f z.1) :=
    continuousOn_iff_continuous_domRestrict.mp Ω_lim.f_cont
  let f0 : C(Z_cl, ℝ) := ⟨fun z ↦ Ω_lim.f z.1 0,
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp hf_cont_Zcl⟩
  let f1 : C(Z_cl, ℝ) := ⟨fun z ↦ Ω_lim.f z.1 1,
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp hf_cont_Zcl⟩
  obtain ⟨g0, hg0⟩ := f0.exists_extension' hZ_cl_emb
  obtain ⟨g1, hg1⟩ := f1.exists_extension' hZ_cl_emb
  let f_ext : C(Plane, Plane) :=
    ⟨fun x ↦ mkPlane (g0 x) (g1 x), continuous_mkPlane g0.continuous g1.continuous⟩
  have hf_ext_eq : ∀ x ∈ Z_cl, f_ext x = Ω_lim.f x := fun x hx ↦ by
    have h0 : g0 x = Ω_lim.f x 0 := congrFun hg0 ⟨x, hx⟩
    have h1 : g1 x = Ω_lim.f x 1 := congrFun hg1 ⟨x, hx⟩
    exact (plane_eq_mkPlane (Ω_lim.f x)).symm ▸ congrArg₂ mkPlane h0 h1
  -- Open domain `Z_open = ⋃ n, (Ω_lim.Theta n).root.toSet` and bisimulation map `γ : Z_open → W'`
  let Z_open : Set Plane := ⋃ n : ℕ, (Ω_lim.Theta n).root.toSet
  have hZ_open_isOpen : IsOpen Z_open := isOpen_iUnion fun n ↦ (Ω_lim.Theta n).root.isOpen_toSet
  have hcomm_dot : ∀ n, ∀ (x : Plane) (hx : x ∈ (Ω_lim.Theta n).root.toSet),
      ∃ hfx : Ω_lim.f x ∈ (Ω_lim.Theta (n + 1)).root.toSet,
        g' (dotOmega lim' (Ω_lim.Theta n) Ω_lim.omega ⟨x, hx⟩) =
          dotOmega lim' (Ω_lim.Theta (n + 1)) Ω_lim.omega ⟨Ω_lim.f x, hfx⟩ := fun n x hx ↦
    commutes hlim'.2 Ω_lim.omega (Ω_lim.tree_map n) (Ω_lim.embedded n) (Ω_lim.injOn_iota n)
      (Ω_lim.omega_cont n) (Ω_lim.comm_omega n) hx
  have hZ_open_maps : Set.MapsTo f_ext Z_open Z_open := by
    intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    have hf_eq : f_ext x = Ω_lim.f x :=
      hf_ext_eq x (Set.mem_iUnion.mpr ⟨n, subset_closure hn⟩)
    rw [hf_eq]
    exact Set.mem_iUnion.mpr ⟨n + 1, (hcomm_dot n x hn).1⟩
  let γ : Z_open → W' := fun z ↦
    let h := Set.mem_iUnion.mp z.2
    dotOmega lim' (Ω_lim.Theta h.choose) Ω_lim.omega ⟨z.1, h.choose_spec⟩
  have hγ_eq : ∀ (n : ℕ) (x : Plane) (hx : x ∈ (Ω_lim.Theta n).root.toSet) (hz : x ∈ Z_open),
      γ ⟨x, hz⟩ = dotOmega lim' (Ω_lim.Theta n) Ω_lim.omega ⟨x, hx⟩ := by
    intro n x hx hz
    dsimp only [γ]
    have h_ex := Set.mem_iUnion.mp hz
    have h_eq : h_ex.choose = n := by
      by_contra hne
      exact Set.disjoint_left.mp (Ω_lim.root_disjoint _ _ hne)
        (subset_closure h_ex.choose_spec) (subset_closure hx)
    have h_cast : ∀ {m : ℕ} (hm : x ∈ (Ω_lim.Theta m).root.toSet), m = n →
        dotOmega lim' (Ω_lim.Theta m) Ω_lim.omega ⟨x, hm⟩ =
          dotOmega lim' (Ω_lim.Theta n) Ω_lim.omega ⟨x, hx⟩ := by
      rintro m hm rfl; rfl
    exact h_cast h_ex.choose_spec h_eq
  have hγ_cont : @Continuous Z_open W' _ (KripkeFrame.alexandrovTopology R') γ := by
    let : TopologicalSpace W' := KripkeFrame.alexandrovTopology R'
    rw [continuous_iff_continuousAt]
    intro ⟨x, hx⟩
    obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx
    let U : Set Z_open := Subtype.val ⁻¹' (Ω_lim.Theta n).root.toSet
    have hU_open : IsOpen U := (Ω_lim.Theta n).root.isOpen_toSet.preimage continuous_subtype_val
    have hxU : (⟨x, hx⟩ : Z_open) ∈ U := hxn
    let e : U → (Ω_lim.Theta n).root.toSet := fun z ↦ ⟨z.1.1, z.2⟩
    have he_cont : Continuous e :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have hcomp : Continuous (U.domRestrict γ) := by
      have hfun : (U.domRestrict γ) =
          (dotOmega lim' (Ω_lim.Theta n) Ω_lim.omega) ∘ e := by
        ext z; exact hγ_eq n z.1.1 z.2 z.1.2
      rw [hfun]
      exact (h_open_dot n).1.comp he_cont
    exact (hU_open.continuousOn_iff.mp
      (continuousOn_iff_continuous_domRestrict.mpr hcomp)) hxU
  have hγ_open : @IsOpenMap Z_open W' _ (KripkeFrame.alexandrovTopology R') γ := by
    let : TopologicalSpace W' := KripkeFrame.alexandrovTopology R'
    intro S hS_open
    have hS_eq : S = ⋃ n : ℕ, {z : Z_open | z.1 ∈ (Ω_lim.Theta n).root.toSet ∧ z ∈ S} := by
      ext z; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · intro hzS; obtain ⟨n, hn⟩ := Set.mem_iUnion.mp z.2; exact ⟨n, hn, hzS⟩
      · rintro ⟨n, _, hzS⟩; exact hzS
    rw [hS_eq, Set.image_iUnion]
    refine isOpen_iUnion fun n ↦ ?_
    let S_n : Set (Ω_lim.Theta n).root.toSet :=
      {y | ∃ hz : y.1 ∈ Z_open, (⟨y.1, hz⟩ : Z_open) ∈ S}
    have hSn_open : IsOpen S_n := by
      have hpre : S_n = (fun y : (Ω_lim.Theta n).root.toSet ↦
          (⟨y.1, Set.mem_iUnion.mpr ⟨n, y.2⟩⟩ : Z_open)) ⁻¹' S := by
        ext y
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨Set.mem_iUnion.mpr ⟨n, y.2⟩, h⟩⟩
      rw [hpre]
      exact hS_open.preimage (continuous_subtype_val.subtype_mk _)
    have himg : γ '' {z : Z_open | z.1 ∈ (Ω_lim.Theta n).root.toSet ∧ z ∈ S} =
        dotOmega lim' (Ω_lim.Theta n) Ω_lim.omega '' S_n := by
      ext w
      simp only [Set.mem_image, Set.mem_ofPred_eq, S_n]
      constructor
      · rintro ⟨⟨x, hxZ⟩, ⟨hxn, hxS⟩, rfl⟩
        exact ⟨⟨x, hxn⟩, ⟨hxZ, hxS⟩, (hγ_eq n x hxn hxZ).symm⟩
      · rintro ⟨⟨x, hxn⟩, ⟨hxZ, hxS⟩, rfl⟩
        exact ⟨⟨x, hxZ⟩, ⟨hxn, hxS⟩, hγ_eq n x hxn hxZ⟩
    rw [himg]
    exact (h_open_dot n).2 S_n hSn_open
  have hγ_comm : ∀ z : Z_open, g' (γ z) = γ ⟨f_ext z.1, hZ_open_maps z.2⟩ := by
    intro ⟨x, hxZ⟩
    obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hxZ
    have hf_eq : f_ext x = Ω_lim.f x :=
      hf_ext_eq x (Set.mem_iUnion.mpr ⟨n, subset_closure hxn⟩)
    obtain ⟨hfx, hdot_eq⟩ := hcomm_dot n x hxn
    have hdot_eq' : g' (γ ⟨x, hxZ⟩) =
        dotOmega lim' (Ω_lim.Theta (n + 1)) Ω_lim.omega ⟨Ω_lim.f x, hfx⟩ := by
      rw [hγ_eq n x hxn hxZ, hdot_eq]
    have h_rhs : γ ⟨f_ext x, hZ_open_maps hxZ⟩ =
        dotOmega lim' (Ω_lim.Theta (n + 1)) Ω_lim.omega ⟨Ω_lim.f x, hfx⟩ := by
      have hfx_Z : Ω_lim.f x ∈ Z_open := Set.mem_iUnion.mpr ⟨n + 1, hfx⟩
      have heq_sub : (⟨f_ext x, hZ_open_maps hxZ⟩ : Z_open) = ⟨Ω_lim.f x, hfx_Z⟩ :=
        Subtype.ext hf_eq
      rw [heq_sub, hγ_eq (n + 1) (Ω_lim.f x) hfx hfx_Z]
    exact hdot_eq'.trans h_rhs.symm
  -- Pick `x₀ ∈ (Ω_lim.Theta 0).root.toSet` with `γ ⟨x₀, _⟩ = w₀'`
  have hroot0_mem : (Ω₀.Theta 0).root ∈ (Ω_lim.Theta 0).balls := by
    rw [hlim_balls 0]
    exact Set.mem_iUnion.mpr ⟨0, (Ω₀.Theta 0).root_mem⟩
  obtain ⟨x₀, hx₀_B, hx₀_dot⟩ := dotOmega_eq_at_ball lim' (Ω_lim.Theta 0) Ω_lim.omega hroot0_mem
  have hx₀_root : x₀ ∈ (Ω_lim.Theta 0).root.toSet :=
    (Ω_lim.Theta 0).subset_root _ hroot0_mem hx₀_B
  have hx₀_Z : x₀ ∈ Z_open := Set.mem_iUnion.mpr ⟨0, hx₀_root⟩
  have hγ_x₀ : γ ⟨x₀, hx₀_Z⟩ = w₀' := by
    rw [hγ_eq 0 x₀ hx₀_root hx₀_Z, hx₀_dot, hlim_ω 0 0 _ (Ω₀.Theta 0).root_mem]
    exact baseDynamicSequence_omega_root g' w₀'
  let V_plane : P → Set Plane := fun p ↦ {z : Plane | ∃ hz : z ∈ Z_open, γ ⟨z, hz⟩ ∈ V' p}
  have hval : ∀ (p : P) (z : Z_open), z.1 ∈ V_plane p ↔ γ z ∈ V' p := fun p z ↦
    ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨z.2, hz⟩⟩
  refine ⟨f_ext, V_plane, x₀, fun φ ↦ ?_⟩
  rw [@topological_bisimulation_isOpen P Plane W' _ (KripkeFrame.alexandrovTopology R')
    f_ext g' V_plane V' Z_open hZ_open_isOpen γ hγ_cont hγ_open hZ_open_maps hγ_comm hval φ
    x₀ hx₀_Z]
  rw [hγ_x₀]
  change w₀' ∈ @DTLFormula.topEval P W' (KripkeFrame.alexandrovTopology R') g' V' φ ↔
    φ.KripkeSatisfies R g V w₀
  rw [← KripkeFrame.kripkeEval_eq_topEval_alexandrov R' g' V' φ]
  exact (hstrat φ).symm

/-- **Main Theorem (`DTLR2.tex:1089–1091`)**: Every `DTL` formula satisfiable in a locally
finite dynamic preorder Kripke model is satisfiable on `Plane` (`EuclideanSpace ℝ (Fin 2)`). -/
theorem dtl_locallyFinite_kripke_complete_plane.{u, w} {P : Type u} {φ : DTLFormula P}
    (h : φ.LocallyFiniteKripkeSatisfiable.{u, w}) :
    φ.TopSatisfiableOn Plane := by
  obtain ⟨W, R, g, V, w₀, hpre, hg, hlf, hsat⟩ := h
  obtain ⟨f, V_plane, x₀, hiff⟩ := dtl_locallyFinite_satisfiable_plane R g hg hlf V w₀
  exact ⟨f, V_plane, x₀, (hiff φ).mpr hsat⟩

/-- Contrapositive completeness: any `DTL` formula valid on `Plane` is valid in every locally
finite dynamic preorder Kripke model. -/
theorem dtl_topValidOn_plane_imp_locallyFiniteValid.{u, w} {P : Type u} {φ : DTLFormula P}
    (hval : φ.TopValidOn Plane) :
    ∀ {W : Type w} (R : W → W → Prop) [IsPreorder W R] (g : W → W),
      (∀ u v, R u v → R (g u) (g v)) → DTLFormula.IsLocallyFinite R →
      ∀ (V : P → Set W) (w₀ : W), φ.KripkeSatisfies R g V w₀ := by
  intro W R _ g hg hlf V w₀
  obtain ⟨f, V_plane, x₀, hiff⟩ := dtl_locallyFinite_satisfiable_plane R g hg hlf V w₀
  exact (hiff φ).mp (hval f V_plane x₀)

/-- **Corollary (`DTLR2.tex:1182–1187`, $\mathrm{DTL}_0$ completeness for $\mathbb{R}^2$)**:
under standard Lean axioms, a $\mathrm{DTL}_0$ formula is valid on `Plane` if and only if it is
provable in the axiomatic system $\mathbf{S4C}$ (`DTLFormula.DtlOProvable`). -/
theorem dtlO_topValidOn_plane_iff_provable {P : Type*} {φ : DTLFormula P}
    (hdtlO : φ.isDtlO = true) :
    φ.TopValidOn Plane ↔ DTLFormula.DtlOProvable φ := by
  constructor
  · intro hval
    by_contra hnot
    have hsat : φ.neg.FiniteDynamicKripkeSatisfiable :=
      DTLFormula.dtlO_finite_dynamic_completeness
        (by simp [DTLFormula.neg_def, hdtlO]) (fun hnn ↦ by
        have hid : DTLFormula.DtlOProvable
            (DTLFormula.bot.imp (DTLFormula.bot : DTLFormula P)) :=
          .mp (.mp (.axK2 DTLFormula.bot (DTLFormula.bot.imp DTLFormula.bot) DTLFormula.bot)
            (.axK1 DTLFormula.bot (DTLFormula.bot.imp DTLFormula.bot)))
            (.axK1 DTLFormula.bot DTLFormula.bot)
        have hexf : ∀ ψ : DTLFormula P, DTLFormula.DtlOProvable (DTLFormula.bot.imp ψ) :=
          fun ψ ↦ .mp (.axK3 ψ DTLFormula.bot)
            (.mp (.axK1 DTLFormula.bot.neg ψ.neg) hid)
        have hcomp : DTLFormula.DtlOProvable (φ.neg.imp φ.neg.neg.neg) :=
          .mp (.mp (.axK2 φ.neg DTLFormula.bot φ.neg.neg.neg)
            (.mp (.axK1 (DTLFormula.bot.imp φ.neg.neg.neg) φ.neg) (hexf φ.neg.neg.neg))) hnn
        exact hnot (.mp (.mp (.axK3 φ φ.neg.neg) hcomp) hnn))
    obtain ⟨f, V, x, hneg⟩ :=
      dtl_locallyFinite_kripke_complete_plane hsat.locallyFiniteKripkeSatisfiable
    rw [DTLFormula.topSatisfies_neg] at hneg
    exact hneg (hval f V x)
  · intro hprov
    exact DTLFormula.dtlOProvable_top_sound hprov Plane

/-- **Corollary (`DTLR2.tex:1182–1187`, $\mathrm{DTL}_0$ satisfiability for $\mathbb{R}^2$)**:
a $\mathrm{DTL}_0$ formula is topologically satisfiable on `Plane` iff it is topologically
satisfiable in any topological space. -/
theorem dtlO_topSatisfiableOn_plane_iff.{u, w} {P : Type u} {φ : DTLFormula P}
    (hdtlO : φ.isDtlO = true) :
    φ.TopSatisfiableOn Plane ↔ φ.TopSatisfiable.{u, w} := by
  constructor
  · intro ⟨f, V, x, hsat⟩; exact ⟨ULift.{w, 0} Plane, inferInstance,
      ⟨⟨fun z ↦ ⟨f z.down⟩, continuous_uliftUp.comp (f.continuous.comp continuous_uliftDown)⟩,
       fun p ↦ ULift.down ⁻¹' V p, ⟨x⟩, by
        let e : Plane ≃ₜ ULift.{w, 0} Plane := Homeomorph.ulift.symm
        have he_top := @topological_bisimulation_isOpen P Plane (ULift.{w, 0} Plane) _ _
          f (fun z ↦ ⟨f z.down⟩) V (fun q ↦ ULift.down ⁻¹' V q) Set.univ isOpen_univ
          (fun z ↦ e z.1) (e.continuous.comp continuous_subtype_val)
          (e.isOpenMap.comp isOpen_univ.isOpenEmbedding_subtypeVal.isOpenMap)
          (Set.mapsTo_univ _ _) (fun _ ↦ rfl) (fun p z ↦ Iff.rfl) φ x (Set.mem_univ x)
        exact he_top.mp hsat⟩⟩
  · intro hsat
    have hlf : φ.LocallyFiniteKripkeSatisfiable.{u, w} :=
      (DTLFormula.dtlO_topSatisfiable_iff_locallyFiniteKripkeSatisfiable.{u, w, w} hdtlO).mp hsat
    exact dtl_locallyFinite_kripke_complete_plane hlf

/-- **Theorem (`DTLR2.tex:90–92`, , Konev–Kontchakov–Wolter–Zakharyaschev)**:
a $\mathrm{DTL}_1$ formula is topologically satisfiable if and only if it is satisfiable in a
locally finite dynamic preorder Kripke model, proved unconditionally under standard Lean
axioms. -/
theorem dtl1_topSatisfiable_iff_locallyFiniteKripkeSatisfiable.{u, w, v} {P : Type u}
    {φ : DTLFormula P} (hdtl1 : φ.isDtl1 = true) :
    φ.TopSatisfiable.{u, w} ↔ φ.LocallyFiniteKripkeSatisfiable.{u, v} :=
  DTLFormula.dtl1_topSatisfiable_iff_locallyFiniteKripkeSatisfiable.{u, w, v} hdtl1

/-- **Corollary (`DTLR2.tex:1182–1187`, unconditional $\mathrm{DTL}_1$ satisfiability for
$\mathbb{R}^2$)**:
a $\mathrm{DTL}_1$ formula is topologically satisfiable on `Plane` if and only if it is
topologically satisfiable in any topological space. -/
theorem dtl1_topSatisfiableOn_plane_iff.{u, w} {P : Type u} {φ : DTLFormula P}
    (hdtl1 : φ.isDtl1 = true) :
    φ.TopSatisfiableOn Plane ↔ φ.TopSatisfiable.{u, w} := by
  constructor
  · intro ⟨f, V, x, hsat⟩
    refine ⟨ULift.{w, 0} Plane, inferInstance,
      ⟨⟨fun z ↦ ⟨f z.down⟩, continuous_uliftUp.comp (f.continuous.comp continuous_uliftDown)⟩,
       fun q ↦ ULift.down ⁻¹' V q, ⟨x⟩, ?_⟩⟩
    let e : Plane ≃ₜ ULift.{w, 0} Plane := Homeomorph.ulift.symm
    have he_top := @topological_bisimulation_isOpen P Plane (ULift.{w, 0} Plane) _ _
      f (fun z ↦ ⟨f z.down⟩) V (fun q ↦ ULift.down ⁻¹' V q) Set.univ isOpen_univ
      (fun z ↦ e z.1) (e.continuous.comp continuous_subtype_val)
      (e.isOpenMap.comp isOpen_univ.isOpenEmbedding_subtypeVal.isOpenMap)
      (Set.mapsTo_univ _ _) (fun _ ↦ rfl) (fun _ _ ↦ Iff.rfl) φ x (Set.mem_univ x)
    exact he_top.mp hsat
  · intro hsat
    have hlf : φ.LocallyFiniteKripkeSatisfiable.{u, w} :=
      (DTLFormula.dtl1_topSatisfiable_iff_locallyFiniteKripkeSatisfiable.{u, w, w} hdtl1).mp hsat
    exact dtl_locallyFinite_kripke_complete_plane hlf

/-- **Corollary (`DTLR2.tex:1182–1187`, unconditional $\mathrm{DTL}_1$ validity completeness for
$\mathbb{R}^2$)**:
a $\mathrm{DTL}_1$ formula is topologically valid on `Plane` if and only if it is topologically
valid across all topological spaces. -/
theorem dtl1_topValidOn_plane_iff.{u, w} {P : Type u} {φ : DTLFormula P}
    (hdtl1 : φ.isDtl1 = true) :
    φ.TopValidOn Plane ↔ φ.TopValid.{u, w} := by
  rw [DTLFormula.topValidOn_iff_not_topSatisfiableOn_neg,
    DTLFormula.topValid_iff_not_topSatisfiable_neg]
  have hneg : φ.neg.isDtl1 = true := by simp [DTLFormula.neg_def, hdtl1]
  exact not_congr (dtl1_topSatisfiableOn_plane_iff.{u, w} hneg)

/-- **Section 7 summary (`DTLR2.tex:1188–1224`)**: full $\mathbf{DTL}$ is incomplete for
$\mathbb{R}^2$: the formula `dtlIncompletenessFormula p` is valid on `Plane`, yet fails on a
locally disconnected dynamical topological space. -/
theorem dtl_incomplete_for_plane :
    (dtlIncompletenessFormula ()).TopValidOn Plane ∧
      ¬ (dtlIncompletenessFormula ()).TopValid.{0, 0} :=
  ⟨dtlIncompletenessFormula_topValidOn_plane (), not_dtlIncompletenessFormula_topValid⟩

end MainCompleteness

end Papers.arxiv_2611_12499
