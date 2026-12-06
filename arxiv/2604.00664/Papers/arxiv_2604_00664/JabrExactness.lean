module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabor Riccardi, Ambrogio Maria Bernardelli,
   Stefano Gualandi, "Theoretical Perspectives on Jabr-Type Convex Relaxations for AC Optimal
   Power Flow", arXiv:2604.00664 (v1), https://arxiv.org/abs/2604.00664. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2604_00664.JabrRelaxation

/-!
# Sections 2.1 & 3.1: Radial Exactness, Cycle Consistency, and Cycle-Basis Sufficiency

Formalization of Proposition 1 (multisource radial exactness of the Jabr equality relaxation,
Section 2.1) and the meshed cycle-consistency and cycle-basis sufficiency results (Section 3.1) of
Gabor Riccardi, Ambrogio Maria Bernardelli, and Stefano Gualandi, *Theoretical Perspectives on
Jabr-Type Convex Relaxations for AC Optimal Power Flow*, `arXiv:2604.00664v1`, proved under
standard Lean axioms:

1. **Graph walk angle sums and cycle-basis characterization**: `walkAngleSum`, path independence
   `walkAngleSum_eq_of_forall_isCycle_eq_zero`, all-cycle nodal potential equivalence
   `exists_nodalPotential_iff_forall_isCycle_walkAngleSum_eq_zero`, spanning-tree fundamental
   cycle-basis sufficiency `exists_nodalPotential_iff_forall_fundamentalCycle_walkAngleSum_eq_zero`
   (using `SimpleGraph.fundamentalCycle` from `PaperLib.Combinatorics.SimpleGraph.CoTreeBridge`),
   and forest/tree specializations (`exists_nodalPotential_of_isAcyclic`,
   `existsUnique_nodalPotential_of_isTree`).
2. **Radial exactness (Proposition 1)**: edge angle recovery `recoveredEdgeAngle`, lifted polar
   state `recoveredPolarState`, and multisource radial feasibility and global optimality exactness
   on forests (`isAcyclic_jabrEq_exact`, `isAcyclic_jabrEq_isMinOn_exact`) and trees
   (`isTree_jabrEq_exact`, `isTree_jabrEq_isMinOn_exact`), explicitly accounting for the asymmetric
   angle bounds `[thetaMin, thetaMax]` of `(1h)` relative to `[-η, η]`.
3. **Meshed cycle consistency and fundamental cycle-basis exactness**: modulo-`2π` cycle
   characterization `exists_polarModTwoPi_iff_forall_isCycle_walkAngleSum_eq_zero`, optimality
   transfer `jabrEq_isMinOn_exact_of_forall_isCycle_walkAngleSum_eq_zero`, strict real-angle
   exactness `exists_polar_of_forall_isCycle_real_walkAngleSum_eq_zero`, and cycle-basis exactness
   `exists_polarModTwoPi_iff_forall_fundamentalCycle_walkAngleSum_eq_zero`,
   `jabrEq_isMinOn_exact_of_forall_fundamentalCycle_walkAngleSum_eq_zero`,
   `exists_polar_of_forall_fundamentalCycle_real_walkAngleSum_eq_zero`.

## Source correspondence

- Proposition 1 (`\label{Jabr equality model exactness}`, `main.tex` lines 340–351):
  `recoveredEdgeAngle`, `recoveredPolarState`, `isAcyclic_jabrEq_exact`, `isTree_jabrEq_exact`,
  `isAcyclic_jabrEq_isMinOn_exact`, `isTree_jabrEq_isMinOn_exact` (requiring
  `thetaMin ≤ -η ∧ η ≤ thetaMax` for recovery into `(1h)`, and `thetaMin = -η ∧ thetaMax = η`
  when both relaxation and recovery directions are combined in `*_isMinOn_exact`).
- Section 3.1, `\label{eq: cycle condition}` (`main.tex` lines 428–442, 477):
  `walkAngleSum`, `walkAngleSum_eq_of_forall_isCycle_eq_zero`,
  `exists_nodalPotential_iff_forall_isCycle_walkAngleSum_eq_zero`,
  `exists_nodalPotential_iff_forall_fundamentalCycle_walkAngleSum_eq_zero`,
  `exists_polarModTwoPi_of_forall_isCycle_walkAngleSum_eq_zero`,
  `exists_polarModTwoPi_iff_forall_isCycle_walkAngleSum_eq_zero`,
  `jabrEq_isMinOn_exact_of_forall_isCycle_walkAngleSum_eq_zero`,
  `exists_polar_of_forall_isCycle_real_walkAngleSum_eq_zero`,
  `exists_polarModTwoPi_iff_forall_fundamentalCycle_walkAngleSum_eq_zero`,
  `jabrEq_isMinOn_exact_of_forall_fundamentalCycle_walkAngleSum_eq_zero`,
  `exists_polar_of_forall_fundamentalCycle_real_walkAngleSum_eq_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_00664

/-! ### Graph Walk Angle Sums, Cycle Conditions, and Cycle-Basis Sufficiency -/

section WalkPotentials

variable {B A : Type*} [AddCommGroup A]

/-- Sum of directed edge values `θ y x` along `p : G.Walk u v`, ordered so `θ x y = δ x - δ y`
telescopes to `δ v - δ u`. -/
def walkAngleSum {G : SimpleGraph B} (θ : B → B → A) : ∀ {u v : B}, G.Walk u v → A
  | _, _, .nil => 0
  | _, _, .cons (u := x) (v := y) _ p => θ y x + walkAngleSum θ p

@[simp, grind =] theorem walkAngleSum_nil {G : SimpleGraph B} (θ : B → B → A) (u : B) :
    walkAngleSum θ (.nil : G.Walk u u) = 0 := by rfl

@[simp, grind =] theorem walkAngleSum_cons {G : SimpleGraph B} (θ : B → B → A) {u v w : B}
    (h : G.Adj u v) (p : G.Walk v w) :
    walkAngleSum θ (.cons h p) = θ v u + walkAngleSum θ p := by rfl

omit [AddCommGroup A] in
@[simp] theorem walkAngleSum_copy {G : SimpleGraph B} [AddCommGroup A] (θ : B → B → A)
    {u v u' v' : B} (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    walkAngleSum θ (p.copy hu hv) = walkAngleSum θ p := by subst hu hv; rfl

@[simp] theorem walkAngleSum_append {G : SimpleGraph B} (θ : B → B → A) {u v w : B}
    (p : G.Walk u v) (q : G.Walk v w) :
    walkAngleSum θ (p.append q) = walkAngleSum θ p + walkAngleSum θ q := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [ih, add_assoc]

@[simp] theorem walkAngleSum_mapLe {G H : SimpleGraph B} (hGH : G ≤ H) (θ : B → B → A) {u v : B}
    (p : G.Walk u v) : walkAngleSum θ (p.mapLe hGH) = walkAngleSum θ p := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Along any walk `p : G.Walk u v`, nodal differences `δ x - δ y` telescope to `δ v - δ u`. -/
theorem walkAngleSum_potential {G : SimpleGraph B} (δ : B → A) {u v : B} (p : G.Walk u v) :
    walkAngleSum (fun x y ↦ δ x - δ y) p = δ v - δ u := by
  induction p with
  | nil => simp
  | cons _ _ ih => rw [walkAngleSum_cons, ih]; abel

/-- Reversing a walk negates `walkAngleSum` whenever `θ` is skew-symmetric on edges. -/
theorem walkAngleSum_reverse {G : SimpleGraph B} {θ : B → B → A}
    (hskew : ∀ u v : B, G.Adj u v → θ v u = -θ u v) {u v : B} (p : G.Walk u v) :
    walkAngleSum θ p.reverse = -walkAngleSum θ p := by
  induction p with
  | nil => simp
  | @cons x y _ hadj p ih =>
    rw [SimpleGraph.Walk.reverse_cons, walkAngleSum_append, ih, walkAngleSum_cons,
      walkAngleSum_nil, add_zero, walkAngleSum_cons, hskew y x hadj.symm]
    abel

private lemma walkAngleSum_cons_isPath_closed_eq_zero {G : SimpleGraph B} {θ : B → B → A}
    (hskew : ∀ u v : B, G.Adj u v → θ v u = -θ u v)
    (hcyc : ∀ (x : B) (c : G.Walk x x), c.IsCycle → walkAngleSum θ c = 0)
    {u w : B} (ha : G.Adj u w) {r : G.Walk w u} (hr : r.IsPath) :
    walkAngleSum θ (.cons ha r) = 0 := by
  rcases r with _ | ⟨hwz, r'⟩
  · exact (G.ne_of_adj ha rfl).elim
  · rcases r' with _ | ⟨hzy, r''⟩
    · rw [walkAngleSum_cons, walkAngleSum_cons, walkAngleSum_nil, add_zero, hskew u w ha,
        neg_add_cancel]
    · refine hcyc u (.cons ha (.cons hwz (.cons hzy r''))) ?_
      rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
      exact ⟨by simpa using hr, by simp⟩

private lemma walkAngleSum_bypass_eq [DecidableEq B] {G : SimpleGraph B} {θ : B → B → A}
    (hskew : ∀ u v : B, G.Adj u v → θ v u = -θ u v)
    (hcyc : ∀ (x : B) (c : G.Walk x x), c.IsCycle → walkAngleSum θ c = 0)
    {u v : B} (p : G.Walk u v) :
    walkAngleSum θ p.bypass = walkAngleSum θ p := by
  induction p with
  | nil => rfl
  | @cons x y _ ha q ih =>
    simp only [SimpleGraph.Walk.bypass]
    split_ifs with hs
    · have hsum : walkAngleSum θ (q.bypass.takeUntil x hs) +
          walkAngleSum θ (q.bypass.dropUntil x hs) = walkAngleSum θ q.bypass := by
        rw [← walkAngleSum_append, (q.bypass).take_spec hs]
      have hloop : walkAngleSum θ (.cons ha (q.bypass.takeUntil x hs)) = 0 :=
        walkAngleSum_cons_isPath_closed_eq_zero hskew hcyc ha (q.bypass_isPath.takeUntil hs)
      rw [walkAngleSum_cons] at hloop
      rw [walkAngleSum_cons, ← ih, ← hsum, ← add_assoc, hloop, zero_add]
    · rw [walkAngleSum_cons, walkAngleSum_cons, ih]

private lemma walkAngleSum_closed_eq_zero {G : SimpleGraph B} {θ : B → B → A}
    (hskew : ∀ u v : B, G.Adj u v → θ v u = -θ u v)
    (hcyc : ∀ (x : B) (c : G.Walk x x), c.IsCycle → walkAngleSum θ c = 0)
    {u : B} (w : G.Walk u u) :
    walkAngleSum θ w = 0 := by
  classical
  rw [← walkAngleSum_bypass_eq hskew hcyc w, w.nil_bypass.eq_nil, walkAngleSum_nil]

/-- **Path independence of walk angle sums**: if `θ` is skew-symmetric and vanishes around every
cycle, any two walks with identical endpoints have the same `walkAngleSum`. -/
theorem walkAngleSum_eq_of_forall_isCycle_eq_zero {G : SimpleGraph B} {θ : B → B → A}
    (hskew : ∀ u v : B, G.Adj u v → θ v u = -θ u v)
    (hcyc : ∀ (x : B) (c : G.Walk x x), c.IsCycle → walkAngleSum θ c = 0)
    {u v : B} (p q : G.Walk u v) :
    walkAngleSum θ p = walkAngleSum θ q := by
  have hclosed := walkAngleSum_closed_eq_zero hskew hcyc (p.append q.reverse)
  rwa [walkAngleSum_append, walkAngleSum_reverse hskew, add_neg_eq_zero] at hclosed

private lemma walkAngleSum_congr_potential {G : SimpleGraph B} {θ : B → B → A} {δ : B → A}
    (hδ : ∀ k m : B, G.Adj k m → δ k - δ m = θ k m) {x y : B} (p : G.Walk x y) :
    walkAngleSum θ p = δ y - δ x := by
  have hcongr : walkAngleSum θ p = walkAngleSum (fun a b ↦ δ a - δ b) p := by
    induction p with
    | nil => rfl
    | @cons a b _ hadj p ih => rw [walkAngleSum_cons, walkAngleSum_cons, ih, hδ b a hadj.symm]
  rw [hcongr, walkAngleSum_potential]

/-- **Cycle characterization of nodal potentials**: a skew-symmetric edge assignment `θ` admits a
nodal potential `δ : B → A` (`δ k - δ m = θ k m` on edges) iff `walkAngleSum θ c = 0` on cycles. -/
theorem exists_nodalPotential_iff_forall_isCycle_walkAngleSum_eq_zero {G : SimpleGraph B}
    {θ : B → B → A} (hskew : ∀ u v : B, G.Adj u v → θ v u = -θ u v) :
    (∃ δ : B → A, ∀ k m : B, G.Adj k m → δ k - δ m = θ k m) ↔
      ∀ (u : B) (c : G.Walk u u), c.IsCycle → walkAngleSum θ c = 0 := by
  refine ⟨fun ⟨δ, hδ⟩ u c _ ↦ ?_, fun hcyc ↦ ?_⟩
  · rw [walkAngleSum_congr_potential hδ c, sub_self]
  · let rep (C : G.ConnectedComponent) : B := C.exists_rep.choose
    have hreach (k : B) : G.Reachable (rep (G.connectedComponentMk k)) k :=
      SimpleGraph.ConnectedComponent.eq.mp (G.connectedComponentMk k).exists_rep.choose_spec
    let δ (k : B) : A := walkAngleSum θ (hreach k).some
    refine ⟨δ, fun k m hadj ↦ ?_⟩
    have hrep : rep (G.connectedComponentMk k) = rep (G.connectedComponentMk m) :=
      congrArg rep (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable)
    have hindep := walkAngleSum_eq_of_forall_isCycle_eq_zero hskew hcyc
      ((hreach k).some.copy hrep rfl) ((hreach m).some.append (.cons hadj.symm .nil))
    rw [walkAngleSum_copy, walkAngleSum_append, walkAngleSum_cons, walkAngleSum_nil, add_zero]
      at hindep
    dsimp only [δ]
    rw [hindep]; abel

/-- On any forest (`SimpleGraph.IsAcyclic`), every skew-symmetric edge assignment admits a nodal
potential. -/
theorem exists_nodalPotential_of_isAcyclic {G : SimpleGraph B} (hG : G.IsAcyclic) {θ : B → B → A}
    (hskew : ∀ u v : B, G.Adj u v → θ v u = -θ u v) :
    ∃ δ : B → A, ∀ k m : B, G.Adj k m → δ k - δ m = θ k m :=
  (exists_nodalPotential_iff_forall_isCycle_walkAngleSum_eq_zero hskew).mpr
    fun _ c hc ↦ (hG c hc).elim

/-- On a tree (`SimpleGraph.IsTree`) with reference bus `r`, every skew-symmetric edge assignment
admits a unique nodal potential `δ` normalized by `δ r = 0`. -/
theorem existsUnique_nodalPotential_of_isTree {G : SimpleGraph B} (hG : G.IsTree) (r : B)
    {θ : B → B → A} (hskew : ∀ u v : B, G.Adj u v → θ v u = -θ u v) :
    ∃! δ : B → A, δ r = 0 ∧ ∀ k m : B, G.Adj k m → δ k - δ m = θ k m := by
  obtain ⟨δ₀, hδ₀⟩ := exists_nodalPotential_of_isAcyclic hG.isAcyclic hskew
  refine ⟨fun k ↦ δ₀ k - δ₀ r, ⟨sub_self _, fun k m hadj ↦ ?_⟩, fun δ ⟨hδr, hδ⟩ ↦ ?_⟩
  · rw [sub_sub_sub_cancel_right, hδ₀ k m hadj]
  · funext k
    obtain ⟨p⟩ := hG.connected r k
    have heq := (walkAngleSum_congr_potential hδ p).symm.trans (walkAngleSum_congr_potential hδ₀ p)
    rwa [hδr, sub_zero] at heq

/-- **Fundamental cycle-basis characterization of nodal potentials**: relative to a spanning tree
`T ≤ G` (`hT : T.IsTree`), a skew-symmetric edge assignment `θ` admits a nodal potential `δ` on
all of `G` iff `walkAngleSum θ` vanishes on one fundamental cycle
`SimpleGraph.fundamentalCycle hTG hT hc` for each co-tree chord edge `e ∈ (G.coTree T).edgeSet`. -/
theorem exists_nodalPotential_iff_forall_fundamentalCycle_walkAngleSum_eq_zero
    {G T : SimpleGraph B} (hTG : T ≤ G) (hT : T.IsTree) {θ : B → B → A}
    (hskew : ∀ u v : B, G.Adj u v → θ v u = -θ u v) :
    (∃ δ : B → A, ∀ k m : B, G.Adj k m → δ k - δ m = θ k m) ↔
      ∀ e ∈ (G.coTree T).edgeSet, ∃ u v : B, s(u, v) = e ∧
        ∃ hc : (G.coTree T).Adj u v, walkAngleSum θ (G.fundamentalCycle hTG hT hc) = 0 := by
  constructor
  · rintro ⟨δ, hδ⟩ e he
    induction e using Sym2.ind with
    | _ u v =>
      have hc : (G.coTree T).Adj u v := (G.coTree T).mem_edgeSet.mp he
      refine ⟨u, v, rfl, hc, ?_⟩
      rw [walkAngleSum_congr_potential hδ, sub_self]
  · intro hbasis
    obtain ⟨δ, hδT⟩ := exists_nodalPotential_of_isAcyclic hT.isAcyclic
      (fun u v huv ↦ hskew u v (hTG huv))
    refine ⟨δ, fun k m hadj ↦ ?_⟩
    by_cases hTadj : T.Adj k m
    · exact hδT k m hTadj
    · have hckm : (G.coTree T).Adj k m := (G.coTree_adj T k m).mpr ⟨hadj, hTadj⟩
      obtain ⟨u, v, huv, hc, hfund⟩ := hbasis s(k, m) ((G.coTree T).mem_edgeSet.mpr hckm)
      rw [SimpleGraph.fundamentalCycle_def, walkAngleSum_cons, walkAngleSum_mapLe,
        walkAngleSum_congr_potential hδT] at hfund
      have hedge : δ u - δ v = θ u v := by
        rw [← sub_eq_zero]
        calc (δ u - δ v) - θ u v = -(θ u v + (δ v - δ u)) := by abel
          _ = 0 := by rw [hfund, neg_zero]
      rcases Sym2.eq_iff.mp huv with ⟨huk, hvm⟩ | ⟨hum, hvk⟩
      · subst huk hvm; exact hedge
      · subst hum hvk; rw [hskew _ _ hadj.symm, ← hedge]; abel

/-- **Cycle-basis sufficiency for walk angle sums**: vanishing of `walkAngleSum θ` on one
fundamental cycle per co-tree edge of a spanning tree `T ≤ G` implies vanishing on every cycle of
`G`. -/
theorem forall_isCycle_walkAngleSum_eq_zero_iff_forall_fundamentalCycle
    {G T : SimpleGraph B} (hTG : T ≤ G) (hT : T.IsTree) {θ : B → B → A}
    (hskew : ∀ u v : B, G.Adj u v → θ v u = -θ u v) :
    (∀ (u : B) (c : G.Walk u u), c.IsCycle → walkAngleSum θ c = 0) ↔
      ∀ e ∈ (G.coTree T).edgeSet, ∃ u v : B, s(u, v) = e ∧
        ∃ hc : (G.coTree T).Adj u v, walkAngleSum θ (G.fundamentalCycle hTG hT hc) = 0 :=
  (exists_nodalPotential_iff_forall_isCycle_walkAngleSum_eq_zero hskew).symm.trans
    (exists_nodalPotential_iff_forall_fundamentalCycle_walkAngleSum_eq_zero hTG hT hskew)

end WalkPotentials

/-! ### Edge Angle Recovery and Proposition 1 (Radial Exactness) -/

/-- Edge phase-angle difference recovered from a Jabr state via `arctan (sLine k m / cLine k m)`,
guarded at `cLine k m = 0`. -/
noncomputable def recoveredEdgeAngle {B G : Type*} (j : JabrState B G) (k m : B) : ℝ :=
  if j.cLine k m = 0 then 0 else Real.arctan (j.sLine k m / j.cLine k m)

theorem recoveredEdgeAngle_def {B G : Type*} (j : JabrState B G) :
    recoveredEdgeAngle j =
      fun k m ↦ if j.cLine k m = 0 then 0 else Real.arctan (j.sLine k m / j.cLine k m) := by rfl

@[simp, grind =] theorem recoveredEdgeAngle_apply {B G : Type*} (j : JabrState B G) (k m : B) :
    recoveredEdgeAngle j k m =
      if j.cLine k m = 0 then 0 else Real.arctan (j.sLine k m / j.cLine k m) := by rfl

/-- Skew-symmetry of `recoveredEdgeAngle` across every line of a Jabr-equality feasible state. -/
theorem IsJabrEqFeasible.recoveredEdgeAngle_skew {B G : Type*} {net : ACOPFNetwork B G}
    {j : JabrState B G} (hj : IsJabrEqFeasible net j) {k m : B} (hadj : net.graph.Adj k m) :
    recoveredEdgeAngle j m k = -recoveredEdgeAngle j k m := by
  rw [isJabrEqFeasible_iff] at hj
  obtain ⟨hc_symm, hs_skew⟩ := hj.1.line_symm k m hadj
  rw [recoveredEdgeAngle_apply, recoveredEdgeAngle_apply, ← hc_symm]
  split_ifs with hc0
  · simp
  · rw [show j.sLine m k / j.cLine k m = -(j.sLine k m / j.cLine k m) by rw [hs_skew]; ring,
      Real.arctan_neg]

/-- `recoveredEdgeAngle` lies in `[-net.eta k m, net.eta k m]` when `0 ≤ net.eta k m < π / 2`. -/
theorem IsJabrEqFeasible.recoveredEdgeAngle_bounds {B G : Type*} {net : ACOPFNetwork B G}
    {j : JabrState B G} (hj : IsJabrEqFeasible net j) {k m : B} (hadj : net.graph.Adj k m)
    (hη : 0 ≤ net.eta k m ∧ net.eta k m < Real.pi / 2) :
    -net.eta k m ≤ recoveredEdgeAngle j k m ∧ recoveredEdgeAngle j k m ≤ net.eta k m := by
  rw [isJabrEqFeasible_iff] at hj
  have htan := hj.1.tan_wedge k m hadj
  have hc_nonneg := hj.1.cLine_nonneg k m hadj
  rw [recoveredEdgeAngle_apply]
  split_ifs with hc0
  · exact ⟨by linarith [hη.1], hη.1⟩
  · have hc_pos : 0 < j.cLine k m := lt_of_le_of_ne hc_nonneg (Ne.symm hc0)
    have hη_eq : Real.arctan (Real.tan (net.eta k m)) = net.eta k m :=
      Real.arctan_tan (by linarith [hη.1, hη.2]) hη.2
    refine ⟨?_, ?_⟩
    · calc -net.eta k m = Real.arctan (-Real.tan (net.eta k m)) := by
            rw [Real.arctan_neg, hη_eq]
        _ ≤ Real.arctan (j.sLine k m / j.cLine k m) :=
            Real.arctan_mono ((le_div_iff₀ hc_pos).mpr htan.1)
    · calc Real.arctan (j.sLine k m / j.cLine k m)
          ≤ Real.arctan (Real.tan (net.eta k m)) :=
            Real.arctan_mono ((div_le_iff₀ hc_pos).mpr htan.2)
        _ = net.eta k m := hη_eq

/-- Exact bilinear cosine recovery `√(cDiag k) * √(cDiag m) * cos(recoveredEdgeAngle j k m) =
cLine k m`. -/
theorem IsJabrEqFeasible.sqrt_mul_cos_recoveredEdgeAngle {B G : Type*} {net : ACOPFNetwork B G}
    {j : JabrState B G} (hj : IsJabrEqFeasible net j) {k m : B} (hadj : net.graph.Adj k m) :
    Real.sqrt (j.cDiag k) * Real.sqrt (j.cDiag m) * Real.cos (recoveredEdgeAngle j k m) =
      j.cLine k m := by
  rw [isJabrEqFeasible_iff] at hj
  have htan := hj.1.tan_wedge k m hadj
  rw [← Real.sqrt_mul (hj.1.cDiag_nonneg k), ← hj.2 k m hadj, recoveredEdgeAngle_apply]
  split_ifs with hc0
  · have hs0 : j.sLine k m = 0 := by rw [hc0, mul_zero, mul_zero] at htan; linarith
    simp [hc0, hs0]
  · set t := j.sLine k m / j.cLine k m
    have hs_eq : j.sLine k m = j.cLine k m * t := (mul_div_cancel₀ _ hc0).symm
    have hpos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [show (j.cLine k m) ^ 2 + (j.sLine k m) ^ 2 = (j.cLine k m) ^ 2 * (1 + t ^ 2) by
        rw [hs_eq]; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hj.1.cLine_nonneg k m hadj), Real.cos_arctan]
    field_simp [hpos.ne']

/-- Exact bilinear sine recovery `√(cDiag k) * √(cDiag m) * sin(recoveredEdgeAngle j k m) =
sLine k m`. -/
theorem IsJabrEqFeasible.sqrt_mul_sin_recoveredEdgeAngle {B G : Type*} {net : ACOPFNetwork B G}
    {j : JabrState B G} (hj : IsJabrEqFeasible net j) {k m : B} (hadj : net.graph.Adj k m) :
    Real.sqrt (j.cDiag k) * Real.sqrt (j.cDiag m) * Real.sin (recoveredEdgeAngle j k m) =
      j.sLine k m := by
  rw [isJabrEqFeasible_iff] at hj
  have htan := hj.1.tan_wedge k m hadj
  rw [← Real.sqrt_mul (hj.1.cDiag_nonneg k), ← hj.2 k m hadj, recoveredEdgeAngle_apply]
  split_ifs with hc0
  · have hs0 : j.sLine k m = 0 := by rw [hc0, mul_zero, mul_zero] at htan; linarith
    simp [hc0, hs0]
  · set t := j.sLine k m / j.cLine k m
    have hs_eq : j.sLine k m = j.cLine k m * t := (mul_div_cancel₀ _ hc0).symm
    have hpos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [show (j.cLine k m) ^ 2 + (j.sLine k m) ^ 2 = (j.cLine k m) ^ 2 * (1 + t ^ 2) by
        rw [hs_eq]; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hj.1.cLine_nonneg k m hadj), Real.sin_arctan,
      hs_eq]
    field_simp [hpos.ne']

/-- Polar ACOPF state assembled from a Jabr state `j` and a bus phase-angle vector `delta`. -/
noncomputable def recoveredPolarState {B G : Type*} (j : JabrState B G) (delta : B → ℝ) :
    PolarState B G :=
  ⟨fun k ↦ Real.sqrt (j.cDiag k), delta, j.pGen, j.qGen, j.pFlow, j.qFlow⟩
@[simp, grind =] theorem recoveredPolarState_vMag {B G : Type*} (j : JabrState B G)
    (delta : B → ℝ) (k : B) : (recoveredPolarState j delta).vMag k = Real.sqrt (j.cDiag k) := by rfl
@[simp, grind =] theorem recoveredPolarState_delta {B G : Type*} (j : JabrState B G)
    (delta : B → ℝ) : (recoveredPolarState j delta).delta = delta := by rfl
@[simp, grind =] theorem recoveredPolarState_pGen {B G : Type*} (j : JabrState B G)
    (delta : B → ℝ) : (recoveredPolarState j delta).pGen = j.pGen := by rfl
@[simp, grind =] theorem recoveredPolarState_qGen {B G : Type*} (j : JabrState B G)
    (delta : B → ℝ) : (recoveredPolarState j delta).qGen = j.qGen := by rfl
@[simp, grind =] theorem recoveredPolarState_pFlow {B G : Type*} (j : JabrState B G)
    (delta : B → ℝ) : (recoveredPolarState j delta).pFlow = j.pFlow := by rfl
@[simp, grind =] theorem recoveredPolarState_qFlow {B G : Type*} (j : JabrState B G)
    (delta : B → ℝ) : (recoveredPolarState j delta).qFlow = j.qFlow := by rfl

private lemma cos_eq_of_coe_addCircle_eq {x y : ℝ}
    (h : (x : AddCircle (2 * Real.pi)) = (y : AddCircle (2 * Real.pi))) :
    Real.cos x = Real.cos y := by
  simpa only [Real.cos_periodic.lift_coe] using congrArg Real.cos_periodic.lift h

private lemma sin_eq_of_coe_addCircle_eq {x y : ℝ}
    (h : (x : AddCircle (2 * Real.pi)) = (y : AddCircle (2 * Real.pi))) :
    Real.sin x = Real.sin y := by
  simpa only [Real.sin_periodic.lift_coe] using congrArg Real.sin_periodic.lift h

private lemma recoveredPolarState_feasible_of_real_potential {B G : Type*}
    {net : ACOPFNetwork B G} {j : JabrState B G} (hj : IsJabrEqFeasible net j)
    (heta : ∀ k m : B, net.graph.Adj k m → 0 ≤ net.eta k m ∧ net.eta k m < Real.pi / 2)
    (hexact : ∀ k m : B, net.graph.Adj k m →
      net.thetaMin k m ≤ -net.eta k m ∧ net.eta k m ≤ net.thetaMax k m)
    {delta : B → ℝ}
    (hδ : ∀ k m : B, net.graph.Adj k m → delta k - delta m = recoveredEdgeAngle j k m) :
    IsPolarACOPFFeasible net (recoveredPolarState j delta) ∧
      net.projectJabr (recoveredPolarState j delta).toJabrState = net.projectJabr j := by
  rw [isJabrEqFeasible_iff] at hj
  have hsq (k : B) : (Real.sqrt (j.cDiag k)) ^ 2 = j.cDiag k := Real.sq_sqrt (hj.1.cDiag_nonneg k)
  rw [isPolarACOPFFeasible_iff]
  refine ⟨⟨⟨fun _ ↦ Real.sqrt_nonneg _, ?_, ?_,
    fun k m hadj ↦ ?_, fun k m hadj ↦ ?_, ?_, ?_,
    fun k ↦ by simpa [hsq k] using hj.1.cDiag_bounds k, ?_⟩,
    fun k m hadj ↦ ?_⟩, ?_⟩
  · simpa only [recoveredPolarState_pFlow, recoveredPolarState_pGen] using hj.1.active_balance
  · simpa only [recoveredPolarState_qFlow, recoveredPolarState_qGen] using hj.1.reactive_balance
  · simp only [recoveredPolarState_pFlow, recoveredPolarState_vMag, recoveredPolarState_delta,
      hsq k, hδ k m hadj, hj.1.active_flow k m hadj,
      ← ((isJabrEqFeasible_iff net j).mpr hj).sqrt_mul_cos_recoveredEdgeAngle hadj,
      ← ((isJabrEqFeasible_iff net j).mpr hj).sqrt_mul_sin_recoveredEdgeAngle hadj]; ring
  · simp only [recoveredPolarState_qFlow, recoveredPolarState_vMag, recoveredPolarState_delta,
      hsq k, hδ k m hadj, hj.1.reactive_flow k m hadj,
      ← ((isJabrEqFeasible_iff net j).mpr hj).sqrt_mul_cos_recoveredEdgeAngle hadj,
      ← ((isJabrEqFeasible_iff net j).mpr hj).sqrt_mul_sin_recoveredEdgeAngle hadj]; ring
  · simpa only [recoveredPolarState_pGen] using hj.1.pGen_bounds
  · simpa only [recoveredPolarState_qGen] using hj.1.qGen_bounds
  · simpa only [recoveredPolarState_pFlow, recoveredPolarState_qFlow] using hj.1.thermal_limit
  · have hb :=
      ((isJabrEqFeasible_iff net j).mpr hj).recoveredEdgeAngle_bounds hadj (heta k m hadj)
    have hx := hexact k m hadj
    rw [recoveredPolarState_delta, hδ k m hadj]
    exact ⟨hx.1.trans hb.1, hb.2.trans hx.2⟩
  · rw [ACOPFNetwork.projectJabr_eq_iff]
    refine ⟨fun k ↦ by simp only [PolarState.toJabrState_cDiag, recoveredPolarState_vMag, hsq k],
      fun _ ↦ by simp only [PolarState.toJabrState_pGen, recoveredPolarState_pGen],
      fun _ ↦ by simp only [PolarState.toJabrState_qGen, recoveredPolarState_qGen],
      fun k m hadj ↦ ?_⟩
    simp only [PolarState.toJabrState_cLine, PolarState.toJabrState_sLine,
      PolarState.toJabrState_pFlow, PolarState.toJabrState_qFlow, recoveredPolarState_vMag,
      recoveredPolarState_delta, recoveredPolarState_pFlow, recoveredPolarState_qFlow, hδ k m hadj]
    exact ⟨((isJabrEqFeasible_iff net j).mpr hj).sqrt_mul_cos_recoveredEdgeAngle hadj,
      ((isJabrEqFeasible_iff net j).mpr hj).sqrt_mul_sin_recoveredEdgeAngle hadj,
      trivial, trivial⟩

/-- **Exactness of the Jabr equality ACOPF relaxation on multisource radial forests**: on any
acyclic network (`net.graph.IsAcyclic`) with `0 ≤ η < π / 2` and `[thetaMin, thetaMax] ⊇ [-η, η]`,
every Jabr-equality feasible solution lifts to a polar ACOPF feasible solution matching all
network variables and cost. -/
theorem isAcyclic_jabrEq_exact {B G : Type*} {net : ACOPFNetwork B G}
    (hacyc : net.graph.IsAcyclic)
    (heta : ∀ k m : B, net.graph.Adj k m → 0 ≤ net.eta k m ∧ net.eta k m < Real.pi / 2)
    (hexact : ∀ k m : B, net.graph.Adj k m →
      net.thetaMin k m ≤ -net.eta k m ∧ net.eta k m ≤ net.thetaMax k m)
    {j : JabrState B G} (hj : IsJabrEqFeasible net j) :
    ∃ s : PolarState B G, IsPolarACOPFFeasible net s ∧
      net.projectJabr s.toJabrState = net.projectJabr j ∧
      polarObjective net s = jabrObjective net j := by
  obtain ⟨delta, hδ⟩ := exists_nodalPotential_of_isAcyclic hacyc
    (fun _ _ hadj ↦ hj.recoveredEdgeAngle_skew hadj)
  obtain ⟨hfeas, hproj⟩ := recoveredPolarState_feasible_of_real_potential hj heta hexact hδ
  exact ⟨recoveredPolarState j delta, hfeas, hproj,
    by rw [polarObjective_apply, jabrObjective_apply, recoveredPolarState_pGen]⟩

/-- **Exactness of the Jabr equality ACOPF relaxation on radial trees with a reference bus**. -/
theorem isTree_jabrEq_exact {B G : Type*} {net : ACOPFNetwork B G}
    (htree : net.graph.IsTree) (r : B)
    (heta : ∀ k m : B, net.graph.Adj k m → 0 ≤ net.eta k m ∧ net.eta k m < Real.pi / 2)
    (hexact : ∀ k m : B, net.graph.Adj k m →
      net.thetaMin k m ≤ -net.eta k m ∧ net.eta k m ≤ net.thetaMax k m)
    {j : JabrState B G} (hj : IsJabrEqFeasible net j) :
    ∃ s : PolarState B G, s.delta r = 0 ∧ IsPolarACOPFFeasible net s ∧
      net.projectJabr s.toJabrState = net.projectJabr j ∧
      polarObjective net s = jabrObjective net j := by
  obtain ⟨delta, ⟨hδr, hδ⟩, _⟩ := existsUnique_nodalPotential_of_isTree htree r
    (fun _ _ hadj ↦ hj.recoveredEdgeAngle_skew hadj)
  obtain ⟨hfeas, hproj⟩ := recoveredPolarState_feasible_of_real_potential hj heta hexact hδ
  exact ⟨recoveredPolarState j delta, hδr, hfeas, hproj,
    by rw [polarObjective_apply, jabrObjective_apply, recoveredPolarState_pGen]⟩

/-- **Global optimality exactness on multisource radial forests** under symmetric angle limits
`thetaMin = -η`, `thetaMax = η` (`0 ≤ η < π / 2`). -/
theorem isAcyclic_jabrEq_isMinOn_exact {B G : Type*} {net : ACOPFNetwork B G}
    (hacyc : net.graph.IsAcyclic)
    (heta : ∀ k m : B, net.graph.Adj k m → 0 ≤ net.eta k m ∧ net.eta k m < Real.pi / 2)
    (hsym : ∀ k m : B, net.graph.Adj k m →
      net.thetaMin k m = -net.eta k m ∧ net.thetaMax k m = net.eta k m)
    {j : JabrState B G} (hj : IsJabrEqFeasible net j)
    (hmin : IsMinOn (jabrObjective net) {j' | IsJabrEqFeasible net j'} j) :
    ∃ s : PolarState B G, IsPolarACOPFFeasible net s ∧
      net.projectJabr s.toJabrState = net.projectJabr j ∧
      polarObjective net s = jabrObjective net j ∧
      IsMinOn (polarObjective net) {s' | IsPolarACOPFFeasible net s'} s := by
  obtain ⟨s, hs, hproj, hobj⟩ := isAcyclic_jabrEq_exact hacyc heta
    (fun k m h ↦ ⟨(hsym k m h).1.le, (hsym k m h).2.symm.le⟩) hj
  refine ⟨s, hs, hproj, hobj, fun s' hs' ↦ ?_⟩
  change polarObjective net s ≤ polarObjective net s'
  rw [hobj, ← jabrObjective_toJabrState net s']
  exact hmin (hs'.isJabrEqFeasible heta
    (fun k m h ↦ ⟨(hsym k m h).1.symm.le, (hsym k m h).2.le⟩))

/-- **Global optimality exactness on radial trees with reference bus `r`** under symmetric angle
limits `thetaMin = -η`, `thetaMax = η` (`0 ≤ η < π / 2`). -/
theorem isTree_jabrEq_isMinOn_exact {B G : Type*} {net : ACOPFNetwork B G}
    (htree : net.graph.IsTree) (r : B)
    (heta : ∀ k m : B, net.graph.Adj k m → 0 ≤ net.eta k m ∧ net.eta k m < Real.pi / 2)
    (hsym : ∀ k m : B, net.graph.Adj k m →
      net.thetaMin k m = -net.eta k m ∧ net.thetaMax k m = net.eta k m)
    {j : JabrState B G} (hj : IsJabrEqFeasible net j)
    (hmin : IsMinOn (jabrObjective net) {j' | IsJabrEqFeasible net j'} j) :
    ∃ s : PolarState B G, s.delta r = 0 ∧ IsPolarACOPFFeasible net s ∧
      net.projectJabr s.toJabrState = net.projectJabr j ∧
      polarObjective net s = jabrObjective net j ∧
      IsMinOn (polarObjective net) {s' | IsPolarACOPFFeasible net s'} s := by
  obtain ⟨s, hr, hs, hproj, hobj⟩ := isTree_jabrEq_exact htree r heta
    (fun k m h ↦ ⟨(hsym k m h).1.le, (hsym k m h).2.symm.le⟩) hj
  refine ⟨s, hr, hs, hproj, hobj, fun s' hs' ↦ ?_⟩
  change polarObjective net s ≤ polarObjective net s'
  rw [hobj, ← jabrObjective_toJabrState net s']
  exact hmin (hs'.isJabrEqFeasible heta
    (fun k m h ↦ ⟨(hsym k m h).1.symm.le, (hsym k m h).2.le⟩))

/-! ### Meshed Cycle Consistency and Fundamental Cycle-Basis Sufficiency -/

/-- **Sufficiency of modulo-`2π` cycle consistency on arbitrary meshed networks**. -/
theorem exists_polarModTwoPi_of_forall_isCycle_walkAngleSum_eq_zero {B G : Type*}
    {net : ACOPFNetwork B G}
    (heta : ∀ k m : B, net.graph.Adj k m → 0 ≤ net.eta k m ∧ net.eta k m < Real.pi / 2)
    (hexact : ∀ k m : B, net.graph.Adj k m →
      net.thetaMin k m ≤ -net.eta k m ∧ net.eta k m ≤ net.thetaMax k m)
    {j : JabrState B G} (hj : IsJabrEqFeasible net j)
    (hcyc : ∀ (u : B) (c : net.graph.Walk u u), c.IsCycle →
      walkAngleSum (fun x y ↦ (recoveredEdgeAngle j x y : AddCircle (2 * Real.pi))) c = 0) :
    ∃ s : PolarState B G, IsPolarACOPFFeasibleModTwoPi net s ∧
      net.projectJabr s.toJabrState = net.projectJabr j ∧
      polarObjective net s = jabrObjective net j := by
  have hskew : ∀ u v : B, net.graph.Adj u v →
      (recoveredEdgeAngle j v u : AddCircle (2 * Real.pi)) =
        -(recoveredEdgeAngle j u v : AddCircle (2 * Real.pi)) :=
    fun _ _ hadj ↦ by rw [hj.recoveredEdgeAngle_skew hadj, AddCircle.coe_neg]
  obtain ⟨δmod, hδmod⟩ :=
    (exists_nodalPotential_iff_forall_isCycle_walkAngleSum_eq_zero hskew).mpr hcyc
  have hrep : ∀ k : B, ∃ r : ℝ, (r : AddCircle (2 * Real.pi)) = δmod k :=
    fun k ↦ Quotient.exists_rep (δmod k)
  choose delta hdelta using hrep
  have hmod_edge (k m : B) (hadj : net.graph.Adj k m) :
      ((delta k - delta m : ℝ) : AddCircle (2 * Real.pi)) =
        (recoveredEdgeAngle j k m : AddCircle (2 * Real.pi)) := by
    rw [AddCircle.coe_sub, hdelta k, hdelta m, hδmod k m hadj]
  rw [isJabrEqFeasible_iff] at hj
  have hsq (k : B) : (Real.sqrt (j.cDiag k)) ^ 2 = j.cDiag k := Real.sq_sqrt (hj.1.cDiag_nonneg k)
  simp only [isPolarACOPFFeasibleModTwoPi_iff]
  refine ⟨recoveredPolarState j delta,
    ⟨⟨fun _ ↦ Real.sqrt_nonneg _, ?_, ?_,
      fun k m hadj ↦ ?_, fun k m hadj ↦ ?_, ?_, ?_,
      fun k ↦ by simpa [hsq k] using hj.1.cDiag_bounds k, ?_⟩,
      fun k m hadj ↦ ?_⟩,
    ?_, by rw [polarObjective_apply, jabrObjective_apply, recoveredPolarState_pGen]⟩
  · simpa only [recoveredPolarState_pFlow, recoveredPolarState_pGen] using hj.1.active_balance
  · simpa only [recoveredPolarState_qFlow, recoveredPolarState_qGen] using hj.1.reactive_balance
  · simp only [recoveredPolarState_pFlow, recoveredPolarState_vMag, recoveredPolarState_delta,
      hsq k, cos_eq_of_coe_addCircle_eq (hmod_edge k m hadj),
      sin_eq_of_coe_addCircle_eq (hmod_edge k m hadj), hj.1.active_flow k m hadj,
      ← ((isJabrEqFeasible_iff net j).mpr hj).sqrt_mul_cos_recoveredEdgeAngle hadj,
      ← ((isJabrEqFeasible_iff net j).mpr hj).sqrt_mul_sin_recoveredEdgeAngle hadj]; ring
  · simp only [recoveredPolarState_qFlow, recoveredPolarState_vMag, recoveredPolarState_delta,
      hsq k, cos_eq_of_coe_addCircle_eq (hmod_edge k m hadj),
      sin_eq_of_coe_addCircle_eq (hmod_edge k m hadj), hj.1.reactive_flow k m hadj,
      ← ((isJabrEqFeasible_iff net j).mpr hj).sqrt_mul_cos_recoveredEdgeAngle hadj,
      ← ((isJabrEqFeasible_iff net j).mpr hj).sqrt_mul_sin_recoveredEdgeAngle hadj]; ring
  · simpa only [recoveredPolarState_pGen] using hj.1.pGen_bounds
  · simpa only [recoveredPolarState_qGen] using hj.1.qGen_bounds
  · simpa only [recoveredPolarState_pFlow, recoveredPolarState_qFlow] using hj.1.thermal_limit
  · have hb :=
      ((isJabrEqFeasible_iff net j).mpr hj).recoveredEdgeAngle_bounds hadj (heta k m hadj)
    have hx := hexact k m hadj
    exact ⟨recoveredEdgeAngle j k m, ⟨hx.1.trans hb.1, hb.2.trans hx.2⟩,
      by simpa only [recoveredPolarState_delta] using hmod_edge k m hadj⟩
  · rw [ACOPFNetwork.projectJabr_eq_iff]
    refine ⟨fun k ↦ by simp only [PolarState.toJabrState_cDiag, recoveredPolarState_vMag, hsq k],
      fun _ ↦ by simp only [PolarState.toJabrState_pGen, recoveredPolarState_pGen],
      fun _ ↦ by simp only [PolarState.toJabrState_qGen, recoveredPolarState_qGen],
      fun k m hadj ↦ ?_⟩
    simp only [PolarState.toJabrState_cLine, PolarState.toJabrState_sLine,
      PolarState.toJabrState_pFlow, PolarState.toJabrState_qFlow, recoveredPolarState_vMag,
      recoveredPolarState_delta, recoveredPolarState_pFlow, recoveredPolarState_qFlow,
      cos_eq_of_coe_addCircle_eq (hmod_edge k m hadj),
      sin_eq_of_coe_addCircle_eq (hmod_edge k m hadj)]
    exact ⟨((isJabrEqFeasible_iff net j).mpr hj).sqrt_mul_cos_recoveredEdgeAngle hadj,
      ((isJabrEqFeasible_iff net j).mpr hj).sqrt_mul_sin_recoveredEdgeAngle hadj, trivial, trivial⟩

/-- **Exact cycle-consistency characterization on meshed networks with nonzero bus voltages**. -/
theorem exists_polarModTwoPi_iff_forall_isCycle_walkAngleSum_eq_zero {B G : Type*}
    {net : ACOPFNetwork B G}
    (heta : ∀ k m : B, net.graph.Adj k m → 0 ≤ net.eta k m ∧ net.eta k m < Real.pi / 2)
    (hexact : ∀ k m : B, net.graph.Adj k m →
      net.thetaMin k m ≤ -net.eta k m ∧ net.eta k m ≤ net.thetaMax k m)
    {j : JabrState B G} (hj : IsJabrEqFeasible net j) (hpos : ∀ k : B, 0 < j.cDiag k) :
    (∃ s : PolarState B G, IsPolarACOPFFeasibleModTwoPi net s ∧
      net.projectJabr s.toJabrState = net.projectJabr j) ↔
      ∀ (u : B) (c : net.graph.Walk u u), c.IsCycle →
        walkAngleSum (fun x y ↦ (recoveredEdgeAngle j x y : AddCircle (2 * Real.pi))) c = 0 := by
  refine ⟨fun ⟨s, hs, hproj⟩ u c _ ↦ ?_, fun hcyc ↦ ?_⟩
  · rw [ACOPFNetwork.projectJabr_eq_iff] at hproj
    rw [isPolarACOPFFeasibleModTwoPi_iff] at hs
    obtain ⟨hd, -, -, hl⟩ := hproj
    have hedge (k m : B) (hadj : net.graph.Adj k m) :
        (recoveredEdgeAngle j k m : AddCircle (2 * Real.pi)) =
          (s.delta k : AddCircle (2 * Real.pi)) - (s.delta m : AddCircle (2 * Real.pi)) := by
      obtain ⟨hc_eq, hs_eq, -, -⟩ := hl k m hadj
      have hv_pos (b : B) : 0 < s.vMag b := lt_of_le_of_ne (hs.1.vMag_nonneg b) fun h0 ↦
        (hpos b).ne' (by rw [← hd b, PolarState.toJabrState_cDiag, ← h0, zero_pow two_ne_zero])
      have hvm_pos : 0 < s.vMag k * s.vMag m := mul_pos (hv_pos k) (hv_pos m)
      have hsq_k : Real.sqrt (j.cDiag k) = s.vMag k := by
        rw [← hd k, PolarState.toJabrState_cDiag, Real.sqrt_sq (hs.1.vMag_nonneg k)]
      have hsq_m : Real.sqrt (j.cDiag m) = s.vMag m := by
        rw [← hd m, PolarState.toJabrState_cDiag, Real.sqrt_sq (hs.1.vMag_nonneg m)]
      have hcos_eq : Real.cos (s.delta k - s.delta m) = Real.cos (recoveredEdgeAngle j k m) := by
        apply mul_left_cancel₀ hvm_pos.ne'
        calc s.vMag k * s.vMag m * Real.cos (s.delta k - s.delta m)
            = j.cLine k m := by rw [← hc_eq, PolarState.toJabrState_cLine]
          _ = Real.sqrt (j.cDiag k) * Real.sqrt (j.cDiag m) *
                Real.cos (recoveredEdgeAngle j k m) :=
              (hj.sqrt_mul_cos_recoveredEdgeAngle hadj).symm
          _ = s.vMag k * s.vMag m * Real.cos (recoveredEdgeAngle j k m) := by rw [hsq_k, hsq_m]
      have hsin_eq : Real.sin (s.delta k - s.delta m) = Real.sin (recoveredEdgeAngle j k m) := by
        apply mul_left_cancel₀ hvm_pos.ne'
        calc s.vMag k * s.vMag m * Real.sin (s.delta k - s.delta m)
            = j.sLine k m := by rw [← hs_eq, PolarState.toJabrState_sLine]
          _ = Real.sqrt (j.cDiag k) * Real.sqrt (j.cDiag m) *
                Real.sin (recoveredEdgeAngle j k m) :=
              (hj.sqrt_mul_sin_recoveredEdgeAngle hadj).symm
          _ = s.vMag k * s.vMag m * Real.sin (recoveredEdgeAngle j k m) := by rw [hsq_k, hsq_m]
      have hcos_one : Real.cos ((s.delta k - s.delta m) - recoveredEdgeAngle j k m) = 1 := by
        rw [Real.cos_sub, hcos_eq, hsin_eq, ← sq, ← sq, Real.cos_sq_add_sin_sq]
      have hsub0 : (((s.delta k - s.delta m) - recoveredEdgeAngle j k m : ℝ) :
          AddCircle (2 * Real.pi)) = 0 := by
        rw [AddCircle.coe_eq_zero_iff]
        simpa [zsmul_eq_mul, eq_comm] using (Real.cos_eq_one_iff _).mp hcos_one
      rw [AddCircle.coe_sub, sub_eq_zero] at hsub0
      rw [← hsub0, AddCircle.coe_sub]
    have hcongr : ∀ {x y : B} (p : net.graph.Walk x y),
        walkAngleSum (fun a b ↦ (recoveredEdgeAngle j a b : AddCircle (2 * Real.pi))) p =
          walkAngleSum (fun a b ↦ (s.delta a : AddCircle (2 * Real.pi)) -
            (s.delta b : AddCircle (2 * Real.pi))) p := by
      intro x y p; induction p with
      | nil => rfl
      | @cons a b _ hadj p ih => rw [walkAngleSum_cons, walkAngleSum_cons, ih, hedge b a hadj.symm]
    rw [hcongr c, walkAngleSum_potential, sub_self]
  · obtain ⟨s, hs, hproj, -⟩ :=
      exists_polarModTwoPi_of_forall_isCycle_walkAngleSum_eq_zero heta hexact hj hcyc
    exact ⟨s, hs, hproj⟩

/-- **Meshed optimality exactness under modulo-`2π` cycle consistency** and symmetric angle
limits `thetaMin = -η`, `thetaMax = η` (`0 ≤ η < π / 2`). -/
theorem jabrEq_isMinOn_exact_of_forall_isCycle_walkAngleSum_eq_zero {B G : Type*}
    {net : ACOPFNetwork B G}
    (heta : ∀ k m : B, net.graph.Adj k m → 0 ≤ net.eta k m ∧ net.eta k m < Real.pi / 2)
    (hsym : ∀ k m : B, net.graph.Adj k m →
      net.thetaMin k m = -net.eta k m ∧ net.thetaMax k m = net.eta k m)
    {j : JabrState B G} (hj : IsJabrEqFeasible net j)
    (hmin : IsMinOn (jabrObjective net) {j' | IsJabrEqFeasible net j'} j)
    (hcyc : ∀ (u : B) (c : net.graph.Walk u u), c.IsCycle →
      walkAngleSum (fun x y ↦ (recoveredEdgeAngle j x y : AddCircle (2 * Real.pi))) c = 0) :
    ∃ s : PolarState B G, IsPolarACOPFFeasibleModTwoPi net s ∧
      net.projectJabr s.toJabrState = net.projectJabr j ∧
      polarObjective net s = jabrObjective net j ∧
      IsMinOn (polarObjective net) {s' | IsPolarACOPFFeasibleModTwoPi net s'} s := by
  obtain ⟨s, hs, hproj, hobj⟩ :=
    exists_polarModTwoPi_of_forall_isCycle_walkAngleSum_eq_zero heta
      (fun k m h ↦ ⟨(hsym k m h).1.le, (hsym k m h).2.symm.le⟩) hj hcyc
  refine ⟨s, hs, hproj, hobj, fun s' hs' ↦ ?_⟩
  change polarObjective net s ≤ polarObjective net s'
  rw [hobj, ← jabrObjective_toJabrState net s']
  exact hmin (hs'.isJabrEqFeasible heta
    (fun k m h ↦ ⟨(hsym k m h).1.symm.le, (hsym k m h).2.le⟩))

/-- **Strict real-angle meshed exactness** when `recoveredEdgeAngle` vanishes in `ℝ` around every
cycle, `0 ≤ η < π / 2`, and `[thetaMin, thetaMax] ⊇ [-η, η]`. -/
theorem exists_polar_of_forall_isCycle_real_walkAngleSum_eq_zero {B G : Type*}
    {net : ACOPFNetwork B G}
    (heta : ∀ k m : B, net.graph.Adj k m → 0 ≤ net.eta k m ∧ net.eta k m < Real.pi / 2)
    (hexact : ∀ k m : B, net.graph.Adj k m →
      net.thetaMin k m ≤ -net.eta k m ∧ net.eta k m ≤ net.thetaMax k m)
    {j : JabrState B G} (hj : IsJabrEqFeasible net j)
    (hcyc : ∀ (u : B) (c : net.graph.Walk u u), c.IsCycle →
      walkAngleSum (recoveredEdgeAngle j) c = 0) :
    ∃ s : PolarState B G, IsPolarACOPFFeasible net s ∧
      net.projectJabr s.toJabrState = net.projectJabr j ∧
      polarObjective net s = jabrObjective net j := by
  obtain ⟨delta, hδ⟩ := (exists_nodalPotential_iff_forall_isCycle_walkAngleSum_eq_zero
    (fun _ _ hadj ↦ hj.recoveredEdgeAngle_skew hadj)).mpr hcyc
  obtain ⟨hfeas, hproj⟩ := recoveredPolarState_feasible_of_real_potential hj heta hexact hδ
  exact ⟨recoveredPolarState j delta, hfeas, hproj,
    by rw [polarObjective_apply, jabrObjective_apply, recoveredPolarState_pGen]⟩

/-- **Cycle-basis characterization of meshed Jabr equality exactness**: relative to any spanning
tree `T ≤ net.graph` (`hT : T.IsTree`), polar recovery modulo `2π` holds iff the modulo-`2π` walk
angle sum vanishes on one fundamental cycle per co-tree chord edge. -/
theorem exists_polarModTwoPi_iff_forall_fundamentalCycle_walkAngleSum_eq_zero {B G : Type*}
    {net : ACOPFNetwork B G} {T : SimpleGraph B} (hTG : T ≤ net.graph) (hT : T.IsTree)
    (heta : ∀ k m : B, net.graph.Adj k m → 0 ≤ net.eta k m ∧ net.eta k m < Real.pi / 2)
    (hexact : ∀ k m : B, net.graph.Adj k m →
      net.thetaMin k m ≤ -net.eta k m ∧ net.eta k m ≤ net.thetaMax k m)
    {j : JabrState B G} (hj : IsJabrEqFeasible net j) (hpos : ∀ k : B, 0 < j.cDiag k) :
    (∃ s : PolarState B G, IsPolarACOPFFeasibleModTwoPi net s ∧
      net.projectJabr s.toJabrState = net.projectJabr j) ↔
      ∀ e ∈ (net.graph.coTree T).edgeSet, ∃ u v : B, s(u, v) = e ∧
        ∃ hc : (net.graph.coTree T).Adj u v,
          walkAngleSum (fun x y ↦ (recoveredEdgeAngle j x y : AddCircle (2 * Real.pi)))
            (net.graph.fundamentalCycle hTG hT hc) = 0 := by
  have hskew : ∀ u v : B, net.graph.Adj u v →
      (recoveredEdgeAngle j v u : AddCircle (2 * Real.pi)) =
        -(recoveredEdgeAngle j u v : AddCircle (2 * Real.pi)) :=
    fun _ _ hadj ↦ by rw [hj.recoveredEdgeAngle_skew hadj, AddCircle.coe_neg]
  exact (exists_polarModTwoPi_iff_forall_isCycle_walkAngleSum_eq_zero heta hexact hj hpos).trans
    (forall_isCycle_walkAngleSum_eq_zero_iff_forall_fundamentalCycle hTG hT hskew)

/-- **Cycle-basis optimality exactness**: on a connected meshed network (`net.graph.Connected`),
every spanning tree `T ≤ net.graph` yields a fundamental cycle basis on which vanishing of the
modulo-`2π` angle sums suffices for global optimality exactness under symmetric angle limits. -/
theorem jabrEq_isMinOn_exact_of_forall_fundamentalCycle_walkAngleSum_eq_zero {B G : Type*}
    {net : ACOPFNetwork B G} {T : SimpleGraph B} (hTG : T ≤ net.graph) (hT : T.IsTree)
    (heta : ∀ k m : B, net.graph.Adj k m → 0 ≤ net.eta k m ∧ net.eta k m < Real.pi / 2)
    (hsym : ∀ k m : B, net.graph.Adj k m →
      net.thetaMin k m = -net.eta k m ∧ net.thetaMax k m = net.eta k m)
    {j : JabrState B G} (hj : IsJabrEqFeasible net j)
    (hmin : IsMinOn (jabrObjective net) {j' | IsJabrEqFeasible net j'} j)
    (hfund : ∀ e ∈ (net.graph.coTree T).edgeSet, ∃ u v : B, s(u, v) = e ∧
      ∃ hc : (net.graph.coTree T).Adj u v,
        walkAngleSum (fun x y ↦ (recoveredEdgeAngle j x y : AddCircle (2 * Real.pi)))
          (net.graph.fundamentalCycle hTG hT hc) = 0) :
    ∃ s : PolarState B G, IsPolarACOPFFeasibleModTwoPi net s ∧
      net.projectJabr s.toJabrState = net.projectJabr j ∧
      polarObjective net s = jabrObjective net j ∧
      IsMinOn (polarObjective net) {s' | IsPolarACOPFFeasibleModTwoPi net s'} s := by
  have hskew : ∀ u v : B, net.graph.Adj u v →
      (recoveredEdgeAngle j v u : AddCircle (2 * Real.pi)) =
        -(recoveredEdgeAngle j u v : AddCircle (2 * Real.pi)) :=
    fun _ _ hadj ↦ by rw [hj.recoveredEdgeAngle_skew hadj, AddCircle.coe_neg]
  exact jabrEq_isMinOn_exact_of_forall_isCycle_walkAngleSum_eq_zero heta hsym hj hmin
    ((forall_isCycle_walkAngleSum_eq_zero_iff_forall_fundamentalCycle hTG hT hskew).mpr hfund)

/-- **Cycle-basis strict real-angle exactness**: vanishing of the real walk angle sums of
`recoveredEdgeAngle j` on one fundamental cycle per co-tree edge of a spanning tree `T ≤ net.graph`
suffices for strict real-angle polar recovery. -/
theorem exists_polar_of_forall_fundamentalCycle_real_walkAngleSum_eq_zero {B G : Type*}
    {net : ACOPFNetwork B G} {T : SimpleGraph B} (hTG : T ≤ net.graph) (hT : T.IsTree)
    (heta : ∀ k m : B, net.graph.Adj k m → 0 ≤ net.eta k m ∧ net.eta k m < Real.pi / 2)
    (hexact : ∀ k m : B, net.graph.Adj k m →
      net.thetaMin k m ≤ -net.eta k m ∧ net.eta k m ≤ net.thetaMax k m)
    {j : JabrState B G} (hj : IsJabrEqFeasible net j)
    (hfund : ∀ e ∈ (net.graph.coTree T).edgeSet, ∃ u v : B, s(u, v) = e ∧
      ∃ hc : (net.graph.coTree T).Adj u v,
        walkAngleSum (recoveredEdgeAngle j) (net.graph.fundamentalCycle hTG hT hc) = 0) :
    ∃ s : PolarState B G, IsPolarACOPFFeasible net s ∧
      net.projectJabr s.toJabrState = net.projectJabr j ∧
      polarObjective net s = jabrObjective net j :=
  exists_polar_of_forall_isCycle_real_walkAngleSum_eq_zero heta hexact hj
    ((forall_isCycle_walkAngleSum_eq_zero_iff_forall_fundamentalCycle hTG hT
      (fun _ _ hadj ↦ hj.recoveredEdgeAngle_skew hadj)).mpr hfund)

/-- **Existence of a fundamental cycle basis on any connected ACOPF network** using
`SimpleGraph.Connected.exists_spanning_tree`: enforcing modulo-`2π` cycle consistency on the
associated fundamental cycles suffices for exact polar recovery and optimality. -/
theorem exists_spanningTree_fundamentalCycle_jabrEq_exact {B G : Type*} {net : ACOPFNetwork B G}
    (hconn : net.graph.Connected) :
    ∃ T : SimpleGraph B, ∃ hTG : T ≤ net.graph, ∃ hT : T.IsTree,
      (∀ k m : B, net.graph.Adj k m → 0 ≤ net.eta k m ∧ net.eta k m < Real.pi / 2) →
      (∀ k m : B, net.graph.Adj k m →
        net.thetaMin k m ≤ -net.eta k m ∧ net.eta k m ≤ net.thetaMax k m) →
        ∀ {j : JabrState B G}, IsJabrEqFeasible net j →
        (∀ e ∈ (net.graph.coTree T).edgeSet, ∃ u v : B, s(u, v) = e ∧
          ∃ hc : (net.graph.coTree T).Adj u v,
            walkAngleSum (fun x y ↦ (recoveredEdgeAngle j x y : AddCircle (2 * Real.pi)))
              (net.graph.fundamentalCycle hTG hT hc) = 0) →
        ∃ s : PolarState B G, IsPolarACOPFFeasibleModTwoPi net s ∧
          net.projectJabr s.toJabrState = net.projectJabr j ∧
          polarObjective net s = jabrObjective net j := by
  obtain ⟨T, hTG, hT⟩ := hconn.exists_spanning_tree
  refine ⟨T, hTG, hT, fun heta hexact j hj hfund ↦ ?_⟩
  have hskew : ∀ u v : B, net.graph.Adj u v →
      (recoveredEdgeAngle j v u : AddCircle (2 * Real.pi)) =
        -(recoveredEdgeAngle j u v : AddCircle (2 * Real.pi)) :=
    fun _ _ hadj ↦ by rw [hj.recoveredEdgeAngle_skew hadj, AddCircle.coe_neg]
  exact exists_polarModTwoPi_of_forall_isCycle_walkAngleSum_eq_zero heta hexact hj
    ((forall_isCycle_walkAngleSum_eq_zero_iff_forall_fundamentalCycle hTG hT hskew).mpr hfund)

end Papers.arxiv_2604_00664
