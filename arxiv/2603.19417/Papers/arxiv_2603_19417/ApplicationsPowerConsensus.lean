module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaizhao Sun, Baihao Wu, Kun Yuan, Wotao
   Yin, "Automating Reformulation for Parallel ADMM", arXiv:2603.19417 (v1),
   https://arxiv.org/abs/2603.19417. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2603_19417.EdgeSubdivision
public import Papers.arxiv_2603_19417.MilpNormBounds
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Papers.arxiv_2603_19417.ParallelSplitting

/-!
# Applications: Distributed DC OPF and Decentralized Consensus Optimization

Sections 3.3--3.4 of Sun, Wu, Yuan, and Yin (*Automating Reformulation for Parallel ADMM*,
`arXiv:2603.19417v1`) under standard Lean axioms.

## Main declarations

- DC OPF & Fig. 12: `DcOpfProblem`, `DcOpfZoneVar`, `dcOpf_distributed_isOptimal_iff`,
  `dcOpfToMBP`, `dcOpfToMBP_isFeasible_iff`, `dcOpfToMBP_isOptimal_iff`, `fig12DcOpf`,
  `fig12_zoneCouplingGraph_eq_complete`, `fig12_dcOpf_feasible`.
- Consensus & least squares: `IsConsensusFeasible`, `isConsensusFeasible_iff_const_of_connected`,
  `consensus_isOptimal_iff_of_connected`, `not_consensus_of_not_connected`,
  `isBipartiteWith_trivialConsensus`, `avgDegree_trivialConsensus`,
  `balanceScore_trivialConsensus`, `connected_of_isTree_le`, `leastSquaresObj`,
  `hasGradientAt_leastSquares`, `lipschitzWith_gradient_leastSquares`.

## Source correspondence

- `main.tex` Sec. 3.3 (1060--1176) & Fig. 12 (1082--1135): DC OPF & `dcOpfToMBP`.
- `main.tex` Sec. 3.4 (1218--1240, Table 1): consensus, trivial bipartization, least squares.
-/

public section

namespace Papers.arxiv_2603_19417

open scoped InnerProductSpace Matrix NNReal

/-! ### Section 3.3: Centralized and Distributed DC Optimal Power Flow -/

section DcOpf

/-- Centralized DC OPF data (Eq. (25), `main.tex` lines 1060--1075). -/
structure DcOpfProblem (N G E : Type*) where
  /-- Bus hosting generator $g \in G$. -/ genBus : G → N
  /-- Default source bus $i$ of line $e = (i, j) \in E$. -/ lineSrc : E → N
  /-- Default destination bus $j$ of line $e = (i, j) \in E$. -/ lineDst : E → N
  /-- Line susceptance $B_{ij}$ for $e = (i, j) \in E$. -/ B : E → ℝ
  /-- Active-power demand $P_i^D$ at bus $i \in N$. -/ PD : N → ℝ
  /-- Minimum output $\underline{P}_g$ of generator $g \in G$. -/ Pmin : G → ℝ
  /-- Maximum output $\overline{P}_g$ of generator $g \in G$. -/ Pmax : G → ℝ
  /-- Lower thermal limit $\underline{f}_{ij}$ on line $e \in E$. -/ fmin : E → ℝ
  /-- Upper thermal limit $\overline{f}_{ij}$ on line $e \in E$. -/ fmax : E → ℝ
  /-- Generation cost $c_g(P_g)$ for generator $g \in G$. -/ cost : G → ℝ → ℝ

section Centralized
variable {N G E : Type*} (prob : DcOpfProblem N G E)

/-- Signed outgoing flow contribution of line `e` at bus `i` ($f_{ji} = -f_{ij}$). -/
def DcOpfProblem.signedFlow [DecidableEq N] (f : E → ℝ) (i : N) (e : E) : ℝ :=
  (if prob.lineSrc e = i then f e else 0) - (if prob.lineDst e = i then f e else 0)

/-- Primal feasibility of `(P, θ, f)` in centralized DC OPF Eq. (25). -/
def DcOpfProblem.IsFeasible [Fintype G] [Fintype E] [DecidableEq N]
    (P : G → ℝ) (θ : N → ℝ) (f : E → ℝ) : Prop :=
  (∀ i : N, (∑ g : G, if prob.genBus g = i then P g else 0) - prob.PD i =
      ∑ e : E, prob.signedFlow f i e) ∧
    (∀ e : E, f e = prob.B e * (θ (prob.lineSrc e) - θ (prob.lineDst e))) ∧
    (∀ g : G, prob.Pmin g ≤ P g ∧ P g ≤ prob.Pmax g) ∧
    (∀ e : E, prob.fmin e ≤ f e ∧ f e ≤ prob.fmax e)

theorem DcOpfProblem.isFeasible_iff [Fintype G] [Fintype E] [DecidableEq N]
    (P : G → ℝ) (θ : N → ℝ) (f : E → ℝ) : prob.IsFeasible P θ f ↔
      (∀ i : N, (∑ g : G, if prob.genBus g = i then P g else 0) - prob.PD i =
          ∑ e : E, prob.signedFlow f i e) ∧
        (∀ e : E, f e = prob.B e * (θ (prob.lineSrc e) - θ (prob.lineDst e))) ∧
        (∀ g : G, prob.Pmin g ≤ P g ∧ P g ≤ prob.Pmax g) ∧
        (∀ e : E, prob.fmin e ≤ f e ∧ f e ≤ prob.fmax e) := by rfl

/-- Total generation cost $\sum_{g \in G} c_g(P_g)$ in Eq. (25a). -/
def DcOpfProblem.objective [Fintype G] (P : G → ℝ) : ℝ := ∑ g : G, prob.cost g (P g)
@[simp] theorem DcOpfProblem.objective_apply [Fintype G] (P : G → ℝ) :
    prob.objective P = ∑ g : G, prob.cost g (P g) := by rfl

/-- Global optimality of `(P, θ, f)` for the centralized DC OPF problem. -/
def DcOpfProblem.IsOptimal [Fintype G] [Fintype E] [DecidableEq N]
    (P : G → ℝ) (θ : N → ℝ) (f : E → ℝ) : Prop :=
  prob.IsFeasible P θ f ∧
    ∀ P' θ' f', prob.IsFeasible P' θ' f' → prob.objective P ≤ prob.objective P'
end Centralized

section Distributed
variable {N G E Zone : Type*}

/-- Tie lines $\mathrm{TL}$ with endpoints in distinct zones (`main.tex` lines 1079--1081). -/
def tieLines (prob : DcOpfProblem N G E) (zone : N → Zone) : Set E :=
  { e | zone (prob.lineSrc e) ≠ zone (prob.lineDst e) }
@[simp] theorem mem_tieLines_iff (prob : DcOpfProblem N G E) (zone : N → Zone) (e : E) :
    e ∈ tieLines prob zone ↔ zone (prob.lineSrc e) ≠ zone (prob.lineDst e) := by rfl

/-- Neighboring buses $\mathrm{NB}_p$ outside zone `p` adjacent to zone `p`. -/
def neighborBuses (prob : DcOpfProblem N G E) (zone : N → Zone) (p : Zone) : Set N :=
  { i | zone i ≠ p ∧ ∃ e : E, (prob.lineSrc e = i ∧ zone (prob.lineDst e) = p) ∨
      (prob.lineDst e = i ∧ zone (prob.lineSrc e) = p) }
theorem mem_neighborBuses_iff (prob : DcOpfProblem N G E) (zone : N → Zone)
    (p : Zone) (i : N) : i ∈ neighborBuses prob zone p ↔
      zone i ≠ p ∧ ∃ e : E, (prob.lineSrc e = i ∧ zone (prob.lineDst e) = p) ∨
        (prob.lineDst e = i ∧ zone (prob.lineSrc e) = p) := by rfl

/-- Extended bus set $\overline{Z}_p = Z_p \cup \mathrm{NB}_p$ (`main.tex` line 1141). -/
def zoneClosedBuses (prob : DcOpfProblem N G E) (zone : N → Zone) (p : Zone) : Set N :=
  { i | zone i = p } ∪ neighborBuses prob zone p

/-- Local line set $E_p$ of zone `p` (`main.tex` line 1143). -/
def zoneLines (prob : DcOpfProblem N G E) (zone : N → Zone) (p : Zone) : Set E :=
  { e | zone (prob.lineSrc e) = p ∨ zone (prob.lineDst e) = p }
@[simp] theorem mem_zoneLines_iff (prob : DcOpfProblem N G E) (zone : N → Zone)
    (p : Zone) (e : E) :
    e ∈ zoneLines prob zone p ↔ zone (prob.lineSrc e) = p ∨ zone (prob.lineDst e) = p := by rfl

/-- Decidable membership in `zoneLines prob zone p`. -/
instance instDecidableMemZoneLines [DecidableEq Zone] (prob : DcOpfProblem N G E)
    (zone : N → Zone) (p : Zone) (e : E) : Decidable (e ∈ zoneLines prob zone p) :=
  decidable_of_iff' _ (mem_zoneLines_iff prob zone p e)

private lemma lineSrc_mem_zoneClosedBuses {prob : DcOpfProblem N G E} {zone : N → Zone}
    {p : Zone} {e : E} (he : e ∈ zoneLines prob zone p) :
    prob.lineSrc e ∈ zoneClosedBuses prob zone p := by
  by_cases h : zone (prob.lineSrc e) = p <;> [exact Or.inl h;
    exact Or.inr ⟨h, e, Or.inl ⟨rfl, ((mem_zoneLines_iff _ _ _ _).mp he).resolve_left h⟩⟩]

private lemma lineDst_mem_zoneClosedBuses {prob : DcOpfProblem N G E} {zone : N → Zone}
    {p : Zone} {e : E} (he : e ∈ zoneLines prob zone p) :
    prob.lineDst e ∈ zoneClosedBuses prob zone p := by
  by_cases h : zone (prob.lineDst e) = p <;> [exact Or.inl h;
    exact Or.inr ⟨h, e, Or.inr ⟨rfl, ((mem_zoneLines_iff _ _ _ _).mp he).resolve_right h⟩⟩]

/-- Local decision vector $x_p = (\{P_g^p\}, \{\theta_i^p\}, \{f_{ij}^p\})$ of zone `p`. -/
@[ext]
structure DcOpfZoneVar (prob : DcOpfProblem N G E) (zone : N → Zone) (p : Zone) where
  /-- Local generator outputs. -/ genPower : { g : G // zone (prob.genBus g) = p } → ℝ
  /-- Local bus voltage angles. -/ angle : { i : N // i ∈ zoneClosedBuses prob zone p } → ℝ
  /-- Local line flows. -/ flow : { e : E // e ∈ zoneLines prob zone p } → ℝ

/-- Componentwise additive commutative group structure on `DcOpfZoneVar prob zone p`. -/
noncomputable instance instAddCommGroupDcOpfZoneVar (prob : DcOpfProblem N G E)
    (zone : N → Zone) (p : Zone) : AddCommGroup (DcOpfZoneVar prob zone p) :=
  Equiv.addCommGroup ⟨fun x ↦ (x.genPower, x.angle, x.flow), fun t ↦ ⟨t.1, t.2.1, t.2.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Componentwise real vector-space structure on `DcOpfZoneVar prob zone p`. -/
noncomputable instance instModuleDcOpfZoneVar (prob : DcOpfProblem N G E)
    (zone : N → Zone) (p : Zone) : Module ℝ (DcOpfZoneVar prob zone p) :=
  AddEquiv.module ℝ ⟨⟨fun x ↦ (x.genPower, x.angle, x.flow), fun t ↦ ⟨t.1, t.2.1, t.2.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

/-- Tie-line consensus equations Eq. (28b)--Eq. (28d). -/
def IsTieConsensus (prob : DcOpfProblem N G E) (zone : N → Zone)
    (x : ∀ p : Zone, DcOpfZoneVar prob zone p) : Prop :=
  ∀ e : E, ∀ he : e ∈ tieLines prob zone,
    (x (zone (prob.lineSrc e))).angle ⟨prob.lineSrc e, Or.inl rfl⟩ =
      (x (zone (prob.lineDst e))).angle
        ⟨prob.lineSrc e, Or.inr ⟨(mem_tieLines_iff _ _ _).mp he, e, Or.inl ⟨rfl, rfl⟩⟩⟩ ∧
    (x (zone (prob.lineSrc e))).angle
        ⟨prob.lineDst e, Or.inr ⟨((mem_tieLines_iff _ _ _).mp he).symm, e, Or.inr ⟨rfl, rfl⟩⟩⟩ =
      (x (zone (prob.lineDst e))).angle ⟨prob.lineDst e, Or.inl rfl⟩ ∧
    (x (zone (prob.lineSrc e))).flow ⟨e, (mem_zoneLines_iff _ _ _ _).mpr (Or.inl rfl)⟩ =
      (x (zone (prob.lineDst e))).flow ⟨e, (mem_zoneLines_iff _ _ _ _).mpr (Or.inr rfl)⟩

/-- Canonical lift of centralized variables `(P, θ, f)` to `DcOpfZoneVar`. -/
def dcOpfZoneLift (prob : DcOpfProblem N G E) (zone : N → Zone)
    (P : G → ℝ) (θ : N → ℝ) (f : E → ℝ) (p : Zone) : DcOpfZoneVar prob zone p where
  genPower g := P g.1; angle i := θ i.1; flow e := f e.1

/-- Centralized projection `(P, θ, f)` extracted from a distributed zone profile `x`. -/
def dcOpfProject (prob : DcOpfProblem N G E) (zone : N → Zone)
    (x : ∀ p : Zone, DcOpfZoneVar prob zone p) : (G → ℝ) × (N → ℝ) × (E → ℝ) :=
  (fun g ↦ (x (zone (prob.genBus g))).genPower ⟨g, rfl⟩,
   fun i ↦ (x (zone i)).angle ⟨i, Or.inl rfl⟩,
   fun e ↦ (x (zone (prob.lineSrc e))).flow ⟨e, (mem_zoneLines_iff _ _ _ _).mpr (Or.inl rfl)⟩)

/-- Under tie-line consensus, `x` equals the lift of `dcOpfProject prob zone x`. -/
theorem eq_dcOpfZoneLift_of_isTieConsensus {prob : DcOpfProblem N G E} {zone : N → Zone}
    {x : ∀ p : Zone, DcOpfZoneVar prob zone p} (hcons : IsTieConsensus prob zone x) :
    let proj := dcOpfProject prob zone x
    x = dcOpfZoneLift prob zone proj.1 proj.2.1 proj.2.2 := by
  funext p; apply DcOpfZoneVar.ext
  · funext ⟨g, hg⟩; subst hg; rfl
  · funext ⟨i, hi⟩; rcases hi with hi | ⟨hne, e₀, ⟨rfl, hd⟩ | ⟨rfl, hs⟩⟩
    · subst hi; rfl
    · cases hd; exact (hcons e₀ ((mem_tieLines_iff _ _ _).mpr hne)).1.symm
    · cases hs; exact (hcons e₀ ((mem_tieLines_iff _ _ _).mpr hne.symm)).2.1
  · funext ⟨e, he⟩; rcases (mem_zoneLines_iff _ _ _ _).mp he with hs | hd
    · subst hs; rfl
    · by_cases hs : zone (prob.lineSrc e) = p
      · subst hs; rfl
      · cases hd; exact (hcons e ((mem_tieLines_iff _ _ _).mpr hs)).2.2.symm

/-- Zone-level coupling graph on `Zone` induced by tie lines connecting distinct zones. -/
def zoneCouplingGraph (prob : DcOpfProblem N G E) (zone : N → Zone) : SimpleGraph Zone where
  Adj p q := p ≠ q ∧ ∃ e : E, (zone (prob.lineSrc e) = p ∧ zone (prob.lineDst e) = q) ∨
      (zone (prob.lineDst e) = p ∧ zone (prob.lineSrc e) = q)
  symm := ⟨fun {_ _} ⟨hne, e, h⟩ ↦
    ⟨hne.symm, e, h.elim (fun h1 ↦ Or.inr ⟨h1.2, h1.1⟩) (fun h2 ↦ Or.inl ⟨h2.2, h2.1⟩)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Separable distributed objective $\sum_p \sum_{g \in G_i,\, i \in Z_p} c_g(P_g^p)$. -/
def DcOpfProblem.distributedObjective (prob : DcOpfProblem N G E) [Fintype G] [Fintype Zone]
    [DecidableEq Zone] (zone : N → Zone) (x : ∀ p : Zone, DcOpfZoneVar prob zone p) : ℝ :=
  ∑ p : Zone, ∑ g : G,
    if h : zone (prob.genBus g) = p then prob.cost g ((x p).genPower ⟨g, h⟩) else 0

/-- Exact objective preservation under `dcOpfZoneLift`. -/
theorem dcOpfZoneLift_distributedObjective (prob : DcOpfProblem N G E) [Fintype G]
    [Fintype Zone] [DecidableEq Zone] (zone : N → Zone) (P : G → ℝ) (θ : N → ℝ) (f : E → ℝ) :
    prob.distributedObjective zone (dcOpfZoneLift prob zone P θ f) = prob.objective P := by
  classical
  rw [DcOpfProblem.distributedObjective, prob.objective_apply, Finset.sum_comm]
  exact Finset.sum_congr rfl fun g _ ↦ by simp [dcOpfZoneLift]

private noncomputable def tieConsensusLinearMap (prob : DcOpfProblem N G E) [DecidableEq Zone]
    (zone : N → Zone) (e : { e : E // e ∈ tieLines prob zone }) (p : Zone) :
    DcOpfZoneVar prob zone p →ₗ[ℝ] ℝ × ℝ × ℝ :=
  if h1 : zone (prob.lineSrc e.1) = p then
    { toFun := fun xp ↦ (xp.angle ⟨prob.lineSrc e.1, Or.inl h1⟩,
        xp.angle ⟨prob.lineDst e.1,
          Or.inr ⟨(h1 ▸ (mem_tieLines_iff prob zone e.1).mp e.2).symm, e.1, Or.inr ⟨rfl, h1⟩⟩⟩,
        xp.flow ⟨e.1, (mem_zoneLines_iff _ _ _ _).mpr (Or.inl h1)⟩)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  else if h2 : zone (prob.lineDst e.1) = p then
    -{ toFun := fun xp ↦ (xp.angle ⟨prob.lineSrc e.1,
          Or.inr ⟨h2 ▸ (mem_tieLines_iff prob zone e.1).mp e.2, e.1, Or.inl ⟨rfl, h2⟩⟩⟩,
        xp.angle ⟨prob.lineDst e.1, Or.inl h2⟩,
        xp.flow ⟨e.1, (mem_zoneLines_iff _ _ _ _).mpr (Or.inr h2)⟩)
       map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  else 0

section WithFiniteZone
variable (prob : DcOpfProblem N G E) [Fintype G] [Fintype E] [DecidableEq N] [DecidableEq Zone]
  (zone : N → Zone)

/-- Local constraint set $X_p$ (Eq. (28e), `main.tex` lines 1147--1153),
enforcing DC flow and thermal limits on $E \cap (Z_p \times (Z_p \cup \mathrm{NB}_p))$. -/
def DcOpfProblem.IsZoneFeasible (p : Zone) (xp : DcOpfZoneVar prob zone p) : Prop :=
  (∀ i : N, zone i = p →
    (∑ g : G, if h : zone (prob.genBus g) = p then
        if prob.genBus g = i then xp.genPower ⟨g, h⟩ else 0 else 0) - prob.PD i =
      ∑ e : E, if he : e ∈ zoneLines prob zone p then
        (if prob.lineSrc e = i then xp.flow ⟨e, he⟩ else 0) -
          (if prob.lineDst e = i then xp.flow ⟨e, he⟩ else 0) else 0) ∧
  (∀ g : { g : G // zone (prob.genBus g) = p },
    prob.Pmin g.1 ≤ xp.genPower g ∧ xp.genPower g ≤ prob.Pmax g.1) ∧
  (∀ e : { e : E // e ∈ zoneLines prob zone p }, zone (prob.lineSrc e.1) = p →
    xp.flow e = prob.B e.1 *
      (xp.angle ⟨prob.lineSrc e.1, lineSrc_mem_zoneClosedBuses e.2⟩ -
       xp.angle ⟨prob.lineDst e.1, lineDst_mem_zoneClosedBuses e.2⟩) ∧
    prob.fmin e.1 ≤ xp.flow e ∧ xp.flow e ≤ prob.fmax e.1)

/-- Full primal feasibility of the distributed DC OPF Eq. (28). -/
def DcOpfProblem.IsDistributedFeasible (x : ∀ p : Zone, DcOpfZoneVar prob zone p) : Prop :=
  IsTieConsensus prob zone x ∧ ∀ p : Zone, prob.IsZoneFeasible zone p (x p)

/-- Exact feasibility equivalence between Eq. (25) and
Eq. (28). -/
theorem dcOpfZoneLift_isDistributedFeasible_iff (P : G → ℝ) (θ : N → ℝ) (f : E → ℝ) :
    prob.IsDistributedFeasible zone (dcOpfZoneLift prob zone P θ f) ↔ prob.IsFeasible P θ f := by
  have hgs (p : Zone) (i : N) (hi : zone i = p) : (∑ g : G, if h : zone (prob.genBus g) = p then
        if prob.genBus g = i then P g else 0 else 0) =
      ∑ g : G, if prob.genBus g = i then P g else 0 :=
    Finset.sum_congr rfl fun g _ ↦ by by_cases hg : prob.genBus g = i <;> simp [hg, hi]
  have hes (p : Zone) (i : N) (hi : zone i = p) : (∑ e : E, if he : e ∈ zoneLines prob zone p
        then (if prob.lineSrc e = i then f e else 0) - (if prob.lineDst e = i then f e else 0)
        else 0) = ∑ e : E, prob.signedFlow f i e := Finset.sum_congr rfl fun e _ ↦ by
    by_cases hs : prob.lineSrc e = i <;> by_cases hd : prob.lineDst e = i <;>
      simp [DcOpfProblem.signedFlow, hs, hd, hi]
  refine ⟨fun ⟨_, hz⟩ ↦ ⟨fun i ↦ ?_,
      fun e ↦ ((hz (zone (prob.lineSrc e))).2.2 ⟨e, Or.inl rfl⟩ rfl).1,
      fun g ↦ (hz (zone (prob.genBus g))).2.1 ⟨g, rfl⟩,
      fun e ↦ ((hz (zone (prob.lineSrc e))).2.2 ⟨e, Or.inl rfl⟩ rfl).2⟩,
    fun ⟨hb, hf, hg, hl⟩ ↦ ⟨fun _ _ ↦ ⟨rfl, rfl, rfl⟩, fun p ↦ ⟨fun i hi ↦ ?_,
      fun g ↦ hg g.1, fun e _ ↦ ⟨hf e.1, hl e.1⟩⟩⟩⟩
  · have hb := (hz (zone i)).1 i rfl; simp only [dcOpfZoneLift] at hb
    rwa [hgs _ i rfl, hes _ i rfl] at hb
  · simp only [dcOpfZoneLift]; rw [hgs p i hi, hes p i hi]; exact hb i

/-- Zone-level `MultiblockProblem` embedding of Eq. (28)
(`main.tex`:1173). -/
noncomputable def dcOpfToMBP : MultiblockProblem Zone { e : E // e ∈ tieLines prob zone }
    (DcOpfZoneVar prob zone) (fun _ ↦ ℝ × ℝ × ℝ) where
  f p xp := ∑ g : G, if h : zone (prob.genBus g) = p then prob.cost g (xp.genPower ⟨g, h⟩) else 0
  g p := VariationalAnalysis.charIndicator { xp | prob.IsZoneFeasible zone p xp }
  S e := {zone (prob.lineSrc e.1), zone (prob.lineDst e.1)}
  card_S_ge_two e := by rw [Finset.card_pair ((mem_tieLines_iff prob zone e.1).mp e.2)]
  A := tieConsensusLinearMap prob zone
  b _ := 0

private lemma dcOpfToMBP_isConstraintFeasible_iff (x : ∀ p : Zone, DcOpfZoneVar prob zone p) :
    (dcOpfToMBP prob zone).IsConstraintFeasible x ↔ IsTieConsensus prob zone x := by
  rw [MultiblockProblem.isConstraintFeasible_iff, Subtype.forall, IsTieConsensus]
  refine forall₂_congr fun e he ↦ ?_
  have hne := (mem_tieLines_iff prob zone e).mp he
  dsimp only [dcOpfToMBP]; rw [Finset.sum_pair hne]
  simp only [tieConsensusLinearMap, ↓reduceDIte, hne, LinearMap.neg_apply, LinearMap.coe_mk,
    AddHom.coe_mk, Prod.neg_mk, Prod.mk_add_mk, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero,
    add_neg_eq_zero]

/-- Exact feasibility equivalence between `dcOpfToMBP` and centralized DC OPF. -/
theorem dcOpfToMBP_isFeasible_iff (P : G → ℝ) (θ : N → ℝ) (f : E → ℝ) :
    (dcOpfToMBP prob zone).IsFeasible (dcOpfZoneLift prob zone P θ f) ↔
      prob.IsFeasible P θ f := by
  rw [MultiblockProblem.isFeasible_iff, dcOpfToMBP_isConstraintFeasible_iff,
    ← dcOpfZoneLift_isDistributedFeasible_iff prob zone P θ f, DcOpfProblem.IsDistributedFeasible]
  exact and_congr_right fun _ ↦ by
    simp [dcOpfToMBP, VariationalAnalysis.charIndicator_eq_top_iff]

section WithZoneFintype
variable [Fintype Zone]

/-- Global optimality for the distributed DC OPF Eq. (28). -/
def DcOpfProblem.IsDistributedOptimal (x : ∀ p : Zone, DcOpfZoneVar prob zone p) : Prop :=
  prob.IsDistributedFeasible zone x ∧
    ∀ x', prob.IsDistributedFeasible zone x' →
      prob.distributedObjective zone x ≤ prob.distributedObjective zone x'

/-- Exact global optimality equivalence between centralized and distributed DC OPF. -/
theorem dcOpf_distributed_isOptimal_iff (P : G → ℝ) (θ : N → ℝ) (f : E → ℝ) :
    prob.IsDistributedOptimal zone (dcOpfZoneLift prob zone P θ f) ↔ prob.IsOptimal P θ f := by
  refine ⟨fun ⟨hf, hm⟩ ↦ ⟨(dcOpfZoneLift_isDistributedFeasible_iff _ _ _ _ _).mp hf,
      fun P' θ' f' h' ↦ ?_⟩,
    fun ⟨hf, hm⟩ ↦ ⟨(dcOpfZoneLift_isDistributedFeasible_iff _ _ _ _ _).mpr hf, fun x' hx' ↦ ?_⟩⟩
  · simpa [dcOpfZoneLift_distributedObjective] using hm (dcOpfZoneLift prob zone P' θ' f')
      ((dcOpfZoneLift_isDistributedFeasible_iff prob zone P' θ' f').mpr h')
  · have hl := eq_dcOpfZoneLift_of_isTieConsensus hx'.1
    have h1 :=
      hm _ _ _ ((dcOpfZoneLift_isDistributedFeasible_iff prob zone _ _ _).mp (hl ▸ hx'))
    rwa [dcOpfZoneLift_distributedObjective, hl, dcOpfZoneLift_distributedObjective]

private lemma dcOpfToMBP_objective_eq {x : ∀ p : Zone, DcOpfZoneVar prob zone p}
    (hx : ∀ p, prob.IsZoneFeasible zone p (x p)) :
    (dcOpfToMBP prob zone).objective x = ((prob.distributedObjective zone x : ℝ) : EReal) := by
  rw [MultiblockProblem.objective_def, DcOpfProblem.distributedObjective]
  have ht (p : Zone) : (((dcOpfToMBP prob zone).f p (x p) : EReal) +
      (dcOpfToMBP prob zone).g p (x p)) = (((dcOpfToMBP prob zone).f p (x p) : ℝ) : EReal) := by
    have hm : x p ∈ { xp | prob.IsZoneFeasible zone p xp } := hx p
    simp [dcOpfToMBP, VariationalAnalysis.charIndicator_of_mem hm]
  simp_rw [ht]; induction (Finset.univ : Finset Zone) using Finset.induction_on with
  | empty => simp
  | insert _ _ hp ih => rw [Finset.sum_insert hp, Finset.sum_insert hp, ih, EReal.coe_add]; rfl

/-- Exact global optimality equivalence between `dcOpfToMBP prob zone` and centralized DC OPF. -/
theorem dcOpfToMBP_isOptimal_iff (P : G → ℝ) (θ : N → ℝ) (f : E → ℝ) :
    ((dcOpfToMBP prob zone).IsFeasible (dcOpfZoneLift prob zone P θ f) ∧
      (dcOpfToMBP prob zone).IsOptimal (dcOpfZoneLift prob zone P θ f)) ↔
      prob.IsOptimal P θ f := by
  rw [← dcOpf_distributed_isOptimal_iff prob zone P θ f, MultiblockProblem.isOptimal_iff,
    dcOpfToMBP_isFeasible_iff, ← dcOpfZoneLift_isDistributedFeasible_iff prob zone P θ f,
    DcOpfProblem.IsDistributedOptimal]
  refine ⟨fun ⟨hf, _, hm⟩ ↦ ⟨hf, fun x' hx' ↦ ?_⟩, fun ⟨hf, hm⟩ ↦
    ⟨hf, (dcOpfToMBP_isConstraintFeasible_iff prob zone _).mpr hf.1, fun x' hx' ↦ ?_⟩⟩
  · have hle := hm x' ((dcOpfToMBP_isConstraintFeasible_iff prob zone x').mpr hx'.1)
    rwa [dcOpfToMBP_objective_eq prob zone hf.2, dcOpfToMBP_objective_eq prob zone hx'.2,
      EReal.coe_le_coe_iff] at hle
  · rw [dcOpfToMBP_objective_eq prob zone hf.2]
    by_cases hz : ∀ p, prob.IsZoneFeasible zone p (x' p)
    · rw [dcOpfToMBP_objective_eq prob zone hz, EReal.coe_le_coe_iff]
      exact hm x' ⟨(dcOpfToMBP_isConstraintFeasible_iff prob zone x').mp hx', hz⟩
    · push Not at hz; obtain ⟨p₀, hp₀⟩ := hz
      have hrest : ∑ p ∈ Finset.univ.erase p₀, (((dcOpfToMBP prob zone).f p (x' p) : EReal) +
          (dcOpfToMBP prob zone).g p (x' p)) ≠ ⊥ := Finset.sum_induction _ (· ≠ ⊥)
        (fun _ _ ha hb ↦ EReal.add_ne_bot_iff.mpr ⟨ha, hb⟩) (by simp) fun _ _ ↦
          EReal.add_ne_bot_iff.mpr
            ⟨EReal.coe_ne_bot _, VariationalAnalysis.charIndicator_ne_bot _ _⟩
      rw [MultiblockProblem.objective_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ p₀),
        show (((dcOpfToMBP prob zone).f p₀ (x' p₀) : EReal) + (dcOpfToMBP prob zone).g p₀
          (x' p₀)) = ⊤ by simp [dcOpfToMBP, VariationalAnalysis.charIndicator_of_notMem
            (show x' p₀ ∉ { xp | prob.IsZoneFeasible zone p₀ xp } from hp₀)],
        EReal.top_add_of_ne_bot hrest]; exact le_top
end WithZoneFintype
end WithFiniteZone
end Distributed

section Fig12Example
/-- 3-zone bus partition for Fig. 12 (`main.tex` lines 1082--1135) on 0-indexed `Fin 8`. -/
def fig12Zone : Fin 8 → Fin 3 := ![0, 0, 0, 1, 1, 1, 2, 2]

/-- Concrete 8-bus, 3-generator, 8-line DC OPF on Fig. 12 (`main.tex` lines 1082--1135). -/
def fig12DcOpf : DcOpfProblem (Fin 8) (Fin 3) (Fin 8) where
  genBus := ![0, 3, 6]; lineSrc := ![0, 1, 3, 4, 6, 1, 2, 4]
  lineDst := ![2, 2, 5, 5, 7, 6, 3, 7]; B := fun _ ↦ 1
  PD := ![1, 1, 7, 1, 3, 1, 1, 4]; Pmin := fun _ ↦ 0; Pmax := fun _ ↦ 10
  fmin := fun _ ↦ -6; fmax := fun _ ↦ 6; cost g p := ((g : ℕ) + 1 : ℝ) * p ^ 2

/-- Neighboring buses $\mathrm{NB}_1, \mathrm{NB}_2, \mathrm{NB}_3$ and tie lines
$\mathrm{TL}$. -/
theorem fig12_neighborBuses : neighborBuses fig12DcOpf fig12Zone 0 = {3, 6} ∧
    neighborBuses fig12DcOpf fig12Zone 1 = {2, 7} ∧
    neighborBuses fig12DcOpf fig12Zone 2 = {1, 4} ∧
    tieLines fig12DcOpf fig12Zone = {5, 6, 7} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext x <;> simp only [mem_neighborBuses_iff, mem_tieLines_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff, fig12DcOpf, fig12Zone] <;> fin_cases x <;> decide

/-- The zone coupling graph of Fig. 12 is the complete graph $K_3$ on 3 zones. -/
theorem fig12_zoneCouplingGraph_eq_complete :
    zoneCouplingGraph fig12DcOpf fig12Zone = SimpleGraph.completeGraph (Fin 3) := by
  ext p q; change (p ≠ q ∧ ∃ e : Fin 8,
    (fig12Zone (fig12DcOpf.lineSrc e) = p ∧ fig12Zone (fig12DcOpf.lineDst e) = q) ∨
      (fig12Zone (fig12DcOpf.lineDst e) = p ∧ fig12Zone (fig12DcOpf.lineSrc e) = q)) ↔ p ≠ q
  fin_cases p <;> fin_cases q <;> decide

/-- Because its zone coupling graph is $K_3$, Fig. 12 is not bipartite at the zone level. -/
theorem fig12_zoneCouplingGraph_not_isBipartite :
    ¬ (zoneCouplingGraph fig12DcOpf fig12Zone).IsBipartite := by
  rw [fig12_zoneCouplingGraph_eq_complete]; rintro ⟨col⟩
  have h01 := col.valid (by decide : (SimpleGraph.completeGraph (Fin 3)).Adj 0 1)
  have h12 := col.valid (by decide : (SimpleGraph.completeGraph (Fin 3)).Adj 1 2)
  have h02 := col.valid (by decide : (SimpleGraph.completeGraph (Fin 3)).Adj 0 2); omega

/-- Concrete non-degenerate feasible dispatch witness for `fig12DcOpf`. -/
theorem fig12_dcOpf_feasible :
    let P : Fin 3 → ℝ := ![5, 6, 8]; let θ : Fin 8 → ℝ := ![4, 1, 0, 2, -3, -1, 3, -2]
    let f : Fin 8 → ℝ := ![4, 1, 3, -2, 5, -2, -2, -1]
    fig12DcOpf.IsFeasible P θ f ∧
      fig12DcOpf.IsDistributedFeasible fig12Zone (dcOpfZoneLift fig12DcOpf fig12Zone P θ f) ∧
      (dcOpfToMBP fig12DcOpf fig12Zone).IsFeasible
        (dcOpfZoneLift fig12DcOpf fig12Zone P θ f) := by
  intro P θ f
  have hcent : fig12DcOpf.IsFeasible P θ f := by
    refine ⟨fun i ↦ ?_, fun e ↦ ?_, fun g ↦ ?_, fun e ↦ ?_⟩
    · fin_cases i <;> simp [Fin.sum_univ_three, Fin.sum_univ_eight, DcOpfProblem.signedFlow,
        fig12DcOpf, P, f] <;> norm_num
    · fin_cases e <;> simp [fig12DcOpf, θ, f] <;> norm_num
    · fin_cases g <;> simp [fig12DcOpf, P] <;> norm_num
    · fin_cases e <;> simp [fig12DcOpf, f] <;> norm_num
  exact ⟨hcent, (dcOpfZoneLift_isDistributedFeasible_iff _ _ _ _ _).mpr hcent,
    (dcOpfToMBP_isFeasible_iff _ _ _ _ _).mpr hcent⟩
end Fig12Example
end DcOpf

/-! ### Section 3.4: Decentralized Consensus Optimization -/

section DecentralizedConsensus
/-- Feasibility predicate for Eq. (30) (`main.tex` lines 1226--1230). -/
def IsConsensusFeasible {V : Type*} (G : SimpleGraph V) {E : Type*}
    (x : V → E) (z : G.edgeSet → E) : Prop :=
  ∀ (e : G.edgeSet) (i j : V), (e : Sym2 V) = s(i, j) → x i = z e ∧ x j = z e

/-- Over a connected graph `G`, nodal vectors admit edge-consensus auxiliaries `z` iff all nodes
hold a common value `x₀`. -/
theorem isConsensusFeasible_iff_const_of_connected {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) {E : Type*} (x : V → E) :
    (∃ z : G.edgeSet → E, IsConsensusFeasible G x z) ↔ ∃ x₀ : E, ∀ v : V, x v = x₀ := by
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun ⟨x₀, hx⟩ ↦ ⟨fun _ ↦ x₀, fun _ i j _ ↦ ⟨hx i, hx j⟩⟩⟩
  obtain ⟨v₀⟩ := hG.nonempty; refine ⟨x v₀, fun v ↦ ?_⟩; obtain ⟨w⟩ := hG.preconnected v v₀
  induction w with
  | nil => rfl
  | @cons a b _ hab _ ih =>
    have h := hz ⟨s(a, b), G.mem_edgeSet.mpr hab⟩ a b rfl; exact (h.1.trans h.2.symm).trans ih

/-- Exact objective and optimality equivalence between Eq. (29) and
Eq. (30) on a connected graph. -/
theorem consensus_isOptimal_iff_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {E : Type*} (f : V → E → ℝ) (x₀ : E) :
    (IsConsensusFeasible G (fun _ ↦ x₀) (fun _ ↦ x₀) ∧
      ∀ (x : V → E) (z : G.edgeSet → E), IsConsensusFeasible G x z →
        ∑ i : V, f i x₀ ≤ ∑ i : V, f i (x i)) ↔
      ∀ y : E, ∑ i : V, f i x₀ ≤ ∑ i : V, f i y := by
  refine ⟨fun ⟨_, hm⟩ y ↦ hm (fun _ ↦ y) (fun _ ↦ y) (fun _ _ _ _ ↦ ⟨rfl, rfl⟩),
    fun hm ↦ ⟨fun _ _ _ _ ↦ ⟨rfl, rfl⟩, fun x z hz ↦ ?_⟩⟩
  obtain ⟨y, hy⟩ := (isConsensusFeasible_iff_const_of_connected hG x).mp ⟨z, hz⟩
  simpa [hy] using hm y

/-- Connectedness sharpness counterexample on `⊥ : SimpleGraph (Fin 2)`. -/
theorem not_consensus_of_not_connected : let G : SimpleGraph (Fin 2) := ⊥; ¬ G.Connected ∧
      ∃ (x : Fin 2 → ℝ) (z : G.edgeSet → ℝ),
        IsConsensusFeasible G x z ∧ ¬ ∃ x₀ : ℝ, ∀ v : Fin 2, x v = x₀ := by
  intro G
  have hne : ∀ e : G.edgeSet, False :=
    fun ⟨s, hs⟩ ↦ Sym2.ind (fun _ _ h ↦ G.mem_edgeSet.mp h) s hs
  refine ⟨fun hc ↦ ?_, ![0, 1], fun e ↦ (hne e).elim, fun e _ _ _ ↦ (hne e).elim,
    fun ⟨_, hx⟩ ↦ ?_⟩
  · obtain ⟨w⟩ := hc.preconnected 0 1; cases w with | cons h _ => exact h
  · have h0 := hx 0; have h1 := hx 1; simp at h0 h1; linarith

/-- Trivial consensus node assignment placing every original vertex on the left
(`main.tex`:1232). -/
def trivialConsensusColor {V : Type*} : V → Bool := fun _ ↦ false
/-- Trivial consensus edge map subdividing every edge onto the right (`main.tex`:1232). -/
def trivialConsensusEdgeMap {V : Type*} (G : SimpleGraph V) : G.edgeSet → Bool × Bool :=
  fun _ ↦ (true, true)

/-- Soundness of the trivial edge bipartization for decentralized consensus. -/
theorem isEdgeBipartization_trivialConsensus {V : Type*} (G : SimpleGraph V) :
    IsEdgeBipartization G trivialConsensusColor (trivialConsensusEdgeMap G) := by
  rw [isEdgeBipartization_def]; intro _ _ _ _
  simp [trivialConsensusColor, trivialConsensusEdgeMap]

/-- The subdivided consensus graph is bipartite between original nodes and edge auxiliaries. -/
theorem isBipartiteWith_trivialConsensus {V : Type*} (G : SimpleGraph V) :
    (bipartiteConstructedGraph G (trivialConsensusEdgeMap G)).IsBipartiteWith
      (leftPart trivialConsensusColor (trivialConsensusEdgeMap G))
      (rightPart trivialConsensusColor (trivialConsensusEdgeMap G)) :=
  (isBipartiteWith_bipartiteConstructedGraph_iff G _ _).mpr
    (isEdgeBipartization_trivialConsensus G)

/-- Left partition cardinality $|\mathrm{L}| = |V|$ for the trivial consensus bipartization. -/
theorem card_leftPart_trivialConsensus {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    Fintype.card ↑(leftPart trivialConsensusColor (trivialConsensusEdgeMap G)) =
      Fintype.card V := by
  classical
  have hL : ∀ e, Sum.inr e ∉ leftPart trivialConsensusColor (trivialConsensusEdgeMap G) :=
    fun e h ↦ by rw [mem_leftPart_iff, subdivSide_inr] at h; exact Bool.false_ne_true.symm h
  exact Fintype.card_congr ⟨fun | ⟨Sum.inl v, _⟩ => v | ⟨Sum.inr e, h⟩ => absurd h (hL e),
    fun v ↦ ⟨Sum.inl v, by rw [mem_leftPart_iff, subdivSide_inl]; rfl⟩,
    fun | ⟨Sum.inl _, _⟩ => rfl | ⟨Sum.inr e, h⟩ => absurd h (hL e), fun _ ↦ rfl⟩

/-- Right partition cardinality $|\mathrm{R}| = |E|$ for the trivial consensus bipartization. -/
theorem card_rightPart_trivialConsensus {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    Fintype.card ↑(rightPart trivialConsensusColor (trivialConsensusEdgeMap G)) =
      G.edgeFinset.card := by
  classical
  rw [SimpleGraph.edgeFinset_card]
  have hR : ∀ v, Sum.inl v ∉ rightPart trivialConsensusColor (trivialConsensusEdgeMap G) :=
    fun v h ↦ by simp [mem_rightPart_iff, subdivSide_inl, trivialConsensusColor] at h
  exact Fintype.card_congr ⟨fun | ⟨Sum.inl v, h⟩ => absurd h (hR v) | ⟨Sum.inr e, _⟩ => e.1,
    fun e ↦ ⟨Sum.inr ⟨e, rfl⟩, by rw [mem_rightPart_iff, subdivSide_inr]; rfl⟩,
    fun | ⟨Sum.inl v, h⟩ => absurd h (hR v) | ⟨Sum.inr ⟨_, _⟩, _⟩ => rfl, fun _ ↦ rfl⟩

private lemma card_trivialSubdivEdge {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    [Fintype { e : G.edgeSet // (trivialConsensusEdgeMap G e).1 = true }] :
    Fintype.card { e : G.edgeSet // (trivialConsensusEdgeMap G e).1 = true } =
      G.edgeFinset.card := by
  rw [SimpleGraph.edgeFinset_card]
  exact Fintype.card_congr ⟨Subtype.val, fun e ↦ ⟨e, rfl⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩

/-- Subdivided vertex count $|\widehat{V}| = |V| + |E|$ for trivial consensus. -/
theorem card_subdivVertex_trivialConsensus {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    Fintype.card (SubdivVertex G (trivialConsensusEdgeMap G)) =
      Fintype.card V + G.edgeFinset.card := by
  classical
  exact (card_subdivVertex G _).trans (congrArg _ (card_trivialSubdivEdge G))

/-- Subdivided edge count $|\widehat{E}| = 2|E|$ for trivial consensus. -/
theorem card_edgeFinset_trivialConsensus {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    [Fintype (bipartiteConstructedGraph G (trivialConsensusEdgeMap G)).edgeSet] :
    (bipartiteConstructedGraph G (trivialConsensusEdgeMap G)).edgeFinset.card =
      2 * G.edgeFinset.card := by
  classical
  rw [card_edgeFinset_bipartiteConstructedGraph, card_trivialSubdivEdge, two_mul]

/-- Average degree $2|\widehat{E}|/|\widehat{V}| = 4|E|/(|V| + |E|)$ (`main.tex`:1240). -/
theorem avgDegree_trivialConsensus {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet]
    [Fintype (bipartiteConstructedGraph G (trivialConsensusEdgeMap G)).edgeSet] :
    (2 * ((bipartiteConstructedGraph G (trivialConsensusEdgeMap G)).edgeFinset.card : ℝ)) /
        (Fintype.card (SubdivVertex G (trivialConsensusEdgeMap G)) : ℝ) =
      (4 * (G.edgeFinset.card : ℝ)) / ((Fintype.card V : ℝ) + (G.edgeFinset.card : ℝ)) := by
  rw [card_edgeFinset_trivialConsensus, card_subdivVertex_trivialConsensus]; push_cast; ring

/-- Balance score $\min\{|\mathrm{L}|, |\mathrm{R}|\} / \max\{|\mathrm{L}|, |\mathrm{R}|\}$
(Table 1, `main.tex`:1240). -/
theorem balanceScore_trivialConsensus {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    (min (Fintype.card ↑(leftPart trivialConsensusColor (trivialConsensusEdgeMap G)))
          (Fintype.card ↑(rightPart trivialConsensusColor (trivialConsensusEdgeMap G))) : ℝ) /
        (max (Fintype.card ↑(leftPart trivialConsensusColor (trivialConsensusEdgeMap G)))
          (Fintype.card ↑(rightPart trivialConsensusColor (trivialConsensusEdgeMap G))) : ℝ) =
      (min (Fintype.card V) G.edgeFinset.card : ℝ) /
        (max (Fintype.card V) G.edgeFinset.card : ℝ) := by
  rw [card_leftPart_trivialConsensus, card_rightPart_trivialConsensus]

/-- Adding extra edges to a spanning tree `T` preserves connectedness (`main.tex`:1236). -/
theorem connected_of_isTree_le {V : Type*} {T G : SimpleGraph V}
    (hT : T.IsTree) (hle : T ≤ G) : G.Connected := hT.connected.mono hle

section LeastSquares
variable {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin m))

/-- Least-squares nodal objective $f_i(x) = \|Q_i x - q_i\|_2^2$ (`main.tex` line 1236). -/
noncomputable def leastSquaresObj (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖Q.toEuclideanLin x - q‖ ^ 2
@[simp] theorem leastSquaresObj_apply (x : EuclideanSpace ℝ (Fin n)) :
    leastSquaresObj Q q x = ‖Q.toEuclideanLin x - q‖ ^ 2 := by rfl

/-- Exact gradient formula $\nabla f_i(x) = 2 (Q_i^{\mathrm{op}})^\dagger (Q_i x - q_i)$. -/
theorem hasGradientAt_leastSquares (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (leastSquaresObj Q q)
      ((2 : ℝ) • Q.toEuclideanLin.toContinuousLinearMap.adjoint (Q.toEuclideanLin x - q)) x := by
  have h := hasGradientAt_augLagPenalty Q.toEuclideanLin.toContinuousLinearMap (-q) 0 2 x
  simp only [inner_zero_left, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    div_self, one_mul, ← sub_eq_add_neg, map_smul] at h
  exact h

/-- Matrix-transpose form $\nabla f_i(x) = 2 Q_i^\top (Q_i x - q_i)$. -/
theorem hasGradientAt_leastSquares_transpose (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (leastSquaresObj Q q)
      ((2 : ℝ) • Qᵀ.toEuclideanLin (Q.toEuclideanLin x - q)) x := by
  convert hasGradientAt_leastSquares Q q x using 2; apply ext_inner_right ℝ; intro v
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪Qᵀ.toEuclideanLin (Q.toEuclideanLin x - q), v⟫_ℝ =
    ⟪Q.toEuclideanLin x - q, Q.toEuclideanLin v⟫_ℝ
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial Q,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

/-- `leastSquaresObj Q q` is differentiable everywhere on $\mathbb{R}^n$. -/
theorem differentiable_leastSquares : Differentiable ℝ (leastSquaresObj Q q) :=
  fun x ↦ (hasGradientAt_leastSquares Q q x).differentiableAt

/-- Exact gradient Lipschitz bound `2 * ‖Q_i‖₊ ^ 2` (`main.tex` line 1236). -/
theorem lipschitzWith_gradient_leastSquares :
    LipschitzWith (2 * ‖Q.toEuclideanLin.toContinuousLinearMap‖₊ ^ 2)
      (gradient (leastSquaresObj Q q)) := by
  let T := Q.toEuclideanLin.toContinuousLinearMap
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [(hasGradientAt_leastSquares Q q u).gradient, (hasGradientAt_leastSquares Q q v).gradient,
    dist_eq_norm, dist_eq_norm, ← smul_sub, ← map_sub, sub_sub_sub_cancel_right, ← map_sub]
  change ‖(2 : ℝ) • (T.adjoint ∘L T) (u - v)‖ ≤ ((2 * ‖T‖₊ ^ 2 : ℝ≥0) : ℝ) * ‖u - v‖
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((T.adjoint ∘L T).le_opNorm _) (by positivity)).trans_eq ?_
  rw [ContinuousLinearMap.norm_adjoint_comp_self, NNReal.coe_mul, NNReal.coe_pow,
    NNReal.coe_ofNat, coe_nnNorm, sq]; ring
end LeastSquares

/-- Joint gradient Lipschitz constant $\max_{i \in V} 2 \|Q_i\|^2$ for separable least squares.
-/
theorem lipschitzWith_gradient_consensusLeastSquares {V : Type*} [Fintype V] {m n : ℕ}
    (Q : V → Matrix (Fin m) (Fin n) ℝ) (q : V → EuclideanSpace ℝ (Fin m)) :
    LipschitzWith (Finset.univ.fold max 0
        (fun i : V ↦ 2 * ‖(Q i).toEuclideanLin.toContinuousLinearMap‖₊ ^ 2))
      (gradient (piLpSeparableSum (fun i : V ↦ leastSquaresObj (Q i) (q i)))) :=
  lipschitzWith_gradient_piLpSeparableSum (fun i ↦ differentiable_leastSquares (Q i) (q i))
    (fun i ↦ lipschitzWith_gradient_leastSquares (Q i) (q i))
end DecentralizedConsensus
end Papers.arxiv_2603_19417
