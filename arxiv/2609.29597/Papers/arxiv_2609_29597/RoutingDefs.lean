module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Rascoussier, Romain Billot, Lina
   Fahed, Christine Solnon, "KAYROS: An Anytime and Exact Solver for the Time-Dependent Vehicle
   Routing Problem with Time Windows - Extended Version", arXiv:2609.29597,
   https://arxiv.org/abs/2609.29597. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29597.Defs

/-!
# DM-TDVRPTW Carriers, Travel-Time Taxonomy, and Route Folding Definitions

Customer-based graph vertices, DM-TDVRPTW routing instances, travel-time function taxonomy
(arc arrival-time functions, vertex/arc/path/route ready-time functions, route duration functions,
minimum duration, optimal dispatch time, and route folding leaves), path/route/solution feasibility
predicates, `Duration` and `FleetCostDuration` objectives, and joint non-vacuity witness for
Florian Rascoussier, Romain Billot, Lina Fahed, and Christine Solnon, *KAYROS: An Anytime and
Exact Solver for the Time-Dependent Vehicle Routing Problem with Time Windows - Extended Version*
(`arXiv:2609.29597v3`).

## Main declarations

- **Graph and instance carriers**:
  `Vertex`, `vertexEquivOptionOption`, `RoutingInstance`, `RouteVertices`,
  `RoutingInstance.arcDomain`, `RoutingInstance.planningHorizon`.
- **Travel-time taxonomy and route folding**:
  `RoutingInstance.arcATF`, `RoutingInstance.vertexRTF`, `RoutingInstance.arcRTF`,
  `RoutingInstance.pathBaseDom`, `RoutingInstance.pathRTF`, `RoutingInstance.routeRTF`,
  `RoutingInstance.routeRDF`, `RoutingInstance.routeMinDuration`,
  `RoutingInstance.routeDispatchTime`, `RoutingInstance.routeLeaf`,
  `RoutingInstance.routeLeaves`, `RoutingInstance.foldl_routeLeaves_eq_routeRTF`.
- **Feasibility, objectives, and non-vacuity**:
  `RoutingInstance.IsWellPosed`, `RoutingInstance.mem_dom_pathRTF_iff`,
  `RoutingInstance.IsFeasiblePath`, `RoutingInstance.IsFeasibleRoute`,
  `RoutingInstance.IsFeasibleSolution`, `RoutingInstance.durationObjective`,
  `RoutingInstance.fleetCostDurationObjective`,
  `RoutingInstance.exists_isWellPosed_and_isFeasibleSolution`.

## Source correspondence

- `main.tex` (`arXiv:2609.29597v3`):
  - `subsec:dm-def`: `Vertex`, `RoutingInstance`, `RouteVertices`, `RoutingInstance.arcDomain`,
    `RoutingInstance.planningHorizon`, `RoutingInstance.pathBaseDom`, `RoutingInstance.pathRTF`,
    `RoutingInstance.IsWellPosed`, `RoutingInstance.mem_dom_pathRTF_iff`,
    `RoutingInstance.IsFeasiblePath`, `RoutingInstance.IsFeasibleRoute`,
    `RoutingInstance.IsFeasibleSolution`, `RoutingInstance.durationObjective`,
    `RoutingInstance.fleetCostDurationObjective`,
    `RoutingInstance.exists_isWellPosed_and_isFeasibleSolution`.
  - `subsec:taxonomy`, `app:taxonomy`: `RoutingInstance.arcATF`, `RoutingInstance.vertexRTF`,
    `RoutingInstance.arcRTF`, `RoutingInstance.routeRTF`, `RoutingInstance.routeRDF`,
    `RoutingInstance.routeMinDuration`, `RoutingInstance.routeDispatchTime`.
  - `subsec:kayros-folding`: `RoutingInstance.routeLeaf`, `RoutingInstance.routeLeaves`,
    `RoutingInstance.foldl_routeLeaves_eq_routeRTF`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set

namespace Papers.arxiv_2609_29597

/-! ### 5. DM-TDVRPTW Carriers and Travel-Time Function Taxonomy -/

/-- Vertex of the directed customer-based graph $\mathcal{V} = \mathcal{C} \cup \{o, d\}$,
comprising the origin depot, the destination depot, and customers in `C`. -/
inductive Vertex (C : Type*) where
  /-- Origin depot $o$. -/
  | orig
  /-- Destination depot $d$. -/
  | dest
  /-- Customer vertex $c \in \mathcal{C}$. -/
  | cust (c : C)
  deriving DecidableEq

/-- Canonical equivalence between `Vertex C` and `Option (Option C)`. -/
def vertexEquivOptionOption (C : Type*) : Vertex C ≃ Option (Option C) where
  toFun | .orig => none | .dest => some none | .cust c => some (some c)
  invFun | none => .orig | some none => .dest | some (some c) => .cust c
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _) <;> rfl

/-- Finite-type instance on `Vertex C` induced from `Fintype C` via `Option (Option C)`. -/
instance instFintypeVertex {C : Type*} [Fintype C] : Fintype (Vertex C) :=
  Fintype.ofEquiv (Option (Option C)) (vertexEquivOptionOption C).symm

/-- The vertex set $\mathcal{V} = \mathcal{C} \cup \{o, d\}$ has cardinality $|\mathcal{C}| + 2$.
-/
@[simp, grind =]
theorem card_vertex (C : Type*) [Fintype C] :
    Fintype.card (Vertex C) = Fintype.card C + 2 := by
  rw [Fintype.card_congr (vertexEquivOptionOption C), Fintype.card_option, Fintype.card_option]

/-- Instance parameters for the Duration-Minimization Time-Dependent Vehicle Routing Problem with
Time Windows (DM-TDVRPTW) over customer type `C`. -/
@[ext]
structure RoutingInstance (C : Type*) where
  /-- Planning horizon upper endpoint $T$ defining $\mathcal{T} = [0, T]$. -/
  horizon : ℝ
  /-- Arc-departure domain lower endpoint $a_{\mathrm{arc}}$. -/
  arcLower : ℝ
  /-- Arc-departure domain upper endpoint $T_{\mathrm{arc}}$. -/
  arcUpper : ℝ
  /-- Maximum fleet size $K$. -/
  fleetBound : ℕ
  /-- Homogeneous vehicle capacity $Q$. -/
  capacity : ℝ
  /-- Upper bound $p$ on the breakpoint count of each arc representation. -/
  bpBound : ℕ
  /-- Fixed per-route cost $c_{\mathrm{fleet}}$ for the fleet-cost duration objective. -/
  fleetCost : ℝ
  /-- Demand $q_v$ of vertex `v`. -/
  demand : Vertex C → ℝ
  /-- Service duration $s_v$ of vertex `v`. -/
  service : Vertex C → ℝ
  /-- Earliest start-of-service timestamp $e_v$ of vertex `v`. -/
  earliest : Vertex C → ℝ
  /-- Latest start-of-service timestamp $l_v$ of vertex `v`. -/
  latest : Vertex C → ℝ
  /-- Directed arc set $\mathcal{A} \subseteq \mathcal{V} \times \mathcal{V}$. -/
  arcs : Finset (Vertex C × Vertex C)
  /-- Arc travel time function $\tau_{ij}$ for vertices `i` and `j`. -/
  ttf : Vertex C → Vertex C → (ℝ →. ℝ)

/-- Complete vertex sequence $\mathbf{r} = \langle o, \mathbf{r}_{\mathcal{C}}, d \rangle$
associated with an inner customer sequence `rC : List C`. -/
def RouteVertices {C : Type*} (rC : List C) : List (Vertex C) :=
  .orig :: rC.map .cust ++ [.dest]

theorem routeVertices_def {C : Type*} (rC : List C) :
    RouteVertices rC = .orig :: rC.map .cust ++ [.dest] := rfl

@[simp, grind =]
theorem length_routeVertices {C : Type*} (rC : List C) :
    (RouteVertices rC).length = rC.length + 2 := by simp [RouteVertices]

@[simp]
theorem routeVertices_ne_nil {C : Type*} (rC : List C) : RouteVertices rC ≠ [] := by
  simp [RouteVertices]

namespace RoutingInstance

variable {C : Type*}

private lemma dom_res_eq (f : ℝ → ℝ) (S : Set ℝ) : (PFun.res f S).Dom = S :=
  PFun.dom_restrict S.subset_univ

/-- Common arc-departure domain $\mathcal{T}_{\mathrm{arc}} = [a_{\mathrm{arc}}, T_{\mathrm{arc}}]$.
-/
def arcDomain (I : RoutingInstance C) : Set ℝ := Set.Icc I.arcLower I.arcUpper

theorem arcDomain_def (I : RoutingInstance C) :
    I.arcDomain = Set.Icc I.arcLower I.arcUpper := rfl

/-- Planning horizon $\mathcal{T} = [0, T]$. -/
def planningHorizon (I : RoutingInstance C) : Set ℝ := Set.Icc 0 I.horizon

theorem planningHorizon_def (I : RoutingInstance C) : I.planningHorizon = Set.Icc 0 I.horizon := rfl

/-- Arc Arrival Time Function (ATF) $\alpha_{ij}(t) = t + \tau_{ij}(t)$ on `(I.ttf i j).Dom`. -/
noncomputable def arcATF (I : RoutingInstance C) (i j : Vertex C) : ℝ →. ℝ :=
  PFun.res (fun t ↦ t + evalTotal (I.ttf i j) t) (I.ttf i j).Dom

theorem arcATF_def (I : RoutingInstance C) (i j : Vertex C) :
    I.arcATF i j = PFun.res (fun t ↦ t + evalTotal (I.ttf i j) t) (I.ttf i j).Dom := rfl

@[simp, grind =]
theorem dom_arcATF (I : RoutingInstance C) (i j : Vertex C) :
    (I.arcATF i j).Dom = (I.ttf i j).Dom := dom_res_eq _ _

/-- Pointwise evaluation of `I.arcATF i j` on `(I.ttf i j).Dom`. -/
theorem evalTotal_arcATF (I : RoutingInstance C) (i j : Vertex C) {t : ℝ}
    (ht : t ∈ (I.ttf i j).Dom) : evalTotal (I.arcATF i j) t = t + evalTotal (I.ttf i j) t :=
  evalTotal_res ht

/-- Vertex Ready Time Function (vertex RTF) $\theta_v$: clamps early arrivals and adds service time
on $[0, l_c]$ for a customer `c`, restricts to $[0, l_d]$ at the destination depot, and restricts
to $[e_o, l_o] \cap \mathcal{T}_{\mathrm{arc}}$ at the origin depot. -/
def vertexRTF (I : RoutingInstance C) : Vertex C → (ℝ →. ℝ)
  | .orig => idOn (Set.Icc (I.earliest .orig) (I.latest .orig) ∩ I.arcDomain)
  | .dest => idOn (Set.Icc 0 (I.latest .dest))
  | .cust c =>
    PFun.res (fun t ↦ max t (I.earliest (.cust c)) + I.service (.cust c))
      (Set.Icc 0 (I.latest (.cust c)))

@[simp, grind =]
theorem vertexRTF_orig (I : RoutingInstance C) :
    I.vertexRTF .orig = idOn (Set.Icc (I.earliest .orig) (I.latest .orig) ∩ I.arcDomain) := rfl

@[simp, grind =]
theorem vertexRTF_dest (I : RoutingInstance C) :
    I.vertexRTF .dest = idOn (Set.Icc 0 (I.latest .dest)) := rfl

theorem vertexRTF_cust (I : RoutingInstance C) (c : C) :
    I.vertexRTF (.cust c) =
      PFun.res (fun t ↦ max t (I.earliest (.cust c)) + I.service (.cust c))
        (Set.Icc 0 (I.latest (.cust c))) := rfl

@[simp, grind =]
theorem dom_vertexRTF_cust (I : RoutingInstance C) (c : C) :
    (I.vertexRTF (.cust c)).Dom = Set.Icc 0 (I.latest (.cust c)) := dom_res_eq _ _

/-- Pointwise evaluation of `I.vertexRTF (.cust c)` on `[0, l_c]`. -/
theorem evalTotal_vertexRTF_cust (I : RoutingInstance C) (c : C) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (I.latest (.cust c))) :
    evalTotal (I.vertexRTF (.cust c)) t = max t (I.earliest (.cust c)) + I.service (.cust c) :=
  evalTotal_res ht

/-- Arc Ready Time Function (arc RTF) $\delta_{ij} = \theta_j \circ \alpha_{ij}$. -/
noncomputable def arcRTF (I : RoutingInstance C) (i j : Vertex C) : ℝ →. ℝ :=
  (I.vertexRTF j).comp (I.arcATF i j)

theorem arcRTF_def (I : RoutingInstance C) (i j : Vertex C) :
    I.arcRTF i j = (I.vertexRTF j).comp (I.arcATF i j) := rfl

/-- Base departure domain $\mathrm{dom}(\mathbf{p}_1)$ for a path starting at vertex `v₁`: equals
$[e_o, l_o] \cap \mathcal{T}_{\mathrm{arc}}$ when `v₁ = .orig` and $\mathcal{T}_{\mathrm{arc}}$
otherwise. -/
def pathBaseDom (I : RoutingInstance C) : Vertex C → Set ℝ
  | .orig => Set.Icc (I.earliest .orig) (I.latest .orig) ∩ I.arcDomain
  | .dest => I.arcDomain
  | .cust _ => I.arcDomain

@[simp, grind =]
theorem pathBaseDom_orig (I : RoutingInstance C) :
    I.pathBaseDom .orig = Set.Icc (I.earliest .orig) (I.latest .orig) ∩ I.arcDomain := rfl

@[simp, grind =]
theorem pathBaseDom_dest (I : RoutingInstance C) : I.pathBaseDom .dest = I.arcDomain := rfl

@[simp, grind =]
theorem pathBaseDom_cust (I : RoutingInstance C) (c : C) :
    I.pathBaseDom (.cust c) = I.arcDomain := rfl

/-- Path Ready Time Function $\delta_{\mathbf{p}}$ defined by left-folding
$\delta_{\mathbf{p}_1} = \mathrm{Id}_{\mathrm{dom}(\mathbf{p}_1)}$ and
$\delta_{\mathbf{p}_k} = \theta_{v_k} \circ \alpha_{v_{k-1} v_k} \circ \delta_{\mathbf{p}_{k-1}}$,
with `[] ↦ emptyPFun`. -/
noncomputable def pathRTF (I : RoutingInstance C) : List (Vertex C) → (ℝ →. ℝ)
  | [] => emptyPFun
  | v₁ :: vs =>
    (vs.foldl
      (fun (st : Vertex C × (ℝ →. ℝ)) v ↦
        (v, (I.vertexRTF v).comp ((I.arcATF st.1 v).comp st.2)))
      (v₁, idOn (I.pathBaseDom v₁))).2

@[simp, grind =]
theorem pathRTF_nil (I : RoutingInstance C) : I.pathRTF [] = emptyPFun := rfl

@[simp, grind =]
theorem pathRTF_singleton (I : RoutingInstance C) (v₁ : Vertex C) :
    I.pathRTF [v₁] = idOn (I.pathBaseDom v₁) := rfl

private lemma foldl_pathRTF_fst (I : RoutingInstance C) (v₁ : Vertex C) (init : ℝ →. ℝ)
    (vs : List (Vertex C)) :
    (vs.foldl
      (fun (st : Vertex C × (ℝ →. ℝ)) v ↦
        (v, (I.vertexRTF v).comp ((I.arcATF st.1 v).comp st.2)))
      (v₁, init)).1 = (v₁ :: vs).getLast (List.cons_ne_nil v₁ vs) := by
  induction vs generalizing v₁ init with
  | nil => rfl
  | cons v₂ rest ih => simp only [List.foldl_cons]; rw [ih]; rfl

/-- Appending a vertex `v` to a non-empty path `p` composes $\theta_v \circ \alpha_{u v}$ onto
`I.pathRTF p`, where `u = p.getLast hp`. -/
theorem pathRTF_append_singleton (I : RoutingInstance C) {p : List (Vertex C)} (hp : p ≠ [])
    (v : Vertex C) :
    I.pathRTF (p ++ [v]) =
      (I.vertexRTF v).comp ((I.arcATF (p.getLast hp) v).comp (I.pathRTF p)) := by
  cases p with
  | nil => exact False.elim (hp rfl)
  | cons v₁ vs =>
    simp only [List.cons_append, pathRTF, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [foldl_pathRTF_fst]

/-- Appending a vertex `v` to a non-empty path `p` composes `I.arcRTF (p.getLast hp) v` onto
`I.pathRTF p`. -/
theorem pathRTF_append_singleton_eq_arcRTF (I : RoutingInstance C) {p : List (Vertex C)}
    (hp : p ≠ []) (v : Vertex C) :
    I.pathRTF (p ++ [v]) = (I.arcRTF (p.getLast hp) v).comp (I.pathRTF p) := by
  rw [pathRTF_append_singleton I hp v, arcRTF_def, PFun.comp_assoc]

/-- Route Ready Time Function (route RTF) $\delta_{\mathbf{r}}$ of a customer sequence `rC`. -/
noncomputable def routeRTF (I : RoutingInstance C) (rC : List C) : ℝ →. ℝ :=
  I.pathRTF (RouteVertices rC)

theorem routeRTF_def (I : RoutingInstance C) (rC : List C) :
    I.routeRTF rC = I.pathRTF (RouteVertices rC) := rfl

/-- Route Duration Function (RDF) $\Delta_{\mathbf{r}}(t) = \delta_{\mathbf{r}}(t) - t$. -/
noncomputable def routeRDF (I : RoutingInstance C) (rC : List C) : ℝ →. ℝ :=
  durationFun (I.routeRTF rC)

theorem routeRDF_def (I : RoutingInstance C) (rC : List C) :
    I.routeRDF rC = durationFun (I.routeRTF rC) := rfl

@[simp, grind =]
theorem dom_routeRDF (I : RoutingInstance C) (rC : List C) :
    (I.routeRDF rC).Dom = (I.routeRTF rC).Dom := dom_durationFun _

/-- Minimum route duration $\Delta_{\mathbf{r}}^{*} = \inf_{t \in \mathrm{dom}(\mathbf{r})}
\Delta_{\mathbf{r}}(t)$. -/
noncomputable def routeMinDuration (I : RoutingInstance C) (rC : List C) : ℝ :=
  sInf (evalTotal (I.routeRDF rC) '' (I.routeRTF rC).Dom)

theorem routeMinDuration_def (I : RoutingInstance C) (rC : List C) :
    I.routeMinDuration rC = sInf (evalTotal (I.routeRDF rC) '' (I.routeRTF rC).Dom) := rfl

/-- Optimal route dispatch time $t_{\mathbf{r}}^{*} = \min \mathrm{arg\,min}_{t \in
\mathrm{dom}(\mathbf{r})} \Delta_{\mathbf{r}}(t)$. -/
noncomputable def routeDispatchTime (I : RoutingInstance C) (rC : List C) : ℝ :=
  sInf { t ∈ (I.routeRTF rC).Dom | IsMinOn (evalTotal (I.routeRDF rC)) (I.routeRTF rC).Dom t }

theorem routeDispatchTime_def (I : RoutingInstance C) (rC : List C) :
    I.routeDispatchTime rC =
      sInf { t ∈ (I.routeRTF rC).Dom |
        IsMinOn (evalTotal (I.routeRDF rC)) (I.routeRTF rC).Dom t } := rfl

/-- The `k`-th 0-indexed leaf $\mathit{lf}_{k+1}$ of the route folding of `RouteVertices rC`:
for `k = 0`, absorbs the feasible origin departure window via `idOn (I.pathBaseDom .orig)`; for
`1 ≤ k ≤ rC.length`, equals $\theta_{v_{k+1}} \circ \alpha_{v_k v_{k+1}}$ (closing with
$\mathrm{Id}_{[0, l_d]}$ at `k = rC.length`); and equals `emptyPFun` for `k > rC.length`. -/
noncomputable def routeLeaf (I : RoutingInstance C) (rC : List C) (k : ℕ) : ℝ →. ℝ :=
  let vs := RouteVertices rC
  if hk : k + 1 < vs.length then
    let u := vs[k]'(Nat.lt_of_succ_lt hk)
    let v := vs[k + 1]'hk
    if k = 0 then
      (I.vertexRTF v).comp ((I.arcATF u v).comp (idOn (I.pathBaseDom .orig)))
    else
      (I.vertexRTF v).comp (I.arcATF u v)
  else
    emptyPFun

theorem routeLeaf_def (I : RoutingInstance C) (rC : List C) (k : ℕ) :
    I.routeLeaf rC k =
      let vs := RouteVertices rC
      if hk : k + 1 < vs.length then
        let u := vs[k]'(Nat.lt_of_succ_lt hk)
        let v := vs[k + 1]'hk
        if k = 0 then
          (I.vertexRTF v).comp ((I.arcATF u v).comp (idOn (I.pathBaseDom .orig)))
        else
          (I.vertexRTF v).comp (I.arcATF u v)
      else
        emptyPFun := rfl

/-- Inner-to-outer list $[\mathit{lf}_1, \dots, \mathit{lf}_{m-1}]$ of the `rC.length + 1` leaves
of `RouteVertices rC`. -/
noncomputable def routeLeaves (I : RoutingInstance C) (rC : List C) : List (ℝ →. ℝ) :=
  (List.range (rC.length + 1)).map (I.routeLeaf rC)

theorem routeLeaves_def (I : RoutingInstance C) (rC : List C) :
    I.routeLeaves rC = (List.range (rC.length + 1)).map (I.routeLeaf rC) := rfl

@[simp, grind =]
theorem length_routeLeaves (I : RoutingInstance C) (rC : List C) :
    (I.routeLeaves rC).length = rC.length + 1 := by simp [routeLeaves]

/-- Left-folding composition across `I.routeLeaves rC` produces `I.routeRTF rC`. -/
theorem foldl_routeLeaves_eq_routeRTF (I : RoutingInstance C) (rC : List C) :
    (I.routeLeaves rC).foldl (fun acc f ↦ f.comp acc) (PFun.id ℝ) = I.routeRTF rC := by
  suffices h : ∀ j ≤ rC.length,
      ((List.range (j + 1)).map (I.routeLeaf rC)).foldl (fun acc f ↦ f.comp acc) (PFun.id ℝ) =
        I.pathRTF ((RouteVertices rC).take (j + 2)) by
    have hfull := h rC.length le_rfl
    rw [List.take_of_length_le (by simp)] at hfull
    exact hfull
  intro j hj
  induction j with
  | zero =>
    have hlt : 1 < (RouteVertices rC).length := by simp
    have htake : (RouteVertices rC).take 2 = [.orig, (RouteVertices rC)[1]'hlt] := by
      cases rC <;> rfl
    simp only [Nat.zero_add, List.range_one, List.map_singleton, List.foldl_cons, List.foldl_nil,
      PFun.comp_id, routeLeaf, hlt, ↓reduceDIte, ↓reduceIte, htake]
    rfl
  | succ j ih =>
    have hlt : j + 2 < (RouteVertices rC).length := by rw [length_routeVertices]; omega
    have hlt1 : j + 1 < (RouteVertices rC).length := Nat.lt_of_succ_lt hlt
    rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append,
      List.foldl_cons, List.foldl_nil, ih (Nat.le_of_succ_le hj)]
    have htake_ne : (RouteVertices rC).take (j + 2) ≠ [] := by simp
    have htake_succ : (RouteVertices rC).take (j + 3) =
        (RouteVertices rC).take (j + 2) ++ [(RouteVertices rC)[j + 2]'hlt] :=
      List.take_succ_eq_append_getElem hlt
    have hlast : ((RouteVertices rC).take (j + 2)).getLast htake_ne =
        (RouteVertices rC)[j + 1]'hlt1 := by
      rw [List.getLast_eq_getElem]
      simp [Nat.le_of_succ_le hj]
    rw [htake_succ, pathRTF_append_singleton I htake_ne, hlast]
    simp only [routeLeaf, hlt, ↓reduceDIte, Nat.succ_ne_zero, ↓reduceIte, PFun.comp_assoc]

/-- Standing well-posedness invariants of a DM-TDVRPTW instance: non-empty customer set, ordered
non-negative time intervals $[a_{\mathrm{arc}}, T_{\mathrm{arc}}] \subseteq [0, T]$, positive
bounds $K, Q, p$, non-negative demands/services/fleet cost vanishing at depots, valid time windows
inside $[0, T]$, loop-free depot-directed arcs, and FIFO `IsLCPWL` travel-time functions on
$\mathcal{T}_{\mathrm{arc}}$ whose ATFs have chains of length at most `I.bpBound`. -/
def IsWellPosed (I : RoutingInstance C) : Prop :=
  Nonempty C ∧ 0 ≤ I.arcLower ∧ I.arcLower ≤ I.arcUpper ∧ I.arcUpper ≤ I.horizon ∧
  0 < I.fleetBound ∧ 0 < I.capacity ∧ 0 < I.bpBound ∧ 0 ≤ I.fleetCost ∧
  (∀ v, 0 ≤ I.demand v ∧ 0 ≤ I.service v) ∧
  I.demand .orig = 0 ∧ I.demand .dest = 0 ∧ I.service .orig = 0 ∧ I.service .dest = 0 ∧
  (∀ v, 0 ≤ I.earliest v ∧ I.earliest v ≤ I.latest v ∧ I.latest v ≤ I.horizon) ∧
  (∀ e ∈ I.arcs, e.1 ≠ e.2 ∧ e.1 ≠ .dest ∧ e.2 ≠ .orig) ∧
  ∀ e ∈ I.arcs, (I.ttf e.1 e.2).Dom = I.arcDomain ∧ IsLCPWL (I.ttf e.1 e.2) ∧
    (∀ t ∈ I.arcDomain, 0 ≤ evalTotal (I.ttf e.1 e.2) t) ∧
    MonotoneOn (evalTotal (I.arcATF e.1 e.2)) I.arcDomain ∧
    ∃ β, RepresentsChain β (I.arcATF e.1 e.2) ∧ β.length ≤ I.bpBound

theorem isWellPosed_def (I : RoutingInstance C) :
    I.IsWellPosed = (Nonempty C ∧ 0 ≤ I.arcLower ∧ I.arcLower ≤ I.arcUpper ∧
      I.arcUpper ≤ I.horizon ∧ 0 < I.fleetBound ∧ 0 < I.capacity ∧ 0 < I.bpBound ∧
      0 ≤ I.fleetCost ∧ (∀ v, 0 ≤ I.demand v ∧ 0 ≤ I.service v) ∧
      I.demand .orig = 0 ∧ I.demand .dest = 0 ∧ I.service .orig = 0 ∧ I.service .dest = 0 ∧
      (∀ v, 0 ≤ I.earliest v ∧ I.earliest v ≤ I.latest v ∧ I.latest v ≤ I.horizon) ∧
      (∀ e ∈ I.arcs, e.1 ≠ e.2 ∧ e.1 ≠ .dest ∧ e.2 ≠ .orig) ∧
      ∀ e ∈ I.arcs, (I.ttf e.1 e.2).Dom = I.arcDomain ∧ IsLCPWL (I.ttf e.1 e.2) ∧
        (∀ t ∈ I.arcDomain, 0 ≤ evalTotal (I.ttf e.1 e.2) t) ∧
        MonotoneOn (evalTotal (I.arcATF e.1 e.2)) I.arcDomain ∧
        ∃ β, RepresentsChain β (I.arcATF e.1 e.2) ∧ β.length ≤ I.bpBound) := rfl

@[grind =]
theorem isWellPosed_iff {I : RoutingInstance C} :
    I.IsWellPosed ↔ (Nonempty C ∧ 0 ≤ I.arcLower ∧ I.arcLower ≤ I.arcUpper ∧
      I.arcUpper ≤ I.horizon ∧ 0 < I.fleetBound ∧ 0 < I.capacity ∧ 0 < I.bpBound ∧
      0 ≤ I.fleetCost ∧ (∀ v, 0 ≤ I.demand v ∧ 0 ≤ I.service v) ∧
      I.demand .orig = 0 ∧ I.demand .dest = 0 ∧ I.service .orig = 0 ∧ I.service .dest = 0 ∧
      (∀ v, 0 ≤ I.earliest v ∧ I.earliest v ≤ I.latest v ∧ I.latest v ≤ I.horizon) ∧
      (∀ e ∈ I.arcs, e.1 ≠ e.2 ∧ e.1 ≠ .dest ∧ e.2 ≠ .orig) ∧
      ∀ e ∈ I.arcs, (I.ttf e.1 e.2).Dom = I.arcDomain ∧ IsLCPWL (I.ttf e.1 e.2) ∧
        (∀ t ∈ I.arcDomain, 0 ≤ evalTotal (I.ttf e.1 e.2) t) ∧
        MonotoneOn (evalTotal (I.arcATF e.1 e.2)) I.arcDomain ∧
        ∃ β, RepresentsChain β (I.arcATF e.1 e.2) ∧ β.length ≤ I.bpBound) := Iff.rfl

/-- Explicit characterization of feasible departure times along a valid path `p` in a well-posed
instance: `t ∈ (I.pathRTF p).Dom` if and only if `t` belongs to the base domain at `p.head hp_ne`
and, at every transition `p[k] → p[k+1]`, the prefix ready time lies in `I.arcDomain` and the
arrival time along `(p[k], p[k+1])` does not exceed `I.latest p[k+1]`. -/
theorem mem_dom_pathRTF_iff (I : RoutingInstance C) (hI : I.IsWellPosed) {p : List (Vertex C)}
    (hp_ne : p ≠ []) (hp_chain : p.IsChain (fun u v ↦ (u, v) ∈ I.arcs)) (t : ℝ) :
    t ∈ (I.pathRTF p).Dom ↔ t ∈ I.pathBaseDom (p.head hp_ne) ∧
      ∀ (k : ℕ) (hk : k + 1 < p.length),
        evalTotal (I.pathRTF (p.take (k + 1))) t ∈ I.arcDomain ∧
          evalTotal (I.arcATF (p[k]'(Nat.lt_of_succ_lt hk)) (p[k + 1]'hk))
            (evalTotal (I.pathRTF (p.take (k + 1))) t) ≤ I.latest (p[k + 1]'hk) := by
  induction p using List.reverseRecOn with
  | nil => exact False.elim (hp_ne rfl)
  | append_singleton p' w ih =>
    cases p' with
    | nil =>
      simp only [List.nil_append, pathRTF_singleton, dom_idOn, List.head_cons,
        List.length_singleton]
      exact ⟨fun h ↦ ⟨h, fun _ hk ↦ False.elim (by omega)⟩, fun h ↦ h.1⟩
    | cons v₀ vs =>
      have hp'_ne : v₀ :: vs ≠ [] := List.cons_ne_nil _ _
      have hp'_chain : (v₀ :: vs).IsChain (fun a b ↦ (a, b) ∈ I.arcs) :=
        (List.isChain_append.1 hp_chain).1
      have hlast_arc : ((v₀ :: vs).getLast hp'_ne, w) ∈ I.arcs :=
        (List.isChain_append.1 hp_chain).2.2 _ (List.getLast?_eq_some_getLast hp'_ne) _ rfl
      have hw_ne_orig : w ≠ .orig := (hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hlast_arc).2.2
      have hdom_w : (I.vertexRTF w).Dom = Set.Icc 0 (I.latest w) := by
        cases w with
        | orig => exact False.elim (hw_ne_orig rfl)
        | dest => simp [vertexRTF_dest]
        | cust c => exact I.dom_vertexRTF_cust c
      obtain ⟨hdom_ttf, _, hnonneg, _, _⟩ := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ hlast_arc
      have hdom_atf : (I.arcATF ((v₀ :: vs).getLast hp'_ne) w).Dom = I.arcDomain := by
        rw [I.dom_arcATF, hdom_ttf]
      have hstep : t ∈ (I.pathRTF ((v₀ :: vs) ++ [w])).Dom ↔
          t ∈ (I.pathRTF (v₀ :: vs)).Dom ∧
          evalTotal (I.pathRTF (v₀ :: vs)) t ∈ I.arcDomain ∧
          evalTotal (I.arcATF ((v₀ :: vs).getLast hp'_ne) w)
            (evalTotal (I.pathRTF (v₀ :: vs)) t) ≤ I.latest w := by
        rw [I.pathRTF_append_singleton hp'_ne w, dom_comp_eq, dom_comp_eq]
        simp only [Set.mem_sep_iff]
        refine ⟨fun ⟨⟨ht_p, ht_atf⟩, ht_w⟩ ↦ ?_, fun ⟨ht_p, ht_arc, ht_le⟩ ↦ ?_⟩
        · have harc : evalTotal (I.pathRTF (v₀ :: vs)) t ∈ I.arcDomain := hdom_atf ▸ ht_atf
          have hmem_comp : t ∈
              ((I.arcATF ((v₀ :: vs).getLast hp'_ne) w).comp (I.pathRTF (v₀ :: vs))).Dom := by
            rw [dom_comp_eq]; exact ⟨ht_p, ht_atf⟩
          rw [evalTotal_comp hmem_comp, hdom_w] at ht_w
          exact ⟨ht_p, harc, ht_w.2⟩
        · have ht_atf : evalTotal (I.pathRTF (v₀ :: vs)) t ∈
              (I.arcATF ((v₀ :: vs).getLast hp'_ne) w).Dom := hdom_atf.symm ▸ ht_arc
          have hmem_comp : t ∈
              ((I.arcATF ((v₀ :: vs).getLast hp'_ne) w).comp (I.pathRTF (v₀ :: vs))).Dom := by
            rw [dom_comp_eq]; exact ⟨ht_p, ht_atf⟩
          refine ⟨⟨ht_p, ht_atf⟩, ?_⟩
          rw [evalTotal_comp hmem_comp, hdom_w]
          have hx_ttf : evalTotal (I.pathRTF (v₀ :: vs)) t ∈
              (I.ttf ((v₀ :: vs).getLast hp'_ne) w).Dom := hdom_ttf.symm ▸ ht_arc
          refine ⟨?_, ht_le⟩
          rw [I.evalTotal_arcATF _ _ hx_ttf]
          have hx_ge : 0 ≤ evalTotal (I.pathRTF (v₀ :: vs)) t :=
            hI.2.1.trans (I.arcDomain_def ▸ ht_arc).1
          exact add_nonneg hx_ge (hnonneg _ ht_arc)
      rw [hstep, ih hp'_ne hp'_chain]
      have hhead : ((v₀ :: vs) ++ [w]).head hp_ne = (v₀ :: vs).head hp'_ne := by simp
      rw [hhead]
      refine ⟨fun ⟨⟨hbase, hprev⟩, hlast_dom, hlast_le⟩ ↦ ⟨hbase, fun k hk ↦ ?_⟩,
        fun ⟨hbase, hall⟩ ↦ ⟨⟨hbase, fun k hk ↦ ?_⟩, ?_⟩⟩
      · have hlen_app : ((v₀ :: vs) ++ [w]).length = (v₀ :: vs).length + 1 := by simp
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 (hlen_app ▸ hk)) with hlt | heq
        · have htake : ((v₀ :: vs) ++ [w]).take (k + 1) = (v₀ :: vs).take (k + 1) :=
            List.take_append_of_le_length hlt.le
          have hk0 : ((v₀ :: vs) ++ [w])[k]'(Nat.lt_of_succ_lt hk) =
              (v₀ :: vs)[k]'(Nat.lt_of_succ_lt hlt) := List.getElem_append_left _
          have hk1 : ((v₀ :: vs) ++ [w])[k + 1]'hk = (v₀ :: vs)[k + 1]'hlt :=
            List.getElem_append_left _
          rw [htake, hk0, hk1]; exact hprev k hlt
        · have hk_eq : k = vs.length := by simp at heq; omega
          subst hk_eq
          have htake : ((v₀ :: vs) ++ [w]).take (vs.length + 1) = v₀ :: vs := by simp
          have hk0 : ((v₀ :: vs) ++ [w])[vs.length]'(Nat.lt_of_succ_lt hk) =
              (v₀ :: vs).getLast hp'_ne := by
            rw [List.getElem_append_left (by simp), List.getLast_eq_getElem]
            simp
          have hk1 : ((v₀ :: vs) ++ [w])[vs.length + 1]'hk = w := by simp
          rw [htake, hk0, hk1]; exact ⟨hlast_dom, hlast_le⟩
      · have hk_le : k + 1 ≤ (v₀ :: vs).length := hk.le
        have hk' : k + 1 < ((v₀ :: vs) ++ [w]).length :=
          lt_of_lt_of_le hk (by simp)
        have h := hall k hk'
        have htake : ((v₀ :: vs) ++ [w]).take (k + 1) = (v₀ :: vs).take (k + 1) :=
          List.take_append_of_le_length hk_le
        have hk0 : ((v₀ :: vs) ++ [w])[k]'(Nat.lt_of_succ_lt hk') =
            (v₀ :: vs)[k]'(Nat.lt_of_succ_lt hk) := List.getElem_append_left _
        have hk1 : ((v₀ :: vs) ++ [w])[k + 1]'hk' = (v₀ :: vs)[k + 1]'hk :=
          List.getElem_append_left _
        rwa [htake, hk0, hk1] at h
      · have hk' : vs.length + 1 < ((v₀ :: vs) ++ [w]).length := by simp
        have h := hall vs.length hk'
        have htake : ((v₀ :: vs) ++ [w]).take (vs.length + 1) = v₀ :: vs := by simp
        have hk0 : ((v₀ :: vs) ++ [w])[vs.length]'(Nat.lt_of_succ_lt hk') =
            (v₀ :: vs).getLast hp'_ne := by
          rw [List.getElem_append_left (by simp), List.getLast_eq_getElem]
          simp
        have hk1 : ((v₀ :: vs) ++ [w])[vs.length + 1]'hk' = w := by simp
        rwa [htake, hk0, hk1] at h

/-- Feasibility of a vertex path `p`: non-empty, valid arc chain in `I.arcs`, elementary (`Nodup`),
respecting vehicle capacity `I.capacity`, and having at least one feasible departure time. -/
def IsFeasiblePath (I : RoutingInstance C) (p : List (Vertex C)) : Prop :=
  p ≠ [] ∧ p.IsChain (fun u v ↦ (u, v) ∈ I.arcs) ∧ p.Nodup ∧
  (p.map I.demand).sum ≤ I.capacity ∧ (I.pathRTF p).Dom.Nonempty

theorem isFeasiblePath_def (I : RoutingInstance C) (p : List (Vertex C)) :
    I.IsFeasiblePath p = (p ≠ [] ∧ p.IsChain (fun u v ↦ (u, v) ∈ I.arcs) ∧ p.Nodup ∧
      (p.map I.demand).sum ≤ I.capacity ∧ (I.pathRTF p).Dom.Nonempty) := rfl

@[grind =]
theorem isFeasiblePath_iff {I : RoutingInstance C} {p : List (Vertex C)} :
    I.IsFeasiblePath p ↔ (p ≠ [] ∧ p.IsChain (fun u v ↦ (u, v) ∈ I.arcs) ∧ p.Nodup ∧
      (p.map I.demand).sum ≤ I.capacity ∧ (I.pathRTF p).Dom.Nonempty) := Iff.rfl

/-- Feasibility of a route represented by its customer sequence `rC` ($\Omega$): serves at least
one customer (`rC ≠ []`) and yields a feasible path `RouteVertices rC`. -/
def IsFeasibleRoute (I : RoutingInstance C) (rC : List C) : Prop :=
  rC ≠ [] ∧ I.IsFeasiblePath (RouteVertices rC)

theorem isFeasibleRoute_def (I : RoutingInstance C) (rC : List C) :
    I.IsFeasibleRoute rC = (rC ≠ [] ∧ I.IsFeasiblePath (RouteVertices rC)) := rfl

@[grind =]
theorem isFeasibleRoute_iff {I : RoutingInstance C} {rC : List C} :
    I.IsFeasibleRoute rC ↔ rC ≠ [] ∧ I.IsFeasiblePath (RouteVertices rC) := Iff.rfl

/-- Feasibility of a DM-TDVRPTW solution `S : Finset (List C)`: uses at most `I.fleetBound`
feasible routes whose customer lists partition `C`. -/
def IsFeasibleSolution (I : RoutingInstance C) (S : Finset (List C)) : Prop :=
  S.card ≤ I.fleetBound ∧ (∀ rC ∈ S, I.IsFeasibleRoute rC) ∧ ∀ c : C, ∃! rC ∈ S, c ∈ rC

theorem isFeasibleSolution_def (I : RoutingInstance C) (S : Finset (List C)) :
    I.IsFeasibleSolution S =
      (S.card ≤ I.fleetBound ∧ (∀ rC ∈ S, I.IsFeasibleRoute rC) ∧ ∀ c : C, ∃! rC ∈ S, c ∈ rC) :=
  rfl

@[grind =]
theorem isFeasibleSolution_iff {I : RoutingInstance C} {S : Finset (List C)} :
    I.IsFeasibleSolution S ↔
      (S.card ≤ I.fleetBound ∧ (∀ rC ∈ S, I.IsFeasibleRoute rC) ∧ ∀ c : C, ∃! rC ∈ S, c ∈ rC) :=
  Iff.rfl

/-- Total route-duration objective $\sum_{\mathbf{r} \in \mathcal{S}} \Delta_{\mathbf{r}}^{*}$. -/
noncomputable def durationObjective (I : RoutingInstance C) (S : Finset (List C)) : ℝ :=
  ∑ rC ∈ S, I.routeMinDuration rC

theorem durationObjective_def (I : RoutingInstance C) (S : Finset (List C)) :
    I.durationObjective S = ∑ rC ∈ S, I.routeMinDuration rC := rfl

@[simp, grind =]
theorem durationObjective_empty (I : RoutingInstance C) : I.durationObjective ∅ = 0 := by
  simp [durationObjective]

/-- Fleet-cost plus total duration objective
$c_{\mathrm{fleet}} |\mathcal{S}| + \sum_{\mathbf{r} \in \mathcal{S}} \Delta_{\mathbf{r}}^{*}$. -/
noncomputable def fleetCostDurationObjective (I : RoutingInstance C) (S : Finset (List C)) : ℝ :=
  I.fleetCost * (S.card : ℝ) + I.durationObjective S

theorem fleetCostDurationObjective_def (I : RoutingInstance C) (S : Finset (List C)) :
    I.fleetCostDurationObjective S = I.fleetCost * (S.card : ℝ) + I.durationObjective S := rfl

@[simp, grind =]
theorem fleetCostDurationObjective_empty (I : RoutingInstance C) :
    I.fleetCostDurationObjective ∅ = 0 := by
  simp [fleetCostDurationObjective]

/-- When `I.fleetCost = 0`, `fleetCostDurationObjective` reduces to `durationObjective`. -/
@[simp, grind =]
theorem fleetCostDurationObjective_of_fleetCost_eq_zero {I : RoutingInstance C}
    (h : I.fleetCost = 0) (S : Finset (List C)) :
    I.fleetCostDurationObjective S = I.durationObjective S := by
  simp [fleetCostDurationObjective, h]

/-- Joint non-vacuity witness: there exists a well-posed DM-TDVRPTW instance admitting a feasible
solution. -/
theorem exists_isWellPosed_and_isFeasibleSolution :
    ∃ (I : RoutingInstance Unit) (S : Finset (List Unit)),
      I.IsWellPosed ∧ I.IsFeasibleSolution S := by
  let zeroTTF : ℝ →. ℝ := PFun.res (fun _ ↦ 0) (Set.Icc 0 1)
  let I : RoutingInstance Unit := {
    horizon := 1, arcLower := 0, arcUpper := 1,
    fleetBound := 1, capacity := 1, bpBound := 2, fleetCost := 0,
    demand := fun | .cust () => 1 | _ => 0,
    service := fun _ ↦ 0,
    earliest := fun _ ↦ 0,
    latest := fun _ ↦ 1,
    arcs := {(.orig, .cust ()), (.cust (), .dest)},
    ttf := fun _ _ ↦ zeroTTF }
  have hzero_dom : zeroTTF.Dom = Set.Icc 0 1 := dom_res_eq _ _
  have hatf : ∀ i j, I.arcATF i j = idOn (Set.Icc 0 1) := fun i j ↦
    ext_dom_evalTotal.2 ⟨by simp [I, arcATF, hzero_dom, dom_res_eq], fun t ht ↦ by
      have ht' : t ∈ Set.Icc 0 1 := by simpa [I, hzero_dom] using ht
      rw [evalTotal_arcATF I i j (by simpa [I, hzero_dom] using ht'),
        evalTotal_res ht', add_zero, evalTotal_idOn ht']⟩
  have hzero_lcpwl : IsLCPWL zeroTTF := by
    have hdur : durationFun (idOn (Set.Icc 0 1)) = zeroTTF :=
      ext_dom_evalTotal.2 ⟨by simp [hzero_dom], fun t ht ↦ by
        have ht' : t ∈ Set.Icc 0 1 := by simpa using ht
        rw [evalTotal_durationFun (by simpa using ht'), evalTotal_idOn ht', sub_self,
          evalTotal_res ht']⟩
    exact hdur ▸ isLCPWL_durationFun (isNDCPWLF_idOn_Icc 0 1).isNDLCF.isLCPWL
  refine ⟨I, {[()]}, ?_, ?_⟩
  · refine ⟨⟨()⟩, le_rfl, zero_le_one, le_rfl, Nat.one_pos, zero_lt_one, Nat.two_pos, le_rfl,
      fun v ↦ ⟨by cases v <;> norm_num [I], le_rfl⟩, rfl, rfl, rfl, rfl,
      fun _ ↦ ⟨le_rfl, zero_le_one, le_rfl⟩, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.1 he with rfl | he'
      · decide
      · rw [Finset.mem_singleton.1 he']; decide
    · intro e _
      refine ⟨hzero_dom, hzero_lcpwl, fun t ht ↦ by
          dsimp only [I, zeroTTF]; rw [evalTotal_res (by simpa [I, arcDomain] using ht)], ?_,
        [(0, 0), (1, 1)], hatf e.1 e.2 ▸ selectedFun_pair_id zero_lt_one, le_rfl⟩
      rw [hatf]
      exact (isNDCPWLF_idOn_Icc 0 1).isNDLCF.monotoneOn
  · refine ⟨le_rfl, fun rC hrC ↦ ?_,
      fun () ↦ ⟨[()], by simp, fun _ hrC ↦ Finset.mem_singleton.1 hrC.1⟩⟩
    rw [Finset.mem_singleton.1 hrC]
    refine ⟨by simp, by simp, ?_, by decide, by norm_num [RouteVertices, I], ?_⟩
    · simp [RouteVertices, I]
    · refine ⟨0, ?_⟩
      have hc : I.vertexRTF (.cust ()) = idOn (Set.Icc 0 1) :=
        ext_dom_evalTotal.2 ⟨by simp [I], fun t ht ↦ by
          have ht' : t ∈ Set.Icc 0 1 := by simpa [I] using ht
          rw [evalTotal_vertexRTF_cust I () (by simpa [I] using ht'), evalTotal_idOn ht']
          simp [I, max_eq_left ht'.1]⟩
      have hp : I.pathRTF (RouteVertices [()]) = idOn (Set.Icc 0 1) := by
        have hbase : I.pathBaseDom .orig = Set.Icc 0 1 := by simp [I, arcDomain]
        have hd : I.vertexRTF .dest = idOn (Set.Icc 0 1) := by simp [I]
        have hid_comp : (idOn (Set.Icc 0 1)).comp (idOn (Set.Icc 0 1)) = idOn (Set.Icc 0 1) :=
          ext_dom_evalTotal.2 ⟨by
            rw [dom_comp_eq]; ext t; simp only [dom_idOn, Set.mem_sep_iff]
            exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rwa [evalTotal_idOn h]⟩⟩,
            fun t ht ↦ by
              have ht' : t ∈ Set.Icc 0 1 := by rw [dom_comp_eq] at ht; exact ht.1
              rw [evalTotal_comp ht, evalTotal_idOn ht', evalTotal_idOn ht']⟩
        simp only [RouteVertices, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          pathRTF, List.foldl_cons, List.foldl_nil, hbase, hatf, hc, hd, hid_comp]
      rw [hp, dom_idOn]
      exact ⟨le_rfl, zero_le_one⟩

end RoutingInstance

end Papers.arxiv_2609_29597
