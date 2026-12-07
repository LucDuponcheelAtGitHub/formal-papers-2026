module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Fairfax-Ball, "The stacking number of
   a tree", arXiv:2609.31811 (v1), https://arxiv.org/abs/2609.31811. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31811.Messages
public import Papers.arxiv_2609_31811.Obstruction
public import Papers.arxiv_2609_31811.UpperBound

/-!
# The Stacking Formula, Extremal Characterizations, and Boundary Conventions

This module completes the formalization of John Fairfax-Ball, *"The stacking number of a tree"*
(`arXiv:2609.31811v2`), assembling Sections 3–5 into the main results of Section 1, Section 4,
Section 5, and Section 6 (`main.tex:70–80, 146–191`, `sections/obstruction.tex:39–74`,
`sections/upper.tex:429–432`):

- Full Theorem 4.1 (`thm:obstruction`) and Corollary 4.2 (`cor:extremal-obstruction`), including
  nonstackability of the extremal zero-score configuration $C_r$;
- Concluding consequences of Theorem 5.11 (`thm:mass-bound`) and Theorem 3.3 (`thm:root-score`):
  every nonstackable configuration has mass at most $\mathrm{estim}(T) - 1$, and $\mathrm{estim}(T)$
  is an admissible exact-size stacking threshold;
- Lemma 6.1 (`lem:upward`): upward closure of exact-size stacking thresholds on connected graphs
  with at least two vertices;
- Theorem 1.1 (`thm:main`): $\mathrm{stack}(T) = \mathrm{estim}(T)$ for every finite tree $T$ with
  at least two vertices;
- Corollary 6.2 (`cor:zero-extremal`): equality of maximum nonstackable mass, maximum zero-score
  mass, and $\mathrm{estim}(T) - 1$;
- Boundary convention for the singleton tree $K_1$: $\mathrm{stack}(K_1) = 2$ while
  $\mathrm{estim}(K_1) = 1$;
- Non-vacuity witness on the three-vertex path tree $P_3$ showing that all standing hypotheses
  hold jointly on a nontrivial tree with internal and leaf vertices, with
  $\mathrm{stack}(P_3) = \mathrm{estim}(P_3) = 7$.
-/

public section

namespace Papers.arxiv_2609_31811

open SimpleGraph Finset

variable {V : Type*}

/-! ## Section 4 completion: Nonstackability of the extremal zero-score configuration -/

/-- The extremal zero-score configuration $C_r$ is nonstackable
(`sections/obstruction.tex:44, 65`, Theorem 4.1). -/
theorem not_isStackable_obstructionConfig [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hT : G.IsTree) (r : V) :
    ¬ IsStackable G (obstructionConfig G r) := by
  rw [not_isStackable_iff_forall_rootScore_nonpos hT]
  intro v
  rw [rootScore_obstructionConfig hT r v]

/-- **Theorem 4.1 (`thm:obstruction`, full statement)** (`sections/obstruction.tex:39–45`):
for any finite tree $T$ with at least two vertices and any root $r \in V(T)$, the configuration
$C_r$ satisfies $S_v(C_r) = 0$ for all $v \in V(T)$, $|C_r| = E_T(r) - 1$, and $C_r$ is
nonstackable. -/
theorem obstructionConfig_spec [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hT : G.IsTree) (r : V) :
    (∀ v : V, rootScore G (obstructionConfig G r) v = 0) ∧
      pebblingSize (obstructionConfig G r) = rootedEstimator G r - 1 ∧
      ¬ IsStackable G (obstructionConfig G r) :=
  ⟨rootScore_obstructionConfig hT r, pebblingSize_obstructionConfig G r,
    not_isStackable_obstructionConfig hT r⟩

/-- **Corollary 4.2 (`cor:extremal-obstruction`, full statement)**
(`sections/obstruction.tex:68–74`): on any finite tree $T$ with at least two vertices, there is a
nonstackable configuration of mass $\mathrm{estim}(T) - 1$ whose rooted score is zero at every
vertex. -/
theorem exists_not_isStackable_zero_score_mass_estim_sub_one [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hT : G.IsTree) :
    ∃ C : V → ℕ,
      ¬ IsStackable G C ∧ pebblingSize C = estim G - 1 ∧ ∀ v : V, rootScore G C v = 0 := by
  obtain ⟨r, hr⟩ := exists_rootedEstimator_eq_estim G
  refine ⟨obstructionConfig G r, not_isStackable_obstructionConfig hT r, ?_,
    rootScore_obstructionConfig hT r⟩
  rw [pebblingSize_obstructionConfig, hr]

/-! ## Section 5 completion: Mass bound for nonstackable configurations -/

/-- Every nonstackable configuration on a finite tree $T$ with at least two vertices has mass at
most $\mathrm{estim}(T) - 1$ (`sections/upper.tex:429–431`). -/
theorem pebblingSize_le_estim_sub_one_of_not_isStackable [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hT : G.IsTree) {C : V → ℕ} (hns : ¬ IsStackable G C) :
    pebblingSize C ≤ estim G - 1 :=
  pebblingSize_le_estim_sub_one_of_rootScore_nonpos hT
    ((not_isStackable_iff_forall_rootScore_nonpos hT C).mp hns)

/-- Every configuration of mass at least $\mathrm{estim}(T)$ on a finite tree $T$ with at least
two vertices is stackable (`sections/upper.tex:431–432`, `main.tex:163–164`). -/
theorem isStackable_of_estim_le_pebblingSize [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hT : G.IsTree) {C : V → ℕ} (hmass : estim G ≤ pebblingSize C) :
    IsStackable G C := by
  by_contra hns
  have hle := pebblingSize_le_estim_sub_one_of_not_isStackable hT hns
  have h3 : 3 ≤ estim G := three_le_estim hT.connected
  omega

/-- For any finite tree $T$ with at least two vertices, $\mathrm{estim}(T)$ is an admissible
exact-size stacking threshold (`main.tex:123–124, 163–165`). -/
theorem isStackingThreshold_estim [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hT : G.IsTree) :
    IsStackingThreshold G (estim G) := by
  rw [isStackingThreshold_iff]
  have h3 : 3 ≤ estim G := three_le_estim hT.connected
  exact ⟨by omega, fun C hmass ↦ isStackable_of_estim_le_pebblingSize hT hmass.ge⟩

/-! ## Section 6: Upward closure and the stacking formula -/

/-- **Lemma 6.1 (`lem:upward`)** (`main.tex:148–160`):
let $G$ be a connected graph on $n \ge 2$ vertices. If $t \ge 2$ and every configuration of mass
$t$ is stackable, then $t > n$ and every configuration of mass $t + 1$ is stackable. -/
theorem upward_stacking_threshold [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) {t : ℕ} (ht : IsStackingThreshold G t) :
    Fintype.card V < t ∧ IsStackingThreshold G (t + 1) := by
  classical
  rcases isStackingThreshold_iff.mp ht with ⟨ht2, hstack_t⟩
  have hcard_lt : Fintype.card V < t := by
    by_contra hle
    push Not at hle
    obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
      (by simpa using hle)
    let C : V → ℕ := fun v ↦ if v ∈ S then 1 else 0
    have hC_mass : pebblingSize C = t := by
      rw [pebblingSize_def]
      simp [C, hScard]
    obtain ⟨r, hr_stack⟩ := isStackable_iff.mp (hstack_t C hC_mass)
    obtain ⟨C', hsteps, hstacked⟩ := stackableAt_iff.mp hr_stack
    have hlt2 : ∀ v : V, C v < 2 := by
      intro v
      dsimp only [C]
      split_ifs <;> omega
    have hC'_eq : C' = C := hsteps.eq_of_forall_lt_two hlt2
    subst hC'_eq
    have h1_lt : 1 < #S := by omega
    obtain ⟨v, hvS, hvr⟩ := Finset.exists_mem_ne h1_lt r
    have hCv0 : C v = 0 := (isStackedAt_iff.mp hstacked).2 v hvr
    simp [C, hvS] at hCv0
  refine ⟨hcard_lt, isStackingThreshold_iff.mpr ⟨by omega, fun C hmass ↦ ?_⟩⟩
  have hex2 : ∃ u : V, 2 ≤ C u := by
    by_contra h
    push Not at h
    have hle1 : ∀ v : V, C v ≤ 1 := fun v ↦ by have := h v; omega
    have hsum_le : pebblingSize C ≤ Fintype.card V := by
      rw [pebblingSize_def]
      calc
        ∑ v : V, C v ≤ ∑ _ : V, 1 := Finset.sum_le_sum fun v _ ↦ hle1 v
        _ = Fintype.card V := by simp
    omega
  obtain ⟨u, hu2⟩ := hex2
  have hdeg_pos : 1 ≤ G.degree u := one_le_degree_of_connected hconn u
  have hnb_nonempty : (G.neighborFinset u).Nonempty := by
    rw [← Finset.card_pos, SimpleGraph.card_neighborFinset_eq_degree]
    omega
  obtain ⟨v, hv⟩ := hnb_nonempty
  have hadj : G.Adj u v := (G.mem_neighborFinset u v).mp hv
  let C₁ : V → ℕ := pebblingMove C u v
  have hstep : G.PebblingStep C C₁ := pebblingStep_pebblingMove hadj hu2
  have hmass₁ : pebblingSize C₁ = t := by
    have hdec : pebblingSize C₁ + 1 = pebblingSize C := hstep.pebblingSize_add_one
    omega
  obtain ⟨r, hr_stack⟩ := isStackable_iff.mp (hstack_t C₁ hmass₁)
  obtain ⟨C', hsteps₁, hstacked⟩ := stackableAt_iff.mp hr_stack
  exact isStackable_iff.mpr
    ⟨r, stackableAt_iff.mpr ⟨C', PebblingSteps.head hstep hsteps₁, hstacked⟩⟩

/-- Iterated upward closure of exact-size stacking thresholds on a connected graph on at least two
vertices (`main.tex:167–170`). -/
theorem isStackingThreshold_of_le [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) {t s : ℕ} (ht : IsStackingThreshold G t) (hts : t ≤ s) :
    IsStackingThreshold G s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hts
  clear hts
  induction k with
  | zero => simpa using ht
  | succ k ih =>
    simpa [Nat.add_assoc] using (upward_stacking_threshold hconn ih).2

/-- **Theorem 1.1 (`thm:main`)** (`main.tex:75–80, 162–171`):
for every finite tree $T$ with at least two vertices,
$$\mathrm{stack}(T) = \mathrm{estim}(T).$$ -/
theorem stackingNumber_eq_estim [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hT : G.IsTree) :
    stackingNumber G = estim G := by
  rw [stackingNumber_def]
  have hmem : estim G ∈ {t : ℕ | IsStackingThreshold G t} := isStackingThreshold_estim hT
  have hle : sInf {t : ℕ | IsStackingThreshold G t} ≤ estim G := Nat.sInf_le hmem
  have hge : estim G ≤ sInf {t : ℕ | IsStackingThreshold G t} := by
    refine le_csInf ⟨estim G, hmem⟩ fun t ht ↦ ?_
    by_contra hlt
    push Not at hlt
    have hle_sub : t ≤ estim G - 1 := by omega
    have hthresh_sub : IsStackingThreshold G (estim G - 1) :=
      isStackingThreshold_of_le hT.connected ht hle_sub
    obtain ⟨C, hns, hmass, -⟩ := exists_not_isStackable_zero_score_mass_estim_sub_one hT
    exact hns ((isStackingThreshold_iff.mp hthresh_sub).2 C hmass)
  exact le_antisymm hle hge

/-- Explicit cardinality-bound form of Theorem 1.1 (`main.tex:197–204`):
if `2 ≤ Fintype.card V` and `G` is a tree on `V`, then `stackingNumber G = estim G`. -/
theorem stackingNumber_eq_estim_of_two_le_card [Fintype V] {G : SimpleGraph V}
    (hcard : 2 ≤ Fintype.card V) (hT : G.IsTree) :
    stackingNumber G = estim G := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact stackingNumber_eq_estim hT

/-! ## Corollary 6.2: Exact extremal mass characterization -/

/-- The maximum mass of a nonstackable configuration on a nontrivial finite tree is
$\mathrm{estim}(T) - 1$ (`main.tex:174–186`, Corollary 6.2). -/
theorem isGreatest_pebblingSize_not_isStackable [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hT : G.IsTree) :
    IsGreatest {m : ℕ | ∃ C : V → ℕ, ¬ IsStackable G C ∧ pebblingSize C = m} (estim G - 1) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hns, hmass, -⟩ := exists_not_isStackable_zero_score_mass_estim_sub_one hT
    exact ⟨C, hns, hmass⟩
  · rintro m ⟨C, hns, rfl⟩
    exact pebblingSize_le_estim_sub_one_of_not_isStackable hT hns

/-- The maximum mass of an everywhere-zero-score configuration on a nontrivial finite tree is
$\mathrm{estim}(T) - 1$ (`main.tex:174–186`, Corollary 6.2). -/
theorem isGreatest_pebblingSize_zero_score [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hT : G.IsTree) :
    IsGreatest {m : ℕ | ∃ C : V → ℕ, (∀ v : V, rootScore G C v = 0) ∧ pebblingSize C = m}
      (estim G - 1) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨C, -, hmass, hzero⟩ := exists_not_isStackable_zero_score_mass_estim_sub_one hT
    exact ⟨C, hzero, hmass⟩
  · rintro m ⟨C, hzero, rfl⟩
    exact pebblingSize_le_estim_sub_one_of_rootScore_nonpos hT fun v ↦ (hzero v).le

/-- **Corollary 6.2 (`cor:zero-extremal`)** (`main.tex:174–186`):
for every nontrivial finite tree $T$,
$$\max\{|C| : C \text{ is not stackable}\}
  = \max\{|C| : S_v(C) = 0 \text{ for every } v\}
  = \mathrm{estim}(T) - 1.$$ -/
theorem sSup_pebblingSize_not_isStackable_eq_zero_score_and_estim_sub_one [Fintype V]
    [Nontrivial V] {G : SimpleGraph V} (hT : G.IsTree) :
    sSup {m : ℕ | ∃ C : V → ℕ, ¬ IsStackable G C ∧ pebblingSize C = m} =
      sSup {m : ℕ | ∃ C : V → ℕ, (∀ v : V, rootScore G C v = 0) ∧ pebblingSize C = m} ∧
    sSup {m : ℕ | ∃ C : V → ℕ, (∀ v : V, rootScore G C v = 0) ∧ pebblingSize C = m} =
      estim G - 1 := by
  have h1 :
      sSup {m : ℕ | ∃ C : V → ℕ, ¬ IsStackable G C ∧ pebblingSize C = m} = estim G - 1 :=
    (isGreatest_pebblingSize_not_isStackable hT).csSup_eq
  have h2 :
      sSup {m : ℕ | ∃ C : V → ℕ, (∀ v : V, rootScore G C v = 0) ∧ pebblingSize C = m} =
        estim G - 1 :=
    (isGreatest_pebblingSize_zero_score hT).csSup_eq
  exact ⟨h1.trans h2.symm, h2⟩

/-! ## Boundary convention for the singleton tree $K_1$ -/

/-- On a one-vertex graph, every configuration of positive mass is already stacked
(`main.tex:188`). -/
theorem isStackedAt_of_unique_of_pebblingSize_pos [Fintype V] [Unique V] {C : V → ℕ}
    (hpos : 0 < pebblingSize C) :
    IsStackedAt C default := by
  rw [pebblingSize_def, Fintype.sum_unique] at hpos
  exact isStackedAt_iff.mpr ⟨hpos, fun v hv ↦ (hv (Unique.eq_default v)).elim⟩

/-- On a one-vertex graph, the stacking number is $2$ under the $t \ge 2$ threshold convention
(`main.tex:70–71, 188–189`). -/
theorem stackingNumber_of_unique [Fintype V] [Unique V] (G : SimpleGraph V) :
    stackingNumber G = 2 := by
  rw [stackingNumber_def]
  have h2 : IsStackingThreshold G 2 := by
    rw [isStackingThreshold_iff]
    refine ⟨le_rfl, fun C hmass ↦ ?_⟩
    exact isStackable_iff.mpr
      ⟨default, stackableAt_iff.mpr
        ⟨C, PebblingSteps.refl C, isStackedAt_of_unique_of_pebblingSize_pos (by omega)⟩⟩
  refine le_antisymm (Nat.sInf_le h2) ?_
  exact le_csInf ⟨2, h2⟩ fun t ht ↦ (isStackingThreshold_iff.mp ht).1

/-- On a one-vertex graph, the displayed estimator evaluates to $1$
(`main.tex:71–72, 189–190`). -/
theorem estim_of_unique [Fintype V] [Unique V] (G : SimpleGraph V) :
    estim G = 1 := by
  classical
  have hdeg : G.degree (default : V) = 0 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
    rw [Unique.eq_default v]
    exact G.irrefl
  have hleaf : leafCountOutside G default = 0 := by
    classical
    rw [leafCountOutside_def, Finset.card_eq_zero]
    ext v
    simp [Unique.eq_default v]
  have hsigma : sigmaEstimator G default = 1 := by
    classical
    rw [sigmaEstimator_def, add_eq_left]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [Unique.eq_default v, hdeg]
    simp
  have hE : rootedEstimator G default = 1 := by
    rw [rootedEstimator_def, hsigma, hleaf]
  rw [estim_def]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun r _ ↦ ?_
    rw [Unique.eq_default r, hE]
  · rw [← hE]
    exact Finset.le_sup (Finset.mem_univ default)

/-- Explicit $K_1$ boundary statement (`main.tex:70–73, 188–190`):
the singleton tree `⊥ : SimpleGraph (Fin 1)` satisfies `IsTree`, `stackingNumber = 2`, and
`estim = 1`. -/
theorem singleton_tree_stackingNumber_and_estim :
    (⊥ : SimpleGraph (Fin 1)).IsTree ∧
      stackingNumber (⊥ : SimpleGraph (Fin 1)) = 2 ∧
      estim (⊥ : SimpleGraph (Fin 1)) = 1 := by
  refine ⟨⟨?_, ?_⟩, stackingNumber_of_unique _, estim_of_unique _⟩
  · refine ⟨fun u v ↦ ?_⟩
    rw [Subsingleton.elim u v]
  · intro v p hp
    cases p with
    | nil => exact hp.ne_nil rfl
    | @cons _ w _ hadj _ => exact False.elim hadj

/-! ## Non-vacuity witness on a nontrivial tree ($P_3$) -/

/-- The three-vertex path graph $P_3$ with edges $0 \sim 1$ and $1 \sim 2$, used as a concrete
non-vacuity witness for Theorem 1.1 with both leaf vertices and an internal vertex of degree $2$. -/
def pathThreeGraph : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩

lemma pathThreeGraph_adj_iff (u v : Fin 3) :
    pathThreeGraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := by rfl

private theorem pathThreeGraph_connected : pathThreeGraph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have h01 : pathThreeGraph.Adj 0 1 := by simp [pathThreeGraph_adj_iff]
  have h10 : pathThreeGraph.Adj 1 0 := h01.symm
  have h12 : pathThreeGraph.Adj 1 2 := by simp [pathThreeGraph_adj_iff]
  have h21 : pathThreeGraph.Adj 2 1 := h12.symm
  fin_cases u <;> fin_cases v
  · exact ⟨Walk.nil⟩
  · exact ⟨Walk.cons h01 Walk.nil⟩
  · exact ⟨Walk.cons h01 (Walk.cons h12 Walk.nil)⟩
  · exact ⟨Walk.cons h10 Walk.nil⟩
  · exact ⟨Walk.nil⟩
  · exact ⟨Walk.cons h12 Walk.nil⟩
  · exact ⟨Walk.cons h21 (Walk.cons h10 Walk.nil)⟩
  · exact ⟨Walk.cons h21 Walk.nil⟩
  · exact ⟨Walk.nil⟩

private theorem pathThreeGraph_isAcyclic : pathThreeGraph.IsAcyclic := by
  intro v p hp
  cases p with
  | nil => exact hp.ne_nil rfl
  | @cons _ w _ hadj₁ q =>
    cases q with
    | nil => exact hadj₁.ne rfl
    | @cons _ x _ hadj₂ r =>
      have hne_vx : v ≠ x := by
        intro h
        subst h
        have hlen := hp.three_le_length
        cases r with
        | nil => simp at hlen
        | cons _ _ =>
          have hnodup := hp.support_nodup
          simp at hnodup
      have hcycle_ne : ∀ a b c : Fin 3, pathThreeGraph.Adj a b → pathThreeGraph.Adj b c →
          a ≠ c → (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 2 ∧ b = 1 ∧ c = 0) := by
        intro a b c hab hbc hac
        fin_cases a <;> fin_cases b <;> fin_cases c <;>
          simp [pathThreeGraph_adj_iff] at hab hbc hac ⊢
      rcases hcycle_ne v w x hadj₁ hadj₂ hne_vx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · cases r with
        | @cons _ y _ hadj₃ s =>
          have hy : y = 1 := by
            fin_cases y <;> simp [pathThreeGraph_adj_iff] at hadj₃ ⊢
          subst hy
          have hnodup := hp.support_nodup
          simp at hnodup
      · cases r with
        | @cons _ y _ hadj₃ s =>
          have hy : y = 1 := by
            fin_cases y <;> simp [pathThreeGraph_adj_iff] at hadj₃ ⊢
          subst hy
          have hnodup := hp.support_nodup
          simp at hnodup

/-- The three-vertex path $P_3$ is a tree. -/
theorem pathThreeGraph_isTree : pathThreeGraph.IsTree :=
  ⟨pathThreeGraph_connected, pathThreeGraph_isAcyclic⟩

/-- Concrete non-vacuity check for Theorem 1.1 on $P_3$:
`pathThreeGraph` is a finite nontrivial tree with `stackingNumber pathThreeGraph = 7` and
`estim pathThreeGraph = 7`. -/
theorem pathThreeGraph_stackingNumber_and_estim :
    pathThreeGraph.IsTree ∧
      stackingNumber pathThreeGraph = 7 ∧
      estim pathThreeGraph = 7 := by
  classical
  have hT : pathThreeGraph.IsTree := pathThreeGraph_isTree
  have hdeg0 : pathThreeGraph.degree 0 = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : pathThreeGraph.neighborFinset 0 = {1} := by
      ext u; fin_cases u <;> simp [SimpleGraph.mem_neighborFinset, pathThreeGraph_adj_iff]
    rw [hnb, Finset.card_singleton]
  have hdeg1 : pathThreeGraph.degree 1 = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : pathThreeGraph.neighborFinset 1 = {0, 2} := by
      ext u; fin_cases u <;> simp [SimpleGraph.mem_neighborFinset, pathThreeGraph_adj_iff]
    rw [hnb]
    decide
  have hdeg2 : pathThreeGraph.degree 2 = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : pathThreeGraph.neighborFinset 2 = {1} := by
      ext u; fin_cases u <;> simp [SimpleGraph.mem_neighborFinset, pathThreeGraph_adj_iff]
    rw [hnb, Finset.card_singleton]
  have hdist01 : pathThreeGraph.dist 0 1 = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (by simp [pathThreeGraph_adj_iff])
  have hdist11 : pathThreeGraph.dist 1 1 = 0 := pathThreeGraph.dist_self
  have hdist21 : pathThreeGraph.dist 2 1 = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (by simp [pathThreeGraph_adj_iff])
  have hL : totalLeafCount pathThreeGraph = 2 := by
    rw [totalLeafCount_def]
    have hset : Finset.univ.filter (fun v : Fin 3 ↦ pathThreeGraph.degree v = 1) = {0, 2} := by
      ext v; fin_cases v <;> simp [hdeg0, hdeg1, hdeg2]
    rw [hset]
    decide
  have hfilt : Finset.univ.filter (fun v : Fin 3 ↦ 1 < pathThreeGraph.degree v) = {1} := by
    ext v; fin_cases v <;> simp [hdeg0, hdeg1, hdeg2]
  have hE0 : rootedEstimator pathThreeGraph 0 = 7 := by
    have hsub := rootedEstimator_sub_one_eq hT.connected 0
    have hpos : 1 ≤ rootedEstimator pathThreeGraph 0 := by
      rw [rootedEstimator_def]
      exact le_add_right (one_le_sigmaEstimator pathThreeGraph 0)
    rw [hL, hfilt, Finset.sum_singleton, hdeg1, hdist01] at hsub
    omega
  have hE1 : rootedEstimator pathThreeGraph 1 = 5 := by
    have hsub := rootedEstimator_sub_one_eq hT.connected 1
    have hpos : 1 ≤ rootedEstimator pathThreeGraph 1 := by
      rw [rootedEstimator_def]
      exact le_add_right (one_le_sigmaEstimator pathThreeGraph 1)
    rw [hL, hfilt, Finset.sum_singleton, hdeg1, hdist11] at hsub
    omega
  have hE2 : rootedEstimator pathThreeGraph 2 = 7 := by
    have hsub := rootedEstimator_sub_one_eq hT.connected 2
    have hpos : 1 ≤ rootedEstimator pathThreeGraph 2 := by
      rw [rootedEstimator_def]
      exact le_add_right (one_le_sigmaEstimator pathThreeGraph 2)
    rw [hL, hfilt, Finset.sum_singleton, hdeg1, hdist21] at hsub
    omega
  have hestim : estim pathThreeGraph = 7 := by
    rw [estim_def]
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun r _ ↦ ?_
      fin_cases r <;> simp [hE0, hE1, hE2]
    · rw [← hE0]
      exact Finset.le_sup (Finset.mem_univ (0 : Fin 3))
  exact ⟨hT, (stackingNumber_eq_estim hT).trans hestim, hestim⟩

end Papers.arxiv_2609_31811
