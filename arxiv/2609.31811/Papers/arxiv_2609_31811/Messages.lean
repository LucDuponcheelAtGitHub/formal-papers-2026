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

public import Papers.arxiv_2609_31811.Defs

/-!
# Branch Messages, Boundary Flux, and Exact Rooted Stackability

This module formalizes Section 3 (Branch messages and rooted stackability) of John Fairfax-Ball,
*"The stacking number of a tree"* (`arXiv:2609.31811v2`, `sections/messages.tex`):
- Boundary flux $\phi_{v \mid p} = m_{v p} - 2 m_{p v}$, vertex balance equation (9), and the
  outward boundary move property for cleared occupied branches;
- One-vertex flux inequality and congruence modulo $3$ (Equation (10));
- Lemma 3.2 (`lem:flux`, Boundary flux) for both occupied and empty cleared branches;
- Scheduling lemma for disjoint occupied child branches and Theorem 3.1 (`thm:boundary`, Exact
  boundary invariant);
- Theorem 3.3 (`thm:root-score`, Exact rooted stackability) characterizing $\mathrm{StackableAt}$
  and nonstackability via the rooted scores $S_r(C)$;
- The one-vertex three-pebble branch remark explaining why $\mathsf{EMPTY}$ and $0$ must remain
  distinct states.
-/

public section

namespace Papers.arxiv_2609_31811

open SimpleGraph Finset

variable {V : Type*}

/-! ## Boundary flux and vertex balance -/

/-- The net boundary flux $\phi_{v \mid p} = m_{v p} - 2 m_{p v}$ across the oriented edge
$v \to p$ under a move sequence `ms` (`sections/messages.tex:46–47`). -/
def boundaryFlux [DecidableEq V] (ms : List (V × V)) (v p : V) : ℤ :=
  (moveCount ms v p : ℤ) - 2 * (moveCount ms p v : ℤ)

lemma boundaryFlux_def [DecidableEq V] (ms : List (V × V)) (v p : V) :
    boundaryFlux ms v p = (moveCount ms v p : ℤ) - 2 * (moveCount ms p v : ℤ) := by rfl

@[simp]
theorem boundaryFlux_nil [DecidableEq V] (v p : V) :
    boundaryFlux ([] : List (V × V)) v p = 0 := by
  simp [boundaryFlux]

theorem boundaryFlux_cons [DecidableEq V] (u w : V) (ms : List (V × V)) (v p : V) :
    boundaryFlux ((u, w) :: ms) v p =
      boundaryFlux ms v p +
        (if v = u ∧ p = w then (1 : ℤ) else 0) -
        2 * (if p = u ∧ v = w then (1 : ℤ) else 0) := by
  simp only [boundaryFlux, moveCount_cons]
  push_cast
  split_ifs <;> ring

/-- If no move in `ms` involves vertex `v`, then the move counts `moveCount ms v p` and
`moveCount ms p v` both vanish, so `boundaryFlux ms v p = 0`. -/
theorem moveCount_eq_zero_of_forall_ne [DecidableEq V] {ms : List (V × V)} {v p : V}
    (h : ∀ m ∈ ms, m.1 ≠ v ∧ m.2 ≠ v) :
    moveCount ms v p = 0 ∧ moveCount ms p v = 0 := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    rcases m with ⟨a, b⟩
    have hm := h (a, b) List.mem_cons_self
    have hms := ih fun m' hm' ↦ h m' (List.mem_cons_of_mem _ hm')
    have hva : v ≠ a := hm.1.symm
    have hvb : v ≠ b := hm.2.symm
    simp [hms.1, hms.2, hva, hvb]

theorem boundaryFlux_eq_zero_of_forall_ne [DecidableEq V] {ms : List (V × V)} {v p : V}
    (h : ∀ m ∈ ms, m.1 ≠ v ∧ m.2 ≠ v) :
    boundaryFlux ms v p = 0 := by
  have h0 := moveCount_eq_zero_of_forall_ne (p := p) h
  simp [boundaryFlux, h0.1, h0.2]

/-- Vertex balance identity for any legal move sequence `ms` (`sections/messages.tex:57–60`):
at every vertex $w$, the final pebble count equals the initial pebble count plus the sum of
incoming move counts minus twice the sum of outgoing move counts across all incident edges. -/
theorem applyMoves_eq_add_sum_moveCount [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : V → ℕ} {ms : List (V × V)} (hms : IsLegalMoveSeq G C ms) (w : V) :
    (applyMoves C ms w : ℤ) =
      (C w : ℤ) +
        (by
          classical
          exact ∑ z ∈ Finset.univ.filter (fun z : V ↦ G.Adj w z), (moveCount ms z w : ℤ)) -
        2 * (by
          classical
          exact ∑ z ∈ Finset.univ.filter (fun z : V ↦ G.Adj w z), (moveCount ms w z : ℤ)) := by
  classical
  induction ms generalizing C with
  | nil => simp
  | cons m ms ih =>
    rcases m with ⟨u, v⟩
    rw [isLegalMoveSeq_cons] at hms
    rcases hms with ⟨hadj, h2, hms⟩
    have huv : u ≠ v := hadj.ne
    rw [applyMoves_cons, ih hms]
    have hsum_in :
        (∑ z ∈ Finset.univ.filter (fun z : V ↦ G.Adj w z),
            (moveCount ((u, v) :: ms) z w : ℤ)) =
          (∑ z ∈ Finset.univ.filter (fun z : V ↦ G.Adj w z), (moveCount ms z w : ℤ)) +
            if w = v then 1 else 0 := by
      simp only [moveCount_cons, Nat.cast_add, Finset.sum_add_distrib]
      congr 1
      by_cases hwv : w = v
      · subst hwv
        have hu_mem : u ∈ Finset.univ.filter (fun z : V ↦ G.Adj w z) := by simp [hadj.symm]
        rw [Finset.sum_eq_single u]
        · simp
        · intro z _ hzu; simp [hzu]
        · intro hu; exact (hu hu_mem).elim
      · simp [hwv]
    have hsum_out :
        (∑ z ∈ Finset.univ.filter (fun z : V ↦ G.Adj w z),
            (moveCount ((u, v) :: ms) w z : ℤ)) =
          (∑ z ∈ Finset.univ.filter (fun z : V ↦ G.Adj w z), (moveCount ms w z : ℤ)) +
            if w = u then 1 else 0 := by
      simp only [moveCount_cons, Nat.cast_add, Finset.sum_add_distrib]
      congr 1
      by_cases hwu : w = u
      · subst hwu
        have hv_mem : v ∈ Finset.univ.filter (fun z : V ↦ G.Adj w z) := by simp [hadj]
        rw [Finset.sum_eq_single v]
        · simp
        · intro z _ hzv; simp [hzv]
        · intro hv; exact (hv hv_mem).elim
      · simp [hwu]
    rw [hsum_in, hsum_out]
    by_cases hwu : w = u
    · subst hwu
      rw [pebblingMove_apply_source C huv]
      simp [huv, Nat.cast_sub h2]
      ring
    · by_cases hwv : w = v
      · subst hwv
        rw [pebblingMove_apply_target C u w]
        simp [hwu]
        ring
      · rw [pebblingMove_apply_of_ne C hwu hwv]
        simp [hwu, hwv]

/-- Vertex balance written in terms of the incident boundary fluxes $\phi_{z \mid w}$. -/
theorem applyMoves_eq_add_sum_boundaryFlux [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : V → ℕ} {ms : List (V × V)} (hms : IsLegalMoveSeq G C ms) (w : V) :
    (applyMoves C ms w : ℤ) =
      (C w : ℤ) +
        by
          classical
          exact ∑ z ∈ Finset.univ.filter (fun z : V ↦ G.Adj w z), boundaryFlux ms z w := by
  classical
  rw [applyMoves_eq_add_sum_moveCount hms w]
  simp only [boundaryFlux_def, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- Equation (9) (`sections/messages.tex:58–60`): at every cleared vertex $w$,
$$C(w) + \sum_{z \sim w} m_{z w} - 2 \sum_{z \sim w} m_{w z} = 0.$$ -/
theorem balance_eq_zero_of_cleared [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : V → ℕ} {ms : List (V × V)} (hms : IsLegalMoveSeq G C ms) {w : V}
    (hw : applyMoves C ms w = 0) :
    (C w : ℤ) +
        (by
          classical
          exact ∑ z ∈ Finset.univ.filter (fun z : V ↦ G.Adj w z), (moveCount ms z w : ℤ)) -
        2 * (by
          classical
          exact ∑ z ∈ Finset.univ.filter (fun z : V ↦ G.Adj w z), (moveCount ms w z : ℤ)) =
      0 := by
  have h := applyMoves_eq_add_sum_moveCount hms w
  rw [hw, Nat.cast_zero] at h
  exact h.symm

/-- Outward boundary move property (`sections/messages.tex:61–66`):
for each initially occupied branch $B_{v \mid p}$ in an acyclic graph that is cleared by a legal
move sequence `ms`, at least one move crosses its boundary outwards from $v$ to $p$. -/
theorem one_le_moveCount_of_occupied_of_cleared [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) {C : V → ℕ} {v p : V} (hadj : G.Adj v p)
    (hocc : IsBranchOccupied G C v p) {ms : List (V × V)} (hms : IsLegalMoveSeq G C ms)
    (hclear : ∀ w ∈ G.edgeSide v p, applyMoves C ms w = 0) :
    1 ≤ moveCount ms v p := by
  induction ms generalizing C with
  | nil =>
    rcases isBranchOccupied_iff.mp hocc with ⟨w, hw, hCw⟩
    have h0 : C w = 0 := by simpa using hclear w hw
    omega
  | cons m ms ih =>
    rcases m with ⟨a, b⟩
    rw [isLegalMoveSeq_cons] at hms
    rcases hms with ⟨hab, h2, hms⟩
    by_cases hocc' : IsBranchOccupied G (pebblingMove C a b) v p
    · have hih := ih hocc' hms fun w hw ↦ by simpa [applyMoves_cons] using hclear w hw
      rw [moveCount_cons]
      omega
    · rw [not_isBranchOccupied_iff] at hocc'
      rcases isBranchOccupied_iff.mp hocc with ⟨w, hw, hCw⟩
      have hw0 : pebblingMove C a b w = 0 := hocc' w hw
      have hwb : w ≠ b := by
        rintro rfl
        rw [pebblingMove_apply_target] at hw0
        omega
      have hwa : w = a := by
        by_contra hwa
        rw [pebblingMove_apply_of_ne C hwa hwb] at hw0
        omega
      have ha : a ∈ G.edgeSide v p := hwa ▸ hw
      have hb : b ∉ G.edgeSide v p := by
        intro hb
        have hb0 := hocc' b hb
        rw [pebblingMove_apply_target] at hb0
        omega
      have hedge : s(a, b) = s(v, p) := by
        by_contra hne
        exact hb ((hab.mem_edgeSide_iff hne).mp ha)
      have hp_notMem : p ∉ G.edgeSide v p :=
        (isAcyclic_iff_forall_adj_isBridge.mp hG hadj).notMem_edgeSide
      rcases Sym2.eq_iff.mp hedge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [moveCount_cons]
      · exact (hp_notMem ha).elim

/-! ## One-vertex flux inequality and Lemma 3.2 (Boundary flux) -/

/-- One-vertex flux inequality (`sections/messages.tex:88–94`, Equation (10)):
for any integer $y$ and integers $a \ge 1, b \ge 0$ satisfying $y + b - 2a = 0$,
$$a - 2b = 2y - 3a \le F(y).$$ -/
theorem one_vertex_flux_le_transfer {y a b : ℤ} (ha : 1 ≤ a) (hb : 0 ≤ b)
    (hbal : y + b - 2 * a = 0) :
    a - 2 * b ≤ transfer y := by
  rw [transfer_def]
  split_ifs <;> omega

/-- One-vertex flux congruence modulo $3$ (`sections/messages.tex:88–94`, Equation (10)):
when $y + b - 2a = 0$, $a - 2b \equiv F(y) \pmod 3$. -/
theorem one_vertex_flux_modEq_transfer {y a b : ℤ} (hbal : y + b - 2 * a = 0) :
    a - 2 * b ≡ transfer y [ZMOD 3] := by
  rw [Int.ModEq, transfer_def]
  split_ifs <;> omega

/-- Unified form of Lemma 3.2 (`lem:flux`, `sections/messages.tex:44–106`):
if a legal move sequence `ms` clears a branch $B_{v \mid p}$ (`G.Adj v p`) in an acyclic graph,
then there exists $k \in \mathbb{N}$ such that
$$\phi_{v \mid p} = \bar d_{v \to p} - 3k.$$ -/
theorem exists_boundaryFlux_eq_branchMessageContrib_sub_three_mul [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) {C : V → ℕ} {ms : List (V × V)}
    (hms : IsLegalMoveSeq G C ms) {v p : V} (hadj : G.Adj v p)
    (hclear : ∀ w ∈ G.edgeSide v p, applyMoves C ms w = 0) :
    ∃ k : ℕ, boundaryFlux ms v p = branchMessageContrib G C v p - 3 * (k : ℤ) := by
  classical
  suffices hmain :
      ∀ n : ℕ, ∀ v p : V, #(G.edgeSide v p) = n → G.Adj v p →
        (∀ w ∈ G.edgeSide v p, applyMoves C ms w = 0) →
        ∃ k : ℕ, boundaryFlux ms v p = branchMessageContrib G C v p - 3 * (k : ℤ) from
    hmain #(G.edgeSide v p) v p rfl hadj hclear
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v p hcard hadj hclear
    let U : Finset V := Finset.univ.filter fun u : V ↦ G.Adj v u ∧ u ≠ p
    have hchild :
        ∀ u ∈ U, ∃ k : ℕ, boundaryFlux ms u v = branchMessageContrib G C u v - 3 * (k : ℤ) := by
      intro u hu
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hss : G.edgeSide u v ⊂ G.edgeSide v p :=
        edgeSide_ssubset_of_isAcyclic hG hu.1 hu.2
      have hlt : #(G.edgeSide u v) < n := hcard ▸ Finset.card_lt_card hss
      exact ih #(G.edgeSide u v) hlt u v rfl hu.1.symm fun w hw ↦ hclear w (hss.subset hw)
    let kFn : V → ℕ := fun u ↦ if h : u ∈ U then Classical.choose (hchild u h) else 0
    have hkFn :
        ∀ u ∈ U, boundaryFlux ms u v = branchMessageContrib G C u v - 3 * (kFn u : ℤ) := by
      intro u hu
      simp only [kFn, hu, ↓reduceDIte]
      exact Classical.choose_spec (hchild u hu)
    have hsum_U :
        ∑ u ∈ U, boundaryFlux ms u v =
          (∑ u ∈ U, branchMessageContrib G C u v) - 3 * ((∑ u ∈ U, kFn u : ℕ) : ℤ) := by
      rw [Finset.sum_congr rfl hkFn, Finset.sum_sub_distrib, ← Finset.mul_sum, Nat.cast_sum]
    have hv_zero : applyMoves C ms v = 0 := hclear v (G.self_mem_edgeSide v p)
    have hbal_v := applyMoves_eq_add_sum_boundaryFlux hms v
    rw [hv_zero, Nat.cast_zero] at hbal_v
    have hp_mem : p ∈ Finset.univ.filter (fun u : V ↦ G.Adj v u) := by simp [hadj]
    have hU_eq : U = (Finset.univ.filter (fun u : V ↦ G.Adj v u)).erase p := by
      ext u; simp [U, and_comm]
    rw [← Finset.add_sum_erase _ _ hp_mem, ← hU_eq, hsum_U] at hbal_v
    let K : ℕ := ∑ u ∈ U, kFn u
    let x : ℤ := (C v : ℤ) + ∑ u ∈ U, branchMessageContrib G C u v
    let a : ℤ := (moveCount ms v p : ℤ)
    let b : ℤ := (moveCount ms p v : ℤ)
    have hbal_eq : (x - 3 * (K : ℤ)) + b - 2 * a = 0 := by
      have hfp : boundaryFlux ms p v = b - 2 * a := rfl
      linarith
    by_cases hocc : IsBranchOccupied G C v p
    · have ha : 1 ≤ a :=
        Nat.one_le_cast.mpr (one_le_moveCount_of_occupied_of_cleared hG hadj hocc hms hclear)
      have hb : 0 ≤ b := Nat.cast_nonneg _
      have hflux_le : boundaryFlux ms v p ≤ transfer x := by
        have h1 : a - 2 * b ≤ transfer (x - 3 * (K : ℤ)) :=
          one_vertex_flux_le_transfer ha hb hbal_eq
        exact h1.trans (transfer_sub_three_mul_le x K)
      have hflux_mod : boundaryFlux ms v p ≡ transfer x [ZMOD 3] :=
        (one_vertex_flux_modEq_transfer hbal_eq).trans (transfer_sub_three_mul_modEq_three x K)
      have hcontrib : branchMessageContrib G C v p = transfer x := by
        rw [branchMessageContrib_of_occupied hocc,
          branchMessageInt_eq_sum_contrib_of_isAcyclic hG]
        congr 2
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext u; simp [U]
      rw [hcontrib]
      rw [Int.ModEq] at hflux_mod
      refine ⟨((transfer x - boundaryFlux ms v p) / 3).toNat, ?_⟩
      omega
    · have hCv : C v = 0 := not_isBranchOccupied_iff.mp hocc v (G.self_mem_edgeSide v p)
      have hU_zero : ∀ u ∈ U, branchMessageContrib G C u v = 0 := by
        intro u hu
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        have hss := (edgeSide_ssubset_of_isAcyclic hG hu.1 hu.2).subset
        have hnot_u : ¬ IsBranchOccupied G C u v := by
          rw [not_isBranchOccupied_iff]
          intro w hw
          exact not_isBranchOccupied_iff.mp hocc w (hss hw)
        exact branchMessageContrib_of_empty hnot_u
      have hx0 : x = 0 := by
        simp [x, hCv, Finset.sum_eq_zero hU_zero]
      rw [branchMessageContrib_of_empty hocc]
      refine ⟨moveCount ms v p + 2 * K, ?_⟩
      have hflux : boundaryFlux ms v p = a - 2 * b := rfl
      push_cast
      linarith

/-- Any cleared branch $B_{v \mid p}$ in an acyclic graph satisfies
$\phi_{v \mid p} \le \bar d_{v \to p}$. -/
theorem boundaryFlux_le_branchMessageContrib [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) {C : V → ℕ} {ms : List (V × V)} (hms : IsLegalMoveSeq G C ms)
    {v p : V} (hadj : G.Adj v p) (hclear : ∀ w ∈ G.edgeSide v p, applyMoves C ms w = 0) :
    boundaryFlux ms v p ≤ branchMessageContrib G C v p := by
  obtain ⟨k, hk⟩ :=
    exists_boundaryFlux_eq_branchMessageContrib_sub_three_mul hG hms hadj hclear
  omega

/-- Lemma 3.2 (`lem:flux`, occupied case, `sections/messages.tex:48–52`):
if an initially occupied branch $B_{v \mid p}$ is cleared by a legal move sequence `ms`, then
$\phi_{v \mid p} \le d_{v \to p}$ and $\phi_{v \mid p} \equiv d_{v \to p} \pmod 3$. -/
theorem boundaryFlux_le_and_modEq_of_occupied [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) {C : V → ℕ} {ms : List (V × V)} (hms : IsLegalMoveSeq G C ms)
    {v p : V} (hadj : G.Adj v p) (hocc : IsBranchOccupied G C v p)
    (hclear : ∀ w ∈ G.edgeSide v p, applyMoves C ms w = 0) :
    boundaryFlux ms v p ≤ branchMessageInt G C v p ∧
      boundaryFlux ms v p ≡ branchMessageInt G C v p [ZMOD 3] := by
  obtain ⟨k, hk⟩ :=
    exists_boundaryFlux_eq_branchMessageContrib_sub_three_mul hG hms hadj hclear
  rw [branchMessageContrib_of_occupied hocc] at hk
  refine ⟨by omega, ?_⟩
  rw [Int.ModEq]
  omega

/-- Lemma 3.2 (`lem:flux`, empty case, `sections/messages.tex:53–54`):
if an initially empty branch $B_{v \mid p}$ is cleared by a legal move sequence `ms`, then
$\phi_{v \mid p} = -3k$ for some $k \in \mathbb{N}$. -/
theorem boundaryFlux_eq_neg_three_mul_of_empty [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) {C : V → ℕ} {ms : List (V × V)} (hms : IsLegalMoveSeq G C ms)
    {v p : V} (hadj : G.Adj v p) (hemp : ¬ IsBranchOccupied G C v p)
    (hclear : ∀ w ∈ G.edgeSide v p, applyMoves C ms w = 0) :
    ∃ k : ℕ, boundaryFlux ms v p = -3 * (k : ℤ) := by
  obtain ⟨k, hk⟩ :=
    exists_boundaryFlux_eq_branchMessageContrib_sub_three_mul hG hms hadj hclear
  rw [branchMessageContrib_of_empty hemp] at hk
  exact ⟨k, by linarith⟩

/-! ## Branch structural lemmas and configuration invariance -/

/-- In an acyclic graph, distinct neighbors $u_1 \ne u_2$ of $v$ have disjoint branches
$B_{u_1 \mid v}$ and $B_{u_2 \mid v}$. -/
theorem disjoint_edgeSide_of_isAcyclic [Fintype V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    {v u₁ u₂ : V} (h₁ : G.Adj v u₁) (h₂ : G.Adj v u₂) (hne : u₁ ≠ u₂) :
    Disjoint (G.edgeSide u₁ v) (G.edgeSide u₂ v) :=
  ((isAcyclic_iff_forall_adj_isBridge.mp hG h₁.symm).disjoint_edgeSide).mono_right
    (edgeSide_ssubset_of_isAcyclic hG h₂ hne.symm).subset

/-- In an acyclic graph with `G.Adj v p`, every vertex $w \in B_{v \mid p}$ is either the root $v$
or belongs to a child branch $B_{u \mid v}$ for some neighbor $u \sim v$ with $u \ne p$. -/
theorem mem_edgeSide_iff_eq_or_exists_adj_mem_edgeSide [Fintype V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) {v p w : V} (hadj : G.Adj v p) :
    w ∈ G.edgeSide v p ↔
      w = v ∨ ∃ u : V, G.Adj v u ∧ u ≠ p ∧ w ∈ G.edgeSide u v := by
  constructor
  · intro hw
    by_cases hwv : w = v
    · exact Or.inl hwv
    · have hreach : G.Reachable v w :=
        (G.reachable_deleteEdges_of_mem_edgeSide (G.self_mem_edgeSide v p) hw).mono
          (deleteEdges_le _)
      obtain ⟨u, hadj_vu, hw_uv⟩ := hreach.exists_adj_mem_edgeSide hwv
      have hup : u ≠ p := by
        rintro rfl
        exact Finset.disjoint_left.mp
          (isAcyclic_iff_forall_adj_isBridge.mp hG hadj).disjoint_edgeSide hw hw_uv
      exact Or.inr ⟨u, hadj_vu, hup, hw_uv⟩
  · rintro (rfl | ⟨u, hadj_vu, hup, hw_uv⟩)
    · exact G.self_mem_edgeSide _ p
    · exact (edgeSide_ssubset_of_isAcyclic hG hadj_vu hup).subset hw_uv

/-- Branch occupancy depends only on the restriction of the configuration to $B_{v \mid p}$. -/
theorem isBranchOccupied_congr [Fintype V] {G : SimpleGraph V} {C₁ C₂ : V → ℕ} {v p : V}
    (h : ∀ w ∈ G.edgeSide v p, C₁ w = C₂ w) :
    IsBranchOccupied G C₁ v p ↔ IsBranchOccupied G C₂ v p := by
  simp only [isBranchOccupied_iff]
  exact ⟨fun ⟨w, hw, hpos⟩ ↦ ⟨w, hw, h w hw ▸ hpos⟩,
    fun ⟨w, hw, hpos⟩ ↦ ⟨w, hw, (h w hw).symm ▸ hpos⟩⟩

/-- In an acyclic graph, the integer branch message $d_{v \to p}$ depends only on the restriction
of the configuration to $B_{v \mid p}$. -/
theorem branchMessageInt_congr [Fintype V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    {C₁ C₂ : V → ℕ} {v p : V} (h : ∀ w ∈ G.edgeSide v p, C₁ w = C₂ w) :
    branchMessageInt G C₁ v p = branchMessageInt G C₂ v p := by
  classical
  suffices hmain :
      ∀ n : ℕ, ∀ v p : V, #(G.edgeSide v p) = n →
        (∀ w ∈ G.edgeSide v p, C₁ w = C₂ w) →
        branchMessageInt G C₁ v p = branchMessageInt G C₂ v p from
    hmain #(G.edgeSide v p) v p rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v p hcard hEq
    rw [branchMessageInt_eq_of_isAcyclic hG C₁ v p, branchMessageInt_eq_of_isAcyclic hG C₂ v p]
    congr 1
    have hv : C₁ v = C₂ v := hEq v (G.self_mem_edgeSide v p)
    rw [hv]
    congr 1
    refine Finset.sum_congr ?_ fun u hu ↦ ?_
    · ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, ?_⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, ?_⟩⟩
      · exact (isBranchOccupied_congr fun w hw ↦
          hEq w ((edgeSide_ssubset_of_isAcyclic hG h1 h2).subset hw)).mp h3
      · exact (isBranchOccupied_congr fun w hw ↦
          hEq w ((edgeSide_ssubset_of_isAcyclic hG h1 h2).subset hw)).mpr h3
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hss := edgeSide_ssubset_of_isAcyclic hG hu.1 hu.2.1
      exact ih #(G.edgeSide u v) (hcard ▸ Finset.card_lt_card hss) u v rfl
        fun w hw ↦ hEq w (hss.subset hw)

/-! ## Repeated moves and the scheduling lemma -/

/-- Performing $k$ consecutive moves along an edge $(u, v)$ in $S$ when $2k \le C(u)$ is a legal
move sequence in $S$ that subtracts $2k$ from $u$, adds $k$ to $v$, and leaves all other vertices
unchanged. -/
theorem isSubtreeMoveSeq_replicate [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {C : V → ℕ} {u v : V} (hadj : G.Adj u v) (hu : u ∈ S) (hv : v ∈ S) (k : ℕ)
    (hk : 2 * k ≤ C u) :
    IsSubtreeMoveSeq G S C (List.replicate k (u, v)) ∧
      applyMoves C (List.replicate k (u, v)) u = C u - 2 * k ∧
      applyMoves C (List.replicate k (u, v)) v = C v + k ∧
      ∀ w : V, w ≠ u → w ≠ v → applyMoves C (List.replicate k (u, v)) w = C w := by
  induction k generalizing C with
  | zero => simp
  | succ k ih =>
    have huv : u ≠ v := hadj.ne
    have h2 : 2 ≤ C u := by omega
    have hk' : 2 * k ≤ pebblingMove C u v u := by
      rw [pebblingMove_apply_source C huv]
      omega
    rcases ih (C := pebblingMove C u v) hk' with ⟨hms, hu_eq, hv_eq, hw_eq⟩
    simp only [List.replicate_succ, isSubtreeMoveSeq_cons, applyMoves_cons]
    refine ⟨⟨hadj, hu, hv, h2, hms⟩, ?_, ?_, fun w hwu hwv ↦ ?_⟩
    · rw [hu_eq, pebblingMove_apply_source C huv]
      omega
    · rw [hv_eq, pebblingMove_apply_target C u v]
      omega
    · rw [hw_eq w hwu hwv, pebblingMove_apply_of_ne C hwu hwv]

/-- Scheduling lemma for disjoint occupied branches incident with $v$
(`sections/messages.tex:113–124`):
if a finite set $U$ of neighbors of $v$ in an acyclic graph satisfies the inductive boundary
attainment property for each $u \in U$, then whenever the initial pile at $v$ plus the sum of
branch messages $\sum_{u \in U} d_{u \to v}$ is positive, there is a move sequence in
$\{v\} \cup \bigcup_{u \in U} B_{u \mid v}$ that clears every branch $B_{u \mid v}$ ($u \in U$)
and leaves $C_0(v) + \sum_{u \in U} d_{u \to v}$ pebbles at $v$. -/
theorem exists_isSubtreeMoveSeq_schedule_children [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) (C : V → ℕ) (v : V) (U : Finset V)
    (hU_adj : ∀ u ∈ U, G.Adj v u)
    (hU_att : ∀ u ∈ U, ∀ C' : V → ℕ, (∀ w ∈ G.edgeSide u v, C' w = C w) →
      0 < (C' v : ℤ) + branchMessageInt G C u v →
      ∃ ms : List (V × V),
        IsSubtreeMoveSeq G (insert v (G.edgeSide u v)) C' ms ∧
        (∀ w ∈ G.edgeSide u v, applyMoves C' ms w = 0) ∧
        (applyMoves C' ms v : ℤ) = (C' v : ℤ) + branchMessageInt G C u v)
    (C₀ : V → ℕ) (hC₀ : ∀ u ∈ U, ∀ w ∈ G.edgeSide u v, C₀ w = C w)
    (hpos : 0 < (C₀ v : ℤ) + ∑ u ∈ U, branchMessageInt G C u v) :
    ∃ ms : List (V × V),
      IsSubtreeMoveSeq G (insert v (U.biUnion fun u ↦ G.edgeSide u v)) C₀ ms ∧
      (∀ u ∈ U, ∀ w ∈ G.edgeSide u v, applyMoves C₀ ms w = 0) ∧
      (applyMoves C₀ ms v : ℤ) = (C₀ v : ℤ) + ∑ u ∈ U, branchMessageInt G C u v := by
  suffices hmain :
      ∀ n : ℕ, ∀ U : Finset V, #U = n →
        (∀ u ∈ U, G.Adj v u) →
        (∀ u ∈ U, ∀ C' : V → ℕ, (∀ w ∈ G.edgeSide u v, C' w = C w) →
          0 < (C' v : ℤ) + branchMessageInt G C u v →
          ∃ ms : List (V × V),
            IsSubtreeMoveSeq G (insert v (G.edgeSide u v)) C' ms ∧
            (∀ w ∈ G.edgeSide u v, applyMoves C' ms w = 0) ∧
            (applyMoves C' ms v : ℤ) = (C' v : ℤ) + branchMessageInt G C u v) →
        ∀ C₀ : V → ℕ, (∀ u ∈ U, ∀ w ∈ G.edgeSide u v, C₀ w = C w) →
          0 < (C₀ v : ℤ) + ∑ u ∈ U, branchMessageInt G C u v →
          ∃ ms : List (V × V),
            IsSubtreeMoveSeq G (insert v (U.biUnion fun u ↦ G.edgeSide u v)) C₀ ms ∧
            (∀ u ∈ U, ∀ w ∈ G.edgeSide u v, applyMoves C₀ ms w = 0) ∧
            (applyMoves C₀ ms v : ℤ) = (C₀ v : ℤ) + ∑ u ∈ U, branchMessageInt G C u v from
    hmain #U U rfl hU_adj hU_att C₀ hC₀ hpos
  intro n
  induction n with
  | zero =>
    intro U hcard _ _ C₀ _ _
    rw [Finset.card_eq_zero.mp hcard]
    exact ⟨[], by simp⟩
  | succ n ih =>
    intro U hcard hU_adj hU_att C₀ hC₀ hpos
    have hne : U.Nonempty := Finset.card_pos.mp (by omega)
    have hex_u₀ : ∃ u₀ ∈ U, 0 < (C₀ v : ℤ) + branchMessageInt G C u₀ v := by
      by_cases hpos_ex : ∃ u ∈ U, 0 < branchMessageInt G C u v
      · rcases hpos_ex with ⟨u₀, hu₀, hdu₀⟩
        exact ⟨u₀, hu₀, by omega⟩
      · push Not at hpos_ex
        rcases hne with ⟨u₀, hu₀⟩
        have hrest_le : ∑ u ∈ U.erase u₀, branchMessageInt G C u v ≤ 0 :=
          Finset.sum_nonpos fun u hu ↦ hpos_ex u (Finset.mem_of_mem_erase hu)
        have hsplit := Finset.add_sum_erase U (fun u ↦ branchMessageInt G C u v) hu₀
        exact ⟨u₀, hu₀, by linarith⟩
    rcases hex_u₀ with ⟨u₀, hu₀, hu₀_pos⟩
    obtain ⟨ms₁, hms₁, hclear₁, hv₁⟩ :=
      hU_att u₀ hu₀ C₀ (hC₀ u₀ hu₀) hu₀_pos
    let C₁ := applyMoves C₀ ms₁
    let U' := U.erase u₀
    have hnotMem_one :
        ∀ u ∈ U', ∀ w ∈ G.edgeSide u v, w ∉ insert v (G.edgeSide u₀ v) := by
      intro u hu w hw
      rcases Finset.mem_erase.mp hu with ⟨hu_ne, hu_U⟩
      have hdisj := disjoint_edgeSide_of_isAcyclic hG (hU_adj u₀ hu₀) (hU_adj u hu_U) hu_ne.symm
      have hw_ne_v : w ≠ v := fun h ↦
        (isAcyclic_iff_forall_adj_isBridge.mp hG (hU_adj u hu_U).symm).notMem_edgeSide (h ▸ hw)
      simp [hw_ne_v, Finset.disjoint_left.mp hdisj.symm hw]
    have hC₁ : ∀ u ∈ U', ∀ w ∈ G.edgeSide u v, C₁ w = C w := by
      intro u hu w hw
      dsimp only [C₁]
      rw [hms₁.applyMoves_eq_of_notMem (hnotMem_one u hu w hw),
        hC₀ u (Finset.mem_of_mem_erase hu) w hw]
    have hpos₁ : 0 < (C₁ v : ℤ) + ∑ u ∈ U', branchMessageInt G C u v := by
      have hsplit := Finset.add_sum_erase U (fun u ↦ branchMessageInt G C u v) hu₀
      linarith
    have hcard' : #U' = n := by
      rw [Finset.card_erase_of_mem hu₀, hcard]
      rfl
    obtain ⟨ms₂, hms₂, hclear₂, hv₂⟩ :=
      ih U' hcard' (fun u hu ↦ hU_adj u (Finset.mem_of_mem_erase hu))
        (fun u hu ↦ hU_att u (Finset.mem_of_mem_erase hu)) C₁ hC₁ hpos₁
    refine ⟨ms₁ ++ ms₂, ?_, ?_, ?_⟩
    · rw [isSubtreeMoveSeq_append]
      refine ⟨hms₁.mono ?_, hms₂.mono ?_⟩
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨u₀, hu₀, hw⟩)
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact Finset.mem_insert_self _ _
        · rcases Finset.mem_biUnion.mp hw with ⟨u, hu, hwu⟩
          exact Finset.mem_insert_of_mem
            (Finset.mem_biUnion.mpr ⟨u, Finset.mem_of_mem_erase hu, hwu⟩)
    · intro u hu w hw
      rw [applyMoves_append]
      by_cases hu_eq : u = u₀
      · subst hu_eq
        have hw_notMem₂ : w ∉ insert v (U'.biUnion fun u' ↦ G.edgeSide u' v) := by
          intro hmem
          rcases Finset.mem_insert.mp hmem with rfl | hmem
          · exact (isAcyclic_iff_forall_adj_isBridge.mp hG
              (hU_adj u hu₀).symm).notMem_edgeSide hw
          · rcases Finset.mem_biUnion.mp hmem with ⟨u', hu', hwu'⟩
            exact hnotMem_one u' hu' w hwu' (Finset.mem_insert_of_mem hw)
        rw [hms₂.applyMoves_eq_of_notMem hw_notMem₂]
        exact hclear₁ w hw
      · exact hclear₂ u (Finset.mem_erase.mpr ⟨hu_eq, hu⟩) w hw
    · rw [applyMoves_append]
      have hsplit := Finset.add_sum_erase U (fun u ↦ branchMessageInt G C u v) hu₀
      linarith

/-! ## Theorem 3.1: Exact boundary invariant -/

/-- Inductive boundary attainment for an occupied branch $B_{v \mid p}$
(`sections/messages.tex:111–140`):
whenever $(C_0(p) : \mathbb{Z}) + d_{v \to p} > 0$ and $C_0$ agrees with $C$ on $B_{v \mid p}$,
there exists a legal move sequence inside $\{p\} \cup B_{v \mid p}$ that clears $B_{v \mid p}$
and leaves $(C_0(p) : \mathbb{Z}) + d_{v \to p}$ pebbles at $p$. -/
theorem exists_isSubtreeMoveSeq_clears_and_eq_add_branchMessageInt [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) (C : V → ℕ) {v p : V} (hadj : G.Adj v p)
    (hocc : IsBranchOccupied G C v p) (C₀ : V → ℕ)
    (hC₀ : ∀ w ∈ G.edgeSide v p, C₀ w = C w)
    (hpos : 0 < (C₀ p : ℤ) + branchMessageInt G C v p) :
    ∃ ms : List (V × V),
      IsSubtreeMoveSeq G (insert p (G.edgeSide v p)) C₀ ms ∧
      (∀ w ∈ G.edgeSide v p, applyMoves C₀ ms w = 0) ∧
      (applyMoves C₀ ms p : ℤ) = (C₀ p : ℤ) + branchMessageInt G C v p := by
  classical
  suffices hmain :
      ∀ n : ℕ, ∀ v p : V, #(G.edgeSide v p) = n → G.Adj v p → IsBranchOccupied G C v p →
        ∀ C₀ : V → ℕ, (∀ w ∈ G.edgeSide v p, C₀ w = C w) →
          0 < (C₀ p : ℤ) + branchMessageInt G C v p →
          ∃ ms : List (V × V),
            IsSubtreeMoveSeq G (insert p (G.edgeSide v p)) C₀ ms ∧
            (∀ w ∈ G.edgeSide v p, applyMoves C₀ ms w = 0) ∧
            (applyMoves C₀ ms p : ℤ) = (C₀ p : ℤ) + branchMessageInt G C v p from
    hmain #(G.edgeSide v p) v p rfl hadj hocc C₀ hC₀ hpos
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v p hcard hadj _ C₀ hC₀ hpos
    let U : Finset V :=
      Finset.univ.filter fun u : V ↦ G.Adj v u ∧ u ≠ p ∧ IsBranchOccupied G C u v
    let S_U : Finset V := insert v (U.biUnion fun u ↦ G.edgeSide u v)
    have hSU_sub : S_U ⊆ G.edgeSide v p := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact G.self_mem_edgeSide _ p
      · rcases Finset.mem_biUnion.mp hw with ⟨u, hu, hwu⟩
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact (edgeSide_ssubset_of_isAcyclic hG hu.1 hu.2.1).subset hwu
    have hp_notMem_vp : p ∉ G.edgeSide v p :=
      (isAcyclic_iff_forall_adj_isBridge.mp hG hadj).notMem_edgeSide
    have hp_notMem_SU : p ∉ S_U := fun hp ↦ hp_notMem_vp (hSU_sub hp)
    have hzero_outside_SU : ∀ w ∈ G.edgeSide v p, w ∉ S_U → C w = 0 := by
      intro w hw hnot
      rcases (mem_edgeSide_iff_eq_or_exists_adj_mem_edgeSide hG hadj).mp hw with
        rfl | ⟨u, hadj_vu, hup, hwu⟩
      · exact (hnot (Finset.mem_insert_self _ _)).elim
      · have hu_not : ¬ IsBranchOccupied G C u v := by
          intro hocc_u
          have hu_U : u ∈ U := by simp [U, hadj_vu, hup, hocc_u]
          exact hnot (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨u, hu_U, hwu⟩))
        exact not_isBranchOccupied_iff.mp hu_not w hwu
    have hU_adj : ∀ u ∈ U, G.Adj v u := by
      intro u hu; exact (Finset.mem_filter.mp hu).2.1
    have hU_att :
        ∀ u ∈ U, ∀ C' : V → ℕ, (∀ w ∈ G.edgeSide u v, C' w = C w) →
          0 < (C' v : ℤ) + branchMessageInt G C u v →
          ∃ ms : List (V × V),
            IsSubtreeMoveSeq G (insert v (G.edgeSide u v)) C' ms ∧
            (∀ w ∈ G.edgeSide u v, applyMoves C' ms w = 0) ∧
            (applyMoves C' ms v : ℤ) = (C' v : ℤ) + branchMessageInt G C u v := by
      intro u hu C' hC' hpos'
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hlt : #(G.edgeSide u v) < n :=
        hcard ▸ card_edgeSide_lt_of_isAcyclic hG hu.1 hu.2.1
      exact ih #(G.edgeSide u v) hlt u v rfl hu.1.symm hu.2.2 C' hC' hpos'
    let x : ℤ := (C v : ℤ) + ∑ u ∈ U, branchMessageInt G C u v
    have hd_eq : branchMessageInt G C v p = transfer x := by
      rw [branchMessageInt_eq_of_isAcyclic hG C v p]
      congr 2
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext u; simp [U]
    have hC₀_v : C₀ v = C v := hC₀ v (G.self_mem_edgeSide v p)
    have hvp_sub : ({v, p} : Finset V) ⊆ insert p (G.edgeSide v p) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      rcases hw with rfl | rfl
      · exact Or.inr (G.self_mem_edgeSide _ p)
      · exact Or.inl rfl
    by_cases hx : 2 ≤ x
    · have hpos_v : 0 < (C₀ v : ℤ) + ∑ u ∈ U, branchMessageInt G C u v := by
        rw [hC₀_v]; omega
      obtain ⟨ms₁, hms₁, hclear₁, hv₁⟩ :=
        exists_isSubtreeMoveSeq_schedule_children hG C v U hU_adj hU_att C₀
          (fun u hu w hw ↦ hC₀ w (hSU_sub
            (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨u, hu, hw⟩))))
          hpos_v
      let C₁ := applyMoves C₀ ms₁
      have hC₁_v : (C₁ v : ℤ) = x := by rw [hv₁, hC₀_v]
      have hC₁_p : C₁ p = C₀ p := hms₁.applyMoves_eq_of_notMem hp_notMem_SU
      have hC₁_other : ∀ w ∈ G.edgeSide v p, w ≠ v → C₁ w = 0 := by
        intro w hw hwv
        by_cases hw_SU : w ∈ S_U
        · rcases Finset.mem_insert.mp hw_SU with rfl | hw_U
          · exact (hwv rfl).elim
          · rcases Finset.mem_biUnion.mp hw_U with ⟨u, hu, hwu⟩
            exact hclear₁ u hu w hwu
        · dsimp only [C₁]
          rw [hms₁.applyMoves_eq_of_notMem hw_SU, hC₀ w hw, hzero_outside_SU w hw hw_SU]
      by_cases heven : x % 2 = 0
      · have htr : transfer x = x / 2 := transfer_of_even hx heven
        let k : ℕ := C₁ v / 2
        have hk_mul : 2 * k = C₁ v := by omega
        have hk_int : (k : ℤ) = transfer x := by omega
        rcases isSubtreeMoveSeq_replicate (S := {v, p}) hadj
            (by simp) (by simp) k (by omega) (C := C₁) with
          ⟨hms₂, hv₂, hp₂, hw₂⟩
        refine ⟨ms₁ ++ List.replicate k (v, p), ?_, ?_, ?_⟩
        · rw [isSubtreeMoveSeq_append]
          exact ⟨hms₁.mono (hSU_sub.trans (Finset.subset_insert p _)), hms₂.mono hvp_sub⟩
        · intro w hw
          rw [applyMoves_append]
          change applyMoves C₁ (List.replicate k (v, p)) w = 0
          by_cases hwv : w = v
          · subst hwv
            rw [hv₂]
            omega
          · rw [hw₂ w hwv (fun hwp ↦ hp_notMem_vp (hwp ▸ hw)), hC₁_other w hw hwv]
        · rw [applyMoves_append, hp₂, hC₁_p, hd_eq]
          omega
      · have hx3 : 3 ≤ x := by omega
        have htr : transfer x = (x - 3) / 2 := transfer_of_odd hx3 heven
        let k : ℕ := C₁ v / 2
        have hk_mul : 2 * k + 1 = C₁ v := by omega
        have hk_int : (k : ℤ) - 1 = transfer x := by omega
        rcases isSubtreeMoveSeq_replicate (S := {v, p}) hadj
            (by simp) (by simp) k (by omega) (C := C₁) with
          ⟨hms₂, hv₂, hp₂, hw₂⟩
        let C₂ := applyMoves C₁ (List.replicate k (v, p))
        have hC₂_v : C₂ v = 1 := by
          dsimp only [C₂]
          rw [hv₂]
          omega
        have hC₂_p : C₂ p = C₀ p + k := by
          dsimp only [C₂]
          rw [hp₂, hC₁_p]
        have h2_C₂_p : 2 ≤ C₂ p := by omega
        have hC₃_v : pebblingMove C₂ p v v = 2 := by
          rw [pebblingMove_apply_target, hC₂_v]
        have hms₃ : IsSubtreeMoveSeq G ({v, p} : Finset V) C₂ [(p, v), (v, p)] := by
          rw [isSubtreeMoveSeq_cons, isSubtreeMoveSeq_cons]
          refine ⟨hadj.symm, by simp, by simp, h2_C₂_p, hadj, by simp, by simp, ?_, by simp⟩
          rw [hC₃_v]
        refine ⟨ms₁ ++ (List.replicate k (v, p) ++ [(p, v), (v, p)]), ?_, ?_, ?_⟩
        · rw [isSubtreeMoveSeq_append, isSubtreeMoveSeq_append]
          exact ⟨hms₁.mono (hSU_sub.trans (Finset.subset_insert p _)),
            hms₂.mono hvp_sub, hms₃.mono hvp_sub⟩
        · intro w hw
          rw [applyMoves_append, applyMoves_append]
          change applyMoves C₂ [(p, v), (v, p)] w = 0
          by_cases hwv : w = v
          · subst hwv
            rw [applyMoves_cons, applyMoves_cons, applyMoves_nil,
              pebblingMove_apply_source _ hadj.ne, hC₃_v]
          · have hwp : w ≠ p := fun hwp ↦ hp_notMem_vp (hwp ▸ hw)
            rw [applyMoves_cons, applyMoves_cons, applyMoves_nil,
              pebblingMove_apply_of_ne _ hwv hwp, pebblingMove_apply_of_ne _ hwp hwv]
            dsimp only [C₂]
            rw [hw₂ w hwv hwp, hC₁_other w hw hwv]
        · rw [applyMoves_append, applyMoves_append]
          change (applyMoves C₂ [(p, v), (v, p)] p : ℤ) =
            (C₀ p : ℤ) + branchMessageInt G C v p
          rw [applyMoves_cons, applyMoves_cons, applyMoves_nil, pebblingMove_apply_target,
            pebblingMove_apply_source _ hadj.symm.ne, hC₂_p, hd_eq]
          omega
    · have hx1 : x ≤ 1 := by omega
      have htr : transfer x = 2 * x - 3 := transfer_of_le_one hx1
      let j : ℕ := (2 - x).toNat
      have hj_int : (j : ℤ) = 2 - x := by omega
      have h2j_le : 2 * j ≤ C₀ p := by omega
      rcases isSubtreeMoveSeq_replicate (S := {v, p}) hadj.symm
          (by simp) (by simp) j h2j_le (C := C₀) with
        ⟨hms₁, hp₁, hv₁, hw₁⟩
      let C₁ := applyMoves C₀ (List.replicate j (p, v))
      have hC₁_U : ∀ u ∈ U, ∀ w ∈ G.edgeSide u v, C₁ w = C w := by
        intro u hu w hw
        have hw_vp : w ∈ G.edgeSide v p :=
          hSU_sub (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨u, hu, hw⟩))
        have hwp : w ≠ p := fun h ↦ hp_notMem_vp (h ▸ hw_vp)
        have hwv : w ≠ v := fun h ↦
          (isAcyclic_iff_forall_adj_isBridge.mp hG (hU_adj u hu).symm).notMem_edgeSide (h ▸ hw)
        dsimp only [C₁]
        rw [hw₁ w hwp hwv, hC₀ w hw_vp]
      have hC₁_v : (C₁ v : ℤ) = (C v : ℤ) + (j : ℤ) := by
        dsimp only [C₁]
        rw [hv₁, hC₀_v, Nat.cast_add]
      have hpos₁ : 0 < (C₁ v : ℤ) + ∑ u ∈ U, branchMessageInt G C u v := by
        omega
      obtain ⟨ms₂, hms₂, hclear₂, hv₂⟩ :=
        exists_isSubtreeMoveSeq_schedule_children hG C v U hU_adj hU_att C₁ hC₁_U hpos₁
      let C₂ := applyMoves C₁ ms₂
      have hC₂_v : C₂ v = 2 := by
        have hv_eq : (C₂ v : ℤ) = 2 := by
          change (applyMoves C₁ ms₂ v : ℤ) = 2
          rw [hv₂, hC₁_v]
          omega
        exact_mod_cast hv_eq
      have hC₂_p : C₂ p = C₀ p - 2 * j := by
        change applyMoves C₁ ms₂ p = C₀ p - 2 * j
        rw [hms₂.applyMoves_eq_of_notMem hp_notMem_SU]
        exact hp₁
      have hC₂_other : ∀ w ∈ G.edgeSide v p, w ≠ v → C₂ w = 0 := by
        intro w hw hwv
        by_cases hw_SU : w ∈ S_U
        · rcases Finset.mem_insert.mp hw_SU with rfl | hw_U
          · exact (hwv rfl).elim
          · rcases Finset.mem_biUnion.mp hw_U with ⟨u, hu, hwu⟩
            exact hclear₂ u hu w hwu
        · have hwp : w ≠ p := fun h ↦ hp_notMem_vp (h ▸ hw)
          change applyMoves C₁ ms₂ w = 0
          rw [hms₂.applyMoves_eq_of_notMem hw_SU]
          dsimp only [C₁]
          rw [hw₁ w hwp hwv, hC₀ w hw, hzero_outside_SU w hw hw_SU]
      have hms₃ : IsSubtreeMoveSeq G ({v, p} : Finset V) C₂ [(v, p)] := by
        simp [hadj, hC₂_v]
      refine ⟨List.replicate j (p, v) ++ (ms₂ ++ [(v, p)]), ?_, ?_, ?_⟩
      · rw [isSubtreeMoveSeq_append, isSubtreeMoveSeq_append]
        exact ⟨hms₁.mono hvp_sub,
          hms₂.mono (hSU_sub.trans (Finset.subset_insert p _)), hms₃.mono hvp_sub⟩
      · intro w hw
        rw [applyMoves_append, applyMoves_append]
        change applyMoves C₂ [(v, p)] w = 0
        by_cases hwv : w = v
        · subst hwv
          rw [applyMoves_cons, applyMoves_nil, pebblingMove_apply_source _ hadj.ne, hC₂_v]
        · have hwp : w ≠ p := fun h ↦ hp_notMem_vp (h ▸ hw)
          rw [applyMoves_cons, applyMoves_nil, pebblingMove_apply_of_ne _ hwv hwp,
            hC₂_other w hw hwv]
      · rw [applyMoves_append, applyMoves_append]
        change (applyMoves C₂ [(v, p)] p : ℤ) = (C₀ p : ℤ) + branchMessageInt G C v p
        rw [applyMoves_cons, applyMoves_nil, pebblingMove_apply_target, hC₂_p, hd_eq]
        omega

/-- For any move sequence `ms` staying inside $\{p\} \cup B_{v \mid p}$ in an acyclic graph with
`G.Adj v p`, the final pebble count at $p$ equals $C_0(p) + \phi_{v \mid p}$
(`sections/messages.tex:109`). -/
theorem applyMoves_boundary_eq_add_boundaryFlux [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) {C₀ : V → ℕ} {v p : V} (hadj : G.Adj v p) {ms : List (V × V)}
    (hms : IsSubtreeMoveSeq G (insert p (G.edgeSide v p)) C₀ ms) :
    (applyMoves C₀ ms p : ℤ) = (C₀ p : ℤ) + boundaryFlux ms v p := by
  classical
  rcases isSubtreeMoveSeq_def G (insert p (G.edgeSide v p)) C₀ ms ▸ hms with ⟨hms_leg, hms_mem⟩
  rw [applyMoves_eq_add_sum_boundaryFlux hms_leg p]
  congr 1
  have hv_mem : v ∈ Finset.univ.filter (fun z : V ↦ G.Adj p z) := by simp [hadj.symm]
  refine Finset.sum_eq_single v (fun z hz hzv ↦ ?_) (fun hv ↦ (hv hv_mem).elim)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
  have hz_notMem : z ∉ insert p (G.edgeSide v p) := by
    intro hmem
    rcases Finset.mem_insert.mp hmem with rfl | hmem
    · exact hz.ne rfl
    · have hp_notMem : p ∉ G.edgeSide v p :=
        (isAcyclic_iff_forall_adj_isBridge.mp hG hadj).notMem_edgeSide
      have hedge : s(p, z) ≠ s(v, p) := by
        intro h
        rcases Sym2.eq_iff.mp h with ⟨rfl, -⟩ | ⟨-, rfl⟩
        · exact hadj.ne rfl
        · exact hzv rfl
      exact hp_notMem ((hz.mem_edgeSide_iff hedge).mpr hmem)
  exact boundaryFlux_eq_zero_of_forall_ne fun m hm ↦
    ⟨fun h ↦ hz_notMem (h ▸ (hms_mem m hm).1), fun h ↦ hz_notMem (h ▸ (hms_mem m hm).2)⟩

/-- Upper bound half of Theorem 3.1 (`thm:boundary`, `sections/messages.tex:34–40, 109–110`):
for any move sequence inside $\{p\} \cup B_{v \mid p}$ that clears an occupied branch
$B_{v \mid p}$, the final pile at $p$ is at most $C_0(p) + d_{v \to p}$. -/
theorem applyMoves_boundary_le_add_branchMessageInt [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) (C : V → ℕ) {v p : V} (hadj : G.Adj v p)
    (hocc : IsBranchOccupied G C v p) {C₀ : V → ℕ} (hC₀ : ∀ w ∈ G.edgeSide v p, C₀ w = C w)
    {ms : List (V × V)} (hms : IsSubtreeMoveSeq G (insert p (G.edgeSide v p)) C₀ ms)
    (hclear : ∀ w ∈ G.edgeSide v p, applyMoves C₀ ms w = 0) :
    (applyMoves C₀ ms p : ℤ) ≤ (C₀ p : ℤ) + branchMessageInt G C v p := by
  rw [applyMoves_boundary_eq_add_boundaryFlux hG hadj hms]
  rcases isSubtreeMoveSeq_def G (insert p (G.edgeSide v p)) C₀ ms ▸ hms with ⟨hms_leg, -⟩
  have hocc₀ : IsBranchOccupied G C₀ v p := (isBranchOccupied_congr hC₀).mpr hocc
  have hle := (boundaryFlux_le_and_modEq_of_occupied hG hms_leg hadj hocc₀ hclear).1
  rw [branchMessageInt_congr hG hC₀] at hle
  linarith

/-- Theorem 3.1 (`thm:boundary`, Exact boundary invariant, `sections/messages.tex:34–40`):
for an occupied branch $B = B_{v \mid p}$ with message $d = d_{v \to p}$ and an initial
configuration $C_0$ agreeing with $C$ on $B$, a positive pile at $p$ with $B$ cleared by moves in
$B \cup \{p\}$ is reachable if and only if $(C_0(p) : \mathbb{Z}) + d_{v \to p} > 0$. -/
theorem exists_isSubtreeMoveSeq_clears_and_pos_iff [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) (C : V → ℕ) {v p : V} (hadj : G.Adj v p)
    (hocc : IsBranchOccupied G C v p) {C₀ : V → ℕ} (hC₀ : ∀ w ∈ G.edgeSide v p, C₀ w = C w) :
    (∃ ms : List (V × V),
        IsSubtreeMoveSeq G (insert p (G.edgeSide v p)) C₀ ms ∧
        (∀ w ∈ G.edgeSide v p, applyMoves C₀ ms w = 0) ∧
        0 < applyMoves C₀ ms p) ↔
      0 < (C₀ p : ℤ) + branchMessageInt G C v p := by
  constructor
  · rintro ⟨ms, hms, hclear, hpos⟩
    have hle := applyMoves_boundary_le_add_branchMessageInt hG C hadj hocc hC₀ hms hclear
    omega
  · intro hpos
    obtain ⟨ms, hms, hclear, heq⟩ :=
      exists_isSubtreeMoveSeq_clears_and_eq_add_branchMessageInt hG C hadj hocc C₀ hC₀ hpos
    exact ⟨ms, hms, hclear, by omega⟩

/-! ## Theorem 3.3: Exact rooted stackability -/

/-- If a legal move sequence `ms` on an acyclic graph clears all vertices other than $r$, then the
final pile at $r$ is bounded above by the rooted score $S_r(C)$
(`sections/messages.tex:155–158`). -/
theorem applyMoves_le_rootScore_of_forall_ne_eq_zero [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) {C : V → ℕ} {r : V} {ms : List (V × V)}
    (hms : IsLegalMoveSeq G C ms) (hzero : ∀ w : V, w ≠ r → applyMoves C ms w = 0) :
    (applyMoves C ms r : ℤ) ≤ rootScore G C r := by
  classical
  rw [applyMoves_eq_add_sum_boundaryFlux hms r, rootScore_def]
  gcongr with u hu
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
  have hr_notMem : r ∉ G.edgeSide u r :=
    (isAcyclic_iff_forall_adj_isBridge.mp hG hu.symm).notMem_edgeSide
  exact boundaryFlux_le_branchMessageContrib hG hms hu.symm fun w hw ↦
    hzero w fun hwr ↦ hr_notMem (hwr ▸ hw)

/-- Theorem 3.3 (`thm:root-score`, Exact rooted stackability, `sections/messages.tex:143–147`):
for every configuration $C$ on a finite tree $G$ and every vertex $r \in V$,
$$\mathrm{StackableAt}(G, C, r) \iff S_r(C) > 0.$$ -/
theorem stackableAt_iff_rootScore_pos [Fintype V] {G : SimpleGraph V} (hT : G.IsTree)
    (C : V → ℕ) (r : V) :
    StackableAt G C r ↔ 0 < rootScore G C r := by
  classical
  rw [stackableAt_iff]
  constructor
  · rintro ⟨C', hsteps, hstack⟩
    obtain ⟨ms, hms, rfl⟩ := pebblingSteps_iff_exists_isLegalMoveSeq.mp hsteps
    rcases isStackedAt_iff.mp hstack with ⟨hpos, hzero⟩
    have hle := applyMoves_le_rootScore_of_forall_ne_eq_zero hT.isAcyclic hms hzero
    omega
  · intro hpos
    let U : Finset V :=
      Finset.univ.filter fun u : V ↦ G.Adj r u ∧ IsBranchOccupied G C u r
    have hscore_eq :
        rootScore G C r = (C r : ℤ) + ∑ u ∈ U, branchMessageInt G C u r := by
      rw [rootScore_def]
      congr 1
      simp only [branchMessageContrib_def, ← Finset.sum_filter, Finset.filter_filter, U]
    have hU_adj : ∀ u ∈ U, G.Adj r u := fun u hu ↦ (Finset.mem_filter.mp hu).2.1
    have hU_att :
        ∀ u ∈ U, ∀ C' : V → ℕ, (∀ w ∈ G.edgeSide u r, C' w = C w) →
          0 < (C' r : ℤ) + branchMessageInt G C u r →
          ∃ ms : List (V × V),
            IsSubtreeMoveSeq G (insert r (G.edgeSide u r)) C' ms ∧
            (∀ w ∈ G.edgeSide u r, applyMoves C' ms w = 0) ∧
            (applyMoves C' ms r : ℤ) = (C' r : ℤ) + branchMessageInt G C u r := by
      intro u hu C' hC' hpos'
      rcases (Finset.mem_filter.mp hu).2 with ⟨hadj_ru, hocc_u⟩
      exact exists_isSubtreeMoveSeq_clears_and_eq_add_branchMessageInt
        hT.isAcyclic C hadj_ru.symm hocc_u C' hC' hpos'
    rw [hscore_eq] at hpos
    obtain ⟨ms, hms, hclear, hr⟩ :=
      exists_isSubtreeMoveSeq_schedule_children hT.isAcyclic C r U hU_adj hU_att C
        (fun _ _ _ _ ↦ rfl) hpos
    rcases isSubtreeMoveSeq_def G (insert r (U.biUnion fun u ↦ G.edgeSide u r)) C ms ▸ hms with
      ⟨hms_leg, -⟩
    refine ⟨applyMoves C ms, pebblingSteps_iff_exists_isLegalMoveSeq.mpr ⟨ms, hms_leg, rfl⟩, ?_⟩
    rw [isStackedAt_iff]
    refine ⟨by omega, fun w hwr ↦ ?_⟩
    obtain ⟨u, hadj_ru, hw_ur⟩ := (hT.connected r w).exists_adj_mem_edgeSide hwr
    by_cases hocc_u : IsBranchOccupied G C u r
    · have hu_U : u ∈ U := by simp [U, hadj_ru, hocc_u]
      exact hclear u hu_U w hw_ur
    · have hw_notMem : w ∉ insert r (U.biUnion fun u' ↦ G.edgeSide u' r) := by
        intro hmem
        rcases Finset.mem_insert.mp hmem with rfl | hmem
        · exact hwr rfl
        · rcases Finset.mem_biUnion.mp hmem with ⟨u', hu', hwu'⟩
          rcases (Finset.mem_filter.mp hu').2 with ⟨hadj_ru', hocc_u'⟩
          have hne : u' ≠ u := fun h ↦ hocc_u (h ▸ hocc_u')
          have hdisj := disjoint_edgeSide_of_isAcyclic hT.isAcyclic hadj_ru' hadj_ru hne
          exact Finset.disjoint_left.mp hdisj hwu' hw_ur
      rw [hms.applyMoves_eq_of_notMem hw_notMem]
      exact not_isBranchOccupied_iff.mp hocc_u w hw_ur

/-- A configuration $C$ on a finite tree $G$ is stackable if and only if some vertex has a
positive rooted score $S_r(C) > 0$. -/
theorem isStackable_iff_exists_rootScore_pos [Fintype V] {G : SimpleGraph V} (hT : G.IsTree)
    (C : V → ℕ) :
    IsStackable G C ↔ ∃ r : V, 0 < rootScore G C r := by
  simp only [isStackable_iff, stackableAt_iff_rootScore_pos hT]

/-- Corollary of Theorem 3.3 (`thm:root-score`, `sections/messages.tex:148–149`):
a configuration $C$ on a finite tree $G$ is nonstackable if and only if all its rooted scores are
nonpositive ($S_r(C) \le 0$ for every $r \in V$). -/
theorem not_isStackable_iff_forall_rootScore_nonpos [Fintype V] {G : SimpleGraph V}
    (hT : G.IsTree) (C : V → ℕ) :
    ¬ IsStackable G C ↔ ∀ r : V, rootScore G C r ≤ 0 := by
  rw [isStackable_iff_exists_rootScore_pos hT]
  push Not
  rfl

/-! ## Remark: One-vertex branch with three pebbles -/

/-- Formalization of the Section 3 remark (`sections/messages.tex:162–168`):
an occupied one-vertex branch $B_{v \mid p} = \{v\}$ containing $C(v) = 3$ pebbles has integer
message $d_{v \to p} = F(3) = 0$, and can be cleared to its boundary $p$ with a positive final
pile at $p$ if and only if $p$ has a positive initial pile ($C_0(p) > 0$). -/
theorem one_vertex_branch_three_pebbles_remark [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) {C : V → ℕ} {v p : V} (hadj : G.Adj v p)
    (hleaf : G.edgeSide v p = {v}) (hCv : C v = 3) :
    IsBranchOccupied G C v p ∧
      branchMessageInt G C v p = 0 ∧
      ∀ C₀ : V → ℕ, C₀ v = 3 →
        ((∃ ms : List (V × V),
            IsSubtreeMoveSeq G (insert p (G.edgeSide v p)) C₀ ms ∧
            (∀ w ∈ G.edgeSide v p, applyMoves C₀ ms w = 0) ∧
            0 < applyMoves C₀ ms p) ↔
          0 < C₀ p) := by
  classical
  have hocc : IsBranchOccupied G C v p :=
    isBranchOccupied_iff.mpr ⟨v, G.self_mem_edgeSide v p, by omega⟩
  have hd : branchMessageInt G C v p = 0 := by
    rw [branchMessageInt_eq_of_isAcyclic hG, hCv]
    convert transfer_three using 2
    push_cast
    rw [add_eq_left]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have hu_mem : u ∈ G.edgeSide v p :=
      (edgeSide_ssubset_of_isAcyclic hG hu.1 hu.2.1).subset (G.self_mem_edgeSide u v)
    rw [hleaf, Finset.mem_singleton] at hu_mem
    exact (hu.1.ne hu_mem.symm).elim
  refine ⟨hocc, hd, fun C₀ hC₀v ↦ ?_⟩
  have hC₀ : ∀ w ∈ G.edgeSide v p, C₀ w = C w := by
    intro w hw
    rw [hleaf, Finset.mem_singleton] at hw
    subst hw
    omega
  rw [exists_isSubtreeMoveSeq_clears_and_pos_iff hG C hadj hocc hC₀, hd, add_zero, Nat.cast_pos]

end Papers.arxiv_2609_31811
