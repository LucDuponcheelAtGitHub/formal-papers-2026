module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Scholten,
   "Long Time Behaviour of the Two-Component Becker--Döring System",
   arXiv:2609.29891 (v2), https://arxiv.org/abs/2609.29891v2.
   Original paper copyright (c) 2026 Jens Scholten, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/


public import Papers.arxiv_2609_29891.Defs

import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

/-!
# Spanning Arborescences on the Truncated Cluster Graph

This module formalizes the finite directed cluster graph $G_N$ on $\Omega_{\le N}$, fused-root
spanning arborescences $\mathcal{T}_N$, the edge-product probability distribution, path and subtree
sums, and conditional expectation factorization (§2.2.1) from Jens Scholten, *Long Time Behaviour
of the Two-Component Becker--Döring System*, `arXiv:2609.29891v2`.

## Main declarations

* `TreeEdge`, `SpanningTree`: directed monomer-addition edges on
  $\Omega_{\le N}$ and fused-root spanning arborescences of $G_N$.
* `er`, `es`, `eer`, `ees`,
  `treeWeight`, `treeProb`, `treeExpect`: horizontal and
  vertical edge weights, normalized incoming weights, and spanning-tree expectation.
* `treePath`, `treeSubtree`, `pathEdgeSum`,
  `pathVertexSum`, `subtreeVertexSum`, `incomingEdgeVal`,
  `edgeDiff`: path and subtree random variables and discrete edge differences.

## Source correspondence

* Spanning-tree notation and probability measure (`treeStructure`): `LogSobolevInequality.tex`
  §2.2.1, `notations/treeStructure.tex`.
-/

public section

namespace Papers.arxiv_2609_29891

/-! ### Spanning Arborescences on the Truncated Cluster Graph -/

/-- Directed edge $(u, v) \in E(G_N)$ of the truncated cluster graph on $\Omega_{\le N}$. -/
@[ext]
structure TreeEdge (N : ℕ) where
  /-- Source cluster vertex $u \in \Omega_{\le N}$. -/
  fst : ℕ × ℕ
  /-- Target cluster vertex $v \in \Omega_{\le N}$. -/
  snd : ℕ × ℕ
  /-- Membership of the source vertex in $\Omega_{\le N}$. -/
  fst_mem : fst ∈ omegaLe N
  /-- Strict total-size bound $u_1 + u_2 < N$ on the source vertex. -/
  sum_lt : fst.1 + fst.2 < N
  /-- Monomer addition step $v = (u_1 + 1, u_2)$ or $v = (u_1, u_2 + 1)$. -/
  snd_eq : snd = (fst.1 + 1, fst.2) ∨ snd = (fst.1, fst.2 + 1)
  deriving DecidableEq

lemma TreeEdge.snd_sum {N : ℕ} (f : TreeEdge N) : f.2.1 + f.2.2 = f.1.1 + f.1.2 + 1 := by
  rcases f.snd_eq with h | h <;> simp [h] <;> omega

lemma TreeEdge.two_le_snd_sum {N : ℕ} (f : TreeEdge N) : 2 ≤ f.2.1 + f.2.2 := by
  have h1 := (mem_omegaLe_iff.mp f.fst_mem).1
  have hs := f.snd_sum; omega

lemma TreeEdge.snd_mem {N : ℕ} (f : TreeEdge N) : f.2 ∈ omegaLe N := by
  refine mem_omegaLe_iff.mpr ?_
  have h1 := f.two_le_snd_sum
  have h2 := f.sum_lt
  have hs := f.snd_sum; omega

/-- Finite enumeration of directed edges in $G_N$. -/
noncomputable instance instFintypeTreeEdge (N : ℕ) : Fintype (TreeEdge N) :=
  Fintype.ofInjective
    (fun f : TreeEdge N ↦ ((⟨f.1, f.fst_mem⟩ : omegaLe N), (⟨f.2, f.snd_mem⟩ : omegaLe N)))
    fun f₁ f₂ h ↦ by
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
      exact TreeEdge.ext h.1 h.2

/-- Horizontal incoming edge $((r - 1, s), (r, s))$ into $p = (r, s)$ when $1 \le r$ and
$2 \le r + s \le N$. -/
@[expose]
def inHorizEdge {N : ℕ} (p : ℕ × ℕ) (hp : p ∈ omegaLe N) (h2 : 2 ≤ p.1 + p.2) (hr : 1 ≤ p.1) :
    TreeEdge N :=
  ⟨(p.1 - 1, p.2), p,
    mem_omegaLe_iff.mpr ⟨by omega, by have := (mem_omegaLe_iff.mp hp).2; omega⟩,
    by have := (mem_omegaLe_iff.mp hp).2; omega,
    Or.inl (Prod.ext (by omega) rfl)⟩

/-- Vertical incoming edge $((r, s - 1), (r, s))$ into $p = (r, s)$ when $1 \le s$ and
$2 \le r + s \le N$. -/
@[expose]
def inVertEdge {N : ℕ} (p : ℕ × ℕ) (hp : p ∈ omegaLe N) (h2 : 2 ≤ p.1 + p.2) (hs : 1 ≤ p.2) :
    TreeEdge N :=
  ⟨(p.1, p.2 - 1), p,
    mem_omegaLe_iff.mpr ⟨by omega, by have := (mem_omegaLe_iff.mp hp).2; omega⟩,
    by have := (mem_omegaLe_iff.mp hp).2; omega,
    Or.inr (Prod.ext rfl (by omega))⟩

lemma inHorizEdge_def {N : ℕ} (p : ℕ × ℕ) (hp : p ∈ omegaLe N) (h2 : 2 ≤ p.1 + p.2)
    (hr : 1 ≤ p.1) :
    inHorizEdge p hp h2 hr =
      ⟨(p.1 - 1, p.2), p,
        mem_omegaLe_iff.mpr ⟨by omega, by have := (mem_omegaLe_iff.mp hp).2; omega⟩,
        by have := (mem_omegaLe_iff.mp hp).2; omega,
        Or.inl (Prod.ext (by omega) rfl)⟩ := rfl

@[simp, grind =] lemma inHorizEdge_fst {N : ℕ} (p : ℕ × ℕ) (hp : p ∈ omegaLe N)
    (h2 : 2 ≤ p.1 + p.2) (hr : 1 ≤ p.1) : (inHorizEdge p hp h2 hr).1 = (p.1 - 1, p.2) := rfl

@[simp, grind =] lemma inHorizEdge_snd {N : ℕ} (p : ℕ × ℕ) (hp : p ∈ omegaLe N)
    (h2 : 2 ≤ p.1 + p.2) (hr : 1 ≤ p.1) : (inHorizEdge p hp h2 hr).2 = p := rfl

lemma inVertEdge_def {N : ℕ} (p : ℕ × ℕ) (hp : p ∈ omegaLe N) (h2 : 2 ≤ p.1 + p.2)
    (hs : 1 ≤ p.2) :
    inVertEdge p hp h2 hs =
      ⟨(p.1, p.2 - 1), p,
        mem_omegaLe_iff.mpr ⟨by omega, by have := (mem_omegaLe_iff.mp hp).2; omega⟩,
        by have := (mem_omegaLe_iff.mp hp).2; omega,
        Or.inr (Prod.ext rfl (by omega))⟩ := rfl

@[simp, grind =] lemma inVertEdge_fst {N : ℕ} (p : ℕ × ℕ) (hp : p ∈ omegaLe N)
    (h2 : 2 ≤ p.1 + p.2) (hs : 1 ≤ p.2) : (inVertEdge p hp h2 hs).1 = (p.1, p.2 - 1) := rfl

@[simp, grind =] lemma inVertEdge_snd {N : ℕ} (p : ℕ × ℕ) (hp : p ∈ omegaLe N)
    (h2 : 2 ≤ p.1 + p.2) (hs : 1 ≤ p.2) : (inVertEdge p hp h2 hs).2 = p := rfl

private lemma treeEdge_eq_inHoriz_or_inVert {N : ℕ} (f : TreeEdge N) :
    (∃ hr : 1 ≤ f.2.1, f = inHorizEdge f.2 f.snd_mem f.two_le_snd_sum hr) ∨
      (∃ hs : 1 ≤ f.2.2, f = inVertEdge f.2 f.snd_mem f.two_le_snd_sum hs) := by
  rcases f.snd_eq with h | h
  · exact Or.inl ⟨by simp [h], by ext <;> simp [inHorizEdge, h]⟩
  · exact Or.inr ⟨by simp [h], by ext <;> simp [inVertEdge, h]⟩

/-- Spanning arborescence of $G_N$ with monomer roots $(1, 0)$ and $(0, 1)$ fused: every cluster
vertex $v \in \Omega_{\le N}$ with $2 \le v_1 + v_2$ has a unique incoming edge in `edges`. -/
@[ext]
structure SpanningTree (N : ℕ) where
  /-- Edge set $E(T) \subseteq E(G_N)$ of the spanning arborescence. -/
  edges : Finset (TreeEdge N)
  /-- Unique incoming edge into every non-monomer vertex $v \in \Omega_{\le N}$. -/
  unique_incoming : ∀ v ∈ omegaLe N, 2 ≤ v.1 + v.2 → ∃! f, f ∈ edges ∧ f.2 = v
  deriving DecidableEq

/-- Finite enumeration of fused-root spanning arborescences of $G_N$. -/
noncomputable instance instFintypeSpanningTree (N : ℕ) : Fintype (SpanningTree N) :=
  Fintype.ofInjective SpanningTree.edges fun _ _ ↦ SpanningTree.ext

/-- Canonical horizontal-first spanning arborescence witnessing non-emptiness of
`SpanningTree N`. -/
noncomputable instance instNonemptySpanningTree (N : ℕ) : Nonempty (SpanningTree N) := by
  classical
  refine ⟨⟨(Finset.univ : Finset (TreeEdge N)).filter
    (fun f ↦ f.2.1 = 0 ∨ f.2 = (f.1.1 + 1, f.1.2)), fun v hv h2 ↦ ?_⟩⟩
  by_cases hr : v.1 = 0
  · have hs : 1 ≤ v.2 := by omega
    refine ⟨inVertEdge v hv h2 hs, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hr⟩, rfl⟩, ?_⟩
    rintro f ⟨_, rfl⟩
    rcases treeEdge_eq_inHoriz_or_inVert f with ⟨hr', _⟩ | ⟨_, hEq⟩
    · omega
    · exact hEq
  · have hr' : 1 ≤ v.1 := by omega
    refine ⟨inHorizEdge v hv h2 hr', ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Or.inr (Prod.ext (by simp [inHorizEdge]; omega) rfl)⟩, rfl⟩, ?_⟩
    rintro f ⟨hf_mem, rfl⟩
    have hcond := (Finset.mem_filter.mp hf_mem).2
    rcases treeEdge_eq_inHoriz_or_inVert f with ⟨_, hEq⟩ | ⟨hs, hEq⟩
    · exact hEq
    · exfalso
      rcases hcond with h0 | hfst
      · exact hr h0
      · have h1 := congrArg Prod.fst hfst
        rw [hEq] at h1
        simp [inVertEdge] at h1

/-- Every fused-root spanning arborescence on $\Omega_{\le N}$ has $|\Omega_{\le N}| - 2$ edges. -/
theorem SpanningTree.card_edges {N : ℕ} (T : SpanningTree N) :
    T.edges.card = (omegaLe N).card - 2 := by
  have hbij : T.edges.card = ((omegaLe N).filter (fun v ↦ 2 ≤ v.1 + v.2)).card := by
    refine Finset.card_bij (fun f _ ↦ f.2)
      (fun f _ ↦ Finset.mem_filter.mpr ⟨f.snd_mem, f.two_le_snd_sum⟩)
      (fun f₁ hf₁ f₂ hf₂ hEq ↦ ?_)
      (fun v hv ↦ ?_)
    · obtain ⟨_, _, huniq⟩ := T.unique_incoming f₁.2 f₁.snd_mem f₁.two_le_snd_sum
      exact (huniq f₁ ⟨hf₁, rfl⟩).trans (huniq f₂ ⟨hf₂, hEq.symm⟩).symm
    · rcases Finset.mem_filter.mp hv with ⟨hv1, hv2⟩
      obtain ⟨f, ⟨hf1, hf2⟩, _⟩ := T.unique_incoming v hv1 hv2
      exact ⟨f, hf1, hf2⟩
  rw [hbij]
  rcases (by omega : N = 0 ∨ 1 ≤ N) with rfl | hN1
  · simp
  · have hcompl : (omegaLe N).filter (fun v ↦ ¬ 2 ≤ v.1 + v.2) = {(1, 0), (0, 1)} := by
      ext ⟨r, s⟩
      simp only [Finset.mem_filter, mem_omegaLe_iff, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq]
      omega
    have hcard := Finset.card_filter_add_card_filter_not (s := omegaLe N)
      (p := fun v ↦ 2 ≤ v.1 + v.2)
    rw [hcompl, Finset.card_pair (by decide)] at hcard
    omega

/-- Unique incoming edge $\delta^-(v) \in E(T)$ ending at $v \in \Omega_{\le N}$ for
$2 \le v_1 + v_2$. -/
@[expose]
noncomputable def SpanningTree.inEdge {N : ℕ} (T : SpanningTree N) {v : ℕ × ℕ}
    (hv : v ∈ omegaLe N) (h2 : 2 ≤ v.1 + v.2) : TreeEdge N :=
  (T.unique_incoming v hv h2).choose

lemma SpanningTree.inEdge_mem {N : ℕ} (T : SpanningTree N) {v : ℕ × ℕ}
    (hv : v ∈ omegaLe N) (h2 : 2 ≤ v.1 + v.2) : T.inEdge hv h2 ∈ T.edges :=
  ((T.unique_incoming v hv h2).choose_spec.1).1

@[simp, grind =]
lemma SpanningTree.inEdge_snd {N : ℕ} (T : SpanningTree N) {v : ℕ × ℕ}
    (hv : v ∈ omegaLe N) (h2 : 2 ≤ v.1 + v.2) : (T.inEdge hv h2).2 = v :=
  ((T.unique_incoming v hv h2).choose_spec.1).2

lemma SpanningTree.eq_inEdge {N : ℕ} (T : SpanningTree N) {f : TreeEdge N} (hf : f ∈ T.edges) :
    f = T.inEdge f.snd_mem f.two_le_snd_sum :=
  (T.unique_incoming f.2 f.snd_mem f.two_le_snd_sum).choose_spec.2 f ⟨hf, rfl⟩

/-- Horizontal edge weight $e_{r,s} = e((r - 1, s), (r, s))$, zero when $((r - 1, s), (r, s)) \notin
E(G_N)$. -/
@[expose]
def er {N : ℕ} (e : TreeEdge N → ℝ) (p : ℕ × ℕ) : ℝ :=
  if hp : p ∈ omegaLe N then
    if h2 : 2 ≤ p.1 + p.2 then
      if hr : 1 ≤ p.1 then e (inHorizEdge p hp h2 hr) else 0
    else 0
  else 0

lemma er_def {N : ℕ} (e : TreeEdge N → ℝ) (p : ℕ × ℕ) :
    er e p = if hp : p ∈ omegaLe N then
      if h2 : 2 ≤ p.1 + p.2 then
        if hr : 1 ≤ p.1 then e (inHorizEdge p hp h2 hr) else 0
      else 0
    else 0 := rfl

/-- Vertical edge weight $\dot{e}_{r,s} = e((r, s - 1), (r, s))$, zero when
$((r, s - 1), (r, s)) \notin E(G_N)$. -/
@[expose]
def es {N : ℕ} (e : TreeEdge N → ℝ) (p : ℕ × ℕ) : ℝ :=
  if hp : p ∈ omegaLe N then
    if h2 : 2 ≤ p.1 + p.2 then
      if hs : 1 ≤ p.2 then e (inVertEdge p hp h2 hs) else 0
    else 0
  else 0

lemma es_def {N : ℕ} (e : TreeEdge N → ℝ) (p : ℕ × ℕ) :
    es e p = if hp : p ∈ omegaLe N then
      if h2 : 2 ≤ p.1 + p.2 then
        if hs : 1 ≤ p.2 then e (inVertEdge p hp h2 hs) else 0
      else 0
    else 0 := rfl

@[simp, grind =] lemma er_zero_fst {N : ℕ} (e : TreeEdge N → ℝ) (s : ℕ) : er e (0, s) = 0 := by
  simp [er]

@[simp, grind =] lemma es_zero_snd {N : ℕ} (e : TreeEdge N → ℝ) (r : ℕ) : es e (r, 0) = 0 := by
  simp [es]

lemma er_of_inHorizEdge {N : ℕ} (e : TreeEdge N → ℝ) (f : TreeEdge N)
    (hf : f.2 = (f.1.1 + 1, f.1.2)) : er e f.2 = e f := by
  have hr : 1 ≤ f.2.1 := by simp [hf]
  have hEq : inHorizEdge f.2 f.snd_mem f.two_le_snd_sum hr = f := by
    ext <;> simp [inHorizEdge, hf]
  simp [er, f.snd_mem, f.two_le_snd_sum, hr, hEq]

lemma es_of_inVertEdge {N : ℕ} (e : TreeEdge N → ℝ) (f : TreeEdge N)
    (hf : f.2 = (f.1.1, f.1.2 + 1)) : es e f.2 = e f := by
  have hs : 1 ≤ f.2.2 := by simp [hf]
  have hEq : inVertEdge f.2 f.snd_mem f.two_le_snd_sum hs = f := by
    ext <;> simp [inVertEdge, hf]
  simp [es, f.snd_mem, f.two_le_snd_sum, hs, hEq]

lemma er_nonneg {N : ℕ} {e : TreeEdge N → ℝ} (he : ∀ f, 0 < e f) (p : ℕ × ℕ) : 0 ≤ er e p := by
  rw [er_def]; split_ifs with hp h2 hr
  · exact (he _).le
  all_goals exact le_rfl

lemma es_nonneg {N : ℕ} {e : TreeEdge N → ℝ} (he : ∀ f, 0 < e f) (p : ℕ × ℕ) : 0 ≤ es e p := by
  rw [es_def]; split_ifs with hp h2 hs
  · exact (he _).le
  all_goals exact le_rfl

lemma er_add_es_pos {N : ℕ} {e : TreeEdge N → ℝ} (he : ∀ f, 0 < e f) {p : ℕ × ℕ}
    (hp : p ∈ omegaLe N) (h2 : 2 ≤ p.1 + p.2) : 0 < er e p + es e p := by
  by_cases hr : 1 ≤ p.1
  · have hpos : 0 < er e p := by simp [er, hp, h2, hr, he]
    linarith [es_nonneg he p]
  · have hs : 1 ≤ p.2 := by omega
    have hpos : 0 < es e p := by simp [es, hp, h2, hs, he]
    linarith [er_nonneg he p]

/-- Normalized horizontal incoming probability $e_{r,s} / (e_{r,s} + \dot{e}_{r,s})$, zero when
$e_{r,s} + \dot{e}_{r,s} = 0$. -/
@[expose]
noncomputable def eer {N : ℕ} (e : TreeEdge N → ℝ) (p : ℕ × ℕ) : ℝ :=
  if er e p + es e p = 0 then 0 else er e p / (er e p + es e p)

lemma eer_def {N : ℕ} (e : TreeEdge N → ℝ) (p : ℕ × ℕ) :
    eer e p = if er e p + es e p = 0 then 0 else er e p / (er e p + es e p) := rfl

/-- Normalized vertical incoming probability $\dot{e}_{r,s} / (e_{r,s} + \dot{e}_{r,s})$, zero when
$e_{r,s} + \dot{e}_{r,s} = 0$. -/
@[expose]
noncomputable def ees {N : ℕ} (e : TreeEdge N → ℝ) (p : ℕ × ℕ) : ℝ :=
  if er e p + es e p = 0 then 0 else es e p / (er e p + es e p)

lemma ees_def {N : ℕ} (e : TreeEdge N → ℝ) (p : ℕ × ℕ) :
    ees e p = if er e p + es e p = 0 then 0 else es e p / (er e p + es e p) := rfl

@[simp, grind =] lemma eer_zero_fst {N : ℕ} (e : TreeEdge N → ℝ) (s : ℕ) : eer e (0, s) = 0 := by
  simp [eer]

@[simp, grind =] lemma ees_zero_snd {N : ℕ} (e : TreeEdge N → ℝ) (r : ℕ) : ees e (r, 0) = 0 := by
  simp [ees]

lemma eer_add_ees {N : ℕ} {e : TreeEdge N → ℝ} (he : ∀ f, 0 < e f) {p : ℕ × ℕ}
    (hp : p ∈ omegaLe N) (h2 : 2 ≤ p.1 + p.2) : eer e p + ees e p = 1 := by
  have hpos := (er_add_es_pos he hp h2).ne'
  simp [eer, ees, hpos, ← add_div]

lemma eer_nonneg {N : ℕ} {e : TreeEdge N → ℝ} (he : ∀ f, 0 < e f) (p : ℕ × ℕ) : 0 ≤ eer e p := by
  rw [eer_def]; split_ifs with h0
  · exact le_rfl
  · exact div_nonneg (er_nonneg he p) (add_nonneg (er_nonneg he p) (es_nonneg he p))

lemma ees_nonneg {N : ℕ} {e : TreeEdge N → ℝ} (he : ∀ f, 0 < e f) (p : ℕ × ℕ) : 0 ≤ ees e p := by
  rw [ees_def]; split_ifs with h0
  · exact le_rfl
  · exact div_nonneg (es_nonneg he p) (add_nonneg (er_nonneg he p) (es_nonneg he p))

lemma eer_of_inHorizEdge {N : ℕ} {e : TreeEdge N → ℝ} (he : ∀ g, 0 < e g)
    (f : TreeEdge N) (hf : f.2 = (f.1.1 + 1, f.1.2)) :
    e f / (er e f.2 + es e f.2) = eer e f.2 := by
  have hne := (er_add_es_pos he f.snd_mem f.two_le_snd_sum).ne'
  rw [eer_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne, er_of_inHorizEdge e f hf]

lemma ees_of_inVertEdge {N : ℕ} {e : TreeEdge N → ℝ} (he : ∀ g, 0 < e g)
    (f : TreeEdge N) (hf : f.2 = (f.1.1, f.1.2 + 1)) :
    e f / (er e f.2 + es e f.2) = ees e f.2 := by
  have hne := (er_add_es_pos he f.snd_mem f.two_le_snd_sum).ne'
  rw [ees_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne, es_of_inVertEdge e f hf]

/-- Unnormalized edge-product weight $\nu(T) = \prod_{f \in E(T)} e(f)$ of a spanning tree $T$. -/
@[expose]
def treeWeight {N : ℕ} (e : TreeEdge N → ℝ) (T : SpanningTree N) : ℝ :=
  ∏ f ∈ T.edges, e f

lemma treeWeight_def {N : ℕ} (e : TreeEdge N → ℝ) (T : SpanningTree N) :
    treeWeight e T = ∏ f ∈ T.edges, e f := rfl

lemma treeWeight_pos {N : ℕ} {e : TreeEdge N → ℝ} (he : ∀ f, 0 < e f) (T : SpanningTree N) :
    0 < treeWeight e T :=
  Finset.prod_pos (s := T.edges) fun f _ ↦ he f

lemma sum_treeWeight_pos {N : ℕ} {e : TreeEdge N → ℝ} (he : ∀ f, 0 < e f) :
    0 < ∑ T : SpanningTree N, treeWeight e T :=
  Finset.sum_pos (fun T _ ↦ treeWeight_pos he T) Finset.univ_nonempty

/-- Normalized spanning-tree probability $\nu(T) / \sum_{T'} \nu(T')$. -/
@[expose]
noncomputable def treeProb {N : ℕ} (e : TreeEdge N → ℝ) (T : SpanningTree N) : ℝ :=
  treeWeight e T / ∑ T' : SpanningTree N, treeWeight e T'

lemma treeProb_def {N : ℕ} (e : TreeEdge N → ℝ) (T : SpanningTree N) :
    treeProb e T = treeWeight e T / ∑ T' : SpanningTree N, treeWeight e T' := rfl

lemma treeProb_pos {N : ℕ} {e : TreeEdge N → ℝ} (he : ∀ f, 0 < e f) (T : SpanningTree N) :
    0 < treeProb e T :=
  div_pos (treeWeight_pos he T) (sum_treeWeight_pos he)

lemma sum_treeProb {N : ℕ} {e : TreeEdge N → ℝ} (he : ∀ f, 0 < e f) :
    ∑ T : SpanningTree N, treeProb e T = 1 := by
  simp only [treeProb_def, ← Finset.sum_div]
  exact div_self (sum_treeWeight_pos he).ne'

/-- Expectation $\mathbb{E}[X] = \sum_{T \in \mathcal{T}_N} \mathbb{P}(T) X(T)$ over spanning
trees. -/
@[expose]
noncomputable def treeExpect {N : ℕ} (e : TreeEdge N → ℝ) (X : SpanningTree N → ℝ) : ℝ :=
  ∑ T : SpanningTree N, treeProb e T * X T

lemma treeExpect_def {N : ℕ} (e : TreeEdge N → ℝ) (X : SpanningTree N → ℝ) :
    treeExpect e X = ∑ T : SpanningTree N, treeProb e T * X T := rfl

lemma treeExpect_const {N : ℕ} {e : TreeEdge N → ℝ} (he : ∀ f, 0 < e f) (c : ℝ) :
    treeExpect e (fun _ ↦ c) = c := by
  rw [treeExpect_def, ← Finset.sum_mul, sum_treeProb he, one_mul]

lemma treeExpect_add {N : ℕ} (e : TreeEdge N → ℝ) (X Y : SpanningTree N → ℝ) :
    treeExpect e (fun T ↦ X T + Y T) = treeExpect e X + treeExpect e Y := by
  simp only [treeExpect_def e, mul_add, Finset.sum_add_distrib]

lemma treeExpect_sub {N : ℕ} (e : TreeEdge N → ℝ) (X Y : SpanningTree N → ℝ) :
    treeExpect e (fun T ↦ X T - Y T) = treeExpect e X - treeExpect e Y := by
  simp only [treeExpect_def e, mul_sub, Finset.sum_sub_distrib]

lemma treeExpect_const_mul {N : ℕ} (e : TreeEdge N → ℝ) (c : ℝ) (X : SpanningTree N → ℝ) :
    treeExpect e (fun T ↦ c * X T) = c * treeExpect e X := by
  rw [treeExpect_def e (fun T ↦ c * X T), treeExpect_def e X, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma treeExpect_mono {N : ℕ} {e : TreeEdge N → ℝ} (he : ∀ f, 0 < e f)
    {X Y : SpanningTree N → ℝ} (hXY : ∀ T, X T ≤ Y T) :
    treeExpect e X ≤ treeExpect e Y :=
  Finset.sum_le_sum fun T _ ↦ mul_le_mul_of_nonneg_left (hXY T) (treeProb_pos he T).le

/-- Unique directed path $P^{r,s}(T) \subseteq E(T)$ from the fused monomer root
$\{(1, 0), (0, 1)\}$ to $p = (r, s)$, empty when $p \notin \Omega_{\le N}$ or $r + s < 2$. -/
@[expose]
noncomputable def treePath {N : ℕ} (T : SpanningTree N) (p : ℕ × ℕ) : Finset (TreeEdge N) :=
  if hp : p ∈ omegaLe N ∧ 2 ≤ p.1 + p.2 then
    have hlt : (T.inEdge hp.1 hp.2).1.1 + (T.inEdge hp.1 hp.2).1.2 < p.1 + p.2 := by
      have hs := (T.inEdge hp.1 hp.2).snd_sum
      rw [T.inEdge_snd hp.1 hp.2] at hs; omega
    insert (T.inEdge hp.1 hp.2) (treePath T (T.inEdge hp.1 hp.2).1)
  else ∅
termination_by p.1 + p.2

lemma treePath_of_not_two_le {N : ℕ} (T : SpanningTree N) {p : ℕ × ℕ}
    (hp : ¬ (p ∈ omegaLe N ∧ 2 ≤ p.1 + p.2)) : treePath T p = ∅ := by
  calc
    treePath T p =
        if hp' : p ∈ omegaLe N ∧ 2 ≤ p.1 + p.2 then
          insert (T.inEdge hp'.1 hp'.2) (treePath T (T.inEdge hp'.1 hp'.2).1)
        else ∅ := by rw [treePath]
    _ = ∅ := dite_eq_right_iff.mpr fun h ↦ absurd h hp

@[simp, grind =] lemma treePath_one_zero {N : ℕ} (T : SpanningTree N) : treePath T (1, 0) = ∅ :=
  treePath_of_not_two_le T (by simp)

@[simp, grind =] lemma treePath_zero_one {N : ℕ} (T : SpanningTree N) : treePath T (0, 1) = ∅ :=
  treePath_of_not_two_le T (by simp)

lemma treePath_of_two_le {N : ℕ} (T : SpanningTree N) {p : ℕ × ℕ}
    (hp : p ∈ omegaLe N) (h2 : 2 ≤ p.1 + p.2) :
    treePath T p = insert (T.inEdge hp h2) (treePath T (T.inEdge hp h2).1) := by
  calc
    treePath T p =
        if hp' : p ∈ omegaLe N ∧ 2 ≤ p.1 + p.2 then
          insert (T.inEdge hp'.1 hp'.2) (treePath T (T.inEdge hp'.1 hp'.2).1)
        else ∅ := by rw [treePath]
    _ = insert (T.inEdge hp h2) (treePath T (T.inEdge hp h2).1) := by
      simp only [hp, h2, and_self, ↓reduceDIte]

lemma treePath_subset_edges {N : ℕ} (T : SpanningTree N) (p : ℕ × ℕ) :
    treePath T p ⊆ T.edges := by
  by_cases hp : p ∈ omegaLe N ∧ 2 ≤ p.1 + p.2
  · rw [treePath_of_two_le T hp.1 hp.2]
    have hlt : (T.inEdge hp.1 hp.2).1.1 + (T.inEdge hp.1 hp.2).1.2 < p.1 + p.2 := by
      have hs := (T.inEdge hp.1 hp.2).snd_sum; rw [T.inEdge_snd hp.1 hp.2] at hs; omega
    exact Finset.insert_subset (T.inEdge_mem hp.1 hp.2) (treePath_subset_edges T _)
  · simp [treePath_of_not_two_le T hp]
termination_by p.1 + p.2

lemma snd_sum_le_of_mem_treePath {N : ℕ} (T : SpanningTree N) {p : ℕ × ℕ} {f : TreeEdge N}
    (hf : f ∈ treePath T p) : f.2.1 + f.2.2 ≤ p.1 + p.2 := by
  by_cases hp : p ∈ omegaLe N ∧ 2 ≤ p.1 + p.2
  · rw [treePath_of_two_le T hp.1 hp.2] at hf
    rcases Finset.mem_insert.mp hf with rfl | hf'
    · rw [T.inEdge_snd hp.1 hp.2]
    · have hlt : (T.inEdge hp.1 hp.2).1.1 + (T.inEdge hp.1 hp.2).1.2 < p.1 + p.2 := by
        have hs := (T.inEdge hp.1 hp.2).snd_sum; rw [T.inEdge_snd hp.1 hp.2] at hs; omega
      exact (snd_sum_le_of_mem_treePath T hf').trans hlt.le
  · simp [treePath_of_not_two_le T hp] at hf
termination_by p.1 + p.2

lemma inEdge_notMem_treePath_fst {N : ℕ} (T : SpanningTree N) {p : ℕ × ℕ}
    (hp : p ∈ omegaLe N) (h2 : 2 ≤ p.1 + p.2) :
    T.inEdge hp h2 ∉ treePath T (T.inEdge hp h2).1 := by
  intro hmem
  have hle := snd_sum_le_of_mem_treePath T hmem
  have hs := (T.inEdge hp h2).snd_sum
  omega

lemma eq_of_mem_treePath_same_sum {N : ℕ} (T : SpanningTree N) {p : ℕ × ℕ}
    {f₁ f₂ : TreeEdge N} (hf₁ : f₁ ∈ treePath T p) (hf₂ : f₂ ∈ treePath T p)
    (hsum : f₁.2.1 + f₁.2.2 = f₂.2.1 + f₂.2.2) : f₁ = f₂ := by
  by_cases hp : p ∈ omegaLe N ∧ 2 ≤ p.1 + p.2
  · rw [treePath_of_two_le T hp.1 hp.2] at hf₁ hf₂
    have hs_in : (T.inEdge hp.1 hp.2).2.1 + (T.inEdge hp.1 hp.2).2.2 = p.1 + p.2 := by
      rw [T.inEdge_snd hp.1 hp.2]
    have hs_fst : (T.inEdge hp.1 hp.2).1.1 + (T.inEdge hp.1 hp.2).1.2 + 1 = p.1 + p.2 := by
      have := (T.inEdge hp.1 hp.2).snd_sum; rw [T.inEdge_snd hp.1 hp.2] at this; omega
    rcases Finset.mem_insert.mp hf₁ with rfl | hf₁'
    · rcases Finset.mem_insert.mp hf₂ with rfl | hf₂'
      · rfl
      · have := snd_sum_le_of_mem_treePath T hf₂'; omega
    · rcases Finset.mem_insert.mp hf₂ with rfl | hf₂'
      · have := snd_sum_le_of_mem_treePath T hf₁'; omega
      · exact eq_of_mem_treePath_same_sum T hf₁' hf₂' hsum
  · simp [treePath_of_not_two_le T hp] at hf₁
termination_by p.1 + p.2

/-- Maximal connected subtree $T_{r,s}(T) \subseteq \Omega_{\le N}$ of $T$ rooted at $p = (r, s)$,
empty when $p \notin \Omega_{\le N}$. -/
@[expose]
noncomputable def treeSubtree {N : ℕ} (T : SpanningTree N) (p : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  if p ∈ omegaLe N then
    (omegaLe N).filter (fun q ↦ q = p ∨ ∃ f ∈ treePath T q, f.1 = p)
  else ∅

lemma treeSubtree_def {N : ℕ} (T : SpanningTree N) (p : ℕ × ℕ) :
    treeSubtree T p =
      if p ∈ omegaLe N then
        (omegaLe N).filter (fun q ↦ q = p ∨ ∃ f ∈ treePath T q, f.1 = p)
      else ∅ := rfl

lemma mem_treeSubtree_iff {N : ℕ} {T : SpanningTree N} {p q : ℕ × ℕ} :
    q ∈ treeSubtree T p ↔
      p ∈ omegaLe N ∧ q ∈ omegaLe N ∧ (q = p ∨ ∃ f ∈ treePath T q, f.1 = p) := by
  rw [treeSubtree_def]
  split_ifs with hp <;> simp [hp]

lemma self_mem_treeSubtree {N : ℕ} (T : SpanningTree N) {p : ℕ × ℕ} (hp : p ∈ omegaLe N) :
    p ∈ treeSubtree T p :=
  mem_treeSubtree_iff.mpr ⟨hp, hp, Or.inl rfl⟩

lemma sum_ge_of_mem_treeSubtree {N : ℕ} (T : SpanningTree N) {p q : ℕ × ℕ}
    (hq : q ∈ treeSubtree T p) : p.1 + p.2 ≤ q.1 + q.2 := by
  rcases mem_treeSubtree_iff.mp hq with ⟨_, _, rfl | ⟨f, hf, rfl⟩⟩
  · exact le_rfl
  · have hle := snd_sum_le_of_mem_treePath T hf
    have hs := f.snd_sum; omega

lemma treeSubtree_of_sum_eq {N : ℕ} (T : SpanningTree N) {p : ℕ × ℕ}
    (hp : p ∈ omegaLe N) (hN : p.1 + p.2 = N) : treeSubtree T p = {p} := by
  ext q
  simp only [mem_treeSubtree_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hq_om, rfl | ⟨f, hf, rfl⟩⟩
    · rfl
    · have hle := snd_sum_le_of_mem_treePath T hf
      have hq_le := (mem_omegaLe_iff.mp hq_om).2
      have hs := f.snd_sum; omega
  · rintro rfl; exact ⟨hp, hp, Or.inl rfl⟩

/-- Path-subtree duality: for any $f \in E(T)$ and $q \in \Omega_{\le N}$, $f$ lies on the
root-to-$q$ path $P^q(T)$ if and only if $q$ lies in the subtree $T_{f_2}(T)$ rooted at the target
of $f$. -/
theorem mem_treePath_iff_mem_treeSubtree {N : ℕ} (T : SpanningTree N) {f : TreeEdge N}
    (hf : f ∈ T.edges) {q : ℕ × ℕ} (hq : q ∈ omegaLe N) :
    f ∈ treePath T q ↔ q ∈ treeSubtree T f.2 := by
  suffices ∀ n : ℕ, ∀ u : ℕ × ℕ, u.1 + u.2 = n → u ∈ omegaLe N →
      (f ∈ treePath T u ↔ u ∈ treeSubtree T f.2) by
    exact this (q.1 + q.2) q rfl hq
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u hun hu
    rw [mem_treeSubtree_iff]
    simp only [f.snd_mem, hu, true_and]
    by_cases hu2 : 2 ≤ u.1 + u.2
    · let e_u := T.inEdge hu hu2
      have hs_u : e_u.1.1 + e_u.1.2 + 1 = u.1 + u.2 := by
        have := e_u.snd_sum; rw [T.inEdge_snd hu hu2] at this; omega
      have ih_prev := ih (e_u.1.1 + e_u.1.2) (by omega) e_u.1 rfl e_u.fst_mem
      rw [mem_treeSubtree_iff] at ih_prev
      simp only [f.snd_mem, e_u.fst_mem, true_and] at ih_prev
      rw [treePath_of_two_le T hu hu2, Finset.mem_insert]
      constructor
      · rintro (rfl | hmem)
        · exact Or.inl (T.inEdge_snd hu hu2).symm
        · rcases ih_prev.mp hmem with hfst_eq | ⟨g, hg, hg_fst⟩
          · exact Or.inr ⟨e_u, Finset.mem_insert_self _ _, hfst_eq⟩
          · exact Or.inr ⟨g, Finset.mem_insert_of_mem hg, hg_fst⟩
      · rintro (rfl | ⟨g, hg, hg_fst⟩)
        · exact Or.inl (T.eq_inEdge hf)
        · rcases Finset.mem_insert.mp hg with rfl | hg'
          · exact Or.inr (ih_prev.mpr (Or.inl hg_fst))
          · exact Or.inr (ih_prev.mpr (Or.inr ⟨g, hg', hg_fst⟩))
    · constructor
      · intro hmem
        exact absurd hmem (by simp [treePath_of_not_two_le T (fun h ↦ hu2 h.2)])
      · rintro (rfl | ⟨g, hg, _⟩)
        · exact absurd f.two_le_snd_sum hu2
        · exact absurd hg (by simp [treePath_of_not_two_le T (fun h ↦ hu2 h.2)])

/-- Path edge sum $P^{r,s} h (T) = \sum_{f \in P^{r,s}(T)} h(f)$. -/
@[expose]
noncomputable def pathEdgeSum {N : ℕ} (h : TreeEdge N → ℝ) (p : ℕ × ℕ) (T : SpanningTree N) : ℝ :=
  ∑ f ∈ treePath T p, h f

lemma pathEdgeSum_def {N : ℕ} (h : TreeEdge N → ℝ) (p : ℕ × ℕ) (T : SpanningTree N) :
    pathEdgeSum h p T = ∑ f ∈ treePath T p, h f := rfl

@[simp, grind =] lemma pathEdgeSum_one_zero {N : ℕ} (h : TreeEdge N → ℝ) (T : SpanningTree N) :
    pathEdgeSum h (1, 0) T = 0 := by simp [pathEdgeSum]

@[simp, grind =] lemma pathEdgeSum_zero_one {N : ℕ} (h : TreeEdge N → ℝ) (T : SpanningTree N) :
    pathEdgeSum h (0, 1) T = 0 := by simp [pathEdgeSum]

/-- Path target-vertex sum $P^{r,s} g_{k,l} (T) = \sum_{f = (v, w) \in P^{r,s}(T)} g_w$. -/
@[expose]
noncomputable def pathVertexSum {N : ℕ} (g : ℕ × ℕ → ℝ) (p : ℕ × ℕ) (T : SpanningTree N) : ℝ :=
  ∑ f ∈ treePath T p, g f.2

lemma pathVertexSum_def {N : ℕ} (g : ℕ × ℕ → ℝ) (p : ℕ × ℕ) (T : SpanningTree N) :
    pathVertexSum g p T = ∑ f ∈ treePath T p, g f.2 := rfl

lemma pathVertexSum_eq_pathEdgeSum {N : ℕ} (g : ℕ × ℕ → ℝ) (p : ℕ × ℕ) (T : SpanningTree N) :
    pathVertexSum g p T = pathEdgeSum (fun f ↦ g f.2) p T := rfl

@[simp, grind =] lemma pathVertexSum_one_zero {N : ℕ} (g : ℕ × ℕ → ℝ) (T : SpanningTree N) :
    pathVertexSum g (1, 0) T = 0 := by simp [pathVertexSum]

@[simp, grind =] lemma pathVertexSum_zero_one {N : ℕ} (g : ℕ × ℕ → ℝ) (T : SpanningTree N) :
    pathVertexSum g (0, 1) T = 0 := by simp [pathVertexSum]

/-- Subtree vertex sum $T_{r,s} g (T) = \sum_{(k, l) \in T_{r,s}(T)} g_{k,l}$. -/
@[expose]
noncomputable def subtreeVertexSum {N : ℕ} (g : ℕ × ℕ → ℝ) (p : ℕ × ℕ) (T : SpanningTree N) : ℝ :=
  ∑ q ∈ treeSubtree T p, g q

lemma subtreeVertexSum_def {N : ℕ} (g : ℕ × ℕ → ℝ) (p : ℕ × ℕ) (T : SpanningTree N) :
    subtreeVertexSum g p T = ∑ q ∈ treeSubtree T p, g q := rfl

/-- Value $h_{\delta^-(r,s)}(T) = h(\delta^-(r, s))$ on the unique incoming edge at $p = (r, s)$ in
$T$, zero when $p \notin \Omega_{\le N}$ or $r + s < 2$. -/
@[expose]
noncomputable def incomingEdgeVal {N : ℕ} (h : TreeEdge N → ℝ) (p : ℕ × ℕ)
    (T : SpanningTree N) : ℝ :=
  if hp : p ∈ omegaLe N ∧ 2 ≤ p.1 + p.2 then h (T.inEdge hp.1 hp.2) else 0

lemma incomingEdgeVal_def {N : ℕ} (h : TreeEdge N → ℝ) (p : ℕ × ℕ) (T : SpanningTree N) :
    incomingEdgeVal h p T =
      if hp : p ∈ omegaLe N ∧ 2 ≤ p.1 + p.2 then h (T.inEdge hp.1 hp.2) else 0 := rfl

/-- Discrete difference $\Delta g (f) = g_w - g_v$ along a directed edge $f = (v, w) \in E(G_N)$. -/
@[expose]
def edgeDiff {N : ℕ} (g : ℕ × ℕ → ℝ) (f : TreeEdge N) : ℝ := g f.2 - g f.1

lemma edgeDiff_def {N : ℕ} (g : ℕ × ℕ → ℝ) (f : TreeEdge N) : edgeDiff g f = g f.2 - g f.1 := rfl
@[simp, grind =] lemma edgeDiff_apply {N : ℕ} (g : ℕ × ℕ → ℝ) (f : TreeEdge N) :
    edgeDiff g f = g f.2 - g f.1 := rfl

/-- Horizontal edge evaluation $h_{r,s} = h((r - 1, s), (r, s))$, zero outside $E(G_N)$. -/
@[expose]
def edgeValR {N : ℕ} (h : TreeEdge N → ℝ) (p : ℕ × ℕ) : ℝ := er h p

lemma edgeValR_def {N : ℕ} (h : TreeEdge N → ℝ) (p : ℕ × ℕ) : edgeValR h p = er h p := rfl

/-- Vertical edge evaluation $\dot{h}_{r,s} = h((r, s - 1), (r, s))$, zero outside $E(G_N)$. -/
@[expose]
def edgeValS {N : ℕ} (h : TreeEdge N → ℝ) (p : ℕ × ℕ) : ℝ := es h p

lemma edgeValS_def {N : ℕ} (h : TreeEdge N → ℝ) (p : ℕ × ℕ) : edgeValS h p = es h p := rfl

/-- Replacing the unique incoming edge at $v$ in $T$ by another edge $f_0$ with $f_0.2 = v$. -/
private noncomputable def swapInEdge {N : ℕ} (T : SpanningTree N) {v : ℕ × ℕ}
    (hv : v ∈ omegaLe N) (h2 : 2 ≤ v.1 + v.2) (f₀ : TreeEdge N) (hf₀ : f₀.2 = v) :
    SpanningTree N where
  edges := insert f₀ (T.edges.erase (T.inEdge hv h2))
  unique_incoming := by
    intro w hw hw2
    by_cases hwv : w = v
    · subst hwv
      refine ⟨f₀, ⟨Finset.mem_insert_self _ _, hf₀⟩, fun f ⟨hf_mem, hf_snd⟩ ↦ ?_⟩
      rcases Finset.mem_insert.mp hf_mem with rfl | hf_er
      · rfl
      · rcases Finset.mem_erase.mp hf_er with ⟨hne, hf_in⟩
        exact absurd ((T.unique_incoming w hv h2).choose_spec.2 f ⟨hf_in, hf_snd⟩) hne
    · obtain ⟨g, ⟨hg_mem, hg_snd⟩, hg_uniq⟩ := T.unique_incoming w hw hw2
      have hg_ne : g ≠ T.inEdge hv h2 := by
        intro hEq; apply hwv; rw [← hg_snd, hEq, T.inEdge_snd hv h2]
      refine ⟨g, ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hg_ne, hg_mem⟩), hg_snd⟩,
        fun f ⟨hf_mem, hf_snd⟩ ↦ ?_⟩
      rcases Finset.mem_insert.mp hf_mem with rfl | hf_er
      · exact absurd (hf_snd.symm.trans hf₀) hwv
      · exact hg_uniq f ⟨(Finset.mem_erase.mp hf_er).2, hf_snd⟩

/-- Factorization of `treeExpect` for random variables independent of the incoming edge at $v$. -/
lemma treeExpect_ite_mem_eq {N : ℕ} {e : TreeEdge N → ℝ} (he : ∀ f, 0 < e f)
    {f₀ : TreeEdge N} {F : SpanningTree N → ℝ}
    (hF : ∀ T₁ T₂ : SpanningTree N,
      (∀ f : TreeEdge N, f.2 ≠ f₀.2 → (f ∈ T₁.edges ↔ f ∈ T₂.edges)) → F T₁ = F T₂) :
    treeExpect e (fun T ↦ if f₀ ∈ T.edges then F T else 0) =
      (e f₀ / (er e f₀.2 + es e f₀.2)) * treeExpect e F := by
  classical
  have hv : f₀.2 ∈ omegaLe N := f₀.snd_mem
  have h2 : 2 ≤ f₀.2.1 + f₀.2.2 := f₀.two_le_snd_sum
  have hden_pos : 0 < er e f₀.2 + es e f₀.2 := er_add_es_pos he hv h2
  have hZ_pos : 0 < ∑ T' : SpanningTree N, treeWeight e T' := sum_treeWeight_pos he
  let S₀ : Finset (SpanningTree N) := Finset.univ.filter (fun T ↦ f₀ ∈ T.edges)
  have hWeight_erase : ∀ T : SpanningTree N,
      treeWeight e T = e (T.inEdge hv h2) * ∏ f ∈ T.edges.erase (T.inEdge hv h2), e f :=
    fun T ↦ (Finset.mul_prod_erase T.edges e (T.inEdge_mem hv h2)).symm
  have hSwap_sum : ∀ g : TreeEdge N, g.2 = f₀.2 →
      ∑ T ∈ Finset.univ.filter (fun T : SpanningTree N ↦ g ∈ T.edges), treeWeight e T * F T =
        e g * ∑ T ∈ S₀, (∏ f ∈ T.edges.erase f₀, e f) * F T := by
    intro g hg
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun T _ ↦ swapInEdge T hv h2 f₀ rfl)
      (fun T _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩)
      (fun T₁ hT₁ T₂ hT₂ hEq ↦ ?_)
      (fun T hT ↦ ?_)
      (fun T hT ↦ ?_)
    · have hg1 : T₁.inEdge hv h2 = g :=
        ((T₁.unique_incoming f₀.2 hv h2).choose_spec.2 g ⟨(Finset.mem_filter.mp hT₁).2, hg⟩).symm
      have hg2 : T₂.inEdge hv h2 = g :=
        ((T₂.unique_incoming f₀.2 hv h2).choose_spec.2 g ⟨(Finset.mem_filter.mp hT₂).2, hg⟩).symm
      ext f
      by_cases hfv : f.2 = f₀.2
      · constructor <;> intro hf_in
        · have hf1 : f = g := hg1 ▸ (T₁.unique_incoming f₀.2 hv h2).choose_spec.2 f ⟨hf_in, hfv⟩
          exact hf1 ▸ (Finset.mem_filter.mp hT₂).2
        · have hf2 : f = g := hg2 ▸ (T₂.unique_incoming f₀.2 hv h2).choose_spec.2 f ⟨hf_in, hfv⟩
          exact hf2 ▸ (Finset.mem_filter.mp hT₁).2
      · have hmem : f ∈ (swapInEdge T₁ hv h2 f₀ rfl).edges ↔
            f ∈ (swapInEdge T₂ hv h2 f₀ rfl).edges := by rw [hEq]
        have hnf0 : f ≠ f₀ := fun h ↦ hfv (congrArg TreeEdge.snd h)
        have hnf1 : f ≠ T₁.inEdge hv h2 :=
          fun h ↦ hfv ((congrArg TreeEdge.snd h).trans (T₁.inEdge_snd hv h2))
        have hnf2 : f ≠ T₂.inEdge hv h2 :=
          fun h ↦ hfv ((congrArg TreeEdge.snd h).trans (T₂.inEdge_snd hv h2))
        simpa [swapInEdge, hnf0, hnf1, hnf2] using hmem
    · refine ⟨swapInEdge T hv h2 g hg,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩, ?_⟩
      ext f
      by_cases hfv : f.2 = f₀.2
      · constructor <;> intro hf_in
        · rcases Finset.mem_insert.mp hf_in with rfl | hf_er
          · exact (Finset.mem_filter.mp hT).2
          · rcases Finset.mem_erase.mp hf_er with ⟨hne, hf_in'⟩
            exact absurd (((swapInEdge T hv h2 g hg).unique_incoming f₀.2 hv h2).choose_spec.2 f
              ⟨hf_in', hfv⟩) hne
        · have hf0_in : T.inEdge hv h2 = f₀ :=
            ((T.unique_incoming f₀.2 hv h2).choose_spec.2 f₀
              ⟨(Finset.mem_filter.mp hT).2, rfl⟩).symm
          have hf_eq : f = f₀ :=
            ((T.unique_incoming f₀.2 hv h2).choose_spec.2 f ⟨hf_in, hfv⟩).trans hf0_in
          rw [hf_eq]; exact Finset.mem_insert_self _ _
      · have hnf0 : f ≠ f₀ := fun h ↦ hfv (congrArg TreeEdge.snd h)
        have hnfg : f ≠ g := fun h ↦ hfv ((congrArg TreeEdge.snd h).trans hg)
        have hnfT : f ≠ T.inEdge hv h2 :=
          fun h ↦ hfv ((congrArg TreeEdge.snd h).trans (T.inEdge_snd hv h2))
        have hnfS : f ≠ (swapInEdge T hv h2 g hg).inEdge hv h2 :=
          fun h ↦ hfv ((congrArg TreeEdge.snd h).trans
            ((swapInEdge T hv h2 g hg).inEdge_snd hv h2))
        change f ∈ insert f₀ ((insert g (T.edges.erase (T.inEdge hv h2))).erase
          ((swapInEdge T hv h2 g hg).inEdge hv h2)) ↔ f ∈ T.edges
        simp [hnf0, hnfg, hnfT, hnfS]
    · have hgT : T.inEdge hv h2 = g :=
        ((T.unique_incoming f₀.2 hv h2).choose_spec.2 g ⟨(Finset.mem_filter.mp hT).2, hg⟩).symm
      have herase_eq : (swapInEdge T hv h2 f₀ rfl).edges.erase f₀ = T.edges.erase g := by
        ext f
        by_cases hfv : f.2 = f₀.2
        · have h1 : f ∉ (swapInEdge T hv h2 f₀ rfl).edges.erase f₀ := by
            simp only [swapInEdge, Finset.mem_erase, Finset.mem_insert, not_and]
            rintro hne (rfl | ⟨hne', hf_in⟩)
            · exact hne rfl
            · exact hne' ((T.unique_incoming f₀.2 hv h2).choose_spec.2 f ⟨hf_in, hfv⟩)
          have h2' : f ∉ T.edges.erase g := by
            simp only [Finset.mem_erase, not_and]
            intro hne hf_in
            exact hne (((T.unique_incoming f₀.2 hv h2).choose_spec.2 f ⟨hf_in, hfv⟩).trans hgT)
          simp [h1, h2']
        · have hnf0 : f ≠ f₀ := fun h ↦ hfv (congrArg TreeEdge.snd h)
          have hnfg : f ≠ g := fun h ↦ hfv ((congrArg TreeEdge.snd h).trans hg)
          simp [swapInEdge, hgT, hnf0, hnfg]
      have hF_eq : F T = F (swapInEdge T hv h2 f₀ rfl) := by
        refine hF T (swapInEdge T hv h2 f₀ rfl) fun f hfv ↦ ?_
        have hnf0 : f ≠ f₀ := fun h ↦ hfv (congrArg TreeEdge.snd h)
        have hnfT : f ≠ T.inEdge hv h2 :=
          fun h ↦ hfv ((congrArg TreeEdge.snd h).trans (T.inEdge_snd hv h2))
        simp [swapInEdge, hnf0, hnfT]
      have hw := hWeight_erase T
      rw [hgT] at hw
      rw [hw, herase_eq, hF_eq]; ring
  have hTotal : ∑ T : SpanningTree N, treeWeight e T * F T =
      (er e f₀.2 + es e f₀.2) * ∑ T ∈ S₀, (∏ f ∈ T.edges.erase f₀, e f) * F T := by
    by_cases hr : 1 ≤ f₀.2.1
    · by_cases hs : 1 ≤ f₀.2.2
      · let fh := inHorizEdge f₀.2 hv h2 hr
        let fv := inVertEdge f₀.2 hv h2 hs
        have hpart : (Finset.univ : Finset (SpanningTree N)) =
            Finset.univ.filter (fun T ↦ fh ∈ T.edges) ∪
              Finset.univ.filter (fun T ↦ fv ∈ T.edges) := by
          ext T
          simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
          rcases treeEdge_eq_inHoriz_or_inVert (T.inEdge hv h2) with ⟨hr', hEq⟩ | ⟨hs', hEq⟩
          · left
            have h1 : fh = T.inEdge hv h2 := by
              rw [hEq]; ext <;> simp [fh, inHorizEdge]
            rw [h1]; exact T.inEdge_mem hv h2
          · right
            have h1 : fv = T.inEdge hv h2 := by
              rw [hEq]; ext <;> simp [fv, inVertEdge]
            rw [h1]; exact T.inEdge_mem hv h2
        have hdisj : Disjoint (Finset.univ.filter (fun T : SpanningTree N ↦ fh ∈ T.edges))
            (Finset.univ.filter (fun T : SpanningTree N ↦ fv ∈ T.edges)) := by
          rw [Finset.disjoint_left]
          intro T h1 h2'
          have heq : fh = fv :=
            ((T.unique_incoming f₀.2 hv h2).choose_spec.2 fh
              ⟨(Finset.mem_filter.mp h1).2, rfl⟩).trans
              ((T.unique_incoming f₀.2 hv h2).choose_spec.2 fv
                ⟨(Finset.mem_filter.mp h2').2, rfl⟩).symm
          have hfst : fh.1.1 = fv.1.1 := congrArg (fun x ↦ x.1.1) heq
          simp [fh, fv, inHorizEdge, inVertEdge] at hfst; omega
        rw [hpart, Finset.sum_union hdisj, hSwap_sum fh rfl, hSwap_sum fv rfl]
        have her : er e f₀.2 = e fh := by simp [er, hv, h2, hr, fh]
        have hes : es e f₀.2 = e fv := by simp [es, hv, h2, hs, fv]
        rw [her, hes]; ring
      · let fh := inHorizEdge f₀.2 hv h2 hr
        have huniv : Finset.univ.filter (fun T : SpanningTree N ↦ fh ∈ T.edges) = Finset.univ := by
          ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          rcases treeEdge_eq_inHoriz_or_inVert (T.inEdge hv h2) with ⟨_, hEq⟩ | ⟨hs', _⟩
          · have h1 : fh = T.inEdge hv h2 := by rw [hEq]; ext <;> simp [fh, inHorizEdge]
            rw [h1]; exact T.inEdge_mem hv h2
          · rw [T.inEdge_snd hv h2] at hs'; omega
        rw [← huniv, hSwap_sum fh rfl]
        have her : er e f₀.2 = e fh := by simp [er, hv, h2, hr, fh]
        have hes : es e f₀.2 = 0 := by simp [es, hs]
        rw [her, hes]; ring
    · have hs : 1 ≤ f₀.2.2 := by omega
      let fv := inVertEdge f₀.2 hv h2 hs
      have huniv : Finset.univ.filter (fun T : SpanningTree N ↦ fv ∈ T.edges) = Finset.univ := by
        ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rcases treeEdge_eq_inHoriz_or_inVert (T.inEdge hv h2) with ⟨hr', _⟩ | ⟨_, hEq⟩
        · rw [T.inEdge_snd hv h2] at hr'; omega
        · have h1 : fv = T.inEdge hv h2 := by rw [hEq]; ext <;> simp [fv, inVertEdge]
          rw [h1]; exact T.inEdge_mem hv h2
      rw [← huniv, hSwap_sum fv rfl]
      have her : er e f₀.2 = 0 := by simp [er, hr]
      have hes : es e f₀.2 = e fv := by simp [es, hv, h2, hs, fv]
      rw [her, hes]; ring
  have hLHS : treeExpect e (fun T ↦ if f₀ ∈ T.edges then F T else 0) =
      (∑ T ∈ S₀, treeWeight e T * F T) / ∑ T' : SpanningTree N, treeWeight e T' := by
    rw [treeExpect_def, Finset.sum_div]
    simp only [S₀, Finset.sum_filter, treeProb_def]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    split_ifs <;> ring
  have hRHS : treeExpect e F =
      (∑ T : SpanningTree N, treeWeight e T * F T) / ∑ T' : SpanningTree N, treeWeight e T' := by
    rw [treeExpect_def, Finset.sum_div]
    exact Finset.sum_congr rfl fun T _ ↦ by rw [treeProb_def]; ring
  rw [hLHS, hRHS, hSwap_sum f₀ rfl, hTotal]
  field_simp [hden_pos.ne', hZ_pos.ne']

/-- Decomposition of $\mathbb{E}[\Phi(\delta^-(p), T)]$ into horizontal and vertical incoming
branches when $\Phi(f, \cdot)$ does not depend on the incoming edge at $p$. -/
lemma treeExpect_incoming_decomp {N : ℕ} {e : TreeEdge N → ℝ} (he : ∀ f, 0 < e f)
    {p : ℕ × ℕ} (hp : p ∈ omegaLe N) (h2 : 2 ≤ p.1 + p.2)
    (Φ : TreeEdge N → SpanningTree N → ℝ)
    (hΦ : ∀ f : TreeEdge N, f.2 = p → ∀ T₁ T₂ : SpanningTree N,
      (∀ g : TreeEdge N, g.2 ≠ p → (g ∈ T₁.edges ↔ g ∈ T₂.edges)) → Φ f T₁ = Φ f T₂) :
    treeExpect e (fun T ↦ Φ (T.inEdge hp h2) T) =
      (if hr : 1 ≤ p.1 then eer e p * treeExpect e (Φ (inHorizEdge p hp h2 hr)) else 0) +
        (if hs : 1 ≤ p.2 then ees e p * treeExpect e (Φ (inVertEdge p hp h2 hs)) else 0) := by
  classical
  have hpoint : ∀ T : SpanningTree N, Φ (T.inEdge hp h2) T =
      (if hr : 1 ≤ p.1 then
        if inHorizEdge p hp h2 hr ∈ T.edges then Φ (inHorizEdge p hp h2 hr) T else 0
      else 0) +
      (if hs : 1 ≤ p.2 then
        if inVertEdge p hp h2 hs ∈ T.edges then Φ (inVertEdge p hp h2 hs) T else 0
      else 0) := by
    intro T
    rcases treeEdge_eq_inHoriz_or_inVert (T.inEdge hp h2) with ⟨hr', hEq⟩ | ⟨hs', hEq⟩
    · have hr : 1 ≤ p.1 := by rwa [T.inEdge_snd hp h2] at hr'
      have h1 : T.inEdge hp h2 = inHorizEdge p hp h2 hr := by
        rw [hEq]; ext <;> simp [inHorizEdge]
      have hmem : inHorizEdge p hp h2 hr ∈ T.edges := h1 ▸ T.inEdge_mem hp h2
      simp only [hr, ↓reduceDIte, hmem, ↓reduceIte, h1]
      by_cases hs : 1 ≤ p.2
      · have hnmem : inVertEdge p hp h2 hs ∉ T.edges := by
          intro hfv
          have heq := (T.unique_incoming p hp h2).choose_spec.2 _ ⟨hfv, rfl⟩
          have hfst := congrArg (fun x ↦ x.1.1) (heq.trans h1)
          simp [inHorizEdge, inVertEdge] at hfst; omega
        simp [hs, hnmem]
      · simp [hs]
    · have hs : 1 ≤ p.2 := by rwa [T.inEdge_snd hp h2] at hs'
      have h1 : T.inEdge hp h2 = inVertEdge p hp h2 hs := by
        rw [hEq]; ext <;> simp [inVertEdge]
      have hmem : inVertEdge p hp h2 hs ∈ T.edges := h1 ▸ T.inEdge_mem hp h2
      simp only [hs, ↓reduceDIte, hmem, ↓reduceIte, h1]
      by_cases hr : 1 ≤ p.1
      · have hnmem : inHorizEdge p hp h2 hr ∉ T.edges := by
          intro hfh
          have heq := (T.unique_incoming p hp h2).choose_spec.2 _ ⟨hfh, rfl⟩
          have hfst := congrArg (fun x ↦ x.1.1) (heq.trans h1)
          simp [inHorizEdge, inVertEdge] at hfst; omega
        simp [hr, hnmem]
      · simp [hr]
  rw [show (fun T ↦ Φ (T.inEdge hp h2) T) = _ from funext hpoint, treeExpect_add]
  congr 1
  · by_cases hr : 1 ≤ p.1
    · simp only [hr, ↓reduceDIte]
      let fh := inHorizEdge p hp h2 hr
      have hEq := treeExpect_ite_mem_eq he (f₀ := fh) (F := Φ fh) (hΦ fh rfl)
      have heer : e fh / (er e fh.2 + es e fh.2) = eer e p :=
        eer_of_inHorizEdge he fh (Prod.ext (by simp [fh, inHorizEdge]; omega) rfl)
      rwa [heer] at hEq
    · simp only [hr, ↓reduceDIte, treeExpect_const he]
  · by_cases hs : 1 ≤ p.2
    · simp only [hs, ↓reduceDIte]
      let fv := inVertEdge p hp h2 hs
      have hEq := treeExpect_ite_mem_eq he (f₀ := fv) (F := Φ fv) (hΦ fv rfl)
      have hees : e fv / (er e fv.2 + es e fv.2) = ees e p :=
        ees_of_inVertEdge he fv (Prod.ext rfl (by simp [fv, inVertEdge]; omega))
      rwa [hees] at hEq
    · simp only [hs, ↓reduceDIte, treeExpect_const he]

lemma treePath_congr_of_lt {N : ℕ} {T₁ T₂ : SpanningTree N} {q : ℕ × ℕ} {m : ℕ}
    (hlt : q.1 + q.2 < m)
    (heq : ∀ f : TreeEdge N, f.2.1 + f.2.2 < m → (f ∈ T₁.edges ↔ f ∈ T₂.edges)) :
    treePath T₁ q = treePath T₂ q := by
  by_cases hq : q ∈ omegaLe N ∧ 2 ≤ q.1 + q.2
  · have hin_eq : T₁.inEdge hq.1 hq.2 = T₂.inEdge hq.1 hq.2 := by
      have hmem2 : T₁.inEdge hq.1 hq.2 ∈ T₂.edges :=
        (heq _ (by rw [T₁.inEdge_snd hq.1 hq.2]; exact hlt)).mp (T₁.inEdge_mem hq.1 hq.2)
      exact (T₂.unique_incoming q hq.1 hq.2).choose_spec.2 _ ⟨hmem2, T₁.inEdge_snd hq.1 hq.2⟩
    have hlt' : (T₁.inEdge hq.1 hq.2).1.1 + (T₁.inEdge hq.1 hq.2).1.2 < q.1 + q.2 := by
      have hs := (T₁.inEdge hq.1 hq.2).snd_sum; rw [T₁.inEdge_snd hq.1 hq.2] at hs; omega
    rw [treePath_of_two_le T₁ hq.1 hq.2, treePath_of_two_le T₂ hq.1 hq.2, ← hin_eq,
      treePath_congr_of_lt (hlt'.trans hlt) heq]
  · simp [treePath_of_not_two_le T₁ hq, treePath_of_not_two_le T₂ hq]
termination_by q.1 + q.2

lemma treeSubtree_congr_of_ge {N : ℕ} {T₁ T₂ : SpanningTree N} {p : ℕ × ℕ} {m : ℕ}
    (hge : m ≤ p.1 + p.2)
    (heq : ∀ f : TreeEdge N, m < f.2.1 + f.2.2 → (f ∈ T₁.edges ↔ f ∈ T₂.edges)) :
    treeSubtree T₁ p = treeSubtree T₂ p := by
  suffices ∀ n : ℕ, ∀ q : ℕ × ℕ, q.1 + q.2 = n → (q ∈ treeSubtree T₁ p ↔ q ∈ treeSubtree T₂ p) by
    ext q; exact this (q.1 + q.2) q rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro q hqn
    by_cases hle : q.1 + q.2 ≤ p.1 + p.2
    · constructor <;> intro hmem
      · have hge' := sum_ge_of_mem_treeSubtree T₁ hmem
        rcases mem_treeSubtree_iff.mp hmem with ⟨hp_om, _, rfl | ⟨f, hf, rfl⟩⟩
        · exact self_mem_treeSubtree T₂ hp_om
        · have := snd_sum_le_of_mem_treePath T₁ hf
          have := f.snd_sum; omega
      · have hge' := sum_ge_of_mem_treeSubtree T₂ hmem
        rcases mem_treeSubtree_iff.mp hmem with ⟨hp_om, _, rfl | ⟨f, hf, rfl⟩⟩
        · exact self_mem_treeSubtree T₁ hp_om
        · have := snd_sum_le_of_mem_treePath T₂ hf
          have := f.snd_sum; omega
    · by_cases hp_om : p ∈ omegaLe N
      · by_cases hq_om : q ∈ omegaLe N
        · have hq2 : 2 ≤ q.1 + q.2 := by have := (mem_omegaLe_iff.mp hp_om).1; omega
          have hin_eq : T₁.inEdge hq_om hq2 = T₂.inEdge hq_om hq2 := by
            have hmem2 : T₁.inEdge hq_om hq2 ∈ T₂.edges :=
              (heq _ (by rw [T₁.inEdge_snd hq_om hq2]; omega)).mp (T₁.inEdge_mem hq_om hq2)
            exact (T₂.unique_incoming q hq_om hq2).choose_spec.2 _
              ⟨hmem2, T₁.inEdge_snd hq_om hq2⟩
          let e₁ := T₁.inEdge hq_om hq2
          have hs₁ : e₁.1.1 + e₁.1.2 + 1 = q.1 + q.2 := by
            have := e₁.snd_sum; rw [T₁.inEdge_snd hq_om hq2] at this; omega
          have hstep : ∀ T : SpanningTree N, T.inEdge hq_om hq2 = e₁ →
              (q ∈ treeSubtree T p ↔ e₁.1 ∈ treeSubtree T p) := by
            intro T hTe
            rw [mem_treeSubtree_iff, mem_treeSubtree_iff]
            simp only [hp_om, hq_om, e₁.fst_mem, true_and,
              show q ≠ p by intro h; subst h; omega, false_or,
              treePath_of_two_le T hq_om hq2, hTe, Finset.mem_insert]
            exact ⟨fun ⟨f, hf, hfp⟩ ↦ hf.elim (fun h ↦ Or.inl (h ▸ hfp))
              (fun h ↦ Or.inr ⟨f, h, hfp⟩),
              fun h ↦ h.elim (fun h ↦ ⟨e₁, Or.inl rfl, h⟩)
                (fun ⟨f, hf, hfp⟩ ↦ ⟨f, Or.inr hf, hfp⟩)⟩
          rw [hstep T₁ rfl, hstep T₂ hin_eq.symm]
          exact ih (e₁.1.1 + e₁.1.2) (by omega) e₁.1 rfl
        · simp [mem_treeSubtree_iff, hq_om]
      · simp [mem_treeSubtree_iff, hp_om]


end Papers.arxiv_2609_29891
