module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lior Pachter, "Optimal pebbling of the hypercube", arXiv:2606.01685 (v2),
https://arxiv.org/abs/2606.01685v2. Original paper copyright (c) 2026 Lior Pachter, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import PaperLib.Combinatorics.GraphPebbling.BoxProduct
public import PaperLib.Combinatorics.GraphPebbling.Defs
public import PaperLib.Combinatorics.GraphPebbling.WeightBound
public import PaperLib.InformationTheory.Coding.SpherePacking
public import Papers.arxiv_2606_01685.RecursionBounds

/-!
# Weight-Function and Single-Stack Covering Lower Bounds on the Hypercube

This module formalizes the exponential weight-function lower bound and the single-stack covering
lower bound for graph pebbling on the $n$-dimensional binary hypercube
`SimpleGraph.hypercubeGraph n` ($Q_n$):

1. **Weight monotonicity and exponential lower bound**: building on `SimpleGraph.pebblingWeight`
   (`SimpleGraph.pebblingWeight_hypercubeGraph`, `SimpleGraph.PebblingStep.pebblingWeight_le`,
   `SimpleGraph.IsPebblingSolvable.one_le_pebblingWeight`, and
   `SimpleGraph.four_thirds_pow_le_optimalPebblingNumber_hypercubeGraph`), we package the hypercube
   weight monotonicity and solvability inequality
   `SimpleGraph.pebblingWeight_hypercubeGraph_monotone_and_one_le`, the solvable-distribution bound
   $|D| \ge (4/3)^n$, the relational bound for `SimpleGraph.IsOptimalPebblingNumber`, and the
   asymptotic lower bound $(4/3)^n = O(o(Q_n))$.
2. **Single-stack solvability and covering codes**: `SimpleGraph.IsSingleStackSolvable` requires
   every target vertex to be pebbling-reachable from an isolated stack
   `pebblingSingleStack u (D u)`, with occupied center set `SimpleGraph.pebblingStackCenters`. On
   $Q_n$, single-stack solvability is equivalent to dyadic Hamming-distance coverage
   $2^{d_{\mathrm{H}}(u, t)} \le D(u)$ and to closed Hamming-ball coverage at logarithmic radii
   $\lfloor \log_2 D(u) \rfloor$, implying
   $\rho(\mathrm{centers}(D)) \le \lfloor \log_2 (\max_u D(u)) \rfloor$.
3. **Single-stack $\Omega(\sqrt{n}(4/3)^n)$ lower bound and separation witnesses**: combining
   Hamming-ball union counting over occupied stack centers with the Stirling estimate from
   `Papers.arxiv_2606_01685.RecursionBounds` proves
   $\frac{1}{4}\sqrt{n}(4/3)^n \le \mathrm{singleStackCoveringBound}(n) \le |D|$ for every
   single-stack solvable distribution $D$ on $Q_n$ (even with heterogeneous stack sizes), together
   with a sharp $4$-pebble radius-$1$ single-stack witness on $Q_3$ and an optimal $3$-pebble
   cooperative separation witness on $Q_2$.

## Main declarations
- `SimpleGraph.pebblingWeight_hypercubeGraph_monotone_and_one_le`,
  `SimpleGraph.four_thirds_pow_le_pebblingSize_of_isPebblingSolvable_hypercubeGraph`,
  `SimpleGraph.four_thirds_pow_le_of_isOptimalPebblingNumber_hypercubeGraph`,
  `SimpleGraph.four_thirds_pow_isBigO_optimalPebblingNumber_hypercubeGraph`.
- `SimpleGraph.IsSingleStackSolvable`, `SimpleGraph.IsSingleStackSolvable.isPebblingSolvable`,
  `SimpleGraph.isSingleStackSolvable_hypercubeGraph_iff`, `SimpleGraph.pebblingStackCenters`.
- `SimpleGraph.IsSingleStackSolvable.pebblingStackCenters_nonempty`,
  `SimpleGraph.IsSingleStackSolvable.exists_mem_hammingBall_log`,
  `SimpleGraph.isSingleStackSolvable_hypercubeGraph_iff_hammingBall_log`,
  `SimpleGraph.IsSingleStackSolvable.coveringRadius_le_of_forall_le_two_pow`,
  `SimpleGraph.IsSingleStackSolvable.coveringRadius_pebblingStackCenters_le`,
  `SimpleGraph.two_pow_mul_div_hammingBallVolume_le_pebblingSize_of_coveringRadius_le`.
- `SimpleGraph.hammingBallVolume_two_eq`,
  `SimpleGraph.singleStackCoveringBound_le_pebblingSize_of_isSingleStackSolvable`,
  `SimpleGraph.quarter_mul_sqrt_mul_four_thirds_pow_le_pebblingSize_of_isSingleStackSolvable`,
  `SimpleGraph.sqrt_mul_four_thirds_pow_isBigO_pebblingSize_of_forall_isSingleStackSolvable`.
- `SimpleGraph.singleStackCoveringBound_three`,
  `SimpleGraph.isSingleStackSolvable_hypercubeGraph_three_witness`,
  `SimpleGraph.not_isSingleStackSolvable_hypercubeGraph_two_witness`.

## Source correspondence
- `main.tex` (`arXiv:2606.01685v2`):
  - `\label{lem:weight}`: `SimpleGraph.pebblingWeight`, `SimpleGraph.pebblingWeight_hypercubeGraph`,
    `SimpleGraph.PebblingStep.pebblingWeight_le`,
    `SimpleGraph.IsPebblingSolvable.one_le_pebblingWeight`,
    `SimpleGraph.pebblingWeight_hypercubeGraph_monotone_and_one_le`.
  - `\label{prop:lower}`: `SimpleGraph.sum_two_zpow_neg_hammingDist`,
    `SimpleGraph.four_thirds_pow_le_optimalPebblingNumber_hypercubeGraph`,
    `SimpleGraph.four_thirds_pow_le_pebblingSize_of_isPebblingSolvable_hypercubeGraph`,
    `SimpleGraph.four_thirds_pow_le_of_isOptimalPebblingNumber_hypercubeGraph`,
    `SimpleGraph.four_thirds_pow_isBigO_optimalPebblingNumber_hypercubeGraph`.
  - `\label{prop:covering}`: `SimpleGraph.IsSingleStackSolvable`,
    `SimpleGraph.isSingleStackSolvable_def`, `SimpleGraph.isSingleStackSolvable_iff`,
    `SimpleGraph.IsSingleStackSolvable.isPebblingSolvable`,
    `SimpleGraph.isSingleStackSolvable_hypercubeGraph_iff`, `SimpleGraph.pebblingStackCenters`,
    `SimpleGraph.pebblingStackCenters_def`, `SimpleGraph.mem_pebblingStackCenters`,
    `SimpleGraph.IsSingleStackSolvable.pebblingStackCenters_nonempty`,
    `SimpleGraph.IsSingleStackSolvable.exists_mem_hammingBall_log`,
    `SimpleGraph.isSingleStackSolvable_hypercubeGraph_iff_hammingBall_log`,
    `SimpleGraph.IsSingleStackSolvable.coveringRadius_le_of_forall_le_two_pow`,
    `SimpleGraph.IsSingleStackSolvable.coveringRadius_pebblingStackCenters_le`,
    `SimpleGraph.two_pow_mul_div_hammingBallVolume_le_pebblingSize_of_coveringRadius_le`,
    `SimpleGraph.hammingBallVolume_two_eq`,
    `SimpleGraph.singleStackCoveringBound_le_pebblingSize_of_isSingleStackSolvable`,
    `SimpleGraph.quarter_mul_sqrt_mul_four_thirds_pow_le_pebblingSize_of_isSingleStackSolvable`,
    `SimpleGraph.sqrt_mul_four_thirds_pow_isBigO_pebblingSize_of_forall_isSingleStackSolvable`,
    `SimpleGraph.singleStackCoveringBound_three`,
    `SimpleGraph.isSingleStackSolvable_hypercubeGraph_three_witness`,
    `SimpleGraph.not_isSingleStackSolvable_hypercubeGraph_two_witness`.

## Formalization Notes
None.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Weight Monotonicity and Hypercube Exponential Lower Bound -/
section WeightLowerBound

/-- On the $n$-dimensional hypercube `hypercubeGraph n`, the Hurlbert--Chung weight
`(hypercubeGraph n).pebblingWeight · v` is non-increasing along every legal pebbling step, and is
at least `1` whenever `D` is pebbling-solvable. -/
theorem pebblingWeight_hypercubeGraph_monotone_and_one_le (n : ℕ)
    (D : (Fin n → Bool) → ℕ) (v : Fin n → Bool) :
    (∀ ⦃D' : (Fin n → Bool) → ℕ⦄,
      (hypercubeGraph n).PebblingStep D D' →
      (hypercubeGraph n).pebblingWeight D' v ≤ (hypercubeGraph n).pebblingWeight D v) ∧
    ((hypercubeGraph n).IsPebblingSolvable D →
      1 ≤ (hypercubeGraph n).pebblingWeight D v) :=
  ⟨fun _ hstep ↦ hstep.pebblingWeight_le v, fun hsolv ↦ hsolv.one_le_pebblingWeight v⟩

/-- Every pebbling-solvable distribution `D` on `hypercubeGraph n` has total pebble size at least
`(4 / 3) ^ n`. -/
theorem four_thirds_pow_le_pebblingSize_of_isPebblingSolvable_hypercubeGraph {n : ℕ}
    {D : (Fin n → Bool) → ℕ} (hD : (hypercubeGraph n).IsPebblingSolvable D) :
    ((4 : ℝ) / 3) ^ n ≤ (pebblingSize D : ℝ) := by
  simpa using mul_four_thirds_pow_le_pebblingSize_of_isDemandSolvable_hypercubeGraph
    (isPebblingSolvable_iff.mp hD)

/-- Relational form of the exponential hypercube lower bound: any `k : ℕ` satisfying
`(hypercubeGraph n).IsOptimalPebblingNumber k` obeys `(4 / 3) ^ n ≤ (k : ℝ)`. -/
theorem four_thirds_pow_le_of_isOptimalPebblingNumber_hypercubeGraph {n k : ℕ}
    (hk : (hypercubeGraph n).IsOptimalPebblingNumber k) :
    ((4 : ℝ) / 3) ^ n ≤ (k : ℝ) := by
  rw [isOptimalPebblingNumber_iff.mp hk]
  exact four_thirds_pow_le_optimalPebblingNumber_hypercubeGraph n

/-- Asymptotic exponential lower bound on the optimal pebbling number of the hypercube:
`(4 / 3) ^ n = O(o(Q_n))` as `n → ∞`. -/
theorem four_thirds_pow_isBigO_optimalPebblingNumber_hypercubeGraph :
    (fun n : ℕ ↦ ((4 : ℝ) / 3) ^ n) =O[Filter.atTop]
      (fun n : ℕ ↦ ((hypercubeGraph n).optimalPebblingNumber : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact four_thirds_pow_le_optimalPebblingNumber_hypercubeGraph n

end WeightLowerBound

/-! ### 2. Single-Stack Solvability, Stack Centers, and Covering Radius -/
section SingleStackSolvable

/-- A pebbling distribution `D : V → ℕ` on `G : SimpleGraph V` is single-stack solvable if every
target vertex `t : V` is unit-demand reachable from a single isolated stack
`pebblingSingleStack u (D u)` without cooperation from other vertices. -/
def IsSingleStackSolvable {V : Type*} (G : SimpleGraph V) (D : V → ℕ) : Prop :=
  ∀ t : V, ∃ u : V, G.PebblingReachable (pebblingSingleStack u (D u)) t

/-- Definitional expansion of `SimpleGraph.IsSingleStackSolvable`. -/
theorem isSingleStackSolvable_def {V : Type*} (G : SimpleGraph V) (D : V → ℕ) :
    G.IsSingleStackSolvable D =
      (∀ t : V, ∃ u : V, G.PebblingReachable (pebblingSingleStack u (D u)) t) := rfl

@[simp, grind =]
theorem isSingleStackSolvable_iff {V : Type*} {G : SimpleGraph V} {D : V → ℕ} :
    G.IsSingleStackSolvable D ↔
      ∀ t : V, ∃ u : V, G.PebblingReachable (pebblingSingleStack u (D u)) t := Iff.rfl

/-- Every single-stack solvable distribution on `G` is pebbling-solvable on `G`. -/
theorem IsSingleStackSolvable.isPebblingSolvable {V : Type*} {G : SimpleGraph V} {D : V → ℕ}
    (h : G.IsSingleStackSolvable D) : G.IsPebblingSolvable D :=
  isPebblingSolvable_iff_forall.mpr fun t ↦
    let ⟨u, hu⟩ := h t
    hu.mono_dist ((pebblingSingleStack_le_iff (u := u)).mpr le_rfl)

/-- Pointwise upward monotonicity of `SimpleGraph.IsSingleStackSolvable` in the distribution. -/
theorem IsSingleStackSolvable.mono_dist {V : Type*} {G : SimpleGraph V} {D₁ D₂ : V → ℕ}
    (h : G.IsSingleStackSolvable D₁) (hle : D₁ ≤ D₂) : G.IsSingleStackSolvable D₂ := fun t ↦
  let ⟨u, hu⟩ := h t
  ⟨u, hu.mono_dist (pebblingSingleStack_le_iff.mpr ((hle u).trans
    (by rw [pebblingSingleStack_self])))⟩

/-- Supergraph monotonicity of `SimpleGraph.IsSingleStackSolvable`. -/
theorem IsSingleStackSolvable.mono_graph {V : Type*} {G G' : SimpleGraph V} (hle : G ≤ G')
    {D : V → ℕ} (h : G.IsSingleStackSolvable D) : G'.IsSingleStackSolvable D := fun t ↦
  let ⟨u, hu⟩ := h t
  ⟨u, hu.mono_graph hle⟩

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsSingleStackSolvable`. -/
theorem Iso.isSingleStackSolvable_iff {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') {D : V → ℕ} :
    G'.IsSingleStackSolvable (D ∘ e.symm) ↔ G.IsSingleStackSolvable D := by
  have hstack : ∀ u : V,
      pebblingSingleStack (e u) ((D ∘ e.symm) (e u)) = pebblingSingleStack u (D u) ∘ e.symm := by
    intro u; ext w; classical
    obtain hwu | hwu := eq_or_ne (e.symm w) u
    · have hw : w = e u := by rw [← hwu, e.apply_symm_apply]
      simp [hw]
    · have hw : w ≠ e u := fun h ↦ hwu (by rw [h, e.symm_apply_apply])
      simp [pebblingSingleStack_of_ne _ hw, pebblingSingleStack_of_ne _ hwu]
  refine ⟨fun h t ↦ ?_, fun h w ↦ ?_⟩
  · obtain ⟨w, hw⟩ := h (e t)
    have hEq : e (e.symm w) = w := e.apply_symm_apply w
    rw [← hEq, hstack] at hw
    exact ⟨e.symm w, e.pebblingReachable_iff.mp hw⟩
  · obtain ⟨u, hu⟩ := h (e.symm w)
    exact ⟨e u, by rw [hstack]; simpa [e.apply_symm_apply] using e.pebblingReachable_iff.mpr hu⟩

/-- Exact characterization of `IsSingleStackSolvable` on `hypercubeGraph n`: every target vertex
`t` lies within dyadic Hamming reach `2 ^ hammingDist u t ≤ D u` of some vertex `u`. -/
theorem isSingleStackSolvable_hypercubeGraph_iff {n : ℕ} {D : (Fin n → Bool) → ℕ} :
    (hypercubeGraph n).IsSingleStackSolvable D ↔
      ∀ t : Fin n → Bool, ∃ u : Fin n → Bool, 2 ^ hammingDist u t ≤ D u := by
  rw [isSingleStackSolvable_iff]
  refine forall_congr' fun t ↦ exists_congr fun u ↦ ?_
  rw [pebblingReachable_pebblingSingleStack_iff, dist_hypercubeGraph,
    and_iff_right (connected_hypercubeGraph n u t)]

/-- Set of occupied stack centers `{u : V | 0 < D u}` of a pebbling distribution `D : V → ℕ`. -/
def pebblingStackCenters {V : Type*} (D : V → ℕ) : Set V := {u : V | 0 < D u}

/-- Definitional expansion of `SimpleGraph.pebblingStackCenters`. -/
theorem pebblingStackCenters_def {V : Type*} (D : V → ℕ) :
    pebblingStackCenters D = {u : V | 0 < D u} := rfl

@[simp, grind =]
theorem mem_pebblingStackCenters {V : Type*} {D : V → ℕ} {u : V} :
    u ∈ pebblingStackCenters D ↔ 0 < D u := Iff.rfl

@[simp]
theorem pebblingStackCenters_zero (V : Type*) : pebblingStackCenters (0 : V → ℕ) = ∅ := by
  ext u; simp

/-- Every single-stack solvable distribution on `hypercubeGraph n` has at least one occupied stack
center. -/
theorem IsSingleStackSolvable.pebblingStackCenters_nonempty {n : ℕ}
    {D : (Fin n → Bool) → ℕ} (hD : (hypercubeGraph n).IsSingleStackSolvable D) :
    (pebblingStackCenters D).Nonempty := by
  obtain ⟨u, hu⟩ := isSingleStackSolvable_hypercubeGraph_iff.mp hD (fun _ ↦ false)
  exact ⟨u, mem_pebblingStackCenters.mpr ((pow_pos (by norm_num) _).trans_le hu)⟩

/-- Under single-stack solvability on `hypercubeGraph n`, every target `t : Fin n → Bool` lies in
the closed Hamming ball of radius `Nat.log 2 (D u)` around some occupied center
`u ∈ pebblingStackCenters D`. -/
theorem IsSingleStackSolvable.exists_mem_hammingBall_log {n : ℕ}
    {D : (Fin n → Bool) → ℕ} (hD : (hypercubeGraph n).IsSingleStackSolvable D) :
    ∀ t : Fin n → Bool,
      ∃ u ∈ pebblingStackCenters D, t ∈ TauCeti.hammingBall u (Nat.log 2 (D u)) := fun t ↦ by
  obtain ⟨u, hu⟩ := isSingleStackSolvable_hypercubeGraph_iff.mp hD t
  refine ⟨u, mem_pebblingStackCenters.mpr ((pow_pos (by norm_num) _).trans_le hu), ?_⟩
  rw [TauCeti.mem_hammingBall]
  exact Nat.le_log_of_pow_le (by norm_num) hu

/-- Equivalence between single-stack solvability on `hypercubeGraph n` and covering `Fin n → Bool`
by closed Hamming balls of radii `Nat.log 2 (D u)` around occupied centers
`u ∈ pebblingStackCenters D`. -/
theorem isSingleStackSolvable_hypercubeGraph_iff_hammingBall_log {n : ℕ}
    {D : (Fin n → Bool) → ℕ} :
    (hypercubeGraph n).IsSingleStackSolvable D ↔
      ∀ t : Fin n → Bool,
        ∃ u ∈ pebblingStackCenters D, t ∈ TauCeti.hammingBall u (Nat.log 2 (D u)) := by
  refine ⟨IsSingleStackSolvable.exists_mem_hammingBall_log, fun h ↦ ?_⟩
  rw [isSingleStackSolvable_hypercubeGraph_iff]
  intro t
  obtain ⟨u, hu, ht⟩ := h t
  rw [mem_pebblingStackCenters] at hu
  rw [TauCeti.mem_hammingBall] at ht
  exact ⟨u, (Nat.pow_le_pow_right (by norm_num) ht).trans (Nat.pow_log_le_self 2 hu.ne')⟩

/-- If `D` is single-stack solvable on `hypercubeGraph n` and every occupied stack has size at most
`2 ^ r`, then `pebblingStackCenters D` has covering radius at most `r`. -/
theorem IsSingleStackSolvable.coveringRadius_le_of_forall_le_two_pow {n r : ℕ}
    {D : (Fin n → Bool) → ℕ} (hD : (hypercubeGraph n).IsSingleStackSolvable D)
    (hr : ∀ u ∈ pebblingStackCenters D, D u ≤ 2 ^ r) :
    TauCeti.coveringRadius (pebblingStackCenters D) ≤ r := by
  rw [TauCeti.coveringRadius_le_iff hD.pebblingStackCenters_nonempty]
  intro t
  obtain ⟨u, hu⟩ := isSingleStackSolvable_hypercubeGraph_iff.mp hD t
  have hu_mem : u ∈ pebblingStackCenters D :=
    mem_pebblingStackCenters.mpr ((pow_pos (by norm_num) _).trans_le hu)
  have hpow : 2 ^ hammingDist u t ≤ 2 ^ r := hu.trans (hr u hu_mem)
  exact ⟨u, hu_mem, TauCeti.mem_hammingBall.mpr ((Nat.pow_le_pow_iff_right (by norm_num)).mp hpow)⟩

/-- For any single-stack solvable distribution `D` on `hypercubeGraph n`, the covering radius of
`pebblingStackCenters D` is at most `Nat.log 2 (Finset.univ.sup D)`. -/
theorem IsSingleStackSolvable.coveringRadius_pebblingStackCenters_le {n : ℕ}
    {D : (Fin n → Bool) → ℕ} (hD : (hypercubeGraph n).IsSingleStackSolvable D) :
    TauCeti.coveringRadius (pebblingStackCenters D) ≤ Nat.log 2 (Finset.univ.sup D) := by
  rw [TauCeti.coveringRadius_le_iff hD.pebblingStackCenters_nonempty]
  intro t
  obtain ⟨u, hu, ht⟩ := hD.exists_mem_hammingBall_log t
  rw [TauCeti.mem_hammingBall] at ht
  have hsup : D u ≤ Finset.univ.sup D := Finset.le_sup (f := D) (Finset.mem_univ u)
  exact ⟨u, hu, TauCeti.mem_hammingBall.mpr (ht.trans (Nat.log_mono_right hsup))⟩

end SingleStackSolvable

/-! ### 3. Combinatorial and Asymptotic Single-Stack Covering Lower Bounds -/
section CoveringLowerBound

/-- Binary closed Hamming-ball volume formula:
`TauCeti.hammingBallVolume 2 n r = ∑ i ∈ Finset.range (r + 1), n.choose i`. -/
theorem hammingBallVolume_two_eq (n r : ℕ) :
    TauCeti.hammingBallVolume 2 n r = ∑ i ∈ Finset.range (r + 1), n.choose i := by
  simp [TauCeti.hammingBallVolume_def]

/-- Uniform-radius covering cost lower bound: if `pebblingStackCenters D` is nonempty with covering
radius at most `r` and every occupied stack has size at least `2 ^ r`, then
`2 ^ r * 2 ^ n / TauCeti.hammingBallVolume 2 n r ≤ pebblingSize D`. -/
theorem two_pow_mul_div_hammingBallVolume_le_pebblingSize_of_coveringRadius_le {n r : ℕ}
    {D : (Fin n → Bool) → ℕ} (hne : (pebblingStackCenters D).Nonempty)
    (hcov : TauCeti.coveringRadius (pebblingStackCenters D) ≤ r)
    (hcost : ∀ u ∈ pebblingStackCenters D, 2 ^ r ≤ D u) :
    (2 : ℝ) ^ r * (2 : ℝ) ^ n / (TauCeti.hammingBallVolume 2 n r : ℝ) ≤
      (pebblingSize D : ℝ) := by
  classical
  have hball_nat := TauCeti.pow_le_natCard_mul_hammingBallVolume_of_coveringRadius_le hne hcov
  simp only [Fintype.card_bool, Fintype.card_fin] at hball_nat
  have hcard_mul : Nat.card (pebblingStackCenters D) * 2 ^ r ≤ pebblingSize D := by
    have hsum := Finset.card_nsmul_le_sum (pebblingStackCenters D).toFinset D (2 ^ r)
      fun u hu ↦ hcost u (Set.mem_toFinset.mp hu)
    simpa [Set.toFinset_card, Nat.card_eq_fintype_card, smul_eq_mul] using
      hsum.trans ((Finset.sum_le_univ_sum_of_nonneg fun x ↦ Nat.zero_le (D x)).trans_eq
        (pebblingSize_def D).symm)
  have hmul_nat : 2 ^ r * 2 ^ n ≤ pebblingSize D * TauCeti.hammingBallVolume 2 n r := by
    calc 2 ^ r * 2 ^ n
        ≤ 2 ^ r * (Nat.card (pebblingStackCenters D) * TauCeti.hammingBallVolume 2 n r) :=
          Nat.mul_le_mul_left _ hball_nat
      _ = (Nat.card (pebblingStackCenters D) * 2 ^ r) * TauCeti.hammingBallVolume 2 n r := by ring
      _ ≤ pebblingSize D * TauCeti.hammingBallVolume 2 n r :=
          Nat.mul_le_mul_right _ hcard_mul
  rw [div_le_iff₀ (Nat.cast_pos.mpr (TauCeti.hammingBallVolume_pos 2 n r))]
  exact_mod_cast hmul_nat

/-- Every single-stack solvable distribution `D` on `hypercubeGraph n` (allowing arbitrary
heterogeneous stack sizes) has total pebble size at least `singleStackCoveringBound n`. -/
theorem singleStackCoveringBound_le_pebblingSize_of_isSingleStackSolvable {n : ℕ}
    {D : (Fin n → Bool) → ℕ} (hD : (hypercubeGraph n).IsSingleStackSolvable D) :
    singleStackCoveringBound n ≤ (pebblingSize D : ℝ) := by
  classical
  let S : Finset (Fin n → Bool) := Finset.univ.filter fun u ↦ 0 < D u
  have huniv : (Finset.univ : Finset (Fin n → Bool)) ⊆
      S.biUnion fun u ↦ TauCeti.hammingBall u (Nat.log 2 (D u)) := fun t _ ↦ by
    obtain ⟨u, hu, ht⟩ := hD.exists_mem_hammingBall_log t
    exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩, ht⟩
  have hcov_real :
      (2 : ℝ) ^ n ≤ ∑ u ∈ S, (TauCeti.hammingBallVolume 2 n (Nat.log 2 (D u)) : ℝ) := by
    exact_mod_cast calc
      2 ^ n = (Finset.univ : Finset (Fin n → Bool)).card := by simp [Fintype.card_pi]
      _ ≤ (S.biUnion fun u ↦ TauCeti.hammingBall u (Nat.log 2 (D u))).card :=
          Finset.card_le_card huniv
      _ ≤ ∑ u ∈ S, (TauCeti.hammingBall u (Nat.log 2 (D u))).card := Finset.card_biUnion_le
      _ = ∑ u ∈ S, TauCeti.hammingBallVolume 2 n (Nat.log 2 (D u)) := by simp
  have hcenter_bound : ∀ u ∈ S,
      singleStackCoveringBound n * (TauCeti.hammingBallVolume 2 n (Nat.log 2 (D u)) : ℝ) ≤
        (2 : ℝ) ^ n * (D u : ℝ) := fun u hu ↦ by
    have hu_pos : 0 < D u := (Finset.mem_filter.mp hu).2
    have hvol_pos : (0 : ℝ) < (TauCeti.hammingBallVolume 2 n (Nat.log 2 (D u)) : ℝ) :=
      Nat.cast_pos.mpr (TauCeti.hammingBallVolume_pos 2 n _)
    have hvol_eq : (TauCeti.hammingBallVolume 2 n (Nat.log 2 (D u)) : ℝ) =
        ∑ i ∈ Finset.range (Nat.log 2 (D u) + 1), (n.choose i : ℝ) := by
      rw [hammingBallVolume_two_eq, Nat.cast_sum]
    have hratio := singleStackCoveringBound_le n (Nat.log 2 (D u))
    rw [← hvol_eq, le_div_iff₀ hvol_pos] at hratio
    have hpow_le : (2 : ℝ) ^ Nat.log 2 (D u) ≤ (D u : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 hu_pos.ne'
    calc singleStackCoveringBound n * (TauCeti.hammingBallVolume 2 n (Nat.log 2 (D u)) : ℝ)
        ≤ (2 : ℝ) ^ Nat.log 2 (D u) * (2 : ℝ) ^ n := hratio
      _ = (2 : ℝ) ^ n * (2 : ℝ) ^ Nat.log 2 (D u) := mul_comm _ _
      _ ≤ (2 : ℝ) ^ n * (D u : ℝ) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
  have hsum_D : ∑ u ∈ S, (D u : ℝ) = (pebblingSize D : ℝ) := by
    rw [pebblingSize_def, Nat.cast_sum]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun u _ hu ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hu
    simp [hu]
  have hmul : singleStackCoveringBound n * (2 : ℝ) ^ n ≤ (pebblingSize D : ℝ) * (2 : ℝ) ^ n := by
    calc singleStackCoveringBound n * (2 : ℝ) ^ n
        ≤ singleStackCoveringBound n *
            ∑ u ∈ S, (TauCeti.hammingBallVolume 2 n (Nat.log 2 (D u)) : ℝ) :=
          mul_le_mul_of_nonneg_left hcov_real (singleStackCoveringBound_nonneg n)
      _ = ∑ u ∈ S,
            singleStackCoveringBound n * (TauCeti.hammingBallVolume 2 n (Nat.log 2 (D u)) : ℝ) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ u ∈ S, (2 : ℝ) ^ n * (D u : ℝ) := Finset.sum_le_sum hcenter_bound
      _ = (2 : ℝ) ^ n * ∑ u ∈ S, (D u : ℝ) := (Finset.mul_sum _ _ _).symm
      _ = (pebblingSize D : ℝ) * (2 : ℝ) ^ n := by rw [hsum_D, mul_comm]
  exact le_of_mul_le_mul_right hmul (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)

/-- Explicit non-asymptotic single-stack lower bound on `hypercubeGraph n`: every single-stack
solvable distribution `D` satisfies `(1 / 4) * √n * (4 / 3) ^ n ≤ pebblingSize D`. -/
theorem quarter_mul_sqrt_mul_four_thirds_pow_le_pebblingSize_of_isSingleStackSolvable {n : ℕ}
    {D : (Fin n → Bool) → ℕ} (hD : (hypercubeGraph n).IsSingleStackSolvable D) :
    (1 / 4 : ℝ) * Real.sqrt n * ((4 : ℝ) / 3) ^ n ≤ (pebblingSize D : ℝ) :=
  (quarter_mul_sqrt_mul_four_thirds_pow_le_singleStackCoveringBound n).trans
    (singleStackCoveringBound_le_pebblingSize_of_isSingleStackSolvable hD)

/-- Asymptotic single-stack covering lower bound: for any family of single-stack solvable
distributions `D n` on `hypercubeGraph n`, `√n * (4 / 3) ^ n = O(pebblingSize (D n))` as
`n → ∞`. -/
theorem sqrt_mul_four_thirds_pow_isBigO_pebblingSize_of_forall_isSingleStackSolvable
    {D : ∀ n : ℕ, (Fin n → Bool) → ℕ}
    (hD : ∀ n : ℕ, (hypercubeGraph n).IsSingleStackSolvable (D n)) :
    (fun n : ℕ ↦ Real.sqrt n * ((4 : ℝ) / 3) ^ n) =O[Filter.atTop]
      (fun n : ℕ ↦ (pebblingSize (D n) : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 4 (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  linarith [quarter_mul_sqrt_mul_four_thirds_pow_le_pebblingSize_of_isSingleStackSolvable (hD n)]

end CoveringLowerBound

/-! ### 4. Concrete Attainment and Cooperative Separation Witnesses -/
section Witnesses

/-- At dimension `3`, the single-stack covering minimum `singleStackCoveringBound 3` equals `4`
(attained at radius `r = 1`). -/
@[simp]
theorem singleStackCoveringBound_three : singleStackCoveringBound 3 = 4 := by
  refine le_antisymm ((singleStackCoveringBound_le 3 1).trans_eq ?_) ?_
  · norm_num [Finset.sum_range_succ, Nat.choose]
  · rw [singleStackCoveringBound_def, Finset.le_inf'_iff]
    intro r hr
    rw [Finset.mem_range] at hr
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl <;>
      norm_num [Finset.sum_range_succ, Nat.choose]

/-- Positive single-stack covering witness on $Q_3$: placing `2` pebbles at `(false, false, false)`
and `2` pebbles at `(true, true, true)` is single-stack solvable on `hypercubeGraph 3`, has total
size `4 = singleStackCoveringBound 3`, and has stack-center covering radius equal to `1`. -/
theorem isSingleStackSolvable_hypercubeGraph_three_witness :
    (hypercubeGraph 3).IsSingleStackSolvable
      (pebblingSingleStack (fun _ : Fin 3 ↦ false) 2 +
        pebblingSingleStack (fun _ : Fin 3 ↦ true) 2) ∧
    pebblingSize
      (pebblingSingleStack (fun _ : Fin 3 ↦ false) 2 +
        pebblingSingleStack (fun _ : Fin 3 ↦ true) 2) = 4 ∧
    TauCeti.coveringRadius (pebblingStackCenters
      (pebblingSingleStack (fun _ : Fin 3 ↦ false) 2 +
        pebblingSingleStack (fun _ : Fin 3 ↦ true) 2)) = 1 := by
  let x₀ : Fin 3 → Bool := fun _ ↦ false
  let x₁ : Fin 3 → Bool := fun _ ↦ true
  let D : (Fin 3 → Bool) → ℕ := pebblingSingleStack x₀ 2 + pebblingSingleStack x₁ 2
  have hx₀₁ : x₀ ≠ x₁ := fun h ↦ Bool.false_ne_true (congrFun h 0)
  have hDx₀ : D x₀ = 2 := by simp [D, pebblingSingleStack_of_ne 2 hx₀₁]
  have hDx₁ : D x₁ = 2 := by simp [D, pebblingSingleStack_of_ne 2 hx₀₁.symm]
  have hsolv : (hypercubeGraph 3).IsSingleStackSolvable D := by
    rw [isSingleStackSolvable_hypercubeGraph_iff]
    intro t
    have hnot : (fun i : Fin 3 ↦ !x₀ i) = x₁ := rfl
    have hsum := hammingDist_add_hammingDist_not x₀ t
    rw [hnot, Fintype.card_fin] at hsum
    rcases (show hammingDist x₀ t ≤ 1 ∨ hammingDist x₁ t ≤ 1 by omega) with h₀ | h₁
    · exact ⟨x₀, (Nat.pow_le_pow_right (by norm_num) h₀).trans (by simp [hDx₀])⟩
    · exact ⟨x₁, (Nat.pow_le_pow_right (by norm_num) h₁).trans (by simp [hDx₁])⟩
  have hcov_le : TauCeti.coveringRadius (pebblingStackCenters D) ≤ 1 := by
    refine hsolv.coveringRadius_le_of_forall_le_two_pow fun u hu ↦ ?_
    rw [mem_pebblingStackCenters] at hu
    obtain rfl | hu₀ := eq_or_ne u x₀
    · simp [hDx₀]
    · obtain rfl | hu₁ := eq_or_ne u x₁
      · simp [hDx₁]
      · simp [D, pebblingSingleStack_of_ne 2 hu₀, pebblingSingleStack_of_ne 2 hu₁] at hu
  have hcov_ge : 1 ≤ TauCeti.coveringRadius (pebblingStackCenters D) := by
    let y : Fin 3 → Bool := Function.update x₀ 0 true
    have hy₀ : y ≠ x₀ := fun h ↦ Bool.false_ne_true.symm (by simpa [y, x₀] using congrFun h 0)
    have hy₁ : y ≠ x₁ := fun h ↦ Bool.false_ne_true (by simpa [y, x₀, x₁] using congrFun h 1)
    have hy_notMem : y ∉ pebblingStackCenters D := by
      simp [D, pebblingSingleStack_of_ne 2 hy₀, pebblingSingleStack_of_ne 2 hy₁]
    obtain ⟨c, hc, hdist⟩ :=
      TauCeti.exists_mem_hammingDist_eq_hammingDistInf y hsolv.pebblingStackCenters_nonempty
    have hpos : 1 ≤ hammingDist y c :=
      Nat.succ_le_of_lt (hammingDist_pos.mpr fun h ↦ hy_notMem (h ▸ hc))
    exact (hpos.trans_eq hdist).trans
      (TauCeti.hammingDistInf_le_coveringRadius hsolv.pebblingStackCenters_nonempty y)
  exact ⟨hsolv, by simp, le_antisymm hcov_le hcov_ge⟩

/-- Cooperative separation witness on $Q_2$: the distribution placing `2` pebbles at
`(false, false)` and `1` pebble at `(false, true)` is pebbling-solvable of optimal size
`3 = (hypercubeGraph 2).optimalPebblingNumber`, yet is not single-stack solvable on
`hypercubeGraph 2`. -/
theorem not_isSingleStackSolvable_hypercubeGraph_two_witness :
    (hypercubeGraph 2).IsPebblingSolvable
      (pebblingSingleStack (fun _ : Fin 2 ↦ false) 2 +
        pebblingSingleStack (Function.update (fun _ : Fin 2 ↦ false) 1 true) 1) ∧
    pebblingSize
      (pebblingSingleStack (fun _ : Fin 2 ↦ false) 2 +
        pebblingSingleStack (Function.update (fun _ : Fin 2 ↦ false) 1 true) 1) = 3 ∧
    ¬ (hypercubeGraph 2).IsSingleStackSolvable
      (pebblingSingleStack (fun _ : Fin 2 ↦ false) 2 +
        pebblingSingleStack (Function.update (fun _ : Fin 2 ↦ false) 1 true) 1) := by
  let x00 : Fin 2 → Bool := fun _ ↦ false
  let x01 : Fin 2 → Bool := Function.update x00 1 true
  let x11 : Fin 2 → Bool := fun _ ↦ true
  let D : (Fin 2 → Bool) → ℕ := pebblingSingleStack x00 2 + pebblingSingleStack x01 1
  change (hypercubeGraph 2).IsPebblingSolvable D ∧ pebblingSize D = 3 ∧
    ¬ (hypercubeGraph 2).IsSingleStackSolvable D
  refine ⟨isPebblingSolvable_hypercubeGraph_two_witness, by simp [D], fun hsingle ↦ ?_⟩
  obtain ⟨u, hu⟩ := isSingleStackSolvable_hypercubeGraph_iff.mp hsingle x11
  obtain rfl | hu00 := eq_or_ne u x00
  · have hd : hammingDist x00 x11 = 2 := by decide
    have hne : x00 ≠ x01 := fun h ↦ Bool.false_ne_true (by simpa [x00, x01] using congrFun h 1)
    have hD : D x00 = 2 := by simp [D, pebblingSingleStack_of_ne 1 hne]
    rw [hd, hD] at hu; omega
  · obtain rfl | hu01 := eq_or_ne u x01
    · have hd : hammingDist x01 x11 = 1 := by decide
      have hne : x01 ≠ x00 := fun h ↦
        Bool.false_ne_true.symm (by simpa [x00, x01] using congrFun h 1)
      have hD : D x01 = 1 := by simp [D, pebblingSingleStack_of_ne 2 hne]
      rw [hd, hD] at hu; omega
    · have hD : D u = 0 := by
        simp [D, pebblingSingleStack_of_ne 2 hu00, pebblingSingleStack_of_ne 1 hu01]
      have hpos : 0 < 2 ^ hammingDist u x11 := pow_pos (by norm_num) _
      omega

end Witnesses

end SimpleGraph
