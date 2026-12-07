module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Ivanov, "Graphs with Long
   Pseudosimilarity Chains under Consecutive Vertex Deletions", arXiv:2609.00394 (v1),
   https://arxiv.org/abs/2609.00394v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2609_00394.MultiClock

import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Two-Clock Pseudosimilarity Chains, Square-Root Deficit, and Uniform Asymptotic Depth

Formalization of Section 5 (Theorem 5.1, Corollary 5.2, and Theorem 5.4) of Sergey Ivanov's paper
*Graphs with Long Pseudosimilarity Chains under Consecutive Vertex Deletions*
(`arXiv:2609.00394v1`), proved under standard Lean axioms:

1. **Two-clock construction and deletion chain (`twoClockAmbient`, `twoClockRotation`,
   `twoClockStage`)**: for coprime integers $p, q \ge 6$ (hence $p \ne q$) with $L = pq$, joining
   $X = \{x_0, \ldots, x_{L-1}\}$ to $a^{(p)}_{k \bmod p}$ in $Q_p$ and $a^{(q)}_{k \bmod q}$ in
   $Q_q$ produces an ambient graph $H_{p,q}$ carrying a simultaneous rotation of order $L$,
   connected asymmetric stages $G_i = H_{p,q} - \{x_0, \ldots, x_{i-1}\}$ ($1 \le i \le L - 1$)
   with no universal vertices, pseudosimilar pairs $(x_i, x_{L-1})$ ($1 \le i \le L - 2$),
   $|V(G_1)| = pq + 2p + 2q - 1$, and $\mathrm{psd}(G_1) \ge pq - 2$.
2. **Square-root deficit sequence (`sqrtSequenceGraph`, `sqrtSequenceOrder`)**: taking consecutive
   moduli $p = m$ and $q = m + 1$ ($m \ge 6$) yields connected asymmetric graphs on
   $n_m = m^2 + 5m + 1$ vertices with $\mathrm{psd}(G) \ge m^2 + m - 2 = n_m - 4m - 3$, so
   $n_m - \mathrm{psd}(G) = O(\sqrt{n_m})$.
3. **Uniform asymptotic depth (`uniform_asymptotic_depth`, `uniform_asymptotic_depth_explicit`,
   `uniform_asymptotic_depth_nat`, `maxPseudosimilarityDepth_div_tendsto_one`)**: join-padding
   `sqrtSequenceGraph m` with $K_t$ produces connected $n$-vertex graphs for all $n \ge 67$ with
   $\mathrm{psd}(G) \ge n - 7\sqrt{n}$, and combining with $\mathrm{PS}(n) \le n - 7$ yields
   $\lim_{n \to \infty} \mathrm{PS}(n) / n = 1$.

## Main declarations

- **Two-clock construction and rotation**: `twoClock_ne_of_coprime`, `TwoClockVertex`,
  `twoClockAmbient`, `instDecidableRelTwoClockAmbientAdj`, `twoClockRotation`,
  `twoClockRotation_zero`, `twoClockRotation_mul`, `twoClockRotation_one_pow`,
  `twoClockRotation_injective`, `orderOf_twoClockRotation_one`, `twoClockDeleted`,
  `mem_twoClockDeleted_iff`, `instDecidablePredMemTwoClockDeleted`, `twoClockStage`,
  `twoClockProd_eq`, `twoClockAmbientIsoMultiClock`, `twoClockStageIsoMultiClock`,
  `instFintypeTwoClockStageNeighborSet`.
- **Two-clock chain theorems**: `twoClockStage_connected`, `twoClockStage_not_isUniversal`,
  `twoClockStage_isAsymmetric`, `twoClockStage_connected_and_isAsymmetric`,
  `twoClockStage_isPseudosimilar`, `twoClockStage_one_card`, `twoClockStage_activeChain`,
  `twoClockStage_activeChain_stageIso`, `twoClockStage_activeChain_firstStageIso`,
  `twoClockStage_activeChain_isActive`, `twoClockStage_activeChain_no_universal`,
  `twoClockStage_one_depth_ge`, `twoClockStage_chain_stage_connected_and_isAsymmetric`.
- **Square-root sequence**: `sqrtSequenceGraph`, `sqrtSequenceOrder`, `sqrtSequenceOrder_def`,
  `sqrtSequenceOrder_apply`, `sqrtSequenceOrder_strictMono`, `sqrtSequenceGraph_connected`,
  `sqrtSequenceGraph_isAsymmetric`, `sqrtSequenceGraph_connected_and_isAsymmetric`,
  `sqrtSequenceGraph_card_verts`, `sqrtSequenceGraph_depth_ge`,
  `sqrtSequenceGraph_depth_eq_card_sub`, `sqrtSequenceGraph_isBigO`, `sqrtSequenceOrder_isBigO`.
- **Uniform asymptotic depth**: `uniform_asymptotic_depth_explicit`, `uniform_asymptotic_depth`,
  `uniform_asymptotic_depth_nat`, `maxPseudosimilarityDepth_div_tendsto_one`.

## Source correspondence

- `Long_Pseudosimilarity_Chains_Ivanov_v2.tex`
  (`arXiv:2609.00394v1`):
  - Section 5, Theorem 5.1 (`\label{thm:two-clock}`, lines 235–267) and Appendix A.6
    (`\label{app:two-clock}`, lines 505–529): `twoClock_ne_of_coprime`, `TwoClockVertex`,
    `twoClockAmbient`, `twoClockRotation`, `orderOf_twoClockRotation_one`, `twoClockDeleted`,
    `twoClockStage`, `twoClockStage_connected`, `twoClockStage_not_isUniversal`,
    `twoClockStage_isAsymmetric`, `twoClockStage_connected_and_isAsymmetric`,
    `twoClockStage_isPseudosimilar`, `twoClockStage_one_card`, `twoClockStage_activeChain`,
    `twoClockStage_activeChain_isActive`, `twoClockStage_activeChain_no_universal`,
    `twoClockStage_one_depth_ge`, `twoClockStage_chain_stage_connected_and_isAsymmetric`.
  - Section 5, Corollary 5.2 (`\label{cor:sqrt-sequence}`, lines 273–288) and Appendix A.7
    (`\label{app:sqrt-sequence}`, lines 531–535): `sqrtSequenceGraph`, `sqrtSequenceOrder`,
    `sqrtSequenceOrder_strictMono`, `sqrtSequenceGraph_connected`,
    `sqrtSequenceGraph_isAsymmetric`, `sqrtSequenceGraph_connected_and_isAsymmetric`,
    `sqrtSequenceGraph_card_verts`, `sqrtSequenceGraph_depth_ge`,
    `sqrtSequenceGraph_depth_eq_card_sub`, `sqrtSequenceGraph_isBigO`, `sqrtSequenceOrder_isBigO`.
  - Section 5, Theorem 5.4 (`\label{thm:uniform}`, lines 304–315) and Appendix A.9
    (`\label{app:uniform}`, lines 543–560): `uniform_asymptotic_depth_explicit`,
    `uniform_asymptotic_depth`, `uniform_asymptotic_depth_nat`,
    `maxPseudosimilarityDepth_div_tendsto_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_00394

open scoped Function

/-! ### 1. Two-Clock Construction and Pseudosimilarity Chain -/

/-- Any two coprime integers `p, q` with `6 ≤ p` are automatically distinct (`p ≠ q`). -/
theorem twoClock_ne_of_coprime {p q : ℕ} (hp : 6 ≤ p) (hcop : Nat.Coprime p q) : p ≠ q := by
  rintro rfl; rw [Nat.coprime_self] at hcop; omega

/-- Vertex type `((ZMod p ⊕ ZMod p) ⊕ (ZMod q ⊕ ZMod q)) ⊕ ZMod (p * q)` of `H_{p,q}`. -/
abbrev TwoClockVertex (p q : ℕ) : Type :=
  ((ZMod p ⊕ ZMod p) ⊕ (ZMod q ⊕ ZMod q)) ⊕ ZMod (p * q)

/-- The two-clock ambient graph `H_{p,q}`, formed by taking disjoint copies of `clockGraph p` and
`clockGraph q` together with an independent set `X = {x_0, ..., x_{pq-1}}` where `x_k` joins
`a^{(p)}_{k mod p}` and `a^{(q)}_{k mod q}`. -/
def twoClockAmbient (p q : ℕ) : SimpleGraph (TwoClockVertex p q) where
  Adj
    | .inl (.inl u₁), .inl (.inl u₂) => (clockGraph p).Adj u₁ u₂
    | .inl (.inr v₁), .inl (.inr v₂) => (clockGraph q).Adj v₁ v₂
    | .inl (.inl _), .inl (.inr _) => False
    | .inl (.inr _), .inl (.inl _) => False
    | .inr _, .inr _ => False
    | .inr k, .inl (.inl u) => u = .inl (ZMod.cast k : ZMod p)
    | .inr k, .inl (.inr v) => v = .inl (ZMod.cast k : ZMod q)
    | .inl (.inl u), .inr k => u = .inl (ZMod.cast k : ZMod p)
    | .inl (.inr v), .inr k => v = .inl (ZMod.cast k : ZMod q)
  symm := ⟨by rintro ((u₁ | v₁) | k₁) ((u₂ | v₂) | k₂) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by
    rintro ((u | v) | k) h
    exacts [(clockGraph p).loopless.irrefl u h, (clockGraph q).loopless.irrefl v h, h]⟩

/-- Adjacency within the first clock `clockGraph p` in `twoClockAmbient p q`. -/
@[simp] theorem twoClockAmbient_adj_inl_inl (p q : ℕ) (u₁ u₂ : ZMod p ⊕ ZMod p) :
    (twoClockAmbient p q).Adj (.inl (.inl u₁)) (.inl (.inl u₂)) ↔ (clockGraph p).Adj u₁ u₂ :=
  Iff.rfl

/-- Vertices in `clockGraph p` and `clockGraph q` are non-adjacent in `twoClockAmbient p q`. -/
@[simp] theorem twoClockAmbient_adj_inl_inr_clock (p q : ℕ) (u : ZMod p ⊕ ZMod p)
    (v : ZMod q ⊕ ZMod q) : (twoClockAmbient p q).Adj (.inl (.inl u)) (.inl (.inr v)) ↔ False :=
  Iff.rfl

/-- Vertices in `clockGraph q` and `clockGraph p` are non-adjacent in `twoClockAmbient p q`. -/
@[simp] theorem twoClockAmbient_adj_inr_clock_inl (p q : ℕ) (v : ZMod q ⊕ ZMod q)
    (u : ZMod p ⊕ ZMod p) : (twoClockAmbient p q).Adj (.inl (.inr v)) (.inl (.inl u)) ↔ False :=
  Iff.rfl

/-- Adjacency within the second clock `clockGraph q` in `twoClockAmbient p q`. -/
@[simp] theorem twoClockAmbient_adj_inr_clock_inr_clock (p q : ℕ) (v₁ v₂ : ZMod q ⊕ ZMod q) :
    (twoClockAmbient p q).Adj (.inl (.inr v₁)) (.inl (.inr v₂)) ↔ (clockGraph q).Adj v₁ v₂ :=
  Iff.rfl

/-- Vertices in `X` are non-adjacent in `twoClockAmbient p q`. -/
@[simp] theorem twoClockAmbient_adj_inr_inr (p q : ℕ) (k₁ k₂ : ZMod (p * q)) :
    (twoClockAmbient p q).Adj (.inr k₁) (.inr k₂) ↔ False := Iff.rfl

/-- Adjacency between `x_k` and a vertex of `clockGraph p` in `twoClockAmbient p q`. -/
@[simp] theorem twoClockAmbient_adj_inr_inl_inl (p q : ℕ) (k : ZMod (p * q))
    (u : ZMod p ⊕ ZMod p) :
    (twoClockAmbient p q).Adj (.inr k) (.inl (.inl u)) ↔ u = .inl (ZMod.cast k : ZMod p) := Iff.rfl

/-- Adjacency between `x_k` and a vertex of `clockGraph q` in `twoClockAmbient p q`. -/
@[simp] theorem twoClockAmbient_adj_inr_inl_inr (p q : ℕ) (k : ZMod (p * q))
    (v : ZMod q ⊕ ZMod q) :
    (twoClockAmbient p q).Adj (.inr k) (.inl (.inr v)) ↔ v = .inl (ZMod.cast k : ZMod q) := Iff.rfl

/-- Adjacency between a vertex of `clockGraph p` and `x_k` in `twoClockAmbient p q`. -/
@[simp] theorem twoClockAmbient_adj_inl_inl_inr (p q : ℕ) (u : ZMod p ⊕ ZMod p)
    (k : ZMod (p * q)) :
    (twoClockAmbient p q).Adj (.inl (.inl u)) (.inr k) ↔ u = .inl (ZMod.cast k : ZMod p) := Iff.rfl

/-- Adjacency between a vertex of `clockGraph q` and `x_k` in `twoClockAmbient p q`. -/
@[simp] theorem twoClockAmbient_adj_inl_inr_inr (p q : ℕ) (v : ZMod q ⊕ ZMod q)
    (k : ZMod (p * q)) :
    (twoClockAmbient p q).Adj (.inl (.inr v)) (.inr k) ↔ v = .inl (ZMod.cast k : ZMod q) := Iff.rfl

/-- Decidable adjacency instance for `twoClockAmbient p q`. -/
instance instDecidableRelTwoClockAmbientAdj (p q : ℕ) : DecidableRel (twoClockAmbient p q).Adj
  | .inl (.inl u₁), .inl (.inl u₂) =>
      decidable_of_iff _ (twoClockAmbient_adj_inl_inl p q u₁ u₂).symm
  | .inl (.inr v₁), .inl (.inr v₂) =>
      decidable_of_iff _ (twoClockAmbient_adj_inr_clock_inr_clock p q v₁ v₂).symm
  | .inl (.inl u), .inl (.inr v) =>
      decidable_of_iff False (twoClockAmbient_adj_inl_inr_clock p q u v).symm
  | .inl (.inr v), .inl (.inl u) =>
      decidable_of_iff False (twoClockAmbient_adj_inr_clock_inl p q v u).symm
  | .inr k₁, .inr k₂ => decidable_of_iff False (twoClockAmbient_adj_inr_inr p q k₁ k₂).symm
  | .inr k, .inl (.inl u) => decidable_of_iff _ (twoClockAmbient_adj_inr_inl_inl p q k u).symm
  | .inr k, .inl (.inr v) => decidable_of_iff _ (twoClockAmbient_adj_inr_inl_inr p q k v).symm
  | .inl (.inl u), .inr k => decidable_of_iff _ (twoClockAmbient_adj_inl_inl_inr p q u k).symm
  | .inl (.inr v), .inr k => decidable_of_iff _ (twoClockAmbient_adj_inl_inr_inr p q v k).symm

/-- Simultaneous cyclic rotation of `twoClockAmbient p q` by `d : ZMod (p * q)`, rotating
`clockGraph p` by `d mod p`, `clockGraph q` by `d mod q`, and shifting `x_k ↦ x_{k + d}`. -/
def twoClockRotation (p q : ℕ) (d : ZMod (p * q)) :
    twoClockAmbient p q ≃g twoClockAmbient p q where
  toFun
    | .inl (.inl u) => .inl (.inl (clockRotation p (ZMod.cast d : ZMod p) u))
    | .inl (.inr v) => .inl (.inr (clockRotation q (ZMod.cast d : ZMod q) v))
    | .inr k => .inr (k + d)
  invFun
    | .inl (.inl u) => .inl (.inl ((clockRotation p (ZMod.cast d : ZMod p)).symm u))
    | .inl (.inr v) => .inl (.inr ((clockRotation q (ZMod.cast d : ZMod q)).symm v))
    | .inr k => .inr (k - d)
  left_inv := by rintro ((u | v) | k) <;> simp
  right_inv := by rintro ((u | v) | k) <;> simp
  map_rel_iff' := by
    rintro ((u₁ | v₁) | k₁) ((u₂ | v₂) | k₂)
    · exact (clockRotation p (ZMod.cast d : ZMod p)).map_rel_iff
    · exact Iff.rfl
    · rcases u₁ with s | s <;> simp [ZMod.cast_add (dvd_mul_right p q)]
    · exact Iff.rfl
    · exact (clockRotation q (ZMod.cast d : ZMod q)).map_rel_iff
    · rcases v₁ with s | s <;> simp [ZMod.cast_add (dvd_mul_left q p)]
    · rcases u₂ with s | s <;> simp [ZMod.cast_add (dvd_mul_right p q)]
    · rcases v₂ with s | s <;> simp [ZMod.cast_add (dvd_mul_left q p)]
    · exact Iff.rfl

/-- First-clock evaluation of `twoClockRotation p q d`. -/
@[simp] theorem twoClockRotation_apply_inl_inl (p q : ℕ) (d : ZMod (p * q))
    (u : ZMod p ⊕ ZMod p) : twoClockRotation p q d (.inl (.inl u)) =
      .inl (.inl (clockRotation p (ZMod.cast d : ZMod p) u)) := by rfl

/-- Second-clock evaluation of `twoClockRotation p q d`. -/
@[simp] theorem twoClockRotation_apply_inl_inr (p q : ℕ) (d : ZMod (p * q))
    (v : ZMod q ⊕ ZMod q) : twoClockRotation p q d (.inl (.inr v)) =
      .inl (.inr (clockRotation q (ZMod.cast d : ZMod q) v)) := by rfl

/-- Right-summand evaluation of `twoClockRotation p q d`. -/
@[simp] theorem twoClockRotation_apply_inr (p q : ℕ) (d k : ZMod (p * q)) :
    twoClockRotation p q d (.inr k) = .inr (k + d) := by rfl

/-- First-clock inverse evaluation of `twoClockRotation p q d`. -/
@[simp] theorem twoClockRotation_symm_apply_inl_inl (p q : ℕ) (d : ZMod (p * q))
    (u : ZMod p ⊕ ZMod p) : (twoClockRotation p q d).symm (.inl (.inl u)) =
      .inl (.inl ((clockRotation p (ZMod.cast d : ZMod p)).symm u)) := by rfl

/-- Second-clock inverse evaluation of `twoClockRotation p q d`. -/
@[simp] theorem twoClockRotation_symm_apply_inl_inr (p q : ℕ) (d : ZMod (p * q))
    (v : ZMod q ⊕ ZMod q) : (twoClockRotation p q d).symm (.inl (.inr v)) =
      .inl (.inr ((clockRotation q (ZMod.cast d : ZMod q)).symm v)) := by rfl

/-- Right-summand inverse evaluation of `twoClockRotation p q d`. -/
@[simp] theorem twoClockRotation_symm_apply_inr (p q : ℕ) (d k : ZMod (p * q)) :
    (twoClockRotation p q d).symm (.inr k) = .inr (k - d) := by rfl

/-- Rotating `twoClockAmbient p q` by `0` gives the identity automorphism. -/
theorem twoClockRotation_zero (p q : ℕ) : twoClockRotation p q 0 = SimpleGraph.Iso.refl := by
  refine RelIso.ext fun x ↦ ?_; rcases x with ((u | u) | (v | v)) | k <;> simp

/-- Group multiplication of simultaneous rotations adds their shift parameters. -/
theorem twoClockRotation_mul {p q : ℕ} (d₁ d₂ : ZMod (p * q)) :
    twoClockRotation p q d₁ * twoClockRotation p q d₂ = twoClockRotation p q (d₁ + d₂) := by
  refine RelIso.ext fun x ↦ ?_
  rcases x with ((u | u) | (v | v)) | k <;>
    simp only [RelIso.mul_apply, twoClockRotation_apply_inl_inl, twoClockRotation_apply_inl_inr,
      twoClockRotation_apply_inr, clockRotation_apply_inl, clockRotation_apply_inr,
      ZMod.cast_add (dvd_mul_right p q), ZMod.cast_add (dvd_mul_left q p),
      Sum.inl.injEq, Sum.inr.injEq] <;> ring

/-- The `k`-th power of the unit rotation `twoClockRotation p q 1` is `twoClockRotation p q k`. -/
theorem twoClockRotation_one_pow (p q k : ℕ) :
    (twoClockRotation p q 1) ^ k = twoClockRotation p q k := by
  induction k with
  | zero => rw [pow_zero, Nat.cast_zero]; exact (twoClockRotation_zero p q).symm
  | succ k ih => rw [pow_succ, ih, twoClockRotation_mul, Nat.cast_succ]

/-- Simultaneous rotations `twoClockRotation p q` are injective in the shift parameter `d`. -/
theorem twoClockRotation_injective {p q : ℕ} : Function.Injective (twoClockRotation p q) := by
  intro d₁ d₂ h
  simpa using congrArg (fun φ : twoClockAmbient p q ≃g twoClockAmbient p q ↦ φ (.inr 0)) h

/-- For `p, q ≥ 6`, simultaneously rotating both clocks by one step and sending `x_k` to `x_{k+1}`
is an automorphism of `twoClockAmbient p q` of order `p * q`. -/
theorem orderOf_twoClockRotation_one {p q : ℕ} (hp : 6 ≤ p) (hq : 6 ≤ q) :
    orderOf (twoClockRotation p q 1) = p * q := by
  have hpos : 0 < p * q := Nat.mul_pos (by omega) (by omega)
  have : NeZero (p * q) := ⟨hpos.ne'⟩
  rw [orderOf_eq_iff hpos]
  refine ⟨?_, fun k hkl hk0 hk1 ↦ ?_⟩
  · rw [twoClockRotation_one_pow, ZMod.natCast_self]; exact twoClockRotation_zero p q
  · rw [twoClockRotation_one_pow] at hk1
    have hk0' : (k : ZMod (p * q)) = 0 :=
      twoClockRotation_injective (hk1.trans (twoClockRotation_zero p q).symm)
    have hval := congrArg ZMod.val hk0'
    rw [ZMod.val_natCast_of_lt hkl, ZMod.val_zero] at hval; omega

/-- The deleted vertex set `{x_0, ..., x_{i-1}}` at stage `i` of `twoClockAmbient p q`. -/
abbrev twoClockDeleted (p q i : ℕ) : Set (TwoClockVertex p q) := slidingGapDeleted Sum.inr i

/-- Membership characterization for `twoClockDeleted`. -/
theorem mem_twoClockDeleted_iff (p q i : ℕ) (w : TwoClockVertex p q) :
    w ∈ twoClockDeleted p q i ↔
      ∃ j : ℕ, j < i ∧ (Sum.inr (j : ZMod (p * q)) : TwoClockVertex p q) = w :=
  mem_slidingGapDeleted_iff Sum.inr i w

/-- Decidable membership in `twoClockDeleted p q i`. -/
instance instDecidablePredMemTwoClockDeleted (p q i : ℕ) :
    DecidablePred (· ∈ twoClockDeleted p q i) := fun w ↦
  decidable_of_iff
    (∃ j ∈ Finset.range i, (Sum.inr (j : ZMod (p * q)) : TwoClockVertex p q) = w) (by simp)

/-- The stage-`i` induced subgraph `G_i = H_{p,q} - {x_0, ..., x_{i-1}}`. -/
abbrev twoClockStage (p q i : ℕ) :
    SimpleGraph {v : TwoClockVertex p q // v ∉ twoClockDeleted p q i} :=
  (twoClockAmbient p q).induce (twoClockDeleted p q i)ᶜ

/-- Product identity `p * q = multiClockProd ![p, q]` for two-clock moduli. -/
theorem twoClockProd_eq (p q : ℕ) : p * q = multiClockProd ![p, q] := by
  rw [multiClockProd_eq, Fin.prod_univ_two]; rfl

private lemma zmod_cast_congr_idx {p q : ℕ} (j : Fin 2) (k : ZMod (p * q)) :
    (ZMod.cast (ZMod.ringEquivCongr (twoClockProd_eq p q) k) : ZMod (![p, q] j)) =
      (ZMod.cast k : ZMod (![p, q] j)) := by
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective k
  have hdvd : ![p, q] j ∣ p * q := by fin_cases j <;> simp [dvd_mul_right, dvd_mul_left]
  rw [map_intCast, ZMod.cast_intCast (dvd_multiClockProd ![p, q] j), ZMod.cast_intCast hdvd]

/-- Canonical isomorphism between `twoClockAmbient p q` and `multiClockAmbient ![p, q]`. -/
def twoClockAmbientIsoMultiClock (p q : ℕ) :
    twoClockAmbient p q ≃g multiClockAmbient ![p, q] :=
  let eProd := ZMod.ringEquivCongr (twoClockProd_eq p q)
  { toFun
      | .inl (.inl u) => .inl ⟨0, u⟩
      | .inl (.inr v) => .inl ⟨1, v⟩
      | .inr k => .inr (eProd k)
    invFun
      | .inl ⟨⟨0, _⟩, u⟩ => .inl (.inl u)
      | .inl ⟨⟨1, _⟩, v⟩ => .inl (.inr v)
      | .inr k => .inr (eProd.symm k)
    left_inv := by rintro ((u | v) | k) <;> simp [eProd]
    right_inv := by
      rintro (⟨⟨j, hj⟩, w⟩ | k)
      · rcases j with _ | _ | _; exacts [rfl, rfl, by omega]
      · simp [eProd]
    map_rel_iff' := by
      rintro ((u₁ | v₁) | k₁) ((u₂ | v₂) | k₂)
      · exact @multiClockAmbient_adj_inl_inl_same 2 ![p, q] 0 u₁ u₂
      · exact @multiClockAmbient_adj_inl_inl_of_ne 2 ![p, q] 0 1 (by decide) u₁ v₂
      · exact (@multiClockAmbient_adj_inl_inr 2 ![p, q] 0 u₁ (eProd k₂)).trans
          (by rw [zmod_cast_congr_idx 0]; rfl)
      · exact @multiClockAmbient_adj_inl_inl_of_ne 2 ![p, q] 1 0 (by decide) v₁ u₂
      · exact @multiClockAmbient_adj_inl_inl_same 2 ![p, q] 1 v₁ v₂
      · exact (@multiClockAmbient_adj_inl_inr 2 ![p, q] 1 v₁ (eProd k₂)).trans
          (by rw [zmod_cast_congr_idx 1]; rfl)
      · exact (@multiClockAmbient_adj_inr_inl 2 ![p, q] (eProd k₁) 0 u₂).trans
          (by rw [zmod_cast_congr_idx 0]; rfl)
      · exact (@multiClockAmbient_adj_inr_inl 2 ![p, q] (eProd k₁) 1 v₂).trans
          (by rw [zmod_cast_congr_idx 1]; rfl)
      · exact @multiClockAmbient_adj_inr_inr 2 ![p, q] (eProd k₁) (eProd k₂) }

@[simp] private lemma twoClockAmbientIsoMultiClock_apply_inr (p q : ℕ) (k : ZMod (p * q)) :
    twoClockAmbientIsoMultiClock p q (.inr k) =
      .inr (ZMod.ringEquivCongr (twoClockProd_eq p q) k) := by rfl

private lemma mem_twoClockDeleted_iff_multiClockDeleted (p q i : ℕ) (w : TwoClockVertex p q) :
    w ∈ twoClockDeleted p q i ↔
      twoClockAmbientIsoMultiClock p q w ∈ multiClockDeleted ![p, q] i := by
  change w ∈ slidingGapDeleted Sum.inr i ↔
    twoClockAmbientIsoMultiClock p q w ∈ slidingGapDeleted Sum.inr i
  simp only [mem_slidingGapDeleted_iff]
  refine ⟨fun ⟨j, hj, h⟩ ↦ ⟨j, hj, by subst h; simp⟩, fun ⟨j, hj, hw⟩ ↦ ?_⟩
  rcases w with (u | v) | k <;> [cases hw; cases hw; skip]
  rw [twoClockAmbientIsoMultiClock_apply_inr, Sum.inr.injEq] at hw
  exact ⟨j, hj, congrArg Sum.inr <|
    (ZMod.ringEquivCongr (twoClockProd_eq p q)).injective (by rw [map_natCast, ← hw])⟩

/-- Canonical isomorphism between `twoClockStage p q i` and `multiClockStage ![p, q] i`. -/
def twoClockStageIsoMultiClock (p q i : ℕ) :
    twoClockStage p q i ≃g multiClockStage ![p, q] i :=
  let e := twoClockAmbientIsoMultiClock p q
  { toFun := fun v ↦ ⟨e v.1, mt (mem_twoClockDeleted_iff_multiClockDeleted p q i v.1).mpr v.2⟩
    invFun := fun v ↦ ⟨e.symm v.1, fun h ↦ v.2 <| by
      have hmem := (mem_twoClockDeleted_iff_multiClockDeleted p q i (e.symm v.1)).mp h
      rwa [e.apply_symm_apply] at hmem⟩
    left_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.1)
    right_inv := fun v ↦ Subtype.ext (e.apply_symm_apply v.1)
    map_rel_iff' := @fun _ _ ↦ e.map_rel_iff }

@[simp] private lemma twoClockStageIsoMultiClock_apply_coe (p q i : ℕ)
    (v : {w : TwoClockVertex p q // w ∉ twoClockDeleted p q i}) :
    (twoClockStageIsoMultiClock p q i v : MultiClockVertex ![p, q]) =
      twoClockAmbientIsoMultiClock p q v.1 := by rfl

/-- Fintype instance for neighbor sets of `twoClockStage p q i`. -/
instance instFintypeTwoClockStageNeighborSet (p q : ℕ) [NeZero p] [NeZero q] (i : ℕ)
    (v : {w : TwoClockVertex p q // w ∉ twoClockDeleted p q i}) :
    Fintype ((twoClockStage p q i).neighborSet v) := by
  have : ∀ j : Fin 2, NeZero (![p, q] j) := Fin.forall_fin_two.mpr ⟨‹_›, ‹_›⟩
  let e := twoClockStageIsoMultiClock p q i
  exact Fintype.ofEquiv ((multiClockStage ![p, q] i).neighborSet (e v))
    { toFun := fun ⟨y, hy⟩ ↦ ⟨e.symm y, (SimpleGraph.mem_neighborSet _ _ _).mpr <|
        e.map_rel_iff.mp <| by
          rw [e.apply_symm_apply]; exact (SimpleGraph.mem_neighborSet _ _ _).mp hy⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨e x, (SimpleGraph.mem_neighborSet _ _ _).mpr
        (e.map_rel_iff.mpr ((SimpleGraph.mem_neighborSet _ _ _).mp hx))⟩
      left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.apply_symm_apply y)
      right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x) }

/-- For `p, q ≥ 6` and `i ≤ p * q - 1`, `twoClockStage p q i` is connected. -/
theorem twoClockStage_connected {p q i : ℕ} (hp : 6 ≤ p) (hq : 6 ≤ q) (hipq : i ≤ p * q - 1) :
    (twoClockStage p q i).Connected :=
  (iso_connected_iff (twoClockStageIsoMultiClock p q i)).mpr
    (multiClockStage_connected (by omega) (Fin.forall_fin_two.mpr ⟨hp, hq⟩)
      (by rw [← twoClockProd_eq]; exact hipq))

/-- For `p, q ≥ 6`, no vertex of `twoClockStage p q i` is universal. -/
theorem twoClockStage_not_isUniversal {p q i : ℕ} (hp : 6 ≤ p) (hq : 6 ≤ q)
    (v : {w : TwoClockVertex p q // w ∉ twoClockDeleted p q i}) :
    ¬ (twoClockStage p q i).IsUniversal v :=
  not_isUniversal_of_iso (twoClockStageIsoMultiClock p q i)
    (multiClockStage_not_isUniversal (by omega) (Fin.forall_fin_two.mpr ⟨hp, hq⟩)) v

private lemma pairwise_coprime_pair {p q : ℕ} (hcop : Nat.Coprime p q) :
    Pairwise (Nat.Coprime on ![p, q]) := by
  intro j₁ j₂ hne
  fin_cases j₁ <;> fin_cases j₂ <;> first | exact absurd rfl hne | exact hcop | exact hcop.symm

/-- For `p, q ≥ 6` coprime and `1 ≤ i ≤ p * q - 1`, `twoClockStage p q i` is asymmetric. -/
theorem twoClockStage_isAsymmetric {p q i : ℕ}
    (hp : 6 ≤ p) (hq : 6 ≤ q) (hcop : Nat.Coprime p q) (hi1 : 1 ≤ i) (hipq : i ≤ p * q - 1) :
    (twoClockStage p q i).IsAsymmetric :=
  (iso_isAsymmetric_iff (twoClockStageIsoMultiClock p q i)).mpr
    (multiClockStage_isAsymmetric (by omega) (by omega) (Fin.forall_fin_two.mpr ⟨hp, hq⟩)
      (pairwise_coprime_pair hcop) hi1 (by rw [← twoClockProd_eq]; exact hipq))

/-- For `p, q ≥ 6` coprime and `1 ≤ i ≤ p * q - 1`, `twoClockStage p q i` is connected and
asymmetric. -/
theorem twoClockStage_connected_and_isAsymmetric {p q i : ℕ}
    (hp : 6 ≤ p) (hq : 6 ≤ q) (hcop : Nat.Coprime p q) (hi1 : 1 ≤ i) (hipq : i ≤ p * q - 1) :
    (twoClockStage p q i).Connected ∧ (twoClockStage p q i).IsAsymmetric :=
  ⟨twoClockStage_connected hp hq hipq, twoClockStage_isAsymmetric hp hq hcop hi1 hipq⟩

/-- For `p, q ≥ 6` coprime and `1 ≤ i ≤ p * q - 2`, the vertices `x_i` and `x_{pq-1}` are
pseudosimilar in `twoClockStage p q i`. -/
theorem twoClockStage_isPseudosimilar {p q i : ℕ}
    (hp : 6 ≤ p) (hq : 6 ≤ q) (hcop : Nat.Coprime p q) (hi1 : 1 ≤ i) (hipq : i ≤ p * q - 2) :
    (twoClockStage p q i).IsPseudosimilar
      ⟨Sum.inr (i : ZMod (p * q)),
        slidingGapDeleted_notMem_of_lt Sum.inr_injective le_rfl (by omega)⟩
      ⟨Sum.inr ((p * q - 1 : ℕ) : ZMod (p * q)),
        slidingGapDeleted_notMem_of_lt Sum.inr_injective (by omega) (by omega)⟩ := by
  have hprod : i ≤ multiClockProd ![p, q] - 2 := by rw [← twoClockProd_eq]; exact hipq
  have hpseudo := multiClockStage_isPseudosimilar (by omega) (by omega)
    (Fin.forall_fin_two.mpr ⟨hp, hq⟩) (pairwise_coprime_pair hcop) hi1 hprod
  have h1 : (twoClockStageIsoMultiClock p q i)
      ⟨Sum.inr (i : ZMod (p * q)),
        slidingGapDeleted_notMem_of_lt Sum.inr_injective le_rfl (by omega)⟩ =
      ⟨Sum.inr (i : ZMod (multiClockProd ![p, q])),
        slidingGapDeleted_notMem_of_lt Sum.inr_injective le_rfl (by omega)⟩ :=
    Subtype.ext (by simp)
  have h2 : (twoClockStageIsoMultiClock p q i)
      ⟨Sum.inr ((p * q - 1 : ℕ) : ZMod (p * q)),
        slidingGapDeleted_notMem_of_lt Sum.inr_injective (by omega) (by omega)⟩ =
      ⟨Sum.inr ((multiClockProd ![p, q] - 1 : ℕ) : ZMod (multiClockProd ![p, q])),
        slidingGapDeleted_notMem_of_lt Sum.inr_injective (by omega) (by omega)⟩ :=
    Subtype.ext (by simp [twoClockProd_eq])
  rw [(twoClockStageIsoMultiClock p q i).isPseudosimilar_iff, h1, h2]; exact hpseudo

/-- For `p, q ≥ 6`, the starting stage graph `twoClockStage p q 1` has `p * q + 2 * p + 2 * q - 1`
vertices. -/
theorem twoClockStage_one_card {p q : ℕ} (hp : 6 ≤ p) (hq : 6 ≤ q) :
    Nat.card {v : TwoClockVertex p q // v ∉ twoClockDeleted p q 1} =
      p * q + 2 * p + 2 * q - 1 := by
  rw [Nat.card_congr (twoClockStageIsoMultiClock p q 1).toEquiv,
    multiClockStage_one_card (Fin.forall_fin_two.mpr ⟨hp, hq⟩),
    ← twoClockProd_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; omega

/-- Canonical active pseudosimilarity chain `(x_1, x_2, ..., x_{pq-2})` of length `p * q - 2` in
`twoClockStage p q 1`. -/
def twoClockStage_activeChain (p q : ℕ) :
    Fin (p * q - 2) → {v : TwoClockVertex p q // v ∉ twoClockDeleted p q 1} :=
  fun t ↦ ⟨Sum.inr ((t.1 + 1 : ℕ) : ZMod (p * q)),
    slidingGapDeleted_notMem_of_lt Sum.inr_injective (by omega) (by omega)⟩

/-- Definitional unfolding of `twoClockStage_activeChain`. -/
theorem twoClockStage_activeChain_def (p q : ℕ) :
    twoClockStage_activeChain p q =
      fun t ↦ ⟨Sum.inr ((t.1 + 1 : ℕ) : ZMod (p * q)),
        slidingGapDeleted_notMem_of_lt Sum.inr_injective (by omega) (by omega)⟩ := by rfl

/-- Underlying vertex evaluation of `twoClockStage_activeChain p q`. -/
@[simp] theorem twoClockStage_activeChain_coe (p q : ℕ) (t : Fin (p * q - 2)) :
    (twoClockStage_activeChain p q t : TwoClockVertex p q) =
      Sum.inr ((t.1 + 1 : ℕ) : ZMod (p * q)) := by rfl

/-- Canonical isomorphism between stage `j` along `twoClockStage_activeChain p q` and
`twoClockStage p q (j.1 + 1)`. -/
abbrev twoClockStage_activeChain_stageIso (p q : ℕ) (j : Fin (p * q - 2)) :
    (twoClockStage p q 1).induce (deletedPrefix (twoClockStage_activeChain p q) j)ᶜ ≃g
      twoClockStage p q (j.1 + 1) :=
  slidingGapStageIso (twoClockAmbient p q) Sum.inr Sum.inr_injective
    (twoClockStage_activeChain p q) (twoClockStage_activeChain_coe p q) j

/-- Canonical isomorphism between the graph after deleting the first `s ≤ p * q - 2` vertices of
`twoClockStage_activeChain p q` from `twoClockStage p q 1` and `twoClockStage p q (s + 1)`. -/
abbrev twoClockStage_activeChain_firstStageIso (p q : ℕ) {s : ℕ} (hs : s ≤ p * q - 2) :
    (twoClockStage p q 1).induce (deletedFirst (twoClockStage_activeChain p q) s)ᶜ ≃g
      twoClockStage p q (s + 1) :=
  slidingGapFirstStageIso (twoClockAmbient p q) Sum.inr Sum.inr_injective
    (twoClockStage_activeChain p q) (twoClockStage_activeChain_coe p q) hs

/-- For `p, q ≥ 6` coprime, `twoClockStage_activeChain p q` is an active pseudosimilarity chain
in `twoClockStage p q 1`. -/
theorem twoClockStage_activeChain_isActive {p q : ℕ}
    (hp : 6 ≤ p) (hq : 6 ≤ q) (hcop : Nat.Coprime p q) :
    IsActivePseudosimilarChain (twoClockStage p q 1) (twoClockStage_activeChain p q) := by
  have hinj := slidingGap_chain_injective Sum.inr Sum.inr_injective
    (twoClockStage_activeChain p q) (twoClockStage_activeChain_coe p q)
  refine IsActivePseudosimilarChain.mk' hinj fun j ↦ ?_
  refine ((twoClockStage_activeChain_stageIso p q j).hasPseudosimilarMate_iff _).mpr ?_
  have himg : twoClockStage_activeChain_stageIso p q j
      ⟨twoClockStage_activeChain p q j, deletedPrefix_notMem_of_injective hinj j⟩ =
      ⟨Sum.inr ((j.1 + 1 : ℕ) : ZMod (p * q)),
        slidingGapDeleted_notMem_of_lt Sum.inr_injective (by omega) (by omega)⟩ :=
    Subtype.ext (by rw [slidingGapStageIso_apply_coe, twoClockStage_activeChain_coe])
  rw [himg]
  exact SimpleGraph.HasPseudosimilarMate.mk ((twoClockStage_isPseudosimilar hp hq hcop
    (by omega : 1 ≤ j.1 + 1) (by omega : j.1 + 1 ≤ p * q - 2)).symm)

/-- For `p, q ≥ 6`, every intermediate graph along `twoClockStage_activeChain p q` in
`twoClockStage p q 1` has no universal vertex. -/
theorem twoClockStage_activeChain_no_universal {p q : ℕ} (hp : 6 ≤ p) (hq : 6 ≤ q) :
    ∀ j : Fin (p * q - 2), ∀ w,
      ¬ ((twoClockStage p q 1).induce
        (deletedPrefix (twoClockStage_activeChain p q) j)ᶜ).IsUniversal w :=
  fun j w ↦ not_isUniversal_of_iso (twoClockStage_activeChain_stageIso p q j)
    (twoClockStage_not_isUniversal hp hq) w

/-- For `p, q ≥ 6` coprime, the starting stage graph `twoClockStage p q 1` has pseudosimilarity
depth at least `p * q - 2`. -/
theorem twoClockStage_one_depth_ge {p q : ℕ}
    (hp : 6 ≤ p) (hq : 6 ≤ q) (hcop : Nat.Coprime p q) :
    p * q - 2 ≤ pseudosimilarityDepth (twoClockStage p q 1) := by
  have : NeZero p := ⟨by omega⟩
  have : NeZero q := ⟨by omega⟩
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  exact le_pseudosimilarityDepth (twoClockStage_activeChain_isActive hp hq hcop)

/-- For `p, q ≥ 6` coprime, every stage graph obtained by deleting the first `s ≤ p * q - 2`
vertices of `twoClockStage_activeChain p q` from `twoClockStage p q 1` is connected and
asymmetric. -/
theorem twoClockStage_chain_stage_connected_and_isAsymmetric
    {p q s : ℕ} (hp : 6 ≤ p) (hq : 6 ≤ q) (hcop : Nat.Coprime p q) (hs : s ≤ p * q - 2) :
    ((twoClockStage p q 1).induce
      (deletedFirst (twoClockStage_activeChain p q) s)ᶜ).Connected ∧
    ((twoClockStage p q 1).induce
      (deletedFirst (twoClockStage_activeChain p q) s)ᶜ).IsAsymmetric := by
  have hpq6 : 6 ≤ p * q := by nlinarith
  let e := twoClockStage_activeChain_firstStageIso p q hs
  obtain ⟨hconn, hasym⟩ := twoClockStage_connected_and_isAsymmetric hp hq hcop
    (by omega : 1 ≤ s + 1) (by omega : s + 1 ≤ p * q - 1)
  exact ⟨(iso_connected_iff e).mpr hconn, (iso_isAsymmetric_iff e).mpr hasym⟩

/-! ### 2. Consecutive Moduli and the Square-Root Deficit Sequence -/

/-- The two-clock stage graph `twoClockStage m (m + 1) 1` with consecutive moduli `m` and `m + 1`.
-/
abbrev sqrtSequenceGraph (m : ℕ) :
    SimpleGraph {v : TwoClockVertex m (m + 1) // v ∉ twoClockDeleted m (m + 1) 1} :=
  twoClockStage m (m + 1) 1

/-- The vertex count `m ^ 2 + 5 * m + 1` of `sqrtSequenceGraph m` for `m ≥ 6`. -/
def sqrtSequenceOrder (m : ℕ) : ℕ := m ^ 2 + 5 * m + 1

/-- Definitional unfolding of `sqrtSequenceOrder`. -/
theorem sqrtSequenceOrder_def : sqrtSequenceOrder = fun m ↦ m ^ 2 + 5 * m + 1 := by rfl

/-- Evaluation of `sqrtSequenceOrder` at `m`. -/
@[simp, grind =] theorem sqrtSequenceOrder_apply (m : ℕ) :
    sqrtSequenceOrder m = m ^ 2 + 5 * m + 1 := by rfl

/-- The sequence of orders `sqrtSequenceOrder` is strictly increasing. -/
theorem sqrtSequenceOrder_strictMono : StrictMono sqrtSequenceOrder := fun _ _ hab ↦ by
  simp only [sqrtSequenceOrder_apply]; nlinarith

/-- For every `m ≥ 6`, `sqrtSequenceGraph m` is connected. -/
theorem sqrtSequenceGraph_connected {m : ℕ} (hm : 6 ≤ m) : (sqrtSequenceGraph m).Connected := by
  have : 2 ≤ m * (m + 1) := by nlinarith
  exact twoClockStage_connected hm (by omega) (by omega)

/-- For every `m ≥ 6`, `sqrtSequenceGraph m` is asymmetric. -/
theorem sqrtSequenceGraph_isAsymmetric {m : ℕ} (hm : 6 ≤ m) :
    (sqrtSequenceGraph m).IsAsymmetric := by
  have : 2 ≤ m * (m + 1) := by nlinarith
  exact twoClockStage_isAsymmetric hm (by omega) (by simp) le_rfl (by omega)

/-- For every `m ≥ 6`, `sqrtSequenceGraph m` is both connected and asymmetric. -/
theorem sqrtSequenceGraph_connected_and_isAsymmetric {m : ℕ} (hm : 6 ≤ m) :
    (sqrtSequenceGraph m).Connected ∧ (sqrtSequenceGraph m).IsAsymmetric :=
  ⟨sqrtSequenceGraph_connected hm, sqrtSequenceGraph_isAsymmetric hm⟩

/-- For every `m ≥ 6`, `sqrtSequenceGraph m` has `m ^ 2 + 5 * m + 1` vertices. -/
theorem sqrtSequenceGraph_card_verts {m : ℕ} (hm : 6 ≤ m) :
    Nat.card {v : TwoClockVertex m (m + 1) // v ∉ twoClockDeleted m (m + 1) 1} =
      m ^ 2 + 5 * m + 1 := by
  rw [twoClockStage_one_card hm (by omega)]
  have : m * (m + 1) + 2 * m + 2 * (m + 1) = m ^ 2 + 5 * m + 1 + 1 := by ring
  omega

/-- For every `m ≥ 6`, `pseudosimilarityDepth (sqrtSequenceGraph m)` is at least
`m ^ 2 + m - 2`. -/
theorem sqrtSequenceGraph_depth_ge {m : ℕ} (hm : 6 ≤ m) :
    m ^ 2 + m - 2 ≤ pseudosimilarityDepth (sqrtSequenceGraph m) := by
  have h := twoClockStage_one_depth_ge hm (by omega) (by simp : Nat.Coprime m (m + 1))
  rwa [show m * (m + 1) = m ^ 2 + m by ring] at h

/-- For every `m ≥ 6`, the pseudosimilarity depth of `sqrtSequenceGraph m` is at least
`Nat.card {v : TwoClockVertex m (m + 1) // v ∉ twoClockDeleted m (m + 1) 1} - 4 * m - 3`. -/
theorem sqrtSequenceGraph_depth_eq_card_sub {m : ℕ} (hm : 6 ≤ m) :
    Nat.card {v : TwoClockVertex m (m + 1) // v ∉ twoClockDeleted m (m + 1) 1} - 4 * m - 3 ≤
      pseudosimilarityDepth (sqrtSequenceGraph m) := by
  rw [sqrtSequenceGraph_card_verts hm]; have := sqrtSequenceGraph_depth_ge hm; omega

private lemma sqrtSequence_deficit_bound {m : ℕ} (hm : 6 ≤ m) :
    ‖(Nat.card {v : TwoClockVertex m (m + 1) // v ∉ twoClockDeleted m (m + 1) 1} : ℝ) -
        (pseudosimilarityDepth (sqrtSequenceGraph m) : ℝ)‖ ≤
      5 * ‖Real.sqrt
        (Nat.card {v : TwoClockVertex m (m + 1) // v ∉ twoClockDeleted m (m + 1) 1})‖ := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero (m * (m + 1)) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  let N := Nat.card {v : TwoClockVertex m (m + 1) // v ∉ twoClockDeleted m (m + 1) 1}
  have hcard : N = m ^ 2 + 5 * m + 1 := sqrtSequenceGraph_card_verts hm
  have hleR : (pseudosimilarityDepth (sqrtSequenceGraph m) : ℝ) ≤ (N : ℝ) :=
    Nat.cast_le.mpr (pseudosimilarityDepth_le_natCard (sqrtSequenceGraph m))
  have hnonneg : (0 : ℝ) ≤ (N : ℝ) - (pseudosimilarityDepth (sqrtSequenceGraph m) : ℝ) := by
    linarith
  have h2le : 2 ≤ m ^ 2 + m := by nlinarith
  have hdepthR : (m : ℝ) ^ 2 + (m : ℝ) - 2 ≤
      (pseudosimilarityDepth (sqrtSequenceGraph m) : ℝ) := by
    have h1 : ((m ^ 2 + m - 2 : ℕ) : ℝ) ≤ (pseudosimilarityDepth (sqrtSequenceGraph m) : ℝ) :=
      Nat.cast_le.mpr (sqrtSequenceGraph_depth_ge hm)
    rw [Nat.cast_sub h2le, Nat.cast_ofNat] at h1; push_cast at h1; exact h1
  have hcardR : (N : ℝ) = (m : ℝ) ^ 2 + 5 * (m : ℝ) + 1 := by rw [hcard]; push_cast; ring
  have hm_le_sqrt : (m : ℝ) ≤ Real.sqrt N := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg m)]
    exact Real.sqrt_le_sqrt (by rw [hcardR]; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast (by omega : 3 ≤ m)
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (Real.sqrt_nonneg _)]; linarith

/-- Along `sqrtSequenceGraph m`, the deficit between vertex count and pseudosimilarity depth is
`O(√|V(sqrtSequenceGraph m)|)`. -/
theorem sqrtSequenceGraph_isBigO :
    (fun m : ℕ ↦
      (Nat.card {v : TwoClockVertex m (m + 1) // v ∉ twoClockDeleted m (m + 1) 1} : ℝ) -
        (pseudosimilarityDepth (sqrtSequenceGraph m) : ℝ)) =O[Filter.atTop]
      (fun m : ℕ ↦
        Real.sqrt (Nat.card {v : TwoClockVertex m (m + 1) // v ∉ twoClockDeleted m (m + 1) 1})) :=
  Asymptotics.IsBigO.of_bound 5
    (Filter.eventually_atTop.mpr ⟨6, fun _ hm ↦ sqrtSequence_deficit_bound hm⟩)

/-- Order-function formulation of the square-root deficit:
`sqrtSequenceOrder m - pseudosimilarityDepth (sqrtSequenceGraph m) =O[Filter.atTop]
fun m ↦ Real.sqrt (sqrtSequenceOrder m)`. -/
theorem sqrtSequenceOrder_isBigO :
    (fun m : ℕ ↦ (sqrtSequenceOrder m : ℝ) - (pseudosimilarityDepth (sqrtSequenceGraph m) : ℝ))
      =O[Filter.atTop] (fun m : ℕ ↦ Real.sqrt (sqrtSequenceOrder m)) := by
  refine Asymptotics.IsBigO.of_bound 5 (Filter.eventually_atTop.mpr ⟨6, fun m hm ↦ ?_⟩)
  have h := sqrtSequence_deficit_bound hm
  rwa [sqrtSequenceGraph_card_verts hm, ← sqrtSequenceOrder_apply m] at h

/-! ### 3. Uniform Asymptotic Pseudosimilarity Depth -/

private lemma exists_sqrtSequence_window {n : ℕ} (hn : 67 ≤ n) :
    ∃ m : ℕ, 6 ≤ m ∧ m ^ 2 + 5 * m + 1 ≤ n ∧ n < (m + 1) ^ 2 + 5 * (m + 1) + 1 := by
  let S : Finset ℕ := (Finset.range (n + 1)).filter (fun k ↦ k ^ 2 + 5 * k + 1 ≤ n)
  have h6mem : 6 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
  let m : ℕ := S.max' ⟨6, h6mem⟩
  refine ⟨m, Finset.le_max' S 6 h6mem, (Finset.mem_filter.mp (Finset.max'_mem S _)).2, ?_⟩
  by_contra! hle
  have hm1_le : m + 1 ≤ m := Finset.le_max' S (m + 1)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by nlinarith), hle⟩)
  omega

private lemma exists_padded_sqrtSequence_graph {n : ℕ} (hn : 67 ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.Connected ∧
      (n : ℝ) - 7 * Real.sqrt n ≤ (pseudosimilarityDepth G : ℝ) ∧
      n - Nat.floor (7 * Real.sqrt n) ≤ pseudosimilarityDepth G := by
  obtain ⟨m, hm6, hm_le, hm_lt⟩ := exists_sqrtSequence_window hn
  have : NeZero m := ⟨by omega⟩
  have : NeZero (m * (m + 1)) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  let t : ℕ := n - (m ^ 2 + 5 * m + 1)
  have ht_le : t ≤ 2 * m + 5 := by
    have : (m + 1) ^ 2 + 5 * (m + 1) + 1 = m ^ 2 + 5 * m + 1 + (2 * m + 6) := by ring
    omega
  let H := (⊤ : SimpleGraph (Fin t)).join (sqrtSequenceGraph m)
  have hcard : Fintype.card
      (Fin t ⊕ {v : TwoClockVertex m (m + 1) // v ∉ twoClockDeleted m (m + 1) 1}) = n := by
    rw [Fintype.card_sum, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      sqrtSequenceGraph_card_verts hm6]; omega
  let G : SimpleGraph (Fin n) := H.overFin hcard
  have hG_conn : G.Connected := (iso_connected_iff (H.overFinIso hcard)).mp
    (join_padding_connected t (sqrtSequenceGraph_connected hm6))
  have hdepth_ge : m ^ 2 + m - 2 ≤ pseudosimilarityDepth G := by
    rw [← iso_pseudosimilarityDepth_eq (H.overFinIso hcard),
      show m ^ 2 + m = m * (m + 1) by ring]
    exact join_padding_depth_ge t
      (twoClockStage_activeChain_isActive hm6 (by omega) (by simp))
      (twoClockStage_activeChain_no_universal hm6 (by omega))
  have hn_nat_bound : n ≤ pseudosimilarityDepth G + (6 * m + 8) := by
    have : 2 ≤ m ^ 2 + m := by nlinarith
    omega
  have hm_sqrt : ((6 * m + 8 : ℕ) : ℝ) ≤ 7 * Real.sqrt n := by
    have hsq : ((6 * m + 8 : ℕ) : ℝ) ^ 2 ≤ (7 * Real.sqrt n) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      have hnR : (m : ℝ) ^ 2 + 5 * (m : ℝ) + 1 ≤ n := by exact_mod_cast hm_le
      calc ((6 * m + 8 : ℕ) : ℝ) ^ 2 = 36 * (m : ℝ) ^ 2 + 96 * (m : ℝ) + 64 := by push_cast; ring
        _ ≤ 49 * ((m : ℝ) ^ 2 + 5 * (m : ℝ) + 1) := by nlinarith
        _ ≤ (7 : ℝ) ^ 2 * (n : ℝ) := by norm_num; linarith
    by_contra! hlt; have : 0 ≤ 7 * Real.sqrt n := by positivity
    nlinarith
  have hfloor_ge : 6 * m + 8 ≤ Nat.floor (7 * Real.sqrt n) := Nat.le_floor hm_sqrt
  have hnR : (n : ℝ) ≤ (pseudosimilarityDepth G : ℝ) + ((6 * m + 8 : ℕ) : ℝ) := by
    exact_mod_cast hn_nat_bound
  exact ⟨G, hG_conn, by linarith, by omega⟩

/-- Explicit quantitative uniform lower bound: there exists `C > 0` (namely `C = 7`) such that for
every `n ≥ 67`, some connected graph `G : SimpleGraph (Fin n)` satisfies
`(n : ℝ) - C * Real.sqrt n ≤ (pseudosimilarityDepth G : ℝ)`. -/
theorem uniform_asymptotic_depth_explicit :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 67 ≤ n →
      ∃ G : SimpleGraph (Fin n), G.Connected ∧
        (n : ℝ) - C * Real.sqrt n ≤ (pseudosimilarityDepth G : ℝ) :=
  ⟨7, by norm_num, fun _ hn ↦
    let ⟨G, hconn, hreal, _⟩ := exists_padded_sqrtSequence_graph hn; ⟨G, hconn, hreal⟩⟩

/-- There exists an absolute constant `C` such that for all sufficiently large `n`, there is a
connected `n`-vertex graph `G` with `pseudosimilarityDepth G ≥ n - C * √n`. -/
theorem uniform_asymptotic_depth :
    ∃ C : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
      ∃ G : SimpleGraph (Fin n), G.Connected ∧
        (n : ℝ) - C * Real.sqrt n ≤ (pseudosimilarityDepth G : ℝ) :=
  let ⟨C, _, hC⟩ := uniform_asymptotic_depth_explicit
  ⟨C, Filter.eventually_atTop.mpr ⟨67, hC⟩⟩

/-- Natural-number floor version of the explicit uniform asymptotic depth lower bound. -/
theorem uniform_asymptotic_depth_nat :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 67 ≤ n →
      ∃ G : SimpleGraph (Fin n), G.Connected ∧
        n - Nat.floor (C * Real.sqrt n) ≤ pseudosimilarityDepth G :=
  ⟨7, by norm_num, fun _ hn ↦
    let ⟨G, hconn, _, hnat⟩ := exists_padded_sqrtSequence_graph hn; ⟨G, hconn, hnat⟩⟩

/-- The maximum pseudosimilarity depth ratio `maxPseudosimilarityDepth n / n` converges to `1` as
`n → ∞`, squeezed between the uniform lower bound `1 - C / √n` and the elementary upper bound
`1 - 7 / n` derived from `(maxPseudosimilarityDepth n : ℝ) ≤ n - 7`. -/
theorem maxPseudosimilarityDepth_div_tendsto_one :
    Filter.Tendsto
      (fun n : ℕ ↦ (maxPseudosimilarityDepth n : ℝ) / (n : ℝ)) Filter.atTop (nhds 1) := by
  obtain ⟨C, hC⟩ := uniform_asymptotic_depth
  have hlower : Filter.Tendsto (fun n : ℕ ↦ 1 - C / Real.sqrt n) Filter.atTop (nhds 1) := by
    simpa only [sub_zero, Function.comp_apply] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  have hupper : Filter.Tendsto (fun n : ℕ ↦ 1 - 7 / (n : ℝ)) Filter.atTop (nhds 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · refine (hC.and (Filter.eventually_ge_atTop 1)).mono fun n ⟨⟨G, _, hG⟩, hn1⟩ ↦ ?_
    have hle_max : (pseudosimilarityDepth G : ℝ) ≤ (maxPseudosimilarityDepth n : ℝ) :=
      Nat.cast_le.mpr (le_maxPseudosimilarityDepth (Fintype.card_fin n) G)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hrewrite : 1 - C / Real.sqrt n = ((n : ℝ) - C * Real.sqrt n) / (n : ℝ) :=
      calc 1 - C / Real.sqrt n
          = (n : ℝ) / (n : ℝ) - C * Real.sqrt n / (Real.sqrt n * Real.sqrt n) := by
              rw [div_self hn_pos.ne', mul_div_mul_right C (Real.sqrt n) hsqrt_ne]
        _ = (n : ℝ) / (n : ℝ) - C * Real.sqrt n / (n : ℝ) := by
              rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]
        _ = ((n : ℝ) - C * Real.sqrt n) / (n : ℝ) := (sub_div _ _ _).symm
    rw [hrewrite]; exact div_le_div_of_nonneg_right (hG.trans hle_max) hn_pos.le
  · refine Filter.eventually_atTop.mpr ⟨7, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [show 1 - 7 / (n : ℝ) = ((n : ℝ) - 7) / (n : ℝ) by field_simp [hn_pos.ne']]
    exact div_le_div_of_nonneg_right (maxPseudosimilarityDepth_coe_le_sub_seven hn) hn_pos.le

end Papers.arxiv_2609_00394
