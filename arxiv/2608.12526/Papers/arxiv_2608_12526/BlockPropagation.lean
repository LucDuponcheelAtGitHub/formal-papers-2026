module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Marsh, "Cyclic Shuffle Groups:
   Universal Two-Transitivity and Complete Classification", arXiv:2608.12526,
   https://arxiv.org/abs/2608.12526. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_12526.Defs
public import Papers.arxiv_2608_12526.DigitDigraph
public import Papers.arxiv_2608_12526.ResidualCommutator
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Block Propagation and Residual-Cycle Two-Transitivity

This module formalizes Section 4 (`\label{sec:digit-digraph}`, Lemma 4.3 and Proposition 4.4)
and Section 5 (`\label{sec:residual-cycle}`, Theorem 1.3) of Benjamin Marsh, *Cyclic Shuffle
Groups: Universal Two-Transitivity and Complete Classification* (`arXiv:2608.12526`):

1. **Residual unit gates and orbit completion**:
   - `HasResidualUnitGate`: existence of a `0`-fixing subgroup element acting by $\pm 1 \bmod t$
     on the residual coordinate $X$ across every block in pile $a$.
   - `two_pretransitive_of_orbit_nonzero_piles`: reusable criterion deriving 2-transitivity of
     `cyclicShuffleGroup k n` on `Fin (k * n)` once every card in a nonzero pile lies in the
     `1`-orbit of a `0`-stabilizing subgroup.
2. **Backward block propagation (Lemma 4.3)**:
   - `digitDigraph_exists_backward_step`, `backward_block_step`, and `orbit_block_of_adj`:
     $d = \mathrm{residualDepth}(k, n)$ backward steps of $\sigma^{-1}$ interleaved with residual
     unit gates propagate orbit membership from block $u$ to block $v$ whenever
     $(u_i, v_i)$ is an arc of `digitDigraph k (residualPart k n)` for every $i$.
3. **Full residual unit gates yield 2-transitivity (Proposition 4.4)**:
   - `two_pretransitive_of_hasResidualUnitGate`: seeding at $\sigma^{-1}(1) = n$ (`1 0^{d-1}`),
     reaching $1^d$, synchronizing walks via `exists_common_length_seq_from_one` to all-nonzero
     blocks, and applying $d$ forward $\sigma$ steps to fill every nonzero-pile card.
4. **Residual cycle length $\ge 3$ (Theorem 1.3)**:
   - `hasResidualUnitGate_of_three_le_residualCycleLength` and
     `two_pretransitive_of_three_le_residualCycleLength`: constructing unit gates at every nonzero
     pile via `edgeCommutator k n a` or `edgeCommutator k n a'`, together with the non-vacuity
     benchmark `cyclicShuffleGroup_three_two_two_pretransitive` at `(k, n) = (3, 2)`.

## Main declarations

- `Papers.arxiv_2608_12526.HasResidualUnitGate`,
  `Papers.arxiv_2608_12526.two_pretransitive_of_orbit_nonzero_piles`,
  `Papers.arxiv_2608_12526.two_pretransitive_of_stabilizer_orbit_nonzero_piles`
- `Papers.arxiv_2608_12526.digitVertexToFin`,
  `Papers.arxiv_2608_12526.shufflePerm_symm_apply_wordResidual`,
  `Papers.arxiv_2608_12526.digitDigraph_exists_backward_step`,
  `Papers.arxiv_2608_12526.backward_block_step`,
  `Papers.arxiv_2608_12526.orbit_block_of_adj`
- `Papers.arxiv_2608_12526.two_pretransitive_of_hasResidualUnitGate`,
  `Papers.arxiv_2608_12526.two_pretransitive_of_subgroup_hasResidualUnitGate`
- `Papers.arxiv_2608_12526.hasResidualUnitGate_of_three_le_residualCycleLength`,
  `Papers.arxiv_2608_12526.two_pretransitive_of_three_le_residualCycleLength`,
  `Papers.arxiv_2608_12526.cyclicShuffleGroup_three_two_two_pretransitive`

## Source correspondence

- `main.tex` (`arXiv:2608.12526`):
  - Section 4:
    - `\label{lem:backward-block}`, `\label{eq:backward-block-move}`:
      `digitDigraph_exists_backward_step`, `backward_block_step`, `orbit_block_of_adj`.
    - `\label{prop:full-gate}`: `two_pretransitive_of_hasResidualUnitGate`.
  - Section 5:
    - `\label{thm:residual-cycle}`: `hasResidualUnitGate_of_three_le_residualCycleLength`,
      `two_pretransitive_of_three_le_residualCycleLength`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_12526

/-! ### 1. Residual unit gates and orbit completion from nonzero piles -/

/-- A subgroup `L ≤ Sym(Fin (k * n))` has a *residual unit gate* at pile `a : Fin k` if there
is an element `g ∈ L` fixing card `0` that translates the residual coordinate `X` by `+1` or `-1`
modulo `residualPart k n` uniformly across every block `(a, B, _)` in pile `a`. -/
def HasResidualUnitGate (k n : ℕ) (L : Subgroup (Equiv.Perm (Fin (k * n))))
    (a : Fin k) : Prop :=
  ∃ hkn : 0 < k * n, ∃ g ∈ L, g ⟨0, hkn⟩ = ⟨0, hkn⟩ ∧
    ∃ sign : Bool,
      ∀ (B : Fin (k ^ residualExp k n)) (X : Fin (residualPart k n)),
        g ((digitResidualEquiv k n).symm (a, B, X)) =
          (digitResidualEquiv k n).symm
            (a, B,
              ⟨(X.val + if sign then 1 else residualPart k n - 1) % residualPart k n,
                Nat.mod_lt _ (Nat.zero_lt_of_lt X.isLt)⟩)

/-- Unfolding characterization of `HasResidualUnitGate`. -/
theorem hasResidualUnitGate_def (k n : ℕ) (L : Subgroup (Equiv.Perm (Fin (k * n))))
    (a : Fin k) :
    HasResidualUnitGate k n L a ↔
      ∃ hkn : 0 < k * n, ∃ g ∈ L, g ⟨0, hkn⟩ = ⟨0, hkn⟩ ∧
        ∃ sign : Bool,
          ∀ (B : Fin (k ^ residualExp k n)) (X : Fin (residualPart k n)),
            g ((digitResidualEquiv k n).symm (a, B, X)) =
              (digitResidualEquiv k n).symm
                (a, B,
                  ⟨(X.val + if sign then 1 else residualPart k n - 1) % residualPart k n,
                    Nat.mod_lt _ (Nat.zero_lt_of_lt X.isLt)⟩) := by
  unfold HasResidualUnitGate; rfl

/-- Monotonicity of `HasResidualUnitGate` under subgroup inclusion. -/
theorem HasResidualUnitGate.mono {k n : ℕ} {L M : Subgroup (Equiv.Perm (Fin (k * n)))}
    {a : Fin k} (hLM : L ≤ M) (hgate : HasResidualUnitGate k n L a) :
    HasResidualUnitGate k n M a := by
  obtain ⟨hkn, g, hgL, hg0, sign, hact⟩ := hgate
  exact ⟨hkn, g, hLM hgL, hg0, sign, hact⟩

/-- Convert a nonzero vertex `v : DigitVertex k` (when `1 ≤ k`) to its residue in `Fin k`. -/
def digitVertexToFin {k : ℕ} (hk : 1 ≤ k) (v : DigitVertex k) : Fin k :=
  ⟨v.1.val, have : NeZero k := ⟨by omega⟩; val_digitVertex_lt v⟩

/-- Value of `digitVertexToFin hk v` in `ℕ`. -/
@[simp, grind =]
theorem val_digitVertexToFin {k : ℕ} (hk : 1 ≤ k) (v : DigitVertex k) :
    (digitVertexToFin hk v).val = v.1.val := by
  unfold digitVertexToFin; rfl

/-- Every vertex `v : DigitVertex k` has nonzero image in `Fin k`. -/
theorem digitVertexToFin_ne_zero {k : ℕ} (hk : 1 ≤ k) (v : DigitVertex k) :
    (digitVertexToFin hk v).val ≠ 0 := by
  rw [val_digitVertexToFin]
  exact Nat.ne_of_gt (one_le_val_digitVertex v)

/-- The canonical vertex `oneVertex hk` maps to `⟨1, _⟩ : Fin k`. -/
@[simp]
theorem digitVertexToFin_oneVertex {k : ℕ} (hk : 2 ≤ k) :
    digitVertexToFin (by omega) (oneVertex hk) = ⟨1, by omega⟩ := by
  ext; rw [val_digitVertexToFin, val_oneVertex]

private lemma smul_mem_orbit {G α : Type*} [Group G] [MulAction G α] (g : G) {x y : α}
    (hx : x ∈ MulAction.orbit G y) : g • x ∈ MulAction.orbit G y := by
  obtain ⟨h, hh⟩ := hx
  dsimp only at hh
  exact ⟨g * h, by change (g * h) • y = g • x; rw [mul_smul, hh]⟩

private lemma orbit_digitResidual_of_hasResidualUnitGate {k n : ℕ}
    {L : Subgroup (Equiv.Perm (Fin (k * n)))} {a : Fin k}
    (hgate : HasResidualUnitGate k n L a) (B : Fin (k ^ residualExp k n))
    (X₀ : Fin (residualPart k n)) (x₀ : Fin (k * n))
    (hx₀ : (digitResidualEquiv k n).symm (a, B, X₀) ∈ MulAction.orbit L x₀) :
    ∀ X : Fin (residualPart k n),
      (digitResidualEquiv k n).symm (a, B, X) ∈ MulAction.orbit L x₀ := by
  obtain ⟨_, g, hgL, _, sign, hact⟩ := hgate
  let t : ℕ := residualPart k n
  have ht : 0 < t := Nat.zero_lt_of_lt X₀.isLt
  let s : Equiv.Perm (Fin (k * n)) := if sign then g else g⁻¹
  have hsL : s ∈ L := by
    cases sign
    · exact inv_mem hgL
    · exact hgL
  have hs_act : ∀ Y : Fin t,
      s ((digitResidualEquiv k n).symm (a, B, Y)) =
        (digitResidualEquiv k n).symm (a, B, ⟨(Y.val + 1) % t, Nat.mod_lt _ ht⟩) := by
    intro Y
    cases sign
    · dsimp only [s]
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply g.symm_apply_eq.mpr
      symm
      have h := hact B ⟨(Y.val + 1) % t, Nat.mod_lt _ ht⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [h]
      congr 1
      refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_))
      dsimp only
      rw [Nat.mod_add_mod, show Y.val + 1 + (t - 1) = Y.val + t by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt Y.isLt]
    · simpa [s] using hact B Y
  have hs_pow : ∀ (m : ℕ) (Y : Fin t),
      (s ^ m) ((digitResidualEquiv k n).symm (a, B, Y)) =
        (digitResidualEquiv k n).symm (a, B, ⟨(Y.val + m) % t, Nat.mod_lt _ ht⟩) := by
    intro m Y
    induction m with
    | zero => simp [Nat.mod_eq_of_lt Y.isLt]
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hs_act]
      congr 1
      refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_))
      dsimp only
      rw [Nat.mod_add_mod, Nat.add_assoc]
  intro X
  let m : ℕ := t - X₀.val + X.val
  have hm : (X₀.val + m) % t = X.val := by
    rw [show X₀.val + m = X.val + t by dsimp only [m]; omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt X.isLt]
  have heq : ((⟨s, hsL⟩ : L) ^ m) • (digitResidualEquiv k n).symm (a, B, X₀) =
      (digitResidualEquiv k n).symm (a, B, X) := by
    change (s ^ m) ((digitResidualEquiv k n).symm (a, B, X₀)) =
      (digitResidualEquiv k n).symm (a, B, X)
    rw [hs_pow m X₀]
    congr 1
    exact Prod.ext rfl (Prod.ext rfl (Fin.ext hm))
  rw [← heq]
  exact smul_mem_orbit ((⟨s, hsL⟩ : L) ^ m) hx₀

/-- If `L` has a residual unit gate at `w 0` and meets block `w` in the `L`-orbit of `x₀`,
then the entire block `{(w, X) | X : Fin (residualPart k n)}` lies in the `L`-orbit of `x₀`. -/
theorem orbit_wordResidual_of_hasResidualUnitGate {k n : ℕ}
    {L : Subgroup (Equiv.Perm (Fin (k * n)))} (w : Fin (residualDepth k n) → Fin k)
    (hgate : HasResidualUnitGate k n L (w 0)) (X₀ : Fin (residualPart k n))
    (x₀ : Fin (k * n))
    (hx₀ : (wordResidualEquiv k n).symm (w, X₀) ∈ MulAction.orbit L x₀) :
    ∀ X : Fin (residualPart k n),
      (wordResidualEquiv k n).symm (w, X) ∈ MulAction.orbit L x₀ := by
  let B : Fin (k ^ residualExp k n) := (baseWordEquiv k (residualExp k n)).symm (Fin.tail w)
  have hx₀' : (digitResidualEquiv k n).symm (w 0, B, X₀) ∈ MulAction.orbit L x₀ := by
    rwa [← wordResidualEquiv_symm_cons, Fin.cons_self_tail]
  intro X
  have hX := orbit_digitResidual_of_hasResidualUnitGate hgate B X₀ x₀ hx₀' X
  rwa [← wordResidualEquiv_symm_cons, Fin.cons_self_tail] at hX

private lemma shufflePerm_pow_zero_pile {k n : ℕ} (hk : 2 ≤ k) (y : ℕ) :
    ∀ {j : ℕ} (hj : k ^ j * y < k * n),
      (shufflePerm k n ^ j) ⟨y, lt_of_le_of_lt (Nat.le_mul_of_pos_left y (Nat.pow_pos (by omega)))
        hj⟩ = ⟨k ^ j * y, hj⟩
  | 0, hj => by ext; simp
  | j + 1, hj => by
    have hlt_prev : k ^ j * y < k * n :=
      lt_of_le_of_lt (Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by omega) (Nat.le_succ j)))
        hj
    have hlt_n : k ^ j * y < n := by
      have hmul : k * (k ^ j * y) < k * n := by
        simpa [pow_succ', Nat.mul_assoc] using hj
      exact Nat.lt_of_mul_lt_mul_left hmul
    rw [pow_succ', Equiv.Perm.mul_apply, shufflePerm_pow_zero_pile hk y hlt_prev]
    have hstep : (⟨k ^ j * y, hlt_prev⟩ : Fin (k * n)) =
        ⟨0 * n + k ^ j * y, add_mul_lt_deck (by omega) hlt_n⟩ := by
      ext; simp
    rw [hstep, shufflePerm_apply_add_mul (by omega) hlt_n]
    ext
    simp [pow_succ', Nat.mul_assoc]

/-- If `L ≤ stabilizer (cyclicShuffleGroup k n) 0` and `MulAction.orbit L 1` contains every card
in a nonzero pile, then the stabilizer of `0` in `cyclicShuffleGroup k n` acts transitively on
`{x : Fin (k * n) | x.val ≠ 0}`. -/
theorem orbit_stabilizer_eq_nonzero_of_orbit_nonzero_piles {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    {L : Subgroup (Equiv.Perm (Fin (k * n)))} (hL_sub : L ≤ cyclicShuffleGroup k n)
    (hL_fix : ∀ g ∈ L, g ⟨0, Nat.mul_pos (by omega) hn⟩ = ⟨0, Nat.mul_pos (by omega) hn⟩)
    (horbit : ∀ x : Fin (k * n), (digitResidualEquiv k n x).1.val ≠ 0 →
      x ∈ MulAction.orbit L ⟨1, by nlinarith⟩) :
    ∀ x : Fin (k * n), x.val ≠ 0 →
      x ∈ MulAction.orbit
        (MulAction.stabilizer (cyclicShuffleGroup k n)
          (⟨0, Nat.mul_pos (by omega) hn⟩ : Fin (k * n)))
        ⟨1, by nlinarith⟩ := by
  have hσ_mem : (⟨shufflePerm k n, shufflePerm_mem_cyclicShuffleGroup k n⟩ :
      cyclicShuffleGroup k n) ∈
        MulAction.stabilizer (cyclicShuffleGroup k n)
          (⟨0, Nat.mul_pos (by omega) hn⟩ : Fin (k * n)) := by
    rw [MulAction.mem_stabilizer_iff]
    exact shufflePerm_zero (by omega) hn
  have hL_to_S : ∀ {x : Fin (k * n)}, x ∈ MulAction.orbit L ⟨1, by nlinarith⟩ →
      x ∈ MulAction.orbit
        (MulAction.stabilizer (cyclicShuffleGroup k n)
          (⟨0, Nat.mul_pos (by omega) hn⟩ : Fin (k * n)))
        ⟨1, by nlinarith⟩ :=
    fun ⟨⟨g, hgL⟩, hg⟩ ↦
      ⟨⟨⟨g, hL_sub hgL⟩, MulAction.mem_stabilizer_iff.mpr (hL_fix g hgL)⟩, hg⟩
  intro x hx0
  let j : ℕ := padicValNat k x.val
  let y : ℕ := x.val.divMaxPow k
  have hdecomp : y * k ^ j = x.val := Nat.divMaxPow_mul_pow_padicValNat k x.val
  have hpow_mul : k ^ j * y = x.val := by rw [Nat.mul_comm, hdecomp]
  have hndvd : ¬ k ∣ y := Nat.not_dvd_divMaxPow hk hx0
  have hy_lt : y < k * n :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left y (Nat.pow_pos (by omega))) (hpow_mul.symm ▸ x.isLt)
  let yCard : Fin (k * n) := ⟨y, hy_lt⟩
  let z : Fin (k * n) := (shufflePerm k n)⁻¹ yCard
  have hz_pile : (digitResidualEquiv k n z).1.val ≠ 0 := by
    rw [val_fst_digitResidualEquiv, val_shufflePerm_inv_apply]
    have hy_div_lt : y / k < n := Nat.div_lt_of_lt_mul hy_lt
    have hdiv : ((y % k) * n + y / k) / n = y % k := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hy_div_lt, Nat.zero_add]
    rw [hdiv]
    exact fun hmod ↦ hndvd (Nat.dvd_of_mod_eq_zero hmod)
  have hz_orbit := hL_to_S (horbit z hz_pile)
  have hy_orbit : yCard ∈ MulAction.orbit
      (MulAction.stabilizer (cyclicShuffleGroup k n)
        (⟨0, Nat.mul_pos (by omega) hn⟩ : Fin (k * n)))
      ⟨1, by nlinarith⟩ := by
    have hσz : (⟨⟨shufflePerm k n, shufflePerm_mem_cyclicShuffleGroup k n⟩, hσ_mem⟩ :
        MulAction.stabilizer (cyclicShuffleGroup k n)
          (⟨0, Nat.mul_pos (by omega) hn⟩ : Fin (k * n))) • z = yCard := by
      change shufflePerm k n ((shufflePerm k n)⁻¹ yCard) = yCard
      simp
    rw [← hσz]
    exact smul_mem_orbit _ hz_orbit
  have hx_eq : ((⟨⟨shufflePerm k n, shufflePerm_mem_cyclicShuffleGroup k n⟩, hσ_mem⟩ :
      MulAction.stabilizer (cyclicShuffleGroup k n)
        (⟨0, Nat.mul_pos (by omega) hn⟩ : Fin (k * n))) ^ j) • yCard = x := by
    change (shufflePerm k n ^ j) yCard = x
    have hpow := shufflePerm_pow_zero_pile hk y (hpow_mul.symm ▸ x.isLt)
    exact hpow.trans (Fin.ext hpow_mul)
  rw [← hx_eq]
  exact smul_mem_orbit _ hy_orbit

/-- When additionally `shufflePerm k n ∈ L`, `MulAction.orbit L 1` equals `{x | x.val ≠ 0}`. -/
theorem orbit_eq_nonzero_of_orbit_nonzero_piles {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    {L : Subgroup (Equiv.Perm (Fin (k * n)))} (hσ : shufflePerm k n ∈ L)
    (hL_fix : ∀ g ∈ L, g ⟨0, Nat.mul_pos (by omega) hn⟩ = ⟨0, Nat.mul_pos (by omega) hn⟩)
    (horbit : ∀ x : Fin (k * n), (digitResidualEquiv k n x).1.val ≠ 0 →
      x ∈ MulAction.orbit L ⟨1, by nlinarith⟩) :
    ∀ x : Fin (k * n),
      x.val ≠ 0 ↔ x ∈ MulAction.orbit L ⟨1, by nlinarith⟩ := by
  have hkn1 : 1 < k * n := by nlinarith
  let oneCard : Fin (k * n) := ⟨1, hkn1⟩
  refine fun x ↦ ⟨fun hx0 ↦ ?_, fun ⟨⟨g, hgL⟩, hg⟩ h0 ↦ ?_⟩
  · let j : ℕ := padicValNat k x.val
    let y : ℕ := x.val.divMaxPow k
    have hpow_mul : k ^ j * y = x.val := by
      rw [Nat.mul_comm, Nat.divMaxPow_mul_pow_padicValNat k x.val]
    have hndvd : ¬ k ∣ y := Nat.not_dvd_divMaxPow hk hx0
    have hy_lt : y < k * n :=
      lt_of_le_of_lt (Nat.le_mul_of_pos_left y (Nat.pow_pos (by omega))) (hpow_mul.symm ▸ x.isLt)
    let yCard : Fin (k * n) := ⟨y, hy_lt⟩
    let z : Fin (k * n) := (shufflePerm k n)⁻¹ yCard
    have hz_pile : (digitResidualEquiv k n z).1.val ≠ 0 := by
      rw [val_fst_digitResidualEquiv, val_shufflePerm_inv_apply]
      have hy_div_lt : y / k < n := Nat.div_lt_of_lt_mul hy_lt
      have hdiv : ((y % k) * n + y / k) / n = y % k := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hy_div_lt, Nat.zero_add]
      rw [hdiv]
      exact fun hmod ↦ hndvd (Nat.dvd_of_mod_eq_zero hmod)
    have hz_orbit : z ∈ MulAction.orbit L oneCard := horbit z hz_pile
    have hy_orbit : yCard ∈ MulAction.orbit L oneCard := by
      have hσz : (⟨shufflePerm k n, hσ⟩ : L) • z = yCard := by
        change shufflePerm k n ((shufflePerm k n)⁻¹ yCard) = yCard
        simp
      rw [← hσz]
      exact smul_mem_orbit ⟨shufflePerm k n, hσ⟩ hz_orbit
    have hx_eq : ((⟨shufflePerm k n, hσ⟩ : L) ^ j) • yCard = x := by
      change (shufflePerm k n ^ j) yCard = x
      exact (shufflePerm_pow_zero_pile hk y (hpow_mul.symm ▸ x.isLt)).trans (Fin.ext hpow_mul)
    rw [← hx_eq]
    exact smul_mem_orbit (⟨shufflePerm k n, hσ⟩ ^ j) hy_orbit
  · have hx_eq : x = ⟨0, Nat.mul_pos (by omega) hn⟩ := Fin.ext h0
    have hfix0 : g ⟨0, Nat.mul_pos (by omega) hn⟩ = ⟨0, Nat.mul_pos (by omega) hn⟩ :=
      hL_fix g hgL
    have hgx : g oneCard = ⟨0, Nat.mul_pos (by omega) hn⟩ := by simpa [hx_eq] using hg
    have hval := congrArg Fin.val (g.injective (hgx.trans hfix0.symm))
    dsimp [oneCard] at hval
    omega

/-- **Orbit completion from filled nonzero piles**: if `L ≤ cyclicShuffleGroup k n` fixes `0`
and `MulAction.orbit L 1` contains every card in a nonzero pile, then `cyclicShuffleGroup k n`
is 2-transitive on `Fin (k * n)`. -/
theorem two_pretransitive_of_orbit_nonzero_piles {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    {L : Subgroup (Equiv.Perm (Fin (k * n)))} (hL_sub : L ≤ cyclicShuffleGroup k n)
    (hL_fix : ∀ g ∈ L, g ⟨0, Nat.mul_pos (by omega) hn⟩ = ⟨0, Nat.mul_pos (by omega) hn⟩)
    (horbit : ∀ x : Fin (k * n), (digitResidualEquiv k n x).1.val ≠ 0 →
      x ∈ MulAction.orbit L ⟨1, by nlinarith⟩) :
    MulAction.IsMultiplyPretransitive (cyclicShuffleGroup k n) (Fin (k * n)) 2 := by
  have hkn0 : 0 < k * n := Nat.mul_pos (by omega) hn
  have hkn1 : 1 < k * n := by nlinarith
  let zeroCard : Fin (k * n) := ⟨0, hkn0⟩
  let oneCard : Fin (k * n) := ⟨1, hkn1⟩
  let S := MulAction.stabilizer (cyclicShuffleGroup k n) zeroCard
  have hS_orbit : ∀ x : Fin (k * n), x.val ≠ 0 → x ∈ MulAction.orbit S oneCard :=
    orbit_stabilizer_eq_nonzero_of_orbit_nonzero_piles hk hn hL_sub hL_fix horbit
  let nCard : Fin (k * n) := ⟨n, by nlinarith⟩
  have hn_ne : nCard.val ≠ 0 := by dsimp [nCard]; omega
  have hρ_zero : (⟨pileCyclePerm k n, pileCyclePerm_mem_cyclicShuffleGroup k n⟩ :
      cyclicShuffleGroup k n) • zeroCard = nCard := by
    have hz : zeroCard = ⟨0 * n + 0, add_mul_lt_deck (by omega) hn⟩ := by ext; simp [zeroCard]
    change pileCyclePerm k n zeroCard = nCard
    rw [hz, pileCyclePerm_apply_add_mul (by omega) hn]
    ext
    simp [nCard, Nat.mod_eq_of_lt (by omega : 1 < k)]
  have hn_in_S_orbit : nCard ∈ MulAction.orbit S oneCard := hS_orbit nCard hn_ne
  have h1_in_H_orbit : oneCard ∈ MulAction.orbit (cyclicShuffleGroup k n) zeroCard := by
    have hn_in_H : nCard ∈ MulAction.orbit (cyclicShuffleGroup k n) zeroCard :=
      ⟨⟨pileCyclePerm k n, pileCyclePerm_mem_cyclicShuffleGroup k n⟩, hρ_zero⟩
    obtain ⟨s, hs⟩ := hn_in_S_orbit
    have hs1 : (s : cyclicShuffleGroup k n) • oneCard = nCard := hs
    have hs' : ((s : cyclicShuffleGroup k n)⁻¹) • nCard = oneCard := by
      rw [← hs1, inv_smul_smul]
    have hn_eq : MulAction.orbit (cyclicShuffleGroup k n) zeroCard =
        MulAction.orbit (cyclicShuffleGroup k n) nCard :=
      (MulAction.orbit_eq_iff.mpr hn_in_H).symm
    rw [hn_eq]
    exact ⟨s.1⁻¹, hs'⟩
  have hH_trans : MulAction.IsPretransitive (cyclicShuffleGroup k n) (Fin (k * n)) := by
    refine ⟨fun x y ↦ ?_⟩
    have hall : ∀ z : Fin (k * n), z ∈ MulAction.orbit (cyclicShuffleGroup k n) zeroCard := by
      intro z
      rcases eq_or_ne z.val 0 with hz0 | hz0
      · have : z = zeroCard := Fin.ext hz0
        rw [this]
        exact MulAction.mem_orbit_self zeroCard
      · obtain ⟨s, hs⟩ := hS_orbit z hz0
        dsimp only at hs
        have heq : MulAction.orbit (cyclicShuffleGroup k n) zeroCard =
            MulAction.orbit (cyclicShuffleGroup k n) oneCard :=
          (MulAction.orbit_eq_iff.mpr h1_in_H_orbit).symm
        rw [heq]
        exact ⟨s.1, hs⟩
    obtain ⟨gx, hgx⟩ := hall x
    obtain ⟨gy, hgy⟩ := hall y
    dsimp only at hgx hgy
    exact ⟨gy * gx⁻¹, by rw [mul_smul, ← hgx, inv_smul_smul, hgy]⟩
  have hS_trans :
      MulAction.IsPretransitive S
        (SubMulAction.ofStabilizer (cyclicShuffleGroup k n) zeroCard) := by
    refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
    have hx0 : x.val ≠ 0 := fun h ↦ hx (Fin.ext h)
    have hy0 : y.val ≠ 0 := fun h ↦ hy (Fin.ext h)
    obtain ⟨sx, hsx⟩ := hS_orbit x hx0
    obtain ⟨sy, hsy⟩ := hS_orbit y hy0
    dsimp only at hsx hsy
    refine ⟨sy * sx⁻¹, Subtype.ext ?_⟩
    change (sy * sx⁻¹) • x = y
    rw [mul_smul, ← hsx, inv_smul_smul, hsy]
  have hS_one :
      MulAction.IsMultiplyPretransitive S
        (SubMulAction.ofStabilizer (cyclicShuffleGroup k n) zeroCard) 1 :=
    MulAction.is_one_pretransitive_iff.mpr hS_trans
  exact (SubMulAction.ofStabilizer.isMultiplyPretransitive (G := cyclicShuffleGroup k n)
    (α := Fin (k * n)) (n := 1) (a := zeroCard)).mpr hS_one

/-- Subgroup-stabilizer form of `two_pretransitive_of_orbit_nonzero_piles` for subgroups of
`MulAction.stabilizer (cyclicShuffleGroup k n) 0`. -/
theorem two_pretransitive_of_stabilizer_orbit_nonzero_piles {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    {L : Subgroup (cyclicShuffleGroup k n)}
    (hL : L ≤ MulAction.stabilizer (cyclicShuffleGroup k n)
      (⟨0, Nat.mul_pos (by omega) hn⟩ : Fin (k * n)))
    (horbit : ∀ x : Fin (k * n), (digitResidualEquiv k n x).1.val ≠ 0 →
      x ∈ MulAction.orbit L ⟨1, by nlinarith⟩) :
    MulAction.IsMultiplyPretransitive (cyclicShuffleGroup k n) (Fin (k * n)) 2 := by
  let L' : Subgroup (Equiv.Perm (Fin (k * n))) := L.map (cyclicShuffleGroup k n).subtype
  refine two_pretransitive_of_orbit_nonzero_piles hk hn (L := L')
    (Subgroup.map_subtype_le L) ?_ ?_
  · rintro g ⟨⟨g', hg'⟩, hg'L, rfl⟩
    exact MulAction.mem_stabilizer_iff.mp (hL hg'L)
  · intro x hx
    obtain ⟨⟨⟨g', hg'⟩, hg'L⟩, hg⟩ := horbit x hx
    exact ⟨⟨g', ⟨⟨g', hg'⟩, hg'L, rfl⟩⟩, hg⟩

/-! ### 2. Backward block propagation (Lemma 4.3) -/

/-- Inverse shuffle action `(shufflePerm k n).symm` in `wordResidualEquiv` coordinates. -/
theorem shufflePerm_symm_apply_wordResidual (k n : ℕ)
    (w : Fin (residualDepth k n) → Fin k) (X : Fin (residualPart k n)) :
    (shufflePerm k n).symm ((wordResidualEquiv k n).symm (w, X)) =
      (wordResidualEquiv k n).symm
        (Fin.cons
          ⟨((w (Fin.last (residualExp k n))).val * residualPart k n + X.val) % k,
            Nat.mod_lt _ (Nat.zero_lt_of_lt (w (Fin.last (residualExp k n))).isLt)⟩
          (Fin.init w),
          ⟨((w (Fin.last (residualExp k n))).val * residualPart k n + X.val) / k,
            Nat.div_lt_of_lt_mul (by
              have hz := (w (Fin.last (residualExp k n))).isLt
              calc
                (w (Fin.last (residualExp k n))).val * residualPart k n + X.val
                  < ((w (Fin.last (residualExp k n))).val + 1) * residualPart k n := by
                    rw [Nat.succ_mul]; exact Nat.add_lt_add_left X.isLt _
                _ ≤ k * residualPart k n :=
                    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hz))⟩) :=
  shufflePerm_inv_wordResidual k n w X

/-- Every arc `u → v` in `digitDigraph k (residualPart k n)` yields a residual coordinate
`X : Fin (residualPart k n)` whose backward shuffle step from `u` lands in pile `v`. -/
theorem digitDigraph_exists_backward_step {k n : ℕ} (hk : 1 ≤ k) (u v : DigitVertex k)
    (hadj : (digitDigraph k (residualPart k n)).Adj u v) :
    ∃ X : Fin (residualPart k n),
      (u.1.val * residualPart k n + X.val) % k = v.1.val := by
  have : NeZero k := ⟨by omega⟩
  obtain ⟨j, hj, hv⟩ := (digitDigraph_adj u v).mp hadj
  refine ⟨⟨j, hj⟩, ?_⟩
  have hcast : ((u.1.val * residualPart k n + j : ℕ) : ZMod k) = v.1 := by
    push_cast
    rw [ZMod.natCast_zmod_val, hv, mul_comm]
  have hval := congrArg ZMod.val hcast
  rwa [ZMod.val_natCast] at hval

/-- Single backward shuffle step shifting an arc `u → v` of `digitDigraph k (residualPart k n)`
into the leading pile coordinate of a block word. -/
theorem backward_block_step {k n : ℕ} (hk : 2 ≤ k) (u v : DigitVertex k)
    (hadj : (digitDigraph k (residualPart k n)).Adj u v)
    (w : Fin (residualDepth k n) → Fin k)
    (hlast : w (Fin.last (residualExp k n)) = digitVertexToFin (by omega) u) :
    ∃ X : Fin (residualPart k n), ∃ X' : Fin (residualPart k n),
      (shufflePerm k n)⁻¹ ((wordResidualEquiv k n).symm (w, X)) =
        (wordResidualEquiv k n).symm
          (Fin.cons (digitVertexToFin (by omega) v) (Fin.init w), X') := by
  obtain ⟨X, hX⟩ := digitDigraph_exists_backward_step (by omega) u v hadj
  let X' : Fin (residualPart k n) :=
    ⟨((w (Fin.last (residualExp k n))).val * residualPart k n + X.val) / k,
      Nat.div_lt_of_lt_mul (by
        have hz := (w (Fin.last (residualExp k n))).isLt
        calc
          (w (Fin.last (residualExp k n))).val * residualPart k n + X.val
            < ((w (Fin.last (residualExp k n))).val + 1) * residualPart k n := by
              rw [Nat.succ_mul]; exact Nat.add_lt_add_left X.isLt _
          _ ≤ k * residualPart k n :=
              Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hz))⟩
  refine ⟨X, X', ?_⟩
  rw [shufflePerm_inv_wordResidual]
  congr 1
  refine Prod.ext ?_ rfl
  funext i
  refine Fin.cases ?_ (fun j ↦ rfl) i
  ext
  simpa [hlast] using hX

/-- **Lemma 4.3**:
If `shufflePerm k n ∈ L`, `L` has residual unit gates at every nonzero pile, `u, v` are nonzero
block words with `(digitDigraph k (residualPart k n)).Adj (u i) (v i)` for all `i`, and `L` fills
block `u` in `MulAction.orbit L x₀`, then `L` fills block `v` in `MulAction.orbit L x₀`. -/
theorem orbit_block_of_adj {k n : ℕ} (hk : 2 ≤ k) {L : Subgroup (Equiv.Perm (Fin (k * n)))}
    (hσ : shufflePerm k n ∈ L)
    (hgate : ∀ a : Fin k, a.val ≠ 0 → HasResidualUnitGate k n L a) (x₀ : Fin (k * n))
    (u v : Fin (residualDepth k n) → DigitVertex k)
    (hadj : ∀ i, (digitDigraph k (residualPart k n)).Adj (u i) (v i))
    (hfilled : ∀ X : Fin (residualPart k n),
      (wordResidualEquiv k n).symm (fun i ↦ digitVertexToFin (by omega) (u i), X) ∈
        MulAction.orbit L x₀) :
    ∀ X : Fin (residualPart k n),
      (wordResidualEquiv k n).symm (fun i ↦ digitVertexToFin (by omega) (v i), X) ∈
        MulAction.orbit L x₀ := by
  let s : ℕ := residualExp k n
  let d : ℕ := residualDepth k n
  have hd_eq : d = s + 1 := rfl
  let stepWord : ℕ → Fin d → Fin k := fun r i ↦
    if hr : i.val < r then
      digitVertexToFin (by omega) (v ⟨d - r + i.val, by omega⟩)
    else
      digitVertexToFin (by omega) (u ⟨i.val - r, by omega⟩)
  have hsw_lt : ∀ (r : ℕ) (i : Fin d) (hi : i.val < r),
      stepWord r i = digitVertexToFin (by omega) (v ⟨d - r + i.val, by omega⟩) :=
    fun r i hi ↦ by dsimp only [stepWord]; split_ifs; rfl
  have hsw_ge : ∀ (r : ℕ) (i : Fin d) (hi : ¬ i.val < r),
      stepWord r i = digitVertexToFin (by omega) (u ⟨i.val - r, by omega⟩) :=
    fun r i hi ↦ by dsimp only [stepWord]; split_ifs; rfl
  have hstep : ∀ r ≤ d, ∀ X : Fin (residualPart k n),
      (wordResidualEquiv k n).symm (stepWord r, X) ∈ MulAction.orbit L x₀ := by
    intro r
    induction r with
    | zero =>
      intro _ X
      have h0 : stepWord 0 = fun i ↦ digitVertexToFin (by omega) (u i) := by
        funext i
        rw [hsw_ge 0 i (Nat.not_lt_zero _)]
        simp
      rw [h0]
      exact hfilled X
    | succ r ih =>
      intro hrd X
      have hr_lt : r < d := by omega
      have hprev := ih (Nat.le_of_lt hr_lt)
      let idx : Fin d := ⟨s - r, by rw [hd_eq]; omega⟩
      have hlast : stepWord r (Fin.last s) = digitVertexToFin (by omega) (u idx) := by
        rw [hsw_ge r (Fin.last s) (by rw [Fin.val_last]; rw [hd_eq] at hr_lt; omega)]
        congr 2
      obtain ⟨X₀, X', hmove⟩ := backward_block_step hk (u idx) (v idx) (hadj idx)
        (stepWord r) hlast
      have hcons : Fin.cons (digitVertexToFin (by omega) (v idx)) (Fin.init (stepWord r)) =
          stepWord (r + 1) := by
        funext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · rw [Fin.cons_zero, hsw_lt (r + 1) 0 (by simp)]
          congr 2; exact Fin.ext (by simp [idx, hd_eq])
        · change (Fin.init (stepWord r)) j = stepWord (r + 1) j.succ
          dsimp only [Fin.init]
          by_cases hj : j.val < r
          · have hj' : j.castSucc.val < r := by simpa using hj
            have hj1 : j.succ.val < r + 1 := by simp; omega
            rw [hsw_lt r j.castSucc hj', hsw_lt (r + 1) j.succ hj1]
            congr 2; exact Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
          · have hj' : ¬ j.castSucc.val < r := by simpa using hj
            have hj1 : ¬ j.succ.val < r + 1 := by simp; omega
            rw [hsw_ge r j.castSucc hj', hsw_ge (r + 1) j.succ hj1]
            congr 2; exact Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
      have hin : (wordResidualEquiv k n).symm (stepWord (r + 1), X') ∈ MulAction.orbit L x₀ := by
        rw [← hcons, ← hmove]
        change ((⟨shufflePerm k n, hσ⟩ : L)⁻¹) • (wordResidualEquiv k n).symm (stepWord r, X₀) ∈
          MulAction.orbit L x₀
        exact smul_mem_orbit _ (hprev X₀)
      have hhead_ne : (stepWord (r + 1) 0).val ≠ 0 := by
        rw [hsw_lt (r + 1) 0 (by simp)]
        exact digitVertexToFin_ne_zero (by omega) _
      exact orbit_wordResidual_of_hasResidualUnitGate (stepWord (r + 1))
        (hgate _ hhead_ne) X' x₀ hin X
  have hd : stepWord d = fun i ↦ digitVertexToFin (by omega) (v i) := by
    funext i
    rw [hsw_lt d i i.isLt]
    congr 2; exact Fin.ext (by simp)
  intro X
  rw [← hd]
  exact hstep d le_rfl X

/-! ### 3. Block propagation from full residual unit gates (Proposition 4.4) -/

private lemma orbit_one_block_of_hasResidualUnitGate {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (ht : 1 < residualPart k n) {L : Subgroup (Equiv.Perm (Fin (k * n)))}
    (hσ : shufflePerm k n ∈ L) (hgate : ∀ a : Fin k, a.val ≠ 0 → HasResidualUnitGate k n L a) :
    ∀ X : Fin (residualPart k n),
      (wordResidualEquiv k n).symm
        (fun _ ↦ digitVertexToFin (by omega) (oneVertex hk), X) ∈
        MulAction.orbit L ⟨1, by nlinarith⟩ := by
  have hkn1 : 1 < k * n := by nlinarith
  let oneCard : Fin (k * n) := ⟨1, hkn1⟩
  let s : ℕ := residualExp k n
  let d : ℕ := residualDepth k n
  let prefixOnes : ℕ → Fin d → Fin k := fun r i ↦
    if i.val ≤ r then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hpo_le : ∀ r (i : Fin d), i.val ≤ r → prefixOnes r i = ⟨1, by omega⟩ :=
    fun r i hi ↦ by dsimp only [prefixOnes]; split_ifs; rfl
  have hpo_gt : ∀ r (i : Fin d), ¬ i.val ≤ r → prefixOnes r i = ⟨0, by omega⟩ :=
    fun r i hi ↦ by dsimp only [prefixOnes]; split_ifs; rfl
  have hseed : (wordResidualEquiv k n).symm (prefixOnes 0, ⟨0, by omega⟩) ∈
      MulAction.orbit L oneCard := by
    have hinv_eq : (shufflePerm k n)⁻¹ oneCard =
        (wordResidualEquiv k n).symm (prefixOnes 0, ⟨0, by omega⟩) := by
      ext
      rw [val_shufflePerm_inv_apply, val_wordResidualEquiv_symm]
      have hw0 : prefixOnes 0 = Fin.cons ⟨1, by omega⟩ (fun _ : Fin s ↦ ⟨0, by omega⟩) := by
        funext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [prefixOnes]
      rw [hw0, val_baseWordEquiv_symm_cons]
      have hzero : ((baseWordEquiv k s).symm (fun _ : Fin s ↦ ⟨0, by omega⟩)).val = 0 := by
        induction s with
        | zero =>
          have hlt : ((baseWordEquiv k 0).symm (fun _ ↦ ⟨0, by omega⟩)).val < 1 :=
            ((baseWordEquiv k 0).symm _).isLt.trans_eq (Nat.pow_zero k)
          omega
        | succ m ih =>
          have hcons : (fun _ : Fin (m + 1) ↦ (⟨0, by omega⟩ : Fin k)) =
              Fin.cons ⟨0, by omega⟩ (fun _ : Fin m ↦ ⟨0, by omega⟩) := by
            funext j; refine Fin.cases rfl (fun _ ↦ rfl) j
          rw [hcons, val_baseWordEquiv_symm_cons, ih]
          simp
      rw [hzero]
      dsimp [oneCard]
      simp only [Nat.mod_eq_of_lt (by omega : 1 < k), Nat.div_eq_of_lt (by omega : 1 < k),
        Nat.one_mul, Nat.add_zero, pow_residualExp_mul_residualPart]
    rw [← hinv_eq]
    change ((⟨shufflePerm k n, hσ⟩ : L)⁻¹) • oneCard ∈ MulAction.orbit L oneCard
    exact smul_mem_orbit _ (MulAction.mem_orbit_self oneCard)
  have hrec : ∀ r ≤ s, ∀ X : Fin (residualPart k n),
      (wordResidualEquiv k n).symm (prefixOnes r, X) ∈ MulAction.orbit L oneCard := by
    intro r
    induction r with
    | zero =>
      intro _ X
      have hhead : (prefixOnes 0 0).val ≠ 0 := by simp [prefixOnes]
      exact orbit_wordResidual_of_hasResidualUnitGate (prefixOnes 0) (hgate _ hhead)
        ⟨0, by omega⟩ oneCard hseed X
    | succ r ih =>
      intro hrs X
      have hprev := ih (Nat.le_of_lt hrs) ⟨1, ht⟩
      have hmove : (shufflePerm k n)⁻¹ ((wordResidualEquiv k n).symm (prefixOnes r, ⟨1, ht⟩)) =
          (wordResidualEquiv k n).symm (prefixOnes (r + 1), ⟨1 / k, Nat.div_lt_of_lt_mul (by
            have : 1 < k * residualPart k n := by nlinarith
            omega)⟩) := by
        rw [shufflePerm_inv_wordResidual]
        have hnot : ¬ (Fin.last s).val ≤ r := by rw [Fin.val_last]; omega
        have hlast : prefixOnes r (Fin.last s) = ⟨0, by omega⟩ := hpo_gt r (Fin.last s) hnot
        congr 1
        refine Prod.ext ?_ (Fin.ext ?_)
        · funext i
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · dsimp only
            rw [Fin.cons_zero, hpo_le (r + 1) 0 (by simp)]
            ext
            dsimp only
            rw [hlast]
            simp [Nat.mod_eq_of_lt (by omega : 1 < k)]
          · change (Fin.init (prefixOnes r)) j = prefixOnes (r + 1) j.succ
            dsimp only [Fin.init]
            have hiff : j.castSucc.val ≤ r ↔ j.succ.val ≤ r + 1 := by simp
            by_cases hj : j.castSucc.val ≤ r
            · rw [hpo_le r j.castSucc hj, hpo_le (r + 1) j.succ (hiff.mp hj)]
            · rw [hpo_gt r j.castSucc hj, hpo_gt (r + 1) j.succ (mt hiff.mpr hj)]
        · dsimp only
          rw [hlast]
          simp
      have hin : (wordResidualEquiv k n).symm
          (prefixOnes (r + 1), ⟨1 / k, Nat.div_lt_of_lt_mul (by nlinarith)⟩) ∈
          MulAction.orbit L oneCard := by
        rw [← hmove]
        change ((⟨shufflePerm k n, hσ⟩ : L)⁻¹) •
          (wordResidualEquiv k n).symm (prefixOnes r, ⟨1, ht⟩) ∈ MulAction.orbit L oneCard
        exact smul_mem_orbit _ hprev
      have hhead : (prefixOnes (r + 1) 0).val ≠ 0 := by
        rw [hpo_le (r + 1) 0 (by simp)]
        simp
      exact orbit_wordResidual_of_hasResidualUnitGate (prefixOnes (r + 1)) (hgate _ hhead) _
        oneCard hin X
  have hs_all : prefixOnes s = fun _ ↦ digitVertexToFin (by omega) (oneVertex hk) := by
    funext i
    rw [hpo_le s i (Nat.le_of_lt_succ i.isLt), digitVertexToFin_oneVertex hk]
  intro X
  rw [← hs_all]
  exact hrec s le_rfl X

private lemma orbit_all_nonzero_block_of_hasResidualUnitGate {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (ht : 1 < residualPart k n) {L : Subgroup (Equiv.Perm (Fin (k * n)))}
    (hσ : shufflePerm k n ∈ L) (hgate : ∀ a : Fin k, a.val ≠ 0 → HasResidualUnitGate k n L a)
    (z : Fin (residualDepth k n) → DigitVertex k) :
    ∀ X : Fin (residualPart k n),
      (wordResidualEquiv k n).symm (fun i ↦ digitVertexToFin (by omega) (z i), X) ∈
        MulAction.orbit L ⟨1, by nlinarith⟩ := by
  obtain ⟨E, hE⟩ := exists_common_length_seq_from_one (k := k) (t := residualPart k n) hk ht
  choose γ hγ0 hγE _ hγadj using fun i : Fin (residualDepth k n) ↦ hE (z i)
  have hrec : ∀ r ≤ E, ∀ X : Fin (residualPart k n),
      (wordResidualEquiv k n).symm (fun i ↦ digitVertexToFin (by omega) (γ i r), X) ∈
        MulAction.orbit L ⟨1, by nlinarith⟩ := by
    intro r
    induction r with
    | zero =>
      intro _ X
      have h0 : (fun i ↦ digitVertexToFin (by omega) (γ i 0)) =
          fun _ ↦ digitVertexToFin (by omega) (oneVertex hk) := by
        funext i; rw [hγ0 i]
      rw [h0]
      exact orbit_one_block_of_hasResidualUnitGate hk hn ht hσ hgate X
    | succ r ih =>
      intro hrE X
      exact orbit_block_of_adj hk hσ hgate _ (fun i ↦ γ i r) (fun i ↦ γ i (r + 1))
        (fun i ↦ hγadj i r (by omega)) (ih (Nat.le_of_lt hrE)) X
  intro X
  have heq : (fun i ↦ digitVertexToFin (by omega) (γ i E)) =
      fun i ↦ digitVertexToFin (by omega) (z i) := by
    funext i; rw [hγE i]
  simpa [heq] using hrec E le_rfl X

private lemma exists_forward_digit_of_lt {k t : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t) (q : Fin k) :
    ∃ X : Fin t, ∃ u : Fin k, u.val ≠ 0 ∧ (k * X.val + u.val) / t = q.val := by
  let m : ℕ := if k ∣ q.val * t then q.val * t + 1 else q.val * t
  have hm_ge : q.val * t ≤ m := by
    dsimp [m]; split_ifs <;> omega
  have hm_lt : m < (q.val + 1) * t := by
    dsimp [m]
    split_ifs
    · calc q.val * t + 1 < q.val * t + t := by omega
        _ = (q.val + 1) * t := (Nat.succ_mul q.val t).symm
    · calc q.val * t < q.val * t + t := by omega
        _ = (q.val + 1) * t := (Nat.succ_mul q.val t).symm
  have hm_lt_kt : m < k * t :=
    lt_of_lt_of_le hm_lt (Nat.mul_le_mul_right t (Nat.succ_le_of_lt q.isLt))
  have hm_ndvd : ¬ k ∣ m := by
    dsimp [m]
    split_ifs with hdvd
    · intro hdvd1
      have h1 : k ∣ 1 := (Nat.dvd_add_right hdvd).mp hdvd1
      have hle := Nat.le_of_dvd Nat.one_pos h1
      omega
    · exact hdvd
  let X : Fin t := ⟨m / k, Nat.div_lt_of_lt_mul hm_lt_kt⟩
  let u : Fin k := ⟨m % k, Nat.mod_lt m (by omega)⟩
  have hu_ne : u.val ≠ 0 := fun h0 ↦ hm_ndvd (Nat.dvd_of_mod_eq_zero h0)
  have hsum : k * X.val + u.val = m := Nat.div_add_mod m k
  have hdiv : m / t = q.val := by
    have ht_pos : 0 < t := by omega
    have hmul_le : q.val * t ≤ m := hm_ge
    have hm_sub : m - q.val * t < t := by
      have : (q.val + 1) * t = q.val * t + t := Nat.succ_mul q.val t
      omega
    have h := Nat.add_mul_div_right (m - q.val * t) q.val ht_pos
    rw [Nat.sub_add_cancel hmul_le, Nat.div_eq_of_lt hm_sub, Nat.zero_add] at h
    exact h
  exact ⟨X, u, hu_ne, hsum.symm ▸ hdiv⟩

private lemma orbit_active_block_of_hasResidualUnitGate {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (ht : 1 < residualPart k n) {L : Subgroup (Equiv.Perm (Fin (k * n)))}
    (hσ : shufflePerm k n ∈ L) (hgate : ∀ a : Fin k, a.val ≠ 0 → HasResidualUnitGate k n L a)
    (w : Fin (residualDepth k n) → Fin k) (hw0 : (w 0).val ≠ 0) :
    ∀ X : Fin (residualPart k n),
      (wordResidualEquiv k n).symm (w, X) ∈
        MulAction.orbit L ⟨1, by nlinarith⟩ := by
  have hkn1 : 1 < k * n := by nlinarith
  let oneCard : Fin (k * n) := ⟨1, hkn1⟩
  let s : ℕ := residualExp k n
  let d : ℕ := residualDepth k n
  have hd_eq : d = s + 1 := rfl
  let t : ℕ := residualPart k n
  choose Xstep ufin hu_ne hstep_div using
    fun i : Fin d ↦ exists_forward_digit_of_lt hk ht (w i)
  let uvert : Fin d → DigitVertex k := fun i ↦
    digitVertexOfNat (ufin i).val (Nat.pos_of_ne_zero (hu_ne i)) (ufin i).isLt
  have huvert_fin : ∀ i, digitVertexToFin (by omega) (uvert i) = ufin i := by
    intro i; ext; rw [val_digitVertexToFin, val_digitVertexOfNat]
  let block : ℕ → Fin d → Fin k := fun r i ↦
    if hr : i.val + r < d then ufin ⟨i.val + r, hr⟩
    else if hr2 : i.val + r - d < d then w ⟨i.val + r - d, hr2⟩
    else w 0
  have hblk_lt : ∀ r (i : Fin d) (hr : i.val + r < d),
      block r i = ufin ⟨i.val + r, hr⟩ :=
    fun r i hr ↦ by dsimp only [block]; split_ifs; rfl
  have hblk_ge : ∀ r (i : Fin d) (hr : ¬ i.val + r < d) (hr2 : i.val + r - d < d),
      block r i = w ⟨i.val + r - d, hr2⟩ :=
    fun r i hr hr2 ↦ by dsimp only [block]; split_ifs; rfl
  have hstep : ∀ r ≤ d, ∀ X : Fin t,
      (wordResidualEquiv k n).symm (block r, X) ∈ MulAction.orbit L oneCard := by
    intro r
    induction r with
    | zero =>
      intro _ X
      have h0 : block 0 = fun i ↦ digitVertexToFin (by omega) (uvert i) := by
        funext i
        rw [hblk_lt 0 i (by simp), huvert_fin]
        rfl
      rw [h0]
      exact orbit_all_nonzero_block_of_hasResidualUnitGate hk hn ht hσ hgate uvert X
    | succ r ih =>
      intro hrd X
      have hr_lt : r < d := by omega
      have hprev := ih (Nat.le_of_lt hr_lt) (Xstep ⟨r, hr_lt⟩)
      let Xr := Xstep ⟨r, hr_lt⟩
      have hbr0 : block r 0 = ufin ⟨r, hr_lt⟩ := by
        rw [hblk_lt r 0 (by simpa using hr_lt)]
        congr 1; exact Fin.ext (by simp)
      have hfwd := shufflePerm_wordResidual k n (block r) Xr
      have hq_eq : (⟨(k * Xr.val + (block r 0).val) / t,
          Nat.div_lt_of_lt_mul (by
            calc k * Xr.val + (block r 0).val < k * Xr.val + k :=
                Nat.add_lt_add_left (block r 0).isLt _
              _ = k * (Xr.val + 1) := (Nat.mul_succ k Xr.val).symm
              _ ≤ k * t := Nat.mul_le_mul_left k (Nat.succ_le_of_lt Xr.isLt)
              _ = t * k := Nat.mul_comm k t)⟩ : Fin k) = w ⟨r, hr_lt⟩ := by
        ext; dsimp only; rw [hbr0]; exact hstep_div ⟨r, hr_lt⟩
      have hsnoc : Fin.snoc (α := fun _ ↦ Fin k) (Fin.tail (block r)) (w ⟨r, hr_lt⟩) =
          block (r + 1) := by
        funext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · rw [Fin.snoc_last, hblk_ge (r + 1) (Fin.last s)
            (by rw [Fin.val_last, hd_eq]; omega) (by rw [Fin.val_last, hd_eq]; omega)]
          congr 1; exact Fin.ext (by simp only [Fin.val_last]; rw [hd_eq]; omega)
        · rw [Fin.snoc_castSucc]
          dsimp only [Fin.tail]
          have hiff : j.succ.val + r < d ↔ j.castSucc.val + (r + 1) < d := by
            simp only [Fin.val_succ, Fin.val_castSucc]; omega
          by_cases hj : j.succ.val + r < d
          · rw [hblk_lt r j.succ hj, hblk_lt (r + 1) j.castSucc (hiff.mp hj)]
            congr 1; exact Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
          · have h2a : j.succ.val + r - d < d := by
              have hjlt := j.isLt
              simp only [Fin.val_succ]; rw [hd_eq] at *; omega
            have h2b : j.castSucc.val + (r + 1) - d < d := by
              have hjlt := j.isLt
              simp only [Fin.val_castSucc]; rw [hd_eq] at *; omega
            rw [hblk_ge r j.succ hj h2a, hblk_ge (r + 1) j.castSucc (mt hiff.mpr hj) h2b]
            congr 1; exact Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
      rw [hq_eq, hsnoc] at hfwd
      let R : Fin (residualPart k n) :=
        ⟨(k * Xr.val + (block r 0).val) % residualPart k n,
          Nat.mod_lt _ (Nat.zero_lt_of_lt Xr.isLt)⟩
      have hin : (wordResidualEquiv k n).symm (block (r + 1), R) ∈ MulAction.orbit L oneCard := by
        rw [← hfwd]
        change (⟨shufflePerm k n, hσ⟩ : L) •
          (wordResidualEquiv k n).symm (block r, Xr) ∈ MulAction.orbit L oneCard
        exact smul_mem_orbit _ hprev
      have hhead_ne : (block (r + 1) 0).val ≠ 0 := by
        by_cases hlt : (0 : Fin d).val + (r + 1) < d
        · rw [hblk_lt (r + 1) 0 hlt]
          exact hu_ne _
        · have hlt2 : (0 : Fin d).val + (r + 1) - d < d := by
            simp only [Fin.val_zero, Nat.zero_add]; rw [hd_eq] at *; omega
          rw [hblk_ge (r + 1) 0 hlt hlt2]
          have hidx0 : (⟨(0 : Fin d).val + (r + 1) - d, hlt2⟩ : Fin d) = 0 := by
            ext; simp only [Fin.val_zero, Nat.zero_add] at *; rw [hd_eq] at *; omega
          rw [hidx0]
          exact hw0
      exact orbit_wordResidual_of_hasResidualUnitGate (block (r + 1))
        (hgate _ hhead_ne) _ oneCard hin X
  have hd : block d = w := by
    funext i
    rw [hblk_ge d i (by omega) (by simp)]
    congr 1; exact Fin.ext (by simp)
  intro X
  rw [← hd]
  exact hstep d le_rfl X

/-- **Proposition 4.4**:
If `2 ≤ k`, `1 ≤ n`, `1 < residualPart k n`, and every nonzero pile `a : Fin k` admits a residual
unit gate in `cyclicShuffleGroup k n` (fixing `0`), then `cyclicShuffleGroup k n` is
2-transitive on `Fin (k * n)`. -/
theorem two_pretransitive_of_hasResidualUnitGate {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (ht : 1 < residualPart k n)
    (hgate : ∀ a : Fin k, a.val ≠ 0 → HasResidualUnitGate k n (cyclicShuffleGroup k n) a) :
    MulAction.IsMultiplyPretransitive (cyclicShuffleGroup k n) (Fin (k * n)) 2 := by
  have hkn0 : 0 < k * n := Nat.mul_pos (by omega) hn
  let zeroCard : Fin (k * n) := ⟨0, hkn0⟩
  let L : Subgroup (Equiv.Perm (Fin (k * n))) :=
    cyclicShuffleGroup k n ⊓ MulAction.stabilizer (Equiv.Perm (Fin (k * n))) zeroCard
  have hL_sub : L ≤ cyclicShuffleGroup k n := inf_le_left
  have hL_fix : ∀ g ∈ L, g zeroCard = zeroCard :=
    fun _ hg ↦ MulAction.mem_stabilizer_iff.mp hg.2
  have hσ_L : shufflePerm k n ∈ L :=
    ⟨shufflePerm_mem_cyclicShuffleGroup k n,
      MulAction.mem_stabilizer_iff.mpr (shufflePerm_zero (by omega) hn)⟩
  have hgate_L : ∀ a : Fin k, a.val ≠ 0 → HasResidualUnitGate k n L a := by
    intro a ha
    obtain ⟨hkn, g, hgH, hg0, sign, hact⟩ := hgate a ha
    exact ⟨hkn, g, ⟨hgH, MulAction.mem_stabilizer_iff.mpr hg0⟩, hg0, sign, hact⟩
  refine two_pretransitive_of_orbit_nonzero_piles hk hn hL_sub hL_fix ?_
  intro x hx
  obtain ⟨⟨w, X⟩, hwx⟩ := (wordResidualEquiv k n).symm.surjective x
  have hw0 : (w 0).val ≠ 0 := by
    have h0 : ((wordResidualEquiv k n x).1 0).val ≠ 0 := by
      rw [val_wordResidualEquiv_zero, ← val_fst_digitResidualEquiv k n x]
      exact hx
    rw [← hwx, Equiv.apply_symm_apply] at h0
    exact h0
  rw [← hwx]
  exact orbit_active_block_of_hasResidualUnitGate hk hn ht hσ_L hgate_L w hw0 X

/-- Subgroup-generalized form of `two_pretransitive_of_hasResidualUnitGate` for any subgroup
`L ≤ cyclicShuffleGroup k n` carrying residual unit gates at all nonzero piles. -/
theorem two_pretransitive_of_subgroup_hasResidualUnitGate {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (ht : 1 < residualPart k n) {L : Subgroup (Equiv.Perm (Fin (k * n)))}
    (hL : L ≤ cyclicShuffleGroup k n)
    (hgate : ∀ a : Fin k, a.val ≠ 0 → HasResidualUnitGate k n L a) :
    MulAction.IsMultiplyPretransitive (cyclicShuffleGroup k n) (Fin (k * n)) 2 :=
  two_pretransitive_of_hasResidualUnitGate hk hn ht fun a ha ↦ (hgate a ha).mono hL

/-! ### 4. Residual cycle length at least three (Theorem 1.3) -/

private lemma a_prime_ne_zero_of_three_le_residualCycleLength {k t : ℕ} (hk : 3 ≤ k)
    (hlam : 3 ≤ residualCycleLength k t) (a : Fin k) (ha0 : a.val ≠ 0)
    (har0 : (a.val + t % k) % k = 0) :
    (a.val + k - t % k) % k ≠ 0 := by
  intro hdvd0
  have hndvd : ¬ k ∣ t := by
    intro hdvd
    have hgcd : Nat.gcd k t = k := Nat.gcd_eq_left hdvd
    have h1 : residualCycleLength k t = 1 := by
      rw [residualCycleLength_def, hgcd, Nat.div_self (by omega)]
    omega
  set r := t % k
  have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero fun hr0 ↦ hndvd (Nat.dvd_of_mod_eq_zero hr0)
  have hr_lt : r < k := Nat.mod_lt t (by omega)
  have har_eq : a.val + r = k := by
    have ha_pos : 0 < a.val := Nat.pos_of_ne_zero ha0
    have hdvd_ar : k ∣ a.val + r := Nat.dvd_of_mod_eq_zero har0
    obtain ⟨m, hm⟩ := hdvd_ar
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hm; omega
    have hsum_lt : a.val + r < 2 * k := by omega
    have hm_lt : m < 2 := by nlinarith
    have hm1 : m = 1 := by omega
    rw [hm1, Nat.mul_one] at hm
    exact hm
  have hdvd_2r : k ∣ 2 * r := by
    have hdvd_sub : k ∣ a.val + k - r := Nat.dvd_of_mod_eq_zero hdvd0
    have heq : a.val + k - r + 2 * r = 2 * k := by omega
    have hdvd_sum : k ∣ a.val + k - r + 2 * r := heq ▸ dvd_mul_left k 2
    exact (Nat.dvd_add_right hdvd_sub).mp hdvd_sum
  have hdvd_2t : k ∣ 2 * t := by
    have hdivmod : k * (t / k) + r = t := Nat.div_add_mod t k
    have heq : 2 * t = k * (2 * (t / k)) + 2 * r := by linarith
    rw [heq]
    exact dvd_add (dvd_mul_right k _) hdvd_2r
  let g := Nat.gcd k t
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left t (by omega)
  have hcop : Nat.Coprime (residualCycleLength k t) (t / g) := by
    rw [residualCycleLength_def]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  have hmul_k : residualCycleLength k t * g = k := residualCycleLength_mul_gcd k t
  have hmul_t : (t / g) * g = t := Nat.div_mul_cancel (Nat.gcd_dvd_right k t)
  have hdvd_g : residualCycleLength k t * g ∣ 2 * (t / g) * g := by
    rw [hmul_k, Nat.mul_assoc, hmul_t]
    exact hdvd_2t
  have hdvd_red : residualCycleLength k t ∣ 2 * (t / g) :=
    Nat.dvd_of_mul_dvd_mul_right hg_pos hdvd_g
  have hdvd_two : residualCycleLength k t ∣ 2 := hcop.dvd_of_dvd_mul_right hdvd_red
  have hle2 : residualCycleLength k t ≤ 2 := Nat.le_of_dvd (by decide) hdvd_two
  omega

/-- When `3 ≤ k`, `1 ≤ n`, and `3 ≤ residualCycleLength k (residualPart k n)`, every nonzero
pile `a : Fin k` admits a residual unit gate in `cyclicShuffleGroup k n` via `edgeCommutator`. -/
theorem hasResidualUnitGate_of_three_le_residualCycleLength {k n : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n)
    (hlam : 3 ≤ residualCycleLength k (residualPart k n)) (a : Fin k) (ha0 : a.val ≠ 0) :
    HasResidualUnitGate k n (cyclicShuffleGroup k n) a := by
  have hkn0 : 0 < k * n := Nat.mul_pos (by omega) hn
  let t := residualPart k n
  let r := t % k
  by_cases har0 : (a.val + r) % k = 0
  · let a' : Fin k := ⟨(a.val + k - r) % k, Nat.mod_lt _ (by omega)⟩
    have ha'0 : a'.val ≠ 0 :=
      a_prime_ne_zero_of_three_le_residualCycleLength hk hlam a ha0 har0
    have hr_lt : r < k := Nat.mod_lt t (by omega)
    have har' : (a'.val + r) % k = a.val := by
      dsimp only [a']
      rw [Nat.mod_add_mod, show a.val + k - r + r = a.val + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt a.isLt]
    have har'0 : (a'.val + r) % k ≠ 0 := har'.symm ▸ ha0
    have ha_ne_a' : a.val ≠ a'.val := fun h ↦ by
      rw [← h, har0] at har'0
      exact har'0 rfl
    refine ⟨hkn0, edgeCommutator k n a', edgeCommutator_mem_cyclicShuffleGroup k n a',
      edgeCommutator_zero (by omega) hn a' ha'0 har'0, true, fun B X ↦ ?_⟩
    change _ = (digitResidualEquiv k n).symm
      (a, B, ⟨(X.val + 1) % residualPart k n, Nat.mod_lt _ (Nat.zero_lt_of_lt X.isLt)⟩)
    rw [edgeCommutator_apply_cases (by omega) a' a B X]
    split_ifs with h1 h2
    · exact (ha_ne_a' h1).elim
    · rfl
    · exact (h2 har'.symm).elim
  · refine ⟨hkn0, edgeCommutator k n a, edgeCommutator_mem_cyclicShuffleGroup k n a,
      edgeCommutator_zero (by omega) hn a ha0 har0, false, fun B X ↦ ?_⟩
    rw [edgeCommutator_apply_cases (by omega) a a B X]
    simp only [↓reduceIte, Bool.false_eq_true]
    congr 1
    refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_))
    dsimp only
    rw [Nat.add_sub_assoc (Nat.zero_lt_of_lt X.isLt)]

/-- **Theorem 1.3**:
If `3 ≤ k`, `1 ≤ n`, `1 < residualPart k n`, and `3 ≤ residualCycleLength k (residualPart k n)`,
then `cyclicShuffleGroup k n` is 2-transitive on `Fin (k * n)`. -/
theorem two_pretransitive_of_three_le_residualCycleLength {k n : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n)
    (ht : 1 < residualPart k n)
    (hlam : 3 ≤ residualCycleLength k (residualPart k n)) :
    MulAction.IsMultiplyPretransitive (cyclicShuffleGroup k n) (Fin (k * n)) 2 :=
  two_pretransitive_of_hasResidualUnitGate (by omega) hn ht
    (hasResidualUnitGate_of_three_le_residualCycleLength hk hn hlam)

/-- Non-vacuity witness on `(k, n) = (3, 2)`: the cyclic shuffle group `H_{3, 2}` on `6` cards
is 2-transitive via `two_pretransitive_of_three_le_residualCycleLength`. -/
theorem cyclicShuffleGroup_three_two_two_pretransitive :
    MulAction.IsMultiplyPretransitive (cyclicShuffleGroup 3 2) (Fin (3 * 2)) 2 := by
  have hres : residualExp 3 2 = 0 ∧ residualPart 3 2 = 2 :=
    residualExp_eq_and_residualPart_eq_of_eq_pow_mul (by decide) (by decide) (by decide)
  have ht : 1 < residualPart 3 2 := by rw [hres.2]; decide
  have hlam : 3 ≤ residualCycleLength 3 (residualPart 3 2) := by
    rw [hres.2, residualCycleLength_def]
    decide
  exact two_pretransitive_of_three_le_residualCycleLength (by decide) (by decide) ht hlam

/-- Non-vacuity witness on `(k, n) = (3, 6)` (with `residualExp 3 6 = 1`, `residualDepth 3 6 = 2`,
and `residualPart 3 6 = 2`): `H_{3, 6}` on `18` cards is 2-transitive. -/
theorem cyclicShuffleGroup_three_six_two_pretransitive :
    MulAction.IsMultiplyPretransitive (cyclicShuffleGroup 3 6) (Fin (3 * 6)) 2 := by
  have hres : residualExp 3 6 = 1 ∧ residualPart 3 6 = 2 :=
    residualExp_eq_and_residualPart_eq_of_eq_pow_mul (by decide) (by decide) (by decide)
  have ht : 1 < residualPart 3 6 := by rw [hres.2]; decide
  have hlam : 3 ≤ residualCycleLength 3 (residualPart 3 6) := by
    rw [hres.2, residualCycleLength_def]
    decide
  exact two_pretransitive_of_three_le_residualCycleLength (by decide) (by decide) ht hlam

end Papers.arxiv_2608_12526
