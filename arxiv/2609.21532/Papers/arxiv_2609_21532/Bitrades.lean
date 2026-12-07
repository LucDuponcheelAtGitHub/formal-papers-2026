module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel González-Regadera, Raúl M. Falcón,
   María Dolores Frau, "Critical sets of Latin squares based on autoparatopisms",
   arXiv:2609.21532 (v1), https://arxiv.org/abs/2609.21532, DOI:
   https://doi.org/10.1007/s10623-026-01959-y. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2609_21532.Defs

/-!
# Orbit Bitrades, Forced Critical-Set Intersections, and Conjugacy Invariance of $\tau_\Theta(L)$

Formalization of the orbit-bitrade theory, lower bounds on $\Theta$-critical sets, conjugacy
invariance within $\mathrm{Apar}_{(12)}(L)$, and concrete order-`4` and order-`6` examples from
Section 2 of `arXiv:2609.21532v1`, proved under standard Lean axioms inside
`namespace Papers.arxiv_2609_21532`:

- Stabilizer bitrade conditions `SatisfiesBitradeCondA` (`(C1)`--`(C3)`),
  `SatisfiesBitradeCondB` (`(C1')`--`(C2')` with `(C3)`), and `SatisfiesBitradeCond`.
- Self-contained Cavenagh--Falcón orbit-replacement construction (`cellOrbit`,
  `orbitTradePartner`, `orbitTradeSquare`) producing a distinct Latin square in
  $\mathcal{L}(\Theta)$ by replacing a single $\Theta$-orbit of entries.
- Forced intersection of every $\Theta$-critical set with any $\Theta$-orbit satisfying the
  stabilizer bitrade conditions (`exists_mem_entryOrbit_of_condA`,
  `exists_mem_entryOrbit_of_condB`, `exists_mem_entryOrbit_of_satisfiesBitradeCond`).
- Exact evaluation on the order-`4` Latin square `ex210Square` under `ex210Theta`, establishing
  `scsTheta ex210Theta ex210Square = lcsTheta ex210Theta ex210Square = 2`.
- Bitrade orbit count `tauTheta` ($\tau_\Theta(L)$), the lower bound
  `tauTheta Θ L ≤ scsTheta Θ L`, and conjugacy invariance of `tauTheta` within
  `aparSwapSubgroup L`.
- Separation of non-conjugate autoparatopisms `ex213Theta1` and `ex213Theta2` in
  `aparSwapSubgroup latinSquare6_1` via `tauTheta ex213Theta1 latinSquare6_1 = 1` and
  `tauTheta ex213Theta2 latinSquare6_1 = 3`.

## Main declarations

- `Papers.arxiv_2609_21532.SatisfiesBitradeCondA`,
  `Papers.arxiv_2609_21532.SatisfiesBitradeCondB`,
  `Papers.arxiv_2609_21532.SatisfiesBitradeCond`.
- `Papers.arxiv_2609_21532.cellOrbit`, `Papers.arxiv_2609_21532.orbitTradePartner`,
  `Papers.arxiv_2609_21532.orbitTradeSquare`,
  `Papers.arxiv_2609_21532.tripleSet_orbitTradeSquare`,
  `Papers.arxiv_2609_21532.orbitTradeSquare_mem_fixedLatinSquares`,
  `Papers.arxiv_2609_21532.orbitTradeSquare_ne_self`.
- `Papers.arxiv_2609_21532.exists_mem_entryOrbit_of_condA`,
  `Papers.arxiv_2609_21532.exists_mem_entryOrbit_of_condB`,
  `Papers.arxiv_2609_21532.exists_mem_entryOrbit_of_satisfiesBitradeCond`.
- `Papers.arxiv_2609_21532.ex210Theta`, `Papers.arxiv_2609_21532.ex210Square`,
  `Papers.arxiv_2609_21532.scsTheta_ex210`, `Papers.arxiv_2609_21532.lcsTheta_ex210`,
  `Papers.arxiv_2609_21532.scsTheta_ex210_eq_ncard_entryOrbits`.
- `Papers.arxiv_2609_21532.IsBitradeOrbit`, `Papers.arxiv_2609_21532.tauTheta`,
  `Papers.arxiv_2609_21532.tauTheta_le_scsTheta`,
  `Papers.arxiv_2609_21532.tauTheta_eq_of_isConj_aparSwapSubgroup`,
  `Papers.arxiv_2609_21532.tauTheta_eq_of_conj_mem_aparSwapSubgroup`.
- `Papers.arxiv_2609_21532.latinSquare6_1`, `Papers.arxiv_2609_21532.ex213Theta1`,
  `Papers.arxiv_2609_21532.ex213Theta2`, `Papers.arxiv_2609_21532.tauTheta_ex213Theta1`,
  `Papers.arxiv_2609_21532.tauTheta_ex213Theta2`,
  `Papers.arxiv_2609_21532.not_exists_conj_ex213Theta1_ex213Theta2`.

## Source correspondence

`main_arxiv.tex` (`arXiv:2609.21532v1`):
- Theorem 2.9 and Cavenagh--Falcón orbit trade proof (lines 284--300):
  `SatisfiesBitradeCondA`, `SatisfiesBitradeCondB`, `SatisfiesBitradeCond`, `cellOrbit`,
  `orbitTradePartner`, `orbitTradeSquare`, `tripleSet_orbitTradeSquare`,
  `orbitTradeSquare_mem_fixedLatinSquares`, `orbitTradeSquare_ne_self`,
  `exists_mem_entryOrbit_of_condA`, `exists_mem_entryOrbit_of_condB`,
  `exists_mem_entryOrbit_of_satisfiesBitradeCond`.
- Example 2.10 (lines 306--318): `cycle0123`, `ex210Theta`, `ex210Square`,
  `orderOf_ex210Theta`, `ex210Square_mem_fixedLatinSquares`, `ncard_entryOrbits_ex210`,
  `satisfiesBitradeCondB_ex210_000`, `satisfiesBitradeCondB_ex210_pow3_012`,
  `not_satisfiesBitradeCond_ex210_012`, `scsTheta_ex210`, `lcsTheta_ex210`,
  `scsTheta_ex210_eq_ncard_entryOrbits`.
- Corollary 2.11 and Corollary 2.12 (lines 322--336): `IsBitradeOrbit`,
  `exists_satisfiesBitradeCond_iff_forall_of_mem_entryOrbits`, `tauTheta`,
  `tauTheta_le_scsTheta`, `tauTheta_eq_of_conj_mem_aparSwapSubgroup`,
  `tauTheta_eq_of_isConj_aparSwapSubgroup`.
- Example 2.13 (lines 342--387): `cycle2354`, `latinSquare6_1`, `ex213Theta1`,
  `ex213Theta2`, `ex213Theta1_mem_aparSwapSubgroup`, `ex213Theta2_mem_aparSwapSubgroup`,
  `tauTheta_ex213Theta1`, `tauTheta_ex213Theta2`, `not_exists_conj_ex213Theta1_ex213Theta2`,
  `not_isConj_ex213`.

## Formalization Notes

In `arXiv:2609.21532v1` (Example 2.10, line 317, and line 330), the text states
that $\Theta$ and $\Theta^7$ satisfy `(C1')` and `(C2')` on both $(1, 1, 1)$ and $(1, 2, 3)$, and
cites this example as attaining $\tau_\Theta(L) = \mathrm{scs}_\Theta(L)$. On `![0, 1, 2]`
(0-indexed $(1, 2, 3)$), `ex210Theta • ![0, 1, 2] = ![2, 0, 3]` changes both row and column, and
no $k_0$ satisfies the bitrade conditions for `ex210Theta` on that orbit
(`not_satisfiesBitradeCond_ex210_012`, `tauTheta_ex210 : tauTheta ex210Theta ex210Square = 1`).
Replacing `ex210Theta` on the second orbit by its coprime power `ex210Theta ^ 3` (which generates
the same cyclic subgroup and therefore has the same $\Theta$-critical sets and entry orbits)
satisfies `(C1')`, `(C2')`, and `(C3)` at $k_0 = 7$ (`satisfiesBitradeCondB_ex210_pow3_012`),
yielding all main conclusions $\mathrm{scs}_\Theta(L) = \mathrm{lcs}_\Theta(L) = 2$
(`scsTheta_ex210`, `lcsTheta_ex210`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2609_21532

/-! ### Bitrade stabilizer conditions `(C1)`--`(C3)` and `(C1')`--`(C2')` -/

/-- Row-first stabilizer bitrade condition (`(C1)`, `(C2)`, `(C3)`) for a paratopism `Θ`, entry
triple `e`, and exponent `k₀`: `1 ≤ k₀ ≤ o(Θ)`, `Θ` fixes row `e 0` without fixing column `e 1`,
`Θ ^ k₀` fixes column `e 1`, and `Θ ^ (o(Θ) - k₀ + 1)` fixes symbol `e 2`. -/
def SatisfiesBitradeCondA {α : Type*} (Θ : Paratopism α) (e : Fin 3 → α) (k₀ : ℕ) : Prop :=
  1 ≤ k₀ ∧ k₀ ≤ orderOf Θ ∧ Θ ∈ fixRow e \ fixCol e ∧ Θ ^ k₀ ∈ fixCol e ∧
    Θ ^ (orderOf Θ - k₀ + 1) ∈ fixSym e

lemma satisfiesBitradeCondA_def {α : Type*} (Θ : Paratopism α) (e : Fin 3 → α) (k₀ : ℕ) :
    SatisfiesBitradeCondA Θ e k₀ =
      (1 ≤ k₀ ∧ k₀ ≤ orderOf Θ ∧ Θ ∈ fixRow e \ fixCol e ∧ Θ ^ k₀ ∈ fixCol e ∧
        Θ ^ (orderOf Θ - k₀ + 1) ∈ fixSym e) := by rfl

@[simp, grind =]
lemma satisfiesBitradeCondA_iff {α : Type*} {Θ : Paratopism α} {e : Fin 3 → α} {k₀ : ℕ} :
    SatisfiesBitradeCondA Θ e k₀ ↔
      1 ≤ k₀ ∧ k₀ ≤ orderOf Θ ∧ Θ ∈ fixRow e \ fixCol e ∧ Θ ^ k₀ ∈ fixCol e ∧
        Θ ^ (orderOf Θ - k₀ + 1) ∈ fixSym e := by rfl

/-- Column-first stabilizer bitrade condition (`(C1')`, `(C2')`, `(C3)`) for a paratopism `Θ`,
entry triple `e`, and exponent `k₀`: `1 ≤ k₀ ≤ o(Θ)`, `Θ` fixes column `e 1` without fixing row
`e 0`, `Θ ^ k₀` fixes row `e 0`, and `Θ ^ (o(Θ) - k₀ + 1)` fixes symbol `e 2`. -/
def SatisfiesBitradeCondB {α : Type*} (Θ : Paratopism α) (e : Fin 3 → α) (k₀ : ℕ) : Prop :=
  1 ≤ k₀ ∧ k₀ ≤ orderOf Θ ∧ Θ ∈ fixCol e \ fixRow e ∧ Θ ^ k₀ ∈ fixRow e ∧
    Θ ^ (orderOf Θ - k₀ + 1) ∈ fixSym e

lemma satisfiesBitradeCondB_def {α : Type*} (Θ : Paratopism α) (e : Fin 3 → α) (k₀ : ℕ) :
    SatisfiesBitradeCondB Θ e k₀ =
      (1 ≤ k₀ ∧ k₀ ≤ orderOf Θ ∧ Θ ∈ fixCol e \ fixRow e ∧ Θ ^ k₀ ∈ fixRow e ∧
        Θ ^ (orderOf Θ - k₀ + 1) ∈ fixSym e) := by rfl

@[simp, grind =]
lemma satisfiesBitradeCondB_iff {α : Type*} {Θ : Paratopism α} {e : Fin 3 → α} {k₀ : ℕ} :
    SatisfiesBitradeCondB Θ e k₀ ↔
      1 ≤ k₀ ∧ k₀ ≤ orderOf Θ ∧ Θ ∈ fixCol e \ fixRow e ∧ Θ ^ k₀ ∈ fixRow e ∧
        Θ ^ (orderOf Θ - k₀ + 1) ∈ fixSym e := by rfl

/-- Combined stabilizer bitrade predicate asserting that either `SatisfiesBitradeCondA Θ e k₀` or
`SatisfiesBitradeCondB Θ e k₀` holds for some `k₀ : ℕ`. -/
def SatisfiesBitradeCond {α : Type*} (Θ : Paratopism α) (e : Fin 3 → α) : Prop :=
  (∃ k₀, SatisfiesBitradeCondA Θ e k₀) ∨ (∃ k₀, SatisfiesBitradeCondB Θ e k₀)

lemma satisfiesBitradeCond_def {α : Type*} (Θ : Paratopism α) (e : Fin 3 → α) :
    SatisfiesBitradeCond Θ e =
      ((∃ k₀, SatisfiesBitradeCondA Θ e k₀) ∨ (∃ k₀, SatisfiesBitradeCondB Θ e k₀)) := by rfl

@[simp, grind =]
lemma satisfiesBitradeCond_iff {α : Type*} {Θ : Paratopism α} {e : Fin 3 → α} :
    SatisfiesBitradeCond Θ e ↔
      (∃ k₀, SatisfiesBitradeCondA Θ e k₀) ∨ (∃ k₀, SatisfiesBitradeCondB Θ e k₀) := by rfl

private lemma vec_eq_self {α : Type*} (t : Fin 3 → α) : ![t 0, t 1, t 2] = t :=
  finThree_ext rfl rfl rfl

private lemma smul_triple_apply_eq_iff {α : Type*} (Ψ : Paratopism α) (t₁ t₂ : Fin 3 → α)
    (i : Fin 3) :
    (Ψ • t₁) i = (Ψ • t₂) i ↔ t₁ (Ψ.coordPerm i) = t₂ (Ψ.coordPerm i) := by
  rw [Paratopism.smul_triple_apply, Paratopism.smul_triple_apply]
  exact (Ψ.compPerm (Ψ.coordPerm i)).injective.eq_iff

private lemma coordPerm_pow_two {α : Type*} {Θ : Paratopism α} (h2 : Θ.coordPerm 2 = 2)
    (k : ℕ) : (Θ ^ k).coordPerm 2 = 2 := by
  rw [Paratopism.coordPerm_pow]
  induction k with
  | zero => rfl
  | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, h2]

private lemma compPerm_pow_two {α : Type*} {Θ : Paratopism α} (h2 : Θ.coordPerm 2 = 2)
    (k : ℕ) : (Θ ^ k).compPerm 2 = Θ.compPerm 2 ^ k := by
  have hinv : Θ.coordPerm⁻¹ 2 = 2 := by
    simpa using (Equiv.symm_apply_eq Θ.coordPerm).mpr h2.symm
  induction k with
  | zero => simp
  | succ m ih => rw [pow_succ, Paratopism.compPerm_mul_apply, hinv, ih, ← pow_succ]

private lemma pow_smul_triple_two {α : Type*} {Θ : Paratopism α} (h2 : Θ.coordPerm 2 = 2)
    (k : ℕ) (t : Fin 3 → α) :
    ((Θ ^ k) • t) 2 = (Θ.compPerm 2 ^ k) (t 2) := by
  rw [Paratopism.smul_triple_apply, coordPerm_pow_two h2, compPerm_pow_two h2]

private lemma entryOrbit_eq_of_mem {α : Type*} [Finite α] {Θ : Paratopism α}
    {e x : Fin 3 → α} (hx : x ∈ entryOrbit Θ e) :
    entryOrbit Θ x = entryOrbit Θ e := by
  obtain ⟨m, rfl⟩ := mem_entryOrbit_iff_exists_nat.mp hx
  ext y; simp only [mem_entryOrbit_iff_exists_nat]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k + m, by rw [pow_add, mul_smul, hk]⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  let r := m % orderOf Θ
  have hr : r < orderOf Θ := Nat.mod_lt m (orderOf_pos Θ)
  have hsum : k + (orderOf Θ - r) + r = k + orderOf Θ := by omega
  refine ⟨k + (orderOf Θ - r), ?_⟩
  rw [← pow_mod_orderOf Θ m, ← mul_smul, ← pow_add, hsum, pow_add, pow_orderOf_eq_one,
    mul_one, hk]

private lemma smul_image_eq_self_of_forall_mem {α : Type*} [Finite α] {Θ : Paratopism α}
    {T : Set (Fin 3 → α)} (hclosed : ∀ y ∈ T, Θ • y ∈ T) :
    (Θ • ·) '' T = T := by
  have hpos : 0 < orderOf Θ := orderOf_pos Θ
  have hpow : ∀ m : ℕ, ∀ y ∈ T, Θ ^ m • y ∈ T := fun m ↦ by
    induction m with
    | zero => intro y hy; simpa using hy
    | succ m ih => intro y hy; rw [pow_succ', mul_smul]; exact hclosed _ (ih y hy)
  ext x
  refine ⟨fun ⟨y, hy, hEq⟩ ↦ hEq ▸ hclosed y hy, fun hx ↦ ?_⟩
  refine ⟨Θ ^ (orderOf Θ - 1) • x, hpow (orderOf Θ - 1) x hx, ?_⟩
  dsimp only
  rw [← mul_smul, ← pow_succ', show orderOf Θ - 1 + 1 = orderOf Θ by omega,
    pow_orderOf_eq_one, one_smul]

/-! ### Self-contained Cavenagh--Falcón orbit-replacement construction -/

/-- The cell orbit induced by `Θ` on the entry triple `e`, obtained by projecting `entryOrbit Θ e`
onto its `(row, column)` coordinates. -/
def cellOrbit {α : Type*} (Θ : Paratopism α) (e : Fin 3 → α) : Set (α × α) :=
  (fun t ↦ (t 0, t 1)) '' entryOrbit Θ e

lemma cellOrbit_def {α : Type*} (Θ : Paratopism α) (e : Fin 3 → α) :
    cellOrbit Θ e = (fun t ↦ (t 0, t 1)) '' entryOrbit Θ e := by rfl

@[simp, grind =]
lemma mem_cellOrbit_iff {α : Type*} {Θ : Paratopism α} {e : Fin 3 → α} {p : α × α} :
    p ∈ cellOrbit Θ e ↔ ∃ t ∈ entryOrbit Θ e, (t 0, t 1) = p := by rfl

/-- When `L ∈ fixedLatinSquares Θ` and `e ∈ L.tripleSet`, a cell `(r, c)` belongs to
`cellOrbit Θ e` iff the entry `![r, c, L r c]` of `L` belongs to `entryOrbit Θ e`. -/
theorem mem_cellOrbit_iff_triple_mem_entryOrbit {α : Type*} {Θ : Paratopism α}
    {L : LatinSquare α} (hL : L ∈ fixedLatinSquares Θ) {e : Fin 3 → α} (he : e ∈ L.tripleSet)
    {r c : α} :
    (r, c) ∈ cellOrbit Θ e ↔ ![r, c, L r c] ∈ entryOrbit Θ e := by
  rw [mem_cellOrbit_iff]
  refine ⟨fun ⟨t, ht, hrc⟩ ↦ ?_, fun hmem ↦ ⟨![r, c, L r c], hmem, rfl⟩⟩
  have htL : L (t 0) (t 1) = t 2 := entryOrbit_subset_tripleSet hL he ht
  rcases Prod.mk.inj hrc with ⟨rfl, rfl⟩
  rwa [htL, vec_eq_self]

/-- Raw binary table obtained from `L` by applying `Θ.compPerm 2` to the symbols of entries in
`entryOrbit Θ e` and leaving all remaining cells unchanged. -/
noncomputable def orbitTradePartner {α : Type*} (Θ : Paratopism α) (L : LatinSquare α)
    (e : Fin 3 → α) (r c : α) : α := by
  classical
  exact if ![r, c, L r c] ∈ entryOrbit Θ e then Θ.compPerm 2 (L r c) else L r c

lemma orbitTradePartner_def {α : Type*} (Θ : Paratopism α) (L : LatinSquare α)
    (e : Fin 3 → α) (r c : α) :
    orbitTradePartner Θ L e r c =
      @ite _ (![r, c, L r c] ∈ entryOrbit Θ e) (Classical.propDecidable _)
        (Θ.compPerm 2 (L r c)) (L r c) := by rfl

lemma orbitTradePartner_eq_of_mem {α : Type*} {Θ : Paratopism α} {L : LatinSquare α}
    {e : Fin 3 → α} {r c : α} (h : ![r, c, L r c] ∈ entryOrbit Θ e) :
    orbitTradePartner Θ L e r c = Θ.compPerm 2 (L r c) := by
  rw [orbitTradePartner_def]; split_ifs; rfl

lemma orbitTradePartner_eq_of_notMem {α : Type*} {Θ : Paratopism α} {L : LatinSquare α}
    {e : Fin 3 → α} {r c : α} (h : ![r, c, L r c] ∉ entryOrbit Θ e) :
    orbitTradePartner Θ L e r c = L r c := by
  rw [orbitTradePartner_def]; split_ifs; rfl

/-- Under `Θ ∈ aparSwapSubgroup L` and `SatisfiesBitradeCond Θ e` for `e ∈ L.tripleSet`, the
symbol permutation `Θ.compPerm 2` moves `e 2`. -/
theorem compPerm_two_apply_ne_of_satisfiesBitradeCond {α : Type*} [Finite α]
    {L : LatinSquare α} {Θ : Paratopism α} (hΘ : Θ ∈ aparSwapSubgroup L) {e : Fin 3 → α}
    (he : e ∈ L.tripleSet) (hcond : SatisfiesBitradeCond Θ e) :
    Θ.compPerm 2 (e 2) ≠ e 2 := by
  obtain ⟨hΘL, h2⟩ := mem_aparSwapSubgroup_iff_coordPerm_two.mp hΘ
  intro hsym
  have h1mem : Θ • e ∈ L.tripleSet :=
    entryOrbit_subset_tripleSet (mem_fixedLatinSquares_iff.mpr hΘL) he
      (mem_entryOrbit_iff_exists_nat.mpr ⟨1, pow_one Θ ▸ rfl⟩)
  have hsym' : (Θ • e) 2 = e 2 := by rw [Paratopism.smul_triple_apply, h2, hsym]
  rw [LatinSquare.mem_tripleSet_iff] at he h1mem
  have hL_eq : L ((Θ • e) 0) ((Θ • e) 1) = L (e 0) (e 1) := by rw [h1mem, hsym', he]
  rcases hcond with ⟨k₀, hk₀⟩ | ⟨k₀, hk₀⟩
  · obtain ⟨_, _, ⟨hrow, hncol⟩, _, _⟩ := satisfiesBitradeCondA_iff.mp hk₀
    rw [mem_fixRow_iff.mp hrow] at hL_eq
    exact hncol (mem_fixCol_iff.mpr (L.row_injective (e 0) hL_eq))
  · obtain ⟨_, _, ⟨hcol, hnrow⟩, _, _⟩ := satisfiesBitradeCondB_iff.mp hk₀
    rw [mem_fixCol_iff.mp hcol] at hL_eq
    exact hnrow (mem_fixRow_iff.mpr (L.col_injective (e 1) hL_eq))

/-- Under `Θ.coordPerm 2 = 2`, `k₀ ≤ orderOf Θ`, and `Θ ^ (orderOf Θ - k₀ + 1) ∈ fixSym e`, the
iterated symbol permutation `Θ.compPerm 2 ^ k₀` agrees with `Θ.compPerm 2` at `e 2`. -/
theorem compPerm_two_pow_apply_eq_of_fixSym {α : Type*} {Θ : Paratopism α}
    (h2 : Θ.coordPerm 2 = 2) {e : Fin 3 → α} {k₀ : ℕ} (hk₀_le : k₀ ≤ orderOf Θ)
    (hc3 : Θ ^ (orderOf Θ - k₀ + 1) ∈ fixSym e) :
    (Θ.compPerm 2 ^ k₀) (e 2) = Θ.compPerm 2 (e 2) := by
  rw [mem_fixSym_iff, pow_smul_triple_two h2] at hc3
  have hord : Θ.compPerm 2 ^ orderOf Θ = 1 := by
    rw [← compPerm_pow_two h2, pow_orderOf_eq_one]; simp
  have hsum : k₀ + (orderOf Θ - k₀ + 1) = orderOf Θ + 1 := by omega
  calc (Θ.compPerm 2 ^ k₀) (e 2)
    _ = (Θ.compPerm 2 ^ k₀ * Θ.compPerm 2 ^ (orderOf Θ - k₀ + 1)) (e 2) := by
          rw [Equiv.Perm.mul_apply, hc3]
    _ = (Θ.compPerm 2 ^ (orderOf Θ + 1)) (e 2) := by rw [← pow_add, hsum]
    _ = Θ.compPerm 2 (e 2) := by rw [pow_succ, hord, one_mul]

private lemma exists_row_col_partner_in_entryOrbit {α : Type*} [Finite α]
    {Θ : Paratopism α} (h2 : Θ.coordPerm 2 = 2) {e : Fin 3 → α}
    (hcond : SatisfiesBitradeCond Θ e) {t : Fin 3 → α} (ht : t ∈ entryOrbit Θ e) :
    (∃ u ∈ entryOrbit Θ e, u 0 = t 0 ∧ u 2 = Θ.compPerm 2 (t 2)) ∧
      (∃ v ∈ entryOrbit Θ e, v 1 = t 1 ∧ v 2 = Θ.compPerm 2 (t 2)) := by
  have hex : ∃ mrow mcol : ℕ,
      (Θ ^ mrow • e) 0 = e 0 ∧ (Θ.compPerm 2 ^ mrow) (e 2) = Θ.compPerm 2 (e 2) ∧
      (Θ ^ mcol • e) 1 = e 1 ∧ (Θ.compPerm 2 ^ mcol) (e 2) = Θ.compPerm 2 (e 2) := by
    rcases hcond with ⟨k₀, hk₀⟩ | ⟨k₀, hk₀⟩
    · obtain ⟨_, hk₀_le, ⟨hrow, _⟩, hcol, hc3⟩ := satisfiesBitradeCondA_iff.mp hk₀
      exact ⟨1, k₀, by simpa using mem_fixRow_iff.mp hrow, by simp,
        mem_fixCol_iff.mp hcol, compPerm_two_pow_apply_eq_of_fixSym h2 hk₀_le hc3⟩
    · obtain ⟨_, hk₀_le, ⟨hcol, _⟩, hrow, hc3⟩ := satisfiesBitradeCondB_iff.mp hk₀
      exact ⟨k₀, 1, mem_fixRow_iff.mp hrow, compPerm_two_pow_apply_eq_of_fixSym h2 hk₀_le hc3,
        by simpa using mem_fixCol_iff.mp hcol, by simp⟩
  obtain ⟨mrow, mcol, hr0, hr2, hc1, hc2⟩ := hex
  obtain ⟨k, rfl⟩ := mem_entryOrbit_iff_exists_nat.mp ht
  have hsym_eq : ∀ m : ℕ, (Θ.compPerm 2 ^ m) (e 2) = Θ.compPerm 2 (e 2) →
      ((Θ ^ (k + m)) • e) 2 = Θ.compPerm 2 (((Θ ^ k) • e) 2) := fun m hm ↦ by
    rw [pow_smul_triple_two h2, pow_smul_triple_two h2, pow_add, Equiv.Perm.mul_apply, hm,
      ← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply]
  rcases (perm_finThree_eq_one_or_swap_iff_apply_two _).mpr (coordPerm_pow_two h2 k) with
    hk1 | hksw
  · refine ⟨⟨Θ ^ (k + mrow) • e, mem_entryOrbit_iff_exists_nat.mpr ⟨_, rfl⟩, ?_,
        hsym_eq mrow hr2⟩,
      ⟨Θ ^ (k + mcol) • e, mem_entryOrbit_iff_exists_nat.mpr ⟨_, rfl⟩, ?_, hsym_eq mcol hc2⟩⟩
    · rw [pow_add, mul_smul, smul_triple_apply_eq_iff, hk1]; exact hr0
    · rw [pow_add, mul_smul, smul_triple_apply_eq_iff, hk1]; exact hc1
  · refine ⟨⟨Θ ^ (k + mcol) • e, mem_entryOrbit_iff_exists_nat.mpr ⟨_, rfl⟩, ?_,
        hsym_eq mcol hc2⟩,
      ⟨Θ ^ (k + mrow) • e, mem_entryOrbit_iff_exists_nat.mpr ⟨_, rfl⟩, ?_, hsym_eq mrow hr2⟩⟩
    · rw [pow_add, mul_smul, smul_triple_apply_eq_iff, hksw]; exact hc1
    · rw [pow_add, mul_smul, smul_triple_apply_eq_iff, hksw]; exact hr0

/-- Under `Θ ∈ aparSwapSubgroup L`, `e ∈ L.tripleSet`, and `SatisfiesBitradeCond Θ e`, the
orbit-replaced table `orbitTradePartner Θ L e` is a Latin rectangle. -/
theorem isLatinRectangle_orbitTradePartner {α : Type*} [Finite α] {L : LatinSquare α}
    {Θ : Paratopism α} (hΘ : Θ ∈ aparSwapSubgroup L) {e : Fin 3 → α} (he : e ∈ L.tripleSet)
    (hcond : SatisfiesBitradeCond Θ e) :
    IsLatinRectangle (orbitTradePartner Θ L e) := by
  obtain ⟨hΘL, h2⟩ := mem_aparSwapSubgroup_iff_coordPerm_two.mp hΘ
  have hLfixed : L ∈ fixedLatinSquares Θ := mem_fixedLatinSquares_iff.mpr hΘL
  have hrow_contra : ∀ {r c₁ c₂ : α}, ![r, c₁, L r c₁] ∈ entryOrbit Θ e →
      ![r, c₂, L r c₂] ∉ entryOrbit Θ e → Θ.compPerm 2 (L r c₁) = L r c₂ → False := by
    intro r c₁ c₂ h₁ h₂ hEq
    obtain ⟨⟨u, hu, hu0, hu2⟩, _⟩ := exists_row_col_partner_in_entryOrbit h2 hcond h₁
    have huL : L (u 0) (u 1) = u 2 := entryOrbit_subset_tripleSet hLfixed he hu
    have hc : u 1 = c₂ := L.row_injective r (by simpa [hu0, hu2, hEq] using huL)
    have hu_eq : u = ![r, c₂, L r c₂] :=
      finThree_ext hu0 hc (by simpa [hu0, hc] using huL.symm)
    exact h₂ (hu_eq ▸ hu)
  have hcol_contra : ∀ {c r₁ r₂ : α}, ![r₁, c, L r₁ c] ∈ entryOrbit Θ e →
      ![r₂, c, L r₂ c] ∉ entryOrbit Θ e → Θ.compPerm 2 (L r₁ c) = L r₂ c → False := by
    intro c r₁ r₂ h₁ h₂ hEq
    obtain ⟨_, ⟨v, hv, hv1, hv2⟩⟩ := exists_row_col_partner_in_entryOrbit h2 hcond h₁
    have hvL : L (v 0) (v 1) = v 2 := entryOrbit_subset_tripleSet hLfixed he hv
    have hr : v 0 = r₂ := L.col_injective c (by simpa [hv1, hv2, hEq] using hvL)
    have hv_eq : v = ![r₂, c, L r₂ c] :=
      finThree_ext hr hv1 (by simpa [hr, hv1] using hvL.symm)
    exact h₂ (hv_eq ▸ hv)
  refine ⟨fun r c₁ c₂ hEq ↦ ?_, fun c r₁ r₂ hEq ↦ ?_⟩
  · by_cases h₁ : ![r, c₁, L r c₁] ∈ entryOrbit Θ e <;>
      by_cases h₂ : ![r, c₂, L r c₂] ∈ entryOrbit Θ e
    · rw [orbitTradePartner_eq_of_mem h₁, orbitTradePartner_eq_of_mem h₂] at hEq
      exact L.row_injective r ((Θ.compPerm 2).injective hEq)
    · rw [orbitTradePartner_eq_of_mem h₁, orbitTradePartner_eq_of_notMem h₂] at hEq
      exact (hrow_contra h₁ h₂ hEq).elim
    · rw [orbitTradePartner_eq_of_notMem h₁, orbitTradePartner_eq_of_mem h₂] at hEq
      exact (hrow_contra h₂ h₁ hEq.symm).elim
    · rw [orbitTradePartner_eq_of_notMem h₁, orbitTradePartner_eq_of_notMem h₂] at hEq
      exact L.row_injective r hEq
  · dsimp only at hEq
    by_cases h₁ : ![r₁, c, L r₁ c] ∈ entryOrbit Θ e <;>
      by_cases h₂ : ![r₂, c, L r₂ c] ∈ entryOrbit Θ e
    · rw [orbitTradePartner_eq_of_mem h₁, orbitTradePartner_eq_of_mem h₂] at hEq
      exact L.col_injective c ((Θ.compPerm 2).injective hEq)
    · rw [orbitTradePartner_eq_of_mem h₁, orbitTradePartner_eq_of_notMem h₂] at hEq
      exact (hcol_contra h₁ h₂ hEq).elim
    · rw [orbitTradePartner_eq_of_notMem h₁, orbitTradePartner_eq_of_mem h₂] at hEq
      exact (hcol_contra h₂ h₁ hEq.symm).elim
    · rw [orbitTradePartner_eq_of_notMem h₁, orbitTradePartner_eq_of_notMem h₂] at hEq
      exact L.col_injective c hEq

/-- The Cavenagh--Falcón orbit-replacement Latin square obtained from `L` by replacing the symbol
at each cell of `entryOrbit Θ e` via `Θ.compPerm 2`. -/
noncomputable def orbitTradeSquare {α : Type*} [Finite α] {L : LatinSquare α}
    {Θ : Paratopism α} (hΘ : Θ ∈ aparSwapSubgroup L) {e : Fin 3 → α} (he : e ∈ L.tripleSet)
    (hcond : SatisfiesBitradeCond Θ e) : LatinSquare α :=
  LatinSquare.ofIsLatinRectangle (isLatinRectangle_orbitTradePartner hΘ he hcond)

lemma orbitTradeSquare_def {α : Type*} [Finite α] {L : LatinSquare α}
    {Θ : Paratopism α} (hΘ : Θ ∈ aparSwapSubgroup L) {e : Fin 3 → α} (he : e ∈ L.tripleSet)
    (hcond : SatisfiesBitradeCond Θ e) :
    orbitTradeSquare hΘ he hcond =
      LatinSquare.ofIsLatinRectangle (isLatinRectangle_orbitTradePartner hΘ he hcond) := by rfl

@[simp, grind =]
lemma orbitTradeSquare_apply {α : Type*} [Finite α] {L : LatinSquare α}
    {Θ : Paratopism α} (hΘ : Θ ∈ aparSwapSubgroup L) {e : Fin 3 → α} (he : e ∈ L.tripleSet)
    (hcond : SatisfiesBitradeCond Θ e) (r c : α) :
    orbitTradeSquare hΘ he hcond r c = orbitTradePartner Θ L e r c := by rfl

private lemma pow_smul_traded_triple {α : Type*} {Θ : Paratopism α} (h2 : Θ.coordPerm 2 = 2)
    (e : Fin 3 → α) (k : ℕ) :
    Θ ^ k • ![e 0, e 1, Θ.compPerm 2 (e 2)] =
      ![(Θ ^ k • e) 0, (Θ ^ k • e) 1, Θ.compPerm 2 ((Θ ^ k • e) 2)] := by
  have hπk : (Θ ^ k).coordPerm = 1 ∨ (Θ ^ k).coordPerm = Equiv.swap 0 1 :=
    (perm_finThree_eq_one_or_swap_iff_apply_two _).mpr (coordPerm_pow_two h2 k)
  refine finThree_ext ?_ ?_ ?_
  · refine (smul_triple_apply_eq_iff (Θ ^ k) _ e 0).mpr ?_
    rcases hπk with hk | hk <;> simp [hk]
  · refine (smul_triple_apply_eq_iff (Θ ^ k) _ e 1).mpr ?_
    rcases hπk with hk | hk <;> simp [hk]
  · change ((Θ ^ k) • ![e 0, e 1, Θ.compPerm 2 (e 2)]) 2 = Θ.compPerm 2 ((Θ ^ k • e) 2)
    rw [pow_smul_triple_two h2, pow_smul_triple_two h2]
    change (Θ.compPerm 2 ^ k) (Θ.compPerm 2 (e 2)) = (Θ.compPerm 2 * Θ.compPerm 2 ^ k) (e 2)
    rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ']

/-- Explicit entry-triple decomposition of `orbitTradeSquare hΘ he hcond`:
$\mathrm{Ent}(L') = (\mathrm{Ent}(L) \setminus \mathrm{Orb}_\Theta(e)) \cup
\{\Theta^k(e_0, e_1, f_2(e_2)) : k < o(\Theta)\}$. -/
theorem tripleSet_orbitTradeSquare {α : Type*} [Finite α] {L : LatinSquare α}
    {Θ : Paratopism α} (hΘ : Θ ∈ aparSwapSubgroup L) {e : Fin 3 → α} (he : e ∈ L.tripleSet)
    (hcond : SatisfiesBitradeCond Θ e) :
    (orbitTradeSquare hΘ he hcond).tripleSet =
      (L.tripleSet \ entryOrbit Θ e) ∪
        {x | ∃ k < orderOf Θ, Θ ^ k • ![e 0, e 1, Θ.compPerm 2 (e 2)] = x} := by
  obtain ⟨hΘL, h2⟩ := mem_aparSwapSubgroup_iff_coordPerm_two.mp hΘ
  have hLfixed : L ∈ fixedLatinSquares Θ := mem_fixedLatinSquares_iff.mpr hΘL
  have hpos : 0 < orderOf Θ := orderOf_pos Θ
  ext x
  rw [LatinSquare.mem_tripleSet_iff, orbitTradeSquare_apply]
  by_cases hmem : ![x 0, x 1, L (x 0) (x 1)] ∈ entryOrbit Θ e
  · rw [orbitTradePartner_eq_of_mem hmem]
    constructor
    · intro hs
      right
      obtain ⟨m, hm⟩ := mem_entryOrbit_iff_exists_nat.mp hmem
      refine ⟨m % orderOf Θ, Nat.mod_lt m hpos, ?_⟩
      have hm' : Θ ^ (m % orderOf Θ) • e = ![x 0, x 1, L (x 0) (x 1)] := by
        rwa [pow_mod_orderOf]
      rw [pow_smul_traded_triple h2, hm']
      exact finThree_ext rfl rfl hs
    · rintro (⟨hxL, hxnot⟩ | ⟨k, _, hk⟩)
      · rw [LatinSquare.mem_tripleSet_iff] at hxL
        exact (hxnot (by simpa [hxL, vec_eq_self] using hmem)).elim
      · rw [pow_smul_traded_triple h2] at hk
        have htL : L ((Θ ^ k • e) 0) ((Θ ^ k • e) 1) = (Θ ^ k • e) 2 :=
          entryOrbit_subset_tripleSet hLfixed he (mem_entryOrbit_iff_exists_nat.mpr ⟨k, rfl⟩)
        have hx0 : x 0 = (Θ ^ k • e) 0 := (congrFun hk 0).symm
        have hx1 : x 1 = (Θ ^ k • e) 1 := (congrFun hk 1).symm
        have hx2 : x 2 = Θ.compPerm 2 ((Θ ^ k • e) 2) := (congrFun hk 2).symm
        rw [hx0, hx1, htL, hx2]
  · rw [orbitTradePartner_eq_of_notMem hmem]
    constructor
    · intro hs
      exact Or.inl ⟨hs, fun hxorb ↦ hmem (by simpa [hs, vec_eq_self] using hxorb)⟩
    · rintro (⟨hxL, _⟩ | ⟨k, _, hk⟩)
      · exact hxL
      · rw [pow_smul_traded_triple h2] at hk
        have ht : Θ ^ k • e ∈ entryOrbit Θ e := mem_entryOrbit_iff_exists_nat.mpr ⟨k, rfl⟩
        have htL : L ((Θ ^ k • e) 0) ((Θ ^ k • e) 1) = (Θ ^ k • e) 2 :=
          entryOrbit_subset_tripleSet hLfixed he ht
        have hx0 : x 0 = (Θ ^ k • e) 0 := (congrFun hk 0).symm
        have hx1 : x 1 = (Θ ^ k • e) 1 := (congrFun hk 1).symm
        have hEq : ![x 0, x 1, L (x 0) (x 1)] = Θ ^ k • e :=
          finThree_ext hx0 hx1 (by simpa [hx0, hx1] using htL)
        exact (hmem (hEq ▸ ht)).elim

/-- The orbit-replacement Latin square `orbitTradeSquare hΘ he hcond` belongs to
`fixedLatinSquares Θ`. -/
theorem orbitTradeSquare_mem_fixedLatinSquares {α : Type*} [Finite α] {L : LatinSquare α}
    {Θ : Paratopism α} (hΘ : Θ ∈ aparSwapSubgroup L) {e : Fin 3 → α} (he : e ∈ L.tripleSet)
    (hcond : SatisfiesBitradeCond Θ e) :
    orbitTradeSquare hΘ he hcond ∈ fixedLatinSquares Θ := by
  obtain ⟨hΘL, _⟩ := mem_aparSwapSubgroup_iff_coordPerm_two.mp hΘ
  have hpos : 0 < orderOf Θ := orderOf_pos Θ
  rw [mem_fixedLatinSquares_iff, mem_autoparatopismGroup_iff_tripleSet]
  refine smul_image_eq_self_of_forall_mem fun y hy ↦ ?_
  rw [tripleSet_orbitTradeSquare] at hy ⊢
  rcases hy with ⟨hyL, hynot⟩ | ⟨k, _, rfl⟩
  · left
    refine ⟨?_, fun hmem ↦ hynot ?_⟩
    · rw [← mem_autoparatopismGroup_iff_tripleSet.mp hΘL]
      exact ⟨y, hyL, rfl⟩
    · obtain ⟨m, hm⟩ := mem_entryOrbit_iff_exists_nat.mp hmem
      refine mem_entryOrbit_iff_exists_nat.mpr ⟨orderOf Θ - 1 + m, ?_⟩
      rw [pow_add, mul_smul, hm, ← mul_smul, ← pow_succ,
        show orderOf Θ - 1 + 1 = orderOf Θ by omega, pow_orderOf_eq_one, one_smul]
  · right
    refine ⟨(k + 1) % orderOf Θ, Nat.mod_lt _ hpos, ?_⟩
    rw [pow_mod_orderOf, pow_succ', mul_smul]

/-- The orbit-replacement Latin square `orbitTradeSquare hΘ he hcond` is distinct from `L`. -/
theorem orbitTradeSquare_ne_self {α : Type*} [Finite α] {L : LatinSquare α}
    {Θ : Paratopism α} (hΘ : Θ ∈ aparSwapSubgroup L) {e : Fin 3 → α} (he : e ∈ L.tripleSet)
    (hcond : SatisfiesBitradeCond Θ e) :
    orbitTradeSquare hΘ he hcond ≠ L := by
  intro hEq
  have hval : orbitTradeSquare hΘ he hcond (e 0) (e 1) = L (e 0) (e 1) :=
    congrFun (congrFun (congrArg LatinSquare.toFun hEq) (e 0)) (e 1)
  have he_mem : ![e 0, e 1, L (e 0) (e 1)] ∈ entryOrbit Θ e := by
    rw [LatinSquare.mem_tripleSet_iff.mp he, vec_eq_self]
    exact self_mem_entryOrbit Θ e
  rw [orbitTradeSquare_apply, orbitTradePartner_eq_of_mem he_mem,
    LatinSquare.mem_tripleSet_iff.mp he] at hval
  exact compPerm_two_apply_ne_of_satisfiesBitradeCond hΘ he hcond hval

/-! ### Forced orbit intersection for $\Theta$-critical sets -/

/-- Every $\Theta$-critical set `P` of a finite Latin square `L` with `Θ ∈ aparSwapSubgroup L`
contains at least one entry in `entryOrbit Θ e` whenever `e ∈ L.tripleSet` satisfies
`SatisfiesBitradeCond Θ e`. -/
theorem exists_mem_entryOrbit_of_satisfiesBitradeCond {α : Type*} [Finite α]
    {L : LatinSquare α} {Θ : Paratopism α} (hΘ : Θ ∈ aparSwapSubgroup L)
    {e : Fin 3 → α} (he : e ∈ L.tripleSet) (hcond : SatisfiesBitradeCond Θ e)
    {P : α → α → Option α} (hP : P ∈ thetaCriticalSets Θ L) :
    ∃ x ∈ partialTripleSet P, x ∈ entryOrbit Θ e := by
  by_contra hnone
  push Not at hnone
  rw [mem_thetaCriticalSets_iff, isThetaCriticalSet_iff, isUniquelyThetaCompletableTo_iff,
    isThetaCompletableTo_iff] at hP
  obtain ⟨⟨⟨_, _, hExtL⟩, hUniq⟩, _⟩ := hP
  let L' := orbitTradeSquare hΘ he hcond
  have hExtL' : PartialExtends P L' := by
    intro r c s hs
    have hLrc : L r c = s := hExtL r c s hs
    have hnot : ![r, c, L r c] ∉ entryOrbit Θ e :=
      hnone ![r, c, L r c] (by simp [hLrc, hs])
    rw [orbitTradeSquare_apply, orbitTradePartner_eq_of_notMem hnot, hLrc]
  exact orbitTradeSquare_ne_self hΘ he hcond
    (hUniq L' (orbitTradeSquare_mem_fixedLatinSquares hΘ he hcond) hExtL')

/-- Every $\Theta$-critical set of `L` contains an entry in `entryOrbit Θ e` when `Θ` lies in
`aparSwapSubgroup L`, `e ∈ L.tripleSet`, and `(C1)`, `(C2)`, `(C3)` hold at `k₀`. -/
theorem exists_mem_entryOrbit_of_condA {α : Type*} [Finite α] {L : LatinSquare α}
    {Θ : Paratopism α} (hΘ : Θ ∈ aparSwapSubgroup L) {e : Fin 3 → α} (he : e ∈ L.tripleSet)
    {k₀ : ℕ} (hk₀_pos : 1 ≤ k₀) (hk₀_le : k₀ ≤ orderOf Θ)
    (hc1 : Θ ∈ fixRow e \ fixCol e) (hc2 : Θ ^ k₀ ∈ fixCol e)
    (hc3 : Θ ^ (orderOf Θ - k₀ + 1) ∈ fixSym e) {P : α → α → Option α}
    (hP : P ∈ thetaCriticalSets Θ L) :
    ∃ x ∈ partialTripleSet P, x ∈ entryOrbit Θ e :=
  exists_mem_entryOrbit_of_satisfiesBitradeCond hΘ he
    (Or.inl ⟨k₀, hk₀_pos, hk₀_le, hc1, hc2, hc3⟩) hP

/-- Every $\Theta$-critical set of `L` contains an entry in `entryOrbit Θ e` when `Θ` lies in
`aparSwapSubgroup L`, `e ∈ L.tripleSet`, and `(C1')`, `(C2')`, `(C3)` hold at `k₀`. -/
theorem exists_mem_entryOrbit_of_condB {α : Type*} [Finite α] {L : LatinSquare α}
    {Θ : Paratopism α} (hΘ : Θ ∈ aparSwapSubgroup L) {e : Fin 3 → α} (he : e ∈ L.tripleSet)
    {k₀ : ℕ} (hk₀_pos : 1 ≤ k₀) (hk₀_le : k₀ ≤ orderOf Θ)
    (hc1 : Θ ∈ fixCol e \ fixRow e) (hc2 : Θ ^ k₀ ∈ fixRow e)
    (hc3 : Θ ^ (orderOf Θ - k₀ + 1) ∈ fixSym e) {P : α → α → Option α}
    (hP : P ∈ thetaCriticalSets Θ L) :
    ∃ x ∈ partialTripleSet P, x ∈ entryOrbit Θ e :=
  exists_mem_entryOrbit_of_satisfiesBitradeCond hΘ he
    (Or.inr ⟨k₀, hk₀_pos, hk₀_le, hc1, hc2, hc3⟩) hP

/-! ### Computable step-orbit helpers and critical-set orbit bound -/

private lemma mem_autoparatopismGroup_iff_forall_row_col {α : Type*} [Finite α]
    {L : LatinSquare α} {Θ : Paratopism α} :
    Θ ∈ autoparatopismGroup L ↔
      ∀ r c : α, L ((Θ • ![r, c, L r c]) 0) ((Θ • ![r, c, L r c]) 1) =
        (Θ • ![r, c, L r c]) 2 := by
  rw [mem_autoparatopismGroup_iff_tripleSet]
  refine ⟨fun h r c ↦ ?_, fun h ↦ smul_image_eq_self_of_forall_mem fun y hy ↦ ?_⟩
  · have hmem : Θ • ![r, c, L r c] ∈ (Θ • ·) '' L.tripleSet :=
      ⟨![r, c, L r c], LatinSquare.mem_tripleSet_iff.mpr rfl, rfl⟩
    rw [h] at hmem
    exact hmem
  · rw [LatinSquare.mem_tripleSet_iff] at hy ⊢
    have hy' : y = ![y 0, y 1, L (y 0) (y 1)] := finThree_ext rfl rfl hy.symm
    rw [hy']
    exact h (y 0) (y 1)

private def stepTriple {α : Type*} (π : Equiv.Perm (Fin 3)) (f : Fin 3 → Equiv.Perm α)
    (e : Fin 3 → α) : Fin 3 → α :=
  fun i ↦ f (π i) (e (π i))

private lemma ofPair_smul_eq_stepTriple {α : Type*} (π : Equiv.Perm (Fin 3))
    (f : Fin 3 → Equiv.Perm α) (e : Fin 3 → α) :
    Paratopism.ofPair π f • e = stepTriple π f e := by
  ext i; exact Paratopism.ofPair_smul_triple_apply π f e i

private lemma ofPair_pow_smul_eq_iterate {α : Type*} (π : Equiv.Perm (Fin 3))
    (f : Fin 3 → Equiv.Perm α) (k : ℕ) (e : Fin 3 → α) :
    (Paratopism.ofPair π f ^ k) • e = (stepTriple π f)^[k] e := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_smul, ih, ofPair_smul_eq_stepTriple, Function.iterate_succ_apply']

private lemma ofPair_pow_eq_one_of_stepTriple {α : Type*} (π : Equiv.Perm (Fin 3))
    (f : Fin 3 → Equiv.Perm α) (k : ℕ) (hπ : ∀ i : Fin 3, (π ^ k) i = i)
    (hf : ∀ (a : α) (i : Fin 3), ((stepTriple π f)^[k] ![a, a, a]) i = a) :
    Paratopism.ofPair π f ^ k = 1 := by
  have hcoord : (Paratopism.ofPair π f ^ k).coordPerm = 1 := by
    rw [Paratopism.coordPerm_pow, Paratopism.coordPerm_ofPair]
    exact Equiv.ext fun i ↦ hπ i
  apply Paratopism.ext_pair
  · simp [hcoord]
  · ext i a
    have hsmul := hf a i
    rw [← ofPair_pow_smul_eq_iterate, Paratopism.smul_triple_apply, hcoord] at hsmul
    have hvec : (![a, a, a] : Fin 3 → α) i = a := by
      rcases i with ⟨v, hv⟩; match v with | 0 | 1 | 2 => rfl | _ + 3 => omega
    simpa [hvec] using hsmul

private lemma orderOf_eq_eight_of_pow {G : Type*} [Group G] {g : G}
    (h8 : g ^ 8 = 1) (h4 : g ^ 4 ≠ 1) : orderOf g = 8 := by
  have hdvd : orderOf g ∣ 8 := orderOf_dvd_iff_pow_eq_one.mpr h8
  have hndvd : ¬ (orderOf g ∣ 4) := mt orderOf_dvd_iff_pow_eq_one.mp h4
  have hle : orderOf g ≤ 8 := Nat.le_of_dvd (by omega) hdvd
  have hpos : 0 < orderOf g := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hdvd
  match hk : orderOf g with
  | 0 => omega
  | 1 | 2 | 4 => exfalso; rw [hk] at hndvd; revert hndvd; decide
  | 3 | 5 | 6 | 7 => exfalso; rw [hk] at hdvd; revert hdvd; decide
  | 8 => rfl
  | _ + 9 => omega

private lemma orderOf_eq_four_of_pow {G : Type*} [Group G] {g : G}
    (h4 : g ^ 4 = 1) (h2 : g ^ 2 ≠ 1) : orderOf g = 4 := by
  have hdvd : orderOf g ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr h4
  have hndvd : ¬ (orderOf g ∣ 2) := mt orderOf_dvd_iff_pow_eq_one.mp h2
  have hle : orderOf g ≤ 4 := Nat.le_of_dvd (by omega) hdvd
  have hpos : 0 < orderOf g := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hdvd
  match hk : orderOf g with
  | 0 => omega
  | 1 | 2 => exfalso; rw [hk] at hndvd; revert hndvd; decide
  | 3 => exfalso; rw [hk] at hdvd; revert hdvd; decide
  | 4 => rfl
  | _ + 5 => omega

private def inStepOrbitBool {α : Type*} [DecidableEq α] (π : Equiv.Perm (Fin 3))
    (f : Fin 3 → Equiv.Perm α) (d : ℕ) (e x : Fin 3 → α) : Bool :=
  (List.range (d + 1)).any fun k ↦
    let y := (stepTriple π f)^[k] e
    decide (y 0 = x 0 ∧ y 1 = x 1 ∧ y 2 = x 2)

private lemma inStepOrbitBool_eq_true_iff {α : Type*} [DecidableEq α]
    {π : Equiv.Perm (Fin 3)} {f : Fin 3 → Equiv.Perm α} {d : ℕ}
    (hd : orderOf (Paratopism.ofPair π f) = d) {e x : Fin 3 → α} :
    inStepOrbitBool π f d e x = true ↔ x ∈ entryOrbit (Paratopism.ofPair π f) e := by
  simp only [inStepOrbitBool, List.any_eq_true, List.mem_range, decide_eq_true_eq,
    mem_entryOrbit_iff, hd]
  refine ⟨fun ⟨k, hk, h0, h1, h2⟩ ↦
      ⟨k, by omega, by rw [ofPair_pow_smul_eq_iterate]; exact finThree_ext h0 h1 h2⟩,
    fun ⟨k, hk, hEq⟩ ↦ ?_⟩
  rw [ofPair_pow_smul_eq_iterate] at hEq
  exact ⟨k, by omega, congrFun hEq 0, congrFun hEq 1, congrFun hEq 2⟩

private def bitradeCondBool {α : Type*} [DecidableEq α] (π : Equiv.Perm (Fin 3))
    (f : Fin 3 → Equiv.Perm α) (d : ℕ) (e : Fin 3 → α) : Bool :=
  (List.range d).any fun j ↦
    let k₀ := j + 1
    let s := stepTriple π f
    decide ((s e 0 = e 0 ∧ s e 1 ≠ e 1 ∧ (s^[k₀] e) 1 = e 1 ∧ (s^[d - k₀ + 1] e) 2 = e 2) ∨
      (s e 1 = e 1 ∧ s e 0 ≠ e 0 ∧ (s^[k₀] e) 0 = e 0 ∧ (s^[d - k₀ + 1] e) 2 = e 2))

private lemma bitradeCondBool_eq_true_iff {α : Type*} [DecidableEq α]
    {π : Equiv.Perm (Fin 3)} {f : Fin 3 → Equiv.Perm α} {d : ℕ}
    (hd : orderOf (Paratopism.ofPair π f) = d) {e : Fin 3 → α} :
    bitradeCondBool π f d e = true ↔ SatisfiesBitradeCond (Paratopism.ofPair π f) e := by
  simp only [bitradeCondBool, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  rw [satisfiesBitradeCond_iff]
  simp only [satisfiesBitradeCondA_iff, satisfiesBitradeCondB_iff, Set.mem_sdiff, mem_fixRow_iff,
    mem_fixCol_iff, mem_fixSym_iff, ofPair_smul_eq_stepTriple, ofPair_pow_smul_eq_iterate, hd]
  constructor
  · rintro ⟨j, hj, ⟨hr, hnc, hc, hs⟩ | ⟨hc, hnr, hr, hs⟩⟩
    · exact Or.inl ⟨j + 1, by omega, by omega, ⟨hr, hnc⟩, hc, hs⟩
    · exact Or.inr ⟨j + 1, by omega, by omega, ⟨hc, hnr⟩, hr, hs⟩
  · rintro (⟨k₀, hk1, hkd, ⟨hr, hnc⟩, hc, hs⟩ | ⟨k₀, hk1, hkd, ⟨hc, hnr⟩, hr, hs⟩)
    · refine ⟨k₀ - 1, by omega, Or.inl ?_⟩
      simpa [show k₀ - 1 + 1 = k₀ by omega] using And.intro hr ⟨hnc, hc, hs⟩
    · refine ⟨k₀ - 1, by omega, Or.inr ?_⟩
      simpa [show k₀ - 1 + 1 = k₀ by omega] using And.intro hc ⟨hnr, hr, hs⟩

private lemma filledCellCount_le_ncard_entryOrbits {α : Type*} [Fintype α]
    {Θ : Paratopism α} {L : LatinSquare α} {P : α → α → Option α}
    (hP : P ∈ thetaCriticalSets Θ L) :
    LatinSquare.filledCellCount P ≤ (entryOrbits Θ L).ncard := by
  classical
  have hCrit : IsThetaCriticalSet Θ P L := mem_thetaCriticalSets_iff.mp hP
  obtain ⟨hU, _⟩ := isThetaCriticalSet_iff.mp hCrit
  obtain ⟨hComp, hUniq⟩ := isUniquelyThetaCompletableTo_iff.mp hU
  obtain ⟨_, _, hExtL⟩ := isThetaCompletableTo_iff.mp hComp
  have hinj : Set.InjOn (entryOrbit Θ) (partialTripleSet P) := by
    intro e₁ he₁ e₂ he₂ horb
    by_contra hne
    have he₁P : P (e₁ 0) (e₁ 1) = some (e₁ 2) := mem_partialTripleSet_iff.mp he₁
    have he₂P : P (e₂ 0) (e₂ 1) = some (e₂ 2) := mem_partialTripleSet_iff.mp he₂
    have hcell_ne : (e₁ 0, e₁ 1) ≠ (e₂ 0, e₂ 1) := fun hrc ↦ by
      rcases Prod.mk.inj hrc with ⟨h0, h1⟩
      exact hne (finThree_ext h0 h1 (Option.some.inj (he₁P.symm.trans (h0 ▸ h1 ▸ he₂P))))
    obtain ⟨_, hEr⟩ := isThetaCriticalSet_iff_eraseCell.mp hCrit
    obtain ⟨L', hL'Θ, hneL', hExt'⟩ := hEr (e₂ 0) (e₂ 1) (by simp [he₂P])
    have he₁L' : e₁ ∈ L'.tripleSet :=
      hExt' (e₁ 0) (e₁ 1) (e₁ 2) (by rwa [LatinSquare.eraseCell_ne _ hcell_ne])
    have he₂L' : L' (e₂ 0) (e₂ 1) = e₂ 2 :=
      entryOrbit_subset_tripleSet hL'Θ he₁L' (horb ▸ self_mem_entryOrbit Θ e₂)
    have hPExtL' : PartialExtends P L' := fun r c s hrs ↦ by
      by_cases hrc : (r, c) = (e₂ 0, e₂ 1)
      · rcases Prod.mk.inj hrc with ⟨rfl, rfl⟩
        exact Option.some.inj (hrs.symm.trans he₂P) ▸ he₂L'
      · exact hExt' r c s (by rwa [LatinSquare.eraseCell_ne _ hrc])
    exact hneL' (hUniq L' hL'Θ hPExtL')
  have hsub : (entryOrbit Θ) '' partialTripleSet P ⊆ entryOrbits Θ L := by
    rintro _ ⟨e, he, rfl⟩
    exact mem_entryOrbits_iff.mpr ⟨e, partialExtends_iff_partialTripleSet_subset.mp hExtL he, rfl⟩
  rw [filledCellCount_eq_ncard_partialTripleSet, ← hinj.ncard_image]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

/-! ### Order-`4` upper-bound attainment example -/

/-- The `4`-cycle $(0\;1\;2\;3) \in S_4$ sending $0 \mapsto 1 \mapsto 2 \mapsto 3 \mapsto 0$. -/
def cycle0123 : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3

lemma cycle0123_def :
    cycle0123 = Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 := by rfl

/-- The paratopism $((0\,1); (1, (0\,1\,2\,3), (0\,1)(2\,3))) \in S_3 \wr S_4$. -/
def ex210Theta : Paratopism (Fin 4) :=
  Paratopism.ofPair (Equiv.swap 0 1) ![1, cycle0123, Equiv.swap 0 1 * Equiv.swap 2 3]

lemma ex210Theta_def :
    ex210Theta =
      Paratopism.ofPair (Equiv.swap 0 1) ![1, cycle0123, Equiv.swap 0 1 * Equiv.swap 2 3] := by rfl

/-- The order-`4` Latin square `![![0, 2, 3, 1], ![1, 0, 2, 3], ![3, 1, 0, 2], ![2, 3, 1, 0]]`
attaining $\mathrm{scs}_\Theta(L) = \mathrm{lcs}_\Theta(L) = |\mathrm{Orb}_\Theta(L)| = 2$. -/
def ex210Square : LatinSquare (Fin 4) :=
  LatinSquare.ofIsLatinRectangle
    (L := ![![0, 2, 3, 1], ![1, 0, 2, 3], ![3, 1, 0, 2], ![2, 3, 1, 0]])
    (isLatinRectangle_iff.mpr ⟨by decide, by decide⟩)

@[simp]
lemma ex210Square_apply (r c : Fin 4) :
    ex210Square r c =
      (![![0, 2, 3, 1], ![1, 0, 2, 3], ![3, 1, 0, 2], ![2, 3, 1, 0]] :
        Fin 4 → Fin 4 → Fin 4) r c := by rfl

/-- `ex210Theta` has group order `8`. -/
theorem orderOf_ex210Theta : orderOf ex210Theta = 8 := by
  refine orderOf_eq_eight_of_pow ?_ ?_
  · rw [ex210Theta_def]
    refine ofPair_pow_eq_one_of_stepTriple _ _ 8 (by decide) ?_
    rw [cycle0123_def]; decide
  · intro h
    have h0 : ((ex210Theta ^ 4) • (![0, 0, 0] : Fin 3 → Fin 4)) 0 = 0 := by simp [h]
    rw [ex210Theta_def, ofPair_pow_smul_eq_iterate, cycle0123_def] at h0
    revert h0; decide

/-- `ex210Square` belongs to `fixedLatinSquares ex210Theta`. -/
theorem ex210Square_mem_fixedLatinSquares : ex210Square ∈ fixedLatinSquares ex210Theta := by
  rw [mem_fixedLatinSquares_iff, mem_autoparatopismGroup_iff_forall_row_col]
  simp only [ex210Theta_def, ofPair_smul_eq_stepTriple, ex210Square_apply, cycle0123_def]
  decide

/-- `ex210Theta` belongs to `aparSwapSubgroup ex210Square`. -/
theorem ex210Theta_mem_aparSwapSubgroup : ex210Theta ∈ aparSwapSubgroup ex210Square :=
  mem_aparSwapSubgroup_iff.mpr
    ⟨mem_fixedLatinSquares_iff.mp ex210Square_mem_fixedLatinSquares,
      Or.inr (by simp [ex210Theta_def])⟩

private lemma entryOrbits_ex210_eq_pair :
    entryOrbits ex210Theta ex210Square =
      {entryOrbit ex210Theta ![0, 0, 0], entryOrbit ex210Theta ![0, 1, 2]} := by
  have hd : orderOf (Paratopism.ofPair (Equiv.swap 0 1)
      ![1, cycle0123, Equiv.swap 0 1 * Equiv.swap 2 3]) = 8 :=
    ex210Theta_def ▸ orderOf_ex210Theta
  have hbool : ∀ r c : Fin 4,
      inStepOrbitBool (Equiv.swap 0 1) ![1, cycle0123, Equiv.swap 0 1 * Equiv.swap 2 3] 8
          ![0, 0, 0] ![r, c, ex210Square r c] = true ∨
        inStepOrbitBool (Equiv.swap 0 1) ![1, cycle0123, Equiv.swap 0 1 * Equiv.swap 2 3] 8
          ![0, 1, 2] ![r, c, ex210Square r c] = true := by
    simp only [ex210Square_apply, cycle0123_def]; decide
  ext O
  simp only [mem_entryOrbits_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨e, he, rfl⟩
    have he' : e = ![e 0, e 1, ex210Square (e 0) (e 1)] :=
      finThree_ext rfl rfl (LatinSquare.mem_tripleSet_iff.mp he).symm
    rw [he']
    rcases hbool (e 0) (e 1) with h1 | h2
    · exact Or.inl (entryOrbit_eq_of_mem (ex210Theta_def ▸ (inStepOrbitBool_eq_true_iff hd).mp h1))
    · exact Or.inr (entryOrbit_eq_of_mem (ex210Theta_def ▸ (inStepOrbitBool_eq_true_iff hd).mp h2))
  · rintro (rfl | rfl)
    · exact ⟨![0, 0, 0], by rw [LatinSquare.mem_tripleSet_iff, ex210Square_apply]; decide, rfl⟩
    · exact ⟨![0, 1, 2], by rw [LatinSquare.mem_tripleSet_iff, ex210Square_apply]; decide, rfl⟩

private lemma entryOrbit_ex210_ne :
    entryOrbit ex210Theta ![0, 0, 0] ≠ entryOrbit ex210Theta ![0, 1, 2] := by
  intro hEq
  have hmem : (![0, 1, 2] : Fin 3 → Fin 4) ∈ entryOrbit ex210Theta ![0, 0, 0] :=
    hEq ▸ self_mem_entryOrbit ex210Theta ![0, 1, 2]
  have hd : orderOf (Paratopism.ofPair (Equiv.swap 0 1)
      ![1, cycle0123, Equiv.swap 0 1 * Equiv.swap 2 3]) = 8 :=
    ex210Theta_def ▸ orderOf_ex210Theta
  rw [ex210Theta_def, ← inStepOrbitBool_eq_true_iff hd, cycle0123_def] at hmem
  revert hmem; decide

/-- `ex210Square` partitions into exactly `2` entry orbits under `ex210Theta`. -/
theorem ncard_entryOrbits_ex210 : (entryOrbits ex210Theta ex210Square).ncard = 2 := by
  rw [entryOrbits_ex210_eq_pair, Set.ncard_pair entryOrbit_ex210_ne]

/-- On `![0, 0, 0]`, `ex210Theta` satisfies the column-first bitrade conditions at `k₀ = 7`. -/
theorem satisfiesBitradeCondB_ex210_000 : SatisfiesBitradeCondB ex210Theta ![0, 0, 0] 7 := by
  rw [satisfiesBitradeCondB_iff, orderOf_ex210Theta]
  simp only [Set.mem_sdiff, mem_fixCol_iff, mem_fixRow_iff, mem_fixSym_iff, ex210Theta_def,
    ofPair_smul_eq_stepTriple, ofPair_pow_smul_eq_iterate, cycle0123_def]
  decide

/-- On `![0, 1, 2]`, `ex210Theta` itself satisfies neither `SatisfiesBitradeCondA` nor
`SatisfiesBitradeCondB` for any `k₀`. -/
theorem not_satisfiesBitradeCond_ex210_012 :
    ¬ SatisfiesBitradeCond ex210Theta ![0, 1, 2] := by
  have hd : orderOf (Paratopism.ofPair (Equiv.swap 0 1)
      ![1, cycle0123, Equiv.swap 0 1 * Equiv.swap 2 3]) = 8 :=
    ex210Theta_def ▸ orderOf_ex210Theta
  rw [ex210Theta_def, ← bitradeCondBool_eq_true_iff hd, cycle0123_def]
  decide

/-- On `![0, 1, 2]`, the coprime generator `ex210Theta ^ 3` satisfies the column-first bitrade
conditions at `k₀ = 7`. -/
theorem satisfiesBitradeCondB_ex210_pow3_012 :
    SatisfiesBitradeCondB (ex210Theta ^ 3) ![0, 1, 2] 7 := by
  have h8 : orderOf ex210Theta = 8 := orderOf_ex210Theta
  have hpow8 : ex210Theta ^ 8 = 1 := h8 ▸ pow_orderOf_eq_one ex210Theta
  have hord3 : orderOf (ex210Theta ^ 3) = 8 := by
    refine orderOf_eq_eight_of_pow (by rw [← pow_mul, mul_comm, pow_mul, hpow8, one_pow]) ?_
    intro h12
    rw [← pow_mul, show (3 * 4 : ℕ) = 8 + 4 by omega, pow_add, hpow8, one_mul] at h12
    have hd4 : orderOf ex210Theta ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr h12
    rw [h8] at hd4; omega
  have hp21 : (ex210Theta ^ 3) ^ 7 = ex210Theta ^ 5 := by
    rw [← pow_mul, show (3 * 7 : ℕ) = 8 * 2 + 5 by omega, pow_add, pow_mul, hpow8, one_pow,
      one_mul]
  have hp6 : (ex210Theta ^ 3) ^ 2 = ex210Theta ^ 6 := by rw [← pow_mul]
  rw [satisfiesBitradeCondB_iff, hord3, show 8 - 7 + 1 = 2 by omega, hp21, hp6]
  simp only [Set.mem_sdiff, mem_fixCol_iff, mem_fixRow_iff, mem_fixSym_iff, ex210Theta_def,
    ofPair_pow_smul_eq_iterate, cycle0123_def]
  decide

private lemma filledCellCount_eq_two_of_mem_thetaCriticalSets_ex210
    {P : Fin 4 → Fin 4 → Option (Fin 4)} (hP : P ∈ thetaCriticalSets ex210Theta ex210Square) :
    LatinSquare.filledCellCount P = 2 := by
  have hpow9 : (ex210Theta ^ 3) ^ 3 = ex210Theta := by
    have hpow8 : ex210Theta ^ 8 = 1 := orderOf_ex210Theta ▸ pow_orderOf_eq_one ex210Theta
    rw [← pow_mul, show (3 * 3 : ℕ) = 8 + 1 by omega, pow_add, hpow8, one_mul, pow_one]
  have hfixed_eq : fixedLatinSquares (ex210Theta ^ 3) = fixedLatinSquares ex210Theta := by
    ext L'; simp only [mem_fixedLatinSquares_iff]
    exact ⟨fun h3 ↦ hpow9 ▸ (autoparatopismGroup L').pow_mem h3 3,
      fun h1 ↦ (autoparatopismGroup L').pow_mem h1 3⟩
  have hP3 : P ∈ thetaCriticalSets (ex210Theta ^ 3) ex210Square := by
    simpa only [mem_thetaCriticalSets_iff, isThetaCriticalSet_iff, isUniquelyThetaCompletable_iff,
      isUniquelyThetaCompletableTo_iff, isThetaCompletableTo_iff, hfixed_eq] using hP
  have h000 : (![0, 0, 0] : Fin 3 → Fin 4) ∈ ex210Square.tripleSet := by
    rw [LatinSquare.mem_tripleSet_iff, ex210Square_apply]; decide
  have h012 : (![0, 1, 2] : Fin 3 → Fin 4) ∈ ex210Square.tripleSet := by
    rw [LatinSquare.mem_tripleSet_iff, ex210Square_apply]; decide
  obtain ⟨x₁, hx₁P, hx₁O⟩ := exists_mem_entryOrbit_of_satisfiesBitradeCond
    ex210Theta_mem_aparSwapSubgroup h000 (Or.inr ⟨7, satisfiesBitradeCondB_ex210_000⟩) hP
  obtain ⟨x₂, hx₂P, hx₂O3⟩ := exists_mem_entryOrbit_of_satisfiesBitradeCond
    ((aparSwapSubgroup ex210Square).pow_mem ex210Theta_mem_aparSwapSubgroup 3) h012
    (Or.inr ⟨7, satisfiesBitradeCondB_ex210_pow3_012⟩) hP3
  have hx₂O : x₂ ∈ entryOrbit ex210Theta ![0, 1, 2] := by
    obtain ⟨k, rfl⟩ := mem_entryOrbit_iff_exists_nat.mp hx₂O3
    exact mem_entryOrbit_iff_exists_nat.mpr ⟨3 * k, by rw [pow_mul]⟩
  have hne : x₁ ≠ x₂ := fun hEq ↦ entryOrbit_ex210_ne <| by
    rw [← entryOrbit_eq_of_mem hx₁O, hEq, entryOrbit_eq_of_mem hx₂O]
  have hsub : ({x₁, x₂} : Set (Fin 3 → Fin 4)) ⊆ partialTripleSet P := by
    rintro y (rfl | rfl) <;> assumption
  have hle : 2 ≤ LatinSquare.filledCellCount P := by
    rw [filledCellCount_eq_ncard_partialTripleSet, ← Set.ncard_pair hne]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  have hge : LatinSquare.filledCellCount P ≤ 2 :=
    (filledCellCount_le_ncard_entryOrbits hP).trans_eq ncard_entryOrbits_ex210
  omega

/-- The smallest `ex210Theta`-critical-set size of `ex210Square` is `2`. -/
theorem scsTheta_ex210 : scsTheta ex210Theta ex210Square = 2 := by
  obtain ⟨P, hP, hcnt⟩ :=
    exists_mem_thetaCriticalSets_filledCellCount_eq_scsTheta ex210Square_mem_fixedLatinSquares
  rw [← hcnt, filledCellCount_eq_two_of_mem_thetaCriticalSets_ex210 hP]

/-- The largest `ex210Theta`-critical-set size of `ex210Square` is `2`. -/
theorem lcsTheta_ex210 : lcsTheta ex210Theta ex210Square = 2 := by
  obtain ⟨P, hP, hcnt⟩ :=
    exists_mem_thetaCriticalSets_filledCellCount_eq_lcsTheta ex210Square_mem_fixedLatinSquares
  rw [← hcnt, filledCellCount_eq_two_of_mem_thetaCriticalSets_ex210 hP]

/-- On `(ex210Theta, ex210Square)`, `scsTheta` attains the entry-orbit count upper bound
`(entryOrbits ex210Theta ex210Square).ncard`. -/
theorem scsTheta_ex210_eq_ncard_entryOrbits :
    scsTheta ex210Theta ex210Square = (entryOrbits ex210Theta ex210Square).ncard := by
  rw [scsTheta_ex210, ncard_entryOrbits_ex210]

/-! ### Bitrade orbit count $\tau_\Theta(L)$, critical-set lower bound, and conjugacy invariance -/

/-- `O` is a bitrade entry orbit of `L` under `Θ` when `O ∈ entryOrbits Θ L` and `O` contains an
entry satisfying `SatisfiesBitradeCond Θ`. -/
def IsBitradeOrbit {α : Type*} (Θ : Paratopism α) (L : LatinSquare α)
    (O : Set (Fin 3 → α)) : Prop :=
  O ∈ entryOrbits Θ L ∧ ∃ e ∈ O, SatisfiesBitradeCond Θ e

lemma isBitradeOrbit_def {α : Type*} (Θ : Paratopism α) (L : LatinSquare α)
    (O : Set (Fin 3 → α)) :
    IsBitradeOrbit Θ L O = (O ∈ entryOrbits Θ L ∧ ∃ e ∈ O, SatisfiesBitradeCond Θ e) := by rfl

@[simp, grind =]
lemma isBitradeOrbit_iff {α : Type*} {Θ : Paratopism α} {L : LatinSquare α}
    {O : Set (Fin 3 → α)} :
    IsBitradeOrbit Θ L O ↔ O ∈ entryOrbits Θ L ∧ ∃ e ∈ O, SatisfiesBitradeCond Θ e := by rfl

/-- Conjugating `Θ₁` by a paratopism `Θ₃` fixing coordinate `2` transports
`SatisfiesBitradeCond Θ₁ e` to `SatisfiesBitradeCond (Θ₃ * Θ₁ * Θ₃⁻¹) (Θ₃ • e)`. -/
theorem satisfiesBitradeCond_smul_of_conj {α : Type*} {Θ₁ Θ₂ Θ₃ : Paratopism α}
    (h₃ : Θ₃.coordPerm 2 = 2) (hconj : Θ₂ = Θ₃ * Θ₁ * Θ₃⁻¹) {e : Fin 3 → α}
    (hcond : SatisfiesBitradeCond Θ₁ e) :
    SatisfiesBitradeCond Θ₂ (Θ₃ • e) := by
  have hord : orderOf Θ₂ = orderOf Θ₁ := hconj ▸ (MulAut.conj Θ₃).orderOf_eq Θ₁
  have hpow_smul : ∀ m : ℕ, (Θ₂ ^ m) • (Θ₃ • e) = Θ₃ • ((Θ₁ ^ m) • e) := fun m ↦ by
    rw [hconj, conj_pow, ← mul_smul, mul_assoc, mul_assoc, inv_mul_cancel, mul_one, mul_smul]
  have hsym_iff : ∀ m : ℕ, Θ₂ ^ m ∈ fixSym (Θ₃ • e) ↔ Θ₁ ^ m ∈ fixSym e := fun m ↦ by
    rw [mem_fixSym_iff, mem_fixSym_iff, hpow_smul, smul_triple_apply_eq_iff, h₃]
  rcases (perm_finThree_eq_one_or_swap_iff_apply_two _).mpr h₃ with h1 | hsw
  · have hrow_iff : ∀ m : ℕ, Θ₂ ^ m ∈ fixRow (Θ₃ • e) ↔ Θ₁ ^ m ∈ fixRow e := fun m ↦ by
      rw [mem_fixRow_iff, mem_fixRow_iff, hpow_smul, smul_triple_apply_eq_iff, h1]; rfl
    have hcol_iff : ∀ m : ℕ, Θ₂ ^ m ∈ fixCol (Θ₃ • e) ↔ Θ₁ ^ m ∈ fixCol e := fun m ↦ by
      rw [mem_fixCol_iff, mem_fixCol_iff, hpow_smul, smul_triple_apply_eq_iff, h1]; rfl
    rcases hcond with ⟨k₀, hk1, hkle, ⟨hr, hnc⟩, hc, hs⟩ | ⟨k₀, hk1, hkle, ⟨hc, hnr⟩, hr, hs⟩
    · exact Or.inl ⟨k₀, hk1, hord ▸ hkle,
        ⟨by simpa using (hrow_iff 1).mpr (by simpa using hr),
          fun h ↦ hnc (by simpa using (hcol_iff 1).mp (by simpa using h))⟩,
        (hcol_iff k₀).mpr hc, (hsym_iff _).mpr (hord ▸ hs)⟩
    · exact Or.inr ⟨k₀, hk1, hord ▸ hkle,
        ⟨by simpa using (hcol_iff 1).mpr (by simpa using hc),
          fun h ↦ hnr (by simpa using (hrow_iff 1).mp (by simpa using h))⟩,
        (hrow_iff k₀).mpr hr, (hsym_iff _).mpr (hord ▸ hs)⟩
  · have hrow_iff : ∀ m : ℕ, Θ₂ ^ m ∈ fixRow (Θ₃ • e) ↔ Θ₁ ^ m ∈ fixCol e := fun m ↦ by
      rw [mem_fixRow_iff, mem_fixCol_iff, hpow_smul, smul_triple_apply_eq_iff, hsw]; rfl
    have hcol_iff : ∀ m : ℕ, Θ₂ ^ m ∈ fixCol (Θ₃ • e) ↔ Θ₁ ^ m ∈ fixRow e := fun m ↦ by
      rw [mem_fixCol_iff, mem_fixRow_iff, hpow_smul, smul_triple_apply_eq_iff, hsw]; rfl
    rcases hcond with ⟨k₀, hk1, hkle, ⟨hr, hnc⟩, hc, hs⟩ | ⟨k₀, hk1, hkle, ⟨hc, hnr⟩, hr, hs⟩
    · exact Or.inr ⟨k₀, hk1, hord ▸ hkle,
        ⟨by simpa using (hcol_iff 1).mpr (by simpa using hr),
          fun h ↦ hnc (by simpa using (hrow_iff 1).mp (by simpa using h))⟩,
        (hrow_iff k₀).mpr hc, (hsym_iff _).mpr (hord ▸ hs)⟩
    · exact Or.inl ⟨k₀, hk1, hord ▸ hkle,
        ⟨by simpa using (hrow_iff 1).mpr (by simpa using hc),
          fun h ↦ hnr (by simpa using (hcol_iff 1).mp (by simpa using h))⟩,
        (hcol_iff k₀).mpr hr, (hsym_iff _).mpr (hord ▸ hs)⟩

/-- Within any `O ∈ entryOrbits Θ L` for `Θ ∈ aparSwapSubgroup L` on a finite carrier, one entry
of `O` satisfies `SatisfiesBitradeCond Θ` iff every entry of `O` satisfies
`SatisfiesBitradeCond Θ`. -/
theorem exists_satisfiesBitradeCond_iff_forall_of_mem_entryOrbits {α : Type*} [Finite α]
    {L : LatinSquare α} {Θ : Paratopism α} (hΘ : Θ ∈ aparSwapSubgroup L)
    {O : Set (Fin 3 → α)} (hO : O ∈ entryOrbits Θ L) :
    (∃ e ∈ O, SatisfiesBitradeCond Θ e) ↔ ∀ e ∈ O, SatisfiesBitradeCond Θ e := by
  obtain ⟨_, h2⟩ := mem_aparSwapSubgroup_iff_coordPerm_two.mp hΘ
  obtain ⟨e₀, _, rfl⟩ := mem_entryOrbits_iff.mp hO
  constructor
  · rintro ⟨e₁, he₁, hcond₁⟩ e₂ he₂
    have heq : entryOrbit Θ e₁ = entryOrbit Θ e₀ := entryOrbit_eq_of_mem he₁
    obtain ⟨m, rfl⟩ := mem_entryOrbit_iff_exists_nat.mp (heq.symm ▸ he₂)
    have hconj : Θ = Θ ^ m * Θ * (Θ ^ m)⁻¹ := by
      rw [← pow_succ, pow_succ', mul_assoc, mul_inv_cancel, mul_one]
    exact satisfiesBitradeCond_smul_of_conj (coordPerm_pow_two h2 m) hconj hcond₁
  · exact fun hall ↦ ⟨e₀, self_mem_entryOrbit Θ e₀, hall e₀ (self_mem_entryOrbit Θ e₀)⟩

/-- Number $\tau_\Theta(L)$ of distinct bitrade entry orbits in `entryOrbits Θ L`. -/
noncomputable def tauTheta {α : Type*} (Θ : Paratopism α) (L : LatinSquare α) : ℕ :=
  {O | IsBitradeOrbit Θ L O}.ncard

lemma tauTheta_def {α : Type*} (Θ : Paratopism α) (L : LatinSquare α) :
    tauTheta Θ L = {O | IsBitradeOrbit Θ L O}.ncard := by rfl

/-- On `(ex210Theta, ex210Square)`, only the orbit of `![0, 0, 0]` satisfies
`SatisfiesBitradeCond ex210Theta`, so `tauTheta ex210Theta ex210Square = 1`. -/
theorem tauTheta_ex210 : tauTheta ex210Theta ex210Square = 1 := by
  have hset : {O | IsBitradeOrbit ex210Theta ex210Square O} =
      {entryOrbit ex210Theta ![0, 0, 0]} := by
    ext O
    simp only [Set.mem_ofPred_eq, isBitradeOrbit_iff, entryOrbits_ex210_eq_pair,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl, e, he, hcond⟩
      · rfl
      · have hO : entryOrbit ex210Theta ![0, 1, 2] ∈ entryOrbits ex210Theta ex210Square := by
          rw [entryOrbits_ex210_eq_pair]; exact Or.inr rfl
        have hall := (exists_satisfiesBitradeCond_iff_forall_of_mem_entryOrbits
          ex210Theta_mem_aparSwapSubgroup hO).mp ⟨e, he, hcond⟩
        exact (not_satisfiesBitradeCond_ex210_012
          (hall ![0, 1, 2] (self_mem_entryOrbit _ _))).elim
    · rintro rfl
      exact ⟨Or.inl rfl, ![0, 0, 0], self_mem_entryOrbit _ _,
        Or.inr ⟨7, satisfiesBitradeCondB_ex210_000⟩⟩
  rw [tauTheta_def, hset, Set.ncard_singleton]

/-- For every finite Latin square `L` and every `Θ ∈ aparSwapSubgroup L`, the bitrade orbit count
`tauTheta Θ L` is a lower bound on the smallest $\Theta$-critical-set size `scsTheta Θ L`. -/
theorem tauTheta_le_scsTheta {α : Type*} [Fintype α] {L : LatinSquare α} {Θ : Paratopism α}
    (hΘ : Θ ∈ aparSwapSubgroup L) :
    tauTheta Θ L ≤ scsTheta Θ L := by
  have hL : L ∈ fixedLatinSquares Θ :=
    mem_fixedLatinSquares_iff.mpr (mem_aparSwapSubgroup_iff.mp hΘ).1
  obtain ⟨P, hP, hcnt⟩ := exists_mem_thetaCriticalSets_filledCellCount_eq_scsTheta hL
  have hsub : {O | IsBitradeOrbit Θ L O} ⊆ (entryOrbit Θ) '' partialTripleSet P := by
    rintro O hO
    obtain ⟨hOorb, e, he, hcond⟩ := isBitradeOrbit_iff.mp hO
    obtain ⟨e₀, he₀, rfl⟩ := mem_entryOrbits_iff.mp hOorb
    have heL : e ∈ L.tripleSet := entryOrbit_subset_tripleSet hL he₀ he
    obtain ⟨x, hxP, hxO⟩ := exists_mem_entryOrbit_of_satisfiesBitradeCond hΘ heL hcond hP
    exact ⟨x, hxP, by rw [entryOrbit_eq_of_mem hxO, entryOrbit_eq_of_mem he]⟩
  rw [tauTheta_def, ← hcnt, filledCellCount_eq_ncard_partialTripleSet]
  exact (Set.ncard_le_ncard hsub ((Set.toFinite _).image _)).trans
    (Set.ncard_image_le (Set.toFinite _))

private lemma tauTheta_le_of_conj_mem_aparSwapSubgroup {α : Type*} [Finite α]
    {L : LatinSquare α} {Θ₁ Θ₂ Θ₃ : Paratopism α} (h₃ : Θ₃ ∈ aparSwapSubgroup L)
    (hconj : Θ₂ = Θ₃ * Θ₁ * Θ₃⁻¹) :
    tauTheta Θ₁ L ≤ tauTheta Θ₂ L := by
  obtain ⟨h₃L, h₃2⟩ := mem_aparSwapSubgroup_iff_coordPerm_two.mp h₃
  have hord : orderOf Θ₂ = orderOf Θ₁ := hconj ▸ (MulAut.conj Θ₃).orderOf_eq Θ₁
  have hpow_smul : ∀ (k : ℕ) (e : Fin 3 → α), (Θ₂ ^ k) • (Θ₃ • e) = Θ₃ • ((Θ₁ ^ k) • e) :=
    fun k e ↦ by
      rw [hconj, conj_pow, ← mul_smul, mul_assoc, mul_assoc, inv_mul_cancel, mul_one, mul_smul]
  have horb_img : ∀ e : Fin 3 → α,
      (Θ₃ • ·) '' entryOrbit Θ₁ e = entryOrbit Θ₂ (Θ₃ • e) := fun e ↦ by
    ext y; simp only [Set.mem_image, mem_entryOrbit_iff, hord]
    constructor
    · rintro ⟨x, ⟨k, hk, rfl⟩, rfl⟩
      exact ⟨k, hk, hpow_smul k e⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨Θ₁ ^ k • e, ⟨k, hk, rfl⟩, (hpow_smul k e).symm⟩
  have hmap : ((fun O ↦ (Θ₃ • ·) '' O) '' {O | IsBitradeOrbit Θ₁ L O}) ⊆
      {O | IsBitradeOrbit Θ₂ L O} := by
    rintro _ ⟨O, hO, rfl⟩
    obtain ⟨hOorb, e, he, hcond⟩ := isBitradeOrbit_iff.mp hO
    obtain ⟨e₀, he₀, rfl⟩ := mem_entryOrbits_iff.mp hOorb
    refine isBitradeOrbit_iff.mpr
      ⟨?_, Θ₃ • e, ⟨e, he, rfl⟩, satisfiesBitradeCond_smul_of_conj h₃2 hconj hcond⟩
    dsimp only
    rw [horb_img]
    refine mem_entryOrbits_iff.mpr ⟨Θ₃ • e₀, ?_, rfl⟩
    rw [← mem_autoparatopismGroup_iff_tripleSet.mp h₃L]
    exact ⟨e₀, he₀, rfl⟩
  have hinj : Function.Injective (fun O : Set (Fin 3 → α) ↦ (Θ₃ • ·) '' O) :=
    Set.image_injective.mpr (MulAction.injective Θ₃)
  rw [tauTheta_def, tauTheta_def, ← Set.ncard_image_of_injective _ hinj]
  exact Set.ncard_le_ncard hmap (Set.toFinite _)

/-- Unbundled conjugacy invariance of `tauTheta` within `aparSwapSubgroup L`: if
`Θ₂ = Θ₃ * Θ₁ * Θ₃⁻¹` for some `Θ₃ ∈ aparSwapSubgroup L`, then
`tauTheta Θ₁ L = tauTheta Θ₂ L`. -/
theorem tauTheta_eq_of_conj_mem_aparSwapSubgroup {α : Type*} [Finite α] {L : LatinSquare α}
    {Θ₁ Θ₂ : Paratopism α} (h : ∃ Θ₃ ∈ aparSwapSubgroup L, Θ₂ = Θ₃ * Θ₁ * Θ₃⁻¹) :
    tauTheta Θ₁ L = tauTheta Θ₂ L := by
  obtain ⟨Θ₃, h₃, hconj⟩ := h
  have hconj_inv : Θ₁ = Θ₃⁻¹ * Θ₂ * (Θ₃⁻¹)⁻¹ := by simp [hconj, mul_assoc]
  exact le_antisymm (tauTheta_le_of_conj_mem_aparSwapSubgroup h₃ hconj)
    (tauTheta_le_of_conj_mem_aparSwapSubgroup ((aparSwapSubgroup L).inv_mem h₃) hconj_inv)

/-- Conjugacy invariance of `tauTheta` for conjugate elements of the subgroup
`aparSwapSubgroup L`. -/
theorem tauTheta_eq_of_isConj_aparSwapSubgroup {α : Type*} [Finite α] {L : LatinSquare α}
    {Θ₁ Θ₂ : aparSwapSubgroup L} (hconj : IsConj Θ₁ Θ₂) :
    tauTheta (Θ₁ : Paratopism α) L = tauTheta (Θ₂ : Paratopism α) L := by
  obtain ⟨Θ₃, hEq⟩ := isConj_iff.mp hconj
  exact tauTheta_eq_of_conj_mem_aparSwapSubgroup
    ⟨Θ₃.1, Θ₃.2, congrArg Subtype.val hEq.symm⟩

/-! ### Non-conjugacy witness on $L_{6.1}$ via $\tau_\Theta(L)$ -/

/-- The `4`-cycle $(2\;3\;5\;4) \in S_6$ sending $2 \mapsto 3 \mapsto 5 \mapsto 4 \mapsto 2$ and
fixing `0` and `1` (0-indexed version of $(3\;4\;6\;5)$). -/
def cycle2354 : Equiv.Perm (Fin 6) :=
  Equiv.swap 2 3 * Equiv.swap 3 5 * Equiv.swap 5 4

lemma cycle2354_def :
    cycle2354 = Equiv.swap 2 3 * Equiv.swap 3 5 * Equiv.swap 5 4 := by rfl

/-- The representative order-`6` Latin square $L_{6.1}$ on `Fin 6`. -/
def latinSquare6_1 : LatinSquare (Fin 6) :=
  LatinSquare.ofIsLatinRectangle
    (L := ![![0, 1, 2, 3, 4, 5], ![1, 0, 3, 2, 5, 4], ![2, 4, 5, 0, 3, 1],
      ![3, 5, 4, 1, 2, 0], ![4, 2, 0, 5, 1, 3], ![5, 3, 1, 4, 0, 2]])
    (isLatinRectangle_iff.mpr ⟨by decide, by decide⟩)

@[simp]
lemma latinSquare6_1_apply (r c : Fin 6) :
    latinSquare6_1 r c =
      (![![0, 1, 2, 3, 4, 5], ![1, 0, 3, 2, 5, 4], ![2, 4, 5, 0, 3, 1],
        ![3, 5, 4, 1, 2, 0], ![4, 2, 0, 5, 1, 3], ![5, 3, 1, 4, 0, 2]] :
        Fin 6 → Fin 6 → Fin 6) r c := by rfl

/-- The first order-`4` autoparatopism
`((0 1); ((3 4), (0 1)(2 3 5 4), (0 1)(2 3 5 4)))` of the order-`6` Latin square
`latinSquare6_1`. -/
def ex213Theta1 : Paratopism (Fin 6) :=
  Paratopism.ofPair (Equiv.swap 0 1)
    ![Equiv.swap 3 4, Equiv.swap 0 1 * cycle2354, Equiv.swap 0 1 * cycle2354]

lemma ex213Theta1_def :
    ex213Theta1 =
      Paratopism.ofPair (Equiv.swap 0 1)
        ![Equiv.swap 3 4, Equiv.swap 0 1 * cycle2354, Equiv.swap 0 1 * cycle2354] := by rfl

/-- The second order-`4` autoparatopism
`((0 1); ((0 1)(2 3 5 4), (2 5), (0 1)(2 3 5 4)))` of the order-`6` Latin square
`latinSquare6_1`. -/
def ex213Theta2 : Paratopism (Fin 6) :=
  Paratopism.ofPair (Equiv.swap 0 1)
    ![Equiv.swap 0 1 * cycle2354, Equiv.swap 2 5, Equiv.swap 0 1 * cycle2354]

lemma ex213Theta2_def :
    ex213Theta2 =
      Paratopism.ofPair (Equiv.swap 0 1)
        ![Equiv.swap 0 1 * cycle2354, Equiv.swap 2 5, Equiv.swap 0 1 * cycle2354] := by rfl

/-- `ex213Theta1` belongs to `aparSwapSubgroup latinSquare6_1`. -/
theorem ex213Theta1_mem_aparSwapSubgroup :
    ex213Theta1 ∈ aparSwapSubgroup latinSquare6_1 := by
  rw [mem_aparSwapSubgroup_iff]
  refine ⟨?_, Or.inr (by simp [ex213Theta1_def])⟩
  rw [mem_autoparatopismGroup_iff_forall_row_col]
  simp only [ex213Theta1_def, ofPair_smul_eq_stepTriple, latinSquare6_1_apply, cycle2354_def]
  decide

/-- `ex213Theta2` belongs to `aparSwapSubgroup latinSquare6_1`. -/
theorem ex213Theta2_mem_aparSwapSubgroup :
    ex213Theta2 ∈ aparSwapSubgroup latinSquare6_1 := by
  rw [mem_aparSwapSubgroup_iff]
  refine ⟨?_, Or.inr (by simp [ex213Theta2_def])⟩
  rw [mem_autoparatopismGroup_iff_forall_row_col]
  simp only [ex213Theta2_def, ofPair_smul_eq_stepTriple, latinSquare6_1_apply, cycle2354_def]
  decide

private lemma orderOf_ex213Theta1 : orderOf ex213Theta1 = 4 := by
  refine orderOf_eq_four_of_pow ?_ ?_
  · rw [ex213Theta1_def]
    refine ofPair_pow_eq_one_of_stepTriple _ _ 4 (by decide) ?_
    rw [cycle2354_def]; decide
  · intro h
    have h0 : ((ex213Theta1 ^ 2) • (![0, 0, 0] : Fin 3 → Fin 6)) 0 = 0 := by simp [h]
    rw [ex213Theta1_def, ofPair_pow_smul_eq_iterate, cycle2354_def] at h0
    revert h0; decide

private lemma orderOf_ex213Theta2 : orderOf ex213Theta2 = 4 := by
  refine orderOf_eq_four_of_pow ?_ ?_
  · rw [ex213Theta2_def]
    refine ofPair_pow_eq_one_of_stepTriple _ _ 4 (by decide) ?_
    rw [cycle2354_def]; decide
  · intro h
    have h0 : ((ex213Theta2 ^ 2) • (![0, 0, 0] : Fin 3 → Fin 6)) 0 = 0 := by simp [h]
    rw [ex213Theta2_def, ofPair_pow_smul_eq_iterate, cycle2354_def] at h0
    revert h0; decide

/-- `latinSquare6_1` has exactly `1` bitrade orbit under `ex213Theta1`, namely the orbit of
`![0, 0, 0]`. -/
theorem tauTheta_ex213Theta1 : tauTheta ex213Theta1 latinSquare6_1 = 1 := by
  let f₁ : Fin 3 → Equiv.Perm (Fin 6) :=
    ![Equiv.swap 3 4, Equiv.swap 0 1 * cycle2354, Equiv.swap 0 1 * cycle2354]
  have hd : orderOf (Paratopism.ofPair (Equiv.swap 0 1) f₁) = 4 :=
    ex213Theta1_def ▸ orderOf_ex213Theta1
  have h000_cond : SatisfiesBitradeCond ex213Theta1 ![0, 0, 0] := by
    rw [ex213Theta1_def, ← bitradeCondBool_eq_true_iff hd]
    dsimp only [f₁]; rw [cycle2354_def]; decide
  have hbool : ∀ r c : Fin 6,
      bitradeCondBool (Equiv.swap 0 1) f₁ 4 ![r, c, latinSquare6_1 r c] = true →
        inStepOrbitBool (Equiv.swap 0 1) f₁ 4 ![0, 0, 0] ![r, c, latinSquare6_1 r c] = true := by
    dsimp only [f₁]; simp only [latinSquare6_1_apply, cycle2354_def]; decide
  have hLfixed : latinSquare6_1 ∈ fixedLatinSquares ex213Theta1 :=
    mem_fixedLatinSquares_iff.mpr (mem_aparSwapSubgroup_iff.mp ex213Theta1_mem_aparSwapSubgroup).1
  have hset : {O | IsBitradeOrbit ex213Theta1 latinSquare6_1 O} =
      {entryOrbit ex213Theta1 ![0, 0, 0]} := by
    ext O
    simp only [Set.mem_ofPred_eq, isBitradeOrbit_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hOorb, e, he, hcond⟩
      obtain ⟨e₀, he₀, rfl⟩ := mem_entryOrbits_iff.mp hOorb
      have heL : e ∈ latinSquare6_1.tripleSet := entryOrbit_subset_tripleSet hLfixed he₀ he
      have he' : e = ![e 0, e 1, latinSquare6_1 (e 0) (e 1)] :=
        finThree_ext rfl rfl (LatinSquare.mem_tripleSet_iff.mp heL).symm
      rw [← entryOrbit_eq_of_mem he, he']
      have hcb : bitradeCondBool (Equiv.swap 0 1) f₁ 4
          ![e 0, e 1, latinSquare6_1 (e 0) (e 1)] = true :=
        (bitradeCondBool_eq_true_iff hd).mpr (ex213Theta1_def ▸ he' ▸ hcond)
      exact entryOrbit_eq_of_mem
        (ex213Theta1_def ▸ (inStepOrbitBool_eq_true_iff hd).mp (hbool (e 0) (e 1) hcb))
    · rintro rfl
      refine ⟨mem_entryOrbits_iff.mpr ⟨![0, 0, 0], ?_, rfl⟩,
        ![0, 0, 0], self_mem_entryOrbit _ _, h000_cond⟩
      rw [LatinSquare.mem_tripleSet_iff, latinSquare6_1_apply]; decide
  rw [tauTheta_def, hset, Set.ncard_singleton]

/-- `latinSquare6_1` has exactly `3` bitrade orbits under `ex213Theta2`, generated by
`![0, 0, 0]`, `![2, 3, 0]`, and `![4, 2, 0]`. -/
theorem tauTheta_ex213Theta2 : tauTheta ex213Theta2 latinSquare6_1 = 3 := by
  let f₂ : Fin 3 → Equiv.Perm (Fin 6) :=
    ![Equiv.swap 0 1 * cycle2354, Equiv.swap 2 5, Equiv.swap 0 1 * cycle2354]
  have hd : orderOf (Paratopism.ofPair (Equiv.swap 0 1) f₂) = 4 :=
    ex213Theta2_def ▸ orderOf_ex213Theta2
  have hcond_000 : SatisfiesBitradeCond ex213Theta2 ![0, 0, 0] := by
    rw [ex213Theta2_def, ← bitradeCondBool_eq_true_iff hd]
    dsimp only [f₂]; rw [cycle2354_def]; decide
  have hcond_230 : SatisfiesBitradeCond ex213Theta2 ![2, 3, 0] := by
    rw [ex213Theta2_def, ← bitradeCondBool_eq_true_iff hd]
    dsimp only [f₂]; rw [cycle2354_def]; decide
  have hcond_420 : SatisfiesBitradeCond ex213Theta2 ![4, 2, 0] := by
    rw [ex213Theta2_def, ← bitradeCondBool_eq_true_iff hd]
    dsimp only [f₂]; rw [cycle2354_def]; decide
  have hbool : ∀ r c : Fin 6,
      bitradeCondBool (Equiv.swap 0 1) f₂ 4 ![r, c, latinSquare6_1 r c] = true →
        inStepOrbitBool (Equiv.swap 0 1) f₂ 4 ![0, 0, 0] ![r, c, latinSquare6_1 r c] = true ∨
          inStepOrbitBool (Equiv.swap 0 1) f₂ 4 ![2, 3, 0] ![r, c, latinSquare6_1 r c] = true ∨
          inStepOrbitBool (Equiv.swap 0 1) f₂ 4 ![4, 2, 0] ![r, c, latinSquare6_1 r c] = true := by
    dsimp only [f₂]; simp only [latinSquare6_1_apply, cycle2354_def]; decide
  have hLfixed : latinSquare6_1 ∈ fixedLatinSquares ex213Theta2 :=
    mem_fixedLatinSquares_iff.mpr (mem_aparSwapSubgroup_iff.mp ex213Theta2_mem_aparSwapSubgroup).1
  have hset : {O | IsBitradeOrbit ex213Theta2 latinSquare6_1 O} =
      {entryOrbit ex213Theta2 ![0, 0, 0], entryOrbit ex213Theta2 ![2, 3, 0],
        entryOrbit ex213Theta2 ![4, 2, 0]} := by
    ext O
    simp only [Set.mem_ofPred_eq, isBitradeOrbit_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hOorb, e, he, hcond⟩
      obtain ⟨e₀, he₀, rfl⟩ := mem_entryOrbits_iff.mp hOorb
      have heL : e ∈ latinSquare6_1.tripleSet := entryOrbit_subset_tripleSet hLfixed he₀ he
      have he' : e = ![e 0, e 1, latinSquare6_1 (e 0) (e 1)] :=
        finThree_ext rfl rfl (LatinSquare.mem_tripleSet_iff.mp heL).symm
      rw [← entryOrbit_eq_of_mem he, he']
      have hcb : bitradeCondBool (Equiv.swap 0 1) f₂ 4
          ![e 0, e 1, latinSquare6_1 (e 0) (e 1)] = true :=
        (bitradeCondBool_eq_true_iff hd).mpr (ex213Theta2_def ▸ he' ▸ hcond)
      rcases hbool (e 0) (e 1) hcb with h1 | h2 | h3
      · exact Or.inl (entryOrbit_eq_of_mem
          (ex213Theta2_def ▸ (inStepOrbitBool_eq_true_iff hd).mp h1))
      · exact Or.inr (Or.inl (entryOrbit_eq_of_mem
          (ex213Theta2_def ▸ (inStepOrbitBool_eq_true_iff hd).mp h2)))
      · exact Or.inr (Or.inr (entryOrbit_eq_of_mem
          (ex213Theta2_def ▸ (inStepOrbitBool_eq_true_iff hd).mp h3)))
    · rintro (rfl | rfl | rfl)
      · refine ⟨mem_entryOrbits_iff.mpr ⟨![0, 0, 0], ?_, rfl⟩,
          ![0, 0, 0], self_mem_entryOrbit _ _, hcond_000⟩
        rw [LatinSquare.mem_tripleSet_iff, latinSquare6_1_apply]; decide
      · refine ⟨mem_entryOrbits_iff.mpr ⟨![2, 3, 0], ?_, rfl⟩,
          ![2, 3, 0], self_mem_entryOrbit _ _, hcond_230⟩
        rw [LatinSquare.mem_tripleSet_iff, latinSquare6_1_apply]; decide
      · refine ⟨mem_entryOrbits_iff.mpr ⟨![4, 2, 0], ?_, rfl⟩,
          ![4, 2, 0], self_mem_entryOrbit _ _, hcond_420⟩
        rw [LatinSquare.mem_tripleSet_iff, latinSquare6_1_apply]; decide
  have hne12 : entryOrbit ex213Theta2 ![0, 0, 0] ≠ entryOrbit ex213Theta2 ![2, 3, 0] := fun hEq ↦ by
    have hm : (![2, 3, 0] : Fin 3 → Fin 6) ∈ entryOrbit ex213Theta2 ![0, 0, 0] :=
      hEq ▸ self_mem_entryOrbit _ _
    rw [ex213Theta2_def, ← inStepOrbitBool_eq_true_iff hd] at hm
    dsimp only [f₂] at hm; rw [cycle2354_def] at hm; revert hm; decide
  have hne13 : entryOrbit ex213Theta2 ![0, 0, 0] ≠ entryOrbit ex213Theta2 ![4, 2, 0] := fun hEq ↦ by
    have hm : (![4, 2, 0] : Fin 3 → Fin 6) ∈ entryOrbit ex213Theta2 ![0, 0, 0] :=
      hEq ▸ self_mem_entryOrbit _ _
    rw [ex213Theta2_def, ← inStepOrbitBool_eq_true_iff hd] at hm
    dsimp only [f₂] at hm; rw [cycle2354_def] at hm; revert hm; decide
  have hne23 : entryOrbit ex213Theta2 ![2, 3, 0] ≠ entryOrbit ex213Theta2 ![4, 2, 0] := fun hEq ↦ by
    have hm : (![4, 2, 0] : Fin 3 → Fin 6) ∈ entryOrbit ex213Theta2 ![2, 3, 0] :=
      hEq ▸ self_mem_entryOrbit _ _
    rw [ex213Theta2_def, ← inStepOrbitBool_eq_true_iff hd] at hm
    dsimp only [f₂] at hm; rw [cycle2354_def] at hm; revert hm; decide
  rw [tauTheta_def, hset,
    Set.ncard_insert_of_notMem (by simp [hne12, hne13]) (Set.toFinite _),
    Set.ncard_pair hne23]

/-- `ex213Theta1` and `ex213Theta2` are not conjugate by any element of
`aparSwapSubgroup latinSquare6_1`. -/
theorem not_exists_conj_ex213Theta1_ex213Theta2 :
    ¬ ∃ Θ₃ ∈ aparSwapSubgroup latinSquare6_1, ex213Theta2 = Θ₃ * ex213Theta1 * Θ₃⁻¹ := by
  intro hconj
  have heq := tauTheta_eq_of_conj_mem_aparSwapSubgroup hconj
  rw [tauTheta_ex213Theta1, tauTheta_ex213Theta2] at heq
  omega

/-- Bundled subgroup form: `ex213Theta1` and `ex213Theta2` are not conjugate inside the group
`aparSwapSubgroup latinSquare6_1`. -/
theorem not_isConj_ex213 :
    ¬ IsConj (⟨ex213Theta1, ex213Theta1_mem_aparSwapSubgroup⟩ : aparSwapSubgroup latinSquare6_1)
      ⟨ex213Theta2, ex213Theta2_mem_aparSwapSubgroup⟩ := by
  intro hconj
  have heq := tauTheta_eq_of_isConj_aparSwapSubgroup hconj
  dsimp only at heq
  rw [tauTheta_ex213Theta1, tauTheta_ex213Theta2] at heq
  omega

end Papers.arxiv_2609_21532
