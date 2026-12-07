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

public import Papers.arxiv_2609_21532.Defs
public import Papers.arxiv_2609_21532.PowersAndOrbits
public import Papers.arxiv_2609_21532.Bitrades

/-!
# $\Theta$-Critical-Set Spectra for Example 2.13 on $L_{6.1}$

Exact computation of the $\Theta_1$- and $\Theta_2$-entry orbits, critical-set witnesses, and
extremal critical-set sizes $\mathrm{scs}_{\Theta_i}(L_{6.1}) = \mathrm{lcs}_{\Theta_i}(L_{6.1})$
from Example 2.13 of `arXiv:2609.21532v1`, proved under standard
Lean axioms inside `namespace Papers.arxiv_2609_21532`:

- Orbit representative tables `ex213Rep1` and `ex213Rep2` and exact orbit-count proofs
  `ncard_entryOrbits_ex213Theta1 = 9` and `ncard_entryOrbits_ex213Theta2 = 9`.
- Explicit $\Theta_1$-critical set `ex213Critical1` of size `4` and $\Theta_2$-critical set
  `ex213Critical2` of size `5`, both verified via `thetaCriticalSets`.
- Tight lower and upper bounds for every $\Theta_i$-critical set of `latinSquare6_1`, yielding
  `scsTheta ex213Theta1 latinSquare6_1 = lcsTheta ex213Theta1 latinSquare6_1 = 4` and
  `scsTheta ex213Theta2 latinSquare6_1 = lcsTheta ex213Theta2 latinSquare6_1 = 5`.

## Main declarations

- `Papers.arxiv_2609_21532.ex213Rep1`, `Papers.arxiv_2609_21532.ex213Rep2`,
  `Papers.arxiv_2609_21532.ncard_entryOrbits_ex213Theta1`,
  `Papers.arxiv_2609_21532.ncard_entryOrbits_ex213Theta2`.
- `Papers.arxiv_2609_21532.ex213Critical1`, `Papers.arxiv_2609_21532.ex213Critical2`,
  `Papers.arxiv_2609_21532.ex213Critical1_mem_thetaCriticalSets`,
  `Papers.arxiv_2609_21532.ex213Critical2_mem_thetaCriticalSets`,
  `Papers.arxiv_2609_21532.filledCellCount_ex213Critical1`,
  `Papers.arxiv_2609_21532.filledCellCount_ex213Critical2`.
- `Papers.arxiv_2609_21532.scsTheta_ex213Theta1`,
  `Papers.arxiv_2609_21532.lcsTheta_ex213Theta1`,
  `Papers.arxiv_2609_21532.scsTheta_ex213Theta2`,
  `Papers.arxiv_2609_21532.lcsTheta_ex213Theta2`.

## Source correspondence

`main_arxiv.tex` (`arXiv:2609.21532v1`):
- Example 2.13 (lines 342--387): `ex213Rep1`, `ex213Rep2`,
  `ncard_entryOrbits_ex213Theta1`, `ncard_entryOrbits_ex213Theta2`, `ex213Critical1`,
  `ex213Critical2`, `ex213Critical1_mem_thetaCriticalSets`,
  `ex213Critical2_mem_thetaCriticalSets`, `filledCellCount_ex213Critical1`,
  `filledCellCount_ex213Critical2`, `scsTheta_ex213Theta1`, `lcsTheta_ex213Theta1`,
  `scsTheta_ex213Theta2`, `lcsTheta_ex213Theta2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21532

/-! ### Computable step maps and order proofs for `ex213Theta1` and `ex213Theta2` -/

private def f2Vec : Fin 6 → Fin 6 := ![1, 0, 3, 5, 2, 4]
private def sw34Vec : Fin 6 → Fin 6 := ![0, 1, 2, 4, 3, 5]
private def sw25Vec : Fin 6 → Fin 6 := ![0, 1, 5, 3, 4, 2]

private lemma f2Perm_eq_f2Vec :
    ∀ x : Fin 6, (Equiv.swap (0 : Fin 6) 1 * cycle2354) x = f2Vec x := by
  rw [cycle2354_def]; decide

private lemma sw34Perm_eq_sw34Vec :
    ∀ x : Fin 6, Equiv.swap (3 : Fin 6) 4 x = sw34Vec x := by decide

private lemma sw25Perm_eq_sw25Vec :
    ∀ x : Fin 6, Equiv.swap (2 : Fin 6) 5 x = sw25Vec x := by decide

private lemma f2Vec_injective : Function.Injective f2Vec := by
  have h : ∀ x y : Fin 6, f2Vec x = f2Vec y → x = y := by decide
  exact fun _ _ ↦ h _ _

private lemma f2Vec_four : ∀ x : Fin 6, f2Vec^[4] x = x := by decide
private lemma f2Vec_ge_two : ∀ x : Fin 6, 2 ≤ x.val → 2 ≤ (f2Vec x).val := by decide

private lemma f2Vec_iterate_ge_two {x : Fin 6} (hx : 2 ≤ x.val) (k : ℕ) :
    2 ≤ (f2Vec^[k] x).val := by
  induction k with
  | zero => exact hx
  | succ m ih => rw [Function.iterate_succ_apply']; exact f2Vec_ge_two _ ih

private def stepTripleVec (g0 g1 g2 : Fin 6 → Fin 6) (e : Fin 3 → Fin 6) : Fin 3 → Fin 6 :=
  ![g1 (e 1), g0 (e 0), g2 (e 2)]

private def stepCellVec (g0 g1 : Fin 6 → Fin 6) (p : Fin 6 × Fin 6) : Fin 6 × Fin 6 :=
  (g1 p.2, g0 p.1)

private lemma stepTripleVec_iterate_eq (g0 g1 g2 : Fin 6 → Fin 6) (k : ℕ) (r c s : Fin 6) :
    (stepTripleVec g0 g1 g2)^[k] ![r, c, s] =
      ![((stepCellVec g0 g1)^[k] (r, c)).1, ((stepCellVec g0 g1)^[k] (r, c)).2, g2^[k] s] := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    rfl

private lemma ex213Theta1_smul_eq (e : Fin 3 → Fin 6) :
    ex213Theta1 • e = stepTripleVec sw34Vec f2Vec f2Vec e := by
  refine funext fun ⟨i, hi⟩ ↦ ?_
  rw [ex213Theta1_def, Paratopism.ofPair_smul_triple_apply]
  have hs : ∀ j : Fin 3, (Equiv.swap (0 : Fin 3) 1) j = ![1, 0, 2] j := by decide
  rw [hs]
  match i with
  | 0 => exact f2Perm_eq_f2Vec (e 1)
  | 1 => exact sw34Perm_eq_sw34Vec (e 0)
  | 2 => exact f2Perm_eq_f2Vec (e 2)
  | _ + 3 => omega

private lemma ex213Theta2_smul_eq (e : Fin 3 → Fin 6) :
    ex213Theta2 • e = stepTripleVec f2Vec sw25Vec f2Vec e := by
  refine funext fun ⟨i, hi⟩ ↦ ?_
  rw [ex213Theta2_def, Paratopism.ofPair_smul_triple_apply]
  have hs : ∀ j : Fin 3, (Equiv.swap (0 : Fin 3) 1) j = ![1, 0, 2] j := by decide
  rw [hs]
  match i with
  | 0 => exact sw25Perm_eq_sw25Vec (e 1)
  | 1 => exact f2Perm_eq_f2Vec (e 0)
  | 2 => exact f2Perm_eq_f2Vec (e 2)
  | _ + 3 => omega

private lemma ex213Theta1_pow_smul_eq (k : ℕ) (e : Fin 3 → Fin 6) :
    (ex213Theta1 ^ k) • e = (stepTripleVec sw34Vec f2Vec f2Vec)^[k] e := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_smul, ih, ex213Theta1_smul_eq, Function.iterate_succ_apply']

private lemma ex213Theta2_pow_smul_eq (k : ℕ) (e : Fin 3 → Fin 6) :
    (ex213Theta2 ^ k) • e = (stepTripleVec f2Vec sw25Vec f2Vec)^[k] e := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_smul, ih, ex213Theta2_smul_eq, Function.iterate_succ_apply']

private lemma orderOf_ex213_aux {Θ : Paratopism (Fin 6)} {g0 g1 : Fin 6 → Fin 6}
    (hcoord : Θ.coordPerm = Equiv.swap 0 1)
    (hpow : ∀ k (e : Fin 3 → Fin 6), (Θ ^ k) • e = (stepTripleVec g0 g1 f2Vec)^[k] e)
    (h4 : ∀ (x : Fin 6) (j : Fin 3), ((stepTripleVec g0 g1 f2Vec)^[4] ![x, x, x]) j = x)
    (h2 : ((stepTripleVec g0 g1 f2Vec)^[2] ![0, 0, 0]) 0 ≠ 0) :
    orderOf Θ = 4 := by
  have hp4 : Θ ^ 4 = 1 := by
    apply Paratopism.ext_pair
    · rw [Paratopism.coordPerm_pow, hcoord, Paratopism.coordPerm_one]
      ext i; revert i; decide
    · rw [Paratopism.compPerm_one]
      refine funext fun i ↦ Equiv.Perm.ext fun a ↦ ?_
      have ha := h4 a i
      rw [← hpow 4 ![a, a, a]] at ha
      have hcoord4 : (Θ ^ 4).coordPerm = 1 := by
        rw [Paratopism.coordPerm_pow, hcoord]; ext j; revert j; decide
      rw [Paratopism.smul_triple_apply, hcoord4, Equiv.Perm.one_apply] at ha
      have hvec : (![a, a, a] : Fin 3 → Fin 6) i = a := by
        rcases i with ⟨v, hv⟩; match v with | 0 | 1 | 2 => rfl | _ + 3 => omega
      rw [hvec] at ha
      simpa only [Pi.one_apply, Equiv.Perm.one_apply] using ha
  have hp2 : Θ ^ 2 ≠ 1 := fun h ↦ by
    have h0 : ((Θ ^ 2) • (![0, 0, 0] : Fin 3 → Fin 6)) 0 = 0 := by simp [h]
    rw [hpow] at h0
    exact h2 h0
  have hdvd : orderOf Θ ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr hp4
  have hndvd : ¬ (orderOf Θ ∣ 2) := mt orderOf_dvd_iff_pow_eq_one.mp hp2
  have hle : orderOf Θ ≤ 4 := Nat.le_of_dvd (by omega) hdvd
  have hpos : 0 < orderOf Θ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hdvd
  match hk : orderOf Θ with
  | 0 => omega
  | 1 | 2 => exfalso; rw [hk] at hndvd; revert hndvd; decide
  | 3 => exfalso; rw [hk] at hdvd; revert hdvd; decide
  | 4 => rfl
  | _ + 5 => omega

private lemma orderOf_ex213Theta1 : orderOf ex213Theta1 = 4 :=
  orderOf_ex213_aux (by rw [ex213Theta1_def, Paratopism.coordPerm_ofPair]) ex213Theta1_pow_smul_eq
    (by decide) (by decide)

private lemma orderOf_ex213Theta2 : orderOf ex213Theta2 = 4 :=
  orderOf_ex213_aux (by rw [ex213Theta2_def, Paratopism.coordPerm_ofPair]) ex213Theta2_pow_smul_eq
    (by decide) (by decide)

/-! ### Orbit representatives and exact orbit counts (`9`) for `ex213Theta1` and `ex213Theta2` -/

/-- Canonical orbit representatives `(r, c, s)` of `latinSquare6_1` under `ex213Theta1`. -/
def ex213Rep1 : Fin 9 → Fin 3 → Fin 6 :=
  ![![0, 0, 0], ![0, 2, 2], ![0, 3, 3], ![0, 4, 4], ![0, 5, 5],
    ![2, 2, 5], ![2, 3, 0], ![2, 5, 1], ![4, 3, 5]]

lemma ex213Rep1_def :
    ex213Rep1 =
      ![![0, 0, 0], ![0, 2, 2], ![0, 3, 3], ![0, 4, 4], ![0, 5, 5],
        ![2, 2, 5], ![2, 3, 0], ![2, 5, 1], ![4, 3, 5]] := by rfl

@[simp]
lemma ex213Rep1_apply (j : Fin 9) :
    ex213Rep1 j =
      (![![0, 0, 0], ![0, 2, 2], ![0, 3, 3], ![0, 4, 4], ![0, 5, 5],
        ![2, 2, 5], ![2, 3, 0], ![2, 5, 1], ![4, 3, 5]] :
        Fin 9 → Fin 3 → Fin 6) j := by rfl

/-- Canonical orbit representatives `(r, c, s)` of `latinSquare6_1` under `ex213Theta2`. -/
def ex213Rep2 : Fin 9 → Fin 3 → Fin 6 :=
  ![![0, 0, 0], ![0, 2, 2], ![0, 3, 3], ![0, 4, 4], ![0, 5, 5],
    ![2, 2, 5], ![2, 3, 0], ![2, 4, 3], ![4, 2, 0]]

lemma ex213Rep2_def :
    ex213Rep2 =
      ![![0, 0, 0], ![0, 2, 2], ![0, 3, 3], ![0, 4, 4], ![0, 5, 5],
        ![2, 2, 5], ![2, 3, 0], ![2, 4, 3], ![4, 2, 0]] := by rfl

@[simp]
lemma ex213Rep2_apply (j : Fin 9) :
    ex213Rep2 j =
      (![![0, 0, 0], ![0, 2, 2], ![0, 3, 3], ![0, 4, 4], ![0, 5, 5],
        ![2, 2, 5], ![2, 3, 0], ![2, 4, 3], ![4, 2, 0]] :
        Fin 9 → Fin 3 → Fin 6) j := by rfl

private def cellToOrbit1 : Fin 6 → Fin 6 → Fin 9 × Fin 4 :=
  ![![(0, 0), (0, 3), (1, 0), (2, 0), (3, 0), (4, 0)],
    ![(0, 1), (0, 2), (3, 2), (4, 2), (1, 2), (2, 2)],
    ![(3, 1), (1, 3), (5, 0), (6, 0), (5, 3), (7, 0)],
    ![(1, 1), (3, 3), (5, 1), (7, 2), (5, 2), (6, 2)],
    ![(4, 1), (2, 3), (7, 1), (8, 0), (6, 3), (8, 3)],
    ![(2, 1), (4, 3), (6, 1), (8, 1), (7, 3), (8, 2)]]

private def cellToOrbit2 : Fin 6 → Fin 6 → Fin 9 × Fin 4 :=
  ![![(0, 0), (0, 1), (1, 0), (2, 0), (3, 0), (4, 0)],
    ![(0, 3), (0, 2), (3, 2), (4, 2), (1, 2), (2, 2)],
    ![(2, 3), (4, 1), (5, 0), (6, 0), (7, 0), (6, 3)],
    ![(4, 3), (2, 1), (7, 2), (6, 1), (5, 2), (6, 2)],
    ![(1, 3), (3, 1), (8, 0), (7, 1), (8, 3), (5, 3)],
    ![(3, 3), (1, 1), (8, 1), (5, 1), (8, 2), (7, 3)]]

private lemma ex213Rep1_mem_tripleSet : ∀ j : Fin 9, ex213Rep1 j ∈ latinSquare6_1.tripleSet := by
  simp only [LatinSquare.mem_tripleSet_iff, ex213Rep1_apply, latinSquare6_1_apply]; decide

private lemma ex213Rep2_mem_tripleSet : ∀ j : Fin 9, ex213Rep2 j ∈ latinSquare6_1.tripleSet := by
  simp only [LatinSquare.mem_tripleSet_iff, ex213Rep2_apply, latinSquare6_1_apply]; decide

private lemma cellToOrbit1_spec :
    ∀ r c : Fin 6,
      (stepTripleVec sw34Vec f2Vec f2Vec)^[(cellToOrbit1 r c).2.val]
        (ex213Rep1 (cellToOrbit1 r c).1) = ![r, c, latinSquare6_1 r c] := by
  simp only [ex213Rep1_apply, latinSquare6_1_apply]; decide

private lemma cellToOrbit2_spec :
    ∀ r c : Fin 6,
      (stepTripleVec f2Vec sw25Vec f2Vec)^[(cellToOrbit2 r c).2.val]
        (ex213Rep2 (cellToOrbit2 r c).1) = ![r, c, latinSquare6_1 r c] := by
  simp only [ex213Rep2_apply, latinSquare6_1_apply]; decide

private lemma cellToOrbit1_rep_step :
    ∀ (j : Fin 9) (k : Fin 4),
      let e := (stepTripleVec sw34Vec f2Vec f2Vec)^[k.val] (ex213Rep1 j)
      cellToOrbit1 (e 0) (e 1) = (j, k) := by
  simp only [ex213Rep1_apply]; decide

private lemma cellToOrbit2_rep_step :
    ∀ (j : Fin 9) (k : Fin 4),
      let e := (stepTripleVec f2Vec sw25Vec f2Vec)^[k.val] (ex213Rep2 j)
      cellToOrbit2 (e 0) (e 1) = (j, k) := by
  simp only [ex213Rep2_apply]; decide

private lemma cellToOrbit1_next :
    ∀ r c : Fin 6,
      let p := stepCellVec sw34Vec f2Vec (r, c)
      cellToOrbit1 p.1 p.2 =
        ((cellToOrbit1 r c).1,
          ⟨((cellToOrbit1 r c).2.val + 1) % 4, Nat.mod_lt _ (by omega)⟩) := by
  decide

private lemma cellToOrbit2_next :
    ∀ r c : Fin 6,
      let p := stepCellVec f2Vec sw25Vec (r, c)
      cellToOrbit2 p.1 p.2 =
        ((cellToOrbit2 r c).1,
          ⟨((cellToOrbit2 r c).2.val + 1) % 4, Nat.mod_lt _ (by omega)⟩) := by
  decide

private lemma ncard_entryOrbits_aux {Θ : Paratopism (Fin 6)} {rep : Fin 9 → Fin 3 → Fin 6}
    {c2o : Fin 6 → Fin 6 → Fin 9 × Fin 4} {g0 g1 : Fin 6 → Fin 6}
    (hord : orderOf Θ = 4)
    (hpow : ∀ k (e : Fin 3 → Fin 6), (Θ ^ k) • e = (stepTripleVec g0 g1 f2Vec)^[k] e)
    (hmem : ∀ j : Fin 9, rep j ∈ latinSquare6_1.tripleSet)
    (hspec : ∀ r c : Fin 6,
      (stepTripleVec g0 g1 f2Vec)^[(c2o r c).2.val] (rep (c2o r c).1) =
        ![r, c, latinSquare6_1 r c])
    (hrep_step : ∀ (j : Fin 9) (k : Fin 4),
      let e := (stepTripleVec g0 g1 f2Vec)^[k.val] (rep j)
      c2o (e 0) (e 1) = (j, k)) :
    (entryOrbits Θ latinSquare6_1).ncard = 9 := by
  have heq : entryOrbits Θ latinSquare6_1 = Set.range (fun j : Fin 9 ↦ entryOrbit Θ (rep j)) := by
    ext O
    simp only [mem_entryOrbits_iff, Set.mem_range]
    constructor
    · rintro ⟨e, he, rfl⟩
      have he' : e = ![e 0, e 1, latinSquare6_1 (e 0) (e 1)] :=
        finThree_ext rfl rfl (LatinSquare.mem_tripleSet_iff.mp he).symm
      refine ⟨(c2o (e 0) (e 1)).1, (entryOrbit_eq_of_mem ?_).symm⟩
      rw [mem_entryOrbit_iff, hord]
      refine ⟨(c2o (e 0) (e 1)).2.val, by omega, ?_⟩
      rw [hpow, hspec (e 0) (e 1), ← he']
    · rintro ⟨j, rfl⟩
      exact ⟨rep j, hmem j, rfl⟩
  have hinj : Function.Injective (fun j : Fin 9 ↦ entryOrbit Θ (rep j)) := by
    intro j₁ j₂ hEq
    dsimp only at hEq
    have hmem2 : rep j₂ ∈ entryOrbit Θ (rep j₁) := hEq ▸ self_mem_entryOrbit Θ (rep j₂)
    rw [mem_entryOrbit_iff_exists_nat] at hmem2
    obtain ⟨m, hm⟩ := hmem2
    have hmod : Θ ^ (m % 4) • rep j₁ = rep j₂ := by rwa [← hord, pow_mod_orderOf]
    let k : Fin 4 := ⟨m % 4, Nat.mod_lt m (by omega)⟩
    rw [hpow] at hmod
    have h1 := hrep_step j₁ k
    have h2 := hrep_step j₂ 0
    simp only [Fin.val_zero, Function.iterate_zero, id_eq] at h2
    rw [hmod] at h1
    exact congrArg Prod.fst (h1.symm.trans h2)
  rw [heq, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_fin]

/-- `latinSquare6_1` partitions into exactly `9` entry orbits under `ex213Theta1`. -/
theorem ncard_entryOrbits_ex213Theta1 : (entryOrbits ex213Theta1 latinSquare6_1).ncard = 9 :=
  ncard_entryOrbits_aux orderOf_ex213Theta1 ex213Theta1_pow_smul_eq ex213Rep1_mem_tripleSet
    cellToOrbit1_spec cellToOrbit1_rep_step

/-- `latinSquare6_1` partitions into exactly `9` entry orbits under `ex213Theta2`. -/
theorem ncard_entryOrbits_ex213Theta2 : (entryOrbits ex213Theta2 latinSquare6_1).ncard = 9 :=
  ncard_entryOrbits_aux orderOf_ex213Theta2 ex213Theta2_pow_smul_eq ex213Rep2_mem_tripleSet
    cellToOrbit2_spec cellToOrbit2_rep_step

/-! ### Representative tables, Latin rectangle check, and 16-square reduction -/

private def isSurjRow6 (f : Fin 6 → Fin 6) : Bool :=
  (List.finRange 6).all fun y ↦ (List.finRange 6).any fun x ↦ f x == y

private def isLatinRectBool6 (T : Fin 6 → Fin 6 → Fin 6) : Bool :=
  (List.finRange 6).all (fun r ↦ isSurjRow6 (T r)) &&
    (List.finRange 6).all (fun c ↦ isSurjRow6 (fun r ↦ T r c))

private lemma isSurjRow6_iff {f : Fin 6 → Fin 6} :
    isSurjRow6 f = true ↔ Function.Injective f := by
  simp only [isSurjRow6, List.all_eq_true, List.any_eq_true, List.mem_finRange,
    beq_iff_eq, true_implies, true_and]
  exact (Finite.injective_iff_surjective (f := f)).symm

private lemma isLatinRectBool6_iff {T : Fin 6 → Fin 6 → Fin 6} :
    isLatinRectBool6 T = true ↔ IsLatinRectangle T := by
  simp only [isLatinRectBool6, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    true_implies, isSurjRow6_iff, isLatinRectangle_iff]

private def tableOfRep (c2o : Fin 6 → Fin 6 → Fin 9 × Fin 4) (v : Fin 9 → Fin 6)
    (r c : Fin 6) : Fin 6 :=
  f2Vec^[(c2o r c).2.val] (v (c2o r c).1)

private lemma exists_rep_of_mem_fixedLatinSquares {Θ : Paratopism (Fin 6)}
    {rep : Fin 9 → Fin 3 → Fin 6} {c2o : Fin 6 → Fin 6 → Fin 9 × Fin 4} {g0 g1 : Fin 6 → Fin 6}
    (hpow : ∀ k (e : Fin 3 → Fin 6), (Θ ^ k) • e = (stepTripleVec g0 g1 f2Vec)^[k] e)
    (hspec : ∀ r c : Fin 6,
      (stepTripleVec g0 g1 f2Vec)^[(c2o r c).2.val] (rep (c2o r c).1) =
        ![r, c, latinSquare6_1 r c])
    {L' : LatinSquare (Fin 6)} (hL' : L' ∈ fixedLatinSquares Θ) :
    ∀ r c : Fin 6, L' r c = tableOfRep c2o (fun j ↦ L' (rep j 0) (rep j 1)) r c := by
  intro r c
  let j := (c2o r c).1
  let k := (c2o r c).2
  have hmem : (![rep j 0, rep j 1, L' (rep j 0) (rep j 1)] : Fin 3 → Fin 6) ∈ L'.tripleSet :=
    LatinSquare.mem_tripleSet_iff.mpr rfl
  have horb :=
    entryOrbit_subset_tripleSet hL' hmem (mem_entryOrbit_iff_exists_nat.mpr ⟨k.val, rfl⟩)
  rw [hpow, stepTripleVec_iterate_eq] at horb
  have hcell : (stepCellVec g0 g1)^[k.val] (rep j 0, rep j 1) = (r, c) := by
    have hs := hspec r c
    have hvec : rep j = ![rep j 0, rep j 1, rep j 2] := finThree_ext rfl rfl rfl
    change (stepTripleVec g0 g1 f2Vec)^[k.val] (rep j) = _ at hs
    rw [hvec, stepTripleVec_iterate_eq] at hs
    exact Prod.ext (congrFun hs 0) (congrFun hs 1)
  rw [hcell, LatinSquare.mem_tripleSet_iff] at horb
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at horb
  exact horb

private lemma mem_fixedLatinSquares_tableOfRep {Θ : Paratopism (Fin 6)}
    {c2o : Fin 6 → Fin 6 → Fin 9 × Fin 4} {g0 g1 : Fin 6 → Fin 6}
    (hsmul : ∀ e : Fin 3 → Fin 6, Θ • e = stepTripleVec g0 g1 f2Vec e)
    (hnext : ∀ r c : Fin 6, let p := stepCellVec g0 g1 (r, c)
      c2o p.1 p.2 = ((c2o r c).1, ⟨((c2o r c).2.val + 1) % 4, Nat.mod_lt _ (by omega)⟩))
    {v : Fin 9 → Fin 6} (h : IsLatinRectangle (tableOfRep c2o v)) :
    LatinSquare.ofIsLatinRectangle h ∈ fixedLatinSquares Θ := by
  rw [mem_fixedLatinSquares_iff, mem_autoparatopismGroup_iff_tripleSet]
  refine Set.eq_of_subset_of_ncard_le ?_
    (by rw [Set.ncard_image_of_injective _ (MulAction.injective _)]) (Set.toFinite _)
  rintro _ ⟨e, he, rfl⟩
  rw [LatinSquare.mem_tripleSet_iff] at he ⊢
  have he' : e = ![e 0, e 1, tableOfRep c2o v (e 0) (e 1)] := finThree_ext rfl rfl he.symm
  dsimp only
  rw [he', hsmul]
  simp only [stepTripleVec, tableOfRep, LatinSquare.ofIsLatinRectangle_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have hn := hnext (e 0) (e 1)
  dsimp only [stepCellVec] at hn
  rw [hn]
  change f2Vec^[((c2o (e 0) (e 1)).2.val + 1) % 4] _ = f2Vec (f2Vec^[_] _)
  rw [← Function.iterate_succ_apply' f2Vec]
  have hmod : ∀ n : ℕ, ∀ x : Fin 6, f2Vec^[n % 4] x = f2Vec^[n] x := fun n x ↦ by
    have hdiv : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
    conv_rhs => rw [hdiv, add_comm, Function.iterate_add_apply]
    have hiter : ∀ q : ℕ, ∀ y : Fin 6, f2Vec^[4 * q] y = y := fun q ↦ by
      induction q with
      | zero => intro y; rfl
      | succ m ih => intro y; rw [Nat.mul_succ, Function.iterate_add_apply, f2Vec_four, ih]
    rw [hiter]
  exact hmod _ _

private def perms2345 : Fin 24 → Fin 4 → Fin 6 :=
  ![![2, 3, 4, 5], ![2, 3, 5, 4], ![2, 4, 3, 5], ![2, 4, 5, 3],
    ![2, 5, 3, 4], ![2, 5, 4, 3], ![3, 2, 4, 5], ![3, 2, 5, 4],
    ![3, 4, 2, 5], ![3, 4, 5, 2], ![3, 5, 2, 4], ![3, 5, 4, 2],
    ![4, 2, 3, 5], ![4, 2, 5, 3], ![4, 3, 2, 5], ![4, 3, 5, 2],
    ![4, 5, 2, 3], ![4, 5, 3, 2], ![5, 2, 3, 4], ![5, 2, 4, 3],
    ![5, 3, 2, 4], ![5, 3, 4, 2], ![5, 4, 2, 3], ![5, 4, 3, 2]]

private lemma perms2345_covers_fin4 :
    ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      ∃ p : Fin 24,
        (perms2345 p 0).val = a.val + 2 ∧ (perms2345 p 1).val = b.val + 2 ∧
        (perms2345 p 2).val = c.val + 2 ∧ (perms2345 p 3).val + a.val + b.val + c.val = 8 := by
  decide

private lemma ne_sub2 {x y : Fin 6} (hx : 2 ≤ x.val) (hy : 2 ≤ y.val) (hne : x ≠ y) :
    (⟨x.val - 2, by omega⟩ : Fin 4) ≠ ⟨y.val - 2, by omega⟩ := fun h ↦
  hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))

private lemma exists_perm2345_of_distinct {x₀ x₁ x₂ x₃ : Fin 6}
    (h0 : 2 ≤ x₀.val) (h1 : 2 ≤ x₁.val) (h2 : 2 ≤ x₂.val) (h3 : 2 ≤ x₃.val)
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h03 : x₀ ≠ x₃)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    ∃ p : Fin 24,
      x₀ = perms2345 p 0 ∧ x₁ = perms2345 p 1 ∧
        x₂ = perms2345 p 2 ∧ x₃ = perms2345 p 3 := by
  let a : Fin 4 := ⟨x₀.val - 2, by omega⟩
  let b : Fin 4 := ⟨x₁.val - 2, by omega⟩
  let c : Fin 4 := ⟨x₂.val - 2, by omega⟩
  let d : Fin 4 := ⟨x₃.val - 2, by omega⟩
  have hab : a ≠ b := ne_sub2 h0 h1 h01
  have hac : a ≠ c := ne_sub2 h0 h2 h02
  have had : a ≠ d := ne_sub2 h0 h3 h03
  have hbc : b ≠ c := ne_sub2 h1 h2 h12
  have hbd : b ≠ d := ne_sub2 h1 h3 h13
  have hcd : c ≠ d := ne_sub2 h2 h3 h23
  have huniv : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]),
      Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton, Fintype.card_fin]
  have hsum : a.val + b.val + c.val + d.val = 6 := by
    have hs := congrArg (Finset.sum · Fin.val) huniv
    rw [Finset.sum_insert (by simp [hab, hac, had]), Finset.sum_insert (by simp [hbc, hbd]),
      Finset.sum_insert (by simp [hcd]), Finset.sum_singleton] at hs
    have h6 : (∑ x : Fin 4, x.val) = 6 := by decide
    omega
  obtain ⟨p, hp0, hp1, hp2, _⟩ := perms2345_covers_fin4 a b c hab hac hbc
  refine ⟨p, Fin.ext (by dsimp [a] at hp0; omega), Fin.ext (by dsimp [b] at hp1; omega),
    Fin.ext (by dsimp [c] at hp2; omega), Fin.ext (by dsimp [d] at hsum; omega)⟩

private def twoCands (a b : Fin 6) (flag : Bool) : Fin 6 :=
  let rem := [2, 3, 4, 5].filter fun x ↦ x != a && x != b
  if flag then rem.getD 1 2 else rem.getD 0 2

private lemma exists_twoCands_fin4 :
    ∀ x y z : Fin 4, x ≠ y → z ≠ x → z ≠ y →
      ∃ flag : Bool, (⟨z.val + 2, by omega⟩ : Fin 6) =
        twoCands ⟨x.val + 2, by omega⟩ ⟨y.val + 2, by omega⟩ flag := by
  decide

private lemma exists_twoCands_of_ge_two {a b c : Fin 6}
    (ha : 2 ≤ a.val) (hb : 2 ≤ b.val) (hc : 2 ≤ c.val)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    ∃ flag : Bool, c = twoCands a b flag := by
  let x : Fin 4 := ⟨a.val - 2, by omega⟩
  let y : Fin 4 := ⟨b.val - 2, by omega⟩
  let z : Fin 4 := ⟨c.val - 2, by omega⟩
  obtain ⟨flag, hflag⟩ :=
    exists_twoCands_fin4 x y z (ne_sub2 ha hb hab) (ne_sub2 hc ha hca) (ne_sub2 hc hb hcb)
  have ha' : (⟨x.val + 2, by omega⟩ : Fin 6) = a := Fin.ext (by dsimp [x]; omega)
  have hb' : (⟨y.val + 2, by omega⟩ : Fin 6) = b := Fin.ext (by dsimp [y]; omega)
  have hc' : (⟨z.val + 2, by omega⟩ : Fin 6) = c := Fin.ext (by dsimp [z]; omega)
  rw [ha', hb', hc'] at hflag
  exact ⟨flag, hflag⟩

private def valids1 : Fin 16 → Fin 9 → Fin 6 :=
  ![![0, 2, 3, 4, 5, 5, 0, 1, 5], ![0, 2, 4, 3, 5, 3, 0, 1, 3],
    ![0, 2, 5, 3, 4, 3, 0, 1, 4], ![0, 2, 5, 4, 3, 5, 0, 1, 2],
    ![0, 3, 2, 5, 4, 5, 0, 1, 5], ![0, 3, 4, 2, 5, 4, 0, 1, 3],
    ![0, 3, 4, 5, 2, 5, 0, 1, 2], ![0, 3, 5, 2, 4, 4, 0, 1, 4],
    ![0, 4, 2, 5, 3, 3, 0, 1, 3], ![0, 4, 3, 2, 5, 2, 0, 1, 5],
    ![0, 4, 3, 5, 2, 3, 0, 1, 4], ![0, 4, 5, 2, 3, 2, 0, 1, 2],
    ![0, 5, 2, 3, 4, 2, 0, 1, 5], ![0, 5, 2, 4, 3, 4, 0, 1, 3],
    ![0, 5, 3, 4, 2, 4, 0, 1, 4], ![0, 5, 4, 3, 2, 2, 0, 1, 2]]

private def valids2 : Fin 16 → Fin 9 → Fin 6 :=
  ![![0, 2, 3, 4, 5, 5, 0, 3, 0], ![0, 2, 4, 3, 5, 3, 0, 2, 0],
    ![0, 2, 5, 3, 4, 5, 0, 4, 0], ![0, 2, 5, 4, 3, 4, 0, 2, 0],
    ![0, 3, 2, 5, 4, 5, 0, 3, 0], ![0, 3, 4, 2, 5, 2, 0, 3, 0],
    ![0, 3, 4, 5, 2, 4, 0, 2, 0], ![0, 3, 5, 2, 4, 4, 0, 5, 0],
    ![0, 4, 2, 5, 3, 3, 0, 2, 0], ![0, 4, 3, 2, 5, 3, 0, 5, 0],
    ![0, 4, 3, 5, 2, 5, 0, 4, 0], ![0, 4, 5, 2, 3, 2, 0, 4, 0],
    ![0, 5, 2, 3, 4, 3, 0, 5, 0], ![0, 5, 2, 4, 3, 2, 0, 3, 0],
    ![0, 5, 3, 4, 2, 4, 0, 5, 0], ![0, 5, 4, 3, 2, 2, 0, 4, 0]]

private def hits1Vec : Fin 12 → Fin 4 → Fin 9
  | 0 => ![0, 1, 2, 6]  | 1 => ![0, 1, 2, 7]  | 2 => ![0, 1, 6, 8]  | 3 => ![0, 1, 7, 8]
  | 4 => ![0, 2, 5, 6]  | 5 => ![0, 2, 5, 7]  | 6 => ![0, 3, 4, 6]  | 7 => ![0, 3, 4, 7]
  | 8 => ![0, 3, 6, 8]  | 9 => ![0, 3, 7, 8]  | 10 => ![0, 4, 5, 6] | 11 => ![0, 4, 5, 7]

private def hits2Vec : Fin 6 → Fin 5 → Fin 9
  | 0 => ![0, 1, 2, 6, 8] | 1 => ![0, 1, 6, 7, 8] | 2 => ![0, 2, 6, 7, 8]
  | 3 => ![0, 3, 4, 6, 8] | 4 => ![0, 3, 5, 6, 8] | 5 => ![0, 4, 5, 6, 8]

private def hits1Set (h : Fin 12) : Finset (Fin 9) :=
  {hits1Vec h 0, hits1Vec h 1, hits1Vec h 2, hits1Vec h 3}

private def hits2Set (h : Fin 6) : Finset (Fin 9) :=
  {hits2Vec h 0, hits2Vec h 1, hits2Vec h 2, hits2Vec h 3, hits2Vec h 4}

private lemma hits1Set_card : ∀ h : Fin 12, (hits1Set h).card = 4 := by decide
private lemma hits2Set_card : ∀ h : Fin 6, (hits2Set h).card = 5 := by decide

private lemma hits1Set_forced :
    ∀ h : Fin 12, 0 ∈ hits1Set h ∧ (6 ∈ hits1Set h ∨ 7 ∈ hits1Set h) := by decide

private lemma hits2Set_forced :
    ∀ h : Fin 6, 0 ∈ hits2Set h ∧ 6 ∈ hits2Set h ∧ 8 ∈ hits2Set h := by decide

private def candTuple1 (p : Fin 24) (b5 b8 : Bool) : Fin 9 → Fin 6 :=
  let v1 := perms2345 p 0; let v2 := perms2345 p 1
  let v3 := perms2345 p 2; let v4 := perms2345 p 3
  ![0, v1, v2, v3, v4, twoCands (f2Vec v3) (f2Vec^[3] v1) b5, 0, 1,
    twoCands (f2Vec v4) (f2Vec^[3] v2) b8]

private def candTuple2 (p : Fin 24) (b5 b7 : Bool) : Fin 9 → Fin 6 :=
  let v1 := perms2345 p 0; let v2 := perms2345 p 1
  let v3 := perms2345 p 2; let v4 := perms2345 p 3
  ![0, v1, v2, v3, v4, twoCands (f2Vec^[3] v2) (f2Vec v4) b5, 0,
    twoCands (f2Vec^[3] v2) (f2Vec v4) b7, 0]

private lemma candTuple1_mem_valids1 :
    ∀ (p : Fin 24) (b5 b8 : Bool),
      isLatinRectBool6 (tableOfRep cellToOrbit1 (candTuple1 p b5 b8)) = true →
        ∃ idx : Fin 16, candTuple1 p b5 b8 = valids1 idx := by decide

private lemma candTuple2_mem_valids2 :
    ∀ (p : Fin 24) (b5 b7 : Bool),
      isLatinRectBool6 (tableOfRep cellToOrbit2 (candTuple2 p b5 b7)) = true →
        ∃ idx : Fin 16, candTuple2 p b5 b7 = valids2 idx := by decide

private lemma valids1_unique_of_hits1 :
    ∀ (h : Fin 12) (idx : Fin 16),
      (∀ i : Fin 4, valids1 idx (hits1Vec h i) = valids1 0 (hits1Vec h i)) → idx = 0 := by decide

private lemma valids2_unique_of_hits2 :
    ∀ (h : Fin 6) (idx : Fin 16),
      (∀ i : Fin 5, valids2 idx (hits2Vec h i) = valids2 0 (hits2Vec h i)) → idx = 0 := by decide

private lemma tableOfRep1_valids1_zero :
    ∀ r c : Fin 6, tableOfRep cellToOrbit1 (valids1 0) r c = latinSquare6_1 r c := by
  simp only [latinSquare6_1_apply]; decide

private lemma tableOfRep2_valids2_zero :
    ∀ r c : Fin 6, tableOfRep cellToOrbit2 (valids2 0) r c = latinSquare6_1 r c := by
  simp only [latinSquare6_1_apply]; decide

private lemma latinSquare6_1_rep1_eq (j : Fin 9) :
    latinSquare6_1 (ex213Rep1 j 0) (ex213Rep1 j 1) = valids1 0 j := by
  have hall : ∀ k : Fin 9, latinSquare6_1 (ex213Rep1 k 0) (ex213Rep1 k 1) = valids1 0 k := by
    simp only [latinSquare6_1_apply, ex213Rep1_apply]; decide
  exact hall j

private lemma latinSquare6_1_rep2_eq (j : Fin 9) :
    latinSquare6_1 (ex213Rep2 j 0) (ex213Rep2 j 1) = valids2 0 j := by
  have hall : ∀ k : Fin 9, latinSquare6_1 (ex213Rep2 k 0) (ex213Rep2 k 1) = valids2 0 k := by
    simp only [latinSquare6_1_apply, ex213Rep2_apply]; decide
  exact hall j

private lemma row0_perm2345_aux {c2o : Fin 6 → Fin 6 → Fin 9 × Fin 4} {v : Fin 9 → Fin 6}
    (hrect : IsLatinRectangle (tableOfRep c2o v)) (h00 : tableOfRep c2o v 0 0 = 0)
    (h01 : tableOfRep c2o v 0 1 = 1)
    (hcol : ∀ c : Fin 4, tableOfRep c2o v 0 ⟨c.val + 2, by omega⟩ = v ⟨c.val + 1, by omega⟩) :
    2 ≤ (v 1).val ∧ 2 ≤ (v 2).val ∧ 2 ≤ (v 3).val ∧ 2 ≤ (v 4).val ∧
      ∃ p : Fin 24, v 1 = perms2345 p 0 ∧ v 2 = perms2345 p 1 ∧
        v 3 = perms2345 p 2 ∧ v 4 = perms2345 p 3 := by
  have hrow0 := hrect.1 0
  have hne : ∀ c : Fin 4, 2 ≤ (v ⟨c.val + 1, by omega⟩).val := fun c ↦ by
    rw [← hcol c]
    have hn0 : tableOfRep c2o v 0 ⟨c.val + 2, by omega⟩ ≠ 0 := fun h ↦ by
      have h' := congrArg Fin.val (hrow0 (h.trans h00.symm)); dsimp at h'; omega
    have hn1 : tableOfRep c2o v 0 ⟨c.val + 2, by omega⟩ ≠ 1 := fun h ↦ by
      have h' := congrArg Fin.val (hrow0 (h.trans h01.symm)); dsimp at h'; omega
    omega
  have h1 := hne 0; have h2 := hne 1; have h3 := hne 2; have h4 := hne 3
  have hdiff : ∀ c₁ c₂ : Fin 4, c₁ ≠ c₂ →
      v ⟨c₁.val + 1, by omega⟩ ≠ v ⟨c₂.val + 1, by omega⟩ := fun c₁ c₂ hne h ↦ by
    rw [← hcol c₁, ← hcol c₂] at h
    have h' := congrArg Fin.val (hrow0 h); dsimp at h'; exact hne (Fin.ext (by omega))
  refine ⟨h1, h2, h3, h4, exists_perm2345_of_distinct h1 h2 h3 h4
    (hdiff 0 1 (by decide)) (hdiff 0 2 (by decide)) (hdiff 0 3 (by decide))
    (hdiff 1 2 (by decide)) (hdiff 1 3 (by decide)) (hdiff 2 3 (by decide))⟩

private lemma eq_latinSquare6_1_of_hits1 {L' : LatinSquare (Fin 6)}
    (hL' : L' ∈ fixedLatinSquares ex213Theta1) {h : Fin 12}
    (hagree : ∀ j ∈ hits1Set h,
      L' (ex213Rep1 j 0) (ex213Rep1 j 1) = latinSquare6_1 (ex213Rep1 j 0) (ex213Rep1 j 1)) :
    L' = latinSquare6_1 := by
  let v : Fin 9 → Fin 6 := fun j ↦ L' (ex213Rep1 j 0) (ex213Rep1 j 1)
  have htab : ∀ r c : Fin 6, L' r c = tableOfRep cellToOrbit1 v r c :=
    exists_rep_of_mem_fixedLatinSquares ex213Theta1_pow_smul_eq cellToOrbit1_spec hL'
  have hrect : IsLatinRectangle (tableOfRep cellToOrbit1 v) := by
    have hLrect := L'.isLatinRectangle
    rwa [show tableOfRep cellToOrbit1 v = L' from funext fun r ↦ funext fun c ↦ (htab r c).symm]
  have hf := hits1Set_forced h
  have hv0 : v 0 = 0 := (hagree 0 hf.1).trans (latinSquare6_1_rep1_eq 0)
  have hv67 : v 6 = 0 ∨ v 7 = 1 := by
    rcases hf.2 with h6 | h7
    · exact Or.inl ((hagree 6 h6).trans (latinSquare6_1_rep1_eq 6))
    · exact Or.inr ((hagree 7 h7).trans (latinSquare6_1_rep1_eq 7))
  have h01 : tableOfRep cellToOrbit1 v 0 1 = 1 := by
    change f2Vec^[3] (v 0) = 1; rw [hv0]; decide
  obtain ⟨hv1_ge, hv2_ge, hv3_ge, hv4_ge, p, hp1, hp2, hp3, hp4⟩ :=
    row0_perm2345_aux hrect hv0 h01 fun c ↦ by
      rcases c with ⟨cv, hcv⟩
      match cv with | 0 | 1 | 2 | 3 => rfl | _ + 4 => omega
  have hrow2 := hrect.1 2
  have ht20_ge : 2 ≤ (f2Vec (v 3)).val := f2Vec_ge_two _ hv3_ge
  have ht21_ge : 2 ≤ (f2Vec^[3] (v 1)).val := f2Vec_iterate_ge_two hv1_ge 3
  have hv5_and_67 : 2 ≤ (v 5).val ∧ v 6 = 0 ∧ v 7 = 1 := by
    rcases hv67 with h6 | h7
    · have hn0 : v 5 ≠ 0 := fun hq ↦ absurd (hrow2
        (show tableOfRep cellToOrbit1 v 2 2 = tableOfRep cellToOrbit1 v 2 3 from by
          change f2Vec^[0] (v 5) = f2Vec^[0] (v 6); rw [hq, h6])) (by decide)
      have hn1 : v 5 ≠ 1 := fun hq ↦ absurd (hrow2
        (show tableOfRep cellToOrbit1 v 2 4 = tableOfRep cellToOrbit1 v 2 3 from by
          change f2Vec^[3] (v 5) = f2Vec^[0] (v 6); rw [hq, h6]; decide)) (by decide)
      have hv5_ge : 2 ≤ (v 5).val := by omega
      have ht24_ge : 2 ≤ (f2Vec^[3] (v 5)).val := f2Vec_iterate_ge_two hv5_ge 3
      obtain ⟨c1, hc1⟩ := Finite.injective_iff_surjective.mp hrow2 1
      have hc1_eq : c1 = 5 := by
        rcases c1 with ⟨c1v, hc1v⟩
        match c1v with
        | 0 => have h0 : (f2Vec (v 3)).val = 1 := congrArg Fin.val hc1; omega
        | 1 => have h1 : (f2Vec^[3] (v 1)).val = 1 := congrArg Fin.val hc1; omega
        | 2 => have h2 : (v 5).val = 1 := congrArg Fin.val hc1; omega
        | 3 => have h3 : (v 6).val = 1 := congrArg Fin.val hc1; rw [h6] at h3; omega
        | 4 => have h4 : (f2Vec^[3] (v 5)).val = 1 := congrArg Fin.val hc1; omega
        | 5 => rfl
        | _ + 6 => omega
      subst hc1_eq; exact ⟨hv5_ge, h6, hc1⟩
    · have hn0 : v 5 ≠ 0 := fun hq ↦ absurd (hrow2
        (show tableOfRep cellToOrbit1 v 2 4 = tableOfRep cellToOrbit1 v 2 5 from by
          change f2Vec^[3] (v 5) = f2Vec^[0] (v 7); rw [hq, h7]; decide)) (by decide)
      have hn1 : v 5 ≠ 1 := fun hq ↦ absurd (hrow2
        (show tableOfRep cellToOrbit1 v 2 2 = tableOfRep cellToOrbit1 v 2 5 from by
          change f2Vec^[0] (v 5) = f2Vec^[0] (v 7); rw [hq, h7])) (by decide)
      have hv5_ge : 2 ≤ (v 5).val := by omega
      have ht24_ge : 2 ≤ (f2Vec^[3] (v 5)).val := f2Vec_iterate_ge_two hv5_ge 3
      obtain ⟨c0, hc0⟩ := Finite.injective_iff_surjective.mp hrow2 0
      have hc0_eq : c0 = 3 := by
        rcases c0 with ⟨c0v, hc0v⟩
        match c0v with
        | 0 => have h0 : (f2Vec (v 3)).val = 0 := congrArg Fin.val hc0; omega
        | 1 => have h1 : (f2Vec^[3] (v 1)).val = 0 := congrArg Fin.val hc0; omega
        | 2 => have h2 : (v 5).val = 0 := congrArg Fin.val hc0; omega
        | 3 => rfl
        | 4 => have h4 : (f2Vec^[3] (v 5)).val = 0 := congrArg Fin.val hc0; omega
        | 5 => have h5 : (v 7).val = 0 := congrArg Fin.val hc0; rw [h7] at h5; omega
        | _ + 6 => omega
      subst hc0_eq; exact ⟨hv5_ge, hc0, h7⟩
  obtain ⟨hv5_ge, hv6, hv7⟩ := hv5_and_67
  have hrow4 := hrect.1 4
  have hv8_ge : 2 ≤ (v 8).val := by
    have hn0 : v 8 ≠ 0 := fun hq ↦ absurd (hrow4
      (show tableOfRep cellToOrbit1 v 4 3 = tableOfRep cellToOrbit1 v 4 2 from by
        change f2Vec^[0] (v 8) = f2Vec^[1] (v 7); rw [hq, hv7]; decide)) (by decide)
    have hn1 : v 8 ≠ 1 := fun hq ↦ absurd (hrow4
      (show tableOfRep cellToOrbit1 v 4 3 = tableOfRep cellToOrbit1 v 4 4 from by
        change f2Vec^[0] (v 8) = f2Vec^[3] (v 6); rw [hq, hv6]; decide)) (by decide)
    omega
  obtain ⟨b5, hb5⟩ := exists_twoCands_of_ge_two ht20_ge ht21_ge hv5_ge
    (fun hq ↦ absurd (hrow2
      (show tableOfRep cellToOrbit1 v 2 0 = tableOfRep cellToOrbit1 v 2 1 from hq)) (by decide))
    (fun hq ↦ absurd (hrow2
      (show tableOfRep cellToOrbit1 v 2 2 = tableOfRep cellToOrbit1 v 2 0 from hq)) (by decide))
    (fun hq ↦ absurd (hrow2
      (show tableOfRep cellToOrbit1 v 2 2 = tableOfRep cellToOrbit1 v 2 1 from hq)) (by decide))
  obtain ⟨b8, hb8⟩ := exists_twoCands_of_ge_two
    (f2Vec_ge_two _ hv4_ge) (f2Vec_iterate_ge_two hv2_ge 3) hv8_ge
    (fun hq ↦ absurd (hrow4
      (show tableOfRep cellToOrbit1 v 4 0 = tableOfRep cellToOrbit1 v 4 1 from hq)) (by decide))
    (fun hq ↦ absurd (hrow4
      (show tableOfRep cellToOrbit1 v 4 3 = tableOfRep cellToOrbit1 v 4 0 from hq)) (by decide))
    (fun hq ↦ absurd (hrow4
      (show tableOfRep cellToOrbit1 v 4 3 = tableOfRep cellToOrbit1 v 4 1 from hq)) (by decide))
  have hv_eq : v = candTuple1 p b5 b8 := by
    refine funext fun ⟨j, hj⟩ ↦ ?_
    match j with
    | 0 => exact hv0 | 1 => exact hp1 | 2 => exact hp2 | 3 => exact hp3 | 4 => exact hp4
    | 5 => change v 5 = _; rw [hb5, hp1, hp3]; rfl
    | 6 => exact hv6 | 7 => exact hv7
    | 8 => change v 8 = _; rw [hb8, hp2, hp4]; rfl
    | _ + 9 => omega
  rw [hv_eq] at hrect
  obtain ⟨idx, hidx⟩ := candTuple1_mem_valids1 p b5 b8 (isLatinRectBool6_iff.mpr hrect)
  have hidx0 : idx = 0 := valids1_unique_of_hits1 h idx fun i ↦ by
    have hm : hits1Vec h i ∈ hits1Set h := by
      simp only [hits1Set, Finset.mem_insert, Finset.mem_singleton]
      rcases i with ⟨iv, hiv⟩
      match iv with
      | 0 => left; rfl
      | 1 => right; left; rfl
      | 2 => right; right; left; rfl
      | 3 => right; right; right; rfl
      | _ + 4 => omega
    have h1 := (hagree _ hm).trans (latinSquare6_1_rep1_eq _)
    change v (hits1Vec h i) = valids1 0 (hits1Vec h i) at h1
    rwa [hv_eq, hidx] at h1
  subst hidx0
  exact LatinSquare.ext fun r c ↦ by rw [htab r c, hv_eq, hidx, tableOfRep1_valids1_zero r c]

private lemma eq_latinSquare6_1_of_hits2 {L' : LatinSquare (Fin 6)}
    (hL' : L' ∈ fixedLatinSquares ex213Theta2) {h : Fin 6}
    (hagree : ∀ j ∈ hits2Set h,
      L' (ex213Rep2 j 0) (ex213Rep2 j 1) = latinSquare6_1 (ex213Rep2 j 0) (ex213Rep2 j 1)) :
    L' = latinSquare6_1 := by
  let v : Fin 9 → Fin 6 := fun j ↦ L' (ex213Rep2 j 0) (ex213Rep2 j 1)
  have htab : ∀ r c : Fin 6, L' r c = tableOfRep cellToOrbit2 v r c :=
    exists_rep_of_mem_fixedLatinSquares ex213Theta2_pow_smul_eq cellToOrbit2_spec hL'
  have hrect : IsLatinRectangle (tableOfRep cellToOrbit2 v) := by
    have hLrect := L'.isLatinRectangle
    rwa [show tableOfRep cellToOrbit2 v = L' from funext fun r ↦ funext fun c ↦ (htab r c).symm]
  have hf := hits2Set_forced h
  have hv0 : v 0 = 0 := (hagree 0 hf.1).trans (latinSquare6_1_rep2_eq 0)
  have hv6 : v 6 = 0 := (hagree 6 hf.2.1).trans (latinSquare6_1_rep2_eq 6)
  have hv8 : v 8 = 0 := (hagree 8 hf.2.2).trans (latinSquare6_1_rep2_eq 8)
  have h01 : tableOfRep cellToOrbit2 v 0 1 = 1 := by
    change f2Vec^[1] (v 0) = 1; rw [hv0]; decide
  obtain ⟨hv1_ge, hv2_ge, hv3_ge, hv4_ge, p, hp1, hp2, hp3, hp4⟩ :=
    row0_perm2345_aux hrect hv0 h01 fun c ↦ by
      rcases c with ⟨cv, hcv⟩
      match cv with | 0 | 1 | 2 | 3 => rfl | _ + 4 => omega
  have hrow2 := hrect.1 2
  have hv5_ge : 2 ≤ (v 5).val := by
    have hn0 : v 5 ≠ 0 := fun hq ↦ absurd (hrow2
      (show tableOfRep cellToOrbit2 v 2 2 = tableOfRep cellToOrbit2 v 2 3 from by
        change f2Vec^[0] (v 5) = f2Vec^[0] (v 6); rw [hq, hv6])) (by decide)
    have hn1 : v 5 ≠ 1 := fun hq ↦ absurd (hrow2
      (show tableOfRep cellToOrbit2 v 2 2 = tableOfRep cellToOrbit2 v 2 5 from by
        change f2Vec^[0] (v 5) = f2Vec^[3] (v 6); rw [hq, hv6]; decide)) (by decide)
    omega
  have hv7_ge : 2 ≤ (v 7).val := by
    have hn0 : v 7 ≠ 0 := fun hq ↦ absurd (hrow2
      (show tableOfRep cellToOrbit2 v 2 4 = tableOfRep cellToOrbit2 v 2 3 from by
        change f2Vec^[0] (v 7) = f2Vec^[0] (v 6); rw [hq, hv6])) (by decide)
    have hn1 : v 7 ≠ 1 := fun hq ↦ absurd (hrow2
      (show tableOfRep cellToOrbit2 v 2 4 = tableOfRep cellToOrbit2 v 2 5 from by
        change f2Vec^[0] (v 7) = f2Vec^[3] (v 6); rw [hq, hv6]; decide)) (by decide)
    omega
  have ha_ge := f2Vec_iterate_ge_two hv2_ge 3
  have hb_ge := f2Vec_ge_two _ hv4_ge
  have hab : f2Vec^[3] (v 2) ≠ f2Vec (v 4) := fun hq ↦ absurd (hrow2
    (show tableOfRep cellToOrbit2 v 2 0 = tableOfRep cellToOrbit2 v 2 1 from hq)) (by decide)
  obtain ⟨b5, hb5⟩ := exists_twoCands_of_ge_two ha_ge hb_ge hv5_ge hab
    (fun hq ↦ absurd (hrow2
      (show tableOfRep cellToOrbit2 v 2 2 = tableOfRep cellToOrbit2 v 2 0 from hq)) (by decide))
    (fun hq ↦ absurd (hrow2
      (show tableOfRep cellToOrbit2 v 2 2 = tableOfRep cellToOrbit2 v 2 1 from hq)) (by decide))
  obtain ⟨b7, hb7⟩ := exists_twoCands_of_ge_two ha_ge hb_ge hv7_ge hab
    (fun hq ↦ absurd (hrow2
      (show tableOfRep cellToOrbit2 v 2 4 = tableOfRep cellToOrbit2 v 2 0 from hq)) (by decide))
    (fun hq ↦ absurd (hrow2
      (show tableOfRep cellToOrbit2 v 2 4 = tableOfRep cellToOrbit2 v 2 1 from hq)) (by decide))
  have hv_eq : v = candTuple2 p b5 b7 := by
    refine funext fun ⟨j, hj⟩ ↦ ?_
    match j with
    | 0 => exact hv0 | 1 => exact hp1 | 2 => exact hp2 | 3 => exact hp3 | 4 => exact hp4
    | 5 => change v 5 = _; rw [hb5, hp2, hp4]; rfl
    | 6 => exact hv6
    | 7 => change v 7 = _; rw [hb7, hp2, hp4]; rfl
    | 8 => exact hv8
    | _ + 9 => omega
  rw [hv_eq] at hrect
  obtain ⟨idx, hidx⟩ := candTuple2_mem_valids2 p b5 b7 (isLatinRectBool6_iff.mpr hrect)
  have hidx0 : idx = 0 := valids2_unique_of_hits2 h idx fun i ↦ by
    have hm : hits2Vec h i ∈ hits2Set h := by
      simp only [hits2Set, Finset.mem_insert, Finset.mem_singleton]
      rcases i with ⟨iv, hiv⟩
      match iv with
      | 0 => left; rfl
      | 1 => right; left; rfl
      | 2 => right; right; left; rfl
      | 3 => right; right; right; left; rfl
      | 4 => right; right; right; right; rfl
      | _ + 5 => omega
    have h1 := (hagree _ hm).trans (latinSquare6_1_rep2_eq _)
    change v (hits2Vec h i) = valids2 0 (hits2Vec h i) at h1
    rwa [hv_eq, hidx] at h1
  subst hidx0
  exact LatinSquare.ext fun r c ↦ by rw [htab r c, hv_eq, hidx, tableOfRep2_valids2_zero r c]

/-! ### Minimal witness hitting bounds (`4` for `ex213Theta1`, `5` for `ex213Theta2`) -/

private def w1Rep : Fin 7 → Fin 9 → Fin 6
  | 0 => ![1, 2, 3, 4, 5, 5, 0, 1, 5] | 1 => ![0, 2, 3, 4, 5, 5, 1, 0, 5]
  | 2 => ![0, 3, 2, 5, 4, 5, 0, 1, 5] | 3 => ![0, 4, 3, 2, 5, 2, 0, 1, 5]
  | 4 => ![0, 5, 3, 4, 2, 4, 0, 1, 4] | 5 => ![0, 2, 4, 3, 5, 3, 0, 1, 3]
  | 6 => ![0, 2, 5, 4, 3, 5, 0, 1, 2]

private def w2Rep : Fin 12 → Fin 9 → Fin 6
  | 0 => ![1, 2, 3, 4, 5, 5, 0, 3, 0] | 1 => ![0, 2, 3, 4, 5, 5, 1, 3, 0]
  | 2 => ![0, 2, 3, 4, 5, 5, 0, 3, 1] | 3 => ![0, 3, 2, 5, 4, 5, 0, 3, 0]
  | 4 => ![0, 3, 4, 2, 5, 2, 0, 3, 0] | 5 => ![0, 5, 2, 4, 3, 2, 0, 3, 0]
  | 6 => ![0, 4, 3, 5, 2, 5, 0, 4, 0] | 7 => ![0, 4, 3, 2, 5, 3, 0, 5, 0]
  | 8 => ![0, 5, 3, 4, 2, 4, 0, 5, 0] | 9 => ![0, 2, 5, 3, 4, 5, 0, 4, 0]
  | 10 => ![0, 2, 4, 3, 5, 3, 0, 2, 0] | 11 => ![0, 2, 5, 4, 3, 4, 0, 2, 0]

private lemma w1Rep_isLatinRect :
    ∀ i : Fin 7, isLatinRectBool6 (tableOfRep cellToOrbit1 (w1Rep i)) = true := by decide

private lemma w2Rep_isLatinRect :
    ∀ i : Fin 12, isLatinRectBool6 (tableOfRep cellToOrbit2 (w2Rep i)) = true := by decide

private lemma w1Rep_ne_zero : ∀ i : Fin 7, w1Rep i ≠ valids1 0 := by decide
private lemma w2Rep_ne_zero : ∀ i : Fin 12, w2Rep i ≠ valids2 0 := by decide
private lemma w1Rep_0_diff : ∀ j : Fin 9, w1Rep 0 j ≠ valids1 0 j → j = 0 := by decide
private lemma w1Rep_1_diff : ∀ j : Fin 9, w1Rep 1 j ≠ valids1 0 j → j = 6 ∨ j = 7 := by decide
private lemma w2Rep_0_diff : ∀ j : Fin 9, w2Rep 0 j ≠ valids2 0 j → j = 0 := by decide
private lemma w2Rep_1_diff : ∀ j : Fin 9, w2Rep 1 j ≠ valids2 0 j → j = 6 := by decide
private lemma w2Rep_2_diff : ∀ j : Fin 9, w2Rep 2 j ≠ valids2 0 j → j = 8 := by decide

private def rem1 : Fin 6 → Fin 9 := ![1, 2, 3, 4, 5, 8]
private def rem2 : Fin 6 → Fin 9 := ![1, 2, 3, 4, 5, 7]

private lemma rem1_injective : Function.Injective rem1 := by
  have h : ∀ a b : Fin 6, rem1 a = rem1 b → a = b := by decide
  exact fun _ _ ↦ h _ _

private lemma rem2_injective : Function.Injective rem2 := by
  have h : ∀ a b : Fin 6, rem2 a = rem2 b → a = b := by decide
  exact fun _ _ ↦ h _ _

private lemma rem1_ne_067 : ∀ a : Fin 6, rem1 a ≠ 0 ∧ rem1 a ≠ 6 ∧ rem1 a ≠ 7 := by decide
private lemma rem2_ne_068 : ∀ a : Fin 6, rem2 a ≠ 0 ∧ rem2 a ≠ 6 ∧ rem2 a ≠ 8 := by decide

private def boolsToFin64 (f : Fin 6 → Bool) : Fin 64 :=
  ⟨(if f 0 then 1 else 0) + (if f 1 then 2 else 0) + (if f 2 then 4 else 0) +
    (if f 3 then 8 else 0) + (if f 4 then 16 else 0) + (if f 5 then 32 else 0), by
    have h0 : (if f 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have h1 : (if f 1 then 2 else 0) ≤ 2 := by split_ifs <;> omega
    have h2 : (if f 2 then 4 else 0) ≤ 4 := by split_ifs <;> omega
    have h3 : (if f 3 then 8 else 0) ≤ 8 := by split_ifs <;> omega
    have h4 : (if f 4 then 16 else 0) ≤ 16 := by split_ifs <;> omega
    have h5 : (if f 5 then 32 else 0) ≤ 32 := by split_ifs <;> omega
    omega⟩

private def bit64 (m : Fin 64) (a : Fin 6) : Bool :=
  match a.val with
  | 0 => m.val % 2 == 1 | 1 => (m.val / 2) % 2 == 1 | 2 => (m.val / 4) % 2 == 1
  | 3 => (m.val / 8) % 2 == 1 | 4 => (m.val / 16) % 2 == 1 | _ => (m.val / 32) % 2 == 1

private lemma bit64_boolsToFin64 (f : Fin 6 → Bool) (a : Fin 6) :
    bit64 (boolsToFin64 f) a = f a := by
  have h0 : (if f 0 then 1 else 0) = 0 ∨ (if f 0 then 1 else 0) = 1 := by split_ifs <;> simp
  have h1 : (if f 1 then 2 else 0) = 0 ∨ (if f 1 then 2 else 0) = 2 := by split_ifs <;> simp
  have h2 : (if f 2 then 4 else 0) = 0 ∨ (if f 2 then 4 else 0) = 4 := by split_ifs <;> simp
  have h3 : (if f 3 then 8 else 0) = 0 ∨ (if f 3 then 8 else 0) = 8 := by split_ifs <;> simp
  have h4 : (if f 4 then 16 else 0) = 0 ∨ (if f 4 then 16 else 0) = 16 := by split_ifs <;> simp
  have h5 : (if f 5 then 32 else 0) = 0 ∨ (if f 5 then 32 else 0) = 32 := by split_ifs <;> simp
  rcases a with ⟨av, hav⟩
  match av with
  | 0 => cases hf : f 0 <;> simp [bit64, boolsToFin64, hf] <;> omega
  | 1 => cases hf : f 1 <;> simp [bit64, boolsToFin64, hf] <;> omega
  | 2 => cases hf : f 2 <;> simp [bit64, boolsToFin64, hf] <;> omega
  | 3 => cases hf : f 3 <;> simp [bit64, boolsToFin64, hf] <;> omega
  | 4 => cases hf : f 4 <;> simp [bit64, boolsToFin64, hf] <;> omega
  | 5 => cases hf : f 5 <;> simp [bit64, boolsToFin64, hf] <;> omega
  | _ + 6 => omega

private def popcount6 (f : Fin 6 → Bool) : ℕ :=
  (if f 0 then 1 else 0) + (if f 1 then 1 else 0) + (if f 2 then 1 else 0) +
    (if f 3 then 1 else 0) + (if f 4 then 1 else 0) + (if f 5 then 1 else 0)

private lemma card_filter_fin6 (g : Fin 6 → Bool) :
    (Finset.univ.filter fun a : Fin 6 ↦ g a = true).card = popcount6 g := by
  have h6 : ∀ b0 b1 b2 b3 b4 b5 : Bool,
      (Finset.univ.filter fun a : Fin 6 ↦ ![b0, b1, b2, b3, b4, b5] a = true).card =
        popcount6 ![b0, b1, b2, b3, b4, b5] := by decide
  have hg : g = ![g 0, g 1, g 2, g 3, g 4, g 5] := by
    refine funext fun ⟨i, hi⟩ ↦ ?_
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 => rfl
    | _ + 6 => omega
  conv_lhs => rw [hg]
  conv_rhs => rw [hg]
  exact h6 (g 0) (g 1) (g 2) (g 3) (g 4) (g 5)

private def pairs1 : Fin 6 → Fin 6 × Fin 6 :=
  ![(0, 1), (0, 5), (1, 4), (2, 3), (2, 5), (3, 4)]

private def pairs2 : Fin 6 → Fin 6 × Fin 6 :=
  ![(0, 1), (0, 5), (1, 5), (2, 3), (2, 4), (3, 4)]

private lemma mask1_decide :
    ∀ m : Fin 64,
      (∀ i : Fin 5, ∃ a : Fin 6, bit64 m a = true ∧
        w1Rep ⟨i.val + 2, by omega⟩ (rem1 a) ≠ valids1 0 (rem1 a)) →
      2 ≤ popcount6 (bit64 m) ∧
        ∃ p : Fin 6, bit64 m (pairs1 p).1 = true ∧ bit64 m (pairs1 p).2 = true := by decide

private lemma mask2_decide :
    ∀ m : Fin 64,
      (∀ i : Fin 9, ∃ a : Fin 6, bit64 m a = true ∧
        w2Rep ⟨i.val + 3, by omega⟩ (rem2 a) ≠ valids2 0 (rem2 a)) →
      2 ≤ popcount6 (bit64 m) ∧
        ∃ p : Fin 6, bit64 m (pairs2 p).1 = true ∧ bit64 m (pairs2 p).2 = true := by decide

private lemma pairs1_in_hits1 :
    ∀ (p : Fin 6) (useSix : Bool),
      let h : Fin 12 := ⟨2 * p.val + if useSix then 0 else 1, by cases useSix <;> simp <;> omega⟩
      hits1Set h ⊆ {0, (if useSix then 6 else 7), rem1 (pairs1 p).1, rem1 (pairs1 p).2} := by
  decide

private lemma pairs2_in_hits2 :
    ∀ p : Fin 6, hits2Set p ⊆ {0, 6, 8, rem2 (pairs2 p).1, rem2 (pairs2 p).2} := by decide

private lemma w1Rep_rem_iff :
    ∀ (i : Fin 5) (j : Fin 9),
      w1Rep ⟨i.val + 2, by omega⟩ j ≠ valids1 0 j → ∃ a : Fin 6, rem1 a = j := by decide

private lemma w2Rep_rem_iff :
    ∀ (i : Fin 9) (j : Fin 9),
      w2Rep ⟨i.val + 3, by omega⟩ j ≠ valids2 0 j → ∃ a : Fin 6, rem2 a = j := by decide

private def hitOrbits (c2o : Fin 6 → Fin 6 → Fin 9 × Fin 4)
    (P : Fin 6 → Fin 6 → Option (Fin 6)) : Finset (Fin 9) :=
  (LatinSquare.filledCells P).image fun p ↦ (c2o p.1 p.2).1

private lemma hit_witness_aux {Θ : Paratopism (Fin 6)} {rep : Fin 9 → Fin 3 → Fin 6}
    {c2o : Fin 6 → Fin 6 → Fin 9 × Fin 4} {g0 g1 : Fin 6 → Fin 6} {v0 : Fin 9 → Fin 6}
    (hsmul : ∀ e : Fin 3 → Fin 6, Θ • e = stepTripleVec g0 g1 f2Vec e)
    (hnext : ∀ r c : Fin 6, let p := stepCellVec g0 g1 (r, c)
      c2o p.1 p.2 = ((c2o r c).1, ⟨((c2o r c).2.val + 1) % 4, Nat.mod_lt _ (by omega)⟩))
    (hrep_step : ∀ (j : Fin 9) (k : Fin 4),
      let e := (stepTripleVec g0 g1 f2Vec)^[k.val] (rep j)
      c2o (e 0) (e 1) = (j, k))
    (htab0 : ∀ r c : Fin 6, tableOfRep c2o v0 r c = latinSquare6_1 r c)
    (hrep0 : ∀ j : Fin 9, latinSquare6_1 (rep j 0) (rep j 1) = v0 j)
    {P : Fin 6 → Fin 6 → Option (Fin 6)} (hP : IsUniquelyThetaCompletableTo Θ P latinSquare6_1)
    {w : Fin 9 → Fin 6} (hwrect : isLatinRectBool6 (tableOfRep c2o w) = true) (hwne : w ≠ v0) :
    ∃ j ∈ hitOrbits c2o P, w j ≠ v0 j := by
  classical
  rw [isUniquelyThetaCompletableTo_iff, isThetaCompletableTo_iff] at hP
  obtain ⟨⟨_, _, hExt⟩, hUniq⟩ := hP
  let W := LatinSquare.ofIsLatinRectangle (isLatinRectBool6_iff.mp hwrect)
  have hWfix : W ∈ fixedLatinSquares Θ := mem_fixedLatinSquares_tableOfRep hsmul hnext _
  have hWne : W ≠ latinSquare6_1 := by
    have hex : ∃ j : Fin 9, w j ≠ v0 j := by
      by_contra hall; push Not at hall; exact hwne (funext hall)
    obtain ⟨j, hj⟩ := hex
    intro hEq
    have hcell := congrFun (congrFun (congrArg LatinSquare.toFun hEq) (rep j 0)) (rep j 1)
    have hcs := hrep_step j 0
    simp only [Fin.val_zero, Function.iterate_zero, id_eq] at hcs
    have hWval : W (rep j 0) (rep j 1) = w j := by
      change tableOfRep c2o w (rep j 0) (rep j 1) = w j
      dsimp only [tableOfRep]; rw [hcs]; rfl
    rw [hWval, hrep0 j] at hcell
    exact hj hcell
  have hnoext : ¬ PartialExtends P W := fun hPW ↦ hWne (hUniq W hWfix hPW)
  rw [partialExtends_iff] at hnoext; push Not at hnoext
  obtain ⟨r, c, s, hPrc, hWrc⟩ := hnoext
  have hLrc : latinSquare6_1 r c = s := hExt r c s hPrc
  refine ⟨(c2o r c).1, Finset.mem_image.mpr
    ⟨(r, c), LatinSquare.mem_filledCells_iff.mpr (by simp [hPrc]), rfl⟩, ?_⟩
  intro heq; apply hWrc
  change tableOfRep c2o w r c = s
  rw [← hLrc, ← htab0 r c]; dsimp only [tableOfRep]; rw [heq]

private lemma hitOrbits1_spec {P : Fin 6 → Fin 6 → Option (Fin 6)}
    (hP : IsUniquelyThetaCompletableTo ex213Theta1 P latinSquare6_1) :
    4 ≤ (hitOrbits cellToOrbit1 P).card ∧
      ∃ h : Fin 12, hits1Set h ⊆ hitOrbits cellToOrbit1 P := by
  classical
  have hhit : ∀ i : Fin 7, ∃ j ∈ hitOrbits cellToOrbit1 P, w1Rep i j ≠ valids1 0 j := fun i ↦
    hit_witness_aux ex213Theta1_smul_eq cellToOrbit1_next cellToOrbit1_rep_step
      tableOfRep1_valids1_zero latinSquare6_1_rep1_eq hP (w1Rep_isLatinRect i) (w1Rep_ne_zero i)
  obtain ⟨j0, hj0S, hj0d⟩ := hhit 0
  have h0S : 0 ∈ hitOrbits cellToOrbit1 P := (w1Rep_0_diff j0 hj0d) ▸ hj0S
  obtain ⟨j1, hj1S, hj1d⟩ := hhit 1
  have h67S : 6 ∈ hitOrbits cellToOrbit1 P ∨ 7 ∈ hitOrbits cellToOrbit1 P := by
    rcases w1Rep_1_diff j1 hj1d with rfl | rfl
    · exact Or.inl hj1S
    · exact Or.inr hj1S
  let f : Fin 6 → Bool := fun a ↦ decide (rem1 a ∈ hitOrbits cellToOrbit1 P)
  let m : Fin 64 := boolsToFin64 f
  have hcond : ∀ i : Fin 5, ∃ a : Fin 6, bit64 m a = true ∧
      w1Rep ⟨i.val + 2, by omega⟩ (rem1 a) ≠ valids1 0 (rem1 a) := fun i ↦ by
    obtain ⟨j, hjS, hjd⟩ := hhit ⟨i.val + 2, by omega⟩
    obtain ⟨a, rfl⟩ := w1Rep_rem_iff i j hjd
    exact ⟨a, (bit64_boolsToFin64 f a).symm ▸ decide_eq_true hjS, hjd⟩
  obtain ⟨hpop, p, hp1, hp2⟩ := mask1_decide m hcond
  have hcnt : (Finset.univ.filter fun a : Fin 6 ↦ rem1 a ∈ hitOrbits cellToOrbit1 P).card =
      popcount6 (bit64 m) := by
    rw [← card_filter_fin6 (bit64 m)]
    congr 1; ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, m, f,
      bit64_boolsToFin64, decide_eq_true_eq]
  let T : Finset (Fin 9) :=
    (Finset.univ.filter fun a : Fin 6 ↦ rem1 a ∈ hitOrbits cellToOrbit1 P).image rem1
  have hTcard : 2 ≤ T.card := by rw [Finset.card_image_of_injective _ rem1_injective]; omega
  have hTsub : T ⊆ hitOrbits cellToOrbit1 P := fun x hx ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; exact (Finset.mem_filter.mp ha).2
  let useSix : Bool := decide (6 ∈ hitOrbits cellToOrbit1 P)
  let F : Finset (Fin 9) := {0, if useSix then 6 else 7}
  have hFcard : F.card = 2 := Finset.card_pair (by split_ifs <;> decide)
  have hFsub : F ⊆ hitOrbits cellToOrbit1 P := fun x hx ↦ by
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h0S
    · by_cases h6 : 6 ∈ hitOrbits cellToOrbit1 P
      · simp [useSix, h6]
      · simp only [useSix, h6, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact Or.resolve_left h67S h6
  have hdisj : Disjoint F T := Finset.disjoint_left.mpr fun x hxF hxT ↦ by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hxT
    have hne := rem1_ne_067 a
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hxF
    rcases hxF with h | h
    · exact absurd h hne.1
    · split_ifs at h
      · exact absurd h hne.2.1
      · exact absurd h hne.2.2
  have h4 : 4 ≤ (hitOrbits cellToOrbit1 P).card := by
    calc 4 = F.card + 2 := by rw [hFcard]
      _ ≤ F.card + T.card := Nat.add_le_add_left hTcard _
      _ = (F ∪ T).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (hitOrbits cellToOrbit1 P).card := Finset.card_le_card (Finset.union_subset hFsub hTsub)
  refine ⟨h4, ⟨2 * p.val + if useSix then 0 else 1, by cases useSix <;> simp <;> omega⟩,
    (pairs1_in_hits1 p useSix).trans fun x hx ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact h0S
  · exact hFsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  · rw [bit64_boolsToFin64] at hp1; exact of_decide_eq_true hp1
  · rw [bit64_boolsToFin64] at hp2; exact of_decide_eq_true hp2

private lemma hitOrbits2_spec {P : Fin 6 → Fin 6 → Option (Fin 6)}
    (hP : IsUniquelyThetaCompletableTo ex213Theta2 P latinSquare6_1) :
    5 ≤ (hitOrbits cellToOrbit2 P).card ∧ ∃ h : Fin 6, hits2Set h ⊆ hitOrbits cellToOrbit2 P := by
  classical
  have hhit : ∀ i : Fin 12, ∃ j ∈ hitOrbits cellToOrbit2 P, w2Rep i j ≠ valids2 0 j := fun i ↦
    hit_witness_aux ex213Theta2_smul_eq cellToOrbit2_next cellToOrbit2_rep_step
      tableOfRep2_valids2_zero latinSquare6_1_rep2_eq hP (w2Rep_isLatinRect i) (w2Rep_ne_zero i)
  obtain ⟨j0, hj0S, hj0d⟩ := hhit 0
  have h0S : 0 ∈ hitOrbits cellToOrbit2 P := (w2Rep_0_diff j0 hj0d) ▸ hj0S
  obtain ⟨j1, hj1S, hj1d⟩ := hhit 1
  have h6S : 6 ∈ hitOrbits cellToOrbit2 P := (w2Rep_1_diff j1 hj1d) ▸ hj1S
  obtain ⟨j2, hj2S, hj2d⟩ := hhit 2
  have h8S : 8 ∈ hitOrbits cellToOrbit2 P := (w2Rep_2_diff j2 hj2d) ▸ hj2S
  let f : Fin 6 → Bool := fun a ↦ decide (rem2 a ∈ hitOrbits cellToOrbit2 P)
  let m : Fin 64 := boolsToFin64 f
  have hcond : ∀ i : Fin 9, ∃ a : Fin 6, bit64 m a = true ∧
      w2Rep ⟨i.val + 3, by omega⟩ (rem2 a) ≠ valids2 0 (rem2 a) := fun i ↦ by
    obtain ⟨j, hjS, hjd⟩ := hhit ⟨i.val + 3, by omega⟩
    obtain ⟨a, rfl⟩ := w2Rep_rem_iff i j hjd
    exact ⟨a, (bit64_boolsToFin64 f a).symm ▸ decide_eq_true hjS, hjd⟩
  obtain ⟨hpop, p, hp1, hp2⟩ := mask2_decide m hcond
  have hcnt : (Finset.univ.filter fun a : Fin 6 ↦ rem2 a ∈ hitOrbits cellToOrbit2 P).card =
      popcount6 (bit64 m) := by
    rw [← card_filter_fin6 (bit64 m)]
    congr 1; ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, m, f,
      bit64_boolsToFin64, decide_eq_true_eq]
  let T : Finset (Fin 9) :=
    (Finset.univ.filter fun a : Fin 6 ↦ rem2 a ∈ hitOrbits cellToOrbit2 P).image rem2
  have hTcard : 2 ≤ T.card := by rw [Finset.card_image_of_injective _ rem2_injective]; omega
  have hTsub : T ⊆ hitOrbits cellToOrbit2 P := fun x hx ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; exact (Finset.mem_filter.mp ha).2
  let F : Finset (Fin 9) := {0, 6, 8}
  have hFcard : F.card = 3 := by decide
  have hFsub : F ⊆ hitOrbits cellToOrbit2 P := fun x hx ↦ by
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hdisj : Disjoint F T := Finset.disjoint_left.mpr fun x hxF hxT ↦ by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hxT
    have hne := rem2_ne_068 a
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hxF
    rcases hxF with h | h | h
    · exact absurd h hne.1
    · exact absurd h hne.2.1
    · exact absurd h hne.2.2
  have h5 : 5 ≤ (hitOrbits cellToOrbit2 P).card := by
    calc 5 = F.card + 2 := by rw [hFcard]
      _ ≤ F.card + T.card := Nat.add_le_add_left hTcard _
      _ = (F ∪ T).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (hitOrbits cellToOrbit2 P).card := Finset.card_le_card (Finset.union_subset hFsub hTsub)
  refine ⟨h5, p, (pairs2_in_hits2 p).trans fun x hx ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact h0S
  · exact h6S
  · exact h8S
  · rw [bit64_boolsToFin64] at hp1; exact of_decide_eq_true hp1
  · rw [bit64_boolsToFin64] at hp2; exact of_decide_eq_true hp2

private lemma agree_rep_of_cell {Θ : Paratopism (Fin 6)} {rep : Fin 9 → Fin 3 → Fin 6}
    {c2o : Fin 6 → Fin 6 → Fin 9 × Fin 4} {g0 g1 : Fin 6 → Fin 6} {v0 : Fin 9 → Fin 6}
    (hpow : ∀ k (e : Fin 3 → Fin 6), (Θ ^ k) • e = (stepTripleVec g0 g1 f2Vec)^[k] e)
    (hspec : ∀ r c : Fin 6,
      (stepTripleVec g0 g1 f2Vec)^[(c2o r c).2.val] (rep (c2o r c).1) =
        ![r, c, latinSquare6_1 r c])
    (htab0 : ∀ r c : Fin 6, tableOfRep c2o v0 r c = latinSquare6_1 r c)
    (hrep0 : ∀ j : Fin 9, latinSquare6_1 (rep j 0) (rep j 1) = v0 j)
    {L' : LatinSquare (Fin 6)} (hL' : L' ∈ fixedLatinSquares Θ) {r c : Fin 6}
    (heq : L' r c = latinSquare6_1 r c) :
    L' (rep (c2o r c).1 0) (rep (c2o r c).1 1) =
      latinSquare6_1 (rep (c2o r c).1 0) (rep (c2o r c).1 1) := by
  rw [exists_rep_of_mem_fixedLatinSquares hpow hspec hL' r c, ← htab0 r c] at heq
  dsimp only [tableOfRep] at heq
  rw [hrep0]
  exact f2Vec_injective.iterate _ heq

private lemma filledCellCount_le_of_hits_subset {Θ : Paratopism (Fin 6)}
    {rep : Fin 9 → Fin 3 → Fin 6} {c2o : Fin 6 → Fin 6 → Fin 9 × Fin 4}
    {g0 g1 : Fin 6 → Fin 6} {v0 : Fin 9 → Fin 6}
    (hpow : ∀ k (e : Fin 3 → Fin 6), (Θ ^ k) • e = (stepTripleVec g0 g1 f2Vec)^[k] e)
    (hspec : ∀ r c : Fin 6,
      (stepTripleVec g0 g1 f2Vec)^[(c2o r c).2.val] (rep (c2o r c).1) =
        ![r, c, latinSquare6_1 r c])
    (htab0 : ∀ r c : Fin 6, tableOfRep c2o v0 r c = latinSquare6_1 r c)
    (hrep0 : ∀ j : Fin 9, latinSquare6_1 (rep j 0) (rep j 1) = v0 j)
    {bound : ℕ} {hitsSet : Finset (Fin 9)}
    {P : Fin 6 → Fin 6 → Option (Fin 6)} (hP : P ∈ thetaCriticalSets Θ latinSquare6_1)
    (hsub : hitsSet ⊆ hitOrbits c2o P) (hcard : hitsSet.card = bound)
    (heq_L : ∀ {L' : LatinSquare (Fin 6)}, L' ∈ fixedLatinSquares Θ →
      (∀ j ∈ hitsSet, L' (rep j 0) (rep j 1) = latinSquare6_1 (rep j 0) (rep j 1)) →
      L' = latinSquare6_1) :
    LatinSquare.filledCellCount P ≤ bound := by
  classical
  by_contra hgt
  have hlt : bound < LatinSquare.filledCellCount P := by omega
  obtain ⟨hU, hMin⟩ := isThetaCriticalSet_iff.mp (mem_thetaCriticalSets_iff.mp hP)
  rw [isUniquelyThetaCompletableTo_iff, isThetaCompletableTo_iff] at hU
  obtain ⟨⟨_, hL1, hExt⟩, _⟩ := hU
  have hpick : ∀ j ∈ hitsSet,
      ∃ p : Fin 6 × Fin 6, (P p.1 p.2).isSome ∧ (c2o p.1 p.2).1 = j := fun j hj ↦ by
    obtain ⟨p, hp, hEq⟩ := Finset.mem_image.mp (hsub hj)
    exact ⟨p, LatinSquare.mem_filledCells_iff.mp hp, hEq⟩
  let pick : Fin 9 → Fin 6 × Fin 6 := fun j ↦
    if hj : j ∈ hitsSet then (hpick j hj).choose else (0, 0)
  let Q : Fin 6 → Fin 6 → Option (Fin 6) :=
    fun r c ↦ if ∃ j ∈ hitsSet, (r, c) = pick j then P r c else none
  have hQP : PartialRefines Q P := fun r c s hs ↦ by
    dsimp only [Q] at hs
    by_cases hex : ∃ j ∈ hitsSet, (r, c) = pick j
    · simp only [hex, ↓reduceIte] at hs; exact hs
    · simp only [hex, ↓reduceIte] at hs; simp at hs
  have hQcard : LatinSquare.filledCellCount Q ≤ bound := by
    have hcells : LatinSquare.filledCells Q ⊆ hitsSet.image pick := by
      rintro ⟨r, c⟩ hc
      rw [LatinSquare.mem_filledCells_iff] at hc; dsimp only [Q] at hc
      split_ifs at hc with hex
      · obtain ⟨j, hj, hrc⟩ := hex; rw [hrc]; exact Finset.mem_image_of_mem pick hj
      · simp at hc
    calc LatinSquare.filledCellCount Q = (LatinSquare.filledCells Q).card := rfl
      _ ≤ (hitsSet.image pick).card := Finset.card_le_card hcells
      _ ≤ hitsSet.card := Finset.card_image_le
      _ = bound := hcard
  have hQne : Q ≠ P := fun hEq ↦ by rw [hEq] at hQcard; omega
  have hQext : PartialExtends Q latinSquare6_1 := hQP.partialExtends hExt
  refine hMin Q hQP hQne (isUniquelyThetaCompletable_iff.mpr ⟨latinSquare6_1,
    isUniquelyThetaCompletableTo_iff.mpr ⟨isThetaCompletableTo_iff.mpr
      ⟨latinSquare6_1.isPartialLatinSquare_of_partialExtends hQext, hL1, hQext⟩,
      fun L' hL' hQExt' ↦ heq_L hL' fun j hj ↦ ?_⟩⟩)
  have hspecj := (hpick j hj).choose_spec
  have hpick_eq : pick j = (hpick j hj).choose := by dsimp only [pick]; split_ifs; rfl
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hspecj.1
  have hQs : Q (pick j).1 (pick j).2 = some s := by
    dsimp only [Q]
    split_ifs with hex
    · rw [hpick_eq, hs]
    · exact absurd ⟨j, hj, rfl⟩ hex
  have heq_cell : L' (pick j).1 (pick j).2 = latinSquare6_1 (pick j).1 (pick j).2 :=
    (hQExt' _ _ _ hQs).trans (hQext _ _ _ hQs).symm
  have hj_eq : (c2o (pick j).1 (pick j).2).1 = j := by rw [hpick_eq]; exact hspecj.2
  rw [← hj_eq]
  exact agree_rep_of_cell hpow hspec htab0 hrep0 hL' heq_cell

/-! ### Printed $\Theta_1$- and $\Theta_2$-critical sets and exact spectra on $L_{6.1}$ -/

/-- The size-`4` $\Theta_1$-critical set of `latinSquare6_1` exhibited in Example 2.13. -/
noncomputable def ex213Critical1 : Fin 6 → Fin 6 → Option (Fin 6) :=
  partialOfTripleSet {![0, 0, 0], ![0, 2, 2], ![0, 3, 3], ![2, 3, 0]}

lemma ex213Critical1_def :
    ex213Critical1 = partialOfTripleSet {![0, 0, 0], ![0, 2, 2], ![0, 3, 3], ![2, 3, 0]} := by
  rfl

/-- The size-`5` $\Theta_2$-critical set of `latinSquare6_1` exhibited in Example 2.13. -/
noncomputable def ex213Critical2 : Fin 6 → Fin 6 → Option (Fin 6) :=
  partialOfTripleSet {![0, 0, 0], ![0, 2, 2], ![0, 3, 3], ![2, 3, 0], ![4, 2, 0]}

lemma ex213Critical2_def :
    ex213Critical2 =
      partialOfTripleSet {![0, 0, 0], ![0, 2, 2], ![0, 3, 3], ![2, 3, 0], ![4, 2, 0]} := by
  rfl

private lemma isPartialOA3_of_subset_tripleSet {α : Type*} {L : LatinSquare α}
    {S : Set (Fin 3 → α)} (hS : S ⊆ L.tripleSet) : IsPartialOrthogonalArray3 S := by
  have hL : IsPartialOrthogonalArray3 L.tripleSet := by
    rw [← partialTripleSet_some L, ← isPartialLatinSquare_iff_isPartialOrthogonalArray3]
    exact L.isLatinRectangle.isPartialLatinSquare_some
  rw [isPartialOrthogonalArray3_iff] at hL ⊢
  exact fun i j hij e₁ he₁ e₂ he₂ ↦ hL i j hij e₁ (hS he₁) e₂ (hS he₂)

private lemma ex213Critical1_subset_tripleSet :
    ({![0, 0, 0], ![0, 2, 2], ![0, 3, 3], ![2, 3, 0]} : Set (Fin 3 → Fin 6)) ⊆
      latinSquare6_1.tripleSet := by
  rintro e (rfl | rfl | rfl | rfl) <;>
    · rw [LatinSquare.mem_tripleSet_iff, latinSquare6_1_apply]; decide

private lemma ex213Critical2_subset_tripleSet :
    ({![0, 0, 0], ![0, 2, 2], ![0, 3, 3], ![2, 3, 0], ![4, 2, 0]} : Set (Fin 3 → Fin 6)) ⊆
      latinSquare6_1.tripleSet := by
  rintro e (rfl | rfl | rfl | rfl | rfl) <;>
    · rw [LatinSquare.mem_tripleSet_iff, latinSquare6_1_apply]; decide

private lemma partialTripleSet_ex213Critical1 :
    partialTripleSet ex213Critical1 = {![0, 0, 0], ![0, 2, 2], ![0, 3, 3], ![2, 3, 0]} :=
  (isPartialOA3_of_subset_tripleSet
    ex213Critical1_subset_tripleSet).partialTripleSet_partialOfTripleSet

private lemma partialTripleSet_ex213Critical2 :
    partialTripleSet ex213Critical2 =
      {![0, 0, 0], ![0, 2, 2], ![0, 3, 3], ![2, 3, 0], ![4, 2, 0]} :=
  (isPartialOA3_of_subset_tripleSet
    ex213Critical2_subset_tripleSet).partialTripleSet_partialOfTripleSet

/-- `ex213Critical1` has exactly `4` filled cells. -/
theorem filledCellCount_ex213Critical1 : LatinSquare.filledCellCount ex213Critical1 = 4 := by
  rw [filledCellCount_eq_ncard_partialTripleSet, partialTripleSet_ex213Critical1,
    Set.ncard_insert_of_notMem (by decide) (Set.toFinite _),
    Set.ncard_insert_of_notMem (by decide) (Set.toFinite _),
    Set.ncard_insert_of_notMem (by decide) (Set.toFinite _), Set.ncard_singleton]

/-- `ex213Critical2` has exactly `5` filled cells. -/
theorem filledCellCount_ex213Critical2 : LatinSquare.filledCellCount ex213Critical2 = 5 := by
  rw [filledCellCount_eq_ncard_partialTripleSet, partialTripleSet_ex213Critical2,
    Set.ncard_insert_of_notMem (by decide) (Set.toFinite _),
    Set.ncard_insert_of_notMem (by decide) (Set.toFinite _),
    Set.ncard_insert_of_notMem (by decide) (Set.toFinite _),
    Set.ncard_insert_of_notMem (by decide) (Set.toFinite _), Set.ncard_singleton]

private lemma ex213Theta1_fixed_L6_1 : latinSquare6_1 ∈ fixedLatinSquares ex213Theta1 :=
  mem_fixedLatinSquares_iff.mpr (mem_aparSwapSubgroup_iff.mp ex213Theta1_mem_aparSwapSubgroup).1

private lemma ex213Theta2_fixed_L6_1 : latinSquare6_1 ∈ fixedLatinSquares ex213Theta2 :=
  mem_fixedLatinSquares_iff.mpr (mem_aparSwapSubgroup_iff.mp ex213Theta2_mem_aparSwapSubgroup).1

/-- `ex213Critical1` is a `ex213Theta1`-critical set of `latinSquare6_1`. -/
theorem ex213Critical1_mem_thetaCriticalSets :
    ex213Critical1 ∈ thetaCriticalSets ex213Theta1 latinSquare6_1 := by
  have hPLS : IsPartialLatinSquare ex213Critical1 := by
    rw [isPartialLatinSquare_iff_isPartialOrthogonalArray3, partialTripleSet_ex213Critical1]
    exact isPartialOA3_of_subset_tripleSet ex213Critical1_subset_tripleSet
  have hExt : PartialExtends ex213Critical1 latinSquare6_1 := by
    rw [partialExtends_iff_partialTripleSet_subset, partialTripleSet_ex213Critical1]
    exact ex213Critical1_subset_tripleSet
  have hU : IsUniquelyThetaCompletableTo ex213Theta1 ex213Critical1 latinSquare6_1 := by
    refine isUniquelyThetaCompletableTo_iff.mpr ⟨isThetaCompletableTo_iff.mpr
      ⟨hPLS, ex213Theta1_fixed_L6_1, hExt⟩, fun L' hL' hExt' ↦ ?_⟩
    refine eq_latinSquare6_1_of_hits1 hL' (h := 0) fun j hj ↦ ?_
    rw [partialExtends_iff_partialTripleSet_subset, partialTripleSet_ex213Critical1] at hExt'
    have htri : ex213Rep1 j ∈ ({![0, 0, 0], ![0, 2, 2], ![0, 3, 3], ![2, 3, 0]} :
        Set (Fin 3 → Fin 6)) := by
      simp only [hits1Set, hits1Vec, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> simp [ex213Rep1_apply]
    have hmemL' := hExt' htri
    have hmemL := ex213Rep1_mem_tripleSet j
    rw [LatinSquare.mem_tripleSet_iff] at hmemL' hmemL
    exact hmemL'.trans hmemL.symm
  rw [mem_thetaCriticalSets_iff, isThetaCriticalSet_iff]
  refine ⟨hU, fun Q hQP hne hUQ ↦ ?_⟩
  obtain ⟨L', hQL'⟩ := isUniquelyThetaCompletable_iff.mp hUQ
  have hEq : latinSquare6_1 = L' :=
    (isUniquelyThetaCompletableTo_iff.mp hQL').2 latinSquare6_1 ex213Theta1_fixed_L6_1
      (hQP.partialExtends hExt)
  subst hEq
  have h4le : 4 ≤ LatinSquare.filledCellCount Q :=
    (hitOrbits1_spec hQL').1.trans Finset.card_image_le
  have hsub : partialTripleSet Q ⊂ partialTripleSet ex213Critical1 :=
    ssubset_iff_subset_ne.mpr
      ⟨partialRefines_iff_partialTripleSet_subset.mp hQP,
        fun heq ↦ hne (partialTripleSet_injective heq)⟩
  have hlt : LatinSquare.filledCellCount Q < LatinSquare.filledCellCount ex213Critical1 := by
    rw [filledCellCount_eq_ncard_partialTripleSet, filledCellCount_eq_ncard_partialTripleSet]
    exact Set.ncard_lt_ncard hsub (Set.toFinite _)
  rw [filledCellCount_ex213Critical1] at hlt
  omega

/-- `ex213Critical2` is a `ex213Theta2`-critical set of `latinSquare6_1`. -/
theorem ex213Critical2_mem_thetaCriticalSets :
    ex213Critical2 ∈ thetaCriticalSets ex213Theta2 latinSquare6_1 := by
  have hPLS : IsPartialLatinSquare ex213Critical2 := by
    rw [isPartialLatinSquare_iff_isPartialOrthogonalArray3, partialTripleSet_ex213Critical2]
    exact isPartialOA3_of_subset_tripleSet ex213Critical2_subset_tripleSet
  have hExt : PartialExtends ex213Critical2 latinSquare6_1 := by
    rw [partialExtends_iff_partialTripleSet_subset, partialTripleSet_ex213Critical2]
    exact ex213Critical2_subset_tripleSet
  have hU : IsUniquelyThetaCompletableTo ex213Theta2 ex213Critical2 latinSquare6_1 := by
    refine isUniquelyThetaCompletableTo_iff.mpr ⟨isThetaCompletableTo_iff.mpr
      ⟨hPLS, ex213Theta2_fixed_L6_1, hExt⟩, fun L' hL' hExt' ↦ ?_⟩
    refine eq_latinSquare6_1_of_hits2 hL' (h := 0) fun j hj ↦ ?_
    rw [partialExtends_iff_partialTripleSet_subset, partialTripleSet_ex213Critical2] at hExt'
    have htri : ex213Rep2 j ∈ ({![0, 0, 0], ![0, 2, 2], ![0, 3, 3], ![2, 3, 0], ![4, 2, 0]} :
        Set (Fin 3 → Fin 6)) := by
      simp only [hits2Set, hits2Vec, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl <;> simp [ex213Rep2_apply]
    have hmemL' := hExt' htri
    have hmemL := ex213Rep2_mem_tripleSet j
    rw [LatinSquare.mem_tripleSet_iff] at hmemL' hmemL
    exact hmemL'.trans hmemL.symm
  rw [mem_thetaCriticalSets_iff, isThetaCriticalSet_iff]
  refine ⟨hU, fun Q hQP hne hUQ ↦ ?_⟩
  obtain ⟨L', hQL'⟩ := isUniquelyThetaCompletable_iff.mp hUQ
  have hEq : latinSquare6_1 = L' :=
    (isUniquelyThetaCompletableTo_iff.mp hQL').2 latinSquare6_1 ex213Theta2_fixed_L6_1
      (hQP.partialExtends hExt)
  subst hEq
  have h5le : 5 ≤ LatinSquare.filledCellCount Q :=
    (hitOrbits2_spec hQL').1.trans Finset.card_image_le
  have hsub : partialTripleSet Q ⊂ partialTripleSet ex213Critical2 :=
    ssubset_iff_subset_ne.mpr
      ⟨partialRefines_iff_partialTripleSet_subset.mp hQP,
        fun heq ↦ hne (partialTripleSet_injective heq)⟩
  have hlt : LatinSquare.filledCellCount Q < LatinSquare.filledCellCount ex213Critical2 := by
    rw [filledCellCount_eq_ncard_partialTripleSet, filledCellCount_eq_ncard_partialTripleSet]
    exact Set.ncard_lt_ncard hsub (Set.toFinite _)
  rw [filledCellCount_ex213Critical2] at hlt
  omega

/-- The smallest `ex213Theta1`-critical-set size of `latinSquare6_1` is `4`. -/
theorem scsTheta_ex213Theta1 : scsTheta ex213Theta1 latinSquare6_1 = 4 := by
  have hle : scsTheta ex213Theta1 latinSquare6_1 ≤ 4 :=
    (scsTheta_le_filledCellCount ex213Critical1_mem_thetaCriticalSets).trans_eq
      filledCellCount_ex213Critical1
  obtain ⟨P, hP, hcnt⟩ :=
    exists_mem_thetaCriticalSets_filledCellCount_eq_scsTheta ex213Theta1_fixed_L6_1
  have hge : 4 ≤ scsTheta ex213Theta1 latinSquare6_1 := by
    rw [← hcnt]
    exact (hitOrbits1_spec
      (isThetaCriticalSet_iff.mp (mem_thetaCriticalSets_iff.mp hP)).1).1.trans
        Finset.card_image_le
  omega

/-- The largest `ex213Theta1`-critical-set size of `latinSquare6_1` is `4`. -/
theorem lcsTheta_ex213Theta1 : lcsTheta ex213Theta1 latinSquare6_1 = 4 := by
  have hge : 4 ≤ lcsTheta ex213Theta1 latinSquare6_1 :=
    filledCellCount_ex213Critical1 ▸
      filledCellCount_le_lcsTheta ex213Critical1_mem_thetaCriticalSets
  obtain ⟨P, hP, hcnt⟩ :=
    exists_mem_thetaCriticalSets_filledCellCount_eq_lcsTheta ex213Theta1_fixed_L6_1
  obtain ⟨_, h, hsub⟩ := hitOrbits1_spec
    (isThetaCriticalSet_iff.mp (mem_thetaCriticalSets_iff.mp hP)).1
  have hle : lcsTheta ex213Theta1 latinSquare6_1 ≤ 4 := by
    rw [← hcnt]
    exact filledCellCount_le_of_hits_subset ex213Theta1_pow_smul_eq cellToOrbit1_spec
      tableOfRep1_valids1_zero latinSquare6_1_rep1_eq hP hsub (hits1Set_card h)
      fun hL' hagree ↦ eq_latinSquare6_1_of_hits1 hL' hagree
  omega

/-- The smallest `ex213Theta2`-critical-set size of `latinSquare6_1` is `5`. -/
theorem scsTheta_ex213Theta2 : scsTheta ex213Theta2 latinSquare6_1 = 5 := by
  have hle : scsTheta ex213Theta2 latinSquare6_1 ≤ 5 :=
    (scsTheta_le_filledCellCount ex213Critical2_mem_thetaCriticalSets).trans_eq
      filledCellCount_ex213Critical2
  obtain ⟨P, hP, hcnt⟩ :=
    exists_mem_thetaCriticalSets_filledCellCount_eq_scsTheta ex213Theta2_fixed_L6_1
  have hge : 5 ≤ scsTheta ex213Theta2 latinSquare6_1 := by
    rw [← hcnt]
    exact (hitOrbits2_spec
      (isThetaCriticalSet_iff.mp (mem_thetaCriticalSets_iff.mp hP)).1).1.trans
        Finset.card_image_le
  omega

/-- The largest `ex213Theta2`-critical-set size of `latinSquare6_1` is `5`. -/
theorem lcsTheta_ex213Theta2 : lcsTheta ex213Theta2 latinSquare6_1 = 5 := by
  have hge : 5 ≤ lcsTheta ex213Theta2 latinSquare6_1 :=
    filledCellCount_ex213Critical2 ▸
      filledCellCount_le_lcsTheta ex213Critical2_mem_thetaCriticalSets
  obtain ⟨P, hP, hcnt⟩ :=
    exists_mem_thetaCriticalSets_filledCellCount_eq_lcsTheta ex213Theta2_fixed_L6_1
  obtain ⟨_, h, hsub⟩ := hitOrbits2_spec
    (isThetaCriticalSet_iff.mp (mem_thetaCriticalSets_iff.mp hP)).1
  have hle : lcsTheta ex213Theta2 latinSquare6_1 ≤ 5 := by
    rw [← hcnt]
    exact filledCellCount_le_of_hits_subset ex213Theta2_pow_smul_eq cellToOrbit2_spec
      tableOfRep2_valids2_zero latinSquare6_1_rep2_eq hP hsub (hits2Set_card h)
      fun hL' hagree ↦ eq_latinSquare6_1_of_hits2 hL' hagree
  omega

end Papers.arxiv_2609_21532
