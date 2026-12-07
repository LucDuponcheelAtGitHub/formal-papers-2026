module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Gootzen and Michelle S. Chong,
   "Secure estimator design for Lur'e-type systems with nonuniformly and synchronously sampled
   measurements under attacks [extended version]", arXiv:2604.23217 (v1),
   https://arxiv.org/abs/2604.23217. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2604_23217.LureSystem

import Mathlib.Data.Finset.Card

/-!
# Multi-Observer Architecture, Selection Criterion, and Stacked Block Matrices

This module formalizes Section 4.1–4.3 (equations (5)–(7) and Theorem 1/2 stacked operators) of
Gootzen and Chong (2026), *"Secure estimator design for Lur'e-type systems with nonuniformly and
synchronously sampled measurements under attacks [extended version]"* (`arXiv:2604.23217v1`):

- **Super- and sub-observer index sets**:
  `Papers.«arxiv-2604.23217».SuperObserver`, `Papers.«arxiv-2604.23217».SubObserver`,
  `Papers.«arxiv-2604.23217».ObserverIdx`, `Papers.«arxiv-2604.23217».observerSensors`, and
  `Papers.«arxiv-2604.23217».observerSensorIdx`, with exact binomial counts
  `card_superObserver`, `card_subObserver`, `card_observerIdx`.
- **Sampled-data multi-observer dynamics** (`eq:multi-observer`):
  `Papers.«arxiv-2604.23217».submatrixRows`, `Papers.«arxiv-2604.23217».restrictSensors`,
  `Papers.«arxiv-2604.23217».observerInnovation`,
  `Papers.«arxiv-2604.23217».observerEstimatedInput`,
  `Papers.«arxiv-2604.23217».IsSingleObserverTrajectory`,
  `Papers.«arxiv-2604.23217».IsMultiObserverTrajectory`.
- **Consistency selection procedure** (`eq:consistency-measure`, `eq:selection-criterion`):
  `Papers.«arxiv-2604.23217».subObserversOf` (using `⊆`, with zero-attack strict-`⊂` emptiness
  witness `Papers.«arxiv-2604.23217».strict_subObserver_empty_when_zero_attacks`),
  `Papers.«arxiv-2604.23217».consistencyMeasure`,
  `Papers.«arxiv-2604.23217».selectedObserverIndex`,
  `Papers.«arxiv-2604.23217».selectedEstimate`, and the attack-free selection bound
  `Papers.«arxiv-2604.23217».selectedEstimate_err_le`.
- **Stacked block-diagonal system operators**:
  `Papers.«arxiv-2604.23217».stackedMat`, `Papers.«arxiv-2604.23217».stackedEBar`,
  `Papers.«arxiv-2604.23217».stackedCStar`, `Papers.«arxiv-2604.23217».stackedGain`, and
  vector stacking `Papers.«arxiv-2604.23217».stackVec` / `unstackVec`.

## Main declarations

- `Papers.«arxiv-2604.23217».SuperObserver`, `Papers.«arxiv-2604.23217».SubObserver`,
  `Papers.«arxiv-2604.23217».ObserverIdx`, `Papers.«arxiv-2604.23217».observerSensors`,
  `Papers.«arxiv-2604.23217».observerSensorIdx`.
- `Papers.«arxiv-2604.23217».IsSingleObserverTrajectory`,
  `Papers.«arxiv-2604.23217».IsMultiObserverTrajectory`.
- `Papers.«arxiv-2604.23217».subObserversOf`,
  `Papers.«arxiv-2604.23217».strict_subObserver_empty_when_zero_attacks`,
  `Papers.«arxiv-2604.23217».consistencyMeasure`,
  `Papers.«arxiv-2604.23217».selectedObserverIndex`,
  `Papers.«arxiv-2604.23217».selectedEstimate`,
  `Papers.«arxiv-2604.23217».exists_attackFree_superObserver`,
  `Papers.«arxiv-2604.23217».exists_common_subObserver`,
  `Papers.«arxiv-2604.23217».selectedEstimate_err_le`.
- `Papers.«arxiv-2604.23217».stackedMat`, `Papers.«arxiv-2604.23217».stackedEBar`,
  `Papers.«arxiv-2604.23217».stackedCStar`, `Papers.«arxiv-2604.23217».stackedGain`,
  `Papers.«arxiv-2604.23217».stackVec`, `Papers.«arxiv-2604.23217».unstackVec`.

## Source correspondence

- `main-v1.tex`, Section 4.1–4.3 (Eqs. `(5)`–`(8)`, Theorem 1, Theorem 2).
- Eq. `(6)` (`main-v1.tex:247`) writes strict inclusion `\subobsv_j \subset \supobsv_i`
  where the prose specifies `\subobsv_j \subseteq \supobsv_i`. When $N_a = 0$, both classes
  equal `{[N_c]}` and strict `\subset` is empty (`strict_subObserver_empty_when_zero_attacks`).
  The formalization uses `⊆`.
-/

public section

open Matrix WithLp Set

namespace Papers.arxiv_2604_23217

/-! ### 1. Super- and Sub-Observer Index Sets -/

section ObserverIndices

/-- Super-observer sensor sets $\bar{\mathcal{O}} = \{S \subseteq [N_c] : |S| = N_c - N_a\}$. -/
abbrev SuperObserver (Nc Na : ℕ) : Type :=
  { S : Finset (Fin Nc) // S.card = Nc - Na }

/-- Sub-observer sensor sets $\underline{\mathcal{O}} = \{S \subseteq [N_c] : |S| = N_c - 2 N_a\}$.
-/
abbrev SubObserver (Nc Na : ℕ) : Type :=
  { S : Finset (Fin Nc) // S.card = Nc - 2 * Na }

/-- Combined index type $\Omega = \bar{\mathcal{O}} \sqcup \underline{\mathcal{O}}$ of all
$N_{\mathcal{O}} = \bar{o} + \underline{o}$ observers in the multi-observer. -/
abbrev ObserverIdx (Nc Na : ℕ) : Type :=
  SuperObserver Nc Na ⊕ SubObserver Nc Na

/-- Sensor subset `S ⊆ Fin Nc` monitored by observer `o : ObserverIdx Nc Na`. -/
@[expose] def observerSensors {Nc Na : ℕ} : ObserverIdx Nc Na → Finset (Fin Nc)
  | Sum.inl s => s.1
  | Sum.inr s => s.1

@[simp]
lemma observerSensors_inl {Nc Na : ℕ} (s : SuperObserver Nc Na) :
    observerSensors (Sum.inl s : ObserverIdx Nc Na) = s.1 := rfl

@[simp]
lemma observerSensors_inr {Nc Na : ℕ} (s : SubObserver Nc Na) :
    observerSensors (Sum.inr s : ObserverIdx Nc Na) = s.1 := rfl

/-- Local sensor index type `{ i : Fin Nc // i ∈ observerSensors o }` for observer `o`. -/
abbrev observerSensorIdx {Nc Na : ℕ} (o : ObserverIdx Nc Na) : Type :=
  { i : Fin Nc // i ∈ observerSensors o }

lemma card_superObserver (Nc Na : ℕ) :
    Fintype.card (SuperObserver Nc Na) = Nat.choose Nc (Nc - Na) := by
  have h1 : Fintype.card (SuperObserver Nc Na) =
      (Finset.univ.powersetCard (Nc - Na) : Finset (Finset (Fin Nc))).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext S
    simp [Finset.mem_powersetCard]
  rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma card_subObserver (Nc Na : ℕ) :
    Fintype.card (SubObserver Nc Na) = Nat.choose Nc (Nc - 2 * Na) := by
  have h1 : Fintype.card (SubObserver Nc Na) =
      (Finset.univ.powersetCard (Nc - 2 * Na) : Finset (Finset (Fin Nc))).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext S
    simp [Finset.mem_powersetCard]
  rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma card_observerIdx (Nc Na : ℕ) :
    Fintype.card (ObserverIdx Nc Na) =
      Nat.choose Nc (Nc - Na) + Nat.choose Nc (Nc - 2 * Na) := by
  rw [Fintype.card_sum, card_superObserver, card_subObserver]

lemma nonempty_superObserver {Nc Na : ℕ} : Nonempty (SuperObserver Nc Na) := by
  obtain ⟨S, _, hcard⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin Nc))) (n := Nc - Na)
      (by simp)
  exact ⟨⟨S, hcard⟩⟩

lemma nonempty_subObserver {Nc Na : ℕ} : Nonempty (SubObserver Nc Na) := by
  obtain ⟨S, _, hcard⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin Nc))) (n := Nc - 2 * Na)
      (by simp)
  exact ⟨⟨S, hcard⟩⟩

lemma nonempty_observerIdx {Nc Na : ℕ} : Nonempty (ObserverIdx Nc Na) :=
  ⟨Sum.inl nonempty_superObserver.some⟩

lemma nonempty_fin_of_lt {Nc Na : ℕ} (h : 2 * Na < Nc) : Nonempty (Fin Nc) :=
  ⟨⟨0, by omega⟩⟩

end ObserverIndices

/-! ### 2. Sensor Row/Component Restrictions and Multi-Observer Dynamics (Eq. (5)) -/

section MultiObserverDynamics

/-- Submatrix `C_S` formed by selecting rows of `C` indexed by `S : Finset (Fin Nc)`. -/
@[expose] def submatrixRows {Nc : ℕ} (M : Matrix (Fin Nc) (Fin Nc) ℝ) (S : Finset (Fin Nc)) :
    Matrix { i : Fin Nc // i ∈ S } (Fin Nc) ℝ :=
  M.submatrix Subtype.val id

lemma submatrixRows_def {Nc : ℕ} (M : Matrix (Fin Nc) (Fin Nc) ℝ) (S : Finset (Fin Nc)) :
    submatrixRows M S = M.submatrix Subtype.val id := rfl

@[simp]
lemma submatrixRows_apply {Nc : ℕ} (M : Matrix (Fin Nc) (Fin Nc) ℝ) (S : Finset (Fin Nc))
    (i : { i : Fin Nc // i ∈ S }) (j : Fin Nc) :
    submatrixRows M S i j = M i.1 j := rfl

/-- Vector restriction `v_S` selecting components `i ∈ S` from `v : EuclideanSpace ℝ (Fin Nc)`.
-/
@[expose] def restrictSensors {Nc : ℕ} (S : Finset (Fin Nc)) (v : EuclideanSpace ℝ (Fin Nc)) :
    EuclideanSpace ℝ { i : Fin Nc // i ∈ S } :=
  toLp 2 fun i ↦ v i.1

lemma restrictSensors_def {Nc : ℕ} (S : Finset (Fin Nc)) (v : EuclideanSpace ℝ (Fin Nc)) :
    restrictSensors S v = toLp 2 fun i ↦ v i.1 := rfl

@[simp]
lemma restrictSensors_apply {Nc : ℕ} (S : Finset (Fin Nc)) (v : EuclideanSpace ℝ (Fin Nc))
    (i : { i : Fin Nc // i ∈ S }) :
    restrictSensors S v i = v i.1 := rfl

lemma restrictSensors_add {Nc : ℕ} (S : Finset (Fin Nc)) (v₁ v₂ : EuclideanSpace ℝ (Fin Nc)) :
    restrictSensors S (v₁ + v₂) = restrictSensors S v₁ + restrictSensors S v₂ := by
  ext i; rfl

lemma restrictSensors_sub {Nc : ℕ} (S : Finset (Fin Nc)) (v₁ v₂ : EuclideanSpace ℝ (Fin Nc)) :
    restrictSensors S (v₁ - v₂) = restrictSensors S v₁ - restrictSensors S v₂ := by
  ext i; rfl

lemma restrictSensors_toEuclideanLin {Nc : ℕ} (C : Matrix (Fin Nc) (Fin Nc) ℝ)
    (S : Finset (Fin Nc)) (v : EuclideanSpace ℝ (Fin Nc)) :
    Matrix.toEuclideanLin (submatrixRows C S) v =
      restrictSensors S (Matrix.toEuclideanLin C v) := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

lemma norm_restrictSensors_le {Nc : ℕ} (S : Finset (Fin Nc)) (v : EuclideanSpace ℝ (Fin Nc)) :
    ‖restrictSensors S v‖ ≤ ‖v‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, restrictSensors_apply]
  rw [Finset.sum_coe_sort S (fun i ↦ (v i) ^ 2)]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

/-- Sample-and-hold output innovation $C_S \hat{x}^S(t_k) + u_S(t_k) - y_S(t_k)$ at `s` with
$t_k = \mathrm{sampleTime}\,t\,s$. -/
@[expose] noncomputable def observerInnovation {Nc : ℕ} (C : Matrix (Fin Nc) (Fin Nc) ℝ)
    (S : Finset (Fin Nc)) (u y xhat : ℝ → EuclideanSpace ℝ (Fin Nc)) (t : ℕ → ℝ) (s : ℝ) :
    EuclideanSpace ℝ { i : Fin Nc // i ∈ S } :=
  let tk := sampleTime t s
  Matrix.toEuclideanLin (submatrixRows C S) (xhat tk) +
    restrictSensors S (u tk) - restrictSensors S (y tk)

lemma observerInnovation_def {Nc : ℕ} (C : Matrix (Fin Nc) (Fin Nc) ℝ)
    (S : Finset (Fin Nc)) (u y xhat : ℝ → EuclideanSpace ℝ (Fin Nc)) (t : ℕ → ℝ) (s : ℝ) :
    observerInnovation C S u y xhat t s =
      Matrix.toEuclideanLin (submatrixRows C S) (xhat (sampleTime t s)) +
        restrictSensors S (u (sampleTime t s)) - restrictSensors S (y (sampleTime t s)) := rfl

lemma observerInnovation_eq_error {Nc : ℕ} (C : Matrix (Fin Nc) (Fin Nc) ℝ)
    (S : Finset (Fin Nc)) (u d a η x xhat : ℝ → EuclideanSpace ℝ (Fin Nc))
    (t : ℕ → ℝ) (s : ℝ) :
    let tk := sampleTime t s
    let w : ℝ → EuclideanSpace ℝ (Fin Nc) := fun r ↦ d r + a r + η r
    observerInnovation C S u (lureOutput C u d a η x) xhat t s =
      -(Matrix.toEuclideanLin (submatrixRows C S) (x tk - xhat tk) +
        restrictSensors S (w tk)) := by
  ext i
  rw [observerInnovation_def, lureOutput_def]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, Matrix.toLpLin_apply, Matrix.mulVec,
    submatrixRows_apply, restrictSensors_apply, dotProduct]
  have hlin : (∑ j : Fin Nc, C i.1 j * xhat (sampleTime t s) j) -
      (∑ j : Fin Nc, C i.1 j * x (sampleTime t s) j) =
      -(∑ j : Fin Nc, C i.1 j * (x (sampleTime t s) j - xhat (sampleTime t s) j)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  linarith

/-- Observer nonlinearity argument $\hat{m}^S(s)$ in equation (5). -/
@[expose] noncomputable def observerEstimatedInput {Nc : ℕ} (C : Matrix (Fin Nc) (Fin Nc) ℝ)
    (S : Finset (Fin Nc)) (K_S : Matrix (Fin Nc) { i : Fin Nc // i ∈ S } ℝ)
    (u y xhat : ℝ → EuclideanSpace ℝ (Fin Nc)) (t : ℕ → ℝ) (s : ℝ) :
    EuclideanSpace ℝ (Fin Nc) :=
  Matrix.toEuclideanLin C (xhat s) + u s +
    Matrix.toEuclideanLin K_S (observerInnovation C S u y xhat t s)

lemma observerEstimatedInput_def {Nc : ℕ} (C : Matrix (Fin Nc) (Fin Nc) ℝ)
    (S : Finset (Fin Nc)) (K_S : Matrix (Fin Nc) { i : Fin Nc // i ∈ S } ℝ)
    (u y xhat : ℝ → EuclideanSpace ℝ (Fin Nc)) (t : ℕ → ℝ) (s : ℝ) :
    observerEstimatedInput C S K_S u y xhat t s =
      Matrix.toEuclideanLin C (xhat s) + u s +
        Matrix.toEuclideanLin K_S (observerInnovation C S u y xhat t s) := rfl

/-- Single sampled-data observer trajectory solving (5) for sensor subset `S`. -/
@[expose] def IsSingleObserverTrajectory {Nc : ℕ} (A B C : Matrix (Fin Nc) (Fin Nc) ℝ)
    (φ : EuclideanSpace ℝ (Fin Nc) → EuclideanSpace ℝ (Fin Nc))
    (S : Finset (Fin Nc)) (K_S L_S : Matrix (Fin Nc) { i : Fin Nc // i ∈ S } ℝ)
    (u y : ℝ → EuclideanSpace ℝ (Fin Nc)) (t : ℕ → ℝ)
    (xhat : ℝ → EuclideanSpace ℝ (Fin Nc)) : Prop :=
  ContinuousOn xhat (Ici 0) ∧
    ∀ s : ℝ, 0 ≤ s →
      HasDerivWithinAt xhat
        (Matrix.toEuclideanLin A (xhat s) +
          Matrix.toEuclideanLin B (φ (observerEstimatedInput C S K_S u y xhat t s)) +
          Matrix.toEuclideanLin L_S (observerInnovation C S u y xhat t s))
        (Ici s) s

@[grind =]
lemma isSingleObserverTrajectory_iff {Nc : ℕ} {A B C : Matrix (Fin Nc) (Fin Nc) ℝ}
    {φ : EuclideanSpace ℝ (Fin Nc) → EuclideanSpace ℝ (Fin Nc)}
    {S : Finset (Fin Nc)} {K_S L_S : Matrix (Fin Nc) { i : Fin Nc // i ∈ S } ℝ}
    {u y : ℝ → EuclideanSpace ℝ (Fin Nc)} {t : ℕ → ℝ}
    {xhat : ℝ → EuclideanSpace ℝ (Fin Nc)} :
    IsSingleObserverTrajectory A B C φ S K_S L_S u y t xhat ↔
      ContinuousOn xhat (Ici 0) ∧
        ∀ s : ℝ, 0 ≤ s →
          HasDerivWithinAt xhat
            (Matrix.toEuclideanLin A (xhat s) +
              Matrix.toEuclideanLin B (φ (observerEstimatedInput C S K_S u y xhat t s)) +
              Matrix.toEuclideanLin L_S (observerInnovation C S u y xhat t s))
            (Ici s) s :=
  Iff.rfl

lemma isSingleObserverTrajectory_def {Nc : ℕ} (A B C : Matrix (Fin Nc) (Fin Nc) ℝ)
    (φ : EuclideanSpace ℝ (Fin Nc) → EuclideanSpace ℝ (Fin Nc))
    (S : Finset (Fin Nc)) (K_S L_S : Matrix (Fin Nc) { i : Fin Nc // i ∈ S } ℝ)
    (u y : ℝ → EuclideanSpace ℝ (Fin Nc)) (t : ℕ → ℝ)
    (xhat : ℝ → EuclideanSpace ℝ (Fin Nc)) :
    IsSingleObserverTrajectory A B C φ S K_S L_S u y t xhat =
      (ContinuousOn xhat (Ici 0) ∧
        ∀ s : ℝ, 0 ≤ s →
          HasDerivWithinAt xhat
            (Matrix.toEuclideanLin A (xhat s) +
              Matrix.toEuclideanLin B (φ (observerEstimatedInput C S K_S u y xhat t s)) +
              Matrix.toEuclideanLin L_S (observerInnovation C S u y xhat t s))
            (Ici s) s) :=
  rfl

/-- Multi-observer trajectory family (equation (5)) indexed by `ObserverIdx Nc Na`. -/
@[expose] def IsMultiObserverTrajectory {Nc Na : ℕ} (A B C : Matrix (Fin Nc) (Fin Nc) ℝ)
    (φ : EuclideanSpace ℝ (Fin Nc) → EuclideanSpace ℝ (Fin Nc))
    (K L : ∀ o : ObserverIdx Nc Na, Matrix (Fin Nc) (observerSensorIdx o) ℝ)
    (u y : ℝ → EuclideanSpace ℝ (Fin Nc)) (t : ℕ → ℝ)
    (xhat : ObserverIdx Nc Na → ℝ → EuclideanSpace ℝ (Fin Nc)) : Prop :=
  ∀ o : ObserverIdx Nc Na,
    IsSingleObserverTrajectory A B C φ (observerSensors o) (K o) (L o) u y t (xhat o)

lemma isMultiObserverTrajectory_def {Nc Na : ℕ} (A B C : Matrix (Fin Nc) (Fin Nc) ℝ)
    (φ : EuclideanSpace ℝ (Fin Nc) → EuclideanSpace ℝ (Fin Nc))
    (K L : ∀ o : ObserverIdx Nc Na, Matrix (Fin Nc) (observerSensorIdx o) ℝ)
    (u y : ℝ → EuclideanSpace ℝ (Fin Nc)) (t : ℕ → ℝ)
    (xhat : ObserverIdx Nc Na → ℝ → EuclideanSpace ℝ (Fin Nc)) :
    IsMultiObserverTrajectory A B C φ K L u y t xhat =
      (∀ o : ObserverIdx Nc Na,
        IsSingleObserverTrajectory A B C φ (observerSensors o) (K o) (L o) u y t (xhat o)) :=
  rfl

@[grind =]
lemma isMultiObserverTrajectory_iff {Nc Na : ℕ} {A B C : Matrix (Fin Nc) (Fin Nc) ℝ}
    {φ : EuclideanSpace ℝ (Fin Nc) → EuclideanSpace ℝ (Fin Nc)}
    {K L : ∀ o : ObserverIdx Nc Na, Matrix (Fin Nc) (observerSensorIdx o) ℝ}
    {u y : ℝ → EuclideanSpace ℝ (Fin Nc)} {t : ℕ → ℝ}
    {xhat : ObserverIdx Nc Na → ℝ → EuclideanSpace ℝ (Fin Nc)} :
    IsMultiObserverTrajectory A B C φ K L u y t xhat ↔
      ∀ o : ObserverIdx Nc Na,
        IsSingleObserverTrajectory A B C φ (observerSensors o) (K o) (L o) u y t (xhat o) :=
  Iff.rfl

end MultiObserverDynamics

/-! ### 3. Consistency Measure and State Selection Procedure (Eqs. (6)–(7)) -/

section SelectionProcedure

/-- Sub-observers `j` whose sensor set satisfies `j.1 ⊆ i.1` (Section 4.2). -/
def subObserversOf {Nc Na : ℕ} (i : SuperObserver Nc Na) : Finset (SubObserver Nc Na) :=
  Finset.univ.filter (fun j ↦ j.1 ⊆ i.1)

@[simp]
lemma mem_subObserversOf {Nc Na : ℕ} {i : SuperObserver Nc Na} {j : SubObserver Nc Na} :
    j ∈ subObserversOf i ↔ j.1 ⊆ i.1 := by
  simp [subObserversOf]

lemma subObserversOf_nonempty {Nc Na : ℕ} (h : 2 * Na < Nc) (i : SuperObserver Nc Na) :
    (subObserversOf i).Nonempty := by
  have hle : Nc - 2 * Na ≤ i.1.card := by rw [i.2]; omega
  obtain ⟨T, hTi, hcard⟩ := Finset.exists_subset_card_eq hle
  exact ⟨⟨T, hcard⟩, mem_subObserversOf.mpr hTi⟩

/-- Witness that when $N_a = 0$, every super-observer and sub-observer monitors all $N_c$ sensors,
so the strict subset set $\{j \in \underline{\mathcal{O}} : \underline{\mathcal{O}}_j \subset
\bar{\mathcal{O}}_i\}$ literally printed in Eq. `(6)` (`main-v1.tex:247`) is empty. -/
theorem strict_subObserver_empty_when_zero_attacks (Nc : ℕ)
    (i : SuperObserver Nc 0) (j : SubObserver Nc 0) :
    ¬ (j.1 ⊂ i.1) := by
  intro hss
  have hcard : j.1.card < i.1.card := Finset.card_lt_card hss
  have hi : i.1.card = Nc := by simpa using i.2
  have hj : j.1.card = Nc := by simpa using j.2
  omega

/-- Consistency measure $\pi^i(s) = \max_{j \subseteq i} |\hat{\bar{x}}^i(s) -
\hat{\underline{x}}^j(s)|$ (equation (6) using `⊆` so `N_a = 0` is well-defined). -/
@[expose] noncomputable def consistencyMeasure {Nc Na : ℕ} (h : 2 * Na < Nc)
    (xhat : ObserverIdx Nc Na → ℝ → EuclideanSpace ℝ (Fin Nc))
    (i : SuperObserver Nc Na) (s : ℝ) : ℝ :=
  (subObserversOf i).sup' (subObserversOf_nonempty h i)
    (fun j ↦ ‖xhat (Sum.inl i) s - xhat (Sum.inr j) s‖)

lemma consistencyMeasure_def {Nc Na : ℕ} (h : 2 * Na < Nc)
    (xhat : ObserverIdx Nc Na → ℝ → EuclideanSpace ℝ (Fin Nc))
    (i : SuperObserver Nc Na) (s : ℝ) :
    consistencyMeasure h xhat i s =
      (subObserversOf i).sup' (subObserversOf_nonempty h i)
        (fun j ↦ ‖xhat (Sum.inl i) s - xhat (Sum.inr j) s‖) :=
  rfl

lemma consistencyMeasure_nonneg {Nc Na : ℕ} (h : 2 * Na < Nc)
    (xhat : ObserverIdx Nc Na → ℝ → EuclideanSpace ℝ (Fin Nc))
    (i : SuperObserver Nc Na) (s : ℝ) :
    0 ≤ consistencyMeasure h xhat i s := by
  obtain ⟨j₀, hj₀⟩ := subObserversOf_nonempty h i
  exact le_trans (norm_nonneg _)
    (Finset.le_sup' (fun j ↦ ‖xhat (Sum.inl i) s - xhat (Sum.inr j) s‖) hj₀)

lemma norm_sub_le_consistencyMeasure {Nc Na : ℕ} (h : 2 * Na < Nc)
    (xhat : ObserverIdx Nc Na → ℝ → EuclideanSpace ℝ (Fin Nc))
    {i : SuperObserver Nc Na} {j : SubObserver Nc Na} (hji : j.1 ⊆ i.1) (s : ℝ) :
    ‖xhat (Sum.inl i) s - xhat (Sum.inr j) s‖ ≤ consistencyMeasure h xhat i s :=
  Finset.le_sup' (fun j ↦ ‖xhat (Sum.inl i) s - xhat (Sum.inr j) s‖)
    (mem_subObserversOf.mpr hji)

lemma consistencyMeasure_le_iff {Nc Na : ℕ} (h : 2 * Na < Nc)
    (xhat : ObserverIdx Nc Na → ℝ → EuclideanSpace ℝ (Fin Nc))
    {i : SuperObserver Nc Na} {s B : ℝ} :
    consistencyMeasure h xhat i s ≤ B ↔
      ∀ j ∈ subObserversOf i, ‖xhat (Sum.inl i) s - xhat (Sum.inr j) s‖ ≤ B :=
  Finset.sup'_le_iff (subObserversOf_nonempty h i)
    (fun j ↦ ‖xhat (Sum.inl i) s - xhat (Sum.inr j) s‖)

lemma nonempty_superObserver_univ {Nc Na : ℕ} :
    (Finset.univ : Finset (SuperObserver Nc Na)).Nonempty :=
  ⟨nonempty_superObserver.some, Finset.mem_univ _⟩

/-- Selected super-observer index $\sigma(s) \in \arg\min_i \pi^i(s)$ in (7). -/
noncomputable def selectedObserverIndex {Nc Na : ℕ} (h : 2 * Na < Nc)
    (xhat : ObserverIdx Nc Na → ℝ → EuclideanSpace ℝ (Fin Nc)) (s : ℝ) :
    SuperObserver Nc Na :=
  Classical.choose (Finset.exists_min_image (Finset.univ : Finset (SuperObserver Nc Na))
    (fun i ↦ consistencyMeasure h xhat i s) nonempty_superObserver_univ)

lemma selectedObserverIndex_le {Nc Na : ℕ} (h : 2 * Na < Nc)
    (xhat : ObserverIdx Nc Na → ℝ → EuclideanSpace ℝ (Fin Nc)) (s : ℝ)
    (i : SuperObserver Nc Na) :
    consistencyMeasure h xhat (selectedObserverIndex h xhat s) s ≤
      consistencyMeasure h xhat i s :=
  (Classical.choose_spec (Finset.exists_min_image (Finset.univ : Finset (SuperObserver Nc Na))
    (fun i ↦ consistencyMeasure h xhat i s) nonempty_superObserver_univ)).2 i (Finset.mem_univ i)

/-- Final secure state estimate $\hat{x}(s) = \hat{\bar{x}}^{\sigma(s)}(s) = \Phi(\hat{z}(s))$
from equation (7). -/
@[expose] noncomputable def selectedEstimate {Nc Na : ℕ} (h : 2 * Na < Nc)
    (xhat : ObserverIdx Nc Na → ℝ → EuclideanSpace ℝ (Fin Nc)) (s : ℝ) :
    EuclideanSpace ℝ (Fin Nc) :=
  xhat (Sum.inl (selectedObserverIndex h xhat s)) s

lemma selectedEstimate_def {Nc Na : ℕ} (h : 2 * Na < Nc)
    (xhat : ObserverIdx Nc Na → ℝ → EuclideanSpace ℝ (Fin Nc)) (s : ℝ) :
    selectedEstimate h xhat s = xhat (Sum.inl (selectedObserverIndex h xhat s)) s := rfl

lemma selectedEstimate_zero_eq {Nc Na : ℕ} (h : 2 * Na < Nc)
    {xhat : ObserverIdx Nc Na → ℝ → EuclideanSpace ℝ (Fin Nc)}
    {x₀ : EuclideanSpace ℝ (Fin Nc)} (h0 : ∀ o, xhat o 0 = x₀) :
    selectedEstimate h xhat 0 = x₀ := by
  rw [selectedEstimate_def, h0]

/-- Under Assumption 2 (`|S_atk| ≤ Na`, `2 Na < Nc`), there exists an attack-free super-observer
`oStar` monitoring no sensor in `S_atk`. -/
theorem exists_attackFree_superObserver {Nc Na : ℕ} (h : 2 * Na < Nc)
    {S_atk : Finset (Fin Nc)} (hcard : S_atk.card ≤ Na) :
    ∃ oStar : SuperObserver Nc Na, Disjoint oStar.1 S_atk := by
  have hcomp_card : Nc - Na ≤ S_atkᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcomp_card
  refine ⟨⟨T, hTcard⟩, Finset.disjoint_left.mpr fun i hi hia ↦ ?_⟩
  have hnot := hTsub hi
  simp only [Finset.mem_compl] at hnot
  exact hnot hia

/-- Any two super-observers `i₁, i₂` share a common sub-observer `j` (`j ⊆ i₁` and `j ⊆ i₂`) when
`2 Na < Nc`. -/
theorem exists_common_subObserver {Nc Na : ℕ} (h : 2 * Na < Nc)
    (i₁ i₂ : SuperObserver Nc Na) :
    ∃ j : SubObserver Nc Na, j.1 ⊆ i₁.1 ∧ j.1 ⊆ i₂.1 := by
  have hunion : (i₁.1 ∪ i₂.1).card ≤ Nc := by
    calc (i₁.1 ∪ i₂.1).card ≤ (Finset.univ : Finset (Fin Nc)).card :=
          Finset.card_le_univ _
      _ = Nc := Fintype.card_fin Nc
  have hiu := Finset.card_union_add_card_inter i₁.1 i₂.1
  have hinter_card : Nc - 2 * Na ≤ (i₁.1 ∩ i₂.1).card := by
    have h1 := i₁.2
    have h2 := i₂.2
    omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hinter_card
  exact ⟨⟨T, hTcard⟩, fun x hx ↦ (Finset.mem_inter.mp (hTsub hx)).1,
    fun x hx ↦ (Finset.mem_inter.mp (hTsub hx)).2⟩

/-- Pointwise triangle-inequality estimate for `selectedEstimate` relative to any super-observer
`oStar`: `‖x - x̂(s)‖ ≤ 3 ‖x - x̂^{o*}(s)‖ + 2 max_{j ⊆ o*} ‖x - x̂^j(s)‖`. -/
theorem selectedEstimate_err_le {Nc Na : ℕ} (h : 2 * Na < Nc)
    (xhat : ObserverIdx Nc Na → ℝ → EuclideanSpace ℝ (Fin Nc))
    (x : EuclideanSpace ℝ (Fin Nc)) (oStar : SuperObserver Nc Na) (s : ℝ) :
    ‖x - selectedEstimate h xhat s‖ ≤
      3 * ‖x - xhat (Sum.inl oStar) s‖ +
        2 * (subObserversOf oStar).sup' (subObserversOf_nonempty h oStar)
          (fun j ↦ ‖x - xhat (Sum.inr j) s‖) := by
  let i : SuperObserver Nc Na := selectedObserverIndex h xhat s
  obtain ⟨j_c, hjci, hjco⟩ := exists_common_subObserver h i oStar
  set subMax : ℝ := (subObserversOf oStar).sup' (subObserversOf_nonempty h oStar)
    (fun j ↦ ‖x - xhat (Sum.inr j) s‖)
  have hpi_oStar : consistencyMeasure h xhat oStar s ≤
      ‖x - xhat (Sum.inl oStar) s‖ + subMax := by
    rw [consistencyMeasure_le_iff]
    intro j hj
    have hj_le : ‖x - xhat (Sum.inr j) s‖ ≤ subMax :=
      Finset.le_sup' (fun j ↦ ‖x - xhat (Sum.inr j) s‖) hj
    calc
      ‖xhat (Sum.inl oStar) s - xhat (Sum.inr j) s‖
        = ‖(x - xhat (Sum.inr j) s) - (x - xhat (Sum.inl oStar) s)‖ := by
            congr 1; abel
      _ ≤ ‖x - xhat (Sum.inr j) s‖ + ‖x - xhat (Sum.inl oStar) s‖ :=
            norm_sub_le _ _
      _ ≤ ‖x - xhat (Sum.inl oStar) s‖ + subMax := by linarith
  have hpi_i : ‖xhat (Sum.inl i) s - xhat (Sum.inr j_c) s‖ ≤
      ‖x - xhat (Sum.inl oStar) s‖ + subMax :=
    le_trans (norm_sub_le_consistencyMeasure h xhat hjci s)
      (le_trans (selectedObserverIndex_le h xhat s oStar) hpi_oStar)
  have hjc_le : ‖x - xhat (Sum.inr j_c) s‖ ≤ subMax :=
    Finset.le_sup' (fun j ↦ ‖x - xhat (Sum.inr j) s‖) (mem_subObserversOf.mpr hjco)
  have hoj : ‖xhat (Sum.inl oStar) s - xhat (Sum.inr j_c) s‖ ≤
      ‖x - xhat (Sum.inl oStar) s‖ + subMax := by
    calc
      ‖xhat (Sum.inl oStar) s - xhat (Sum.inr j_c) s‖
        = ‖(x - xhat (Sum.inr j_c) s) - (x - xhat (Sum.inl oStar) s)‖ := by
            congr 1; abel
      _ ≤ ‖x - xhat (Sum.inr j_c) s‖ + ‖x - xhat (Sum.inl oStar) s‖ :=
            norm_sub_le _ _
      _ ≤ ‖x - xhat (Sum.inl oStar) s‖ + subMax := by linarith
  calc
    ‖x - selectedEstimate h xhat s‖
      = ‖(x - xhat (Sum.inl oStar) s) +
          (xhat (Sum.inl oStar) s - xhat (Sum.inr j_c) s) -
          (xhat (Sum.inl i) s - xhat (Sum.inr j_c) s)‖ := by
            rw [selectedEstimate_def]; congr 1; abel
    _ ≤ ‖(x - xhat (Sum.inl oStar) s) +
          (xhat (Sum.inl oStar) s - xhat (Sum.inr j_c) s)‖ +
          ‖xhat (Sum.inl i) s - xhat (Sum.inr j_c) s‖ :=
          norm_sub_le _ _
    _ ≤ (‖x - xhat (Sum.inl oStar) s‖ +
          ‖xhat (Sum.inl oStar) s - xhat (Sum.inr j_c) s‖) +
          ‖xhat (Sum.inl i) s - xhat (Sum.inr j_c) s‖ :=
          add_le_add (norm_add_le _ _) le_rfl
    _ ≤ 3 * ‖x - xhat (Sum.inl oStar) s‖ + 2 * subMax := by linarith

end SelectionProcedure

/-! ### 4. Stacked Block-Diagonal Matrices and Vector Stacking -/

section StackedOperators

/-- Kronecker-stacked matrix $\mathbb{I}_{N_{\mathcal{O}}} \otimes M$ on `Ω × Fin Nc`. -/
@[expose] def stackedMat {Ω : Type*} [DecidableEq Ω] {Nc : ℕ} (M : Matrix (Fin Nc) (Fin Nc) ℝ) :
    Matrix (Ω × Fin Nc) (Ω × Fin Nc) ℝ :=
  Matrix.of fun (o₁, i) (o₂, j) ↦ if o₁ = o₂ then M i j else 0

lemma stackedMat_def {Ω : Type*} [DecidableEq Ω] {Nc : ℕ} (M : Matrix (Fin Nc) (Fin Nc) ℝ) :
    stackedMat (Ω := Ω) M = Matrix.of fun (o₁, i) (o₂, j) ↦ if o₁ = o₂ then M i j else 0 :=
  rfl

@[simp]
lemma stackedMat_apply {Ω : Type*} [DecidableEq Ω] {Nc : ℕ}
    (M : Matrix (Fin Nc) (Fin Nc) ℝ) (o₁ o₂ : Ω) (i j : Fin Nc) :
    stackedMat (Ω := Ω) M (o₁, i) (o₂, j) = if o₁ = o₂ then M i j else 0 := rfl

lemma stackedMat_blockDiag {Ω : Type*} [DecidableEq Ω] {Nc : ℕ}
    (M : Matrix (Fin Nc) (Fin Nc) ℝ) :
    ∀ o₁ o₂ : Ω, o₁ ≠ o₂ → ∀ i j, stackedMat (Ω := Ω) M (o₁, i) (o₂, j) = 0 := by
  intro o₁ o₂ hne i j
  simp [hne]

lemma stackedMat_submatrix {Ω : Type*} [DecidableEq Ω] {Nc : ℕ}
    (M : Matrix (Fin Nc) (Fin Nc) ℝ) (o : Ω) :
    (stackedMat (Ω := Ω) M).submatrix (Prod.mk o) (Prod.mk o) = M := by
  ext i j; simp

/-- Stacked diagonal sector bound matrix $\bar{\mathbf{E}} = \mathbb{I}_{N_{\mathcal{O}}} \otimes
\mathrm{diag}(\zeta_1, \dots, \zeta_{N_c})$. -/
@[expose] def stackedEBar (Ω : Type*) {Nc : ℕ} [DecidableEq Ω] (ζ : Fin Nc → ℝ) :
    Matrix (Ω × Fin Nc) (Ω × Fin Nc) ℝ :=
  diagonal (fun p : Ω × Fin Nc ↦ ζ p.2)

lemma stackedEBar_def (Ω : Type*) {Nc : ℕ} [DecidableEq Ω] (ζ : Fin Nc → ℝ) :
    stackedEBar Ω ζ = diagonal (fun p : Ω × Fin Nc ↦ ζ p.2) := rfl

@[simp]
lemma stackedEBar_apply (Ω : Type*) {Nc : ℕ} [DecidableEq Ω]
    (ζ : Fin Nc → ℝ) (o₁ o₂ : Ω) (i j : Fin Nc) :
    stackedEBar Ω ζ (o₁, i) (o₂, j) = if o₁ = o₂ ∧ i = j then ζ i else 0 := by
  by_cases ho : o₁ = o₂ <;> by_cases hij : i = j <;> simp [stackedEBar_def, ho, hij]

/-- Stacked block-diagonal measurement selection matrix
$\mathbf{C}^* = \mathrm{diag}(C_{S_1}, \dots, C_{S_{N_{\mathcal{O}}}})$. -/
@[expose] def stackedCStar {Nc Na : ℕ} (C : Matrix (Fin Nc) (Fin Nc) ℝ) :
    Matrix (Σ o : ObserverIdx Nc Na, observerSensorIdx o) (ObserverIdx Nc Na × Fin Nc) ℝ :=
  Matrix.of fun ⟨o₁, s⟩ (o₂, j) ↦ if o₁ = o₂ then C s.1 j else 0

lemma stackedCStar_def {Nc Na : ℕ} (C : Matrix (Fin Nc) (Fin Nc) ℝ) :
    stackedCStar (Na := Na) C =
      Matrix.of fun ⟨o₁, s⟩ (o₂, j) ↦ if o₁ = o₂ then C s.1 j else 0 := rfl

@[simp]
lemma stackedCStar_apply {Nc Na : ℕ} (C : Matrix (Fin Nc) (Fin Nc) ℝ)
    (o₁ o₂ : ObserverIdx Nc Na) (s : observerSensorIdx o₁) (j : Fin Nc) :
    stackedCStar C ⟨o₁, s⟩ (o₂, j) = if o₁ = o₂ then C s.1 j else 0 := rfl

lemma stackedCStar_blockDiag {Nc Na : ℕ} (C : Matrix (Fin Nc) (Fin Nc) ℝ) :
    ∀ o₁ o₂ : ObserverIdx Nc Na, o₁ ≠ o₂ →
      ∀ (s : observerSensorIdx o₁) j, stackedCStar C ⟨o₁, s⟩ (o₂, j) = 0 := by
  intro o₁ o₂ hne s j
  simp [hne]

lemma stackedCStar_submatrix {Nc Na : ℕ} (C : Matrix (Fin Nc) (Fin Nc) ℝ) (o : ObserverIdx Nc Na) :
    (stackedCStar C).submatrix (Sigma.mk o) (Prod.mk o) =
      submatrixRows C (observerSensors o) := by
  ext s j; simp

/-- Stacked block-diagonal observer gain matrix
$\mathrm{diag}(G^1, \dots, G^{N_{\mathcal{O}}})$ on `(Ω × Fin Nc) × (Σ o, observerSensorIdx o)`.
-/
@[expose] def stackedGain {Nc Na : ℕ}
    (G : ∀ o : ObserverIdx Nc Na, Matrix (Fin Nc) (observerSensorIdx o) ℝ) :
    Matrix (ObserverIdx Nc Na × Fin Nc) (Σ o : ObserverIdx Nc Na, observerSensorIdx o) ℝ :=
  Matrix.of fun (o₁, i) ⟨o₂, s⟩ ↦ if h : o₁ = o₂ then G o₁ i (h ▸ s) else 0

lemma stackedGain_def {Nc Na : ℕ}
    (G : ∀ o : ObserverIdx Nc Na, Matrix (Fin Nc) (observerSensorIdx o) ℝ) :
    stackedGain G =
      Matrix.of fun (o₁, i) ⟨o₂, s⟩ ↦ if h : o₁ = o₂ then G o₁ i (h ▸ s) else 0 := rfl

@[simp]
lemma stackedGain_apply {Nc Na : ℕ}
    (G : ∀ o : ObserverIdx Nc Na, Matrix (Fin Nc) (observerSensorIdx o) ℝ)
    (o₁ o₂ : ObserverIdx Nc Na) (i : Fin Nc) (s : observerSensorIdx o₂) :
    stackedGain G (o₁, i) ⟨o₂, s⟩ = if h : o₁ = o₂ then G o₁ i (h ▸ s) else 0 := rfl

lemma stackedGain_blockDiag {Nc Na : ℕ}
    (G : ∀ o : ObserverIdx Nc Na, Matrix (Fin Nc) (observerSensorIdx o) ℝ) :
    ∀ o₁ o₂ : ObserverIdx Nc Na, o₁ ≠ o₂ →
      ∀ i (s : observerSensorIdx o₂), stackedGain G (o₁, i) ⟨o₂, s⟩ = 0 := by
  intro o₁ o₂ hne i s
  simp [hne]

lemma stackedGain_submatrix {Nc Na : ℕ}
    (G : ∀ o : ObserverIdx Nc Na, Matrix (Fin Nc) (observerSensorIdx o) ℝ)
    (o : ObserverIdx Nc Na) :
    (stackedGain G).submatrix (Prod.mk o) (Sigma.mk o) = G o := by
  ext i s; simp

/-- Stack a family of `EuclideanSpace ℝ (Fin Nc)` vectors indexed by `Ω` into
`EuclideanSpace ℝ (Ω × Fin Nc)`. -/
@[expose] def stackVec {Ω : Type*} {Nc : ℕ} (v : Ω → EuclideanSpace ℝ (Fin Nc)) :
    EuclideanSpace ℝ (Ω × Fin Nc) :=
  toLp 2 fun p ↦ v p.1 p.2

lemma stackVec_def {Ω : Type*} {Nc : ℕ} (v : Ω → EuclideanSpace ℝ (Fin Nc)) :
    stackVec v = toLp 2 fun p ↦ v p.1 p.2 := rfl

/-- Extract the `o`-th block `EuclideanSpace ℝ (Fin Nc)` from `z : EuclideanSpace ℝ (Ω × Fin Nc)`.
-/
@[expose] def unstackVec {Ω : Type*} {Nc : ℕ} (z : EuclideanSpace ℝ (Ω × Fin Nc)) (o : Ω) :
    EuclideanSpace ℝ (Fin Nc) :=
  toLp 2 fun i ↦ z (o, i)

lemma unstackVec_def {Ω : Type*} {Nc : ℕ} (z : EuclideanSpace ℝ (Ω × Fin Nc)) (o : Ω) :
    unstackVec z o = toLp 2 fun i ↦ z (o, i) := rfl

@[simp]
lemma stackVec_apply {Ω : Type*} {Nc : ℕ} (v : Ω → EuclideanSpace ℝ (Fin Nc))
    (o : Ω) (i : Fin Nc) :
    stackVec v (o, i) = v o i := rfl

@[simp]
lemma unstackVec_apply {Ω : Type*} {Nc : ℕ} (z : EuclideanSpace ℝ (Ω × Fin Nc))
    (o : Ω) (i : Fin Nc) :
    unstackVec z o i = z (o, i) := rfl

@[simp]
lemma stackVec_unstackVec {Ω : Type*} {Nc : ℕ} (z : EuclideanSpace ℝ (Ω × Fin Nc)) :
    stackVec (unstackVec z) = z := by
  ext ⟨o, i⟩; rfl

@[simp]
lemma unstackVec_stackVec {Ω : Type*} {Nc : ℕ} (v : Ω → EuclideanSpace ℝ (Fin Nc)) (o : Ω) :
    unstackVec (stackVec v) o = v o := by
  ext i; rfl

lemma norm_unstackVec_le {Ω : Type*} [Fintype Ω] {Nc : ℕ}
    (z : EuclideanSpace ℝ (Ω × Fin Nc)) (o : Ω) :
    ‖unstackVec z o‖ ≤ ‖z‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  have hle : ∑ i : Fin Nc, ‖unstackVec z o i‖ ^ 2 ≤
      ∑ o' : Ω, ∑ i : Fin Nc, ‖z (o', i)‖ ^ 2 :=
    Finset.single_le_sum
      (f := fun o' : Ω ↦ ∑ i : Fin Nc, ‖z (o', i)‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ o)
  simpa [unstackVec_apply] using hle

lemma norm_stackVec_const {Ω : Type*} [Fintype Ω] {Nc : ℕ} (v : EuclideanSpace ℝ (Fin Nc)) :
    ‖stackVec (fun _ : Ω ↦ v)‖ = Real.sqrt (Fintype.card Ω) * ‖v‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (by positivity) (by norm_num : 2 ≠ 0)).mp ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp [stackVec_apply]

end StackedOperators

end Papers.arxiv_2604_23217
