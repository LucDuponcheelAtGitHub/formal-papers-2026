module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irom Shashikanta Singh, Yumnam Mahendra
   Singh, "$F$-Contraction with an Auxiliary Function and Its Application to Terrain-Following
   Airplane Navigation", arXiv:2603.10556v1, https://arxiv.org/abs/2603.10556v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.ClassicalContraction
public import PaperLib.Topology.FixedPoint.Wardowski
public import PaperLib.Topology.MetricSpace.SuperMetric

/-!
# Definitions for $S^F$-Contractions and Bianchini $S^F$-Contractions

Core contractive predicates and auxiliary-function distance sums for `arXiv:2603.10556v1`:
asymptotic regularity, Reich, Bianchini, Kannan $F$-, $S^B$-, $S^K$-, $S^F$-, Kannan $S^F$-,
and Bianchini $S^F$-contractions, together with orbital sequential continuity.

## Main declarations

- `IsAsymptoticallyRegularAt`, `IsAsymptoticallyRegular`, `HasOrbitalSequentialContinuity`:
  asymptotic regularity and orbital sequential continuity in super-metric spaces.
- `IsReichContraction`, `IsBianchiniContractionWith`, `IsBianchiniContraction`,
  `IsKannanFContractionWith`, `IsKannanFContraction`: classical metric generalizations of
  Banach and Kannan contractions.
- `auxSum`, `IsSBContractionWith`, `IsSBContraction`, `IsSKContractionWith`, `IsSKContraction`,
  `IsSFContractionWith`, `IsSFContraction`, `IsKannanSFContractionWith`,
  `IsKannanSFContraction`, `IsBianchiniSFContractionWith`, `IsBianchiniSFContraction`:
  contractive conditions incorporating an auxiliary map $S : W \times W \to W$.

## Source correspondence

- `sn-article.tex`:
  - Section 1 (`L164–368`): `IsReichContraction`, `IsBianchiniContraction`,
    `IsAsymptoticallyRegularAt`, `IsAsymptoticallyRegular`, `IsKannanFContraction`,
    `IsSBContraction` (Definition 4), `IsSKContraction` (Definition 5).
  - Section 2 (`L377–383`): `auxSum`, `IsSFContractionWith`, `IsSFContraction`
    (Definition 9).
  - Section 3 (`L842–913`): `IsKannanSFContractionWith`, `IsKannanSFContraction`
    (Definition 10), `IsBianchiniSFContractionWith`, `IsBianchiniSFContraction`
    (Definition 11).

## Implementation notes

- Definition 6 (`sn-article.tex:317`) prints an existential quantifier ("there exist two distinct
  sequences") where universal quantification over sequences is intended; we use the universal
  super-metric predicate `SuperMetric.IsSuperMetric` from
  `PaperLib.Topology.MetricSpace.SuperMetric`.
-/

public section

open Filter Function Set PaperLib
open scoped Topology

namespace Papers.arxiv_2603_10556

section Regularity

variable {W : Type*}

/-- A self-mapping $T : W \to W$ is *asymptotically regular at $x_0 \in W$* with respect to $d$
if $\lim_{n \to \infty} d(T^n x_0, T^{n + 1} x_0) = 0$. -/
@[expose]
def IsAsymptoticallyRegularAt (d : W → W → ℝ) (T : W → W) (x₀ : W) : Prop :=
  Tendsto (fun n ↦ d (T^[n] x₀) (T^[n + 1] x₀)) atTop (nhds 0)

lemma isAsymptoticallyRegularAt_def (d : W → W → ℝ) (T : W → W) (x₀ : W) :
    IsAsymptoticallyRegularAt d T x₀ =
      Tendsto (fun n ↦ d (T^[n] x₀) (T^[n + 1] x₀)) atTop (nhds 0) := rfl

@[grind =]
lemma isAsymptoticallyRegularAt_iff {d : W → W → ℝ} {T : W → W} {x₀ : W} :
    IsAsymptoticallyRegularAt d T x₀ ↔
      Tendsto (fun n ↦ d (T^[n] x₀) (T^[n + 1] x₀)) atTop (nhds 0) := Iff.rfl

/-- A self-mapping $T : W \to W$ is *asymptotically regular* on $W$ with respect to $d$ if it is
asymptotically regular at every $x_0 \in W$. -/
@[expose]
def IsAsymptoticallyRegular (d : W → W → ℝ) (T : W → W) : Prop :=
  ∀ x₀ : W, IsAsymptoticallyRegularAt d T x₀

lemma isAsymptoticallyRegular_def (d : W → W → ℝ) (T : W → W) :
    IsAsymptoticallyRegular d T = ∀ x₀ : W, IsAsymptoticallyRegularAt d T x₀ := rfl

@[grind =]
lemma isAsymptoticallyRegular_iff {d : W → W → ℝ} {T : W → W} :
    IsAsymptoticallyRegular d T ↔ ∀ x₀ : W, IsAsymptoticallyRegularAt d T x₀ := Iff.rfl

/-- Orbital sequential continuity of $T$ with respect to $d$: if $d(T^n u, v) \to 0$, then
$d(T(T^n u), T v) \to 0$. -/
@[expose]
def HasOrbitalSequentialContinuity (d : W → W → ℝ) (T : W → W) : Prop :=
  ∀ u v : W, Tendsto (fun n ↦ d (T^[n] u) v) atTop (nhds 0) →
    Tendsto (fun n ↦ d (T (T^[n] u)) (T v)) atTop (nhds 0)

lemma hasOrbitalSequentialContinuity_def (d : W → W → ℝ) (T : W → W) :
    HasOrbitalSequentialContinuity d T =
      ∀ u v : W, Tendsto (fun n ↦ d (T^[n] u) v) atTop (nhds 0) →
        Tendsto (fun n ↦ d (T (T^[n] u)) (T v)) atTop (nhds 0) := rfl

@[grind =]
lemma hasOrbitalSequentialContinuity_iff {d : W → W → ℝ} {T : W → W} :
    HasOrbitalSequentialContinuity d T ↔
      ∀ u v : W, Tendsto (fun n ↦ d (T^[n] u) v) atTop (nhds 0) →
        Tendsto (fun n ↦ d (T (T^[n] u)) (T v)) atTop (nhds 0) := Iff.rfl

/-- Every continuous self-mapping on a metric space satisfies orbital sequential continuity. -/
theorem hasOrbitalSequentialContinuity_of_continuous [MetricSpace W] {T : W → W}
    (hT : Continuous T) : HasOrbitalSequentialContinuity (dist : W → W → ℝ) T := by
  intro u v huv
  rw [← tendsto_iff_dist_tendsto_zero] at huv ⊢
  exact (hT.continuousAt.tendsto).comp huv

end Regularity

/-! ### Classical Metric Contraction Predicates -/

section ClassicalMetricContractions

variable {W : Type*} [PseudoMetricSpace W]

/-- Reich's three-parameter contraction condition with $a, b, c \ge 0$ and $a + b + c < 1$. -/
@[expose]
def IsReichContraction (a b c : ℝ) (T : W → W) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c < 1 ∧
    ∀ x y : W, dist (T x) (T y) ≤ a * dist x (T x) + b * dist y (T y) + c * dist x y

lemma isReichContraction_def (a b c : ℝ) (T : W → W) :
    IsReichContraction a b c T =
      (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c < 1 ∧
        ∀ x y : W, dist (T x) (T y) ≤ a * dist x (T x) + b * dist y (T y) + c * dist x y) := rfl

@[grind =]
lemma isReichContraction_iff {a b c : ℝ} {T : W → W} :
    IsReichContraction a b c T ↔
      0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c < 1 ∧
        ∀ x y : W, dist (T x) (T y) ≤ a * dist x (T x) + b * dist y (T y) + c * dist x y := Iff.rfl

/-- Bianchini's contraction condition with constant $\beta \in (0, 1)$. -/
@[expose]
def IsBianchiniContractionWith (β : ℝ) (T : W → W) : Prop :=
  0 < β ∧ β < 1 ∧ ∀ x y : W, dist (T x) (T y) ≤ β * max (dist x (T x)) (dist y (T y))

lemma isBianchiniContractionWith_def (β : ℝ) (T : W → W) :
    IsBianchiniContractionWith β T =
      (0 < β ∧ β < 1 ∧ ∀ x y : W, dist (T x) (T y) ≤ β * max (dist x (T x)) (dist y (T y))) :=
  rfl

@[grind =]
lemma isBianchiniContractionWith_iff {β : ℝ} {T : W → W} :
    IsBianchiniContractionWith β T ↔
      0 < β ∧ β < 1 ∧ ∀ x y : W, dist (T x) (T y) ≤ β * max (dist x (T x)) (dist y (T y)) :=
  Iff.rfl

/-- Existential form of Bianchini's contraction condition. -/
@[expose]
def IsBianchiniContraction (T : W → W) : Prop :=
  ∃ β, IsBianchiniContractionWith β T

lemma isBianchiniContraction_def (T : W → W) :
    IsBianchiniContraction T = ∃ β, IsBianchiniContractionWith β T := rfl

@[simp, grind =]
lemma isBianchiniContraction_iff {T : W → W} :
    IsBianchiniContraction T ↔ ∃ β, IsBianchiniContractionWith β T := Iff.rfl

/-- Batra–Gupta–Sahni's Kannan $(F, \omega)$-contraction condition. -/
@[expose]
def IsKannanFContractionWith (F : ℝ → ℝ) (ω : ℝ) (T : W → W) : Prop :=
  IsWardowskiFunction F ∧ 0 < ω ∧
    (∀ x y : W, T x ≠ T y → T x ≠ x ∨ T y ≠ y) ∧
    ∀ x y : W, T x ≠ T y →
      ω + F (dist (T x) (T y)) ≤ F ((dist x (T x) + dist y (T y)) / 2)

lemma isKannanFContractionWith_def (F : ℝ → ℝ) (ω : ℝ) (T : W → W) :
    IsKannanFContractionWith F ω T =
      (IsWardowskiFunction F ∧ 0 < ω ∧
        (∀ x y : W, T x ≠ T y → T x ≠ x ∨ T y ≠ y) ∧
        ∀ x y : W, T x ≠ T y →
          ω + F (dist (T x) (T y)) ≤ F ((dist x (T x) + dist y (T y)) / 2)) := rfl

@[grind =]
lemma isKannanFContractionWith_iff {F : ℝ → ℝ} {ω : ℝ} {T : W → W} :
    IsKannanFContractionWith F ω T ↔
      IsWardowskiFunction F ∧ 0 < ω ∧
        (∀ x y : W, T x ≠ T y → T x ≠ x ∨ T y ≠ y) ∧
        ∀ x y : W, T x ≠ T y →
          ω + F (dist (T x) (T y)) ≤ F ((dist x (T x) + dist y (T y)) / 2) := Iff.rfl

/-- Existential form of Kannan $F$-contraction. -/
@[expose]
def IsKannanFContraction (F : ℝ → ℝ) (T : W → W) : Prop :=
  ∃ ω, IsKannanFContractionWith F ω T

lemma isKannanFContraction_def (F : ℝ → ℝ) (T : W → W) :
    IsKannanFContraction F T = ∃ ω, IsKannanFContractionWith F ω T := rfl

@[simp, grind =]
lemma isKannanFContraction_iff {F : ℝ → ℝ} {T : W → W} :
    IsKannanFContraction F T ↔ ∃ ω, IsKannanFContractionWith F ω T := Iff.rfl

end ClassicalMetricContractions

/-! ### Auxiliary-Function Distance Sums and $S$-Contraction Predicates -/

section AuxiliaryContractions

variable {W : Type*}

/-- The auxiliary-function symmetric sum $d(x, S(x, y)) + d(y, S(x, y))$. -/
@[expose]
def auxSum (d : W → W → ℝ) (S : W → W → W) (x y : W) : ℝ :=
  d x (S x y) + d y (S x y)

lemma auxSum_def (d : W → W → ℝ) (S : W → W → W) (x y : W) :
    auxSum d S x y = d x (S x y) + d y (S x y) := by rfl

@[simp, grind =]
lemma auxSum_apply (d : W → W → ℝ) (S : W → W → W) (x y : W) :
    auxSum d S x y = d x (S x y) + d y (S x y) := by rfl

lemma auxSum_nonneg {s : ℝ} {d : W → W → ℝ} (hd : SuperMetric.IsSuperMetric s d)
    (S : W → W → W) (x y : W) : 0 ≤ auxSum d S x y :=
  add_nonneg (hd.nonneg x _) (hd.nonneg y _)

lemma auxSum_eq_zero_iff {s : ℝ} {d : W → W → ℝ} (hd : SuperMetric.IsSuperMetric s d)
    {S : W → W → W} {x y : W} :
    auxSum d S x y = 0 ↔ x = S x y ∧ y = S x y := by
  simp only [auxSum_apply]
  rw [add_eq_zero_iff_of_nonneg (hd.nonneg x _) (hd.nonneg y _), hd.eq_zero_iff, hd.eq_zero_iff]

lemma auxSum_pos_of_ne {s : ℝ} {d : W → W → ℝ} (hd : SuperMetric.IsSuperMetric s d)
    (S : W → W → W) {x y : W} (hxy : x ≠ y) : 0 < auxSum d S x y := by
  refine lt_of_le_of_ne (auxSum_nonneg hd S x y) ?_
  intro h0
  obtain ⟨hx, hy⟩ := (auxSum_eq_zero_iff hd).mp h0.symm
  exact hxy (hx.trans hy.symm)

lemma auxSum_self_of_idemp {s : ℝ} {d : W → W → ℝ} (hd : SuperMetric.IsSuperMetric s d)
    {S : W → W → W} (hS : ∀ x, S x x = x) (x : W) :
    auxSum d S x x = 0 := by
  simp [auxSum_apply, hS x, hd.self]

lemma auxSum_left (d : W → W → ℝ) (x y : W) (hd0 : d x x = 0) :
    auxSum d (fun a _ ↦ a) x y = d y x := by
  simp [auxSum_apply, hd0]

/-- Bessem's $(S^B, \beta)$-contraction condition with $\beta \in (0, 1)$. -/
@[expose]
def IsSBContractionWith (d : W → W → ℝ) (S : W → W → W) (β : ℝ) (T : W → W) : Prop :=
  0 < β ∧ β < 1 ∧ ∀ x y : W, auxSum d S (T x) (T y) ≤ β * auxSum d S x y

lemma isSBContractionWith_def (d : W → W → ℝ) (S : W → W → W) (β : ℝ) (T : W → W) :
    IsSBContractionWith d S β T =
      (0 < β ∧ β < 1 ∧ ∀ x y : W, auxSum d S (T x) (T y) ≤ β * auxSum d S x y) := rfl

@[grind =]
lemma isSBContractionWith_iff {d : W → W → ℝ} {S : W → W → W} {β : ℝ} {T : W → W} :
    IsSBContractionWith d S β T ↔
      0 < β ∧ β < 1 ∧ ∀ x y : W, auxSum d S (T x) (T y) ≤ β * auxSum d S x y := Iff.rfl

/-- Existential form of Bessem's $S^B$-contraction condition. -/
@[expose]
def IsSBContraction (d : W → W → ℝ) (S : W → W → W) (T : W → W) : Prop :=
  ∃ β, IsSBContractionWith d S β T

lemma isSBContraction_def (d : W → W → ℝ) (S : W → W → W) (T : W → W) :
    IsSBContraction d S T = ∃ β, IsSBContractionWith d S β T := rfl

@[simp, grind =]
lemma isSBContraction_iff {d : W → W → ℝ} {S : W → W → W} {T : W → W} :
    IsSBContraction d S T ↔ ∃ β, IsSBContractionWith d S β T := Iff.rfl

/-- Bessem's $(S^K, \beta)$-contraction condition with $\beta \in (0, 1)$. -/
@[expose]
def IsSKContractionWith (d : W → W → ℝ) (S : W → W → W) (β : ℝ) (T : W → W) : Prop :=
  0 < β ∧ β < 1 ∧
    ∀ x y : W, auxSum d S (T x) (T y) ≤ (β / 2) * (auxSum d S x (T x) + auxSum d S y (T y))

lemma isSKContractionWith_def (d : W → W → ℝ) (S : W → W → W) (β : ℝ) (T : W → W) :
    IsSKContractionWith d S β T =
      (0 < β ∧ β < 1 ∧
        ∀ x y : W, auxSum d S (T x) (T y) ≤
          (β / 2) * (auxSum d S x (T x) + auxSum d S y (T y))) := rfl

@[grind =]
lemma isSKContractionWith_iff {d : W → W → ℝ} {S : W → W → W} {β : ℝ} {T : W → W} :
    IsSKContractionWith d S β T ↔
      0 < β ∧ β < 1 ∧
        ∀ x y : W, auxSum d S (T x) (T y) ≤
          (β / 2) * (auxSum d S x (T x) + auxSum d S y (T y)) := Iff.rfl

/-- Existential form of Bessem's $S^K$-contraction condition. -/
@[expose]
def IsSKContraction (d : W → W → ℝ) (S : W → W → W) (T : W → W) : Prop :=
  ∃ β, IsSKContractionWith d S β T

lemma isSKContraction_def (d : W → W → ℝ) (S : W → W → W) (T : W → W) :
    IsSKContraction d S T = ∃ β, IsSKContractionWith d S β T := rfl

@[simp, grind =]
lemma isSKContraction_iff {d : W → W → ℝ} {S : W → W → W} {T : W → W} :
    IsSKContraction d S T ↔ ∃ β, IsSKContractionWith d S β T := Iff.rfl

/-- $(S^F, \omega)$-contraction condition (Definition 9): $F \in \mathcal{F}$,
$\omega > 0$, and whenever `auxSum d S (T x) (T y) ≠ 0`, `auxSum d S x y ≠ 0` and
$\omega + F(\mathrm{auxSum}(Tx, Ty)) \le F(\mathrm{auxSum}(x, y))$. -/
@[expose]
def IsSFContractionWith (d : W → W → ℝ) (S : W → W → W) (F : ℝ → ℝ) (ω : ℝ) (T : W → W) :
    Prop :=
  IsWardowskiFunction F ∧ 0 < ω ∧
    ∀ x y : W, auxSum d S (T x) (T y) ≠ 0 →
      auxSum d S x y ≠ 0 ∧ ω + F (auxSum d S (T x) (T y)) ≤ F (auxSum d S x y)

lemma isSFContractionWith_def (d : W → W → ℝ) (S : W → W → W) (F : ℝ → ℝ) (ω : ℝ) (T : W → W) :
    IsSFContractionWith d S F ω T =
      (IsWardowskiFunction F ∧ 0 < ω ∧
        ∀ x y : W, auxSum d S (T x) (T y) ≠ 0 →
          auxSum d S x y ≠ 0 ∧ ω + F (auxSum d S (T x) (T y)) ≤ F (auxSum d S x y)) := rfl

@[grind =]
lemma isSFContractionWith_iff {d : W → W → ℝ} {S : W → W → W} {F : ℝ → ℝ} {ω : ℝ} {T : W → W} :
    IsSFContractionWith d S F ω T ↔
      IsWardowskiFunction F ∧ 0 < ω ∧
        ∀ x y : W, auxSum d S (T x) (T y) ≠ 0 →
          auxSum d S x y ≠ 0 ∧ ω + F (auxSum d S (T x) (T y)) ≤ F (auxSum d S x y) := Iff.rfl

/-- Constructor for `IsSFContractionWith` on a super-metric space when $S$ is idempotent
($S(x, x) = x$), where `auxSum d S x y ≠ 0` follows automatically. -/
theorem IsSFContractionWith.of_isSuperMetric {s : ℝ} {d : W → W → ℝ}
    (hd : SuperMetric.IsSuperMetric s d) {S : W → W → W} (hS : ∀ x, S x x = x)
    {F : ℝ → ℝ} {ω : ℝ} {T : W → W}
    (hF : IsWardowskiFunction F) (hω : 0 < ω)
    (hT : ∀ x y : W, auxSum d S (T x) (T y) ≠ 0 →
      ω + F (auxSum d S (T x) (T y)) ≤ F (auxSum d S x y)) :
    IsSFContractionWith d S F ω T := by
  refine ⟨hF, hω, fun x y hne ↦ ⟨fun h0 ↦ ?_, hT x y hne⟩⟩
  obtain ⟨hx, hy⟩ := (auxSum_eq_zero_iff hd).mp h0
  have hxy : x = y := hx.trans hy.symm
  subst hxy
  exact hne (auxSum_self_of_idemp hd hS (T x))

/-- Existential form of $S^F$-contraction (Definition 9). -/
@[expose]
def IsSFContraction (d : W → W → ℝ) (S : W → W → W) (F : ℝ → ℝ) (T : W → W) : Prop :=
  ∃ ω, IsSFContractionWith d S F ω T

lemma isSFContraction_def (d : W → W → ℝ) (S : W → W → W) (F : ℝ → ℝ) (T : W → W) :
    IsSFContraction d S F T = ∃ ω, IsSFContractionWith d S F ω T := rfl

@[simp, grind =]
lemma isSFContraction_iff {d : W → W → ℝ} {S : W → W → W} {F : ℝ → ℝ} {T : W → W} :
    IsSFContraction d S F T ↔ ∃ ω, IsSFContractionWith d S F ω T := Iff.rfl

/-- Kannan $(S^F, \omega)$-contraction condition (Definition 10). -/
@[expose]
def IsKannanSFContractionWith (d : W → W → ℝ) (S : W → W → W) (F : ℝ → ℝ) (ω : ℝ) (T : W → W) :
    Prop :=
  IsWardowskiFunction F ∧ 0 < ω ∧
    (∀ x y : W, auxSum d S (T x) (T y) ≠ 0 →
      auxSum d S x (T x) ≠ 0 ∨ auxSum d S y (T y) ≠ 0) ∧
    ∀ x y : W, auxSum d S (T x) (T y) ≠ 0 →
      ω + F (auxSum d S (T x) (T y)) ≤ F ((auxSum d S x (T x) + auxSum d S y (T y)) / 2)

lemma isKannanSFContractionWith_def (d : W → W → ℝ) (S : W → W → W) (F : ℝ → ℝ) (ω : ℝ)
    (T : W → W) :
    IsKannanSFContractionWith d S F ω T =
      (IsWardowskiFunction F ∧ 0 < ω ∧
        (∀ x y : W, auxSum d S (T x) (T y) ≠ 0 →
          auxSum d S x (T x) ≠ 0 ∨ auxSum d S y (T y) ≠ 0) ∧
        ∀ x y : W, auxSum d S (T x) (T y) ≠ 0 →
          ω + F (auxSum d S (T x) (T y)) ≤
            F ((auxSum d S x (T x) + auxSum d S y (T y)) / 2)) := rfl

@[grind =]
lemma isKannanSFContractionWith_iff {d : W → W → ℝ} {S : W → W → W} {F : ℝ → ℝ} {ω : ℝ}
    {T : W → W} :
    IsKannanSFContractionWith d S F ω T ↔
      IsWardowskiFunction F ∧ 0 < ω ∧
        (∀ x y : W, auxSum d S (T x) (T y) ≠ 0 →
          auxSum d S x (T x) ≠ 0 ∨ auxSum d S y (T y) ≠ 0) ∧
        ∀ x y : W, auxSum d S (T x) (T y) ≠ 0 →
          ω + F (auxSum d S (T x) (T y)) ≤
            F ((auxSum d S x (T x) + auxSum d S y (T y)) / 2) := Iff.rfl

/-- Existential form of Kannan $S^F$-contraction (Definition 10). -/
@[expose]
def IsKannanSFContraction (d : W → W → ℝ) (S : W → W → W) (F : ℝ → ℝ) (T : W → W) : Prop :=
  ∃ ω, IsKannanSFContractionWith d S F ω T

lemma isKannanSFContraction_def (d : W → W → ℝ) (S : W → W → W) (F : ℝ → ℝ) (T : W → W) :
    IsKannanSFContraction d S F T = ∃ ω, IsKannanSFContractionWith d S F ω T := rfl

@[simp, grind =]
lemma isKannanSFContraction_iff {d : W → W → ℝ} {S : W → W → W} {F : ℝ → ℝ} {T : W → W} :
    IsKannanSFContraction d S F T ↔ ∃ ω, IsKannanSFContractionWith d S F ω T := Iff.rfl

/-- Bianchini $(S^F, \omega)$-contraction condition (Definition 11). -/
@[expose]
def IsBianchiniSFContractionWith (d : W → W → ℝ) (S : W → W → W) (F : ℝ → ℝ) (ω : ℝ)
    (T : W → W) : Prop :=
  IsWardowskiFunction F ∧ 0 < ω ∧
    (∀ x y : W, auxSum d S (T x) (T y) ≠ 0 →
      auxSum d S x (T x) ≠ 0 ∨ auxSum d S y (T y) ≠ 0) ∧
    ∀ x y : W, auxSum d S (T x) (T y) ≠ 0 →
      ω + F (auxSum d S (T x) (T y)) ≤ F (max (auxSum d S x (T x)) (auxSum d S y (T y)))

lemma isBianchiniSFContractionWith_def (d : W → W → ℝ) (S : W → W → W) (F : ℝ → ℝ) (ω : ℝ)
    (T : W → W) :
    IsBianchiniSFContractionWith d S F ω T =
      (IsWardowskiFunction F ∧ 0 < ω ∧
        (∀ x y : W, auxSum d S (T x) (T y) ≠ 0 →
          auxSum d S x (T x) ≠ 0 ∨ auxSum d S y (T y) ≠ 0) ∧
        ∀ x y : W, auxSum d S (T x) (T y) ≠ 0 →
          ω + F (auxSum d S (T x) (T y)) ≤
            F (max (auxSum d S x (T x)) (auxSum d S y (T y)))) := rfl

@[grind =]
lemma isBianchiniSFContractionWith_iff {d : W → W → ℝ} {S : W → W → W} {F : ℝ → ℝ} {ω : ℝ}
    {T : W → W} :
    IsBianchiniSFContractionWith d S F ω T ↔
      IsWardowskiFunction F ∧ 0 < ω ∧
        (∀ x y : W, auxSum d S (T x) (T y) ≠ 0 →
          auxSum d S x (T x) ≠ 0 ∨ auxSum d S y (T y) ≠ 0) ∧
        ∀ x y : W, auxSum d S (T x) (T y) ≠ 0 →
          ω + F (auxSum d S (T x) (T y)) ≤
            F (max (auxSum d S x (T x)) (auxSum d S y (T y))) := Iff.rfl

/-- Existential form of Bianchini $S^F$-contraction (Definition 11). -/
@[expose]
def IsBianchiniSFContraction (d : W → W → ℝ) (S : W → W → W) (F : ℝ → ℝ) (T : W → W) : Prop :=
  ∃ ω, IsBianchiniSFContractionWith d S F ω T

lemma isBianchiniSFContraction_def (d : W → W → ℝ) (S : W → W → W) (F : ℝ → ℝ) (T : W → W) :
    IsBianchiniSFContraction d S F T = ∃ ω, IsBianchiniSFContractionWith d S F ω T := rfl

@[simp, grind =]
lemma isBianchiniSFContraction_iff {d : W → W → ℝ} {S : W → W → W} {F : ℝ → ℝ} {T : W → W} :
    IsBianchiniSFContraction d S F T ↔ ∃ ω, IsBianchiniSFContractionWith d S F ω T := Iff.rfl

end AuxiliaryContractions

end Papers.arxiv_2603_10556
