module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Benzmüller, Daniel Kirchner,
   "First-Order Modal Logic in HOL: Deep and Shallow Embeddings with Automated Faithfulness
   (Extended Preprint)", arXiv:2607.10880 (v2), https://arxiv.org/abs/2607.10880. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10880.LowenheimSkolem

/-!
# Elementary Substructure Transfer and Global Faithfulness Construction

Formalizes the minimal-shallow elementary-substructure predicates and the bounded finite-depth
witness model construction (`MinFMLinHOL_ElementarySubstructure.thy`, lines 269–335,
`arXiv:2607.10880v2` §8 and Appendix):

- `MinS_ES`, `nValid_ES`, and `MinS_ES_Univ`: packaging elementary-substructure truth transfer
  between `(WW, RR, II, Set.range gg)` and `(WW', RR, II, DD)`;
- `exists_surj_nLimit` (`gg_ex`): existence of a surjective assignment onto the saturated limit
  domain `nLimit`;
- `relativeTruthD_restrict_R` (`restrict_R`): invariance of deep truth under restricting `R` to
  edges within `W`;
- `specificSeed`, `specificRel`, `specificWorldSeed`, `specificWorlds`, `specificDomain`,
  `specificAssign`, and `valid_specific` (`MinS_specific`): concrete elementary-substructure
  construction transferring truth from an arbitrary model `(W₀, R₀, I₀, D₀)` and assignment `g₀`
  to a surjective assignment `specificAssign` on `(specificWorlds, specificRel)`.

## Source correspondence

- `MinFMLinHOL_ElementarySubstructure.thy` (lines 269–335, Figures
  `fig:MinFMLinHOL_ElementarySubstructure_4` and `fig:MinFMLinHOL_ElementarySubstructure_5`):
  `MinS_ES`, `nValid_ES` (`𝒩_valid_ES`), `MinS_ES_Univ`, `exists_surj_nLimit` (`gg_ex`),
  `relativeTruthD_restrict_R` (`restrict_R`), and the `MinS_specific` constructions and lemmas.
-/

public section

namespace Papers.arxiv_2607_10880

universe u v r

open Formula
open scoped SetRel

section MinimalShallowES

/-- Minimal-shallow elementary-substructure predicate (`MinS_ES`): `(WW, RR, II, Set.range gg)` is
an elementary substructure of `(WW', RR, II, DD)`. -/
def MinS_ES {w : Type u} {D : Type v} {Sig : Type r} (WW : Set w) (RR : SetRel w w)
    (II : Sig → w → SetRel D D) (gg : ℕ → D) (WW' : Set w) (DD : Set D) : Prop :=
  ElementarySubstructure WW RR II (Set.range gg) WW' RR II DD

/-- Definitional expansion of `MinS_ES`. -/
lemma minS_ES_def {w : Type u} {D : Type v} {Sig : Type r} (WW : Set w) (RR : SetRel w w)
    (II : Sig → w → SetRel D D) (gg : ℕ → D) (WW' : Set w) (DD : Set D) :
    MinS_ES WW RR II gg WW' DD =
      ElementarySubstructure WW RR II (Set.range gg) WW' RR II DD := by
  unfold MinS_ES
  rfl

/-- Characterization of `MinS_ES`. -/
@[simp]
theorem minS_ES_iff {w : Type u} {D : Type v} {Sig : Type r} (WW : Set w) (RR : SetRel w w)
    (II : Sig → w → SetRel D D) (gg : ℕ → D) (WW' : Set w) (DD : Set D) :
    MinS_ES WW RR II gg WW' DD ↔
      ElementarySubstructure WW RR II (Set.range gg) WW' RR II DD := Iff.rfl

/-- Operational truth transfer inside `MinS_ES` (`𝒩_valid_ES`): at any `u ∈ WW`, deep truth in
`(WW', RR, II, DD)` agrees with deep truth in `(WW, RR, II, Set.range gg)`. -/
theorem nValid_ES {w : Type u} {D : Type v} {Sig : Type r} {WW WW' : Set w} {RR : SetRel w w}
    {II : Sig → w → SetRel D D} {gg : ℕ → D} {DD : Set D} {u : w} {φ : Formula Sig}
    (hES : MinS_ES WW RR II gg WW' DD) (hu : u ∈ WW) :
    φ.RelativeTruthD WW' RR II DD gg u ↔
      φ.RelativeTruthD WW RR II (Set.range gg) gg u :=
  (elementarySubstructure_iff _ _ _ _ _ _ _ _ |>.mp (minS_ES_iff _ _ _ _ _ _ |>.mp hES)).2.2
    u gg φ hu (fun x ↦ ⟨x, rfl⟩)

/-- Universal-domain specialization (`MinS_ES_Univ`) of `MinS_ES` against `WW' = Set.univ` and
`DD = Set.univ`. -/
def MinS_ES_Univ {w : Type u} {D : Type v} {Sig : Type r} (RR : SetRel w w)
    (II : Sig → w → SetRel D D) (gg : ℕ → D) (WW : Set w) : Prop :=
  MinS_ES WW RR II gg Set.univ Set.univ

/-- Definitional expansion of `MinS_ES_Univ`. -/
lemma minS_ES_Univ_def {w : Type u} {D : Type v} {Sig : Type r} (RR : SetRel w w)
    (II : Sig → w → SetRel D D) (gg : ℕ → D) (WW : Set w) :
    MinS_ES_Univ RR II gg WW = MinS_ES WW RR II gg Set.univ Set.univ := by
  unfold MinS_ES_Univ
  rfl

/-- Characterization of `MinS_ES_Univ`. -/
@[simp]
theorem minS_ES_Univ_iff {w : Type u} {D : Type v} {Sig : Type r} (RR : SetRel w w)
    (II : Sig → w → SetRel D D) (gg : ℕ → D) (WW : Set w) :
    MinS_ES_Univ RR II gg WW ↔ MinS_ES WW RR II gg Set.univ Set.univ := Iff.rfl

/-- Surjectivity onto the saturated limit domain (`gg_ex`): whenever `D₀` is nonempty and both
`D₀` and `W₀` are countable, there exists `gg : ℕ → D` whose range is `nLimit D₀ W₀ W R I D'`. -/
theorem exists_surj_nLimit {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    [Countable Sig] {D₀ D' : Set D} {W₀ W : Set w} (R : SetRel w w)
    (I : Sig → w → SetRel D D) (hne : D₀.Nonempty) (hcD : D₀.Countable) (hcW : W₀.Countable) :
    ∃ gg : ℕ → D, Set.range gg = nLimit D₀ W₀ W R I D' := by
  have hcount : (nLimit D₀ W₀ W R I D').Countable := countable_nLimit hcD hcW W R I D'
  have hneN : (nLimit D₀ W₀ W R I D').Nonempty :=
    ⟨hne.some, base_subset_nLimit D₀ W₀ W R I D' hne.some_mem⟩
  obtain ⟨gg, hgg⟩ := hcount.exists_eq_range hneN
  exact ⟨gg, hgg.symm⟩

/-- Restricting the accessibility relation `R` to pairs inside `W` leaves deep relative truth
invariant at any world `u ∈ W` (`restrict_R`). -/
theorem relativeTruthD_restrict_R {w : Type u} {D : Type v} {Sig : Type r} {W : Set w}
    {R : SetRel w w} {I : Sig → w → SetRel D D} {D₀ : Set D} {g : ℕ → D} {u : w}
    {φ : Formula Sig} (hu : u ∈ W) :
    φ.RelativeTruthD W R I D₀ g u ↔
      φ.RelativeTruthD W {p | p.1 ∈ W ∧ p.2 ∈ W ∧ p ∈ R} I D₀ g u := by
  induction φ generalizing g u with
  | atm r x y => simp
  | neg φ ih => simp [ih hu]
  | and φ ψ ihφ ihψ => simp [ihφ hu, ihψ hu]
  | ex x φ ih =>
    simp only [relativeTruthD_ex]
    exact exists_congr fun d ↦ and_congr_right fun _ ↦ ih hu
  | dia φ ih =>
    simp only [relativeTruthD_dia, Set.mem_ofPred_eq]
    exact exists_congr fun v ↦
      ⟨fun ⟨hv, huv, hφ⟩ ↦ ⟨hv, ⟨hu, hv, huv⟩, (ih hv).mp hφ⟩,
       fun ⟨hv, ⟨_, _, huv⟩, hφ⟩ ↦ ⟨hv, huv, (ih hv).mpr hφ⟩⟩

end MinimalShallowES

section SpecificConstruction

/-- Countable seed sub-domain `DD₀` generated by the values of `g₀` below `φ.fresh` together
with `g₀ 0` (`MinS_specific.DD₀`). -/
def specificSeed {D : Type v} {Sig : Type r} (g₀ : ℕ → D) (φ : Formula Sig) : Set D :=
  {d | (∃ x : ℕ, x < φ.fresh ∧ d = g₀ x) ∨ d = g₀ 0}

/-- Membership characterization for `specificSeed`. -/
@[simp] theorem mem_specificSeed_iff {D : Type v} {Sig : Type r} {g₀ : ℕ → D}
    {φ : Formula Sig} {d : D} :
    d ∈ specificSeed g₀ φ ↔ (∃ x : ℕ, x < φ.fresh ∧ d = g₀ x) ∨ d = g₀ 0 := by
  unfold specificSeed
  exact Iff.rfl

/-- `specificSeed g₀ φ` is nonempty (contains `g₀ 0`). -/
theorem specificSeed_nonempty {D : Type v} {Sig : Type r} (g₀ : ℕ → D) (φ : Formula Sig) :
    (specificSeed g₀ φ).Nonempty :=
  ⟨g₀ 0, mem_specificSeed_iff.mpr (Or.inr rfl)⟩

/-- `specificSeed g₀ φ` is contained in `D₀` whenever `g₀` maps into `D₀` (`DD₀_in_DD`). -/
theorem specificSeed_subset {D : Type v} {Sig : Type r} {D₀ : Set D} {g₀ : ℕ → D}
    (φ : Formula Sig) (hg₀ : ∀ x : ℕ, g₀ x ∈ D₀) :
    specificSeed g₀ φ ⊆ D₀ := by
  rintro d hd
  rcases mem_specificSeed_iff.mp hd with ⟨x, _, rfl⟩ | rfl
  · exact hg₀ x
  · exact hg₀ 0

/-- `specificSeed g₀ φ` is countable (`DD₀_countable`). -/
theorem specificSeed_countable {D : Type v} {Sig : Type r} (g₀ : ℕ → D) (φ : Formula Sig) :
    (specificSeed g₀ φ).Countable := by
  refine (Set.countable_range g₀).mono ?_
  rintro d hd
  rcases mem_specificSeed_iff.mp hd with ⟨x, _, rfl⟩ | rfl
  · exact ⟨x, rfl⟩
  · exact ⟨0, rfl⟩

/-- Accessibility relation `RR` restricted to vertices reachable from `u` within `φ.modalDepth`
steps of `R₀` and targets in `W₀` (`MinS_specific.RR`). -/
def specificRel {w : Type u} {Sig : Type r} (W₀ : Set w) (R₀ : SetRel w w) (φ : Formula Sig)
    (u : w) : SetRel w w :=
  {p | (∃ n ≤ φ.modalDepth, (u, p.1) ∈ relPow R₀ n) ∧ p.2 ∈ W₀ ∧ p ∈ R₀}

/-- Membership characterization for `specificRel`. -/
@[simp] theorem mem_specificRel_iff {w : Type u} {Sig : Type r} {W₀ : Set w} {R₀ : SetRel w w}
    {φ : Formula Sig} {u x y : w} :
    (x, y) ∈ specificRel W₀ R₀ φ u ↔
      (∃ n ≤ φ.modalDepth, (u, x) ∈ relPow R₀ n) ∧ y ∈ W₀ ∧ (x, y) ∈ R₀ := by
  unfold specificRel
  exact Iff.rfl

/-- Initial saturated world set `WW₀` generated from `{u}` under `(W₀, R₀, I₀, D₀)`
(`MinS_specific.WW₀`). -/
noncomputable def specificWorldSeed {w : Type u} {D : Type v} {Sig : Type r}
    (R₀ : SetRel w w) (I₀ : Sig → w → SetRel D D) (W₀ : Set w) (D₀ : Set D)
    (g₀ : ℕ → D) (φ : Formula Sig) (u : w) : Set w :=
  let _ : Nonempty D := ⟨g₀ 0⟩
  wLimit (specificSeed g₀ φ) {u} W₀ R₀ I₀ D₀

private lemma specificWorldSeed_eq {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    (R₀ : SetRel w w) (I₀ : Sig → w → SetRel D D) (W₀ : Set w) (D₀ : Set D)
    (g₀ : ℕ → D) (φ : Formula Sig) (u : w) :
    specificWorldSeed R₀ I₀ W₀ D₀ g₀ φ u = wLimit (specificSeed g₀ φ) {u} W₀ R₀ I₀ D₀ := by
  unfold specificWorldSeed
  rfl

/-- `specificWorldSeed` is contained in `W₀` whenever `u ∈ W₀` (`WW₀_in_W₀`). -/
theorem specificWorldSeed_subset {w : Type u} {D : Type v} {Sig : Type r}
    {R₀ : SetRel w w} {I₀ : Sig → w → SetRel D D} {W₀ : Set w} {D₀ : Set D}
    {g₀ : ℕ → D} {φ : Formula Sig} {u : w} (hu : u ∈ W₀) :
    specificWorldSeed R₀ I₀ W₀ D₀ g₀ φ u ⊆ W₀ := by
  let _ : Nonempty D := ⟨g₀ 0⟩
  rw [specificWorldSeed_eq]
  exact (wLimit_subset _ _ W₀ R₀ I₀ D₀).trans (Set.union_subset (Set.singleton_subset_iff.mpr hu)
    Set.Subset.rfl)

/-- `specificWorldSeed` is countable (`WW₀_countable`). -/
theorem specificWorldSeed_countable {w : Type u} {D : Type v} {Sig : Type r} [Countable Sig]
    (R₀ : SetRel w w) (I₀ : Sig → w → SetRel D D) (W₀ : Set w) (D₀ : Set D)
    (g₀ : ℕ → D) (φ : Formula Sig) (u : w) :
    (specificWorldSeed R₀ I₀ W₀ D₀ g₀ φ u).Countable := by
  let _ : Nonempty D := ⟨g₀ 0⟩
  rw [specificWorldSeed_eq]
  exact countable_wLimit (specificSeed_countable g₀ φ) (Set.countable_singleton u) W₀ R₀ I₀ D₀

/-- `u` lies in `specificWorldSeed`. -/
theorem mem_specificWorldSeed {w : Type u} {D : Type v} {Sig : Type r}
    (R₀ : SetRel w w) (I₀ : Sig → w → SetRel D D) (W₀ : Set w) (D₀ : Set D)
    (g₀ : ℕ → D) (φ : Formula Sig) (u : w) :
    u ∈ specificWorldSeed R₀ I₀ W₀ D₀ g₀ φ u := by
  let _ : Nonempty D := ⟨g₀ 0⟩
  rw [specificWorldSeed_eq]
  exact base_subset_wLimit _ _ W₀ R₀ I₀ D₀ (Set.mem_singleton u)

/-- Countable saturated world set `WW` for `(W₀, specificRel, I₀, D₀)` (`MinS_specific.WW`). -/
noncomputable def specificWorlds {w : Type u} {D : Type v} {Sig : Type r}
    (R₀ : SetRel w w) (I₀ : Sig → w → SetRel D D) (W₀ : Set w) (D₀ : Set D)
    (g₀ : ℕ → D) (φ : Formula Sig) (u : w) : Set w :=
  let _ : Nonempty D := ⟨g₀ 0⟩
  wLimit (specificSeed g₀ φ) (specificWorldSeed R₀ I₀ W₀ D₀ g₀ φ u) W₀
    (specificRel W₀ R₀ φ u) I₀ D₀

private lemma specificWorlds_eq {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    (R₀ : SetRel w w) (I₀ : Sig → w → SetRel D D) (W₀ : Set w) (D₀ : Set D)
    (g₀ : ℕ → D) (φ : Formula Sig) (u : w) :
    specificWorlds R₀ I₀ W₀ D₀ g₀ φ u =
      wLimit (specificSeed g₀ φ) (specificWorldSeed R₀ I₀ W₀ D₀ g₀ φ u) W₀
        (specificRel W₀ R₀ φ u) I₀ D₀ := by
  unfold specificWorlds
  rfl

/-- Countable saturated individual domain `DD` for `(W₀, specificRel, I₀, D₀)` (`MinS_specific.DD`).
-/
noncomputable def specificDomain {w : Type u} {D : Type v} {Sig : Type r}
    (R₀ : SetRel w w) (I₀ : Sig → w → SetRel D D) (W₀ : Set w) (D₀ : Set D)
    (g₀ : ℕ → D) (φ : Formula Sig) (u : w) : Set D :=
  let _ : Nonempty D := ⟨g₀ 0⟩
  nLimit (specificSeed g₀ φ) (specificWorldSeed R₀ I₀ W₀ D₀ g₀ φ u) W₀
    (specificRel W₀ R₀ φ u) I₀ D₀

private lemma specificDomain_eq {w : Type u} {D : Type v} {Sig : Type r} [Nonempty D]
    (R₀ : SetRel w w) (I₀ : Sig → w → SetRel D D) (W₀ : Set w) (D₀ : Set D)
    (g₀ : ℕ → D) (φ : Formula Sig) (u : w) :
    specificDomain R₀ I₀ W₀ D₀ g₀ φ u =
      nLimit (specificSeed g₀ φ) (specificWorldSeed R₀ I₀ W₀ D₀ g₀ φ u) W₀
        (specificRel W₀ R₀ φ u) I₀ D₀ := by
  unfold specificDomain
  rfl

/-- `(specificWorlds, specificRel, I₀, specificDomain)` is an elementary substructure of
`(W₀, specificRel, I₀, D₀)` (`MinS_specific.ES`). -/
theorem specific_es {w : Type u} {D : Type v} {Sig : Type r}
    {R₀ : SetRel w w} {I₀ : Sig → w → SetRel D D} {W₀ : Set w} {D₀ : Set D}
    {g₀ : ℕ → D} {φ : Formula Sig} {u : w}
    (hg₀ : ∀ x : ℕ, g₀ x ∈ D₀) (hu : u ∈ W₀) :
    ElementarySubstructure
      (specificWorlds R₀ I₀ W₀ D₀ g₀ φ u) (specificRel W₀ R₀ φ u) I₀
      (specificDomain R₀ I₀ W₀ D₀ g₀ φ u)
      W₀ (specificRel W₀ R₀ φ u) I₀ D₀ := by
  let _ : Nonempty D := ⟨g₀ 0⟩
  rw [specificWorlds_eq, specificDomain_eq]
  exact elementarySubstructure_wLimit_nLimit
    (specificSeed_subset φ hg₀) (specificWorldSeed_subset hu)

/-- Base world `u` lies in `specificWorlds` (`MinS_specific.w_in_WW`). -/
theorem mem_specificWorlds {w : Type u} {D : Type v} {Sig : Type r}
    {R₀ : SetRel w w} {I₀ : Sig → w → SetRel D D} {W₀ : Set w} {D₀ : Set D}
    {g₀ : ℕ → D} {φ : Formula Sig} {u : w} :
    u ∈ specificWorlds R₀ I₀ W₀ D₀ g₀ φ u := by
  let _ : Nonempty D := ⟨g₀ 0⟩
  rw [specificWorlds_eq]
  exact base_subset_wLimit _ _ W₀ (specificRel W₀ R₀ φ u) I₀ D₀
    (mem_specificWorldSeed R₀ I₀ W₀ D₀ g₀ φ u)

private theorem exists_specificAssign {w : Type u} {D : Type v} {Sig : Type r} [Countable Sig]
    (R₀ : SetRel w w) (I₀ : Sig → w → SetRel D D) (W₀ : Set w) (D₀ : Set D)
    (g₀ : ℕ → D) (φ : Formula Sig) (u : w) :
    ∃ gg : ℕ → D,
      (∀ x : ℕ, φ.isFree x → gg x = g₀ x) ∧
        Set.range gg = specificDomain R₀ I₀ W₀ D₀ g₀ φ u := by
  let _ : Nonempty D := ⟨g₀ 0⟩
  obtain ⟨gg₀, hgg₀⟩ := exists_surj_nLimit (specificRel W₀ R₀ φ u) I₀
    (specificSeed_nonempty g₀ φ) (specificSeed_countable g₀ φ)
    (specificWorldSeed_countable R₀ I₀ W₀ D₀ g₀ φ u)
  rw [← specificDomain_eq] at hgg₀
  let gg' : ℕ → D := fun x ↦ if x < φ.fresh then g₀ x else gg₀ (x - φ.fresh)
  refine ⟨gg', fun x hx ↦ ?_, Set.ext fun d ↦ ?_⟩
  · simp [gg', lt_fresh_of_isFree hx]
  · constructor
    · rintro ⟨x, rfl⟩
      dsimp only [gg']
      split_ifs with hx
      · rw [specificDomain_eq]
        exact base_subset_nLimit _ _ W₀ (specificRel W₀ R₀ φ u) I₀ D₀
          (mem_specificSeed_iff.mpr (Or.inl ⟨x, hx, rfl⟩))
      · rw [← hgg₀]
        exact ⟨x - φ.fresh, rfl⟩
    · intro hd
      rw [← hgg₀] at hd
      rcases hd with ⟨k, rfl⟩
      refine ⟨k + φ.fresh, ?_⟩
      have hnot : ¬ (k + φ.fresh < φ.fresh) := by omega
      simp [gg', hnot]

/-- Assignment `gg : ℕ → D` surjective onto `specificDomain` and agreeing with `g₀` on all free
variables of `φ` (`MinS_specific.gg`). -/
noncomputable def specificAssign {w : Type u} {D : Type v} {Sig : Type r} [Countable Sig]
    (R₀ : SetRel w w) (I₀ : Sig → w → SetRel D D) (W₀ : Set w) (D₀ : Set D)
    (g₀ : ℕ → D) (φ : Formula Sig) (u : w) : ℕ → D :=
  (exists_specificAssign R₀ I₀ W₀ D₀ g₀ φ u).choose

/-- `specificAssign` agrees with `g₀` on every free variable of `φ` (`MinS_specific.gg_g₀`). -/
theorem specificAssign_eq_on_freeVars {w : Type u} {D : Type v} {Sig : Type r} [Countable Sig]
    (R₀ : SetRel w w) (I₀ : Sig → w → SetRel D D) (W₀ : Set w) (D₀ : Set D)
    (g₀ : ℕ → D) (φ : Formula Sig) (u : w) {x : ℕ} (hx : φ.isFree x) :
    specificAssign R₀ I₀ W₀ D₀ g₀ φ u x = g₀ x :=
  (exists_specificAssign R₀ I₀ W₀ D₀ g₀ φ u).choose_spec.1 x hx

/-- `specificAssign` is surjective onto `specificDomain` (`MinS_specific.gg_surj`). -/
theorem range_specificAssign {w : Type u} {D : Type v} {Sig : Type r} [Countable Sig]
    (R₀ : SetRel w w) (I₀ : Sig → w → SetRel D D) (W₀ : Set w) (D₀ : Set D)
    (g₀ : ℕ → D) (φ : Formula Sig) (u : w) :
    Set.range (specificAssign R₀ I₀ W₀ D₀ g₀ φ u) =
      specificDomain R₀ I₀ W₀ D₀ g₀ φ u :=
  (exists_specificAssign R₀ I₀ W₀ D₀ g₀ φ u).choose_spec.2

/-- Elementary-substructure certificate `MinS_ES` for `specificAssign` (`MinS_specific.ES'`). -/
theorem specific_es' {w : Type u} {D : Type v} {Sig : Type r} [Countable Sig]
    {R₀ : SetRel w w} {I₀ : Sig → w → SetRel D D} {W₀ : Set w} {D₀ : Set D}
    {g₀ : ℕ → D} {φ : Formula Sig} {u : w}
    (hg₀ : ∀ x : ℕ, g₀ x ∈ D₀) (hu : u ∈ W₀) :
    MinS_ES (specificWorlds R₀ I₀ W₀ D₀ g₀ φ u) (specificRel W₀ R₀ φ u) I₀
      (specificAssign R₀ I₀ W₀ D₀ g₀ φ u) W₀ D₀ := by
  rw [minS_ES_iff, range_specificAssign]
  exact specific_es hg₀ hu

private theorem relPow_specificRel_subset {w : Type u} {Sig : Type r} (W₀ : Set w)
    (R₀ : SetRel w w) (φ : Formula Sig) (u : w) (m : ℕ) :
    relPow (specificRel W₀ R₀ φ u) m ⊆ relPow R₀ m := by
  refine relPow_mono (fun ⟨x, y⟩ hxy ↦ ?_) m
  exact (mem_specificRel_iff.mp hxy).2.2

private theorem relPow_restricted_mem_left {w : Type u} {W₀ : Set w} {R₀ : SetRel w w}
    {u x : w} {m : ℕ} (hu : u ∈ W₀)
    (hux : (u, x) ∈ relPow {p : w × w | p.1 ∈ W₀ ∧ p.2 ∈ W₀ ∧ p ∈ R₀} m) :
    x ∈ W₀ := by
  cases m with
  | zero =>
    simp only [relPow_zero, SetRel.mem_id] at hux
    subst hux
    exact hu
  | succ m =>
    rw [relPow_succ] at hux
    rcases SetRel.mem_comp.mp hux with ⟨z, _, hzx⟩
    exact hzx.2.1

/-- Deep truth preservation (`MinS_specific.valid_specific`): deep relative truth in the
constructed countable elementary sub-model `(specificWorlds, specificRel, I₀, range specificAssign)`
under `specificAssign` coincides with deep relative truth in `(W₀, R₀, I₀, D₀)` under `g₀`. -/
theorem valid_specific {w : Type u} {D : Type v} {Sig : Type r} [Countable Sig]
    {R₀ : SetRel w w} {I₀ : Sig → w → SetRel D D} {W₀ : Set w} {D₀ : Set D}
    {g₀ : ℕ → D} {φ : Formula Sig} {u : w}
    (hg₀ : ∀ x : ℕ, g₀ x ∈ D₀) (hu : u ∈ W₀) :
    φ.RelativeTruthD
        (specificWorlds R₀ I₀ W₀ D₀ g₀ φ u)
        (specificRel W₀ R₀ φ u) I₀
        (Set.range (specificAssign R₀ I₀ W₀ D₀ g₀ φ u))
        (specificAssign R₀ I₀ W₀ D₀ g₀ φ u) u ↔
      φ.RelativeTruthD W₀ R₀ I₀ D₀ g₀ u := by
  let WW := specificWorlds R₀ I₀ W₀ D₀ g₀ φ u
  let RR := specificRel W₀ R₀ φ u
  let gg := specificAssign R₀ I₀ W₀ D₀ g₀ φ u
  let R' : SetRel w w := {p | p.2 ∈ W₀ ∧ p ∈ R₀}
  let R'' : SetRel w w := {p | p.1 ∈ W₀ ∧ p.2 ∈ W₀ ∧ p ∈ R₀}
  have h1 : φ.RelativeTruthD WW RR I₀ (Set.range gg) gg u ↔
      φ.RelativeTruthD W₀ RR I₀ D₀ gg u :=
    (nValid_ES (specific_es' hg₀ hu) mem_specificWorlds).symm
  have h2 : φ.RelativeTruthD W₀ RR I₀ D₀ gg u ↔
      φ.RelativeTruthD W₀ R' I₀ D₀ gg u := by
    refine relativeTruthD_eq_of_accEquivN (accEquivNI fun m hm x y hux ↦ ?_)
    have hux₀ : (u, x) ∈ relPow R₀ m := relPow_specificRel_subset W₀ R₀ φ u m hux
    simp only [RR, R', mem_specificRel_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨m, hm, hux₀⟩, h⟩⟩
  have h3 : φ.RelativeTruthD W₀ R' I₀ D₀ gg u ↔
      φ.RelativeTruthD W₀ R'' I₀ D₀ gg u := by
    refine (relativeTruthD_eq_of_accEquivN (R := R'') (R' := R')
      (accEquivNI fun m _ x y hux ↦ ?_)).symm
    have hx : x ∈ W₀ := relPow_restricted_mem_left hu hux
    simp only [R'', R', Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩
  have h4 : φ.RelativeTruthD W₀ R'' I₀ D₀ gg u ↔
      φ.RelativeTruthD W₀ R₀ I₀ D₀ gg u :=
    (relativeTruthD_restrict_R hu).symm
  have h5 : φ.RelativeTruthD W₀ R₀ I₀ D₀ gg u ↔
      φ.RelativeTruthD W₀ R₀ I₀ D₀ g₀ u :=
    relativeTruthD_eq_of_eqOn_freeVars fun x hx ↦
      specificAssign_eq_on_freeVars R₀ I₀ W₀ D₀ g₀ φ u hx
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

end SpecificConstruction

end Papers.arxiv_2607_10880
