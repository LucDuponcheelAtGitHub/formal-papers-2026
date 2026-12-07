module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Rosenke, Mark Scheibner,
   "Fanciful Figurines flip Free Flood-It -- Polynomial-Time Miniature Painting on Co-gem-free
   Graphs", arXiv:2602.00690 (v1), https://arxiv.org/abs/2602.00690. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2602_00690.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Equivalence of Miniature Painting and Free Flood-It (`arXiv:2602.00690v1`, Section 3)

This module proves Lemma 5 (`lma:recursive_painting`) and Theorem 6
(`thm:painting_flooding_equivalence`) of Rosenke and Scheibner (`arXiv:2602.00690v1`), establishing
the exact correspondence between `s`-stroke Miniature Painting plans and `(s - 1)`-move Free
Flood-It sequences on connected graphs, together with:

* polynomial-time many-one reductions (`Cslib.Complexity.PolyTimeReducible`) between
  `FreeFloodItLang` and `MiniaturePaintingLang` on any class of connected graphs; and
* concrete counterexample witnesses on `⊥ : SimpleGraph (Fin 2)` showing that connectedness of `G`
  is necessary for both Lemma 5 and Theorem 6 (logged in `README.md` `## Formalization Notes`).

## Main results

* `lma_recursive_painting` (`lma:recursive_painting`): on a connected graph `G`, `t` can be
  painted in `s` strokes iff `G` admits a recursive `s`-stroke painting plan for `t`.
* `canPaintIn_succ_iff_canFloodIn`, `thm_painting_flooding_equivalence`
  (`thm:painting_flooding_equivalence`): on a connected graph `G`, for `1 ≤ s`, `CanPaintIn G t s`
  iff `CanFloodIn G t (s - 1)`.
* `canPaintInLe_succ_iff_canFloodInLe`: decision-version equivalence `CanPaintInLe G t (k + 1) ↔
  CanFloodInLe G t k`.
* `polyTimeReducible_freeFloodIt_miniaturePainting`: polynomial-time many-one reduction from
  `FreeFloodItLang Pred` to `MiniaturePaintingLang Pred` for any class `Pred` of connected graphs.
* `counterexample_recursive_painting_disconnected`,
  `counterexample_painting_flooding_equivalence_disconnected`: counterexamples on disconnected `G`.
-/

public section

namespace Papers.arxiv_2602_00690

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM

section RecursiveAndFlooding

variable {V C : Type*}

/-- If `P` has `P[0].area = Set.univ`, then `paintingAt P i` is total (always `some`) for every
`i ≥ 1`. -/
private theorem exists_some_paintingAt_of_univ {P : List (Stroke V C)}
    (huniv : ∀ h : 0 < P.length, P[0].area = Set.univ)
    {i : ℕ} (hi : 1 ≤ i) (hle : i ≤ P.length) (v : V) :
    ∃ c : C, paintingAt P i v = some c := by
  induction i with
  | zero => omega
  | succ m ih =>
    rw [paintingAt_succ (by omega)]
    by_cases hm : m = 0
    · subst hm
      have h0 : 0 < P.length := by omega
      have hmem : v ∈ P[0].area := by rw [huniv h0]; exact Set.mem_univ v
      exact ⟨P[0].color, applyStroke_of_mem hmem⟩
    · by_cases hv : v ∈ P[m].area
      · exact ⟨P[m].color, applyStroke_of_mem hv⟩
      · rw [applyStroke_of_notMem hv]
        exact ih (by omega) (by omega)

/-- On a connected graph `G`, a stroke covering `Set.univ` applied to `emptyPainting` is
recursive. -/
private theorem isRecursiveStroke_univ {G : SimpleGraph V} (hconn : G.Connected) (c : C) :
    IsRecursiveStroke G emptyPainting ⟨Set.univ, c⟩ := by
  rw [isRecursiveStroke_iff]
  refine ⟨isPaintingArea_univ hconn, isMonochromatic_emptyPainting Set.univ, ?_⟩
  rw [isColorComponent_iff_exists_colorComponent]
  obtain ⟨v₀⟩ := hconn.nonempty
  refine ⟨v₀, ?_⟩
  ext w
  simp only [Set.mem_univ, true_iff, mem_colorComponent_iff]
  obtain ⟨p⟩ := hconn.preconnected v₀ w
  have hlift : ∀ {x y : V} (r : G.Walk x y),
      (sameColorGraph G (applyStroke ⟨Set.univ, c⟩ emptyPainting)).Reachable x y := by
    intro x y r
    induction r with
    | nil => exact Reachable.rfl
    | @cons a b d hab _ ih =>
      refine (Adj.reachable (show (sameColorGraph G _).Adj a b from ⟨hab, ?_⟩)).trans ih
      rw [applyStroke_of_mem (Set.mem_univ a), applyStroke_of_mem (Set.mem_univ b)]
  exact hlift p

/-- Helper predicate: every stroke at index `i ≥ k` in `P` is recursive. -/
private def TailRecursive (G : SimpleGraph V) (P : List (Stroke V C)) (k : ℕ) : Prop :=
  ∀ (i : ℕ) (hi : i < P.length), k ≤ i → IsRecursiveStroke G (paintingAt P i) P[i]

/-- Downward induction step turning a painting plan with `P[0].area = Set.univ` and recursive
suffix `[k, s)` into a fully recursive painting plan of the same length. -/
private theorem exists_isRecursivePlan_of_tailRecursive {G : SimpleGraph V} {t : V → C} {s : ℕ}
    (hconn : G.Connected) :
    ∀ k : ℕ, (∃ P : List (Stroke V C), IsPaintingPlan G t P ∧ P.length = s ∧
      (∀ h : 0 < P.length, P[0].area = Set.univ) ∧ TailRecursive G P k) →
      ∃ P : List (Stroke V C), IsRecursivePlan G t P ∧ P.length = s := by
  intro k
  induction k with
  | zero =>
    rintro ⟨P, hP, hlen, huniv, hrec⟩
    exact ⟨P, isRecursivePlan_iff.mpr ⟨hP, fun i hi ↦ hrec i hi (Nat.zero_le i), huniv⟩, hlen⟩
  | succ k ih =>
    rintro ⟨P, hP, hlen, huniv, hrec⟩
    by_cases hk : k < P.length
    · by_cases hk0 : k = 0
      · subst hk0
        refine ih ⟨P, hP, hlen, huniv, fun i hi _ ↦ ?_⟩
        by_cases hi0 : i = 0
        · subst hi0
          have harea0 : P[0].area = Set.univ := huniv hk
          have hσ : P[0] = ⟨Set.univ, P[0].color⟩ := Stroke.ext harea0 rfl
          rw [paintingAt_zero, hσ]
          exact isRecursiveStroke_univ hconn P[0].color
        · exact hrec i hi (by omega)
      · classical
        obtain ⟨v₀, hv₀⟩ := (hP.area_isPaintingArea (List.getElem_mem hk)).nonempty
        let A : Set V := colorComponent G (paintingAt P (k + 1)) v₀
        have hPk_sub_A : P[k].area ⊆ A := by
          refine subset_colorComponent_of_isPaintingArea
            (hP.area_isPaintingArea (List.getElem_mem hk)) ?_ hv₀
          rw [isMonochromatic_iff]
          intro u w hu hw
          rw [paintingAt_succ hk, applyStroke_of_mem hu, applyStroke_of_mem hw]
        let P' : List (Stroke V C) := List.ofFn fun i : Fin P.length ↦
          if i.val ≤ k ∧ (P[i.val].area ∩ A).Nonempty then ⟨P[i.val].area ∪ A, P[i.val].color⟩
          else P[i.val]
        have hP'len : P'.length = P.length := List.length_ofFn
        have hP'get : ∀ (i : ℕ) (hi : i < P.length),
            P'[i]'(hP'len ▸ hi) =
              if i ≤ k ∧ (P[i].area ∩ A).Nonempty then ⟨P[i].area ∪ A, P[i].color⟩ else P[i] := by
          intro i hi
          simp [P']
        have hP'gt : ∀ (i : ℕ) (hi : i < P.length), k < i → P'[i]'(hP'len ▸ hi) = P[i] := by
          intro i hi hki
          have hnot : ¬ (i ≤ k ∧ (P[i].area ∩ A).Nonempty) := fun h ↦ by omega
          simp only [hP'get i hi, hnot, ↓reduceIte]
        have hP'col : ∀ (i : ℕ) (hi : i < P.length), (P'[i]'(hP'len ▸ hi)).color = P[i].color := by
          intro i hi
          rw [hP'get i hi]
          split_ifs <;> rfl
        have hP'area_k : (P'[k]'(hP'len ▸ hk)).area = A := by
          have hcond : k ≤ k ∧ (P[k].area ∩ A).Nonempty :=
            ⟨le_rfl, ⟨v₀, hv₀, self_mem_colorComponent G _ v₀⟩⟩
          simp only [hP'get k hk, hcond, and_self, ite_true]
          exact Set.union_eq_right.mpr hPk_sub_A
        have hP'univ : ∀ h : 0 < P'.length, P'[0].area = Set.univ := by
          intro h0
          have h0P : 0 < P.length := hP'len ▸ h0
          rw [hP'get 0 h0P]
          split_ifs
          · simp [huniv h0P]
          · exact huniv h0P
        have hP'areas : ∀ σ ∈ P', IsPaintingArea G σ.area := by
          intro σ hσ
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hσ
          have hiP : i < P.length := hP'len ▸ hi
          rw [hP'get i hiP]
          split_ifs with hc
          · exact (hP.area_isPaintingArea (List.getElem_mem hiP)).union
              (isPaintingArea_colorComponent G _ v₀) hc.2
          · exact hP.area_isPaintingArea (List.getElem_mem hiP)
        have hP'notA : ∀ (m : ℕ), m ≤ k + 1 → ∀ v : V, v ∉ A →
            paintingAt P' m v = paintingAt P m v := by
          intro m hm
          induction m with
          | zero => intro _ _; rw [paintingAt_zero, paintingAt_zero]
          | succ r ihr =>
            intro v hvA
            have hrP : r < P.length := by omega
            have hrP' : r < P'.length := hP'len ▸ hrP
            rw [paintingAt_succ hrP', paintingAt_succ hrP]
            have hmem_iff : v ∈ P'[r].area ↔ v ∈ P[r].area := by
              rw [hP'get r hrP]
              split_ifs
              · simp [hvA]
              · rfl
            by_cases hvr : v ∈ P[r].area
            · rw [applyStroke_of_mem (hmem_iff.mpr hvr), applyStroke_of_mem hvr, hP'col r hrP]
            · rw [applyStroke_of_notMem (mt hmem_iff.mp hvr), applyStroke_of_notMem hvr]
              exact ihr (by omega) v hvA
        have hP'paint_k1 : paintingAt P' (k + 1) = paintingAt P (k + 1) := by
          funext v
          by_cases hvA : v ∈ A
          · have hk' : k < P'.length := hP'len ▸ hk
            rw [paintingAt_succ hk', applyStroke_of_mem (hP'area_k ▸ hvA), hP'col k hk]
            have heq := painting_eq_of_mem_colorComponent hvA
            rw [heq, paintingAt_succ hk, applyStroke_of_mem hv₀]
          · exact hP'notA (k + 1) le_rfl v hvA
        have hP'paint_ge : ∀ m : ℕ, k + 1 ≤ m → m ≤ P.length →
            paintingAt P' m = paintingAt P m := by
          intro m hkm hmle
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
          induction d with
          | zero => simpa using hP'paint_k1
          | succ d ihd =>
            have hidxP : k + 1 + d < P.length := by omega
            have hidxP' : k + 1 + d < P'.length := hP'len ▸ hidxP
            have heq : k + 1 + (d + 1) = (k + 1 + d) + 1 := by omega
            rw [heq, paintingAt_succ hidxP', paintingAt_succ hidxP, ihd (by omega) (by omega),
              hP'gt (k + 1 + d) hidxP (by omega)]
        have hP'plan : IsPaintingPlan G t P' := by
          rw [isPaintingPlan_iff]
          refine ⟨fun hnil ↦
            hP.ne_nil (List.eq_nil_of_length_eq_zero (by rw [← hP'len, hnil]; rfl)),
            hP'areas, ?_⟩
          rw [← paintingAt_length, hP'len, hP'paint_ge P.length (by omega) le_rfl,
            paintingAt_length, hP.applyPlan_eq]
        have hP'mono_A : ∀ m : ℕ, m ≤ k → IsMonochromatic (paintingAt P' m) A := by
          intro m hm
          induction m with
          | zero => rw [paintingAt_zero]; exact isMonochromatic_emptyPainting A
          | succ r ihr =>
            have hrP : r < P.length := by omega
            have hrP' : r < P'.length := hP'len ▸ hrP
            rw [paintingAt_succ hrP']
            by_cases hinter : (P[r].area ∩ A).Nonempty
            · have hsub : A ⊆ P'[r].area := by
                have hcond : r ≤ k ∧ (P[r].area ∩ A).Nonempty := ⟨by omega, hinter⟩
                simp only [hP'get r hrP, hcond]
                exact Set.subset_union_right
              rw [isMonochromatic_iff]
              intro u w hu hw
              rw [applyStroke_of_mem (hsub hu), applyStroke_of_mem (hsub hw)]
            · have hdisj : ∀ x ∈ A, x ∉ P'[r].area := by
                intro x hxA hxP'
                have hnot : ¬ (r ≤ k ∧ (P[r].area ∩ A).Nonempty) := fun h ↦ hinter h.2
                simp only [hP'get r hrP, hnot, ↓reduceIte] at hxP'
                exact hinter ⟨x, hxP', hxA⟩
              rw [isMonochromatic_iff]
              intro u w hu hw
              rw [applyStroke_of_notMem (hdisj u hu), applyStroke_of_notMem (hdisj w hw)]
              exact isMonochromatic_iff.mp (ihr (by omega)) hu hw
        refine ih ⟨P', hP'plan, hP'len.trans hlen, hP'univ, fun i hi hki ↦ ?_⟩
        have hiP : i < P.length := hP'len ▸ hi
        rcases eq_or_lt_of_le hki with rfl | hgt
        · rw [isRecursiveStroke_iff]
          refine ⟨hP'area_k ▸ isPaintingArea_colorComponent G _ v₀,
            hP'area_k ▸ hP'mono_A k le_rfl, ?_⟩
          rw [← paintingAt_succ hi, hP'paint_k1, hP'area_k,
            isColorComponent_iff_exists_colorComponent]
          exact ⟨v₀, rfl⟩
        · rw [hP'paint_ge i (by omega) (by omega), hP'gt i hiP hgt]
          exact hrec i hiP (by omega)
    · exact ih ⟨P, hP, hlen, huniv, fun i hi _ ↦ hrec i hi (by omega)⟩

/-- **Lemma 5 (`lma:recursive_painting`)**: on a connected graph `G`, a template `t` can be
painted in `s` strokes if and only if `G` admits a recursive `s`-stroke painting plan for `t`.
(Connectedness is necessary; see `counterexample_recursive_painting_disconnected`.) -/
theorem lma_recursive_painting {G : SimpleGraph V} (hconn : G.Connected) (t : V → C) (s : ℕ) :
    CanPaintIn G t s ↔ ∃ P : List (Stroke V C), IsRecursivePlan G t P ∧ P.length = s := by
  rw [canPaintIn_iff]
  constructor
  · rintro ⟨P₀, hP₀, hlen⟩
    have h0 : 0 < P₀.length := List.length_pos_iff.mpr hP₀.ne_nil
    let P₁ : List (Stroke V C) := P₀.set 0 ⟨Set.univ, P₀[0].color⟩
    have hP₁len : P₁.length = s := by simp [P₁, hlen]
    have hP₁ne : P₁ ≠ [] := by
      intro hnil
      have hlen0 : P₁.length = 0 := by simp [hnil]
      omega
    have hP₁univ : ∀ h : 0 < P₁.length, P₁[0].area = Set.univ := by
      intro _; simp [P₁]
    have hP₁areas : ∀ σ ∈ P₁, IsPaintingArea G σ.area := by
      intro σ hσ
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hσ
      by_cases hi0 : i = 0
      · subst hi0; rw [hP₁univ hi]; exact isPaintingArea_univ hconn
      · have hiP₀ : i < P₀.length := by simpa [P₁] using hi
        have hget : P₁[i] = P₀[i] := by simp [P₁, List.getElem_set_ne (Ne.symm hi0)]
        rw [hget]
        exact hP₀.area_isPaintingArea (List.getElem_mem hiP₀)
    have hP₁paint : applyPlan P₁ emptyPainting = totalPainting t := by
      funext v
      obtain ⟨hfin, _, hcol_j⟩ := mem_finalizedSet_finalizingIndex hP₀ v
      obtain ⟨hj, hvj, hlast_j⟩ := mem_finalizedSet_iff.mp hfin
      let j := finalizingIndex P₀ v
      have hj₁ : j < P₁.length := by simpa [P₁] using hj
      rw [totalPainting_apply]
      refine (applyPlan_eq_some_of_last (i := j) hj₁ ?_ ?_).trans ?_
      · by_cases hj0 : j = 0
        · simp only [hj0]; rw [hP₁univ (by omega)]; exact Set.mem_univ v
        · simpa [P₁, List.getElem_set_ne (Ne.symm hj0)] using hvj
      · intro k hk hjk
        have hk0 : k ≠ 0 := by omega
        have hkP₀ : k < P₀.length := by simpa [P₁] using hk
        simpa [P₁, List.getElem_set_ne (Ne.symm hk0)] using hlast_j k hkP₀ hjk
      · by_cases hj0 : j = 0
        · simp only [hj0, P₁, List.getElem_set_self]
          exact congrArg some (by simpa [j, hj0] using hcol_j)
        · simp only [P₁, List.getElem_set_ne (Ne.symm hj0)]
          exact congrArg some hcol_j
    exact exists_isRecursivePlan_of_tailRecursive hconn s
      ⟨P₁, isPaintingPlan_iff.mpr ⟨hP₁ne, hP₁areas, hP₁paint⟩, hP₁len, hP₁univ,
        fun i hi hge ↦ by omega⟩
  · rintro ⟨P, hrec, hlen⟩
    exact ⟨P, (isRecursivePlan_iff.mp hrec).1, hlen⟩

/-- Shift-free form of Theorem 6 (`thm:painting_flooding_equivalence`): on a connected graph `G`,
there is an `(s + 1)`-stroke painting plan for `t` iff there is an `s`-move flooding sequence for
`G` initially painted with `t`. -/
theorem canPaintIn_succ_iff_canFloodIn {G : SimpleGraph V} (hconn : G.Connected) :
    ∀ (s : ℕ) (t : V → C), CanPaintIn G t (s + 1) ↔ CanFloodIn G t s := by
  intro s
  induction s with
  | zero =>
    intro t
    rw [canPaintIn_iff, canFloodIn_iff]
    constructor
    · rintro ⟨P, hP, hlen⟩
      refine ⟨[], ?_, rfl⟩
      rw [isFloodingSeq_iff, applyFloodSeq_nil, isConstantPainting_iff]
      match P, hlen, isPaintingPlan_iff.mp hP with
      | [σ], _, ⟨_, _, hpaint⟩ =>
        intro u v
        have hu : applyStroke σ emptyPainting u = some (t u) := by
          simpa [applyPlan_cons, applyPlan_nil] using congrFun hpaint u
        have hv : applyStroke σ emptyPainting v = some (t v) := by
          simpa [applyPlan_cons, applyPlan_nil] using congrFun hpaint v
        have hu_mem : u ∈ σ.area := by
          by_contra hnu; rw [applyStroke_of_notMem hnu] at hu; simp at hu
        have hv_mem : v ∈ σ.area := by
          by_contra hnv; rw [applyStroke_of_notMem hnv] at hv; simp at hv
        rw [applyStroke_of_mem hu_mem] at hu
        rw [applyStroke_of_mem hv_mem] at hv
        exact (Option.some.inj hu).symm.trans (Option.some.inj hv)
    · rintro ⟨S, hS, hlen⟩
      have hSnil : S = [] := List.eq_nil_of_length_eq_zero hlen
      subst hSnil
      rw [isFloodingSeq_iff, applyFloodSeq_nil, isConstantPainting_iff] at hS
      obtain ⟨v₀⟩ := hconn.nonempty
      refine ⟨[⟨Set.univ, t v₀⟩], isPaintingPlan_iff.mpr ⟨List.cons_ne_nil _ _, ?_, ?_⟩, rfl⟩
      · intro σ hσ
        simp only [List.mem_singleton] at hσ
        subst hσ
        exact isPaintingArea_univ hconn
      · funext v
        rw [applyPlan_cons, applyPlan_nil, applyStroke_of_mem (Set.mem_univ v),
          totalPainting_apply, hS v₀ v]
  | succ s ih =>
    intro t
    constructor
    · intro hpaint
      rw [lma_recursive_painting hconn] at hpaint
      obtain ⟨P, hrec, hlen⟩ := hpaint
      obtain ⟨hPplan, hPrec, hPuniv⟩ := isRecursivePlan_iff.mp hrec
      let Q := P.take (s + 1)
      let σ := P[s + 1]'(by omega)
      have hQlen : Q.length = s + 1 := by simp [Q, hlen]
      have hQne : Q ≠ [] := by intro h; simp [h] at hQlen
      have hQareas : ∀ τ ∈ Q, IsPaintingArea G τ.area :=
        fun τ hτ ↦ hPplan.area_isPaintingArea (List.mem_of_mem_take hτ)
      have htotal : ∀ v : V, ∃ c : C, paintingAt P (s + 1) v = some c :=
        exists_some_paintingAt_of_univ hPuniv (by omega) (by omega)
      choose t' ht' using htotal
      have hQpaint : applyPlan Q emptyPainting = totalPainting t' := by
        funext v
        rw [← paintingAt_eq_applyPlan_take, ht' v, totalPainting_apply]
      have hQcan : CanPaintIn G t' (s + 1) :=
        canPaintIn_iff.mpr ⟨Q, isPaintingPlan_iff.mpr ⟨hQne, hQareas, hQpaint⟩, hQlen⟩
      obtain ⟨S', hS'flood, hS'len⟩ := canFloodIn_iff.mp ((ih t').mp hQcan)
      obtain ⟨hσ_area, hσ_mono, hσ_comp⟩ := isRecursiveStroke_iff.mp (hPrec (s + 1) (by omega))
      obtain ⟨v₀, hv₀⟩ := hσ_area.nonempty
      have hcc_eq : colorComponent G (totalPainting t) v₀ = σ.area := by
        have hcomp : IsColorComponent G (totalPainting t) σ.area := by
          have hp_eq : applyStroke σ (paintingAt P (s + 1)) = totalPainting t := by
            rw [← paintingAt_succ (by omega), show s + 1 + 1 = P.length by omega,
              paintingAt_length, hPplan.applyPlan_eq]
          rw [← hp_eq]
          exact hσ_comp
        obtain ⟨w, hw⟩ := isColorComponent_iff_exists_colorComponent.mp hcomp
        rw [hw] at hv₀ ⊢
        exact colorComponent_eq_of_mem hv₀
      have hflood_step : applyFlood G t ⟨v₀, t' v₀⟩ = t' := by
        funext v
        by_cases hv : v ∈ σ.area
        · rw [applyFlood_of_mem (hcc_eq.symm ▸ hv)]
          have hmono := isMonochromatic_iff.mp hσ_mono hv₀ hv
          rw [ht' v₀, ht' v] at hmono
          exact Option.some.inj hmono
        · rw [applyFlood_of_notMem (hcc_eq.symm ▸ hv)]
          have hp_eq : applyStroke σ (paintingAt P (s + 1)) v = some (t v) := by
            have := congrFun hPplan.applyPlan_eq v
            rw [← paintingAt_length, show P.length = s + 1 + 1 by omega,
              paintingAt_succ (by omega)] at this
            exact this
          rw [applyStroke_of_notMem hv, ht' v] at hp_eq
          exact (Option.some.inj hp_eq).symm
      refine canFloodIn_iff.mpr ⟨⟨v₀, t' v₀⟩ :: S', ?_, by simp [hS'len]⟩
      rw [isFloodingSeq_iff, applyFloodSeq_cons, hflood_step]
      exact isFloodingSeq_iff.mp hS'flood
    · intro hflood0
      obtain ⟨S, hSflood, hSlen⟩ := canFloodIn_iff.mp hflood0
      match S, hSlen, hSflood with
      | m :: S', hlen, hflood =>
        have hS'len : S'.length = s := by simpa using hlen
        let t' : V → C := applyFlood G t m
        have hS'flood : IsFloodingSeq G t' S' := by
          simpa [isFloodingSeq_iff, applyFloodSeq_cons, t'] using hflood
        obtain ⟨Q, hQ, hQlen⟩ :=
          canPaintIn_iff.mp ((ih t').mpr (canFloodIn_iff.mpr ⟨S', hS'flood, hS'len⟩))
        let A : Set V := colorComponent G (totalPainting t) m.pivot
        refine canPaintIn_iff.mpr ⟨Q ++ [⟨A, t m.pivot⟩],
          isPaintingPlan_iff.mpr ⟨by simp, ?_, ?_⟩, by simp [hQlen]⟩
        · intro τ hτ
          rcases List.mem_append.mp hτ with hτQ | hτA
          · exact hQ.area_isPaintingArea hτQ
          · simp only [List.mem_singleton] at hτA
            subst hτA
            exact isPaintingArea_colorComponent G (totalPainting t) m.pivot
        · funext v
          rw [applyPlan_append, applyPlan_cons, applyPlan_nil, hQ.applyPlan_eq]
          by_cases hv : v ∈ A
          · rw [applyStroke_of_mem hv, totalPainting_apply]
            have hcol := painting_eq_of_mem_colorComponent hv
            rw [totalPainting_apply, totalPainting_apply] at hcol
            exact hcol.symm
          · rw [applyStroke_of_notMem hv, totalPainting_apply, totalPainting_apply]
            exact congrArg some (applyFlood_of_notMem hv)

/-- **Theorem 6 (`thm:painting_flooding_equivalence`)**: on a connected graph `G`, for `1 ≤ s`,
there is an `s`-stroke painting plan for template `t` if and only if there is an `(s - 1)`-move
flooding sequence for `G` initially painted with `t`.
(Connectedness and `1 ≤ s` are necessary; see
`counterexample_painting_flooding_equivalence_disconnected`.) -/
theorem thm_painting_flooding_equivalence {G : SimpleGraph V} (hconn : G.Connected)
    (t : V → C) {s : ℕ} (hs : 1 ≤ s) :
    CanPaintIn G t s ↔ CanFloodIn G t (s - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs
  simpa using canPaintIn_succ_iff_canFloodIn hconn k t

/-- Decision-version equivalence: on a connected graph `G`, `t` can be painted in at most `k + 1`
strokes iff `(G, t)` can be flooded in at most `k` moves. -/
theorem canPaintInLe_succ_iff_canFloodInLe {G : SimpleGraph V} (hconn : G.Connected)
    (t : V → C) (k : ℕ) :
    CanPaintInLe G t (k + 1) ↔ CanFloodInLe G t k := by
  rw [canPaintInLe_iff, canFloodInLe_iff]
  constructor
  · rintro ⟨P, hP, hlen⟩
    have hpos : 1 ≤ P.length := List.length_pos_iff.mpr hP.ne_nil
    obtain ⟨S, hS, hSlen⟩ :=
      canFloodIn_iff.mp ((thm_painting_flooding_equivalence hconn t hpos).mp
        (canPaintIn_iff.mpr ⟨P, hP, rfl⟩))
    exact ⟨S, hS, by omega⟩
  · rintro ⟨S, hS, hlen⟩
    obtain ⟨P, hP, hPlen⟩ :=
      canPaintIn_iff.mp ((canPaintIn_succ_iff_canFloodIn hconn S.length t).mpr
        (canFloodIn_iff.mpr ⟨S, hS, rfl⟩))
    exact ⟨P, hP, by omega⟩

/-- No graph admits a `0`-stroke painting plan. -/
theorem not_canPaintInLe_zero (G : SimpleGraph V) (t : V → C) : ¬ CanPaintInLe G t 0 := by
  intro h
  obtain ⟨P, hP, hlen⟩ := canPaintInLe_iff.mp h
  exact hP.ne_nil (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen))

/-- **Polynomial-time reduction from Free Flood-It to Miniature Painting** (`sec:equivalence`):
for any instance predicate `Pred` implying connectedness of the induced graph, `FreeFloodItLang
Pred` polynomial-time many-one reduces to `MiniaturePaintingLang Pred` via `(inst, k) ↦
(inst, k + 1)`. -/
theorem polyTimeReducible_freeFloodIt_miniaturePainting {Pred : PaintingInstance → Prop}
    (hconn : ∀ inst, Pred inst → inst.graph.induced.Connected) :
    PolyTimeReducible encPaintingDecisionInstance encPaintingDecisionInstance
      (FreeFloodItLang Pred) (MiniaturePaintingLang Pred) := by
  refine ⟨fun x ↦ ⟨x.inst, x.bound + 1⟩, ?_, fun x ↦ ?_⟩
  · exact encPaintingDecisionInstance_mk_polyTime
      computableInPolyTime_paintingDecisionInstance_inst
      (ComputableInPolyTime.binary_add' computableInPolyTime_paintingDecisionInstance_bound
        (ComputableInPolyTime.const 1))
  · simp only [mem_freeFloodItLang_iff, mem_miniaturePaintingLang_iff]
    constructor
    · rintro ⟨hP, hF⟩
      exact ⟨hP, (canPaintInLe_succ_iff_canFloodInLe (hconn x.inst hP) x.inst.template x.bound).mpr
        hF⟩
    · rintro ⟨hP, hM⟩
      exact ⟨hP, (canPaintInLe_succ_iff_canFloodInLe (hconn x.inst hP) x.inst.template x.bound).mp
        hM⟩

/-- **Formalization-note witness (Lemma 5)**: on the disconnected graph `⊥ : SimpleGraph (Fin 2)`
with constant template `fun _ ↦ (0 : Fin 1)`, a `2`-stroke painting plan exists, yet no recursive
`2`-stroke painting plan exists (since `Set.univ` is disconnected). -/
theorem counterexample_recursive_painting_disconnected :
    CanPaintIn (⊥ : SimpleGraph (Fin 2)) (fun _ : Fin 2 ↦ (0 : Fin 1)) 2 ∧
      ¬ ∃ P : List (Stroke (Fin 2) (Fin 1)),
        IsRecursivePlan (⊥ : SimpleGraph (Fin 2)) (fun _ : Fin 2 ↦ (0 : Fin 1)) P ∧
          P.length = 2 := by
  constructor
  · refine canPaintIn_iff.mpr ⟨[⟨{0}, 0⟩, ⟨{1}, 0⟩],
      isPaintingPlan_iff.mpr ⟨by simp, ?_, ?_⟩, rfl⟩
    · intro σ hσ
      rcases List.mem_cons.mp hσ with rfl | hσ
      · exact isPaintingArea_singleton _ 0
      · rw [List.mem_singleton.mp hσ]
        exact isPaintingArea_singleton _ 1
    · funext v
      fin_cases v
      · rw [applyPlan_cons, applyPlan_cons, applyPlan_nil,
          applyStroke_of_notMem (by simp), applyStroke_of_mem (by simp), totalPainting_apply]
      · rw [applyPlan_cons, applyPlan_cons, applyPlan_nil,
          applyStroke_of_mem (by simp), totalPainting_apply]
  · rintro ⟨P, hrec, hlen⟩
    obtain ⟨hPplan, _, hPuniv⟩ := isRecursivePlan_iff.mp hrec
    have harea0 : (P[0]'(by omega)).area = Set.univ := hPuniv (by omega)
    have hconn0 : ((⊥ : SimpleGraph (Fin 2)).induce Set.univ).Connected := by
      have h0 : IsPaintingArea (⊥ : SimpleGraph (Fin 2)) (P[0]'(by omega)).area :=
        hPplan.area_isPaintingArea (List.getElem_mem (by omega))
      rw [harea0] at h0
      exact h0.connected
    obtain ⟨w⟩ := hconn0.preconnected ⟨0, Set.mem_univ _⟩ ⟨1, Set.mem_univ _⟩
    cases w with
    | cons hadj _ => exact hadj

/-- **Formalization-note witness (Theorem 6)**: on the disconnected graph `⊥ : SimpleGraph (Fin 2)`
with constant template `fun _ ↦ (0 : Fin 1)`, there is a `0`-move flooding sequence, yet no
`1`-stroke painting plan exists. -/
theorem counterexample_painting_flooding_equivalence_disconnected :
    CanFloodIn (⊥ : SimpleGraph (Fin 2)) (fun _ : Fin 2 ↦ (0 : Fin 1)) 0 ∧
      ¬ CanPaintIn (⊥ : SimpleGraph (Fin 2)) (fun _ : Fin 2 ↦ (0 : Fin 1)) 1 := by
  constructor
  · refine canFloodIn_iff.mpr ⟨[], ?_, rfl⟩
    rw [isFloodingSeq_iff, applyFloodSeq_nil, isConstantPainting_iff]
    intro _ _; rfl
  · intro h
    obtain ⟨P, hP, hlen⟩ := canPaintIn_iff.mp h
    match P, hlen, isPaintingPlan_iff.mp hP with
    | [σ], _, ⟨_, hareas, hpaint⟩ =>
      have h0 : (0 : Fin 2) ∈ σ.area := by
        by_contra h
        have := congrFun hpaint 0
        rw [applyPlan_cons, applyPlan_nil, applyStroke_of_notMem h] at this
        simp at this
      have h1 : (1 : Fin 2) ∈ σ.area := by
        by_contra h
        have := congrFun hpaint 1
        rw [applyPlan_cons, applyPlan_nil, applyStroke_of_notMem h] at this
        simp at this
      have hconn : ((⊥ : SimpleGraph (Fin 2)).induce σ.area).Connected :=
        (hareas σ List.mem_cons_self).connected
      obtain ⟨w⟩ := hconn.preconnected ⟨0, h0⟩ ⟨1, h1⟩
      cases w with
      | cons hadj _ => exact hadj

end RecursiveAndFlooding

end Papers.arxiv_2602_00690
