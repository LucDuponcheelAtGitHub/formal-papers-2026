module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, "Boolean degree one functions
   on the Grassmann scheme", arXiv:2606.23465, https://arxiv.org/abs/2606.23465. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23465.Defs
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bruen–Drudge Counterexample on $J_3(4, 2)$

This module formalizes the explicit Bruen–Drudge counterexample on $J_3(4, 2)$ from Section 1
(`exposition.tex:79-88`) of `arXiv:2606.23465` (originally Bruen and Drudge 1999, Corollary 2.1),
demonstrating that $J_3(4, 2)$ is not degree-one trivial under standard Lean axioms.

## Main declarations

- `bruenDrudgeQuad` and `bruenDrudgeQuad_smul`: the elliptic quadratic form
  $Q(x, y, z, w) = x^2 + y^2 + z^2 - w^2$ on $\mathbb{F}_3^4$ and its quadratic scaling under
  $\mathbb{F}_3$.
- `bruenDrudgeQuadPoint` and `bruenDrudgeQuadPoint_spanPoint`: the well-defined point evaluation
  $Q(p)$ on $\mathrm{PG}(3, 3)$.
- `bruenDrudgeWeight` and `bruenDrudgeFun`: the point weights ($1/2$, $1/6$, $-1/6$ according to
  $Q(p) \in \{0, 1, 2\}$) and the resulting function $f : J_3(4, 2) \to \mathbb{R}$.
- `isDegreeOne_bruenDrudgeFun`: proof that `bruenDrudgeFun` has degree one.
- `isBoolean_bruenDrudgeFun`: proof that `bruenDrudgeFun` takes values in $\{0, 1\}$ by
  classifying the restriction of $Q$ to any two-dimensional subspace of $\mathbb{F}_3^4$.
- `not_isTrivial_bruenDrudgeFun` and `not_isDegreeOneTrivial_zmod3_four_two`: proof that
  `bruenDrudgeFun` is not trivial, hence
  $\neg \mathrm{IsDegreeOneTrivial}\,(\mathbb{Z}/3\mathbb{Z})\,4\,2$.

## Source correspondence

From `exposition.tex` (`arXiv:2606.23465`, Section 1, lines 79–88):
- Elliptic quadratic form $Q(p) = x^2 + y^2 + z^2 - w^2$ on $J_3(4, 2)$.
- Counterexample $f = \frac{1}{2} \sum_{Q(p)=0} x_p + \frac{1}{6} \sum_{Q(p)=1} x_p -
  \frac{1}{6} \sum_{Q(p)=2} x_p$.
- Booleanity via point weight distributions on lines $\ell \in J_3(4, 2)$ and non-triviality.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_23465

open scoped BigOperators

section QuadraticForm

/-- The elliptic quadratic form $Q(x, y, z, w) = x^2 + y^2 + z^2 - w^2$ on $\mathbb{F}_3^4$. -/
@[expose, nolint defsWithUnderscore]
def bruenDrudgeQuad (v : Fin 4 → ZMod 3) : ZMod 3 :=
  v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 - v 3 ^ 2

theorem bruenDrudgeQuad_def (v : Fin 4 → ZMod 3) :
    bruenDrudgeQuad v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 - v 3 ^ 2 := rfl

@[simp]
theorem bruenDrudgeQuad_smul (c : ZMod 3) (v : Fin 4 → ZMod 3) :
    bruenDrudgeQuad (c • v) = c ^ 2 * bruenDrudgeQuad v := by
  simp only [bruenDrudgeQuad_def, Pi.smul_apply, smul_eq_mul]
  ring

private lemma zmod3_sq_eq_one {c : ZMod 3} (hc : c ≠ 0) : c ^ 2 = 1 := by
  revert c; decide

/-- Evaluation of the quadratic form $Q(p) = x^2 + y^2 + z^2 - w^2$ on a projective point
$p \in \mathrm{PG}(3, 3)$, well-defined since $c^2 = 1$ for every $c \in \mathbb{F}_3^\times$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def bruenDrudgeQuadPoint (p : GrassmannPoint (ZMod 3) 4) : ZMod 3 :=
  bruenDrudgeQuad (exists_rep_point p).choose

theorem bruenDrudgeQuadPoint_def (p : GrassmannPoint (ZMod 3) 4) :
    bruenDrudgeQuadPoint p = bruenDrudgeQuad (exists_rep_point p).choose := rfl

@[simp, grind =]
theorem bruenDrudgeQuadPoint_spanPoint (v : Fin 4 → ZMod 3) (hv : v ≠ 0) :
    bruenDrudgeQuadPoint (spanPoint (ZMod 3) v hv) = bruenDrudgeQuad v := by
  obtain ⟨hu, hspan⟩ := (exists_rep_point (spanPoint (ZMod 3) v hv)).choose_spec
  obtain ⟨c, hc, hcv⟩ := (spanPoint_eq_iff hu hv).mp hspan
  rw [bruenDrudgeQuadPoint_def]
  let rep := (exists_rep_point (spanPoint (ZMod 3) v hv)).choose
  have hq : bruenDrudgeQuad v = bruenDrudgeQuad (c • rep) :=
    congrArg bruenDrudgeQuad hcv.symm
  rw [hq, bruenDrudgeQuad_smul, zmod3_sq_eq_one hc, one_mul]

end QuadraticForm

section BruenDrudgeDefinition

/-- Point weight in the Bruen–Drudge function: $1/2$ when $Q(p) = 0$, $1/6$ when $Q(p) = 1$,
and $-1/6$ when $Q(p) = 2$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def bruenDrudgeWeight (p : GrassmannPoint (ZMod 3) 4) : ℝ :=
  if bruenDrudgeQuadPoint p = 0 then 1 / 2
  else if bruenDrudgeQuadPoint p = 1 then 1 / 6
  else -(1 / 6)

theorem bruenDrudgeWeight_def (p : GrassmannPoint (ZMod 3) 4) :
    bruenDrudgeWeight p =
      if bruenDrudgeQuadPoint p = 0 then 1 / 2
      else if bruenDrudgeQuadPoint p = 1 then 1 / 6
      else -(1 / 6) := rfl

/-- The Bruen–Drudge counterexample function
$f = \frac{1}{2}\sum_{Q(p)=0} x_p + \frac{1}{6}\sum_{Q(p)=1} x_p - \frac{1}{6}\sum_{Q(p)=2} x_p$
on $J_3(4, 2)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def bruenDrudgeFun (U : GrassmannScheme (ZMod 3) 4 2) : ℝ :=
  ∑ p : GrassmannPoint (ZMod 3) 4, bruenDrudgeWeight p * xPoint p U

theorem bruenDrudgeFun_def (U : GrassmannScheme (ZMod 3) 4 2) :
    bruenDrudgeFun U =
      ∑ p : GrassmannPoint (ZMod 3) 4, bruenDrudgeWeight p * xPoint p U := rfl

/-- The Bruen–Drudge function on $J_3(4, 2)$ has degree one. -/
theorem isDegreeOne_bruenDrudgeFun : IsDegreeOne bruenDrudgeFun :=
  ⟨bruenDrudgeWeight, fun _ ↦ rfl⟩

end BruenDrudgeDefinition

section LineEvaluationAndBoolean

private noncomputable def quadValWeight (q : ZMod 3) : ℝ :=
  if q = 0 then 1 / 2 else if q = 1 then 1 / 6 else -(1 / 6)

private lemma bruenDrudgeWeight_spanPoint (w : Fin 4 → ZMod 3) (hw : w ≠ 0) :
    bruenDrudgeWeight (spanPoint (ZMod 3) w hw) = quadValWeight (bruenDrudgeQuad w) := by
  simp [bruenDrudgeWeight_def, quadValWeight]

private lemma linIndep_pair_zmod3 {u v : Fin 4 → ZMod 3} (hv : v ≠ 0)
    (hlin : ∀ c : ZMod 3, u + c • v ≠ 0) {α β : ZMod 3} (h : α • u + β • v = 0) :
    α = 0 ∧ β = 0 := by
  by_cases hα : α = 0
  · subst hα
    rw [zero_smul, zero_add] at h
    refine ⟨rfl, ?_⟩
    by_contra hβ
    exact hv ((smul_eq_zero.mp h).resolve_left hβ)
  · exfalso
    apply hlin (α⁻¹ * β)
    have h' := congrArg (α⁻¹ • ·) h
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hα, one_smul, smul_zero] at h'
    exact h'

private noncomputable def pairLinEquivSpan {u v : Fin 4 → ZMod 3} (hv : v ≠ 0)
    (hlin : ∀ c : ZMod 3, u + c • v ≠ 0) :
    (ZMod 3 × ZMod 3) ≃ₗ[ZMod 3] Submodule.span (ZMod 3) ({u, v} : Set (Fin 4 → ZMod 3)) where
  toFun p :=
    ⟨p.1 • u + p.2 • v,
      Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))⟩
  map_add' p q := by
    apply Subtype.ext
    ext i
    change (p.1 + q.1) * u i + (p.2 + q.2) * v i =
      (p.1 * u i + p.2 * v i) + (q.1 * u i + q.2 * v i)
    ring
  map_smul' c p := by
    apply Subtype.ext
    ext i
    change (c * p.1) * u i + (c * p.2) * v i = c * (p.1 * u i + p.2 * v i)
    ring
  invFun w :=
    let h := Submodule.mem_span_pair.mp w.2
    (h.choose, h.choose_spec.choose)
  left_inv p := by
    dsimp only
    let w : Submodule.span (ZMod 3) ({u, v} : Set (Fin 4 → ZMod 3)) :=
      ⟨p.1 • u + p.2 • v,
        Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))⟩
    have h := Submodule.mem_span_pair.mp w.2
    have heq : (h.choose - p.1) • u + (h.choose_spec.choose - p.2) • v = 0 := by
      calc (h.choose - p.1) • u + (h.choose_spec.choose - p.2) • v
          = (h.choose • u + h.choose_spec.choose • v) - (p.1 • u + p.2 • v) := by
            simp only [sub_smul]; abel
        _ = 0 := sub_eq_zero.mpr h.choose_spec.choose_spec
    obtain ⟨h1, h2⟩ := linIndep_pair_zmod3 hv hlin heq
    exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
  right_inv w := by
    apply Subtype.ext
    exact (Submodule.mem_span_pair.mp w.2).choose_spec.choose_spec

private lemma finrank_span_pair_eq_two {u v : Fin 4 → ZMod 3} (hv : v ≠ 0)
    (hlin : ∀ c : ZMod 3, u + c • v ≠ 0) :
    Module.finrank (ZMod 3) (Submodule.span (ZMod 3) ({u, v} : Set (Fin 4 → ZMod 3))) = 2 := by
  rw [← (pairLinEquivSpan hv hlin).finrank_eq, Module.finrank_prod, Module.finrank_self]

private lemma span_pair_eq_of_mem {U : GrassmannScheme (ZMod 3) 4 2} {u v : Fin 4 → ZMod 3}
    (huU : u ∈ U.1) (hvU : v ∈ U.1) (hv : v ≠ 0) (hlin : ∀ c : ZMod 3, u + c • v ≠ 0) :
    Submodule.span (ZMod 3) ({u, v} : Set (Fin 4 → ZMod 3)) = U.1 := by
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> assumption
  · rw [finrank_span_pair_eq_two hv hlin, U.2]

private lemma bruenDrudgeFun_eq_of_pair {U : GrassmannScheme (ZMod 3) 4 2}
    {u v : Fin 4 → ZMod 3} (huU : u ∈ U.1) (hvU : v ∈ U.1) (hv : v ≠ 0)
    (hlin : ∀ c : ZMod 3, u + c • v ≠ 0) :
    bruenDrudgeFun U =
      quadValWeight (bruenDrudgeQuad u) + quadValWeight (bruenDrudgeQuad v) +
        quadValWeight (bruenDrudgeQuad (u + (1 : ZMod 3) • v)) +
        quadValWeight (bruenDrudgeQuad (u + (2 : ZMod 3) • v)) := by
  classical
  have hu : u ≠ 0 := by simpa using hlin 0
  have huv1 : u + (1 : ZMod 3) • v ≠ 0 := hlin 1
  have huv2 : u + (2 : ZMod 3) • v ≠ 0 := hlin 2
  let p₀ := spanPoint (ZMod 3) u hu
  let p₁ := spanPoint (ZMod 3) v hv
  let p₂ := spanPoint (ZMod 3) (u + (1 : ZMod 3) • v) huv1
  let p₃ := spanPoint (ZMod 3) (u + (2 : ZMod 3) • v) huv2
  have hp₀U : p₀.1 ≤ U.1 := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huU)
  have hp₁U : p₁.1 ≤ U.1 := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvU)
  have hp₂U : p₂.1 ≤ U.1 :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (U.1.add_mem huU (U.1.smul_mem 1 hvU)))
  have hp₃U : p₃.1 ≤ U.1 :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (U.1.add_mem huU (U.1.smul_mem 2 hvU)))
  have hp₀₁ : p₀ ≠ p₁ := by
    intro h
    obtain ⟨c, _, hc⟩ := (spanPoint_eq_iff hu hv).mp h
    have h0 := (linIndep_pair_zmod3 hv hlin (u := u) (v := v) (α := c) (β := -1)
      (by rw [hc, neg_one_smul, add_neg_cancel])).2
    exact absurd h0 (by decide)
  have hp₀₂ : p₀ ≠ p₂ := by
    intro h
    obtain ⟨c, _, hc⟩ := (spanPoint_eq_iff hu huv1).mp h
    have h0 := (linIndep_pair_zmod3 hv hlin (u := u) (v := v) (α := c - 1) (β := -1)
      (by rw [sub_smul, one_smul, neg_one_smul, hc]; module)).2
    exact absurd h0 (by decide)
  have hp₀₃ : p₀ ≠ p₃ := by
    intro h
    obtain ⟨c, _, hc⟩ := (spanPoint_eq_iff hu huv2).mp h
    have h0 := (linIndep_pair_zmod3 hv hlin (u := u) (v := v) (α := c - 1) (β := -(2 : ZMod 3))
      (by rw [sub_smul, one_smul, neg_smul, hc]; module)).2
    exact absurd h0 (by decide)
  have hp₁₂ : p₁ ≠ p₂ := by
    intro h
    obtain ⟨c, _, hc⟩ := (spanPoint_eq_iff hv huv1).mp h
    have h0 := (linIndep_pair_zmod3 hv hlin (u := u) (v := v) (α := -1) (β := c - 1)
      (by rw [neg_one_smul, sub_smul, one_smul, hc]; module)).1
    exact absurd h0 (by decide)
  have hp₁₃ : p₁ ≠ p₃ := by
    intro h
    obtain ⟨c, _, hc⟩ := (spanPoint_eq_iff hv huv2).mp h
    have h0 := (linIndep_pair_zmod3 hv hlin (u := u) (v := v) (α := -1) (β := c - 2)
      (by rw [neg_one_smul, sub_smul, hc]; module)).1
    exact absurd h0 (by decide)
  have hp₂₃ : p₂ ≠ p₃ := by
    intro h
    obtain ⟨c, _, hc⟩ := (spanPoint_eq_iff huv1 huv2).mp h
    obtain ⟨hα, hβ⟩ := linIndep_pair_zmod3 hv hlin (u := u) (v := v) (α := c - 1) (β := c - 2)
      (by
        have hc' : c • u + c • v = u + (2 : ZMod 3) • v := by
          simpa only [smul_add, smul_smul, mul_one] using hc
        rw [sub_smul, sub_smul, one_smul]
        calc c • u - u + (c • v - (2 : ZMod 3) • v)
            = (c • u + c • v) - (u + (2 : ZMod 3) • v) := by abel
          _ = 0 := sub_eq_zero.mpr hc')
    have hc1 : c = 1 := sub_eq_zero.mp hα
    have hc2 : c = 2 := sub_eq_zero.mp hβ
    rw [hc1] at hc2
    exact absurd hc2 (by decide)
  have hz3 : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x ↦ by
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hfilter :
      Finset.univ.filter (fun p : GrassmannPoint (ZMod 3) 4 ↦ p.1 ≤ U.1) =
        {p₀, p₁, p₂, p₃} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hpU ↦ ?_, ?_⟩
    · obtain ⟨w, hw, rfl⟩ := exists_rep_point p
      have hwU : w ∈ U.1 := Set.singleton_subset_iff.mp (Submodule.span_le.mp hpU)
      rw [← span_pair_eq_of_mem huU hvU hv hlin] at hwU
      obtain ⟨α, β, hw_eq⟩ := Submodule.mem_span_pair.mp hwU
      have h4 : (4 : ZMod 3) = 1 := rfl
      rcases hz3 α with rfl | rfl | rfl <;> rcases hz3 β with rfl | rfl | rfl
      · exfalso; apply hw; rw [← hw_eq]; module
      · right; left; exact (spanPoint_eq_iff hw hv).mpr ⟨1, by decide, by rw [← hw_eq]; module⟩
      · right; left
        refine (spanPoint_eq_iff hw hv).mpr ⟨2, by decide, ?_⟩
        ext i; simp only [← hw_eq, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        calc (2 : ZMod 3) * (0 * u i + 2 * v i) = 4 * v i := by ring
          _ = v i := by rw [h4, one_mul]
      · left; exact (spanPoint_eq_iff hw hu).mpr ⟨1, by decide, by rw [← hw_eq]; module⟩
      · right; right; left
        exact (spanPoint_eq_iff hw huv1).mpr ⟨1, by decide, by rw [← hw_eq]; module⟩
      · right; right; right
        exact (spanPoint_eq_iff hw huv2).mpr ⟨1, by decide, by rw [← hw_eq]; module⟩
      · left
        refine (spanPoint_eq_iff hw hu).mpr ⟨2, by decide, ?_⟩
        ext i; simp only [← hw_eq, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        calc (2 : ZMod 3) * (2 * u i + 0 * v i) = 4 * u i := by ring
          _ = u i := by rw [h4, one_mul]
      · right; right; right
        refine (spanPoint_eq_iff hw huv2).mpr ⟨2, by decide, ?_⟩
        ext i; simp only [← hw_eq, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        calc (2 : ZMod 3) * (2 * u i + 1 * v i) = 4 * u i + 2 * v i := by ring
          _ = u i + 2 * v i := by rw [h4, one_mul]
      · right; right; left
        refine (spanPoint_eq_iff hw huv1).mpr ⟨2, by decide, ?_⟩
        ext i; simp only [← hw_eq, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        calc (2 : ZMod 3) * (2 * u i + 2 * v i) = 4 * u i + 4 * v i := by ring
          _ = u i + 1 * v i := by rw [h4, one_mul, one_mul]
    · rintro (rfl | rfl | rfl | rfl) <;> assumption
  have hsum :
      bruenDrudgeFun U =
        ∑ p ∈ Finset.univ.filter (fun p : GrassmannPoint (ZMod 3) 4 ↦ p.1 ≤ U.1),
          bruenDrudgeWeight p := by
    rw [bruenDrudgeFun_def]
    simp_rw [xPoint_def, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
  rw [hsum, hfilter]
  have hp₀_notin : p₀ ∉ ({p₁, p₂, p₃} : Finset _) := by simp [hp₀₁, hp₀₂, hp₀₃]
  have hp₁_notin : p₁ ∉ ({p₂, p₃} : Finset _) := by simp [hp₁₂, hp₁₃]
  have hp₂_notin : p₂ ∉ ({p₃} : Finset _) := by simp [hp₂₃]
  rw [Finset.sum_insert hp₀_notin, Finset.sum_insert hp₁_notin, Finset.sum_insert hp₂_notin,
    Finset.sum_singleton]
  simp only [p₀, p₁, p₂, p₃, bruenDrudgeWeight_spanPoint]
  ring

private lemma quad_line_expansion (u v : Fin 4 → ZMod 3) :
    let A := bruenDrudgeQuad u
    let B := 2 * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2 - u 3 * v 3)
    let C := bruenDrudgeQuad v
    bruenDrudgeQuad (u + (1 : ZMod 3) • v) = A + B + C ∧
      bruenDrudgeQuad (u + (2 : ZMod 3) • v) = A + 2 * B + C := by
  dsimp only
  refine ⟨?_, ?_⟩
  · simp only [bruenDrudgeQuad_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · have hring :
        bruenDrudgeQuad (u + (2 : ZMod 3) • v) =
          bruenDrudgeQuad u +
            2 * (2 * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2 - u 3 * v 3)) +
            4 * bruenDrudgeQuad v := by
      simp only [bruenDrudgeQuad_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h4 : (4 : ZMod 3) = 1 := rfl
    rw [hring, h4, one_mul]

private def z3w6 (x : ZMod 3) : ℤ :=
  if x = 0 then 3 else if x = 1 then 1 else -1

private lemma quadValWeight_eq_cast (x : ZMod 3) :
    quadValWeight x = (z3w6 x : ℝ) / 6 := by
  have hz3 : ∀ y : ZMod 3, y = 0 ∨ y = 1 ∨ y = 2 := fun y ↦ by
    fin_cases y
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  rcases hz3 x with rfl | rfl | rfl
  · simp [quadValWeight, z3w6]; norm_num
  · have h10 : (1 : ZMod 3) ≠ 0 := by decide
    simp [quadValWeight, z3w6, h10]
  · have h20 : (2 : ZMod 3) ≠ 0 := by decide
    have h21 : (2 : ZMod 3) ≠ 1 := by decide
    simp [quadValWeight, z3w6, h20, h21]; norm_num

private lemma zmod3_sum_sq3_eq_zero {a b c : ZMod 3} (h : a ^ 2 + b ^ 2 + c ^ 2 = 0) :
    (a = 0 ∧ b = 0 ∧ c = 0) ∨ (a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0) := by
  revert a b c h; decide

private lemma zmod3_sum_sq3_eq_one {a b c d : ZMod 3} (h : a ^ 2 + b ^ 2 + c ^ 2 - d ^ 2 = 0)
    (hd : d ≠ 0) :
    (a ≠ 0 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b ≠ 0 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c ≠ 0) := by
  revert a b c d h hd; decide

private lemma zmod3_dot3_ne_zero_of_one_nonzero {a b c x y z : ZMod 3}
    (h1 : (a ≠ 0 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b ≠ 0 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c ≠ 0))
    (h2 : x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0) :
    2 * (a * x + b * y + c * z) ≠ 0 := by
  revert a b c x y z h1 h2; decide

private lemma zmod3_dot3_eq_zero_collinear {a b c x y z : ZMod 3}
    (h1 : a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0) (h2 : x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0)
    (hdot : 2 * (a * x + b * y + c * z) = 0) :
    ∃ k : ZMod 3, x = k * a ∧ y = k * b ∧ z = k * c := by
  revert a b c x y z h1 h2 hdot; decide

private lemma not_quad_all_zero {u v : Fin 4 → ZMod 3} (hv : v ≠ 0)
    (hlin : ∀ c : ZMod 3, u + c • v ≠ 0) :
    ¬ (bruenDrudgeQuad u = 0 ∧
      2 * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2 - u 3 * v 3) = 0 ∧
      bruenDrudgeQuad v = 0) := by
  rintro ⟨hA, hB, hC⟩
  have hu : u ≠ 0 := by simpa using hlin 0
  have h_one_zero : ∀ u' v' : Fin 4 → ZMod 3, v' ≠ 0 →
      bruenDrudgeQuad u' = 0 → u' 3 ≠ 0 →
      bruenDrudgeQuad v' = 0 → v' 3 = 0 →
      2 * (u' 0 * v' 0 + u' 1 * v' 1 + u' 2 * v' 2 - u' 3 * v' 3) ≠ 0 := by
    intro u' v' hv' hQu' hu'3 hQv' hv'3
    have hQv3 : (v' 0) ^ 2 + (v' 1) ^ 2 + (v' 2) ^ 2 = 0 := by
      simpa [bruenDrudgeQuad_def, hv'3] using hQv'
    have hv'nz : v' 0 ≠ 0 ∧ v' 1 ≠ 0 ∧ v' 2 ≠ 0 := by
      rcases zmod3_sum_sq3_eq_zero hQv3 with ⟨h0, h1, h2⟩ | hnz
      · exfalso; apply hv'; ext i; fin_cases i <;> simp [h0, h1, h2, hv'3]
      · exact hnz
    have hu'one := zmod3_sum_sq3_eq_one hQu' hu'3
    simpa [hv'3] using zmod3_dot3_ne_zero_of_one_nonzero hu'one hv'nz
  by_cases hu3 : u 3 = 0
  · by_cases hv3 : v 3 = 0
    · have hQu3 : (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 = 0 := by
        simpa [bruenDrudgeQuad_def, hu3] using hA
      have hQv3 : (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 = 0 := by
        simpa [bruenDrudgeQuad_def, hv3] using hC
      have hunz : u 0 ≠ 0 ∧ u 1 ≠ 0 ∧ u 2 ≠ 0 := by
        rcases zmod3_sum_sq3_eq_zero hQu3 with ⟨h0, h1, h2⟩ | hnz
        · exfalso; apply hu; ext i; fin_cases i <;> simp [h0, h1, h2, hu3]
        · exact hnz
      have hvnz : v 0 ≠ 0 ∧ v 1 ≠ 0 ∧ v 2 ≠ 0 := by
        rcases zmod3_sum_sq3_eq_zero hQv3 with ⟨h0, h1, h2⟩ | hnz
        · exfalso; apply hv; ext i; fin_cases i <;> simp [h0, h1, h2, hv3]
        · exact hnz
      have hdot3 : 2 * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) = 0 := by
        simpa [hu3, hv3] using hB
      obtain ⟨k, hk0, hk1, hk2⟩ := zmod3_dot3_eq_zero_collinear hunz hvnz hdot3
      apply hlin (-k⁻¹)
      have hk_ne : k ≠ 0 := by rintro rfl; exact hvnz.1 (by simpa using hk0)
      ext i
      fin_cases i
      · change u 0 + (-k⁻¹) * v 0 = 0
        rw [hk0, neg_mul, ← mul_assoc, inv_mul_cancel₀ hk_ne, one_mul, add_neg_cancel]
      · change u 1 + (-k⁻¹) * v 1 = 0
        rw [hk1, neg_mul, ← mul_assoc, inv_mul_cancel₀ hk_ne, one_mul, add_neg_cancel]
      · change u 2 + (-k⁻¹) * v 2 = 0
        rw [hk2, neg_mul, ← mul_assoc, inv_mul_cancel₀ hk_ne, one_mul, add_neg_cancel]
      · change u 3 + (-k⁻¹) * v 3 = 0
        rw [hu3, hv3, mul_zero, add_zero]
    · have hBsym : 2 * (v 0 * u 0 + v 1 * u 1 + v 2 * u 2 - v 3 * u 3) = 0 := by
        linear_combination hB
      exact h_one_zero v u hu hC hv3 hA hu3 hBsym
  · by_cases hv3 : v 3 = 0
    · exact h_one_zero u v hv hA hu3 hC hv3 hB
    · let c := -(v 3) * (u 3)⁻¹
      let w := v + c • u
      have hw : w ≠ 0 := by
        intro h
        apply hlin c⁻¹
        have h' := congrArg (c⁻¹ • ·) h
        have hc_ne : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hv3) (inv_ne_zero hu3)
        simp only [w, smul_add, smul_smul, inv_mul_cancel₀ hc_ne, one_smul, smul_zero] at h'
        rwa [add_comm] at h'
      have hw3 : w 3 = 0 := by
        change v 3 + (-(v 3) * (u 3)⁻¹) * u 3 = 0
        rw [neg_mul, neg_mul, mul_assoc, inv_mul_cancel₀ hu3, mul_one, add_neg_cancel]
      have hwQ : bruenDrudgeQuad w = 0 := by
        simp only [w, bruenDrudgeQuad_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hA hB hC ⊢
        linear_combination hC + c * hB + c ^ 2 * hA
      have hwB : 2 * (u 0 * w 0 + u 1 * w 1 + u 2 * w 2 - u 3 * w 3) = 0 := by
        simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        simp only [bruenDrudgeQuad_def] at hA
        linear_combination hB + 2 * c * hA
      exact h_one_zero u w hw hA hu3 hwQ hw3 hwB

private lemma z3w6_line_boolean (A B C : ZMod 3) (hne : ¬ (A = 0 ∧ B = 0 ∧ C = 0)) :
    z3w6 A + z3w6 C + z3w6 (A + B + C) + z3w6 (A + 2 * B + C) = 0 ∨
    z3w6 A + z3w6 C + z3w6 (A + B + C) + z3w6 (A + 2 * B + C) = 6 := by
  have hz3 : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x ↦ by
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  rcases hz3 A with rfl | rfl | rfl <;>
    rcases hz3 B with rfl | rfl | rfl <;>
    rcases hz3 C with rfl | rfl | rfl
  · exact absurd ⟨rfl, rfl, rfl⟩ hne
  all_goals decide

private lemma quadValWeight_line_boolean (A B C : ZMod 3) (hne : ¬ (A = 0 ∧ B = 0 ∧ C = 0)) :
    quadValWeight A + quadValWeight C +
      quadValWeight (A + B + C) + quadValWeight (A + 2 * B + C) = 0 ∨
    quadValWeight A + quadValWeight C +
      quadValWeight (A + B + C) + quadValWeight (A + 2 * B + C) = 1 := by
  simp only [quadValWeight_eq_cast]
  rcases z3w6_line_boolean A B C hne with h | h
  · left
    have hR : ((z3w6 A + z3w6 C + z3w6 (A + B + C) + z3w6 (A + 2 * B + C) : ℤ) : ℝ) = 0 := by
      exact_mod_cast h
    push_cast at hR
    linarith
  · right
    have hR : ((z3w6 A + z3w6 C + z3w6 (A + B + C) + z3w6 (A + 2 * B + C) : ℤ) : ℝ) = 6 := by
      exact_mod_cast h
    push_cast at hR
    linarith

/-- The Bruen–Drudge function takes values in $\{0, 1\}$ on every plane in $J_3(4, 2)$. -/
theorem isBoolean_bruenDrudgeFun : IsBoolean bruenDrudgeFun := by
  intro U
  let b := Module.finBasisOfFinrankEq (ZMod 3) U.1 U.2
  let u : Fin 4 → ZMod 3 := (b 0 : Fin 4 → ZMod 3)
  let v : Fin 4 → ZMod 3 := (b 1 : Fin 4 → ZMod 3)
  have hv : v ≠ 0 := by
    intro h
    have hb1 : b 1 = 0 := Subtype.ext h
    exact b.ne_zero 1 hb1
  have hlin : ∀ c : ZMod 3, u + c • v ≠ 0 := by
    intro c h
    have hU : b 0 + c • b 1 = 0 := Subtype.ext h
    have h0 := congrArg (fun x : U.1 ↦ b.repr x 0) hU
    simp at h0
  rw [bruenDrudgeFun_eq_of_pair (b 0).2 (b 1).2 hv hlin]
  obtain ⟨h1, h2⟩ := quad_line_expansion u v
  rw [h1, h2]
  exact quadValWeight_line_boolean _ _ _ (not_quad_all_zero hv hlin)

end LineEvaluationAndBoolean

section NonTriviality

private def mkPlane (u v : Fin 4 → ZMod 3) (hv : v ≠ 0)
    (hlin : ∀ c : ZMod 3, u + c • v ≠ 0) : GrassmannScheme (ZMod 3) 4 2 :=
  ⟨Submodule.span (ZMod 3) ({u, v} : Set (Fin 4 → ZMod 3)), finrank_span_pair_eq_two hv hlin⟩

private lemma bruenDrudgeFun_mkPlane (u v : Fin 4 → ZMod 3) (hv : v ≠ 0)
    (hlin : ∀ c : ZMod 3, u + c • v ≠ 0) :
    bruenDrudgeFun (mkPlane u v hv hlin) =
      quadValWeight (bruenDrudgeQuad u) + quadValWeight (bruenDrudgeQuad v) +
        quadValWeight (bruenDrudgeQuad (u + (1 : ZMod 3) • v)) +
        quadValWeight (bruenDrudgeQuad (u + (2 : ZMod 3) • v)) :=
  bruenDrudgeFun_eq_of_pair
    (Submodule.subset_span (by simp))
    (Submodule.subset_span (by simp))
    hv hlin

private lemma mkPlane_inf_eq_bot {u₁ v₁ u₂ v₂ : Fin 4 → ZMod 3}
    {hv₁ : v₁ ≠ 0} {hlin₁ : ∀ c : ZMod 3, u₁ + c • v₁ ≠ 0}
    {hv₂ : v₂ ≠ 0} {hlin₂ : ∀ c : ZMod 3, u₂ + c • v₂ ≠ 0}
    (h : ∀ a b c d : ZMod 3, a • u₁ + b • v₁ = c • u₂ + d • v₂ → a = 0 ∧ b = 0) :
    (mkPlane u₁ v₁ hv₁ hlin₁).1 ⊓ (mkPlane u₂ v₂ hv₂ hlin₂).1 = ⊥ := by
  rw [eq_bot_iff]
  intro w hw
  rcases Submodule.mem_inf.mp hw with ⟨hw₁, hw₂⟩
  rcases Submodule.mem_span_pair.mp hw₁ with ⟨a, b, hab⟩
  rcases Submodule.mem_span_pair.mp hw₂ with ⟨c, d, hcd⟩
  obtain ⟨rfl, rfl⟩ := h a b c d (hab.trans hcd.symm)
  simp [← hab]

private lemma not_point_le_both {A B : GrassmannScheme (ZMod 3) 4 2} (hAB : A.1 ⊓ B.1 = ⊥)
    (p : GrassmannPoint (ZMod 3) 4) :
    ¬ (p.1 ≤ A.1 ∧ p.1 ≤ B.1) := by
  rintro ⟨hpA, hpB⟩
  have hbot : p.1 = ⊥ := le_bot_iff.mp ((le_inf hpA hpB).trans_eq hAB)
  have hdim := p.2
  rw [hbot, finrank_bot] at hdim
  exact one_ne_zero hdim.symm

private lemma not_both_le_orthSubmodule {A B : GrassmannScheme (ZMod 3) 4 2}
    (hAB : A.1 ⊓ B.1 = ⊥) (r : GrassmannPoint (ZMod 3) 4) :
    ¬ (A.1 ≤ orthSubmodule r.1 ∧ B.1 ≤ orthSubmodule r.1) := by
  rintro ⟨hA, hB⟩
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq A.1 B.1
  rw [A.2, B.2, hAB, finrank_bot, add_zero] at hgrass
  have hle : Module.finrank (ZMod 3) ↥(A.1 ⊔ B.1) ≤
      Module.finrank (ZMod 3) (orthSubmodule r.1) :=
    Submodule.finrank_mono (sup_le hA hB)
  rw [hgrass, finrank_orthSubmodule, r.2] at hle
  omega

private lemma not_three_disjoint_point_or_orth {S₁ S₂ S₃ : GrassmannScheme (ZMod 3) 4 2}
    (h₁₂ : S₁.1 ⊓ S₂.1 = ⊥) (h₁₃ : S₁.1 ⊓ S₃.1 = ⊥) (h₂₃ : S₂.1 ⊓ S₃.1 = ⊥)
    (p r : GrassmannPoint (ZMod 3) 4)
    (h₁ : p.1 ≤ S₁.1 ∨ S₁.1 ≤ orthSubmodule r.1)
    (h₂ : p.1 ≤ S₂.1 ∨ S₂.1 ≤ orthSubmodule r.1)
    (h₃ : p.1 ≤ S₃.1 ∨ S₃.1 ≤ orthSubmodule r.1) : False := by
  rcases h₁ with hp₁ | hr₁
  · rcases h₂ with hp₂ | hr₂
    · exact not_point_le_both h₁₂ p ⟨hp₁, hp₂⟩
    · rcases h₃ with hp₃ | hr₃
      · exact not_point_le_both h₁₃ p ⟨hp₁, hp₃⟩
      · exact not_both_le_orthSubmodule h₂₃ r ⟨hr₂, hr₃⟩
  · rcases h₂ with hp₂ | hr₂
    · rcases h₃ with hp₃ | hr₃
      · exact not_point_le_both h₂₃ p ⟨hp₂, hp₃⟩
      · exact not_both_le_orthSubmodule h₁₃ r ⟨hr₁, hr₃⟩
    · exact not_both_le_orthSubmodule h₁₂ r ⟨hr₁, hr₂⟩

/-- The Bruen–Drudge function on $J_3(4, 2)$ is not trivial. -/
theorem not_isTrivial_bruenDrudgeFun : ¬ IsTrivial bruenDrudgeFun := by
  intro htriv
  let U₁ := mkPlane ![1, 0, 0, 0] ![0, 0, 0, 1] (by decide) (by decide)
  let U₂ := mkPlane ![0, 1, 0, 0] ![0, 0, 1, 1] (by decide) (by decide)
  let U₃ := mkPlane ![0, 0, 1, 0] ![1, 1, 0, 0] (by decide) (by decide)
  let W₁ := mkPlane ![1, 0, 0, 0] ![0, 1, 0, 0] (by decide) (by decide)
  let W₂ := mkPlane ![0, 0, 1, 0] ![1, 1, 0, 1] (by decide) (by decide)
  let W₃ := mkPlane ![1, 0, 1, 1] ![1, 0, 1, 2] (by decide) (by decide)
  have hsum6 : ∀ a b c d : ℤ, a + b + c + d = 6 →
      (a : ℝ) / 6 + (b : ℝ) / 6 + (c : ℝ) / 6 + (d : ℝ) / 6 = 1 := fun a b c d h ↦ by
    have hR : ((a + b + c + d : ℤ) : ℝ) = 6 := by exact_mod_cast h
    push_cast at hR
    linarith
  have hsum0 : ∀ a b c d : ℤ, a + b + c + d = 0 →
      (a : ℝ) / 6 + (b : ℝ) / 6 + (c : ℝ) / 6 + (d : ℝ) / 6 = 0 := fun a b c d h ↦ by
    have hR : ((a + b + c + d : ℤ) : ℝ) = 0 := by exact_mod_cast h
    push_cast at hR
    linarith
  have hU₁ : bruenDrudgeFun U₁ = 1 := by
    rw [bruenDrudgeFun_mkPlane]; simp only [quadValWeight_eq_cast]; exact hsum6 _ _ _ _ (by decide)
  have hU₂ : bruenDrudgeFun U₂ = 1 := by
    rw [bruenDrudgeFun_mkPlane]; simp only [quadValWeight_eq_cast]; exact hsum6 _ _ _ _ (by decide)
  have hU₃ : bruenDrudgeFun U₃ = 1 := by
    rw [bruenDrudgeFun_mkPlane]; simp only [quadValWeight_eq_cast]; exact hsum6 _ _ _ _ (by decide)
  have hW₁ : bruenDrudgeFun W₁ = 0 := by
    rw [bruenDrudgeFun_mkPlane]; simp only [quadValWeight_eq_cast]; exact hsum0 _ _ _ _ (by decide)
  have hW₂ : bruenDrudgeFun W₂ = 0 := by
    rw [bruenDrudgeFun_mkPlane]; simp only [quadValWeight_eq_cast]; exact hsum0 _ _ _ _ (by decide)
  have hW₃ : bruenDrudgeFun W₃ = 0 := by
    rw [bruenDrudgeFun_mkPlane]; simp only [quadValWeight_eq_cast]; exact hsum0 _ _ _ _ (by decide)
  have hU₁₂ : U₁.1 ⊓ U₂.1 = ⊥ := mkPlane_inf_eq_bot (by decide)
  have hU₁₃ : U₁.1 ⊓ U₃.1 = ⊥ := mkPlane_inf_eq_bot (by decide)
  have hU₂₃ : U₂.1 ⊓ U₃.1 = ⊥ := mkPlane_inf_eq_bot (by decide)
  have hW₁₂ : W₁.1 ⊓ W₂.1 = ⊥ := mkPlane_inf_eq_bot (by decide)
  have hW₁₃ : W₁.1 ⊓ W₃.1 = ⊥ := mkPlane_inf_eq_bot (by decide)
  have hW₂₃ : W₂.1 ⊓ W₃.1 = ⊥ := mkPlane_inf_eq_bot (by decide)
  rcases htriv with h | h | ⟨p, h⟩ | ⟨p, h⟩ | ⟨r, h⟩ | ⟨r, h⟩ |
    ⟨p, r, _, h⟩ | ⟨p, r, _, h⟩
  · have := congrFun h U₁; simp [hU₁] at this
  · have := congrFun h W₁; simp [hW₁] at this
  · have h1 := congrFun h U₁; have h2 := congrFun h U₂
    rw [hU₁] at h1; rw [hU₂] at h2
    exact not_point_le_both hU₁₂ p
      ⟨xPoint_eq_one_iff.mp h1.symm, xPoint_eq_one_iff.mp h2.symm⟩
  · have h1 := congrFun h W₁; have h2 := congrFun h W₂
    rw [hW₁] at h1; rw [hW₂] at h2
    exact not_point_le_both hW₁₂ p
      ⟨xPoint_eq_one_iff.mp (by linarith), xPoint_eq_one_iff.mp (by linarith)⟩
  · have h1 := congrFun h U₁; have h2 := congrFun h U₂
    rw [hU₁] at h1; rw [hU₂] at h2
    exact not_both_le_orthSubmodule hU₁₂ r
      ⟨yPoint_eq_one_iff.mp h1.symm, yPoint_eq_one_iff.mp h2.symm⟩
  · have h1 := congrFun h W₁; have h2 := congrFun h W₂
    rw [hW₁] at h1; rw [hW₂] at h2
    exact not_both_le_orthSubmodule hW₁₂ r
      ⟨yPoint_eq_one_iff.mp (by linarith), yPoint_eq_one_iff.mp (by linarith)⟩
  · have hpor : ∀ U, bruenDrudgeFun U = 1 → p.1 ≤ U.1 ∨ U.1 ≤ orthSubmodule r.1 := by
      intro U hU
      have hU' := congrFun h U
      rw [hU] at hU'
      rcases xPoint_eq_zero_or_one p U with hx | hx <;>
        rcases yPoint_eq_zero_or_one r U with hy | hy
      · linarith
      · exact Or.inr (yPoint_eq_one_iff.mp hy)
      · exact Or.inl (xPoint_eq_one_iff.mp hx)
      · linarith
    exact not_three_disjoint_point_or_orth hU₁₂ hU₁₃ hU₂₃ p r
      (hpor U₁ hU₁) (hpor U₂ hU₂) (hpor U₃ hU₃)
  · have hpor : ∀ W, bruenDrudgeFun W = 0 → p.1 ≤ W.1 ∨ W.1 ≤ orthSubmodule r.1 := by
      intro W hW
      have hW' := congrFun h W
      rw [hW] at hW'
      rcases xPoint_eq_zero_or_one p W with hx | hx <;>
        rcases yPoint_eq_zero_or_one r W with hy | hy
      · linarith
      · exact Or.inr (yPoint_eq_one_iff.mp hy)
      · exact Or.inl (xPoint_eq_one_iff.mp hx)
      · linarith
    exact not_three_disjoint_point_or_orth hW₁₂ hW₁₃ hW₂₃ p r
      (hpor W₁ hW₁) (hpor W₂ hW₂) (hpor W₃ hW₃)

/-- $J_3(4, 2)$ is not degree-one trivial (`arXiv:2606.23465`, Section 1; Bruen–Drudge 1999). -/
theorem not_isDegreeOneTrivial_zmod3_four_two : ¬ IsDegreeOneTrivial (ZMod 3) 4 2 :=
  fun hdot ↦ not_isTrivial_bruenDrudgeFun
    (hdot bruenDrudgeFun isBoolean_bruenDrudgeFun isDegreeOne_bruenDrudgeFun)

end NonTriviality

end Papers.arxiv_2606_23465
