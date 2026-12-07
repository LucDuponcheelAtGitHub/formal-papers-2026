module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Judyta Bąk, Joanna Garbulińska-Węgrzyn,
   and Michał Popławski, "Topological size of the set of universal and ultrahomogeneous
   retractions on the Urysohn space", arXiv:2604.05813 (v1),
   https://arxiv.org/abs/2604.05813v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import Papers.arxiv_2604_05813.Equivalences
public import Papers.arxiv_2604_05813.FiniteAmalgamations
public import Papers.arxiv_2604_05813.ApproxAmalgamation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Approximate Rational Extension Characterization and TFAE

Formalization of Theorem 3.8 (lines 1125–1337) and Section 1 Theorem 1.3
(lines 481–488) of Bąk, Garbulińska-Węgrzyn, and Popławski (`arXiv:2604.05813v1`), establishing the
equivalence between $(\mathrm{UR})$ (`HasOnePointRetractionExt`), $(\mathrm{UR}^\star)$
(`HasApproxRatRetractionExt`), and universality and ultrahomogeneity
(`IsUniversalRetraction ∧ IsUltrahomogeneousRetraction`) for $1$-Lipschitz retractions on
`Metric.CompleteUrysohn`, plus a discrete $(1 / (n + 1))$-indexed form, under standard Lean axioms.

## Main declarations

- `hasApproxRatRetractionExt_of_hasOnePointRetractionExt` (bundled/unbundled): $(\mathrm{UR})
  \Rightarrow (\mathrm{UR}^\star)$.
- `hasOnePointRetractionExt_of_hasApproxRatRetractionExt` (bundled/unbundled): $(\mathrm{UR}^\star)
  \Rightarrow (\mathrm{UR})$.
- `hasOnePointRetractionExt_iff_hasApproxRatRetractionExt` (Theorem 3.8, bundled/unbundled):
  `HasOnePointRetractionExt U ↔ HasApproxRatRetractionExt U`.
- `retraction_ext_universal_ultrahomogeneous_approx_tfae` (Theorem 1.3, bundled/unbundled):
  three-way `List.TFAE` equivalence.
- `hasApproxRatRetractionExt_iff_nat`: discrete $(1 / (n + 1))$-indexed formulation of
  `HasApproxRatRetractionExt`.
-/

public section

namespace Papers.arxiv_2604_05813

open Set Filter Topology Metric
open CompleteUrysohn (coeRat dist_coeRat)

/-! ### Private MetricFun Packaging and Approximation Step Helpers -/

private structure WithMF {α : Type*} (M : MetricFun α) where val : α
private lemma WithMF.ext {α : Type*} {M : MetricFun α} {x y : WithMF M} (h : x.val = y.val) :
    x = y := by cases x; cases y; cases h; rfl
private instance instFiniteWithMF {α : Type*} [Finite α] (M : MetricFun α) : Finite (WithMF M) :=
  Finite.of_injective WithMF.val fun _ _ h ↦ WithMF.ext h
private noncomputable instance instMetricSpaceWithMF {α : Type*} (M : MetricFun α) :
    MetricSpace (WithMF M) where
  dist x y := M.d x.val y.val; dist_self x := M.dist_self x.val
  dist_comm x y := M.dist_comm x.val y.val
  dist_triangle x y z := M.dist_triangle x.val y.val z.val
  eq_of_dist_eq_zero h := WithMF.ext (M.eq_of_dist_eq_zero h)

private noncomputable def inrEquiv {α : Type*} [Nonempty α] :
    α ≃ Set.range (Sum.inr : α → Unit ⊕ α) where
  toFun a := ⟨Sum.inr a, ⟨a, rfl⟩⟩
  invFun u := match u.1 with | Sum.inr a => a | Sum.inl _ => Classical.arbitrary α
  left_inv _ := rfl; right_inv := fun ⟨_, ⟨_, rfl⟩⟩ ↦ rfl

private def pullbackMF {α β : Type*} [MetricSpace α] (e : α ≃ β) : MetricFun β where
  d u v := dist (e.symm u) (e.symm v); dist_self _ := dist_self _
  eq_of_dist_eq_zero h := e.symm.injective (dist_eq_zero.mp h)
  dist_comm _ _ := dist_comm _ _; dist_triangle _ _ _ := dist_triangle _ _ _

private def pullbackMF' {α β : Type*} (M : MetricFun α) (e : α ≃ β) : MetricFun β where
  d u v := M.d (e.symm u) (e.symm v); dist_self _ := M.dist_self _
  eq_of_dist_eq_zero h := e.symm.injective (M.eq_of_dist_eq_zero h)
  dist_comm _ _ := M.dist_comm _ _; dist_triangle _ _ _ := M.dist_triangle _ _ _

private def inducedMF {α β : Type*} [MetricSpace β] (f : α → β) (hf : Function.Injective f) :
    MetricFun α where
  d u v := dist (f u) (f v); dist_self _ := dist_self _
  eq_of_dist_eq_zero h := hf (dist_eq_zero.mp h)
  dist_comm _ _ := dist_comm _ _; dist_triangle _ _ _ := dist_triangle _ _ _

private lemma isTriple_pullbackMF {α β : Type*} [MetricSpace α] (e : α ≃ β)
    {r : α → α} {p : α → ℝ} (hrp : IsRetractionTriple r p) :
    (pullbackMF e).IsTriple (fun u ↦ e (r (e.symm u))) (fun u ↦ p (e.symm u)) :=
  ⟨fun u v ↦ by simpa [pullbackMF] using hrp.r_lipschitz.dist_le_mul (e.symm u) (e.symm v),
   fun u ↦ by simp [hrp.r_idem],
   fun u v ↦ by simpa [pullbackMF, Real.dist_eq] using hrp.p_lipschitz.dist_le_mul _ _,
   fun u ↦ hrp.p_nonneg _, fun u ↦ (hrp.p_eq_zero_iff (e.symm u)).trans
     ⟨fun h ↦ by rw [h, Equiv.apply_symm_apply], fun h ↦ by simpa using congrArg e.symm h⟩,
   fun u ↦ by simpa [pullbackMF] using hrp.dist_r_le_two_mul_p (e.symm u)⟩

private lemma isTriple_congr {α : Type*} {M₁ M₂ : MetricFun α} (hd : ∀ x y, M₁.d x y = M₂.d x y)
    {r : α → α} {p : α → ℝ} (h : M₁.IsTriple r p) : M₂.IsTriple r p :=
  ⟨fun x y ↦ by rw [← hd, ← hd]; exact h.r_lip x y, h.r_idem,
   fun x y ↦ by rw [← hd]; exact h.p_lip x y, h.p_nonneg, h.p_zero_iff,
   fun x ↦ by rw [← hd]; exact h.dist_r_le_two_mul_p x⟩

private lemma isRetractionTriple_isoEquiv {α β : Type*} [MetricSpace α] [MetricSpace β]
    (E : α ≃ᵢ β) {r : β → β} {p : β → ℝ} (hrp : IsRetractionTriple r p) :
    IsRetractionTriple (fun x ↦ E.symm (r (E x))) (fun x ↦ p (E x)) :=
  ⟨LipschitzWith.of_dist_le_mul fun x y ↦ by
     rw [E.symm.isometry.dist_eq]
     simpa [E.isometry.dist_eq] using hrp.r_lipschitz.dist_le_mul (E x) (E y),
   fun x ↦ by simp [hrp.r_idem], LipschitzWith.of_dist_le_mul fun x y ↦ by
     simpa [E.isometry.dist_eq] using hrp.p_lipschitz.dist_le_mul (E x) (E y),
   fun x ↦ hrp.p_nonneg (E x), by
     ext x; change (∃ y, E.symm (r (E y)) = x) ↔ p (E x) = 0; rw [hrp.p_eq_zero_iff]
     exact ⟨fun ⟨y, hy⟩ ↦ by
       have h := congrArg E hy; rw [E.apply_symm_apply] at h; rw [← h, hrp.r_idem],
       fun hx ↦ ⟨x, by simp [hx]⟩⟩,
   fun x ↦ by
     have h := hrp.dist_r_le_two_mul_p (E x)
     rwa [← E.symm.isometry.dist_eq, E.symm_apply_apply] at h⟩

private def liftTriple {Z : Type*} (M : MetricFun Z) (r : Z → Z) (p : Z → ℝ) : MetricFun Z where
  d x y := max (M.d x y) (max (M.d (r x) (r y)) |p x - p y|)
  dist_self x := by simp [M.dist_self]
  eq_of_dist_eq_zero h0 :=
    M.eq_of_dist_eq_zero (le_antisymm ((le_max_left _ _).trans h0.le) (M.dist_nonneg _ _))
  dist_comm _ _ := by simp only [M.dist_comm, abs_sub_comm]
  dist_triangle x y z := max_le
    (le_trans (M.dist_triangle x y z) (add_le_add (le_max_left _ _) (le_max_left _ _)))
    (max_le (le_trans (M.dist_triangle (r x) (r y) (r z)) (add_le_add
        ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_left _ _).trans (le_max_right _ _))))
      (le_trans (by have h := abs_add_le (p x - p y) (p y - p z); rwa [sub_add_sub_cancel] at h)
        (add_le_add ((le_max_right _ _).trans (le_max_right _ _))
          ((le_max_right _ _).trans (le_max_right _ _)))))

private lemma isTriple_liftTriple {Z : Type*} (M : MetricFun Z) {r : Z → Z} {p : Z → ℝ}
    (hidem : ∀ x, r (r x) = r x) (hp_nonneg : ∀ x, 0 ≤ p x)
    (hp_zero : ∀ x, p x = 0 ↔ r x = x) (hdoucha : ∀ x, M.d x (r x) ≤ 2 * p x) :
    (liftTriple M r p).IsTriple r p where
  r_lip x y := by
    change max (M.d (r x) (r y)) (max (M.d (r (r x)) (r (r y))) |p (r x) - p (r y)|) ≤ _
    rw [hidem x, hidem y, (hp_zero (r x)).mpr (hidem x), (hp_zero (r y)).mpr (hidem y),
      sub_self, abs_zero]
    exact max_le ((le_max_left _ _).trans (le_max_right _ _)) (max_le
      ((le_max_left _ _).trans (le_max_right _ _))
      ((abs_nonneg _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  r_idem := hidem; p_lip _ _ := (le_max_right _ _).trans (le_max_right _ _)
  p_nonneg := hp_nonneg; p_zero_iff := hp_zero
  dist_r_le_two_mul_p x := by
    change max (M.d x (r x)) (max (M.d (r x) (r (r x))) |p x - p (r x)|) ≤ 2 * p x
    rw [hidem x, M.dist_self, (hp_zero (r x)).mpr (hidem x), sub_zero, abs_of_nonneg (hp_nonneg x)]
    exact max_le (hdoucha x) (max_le (by linarith [hp_nonneg x]) (by linarith [hp_nonneg x]))

private lemma liftTriple_eq_of_subset {Z : Type*} {M : MetricFun Z} {r : Z → Z} {p : Z → ℝ}
    {S : Set Z} (hr_lip : ∀ u ∈ S, ∀ v ∈ S, M.d (r u) (r v) ≤ M.d u v)
    (hp_lip : ∀ u ∈ S, ∀ v ∈ S, |p u - p v| ≤ M.d u v) {u v : Z} (hu : u ∈ S) (hv : v ∈ S) :
    (liftTriple M r p).d u v = M.d u v :=
  le_antisymm (max_le le_rfl (max_le (hr_lip u hu v hv) (hp_lip u hu v hv))) (le_max_left _ _)

private lemma liftTriple_eq_of_pullback {Z α : Type*} {M : MetricFun Z} {r : Z → Z} {p : Z → ℝ}
    {S : Set Z} {M₀ : MetricFun α} {r₀ : α → α} {p₀ : α → ℝ} (htr : M₀.IsTriple r₀ p₀) (f : S → α)
    (hM : ∀ {u v : Z} (hu : u ∈ S) (hv : v ∈ S), M.d u v = M₀.d (f ⟨u, hu⟩) (f ⟨v, hv⟩))
    (hrS : ∀ {u : Z}, u ∈ S → r u ∈ S)
    (hfr : ∀ {u : Z} (hu : u ∈ S), f ⟨r u, hrS hu⟩ = r₀ (f ⟨u, hu⟩))
    (hfp : ∀ {u : Z} (hu : u ∈ S), p u = p₀ (f ⟨u, hu⟩)) {u v : Z} (hu : u ∈ S) (hv : v ∈ S) :
    (liftTriple M r p).d u v = M.d u v :=
  liftTriple_eq_of_subset
    (fun x hx y hy ↦ by rw [hM (hrS hx) (hrS hy), hM hx hy, hfr hx, hfr hy]; exact htr.r_lip _ _)
    (fun x hx y hy ↦ by rw [hM hx hy, hfp hx, hfp hy]; exact htr.p_lip _ _) hu hv

private lemma isRationalTriple_withMF {α : Type*} {M : MetricFun α} {r : α → α} {p : α → ℝ}
    (hMrat : M.IsRational) (hprat : ∀ x : α, ∃ q : ℚ, p x = (q : ℝ)) (htr : M.IsTriple r p) :
    @IsRationalTriple (WithMF M) (instMetricSpaceWithMF M) (fun x ↦ ⟨r x.val⟩) (fun x ↦ p x.val) :=
  ⟨by
    let _ : MetricSpace (WithMF M) := instMetricSpaceWithMF M
    refine ⟨LipschitzWith.of_dist_le_mul fun x y ↦ by simpa [dist] using htr.r_lip x.val y.val,
      fun x ↦ congrArg WithMF.mk (htr.r_idem x.val), LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa [dist, Real.dist_eq] using htr.p_lip x.val y.val,
      fun x ↦ htr.p_nonneg x.val, ?_, fun x ↦ htr.dist_r_le_two_mul_p x.val⟩
    ext x; change (∃ y : WithMF M, (⟨r y.val⟩ : WithMF M) = x) ↔ p x.val = 0
    rw [htr.p_zero_iff x.val]
    exact ⟨fun ⟨y, hy⟩ ↦ by rw [← congrArg WithMF.val hy, htr.r_idem y.val],
      fun hrx ↦ ⟨x, congrArg WithMF.mk hrx⟩⟩, fun x y ↦ hMrat x.val y.val, fun x ↦ hprat x.val⟩

/-! ### Implication `(UR) ⇒ (UR*)` -/

private lemma hasApproxRatRetractionExt_of_empty {U : CompleteUrysohn → CompleteUrysohn}
    (hU_lip : IsLipschitzRetraction U) (hU : HasOnePointRetractionExt U) {ε : ℝ} (hε : 0 < ε)
    (B : Type) [MetricSpace B] [Finite B] (A : Set B) (b : B) (hb : b ∉ A) (hB : A ∪ {b} = Set.univ)
    (r' : B → B) (p' : B → ℝ) (hrp : IsRationalTriple r' p') (hA : ∀ a ∈ A, r' a ∈ A)
    (hAemp : A = ∅) : ∃ i' : B → RationalUrysohn, Isometry i' ∧
      (∀ x : B, dist (U (coeRat (i' x))) (coeRat (i' (r' x))) < 5 * ε) ∧
      (∀ x : B, |retractDist U (coeRat (i' x)) - p' x| < 3 * ε) := by
  classical
  have hnot : ∀ a : A, False := fun a ↦ Set.notMem_empty a.1 (hAemp ▸ a.2)
  obtain ⟨I', hI'_iso, _, hI'_comm, hI'_dist⟩ := hU.exists_extension B A b hb hB r' p' hrp.1 hA
    (fun a ↦ (hnot a).elim) (isometry_iff_dist_eq.mpr fun a ↦ (hnot a).elim)
    (fun a ↦ (hnot a).elim) (fun a ↦ (hnot a).elim)
  obtain ⟨i', hi'_iso, hi'_near⟩ := exists_ratUrysohn_isometry_near hrp.2.1 (Equiv.refl B) hε
    (fun _ _ ↦ by simpa [abs_zero] using hε) I' hI'_iso
  refine ⟨i', hi'_iso, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hlip := hU_lip.dist_le (coeRat (i' x)) (I' x)
    rw [dist_comm (coeRat (i' x)) (I' x), hI'_comm x] at hlip
    linarith [show dist (I' x) (coeRat (i' x)) < ε by simpa using hi'_near x,
      show dist (I' (r' x)) (coeRat (i' (r' x))) < ε by simpa using hi'_near (r' x),
      dist_triangle (U (coeRat (i' x))) (I' (r' x)) (coeRat (i' (r' x)))]
  · have hlip := abs_retractDist_sub_le U (coeRat (i' x)) (I' x)
    rw [dist_comm (coeRat (i' x)) (I' x), hI'_dist x] at hlip
    linarith [show dist (I' x) (coeRat (i' x)) < ε by simpa using hi'_near x]

private structure MaxAmalSum {B : Type*} [MetricSpace B] [Finite B] (A : Set B) (b : B)
    (C : Type*) [Finite C] [MetricSpace C] (f : A → C) where
  toB : B → Unit ⊕ C
  BZ : Set (Unit ⊕ C)
  hb_not_CZ : (Sum.inl () : Unit ⊕ C) ∉ Set.range Sum.inr
  hb_not_AZ : (Sum.inl () : Unit ⊕ C) ∉ Sum.inr '' Set.range f
  hcov : Set.range (Sum.inr : C → Unit ⊕ C) ∪ BZ = Set.univ
  hinter : Set.range (Sum.inr : C → Unit ⊕ C) ∩ BZ = Sum.inr '' Set.range f
  hBZ_eq : BZ = (Sum.inr '' Set.range f) ∪ {Sum.inl ()}
  equivB : B ≃ BZ
  equivC : C ≃ Set.range (Sum.inr : C → Unit ⊕ C)
  M : MetricFun (Unit ⊕ C)
  toB_A : ∀ {x : B} (hx : x ∈ A), toB x = Sum.inr (f ⟨x, hx⟩)
  toB_b : toB b = Sum.inl ()
  equivB_eq : ∀ x : B, (equivB x).1 = toB x
  equivC_eq : ∀ c : C, (equivC c).1 = Sum.inr c
  equivC_symm_inr : ∀ c : C, equivC.symm ⟨Sum.inr c, ⟨c, rfl⟩⟩ = c
  pt_inter : ∀ {z : Unit ⊕ C} (hzC : z ∈ Set.range Sum.inr) (hzB : z ∈ BZ), ∃ a : A,
    z = Sum.inr (f a) ∧ (⟨z, hzC⟩ : Set.range Sum.inr) = equivC (f a) ∧ (⟨z, hzB⟩ : BZ) = equivB a.1
  M_left : ∀ {u v : Unit ⊕ C} (hu : u ∈ Set.range Sum.inr) (hv : v ∈ Set.range Sum.inr),
    M.d u v = (pullbackMF equivC).d ⟨u, hu⟩ ⟨v, hv⟩
  M_isTriple_maxAmal :
    ∀ {R_C : Set.range (Sum.inr : C → Unit ⊕ C) → Set.range (Sum.inr : C → Unit ⊕ C)}
      {P_C : Set.range (Sum.inr : C → Unit ⊕ C) → ℝ} {r_B : BZ → BZ} {p_B : BZ → ℝ},
      (pullbackMF equivC).IsTriple R_C P_C → (pullbackMF equivB).IsTriple r_B p_B →
      (∀ z (hzC : z ∈ Set.range Sum.inr) (hzB : z ∈ BZ), (R_C ⟨z, hzC⟩).1 = (r_B ⟨z, hzB⟩).1) →
      (∀ z (hzC : z ∈ Set.range Sum.inr) (hzB : z ∈ BZ), P_C ⟨z, hzC⟩ = p_B ⟨z, hzB⟩) →
      M.IsTriple (maxAmalR hcov R_C r_B) (maxAmalP hcov P_C p_B)
  M_cross : ∀ c : C, ∃ a : A, M.d (Sum.inl ()) (Sum.inr c) = dist b a.1 + dist (f a) c
  M_C_eq : ∀ c₁ c₂ : C, M.d (Sum.inr c₁) (Sum.inr c₂) = dist c₁ c₂
  M_B_eq : ∀ x y : B, M.d (toB x) (toB y) = dist x y

private noncomputable def mkMaxAmalSum {B : Type*} [MetricSpace B] [Finite B] {A : Set B}
    (hAne : A.Nonempty) {b : B} (hb : b ∉ A) (hB : A ∪ {b} = Set.univ) {C : Type*} [MetricSpace C]
    [Finite C] (f : A → C) (hf : Isometry f) : MaxAmalSum A b C f := by
  classical
  have hB_mem : ∀ {x : B}, x ∉ A → x = b := fun hx ↦ Set.mem_singleton_iff.mp
    ((Set.mem_or_mem_of_mem_union (hB.symm ▸ Set.mem_univ _)).resolve_left hx)
  have : Nonempty C := ⟨f ⟨hAne.some, hAne.some_mem⟩⟩
  have _ : Fintype C := Fintype.ofFinite C; let _ : Finite (Unit ⊕ C) := Finite.of_fintype _
  let bPt : Unit ⊕ C := Sum.inl (); let CZ : Set (Unit ⊕ C) := Set.range Sum.inr
  let toB : B → Unit ⊕ C := fun x ↦ if hx : x ∈ A then Sum.inr (f ⟨x, hx⟩) else bPt
  have htoB_A : ∀ {x : B} (hx : x ∈ A), toB x = Sum.inr (f ⟨x, hx⟩) := fun hx ↦ by simp [toB, hx]
  have htoB_b : toB b = bPt := by simp [toB, hb]
  have htoB_inj : Function.Injective toB := fun x y hxy ↦ by
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · rw [htoB_A hx, htoB_A hy] at hxy; exact congrArg Subtype.val (hf.injective (Sum.inr.inj hxy))
    · exact absurd ((htoB_A hx).symm.trans (hxy.trans ((hB_mem hy) ▸ htoB_b))) (by simp [bPt])
    · exact absurd ((htoB_b.symm.trans ((hB_mem hx) ▸ hxy)).trans (htoB_A hy)) (by simp [bPt])
    · exact (hB_mem hx).trans (hB_mem hy).symm
  let BZ : Set (Unit ⊕ C) := Set.range toB
  have hBZ_eq : BZ = (Sum.inr '' Set.range f) ∪ {bPt} := Set.ext fun z ↦
    ⟨fun ⟨x, hx⟩ ↦ (em (x ∈ A)).elim (fun h ↦ Or.inl ⟨f ⟨x, h⟩, ⟨_, rfl⟩, hx ▸ (htoB_A h).symm⟩)
      (fun h ↦ Or.inr (hx ▸ (htoB_b ▸ congrArg toB (hB_mem h)))),
     fun h ↦ h.elim (fun ⟨_, ⟨a, rfl⟩, ha⟩ ↦ ⟨a.1, ha ▸ htoB_A a.2⟩)
      (fun h ↦ ⟨b, htoB_b.trans h.symm⟩)⟩
  have hb_CZ : bPt ∉ CZ := by rintro ⟨_, h⟩; simp [bPt] at h
  have hcov : CZ ∪ BZ = Set.univ := Set.eq_univ_iff_forall.mpr fun
    | .inl _ => Or.inr ⟨b, htoB_b⟩ | .inr c => Or.inl ⟨c, rfl⟩
  have hinter : CZ ∩ BZ = Sum.inr '' Set.range f := Set.ext fun z ↦
    ⟨fun ⟨hzC, hzB⟩ ↦ (hBZ_eq ▸ hzB).resolve_right fun h ↦ hb_CZ (h ▸ hzC),
     fun ⟨_, ⟨a, rfl⟩, h⟩ ↦ h ▸ ⟨⟨f a, rfl⟩, hBZ_eq.symm ▸ Or.inl ⟨f a, ⟨a, rfl⟩, rfl⟩⟩⟩
  have hne : (CZ ∩ BZ).Nonempty := hinter.symm ▸ ⟨_, ⟨f ⟨hAne.some, hAne.some_mem⟩, ⟨_, rfl⟩, rfl⟩⟩
  let equivB : B ≃ BZ := Equiv.ofInjective toB htoB_inj; let equivC : C ≃ CZ := inrEquiv
  have hpt : ∀ {z : Unit ⊕ C} (hzC : z ∈ CZ) (hzB : z ∈ BZ), ∃ a : A, z = Sum.inr (f a) ∧
      (⟨z, hzC⟩ : CZ) = equivC (f a) ∧ (⟨z, hzB⟩ : BZ) = equivB a.1 := fun hzC hzB ↦ by
    obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := hinter ▸ show _ ∈ CZ ∩ BZ from ⟨hzC, hzB⟩
    exact ⟨a, rfl, rfl, Subtype.ext (htoB_A a.2).symm⟩
  have hagree : ∀ z (hzC : z ∈ CZ) (hzB : z ∈ BZ) w (hwC : w ∈ CZ) (hwB : w ∈ BZ),
      (pullbackMF equivC).d ⟨z, hzC⟩ ⟨w, hwC⟩ = (pullbackMF equivB).d ⟨z, hzB⟩ ⟨w, hwB⟩ :=
    fun z hzC hzB w hwC hwB ↦ by
      obtain ⟨a₁, _, hC₁, hB₁⟩ := hpt hzC hzB; obtain ⟨a₂, _, hC₂, hB₂⟩ := hpt hwC hwB
      rw [hC₁, hC₂, hB₁, hB₂]; simp [pullbackMF, hf.dist_eq, Subtype.dist_eq]
  let M := maxAmalMetricFun hcov hne (pullbackMF equivC) (pullbackMF equivB) hagree
  have hM_left : ∀ {u v : Unit ⊕ C} (hu : u ∈ CZ) (hv : v ∈ CZ), M.d u v =
      (pullbackMF equivC).d ⟨u, hu⟩ ⟨v, hv⟩ := fun hu hv ↦ by
    dsimp only [M]; rw [maxAmalMetricFun_d, maxAmalDist_of_mem_left hne _ _ hu hv]
  exact
    { toB, BZ, hb_not_CZ := hb_CZ, hb_not_AZ := fun ⟨_, _, h⟩ ↦ hb_CZ ⟨_, h⟩, hcov, hinter, hBZ_eq,
      equivB, equivC, M, toB_A := htoB_A, toB_b := htoB_b, equivB_eq := fun _ ↦ rfl,
      equivC_eq := fun _ ↦ rfl, equivC_symm_inr := fun _ ↦ rfl, pt_inter := hpt, M_left := hM_left,
      M_isTriple_maxAmal := fun hC hB' hR hP ↦ maxAmal_isTriple hcov hne hagree hC hB' hR hP,
      M_cross := fun c ↦ by
        have hb_BZ : bPt ∈ BZ := ⟨b, htoB_b⟩
        obtain ⟨z_m, hzC, hzB, hz_eq⟩ := exists_mem_inter_maxAmalDist_eq hne hagree
          (show Sum.inr c ∈ CZ from ⟨c, rfl⟩) hb_BZ
        obtain ⟨a_m, _, hzmC, hzmB⟩ := hpt hzC hzB; refine ⟨a_m, ?_⟩
        rw [show (Sum.inl () : Unit ⊕ C) = bPt from rfl, M.dist_comm]; dsimp only [M]
        rw [maxAmalMetricFun_d, hz_eq, hzmC, hzmB,
          show (⟨bPt, hb_BZ⟩ : BZ) = equivB b from Subtype.ext htoB_b.symm]
        simp only [pullbackMF, Equiv.symm_apply_apply]
        change dist (equivC.symm ⟨Sum.inr c, ⟨c, rfl⟩⟩) (f a_m) + dist a_m.1 b = _
        rw [show equivC.symm ⟨Sum.inr c, ⟨c, rfl⟩⟩ = c from rfl, dist_comm b a_m.1, add_comm,
          dist_comm c (f a_m)],
      M_C_eq := fun c₁ c₂ ↦ by rw [hM_left ⟨c₁, rfl⟩ ⟨c₂, rfl⟩]; rfl,
      M_B_eq := fun x y ↦ by
        dsimp only [M]
        rw [maxAmalMetricFun_d, maxAmalDist_of_mem_right hne hagree ⟨x, rfl⟩ ⟨y, rfl⟩]
        exact congrArg₂ dist (equivB.symm_apply_apply x) (equivB.symm_apply_apply y) }

/-- **Theorem 3.8, `(UR) ⇒ (UR*)`** (unbundled form). -/
theorem hasApproxRatRetractionExt_of_hasOnePointRetractionExt_of_isLipschitzRetraction
    {U : CompleteUrysohn → CompleteUrysohn} (hU_lip : IsLipschitzRetraction U)
    (hU : HasOnePointRetractionExt U) : HasApproxRatRetractionExt U := by
  classical
  intro ε hε B _ _ A b hb hB r' p' hrp hA i hi hcomm hdist
  by_cases hAemp : A = ∅
  · obtain ⟨i', hi'_iso, hi'_comm, hi'_dist⟩ :=
      hasApproxRatRetractionExt_of_empty hU_lip hU hε B A b hb hB r' p' hrp hA hAemp
    exact ⟨i', hi'_iso, fun a ↦ absurd (hAemp ▸ a.2) (Set.notMem_empty a.1), hi'_comm, hi'_dist⟩
  have hAne : A.Nonempty := Set.nonempty_iff_ne_empty.mpr hAemp
  obtain ⟨C₀, msC₀, _, R₀, P₀, e, I₀, htrC₀, he_iso, hI₀_iso, hI₀e, hI₀_comm, hI₀_dist,
      hR₀_close, hP₀_close⟩ := exists_commuting_triple_extension ⟨U, hU_lip.1, hU_lip.2⟩
    (fun a ↦ ⟨r' a.1, hA a.1 a.2⟩) (fun a ↦ p' a.1) i hi hcomm hdist
  let _ : MetricSpace C₀ := msC₀; have _ : Fintype C₀ := Fintype.ofFinite C₀
  let S := mkMaxAmalSum hAne hb hB e he_iso
  let CZ : Set (Unit ⊕ C₀) := Set.range Sum.inr; let AZ : Set (Unit ⊕ C₀) := Sum.inr '' Set.range e
  let r_B : S.BZ → S.BZ := fun u ↦ S.equivB (r' (S.equivB.symm u))
  let p_B : S.BZ → ℝ := fun u ↦ p' (S.equivB.symm u)
  let R_C : CZ → CZ := fun u ↦ S.equivC (R₀ (S.equivC.symm u))
  let P_C : CZ → ℝ := fun u ↦ P₀ (S.equivC.symm u)
  have hB_a : ∀ a : A, ∀ h : Sum.inr (e a) ∈ S.BZ, (⟨Sum.inr (e a), h⟩ : S.BZ) = S.equivB a.1 :=
    fun a _ ↦ Subtype.ext (S.equivB_eq a.1 ▸ (S.toB_A a.2).symm)
  have hC_a : ∀ a : A, ∀ h : Sum.inr (e a) ∈ CZ, (⟨Sum.inr (e a), h⟩ : CZ) = S.equivC (e a) :=
    fun a _ ↦ Subtype.ext (S.equivC_eq (e a)).symm
  have hr_B_A : ∀ (z : Unit ⊕ C₀) (hz : z ∈ AZ),
      (r_B ⟨z, S.hBZ_eq.symm ▸ Set.mem_union_left {Sum.inl ()} hz⟩).1 ∈ AZ := by
    rintro z ⟨_, ⟨a, rfl⟩, rfl⟩; rw [hB_a a]; dsimp only [r_B]
    rw [Equiv.symm_apply_apply, S.equivB_eq, S.toB_A (hA a.1 a.2)]; exact ⟨_, ⟨_, rfl⟩, rfl⟩
  have hR_close : ∀ (z : Unit ⊕ C₀) (hz : z ∈ AZ),
      S.M.d (R_C ⟨z, (S.hinter.symm ▸ show z ∈ Sum.inr '' Set.range e from hz).1⟩).1
        (r_B ⟨z, S.hBZ_eq.symm ▸ Set.mem_union_left {Sum.inl ()} hz⟩).1 ≤ ε := by
    rintro z ⟨_, ⟨a, rfl⟩, rfl⟩; rw [hB_a a, hC_a a]; dsimp only [r_B, R_C]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, S.equivB_eq, S.toB_A (hA a.1 a.2),
      S.equivC_eq, S.M_C_eq]; exact (hR₀_close a).le
  have hP_close : ∀ (z : Unit ⊕ C₀) (hz : z ∈ AZ),
      |P_C ⟨z, (S.hinter.symm ▸ show z ∈ Sum.inr '' Set.range e from hz).1⟩ -
        p_B ⟨z, S.hBZ_eq.symm ▸ Set.mem_union_left {Sum.inl ()} hz⟩| ≤ ε := by
    rintro z ⟨_, ⟨a, rfl⟩, rfl⟩; rw [hB_a a, hC_a a]; dsimp only [P_C, p_B]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, abs_sub_comm]; exact (hP₀_close a).le
  obtain ⟨ρ, R', P', htr_ρ, hρ_C, hR'_C, hP'_C, hρ_B, hR'_B, hP'_B⟩ :=
    exists_approx_amalgamation S.hcov S.hinter S.hBZ_eq S.hb_not_AZ S.M R_C P_C
      (isTriple_congr (fun u v ↦ (S.M_left u.2 v.2).symm) (isTriple_pullbackMF S.equivC htrC₀))
      r_B p_B (isTriple_congr (fun u v ↦ by
        change dist (S.equivB.symm u) (S.equivB.symm v) = S.M.d u.1 v.1
        rw [← S.M_B_eq, ← S.equivB_eq, ← S.equivB_eq, S.equivB.apply_symm_apply,
          S.equivB.apply_symm_apply]) (isTriple_pullbackMF S.equivB hrp.1))
      hr_B_A hε hR_close hP_close
  let _ : MetricSpace (Unit ⊕ C₀) := ρ.toMetricSpace
  have hCZ_inv : ∀ z ∈ CZ, R' z ∈ CZ := fun z hz ↦ by rw [hR'_C z hz]; exact (R_C ⟨z, hz⟩).2
  let i_CZ : CZ → CompleteUrysohn := fun z ↦ I₀ (S.equivC.symm z)
  obtain ⟨I', hI'_iso, hI'_agr, hI'_comm, hI'_dist⟩ := hU.exists_extension (Unit ⊕ C₀) CZ
    (Sum.inl ()) S.hb_not_CZ (by ext (⟨⟩ | c) <;> simp [CZ]) R' P'
    ((ρ.isTriple_toMetricSpace_iff).mpr htr_ρ) hCZ_inv i_CZ (isometry_iff_dist_eq.mpr fun u v ↦ by
      change dist (I₀ (S.equivC.symm u)) (I₀ (S.equivC.symm v)) = ρ.d u.1 v.1
      rw [hI₀_iso.dist_eq, hρ_C u.1 u.2 v.1 v.2, S.M_left u.2 v.2]; rfl)
    (fun z ↦ by
      dsimp only [i_CZ]; rw [show (⟨R' z.1, hCZ_inv z.1 z.2⟩ : CZ) = S.equivC
        (R₀ (S.equivC.symm z)) from Subtype.ext (hR'_C z.1 z.2), Equiv.symm_apply_apply]
      exact hI₀_comm _)
    (fun z ↦ by dsimp only [i_CZ]; rw [hI₀_dist, hP'_C z.1 z.2])
  let M_BZ : MetricFun B := inducedMF (fun x ↦ (S.equivB x).1) fun x y h ↦ S.equivB.injective
    (Subtype.ext (ρ.eq_of_dist_eq_zero (by dsimp only at h; rw [← h, ρ.dist_self])))
  obtain ⟨i', hi'_iso, hi'_near⟩ := exists_ratUrysohn_isometry_near hrp.2.1
    (⟨WithMF.val, WithMF.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ : WithMF M_BZ ≃ B)
    (by positivity : 0 < 2 * ε) (fun x y ↦ by
      change |ρ.d (S.equivB x.val).1 (S.equivB y.val).1 - dist x.val y.val| < 2 * ε
      rw [← show S.M.d (S.equivB x.val).1 (S.equivB y.val).1 = dist x.val y.val by
        rw [S.equivB_eq, S.equivB_eq, S.M_B_eq]]
      exact hρ_B (S.equivB x.val).1 (S.equivB x.val).2 (S.equivB y.val).1 (S.equivB y.val).2)
    (fun x : WithMF M_BZ ↦ I' (S.equivB x.val).1)
    (isometry_iff_dist_eq.mpr fun x y ↦ hI'_iso.dist_eq (S.equivB x.val).1 (S.equivB y.val).1)
  refine ⟨i', hi'_iso, fun a ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [← show I' (S.equivB a.1).1 = coeRat (i a) by
      rw [(S.equivB_eq a.1).trans ((S.toB_A a.2).trans (S.equivC_eq (e a)).symm),
        hI'_agr (S.equivC (e a))]; dsimp only [i_CZ]; rw [Equiv.symm_apply_apply]; exact hI₀e a]
    exact hi'_near ⟨a.1⟩
  · have h1 := hU_lip.dist_le (coeRat (i' x)) (I' (S.equivB x).1)
    rw [dist_comm (coeRat (i' x)) _, hI'_comm (S.equivB x).1] at h1
    have hR_le : dist (I' (R' (S.equivB x).1)) (I' (S.equivB (r' x)).1) ≤ ε := by
      rw [hI'_iso.dist_eq]; change ρ.d (R' (S.equivB x).1) (S.equivB (r' x)).1 ≤ ε
      rw [← show (r_B (S.equivB x)).1 = (S.equivB (r' x)).1 by simp [r_B]]
      exact hR'_B (S.equivB x).1 (S.equivB x).2
    linarith [show dist (I' (S.equivB x).1) (coeRat (i' x)) < 2 * ε from hi'_near ⟨x⟩,
      show dist (I' (S.equivB (r' x)).1) (coeRat (i' (r' x))) < 2 * ε from hi'_near ⟨r' x⟩,
      dist_triangle (U (coeRat (i' x))) (I' (R' (S.equivB x).1)) (I' (S.equivB (r' x)).1),
      dist_triangle (U (coeRat (i' x))) (I' (S.equivB (r' x)).1) (coeRat (i' (r' x)))]
  · have hlip := abs_retractDist_sub_le U (coeRat (i' x)) (I' (S.equivB x).1)
    rw [dist_comm (coeRat (i' x)) _, hI'_dist (S.equivB x).1] at hlip
    have h1 := abs_lt.mp (lt_of_le_of_lt hlip (hi'_near ⟨x⟩))
    have hP := abs_le.mp (by simpa [p_B] using hP'_B (S.equivB x).1 (S.equivB x).2)
    rw [abs_lt]; exact ⟨by linarith, by linarith⟩

/-- **Theorem 3.8, `(UR) ⇒ (UR*)`** (bundled form). -/
theorem hasApproxRatRetractionExt_of_hasOnePointRetractionExt (U : LipschitzRetraction)
    (hU : HasOnePointRetractionExt U) : HasApproxRatRetractionExt U :=
  hasApproxRatRetractionExt_of_hasOnePointRetractionExt_of_isLipschitzRetraction
    U.isLipschitzRetraction hU

/-! ### Implication `(UR*) ⇒ (UR)` -/

/-- Helper extracting `U` and `retractDist U` limits from a convergent sequence. -/
private lemma tendsto_retract_props_of_tendsto {U : CompleteUrysohn → CompleteUrysohn}
    (hU_lip : IsLipschitzRetraction U) {x : ℕ → CompleteUrysohn} {z : CompleteUrysohn}
    (hz : Tendsto x atTop (𝓝 z)) : Tendsto (fun n ↦ U (x n)) atTop (𝓝 (U z)) ∧
      Tendsto (fun n ↦ retractDist U (x n)) atTop (𝓝 (retractDist U z)) :=
  ⟨hU_lip.continuous.continuousAt.tendsto.comp hz,
    (lipschitzWith_one_retractDist U).continuous.continuousAt.tendsto.comp hz⟩

/-- Fixed-tolerance approximate rational one-point extension property `(UR*)_ε`. -/
private def HasApproxRatExtAt (U : CompleteUrysohn → CompleteUrysohn) (ε : ℝ) : Prop :=
  ∀ (B : Type) [MetricSpace B] [Finite B] (A : Set B) (b : B), b ∉ A → A ∪ {b} = Set.univ →
    ∀ (r' : B → B) (p' : B → ℝ), IsRationalTriple r' p' →
      ∀ (hA : ∀ a ∈ A, r' a ∈ A) (i : A → RationalUrysohn), Isometry i →
        (∀ a : A, dist (U (coeRat (i a))) (coeRat (i ⟨r' a.1, hA a.1 a.2⟩)) < ε) →
        (∀ a : A, |retractDist U (coeRat (i a)) - p' a.1| < ε) →
        ∃ i' : B → RationalUrysohn, Isometry i' ∧
          (∀ a : A, dist (coeRat (i a)) (coeRat (i' a.1)) < 2 * ε) ∧
          (∀ x : B, dist (U (coeRat (i' x))) (coeRat (i' (r' x))) < 5 * ε) ∧
          (∀ x : B, |retractDist U (coeRat (i' x)) - p' x| < 3 * ε)

private lemma exists_rat_approx_extension_step {U : CompleteUrysohn → CompleteUrysohn}
    (hU_lip : IsLipschitzRetraction U) {m : ℕ}
    (hU : HasApproxRatExtAt U (1 / ((m : ℝ) + 1))) (W_tot : Type) [Finite W_tot]
    (M_tot : MetricFun W_tot) (r_tot : W_tot → W_tot) (p_tot : W_tot → ℝ)
    (htr_tot : M_tot.IsTriple r_tot p_tot)
    (S_sub : Set W_tot) (b_pt : W_tot) (hb_not : b_pt ∉ S_sub)
    (hS_cov : S_sub ∪ {b_pt} = Set.univ) (hS_r : ∀ z ∈ S_sub, r_tot z ∈ S_sub)
    (psi : S_sub → CompleteUrysohn)
    (hpsi_iso : ∀ u v : S_sub, dist (psi u) (psi v) = M_tot.d u.1 v.1)
    (hpsi_U : ∀ u : S_sub,
      dist (U (psi u)) (psi ⟨r_tot u.1, hS_r u.1 u.2⟩) ≤ 2 * (1 / (6 * ((m : ℝ) + 1))))
    (hpsi_D : ∀ u : S_sub, |retractDist U (psi u) - p_tot u.1| ≤ 2 * (1 / (6 * ((m : ℝ) + 1)))) :
    let η : ℝ := 1 / (6 * ((m : ℝ) + 1))
    ∃ j_tot : W_tot → RationalUrysohn,
      (∀ x y : W_tot,
        M_tot.d x y ≤ dist (j_tot x) (j_tot y) ∧ dist (j_tot x) (j_tot y) ≤ M_tot.d x y + η) ∧
      (∀ u : S_sub, dist (psi u) (coeRat (j_tot u.1)) < 14 * η) ∧
      (∀ x : W_tot, dist (U (coeRat (j_tot x))) (coeRat (j_tot (r_tot x))) < 30 * η) ∧
      (∀ x : W_tot, |retractDist U (coeRat (j_tot x)) - p_tot x| < 19 * η) := by
  classical
  let η : ℝ := 1 / (6 * ((m : ℝ) + 1)); have hη : 0 < η := by dsimp only [η]; positivity
  have h6η : 6 * η = 1 / ((m : ℝ) + 1) := by dsimp only [η]; field_simp
  obtain ⟨ρ, p_rat, hρ_rat, hp_rat, htr_ρ, _, hρ_bounds, hp_bounds⟩ := exists_rat_approx_triple ∅
    M_tot (fun _ hx ↦ absurd hx (Set.notMem_empty _)) r_tot p_tot htr_tot hη
  let Z := WithMF ρ; let A_Z : Set Z := WithMF.mk '' S_sub; let b_Z : Z := ⟨b_pt⟩
  have hb_Z : b_Z ∉ A_Z :=
    fun ⟨u, hu, heq⟩ ↦ hb_not ((show u = b_pt from congrArg WithMF.val heq) ▸ hu)
  have hZ_univ : A_Z ∪ {b_Z} = Set.univ := Set.eq_univ_iff_forall.mpr fun ⟨u⟩ ↦
    (hS_cov.symm ▸ Set.mem_univ u : u ∈ S_sub ∪ {b_pt}).imp (fun hu ↦ ⟨u, hu, rfl⟩)
      (fun hb ↦ congrArg WithMF.mk (Set.mem_singleton_iff.mp hb))
  let r_Z : Z → Z := fun x ↦ ⟨r_tot x.val⟩; let p_Z : Z → ℝ := fun x ↦ p_rat x.val
  have hA_Z_inv : ∀ x ∈ A_Z, r_Z x ∈ A_Z := fun _ ⟨u, hu, h⟩ ↦ h ▸ ⟨r_tot u, hS_r u hu, rfl⟩
  let W_sub := WithMF (M_tot.restrict S_sub)
  let e_sub : W_sub ≃ A_Z :=
    ⟨fun u ↦ ⟨⟨u.val.1⟩, ⟨u.val.1, u.val.2, rfl⟩⟩,
     fun v ↦ ⟨⟨v.1.val, by obtain ⟨_, hu, hq⟩ := v.2; exact (congrArg WithMF.val hq) ▸ hu⟩⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hrp_Z := isRationalTriple_withMF hρ_rat hp_rat htr_ρ
  obtain ⟨j_sub, hj_sub_iso, hj_sub_near⟩ := exists_ratUrysohn_isometry_near
    (fun u v ↦ hrp_Z.2.1 u.1 v.1) e_sub (by positivity : 0 < 2 * η) (fun u v ↦ by
      change |M_tot.d u.val.1 v.val.1 - ρ.d u.val.1 v.val.1| < 2 * η
      have h := hρ_bounds u.val.1 v.val.1; rw [abs_lt]; exact ⟨by linarith, by linarith⟩)
    (fun u : W_sub ↦ psi u.val) (isometry_iff_dist_eq.mpr fun u v ↦ hpsi_iso u.val v.val)
  have hj_sub_comm : ∀ x : A_Z, dist (U (coeRat (j_sub x)))
      (coeRat (j_sub ⟨r_Z x.1, hA_Z_inv x.1 x.2⟩)) < 1 / ((m : ℝ) + 1) := fun x ↦ by
    let u := (e_sub.symm x).val; have hu_eq : e_sub ⟨u⟩ = x := e_sub.apply_symm_apply x
    let ru : S_sub := ⟨r_tot u.1, hS_r u.1 u.2⟩
    have hru_eq : e_sub ⟨ru⟩ = ⟨r_Z x.1, hA_Z_inv x.1 x.2⟩ := Subtype.ext (WithMF.ext
      (congrArg r_tot (congrArg (fun t : A_Z ↦ t.1.val) hu_eq)))
    rw [← hru_eq, ← hu_eq]
    have hlip := hU_lip.dist_le (coeRat (j_sub (e_sub ⟨u⟩))) (psi u)
    rw [dist_comm (coeRat (j_sub (e_sub ⟨u⟩))) (psi u)] at hlip
    linarith [hj_sub_near ⟨u⟩, hj_sub_near ⟨ru⟩, hpsi_U u, h6η,
      dist_triangle (U (coeRat (j_sub (e_sub ⟨u⟩)))) (U (psi u)) (coeRat (j_sub (e_sub ⟨ru⟩))),
      dist_triangle (U (psi u)) (psi ru) (coeRat (j_sub (e_sub ⟨ru⟩)))]
  have hj_sub_dist : ∀ x : A_Z, |retractDist U (coeRat (j_sub x)) - p_Z x.1| < 1 / ((m : ℝ) + 1) :=
    fun x ↦ by
      let u := (e_sub.symm x).val; rw [← e_sub.apply_symm_apply x]
      have hlip := abs_retractDist_sub_le U (coeRat (j_sub (e_sub ⟨u⟩))) (psi u)
      rw [dist_comm (coeRat (j_sub (e_sub ⟨u⟩))) (psi u)] at hlip
      have hp_close : |p_tot u.1 - p_Z (e_sub ⟨u⟩).1| < η := by
        change |p_tot u.1 - p_rat u.1| < η; rw [abs_sub_comm]; exact hp_bounds u.1
      have h1 := abs_add_le (retractDist U (coeRat (j_sub (e_sub ⟨u⟩))) - retractDist U (psi u))
        (retractDist U (psi u) - p_tot u.1)
      have h2 := abs_add_le (retractDist U (coeRat (j_sub (e_sub ⟨u⟩))) - p_tot u.1)
        (p_tot u.1 - p_Z (e_sub ⟨u⟩).1)
      rw [sub_add_sub_cancel] at h1 h2; linarith [hj_sub_near ⟨u⟩, hpsi_D u, h6η]
  obtain ⟨j_Z, hj_Z_iso, hj_Z_near, hj_Z_comm, hj_Z_dist⟩ :=
    hU Z A_Z b_Z hb_Z hZ_univ r_Z p_Z hrp_Z hA_Z_inv j_sub hj_sub_iso hj_sub_comm hj_sub_dist
  refine ⟨fun x ↦ j_Z ⟨x⟩, fun x y ↦ ?_, fun u ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [show dist (j_Z ⟨x⟩) (j_Z ⟨y⟩) = ρ.d x y from hj_Z_iso.dist_eq ⟨x⟩ ⟨y⟩]; exact hρ_bounds x y
  · have h2 := hj_Z_near (e_sub ⟨u⟩); have h1 := hj_sub_near ⟨u⟩
    change dist (coeRat (j_sub (e_sub ⟨u⟩))) (coeRat (j_Z ⟨u.1⟩)) < 2 * (1 / ((m : ℝ) + 1)) at h2
    linarith [h6η, dist_triangle (psi u) (coeRat (j_sub (e_sub ⟨u⟩))) (coeRat (j_Z ⟨u.1⟩))]
  · have hc := hj_Z_comm ⟨x⟩
    change dist (U (coeRat (j_Z ⟨x⟩))) (coeRat (j_Z ⟨r_tot x⟩)) < 5 * (1 / ((m : ℝ) + 1)) at hc
    change dist (U (coeRat (j_Z ⟨x⟩))) (coeRat (j_Z ⟨r_tot x⟩)) < 30 * η; linarith [h6η]
  · have hd := hj_Z_dist ⟨x⟩
    change |retractDist U (coeRat (j_Z ⟨x⟩)) - p_rat x| < 3 * (1 / ((m : ℝ) + 1)) at hd
    have ht := abs_add_le (retractDist U (coeRat (j_Z ⟨x⟩)) - p_rat x) (p_rat x - p_tot x)
    rw [sub_add_sub_cancel] at ht
    change |retractDist U (coeRat (j_Z ⟨x⟩)) - p_tot x| < 19 * η; linarith [hp_bounds x, h6η]

private lemma abs_dist_four_lt_of_close {α : Type*} [PseudoMetricSpace α]
    {x₁ y₁ x₂ y₂ : α} {d₀ e₁ e₂ e₃ : ℝ} (h1 : dist x₁ x₂ < e₁) (h2 : dist y₁ y₂ < e₂)
    (h3 : |dist x₂ y₂ - d₀| ≤ e₃) : |dist x₁ y₁ - d₀| < e₁ + e₂ + e₃ := by
  have h1' := abs_dist_sub_le x₁ x₂ y₁; have h2' := abs_dist_sub_le y₁ y₂ x₂
  rw [dist_comm y₁ x₂, dist_comm y₂ x₂] at h2'
  have htri := abs_add_le (dist x₁ y₁ - dist x₂ y₂) (dist x₂ y₂ - d₀)
  have h4 := abs_add_le (dist x₁ y₁ - dist x₂ y₁) (dist x₂ y₁ - dist x₂ y₂)
  rw [sub_add_sub_cancel] at htri h4; linarith

private lemma exists_pertMinAmalMetricFun {Z : Type*} [Finite Z] {X : Set Z}
    (hXne : X.Nonempty) {a b : Z} (ha : a ∉ X) (hb : b ∉ X) (hab : a ≠ b)
    (hcov : X ∪ {a, b} = Set.univ) (M₁ : MetricFun (X ∪ {a} : Set Z))
    (M₂ : MetricFun (X ∪ {b} : Set Z))
    (hagree : ∀ x (hx : x ∈ X) y (hy : y ∈ X),
      M₁.d ⟨x, Set.mem_union_left {a} hx⟩ ⟨y, Set.mem_union_left {a} hy⟩ =
        M₂.d ⟨x, Set.mem_union_left {b} hx⟩ ⟨y, Set.mem_union_left {b} hy⟩)
    {δ₀ Bnd : ℝ} (hδ₀ : 0 < δ₀) (hδ₀_lt : δ₀ < Bnd) (hpos : ∀ z (hz : z ∈ X),
      0 < M₂.d ⟨z, Set.mem_union_left {b} hz⟩ ⟨b, Set.mem_union_right X (Set.mem_singleton b)⟩)
    (hraw : minAmalDist hXne a b M₁ M₂ a b < Bnd) :
    ∃ d₂ : MetricFun Z,
      (∀ {u v : Z} (hu : u ∈ X ∪ {a}) (hv : v ∈ X ∪ {a}), d₂.d u v = M₁.d ⟨u, hu⟩ ⟨v, hv⟩) ∧
      (∀ {u v : Z} (hu : u ∈ X ∪ {b}) (hv : v ∈ X ∪ {b}), d₂.d u v = M₂.d ⟨u, hu⟩ ⟨v, hv⟩) ∧
      d₂.d a b < Bnd := by
  classical
  by_cases hsep : ∃ (z : Z) (hz : z ∈ X),
      M₁.d ⟨a, Set.mem_union_right X (Set.mem_singleton a)⟩ ⟨z, Set.mem_union_left {a} hz⟩ ≠
        M₂.d ⟨z, Set.mem_union_left {b} hz⟩ ⟨b, Set.mem_union_right X (Set.mem_singleton b)⟩
  · exact ⟨minAmalMetricFun hXne ha hb hab hcov M₁ M₂ hagree hsep,
      fun hu hv ↦ minAmalDist_of_mem_left hXne a b M₁ M₂ hu hv,
      fun hu hv ↦ minAmalDist_of_mem_right hXne ha hab hagree hu hv, hraw⟩
  let rawD := minAmalDist hXne a b M₁ M₂; let Xfin := (Set.toFinite X).toFinset
  let hXfin : Xfin.Nonempty := (Set.Finite.toFinset_nonempty _).mpr hXne
  let minD : ℝ := Xfin.attach.inf' (Finset.attach_nonempty_iff.mpr hXfin) fun z ↦
    M₂.d ⟨z.1, Set.mem_union_left {b} ((Set.Finite.mem_toFinset _).mp z.2)⟩
      ⟨b, Set.mem_union_right X (Set.mem_singleton b)⟩
  have hminD : 0 < minD := (Finset.lt_inf'_iff (Finset.attach_nonempty_iff.mpr hXfin)).mpr
    fun z _ ↦ hpos z.1 ((Set.Finite.mem_toFinset _).mp z.2)
  let γ : ℝ := min δ₀ (2 * minD); have hγ_pos : 0 < γ := lt_min hδ₀ (by positivity)
  have hsep' : ∀ z (hz : z ∈ X), M₁.d ⟨a, Set.mem_union_right X (Set.mem_singleton a)⟩
      ⟨z, Set.mem_union_left {a} hz⟩ = M₂.d ⟨z, Set.mem_union_left {b} hz⟩
        ⟨b, Set.mem_union_right X (Set.mem_singleton b)⟩ :=
    fun z hz ↦ by_contra fun hne ↦ hsep ⟨z, hz, hne⟩
  have hraw_ab : rawD a b = 0 := le_antisymm (by
    dsimp only [rawD]; rw [minAmalDist_ab hXne ha hb hab M₁ M₂]
    exact (Finset.sup'_le_iff _ _).mpr fun z _ ↦ by
      dsimp only; rw [hsep' z.1 ((Set.Finite.mem_toFinset _).mp z.2), sub_self, abs_zero])
    (minAmalDist_nonneg hXne a b M₁ M₂ a b)
  have hγ_le : ∀ z (hz : z ∈ X), γ ≤ rawD a z + rawD z b := fun z hz ↦ by
    have h1 := minAmalDist_of_mem_left hXne a b M₁ M₂
      (Set.mem_union_right X (Set.mem_singleton a)) (Set.mem_union_left {a} hz)
    have h2 := minAmalDist_of_mem_right hXne ha hab hagree
      (Set.mem_union_left {b} hz) (Set.mem_union_right X (Set.mem_singleton b))
    have hm : minD ≤ M₂.d ⟨z, Set.mem_union_left {b} hz⟩
        ⟨b, Set.mem_union_right X (Set.mem_singleton b)⟩ := Finset.inf'_le (s := Xfin.attach) _
      (Finset.mem_attach Xfin ⟨z, (Set.Finite.mem_toFinset (Set.toFinite X)).mpr hz⟩)
    linarith [(h1.trans (hsep' z hz)).trans h2.symm, show γ ≤ 2 * minD from min_le_right _ _]
  have hcov_el : ∀ z : Z, z ∈ X ∨ z = a ∨ z = b := fun z ↦ by
    have hz : z ∈ X ∪ {a, b} := hcov.symm ▸ Set.mem_univ z
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hz; tauto
  let d₂ : MetricFun Z :=
    { d := fun x y ↦ if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then γ else rawD x y
      dist_self := fun x ↦ by
        split_ifs with h
        · rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> [exact absurd h hab; exact absurd h hab.symm]
        · exact minAmalDist_self hXne ha hab hcov hagree x
      eq_of_dist_eq_zero := fun {x y} h0 ↦ by
        split_ifs at h0 with h; · exact absurd h0 hγ_pos.ne'
        by_cases h1 : x ∈ X ∪ {a} ∧ y ∈ X ∪ {a}
        · exact congrArg Subtype.val (M₁.eq_of_dist_eq_zero
            ((minAmalDist_of_mem_left hXne a b M₁ M₂ h1.1 h1.2).symm.trans h0))
        by_cases h2 : x ∈ X ∪ {b} ∧ y ∈ X ∪ {b}
        · exact congrArg Subtype.val (M₂.eq_of_dist_eq_zero
            ((minAmalDist_of_mem_right hXne ha hab hagree h2.1 h2.2).symm.trans h0))
        rcases hcov_el x with hx | rfl | rfl <;> rcases hcov_el y with hy | rfl | rfl <;>
          first | rfl | (exfalso; simp_all)
      dist_comm := fun x y ↦ by
        split_ifs with h1 h2 <;>
          first | rfl | exact minAmalDist_comm hXne M₁ M₂ x y | (exfalso; tauto)
      dist_triangle := fun x y z ↦ by
        have htri := minAmalDist_triangle hXne ha hb hab hcov hagree x y z
        have hnn := minAmalDist_nonneg hXne a b M₁ M₂; have hcomm := minAmalDist_comm hXne M₁ M₂
        have hba : rawD b a = 0 := (hcomm b a).trans hraw_ab
        by_cases hxz : (x = a ∧ z = b) ∨ (x = b ∧ z = a) <;>
          by_cases hxy : (x = a ∧ y = b) ∨ (x = b ∧ y = a) <;>
          by_cases hyz : (y = a ∧ z = b) ∨ (y = b ∧ z = a) <;>
          simp only [hxz, hxy, hyz, ↓reduceIte] <;> try linarith [hnn x y, hnn y z]
        · have hyX : y ∈ X := by
            rcases hcov_el y with hy | rfl | rfl <;> first | exact hy | (exfalso; tauto)
          rcases hxz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            [exact hγ_le y hyX; linarith [hγ_le y hyX, hcomm z y, hcomm y x]]
        · have hxz_eq : x = z := by
            rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hyz with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
              first | rfl | exact absurd h hab | exact absurd h.symm hab
          rw [hxz_eq, show rawD z z = 0 from minAmalDist_self hXne ha hab hcov hagree z]; linarith
        · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith [htri, hraw_ab, hba]
        · rcases hyz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith [htri, hraw_ab, hba] }
  refine ⟨d₂, fun {u v} hu hv ↦ ?_, fun {u v} hu hv ↦ ?_, ?_⟩
  · have hbm : b ∉ X ∪ {a} := by rintro (h | h) <;> [exact hb h; exact hab h.symm]
    dsimp only [d₂]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by rintro (⟨_, rfl⟩ | ⟨rfl, _⟩) <;> tauto)]
    exact minAmalDist_of_mem_left hXne a b M₁ M₂ hu hv
  · have ham : a ∉ X ∪ {b} := by rintro (h | h) <;> [exact ha h; exact hab h]
    dsimp only [d₂]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by rintro (⟨rfl, _⟩ | ⟨_, rfl⟩) <;> tauto)]
    exact minAmalDist_of_mem_right hXne ha hab hagree hu hv
  · change (if (a = a ∧ b = b) ∨ (a = b ∧ b = a) then γ else rawD a b) < Bnd
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl ⟨rfl, rfl⟩) h]
    exact lt_of_le_of_lt (min_le_left _ _) hδ₀_lt

private lemma exists_perturbed_point_away {A : Type*} [Finite A] (i : A → CompleteUrysohn)
    (z : CompleteUrysohn) {τ : ℝ} (hτ : 0 < τ) :
    ∃ (w : CompleteUrysohn) (σ : ℝ), 0 ≤ σ ∧ σ < τ ∧
      (∀ a : A, w ≠ i a) ∧ dist w z < τ ∧ ∀ a : A, dist (i a) w = dist (i a) z + σ := by
  classical
  have : Fintype A := Fintype.ofFinite A; let imgA : Finset CompleteUrysohn := Finset.univ.image i
  by_cases hz_mem : z ∈ imgA
  · obtain ⟨w, hw⟩ := CompleteUrysohn.exists_onePoint_ext imgA (fun s ↦ dist s.1 z + τ / 2)
      ⟨fun s ↦ by linarith [dist_nonneg (x := s.1) (y := z)], fun s₁ s₂ ↦
        ⟨by rw [Subtype.dist_eq, abs_le]; constructor <;>
            linarith [dist_triangle s₁.1 s₂.1 z, dist_triangle s₂.1 s₁.1 z, dist_comm s₂.1 s₁.1],
         by rw [Subtype.dist_eq]; linarith [dist_triangle s₁.1 z s₂.1, dist_comm z s₂.1]⟩⟩
    refine ⟨w, τ / 2, by positivity, by linarith, fun a hwa ↦ ?_, ?_, fun a ↦ ?_⟩
    · have hw0 := hw ⟨i a, Finset.mem_image_of_mem i (Finset.mem_univ a)⟩
      change dist w (i a) = dist (i a) z + τ / 2 at hw0
      rw [← hwa, dist_self] at hw0; linarith [dist_nonneg (x := w) (y := z)]
    · have hwz := hw ⟨z, hz_mem⟩; rw [dist_self, zero_add] at hwz; linarith
    · rw [dist_comm (i a) w]; exact hw ⟨i a, Finset.mem_image_of_mem i (Finset.mem_univ a)⟩
  · exact ⟨z, 0, le_rfl, hτ, fun a hwa ↦ hz_mem (hwa ▸ Finset.mem_image_of_mem i
      (Finset.mem_univ a)), by rw [dist_self]; exact hτ, fun _ ↦ by simp⟩

private lemma abs_dist_add_lt_of_close {x y z : CompleteUrysohn} {d₀ e₁ e₂ : ℝ}
    (h1 : dist x y < e₁) (h2 : |dist y z - d₀| ≤ e₂) : |dist x z - d₀| < e₁ + e₂ := by
  have hsub := abs_dist_sub_le x y z; have htri := abs_add_le (dist x z - dist y z) (dist y z - d₀)
  rw [sub_add_sub_cancel] at htri; linarith

private lemma exists_rat_stage0 {U : CompleteUrysohn →
    CompleteUrysohn} (hU_lip : IsLipschitzRetraction U)
    {m : ℕ} (hU : HasApproxRatExtAt U (1 / ((m : ℝ) + 1))) (B : Type) [MetricSpace B] [Finite B]
    (A : Set B) (b : B) (hb : b ∉ A) (hB : A ∪ {b} = Set.univ) (r' : B → B) (p' : B → ℝ)
    (hrp : IsRetractionTriple r' p') (hA : ∀ a ∈ A, r' a ∈ A) (i : A → CompleteUrysohn)
    (hi : Isometry i) (hcomm : ∀ a : A, U (i a) = i ⟨r' a.1, hA a.1 a.2⟩)
    (hdist : ∀ a : A, retractDist U (i a) = p' a.1) :
    let η : ℝ := 1 / (6 * ((m : ℝ) + 1))
    ∃ j : B → RationalUrysohn,
      (∀ x y : B, dist x y ≤ dist (j x) (j y) ∧ dist (j x) (j y) ≤ dist x y + η) ∧
      (∀ a : A, dist (i a) (coeRat (j a.1)) < 14 * η) ∧
      (∀ x : B, dist (U (coeRat (j x))) (coeRat (j (r' x))) < 30 * η) ∧
      (∀ x : B, |retractDist U (coeRat (j x)) - p' x| < 19 * η) :=
  exists_rat_approx_extension_step hU_lip hU B (MetricFun.ofMetricSpace B) r' p'
    (MetricFun.isTriple_ofMetricSpace_iff.mpr hrp) A b hb hB hA i
    (fun _ _ ↦ by rw [hi.dist_eq, Subtype.dist_eq, MetricFun.ofMetricSpace_d])
    (fun a ↦ by rw [hcomm a, dist_self]; positivity)
    (fun a ↦ by rw [hdist a, sub_self, abs_zero]; positivity)

private lemma retract_ext_of_cauchy_limit {U : CompleteUrysohn → CompleteUrysohn}
    {B : Type*} [MetricSpace B] {A : Set B} {b : B}
    (hb : b ∉ A) (hB : A ∪ {b} = Set.univ) {r' : B → B} {p' : B → ℝ}
    (hrp : IsRetractionTriple r' p') (hA : ∀ a ∈ A, r' a ∈ A) {i : A → CompleteUrysohn}
    (hi : Isometry i) (hcomm : ∀ a : A, U (i a) = i ⟨r' a.1, hA a.1 a.2⟩)
    (hdist : ∀ a : A, retractDist U (i a) = p' a.1) {z_lim : CompleteUrysohn}
    (hz_fix : U z_lim = z_lim) (hrb : r' b = b)
    (hz_dist_a : ∀ a : A, dist (i a) z_lim = dist a.1 b) :
    ∃ i' : B → CompleteUrysohn, Isometry i' ∧ (∀ a : A, i' a.1 = i a) ∧
      (∀ x : B, U (i' x) = i' (r' x)) ∧ (∀ x : B, retractDist U (i' x) = p' x) := by
  classical
  have hpb0 : p' b = 0 := (hrp.p_eq_zero_iff b).mpr hrb
  let i' : B → CompleteUrysohn := fun x ↦ if hx : x ∈ A then i ⟨x, hx⟩ else z_lim
  have hi'_A : ∀ a : A, i' a.1 = i a := fun a ↦ by simp [i', a.2]
  have hi'_b : i' b = z_lim := by simp [i', hb]
  refine ⟨i', isometry_iff_dist_eq.mpr fun x y ↦ ?_, hi'_A, fun x ↦ ?_, fun x ↦ ?_⟩
  · rcases (hB.symm ▸ Set.mem_univ x : x ∈ A ∪ {b}) with hxA | hxb <;>
      rcases (hB.symm ▸ Set.mem_univ y : y ∈ A ∪ {b}) with hyA | hyb
    · rw [hi'_A ⟨x, hxA⟩, hi'_A ⟨y, hyA⟩, hi.dist_eq]; rfl
    · rw [Set.mem_singleton_iff.mp hyb, hi'_A ⟨x, hxA⟩, hi'_b]; exact hz_dist_a ⟨x, hxA⟩
    · rw [Set.mem_singleton_iff.mp hxb, hi'_b, hi'_A ⟨y, hyA⟩,
        dist_comm z_lim (i ⟨y, hyA⟩), hz_dist_a ⟨y, hyA⟩, dist_comm y b]
    · rw [Set.mem_singleton_iff.mp hxb, Set.mem_singleton_iff.mp hyb, dist_self, dist_self]
  · rcases (hB.symm ▸ Set.mem_univ x : x ∈ A ∪ {b}) with hxA | hxb <;>
      [rw [hi'_A ⟨x, hxA⟩, hi'_A ⟨r' x, hA x hxA⟩, hcomm ⟨x, hxA⟩];
       rw [Set.mem_singleton_iff.mp hxb, hrb, hi'_b, hz_fix]]
  · rcases (hB.symm ▸ Set.mem_univ x : x ∈ A ∪ {b}) with hxA | hxb <;>
      [rw [hi'_A ⟨x, hxA⟩, hdist ⟨x, hxA⟩];
       rw [Set.mem_singleton_iff.mp hxb, hi'_b, hpb0, ← hz_fix, retractDist_apply_self]]

private lemma exists_extension_of_hasApproxRat_fixed {U : CompleteUrysohn → CompleteUrysohn}
    (hU_lip : IsLipschitzRetraction U) (hU : ∀ m : ℕ, HasApproxRatExtAt U (1 / ((m : ℝ) + 1)))
    (B : Type) [MetricSpace B] [Finite B] (A : Set B) (b : B) (hb : b ∉ A) (hB : A ∪ {b} = Set.univ)
    (r' : B → B) (p' : B → ℝ) (hrp : IsRetractionTriple r' p') (hA : ∀ a ∈ A, r' a ∈ A)
    (i : A → CompleteUrysohn) (hi : Isometry i) (hcomm : ∀ a : A, U (i a) = i ⟨r' a.1, hA a.1 a.2⟩)
    (hdist : ∀ a : A, retractDist U (i a) = p' a.1) (hAne : A.Nonempty) (hrb : r' b = b) :
    ∃ i' : B → CompleteUrysohn, Isometry i' ∧ (∀ a : A, i' a.1 = i a) ∧
      (∀ x : B, U (i' x) = i' (r' x)) ∧ (∀ x : B, retractDist U (i' x) = p' x) := by
  classical
  have : Fintype B := Fintype.ofFinite B; have hpb0 : p' b = 0 := (hrp.p_eq_zero_iff b).mpr hrb
  let δ : ℕ → ℝ := fun n ↦ (1 : ℝ) / (4 : ℝ) ^ n
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ by dsimp only [δ]; positivity
  have hδ_succ : ∀ n, δ (n + 1) = δ n / 4 := fun n ↦ by dsimp only [δ]; rw [pow_succ]; ring
  let Stage (n : ℕ) :=
    {z : CompleteUrysohn // U z = z ∧ ∀ a : A, |dist (i a) z - dist a.1 b| < δ n}
  have hinit : Nonempty (Stage 0) := by
    let η : ℝ := 1 / (6 * ((9 : ℕ) + 1 : ℝ))
    obtain ⟨j₀, hj₀_dist, hj₀_near, hj₀_comm, _⟩ :=
      exists_rat_stage0 hU_lip (hU 9) B A b hb hB r' p' hrp hA i hi hcomm hdist
    refine ⟨⟨U (coeRat (j₀ b)), hU_lip.idem _, fun a ↦ ?_⟩⟩
    have hdz : dist (U (coeRat (j₀ b))) (coeRat (j₀ b)) < 30 * η := by
      have hc := hj₀_comm b; rwa [hrb] at hc
    have hd := hj₀_dist a.1 b; rw [← dist_coeRat] at hd
    change dist a.1 b ≤ _ ∧ _ ≤ dist a.1 b + η at hd
    have hlt := abs_dist_four_lt_of_close (d₀ := dist a.1 b) (e₃ := η) (hj₀_near a) hdz
      (abs_le.mpr ⟨by linarith [hd.1, show (0 : ℝ) ≤ η by norm_num [η]], by linarith [hd.2]⟩)
    dsimp only [η] at hlt; rw [show δ 0 = 1 by simp [δ]]; linarith
  have hstep : ∀ (n : ℕ) (st : Stage n), ∃ st' : Stage (n + 1), dist st'.1 st.1 ≤ 2 * δ n := by
    intro n ⟨z, hz_fix, hz_err⟩
    by_cases hex : ∀ a : A, dist (i a) z = dist a.1 b
    · exact ⟨⟨z, hz_fix, fun a ↦ by rw [hex a, sub_self, abs_zero]; exact hδ_pos (n + 1)⟩,
        by rw [dist_self]; positivity⟩
    push Not at hex; obtain ⟨a_ex, ha_ex⟩ := hex
    have hAne_fin : (Finset.univ : Finset A).Nonempty := ⟨⟨_, hAne.some_mem⟩, Finset.mem_univ _⟩
    let gap := δ n - (Finset.univ : Finset A).sup' hAne_fin fun a ↦ |dist (i a) z - dist a.1 b|
    have hgap_pos : 0 < gap := sub_pos.mpr ((Finset.sup'_lt_iff hAne_fin).mpr fun a _ ↦ hz_err a)
    let m : ℕ := 8 * 4 ^ (n + 1); let η : ℝ := 1 / (6 * ((m : ℝ) + 1))
    have hη_pos : 0 < η := by dsimp only [η]; positivity
    have h48η : 48 * η < δ (n + 1) := by
      dsimp only [η, δ, m]; have hp : (0 : ℝ) < 4 ^ (n + 1) := by positivity
      rw [mul_one_div, div_lt_div_iff₀ (by positivity) hp]; push_cast; linarith
    let τ := min (min η (gap / 2)) (|dist (i a_ex) z - dist a_ex.1 b| / 2)
    have hτ_pos : 0 < τ := lt_min (lt_min hη_pos (by positivity))
      (div_pos (abs_pos.mpr (sub_ne_zero.mpr ha_ex)) (by norm_num))
    obtain ⟨w, σ, _, hσ_lt, hw_ne_i, hwz_lt, hw_dist⟩ := exists_perturbed_point_away i z hτ_pos
    let B' : Type := B ⊕ Unit; let Z_A : Set B' := Sum.inl '' A
    let aPt : B' := Sum.inl b; let bPt : B' := Sum.inr ()
    have haPt : aPt ∉ Z_A := fun ⟨_, hx, h⟩ ↦ hb (Sum.inl.inj h ▸ hx)
    have hbPt : bPt ∉ Z_A := (by simp [bPt, Z_A]); have habPt : aPt ≠ bPt := (by simp [aPt, bPt])
    have hcovB' : Z_A ∪ {aPt, bPt} = Set.univ := Set.eq_univ_iff_forall.mpr fun
      | .inl y => (hB.symm ▸ Set.mem_univ y : y ∈ A ∪ {b}).elim
          (fun h ↦ Or.inl ⟨y, h, rfl⟩) (fun h ↦ Or.inr (Or.inl (congrArg Sum.inl h)))
      | .inr _ => Or.inr (Or.inr rfl)
    have hZ_Ane : Z_A.Nonempty := ⟨Sum.inl hAne.some, ⟨hAne.some, hAne.some_mem, rfl⟩⟩
    let toL : (Z_A ∪ {aPt} : Set B') → B := fun | ⟨.inl y, _⟩ => y | ⟨.inr _, _⟩ => b
    have htoL_inj : Function.Injective toL := fun ⟨u, hu⟩ ⟨v, hv⟩ huv ↦ by
      rcases u with u | ⟨⟩ <;> rcases v with v | ⟨⟩ <;>
        first | exact Subtype.ext (congrArg Sum.inl huv) | rfl |
          (exfalso; rcases hu with ⟨_, _, h⟩ | h <;> rcases hv with ⟨_, _, h'⟩ | h' <;>
            simp [aPt] at h h')
    let M₁ : MetricFun (Z_A ∪ {aPt} : Set B') := inducedMF toL htoL_inj
    let toR : (Z_A ∪ {bPt} : Set B') → CompleteUrysohn := fun x ↦
      match x.1 with | Sum.inl y => if hy : y ∈ A then i ⟨y, hy⟩ else w | Sum.inr _ => w
    have htoR_A : ∀ {y : B} (hy : y ∈ A) (h : Sum.inl y ∈ Z_A ∪ {bPt}),
        toR ⟨Sum.inl y, h⟩ = i ⟨y, hy⟩ := fun hy _ ↦ by simp [toR, hy]
    have exA_inl : ∀ {y : B}, Sum.inl y ∈ Z_A ∪ {bPt} → y ∈ A := fun h ↦
      h.elim (fun ⟨_, hy, he⟩ ↦ Sum.inl.inj he ▸ hy) (by simp [bPt])
    have htoR_inj : Function.Injective toR := fun ⟨x1, hx⟩ ⟨x2, hy⟩ hxy ↦ by
      rcases x1 with x1 | ⟨⟩ <;> rcases x2 with x2 | ⟨⟩
      · rw [htoR_A (exA_inl hx) hx, htoR_A (exA_inl hy) hy] at hxy
        exact Subtype.ext (congrArg Sum.inl (congrArg Subtype.val (hi.injective hxy)))
      · rw [htoR_A (exA_inl hx) hx] at hxy; exact absurd hxy.symm (hw_ne_i _)
      · rw [htoR_A (exA_inl hy) hy] at hxy; exact absurd hxy (hw_ne_i _)
      · rfl
    let M₂ : MetricFun (Z_A ∪ {bPt} : Set B') := inducedMF toR htoR_inj
    have hagree : ∀ x (hx : x ∈ Z_A) y (hy : y ∈ Z_A),
        M₁.d ⟨x, Set.mem_union_left {aPt} hx⟩ ⟨y, Set.mem_union_left {aPt} hy⟩ =
          M₂.d ⟨x, Set.mem_union_left {bPt} hx⟩ ⟨y, Set.mem_union_left {bPt} hy⟩ := by
      rintro _ ⟨ax, hax, rfl⟩ _ ⟨ay, hay, rfl⟩
      dsimp only [M₁, M₂, inducedMF, toL]
      rw [htoR_A hax (Set.mem_union_left {bPt} ⟨ax, hax, rfl⟩),
        htoR_A hay (Set.mem_union_left {bPt} ⟨ay, hay, rfl⟩), hi.dist_eq]; rfl
    have hsep_ex : ∃ (u : B') (hu : u ∈ Z_A),
        M₁.d ⟨aPt, Set.mem_union_right Z_A (Set.mem_singleton aPt)⟩
          ⟨u, Set.mem_union_left {aPt} hu⟩ ≠ M₂.d ⟨u, Set.mem_union_left {bPt} hu⟩
            ⟨bPt, Set.mem_union_right Z_A (Set.mem_singleton bPt)⟩ := by
      refine ⟨Sum.inl a_ex.1, ⟨a_ex.1, a_ex.2, rfl⟩, fun h ↦ ?_⟩
      dsimp only [M₁, M₂, inducedMF, toL] at h
      rw [htoR_A a_ex.2 (Set.mem_union_left {bPt} ⟨a_ex.1, a_ex.2, rfl⟩), dist_comm b a_ex.1] at h
      have hsub := abs_dist_sub_le z w (i a_ex)
      rw [dist_comm z (i a_ex), dist_comm w (i a_ex), dist_comm z w, ← h] at hsub
      linarith [show τ ≤ |dist (i a_ex) z - dist a_ex.1 b| / 2 from min_le_right _ _,
        abs_pos.mpr (sub_ne_zero.mpr ha_ex)]
    let M_min := minAmalMetricFun hZ_Ane haPt hbPt habPt hcovB' M₁ M₂ hagree hsep_ex
    have hMmin_ab : M_min.d aPt bPt < δ n := by
      change minAmalDist hZ_Ane aPt bPt M₁ M₂ aPt bPt < δ n
      rw [minAmalDist_ab hZ_Ane haPt hbPt habPt M₁ M₂, Finset.sup'_lt_iff]; intro a _
      obtain ⟨y, hyA, hy_eq⟩ := (Set.Finite.mem_toFinset _).mp a.2
      have heL : (⟨a.1, Set.mem_union_left {aPt} ((Set.Finite.mem_toFinset _).mp a.2)⟩ :
          (Z_A ∪ {aPt} : Set B')) = ⟨.inl y, Set.mem_union_left {aPt} ⟨y, hyA, rfl⟩⟩ :=
        Subtype.ext hy_eq.symm
      have hym : Sum.inl y ∈ Z_A ∪ {bPt} := Set.mem_union_left {bPt} ⟨y, hyA, rfl⟩
      have heR : (⟨a.1, Set.mem_union_left {bPt} ((Set.Finite.mem_toFinset _).mp a.2)⟩ :
          (Z_A ∪ {bPt} : Set B')) = ⟨.inl y, hym⟩ := Subtype.ext hy_eq.symm
      dsimp only; rw [heL, heR]; change |dist b y - dist (toR ⟨.inl y, hym⟩) w| < δ n
      rw [htoR_A hyA hym, hw_dist ⟨y, hyA⟩, dist_comm b y]
      have herr := abs_le.mp (Finset.le_sup' (f := fun a : A ↦ |dist (i a) z - dist a.1 b|)
        (Finset.mem_univ ⟨y, hyA⟩))
      have hσ_le : σ ≤ gap / 2 := le_trans hσ_lt.le (le_trans (min_le_left _ _) (min_le_right _ _))
      rw [abs_lt]; exact ⟨by linarith, by linarith⟩
    have hMmin_sub1 : ∀ {u v : B'} (hu : u ∈ Z_A ∪ {aPt}) (hv : v ∈ Z_A ∪ {aPt}), M_min.d u v =
        M₁.d ⟨u, hu⟩ ⟨v, hv⟩ := fun hu hv ↦ minAmalDist_of_mem_left hZ_Ane aPt bPt M₁ M₂ hu hv
    have hMmin_sub2 : ∀ {u v : B'} (hu : u ∈ Z_A ∪ {bPt}) (hv : v ∈ Z_A ∪ {bPt}), M_min.d u v =
        M₂.d ⟨u, hu⟩ ⟨v, hv⟩ := fun hu hv ↦ minAmalDist_of_mem_right hZ_Ane haPt habPt hagree hu hv
    let r'' : B' → B' := Sum.map r' id; let p'' : B' → ℝ := Sum.elim p' (fun _ ↦ 0)
    let M_lift := liftTriple M_min r'' p''
    have htr_lift : M_lift.IsTriple r'' p'' := isTriple_liftTriple M_min
      (fun | .inl y => congrArg Sum.inl (hrp.r_idem y) | .inr _ => rfl)
      (fun | .inl y => hrp.p_nonneg y | .inr _ => le_rfl)
      (fun | .inl y => (hrp.p_eq_zero_iff y).trans ⟨congrArg Sum.inl, Sum.inl.inj⟩
           | .inr _ => by simp [r'', p''])
      (fun | .inl y => by
             have mem1 : ∀ u : B, Sum.inl u ∈ Z_A ∪ {aPt} := fun u ↦ (hB.symm ▸ Set.mem_univ u :
               u ∈ A ∪ {b}).elim (fun h ↦ Set.mem_union_left _ ⟨u, h, rfl⟩)
                 (fun h ↦ Set.mem_union_right _ (congrArg Sum.inl (by simpa using h)))
             change M_min.d (Sum.inl y) (Sum.inl (r' y)) ≤ 2 * p' y
             rw [hMmin_sub1 (mem1 y) (mem1 (r' y))]; exact hrp.dist_r_le_two_mul_p y
           | .inr _ => by change M_min.d bPt bPt ≤ 2 * 0; rw [M_min.dist_self, mul_zero])
    have hr''_Z2 : ∀ {u : B'}, u ∈ Z_A ∪ {bPt} → r'' u ∈ Z_A ∪ {bPt} := fun hu ↦ hu.elim
      (fun ⟨a, ha, h⟩ ↦ h ▸ Set.mem_union_left _ ⟨r' a, hA a ha, rfl⟩)
      (fun hub ↦ by rw [Set.mem_singleton_iff.mp hub]; exact Set.mem_union_right _ rfl)
    have hz_ret0 : retractDist U z = 0 := by rw [← hz_fix]; exact retractDist_apply_self U z
    have hp''_toR : ∀ {x : B'} (hx : x ∈ Z_A ∪ {bPt}),
        |p'' x - retractDist U (toR ⟨x, hx⟩)| ≤ τ := by
      rintro (y | ⟨⟩) hx
      · change |p' y - retractDist U (toR ⟨Sum.inl y, hx⟩)| ≤ τ
        rw [htoR_A (exA_inl hx) hx, hdist ⟨y, exA_inl hx⟩, sub_self, abs_zero]; exact hτ_pos.le
      · have h3 := abs_retractDist_sub_le U w z; rw [hz_ret0, sub_zero] at h3
        change |0 - retractDist U w| ≤ τ; rw [zero_sub, abs_neg]
        linarith [abs_nonneg (retractDist U w), retractDist_nonneg U w]
    have htoR_r : ∀ {x : B'} (hx : x ∈ Z_A ∪ {bPt}),
        dist (toR ⟨r'' x, hr''_Z2 hx⟩) (U (toR ⟨x, hx⟩)) ≤ 2 * τ := by
      rintro (y | ⟨⟩) hx
      · have hyA := exA_inl hx
        change dist (toR ⟨Sum.inl (r' y), hr''_Z2 hx⟩) (U (toR ⟨Sum.inl y, hx⟩)) ≤ 2 * τ
        rw [htoR_A (hA y hyA) (hr''_Z2 hx), htoR_A hyA hx, hcomm ⟨y, hyA⟩, dist_self]; positivity
      · have h2 := hU_lip.dist_le z w; rw [hz_fix, dist_comm z w] at h2
        change dist w (U w) ≤ 2 * τ; linarith [dist_triangle w z (U w), hwz_lt]
    have hMlift_Z2 : ∀ {u v : B'} (hu : u ∈ Z_A ∪ {bPt}) (hv : v ∈ Z_A ∪ {bPt}),
        M_lift.d u v = M₂.d ⟨u, hu⟩ ⟨v, hv⟩ := fun hu hv ↦ by
      rw [← hMmin_sub2 hu hv]
      have hsub_r : ∀ {ax : B} (hax : ax ∈ A),
          dist (i ⟨r' ax, hA ax hax⟩) w ≤ dist (i ⟨ax, hax⟩) w := fun hax ↦ by
        rw [hw_dist ⟨r' _, hA _ hax⟩, hw_dist ⟨_, hax⟩, ← hcomm ⟨_, hax⟩]
        have hlip := hU_lip.dist_le (i ⟨_, hax⟩) z; rw [hz_fix] at hlip; linarith
      have hsub_p : ∀ {ax : B} (hax : ax ∈ A), |p' ax| ≤ dist (i ⟨ax, hax⟩) w := fun hax ↦ by
        rw [abs_of_nonneg (hrp.p_nonneg _), hw_dist ⟨_, hax⟩]
        have h1 := abs_retractDist_sub_le U (i ⟨_, hax⟩) z
        rw [hz_ret0, hdist ⟨_, hax⟩, sub_zero, abs_of_nonneg (hrp.p_nonneg _)] at h1; linarith
      have htoR_step : ∀ {t : B'}, t ∈ Z_A ∪ {bPt} → (∃ ax ∈ A, t = Sum.inl ax) ∨ t = bPt :=
        fun ht ↦ ht.elim (fun ⟨ax, hax, h⟩ ↦ Or.inl ⟨ax, hax, h.symm⟩)
          (fun h ↦ Or.inr (Set.mem_singleton_iff.mp h))
      refine liftTriple_eq_of_subset (fun x hx y hy ↦ ?_) (fun x hx y hy ↦ ?_) hu hv
      · rw [hMmin_sub2 (hr''_Z2 hx) (hr''_Z2 hy), hMmin_sub2 hx hy]
        rcases htoR_step hx with ⟨ax, hax, rfl⟩ | rfl <;>
          rcases htoR_step hy with ⟨ay, hay, rfl⟩ | rfl
        · change dist (toR ⟨.inl (r' ax), hr''_Z2 hx⟩) (toR ⟨.inl (r' ay), hr''_Z2 hy⟩) ≤
            dist (toR ⟨.inl ax, hx⟩) (toR ⟨.inl ay, hy⟩)
          rw [htoR_A (hA ax hax) (hr''_Z2 hx), htoR_A (hA ay hay) (hr''_Z2 hy), htoR_A hax hx,
            htoR_A hay hy, hi.dist_eq, hi.dist_eq, Subtype.dist_eq, Subtype.dist_eq]
          simpa using hrp.r_lipschitz.dist_le_mul ax ay
        · change dist (toR ⟨.inl (r' ax), hr''_Z2 hx⟩) w ≤ dist (toR ⟨.inl ax, hx⟩) w
          rw [htoR_A (hA ax hax) (hr''_Z2 hx), htoR_A hax hx]; exact hsub_r hax
        · change dist w (toR ⟨.inl (r' ay), hr''_Z2 hy⟩) ≤ dist w (toR ⟨.inl ay, hy⟩)
          rw [htoR_A (hA ay hay) (hr''_Z2 hy), htoR_A hay hy, dist_comm w _, dist_comm w _]
          exact hsub_r hay
        · simp [M₂.dist_self]
      · rw [hMmin_sub2 hx hy]
        rcases htoR_step hx with ⟨ax, hax, rfl⟩ | rfl <;>
          rcases htoR_step hy with ⟨ay, hay, rfl⟩ | rfl
        · change |p' ax - p' ay| ≤ dist (toR ⟨.inl ax, hx⟩) (toR ⟨.inl ay, hy⟩)
          rw [htoR_A hax hx, htoR_A hay hy, hi.dist_eq, Subtype.dist_eq]
          simpa [Real.dist_eq] using hrp.p_lipschitz.dist_le_mul ax ay
        · change |p' ax - 0| ≤ dist (toR ⟨.inl ax, hx⟩) w
          rw [sub_zero, htoR_A hax hx]; exact hsub_p hax
        · change |0 - p' ay| ≤ dist w (toR ⟨.inl ay, hy⟩)
          rw [zero_sub, abs_neg, htoR_A hay hy, dist_comm w _]; exact hsub_p hay
        · rw [M₂.dist_self]; exact le_of_eq (by simp [p''])
    have hr''_Z1 : ∀ {u : B'}, u ∈ Z_A ∪ {aPt} → r'' u ∈ Z_A ∪ {aPt} := fun hu ↦ hu.elim
      (fun ⟨a, ha, h⟩ ↦ h ▸ Set.mem_union_left _ ⟨r' a, hA a ha, rfl⟩) (fun hua ↦ by
        rw [Set.mem_singleton_iff.mp hua]; change Sum.inl (r' b) ∈ _
        rw [hrb]; exact Set.mem_union_right Z_A (Set.mem_singleton aPt))
    have hMlift_Z1 : ∀ {u v : B'} (hu : u ∈ Z_A ∪ {aPt}) (hv : v ∈ Z_A ∪ {aPt}),
        M_lift.d u v = M₁.d ⟨u, hu⟩ ⟨v, hv⟩ := fun hu hv ↦ by
      rw [← hMmin_sub1 hu hv]
      exact liftTriple_eq_of_pullback (MetricFun.isTriple_ofMetricSpace_iff.mpr hrp) toL
        (fun hu' hv' ↦ by rw [hMmin_sub1 hu' hv']; rfl) hr''_Z1
        (fun ht ↦ by rcases ht with ⟨_, _, h⟩ | h <;> [cases h; cases h] <;> rfl)
        (fun ht ↦ by rcases ht with ⟨_, _, h⟩ | h <;> [cases h; cases h] <;> rfl) hu hv
    let S_sub : Set B' := Z_A ∪ {bPt}
    have hS_cov : S_sub ∪ {aPt} = Set.univ := Set.ext fun u ↦ by
      have hu := Set.eq_univ_iff_forall.mp hcovB' u
      simpa [S_sub, Set.mem_insert_iff, or_assoc, or_comm, or_left_comm] using hu
    have hb_not_S : aPt ∉ S_sub := by rintro (h1 | h2) <;> [exact haPt h1; exact habPt h2]
    have hτ_le_η : τ ≤ η := (min_le_left _ _).trans (min_le_left _ _)
    obtain ⟨j_tot, hj_tot_dist, hj_tot_near, hj_tot_comm, _⟩ := exists_rat_approx_extension_step
      hU_lip (hU m) B' M_lift r'' p'' htr_lift S_sub aPt hb_not_S hS_cov (fun z hz ↦ hr''_Z2 hz)
      toR (fun u v ↦ by rw [hMlift_Z2 u.2 v.2]; rfl)
      (fun u ↦ by rw [dist_comm]; exact (htoR_r u.2).trans (by linarith [hτ_le_η]))
      (fun u ↦ by rw [abs_sub_comm]; exact (hp''_toR u.2).trans (by linarith [hτ_le_η, hτ_pos]))
    let z' := U (coeRat (j_tot aPt))
    have hdz'_b : dist z' (coeRat (j_tot aPt)) < 30 * η := by
      have hc := hj_tot_comm aPt; rwa [show r'' aPt = aPt from congrArg Sum.inl hrb] at hc
    have hdz_w : dist w (coeRat (j_tot bPt)) < 14 * η :=
      hj_tot_near ⟨bPt, Set.mem_union_right Z_A (Set.mem_singleton bPt)⟩
    have hdist_z'z : dist z' z ≤ 2 * δ n := by
      have hMlift_ab : M_lift.d aPt bPt = M_min.d aPt bPt := by
        simp [M_lift, liftTriple, r'', p'', aPt, bPt, hrb, hpb0, M_min.dist_nonneg]
      have hdb : dist (coeRat (j_tot aPt)) (coeRat (j_tot bPt)) ≤ M_lift.d aPt bPt + η := by
        rw [dist_coeRat]; exact (hj_tot_dist aPt bPt).2
      have h2 := dist_triangle (coeRat (j_tot bPt)) w z; rw [dist_comm (coeRat (j_tot bPt)) w] at h2
      linarith [dist_triangle z' (coeRat (j_tot aPt)) (coeRat (j_tot bPt)),
        dist_triangle z' (coeRat (j_tot bPt)) z, hδ_succ n]
    refine ⟨⟨z', hU_lip.idem _, fun a ↦ ?_⟩, hdist_z'z⟩
    let ua : S_sub := ⟨Sum.inl a.1, Set.mem_union_left {bPt} ⟨a.1, a.2, rfl⟩⟩
    have hia_j' : dist (i a) (coeRat (j_tot (Sum.inl a.1))) < 14 * η := by
      have h1 := hj_tot_near ua; rwa [htoR_A a.2 ua.2] at h1
    have hda := hj_tot_dist (Sum.inl a.1) aPt
    rw [← dist_coeRat, hMlift_Z1 (Set.mem_union_left {aPt} ⟨a.1, a.2, rfl⟩)
      (Set.mem_union_right Z_A (Set.mem_singleton aPt))] at hda
    change dist a.1 b ≤ _ ∧ _ ≤ dist a.1 b + η at hda
    have hlt := abs_dist_four_lt_of_close (d₀ := dist a.1 b) (e₃ := η) hia_j' hdz'_b
      (abs_le.mpr ⟨by linarith [hda.1, hη_pos], by linarith [hda.2]⟩)
    linarith [hlt, h48η, hη_pos]
  obtain ⟨st₀⟩ := hinit; let chain : (n : ℕ) → Stage n := Nat.rec st₀ fun n st ↦ (hstep n st).choose
  have hcauchy : CauchySeq (fun n ↦ (chain n).1) :=
    cauchySeq_of_le_geometric (1 / 4) 2 (by norm_num) fun n ↦ by
      have hle := (hstep n (chain n)).choose_spec
      change dist (chain (n + 1)).1 (chain n).1 ≤ 2 * δ n at hle
      rw [dist_comm] at hle; simpa [δ, one_div, inv_pow] using hle
  obtain ⟨z_lim, hz_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hz_fix : U z_lim = z_lim := tendsto_nhds_unique ((tendsto_retract_props_of_tendsto hU_lip
    hz_lim).1.congr (fun n ↦ (chain n).2.1)) hz_lim
  have hz_dist_a : ∀ a : A, dist (i a) z_lim = dist a.1 b := fun a ↦ tendsto_nhds_unique
    (tendsto_const_nhds.dist hz_lim) (tendsto_const_nhds.congr_dist (squeeze_zero (g := δ)
      (fun _ ↦ dist_nonneg)
      (fun n ↦ by rw [Real.dist_eq, abs_sub_comm]; exact ((chain n).2.2 a).le)
      (by simpa [δ, one_div, inv_pow] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num))))
  exact retract_ext_of_cauchy_limit hb hB hrp hA hi hcomm hdist hz_fix hrb hz_dist_a

private lemma exists_extension_of_hasApproxRat_nonfixed {U : CompleteUrysohn → CompleteUrysohn}
    (hU_lip : IsLipschitzRetraction U) (hU : ∀ m : ℕ, HasApproxRatExtAt U (1 / ((m : ℝ) + 1)))
    (B : Type) [MetricSpace B] [Finite B] (A : Set B) (b : B) (hb : b ∉ A) (hB : A ∪ {b} = Set.univ)
    (r' : B → B) (p' : B → ℝ) (hrp : IsRetractionTriple r' p') (hA : ∀ a ∈ A, r' a ∈ A)
    (i : A → CompleteUrysohn) (hi : Isometry i) (hcomm : ∀ a : A, U (i a) = i ⟨r' a.1, hA a.1 a.2⟩)
    (hdist : ∀ a : A, retractDist U (i a) = p' a.1) (hAne : A.Nonempty) (hrb_ne : r' b ≠ b) :
    ∃ i' : B → CompleteUrysohn, Isometry i' ∧ (∀ a : A, i' a.1 = i a) ∧
      (∀ x : B, U (i' x) = i' (r' x)) ∧ (∀ x : B, retractDist U (i' x) = p' x) := by
  classical
  have : Fintype B := Fintype.ofFinite B
  have hB_mem : ∀ {x : B}, x ∉ A → x = b := fun hx ↦ Set.mem_singleton_iff.mp
    ((Set.mem_or_mem_of_mem_union (hB.symm ▸ Set.mem_univ _)).resolve_left hx)
  have hr_memA : ∀ x : B, r' x ∈ A := fun x ↦ (hB.symm ▸ Set.mem_univ (r' x) :
    r' x ∈ A ∪ {b}).resolve_right fun hxb ↦ absurd (by
      have hx := Set.mem_singleton_iff.mp hxb; rw [← hx, hrp.r_idem x, hx]) hrb_ne
  let mIdx : ℕ → ℕ := fun n ↦ 2 * 4 ^ (n + 1) - 1
  have hm_cast : ∀ k : ℕ, (mIdx k : ℝ) + 1 = 2 * (4 : ℝ) ^ (k + 1) := fun k ↦ by
    have : 1 ≤ 4 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
    exact_mod_cast (by dsimp only [mIdx]; omega : mIdx k + 1 = 2 * 4 ^ (k + 1))
  let η : ℕ → ℝ := fun n ↦ 1 / (6 * ((mIdx n : ℝ) + 1))
  have hη_pos : ∀ n, 0 < η n := fun n ↦ by dsimp only [η]; positivity
  have hη_succ : ∀ n, η (n + 1) ≤ η n / 4 := fun n ↦ le_of_eq <| by
    dsimp only [η]; rw [hm_cast (n + 1), hm_cast n, pow_succ (4 : ℝ) (n + 1)]; ring
  let Stage (n : ℕ) := {j : B → RationalUrysohn //
    (∀ x y : B, dist x y ≤ dist (j x) (j y) ∧ dist (j x) (j y) ≤ dist x y + η n) ∧
    (∀ a : A, dist (i a) (coeRat (j a.1)) < 14 * η n) ∧
    (∀ x : B, dist (U (coeRat (j x))) (coeRat (j (r' x))) < 30 * η n) ∧
    (∀ x : B, |retractDist U (coeRat (j x)) - p' x| < 19 * η n)}
  have hinit : Nonempty (Stage 0) := ⟨⟨_, (exists_rat_stage0 hU_lip (hU (mIdx 0)) B A b hb hB r' p'
    hrp hA i hi hcomm hdist).choose_spec⟩⟩
  have hstep : ∀ (n : ℕ) (st : Stage n), ∃ st' : Stage (n + 1), ∀ x : B,
      dist (coeRat (st'.1 x)) (coeRat (st.1 x)) ≤ 107 * η n := by
    intro n ⟨j, hj_d, hj_n, hj_c, hj_p⟩
    let η₀ := η n; let η₁ := η (n + 1); have hη₀ := hη_pos n; have hη₁ := hη_pos (n + 1)
    let S₁ : Finset CompleteUrysohn := Finset.univ.image (fun a : A ↦ i a) ∪
      Finset.univ.image (fun x : B ↦ U (coeRat (j x)))
    have hi_mem : ∀ a : A, i a ∈ S₁ :=
      fun a ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
    have hS₁_inv : ∀ s ∈ S₁, U s ∈ S₁ := fun s hs ↦ by
      rcases Finset.mem_union.mp hs with hsA | hsU
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hsA; rw [hcomm a]; exact hi_mem _
      · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hsU; rw [hU_lip.idem]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
    have : Nonempty S₁ := ⟨⟨i ⟨hAne.some, hAne.some_mem⟩, hi_mem _⟩⟩
    let b_old := coeRat (j b)
    let K := mkMaxAmalSum hAne hb hB (fun a : A ↦ (⟨i a, hi_mem a⟩ : {s // s ∈ S₁}))
      (isometry_iff_dist_eq.mpr fun a₁ a₂ ↦ hi.dist_eq a₁ a₂)
    let CZ : Set (Unit ⊕ S₁) := Set.range Sum.inr; let bPt₁ : Unit ⊕ S₁ := Sum.inl ()
    let R_X₁ : CZ → CZ := fun u ↦ K.equivC ⟨U (K.equivC.symm u).1, hS₁_inv _ (K.equivC.symm u).2⟩
    let P_X₁ : CZ → ℝ := fun u ↦ retractDist U (K.equivC.symm u).1
    let r_B₁ : K.BZ → K.BZ := fun u ↦ K.equivB (r' (K.equivB.symm u))
    let p_B₁ : K.BZ → ℝ := fun u ↦ p' (K.equivB.symm u)
    have hagree_R₁ : ∀ z (hzX : z ∈ CZ) (hzB : z ∈ K.BZ),
        (R_X₁ ⟨z, hzX⟩).1 = (r_B₁ ⟨z, hzB⟩).1 := fun z hzX hzB ↦ by
      obtain ⟨a, _, hX, hB'⟩ := K.pt_inter hzX hzB; rw [hX, hB']
      simp only [R_X₁, r_B₁, Equiv.symm_apply_apply, K.equivB_eq, K.toB_A (hA a.1 a.2),
        K.equivC_eq]; exact congrArg Sum.inr (Subtype.ext (hcomm a))
    have hagree_P₁ : ∀ z (hzX : z ∈ CZ) (hzB : z ∈ K.BZ), P_X₁ ⟨z, hzX⟩ = p_B₁ ⟨z, hzB⟩ :=
      fun z hzX hzB ↦ by
        obtain ⟨a, _, hX, hB'⟩ := K.pt_inter hzX hzB; simp [P_X₁, p_B₁, hX, hB', hdist a]
    let R₁ := maxAmalR K.hcov R_X₁ r_B₁; let P₁ := maxAmalP K.hcov P_X₁ p_B₁
    have htr_g₁ : K.M.IsTriple R₁ P₁ := K.M_isTriple_maxAmal (isTriple_pullbackMF K.equivC
      ((isRetractionTriple_retractDist hU_lip.1 hU_lip.2).restrict hS₁_inv))
      (isTriple_pullbackMF K.equivB hrp) hagree_R₁ hagree_P₁
    have hR₁_X : ∀ u : CZ, R₁ u.1 = (R_X₁ u).1 := fun u ↦ maxAmalR_of_mem_left K.hcov R_X₁ r_B₁ u.2
    have hP₁_X : ∀ u : CZ, P₁ u.1 = P_X₁ u := fun u ↦ maxAmalP_of_mem_left K.hcov P_X₁ p_B₁ u.2
    have hR₁_toB : ∀ x : B, R₁ (K.toB x) = K.toB (r' x) := fun x ↦ by
      dsimp only [R₁]; rw [← K.equivB_eq x, maxAmalR_of_mem_right K.hcov hagree_R₁ (K.equivB x).2]
      dsimp only [r_B₁]; rw [Equiv.symm_apply_apply, K.equivB_eq]
    have hP₁_toB : ∀ x : B, P₁ (K.toB x) = p' x := fun x ↦ by
      dsimp only [P₁]; rw [← K.equivB_eq x, maxAmalP_of_mem_right K.hcov hagree_P₁ (K.equivB x).2]
      simp [p_B₁]
    have hbold_close : ∀ s : S₁, |K.M.d bPt₁ (Sum.inr s) - dist s.1 b_old| < 103 * η₀ := by
      have hg₁_a : ∀ a : A, K.M.d bPt₁ (Sum.inr ⟨i a, hi_mem a⟩) = dist b a.1 :=
        fun a ↦ by rw [show bPt₁ = K.toB b from K.toB_b.symm, ← K.toB_A a.2, K.M_B_eq]
      have h_i_bold : ∀ a : A, |dist (i a) b_old - dist a.1 b| < 15 * η₀ := fun a ↦ by
        have h := hj_d a.1 b; rw [← dist_coeRat] at h
        simpa only [show (15 : ℝ) * η₀ = 14 * η₀ + η₀ by ring] using
          abs_dist_add_lt_of_close (hj_n a) (abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩)
      intro s; rcases Finset.mem_union.mp s.2 with hsA | hsU
      · obtain ⟨a, _, hsa⟩ := Finset.mem_image.mp hsA
        rw [show s = ⟨i a, hi_mem a⟩ from Subtype.ext hsa.symm, hg₁_a a, dist_comm b a.1,
          abs_sub_comm]; exact lt_trans (h_i_bold a) (by linarith [hη₀])
      · obtain ⟨x, _, hsx⟩ := Finset.mem_image.mp hsU; let a_x : A := ⟨r' x, hr_memA x⟩
        have hdist_s_ax : dist s.1 (i a_x) < 44 * η₀ := by
          rw [← hsx]; linarith [dist_triangle (U (coeRat (j x))) (coeRat (j (r' x))) (i a_x),
            hj_n a_x, dist_comm (i a_x) (coeRat (j (r' x))), hj_c x]
        have hupper := K.M.dist_triangle bPt₁ (Sum.inr ⟨i a_x, hi_mem a_x⟩) (Sum.inr s)
        rw [hg₁_a a_x, K.M_C_eq, Subtype.dist_eq] at hupper
        obtain ⟨a_m, hg₁_zm⟩ := K.M_cross s
        change K.M.d bPt₁ (Sum.inr s) = dist b a_m.1 + dist (i a_m) s.1 at hg₁_zm
        have hm := abs_lt.mp (h_i_bold a_m); have hax := abs_lt.mp (h_i_bold a_x)
        exact abs_lt.mpr
          ⟨by linarith [dist_triangle s.1 (i a_m) b_old, dist_comm s.1 (i a_m), dist_comm a_m.1 b],
           by linarith [dist_triangle (i a_x) s.1 b_old, dist_comm a_x.1 b, dist_comm (i a_x) s.1]⟩
    have hstep_A : ∀ {j' : B → RationalUrysohn},
        (∀ a : A, dist (i a) (coeRat (j' a.1)) < 14 * η₁) → ∀ {x : B}, x ∈ A →
        dist (coeRat (j' x)) (coeRat (j x)) ≤ 107 * η₀ := fun {j'} hj'_A {x} hx ↦ by
      have ht := dist_triangle (coeRat (j' x)) (i ⟨x, hx⟩) (coeRat (j x))
      have h1 := hj'_A ⟨x, hx⟩; rw [dist_comm (coeRat (j' x)) (i ⟨x, hx⟩)] at ht
      linarith [hj_n ⟨x, hx⟩, hη_succ n]
    by_cases hbold_mem : b_old ∈ S₁
    · let s_b : S₁ := ⟨b_old, hbold_mem⟩
      have hX₁_r : ∀ z ∈ CZ, R₁ z ∈ CZ := fun z hz ↦ by rw [hR₁_X ⟨z, hz⟩]; exact (R_X₁ ⟨z, hz⟩).2
      let psi₁ : CZ → CompleteUrysohn := fun u ↦ (K.equivC.symm u).1
      obtain ⟨j_tot, hj_tot_d, hj_tot_n, hj_tot_c, hj_tot_p⟩ := exists_rat_approx_extension_step
        hU_lip (hU (mIdx (n + 1))) (Unit ⊕ S₁) K.M R₁ P₁ htr_g₁ CZ bPt₁ K.hb_not_CZ
        (by ext (⟨⟩ | s) <;> simp [CZ, bPt₁]) hX₁_r psi₁ (fun u v ↦ by rw [K.M_left u.2 v.2]; rfl)
        (fun u ↦ by
          rw [show (⟨R₁ u.1, hX₁_r u.1 u.2⟩ : CZ) = R_X₁ u from Subtype.ext (hR₁_X u)]
          dsimp only [psi₁, R_X₁]; rw [Equiv.symm_apply_apply, dist_self]; positivity)
        (fun u ↦ by rw [hP₁_X u]; dsimp only [psi₁, P_X₁]; rw [sub_self, abs_zero]; positivity)
      let j' : B → RationalUrysohn := fun x ↦ j_tot (K.toB x)
      have hj'_A : ∀ a : A, dist (i a) (coeRat (j' a.1)) < 14 * η₁ := fun a ↦ by
        have h := hj_tot_n (K.equivC ⟨i a, hi_mem a⟩)
        rwa [show psi₁ (K.equivC ⟨i a, hi_mem a⟩) = i a by simp [psi₁],
          show j_tot (K.equivC ⟨i a, hi_mem a⟩).1 = j' a.1 from
            congrArg j_tot ((K.equivC_eq _).trans (K.toB_A a.2).symm)] at h
      refine ⟨⟨j', fun x y ↦ ?_, hj'_A, fun x ↦ ?_, fun x ↦ ?_⟩, fun x ↦ ?_⟩
      · rw [← K.M_B_eq x y]; exact hj_tot_d (K.toB x) (K.toB y)
      · have h := hj_tot_c (K.toB x); rwa [hR₁_toB x] at h
      · have h := hj_tot_p (K.toB x); rwa [hP₁_toB x] at h
      · by_cases hx : x ∈ A; · exact hstep_A hj'_A hx
        · rw [hB_mem hx]
          have h1 := (hj_tot_d bPt₁ (.inr s_b)).2
          rw [← dist_coeRat, show j_tot bPt₁ = j' b from by dsimp only [j']; rw [K.toB_b]] at h1
          have h2 : dist b_old (coeRat (j_tot (.inr s_b))) < 14 * η₁ := by
            have hn := hj_tot_n (K.equivC s_b)
            rwa [show psi₁ (K.equivC s_b) = b_old by simp [psi₁, s_b], K.equivC_eq] at hn
          have h3' : K.M.d bPt₁ (.inr s_b) < 103 * η₀ := by
            simpa [s_b] using (abs_lt.mp (hbold_close s_b)).2
          linarith [dist_triangle (coeRat (j' b)) (coeRat (j_tot (.inr s_b))) b_old,
            dist_comm b_old (coeRat (j_tot (.inr s_b))), hη_succ n]
    · have hUbold_in : U b_old ∈ S₁ :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ b))
      let Z₂ : Type := Unit ⊕ (Unit ⊕ S₁); let aPt : Z₂ := Sum.inr bPt₁
      let bPt : Z₂ := Sum.inl (); let X_S₁ : Set Z₂ := Sum.inr '' CZ
      have haPt : aPt ∉ X_S₁ := fun ⟨_, ⟨s, h⟩, h2⟩ ↦ K.hb_not_CZ ⟨s, h.trans (Sum.inr.inj h2)⟩
      have hbPt : bPt ∉ X_S₁ := (by rintro ⟨_, _, h⟩; simp [bPt] at h)
      have habPt : aPt ≠ bPt := (by simp [aPt, bPt])
      have hcov₂ : X_S₁ ∪ {aPt, bPt} = Set.univ := Set.eq_univ_iff_forall.mpr fun
        | .inl _ => Or.inr (Or.inr rfl) | .inr (.inl _) => Or.inr (Or.inl rfl)
        | .inr (.inr s) => Or.inl ⟨Sum.inr s, ⟨s, rfl⟩, rfl⟩
      have hX_S₁_ne : X_S₁.Nonempty := ⟨Sum.inr (Sum.inr ⟨i ⟨_, hAne.some_mem⟩, hi_mem _⟩),
        ⟨_, ⟨_, rfl⟩, rfl⟩⟩
      have hcov_Za : X_S₁ ∪ {aPt} = Set.range Sum.inr := Set.ext fun
        | .inl _ => by simp [X_S₁, aPt]
        | .inr (.inl _) => ⟨fun _ ↦ ⟨bPt₁, rfl⟩, fun _ ↦ Or.inr rfl⟩
        | .inr (.inr s) => ⟨fun _ ↦ ⟨Sum.inr s, rfl⟩, fun _ ↦ Or.inl ⟨Sum.inr s, ⟨s, rfl⟩, rfl⟩⟩
      let e₁₂ : (Unit ⊕ S₁) ≃ (X_S₁ ∪ {aPt} : Set Z₂) :=
        ⟨fun z ↦ ⟨Sum.inr z, hcov_Za.symm ▸ ⟨z, rfl⟩⟩,
         fun u ↦ match u.1 with | Sum.inr z => z | Sum.inl _ => bPt₁,
         fun _ ↦ rfl, fun ⟨_, hu⟩ ↦ by rcases hcov_Za ▸ hu with ⟨z, rfl⟩; rfl⟩
      let M₁₂ : MetricFun (X_S₁ ∪ {aPt} : Set Z₂) := pullbackMF' K.M e₁₂
      let toU₂ : (X_S₁ ∪ {bPt} : Set Z₂) → CompleteUrysohn := fun u ↦ match u.1 with
        | Sum.inl _ => b_old | Sum.inr (Sum.inl _) => b_old | Sum.inr (Sum.inr s) => s.1
      have hXS₁_mem : ∀ {u : Z₂}, u ∈ X_S₁ ∪ {bPt} → u = bPt ∨ ∃ s : S₁, u = Sum.inr (Sum.inr s) :=
        fun h ↦ h.elim (fun ⟨_, ⟨s, rfl⟩, h2⟩ ↦ Or.inr ⟨s, h2.symm⟩) Or.inl
      have htoU₂_inj : Function.Injective toU₂ := fun ⟨u, hu⟩ ⟨v, hv⟩ huv ↦ by
        rcases hXS₁_mem hu with rfl | ⟨s1, rfl⟩ <;> rcases hXS₁_mem hv with rfl | ⟨s2, rfl⟩ <;>
          first | rfl | exact absurd (by change b_old = s2.1 at huv; exact huv ▸ s2.2) hbold_mem |
            exact absurd (by change s1.1 = b_old at huv; exact huv.symm ▸ s1.2) hbold_mem |
            exact Subtype.ext (congrArg (fun s : S₁ ↦ Sum.inr (Sum.inr s)) (Subtype.ext huv))
      let M₂₂ : MetricFun (X_S₁ ∪ {bPt} : Set Z₂) := inducedMF toU₂ htoU₂_inj
      have hagree₂ : ∀ x (hx : x ∈ X_S₁) y (hy : y ∈ X_S₁),
          M₁₂.d ⟨x, Set.mem_union_left {aPt} hx⟩ ⟨y, Set.mem_union_left {aPt} hy⟩ =
            M₂₂.d ⟨x, Set.mem_union_left {bPt} hx⟩ ⟨y, Set.mem_union_left {bPt} hy⟩ := by
        rintro _ ⟨_, ⟨sx, rfl⟩, rfl⟩ _ ⟨_, ⟨sy, rfl⟩, rfl⟩; exact K.M_C_eq sx sy
      have hpos₂ : ∀ z (hz : z ∈ X_S₁), 0 < M₂₂.d ⟨z, Set.mem_union_left {bPt} hz⟩
          ⟨bPt, Set.mem_union_right X_S₁ (Set.mem_singleton bPt)⟩ := by
        rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩; change 0 < dist s.1 b_old
        exact dist_pos.mpr fun hsb ↦ hbold_mem (hsb ▸ s.2)
      have hraw_ab_lt : minAmalDist hX_S₁_ne aPt bPt M₁₂ M₂₂ aPt bPt < 103 * η₀ := by
        rw [minAmalDist_ab hX_S₁_ne haPt hbPt habPt M₁₂ M₂₂, Finset.sup'_lt_iff]; intro u _
        obtain ⟨_, ⟨s, rfl⟩, hs⟩ := (Set.Finite.mem_toFinset _).mp u.2
        dsimp only
        rw [show (⟨u.1, Set.mem_union_left {aPt} ((Set.Finite.mem_toFinset _).mp u.2)⟩ :
            (X_S₁ ∪ {aPt} : Set Z₂)) = e₁₂ (.inr s) from Subtype.ext hs.symm,
          show (⟨u.1, Set.mem_union_left {bPt} ((Set.Finite.mem_toFinset _).mp u.2)⟩ :
            (X_S₁ ∪ {bPt} : Set Z₂)) = ⟨.inr (.inr s),
              Set.mem_union_left {bPt} ⟨_, ⟨s, rfl⟩, rfl⟩⟩ from Subtype.ext hs.symm]
        exact hbold_close s
      obtain ⟨d₂, hd₂_sub1, hd₂_sub2, hd₂_ab⟩ := exists_pertMinAmalMetricFun hX_S₁_ne haPt hbPt
        habPt hcov₂ M₁₂ M₂₂ hagree₂ hη₀ (by linarith) hpos₂ hraw_ab_lt
      let r₂ : Z₂ → Z₂ := fun
        | .inl _ => Sum.inr (Sum.inr ⟨U b_old, hUbold_in⟩)
        | .inr (.inl _) => Sum.inr (R₁ bPt₁)
        | .inr (.inr s) => Sum.inr (Sum.inr ⟨U s.1, hS₁_inv s.1 s.2⟩)
      let p₂ : Z₂ → ℝ := fun | .inl _ => retractDist U b_old | .inr z => P₁ z
      have hr₂_sub1 : ∀ u : Unit ⊕ S₁, r₂ (Sum.inr u) = Sum.inr (R₁ u) := fun
        | .inl _ => rfl | .inr s => by
          rw [hR₁_X ⟨Sum.inr s, ⟨s, rfl⟩⟩]; dsimp only [R_X₁]; rw [K.equivC_symm_inr, K.equivC_eq]
      have hr₂_mem_XS₁ : ∀ u : Z₂, r₂ u ∈ X_S₁ := fun
        | .inl _ | .inr (.inr _) => ⟨_, ⟨_, rfl⟩, rfl⟩
        | .inr (.inl _) => by
          rw [hr₂_sub1 bPt₁, show bPt₁ = K.toB b from K.toB_b.symm, hR₁_toB b, K.toB_A (hr_memA b)]
          exact ⟨_, ⟨_, rfl⟩, rfl⟩
      let M₂_lift := liftTriple d₂ r₂ p₂
      have htr_M₂ : M₂_lift.IsTriple r₂ p₂ := isTriple_liftTriple d₂
        (fun | .inl _ | .inr (.inr _) => by simp [r₂, hU_lip.idem]
             | .inr (.inl _) => by rw [hr₂_sub1 bPt₁, hr₂_sub1 (R₁ bPt₁), htr_g₁.r_idem])
        (fun | .inl _ => retractDist_nonneg U b_old | .inr z => htr_g₁.p_nonneg z)
        (fun
          | .inl _ => by
            dsimp only [p₂, r₂]
            rw [retractDist_eq_zero_iff_mem_range hU_lip.continuous hU_lip.idem]
            exact ⟨fun hm ↦ absurd (((range_eq_fixedPoints_of_retraction
              hU_lip.idem).subset hm : U b_old = b_old) ▸ hUbold_in) hbold_mem, fun h ↦ by cases h⟩
          | .inr (.inl _) => by
            dsimp only [p₂, r₂]; rw [htr_g₁.p_zero_iff bPt₁]; exact ⟨congrArg Sum.inr, Sum.inr.inj⟩
          | .inr (.inr s) => by
            rw [show p₂ (Sum.inr (Sum.inr s)) = retractDist U s.1 from
              (hP₁_X ⟨Sum.inr s, ⟨s, rfl⟩⟩).trans (by dsimp only [P_X₁]; rw [K.equivC_symm_inr]),
              retractDist_eq_zero_iff_mem_range hU_lip.continuous hU_lip.idem,
              range_eq_fixedPoints_of_retraction hU_lip.idem]
            exact ⟨fun h ↦ congrArg _ (congrArg _ (Subtype.ext h)),
              fun h ↦ congrArg Subtype.val (Sum.inr.inj (Sum.inr.inj h))⟩)
        (fun
          | .inl _ => by
            rw [hd₂_sub2 (Set.mem_union_right X_S₁ (Set.mem_singleton bPt))
              (Set.mem_union_left _ (hr₂_mem_XS₁ bPt))]
            exact dist_r_le_two_mul_retractDist hU_lip.1 hU_lip.2 b_old
          | .inr z => by
            have hz1 : Sum.inr z ∈ X_S₁ ∪ {aPt} := hcov_Za.symm ▸ ⟨z, rfl⟩
            have hr1 : r₂ (Sum.inr z) ∈ X_S₁ ∪ {aPt} := Set.mem_union_left _ (hr₂_mem_XS₁ _)
            rw [hd₂_sub1 hz1 hr1]; dsimp only [M₁₂, pullbackMF']
            rw [show e₁₂.symm ⟨r₂ (Sum.inr z), hr1⟩ = R₁ z from
              e₁₂.injective (Subtype.ext (by simp [e₁₂, hr₂_sub1 z]))]
            exact htr_g₁.dist_r_le_two_mul_p z)
      have hp₂_toU₂ : ∀ {x : Z₂} (hx : x ∈ X_S₁ ∪ {bPt}), p₂ x = retractDist U (toU₂ ⟨x, hx⟩) :=
        fun hx ↦ by
          rcases hXS₁_mem hx with rfl | ⟨s, rfl⟩; · rfl
          · exact (hP₁_X ⟨Sum.inr s, ⟨s, rfl⟩⟩).trans (by dsimp only [P_X₁]; rw [K.equivC_symm_inr])
      have htoU₂_r : ∀ {x : Z₂} (hx : x ∈ X_S₁ ∪ {bPt}),
          toU₂ ⟨r₂ x, Set.mem_union_left _ (hr₂_mem_XS₁ x)⟩ = U (toU₂ ⟨x, hx⟩) :=
        fun hx ↦ by rcases hXS₁_mem hx with rfl | ⟨s, rfl⟩ <;> rfl
      have hM₂_sub2 : ∀ {u v : Z₂} (hu : u ∈ X_S₁ ∪ {bPt}) (hv : v ∈ X_S₁ ∪ {bPt}),
          M₂_lift.d u v = M₂₂.d ⟨u, hu⟩ ⟨v, hv⟩ := fun hu hv ↦ by
        rw [← hd₂_sub2 hu hv]
        exact liftTriple_eq_of_pullback (MetricFun.isTriple_ofMetricSpace_iff.mpr
            (isRetractionTriple_retractDist hU_lip.1 hU_lip.2)) toU₂ (fun hu' hv' ↦ by
          rw [hd₂_sub2 hu' hv']; rfl) (fun _ ↦ Set.mem_union_left _ (hr₂_mem_XS₁ _))
          htoU₂_r hp₂_toU₂ hu hv
      have hM₂_sub1 : ∀ {u v : Z₂} (hu : u ∈ X_S₁ ∪ {aPt}) (hv : v ∈ X_S₁ ∪ {aPt}),
          M₂_lift.d u v = M₁₂.d ⟨u, hu⟩ ⟨v, hv⟩ := fun hu hv ↦ by
        rw [← hd₂_sub1 hu hv]
        exact liftTriple_eq_of_pullback htr_g₁ e₁₂.symm
          (fun hu' hv' ↦ by rw [hd₂_sub1 hu' hv']; rfl)
          (fun _ ↦ Set.mem_union_left _ (hr₂_mem_XS₁ _))
          (fun {t} (ht : t ∈ X_S₁ ∪ {aPt}) ↦ by
            rw [hcov_Za] at ht; rcases ht with ⟨zt, rfl⟩
            exact e₁₂.injective (Subtype.ext (by simp [e₁₂, hr₂_sub1 zt])))
          (fun {t} (ht : t ∈ X_S₁ ∪ {aPt}) ↦ by
            rw [hcov_Za] at ht; rcases ht with ⟨zt, rfl⟩; rfl) hu hv
      have hM₂_ab : M₂_lift.d aPt bPt < 103 * η₀ := by
        have hra := Set.mem_union_left {bPt} (hr₂_mem_XS₁ aPt)
        have hrb' := Set.mem_union_left {bPt} (hr₂_mem_XS₁ bPt)
        have h1 : d₂.d (r₂ aPt) (r₂ bPt) < 44 * η₀ := by
          have hr_eq : r₂ aPt = .inr (.inr ⟨i ⟨r' b, hr_memA b⟩, hi_mem _⟩) := by
            change r₂ (.inr bPt₁) = _
            rw [hr₂_sub1 bPt₁, show bPt₁ = K.toB b from K.toB_b.symm, hR₁_toB b,
              K.toB_A (hr_memA b)]
          rw [hd₂_sub2 hra hrb']; change dist (toU₂ ⟨r₂ aPt, hra⟩) (toU₂ ⟨r₂ bPt, hrb'⟩) < 44 * η₀
          rw [show (⟨r₂ aPt, hra⟩ : (X_S₁ ∪ {bPt} : Set Z₂)) =
              ⟨_, Set.mem_union_left {bPt} ⟨_, ⟨_, rfl⟩, rfl⟩⟩ from Subtype.ext hr_eq]
          change dist (i ⟨r' b, hr_memA b⟩) (U b_old) < 44 * η₀
          linarith [dist_triangle (i ⟨r' b, hr_memA b⟩) (coeRat (j (r' b))) (U b_old),
            hj_n ⟨r' b, hr_memA b⟩, hj_c b, dist_comm (U b_old) (coeRat (j (r' b)))]
        have h2 : |p₂ aPt - p₂ bPt| < 19 * η₀ := by
          change |P₁ bPt₁ - retractDist U b_old| < 19 * η₀
          rw [show bPt₁ = K.toB b from K.toB_b.symm, hP₁_toB b, abs_sub_comm]; exact hj_p b
        exact max_lt hd₂_ab (max_lt (by linarith) (by linarith))
      let S_tot : Set Z₂ := X_S₁ ∪ {bPt}
      have hb_not_S : aPt ∉ S_tot := by rintro (hX | hb') <;> [exact haPt hX; exact habPt hb']
      have hS_cov : S_tot ∪ {aPt} = Set.univ := Set.ext fun u ↦ by
        simpa [S_tot, Set.mem_insert_iff, or_assoc, or_comm, or_left_comm] using
          Set.eq_univ_iff_forall.mp hcov₂ u
      obtain ⟨j_tot, hj_tot_d, hj_tot_n, hj_tot_c, hj_tot_p⟩ := exists_rat_approx_extension_step
        hU_lip (hU (mIdx (n + 1))) Z₂ M₂_lift r₂ p₂ htr_M₂ S_tot aPt hb_not_S hS_cov
        (fun z _ ↦ Set.mem_union_left _ (hr₂_mem_XS₁ z)) toU₂ (fun u v ↦ by
          rw [hM₂_sub2 u.2 v.2]; rfl) (fun u ↦ by rw [htoU₂_r u.2, dist_self]; positivity)
        (fun u ↦ by rw [hp₂_toU₂ u.2, sub_self, abs_zero]; positivity)
      let j' : B → RationalUrysohn := fun x ↦ j_tot (Sum.inr (K.toB x))
      have hj'_A : ∀ a : A, dist (i a) (coeRat (j' a.1)) < 14 * η₁ := fun a ↦ by
        have h := hj_tot_n ⟨.inr (.inr ⟨i a, hi_mem a⟩), Set.mem_union_left _ ⟨_, ⟨_, rfl⟩, rfl⟩⟩
        rwa [show j_tot (.inr (.inr ⟨i a, hi_mem a⟩)) = j' a.1 from
          congrArg (fun z ↦ j_tot (Sum.inr z)) (K.toB_A a.2).symm] at h
      refine ⟨⟨j', fun x y ↦ ?_, hj'_A, fun x ↦ ?_, fun x ↦ ?_⟩, fun x ↦ ?_⟩
      · have hx : Sum.inr (K.toB x) ∈ X_S₁ ∪ {aPt} := hcov_Za.symm ▸ ⟨_, rfl⟩
        have hy : Sum.inr (K.toB y) ∈ X_S₁ ∪ {aPt} := hcov_Za.symm ▸ ⟨_, rfl⟩
        rw [← (hM₂_sub1 hx hy).trans (K.M_B_eq x y)]; exact hj_tot_d _ _
      · have h := hj_tot_c (Sum.inr (K.toB x)); rwa [hr₂_sub1 (K.toB x), hR₁_toB x] at h
      · have h := hj_tot_p (Sum.inr (K.toB x))
        change |retractDist U (coeRat (j' x)) - P₁ (K.toB x)| < _ at h; rwa [hP₁_toB x] at h
      · by_cases hx : x ∈ A; · exact hstep_A hj'_A hx
        · rw [hB_mem hx]
          have h1 := (hj_tot_d aPt bPt).2
          rw [← dist_coeRat, show j_tot aPt = j' b from by dsimp only [j']; rw [K.toB_b]] at h1
          have h2 : dist b_old (coeRat (j_tot bPt)) < 14 * η₁ :=
            hj_tot_n ⟨bPt, Set.mem_union_right _ (Set.mem_singleton bPt)⟩
          linarith [dist_triangle (coeRat (j' b)) (coeRat (j_tot bPt)) b_old,
            dist_comm (coeRat (j_tot bPt)) b_old, hM₂_ab, hη_succ n]
  obtain ⟨st₀⟩ := hinit; let chain : (n : ℕ) → Stage n := Nat.rec st₀ fun n st ↦ (hstep n st).choose
  have hη_le : ∀ n : ℕ, η n ≤ (1 : ℝ) / 48 * (1 / 4 : ℝ) ^ n := fun n ↦ by
    dsimp only [η]; rw [hm_cast n, one_div_pow, one_div_mul_one_div,
      div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) n]
  have hcauchy : ∀ x : B, CauchySeq (fun n ↦ coeRat ((chain n).1 x)) := fun x ↦
    cauchySeq_of_le_geometric (1 / 4) 3 (by norm_num) fun n ↦ by
      have hle := (hstep n (chain n)).choose_spec x; rw [dist_comm] at hle
      have hn := hη_le n; have hp := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) n; linarith
  choose i' hi'_lim using fun x : B ↦ cauchySeq_tendsto_of_complete (hcauchy x)
  have hη_tend : Tendsto η atTop (𝓝 0) := squeeze_zero (fun n ↦ (hη_pos n).le) hη_le <| by
    simpa using (tendsto_const_nhds (x := (1 : ℝ) / 48)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num))
  refine ⟨i', isometry_iff_dist_eq.mpr fun x y ↦ ?_, fun a ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact tendsto_nhds_unique ((hi'_lim x).dist (hi'_lim y)) (tendsto_const_nhds.congr_dist
      (squeeze_zero (g := η) (fun _ ↦ dist_nonneg) (fun n ↦ by
        rw [Real.dist_eq, dist_coeRat, abs_sub_comm]
        have hd := (chain n).2.1 x y; rw [abs_of_nonneg (sub_nonneg.mpr hd.1)]; linarith [hd.2])
      hη_tend))
  · exact (eq_of_dist_eq_zero (tendsto_nhds_unique ((tendsto_const_nhds (x := i a)).dist
      (hi'_lim a.1)) (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ((chain n).2.2.1 a).le)
      (by simpa using tendsto_const_nhds.mul hη_tend)))).symm
  · exact eq_of_dist_eq_zero (tendsto_nhds_unique
      ((tendsto_retract_props_of_tendsto hU_lip (hi'_lim x)).1.dist (hi'_lim (r' x)))
      (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ((chain n).2.2.2.1 x).le)
        (by simpa using tendsto_const_nhds.mul hη_tend)))
  · exact tendsto_nhds_unique (tendsto_retract_props_of_tendsto hU_lip (hi'_lim x)).2
      (tendsto_const_nhds.congr_dist (squeeze_zero (g := fun n ↦ 19 * η n) (fun _ ↦ dist_nonneg)
        (fun n ↦ by rw [Real.dist_eq, abs_sub_comm]; exact ((chain n).2.2.2.2 x).le)
        (by simpa using tendsto_const_nhds.mul hη_tend)))

private lemma hasOnePointRetractionExt_of_hasApproxRatExtAt_nat
    {U : CompleteUrysohn → CompleteUrysohn} (hU_lip : IsLipschitzRetraction U)
    (hU : ∀ m : ℕ, HasApproxRatExtAt U (1 / ((m : ℝ) + 1))) : HasOnePointRetractionExt U := by
  classical
  intro B _ _ A b hb hB r' p' hrp hA i hi hcomm hdist
  by_cases hAemp : A = ∅
  · subst hAemp
    have hxb : ∀ x : B, x = b := fun x ↦ Set.mem_singleton_iff.mp
      ((hB.symm ▸ Set.mem_univ x : x ∈ (∅ : Set B) ∪ {b}).resolve_left (Set.notMem_empty _))
    refine ⟨fun _ ↦ U (coeRat ⟨0⟩), isometry_iff_dist_eq.mpr fun x y ↦ by
      rw [hxb x, hxb y, dist_self, dist_self], fun a ↦ absurd a.2 (Set.notMem_empty _),
      fun _ ↦ hU_lip.idem _, fun x ↦ by
        rw [hxb x, (hrp.p_eq_zero_iff b).mpr (hxb (r' b))]; exact retractDist_apply_self U _⟩
  have hAne : A.Nonempty := Set.nonempty_iff_ne_empty.mpr hAemp
  by_cases hrb : r' b = b
  · exact exists_extension_of_hasApproxRat_fixed
      hU_lip hU B A b hb hB r' p' hrp hA i hi hcomm hdist hAne hrb
  · exact exists_extension_of_hasApproxRat_nonfixed
      hU_lip hU B A b hb hB r' p' hrp hA i hi hcomm hdist hAne hrb

/-- **Theorem 3.8, `(UR*) ⇒ (UR)`** (unbundled form). -/
theorem hasOnePointRetractionExt_of_hasApproxRatRetractionExt_of_isLipschitzRetraction
    {U : CompleteUrysohn → CompleteUrysohn} (hU_lip : IsLipschitzRetraction U)
    (hU : HasApproxRatRetractionExt U) : HasOnePointRetractionExt U :=
  hasOnePointRetractionExt_of_hasApproxRatExtAt_nat hU_lip fun m B _ _ A b hb hB r' p' hrp hA i hi
    hcomm hdist ↦ hU (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)) B A b hb hB r' p' hrp hA i hi
      hcomm hdist

/-- **Theorem 3.8, `(UR*) ⇒ (UR)`**: if a $1$-Lipschitz retraction `U : LipschitzRetraction`
satisfies the rational approximate extension property `HasApproxRatRetractionExt U`, then it
satisfies the exact one-point retraction extension property `HasOnePointRetractionExt U`. -/
theorem hasOnePointRetractionExt_of_hasApproxRatRetractionExt (U : LipschitzRetraction)
    (hU : HasApproxRatRetractionExt U) : HasOnePointRetractionExt U :=
  hasOnePointRetractionExt_of_hasApproxRatRetractionExt_of_isLipschitzRetraction
    U.isLipschitzRetraction hU

/-! ### Theorem 3.8, Theorem 1.3 (`TFAE`), and Discrete Characterization -/

/-- **Theorem 3.8** (unbundled form): a $1$-Lipschitz retraction
`U : CompleteUrysohn → CompleteUrysohn` satisfies `(UR)` if and only if it satisfies `(UR*)`. -/
theorem hasOnePointRetractionExt_iff_hasApproxRatRetractionExt_of_isLipschitzRetraction
    {U : CompleteUrysohn → CompleteUrysohn} (hU : IsLipschitzRetraction U) :
    HasOnePointRetractionExt U ↔ HasApproxRatRetractionExt U :=
  ⟨hasApproxRatRetractionExt_of_hasOnePointRetractionExt_of_isLipschitzRetraction hU,
   hasOnePointRetractionExt_of_hasApproxRatRetractionExt_of_isLipschitzRetraction hU⟩

/-- **Theorem 3.8** (bundled form): for any `U : LipschitzRetraction`,
`HasOnePointRetractionExt U ↔ HasApproxRatRetractionExt U`. -/
theorem hasOnePointRetractionExt_iff_hasApproxRatRetractionExt (U : LipschitzRetraction) :
    HasOnePointRetractionExt U ↔ HasApproxRatRetractionExt U :=
  hasOnePointRetractionExt_iff_hasApproxRatRetractionExt_of_isLipschitzRetraction
    U.isLipschitzRetraction

/-- **Theorem 1.3** (unbundled form): for any $1$-Lipschitz retraction
`U : CompleteUrysohn → CompleteUrysohn`, `(UR)`, universality and ultrahomogeneity, and `(UR*)` are
mutually equivalent. -/
theorem retraction_ext_universal_ultrahomogeneous_approx_tfae_of_isLipschitzRetraction
    {U : CompleteUrysohn → CompleteUrysohn} (hU : IsLipschitzRetraction U) :
    List.TFAE [HasOnePointRetractionExt U,
      IsUniversalRetraction U ∧ IsUltrahomogeneousRetraction U, HasApproxRatRetractionExt U] := by
  have h01 :=
    hasOnePointRetractionExt_iff_universal_and_ultrahomogeneous_of_isLipschitzRetraction hU
  have h02 := hasOnePointRetractionExt_iff_hasApproxRatRetractionExt_of_isLipschitzRetraction hU
  rw [List.tfae_cons_cons, List.tfae_cons_cons]
  exact ⟨h01, h01.symm.trans h02, by simp [List.tfae_iff_pairwise]⟩

/-- **Theorem 1.3** (bundled form): for any `U : LipschitzRetraction`, `(UR)`, universality and
ultrahomogeneity, and `(UR*)` are mutually equivalent. -/
theorem retraction_ext_universal_ultrahomogeneous_approx_tfae (U : LipschitzRetraction) :
    List.TFAE [HasOnePointRetractionExt U,
      IsUniversalRetraction U ∧ IsUltrahomogeneousRetraction U, HasApproxRatRetractionExt U] :=
  retraction_ext_universal_ultrahomogeneous_approx_tfae_of_isLipschitzRetraction
    U.isLipschitzRetraction

/-- Discrete $(1 / (n + 1))$-indexed formulation of `(UR*)` over finite subsets
`A : Finset RationalUrysohn`, `b : RationalUrysohn` with `b ∉ A`, rational triples `(r, q)` on
`↑(insert b A)`, and isometric embeddings `i : A → RationalUrysohn`, used in the Borel complexity
analysis of $\mathcal{U}(\mathbb{U})$. -/
theorem hasApproxRatRetractionExt_iff_nat {U : CompleteUrysohn → CompleteUrysohn}
    (hU_lip : IsLipschitzRetraction U) :
    HasApproxRatRetractionExt U ↔
      ∀ (n : ℕ) (A : Finset RationalUrysohn) (b : RationalUrysohn), b ∉ A →
        ∀ (r : ↑(insert b A) → ↑(insert b A)) (q : ↑(insert b A) → ℚ),
          IsRetractionTriple r (fun x ↦ (q x : ℝ)) →
          ∀ (hA : ∀ x : A, (r ⟨x.1, Finset.mem_insert_of_mem x.2⟩).1 ∈ A)
            (i : A → RationalUrysohn), Isometry i →
            (∀ a : A, dist (U (coeRat (i a)))
              (coeRat (i ⟨(r ⟨a.1, Finset.mem_insert_of_mem a.2⟩).1, hA a⟩)) < 1 / ((n : ℝ) + 1)) →
            (∀ a : A, |retractDist U (coeRat (i a)) -
              (q ⟨a.1, Finset.mem_insert_of_mem a.2⟩ : ℝ)| < 1 / ((n : ℝ) + 1)) →
            ∃ i' : ↑(insert b A) → RationalUrysohn, Isometry i' ∧
              (∀ a : A, dist (coeRat (i a))
                (coeRat (i' ⟨a.1, Finset.mem_insert_of_mem a.2⟩)) < 2 * (1 / ((n : ℝ) + 1))) ∧
              (∀ x : ↑(insert b A),
                dist (U (coeRat (i' x))) (coeRat (i' (r x))) < 5 * (1 / ((n : ℝ) + 1))) ∧
              (∀ x : ↑(insert b A),
                |retractDist U (coeRat (i' x)) - (q x : ℝ)| < 3 * (1 / ((n : ℝ) + 1))) := by
  constructor
  · intro hUR n A b hb r q hrp hA i hi hcomm hdist
    let B := ↑(insert b A); let A_B : Set B := {x : B | x.1 ∈ A}
    let b_B : B := ⟨b, Finset.mem_insert_self b A⟩
    have hB_cov : A_B ∪ {b_B} = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦
      (Finset.mem_insert.mp x.2).elim (fun h ↦ Or.inr (Subtype.ext h)) Or.inl
    obtain ⟨i', hi'_iso, hi'_near, hi'_comm, hi'_dist⟩ := hUR.exists_extension
      (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) B A_B b_B hb hB_cov r (fun x ↦ (q x : ℝ))
      ⟨hrp, fun x y ↦ RationalUrysohn.isRationalMetric x.1 y.1, fun x ↦ ⟨q x, rfl⟩⟩
      (fun a ha ↦ hA ⟨a.1, ha⟩) (fun a ↦ i ⟨a.1, a.2⟩) (isometry_iff_dist_eq.mpr fun a₁ a₂ ↦
        hi.dist_eq ⟨a₁.1, a₁.2⟩ ⟨a₂.1, a₂.2⟩) (fun a ↦ hcomm ⟨a.1, a.2⟩) (fun a ↦ hdist ⟨a.1, a.2⟩)
    exact ⟨i', hi'_iso, fun a ↦ hi'_near ⟨⟨a.1, Finset.mem_insert_of_mem a.2⟩, a.2⟩,
      hi'_comm, hi'_dist⟩
  · intro hNat
    refine hasApproxRatRetractionExt_of_hasOnePointRetractionExt_of_isLipschitzRetraction hU_lip
      (hasOnePointRetractionExt_of_hasApproxRatExtAt_nat hU_lip ?_)
    intro n B _ _ A b hb hB r' p' hrp hA i hi hcomm hdist
    classical
    obtain ⟨e_B, he_B_iso, _⟩ := RationalUrysohn.hasFiniteRatMetricExtension.exists_isometry_extend
      B hrp.2.1 (∅ : Set B) (fun x ↦ absurd x.2 (Set.notMem_empty _))
      (isometry_iff_dist_eq.mpr fun x ↦ absurd x.2 (Set.notMem_empty _))
    have : Fintype B := Fintype.ofFinite B
    let A_U : Finset RationalUrysohn := A.toFinset.image e_B; let b_U : RationalUrysohn := e_B b
    have hb_U : b_U ∉ A_U := fun hm ↦ by
      obtain ⟨a, ha, ha_eq⟩ := Finset.mem_image.mp hm
      exact hb ((he_B_iso.injective ha_eq) ▸ Set.mem_toFinset.mp ha)
    let toIns : B → ↑(insert b_U A_U) := fun x ↦ ⟨e_B x,
      (hB.symm ▸ Set.mem_univ x : x ∈ A ∪ {b}).elim
        (fun h ↦ Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Set.mem_toFinset.mpr h)))
        (fun h ↦ Set.mem_singleton_iff.mp h ▸ Finset.mem_insert_self _ _)⟩
    let E : ↑(insert b_U A_U) ≃ᵢ B := (IsometryEquiv.mk (Equiv.ofBijective toIns
      ⟨fun _ _ hxy ↦ he_B_iso.injective (congrArg Subtype.val hxy), fun ⟨u, hu⟩ ↦ by
        rcases Finset.mem_insert.mp hu with rfl | huA; · exact ⟨b, rfl⟩
        · obtain ⟨a, _, ha_eq⟩ := Finset.mem_image.mp huA; exact ⟨a, Subtype.ext ha_eq⟩⟩)
      (isometry_iff_dist_eq.mpr fun x y ↦ he_B_iso.dist_eq x y)).symm
    let r_U : ↑(insert b_U A_U) → ↑(insert b_U A_U) := fun y ↦ E.symm (r' (E y))
    choose q_fun hq_fun using hrp.2.2; let q_U : ↑(insert b_U A_U) → ℚ := fun y ↦ q_fun (E y)
    have hp_U : (fun y ↦ (q_U y : ℝ)) = fun y ↦ p' (E y) := funext fun y ↦ (hq_fun (E y)).symm
    let toA : A_U → A := fun y ↦ ⟨E ⟨y.1, Finset.mem_insert_of_mem y.2⟩, by
      obtain ⟨a, ha, ha_eq⟩ := Finset.mem_image.mp y.2
      rw [show E ⟨y.1, Finset.mem_insert_of_mem y.2⟩ = a from E.symm.injective
        (by rw [E.symm_apply_apply]; exact Subtype.ext ha_eq.symm)]; exact Set.mem_toFinset.mp ha⟩
    have hA_U : ∀ y : A_U, (r_U ⟨y.1, Finset.mem_insert_of_mem y.2⟩).1 ∈ A_U := fun y ↦
      Finset.mem_image.mpr ⟨r' (toA y).1, Set.mem_toFinset.mpr (hA _ (toA y).2), rfl⟩
    obtain ⟨j', hj'_iso, hj'_near, hj'_comm, hj'_dist⟩ := hNat n A_U b_U hb_U r_U q_U
      (hp_U ▸ isRetractionTriple_isoEquiv E hrp.1) hA_U (fun y ↦ i (toA y))
      (isometry_iff_dist_eq.mpr fun y₁ y₂ ↦ by
        rw [hi.dist_eq, Subtype.dist_eq]; change dist (E _) (E _) = _; rw [E.isometry.dist_eq]; rfl)
      (fun y ↦ by
        have hrA : toA ⟨(r_U ⟨y.1, Finset.mem_insert_of_mem y.2⟩).1, hA_U y⟩ =
            ⟨r' (toA y).1, hA (toA y).1 (toA y).2⟩ := Subtype.ext <| E.symm.injective <| by
          dsimp only [toA, r_U]; rw [E.symm_apply_apply]
        rw [hrA]; exact hcomm (toA y))
      (fun y ↦ by simpa [q_U, toA, hq_fun] using hdist (toA y))
    refine ⟨fun x ↦ j' (E.symm x), hj'_iso.comp E.symm.isometry, fun a ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
    · have h := hj'_near ⟨e_B a.1, Finset.mem_image_of_mem _ (Set.mem_toFinset.mpr a.2)⟩
      rwa [show toA ⟨e_B a.1, Finset.mem_image_of_mem _ (Set.mem_toFinset.mpr a.2)⟩ = a from
        Subtype.ext (E.apply_symm_apply a.1)] at h
    · simpa [r_U] using hj'_comm (E.symm x)
    · simpa [q_U, hq_fun] using hj'_dist (E.symm x)

end Papers.arxiv_2604_05813
