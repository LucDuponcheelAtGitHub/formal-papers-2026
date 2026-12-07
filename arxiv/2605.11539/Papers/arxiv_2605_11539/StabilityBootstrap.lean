module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Angel, Gourab Ray, Yinon Spinka, "A
   noisy min-max game on trees", arXiv:2605.11539v1, https://arxiv.org/abs/2605.11539. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_11539.Stability

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic

/-!
# Basin of Attraction, Bootstrapping, Sup-Norm Stability, and Boundary Phase Transition

Formalizes the basin of attraction (`thm:stability`), bootstrapped atom thresholds
(`thm:bootstrap`), sup-norm stability of $F_\infty$ (`rem:stability`, Theorem 1.4(iii)), and the
$\{0, 2\}$-Bernoulli boundary phase transition (`rem:random-boundary`) of Angel, Ray, and Spinka
(`arXiv:2605.11539v1`) under standard Lean axioms.

## Main declarations

* `isEvenIntCdf_psiOp_iterate`, `tendsto_psiOp_iterate_of_atom_zero_ge`, `thm_stability_of_le`,
  `thm_stability`: basin of attraction for even CDFs with large atom at `0`.
* `psiOp_atom_zero_ge`, `psiOp_atom_zero_ge_of_nonneg`, `thm_bootstrap`: one-step bounds and
  bootstrapped stability.
* `limitGameCdf_atom_zero_ge`, `rem_stability_sup_norm`, `thm_fixed_points_iii_stable`,
  `bernoulliZeroTwoCdf`, `rem_random_boundary_phase_transition`,
  `rem_random_boundary_bootstrap_window`: sup-norm stability and boundary phase transition.

## Source correspondence

* Section 1 (`thm:fixed-points`(iii), `minmax_tree.tex`, lines 108–125) and Section 4.2
  (`thm:stability`, `thm:bootstrap`, `rem:stability`, `rem:random-boundary`, lines 625–758).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2605_11539

/-! ### 3. Basin of Attraction for Even CDFs with Large Atom at `0` (`thm:stability`) -/

/-- Iterates of `psiOp d` preserve the property of being an even integer CDF. -/
theorem isEvenIntCdf_psiOp_iterate {d : ℕ} (hd : 1 ≤ d) {F : ℤ → ℝ} (hF : IsEvenIntCdf F)
    (n : ℕ) : IsEvenIntCdf ((psiOp d)^[n] F) := by
  induction n with
  | zero => exact hF
  | succ n ih => rw [Function.iterate_succ_apply']; exact isEvenIntCdf_psiOp hd ih

private lemma iIndepFun_infinitePi_sigma {α : Type*} {ν : α → Measure ℤ}
    [∀ a, IsProbabilityMeasure (ν a)] {ι : Type*} {κ : ι → Type*}
    (emb : (Σ i : ι, κ i) → α) (hemb : Function.Injective emb) :
    iIndepFun (fun (i : ι) (ξ : α → ℤ) (j : κ i) ↦ ξ (emb ⟨i, j⟩)) (Measure.infinitePi ν) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map fun i ↦
    Measurable.of_eval fun j ↦ measurable_pi_apply (emb ⟨i, j⟩)]
  let e := MeasurableEquiv.piCurry (fun (i : ι) (_ : κ i) ↦ ℤ)
  rw [show (fun (ξ : α → ℤ) (i : ι) (j : κ i) ↦ ξ (emb ⟨i, j⟩)) =
        (⇑e) ∘ (fun ξ p ↦ ξ (emb p)) from rfl,
    ← Measure.map_map e.measurable (Measurable.of_eval fun p ↦ measurable_pi_apply _),
    Measure.map_infinitePi_infinitePi_of_inj hemb,
    Measure.infinitePi_map_piCurry (fun (i : ι) (j : κ i) ↦ ν (emb ⟨i, j⟩))]
  exact congrArg Measure.infinitePi <| funext fun i ↦
    (Measure.map_infinitePi_infinitePi_of_inj
      (fun _ _ h ↦ eq_of_heq (Sigma.mk.inj (hemb h)).2)).symm

private lemma indepFun_infinitePi_two.{u} {α : Type*} {ν : α → Measure ℤ}
    [∀ a, IsProbabilityMeasure (ν a)] {β₁ β₂ : Type u} (e₁ : β₁ → α) (e₂ : β₂ → α)
    (h₁ : Function.Injective e₁) (h₂ : Function.Injective e₂) (hdisj : ∀ x y, e₁ x ≠ e₂ y) :
    IndepFun (fun (ξ : α → ℤ) (x : β₁) ↦ ξ (e₁ x)) (fun (ξ : α → ℤ) (y : β₂) ↦ ξ (e₂ y))
      (Measure.infinitePi ν) := by
  let emb : (Σ b : Bool, if b then β₁ else β₂) → α
    | ⟨true, x⟩ => e₁ x | ⟨false, y⟩ => e₂ y
  refine (iIndepFun_infinitePi_sigma (ν := ν) emb ?_).indepFun (by decide : true ≠ false)
  rintro ⟨b₁, x₁⟩ ⟨b₂, x₂⟩ h; cases b₁ <;> cases b₂
  · exact Sigma.ext rfl (heq_of_eq (h₂ h))
  · exact (hdisj x₂ x₁ h.symm).elim
  · exact (hdisj x₁ x₂ h).elim
  · exact Sigma.ext rfl (heq_of_eq (h₁ h))

/-- Pointwise CDF convergence in `thm:stability`: for $d \ge 15$ and any even CDF $F$ with
$F(0) - F(-1) \ge 1 - \mathrm{stabilityEps}(d)$, $(\Psi^n F)(i) \to F_\infty(i)$ for all $i$. -/
theorem tendsto_psiOp_iterate_of_atom_zero_ge {d : ℕ} (hd : 15 ≤ d) {F : ℤ → ℝ}
    (hF : IsEvenIntCdf F) (h0 : 1 - stabilityEps d ≤ F 0 - F (-1)) (i : ℤ) :
    Tendsto (fun n : ℕ ↦ (psiOp d)^[n] F i) atTop (𝓝 (limitGameCdf d i)) := by
  classical
  have hd1 : 1 ≤ d := by omega
  have : IsProbabilityMeasure (measureIntOfCdf F) :=
    isProbabilityMeasure_measureIntOfCdf hF.isIntCdf
  let I := NonRootTreeVertex d ⊕ EvenTreeVertex d
  let ν : I → Measure ℤ := Sum.elim (fun _ ↦ cookieBaseMeasure) (fun _ ↦ measureIntOfCdf F)
  have : ∀ a : I, IsProbabilityMeasure (ν a) := fun a ↦ by cases a <;> dsimp [ν] <;> infer_instance
  let P : Measure (I → ℤ) := Measure.infinitePi ν
  let X : (I → ℤ) → CookieSpace d := fun ξ e ↦ ξ (Sum.inl e)
  let Z : (I → ℤ) → EvenTreeVertex d → ℤ := fun ξ v ↦ ξ (Sum.inr v)
  let extZ : (EvenTreeVertex d → ℤ) → TreeVertex d → ℤ := fun z v ↦
    if hv : IsEvenVertex v then z ⟨v, hv⟩ else 0
  let H : ℕ → TreeVertex d → (I → ℤ) → ℤ := fun m v ξ ↦ horizonGameValue (extZ (Z ξ)) m (X ξ) v
  let vertOf : I → TreeVertex d := Sum.elim Subtype.val Subtype.val
  let SubI : TreeVertex d → Set I := fun v ↦
    {p | v <+: vertOf p ∧ ∀ e, p = Sum.inl e → v ≠ e.1}
  have hX_meas : Measurable X := Measurable.of_eval fun e ↦ measurable_pi_apply (Sum.inl e)
  have hcc_eq : ∀ (v : TreeVertex d) (j : Fin d), (fun ξ : I → ℤ ↦ childCookie (X ξ) v j) =
      fun ξ ↦ ξ (Sum.inl ⟨treeChild v j, treeChild_ne_treeRoot v j⟩) := fun _ _ ↦
    funext fun _ ↦ by simp [childCookie_def, X]
  have hH_meas : ∀ k m v, m - v.length = k → Measurable (H m v) := fun k ↦ by
    induction k with
    | zero =>
      intro m v hk; rw [show H m v = fun ξ ↦ extZ (Z ξ) v from
        funext fun ξ ↦ horizonGameValue_of_le _ _ (by omega)]
      dsimp only [extZ]; split_ifs with hv
      · exact measurable_pi_apply (Sum.inr (⟨v, hv⟩ : EvenTreeVertex d))
      · exact measurable_const
    | succ k ih =>
      intro m v hk; have hvlt : v.length < m := by omega
      have hch : ∀ j : Fin d, Measurable (fun ξ ↦ childCookie (X ξ) v j + H m (treeChild v j) ξ) :=
        fun j ↦ ((measurable_childCookie v j).comp hX_meas).add
          (ih m (treeChild v j) (by simp [treeChild_def]; omega))
      have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd1⟩, Finset.mem_univ _⟩
      rcases isEvenVertex_or_isOddVertex v with hev | hodd
      · rw [show H m v = (fun f : Fin d → ℤ ↦ Finset.univ.sup' hne f) ∘
            fun ξ j ↦ childCookie (X ξ) v j + H m (treeChild v j) ξ from
          funext fun ξ ↦ horizonGameValue_even_eq_sup hd1 _ _ hvlt hev]
        exact Measurable.of_discrete.comp (Measurable.of_eval hch)
      · rw [show H m v = (fun f : Fin d → ℤ ↦ Finset.univ.inf' hne f) ∘
            fun ξ j ↦ childCookie (X ξ) v j + H m (treeChild v j) ξ from
          funext fun ξ ↦ horizonGameValue_odd_eq_inf hd1 _ _ hvlt hodd]
        exact Measurable.of_discrete.comp (Measurable.of_eval hch)
  have hH_loc : ∀ k m v ξ₁ ξ₂, m - v.length = k → (∀ p ∈ SubI v, ξ₁ p = ξ₂ p) →
      H m v ξ₁ = H m v ξ₂ := fun k ↦ by
    induction k with
    | zero =>
      intro m v ξ₁ ξ₂ hk heq
      rw [show H m v ξ₁ = extZ (Z ξ₁) v from horizonGameValue_of_le _ _ (by omega),
        show H m v ξ₂ = extZ (Z ξ₂) v from horizonGameValue_of_le _ _ (by omega)]
      dsimp only [extZ]; split_ifs with hv
      · exact heq (Sum.inr ⟨v, hv⟩) ⟨List.prefix_rfl, fun _ h ↦ Sum.inr_ne_inl h |>.elim⟩
      · rfl
    | succ k ih =>
      intro m v ξ₁ ξ₂ hk heq; have hvlt : v.length < m := by omega
      have hch : ∀ j : Fin d, childCookie (X ξ₁) v j + H m (treeChild v j) ξ₁ =
          childCookie (X ξ₂) v j + H m (treeChild v j) ξ₂ := fun j ↦ by
        have hvp : v <+: treeChild v j := ⟨[j], by simp [treeChild_def]⟩
        have hc : childCookie (X ξ₁) v j = childCookie (X ξ₂) v j := by
          simp only [childCookie_def, X]
          exact heq (Sum.inl ⟨treeChild v j, treeChild_ne_treeRoot v j⟩) ⟨hvp, fun e he h ↦ by
            cases he; have := congrArg List.length h; simp [treeChild_def] at this⟩
        have hs : H m (treeChild v j) ξ₁ = H m (treeChild v j) ξ₂ :=
          ih m (treeChild v j) ξ₁ ξ₂ (by simp [treeChild_def]; omega) fun p hp ↦ heq p
            ⟨hvp.trans hp.1, fun e he h ↦ by
              have hlen := hp.1.length_le; rw [he] at hlen; dsimp [vertOf] at hlen
              rw [← h] at hlen; simp [treeChild_def] at hlen⟩
        rw [hc, hs]
      rcases isEvenVertex_or_isOddVertex v with hev | hodd
      · rw [show H m v ξ₁ = _ from horizonGameValue_even_eq_sup hd1 _ _ hvlt hev,
          show H m v ξ₂ = _ from horizonGameValue_even_eq_sup hd1 _ _ hvlt hev]
        congr 1; ext j; exact hch j
      · rw [show H m v ξ₁ = _ from horizonGameValue_odd_eq_inf hd1 _ _ hvlt hodd,
          show H m v ξ₂ = _ from horizonGameValue_odd_eq_inf hd1 _ _ hvlt hodd]
        congr 1; ext j; exact hch j
  let extendSub : (v : TreeVertex d) → (SubI v → ℤ) → (I → ℤ) := fun v f p ↦
    if hp : p ∈ SubI v then f ⟨p, hp⟩ else 0
  have hext_meas : ∀ v : TreeVertex d, Measurable (extendSub v) := fun v ↦
    Measurable.of_eval fun p ↦ by
      dsimp only [extendSub]; split_ifs with hp
      · exact measurable_pi_apply (⟨p, hp⟩ : SubI v)
      · exact measurable_const
  have hstep_indep : ∀ (m : ℕ) (v : TreeVertex d),
      iIndepFun (fun j ξ ↦ (childCookie (X ξ) v j, H m (treeChild v j) ξ)) P ∧
      (∀ j : Fin d, IndepFun (fun ξ ↦ childCookie (X ξ) v j) (H m (treeChild v j)) P) ∧
      (∀ j : Fin d, P.real {ξ | childCookie (X ξ) v j = 1} = 1 / 2 ∧
        P.real {ξ | childCookie (X ξ) v j = -1} = 1 / 2) := fun m v ↦ by
    let e_c : Fin d → I := fun j ↦ Sum.inl ⟨treeChild v j, treeChild_ne_treeRoot v j⟩
    have hec_not : ∀ (j : Fin d) (p : SubI (treeChild v j)), p.1 ≠ e_c j := fun j p h ↦
      p.2.2 _ h rfl
    let κ : Fin d → Type := fun j ↦ Option (SubI (treeChild v j))
    let emb : (Σ j : Fin d, κ j) → I := fun ⟨j, o⟩ ↦ o.elim (e_c j) Subtype.val
    have hemb : Function.Injective emb := fun ⟨j₁, o₁⟩ ⟨j₂, o₂⟩ h ↦ by
      have hpre : ∀ {j} {o : κ j}, treeChild v j <+: vertOf (emb ⟨j, o⟩) := fun {j o} ↦ by
        cases o with | none => exact List.prefix_rfl | some p => exact p.2.1
      have hj : j₁ = j₂ := by
        obtain ⟨t1, ht1⟩ := hpre (j := j₁) (o := o₁); obtain ⟨t2, ht2⟩ := hpre (j := j₂) (o := o₂)
        rw [h] at ht1; have he := ht1.trans ht2.symm
        simp only [treeChild_def, List.append_assoc, List.append_cancel_left_eq, List.cons_append,
          List.cons.injEq] at he; exact he.1
      subst hj; congr 1; cases o₁ with
      | none => cases o₂ with | none => rfl | some p => exact (hec_not j₁ p h.symm).elim
      | some p => cases o₂ with
        | none => exact (hec_not j₁ p h).elim | some _ => exact congrArg some (Subtype.ext h)
    refine ⟨?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · have hind := (iIndepFun_infinitePi_sigma (ν := ν) emb hemb).comp
        (fun j (f : κ j → ℤ) ↦ (f none, H m (treeChild v j)
          (extendSub (treeChild v j) (fun p ↦ f (some p)))))
        fun j ↦ (measurable_pi_apply (none : κ j)).prodMk <|
          show Measurable ((H m (treeChild v j)) ∘ (extendSub (treeChild v j)) ∘
            fun (f : κ j → ℤ) p ↦ f (some p)) from
          (hH_meas _ m (treeChild v j) rfl).comp ((hext_meas (treeChild v j)).comp
            (Measurable.of_eval fun p ↦ measurable_pi_apply (some p : κ j)))
      convert hind using 1; ext j ξ
      · exact congrFun (hcc_eq v j) ξ
      · exact hH_loc _ m (treeChild v j) ξ
          (extendSub (treeChild v j) fun p ↦ ξ (emb ⟨j, some p⟩)) rfl
          fun p hp ↦ by simp [extendSub, hp, emb]
    · have h2 := (indepFun_infinitePi_two (ν := ν) (fun _ : Unit ↦ e_c j)
        (Subtype.val : SubI (treeChild v j) → I) (fun _ _ _ ↦ rfl) Subtype.val_injective
        fun _ p h ↦ (hec_not j p h.symm).elim).comp (measurable_pi_apply ())
        ((hH_meas _ m (treeChild v j) rfl).comp (hext_meas (treeChild v j)))
      convert h2 using 1
      · exact funext fun ξ ↦ congrFun (hcc_eq v j) ξ
      · exact funext fun ξ ↦ hH_loc _ m (treeChild v j) ξ
          (extendSub (treeChild v j) fun y ↦ ξ y.1) rfl fun p hp ↦ by simp [extendSub, hp]
    · have hsing : ∀ c : ℤ, P.real {ξ | childCookie (X ξ) v j = c} =
          (cookieBaseMeasure {c}).toReal := fun c ↦ by
        rw [measureReal_def, show {ξ | childCookie (X ξ) v j = c} =
            (fun ξ : I → ℤ ↦ ξ (e_c j)) ⁻¹' {c} by ext ξ; simp [congrFun (hcc_eq v j) ξ, e_c],
          ← Measure.map_apply (measurable_pi_apply (e_c j)) MeasurableSet.of_discrete,
          Measure.infinitePi_map_eval (μ := ν) (e_c j)]; rfl
      rw [hsing 1, hsing (-1), cookieBaseMeasure_singleton_one, cookieBaseMeasure_singleton_neg_one]
      norm_num
  have hcdf_eq : ∀ k v, IsEvenVertex v → intCdf P (H (v.length + 2 * k) v) = (psiOp d)^[k] F :=
    fun k ↦ by
      induction k with
      | zero =>
        intro v hv
        rw [show H (v.length + 2 * 0) v = fun ξ ↦ ξ (Sum.inr ⟨v, hv⟩) from funext fun ξ ↦ by
            rw [show H (v.length + 2 * 0) v ξ = extZ (Z ξ) v from
              horizonGameValue_of_le _ _ (by omega)]
            dsimp only [extZ, Z]; simp only [hv, ↓reduceDIte],
          Function.iterate_zero_apply,
          intCdf_eq_intCdfOfLaw_map P (measurable_pi_apply (Sum.inr ⟨v, hv⟩)).aemeasurable,
          Measure.infinitePi_map_eval (μ := ν) (Sum.inr ⟨v, hv⟩)]
        exact intCdfOfLaw_measureIntOfCdf hF.isIntCdf
      | succ k ih =>
        intro v hv; obtain ⟨hpairs, hXZ, hck⟩ := hstep_indep (v.length + 2 * (k + 1)) v
        rw [show H (v.length + 2 * (k + 1)) v = fun ξ ↦
            Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd1⟩⟩)
              (fun j ↦ childCookie (X ξ) v j + H (v.length + 2 * (k + 1)) (treeChild v j) ξ) from
          funext fun ξ ↦ horizonGameValue_even_eq_sup hd1 _ _ (by omega) hv,
          Function.iterate_succ_apply', psiOp_def]
        refine intCdf_sup_add_cookie_eq_phiOp hd1 P
          (fun j ↦ (measurable_childCookie v j).comp hX_meas)
          (fun j ↦ hH_meas _ _ _ rfl) hpairs hXZ hck fun j ↦ ?_
        let u := treeChild v j; have hu_odd : IsOddVertex u := isOddVertex_treeChild_iff.mpr hv
        obtain ⟨hpairs', hXZ', hck'⟩ := hstep_indep (v.length + 2 * (k + 1)) u
        rw [show H (v.length + 2 * (k + 1)) u = fun ξ ↦
            Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd1⟩⟩)
              (fun l ↦ childCookie (X ξ) u l + H (v.length + 2 * (k + 1)) (treeChild u l) ξ) from
          funext fun ξ ↦ horizonGameValue_odd_eq_inf hd1 _ _ (by simp [u, treeChild_def]; omega)
            hu_odd]
        exact intCdf_inf_add_cookie_eq_phiPrimeOp hd1 P
          (fun l ↦ (measurable_childCookie u l).comp hX_meas)
          (fun l ↦ hH_meas _ _ _ rfl) hpairs' hXZ' hck' fun l ↦ by
            rw [show v.length + 2 * (k + 1) = (treeChild u l).length + 2 * k by
              simp [u, treeChild_def]; omega]
            exact ih (treeChild u l) (isEvenVertex_treeChild_iff.mpr hu_odd)
  let q : ℝ := 1 - (F 0 - F (-1))
  have hq_nn : 0 ≤ q := by linarith [hF.isIntCdf.le_one 0, hF.isIntCdf.nonneg (-1)]
  have hq_le : q ≤ stabilityEps d := by dsimp [q]; linarith
  let Y : EvenTreeVertex d → (I → ℤ) → Bool := fun v ξ ↦ decide (ξ (Sum.inr v) ≠ 0)
  have hX_law : HasLaw X (cookieMeasure d) P := ⟨hX_meas.aemeasurable, by
    rw [cookieMeasure_def]; exact Measure.map_infinitePi_infinitePi_of_inj Sum.inl_injective⟩
  have hY_indep : iIndepFun Y P :=
    ((iIndepFun_infinitePi (P := ν) (X := fun _ z ↦ z) (fun _ ↦ measurable_id)).precomp
      Sum.inr_injective).comp (fun _ z ↦ decide (z ≠ 0)) (fun _ ↦ Measurable.of_discrete)
  have hY_law : ∀ v : EvenTreeVertex d, HasLaw (Y v) (bernoulliBoolMeasure q) P := fun v ↦ by
    have hmY : Measurable (Y v) := (Measurable.of_discrete (f := fun z : ℤ ↦ decide (z ≠ 0))).comp
      (measurable_pi_apply (Sum.inr v))
    refine ⟨hmY.aemeasurable, Measure.ext_iff_singleton.mpr fun b ↦ ?_⟩
    have hfalse : (P.map (Y v)) {false} = bernoulliBoolMeasure q {false} := by
      rw [Measure.map_apply hmY MeasurableSet.of_discrete,
        show Y v ⁻¹' {false} = (fun ξ : I → ℤ ↦ ξ (Sum.inr v)) ⁻¹' {0} by ext ξ; simp [Y],
        ← Measure.map_apply (measurable_pi_apply (Sum.inr v)) MeasurableSet.of_discrete,
        Measure.infinitePi_map_eval (μ := ν) (Sum.inr v)]
      dsimp only [ν, Sum.elim_inr]
      rw [measureIntOfCdf_singleton, bernoulliBoolMeasure_singleton_false,
        show 1 - q = F 0 - F (-1) by dsimp [q]; ring]; norm_num
    cases b
    · exact hfalse
    · have : IsProbabilityMeasure (P.map (Y v)) :=
        ⟨by rw [Measure.map_apply hmY MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      have : IsProbabilityMeasure (bernoulliBoolMeasure q) :=
        isProbabilityMeasure_bernoulliBoolMeasure ⟨hq_nn, hq_le.trans (stabilityEps_le_one hd)⟩
      rw [show ({true} : Set Bool) = {false}ᶜ by ext x; cases x <;> simp,
        prob_compl_eq_one_sub MeasurableSet.of_discrete,
        prob_compl_eq_one_sub MeasurableSet.of_discrete, hfalse]
  have hXY : IndepFun X (fun ξ v ↦ Y v ξ) P :=
    (indepFun_infinitePi_two (ν := ν) Sum.inl Sum.inr Sum.inl_injective Sum.inr_injective
      fun _ _ ↦ Sum.inl_ne_inr).comp
      (φ := (id : (NonRootTreeVertex d → ℤ) → CookieSpace d))
      (ψ := fun (f : EvenTreeVertex d → ℤ) (v : EvenTreeVertex d) ↦ decide (f v ≠ 0))
      measurable_id (Measurable.of_eval fun v ↦
        (Measurable.of_discrete (f := fun z : ℤ ↦ decide (z ≠ 0))).comp (measurable_pi_apply v))
  have hae_even : ∀ᵐ ξ ∂P, ∀ v : TreeVertex d, IsEvenVertex v → Even (extZ (Z ξ) v) := by
    have hall : ∀ v : EvenTreeVertex d, ∀ᵐ ξ ∂P, Even (Z ξ v) := fun v ↦ by
      rw [ae_iff, show {ξ | ¬Even (Z ξ v)} =
          (fun ξ : I → ℤ ↦ ξ (Sum.inr v)) ⁻¹' {k : ℤ | ¬Even k} from rfl,
        ← Measure.map_apply (measurable_pi_apply (Sum.inr v)) MeasurableSet.of_discrete,
        Measure.infinitePi_map_eval (μ := ν) (Sum.inr v)]
      exact measureIntOfCdf_setOf_not_even hF
    filter_upwards [ae_all_iff.mpr hall] with ξ hξ v hv
    dsimp only [extZ]; simp only [hv, ↓reduceDIte]; exact hξ ⟨v, hv⟩
  have hae_conv : ∀ᵐ ξ ∂P, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      H (2 * n) (treeRoot d) ξ = limitGameValue (X ξ) := by
    filter_upwards [thm_stability2_of_le hd hq_nn hq_le hX_law hY_indep hY_law hXY,
      ae_comp_of_map_eq hX_law.aemeasurable hX_law.map_eq
        (ae_eventually_eq_gameValue_of_fifteen_le hd), hae_even] with ξ ⟨N₁, hN₁⟩ ⟨N₂, hN₂⟩ hev
    refine ⟨N₁, fun n hn ↦ ?_⟩
    have hBn := hN₁ n hn (extZ (Z ξ)) hev fun v hv hy ↦ by
      dsimp only [extZ]; simp only [hv, ↓reduceDIte]; simpa [Y, Z] using hy
    have hBM := hN₁ (max N₁ N₂) (le_max_left _ _) (fun _ ↦ 0) (fun _ _ ↦ Even.zero)
      (fun _ _ _ ↦ rfl)
    have hlim : limitGameValue (X ξ) = gameValue N₂ (X ξ) := by
      rw [limitGameValue_def]
      exact limitGameValueAt_eq_of_eventually_eq (eventually_atTop.mpr ⟨N₂, fun k hk ↦ by
        rw [← gameValue_def]; exact hN₂ k hk⟩)
    rw [boundaryGameValueAt_def] at hBn hBM
    have h0M : horizonGameValue (fun _ ↦ 0) (2 * max N₁ N₂) (X ξ) (treeRoot d) =
        gameValue (max N₁ N₂) (X ξ) := by rw [gameValue_def, gameValueAt_def]
    exact hBn.trans (by rw [← hBM, h0M, hN₂ (max N₁ N₂) (le_max_right _ _), hlim])
  have hF_n : ∀ n : ℕ, (psiOp d)^[n] F i =
      ∫ ξ, (H (2 * n) (treeRoot d) ⁻¹' Iic i).indicator (1 : (I → ℤ) → ℝ) ξ ∂P := fun n ↦ by
    rw [integral_indicator_one ((hH_meas _ _ _ rfl) MeasurableSet.of_discrete)]
    simpa [treeRoot_def, intCdf_apply, Set.preimage] using
      (congrFun (hcdf_eq n (treeRoot d) (isEvenVertex_treeRoot d)) i).symm
  have hF_lim : limitGameCdf d i =
      ∫ ξ, ((limitGameValue ∘ X) ⁻¹' Iic i).indicator (1 : (I → ℤ) → ℝ) ξ ∂P := by
    rw [integral_indicator_one (((measurable_limitGameValue d).comp hX_meas)
        MeasurableSet.of_discrete),
      limitGameCdf_def, intCdf_apply, measureReal_def, measureReal_def, ← hX_law.map_eq,
      show {ω : CookieSpace d | limitGameValue ω ≤ i} = (@limitGameValue d) ⁻¹' Iic i from rfl,
      Measure.map_apply hX_meas ((measurable_limitGameValue d) MeasurableSet.of_discrete)]; rfl
  rw [show (fun n : ℕ ↦ (psiOp d)^[n] F i) = _ from funext hF_n, hF_lim]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦ (aestronglyMeasurable_const).indicator ((hH_meas _ _ _ rfl) MeasurableSet.of_discrete))
    (integrable_const 1) (fun n ↦ Eventually.of_forall fun ξ ↦ by
      by_cases h : H (2 * n) (treeRoot d) ξ ≤ i <;> simp [Set.indicator, h]) ?_
  filter_upwards [hae_conv] with ξ ⟨N, hN⟩
  exact tendsto_const_nhds.congr'
    (eventually_atTop.mpr ⟨N, fun n hn ↦ by simp [Set.indicator, hN n hn]⟩)

/-- **Quantitative stability of $F_\infty$ (`thm:stability`)**: for $d \ge 15$ and every even CDF
$F$ with $F(0) - F(-1) \ge 1 - \mathrm{stabilityEps}(d)$, $\Psi^n F \to F_\infty$ weakly. -/
theorem thm_stability_of_le {d : ℕ} (hd : 15 ≤ d) {F : ℤ → ℝ} (hF : IsEvenIntCdf F)
    (h0 : 1 - stabilityEps d ≤ F 0 - F (-1)) :
    Tendsto (fun n : ℕ ↦ probMeasureRealOfIntCdf ((psiOp d)^[n] F)
        (isEvenIntCdf_psiOp_iterate (by omega) hF n).isIntCdf) atTop
      (𝓝 (probMeasureRealOfIntCdf (limitGameCdf d) (isEvenIntCdf_limitGameCdf hd).isIntCdf)) :=
  (tendsto_probMeasureRealOfIntCdf_iff _ _).mpr fun i ↦
    tendsto_psiOp_iterate_of_atom_zero_ge hd hF h0 i

/-- **Stability of $F_\infty$ (`thm:stability`)**: for $d \ge 15$, there exists $\varepsilon > 0$
such that every even CDF $F$ with $F(0) - F(-1) \ge 1 - \varepsilon$ satisfies
$\Psi^n F \to F_\infty$ weakly in `ProbabilityMeasure ℝ`. -/
theorem thm_stability {d : ℕ} (hd : 15 ≤ d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ F : ℤ → ℝ, ∀ hF : IsEvenIntCdf F, 1 - ε ≤ F 0 - F (-1) →
      Tendsto (fun n : ℕ ↦ probMeasureRealOfIntCdf ((psiOp d)^[n] F)
          (isEvenIntCdf_psiOp_iterate (by omega) hF n).isIntCdf) atTop
        (𝓝 (probMeasureRealOfIntCdf (limitGameCdf d) (isEvenIntCdf_limitGameCdf hd).isIntCdf)) :=
  ⟨stabilityEps d, stabilityEps_pos hd, fun _ hF h0 ↦ thm_stability_of_le hd hF h0⟩

/-! ### 4. One-Step Bootstrapping (`thm:bootstrap`) -/

/-- One-step atom lower bound for $\Psi F$ at $0$ for an arbitrary even integer CDF $F$. -/
theorem psiOp_atom_zero_ge {d : ℕ} (hd : 1 ≤ d) {F : ℤ → ℝ} (hF : IsEvenIntCdf F) :
    (1 - (1 - (F 0 - F (-1)) / 2) ^ d) ^ d -
        (1 - (1 / 2) * (F 0 - F (-1)) ^ d * (1 - (2 : ℝ)⁻¹ ^ d)) ^ d ≤
      psiOp d F 0 - psiOp d F (-1) := by
  set a : ℝ := F (-1); set b : ℝ := F 0; set p : ℝ := b - a
  have ha0 := hF.isIntCdf.nonneg (-1); have hb1 := hF.isIntCdf.le_one 0
  have hab : a ≤ b := hF.isIntCdf.monotone (by decide : (-1 : ℤ) ≤ 0)
  have hp0 : 0 ≤ p := sub_nonneg.mpr hab; have hp1 : p ≤ 1 - a := by dsimp [p]; linarith
  have hFm2 : F (-2) = a := by simpa using (hF.apply_two_mul_add_one (-1)).symm
  have hF1 : F 1 = b := by simpa using hF.apply_two_mul_add_one 0
  have hFm3 : F (-3) ≤ a := hF.isIntCdf.monotone (by decide : (-3 : ℤ) ≤ -1)
  set G := phiPrimeOp d F with hG_def
  have hG : IsIntCdf G := isIntCdf_phiPrimeOp hd hF.isIntCdf
  have hGm1 : G (-1) = 1 - (1 - a - p / 2) ^ d := by
    rw [hG_def, phiPrimeOp_apply]; norm_num; rw [hFm2]; dsimp [a, b, p]; ring
  have hG0 : G 0 = G (-1) := by
    rw [hG_def, phiPrimeOp_apply, phiPrimeOp_apply]; norm_num; rw [hFm2, hF1]
  have hGm2_le : G (-2) ≤ 1 - (1 - a) ^ d := by
    rw [hG_def, phiPrimeOp_apply]; norm_num
    have hle : 1 - a ≤ 1 - (F (-3) + F (-1)) / 2 := by dsimp [a]; linarith
    linarith [pow_le_pow_left₀ (by dsimp [a]; linarith) hle d]
  have hdiff_pow : p ^ d - (p / 2) ^ d ≤ (1 - a) ^ d - (1 - a - p / 2) ^ d := by
    have h1 := geom_sum₂_mul (1 - a) (1 - a - p / 2) d
    have h2 := geom_sum₂_mul p (p / 2) d
    rw [show (1 - a) - (1 - a - p / 2) = p / 2 by ring] at h1
    rw [show p - p / 2 = p / 2 by ring] at h2; rw [← h1, ← h2]
    refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun k _ ↦ mul_le_mul
      (pow_le_pow_left₀ hp0 hp1 k) (pow_le_pow_left₀ (by linarith) (by linarith) _)
      (by positivity) (pow_nonneg (by linarith) k)) (by linarith)
  have hG_diff : p ^ d * (1 - (2 : ℝ)⁻¹ ^ d) ≤ G (-1) - G (-2) := by
    have : p ^ d - (p / 2) ^ d = p ^ d * (1 - (2 : ℝ)⁻¹ ^ d) := by
      rw [div_eq_mul_inv, mul_pow]; ring
    linarith
  have hpsi0 : (1 - (1 - p / 2) ^ d) ^ d ≤ psiOp d F 0 := by
    rw [psiOp_def, ← hG_def, phiOp_apply]; norm_num
    refine pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith)))
      ((by
        rw [hGm1]
        exact sub_le_sub_left (pow_le_pow_left₀ (by linarith) (by linarith) d) (1 : ℝ) :
        1 - (1 - p / 2) ^ d ≤ G (-1)).trans
        (by linarith [hG.monotone (by decide : (-1 : ℤ) ≤ 1)])) d
  have hpsim1 : psiOp d F (-1) ≤ (1 - (1 / 2) * p ^ d * (1 - (2 : ℝ)⁻¹ ^ d)) ^ d := by
    rw [psiOp_def, ← hG_def, phiOp_apply]; norm_num [hG0]
    exact pow_le_pow_left₀ (by linarith [hG.nonneg (-2), hG.nonneg (-1)])
      (by linarith [hG.le_one (-1)]) d
  linarith

/-- One-step atom lower bound for $\Psi F$ at $0$ when $F$ is supported on $\mathbb{Z}_{\ge 0}$
(i.e. $F(-1) = 0$). -/
theorem psiOp_atom_zero_ge_of_nonneg {d : ℕ} (hd : 1 ≤ d) {F : ℤ → ℝ} (hF : IsEvenIntCdf F)
    (hsupp : F (-1) = 0) :
    1 - (d : ℝ) * (1 - (F 0 - F (-1)) / 2) ^ d - (2 : ℝ)⁻¹ ^ d ≤
      psiOp d F 0 - psiOp d F (-1) := by
  set p : ℝ := F 0 - F (-1)
  have hp0 : 0 ≤ p := sub_nonneg.mpr (hF.isIntCdf.monotone (by decide : (-1 : ℤ) ≤ 0))
  have hp1 : p ≤ 1 := by dsimp [p]; linarith [hF.isIntCdf.le_one 0, hsupp]
  have hFm2 : F (-2) = 0 := by simpa [hsupp] using (hF.apply_two_mul_add_one (-1)).symm
  have hFm3 : F (-3) = 0 := le_antisymm
    ((hF.isIntCdf.monotone (by decide : (-3 : ℤ) ≤ -1)).trans_eq hsupp) (hF.isIntCdf.nonneg (-3))
  have hF1 : F 1 = F 0 := by simpa using hF.apply_two_mul_add_one 0
  set G := phiPrimeOp d F with hG_def
  have hG : IsIntCdf G := isIntCdf_phiPrimeOp hd hF.isIntCdf
  have hGm1 : G (-1) = 1 - (1 - p / 2) ^ d := by
    rw [hG_def, phiPrimeOp_apply]; norm_num [hFm2]; congr 2; dsimp [p]; linarith
  have hG0 : G 0 = G (-1) := by
    rw [hG_def, phiPrimeOp_apply, phiPrimeOp_apply]; norm_num [hFm2, hF1, hsupp]
  have hGm2 : G (-2) = 0 := by rw [hG_def, phiPrimeOp_apply]; norm_num [hFm3, hsupp]
  have hpsi0 : G (-1) ^ d ≤ psiOp d F 0 := by
    rw [psiOp_def, ← hG_def, phiOp_apply]; norm_num
    exact pow_le_pow_left₀ (hG.nonneg (-1))
      (by linarith [hG.monotone (by decide : (-1 : ℤ) ≤ 1)]) d
  have hpsim1 : psiOp d F (-1) = G (-1) ^ d * (2 : ℝ)⁻¹ ^ d := by
    rw [psiOp_def, ← hG_def, phiOp_apply]; norm_num [hGm2, hG0, div_eq_mul_inv, mul_pow]
  have hbern : 1 - (d : ℝ) * (1 - p / 2) ^ d ≤ G (-1) ^ d := by
    rw [hGm1]; have : (1 - p / 2) ^ d ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    simpa [sub_eq_add_neg, mul_neg] using
      one_add_mul_le_pow (a := -((1 - p / 2) ^ d)) (by linarith) d
  have hGpow_le1 : G (-1) ^ d ≤ 1 := pow_le_one₀ (hG.nonneg (-1)) (hG.le_one (-1))
  have h2pow_nn : 0 ≤ (2 : ℝ)⁻¹ ^ d := by positivity
  nlinarith

private lemma tendsto_psiOp_iterate_of_one_step {d : ℕ} (hd : 15 ≤ d) {F : ℤ → ℝ}
    (hF : IsEvenIntCdf F) (h1 : 1 - stabilityEps d ≤ psiOp d F 0 - psiOp d F (-1)) :
    Tendsto (fun n : ℕ ↦ probMeasureRealOfIntCdf ((psiOp d)^[n] F)
        (isEvenIntCdf_psiOp_iterate (by omega) hF n).isIntCdf) atTop
      (𝓝 (probMeasureRealOfIntCdf (limitGameCdf d) (isEvenIntCdf_limitGameCdf hd).isIntCdf)) := by
  rw [tendsto_probMeasureRealOfIntCdf_iff]; intro i; rw [← tendsto_add_atTop_iff_nat 1]
  simpa only [Function.iterate_succ_apply] using
    tendsto_psiOp_iterate_of_atom_zero_ge hd (isEvenIntCdf_psiOp (by omega) hF) h1 i

private lemma tendsto_rpow_mul_exp_neg_nat {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Tendsto (fun d : ℕ ↦ (d : ℝ) ^ k * Real.exp (-c * (d : ℝ))) atTop (𝓝 0) := by
  have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (Filter.Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop)).const_mul (c ^ k)⁻¹
  rw [mul_zero] at h2; refine h2.congr fun d ↦ ?_; dsimp only [Function.comp_def]
  rw [mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k hc.ne'), one_mul, neg_mul]

private lemma eventually_pow_mul_le_inv_600 {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (k : ℕ) :
    ∀ᶠ d : ℕ in atTop, (d : ℝ) ^ k * r ^ d ≤ 1 / (600 * (d : ℝ) ^ (2 : ℕ)) := by
  have hc : 0 < Real.log r⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hr0, hr1⟩)
  have h0 := (tendsto_rpow_mul_exp_neg_nat hc (k + 2)).const_mul 600
  rw [mul_zero] at h0
  filter_upwards [eventually_ge_atTop 1, h0.eventually (Iio_mem_nhds zero_lt_one)] with d hd hlt
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hr : r ^ d = Real.exp (-Real.log r⁻¹ * (d : ℝ)) := by
    rw [neg_mul, mul_comm, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (inv_pos.mpr hr0),
      ← inv_pow, inv_inv]
  rw [le_div_iff₀ (by positivity : 0 < 600 * (d : ℝ) ^ (2 : ℕ)), hr]
  have : (d : ℝ) ^ k * Real.exp (-Real.log r⁻¹ * (d : ℝ)) * (600 * (d : ℝ) ^ (2 : ℕ)) =
      600 * ((d : ℝ) ^ (k + 2) * Real.exp (-Real.log r⁻¹ * (d : ℝ))) := by rw [pow_add]; ring
  linarith

private lemma pow_one_sub_le_rpow {d : ℕ} (hd0 : (0 : ℝ) < (d : ℝ)) {a c : ℝ}
    (ha : a ≤ 1) (hc : c * (Real.log (d : ℝ) / (d : ℝ)) ≤ a) :
    (1 - a) ^ d ≤ (d : ℝ) ^ (-c) := calc
  (1 - a) ^ d ≤ (Real.exp (-a)) ^ d :=
      pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-a)]) d
  _ = Real.exp (-((d : ℝ) * a)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  _ ≤ Real.exp (-c * Real.log (d : ℝ)) := Real.exp_le_exp.mpr <| by
      have := mul_le_mul_of_nonneg_left hc hd0.le
      have : (d : ℝ) * (c * (Real.log (d : ℝ) / (d : ℝ))) = c * Real.log (d : ℝ) := by
        field_simp [hd0.ne']
      linarith
  _ = (d : ℝ) ^ (-c) := by rw [Real.rpow_def_of_pos hd0]; congr 1; ring

/-- **Bootstrapped stability (`thm:bootstrap`)**: for sufficiently large $d$,
$\Psi^n F \to F_\infty$ weakly whenever either (1) $F$ is an even CDF with atom at $0$ at least
$1 - (\log d - \log(5 \log d)) / d$, or (2) $F$ is an even CDF supported on $\mathbb{Z}_{\ge 0}$
($F(-1) = 0$) with atom at $0$ at least $7 \log d / d$. -/
theorem thm_bootstrap :
    ∃ D₀ : ℕ, ∃ hD₀ : 15 ≤ D₀, ∀ d : ℕ, ∀ hd : D₀ ≤ d, ∀ F : ℤ → ℝ, ∀ hF : IsEvenIntCdf F,
      (1 - (Real.log (d : ℝ) - Real.log (5 * Real.log (d : ℝ))) / (d : ℝ) ≤ F 0 - F (-1) →
        Tendsto (fun n : ℕ ↦ probMeasureRealOfIntCdf ((psiOp d)^[n] F)
            (isEvenIntCdf_psiOp_iterate (by omega) hF n).isIntCdf) atTop
          (𝓝 (probMeasureRealOfIntCdf (limitGameCdf d)
            (isEvenIntCdf_limitGameCdf (by omega)).isIntCdf))) ∧
      (F (-1) = 0 → 7 * Real.log (d : ℝ) / (d : ℝ) ≤ F 0 - F (-1) →
        Tendsto (fun n : ℕ ↦ probMeasureRealOfIntCdf ((psiOp d)^[n] F)
            (isEvenIntCdf_psiOp_iterate (by omega) hF n).isIntCdf) atTop
          (𝓝 (probMeasureRealOfIntCdf (limitGameCdf d)
            (isEvenIntCdf_limitGameCdf (by omega)).isIntCdf))) := by
  have hlog2_d : Tendsto (fun d : ℕ ↦ (Real.log (d : ℝ)) ^ (2 : ℕ) / (d : ℝ)) atTop (𝓝 0) := by
    have hsq := ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
      |>.comp tendsto_natCast_atTop_atTop).pow 2
    rw [zero_pow (by decide : (2 : ℕ) ≠ 0)] at hsq
    refine hsq.congr' (eventually_atTop.mpr ⟨1, fun d hd ↦ ?_⟩)
    have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    dsimp only [Function.comp_def]
    rw [div_pow, ← Real.rpow_natCast ((d : ℝ) ^ (1 / 2 : ℝ)), ← Real.rpow_mul hd0.le]; norm_num
  have hlog_d : Tendsto (fun d : ℕ ↦ Real.log (d : ℝ) / (d : ℝ)) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero.congr fun x ↦ by
      rw [Real.rpow_one] : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0)).comp
      tendsto_natCast_atTop_atTop
  have hrpow_small : ∀ {α : ℝ}, 0 < α → ∀ᶠ d : ℕ in atTop, 600 * (d : ℝ) ^ (-α) ≤ 1 :=
    fun {α} hα ↦
      ((by simpa using ((tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop).const_mul 600
        : Tendsto (fun d : ℕ ↦ 600 * (d : ℝ) ^ (-α)) atTop (𝓝 0)).eventually
        (Iio_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  have hev_all : ∀ᶠ d : ℕ in atTop,
      20 ≤ d ∧ 1 ≤ Real.log (d : ℝ) ∧ 5 * Real.log (d : ℝ) ≤ (d : ℝ) ∧
      Real.log (d : ℝ) / (d : ℝ) ≤ 1 / 2 ∧ 2 * (Real.log (d : ℝ)) ^ (2 : ℕ) / (d : ℝ) ≤ 1 / 10 ∧
      (2 : ℝ)⁻¹ ^ d ≤ 1 / 10 ∧ 600 * (d : ℝ) ^ (-(1 / 40 : ℝ)) ≤ 1 ∧
      600 * (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 ∧
      (d : ℝ) * (3 / 4 : ℝ) ^ d ≤ 1 / (600 * (d : ℝ) ^ (2 : ℕ)) ∧
      (2 : ℝ)⁻¹ ^ d ≤ 1 / (600 * (d : ℝ) ^ (2 : ℕ)) := by
    filter_upwards [eventually_ge_atTop 20,
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_gt_atTop (1 : ℝ))).mono fun _ h ↦ h.le,
      hlog_d.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 5)),
      hlog2_d.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 20)),
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (2 : ℝ)⁻¹ < 1)).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10)),
      hrpow_small (show (0 : ℝ) < 1 / 40 by norm_num),
      hrpow_small (show (0 : ℝ) < 1 / 2 by norm_num),
      eventually_pow_mul_le_inv_600 (r := 3 / 4) (by norm_num) (by norm_num) 1,
      eventually_pow_mul_le_inv_600 (r := 2⁻¹) (by norm_num) (by norm_num) 0] with
      d hd20 hlog1 hlog5 hlog2 h210 h40 h2r h34 h2s
    have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    exact ⟨hd20, hlog1, by linarith [(div_lt_iff₀ hd0).mp hlog5], by linarith,
      by rw [mul_div_assoc]; linarith, h210.le, h40, h2r, by simpa using h34, by simpa using h2s⟩
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.mp hev_all
  refine ⟨max D₀ 20, by omega, fun d hd F hF ↦ ?_⟩
  obtain ⟨hd20, hlog1, h5log, hlog_half, hlog2_10, h2_10, h600_40, h600_2, h34, h2small⟩ :=
    hD₀ d (le_trans (le_max_left _ _) hd)
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have heps := inv_300_sq_le_stabilityEps hd20
  have h600_add : 1 / (600 * (d : ℝ) ^ (2 : ℕ)) + 1 / (600 * (d : ℝ) ^ (2 : ℕ)) =
      1 / (300 * (d : ℝ) ^ (2 : ℕ)) := by ring
  set p : ℝ := F 0 - F (-1)
  have hp1 : p ≤ 1 := by linarith [hF.isIntCdf.le_one 0, hF.isIntCdf.nonneg (-1)]
  refine ⟨fun hp_ge ↦ tendsto_psiOp_iterate_of_one_step (by omega) hF ?_,
    fun hsupp hp_ge ↦ tendsto_psiOp_iterate_of_one_step (by omega) hF ?_⟩
  · set u : ℝ := Real.log (d : ℝ) - Real.log (5 * Real.log (d : ℝ)); set x : ℝ := u / (d : ℝ)
    have hu_nn : 0 ≤ u := sub_nonneg.mpr (Real.log_le_log (by linarith) h5log)
    have hu_le : u ≤ Real.log (d : ℝ) := sub_le_self _ (Real.log_nonneg (by linarith))
    have hx_nn : 0 ≤ x := div_nonneg hu_nn hd0.le
    have hx_half : x ≤ 1 / 2 := (div_le_div_of_nonneg_right hu_le hd0.le).trans hlog_half
    have hp0 : 0 ≤ p := by linarith
    have h1x_ge : Real.exp (-x - 2 * x ^ (2 : ℕ)) ≤ 1 - x := by
      rw [show -x - 2 * x ^ (2 : ℕ) = -(x + 2 * x ^ (2 : ℕ)) by ring, Real.exp_neg,
        inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      exact (by nlinarith : 1 ≤ (1 - x) * (1 + x + 2 * x ^ (2 : ℕ))).trans
        (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (x + 2 * x ^ (2 : ℕ))])
          (by linarith))
    have hpd_ge : (5 * Real.log (d : ℝ) / (d : ℝ)) * (9 / 10 : ℝ) ≤ p ^ d := by
      have h1 : Real.exp (-u - 2 * u ^ (2 : ℕ) / (d : ℝ)) ≤ p ^ d := by
        have hstep := pow_le_pow_left₀ (Real.exp_pos _).le (h1x_ge.trans hp_ge) d
        rw [← Real.exp_nat_mul] at hstep
        exact (le_of_eq (by congr 1; dsimp [x]; field_simp [hd0.ne'])).trans hstep
      have hexp_u : Real.exp (-u) = 5 * Real.log (d : ℝ) / (d : ℝ) := by
        dsimp [u]; rw [neg_sub, Real.exp_sub, Real.exp_log (by linarith), Real.exp_log hd0]
      have hu2 : 2 * u ^ (2 : ℕ) / (d : ℝ) ≤ 1 / 10 := by
        have := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu_nn hu_le 2) (by norm_num : (0 : ℝ) ≤ 2))
          hd0.le
        linarith
      calc (5 * Real.log (d : ℝ) / (d : ℝ)) * (9 / 10 : ℝ)
        _ ≤ Real.exp (-u) * Real.exp (-(2 * u ^ (2 : ℕ) / (d : ℝ))) := by
            rw [hexp_u]; exact mul_le_mul_of_nonneg_left
              (by linarith [Real.add_one_le_exp (-(2 * u ^ (2 : ℕ) / (d : ℝ)))]) (by positivity)
        _ = Real.exp (-u - 2 * u ^ (2 : ℕ) / (d : ℝ)) := by rw [← Real.exp_add, sub_eq_add_neg]
        _ ≤ p ^ d := h1
    have hterm2 : (1 - (1 / 2) * p ^ d * (1 - (2 : ℝ)⁻¹ ^ d)) ^ d ≤
        1 / (600 * (d : ℝ) ^ (2 : ℕ)) := by
      have harg_ge : (81 / 40 : ℝ) * (Real.log (d : ℝ) / (d : ℝ)) ≤
          (1 / 2) * p ^ d * (1 - (2 : ℝ)⁻¹ ^ d) := by
        have hmul := mul_le_mul hpd_ge (by linarith : (9 / 10 : ℝ) ≤ 1 - (2 : ℝ)⁻¹ ^ d)
          (by norm_num) (pow_nonneg hp0 d)
        have h_eq : (1 / 2 : ℝ) * (5 * Real.log (d : ℝ) / (d : ℝ) * (9 / 10) * (9 / 10)) =
            (81 / 40) * (Real.log (d : ℝ) / (d : ℝ)) := by ring
        rw [mul_assoc]; linarith
      have harg_le1 : (1 / 2) * p ^ d * (1 - (2 : ℝ)⁻¹ ^ d) ≤ 1 := by
        nlinarith [pow_le_one₀ (n := d) hp0 hp1, pow_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) d]
      refine (pow_one_sub_le_rpow hd0 harg_le1 harg_ge).trans ?_
      rw [le_div_iff₀ (by positivity : 0 < 600 * (d : ℝ) ^ (2 : ℕ))]
      have hmul : (d : ℝ) ^ (-(81 / 40 : ℝ)) * (600 * (d : ℝ) ^ (2 : ℕ)) =
          600 * (d : ℝ) ^ (-(1 / 40 : ℝ)) := by
        rw [show (d : ℝ) ^ (2 : ℕ) = (d : ℝ) ^ (2 : ℝ) from by rw [← Real.rpow_natCast]; norm_num,
          show (d : ℝ) ^ (-(81 / 40 : ℝ)) * (600 * (d : ℝ) ^ (2 : ℝ)) =
            600 * ((d : ℝ) ^ (-(81 / 40 : ℝ)) * (d : ℝ) ^ (2 : ℝ)) by ring, ← Real.rpow_add hd0]
        norm_num
      linarith
    have hterm1 : 1 - 1 / (600 * (d : ℝ) ^ (2 : ℕ)) ≤ (1 - (1 - p / 2) ^ d) ^ d := by
      have h1p : (1 - p / 2) ^ d ≤ (3 / 4 : ℝ) ^ d :=
        pow_le_pow_left₀ (by linarith) (by linarith) d
      have hbern : 1 - (d : ℝ) * (1 - p / 2) ^ d ≤ (1 - (1 - p / 2) ^ d) ^ d := by
        have : (1 - p / 2) ^ d ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        simpa [sub_eq_add_neg, mul_neg] using
          one_add_mul_le_pow (a := -((1 - p / 2) ^ d)) (by linarith) d
      nlinarith
    linarith [psiOp_atom_zero_ge (by omega : 1 ≤ d) hF]
  · have hterm1 : (d : ℝ) * (1 - p / 2) ^ d ≤ 1 / (600 * (d : ℝ) ^ (2 : ℕ)) := by
      have hle_exp : (1 - p / 2) ^ d ≤ (d : ℝ) ^ (-(7 / 2 : ℝ)) :=
        pow_one_sub_le_rpow hd0 (by linarith) (by
          have h_eq : (7 / 2 : ℝ) * (Real.log (d : ℝ) / (d : ℝ)) =
              (7 * Real.log (d : ℝ) / (d : ℝ)) / 2 := by ring
          linarith)
      rw [le_div_iff₀ (by positivity : 0 < 600 * (d : ℝ) ^ (2 : ℕ))]
      have h1 := mul_le_mul_of_nonneg_left hle_exp hd0.le
      have hmul : (d : ℝ) * (d : ℝ) ^ (-(7 / 2 : ℝ)) * (600 * (d : ℝ) ^ (2 : ℕ)) =
          600 * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have hstep : (d : ℝ) * (d : ℝ) ^ (-(7 / 2 : ℝ)) * (600 * (d : ℝ) ^ (2 : ℕ)) =
            600 * (((d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ (-(7 / 2 : ℝ))) * (d : ℝ) ^ (2 : ℝ)) := by
          rw [Real.rpow_one, show (d : ℝ) ^ (2 : ℝ) = (d : ℝ) ^ (2 : ℕ) from by
            rw [← Real.rpow_natCast]; norm_num]; ring
        rw [hstep, ← Real.rpow_add hd0, ← Real.rpow_add hd0]; norm_num
      have : 0 ≤ 600 * (d : ℝ) ^ (2 : ℕ) := by positivity
      nlinarith
    linarith [psiOp_atom_zero_ge_of_nonneg (by omega : 1 ≤ d) hF hsupp]

/-! ### 5. Sup-Norm Stability (`rem:stability`, Theorem 1.4(iii)) & Phase Transition -/

/-- Quantitative lower bound on the atom of $F_\infty$ at $0$ (`rem:stability`, via
`lem:K-prob-bound`): $\Pr(V_\infty = 0) \ge 1 - \frac{r}{1 - r}$ where
$r = 3 e d \cdot 2^{-(d-1)/2}$. -/
theorem limitGameCdf_atom_zero_ge {d : ℕ} (hd : 15 ≤ d) :
    1 - ((3 * Real.exp 1 * (d : ℝ)) * (2 : ℝ) ^ (-((d : ℝ) - 1) / 2)) /
        (1 - (3 * Real.exp 1 * (d : ℝ)) * (2 : ℝ) ^ (-((d : ℝ) - 1) / 2)) ≤
      limitGameCdf d 0 - limitGameCdf d (-1) := by
  let r : ℝ := (3 * Real.exp 1 * (d : ℝ)) * (2 : ℝ) ^ (-((d : ℝ) - 1) / 2)
  have hm0 : MeasurableSet {ω : CookieSpace d | limitGameValue ω = 0} :=
    (measurable_limitGameValue d) (measurableSet_singleton 0)
  have hcompl : 1 - (limitGameCdf d 0 - limitGameCdf d (-1)) =
      (cookieMeasure d).real {ω : CookieSpace d | limitGameValue ω ≠ 0} := by
    rw [limitGameCdf_def, intCdf_apply, intCdf_apply,
      show {ω : CookieSpace d | limitGameValue ω ≤ 0} =
        {ω : CookieSpace d | limitGameValue ω ≤ -1} ∪
          {ω : CookieSpace d | limitGameValue ω = 0} by ext ω; simp; omega,
      measureReal_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
        change _ ≤ -1 at h1; change _ = 0 at h2; omega) hm0,
      add_sub_cancel_left, show {ω : CookieSpace d | limitGameValue ω ≠ 0} =
        {ω : CookieSpace d | limitGameValue ω = 0}ᶜ from rfl, probReal_compl_eq_one_sub hm0]
  have hsub_ae : ({ω : CookieSpace d | limitGameValue ω ≠ 0} : Set (CookieSpace d)) ≤ᵐ[
      cookieMeasure d] ⋃ N : ℕ, {η : CookieSpace d | 0 < (finiteDefectRootComp N η).card} := by
    filter_upwards [ae_forall_isCookieVal_edgeCookie d] with ω hω hne
    have hmem : treeRoot d ∈ defectRootComp ω := by
      by_contra hnot
      rw [defectRootComp_def, rootConnectedComp_def] at hnot
      have hnotS : treeRoot d ∉ totalDefectSet ω := fun hS ↦ hnot fun u hu ↦
        (by simpa [treeRoot_def] using List.prefix_nil.mp (by simpa [treeRoot_def] using hu) :
          u = treeRoot d) ▸ hS
      exact hne <| by
        rw [limitGameValue_def]
        exact limitGameValueAt_eq_of_eventually_eq (Eventually.of_forall fun n ↦ by
          simpa [treeRoot_def] using gameValueAt_eq_default_of_notMem_totalDefectSet (by omega) hω
            hnotS (by simp [treeRoot_def]))
    obtain ⟨N, hN⟩ := mem_defectRootComp_iff_exists_finiteDefectRootComp.mp hmem
    exact Set.mem_iUnion.mpr ⟨N, Finset.card_pos.mpr ⟨treeRoot d, hN⟩⟩
  have hlim : Tendsto
      (fun N : ℕ ↦ (cookieMeasure d).real {η : CookieSpace d | 0 < (finiteDefectRootComp N η).card})
      atTop (𝓝 ((cookieMeasure d).real
        (⋃ N : ℕ, {η : CookieSpace d | 0 < (finiteDefectRootComp N η).card}))) := by
    simpa [measureReal_def, Function.comp_def] using
      (ENNReal.tendsto_toReal (measure_ne_top (cookieMeasure d) _)).comp
        (tendsto_measure_iUnion_atTop
          (s := fun N : ℕ ↦ {η : CookieSpace d | 0 < (finiteDefectRootComp N η).card})
          fun _ _ hMN _ h ↦
            lt_of_lt_of_le h (Finset.card_le_card (finiteDefectRootComp_mono hMN _)))
  have hne_le : (cookieMeasure d).real {ω : CookieSpace d | limitGameValue ω ≠ 0} ≤ r / (1 - r) :=
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)).trans
      (le_of_tendsto hlim (Eventually.of_forall fun N ↦ by
        simpa [r, pow_one] using prob_finiteDefectRootComp_card_gt_le hd N 0))
  linarith

/-- **Sup-norm stability of $F_\infty$ (`rem:stability`)**: for all sufficiently large $d$, there
exists $\delta > 0$ such that every even CDF $F$ within sup-norm distance $\delta$ of $F_\infty$
satisfies $\Psi^n F \to F_\infty$ weakly in `ProbabilityMeasure ℝ`. -/
theorem rem_stability_sup_norm :
    ∃ D₀ : ℕ, ∃ hD₀ : 15 ≤ D₀, ∀ d : ℕ, ∀ hd : D₀ ≤ d,
      ∃ δ : ℝ, 0 < δ ∧ ∀ F : ℤ → ℝ, ∀ hF : IsEvenIntCdf F,
        (∀ i : ℤ, |F i - limitGameCdf d i| ≤ δ) →
        Tendsto (fun n : ℕ ↦ probMeasureRealOfIntCdf ((psiOp d)^[n] F)
            (isEvenIntCdf_psiOp_iterate (by omega) hF n).isIntCdf) atTop
          (𝓝 (probMeasureRealOfIntCdf (limitGameCdf d)
            (isEvenIntCdf_limitGameCdf (by omega)).isIntCdf)) := by
  have hr_lim : Tendsto
      (fun d : ℕ ↦ 600 * (d : ℝ) ^ (2 : ℕ) *
        ((3 * Real.exp 1 * (d : ℝ)) * (2 : ℝ) ^ (-((d : ℝ) - 1) / 2))) atTop (𝓝 0) := by
    have h0 := (tendsto_rpow_mul_exp_neg_nat
      (div_pos (Real.log_pos one_lt_two) two_pos) 3).const_mul (1800 * Real.exp 1 * Real.sqrt 2)
    rw [mul_zero] at h0; refine h0.congr fun d ↦ ?_
    rw [show (2 : ℝ) ^ (-((d : ℝ) - 1) / 2) = Real.sqrt 2 * Real.exp (-(Real.log 2 / 2) * (d : ℝ))
      by rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos two_pos,
        ← Real.exp_add]; congr 1; ring]; ring
  have hev : ∀ᶠ d : ℕ in atTop, 20 ≤ d ∧
      ((3 * Real.exp 1 * (d : ℝ)) * (2 : ℝ) ^ (-((d : ℝ) - 1) / 2)) /
        (1 - (3 * Real.exp 1 * (d : ℝ)) * (2 : ℝ) ^ (-((d : ℝ) - 1) / 2)) < stabilityEps d := by
    filter_upwards [eventually_ge_atTop 20,
      hr_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with d hd hlt
    set r : ℝ := (3 * Real.exp 1 * (d : ℝ)) * (2 : ℝ) ^ (-((d : ℝ) - 1) / 2)
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    have hr_nn : 0 ≤ r := by dsimp [r]; positivity
    have hr_half : r < 1 / 2 := by nlinarith [show (1 : ℝ) ≤ 600 * (d : ℝ) ^ (2 : ℕ) by nlinarith]
    refine ⟨hd, (?_ : r / (1 - r) < 1 / (300 * (d : ℝ) ^ (2 : ℕ))).trans_le
      (inv_300_sq_le_stabilityEps hd)⟩
    rw [div_lt_div_iff₀ (by linarith) (by positivity)]; nlinarith
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.mp hev
  refine ⟨max D₀ 20, by omega, fun d hd ↦ ?_⟩
  obtain ⟨_, hlt⟩ := hD₀ d (le_trans (le_max_left _ _) hd)
  set r : ℝ := (3 * Real.exp 1 * (d : ℝ)) * (2 : ℝ) ^ (-((d : ℝ) - 1) / 2)
  refine ⟨(stabilityEps d - r / (1 - r)) / 2, by linarith, fun F hF hsup ↦
    thm_stability_of_le (by omega) hF (by
      linarith [abs_le.mp (hsup 0), abs_le.mp (hsup (-1)),
        limitGameCdf_atom_zero_ge (by omega : 15 ≤ d)])⟩

/-- **Sup-norm stability and isolatedness of the symmetric fixed point**: for all sufficiently
large $d$, $F_\infty$ is an even fixed point of $\Psi$ satisfying $\Phi' F_\infty = R F_\infty$
that is stable (and hence isolated) in the sup norm. -/
theorem thm_fixed_points_iii_stable :
    ∃ D₀ : ℕ, ∃ hD₀ : 15 ≤ D₀, ∀ d : ℕ, ∀ hd : D₀ ≤ d,
      IsEvenIntCdf (limitGameCdf d) ∧ psiOp d (limitGameCdf d) = limitGameCdf d ∧
      phiPrimeOp d (limitGameCdf d) = reflectOp (limitGameCdf d) ∧
      ∃ δ : ℝ, 0 < δ ∧
        (∀ F : ℤ → ℝ, ∀ hF : IsEvenIntCdf F, (∀ i : ℤ, |F i - limitGameCdf d i| ≤ δ) →
          Tendsto (fun n : ℕ ↦ probMeasureRealOfIntCdf ((psiOp d)^[n] F)
              (isEvenIntCdf_psiOp_iterate (by omega) hF n).isIntCdf) atTop
            (𝓝 (probMeasureRealOfIntCdf (limitGameCdf d)
              (isEvenIntCdf_limitGameCdf (by omega)).isIntCdf))) ∧
        (∀ F : ℤ → ℝ, IsEvenIntCdf F → psiOp d F = F →
          (∀ i : ℤ, |F i - limitGameCdf d i| ≤ δ) → F = limitGameCdf d) := by
  obtain ⟨D₀, hD₀15, hstab⟩ := rem_stability_sup_norm
  refine ⟨D₀, hD₀15, fun d hd ↦ ?_⟩
  obtain ⟨δ, hδ, hconv⟩ := hstab d hd
  refine ⟨isEvenIntCdf_limitGameCdf (by omega), psiOp_limitGameCdf_eq (by omega),
    phiPrimeOp_limitGameCdf_eq_reflectOp (by omega), δ, hδ, hconv, fun F hF hfix hsup ↦ ?_⟩
  have hpt := (tendsto_probMeasureRealOfIntCdf_iff _ _).mp (hconv F hF hsup)
  funext i; have hpti := hpt i
  rw [show (fun n : ℕ ↦ (psiOp d)^[n] F i) = fun _ ↦ F i from
    funext fun n ↦ congrFun (Function.iterate_fixed hfix n) i] at hpti
  exact tendsto_nhds_unique tendsto_const_nhds hpti

/-- The even integer CDF taking value $0$ with probability $p$ and value $2$ with probability
$1 - p$ (`rem:random-boundary`). -/
def bernoulliZeroTwoCdf (p : ℝ) (i : ℤ) : ℝ :=
  if 2 ≤ i then 1 else if 0 ≤ i then p else 0

theorem bernoulliZeroTwoCdf_def (p : ℝ) :
    bernoulliZeroTwoCdf p = fun i : ℤ ↦ if 2 ≤ i then 1 else if 0 ≤ i then p else 0 := by rfl

@[simp, grind =]
theorem bernoulliZeroTwoCdf_apply (p : ℝ) (i : ℤ) :
    bernoulliZeroTwoCdf p i = if 2 ≤ i then 1 else if 0 ≤ i then p else 0 := by rfl

/-- For $p \in [0, 1]$, `bernoulliZeroTwoCdf p` is an even integer CDF. -/
theorem isEvenIntCdf_bernoulliZeroTwoCdf {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    IsEvenIntCdf (bernoulliZeroTwoCdf p) := by
  refine (isEvenIntCdf_def _).mpr ⟨(isIntCdf_def _).mpr ⟨fun i j hij ↦ by
      simp only [bernoulliZeroTwoCdf_apply]; split_ifs <;> linarith [hp.1, hp.2],
    tendsto_const_nhds.congr' (eventually_atBot.mpr ⟨-1, fun i hi ↦ by
      simp only [bernoulliZeroTwoCdf_apply, show ¬(2 : ℤ) ≤ i by omega,
        show ¬(0 : ℤ) ≤ i by omega, ↓reduceIte]⟩),
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨2, fun i hi ↦ by
      simp only [bernoulliZeroTwoCdf_apply, hi, ↓reduceIte]⟩)⟩,
    fun i ↦ by simp only [bernoulliZeroTwoCdf_apply]; split_ifs <;> first | rfl | omega⟩

private lemma psiOp_iterate_invShiftOp_two (d : ℕ) (G : ℤ → ℝ) (n : ℕ) :
    (psiOp d)^[n] (invShiftOp (invShiftOp G)) = invShiftOp (invShiftOp ((psiOp d)^[n] G)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, psiOp_invShiftOp, psiOp_invShiftOp,
      Function.iterate_succ_apply']

private lemma isEvenIntCdf_shiftOp_two {F : ℤ → ℝ} (hF : IsEvenIntCdf F) :
    IsEvenIntCdf (shiftOp (shiftOp F)) :=
  (isEvenIntCdf_def _).mpr ⟨isIntCdf_shiftOp (isIntCdf_shiftOp hF.isIntCdf), fun i ↦ by
    simpa [shiftOp_def, show 2 * (i + 1) = 2 * i + 1 + 1 by omega,
      show 2 * (i + 1) + 1 = 2 * i + 1 + 1 + 1 by omega] using
      (hF.apply_two_mul_add_one (i + 1)).symm⟩

private lemma tendsto_bernoulliZeroTwo_shift {d : ℕ} (hd : 15 ≤ d) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hconv : ∀ i : ℤ,
      Tendsto (fun n : ℕ ↦ (psiOp d)^[n] (shiftOp (shiftOp (bernoulliZeroTwoCdf p))) i)
        atTop (𝓝 (limitGameCdf d i))) :
    Tendsto (fun n : ℕ ↦ probMeasureRealOfIntCdf ((psiOp d)^[n] (bernoulliZeroTwoCdf p))
        (isEvenIntCdf_psiOp_iterate (by omega) (isEvenIntCdf_bernoulliZeroTwoCdf hp) n).isIntCdf)
      atTop (𝓝 (probMeasureRealOfIntCdf (invShiftOp (invShiftOp (limitGameCdf d)))
        (isIntCdf_invShiftOp (isIntCdf_invShiftOp
          (isEvenIntCdf_limitGameCdf hd).isIntCdf)))) := by
  rw [tendsto_probMeasureRealOfIntCdf_iff]; intro i
  have hrel : bernoulliZeroTwoCdf p =
      invShiftOp (invShiftOp (shiftOp (shiftOp (bernoulliZeroTwoCdf p)))) := by
    funext k; simp only [invShiftOp_def, shiftOp_def]; ring_nf
  have heq : (fun n : ℕ ↦ (psiOp d)^[n] (bernoulliZeroTwoCdf p) i) =
      fun n ↦ (psiOp d)^[n] (shiftOp (shiftOp (bernoulliZeroTwoCdf p))) (i - 1 - 1) := by
    funext n; conv_lhs => rw [hrel, psiOp_iterate_invShiftOp_two]; simp only [invShiftOp_def]
  rw [heq]; simpa only [invShiftOp_def] using hconv (i - 1 - 1)

/-- **Phase transition in $\{0, 2\}$-valued Bernoulli boundary conditions (`rem:random-boundary`)**:
for $d \ge 15$, $\Psi^n(\mathrm{bernoulliZeroTwoCdf}\ p)$ converges weakly to $F_\infty$ for
$p \in [1 - \mathrm{stabilityEps}(d), 1]$ and to $F'_\infty$ (the CDF of $V_\infty + 2$) for
$p \in [0, \mathrm{stabilityEps}(d)]$. -/
theorem rem_random_boundary_phase_transition {d : ℕ} (hd : 15 ≤ d) :
    (∀ p : ℝ, ∀ hp : p ∈ Icc (1 - stabilityEps d) 1,
      Tendsto (fun n : ℕ ↦ probMeasureRealOfIntCdf ((psiOp d)^[n] (bernoulliZeroTwoCdf p))
          (isEvenIntCdf_psiOp_iterate (by omega)
            (isEvenIntCdf_bernoulliZeroTwoCdf
              ⟨by linarith [hp.1, stabilityEps_le_one hd], hp.2⟩) n).isIntCdf) atTop
        (𝓝 (probMeasureRealOfIntCdf (limitGameCdf d) (isEvenIntCdf_limitGameCdf hd).isIntCdf))) ∧
    (∀ p : ℝ, ∀ hp : p ∈ Icc (0 : ℝ) (stabilityEps d),
      Tendsto (fun n : ℕ ↦ probMeasureRealOfIntCdf ((psiOp d)^[n] (bernoulliZeroTwoCdf p))
          (isEvenIntCdf_psiOp_iterate (by omega)
            (isEvenIntCdf_bernoulliZeroTwoCdf
              ⟨hp.1, hp.2.trans (stabilityEps_le_one hd)⟩) n).isIntCdf) atTop
        (𝓝 (probMeasureRealOfIntCdf (invShiftOp (invShiftOp (limitGameCdf d)))
          (isIntCdf_invShiftOp
            (isIntCdf_invShiftOp (isEvenIntCdf_limitGameCdf hd).isIntCdf))))) := by
  refine ⟨fun p hp ↦ thm_stability_of_le hd
      (isEvenIntCdf_bernoulliZeroTwoCdf ⟨by linarith [hp.1, stabilityEps_le_one hd], hp.2⟩)
      (by simp [hp.1]), fun p hp ↦ ?_⟩
  have hp01 : p ∈ Icc (0 : ℝ) 1 := ⟨hp.1, hp.2.trans (stabilityEps_le_one hd)⟩
  refine tendsto_bernoulliZeroTwo_shift hd hp01 fun i ↦
    tendsto_psiOp_iterate_of_atom_zero_ge hd
      (isEvenIntCdf_shiftOp_two (isEvenIntCdf_bernoulliZeroTwoCdf hp01)) ?_ i
  simp only [shiftOp_def, bernoulliZeroTwoCdf_apply]; norm_num; linarith [hp.2]

/-- **Bootstrapped phase-transition window (`rem:random-boundary`)**: for all sufficiently large
$d$, any critical transition threshold $p_c$ between $F'_\infty$ ($V_\infty + 2$) and $F_\infty$
lies in $\left[\frac{\log d - \log(5 \log d)}{d}, \frac{7 \log d}{d}\right]$. -/
theorem rem_random_boundary_bootstrap_window :
    ∃ D₀ : ℕ, ∃ hD₀ : 15 ≤ D₀, ∀ d : ℕ, ∀ hd : D₀ ≤ d,
      (∀ p : ℝ, ∀ hp : p ∈ Icc (0 : ℝ) 1, 7 * Real.log (d : ℝ) / (d : ℝ) ≤ p →
        Tendsto (fun n : ℕ ↦ probMeasureRealOfIntCdf ((psiOp d)^[n] (bernoulliZeroTwoCdf p))
            (isEvenIntCdf_psiOp_iterate (by omega)
              (isEvenIntCdf_bernoulliZeroTwoCdf hp) n).isIntCdf)
          atTop (𝓝 (probMeasureRealOfIntCdf (limitGameCdf d)
            (isEvenIntCdf_limitGameCdf (by omega)).isIntCdf))) ∧
      (∀ p : ℝ, ∀ hp : p ∈ Icc (0 : ℝ) 1,
        p ≤ (Real.log (d : ℝ) - Real.log (5 * Real.log (d : ℝ))) / (d : ℝ) →
        Tendsto (fun n : ℕ ↦ probMeasureRealOfIntCdf ((psiOp d)^[n] (bernoulliZeroTwoCdf p))
            (isEvenIntCdf_psiOp_iterate (by omega)
              (isEvenIntCdf_bernoulliZeroTwoCdf hp) n).isIntCdf)
          atTop (𝓝 (probMeasureRealOfIntCdf (invShiftOp (invShiftOp (limitGameCdf d)))
            (isIntCdf_invShiftOp
              (isIntCdf_invShiftOp (isEvenIntCdf_limitGameCdf (by omega)).isIntCdf))))) := by
  obtain ⟨D₀, hD₀15, hboot⟩ := thm_bootstrap
  refine ⟨D₀, hD₀15, fun d hd ↦ ⟨fun p hp hge ↦
      (hboot d hd (bernoulliZeroTwoCdf p) (isEvenIntCdf_bernoulliZeroTwoCdf hp)).2
        (by simp) (by simpa using hge), fun p hp hle ↦ ?_⟩⟩
  have hweak := (hboot d hd (shiftOp (shiftOp (bernoulliZeroTwoCdf p)))
    (isEvenIntCdf_shiftOp_two (isEvenIntCdf_bernoulliZeroTwoCdf hp))).1 (by
      simp only [shiftOp_def, bernoulliZeroTwoCdf_apply]; norm_num; linarith)
  exact tendsto_bernoulliZeroTwo_shift (by omega) hp
    ((tendsto_probMeasureRealOfIntCdf_iff _ _).mp hweak)

end Papers.arxiv_2605_11539
