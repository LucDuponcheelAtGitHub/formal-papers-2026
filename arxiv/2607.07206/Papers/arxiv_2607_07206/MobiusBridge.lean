module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zavier Li, "Causal Optimizer Interaction
   Calculus: Hidden Geometric Relaxation and Identifiable Interventions", arXiv:2607.07206 (v2),
   https://arxiv.org/abs/2607.07206v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07206.SchurInteraction
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrated Mixed Derivatives and the Möbius--Schur Bridge

This module formalizes the multi-index Boolean finite-difference integral representation, the
pairwise Möbius--Schur bridge, sign cancellation, and four-corner finite-response tracking from
Section 5, Section 8.5, and Appendix B.5 of Zavier Li, *Causal Optimizer Interaction Calculus:
Hidden Geometric Relaxation and Identifiable Interventions* (`arXiv:2607.07206v2`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2607_07206.listCoordDeriv`, `mixedPartialU`: coordinate-order iterated mixed
  partial derivatives on $\mathbb{R}^m$.
* `Papers.arxiv_2607_07206.booleanEffect_empty`, `booleanEffect_insert`,
  `booleanEffect_singleton`, `booleanEffect_pair`, `abs_booleanEffect_pair_sub_le`: Boolean
  finite-difference identities and four-corner finite-response tracking bound.
* `Papers.arxiv_2607_07206.booleanEffect_pair_eq_double_integral`,
  `booleanEffect_eq_mixedPartial_integral`,
  `IsRegularHiddenRelaxation.booleanEffect_reducedEnergy_eq_integral`,
  `IsRegularHiddenRelaxation.mobius_schur_bridge`: integrated mixed-derivative identities and the
  pairwise Möbius--Schur bridge.
* `Papers.arxiv_2607_07206.exists_zero_booleanEffect_pair_nonzero_mixedDeriv`: sign-cancellation
  counterexample to the converse of vanishing integrated pair effects.

## Source correspondence

* `sections/05_hidden_relaxation.tex`, `appendix/b_interaction_proof.tex` (B.5), and
  `sections/08_experiments.tex` (8.5).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_07206

open Set Filter Topology MeasureTheory Finset MultiIndex
open NumberTheory.BracketingCover (closedUnitCube mem_closedUnitCube_iff)
open scoped RealInnerProductSpace ContDiff Gradient

/-! ### 1. Integrated mixed derivatives, Boolean pair formulas, and Möbius--Schur bridge -/

/-- Iterated directional coordinate derivative along a list of coordinates `L`. -/
noncomputable def listCoordDeriv {m : ℕ} :
    List (Fin m) → ((Fin m → ℝ) → ℝ) → (Fin m → ℝ) → ℝ
  | [], f => f
  | i :: L, f => listCoordDeriv L (coordDeriv ℝ i f)

/-- Empty list base case for `listCoordDeriv`. -/
@[simp]
theorem listCoordDeriv_nil {m : ℕ} (f : (Fin m → ℝ) → ℝ) : listCoordDeriv [] f = f := by rfl

/-- Cons step for `listCoordDeriv`. -/
@[simp]
theorem listCoordDeriv_cons {m : ℕ} (i : Fin m) (L : List (Fin m)) (f : (Fin m → ℝ) → ℝ) :
    listCoordDeriv (i :: L) f = listCoordDeriv L (coordDeriv ℝ i f) := by rfl

/-- Canonical mixed partial derivative $\partial_T^{|T|} f(u)$ over $T \subseteq
\mathrm{Fin}\,m$. -/
noncomputable def mixedPartialU {m : ℕ} (T : Finset (Fin m)) (f : (Fin m → ℝ) → ℝ) :
    (Fin m → ℝ) → ℝ :=
  listCoordDeriv (T.sort (· ≤ ·)) f

/-- Base Boolean effect at the empty intervention set: $\zeta_\emptyset(F) = F(\emptyset)$. -/
theorem booleanEffect_empty {ι H : Type*} [AddCommGroup H] (F : Finset ι → H) :
    booleanEffect F ∅ = F ∅ := by simp [booleanEffect_apply]

/-- Recursive finite-difference identity $\zeta_{T \cup \{i\}}(F) = \zeta_T(\Delta_i F)$ for
$i \notin T$. -/
theorem booleanEffect_insert {ι H : Type*} [DecidableEq ι] [AddCommGroup H]
    (F : Finset ι → H) {T : Finset ι} {i : ι} (hi : i ∉ T) :
    booleanEffect F (insert i T) = booleanEffect (fun B ↦ F (insert i B) - F B) T := by
  rw [booleanEffect_apply, booleanEffect_apply, Finset.sum_powerset_insert hi,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  have hsub := Finset.mem_powerset.mp hB
  have hiB : i ∉ B := fun h ↦ hi (hsub h)
  rw [Finset.card_insert_of_notMem hi, Finset.card_insert_of_notMem hiB,
    Nat.succ_sub_succ_eq_sub, Nat.succ_sub (Finset.card_le_card hsub), pow_succ, mul_neg_one,
    neg_smul, zsmul_sub, sub_eq_add_neg, add_comm]

/-- First-order singleton Boolean effect: $\zeta_{\{i\}}(F) = F(\{i\}) - F(\emptyset)$. -/
theorem booleanEffect_singleton {ι H : Type*} [AddCommGroup H] (F : Finset ι → H) (i : ι) :
    booleanEffect F {i} = F {i} - F ∅ := by
  classical simpa using booleanEffect_insert F (Finset.notMem_empty i)

/-- Explicit four-corner formula $\zeta_{\{i, j\}}(F) = F(\{i, j\}) - F(\{i\}) - F(\{j\}) +
F(\emptyset)$ for $i \ne j$. -/
theorem booleanEffect_pair {ι H : Type*} [DecidableEq ι] [AddCommGroup H]
    (F : Finset ι → H) {i j : ι} (hij : i ≠ j) :
    booleanEffect F {i, j} = F {i, j} - F {i} - F {j} + F ∅ := by
  rw [show ({i, j} : Finset ι) = insert i {j} by rfl,
    booleanEffect_insert F (by simp [hij]), booleanEffect_singleton]
  simp; abel

/-- Four-corner finite-response tracking bound for approximate pair effects. -/
theorem abs_booleanEffect_pair_sub_le {ι : Type*} [DecidableEq ι]
    (F_approx F : Finset ι → ℝ) {i j : ι} (hij : i ≠ j) :
    |booleanEffect F_approx {i, j} - booleanEffect F {i, j}| ≤
      |F_approx {i, j} - F {i, j}| + |F_approx {i} - F {i}| +
        |F_approx {j} - F {j}| + |F_approx ∅ - F ∅| := by
  rw [booleanEffect_pair F_approx hij, booleanEffect_pair F hij,
    show (F_approx {i, j} - F_approx {i} - F_approx {j} + F_approx ∅) -
      (F {i, j} - F {i} - F {j} + F ∅) =
      ((F_approx {i, j} - F {i, j}) + -(F_approx {i} - F {i})) +
        (-(F_approx {j} - F {j}) + (F_approx ∅ - F ∅)) by ring]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans_eq ?_)
  simp only [abs_neg]; ring

private theorem contDiffOn_coordDeriv {m k : ℕ} {V : Set (Fin m → ℝ)} (hV : IsOpen V)
    {g : (Fin m → ℝ) → ℝ} (hg : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) g V) (i : Fin m) :
    ContDiffOn ℝ ((k : ℕ) : ℕ∞ω) (coordDeriv ℝ i g) V := fun u hu ↦ by
  let ev_i := ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ) : Fin m → ℝ)
  have heq : (ev_i ∘ fderiv ℝ g) = coordDeriv ℝ i g :=
    funext fun w ↦ (coordDeriv_apply i g w).symm
  rw [← heq]
  exact (ev_i.contDiff.contDiffAt.comp u ((hg.contDiffAt (hV.mem_nhds hu)).fderiv_right
    (le_rfl : (((k : ℕ) : ℕ∞ω) + 1) ≤ ((k + 1 : ℕ) : ℕ∞ω)))).contDiffWithinAt

private theorem continuousOn_listCoordDeriv {m : ℕ} (L : List (Fin m)) {V : Set (Fin m → ℝ)}
    (hV : IsOpen V) {g : (Fin m → ℝ) → ℝ} (hg : ContDiffOn ℝ ((L.length : ℕ) : ℕ∞ω) g V) :
    ContinuousOn (listCoordDeriv L g) V := by
  induction L generalizing g with
  | nil => exact hg.continuousOn
  | cons i L' ih => exact ih (contDiffOn_coordDeriv hV hg i)

private theorem hasDerivAt_coordShift {m : ℕ} {g : (Fin m → ℝ) → ℝ} {u₀ : Fin m → ℝ}
    {i : Fin m} {t : ℝ} (hg : DifferentiableAt ℝ g (u₀ + t • Pi.single i (1 : ℝ))) :
    HasDerivAt (fun τ : ℝ ↦ g (u₀ + τ • Pi.single i (1 : ℝ)))
      (coordDeriv ℝ i g (u₀ + t • Pi.single i (1 : ℝ))) t := by
  have hline : HasDerivAt (fun τ : ℝ ↦ u₀ + τ • Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) t := by
    let v : Fin m → ℝ := Pi.single i 1
    have hf : HasFDerivAt (fun τ : ℝ ↦ u₀ + τ • v)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight v) t :=
      HasFDerivAt.const_add u₀ (HasFDerivAt.smul_const (hasFDerivAt_id (𝕜 := ℝ) (E := ℝ) t) v)
    simpa only [v, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul]
      using hf.hasDerivAt
  rw [coordDeriv_apply]
  exact hg.hasFDerivAt.comp_hasDerivAt t hline

private theorem two_coord_mem_closedUnitCube {m : ℕ} {i j : Fin m} (hij : i ≠ j) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    s • Pi.single i (1 : ℝ) + t • Pi.single j 1 ∈ closedUnitCube m := by
  rw [mem_closedUnitCube_iff]; intro k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hki : k = i
  · subst hki; rw [Pi.single_eq_same, Pi.single_eq_of_ne hij]; simpa using hs
  · by_cases hkj : k = j
    · subst hkj; rw [Pi.single_eq_of_ne hij.symm, Pi.single_eq_same]; simpa using ht
    · rw [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]; simp

private theorem listCoordDeriv_congr_eventuallyEq {m : ℕ} (L : List (Fin m))
    {f₁ f₂ : (Fin m → ℝ) → ℝ} {u : Fin m → ℝ} (h : f₁ =ᶠ[𝓝 u] f₂) :
    listCoordDeriv L f₁ u = listCoordDeriv L f₂ u := by
  induction L generalizing f₁ f₂ u with
  | nil => exact h.self_of_nhds
  | cons k L' ih =>
      exact ih (by filter_upwards [h.eventually_nhds] with w hw
                   simp [coordDeriv_apply, Filter.EventuallyEq.fderiv_eq hw])

private theorem listCoordDeriv_comp_shift {m : ℕ} (L : List (Fin m)) {i : Fin m}
    (hi : ∀ j ∈ L, j ≠ i) (s : ℝ) {V : Set (Fin m → ℝ)} (hV : IsOpen V)
    {h : (Fin m → ℝ) → ℝ} (hh : ContDiffOn ℝ ((L.length : ℕ) : ℕ∞ω) h V) :
    let φ : (Fin m → ℝ) → Fin m → ℝ := fun u ↦ u - u i • Pi.single i 1 + s • Pi.single i 1
    ∀ u ∈ φ ⁻¹' V, listCoordDeriv L (h ∘ φ) u = listCoordDeriv L h (φ u) := by
  intro φ
  induction L generalizing h with
  | nil => intro u _; rfl
  | cons j L' ih =>
    have hj_ne : j ≠ i := hi j List.mem_cons_self
    have hi' : ∀ k ∈ L', k ≠ i := fun k hk ↦ hi k (List.mem_cons_of_mem j hk)
    let L_proj : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
      ContinuousLinearMap.id ℝ (Fin m → ℝ) -
        (ContinuousLinearMap.proj (R := ℝ) i).smulRight (Pi.single i 1)
    have hφ_cont : Continuous φ := L_proj.continuous.add continuous_const
    have heq_on : ∀ u ∈ φ ⁻¹' V, coordDeriv ℝ j (h ∘ φ) u = (coordDeriv ℝ j h ∘ φ) u :=
      fun u hu ↦ by
        have hd_h := (hh.contDiffAt (hV.mem_nhds hu)).differentiableAt
          (by exact_mod_cast Nat.succ_ne_zero L'.length)
        have hc : HasFDerivAt (h ∘ φ) (fderiv ℝ h (φ u) ∘L L_proj) u :=
          hd_h.hasFDerivAt.comp u ((L_proj.hasFDerivAt (x := u)).add_const _)
        have hLp : L_proj (Pi.single j 1) = Pi.single j 1 := by
          simp [L_proj, Pi.single_eq_of_ne hj_ne.symm]
        simp [coordDeriv_apply, Function.comp_apply, hc.fderiv, hLp]
    intro u hu
    rw [listCoordDeriv_cons, listCoordDeriv_congr_eventuallyEq L'
      (Filter.eventuallyEq_of_mem ((hV.preimage hφ_cont).mem_nhds hu) heq_on),
      ih hi' (contDiffOn_coordDeriv hV hh j) u hu, listCoordDeriv_cons]

private theorem sum_fin_mem_closedUnitCube {m k : ℕ} {v : Fin k → Fin m}
    (hv : Function.Injective v)
    {t : Fin k → ℝ} (ht : t ∈ Set.pi Set.univ (fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1)) :
    (∑ j : Fin k, t j • Pi.single (v j) (1 : ℝ)) ∈ closedUnitCube m := by
  rw [mem_closedUnitCube_iff]; intro idx
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hmem : ∃ j : Fin k, v j = idx
  · rcases hmem with ⟨j₀, rfl⟩
    rw [Finset.sum_eq_single j₀]
    · simpa using ht j₀ trivial
    · intro j _ hj; rw [Pi.single_eq_of_ne (fun h ↦ hj (hv h.symm)), mul_zero]
    · intro h; exact False.elim (h (Finset.mem_univ j₀))
  · push Not at hmem
    rw [Finset.sum_eq_zero fun j _ ↦ by rw [Pi.single_eq_of_ne (hmem j).symm, mul_zero]]
    exact ⟨le_rfl, zero_le_one⟩

private theorem fin_booleanEffect_eq_integral {m : ℕ} :
    ∀ (k : ℕ) (v : Fin k → Fin m), Function.Injective v →
      ∀ {V : Set (Fin m → ℝ)}, IsOpen V → closedUnitCube m ⊆ V →
      ∀ {g : (Fin m → ℝ) → ℝ}, ContDiffOn ℝ ((k : ℕ) : ℕ∞ω) g V →
      booleanEffect (fun A ↦ g (booleanVertex A)) (Finset.univ.image v) =
        ∫ t in Set.pi Set.univ (fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1),
          listCoordDeriv (List.ofFn v) g (∑ j : Fin k, t j • Pi.single (v j) 1)
  | 0, v, _, _, _, _, g, _ => by
      have hv0 : booleanVertex (∅ : Finset (Fin m)) = 0 := by ext; simp
      have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
        simpa using MeasureTheory.volume_pi_pi (ι := Fin 0) (α := fun _ ↦ ℝ) (fun _ ↦ Set.univ)
      have hpi : Set.pi Set.univ (fun _ : Fin 0 ↦ Set.Icc (0 : ℝ) 1) = Set.univ := by ext; simp
      simp [hv0, hpi, Measure.real, hvol]
  | k + 1, v, hv, V, hV, hCube, g, hg => by
      let i : Fin m := v 0; let v' : Fin k → Fin m := fun j ↦ v j.succ
      have hv' : Function.Injective v' := hv.comp (Fin.succ_injective k)
      let T' : Finset (Fin m) := Finset.univ.image v'
      have hiT' : i ∉ T' := by
        simp only [T', i, Finset.mem_image, Finset.mem_univ, true_and]
        rintro ⟨j, hj⟩; exact Fin.succ_ne_zero j (hv hj)
      have himg : Finset.univ.image v = insert i T' := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, T', i,
          v', Fin.exists_fin_succ, eq_comm]
      have hi_ne : ∀ x ∈ List.ofFn v', x ≠ i := fun x hx ↦ by
        rcases List.mem_ofFn.mp hx with ⟨j, rfl⟩; exact fun h ↦ Fin.succ_ne_zero j (hv h)
      let φ : ℝ → (Fin m → ℝ) → Fin m → ℝ :=
        fun s u ↦ u - u i • Pi.single i 1 + s • Pi.single i 1
      have hφ_cube : ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → ∀ u ∈ closedUnitCube m, φ s u ∈ V :=
        fun hs u hu ↦ hCube (by
          rw [mem_closedUnitCube_iff] at hu ⊢; intro idx; by_cases hidx : idx = i
          · subst hidx; simp [φ, hs.1, hs.2]
          · simpa [φ, Pi.single_eq_of_ne hidx] using hu idx)
      have hg1 : ContDiffOn ℝ ((k : ℕ) : ℕ∞ω) (coordDeriv ℝ i g) V :=
        contDiffOn_coordDeriv hV hg i
      let cube_k := Set.pi Set.univ (fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1)
      have hstep_s : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          booleanEffect (fun B ↦ coordDeriv ℝ i g (booleanVertex B + s • Pi.single i 1)) T' =
            ∫ t in cube_k, listCoordDeriv (i :: List.ofFn v') g
              (s • Pi.single i 1 + ∑ j : Fin k, t j • Pi.single (v' j) 1) := fun s hs ↦ by
        let L_proj : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := ContinuousLinearMap.id ℝ (Fin m → ℝ) -
          (ContinuousLinearMap.proj (R := ℝ) i).smulRight (Pi.single i 1)
        have hφ_cd : ContDiff ℝ ∞ (φ s) := L_proj.contDiff.add contDiff_const
        have h_ih := fin_booleanEffect_eq_integral k v' hv' (hV.preimage hφ_cd.continuous)
          (fun u hu ↦ hφ_cube hs u hu)
          (hg1.comp (hφ_cd.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)) fun _ hu ↦ hu)
        have hB_eq : booleanEffect (fun B ↦ (coordDeriv ℝ i g ∘ φ s) (booleanVertex B)) T' =
            booleanEffect (fun B ↦ coordDeriv ℝ i g (booleanVertex B + s • Pi.single i 1)) T' :=
          by
            rw [booleanEffect_apply, booleanEffect_apply]
            refine Finset.sum_congr rfl fun B hB ↦ ?_
            have hiB : i ∉ B := fun h ↦ hiT' (Finset.mem_powerset.mp hB h)
            simp [Function.comp_apply, φ, booleanVertex_apply, hiB]
        rw [hB_eq] at h_ih; rw [h_ih]
        refine MeasureTheory.setIntegral_congr_fun
          (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun t ht ↦ ?_
        let u_t : Fin m → ℝ := ∑ j : Fin k, t j • Pi.single (v' j) 1
        have hu_t_i : u_t i = 0 := by
          simp only [u_t, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact Finset.sum_eq_zero fun j _ ↦ by
            rw [Pi.single_eq_of_ne (fun h ↦ Fin.succ_ne_zero j (hv h.symm)), mul_zero]
        have hlen : ((List.ofFn v').length : ℕ∞ω) = ((k : ℕ) : ℕ∞ω) := by simp
        rw [listCoordDeriv_comp_shift (List.ofFn v') hi_ne s hV (hlen ▸ hg1) u_t
          (hφ_cube hs u_t (sum_fin_mem_closedUnitCube hv' ht)), listCoordDeriv_cons]
        refine congrArg (listCoordDeriv (List.ofFn v') (coordDeriv ℝ i g)) ?_
        dsimp only [φ]; rw [hu_t_i, zero_smul, sub_zero, add_comm]
      have hLHS : ∫ s in Set.Icc (0 : ℝ) 1,
          booleanEffect (fun B ↦ coordDeriv ℝ i g (booleanVertex B + s • Pi.single i 1)) T' =
            booleanEffect (fun A ↦ g (booleanVertex A)) (insert i T') := by
        have hterm_cont : ∀ B ∈ T'.powerset, ContinuousOn
            (fun s : ℝ ↦ coordDeriv ℝ i g (booleanVertex B + s • Pi.single i 1)) (Set.Icc 0 1) :=
          fun B hB ↦ hg1.continuousOn.comp
            (continuousOn_const.add (continuousOn_id.smul continuousOn_const)) fun s hs ↦ by
            have hiB : i ∉ B := fun h ↦ hiT' (Finset.mem_powerset.mp hB h)
            rw [show booleanVertex B + s • Pi.single i 1 = φ s (booleanVertex B) by
              simp [φ, booleanVertex_apply, hiB]]
            exact hφ_cube hs _ (booleanVertex_mem_closedUnitCube B)
        rw [booleanEffect_insert (fun A ↦ g (booleanVertex A)) hiT']
        simp only [booleanEffect_apply]
        rw [MeasureTheory.integral_finsetSum _ fun B hB ↦ by
          simp only [zsmul_eq_mul]
          exact (hterm_cont B hB).integrableOn_compact isCompact_Icc |>.const_mul _]
        refine Finset.sum_congr rfl fun B hB ↦ ?_
        have hiB : i ∉ B := fun h ↦ hiT' (Finset.mem_powerset.mp hB h)
        simp only [zsmul_eq_mul]
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le zero_le_one]
        have hint_B : IntervalIntegrable
            (fun s : ℝ ↦ coordDeriv ℝ i g (booleanVertex B + s • Pi.single i 1)) volume 0 1 := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le zero_le_one]; exact hterm_cont B hB
        have hderiv_B : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun τ : ℝ ↦ g (booleanVertex B + τ • Pi.single i 1))
              (coordDeriv ℝ i g (booleanVertex B + s • Pi.single i 1)) s := fun s hs ↦ by
          rw [Set.uIcc_of_le zero_le_one] at hs
          have hmem_V : booleanVertex B + s • Pi.single i 1 ∈ V := by
            rw [show booleanVertex B + s • Pi.single i 1 = φ s (booleanVertex B) by
              simp [φ, booleanVertex_apply, hiB]]
            exact hφ_cube hs _ (booleanVertex_mem_closedUnitCube B)
          exact hasDerivAt_coordShift ((hg.contDiffAt (hV.mem_nhds hmem_V)).differentiableAt
            (by exact_mod_cast Nat.succ_ne_zero k))
        have hv_ins : booleanVertex (insert i B) = booleanVertex B + (1 : ℝ) • Pi.single i 1 := by
          ext idx; by_cases hidx : idx = i <;> simp [booleanVertex_apply, hiB, hidx]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_B hint_B
        simp only [zero_smul, add_zero, ← hv_ins] at hftc; rw [hftc]
      let e_succ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
      let cube_succ := Set.pi Set.univ (fun _ : Fin (k + 1) ↦ Set.Icc (0 : ℝ) 1)
      have hmp := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm
      have hsymm_eq : ∀ st : ℝ × (Fin k → ℝ), e_succ.symm st = Fin.cons st.1 st.2 :=
        fun ⟨s, t⟩ ↦ Fin.insertNth_zero' s t
      have hpre : e_succ.symm ⁻¹' cube_succ = Set.Icc (0 : ℝ) 1 ×ˢ cube_k := by
        ext ⟨s, t⟩; simp only [Set.mem_preimage, hsymm_eq, cube_succ, cube_k, Set.mem_univ_pi,
          Set.mem_prod, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
      have hcont_prod : ContinuousOn (fun st : ℝ × (Fin k → ℝ) ↦
          listCoordDeriv (i :: List.ofFn v') g
            (st.1 • Pi.single i 1 + ∑ j : Fin k, st.2 j • Pi.single (v' j) 1))
          (Set.Icc (0 : ℝ) 1 ×ˢ cube_k) := by
        have hlen : (((i :: List.ofFn v').length : ℕ) : ℕ∞ω) = ((k + 1 : ℕ) : ℕ∞ω) := by simp
        refine (continuousOn_listCoordDeriv (i :: List.ofFn v') hV (hlen ▸ hg)).comp
          ((continuous_fst.smul continuous_const).add continuous_finset_sum').continuousOn ?_
        rintro ⟨s, t⟩ ⟨hs, ht⟩
        simpa [Fin.sum_univ_succ] using hCube (sum_fin_mem_closedUnitCube hv (t := Fin.cons s t)
          (by rw [Set.mem_univ_pi, Fin.forall_fin_succ]; exact ⟨hs, fun j ↦ ht j trivial⟩))
      have hch := hmp.setIntegral_preimage_emb e_succ.symm.measurableEmbedding
        (fun w ↦ listCoordDeriv (i :: List.ofFn v') g
          (∑ j : Fin (k + 1), w j • Pi.single (v j) 1)) cube_succ
      rw [hpre] at hch
      rw [himg, List.ofFn_succ, ← hLHS,
        MeasureTheory.setIntegral_congr_fun measurableSet_Icc hstep_s,
        ← MeasureTheory.setIntegral_prod _ (hcont_prod.integrableOn_compact
          (isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)))]
      exact (MeasureTheory.setIntegral_congr_fun
        (measurableSet_Icc.prod (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc))
        fun ⟨s, t⟩ _ ↦ by dsimp only; rw [hsymm_eq, Fin.sum_univ_succ]; rfl).symm.trans hch
  where
    continuous_finset_sum' {k : ℕ} {v' : Fin k → Fin m} :
        Continuous
          (fun st : ℝ × (Fin k → ℝ) ↦ ∑ j : Fin k, st.2 j • Pi.single (v' j) (1 : ℝ)) := by
      have hsum : ∀ S : Finset (Fin k),
          Continuous (fun st : ℝ × (Fin k → ℝ) ↦ ∑ j ∈ S, st.2 j • Pi.single (v' j) (1 : ℝ)) :=
        fun S ↦ Finset.induction_on S continuous_const fun a s ha ih ↦ by
          simp only [Finset.sum_insert ha]
          exact (((continuous_apply a).comp continuous_snd).smul continuous_const).add ih
      exact hsum Finset.univ

/-- Double-integral formula for any $C^2$ Boolean pair effect $\zeta_{\{i, j\}}$ on $[0, 1]^2$. -/
theorem booleanEffect_pair_eq_double_integral {m : ℕ} {U : Set (Fin m → ℝ)} (hU : IsOpen U)
    (hCube : closedUnitCube m ⊆ U) {f : (Fin m → ℝ) → ℝ} (hf : ContDiffOn ℝ 2 f U)
    {i j : Fin m} (hij : i ≠ j) :
    booleanEffect (fun A ↦ f (booleanVertex A)) {i, j} =
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        coordDeriv ℝ j (coordDeriv ℝ i f) (s • Pi.single i 1 + t • Pi.single j 1) := by
  let v : Fin 2 → Fin m := ![i, j]
  have hv : Function.Injective v := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | rfl | exact False.elim (hij (by simpa [v] using hab)) |
      exact False.elim (hij.symm (by simpa [v] using hab))
  have himg : Finset.univ.image v = {i, j} := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_two, v,
      Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mem_insert, Finset.mem_singleton, eq_comm]
  have key := fin_booleanEffect_eq_integral 2 v hv hU hCube hf
  have hv0 : v 0 = i := rfl; have hv1 : v (Fin.succ 0) = j := rfl
  rw [himg, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, hv0, hv1] at key; rw [key]
  let e₂ := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)
  have hmp : MeasurePreserving e₂.symm volume volume :=
    (MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm
  have hpre : e₂.symm ⁻¹' Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) =
      Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    ext ⟨s, t⟩; simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, Fin.forall_fin_two]
    simp [e₂, MeasurableEquiv.piFinTwo_symm_apply]
  have hcont : ContinuousOn (fun st : ℝ × ℝ ↦
      coordDeriv ℝ j (coordDeriv ℝ i f) (st.1 • Pi.single i 1 + st.2 • Pi.single j 1))
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    (continuousOn_listCoordDeriv [i, j] hU hf).comp
      (((continuous_fst.smul continuous_const).add
        (continuous_snd.smul continuous_const)).continuousOn)
      fun ⟨s, t⟩ ⟨hs, ht⟩ ↦ hCube (two_coord_mem_closedUnitCube hij hs ht)
  have hch := hmp.setIntegral_preimage_emb e₂.symm.measurableEmbedding
    (fun w ↦ listCoordDeriv [i, j] f (∑ k : Fin 2, w k • Pi.single (v k) 1))
    (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1)
  rw [hpre] at hch
  have hcongr : ∫ x in Set.Icc 0 1 ×ˢ Set.Icc 0 1,
      listCoordDeriv [i, j] f (∑ k : Fin 2, e₂.symm x k • Pi.single (v k) 1) =
      ∫ st : ℝ × ℝ in Set.Icc 0 1 ×ˢ Set.Icc 0 1,
        coordDeriv ℝ j (coordDeriv ℝ i f) (st.1 • Pi.single i 1 + st.2 • Pi.single j 1) :=
    MeasureTheory.setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun ⟨s, t⟩ _ ↦ by
      simp [e₂, v, Fin.sum_univ_two, MeasurableEquiv.piFinTwo_symm_apply, listCoordDeriv_cons,
        listCoordDeriv_nil]
  rw [← hch, hcongr, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    MeasureTheory.setIntegral_prod _
      (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.integral_congr fun s _ ↦ by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]

/-- Multi-index Boolean effect identity $\zeta_T = \int_{[0, 1]^T} \partial_T^{|T|} f\bigl(\sum_{i
\in T} t_i e_i\bigr) \prod_{i \in T} \mathrm{d}t_i$ for a $C^{|T|}$ function on $U \supseteq
[0, 1]^m$. -/
theorem booleanEffect_eq_mixedPartial_integral {m : ℕ} {U : Set (Fin m → ℝ)} (hU : IsOpen U)
    (hCube : closedUnitCube m ⊆ U) (T : Finset (Fin m)) {f : (Fin m → ℝ) → ℝ}
    (hf : ContDiffOn ℝ ((T.card : ℕ) : ℕ∞ω) f U) :
    booleanEffect (fun A ↦ f (booleanVertex A)) T =
      ∫ t in Set.pi Set.univ (fun _ : ↥T ↦ Set.Icc (0 : ℝ) 1),
        mixedPartialU T f (∑ i : ↥T, t i • Pi.single i.1 1) := by
  let v := T.orderEmbOfFin rfl
  have key := fin_booleanEffect_eq_integral T.card v v.injective hU hCube hf
  rw [Finset.image_orderEmbOfFin_univ T rfl, List.ofFn_eq_map,
    Finset.listMap_orderEmbOfFin_finRange T rfl] at key
  rw [key]; unfold mixedPartialU
  let iso := (T.orderIsoOfFin rfl).toEquiv
  let e_T := MeasurableEquiv.piCongrLeft (fun _ : ↥T ↦ ℝ) iso
  have hmp : MeasurePreserving e_T volume volume :=
    MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : ↥T ↦ ℝ) iso
  let cube_T := Set.pi Set.univ (fun _ : ↥T ↦ Set.Icc (0 : ℝ) 1)
  have happ : ∀ (t : Fin T.card → ℝ) (j : Fin T.card), e_T t (iso j) = t j :=
    fun t j ↦ Equiv.piCongrLeft_apply_apply (fun _ : ↥T ↦ ℝ) iso t j
  have hpre : e_T ⁻¹' cube_T = Set.pi Set.univ (fun _ : Fin T.card ↦ Set.Icc (0 : ℝ) 1) := by
    ext t; simp only [Set.mem_preimage, cube_T, Set.mem_univ_pi]
    exact ⟨fun h j ↦ by simpa [happ t j] using h (iso j),
      fun h x ↦ by obtain ⟨j, rfl⟩ := iso.surjective x; simpa [happ t j] using h j⟩
  rw [← hmp.setIntegral_preimage_emb e_T.measurableEmbedding _ cube_T, hpre]
  refine MeasureTheory.setIntegral_congr_fun
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun t _ ↦ ?_
  congr 1; rw [← iso.sum_comp]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [happ t j]; rfl

namespace IsRegularHiddenRelaxation

variable {E_Y E_S : Type*} {m : ℕ}
  [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y] [FiniteDimensional ℝ E_Y]
  [NormedAddCommGroup E_S] [InnerProductSpace ℝ E_S] [FiniteDimensional ℝ E_S]
  {Y_set : Set E_Y} {S_set : Set E_S} {U : Set (Fin m → ℝ)} {r : ℕ}
  {E : E_Y → E_S → (Fin m → ℝ) → ℝ} {σStar : E_Y × (Fin m → ℝ) → E_S}

/-- Multi-index Boolean effect integral for the reduced energy $\bar{E}(y, \cdot)$ whenever
$|T| \le r$. -/
theorem booleanEffect_reducedEnergy_eq_integral
    (h : IsRegularHiddenRelaxation Y_set S_set U r E σStar)
    {y : E_Y} (hy : y ∈ Y_set) {T : Finset (Fin m)} (hTr : T.card ≤ r) :
    booleanEffect (fun A ↦ reducedEnergy E σStar (y, booleanVertex A)) T =
      ∫ t in Set.pi Set.univ (fun _ : ↥T ↦ Set.Icc (0 : ℝ) 1),
        mixedPartialU T (fun u ↦ reducedEnergy E σStar (y, u))
          (∑ i : ↥T, t i • Pi.single i.1 1) :=
  booleanEffect_eq_mixedPartial_integral h.isOpen_U h.closedUnitCube_subset_U T
    ((h.contDiffOn_reducedEnergy.of_le (by exact_mod_cast hTr)).comp
      (contDiffOn_const.prodMk contDiffOn_id) fun _ hu ↦ ⟨hy, hu⟩)

/-- Pairwise Möbius--Schur bridge $\zeta_{\{i, j\}} = -\int_0^1 \int_0^1 \langle D_\sigma \Delta_i,
H^{-1} D_\sigma \Delta_j \rangle\,\mathrm{d}s\,\mathrm{d}t$ under affine interventions for
$i \ne j$. -/
theorem mobius_schur_bridge (h : IsRegularHiddenRelaxation Y_set S_set U r E σStar)
    {E₀ : E_Y → E_S → ℝ} {Δ : Fin m → E_Y → E_S → ℝ}
    (hAff : ∀ y ∈ Y_set, ∀ σ ∈ S_set, ∀ u ∈ U, E y σ u = E₀ y σ + ∑ k : Fin m, u k * Δ k y σ)
    {y : E_Y} (hy : y ∈ Y_set) {i j : Fin m} (hij : i ≠ j) :
    booleanEffect (fun A ↦ reducedEnergy E σStar (y, booleanVertex A)) {i, j} =
      -∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        ⟪∇ (Δ i y) (σStar (y, s • Pi.single i 1 + t • Pi.single j 1)),
          (hessianHidden E y (σStar (y, s • Pi.single i 1 + t • Pi.single j 1))
            (s • Pi.single i 1 + t • Pi.single j 1)).inverse
            (∇ (Δ j y) (σStar (y, s • Pi.single i 1 + t • Pi.single j 1)))⟫ := by
  have hf : ContDiffOn ℝ 2 (fun u ↦ reducedEnergy E σStar (y, u)) U :=
    ((h.contDiffOn_reducedEnergy.of_le (by exact_mod_cast h.two_le_r)).comp
      (contDiffOn_const.prodMk contDiffOn_id) fun _ hu ↦ ⟨hy, hu⟩)
  rw [booleanEffect_pair_eq_double_integral h.isOpen_U h.closedUnitCube_subset_U hf hij,
    ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hs
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  exact h.coordDeriv2_reducedEnergy_affine hAff hy
    (h.closedUnitCube_subset_U (two_coord_mem_closedUnitCube hij hs ht)) i j

end IsRegularHiddenRelaxation

/-- Sign-cancellation non-converse witness: a smooth function on $\mathbb{R}^2$ whose Boolean pair
effect $\zeta_{\{0, 1\}}$ vanishes while its pointwise mixed derivative does not vanish identically
on $[0, 1]^2$. -/
theorem exists_zero_booleanEffect_pair_nonzero_mixedDeriv :
    ∃ f : (Fin 2 → ℝ) → ℝ, ContDiff ℝ ∞ f ∧
      booleanEffect (fun A ↦ f (booleanVertex A)) {0, 1} = 0 ∧
      ∃ u ∈ closedUnitCube 2, coordDeriv ℝ 1 (coordDeriv ℝ 0 f) u ≠ 0 := by
  let f : (Fin 2 → ℝ) → ℝ := fun u ↦ u 0 * u 1 * (u 1 - 1)
  refine ⟨f, by fun_prop, ?_, (0 : Fin 2 → ℝ), by simp [mem_closedUnitCube_iff], ?_⟩
  · rw [booleanEffect_pair _ (by decide : (0 : Fin 2) ≠ 1)]
    simp [f, booleanVertex_apply]
  · have hd0 : coordDeriv ℝ 0 f = fun u ↦ u 1 * (u 1 - 1) := by
      ext u; rw [coordDeriv_apply]
      have hp0 : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 0)
          (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) u :=
        (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).hasFDerivAt (x := u)
      have hp1 : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 1)
          (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) u :=
        (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).hasFDerivAt (x := u)
      have hf0 : HasFDerivAt f _ u := (hp0.mul hp1).mul (hp1.sub_const (1 : ℝ))
      rw [hf0.fderiv]; simp; ring
    rw [hd0, coordDeriv_apply]
    have hp1 : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 1)
        (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) (0 : Fin 2 → ℝ) :=
      (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).hasFDerivAt (x := (0 : Fin 2 → ℝ))
    have hf1 : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 1 * (w 1 - 1)) _ (0 : Fin 2 → ℝ) :=
      hp1.mul (hp1.sub_const (1 : ℝ))
    rw [hf1.fderiv]; norm_num

end Papers.arxiv_2607_07206
