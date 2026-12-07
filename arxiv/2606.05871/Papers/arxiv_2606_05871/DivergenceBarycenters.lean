module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ratan Bahadur Thapa, Ali Darijani, Jürgen
   Beyerer, Steffen Staab, "Compositional Boundaries for Density Fusion", arXiv:2606.05871 (v2),
   https://arxiv.org/abs/2606.05871, DOI: https://doi.org/10.1007/978-3-032-43514-9_9. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_05871.AlgebraicCharacterization
public import Papers.arxiv_2606_05871.DivergenceBarriers
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue

/-!
# Square-Root Tree Propagation, Global $f$-Barycenter Limits, and Incompatibility

Formalization of the remaining results in Section 4 (`sec:divergence`) of *Compositional Boundaries
for Density Fusion*: bottom-up square-root propagated $D_f$-balancing along binary aggregation
trees (`cor:sqrt-first-order`), local second-order expansion and additive-weight minimizer of
global $f$-divergence barycenter objectives (`prop:global-barycenter-local`), and incompatibility of
normalized additive-weight pooling with smooth $f$-divergence segment balancing
(`cor:f-incompatibility`).

## Main declarations

- `TreeCoeffs`, `evalSqrtTree`, `evalPertTree`, `IsValidTreeBalance`, `treeSqrtMass`,
  `treeSqrtPert`: bottom-up square-root weight propagation along binary aggregation trees.
- `cor_sqrt_first_order_exists`, `cor_sqrt_first_order_remainder`: existence of valid bottom-up
  $D_f$-balancing choices and tree-independence of the first-order perturbation term in
  $\|\cdot / p\|_{L^\infty(\mu)}$ (`cor:sqrt-first-order`).
- `weightedBaryPert`, `baryQuadObj`, `prop_global_barycenter_local_expansion`,
  `prop_global_barycenter_local_minimizer`: second-order expansion of the weighted $f$-divergence
  barycenter objective and uniqueness of its linear minimizer $\bar{h} = (\sum_i w_i)^{-1} \sum_i
  w_i h_i$ (`prop:global-barycenter-local`).
- `cor_f_incompatibility_of_normalized`, `cor_f_incompatibility_of_coeff_rule`,
  `cor_f_incompatibility_of_pdfClass_monoid`: incompatibility of continuous weight-only
  commutative/associative segment rules with smooth $f$-divergence segment balancing on close
  local perturbations (`cor:f-incompatibility`).

## Source correspondence

- `main.tex`, Section 4 (`sec:divergence`), Corollary `\ref{cor:sqrt-first-order}`
  (`eq:first-order-square-root`), Proposition `\ref{prop:global-barycenter-local}`
  (`eq:global-bary-local`, `eq:additive-bary-perturbation`), and Corollary
  `\ref{cor:f-incompatibility}`.
- `main.tex`, Appendix `app:proofs`, Extended proofs of Corollary `\ref{cor:sqrt-first-order}`,
  Proposition `\ref{prop:global-barycenter-local}`, and Corollary `\ref{cor:f-incompatibility}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_05871

open Filter MeasureTheory
open scoped ENNReal Topology

section PrivateHelpers

private lemma integrable_sq_div_of_abs_div_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p u : Ω → ℝ} (hp : IsPosPDF μ p) (hu_meas : AEStronglyMeasurable u μ)
    {M : ℝ} (hM : 0 ≤ M) (hu_bd : ∀ᵐ x ∂μ, |u x / p x| ≤ M) :
    Integrable (fun x ↦ (u x) ^ 2 / p x) μ := by
  obtain ⟨hp_meas, hp_pos, _⟩ := (isPosPDF_iff μ p).mp hp
  refine (hp.isPDF.integrable.const_mul (M ^ 2)).mono'
    ((hu_meas.pow 2).aemeasurable.div hp_meas.aemeasurable).aestronglyMeasurable ?_
  filter_upwards [hp_pos, hu_bd] with x hpx hux
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) hpx.le)]
  have hsq : (u x / p x) ^ 2 ≤ M ^ 2 := by rw [sq_le_sq, abs_of_nonneg hM]; exact hux
  rw [show (u x) ^ 2 / p x = (u x / p x) ^ 2 * p x by field_simp [hpx.ne']]
  exact mul_le_mul_of_nonneg_right hsq hpx.le

private lemma abs_segment_div_le {Ω : Type*} {p u v : Ω → ℝ} {M t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {x : Ω} (hu : |u x / p x| ≤ M) (hv : |v x / p x| ≤ M) :
    |segment u v t x / p x| ≤ M := by
  simp only [segment_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_div, mul_div_assoc]
  calc |(1 - t) * (u x / p x) + t * (v x / p x)|
      ≤ |(1 - t) * (u x / p x)| + |t * (v x / p x)| := abs_add_le _ _
    _ = (1 - t) * |u x / p x| + t * |v x / p x| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0]
    _ ≤ (1 - t) * M + t * M := by nlinarith
    _ = M := by ring

private lemma toReal_eq_of_isSegmentBalancing {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Δ : E → E → ℝ≥0∞} {wa wb : ℝ} (hwa : 0 ≤ wa) (hwb : 0 ≤ wb) {pa pb : E} {t : ℝ}
    (hbal : IsSegmentBalancing Δ wa wb pa pb t) :
    (0 ≤ t ∧ t ≤ 1) ∧ wa * (Δ pa (segment pa pb t)).toReal =
      wb * (Δ pb (segment pa pb t)).toReal := by
  rcases (isSegmentBalancing_iff Δ wa wb pa pb t).mp hbal with ⟨ht, hne1, hne2, hof⟩
  rw [← ENNReal.ofReal_toReal hne1, ← ENNReal.ofReal_toReal hne2,
    ← ENNReal.ofReal_mul hwa, ← ENNReal.ofReal_mul hwb] at hof
  exact ⟨ht, (ENNReal.ofReal_eq_ofReal_iff
    (mul_nonneg hwa ENNReal.toReal_nonneg) (mul_nonneg hwb ENNReal.toReal_nonneg)).mp hof⟩

private lemma fDiv_qEps_ratio_bound {D I κ ε η : ℝ} (hκ : 0 < κ) (hε : 0 < ε)
    (hbd : |D - κ * ε ^ 2 * I| ≤ η * ε ^ 2) : |D / (κ * ε ^ 2) - I| ≤ η / κ := by
  have hκe2 : 0 < κ * ε ^ 2 := mul_pos hκ (sq_pos_of_pos hε)
  have hid : D / (κ * ε ^ 2) - I = (D - κ * ε ^ 2 * I) / (κ * ε ^ 2) := by field_simp [hκe2.ne']
  rw [hid, abs_div, abs_of_pos hκe2, div_le_iff₀ hκe2]
  have hrhs : η / κ * (κ * ε ^ 2) = η * ε ^ 2 := by field_simp [hκ.ne']
  rwa [hrhs]

private lemma quad_balance_ratio_bound {wa wb t D₁ D₂ I η : ℝ}
    (hwa : 0 < wa) (hwb : 0 < wb) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hI : 0 < I)
    (hD₁ : |D₁ - t ^ 2 * I| ≤ η) (hD₂ : |D₂ - (1 - t) ^ 2 * I| ≤ η) (hbal : wa * D₁ = wb * D₂) :
    |t - Real.sqrt wb / (Real.sqrt wa + Real.sqrt wb)| ≤
      ((wa + wb) / (Real.sqrt wa * Real.sqrt wb * I)) * η := by
  let sa : ℝ := Real.sqrt wa; let sb : ℝ := Real.sqrt wb
  have hsa : 0 < sa := Real.sqrt_pos.mpr hwa; have hsb : 0 < sb := Real.sqrt_pos.mpr hwb
  have hwa_sq : wa = sa ^ 2 := (Real.sq_sqrt hwa.le).symm
  have hwb_sq : wb = sb ^ 2 := (Real.sq_sqrt hwb.le).symm; let tStar : ℝ := sb / (sa + sb)
  have htStar_sub : 1 - tStar = sa / (sa + sb) := by
    dsimp [tStar]; field_simp [(add_pos hsa hsb).ne']; ring
  have hdiff_id : wa * t ^ 2 - wb * (1 - t) ^ 2 =
      (t - tStar) * (wa * (t + tStar) + wb * ((1 - t) + (1 - tStar))) := by
    have h1 : wa * t ^ 2 - wb * (1 - t) ^ 2 =
        wa * (t ^ 2 - tStar ^ 2) - wb * ((1 - t) ^ 2 - (1 - tStar) ^ 2) := by
      have hbalStar : wa * tStar ^ 2 = wb * (1 - tStar) ^ 2 := by
        rw [htStar_sub, hwa_sq, hwb_sq]; dsimp [tStar]; field_simp [(add_pos hsa hsb).ne']
      linarith
    rw [h1]; ring
  have hcoeff_ge : sa * sb ≤ wa * (t + tStar) + wb * ((1 - t) + (1 - tStar)) := by
    have h1 : wa * tStar + wb * (1 - tStar) = sa * sb := by
      rw [htStar_sub, hwa_sq, hwb_sq]; dsimp [tStar]; field_simp [(add_pos hsa hsb).ne']
    nlinarith [sub_nonneg.mpr ht1]
  have hcoeff_pos : 0 < wa * (t + tStar) + wb * ((1 - t) + (1 - tStar)) :=
    lt_of_lt_of_le (mul_pos hsa hsb) hcoeff_ge
  have hquad_I : |(wa * t ^ 2 - wb * (1 - t) ^ 2) * I| ≤ (wa + wb) * η := by
    have hid : (wa * t ^ 2 - wb * (1 - t) ^ 2) * I =
        wa * (t ^ 2 * I - D₁) + wb * (D₂ - (1 - t) ^ 2 * I) + (wa * D₁ - wb * D₂) := by ring
    rw [hid, sub_eq_zero.mpr hbal, add_zero]
    calc _ ≤ |wa * (t ^ 2 * I - D₁)| + |wb * (D₂ - (1 - t) ^ 2 * I)| := abs_add_le _ _
      _ = wa * |D₁ - t ^ 2 * I| + wb * |D₂ - (1 - t) ^ 2 * I| := by
            rw [abs_mul, abs_mul, abs_of_pos hwa, abs_of_pos hwb, abs_sub_comm (t ^ 2 * I)]
      _ ≤ wa * η + wb * η := by gcongr
      _ = (wa + wb) * η := by ring
  rw [hdiff_id, abs_mul, abs_mul, abs_of_pos hcoeff_pos, abs_of_pos hI] at hquad_I
  have hmul_le : (sa * sb * I) * |t - tStar| ≤ (wa + wb) * η := by
    calc (sa * sb * I) * |t - tStar|
        ≤ ((wa * (t + tStar) + wb * ((1 - t) + (1 - tStar))) * I) * |t - tStar| := by gcongr
      _ = |t - tStar| * (wa * (t + tStar) + wb * ((1 - t) + (1 - tStar))) * I := by ring
      _ ≤ (wa + wb) * η := hquad_I
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos (mul_pos hsa hsb) hI)]
  linarith [mul_comm (sa * sb * I) |t - tStar|]

end PrivateHelpers

section TreeSquareRootProtocol

universe u

/-- Bottom-up balancing coefficients attached to internal nodes of a binary aggregation tree. -/
inductive TreeCoeffs (α : Type u) where
  | leaf (val : α) : TreeCoeffs α
  | node (coeff : ℝ) (left right : TreeCoeffs α) : TreeCoeffs α

/-- Exact bottom-up square-root weight and convex combination coefficients propagated along an
aggregation tree `T`. -/
noncomputable def evalSqrtTree {α : Type u} [DecidableEq α] (w : α → ℝ) :
    AggTree α → ℝ × (α → ℝ)
  | .leaf i => (w i, Pi.single i 1)
  | .node l r =>
    let (wa, ca) := evalSqrtTree w l; let (wb, cb) := evalSqrtTree w r
    let wa' := max wa 0; let wb' := max wb 0
    let θ := Real.sqrt wb' / (Real.sqrt wa' + Real.sqrt wb')
    ((Real.sqrt wa' + Real.sqrt wb') ^ 2, (1 - θ) • ca + θ • cb)

/-- Bottom-up propagated weight and perturbation field for a tree of balancing coefficients `C`
acting on local perturbations `qEps p (h i) ε`. -/
noncomputable def evalPertTree {α : Type u} {Ω : Type*} (w : α → ℝ) (h : α → Ω → ℝ) :
    TreeCoeffs α → ℝ × (Ω → ℝ)
  | .leaf i => (w i, h i)
  | .node θ l r =>
    let (wa, ha) := evalPertTree w h l; let (wb, hb) := evalPertTree w h r
    ((Real.sqrt (max wa 0) + Real.sqrt (max wb 0)) ^ 2, segment ha hb θ)

/-- Validity predicate asserting that `C` follows the shape of `T` and solves the $D_f$-segment
balancing condition at every internal node at perturbation scale `ε`. -/
def IsValidTreeBalance {α : Type u} {Ω : Type*} [MeasurableSpace Ω]
    (f : ℝ → ℝ) (μ : Measure Ω) (p : Ω → ℝ) (w : α → ℝ) (h : α → Ω → ℝ) :
    AggTree α → TreeCoeffs α → ℝ → Prop
  | .leaf i, .leaf j, _ => i = j
  | .node l r, .node θ cl cr, ε =>
    IsValidTreeBalance f μ p w h l cl ε ∧ IsValidTreeBalance f μ p w h r cr ε ∧ IsSegmentBalancing
      (fun p₁ p₂ ↦ InformationTheory.fDiv f (densityMeasure μ p₁) (densityMeasure μ p₂))
      (evalPertTree w h cl).1 (evalPertTree w h cr).1
      (qEps p (evalPertTree w h cl).2 ε) (qEps p (evalPertTree w h cr).2 ε) θ
  | _, _, _ => False

/-- Tree-independent propagated root weight $W_T = (\sum_{i \in T} \sqrt{w_i})^2$. -/
noncomputable def treeSqrtMass {α : Type u} (w : α → ℝ) (T : AggTree α) : ℝ :=
  ((T.leaves.map (fun i ↦ Real.sqrt (w i))).sum) ^ 2

/-- Tree-independent first-order perturbation direction
$H_T = (\sum_{i \in T} \sqrt{w_i})^{-1} \sum_{i \in T} \sqrt{w_i} h_i$. -/
noncomputable def treeSqrtPert {α : Type u} {Ω : Type*} (w : α → ℝ) (h : α → Ω → ℝ)
    (T : AggTree α) : Ω → ℝ :=
  ((T.leaves.map (fun i ↦ Real.sqrt (w i))).sum)⁻¹ •
    (T.leaves.map (fun i ↦ Real.sqrt (w i) • h i)).sum

private lemma treeSqrtMass_leaf {α : Type u} {w : α → ℝ} {i : α} (hwi : 0 ≤ w i) :
    treeSqrtMass w (.leaf i) = w i := by simp [treeSqrtMass, Real.sq_sqrt hwi]

private lemma treeSqrtMass_node {α : Type u} (w : α → ℝ) (l r : AggTree α) :
    treeSqrtMass w (.node l r) =
      (Real.sqrt (treeSqrtMass w l) + Real.sqrt (treeSqrtMass w r)) ^ 2 := by
  have hnn : ∀ L : List α, 0 ≤ (L.map (fun i ↦ Real.sqrt (w i))).sum := fun L ↦
    List.sum_nonneg fun _ hx ↦ by
      rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact Real.sqrt_nonneg _
  dsimp [treeSqrtMass]; rw [AggTree.leaves_node, List.map_append, List.sum_append,
    Real.sqrt_sq (hnn _), Real.sqrt_sq (hnn _)]

private lemma treeSqrtMass_pos {α : Type u} {w : α → ℝ} {T : AggTree α}
    (hw : ∀ i ∈ T.leaves, 0 < w i) : 0 < treeSqrtMass w T := by
  induction T with
  | leaf i => rw [treeSqrtMass_leaf (hw i (by simp)).le]; exact hw i (by simp)
  | node l r ihl ihr =>
    rw [treeSqrtMass_node]; exact sq_pos_of_pos (add_pos
      (Real.sqrt_pos.mpr (ihl fun i hi ↦ hw i (by simp [hi])))
      (Real.sqrt_pos.mpr (ihr fun i hi ↦ hw i (by simp [hi]))))

private lemma treeSqrtSum_pos {α : Type u} {w : α → ℝ} {T : AggTree α}
    (hw : ∀ i ∈ T.leaves, 0 < w i) : 0 < (T.leaves.map (fun i ↦ Real.sqrt (w i))).sum := by
  have hnn : 0 ≤ (T.leaves.map (fun i ↦ Real.sqrt (w i))).sum := List.sum_nonneg fun _ hx ↦ by
    rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact Real.sqrt_nonneg _
  have hm : 0 < ((T.leaves.map (fun i ↦ Real.sqrt (w i))).sum) ^ 2 := treeSqrtMass_pos hw
  by_contra hle; push Not at hle
  have heq0 : (T.leaves.map (fun i ↦ Real.sqrt (w i))).sum = 0 := le_antisymm hle hnn
  rw [heq0, sq, mul_zero] at hm; exact lt_irrefl 0 hm

private lemma aestronglyMeasurable_treeSqrtPert {α : Type u} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {w : α → ℝ} {h : α → Ω → ℝ} {T : AggTree α}
    (hh : ∀ i ∈ T.leaves, AEStronglyMeasurable (h i) μ) :
    AEStronglyMeasurable (treeSqrtPert w h T) μ := by
  dsimp [treeSqrtPert]
  suffices hsum : ∀ (L : List α), (∀ i ∈ L, AEStronglyMeasurable (h i) μ) →
      AEStronglyMeasurable (L.map (fun i ↦ Real.sqrt (w i) • h i)).sum μ from
    (hsum T.leaves hh).const_smul _
  intro L hL; induction L with
  | nil => simp only [List.map_nil, List.sum_nil]; exact aestronglyMeasurable_const
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ((hL a (by simp)).const_smul _).add (ih fun i hi ↦ hL i (by simp [hi]))

private lemma treeSqrtPert_abs_div_le {α : Type u} {Ω : Type*} {w : α → ℝ} {p : Ω → ℝ}
    {h : α → Ω → ℝ} {T : AggTree α} {M : ℝ} (_hM : 0 ≤ M)
    (hw : ∀ i ∈ T.leaves, 0 < w i) {x : Ω} (_hpx : 0 < p x)
    (hh : ∀ i ∈ T.leaves, |h i x / p x| ≤ M) : |treeSqrtPert w h T x / p x| ≤ M := by
  dsimp [treeSqrtPert]; simp only [mul_div_assoc]; have hS_pos := treeSqrtSum_pos hw
  rw [abs_mul, abs_of_pos (inv_pos.mpr hS_pos), inv_mul_le_iff₀ hS_pos]
  suffices hsum : ∀ (L : List α), (∀ i ∈ L, |h i x / p x| ≤ M) →
      |(L.map (fun i ↦ Real.sqrt (w i) • h i)).sum x / p x| ≤
        (L.map (fun i ↦ Real.sqrt (w i))).sum * M from hsum T.leaves hh
  intro L hL; induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_div,
      mul_div_assoc, add_mul]
    calc |Real.sqrt (w a) * (h a x / p x) +
          (rest.map (fun i ↦ Real.sqrt (w i) • h i)).sum x / p x|
        ≤ |Real.sqrt (w a) * (h a x / p x)| +
            |(rest.map (fun i ↦ Real.sqrt (w i) • h i)).sum x / p x| := abs_add_le _ _
      _ = Real.sqrt (w a) * |h a x / p x| +
            |(rest.map (fun i ↦ Real.sqrt (w i) • h i)).sum x / p x| := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ Real.sqrt (w a) * M + (rest.map (fun i ↦ Real.sqrt (w i))).sum * M :=
          add_le_add (mul_le_mul_of_nonneg_left (hL a (by simp)) (Real.sqrt_nonneg _))
            (ih fun i hi ↦ hL i (by simp [hi]))

private lemma treeSqrtPert_node {α : Type u} {Ω : Type*} {w : α → ℝ} {h : α → Ω → ℝ}
    {l r : AggTree α} (hwl : ∀ i ∈ l.leaves, 0 < w i) (hwr : ∀ i ∈ r.leaves, 0 < w i) :
    treeSqrtPert w h (.node l r) = segment (treeSqrtPert w h l) (treeSqrtPert w h r)
      (Real.sqrt (treeSqrtMass w r) /
        (Real.sqrt (treeSqrtMass w l) + Real.sqrt (treeSqrtMass w r))) := by
  have hSl := treeSqrtSum_pos hwl; have hSr := treeSqrtSum_pos hwr
  have hsqrt_l : Real.sqrt (treeSqrtMass w l) = (l.leaves.map (fun i ↦ Real.sqrt (w i))).sum := by
    dsimp [treeSqrtMass]; exact Real.sqrt_sq hSl.le
  have hsqrt_r : Real.sqrt (treeSqrtMass w r) = (r.leaves.map (fun i ↦ Real.sqrt (w i))).sum := by
    dsimp [treeSqrtMass]; exact Real.sqrt_sq hSr.le
  rw [hsqrt_l, hsqrt_r]; set Sa := (l.leaves.map (fun i ↦ Real.sqrt (w i))).sum
  set Sb := (r.leaves.map (fun i ↦ Real.sqrt (w i))).sum
  have h1θ : 1 - Sb / (Sa + Sb) = Sa / (Sa + Sb) := by field_simp [(add_pos hSl hSr).ne']; ring
  dsimp [treeSqrtPert]; rw [segment_def, h1θ, AggTree.leaves_node, List.map_append,
    List.sum_append, List.map_append, List.sum_append, smul_smul, smul_smul]
  have hc1 : Sa / (Sa + Sb) * Sa⁻¹ = (Sa + Sb)⁻¹ := by field_simp [(add_pos hSl hSr).ne', hSl.ne']
  have hc2 : Sb / (Sa + Sb) * Sb⁻¹ = (Sa + Sb)⁻¹ := by field_simp [(add_pos hSl hSr).ne', hSr.ne']
  rw [hc1, hc2, smul_add]

/-- Propagated root weight of `evalSqrtTree` equals `treeSqrtMass`. -/
theorem evalSqrtTree_fst {α : Type u} [DecidableEq α] {w : α → ℝ} {T : AggTree α}
    (hw : ∀ i ∈ T.leaves, 0 < w i) : (evalSqrtTree w T).1 = treeSqrtMass w T := by
  induction T with
  | leaf i => simp [evalSqrtTree, treeSqrtMass_leaf (hw i (by simp)).le]
  | node l r ihl ihr =>
    have hwl : ∀ i ∈ l.leaves, 0 < w i := fun i hi ↦ hw i (by simp [hi])
    have hwr : ∀ i ∈ r.leaves, 0 < w i := fun i hi ↦ hw i (by simp [hi])
    simp only [evalSqrtTree, ihl hwl, ihr hwr, max_eq_left (treeSqrtMass_pos hwl).le,
      max_eq_left (treeSqrtMass_pos hwr).le]; exact (treeSqrtMass_node w l r).symm

/-- Linear combination of perturbations under `evalSqrtTree` equals `treeSqrtPert`. -/
theorem evalSqrtTree_snd_sum {m : ℕ} {Ω : Type*} {w : Fin m → ℝ} {h : Fin m → Ω → ℝ}
    {T : AggTree (Fin m)} (hw : ∀ i ∈ T.leaves, 0 < w i) :
    (∑ i : Fin m, (evalSqrtTree w T).2 i • h i) = treeSqrtPert w h T := by
  induction T with
  | leaf a =>
    simp only [evalSqrtTree, treeSqrtPert, AggTree.leaves_leaf, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [hb]) (by simp)]
    simp only [Pi.single_eq_same, one_smul]
    rw [smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hw a (by simp))).ne', one_smul]
  | node l r ihl ihr =>
    have hwl : ∀ i ∈ l.leaves, 0 < w i := fun i hi ↦ hw i (by simp [hi])
    have hwr : ∀ i ∈ r.leaves, 0 < w i := fun i hi ↦ hw i (by simp [hi])
    simp only [evalSqrtTree, evalSqrtTree_fst hwl, evalSqrtTree_fst hwr,
      max_eq_left (treeSqrtMass_pos hwl).le, max_eq_left (treeSqrtMass_pos hwr).le,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
      Finset.sum_add_distrib, ← Finset.smul_sum, ihl hwl, ihr hwr]
    rw [treeSqrtPert_node hwl hwr, segment_def]

private lemma evalPertTree_mem_span {α : Type u} {Ω : Type*} {w : α → ℝ} {h : α → Ω → ℝ}
    (C : TreeCoeffs α) : (evalPertTree w h C).2 ∈ Submodule.span ℝ (Set.range h) := by
  induction C with
  | leaf i => exact Submodule.subset_span ⟨i, rfl⟩
  | node θ l r ihl ihr =>
    simp only [evalPertTree, segment_def]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ ihl) (Submodule.smul_mem _ _ ihr)

private lemma treeSqrtPert_mem_span {α : Type u} {Ω : Type*} (w : α → ℝ) (h : α → Ω → ℝ)
    (T : AggTree α) : treeSqrtPert w h T ∈ Submodule.span ℝ (Set.range h) := by
  dsimp [treeSqrtPert]; refine Submodule.smul_mem _ _ ?_
  induction T.leaves with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)) ih

private lemma integrable_of_abs_div_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p u : Ω → ℝ} (hp : IsPosPDF μ p) (hu_meas : AEStronglyMeasurable u μ)
    {M : ℝ} (hu_bd : ∀ᵐ x ∂μ, |u x / p x| ≤ M) : Integrable u μ := by
  obtain ⟨_, hp_pos, _⟩ := (isPosPDF_iff μ p).mp hp
  refine (hp.isPDF.integrable.const_mul (max M 0)).mono' hu_meas ?_
  filter_upwards [hp_pos, hu_bd] with x hpx hux
  rw [Real.norm_eq_abs]; rw [abs_div, abs_of_pos hpx, div_le_iff₀ hpx] at hux
  exact hux.trans (mul_le_mul_of_nonneg_right (le_max_left M 0) hpx.le)

private lemma evalPertTree_props_of_valid {α : Type u} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℝ → ℝ} {p : Ω → ℝ} (hp : IsPosPDF μ p) {w : α → ℝ} {h : α → Ω → ℝ}
    {T : AggTree α} {C : TreeCoeffs α} {ε : ℝ} (hval : IsValidTreeBalance f μ p w h T C ε)
    (hw : ∀ i ∈ T.leaves, 0 < w i) (hh_meas : ∀ i ∈ T.leaves, AEStronglyMeasurable (h i) μ)
    (hh_int : ∀ i ∈ T.leaves, ∫ x, h i x ∂μ = 0)
    {M : ℝ} (hh_bd : ∀ i ∈ T.leaves, ∀ᵐ x ∂μ, |h i x / p x| ≤ M) :
    (evalPertTree w h C).1 = treeSqrtMass w T ∧ AEStronglyMeasurable (evalPertTree w h C).2 μ ∧
    (∫ x, (evalPertTree w h C).2 x ∂μ = 0) ∧ (∀ᵐ x ∂μ, |(evalPertTree w h C).2 x / p x| ≤ M) := by
  induction T generalizing C with
  | leaf i =>
    cases C with
    | node _ _ _ => simp [IsValidTreeBalance] at hval
    | leaf j =>
      simp only [IsValidTreeBalance] at hval; subst hval
      exact ⟨(treeSqrtMass_leaf (hw i (by simp)).le).symm, hh_meas i (by simp),
        hh_int i (by simp), hh_bd i (by simp)⟩
  | node l r ihl ihr =>
    cases C with
    | leaf _ => simp [IsValidTreeBalance] at hval
    | node θ cl cr =>
      rcases hval with ⟨hvl, hvr, hbal⟩
      have hwl : ∀ i ∈ l.leaves, 0 < w i := fun i hi ↦ hw i (by simp [hi])
      have hwr : ∀ i ∈ r.leaves, 0 < w i := fun i hi ↦ hw i (by simp [hi])
      obtain ⟨hfst_l, hmeas_l, hint_l, hbd_l⟩ := ihl hvl hwl
        (fun i hi ↦ hh_meas i (by simp [hi])) (fun i hi ↦ hh_int i (by simp [hi]))
        (fun i hi ↦ hh_bd i (by simp [hi]))
      obtain ⟨hfst_r, hmeas_r, hint_r, hbd_r⟩ := ihr hvr hwr
        (fun i hi ↦ hh_meas i (by simp [hi])) (fun i hi ↦ hh_int i (by simp [hi]))
        (fun i hi ↦ hh_bd i (by simp [hi]))
      obtain ⟨⟨ht0, ht1⟩, _⟩ := toReal_eq_of_isSegmentBalancing
        (hfst_l.symm ▸ treeSqrtMass_pos hwl).le (hfst_r.symm ▸ treeSqrtMass_pos hwr).le hbal
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [evalPertTree, hfst_l, hfst_r, max_eq_left (treeSqrtMass_pos hwl).le,
          max_eq_left (treeSqrtMass_pos hwr).le]; exact (treeSqrtMass_node w l r).symm
      · simp only [evalPertTree, segment_def]
        exact (hmeas_l.const_smul (1 - θ)).add (hmeas_r.const_smul θ)
      · have hint_l' := integrable_of_abs_div_le hp hmeas_l hbd_l
        have hint_r' := integrable_of_abs_div_le hp hmeas_r hbd_r
        simp only [evalPertTree, segment_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [integral_add (hint_l'.const_mul (1 - θ)) (hint_r'.const_mul θ),
          integral_const_mul, integral_const_mul, hint_l, hint_r]; ring
      · exact hbd_l.mp (hbd_r.mono fun x hxr hxl ↦ abs_segment_div_le ht0 ht1 hxl hxr)

private lemma exists_joint_pert_bound {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : Ω → ℝ} {h : Fin m → Ω → ℝ} {k : Ω → ℝ} (hh_bd : ∀ i, ∃ M : ℝ, ∀ᵐ x ∂μ, |h i x / p x| ≤ M)
    (hk_bd : ∃ Mk : ℝ, ∀ᵐ x ∂μ, |k x / p x| ≤ Mk) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ i, ∀ᵐ x ∂μ, |h i x / p x| ≤ M) ∧ (∀ᵐ x ∂μ, |k x / p x| ≤ M) := by
  choose M₀ hM₀ using hh_bd; obtain ⟨Mk, hMk⟩ := hk_bd
  refine ⟨max Mk 0 + ∑ i : Fin m, max (M₀ i) 0,
    add_nonneg (le_max_right _ _) (Finset.sum_nonneg fun i _ ↦ le_max_right _ _),
    fun i ↦ (hM₀ i).mono fun x hx ↦ hx.trans ((le_max_left (M₀ i) 0).trans
      ((Finset.single_le_sum (fun j _ ↦ le_max_right _ _) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left (le_max_right _ _)))),
    hMk.mono fun x hx ↦ hx.trans ((le_max_left Mk 0).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ le_max_right _ _)))⟩

private lemma balancing_coeff_close_of_perturbations {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℝ → ℝ} (hf : IsSmoothFDivergenceGen f)
    {p ha_star hb_star : Ω → ℝ} (hp : IsPosPDF μ p)
    (has_meas : AEStronglyMeasurable ha_star μ) (hbs_meas : AEStronglyMeasurable hb_star μ)
    {M : ℝ} (hM : 0 ≤ M)
    (has_bd : ∀ᵐ x ∂μ, |ha_star x / p x| ≤ M) (hbs_bd : ∀ᵐ x ∂μ, |hb_star x / p x| ≤ M)
    (hI_pos : 0 < ∫ x, (ha_star x - hb_star x) ^ 2 / p x ∂μ)
    {wa wb : ℝ} (hwa : 0 < wa) (hwb : 0 < wb) {γ : ℝ} (hγ : 0 < γ) :
    ∃ ε₀ > 0, ∃ δ₁ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∀ ha hb : Ω → ℝ,
      AEStronglyMeasurable ha μ → AEStronglyMeasurable hb μ →
      ∫ x, ha x ∂μ = 0 → ∫ x, hb x ∂μ = 0 →
      (∀ᵐ x ∂μ, |ha x / p x| ≤ M) → (∀ᵐ x ∂μ, |hb x / p x| ≤ M) →
      (∀ᵐ x ∂μ, |(ha x - ha_star x) / p x| ≤ δ₁) → (∀ᵐ x ∂μ, |(hb x - hb_star x) / p x| ≤ δ₁) →
      ∀ θ : ℝ, IsSegmentBalancing
        (fun p₁ p₂ ↦ InformationTheory.fDiv f (densityMeasure μ p₁) (densityMeasure μ p₂))
        wa wb (qEps p ha ε) (qEps p hb ε) θ →
        |θ - Real.sqrt wb / (Real.sqrt wa + Real.sqrt wb)| < γ := by
  obtain ⟨_, hp_pos, hp_int⟩ := (isPosPDF_iff μ p).mp hp
  let κ : ℝ := deriv (deriv f) 1 / 2
  have hκ : 0 < κ := half_pos ((isSmoothFDivergenceGen_iff f).mp hf).2.2.2.2
  let I : ℝ := ∫ x, (ha_star x - hb_star x) ^ 2 / p x ∂μ
  let C : ℝ := (wa + wb) / (Real.sqrt wa * Real.sqrt wb * I)
  have hC : 0 < C := div_pos (add_pos hwa hwb)
    (mul_pos (mul_pos (Real.sqrt_pos.mpr hwa) (Real.sqrt_pos.mpr hwb)) hI_pos)
  let η₁ : ℝ := κ * (γ / (4 * C)); have hη₁ : 0 < η₁ := mul_pos hκ (div_pos hγ (by positivity))
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := uniform_fDiv_qEps_bound hf hp hM hη₁
  let δ₁ : ℝ := (γ / (4 * C)) / (8 * (M + 1))
  have hδ₁ : 0 < δ₁ := div_pos (div_pos hγ (by positivity)) (by linarith)
  refine ⟨ε₀, hε₀_pos, δ₁, hδ₁, fun ε hε ha hb ha_meas hb_meas ha_int hb_int
    ha_bd hb_bd ha_close hb_close θ hbal ↦ ?_⟩
  obtain ⟨⟨ht0, ht1⟩, hbal_r⟩ := toReal_eq_of_isSegmentBalancing hwa.le hwb.le hbal
  let w := segment ha hb θ
  have hw_meas : AEStronglyMeasurable w μ := by
    dsimp [w]; rw [segment_def]; exact (ha_meas.const_smul (1 - θ)).add (hb_meas.const_smul θ)
  have hw_int : ∫ x, w x ∂μ = 0 := by
    have ha_i := integrable_of_abs_div_le hp ha_meas ha_bd
    have hb_i := integrable_of_abs_div_le hp hb_meas hb_bd
    dsimp [w]; rw [segment_def]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [integral_add (ha_i.const_mul (1 - θ)) (hb_i.const_mul θ),
      integral_const_mul, integral_const_mul, ha_int, hb_int]; ring
  have hw_bd : ∀ᵐ x ∂μ, |w x / p x| ≤ M :=
    ha_bd.mp (hb_bd.mono fun x hbx hax ↦ abs_segment_div_le ht0 ht1 hax hbx)
  obtain ⟨_, _, _, hbd1⟩ := hε₀ ε hε ha w ha_meas hw_meas ha_int hw_int ha_bd hw_bd
  obtain ⟨_, _, _, hbd2⟩ := hε₀ ε hε hb w hb_meas hw_meas hb_int hw_int hb_bd hw_bd
  rw [← segment_qEps_eq_qEps p ha hb ε θ] at hbd1 hbd2
  let Iab : ℝ := ∫ x, (ha x - hb x) ^ 2 / p x ∂μ
  have hI1 : ∫ x, (ha x - w x) ^ 2 / p x ∂μ = θ ^ 2 * Iab := by
    have hfun : (fun x ↦ (ha x - w x) ^ 2 / p x) = fun x ↦ θ ^ 2 * ((ha x - hb x) ^ 2 / p x) := by
      ext x; dsimp [w]; simp only [segment_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hfun, integral_const_mul]
  have hI2 : ∫ x, (hb x - w x) ^ 2 / p x ∂μ = (1 - θ) ^ 2 * Iab := by
    have hfun : (fun x ↦ (hb x - w x) ^ 2 / p x) =
        fun x ↦ (1 - θ) ^ 2 * ((ha x - hb x) ^ 2 / p x) := by
      ext x; dsimp [w]; simp only [segment_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hfun, integral_const_mul]
  rw [hI1] at hbd1; rw [hI2] at hbd2
  have hIab_diff : |Iab - I| ≤ 8 * M * δ₁ := by
    have hab_bd : ∀ᵐ x ∂μ, |(ha x - hb x) / p x| ≤ 2 * M :=
      ha_bd.mp (hb_bd.mono fun x hbx hax ↦ by rw [sub_div]; exact (abs_sub _ _).trans (by linarith))
    have habs_bd : ∀ᵐ x ∂μ, |(ha_star x - hb_star x) / p x| ≤ 2 * M :=
      has_bd.mp (hbs_bd.mono fun x hbx hax ↦ by
        rw [sub_div]; exact (abs_sub _ _).trans (by linarith))
    have hi1 : Integrable (fun x ↦ (ha x - hb x) ^ 2 / p x) μ :=
      (integrable_sq_div_of_abs_div_le hp (ha_meas.sub hb_meas) (by positivity) hab_bd).congr
        (ae_of_all μ fun _ ↦ rfl)
    have hi2 : Integrable (fun x ↦ (ha_star x - hb_star x) ^ 2 / p x) μ :=
      (integrable_sq_div_of_abs_div_le hp (has_meas.sub hbs_meas) (by positivity) habs_bd).congr
        (ae_of_all μ fun _ ↦ rfl)
    have hpt : ∀ᵐ x ∂μ, ‖(ha x - hb x) ^ 2 / p x - (ha_star x - hb_star x) ^ 2 / p x‖ ≤
        (8 * M * δ₁) * p x := by
      filter_upwards [hp_pos, hab_bd, habs_bd, ha_close, hb_close] with x hpx h1 h2 hc1 hc2
      rw [Real.norm_eq_abs]
      have hid : (ha x - hb x) ^ 2 / p x - (ha_star x - hb_star x) ^ 2 / p x =
          p x * (((ha x - ha_star x) / p x - (hb x - hb_star x) / p x) *
            ((ha x - hb x) / p x + (ha_star x - hb_star x) / p x)) := by
        field_simp [hpx.ne']; ring
      rw [hid, abs_mul, abs_mul, abs_of_pos hpx, mul_comm _ (p x)]
      refine mul_le_mul_of_nonneg_left ?_ hpx.le
      calc |(ha x - ha_star x) / p x - (hb x - hb_star x) / p x| *
            |(ha x - hb x) / p x + (ha_star x - hb_star x) / p x|
          ≤ (2 * δ₁) * (4 * M) := mul_le_mul ((abs_sub _ _).trans (by linarith))
            ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _) (by positivity)
        _ = 8 * M * δ₁ := by ring
    have hnorm := norm_integral_le_of_norm_le (hp.isPDF.integrable.const_mul (8 * M * δ₁)) hpt
    rwa [integral_sub hi1 hi2, integral_const_mul, hp_int, mul_one, Real.norm_eq_abs] at hnorm
  let D₁ : ℝ := (InformationTheory.fDiv f (densityMeasure μ (qEps p ha ε))
    (densityMeasure μ (segment (qEps p ha ε) (qEps p hb ε) θ))).toReal / (κ * ε ^ 2)
  let D₂ : ℝ := (InformationTheory.fDiv f (densityMeasure μ (qEps p hb ε))
    (densityMeasure μ (segment (qEps p ha ε) (qEps p hb ε) θ))).toReal / (κ * ε ^ 2)
  have hD_bd : ∀ {D s : ℝ}, |D - κ * ε ^ 2 * (s ^ 2 * Iab)| ≤ η₁ * ε ^ 2 → s ^ 2 ≤ 1 →
      |D / (κ * ε ^ 2) - s ^ 2 * I| ≤ η₁ / κ + 8 * M * δ₁ := by
    intro D s hbd hs
    have h1 := fDiv_qEps_ratio_bound hκ hε.1 hbd
    have h2 : |s ^ 2 * (Iab - I)| ≤ 8 * M * δ₁ := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg s)]; nlinarith [sq_nonneg s, abs_nonneg (Iab - I)]
    calc |D / (κ * ε ^ 2) - s ^ 2 * I| =
          |(D / (κ * ε ^ 2) - s ^ 2 * Iab) + s ^ 2 * (Iab - I)| := by ring_nf
      _ ≤ |D / (κ * ε ^ 2) - s ^ 2 * Iab| + |s ^ 2 * (Iab - I)| := abs_add_le _ _
      _ ≤ η₁ / κ + 8 * M * δ₁ := add_le_add h1 h2
  have hD₁ := hD_bd hbd1 (by nlinarith); have hD₂ := hD_bd hbd2 (by nlinarith)
  have hbal_real : wa * D₁ = wb * D₂ := by
    dsimp [D₁, D₂]; rw [mul_div_assoc', mul_div_assoc', hbal_r]
  have hq := quad_balance_ratio_bound hwa hwb ht0 ht1 hI_pos hD₁ hD₂ hbal_real
  have h1 : η₁ / κ = γ / (4 * C) := by dsimp [η₁]; field_simp [hκ.ne']
  have h2 : 8 * M * δ₁ ≤ γ / (4 * C) := by
    dsimp [δ₁]; rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) (by positivity),
      mul_assoc (8 * M), div_mul_cancel₀ _ (by positivity : (4 * C) ≠ 0)]; nlinarith
  have h3 : C * (η₁ / κ + 8 * M * δ₁) ≤ γ / 2 := by
    rw [h1]; calc C * (γ / (4 * C) + 8 * M * δ₁) ≤ C * (γ / (4 * C) + γ / (4 * C)) := by gcongr
      _ = γ / 2 := by field_simp [hC.ne']; norm_num
  linarith

private lemma node_pert_diff_div_le {px θ θStar ha hb has hbs δ₁ M γ δ : ℝ}
    (hpx : 0 < px) (ht0 : 0 ≤ θ) (ht1 : θ ≤ 1) (_hδ₁ : 0 ≤ δ₁) (hγ : 0 ≤ γ)
    (hcl : |(ha - has) / px| ≤ δ₁) (hcr : |(hb - hbs) / px| ≤ δ₁)
    (hθ : |θ - θStar| ≤ γ) (hab : |(has - hbs) / px| ≤ 2 * M)
    (hsum : δ₁ + γ * (2 * M) ≤ δ) :
    |((1 - θ) * ha + θ * hb - ((1 - θStar) * has + θStar * hbs)) / px| ≤ δ := by
  have hid : ((1 - θ) * ha + θ * hb - ((1 - θStar) * has + θStar * hbs)) / px =
      ((1 - θ) * ((ha - has) / px) + θ * ((hb - hbs) / px)) +
        (θ - θStar) * ((hbs - has) / px) := by field_simp [hpx.ne']; ring
  rw [hid]
  have ht1' : |(1 - θ) * ((ha - has) / px) + θ * ((hb - hbs) / px)| ≤ δ₁ := by
    calc _ ≤ |(1 - θ) * ((ha - has) / px)| + |θ * ((hb - hbs) / px)| := abs_add_le _ _
      _ = (1 - θ) * |(ha - has) / px| + θ * |(hb - hbs) / px| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0]
      _ ≤ (1 - θ) * δ₁ + θ * δ₁ := by nlinarith [ht0, sub_nonneg.mpr ht1]
      _ = δ₁ := by ring
  have ht2' : |(θ - θStar) * ((hbs - has) / px)| ≤ γ * (2 * M) := by
    rw [abs_mul, abs_div, abs_sub_comm hbs, ← abs_div]; exact mul_le_mul hθ hab (abs_nonneg _) hγ
  exact ((abs_add_le _ _).trans (add_le_add ht1' ht2')).trans hsum

private lemma sqrt_tree_ind {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℝ → ℝ} (hf : IsSmoothFDivergenceGen f) {p : Ω → ℝ} (hp : IsPosPDF μ p)
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) {h : Fin m → Ω → ℝ}
    (hh_meas : ∀ i, AEStronglyMeasurable (h i) μ) (hh_int : ∀ i, ∫ x, h i x ∂μ = 0)
    {M : ℝ} (hM : 0 ≤ M) (hh_bd : ∀ i, ∀ᵐ x ∂μ, |h i x / p x| ≤ M) (T : AggTree (Fin m)) :
    ∀ δ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∃ C : TreeCoeffs (Fin m), IsValidTreeBalance f μ p w h T C ε) ∧
      (∀ C : TreeCoeffs (Fin m), IsValidTreeBalance f μ p w h T C ε →
        ∀ᵐ x ∂μ, |((evalPertTree w h C).2 x - treeSqrtPert w h T x) / p x| ≤ δ) := by
  obtain ⟨_, hp_pos, _⟩ := (isPosPDF_iff μ p).mp hp
  have hvp : ∀ {T' : AggTree (Fin m)} {C' : TreeCoeffs (Fin m)} {ε' : ℝ},
      IsValidTreeBalance f μ p w h T' C' ε' →
        (evalPertTree w h C').1 = treeSqrtMass w T' ∧
        AEStronglyMeasurable (evalPertTree w h C').2 μ ∧
        (∫ x, (evalPertTree w h C').2 x ∂μ = 0) ∧
        (∀ᵐ x ∂μ, |(evalPertTree w h C').2 x / p x| ≤ M) := fun hv ↦
    evalPertTree_props_of_valid hp hv (fun i _ ↦ hw i) (fun i _ ↦ hh_meas i)
      (fun i _ ↦ hh_int i) (fun i _ ↦ hh_bd i)
  induction T with
  | leaf i =>
    intro δ hδ; filter_upwards [self_mem_nhdsWithin] with ε _
    refine ⟨⟨.leaf i, rfl⟩, fun C hC ↦ ?_⟩
    cases C with
    | node _ _ _ => simp [IsValidTreeBalance] at hC
    | leaf j =>
      simp only [IsValidTreeBalance] at hC; subst hC; filter_upwards with x
      simp only [evalPertTree, treeSqrtPert, AggTree.leaves_leaf, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, Pi.smul_apply, smul_eq_mul]
      rw [inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (hw i)).ne', sub_self, zero_div, abs_zero]
      exact hδ.le
  | node l r ihl ihr =>
    intro δ hδ; let wa : ℝ := treeSqrtMass w l; let wb : ℝ := treeSqrtMass w r
    have hwa : 0 < wa := treeSqrtMass_pos fun i _ ↦ hw i
    have hwb : 0 < wb := treeSqrtMass_pos fun i _ ↦ hw i
    let ha_star := treeSqrtPert w h l; let hb_star := treeSqrtPert w h r
    have has_meas : AEStronglyMeasurable ha_star μ :=
      aestronglyMeasurable_treeSqrtPert (w := w) (T := l) fun i _ ↦ hh_meas i
    have hbs_meas : AEStronglyMeasurable hb_star μ :=
      aestronglyMeasurable_treeSqrtPert (w := w) (T := r) fun i _ ↦ hh_meas i
    have hh_all : ∀ᵐ x ∂μ, ∀ i : Fin m, |h i x / p x| ≤ M := ae_all_iff.mpr hh_bd
    have has_bd : ∀ᵐ x ∂μ, |ha_star x / p x| ≤ M := hp_pos.mp (hh_all.mono fun x hx hpx ↦
      treeSqrtPert_abs_div_le hM (fun i _ ↦ hw i) hpx fun i _ ↦ hx i)
    have hbs_bd : ∀ᵐ x ∂μ, |hb_star x / p x| ≤ M := hp_pos.mp (hh_all.mono fun x hx hpx ↦
      treeSqrtPert_abs_div_le hM (fun i _ ↦ hw i) hpx fun i _ ↦ hx i)
    have hab_bd : ∀ᵐ x ∂μ, |(ha_star x - hb_star x) / p x| ≤ 2 * M := has_bd.mp
      (hbs_bd.mono fun x hbx hax ↦ by rw [sub_div]; exact (abs_sub _ _).trans (by linarith))
    have hI_int :=
      integrable_sq_div_of_abs_div_le hp (has_meas.sub hbs_meas) (by positivity) hab_bd
    have hI_nonneg_ae : ∀ᵐ x ∂μ, 0 ≤ (ha_star x - hb_star x) ^ 2 / p x :=
      hp_pos.mono fun x hpx ↦ div_nonneg (sq_nonneg _) hpx.le
    let θStar : ℝ := Real.sqrt wb / (Real.sqrt wa + Real.sqrt wb)
    have hstep : ∃ ε₁ > 0, ∃ δ₁ > 0, ε₁ * M ≤ 1 / 4 ∧
        ∀ ε ∈ Set.Ioo (0 : ℝ) ε₁, ∀ (θ : ℝ) (cl cr : TreeCoeffs (Fin m)),
          IsValidTreeBalance f μ p w h l cl ε → IsValidTreeBalance f μ p w h r cr ε →
          IsSegmentBalancing
            (fun p₁ p₂ ↦ InformationTheory.fDiv f (densityMeasure μ p₁) (densityMeasure μ p₂))
            (evalPertTree w h cl).1 (evalPertTree w h cr).1
            (qEps p (evalPertTree w h cl).2 ε) (qEps p (evalPertTree w h cr).2 ε) θ →
          (∀ᵐ x ∂μ, |((evalPertTree w h cl).2 x - ha_star x) / p x| ≤ δ₁) →
          (∀ᵐ x ∂μ, |((evalPertTree w h cr).2 x - hb_star x) / p x| ≤ δ₁) →
          ∀ᵐ x ∂μ, |((evalPertTree w h (.node θ cl cr)).2 x -
            treeSqrtPert w h (.node l r) x) / p x| ≤ δ := by
      let d₁ : ℝ := 4 * (M + 1); have hd₁ : 0 < d₁ := by dsimp [d₁]; linarith
      rcases eq_or_lt_of_le (integral_nonneg_of_ae hI_nonneg_ae) with hI0 | hI_pos
      · have hae_eq : ∀ᵐ x ∂μ, ha_star x = hb_star x := by
          have hz := (integral_eq_zero_iff_of_nonneg_ae hI_nonneg_ae hI_int).mp hI0.symm
          filter_upwards [hp_pos, hz] with x hpx hzx
          have hsq0 : (ha_star x - hb_star x) ^ 2 = 0 := by
            have := congrArg (· * p x) hzx; simpa [div_mul_cancel₀ _ hpx.ne'] using this
          exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
        refine ⟨1 / d₁, div_pos zero_lt_one hd₁, δ, hδ, ?_, ?_⟩
        · have hmul : (1 / d₁) * d₁ = 1 := one_div_mul_cancel hd₁.ne'
          dsimp [d₁] at hmul; nlinarith
        · intro ε _ θ cl cr hvl hvr hbal hcl hcr
          rw [(hvp hvl).1, (hvp hvr).1] at hbal
          obtain ⟨⟨ht0, ht1⟩, _⟩ := toReal_eq_of_isSegmentBalancing hwa.le hwb.le hbal
          have hθ_bd : |θ - θStar| ≤ 1 := abs_sub_le_iff.mpr
            ⟨by linarith [show 0 ≤ θStar by positivity], by
              linarith [show θStar ≤ 1 from div_le_one_of_le₀
                (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (by positivity)]⟩
          filter_upwards [hp_pos, hae_eq, hcl, hcr] with x hpx heqx hclx hcrx
          rw [treeSqrtPert_node (fun i _ ↦ hw i) (fun i _ ↦ hw i)]
          simp only [evalPertTree, segment_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          exact node_pert_diff_div_le (M := 0) hpx ht0 ht1 hδ.le zero_le_one hclx hcrx
            hθ_bd (by dsimp [ha_star, hb_star] at heqx; simp [heqx]) (by linarith)
      · let γ : ℝ := δ / (4 * (M + 1)); have hγ : 0 < γ := div_pos hδ (by linarith)
        obtain ⟨ε₀, hε₀_pos, δ₀, hδ₀_pos, hclose⟩ := balancing_coeff_close_of_perturbations
          hf hp has_meas hbs_meas hM has_bd hbs_bd hI_pos hwa hwb hγ
        refine ⟨min ε₀ (1 / d₁), lt_min hε₀_pos (div_pos zero_lt_one hd₁),
          min (δ / 2) δ₀, lt_min (half_pos hδ) hδ₀_pos, ?_, ?_⟩
        · have hmul : min ε₀ (1 / d₁) * d₁ ≤ 1 := by
            have := mul_le_mul_of_nonneg_right (min_le_right ε₀ (1 / d₁)) hd₁.le
            rwa [one_div_mul_cancel hd₁.ne'] at this
          dsimp [d₁] at hmul; nlinarith [lt_min hε₀_pos (div_pos zero_lt_one hd₁)]
        · intro ε hε θ cl cr hvl hvr hbal hcl hcr
          obtain ⟨hfl, hml, hil, hbl⟩ := hvp hvl; obtain ⟨hfr, hmr, hir, hbr⟩ := hvp hvr
          rw [hfl, hfr] at hbal
          obtain ⟨⟨ht0, ht1⟩, _⟩ := toReal_eq_of_isSegmentBalancing hwa.le hwb.le hbal
          have hθ_close := hclose ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
            _ _ hml hmr hil hir hbl hbr (hcl.mono fun _ hx ↦ hx.trans (min_le_right _ _))
            (hcr.mono fun _ hx ↦ hx.trans (min_le_right _ _)) θ hbal
          filter_upwards [hp_pos, hab_bd, hcl, hcr] with x hpx habx hclx hcrx
          rw [treeSqrtPert_node (fun i _ ↦ hw i) (fun i _ ↦ hw i)]
          simp only [evalPertTree, segment_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hγM : γ * (2 * M) ≤ δ / 2 := by
            dsimp [γ]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) zero_lt_two]
            nlinarith
          exact node_pert_diff_div_le hpx ht0 ht1 (half_pos hδ).le hγ.le
            (hclx.trans (min_le_left _ _)) (hcrx.trans (min_le_left _ _)) hθ_close.le habx
            (by linarith)
    obtain ⟨ε₁, hε₁_pos, δ₁, hδ₁_pos, hε₁M, hstep⟩ := hstep
    filter_upwards [Ioo_mem_nhdsGT hε₁_pos, ihl δ₁ hδ₁_pos, ihr δ₁ hδ₁_pos] with
      ε hε ⟨⟨cl₀, hvl₀⟩, hcl_all⟩ ⟨⟨cr₀, hvr₀⟩, hcr_all⟩
    obtain ⟨hfl₀, hml₀, hil₀, hbl₀⟩ := hvp hvl₀; obtain ⟨hfr₀, hmr₀, hir₀, hbr₀⟩ := hvp hvr₀
    obtain ⟨θ₀, _, hbal₀⟩ := exists_segmentBalancing_any_qEps hf hp hml₀ hmr₀ hil₀ hir₀
      hbl₀ hbr₀ hε.1 ((mul_le_mul_of_nonneg_right hε.2.le hM).trans hε₁M)
      (show 0 < (evalPertTree w h cl₀).1 from hfl₀.symm ▸ hwa)
      (show 0 < (evalPertTree w h cr₀).1 from hfr₀.symm ▸ hwb)
    refine ⟨⟨.node θ₀ cl₀ cr₀, hvl₀, hvr₀, hbal₀⟩, fun C hC ↦ ?_⟩
    cases C with
    | leaf _ => simp [IsValidTreeBalance] at hC
    | node θ cl cr =>
      rcases hC with ⟨hvl, hvr, hbal⟩
      exact hstep ε hε θ cl cr hvl hvr hbal (hcl_all cl hvl) (hcr_all cr hvr)

/-- Eventual existence of a valid bottom-up $D_f$-balancing tree choice along any binary
aggregation tree `T` (`cor:sqrt-first-order`, existence). -/
theorem cor_sqrt_first_order_exists {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℝ → ℝ} (hf : IsSmoothFDivergenceGen f) {p : Ω → ℝ} (hp : IsPosPDF μ p)
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) {h : Fin m → Ω → ℝ}
    (hh_meas : ∀ i, AEStronglyMeasurable (h i) μ) (hh_int : ∀ i, ∫ x, h i x ∂μ = 0)
    (hh_bd : ∀ i, ∃ M : ℝ, ∀ᵐ x ∂μ, |h i x / p x| ≤ M) (T : AggTree (Fin m)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ C : TreeCoeffs (Fin m), IsValidTreeBalance f μ p w h T C ε := by
  obtain ⟨M, hM, hh_bd', _⟩ := exists_joint_pert_bound (k := (0 : Ω → ℝ)) hh_bd
    ⟨0, ae_of_all μ fun x ↦ by simp⟩
  filter_upwards [sqrt_tree_ind hf hp hw hh_meas hh_int hM hh_bd' T 1 zero_lt_one] with ε hε
  exact hε.1

/-- For every valid family of bottom-up $D_f$-balancing choices along `T`, the propagated root
weight equals $(\sum_{i \in T} \sqrt{w_i})^2$ and the output density satisfies
$p_{\mathrm{out},\varepsilon} = p + \varepsilon H_T + r_\varepsilon$ with $r_\varepsilon$ in
the span of `{h i}` and $\|r_\varepsilon / p\|_{L^\infty(\mu)} = o(\varepsilon)$
(`cor:sqrt-first-order`, tree-independence). -/
theorem cor_sqrt_first_order_remainder {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℝ → ℝ} (hf : IsSmoothFDivergenceGen f) {p : Ω → ℝ} (hp : IsPosPDF μ p)
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) {h : Fin m → Ω → ℝ}
    (hh_meas : ∀ i, AEStronglyMeasurable (h i) μ) (hh_int : ∀ i, ∫ x, h i x ∂μ = 0)
    (hh_bd : ∀ i, ∃ M : ℝ, ∀ᵐ x ∂μ, |h i x / p x| ≤ M) (T : AggTree (Fin m))
    {C : ℝ → TreeCoeffs (Fin m)}
    (hC : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsValidTreeBalance f μ p w h T (C ε) ε) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), (evalPertTree w h (C ε)).1 = treeSqrtMass w T) ∧
    (∀ ε : ℝ, qEps p (evalPertTree w h (C ε)).2 ε - qEps p (treeSqrtPert w h T) ε ∈
      Submodule.span ℝ (Set.range h)) ∧
    ∀ δ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂μ,
      |(qEps p (evalPertTree w h (C ε)).2 ε x - qEps p (treeSqrtPert w h T) ε x) / p x| ≤
        δ * ε := by
  obtain ⟨M, hM, hh_bd', _⟩ := exists_joint_pert_bound (k := (0 : Ω → ℝ)) hh_bd
    ⟨0, ae_of_all μ fun x ↦ by simp⟩
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hC] with ε hε
    exact (evalPertTree_props_of_valid hp hε (fun i _ ↦ hw i)
      (fun i _ ↦ hh_meas i) (fun i _ ↦ hh_int i) (fun i _ ↦ hh_bd' i)).1
  · intro ε
    rw [show qEps p (evalPertTree w h (C ε)).2 ε - qEps p (treeSqrtPert w h T) ε =
      ε • ((evalPertTree w h (C ε)).2 - treeSqrtPert w h T) by ext x; simp [qEps_apply]; ring]
    exact Submodule.smul_mem _ ε
      (Submodule.sub_mem _ (evalPertTree_mem_span (C ε)) (treeSqrtPert_mem_span w h T))
  · intro δ hδ
    filter_upwards [self_mem_nhdsWithin, hC,
      sqrt_tree_ind hf hp hw hh_meas hh_int hM hh_bd' T δ hδ] with ε (hε_pos : 0 < ε) hval hrem
    filter_upwards [hrem.2 (C ε) hval] with x hx
    rw [show (qEps p (evalPertTree w h (C ε)).2 ε x - qEps p (treeSqrtPert w h T) ε x) / p x =
      ε * (((evalPertTree w h (C ε)).2 x - treeSqrtPert w h T x) / p x) by
        simp only [qEps_apply]; ring,
      abs_mul, abs_of_pos hε_pos, mul_comm]
    exact mul_le_mul_of_nonneg_right hx hε_pos.le

end TreeSquareRootProtocol

section GlobalBarycenterLocal

/-- Weighted linear combination $\bar{h} = (\sum_i w_i)^{-1} \sum_i w_i h_i$. -/
noncomputable def weightedBaryPert {m : ℕ} {Ω : Type*} (w : Fin m → ℝ) (h : Fin m → Ω → ℝ)
    (x : Ω) : ℝ :=
  (∑ i : Fin m, w i)⁻¹ * ∑ i : Fin m, w i * h i x

/-- Second-order weighted $f$-divergence barycenter objective
$Q(k) = \sum_i w_i \int (h_i - k)^2 / p \, \mathrm{d}\mu$. -/
noncomputable def baryQuadObj {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (w : Fin m → ℝ) (p : Ω → ℝ) (h : Fin m → Ω → ℝ) (k : Ω → ℝ) : ℝ :=
  ∑ i : Fin m, w i * ∫ x, (h i x - k x) ^ 2 / p x ∂μ

/-- Second-order Taylor expansion of the weighted $f$-divergence barycenter objective around `p`
(`prop:global-barycenter-local`, asymptotic expansion). -/
theorem prop_global_barycenter_local_expansion {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℝ → ℝ} (hf : IsSmoothFDivergenceGen f)
    {p : Ω → ℝ} (hp : IsPosPDF μ p) {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {h : Fin m → Ω → ℝ} (hh_meas : ∀ i, AEStronglyMeasurable (h i) μ)
    (hh_int : ∀ i, ∫ x, h i x ∂μ = 0) (hh_bd : ∀ i, ∃ M : ℝ, ∀ᵐ x ∂μ, |h i x / p x| ≤ M)
    {k : Ω → ℝ} (hk_meas : AEStronglyMeasurable k μ) (hk_int : ∫ x, k x ∂μ = 0)
    (hk_bd : ∃ Mk : ℝ, ∀ᵐ x ∂μ, |k x / p x| ≤ Mk) : Tendsto (fun ε ↦
      ((∑ i : Fin m, w i * (InformationTheory.fDiv f
        (densityMeasure μ (qEps p (h i) ε)) (densityMeasure μ (qEps p k ε))).toReal) -
        (deriv (deriv f) 1 / 2) * ε ^ 2 * baryQuadObj μ w p h k) / ε ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M, hM, hh_bd', hk_bd'⟩ := exists_joint_pert_bound hh_bd hk_bd
  let W : ℝ := ∑ i : Fin m, w i; have hW : 0 ≤ W := Finset.sum_nonneg fun i _ ↦ (hw i).le
  rw [Metric.tendsto_nhds]; intro δ hδ
  let η : ℝ := δ / (2 * (W + 1)); have hη : 0 < η := div_pos hδ (by linarith)
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := uniform_fDiv_qEps_bound hf hp hM hη
  filter_upwards [Ioo_mem_nhdsGT hε₀_pos] with ε hε
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (sq_pos_of_pos hε.1),
    div_lt_iff₀ (sq_pos_of_pos hε.1)]
  rw [show (∑ i : Fin m, w i * (InformationTheory.fDiv f
      (densityMeasure μ (qEps p (h i) ε)) (densityMeasure μ (qEps p k ε))).toReal) -
      (deriv (deriv f) 1 / 2) * ε ^ 2 * baryQuadObj μ w p h k =
      ∑ i : Fin m, w i * ((InformationTheory.fDiv f
        (densityMeasure μ (qEps p (h i) ε)) (densityMeasure μ (qEps p k ε))).toReal -
        (deriv (deriv f) 1 / 2) * ε ^ 2 * ∫ x, (h i x - k x) ^ 2 / p x ∂μ) by
    dsimp [baryQuadObj]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring]
  have hle : |∑ i : Fin m, w i * ((InformationTheory.fDiv f
      (densityMeasure μ (qEps p (h i) ε)) (densityMeasure μ (qEps p k ε))).toReal -
      (deriv (deriv f) 1 / 2) * ε ^ 2 * ∫ x, (h i x - k x) ^ 2 / p x ∂μ)| ≤ W * (η * ε ^ 2) := by
    calc _ ≤ ∑ i : Fin m, |w i * ((InformationTheory.fDiv f
            (densityMeasure μ (qEps p (h i) ε)) (densityMeasure μ (qEps p k ε))).toReal -
            (deriv (deriv f) 1 / 2) * ε ^ 2 * ∫ x, (h i x - k x) ^ 2 / p x ∂μ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin m, w i * (η * ε ^ 2) := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul, abs_of_pos (hw i)]; exact mul_le_mul_of_nonneg_left
            (hε₀ ε hε (h i) k (hh_meas i) hk_meas (hh_int i) hk_int (hh_bd' i) hk_bd').2.2.2
            (hw i).le
      _ = W * (η * ε ^ 2) := (Finset.sum_mul _ _ _).symm
  have hWη : W * η < δ := by dsimp [η]; rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]; nlinarith
  exact lt_of_le_of_lt hle (by nlinarith [sq_pos_of_pos hε.1])

/-- Exact quadratic decomposition and uniqueness of the linear barycenter minimizer
$\bar{h} = (\sum_i w_i)^{-1} \sum_i w_i h_i$ (`prop:global-barycenter-local`, minimizer). -/
theorem prop_global_barycenter_local_minimizer {m : ℕ} [NeZero m] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : Ω → ℝ} (hp : IsPosPDF μ p)
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {h : Fin m → Ω → ℝ} (hh_meas : ∀ i, AEStronglyMeasurable (h i) μ)
    (hh_bd : ∀ i, ∃ M : ℝ, ∀ᵐ x ∂μ, |h i x / p x| ≤ M)
    {k : Ω → ℝ} (hk_meas : AEStronglyMeasurable k μ)
    (hk_bd : ∃ Mk : ℝ, ∀ᵐ x ∂μ, |k x / p x| ≤ Mk) : baryQuadObj μ w p h k =
      baryQuadObj μ w p h (weightedBaryPert w h) +
        (∑ i : Fin m, w i) * ∫ x, (k x - weightedBaryPert w h x) ^ 2 / p x ∂μ ∧
    baryQuadObj μ w p h (weightedBaryPert w h) ≤ baryQuadObj μ w p h k ∧
    (baryQuadObj μ w p h k = baryQuadObj μ w p h (weightedBaryPert w h) ↔
      k =ᵐ[μ] weightedBaryPert w h) := by
  obtain ⟨_, hp_pos, _⟩ := (isPosPDF_iff μ p).mp hp
  obtain ⟨M, hM, hh_bd', hk_bd'⟩ := exists_joint_pert_bound hh_bd hk_bd
  let W : ℝ := ∑ i : Fin m, w i
  have hW_pos : 0 < W := Finset.sum_pos (fun i _ ↦ hw i) Finset.univ_nonempty
  have hbar_meas : AEStronglyMeasurable (weightedBaryPert w h) μ :=
    ((Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦ (hh_meas i).const_mul (w i)).const_mul
      (∑ i : Fin m, w i)⁻¹).congr (ae_of_all μ fun x ↦ by
        simp only [weightedBaryPert, Finset.sum_apply])
  have hbar_bd : ∀ᵐ x ∂μ, |weightedBaryPert w h x / p x| ≤ M := by
    filter_upwards [hp_pos, ae_all_iff.mpr hh_bd'] with x hpx hx; simp only [weightedBaryPert]
    rw [mul_div_assoc, abs_mul, abs_of_pos (inv_pos.mpr hW_pos), inv_mul_le_iff₀ hW_pos,
      Finset.sum_div]
    calc _ ≤ ∑ i : Fin m, |w i * h i x / p x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin m, w i * M := Finset.sum_le_sum fun i _ ↦ by
          rw [mul_div_assoc, abs_mul, abs_of_pos (hw i)]
          exact mul_le_mul_of_nonneg_left (hx i) (hw i).le
      _ = W * M := (Finset.sum_mul _ _ _).symm
  have hint_sq : ∀ {u v : Ω → ℝ}, AEStronglyMeasurable u μ → AEStronglyMeasurable v μ →
      (∀ᵐ x ∂μ, |u x / p x| ≤ M) → (∀ᵐ x ∂μ, |v x / p x| ≤ M) →
      Integrable (fun x ↦ (u x - v x) ^ 2 / p x) μ := fun hu hv hub hvb ↦
    integrable_sq_div_of_abs_div_le hp (hu.sub hv) (add_nonneg hM hM) (hub.mp
      (hvb.mono fun x h2 h1 ↦ by rw [sub_div]; exact (abs_sub _ _).trans (add_le_add h1 h2)))
  have hint_hk := fun i ↦ hint_sq (hh_meas i) hk_meas (hh_bd' i) hk_bd'
  have hint_hbar := fun i ↦ hint_sq (hh_meas i) hbar_meas (hh_bd' i) hbar_bd
  have hint_kbar := hint_sq hk_meas hbar_meas hk_bd' hbar_bd
  have hpt_id : ∀ᵐ x ∂μ, ∑ i : Fin m, w i * ((h i x - k x) ^ 2 / p x) =
      ∑ i : Fin m, w i * ((h i x - weightedBaryPert w h x) ^ 2 / p x) +
        W * ((k x - weightedBaryPert w h x) ^ 2 / p x) := by
    filter_upwards [hp_pos] with x hpx
    have horth : ∑ i : Fin m, w i * (h i x - weightedBaryPert w h x) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, weightedBaryPert]
      rw [mul_inv_cancel_left₀ hW_pos.ne', sub_self]
    have hsplit : ∀ i : Fin m, w i * ((h i x - k x) ^ 2 / p x) =
        w i * ((h i x - weightedBaryPert w h x) ^ 2 / p x) +
          w i * ((k x - weightedBaryPert w h x) ^ 2 / p x) -
          (2 * ((k x - weightedBaryPert w h x) / p x)) *
            (w i * (h i x - weightedBaryPert w h x)) := fun i ↦ by field_simp [hpx.ne']; ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, horth, mul_zero, sub_zero]; dsimp [W]
  have hdecomp : baryQuadObj μ w p h k =
      baryQuadObj μ w p h (weightedBaryPert w h) +
        W * ∫ x, (k x - weightedBaryPert w h x) ^ 2 / p x ∂μ := by
    dsimp [baryQuadObj]
    rw [show (∑ i : Fin m, w i * ∫ x, (h i x - k x) ^ 2 / p x ∂μ) =
        ∫ x, ∑ i : Fin m, w i * ((h i x - k x) ^ 2 / p x) ∂μ by
      rw [MeasureTheory.integral_finsetSum _ fun i _ ↦ (hint_hk i).const_mul (w i)]
      exact Finset.sum_congr rfl fun i _ ↦ (integral_const_mul _ _).symm, integral_congr_ae hpt_id,
      ← integral_const_mul,
      MeasureTheory.integral_add
        (MeasureTheory.integrable_finsetSum _ fun i _ ↦ (hint_hbar i).const_mul (w i))
        (hint_kbar.const_mul W),
      MeasureTheory.integral_finsetSum _ fun i _ ↦ (hint_hbar i).const_mul (w i)]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
  have hnonneg_ae : ∀ᵐ x ∂μ, 0 ≤ (k x - weightedBaryPert w h x) ^ 2 / p x :=
    hp_pos.mono fun x hpx ↦ div_nonneg (sq_nonneg _) hpx.le
  refine ⟨hdecomp, by linarith [mul_nonneg hW_pos.le (integral_nonneg_of_ae hnonneg_ae)], ?_⟩
  rw [hdecomp, add_eq_left, mul_eq_zero, or_iff_right hW_pos.ne',
    integral_eq_zero_iff_of_nonneg_ae hnonneg_ae hint_kbar]
  refine ⟨fun hz ↦ ?_, fun hae ↦ hae.mono fun x hx ↦ by simp [hx]⟩
  filter_upwards [hp_pos, hz] with x hpx hzx
  have hsq0 : (k x - weightedBaryPert w h x) ^ 2 = 0 := by
    have := congrArg (· * p x) hzx; simpa [div_mul_cancel₀ _ hpx.ne'] using this
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

end GlobalBarycenterLocal

section FIncompatibility

/-- No normalized additive-weight coefficient $b / (a + b)$ can satisfy smooth $f$-divergence
segment balancing on close local perturbations when $a \ne b$ (`cor:f-incompatibility`). -/
theorem cor_f_incompatibility_of_normalized {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℝ → ℝ} (hf : IsSmoothFDivergenceGen f) {p h : Ω → ℝ}
    (hp : IsPosPDF μ p) (hh_meas : AEStronglyMeasurable h μ)
    (hh_int : ∫ x, h x ∂μ = 0) (hI_pos : 0 < ∫ x, (h x) ^ 2 / p x ∂μ)
    (hh_bd : ∃ M : ℝ, ∀ᵐ x ∂μ, |h x / p x| ≤ M) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hbal : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsSegmentBalancing
      (fun p₁ p₂ ↦ InformationTheory.fDiv f (densityMeasure μ p₁) (densityMeasure μ p₂))
      a b p (qEps p h ε) (b / (a + b))) : a = b := by
  have heq : b / (a + b) = Real.sqrt b / (Real.sqrt a + Real.sqrt b) :=
    tendsto_nhds_unique tendsto_const_nhds
      (thm_f_local_square_root_tendsto hf hp hh_meas hh_int hI_pos hh_bd ha hb hbal)
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hcross : b * (Real.sqrt a + Real.sqrt b) = Real.sqrt b * (a + b) :=
    (div_eq_div_iff (add_pos ha hb).ne' (add_pos hsa hsb).ne').mp heq
  have ha_sq : a = (Real.sqrt a) ^ 2 := (Real.sq_sqrt ha.le).symm
  have hb_sq : b = (Real.sqrt b) ^ 2 := (Real.sq_sqrt hb.le).symm
  have h1 : b * Real.sqrt a = a * Real.sqrt b := by linarith
  have hdiff : Real.sqrt a * Real.sqrt b * (Real.sqrt b - Real.sqrt a) = 0 := by
    calc Real.sqrt a * Real.sqrt b * (Real.sqrt b - Real.sqrt a)
        = (Real.sqrt b) ^ 2 * Real.sqrt a - (Real.sqrt a) ^ 2 * Real.sqrt b := by ring
      _ = b * Real.sqrt a - a * Real.sqrt b := by rw [← ha_sq, ← hb_sq]
      _ = 0 := sub_eq_zero.mpr h1
  rw [ha_sq, hb_sq, sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (mul_pos hsa hsb).ne')]

/-- Any weight-only pooling coefficient rule satisfying $\alpha(a, b) = b / (a + b)$ for all
$a, b > 0$ is incompatible with smooth $f$-divergence segment balancing on close local
perturbations (`cor:f-incompatibility`). -/
theorem cor_f_incompatibility_of_coeff_rule {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℝ → ℝ} (hf : IsSmoothFDivergenceGen f) {p h : Ω → ℝ}
    (hp : IsPosPDF μ p) (hh_meas : AEStronglyMeasurable h μ)
    (hh_int : ∫ x, h x ∂μ = 0) (hI_pos : 0 < ∫ x, (h x) ^ 2 / p x ∂μ)
    (hh_bd : ∃ M : ℝ, ∀ᵐ x ∂μ, |h x / p x| ≤ M) {α : ℝ × ℝ → ℝ}
    (hnorm : ∀ {a b : ℝ}, 0 < a → 0 < b → α (a, b) = b / (a + b))
    (hbal : ∀ {a b : ℝ}, 0 < a → 0 < b → ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsSegmentBalancing
      (fun p₁ p₂ ↦ InformationTheory.fDiv f (densityMeasure μ p₁) (densityMeasure μ p₂))
      a b p (qEps p h ε) (α (a, b))) : False := by
  have h12 := hbal zero_lt_one zero_lt_two; rw [hnorm zero_lt_one zero_lt_two] at h12
  have heq := cor_f_incompatibility_of_normalized hf hp hh_meas hh_int hI_pos hh_bd
    zero_lt_one zero_lt_two h12
  norm_num at heq

/-- Full compositional incompatibility (`cor:f-incompatibility`): no continuous weight-only
segment-balancing rule `α : ℝ × ℝ → ℝ` with additive output weight `a + b` can simultaneously be
commutative and associative over all convex PDF classes containing three affinely independent
densities and satisfy smooth $f$-divergence segment balancing on all sufficiently close local
perturbation pairs. -/
theorem cor_f_incompatibility_of_pdfClass_monoid.{u, v} {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℝ → ℝ} (hf : IsSmoothFDivergenceGen f)
    {p h : Ω → ℝ} (hp : IsPosPDF μ p) (hh_meas : AEStronglyMeasurable h μ)
    (hh_int : ∫ x, h x ∂μ = 0) (hI_pos : 0 < ∫ x, (h x) ^ 2 / p x ∂μ)
    (hh_bd : ∃ M : ℝ, ∀ᵐ x ∂μ, |h x / p x| ≤ M) {α : ℝ × ℝ → ℝ}
    (hα_cont : ContinuousOn α (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)))
    (hα_mem : ∀ a > 0, ∀ b > 0, α (a, b) ∈ Set.Ioo (0 : ℝ) 1)
    (h_pdf : ∀ (Ω' : Type v) [MeasurableSpace Ω'] (μ' : Measure Ω')
      (P : Set (Ω' → ℝ)),
      Convex ℝ P → (∀ q ∈ P, IsPDF μ' q) →
      (∃ q : Fin 3 → Ω' → ℝ, (∀ i, q i ∈ P) ∧ AffineIndependent ℝ q) →
      (∀ a > 0, ∀ b > 0, ∀ x ∈ P, ∀ y ∈ P,
        weightOnlyOp α a b x y = weightOnlyOp α b a y x) ∧
      (∀ a > 0, ∀ b > 0, ∀ c > 0, ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P,
        let ab := weightOnlyOp α a b x y
        let bc := weightOnlyOp α b c y z
        weightOnlyOp α ab.1 c ab.2 z = weightOnlyOp α a bc.1 x bc.2))
    (hbal : ∀ {a b : ℝ}, 0 < a → 0 < b → ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsSegmentBalancing
      (fun p₁ p₂ ↦ InformationTheory.fDiv f (densityMeasure μ p₁) (densityMeasure μ p₂))
      a b p (qEps p h ε) (α (a, b))) : False := by
  have hnorm : ∀ {a b : ℝ}, 0 < a → 0 < b → α (a, b) = b / (a + b) := fun ha hb ↦
    thm_converse_pdfClass hα_cont hα_mem h_pdf _ ha _ hb
  exact cor_f_incompatibility_of_coeff_rule hf hp hh_meas hh_int hI_pos hh_bd hnorm hbal

end FIncompatibility

end Papers.arxiv_2606_05871
