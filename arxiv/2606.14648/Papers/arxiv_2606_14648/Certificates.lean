module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Chumpitaz-Flores, My Duong, Juan S.
   Borrero, Kaixun Hua, "Which Directions Matter? Sparse Design for Affine Robust Optimization",
   arXiv:2606.14648 (v1), https://arxiv.org/abs/2606.14648v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2606_14648.Formulation

/-!
# Deterministic Error Bounds and Probe-Set Bridges (`arXiv:2606.14648v1`)

Lean 4 formalization under standard Lean axioms of Section 3.1 (*Deterministic Error Bounds*),
Appendix C.3, Appendix E (*Average-to-Worst Bridge on the Finite Probe Set*), and Appendix F.2
(*Operationalizing the $\varepsilon$ term*) of Pedro Chumpitaz-Flores, My Duong, Juan S. Borrero,
and Kaixun Hua, *Which Directions Matter? Sparse Design for Affine Robust Optimization*
(`arXiv:2606.14648v1`, <https://arxiv.org/abs/2606.14648v1>).

## Main declarations

- **Dictionary pseudometric and $\varepsilon$-nets**: `Papers.arxiv_2606_14648.dictPseudometric`,
  `Papers.arxiv_2606_14648.dictPseudometric_nonneg`,
  `Papers.arxiv_2606_14648.dictPseudometric_self`,
  `Papers.arxiv_2606_14648.dictPseudometric_comm`,
  `Papers.arxiv_2606_14648.dictPseudometric_triangle`,
  `Papers.arxiv_2606_14648.abs_inner_sub_le_dictPseudometric`, `Papers.arxiv_2606_14648.IsENet`,
  `Papers.arxiv_2606_14648.isENet_iff`, `Papers.arxiv_2606_14648.isENet_image_iff`.
- **Lipschitz bounds and $\varepsilon$-net bridge**:
  `Papers.arxiv_2606_14648.abs_dirSupport_sub_le_dictPseudometric`,
  `Papers.arxiv_2606_14648.abs_alignDeficit_sub_le`, `Papers.arxiv_2606_14648.optValGapFun`,
  `Papers.arxiv_2606_14648.optValGap`, `Papers.arxiv_2606_14648.enet_bridge_pointwiseFun`,
  `Papers.arxiv_2606_14648.enet_bridge_pointwise`, `Papers.arxiv_2606_14648.enet_bridge_optGap`.
- **Grid construction via Lipschitzness**: `Papers.arxiv_2606_14648.dictDualNorm`,
  `Papers.arxiv_2606_14648.dictPseudometric_le_mul_norm`,
  `Papers.arxiv_2606_14648.dictDualNormOfEquiv`,
  `Papers.arxiv_2606_14648.dictPseudometric_le_dictDualNormOfEquiv_mul_norm`,
  `Papers.arxiv_2606_14648.isENet_image_of_lipschitz`,
  `Papers.arxiv_2606_14648.isENet_image_of_le_div`,
  `Papers.arxiv_2606_14648.isENet_image_of_continuousLinearMap`,
  `Papers.arxiv_2606_14648.isENet_of_partition_diam_le`.
- **Average-to-worst bridge on a finite probe set**: `Papers.arxiv_2606_14648.avgDeficit`,
  `Papers.arxiv_2606_14648.supportCoverage_univ_sub_eq_avgDeficit`,
  `Papers.arxiv_2606_14648.localOccupancy`, `Papers.arxiv_2606_14648.one_le_localOccupancy`,
  `Papers.arxiv_2606_14648.max_alignDeficit_le_avgDeficit_add`,
  `Papers.arxiv_2606_14648.max_alignDeficit_le_sInf`,
  `Papers.arxiv_2606_14648.optValGap_le_surrogateGap_add`,
  `Papers.arxiv_2606_14648.optValGap_le_surrogateGap_sInf`.
- **Empirical discretization error and witness**:
  `Papers.arxiv_2606_14648.empiricalDiscretizationErr`,
  `Papers.arxiv_2606_14648.empiricalDiscretizationErr_nonneg`,
  `Papers.arxiv_2606_14648.empiricalDiscretizationErr_mono_net`,
  `Papers.arxiv_2606_14648.exists_fin_two_certificate_witness`.

## Source correspondence

`arXiv:2606.14648v1`: Section 3.1 (`content/1_Method.tex`,
`\eqref{eq:dD}`, Theorem `\ref{thm:enet-bridge}`, Remark `\ref{rmk:enet-const}`), Appendix C.3
(`content/0_appendix_theo_1.tex`), Appendix E
(`content/0_appendix_theo_1.tex`, Proposition
`\ref{prop:avg_to_worst_bridge}`, Corollary `\ref{cor:surrogate_to_value_gap}`), and Appendix F.2
(`content/0_appendix_exp.tex`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2606_14648

/-! ### Dictionary Pseudometric and $\varepsilon$-Nets -/

section DictionaryPseudometric

/-- Dictionary-induced pseudometric `d_D(s, s') = max_{i ∈ [N]₀} |⟪d_i, s - s'⟫|`. -/
def dictPseudometric {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (s s' : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (Finset.univ : Finset (Option (Fin N))).sup' Finset.univ_nonempty
    fun i ↦ |⟪augAtom d i, s - s'⟫_ℝ|
lemma dictPseudometric_def {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (s s' : EuclideanSpace ℝ (Fin p)) : dictPseudometric d s s' =
      (Finset.univ : Finset (Option (Fin N))).sup' Finset.univ_nonempty
        fun i ↦ |⟪augAtom d i, s - s'⟫_ℝ| := by rfl

private lemma abs_inner_augAtom_sub_le_dictPseudometric {p N : ℕ}
    (d : Fin N → EuclideanSpace ℝ (Fin p)) (s s' : EuclideanSpace ℝ (Fin p))
    (k : Option (Fin N)) : |⟪augAtom d k, s - s'⟫_ℝ| ≤ dictPseudometric d s s' :=
  Finset.le_sup' (fun j ↦ |⟪augAtom d j, s - s'⟫_ℝ|) (Finset.mem_univ k)

lemma abs_inner_sub_le_dictPseudometric {p N : ℕ}
    (d : Fin N → EuclideanSpace ℝ (Fin p)) (s s' : EuclideanSpace ℝ (Fin p)) (i : Fin N) :
    |⟪d i, s - s'⟫_ℝ| ≤ dictPseudometric d s s' :=
  abs_inner_augAtom_sub_le_dictPseudometric d s s' (some i)

@[simp] lemma dictPseudometric_nonneg {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (s s' : EuclideanSpace ℝ (Fin p)) : 0 ≤ dictPseudometric d s s' :=
  (abs_nonneg _).trans (abs_inner_augAtom_sub_le_dictPseudometric d s s' none)

@[simp] lemma dictPseudometric_self {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (s : EuclideanSpace ℝ (Fin p)) : dictPseudometric d s s = 0 :=
  le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by simp) (dictPseudometric_nonneg d s s)

lemma dictPseudometric_comm {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (s s' : EuclideanSpace ℝ (Fin p)) :
    dictPseudometric d s s' = dictPseudometric d s' s := by
  simp only [dictPseudometric_def]; congr 1; ext i
  rw [← neg_sub s s', inner_neg_right, abs_neg]

lemma dictPseudometric_triangle {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (s₁ s₂ s₃ : EuclideanSpace ℝ (Fin p)) :
    dictPseudometric d s₁ s₃ ≤ dictPseudometric d s₁ s₂ + dictPseudometric d s₂ s₃ := by
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  have hsplit : s₁ - s₃ = (s₁ - s₂) + (s₂ - s₃) := by abel
  rw [hsplit, inner_add_right]
  exact (abs_add_le _ _).trans (add_le_add
    (abs_inner_augAtom_sub_le_dictPseudometric d s₁ s₂ i)
    (abs_inner_augAtom_sub_le_dictPseudometric d s₂ s₃ i))

lemma dictPseudometric_le_iff {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (s s' : EuclideanSpace ℝ (Fin p)) (c : ℝ) :
    dictPseudometric d s s' ≤ c ↔ 0 ≤ c ∧ ∀ i : Fin N, |⟪d i, s - s'⟫_ℝ| ≤ c := by
  rw [dictPseudometric_def, Finset.sup'_le_iff]
  refine ⟨fun h ↦ ⟨by simpa using h none (Finset.mem_univ none),
    fun i ↦ h (some i) (Finset.mem_univ (some i))⟩, fun ⟨hc, hd⟩ k _ ↦ ?_⟩
  cases k with
  | none => simpa using hc
  | some i => exact hd i

/-- Predicate asserting that a finite set `T` is an `eps`-net of a direction set `Q` in
`dictPseudometric d`: for every `s ∈ Q`, there exists `t ∈ T` with
`dictPseudometric d s t ≤ eps`. -/
@[expose] def IsENet {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p)) (eps : ℝ)
    (Q : Set (EuclideanSpace ℝ (Fin p))) (T : Finset (EuclideanSpace ℝ (Fin p))) : Prop :=
  ∀ s ∈ Q, ∃ t ∈ T, dictPseudometric d s t ≤ eps

lemma isENet_def {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p)) (eps : ℝ)
    (Q : Set (EuclideanSpace ℝ (Fin p))) (T : Finset (EuclideanSpace ℝ (Fin p))) :
    IsENet d eps Q T = (∀ s ∈ Q, ∃ t ∈ T, dictPseudometric d s t ≤ eps) := rfl

@[simp, grind =] lemma isENet_iff {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p)) (eps : ℝ)
    (Q : Set (EuclideanSpace ℝ (Fin p))) (T : Finset (EuclideanSpace ℝ (Fin p))) :
    IsENet d eps Q T ↔ ∀ s ∈ Q, ∃ t ∈ T, dictPseudometric d s t ≤ eps := Iff.rfl

lemma isENet_image_iff {E : Type*} {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p)) (eps : ℝ)
    (q : E → EuclideanSpace ℝ (Fin p)) (X : Set E) (T : Finset (EuclideanSpace ℝ (Fin p))) :
    IsENet d eps (q '' X) T ↔ ∀ x ∈ X, ∃ t ∈ T, dictPseudometric d (q x) t ≤ eps :=
  Set.forall_mem_image

lemma IsENet.nonempty_of_mem {p N : ℕ} {d : Fin N → EuclideanSpace ℝ (Fin p)} {eps : ℝ}
    {Q : Set (EuclideanSpace ℝ (Fin p))} {T : Finset (EuclideanSpace ℝ (Fin p))}
    (hnet : IsENet d eps Q T) {s : EuclideanSpace ℝ (Fin p)} (hs : s ∈ Q) : T.Nonempty :=
  let ⟨t, ht, _⟩ := hnet s hs; ⟨t, ht⟩

lemma IsENet.nonempty_of_nonempty {p N : ℕ} {d : Fin N → EuclideanSpace ℝ (Fin p)} {eps : ℝ}
    {Q : Set (EuclideanSpace ℝ (Fin p))} {T : Finset (EuclideanSpace ℝ (Fin p))}
    (hnet : IsENet d eps Q T) (hQ : Q.Nonempty) : T.Nonempty :=
  let ⟨_, hs⟩ := hQ; hnet.nonempty_of_mem hs

lemma IsENet.mono {p N : ℕ} {d : Fin N → EuclideanSpace ℝ (Fin p)} {eps eps' : ℝ}
    {Q : Set (EuclideanSpace ℝ (Fin p))} {T : Finset (EuclideanSpace ℝ (Fin p))}
    (hnet : IsENet d eps Q T) (h : eps ≤ eps') : IsENet d eps' Q T :=
  fun s hs ↦ let ⟨t, ht, hdist⟩ := hnet s hs; ⟨t, ht, hdist.trans h⟩

lemma IsENet.anti_set {p N : ℕ} {d : Fin N → EuclideanSpace ℝ (Fin p)} {eps : ℝ}
    {Q₁ Q₂ : Set (EuclideanSpace ℝ (Fin p))} {T : Finset (EuclideanSpace ℝ (Fin p))}
    (hnet : IsENet d eps Q₂ T) (hQ : Q₁ ⊆ Q₂) : IsENet d eps Q₁ T :=
  fun s hs ↦ hnet s (hQ hs)

end DictionaryPseudometric

/-! ### Lipschitz Bounds and the $\varepsilon$-Net Bridge Theorem -/

section ENetBridge

private lemma dirSupport_sub_le_dictPseudometric {p N : ℕ}
    (d : Fin N → EuclideanSpace ℝ (Fin p)) (S : Finset (Fin N))
    (s s' : EuclideanSpace ℝ (Fin p)) :
    dirSupport d S s - dirSupport d S s' ≤ dictPseudometric d s s' := by
  obtain ⟨k, hk, hmax⟩ := exists_mem_augSet_dirSupport_eq d S s
  have hle : ⟪augAtom d k, s'⟫_ℝ ≤ dirSupport d S s' := inner_augAtom_le_dirSupport d S s' hk
  calc dirSupport d S s - dirSupport d S s'
    _ ≤ ⟪augAtom d k, s⟫_ℝ - ⟪augAtom d k, s'⟫_ℝ := by linarith
    _ = ⟪augAtom d k, s - s'⟫_ℝ := (inner_sub_right _ _ _).symm
    _ ≤ |⟪augAtom d k, s - s'⟫_ℝ| := le_abs_self _
    _ ≤ dictPseudometric d s s' := abs_inner_augAtom_sub_le_dictPseudometric d s s' k

/-- `1`-Lipschitzness of `s ↦ dirSupport d S s` with respect to `dictPseudometric d`. -/
theorem abs_dirSupport_sub_le_dictPseudometric {p N : ℕ}
    (d : Fin N → EuclideanSpace ℝ (Fin p)) (S : Finset (Fin N))
    (s s' : EuclideanSpace ℝ (Fin p)) :
    |dirSupport d S s - dirSupport d S s'| ≤ dictPseudometric d s s' :=
  abs_sub_le_iff.mpr ⟨dirSupport_sub_le_dictPseudometric d S s s',
    dictPseudometric_comm d s' s ▸ dirSupport_sub_le_dictPseudometric d S s' s⟩

/-- `2`-Lipschitzness of `s ↦ alignDeficit d S s` with respect to `dictPseudometric d`. -/
theorem abs_alignDeficit_sub_le {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (S : Finset (Fin N)) (s s' : EuclideanSpace ℝ (Fin p)) :
    |alignDeficit d S s - alignDeficit d S s'| ≤ 2 * dictPseudometric d s s' := by
  rw [alignDeficit_def, alignDeficit_def]
  have hsplit : (dirSupport d Finset.univ s - dirSupport d S s) -
      (dirSupport d Finset.univ s' - dirSupport d S s') =
      (dirSupport d Finset.univ s - dirSupport d Finset.univ s') -
      (dirSupport d S s - dirSupport d S s') := by ring
  rw [hsplit]
  calc |(dirSupport d Finset.univ s - dirSupport d Finset.univ s') -
        (dirSupport d S s - dirSupport d S s')|
    _ ≤ |dirSupport d Finset.univ s - dirSupport d Finset.univ s'| +
          |dirSupport d S s - dirSupport d S s'| := abs_sub _ _
    _ ≤ dictPseudometric d s s' + dictPseudometric d s s' :=
          add_le_add (abs_dirSupport_sub_le_dictPseudometric d Finset.univ s s')
            (abs_dirSupport_sub_le_dictPseudometric d S s s')
    _ = 2 * dictPseudometric d s s' := by ring

private lemma alignDeficit_le_sup'_add_of_isENet {p N : ℕ}
    {d : Fin N → EuclideanSpace ℝ (Fin p)} {eps : ℝ}
    {Q : Set (EuclideanSpace ℝ (Fin p))} {T : Finset (EuclideanSpace ℝ (Fin p))}
    (S : Finset (Fin N)) (hnet : IsENet d eps Q T)
    {s : EuclideanSpace ℝ (Fin p)} (hs : s ∈ Q) :
    alignDeficit d S s ≤ T.sup' (hnet.nonempty_of_mem hs) (alignDeficit d S) + 2 * eps := by
  obtain ⟨t, ht, hdist⟩ := hnet s hs
  have hlip := (abs_sub_le_iff.mp (abs_alignDeficit_sub_le d S s t)).1
  linarith [Finset.le_sup' (alignDeficit d S) ht]

/-- Unbundled optimal value gap `inf_{x ∈ X} Φ_{[N]}(x) - inf_{x ∈ X} Φ_S(x)`. -/
@[expose] def optValGapFun {n p N : ℕ} (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (d : Fin N → EuclideanSpace ℝ (Fin p)) (r : ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (S : Finset (Fin N)) : ℝ :=
  sInf (robustObjFun b q d r Finset.univ '' X) - sInf (robustObjFun b q d r S '' X)

lemma optValGapFun_def {n p N : ℕ} (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (d : Fin N → EuclideanSpace ℝ (Fin p)) (r : ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (S : Finset (Fin N)) :
    optValGapFun b q d r X S =
      sInf (robustObjFun b q d r Finset.univ '' X) - sInf (robustObjFun b q d r S '' X) := rfl

/-- Optimal value gap `inf_{x ∈ X} Φ_{[N]}(x) - inf_{x ∈ X} Φ_S(x)` for an
`AffineRobustProblem`. -/
@[expose] def optValGap {n p N : ℕ} (prob : AffineRobustProblem n p N) (S : Finset (Fin N)) : ℝ :=
  optValGapFun prob.b prob.q prob.d prob.r prob.X S

lemma optValGap_def {n p N : ℕ} (prob : AffineRobustProblem n p N) (S : Finset (Fin N)) :
    optValGap prob S = optValGapFun prob.b prob.q prob.d prob.r prob.X S := rfl

lemma optValGap_eq {n p N : ℕ} (prob : AffineRobustProblem n p N) (S : Finset (Fin N)) :
    optValGap prob S =
      sInf (robustObj prob Finset.univ '' prob.X) - sInf (robustObj prob S '' prob.X) := rfl

@[simp] lemma optValGap_nonneg {n p N : ℕ} (prob : AffineRobustProblem n p N)
    (S : Finset (Fin N)) : 0 ≤ optValGap prob S := sub_nonneg.mpr (optVal_le_optVal_univ prob S)

@[simp] lemma optValGap_univ {n p N : ℕ} (prob : AffineRobustProblem n p N) :
    optValGap prob Finset.univ = 0 := sub_self _

/-- Unbundled pointwise $\varepsilon$-net bridge bound: for `0 ≤ r` and an `eps`-net `T` of
`q '' X` in `dictPseudometric d`, `Φ_{[N]}(x) - Φ_S(x) ≤ r * (max_{s ∈ T} Δ_S(s) + 2 * eps)` for
all `x ∈ X`. -/
theorem enet_bridge_pointwiseFun {n p N : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (d : Fin N → EuclideanSpace ℝ (Fin p)) {r : ℝ} (hr : 0 ≤ r) (S : Finset (Fin N))
    (T : Finset (EuclideanSpace ℝ (Fin p))) (eps : ℝ) (hnet : IsENet d eps (q '' X) T)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) :
    robustObjFun b q d r Finset.univ x - robustObjFun b q d r S x ≤
      r * (T.sup' (hnet.nonempty_of_mem (Set.mem_image_of_mem q hx)) (alignDeficit d S) +
        2 * eps) := by
  have hsub : robustObjFun b q d r Finset.univ x - robustObjFun b q d r S x =
      r * alignDeficit d S (q x) := by simp only [robustObjFun_def, alignDeficit_def]; ring
  rw [hsub]
  exact mul_le_mul_of_nonneg_left
    (alignDeficit_le_sup'_add_of_isENet S hnet (Set.mem_image_of_mem q hx)) hr

/-- Pointwise $\varepsilon$-net bridge bound: for an `AffineRobustProblem` and an `eps`-net `T`
of `prob.q '' prob.X` in `dictPseudometric prob.d`,
`robustObj prob Finset.univ x - robustObj prob S x ≤ prob.r * (max_{s ∈ T} Δ_S(s) + 2 * eps)`
for all `x ∈ prob.X`. -/
theorem enet_bridge_pointwise {n p N : ℕ} (prob : AffineRobustProblem n p N)
    (S : Finset (Fin N)) (T : Finset (EuclideanSpace ℝ (Fin p))) (eps : ℝ)
    (hnet : IsENet prob.d eps (prob.q '' prob.X) T)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ prob.X) :
    robustObj prob Finset.univ x - robustObj prob S x ≤
      prob.r * (T.sup' (hnet.nonempty_of_nonempty (prob.nonempty_X.image prob.q))
        (alignDeficit prob.d S) + 2 * eps) :=
  enet_bridge_pointwiseFun prob.b prob.q prob.d prob.r_nonneg S T eps hnet hx

/-- Unbundled $\varepsilon$-net bridge bound for `Φ_{[N]}(xFull) - Φ_S(xS)`: for any `xS ∈ X`
and any minimizer `xFull` of `Φ_{[N]}` on `X`,
`Φ_{[N]}(xFull) - Φ_S(xS) ≤ r * (max_{s ∈ T} Δ_S(s) + 2 * eps)`. -/
theorem enet_bridge_optGapFun_of_isMinOn {n p N : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (d : Fin N → EuclideanSpace ℝ (Fin p)) {r : ℝ} (hr : 0 ≤ r) (S : Finset (Fin N))
    (T : Finset (EuclideanSpace ℝ (Fin p))) (eps : ℝ) (hnet : IsENet d eps (q '' X) T)
    {xS xFull : EuclideanSpace ℝ (Fin n)} (hxS_mem : xS ∈ X)
    (hxFull_min : IsMinOn (robustObjFun b q d r Finset.univ) X xFull) :
    robustObjFun b q d r Finset.univ xFull - robustObjFun b q d r S xS ≤
      r * (T.sup' (hnet.nonempty_of_mem (Set.mem_image_of_mem q hxS_mem)) (alignDeficit d S) +
        2 * eps) :=
  (sub_le_sub_right (hxFull_min hxS_mem) (robustObjFun b q d r S xS)).trans
    (enet_bridge_pointwiseFun b q d hr S T eps hnet hxS_mem)

/-- $\varepsilon$-net bridge bound for `robustObj prob Finset.univ xFull - robustObj prob S xS`:
for any `xS ∈ prob.X` and any minimizer `xFull` of `robustObj prob Finset.univ` on `prob.X`,
`robustObj prob Finset.univ xFull - robustObj prob S xS ≤ prob.r * (max_{s ∈ T} Δ_S(s) + 2 * eps)`.
-/
theorem enet_bridge_optGap_of_isMinOn {n p N : ℕ} (prob : AffineRobustProblem n p N)
    (S : Finset (Fin N)) (T : Finset (EuclideanSpace ℝ (Fin p))) (eps : ℝ)
    (hnet : IsENet prob.d eps (prob.q '' prob.X) T) {xS xFull : EuclideanSpace ℝ (Fin n)}
    (hxS_mem : xS ∈ prob.X)
    (hxFull_min : IsMinOn (robustObj prob Finset.univ) prob.X xFull) :
    robustObj prob Finset.univ xFull - robustObj prob S xS ≤
      prob.r * (T.sup' (hnet.nonempty_of_nonempty (prob.nonempty_X.image prob.q))
        (alignDeficit prob.d S) + 2 * eps) :=
  enet_bridge_optGapFun_of_isMinOn prob.b prob.q prob.d prob.r_nonneg S T eps hnet
    hxS_mem hxFull_min

private lemma isLeast_image_of_isMinOn' {α : Type*} {X : Set α} {f : α → ℝ} {x : α}
    (hx : x ∈ X) (hmin : IsMinOn f X x) : IsLeast (f '' X) (f x) :=
  ⟨⟨x, hx, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩

lemma optValGap_eq_sub_of_isMinOn {n p N : ℕ} (prob : AffineRobustProblem n p N)
    (S : Finset (Fin N)) {xS xFull : EuclideanSpace ℝ (Fin n)}
    (hxS_mem : xS ∈ prob.X) (hxS_min : IsMinOn (robustObj prob S) prob.X xS)
    (hxFull_mem : xFull ∈ prob.X)
    (hxFull_min : IsMinOn (robustObj prob Finset.univ) prob.X xFull) :
    optValGap prob S = robustObj prob Finset.univ xFull - robustObj prob S xS := by
  rw [optValGap_eq, (isLeast_image_of_isMinOn' hxFull_mem hxFull_min).csInf_eq,
    (isLeast_image_of_isMinOn' hxS_mem hxS_min).csInf_eq]

/-- Unbundled $\varepsilon$-net bridge theorem for optimal values: on nonempty compact `X` with
continuous `b, q` and `0 ≤ r`, if `T` is an `eps`-net of `q '' X` in `dictPseudometric d`, then
`optValGapFun b q d r X S ≤ r * (max_{s ∈ T} Δ_S(s) + 2 * eps)`. -/
theorem enet_bridge_optGapFun {n p N : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    {b : EuclideanSpace ℝ (Fin n) → ℝ} (hb : ContinuousOn b X)
    {q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} (hq : ContinuousOn q X)
    (d : Fin N → EuclideanSpace ℝ (Fin p)) {r : ℝ} (hr : 0 ≤ r) (S : Finset (Fin N))
    (T : Finset (EuclideanSpace ℝ (Fin p))) (eps : ℝ) (hnet : IsENet d eps (q '' X) T) :
    optValGapFun b q d r X S ≤
      r * (T.sup' (hnet.nonempty_of_nonempty (hX_ne.image q)) (alignDeficit d S) + 2 * eps) := by
  obtain ⟨xS, hxS_mem, hxS_min⟩ := exists_isMinOn_robustObjFun hX_ne hX_comp hb hq d r S
  obtain ⟨xFull, hxFull_mem, hxFull_min⟩ :=
    exists_isMinOn_robustObjFun hX_ne hX_comp hb hq d r Finset.univ
  rw [optValGapFun_def, (isLeast_image_of_isMinOn' hxFull_mem hxFull_min).csInf_eq,
    (isLeast_image_of_isMinOn' hxS_mem hxS_min).csInf_eq]
  exact enet_bridge_optGapFun_of_isMinOn b q d hr S T eps hnet hxS_mem hxFull_min

/-- $\varepsilon$-net bridge theorem for optimal values: for `prob : AffineRobustProblem n p N` and
an `eps`-net `T` of `prob.q '' prob.X` in `dictPseudometric prob.d`,
`optValGap prob S ≤ prob.r * (max_{s ∈ T} Δ_S(s) + 2 * eps)`. -/
theorem enet_bridge_optGap {n p N : ℕ} (prob : AffineRobustProblem n p N)
    (S : Finset (Fin N)) (T : Finset (EuclideanSpace ℝ (Fin p))) (eps : ℝ)
    (hnet : IsENet prob.d eps (prob.q '' prob.X) T) :
    optValGap prob S ≤
      prob.r * (T.sup' (hnet.nonempty_of_nonempty (prob.nonempty_X.image prob.q))
        (alignDeficit prob.d S) + 2 * eps) :=
  enet_bridge_optGapFun prob.nonempty_X prob.isCompact_X prob.continuousOn_b prob.continuousOn_q
    prob.d prob.r_nonneg S T eps hnet

end ENetBridge

/-! ### Grid Construction via Lipschitzness -/

section GridConstruction

/-- Dual dictionary norm `‖D‖_* = max_{i ∈ [N]₀} ‖d_i‖` with respect to the Euclidean norm on
`EuclideanSpace ℝ (Fin p)`. -/
def dictDualNorm {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p)) : ℝ :=
  (Finset.univ : Finset (Option (Fin N))).sup' Finset.univ_nonempty fun i ↦ ‖augAtom d i‖
lemma dictDualNorm_def {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p)) :
    dictDualNorm d =
      (Finset.univ : Finset (Option (Fin N))).sup' Finset.univ_nonempty
        fun i ↦ ‖augAtom d i‖ := by rfl

private lemma norm_augAtom_le_dictDualNorm {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (k : Option (Fin N)) : ‖augAtom d k‖ ≤ dictDualNorm d :=
  Finset.le_sup' (fun j ↦ ‖augAtom d j‖) (Finset.mem_univ k)

lemma norm_le_dictDualNorm {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p)) (i : Fin N) :
    ‖d i‖ ≤ dictDualNorm d := norm_augAtom_le_dictDualNorm d (some i)

@[simp] lemma dictDualNorm_nonneg {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p)) :
    0 ≤ dictDualNorm d := (norm_nonneg _).trans (norm_augAtom_le_dictDualNorm d none)

/-- Comparison between the dictionary pseudometric and the Euclidean norm:
`dictPseudometric d s s' ≤ dictDualNorm d * ‖s - s'‖`. -/
theorem dictPseudometric_le_mul_norm {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (s s' : EuclideanSpace ℝ (Fin p)) :
    dictPseudometric d s s' ≤ dictDualNorm d * ‖s - s'‖ := by
  refine Finset.sup'_le _ _ fun k _ ↦ ?_
  calc |⟪augAtom d k, s - s'⟫_ℝ|
    _ ≤ ‖augAtom d k‖ * ‖s - s'‖ := abs_real_inner_le_norm (augAtom d k) (s - s')
    _ ≤ dictDualNorm d * ‖s - s'‖ :=
          mul_le_mul_of_nonneg_right (norm_augAtom_le_dictDualNorm d k) (norm_nonneg (s - s'))

/-- Dual dictionary norm `‖D‖_* = max_{i ∈ [N]₀} ‖d_i‖_*` induced by equipping
`EuclideanSpace ℝ (Fin p)` with the norm pulled back along
`e : EuclideanSpace ℝ (Fin p) ≃L[ℝ] F` for an arbitrary seminormed space `F`. -/
def dictDualNormOfEquiv {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F] {p N : ℕ}
    (e : EuclideanSpace ℝ (Fin p) ≃L[ℝ] F) (d : Fin N → EuclideanSpace ℝ (Fin p)) : ℝ :=
  (Finset.univ : Finset (Option (Fin N))).sup' Finset.univ_nonempty
    fun k ↦ ‖(innerSL ℝ (augAtom d k)).comp e.symm.toContinuousLinearMap‖
lemma dictDualNormOfEquiv_def {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F] {p N : ℕ}
    (e : EuclideanSpace ℝ (Fin p) ≃L[ℝ] F) (d : Fin N → EuclideanSpace ℝ (Fin p)) :
    dictDualNormOfEquiv e d = (Finset.univ : Finset (Option (Fin N))).sup' Finset.univ_nonempty
      fun k ↦ ‖(innerSL ℝ (augAtom d k)).comp e.symm.toContinuousLinearMap‖ := by rfl

@[simp] lemma dictDualNormOfEquiv_nonneg {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {p N : ℕ} (e : EuclideanSpace ℝ (Fin p) ≃L[ℝ] F) (d : Fin N → EuclideanSpace ℝ (Fin p)) :
    0 ≤ dictDualNormOfEquiv e d :=
  (norm_nonneg _).trans (Finset.le_sup'
    (fun j ↦ ‖(innerSL ℝ (augAtom d j)).comp e.symm.toContinuousLinearMap‖) (Finset.mem_univ none))

/-- General dual-norm bound: for any norm `s ↦ ‖e s‖` on `ℝ^p` with induced dual dictionary norm
`dictDualNormOfEquiv e d`, `dictPseudometric d s s' ≤ dictDualNormOfEquiv e d * ‖e (s - s')‖`. -/
theorem dictPseudometric_le_dictDualNormOfEquiv_mul_norm {F : Type*}
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] {p N : ℕ}
    (e : EuclideanSpace ℝ (Fin p) ≃L[ℝ] F) (d : Fin N → EuclideanSpace ℝ (Fin p))
    (s s' : EuclideanSpace ℝ (Fin p)) :
    dictPseudometric d s s' ≤ dictDualNormOfEquiv e d * ‖e (s - s')‖ := by
  refine Finset.sup'_le _ _ fun k _ ↦ ?_
  let φ := (innerSL ℝ (augAtom d k)).comp e.symm.toContinuousLinearMap
  have hφ : ⟪augAtom d k, s - s'⟫_ℝ = φ (e (s - s')) := by simp [φ]
  have hle : ‖φ‖ ≤ dictDualNormOfEquiv e d := Finset.le_sup'
    (fun j ↦ ‖(innerSL ℝ (augAtom d j)).comp e.symm.toContinuousLinearMap‖) (Finset.mem_univ k)
  calc |⟪augAtom d k, s - s'⟫_ℝ|
    _ = ‖φ (e (s - s'))‖ := by rw [hφ, Real.norm_eq_abs]
    _ ≤ ‖φ‖ * ‖e (s - s')‖ := φ.le_opNorm (e (s - s'))
    _ ≤ dictDualNormOfEquiv e d * ‖e (s - s')‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)

/-- Grid construction for `IsENet` on a general seminormed space `E`: if `q` is `Lq`-Lipschitz on
`X` and every `x ∈ X` has a grid point `y ∈ X_δ` with `y ∈ X` and `‖x - y‖ ≤ δ`, and
`dictDualNorm d * Lq * δ ≤ eps`, then `X_δ.image q` is an `eps`-net of `q '' X` in
`dictPseudometric d`. -/
theorem isENet_image_of_lipschitz {E : Type*} [SeminormedAddCommGroup E] {p N : ℕ}
    (d : Fin N → EuclideanSpace ℝ (Fin p)) {q : E → EuclideanSpace ℝ (Fin p)}
    {X : Set E} {Lq : ℝ≥0} (hq : LipschitzOnWith Lq q X) {X_δ : Finset E} {δ eps : ℝ}
    (hgrid : ∀ x ∈ X, ∃ y ∈ X_δ, y ∈ X ∧ ‖x - y‖ ≤ δ)
    (heps : dictDualNorm d * (Lq : ℝ) * δ ≤ eps) : IsENet d eps (q '' X) (X_δ.image q) := by
  rw [isENet_image_iff]; intro x hx
  obtain ⟨y, hy_mem, hyX, hdist⟩ := hgrid x hx
  refine ⟨q y, Finset.mem_image_of_mem q hy_mem, ?_⟩
  calc dictPseudometric d (q x) (q y)
    _ ≤ dictDualNorm d * ‖q x - q y‖ := dictPseudometric_le_mul_norm d (q x) (q y)
    _ ≤ dictDualNorm d * ((Lq : ℝ) * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (hq.norm_sub_le hx hyX) (dictDualNorm_nonneg d)
    _ = dictDualNorm d * (Lq : ℝ) * ‖x - y‖ := (mul_assoc _ _ _).symm
    _ ≤ dictDualNorm d * (Lq : ℝ) * δ :=
          mul_le_mul_of_nonneg_left hdist (mul_nonneg (dictDualNorm_nonneg d) Lq.coe_nonneg)
    _ ≤ eps := heps

/-- Division-form step-size bound for grid construction: when `0 < dictDualNorm d`,
`0 < (Lq : ℝ)`, and `δ ≤ eps / (dictDualNorm d * Lq)`, the grid image `X_δ.image q` is an
`eps`-net of `q '' X` in `dictPseudometric d`. -/
theorem isENet_image_of_le_div {E : Type*} [SeminormedAddCommGroup E] {p N : ℕ}
    (d : Fin N → EuclideanSpace ℝ (Fin p)) {q : E → EuclideanSpace ℝ (Fin p)}
    {X : Set E} {Lq : ℝ≥0} (hq : LipschitzOnWith Lq q X)
    (hd : 0 < dictDualNorm d) (hLq : 0 < (Lq : ℝ)) {X_δ : Finset E} {δ eps : ℝ}
    (hgrid : ∀ x ∈ X, ∃ y ∈ X_δ, y ∈ X ∧ ‖x - y‖ ≤ δ)
    (hδ : δ ≤ eps / (dictDualNorm d * (Lq : ℝ))) : IsENet d eps (q '' X) (X_δ.image q) :=
  isENet_image_of_lipschitz d hq hgrid ((le_div_iff₀' (mul_pos hd hLq)).mp hδ)

/-- Grid construction for `IsENet` under a real-valued Lipschitz bound on `X` in a seminormed
space `E`. -/
theorem isENet_image_of_norm_sub_le {E : Type*} [SeminormedAddCommGroup E] {p N : ℕ}
    (d : Fin N → EuclideanSpace ℝ (Fin p)) {q : E → EuclideanSpace ℝ (Fin p)}
    {X : Set E} {Lq : ℝ} (hLq : 0 ≤ Lq)
    (hq : ∀ x ∈ X, ∀ x' ∈ X, ‖q x - q x'‖ ≤ Lq * ‖x - x'‖)
    {X_δ : Finset E} {δ eps : ℝ} (hgrid : ∀ x ∈ X, ∃ y ∈ X_δ, y ∈ X ∧ ‖x - y‖ ≤ δ)
    (heps : dictDualNorm d * Lq * δ ≤ eps) : IsENet d eps (q '' X) (X_δ.image q) :=
  isENet_image_of_lipschitz d (Lq := ⟨Lq, hLq⟩) (lipschitzOnWith_iff_norm_sub_le.mpr hq) hgrid heps

/-- Linear specialization of grid construction: for a continuous linear map `L` on a seminormed
space `E`, using its operator norm `‖L‖` as the Lipschitz constant gives an `eps`-net
`X_δ.image L` whenever `dictDualNorm d * ‖L‖ * δ ≤ eps`. -/
lemma isENet_image_of_continuousLinearMap {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (L : E →L[ℝ] EuclideanSpace ℝ (Fin p)) {X : Set E} {X_δ : Finset E} {δ eps : ℝ}
    (hgrid : ∀ x ∈ X, ∃ y ∈ X_δ, y ∈ X ∧ ‖x - y‖ ≤ δ)
    (heps : dictDualNorm d * ‖L‖ * δ ≤ eps) : IsENet d eps (L '' X) (X_δ.image L) :=
  isENet_image_of_lipschitz d L.lipschitzWith.lipschitzOnWith hgrid heps

/-- Adaptive partition-refinement construction: if `P` covers `X` and each cell `C ∈ P` has a
representative direction `t ∈ T` within `dictPseudometric d`-radius `eps` of every `q x`
(`x ∈ C`), then `T` is an `eps`-net of `q '' X`. -/
theorem isENet_of_partition_diam_le {E : Type*} {p N : ℕ}
    (d : Fin N → EuclideanSpace ℝ (Fin p)) {q : E → EuclideanSpace ℝ (Fin p)}
    {X : Set E} {P : Finset (Set E)} {T : Finset (EuclideanSpace ℝ (Fin p))} {eps : ℝ}
    (hcov : ∀ x ∈ X, ∃ C ∈ P, x ∈ C)
    (hdiam : ∀ C ∈ P, ∃ t ∈ T, ∀ x ∈ C, dictPseudometric d (q x) t ≤ eps) :
    IsENet d eps (q '' X) T := by
  rw [isENet_image_iff]; intro x hx
  obtain ⟨C, hCP, hxC⟩ := hcov x hx
  obtain ⟨t, ht, hdist⟩ := hdiam C hCP
  exact ⟨t, ht, hdist x hxC⟩

end GridConstruction

/-! ### Average-to-Worst Bridge on the Finite Probe Set -/

section AverageToWorstBridge

/-- Average alignment deficit `Δ̄_S(T) = |T|⁻¹ ∑_{s ∈ T} Δ_S(s)` on a finite probe set `T`. -/
def avgDeficit {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (S : Finset (Fin N)) (T : Finset (EuclideanSpace ℝ (Fin p))) : ℝ :=
  (T.card : ℝ)⁻¹ * ∑ s ∈ T, alignDeficit d S s
lemma avgDeficit_def {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (S : Finset (Fin N)) (T : Finset (EuclideanSpace ℝ (Fin p))) :
    avgDeficit d S T = (T.card : ℝ)⁻¹ * ∑ s ∈ T, alignDeficit d S s := by rfl

@[simp] lemma avgDeficit_nonneg {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (S : Finset (Fin N)) (T : Finset (EuclideanSpace ℝ (Fin p))) : 0 ≤ avgDeficit d S T :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun s _ ↦ alignDeficit_nonneg d S s)

@[simp] lemma avgDeficit_univ {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (T : Finset (EuclideanSpace ℝ (Fin p))) : avgDeficit d Finset.univ T = 0 := by
  simp [avgDeficit_def]

/-- Exact identity between the surrogate coverage gap and the average alignment deficit:
`F([N]; T) - F(S; T) = Δ̄_S(T)`. -/
theorem supportCoverage_univ_sub_eq_avgDeficit {p N : ℕ}
    (d : Fin N → EuclideanSpace ℝ (Fin p)) (T : Finset (EuclideanSpace ℝ (Fin p)))
    (S : Finset (Fin N)) :
    supportCoverage d T Finset.univ - supportCoverage d T S = avgDeficit d S T := by
  simp only [supportCoverage_def, avgDeficit_def, alignDeficit_def, Finset.sum_sub_distrib, mul_sub]

/-- Local occupancy `μ_η(T) = min_{s ∈ T} |{t ∈ T : d_D(s, t) ≤ η}|` of a finite probe set `T`
at resolution `η` (defaulting to `0` when `T = ∅`). -/
def localOccupancy {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (T : Finset (EuclideanSpace ℝ (Fin p))) (eta : ℝ) : ℕ := by
  classical exact if hT : T.Nonempty then
    (T.inf' hT fun s ↦ (T.filter fun t ↦ dictPseudometric d s t ≤ eta).card) else 0
lemma localOccupancy_def {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (T : Finset (EuclideanSpace ℝ (Fin p))) (eta : ℝ) : localOccupancy d T eta = by
      classical exact if hT : T.Nonempty then
        (T.inf' hT fun s ↦ (T.filter fun t ↦ dictPseudometric d s t ≤ eta).card) else 0 := by rfl

@[simp] lemma localOccupancy_empty {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (eta : ℝ) : localOccupancy d ∅ eta = 0 := by classical simp [localOccupancy_def]

lemma localOccupancy_le_card {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (T : Finset (EuclideanSpace ℝ (Fin p))) (eta : ℝ) : localOccupancy d T eta ≤ T.card := by
  classical
  rw [localOccupancy_def]; split_ifs with hT
  · obtain ⟨s, hs⟩ := hT
    exact (Finset.inf'_le (fun s' ↦ (T.filter fun t ↦ dictPseudometric d s' t ≤ eta).card)
      hs).trans (Finset.card_filter_le T _)
  · exact Nat.zero_le _

/-- For nonempty `T` and `0 ≤ eta`, every probe point belongs to its own `eta`-ball, so
`1 ≤ localOccupancy d T eta`. -/
lemma one_le_localOccupancy {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    {T : Finset (EuclideanSpace ℝ (Fin p))} (hT : T.Nonempty) {eta : ℝ} (heta : 0 ≤ eta) :
    1 ≤ localOccupancy d T eta := by
  classical
  rw [localOccupancy_def]; split_ifs
  refine Finset.le_inf' hT _ fun s hs ↦ Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, ?_⟩⟩
  simpa using heta

lemma localOccupancy_pos {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    {T : Finset (EuclideanSpace ℝ (Fin p))} (hT : T.Nonempty) {eta : ℝ} (heta : 0 ≤ eta) :
    0 < localOccupancy d T eta := one_le_localOccupancy d hT heta

/-- Average-to-worst bridge on a nonempty finite probe set `T` (fixed-resolution form):
for any `S` and `0 ≤ eta`, `max_{s ∈ T} Δ_S(s) ≤ (|T| / μ_η(T)) * Δ̄_S(T) + 2 * η`. -/
theorem max_alignDeficit_le_avgDeficit_add {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (S : Finset (Fin N)) {T : Finset (EuclideanSpace ℝ (Fin p))} (hT : T.Nonempty)
    {eta : ℝ} (heta : 0 ≤ eta) :
    T.sup' hT (alignDeficit d S) ≤
      (T.card : ℝ) / localOccupancy d T eta * avgDeficit d S T + 2 * eta := by
  classical
  obtain ⟨sStar, hsStar_mem, hsStar_max⟩ := Finset.exists_mem_eq_sup' hT (alignDeficit d S)
  rw [hsStar_max]
  rcases le_or_gt (alignDeficit d S sStar) (2 * eta) with hsmall | hlarge
  · have hnonneg : 0 ≤ (T.card : ℝ) / localOccupancy d T eta * avgDeficit d S T :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (avgDeficit_nonneg d S T)
    linarith
  · let Neta : Finset (EuclideanSpace ℝ (Fin p)) :=
      T.filter fun t ↦ dictPseudometric d sStar t ≤ eta
    have hocc_le : localOccupancy d T eta ≤ Neta.card := by
      rw [localOccupancy_def]; split_ifs
      exact Finset.inf'_le (fun s ↦ (T.filter fun t ↦ dictPseudometric d s t ≤ eta).card) hsStar_mem
    have hpt : ∀ t ∈ Neta, alignDeficit d S sStar - 2 * eta ≤ alignDeficit d S t := fun t ht ↦ by
      rw [Finset.mem_filter] at ht
      linarith [(abs_sub_le_iff.mp (abs_alignDeficit_sub_le d S sStar t)).1]
    have hsum_Neta :
        (Neta.card : ℝ) * (alignDeficit d S sStar - 2 * eta) ≤ ∑ t ∈ Neta, alignDeficit d S t := by
      simpa [Finset.sum_const, nsmul_eq_mul, mul_sub] using Finset.sum_le_sum hpt
    have hsum_T : ∑ t ∈ Neta, alignDeficit d S t ≤ ∑ t ∈ T, alignDeficit d S t :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ T)
        fun t _ _ ↦ alignDeficit_nonneg d S t
    have hocc_mul : (localOccupancy d T eta : ℝ) * (alignDeficit d S sStar - 2 * eta) ≤
        (Neta.card : ℝ) * (alignDeficit d S sStar - 2 * eta) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hocc_le) (sub_nonneg.mpr hlarge.le)
    have hsum_eq : ∑ t ∈ T, alignDeficit d S t = (T.card : ℝ) * avgDeficit d S T := by
      rw [avgDeficit_def, mul_inv_cancel_left₀ (Nat.cast_pos.mpr hT.card_pos).ne']
    have hocc_pos : (0 : ℝ) < localOccupancy d T eta :=
      Nat.cast_pos.mpr (localOccupancy_pos d hT heta)
    have hdiv : alignDeficit d S sStar - 2 * eta ≤
        (T.card : ℝ) / localOccupancy d T eta * avgDeficit d S T := by
      rw [div_mul_eq_mul_div, le_div_iff₀' hocc_pos]; linarith
    linarith

/-- Average-to-worst bridge on a nonempty finite probe set `T` (infimum form):
`max_{s ∈ T} Δ_S(s) ≤ inf_{η ≥ 0} { (|T| / μ_η(T)) * Δ̄_S(T) + 2 * η }`. -/
theorem max_alignDeficit_le_sInf {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (S : Finset (Fin N)) {T : Finset (EuclideanSpace ℝ (Fin p))} (hT : T.Nonempty) :
    T.sup' hT (alignDeficit d S) ≤
      sInf (Set.range fun eta : NNReal ↦
        (T.card : ℝ) / localOccupancy d T eta * avgDeficit d S T + 2 * eta) :=
  le_csInf (Set.range_nonempty _) fun _ ⟨eta, hy⟩ ↦
    hy ▸ max_alignDeficit_le_avgDeficit_add d S hT eta.coe_nonneg

/-- Robust value-gap bound through the surrogate coverage gap (fixed-resolution form):
for an `eps`-net `T` of `prob.q '' prob.X` and any `0 ≤ eta`,
`optValGap prob S ≤ prob.r * ((|T| / μ_η(T)) * (F([N]; T) - F(S; T)) + 2 * η + 2 * eps)`. -/
theorem optValGap_le_surrogateGap_add {n p N : ℕ} (prob : AffineRobustProblem n p N)
    (S : Finset (Fin N)) (T : Finset (EuclideanSpace ℝ (Fin p))) (eps : ℝ)
    (hnet : IsENet prob.d eps (prob.q '' prob.X) T) {eta : ℝ} (heta : 0 ≤ eta) :
    optValGap prob S ≤
      prob.r * ((T.card : ℝ) / localOccupancy prob.d T eta *
        (supportCoverage prob.d T Finset.univ - supportCoverage prob.d T S) +
        2 * eta + 2 * eps) := by
  have hT : T.Nonempty := hnet.nonempty_of_nonempty (prob.nonempty_X.image prob.q)
  have hbridge := max_alignDeficit_le_avgDeficit_add prob.d S hT heta
  rw [← supportCoverage_univ_sub_eq_avgDeficit] at hbridge
  exact (enet_bridge_optGap prob S T eps hnet).trans
    (mul_le_mul_of_nonneg_left (by linarith) prob.r_nonneg)

/-- Robust value-gap bound through the surrogate coverage gap (infimum form): for an `eps`-net
`T` of `prob.q '' prob.X`,
`optValGap prob S ≤ prob.r * (inf_{η ≥ 0} { (|T| / μ_η(T)) * (F([N]; T) - F(S; T)) + 2η } + 2ε)`.
-/
theorem optValGap_le_surrogateGap_sInf {n p N : ℕ} (prob : AffineRobustProblem n p N)
    (S : Finset (Fin N)) (T : Finset (EuclideanSpace ℝ (Fin p))) (eps : ℝ)
    (hnet : IsENet prob.d eps (prob.q '' prob.X) T) :
    optValGap prob S ≤
      prob.r * (sInf (Set.range fun eta : NNReal ↦
        (T.card : ℝ) / localOccupancy prob.d T eta *
          (supportCoverage prob.d T Finset.univ - supportCoverage prob.d T S) +
          2 * eta) + 2 * eps) := by
  have hT : T.Nonempty := hnet.nonempty_of_nonempty (prob.nonempty_X.image prob.q)
  have hbridge := max_alignDeficit_le_sInf prob.d S hT
  simp_rw [← supportCoverage_univ_sub_eq_avgDeficit] at hbridge
  exact (enet_bridge_optGap prob S T eps hnet).trans
    (mul_le_mul_of_nonneg_left (by linarith) prob.r_nonneg)

end AverageToWorstBridge

/-! ### Empirical Discretization Error -/

section EmpiricalDiscretization

/-- Empirical discretization error `ε̂(T) = max_{s ∈ Tprobe} min_{t ∈ T} d_D(s, t)` on a
nonempty probe pool `Tprobe` and a nonempty net `T`. -/
def empiricalDiscretizationErr {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (Tprobe T : Finset (EuclideanSpace ℝ (Fin p)))
    (hprobe : Tprobe.Nonempty) (hT : T.Nonempty) : ℝ :=
  Tprobe.sup' hprobe fun s ↦ T.inf' hT fun t ↦ dictPseudometric d s t
lemma empiricalDiscretizationErr_def {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (Tprobe T : Finset (EuclideanSpace ℝ (Fin p))) (hprobe : Tprobe.Nonempty) (hT : T.Nonempty) :
    empiricalDiscretizationErr d Tprobe T hprobe hT =
      Tprobe.sup' hprobe fun s ↦ T.inf' hT fun t ↦ dictPseudometric d s t := by rfl

lemma empiricalDiscretizationErr_le_iff {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (Tprobe T : Finset (EuclideanSpace ℝ (Fin p)))
    (hprobe : Tprobe.Nonempty) (hT : T.Nonempty) (eps : ℝ) :
    empiricalDiscretizationErr d Tprobe T hprobe hT ≤ eps ↔
      ∀ s ∈ Tprobe, ∃ t ∈ T, dictPseudometric d s t ≤ eps := by
  rw [empiricalDiscretizationErr_def, Finset.sup'_le_iff]
  refine ⟨fun h s hs ↦ ?_, fun h s hs ↦ ?_⟩
  · obtain ⟨t, ht, hmin⟩ := Finset.exists_mem_eq_inf' hT fun t ↦ dictPseudometric d s t
    exact ⟨t, ht, hmin ▸ h s hs⟩
  · obtain ⟨t, ht, hdist⟩ := h s hs
    exact (Finset.inf'_le (fun t' ↦ dictPseudometric d s t') ht).trans hdist

/-- Non-negativity of the empirical discretization error `ε̂(T) ≥ 0`. -/
lemma empiricalDiscretizationErr_nonneg {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (Tprobe T : Finset (EuclideanSpace ℝ (Fin p))) (hprobe : Tprobe.Nonempty) (hT : T.Nonempty) :
    0 ≤ empiricalDiscretizationErr d Tprobe T hprobe hT := by
  obtain ⟨s, hs⟩ := hprobe
  exact (Finset.le_inf' hT _ fun t _ ↦ dictPseudometric_nonneg d s t).trans
    (Finset.le_sup' (fun s' ↦ T.inf' hT fun t ↦ dictPseudometric d s' t) hs)

/-- Antitonicity of the empirical discretization error under net refinement: if `T₁ ⊆ T₂` with `T₁`
nonempty, then `ε̂(T₂) ≤ ε̂(T₁)`. -/
theorem empiricalDiscretizationErr_mono_net {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (Tprobe : Finset (EuclideanSpace ℝ (Fin p))) (hprobe : Tprobe.Nonempty)
    {T₁ T₂ : Finset (EuclideanSpace ℝ (Fin p))} (hT₁ : T₁.Nonempty) (hsub : T₁ ⊆ T₂) :
    empiricalDiscretizationErr d Tprobe T₂ hprobe (hT₁.mono hsub) ≤
      empiricalDiscretizationErr d Tprobe T₁ hprobe hT₁ := by
  rw [empiricalDiscretizationErr_le_iff]; intro s hs
  obtain ⟨t, ht, hdist⟩ :=
    (empiricalDiscretizationErr_le_iff d Tprobe T₁ hprobe hT₁ _).mp le_rfl s hs
  exact ⟨t, hsub ht, hdist⟩

/-- `T` is an `empiricalDiscretizationErr d Tprobe T hprobe hT`-net of `(Tprobe : Set _)`. -/
lemma isENet_of_empiricalDiscretizationErr {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (Tprobe T : Finset (EuclideanSpace ℝ (Fin p))) (hprobe : Tprobe.Nonempty) (hT : T.Nonempty) :
    IsENet d (empiricalDiscretizationErr d Tprobe T hprobe hT)
      (Tprobe : Set (EuclideanSpace ℝ (Fin p))) T :=
  (empiricalDiscretizationErr_le_iff d Tprobe T hprobe hT _).mp le_rfl

end EmpiricalDiscretization

/-! ### Concrete Nontrivial `EuclideanSpace ℝ (Fin 2)` Witness -/

section Witness

private def certDict : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![3, 0], WithLp.toLp 2 ![-3, 0]]

private lemma inner_certDict (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪certDict i, x⟫_ℝ = if i = 0 then 3 * x 0 else -3 * x 0 := by
  fin_cases i <;>
    simp [certDict, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma dictPseudometric_certDict (s s' : EuclideanSpace ℝ (Fin 2)) :
    dictPseudometric certDict s s' = 3 * |s 0 - s' 0| := by
  refine le_antisymm ((dictPseudometric_le_iff _ _ _ _).mpr ⟨by positivity, fun i ↦ ?_⟩) ?_
  · fin_cases i <;> (rw [inner_certDict]; simp [abs_mul])
  · have h0 := abs_inner_sub_le_dictPseudometric certDict s s' 0
    rw [inner_certDict] at h0; simpa [abs_mul] using h0

private lemma mem_unitClosedBall_iff_sq' (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔ x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
  rw [mem_closedBall_zero_iff]
  have hsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  exact ⟨fun hx ↦ hsq ▸ pow_le_one₀ (norm_nonneg x) hx,
    fun hx ↦ (sq_le_sq₀ (norm_nonneg x) zero_le_one).mp (by simpa [hsq] using hx)⟩

private def certProb : AffineRobustProblem 2 2 2 where
  X := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  nonempty_X := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  isCompact_X := isCompact_closedBall 0 1
  b := fun x ↦ ⟪WithLp.toLp 2 ![3, 4], x⟫_ℝ
  continuousOn_b := (continuous_const.inner continuous_id).continuousOn
  q := fun x ↦ x
  continuousOn_q := continuousOn_id
  d := certDict
  r := 1
  r_pos := zero_lt_one

private lemma alignDeficit_certDict_singleton_zero (x : EuclideanSpace ℝ (Fin 2)) :
    alignDeficit certDict {0} x = max (max 0 (3 * x 0)) (-3 * x 0) - max 0 (3 * x 0) := by
  have h0 : dirSupport certDict {0} x = max 0 (3 * x 0) := le_antisymm
    ((dirSupport_le_iff _ _ _ _).mpr ⟨le_max_left _ _, fun j hj ↦ by
      rw [Finset.mem_singleton.mp hj, inner_certDict]; exact le_max_right _ _⟩)
    (max_le (dirSupport_nonneg _ _ _) (by
      simpa [inner_certDict] using inner_le_dirSupport certDict x (Finset.mem_singleton_self 0)))
  have hu : dirSupport certDict Finset.univ x = max (max 0 (3 * x 0)) (-3 * x 0) := le_antisymm
    ((dirSupport_le_iff _ _ _ _).mpr ⟨le_trans (le_max_left _ _) (le_max_left _ _), fun i _ ↦ by
      fin_cases i <;>
        simp [inner_certDict, le_trans (le_max_right 0 (3 * x 0)) (le_max_left _ _)]⟩)
    (max_le (max_le (dirSupport_nonneg _ _ _)
      (by simpa [inner_certDict] using inner_le_dirSupport certDict x (Finset.mem_univ 0)))
      (by simpa [inner_certDict] using inner_le_dirSupport certDict x (Finset.mem_univ 1)))
  rw [alignDeficit_def, hu, h0]

/-- Nontrivial `EuclideanSpace ℝ (Fin 2)` witness verifying `IsENet` coverage of the closed unit
disk (`eps = 3 / 2`) alongside a negative check (`¬ IsENet ... 1`), the `enet_bridge_optGap` and
`optValGap_le_surrogateGap_add` certificates (`optValGap ≤ 9 / 2`), tight equality at `eta = 0` in
`max_alignDeficit_le_avgDeficit_add` (`3 / 2 = 3 / 2`) with `supportCoverage` gap `3 / 4`, and
strict decrease of `empiricalDiscretizationErr` under net refinement (`3 / 2 < 3`). -/
theorem exists_fin_two_certificate_witness :
    ∃ (prob : AffineRobustProblem 2 2 2) (T1 T2 Tprobe : Finset (EuclideanSpace ℝ (Fin 2)))
      (hprobe : Tprobe.Nonempty) (hT1 : T1.Nonempty) (hT2 : T2.Nonempty),
      IsENet prob.d (3 / 2) (prob.q '' prob.X) T2 ∧
        ¬ IsENet prob.d 1 (prob.q '' prob.X) T2 ∧
        optValGap prob {0} ≤ 9 / 2 ∧ T2.sup' hT2 (alignDeficit prob.d {0}) = 3 / 2 ∧
        supportCoverage prob.d T2 Finset.univ - supportCoverage prob.d T2 {0} = 3 / 4 ∧
        (T2.card : ℝ) / localOccupancy prob.d T2 0 *
          (supportCoverage prob.d T2 Finset.univ - supportCoverage prob.d T2 {0}) + 2 * 0 =
          3 / 2 ∧
        empiricalDiscretizationErr prob.d Tprobe T2 hprobe hT2 <
          empiricalDiscretizationErr prob.d Tprobe T1 hprobe hT1 := by
  let tNeg : EuclideanSpace ℝ (Fin 2) := !₂[-1 / 2, 0]
  let tPos : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 0]
  let tZero : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  let T1 : Finset (EuclideanSpace ℝ (Fin 2)) := {tZero}
  let T2 : Finset (EuclideanSpace ℝ (Fin 2)) := {tNeg, tPos}
  let Tprobe : Finset (EuclideanSpace ℝ (Fin 2)) := {!₂[-1, 0], !₂[1, 0]}
  have hT1 : T1.Nonempty := ⟨tZero, Finset.mem_singleton_self tZero⟩
  have hT2 : T2.Nonempty := ⟨tNeg, Finset.mem_insert_self tNeg _⟩
  have hprobe : Tprobe.Nonempty := ⟨!₂[-1, 0], Finset.mem_insert_self _ _⟩
  have htNe : tNeg ≠ tPos := fun h ↦ by
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [tNeg, tPos] at h0
  have hnet : IsENet certProb.d (3 / 2) (certProb.q '' certProb.X) T2 := by
    rw [isENet_image_iff]
    intro x hx
    have hx_sq : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := (mem_unitClosedBall_iff_sq' x).mp hx
    obtain ⟨hx_lo, hx_hi⟩ :=
      abs_le.mp ((sq_le_one_iff_abs_le_one (x 0)).mp (by nlinarith [sq_nonneg (x 1)]))
    rcases le_total (x 0) 0 with hx0 | hx0
    · refine ⟨tNeg, Finset.mem_insert_self tNeg _, ?_⟩
      change dictPseudometric certDict x tNeg ≤ 3 / 2; rw [dictPseudometric_certDict]
      have habs : |x 0 - tNeg 0| ≤ 1 / 2 :=
        abs_le.mpr ⟨by norm_num [tNeg]; linarith, by norm_num [tNeg]; linarith⟩
      linarith
    · refine ⟨tPos, Finset.mem_insert_of_mem (Finset.mem_singleton_self tPos), ?_⟩
      change dictPseudometric certDict x tPos ≤ 3 / 2; rw [dictPseudometric_certDict]
      have habs : |x 0 - tPos 0| ≤ 1 / 2 :=
        abs_le.mpr ⟨by norm_num [tPos]; linarith, by norm_num [tPos]; linarith⟩
      linarith
  have hnot_net : ¬ IsENet certProb.d 1 (certProb.q '' certProb.X) T2 := by
    rw [isENet_image_iff]
    intro h
    obtain ⟨s, hs, hdist⟩ := h !₂[1, 0] ((mem_unitClosedBall_iff_sq' !₂[1, 0]).mpr (by norm_num))
    change dictPseudometric certDict !₂[1, 0] s ≤ 1 at hdist
    rw [dictPseudometric_certDict] at hdist
    rcases Finset.mem_insert.mp hs with rfl | hs'
    · norm_num [tNeg] at hdist
    · rw [Finset.mem_singleton.mp hs'] at hdist; norm_num [tPos] at hdist
  have hdef_neg : alignDeficit certDict {0} tNeg = 3 / 2 := by
    rw [alignDeficit_certDict_singleton_zero]; norm_num [tNeg]
  have hdef_pos : alignDeficit certDict {0} tPos = 0 := by
    rw [alignDeficit_certDict_singleton_zero]; norm_num [tPos]
  have hsup_T2 : T2.sup' hT2 (alignDeficit certDict {0}) = 3 / 2 := by
    refine le_antisymm (Finset.sup'_le _ _ fun s hs ↦ ?_) ?_
    · rcases Finset.mem_insert.mp hs with rfl | hs'
      · rw [hdef_neg]
      · rw [Finset.mem_singleton.mp hs', hdef_pos]; norm_num
    · rw [← hdef_neg]
      exact Finset.le_sup' (alignDeficit certDict {0}) (Finset.mem_insert_self tNeg _)
  have hgap : optValGap certProb {0} ≤ 9 / 2 := by
    have hbridge := enet_bridge_optGap certProb {0} T2 (3 / 2) hnet
    change optValGap certProb {0} ≤
      1 * (T2.sup' hT2 (alignDeficit certDict {0}) + 2 * (3 / 2)) at hbridge
    rw [hsup_T2] at hbridge; linarith
  have havg_T2 : avgDeficit certDict {0} T2 = 3 / 4 := by
    rw [avgDeficit_def, Finset.card_pair htNe, Finset.sum_pair htNe, hdef_neg, hdef_pos]; norm_num
  have hcov_T2 : supportCoverage certDict T2 Finset.univ - supportCoverage certDict T2 {0} =
      3 / 4 := by
    rw [supportCoverage_univ_sub_eq_avgDeficit, havg_T2]
  have hocc_T2 : localOccupancy certDict T2 0 = 1 := by
    refine le_antisymm ?_ (one_le_localOccupancy certDict hT2 le_rfl)
    classical
    rw [localOccupancy_def]; split_ifs
    refine (Finset.inf'_le _ (Finset.mem_insert_self tNeg _)).trans ?_
    have hflt : (T2.filter fun t ↦ dictPseudometric certDict tNeg t ≤ 0) = {tNeg} := by
      ext t
      simp only [T2, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        dictPseudometric_certDict]
      constructor
      · rintro ⟨rfl | rfl, ht⟩
        · rfl
        · exfalso; norm_num [tNeg, tPos] at ht
      · rintro rfl; exact ⟨Or.inl rfl, by norm_num⟩
    rw [hflt, Finset.card_singleton]
  have herr_T2 : empiricalDiscretizationErr certDict Tprobe T2 hprobe hT2 ≤ 3 / 2 := by
    rw [empiricalDiscretizationErr_le_iff]; intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs'
    · exact ⟨tNeg, Finset.mem_insert_self tNeg _,
        by rw [dictPseudometric_certDict]; norm_num [tNeg]⟩
    · rw [Finset.mem_singleton.mp hs']
      exact ⟨tPos, Finset.mem_insert_of_mem (Finset.mem_singleton_self tPos),
        by rw [dictPseudometric_certDict]; norm_num [tPos]⟩
  have herr_T1 : 3 ≤ empiricalDiscretizationErr certDict Tprobe T1 hprobe hT1 := by
    refine le_trans ?_ (Finset.le_sup' (fun s ↦ T1.inf' hT1 fun t ↦ dictPseudometric certDict s t)
      (Finset.mem_insert_self (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2)) _))
    refine Finset.le_inf' hT1 _ fun t ht ↦ ?_
    rw [Finset.mem_singleton.mp ht, dictPseudometric_certDict]; norm_num [tZero]
  refine ⟨certProb, T1, T2, Tprobe, hprobe, hT1, hT2, hnet, hnot_net, hgap, hsup_T2, hcov_T2,
    ?_, ?_⟩
  · change (T2.card : ℝ) / localOccupancy certDict T2 0 *
      (supportCoverage certDict T2 Finset.univ - supportCoverage certDict T2 {0}) + 2 * 0 = 3 / 2
    rw [Finset.card_pair htNe, hocc_T2, hcov_T2]; norm_num
  · change empiricalDiscretizationErr certDict Tprobe T2 hprobe hT2 <
      empiricalDiscretizationErr certDict Tprobe T1 hprobe hT1
    linarith

end Witness

end Papers.arxiv_2606_14648
