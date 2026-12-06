module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Thibeault, Benjamin Claveau,
   Antoine Allard, Patrick Desrosiers, "Operator-theoretic approach to the partial integration
   of randomly coupled phase oscillators", arXiv:2607.02617, https://arxiv.org/abs/2607.02617.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02617.CrossRatioIntegration
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Bidirectional Table II Partial Integration Reduction and Dimension Accounting

Forward and converse equivalence between the full complex Kuramoto-Sakaguchi ODEs on
`ModularKuramotoGraph` and the Table II reduced system (`tab:partially_integrated`), dimension
accounting `N = n + q`, functional independence (gradient linear independence, independent
realization, and reconstruction injectivity of the `q = (m - 1) + ∑_γ (n_γ - 3)` constants of
motion), and a joint intended-domain non-vacuity witness (`m = 2, c = 1, p = 1`) under standard
Lean axioms (`arXiv:2607.02617v1`, Sec. III.C, Table II).
-/

public section
namespace Papers.arxiv_2607_02617
open Complex Matrix
open scoped ComplexConjugate

/-! ### 1. Partition sums, coupling closure, continuity, and Gronwall uniqueness -/

private lemma VertexMotifPartition.sum_univ_split {V : Type*} [Fintype V] {m c : ℕ}
    (P : VertexMotifPartition V m c) (f : V → ℂ) : (∑ k : V, f k) =
      (∑ k ∈ P.monomialUnion, f k) + (∑ δ : Fin c, ∑ k ∈ P.crossRatioPart δ, f k) +
      ∑ k ∈ P.nonIntegrablePart, f k := by
  classical
  have hMP : Disjoint (P.monomialUnion ∪ P.crossRatioUnion) P.nonIntegrablePart :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_left.mpr fun _ hM ↦ Finset.disjoint_left.mp
      (P.disjoint_monomial_nonIntegrable _) ((P.mem_monomialUnion _).mp hM).choose_spec,
      Finset.disjoint_left.mpr fun _ hC ↦ Finset.disjoint_left.mp
        (P.disjoint_crossRatio_nonIntegrable _) ((P.mem_crossRatioUnion _).mp hC).choose_spec⟩
  have hMC : Disjoint P.monomialUnion P.crossRatioUnion := Finset.disjoint_left.mpr fun _ hM hC ↦
    Finset.disjoint_left.mp (P.disjoint_monomial_crossRatio _ _)
      ((P.mem_monomialUnion _).mp hM).choose_spec ((P.mem_crossRatioUnion _).mp hC).choose_spec
  rw [show (Finset.univ : Finset V) = (P.monomialUnion ∪ P.crossRatioUnion) ∪ P.nonIntegrablePart
      by ext v; simp [P.mem_parts v], Finset.sum_union hMP, Finset.sum_union hMC,
    show P.crossRatioUnion = Finset.univ.biUnion P.crossRatioPart by ext v; simp,
    Finset.sum_biUnion fun _ _ _ _ h ↦ P.disjoint_crossRatio h]

private lemma sum_weighted_decomp {V : Type*} [Fintype V] [DecidableEq V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) {elimIdx : Fin (m - 1) → V}
    (helim : ∀ η, elimIdx η ∈ M.part.monomialPart ⟨η.1, by omega⟩) (cc w ξ : V → ℂ)
    (elimTerm : Fin (m - 1) → ℂ) (Z ζ : Fin c → ℂ) (zP z : V → ℂ)
    (hz_kept : ∀ k ∈ M.part.monomialUnion \ elimSet elimIdx, z k = ξ k)
    (hz_elim : ∀ ε, z (elimIdx ε) = elimTerm ε)
    (hz_C : ∀ δ, ∀ k ∈ M.part.crossRatioPart δ, z k = wsMap (Z δ) (ζ δ) (w k))
    (hz_P : ∀ k ∈ M.part.nonIntegrablePart, z k = zP k) :
    (∑ k : V, cc k * z k) = (∑ k ∈ M.part.monomialUnion \ elimSet elimIdx, cc k * ξ k) +
      (∑ ε : Fin (m - 1), cc (elimIdx ε) * elimTerm ε) +
      (∑ δ : Fin c, ∑ k ∈ M.part.crossRatioPart δ, cc k * wsMap (Z δ) (ζ δ) (w k)) +
      (∑ k ∈ M.part.nonIntegrablePart, cc k * zP k) := by
  rw [M.part.sum_univ_split, ← Finset.sum_sdiff (elimSet_properties M helim).2.1,
    show (∑ k ∈ elimSet elimIdx, cc k * z k) = ∑ ε, cc (elimIdx ε) * z (elimIdx ε) by
      rw [elimSet_def, Finset.sum_image fun _ _ _ _ h ↦ M.elimIdx_injective helim h]]
  have h1 : (∑ k ∈ M.part.monomialUnion \ elimSet elimIdx, cc k * z k) =
      ∑ k ∈ M.part.monomialUnion \ elimSet elimIdx, cc k * ξ k :=
    Finset.sum_congr rfl fun k hk ↦ by rw [hz_kept k hk]
  have h2 : (∑ ε : Fin (m - 1), cc (elimIdx ε) * z (elimIdx ε)) =
      ∑ ε : Fin (m - 1), cc (elimIdx ε) * elimTerm ε :=
    Finset.sum_congr rfl fun ε _ ↦ by rw [hz_elim ε]
  have h3 : (∑ δ : Fin c, ∑ k ∈ M.part.crossRatioPart δ, cc k * z k) =
      ∑ δ : Fin c, ∑ k ∈ M.part.crossRatioPart δ, cc k * wsMap (Z δ) (ζ δ) (w k) :=
    Finset.sum_congr rfl fun δ _ ↦ Finset.sum_congr rfl fun k hk ↦ by rw [hz_C δ k hk]
  have h4 : (∑ k ∈ M.part.nonIntegrablePart, cc k * z k) =
      ∑ k ∈ M.part.nonIntegrablePart, cc k * zP k :=
    Finset.sum_congr rfl fun k hk ↦ by rw [hz_P k hk]
  rw [h1, h2, h3, h4]

private lemma continuousOn_sum_four_parts {V : Type*} [Fintype V] [DecidableEq V] {m c : ℕ}
    (P : VertexMotifPartition V m c) (elimIdx : Fin (m - 1) → V) (elimSet : Finset V) (w : V → ℂ)
    (hw : ∀ γ, ∀ k ∈ P.crossRatioPart γ, ‖w k‖ = 1) {Z ζ : ℝ → Fin c → ℂ} {ξ : ℝ → V → ℂ}
    {elimTerm : ℝ → Fin (m - 1) → ℂ} {zP : ℝ → V → ℂ} {s : Set ℝ}
    (htrap : ∀ t ∈ s, ∀ γ, ‖Z t γ‖ < 1 ∧ ‖ζ t γ‖ = 1) (hZ : ∀ γ, ContinuousOn (Z · γ) s)
    (hζ : ∀ γ, ContinuousOn (ζ · γ) s) (hξ : ContinuousOn ξ s) (hE : ContinuousOn elimTerm s)
    (hzP : ∀ k ∈ P.nonIntegrablePart, ContinuousOn (zP · k) s) (cc : V → ℂ) : ContinuousOn
    (fun r ↦ (∑ k ∈ P.monomialUnion \ elimSet, cc k * ξ r k) + (∑ ε : Fin (m - 1),
      cc (elimIdx ε) * elimTerm r ε) + (∑ δ : Fin c, ∑ k ∈ P.crossRatioPart δ,
      cc k * wsMap (Z r δ) (ζ r δ) (w k)) + ∑ k ∈ P.nonIntegrablePart, cc k * zP r k) s := by
  refine (((continuousOn_finsetSum _ fun k _ ↦ continuousOn_const.mul ((continuous_apply k
    ).comp_continuousOn hξ)).add (continuousOn_finsetSum _ fun ε _ ↦ continuousOn_const.mul
    ((continuous_apply ε).comp_continuousOn hE))).add ?_).add (continuousOn_finsetSum _ fun k hk
    ↦ continuousOn_const.mul (hzP k hk))
  simp_rw [wsMap_apply]; exact continuousOn_finsetSum _ fun δ _ ↦ continuousOn_finsetSum _
    fun k hk ↦ continuousOn_const.mul (((((hζ δ).mul continuousOn_const).add (hZ δ)).div
      (continuousOn_const.add (((hζ δ).mul (Complex.continuous_conj.comp_continuousOn (hZ δ))).mul
      continuousOn_const))) fun r hr ↦ wsMap_den_ne_zero (htrap r hr δ).1 (htrap r hr δ).2
      (hw δ k hk).le)

private lemma kuramotoComplexVec_lip_on_closedBall {V : Type*} [Fintype V] (A : Matrix V V ℂ)
    {R : ℝ} (hR : 0 ≤ R) {x y : V → ℂ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (j : V) :
    ‖kuramotoComplexVec A x j - kuramotoComplexVec A y j‖ ≤
      (∑ i : V, ∑ k : V, ‖A i k‖) * (1 + 3 * R ^ 2) * ‖x - y‖ := by
  let MA : ℝ := ∑ i : V, ∑ k : V, ‖A i k‖
  have hMA : 0 ≤ MA := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hsum {u : V → ℂ} {B : ℝ} (hB : 0 ≤ B) (hu : ∀ k, ‖u k‖ ≤ B) :
      ‖∑ k, A j k * u k‖ ≤ MA * B := (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦
    (norm_mul ..).trans_le (mul_le_mul_of_nonneg_left (hu k) (norm_nonneg _))).trans_eq
    (Finset.sum_mul ..).symm |>.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)) hB))
  have hp : ‖kuramotoOrderField A x j - kuramotoOrderField A y j‖ ≤ MA * ‖x - y‖ := by
    simpa [kuramotoOrderField_apply, ← Finset.sum_sub_distrib, ← mul_sub] using
      hsum (norm_nonneg (x - y)) (norm_le_pi_norm (x - y))
  have hpy := kuramotoOrderField_apply A y j ▸ hsum hR fun k ↦ (norm_le_pi_norm y k).trans hy
  have hxj : ‖x j‖ ≤ R := (norm_le_pi_norm x j).trans hx
  have hyj : ‖y j‖ ≤ R := (norm_le_pi_norm y j).trans hy
  have h1 : ‖conj (kuramotoOrderField A x j - kuramotoOrderField A y j) * x j ^ 2‖ ≤
      MA * R ^ 2 * ‖x - y‖ := by
    rw [norm_mul, Complex.norm_conj, norm_pow]; exact (mul_le_mul hp (pow_le_pow_left₀
      (norm_nonneg _) hxj 2) (sq_nonneg _) (mul_nonneg hMA (norm_nonneg _))).trans_eq (by ring)
  have hxy : ‖x j + y j‖ ≤ 2 * R := (norm_add_le (x j) (y j)).trans (by linarith [hxj, hyj])
  have h2 : ‖conj (kuramotoOrderField A y j) * ((x j + y j) * (x j - y j))‖ ≤
      2 * MA * R ^ 2 * ‖x - y‖ := by
    rw [norm_mul, Complex.norm_conj, norm_mul]; exact (mul_le_mul hpy (mul_le_mul hxy
      (norm_le_pi_norm (x - y) j) (norm_nonneg _) (by positivity)) (by positivity)
      (mul_nonneg hMA hR)).trans_eq (by ring)
  rw [show kuramotoComplexVec A x j - kuramotoComplexVec A y j = (kuramotoOrderField A x j -
      kuramotoOrderField A y j) - (conj (kuramotoOrderField A x j - kuramotoOrderField A y j) *
      x j ^ 2 + conj (kuramotoOrderField A y j) * ((x j + y j) * (x j - y j))) by
    simp only [kuramotoComplexVec_apply, map_sub]; ring]
  linarith [(norm_sub_le _ _).trans (add_le_add hp ((norm_add_le _ _).trans (add_le_add h1 h2)))]

private lemma kuramoto_diff_eq_zero_of_gronwall {V : Type*} [Fintype V] (A : Matrix V V ℂ)
    (S : Finset V) {z v : ℝ → V → ℂ} {a : ℝ} (ha : 0 < a)
    (hz_cont : ContinuousOn z (Set.Icc (-a) a)) (hv_cont : ContinuousOn v (Set.Icc (-a) a))
    (h0 : z 0 = v 0) (heq_compl : ∀ t ∈ Set.Icc (-a) a, ∀ j ∉ S, z t j = v t j)
    (hz_ode : ∀ t ∈ Set.Icc (-a) a, ∀ j ∈ S,
      HasDerivWithinAt (z · j) (kuramotoComplexVec A (z t) j) (Set.Icc (-a) a) t)
    (hv_ode : ∀ t ∈ Set.Icc (-a) a, ∀ j ∈ S, HasDerivWithinAt (v · j)
      (kuramotoComplexVec A (v t) j) (Set.Icc (-a) a) t) : ∀ t ∈ Set.Icc (-a) a, z t = v t := by
  classical
  let d' : ℝ → V → ℂ := fun t j ↦
    if j ∈ S then kuramotoComplexVec A (z t) j - kuramotoComplexVec A (v t) j else 0
  obtain ⟨R₀, hR₀⟩ := ((isCompact_Icc.image_of_continuousOn hz_cont).union
    (isCompact_Icc.image_of_continuousOn hv_cont)).isBounded.subset_closedBall (0 : V → ℂ)
  let R := max R₀ 0; have hR0 : 0 ≤ R := le_max_right _ _
  have hRz {t} (ht : t ∈ Set.Icc (-a) a) : ‖z t‖ ≤ R :=
    (mem_closedBall_zero_iff.mp (hR₀ (Or.inl ⟨t, ht, rfl⟩))).trans (le_max_left _ _)
  have hRv {t} (ht : t ∈ Set.Icc (-a) a) : ‖v t‖ ≤ R :=
    (mem_closedBall_zero_iff.mp (hR₀ (Or.inr ⟨t, ht, rfl⟩))).trans (le_max_left _ _)
  let K : ℝ := (∑ i : V, ∑ k : V, ‖A i k‖) * (1 + 3 * R ^ 2)
  have hK0 : 0 ≤ K := mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    norm_nonneg _) (by positivity)
  have hd_pi {t} (ht : t ∈ Set.Icc (-a) a) :
      HasDerivWithinAt (fun r j ↦ z r j - v r j) (d' t) (Set.Icc (-a) a) t := by
    rw [hasDerivWithinAt_iff_hasFDerivWithinAt, show ContinuousLinearMap.toSpanSingleton ℝ (d' t)
      = ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.toSpanSingleton ℝ (d' t j) by
      ext; rfl, hasFDerivWithinAt_pi]; intro j; rw [← hasDerivWithinAt_iff_hasFDerivWithinAt]
    by_cases hj : j ∈ S
    · simpa [d', hj] using (hz_ode t ht j hj).fun_sub (hv_ode t ht j hj)
    · have hz0 (r) (hr : r ∈ Set.Icc (-a) a) : z r j - v r j = 0 := sub_eq_zero.mpr
        (heq_compl r hr j hj)
      simpa [d', hj] using (hasDerivWithinAt_const t _ (0 : ℂ)).congr hz0 (hz0 t ht)
  have hzero (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) : ∀ t ∈ Set.Icc 0 a, z (σ * t) - v (σ * t) = 0 := by
    have hIcc {s : ℝ} (hs : s ∈ Set.Icc 0 a) : σ * s ∈ Set.Icc (-a) a := by
      rcases hσ with rfl | rfl <;> exact ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
    refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := K)
      (f' := fun s ↦ σ • d' (σ * s)) ((hz_cont.sub hv_cont).comp (continuous_const.mul
      continuous_id).continuousOn fun _ ↦ hIcc) (fun s hs ↦ ?_) (by ext j; simp [h0])
      fun s hs ↦ ?_
    · have hsm : σ * s ∈ Set.Ioo (-a) a := by
        rcases hσ with rfl | rfl <;> exact ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
      exact (((hd_pi (Set.Ioo_subset_Icc_self hsm)).hasDerivAt (Icc_mem_nhds hsm.1 hsm.2)).scomp
        s (by simpa using (hasDerivAt_id s).const_mul σ)).hasDerivWithinAt
    · rw [norm_smul, show ‖σ‖ = 1 by rcases hσ with rfl | rfl <;> simp, one_mul]
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg hK0 (norm_nonneg _))).mpr fun j ↦ ?_
      by_cases hj : j ∈ S
      · rw [show d' (σ * s) j = kuramotoComplexVec A (z (σ * s)) j -
          kuramotoComplexVec A (v (σ * s)) j by simp [d', hj]]
        exact kuramotoComplexVec_lip_on_closedBall A hR0 (hRz (hIcc (Set.Ico_subset_Icc_self hs)))
          (hRv (hIcc (Set.Ico_subset_Icc_self hs))) j
      · simpa [d', hj] using mul_nonneg hK0 (norm_nonneg _)
  intro t ht; refine funext fun j ↦ sub_eq_zero.mp ?_; by_cases ht0 : 0 ≤ t
  · exact congr_fun (by simpa using hzero 1 (Or.inl rfl) t ⟨ht0, ht.2⟩) j
  · exact congr_fun
      (by simpa using hzero (-1) (Or.inr rfl) (-t) ⟨by linarith, by linarith [ht.1]⟩) j

/-! ### 2. Unified Table II reconstruction core (`m ≥ 0`) -/

private noncomputable def table2Recon {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) (elimIdx : Fin (m - 1) → V) (θ₀ : V → ℝ) (w : V → ℂ)
    (ϕ : ℝ → V → ℝ) (Z ζ : ℝ → Fin c → ℂ) (zP : ℝ → V → ℂ) (t : ℝ) (j : V) : ℂ := by
  classical
  exact if j ∈ M.part.monomialUnion then torusPoint (monomialReconstructPhase M elimIdx
      θ₀ (ϕ t)) j else if hC : ∃ γ : Fin c, j ∈ M.part.crossRatioPart γ then
      wsMap (Z t hC.choose) (ζ t hC.choose) (w j) else zP t j

private lemma table2Recon_eval {V : Type*} [Fintype V] {m c : ℕ} (M : ModularKuramotoGraph V m c)
    (elimIdx : Fin (m - 1) → V) (θ₀ : V → ℝ) (w : V → ℂ) (ϕ : ℝ → V → ℝ)
    (Z ζ : ℝ → Fin c → ℂ) (zP : ℝ → V → ℂ) :
    (∀ r j, j ∈ M.part.monomialUnion → table2Recon M elimIdx θ₀ w ϕ Z ζ zP r j =
      torusPoint (monomialReconstructPhase M elimIdx θ₀ (ϕ r)) j) ∧
    (∀ r γ, ∀ k ∈ M.part.crossRatioPart γ, table2Recon M elimIdx θ₀ w ϕ Z ζ zP r k =
      wsMap (Z r γ) (ζ r γ) (w k)) ∧ (∀ r j, j ∈ M.part.nonIntegrablePart →
      table2Recon M elimIdx θ₀ w ϕ Z ζ zP r j = zP r j) := by
  classical
  refine ⟨fun r j hj ↦ ?_, fun r γ k hk ↦ ?_, fun r j hj ↦ ?_⟩ <;> dsimp only [table2Recon]
  · split_ifs; rfl
  · split_ifs with hM hC
    · exact absurd hk (Finset.disjoint_left.mp (M.part.disjoint_monomial_crossRatio _ γ)
        ((M.part.mem_monomialUnion k).mp hM).choose_spec)
    · rw [M.part.crossRatioPart_unique hC.choose_spec hk]
    · exact absurd ⟨γ, hk⟩ hC
  · split_ifs with hM hC
    · exact absurd hj (Finset.disjoint_left.mp (M.part.disjoint_monomial_nonIntegrable _)
        ((M.part.mem_monomialUnion j).mp hM).choose_spec)
    · exact absurd hj (Finset.disjoint_left.mp (M.part.disjoint_crossRatio_nonIntegrable _)
        hC.choose_spec)
    · rfl

private lemma continuousOn_kept_data {V : Type*} [Fintype V] [DecidableEq V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) (elimIdx : Fin (m - 1) → V) {ϕ : ℝ → V → ℝ} {θ₀ : V → ℝ}
    {a : ℝ} (hϕ_last : ∀ _hm : 1 ≤ m, ∀ t ∈ Set.Icc (-a) a, ∀ j ∈
      M.part.monomialPart ⟨m - 1, by omega⟩, HasDerivWithinAt (ϕ · j)
      (M.monomialPhaseRHS ⟨m - 1, by omega⟩ (ϕ t) j) (Set.Icc (-a) a) t)
    (hϕ_init : ∀ t ∈ Set.Icc (-a) a, ∀ η : Fin (m - 1), ∀ j ∈ M.part.monomialPart ⟨η.1, by omega⟩,
      j ≠ elimIdx η → HasDerivWithinAt (ϕ · j) (reducedMonomialInitRHS M elimIdx θ₀ (ϕ t) η j)
        (Set.Icc (-a) a) t) :
    let ϕ' : ℝ → V → ℝ := fun t k ↦ if k ∈ monomialKeptSet M elimIdx then ϕ t k else 0
    ContinuousOn (fun t ↦ torusPoint (ϕ' t)) (Set.Icc (-a) a) ∧
      ContinuousOn (fun t ↦ monomialElimTerm M elimIdx θ₀ (ϕ' t)) (Set.Icc (-a) a) ∧
      (∀ t w Z ζ zP γ, reducedCouplingF M elimIdx (elimSet elimIdx) w Z ζ (torusPoint (ϕ t))
        (monomialElimTerm M elimIdx θ₀ (ϕ t)) zP γ = reducedCouplingF M elimIdx (elimSet elimIdx)
        w Z ζ (torusPoint (ϕ' t)) (monomialElimTerm M elimIdx θ₀ (ϕ' t)) zP γ) ∧
      ∀ t w Z ζ zP j, reducedCouplingG M elimIdx (elimSet elimIdx) w Z ζ (torusPoint (ϕ t))
        (monomialElimTerm M elimIdx θ₀ (ϕ t)) zP j = reducedCouplingG M elimIdx (elimSet elimIdx)
        w Z ζ (torusPoint (ϕ' t)) (monomialElimTerm M elimIdx θ₀ (ϕ' t)) zP j := by
  intro ϕ'
  have hϕ'_c (k) : ContinuousOn (ϕ' · k) (Set.Icc (-a) a) := by
    by_cases hk : k ∈ monomialKeptSet M elimIdx
    · refine ContinuousOn.congr (fun t ht ↦ ?_) fun r _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hk h
      obtain ⟨hkU, hkE⟩ := (mem_monomialKeptSet M elimIdx k).mp hk; obtain ⟨τ, hτ⟩ :=
        (M.part.mem_monomialUnion k).mp hkU; have hm : 1 ≤ m := by have := τ.2; omega
      by_cases hlast : τ.1 = m - 1
      · exact (hϕ_last hm t ht k ((Fin.ext hlast :
          τ = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) ▸ hτ)).continuousWithinAt
      · exact (hϕ_init t ht ⟨τ.1, by omega⟩ k hτ fun h ↦
          hkE (h ▸ (mem_elimSet _ _).mpr ⟨⟨τ.1, by omega⟩, rfl⟩)).continuousWithinAt
    · exact continuousOn_const.congr fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk
  have hsub (t : ℝ) (k) (hk : k ∈ monomialKeptSet M elimIdx) : ϕ t k = ϕ' t k :=
    (ite_eq_left_iff.mpr fun h ↦ absurd hk h).symm
  have hE_eq (t : ℝ) : monomialElimTerm M elimIdx θ₀ (ϕ t) =
      monomialElimTerm M elimIdx θ₀ (ϕ' t) := funext fun ε ↦ by
    simp only [monomialElimTerm_apply, monomialPhaseTerm_apply]
    congr 3; exact Finset.sum_congr rfl fun ℓ hℓ ↦ by simp only [hsub t ℓ hℓ]
  refine ⟨continuousOn_pi.mpr fun k ↦ by simp only [torusPoint_apply]; fun_prop,
    continuousOn_pi.mpr fun ε ↦ ?_, fun t w Z ζ zP γ ↦ ?_, fun t w Z ζ zP j ↦ ?_⟩
  · simp only [monomialElimTerm_apply, monomialPhaseTerm_apply]
    exact continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
      (continuousOn_finsetSum _ fun ℓ _ ↦ continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn (hϕ'_c ℓ)))))
  · rw [reducedCouplingF_apply, reducedCouplingF_apply, ← monomialKeptSet_def, hE_eq t]
    congr 3; exact Finset.sum_congr rfl fun k hk ↦ by simp only [torusPoint_apply, hsub t k hk]
  · rw [reducedCouplingG_apply, reducedCouplingG_apply, ← monomialKeptSet_def, hE_eq t]
    dsimp only; congr 3
    exact Finset.sum_congr rfl fun k hk ↦ by simp only [torusPoint_apply, hsub t k hk]

section TableIICores
variable {V : Type*} [Fintype V] [DecidableEq V] {m c : ℕ} (M : ModularKuramotoGraph V m c)
  {elimIdx : Fin (m - 1) → V} (helim : ∀ η, elimIdx η ∈ M.part.monomialPart ⟨η.1, by omega⟩)
  (hfreq : ∀ η : Fin (m - 1), M.monomialFreq ⟨η.1 + 1, by omega⟩ ≠ 0) {w : V → ℂ}
  (hw : ∀ γ, ∀ k ∈ M.part.crossRatioPart γ, ‖w k‖ = 1) {ϕ : ℝ → V → ℝ} {θ₀ : V → ℝ}
  {Z ζ : ℝ → Fin c → ℂ} {zP : ℝ → V → ℂ} {a : ℝ} (ha : 0 < a)
  (hϕ0 : ∀ ℓ ∈ monomialKeptSet M elimIdx, ϕ 0 ℓ = θ₀ ℓ) (hZ0 : ∀ γ, ‖Z 0 γ‖ < 1)
  (hζ0 : ∀ γ, ‖ζ 0 γ‖ = 1) (hϕ_last : ∀ _hm : 1 ≤ m, ∀ t ∈ Set.Icc (-a) a, ∀ j ∈
    M.part.monomialPart ⟨m - 1, by omega⟩, HasDerivWithinAt (ϕ · j)
    (M.monomialPhaseRHS ⟨m - 1, by omega⟩ (ϕ t) j) (Set.Icc (-a) a) t)
  (hϕ_init : ∀ t ∈ Set.Icc (-a) a, ∀ η : Fin (m - 1), ∀ j ∈ M.part.monomialPart ⟨η.1, by omega⟩,
    j ≠ elimIdx η → HasDerivWithinAt (ϕ · j) (reducedMonomialInitRHS M elimIdx θ₀ (ϕ t) η j)
      (Set.Icc (-a) a) t)
  (hZ : ∀ t ∈ Set.Icc (-a) a, ∀ γ : Fin c,
    let F := reducedCouplingF M elimIdx (elimSet elimIdx) w (Z t) (ζ t)
      (torusPoint (ϕ t)) (monomialElimTerm M elimIdx θ₀ (ϕ t)) (zP t) γ;
    HasDerivWithinAt (Z · γ) (F + I * (M.effectiveFreq γ : ℂ) * Z t γ - conj F * Z t γ ^ 2)
      (Set.Icc (-a) a) t)
  (hζ : ∀ t ∈ Set.Icc (-a) a, ∀ γ : Fin c,
    let F := reducedCouplingF M elimIdx (elimSet elimIdx) w (Z t) (ζ t)
      (torusPoint (ϕ t)) (monomialElimTerm M elimIdx θ₀ (ϕ t)) (zP t) γ;
    HasDerivWithinAt (ζ · γ)
      ((I * (M.effectiveFreq γ : ℂ) + F * conj (Z t γ) - conj F * Z t γ) * ζ t γ)
      (Set.Icc (-a) a) t)
include helim hfreq hw ha hϕ0 hZ0 hζ0 hϕ_last hϕ_init hZ hζ

private lemma table2_reconstruct_MC_core
    (hzP_cont : ∀ k ∈ M.part.nonIntegrablePart, ContinuousOn (zP · k) (Set.Icc (-a) a)) :
    let v := table2Recon M elimIdx θ₀ w ϕ Z ζ zP
    (∀ t ∈ Set.Icc (-a) a, ∀ γ, ‖Z t γ‖ < 1 ∧ ‖ζ t γ‖ = 1) ∧
    (∀ j, ContinuousOn (fun r ↦ reducedCouplingG M elimIdx (elimSet elimIdx) w (Z r) (ζ r)
      (torusPoint (ϕ r)) (monomialElimTerm M elimIdx θ₀ (ϕ r)) (zP r) j) (Set.Icc (-a) a)) ∧
    (∀ r, ∀ k ∈ monomialKeptSet M elimIdx, v r k = torusPoint (ϕ r) k) ∧
    (∀ r ε, v r (elimIdx ε) = monomialElimTerm M elimIdx θ₀ (ϕ r) ε) ∧
    (∀ j ∈ M.part.monomialUnion, v 0 j = torusPoint θ₀ j) ∧
    (∀ t ∈ Set.Icc (-a) a, ∀ j ∉ M.part.nonIntegrablePart, ‖v t j‖ = 1) ∧
    ∀ t ∈ Set.Icc (-a) a, ∀ j ∈ M.part.monomialUnion ∪ M.part.crossRatioUnion, HasDerivWithinAt
      (v · j) (kuramotoComplexVec (interactionMatrix M.toKuramotoGraph) (v t) j)
      (Set.Icc (-a) a) t := by
  intro v; have hrev := table2Recon_eval M elimIdx θ₀ w ϕ Z ζ zP
  obtain ⟨hξ', hE', hFeq, hGeq⟩ := continuousOn_kept_data M elimIdx hϕ_last hϕ_init
  have htrap := ws_reduced_system_trapping M elimIdx (elimSet elimIdx) hw ha hZ0 hζ0 hξ' hE'
    hzP_cont (fun t ht γ ↦ by simpa only [← hFeq t w (Z t) (ζ t) (zP t) γ] using hZ t ht γ)
    (fun t ht γ ↦ by simpa only [← hFeq t w (Z t) (ζ t) (zP t) γ] using hζ t ht γ)
  have hsum_c (cc : V → ℂ) := continuousOn_sum_four_parts M.part elimIdx (elimSet elimIdx) w hw
    htrap (fun δ t ht ↦ (hZ t ht δ).continuousWithinAt)
    (fun δ t ht ↦ (hζ t ht δ).continuousWithinAt) hξ' hE' hzP_cont cc
  have hv_kept (r k) (hk : k ∈ monomialKeptSet M elimIdx) : v r k = torusPoint (ϕ r) k := by
    have h := (mem_monomialKeptSet M elimIdx k).mp hk; dsimp only [v]; rw [hrev.1 r k h.1,
      torusPoint_apply, torusPoint_apply, monomialReconstructPhase_of_notMem_elimSet _ _ _ _ h.2]
  have hv_elim (r ε) : v r (elimIdx ε) = monomialElimTerm M elimIdx θ₀ (ϕ r) ε := by
    dsimp only [v]; rw [hrev.1 r _ ((elimSet_properties M helim).2.1 ((mem_elimSet elimIdx _).mpr
      ⟨ε, rfl⟩)), torusPoint_apply, monomialReconstructPhase_elimIdx M helim θ₀ (ϕ r) ε,
      monomialElimTerm_apply, monomialPhaseTerm_apply, ← exp_add]; congr 1; push_cast; ring
  have hv_norm_MC (t) (ht : t ∈ Set.Icc (-a) a) (j) (hjP : j ∉ M.part.nonIntegrablePart) :
      ‖v t j‖ = 1 := by
    dsimp only [v]; rcases M.part.mem_parts j with ⟨τ, hjM⟩ | ⟨γ, hjC⟩ | hj
    · rw [hrev.1 t j ((M.part.mem_monomialUnion j).mpr ⟨τ, hjM⟩)]; exact norm_torusPoint _ j
    · rw [hrev.2.1 t γ j hjC]; exact wsMap_norm_eq_one (htrap t ht γ).1 (htrap t ht γ).2
        (hw γ j hjC)
    · exact absurd hj hjP
  have hphase0 := (M.monomial_phase_reduction_converse helim hfreq hϕ0 hϕ_last hϕ_init).1
  have hv_ode_M := M.monomial_complex_reduction_converse helim hfreq hϕ0 hϕ_last hϕ_init
    (fun t _ ↦ hv_kept t) (fun t _ ↦ hv_elim t)
  refine ⟨htrap, fun j ↦ by simp_rw [hGeq _ w _ _ _ j, reducedCouplingG_apply]; exact hsum_c _,
    hv_kept, hv_elim, fun j hj ↦ by dsimp only [v]; rw [hrev.1 0 j hj, torusPoint_apply,
      torusPoint_apply, show monomialReconstructPhase M elimIdx θ₀ (ϕ 0) j = θ₀ j from
        hphase0 j hj], hv_norm_MC, fun t ht j hj ↦ ?_⟩
  rcases Finset.mem_union.mp hj with hjM | hjC; · exact hv_ode_M t ht j hjM
  · obtain ⟨γ, hjC'⟩ := (M.part.mem_crossRatioUnion j).mp hjC
    have hrho : M.rhoField γ (v t) = reducedCouplingF M elimIdx (elimSet elimIdx) w (Z t) (ζ t)
        (torusPoint (ϕ t)) (monomialElimTerm M elimIdx θ₀ (ϕ t)) (zP t) γ := by
      rw [M.rhoField_apply, reducedCouplingF_apply]; exact sum_weighted_decomp M helim
        (M.crossCouplingA γ) w _ _ (Z t) (ζ t) (zP t) (v t) (fun k hk ↦ hv_kept t k
          ((monomialKeptSet_def M _).symm ▸ hk)) (hv_elim t) (hrev.2.1 t) (hrev.2.2 t)
    have hFc : ContinuousOn (fun r ↦ reducedCouplingF M elimIdx (elimSet elimIdx) w (Z r) (ζ r)
        (torusPoint (ϕ r)) (monomialElimTerm M elimIdx θ₀ (ϕ r)) (zP r) γ) (Set.Icc (-a) a) := by
      simp_rw [hFeq _ w _ _ _ γ, reducedCouplingF_apply]; exact hsum_c _
    have hd := (hasDerivWithinAt_wsMap_of_ode ha hFc (hZ0 γ) (hζ0 γ) (hw γ j hjC')
      (fun s hs ↦ hZ s hs γ) (fun s hs ↦ hζ s hs γ) t ht).2
    rw [riccatiVec_apply, ← hrho, ← hrev.2.1 t γ j hjC',
      ← M.kuramotoComplexVec_eq_riccati_of_mem_crossRatioPart hjC' (hv_norm_MC t ht j fun h ↦
        Finset.disjoint_left.mp (M.part.disjoint_crossRatio_nonIntegrable γ) hjC' h)] at hd
    exact hd.congr (fun s _ ↦ hrev.2.1 s γ j hjC') (hrev.2.1 t γ j hjC')

private lemma table2_forward_core (hzP0 : ∀ j ∈ M.part.nonIntegrablePart, ‖zP 0 j‖ = 1)
    (hzP : ∀ t ∈ Set.Icc (-a) a, ∀ j ∈ M.part.nonIntegrablePart,
      let G := reducedCouplingG M elimIdx (elimSet elimIdx) w (Z t) (ζ t)
        (torusPoint (ϕ t)) (monomialElimTerm M elimIdx θ₀ (ϕ t)) (zP t) j;
      HasDerivWithinAt (zP · j) (G - conj G * zP t j ^ 2) (Set.Icc (-a) a) t) :
    let z := table2Recon M elimIdx θ₀ w ϕ Z ζ zP
    (∀ t ∈ Set.Icc (-a) a, ∀ γ, ‖Z t γ‖ < 1 ∧ ‖ζ t γ‖ = 1) ∧
      (∀ t ∈ Set.Icc (-a) a, ∀ j, ‖z t j‖ = 1) ∧ (∀ j ∈ M.part.monomialUnion,
        z 0 j = torusPoint θ₀ j) ∧ ∀ t ∈ Set.Icc (-a) a, ∀ j, HasDerivWithinAt (z · j)
        (kuramotoComplexVec (interactionMatrix M.toKuramotoGraph) (z t) j)
        (Set.Icc (-a) a) t := by
  intro z; have hrev := table2Recon_eval M elimIdx θ₀ w ϕ Z ζ zP
  obtain ⟨htrap, hGc, hzk, hze, hz0M, hznMC, hzoMC⟩ := table2_reconstruct_MC_core M helim hfreq
    hw ha hϕ0 hZ0 hζ0 hϕ_last hϕ_init hZ hζ fun k hk t ht ↦ (hzP t ht k hk).continuousWithinAt
  refine ⟨htrap, fun t ht j ↦ ?_, hz0M, fun t ht j ↦ ?_⟩
  · by_cases hjP : j ∈ M.part.nonIntegrablePart
    · dsimp only [z]; rw [hrev.2.2 t j hjP]; exact norm_eq_one_of_riccatiVec (Ω := 0) ha (hGc j)
        (fun s hs ↦ by simpa [riccatiVec_apply] using hzP s hs j hjP) (hzP0 j hjP) t ht
    · exact hznMC t ht j hjP
  · rcases M.part.mem_parts j with ⟨τ, hjM⟩ | ⟨γ, hjC⟩ | hjP
    · exact hzoMC t ht j (Finset.mem_union_left _ ((M.part.mem_monomialUnion j).mpr ⟨τ, hjM⟩))
    · exact hzoMC t ht j (Finset.mem_union_right _ ((M.part.mem_crossRatioUnion j).mpr ⟨γ, hjC⟩))
    · have hord : kuramotoOrderField (interactionMatrix M.toKuramotoGraph) (z t) j =
          reducedCouplingG M elimIdx (elimSet elimIdx) w (Z t) (ζ t)
            (torusPoint (ϕ t)) (monomialElimTerm M elimIdx θ₀ (ϕ t)) (zP t) j := by
        rw [kuramotoOrderField_apply, reducedCouplingG_apply]; exact sum_weighted_decomp M helim
          (interactionMatrix M.toKuramotoGraph j) w _ _ (Z t) (ζ t) (zP t) (z t) (fun k hk ↦ hzk t
            k ((monomialKeptSet_def M _).symm ▸ hk)) (hze t) (hrev.2.1 t) (hrev.2.2 t)
      exact ((hzP t ht j hjP).congr (fun s _ ↦ hrev.2.2 s j hjP) (hrev.2.2 t j hjP)).congr_deriv
        (by rw [kuramotoComplexVec_apply, hord]; dsimp only [z]; rw [hrev.2.2 t j hjP])

private lemma table2_converse_core (hz0_M : ∀ j ∈ M.part.monomialUnion, zP 0 j = torusPoint θ₀ j)
    (hz0_C : ∀ γ, ∀ k ∈ M.part.crossRatioPart γ, zP 0 k = wsMap (Z 0 γ) (ζ 0 γ) (w k))
    (hz0_P : ∀ j ∈ M.part.nonIntegrablePart, ‖zP 0 j‖ = 1) (hz : ∀ t ∈ Set.Icc (-a) a, ∀ j : V,
      HasDerivWithinAt (zP · j)
        (kuramotoComplexVec (interactionMatrix M.toKuramotoGraph) (zP t) j) (Set.Icc (-a) a) t) :
    (∀ t ∈ Set.Icc (-a) a, ∀ γ, ‖Z t γ‖ < 1 ∧ ‖ζ t γ‖ = 1) ∧
      (∀ t ∈ Set.Icc (-a) a, ∀ j, ‖zP t j‖ = 1) ∧ (∀ t ∈ Set.Icc (-a) a,
        ∀ k ∈ monomialKeptSet M elimIdx, zP t k = torusPoint (ϕ t) k) ∧
      (∀ t ∈ Set.Icc (-a) a, ∀ ε, zP t (elimIdx ε) = monomialElimTerm M elimIdx θ₀ (ϕ t) ε) ∧
      (∀ t ∈ Set.Icc (-a) a, ∀ γ, ∀ k ∈ M.part.crossRatioPart γ,
        zP t k = wsMap (Z t γ) (ζ t γ) (w k)) ∧ ∀ t ∈ Set.Icc (-a) a,
      ∀ j ∈ M.part.nonIntegrablePart,
      let G := reducedCouplingG M elimIdx (elimSet elimIdx) w (Z t) (ζ t)
        (torusPoint (ϕ t)) (monomialElimTerm M elimIdx θ₀ (ϕ t)) (zP t) j;
      HasDerivWithinAt (zP · j) (G - conj G * zP t j ^ 2) (Set.Icc (-a) a) t := by
  have hrev := table2Recon_eval M elimIdx θ₀ w ϕ Z ζ zP
  obtain ⟨htrap, _, hvk, hve, hv0M, _, hvoMC⟩ := table2_reconstruct_MC_core M helim hfreq hw ha
    hϕ0 hZ0 hζ0 hϕ_last hϕ_init hZ hζ fun k _ t ht ↦ (hz t ht k).continuousWithinAt
  have hnotMC {j : V} (hj : j ∉ M.part.monomialUnion ∪ M.part.crossRatioUnion) :
      j ∈ M.part.nonIntegrablePart := by
    rcases M.part.mem_parts j with ⟨τ, hτ⟩ | ⟨γ, hγ⟩ | hP <;> [exact absurd (Finset.mem_union_left
      _ ((M.part.mem_monomialUnion j).mpr ⟨τ, hτ⟩)) hj; exact absurd (Finset.mem_union_right _
      ((M.part.mem_crossRatioUnion j).mpr ⟨γ, hγ⟩)) hj; exact hP]
  have hzv := kuramoto_diff_eq_zero_of_gronwall (interactionMatrix M.toKuramotoGraph)
    (M.part.monomialUnion ∪ M.part.crossRatioUnion) ha (continuousOn_pi.mpr fun j t ht ↦
      (hz t ht j).continuousWithinAt) (continuousOn_pi.mpr fun j t ht ↦ by
      by_cases hj : j ∈ M.part.monomialUnion ∪ M.part.crossRatioUnion
      · exact (hvoMC t ht j hj).continuousWithinAt
      · exact ((hz t ht j).continuousWithinAt).congr (fun s _ ↦ hrev.2.2 s j (hnotMC hj))
          (hrev.2.2 t j (hnotMC hj))) (funext fun j ↦ by
      rcases M.part.mem_parts j with ⟨τ, hjM⟩ | ⟨γ, hjC⟩ | hjP
      · have hjU := (M.part.mem_monomialUnion j).mpr ⟨τ, hjM⟩; rw [hz0_M j hjU, hv0M j hjU]
      · rw [hz0_C γ j hjC, hrev.2.1 0 γ j hjC]
      · rw [hrev.2.2 0 j hjP]) (fun t _ _ hj ↦ (hrev.2.2 t _ (hnotMC hj)).symm)
    (fun t ht j _ ↦ hz t ht j) hvoMC
  have hz_norm := norm_eq_one_of_kuramotoComplexVec (interactionMatrix M.toKuramotoGraph) ha hz
    fun j ↦ by
      rcases M.part.mem_parts j with ⟨τ, hjM⟩ | ⟨γ, hjC⟩ | hjP
      · rw [hz0_M j ((M.part.mem_monomialUnion j).mpr ⟨τ, hjM⟩)]; exact norm_torusPoint _ j
      · rw [hz0_C γ j hjC]; exact wsMap_norm_eq_one (hZ0 γ) (hζ0 γ) (hw γ j hjC)
      · exact hz0_P j hjP
  refine ⟨htrap, hz_norm, fun t ht k hk ↦ by rw [hzv t ht]; exact hvk t k hk,
    fun t ht ε ↦ by rw [hzv t ht]; exact hve t ε,
    fun t ht γ k hk ↦ by rw [hzv t ht]; exact hrev.2.1 t γ k hk, fun t ht j _ ↦ ?_⟩
  have hord : kuramotoOrderField (interactionMatrix M.toKuramotoGraph) (zP t) j =
      reducedCouplingG M elimIdx (elimSet elimIdx) w (Z t) (ζ t)
        (torusPoint (ϕ t)) (monomialElimTerm M elimIdx θ₀ (ϕ t)) (zP t) j := by
    rw [kuramotoOrderField_apply, reducedCouplingG_apply]; exact sum_weighted_decomp M helim
      (interactionMatrix M.toKuramotoGraph j) w _ _ (Z t) (ζ t) (zP t) (zP t) (fun k hk ↦ by
        rw [hzv t ht]; exact hvk t k ((monomialKeptSet_def M _).symm ▸ hk)) (fun ε ↦ by
        rw [hzv t ht]; exact hve t ε) (fun δ k hk ↦ by rw [hzv t ht]; exact hrev.2.1 t δ k hk)
      fun _ _ ↦ rfl
  dsimp only; rw [← hord, ← kuramotoComplexVec_apply]; exact hz t ht j

end TableIICores

/-! ### 3. Public Table II reduction theorems (`m = 0` and `1 ≤ m`) -/

private lemma reducedCouplingFG_zero {V : Type*} [Fintype V] {c : ℕ}
    (M : ModularKuramotoGraph V 0 c) (w : V → ℂ) (Z ζ : Fin c → ℂ) (ξ : V → ℂ)
    (elimTerm : Fin 0 → ℂ) (zP : V → ℂ) :
    (∀ γ, reducedCouplingF M Fin.elim0 (elimSet (m := 0) Fin.elim0) w Z ζ ξ elimTerm zP γ =
      reducedCouplingF M Fin.elim0 ∅ w Z ζ 0 Fin.elim0 zP γ) ∧
    ∀ j, reducedCouplingG M Fin.elim0 (elimSet (m := 0) Fin.elim0) w Z ζ ξ elimTerm zP j =
      reducedCouplingG M Fin.elim0 ∅ w Z ζ 0 Fin.elim0 zP j := by
  classical
  have h0 : M.part.monomialUnion = ∅ := by ext v; simp
  exact ⟨fun γ ↦ by simp [reducedCouplingF_apply, h0],
    fun j ↦ by simp [reducedCouplingG_apply, h0]⟩

/-- Forward Table II reduction in the pure cross-ratio case `m = 0`. -/
theorem ModularKuramotoGraph.table2_reduction_crossRatioOnly_forward {V : Type*} [Fintype V]
    {c : ℕ} (M : ModularKuramotoGraph V 0 c) {w : V → ℂ}
    (hw : ∀ γ, ∀ k ∈ M.part.crossRatioPart γ, ‖w k‖ = 1) {Z ζ : ℝ → Fin c → ℂ} {zP : ℝ → V → ℂ}
    {a : ℝ} (ha : 0 < a) (hZ0 : ∀ γ, ‖Z 0 γ‖ < 1) (hζ0 : ∀ γ, ‖ζ 0 γ‖ = 1)
    (hzP0 : ∀ j ∈ M.part.nonIntegrablePart, ‖zP 0 j‖ = 1)
    (hZ : ∀ t ∈ Set.Icc (-a) a, ∀ γ : Fin c,
      let F := reducedCouplingF M Fin.elim0 ∅ w (Z t) (ζ t) 0 Fin.elim0 (zP t) γ;
      HasDerivWithinAt (Z · γ) (F + I * (M.effectiveFreq γ : ℂ) * Z t γ - conj F * Z t γ ^ 2)
        (Set.Icc (-a) a) t)
    (hζ : ∀ t ∈ Set.Icc (-a) a, ∀ γ : Fin c,
      let F := reducedCouplingF M Fin.elim0 ∅ w (Z t) (ζ t) 0 Fin.elim0 (zP t) γ;
      HasDerivWithinAt (ζ · γ)
        ((I * (M.effectiveFreq γ : ℂ) + F * conj (Z t γ) - conj F * Z t γ) * ζ t γ)
        (Set.Icc (-a) a) t)
    (hzP : ∀ t ∈ Set.Icc (-a) a, ∀ j ∈ M.part.nonIntegrablePart,
      let G := reducedCouplingG M Fin.elim0 ∅ w (Z t) (ζ t) 0 Fin.elim0 (zP t) j;
      HasDerivWithinAt (zP · j) (G - conj G * zP t j ^ 2) (Set.Icc (-a) a) t) :
    let z : ℝ → V → ℂ := fun t j ↦ by
      classical
      exact if hC : ∃ γ : Fin c, j ∈ M.part.crossRatioPart γ then
        wsMap (Z t hC.choose) (ζ t hC.choose) (w j) else zP t j;
    (∀ t ∈ Set.Icc (-a) a, ∀ γ, ‖Z t γ‖ < 1 ∧ ‖ζ t γ‖ = 1) ∧ (∀ t ∈ Set.Icc (-a) a, ∀ j,
      ‖z t j‖ = 1) ∧ ∀ t ∈ Set.Icc (-a) a, ∀ j, HasDerivWithinAt (z · j)
      (kuramotoComplexVec (interactionMatrix M.toKuramotoGraph) (z t) j) (Set.Icc (-a) a) t := by
  classical
  intro z
  have hz_eq : z = table2Recon M Fin.elim0 0 w 0 Z ζ zP := by
    ext t j; by_cases hC : ∃ γ : Fin c, j ∈ M.part.crossRatioPart γ <;>
      simp [z, table2Recon, show M.part.monomialUnion = ∅ by ext v; simp, hC]
  obtain ⟨htrap, hz_norm, _, hz_ode⟩ := table2_forward_core M (elimIdx := Fin.elim0)
    (fun η ↦ Fin.elim0 η) (fun η ↦ Fin.elim0 η) hw (ϕ := 0) (θ₀ := 0) ha (fun _ _ ↦ rfl) hZ0
    hζ0 (fun hm ↦ absurd hm (by omega)) (fun _ _ η ↦ Fin.elim0 η)
    (fun t ht γ ↦ by rw [(reducedCouplingFG_zero M w (Z t) (ζ t) _ _ (zP t)).1]; exact hZ t ht γ)
    (fun t ht γ ↦ by rw [(reducedCouplingFG_zero M w (Z t) (ζ t) _ _ (zP t)).1]; exact hζ t ht γ)
    hzP0 (fun t ht j hj ↦ by
      simpa only [(reducedCouplingFG_zero M w (Z t) (ζ t) _ _ (zP t)).2 j] using hzP t ht j hj)
  exact ⟨htrap, by simpa only [← hz_eq] using hz_norm, by simpa only [← hz_eq] using hz_ode⟩

/-- Converse Table II reduction in the pure cross-ratio case `m = 0`. -/
theorem ModularKuramotoGraph.table2_reduction_crossRatioOnly_converse {V : Type*} [Fintype V]
    {c : ℕ} (M : ModularKuramotoGraph V 0 c) {w : V → ℂ}
    (hw : ∀ γ, ∀ k ∈ M.part.crossRatioPart γ, ‖w k‖ = 1) {z : ℝ → V → ℂ} {Z ζ : ℝ → Fin c → ℂ}
    {a : ℝ} (ha : 0 < a) (hz0_C : ∀ γ, ∀ k ∈ M.part.crossRatioPart γ,
      z 0 k = wsMap (Z 0 γ) (ζ 0 γ) (w k)) (hz0_P : ∀ j ∈ M.part.nonIntegrablePart, ‖z 0 j‖ = 1)
    (hz : ∀ t ∈ Set.Icc (-a) a, ∀ j : V, HasDerivWithinAt (z · j)
      (kuramotoComplexVec (interactionMatrix M.toKuramotoGraph) (z t) j) (Set.Icc (-a) a) t)
    (hZ0 : ∀ γ, ‖Z 0 γ‖ < 1) (hζ0 : ∀ γ, ‖ζ 0 γ‖ = 1)
    (hZ : ∀ t ∈ Set.Icc (-a) a, ∀ γ : Fin c,
      let F := reducedCouplingF M Fin.elim0 ∅ w (Z t) (ζ t) 0 Fin.elim0 (z t) γ;
      HasDerivWithinAt (Z · γ) (F + I * (M.effectiveFreq γ : ℂ) * Z t γ - conj F * Z t γ ^ 2)
        (Set.Icc (-a) a) t)
    (hζ : ∀ t ∈ Set.Icc (-a) a, ∀ γ : Fin c,
      let F := reducedCouplingF M Fin.elim0 ∅ w (Z t) (ζ t) 0 Fin.elim0 (z t) γ;
      HasDerivWithinAt (ζ · γ)
        ((I * (M.effectiveFreq γ : ℂ) + F * conj (Z t γ) - conj F * Z t γ) * ζ t γ)
        (Set.Icc (-a) a) t) :
    (∀ t ∈ Set.Icc (-a) a, ∀ γ, ‖Z t γ‖ < 1 ∧ ‖ζ t γ‖ = 1) ∧
      (∀ t ∈ Set.Icc (-a) a, ∀ j, ‖z t j‖ = 1) ∧ (∀ t ∈ Set.Icc (-a) a, ∀ γ,
        ∀ k ∈ M.part.crossRatioPart γ, z t k = wsMap (Z t γ) (ζ t γ) (w k)) ∧
      ∀ t ∈ Set.Icc (-a) a, ∀ j ∈ M.part.nonIntegrablePart,
      let G := reducedCouplingG M Fin.elim0 ∅ w (Z t) (ζ t) 0 Fin.elim0 (z t) j;
      HasDerivWithinAt (z · j) (G - conj G * z t j ^ 2) (Set.Icc (-a) a) t := by
  classical
  obtain ⟨htrap, hz_norm, _, _, hz_C, hz_P⟩ := table2_converse_core M (elimIdx := Fin.elim0)
    (fun η ↦ Fin.elim0 η) (fun η ↦ Fin.elim0 η) hw (ϕ := 0) (θ₀ := 0) ha (fun _ _ ↦ rfl) hZ0
    hζ0 (fun hm ↦ absurd hm (by omega)) (fun _ _ η ↦ Fin.elim0 η)
    (fun t ht γ ↦ by rw [(reducedCouplingFG_zero M w (Z t) (ζ t) _ _ (z t)).1 γ]; exact hZ t ht γ)
    (fun t ht γ ↦ by rw [(reducedCouplingFG_zero M w (Z t) (ζ t) _ _ (z t)).1 γ]; exact hζ t ht γ)
    (fun j hj ↦ by simp at hj) hz0_C hz0_P hz
  exact ⟨htrap, hz_norm, hz_C, fun t ht j hj ↦ by
    simpa only [(reducedCouplingFG_zero M w (Z t) (ζ t) _ _ (z t)).2 j] using hz_P t ht j hj⟩

/-- Forward Table II reduction for general `1 ≤ m` and `c ≥ 0`. -/
theorem ModularKuramotoGraph.table2_reduction_forward {V : Type*} [Fintype V] [DecidableEq V]
    {m c : ℕ} (_hm : 1 ≤ m) (M : ModularKuramotoGraph V m c) {elimIdx : Fin (m - 1) → V}
    (helim : ∀ η, elimIdx η ∈ M.part.monomialPart ⟨η.1, by omega⟩)
    (hfreq : ∀ η : Fin (m - 1), M.monomialFreq ⟨η.1 + 1, by omega⟩ ≠ 0) {w : V → ℂ}
    (hw : ∀ γ, ∀ k ∈ M.part.crossRatioPart γ, ‖w k‖ = 1) {ϕ : ℝ → V → ℝ} {θ₀ : V → ℝ}
    {Z ζ : ℝ → Fin c → ℂ} {zP : ℝ → V → ℂ} {a : ℝ} (ha : 0 < a)
    (hϕ0 : ∀ ℓ ∈ monomialKeptSet M elimIdx, ϕ 0 ℓ = θ₀ ℓ) (hZ0 : ∀ γ, ‖Z 0 γ‖ < 1)
    (hζ0 : ∀ γ, ‖ζ 0 γ‖ = 1) (hzP0 : ∀ j ∈ M.part.nonIntegrablePart, ‖zP 0 j‖ = 1)
    (hϕ_last : ∀ t ∈ Set.Icc (-a) a, ∀ j ∈ M.part.monomialPart ⟨m - 1, by omega⟩, HasDerivWithinAt
      (ϕ · j) (M.monomialPhaseRHS ⟨m - 1, by omega⟩ (ϕ t) j) (Set.Icc (-a) a) t)
    (hϕ_init : ∀ t ∈ Set.Icc (-a) a, ∀ η : Fin (m - 1), ∀ j ∈ M.part.monomialPart ⟨η.1, by omega⟩,
      j ≠ elimIdx η → HasDerivWithinAt (ϕ · j) (reducedMonomialInitRHS M elimIdx θ₀ (ϕ t) η j)
        (Set.Icc (-a) a) t)
    (hZ : ∀ t ∈ Set.Icc (-a) a, ∀ γ : Fin c,
      let F := reducedCouplingF M elimIdx (elimSet elimIdx) w (Z t) (ζ t)
        (torusPoint (ϕ t)) (monomialElimTerm M elimIdx θ₀ (ϕ t)) (zP t) γ;
      HasDerivWithinAt (Z · γ) (F + I * (M.effectiveFreq γ : ℂ) * Z t γ - conj F * Z t γ ^ 2)
        (Set.Icc (-a) a) t)
    (hζ : ∀ t ∈ Set.Icc (-a) a, ∀ γ : Fin c,
      let F := reducedCouplingF M elimIdx (elimSet elimIdx) w (Z t) (ζ t)
        (torusPoint (ϕ t)) (monomialElimTerm M elimIdx θ₀ (ϕ t)) (zP t) γ;
      HasDerivWithinAt (ζ · γ)
        ((I * (M.effectiveFreq γ : ℂ) + F * conj (Z t γ) - conj F * Z t γ) * ζ t γ)
        (Set.Icc (-a) a) t)
    (hzP : ∀ t ∈ Set.Icc (-a) a, ∀ j ∈ M.part.nonIntegrablePart,
      let G := reducedCouplingG M elimIdx (elimSet elimIdx) w (Z t) (ζ t)
        (torusPoint (ϕ t)) (monomialElimTerm M elimIdx θ₀ (ϕ t)) (zP t) j;
      HasDerivWithinAt (zP · j) (G - conj G * zP t j ^ 2) (Set.Icc (-a) a) t) :
    let z : ℝ → V → ℂ := fun t j ↦
      if j ∈ M.part.monomialUnion then torusPoint (monomialReconstructPhase M elimIdx θ₀ (ϕ t)) j
      else if hC : ∃ γ : Fin c, j ∈ M.part.crossRatioPart γ then
        wsMap (Z t hC.choose) (ζ t hC.choose) (w j) else zP t j;
    (∀ t ∈ Set.Icc (-a) a, ∀ γ, ‖Z t γ‖ < 1 ∧ ‖ζ t γ‖ = 1) ∧ (∀ t ∈ Set.Icc (-a) a, ∀ j,
      ‖z t j‖ = 1) ∧ (∀ j ∈ M.part.monomialUnion, z 0 j = torusPoint θ₀ j) ∧
      ∀ t ∈ Set.Icc (-a) a, ∀ j, HasDerivWithinAt (z · j)
        (kuramotoComplexVec (interactionMatrix M.toKuramotoGraph) (z t) j)
        (Set.Icc (-a) a) t := by
  intro z; have hz_eq : z = table2Recon M elimIdx θ₀ w ϕ Z ζ zP := by
    ext t j; dsimp only [z, table2Recon]; split_ifs <;> rfl
  simpa only [← hz_eq] using table2_forward_core M helim hfreq hw ha
    hϕ0 hZ0 hζ0 (fun _ ↦ hϕ_last) hϕ_init hZ hζ hzP0 hzP

/-- Forward extraction of reduced monomial coordinates `ϕ` and invariants from a full complex
Kuramoto trajectory `z`. -/
theorem ModularKuramotoGraph.table2_monomial_forward_from_complex {V : Type*} [Fintype V]
    [DecidableEq V] {m c : ℕ} (hm : 1 ≤ m) (M : ModularKuramotoGraph V m c)
    {elimIdx : Fin (m - 1) → V} (helim : ∀ η, elimIdx η ∈ M.part.monomialPart ⟨η.1, by omega⟩)
    (hfreq : ∀ η : Fin (m - 1), M.monomialFreq ⟨η.1 + 1, by omega⟩ ≠ 0) {θ₀ : V → ℝ}
    {z : ℝ → V → ℂ} {a : ℝ} (ha : 0 < a)
    (hz0_M : ∀ j ∈ M.part.monomialUnion, z 0 j = torusPoint θ₀ j)
    (hz0_norm : ∀ j : V, ‖z 0 j‖ = 1)
    (hz : ∀ t ∈ Set.Icc (-a) a, ∀ j : V, HasDerivWithinAt (z · j)
      (kuramotoComplexVec (interactionMatrix M.toKuramotoGraph) (z t) j) (Set.Icc (-a) a) t) :
    ∃ ϕ : ℝ → V → ℝ, (∀ ℓ ∈ monomialKeptSet M elimIdx, ϕ 0 ℓ = θ₀ ℓ) ∧
      (∀ t ∈ Set.Icc (-a) a, ∀ k ∈ monomialKeptSet M elimIdx, z t k = torusPoint (ϕ t) k) ∧
      (∀ t ∈ Set.Icc (-a) a, ∀ ε, z t (elimIdx ε) = monomialElimTerm M elimIdx θ₀ (ϕ t) ε) ∧
      (∀ t ∈ Set.Icc (-a) a, ∀ η, HasDerivWithinAt (ϕ · (elimIdx η)) 0 (Set.Icc (-a) a) t ∧
        ϕ t (elimIdx η) = ∑ k : V, M.consecMonomialExp η k * θ₀ k) ∧
      (∀ t ∈ Set.Icc (-a) a, ∀ j ∈ M.part.monomialPart ⟨m - 1, by omega⟩, HasDerivWithinAt
        (ϕ · j) (M.monomialPhaseRHS ⟨m - 1, by omega⟩ (ϕ t) j) (Set.Icc (-a) a) t) ∧
      ∀ t ∈ Set.Icc (-a) a, ∀ η : Fin (m - 1), ∀ j ∈ M.part.monomialPart ⟨η.1, by omega⟩,
        j ≠ elimIdx η → HasDerivWithinAt (ϕ · j) (reducedMonomialInitRHS M elimIdx θ₀ (ϕ t) η j)
          (Set.Icc (-a) a) t := by
  let ϑ : V → ℝ := fun j ↦ if j ∈ M.part.monomialUnion then θ₀ j else Complex.arg (z 0 j)
  have hz0_torus : z 0 = torusPoint ϑ := funext fun j ↦ by
    by_cases hj : j ∈ M.part.monomialUnion
    · simp only [hz0_M j hj, torusPoint_apply, ϑ, ite_eq_left_iff.mpr fun h ↦ absurd hj h]
    · have harg := Complex.norm_mul_exp_arg_mul_I (z 0 j)
      rw [hz0_norm j, Complex.ofReal_one, one_mul] at harg
      simp only [torusPoint_apply, ϑ, ite_eq_right_iff.mpr fun h ↦ absurd h hj]
      exact ((congrArg Complex.exp (mul_comm _ _)).trans harg).symm
  obtain ⟨θ, hθ0, htorus, hθ_ode⟩ :=
    exists_kuramotoPhase_of_complex_ivp M.toKuramotoGraph ha hz0_torus hz
  have hθ_M : ∀ t ∈ Set.Icc (-a) a, ∀ τ, ∀ j ∈ M.part.monomialPart τ, HasDerivWithinAt
      (θ · j) (M.monomialPhaseRHS τ (θ t) j) (Set.Icc (-a) a) t := fun t ht τ j hj ↦
    (hθ_ode t ht j).congr_deriv (M.kuramotoPhaseVec_of_mem_monomialPart hj (θ t))
  have hcon_eq (η : Fin (m - 1)) : (∑ k : V, M.consecMonomialExp η k * ϑ k) =
      ∑ k : V, M.consecMonomialExp η k * θ₀ k := Finset.sum_congr rfl fun k _ ↦ by
    by_cases hk : k ∈ M.part.monomialUnion
    · simp only [ϑ, ite_eq_left_iff.mpr fun h ↦ absurd hk h]
    · have hnot (τ : Fin m) : M.monomialExp τ k = 0 := not_ne_iff.mp fun hne ↦
        hk ((M.part.mem_monomialUnion k).mpr ⟨τ, (M.monomialExp_ne_zero_iff τ k).mp hne⟩)
      simp [hnot]
  have hkap_eq : kappaPhaseLag M elimIdx ϑ = kappaPhaseLag M elimIdx θ₀ :=
    funext fun η ↦ by simp only [kappaPhaseLag_apply, hcon_eq]
  obtain ⟨hI, _, hlast, hinit⟩ := M.monomial_phase_reduction_forward helim hfreq ha hθ0 hθ_M
  obtain ⟨hcI, _, _⟩ := M.monomial_complex_reduction_forward helim hfreq ha hθ0 hθ_M
  refine ⟨fun t ↦ monomialCoordMap M elimIdx (θ t), fun ℓ hℓ ↦ ?_, fun t ht k hk ↦ ?_,
    fun t ht ε ↦ by rw [← htorus t ht, (hcI t ht ε).2, monomialElimTerm_apply,
      monomialElimTerm_apply, hkap_eq], fun t ht η ↦ ⟨(hI t ht η).1, (hI t ht η).2.trans
      (hcon_eq η)⟩, hlast hm, fun t ht η j hj hne ↦ (hinit t ht η j hj hne).congr_deriv (by
      simp only [reducedMonomialInitRHS_apply, hkap_eq])⟩
  · have hℓ' := (mem_monomialKeptSet M elimIdx ℓ).mp hℓ
    dsimp only; rw [monomialCoordMap_of_notMem_elimSet M elimIdx (θ 0) hℓ'.2, hθ0]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hℓ'.1 h
  · simp only [← htorus t ht, torusPoint_apply, monomialCoordMap_of_notMem_elimSet M elimIdx
      (θ t) ((mem_monomialKeptSet M elimIdx k).mp hk).2]

/-- Converse Table II reduction for general `1 ≤ m`. -/
theorem ModularKuramotoGraph.table2_reduction_converse {V : Type*} [Fintype V] [DecidableEq V]
    {m c : ℕ} (_hm : 1 ≤ m) (M : ModularKuramotoGraph V m c) {elimIdx : Fin (m - 1) → V}
    (helim : ∀ η, elimIdx η ∈ M.part.monomialPart ⟨η.1, by omega⟩)
    (hfreq : ∀ η : Fin (m - 1), M.monomialFreq ⟨η.1 + 1, by omega⟩ ≠ 0) {w : V → ℂ}
    (hw : ∀ γ, ∀ k ∈ M.part.crossRatioPart γ, ‖w k‖ = 1) {ϕ : ℝ → V → ℝ} {θ₀ : V → ℝ}
    {Z ζ : ℝ → Fin c → ℂ} {z : ℝ → V → ℂ} {a : ℝ} (ha : 0 < a)
    (hz0_M : ∀ j ∈ M.part.monomialUnion, z 0 j = torusPoint θ₀ j)
    (hz0_C : ∀ γ, ∀ k ∈ M.part.crossRatioPart γ, z 0 k = wsMap (Z 0 γ) (ζ 0 γ) (w k))
    (hz0_P : ∀ j ∈ M.part.nonIntegrablePart, ‖z 0 j‖ = 1) (hz : ∀ t ∈ Set.Icc (-a) a, ∀ j : V,
      HasDerivWithinAt (z · j) (kuramotoComplexVec (interactionMatrix M.toKuramotoGraph) (z t) j)
        (Set.Icc (-a) a) t)
    (hϕ0 : ∀ ℓ ∈ monomialKeptSet M elimIdx, ϕ 0 ℓ = θ₀ ℓ) (hZ0 : ∀ γ, ‖Z 0 γ‖ < 1)
    (hζ0 : ∀ γ, ‖ζ 0 γ‖ = 1) (hϕ_last : ∀ t ∈ Set.Icc (-a) a, ∀ j ∈ M.part.monomialPart
      ⟨m - 1, by omega⟩, HasDerivWithinAt (ϕ · j)
      (M.monomialPhaseRHS ⟨m - 1, by omega⟩ (ϕ t) j) (Set.Icc (-a) a) t)
    (hϕ_init : ∀ t ∈ Set.Icc (-a) a, ∀ η : Fin (m - 1), ∀ j ∈ M.part.monomialPart ⟨η.1, by omega⟩,
      j ≠ elimIdx η → HasDerivWithinAt (ϕ · j) (reducedMonomialInitRHS M elimIdx θ₀ (ϕ t) η j)
        (Set.Icc (-a) a) t)
    (hZ : ∀ t ∈ Set.Icc (-a) a, ∀ γ : Fin c,
      let F := reducedCouplingF M elimIdx (elimSet elimIdx) w (Z t) (ζ t)
        (torusPoint (ϕ t)) (monomialElimTerm M elimIdx θ₀ (ϕ t)) (z t) γ;
      HasDerivWithinAt (Z · γ) (F + I * (M.effectiveFreq γ : ℂ) * Z t γ - conj F * Z t γ ^ 2)
        (Set.Icc (-a) a) t)
    (hζ : ∀ t ∈ Set.Icc (-a) a, ∀ γ : Fin c,
      let F := reducedCouplingF M elimIdx (elimSet elimIdx) w (Z t) (ζ t)
        (torusPoint (ϕ t)) (monomialElimTerm M elimIdx θ₀ (ϕ t)) (z t) γ;
      HasDerivWithinAt (ζ · γ)
        ((I * (M.effectiveFreq γ : ℂ) + F * conj (Z t γ) - conj F * Z t γ) * ζ t γ)
        (Set.Icc (-a) a) t) :
    (∀ t ∈ Set.Icc (-a) a, ∀ γ, ‖Z t γ‖ < 1 ∧ ‖ζ t γ‖ = 1) ∧
      (∀ t ∈ Set.Icc (-a) a, ∀ j, ‖z t j‖ = 1) ∧ (∀ t ∈ Set.Icc (-a) a,
        ∀ k ∈ monomialKeptSet M elimIdx, z t k = torusPoint (ϕ t) k) ∧
      (∀ t ∈ Set.Icc (-a) a, ∀ ε, z t (elimIdx ε) = monomialElimTerm M elimIdx θ₀ (ϕ t) ε) ∧
      (∀ t ∈ Set.Icc (-a) a, ∀ γ, ∀ k ∈ M.part.crossRatioPart γ,
        z t k = wsMap (Z t γ) (ζ t γ) (w k)) ∧ ∀ t ∈ Set.Icc (-a) a,
      ∀ j ∈ M.part.nonIntegrablePart,
      let G := reducedCouplingG M elimIdx (elimSet elimIdx) w (Z t) (ζ t)
        (torusPoint (ϕ t)) (monomialElimTerm M elimIdx θ₀ (ϕ t)) (z t) j;
      HasDerivWithinAt (z · j) (G - conj G * z t j ^ 2) (Set.Icc (-a) a) t :=
  table2_converse_core M helim hfreq hw ha hϕ0 hZ0 hζ0 (fun _ ↦ hϕ_last)
    hϕ_init hZ hζ hz0_M hz0_C hz0_P hz

end Papers.arxiv_2607_02617
