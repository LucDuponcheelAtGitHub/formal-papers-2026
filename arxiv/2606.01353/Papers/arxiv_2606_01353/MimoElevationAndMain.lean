module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad NaseriTehrani, MohammadJavad
   Salehi, Antti Tölli, "Low-Subpacketization MIMO Coded Caching with Flexible Stream
   Allocation", arXiv:2606.01353 (v1), https://arxiv.org/abs/2606.01353. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2606_01353.Defs
public import Papers.arxiv_2606_01353.PlacementAndVirtualMiso
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# MIMO Elevation, Virtual Broadcast Decomposition, and Vandermonde Channel Realizations

This module completes Section III of `arXiv:2606.01353v2` by elevating the shared-cache virtual
MISO (V-MISO) delivery scheme to the multi-antenna broadcast channel, proving both sufficiency and
spatial-dimension necessity of intra-group zero-forcing (ZF) beamforming, assembling the complete
constructive `LinearMimoCachingScheme` establishing the main virtual broadcast-channel
decomposition result, and verifying deterministic channel genericity and 36-stream noiseless
recovery on Vandermonde MIMO channels.

## Main declarations

- `Papers.arxiv_2606_01353.elevatedNullingMatrix`, `card_elevatedNullingMatrix_rows`,
  `spatial_nullspace_ineq_iff`, `mem_ker_elevatedNullingMatrix_iff`,
  `beta_le_finrank_ker_elevatedNullingMatrix`:
  Stacked $(\Delta - 1)\beta \times L$ intra-group receive-combined channel matrix
  $\mathbf{H}_{\mathcal{U}_p \setminus \{k\}}$, nullspace characterization, spatial inequality
  equivalence $L - (\Delta - 1)\beta \ge \beta \iff \Delta \beta \le L$, and rank-nullity lower
  bound $\dim_{\mathbb{C}} \ker \mathbf{H}_{\mathcal{U}_p \setminus \{k\}} \ge \beta$.
- `Papers.arxiv_2606_01353.mimoReceiveCombiner`, `groupElevatedChannelMatrix`,
  `mimoZfBeamformer`, `mimoZfBeamformer_desired`, `mimoZfBeamformer_intraGroup_zero`,
  `mimoZfBeamformer_mem_ker`, `zf_spatial_dimension_necessary`:
  Canonical $\beta$-stream receive combiner, Moore-Penrose right-inverse intra-group ZF transmit
  beamformers on generic MIMO channels, exact desired-stream isolation and intra-group nulling,
  and converse spatial-dimension necessity ($\beta \le G$ and $\Delta \beta \le L$).
- `Papers.arxiv_2606_01353.elevatedMimoTransmit`, `subpacketCardEquiv`, `subpacketEquiv`,
  `proposedMimoCachingScheme`, `main_virtual_decomposition`:
  Elevated $\beta$-stream MIMO multicast signal $\mathbf{x}(\mathcal{X}(\mathcal{S}))$, explicit
  subfile-stream subpacketization bijection, constructive `LinearMimoCachingScheme` witness, and
  main virtual decomposition theorem achieving $\mathrm{DoF} = \Omega \times \beta$ at
  subpacketization $\Theta(\Omega, \beta) = \beta \binom{K / (\Omega - t)}{t / (\Omega - t)}$.
- `Papers.arxiv_2606_01353.vandermondeMimoChannel`, `isGenericMimoChannel_vandermonde`,
  `example1_vandermonde_noiseless_recovery`:
  Deterministic Vandermonde $K$-user $G \times L$ MIMO channel family, proof of
  `IsGenericMimoChannel`, and end-to-end noiseless recovery of all $36$ simultaneous streams per
  transmission for $(K, t, L, G, N, \Omega, \beta) = (24, 12, 13, 2, 24, 18, 2)$.

## Source correspondence

- Section III, Elevation to the MIMO channel and linear decodability
  (`Virtual_Decomposition_BC_MIMO.tex:97-120`):
  `elevatedMimoTransmit` (`eq:mimo_lift_tx_n`), `elevatedNullingMatrix` (eq. 10),
  `spatial_nullspace_ineq_iff`, `beta_le_finrank_ker_elevatedNullingMatrix`,
  `mimoReceiveCombiner`, `mimoZfBeamformer`, `zf_spatial_dimension_necessary`.
- Section III, Main virtual decomposition theorem (`Virtual_Decomposition_BC_MIMO.tex:18-38,
  122-140`, `thm:main_virtual`):
  `subpacketCardEquiv`, `subpacketEquiv`, `proposedMimoCachingScheme`,
  `main_virtual_decomposition`.
- Section III, 24-user MIMO elevation example (`Virtual_Decomposition_BC_MIMO.tex:212-232`,
  `exmp1`): `vandermondeMimoChannel`, `isGenericMimoChannel_vandermonde`,
  `example1_vandermonde_noiseless_recovery`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_01353

open scoped BigOperators Matrix

/-! ### Elevated Nulling Matrix and Spatial Dimension Counting -/

/-- Stacked intra-group elevated nulling matrix
$\mathbf{H}_{\mathcal{U}_p \setminus \{k\}} = [\mathbf{U}_{k'}^{\mathrm{H}}
\mathbf{H}_{k'}]_{k' \in \mathcal{U}_p \setminus \{k\}} \in
\mathbb{C}^{((\Delta - 1)\beta) \times L}$ collecting the $\beta \times L$ receive-combined
effective channels of all remaining users in group $\mathcal{U}_p$. -/
noncomputable def elevatedNullingMatrix (K P Δ G L β : ℕ) (hKP : K = Δ * P)
    (U : Fin K → Matrix (Fin G) (Fin β) ℂ) (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (p : Fin P) (k : Fin K) :
    Matrix (((userGroup K P Δ hKP p).erase k) × Fin β) (Fin L) ℂ :=
  fun r l ↦ ((U r.1.1)ᴴ * H r.1.1) r.2 l

lemma elevatedNullingMatrix_def (K P Δ G L β : ℕ) (hKP : K = Δ * P)
    (U : Fin K → Matrix (Fin G) (Fin β) ℂ) (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (p : Fin P) (k : Fin K) :
    elevatedNullingMatrix K P Δ G L β hKP U H p k =
      fun r l ↦ ((U r.1.1)ᴴ * H r.1.1) r.2 l := by
  rfl

@[simp]
lemma elevatedNullingMatrix_apply (K P Δ G L β : ℕ) (hKP : K = Δ * P)
    (U : Fin K → Matrix (Fin G) (Fin β) ℂ) (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (p : Fin P) (k : Fin K) (r : ((userGroup K P Δ hKP p).erase k) × Fin β) (l : Fin L) :
    elevatedNullingMatrix K P Δ G L β hKP U H p k r l = ((U r.1.1)ᴴ * H r.1.1) r.2 l := by
  rfl

/-- For any user $k \in \mathcal{U}_p$, the row index type of `elevatedNullingMatrix` has exact
cardinality $(\Delta - 1)\beta$. -/
theorem card_elevatedNullingMatrix_rows {K P Δ β : ℕ} (hKP : K = Δ * P) {p : Fin P} {k : Fin K}
    (hk : k ∈ userGroup K P Δ hKP p) :
    Fintype.card (((userGroup K P Δ hKP p).erase k) × Fin β) = (Δ - 1) * β := by
  rw [Fintype.card_prod, Fintype.card_coe, card_erase_userGroup hKP hk, Fintype.card_fin]

/-- Equivalence between the nullspace dimension condition $L - (\Delta - 1)\beta \ge \beta$ and
the transmit antenna constraint $\Delta \beta \le L$ when $\Delta \ge 1$. -/
theorem spatial_nullspace_ineq_iff {Δ β L : ℕ} (hΔ : 1 ≤ Δ) :
    (β : ℤ) ≤ (L : ℤ) - ((Δ - 1 : ℕ) : ℤ) * (β : ℤ) ↔ (Δ : ℤ) * (β : ℤ) ≤ (L : ℤ) := by
  rw [Nat.cast_sub hΔ, Nat.cast_one]
  have hring : ((Δ : ℤ) - 1) * (β : ℤ) = (Δ : ℤ) * (β : ℤ) - (β : ℤ) := by ring
  rw [hring]
  omega

/-- A transmit beamforming vector $\mathbf{w} \in \mathbb{C}^L$ lies in the kernel of
`elevatedNullingMatrix` iff it produces zero post-combining output at every other user
$k' \in \mathcal{U}_p \setminus \{k\}$. -/
theorem mem_ker_elevatedNullingMatrix_iff {K P Δ G L β : ℕ} (hKP : K = Δ * P)
    (U : Fin K → Matrix (Fin G) (Fin β) ℂ) (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (p : Fin P) (k : Fin K) (w : Fin L → ℂ) :
    w ∈ LinearMap.ker (elevatedNullingMatrix K P Δ G L β hKP U H p k).mulVecLin ↔
      ∀ k' ∈ (userGroup K P Δ hKP p).erase k, receiveCombine (U k') (H k' *ᵥ w) = 0 := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  constructor
  · intro hw k' hk'
    ext q
    have hq := hw (⟨k', hk'⟩, q)
    have hmul : (((U k')ᴴ * H k') *ᵥ w) q =
        (elevatedNullingMatrix K P Δ G L β hKP U H p k *ᵥ w) (⟨k', hk'⟩, q) := by
      rfl
    rw [receiveCombine_def, Matrix.mulVec_mulVec, hmul, hq]
    rfl
  · intro hw ⟨⟨k', hk'⟩, q⟩
    have hq := congrFun (hw k' hk') q
    rw [receiveCombine_def, Matrix.mulVec_mulVec] at hq
    exact hq

/-- Rank-nullity spatial dimension bound: for any $k \in \mathcal{U}_p$ under $\Delta \beta \le L$,
the nullspace of `elevatedNullingMatrix` over $\mathbb{C}$ has dimension at least $\beta$. -/
theorem beta_le_finrank_ker_elevatedNullingMatrix {K P Δ G L β : ℕ} (hKP : K = Δ * P)
    (U : Fin K → Matrix (Fin G) (Fin β) ℂ) (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    {p : Fin P} {k : Fin K} (hk : k ∈ userGroup K P Δ hKP p) (hΔβ : Δ * β ≤ L) :
    β ≤ Module.finrank ℂ
      (LinearMap.ker (elevatedNullingMatrix K P Δ G L β hKP U H p k).mulVecLin) := by
  set M := (elevatedNullingMatrix K P Δ G L β hKP U H p k).mulVecLin
  have hΔ : 1 ≤ Δ := by
    rw [← card_userGroup K P Δ hKP p]
    exact Finset.card_pos.mpr ⟨k, hk⟩
  have hdim : Module.finrank ℂ (LinearMap.range M) + Module.finrank ℂ (LinearMap.ker M) = L := by
    simpa using LinearMap.finrank_range_add_finrank_ker M
  have hrange : Module.finrank ℂ (LinearMap.range M) ≤ (Δ - 1) * β := by
    calc
      Module.finrank ℂ (LinearMap.range M)
          ≤ Module.finrank ℂ ((((userGroup K P Δ hKP p).erase k) × Fin β) → ℂ) :=
        Submodule.finrank_le (LinearMap.range M)
      _ = (Δ - 1) * β := by
        rw [Module.finrank_pi, card_elevatedNullingMatrix_rows hKP hk]
  have hsum : (Δ - 1) * β + β = Δ * β := by
    calc
      (Δ - 1) * β + β = (Δ - 1 + 1) * β := by ring
      _ = Δ * β := by rw [Nat.sub_add_cancel hΔ]
  omega

/-! ### Constructive MIMO ZF Receive Combiners, Beamformers, and Spatial Necessity -/

/-- Canonical $\beta$-stream receive combiner $\mathbf{U} \in \mathbb{C}^{G \times \beta}$
selecting the first $\beta$ receive antennas when $\beta \le G$. -/
def mimoReceiveCombiner {G β : ℕ} (hβG : β ≤ G) : Matrix (Fin G) (Fin β) ℂ :=
  fun g q ↦ if g = Fin.castLE hβG q then 1 else 0

lemma mimoReceiveCombiner_def {G β : ℕ} (hβG : β ≤ G) :
    mimoReceiveCombiner hβG = fun g q ↦ if g = Fin.castLE hβG q then 1 else 0 := by
  rfl

@[simp]
lemma mimoReceiveCombiner_apply {G β : ℕ} (hβG : β ≤ G) (g : Fin G) (q : Fin β) :
    mimoReceiveCombiner hβG g q = if g = Fin.castLE hβG q then 1 else 0 := by
  rfl

/-- Entrywise characterization of `mimoReceiveCombiner` in terms of underlying natural-number
antenna indices. -/
theorem mimoReceiveCombiner_eq_ite_val {G β : ℕ} (hβG : β ≤ G) (g : Fin G) (q : Fin β) :
    mimoReceiveCombiner hβG g q = if g.1 = q.1 then 1 else 0 := by
  rw [mimoReceiveCombiner_apply]
  by_cases hg : g = Fin.castLE hβG q
  · subst hg
    simp
  · have hval : g.1 ≠ q.1 := fun h ↦ hg (Fin.ext h)
    simp [hg, hval]

/-- Applying `receiveCombine (mimoReceiveCombiner hβG)` extracts the first $\beta$ entries
`y (Fin.castLE hβG q)` of a $G$-antenna received vector `y`. -/
@[simp]
theorem receiveCombine_mimoReceiveCombiner {G β : ℕ} (hβG : β ≤ G)
    (y : Fin G → ℂ) (q : Fin β) :
    receiveCombine (mimoReceiveCombiner hβG) y q = y (Fin.castLE hβG q) := by
  rw [receiveCombine_def]
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mimoReceiveCombiner_apply]
  have hcongr :
      ∀ g : Fin G,
        star (if g = Fin.castLE hβG q then (1 : ℂ) else 0) * y g =
          if g = Fin.castLE hβG q then y g else 0 := by
    intro g
    by_cases hg : g = Fin.castLE hβG q <;> simp [hg]
  rw [Finset.sum_congr rfl fun g _ ↦ hcongr g, Finset.sum_ite_eq']
  simp

/-- Left-multiplying a $G \times L$ channel matrix `M` by `(mimoReceiveCombiner hβG)ᴴ` extracts
its first $\beta$ antenna rows. -/
@[simp]
theorem conjTranspose_mimoReceiveCombiner_mul {G β L : ℕ} (hβG : β ≤ G)
    (M : Matrix (Fin G) (Fin L) ℂ) (q : Fin β) (l : Fin L) :
    ((mimoReceiveCombiner hβG)ᴴ * M) q l = M (Fin.castLE hβG q) l := by
  rw [← receiveCombine_mimoReceiveCombiner hβG (fun g ↦ M g l) q, receiveCombine_def]
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]

/-- Stacked $(\Delta \beta) \times L$ effective channel matrix of group $\mathcal{U}_p$ after
applying `mimoReceiveCombiner hβG` at each of its $\Delta$ users. -/
def groupElevatedChannelMatrix (K P Δ G L β : ℕ) (hKP : K = Δ * P) (hβG : β ≤ G)
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (p : Fin P) :
    Matrix (Fin Δ × Fin β) (Fin L) ℂ :=
  fun r l ↦ H (userGroupIndex K P Δ hKP p r.1) (Fin.castLE hβG r.2) l

lemma groupElevatedChannelMatrix_def (K P Δ G L β : ℕ) (hKP : K = Δ * P) (hβG : β ≤ G)
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (p : Fin P) :
    groupElevatedChannelMatrix K P Δ G L β hKP hβG H p =
      fun r l ↦ H (userGroupIndex K P Δ hKP p r.1) (Fin.castLE hβG r.2) l := by
  rfl

@[simp]
lemma groupElevatedChannelMatrix_apply (K P Δ G L β : ℕ) (hKP : K = Δ * P) (hβG : β ≤ G)
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (p : Fin P) (r : Fin Δ × Fin β) (l : Fin L) :
    groupElevatedChannelMatrix K P Δ G L β hKP hβG H p r l =
      H (userGroupIndex K P Δ hKP p r.1) (Fin.castLE hβG r.2) l := by
  rfl

private lemma isUnit_det_mul_conjTranspose_of_row_linearIndependent {ι : Type*} [Fintype ι]
    [DecidableEq ι] {L : ℕ} {A : Matrix ι (Fin L) ℂ}
    (hlin : LinearIndependent ℂ (fun i : ι ↦ fun l : Fin L ↦ A i l)) :
    IsUnit (A * Aᴴ).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  let d : ι → ℂ := u - v
  have hd_zero : (A * Aᴴ) *ᵥ d = 0 := by
    simp [d, Matrix.mulVec_sub, huv]
  let w : Fin L → ℂ := Aᴴ *ᵥ d
  have hAw : A *ᵥ w = 0 := by
    simpa [w, Matrix.mulVec_mulVec] using hd_zero
  have hsum_zero : ∑ l : Fin L, star (w l) * w l = 0 := by
    have hterm : ∀ l : Fin L, star (w l) * w l = ∑ i : ι, star (d i) * (A i l * w l) := by
      intro l
      simp only [w, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul',
        star_star, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hinner : ∀ i : ι, ∑ l : Fin L, star (d i) * (A i l * w l) = star (d i) * (A *ᵥ w) i := by
      intro i
      rw [← Finset.mul_sum]
      rfl
    simp_rw [hinner, hAw, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  have hw_zero : ∀ l : Fin L, w l = 0 := by
    have h1 : (∑ l : Fin L, star (w l) * w l).re = 0 := by
      rw [hsum_zero]
      rfl
    rw [Complex.re_sum] at h1
    have hsq_eq :
        ∀ l : Fin L, (star (w l) * w l).re = (w l).re * (w l).re + (w l).im * (w l).im := by
      intro l
      simp [Complex.mul_re]
    simp_rw [hsq_eq] at h1
    intro l
    have hnonneg : ∀ l' ∈ (Finset.univ : Finset (Fin L)),
        0 ≤ (w l').re * (w l').re + (w l').im * (w l').im := fun l' _ ↦
      add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    have hl := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h1 l (Finset.mem_univ l)
    have hre0 : (w l).re = 0 := by nlinarith [mul_self_nonneg (w l).re, mul_self_nonneg (w l).im]
    have him0 : (w l).im = 0 := by nlinarith [mul_self_nonneg (w l).re, mul_self_nonneg (w l).im]
    exact Complex.ext hre0 him0
  have hlin_comb : ∑ i : ι, star (d i) • (fun l : Fin L ↦ A i l) = 0 := by
    ext l
    have hwl : w l = 0 := hw_zero l
    have hstar : star (w l) = 0 := by simp [hwl]
    simpa [w, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm] using hstar
  have hd_star := Fintype.linearIndependent_iff.mp hlin (fun i ↦ star (d i)) hlin_comb
  ext i
  have hdi : d i = 0 := star_eq_zero.mp (hd_star i)
  exact sub_eq_zero.mp hdi

/-- On any generic MIMO channel with $\Delta \beta \le L$, the Hermitian Gram matrix
$A A^{\mathrm{H}}$ of `groupElevatedChannelMatrix` has invertible determinant over $\mathbb{C}$. -/
theorem isUnit_det_groupElevatedGram {K P Δ G L β : ℕ} (hKP : K = Δ * P) (hβG : β ≤ G)
    (hΔβ : Δ * β ≤ L) {H : Fin K → Matrix (Fin G) (Fin L) ℂ}
    (hH : IsGenericMimoChannel G L H) (p : Fin P) :
    let A := groupElevatedChannelMatrix K P Δ G L β hKP hβG H p
    IsUnit (A * Aᴴ).det := by
  intro A
  rw [isGenericMimoChannel_def] at hH
  let r : Fin (Δ * β) ↪ Fin K × Fin G :=
    ⟨fun i ↦
      (userGroupIndex K P Δ hKP p (finProdFinEquiv.symm i).1,
       Fin.castLE hβG (finProdFinEquiv.symm i).2),
     by
       intro i₁ i₂ h
       have h1 : (finProdFinEquiv.symm i₁).1 = (finProdFinEquiv.symm i₂).1 :=
         userGroupIndex_injective_right hKP p (congrArg Prod.fst h)
       have h2 : (finProdFinEquiv.symm i₁).2 = (finProdFinEquiv.symm i₂).2 :=
         Fin.castLE_injective hβG (congrArg Prod.snd h)
       exact finProdFinEquiv.symm.injective (Prod.ext h1 h2)⟩
  have hlin_fin := hH (Δ * β) hΔβ r
  have hlin_prod : LinearIndependent ℂ (fun x : Fin Δ × Fin β ↦ fun l : Fin L ↦ A x l) := by
    have hcomp := hlin_fin.comp finProdFinEquiv finProdFinEquiv.injective
    have heq :
        ((fun i : Fin (Δ * β) ↦ fun l : Fin L ↦ H (r i).1 (r i).2 l) ∘ finProdFinEquiv) =
          fun x : Fin Δ × Fin β ↦ fun l : Fin L ↦ A x l := by
      ext x l
      change H (userGroupIndex K P Δ hKP p (finProdFinEquiv.symm (finProdFinEquiv x)).1)
        (Fin.castLE hβG (finProdFinEquiv.symm (finProdFinEquiv x)).2) l =
        H (userGroupIndex K P Δ hKP p x.1) (Fin.castLE hβG x.2) l
      rw [Equiv.symm_apply_apply]
    rwa [heq] at hcomp
  exact isUnit_det_mul_conjTranspose_of_row_linearIndependent hlin_prod

/-- Constructive Moore-Penrose right-inverse ZF transmit beamformer
$\mathbf{w}_{\mathcal{U}_p \setminus \{k\}}^{(q)} \in \mathbb{C}^L$ associated with stream $q$ of
user $k$ in group $\mathcal{U}_p$. -/
noncomputable def mimoZfBeamformer {K P Δ G L β : ℕ} (hKP : K = Δ * P) (hβG : β ≤ G)
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (p : Fin P) (k : Fin K) (q : Fin β) : Fin L → ℂ :=
  let A := groupElevatedChannelMatrix K P Δ G L β hKP hβG H p
  (Aᴴ * (A * Aᴴ)⁻¹) *ᵥ Pi.single (((userGroupEquiv K P Δ hKP).symm k).2, q) 1

lemma mimoZfBeamformer_def {K P Δ G L β : ℕ} (hKP : K = Δ * P) (hβG : β ≤ G)
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (p : Fin P) (k : Fin K) (q : Fin β) :
    mimoZfBeamformer hKP hβG H p k q =
      let A := groupElevatedChannelMatrix K P Δ G L β hKP hβG H p
      (Aᴴ * (A * Aᴴ)⁻¹) *ᵥ Pi.single (((userGroupEquiv K P Δ hKP).symm k).2, q) 1 := by
  rfl

private lemma userGroupIndex_equiv_snd {K P Δ : ℕ} (hKP : K = Δ * P) {p : Fin P} {k : Fin K}
    (hk : k ∈ userGroup K P Δ hKP p) :
    userGroupIndex K P Δ hKP p ((userGroupEquiv K P Δ hKP).symm k).2 = k := by
  have hP : 1 ≤ P := Nat.succ_le_of_lt (Nat.zero_lt_of_lt p.isLt)
  have hfst : ((userGroupEquiv K P Δ hKP).symm k).1 = p := by
    rw [userGroupEquiv_symm_fst hKP hP k, (mem_userGroup_iff hKP hP).mp hk]
  have h := (userGroupEquiv K P Δ hKP).apply_symm_apply k
  rw [userGroupEquiv_apply, hfst] at h
  exact h

/-- Post-combining response at any intra-group user $k' \in \mathcal{U}_p$ and stream $q'$ to
`mimoZfBeamformer hKP hβG H p k q` on a generic MIMO channel with $\Delta \beta \le L$. -/
theorem mimoZfBeamformer_response {K P Δ G L β : ℕ} (hKP : K = Δ * P) (hβG : β ≤ G)
    (hΔβ : Δ * β ≤ L) {H : Fin K → Matrix (Fin G) (Fin L) ℂ} (hH : IsGenericMimoChannel G L H)
    {p : Fin P} {k k' : Fin K} (hk : k ∈ userGroup K P Δ hKP p)
    (hk' : k' ∈ userGroup K P Δ hKP p) (q q' : Fin β) :
    receiveCombine (mimoReceiveCombiner hβG) (H k' *ᵥ mimoZfBeamformer hKP hβG H p k q) q' =
      if k' = k ∧ q' = q then 1 else 0 := by
  set A := groupElevatedChannelMatrix K P Δ G L β hKP hβG H p
  set ℓ := ((userGroupEquiv K P Δ hKP).symm k).2
  set ℓ' := ((userGroupEquiv K P Δ hKP).symm k').2
  have hk_eq : userGroupIndex K P Δ hKP p ℓ = k := userGroupIndex_equiv_snd hKP hk
  have hk'_eq : userGroupIndex K P Δ hKP p ℓ' = k' := userGroupIndex_equiv_snd hKP hk'
  have hunit : IsUnit (A * Aᴴ).det := isUnit_det_groupElevatedGram hKP hβG hΔβ hH p
  have hmul : A * (Aᴴ * (A * Aᴴ)⁻¹) = 1 := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv (A * Aᴴ) hunit]
  have hrow :
      receiveCombine (mimoReceiveCombiner hβG) (H k' *ᵥ mimoZfBeamformer hKP hβG H p k q) q' =
        (A *ᵥ ((Aᴴ * (A * Aᴴ)⁻¹) *ᵥ Pi.single (ℓ, q) (1 : ℂ))) (ℓ', q') := by
    rw [receiveCombine_mimoReceiveCombiner, ← hk'_eq, mimoZfBeamformer_def]
    rfl
  rw [hrow, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  by_cases hkk' : k' = k
  · subst hkk'
    by_cases hqq' : q' = q
    · subst hqq'
      simp [ℓ, ℓ']
    · have hne : (ℓ', q') ≠ (ℓ, q) := fun h ↦ hqq' (congrArg Prod.snd h)
      simp [hne, hqq']
  · have hℓ : ℓ' ≠ ℓ := by
      intro heq
      apply hkk'
      rw [← hk'_eq, ← hk_eq, heq]
    have hne : (ℓ', q') ≠ (ℓ, q) := fun h ↦ hℓ (congrArg Prod.fst h)
    simp [hne, hkk']

/-- Desired-stream isolation: on a generic MIMO channel with $\beta \le G$ and $\Delta \beta \le L$,
`mimoZfBeamformer` delivers standard basis stream `Pi.single q 1` to target user $k \in
\mathcal{U}_p$. -/
theorem mimoZfBeamformer_desired {K P Δ G L β : ℕ} (hKP : K = Δ * P) (hβG : β ≤ G)
    (hΔβ : Δ * β ≤ L) {H : Fin K → Matrix (Fin G) (Fin L) ℂ} (hH : IsGenericMimoChannel G L H)
    {p : Fin P} {k : Fin K} (hk : k ∈ userGroup K P Δ hKP p) (q : Fin β) :
    receiveCombine (mimoReceiveCombiner hβG) (H k *ᵥ mimoZfBeamformer hKP hβG H p k q) =
      Pi.single q 1 := by
  ext q'
  rw [mimoZfBeamformer_response hKP hβG hΔβ hH hk hk q q']
  by_cases hqq' : q' = q
  · subst hqq'
    simp
  · simp [hqq']

/-- Intra-group zero-forcing: for distinct users $k, k' \in \mathcal{U}_p$ with $k' \ne k$,
`mimoZfBeamformer` produces zero post-combining interference across all $\beta$ streams at user
$k'$. -/
theorem mimoZfBeamformer_intraGroup_zero {K P Δ G L β : ℕ} (hKP : K = Δ * P) (hβG : β ≤ G)
    (hΔβ : Δ * β ≤ L) {H : Fin K → Matrix (Fin G) (Fin L) ℂ} (hH : IsGenericMimoChannel G L H)
    {p : Fin P} {k k' : Fin K} (hk : k ∈ userGroup K P Δ hKP p)
    (hk' : k' ∈ userGroup K P Δ hKP p) (hne : k' ≠ k) (q : Fin β) :
    receiveCombine (mimoReceiveCombiner hβG) (H k' *ᵥ mimoZfBeamformer hKP hβG H p k q) = 0 := by
  ext q'
  simpa [hne] using mimoZfBeamformer_response hKP hβG hΔβ hH hk hk' q q'

/-- Kernel membership: on a generic MIMO channel with $\beta \le G$ and $\Delta \beta \le L$, every
stream beamformer `mimoZfBeamformer` lies in the nullspace of `elevatedNullingMatrix`. -/
theorem mimoZfBeamformer_mem_ker {K P Δ G L β : ℕ} (hKP : K = Δ * P) (hβG : β ≤ G)
    (hΔβ : Δ * β ≤ L) {H : Fin K → Matrix (Fin G) (Fin L) ℂ} (hH : IsGenericMimoChannel G L H)
    {p : Fin P} {k : Fin K} (hk : k ∈ userGroup K P Δ hKP p) (q : Fin β) :
    mimoZfBeamformer hKP hβG H p k q ∈
      LinearMap.ker (elevatedNullingMatrix K P Δ G L β hKP
        (fun _ ↦ mimoReceiveCombiner hβG) H p k).mulVecLin := by
  rw [mem_ker_elevatedNullingMatrix_iff]
  intro k' hk'
  rcases Finset.mem_erase.mp hk' with ⟨hne, hk'_mem⟩
  exact mimoZfBeamformer_intraGroup_zero hKP hβG hΔβ hH hk hk'_mem hne q

private lemma card_le_of_mul_eq_one {α γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype γ] (A : Matrix α γ ℂ) (B : Matrix γ α ℂ) (hAB : A * B = 1) :
    Fintype.card α ≤ Fintype.card γ := by
  have hinj : Function.Injective B.mulVecLin := by
    intro u v huv
    have h1 : (A * B) *ᵥ u = (A * B) *ᵥ v := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact congrArg (A *ᵥ ·) huv
    simpa [hAB] using h1
  simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hinj

/-- Converse spatial-dimension necessity for intra-group MIMO zero-forcing: if a group
$\mathcal{U}_p$ of $\Delta \ge 1$ users admits receive combiners $\mathbf{U}_k \in
\mathbb{C}^{G \times \beta}$ and transmit precoders $\mathbf{W}_k \in \mathbb{C}^{L \times \beta}$
satisfying $\mathbf{U}_k^{\mathrm{H}} \mathbf{H}_k \mathbf{W}_k = \mathbf{I}_\beta$ and
$\mathbf{U}_{k'}^{\mathrm{H}} \mathbf{H}_{k'} \mathbf{W}_k = \mathbf{0}$ for all $k' \ne k$ in
$\mathcal{U}_p$, then necessarily $\beta \le G$ and $\Delta \beta \le L$. -/
theorem zf_spatial_dimension_necessary {K P Δ G L β : ℕ} (hKP : K = Δ * P) (hΔ : 1 ≤ Δ)
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (U : Fin K → Matrix (Fin G) (Fin β) ℂ)
    (W : Fin K → Matrix (Fin L) (Fin β) ℂ) (p : Fin P)
    (hdes : ∀ k ∈ userGroup K P Δ hKP p, (U k)ᴴ * H k * W k = 1)
    (hnul : ∀ k ∈ userGroup K P Δ hKP p, ∀ k' ∈ userGroup K P Δ hKP p,
      k' ≠ k → (U k')ᴴ * H k' * W k = 0) :
    β ≤ G ∧ Δ * β ≤ L := by
  refine ⟨?_, ?_⟩
  · let k₀ := userGroupIndex K P Δ hKP p ⟨0, hΔ⟩
    have hk₀ : k₀ ∈ userGroup K P Δ hKP p := userGroupIndex_mem_userGroup hKP p ⟨0, hΔ⟩
    have hmul : (U k₀)ᴴ * (H k₀ * W k₀) = 1 := by
      rw [← Matrix.mul_assoc, hdes k₀ hk₀]
    simpa using card_le_of_mul_eq_one ((U k₀)ᴴ) (H k₀ * W k₀) hmul
  · let A : Matrix (Fin Δ × Fin β) (Fin L) ℂ :=
      fun r l ↦ ((U (userGroupIndex K P Δ hKP p r.1))ᴴ * H (userGroupIndex K P Δ hKP p r.1)) r.2 l
    let B : Matrix (Fin L) (Fin Δ × Fin β) ℂ :=
      fun l c ↦ W (userGroupIndex K P Δ hKP p c.1) l c.2
    have hAB : A * B = 1 := by
      ext ⟨ℓ₁, q₁⟩ ⟨ℓ₂, q₂⟩
      let k₁ := userGroupIndex K P Δ hKP p ℓ₁
      let k₂ := userGroupIndex K P Δ hKP p ℓ₂
      have hk₁ : k₁ ∈ userGroup K P Δ hKP p := userGroupIndex_mem_userGroup hKP p ℓ₁
      have hk₂ : k₂ ∈ userGroup K P Δ hKP p := userGroupIndex_mem_userGroup hKP p ℓ₂
      have hentry : (A * B) (ℓ₁, q₁) (ℓ₂, q₂) = ((U k₁)ᴴ * H k₁ * W k₂) q₁ q₂ := by
        rfl
      rw [hentry]
      by_cases hℓ : ℓ₁ = ℓ₂
      · subst hℓ
        have hk : k₁ = k₂ := rfl
        rw [← hk, hdes k₁ hk₁]
        by_cases hq : q₁ = q₂ <;> simp [Matrix.one_apply, hq]
      · have hne : k₁ ≠ k₂ := fun h ↦ hℓ (userGroupIndex_injective_right hKP p h)
        have hrc : (ℓ₁, q₁) ≠ (ℓ₂, q₂) := fun h ↦ hℓ (congrArg Prod.fst h)
        rw [hnul k₂ hk₂ k₁ hk₁ hne, Matrix.one_apply_ne hrc]
        rfl
    simpa [Fintype.card_prod] using card_le_of_mul_eq_one A B hAB

/-! ### Elevated MIMO Transmission and Main Virtual Decomposition Theorem -/

/-- Elevated $\beta$-stream MIMO multicast transmit vector
$\mathbf{x}(\mathcal{X}(\mathcal{S})) = \sum_{p \in \mathcal{S}} \sum_{k \in \mathcal{U}_p}
\sum_{q \in \mathrm{Fin}\,\beta} W_{d_k}^{\mathcal{S} \setminus \{p\}, (q)}
\mathbf{w}_{\mathcal{U}_p \setminus \{k\}}^{(q)} \in \mathbb{C}^L$. -/
noncomputable def elevatedMimoTransmit (K P Δ : ℕ) {G L N β : ℕ} (hKP : K = Δ * P)
    (hβG : β ≤ G) (S : Finset (Fin P)) (d : Fin K → Fin N)
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (W : Fin N → Finset (Fin P) → Fin β → ℂ) : Fin L → ℂ :=
  ∑ p ∈ S, ∑ k ∈ userGroup K P Δ hKP p, ∑ q : Fin β,
    W (d k) (S.erase p) q • mimoZfBeamformer hKP hβG H p k q

lemma elevatedMimoTransmit_def (K P Δ : ℕ) {G L N β : ℕ} (hKP : K = Δ * P)
    (hβG : β ≤ G) (S : Finset (Fin P)) (d : Fin K → Fin N)
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (W : Fin N → Finset (Fin P) → Fin β → ℂ) :
    elevatedMimoTransmit K P Δ hKP hβG S d H W =
      ∑ p ∈ S, ∑ k ∈ userGroup K P Δ hKP p, ∑ q : Fin β,
        W (d k) (S.erase p) q • mimoZfBeamformer hKP hβG H p k q := by
  rfl

private lemma receiveCombine_mulVec_sum {G L β : ℕ} {ι : Type*}
    (U : Matrix (Fin G) (Fin β) ℂ) (M : Matrix (Fin G) (Fin L) ℂ)
    (s : Finset ι) (f : ι → Fin L → ℂ) (q : Fin β) :
    receiveCombine U (M *ᵥ ∑ a ∈ s, f a) q =
      ∑ a ∈ s, receiveCombine U (M *ᵥ f a) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Matrix.mulVec_add, receiveCombine_add, Pi.add_apply, ih,
        Finset.sum_insert ha]

private lemma receiveCombine_smul {G β : ℕ} (U : Matrix (Fin G) (Fin β) ℂ)
    (c : ℂ) (y : Fin G → ℂ) (q : Fin β) :
    receiveCombine U (c • y) q = c * receiveCombine U y q := by
  rw [receiveCombine_def, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, ← receiveCombine_def]

/-- Exact noiseless post-combining decomposition of `elevatedMimoTransmit` at active user
$k \in \mathcal{U}_p$ ($p \in \mathcal{S}$) into desired stream symbol
$W_{d_k}^{\mathcal{S} \setminus \{p\}, (q_0)}$ plus cached inter-group interference from
$p' \in \mathcal{S} \setminus \{p\}$. -/
theorem elevatedMimo_received_decomposition {K P Δ G L N β : ℕ} (hKP : K = Δ * P)
    (hβG : β ≤ G) (hΔβ : Δ * β ≤ L) {H : Fin K → Matrix (Fin G) (Fin L) ℂ}
    (hH : IsGenericMimoChannel G L H) {S : Finset (Fin P)} {p : Fin P} (hp : p ∈ S)
    {k : Fin K} (hk : k ∈ userGroup K P Δ hKP p) (d : Fin K → Fin N)
    (W : Fin N → Finset (Fin P) → Fin β → ℂ) (q₀ : Fin β) :
    receiveCombine (mimoReceiveCombiner hβG)
        (H k *ᵥ elevatedMimoTransmit K P Δ hKP hβG S d H W) q₀ =
      W (d k) (S.erase p) q₀ +
        ∑ p' ∈ S.erase p, ∑ k' ∈ userGroup K P Δ hKP p', ∑ q : Fin β,
          W (d k') (S.erase p') q *
            receiveCombine (mimoReceiveCombiner hβG)
              (H k *ᵥ mimoZfBeamformer hKP hβG H p' k' q) q₀ := by
  rw [elevatedMimoTransmit_def, receiveCombine_mulVec_sum, ← Finset.add_sum_erase S _ hp]
  congr 1
  · rw [receiveCombine_mulVec_sum]
    have hintra :
        ∀ k' ∈ userGroup K P Δ hKP p,
          receiveCombine (mimoReceiveCombiner hβG)
              (H k *ᵥ ∑ q : Fin β,
                W (d k') (S.erase p) q • mimoZfBeamformer hKP hβG H p k' q) q₀ =
            if k = k' then W (d k) (S.erase p) q₀ else 0 := by
      intro k' hk'
      rw [receiveCombine_mulVec_sum]
      have hq_term :
          ∀ q ∈ (Finset.univ : Finset (Fin β)),
            receiveCombine (mimoReceiveCombiner hβG)
                (H k *ᵥ (W (d k') (S.erase p) q • mimoZfBeamformer hKP hβG H p k' q)) q₀ =
              if q₀ = q then (if k = k' then W (d k) (S.erase p) q₀ else 0) else 0 := by
        intro q _
        rw [Matrix.mulVec_smul, receiveCombine_smul,
          mimoZfBeamformer_response hKP hβG hΔβ hH hk' hk q q₀]
        by_cases hkk' : k = k' <;> by_cases hqq : q₀ = q
        · subst hkk'; subst hqq; simp
        · simp [hkk', hqq]
        · simp [hkk', hqq]
        · simp [hkk', hqq]
      rw [Finset.sum_congr rfl hq_term, Finset.sum_ite_eq]
      simp
    rw [Finset.sum_congr rfl hintra, Finset.sum_ite_eq]
    simp [hk]
  · refine Finset.sum_congr rfl fun p' _ ↦ ?_
    rw [receiveCombine_mulVec_sum]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [receiveCombine_mulVec_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Matrix.mulVec_smul, receiveCombine_smul]

/-- Explicit equivalence between `(subfile index, stream)` pairs in
`Fin (cacheSubfileSets (K / (Ω - t)) (t / (Ω - t))).card × Fin β` and flat subpacket indices in
`Fin (proposedSubpacketization K t Ω β)`. -/
def subpacketCardEquiv (K t Ω β : ℕ) :
    Fin (cacheSubfileSets (K / (Ω - t)) (t / (Ω - t))).card × Fin β ≃
      Fin (proposedSubpacketization K t Ω β) :=
  (Equiv.prodComm _ _).trans
    (finProdFinEquiv.trans
      (finCongr (by rw [card_cacheSubfileSets, proposedSubpacketization_def])))

lemma subpacketCardEquiv_def (K t Ω β : ℕ) :
    subpacketCardEquiv K t Ω β =
      (Equiv.prodComm _ _).trans
        (finProdFinEquiv.trans
          (finCongr (by rw [card_cacheSubfileSets, proposedSubpacketization_def]))) := by
  rfl

/-- Canonical bijection labeling flat subpackets in `Fin (proposedSubpacketization K t Ω β)` by
pairs $(\mathcal{T}, q) \in \mathsf{T} \times \mathrm{Fin}\,\beta$. -/
noncomputable def subpacketEquiv (K t Ω β : ℕ) :
    (cacheSubfileSets (K / (Ω - t)) (t / (Ω - t))) × Fin β ≃
      Fin (proposedSubpacketization K t Ω β) :=
  ((Finset.equivFin (cacheSubfileSets (K / (Ω - t)) (t / (Ω - t)))).prodCongr
    (Equiv.refl (Fin β))).trans (subpacketCardEquiv K t Ω β)

lemma subpacketEquiv_def (K t Ω β : ℕ) :
    subpacketEquiv K t Ω β =
      ((Finset.equivFin (cacheSubfileSets (K / (Ω - t)) (t / (Ω - t)))).prodCongr
        (Equiv.refl (Fin β))).trans (subpacketCardEquiv K t Ω β) := by
  rfl

/-- Every pair `(n, T)` cached in `userCachedSubfiles` has subfile label `T` belonging to
`cacheSubfileSets P s`. -/
theorem subfile_mem_of_mem_userCachedSubfiles {K P s N : ℕ} (hP : 1 ≤ P)
    {k : Fin K} {c : Fin N × Finset (Fin P)} (hc : c ∈ userCachedSubfiles hP s N k) :
    c.2 ∈ cacheSubfileSets P s := by
  rw [userCachedSubfiles_def, mem_groupCachedSubfiles_iff] at hc
  exact hc.1

/-- Elevated cache placement assigning each user $k \in \mathrm{Fin}\,K$ all $\beta$ subpackets of
every subfile cached in `userCachedSubfiles`. -/
noncomputable def elevatedCachedSubpackets {K t Ω : ℕ} (hP : 1 ≤ K / (Ω - t)) (N β : ℕ)
    (k : Fin K) : Finset (Fin N × Fin (proposedSubpacketization K t Ω β)) :=
  ((userCachedSubfiles hP (t / (Ω - t)) N k).attach ×ˢ (Finset.univ : Finset (Fin β))).image
    fun x ↦
      (x.1.1.1,
       subpacketEquiv K t Ω β (⟨x.1.1.2, subfile_mem_of_mem_userCachedSubfiles hP x.1.2⟩, x.2))

lemma elevatedCachedSubpackets_def {K t Ω : ℕ} (hP : 1 ≤ K / (Ω - t)) (N β : ℕ) (k : Fin K) :
    elevatedCachedSubpackets hP N β k =
      ((userCachedSubfiles hP (t / (Ω - t)) N k).attach ×ˢ (Finset.univ : Finset (Fin β))).image
        fun x ↦
          (x.1.1.1,
           subpacketEquiv K t Ω β
             (⟨x.1.1.2, subfile_mem_of_mem_userCachedSubfiles hP x.1.2⟩, x.2)) := by
  rfl

@[simp]
theorem mem_elevatedCachedSubpackets_iff {K t Ω : ℕ} (hP : 1 ≤ K / (Ω - t)) {N β : ℕ}
    {k : Fin K} {x : Fin N × Fin (proposedSubpacketization K t Ω β)} :
    x ∈ elevatedCachedSubpackets hP N β k ↔
      (x.1, ((subpacketEquiv K t Ω β).symm x.2).1.1) ∈
        userCachedSubfiles hP (t / (Ω - t)) N k := by
  rw [elevatedCachedSubpackets_def, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨⟨n, T⟩, hmem⟩, q⟩, _, hpair⟩
    rcases Prod.mk.inj hpair with ⟨rfl, hθ⟩
    rw [← hθ, Equiv.symm_apply_apply]
    exact hmem
  · intro hmem
    refine ⟨(⟨(x.1, ((subpacketEquiv K t Ω β).symm x.2).1.1), hmem⟩,
      ((subpacketEquiv K t Ω β).symm x.2).2), by simp, ?_⟩
    ext
    · rfl
    · simp only
      have hpair :
          (⟨((subpacketEquiv K t Ω β).symm x.2).1.1,
            ((subpacketEquiv K t Ω β).symm x.2).1.2⟩,
           ((subpacketEquiv K t Ω β).symm x.2).2) =
            (subpacketEquiv K t Ω β).symm x.2 := by
        ext <;> rfl
      rw [hpair, Equiv.apply_symm_apply]

/-- Each user's elevated subpacket cache contains exactly $\beta |\mathcal{C}_k|$ subpackets. -/
theorem card_elevatedCachedSubpackets {K t Ω : ℕ} (hP : 1 ≤ K / (Ω - t)) (N β : ℕ) (k : Fin K) :
    (elevatedCachedSubpackets hP N β k).card =
      (userCachedSubfiles hP (t / (Ω - t)) N k).card * β := by
  rw [elevatedCachedSubpackets_def, Finset.card_image_of_injective]
  · rw [Finset.card_product, Finset.card_attach, Finset.card_univ, Fintype.card_fin]
  · rintro ⟨⟨⟨n₁, T₁⟩, h₁⟩, q₁⟩ ⟨⟨⟨n₂, T₂⟩, h₂⟩, q₂⟩ heq
    rcases Prod.mk.inj heq with ⟨rfl, hθ⟩
    have hpair := (subpacketEquiv K t Ω β).injective hθ
    rcases Prod.mk.inj hpair with ⟨hT, rfl⟩
    have hT_eq : T₁ = T₂ := congrArg Subtype.val hT
    subst hT_eq
    rfl

/-- Constructive linearly decodable MIMO coded caching scheme obtained by Shared-Cache placement,
V-MISO decomposition, and $\beta$-stream zero-forcing MIMO elevation. -/
noncomputable def proposedMimoCachingScheme {K t L G N Ω β : ℕ} (hKt : t + 1 ≤ K)
    (hΩ : t + 1 ≤ Ω) (hβ : 1 ≤ β) (hβG : β ≤ G) (hΔβ : (Ω - t) * β ≤ L)
    (hK_div : (Ω - t) ∣ K) (ht_div : (Ω - t) ∣ t) :
    LinearMimoCachingScheme K t L G N Ω β (proposedSubpacketization K t Ω β) :=
  have hKP : K = (Ω - t) * (K / (Ω - t)) := (Nat.mul_div_cancel' hK_div).symm
  have hts : t = (Ω - t) * (t / (Ω - t)) := (Nat.mul_div_cancel' ht_div).symm
  have hΩ_eq : Ω = t + (Ω - t) := by omega
  have hsP : t / (Ω - t) + 1 ≤ K / (Ω - t) := (omega_le_users_of_dvd hKt hΩ hK_div ht_div).1
  have hP : 1 ≤ K / (Ω - t) := Nat.le_of_add_left_le hsP
  { Index := {S : Finset (Fin (K / (Ω - t))) // S ∈ activeGroupSets (K / (Ω - t)) (t / (Ω - t))}
    fintypeIndex := inferInstance
    nonemptyIndex := (activeGroupSets_nonempty hsP).to_subtype
    subpacketization_pos := proposedSubpacketization_pos hKt hΩ hβ hK_div ht_div
    cachedSubpackets := elevatedCachedSubpackets hP N β
    cache_memory_le := fun k ↦ by
      rw [card_elevatedCachedSubpackets hP N β k]
      have hmul := card_userCachedSubfiles_mul (N := N) hP hKP hts k
      have heq :
          ((userCachedSubfiles hP (t / (Ω - t)) N k).card * β) * K =
            t * N * proposedSubpacketization K t Ω β := by
        calc
          ((userCachedSubfiles hP (t / (Ω - t)) N k).card * β) * K
              = ((userCachedSubfiles hP (t / (Ω - t)) N k).card * K) * β := by ring
          _ = (t * N * (K / (Ω - t)).choose (t / (Ω - t))) * β := by rw [hmul]
          _ = t * N * (β * (K / (Ω - t)).choose (t / (Ω - t))) := by ring
          _ = t * N * proposedSubpacketization K t Ω β := by rw [proposedSubpacketization_def]
      exact le_of_eq heq
    activeUsers := fun S ↦ activeUsersOfSet K (K / (Ω - t)) (Ω - t) hKP S.1
    card_activeUsers := fun S ↦ card_activeUsersOfSet_eq_omega hKP hts hΩ_eq S.2
    deliveredSubpacket := fun S k hk ↦
      ⟨fun q ↦
        subpacketEquiv K t Ω β
          (⟨S.1.erase (userGroupOf hP k),
            (desired_erase_mem_cacheSubfileSets S.2
              ((mem_activeUsersOfSet_iff hKP hP).mp hk)).1⟩,
           q),
       fun q₁ q₂ h ↦ (Prod.mk.inj ((subpacketEquiv K t Ω β).injective h)).2⟩
    deliveredSubpacket_not_cached := fun S k hk n q ↦ by
      rw [mem_elevatedCachedSubpackets_iff]
      change (n, ((subpacketEquiv K t Ω β).symm
        (subpacketEquiv K t Ω β
          (⟨S.1.erase (userGroupOf hP k),
            (desired_erase_mem_cacheSubfileSets S.2
              ((mem_activeUsersOfSet_iff hKP hP).mp hk)).1⟩,
           q))).1.1) ∉ userCachedSubfiles hP (t / (Ω - t)) N k
      rw [Equiv.symm_apply_apply]
      have hk_grp : k ∈ userGroup K (K / (Ω - t)) (Ω - t) hKP (userGroupOf hP k) :=
        (mem_userGroup_iff hKP hP).mpr rfl
      exact desired_subfile_not_mem_userCachedSubfiles hKP hP S.1 hk_grp n
    transmitSignal := fun S d H W ↦
      elevatedMimoTransmit K (K / (Ω - t)) (Ω - t) hKP hβG S.1 d H fun n T q ↦
        if hT : T ∈ cacheSubfileSets (K / (Ω - t)) (t / (Ω - t)) then
          W n (subpacketEquiv K t Ω β (⟨T, hT⟩, q))
        else 0
    receiveBeamformer := fun _ _ _ _ ↦ mimoReceiveCombiner hβG
    cacheCancellation := fun S d H k hk cacheVal q₀ ↦
      ∑ p' ∈ (S.1.erase (userGroupOf hP k)).attach,
        ∑ k' ∈ userGroup K (K / (Ω - t)) (Ω - t) hKP p'.1, ∑ q : Fin β,
          cacheVal
            ⟨(d k',
              subpacketEquiv K t Ω β
                (⟨S.1.erase p'.1, by
                    rcases Finset.mem_erase.mp p'.2 with ⟨hne, hp'S⟩
                    exact (interGroup_erase_mem_cacheSubfileSets S.2
                      ((mem_activeUsersOfSet_iff hKP hP).mp hk) hp'S hne.symm).1⟩,
                 q)),
             by
               rw [mem_elevatedCachedSubpackets_iff, Equiv.symm_apply_apply]
               rcases Finset.mem_erase.mp p'.2 with ⟨hne, hp'S⟩
               exact interGroup_subfile_mem_userCachedSubfiles hKP hP S.2
                 ((mem_activeUsersOfSet_iff hKP hP).mp hk) hp'S hne.symm
                 ((mem_userGroup_iff hKP hP).mpr rfl) (d k')⟩ *
            receiveCombine (mimoReceiveCombiner hβG)
              (H k *ᵥ mimoZfBeamformer hKP hβG H p'.1 k' q) q₀
    linear_decodable := fun H hH S d W z k hk ↦ by
      have hp : userGroupOf hP k ∈ S.1 := (mem_activeUsersOfSet_iff hKP hP).mp hk
      have hk_grp : k ∈ userGroup K (K / (Ω - t)) (Ω - t) hKP (userGroupOf hP k) :=
        (mem_userGroup_iff hKP hP).mpr rfl
      ext q₀
      rw [Pi.sub_apply, Pi.add_apply, receiveCombine_mimoReceivedSignal, Pi.add_apply,
        ← Matrix.mulVec_mulVec, ← receiveCombine_def]
      let W_sub : Fin N → Finset (Fin (K / (Ω - t))) → Fin β → ℂ := fun n T q ↦
        if hT : T ∈ cacheSubfileSets (K / (Ω - t)) (t / (Ω - t)) then
          W n (subpacketEquiv K t Ω β (⟨T, hT⟩, q))
        else 0
      have hdecomp :=
        elevatedMimo_received_decomposition hKP hβG hΔβ hH hp hk_grp d W_sub q₀
      rw [hdecomp]
      have hdes_T : S.1.erase (userGroupOf hP k) ∈
          cacheSubfileSets (K / (Ω - t)) (t / (Ω - t)) :=
        (desired_erase_mem_cacheSubfileSets S.2 hp).1
      have hdes_eq :
          W_sub (d k) (S.1.erase (userGroupOf hP k)) q₀ =
            W (d k) (subpacketEquiv K t Ω β (⟨S.1.erase (userGroupOf hP k), hdes_T⟩, q₀)) := by
        simp only [W_sub, hdes_T, ↓reduceDIte]
      have hcancel :
          (∑ p' ∈ (S.1.erase (userGroupOf hP k)).attach,
            ∑ k' ∈ userGroup K (K / (Ω - t)) (Ω - t) hKP p'.1, ∑ q : Fin β,
              W (d k') (subpacketEquiv K t Ω β
                (⟨S.1.erase p'.1, by
                    rcases Finset.mem_erase.mp p'.2 with ⟨hne, hp'S⟩
                    exact (interGroup_erase_mem_cacheSubfileSets S.2 hp hp'S hne.symm).1⟩,
                 q)) *
                receiveCombine (mimoReceiveCombiner hβG)
                  (H k *ᵥ mimoZfBeamformer hKP hβG H p'.1 k' q) q₀) =
          ∑ p' ∈ S.1.erase (userGroupOf hP k),
            ∑ k' ∈ userGroup K (K / (Ω - t)) (Ω - t) hKP p', ∑ q : Fin β,
              W_sub (d k') (S.1.erase p') q *
                receiveCombine (mimoReceiveCombiner hβG)
                  (H k *ᵥ mimoZfBeamformer hKP hβG H p' k' q) q₀ := by
        rw [← Finset.sum_attach (S.1.erase (userGroupOf hP k))]
        refine Finset.sum_congr rfl fun p' _ ↦ Finset.sum_congr rfl fun k' _ ↦
          Finset.sum_congr rfl fun q _ ↦ ?_
        rcases Finset.mem_erase.mp p'.2 with ⟨hne, hp'S⟩
        have hT' : S.1.erase p'.1 ∈ cacheSubfileSets (K / (Ω - t)) (t / (Ω - t)) :=
          (interGroup_erase_mem_cacheSubfileSets S.2 hp hp'S hne.symm).1
        have hW' :
            W_sub (d k') (S.1.erase p'.1) q =
              W (d k') (subpacketEquiv K t Ω β (⟨S.1.erase p'.1, hT'⟩, q)) := by
          simp only [W_sub, hT', ↓reduceDIte]
        rw [hW']
      rw [hdes_eq, hcancel]
      change _ = W (d k) (subpacketEquiv K t Ω β (⟨S.1.erase (userGroupOf hP k), hdes_T⟩, q₀)) + _
      ring
    full_file_recovery := fun k n θ ↦ by
      set T_sub := ((subpacketEquiv K t Ω β).symm θ).1
      set q := ((subpacketEquiv K t Ω β).symm θ).2
      rcases cached_or_delivered_activeGroupSet hKP hP k n T_sub.2 with hcached | ⟨S, hS, hk, heq⟩
      · left
        rw [mem_elevatedCachedSubpackets_iff]
        exact hcached
      · right
        refine ⟨⟨S, hS⟩, hk, q, ?_⟩
        change subpacketEquiv K t Ω β
          (⟨S.erase (userGroupOf hP k),
            (desired_erase_mem_cacheSubfileSets hS
              ((mem_activeUsersOfSet_iff hKP hP).mp hk)).1⟩,
           q) = θ
        have hT_eq :
            (⟨S.erase (userGroupOf hP k),
              (desired_erase_mem_cacheSubfileSets hS
                ((mem_activeUsersOfSet_iff hKP hP).mp hk)).1⟩ :
              cacheSubfileSets (K / (Ω - t)) (t / (Ω - t))) = T_sub := by
          ext1
          exact heq
        rw [hT_eq]
        exact (subpacketEquiv K t Ω β).apply_symm_apply θ }

/-- Main virtual broadcast-channel decomposition theorem: under $t + 1 \le K$, for any pair of
positive integers $(\Omega, \beta)$ satisfying the spatial linear decodability conditions
(`IsLinearlyDecodablePoint`) and the integer divisibility conditions (`IsDivisibleOperatingPoint`),
there exists a constructive linearly decodable MIMO coded caching scheme achieving per-transmission
$\mathrm{DoF} = \Omega \times \beta$ at subpacketization level
$\Theta(\Omega, \beta) = \beta \binom{K / (\Omega - t)}{t / (\Omega - t)}$. -/
theorem main_virtual_decomposition {K t L G N Ω β : ℕ} (hKt : t + 1 ≤ K)
    (hLD : IsLinearlyDecodablePoint t L G Ω β) (hDiv : IsDivisibleOperatingPoint K t Ω) :
    Nonempty (LinearMimoCachingScheme K t L G N Ω β (proposedSubpacketization K t Ω β)) ∧
      perTransmissionDoF Ω β = Ω * β ∧
      proposedSubpacketization K t Ω β = β * (K / (Ω - t)).choose (t / (Ω - t)) := by
  rcases (isLinearlyDecodablePoint_iff t L G Ω β).mp hLD with ⟨_, hβ, hΩ, _, hβG, hΔβ⟩
  rcases (isDivisibleOperatingPoint_iff K t Ω).mp hDiv with ⟨_, hK_div, ht_div, _, _⟩
  exact ⟨⟨proposedMimoCachingScheme hKt hΩ hβ hβG hΔβ hK_div ht_div⟩,
    perTransmissionDoF_apply Ω β, proposedSubpacketization_def K t Ω β⟩

/-! ### Deterministic Vandermonde MIMO Channel Realizations and 24-User Stream Recovery -/

/-- Deterministic $K$-user $G \times L$ Vandermonde MIMO channel family assigning `(user k,
antenna g)` distinct evaluation node $k G + g \in \mathbb{C}$ across transmit powers $0, \dots,
L - 1$. -/
noncomputable def vandermondeMimoChannel (K G L : ℕ) : Fin K → Matrix (Fin G) (Fin L) ℂ :=
  fun k g l ↦ ((k.1 * G + g.1 : ℕ) : ℂ) ^ l.1

lemma vandermondeMimoChannel_def (K G L : ℕ) :
    vandermondeMimoChannel K G L = fun k g l ↦ ((k.1 * G + g.1 : ℕ) : ℂ) ^ l.1 := by
  rfl

@[simp]
lemma vandermondeMimoChannel_apply (K G L : ℕ) (k : Fin K) (g : Fin G) (l : Fin L) :
    vandermondeMimoChannel K G L k g l = ((k.1 * G + g.1 : ℕ) : ℂ) ^ l.1 := by
  rfl

/-- Every Vandermonde MIMO channel family `vandermondeMimoChannel K G L` satisfies
`IsGenericMimoChannel G L`. -/
theorem isGenericMimoChannel_vandermonde (K G L : ℕ) :
    IsGenericMimoChannel G L (vandermondeMimoChannel K G L) := by
  rw [isGenericMimoChannel_def]
  intro m hmL r
  let v : Fin m → ℂ := fun i ↦ (((r i).1.1 * G + (r i).2.1 : ℕ) : ℂ)
  have hv_inj : Function.Injective v := by
    intro i₁ i₂ hv
    have hnat : (r i₁).1.1 * G + (r i₁).2.1 = (r i₂).1.1 * G + (r i₂).2.1 :=
      Nat.cast_injective hv
    have hG : 0 < G := Nat.zero_lt_of_lt (r i₁).2.isLt
    have hg : (r i₁).2.1 = (r i₂).2.1 := by
      have hmod := congrArg (· % G) hnat
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (r i₁).2.isLt,
        Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (r i₂).2.isLt] at hmod
      exact hmod
    have hk : (r i₁).1.1 = (r i₂).1.1 := by
      have hmul : (r i₁).1.1 * G = (r i₂).1.1 * G := by omega
      exact Nat.eq_of_mul_eq_mul_right hG hmul
    apply r.injective
    ext
    · exact hk
    · exact hg
  have hdet : (Matrix.vandermonde v).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hv_inj
  have hunitT : IsUnit (Matrix.vandermonde v)ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact Ne.isUnit hdet
  have hlin_sq : LinearIndependent ℂ (Matrix.vandermonde v).row :=
    Matrix.mulVec_injective_iff.mp (Matrix.mulVec_injective_iff_isUnit.mpr hunitT)
  rw [Fintype.linearIndependent_iff] at hlin_sq ⊢
  intro c hc
  apply hlin_sq c
  ext j
  have hj := congrFun hc (Fin.castLE hmL j)
  simpa [Matrix.vandermonde_apply, v] using hj

/-- End-to-end non-vacuity and noiseless stream recovery for the 24-user MIMO coded caching
network $(K, t, L, G, N, \Omega, \beta) = (24, 12, 13, 2, 24, 18, 2)$ over the concrete
deterministic channel `vandermondeMimoChannel 24 2 13`: subpacketization equals $\Theta = 12$,
every scheduled transmission simultaneously delivers $36$ streams across $18$ active users, and
every active user recovers both desired uncached streams noiselessly via linear receive combining
and cached interference cancellation. -/
theorem example1_vandermonde_noiseless_recovery :
    proposedSubpacketization 24 12 18 2 = 12 ∧
      ∃ scheme : LinearMimoCachingScheme 24 12 13 2 24 18 2
          (proposedSubpacketization 24 12 18 2),
        (∀ s : scheme.Index, Fintype.card ((scheme.activeUsers s) × Fin 2) = 36) ∧
        (∀ (s : scheme.Index) (d : Fin 24 → Fin 24)
            (W : Fin 24 → Fin (proposedSubpacketization 24 12 18 2) → ℂ)
            (k : Fin 24) (hk : k ∈ scheme.activeUsers s),
          receiveCombine (scheme.receiveBeamformer s (vandermondeMimoChannel 24 2 13) k hk)
              ((vandermondeMimoChannel 24 2 13 k) *ᵥ
                (scheme.transmitSignal s d (vandermondeMimoChannel 24 2 13) W)) -
            scheme.cacheCancellation s d (vandermondeMimoChannel 24 2 13) k hk
              (fun c ↦ W c.1.1 c.1.2) =
          fun q ↦ W (d k) (scheme.deliveredSubpacket s k hk q)) := by
  obtain ⟨hmem, hdof, hsub⟩ := example1_feasible
  rcases (isFeasibleOperatingPoint_iff 24 12 13 2 18 2).mp
    (mem_feasibleOperatingPoints_iff.mp hmem) with ⟨hLD, hDiv⟩
  obtain ⟨⟨scheme⟩, _, _⟩ := main_virtual_decomposition (N := 24) (by decide) hLD hDiv
  refine ⟨hsub, scheme, ?_, ?_⟩
  · intro s
    rw [scheme.card_simultaneousStreams s, hdof]
  · intro s d W k hk
    exact scheme.noiseless_stream_recovery (isGenericMimoChannel_vandermonde 24 2 13) s d W k hk

end Papers.arxiv_2606_01353
