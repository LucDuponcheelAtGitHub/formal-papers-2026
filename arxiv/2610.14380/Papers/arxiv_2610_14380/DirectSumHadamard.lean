module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huck Bennett, Minki Hhan, Zihan Li, and
   Noah Stephens-Davidowitz, "Lattices with Large Kissing Number from Local Density",
   arXiv:2610.14380 (2026-10-09), https://arxiv.org/abs/2610.14380. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14380.HadamardMatrix
public import Papers.arxiv_2610_14380.SparsificationTheorem
public import Papers.arxiv_2610_14380.ThetaPointCount

/-!
# Hadamard-Rotated Checkerboard Lattice $\mathcal{M}_{2^k}$ and Direct Sums (Section 5.2.1)

This module formalizes Section 5.2.1 (`lem:closestvectorcount`, `thm: general G and A`,
`cor: alpha to kissing number`) of Bennett, Hhan, Li, and Stephens-Davidowitz, "Lattices with
Large Kissing Number from Local Density", arXiv:2610.14380 (2026-10-09): the $m$-dimensional
checkerboard lattice $D_m$, the Hadamard-rotated lattice $\mathcal{M}_{2^k} = H_{2^k} D_{2^k}$
with target $\vec{t}_k = H_{2^k} \vec{e}_0 = (1, \ldots, 1)^\top$, proof that
$\lvert \mathrm{CVP}_p(\vec{t}_k, \mathcal{M}_{2^k}) \rvert = 2 \cdot 2^k$ and
$\mathrm{dist}_p(\vec{t}_k, \mathcal{M}_{2^k}) = (2^k)^{1/p}$ for $p > 2$, direct-sum
$G / A \ge \alpha_{p, 2^k}^{2^k \ell}$ bounds, and exact locally dense sublattices with
$\kappa_p(n) \ge \Omega(\alpha_{p, 2^k}^n)$ for all $n$.

## Main declarations

- `checkerboardLattice`, `hadamardCheckerboardLattice`, `hadamardTarget`, `alphaDirectSum`:
  the checkerboard root lattice $D_m$, Hadamard-rotated lattice $\mathcal{M}_{2^k}$,
  target $\vec{t}_k$, and growth base $\alpha_{p, 2^k}$.
- `distToLattice_and_ncard_cvpSet_hadamardCheckerboard`,
  `distToLattice_and_ncard_cvpSet_directSum_hadamard`: exact distance and closest-vector count on
  $\mathcal{M}_{2^k}$ and $\mathcal{M}_{2^k}^\ell$.
- `exists_pos_eq_sInf_hadamardTheta`, `goodCount_div_annoyingCount_directSum_hadamard`:
  $G / A \ge \alpha_{p, 2^k}^{2^k \ell}$ for $\mathcal{M}_{2^k}^\ell$.
- `exists_isExactLocallyDense_directSum_hadamard`,
  `exists_lattice_eventually_ge_alphaDirectSum_pow`,
  `maxKissingNumber_eventually_ge_alphaDirectSum_pow`: exact locally dense sublattices of
  $\mathcal{M}_{2^k}^\ell$, rank-$n$ padded lattices $\mathcal{L} \subseteq \mathbb{R}^n$, and
  all-$n$ bound $\kappa_p(n) \ge \Omega(\alpha_{p, 2^k}^n)$.

## Source correspondence

- Lemma 5.3: `distToLattice_and_ncard_cvpSet_hadamardCheckerboard`,
  `distToLattice_and_ncard_cvpSet_directSum_hadamard`
- Theorem 5.4: `goodCount_div_annoyingCount_directSum_hadamard`
- Corollary 5.5: `exists_isExactLocallyDense_directSum_hadamard`,
  `exists_lattice_eventually_ge_alphaDirectSum_pow`,
  `maxKissingNumber_eventually_ge_alphaDirectSum_pow`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_14380

open Filter Topology
open scoped BigOperators Matrix Pointwise

/-! ### Section 5.2.1: Checkerboard Lattice $D_m$, Hadamard Rotation $\mathcal{M}_m$,
and Direct Sums -/

section HadamardDirectSum

/-- The $m$-dimensional checkerboard root lattice
$D_m = \{\vec{v} \in \mathbb{Z}^m : \sum_{i=1}^m v_i \equiv 0 \pmod 2\}$. -/
def checkerboardLattice (m : ℕ) : Submodule ℤ (Fin m → ℝ) where
  carrier := {v | ∃ z : Fin m → ℤ, (∀ i, v i = (z i : ℝ)) ∧ Even (∑ i : Fin m, z i)}
  zero_mem' := ⟨0, fun _ ↦ by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨z₁, hz₁, he₁⟩ ⟨z₂, hz₂, he₂⟩
    refine ⟨z₁ + z₂, fun i ↦ by simp [hz₁ i, hz₂ i], ?_⟩
    simp only [Pi.add_apply]
    rw [Finset.sum_add_distrib]
    exact he₁.add he₂
  smul_mem' := by
    rintro c _ ⟨z, hz, he⟩
    refine ⟨c • z, fun i ↦ by simp [hz i, zsmul_eq_mul], ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact he.mul_left c

theorem mem_checkerboardLattice_iff {m : ℕ} {v : Fin m → ℝ} :
    v ∈ checkerboardLattice m ↔
      ∃ z : Fin m → ℤ, (∀ i, v i = (z i : ℝ)) ∧ Even (∑ i : Fin m, z i) := by
  unfold checkerboardLattice; rfl

/-- `checkerboardLattice m` is a rank-$m$ sublattice of $\mathbb{Z}^m$ for all $m$. -/
theorem isRankLattice_checkerboardLattice (m : ℕ) :
    IsRankLattice m (checkerboardLattice m) := by
  have hle : checkerboardLattice m ≤ stdIntLattice m := by
    intro v hv
    obtain ⟨z, hz, _⟩ := mem_checkerboardLattice_iff.mp hv
    exact mem_stdIntLattice_iff.mpr fun i ↦ ⟨z i, (hz i).symm⟩
  have hZ : IsRankLattice m (stdIntLattice m) := isRankLattice_stdIntLattice m
  have hdiscZ : DiscreteTopology (stdIntLattice m) :=
    (isLattice_def _).mp (IsRankLattice.isLattice hZ)
  have hdisc : DiscreteTopology (checkerboardLattice m) :=
    DiscreteTopology.of_continuous_injective
      (continuous_subtype_val.subtype_mk fun v ↦ hle v.2)
      (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
  have hfinZ : Module.Finite ℤ (stdIntLattice m) := inferInstance
  have hle_rank : Module.finrank ℤ (checkerboardLattice m) ≤ m := by
    have h1 := LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hle)
    rwa [hZ.finrank_eq] at h1
  have h2Z : ((2 : ℤ) • stdIntLattice m) ≤ checkerboardLattice m := by
    rintro v ⟨y, hy, rfl⟩
    choose z hz using mem_stdIntLattice_iff.mp hy
    refine mem_checkerboardLattice_iff.mpr ⟨(2 : ℤ) • z, fun i ↦ ?_, ?_⟩
    · simp [hz i, zsmul_eq_mul]
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact even_two_mul _
  have h2_inj : Function.Injective (fun y : stdIntLattice m ↦
      (⟨(2 : ℤ) • y.1, h2Z ⟨y.1, y.2, rfl⟩⟩ : checkerboardLattice m)) := by
    intro y₁ y₂ h
    have hval : (2 : ℝ) • y₁.1 = (2 : ℝ) • y₂.1 := by
      have := congr_arg Subtype.val h
      simpa only [← Int.cast_smul_eq_zsmul ℝ, Int.cast_ofNat] using this
    exact Subtype.ext (smul_right_injective (Fin m → ℝ) two_ne_zero hval)
  let f : stdIntLattice m →ₗ[ℤ] checkerboardLattice m :=
    { toFun := fun y ↦ ⟨(2 : ℤ) • y.1, h2Z ⟨y.1, y.2, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (smul_add (2 : ℤ) _ _)
      map_smul' := fun c _ ↦ Subtype.ext (smul_comm (2 : ℤ) c _) }
  have hge_rank : m ≤ Module.finrank ℤ (checkerboardLattice m) := by
    have h1 := LinearMap.finrank_le_finrank_of_injective (f := f) h2_inj
    rwa [hZ.finrank_eq] at h1
  exact (isRankLattice_def _ _).mpr ⟨hdisc, le_antisymm hle_rank hge_rank⟩

/-- Every nonzero vector in $D_m$ has Euclidean squared norm at least $2$. -/
theorem two_le_sum_sq_of_mem_checkerboard {m : ℕ} {v : Fin m → ℝ}
    (hv : v ∈ checkerboardLattice m) (hv0 : v ≠ 0) :
    2 ≤ ∑ i : Fin m, (v i) ^ 2 := by
  obtain ⟨z, hz, heven⟩ := mem_checkerboardLattice_iff.mp hv
  have hsum_eq : ∑ i : Fin m, (v i) ^ 2 = ((∑ i : Fin m, (z i) ^ 2 : ℤ) : ℝ) := by
    push_cast
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hz i]
  rw [hsum_eq]
  have hne : ∑ i : Fin m, (z i) ^ 2 ≠ 0 := by
    intro h0
    apply hv0
    funext i
    rw [hz i]
    have hsq : ∀ j ∈ Finset.univ, 0 ≤ (z j) ^ 2 := fun j _ ↦ sq_nonneg _
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hsq).mp h0 i (Finset.mem_univ i)
    simp [sq_eq_zero_iff.mp hi]
  have hpos : 0 < ∑ i : Fin m, (z i) ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hne.symm
  have heven_sq : Even (∑ i : Fin m, (z i) ^ 2) := by
    obtain ⟨k, hk⟩ := heven
    have hmod : ∑ i : Fin m, (z i) ^ 2 ≡ ∑ i : Fin m, z i [ZMOD 2] := by
      rw [Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun i _ ↦ ?_
      have hfac : z i - (z i) ^ 2 = z i * (1 - z i) := by ring
      rw [hfac]
      rcases Int.even_or_odd (z i) with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨t * (1 - z i), by rw [ht]; ring⟩
      · exact ⟨-(z i * t), by rw [ht]; ring⟩
    obtain ⟨q, hq⟩ := Int.modEq_zero_iff_dvd.mp (hmod.trans (Int.modEq_zero_iff_dvd.mpr
      ⟨k, by rw [hk]; ring⟩))
    exact ⟨q, by rw [hq]; ring⟩
  have h2 : (2 : ℤ) ≤ ∑ i : Fin m, (z i) ^ 2 := by
    obtain ⟨q, hq⟩ := heven_sq
    omega
  exact_mod_cast h2

/-- The Hadamard-rotated checkerboard lattice $\mathcal{M}_{2^k} = H_{2^k} D_{2^k}$ in
$\mathbb{R}^{2^k}$. -/
def hadamardCheckerboardLattice (k : ℕ) : Submodule ℤ (Fin (2 ^ k) → ℝ) :=
  (checkerboardLattice (2 ^ k)).map
    ((Matrix.mulVecLin (sylvesterHadamard k)).restrictScalars ℤ)

/-- The rotated target vector $\vec{t}_k = H_{2^k} \vec{e}_0 = (1, \ldots, 1)^\top \in
\mathbb{R}^{2^k}$. -/
def hadamardTarget (k : ℕ) : Fin (2 ^ k) → ℝ :=
  sylvesterHadamard k *ᵥ Pi.single 0 (1 : ℝ)

theorem hadamardTarget_eq_one (k : ℕ) : hadamardTarget k = fun _ ↦ (1 : ℝ) := by
  unfold hadamardTarget; exact sylvesterHadamard_mulVec_single_zero k

theorem hadamardTarget_apply (k : ℕ) (i : Fin (2 ^ k)) : hadamardTarget k i = 1 := by
  exact congr_fun (hadamardTarget_eq_one k) i

theorem mem_hadamardCheckerboardLattice_iff {k : ℕ} {w : Fin (2 ^ k) → ℝ} :
    w ∈ hadamardCheckerboardLattice k ↔
      ∃ v ∈ checkerboardLattice (2 ^ k), sylvesterHadamard k *ᵥ v = w := by
  unfold hadamardCheckerboardLattice; rfl

/-- `(checkerboardLattice (2 ^ k))` maps `ℤ`-linearly isomorphically onto
`hadamardCheckerboardLattice k`, so `hadamardCheckerboardLattice k` is a rank-$2^k$ lattice. -/
theorem isRankLattice_hadamardCheckerboardLattice (k : ℕ) :
    IsRankLattice (2 ^ k) (hadamardCheckerboardLattice k) := by
  have hD := isRankLattice_checkerboardLattice (2 ^ k)
  have hDdisc : DiscreteTopology (checkerboardLattice (2 ^ k)) :=
    (isLattice_def _).mp (IsRankLattice.isLattice hD)
  let e : checkerboardLattice (2 ^ k) ≃ₗ[ℤ] hadamardCheckerboardLattice k :=
    Submodule.equivMapOfInjective
      ((Matrix.mulVecLin (sylvesterHadamard k)).restrictScalars ℤ)
      (sylvesterHadamard_mulVec_injective k) (checkerboardLattice (2 ^ k))
  have hinv_cont : Continuous (e.symm : hadamardCheckerboardLattice k →
      checkerboardLattice (2 ^ k)) := by
    have hinv_formula : ∀ w : hadamardCheckerboardLattice k,
        (e.symm w : Fin (2 ^ k) → ℝ) =
          ((2 ^ k : ℝ)⁻¹) • ((sylvesterHadamard k)ᵀ *ᵥ (w : Fin (2 ^ k) → ℝ)) := fun w ↦ by
      apply sylvesterHadamard_mulVec_injective k
      have he : sylvesterHadamard k *ᵥ (e.symm w : Fin (2 ^ k) → ℝ) = (w : Fin (2 ^ k) → ℝ) :=
        congr_arg Subtype.val (e.apply_symm_apply w)
      rw [he, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      have hsymm : sylvesterHadamard k * (sylvesterHadamard k)ᵀ =
          ((2 ^ k : ℕ) : ℝ) • (1 : Matrix _ _ ℝ) := by
        rw [sylvesterHadamard_transpose]
        simpa [sylvesterHadamard_transpose] using sylvesterHadamard_transpose_mul_self k
      rw [hsymm, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
      push_cast
      simp
    have hval_cont : Continuous (fun w : hadamardCheckerboardLattice k ↦
        (e.symm w : Fin (2 ^ k) → ℝ)) := by
      simp_rw [hinv_formula]
      have hmul_cont : Continuous (fun w : hadamardCheckerboardLattice k ↦
          (sylvesterHadamard k)ᵀ *ᵥ (w : Fin (2 ^ k) → ℝ)) := by
        refine continuous_pi fun i ↦ ?_
        have hsum_cont : ∀ s : Finset (Fin (2 ^ k)),
            Continuous (fun w : hadamardCheckerboardLattice k ↦
              ∑ j ∈ s, (sylvesterHadamard k)ᵀ i j * (w : Fin (2 ^ k) → ℝ) j) := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simpa using continuous_const
          | cons j s _ ih =>
            simp_rw [Finset.sum_cons]
            exact (continuous_const.mul ((continuous_apply j).comp continuous_subtype_val)).add ih
        exact hsum_cont Finset.univ
      exact hmul_cont.const_smul ((2 ^ k : ℝ)⁻¹)
    exact Continuous.subtype_mk hval_cont _
  have hdisc : DiscreteTopology (hadamardCheckerboardLattice k) :=
    DiscreteTopology.of_continuous_injective hinv_cont e.symm.injective
  have hfinD : Module.Finite ℤ (checkerboardLattice (2 ^ k)) := inferInstance
  have hrank : Module.finrank ℤ (hadamardCheckerboardLattice k) = 2 ^ k := by
    rw [← e.finrank_eq, hD.finrank_eq]
  exact (isRankLattice_def _ _).mpr ⟨hdisc, hrank⟩

/-- Every element of `hadamardCheckerboardLattice k` is an integer vector. -/
lemma mem_stdIntLattice_of_mem_hadamardCheckerboard {k : ℕ} {w : Fin (2 ^ k) → ℝ}
    (hw : w ∈ hadamardCheckerboardLattice k) : w ∈ stdIntLattice (2 ^ k) := by
  obtain ⟨v, hv, rfl⟩ := mem_hadamardCheckerboardLattice_iff.mp hw
  obtain ⟨z, hz, _⟩ := mem_checkerboardLattice_iff.mp hv
  rw [mem_stdIntLattice_iff]
  intro i
  refine ⟨∑ j : Fin (2 ^ k), sylvesterHadamardInt k i j * z j, ?_⟩
  simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, sylvesterHadamard_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hz j]

/-- `hadamardTarget k` does not lie in `hadamardCheckerboardLattice k`, while
`(2 : ℤ) • hadamardTarget k` does. -/
theorem hadamardTarget_not_mem_and_two_smul_mem (k : ℕ) :
    hadamardTarget k ∉ hadamardCheckerboardLattice k ∧
      (2 : ℤ) • hadamardTarget k ∈ hadamardCheckerboardLattice k := by
  constructor
  · intro hmem
    obtain ⟨v, hv, hmul⟩ := mem_hadamardCheckerboardLattice_iff.mp hmem
    have hv_eq : v = Pi.single 0 (1 : ℝ) :=
      sylvesterHadamard_mulVec_injective k (hmul.trans (hadamardTarget_def' k))
    obtain ⟨z, hz, heven⟩ := mem_checkerboardLattice_iff.mp hv
    have hz_eq : z = Pi.single 0 (1 : ℤ) := by
      funext i
      have hi := hz i
      rw [hv_eq] at hi
      by_cases hi0 : i = 0
      · subst hi0; simp only [Pi.single_eq_same] at hi ⊢; exact_mod_cast hi.symm
      · simp only [Pi.single_eq_of_ne hi0] at hi ⊢; exact_mod_cast hi.symm
    rw [hz_eq] at heven
    simp only [Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte] at heven
    exact Int.not_even_one heven
  · refine mem_hadamardCheckerboardLattice_iff.mpr
      ⟨Pi.single (M := fun _ ↦ ℝ) 0 (2 : ℝ), ?_, ?_⟩
    · refine mem_checkerboardLattice_iff.mpr ⟨Pi.single 0 (2 : ℤ), fun i ↦ ?_, ?_⟩
      · by_cases hi0 : i = 0
        · subst hi0; simp
        · simp [Pi.single_eq_of_ne hi0]
      · simp only [Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte]
        exact even_two
    · rw [← Int.cast_smul_eq_zsmul ℝ (2 : ℤ), Int.cast_ofNat]
      calc sylvesterHadamard k *ᵥ Pi.single (M := fun _ ↦ ℝ) 0 (2 : ℝ)
          = sylvesterHadamard k *ᵥ ((2 : ℝ) • Pi.single (M := fun _ ↦ ℝ) 0 (1 : ℝ)) := by
            congr 1; funext i; by_cases hi0 : i = 0 <;> simp [hi0]
        _ = (2 : ℝ) • hadamardTarget k := by
            rw [Matrix.mulVec_smul, ← hadamardTarget_def']
where
  hadamardTarget_def' (k : ℕ) :
      hadamardTarget k = sylvesterHadamard k *ᵥ Pi.single 0 (1 : ℝ) := rfl

/-- `hadamardTarget k` lies in the `ℝ`-span of `hadamardCheckerboardLattice k`. -/
theorem hadamardTarget_mem_realSpan (k : ℕ) :
    hadamardTarget k ∈
      Submodule.span ℝ (hadamardCheckerboardLattice k : Set (Fin (2 ^ k) → ℝ)) := by
  have h2 := (hadamardTarget_not_mem_and_two_smul_mem k).2
  have hsmul : ((1 / 2 : ℝ) • ((2 : ℤ) • hadamardTarget k)) = hadamardTarget k := by
    rw [← Int.cast_smul_eq_zsmul ℝ (2 : ℤ), Int.cast_ofNat, smul_smul]
    norm_num
  rw [← hsmul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span h2)

/-- **Lemma 5.3 (`lem:closestvectorcount`)**:
for $p > 2$ and $m = 2^k$, the Hadamard-rotated checkerboard lattice
$\mathcal{M}_{2^k} = H_{2^k} D_{2^k}$ and target $\vec{t} = H_{2^k} \vec{e}_0 = (1, \ldots, 1)^\top$
satisfy $\mathrm{dist}_p(\vec{t}, \mathcal{M}_{2^k}) = (2^k)^{1/p}$ and
$\lvert \mathrm{CVP}_p(\vec{t}, \mathcal{M}_{2^k}) \rvert = 2 \cdot 2^k$. -/
theorem distToLattice_and_ncard_cvpSet_hadamardCheckerboard {p : ℝ} (hp : 2 < p) (k : ℕ) :
    distToLattice p (hadamardTarget k) (hadamardCheckerboardLattice k) =
        ((2 ^ k : ℕ) : ℝ) ^ (1 / p) ∧
      (cvpSet p (hadamardTarget k) (hadamardCheckerboardLattice k)).ncard = 2 * 2 ^ k := by
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  have hL : IsLattice (hadamardCheckerboardLattice k) :=
    (isRankLattice_hadamardCheckerboardLattice k).isLattice
  let e1 : Fin (2 ^ k) → ℝ := Pi.single 0 (1 : ℝ)
  let cvpD : Set (Fin (2 ^ k) → ℝ) :=
    {u | ∃ (i : Fin (2 ^ k)) (s : Bool), u = e1 + (if s then 1 else -1 : ℝ) • Pi.single i 1}
  have hcvpD_mem : ∀ u ∈ cvpD, u ∈ checkerboardLattice (2 ^ k) := by
    rintro u ⟨i, s, rfl⟩
    let sZ : ℤ := if s then 1 else -1
    refine mem_checkerboardLattice_iff.mpr
      ⟨Pi.single 0 (1 : ℤ) + sZ • Pi.single i (1 : ℤ), fun j ↦ ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
        e1, Pi.single_apply, Int.cast_ite, Int.cast_one]
      cases s <;> simp [sZ]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte]
      cases s <;> simp [sZ]
  have hcvpD_norm : ∀ u ∈ cvpD,
      lpNorm p (sylvesterHadamard k *ᵥ u - hadamardTarget k) = ((2 ^ k : ℕ) : ℝ) ^ (1 / p) := by
    rintro u ⟨i, s, rfl⟩
    have heq : sylvesterHadamard k *ᵥ (e1 + (if s then (1 : ℝ) else -1) • Pi.single i 1) -
        hadamardTarget k =
        (if s then (1 : ℝ) else -1) • (sylvesterHadamard k *ᵥ Pi.single i (1 : ℝ)) := by
      have ht : hadamardTarget k = sylvesterHadamard k *ᵥ e1 := rfl
      rw [ht, Matrix.mulVec_add, Matrix.mulVec_smul]
      abel
    rw [heq, lpNorm_smul hp0]
    have habs : |(if s then (1 : ℝ) else -1)| = 1 := by cases s <;> norm_num
    rw [habs, one_mul, lpNorm_def, sum_abs_rpow_sylvesterHadamard_single]
  have hstrict : ∀ w ∈ hadamardCheckerboardLattice k,
      (∀ u ∈ cvpD, w ≠ sylvesterHadamard k *ᵥ u) →
      ((2 ^ k : ℕ) : ℝ) ^ (1 / p) < lpNorm p (w - hadamardTarget k) := by
    intro w hw hnot_cvp
    obtain ⟨v, hvD, rfl⟩ := mem_hadamardCheckerboardLattice_iff.mp hw
    let d : Fin (2 ^ k) → ℝ := v - e1
    have hd_ne : d ≠ 0 := by
      intro h0
      have hv_eq : v = e1 := sub_eq_zero.mp h0
      obtain ⟨z, hz, heven⟩ := mem_checkerboardLattice_iff.mp hvD
      have hz_eq : z = Pi.single 0 (1 : ℤ) := by
        funext i
        have hi := hz i
        rw [hv_eq] at hi
        by_cases hi0 : i = 0
        · subst hi0; simp only [e1, Pi.single_eq_same] at hi ⊢; exact_mod_cast hi.symm
        · simp only [e1, Pi.single_eq_of_ne hi0] at hi ⊢; exact_mod_cast hi.symm
      rw [hz_eq] at heven
      simp only [Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte] at heven
      exact Int.not_even_one heven
    obtain ⟨z, hz, _⟩ := mem_checkerboardLattice_iff.mp hvD
    let dz : Fin (2 ^ k) → ℤ := z - Pi.single 0 1
    have hdz : ∀ i, d i = (dz i : ℝ) := fun i ↦ by
      simp [d, dz, hz i, e1, Pi.single_apply]
    have hsum_sq_ge2 : (2 : ℝ) ≤ ∑ i : Fin (2 ^ k), |d i| ^ (2 : ℝ) := by
      have h1 : ∀ i : Fin (2 ^ k), |d i| ^ (2 : ℝ) = ((dz i : ℤ) : ℝ) ^ 2 := fun i ↦ by
        rw [hdz i, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
      simp_rw [h1]
      have hne1 : ∑ i : Fin (2 ^ k), (dz i) ^ 2 ≠ 1 := by
        intro hsum1
        have hpos_card : ∃ i₀ : Fin (2 ^ k), (dz i₀) ^ 2 = 1 ∧
            ∀ j : Fin (2 ^ k), j ≠ i₀ → dz j = 0 := by
          have hex : ∃ i₀ : Fin (2 ^ k), dz i₀ ≠ 0 := by
            by_contra h0; push Not at h0
            have : ∑ i : Fin (2 ^ k), (dz i) ^ 2 = 0 :=
              Finset.sum_eq_zero fun i _ ↦ by simp [h0 i]
            omega
          obtain ⟨i₀, hi₀⟩ := hex
          have hi0_sq : 1 ≤ (dz i₀) ^ 2 := by
            have := Int.one_le_abs hi₀
            nlinarith [sq_abs (dz i₀)]
          have hsum_rest : ∑ j ∈ Finset.univ.erase i₀, (dz j) ^ 2 =
              (∑ i : Fin (2 ^ k), (dz i) ^ 2) - (dz i₀) ^ 2 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
            ring
          have hrest_nn : 0 ≤ ∑ j ∈ Finset.univ.erase i₀, (dz j) ^ 2 :=
            Finset.sum_nonneg fun j _ ↦ sq_nonneg _
          have hi0_eq1 : (dz i₀) ^ 2 = 1 := by omega
          have hrest0 : ∑ j ∈ Finset.univ.erase i₀, (dz j) ^ 2 = 0 := by omega
          refine ⟨i₀, hi0_eq1, fun j hj ↦ ?_⟩
          have hj_mem : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
          have hj_sq := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
            hrest0 j hj_mem
          exact sq_eq_zero_iff.mp hj_sq
        obtain ⟨i₀, hi0_sq, hrest0⟩ := hpos_card
        have hdz_pm : dz i₀ = 1 ∨ dz i₀ = -1 := sq_eq_one_iff.mp hi0_sq
        rcases hdz_pm with hs | hs
        · apply hnot_cvp (e1 + (1 : ℝ) • Pi.single i₀ 1) ⟨i₀, true, rfl⟩
          congr 1; funext j; rw [hz j]
          have hzj : dz j = if j = i₀ then 1 else 0 := by
            by_cases hj : j = i₀ <;> simp [hj, hs, hrest0]
          have hzj_eq : z j = Pi.single (M := fun _ ↦ ℤ) 0 (1 : ℤ) j +
              (if j = i₀ then (1 : ℤ) else 0) := by
            have : z j - Pi.single (M := fun _ ↦ ℤ) 0 (1 : ℤ) j = dz j := rfl
            omega
          rw [hzj_eq, Int.cast_add]
          by_cases hij : j = i₀ <;> simp [e1, Pi.single_apply, hij]
        · apply hnot_cvp (e1 + (-1 : ℝ) • Pi.single i₀ 1) ⟨i₀, false, rfl⟩
          congr 1; funext j; rw [hz j]
          have hzj : dz j = if j = i₀ then -1 else 0 := by
            by_cases hj : j = i₀ <;> simp [hj, hs, hrest0]
          have hzj_eq : z j = Pi.single (M := fun _ ↦ ℤ) 0 (1 : ℤ) j +
              (if j = i₀ then (-1 : ℤ) else 0) := by
            have : z j - Pi.single (M := fun _ ↦ ℤ) 0 (1 : ℤ) j = dz j := rfl
            omega
          rw [hzj_eq, Int.cast_add]
          by_cases hij : j = i₀ <;> simp [e1, Pi.single_apply, hij]
      have hne0 : ∑ i : Fin (2 ^ k), (dz i) ^ 2 ≠ 0 := by
        intro hsum0; apply hd_ne; funext i; rw [hdz i]
        have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
          hsum0 i (Finset.mem_univ i)
        simp [sq_eq_zero_iff.mp hi0]
      have hge2 : (2 : ℤ) ≤ ∑ i : Fin (2 ^ k), (dz i) ^ 2 := by
        have hnonneg : 0 ≤ ∑ i : Fin (2 ^ k), (dz i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        omega
      exact_mod_cast hge2
    have hl2_gt1 : 1 < (∑ i : Fin (2 ^ k), |d i| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
      have h1 : (1 : ℝ) < Real.sqrt 2 := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      rw [Real.sqrt_eq_rpow] at h1
      exact h1.trans_le (Real.rpow_le_rpow (by norm_num) hsum_sq_ge2 (by positivity))
    have hhad := hadamard_lp_norm_ge hp.le k d
    have heq_sub : sylvesterHadamard k *ᵥ v - hadamardTarget k = sylvesterHadamard k *ᵥ d := by
      have ht : hadamardTarget k = sylvesterHadamard k *ᵥ e1 := rfl
      rw [ht, ← Matrix.mulVec_sub]
    rw [heq_sub, lpNorm_def]
    have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) ^ (1 / p) := by positivity
    calc ((2 ^ k : ℕ) : ℝ) ^ (1 / p)
        = ((2 ^ k : ℕ) : ℝ) ^ (1 / p) * 1 := (mul_one _).symm
      _ < ((2 ^ k : ℕ) : ℝ) ^ (1 / p) *
            (∑ i : Fin (2 ^ k), |d i| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
          mul_lt_mul_of_pos_left hl2_gt1 h2k_pos
      _ ≤ (∑ i : Fin (2 ^ k), |(sylvesterHadamard k *ᵥ d) i| ^ p) ^ (1 / p) := hhad
  have hdist_eq : distToLattice p (hadamardTarget k) (hadamardCheckerboardLattice k) =
      ((2 ^ k : ℕ) : ℝ) ^ (1 / p) := by
    apply le_antisymm
    · let u0 : Fin (2 ^ k) → ℝ := e1 + (1 : ℝ) • Pi.single 0 1
      have hu0 : u0 ∈ cvpD := ⟨0, true, rfl⟩
      have hw0 : sylvesterHadamard k *ᵥ u0 ∈ hadamardCheckerboardLattice k :=
        mem_hadamardCheckerboardLattice_iff.mpr ⟨u0, hcvpD_mem u0 hu0, rfl⟩
      exact (distToLattice_le_lpNorm_sub p (hadamardTarget k) hw0).trans_eq (hcvpD_norm u0 hu0)
    · obtain ⟨w, hwL, hweq⟩ := exists_mem_lpNorm_sub_eq_distToLattice hp1 (hadamardTarget k) hL
      rw [← hweq]
      by_cases hex : ∃ u ∈ cvpD, w = sylvesterHadamard k *ᵥ u
      · obtain ⟨u, huD, rfl⟩ := hex
        exact (hcvpD_norm u huD).ge
      · push Not at hex
        exact (hstrict w hwL hex).le
  have hcvp_eq : cvpSet p (hadamardTarget k) (hadamardCheckerboardLattice k) =
      (fun u ↦ sylvesterHadamard k *ᵥ u) '' cvpD := by
    ext w
    rw [cvpSet_def, Set.mem_ofPred_eq, Set.mem_image, hdist_eq]
    constructor
    · rintro ⟨hwL, hwnorm⟩
      by_cases hex : ∃ u ∈ cvpD, w = sylvesterHadamard k *ᵥ u
      · obtain ⟨u, huD, rfl⟩ := hex
        exact ⟨u, huD, rfl⟩
      · push Not at hex
        linarith [hstrict w hwL hex]
    · rintro ⟨u, huD, rfl⟩
      exact ⟨mem_hadamardCheckerboardLattice_iff.mpr ⟨u, hcvpD_mem u huD, rfl⟩,
        hcvpD_norm u huD⟩
  have hcard : (cvpSet p (hadamardTarget k) (hadamardCheckerboardLattice k)).ncard = 2 * 2 ^ k := by
    rw [hcvp_eq, Set.ncard_image_of_injective _ (sylvesterHadamard_mulVec_injective k)]
    let f : Fin (2 ^ k) × Bool → Fin (2 ^ k) → ℝ :=
      fun ⟨i, s⟩ ↦ e1 + (if s then 1 else -1 : ℝ) • Pi.single i 1
    have hf_inj : Function.Injective f := by
      rintro ⟨i₁, s₁⟩ ⟨i₂, s₂⟩ heq
      have hdiff : (if s₁ then (1 : ℝ) else -1) • Pi.single i₁ (1 : ℝ) =
          (if s₂ then (1 : ℝ) else -1) • Pi.single i₂ (1 : ℝ) := add_left_cancel heq
      have hi : i₁ = i₂ := by
        by_contra hne
        have := congr_fun hdiff i₁
        simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, Pi.single_eq_of_ne hne,
          mul_zero, mul_one] at this
        cases s₁ <;> norm_num at this
      subst hi
      have hs : s₁ = s₂ := by
        have h0 := congr_fun hdiff i₁
        simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at h0
        cases s₁ <;> cases s₂
        · rfl
        · norm_num at h0
        · norm_num at h0
        · rfl
      exact Prod.ext rfl hs
    have hf_range : Set.range f = cvpD := by
      ext u
      simp only [Set.mem_range, Prod.exists, f, cvpD, Set.mem_ofPred_eq]
      tauto
    rw [← hf_range, Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  exact ⟨hdist_eq, hcard⟩

/-- Distance and CVP cardinality for the $\ell$-fold direct sum
$\mathcal{M}_{2^k}^\ell$ and target $\vec{t}_k^\ell$. -/
theorem distToLattice_and_ncard_cvpSet_directSum_hadamard {p : ℝ} (hp : 2 < p) (k ℓ : ℕ) :
    distToLattice p (repeatTarget ℓ (hadamardTarget k))
        (directSumLattice ℓ (hadamardCheckerboardLattice k)) =
        (((2 ^ k * ℓ : ℕ) : ℝ)) ^ (1 / p) ∧
      (cvpSet p (repeatTarget ℓ (hadamardTarget k))
        (directSumLattice ℓ (hadamardCheckerboardLattice k))).ncard = (2 * 2 ^ k) ^ ℓ := by
  have hp1 : 1 ≤ p := by linarith
  have hL := (isRankLattice_hadamardCheckerboardLattice k).isLattice
  obtain ⟨hdist1, hcvp1⟩ := distToLattice_and_ncard_cvpSet_hadamardCheckerboard hp k
  have hdist : distToLattice p (repeatTarget ℓ (hadamardTarget k))
      (directSumLattice ℓ (hadamardCheckerboardLattice k)) = (((2 ^ k * ℓ : ℕ) : ℝ)) ^ (1 / p) := by
    rw [distToLattice_directSumLattice hp1 hL (hadamardTarget k), hdist1, mul_comm,
      ← Real.mul_rpow (Nat.cast_nonneg (2 ^ k)) (Nat.cast_nonneg ℓ)]
    simp [Nat.cast_mul]
  have hcvp : (cvpSet p (repeatTarget ℓ (hadamardTarget k))
      (directSumLattice ℓ (hadamardCheckerboardLattice k))).ncard = (2 * 2 ^ k) ^ ℓ := by
    rw [ncard_cvpSet_directSumLattice hp1 hL (hadamardTarget k), hcvp1]
  exact ⟨hdist, hcvp⟩

/-- The exponential kissing-number growth base
$\alpha_{p, 2^k} =
\bigl(2 \cdot 2^k / \inf_{\tau > 0} e^{\tau 2^k} \Theta_p(\mathcal{M}_{2^k}, \tau)\bigr)^{1/2^k}$
from Corollary 5.5. -/
noncomputable def alphaDirectSum (p : ℝ) (k : ℕ) : ℝ :=
  (((2 * (2 ^ k : ℕ) : ℕ) : ℝ) /
    sInf (Set.range fun τ : {t : ℝ // 0 < t} ↦
      Real.exp (τ.1 * (2 ^ k : ℝ)) * latticeTheta p (hadamardCheckerboardLattice k) τ.1)) ^
    (1 / (2 ^ k : ℝ))

/-- Definitional equation for `alphaDirectSum`. -/
theorem alphaDirectSum_def (p : ℝ) (k : ℕ) :
    alphaDirectSum p k =
      (((2 * (2 ^ k : ℕ) : ℕ) : ℝ) /
        sInf (Set.range fun τ : {t : ℝ // 0 < t} ↦
          Real.exp (τ.1 * (2 ^ k : ℝ)) * latticeTheta p (hadamardCheckerboardLattice k) τ.1)) ^
        (1 / (2 ^ k : ℝ)) := by
  unfold alphaDirectSum; rfl

/-- Attainment of the denominator $\min_{\tau > 0} e^{\tau 2^k} \Theta_p(\mathcal{M}_{2^k}, \tau)$
for any $1 \le p$ and $k \in \mathbb{N}$. -/
theorem exists_pos_eq_sInf_hadamardTheta {p : ℝ} (hp : 1 ≤ p) (k : ℕ) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧
      Real.exp (τ₀ * (2 ^ k : ℝ)) * latticeTheta p (hadamardCheckerboardLattice k) τ₀ =
        sInf (Set.range fun τ : {t : ℝ // 0 < t} ↦
          Real.exp (τ.1 * (2 ^ k : ℝ)) * latticeTheta p (hadamardCheckerboardLattice k) τ.1) ∧
      ∀ τ : ℝ, 0 < τ →
        sInf (Set.range fun τ : {t : ℝ // 0 < t} ↦
          Real.exp (τ.1 * (2 ^ k : ℝ)) * latticeTheta p (hadamardCheckerboardLattice k) τ.1) ≤
          Real.exp (τ * (2 ^ k : ℝ)) * latticeTheta p (hadamardCheckerboardLattice k) τ := by
  have hp0 : 0 < p := by linarith
  have hL := isRankLattice_hadamardCheckerboardLattice k
  have hne : hadamardCheckerboardLattice k ≠ ⊥ := hL.ne_bot Nat.one_le_two_pow
  obtain ⟨τ₀, hτ₀, hmin, hsInf⟩ :=
    exists_pos_isMinOn_exp_mul_latticeTheta hp (r := ((2 ^ k : ℕ) : ℝ) ^ (1 / p))
      (by positivity) hL.isLattice hne
  have hrp : (((2 ^ k : ℕ) : ℝ) ^ (1 / p)) ^ p = (2 ^ k : ℝ) := by
    rw [← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hp0.ne', Real.rpow_one]
    norm_cast
  simp only [hrp] at hmin hsInf
  refine ⟨τ₀, hτ₀, hsInf, fun τ hτ ↦ ?_⟩
  rw [← hsInf]
  exact hmin τ hτ

theorem alphaDirectSum_pos {p : ℝ} (hp : 1 ≤ p) (k : ℕ) : 0 < alphaDirectSum p k := by
  obtain ⟨τ₀, hτ₀, hsInf, _⟩ := exists_pos_eq_sInf_hadamardTheta hp k
  have hL := (isRankLattice_hadamardCheckerboardLattice k).isLattice
  have hθ : 1 ≤ latticeTheta p (hadamardCheckerboardLattice k) τ₀ :=
    one_le_latticeTheta hp hτ₀ hL
  have hden_pos : 0 < Real.exp (τ₀ * (2 ^ k : ℝ)) *
      latticeTheta p (hadamardCheckerboardLattice k) τ₀ :=
    mul_pos (Real.exp_pos _) (lt_of_lt_of_le zero_lt_one hθ)
  rw [alphaDirectSum_def, ← hsInf]
  exact Real.rpow_pos_of_pos (div_pos (by positivity) hden_pos) _

/-- **Theorem 5.4 (`thm: general G and A`)**:
for any $p > 2$, $k \in \mathbb{N}$ ($m = 2^k$), and $\ell \ge 1$, with
$\mathcal{L} = \mathcal{M}_{2^k}^\ell$, $\vec{t} = \vec{t}_k^\ell$, and
$r = (2^k \ell)^{1/p}$,
we have $G(\mathcal{L}, \vec{t}, r) / A(\mathcal{L}, \vec{t}, r) \ge \alpha_{p, 2^k}^{2^k \ell}$. -/
theorem goodCount_div_annoyingCount_directSum_hadamard {p : ℝ} (hp : 2 < p) (k : ℕ) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) :
    let L := directSumLattice ℓ (hadamardCheckerboardLattice k)
    let t := repeatTarget ℓ (hadamardTarget k)
    let r : ℝ := (((2 ^ k * ℓ : ℕ) : ℝ)) ^ (1 / p)
    alphaDirectSum p k ^ (2 ^ k * ℓ) ≤
      (goodCount p L t r : ℝ) / (annoyingCount p L t r : ℝ) := by
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  have hL1 := isRankLattice_hadamardCheckerboardLattice k
  have hne1 : hadamardCheckerboardLattice k ≠ ⊥ := hL1.ne_bot Nat.one_le_two_pow
  have hL := isRankLattice_directSumLattice (m := 2 ^ k) (r := 2 ^ k) (ℓ := ℓ) hL1
  intro L t r
  have hr : 0 < r := by
    have hpos : 0 < 2 ^ k * ℓ := mul_pos (pow_pos two_pos k) hℓ
    positivity
  obtain ⟨hdist, hcvp_card⟩ := distToLattice_and_ncard_cvpSet_directSum_hadamard hp k ℓ
  have h2t : (2 : ℤ) • t ∈ L := mem_directSumLattice_iff.mpr fun j ↦ by
    simp only [t, unBlockVec_smul, unBlockVec_repeatTarget]
    exact (hadamardTarget_not_mem_and_two_smul_mem k).2
  obtain ⟨hAfin, hA_eq⟩ := annoyingCount_eq_openBallCount_of_two_smul_mem hp1 hL.isLattice h2t
    hdist.ge
  have hA_le_closed : openBallCount p (L : Set (Fin (2 ^ k * ℓ) → ℝ)) r ≤
      closedBallCount p (L : Set (Fin (2 ^ k * ℓ) → ℝ)) r :=
    openBallCount_le_closedBallCount hp0 hL.isLattice r
  have hclosed_lt := closedBallCount_directSumLattice_lt hp1 hr hℓ hL1.isLattice hne1
  obtain ⟨τ₀, hτ₀, hsInf, _⟩ := exists_pos_eq_sInf_hadamardTheta hp1 k
  have hrpow : r ^ p = (2 ^ k * ℓ : ℝ) := by
    dsimp only [r]
    rw [← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hp0.ne', Real.rpow_one]
    norm_cast
  have hS_le : sInf (Set.range fun τ : {s : ℝ // 0 < s} ↦
      Real.exp (τ.1 * r ^ p) * (latticeTheta p (hadamardCheckerboardLattice k) τ.1) ^ ℓ) ≤
      (sInf (Set.range fun τ : {s : ℝ // 0 < s} ↦
        Real.exp (τ.1 * (2 ^ k : ℝ)) *
          latticeTheta p (hadamardCheckerboardLattice k) τ.1)) ^ ℓ := by
    rw [← hsInf]
    have hbdd : BddBelow (Set.range fun τ : {s : ℝ // 0 < s} ↦
        Real.exp (τ.1 * r ^ p) * (latticeTheta p (hadamardCheckerboardLattice k) τ.1) ^ ℓ) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨⟨τ, hτ⟩, rfl⟩
      exact mul_nonneg (Real.exp_pos _).le (pow_nonneg (zero_le_one.trans
        (one_le_latticeTheta hp1 hτ hL1.isLattice)) ℓ)
    have hcs := csInf_le hbdd ⟨⟨τ₀, hτ₀⟩, rfl⟩
    refine hcs.trans_eq ?_
    dsimp only
    rw [mul_pow, ← Real.exp_nat_mul, hrpow]
    congr 2
    ring
  have hA_lt : (annoyingCount p L t r : ℝ) <
      (Real.exp (τ₀ * (2 ^ k : ℝ)) * latticeTheta p (hadamardCheckerboardLattice k) τ₀) ^ ℓ := by
    rw [hA_eq]
    have h1 : (openBallCount p (L : Set (Fin (2 ^ k * ℓ) → ℝ)) r : ℝ) ≤
        (closedBallCount p (L : Set (Fin (2 ^ k * ℓ) → ℝ)) r : ℝ) := by exact_mod_cast hA_le_closed
    exact h1.trans_lt (hclosed_lt.trans_le (hS_le.trans_eq (by rw [← hsInf])))
  have hA_pos : (0 : ℝ) < (annoyingCount p L t r : ℝ) := by
    exact_mod_cast one_le_annoyingCount hp0 hr hAfin
  have hG_eq : goodCount p L t r = (2 * 2 ^ k) ^ ℓ := by
    rw [goodCount_def, goodSet_def, ← hcvp_card, cvpSet_def, hdist]
  have hden_pos : 0 < Real.exp (τ₀ * (2 ^ k : ℝ)) *
      latticeTheta p (hadamardCheckerboardLattice k) τ₀ :=
    mul_pos (Real.exp_pos _)
      (lt_of_lt_of_le zero_lt_one (one_le_latticeTheta hp1 hτ₀ hL1.isLattice))
  have hpow_eq : alphaDirectSum p k ^ (2 ^ k * ℓ) =
      (((2 * (2 ^ k : ℕ) : ℕ) : ℝ) ^ ℓ) /
        (Real.exp (τ₀ * (2 ^ k : ℝ)) * latticeTheta p (hadamardCheckerboardLattice k) τ₀) ^ ℓ := by
    rw [alphaDirectSum_def, ← hsInf, pow_mul, ← Real.rpow_natCast _ (2 ^ k),
      ← Real.rpow_mul (div_pos (by positivity) hden_pos).le]
    have h2k : (1 / (2 ^ k : ℝ)) * ((2 ^ k : ℕ) : ℝ) = 1 := by
      have hne : (2 ^ k : ℝ) ≠ 0 := by positivity
      push_cast
      exact one_div_mul_cancel hne
    rw [h2k, Real.rpow_one, div_pow]
  rw [hpow_eq, hG_eq]
  push_cast
  rw [le_div_iff₀ hA_pos, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hden_pos ℓ)]
  exact mul_le_mul_of_nonneg_left hA_lt.le (by positivity)

/-- **Corollary 5.5 (`cor: alpha to kissing number`, part 1 — exact locally dense sublattice)**:
for any $p > 2$ and $k \in \mathbb{N}$, for all sufficiently large $\ell \in \mathbb{N}$
(with $n = 2^k \ell$), there exist a rank-$n$ sublattice
$\mathcal{M}' \le \mathcal{M}_{2^k}^\ell$ and $\vec{t}' \in \mathbb{R}^n$ forming a
$(p, n, \lceil \alpha_{p, 2^k}^n / 8 \rceil)$-exact locally dense lattice with
$\kappa_p(\mathcal{M}' + \mathbb{Z}\vec{t}') \ge \alpha_{p, 2^k}^n / 8$. -/
theorem exists_isExactLocallyDense_directSum_hadamard {p : ℝ} (hp : 2 < p) (k : ℕ) :
    ∀ᶠ ℓ : ℕ in atTop,
      let n : ℕ := 2 ^ k * ℓ
      ∃ (M' : Submodule ℤ (Fin n → ℝ)) (t' : Fin n → ℝ),
        M' ≤ directSumLattice ℓ (hadamardCheckerboardLattice k) ∧
        IsExactLocallyDense p n (Nat.ceil (alphaDirectSum p k ^ n / 8)) M' t' ∧
        (alphaDirectSum p k ^ n / 8 : ℝ) ≤
          (kissingNumber p (M' ⊔ Submodule.span ℤ {t'}) : ℝ) := by
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  by_cases hα : 1 < alphaDirectSum p k
  · have hpow : Tendsto (fun n : ℕ ↦ alphaDirectSum p k ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hα
    have hmul_ell : Tendsto (fun ℓ : ℕ ↦ 2 ^ k * ℓ) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦
        ⟨b, fun ℓ hℓ ↦ hℓ.trans (Nat.le_mul_of_pos_left ℓ (pow_pos two_pos k))⟩
    have hpow_ell : Tendsto (fun ℓ : ℕ ↦ alphaDirectSum p k ^ (2 ^ k * ℓ)) atTop atTop :=
      hpow.comp hmul_ell
    filter_upwards [eventually_ge_atTop 1, hpow_ell.eventually_ge_atTop 64] with ℓ hℓ h64
    intro n
    let L := directSumLattice ℓ (hadamardCheckerboardLattice k)
    let t := repeatTarget ℓ (hadamardTarget k)
    have hL : IsRankLattice n L := by
      simpa [L, n] using isRankLattice_directSumLattice (m := 2 ^ k) (r := 2 ^ k) (ℓ := ℓ)
        (isRankLattice_hadamardCheckerboardLattice k)
    have ht_span : t ∈ Submodule.span ℝ (L : Set (Fin n → ℝ)) := by
      have hsum : t = ∑ j : Fin ℓ, blockVec (fun j' : Fin ℓ ↦
          if j' = j then hadamardTarget k else 0) := by
        funext idx
        simp only [t, repeatTarget_apply, Finset.sum_apply, blockVec_apply]
        rw [Finset.sum_eq_single (finProdFinEquiv.symm idx).2]
        · rw [ite_eq_left rfl]
        · intro j' _ hj'; rw [ite_eq_right hj'.symm]; rfl
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      have h2mem : (2 : ℤ) • blockVec (fun j' : Fin ℓ ↦
          if j' = j then hadamardTarget k else 0) ∈ L := by
        rw [mem_directSumLattice_iff]
        intro j'
        simp only [unBlockVec_smul, unBlockVec_blockVec]
        by_cases hj : j' = j
        · subst hj; rw [ite_eq_left rfl]; exact (hadamardTarget_not_mem_and_two_smul_mem k).2
        · rw [ite_eq_right hj, smul_zero]; exact (hadamardCheckerboardLattice k).zero_mem
      have hsmul : ((1 / 2 : ℝ) • ((2 : ℤ) • blockVec (fun j' : Fin ℓ ↦
          if j' = j then hadamardTarget k else 0))) =
          blockVec (fun j' : Fin ℓ ↦ if j' = j then hadamardTarget k else 0) := by
        rw [← Int.cast_smul_eq_zsmul ℝ (2 : ℤ), Int.cast_ofNat, smul_smul]; norm_num
      rw [← hsmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span h2mem)
    have ht_not : t ∉ L := by
      intro hmem
      have h0 := (mem_directSumLattice_iff.mp hmem) ⟨0, hℓ⟩
      simp only [t, unBlockVec_repeatTarget] at h0
      exact (hadamardTarget_not_mem_and_two_smul_mem k).1 h0
    let r0 : ℝ := ((n : ℝ)) ^ (1 / p)
    have hr0 : 0 < r0 := by
      have hn_pos : 0 < n := mul_pos (pow_pos two_pos k) hℓ
      positivity
    obtain ⟨hdist, _⟩ := distToLattice_and_ncard_cvpSet_directSum_hadamard hp k ℓ
    have h2t : (2 : ℤ) • t ∈ L := mem_directSumLattice_iff.mpr fun j ↦ by
      simp only [t, unBlockVec_smul, unBlockVec_repeatTarget]
      exact (hadamardTarget_not_mem_and_two_smul_mem k).2
    obtain ⟨hAfin, _⟩ :=
      annoyingCount_eq_openBallCount_of_two_smul_mem hp1 hL.isLattice h2t hdist.ge
    have hA_pos : (0 : ℝ) < (annoyingCount p L t r0 : ℝ) := by
      exact_mod_cast one_le_annoyingCount hp0 hr0 hAfin
    have hGA_div := goodCount_div_annoyingCount_directSum_hadamard hp k hℓ
    have hGA_64 : 64 * annoyingCount p L t r0 ≤ goodCount p L t r0 := by
      have h64_div : (64 : ℝ) ≤ (goodCount p L t r0 : ℝ) / (annoyingCount p L t r0 : ℝ) :=
        h64.trans hGA_div
      exact_mod_cast (le_div_iff₀ hA_pos).mp h64_div
    obtain ⟨M', t', hle, hLD, hkn⟩ :=
      exists_isExactLocallyDense_of_sparsification hp1 hL ht_span ht_not hr0 hAfin hGA_64
    have hceil_le : Nat.ceil (alphaDirectSum p k ^ n / 8) ≤
        Nat.ceil ((goodCount p L t r0 : ℝ) / (8 * (annoyingCount p L t r0 : ℝ))) := by
      refine Nat.ceil_mono ?_
      have h8 : (goodCount p L t r0 : ℝ) / (8 * (annoyingCount p L t r0 : ℝ)) =
          ((goodCount p L t r0 : ℝ) / (annoyingCount p L t r0 : ℝ)) / 8 := by ring
      rw [h8]
      exact div_le_div_of_nonneg_right hGA_div (by norm_num)
    have hLD' : IsExactLocallyDense p n (Nat.ceil (alphaDirectSum p k ^ n / 8)) M' t' := by
      rcases (isExactLocallyDense_def _ _ _ _ _).mp hLD with
        ⟨hp', hn', hL', ht', hcvp', hdm', hmult'⟩
      exact (isExactLocallyDense_def _ _ _ _ _).mpr
        ⟨hp', hn', hL', ht', hceil_le.trans hcvp', hdm', hmult'⟩
    have hkn' : (alphaDirectSum p k ^ n / 8 : ℝ) ≤
        (kissingNumber p (M' ⊔ Submodule.span ℤ {t'}) : ℝ) := by
      have h1 : (Nat.ceil (alphaDirectSum p k ^ n / 8) : ℝ) ≤
          (kissingNumber p (M' ⊔ Submodule.span ℤ {t'}) : ℝ) := by
        exact_mod_cast (hceil_le.trans hkn)
      exact (Nat.le_ceil _).trans h1
    exact ⟨M', t', hle, hLD', hkn'⟩
  · push Not at hα
    have hα_pos : 0 < alphaDirectSum p k := alphaDirectSum_pos hp1 k
    filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
    intro n
    let L := directSumLattice ℓ (hadamardCheckerboardLattice k)
    have hn1 : 1 ≤ n := Nat.mul_pos (pow_pos two_pos k) hℓ
    have hL : IsRankLattice n L := by
      simpa [L, n] using isRankLattice_directSumLattice (m := 2 ^ k) (r := 2 ^ k) (ℓ := ℓ)
        (isRankLattice_hadamardCheckerboardLattice k)
    obtain ⟨M', t', N, _, hM'lt, _, _, _, hNgt, hLD⟩ :=
      exists_indexTwo_isExactLocallyDense_of_isRankLattice hp1 hn1 hL
    have h2kn : 2 ≤ kissingNumber p L := two_le_kissingNumber hp0 hL.isLattice (hL.ne_bot hn1)
    have hN2 : 2 ≤ N := by
      have h1_lt : (1 : ℝ) < (N : ℝ) := by
        have hkn1 : (1 : ℝ) ≤ (kissingNumber p L : ℝ) / 2 := by
          have : (2 : ℝ) ≤ (kissingNumber p L : ℝ) := by exact_mod_cast h2kn
          linarith
        exact hkn1.trans_lt hNgt
      exact_mod_cast h1_lt
    have hpow_le1 : alphaDirectSum p k ^ n ≤ 1 := pow_le_one₀ hα_pos.le hα
    have hceil_le1 : Nat.ceil (alphaDirectSum p k ^ n / 8) ≤ 1 :=
      Nat.ceil_le.mpr (by linarith)
    have hLD' : IsExactLocallyDense p n (Nat.ceil (alphaDirectSum p k ^ n / 8)) M' t' := by
      rcases (isExactLocallyDense_def _ _ _ _ _).mp hLD with
        ⟨hp', hn', hL', ht', hcvp', hdm', hmult'⟩
      exact (isExactLocallyDense_def _ _ _ _ _).mpr
        ⟨hp', hn', hL', ht', (hceil_le1.trans (by omega : 1 ≤ N)).trans hcvp', hdm', hmult'⟩
    have hkn' : (alphaDirectSum p k ^ n / 8 : ℝ) ≤
        (kissingNumber p (M' ⊔ Submodule.span ℤ {t'}) : ℝ) := by
      have hNkn : N ≤ kissingNumber p (M' ⊔ Submodule.span ℤ {t'}) :=
        (kissingNumber_sup_zspan_ge_of_isExactLocallyDense hLD).2.2
      have h2_le : (2 : ℝ) ≤ (kissingNumber p (M' ⊔ Submodule.span ℤ {t'}) : ℝ) := by
        exact_mod_cast (hN2.trans hNkn)
      linarith
    exact ⟨M', t', hM'lt.le, hLD', hkn'⟩

private lemma exists_isRankLattice_cast {n a b : ℕ} (hab : a = b)
    {L : Submodule ℤ (Fin a → ℝ)} (hL : IsRankLattice n L) :
    ∃ L' : Submodule ℤ (Fin b → ℝ), IsRankLattice n L' ∧
      ∀ p : ℝ, kissingNumber p L' = kissingNumber p L := by
  subst hab
  exact ⟨L, hL, fun _ ↦ rfl⟩

/-- **Corollary 5.5 (`cor: alpha to kissing number`, part 2 — explicit rank-$n$ lattice)**:
for any $p > 2$ and $k \in \mathbb{N}$, there exists a constant $c > 0$ (explicitly
$1 / (8 \cdot \alpha_{p, 2^k}^{2^k})$) such that for all sufficiently large $n \in \mathbb{N}$,
there exists a rank-$n$ lattice $\mathcal{L} \subseteq \mathbb{R}^n$ with
$\kappa_p(\mathcal{L}) \ge c \cdot \alpha_{p, 2^k}^n$. -/
theorem exists_lattice_eventually_ge_alphaDirectSum_pow {p : ℝ} (hp : 2 < p) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      ∃ L : Submodule ℤ (Fin n → ℝ), IsRankLattice n L ∧
        alphaDirectSum p k ^ n / (8 * alphaDirectSum p k ^ (2 ^ k)) ≤
          (kissingNumber p L : ℝ) := by
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  have hα_pos : 0 < alphaDirectSum p k := alphaDirectSum_pos hp1 k
  by_cases hα : 1 < alphaDirectSum p k
  · obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp (exists_isExactLocallyDense_directSum_hadamard hp k)
    let N₀ : ℕ := 2 ^ k * max 1 L₀
    filter_upwards [eventually_ge_atTop N₀] with n hn
    let ℓ : ℕ := n / (2 ^ k)
    have h2k_pos : 0 < 2 ^ k := pow_pos two_pos k
    have hℓ_ge : max 1 L₀ ≤ ℓ := Nat.le_div_iff_mul_le h2k_pos |>.mpr (by
      calc max 1 L₀ * 2 ^ k = 2 ^ k * max 1 L₀ := mul_comm _ _
        _ ≤ n := hn)
    have hℓ_L₀ : L₀ ≤ ℓ := (le_max_right 1 L₀).trans hℓ_ge
    have hℓ_1 : 1 ≤ ℓ := (le_max_left 1 L₀).trans hℓ_ge
    let n₀ : ℕ := 2 ^ k * ℓ
    have hn₀_pos : 1 ≤ n₀ := Nat.mul_pos h2k_pos hℓ_1
    have hn₀_le : n₀ ≤ n := Nat.mul_div_le n (2 ^ k)
    have hn_lt : n < n₀ + 2 ^ k := by
      have h := Nat.lt_div_mul_add (a := n) h2k_pos
      dsimp only [n₀, ℓ]; linarith
    obtain ⟨M', t', _, hLD, hkn⟩ := hL₀ ℓ hℓ_L₀
    let K : Submodule ℤ (Fin n₀ → ℝ) := M' ⊔ Submodule.span ℤ {t'}
    have hKlat : IsLattice K := isLattice_sup_zspan_of_isExactLocallyDense hLD
    obtain ⟨hlo, _⟩ := finrank_sup_zspan_bounds hLD
    have hle_amb : Module.finrank ℤ K ≤ n₀ := by
      have hsp : Submodule.span ℤ (K : Set (Fin n₀ → ℝ)) = K := Submodule.span_eq K
      have hdisc : DiscreteTopology (Submodule.span ℤ (K : Set (Fin n₀ → ℝ))) := by
        rw [hsp]; exact (isLattice_def _).mp hKlat
      have hfr := Real.finrank_eq_int_finrank_of_discrete (s := (K : Set (Fin n₀ → ℝ))) hdisc
      rw [Set.finrank, Set.finrank, (LinearEquiv.ofEq _ _ hsp).finrank_eq] at hfr
      rw [← hfr]
      simpa using Submodule.finrank_le (Submodule.span ℝ (K : Set (Fin n₀ → ℝ)))
    have hKrank : IsRankLattice n₀ K :=
      (isRankLattice_def _ _).mpr ⟨(isLattice_def _).mp hKlat, le_antisymm hle_amb hlo⟩
    obtain ⟨L', hL'rank, hL'kn⟩ := exists_rank_lattice_padding hp1 hn₀_pos hn₀_le hKrank
    obtain ⟨L, hLrank, hLkn⟩ := exists_isRankLattice_cast (Nat.add_sub_of_le hn₀_le) hL'rank
    refine ⟨L, hLrank, ?_⟩
    have hpow_le : alphaDirectSum p k ^ n ≤ alphaDirectSum p k ^ (n₀ + 2 ^ k) :=
      pow_le_pow_right₀ hα.le hn_lt.le
    have hkn_eq : (kissingNumber p L : ℝ) = (kissingNumber p K : ℝ) := by
      exact_mod_cast (hLkn p).trans hL'kn
    calc alphaDirectSum p k ^ n / (8 * alphaDirectSum p k ^ (2 ^ k))
        ≤ alphaDirectSum p k ^ (n₀ + 2 ^ k) / (8 * alphaDirectSum p k ^ (2 ^ k)) :=
          div_le_div_of_nonneg_right hpow_le (by positivity)
      _ = alphaDirectSum p k ^ n₀ / 8 := by
          rw [pow_add]; field_simp [hα_pos.ne']
      _ ≤ (kissingNumber p K : ℝ) := hkn
      _ = (kissingNumber p L : ℝ) := hkn_eq.symm
  · push Not at hα
    filter_upwards [eventually_ge_atTop (max 1 (2 ^ k))] with n hn
    have hn1 : 1 ≤ n := (le_max_left 1 (2 ^ k)).trans hn
    have h2k_le_n : 2 ^ k ≤ n := (le_max_right 1 (2 ^ k)).trans hn
    have hpow_le : alphaDirectSum p k ^ n ≤ alphaDirectSum p k ^ (2 ^ k) :=
      pow_le_pow_of_le_one hα_pos.le hα h2k_le_n
    have hden_pos : 0 < 8 * alphaDirectSum p k ^ (2 ^ k) := by positivity
    have hdiv_le : alphaDirectSum p k ^ n / (8 * alphaDirectSum p k ^ (2 ^ k)) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ hden_pos (by norm_num)]
      nlinarith
    have hZrank : IsRankLattice n (stdIntLattice n) := isRankLattice_stdIntLattice n
    have htwo : (2 : ℝ) ≤ (kissingNumber p (stdIntLattice n) : ℝ) := by
      exact_mod_cast two_le_kissingNumber hp0 hZrank.isLattice (hZrank.ne_bot hn1)
    exact ⟨stdIntLattice n, hZrank, by linarith⟩

/-- **Corollary 5.5 (`cor: alpha to kissing number`, part 2 — all-$n$ kissing number bound)**:
for any $p > 2$ and $k \in \mathbb{N}$, there exists a constant $c > 0$ (explicitly
$1 / (8 \cdot \alpha_{p, 2^k}^{2^k})$) such that
$\kappa_p(n) \ge c \cdot \alpha_{p, 2^k}^n$ for all sufficiently large $n \in \mathbb{N}$. -/
theorem maxKissingNumber_eventually_ge_alphaDirectSum_pow {p : ℝ} (hp : 2 < p) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      alphaDirectSum p k ^ n / (8 * alphaDirectSum p k ^ (2 ^ k)) ≤
        (maxKissingNumber p n : ℝ) := by
  have hp1 : 1 ≤ p := by linarith
  filter_upwards [exists_lattice_eventually_ge_alphaDirectSum_pow hp k] with n ⟨L, hL, hkn⟩
  exact hkn.trans (by exact_mod_cast kissingNumber_le_maxKissingNumber hp1 hL)

end HadamardDirectSum

end Papers.arxiv_2610_14380
