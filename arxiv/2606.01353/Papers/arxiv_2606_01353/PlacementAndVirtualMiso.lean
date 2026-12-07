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

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2606_01353.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-!
# Shared-Cache Placement and Virtual MISO Broadcast Decomposition

This module formalizes the user-grouping, shared-cache placement, active group scheduling, and
single-stream virtual MISO (V-MISO) zero-forcing delivery stages (Section III) together with the
concrete placement and V-MISO parameters of Example 1 in `arXiv:2606.01353v2`.

## Main declarations

- `Papers.arxiv_2606_01353.userGroupIndex`, `userGroupEquiv`, `userGroupOf`, `userGroup`:
  Partition of $K = \Delta P$ users into $P$ disjoint groups $\mathcal{U}_p = \{\ell P + p :
  \ell \in [\Delta]\}$ of cardinality $\Delta$.
- `Papers.arxiv_2606_01353.cacheSubfileSets`, `groupCachedSubfiles`, `userCachedSubfiles`:
  Subfile index collection $\mathsf{T} = \{\mathcal{T} \subseteq [P] : |\mathcal{T}| = s\}$ of
  size $\binom{P}{s}$, group-aligned cache contents $\mathcal{C}_{\mathcal{U}_p}$, per-group cache
  size $N \binom{P - 1}{s - 1}$, and exact memory identity $|\mathcal{C}_k| K = t N \binom{P}{s}$.
- `Papers.arxiv_2606_01353.activeGroupSets`, `activeUsersOfSet`:
  Active group sets $\mathsf{S} = \{\mathcal{S} \subseteq [P] : |\mathcal{S}| = s + 1\}$ and
  induced $\Omega$-user subsets $\mathcal{X}(\mathcal{S}) = \bigcup_{p \in \mathcal{S}}
  \mathcal{U}_p$, together with inter-group cache availability, desired-subfile uncachedness, and
  missing-subfile delivery bijections.
- `Papers.arxiv_2606_01353.virtualNullingMatrix`, `groupVirtualChannelMatrix`,
  `virtualZfBeamformer`, `virtualMisoTransmit`, `virtualCacheCancellation`:
  Stacked intra-group virtual nulling matrix $\hat{\mathbf{H}}_{\mathcal{U}_p \setminus \{k\}}$,
  nullspace dimension bound, unit-gain zero-forcing virtual beamformers on generic channels,
  V-MISO multicast signal $\hat{\mathbf{x}}(\mathcal{S})$, and exact virtual stream recovery via
  cached inter-group interference cancellation.
- `Papers.arxiv_2606_01353.example1_card_userGroup`, `example1_card_cacheSubfileSets`,
  `example1_card_groupCachedSubfiles`, `example1_card_activeUsers`:
  Verification of the 4-group user partition, 6 subfiles per file, 3 cached subfiles per file per
  group, and 18 active users per 3-group transmission for $(K, L, G, t, \Omega, \beta) =
  (24, 13, 2, 12, 18, 2)$.

## Source correspondence

- Section III, Placement algorithm (`Virtual_Decomposition_BC_MIMO.tex:46-65`):
  `userGroupIndex`, `userGroupEquiv`, `userGroupOf`, `userGroup` (eq. 5);
  `cacheSubfileSets` (eq. 6), `groupCachedSubfiles`, `userCachedSubfiles` (`eq:cache_group`).
- Section III, V-MISO setup and transmission (`Virtual_Decomposition_BC_MIMO.tex:68-96`):
  `activeGroupSets`, `activeUsersOfSet` (eq. 7), `virtualNullingMatrix` (eq. 9),
  `virtualZfBeamformer`, `virtualMisoTransmit` (`eq:vmiso_tx_n`), `virtualCacheCancellation`,
  `virtualMiso_linear_decodable`.
- Section III, Example 1 (`Virtual_Decomposition_BC_MIMO.tex:182-211`, `exmp1`):
  `example1_feasible`, `example1_card_userGroup`, `example1_card_cacheSubfileSets`,
  `example1_card_groupCachedSubfiles`, `example1_card_activeUsers`,
  `example1_desired_subfile_labels`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_01353

open scoped BigOperators Matrix

/-! ### User Grouping -/

/-- Upper bound $\ell P + p < K$ for any group $p \in \mathrm{Fin}\,P$ and intra-group index
$\ell \in \mathrm{Fin}\,\Delta$ when $K = \Delta P$. -/
theorem userGroupIndex_lt {K P Δ : ℕ} (hKP : K = Δ * P) (p : Fin P) (ℓ : Fin Δ) :
    ℓ.1 * P + p.1 < K := by
  have h1 : ℓ.1 + 1 ≤ Δ := Nat.succ_le_of_lt ℓ.isLt
  calc
    ℓ.1 * P + p.1 < ℓ.1 * P + P := Nat.add_lt_add_left p.isLt (ℓ.1 * P)
    _ = (ℓ.1 + 1) * P := by ring
    _ ≤ Δ * P := Nat.mul_le_mul_right P h1
    _ = K := hKP.symm

private lemma pos_of_fin_mul {K P Δ : ℕ} (hKP : K = Δ * P) (k : Fin K) :
    0 < P ∧ k.1 / P < Δ := by
  have hK : 0 < K := Nat.zero_lt_of_lt k.isLt
  have hP : 0 < P := by
    by_contra hP0
    have hP_eq : P = 0 := Nat.eq_zero_of_not_pos hP0
    rw [hP_eq, Nat.mul_zero] at hKP
    omega
  refine ⟨hP, ?_⟩
  rw [Nat.div_lt_iff_lt_mul hP]
  omega

/-- User index $\ell P + p \in \mathrm{Fin}\,K$ of the $\ell$-th member of virtual group $p$ when
$K = \Delta P$. -/
def userGroupIndex (K P Δ : ℕ) (hKP : K = Δ * P) (p : Fin P) (ℓ : Fin Δ) : Fin K :=
  ⟨ℓ.1 * P + p.1, userGroupIndex_lt hKP p ℓ⟩

lemma userGroupIndex_def (K P Δ : ℕ) (hKP : K = Δ * P) (p : Fin P) (ℓ : Fin Δ) :
    userGroupIndex K P Δ hKP p ℓ = ⟨ℓ.1 * P + p.1, userGroupIndex_lt hKP p ℓ⟩ := by
  rfl

@[simp]
lemma val_userGroupIndex (K P Δ : ℕ) (hKP : K = Δ * P) (p : Fin P) (ℓ : Fin Δ) :
    (userGroupIndex K P Δ hKP p ℓ).1 = ℓ.1 * P + p.1 := by
  rfl

/-- Bijection $\mathrm{Fin}\,P \times \mathrm{Fin}\,\Delta \simeq \mathrm{Fin}\,K$ decomposing each
user index $k < \Delta P$ into its residue group $k \bmod P$ and intra-group slot
$\lfloor k / P \rfloor$. -/
def userGroupEquiv (K P Δ : ℕ) (hKP : K = Δ * P) : Fin P × Fin Δ ≃ Fin K where
  toFun q := userGroupIndex K P Δ hKP q.1 q.2
  invFun k :=
    (⟨k.1 % P, Nat.mod_lt k.1 (pos_of_fin_mul hKP k).1⟩,
     ⟨k.1 / P, (pos_of_fin_mul hKP k).2⟩)
  left_inv := by
    rintro ⟨p, ℓ⟩
    have hP : 0 < P := Nat.zero_lt_of_lt p.isLt
    ext
    · simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.isLt]
    · simp only [val_userGroupIndex]
      rw [Nat.mul_comm ℓ.1 P, Nat.mul_add_div hP,
        (Nat.div_eq_zero_iff).mpr (Or.inr p.isLt), Nat.add_zero]
  right_inv := by
    intro k
    ext
    simp only [val_userGroupIndex]
    rw [Nat.mul_comm, Nat.div_add_mod]

@[simp]
lemma userGroupEquiv_apply (K P Δ : ℕ) (hKP : K = Δ * P) (q : Fin P × Fin Δ) :
    userGroupEquiv K P Δ hKP q = userGroupIndex K P Δ hKP q.1 q.2 := by
  rfl

@[simp]
lemma val_userGroupEquiv_symm_fst (K P Δ : ℕ) (hKP : K = Δ * P) (k : Fin K) :
    ((userGroupEquiv K P Δ hKP).symm k).1.1 = k.1 % P := by
  rfl

@[simp]
lemma val_userGroupEquiv_symm_snd (K P Δ : ℕ) (hKP : K = Δ * P) (k : Fin K) :
    ((userGroupEquiv K P Δ hKP).symm k).2.1 = k.1 / P := by
  rfl

/-- Injectivity of `userGroupIndex K P Δ hKP p` across intra-group indices $\ell \in
\mathrm{Fin}\,\Delta$. -/
theorem userGroupIndex_injective_right {K P Δ : ℕ} (hKP : K = Δ * P) (p : Fin P) :
    Function.Injective (userGroupIndex K P Δ hKP p) := by
  intro ℓ₁ ℓ₂ h
  have heq : userGroupEquiv K P Δ hKP (p, ℓ₁) = userGroupEquiv K P Δ hKP (p, ℓ₂) := h
  exact (Prod.mk.inj ((userGroupEquiv K P Δ hKP).injective heq)).2

/-- Group projection mapping each user $k \in \mathrm{Fin}\,K$ to its residue-class group
$k \bmod P \in \mathrm{Fin}\,P$ for $P \ge 1$. -/
def userGroupOf {K P : ℕ} (hP : 1 ≤ P) (k : Fin K) : Fin P :=
  ⟨k.1 % P, Nat.mod_lt k.1 hP⟩

lemma userGroupOf_def {K P : ℕ} (hP : 1 ≤ P) (k : Fin K) :
    userGroupOf hP k = ⟨k.1 % P, Nat.mod_lt k.1 hP⟩ := by
  rfl

@[simp]
lemma val_userGroupOf {K P : ℕ} (hP : 1 ≤ P) (k : Fin K) :
    (userGroupOf hP k).1 = k.1 % P := by
  rfl

@[simp]
theorem userGroupOf_userGroupIndex {K P Δ : ℕ} (hKP : K = Δ * P) (hP : 1 ≤ P)
    (p : Fin P) (ℓ : Fin Δ) :
    userGroupOf hP (userGroupIndex K P Δ hKP p ℓ) = p := by
  ext
  simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.isLt]

@[simp]
theorem userGroupEquiv_symm_fst {K P Δ : ℕ} (hKP : K = Δ * P) (hP : 1 ≤ P) (k : Fin K) :
    ((userGroupEquiv K P Δ hKP).symm k).1 = userGroupOf hP k := by
  ext
  rfl

/-- User group $\mathcal{U}_p = \{\ell P + p : \ell \in [\Delta]\} \subseteq \mathrm{Fin}\,K$
associated with group index $p \in \mathrm{Fin}\,P$. -/
def userGroup (K P Δ : ℕ) (hKP : K = Δ * P) (p : Fin P) : Finset (Fin K) :=
  (Finset.univ : Finset (Fin Δ)).image (userGroupIndex K P Δ hKP p)

lemma userGroup_def (K P Δ : ℕ) (hKP : K = Δ * P) (p : Fin P) :
    userGroup K P Δ hKP p =
      (Finset.univ : Finset (Fin Δ)).image (userGroupIndex K P Δ hKP p) := by
  rfl

/-- Membership in `userGroup K P Δ hKP p` holds iff the user has the form $\ell P + p$ for some
$\ell \in \mathrm{Fin}\,\Delta$. -/
theorem mem_userGroup_iff_exists {K P Δ : ℕ} (hKP : K = Δ * P) {p : Fin P} {k : Fin K} :
    k ∈ userGroup K P Δ hKP p ↔ ∃ ℓ : Fin Δ, userGroupIndex K P Δ hKP p ℓ = k := by
  simp [userGroup_def]

@[simp]
theorem userGroupIndex_mem_userGroup {K P Δ : ℕ} (hKP : K = Δ * P) (p : Fin P) (ℓ : Fin Δ) :
    userGroupIndex K P Δ hKP p ℓ ∈ userGroup K P Δ hKP p := by
  exact (mem_userGroup_iff_exists hKP).mpr ⟨ℓ, rfl⟩

/-- Every user group $\mathcal{U}_p$ has exact cardinality $\Delta$. -/
@[simp]
theorem card_userGroup (K P Δ : ℕ) (hKP : K = Δ * P) (p : Fin P) :
    (userGroup K P Δ hKP p).card = Δ := by
  rw [userGroup_def, Finset.card_image_of_injective _ (userGroupIndex_injective_right hKP p),
    Finset.card_univ, Fintype.card_fin]

/-- A user $k \in \mathrm{Fin}\,K$ belongs to $\mathcal{U}_p$ if and only if its residue group
`userGroupOf hP k` equals $p$. -/
theorem mem_userGroup_iff {K P Δ : ℕ} (hKP : K = Δ * P) (hP : 1 ≤ P) {p : Fin P} {k : Fin K} :
    k ∈ userGroup K P Δ hKP p ↔ userGroupOf hP k = p := by
  rw [mem_userGroup_iff_exists]
  constructor
  · rintro ⟨ℓ, rfl⟩
    exact userGroupOf_userGroupIndex hKP hP p ℓ
  · intro hk
    refine ⟨((userGroupEquiv K P Δ hKP).symm k).2, ?_⟩
    have hfst : ((userGroupEquiv K P Δ hKP).symm k).1 = p := by
      rw [userGroupEquiv_symm_fst hKP hP k, hk]
    have happly := (userGroupEquiv K P Δ hKP).apply_symm_apply k
    rw [userGroupEquiv_apply, hfst] at happly
    exact happly

/-- Distinct group indices $p_1 \ne p_2$ yield disjoint user groups $\mathcal{U}_{p_1}$ and
$\mathcal{U}_{p_2}$. -/
theorem disjoint_userGroup {K P Δ : ℕ} (hKP : K = Δ * P) {p₁ p₂ : Fin P} (hne : p₁ ≠ p₂) :
    Disjoint (userGroup K P Δ hKP p₁) (userGroup K P Δ hKP p₂) := by
  have hP : 1 ≤ P := Nat.succ_le_of_lt (Nat.zero_lt_of_lt p₁.isLt)
  rw [Finset.disjoint_left]
  intro k hk₁ hk₂
  rw [mem_userGroup_iff hKP hP] at hk₁ hk₂
  exact hne (hk₁.symm.trans hk₂)

/-- Pairwise disjointness of the family `userGroup K P Δ hKP` across all $p \in \mathrm{Fin}\,P$. -/
theorem pairwiseDisjoint_userGroup (K P Δ : ℕ) (hKP : K = Δ * P) :
    (↑(Finset.univ : Finset (Fin P)) : Set (Fin P)).PairwiseDisjoint (userGroup K P Δ hKP) := by
  intro p₁ _ p₂ _ hne
  exact disjoint_userGroup hKP hne

/-- The $P$ user groups $\mathcal{U}_p$ partition the full user set $\mathrm{Fin}\,K$. -/
@[simp]
theorem biUnion_univ_userGroup (K P Δ : ℕ) (hKP : K = Δ * P) :
    (Finset.univ : Finset (Fin P)).biUnion (userGroup K P Δ hKP) = Finset.univ := by
  ext k
  have hP : 1 ≤ P := Nat.succ_le_of_lt (pos_of_fin_mul hKP k).1
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  exact ⟨userGroupOf hP k, (mem_userGroup_iff hKP hP).mpr rfl⟩

/-! ### Shared-Cache Placement -/

/-- Collection $\mathsf{T} = \{\mathcal{T} \subseteq [P] : |\mathcal{T}| = s\}$ of $s$-element
group subsets labeling the subfiles of each library file. -/
def cacheSubfileSets (P s : ℕ) : Finset (Finset (Fin P)) :=
  (Finset.univ : Finset (Fin P)).powersetCard s

lemma cacheSubfileSets_def (P s : ℕ) :
    cacheSubfileSets P s = (Finset.univ : Finset (Fin P)).powersetCard s := by
  rfl

@[simp]
theorem mem_cacheSubfileSets_iff {P s : ℕ} {T : Finset (Fin P)} :
    T ∈ cacheSubfileSets P s ↔ T.card = s := by
  simp [cacheSubfileSets_def]

/-- Each file is partitioned into $|\mathsf{T}| = \binom{P}{s}$ subfiles. -/
@[simp]
theorem card_cacheSubfileSets (P s : ℕ) :
    (cacheSubfileSets P s).card = P.choose s := by
  simp [cacheSubfileSets_def]

/-- Group-level cache contents $\mathcal{C}_{\mathcal{U}_p} = \{(n, \mathcal{T}) \in [N] \times
\mathsf{T} : p \in \mathcal{T}\}$ shared by all users in $\mathcal{U}_p$. -/
def groupCachedSubfiles (P s N : ℕ) (p : Fin P) : Finset (Fin N × Finset (Fin P)) :=
  (Finset.univ : Finset (Fin N)) ×ˢ ((cacheSubfileSets P s).filter fun T ↦ p ∈ T)

lemma groupCachedSubfiles_def (P s N : ℕ) (p : Fin P) :
    groupCachedSubfiles P s N p =
      (Finset.univ : Finset (Fin N)) ×ˢ ((cacheSubfileSets P s).filter fun T ↦ p ∈ T) := by
  rfl

@[simp]
theorem mem_groupCachedSubfiles_iff {P s N : ℕ} {p : Fin P} {x : Fin N × Finset (Fin P)} :
    x ∈ groupCachedSubfiles P s N p ↔ x.2 ∈ cacheSubfileSets P s ∧ p ∈ x.2 := by
  simp [groupCachedSubfiles_def]

@[simp]
theorem groupCachedSubfiles_zero (P N : ℕ) (p : Fin P) :
    groupCachedSubfiles P 0 N p = ∅ := by
  ext ⟨n, T⟩
  simp only [mem_groupCachedSubfiles_iff, mem_cacheSubfileSets_iff, Finset.card_eq_zero,
    Finset.notMem_empty, iff_false]
  rintro ⟨rfl, hp⟩
  exact Finset.notMem_empty p hp

/-- User-level cache placement $\mathcal{C}_k = \mathcal{C}_{\mathcal{U}_p}$ assigning each user
$k \in \mathcal{U}_p$ its group's shared subfile set. -/
def userCachedSubfiles {K P : ℕ} (hP : 1 ≤ P) (s N : ℕ) (k : Fin K) :
    Finset (Fin N × Finset (Fin P)) :=
  groupCachedSubfiles P s N (userGroupOf hP k)

lemma userCachedSubfiles_def {K P : ℕ} (hP : 1 ≤ P) (s N : ℕ) (k : Fin K) :
    userCachedSubfiles hP s N k = groupCachedSubfiles P s N (userGroupOf hP k) := by
  rfl

/-- Every user $k \in \mathcal{U}_p$ has cache equal to `groupCachedSubfiles P s N p`. -/
theorem userCachedSubfiles_eq_of_mem_userGroup {K P Δ : ℕ} (hKP : K = Δ * P) (hP : 1 ≤ P)
    (s N : ℕ) {p : Fin P} {k : Fin K} (hk : k ∈ userGroup K P Δ hKP p) :
    userCachedSubfiles hP s N k = groupCachedSubfiles P s N p := by
  rw [userCachedSubfiles_def, (mem_userGroup_iff hKP hP).mp hk]

/-- Group-aligned cache placement: any two users $k_1, k_2 \in \mathcal{U}_p$ in the same group
store identical subfile sets. -/
theorem userCachedSubfiles_eq_of_same_group {K P Δ : ℕ} (hKP : K = Δ * P) (hP : 1 ≤ P)
    (s N : ℕ) {p : Fin P} {k₁ k₂ : Fin K}
    (hk₁ : k₁ ∈ userGroup K P Δ hKP p) (hk₂ : k₂ ∈ userGroup K P Δ hKP p) :
    userCachedSubfiles hP s N k₁ = userCachedSubfiles hP s N k₂ := by
  rw [userCachedSubfiles_eq_of_mem_userGroup hKP hP s N hk₁,
    userCachedSubfiles_eq_of_mem_userGroup hKP hP s N hk₂]

private lemma card_filter_mem_cacheSubfileSets {P s : ℕ} (hs : 1 ≤ s) (p : Fin P) :
    ((cacheSubfileSets P s).filter fun T ↦ p ∈ T).card = (P - 1).choose (s - 1) := by
  have hbij :
      ((cacheSubfileSets P s).filter fun T ↦ p ∈ T).card =
        (((Finset.univ : Finset (Fin P)).erase p).powersetCard (s - 1)).card := by
    refine Finset.card_bij (fun T _ ↦ T.erase p) ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter, mem_cacheSubfileSets_iff] at hT
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hx
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
      · rw [Finset.card_erase_of_mem hT.2, hT.1]
    · intro T₁ hT₁ T₂ hT₂ heq
      simp only [Finset.mem_filter] at hT₁ hT₂
      rw [← Finset.insert_erase hT₁.2, ← Finset.insert_erase hT₂.2, heq]
    · intro U hU
      rw [Finset.mem_powersetCard] at hU
      have hpU : p ∉ U := fun hp ↦ (Finset.mem_erase.mp (hU.1 hp)).1 rfl
      refine ⟨insert p U, ?_, Finset.erase_insert hpU⟩
      simp only [Finset.mem_filter, mem_cacheSubfileSets_iff]
      refine ⟨?_, Finset.mem_insert_self p U⟩
      rw [Finset.card_insert_of_notMem hpU, hU.2]
      omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ p),
    Finset.card_univ, Fintype.card_fin]

/-- Exact group cache cardinality $|\mathcal{C}_{\mathcal{U}_p}| = N \binom{P - 1}{s - 1}$ for
$1 \le s$. -/
theorem card_groupCachedSubfiles {P s : ℕ} (hs : 1 ≤ s) (N : ℕ) (p : Fin P) :
    (groupCachedSubfiles P s N p).card = N * (P - 1).choose (s - 1) := by
  rw [groupCachedSubfiles_def, Finset.card_product, Finset.card_univ, Fintype.card_fin,
    card_filter_mem_cacheSubfileSets hs p]

/-- Exact cache memory budget identity $|\mathcal{C}_k| \cdot K = t N \binom{P}{s}$ for all
$s \in \mathbb{N}$ (including $s = 0$ and all $s \le P$) whenever $K = \Delta P$ and
$t = \Delta s$. -/
theorem card_userCachedSubfiles_mul {K P Δ t s N : ℕ} (hP : 1 ≤ P) (hKP : K = Δ * P)
    (hts : t = Δ * s) (k : Fin K) :
    (userCachedSubfiles hP s N k).card * K = t * N * P.choose s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · simp [userCachedSubfiles_def, hts]
  · have hcard :
        (userCachedSubfiles hP s N k).card = N * (P - 1).choose (s - 1) := by
      rw [userCachedSubfiles_def, card_groupCachedSubfiles hs_pos N (userGroupOf hP k)]
    have hchoose : P * (P - 1).choose (s - 1) = P.choose s * s := by
      have h1 := Nat.add_one_mul_choose_eq (P - 1) (s - 1)
      have hP1 : P - 1 + 1 = P := Nat.sub_add_cancel hP
      have hs1 : s - 1 + 1 = s := Nat.sub_add_cancel hs_pos
      rw [hP1, hs1] at h1
      exact h1
    calc
      (userCachedSubfiles hP s N k).card * K
          = N * (P - 1).choose (s - 1) * (Δ * P) := by rw [hcard, hKP]
      _ = Δ * N * (P * (P - 1).choose (s - 1)) := by ring
      _ = Δ * N * (P.choose s * s) := by rw [hchoose]
      _ = (Δ * s) * N * P.choose s := by ring
      _ = t * N * P.choose s := by rw [hts]

/-! ### Active Group Sets and Induced Virtual User Subsets -/

/-- Collection $\mathsf{S} = \{\mathcal{S} \subseteq [P] : |\mathcal{S}| = s + 1\}$ of active
group sets scheduled during delivery. -/
def activeGroupSets (P s : ℕ) : Finset (Finset (Fin P)) :=
  (Finset.univ : Finset (Fin P)).powersetCard (s + 1)

lemma activeGroupSets_def (P s : ℕ) :
    activeGroupSets P s = (Finset.univ : Finset (Fin P)).powersetCard (s + 1) := by
  rfl

@[simp]
theorem mem_activeGroupSets_iff {P s : ℕ} {S : Finset (Fin P)} :
    S ∈ activeGroupSets P s ↔ S.card = s + 1 := by
  simp [activeGroupSets_def]

/-- Total number of scheduled transmissions $|\mathsf{S}| = \binom{P}{s + 1}$. -/
@[simp]
theorem card_activeGroupSets (P s : ℕ) :
    (activeGroupSets P s).card = P.choose (s + 1) := by
  simp [activeGroupSets_def]

/-- Nonemptiness of the delivery schedule `activeGroupSets P s` when $s + 1 \le P$. -/
theorem activeGroupSets_nonempty {P s : ℕ} (hsP : s + 1 ≤ P) :
    (activeGroupSets P s).Nonempty := by
  rw [← Finset.card_pos, card_activeGroupSets]
  exact Nat.choose_pos hsP

/-- Active virtual-user subset $\mathcal{X}(\mathcal{S}) = \bigcup_{p \in \mathcal{S}}
\mathcal{U}_p \subseteq \mathrm{Fin}\,K$ served in transmission $\mathcal{S}$. -/
def activeUsersOfSet (K P Δ : ℕ) (hKP : K = Δ * P) (S : Finset (Fin P)) : Finset (Fin K) :=
  S.biUnion (userGroup K P Δ hKP)

lemma activeUsersOfSet_def (K P Δ : ℕ) (hKP : K = Δ * P) (S : Finset (Fin P)) :
    activeUsersOfSet K P Δ hKP S = S.biUnion (userGroup K P Δ hKP) := by
  rfl

/-- Membership in $\mathcal{X}(\mathcal{S})$ holds iff $k \in \mathcal{U}_p$ for some active group
$p \in \mathcal{S}$. -/
theorem mem_activeUsersOfSet_iff_exists {K P Δ : ℕ} (hKP : K = Δ * P)
    {S : Finset (Fin P)} {k : Fin K} :
    k ∈ activeUsersOfSet K P Δ hKP S ↔ ∃ p ∈ S, k ∈ userGroup K P Δ hKP p := by
  simp [activeUsersOfSet_def]

/-- Membership in $\mathcal{X}(\mathcal{S})$ holds iff user $k$'s group projection lies in
$\mathcal{S}$. -/
theorem mem_activeUsersOfSet_iff {K P Δ : ℕ} (hKP : K = Δ * P) (hP : 1 ≤ P)
    {S : Finset (Fin P)} {k : Fin K} :
    k ∈ activeUsersOfSet K P Δ hKP S ↔ userGroupOf hP k ∈ S := by
  rw [mem_activeUsersOfSet_iff_exists]
  constructor
  · rintro ⟨p, hpS, hk⟩
    rwa [(mem_userGroup_iff hKP hP).mp hk]
  · intro hpS
    exact ⟨userGroupOf hP k, hpS, (mem_userGroup_iff hKP hP).mpr rfl⟩

/-- Cardinality of $\mathcal{X}(\mathcal{S})$ for any subset $\mathcal{S} \subseteq [P]$ equals
$\Delta |\mathcal{S}|$. -/
@[simp]
theorem card_activeUsersOfSet (K P Δ : ℕ) (hKP : K = Δ * P) (S : Finset (Fin P)) :
    (activeUsersOfSet K P Δ hKP S).card = Δ * S.card := by
  rw [activeUsersOfSet_def, Finset.card_biUnion]
  · simp [Nat.mul_comm]
  · intro p₁ _ p₂ _ hne
    exact disjoint_userGroup hKP hne

/-- Every active group set $\mathcal{S} \in \mathsf{S}$ induces an active user subset
$\mathcal{X}(\mathcal{S})$ of exact size $\Delta (s + 1)$. -/
theorem card_activeUsersOfSet_of_mem {K P Δ s : ℕ} (hKP : K = Δ * P) {S : Finset (Fin P)}
    (hS : S ∈ activeGroupSets P s) :
    (activeUsersOfSet K P Δ hKP S).card = Δ * (s + 1) := by
  rw [card_activeUsersOfSet, mem_activeGroupSets_iff.mp hS]

/-- When $t = \Delta s$ and $\Omega = t + \Delta$, every $\mathcal{S} \in \mathsf{S}$ serves
exactly $\Omega$ users. -/
theorem card_activeUsersOfSet_eq_omega {K P Δ t s Ω : ℕ} (hKP : K = Δ * P) (hts : t = Δ * s)
    (hΩ : Ω = t + Δ) {S : Finset (Fin P)} (hS : S ∈ activeGroupSets P s) :
    (activeUsersOfSet K P Δ hKP S).card = Ω := by
  rw [card_activeUsersOfSet_of_mem hKP hS, hΩ, hts]
  ring

/-- Inter-group side-information availability: for distinct groups $p \ne p'$ in an active set
$\mathcal{S} \in \mathsf{S}$, the subfile label $\mathcal{S} \setminus \{p'\}$ belongs to
$\mathsf{T}$ and contains $p$. -/
theorem interGroup_erase_mem_cacheSubfileSets {P s : ℕ} {S : Finset (Fin P)}
    (hS : S ∈ activeGroupSets P s) {p p' : Fin P}
    (hp : p ∈ S) (hp' : p' ∈ S) (hne : p ≠ p') :
    S.erase p' ∈ cacheSubfileSets P s ∧ p ∈ S.erase p' := by
  refine ⟨?_, Finset.mem_erase.mpr ⟨hne, hp⟩⟩
  rw [mem_cacheSubfileSets_iff, Finset.card_erase_of_mem hp', mem_activeGroupSets_iff.mp hS]
  omega

/-- Every subfile $(n, \mathcal{S} \setminus \{p'\})$ transmitted for another group $p' \ne p$ in
$\mathcal{S} \in \mathsf{S}$ is available in the local cache of any user $k \in \mathcal{U}_p$. -/
theorem interGroup_subfile_mem_userCachedSubfiles {K P Δ s N : ℕ} (hKP : K = Δ * P) (hP : 1 ≤ P)
    {S : Finset (Fin P)} (hS : S ∈ activeGroupSets P s) {p p' : Fin P}
    (hp : p ∈ S) (hp' : p' ∈ S) (hne : p ≠ p') {k : Fin K}
    (hk : k ∈ userGroup K P Δ hKP p) (n : Fin N) :
    (n, S.erase p') ∈ userCachedSubfiles hP s N k := by
  rw [userCachedSubfiles_eq_of_mem_userGroup hKP hP s N hk, mem_groupCachedSubfiles_iff]
  exact interGroup_erase_mem_cacheSubfileSets hS hp hp' hne

/-- Desired-subfile uncachedness: for $p \in \mathcal{S}$ with $\mathcal{S} \in \mathsf{S}$, the
subfile label $\mathcal{S} \setminus \{p\}$ belongs to $\mathsf{T}$ and omits $p$. -/
theorem desired_erase_mem_cacheSubfileSets {P s : ℕ} {S : Finset (Fin P)}
    (hS : S ∈ activeGroupSets P s) {p : Fin P} (hp : p ∈ S) :
    S.erase p ∈ cacheSubfileSets P s ∧ p ∉ S.erase p := by
  refine ⟨?_, Finset.notMem_erase p S⟩
  rw [mem_cacheSubfileSets_iff, Finset.card_erase_of_mem hp, mem_activeGroupSets_iff.mp hS]
  omega

/-- The desired subfile $(n, \mathcal{S} \setminus \{p\})$ delivered to $k \in \mathcal{U}_p$ in
any group set $\mathcal{S}$ is uncached at user $k$. -/
theorem desired_subfile_not_mem_userCachedSubfiles {K P Δ s N : ℕ} (hKP : K = Δ * P) (hP : 1 ≤ P)
    (S : Finset (Fin P)) {p : Fin P} {k : Fin K} (hk : k ∈ userGroup K P Δ hKP p) (n : Fin N) :
    (n, S.erase p) ∉ userCachedSubfiles hP s N k := by
  rw [userCachedSubfiles_eq_of_mem_userGroup hKP hP s N hk, mem_groupCachedSubfiles_iff]
  intro hmem
  exact Finset.notMem_erase p S hmem.2

/-- Missing-subfile delivery bijection: any subfile label $\mathcal{T} \in \mathsf{T}$ missing
from group $p$'s cache ($p \notin \mathcal{T}$) uniquely determines the active set
$\mathcal{S} = \{p\} \cup \mathcal{T} \in \mathsf{S}$ delivering $\mathcal{T}$ to group $p$. -/
theorem insert_mem_activeGroupSets_of_notMem {P s : ℕ} {T : Finset (Fin P)}
    (hT : T ∈ cacheSubfileSets P s) {p : Fin P} (hp : p ∉ T) :
    insert p T ∈ activeGroupSets P s ∧ p ∈ insert p T ∧ (insert p T).erase p = T := by
  refine ⟨?_, Finset.mem_insert_self p T, Finset.erase_insert hp⟩
  rw [mem_activeGroupSets_iff, Finset.card_insert_of_notMem hp, mem_cacheSubfileSets_iff.mp hT]

/-- Complete virtual subfile coverage: for every user $k$, file $n$, and subfile label
$\mathcal{T} \in \mathsf{T}$, either $(n, \mathcal{T})$ is locally cached at user $k$ or it is
delivered to user $k$ in a scheduled active group set $\mathcal{S} \in \mathsf{S}$. -/
theorem cached_or_delivered_activeGroupSet {K P Δ s N : ℕ} (hKP : K = Δ * P) (hP : 1 ≤ P)
    (k : Fin K) (n : Fin N) {T : Finset (Fin P)} (hT : T ∈ cacheSubfileSets P s) :
    (n, T) ∈ userCachedSubfiles hP s N k ∨
      ∃ S ∈ activeGroupSets P s,
        k ∈ activeUsersOfSet K P Δ hKP S ∧ S.erase (userGroupOf hP k) = T := by
  by_cases hp : userGroupOf hP k ∈ T
  · left
    rw [userCachedSubfiles_def, mem_groupCachedSubfiles_iff]
    exact ⟨hT, hp⟩
  · right
    obtain ⟨hins, hp_ins, herase⟩ := insert_mem_activeGroupSets_of_notMem hT hp
    exact ⟨insert (userGroupOf hP k) T, hins,
      (mem_activeUsersOfSet_iff hKP hP).mpr hp_ins, herase⟩

/-! ### V-MISO Network and Single-Stream Zero-Forcing Transmission -/

/-- Stacked intra-group virtual nulling matrix $\hat{\mathbf{H}}_{\mathcal{U}_p \setminus \{k\}}
\in \mathbb{C}^{(\Delta - 1) \times \Delta}$ collecting the $1 \times \Delta$ virtual channel rows
of all other users $k' \in \mathcal{U}_p \setminus \{k\}$ in group $p$. -/
def virtualNullingMatrix (K P Δ : ℕ) (hKP : K = Δ * P)
    (hVirt : Fin K → Matrix (Fin 1) (Fin Δ) ℂ) (p : Fin P) (k : Fin K) :
    Matrix ((userGroup K P Δ hKP p).erase k) (Fin Δ) ℂ :=
  fun k' l ↦ hVirt k'.1 0 l

lemma virtualNullingMatrix_def (K P Δ : ℕ) (hKP : K = Δ * P)
    (hVirt : Fin K → Matrix (Fin 1) (Fin Δ) ℂ) (p : Fin P) (k : Fin K) :
    virtualNullingMatrix K P Δ hKP hVirt p k = fun k' l ↦ hVirt k'.1 0 l := by
  rfl

@[simp]
lemma virtualNullingMatrix_apply (K P Δ : ℕ) (hKP : K = Δ * P)
    (hVirt : Fin K → Matrix (Fin 1) (Fin Δ) ℂ) (p : Fin P) (k : Fin K)
    (k' : (userGroup K P Δ hKP p).erase k) (l : Fin Δ) :
    virtualNullingMatrix K P Δ hKP hVirt p k k' l = hVirt k'.1 0 l := by
  rfl

/-- For any user $k \in \mathcal{U}_p$, the intra-group virtual nulling set
$\mathcal{U}_p \setminus \{k\}$ has exact cardinality $\Delta - 1$. -/
theorem card_erase_userGroup {K P Δ : ℕ} (hKP : K = Δ * P) {p : Fin P} {k : Fin K}
    (hk : k ∈ userGroup K P Δ hKP p) :
    ((userGroup K P Δ hKP p).erase k).card = Δ - 1 := by
  rw [Finset.card_erase_of_mem hk, card_userGroup]

/-- A beamforming vector $\mathbf{w} \in \mathbb{C}^\Delta$ lies in the kernel of
`virtualNullingMatrix` iff it nulls the virtual channel of every $k' \in \mathcal{U}_p \setminus
\{k\}$. -/
theorem mem_ker_virtualNullingMatrix_iff {K P Δ : ℕ} (hKP : K = Δ * P)
    (hVirt : Fin K → Matrix (Fin 1) (Fin Δ) ℂ) (p : Fin P) (k : Fin K) (w : Fin Δ → ℂ) :
    w ∈ LinearMap.ker (virtualNullingMatrix K P Δ hKP hVirt p k).mulVecLin ↔
      ∀ k' ∈ (userGroup K P Δ hKP p).erase k, (hVirt k' *ᵥ w) 0 = 0 := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  constructor
  · intro hw k' hk'
    simpa [Matrix.mulVec, dotProduct] using hw ⟨k', hk'⟩
  · intro hw ⟨k', hk'⟩
    simpa [Matrix.mulVec, dotProduct] using hw k' hk'

/-- Dimension counting for intra-group V-MISO nulling: for any $k \in \mathcal{U}_p$ (which implies
$1 \le \Delta$), the nullspace of $\hat{\mathbf{H}}_{\mathcal{U}_p \setminus \{k\}}$ over
$\mathbb{C}$ has dimension at least $1$. -/
theorem one_le_finrank_ker_virtualNullingMatrix {K P Δ : ℕ} (hKP : K = Δ * P)
    (hVirt : Fin K → Matrix (Fin 1) (Fin Δ) ℂ) {p : Fin P} {k : Fin K}
    (hk : k ∈ userGroup K P Δ hKP p) :
    1 ≤ Module.finrank ℂ (LinearMap.ker (virtualNullingMatrix K P Δ hKP hVirt p k).mulVecLin) := by
  set M := (virtualNullingMatrix K P Δ hKP hVirt p k).mulVecLin
  have hΔ : 1 ≤ Δ := by
    rw [← card_userGroup K P Δ hKP p]
    exact Finset.card_pos.mpr ⟨k, hk⟩
  have hdim : Module.finrank ℂ (LinearMap.range M) + Module.finrank ℂ (LinearMap.ker M) = Δ := by
    simpa using LinearMap.finrank_range_add_finrank_ker M
  have hrange : Module.finrank ℂ (LinearMap.range M) ≤ Δ - 1 := by
    calc
      Module.finrank ℂ (LinearMap.range M)
          ≤ Module.finrank ℂ (((userGroup K P Δ hKP p).erase k) → ℂ) :=
        Submodule.finrank_le (LinearMap.range M)
      _ = Δ - 1 := by
        rw [Module.finrank_pi, Fintype.card_coe, card_erase_userGroup hKP hk]
  omega

/-- Square $\Delta \times \Delta$ virtual channel matrix stacking all $\Delta$ virtual channel rows
of group $\mathcal{U}_p$. -/
def groupVirtualChannelMatrix (K P Δ : ℕ) (hKP : K = Δ * P)
    (hVirt : Fin K → Matrix (Fin 1) (Fin Δ) ℂ) (p : Fin P) : Matrix (Fin Δ) (Fin Δ) ℂ :=
  fun ℓ l ↦ hVirt (userGroupIndex K P Δ hKP p ℓ) 0 l

lemma groupVirtualChannelMatrix_def (K P Δ : ℕ) (hKP : K = Δ * P)
    (hVirt : Fin K → Matrix (Fin 1) (Fin Δ) ℂ) (p : Fin P) :
    groupVirtualChannelMatrix K P Δ hKP hVirt p =
      fun ℓ l ↦ hVirt (userGroupIndex K P Δ hKP p ℓ) 0 l := by
  rfl

@[simp]
lemma groupVirtualChannelMatrix_apply (K P Δ : ℕ) (hKP : K = Δ * P)
    (hVirt : Fin K → Matrix (Fin 1) (Fin Δ) ℂ) (p : Fin P) (ℓ l : Fin Δ) :
    groupVirtualChannelMatrix K P Δ hKP hVirt p ℓ l =
      hVirt (userGroupIndex K P Δ hKP p ℓ) 0 l := by
  rfl

/-- Under `IsGenericMimoChannel 1 Δ hVirt`, the square group channel matrix of every group
$\mathcal{U}_p$ has invertible determinant over $\mathbb{C}$. -/
theorem isUnit_det_groupVirtualChannelMatrix {K P Δ : ℕ} (hKP : K = Δ * P)
    {hVirt : Fin K → Matrix (Fin 1) (Fin Δ) ℂ} (hH : IsGenericMimoChannel 1 Δ hVirt)
    (p : Fin P) :
    IsUnit (Matrix.det (groupVirtualChannelMatrix K P Δ hKP hVirt p)) := by
  rw [isGenericMimoChannel_def] at hH
  let r : Fin Δ ↪ Fin K × Fin 1 :=
    ⟨fun ℓ ↦ (userGroupIndex K P Δ hKP p ℓ, 0), fun ℓ₁ ℓ₂ h ↦
      userGroupIndex_injective_right hKP p (congrArg Prod.fst h)⟩
  have hlin : LinearIndependent ℂ (groupVirtualChannelMatrix K P Δ hKP hVirt p).row :=
    hH Δ le_rfl r
  have hinj : Function.Injective (groupVirtualChannelMatrix K P Δ hKP hVirt p)ᵀ.mulVec :=
    Matrix.mulVec_injective_iff.mpr hlin
  have hunitT : IsUnit (groupVirtualChannelMatrix K P Δ hKP hVirt p)ᵀ :=
    Matrix.mulVec_injective_iff_isUnit.mp hinj
  rw [← Matrix.det_transpose]
  exact (Matrix.isUnit_iff_isUnit_det _).mp hunitT

/-- Unit-gain intra-group zero-forcing virtual beamforming vector $\mathbf{w}_{\mathcal{U}_p
\setminus \{k\}} \in \mathbb{C}^\Delta$ associated with user $k \in \mathcal{U}_p$. -/
noncomputable def virtualZfBeamformer (K P Δ : ℕ) (hKP : K = Δ * P)
    (hVirt : Fin K → Matrix (Fin 1) (Fin Δ) ℂ) (p : Fin P) (k : Fin K) : Fin Δ → ℂ :=
  (groupVirtualChannelMatrix K P Δ hKP hVirt p)⁻¹ *ᵥ
    Pi.single ((userGroupEquiv K P Δ hKP).symm k).2 1

lemma virtualZfBeamformer_def (K P Δ : ℕ) (hKP : K = Δ * P)
    (hVirt : Fin K → Matrix (Fin 1) (Fin Δ) ℂ) (p : Fin P) (k : Fin K) :
    virtualZfBeamformer K P Δ hKP hVirt p k =
      (groupVirtualChannelMatrix K P Δ hKP hVirt p)⁻¹ *ᵥ
        Pi.single ((userGroupEquiv K P Δ hKP).symm k).2 1 := by
  rfl

private lemma userGroupIndex_symm_snd_of_mem {K P Δ : ℕ} (hKP : K = Δ * P)
    {p : Fin P} {k : Fin K} (hk : k ∈ userGroup K P Δ hKP p) :
    userGroupIndex K P Δ hKP p ((userGroupEquiv K P Δ hKP).symm k).2 = k := by
  have hP : 1 ≤ P := Nat.succ_le_of_lt (Nat.zero_lt_of_lt p.isLt)
  have hfst : ((userGroupEquiv K P Δ hKP).symm k).1 = p := by
    rw [userGroupEquiv_symm_fst hKP hP k, (mem_userGroup_iff hKP hP).mp hk]
  have h := (userGroupEquiv K P Δ hKP).apply_symm_apply k
  rw [userGroupEquiv_apply, hfst] at h
  exact h

/-- Response of any intra-group user $k' \in \mathcal{U}_p$ to user $k$'s virtual ZF beamformer on
a generic V-MISO channel: unit gain when $k' = k$ and exact zero otherwise. -/
theorem virtualZfBeamformer_response {K P Δ : ℕ} (hKP : K = Δ * P)
    {hVirt : Fin K → Matrix (Fin 1) (Fin Δ) ℂ} (hH : IsGenericMimoChannel 1 Δ hVirt)
    {p : Fin P} {k k' : Fin K} (hk : k ∈ userGroup K P Δ hKP p)
    (hk' : k' ∈ userGroup K P Δ hKP p) :
    (hVirt k' *ᵥ virtualZfBeamformer K P Δ hKP hVirt p k) 0 = if k' = k then 1 else 0 := by
  set A := groupVirtualChannelMatrix K P Δ hKP hVirt p
  set ℓ := ((userGroupEquiv K P Δ hKP).symm k).2
  set ℓ' := ((userGroupEquiv K P Δ hKP).symm k').2
  have hk_eq : userGroupIndex K P Δ hKP p ℓ = k := userGroupIndex_symm_snd_of_mem hKP hk
  have hk'_eq : userGroupIndex K P Δ hKP p ℓ' = k' := userGroupIndex_symm_snd_of_mem hKP hk'
  have hmul : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A (isUnit_det_groupVirtualChannelMatrix hKP hH p)
  have hrow :
      (hVirt k' *ᵥ virtualZfBeamformer K P Δ hKP hVirt p k) 0 =
        (A *ᵥ (A⁻¹ *ᵥ Pi.single ℓ (1 : ℂ))) ℓ' := by
    rw [← hk'_eq, virtualZfBeamformer_def]
    rfl
  rw [hrow, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  by_cases hkk' : k' = k
  · subst hkk'
    simp [ℓ, ℓ']
  · have hℓ : ℓ' ≠ ℓ := by
      intro heq
      apply hkk'
      rw [← hk'_eq, ← hk_eq, heq]
    simp [Pi.single_eq_of_ne hℓ, hkk']

/-- Unit desired-signal gain $\hat{\mathbf{h}}_k^{\mathrm{H}} \mathbf{w}_{\mathcal{U}_p \setminus
\{k\}} = 1$ for $k \in \mathcal{U}_p$ on a generic V-MISO channel. -/
theorem virtualZfBeamformer_unit_gain {K P Δ : ℕ} (hKP : K = Δ * P)
    {hVirt : Fin K → Matrix (Fin 1) (Fin Δ) ℂ} (hH : IsGenericMimoChannel 1 Δ hVirt)
    {p : Fin P} {k : Fin K} (hk : k ∈ userGroup K P Δ hKP p) :
    (hVirt k *ᵥ virtualZfBeamformer K P Δ hKP hVirt p k) 0 = 1 := by
  simpa using virtualZfBeamformer_response hKP hH hk hk

/-- On a generic V-MISO channel, `virtualZfBeamformer` lies in the nullspace of the stacked
intra-group channel matrix `virtualNullingMatrix`. -/
theorem virtualZfBeamformer_mem_ker {K P Δ : ℕ} (hKP : K = Δ * P)
    {hVirt : Fin K → Matrix (Fin 1) (Fin Δ) ℂ} (hH : IsGenericMimoChannel 1 Δ hVirt)
    {p : Fin P} {k : Fin K} (hk : k ∈ userGroup K P Δ hKP p) :
    virtualZfBeamformer K P Δ hKP hVirt p k ∈
      LinearMap.ker (virtualNullingMatrix K P Δ hKP hVirt p k).mulVecLin := by
  rw [mem_ker_virtualNullingMatrix_iff]
  intro k' hk'
  rcases Finset.mem_erase.mp hk' with ⟨hne, hk'_mem⟩
  simpa [hne] using virtualZfBeamformer_response hKP hH hk hk'_mem

/-- V-MISO multicast transmit vector
$\hat{\mathbf{x}}(\mathcal{S}) = \sum_{p \in \mathcal{S}} \sum_{k \in \mathcal{U}_p}
W_{d_k}^{\mathcal{S} \setminus \{p\}} \mathbf{w}_{\mathcal{U}_p \setminus \{k\}} \in
\mathbb{C}^\Delta$ delivering one virtual stream to each active user in
$\mathcal{X}(\mathcal{S})$. -/
noncomputable def virtualMisoTransmit (K P Δ : ℕ) {N : ℕ} (hKP : K = Δ * P)
    (S : Finset (Fin P)) (d : Fin K → Fin N) (hVirt : Fin K → Matrix (Fin 1) (Fin Δ) ℂ)
    (W : Fin N → Finset (Fin P) → ℂ) : Fin Δ → ℂ :=
  ∑ p ∈ S, ∑ k ∈ userGroup K P Δ hKP p,
    W (d k) (S.erase p) • virtualZfBeamformer K P Δ hKP hVirt p k

lemma virtualMisoTransmit_def (K P Δ : ℕ) {N : ℕ} (hKP : K = Δ * P)
    (S : Finset (Fin P)) (d : Fin K → Fin N) (hVirt : Fin K → Matrix (Fin 1) (Fin Δ) ℂ)
    (W : Fin N → Finset (Fin P) → ℂ) :
    virtualMisoTransmit K P Δ hKP S d hVirt W =
      ∑ p ∈ S, ∑ k ∈ userGroup K P Δ hKP p,
        W (d k) (S.erase p) • virtualZfBeamformer K P Δ hKP hVirt p k := by
  rfl

/-- Linear cached side-information cancellation term computed by an active V-UE $k \in
\mathcal{X}(\mathcal{S})$ exclusively from its locally cached subfiles
`userCachedSubfiles hP s N k` to remove inter-group interference. -/
noncomputable def virtualCacheCancellation {K P Δ s N : ℕ} (hKP : K = Δ * P) (hP : 1 ≤ P)
    {S : Finset (Fin P)} (hS : S ∈ activeGroupSets P s) (d : Fin K → Fin N)
    (hVirt : Fin K → Matrix (Fin 1) (Fin Δ) ℂ) {k : Fin K}
    (hk : k ∈ activeUsersOfSet K P Δ hKP S)
    (cacheVal : userCachedSubfiles hP s N k → ℂ) : ℂ :=
  ∑ p' ∈ (S.erase (userGroupOf hP k)).attach,
    ∑ k' ∈ userGroup K P Δ hKP p'.1,
      cacheVal ⟨(d k', S.erase p'.1), by
        rcases Finset.mem_erase.mp p'.2 with ⟨hne, hp'S⟩
        exact interGroup_subfile_mem_userCachedSubfiles hKP hP hS
          ((mem_activeUsersOfSet_iff hKP hP).mp hk) hp'S hne.symm
          ((mem_userGroup_iff hKP hP).mpr rfl) (d k')⟩ *
        (hVirt k *ᵥ virtualZfBeamformer K P Δ hKP hVirt p'.1 k') 0

lemma virtualCacheCancellation_def {K P Δ s N : ℕ} (hKP : K = Δ * P) (hP : 1 ≤ P)
    {S : Finset (Fin P)} (hS : S ∈ activeGroupSets P s) (d : Fin K → Fin N)
    (hVirt : Fin K → Matrix (Fin 1) (Fin Δ) ℂ) {k : Fin K}
    (hk : k ∈ activeUsersOfSet K P Δ hKP S)
    (cacheVal : userCachedSubfiles hP s N k → ℂ) :
    virtualCacheCancellation hKP hP hS d hVirt hk cacheVal =
      ∑ p' ∈ (S.erase (userGroupOf hP k)).attach,
        ∑ k' ∈ userGroup K P Δ hKP p'.1,
          cacheVal ⟨(d k', S.erase p'.1), by
            rcases Finset.mem_erase.mp p'.2 with ⟨hne, hp'S⟩
            exact interGroup_subfile_mem_userCachedSubfiles hKP hP hS
              ((mem_activeUsersOfSet_iff hKP hP).mp hk) hp'S hne.symm
              ((mem_userGroup_iff hKP hP).mpr rfl) (d k')⟩ *
            (hVirt k *ᵥ virtualZfBeamformer K P Δ hKP hVirt p'.1 k') 0 := by
  rfl

private lemma mulVec_sum_fin {m n : ℕ} {ι : Type*} (M : Matrix (Fin m) (Fin n) ℂ)
    (s : Finset ι) (f : ι → Fin n → ℂ) (i : Fin m) :
    (M *ᵥ ∑ a ∈ s, f a) i = ∑ a ∈ s, (M *ᵥ f a) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Matrix.mulVec_add, Pi.add_apply, ih, Finset.sum_insert ha]

/-- Exact noiseless V-MISO received-signal decomposition at user $k \in \mathcal{U}_p$ ($p \in
\mathcal{S}$) into desired virtual symbol $W_{d_k}^{\mathcal{S} \setminus \{p\}}$ plus inter-group
terms from $p' \in \mathcal{S} \setminus \{p\}$. -/
theorem virtualMiso_received_decomposition {K P Δ N : ℕ} (hKP : K = Δ * P)
    {hVirt : Fin K → Matrix (Fin 1) (Fin Δ) ℂ} (hH : IsGenericMimoChannel 1 Δ hVirt)
    {S : Finset (Fin P)} {p : Fin P} (hp : p ∈ S) {k : Fin K}
    (hk : k ∈ userGroup K P Δ hKP p) (d : Fin K → Fin N)
    (W : Fin N → Finset (Fin P) → ℂ) :
    (hVirt k *ᵥ virtualMisoTransmit K P Δ hKP S d hVirt W) 0 =
      W (d k) (S.erase p) +
        ∑ p' ∈ S.erase p, ∑ k' ∈ userGroup K P Δ hKP p',
          W (d k') (S.erase p') *
            (hVirt k *ᵥ virtualZfBeamformer K P Δ hKP hVirt p' k') 0 := by
  rw [virtualMisoTransmit_def, mulVec_sum_fin, ← Finset.add_sum_erase S _ hp]
  congr 1
  · rw [mulVec_sum_fin]
    have hintra :
        ∀ k' ∈ userGroup K P Δ hKP p,
          (hVirt k *ᵥ (W (d k') (S.erase p) • virtualZfBeamformer K P Δ hKP hVirt p k')) 0 =
            if k = k' then W (d k) (S.erase p) else 0 := by
      intro k' hk'
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
        virtualZfBeamformer_response hKP hH hk' hk]
      split_ifs with hkk'
      · subst hkk'
        simp
      · simp
    rw [Finset.sum_congr rfl hintra, Finset.sum_ite_eq _ _ _]
    simp [hk]
  · refine Finset.sum_congr rfl fun p' _ ↦ ?_
    rw [mulVec_sum_fin]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]

/-- Linear decodability in the V-MISO network: on any generic V-MISO channel `hVirt`, subtracting
the locally cached inter-group interference `virtualCacheCancellation` from V-UE $k$'s noisy
received scalar isolates user $k$'s desired virtual symbol $W_{d_k}^{\mathcal{S} \setminus \{p\}}$
plus additive receiver noise $z_k$. -/
theorem virtualMiso_linear_decodable {K P Δ s N : ℕ} (hKP : K = Δ * P) (hP : 1 ≤ P)
    {hVirt : Fin K → Matrix (Fin 1) (Fin Δ) ℂ} (hH : IsGenericMimoChannel 1 Δ hVirt)
    {S : Finset (Fin P)} (hS : S ∈ activeGroupSets P s) (d : Fin K → Fin N)
    (W : Fin N → Finset (Fin P) → ℂ) (z : Fin K → Fin 1 → ℂ)
    {p : Fin P} {k : Fin K} (hp : p ∈ S) (hk : k ∈ userGroup K P Δ hKP p) :
    have hk_act : k ∈ activeUsersOfSet K P Δ hKP S :=
      (mem_activeUsersOfSet_iff_exists hKP).mpr ⟨p, hp, hk⟩
    mimoReceivedSignal (hVirt k) (virtualMisoTransmit K P Δ hKP S d hVirt W) (z k) 0 -
        virtualCacheCancellation hKP hP hS d hVirt hk_act (fun c ↦ W c.1.1 c.1.2) =
      W (d k) (S.erase p) + z k 0 := by
  intro hk_act
  have hp_eq : userGroupOf hP k = p := (mem_userGroup_iff hKP hP).mp hk
  rw [mimoReceivedSignal_apply, virtualMiso_received_decomposition hKP hH hp hk d W,
    virtualCacheCancellation_def]
  have hcancel :
      (∑ p' ∈ (S.erase (userGroupOf hP k)).attach,
        ∑ k' ∈ userGroup K P Δ hKP p'.1,
          W (d k') (S.erase p'.1) *
            (hVirt k *ᵥ virtualZfBeamformer K P Δ hKP hVirt p'.1 k') 0) =
        ∑ p' ∈ S.erase p, ∑ k' ∈ userGroup K P Δ hKP p',
          W (d k') (S.erase p') *
            (hVirt k *ᵥ virtualZfBeamformer K P Δ hKP hVirt p' k') 0 := by
    rw [hp_eq]
    exact Finset.sum_attach (S.erase p) fun p' ↦
      ∑ k' ∈ userGroup K P Δ hKP p',
        W (d k') (S.erase p') * (hVirt k *ᵥ virtualZfBeamformer K P Δ hKP hVirt p' k') 0
  rw [hcancel]
  ring

/-- Noiseless V-MISO exact symbol recovery: when receiver noise vanishes, every active user
$k \in \mathcal{U}_p$ ($p \in \mathcal{S}$) recovers $W_{d_k}^{\mathcal{S} \setminus \{p\}}$
exactly after subtracting cached inter-group interference. -/
theorem virtualMiso_noiseless_recovery {K P Δ s N : ℕ} (hKP : K = Δ * P) (hP : 1 ≤ P)
    {hVirt : Fin K → Matrix (Fin 1) (Fin Δ) ℂ} (hH : IsGenericMimoChannel 1 Δ hVirt)
    {S : Finset (Fin P)} (hS : S ∈ activeGroupSets P s) (d : Fin K → Fin N)
    (W : Fin N → Finset (Fin P) → ℂ) {p : Fin P} {k : Fin K}
    (hp : p ∈ S) (hk : k ∈ userGroup K P Δ hKP p) :
    have hk_act : k ∈ activeUsersOfSet K P Δ hKP S :=
      (mem_activeUsersOfSet_iff_exists hKP).mpr ⟨p, hp, hk⟩
    (hVirt k *ᵥ virtualMisoTransmit K P Δ hKP S d hVirt W) 0 -
        virtualCacheCancellation hKP hP hS d hVirt hk_act (fun c ↦ W c.1.1 c.1.2) =
      W (d k) (S.erase p) := by
  simpa [mimoReceivedSignal_zero_noise] using
    virtualMiso_linear_decodable hKP hP hH hS d W 0 hp hk

/-! ### Concrete Verification of the 24-User Shared-Cache Network -/

/-- Feasibility, per-transmission DoF $36$, and subpacketization $\Theta(18, 2) = 12$ of the
operating point $(\Omega, \beta) = (18, 2)$ for $(K, L, G, t) = (24, 13, 2, 12)$. -/
theorem example1_feasible :
    (18, 2) ∈ feasibleOperatingPoints 24 12 13 2 ∧
      perTransmissionDoF 18 2 = 36 ∧
      proposedSubpacketization 24 12 18 2 = 12 := by
  rw [mem_feasibleOperatingPoints_iff, isFeasibleOperatingPoint_iff,
    isLinearlyDecodablePoint_iff, isDivisibleOperatingPoint_iff,
    perTransmissionDoF_apply, proposedSubpacketization_def]
  decide

/-- In the 24-user network with $P = 4$ groups and $\Delta = 6$, each user group $\mathcal{U}_p$
contains exactly $6$ users. -/
theorem example1_card_userGroup (p : Fin 4) :
    (userGroup 24 4 6 rfl p).card = 6 := by
  exact card_userGroup 24 4 6 rfl p

/-- With $P = 4$ groups and placement parameter $s = 2$, each library file is split into
$\binom{4}{2} = 6$ subfiles. -/
theorem example1_card_cacheSubfileSets :
    (cacheSubfileSets 4 2).card = 6 := by
  rw [card_cacheSubfileSets]
  decide

/-- Each of the $4$ user groups caches exactly $3$ subfiles per library file ($3 N$ subfiles across
$N$ files). -/
theorem example1_card_groupCachedSubfiles (N : ℕ) (p : Fin 4) :
    (groupCachedSubfiles 4 2 N p).card = 3 * N := by
  rw [card_groupCachedSubfiles (by decide) N p]
  have hchoose : (4 - 1).choose (2 - 1) = 3 := by decide
  rw [hchoose, Nat.mul_comm]

/-- The 3-group active set $\mathcal{S} = \{0, 1, 2\} \subseteq \mathrm{Fin}\,4$ belongs to
`activeGroupSets 4 2` and serves exactly $18$ active users. -/
theorem example1_card_activeUsers :
    ({0, 1, 2} : Finset (Fin 4)) ∈ activeGroupSets 4 2 ∧
      (activeUsersOfSet 24 4 6 rfl ({0, 1, 2} : Finset (Fin 4))).card = 18 := by
  have hmem : ({0, 1, 2} : Finset (Fin 4)) ∈ activeGroupSets 4 2 := by
    rw [mem_activeGroupSets_iff]
    decide
  exact ⟨hmem, card_activeUsersOfSet_of_mem rfl hmem⟩

/-- For active set $\mathcal{S} = \{0, 1, 2\} \subseteq \mathrm{Fin}\,4$, the subfile labels
delivered to groups $0, 1, 2$ are $\{1, 2\}$, $\{0, 2\}$, and $\{0, 1\}$, respectively. -/
theorem example1_desired_subfile_labels :
    ({0, 1, 2} : Finset (Fin 4)).erase 0 = {1, 2} ∧
      ({0, 1, 2} : Finset (Fin 4)).erase 1 = {0, 2} ∧
      ({0, 1, 2} : Finset (Fin 4)).erase 2 = {0, 1} := by
  decide

end Papers.arxiv_2606_01353
