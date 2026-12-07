module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hassan Ou-azzou, Imad Kissami, and El Houcine Bergou, "Binary Cyclic Gradient Coding: Exact
Recovery and Robustness to Compression", arXiv:2610.20087 (v2),
https://arxiv.org/abs/2610.20087v2. Original paper copyright (c) 2026 Hassan Ou-azzou, Imad
Kissami, and El Houcine Bergou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2610_20087.CompressionBounds
public import Papers.arxiv_2610_20087.ExactRecovery
public import Papers.arxiv_2610_20087.GFRCComparison

import Mathlib.Tactic

/-!
# GFRC Compression Convergence, Induced Data Partitions, and Partition Diversity

Formalization of the GFRC specializations of Corollary 4.8, the class-induced
data partitions $\mathcal{P}_j = \{S_i\}_{i \in K_j}$, Proposition 4.9,
and Proposition 4.10 from Section 4 of
Ou-azzou, Kissami, and Bergou (`arXiv:2610.20087v2`, `main.tex`).

## Main declarations (in `Papers.arxiv_2610_20087`)

- **GFRC Corollary 4.8**: `avg_norm_fullGrad_sq_le_gfrc`,
  `avg_norm_fullGrad_sq_le_topKApply_gfrc`.
- **Induced data partitions & refinement**: `inducedPartition`, `bcgcInducedPartition`,
  `frcInducedPartition`, `gfrcInducedPartition`, `gfrcPartitionLarge`, `gfrcPartitionSmall`,
  `SeparatesChunks`, `PartitionRefines`,
  `not_partitionRefines_of_not_separatesChunks_of_separatesChunks`.
- **Proposition 4.9**: `bcgcSupportLen_lt_n_of_two_le_div`,
  `notMem_bcgcSupport_iff_eq_cyclicShiftPerm_one_of_mem`,
  `separatesChunks_bcgcInducedPartition_iff`,
  `existsUnique_class_separatesChunks_bcgcInducedPartition`.
- **Proposition 4.10**: `not_partitionRefines_bcgcInducedPartition`,
  `bcgcInducedPartition_injective`, `card_image_bcgcInducedPartition`, `cyclicShiftPartition`,
  `bcgcSupport_cyclicShiftPerm_of_dvd`, `bcgcInducedPartition_eq_cyclicShiftPartition_of_dvd`,
  `suppVec_frcPermMatrix_eq_frcDiagBlock`,
  `inducedPartition_frcPermMatrix_eq_image_frcDiagBlock_of_mem_binaryRecoveringSets`,
  `inducedPartition_frcPermMatrix_eq_of_mem_binaryRecoveringSets`, `frcInducedPartition_eq_zero`,
  `card_image_frcInducedPartition`, `gfrcSupport_eq_of_lt_mod`, `gfrcSupport_eq_of_mod_le`,
  `gfrcInducedPartition_eq_zero_of_lt_mod`, `gfrcInducedPartition_eq_last_of_mod_le`,
  `image_gfrcInducedPartition_subset`, `card_image_gfrcInducedPartition_le_two`,
  `gfrcPartitionLarge_ne_gfrcPartitionSmall`, `card_image_gfrcInducedPartition_of_mod_pos`,
  `card_image_gfrcInducedPartition_of_dvd`,
  `card_image_gfrcInducedPartition_lt_bcgcInducedPartition`,
  `partitionDiversity_concrete_witness`. Errata: None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2610_20087

/-! ### Corollary 4.8 — GFRC Convergence Bounds -/

section GFRCCorollary48

variable {E : Type*}

/-- Corollary 4.8(1) (`\label{cor:topk}`, GFRC): Convergence bound for GFRC (`gfrcMatrix n s`,
$s < n$) with any deterministic $\delta$-contractive compressor $\mathcal{C}$. -/
theorem avg_norm_fullGrad_sq_le_gfrc [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n s : ℕ}
    (hs : s < n) {ρ LStar : ℝ} (hρ : 0 < ρ) {L : E → ℝ} {g : E → Fin n → E}
    (hSmooth : TauCeti.HasLipschitzGrad ρ L (fun β ↦ fullGrad (g β)))
    (hLStar : ∀ β : E, LStar ≤ L β) {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {C : E → E}
    (hC : Optimization.IsDetContractiveCompressor C δ) {γ : ℝ} (hγ_pos : 0 < γ)
    (hγρ : γ ≤ 1 / ρ) {w : Fin n → ℝ} (hw_pos : ∀ j : Fin n, 0 < w j)
    (hw_sum : ∑ j : Fin n, w j = 1) {ζStar M : ℝ} (hδM : (1 - δ) * (1 + M) < 1) (hFine : ∀ β : E,
      fineHeterogeneity w (g β) ≤ ζStar ^ 2 + M * ‖fullGrad (g β)‖ ^ 2) {T : ℕ} (hT : 0 < T)
    (β : ℕ → E) (I : ℕ → Finset (Fin n)) (j : ℕ → Fin (s + 1))
    (hClass : ∀ t < T, bcgcClass n s (j t) ⊆ I t) (hIter : ∀ t < T, β (t + 1) = β t - γ •
      codedCompressedGrad C (gfrcMatrix n s) (g (β t)) (I t)
        (indicatorVec (bcgcClass n s (j t)))) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖fullGrad (g (β t))‖ ^ 2 ≤
      2 * (L (β 0) - LStar) / ((1 - (1 - δ) * (1 + M)) * γ * (T : ℝ)) +
        ((1 - δ) / (1 - (1 - δ) * (1 + M))) * ζStar ^ 2 :=
  avg_norm_fullGrad_sq_le_of_fineHeterogeneity_bound hρ hSmooth hLStar hδ hC hγ_pos hγρ
    (isBinaryMatrix_gfrcMatrix n s) hw_pos hw_sum hδM hFine hT β I (fun t ↦ bcgcClass n s (j t))
    hClass (fun t _ ↦ sum_bcgcClass_gfrcMatrix_eq_onesVec hs (j t))
    (fun _ _ i _ ↦ (suppVec_gfrcMatrix_row n s i).symm ▸ gfrcSupport_nonempty hs i) hIter

/-- Corollary 4.8(2) (`\label{cor:topk}`, GFRC): Convergence bound for GFRC (`gfrcMatrix n s`,
$s < n$) with `Optimization.topKApply (Fin d) κ`. -/
theorem avg_norm_fullGrad_sq_le_topKApply_gfrc {n s d κ : ℕ} (hs : s < n) (hκ1 : 1 ≤ κ)
    (hκd : κ ≤ d) {ρ LStar : ℝ} (hρ : 0 < ρ) {L : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Fin n → EuclideanSpace ℝ (Fin d)}
    (hSmooth : TauCeti.HasLipschitzGrad ρ L (fun β ↦ fullGrad (g β)))
    (hLStar : ∀ β : EuclideanSpace ℝ (Fin d), LStar ≤ L β) {γ : ℝ} (hγ_pos : 0 < γ)
    (hγρ : γ ≤ 1 / ρ) {w : Fin n → ℝ} (hw_pos : ∀ j : Fin n, 0 < w j)
    (hw_sum : ∑ j : Fin n, w j = 1) {ζStar M : ℝ}
    (hδM : ((d : ℝ) - (κ : ℝ)) * (1 + M) < (d : ℝ)) (hFine : ∀ β : EuclideanSpace ℝ (Fin d),
      fineHeterogeneity w (g β) ≤ ζStar ^ 2 + M * ‖fullGrad (g β)‖ ^ 2) {T : ℕ} (hT : 0 < T)
    (β : ℕ → EuclideanSpace ℝ (Fin d)) (I : ℕ → Finset (Fin n)) (j : ℕ → Fin (s + 1))
    (hClass : ∀ t < T, bcgcClass n s (j t) ⊆ I t) (hIter : ∀ t < T, β (t + 1) = β t - γ •
      codedCompressedGrad (Optimization.topKApply (Fin d) κ) (gfrcMatrix n s) (g (β t)) (I t)
        (indicatorVec (bcgcClass n s (j t)))) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖fullGrad (g (β t))‖ ^ 2 ≤
      2 * (L (β 0) - LStar) / ((1 - (((d : ℝ) - (κ : ℝ)) / (d : ℝ)) * (1 + M)) * γ * (T : ℝ)) +
        (((d : ℝ) - (κ : ℝ)) / ((d : ℝ) * (1 - (((d : ℝ) - (κ : ℝ)) / (d : ℝ)) * (1 + M)))) *
          ζStar ^ 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hκ1.trans hκd))
  have h1sub : 1 - (κ : ℝ) / (d : ℝ) = ((d : ℝ) - (κ : ℝ)) / (d : ℝ) := by
    have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'; field_simp
  have hδM' : (1 - (κ : ℝ) / (d : ℝ)) * (1 + M) < 1 := by
    rw [h1sub, div_mul_eq_mul_div, div_lt_one hd_pos]; exact hδM
  have hδ_mem : ((κ : ℝ) / (d : ℝ)) ∈ Set.Ioc (0 : ℝ) 1 := by
    simpa [Optimization.topKRatio_def] using
      Optimization.topKRatio_mem_Ioc (ι := Fin d) hκ1 (by simpa using hκd)
  refine (avg_norm_fullGrad_sq_le_gfrc hs hρ hSmooth hLStar hδ_mem
    (isDetContractiveCompressor_topKApply hκ1 hκd) hγ_pos hγρ hw_pos hw_sum hδM' hFine hT
    β I j hClass hIter).trans_eq ?_
  rw [h1sub, div_div]

end GFRCCorollary48

/-! ### Induced Data Partitions, Chunk Separation, and Partition Refinement -/

section InducedPartitions

/-- The family of data-chunk blocks $\{S_i \mid i \in R\}$ induced by a worker set
$R \subseteq [n]$ and a support assignment $i \mapsto S_i \subseteq [n]$. -/
def inducedPartition {n : ℕ} (S : Fin n → Finset (Fin n)) (R : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  R.image S

theorem inducedPartition_def {n : ℕ} (S : Fin n → Finset (Fin n)) (R : Finset (Fin n)) :
    inducedPartition S R = R.image S := by rfl

@[simp, grind =]
theorem mem_inducedPartition_iff {n : ℕ} {S : Fin n → Finset (Fin n)} {R : Finset (Fin n)}
    {B : Finset (Fin n)} :
    B ∈ inducedPartition S R ↔ ∃ i ∈ R, S i = B := by
  rw [inducedPartition_def, Finset.mem_image]

/-- The data partition $\mathcal{P}_j = \{S_i\}_{i \in K_j}$ of $[n]$ induced by congruence class
$K_j$ in Binary Cyclic Gradient Coding (Section 4, line 776). -/
def bcgcInducedPartition (n s : ℕ) (j : Fin (s + 1)) : Finset (Finset (Fin n)) :=
  inducedPartition (bcgcSupport n s) (bcgcClass n s j)

theorem bcgcInducedPartition_def (n s : ℕ) (j : Fin (s + 1)) :
    bcgcInducedPartition n s j = inducedPartition (bcgcSupport n s) (bcgcClass n s j) := by rfl

@[simp, grind =]
theorem mem_bcgcInducedPartition_iff {n s : ℕ} {j : Fin (s + 1)} {B : Finset (Fin n)} :
    B ∈ bcgcInducedPartition n s j ↔ ∃ i ∈ bcgcClass n s j, bcgcSupport n s i = B := by
  rw [bcgcInducedPartition_def, mem_inducedPartition_iff]

/-- The data partition $\{\mathrm{supp}(\mathbf{b}_i)\}_{i \in K_j}$ of $[n]$ induced by
congruence class $K_j$ in the block-diagonal Fractional Repetition Code
$\mathbf{B}'_{\mathrm{FRC}}$. -/
noncomputable def frcInducedPartition (n s : ℕ) (j : Fin (s + 1)) : Finset (Finset (Fin n)) :=
  inducedPartition (fun i ↦ suppVec (frcPermMatrix n s i)) (bcgcClass n s j)

theorem frcInducedPartition_def (n s : ℕ) (j : Fin (s + 1)) :
    frcInducedPartition n s j =
      inducedPartition (fun i ↦ suppVec (frcPermMatrix n s i)) (bcgcClass n s j) := by rfl

@[simp, grind =]
theorem mem_frcInducedPartition_iff {n s : ℕ} {j : Fin (s + 1)} {B : Finset (Fin n)} :
    B ∈ frcInducedPartition n s j ↔
      ∃ i ∈ bcgcClass n s j, suppVec (frcPermMatrix n s i) = B := by
  rw [frcInducedPartition_def, mem_inducedPartition_iff]

/-- The data partition $\{S'_i\}_{i \in K_j}$ of $[n]$ induced by congruence class $K_j$ in the
Generalized Fractional Repetition Code. -/
def gfrcInducedPartition (n s : ℕ) (j : Fin (s + 1)) : Finset (Finset (Fin n)) :=
  inducedPartition (gfrcSupport n s) (bcgcClass n s j)

theorem gfrcInducedPartition_def (n s : ℕ) (j : Fin (s + 1)) :
    gfrcInducedPartition n s j = inducedPartition (gfrcSupport n s) (bcgcClass n s j) := by rfl

@[simp, grind =]
theorem mem_gfrcInducedPartition_iff {n s : ℕ} {j : Fin (s + 1)} {B : Finset (Fin n)} :
    B ∈ gfrcInducedPartition n s j ↔ ∃ i ∈ bcgcClass n s j, gfrcSupport n s i = B := by
  rw [gfrcInducedPartition_def, mem_inducedPartition_iff]

/-- The GFRC data partition $\mathcal{G}_1 = \{S'_i\}_{i \in K_0}$ shared by all large classes
$K_j$ ($j < n \bmod (s + 1)$) of size $\ell + 1$ in Definition 3.11. -/
def gfrcPartitionLarge (n s : ℕ) : Finset (Finset (Fin n)) :=
  gfrcInducedPartition n s ⟨0, Nat.succ_pos s⟩

theorem gfrcPartitionLarge_def (n s : ℕ) :
    gfrcPartitionLarge n s = gfrcInducedPartition n s ⟨0, Nat.succ_pos s⟩ := by rfl

/-- The GFRC data partition $\mathcal{G}_2 = \{S'_i\}_{i \in K_s}$ shared by all standard classes
$K_j$ ($j \ge n \bmod (s + 1)$) of size $\ell$ in Definition 3.11. -/
def gfrcPartitionSmall (n s : ℕ) : Finset (Finset (Fin n)) :=
  gfrcInducedPartition n s ⟨s, Nat.lt_succ_self s⟩

theorem gfrcPartitionSmall_def (n s : ℕ) :
    gfrcPartitionSmall n s = gfrcInducedPartition n s ⟨s, Nat.lt_succ_self s⟩ := by rfl

/-- A family of blocks $\mathcal{P}$ separates two data chunks $l_1, l_2 \in [n]$ if no block
$B \in \mathcal{P}$ contains both $l_1$ and $l_2$. -/
def SeparatesChunks {n : ℕ} (P : Finset (Finset (Fin n))) (l₁ l₂ : Fin n) : Prop :=
  ∀ B ∈ P, ¬ (l₁ ∈ B ∧ l₂ ∈ B)

theorem separatesChunks_def {n : ℕ} (P : Finset (Finset (Fin n))) (l₁ l₂ : Fin n) :
    SeparatesChunks P l₁ l₂ = (∀ B ∈ P, ¬ (l₁ ∈ B ∧ l₂ ∈ B)) := by rfl

@[simp, grind =]
theorem separatesChunks_iff {n : ℕ} {P : Finset (Finset (Fin n))} {l₁ l₂ : Fin n} :
    SeparatesChunks P l₁ l₂ ↔ ∀ B ∈ P, ¬ (l₁ ∈ B ∧ l₂ ∈ B) := by rfl

@[symm]
theorem SeparatesChunks.symm {n : ℕ} {P : Finset (Finset (Fin n))} {l₁ l₂ : Fin n}
    (h : SeparatesChunks P l₁ l₂) : SeparatesChunks P l₂ l₁ := by
  rw [separatesChunks_iff] at h ⊢
  exact fun B hB ⟨h₂, h₁⟩ ↦ h B hB ⟨h₁, h₂⟩

theorem separatesChunks_comm {n : ℕ} {P : Finset (Finset (Fin n))} {l₁ l₂ : Fin n} :
    SeparatesChunks P l₁ l₂ ↔ SeparatesChunks P l₂ l₁ :=
  ⟨SeparatesChunks.symm, SeparatesChunks.symm⟩

/-- A partition $\mathcal{P}$ refines a partition $\mathcal{Q}$ if every block $A \in \mathcal{P}$
is contained in some block $B \in \mathcal{Q}$. -/
def PartitionRefines {n : ℕ} (P Q : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ P, ∃ B ∈ Q, A ⊆ B

theorem partitionRefines_def {n : ℕ} (P Q : Finset (Finset (Fin n))) :
    PartitionRefines P Q = (∀ A ∈ P, ∃ B ∈ Q, A ⊆ B) := by rfl

@[simp, grind =]
theorem partitionRefines_iff {n : ℕ} {P Q : Finset (Finset (Fin n))} :
    PartitionRefines P Q ↔ ∀ A ∈ P, ∃ B ∈ Q, A ⊆ B := by rfl

@[refl]
theorem PartitionRefines.refl {n : ℕ} (P : Finset (Finset (Fin n))) :
    PartitionRefines P P := by
  rw [partitionRefines_iff]
  exact fun A hA ↦ ⟨A, hA, Finset.Subset.rfl⟩

@[trans]
theorem PartitionRefines.trans {n : ℕ} {P Q R : Finset (Finset (Fin n))}
    (hPQ : PartitionRefines P Q) (hQR : PartitionRefines Q R) :
    PartitionRefines P R := by
  rw [partitionRefines_iff] at hPQ hQR ⊢
  intro A hA
  obtain ⟨B, hB, hAB⟩ := hPQ A hA
  obtain ⟨C, hC, hBC⟩ := hQR B hB
  exact ⟨C, hC, hAB.trans hBC⟩

/-- If $\mathcal{P}$ refines $\mathcal{Q}$ and $\mathcal{Q}$ separates chunks $l_1, l_2$, then
$\mathcal{P}$ also separates $l_1, l_2$. -/
theorem SeparatesChunks.of_partitionRefines {n : ℕ} {P Q : Finset (Finset (Fin n))}
    {l₁ l₂ : Fin n} (hPQ : PartitionRefines P Q) (hQ : SeparatesChunks Q l₁ l₂) :
    SeparatesChunks P l₁ l₂ := by
  rw [partitionRefines_iff] at hPQ
  rw [separatesChunks_iff] at hQ ⊢
  intro A hA ⟨hl₁, hl₂⟩
  obtain ⟨B, hB, hAB⟩ := hPQ A hA
  exact hQ B hB ⟨hAB hl₁, hAB hl₂⟩

/-- If $\mathcal{P}$ places chunks $l_1$ and $l_2$ in a common block
($\neg\,\mathrm{SeparatesChunks}(\mathcal{P}, l_1, l_2)$) while $\mathcal{Q}$ separates $l_1$ and
$l_2$, then $\mathcal{P}$ does not refine $\mathcal{Q}$. -/
theorem not_partitionRefines_of_not_separatesChunks_of_separatesChunks
    {n : ℕ} {P Q : Finset (Finset (Fin n))} {l₁ l₂ : Fin n}
    (hP : ¬ SeparatesChunks P l₁ l₂) (hQ : SeparatesChunks Q l₁ l₂) :
    ¬ PartitionRefines P Q :=
  fun hPQ ↦ hP (hQ.of_partitionRefines hPQ)

end InducedPartitions

/-! ### Proposition 4.9 — Cyclic Supports Separate Adjacent Chunks -/

section AdjacentChunkSeparation

/-- When $\ell = \lfloor n / (s + 1) \rfloor \ge 2$, we have $s < n$. -/
theorem lt_of_two_le_div {n s : ℕ} (hℓ : 2 ≤ n / (s + 1)) : s < n := by
  have hmul : 2 * (s + 1) ≤ (n / (s + 1)) * (s + 1) := Nat.mul_le_mul_right (s + 1) hℓ
  have hle : (n / (s + 1)) * (s + 1) ≤ n := by
    rw [mul_comm]; exact Nat.mul_div_le n (s + 1)
  omega

/-- Every worker $i \in [n]$ belongs to its own cyclic support $S_i$. -/
@[simp]
theorem self_mem_bcgcSupport (n s : ℕ) (i : Fin n) : i ∈ bcgcSupport n s i := by
  rw [mem_bcgcSupport_iff_sub_mod_lt, show i.1 + n - i.1 = n by omega, Nat.mod_self]
  exact bcgcSupportLen_pos n s i

/-- When $s < n$, every worker $i \in [n]$ has cyclic support length
$L_i \le s + 1 + n \bmod (s + 1)$. -/
theorem bcgcSupportLen_le_add_mod {n s : ℕ} (hs : s < n) (i : Fin n) :
    bcgcSupportLen n s i ≤ s + 1 + n % (s + 1) := by
  rw [bcgcSupportLen_eq_piecewise hs]
  split_ifs <;> omega

/-- In the proof of Proposition 4.9: when
$\ell = \lfloor n / (s + 1) \rfloor \ge 2$, every worker $i \in [n]$ has cyclic support length
$L_i \le s + 1 + (n \bmod (s + 1)) < n$. -/
theorem bcgcSupportLen_lt_n_of_two_le_div {n s : ℕ} (hℓ : 2 ≤ n / (s + 1)) (i : Fin n) :
    bcgcSupportLen n s i < n := by
  have hs : s < n := lt_of_two_le_div hℓ
  have hle := bcgcSupportLen_le_add_mod hs i
  have hdivmod : (n / (s + 1)) * (s + 1) + n % (s + 1) = n := by
    rw [mul_comm]; exact Nat.div_add_mod n (s + 1)
  have hmul : 2 * (s + 1) ≤ (n / (s + 1)) * (s + 1) := Nat.mul_le_mul_right (s + 1) hℓ
  omega

private lemma sub_mod_eq_zero_iff {n : ℕ} {i l : Fin n} :
    (l.1 + n - i.1) % n = 0 ↔ i = l := by
  constructor
  · intro hmod
    have hi : i.1 < n := i.2
    have hl : l.1 < n := l.2
    ext
    by_cases hle : i.1 ≤ l.1
    · have hsub : l.1 - i.1 < n := by omega
      have hEq : (l.1 + n - i.1) % n = l.1 - i.1 := by
        rw [show l.1 + n - i.1 = n + (l.1 - i.1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt hsub]
      omega
    · have hsub : l.1 + n - i.1 < n := by omega
      rw [Nat.mod_eq_of_lt hsub] at hmod
      omega
  · rintro rfl
    rw [show i.1 + n - i.1 = n by omega, Nat.mod_self]

private lemma cyclicShiftPerm_one_sub_mod {n : ℕ} (i l : Fin n) :
    ((TauCeti.cyclicShiftPerm n l).1 + n - i.1) % n = ((l.1 + n - i.1) % n + 1) % n := by
  have : NeZero n := ⟨fun h ↦ by subst h; exact Fin.elim0 l⟩
  rw [TauCeti.cyclicShiftPerm_apply_val, Nat.mod_add_mod]
  have hi : i.1 < n := i.2
  have hl : l.1 < n := l.2
  by_cases hlt : l.1 + 1 < n
  · rw [Nat.mod_eq_of_lt hlt, show l.1 + 1 + n - i.1 = l.1 + n - i.1 + 1 by omega]
  · have hEq : l.1 + 1 = n := by omega
    rw [hEq, Nat.mod_self, zero_add,
      show l.1 + n - i.1 + 1 = n + (n - i.1) by omega, Nat.add_mod_left]

/-- Key cyclic-interval step in the proof of Proposition 4.9: when
$\ell = \lfloor n / (s + 1) \rfloor \ge 2$ and $(l + 1) \bmod n \in S_i$, chunk $l$ does not belong
to $S_i$ if and only if worker $i$ is the starting index $(l + 1) \bmod n$ of $S_i$. -/
theorem notMem_bcgcSupport_iff_eq_cyclicShiftPerm_one_of_mem {n s : ℕ}
    (hℓ : 2 ≤ n / (s + 1)) {i l : Fin n}
    (hl : TauCeti.cyclicShiftPerm n l ∈ bcgcSupport n s i) :
    l ∉ bcgcSupport n s i ↔ i = TauCeti.cyclicShiftPerm n l := by
  have hL_lt : bcgcSupportLen n s i < n := bcgcSupportLen_lt_n_of_two_le_div hℓ i
  rw [mem_bcgcSupport_iff_sub_mod_lt] at hl ⊢
  rw [cyclicShiftPerm_one_sub_mod] at hl
  rw [← sub_mod_eq_zero_iff (l := TauCeti.cyclicShiftPerm n l),
    cyclicShiftPerm_one_sub_mod]
  set d := (l.1 + n - i.1) % n
  have hd_lt : d < n := Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)
  by_cases hd1 : d + 1 < n
  · rw [Nat.mod_eq_of_lt hd1] at hl ⊢; omega
  · have hd_eq : d + 1 = n := by omega
    rw [hd_eq, Nat.mod_self] at hl ⊢; omega

/-- Proposition 4.9 (`\label{prop:separation}`, adjacent-chunk separation criterion): When
$\ell = \lfloor n / (s + 1) \rfloor \ge 2$, for every chunk $l \in [n]$ and every congruence class
$j \in \{0, \ldots, s\}$, the BCGC class partition $\mathcal{P}_j = \{S_i\}_{i \in K_j}$ separates
adjacent chunks $l$ and $(l + 1) \bmod n$ if and only if $(l + 1) \bmod n \in K_j$. -/
theorem separatesChunks_bcgcInducedPartition_iff {n s : ℕ} (hℓ : 2 ≤ n / (s + 1))
    (l : Fin n) (j : Fin (s + 1)) :
    SeparatesChunks (bcgcInducedPartition n s j) l (TauCeti.cyclicShiftPerm n l) ↔
      TauCeti.cyclicShiftPerm n l ∈ bcgcClass n s j := by
  have hs : s < n := lt_of_two_le_div hℓ
  set l' := TauCeti.cyclicShiftPerm n l
  obtain ⟨i₀, ⟨hi₀K, hl'i₀⟩, hi₀_uniq⟩ :=
    existsUnique_mem_bcgcClass_mem_bcgcSupport hs j l'
  constructor
  · intro hsep
    rw [separatesChunks_iff] at hsep
    have hnot_l : l ∉ bcgcSupport n s i₀ := by
      intro hli₀
      exact hsep (bcgcSupport n s i₀) (mem_bcgcInducedPartition_iff.mpr ⟨i₀, hi₀K, rfl⟩)
        ⟨hli₀, hl'i₀⟩
    have hi₀_eq : i₀ = l' :=
      (notMem_bcgcSupport_iff_eq_cyclicShiftPerm_one_of_mem hℓ hl'i₀).mp hnot_l
    exact hi₀_eq ▸ hi₀K
  · intro hl'K
    rw [separatesChunks_iff]
    rintro B hB ⟨hlB, hl'B⟩
    rcases mem_bcgcInducedPartition_iff.mp hB with ⟨i, hiK, rfl⟩
    have hi_eq : i = l' := by
      have h1 : i = i₀ := hi₀_uniq i ⟨hiK, hl'B⟩
      have h2 : l' = i₀ := hi₀_uniq l' ⟨hl'K, self_mem_bcgcSupport n s l'⟩
      exact h1.trans h2.symm
    exact ((notMem_bcgcSupport_iff_eq_cyclicShiftPerm_one_of_mem hℓ hl'B).mpr hi_eq) hlB

/-- Proposition 4.9 (`\label{prop:separation}`, unique separating class): When
$\ell = \lfloor n / (s + 1) \rfloor \ge 2$, for every chunk $l \in [n]$, there exists a unique
class $j \in \{0, \ldots, s\}$ of BCGC whose partition $\mathcal{P}_j$ separates the adjacent
chunks $l$ and $(l + 1) \bmod n$. -/
theorem existsUnique_class_separatesChunks_bcgcInducedPartition {n s : ℕ}
    (hℓ : 2 ≤ n / (s + 1)) (l : Fin n) :
    ∃! j : Fin (s + 1),
      SeparatesChunks (bcgcInducedPartition n s j) l (TauCeti.cyclicShiftPerm n l) := by
  let j₀ : Fin (s + 1) :=
    ⟨(TauCeti.cyclicShiftPerm n l).1 % (s + 1), Nat.mod_lt _ (Nat.succ_pos s)⟩
  refine ⟨j₀, ?_, fun j hj ↦ ?_⟩
  · dsimp only
    rw [separatesChunks_bcgcInducedPartition_iff hℓ, mem_bcgcClass_iff]
  · dsimp only at hj
    rw [separatesChunks_bcgcInducedPartition_iff hℓ, mem_bcgcClass_iff] at hj
    exact Fin.ext hj.symm

end AdjacentChunkSeparation

/-! ### Proposition 4.10 — Distinct Partitions and FRC/GFRC Comparison -/

section PartitionDiversity

/-- Proposition 4.10 (`\label{prop:diversity}`, non-refinement): When
$\ell = \lfloor n / (s + 1) \rfloor \ge 2$, no BCGC class partition $\mathcal{P}_j$ refines
another $\mathcal{P}_{j'}$ for $j \neq j'$. -/
theorem not_partitionRefines_bcgcInducedPartition {n s : ℕ} (hℓ : 2 ≤ n / (s + 1))
    {j j' : Fin (s + 1)} (hne : j ≠ j') :
    ¬ PartitionRefines (bcgcInducedPartition n s j) (bcgcInducedPartition n s j') := by
  have hs : s < n := lt_of_two_le_div hℓ
  have hj'_lt : j'.1 < n := lt_of_lt_of_le j'.2 hs
  let l : Fin n := ⟨(j'.1 + n - 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hj'_lt)⟩
  have : NeZero n := ⟨fun h ↦ by subst h; exact Fin.elim0 l⟩
  have hshift_val : (TauCeti.cyclicShiftPerm n l).1 = j'.1 := by
    rw [TauCeti.cyclicShiftPerm_apply_val]
    dsimp [l]
    rw [Nat.mod_add_mod]
    by_cases hj'0 : j'.1 = 0
    · rw [hj'0, show 0 + n - 1 + 1 = n by omega, Nat.mod_self]
    · rw [show j'.1 + n - 1 + 1 = n + j'.1 by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt hj'_lt]
  have hmem_j' : TauCeti.cyclicShiftPerm n l ∈ bcgcClass n s j' := by
    rw [mem_bcgcClass_iff, hshift_val, Nat.mod_eq_of_lt j'.2]
  have hnotMem_j : TauCeti.cyclicShiftPerm n l ∉ bcgcClass n s j := by
    rw [mem_bcgcClass_iff, hshift_val, Nat.mod_eq_of_lt j'.2]
    exact fun hEq ↦ hne (Fin.ext hEq.symm)
  have hsep_j' :
      SeparatesChunks (bcgcInducedPartition n s j') l (TauCeti.cyclicShiftPerm n l) :=
    (separatesChunks_bcgcInducedPartition_iff hℓ l j').mpr hmem_j'
  have hnot_sep_j :
      ¬ SeparatesChunks (bcgcInducedPartition n s j) l (TauCeti.cyclicShiftPerm n l) :=
    fun hsep ↦ hnotMem_j ((separatesChunks_bcgcInducedPartition_iff hℓ l j).mp hsep)
  exact not_partitionRefines_of_not_separatesChunks_of_separatesChunks hnot_sep_j hsep_j'

/-- Proposition 4.10 (`\label{prop:diversity}`, pairwise distinctness): When
$\ell = \lfloor n / (s + 1) \rfloor \ge 2$, the $s + 1$ BCGC class-induced partitions
$\mathcal{P}_0, \ldots, \mathcal{P}_s$ are pairwise distinct. -/
theorem bcgcInducedPartition_injective {n s : ℕ} (hℓ : 2 ≤ n / (s + 1)) :
    Function.Injective (bcgcInducedPartition n s) := by
  intro j j' hEq
  by_contra hne
  apply not_partitionRefines_bcgcInducedPartition hℓ hne
  rw [hEq]

/-- Proposition 4.10 (`\label{prop:diversity}`, partition count): When
$\ell = \lfloor n / (s + 1) \rfloor \ge 2$, the $s + 1$ classes of BCGC induce exactly $s + 1$
distinct data partitions. -/
theorem card_image_bcgcInducedPartition {n s : ℕ} (hℓ : 2 ≤ n / (s + 1)) :
    #(Finset.univ.image (bcgcInducedPartition n s)) = s + 1 := by
  rw [Finset.card_image_of_injective _ (bcgcInducedPartition_injective hℓ),
    Finset.card_univ, Fintype.card_fin]

/-- Elementwise cyclic shift $\mathcal{P} + t = \{B + t \mid B \in \mathcal{P}\}$ of a family of
blocks $\mathcal{P}$ by $t$ positions modulo $n$. -/
def cyclicShiftPartition (n : ℕ) (t : ℕ) (P : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) :=
  P.image (cyclicShiftSet n t)

theorem cyclicShiftPartition_def (n : ℕ) (t : ℕ) (P : Finset (Finset (Fin n))) :
    cyclicShiftPartition n t P = P.image (cyclicShiftSet n t) := by rfl

@[simp, grind =]
theorem mem_cyclicShiftPartition_iff {n : ℕ} {t : ℕ} {P : Finset (Finset (Fin n))}
    {B : Finset (Fin n)} :
    B ∈ cyclicShiftPartition n t P ↔ ∃ A ∈ P, cyclicShiftSet n t A = B := by
  rw [cyclicShiftPartition_def, Finset.mem_image]

/-- In the divisible case $(s + 1) \mid n$ with $s < n$, the cyclic support of worker
$(i + t) \bmod n$ is the cyclic shift $S_i + t$ of $S_i$ ($S_{i + t} = S_i + t$). -/
theorem bcgcSupport_cyclicShiftPerm_of_dvd {n s : ℕ} (hdvd : (s + 1) ∣ n) (hs : s < n)
    (t : ℕ) (i : Fin n) :
    bcgcSupport n s (((TauCeti.cyclicShiftPerm n) ^ t) i) =
      cyclicShiftSet n t (bcgcSupport n s i) := by
  have : NeZero n := ⟨fun h ↦ by subst h; exact Fin.elim0 i⟩
  rw [cyclicShiftSet_def, bcgcSupport_def, bcgcSupport_def,
    bcgcSupportLen_of_dvd hdvd hs (((TauCeti.cyclicShiftPerm n) ^ t) i),
    bcgcSupportLen_of_dvd hdvd hs i, Finset.image_image]
  refine Finset.image_congr fun u _ ↦ ?_
  ext
  simp only [Function.comp_apply, cyclicShiftPerm_pow_apply_val]
  rw [Nat.mod_add_mod, Nat.mod_add_mod, add_right_comm]

/-- Proposition 4.10 (`\label{prop:diversity}`, cyclic shift relation): In the divisible case
$(s + 1) \mid n$ with $s < n$, $\mathcal{P}_j = \mathcal{P}_0 + j$ for every
$j \in \{0, \ldots, s\}$. -/
theorem bcgcInducedPartition_eq_cyclicShiftPartition_of_dvd {n s : ℕ}
    (hdvd : (s + 1) ∣ n) (hs : s < n) (j : Fin (s + 1)) :
    bcgcInducedPartition n s j =
      cyclicShiftPartition n j.1 (bcgcInducedPartition n s ⟨0, Nat.succ_pos s⟩) := by
  rw [bcgcInducedPartition_def, bcgcInducedPartition_def, inducedPartition_def,
    inducedPartition_def, cyclicShiftPartition_def,
    bcgcClass_eq_cyclicShiftSet_zero_of_dvd hdvd j, cyclicShiftSet_def,
    Finset.image_image, Finset.image_image]
  refine Finset.image_congr fun i _ ↦ ?_
  simp only [Function.comp_apply]
  exact bcgcSupport_cyclicShiftPerm_of_dvd hdvd hs j.1 i

/-- In the divisible case $(s + 1) \mid n$, the row support $\mathrm{supp}(\mathbf{b}_i)$ of any
worker $i \in [n]$ in $\mathbf{B}'_{\mathrm{FRC}}$ is the diagonal block
`frcDiagBlock n s ⟨i.1 / (s + 1), _⟩`. -/
theorem suppVec_frcPermMatrix_eq_frcDiagBlock {n s : ℕ} (hdvd : (s + 1) ∣ n) (i : Fin n) :
    suppVec (frcPermMatrix n s i) =
      frcDiagBlock n s ⟨i.1 / (s + 1),
        (Nat.div_lt_iff_lt_mul (Nat.succ_pos s)).mpr
          (by rw [Nat.div_mul_cancel hdvd]; exact i.2)⟩ := by
  ext l
  simp [eq_comm]

/-- In the divisible case $(s + 1) \mid n$, every binary recovering set
$R \in \mathrm{binaryRecoveringSets}(\mathbf{B}'_{\mathrm{FRC}})$ induces the family of all
$\ell = n / (s + 1)$ diagonal blocks `Finset.univ.image (frcDiagBlock n s)`. -/
theorem inducedPartition_frcPermMatrix_eq_image_frcDiagBlock_of_mem_binaryRecoveringSets
    {n s : ℕ} (hdvd : (s + 1) ∣ n) {R : Finset (Fin n)}
    (hR : R ∈ binaryRecoveringSets (frcPermMatrix n s)) :
    inducedPartition (fun i ↦ suppVec (frcPermMatrix n s i)) R =
      Finset.univ.image (frcDiagBlock n s) := by
  rw [mem_binaryRecoveringSets_frcPermMatrix_iff hdvd] at hR
  ext B
  simp only [mem_inducedPartition_iff, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact ⟨_, (suppVec_frcPermMatrix_eq_frcDiagBlock hdvd i).symm⟩
  · rintro ⟨q, rfl⟩
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [hR q]; exact Nat.one_pos)
    rcases Finset.mem_inter.mp hi with ⟨hiR, hiq⟩
    rw [mem_frcDiagBlock_iff] at hiq
    refine ⟨i, hiR, ?_⟩
    rw [suppVec_frcPermMatrix_eq_frcDiagBlock hdvd i]
    congr 1
    exact Fin.ext hiq

/-- Remark 3.9 and Proposition 4.10 (`\label{prop:diversity}`,
FRC recovering set invariance): In the divisible case $(s + 1) \mid n$, every binary recovering set
$R \in \mathrm{binaryRecoveringSets}(\mathbf{B}'_{\mathrm{FRC}})$ induces the exact same data
partition as class $K_0$. -/
theorem inducedPartition_frcPermMatrix_eq_of_mem_binaryRecoveringSets
    {n s : ℕ} (hdvd : (s + 1) ∣ n) {R : Finset (Fin n)}
    (hR : R ∈ binaryRecoveringSets (frcPermMatrix n s)) :
    inducedPartition (fun i ↦ suppVec (frcPermMatrix n s i)) R =
      frcInducedPartition n s ⟨0, Nat.succ_pos s⟩ := by
  have hK₀ : bcgcClass n s ⟨0, Nat.succ_pos s⟩ ∈ binaryRecoveringSets (frcPermMatrix n s) :=
    mem_binaryRecoveringSets_iff.mpr
      (sum_bcgcClass_frcPermMatrix_eq_onesVec hdvd ⟨0, Nat.succ_pos s⟩)
  rw [inducedPartition_frcPermMatrix_eq_image_frcDiagBlock_of_mem_binaryRecoveringSets hdvd hR,
    frcInducedPartition_def,
    inducedPartition_frcPermMatrix_eq_image_frcDiagBlock_of_mem_binaryRecoveringSets hdvd hK₀]

/-- Proposition 4.10 (`\label{prop:diversity}`, FRC class invariance): In the divisible case
$(s + 1) \mid n$, all $s + 1$ classes $K_0, \ldots, K_s$ of $\mathbf{B}'_{\mathrm{FRC}}$ induce the
exact same data partition. -/
theorem frcInducedPartition_eq_zero {n s : ℕ} (hdvd : (s + 1) ∣ n) (j : Fin (s + 1)) :
    frcInducedPartition n s j = frcInducedPartition n s ⟨0, Nat.succ_pos s⟩ := by
  have hKj : bcgcClass n s j ∈ binaryRecoveringSets (frcPermMatrix n s) :=
    mem_binaryRecoveringSets_iff.mpr (sum_bcgcClass_frcPermMatrix_eq_onesVec hdvd j)
  exact inducedPartition_frcPermMatrix_eq_of_mem_binaryRecoveringSets hdvd hKj

/-- Proposition 4.10 (`\label{prop:diversity}`, FRC partition count): In the divisible case
$(s + 1) \mid n$, the $s + 1$ classes of $\mathbf{B}'_{\mathrm{FRC}}$ induce only $1$ data
partition. -/
theorem card_image_frcInducedPartition {n s : ℕ} (hdvd : (s + 1) ∣ n) :
    #(Finset.univ.image (frcInducedPartition n s)) = 1 := by
  have hEq :
      Finset.univ.image (frcInducedPartition n s) =
        {frcInducedPartition n s ⟨0, Nat.succ_pos s⟩} := by
    ext P
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨by rintro ⟨j, rfl⟩; exact frcInducedPartition_eq_zero hdvd j,
      fun h ↦ ⟨⟨0, Nat.succ_pos s⟩, h.symm⟩⟩
  rw [hEq, Finset.card_singleton]

/-- Workers at position $q$ in any two large classes $j_1, j_2 < n \bmod (s + 1)$ have the exact
same GFRC support $S'_{j_1 + q(s + 1)} = S'_{j_2 + q(s + 1)}$. -/
theorem gfrcSupport_eq_of_lt_mod {n s : ℕ} {j₁ j₂ : Fin (s + 1)}
    (h₁ : j₁.1 < n % (s + 1)) (h₂ : j₂.1 < n % (s + 1)) (q : ℕ)
    (hq₁ : j₁.1 + q * (s + 1) < n) (hq₂ : j₂.1 + q * (s + 1) < n) :
    gfrcSupport n s ⟨j₁.1 + q * (s + 1), hq₁⟩ =
      gfrcSupport n s ⟨j₂.1 + q * (s + 1), hq₂⟩ := by
  rw [← suppVec_gfrcMatrix_row, ← suppVec_gfrcMatrix_row,
    gfrcMatrix_row_eq_of_lt_mod h₁ h₂ q hq₁ hq₂]

/-- Workers at position $q$ in any two standard classes $j_1, j_2 \ge n \bmod (s + 1)$ have the
exact same GFRC support $S'_{j_1 + q(s + 1)} = S'_{j_2 + q(s + 1)}$. -/
theorem gfrcSupport_eq_of_mod_le {n s : ℕ} {j₁ j₂ : Fin (s + 1)}
    (h₁ : n % (s + 1) ≤ j₁.1) (h₂ : n % (s + 1) ≤ j₂.1) (q : ℕ)
    (hq₁ : j₁.1 + q * (s + 1) < n) (hq₂ : j₂.1 + q * (s + 1) < n) :
    gfrcSupport n s ⟨j₁.1 + q * (s + 1), hq₁⟩ =
      gfrcSupport n s ⟨j₂.1 + q * (s + 1), hq₂⟩ := by
  rw [← suppVec_gfrcMatrix_row, ← suppVec_gfrcMatrix_row,
    gfrcMatrix_row_eq_of_mod_le h₁ h₂ q hq₁ hq₂]

/-- Definition 3.11 and Proposition 4.10 (`\label{prop:diversity}`, GFRC large
classes): Every class $K_j$ with $j < n \bmod (s + 1)$ induces the GFRC partition
$\mathcal{G}_1 = \mathrm{gfrcPartitionLarge}(n, s)$. -/
theorem gfrcInducedPartition_eq_zero_of_lt_mod {n s : ℕ} {j : Fin (s + 1)}
    (hj : j.1 < n % (s + 1)) :
    gfrcInducedPartition n s j = gfrcPartitionLarge n s := by
  let j₀ : Fin (s + 1) := ⟨0, Nat.succ_pos s⟩
  have hj₀ : j₀.1 < n % (s + 1) := lt_of_le_of_lt (Nat.zero_le _) hj
  have hcard : #(bcgcClass n s j) = #(bcgcClass n s j₀) := by
    rw [card_bcgcClass_of_lt_mod hj, card_bcgcClass_of_lt_mod hj₀]
  ext B
  simp only [gfrcPartitionLarge_def, mem_gfrcInducedPartition_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨q, hq, hi_eq⟩ := mem_bcgcClass_iff_exists_lt_card.mp hi
    have hq₀ : q < #(bcgcClass n s j₀) := hcard ▸ hq
    have hi₀_lt : j₀.1 + q * (s + 1) < n := by
      rw [card_bcgcClass_eq_ite] at hq₀
      have h := (bcgcClassWorker_lt_iff n s j₀ q).mpr hq₀
      rwa [bcgcClassWorker_def] at h
    let i₀ : Fin n := ⟨j₀.1 + q * (s + 1), hi₀_lt⟩
    refine ⟨i₀, mem_bcgcClass_iff_exists_lt_card.mpr ⟨q, hq₀, rfl⟩, ?_⟩
    have hi_fin : i = ⟨j.1 + q * (s + 1), hi_eq ▸ i.2⟩ := Fin.ext hi_eq
    rw [hi_fin]
    exact gfrcSupport_eq_of_lt_mod hj₀ hj q hi₀_lt (hi_eq ▸ i.2)
  · rintro ⟨i₀, hi₀, rfl⟩
    obtain ⟨q, hq₀, hi₀_eq⟩ := mem_bcgcClass_iff_exists_lt_card.mp hi₀
    have hq : q < #(bcgcClass n s j) := hcard.symm ▸ hq₀
    have hi_lt : j.1 + q * (s + 1) < n := by
      rw [card_bcgcClass_eq_ite] at hq
      have h := (bcgcClassWorker_lt_iff n s j q).mpr hq
      rwa [bcgcClassWorker_def] at h
    let i : Fin n := ⟨j.1 + q * (s + 1), hi_lt⟩
    refine ⟨i, mem_bcgcClass_iff_exists_lt_card.mpr ⟨q, hq, rfl⟩, ?_⟩
    have hi₀_fin : i₀ = ⟨j₀.1 + q * (s + 1), hi₀_eq ▸ i₀.2⟩ := Fin.ext hi₀_eq
    rw [hi₀_fin]
    exact gfrcSupport_eq_of_lt_mod hj hj₀ q hi_lt (hi₀_eq ▸ i₀.2)

/-- Definition 3.11 and Proposition 4.10 (`\label{prop:diversity}`, GFRC
standard classes): Every class $K_j$ with $n \bmod (s + 1) \le j$ induces the GFRC partition
$\mathcal{G}_2 = \mathrm{gfrcPartitionSmall}(n, s)$. -/
theorem gfrcInducedPartition_eq_last_of_mod_le {n s : ℕ} {j : Fin (s + 1)}
    (hj : n % (s + 1) ≤ j.1) :
    gfrcInducedPartition n s j = gfrcPartitionSmall n s := by
  let js : Fin (s + 1) := ⟨s, Nat.lt_succ_self s⟩
  have hjs : n % (s + 1) ≤ js.1 := Nat.le_of_lt_succ (Nat.mod_lt n (Nat.succ_pos s))
  have hcard : #(bcgcClass n s j) = #(bcgcClass n s js) := by
    rw [card_bcgcClass_of_mod_le hj, card_bcgcClass_of_mod_le hjs]
  ext B
  simp only [gfrcPartitionSmall_def, mem_gfrcInducedPartition_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨q, hq, hi_eq⟩ := mem_bcgcClass_iff_exists_lt_card.mp hi
    have hqs : q < #(bcgcClass n s js) := hcard ▸ hq
    have his_lt : js.1 + q * (s + 1) < n := by
      rw [card_bcgcClass_eq_ite] at hqs
      have h := (bcgcClassWorker_lt_iff n s js q).mpr hqs
      rwa [bcgcClassWorker_def] at h
    let is : Fin n := ⟨js.1 + q * (s + 1), his_lt⟩
    refine ⟨is, mem_bcgcClass_iff_exists_lt_card.mpr ⟨q, hqs, rfl⟩, ?_⟩
    have hi_fin : i = ⟨j.1 + q * (s + 1), hi_eq ▸ i.2⟩ := Fin.ext hi_eq
    rw [hi_fin]
    exact gfrcSupport_eq_of_mod_le hjs hj q his_lt (hi_eq ▸ i.2)
  · rintro ⟨is, his, rfl⟩
    obtain ⟨q, hqs, his_eq⟩ := mem_bcgcClass_iff_exists_lt_card.mp his
    have hq : q < #(bcgcClass n s j) := hcard.symm ▸ hqs
    have hi_lt : j.1 + q * (s + 1) < n := by
      rw [card_bcgcClass_eq_ite] at hq
      have h := (bcgcClassWorker_lt_iff n s j q).mpr hq
      rwa [bcgcClassWorker_def] at h
    let i : Fin n := ⟨j.1 + q * (s + 1), hi_lt⟩
    refine ⟨i, mem_bcgcClass_iff_exists_lt_card.mpr ⟨q, hq, rfl⟩, ?_⟩
    have his_fin : is = ⟨js.1 + q * (s + 1), his_eq ▸ is.2⟩ := Fin.ext his_eq
    rw [his_fin]
    exact gfrcSupport_eq_of_mod_le hj hjs q hi_lt (his_eq ▸ is.2)

/-- Proposition 4.10: Every congruence class $K_j$ of GFRC induces one
of the two partitions $\mathcal{G}_1$ (`gfrcPartitionLarge n s`) and $\mathcal{G}_2$
(`gfrcPartitionSmall n s`) of Definition 3.11. -/
theorem image_gfrcInducedPartition_subset (n s : ℕ) :
    Finset.univ.image (gfrcInducedPartition n s) ⊆
      {gfrcPartitionLarge n s, gfrcPartitionSmall n s} := by
  intro P hP
  rcases Finset.mem_image.mp hP with ⟨j, _, rfl⟩
  rw [Finset.mem_insert, Finset.mem_singleton]
  by_cases hj : j.1 < n % (s + 1)
  · exact Or.inl (gfrcInducedPartition_eq_zero_of_lt_mod hj)
  · exact Or.inr (gfrcInducedPartition_eq_last_of_mod_le (Nat.not_lt.mp hj))

/-- Proposition 4.10 (`\label{prop:diversity}`, GFRC partition bound): The $s + 1$ classes of GFRC
induce at most $2$ distinct data partitions. -/
theorem card_image_gfrcInducedPartition_le_two (n s : ℕ) :
    #(Finset.univ.image (gfrcInducedPartition n s)) ≤ 2 :=
  (Finset.card_le_card (image_gfrcInducedPartition_subset n s)).trans (Finset.card_le_two)

/-- Each GFRC class partition $\mathcal{G}_j$ has cardinality $|K_j|$ when $s < n$. -/
theorem card_gfrcInducedPartition {n s : ℕ} (hs : s < n) (j : Fin (s + 1)) :
    #(gfrcInducedPartition n s j) = #(bcgcClass n s j) := by
  rw [gfrcInducedPartition_def, inducedPartition_def, Finset.card_image_of_injOn]
  intro i₁ hi₁ i₂ hi₂ hEq
  by_contra hne
  have hdisj := pairwiseDisjoint_gfrcSupport_on_bcgcClass hs j hi₁ hi₂ hne
  obtain ⟨x, hx⟩ := gfrcSupport_nonempty hs i₁
  exact Finset.disjoint_left.mp hdisj hx (hEq ▸ hx)

/-- When $s < n$ and $1 \le n \bmod (s + 1)$, the two GFRC partitions $\mathcal{G}_1$ and
$\mathcal{G}_2$ have distinct cardinalities ($\ell + 1$ vs. $\ell$) and are therefore distinct. -/
theorem gfrcPartitionLarge_ne_gfrcPartitionSmall {n s : ℕ} (hs : s < n)
    (hr : 1 ≤ n % (s + 1)) : gfrcPartitionLarge n s ≠ gfrcPartitionSmall n s := by
  intro hEq
  have hcard_eq := congrArg Finset.card hEq
  rw [gfrcPartitionLarge_def, gfrcPartitionSmall_def, card_gfrcInducedPartition hs,
    card_gfrcInducedPartition hs,
    card_bcgcClass_of_lt_mod (j := ⟨0, Nat.succ_pos s⟩) (by dsimp; omega),
    card_bcgcClass_of_mod_le (j := ⟨s, Nat.lt_succ_self s⟩)
      (Nat.le_of_lt_succ (Nat.mod_lt n (Nat.succ_pos s)))] at hcard_eq
  omega

/-- Proposition 4.10 (`\label{prop:diversity}`, non-divisible GFRC count): When $s < n$ and
$1 \le n \bmod (s + 1)$, the $s + 1$ classes of GFRC induce exactly $2$ distinct partitions. -/
theorem card_image_gfrcInducedPartition_of_mod_pos {n s : ℕ} (hs : s < n)
    (hr : 1 ≤ n % (s + 1)) :
    #(Finset.univ.image (gfrcInducedPartition n s)) = 2 := by
  have hEq :
      Finset.univ.image (gfrcInducedPartition n s) =
        {gfrcPartitionLarge n s, gfrcPartitionSmall n s} := by
    refine Finset.Subset.antisymm (image_gfrcInducedPartition_subset n s) ?_
    intro P hP
    rw [Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl
    · exact Finset.mem_image.mpr ⟨⟨0, Nat.succ_pos s⟩, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨⟨s, Nat.lt_succ_self s⟩, Finset.mem_univ _, rfl⟩
  rw [hEq, Finset.card_pair (gfrcPartitionLarge_ne_gfrcPartitionSmall hs hr)]

/-- Proposition 4.10 (`\label{prop:diversity}`, divisible GFRC count): When $(s + 1) \mid n$, all
$s + 1$ classes of GFRC induce a single data partition. -/
theorem card_image_gfrcInducedPartition_of_dvd {n s : ℕ} (hdvd : (s + 1) ∣ n) :
    #(Finset.univ.image (gfrcInducedPartition n s)) = 1 := by
  have hmod : n % (s + 1) = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hEq : Finset.univ.image (gfrcInducedPartition n s) = {gfrcPartitionSmall n s} := by
    ext P
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨by rintro ⟨j, rfl⟩; exact gfrcInducedPartition_eq_last_of_mod_le (by omega),
      fun h ↦ ⟨⟨s, Nat.lt_succ_self s⟩, h.symm⟩⟩
  rw [hEq, Finset.card_singleton]

/-- Proposition 4.10 (`\label{prop:diversity}`, strict partition diversity comparison): When
$s \ge 2$ and $\ell = \lfloor n / (s + 1) \rfloor \ge 2$, BCGC induces strictly more distinct
class partitions than GFRC ($2 < s + 1$). -/
theorem card_image_gfrcInducedPartition_lt_bcgcInducedPartition {n s : ℕ}
    (hs2 : 2 ≤ s) (hℓ : 2 ≤ n / (s + 1)) :
    #(Finset.univ.image (gfrcInducedPartition n s)) <
      #(Finset.univ.image (bcgcInducedPartition n s)) := by
  rw [card_image_bcgcInducedPartition hℓ]
  have hle := card_image_gfrcInducedPartition_le_two n s
  omega

/-- Concrete non-vacuity witness for Proposition 4.10:
for $(n, s) = (6, 2)$ (`(s + 1) ∣ n`), BCGC induces $3$ distinct partitions while FRC and GFRC
induce only $1$; for $(n, s) = (11, 2)$ (`(s + 1) ∤ n`), BCGC induces $3$ distinct partitions
while GFRC induces exactly $2$ distinct partitions ($\mathcal{G}_1 \neq \mathcal{G}_2$). -/
theorem partitionDiversity_concrete_witness :
    (#(Finset.univ.image (bcgcInducedPartition 6 2)) = 3 ∧
      #(Finset.univ.image (frcInducedPartition 6 2)) = 1 ∧
      #(Finset.univ.image (gfrcInducedPartition 6 2)) = 1) ∧
    (#(Finset.univ.image (bcgcInducedPartition 11 2)) = 3 ∧
      #(Finset.univ.image (gfrcInducedPartition 11 2)) = 2 ∧
      gfrcPartitionLarge 11 2 ≠ gfrcPartitionSmall 11 2) :=
  ⟨⟨card_image_bcgcInducedPartition (n := 6) (s := 2) (by decide),
    card_image_frcInducedPartition (n := 6) (s := 2) (by decide),
    card_image_gfrcInducedPartition_of_dvd (n := 6) (s := 2) (by decide)⟩,
   ⟨card_image_bcgcInducedPartition (n := 11) (s := 2) (by decide),
    card_image_gfrcInducedPartition_of_mod_pos (n := 11) (s := 2) (by decide) (by decide),
    gfrcPartitionLarge_ne_gfrcPartitionSmall (n := 11) (s := 2) (by decide) (by decide)⟩⟩

end PartitionDiversity

end Papers.arxiv_2610_20087
