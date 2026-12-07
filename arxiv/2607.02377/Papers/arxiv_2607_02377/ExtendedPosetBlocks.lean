module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianhua Zheng, Yang Xu, Yidan Chen, Haibin
   Kan, Guangyue Han, "Generalized Rank Weight and Extended Generalized Poset Weight Defined For
   Codes Over Rings: A Galois Connection Approach", arXiv:2607.02377 (v4),
   https://arxiv.org/abs/2607.02377. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.QuasiFrobenius.BilinearDuality
public import Papers.arxiv_2607_02377.GaloisDuality
import Mathlib.Tactic

/-!
# Block Submodules and Poset Ideal Chains for EGPWs (`arXiv:2607.02377v4`)

Formalization of the Section 5 preamble, Lemma 5.1, and the antitone poset-ideal chain step
lemmas (`[33, Lemma 2]`) of Jianhua Zheng, Yang Xu, Yidan Chen, Haibin Kan, and Guangyue Han,
*Generalized Rank Weight and Extended Generalized Poset Weight Defined For Codes Over Rings: A
Galois Connection Approach* (`arXiv:2607.02377v4`), proved under standard Lean axioms.

## Main declarations

- **Bimodule annihilators and set products**: `bimodRightAnn`, `bimodLeftAnn`, `leftSetMul`,
  `rightSetMul`.
- **Block submodules and Lemma 5.1**: `rhoSubmodule`, `deltaSubmodule`, `rhoFiber`, `deltaFiber`,
  `rhoSubmodule_eq_pi`, `deltaSubmodule_eq_pi`, `toNat_length_rhoSubmodule`,
  `toNat_length_deltaSubmodule`.
- **Antitone poset ideal chains (`[33, Lemma 2]`)**: `posetIdealChains`,
  `const_empty_mem_posetIdealChains`, `const_univ_mem_posetIdealChains`, `sum_ncard_le_mul_card`,
  `exists_posetIdealChain_superset_sum_ncard_eq`, `exists_posetIdealChain_subset_unique_pred`.

## Source correspondence

- **Section 5 preamble**: `bimodRightAnn`, `bimodLeftAnn`, `leftSetMul`, `rightSetMul`,
  `rhoSubmodule`, `deltaSubmodule`.
- **Section 5, Lemma 5.1**: `rhoFiber`, `deltaFiber`, `rhoSubmodule_eq_pi`, `deltaSubmodule_eq_pi`,
  `toNat_length_rhoSubmodule`, `toNat_length_deltaSubmodule`.
- **Antitone ideal-chain lemmas (`[33, Lemma 2]`)**: `posetIdealChains`,
  `const_empty_mem_posetIdealChains`, `const_univ_mem_posetIdealChains`, `sum_ncard_le_mul_card`,
  `exists_posetIdealChain_superset_sum_ncard_eq`, `exists_posetIdealChain_subset_unique_pred`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_02377

/-! ### Bimodule annihilators, scalar-multiplied set actions, and block submodules -/

/-- The right $S$-submodule $A^{\ddag} = \{u \in M \mid \forall a \in A,\; a u = 0\}$ of an
$(R, S)$-bimodule $M$ annihilated on the left by $A \subseteq R$. -/
def bimodRightAnn (S : Type*) {R M : Type*} [Ring R] [Ring S] [AddCommGroup M]
    [Module R M] [Module Sᵐᵒᵖ M] [SMulCommClass R Sᵐᵒᵖ M] (A : Set R) : Submodule Sᵐᵒᵖ M where
  carrier := {u : M | ∀ a ∈ A, a • u = 0}
  add_mem' hu hv a ha := by rw [smul_add, hu a ha, hv a ha, add_zero]
  zero_mem' _ _ := smul_zero _
  smul_mem' b {_} hu a ha := by rw [smul_comm a b, hu a ha, smul_zero]

/-- The left $R$-submodule ${}^{\ddag}B = \{u \in M \mid \forall b \in B,\; u b = 0\}$ of an
$(R, S)$-bimodule $M$ annihilated on the right by $B \subseteq S$. -/
def bimodLeftAnn (R : Type*) {S M : Type*} [Ring R] [Ring S] [AddCommGroup M]
    [Module R M] [Module Sᵐᵒᵖ M] [SMulCommClass R Sᵐᵒᵖ M] (B : Set S) : Submodule R M where
  carrier := {u : M | ∀ b ∈ B, MulOpposite.op b • u = 0}
  add_mem' hu hv b hb := by rw [smul_add, hu b hb, hv b hb, add_zero]
  zero_mem' _ _ := smul_zero _
  smul_mem' r {_} hu b hb := by rw [← smul_comm r (MulOpposite.op b), hu b hb, smul_zero]

section BimodAnn

variable {R S M : Type*} [Ring R] [Ring S] [AddCommGroup M]
  [Module R M] [Module Sᵐᵒᵖ M] [SMulCommClass R Sᵐᵒᵖ M]

@[simp, grind =] theorem mem_bimodRightAnn {A : Set R} {u : M} :
    u ∈ bimodRightAnn S A ↔ ∀ a ∈ A, a • u = 0 := by rfl

/-- Inclusion reversal for `bimodRightAnn`. -/
theorem bimodRightAnn_anti {A₁ A₂ : Set R} (h : A₁ ⊆ A₂) :
    bimodRightAnn S (M := M) A₂ ≤ bimodRightAnn S (M := M) A₁ := fun _ hu a ha ↦ hu a (h ha)

@[simp] theorem bimodRightAnn_empty : bimodRightAnn S (M := M) (∅ : Set R) = ⊤ := by ext; simp

@[simp] theorem bimodRightAnn_univ : bimodRightAnn S (M := M) (Set.univ : Set R) = ⊥ := by
  ext u; simp only [mem_bimodRightAnn, Set.mem_univ, forall_const, Submodule.mem_bot]
  exact ⟨fun h ↦ by simpa using h 1, fun h a ↦ by simp [h]⟩

theorem bimodRightAnn_top :
    bimodRightAnn S (M := M) ((⊤ : Ideal R) : Set R) = ⊥ := by simp

@[simp, grind =] theorem mem_bimodLeftAnn {B : Set S} {u : M} :
    u ∈ bimodLeftAnn R B ↔ ∀ b ∈ B, MulOpposite.op b • u = 0 := by rfl

/-- Inclusion reversal for `bimodLeftAnn`. -/
theorem bimodLeftAnn_anti {B₁ B₂ : Set S} (h : B₁ ⊆ B₂) :
    bimodLeftAnn R (M := M) B₂ ≤ bimodLeftAnn R (M := M) B₁ := fun _ hu b hb ↦ hu b (h hb)

@[simp] theorem bimodLeftAnn_empty : bimodLeftAnn R (M := M) (∅ : Set S) = ⊤ := by ext; simp

@[simp] theorem bimodLeftAnn_univ : bimodLeftAnn R (M := M) (Set.univ : Set S) = ⊥ := by
  ext u; simp only [mem_bimodLeftAnn, Set.mem_univ, forall_const, Submodule.mem_bot]
  exact ⟨fun h ↦ by simpa using h 1, fun h b ↦ by simp [h]⟩

theorem bimodLeftAnn_top :
    bimodLeftAnn R (M := M) ((⊤ : Submodule Sᵐᵒᵖ S) : Set S) = ⊥ := by simp

end BimodAnn

/-- Pointwise left scalar set product $A D = \{t \mapsto a \cdot \alpha_t \mid a \in A,\;
\alpha \in D\} \subseteq M^{\Omega}$. -/
def leftSetMul {R Ω M : Type*} [SMul R M] (A : Set R) (D : Set (Ω → M)) : Set (Ω → M) :=
  {fun t ↦ a • α t | (a ∈ A) (α ∈ D)}

@[simp, grind =] theorem mem_leftSetMul {R Ω M : Type*} [SMul R M] {A : Set R}
    {D : Set (Ω → M)} {β : Ω → M} :
    β ∈ leftSetMul A D ↔ ∃ a ∈ A, ∃ α ∈ D, (fun t ↦ a • α t) = β := by rfl

/-- Monotonicity of `leftSetMul` in both arguments. -/
theorem leftSetMul_mono {R Ω M : Type*} [SMul R M] {A₁ A₂ : Set R} {D₁ D₂ : Set (Ω → M)}
    (hA : A₁ ⊆ A₂) (hD : D₁ ⊆ D₂) : leftSetMul A₁ D₁ ⊆ leftSetMul A₂ D₂ :=
  fun _ ⟨a, ha, α, hα, h⟩ ↦ ⟨a, hA ha, α, hD hα, h⟩

/-- Coordinate membership in `hammingSupport (leftSetMul A D)`. -/
theorem mem_hammingSupport_leftSetMul {R Ω M : Type*} [Zero M] [SMul R M] {A : Set R}
    {D : Set (Ω → M)} {t : Ω} :
    t ∈ hammingSupport (leftSetMul A D) ↔ ∃ a ∈ A, ∃ α ∈ D, a • α t ≠ 0 := by
  simp only [mem_hammingSupport, mem_leftSetMul]
  exact ⟨fun ⟨_, ⟨a, ha, α, hα, rfl⟩, hne⟩ ↦ ⟨a, ha, α, hα, hne⟩,
    fun ⟨a, ha, α, hα, hne⟩ ↦ ⟨_, ⟨a, ha, α, hα, rfl⟩, hne⟩⟩

/-- Pointwise right scalar set product $D B = \{t \mapsto \alpha_t \cdot b \mid \alpha \in D,\;
b \in B\} \subseteq M^{\Omega}$. -/
def rightSetMul {S Ω M : Type*} [Ring S] [AddCommGroup M] [Module Sᵐᵒᵖ M]
    (D : Set (Ω → M)) (B : Set S) : Set (Ω → M) :=
  {fun t ↦ MulOpposite.op b • α t | (α ∈ D) (b ∈ B)}

@[simp, grind =] theorem mem_rightSetMul {S Ω M : Type*} [Ring S] [AddCommGroup M]
    [Module Sᵐᵒᵖ M] {D : Set (Ω → M)} {B : Set S} {β : Ω → M} :
    β ∈ rightSetMul D B ↔ ∃ α ∈ D, ∃ b ∈ B, (fun t ↦ MulOpposite.op b • α t) = β := by rfl

/-- Monotonicity of `rightSetMul` in both arguments. -/
theorem rightSetMul_mono {S Ω M : Type*} [Ring S] [AddCommGroup M] [Module Sᵐᵒᵖ M]
    {D₁ D₂ : Set (Ω → M)} {B₁ B₂ : Set S} (hD : D₁ ⊆ D₂) (hB : B₁ ⊆ B₂) :
    rightSetMul D₁ B₁ ⊆ rightSetMul D₂ B₂ :=
  fun _ ⟨α, hα, b, hb, h⟩ ↦ ⟨α, hD hα, b, hB hb, h⟩

/-- Coordinate membership in `hammingSupport (rightSetMul D B)`. -/
theorem mem_hammingSupport_rightSetMul {S Ω M : Type*} [Ring S] [AddCommGroup M]
    [Module Sᵐᵒᵖ M] {D : Set (Ω → M)} {B : Set S} {t : Ω} :
    t ∈ hammingSupport (rightSetMul D B) ↔ ∃ α ∈ D, ∃ b ∈ B, MulOpposite.op b • α t ≠ 0 := by
  simp only [mem_hammingSupport, mem_rightSetMul]
  exact ⟨fun ⟨_, ⟨α, hα, b, hb, rfl⟩, hne⟩ ↦ ⟨α, hα, b, hb, hne⟩,
    fun ⟨α, hα, b, hb, hne⟩ ↦ ⟨_, ⟨α, hα, b, hb, rfl⟩, hne⟩⟩

/-- Right $S$-submodule $\rho_{(A_0, \dots, A_s)}(I_0, \dots, I_s) = \{\alpha \in M^{\Omega} \mid
\forall i,\; \chi(A_i \alpha) \subseteq I_i\}$. -/
def rhoSubmodule (S : Type*) {R Ω M : Type*} {s : ℕ}
    [Ring R] [Ring S] [AddCommGroup M] [Module R M] [Module Sᵐᵒᵖ M] [SMulCommClass R Sᵐᵒᵖ M]
    (A : Fin (s + 1) → Ideal R) (I : Fin (s + 1) → Set Ω) : Submodule Sᵐᵒᵖ (Ω → M) where
  carrier := {α : Ω → M | ∀ i, hammingSupport (leftSetMul (A i : Set R) {α}) ⊆ I i}
  add_mem' {α β} hα hβ i t ht := by
    obtain ⟨a, ha, _, rfl, hne⟩ := mem_hammingSupport_leftSetMul.mp ht
    rw [Pi.add_apply, smul_add] at hne
    by_cases h1 : a • α t = 0
    · rw [h1, zero_add] at hne; exact hβ i (mem_hammingSupport_leftSetMul.mpr ⟨a, ha, β, rfl, hne⟩)
    · exact hα i (mem_hammingSupport_leftSetMul.mpr ⟨a, ha, α, rfl, h1⟩)
  zero_mem' i t ht := by
    obtain ⟨a, _, _, rfl, hne⟩ := mem_hammingSupport_leftSetMul.mp ht
    exact absurd (smul_zero a) hne
  smul_mem' b {α} hα i t ht := by
    obtain ⟨a, ha, _, rfl, hne⟩ := mem_hammingSupport_leftSetMul.mp ht
    refine hα i (mem_hammingSupport_leftSetMul.mpr ⟨a, ha, α, rfl, fun h0 ↦ hne ?_⟩)
    rw [Pi.smul_apply, smul_comm a b, h0, smul_zero]

/-- Left $R$-submodule $\delta_{(B_0, \dots, B_s)}(I_0, \dots, I_s) = \{\alpha \in M^{\Omega} \mid
\forall i,\; \chi(\alpha B_i) \subseteq I_i\}$. -/
def deltaSubmodule (R : Type*) {S Ω M : Type*} {s : ℕ}
    [Ring R] [Ring S] [AddCommGroup M] [Module R M] [Module Sᵐᵒᵖ M] [SMulCommClass R Sᵐᵒᵖ M]
    (B : Fin (s + 1) → Submodule Sᵐᵒᵖ S) (I : Fin (s + 1) → Set Ω) : Submodule R (Ω → M) where
  carrier := {α : Ω → M | ∀ i, hammingSupport (rightSetMul {α} (B i : Set S)) ⊆ I i}
  add_mem' {α β} hα hβ i t ht := by
    obtain ⟨_, rfl, b, hb, hne⟩ := mem_hammingSupport_rightSetMul.mp ht
    rw [Pi.add_apply, smul_add] at hne
    by_cases h1 : MulOpposite.op b • α t = 0
    · rw [h1, zero_add] at hne
      exact hβ i (mem_hammingSupport_rightSetMul.mpr ⟨β, rfl, b, hb, hne⟩)
    · exact hα i (mem_hammingSupport_rightSetMul.mpr ⟨α, rfl, b, hb, h1⟩)
  zero_mem' i t ht := by
    obtain ⟨_, rfl, b, _, hne⟩ := mem_hammingSupport_rightSetMul.mp ht
    exact absurd (smul_zero (MulOpposite.op b)) hne
  smul_mem' r {α} hα i t ht := by
    obtain ⟨_, rfl, b, hb, hne⟩ := mem_hammingSupport_rightSetMul.mp ht
    refine hα i (mem_hammingSupport_rightSetMul.mpr ⟨α, rfl, b, hb, fun h0 ↦ hne ?_⟩)
    rw [Pi.smul_apply, ← smul_comm r (MulOpposite.op b), h0, smul_zero]

section BlockOps

variable {R S Ω M : Type*} [Ring R] [Ring S] [AddCommGroup M]
  [Module R M] [Module Sᵐᵒᵖ M] [SMulCommClass R Sᵐᵒᵖ M]

@[simp, grind =] theorem mem_rhoSubmodule {s : ℕ} {A : Fin (s + 1) → Ideal R}
    {I : Fin (s + 1) → Set Ω} {α : Ω → M} :
    α ∈ rhoSubmodule S A I ↔
      ∀ i, hammingSupport (leftSetMul (A i : Set R) {α}) ⊆ I i := by rfl

/-- Monotonicity of `rhoSubmodule` in the subset tuple `I`. -/
theorem rhoSubmodule_mono_sets {s : ℕ} (A : Fin (s + 1) → Ideal R)
    {I₁ I₂ : Fin (s + 1) → Set Ω} (h : ∀ i, I₁ i ⊆ I₂ i) :
    rhoSubmodule S (M := M) A I₁ ≤ rhoSubmodule S (M := M) A I₂ := fun _ hα i ↦ (hα i).trans (h i)

@[simp] theorem rhoSubmodule_univ {s : ℕ} (A : Fin (s + 1) → Ideal R) :
    rhoSubmodule S (M := M) A (fun _ ↦ (Set.univ : Set Ω)) = ⊤ := by ext; simp

@[simp, grind =] theorem mem_deltaSubmodule {s : ℕ} {B : Fin (s + 1) → Submodule Sᵐᵒᵖ S}
    {I : Fin (s + 1) → Set Ω} {α : Ω → M} :
    α ∈ deltaSubmodule R B I ↔
      ∀ i, hammingSupport (rightSetMul {α} (B i : Set S)) ⊆ I i := by rfl

/-- Monotonicity of `deltaSubmodule` in the subset tuple `I`. -/
theorem deltaSubmodule_mono_sets {s : ℕ} (B : Fin (s + 1) → Submodule Sᵐᵒᵖ S)
    {I₁ I₂ : Fin (s + 1) → Set Ω} (h : ∀ i, I₁ i ⊆ I₂ i) :
    deltaSubmodule R (M := M) B I₁ ≤ deltaSubmodule R (M := M) B I₂ :=
  fun _ hα i ↦ (hα i).trans (h i)

@[simp] theorem deltaSubmodule_univ {s : ℕ} (B : Fin (s + 1) → Submodule Sᵐᵒᵖ S) :
    deltaSubmodule R (M := M) B (fun _ ↦ (Set.univ : Set Ω)) = ⊤ := by ext; simp

end BlockOps

/-! ### Coordinate product decomposition and composition length of block submodules -/

section BimoduleBlocks

private noncomputable def fiberByFind {Ω K X : Type*} [Semiring K] [AddCommMonoid X] [Module K X]
    {s : ℕ} (G : Fin (s + 1) → Submodule K X) (I : Fin (s + 1) → Set Ω) (t : Ω) :
    Submodule K X :=
  @dite _ (∃ i : Fin (s + 1), t ∉ I i) (Classical.propDecidable _)
    (fun h ↦ G (@Fin.find (s + 1) (fun i ↦ t ∉ I i) (Classical.decPred _) h)) (fun _ ↦ ⊤)

private lemma fiberByFind_of_mem_last {Ω K X : Type*} [Semiring K] [AddCommMonoid X] [Module K X]
    {s : ℕ} (G : Fin (s + 1) → Submodule K X) {I : Fin (s + 1) → Set Ω} (hI : Antitone I)
    {t : Ω} (ht : t ∈ I (Fin.last s)) : fiberByFind G I t = ⊤ := by
  classical exact dite_eq_right (fun ⟨i, hi⟩ ↦ hi (hI (Fin.le_last i) ht))

private lemma fiberByFind_of_notMem_zero {Ω K X : Type*} [Semiring K] [AddCommMonoid X]
    [Module K X] {s : ℕ} (G : Fin (s + 1) → Submodule K X) {I : Fin (s + 1) → Set Ω}
    {t : Ω} (ht : t ∉ I 0) : fiberByFind G I t = G 0 := by
  classical
  have hex : ∃ i : Fin (s + 1), t ∉ I i := ⟨0, ht⟩
  rw [fiberByFind, dite_eq_left hex]; congr 1
  exact (@Fin.find_eq_zero s (fun i ↦ t ∉ I i) (Classical.decPred _) hex).mpr ht

private lemma fiberByFind_of_mem_sdiff {Ω K X : Type*} [Semiring K] [AddCommMonoid X] [Module K X]
    {s : ℕ} (G : Fin (s + 1) → Submodule K X) {I : Fin (s + 1) → Set Ω} (hI : Antitone I)
    (i : Fin s) {t : Ω} (ht : t ∈ I i.castSucc \ I i.succ) :
    fiberByFind G I t = G i.succ := by
  classical
  have hex : ∃ j : Fin (s + 1), t ∉ I j := ⟨i.succ, ht.2⟩
  rw [fiberByFind, dite_eq_left hex]; congr 1
  exact (@Fin.find_eq_iff (s + 1) (fun j ↦ t ∉ I j) (Classical.decPred _) _ hex).mpr
    ⟨ht.2, fun j hj hnot ↦ hnot (hI (Fin.le_castSucc_iff.mpr hj) ht.1)⟩

/-- Coordinate fiber $E_t$ of $\rho_{(A_0, \dots, A_s)}(I_0, \dots, I_s)$ at $t \in \Omega$. -/
noncomputable def rhoFiber (S : Type*) {R Ω M : Type*} {s : ℕ}
    [Ring R] [Ring S] [AddCommGroup M] [Module R M] [Module Sᵐᵒᵖ M] [SMulCommClass R Sᵐᵒᵖ M]
    (A : Fin (s + 1) → Ideal R) (I : Fin (s + 1) → Set Ω) (t : Ω) : Submodule Sᵐᵒᵖ M :=
  fiberByFind (fun j ↦ bimodRightAnn S (A j : Set R)) I t

section RhoFiber

variable {R S Ω M : Type*} [Ring R] [Ring S] [AddCommGroup M]
  [Module R M] [Module Sᵐᵒᵖ M] [SMulCommClass R Sᵐᵒᵖ M]

/-- On $I_s$, `rhoFiber` equals $\top$. -/
theorem rhoFiber_of_mem_last {s : ℕ} (A : Fin (s + 1) → Ideal R) {I : Fin (s + 1) → Set Ω}
    (hI : Antitone I) {t : Ω} (ht : t ∈ I (Fin.last s)) : rhoFiber S (M := M) A I t = ⊤ :=
  fiberByFind_of_mem_last _ hI ht

/-- Outside $I_0$, `rhoFiber` equals $A_0^{\ddag}$. -/
theorem rhoFiber_of_notMem_zero {s : ℕ} (A : Fin (s + 1) → Ideal R) {I : Fin (s + 1) → Set Ω}
    {t : Ω} (ht : t ∉ I 0) : rhoFiber S (M := M) A I t = bimodRightAnn S (A 0 : Set R) :=
  fiberByFind_of_notMem_zero _ ht

/-- On $I_{i - 1} \setminus I_i$, `rhoFiber` equals $A_i^{\ddag}$. -/
theorem rhoFiber_of_mem_sdiff {s : ℕ} (A : Fin (s + 1) → Ideal R) {I : Fin (s + 1) → Set Ω}
    (hI : Antitone I) (i : Fin s) {t : Ω} (ht : t ∈ I i.castSucc \ I i.succ) :
    rhoFiber S (M := M) A I t = bimodRightAnn S (A i.succ : Set R) :=
  fiberByFind_of_mem_sdiff _ hI i ht

end RhoFiber

/-- Coordinate fiber $F_t$ of $\delta_{(B_0, \dots, B_s)}(I_0, \dots, I_s)$ at $t \in \Omega$. -/
noncomputable def deltaFiber (R : Type*) {S Ω M : Type*} {s : ℕ}
    [Ring R] [Ring S] [AddCommGroup M] [Module R M] [Module Sᵐᵒᵖ M] [SMulCommClass R Sᵐᵒᵖ M]
    (B : Fin (s + 1) → Submodule Sᵐᵒᵖ S) (I : Fin (s + 1) → Set Ω) (t : Ω) : Submodule R M :=
  fiberByFind (fun j ↦ bimodLeftAnn R (B j : Set S)) I t

variable {R S Ω M : Type*} [Ring R] [Ring S] [AddCommGroup M]
  [Module R M] [Module Sᵐᵒᵖ M] [SMulCommClass R Sᵐᵒᵖ M]

/-- On $I_s$, `deltaFiber` equals $\top$. -/
theorem deltaFiber_of_mem_last {s : ℕ} (B : Fin (s + 1) → Submodule Sᵐᵒᵖ S)
    {I : Fin (s + 1) → Set Ω} (hI : Antitone I) {t : Ω} (ht : t ∈ I (Fin.last s)) :
    deltaFiber R (M := M) B I t = ⊤ :=
  fiberByFind_of_mem_last _ hI ht

/-- Outside $I_0$, `deltaFiber` equals ${}^{\ddag}B_0$. -/
theorem deltaFiber_of_notMem_zero {s : ℕ} (B : Fin (s + 1) → Submodule Sᵐᵒᵖ S)
    {I : Fin (s + 1) → Set Ω} {t : Ω} (ht : t ∉ I 0) :
    deltaFiber R (M := M) B I t = bimodLeftAnn R (B 0 : Set S) :=
  fiberByFind_of_notMem_zero _ ht

/-- On $I_{i - 1} \setminus I_i$, `deltaFiber` equals ${}^{\ddag}B_i$. -/
theorem deltaFiber_of_mem_sdiff {s : ℕ} (B : Fin (s + 1) → Submodule Sᵐᵒᵖ S)
    {I : Fin (s + 1) → Set Ω} (hI : Antitone I) (i : Fin s) {t : Ω}
    (ht : t ∈ I i.castSucc \ I i.succ) :
    deltaFiber R (M := M) B I t = bimodLeftAnn R (B i.succ : Set S) :=
  fiberByFind_of_mem_sdiff _ hI i ht

private lemma forall_notMem_imp_iff_mem_fiberByFind {K X : Type*} [Semiring K] [AddCommMonoid X]
    [Module K X] {s : ℕ} {G : Fin (s + 1) → Submodule K X} (hG : Monotone G)
    (I : Fin (s + 1) → Set Ω) (t : Ω) (u : X) :
    (∀ j : Fin (s + 1), t ∉ I j → u ∈ G j) ↔ u ∈ fiberByFind G I t := by
  classical by_cases hex : ∃ i : Fin (s + 1), t ∉ I i
  · rw [fiberByFind, dite_eq_left hex]
    exact ⟨fun h ↦ h _ (@Fin.find_spec (s + 1) (fun i ↦ t ∉ I i) (Classical.decPred _) hex),
      fun hi j htj ↦ hG (@Fin.find_le_of_pos (s + 1) (fun i ↦ t ∉ I i)
        (Classical.decPred _) hex _ htj) hi⟩
  · rw [fiberByFind, dite_eq_right hex]
    exact ⟨fun _ ↦ Submodule.mem_top, fun _ j htj ↦ absurd ⟨j, htj⟩ hex⟩

/-- Coordinate product identification $\rho_{(A_0, \dots, A_s)}(I_0, \dots, I_s) =
\prod_{t \in \Omega} E_t$. -/
theorem rhoSubmodule_eq_pi {s : ℕ} {A : Fin (s + 1) → Ideal R} {I : Fin (s + 1) → Set Ω}
    (hA : Antitone A) :
    rhoSubmodule S (M := M) A I = Submodule.pi Set.univ (rhoFiber S A I) := by
  ext α; rw [mem_rhoSubmodule, Submodule.mem_pi]
  refine ⟨fun h t _ ↦ ?_, fun h i t ht ↦ ?_⟩
  · refine (forall_notMem_imp_iff_mem_fiberByFind
      (fun _ _ hij ↦ bimodRightAnn_anti (hA hij)) I t (α t)).mp fun i hti a ha ↦ ?_
    by_contra hne
    exact hti (h i (mem_hammingSupport_leftSetMul.mpr ⟨a, ha, α, rfl, hne⟩))
  · obtain ⟨a, ha, α', hα', hne⟩ := mem_hammingSupport_leftSetMul.mp ht
    rw [Set.mem_singleton_iff.mp hα'] at hne
    by_contra hti
    exact hne (((forall_notMem_imp_iff_mem_fiberByFind
      (fun _ _ hij ↦ bimodRightAnn_anti (hA hij)) I t (α t)).mpr (h t trivial) i hti) a ha)

/-- Coordinate product identification $\delta_{(B_0, \dots, B_s)}(I_0, \dots, I_s) =
\prod_{t \in \Omega} F_t$. -/
theorem deltaSubmodule_eq_pi {s : ℕ} {B : Fin (s + 1) → Submodule Sᵐᵒᵖ S}
    {I : Fin (s + 1) → Set Ω} (hB : Antitone B) :
    deltaSubmodule R (M := M) B I = Submodule.pi Set.univ (deltaFiber R B I) := by
  ext α; rw [mem_deltaSubmodule, Submodule.mem_pi]
  refine ⟨fun h t _ ↦ ?_, fun h i t ht ↦ ?_⟩
  · refine (forall_notMem_imp_iff_mem_fiberByFind
      (fun _ _ hij ↦ bimodLeftAnn_anti (hB hij)) I t (α t)).mp fun i hti b hb ↦ ?_
    by_contra hne
    exact hti (h i (mem_hammingSupport_rightSetMul.mpr ⟨α, rfl, b, hb, hne⟩))
  · obtain ⟨α', hα', b, hb, hne⟩ := mem_hammingSupport_rightSetMul.mp ht
    rw [Set.mem_singleton_iff.mp hα'] at hne
    by_contra hti
    exact hne (((forall_notMem_imp_iff_mem_fiberByFind
      (fun _ _ hij ↦ bimodLeftAnn_anti (hB hij)) I t (α t)).mpr (h t trivial) i hti) b hb)

/-- Finite composition length of the function space `Ω → X` when `Ω` is finite and `X` has
finite composition length. -/
theorem isFiniteLength_fun {K X : Type*} [Ring K] [AddCommGroup X] [Module K X]
    [Finite Ω] (hX : IsFiniteLength K X) : IsFiniteLength K (Ω → X) := by
  let _ : Fintype Ω := Fintype.ofFinite Ω
  rw [← Module.length_ne_top_iff, Module.length_pi_of_fintype (R := K) (fun _ : Ω ↦ X)]
  exact WithTop.sum_ne_top.mpr fun _ _ ↦ Module.length_ne_top_iff.mpr hX

/-- Composition length of a full coordinate product `Submodule.pi Set.univ F` as the sum of
fiber lengths. -/
theorem toNat_length_pi_univ {K : Type*} [Ring K] {X : Type*} [AddCommGroup X] [Module K X]
    [Fintype Ω] (hX : IsFiniteLength K X) (F : Ω → Submodule K X) :
    (Module.length K ↥(Submodule.pi Set.univ F)).toNat =
      ∑ t : Ω, (Module.length K ↥(F t)).toNat := by
  let e : ↥(Submodule.pi Set.univ F) ≃ₗ[K] (∀ t : Ω, ↥(F t)) :=
    { toFun := fun α t ↦ ⟨α.1 t, α.2 t trivial⟩
      invFun := fun β ↦ ⟨fun t ↦ (β t).1, fun t _ ↦ (β t).2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [e.length_eq.trans (Module.length_pi_of_fintype (R := K) (fun t ↦ ↥(F t)))]
  have hne : ∀ t : Ω, Module.length K ↥(F t) ≠ ⊤ := fun t ↦
    Module.length_ne_top_iff.mpr (IsFiniteLength.of_injective hX (F t).injective_subtype)
  classical induction (Finset.univ : Finset Ω) using Finset.cons_induction with
  | empty => simp
  | cons a u hau ih =>
    have hsum_ne : ∑ x ∈ u, Module.length K ↥(F x) ≠ ⊤ := WithTop.sum_ne_top.mpr fun t _ ↦ hne t
    rw [Finset.sum_cons, Finset.sum_cons, ENat.toNat_add (hne a) hsum_ne, ih]

/-- Composition length of the constant product module `ι → X` as `|ι| * len_K(X)`. -/
theorem toNat_length_pi_const_eq {K ι X : Type*} [Ring K] [Fintype ι] [AddCommGroup X]
    [Module K X] :
    (Module.length K (ι → X)).toNat = Fintype.card ι * (Module.length K X).toNat := by
  rw [Module.length_pi_of_fintype (R := K) (fun _ : ι ↦ X), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ENat.toNat_mul, ENat.toNat_natCast]

private lemma sum_fiberByFind_val [Fintype Ω] {K X : Type*} [Semiring K] [AddCommMonoid X]
    [Module K X] (val : Submodule K X → ℤ) (topVal : ℤ) (htop : val ⊤ = topVal) :
    ∀ (s : ℕ) {I : Fin (s + 1) → Set Ω}, Antitone I → (G : Fin (s + 1) → Submodule K X) →
      (∑ t : Ω, val (fiberByFind G I t)) =
        (Fintype.card Ω : ℤ) * val (G 0) +
        (∑ i : Fin s, (val (G i.succ) - val (G i.castSucc)) * ((I i.castSucc).ncard : ℤ)) +
        (topVal - val (G (Fin.last s))) * ((I (Fin.last s)).ncard : ℤ)
  | 0, I, hI, G => by
    classical
    have hcard : (I 0).ncard = ∑ t : Ω, if t ∈ I 0 then (1 : ℕ) else 0 := by
      rw [Finset.sum_boole, Nat.cast_id, ← Set.ncard_coe_finset]; congr 1; ext t; simp
    have hcoord : ∀ t : Ω, val (fiberByFind G I t) =
        val (G 0) + (topVal - val (G 0)) * (if t ∈ I 0 then (1 : ℤ) else 0) := fun t ↦ by
      by_cases ht : t ∈ I 0
      · rw [fiberByFind_of_mem_last G hI (by simpa using ht), htop]
        simp only [ht, ↓reduceIte]; ring
      · rw [fiberByFind_of_notMem_zero G ht]
        simp only [ht, ↓reduceIte]; ring
    simp_rw [hcoord, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rw [show Fin.last 0 = (0 : Fin 1) from rfl, hcard, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  | s + 1, I, hI, G => by
    classical
    let I' : Fin (s + 1) → Set Ω := fun j ↦ I j.succ
    have hI' : Antitone I' := fun _ _ hij ↦ hI (Fin.succ_le_succ_iff.mpr hij)
    have ih := sum_fiberByFind_val val topVal htop s hI' (fun j ↦ G j.succ)
    have hcard0 : ((I 0).ncard : ℤ) = ∑ t : Ω, if t ∈ I 0 then (1 : ℤ) else 0 := by
      rw [Finset.sum_boole, ← Set.ncard_coe_finset]; congr 2; ext t; simp
    have hcoord : ∀ t : Ω, val (fiberByFind G I t) - val (fiberByFind (fun j ↦ G j.succ) I' t) =
        (val (G 0) - val (G 1)) * (if t ∈ I 0 then 0 else 1) := fun t ↦ by
      by_cases ht0 : t ∈ I 0
      · have hd : fiberByFind G I t = fiberByFind (fun j ↦ G j.succ) I' t := by
          simp only [fiberByFind]
          by_cases h' : ∃ j : Fin (s + 1), t ∉ I j.succ
          · obtain ⟨j, hj⟩ := h'; have hex : ∃ i : Fin (s + 2), t ∉ I i := ⟨j.succ, hj⟩
            rw [dite_eq_left hex, dite_eq_left ⟨j, hj⟩]; congr 1
            exact @Fin.find_of_not_zero (s + 1) (fun i ↦ t ∉ I i) (Classical.decPred _) hex
              (not_not.mpr ht0)
          · rw [dite_eq_right (fun ⟨i, hi⟩ ↦ Fin.cases (fun h0 ↦ h0 ht0) (fun j hj ↦ h' ⟨j, hj⟩)
              i hi), dite_eq_right h']
        rw [hd, sub_self]; simp only [ht0, ↓reduceIte, mul_zero]
      · have ht1 : t ∉ I' 0 := fun h ↦ ht0 (hI (Fin.zero_le _) h)
        rw [fiberByFind_of_notMem_zero G ht0, fiberByFind_of_notMem_zero _ ht1]
        simp only [ht0, ↓reduceIte, mul_one]; rfl
    have hdiff : ∑ t : Ω, val (fiberByFind G I t) -
        ∑ t : Ω, val (fiberByFind (fun j ↦ G j.succ) I' t) =
        (val (G 0) - val (G 1)) * ((Fintype.card Ω : ℤ) - ((I 0).ncard : ℤ)) := by
      rw [← Finset.sum_sub_distrib]; simp_rw [hcoord, ← Finset.mul_sum]
      congr 1; rw [hcard0, ← Finset.card_univ (α := Ω)]
      have hsub : ∀ t : Ω, (1 : ℤ) - (if t ∈ I 0 then 1 else 0) = if t ∈ I 0 then 0 else 1 :=
        fun t ↦ by split_ifs <;> ring
      simp_rw [← hsub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one]
    rw [ih] at hdiff
    simp only [I', Fin.succ_castSucc, Fin.succ_last, Fin.succ_zero_eq_one,
      Nat.succ_eq_add_one] at hdiff
    rw [Fin.sum_univ_succ, Fin.castSucc_zero, Fin.succ_zero_eq_one]
    linarith

private lemma toNat_length_pi_fiberByFind [Fintype Ω] {K X : Type*} [Ring K] [AddCommGroup X]
    [Module K X] (hX : IsFiniteLength K X) {s : ℕ} {I : Fin (s + 1) → Set Ω} (hI : Antitone I)
    (G : Fin (s + 1) → Submodule K X) :
    ((Module.length K ↥(Submodule.pi Set.univ (fiberByFind G I))).toNat : ℤ) =
      (Fintype.card Ω : ℤ) * ((Module.length K ↥(G 0)).toNat : ℤ) +
      (∑ i : Fin s, (((Module.length K ↥(G i.succ)).toNat : ℤ) -
        ((Module.length K ↥(G i.castSucc)).toNat : ℤ)) * ((I i.castSucc).ncard : ℤ)) +
      (((Module.length K X).toNat : ℤ) - ((Module.length K ↥(G (Fin.last s))).toNat : ℤ)) *
        ((I (Fin.last s)).ncard : ℤ) := by
  rw [toNat_length_pi_univ hX, Nat.cast_sum]
  exact sum_fiberByFind_val (fun U : Submodule K X ↦ ((Module.length K ↥U).toNat : ℤ))
    ((Module.length K X).toNat : ℤ) (by rw [Submodule.topEquiv.length_eq]) s hI G

/-- Exact composition-length formula for $\rho_{(A_0, \dots, A_s)}(I_0, \dots, I_s)$ as a right
$S$-submodule of $M^{\Omega}$. -/
theorem toNat_length_rhoSubmodule [Fintype Ω] (hMS : IsFiniteLength Sᵐᵒᵖ M) {s : ℕ}
    {A : Fin (s + 1) → Ideal R} {I : Fin (s + 1) → Set Ω} (hI : Antitone I) (hA : Antitone A) :
    ((Module.length Sᵐᵒᵖ ↥(rhoSubmodule S (M := M) A I)).toNat : ℤ) =
      (Fintype.card Ω : ℤ) *
        ((Module.length Sᵐᵒᵖ ↥(bimodRightAnn S (M := M) (A 0 : Set R))).toNat : ℤ) +
      (∑ i : Fin s,
        (((Module.length Sᵐᵒᵖ ↥(bimodRightAnn S (M := M) (A i.succ : Set R))).toNat : ℤ) -
          ((Module.length Sᵐᵒᵖ ↥(bimodRightAnn S (M := M) (A i.castSucc : Set R))).toNat : ℤ)) *
          ((I i.castSucc).ncard : ℤ)) +
      (((Module.length Sᵐᵒᵖ M).toNat : ℤ) -
        ((Module.length Sᵐᵒᵖ ↥(bimodRightAnn S (M := M) (A (Fin.last s) : Set R))).toNat : ℤ)) *
        ((I (Fin.last s)).ncard : ℤ) := by
  rw [rhoSubmodule_eq_pi hA]
  exact toNat_length_pi_fiberByFind hMS hI (fun j ↦ bimodRightAnn S (M := M) (A j : Set R))

/-- Exact composition-length formula for $\delta_{(B_0, \dots, B_s)}(I_0, \dots, I_s)$ as a left
$R$-submodule of $M^{\Omega}$. -/
theorem toNat_length_deltaSubmodule [Fintype Ω] (hMR : IsFiniteLength R M) {s : ℕ}
    {B : Fin (s + 1) → Submodule Sᵐᵒᵖ S} {I : Fin (s + 1) → Set Ω}
    (hI : Antitone I) (hB : Antitone B) :
    ((Module.length R ↥(deltaSubmodule R (M := M) B I)).toNat : ℤ) =
      (Fintype.card Ω : ℤ) *
        ((Module.length R ↥(bimodLeftAnn R (M := M) (B 0 : Set S))).toNat : ℤ) +
      (∑ i : Fin s,
        (((Module.length R ↥(bimodLeftAnn R (M := M) (B i.succ : Set S))).toNat : ℤ) -
          ((Module.length R ↥(bimodLeftAnn R (M := M) (B i.castSucc : Set S))).toNat : ℤ)) *
          ((I i.castSucc).ncard : ℤ)) +
      (((Module.length R M).toNat : ℤ) -
        ((Module.length R ↥(bimodLeftAnn R (M := M) (B (Fin.last s) : Set S))).toNat : ℤ)) *
        ((I (Fin.last s)).ncard : ℤ) := by
  rw [deltaSubmodule_eq_pi hB]
  exact toNat_length_pi_fiberByFind hMR hI (fun j ↦ bimodLeftAnn R (M := M) (B j : Set S))

end BimoduleBlocks

/-! ### Antitone chains of poset ideals and single-element step extensions -/

section PosetIdealChains

/-- The family $T = \{(I_0, \dots, I_s) \in \mathcal{I}(\mathbf{P})^{[0, s]} \mid
I_i \subseteq I_{i - 1} \text{ for all } i \in [1, s]\}$ of antitone chains of poset ideals. -/
def posetIdealChains (Ω : Type*) [Preorder Ω] (s : ℕ) : Set (Fin (s + 1) → Set Ω) :=
  {I | (∀ i, IsPosetIdeal (I i)) ∧ Antitone I}

theorem posetIdealChains_def (Ω : Type*) [Preorder Ω] (s : ℕ) :
    posetIdealChains Ω s = {I | (∀ i, IsPosetIdeal (I i)) ∧ Antitone I} := by rfl

@[simp, grind =] theorem mem_posetIdealChains {Ω : Type*} [Preorder Ω] {s : ℕ}
    {I : Fin (s + 1) → Set Ω} :
    I ∈ posetIdealChains Ω s ↔ (∀ i, IsPosetIdeal (I i)) ∧ Antitone I := by rfl

/-- The constant empty tuple belongs to `posetIdealChains Ω s`. -/
theorem const_empty_mem_posetIdealChains (Ω : Type*) [Preorder Ω] (s : ℕ) :
    (fun _ : Fin (s + 1) ↦ (∅ : Set Ω)) ∈ posetIdealChains Ω s :=
  ⟨fun _ ↦ isPosetIdeal_empty, fun _ _ _ ↦ Set.Subset.rfl⟩

/-- The constant universal tuple belongs to `posetIdealChains Ω s`. -/
theorem const_univ_mem_posetIdealChains (Ω : Type*) [Preorder Ω] (s : ℕ) :
    (fun _ : Fin (s + 1) ↦ (Set.univ : Set Ω)) ∈ posetIdealChains Ω s :=
  ⟨fun _ ↦ isPosetIdeal_univ, fun _ _ _ ↦ Set.Subset.rfl⟩

/-- Upper bound $\sum_{i = 0}^s |I_i| \le (s + 1) |\Omega|$ for any subset tuple on a finite
type. -/
theorem sum_ncard_le_mul_card {Ω : Type*} [Fintype Ω] {s : ℕ} (I : Fin (s + 1) → Set Ω) :
    ∑ i : Fin (s + 1), (I i).ncard ≤ (s + 1) * Fintype.card Ω := by
  calc ∑ i : Fin (s + 1), (I i).ncard
      ≤ ∑ _i : Fin (s + 1), Fintype.card Ω := Finset.sum_le_sum fun i _ ↦
        (Set.ncard_le_ncard (Set.subset_univ (I i))).trans_eq
          ((Set.ncard_univ Ω).trans Nat.card_eq_fintype_card)
    _ = (s + 1) * Fintype.card Ω := by simp

private lemma exists_posetIdealChain_superset_sum_ncard_succ {Ω : Type*} [PartialOrder Ω]
    [Fintype Ω] {s : ℕ} {L : Fin (s + 1) → Set Ω} (hL : L ∈ posetIdealChains Ω s)
    (hlt : ∑ i : Fin (s + 1), (L i).ncard < (s + 1) * Fintype.card Ω) :
    ∃ I ∈ posetIdealChains Ω s,
      (∀ i, L i ⊆ I i) ∧ ∑ i : Fin (s + 1), (I i).ncard = ∑ i : Fin (s + 1), (L i).ncard + 1 := by
  classical
  have hex : ∃ i : Fin (s + 1), L i ≠ Set.univ := by
    by_contra hall; push Not at hall
    have hsum : ∑ i : Fin (s + 1), (L i).ncard = (s + 1) * Fintype.card Ω := by simp [hall]
    omega
  let p : Fin (s + 1) := Fin.find (fun i : Fin (s + 1) ↦ L i ≠ Set.univ) hex
  obtain ⟨J, hJ_ideal, hLpJ, hJ_card⟩ :=
    exists_isPosetIdeal_superset_ncard_succ (hL.1 p) (Fin.find_spec hex)
  let I : Fin (s + 1) → Set Ω := Function.update L p J
  refine ⟨I, ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩, fun i ↦ ?_, ?_⟩
  · by_cases hip : i = p
    · subst hip; simpa [I] using hJ_ideal
    · simp [I, hip, hL.1 i]
  · rcases eq_or_lt_of_le hij with rfl | hlt_ij
    · exact Set.Subset.rfl
    · by_cases hjp : j = p
      · subst hjp
        have hlt_find : i < Fin.find (fun i : Fin (s + 1) ↦ L i ≠ Set.univ) hex := hlt_ij
        have hLi : L i = Set.univ := not_not.mp (Fin.find_min hex hlt_find)
        simp [I, ne_of_lt hlt_ij, hLi]
      · by_cases hip : i = p
        · subst hip; simp only [I, Function.update_of_ne hjp, Function.update_self]
          exact (hL.2 hij).trans hLpJ
        · simp only [I, Function.update_of_ne hip, Function.update_of_ne hjp]; exact hL.2 hij
  · by_cases hip : i = p
    · subst hip; simpa [I] using hLpJ
    · simp [I, hip]
  · have hupd : (fun i ↦ (I i).ncard) = Function.update (fun i ↦ (L i).ncard) p J.ncard := by
      ext i; by_cases hip : i = p <;> simp [I, hip]
    rw [hupd, Finset.sum_update_of_mem (Finset.mem_univ p), hJ_card]
    have hsdiff := Finset.sum_erase_add Finset.univ (fun i ↦ (L i).ncard) (Finset.mem_univ p)
    rw [← Finset.sdiff_singleton_eq_erase] at hsdiff; omega

/-- Any antitone poset ideal chain $L \in T$ with $\sum_i |L_i| \le l \le (s + 1) |\Omega|$
extends componentwise to an antitone poset ideal chain $I \in T$ with $\sum_i |I_i| = l$. -/
theorem exists_posetIdealChain_superset_sum_ncard_eq {Ω : Type*} [PartialOrder Ω] [Fintype Ω]
    {s : ℕ} {L : Fin (s + 1) → Set Ω} (hL : L ∈ posetIdealChains Ω s) {l : ℕ}
    (hle : ∑ i : Fin (s + 1), (L i).ncard ≤ l) (hl : l ≤ (s + 1) * Fintype.card Ω) :
    ∃ I ∈ posetIdealChains Ω s, (∀ i, L i ⊆ I i) ∧ ∑ i : Fin (s + 1), (I i).ncard = l := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle; clear hle
  induction d generalizing L with
  | zero => exact ⟨L, hL, fun _ ↦ Set.Subset.rfl, by simp⟩
  | succ d ih =>
    obtain ⟨M, hM, hLM, _⟩ := exists_posetIdealChain_superset_sum_ncard_succ hL (by omega)
    obtain ⟨I, hI, hMI, _⟩ := ih hM (by omega)
    exact ⟨I, hI, fun i ↦ (hLM i).trans (hMI i), by omega⟩

/-- Any antitone poset ideal chain $I \in T$ with $\sum_i |I_i| \ge 1$ contains an antitone poset
ideal chain $L \in T$ differing from $I$ at a single coordinate $p$ with $|L_p| + 1 = |I_p|$. -/
theorem exists_posetIdealChain_subset_unique_pred {Ω : Type*} [PartialOrder Ω] [Finite Ω]
    {s : ℕ} {I : Fin (s + 1) → Set Ω} (hI : I ∈ posetIdealChains Ω s)
    (hpos : 1 ≤ ∑ i : Fin (s + 1), (I i).ncard) :
    ∃ L ∈ posetIdealChains Ω s, ∃ p : Fin (s + 1),
      (∀ i, L i ⊆ I i) ∧ (L p).ncard + 1 = (I p).ncard ∧ (∀ i ≠ p, L i = I i) := by
  classical
  have hex : ∃ j : Fin (s + 1), (I (Fin.rev j)).Nonempty := by
    by_contra hall; push Not at hall
    have hzero : ∀ i : Fin (s + 1), I i = ∅ := fun i ↦ by simpa using hall (Fin.rev i)
    simp [hzero] at hpos
  let q : Fin (s + 1) := Fin.find (fun j : Fin (s + 1) ↦ (I (Fin.rev j)).Nonempty) hex
  let p : Fin (s + 1) := Fin.rev q
  obtain ⟨J, hJ_ideal, hJIp, hJ_card⟩ :=
    exists_isPosetIdeal_subset_ncard_pred (hI.1 p) (Fin.find_spec hex)
  let L : Fin (s + 1) → Set Ω := Function.update I p J
  refine ⟨L, ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩, p, fun i ↦ ?_, by simpa [L] using hJ_card,
    fun i hip ↦ by simp [L, hip]⟩
  · by_cases hip : i = p
    · subst hip; simpa [L] using hJ_ideal
    · simp [L, hip, hI.1 i]
  · rcases eq_or_lt_of_le hij with rfl | hlt_ij
    · exact Set.Subset.rfl
    · by_cases hip : i = p
      · subst hip
        have hlt_find :
            Fin.rev j < Fin.find (fun j : Fin (s + 1) ↦ (I (Fin.rev j)).Nonempty) hex := by
          change Fin.rev j < q
          have h1 := Fin.rev_lt_rev.mpr hlt_ij
          rwa [show Fin.rev p = q from Fin.rev_rev q] at h1
        have hmin : ¬ (I (Fin.rev (Fin.rev j))).Nonempty := Fin.find_min hex hlt_find
        rw [Fin.rev_rev, Set.not_nonempty_iff_eq_empty] at hmin; simp [L, ne_of_gt hlt_ij, hmin]
      · by_cases hjp : j = p
        · subst hjp; simp only [L, Function.update_self, Function.update_of_ne hip]
          exact hJIp.trans (hI.2 hij)
        · simp only [L, Function.update_of_ne hip, Function.update_of_ne hjp]; exact hI.2 hij
  · by_cases hip : i = p
    · subst hip; simpa [L] using hJIp
    · simp [L, hip]

end PosetIdealChains

end Papers.arxiv_2607_02377
