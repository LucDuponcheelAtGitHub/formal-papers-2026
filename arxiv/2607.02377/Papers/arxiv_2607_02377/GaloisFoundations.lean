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

public import PaperLib.InformationTheory.GeneralizedHammingWeight.Hierarchy
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Order.UpperLower.Closure
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic

/-!
# Galois Connection Foundations and Singleton Bounds (`arXiv:2607.02377v4`)

Formalization of the poset ideal and support notions from Section 2, the Galois connection
foundations on integer intervals from Section 2.1, and the coding-theoretic properties of Galois
connections from Subsections 3.1--3.5 of Jianhua Zheng, Yang Xu, Yidan Chen, Haibin Kan, and
Guangyue Han, *Generalized Rank Weight and Extended Generalized Poset Weight Defined For Codes
Over Rings: A Galois Connection Approach* (`arXiv:2607.02377v4`), proved under standard Lean
axioms.

## Main declarations

- **Poset ideals and supports**: `intIcc`, `IsPosetIdeal`, `posetIdeals`, `posetIdealClosure`,
  `exists_isPosetIdeal_superset_ncard_succ`, `exists_isPosetIdeal_subset_ncard_pred`,
  `hammingSupport`, `hammingSupport_coe_eq_subcodeSupport`, `posetSupport`.
- **Integer Galois connections and dual profiles**: `IsIntGaloisConnection`,
  `isIntGaloisConnection_iff_galoisConnection`, `isIntGaloisConnection_iff_monotoneOn`,
  `galoisLeftOfMaps`, `galoisRightOfMaps`, `isIntGaloisConnection_galoisOfMaps`,
  `dualProfile`, `dualWeight`, `isIntGaloisConnection_dualWeight`,
  `eqOn_dualWeight_of_isIntGaloisConnection`.
- **Floor and ceiling division bridges**: `floor_div_eq_div`, `ceil_div_eq_add_sub_one_div`,
  `le_div_iff_mul_le`, `ceil_div_le_iff`, `le_ceil_div_iff`, `sub_div_eq_add_sub_one_div`.
- **Fibers, scaling, and Singleton bounds**: `fiber_right_eq_Icc`, `fiber_left_eq_Icc`,
  `isIntGaloisConnection_ceil_div_mul`, `singleton_profile_bounds`, `singleton_bound`,
  `right_eq_of_singleton_eq`, `left_eq_ceil_of_singleton_eq`, `generalized_singleton_bound`,
  `dual_generalized_singleton_bound_ceil`, `singleton_eq_iff_dual_singleton_eq_and_add_eq`.

## Source correspondence

- Section 2 preamble: `intIcc`, `IsPosetIdeal`, `posetIdeals`, `posetIdealClosure`,
  `isPosetIdeal_orderDual_iff_compl`, `hammingSupport`, `posetSupport`.
- Section 2.1: Definition 2.1 (`IsIntGaloisConnection`), Remark 2.1
  (`isIntGaloisConnection_iff_monotoneOn`, `IsIntGaloisConnection.isLeast_left`,
  `IsIntGaloisConnection.isGreatest_right`), Lemma 2.1 (`galoisLeftOfMaps`, `galoisRightOfMaps`,
  `isIntGaloisConnection_galoisOfMaps`), Lemma 2.2 (`IsIntGaloisConnection.apply_zero_left`,
  `IsIntGaloisConnection.apply_top_right`, `IsIntGaloisConnection.step_bound_iff_lower_step`),
  Lemma 2.3 (`le_mul_of_step_bound`, `dualProfile`, `dualWeight`,
  `isIntGaloisConnection_dualWeight`, `eqOn_dualWeight_of_isIntGaloisConnection`,
  `one_le_apply_one_left`, `zero_fiber_right_eq_Icc`, `one_le_dual_apply_one`,
  `zero_fiber_dualProfile_eq_Icc`).
- Subsection 3.1: Proposition 3.1 (`fiber_right_eq_Icc`, `mem_image_right_iff`,
  `fiber_left_eq_Icc`, `mem_image_left_iff`).
- Subsection 3.2: Proposition 3.2 (`isIntGaloisConnection_ceil_div_mul`,
  `eqOn_ceil_div_of_isIntGaloisConnection_mul`).
- Subsection 3.3: Proposition 3.3 (`singleton_profile_bounds`, `singleton_bound`) and
  Theorem 3.1 (`right_eq_of_singleton_eq`, `left_eq_ceil_of_singleton_eq`).
- Subsection 3.4: Theorem 3.2 (`add_one_le_apply_add_step`, `apply_add_sub_div_le`,
  `generalized_singleton_bound`, `eq_generalized_singleton_of_modEq`), Theorem 3.3
  (`dual_add_one_le_apply_add_step`, `dual_generalized_singleton_bound_ceil`), and Proposition 3.4
  (`right_eq_of_ge_sub_dual_one`, `dim_eq_mul_dual_one_sub_one_add`,
  `left_eq_generalized_singleton_of_ge`, `dualProfile_eq_of_ge_sub_apply_one`,
  `dim_eq_mul_sub_apply_one_sub_dualProfile`, `dual_eq_generalized_singleton_of_ge_ceil`).
- Subsection 3.5: Theorem 3.4 (`mul_dual_one_sub_one_le_and_le_mul`, `apply_one_add_dual_one_le`,
  `singleton_eq_iff_dual_singleton_eq_and_add_eq`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_02377

/-! ### Integer intervals, poset ideals, and supports -/

/-- The closed integer interval $[a, b] = \{i \in \mathbb{Z} \mid a \le i \le b\}$. -/
def intIcc (a b : ℤ) : Set ℤ := Set.Icc a b

theorem intIcc_def (a b : ℤ) : intIcc a b = Set.Icc a b := by rfl

@[simp, grind =] theorem mem_intIcc {a b i : ℤ} : i ∈ intIcc a b ↔ a ≤ i ∧ i ≤ b := Set.mem_Icc

section Poset

variable {Ω : Type*} [Preorder Ω]

/-- A subset $I \subseteq \Omega$ is an ideal of $(\Omega, \le)$ if it is downward closed. -/
def IsPosetIdeal (I : Set Ω) : Prop := IsLowerSet I

theorem isPosetIdeal_def (I : Set Ω) : IsPosetIdeal I = IsLowerSet I := by rfl

theorem isPosetIdeal_iff_isLowerSet {I : Set Ω} : IsPosetIdeal I ↔ IsLowerSet I := Iff.rfl

@[grind =] theorem isPosetIdeal_iff {I : Set Ω} :
    IsPosetIdeal I ↔ ∀ ⦃v u : Ω⦄, u ≤ v → v ∈ I → u ∈ I := Iff.rfl

/-- The empty set is a poset ideal. -/
@[simp] theorem isPosetIdeal_empty : IsPosetIdeal (∅ : Set Ω) := isLowerSet_empty

/-- The whole carrier set is a poset ideal. -/
@[simp] theorem isPosetIdeal_univ : IsPosetIdeal (Set.univ : Set Ω) := isLowerSet_univ

variable (Ω) in
/-- The family $\mathcal{I}(\mathbf{P})$ of all poset ideals of $\Omega$. -/
def posetIdeals : Set (Set Ω) := {I : Set Ω | IsPosetIdeal I}

theorem posetIdeals_def : posetIdeals Ω = {I : Set Ω | IsPosetIdeal I} := by rfl

@[simp, grind =] theorem mem_posetIdeals {I : Set Ω} :
    I ∈ posetIdeals Ω ↔ IsPosetIdeal I := Iff.rfl

/-- The poset ideal $\langle B \rangle_{\mathbf{P}}$ generated by $B \subseteq \Omega$, backed
canonically by `lowerClosure`. -/
def posetIdealClosure (B : Set Ω) : Set Ω := (lowerClosure B : Set Ω)

theorem posetIdealClosure_def (B : Set Ω) :
    posetIdealClosure B = (lowerClosure B : Set Ω) := by rfl

@[simp, grind =] theorem mem_posetIdealClosure {B : Set Ω} {u : Ω} :
    u ∈ posetIdealClosure B ↔ ∃ v ∈ B, u ≤ v := mem_lowerClosure

/-- The ideal closure $\langle B \rangle_{\mathbf{P}}$ of any subset $B$ is a poset ideal. -/
theorem isPosetIdeal_posetIdealClosure (B : Set Ω) : IsPosetIdeal (posetIdealClosure B) :=
  (lowerClosure B).lower

/-- Every subset $B \subseteq \Omega$ is contained in $\langle B \rangle_{\mathbf{P}}$. -/
theorem subset_posetIdealClosure (B : Set Ω) : B ⊆ posetIdealClosure B := subset_lowerClosure

/-- Poset ideal generation is monotone with respect to set inclusion. -/
theorem posetIdealClosure_mono {A B : Set Ω} (h : A ⊆ B) :
    posetIdealClosure A ⊆ posetIdealClosure B :=
  lowerClosure_mono h

/-- A poset ideal equals its own ideal closure. -/
theorem posetIdealClosure_eq_self_of_isPosetIdeal {I : Set Ω} (hI : IsPosetIdeal I) :
    posetIdealClosure I = I :=
  hI.lowerClosure

/-- The generated ideal $\langle B \rangle_{\mathbf{P}}$ is the least poset ideal containing
$B$. -/
theorem posetIdealClosure_le_iff {B I : Set Ω} (hI : IsPosetIdeal I) :
    posetIdealClosure B ⊆ I ↔ B ⊆ I :=
  ⟨fun h ↦ (subset_posetIdealClosure B).trans h, fun h ↦
    (posetIdealClosure_mono h).trans_eq (posetIdealClosure_eq_self_of_isPosetIdeal hI)⟩

/-- Complementation identifies ideals of $\Omega^{\mathrm{od}}$ with complements of ideals of
$\Omega$. -/
theorem isPosetIdeal_orderDual_iff_compl {I : Set Ωᵒᵈ} :
    IsPosetIdeal (OrderDual.toDual ⁻¹' (Set.univ \ I)) ↔ IsPosetIdeal I := by
  simp only [isPosetIdeal_iff, Set.mem_preimage, Set.mem_sdiff, Set.mem_univ, true_and]
  refine ⟨fun h v u huv hv ↦ ?_, fun h v u huv hv hu ↦ hv (h huv hu)⟩
  by_contra hu; exact h huv hu hv

/-- A subset $I \subseteq \Omega$ is an ideal iff its complement in $\Omega^{\mathrm{od}}$ is an
ideal. -/
theorem isPosetIdeal_ofDual_compl_iff {I : Set Ω} :
    IsPosetIdeal (OrderDual.ofDual ⁻¹' (Set.univ \ I)) ↔ IsPosetIdeal I := by
  simp only [isPosetIdeal_iff, Set.mem_preimage, Set.mem_sdiff, Set.mem_univ, true_and]
  refine ⟨fun h v u huv hv ↦ ?_, fun h v u huv hv hu ↦ hv (h huv hu)⟩
  by_contra hu; exact h huv hu hv

end Poset

section FinitePoset

variable {Ω : Type*} [PartialOrder Ω]

/-- Every proper poset ideal of a finite poset can be extended to a poset ideal with one
additional element by adjoining a minimal element of its complement. -/
theorem exists_isPosetIdeal_superset_ncard_succ [Finite Ω] {I : Set Ω} (hI : IsPosetIdeal I)
    (hne : I ≠ Set.univ) :
    ∃ J : Set Ω, IsPosetIdeal J ∧ I ⊆ J ∧ J.ncard = I.ncard + 1 := by
  have hdiff_ne : (Set.univ \ I).Nonempty := by
    by_contra h_empty
    apply hne
    ext x
    simp only [Set.mem_univ, iff_true]
    by_contra hx
    exact h_empty ⟨x, trivial, hx⟩
  obtain ⟨a, ha⟩ := (Set.toFinite (Set.univ \ I)).exists_minimal hdiff_ne
  have ha_notMem : a ∉ I := ha.prop.2
  refine ⟨insert a I, ?_, Set.subset_insert a I, Set.ncard_insert_of_notMem ha_notMem⟩
  rw [isPosetIdeal_iff]
  intro v u huv hv
  rw [Set.mem_insert_iff] at hv ⊢
  rcases hv with hva | hvI
  · subst hva
    by_cases hua : u = v
    · exact Or.inl hua
    · right
      by_contra huI
      exact hua (ha.eq_of_le ⟨trivial, huI⟩ huv)
  · exact Or.inr (hI huv hvI)

/-- Every poset ideal of cardinality strictly smaller than `Fintype.card Ω` admits a one-element
poset ideal extension. -/
theorem exists_isPosetIdeal_superset_ncard_succ_of_lt [Fintype Ω] {I : Set Ω}
    (hI : IsPosetIdeal I) (hlt : I.ncard < Fintype.card Ω) :
    ∃ J : Set Ω, IsPosetIdeal J ∧ I ⊆ J ∧ J.ncard = I.ncard + 1 := by
  apply exists_isPosetIdeal_superset_ncard_succ hI
  rintro rfl
  simp at hlt

/-- Every nonempty poset ideal of a finite poset contains a poset ideal with one fewer element,
obtained by removing a maximal element. -/
theorem exists_isPosetIdeal_subset_ncard_pred [Finite Ω] {I : Set Ω} (hI : IsPosetIdeal I)
    (hne : I.Nonempty) :
    ∃ J : Set Ω, IsPosetIdeal J ∧ J ⊆ I ∧ J.ncard + 1 = I.ncard := by
  obtain ⟨a, ha⟩ := (Set.toFinite I).exists_maximal hne
  have ha_mem : a ∈ I := ha.prop
  refine ⟨I \ {a}, ?_, Set.sdiff_subset, Set.ncard_sdiff_singleton_add_one ha_mem⟩
  rw [isPosetIdeal_iff]
  intro v u huv hv
  rcases hv with ⟨hvI, hva⟩
  refine ⟨hI huv hvI, fun hua ↦ hva ?_⟩
  rw [Set.mem_singleton_iff] at hua ⊢
  subst hua
  exact ha.eq_of_ge hvI huv

/-- Every poset ideal of positive cardinality in a finite poset contains a poset ideal with one
fewer element. -/
theorem exists_isPosetIdeal_subset_ncard_pred_of_pos [Finite Ω] {I : Set Ω}
    (hI : IsPosetIdeal I) (hpos : 0 < I.ncard) :
    ∃ J : Set Ω, IsPosetIdeal J ∧ J ⊆ I ∧ J.ncard + 1 = I.ncard :=
  exists_isPosetIdeal_subset_ncard_pred hI (Set.nonempty_of_ncard_ne_zero (by omega))

end FinitePoset

section Support

variable {Ω M : Type*} [Zero M]

/-- The Hamming support
$\chi(D) = \{i \in \Omega \mid \exists \alpha \in D, \alpha_i \neq 0\}$. -/
def hammingSupport (D : Set (Ω → M)) : Set Ω := {i : Ω | ∃ α ∈ D, α i ≠ 0}

theorem hammingSupport_def (D : Set (Ω → M)) :
    hammingSupport D = {i : Ω | ∃ α ∈ D, α i ≠ 0} := by rfl

@[simp, grind =] theorem mem_hammingSupport {D : Set (Ω → M)} {i : Ω} :
    i ∈ hammingSupport D ↔ ∃ α ∈ D, α i ≠ 0 := Iff.rfl

@[simp] theorem hammingSupport_empty : hammingSupport (∅ : Set (Ω → M)) = ∅ := by ext; simp

/-- Hamming support is monotone with respect to subset inclusion. -/
theorem hammingSupport_mono {D₁ D₂ : Set (Ω → M)} (h : D₁ ⊆ D₂) :
    hammingSupport D₁ ⊆ hammingSupport D₂ :=
  fun _ ⟨α, hα, hne⟩ ↦ ⟨α, h hα, hne⟩

/-- For any linear code `D`, the set-level Hamming support agrees with
`TauCeti.subcodeSupport`. -/
theorem hammingSupport_coe_eq_subcodeSupport {R : Type*} [Semiring R]
    (D : TauCeti.LinearCode R Ω) :
    hammingSupport (D : Set (Ω → R)) = TauCeti.subcodeSupport D := by
  ext i
  simp [TauCeti.mem_subcodeSupport]

variable [Preorder Ω]

/-- The $\mathbf{P}$-support $\langle \chi(D) \rangle_{\mathbf{P}}$ of
$D \subseteq M^{\Omega}$. -/
def posetSupport (D : Set (Ω → M)) : Set Ω := posetIdealClosure (hammingSupport D)

theorem posetSupport_def (D : Set (Ω → M)) :
    posetSupport D = posetIdealClosure (hammingSupport D) := by rfl

@[simp, grind =] theorem mem_posetSupport {D : Set (Ω → M)} {u : Ω} :
    u ∈ posetSupport D ↔ ∃ v, (∃ α ∈ D, α v ≠ 0) ∧ u ≤ v := by
  simp [posetSupport_def]

/-- The $\mathbf{P}$-support of any subset $D \subseteq M^{\Omega}$ is a poset ideal. -/
theorem isPosetIdeal_posetSupport (D : Set (Ω → M)) : IsPosetIdeal (posetSupport D) :=
  isPosetIdeal_posetIdealClosure (hammingSupport D)

/-- Poset support is monotone with respect to subset inclusion. -/
theorem posetSupport_mono {D₁ D₂ : Set (Ω → M)} (h : D₁ ⊆ D₂) :
    posetSupport D₁ ⊆ posetSupport D₂ :=
  posetIdealClosure_mono (hammingSupport_mono h)

/-- For any linear code `D`, the poset support is the `lowerClosure` of
`TauCeti.subcodeSupport D`. -/
theorem posetSupport_coe_eq_lowerClosure_subcodeSupport {R : Type*} [Semiring R]
    (D : TauCeti.LinearCode R Ω) :
    posetSupport (D : Set (Ω → R)) = (lowerClosure (TauCeti.subcodeSupport D) : Set Ω) := by
  rw [posetSupport_def, hammingSupport_coe_eq_subcodeSupport, posetIdealClosure_def]

end Support

/-! ### Galois connections between subsets of the integers -/

/-- A pair of maps $(\varphi, \psi)$ forming a Galois connection between $P \subseteq \mathbb{Z}$
and $Q \subseteq \mathbb{Z}$. -/
def IsIntGaloisConnection (P Q : Set ℤ) (φ ψ : ℤ → ℤ) : Prop :=
  Set.MapsTo φ P Q ∧ Set.MapsTo ψ Q P ∧ ∀ a ∈ P, ∀ b ∈ Q, φ a ≤ b ↔ a ≤ ψ b

theorem isIntGaloisConnection_def (P Q : Set ℤ) (φ ψ : ℤ → ℤ) :
    IsIntGaloisConnection P Q φ ψ =
      (Set.MapsTo φ P Q ∧ Set.MapsTo ψ Q P ∧ ∀ a ∈ P, ∀ b ∈ Q, φ a ≤ b ↔ a ≤ ψ b) := by rfl

@[simp, grind =] theorem isIntGaloisConnection_iff {P Q : Set ℤ} {φ ψ : ℤ → ℤ} :
    IsIntGaloisConnection P Q φ ψ ↔
      Set.MapsTo φ P Q ∧ Set.MapsTo ψ Q P ∧ ∀ a ∈ P, ∀ b ∈ Q, φ a ≤ b ↔ a ≤ ψ b := Iff.rfl

namespace IsIntGaloisConnection

variable {P Q : Set ℤ} {φ ψ : ℤ → ℤ}

/-- The lower adjoint $\varphi$ maps $P$ into $Q$. -/
theorem mapsTo_left (h : IsIntGaloisConnection P Q φ ψ) : Set.MapsTo φ P Q := h.1

/-- The upper adjoint $\psi$ maps $Q$ into $P$. -/
theorem mapsTo_right (h : IsIntGaloisConnection P Q φ ψ) : Set.MapsTo ψ Q P := h.2.1

/-- Adjointness equivalence $\varphi(a) \le b \leftrightarrow a \le \psi(b)$ on $P \times Q$. -/
theorem le_iff_le (h : IsIntGaloisConnection P Q φ ψ) {a b : ℤ} (ha : a ∈ P) (hb : b ∈ Q) :
    φ a ≤ b ↔ a ≤ ψ b := h.2.2 a ha b hb

/-- Unit inequality $a \le \psi(\varphi(a))$ for $a \in P$. -/
theorem le_right_left (h : IsIntGaloisConnection P Q φ ψ) {a : ℤ} (ha : a ∈ P) : a ≤ ψ (φ a) :=
  (h.le_iff_le ha (h.mapsTo_left ha)).mp le_rfl

/-- Counit inequality $\varphi(\psi(b)) \le b$ for $b \in Q$. -/
theorem left_right_le (h : IsIntGaloisConnection P Q φ ψ) {b : ℤ} (hb : b ∈ Q) : φ (ψ b) ≤ b :=
  (h.le_iff_le (h.mapsTo_right hb) hb).mpr le_rfl

/-- The lower adjoint $\varphi$ is monotone on $P$. -/
theorem monotoneOn_left (h : IsIntGaloisConnection P Q φ ψ) : MonotoneOn φ P :=
  fun _ ha _ hc hac ↦ (h.le_iff_le ha (h.mapsTo_left hc)).mpr (hac.trans (h.le_right_left hc))

/-- The upper adjoint $\psi$ is monotone on $Q$. -/
theorem monotoneOn_right (h : IsIntGaloisConnection P Q φ ψ) : MonotoneOn ψ Q :=
  fun _ hb _ hd hbd ↦ (h.le_iff_le (h.mapsTo_right hb) hd).mp ((h.left_right_le hb).trans hbd)

/-- For every $a \in P$, $\varphi(a)$ is the least element of $\{b \in Q \mid a \le \psi(b)\}$. -/
theorem isLeast_left (h : IsIntGaloisConnection P Q φ ψ) {a : ℤ} (ha : a ∈ P) :
    IsLeast {b ∈ Q | a ≤ ψ b} (φ a) :=
  ⟨⟨h.mapsTo_left ha, h.le_right_left ha⟩, fun _ ⟨hbQ, hab⟩ ↦ (h.le_iff_le ha hbQ).mpr hab⟩

/-- For every $d \in Q$, $\psi(d)$ is the greatest element of
$\{c \in P \mid \varphi(c) \le d\}$. -/
theorem isGreatest_right (h : IsIntGaloisConnection P Q φ ψ) {d : ℤ} (hd : d ∈ Q) :
    IsGreatest {c ∈ P | φ c ≤ d} (ψ d) :=
  ⟨⟨h.mapsTo_right hd, h.left_right_le hd⟩, fun _ ⟨hcP, hcd⟩ ↦ (h.le_iff_le hcP hd).mp hcd⟩

/-- The lower adjoint $\varphi$ on $P$ is uniquely determined by $\psi$. -/
theorem eqOn_left {φ₁ φ₂ : ℤ → ℤ} (h₁ : IsIntGaloisConnection P Q φ₁ ψ)
    (h₂ : IsIntGaloisConnection P Q φ₂ ψ) : Set.EqOn φ₁ φ₂ P :=
  fun _ ha ↦ (h₁.isLeast_left ha).unique (h₂.isLeast_left ha)

/-- The upper adjoint $\psi$ on $Q$ is uniquely determined by $\varphi$. -/
theorem eqOn_right {ψ₁ ψ₂ : ℤ → ℤ} (h₁ : IsIntGaloisConnection P Q φ ψ₁)
    (h₂ : IsIntGaloisConnection P Q φ ψ₂) : Set.EqOn ψ₁ ψ₂ Q :=
  fun _ hd ↦ (h₁.isGreatest_right hd).unique (h₂.isGreatest_right hd)

end IsIntGaloisConnection

/-- Equivalence between `IsIntGaloisConnection` and `GaloisConnection` on the subtypes `↥P` and
`↥Q`. -/
theorem isIntGaloisConnection_iff_galoisConnection {P Q : Set ℤ} {φ ψ : ℤ → ℤ}
    (hφ : Set.MapsTo φ P Q) (hψ : Set.MapsTo ψ Q P) :
    IsIntGaloisConnection P Q φ ψ ↔ GaloisConnection (hφ.restrict φ P Q) (hψ.restrict ψ Q P) :=
  ⟨fun h a b ↦ h.le_iff_le a.2 b.2, fun h ↦ ⟨hφ, hψ, fun a ha b hb ↦ h ⟨a, ha⟩ ⟨b, hb⟩⟩⟩

/-- Characterization of a Galois connection between $P$ and $Q$ via monotonicity and the unit and
counit inequalities. -/
theorem isIntGaloisConnection_iff_monotoneOn {P Q : Set ℤ} {φ ψ : ℤ → ℤ}
    (hφ : Set.MapsTo φ P Q) (hψ : Set.MapsTo ψ Q P) :
    IsIntGaloisConnection P Q φ ψ ↔
      MonotoneOn φ P ∧ MonotoneOn ψ Q ∧ (∀ a ∈ P, a ≤ ψ (φ a)) ∧ (∀ b ∈ Q, φ (ψ b) ≤ b) := by
  refine ⟨fun h ↦ ⟨h.monotoneOn_left, h.monotoneOn_right,
    fun a ha ↦ h.le_right_left ha, fun b hb ↦ h.left_right_le hb⟩, ?_⟩
  rintro ⟨hmonoφ, hmonoψ, hunit, hcounit⟩
  refine ⟨hφ, hψ, fun a ha b hb ↦ ⟨fun hab ↦ (hunit a ha).trans (hmonoψ (hφ ha) hb hab),
     fun hab ↦ (hmonoφ ha (hψ hb) hab).trans (hcounit b hb)⟩⟩

section GaloisOfMaps

variable (P Q : Finset ℤ) {X : Type*} (f g : X → ℤ)

/-- The lower adjoint $\varphi(a) = \min \{g(u) \mid u \in X, a \le f(u)\}$ induced by two maps
$f, g : X \to \mathbb{Z}$. -/
noncomputable def galoisLeftOfMaps {X : Type*} (f g : X → ℤ) (a : ℤ) : ℤ :=
  sInf {g u | (u : X) (_ : a ≤ f u)}

theorem galoisLeftOfMaps_def :
    galoisLeftOfMaps f g = fun a ↦ sInf {g u | (u : X) (_ : a ≤ f u)} := by rfl

theorem galoisLeftOfMaps_apply (a : ℤ) :
    galoisLeftOfMaps f g a = sInf {g u | (u : X) (_ : a ≤ f u)} := by rfl

/-- The upper adjoint $\psi(b) = \max \{f(u) \mid u \in X, g(u) \le b\}$ induced by two maps
$f, g : X \to \mathbb{Z}$. -/
noncomputable def galoisRightOfMaps {X : Type*} (f g : X → ℤ) (b : ℤ) : ℤ :=
  sSup {f u | (u : X) (_ : g u ≤ b)}

theorem galoisRightOfMaps_def :
    galoisRightOfMaps f g = fun b ↦ sSup {f u | (u : X) (_ : g u ≤ b)} := by rfl

theorem galoisRightOfMaps_apply (b : ℤ) :
    galoisRightOfMaps f g b = sSup {f u | (u : X) (_ : g u ≤ b)} := by rfl

/-- For $a \in P$, `galoisLeftOfMaps f g a` is the least element of
$\{g(u) \mid a \le f(u)\}$. -/
theorem isLeast_galoisLeftOfMaps (hP : P.Nonempty) (hQ : Q.Nonempty)
    (hg : ∀ u, g u ∈ Q) (hmax : P.max' hP ∈ Set.range f) {a : ℤ} (ha : a ∈ (P : Set ℤ)) :
    IsLeast {g u | (u : X) (_ : a ≤ f u)} (galoisLeftOfMaps f g a) := by
  rcases hmax with ⟨u₀, hu₀⟩
  have hne : {g u | (u : X) (_ : a ≤ f u)}.Nonempty :=
    ⟨g u₀, u₀, hu₀.symm ▸ Finset.le_max' P a ha, rfl⟩
  have hbdd : BddBelow {g u | (u : X) (_ : a ≤ f u)} :=
    ⟨Q.min' hQ, by rintro _ ⟨u, -, rfl⟩; exact Finset.min'_le Q (g u) (hg u)⟩
  exact ⟨Int.csInf_mem hne hbdd, fun _ hy ↦ csInf_le hbdd hy⟩

/-- For $b \in Q$, `galoisRightOfMaps f g b` is the greatest element of
$\{f(u) \mid g(u) \le b\}$. -/
theorem isGreatest_galoisRightOfMaps (hP : P.Nonempty) (hQ : Q.Nonempty)
    (hf : ∀ u, f u ∈ P) (hmin : Q.min' hQ ∈ Set.range g) {b : ℤ} (hb : b ∈ (Q : Set ℤ)) :
    IsGreatest {f u | (u : X) (_ : g u ≤ b)} (galoisRightOfMaps f g b) := by
  rcases hmin with ⟨u₁, hu₁⟩
  have hne : {f u | (u : X) (_ : g u ≤ b)}.Nonempty :=
    ⟨f u₁, u₁, hu₁.symm ▸ Finset.min'_le Q b hb, rfl⟩
  have hbdd : BddAbove {f u | (u : X) (_ : g u ≤ b)} :=
    ⟨P.max' hP, by rintro _ ⟨u, -, rfl⟩; exact Finset.le_max' P (f u) (hf u)⟩
  exact ⟨Int.csSup_mem hne hbdd, fun _ hx ↦ le_csSup hbdd hx⟩

/-- Maps $f : X \to P$ and $g : X \to Q$ into finite nonempty integer sets with
$\max(P) \in f(X)$ and $\min(Q) \in g(X)$ induce a Galois connection between $P$ and $Q$. -/
theorem isIntGaloisConnection_galoisOfMaps (hP : P.Nonempty) (hQ : Q.Nonempty)
    (hf : ∀ u, f u ∈ P) (hg : ∀ u, g u ∈ Q)
    (hmax : P.max' hP ∈ Set.range f) (hmin : Q.min' hQ ∈ Set.range g) :
    IsIntGaloisConnection (P : Set ℤ) (Q : Set ℤ)
      (galoisLeftOfMaps f g) (galoisRightOfMaps f g) := by
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_, fun a ha b hb ↦ ⟨fun hab ↦ ?_, fun hab ↦ ?_⟩⟩
  · rcases (isLeast_galoisLeftOfMaps P Q f g hP hQ hg hmax ha).1 with ⟨u, -, hgu⟩
    exact hgu ▸ hg u
  · rcases (isGreatest_galoisRightOfMaps P Q f g hP hQ hf hmin hb).1 with ⟨u, -, hfu⟩
    exact hfu ▸ hf u
  · rcases (isLeast_galoisLeftOfMaps P Q f g hP hQ hg hmax ha).1 with ⟨u, hauf, hgu⟩
    exact hauf.trans
      ((isGreatest_galoisRightOfMaps P Q f g hP hQ hf hmin hb).2 ⟨u, hgu.symm ▸ hab, rfl⟩)
  · rcases (isGreatest_galoisRightOfMaps P Q f g hP hQ hf hmin hb).1 with ⟨u, hgub, hfu⟩
    exact ((isLeast_galoisLeftOfMaps P Q f g hP hQ hg hmax ha).2
      ⟨u, hfu.symm ▸ hab, rfl⟩).trans hgub

end GaloisOfMaps

namespace IsIntGaloisConnection

variable {k m w : ℤ} {φ ψ : ℤ → ℤ}

/-- For a Galois connection $(\varphi, \psi)$ between $[0, k]$ and $[0, m]$, $\varphi(0) = 0$. -/
theorem apply_zero_left (hk : 0 ≤ k) (hm : 0 ≤ m)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) : φ 0 = 0 := by
  have h0k : (0 : ℤ) ∈ Set.Icc 0 k := ⟨le_rfl, hk⟩
  have h0m : (0 : ℤ) ∈ Set.Icc 0 m := ⟨le_rfl, hm⟩
  rcases h.mapsTo_left h0k with ⟨hφ0_ge, _⟩
  rcases h.mapsTo_right h0m with ⟨hψ0_ge, _⟩
  have hle : φ 0 ≤ 0 := (h.le_iff_le h0k h0m).mpr hψ0_ge
  omega

/-- For a Galois connection $(\varphi, \psi)$ between $[0, k]$ and $[0, m]$, $\psi(m) = k$. -/
theorem apply_top_right (hk : 0 ≤ k) (hm : 0 ≤ m)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) : ψ m = k := by
  have hkk : k ∈ Set.Icc 0 k := ⟨hk, le_rfl⟩
  have hmm : m ∈ Set.Icc 0 m := ⟨hm, le_rfl⟩
  rcases h.mapsTo_left hkk with ⟨_, hφk_le⟩
  rcases h.mapsTo_right hmm with ⟨_, hψm_le⟩
  have hge : k ≤ ψ m := (h.le_iff_le hkk hmm).mp hφk_le
  omega

/-- Equivalence between the upper step bound $\psi(l) - \psi(l - 1) \le w$ and the lower step
bound $\varphi(r) + 1 \le \max(\varphi(r + w), 1)$. -/
theorem step_bound_iff_lower_step (hw : 0 ≤ w)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) :
    (∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w) ↔
      (∀ r ∈ Set.Icc 0 (k - w), φ r + 1 ≤ max (φ (r + w)) 1) := by
  refine ⟨fun hstep r ⟨hr0, hrkw⟩ ↦ ?_, fun hlower l ⟨hl1, hlm_le⟩ ↦ ?_⟩
  · have hrk : r ∈ Set.Icc 0 k := ⟨hr0, by omega⟩
    have hrwk : r + w ∈ Set.Icc 0 k := ⟨by omega, by omega⟩
    rcases h.mapsTo_left hrk with ⟨hφr0, _⟩
    by_cases hφr_eq : φ r = 0
    · omega
    · have hmono : φ r ≤ φ (r + w) := h.monotoneOn_left hrk hrwk (by omega)
      rcases h.mapsTo_left hrwk with ⟨_, hφrwm⟩
      have hst := hstep (φ (r + w)) ⟨by omega, hφrwm⟩
      have hrw_le : r + w ≤ ψ (φ (r + w)) := h.le_right_left hrwk
      have hφr_le :=
        (h.le_iff_le hrk ⟨by omega, by omega⟩).mpr (by omega : r ≤ ψ (φ (r + w) - 1))
      omega
  · have hlm : l ∈ Set.Icc 0 m := ⟨by omega, hlm_le⟩
    have hlm1 : l - 1 ∈ Set.Icc 0 m := ⟨by omega, by omega⟩
    rcases h.mapsTo_right hlm with ⟨_, hψlk⟩
    rcases h.mapsTo_right hlm1 with ⟨hψlm1_0, _⟩
    by_cases hr0 : ψ l - w < 0
    · omega
    · have hlow := hlower (ψ l - w) ⟨by omega, by omega⟩
      have hrw : ψ l - w + w = ψ l := by ring
      rw [hrw] at hlow
      have hφψl : φ (ψ l) ≤ l := h.left_right_le hlm
      have hr_le :=
        (h.le_iff_le ⟨by omega, by omega⟩ hlm1).mp (by omega : φ (ψ l - w) ≤ l - 1)
      omega

end IsIntGaloisConnection

/-! ### Dual profile and dual weight Galois connection -/

/-- The dual profile $\eta(l) = \psi(m - l) + w l - k$. -/
def dualProfile (m w k : ℤ) (ψ : ℤ → ℤ) (l : ℤ) : ℤ := ψ (m - l) + w * l - k

theorem dualProfile_def (m w k : ℤ) (ψ : ℤ → ℤ) :
    dualProfile m w k ψ = fun l ↦ ψ (m - l) + w * l - k := by rfl

@[simp, grind =] theorem dualProfile_apply (m w k : ℤ) (ψ : ℤ → ℤ) (l : ℤ) :
    dualProfile m w k ψ l = ψ (m - l) + w * l - k := by rfl

/-- The dual lower adjoint $\tau(c) = \min \{l \in [0, m] \mid c \le \eta(l)\}$. -/
noncomputable def dualWeight (m w k : ℤ) (ψ : ℤ → ℤ) (c : ℤ) : ℤ :=
  sInf {l ∈ Set.Icc 0 m | c ≤ dualProfile m w k ψ l}

theorem dualWeight_def (m w k : ℤ) (ψ : ℤ → ℤ) :
    dualWeight m w k ψ = fun c ↦ sInf {l ∈ Set.Icc 0 m | c ≤ dualProfile m w k ψ l} := by rfl

theorem dualWeight_apply (m w k : ℤ) (ψ : ℤ → ℤ) (c : ℤ) :
    dualWeight m w k ψ c = sInf {l ∈ Set.Icc 0 m | c ≤ dualProfile m w k ψ l} := by rfl

section DualGalois

variable {k m w : ℤ} {φ ψ τ : ℤ → ℤ}

private lemma sub_le_mul_sub_of_step_bound {m w : ℤ} {ψ : ℤ → ℤ}
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w) {a b : ℤ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ m) : ψ b - ψ a ≤ w * (b - a) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, b - a = n := Int.eq_ofNat_of_zero_le (by omega)
  have hb_eq : b = a + n := by omega
  subst hb_eq; clear hn hab
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 := hstep (a + ↑(n + 1)) ⟨by omega, by omega⟩
    have h3 : a + ↑(n + 1) - 1 = a + ↑n := by push_cast; ring
    rw [h3] at h2
    have ih' := ih (by omega)
    have h4 : w * (a + ↑(n + 1) - a) = w * (a + ↑n - a) + w := by push_cast; ring
    linarith

/-- Under $\psi(0) = 0$ and the step bound $w$ on $[1, m]$, one has $k \le w m$. -/
theorem le_mul_of_step_bound (hk : 0 ≤ k) (hm : 0 ≤ m)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) (hψ0 : ψ 0 = 0)
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w) : k ≤ w * m := by
  have h1 := sub_le_mul_sub_of_step_bound hstep le_rfl hm le_rfl
  rwa [h.apply_top_right hk hm, hψ0, sub_zero, sub_zero] at h1

/-- The dual profile $\eta$ satisfies $\eta(0) = 0$. -/
theorem dualProfile_zero (hk : 0 ≤ k) (hm : 0 ≤ m)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) :
    dualProfile m w k ψ 0 = 0 := by
  simp [h.apply_top_right hk hm]

/-- The dual profile $\eta$ satisfies $\eta(m) = w m - k$ whenever $\psi(0) = 0$. -/
theorem dualProfile_top (hψ0 : ψ 0 = 0) : dualProfile m w k ψ m = w * m - k := by
  simp [hψ0]

/-- The dual profile $\eta$ satisfies $0 \le \eta(l) - \eta(l - 1) \le w$ for all
$l \in [1, m]$. -/
theorem dualProfile_step_bounds (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ)
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w) :
    ∀ l ∈ Set.Icc 1 m,
      0 ≤ dualProfile m w k ψ l - dualProfile m w k ψ (l - 1) ∧
        dualProfile m w k ψ l - dualProfile m w k ψ (l - 1) ≤ w := by
  intro l ⟨hl1, hlm⟩
  have hmono : ψ (m - l) ≤ ψ (m - l + 1) :=
    h.monotoneOn_right ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)
  have hst : ψ (m - l + 1) - ψ (m - l) ≤ w := by
    have h' := hstep (m - l + 1) ⟨by omega, by omega⟩
    have heq : m - l + 1 - 1 = m - l := by ring
    rwa [heq] at h'
  have hdiff : dualProfile m w k ψ l - dualProfile m w k ψ (l - 1) =
      w - (ψ (m - l + 1) - ψ (m - l)) := by
    simp only [dualProfile_apply]
    have heq : m - (l - 1) = m - l + 1 := by ring
    rw [heq]; ring
  rw [hdiff]; omega

/-- The dual profile $\eta$ is monotone on $[0, m]$. -/
theorem dualProfile_monotoneOn (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ)
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w) :
    MonotoneOn (dualProfile m w k ψ) (Set.Icc 0 m) := by
  intro a ⟨ha0, ham⟩ b ⟨hb0, hbm⟩ hab
  obtain ⟨n, hn⟩ : ∃ n : ℕ, b - a = n := Int.eq_ofNat_of_zero_le (by omega)
  have hb_eq : b = a + n := by omega
  subst hb_eq; clear hn hab
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih (by omega) (by omega)
    have hst := (dualProfile_step_bounds h hstep (a + ↑(n + 1)) ⟨by omega, hbm⟩).1
    have heq : a + ↑(n + 1) - 1 = a + ↑n := by push_cast; ring
    rw [heq] at hst; omega

/-- The dual profile $\eta$ maps $[0, m]$ into $[0, w m - k]$. -/
theorem dualProfile_mapsTo (hk : 0 ≤ k) (hm : 0 ≤ m)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) (hψ0 : ψ 0 = 0)
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w) :
    Set.MapsTo (dualProfile m w k ψ) (Set.Icc 0 m) (Set.Icc 0 (w * m - k)) := by
  intro l hl
  have hmono := dualProfile_monotoneOn h hstep
  refine ⟨?_, ?_⟩
  · have hle := hmono ⟨le_rfl, hm⟩ hl hl.1
    rwa [dualProfile_zero hk hm h] at hle
  · have hle := hmono hl ⟨hm, le_rfl⟩ hl.2
    rwa [dualProfile_top hψ0] at hle

/-- The dual weight $\tau$ and dual profile $\eta$ form a Galois connection between
$[0, w m - k]$ and $[0, m]$. -/
theorem isIntGaloisConnection_dualWeight (hk : 0 ≤ k) (hm : 0 ≤ m)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) (hψ0 : ψ 0 = 0)
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w) :
    IsIntGaloisConnection (Set.Icc 0 (w * m - k)) (Set.Icc 0 m)
      (dualWeight m w k ψ) (dualProfile m w k ψ) := by
  have hmaps := dualProfile_mapsTo hk hm h hψ0 hstep
  have hmono := dualProfile_monotoneOn h hstep
  have hleast : ∀ c ∈ Set.Icc 0 (w * m - k),
      IsLeast {l ∈ Set.Icc 0 m | c ≤ dualProfile m w k ψ l} (dualWeight m w k ψ c) := by
    intro c hc
    have hne : {l ∈ Set.Icc 0 m | c ≤ dualProfile m w k ψ l}.Nonempty :=
      ⟨m, ⟨hm, le_rfl⟩, (dualProfile_top (m := m) (w := w) (k := k) hψ0).symm ▸ hc.2⟩
    have hbdd : BddBelow {l ∈ Set.Icc 0 m | c ≤ dualProfile m w k ψ l} := ⟨0, fun _ hl ↦ hl.1.1⟩
    exact ⟨Int.csInf_mem hne hbdd, fun _ hl ↦ csInf_le hbdd hl⟩
  refine ⟨fun c hc ↦ (hleast c hc).1.1, hmaps, fun c hc l hl ↦
    ⟨fun hcl ↦ (hleast c hc).1.2.trans (hmono (hleast c hc).1.1 hl hcl),
     fun hcl ↦ (hleast c hc).2 ⟨hl, hcl⟩⟩⟩

/-- Uniqueness of the dual lower adjoint $\tau$ on $[0, w m - k]$. -/
theorem eqOn_dualWeight_of_isIntGaloisConnection (hk : 0 ≤ k) (hm : 0 ≤ m)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) (hψ0 : ψ 0 = 0)
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w)
    (hτ : IsIntGaloisConnection (Set.Icc 0 (w * m - k)) (Set.Icc 0 m) τ (dualProfile m w k ψ)) :
    Set.EqOn τ (dualWeight m w k ψ) (Set.Icc 0 (w * m - k)) :=
  hτ.eqOn_left (isIntGaloisConnection_dualWeight hk hm h hψ0 hstep)

/-- If $k \ge 1$ and $\psi(0) = 0$, then $\varphi(1) \ge 1$. -/
theorem one_le_apply_one_left (hk1 : 1 ≤ k) (hm : 0 ≤ m)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) (hψ0 : ψ 0 = 0) : 1 ≤ φ 1 := by
  have h1k : (1 : ℤ) ∈ Set.Icc 0 k := ⟨by omega, hk1⟩
  rcases h.mapsTo_left h1k with ⟨hφ1_0, _⟩
  by_contra hlt
  have h1ψ0 : 1 ≤ ψ 0 := (h.le_iff_le h1k ⟨le_rfl, hm⟩).mp (by omega)
  omega

/-- If $k \ge 1$, the zero fiber of $\psi$ in $[0, m]$ equals $[0, \varphi(1) - 1]$. -/
theorem zero_fiber_right_eq_Icc (hk1 : 1 ≤ k)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) :
    {b ∈ Set.Icc 0 m | ψ b = 0} = Set.Icc 0 (φ 1 - 1) := by
  have h1k : (1 : ℤ) ∈ Set.Icc 0 k := ⟨by omega, hk1⟩
  rcases h.mapsTo_left h1k with ⟨_, hφ1_m⟩
  ext b
  simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  refine ⟨fun ⟨⟨hb0, hbm⟩, hψb⟩ ↦ ⟨hb0, ?_⟩, fun ⟨hb0, hbφ1⟩ ↦ ?_⟩
  · by_contra hlt
    have h1ψb : 1 ≤ ψ b := (h.le_iff_le h1k ⟨hb0, hbm⟩).mp (by omega)
    omega
  · have hbm : b ∈ Set.Icc 0 m := ⟨hb0, by omega⟩
    rcases h.mapsTo_right hbm with ⟨hψb0, _⟩
    have hnot : ¬ (1 ≤ ψ b) := by rw [← h.le_iff_le h1k hbm]; omega
    exact ⟨hbm, by omega⟩

/-- If $k \le w m - 1$, then $\tau(1) \ge 1$. -/
theorem one_le_dual_apply_one (hk : 0 ≤ k) (hm : 0 ≤ m) (hkm : k ≤ w * m - 1)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ)
    (hτ : IsIntGaloisConnection (Set.Icc 0 (w * m - k)) (Set.Icc 0 m) τ (dualProfile m w k ψ)) :
    1 ≤ τ 1 :=
  one_le_apply_one_left (by omega) hm hτ (dualProfile_zero hk hm h)

/-- If $k \le w m - 1$, the zero fiber of $\eta$ in $[0, m]$ equals $[0, \tau(1) - 1]$. -/
theorem zero_fiber_dualProfile_eq_Icc (hkm : k ≤ w * m - 1)
    (hτ : IsIntGaloisConnection (Set.Icc 0 (w * m - k)) (Set.Icc 0 m) τ (dualProfile m w k ψ)) :
    {l ∈ Set.Icc 0 m | dualProfile m w k ψ l = 0} = Set.Icc 0 (τ 1 - 1) :=
  zero_fiber_right_eq_Icc (by omega) hτ

/-- The dual profile transformation is an involution exchanging $k$ and $w m - k$. -/
theorem dualProfile_dualProfile (m w k : ℤ) (ψ : ℤ → ℤ) (l : ℤ) :
    dualProfile m w (w * m - k) (dualProfile m w k ψ) l = ψ l := by
  simp only [dualProfile_apply]
  have heq : m - (m - l) = l := by ring
  rw [heq]; ring

end DualGalois

/-! ### Arithmetic bridges for floor and ceiling division -/

/-- For any integer $z$ and positive divisor $w > 0$, $\lfloor z / w \rfloor = z / w$. -/
theorem floor_div_eq_div (z : ℤ) {w : ℤ} (hw : 0 < w) : ⌊(z : ℚ) / (w : ℚ)⌋ = z / w := by
  rw [Int.floor_eq_iff]
  have hwq : (0 : ℚ) < (w : ℚ) := Int.cast_pos.mpr hw
  have hmod0 : 0 ≤ z % w := Int.emod_nonneg z (by omega)
  have hmodw : z % w < w := Int.emod_lt_of_pos z hw
  have hdiv : w * (z / w) + z % w = z := Int.mul_ediv_add_emod z w
  refine ⟨(le_div_iff₀ hwq).mpr (by exact_mod_cast (by linarith : (z / w) * w ≤ z)),
    (div_lt_iff₀ hwq).mpr (by exact_mod_cast (by linarith : z < (z / w + 1) * w))⟩

/-- For any integer $z$ and positive divisor $w > 0$,
$\lceil z / w \rceil = (z + w - 1) / w$. -/
theorem ceil_div_eq_add_sub_one_div (z : ℤ) {w : ℤ} (hw : 0 < w) :
    ⌈(z : ℚ) / (w : ℚ)⌉ = (z + w - 1) / w := by
  rw [Int.ceil_eq_iff]
  have hwq : (0 : ℚ) < (w : ℚ) := Int.cast_pos.mpr hw
  have hmod0 : 0 ≤ (z + w - 1) % w := Int.emod_nonneg (z + w - 1) (by omega)
  have hmodw : (z + w - 1) % w < w := Int.emod_lt_of_pos (z + w - 1) hw
  have hdiv : w * ((z + w - 1) / w) + (z + w - 1) % w = z + w - 1 :=
    Int.mul_ediv_add_emod (z + w - 1) w
  refine ⟨(lt_div_iff₀ hwq).mpr (by exact_mod_cast (by linarith : ((z + w - 1) / w - 1) * w < z)),
    (div_le_iff₀ hwq).mpr (by exact_mod_cast (by linarith : z ≤ ((z + w - 1) / w) * w))⟩

/-- Lower bound criterion $b \le z / w \leftrightarrow w b \le z$ for $w > 0$. -/
theorem le_div_iff_mul_le {z b w : ℤ} (hw : 0 < w) : b ≤ z / w ↔ w * b ≤ z := by
  have hmod0 : 0 ≤ z % w := Int.emod_nonneg z (by omega)
  have hmodw : z % w < w := Int.emod_lt_of_pos z hw
  have hdiv : w * (z / w) + z % w = z := Int.mul_ediv_add_emod z w
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 : w * b ≤ w * (z / w) := Int.mul_le_mul_of_nonneg_left h (by omega)
    linarith
  · by_contra hlt
    have h2 : w * (z / w + 1) ≤ w * b := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    linarith

private lemma div_le_iff_le_mul_add_sub_one {z b w : ℤ} (hw : 0 < w) :
    z / w ≤ b ↔ z ≤ w * b + w - 1 := by
  have h := le_div_iff_mul_le (z := z) (b := b + 1) hw
  have : w * (b + 1) = w * b + w := by ring
  omega

private lemma add_sub_one_div_le_iff {z b w : ℤ} (hw : 0 < w) :
    (z + w - 1) / w ≤ b ↔ z ≤ w * b := by
  rw [div_le_iff_le_mul_add_sub_one hw]; omega

private lemma le_add_sub_one_div_iff {z b w : ℤ} (hw : 0 < w) :
    b ≤ (z + w - 1) / w ↔ w * (b - 1) + 1 ≤ z := by
  rw [le_div_iff_mul_le hw]
  have : w * (b - 1) = w * b - w := by ring
  omega

/-- Ceiling upper bound criterion $\lceil z / w \rceil \le b \leftrightarrow z \le w b$ for
$w > 0$. -/
theorem ceil_div_le_iff {z b w : ℤ} (hw : 0 < w) : ⌈(z : ℚ) / (w : ℚ)⌉ ≤ b ↔ z ≤ w * b := by
  rw [ceil_div_eq_add_sub_one_div z hw, add_sub_one_div_le_iff hw]

/-- Ceiling lower bound criterion
$b \le \lceil z / w \rceil \leftrightarrow w(b - 1) + 1 \le z$ for $w > 0$. -/
theorem le_ceil_div_iff {z b w : ℤ} (hw : 0 < w) :
    b ≤ ⌈(z : ℚ) / (w : ℚ)⌉ ↔ w * (b - 1) + 1 ≤ z := by
  rw [ceil_div_eq_add_sub_one_div z hw, le_add_sub_one_div_iff hw]

/-- Identity $M - (w M - a) / w = (a + w - 1) / w$ for $w > 0$. -/
theorem sub_div_eq_add_sub_one_div (M a w : ℤ) (hw : 0 < w) :
    M - (w * M - a) / w = (a + w - 1) / w := by
  apply le_antisymm
  · have h1 : M - (a + w - 1) / w ≤ (w * M - a) / w := by
      rw [le_div_iff_mul_le hw]
      have h2 := Int.mul_ediv_add_emod (a + w - 1) w
      have h3 : (a + w - 1) % w < w := Int.emod_lt_of_pos (a + w - 1) hw
      have h4 : w * (M - (a + w - 1) / w) = w * M - w * ((a + w - 1) / w) := by ring
      linarith
    omega
  · rw [add_sub_one_div_le_iff hw]
    have h2 := Int.mul_ediv_add_emod (w * M - a) w
    have h3 := Int.emod_nonneg (w * M - a) (by omega : w ≠ 0)
    have h4 : w * (M - (w * M - a) / w) = w * M - w * ((w * M - a) / w) := by ring
    linarith

/-! ### Fibers and security drop characterization -/

section SecurityDrop

variable {k m : ℤ} {φ ψ : ℤ → ℤ}

/-- Fiber formula $\{b \in [0, m] \mid \psi(b) = r\} = [\varphi(r), \varphi(r + 1) - 1]$ for
$r \in [0, k - 1]$. -/
theorem fiber_right_eq_Icc (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) :
    ∀ r ∈ Set.Icc 0 (k - 1), {b ∈ Set.Icc 0 m | ψ b = r} = Set.Icc (φ r) (φ (r + 1) - 1) := by
  intro r ⟨hr0, hrk1⟩
  have hrk : r ∈ Set.Icc 0 k := ⟨hr0, by omega⟩
  have hr1k : r + 1 ∈ Set.Icc 0 k := ⟨by omega, by omega⟩
  rcases h.mapsTo_left hrk with ⟨hφr0, _⟩
  rcases h.mapsTo_left hr1k with ⟨_, hφr1_m⟩
  ext b
  simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  refine ⟨fun ⟨⟨hb0, hbm⟩, hψb⟩ ↦ ⟨(h.le_iff_le hrk ⟨hb0, hbm⟩).mpr (by omega), ?_⟩,
    fun ⟨hb1, hb2⟩ ↦ ?_⟩
  · have hnot : ¬ (φ (r + 1) ≤ b) := by rw [h.le_iff_le hr1k ⟨hb0, hbm⟩]; omega
    omega
  · have hbm : b ∈ Set.Icc 0 m := ⟨by omega, by omega⟩
    have h1 : r ≤ ψ b := (h.le_iff_le hrk hbm).mp hb1
    have h2 : ¬ (r + 1 ≤ ψ b) := by rw [← h.le_iff_le hr1k hbm]; omega
    exact ⟨hbm, by omega⟩

/-- For $r \in [0, k - 1]$, $r \in \psi([0, m])$ if and only if
$\varphi(r) + 1 \le \varphi(r + 1)$. -/
theorem mem_image_right_iff (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) :
    ∀ r ∈ Set.Icc 0 (k - 1), r ∈ ψ '' Set.Icc 0 m ↔ φ r + 1 ≤ φ (r + 1) := by
  intro r hr
  have hiff : r ∈ ψ '' Set.Icc 0 m ↔ {b ∈ Set.Icc 0 m | ψ b = r}.Nonempty := by
    simp [Set.Nonempty]
  rw [hiff, fiber_right_eq_Icc h r hr, Set.nonempty_Icc]; omega

/-- Fiber formula $\{a \in [0, k] \mid \varphi(a) = l\} = [\psi(l - 1) + 1, \psi(l)]$ for
$l \in [1, m]$. -/
theorem fiber_left_eq_Icc (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) :
    ∀ l ∈ Set.Icc 1 m, {a ∈ Set.Icc 0 k | φ a = l} = Set.Icc (ψ (l - 1) + 1) (ψ l) := by
  intro l ⟨hl1, hlm⟩
  have hlm0 : l ∈ Set.Icc 0 m := ⟨by omega, hlm⟩
  have hlm1 : l - 1 ∈ Set.Icc 0 m := ⟨by omega, by omega⟩
  rcases h.mapsTo_right hlm0 with ⟨_, hψlk⟩
  rcases h.mapsTo_right hlm1 with ⟨hψlm1_0, _⟩
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  refine ⟨fun ⟨⟨ha0, hak⟩, hφa⟩ ↦ ⟨?_, (h.le_iff_le ⟨ha0, hak⟩ hlm0).mp (by omega)⟩,
    fun ⟨ha1, ha2⟩ ↦ ?_⟩
  · have hnot : ¬ (a ≤ ψ (l - 1)) := by rw [← h.le_iff_le ⟨ha0, hak⟩ hlm1]; omega
    omega
  · have hak : a ∈ Set.Icc 0 k := ⟨by omega, by omega⟩
    have h1 : φ a ≤ l := (h.le_iff_le hak hlm0).mpr ha2
    have h2 : ¬ (φ a ≤ l - 1) := by rw [h.le_iff_le hak hlm1]; omega
    exact ⟨hak, by omega⟩

/-- For $l \in [1, m]$, $l \in \varphi([0, k])$ if and only if
$\psi(l - 1) + 1 \le \psi(l)$. -/
theorem mem_image_left_iff (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) :
    ∀ l ∈ Set.Icc 1 m, l ∈ φ '' Set.Icc 0 k ↔ ψ (l - 1) + 1 ≤ ψ l := by
  intro l hl
  have hiff : l ∈ φ '' Set.Icc 0 k ↔ {a ∈ Set.Icc 0 k | φ a = l}.Nonempty := by
    simp [Set.Nonempty]
  rw [hiff, fiber_left_eq_Icc h l hl, Set.nonempty_Icc]

end SecurityDrop

/-! ### Scaling of Galois connections -/

section ScalingGalois

variable {k θ : ℤ} {Q : Set ℤ} {φ ψ : ℤ → ℤ}

/-- Scaling a Galois connection $(\varphi, \psi)$ by a positive factor $\theta > 0$ produces a
Galois connection $(a \mapsto \varphi(\lceil a / \theta \rceil), b \mapsto \theta \psi(b))$
between $[0, \theta k]$ and $Q$. -/
theorem isIntGaloisConnection_ceil_div_mul (hθ : 0 < θ)
    (h : IsIntGaloisConnection (Set.Icc 0 k) Q φ ψ) :
    IsIntGaloisConnection (Set.Icc 0 (θ * k)) Q
      (fun a ↦ φ ⌈(a : ℚ) / (θ : ℚ)⌉) (fun b ↦ θ * ψ b) := by
  have hceil_mem : ∀ a ∈ Set.Icc 0 (θ * k), ⌈(a : ℚ) / (θ : ℚ)⌉ ∈ Set.Icc 0 k :=
    fun a ⟨ha0, haθk⟩ ↦ ⟨(le_ceil_div_iff hθ).mpr (by linarith), (ceil_div_le_iff hθ).mpr haθk⟩
  refine ⟨fun a ha ↦ h.mapsTo_left (hceil_mem a ha), fun b hb ↦ ?_, fun a ha b hb ↦ ?_⟩
  · rcases h.mapsTo_right hb with ⟨hψb0, hψbk⟩
    exact ⟨Int.mul_nonneg (by omega) hψb0, Int.mul_le_mul_of_nonneg_left hψbk (by omega)⟩
  · rw [h.le_iff_le (hceil_mem a ha) hb, ceil_div_le_iff hθ]

/-- Integer-division form of `isIntGaloisConnection_ceil_div_mul`. -/
theorem isIntGaloisConnection_div_mul (hθ : 0 < θ)
    (h : IsIntGaloisConnection (Set.Icc 0 k) Q φ ψ) :
    IsIntGaloisConnection (Set.Icc 0 (θ * k)) Q
      (fun a ↦ φ ((a + θ - 1) / θ)) (fun b ↦ θ * ψ b) := by
  simpa only [ceil_div_eq_add_sub_one_div _ hθ] using isIntGaloisConnection_ceil_div_mul hθ h

/-- Uniqueness of the scaled lower adjoint $a \mapsto \varphi(\lceil a / \theta \rceil)$ on
$[0, \theta k]$. -/
theorem eqOn_ceil_div_of_isIntGaloisConnection_mul (hθ : 0 < θ)
    (h : IsIntGaloisConnection (Set.Icc 0 k) Q φ ψ) {h_left : ℤ → ℤ}
    (hh : IsIntGaloisConnection (Set.Icc 0 (θ * k)) Q h_left (fun b ↦ θ * ψ b)) :
    ∀ a ∈ Set.Icc 0 (θ * k), h_left a = φ ⌈(a : ℚ) / (θ : ℚ)⌉ :=
  hh.eqOn_left (isIntGaloisConnection_ceil_div_mul hθ h)

end ScalingGalois

/-! ### Singleton bound and equality rigidity -/

section SingletonBound

variable {k m w : ℤ} {φ ψ : ℤ → ℤ}

/-- Two-sided bounds $k - w(m - l) \le \psi(l) \le w(l - \varphi(1) + 1)$ for all
$l \in [\varphi(1) - 1, m]$ when $k \ge 1$. -/
theorem singleton_profile_bounds (hk1 : 1 ≤ k) (hm : 0 ≤ m)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) (hψ0 : ψ 0 = 0)
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w) :
    ∀ l ∈ Set.Icc (φ 1 - 1) m, k - w * (m - l) ≤ ψ l ∧ ψ l ≤ w * (l - φ 1 + 1) := by
  intro l ⟨hl1, hlm⟩
  rcases h.mapsTo_left ⟨by omega, hk1⟩ with ⟨_, hφ1_m⟩
  have hφ1_ge : 1 ≤ φ 1 := one_le_apply_one_left hk1 hm h hψ0
  have hη : 0 ≤ dualProfile m w k ψ (m - l) :=
    (dualProfile_mapsTo (by omega) hm h hψ0 hstep ⟨by omega, by omega⟩).1
  simp only [dualProfile_apply] at hη
  have heq : m - (m - l) = l := by ring
  rw [heq] at hη
  have hd1_mem : φ 1 - 1 ∈ {b ∈ Set.Icc 0 m | ψ b = 0} := by
    rw [zero_fiber_right_eq_Icc hk1 h]; exact ⟨by omega, le_rfl⟩
  have hup := sub_le_mul_sub_of_step_bound hstep (a := φ 1 - 1) (b := l) (by omega) hl1 hlm
  rw [hd1_mem.2, sub_zero] at hup
  have heq2 : l - (φ 1 - 1) = l - φ 1 + 1 := by ring
  rw [heq2] at hup
  exact ⟨by linarith, hup⟩

/-- Singleton bound $k \le w(m - \varphi(1) + 1)$ when $k \ge 1$. -/
theorem singleton_bound (hk1 : 1 ≤ k) (hm : 0 ≤ m)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) (hψ0 : ψ 0 = 0)
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w) : k ≤ w * (m - φ 1 + 1) := by
  rcases h.mapsTo_left ⟨by omega, hk1⟩ with ⟨_, hφ1_m⟩
  have hbd := (singleton_profile_bounds hk1 hm h hψ0 hstep m ⟨by omega, le_rfl⟩).2
  rwa [h.apply_top_right (by omega) hm] at hbd

/-- When $k = w(m - \varphi(1) + 1)$, the upper adjoint equals $\psi(l) = w(l - \varphi(1) + 1)$
on $[\varphi(1) - 1, m]$. -/
theorem right_eq_of_singleton_eq (hk1 : 1 ≤ k) (hm : 0 ≤ m)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) (hψ0 : ψ 0 = 0)
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w) (hkeq : k = w * (m - φ 1 + 1)) :
    ∀ l ∈ Set.Icc (φ 1 - 1) m, ψ l = w * (l - φ 1 + 1) := by
  intro l hl
  have hbd := singleton_profile_bounds hk1 hm h hψ0 hstep l hl
  linarith

/-- When $k = w(m - \varphi(1) + 1)$, the lower adjoint equals
$\varphi(a) = \lceil a / w \rceil + \varphi(1) - 1$ on $[1, k]$. -/
theorem left_eq_ceil_of_singleton_eq (hk1 : 1 ≤ k) (hm : 0 ≤ m) (hw : 0 < w)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) (hψ0 : ψ 0 = 0)
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w) (hkeq : k = w * (m - φ 1 + 1)) :
    ∀ a ∈ Set.Icc 1 k, φ a = ⌈(a : ℚ) / (w : ℚ)⌉ + φ 1 - 1 := by
  intro a ⟨ha1, hak⟩
  have hak0 : a ∈ Set.Icc 0 k := ⟨by omega, hak⟩
  have hφ1_ge : 1 ≤ φ 1 := one_le_apply_one_left hk1 hm h hψ0
  have hφ1_le : φ 1 ≤ φ a := h.monotoneOn_left ⟨by omega, hk1⟩ hak0 ha1
  rcases h.mapsTo_left hak0 with ⟨_, hφa_m⟩
  have ha_mem : a ∈ {x ∈ Set.Icc 0 k | φ x = φ a} := ⟨hak0, rfl⟩
  rw [fiber_left_eq_Icc h (φ a) ⟨by omega, hφa_m⟩] at ha_mem
  rcases ha_mem with ⟨ha_low, ha_high⟩
  have hψ_eq := right_eq_of_singleton_eq hk1 hm h hψ0 hstep hkeq
  rw [hψ_eq (φ a - 1) ⟨by omega, by omega⟩] at ha_low
  rw [hψ_eq (φ a) ⟨by omega, hφa_m⟩] at ha_high
  have hceil1 : φ a - φ 1 + 1 ≤ ⌈(a : ℚ) / (w : ℚ)⌉ := (le_ceil_div_iff hw).mpr (by linarith)
  have hceil2 : ⌈(a : ℚ) / (w : ℚ)⌉ ≤ φ a - φ 1 + 1 := (ceil_div_le_iff hw).mpr (by linarith)
  omega

/-- Integer-division form of `left_eq_ceil_of_singleton_eq`. -/
theorem left_eq_div_of_singleton_eq (hk1 : 1 ≤ k) (hm : 0 ≤ m) (hw : 0 < w)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) (hψ0 : ψ 0 = 0)
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w) (hkeq : k = w * (m - φ 1 + 1)) :
    ∀ a ∈ Set.Icc 1 k, φ a = (a + w - 1) / w + φ 1 - 1 := by
  intro a ha
  rw [left_eq_ceil_of_singleton_eq hk1 hm hw h hψ0 hstep hkeq a ha,
    ceil_div_eq_add_sub_one_div a hw]

end SingletonBound

/-! ### Generalized Singleton bounds -/

section GeneralizedSingletonBound

variable {k m w : ℤ} {φ ψ τ : ℤ → ℤ}

/-- Monotonicity with step $w$: for all $r \in [0, k - w]$,
$\varphi(r) + 1 \le \varphi(r + w)$. -/
theorem add_one_le_apply_add_step (hm : 0 ≤ m) (hw : 0 < w)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) (hψ0 : ψ 0 = 0)
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w) :
    ∀ r ∈ Set.Icc 0 (k - w), φ r + 1 ≤ φ (r + w) := by
  intro r ⟨hr0, hrkw⟩
  have hlow := (h.step_bound_iff_lower_step (by omega)).mp hstep r ⟨hr0, hrkw⟩
  have hφ1 : 1 ≤ φ 1 := one_le_apply_one_left (by omega) hm h hψ0
  have hmono : φ 1 ≤ φ (r + w) :=
    h.monotoneOn_left ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)
  omega

/-- For $a \le c$ in $[0, k]$, $\varphi(a) + (c - a) / w \le \varphi(c)$. -/
theorem apply_add_sub_div_le (hm : 0 ≤ m) (hw : 0 < w)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) (hψ0 : ψ 0 = 0)
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w) :
    ∀ a ∈ Set.Icc 0 k, ∀ c ∈ Set.Icc 0 k, a ≤ c → φ a + (c - a) / w ≤ φ c := by
  intro a ⟨ha0, hak⟩ c ⟨hc0, hck⟩ hac
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (c - a) / w = n :=
    Int.eq_ofNat_of_zero_le (Int.ediv_nonneg (by omega) (by omega))
  have hmul : w * ↑n ≤ c - a := by
    rw [← hn]
    have hdiv := Int.mul_ediv_add_emod (c - a) w
    have hmod := Int.emod_nonneg (c - a) (by omega : w ≠ 0)
    linarith
  have hstep_n : ∀ m_idx : ℕ, a + w * ↑m_idx ≤ k → φ a + ↑m_idx ≤ φ (a + w * ↑m_idx) := by
    intro m_idx
    induction m_idx with
    | zero => simp
    | succ m_idx ih =>
      intro hle
      have hwm : 0 ≤ w * ↑m_idx := Int.mul_nonneg (by omega) (Nat.cast_nonneg m_idx)
      have hwm1 : w * ↑(m_idx + 1) = w * ↑m_idx + w := by push_cast; ring
      have h2 := add_one_le_apply_add_step hm hw h hψ0 hstep (a + w * ↑m_idx)
        ⟨by linarith, by linarith⟩
      have heq : a + w * ↑m_idx + w = a + w * ↑(m_idx + 1) := by linarith
      rw [heq] at h2
      have ih' := ih (by linarith)
      have hcast : (↑(m_idx + 1) : ℤ) = ↑m_idx + 1 := Nat.cast_add_one m_idx
      linarith
  have hwn0 : 0 ≤ w * ↑n := Int.mul_nonneg (by omega) (Nat.cast_nonneg n)
  have hle1 := hstep_n n (by linarith)
  have hle2 : φ (a + w * ↑n) ≤ φ c :=
    h.monotoneOn_left ⟨by linarith, by linarith⟩ ⟨hc0, hck⟩ (by linarith)
  rw [hn]
  exact hle1.trans hle2

/-- Generalized Singleton bound: for $a \in [0, k]$, $\varphi(a) \le m - (k - a) / w$. -/
theorem generalized_singleton_bound (hk : 0 ≤ k) (hm : 0 ≤ m) (hw : 0 < w)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) (hψ0 : ψ 0 = 0)
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w) :
    ∀ a ∈ Set.Icc 0 k, φ a ≤ m - (k - a) / w := by
  intro a ha
  have hkk : k ∈ Set.Icc 0 k := ⟨hk, le_rfl⟩
  have h1 := apply_add_sub_div_le hm hw h hψ0 hstep a ha k hkk ha.2
  rcases h.mapsTo_left hkk with ⟨_, hφk_m⟩
  omega

/-- Upward persistence of equality in the generalized Singleton bound along residue classes
modulo $w$. -/
theorem eq_generalized_singleton_of_modEq (hk : 0 ≤ k) (hm : 0 ≤ m) (hw : 0 < w)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) (hψ0 : ψ 0 = 0)
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w) :
    ∀ a ∈ Set.Icc 0 k, φ a = m - (k - a) / w →
      ∀ c ∈ Set.Icc a k, c ≡ a [ZMOD w] → φ c = m - (k - c) / w := by
  intro a ⟨ha0, hak⟩ hφa c ⟨hac, hck⟩ hmod
  have hc_mem : c ∈ Set.Icc 0 k := ⟨by omega, hck⟩
  have hup := generalized_singleton_bound hk hm hw h hψ0 hstep c hc_mem
  have hlow := apply_add_sub_div_le hm hw h hψ0 hstep a ⟨ha0, hak⟩ c hc_mem hac
  rcases Int.ModEq.dvd hmod.symm with ⟨q, hq⟩
  have hka : k - a = (k - c) + w * q := by linarith
  have hca : c - a = w * q := by linarith
  have hdiv1 : (c - a) / w = q := by rw [hca, Int.mul_ediv_cancel_left q (by omega)]
  have hdiv2 : (k - a) / w = (k - c) / w + q := by
    rw [hka, Int.add_mul_ediv_left (k - c) q (by omega)]
  omega

/-- Step-$w$ monotonicity for the dual lower adjoint $\tau$:
$\tau(c) + 1 \le \tau(c + w)$ on $[0, w(m - 1) - k]$. -/
theorem dual_add_one_le_apply_add_step (hk : 0 ≤ k) (hm : 0 ≤ m) (hw : 0 < w)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ)
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w)
    (hτ : IsIntGaloisConnection (Set.Icc 0 (w * m - k)) (Set.Icc 0 m) τ (dualProfile m w k ψ)) :
    ∀ c ∈ Set.Icc 0 (w * (m - 1) - k), τ c + 1 ≤ τ (c + w) :=
  fun c hc ↦ add_one_le_apply_add_step hm hw hτ (dualProfile_zero hk hm h)
    (fun l hl ↦ (dualProfile_step_bounds h hstep l hl).2) c ⟨hc.1, by linarith [hc.2]⟩

/-- Generalized Singleton bound for the dual lower adjoint $\tau$ in integer-division form. -/
theorem dual_generalized_singleton_bound_div (hk : 0 ≤ k) (hm : 0 ≤ m) (hw : 0 < w)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) (hψ0 : ψ 0 = 0)
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w)
    (hτ : IsIntGaloisConnection (Set.Icc 0 (w * m - k)) (Set.Icc 0 m) τ (dualProfile m w k ψ)) :
    ∀ a ∈ Set.Icc 0 (w * m - k), τ a ≤ (k + a + w - 1) / w := by
  intro a ha
  have hk' : 0 ≤ w * m - k := by have := le_mul_of_step_bound hk hm h hψ0 hstep; omega
  have hbd := generalized_singleton_bound hk' hm hw hτ (dualProfile_zero hk hm h)
    (fun l hl ↦ (dualProfile_step_bounds h hstep l hl).2) a ha
  have heq : w * m - k - a = w * m - (k + a) := by ring
  rw [heq, sub_div_eq_add_sub_one_div m (k + a) w hw] at hbd
  exact hbd

/-- Generalized Singleton bound for the dual lower adjoint $\tau$ in rational-ceiling form. -/
theorem dual_generalized_singleton_bound_ceil (hk : 0 ≤ k) (hm : 0 ≤ m) (hw : 0 < w)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) (hψ0 : ψ 0 = 0)
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w)
    (hτ : IsIntGaloisConnection (Set.Icc 0 (w * m - k)) (Set.Icc 0 m) τ (dualProfile m w k ψ)) :
    ∀ a ∈ Set.Icc 0 (w * m - k), τ a ≤ ⌈((k + a : ℤ) : ℚ) / (w : ℚ)⌉ := by
  intro a ha
  rw [ceil_div_eq_add_sub_one_div (k + a) hw]
  exact dual_generalized_singleton_bound_div hk hm hw h hψ0 hstep hτ a ha

/-- If $k \le w m - 1$, then $\psi(t) = k - w(m - t)$ for all $t \in [m + 1 - \tau(1), m]$. -/
theorem right_eq_of_ge_sub_dual_one (hkm : k ≤ w * m - 1)
    (hτ : IsIntGaloisConnection (Set.Icc 0 (w * m - k)) (Set.Icc 0 m) τ (dualProfile m w k ψ)) :
    ∀ t ∈ Set.Icc (m + 1 - τ 1) m, ψ t = k - w * (m - t) := by
  intro t ⟨ht1, htm⟩
  have h1 : m - t ∈ Set.Icc 0 (τ 1 - 1) := ⟨by omega, by omega⟩
  rw [← zero_fiber_dualProfile_eq_Icc hkm hτ] at h1
  have hη : dualProfile m w k ψ (m - t) = 0 := h1.2
  simp only [dualProfile_apply] at hη
  have heq : m - (m - t) = t := by ring
  rw [heq] at hη
  linarith

/-- If $k \le w m - 1$, then $k = w(\tau(1) - 1) + \psi(m - \tau(1) + 1)$. -/
theorem dim_eq_mul_dual_one_sub_one_add (hk : 0 ≤ k) (hm : 0 ≤ m) (hkm : k ≤ w * m - 1)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ)
    (hτ : IsIntGaloisConnection (Set.Icc 0 (w * m - k)) (Set.Icc 0 m) τ (dualProfile m w k ψ)) :
    k = w * (τ 1 - 1) + ψ (m - τ 1 + 1) := by
  have he1 : 1 ≤ τ 1 := one_le_dual_apply_one hk hm hkm h hτ
  have h1 := right_eq_of_ge_sub_dual_one hkm hτ (m + 1 - τ 1) ⟨le_rfl, by omega⟩
  have heq : m + 1 - τ 1 = m - τ 1 + 1 := by ring
  rw [heq] at h1
  linarith

/-- If $k \le w m - 1$ and $\varphi(a) \ge m + 1 - \tau(1)$, then
$\varphi(a) = m - (k - a) / w$. -/
theorem left_eq_generalized_singleton_of_ge (hk : 0 ≤ k) (hm : 0 ≤ m) (hw : 0 < w)
    (hkm : k ≤ w * m - 1) (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ)
    (hψ0 : ψ 0 = 0) (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w)
    (hτ : IsIntGaloisConnection (Set.Icc 0 (w * m - k)) (Set.Icc 0 m) τ (dualProfile m w k ψ)) :
    ∀ a ∈ Set.Icc 0 k, m + 1 - τ 1 ≤ φ a → φ a = m - (k - a) / w := by
  intro a ha hφa_ge
  have hup := generalized_singleton_bound hk hm hw h hψ0 hstep a ha
  rcases h.mapsTo_left ha with ⟨_, hφa_m⟩
  have hψφa := right_eq_of_ge_sub_dual_one hkm hτ (φ a) ⟨hφa_ge, hφa_m⟩
  have ha_le : a ≤ ψ (φ a) := h.le_right_left ha
  rw [hψφa] at ha_le
  have hdiv : m - φ a ≤ (k - a) / w := (le_div_iff_mul_le hw).mpr (by linarith)
  omega

/-- If $k \ge 1$, then $\eta(l) = w l - k$ for all $l \in [m - \varphi(1) + 1, m]$. -/
theorem dualProfile_eq_of_ge_sub_apply_one (hk1 : 1 ≤ k)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) :
    ∀ l ∈ Set.Icc (m - φ 1 + 1) m, dualProfile m w k ψ l = w * l - k := by
  intro l ⟨hl1, hlm⟩
  have h1 : m - l ∈ Set.Icc 0 (φ 1 - 1) := ⟨by omega, by omega⟩
  rw [← zero_fiber_right_eq_Icc hk1 h] at h1
  simp [h1.2]

/-- If $k \ge 1$, then $k = w(m - \varphi(1) + 1) - \eta(m - \varphi(1) + 1)$. -/
theorem dim_eq_mul_sub_apply_one_sub_dualProfile (hk1 : 1 ≤ k) (hm : 0 ≤ m)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) (hψ0 : ψ 0 = 0) :
    k = w * (m - φ 1 + 1) - dualProfile m w k ψ (m - φ 1 + 1) := by
  have hd1 : 1 ≤ φ 1 := one_le_apply_one_left hk1 hm h hψ0
  have h1 := dualProfile_eq_of_ge_sub_apply_one (w := w) hk1 h (m - φ 1 + 1) ⟨le_rfl, by omega⟩
  linarith

/-- If $k \ge 1$ and $\tau(a) \ge m - \varphi(1) + 1$, then $\tau(a) = (a + k + w - 1) / w$. -/
theorem dual_eq_generalized_singleton_of_ge_div (hk1 : 1 ≤ k) (hm : 0 ≤ m) (hw : 0 < w)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) (hψ0 : ψ 0 = 0)
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w)
    (hτ : IsIntGaloisConnection (Set.Icc 0 (w * m - k)) (Set.Icc 0 m) τ (dualProfile m w k ψ)) :
    ∀ a ∈ Set.Icc 0 (w * m - k), m - φ 1 + 1 ≤ τ a → τ a = (a + k + w - 1) / w := by
  intro a ha hτa_ge
  have hup := dual_generalized_singleton_bound_div (by omega) hm hw h hψ0 hstep hτ a ha
  rcases hτ.mapsTo_left ha with ⟨_, hτa_m⟩
  have hητa := dualProfile_eq_of_ge_sub_apply_one (w := w) hk1 h (τ a) ⟨hτa_ge, hτa_m⟩
  have ha_le : a ≤ dualProfile m w k ψ (τ a) := hτ.le_right_left ha
  rw [hητa] at ha_le
  have hlow : (a + k + w - 1) / w ≤ τ a := (add_sub_one_div_le_iff hw).mpr (by linarith)
  have heq : k + a + w - 1 = a + k + w - 1 := by ring
  rw [heq] at hup
  omega

/-- Rational-ceiling form of `dual_eq_generalized_singleton_of_ge_div`. -/
theorem dual_eq_generalized_singleton_of_ge_ceil (hk1 : 1 ≤ k) (hm : 0 ≤ m) (hw : 0 < w)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) (hψ0 : ψ 0 = 0)
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w)
    (hτ : IsIntGaloisConnection (Set.Icc 0 (w * m - k)) (Set.Icc 0 m) τ (dualProfile m w k ψ)) :
    ∀ a ∈ Set.Icc 0 (w * m - k), m - φ 1 + 1 ≤ τ a → τ a = ⌈((a + k : ℤ) : ℚ) / (w : ℚ)⌉ := by
  intro a ha hge
  rw [ceil_div_eq_add_sub_one_div (a + k) hw]
  exact dual_eq_generalized_singleton_of_ge_div hk1 hm hw h hψ0 hstep hτ a ha hge

end GeneralizedSingletonBound

/-! ### Dual Singleton sum bound and extremal equality -/

section SingletonSumTop

variable {k m w : ℤ} {φ ψ τ : ℤ → ℤ}

/-- When $1 \le k \le w m - 1$, one has $w(\tau(1) - 1) \le k \le w(m - \varphi(1) + 1)$. -/
theorem mul_dual_one_sub_one_le_and_le_mul (hk1 : 1 ≤ k) (hm : 0 ≤ m) (hkm : k ≤ w * m - 1)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) (hψ0 : ψ 0 = 0)
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w)
    (hτ : IsIntGaloisConnection (Set.Icc 0 (w * m - k)) (Set.Icc 0 m) τ (dualProfile m w k ψ)) :
    w * (τ 1 - 1) ≤ k ∧ k ≤ w * (m - φ 1 + 1) := by
  rcases hτ.mapsTo_left (x := 1) ⟨by omega, by omega⟩ with ⟨_, hτ1_m⟩
  have he1 : 1 ≤ τ 1 := one_le_dual_apply_one (by omega) hm hkm h hτ
  have hψ_mem : ψ (m - τ 1 + 1) ∈ Set.Icc 0 k := h.mapsTo_right ⟨by omega, by omega⟩
  have h1 := dim_eq_mul_dual_one_sub_one_add (by omega) hm hkm h hτ
  exact ⟨by linarith [hψ_mem.1], singleton_bound hk1 hm h hψ0 hstep⟩

/-- When $1 \le k \le w m - 1$ and $w > 0$, one has $\varphi(1) + \tau(1) \le m + 2$. -/
theorem apply_one_add_dual_one_le (hk1 : 1 ≤ k) (hm : 0 ≤ m) (hw : 0 < w) (hkm : k ≤ w * m - 1)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) (hψ0 : ψ 0 = 0)
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w)
    (hτ : IsIntGaloisConnection (Set.Icc 0 (w * m - k)) (Set.Icc 0 m) τ (dualProfile m w k ψ)) :
    φ 1 + τ 1 ≤ m + 2 := by
  have hbd := mul_dual_one_sub_one_le_and_le_mul hk1 hm hkm h hψ0 hstep hτ
  have hle' : τ 1 - 1 ≤ m - φ 1 + 1 := le_of_mul_le_mul_left (hbd.1.trans hbd.2) hw
  omega

/-- Equivalence of $k = w(m - \varphi(1) + 1)$, $k = w(\tau(1) - 1)$, and
$\varphi(1) + \tau(1) = m + 2$. -/
theorem singleton_eq_iff_dual_singleton_eq_and_add_eq
    (hk1 : 1 ≤ k) (hm : 0 ≤ m) (hw : 0 < w) (hkm : k ≤ w * m - 1)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) (hψ0 : ψ 0 = 0)
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w)
    (hτ : IsIntGaloisConnection (Set.Icc 0 (w * m - k)) (Set.Icc 0 m) τ (dualProfile m w k ψ)) :
    (k = w * (m - φ 1 + 1) ↔ k = w * (τ 1 - 1)) ∧ (k = w * (τ 1 - 1) ↔ φ 1 + τ 1 = m + 2) := by
  have hk0 : 0 ≤ k := by omega
  have hsum_le := apply_one_add_dual_one_le hk1 hm hw hkm h hψ0 hstep hτ
  rcases h.mapsTo_left (x := 1) ⟨by omega, hk1⟩ with ⟨_, hφ1_m⟩
  have hd1 : 1 ≤ φ 1 := one_le_apply_one_left hk1 hm h hψ0
  rcases hτ.mapsTo_left (x := 1) ⟨by omega, by omega⟩ with ⟨_, hτ1_m⟩
  have he1 : 1 ≤ τ 1 := one_le_dual_apply_one hk0 hm hkm h hτ
  have h1 := dim_eq_mul_dual_one_sub_one_add hk0 hm hkm h hτ
  have h2 := dim_eq_mul_sub_apply_one_sub_dualProfile (w := w) hk1 hm h hψ0
  have hiff1 : k = w * (m - φ 1 + 1) ↔ φ 1 + τ 1 = m + 2 := by
    have hiff_mem : m - φ 1 + 1 ∈ {l ∈ Set.Icc 0 m | dualProfile m w k ψ l = 0} ↔
        m - φ 1 + 1 ∈ Set.Icc 0 (τ 1 - 1) := by rw [zero_fiber_dualProfile_eq_Icc hkm hτ]
    simp only [Set.mem_ofPred_eq, Set.mem_Icc] at hiff_mem
    omega
  have hiff2 : k = w * (τ 1 - 1) ↔ φ 1 + τ 1 = m + 2 := by
    have hiff_mem : m - τ 1 + 1 ∈ {b ∈ Set.Icc 0 m | ψ b = 0} ↔
        m - τ 1 + 1 ∈ Set.Icc 0 (φ 1 - 1) := by rw [zero_fiber_right_eq_Icc hk1 h]
    simp only [Set.mem_ofPred_eq, Set.mem_Icc] at hiff_mem
    omega
  exact ⟨hiff1.trans hiff2.symm, hiff2⟩

end SingletonSumTop

end Papers.arxiv_2607_02377
