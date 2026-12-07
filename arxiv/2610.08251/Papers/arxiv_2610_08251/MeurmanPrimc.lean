module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Miroslav Jerković, "Character recurrences and level one formulas for B₂⁽¹⁾", arXiv:2610.08251
(v1), https://arxiv.org/abs/2610.08251. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2610_08251.Defs

/-!
# Meurman--Primc Bases and Character Decomposition for Standard $A_1^{(1)}$-Modules

This module formalizes the Meurman--Primc exponent triples, their $c_0$-decomposition into
admissible $B_2^{(1)}$ colored partitions, and the resulting multigraded character identity for
standard $A_1^{(1)}$-modules from `arXiv:2610.08251v1`:

1. **Meurman--Primc exponent triples**: finitely supported triples $(a_j, b_j, c_j)_{j \ge 0}$
   modeled by `MPPartition := (Color × ℕ) →₀ ℕ`, with part projections `mpA`, `mpB`, `mpC`,
   color counts `mpColorCount`, and degree `mpDeg`.
2. **Admissibility**: the difference conditions `MPDifferenceCondition`, the initial conditions
`MPInitialCondition`, and the
   admissible set `mpAdmissible k₀ k₁` ($\widetilde{\mathcal{B}}_{(\bar{k}_0, \bar{k}_1)}$).
3. **$c_0$-decomposition**: the shift map `mpShiftDown` and prepend map `mpCons`, proving
   `mp_c0_decomposition_bijOn` and the bundled equivalence `mpC0DecompositionEquiv`, together
   with color-count and degree transport
   (`mpColorCount_mpCons`, `mpDeg_mpCons`).
4. **Multigraded formal character**: finiteness of constant-degree admissible fibers
   `finite_mpAdmissible_deg_eq`, the formal character `mpCharSeries`, and the character identity
   `mpCharSeries_eq_sum`.

## Main declarations

- `Papers.arxiv_2610_08251.MPPartition`, `Papers.arxiv_2610_08251.mpA`,
  `Papers.arxiv_2610_08251.mpB`, `Papers.arxiv_2610_08251.mpC`: Meurman--Primc exponent
  triples and part-multiplicity projections.
- `Papers.arxiv_2610_08251.mpColorCount`, `Papers.arxiv_2610_08251.mpDeg`: color
  multiplicities and degree.
- `Papers.arxiv_2610_08251.MPDifferenceCondition`,
  `Papers.arxiv_2610_08251.MPInitialCondition`, `Papers.arxiv_2610_08251.mpAdmissible`:
  admissibility predicates and $\widetilde{\mathcal{B}}_{(\bar{k}_0, \bar{k}_1)}$.
- `Papers.arxiv_2610_08251.mpShiftDown`, `Papers.arxiv_2610_08251.mpCons`,
  `Papers.arxiv_2610_08251.mp_c0_decomposition_bijOn`,
  `Papers.arxiv_2610_08251.mpC0DecompositionEquiv`,
  `Papers.arxiv_2610_08251.mpColorCount_mpCons`, `Papers.arxiv_2610_08251.mpDeg_mpCons`:
  shift/prepend maps and the $c_0$-decomposition bijection.
- `Papers.arxiv_2610_08251.finite_mpAdmissible_deg_eq`, `Papers.arxiv_2610_08251.mpDegFiber`,
  `Papers.arxiv_2610_08251.mpColorExponents`, `Papers.arxiv_2610_08251.mpPartitionMonomial`,
  `Papers.arxiv_2610_08251.mpCharSeries`, `Papers.arxiv_2610_08251.coeff_mpCharSeries`,
  `Papers.arxiv_2610_08251.mpCharSeries_eq_sum`: multigraded Meurman--Primc formal character and
  its decomposition.

## Source correspondence

- `Character_recurrences_and_level_one_formulas_for_B2.tex`
  (`arXiv:2610.08251v1`):
  - Equation (6.1): `MPDifferenceCondition`.
  - Proposition 6.1: `mp_c0_decomposition_bijOn`, `mpC0DecompositionEquiv`.
  - Corollary 6.2, Equation (6.2): `mpCharSeries_eq_sum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_08251

/-! ### Meurman--Primc exponent triples, color counts, and degree -/

/-- Meurman--Primc exponent triples $(a_j, b_j, c_j)_{j \ge 0}$ of finite support, represented as
finitely supported maps on `Color × ℕ`. -/
abbrev MPPartition : Type := (Color × ℕ) →₀ ℕ

/-- Multiplicity $a_j = \pi(x_2, j)$ of color $2$ at index $j \ge 0$. -/
@[expose] def mpA (π : MPPartition) (j : ℕ) : ℕ := π (.two, j)

/-- Multiplicity $b_j = \pi(x_0, j)$ of color $0$ at index $j \ge 0$. -/
@[expose] def mpB (π : MPPartition) (j : ℕ) : ℕ := π (.zero, j)

/-- Multiplicity $c_j = \pi(x_{\underline{2}}, j)$ of color $\underline{2}$ at index $j \ge 0$. -/
@[expose] def mpC (π : MPPartition) (j : ℕ) : ℕ := π (.negTwo, j)

/-- Definitional unfolding of `mpA`. -/
lemma mpA_def (π : MPPartition) (j : ℕ) : mpA π j = π (.two, j) := rfl

/-- Definitional unfolding of `mpB`. -/
lemma mpB_def (π : MPPartition) (j : ℕ) : mpB π j = π (.zero, j) := rfl

/-- Definitional unfolding of `mpC`. -/
lemma mpC_def (π : MPPartition) (j : ℕ) : mpC π j = π (.negTwo, j) := rfl

@[simp, grind =]
lemma mpA_zero (j : ℕ) : mpA 0 j = 0 := rfl

@[simp, grind =]
lemma mpB_zero (j : ℕ) : mpB 0 j = 0 := rfl

@[simp, grind =]
lemma mpC_zero (j : ℕ) : mpC 0 j = 0 := rfl

/-- Extensionality for `MPPartition` in terms of `mpA`, `mpB`, and `mpC`. -/
lemma mpPartition_ext_parts {π₁ π₂ : MPPartition}
    (hA : ∀ j, mpA π₁ j = mpA π₂ j)
    (hB : ∀ j, mpB π₁ j = mpB π₂ j)
    (hC : ∀ j, mpC π₁ j = mpC π₂ j) : π₁ = π₂ := by
  ext ⟨γ, j⟩
  cases γ
  · exact hA j
  · exact hB j
  · exact hC j

/-- Total multiplicity $|\pi|_\gamma = \sum_{j \ge 0} \pi(x_\gamma, j)$ of color $\gamma$ in
`π`. -/
@[expose] def mpColorCount (π : MPPartition) (γ : Color) : ℕ :=
  ∑ p ∈ π.support with p.1 = γ, π p

/-- Definitional unfolding of `mpColorCount`. -/
lemma mpColorCount_def (π : MPPartition) (γ : Color) :
    mpColorCount π γ = ∑ p ∈ π.support with p.1 = γ, π p := rfl

private lemma mpColorCount_eq_finsupp_sum (π : MPPartition) (γ : Color) :
    mpColorCount π γ = π.sum (fun p n ↦ if p.1 = γ then n else 0) := by
  rw [mpColorCount, Finsupp.sum, Finset.sum_filter]

/-- `mpColorCount π γ` agrees with the finitely supported sum $\sum_{j \ge 0} \pi(\gamma, j)$. -/
theorem mpColorCount_eq_finsum (π : MPPartition) (γ : Color) :
    mpColorCount π γ = ∑ᶠ j : ℕ, π (γ, j) := by
  let S : Finset ℕ := (π.support.filter (fun p ↦ p.1 = γ)).image Prod.snd
  have hsupp : Function.support (fun j : ℕ ↦ π (γ, j)) ⊆ S := by
    intro j hj
    simp only [Function.mem_support, ne_eq] at hj
    exact Finset.mem_image.mpr ⟨(γ, j), Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hj, rfl⟩,
      rfl⟩
  rw [finsum_eq_sum_of_support_subset _ hsupp, mpColorCount]
  refine Finset.sum_bij' (fun p _ ↦ p.2) (fun j _ ↦ (γ, j)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
  · intro j hj
    rcases Finset.mem_image.mp hj with ⟨⟨γ', j'⟩, hp, rfl⟩
    rcases Finset.mem_filter.mp hp with ⟨hp1, rfl⟩
    exact Finset.mem_filter.mpr ⟨hp1, rfl⟩
  · intro p hp
    exact Prod.ext (Finset.mem_filter.mp hp).2.symm rfl
  · intro _ _
    rfl
  · intro p hp
    rw [← (Finset.mem_filter.mp hp).2]

@[simp, grind =]
lemma mpColorCount_zero (γ : Color) : mpColorCount 0 γ = 0 := by
  simp [mpColorCount]

lemma mpColorCount_add (π₁ π₂ : MPPartition) (γ : Color) :
    mpColorCount (π₁ + π₂) γ = mpColorCount π₁ γ + mpColorCount π₂ γ := by
  simp only [mpColorCount_eq_finsupp_sum]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> rfl)

lemma mpColorCount_single (γ γ' : Color) (j n : ℕ) :
    mpColorCount (Finsupp.single (γ, j) n) γ' = if γ = γ' then n else 0 := by
  rw [mpColorCount_eq_finsupp_sum, Finsupp.sum_single_index (by simp)]

/-- Total degree $\deg(\pi) = \sum_{j \ge 0} j (a_j + b_j + c_j)$ of `π`. -/
@[expose] def mpDeg (π : MPPartition) : ℕ :=
  ∑ p ∈ π.support, p.2 * π p

/-- Definitional unfolding of `mpDeg`. -/
lemma mpDeg_def (π : MPPartition) : mpDeg π = ∑ p ∈ π.support, p.2 * π p := rfl

private lemma mpDeg_eq_finsupp_sum (π : MPPartition) :
    mpDeg π = π.sum (fun p n ↦ p.2 * n) := rfl

/-- `mpDeg π` agrees with $\sum_{j \ge 0} j (a_j + b_j + c_j)$. -/
theorem mpDeg_eq_finsum (π : MPPartition) :
    mpDeg π = ∑ᶠ j : ℕ, j * (mpA π j + mpB π j + mpC π j) := by
  let S : Finset ℕ := π.support.image Prod.snd
  have hsub : π.support ⊆ Finset.univ ×ˢ S := by
    intro ⟨γ, j⟩ hp
    exact Finset.mem_product.mpr ⟨Finset.mem_univ γ, Finset.mem_image.mpr ⟨(γ, j), hp, rfl⟩⟩
  have hdeg : mpDeg π = ∑ j ∈ S, j * (mpA π j + mpB π j + mpC π j) := by
    rw [mpDeg, Finset.sum_subset hsub, Finset.sum_product_right]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sum_color, mpA_def, mpB_def, mpC_def]
      ring
    · intro ⟨γ, j⟩ _ hnot
      rw [Finsupp.notMem_support_iff.mp hnot, mul_zero]
  rw [hdeg]
  have hsupp : Function.support (fun j : ℕ ↦ j * (mpA π j + mpB π j + mpC π j)) ⊆ S := by
    intro j hj
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hj
    have hne : mpA π j ≠ 0 ∨ mpB π j ≠ 0 ∨ mpC π j ≠ 0 := by omega
    rcases hne with h | h | h
    · exact Finset.mem_image.mpr ⟨(.two, j), Finsupp.mem_support_iff.mpr h, rfl⟩
    · exact Finset.mem_image.mpr ⟨(.zero, j), Finsupp.mem_support_iff.mpr h, rfl⟩
    · exact Finset.mem_image.mpr ⟨(.negTwo, j), Finsupp.mem_support_iff.mpr h, rfl⟩
  exact (finsum_eq_sum_of_support_subset _ hsupp).symm

@[simp, grind =]
lemma mpDeg_zero : mpDeg 0 = 0 := by
  simp [mpDeg]

lemma mpDeg_add (π₁ π₂ : MPPartition) : mpDeg (π₁ + π₂) = mpDeg π₁ + mpDeg π₂ := by
  simp only [mpDeg_eq_finsupp_sum]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ mul_add _ _ _)

lemma mpDeg_single (γ : Color) (j n : ℕ) :
    mpDeg (Finsupp.single (γ, j) n) = j * n := by
  rw [mpDeg_eq_finsupp_sum, Finsupp.sum_single_index (by simp)]

/-! ### Difference conditions, initial conditions, and admissible triples -/

/-- The level-`k` Meurman--Primc difference conditions on
`π`: for all $j \ge 0$, $a_j + b_j + a_{j+1} \le k$, $c_j + b_j + a_{j+1} \le k$,
$c_j + b_{j+1} + a_{j+1} \le k$, and $c_j + b_{j+1} + c_{j+1} \le k$. -/
@[expose] def MPDifferenceCondition (k : ℕ) (π : MPPartition) : Prop :=
  ∀ j : ℕ,
    mpA π j + mpB π j + mpA π (j + 1) ≤ k ∧
    mpC π j + mpB π j + mpA π (j + 1) ≤ k ∧
    mpC π j + mpB π (j + 1) + mpA π (j + 1) ≤ k ∧
    mpC π j + mpB π (j + 1) + mpC π (j + 1) ≤ k

/-- Definitional unfolding of `MPDifferenceCondition`. -/
lemma mpDifferenceCondition_def (k : ℕ) (π : MPPartition) :
    MPDifferenceCondition k π ↔
      ∀ j : ℕ,
        mpA π j + mpB π j + mpA π (j + 1) ≤ k ∧
        mpC π j + mpB π j + mpA π (j + 1) ≤ k ∧
        mpC π j + mpB π (j + 1) + mpA π (j + 1) ≤ k ∧
        mpC π j + mpB π (j + 1) + mpC π (j + 1) ≤ k :=
  Iff.rfl

@[simp]
lemma mpDifferenceCondition_zero (k : ℕ) : MPDifferenceCondition k 0 := by
  intro j
  simp

/-- The Meurman--Primc initial conditions for highest weight
$\bar{k}_0 \Lambda_0 + \bar{k}_1 \Lambda_1$: $a_0 = 0$, $b_0 = 0$, $c_0 \le \bar{k}_1$, and
$a_1 \le \bar{k}_0$. -/
@[expose] def MPInitialCondition (k₀ k₁ : ℕ) (π : MPPartition) : Prop :=
  mpA π 0 = 0 ∧ mpB π 0 = 0 ∧ mpC π 0 ≤ k₁ ∧ mpA π 1 ≤ k₀

/-- Definitional unfolding of `MPInitialCondition`. -/
lemma mpInitialCondition_def (k₀ k₁ : ℕ) (π : MPPartition) :
    MPInitialCondition k₀ k₁ π ↔
      mpA π 0 = 0 ∧ mpB π 0 = 0 ∧ mpC π 0 ≤ k₁ ∧ mpA π 1 ≤ k₀ :=
  Iff.rfl

@[simp]
lemma mpInitialCondition_zero (k₀ k₁ : ℕ) : MPInitialCondition k₀ k₁ 0 := by
  simp [MPInitialCondition]

/-- The set $\widetilde{\mathcal{B}}_{(\bar{k}_0, \bar{k}_1)}$ of admissible Meurman--Primc
exponent triples for $\bar{k}_0 \Lambda_0 + \bar{k}_1 \Lambda_1$. -/
@[expose] def mpAdmissible (k₀ k₁ : ℕ) : Set MPPartition :=
  {π | MPDifferenceCondition (k₀ + k₁) π ∧ MPInitialCondition k₀ k₁ π}

/-- Definitional unfolding of `mpAdmissible`. -/
lemma mpAdmissible_def (k₀ k₁ : ℕ) :
    mpAdmissible k₀ k₁ = {π | MPDifferenceCondition (k₀ + k₁) π ∧ MPInitialCondition k₀ k₁ π} :=
  rfl

lemma mem_mpAdmissible_iff (k₀ k₁ : ℕ) (π : MPPartition) :
    π ∈ mpAdmissible k₀ k₁ ↔ MPDifferenceCondition (k₀ + k₁) π ∧ MPInitialCondition k₀ k₁ π :=
  Iff.rfl

/-- The zero triple belongs to $\widetilde{\mathcal{B}}_{(\bar{k}_0, \bar{k}_1)}$. -/
theorem zero_mem_mpAdmissible (k₀ k₁ : ℕ) : (0 : MPPartition) ∈ mpAdmissible k₀ k₁ :=
  ⟨mpDifferenceCondition_zero (k₀ + k₁), mpInitialCondition_zero k₀ k₁⟩

private lemma mpAdmissible_init {k₀ k₁ : ℕ} {π : MPPartition} (hπ : π ∈ mpAdmissible k₀ k₁) :
    mpA π 0 = 0 ∧ mpB π 0 = 0 ∧ mpC π 0 ≤ k₁ ∧ mpA π 1 ≤ k₀ :=
  (mpInitialCondition_def k₀ k₁ π).mp ((mem_mpAdmissible_iff k₀ k₁ π).mp hπ).2

/-! ### Shift/prepend maps and the $c_0$-decomposition -/

/-- Injectivity of `Prod.map id (fun j : ℕ+ ↦ (j : ℕ))` from `Color × ℕ+` to `Color × ℕ`. -/
lemma prod_map_id_pnat_coe_injective :
    Function.Injective (Prod.map (id : Color → Color) (fun j : ℕ+ ↦ (j : ℕ))) := by
  rintro ⟨γ₁, j₁⟩ ⟨γ₂, j₂⟩ h
  simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at h
  exact Prod.ext h.1 (PNat.coe_inj.mp h.2)

private lemma zero_notMem_range_pnatShift (γ : Color) :
    (γ, 0) ∉
      Set.range (⟨Prod.map id (fun j : ℕ+ ↦ (j : ℕ)), prod_map_id_pnat_coe_injective⟩ :
        (Color × ℕ+) ↪ (Color × ℕ)) := by
  rintro ⟨⟨_, j⟩, h⟩
  have h0 : (j : ℕ) = 0 := congrArg (fun p : Color × ℕ ↦ p.2) h
  exact PNat.ne_zero j h0

/-- Delete the $j = 0$ entries of `π` and restrict to positive indices:
`(γ, j : ℕ+) ↦ π (γ, (j : ℕ))`. -/
@[expose] noncomputable def mpShiftDown (π : MPPartition) : ColoredPartition :=
  Finsupp.comapDomain (Prod.map id (fun j : ℕ+ ↦ (j : ℕ))) π
    prod_map_id_pnat_coe_injective.injOn

/-- Definitional unfolding of `mpShiftDown`. -/
lemma mpShiftDown_def (π : MPPartition) (h := prod_map_id_pnat_coe_injective.injOn) :
    mpShiftDown π = Finsupp.comapDomain (Prod.map id (fun j : ℕ+ ↦ (j : ℕ))) π h :=
  rfl

@[simp, grind =]
lemma mpShiftDown_apply (π : MPPartition) (γ : Color) (j : ℕ+) :
    mpShiftDown π (γ, j) = π (γ, (j : ℕ)) :=
  rfl

@[simp, grind =]
lemma mpShiftDown_zero : mpShiftDown 0 = 0 := by
  ext ⟨γ, j⟩
  rfl

@[simp, grind =]
lemma partA_mpShiftDown (π : MPPartition) (j : ℕ+) :
    partA (mpShiftDown π) j = mpA π (j : ℕ) := by
  rw [partA_def, mpShiftDown_apply, mpA_def]

@[simp, grind =]
lemma partB_mpShiftDown (π : MPPartition) (j : ℕ+) :
    partB (mpShiftDown π) j = mpB π (j : ℕ) := by
  rw [partB_def, mpShiftDown_apply, mpB_def]

@[simp, grind =]
lemma partC_mpShiftDown (π : MPPartition) (j : ℕ+) :
    partC (mpShiftDown π) j = mpC π (j : ℕ) := by
  rw [partC_def, mpShiftDown_apply, mpC_def]

/-- Prepend $(0, 0, c_0)$ at index $0$ to a `ColoredPartition`, placing `π' (γ, ⟨j + 1, ...⟩)`
at `(γ, j + 1)`. -/
@[expose] noncomputable def mpCons (c₀ : ℕ) (π' : ColoredPartition) : MPPartition :=
  Finsupp.single (.negTwo, 0) c₀ +
    Finsupp.embDomain
      ⟨Prod.map id (fun j : ℕ+ ↦ (j : ℕ)), prod_map_id_pnat_coe_injective⟩ π'

/-- Definitional unfolding of `mpCons`. -/
lemma mpCons_def (c₀ : ℕ) (π' : ColoredPartition) :
    mpCons c₀ π' =
      Finsupp.single (.negTwo, 0) c₀ +
        Finsupp.embDomain
          ⟨Prod.map id (fun j : ℕ+ ↦ (j : ℕ)), prod_map_id_pnat_coe_injective⟩ π' :=
  rfl

@[simp, grind =]
lemma mpCons_apply_zero (c₀ : ℕ) (π' : ColoredPartition) (γ : Color) :
    mpCons c₀ π' (γ, 0) = match γ with | .two => 0 | .zero => 0 | .negTwo => c₀ := by
  rw [mpCons_def]
  simp only [Finsupp.add_apply,
    Finsupp.embDomain_of_notMem_range _ _ _ (zero_notMem_range_pnatShift γ), add_zero]
  cases γ <;> simp

@[simp, grind =]
lemma mpCons_apply_succ (c₀ : ℕ) (π' : ColoredPartition) (γ : Color) (j : ℕ) :
    mpCons c₀ π' (γ, j + 1) = π' (γ, j.succPNat) := by
  have hne : (0 : ℕ) ≠ j + 1 := (Nat.succ_ne_zero j).symm
  rw [mpCons_def]
  simp only [Finsupp.add_apply, Finsupp.single_apply, Prod.mk.injEq, hne, and_false,
    ↓reduceIte, zero_add]
  let emb : (Color × ℕ+) ↪ (Color × ℕ) :=
    ⟨Prod.map id (fun k : ℕ+ ↦ (k : ℕ)), prod_map_id_pnat_coe_injective⟩
  have heq : (γ, j + 1) = emb (γ, j.succPNat) := by
    simp [emb]
  rw [heq]
  exact Finsupp.embDomain_apply_self emb π' (γ, j.succPNat)

@[simp, grind =]
lemma mpCons_apply_pnat (c₀ : ℕ) (π' : ColoredPartition) (γ : Color) (j : ℕ+) :
    mpCons c₀ π' (γ, (j : ℕ)) = π' (γ, j) := by
  have hj : ∃ k : ℕ, (j : ℕ) = k + 1 := ⟨j.natPred, j.natPred_add_one.symm⟩
  rcases hj with ⟨k, hk⟩
  have hpk : k.succPNat = j := by
    apply PNat.coe_inj.mp
    simp [hk]
  rw [hk, mpCons_apply_succ, hpk]

lemma mpCons_apply_one (c₀ : ℕ) (π' : ColoredPartition) (γ : Color) :
    mpCons c₀ π' (γ, 1) = π' (γ, 1) :=
  mpCons_apply_pnat c₀ π' γ 1

@[simp, grind =]
lemma mpA_mpCons_zero (c₀ : ℕ) (π' : ColoredPartition) : mpA (mpCons c₀ π') 0 = 0 := by
  rw [mpA_def, mpCons_apply_zero]

@[simp, grind =]
lemma mpB_mpCons_zero (c₀ : ℕ) (π' : ColoredPartition) : mpB (mpCons c₀ π') 0 = 0 := by
  rw [mpB_def, mpCons_apply_zero]

@[simp, grind =]
lemma mpC_mpCons_zero (c₀ : ℕ) (π' : ColoredPartition) : mpC (mpCons c₀ π') 0 = c₀ := by
  rw [mpC_def, mpCons_apply_zero]

@[simp, grind =]
lemma mpA_mpCons_succ (c₀ : ℕ) (π' : ColoredPartition) (j : ℕ) :
    mpA (mpCons c₀ π') (j + 1) = partA π' j.succPNat := by
  rw [mpA_def, mpCons_apply_succ, partA_def]

@[simp, grind =]
lemma mpB_mpCons_succ (c₀ : ℕ) (π' : ColoredPartition) (j : ℕ) :
    mpB (mpCons c₀ π') (j + 1) = partB π' j.succPNat := by
  rw [mpB_def, mpCons_apply_succ, partB_def]

@[simp, grind =]
lemma mpC_mpCons_succ (c₀ : ℕ) (π' : ColoredPartition) (j : ℕ) :
    mpC (mpCons c₀ π') (j + 1) = partC π' j.succPNat := by
  rw [mpC_def, mpCons_apply_succ, partC_def]

@[simp, grind =]
lemma mpA_mpCons_pnat (c₀ : ℕ) (π' : ColoredPartition) (j : ℕ+) :
    mpA (mpCons c₀ π') (j : ℕ) = partA π' j := by
  rw [mpA_def, mpCons_apply_pnat, partA_def]

@[simp, grind =]
lemma mpB_mpCons_pnat (c₀ : ℕ) (π' : ColoredPartition) (j : ℕ+) :
    mpB (mpCons c₀ π') (j : ℕ) = partB π' j := by
  rw [mpB_def, mpCons_apply_pnat, partB_def]

@[simp, grind =]
lemma mpC_mpCons_pnat (c₀ : ℕ) (π' : ColoredPartition) (j : ℕ+) :
    mpC (mpCons c₀ π') (j : ℕ) = partC π' j := by
  rw [mpC_def, mpCons_apply_pnat, partC_def]

lemma mpA_mpCons_one (c₀ : ℕ) (π' : ColoredPartition) :
    mpA (mpCons c₀ π') 1 = partA π' 1 :=
  mpA_mpCons_pnat c₀ π' 1

lemma mpB_mpCons_one (c₀ : ℕ) (π' : ColoredPartition) :
    mpB (mpCons c₀ π') 1 = partB π' 1 :=
  mpB_mpCons_pnat c₀ π' 1

lemma mpC_mpCons_one (c₀ : ℕ) (π' : ColoredPartition) :
    mpC (mpCons c₀ π') 1 = partC π' 1 :=
  mpC_mpCons_pnat c₀ π' 1

@[simp, grind =]
lemma mpShiftDown_mpCons (c₀ : ℕ) (π' : ColoredPartition) :
    mpShiftDown (mpCons c₀ π') = π' := by
  ext ⟨γ, j⟩
  simp

lemma mpCons_mpShiftDown {π : MPPartition} (h0 : mpA π 0 = 0 ∧ mpB π 0 = 0) :
    mpCons (mpC π 0) (mpShiftDown π) = π := by
  refine mpPartition_ext_parts ?_ ?_ ?_
  · intro j
    cases j with
    | zero => simp [h0.1]
    | succ j => simp
  · intro j
    cases j with
    | zero => simp [h0.2]
    | succ j => simp
  · intro j
    cases j with
    | zero => simp
    | succ j => simp

@[simp, grind =]
lemma mpCons_zero_zero : mpCons 0 0 = 0 := by
  simp [mpCons_def]

private lemma mpColorCount_embDomain_pnatShift (π' : ColoredPartition) (γ : Color) :
    mpColorCount
      (Finsupp.embDomain
        ⟨Prod.map id (fun j : ℕ+ ↦ (j : ℕ)), prod_map_id_pnat_coe_injective⟩ π') γ =
      colorCount π' γ := by
  rw [mpColorCount_eq_finsupp_sum, Finsupp.sum_embDomain, colorCount_def, Finsupp.sum,
    Finset.sum_filter]
  rfl

/-- Color multiplicity of `mpCons m π'` decomposes into the $j = 0$ contribution and
`colorCount π'`. -/
theorem mpColorCount_mpCons (m : ℕ) (π' : ColoredPartition) (γ : Color) :
    mpColorCount (mpCons m π') γ =
      (match γ with | .two => 0 | .zero => 0 | .negTwo => m) + colorCount π' γ := by
  rw [mpCons_def, mpColorCount_add, mpColorCount_single, mpColorCount_embDomain_pnatShift]
  cases γ <;> simp

@[simp, grind =]
lemma mpColorCount_mpCons_two (m : ℕ) (π' : ColoredPartition) :
    mpColorCount (mpCons m π') .two = colorCount π' .two := by
  simpa using mpColorCount_mpCons m π' .two

@[simp, grind =]
lemma mpColorCount_mpCons_zero (m : ℕ) (π' : ColoredPartition) :
    mpColorCount (mpCons m π') .zero = colorCount π' .zero := by
  simpa using mpColorCount_mpCons m π' .zero

@[simp, grind =]
lemma mpColorCount_mpCons_negTwo (m : ℕ) (π' : ColoredPartition) :
    mpColorCount (mpCons m π') .negTwo = m + colorCount π' .negTwo :=
  mpColorCount_mpCons m π' .negTwo

private lemma mpDeg_embDomain_pnatShift (π' : ColoredPartition) :
    mpDeg
      (Finsupp.embDomain
        ⟨Prod.map id (fun j : ℕ+ ↦ (j : ℕ)), prod_map_id_pnat_coe_injective⟩ π') =
      deg π' := by
  rw [mpDeg_eq_finsupp_sum, Finsupp.sum_embDomain, deg_def, Finsupp.sum]
  rfl

/-- Prepending `m` at index $0$ preserves total degree: `mpDeg (mpCons m π') = deg π'`. -/
@[simp, grind =]
theorem mpDeg_mpCons (m : ℕ) (π' : ColoredPartition) :
    mpDeg (mpCons m π') = deg π' := by
  rw [mpCons_def, mpDeg_add, mpDeg_single, zero_mul, zero_add, mpDeg_embDomain_pnatShift]

/-- Shifting an admissible Meurman--Primc triple with $c_0 = m \le \bar{k}_1$ down gives an
admissible $B_2^{(1)}$ partition for $(\bar{k}_0, m, \bar{k}_1 - m)$. -/
lemma mpShiftDown_mem_admissiblePartitions {k₀ k₁ m : ℕ} (hm : m ≤ k₁) {π : MPPartition}
    (hπ : π ∈ mpAdmissible k₀ k₁) (hc : mpC π 0 = m) :
    mpShiftDown π ∈ admissiblePartitions (k₀, m, k₁ - m) := by
  rw [mem_mpAdmissible_iff, mpDifferenceCondition_def, mpInitialCondition_def] at hπ
  rcases hπ with ⟨hdc, _, _, _, ha1⟩
  rw [mem_admissiblePartitions_iff, differenceCondition_def, initialCondition_def,
    weightLevel_mk]
  have hwt : k₀ + m + (k₁ - m) = k₀ + k₁ := by omega
  have hdc0 := hdc 0
  rw [hc] at hdc0
  simp only [Nat.zero_add] at hdc0
  refine ⟨fun j ↦ ?_, ?_, ?_, ?_⟩
  · have hdcj := hdc (j : ℕ)
    have hj : ((j + 1 : ℕ+) : ℕ) = (j : ℕ) + 1 := rfl
    simp only [partA_mpShiftDown, partB_mpShiftDown, partC_mpShiftDown, hj]
    omega
  · simpa using ha1
  · simp only [partB_mpShiftDown, partA_mpShiftDown, PNat.one_coe]
    omega
  · simp only [partC_mpShiftDown, partB_mpShiftDown, PNat.one_coe]
    omega

/-- Prepending $c_0 = m \le \bar{k}_1$ to an admissible $B_2^{(1)}$ partition for
$(\bar{k}_0, m, \bar{k}_1 - m)$ yields an admissible Meurman--Primc triple for
$(\bar{k}_0, \bar{k}_1)$. -/
lemma mpCons_mem_mpAdmissible {k₀ k₁ m : ℕ} (hm : m ≤ k₁) {π' : ColoredPartition}
    (hπ' : π' ∈ admissiblePartitions (k₀, m, k₁ - m)) :
    mpCons m π' ∈ mpAdmissible k₀ k₁ := by
  rw [mem_admissiblePartitions_iff, differenceCondition_def, initialCondition_def,
    weightLevel_mk] at hπ'
  rcases hπ' with ⟨hdc, ha1, hba1, hcb1⟩
  dsimp only at ha1 hba1 hcb1
  have hwt : k₀ + m + (k₁ - m) = k₀ + k₁ := by omega
  rw [mem_mpAdmissible_iff, mpDifferenceCondition_def, mpInitialCondition_def]
  refine ⟨fun j ↦ ?_, mpA_mpCons_zero m π', mpB_mpCons_zero m π',
    by rw [mpC_mpCons_zero]; exact hm, by rw [mpA_mpCons_one]; exact ha1⟩
  cases j with
  | zero =>
    simp only [mpA_mpCons_zero, mpB_mpCons_zero, mpC_mpCons_zero, mpA_mpCons_one,
      mpB_mpCons_one, mpC_mpCons_one, Nat.zero_add]
    omega
  | succ n =>
    have hj1 : n.succPNat + 1 = (n + 1).succPNat := by
      apply PNat.coe_inj.mp
      simp
    have hdcj := hdc n.succPNat
    rw [hj1] at hdcj
    simp only [mpA_mpCons_succ, mpB_mpCons_succ, mpC_mpCons_succ]
    omega

/-- Deleting the $j = 0$ entries gives a bijection from the subset of
$\widetilde{\mathcal{B}}_{(\bar{k}_0, \bar{k}_1)}$ with $c_0 = m$ onto
$\Pi_{(\bar{k}_0, m, \bar{k}_1 - m)}$ for $m \le \bar{k}_1$. -/
theorem mp_c0_decomposition_bijOn (k₀ k₁ m : ℕ) (hm : m ≤ k₁) :
    Set.BijOn mpShiftDown {π ∈ mpAdmissible k₀ k₁ | mpC π 0 = m}
      (admissiblePartitions (k₀, m, k₁ - m)) := by
  refine ⟨fun π hπ ↦ mpShiftDown_mem_admissiblePartitions hm hπ.1 hπ.2, ?_, ?_⟩
  · intro π₁ hπ₁ π₂ hπ₂ heq
    have h0₁ := mpAdmissible_init hπ₁.1
    have h0₂ := mpAdmissible_init hπ₂.1
    rw [← mpCons_mpShiftDown ⟨h0₁.1, h0₁.2.1⟩, ← mpCons_mpShiftDown ⟨h0₂.1, h0₂.2.1⟩,
      hπ₁.2, hπ₂.2, heq]
  · intro π' hπ'
    exact ⟨mpCons m π', ⟨mpCons_mem_mpAdmissible hm hπ', mpC_mpCons_zero m π'⟩,
      mpShiftDown_mpCons m π'⟩

/-- Bundled equivalence between Meurman--Primc admissible triples for $(\bar{k}_0, \bar{k}_1)$ with
$c_0 = m$ and admissible $B_2^{(1)}$ partitions for $(\bar{k}_0, m, \bar{k}_1 - m)$ when
$m \le \bar{k}_1$. -/
@[expose] noncomputable def mpC0DecompositionEquiv (k₀ k₁ m : ℕ) (hm : m ≤ k₁) :
    {π : MPPartition // π ∈ mpAdmissible k₀ k₁ ∧ mpC π 0 = m} ≃
      {π' : ColoredPartition // π' ∈ admissiblePartitions (k₀, m, k₁ - m)} where
  toFun π := ⟨mpShiftDown π.1, mpShiftDown_mem_admissiblePartitions hm π.2.1 π.2.2⟩
  invFun π' := ⟨mpCons m π'.1, mpCons_mem_mpAdmissible hm π'.2, mpC_mpCons_zero m π'.1⟩
  left_inv π := Subtype.ext (by
    rcases π with ⟨π, hadm, hc⟩
    change mpCons m (mpShiftDown π) = π
    have h0 := mpAdmissible_init hadm
    rw [← hc]
    exact mpCons_mpShiftDown ⟨h0.1, h0.2.1⟩)
  right_inv π' := Subtype.ext (mpShiftDown_mpCons m π'.1)

@[simp]
lemma mpC0DecompositionEquiv_apply (k₀ k₁ m : ℕ) (hm : m ≤ k₁)
    (π : {π : MPPartition // π ∈ mpAdmissible k₀ k₁ ∧ mpC π 0 = m}) :
    (mpC0DecompositionEquiv k₀ k₁ m hm π : ColoredPartition) = mpShiftDown π.1 :=
  rfl

@[simp]
lemma mpC0DecompositionEquiv_symm_apply (k₀ k₁ m : ℕ) (hm : m ≤ k₁)
    (π' : {π' : ColoredPartition // π' ∈ admissiblePartitions (k₀, m, k₁ - m)}) :
    ((mpC0DecompositionEquiv k₀ k₁ m hm).symm π' : MPPartition) = mpCons m π'.1 :=
  rfl

/-! ### Multigraded Meurman--Primc character and character identity -/

/-- For every `(k₀, k₁, d)`, there are only finitely many triples in
$\widetilde{\mathcal{B}}_{(\bar{k}_0, \bar{k}_1)}$ of degree `d`. -/
theorem finite_mpAdmissible_deg_eq (k₀ k₁ d : ℕ) :
    {π ∈ mpAdmissible k₀ k₁ | mpDeg π = d}.Finite := by
  let S : Finset MPPartition :=
    (Finset.range (k₁ + 1) ×ˢ degFiber d).image fun p ↦ mpCons p.1 p.2
  refine S.finite_toSet.subset fun π ⟨hadm, hdeg⟩ ↦ ?_
  have hinit := mpAdmissible_init hadm
  refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(mpC π 0, mpShiftDown π), ?_, ?_⟩)
  · refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hinit.2.2.1), ?_⟩
    rw [mem_degFiber, ← mpDeg_mpCons (mpC π 0) (mpShiftDown π),
      mpCons_mpShiftDown ⟨hinit.1, hinit.2.1⟩, hdeg]
  · exact mpCons_mpShiftDown ⟨hinit.1, hinit.2.1⟩

/-- The finite set of all triples in $\widetilde{\mathcal{B}}_{(\bar{k}_0, \bar{k}_1)}$ of degree
`d`. -/
@[expose] noncomputable def mpDegFiber (k₀ k₁ d : ℕ) : Finset MPPartition :=
  (finite_mpAdmissible_deg_eq k₀ k₁ d).toFinset

/-- Definitional unfolding of `mpDegFiber`. -/
lemma mpDegFiber_def (k₀ k₁ d : ℕ) :
    mpDegFiber k₀ k₁ d = (finite_mpAdmissible_deg_eq k₀ k₁ d).toFinset := rfl

@[simp, grind =]
lemma mem_mpDegFiber {k₀ k₁ d : ℕ} {π : MPPartition} :
    π ∈ mpDegFiber k₀ k₁ d ↔ π ∈ mpAdmissible k₀ k₁ ∧ mpDeg π = d :=
  Set.Finite.mem_toFinset (finite_mpAdmissible_deg_eq k₀ k₁ d)

/-- The exponent vector `(mpColorCount π .two, mpColorCount π .zero, mpColorCount π .negTwo)`
of `π` as an element of `Fin 3 →₀ ℕ`. -/
@[expose] noncomputable def mpColorExponents (π : MPPartition) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ mpColorCount π (colorFin.symm i)

/-- Definitional unfolding of `mpColorExponents`. -/
lemma mpColorExponents_def (π : MPPartition) :
    mpColorExponents π =
      Finsupp.equivFunOnFinite.symm fun i ↦ mpColorCount π (colorFin.symm i) :=
  rfl

@[simp, grind =]
lemma mpColorExponents_apply_zero (π : MPPartition) :
    mpColorExponents π 0 = mpColorCount π .two :=
  rfl

@[simp, grind =]
lemma mpColorExponents_apply_one (π : MPPartition) :
    mpColorExponents π 1 = mpColorCount π .zero :=
  rfl

@[simp, grind =]
lemma mpColorExponents_apply_two (π : MPPartition) :
    mpColorExponents π 2 = mpColorCount π .negTwo :=
  rfl

@[simp, grind =]
lemma mpColorExponents_zero : mpColorExponents 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- The monomial $z_1^{|\pi|_2} z_2^{|\pi|_0} z_3^{|\pi|_{\underline{2}}}$ associated to `π`. -/
@[expose] noncomputable def mpPartitionMonomial (π : MPPartition) : MvPolynomial (Fin 3) ℤ :=
  MvPolynomial.monomial (mpColorExponents π) 1

/-- Definitional unfolding of `mpPartitionMonomial`. -/
lemma mpPartitionMonomial_def (π : MPPartition) :
    mpPartitionMonomial π = MvPolynomial.monomial (mpColorExponents π) 1 := rfl

@[simp, grind =]
lemma mpPartitionMonomial_zero : mpPartitionMonomial 0 = 1 := by
  rw [mpPartitionMonomial_def, mpColorExponents_zero, MvPolynomial.one_def]

/-- Expanding `mpPartitionMonomial π` as a product of powers of `zVar 0`, `zVar 1`, `zVar 2`. -/
theorem mpPartitionMonomial_eq (π : MPPartition) :
    mpPartitionMonomial π =
      zVar 0 ^ mpColorCount π .two * zVar 1 ^ mpColorCount π .zero *
        zVar 2 ^ mpColorCount π .negTwo := by
  rw [mpPartitionMonomial_def, MvPolynomial.monomial_eq, map_one, one_mul,
    (mpColorExponents π).prod_fintype _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
  simp [zVar_def]

/-- Prepending `m` at color $\underline{2}$ and index $0$ multiplies the monomial by
$z_3^m$. -/
@[simp, grind =]
theorem mpPartitionMonomial_mpCons (m : ℕ) (π' : ColoredPartition) :
    mpPartitionMonomial (mpCons m π') = zVar 2 ^ m * partitionMonomial π' := by
  rw [mpPartitionMonomial_eq, partitionMonomial_eq, mpColorCount_mpCons_two,
    mpColorCount_mpCons_zero, mpColorCount_mpCons_negTwo, pow_add]
  ring

/-- The multigraded Meurman--Primc formal character
$\widetilde{\chi}_{(\bar{k}_0, \bar{k}_1)}(\mathbf{z}, q)$ of the standard $A_1^{(1)}$-module
$L(\bar{k}_0 \Lambda_0 + \bar{k}_1 \Lambda_1)$. -/
@[expose] noncomputable def mpCharSeries (k₀ k₁ : ℕ) :
    PowerSeries (MvPolynomial (Fin 3) ℤ) :=
  PowerSeries.mk fun d ↦ ∑ π ∈ mpDegFiber k₀ k₁ d, mpPartitionMonomial π

/-- Definitional unfolding of `mpCharSeries`. -/
lemma mpCharSeries_def (k₀ k₁ : ℕ) :
    mpCharSeries k₀ k₁ =
      PowerSeries.mk fun d ↦ ∑ π ∈ mpDegFiber k₀ k₁ d, mpPartitionMonomial π :=
  rfl

/-- Coefficient of $q^d$ in `mpCharSeries k₀ k₁`. -/
@[simp, grind =]
theorem coeff_mpCharSeries (k₀ k₁ d : ℕ) :
    PowerSeries.coeff d (mpCharSeries k₀ k₁) =
      ∑ π ∈ mpDegFiber k₀ k₁ d, mpPartitionMonomial π := by
  rw [mpCharSeries_def, PowerSeries.coeff_mk]

/-- Decomposition of the multigraded Meurman--Primc character into $B_2^{(1)}$ formal characters:
$\widetilde{\chi}_{(\bar{k}_0, \bar{k}_1)}(\mathbf{z}, q) =
\sum_{m=0}^{\bar{k}_1} z_3^m \chi_{(\bar{k}_0, m, \bar{k}_1 - m)}(\mathbf{z}, q)$. -/
theorem mpCharSeries_eq_sum (k₀ k₁ : ℕ) :
    mpCharSeries k₀ k₁ =
      ∑ m ∈ Finset.range (k₁ + 1),
        PowerSeries.C (zVar 2 ^ m) * charSeries (k₀, m, k₁ - m) := by
  classical
  refine PowerSeries.ext fun d ↦ ?_
  rw [coeff_mpCharSeries, map_sum]
  simp_rw [PowerSeries.coeff_C_mul, charSeries_def, coeff_partitionGeneratingSeries,
    Finset.mul_sum]
  have hfib :
      ∑ π ∈ mpDegFiber k₀ k₁ d, mpPartitionMonomial π =
        ∑ m ∈ Finset.range (k₁ + 1),
          ∑ π ∈ mpDegFiber k₀ k₁ d with mpC π 0 = m, mpPartitionMonomial π := by
    refine (Finset.sum_fiberwise_of_maps_to (s := mpDegFiber k₀ k₁ d)
      (t := Finset.range (k₁ + 1)) (g := fun π ↦ mpC π 0) ?_ mpPartitionMonomial).symm
    intro π hπ
    rw [mem_mpDegFiber] at hπ
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (mpAdmissible_init hπ.1).2.2.1)
  rw [hfib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmle : m ≤ k₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  refine Finset.sum_bij' (fun π _ ↦ mpShiftDown π) (fun π' _ ↦ mpCons m π') ?_ ?_ ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.mem_filter, mem_mpDegFiber] at hπ
    simp only [Finset.mem_filter, mem_degFiber]
    have hinit := mpAdmissible_init hπ.1.1
    refine ⟨?_, mpShiftDown_mem_admissiblePartitions hmle hπ.1.1 hπ.2⟩
    rw [← mpDeg_mpCons (mpC π 0) (mpShiftDown π), mpCons_mpShiftDown ⟨hinit.1, hinit.2.1⟩,
      hπ.1.2]
  · intro π' hπ'
    simp only [Finset.mem_filter, mem_degFiber] at hπ'
    simp only [Finset.mem_filter, mem_mpDegFiber]
    exact ⟨⟨mpCons_mem_mpAdmissible hmle hπ'.2, by rw [mpDeg_mpCons, hπ'.1]⟩,
      mpC_mpCons_zero m π'⟩
  · intro π hπ
    simp only [Finset.mem_filter, mem_mpDegFiber] at hπ
    have hinit := mpAdmissible_init hπ.1.1
    rw [← hπ.2]
    exact mpCons_mpShiftDown ⟨hinit.1, hinit.2.1⟩
  · intro π' _
    exact mpShiftDown_mpCons m π'
  · intro π hπ
    simp only [Finset.mem_filter, mem_mpDegFiber] at hπ
    have hinit := mpAdmissible_init hπ.1.1
    conv_lhs => rw [← mpCons_mpShiftDown ⟨hinit.1, hinit.2.1⟩, hπ.2]
    exact mpPartitionMonomial_mpCons m (mpShiftDown π)

end Papers.arxiv_2610_08251
