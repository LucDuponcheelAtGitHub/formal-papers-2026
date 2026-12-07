module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Miroslav Jerković, "Character recurrences and level one formulas for B₂⁽¹⁾", arXiv:2610.08251
(v1), https://arxiv.org/abs/2610.08251. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Combinatorial Bases and Formal Characters for $B_2^{(1)}$

This module defines the combinatorial objects, admissibility conditions, formal character power
series, and variable-shift endomorphisms used in the study of recurrence relations for formal
characters of Feigin--Stoyanovsky type subspaces of standard $B_2^{(1)}$-modules:

1. **Colors and colored partitions**: the three-element color set `Color` ($2, 0, \underline{2}$)
   identified with `Fin 3` via `colorFin`, together with finitely supported colored partitions
   `ColoredPartition := (Color × ℕ+) →₀ ℕ`, part-multiplicity projections `partA`, `partB`,
   `partC`, degree-1 triple extraction `degOneTriple`, and shift/prepend maps `shiftDown` and
   `consTriple`.
2. **Color counts, degree, and finite degree fibers**: color multiplicities `colorCount`, total
   degree `deg`, finiteness `finite_deg_eq` of each constant-degree fiber, and the `Finset` fiber
   `degFiber d`.
3. **Admissible partitions**: `weightLevel`, the difference conditions `DifferenceCondition`, the
   initial conditions `InitialCondition`, and the admissible partition set
   `admissiblePartitions K`.
4. **Formal characters and variable shifts**: the generating series `partitionGeneratingSeries` and
   `charSeries` in `PowerSeries (MvPolynomial (Fin 3) ℤ)`, the $z_i \mapsto z_i q^{m_i}$ ring
   endomorphism `shiftZ` (and `shiftQ := shiftZ (fun _ ↦ 1)`), the $z$-monomial coefficient map
   `zCoeff`, and transport along shifted bijections `partitionGeneratingSeries_bijOn_shift`.

## Main declarations

- `Papers.arxiv_2610_08251.Color`, `Papers.arxiv_2610_08251.colorFin`: the three colors and
  equivalence with `Fin 3`.
- `Papers.arxiv_2610_08251.ColoredPartition`, `Papers.arxiv_2610_08251.partA`,
  `Papers.arxiv_2610_08251.partB`, `Papers.arxiv_2610_08251.partC`,
  `Papers.arxiv_2610_08251.degOneTriple`, `Papers.arxiv_2610_08251.shiftDown`,
  `Papers.arxiv_2610_08251.consTriple`: colored partitions and degree-1 shift/prepend
  operations.
- `Papers.arxiv_2610_08251.colorCount`, `Papers.arxiv_2610_08251.deg`,
  `Papers.arxiv_2610_08251.finite_deg_eq`, `Papers.arxiv_2610_08251.degFiber`: color
  multiplicities, total degree, and finite degree fibers.
- `Papers.arxiv_2610_08251.weightLevel`, `Papers.arxiv_2610_08251.DifferenceCondition`,
  `Papers.arxiv_2610_08251.InitialCondition`, `Papers.arxiv_2610_08251.admissiblePartitions`:
  admissibility predicates and admissible partition sets $\Pi_K$.
- `Papers.arxiv_2610_08251.zVar`, `Papers.arxiv_2610_08251.colorExponents`,
  `Papers.arxiv_2610_08251.partitionMonomial`,
  `Papers.arxiv_2610_08251.partitionGeneratingSeries`, `Papers.arxiv_2610_08251.charSeries`:
  formal character series.
- `Papers.arxiv_2610_08251.shiftZ`, `Papers.arxiv_2610_08251.shiftQ`,
  `Papers.arxiv_2610_08251.zCoeff`,
  `Papers.arxiv_2610_08251.partitionGeneratingSeries_bijOn_shift`: variable-shift ring
  homomorphisms, $z$-coefficient maps, and bijection transport.

## Source correspondence

- `Character_recurrences_and_level_one_formulas_for_B2.tex`
  (`arXiv:2610.08251v1`):
  - Section 2 (`Character_recurrences_and_level_one_formulas_for_B2.tex:108-222`): `Color`,
    `ColoredPartition`, `partA`, `partB`, `partC`, `DifferenceCondition`, `InitialCondition`,
    `admissiblePartitions`, `colorCount`, `deg`, `charSeries`.
  - Section 4.2 (`Character_recurrences_and_level_one_formulas_for_B2.tex:551-602`):
    `finite_deg_eq`, `degFiber`, `shiftZ`, `shiftQ`, `zCoeff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_08251

/-! ### Colors -/

/-- The three colors $2, 0, \underline{2}$ parametrizing the degree-$-1$ root vectors of
$B_2^{(1)}$, represented by `two`, `zero`, and `negTwo`. -/
inductive Color : Type
  | two
  | zero
  | negTwo
  deriving DecidableEq, Repr

/-- Finite enumeration of the three elements of `Color`. -/
instance instFintypeColor : Fintype Color where
  elems := {.two, .zero, .negTwo}
  complete γ := by cases γ <;> decide

/-- Equivalence identifying `Color` with `Fin 3` via `.two ↔ 0`, `.zero ↔ 1`, `.negTwo ↔ 2`. -/
@[expose] def colorFin : Color ≃ Fin 3 where
  toFun
    | .two => 0
    | .zero => 1
    | .negTwo => 2
  invFun
    | ⟨0, _⟩ => .two
    | ⟨1, _⟩ => .zero
    | ⟨2, _⟩ => .negTwo
  left_inv γ := by cases γ <;> rfl
  right_inv i := by fin_cases i <;> rfl

@[simp, grind =]
lemma colorFin_two : colorFin .two = 0 := rfl

@[simp, grind =]
lemma colorFin_zero : colorFin .zero = 1 := rfl

@[simp, grind =]
lemma colorFin_negTwo : colorFin .negTwo = 2 := rfl

@[simp, grind =]
lemma colorFin_symm_zero : colorFin.symm 0 = .two := rfl

@[simp, grind =]
lemma colorFin_symm_one : colorFin.symm 1 = .zero := rfl

@[simp, grind =]
lemma colorFin_symm_two : colorFin.symm 2 = .negTwo := rfl

/-- Expanding a sum over `Color` into its three components `.two`, `.zero`, and `.negTwo`. -/
lemma sum_color {M : Type*} [AddCommMonoid M] (f : Color → M) :
    ∑ γ : Color, f γ = f .two + f .zero + f .negTwo := by
  have heq := Fintype.sum_equiv colorFin f (fun i ↦ f (colorFin.symm i)) (fun γ ↦ by simp)
  rw [heq, Fin.sum_univ_three]
  simp

/-! ### Colored partitions and degree-1 shift/prepend operations -/

/-- Colored partitions of finite support on $\{x_\gamma(-j) \mid \gamma \in \Gamma,\, j \ge 1\}$. -/
abbrev ColoredPartition : Type := (Color × ℕ+) →₀ ℕ

/-- Multiplicity $a_j = \pi(x_2(-j))$ of color $2$ at degree $-j$. -/
@[expose] def partA (π : ColoredPartition) (j : ℕ+) : ℕ := π (.two, j)

/-- Multiplicity $b_j = \pi(x_0(-j))$ of color $0$ at degree $-j$. -/
@[expose] def partB (π : ColoredPartition) (j : ℕ+) : ℕ := π (.zero, j)

/-- Multiplicity $c_j = \pi(x_{\underline{2}}(-j))$ of color $\underline{2}$ at degree $-j$. -/
@[expose] def partC (π : ColoredPartition) (j : ℕ+) : ℕ := π (.negTwo, j)

/-- The degree-$-1$ multiplicity triple $(a_1, b_1, c_1)$ of `π`. -/
@[expose] def degOneTriple (π : ColoredPartition) : ℕ × ℕ × ℕ :=
  (partA π 1, partB π 1, partC π 1)

/-- Definitional unfolding of `partA`. -/
lemma partA_def (π : ColoredPartition) (j : ℕ+) : partA π j = π (.two, j) := rfl

/-- Definitional unfolding of `partB`. -/
lemma partB_def (π : ColoredPartition) (j : ℕ+) : partB π j = π (.zero, j) := rfl

/-- Definitional unfolding of `partC`. -/
lemma partC_def (π : ColoredPartition) (j : ℕ+) : partC π j = π (.negTwo, j) := rfl

/-- Definitional unfolding of `degOneTriple`. -/
lemma degOneTriple_def (π : ColoredPartition) :
    degOneTriple π = (partA π 1, partB π 1, partC π 1) := rfl

@[simp, grind =]
lemma partA_zero (j : ℕ+) : partA 0 j = 0 := rfl

@[simp, grind =]
lemma partB_zero (j : ℕ+) : partB 0 j = 0 := rfl

@[simp, grind =]
lemma partC_zero (j : ℕ+) : partC 0 j = 0 := rfl

@[simp, grind =]
lemma degOneTriple_zero : degOneTriple 0 = (0, 0, 0) := rfl

/-- Extensionality for `ColoredPartition` in terms of the three part sequences `partA`, `partB`,
and `partC`. -/
lemma coloredPartition_ext_parts {π₁ π₂ : ColoredPartition}
    (hA : ∀ j, partA π₁ j = partA π₂ j)
    (hB : ∀ j, partB π₁ j = partB π₂ j)
    (hC : ∀ j, partC π₁ j = partC π₂ j) : π₁ = π₂ := by
  ext ⟨γ, j⟩
  cases γ
  · exact hA j
  · exact hB j
  · exact hC j

/-- Injectivity of `Prod.map id (· + 1)` on `Color × ℕ+`. -/
lemma prod_map_id_add_one_injective :
    Function.Injective (Prod.map (id : Color → Color) (· + 1 : ℕ+ → ℕ+)) := by
  rintro ⟨γ₁, j₁⟩ ⟨γ₂, j₂⟩ h
  simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at h
  exact Prod.ext h.1 (add_right_cancel h.2)

private lemma one_notMem_range_shift (γ : Color) :
    (γ, (1 : ℕ+)) ∉
      Set.range (⟨Prod.map id (· + 1), prod_map_id_add_one_injective⟩ :
        (Color × ℕ+) ↪ (Color × ℕ+)) := by
  rintro ⟨⟨_, j'⟩, h⟩
  have h2 : ((j' + 1 : ℕ+) : ℕ) = ((1 : ℕ+) : ℕ) :=
    congrArg (fun p : Color × ℕ+ ↦ (p.2 : ℕ)) h
  have hj' : 0 < (j' : ℕ) := j'.2
  simp only [PNat.add_coe, PNat.one_coe] at h2
  omega

/-- Delete the degree-$-1$ triple and shift all higher parts down by $1$:
`j ↦ π (·, j + 1)`. -/
@[expose] noncomputable def shiftDown (π : ColoredPartition) : ColoredPartition :=
  Finsupp.comapDomain (Prod.map id (· + 1)) π prod_map_id_add_one_injective.injOn

/-- Definitional unfolding of `shiftDown`. -/
lemma shiftDown_def (π : ColoredPartition) (h := prod_map_id_add_one_injective.injOn) :
    shiftDown π = Finsupp.comapDomain (Prod.map id (· + 1)) π h :=
  rfl

@[simp, grind =]
lemma shiftDown_apply (π : ColoredPartition) (γ : Color) (j : ℕ+) :
    shiftDown π (γ, j) = π (γ, j + 1) :=
  rfl

@[simp, grind =]
lemma shiftDown_zero : shiftDown 0 = 0 := by
  ext ⟨γ, j⟩
  rfl

/-- Prepend a degree-$-1$ triple `t = (a₁, b₁, c₁)` at `j = 1` and shift `π'` up to `j + 1`. -/
@[expose] noncomputable def consTriple (t : ℕ × ℕ × ℕ) (π' : ColoredPartition) :
    ColoredPartition :=
  Finsupp.single (.two, 1) t.1 +
    Finsupp.single (.zero, 1) t.2.1 +
    Finsupp.single (.negTwo, 1) t.2.2 +
    Finsupp.embDomain ⟨Prod.map id (· + 1), prod_map_id_add_one_injective⟩ π'

/-- Definitional unfolding of `consTriple`. -/
lemma consTriple_def (t : ℕ × ℕ × ℕ) (π' : ColoredPartition) :
    consTriple t π' =
      Finsupp.single (.two, 1) t.1 +
        Finsupp.single (.zero, 1) t.2.1 +
        Finsupp.single (.negTwo, 1) t.2.2 +
        Finsupp.embDomain ⟨Prod.map id (· + 1), prod_map_id_add_one_injective⟩ π' :=
  rfl

@[simp, grind =]
lemma consTriple_apply_one (t : ℕ × ℕ × ℕ) (π' : ColoredPartition) (γ : Color) :
    consTriple t π' (γ, 1) =
      match γ with | .two => t.1 | .zero => t.2.1 | .negTwo => t.2.2 := by
  rw [consTriple_def]
  simp only [Finsupp.add_apply,
    Finsupp.embDomain_of_notMem_range _ _ _ (one_notMem_range_shift γ), add_zero]
  cases γ <;> simp

@[simp, grind =]
lemma consTriple_apply_succ (t : ℕ × ℕ × ℕ) (π' : ColoredPartition) (γ : Color) (j : ℕ+) :
    consTriple t π' (γ, j + 1) = π' (γ, j) := by
  have hne : (1 : ℕ+) ≠ j + 1 := by
    intro h
    have hval : ((1 : ℕ+) : ℕ) = ((j + 1 : ℕ+) : ℕ) := congrArg (fun x : ℕ+ ↦ (x : ℕ)) h
    have hj : 0 < (j : ℕ) := j.2
    simp only [PNat.add_coe, PNat.one_coe] at hval
    omega
  rw [consTriple_def]
  simp only [Finsupp.add_apply, Finsupp.single_apply, Prod.mk.injEq, hne, and_false,
    ↓reduceIte, zero_add]
  exact Finsupp.embDomain_apply_self ⟨Prod.map id (· + 1), prod_map_id_add_one_injective⟩ π' (γ, j)

@[simp, grind =]
lemma partA_shiftDown (π : ColoredPartition) (j : ℕ+) :
    partA (shiftDown π) j = partA π (j + 1) :=
  rfl

@[simp, grind =]
lemma partB_shiftDown (π : ColoredPartition) (j : ℕ+) :
    partB (shiftDown π) j = partB π (j + 1) :=
  rfl

@[simp, grind =]
lemma partC_shiftDown (π : ColoredPartition) (j : ℕ+) :
    partC (shiftDown π) j = partC π (j + 1) :=
  rfl

@[simp, grind =]
lemma partA_consTriple_one (t : ℕ × ℕ × ℕ) (π' : ColoredPartition) :
    partA (consTriple t π') 1 = t.1 :=
  consTriple_apply_one t π' .two

@[simp, grind =]
lemma partB_consTriple_one (t : ℕ × ℕ × ℕ) (π' : ColoredPartition) :
    partB (consTriple t π') 1 = t.2.1 :=
  consTriple_apply_one t π' .zero

@[simp, grind =]
lemma partC_consTriple_one (t : ℕ × ℕ × ℕ) (π' : ColoredPartition) :
    partC (consTriple t π') 1 = t.2.2 :=
  consTriple_apply_one t π' .negTwo

@[simp, grind =]
lemma partA_consTriple_succ (t : ℕ × ℕ × ℕ) (π' : ColoredPartition) (j : ℕ+) :
    partA (consTriple t π') (j + 1) = partA π' j :=
  consTriple_apply_succ t π' .two j

@[simp, grind =]
lemma partB_consTriple_succ (t : ℕ × ℕ × ℕ) (π' : ColoredPartition) (j : ℕ+) :
    partB (consTriple t π') (j + 1) = partB π' j :=
  consTriple_apply_succ t π' .zero j

@[simp, grind =]
lemma partC_consTriple_succ (t : ℕ × ℕ × ℕ) (π' : ColoredPartition) (j : ℕ+) :
    partC (consTriple t π') (j + 1) = partC π' j :=
  consTriple_apply_succ t π' .negTwo j

@[simp, grind =]
lemma degOneTriple_consTriple (t : ℕ × ℕ × ℕ) (π' : ColoredPartition) :
    degOneTriple (consTriple t π') = t := by
  simp [degOneTriple_def]

@[simp, grind =]
lemma shiftDown_consTriple (t : ℕ × ℕ × ℕ) (π' : ColoredPartition) :
    shiftDown (consTriple t π') = π' := by
  ext ⟨γ, j⟩
  simp

@[simp, grind =]
lemma consTriple_degOneTriple_shiftDown (π : ColoredPartition) :
    consTriple (degOneTriple π) (shiftDown π) = π := by
  refine coloredPartition_ext_parts ?_ ?_ ?_ <;>
  · intro j
    induction j using PNat.recOn with
    | one => simp [degOneTriple_def]
    | succ j _ => simp

@[simp, grind =]
lemma consTriple_zero_zero : consTriple (0, 0, 0) 0 = 0 := by
  simp [consTriple_def]

lemma consTriple_eq_iff (t₁ t₂ : ℕ × ℕ × ℕ) (π₁ π₂ : ColoredPartition) :
    consTriple t₁ π₁ = consTriple t₂ π₂ ↔ t₁ = t₂ ∧ π₁ = π₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨ht, hπ⟩ ↦ ?_⟩
  · have h1 := congrArg degOneTriple h
    rwa [degOneTriple_consTriple, degOneTriple_consTriple] at h1
  · have h2 := congrArg shiftDown h
    rwa [shiftDown_consTriple, shiftDown_consTriple] at h2
  · rw [ht, hπ]

/-! ### Color counts, degree, and finite degree fibers -/

/-- Total multiplicity $|\pi|_\gamma = \sum_{j \ge 1} \pi(x_\gamma(-j))$ of color $\gamma$ in
`π`. -/
@[expose] def colorCount (π : ColoredPartition) (γ : Color) : ℕ :=
  ∑ p ∈ π.support with p.1 = γ, π p

/-- Definitional unfolding of `colorCount`. -/
lemma colorCount_def (π : ColoredPartition) (γ : Color) :
    colorCount π γ = ∑ p ∈ π.support with p.1 = γ, π p := rfl

private lemma colorCount_eq_finsupp_sum (π : ColoredPartition) (γ : Color) :
    colorCount π γ = π.sum (fun p n ↦ if p.1 = γ then n else 0) := by
  rw [colorCount, Finsupp.sum, Finset.sum_filter]

/-- `colorCount π γ` agrees with the finitely supported sum $\sum_{j \ge 1} \pi(\gamma, j)$. -/
theorem colorCount_eq_finsum (π : ColoredPartition) (γ : Color) :
    colorCount π γ = ∑ᶠ j : ℕ+, π (γ, j) := by
  let S : Finset ℕ+ := (π.support.filter (fun p ↦ p.1 = γ)).image Prod.snd
  have hsupp : Function.support (fun j : ℕ+ ↦ π (γ, j)) ⊆ S := by
    intro j hj
    simp only [Function.mem_support, ne_eq] at hj
    exact Finset.mem_image.mpr ⟨(γ, j), Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hj, rfl⟩,
      rfl⟩
  rw [finsum_eq_sum_of_support_subset _ hsupp, colorCount]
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
lemma colorCount_zero (γ : Color) : colorCount 0 γ = 0 := by
  simp [colorCount]

lemma colorCount_add (π₁ π₂ : ColoredPartition) (γ : Color) :
    colorCount (π₁ + π₂) γ = colorCount π₁ γ + colorCount π₂ γ := by
  simp only [colorCount_eq_finsupp_sum]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> rfl)

lemma colorCount_single (γ γ' : Color) (j : ℕ+) (n : ℕ) :
    colorCount (Finsupp.single (γ, j) n) γ' = if γ = γ' then n else 0 := by
  rw [colorCount_eq_finsupp_sum, Finsupp.sum_single_index (by simp)]

private lemma colorCount_embDomain_shift (π' : ColoredPartition) (γ : Color) :
    colorCount
      (Finsupp.embDomain ⟨Prod.map id (· + 1), prod_map_id_add_one_injective⟩ π') γ =
      colorCount π' γ := by
  rw [colorCount_eq_finsupp_sum, colorCount_eq_finsupp_sum, Finsupp.sum_embDomain]
  rfl

/-- Color multiplicity of `consTriple (a, b, c) π'` decomposes into the degree-1 contribution and
`colorCount π'`. -/
theorem colorCount_consTriple (a b c : ℕ) (π' : ColoredPartition) (γ : Color) :
    colorCount (consTriple (a, b, c) π') γ =
      (match γ with | .two => a | .zero => b | .negTwo => c) + colorCount π' γ := by
  rw [consTriple_def]
  simp only [colorCount_add, colorCount_single, colorCount_embDomain_shift]
  cases γ <;> simp

@[simp, grind =]
lemma colorCount_consTriple_two (t : ℕ × ℕ × ℕ) (π' : ColoredPartition) :
    colorCount (consTriple t π') .two = t.1 + colorCount π' .two :=
  colorCount_consTriple t.1 t.2.1 t.2.2 π' .two

@[simp, grind =]
lemma colorCount_consTriple_zero (t : ℕ × ℕ × ℕ) (π' : ColoredPartition) :
    colorCount (consTriple t π') .zero = t.2.1 + colorCount π' .zero :=
  colorCount_consTriple t.1 t.2.1 t.2.2 π' .zero

@[simp, grind =]
lemma colorCount_consTriple_negTwo (t : ℕ × ℕ × ℕ) (π' : ColoredPartition) :
    colorCount (consTriple t π') .negTwo = t.2.2 + colorCount π' .negTwo :=
  colorCount_consTriple t.1 t.2.1 t.2.2 π' .negTwo

/-- Shifting `π` down reduces the `γ`-multiplicity by `π (γ, 1)`. -/
theorem colorCount_shiftDown (π : ColoredPartition) (γ : Color) :
    colorCount (shiftDown π) γ + π (γ, 1) = colorCount π γ := by
  conv_rhs => rw [← consTriple_degOneTriple_shiftDown π]
  cases γ <;> simp [degOneTriple_def, partA_def, partB_def, partC_def, add_comm]

lemma colorCount_eq_zero_iff {π : ColoredPartition} :
    colorCount π .two = 0 ∧ colorCount π .zero = 0 ∧ colorCount π .negTwo = 0 ↔ π = 0 := by
  constructor
  · intro ⟨hA, hB, hC⟩
    ext ⟨γ, j⟩
    have hmem : ∀ γ₀, colorCount π γ₀ = 0 → ∀ j₀, π (γ₀, j₀) = 0 := by
      intro γ₀ hcnt j₀
      by_contra hne
      have hpos : 0 < ∑ p ∈ π.support with p.1 = γ₀, π p :=
        Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
          ⟨(γ₀, j₀), Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne, rfl⟩,
            Nat.pos_of_ne_zero hne⟩
      rw [← colorCount_def, hcnt] at hpos
      exact Nat.lt_irrefl 0 hpos
    cases γ
    · exact hmem .two hA j
    · exact hmem .zero hB j
    · exact hmem .negTwo hC j
  · rintro rfl
    simp

/-- Total degree $\deg(\pi) = \sum_{\gamma \in \Gamma} \sum_{j \ge 1} j\,\pi(x_\gamma(-j))$. -/
@[expose] def deg (π : ColoredPartition) : ℕ :=
  ∑ p ∈ π.support, (p.2 : ℕ) * π p

/-- Definitional unfolding of `deg`. -/
lemma deg_def (π : ColoredPartition) : deg π = ∑ p ∈ π.support, (p.2 : ℕ) * π p := rfl

private lemma deg_eq_finsupp_sum (π : ColoredPartition) :
    deg π = π.sum (fun p n ↦ (p.2 : ℕ) * n) := rfl

/-- `deg π` agrees with $\sum_{\gamma \in \Gamma} \sum_{j \ge 1} j\,\pi(\gamma, j)$. -/
theorem deg_eq_finsum (π : ColoredPartition) :
    deg π = ∑ γ : Color, ∑ᶠ j : ℕ+, (j : ℕ) * π (γ, j) := by
  let S : Finset ℕ+ := π.support.image Prod.snd
  have hsub : π.support ⊆ Finset.univ ×ˢ S := by
    intro ⟨γ, j⟩ hp
    exact Finset.mem_product.mpr ⟨Finset.mem_univ γ, Finset.mem_image.mpr ⟨(γ, j), hp, rfl⟩⟩
  have hdeg : deg π = ∑ γ : Color, ∑ j ∈ S, (j : ℕ) * π (γ, j) := by
    rw [deg, Finset.sum_subset hsub]
    · rw [Finset.sum_product]
    · intro ⟨γ, j⟩ _ hnot
      rw [Finsupp.notMem_support_iff.mp hnot, mul_zero]
  rw [hdeg]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hsupp : Function.support (fun j : ℕ+ ↦ (j : ℕ) * π (γ, j)) ⊆ S := by
    intro j hj
    simp only [Function.mem_support, ne_eq, mul_eq_zero, PNat.ne_zero, false_or] at hj
    exact Finset.mem_image.mpr ⟨(γ, j), Finsupp.mem_support_iff.mpr hj, rfl⟩
  exact (finsum_eq_sum_of_support_subset _ hsupp).symm

@[simp, grind =]
lemma deg_zero : deg 0 = 0 := by
  simp [deg]

lemma deg_add (π₁ π₂ : ColoredPartition) : deg (π₁ + π₂) = deg π₁ + deg π₂ := by
  simp only [deg_eq_finsupp_sum]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ mul_add _ _ _)

lemma deg_single (γ : Color) (j : ℕ+) (n : ℕ) :
    deg (Finsupp.single (γ, j) n) = (j : ℕ) * n := by
  rw [deg_eq_finsupp_sum, Finsupp.sum_single_index (by simp)]

@[simp, grind =]
theorem deg_eq_zero_iff {π : ColoredPartition} : deg π = 0 ↔ π = 0 := by
  constructor
  · intro h
    rw [deg, Finset.sum_eq_zero_iff] at h
    ext p
    by_contra hp
    have hmul := h p (Finsupp.mem_support_iff.mpr hp)
    rcases mul_eq_zero.mp hmul with hj | hv
    · exact PNat.ne_zero p.2 hj
    · exact hp hv
  · rintro rfl
    exact deg_zero

private lemma sum_parts_eq_sum_colorCount (π' : ColoredPartition) :
    ∑ p ∈ π'.support, π' p =
      colorCount π' .two + colorCount π' .zero + colorCount π' .negTwo := by
  rw [← sum_color (colorCount π')]
  simp_rw [colorCount, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [sum_color]
  cases h : p.1 <;> simp

private lemma deg_embDomain_shift (π' : ColoredPartition) :
    deg (Finsupp.embDomain ⟨Prod.map id (· + 1), prod_map_id_add_one_injective⟩ π') =
      deg π' + colorCount π' .two + colorCount π' .zero + colorCount π' .negTwo := by
  rw [deg_eq_finsupp_sum, Finsupp.sum_embDomain]
  have hshift :
      (π'.sum fun p n ↦ (((Prod.map id (· + 1) p).2 : ℕ+) : ℕ) * n) =
        π'.sum fun p n ↦ (p.2 : ℕ) * n + n := by
    refine Finsupp.sum_congr fun p _ ↦ ?_
    simp [add_mul, one_mul]
  change (π'.sum fun p n ↦ (((Prod.map id (· + 1) p).2 : ℕ+) : ℕ) * n) = _
  rw [hshift, Finsupp.sum_add, ← deg_eq_finsupp_sum]
  have hsum : (π'.sum fun _ n ↦ n) = ∑ p ∈ π'.support, π' p := rfl
  rw [hsum, sum_parts_eq_sum_colorCount]
  omega

/-- Degree formula for `consTriple (a, b, c) π'`. -/
theorem deg_consTriple (a b c : ℕ) (π' : ColoredPartition) :
    deg (consTriple (a, b, c) π') =
      (a + b + c) + deg π' + colorCount π' .two + colorCount π' .zero + colorCount π' .negTwo := by
  rw [consTriple_def]
  simp only [deg_add, deg_single, PNat.one_coe, one_mul, deg_embDomain_shift]
  omega

/-- Each color multiplicity is bounded above by the total degree. -/
theorem colorCount_le_deg (π : ColoredPartition) (γ : Color) :
    colorCount π γ ≤ deg π := by
  rw [colorCount, Finset.sum_filter, deg]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  split_ifs
  · exact Nat.le_mul_of_pos_left (π p) p.2.2
  · exact Nat.zero_le _

/-- The total number of parts across all three colors is bounded above by the total degree. -/
theorem sum_colorCount_le_deg (π : ColoredPartition) :
    colorCount π .two + colorCount π .zero + colorCount π .negTwo ≤ deg π := by
  rw [← sum_parts_eq_sum_colorCount, deg]
  exact Finset.sum_le_sum fun p _ ↦ Nat.le_mul_of_pos_left (π p) p.2.2

private lemma single_part_mul_le_deg (π : ColoredPartition) (γ : Color) (j : ℕ+) :
    (j : ℕ) * π (γ, j) ≤ deg π := by
  by_cases h : (γ, j) ∈ π.support
  · exact Finset.single_le_sum (f := fun p ↦ (p.2 : ℕ) * π p) (fun _ _ ↦ Nat.zero_le _) h
  · rw [Finsupp.notMem_support_iff.mp h, mul_zero]
    exact Nat.zero_le _

/-- For every `d : ℕ`, there are only finitely many colored partitions of degree `d`. -/
theorem finite_deg_eq (d : ℕ) : {π : ColoredPartition | deg π = d}.Finite := by
  let encode : {π : ColoredPartition // deg π = d} → Color × Fin d → Fin (d + 1) :=
    fun π ⟨γ, i⟩ ↦ ⟨π.1 (γ, i.val.succPNat), by
      have h1 : 1 * π.1 (γ, i.val.succPNat) ≤ (i.val.succPNat : ℕ) * π.1 (γ, i.val.succPNat) :=
        Nat.mul_le_mul_right _ i.val.succPNat.2
      have h2 : (i.val.succPNat : ℕ) * π.1 (γ, i.val.succPNat) ≤ deg π.1 :=
        single_part_mul_le_deg π.1 γ i.val.succPNat
      have hdeg := π.2
      omega⟩
  have hinj : Function.Injective encode := by
    rintro ⟨π₁, hπ₁⟩ ⟨π₂, hπ₂⟩ heq
    ext ⟨γ, j⟩
    by_cases hj : (j : ℕ) ≤ d
    · have hpred : j.natPred < d := by
        have hpos : 0 < (j : ℕ) := j.2
        have hp : j.natPred + 1 = (j : ℕ) := j.natPred_add_one
        omega
      let i : Fin d := ⟨j.natPred, hpred⟩
      have hi : i.val.succPNat = j := by
        apply PNat.coe_inj.mp
        simp [i]
      have hcon := congrArg Fin.val (congrFun heq (γ, i))
      simpa [encode, hi] using hcon
    · have hgt : d < (j : ℕ) := Nat.lt_of_not_ge hj
      have hz₁ : π₁ (γ, j) = 0 := by
        have hm := single_part_mul_le_deg π₁ γ j
        rw [hπ₁] at hm
        by_contra hne
        have hle := Nat.le_mul_of_pos_right (j : ℕ) (Nat.pos_of_ne_zero hne)
        omega
      have hz₂ : π₂ (γ, j) = 0 := by
        have hm := single_part_mul_le_deg π₂ γ j
        rw [hπ₂] at hm
        by_contra hne
        have hle := Nat.le_mul_of_pos_right (j : ℕ) (Nat.pos_of_ne_zero hne)
        omega
      rw [hz₁, hz₂]
  have _ : Finite {π : ColoredPartition // deg π = d} := Finite.of_injective encode hinj
  exact Set.toFinite _

/-- The finite set of all colored partitions of degree `d`. -/
@[expose] noncomputable def degFiber (d : ℕ) : Finset ColoredPartition :=
  (finite_deg_eq d).toFinset

/-- Definitional unfolding of `degFiber`. -/
lemma degFiber_def (d : ℕ) : degFiber d = (finite_deg_eq d).toFinset := rfl

@[simp, grind =]
lemma mem_degFiber {d : ℕ} {π : ColoredPartition} : π ∈ degFiber d ↔ deg π = d :=
  Set.Finite.mem_toFinset (finite_deg_eq d)

@[simp]
lemma degFiber_zero : degFiber 0 = {0} := by
  ext π
  simp

/-! ### Difference conditions, initial conditions, and admissible partitions -/

/-- The level $k = k_0 + k_1 + k_2$ of a highest-weight coefficient triple $K = (k_0, k_1, k_2)$. -/
@[expose]
def weightLevel (K : ℕ × ℕ × ℕ) : ℕ := K.1 + K.2.1 + K.2.2

/-- Definitional unfolding of `weightLevel`. -/
lemma weightLevel_def (K : ℕ × ℕ × ℕ) : weightLevel K = K.1 + K.2.1 + K.2.2 := rfl

@[simp, grind =]
lemma weightLevel_mk (k₀ k₁ k₂ : ℕ) : weightLevel (k₀, k₁, k₂) = k₀ + k₁ + k₂ := rfl

/-- The level-`k` difference conditions on a colored partition `π`:
for all $j \ge 1$, $c_{j+1}+b_{j+1}+c_j \le k$, $b_{j+1}+a_{j+1}+c_j \le k$,
$a_{j+1}+c_j+b_j \le k$, and $a_{j+1}+b_j+a_j \le k$. -/
@[expose] def DifferenceCondition (k : ℕ) (π : ColoredPartition) : Prop :=
  ∀ j : ℕ+,
    partC π (j + 1) + partB π (j + 1) + partC π j ≤ k ∧
    partB π (j + 1) + partA π (j + 1) + partC π j ≤ k ∧
    partA π (j + 1) + partC π j + partB π j ≤ k ∧
    partA π (j + 1) + partB π j + partA π j ≤ k

/-- Definitional unfolding of `DifferenceCondition`. -/
lemma differenceCondition_def (k : ℕ) (π : ColoredPartition) :
    DifferenceCondition k π ↔
      ∀ j : ℕ+,
        partC π (j + 1) + partB π (j + 1) + partC π j ≤ k ∧
        partB π (j + 1) + partA π (j + 1) + partC π j ≤ k ∧
        partA π (j + 1) + partC π j + partB π j ≤ k ∧
        partA π (j + 1) + partB π j + partA π j ≤ k :=
  Iff.rfl

@[simp]
lemma differenceCondition_zero (k : ℕ) : DifferenceCondition k 0 := by
  intro j
  simp

/-- Shifting an admissible partition down preserves the difference conditions. -/
lemma differenceCondition_shiftDown {k : ℕ} {π : ColoredPartition}
    (h : DifferenceCondition k π) : DifferenceCondition k (shiftDown π) := by
  intro j
  simpa using h (j + 1)

/-- Difference conditions on `consTriple (a, b, c) π'` split into the $j = 1$ constraints
between `(a, b, c)` and `(partA π' 1, partB π' 1, partC π' 1)` together with
`DifferenceCondition k π'`. -/
lemma differenceCondition_consTriple_iff (k a b c : ℕ) (π' : ColoredPartition) :
    DifferenceCondition k (consTriple (a, b, c) π') ↔
      (partC π' 1 + partB π' 1 + c ≤ k ∧
       partB π' 1 + partA π' 1 + c ≤ k ∧
       partA π' 1 + c + b ≤ k ∧
       partA π' 1 + b + a ≤ k) ∧
      DifferenceCondition k π' := by
  constructor
  · intro h
    refine ⟨?_, fun j ↦ ?_⟩
    · simpa using h 1
    · simpa using h (j + 1)
  · rintro ⟨h1, hrest⟩ j
    induction j using PNat.recOn with
    | one => simpa using h1
    | succ j _ => simpa using hrest j

/-- The initial conditions for $K = (k_0, k_1, k_2)$
on a colored partition `π`: $a_1 \le k_0$, $b_1 + a_1 \le k_0 + k_2$, and
$c_1 + b_1 \le k_0 + k_2$. -/
@[expose] def InitialCondition (K : ℕ × ℕ × ℕ) (π : ColoredPartition) : Prop :=
  partA π 1 ≤ K.1 ∧
  partB π 1 + partA π 1 ≤ K.1 + K.2.2 ∧
  partC π 1 + partB π 1 ≤ K.1 + K.2.2

/-- Definitional unfolding of `InitialCondition`. -/
lemma initialCondition_def (K : ℕ × ℕ × ℕ) (π : ColoredPartition) :
    InitialCondition K π ↔
      partA π 1 ≤ K.1 ∧
      partB π 1 + partA π 1 ≤ K.1 + K.2.2 ∧
      partC π 1 + partB π 1 ≤ K.1 + K.2.2 :=
  Iff.rfl

@[simp]
lemma initialCondition_zero (K : ℕ × ℕ × ℕ) : InitialCondition K 0 := by
  simp [InitialCondition]

@[simp, grind =]
lemma initialCondition_consTriple_iff (K : ℕ × ℕ × ℕ) (t : ℕ × ℕ × ℕ) (π' : ColoredPartition) :
    InitialCondition K (consTriple t π') ↔
      t.1 ≤ K.1 ∧ t.2.1 + t.1 ≤ K.1 + K.2.2 ∧ t.2.2 + t.2.1 ≤ K.1 + K.2.2 := by
  simp [InitialCondition]

/-- The set $\Pi_K$ of admissible colored partitions for $K = (k_0, k_1, k_2)$. -/
@[expose] def admissiblePartitions (K : ℕ × ℕ × ℕ) : Set ColoredPartition :=
  {π | DifferenceCondition (weightLevel K) π ∧ InitialCondition K π}

/-- Definitional unfolding of `admissiblePartitions`. -/
lemma admissiblePartitions_def (K : ℕ × ℕ × ℕ) :
    admissiblePartitions K = {π | DifferenceCondition (weightLevel K) π ∧ InitialCondition K π} :=
  rfl

lemma mem_admissiblePartitions_iff (K : ℕ × ℕ × ℕ) (π : ColoredPartition) :
    π ∈ admissiblePartitions K ↔ DifferenceCondition (weightLevel K) π ∧ InitialCondition K π :=
  Iff.rfl

/-- The empty partition belongs to $\Pi_K$ for every weight triple $K$. -/
theorem zero_mem_admissiblePartitions (K : ℕ × ℕ × ℕ) :
    (0 : ColoredPartition) ∈ admissiblePartitions K :=
  ⟨differenceCondition_zero (weightLevel K), initialCondition_zero K⟩

/-- A partition of degree $0$ is admissible for $K$ if and only if it is the empty partition. -/
theorem deg_zero_mem_admissiblePartitions_iff (K : ℕ × ℕ × ℕ) (π : ColoredPartition) :
    deg π = 0 ∧ π ∈ admissiblePartitions K ↔ π = 0 := by
  constructor
  · rintro ⟨hdeg, _⟩
    exact deg_eq_zero_iff.mp hdeg
  · rintro rfl
    exact ⟨deg_zero, zero_mem_admissiblePartitions K⟩

/-! ### Formal character generating series -/

/-- The formal color variable $z_{i+1}$ (`zVar 0` for $z_1$, `zVar 1` for $z_2$, `zVar 2` for
$z_3$) in $\mathbb{Z}[z_1, z_2, z_3]$. -/
@[expose] noncomputable def zVar (i : Fin 3) : MvPolynomial (Fin 3) ℤ :=
  MvPolynomial.X i

/-- Definitional unfolding of `zVar`. -/
lemma zVar_def (i : Fin 3) : zVar i = MvPolynomial.X i := rfl

/-- The exponent vector `(colorCount π .two, colorCount π .zero, colorCount π .negTwo)` of `π`
as an element of `Fin 3 →₀ ℕ`. -/
@[expose] noncomputable def colorExponents (π : ColoredPartition) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ colorCount π (colorFin.symm i)

/-- Definitional unfolding of `colorExponents`. -/
lemma colorExponents_def (π : ColoredPartition) :
    colorExponents π = Finsupp.equivFunOnFinite.symm fun i ↦ colorCount π (colorFin.symm i) :=
  rfl

@[simp, grind =]
lemma colorExponents_apply_zero (π : ColoredPartition) :
    colorExponents π 0 = colorCount π .two :=
  rfl

@[simp, grind =]
lemma colorExponents_apply_one (π : ColoredPartition) :
    colorExponents π 1 = colorCount π .zero :=
  rfl

@[simp, grind =]
lemma colorExponents_apply_two (π : ColoredPartition) :
    colorExponents π 2 = colorCount π .negTwo :=
  rfl

@[simp, grind =]
lemma colorExponents_zero : colorExponents 0 = 0 := by
  ext i
  fin_cases i <;> simp

lemma colorExponents_add (π₁ π₂ : ColoredPartition) :
    colorExponents (π₁ + π₂) = colorExponents π₁ + colorExponents π₂ := by
  ext i
  fin_cases i <;> simp [colorCount_add]

lemma colorExponents_eq_zero_iff {π : ColoredPartition} :
    colorExponents π = 0 ↔ π = 0 := by
  rw [← colorCount_eq_zero_iff, Finsupp.ext_iff]
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i <;> assumption

/-- The monomial $z_1^{|\pi|_2} z_2^{|\pi|_0} z_3^{|\pi|_{\underline{2}}}$ associated to `π`. -/
@[expose] noncomputable def partitionMonomial (π : ColoredPartition) : MvPolynomial (Fin 3) ℤ :=
  MvPolynomial.monomial (colorExponents π) 1

/-- Definitional unfolding of `partitionMonomial`. -/
lemma partitionMonomial_def (π : ColoredPartition) :
    partitionMonomial π = MvPolynomial.monomial (colorExponents π) 1 := rfl

@[simp, grind =]
lemma partitionMonomial_zero : partitionMonomial 0 = 1 := by
  rw [partitionMonomial_def, colorExponents_zero, MvPolynomial.one_def]

/-- Expanding `partitionMonomial π` as a product of powers of `zVar 0`, `zVar 1`, `zVar 2`. -/
theorem partitionMonomial_eq (π : ColoredPartition) :
    partitionMonomial π =
      zVar 0 ^ colorCount π .two * zVar 1 ^ colorCount π .zero *
        zVar 2 ^ colorCount π .negTwo := by
  rw [partitionMonomial, MvPolynomial.monomial_eq, map_one, one_mul,
    (colorExponents π).prod_fintype _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
  simp [zVar]

lemma partitionMonomial_add (π₁ π₂ : ColoredPartition) :
    partitionMonomial (π₁ + π₂) = partitionMonomial π₁ * partitionMonomial π₂ := by
  simp [partitionMonomial, colorExponents_add]

lemma partitionMonomial_consTriple (a b c : ℕ) (π' : ColoredPartition) :
    partitionMonomial (consTriple (a, b, c) π') =
      zVar 0 ^ a * zVar 1 ^ b * zVar 2 ^ c * partitionMonomial π' := by
  simp only [partitionMonomial_eq, colorCount_consTriple_two, colorCount_consTriple_zero,
    colorCount_consTriple_negTwo, pow_add]
  ring

/-- The multigraded generating series $\sum_{\pi \in S} \mathbf{z}^{|\pi|} q^{\deg(\pi)}$ of a
set `S : Set ColoredPartition` in `PowerSeries (MvPolynomial (Fin 3) ℤ)`. -/
@[expose] noncomputable def partitionGeneratingSeries (S : Set ColoredPartition) :
    PowerSeries (MvPolynomial (Fin 3) ℤ) := by
  classical
  exact PowerSeries.mk fun d ↦ ∑ π ∈ (degFiber d).filter (· ∈ S), partitionMonomial π

/-- Definitional unfolding of `partitionGeneratingSeries`. -/
lemma partitionGeneratingSeries_def (S : Set ColoredPartition) :
    partitionGeneratingSeries S = by
      classical
      exact PowerSeries.mk fun d ↦ ∑ π ∈ (degFiber d).filter (· ∈ S), partitionMonomial π :=
  rfl

/-- Coefficient of $q^d$ in `partitionGeneratingSeries S`. -/
@[simp, grind =]
theorem coeff_partitionGeneratingSeries (S : Set ColoredPartition) [DecidablePred (· ∈ S)]
    (d : ℕ) :
    PowerSeries.coeff d (partitionGeneratingSeries S) =
      ∑ π ∈ (degFiber d).filter (· ∈ S), partitionMonomial π := by
  classical
  simp only [partitionGeneratingSeries, PowerSeries.coeff_mk]
  congr!

/-- The formal character $\chi_K(\mathbf{z}, q)$ of the Feigin--Stoyanovsky type subspace for
$K = (k_0, k_1, k_2)$. -/
@[expose] noncomputable def charSeries (K : ℕ × ℕ × ℕ) : PowerSeries (MvPolynomial (Fin 3) ℤ) :=
  partitionGeneratingSeries (admissiblePartitions K)

/-- Definitional unfolding of `charSeries`. -/
lemma charSeries_def (K : ℕ × ℕ × ℕ) :
    charSeries K = partitionGeneratingSeries (admissiblePartitions K) := rfl

/-- The constant term in $q$ of every formal character $\chi_K(\mathbf{z}, q)$ is $1$. -/
@[simp, grind =]
theorem constantCoeff_charSeries (K : ℕ × ℕ × ℕ) :
    PowerSeries.constantCoeff (charSeries K) = 1 := by
  classical
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, charSeries_def,
    coeff_partitionGeneratingSeries]
  have hfilt : (degFiber 0).filter (· ∈ admissiblePartitions K) = {0} := by
    ext π
    simp only [Finset.mem_filter, degFiber_zero, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ zero_mem_admissiblePartitions K⟩⟩
  rw [hfilt, Finset.sum_singleton, partitionMonomial_zero]

/-- The generating series of the empty set of partitions is `0`. -/
@[simp, grind =]
theorem partitionGeneratingSeries_empty :
    partitionGeneratingSeries ∅ = 0 := by
  classical
  ext d
  simp

/-- Set difference `S \ T` with `T ⊆ S` corresponds to subtraction of generating series. -/
theorem partitionGeneratingSeries_sdiff {S T : Set ColoredPartition} (hTS : T ⊆ S) :
    partitionGeneratingSeries (S \ T) =
      partitionGeneratingSeries S - partitionGeneratingSeries T := by
  classical
  refine PowerSeries.ext fun d ↦ ?_
  simp only [coeff_partitionGeneratingSeries, map_sub]
  have hsub : (degFiber d).filter (· ∈ T) ⊆ (degFiber d).filter (· ∈ S) := by
    intro π hπ
    simp only [Finset.mem_filter] at hπ ⊢
    exact ⟨hπ.1, hTS hπ.2⟩
  have hsdiff :
      (degFiber d).filter (· ∈ S \ T) =
        (degFiber d).filter (· ∈ S) \ (degFiber d).filter (· ∈ T) := by
    ext π
    simp only [Finset.mem_filter, Set.mem_sdiff, Finset.mem_sdiff]
    tauto
  rw [hsdiff, Finset.sum_sdiff_eq_sub hsub]

/-- Generating series of a pairwise disjoint union indexed by a `Finset` equals the finite sum
of the generating series. -/
theorem partitionGeneratingSeries_biUnion {ι : Type*} (s : Finset ι)
    (F : ι → Set ColoredPartition) (hdisj : (s : Set ι).PairwiseDisjoint F) :
    partitionGeneratingSeries (⋃ i ∈ s, F i) =
      ∑ i ∈ s, partitionGeneratingSeries (F i) := by
  classical
  refine PowerSeries.ext fun d ↦ ?_
  simp only [coeff_partitionGeneratingSeries, map_sum]
  have hbi :
      (degFiber d).filter (· ∈ ⋃ i ∈ s, F i) =
        s.biUnion fun i ↦ (degFiber d).filter (· ∈ F i) := by
    ext π
    simp only [Finset.mem_filter, Set.mem_iUnion, exists_prop, Finset.mem_biUnion]
    tauto
  rw [hbi, Finset.sum_biUnion]
  intro i hi j hj hij
  exact Finset.disjoint_left.mpr fun π hπi hπj ↦
    (hdisj hi hj hij).le_bot ⟨(Finset.mem_filter.mp hπi).2, (Finset.mem_filter.mp hπj).2⟩

/-! ### Variable shifts, $z$-monomial coefficients, and bijection transport -/

private lemma coeff_shiftZ_aux (m : Fin 3 → ℕ) (D : ℕ) (e : Fin 3 →₀ ℕ)
    (f : PowerSeries (MvPolynomial (Fin 3) ℤ)) :
    (∑ d ∈ Finset.range (D + 1),
      ∑ e' ∈ (PowerSeries.coeff d f).support with ∑ i, m i * e' i + d = D,
        MvPolynomial.monomial e' ((PowerSeries.coeff d f).coeff e')).coeff e =
      if ∑ i, m i * e i ≤ D then (PowerSeries.coeff (D - ∑ i, m i * e i) f).coeff e else 0 := by
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  have hinner (d : ℕ) :
      (∑ e' ∈ (PowerSeries.coeff d f).support with ∑ i, m i * e' i + d = D,
        if e' = e then (PowerSeries.coeff d f).coeff e' else 0) =
      if ∑ i, m i * e i + d = D then (PowerSeries.coeff d f).coeff e else 0 := by
    rw [Finset.sum_ite_eq']
    by_cases h1 : e ∈ (PowerSeries.coeff d f).support.filter (fun e' ↦ ∑ i, m i * e' i + d = D)
    · rw [ite_eq_left h1, ite_eq_left (Finset.mem_filter.mp h1).2]
    · rw [ite_eq_right h1]
      by_cases h2 : ∑ i, m i * e i + d = D
      · rw [ite_eq_left h2]
        by_contra hne
        exact h1 (Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr (Ne.symm hne), h2⟩)
      · rw [ite_eq_right h2]
  simp_rw [hinner]
  split_ifs with hle
  · rw [Finset.sum_eq_single (D - ∑ i, m i * e i)]
    · rw [ite_eq_left (Nat.add_sub_of_le hle)]
    · intro d _ hd
      exact ite_eq_right fun hadd ↦ hd (by omega)
    · intro hnot
      simp only [Finset.mem_range, not_lt] at hnot
      omega
  · refine Finset.sum_eq_zero fun d _ ↦ ite_eq_right fun hadd ↦ hle (by omega)

private lemma shiftWeight_add (m : Fin 3 → ℕ) (e₁ e₂ : Fin 3 →₀ ℕ) :
    ∑ i, m i * (e₁ + e₂) i = (∑ i, m i * e₁ i) + ∑ i, m i * e₂ i := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_add]

private lemma shiftZ_mul_coeff_aux (m : Fin 3 → ℕ) (D : ℕ) (e : Fin 3 →₀ ℕ)
    (f g : PowerSeries (MvPolynomial (Fin 3) ℤ)) :
    (if ∑ i, m i * e i ≤ D then
      (PowerSeries.coeff (D - ∑ i, m i * e i) (f * g)).coeff e else 0) =
    ∑ p ∈ Finset.antidiagonal D,
      ∑ q ∈ Finset.antidiagonal e,
        (if ∑ i, m i * q.1 i ≤ p.1 then
          (PowerSeries.coeff (p.1 - ∑ i, m i * q.1 i) f).coeff q.1 else 0) *
        (if ∑ i, m i * q.2 i ≤ p.2 then
          (PowerSeries.coeff (p.2 - ∑ i, m i * q.2 i) g).coeff q.2 else 0) := by
  simp only [PowerSeries.coeff_mul, MvPolynomial.coeff_sum, MvPolynomial.coeff_mul]
  rw [Finset.sum_comm (s := Finset.antidiagonal D) (t := Finset.antidiagonal e)]
  split_ifs with hle
  · rw [Finset.sum_comm (s := Finset.antidiagonal (D - ∑ i, m i * e i))
      (t := Finset.antidiagonal e)]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hw : (∑ i, m i * q.1 i) + (∑ i, m i * q.2 i) = ∑ i, m i * e i := by
      rw [← shiftWeight_add, Finset.mem_antidiagonal.mp hq]
    have hterm :
        (∑ p ∈ Finset.antidiagonal D,
          (if ∑ i, m i * q.1 i ≤ p.1 then
            (PowerSeries.coeff (p.1 - ∑ i, m i * q.1 i) f).coeff q.1 else 0) *
          (if ∑ i, m i * q.2 i ≤ p.2 then
            (PowerSeries.coeff (p.2 - ∑ i, m i * q.2 i) g).coeff q.2 else 0)) =
        ∑ p ∈ (Finset.antidiagonal D).filter
          (fun p ↦ ∑ i, m i * q.1 i ≤ p.1 ∧ ∑ i, m i * q.2 i ≤ p.2),
          (PowerSeries.coeff (p.1 - ∑ i, m i * q.1 i) f).coeff q.1 *
            (PowerSeries.coeff (p.2 - ∑ i, m i * q.2 i) g).coeff q.2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases h1 : ∑ i, m i * q.1 i ≤ p.1 <;> by_cases h2 : ∑ i, m i * q.2 i ≤ p.2 <;>
        simp [h1, h2]
    rw [hterm]
    refine Finset.sum_bij'
      (fun p _ ↦ (p.1 + ∑ i, m i * q.1 i, p.2 + ∑ i, m i * q.2 i))
      (fun p _ ↦ (p.1 - ∑ i, m i * q.1 i, p.2 - ∑ i, m i * q.2 i))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      have hpadd := Finset.mem_antidiagonal.mp hp
      simp only [Finset.mem_filter, Finset.mem_antidiagonal]
      exact ⟨by omega, by omega, by omega⟩
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp ⊢
      omega
    · intro p _
      ext <;> simp
    · intro p hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨h1, h2⟩
      ext <;> simp [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2]
    · intro p _
      simp
  · symm
    refine Finset.sum_eq_zero fun q hq ↦ Finset.sum_eq_zero fun p hp ↦ ?_
    have hw : (∑ i, m i * q.1 i) + (∑ i, m i * q.2 i) = ∑ i, m i * e i := by
      rw [← shiftWeight_add, Finset.mem_antidiagonal.mp hq]
    have hpadd := Finset.mem_antidiagonal.mp hp
    split_ifs with h1 h2 <;> [omega; simp; simp; simp]

/-- The ring endomorphism of `PowerSeries (MvPolynomial (Fin 3) ℤ)` substituting
$z_i \mapsto z_i q^{m_i}$ and $q \mapsto q$. -/
@[expose] noncomputable def shiftZ (m : Fin 3 → ℕ) :
    PowerSeries (MvPolynomial (Fin 3) ℤ) →+* PowerSeries (MvPolynomial (Fin 3) ℤ) where
  toFun f := PowerSeries.mk fun D ↦
    ∑ d ∈ Finset.range (D + 1),
      ∑ e ∈ (PowerSeries.coeff d f).support with ∑ i, m i * e i + d = D,
        MvPolynomial.monomial e ((PowerSeries.coeff d f).coeff e)
  map_one' := PowerSeries.ext fun D ↦ MvPolynomial.ext _ _ fun e ↦ by
    rw [PowerSeries.coeff_mk, coeff_shiftZ_aux]
    by_cases he : e = 0
    · subst he
      simp only [Finsupp.coe_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_le,
        ↓reduceIte, tsub_zero]
    · have hne : (0 : Fin 3 →₀ ℕ) ≠ e := Ne.symm he
      have h1 : (1 : MvPolynomial (Fin 3) ℤ).coeff e = 0 := by
        rw [MvPolynomial.one_def, MvPolynomial.coeff_monomial, ite_eq_right hne]
      rw [PowerSeries.coeff_one, PowerSeries.coeff_one]
      split_ifs <;> first | exact h1 | exact h1.symm | rfl
  map_mul' f g := PowerSeries.ext fun D ↦ MvPolynomial.ext _ _ fun e ↦ by
    rw [PowerSeries.coeff_mk, coeff_shiftZ_aux, PowerSeries.coeff_mul, MvPolynomial.coeff_sum]
    rw [PowerSeries.coeff_mul, MvPolynomial.coeff_sum]
    have hlhs :
        (if ∑ i, m i * e i ≤ D then
          ∑ x ∈ Finset.antidiagonal (D - ∑ i, m i * e i),
            ((PowerSeries.coeff x.1) f * (PowerSeries.coeff x.2) g).coeff e else 0) =
        if ∑ i, m i * e i ≤ D then
          (PowerSeries.coeff (D - ∑ i, m i * e i) (f * g)).coeff e else 0 := by
      split_ifs with hle
      · rw [PowerSeries.coeff_mul, MvPolynomial.coeff_sum]
      · rfl
    rw [hlhs, shiftZ_mul_coeff_aux m D e f g]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [MvPolynomial.coeff_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [coeff_shiftZ_aux, coeff_shiftZ_aux]
  map_zero' := PowerSeries.ext fun D ↦ MvPolynomial.ext _ _ fun e ↦ by
    rw [PowerSeries.coeff_mk, coeff_shiftZ_aux, map_zero, map_zero]
    split_ifs <;> rfl
  map_add' f g := PowerSeries.ext fun D ↦ MvPolynomial.ext _ _ fun e ↦ by
    rw [PowerSeries.coeff_mk, coeff_shiftZ_aux, map_add, map_add, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, Finsupp.add_apply, coeff_shiftZ_aux, coeff_shiftZ_aux]
    split_ifs <;> simp

/-- Explicit formula for the $q^D$-coefficient of `shiftZ m f`. -/
theorem coeff_shiftZ (m : Fin 3 → ℕ) (D : ℕ) (f : PowerSeries (MvPolynomial (Fin 3) ℤ)) :
    PowerSeries.coeff D (shiftZ m f) =
      ∑ d ∈ Finset.range (D + 1),
        ∑ e ∈ (PowerSeries.coeff d f).support with ∑ i, m i * e i + d = D,
          MvPolynomial.monomial e ((PowerSeries.coeff d f).coeff e) := by
  exact PowerSeries.coeff_mk D (fun D' ↦
    ∑ d ∈ Finset.range (D' + 1),
      ∑ e ∈ (PowerSeries.coeff d f).support with ∑ i, m i * e i + d = D',
        MvPolynomial.monomial e ((PowerSeries.coeff d f).coeff e))

/-- Coefficient of $z^e q^D$ in `shiftZ m f`. -/
@[simp, grind =]
theorem coeff_coeff_shiftZ (m : Fin 3 → ℕ) (D : ℕ) (e : Fin 3 →₀ ℕ)
    (f : PowerSeries (MvPolynomial (Fin 3) ℤ)) :
    (PowerSeries.coeff D (shiftZ m f)).coeff e =
      if ∑ i, m i * e i ≤ D then (PowerSeries.coeff (D - ∑ i, m i * e i) f).coeff e else 0 := by
  rw [coeff_shiftZ, coeff_shiftZ_aux]

/-- Action of `shiftZ m` on a $q$-constant multivariate polynomial `PowerSeries.C p`. -/
theorem shiftZ_C (m : Fin 3 → ℕ) (p : MvPolynomial (Fin 3) ℤ) :
    shiftZ m (PowerSeries.C p) =
      ∑ e ∈ p.support,
        PowerSeries.monomial (∑ i, m i * e i) (MvPolynomial.monomial e (p.coeff e)) := by
  refine PowerSeries.ext fun D ↦ MvPolynomial.ext _ _ fun e ↦ ?_
  rw [coeff_coeff_shiftZ, map_sum, MvPolynomial.coeff_sum]
  simp only [PowerSeries.coeff_C, PowerSeries.coeff_monomial]
  by_cases he : e ∈ p.support
  · rw [Finset.sum_eq_single e]
    · by_cases hle : ∑ i, m i * e i ≤ D
      · rw [ite_eq_left hle]
        by_cases hsub : D - ∑ i, m i * e i = 0
        · have hDeq : D = ∑ i, m i * e i := by omega
          rw [ite_eq_left hsub, ite_eq_left hDeq, MvPolynomial.coeff_monomial, ite_eq_left rfl]
        · have hDne : D ≠ ∑ i, m i * e i := by omega
          rw [ite_eq_right hsub, ite_eq_right hDne]
      · have hDne : D ≠ ∑ i, m i * e i := by omega
        rw [ite_eq_right hle, ite_eq_right hDne]; rfl
    · intro e' _ hne
      split_ifs
      · exact (MvPolynomial.coeff_monomial e e' _ : _).trans (ite_eq_right hne)
      · rfl
    · exact fun hnot ↦ (hnot he).elim
  · have hzero : p.coeff e = 0 := MvPolynomial.notMem_support_iff.mp he
    have hrhs :
        (∑ x ∈ p.support,
          (if D = ∑ i, m i * x i then MvPolynomial.monomial x (p.coeff x) else 0).coeff e) =
        0 := Finset.sum_eq_zero fun x hx ↦ by
      have hne : x ≠ e := fun h ↦ he (h ▸ hx)
      split_ifs
      · exact (MvPolynomial.coeff_monomial e x _ : _).trans (ite_eq_right hne)
      · rfl
    rw [hrhs]
    split_ifs <;> first | exact hzero | rfl

/-- `shiftZ m` fixes integer scalars `PowerSeries.C (MvPolynomial.C a)`. -/
lemma shiftZ_C_C (m : Fin 3 → ℕ) (a : ℤ) :
    shiftZ m (PowerSeries.C (MvPolynomial.C a)) = PowerSeries.C (MvPolynomial.C a) := by
  refine PowerSeries.ext fun D ↦ MvPolynomial.ext _ _ fun e ↦ ?_
  rw [coeff_coeff_shiftZ, PowerSeries.coeff_C, PowerSeries.coeff_C]
  by_cases he : e = 0
  · subst he; simp
  · have ha : (MvPolynomial.C a : MvPolynomial (Fin 3) ℤ).coeff e = 0 := by
      rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm he)]
    split_ifs <;> first | exact ha | exact ha.symm | rfl

@[simp, grind =]
lemma shiftZ_C_zVar (m : Fin 3 → ℕ) (i : Fin 3) :
    shiftZ m (PowerSeries.C (zVar i)) = PowerSeries.C (zVar i) * PowerSeries.X ^ m i := by
  refine PowerSeries.ext fun D ↦ MvPolynomial.ext _ _ fun e ↦ ?_
  rw [coeff_coeff_shiftZ, zVar, PowerSeries.coeff_C, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_C]
  by_cases he : e = Finsupp.single i 1
  · subst he
    have hw : (∑ j, m j * (Finsupp.single i 1) j) = m i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj.symm]
      · exact fun hnot ↦ (hnot (Finset.mem_univ i)).elim
    rw [hw]
    split_ifs <;> rfl
  · have hx : (MvPolynomial.X i : MvPolynomial (Fin 3) ℤ).coeff e = 0 := by
      rw [MvPolynomial.coeff_X, ite_eq_right (Ne.symm he)]
    split_ifs <;> first | exact hx | exact hx.symm | rfl

@[simp, grind =]
lemma shiftZ_C_X (m : Fin 3 → ℕ) (i : Fin 3) :
    shiftZ m (PowerSeries.C (MvPolynomial.X i)) =
      PowerSeries.C (MvPolynomial.X i) * PowerSeries.X ^ m i :=
  shiftZ_C_zVar m i

/-- `shiftZ m` fixes the power series indeterminate `PowerSeries.X` ($q \mapsto q$). -/
@[simp, grind =]
theorem shiftZ_X (m : Fin 3 → ℕ) :
    shiftZ m (PowerSeries.X : PowerSeries (MvPolynomial (Fin 3) ℤ)) = PowerSeries.X := by
  refine PowerSeries.ext fun D ↦ MvPolynomial.ext _ _ fun e ↦ ?_
  rw [coeff_coeff_shiftZ, PowerSeries.coeff_X, PowerSeries.coeff_X]
  by_cases he : e = 0
  · subst he; simp
  · have h1 : (1 : MvPolynomial (Fin 3) ℤ).coeff e = 0 := by
      rw [MvPolynomial.one_def, MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm he)]
    split_ifs <;> first | exact h1 | exact h1.symm | rfl

/-- Action of `shiftZ m` on a single term $a\,\mathbf{z}^e q^d$. -/
@[simp, grind =]
theorem shiftZ_monomial (m : Fin 3 → ℕ) (d : ℕ) (e : Fin 3 →₀ ℕ) (a : ℤ) :
    shiftZ m (PowerSeries.monomial d (MvPolynomial.monomial e a)) =
      PowerSeries.monomial (d + ∑ i, m i * e i) (MvPolynomial.monomial e a) := by
  refine PowerSeries.ext fun D ↦ MvPolynomial.ext _ _ fun e' ↦ ?_
  rw [coeff_coeff_shiftZ, PowerSeries.coeff_monomial, PowerSeries.coeff_monomial]
  by_cases he : e = e'
  · subst he
    split_ifs with hle hsub hD
    · rfl
    · exfalso; omega
    · exfalso; omega
    · rfl
    · exfalso; omega
    · rfl
  · have hm : (MvPolynomial.monomial e a).coeff e' = 0 := by
      rw [MvPolynomial.coeff_monomial, ite_eq_right he]
    split_ifs <;> first | exact hm | exact hm.symm | rfl

/-- Action of `shiftZ m` on `PowerSeries.monomial d p` for an arbitrary polynomial `p`. -/
theorem shiftZ_monomial_poly (m : Fin 3 → ℕ) (d : ℕ) (p : MvPolynomial (Fin 3) ℤ) :
    shiftZ m (PowerSeries.monomial d p) = PowerSeries.X ^ d * shiftZ m (PowerSeries.C p) := by
  have hmul : PowerSeries.monomial d p = PowerSeries.X ^ d * PowerSeries.C p := by
    refine PowerSeries.ext fun n ↦ ?_
    rw [PowerSeries.coeff_monomial, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C]
    split_ifs <;> first | rfl | omega
  rw [hmul, map_mul, map_pow, shiftZ_X]

/-- Composition law `shiftZ m (shiftZ n f) = shiftZ (m + n) f`. -/
@[simp, grind =]
theorem shiftZ_shiftZ (m n : Fin 3 → ℕ) (f : PowerSeries (MvPolynomial (Fin 3) ℤ)) :
    shiftZ m (shiftZ n f) = shiftZ (m + n) f := by
  refine PowerSeries.ext fun D ↦ MvPolynomial.ext _ _ fun e ↦ ?_
  simp only [coeff_coeff_shiftZ]
  have hsum : ∑ i, (m + n) i * e i = (∑ i, m i * e i) + ∑ i, n i * e i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Pi.add_apply, add_mul]
  rw [hsum]
  by_cases h1 : ∑ i, m i * e i ≤ D <;> by_cases h2 : ∑ i, n i * e i ≤ D - ∑ i, m i * e i <;>
    by_cases h3 : ∑ i, m i * e i + ∑ i, n i * e i ≤ D
  · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, Nat.sub_sub]
  · exfalso; omega
  · exfalso; omega
  · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3]
  · exfalso; omega
  · rw [ite_eq_right h1, ite_eq_right h3]
  · exfalso; omega
  · rw [ite_eq_right h1, ite_eq_right h3]

@[simp, grind =]
lemma shiftZ_zero (f : PowerSeries (MvPolynomial (Fin 3) ℤ)) : shiftZ 0 f = f := by
  refine PowerSeries.ext fun D ↦ MvPolynomial.ext _ _ fun e ↦ ?_
  simp

/-- The uniform shift $z_i \mapsto z_i q$ (`shiftZ (fun _ ↦ 1)`). -/
@[expose] noncomputable def shiftQ :
    PowerSeries (MvPolynomial (Fin 3) ℤ) →+* PowerSeries (MvPolynomial (Fin 3) ℤ) :=
  shiftZ (fun _ ↦ 1)

/-- Definitional unfolding of `shiftQ`. -/
lemma shiftQ_def : shiftQ = shiftZ (fun _ ↦ 1) := rfl

lemma coeff_coeff_shiftQ (D : ℕ) (e : Fin 3 →₀ ℕ)
    (f : PowerSeries (MvPolynomial (Fin 3) ℤ)) :
    (PowerSeries.coeff D (shiftQ f)).coeff e =
      if e 0 + e 1 + e 2 ≤ D then
        (PowerSeries.coeff (D - (e 0 + e 1 + e 2)) f).coeff e
      else 0 := by
  rw [shiftQ_def, coeff_coeff_shiftZ]
  simp [Fin.sum_univ_three]

/-- Extraction of the coefficient of $\mathbf{z}^e$ as a formal power series in
$\mathbb{Z}[[q]]$. -/
@[expose] noncomputable def zCoeff (e : Fin 3 →₀ ℕ) :
    PowerSeries (MvPolynomial (Fin 3) ℤ) →ₗ[ℤ] PowerSeries ℤ where
  toFun f := PowerSeries.mk fun d ↦ (PowerSeries.coeff d f).coeff e
  map_add' f g := PowerSeries.ext fun d ↦ by
    rw [PowerSeries.coeff_mk, map_add, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  map_smul' r f := PowerSeries.ext fun d ↦ by
    rw [PowerSeries.coeff_mk, RingHom.id_apply, zsmul_eq_mul, zsmul_eq_mul,
      PowerSeries.coeff_intCast_mul, PowerSeries.coeff_intCast_mul, PowerSeries.coeff_mk,
      ← zsmul_eq_mul, MvPolynomial.coeff_smul, zsmul_eq_mul]

/-- Definitional unfolding of `zCoeff`. -/
lemma zCoeff_def (e : Fin 3 →₀ ℕ) (f : PowerSeries (MvPolynomial (Fin 3) ℤ)) :
    zCoeff e f = PowerSeries.mk fun d ↦ (PowerSeries.coeff d f).coeff e := rfl

@[simp, grind =]
lemma coeff_zCoeff (e : Fin 3 →₀ ℕ) (d : ℕ) (f : PowerSeries (MvPolynomial (Fin 3) ℤ)) :
    PowerSeries.coeff d (zCoeff e f) = (PowerSeries.coeff d f).coeff e := by
  rw [zCoeff_def, PowerSeries.coeff_mk]

/-- Extensionality for `PowerSeries (MvPolynomial (Fin 3) ℤ)` via `zCoeff`. -/
theorem ext_zCoeff {f g : PowerSeries (MvPolynomial (Fin 3) ℤ)}
    (h : ∀ e, zCoeff e f = zCoeff e g) : f = g :=
  PowerSeries.ext fun d ↦ MvPolynomial.ext _ _ fun e ↦ by
    simpa only [coeff_zCoeff] using congrArg (PowerSeries.coeff d) (h e)

/-- Effect of `shiftZ m` on the coefficient of $\mathbf{z}^e$. -/
@[simp, grind =]
theorem zCoeff_shiftZ (e : Fin 3 →₀ ℕ) (m : Fin 3 → ℕ)
    (f : PowerSeries (MvPolynomial (Fin 3) ℤ)) :
    zCoeff e (shiftZ m f) = PowerSeries.X ^ (∑ i, m i * e i) * zCoeff e f := by
  refine PowerSeries.ext fun D ↦ ?_
  rw [coeff_zCoeff, coeff_coeff_shiftZ, PowerSeries.coeff_X_pow_mul']
  split_ifs <;> simp

lemma zCoeff_shiftQ (e : Fin 3 →₀ ℕ) (f : PowerSeries (MvPolynomial (Fin 3) ℤ)) :
    zCoeff e (shiftQ f) = PowerSeries.X ^ (e 0 + e 1 + e 2) * zCoeff e f := by
  rw [shiftQ_def, zCoeff_shiftZ]
  simp [Fin.sum_univ_three]

/-- Multiplying by a univariate $q$-series lifted via `PowerSeries.map MvPolynomial.C` commutes
with `zCoeff e`. -/
@[simp, grind =]
theorem zCoeff_map_C_mul (e : Fin 3 →₀ ℕ) (g : PowerSeries ℤ)
    (f : PowerSeries (MvPolynomial (Fin 3) ℤ)) :
    zCoeff e (PowerSeries.map MvPolynomial.C g * f) = g * zCoeff e f := by
  refine PowerSeries.ext fun d ↦ ?_
  rw [coeff_zCoeff, PowerSeries.coeff_mul, MvPolynomial.coeff_sum, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [PowerSeries.coeff_map, MvPolynomial.coeff_C_mul, coeff_zCoeff]

lemma zCoeff_X_pow_mul (e : Fin 3 →₀ ℕ) (k : ℕ) (f : PowerSeries (MvPolynomial (Fin 3) ℤ)) :
    zCoeff e (PowerSeries.X ^ k * f) = PowerSeries.X ^ k * zCoeff e f := by
  have hx : (PowerSeries.X ^ k : PowerSeries (MvPolynomial (Fin 3) ℤ)) =
      PowerSeries.map MvPolynomial.C (PowerSeries.X ^ k) := by
    simp
  rw [hx, zCoeff_map_C_mul]

lemma zCoeff_one (e : Fin 3 →₀ ℕ) :
    zCoeff e 1 = if e = 0 then 1 else 0 := by
  refine PowerSeries.ext fun d ↦ ?_
  rw [coeff_zCoeff]
  by_cases he : e = 0
  · subst he
    rw [ite_eq_left rfl, PowerSeries.coeff_one, PowerSeries.coeff_one]
    split_ifs
    · rw [MvPolynomial.one_def, MvPolynomial.coeff_monomial, ite_eq_left rfl]
    · rfl
  · have hne : (0 : Fin 3 →₀ ℕ) ≠ e := Ne.symm he
    rw [ite_eq_right he, map_zero, PowerSeries.coeff_one]
    split_ifs
    · rw [MvPolynomial.one_def, MvPolynomial.coeff_monomial, ite_eq_right hne]
    · rfl

lemma zCoeff_zero_partitionGeneratingSeries (S : Set ColoredPartition) :
    zCoeff 0 (partitionGeneratingSeries S) = by
      classical
      exact if (0 : ColoredPartition) ∈ S then 1 else 0 := by
  classical
  refine PowerSeries.ext fun d ↦ ?_
  rw [coeff_zCoeff, coeff_partitionGeneratingSeries, MvPolynomial.coeff_sum]
  rcases d with _ | d
  · have h0 :
        (∑ π ∈ (degFiber 0).filter (· ∈ S), (partitionMonomial π).coeff 0) =
          if (0 : ColoredPartition) ∈ S then 1 else 0 := by
      simp only [degFiber_zero]
      by_cases hmem : (0 : ColoredPartition) ∈ S
      · rw [Finset.filter_singleton, ite_eq_left hmem, Finset.sum_singleton,
          partitionMonomial_zero, MvPolynomial.one_def, MvPolynomial.coeff_monomial,
          ite_eq_left rfl, ite_eq_left hmem]
      · rw [Finset.filter_singleton, ite_eq_right hmem, Finset.sum_empty, ite_eq_right hmem]
    rw [h0]
    split_ifs <;> simp
  · have hzero :
        (∑ π ∈ (degFiber (d + 1)).filter (· ∈ S), (partitionMonomial π).coeff 0) = 0 := by
      refine Finset.sum_eq_zero fun π hπ ↦ ?_
      simp only [Finset.mem_filter, mem_degFiber] at hπ
      have hne0 : π ≠ 0 := by
        intro h0
        rw [h0, deg_zero] at hπ
        exact Nat.succ_ne_zero d hπ.1.symm
      have hexp : colorExponents π ≠ 0 := fun h0 ↦ hne0 (colorExponents_eq_zero_iff.mp h0)
      rw [partitionMonomial, MvPolynomial.coeff_monomial, ite_eq_right hexp]
    rw [hzero]
    split_ifs <;> simp

/-- The $\mathbf{z}^0$-coefficient of every formal character $\chi_K(\mathbf{z}, q)$ is $1$. -/
@[simp, grind =]
theorem zCoeff_charSeries_zero (K : ℕ × ℕ × ℕ) :
    zCoeff 0 (charSeries K) = 1 := by
  classical
  rw [charSeries_def, zCoeff_zero_partitionGeneratingSeries,
    ite_eq_left (zero_mem_admissiblePartitions K)]

/-- Transporting `partitionGeneratingSeries` along a bijection `f` from `S` onto `T` that shifts
`colorCount` by `(a₁, b₁, c₁)` and `deg` by
`(a₁ + b₁ + c₁) + deg (f π) + ∑ i, m i * count_i (f π)`. -/
theorem partitionGeneratingSeries_bijOn_shift
    {S T : Set ColoredPartition} {f : ColoredPartition → ColoredPartition}
    (hf : Set.BijOn f S T) (a₁ b₁ c₁ : ℕ) (m : Fin 3 → ℕ)
    (hA : ∀ π ∈ S, colorCount π .two = a₁ + colorCount (f π) .two)
    (hB : ∀ π ∈ S, colorCount π .zero = b₁ + colorCount (f π) .zero)
    (hC : ∀ π ∈ S, colorCount π .negTwo = c₁ + colorCount (f π) .negTwo)
    (hdeg : ∀ π ∈ S, deg π = (a₁ + b₁ + c₁) + deg (f π) +
      (m 0 * colorCount (f π) .two + m 1 * colorCount (f π) .zero +
        m 2 * colorCount (f π) .negTwo)) :
    partitionGeneratingSeries S =
      PowerSeries.C (zVar 0 ^ a₁ * zVar 1 ^ b₁ * zVar 2 ^ c₁) *
        PowerSeries.X ^ (a₁ + b₁ + c₁) * shiftZ m (partitionGeneratingSeries T) := by
  classical
  let e₀ : Fin 3 →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun i ↦ match i with | 0 => a₁ | 1 => b₁ | 2 => c₁
  have he₀0 : e₀ 0 = a₁ := rfl
  have he₀1 : e₀ 1 = b₁ := rfl
  have he₀2 : e₀ 2 = c₁ := rfl
  have he₀ : zVar 0 ^ a₁ * zVar 1 ^ b₁ * zVar 2 ^ c₁ = MvPolynomial.monomial e₀ 1 := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul,
      e₀.prod_fintype _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
    simp [he₀0, he₀1, he₀2, zVar]
  have he_iff (π : ColoredPartition) (hπ : π ∈ S) (e : Fin 3 →₀ ℕ) :
      colorExponents π = e ↔
        (a₁ ≤ e 0 ∧ b₁ ≤ e 1 ∧ c₁ ≤ e 2) ∧ colorExponents (f π) = e - e₀ := by
    rw [Finsupp.ext_iff, Finsupp.ext_iff]
    constructor
    · intro h
      have h0 := h 0; have h1 := h 1; have h2 := h 2
      simp only [colorExponents_apply_zero, hA π hπ] at h0
      simp only [colorExponents_apply_one, hB π hπ] at h1
      simp only [colorExponents_apply_two, hC π hπ] at h2
      refine ⟨⟨by omega, by omega, by omega⟩, fun i ↦ ?_⟩
      fin_cases i
      · simp [he₀0]; omega
      · simp [he₀1]; omega
      · simp [he₀2]; omega
    · rintro ⟨⟨ha, hb, hc⟩, hsub⟩ i
      have h0 := hsub 0; have h1 := hsub 1; have h2 := hsub 2
      simp only [Finsupp.tsub_apply, colorExponents_apply_zero, colorExponents_apply_one,
        colorExponents_apply_two, he₀0, he₀1, he₀2] at h0 h1 h2
      fin_cases i
      · simp [hA π hπ]; omega
      · simp [hB π hπ]; omega
      · simp [hC π hπ]; omega
  refine PowerSeries.ext fun D ↦ MvPolynomial.ext _ _ fun e ↦ ?_
  rw [coeff_partitionGeneratingSeries, MvPolynomial.coeff_sum]
  have hlhs :
      (∑ π ∈ (degFiber D).filter (· ∈ S), (partitionMonomial π).coeff e) =
        (((degFiber D).filter fun π ↦ π ∈ S ∧ colorExponents π = e).card : ℤ) := by
    simp only [partitionMonomial, MvPolynomial.coeff_monomial, Finset.sum_boole,
      Finset.filter_filter]
  rw [hlhs, he₀]
  have hrhs_coeff :
      (PowerSeries.coeff D
        (PowerSeries.C (MvPolynomial.monomial e₀ (1 : ℤ)) *
          PowerSeries.X ^ (a₁ + b₁ + c₁) *
          shiftZ m (partitionGeneratingSeries T))).coeff e =
      if (a₁ ≤ e 0 ∧ b₁ ≤ e 1 ∧ c₁ ≤ e 2) ∧
          (a₁ + b₁ + c₁) + ∑ i, m i * (e - e₀) i ≤ D then
        (((degFiber (D - (a₁ + b₁ + c₁) - ∑ i, m i * (e - e₀) i)).filter
          fun π' ↦ π' ∈ T ∧ colorExponents π' = e - e₀).card : ℤ)
      else 0 := by
    rw [mul_assoc, PowerSeries.coeff_C_mul, MvPolynomial.coeff_monomial_mul']
    by_cases he₀le : e₀ ≤ e
    · rw [ite_eq_left he₀le, one_mul, PowerSeries.coeff_X_pow_mul']
      have hle_coords : a₁ ≤ e 0 ∧ b₁ ≤ e 1 ∧ c₁ ≤ e 2 :=
        ⟨he₀0 ▸ he₀le 0, he₀1 ▸ he₀le 1, he₀2 ▸ he₀le 2⟩
      by_cases hsle : a₁ + b₁ + c₁ ≤ D
      · rw [ite_eq_left hsle, coeff_coeff_shiftZ]
        by_cases hwle : ∑ i, m i * (e - e₀) i ≤ D - (a₁ + b₁ + c₁)
        · have hcond :
              (a₁ ≤ e 0 ∧ b₁ ≤ e 1 ∧ c₁ ≤ e 2) ∧
                (a₁ + b₁ + c₁) + ∑ i, m i * (e - e₀) i ≤ D :=
            ⟨hle_coords, by omega⟩
          rw [ite_eq_left hwle, ite_eq_left hcond, coeff_partitionGeneratingSeries,
            MvPolynomial.coeff_sum, Nat.sub_sub]
          simp only [partitionMonomial, MvPolynomial.coeff_monomial, Finset.sum_boole,
            Finset.filter_filter]
        · have hcond : ¬ ((a₁ ≤ e 0 ∧ b₁ ≤ e 1 ∧ c₁ ≤ e 2) ∧
              (a₁ + b₁ + c₁) + ∑ i, m i * (e - e₀) i ≤ D) := fun h ↦ hwle (by omega)
          rw [ite_eq_right hwle, ite_eq_right hcond]
      · have hcond : ¬ ((a₁ ≤ e 0 ∧ b₁ ≤ e 1 ∧ c₁ ≤ e 2) ∧
            (a₁ + b₁ + c₁) + ∑ i, m i * (e - e₀) i ≤ D) := fun h ↦ hsle (by omega)
        rw [ite_eq_right hsle, ite_eq_right hcond]
        rfl
    · have hcond : ¬ ((a₁ ≤ e 0 ∧ b₁ ≤ e 1 ∧ c₁ ≤ e 2) ∧
          (a₁ + b₁ + c₁) + ∑ i, m i * (e - e₀) i ≤ D) := by
        rintro ⟨⟨ha, hb, hc⟩, _⟩
        apply he₀le
        intro i
        fin_cases i <;> simp [he₀0, he₀1, he₀2, ha, hb, hc]
      rw [ite_eq_right he₀le, ite_eq_right hcond]
  rw [hrhs_coeff]
  split_ifs with hcond
  · norm_cast
    refine Finset.card_bij (fun π _ ↦ f π) ?_ ?_ ?_
    · intro π hπ
      simp only [Finset.mem_filter, mem_degFiber] at hπ ⊢
      rcases hπ with ⟨hD, hS, hexp⟩
      have hsub := ((he_iff π hS e).mp hexp).2
      have hw :
          ∑ i, m i * (e - e₀) i =
            m 0 * colorCount (f π) .two + m 1 * colorCount (f π) .zero +
              m 2 * colorCount (f π) .negTwo := by
        rw [← hsub, Fin.sum_univ_three]
        simp [add_assoc]
      have hdegπ := hdeg π hS
      exact ⟨by omega, hf.mapsTo hS, hsub⟩
    · intro π₁ hπ₁ π₂ hπ₂ heq
      exact hf.injOn (Finset.mem_filter.mp hπ₁).2.1 (Finset.mem_filter.mp hπ₂).2.1 heq
    · intro π' hπ'
      simp only [Finset.mem_filter, mem_degFiber] at hπ'
      rcases hπ' with ⟨hd', hT, hexp'⟩
      obtain ⟨π, hS, rfl⟩ := hf.surjOn hT
      refine ⟨π, ?_, rfl⟩
      simp only [Finset.mem_filter, mem_degFiber]
      have hexp : colorExponents π = e := (he_iff π hS e).mpr ⟨hcond.1, hexp'⟩
      have hw :
          ∑ i, m i * (e - e₀) i =
            m 0 * colorCount (f π) .two + m 1 * colorCount (f π) .zero +
              m 2 * colorCount (f π) .negTwo := by
        rw [← hexp', Fin.sum_univ_three]
        simp [add_assoc]
      have hdegπ := hdeg π hS
      exact ⟨by omega, hS, hexp⟩
  · have hempty : ((degFiber D).filter fun π ↦ π ∈ S ∧ colorExponents π = e) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro π hD ⟨hS, hexp⟩
      simp only [mem_degFiber] at hD
      obtain ⟨hcoords, hsub⟩ := (he_iff π hS e).mp hexp
      have hw :
          ∑ i, m i * (e - e₀) i =
            m 0 * colorCount (f π) .two + m 1 * colorCount (f π) .zero +
              m 2 * colorCount (f π) .negTwo := by
        rw [← hsub, Fin.sum_univ_three]
        simp [add_assoc]
      have hdegπ := hdeg π hS
      exact hcond ⟨hcoords, by omega⟩
    simp [hempty]

end Papers.arxiv_2610_08251
