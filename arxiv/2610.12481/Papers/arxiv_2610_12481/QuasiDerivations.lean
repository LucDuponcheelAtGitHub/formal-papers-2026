module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ivan Kaygorodov, Abror Khudoyberdiyev, Zarina
Shermatova,
"Quasi-derivations of Block Lie algebras $\mathcal{B}(q)$",
arXiv:2610.12481 (v2), https://arxiv.org/abs/2610.12481.
Original paper copyright (c) 2026 the author(s), licensed under CC0 1.0
(https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
(see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.SupIndep
public import Papers.arxiv_2610_12481.ShiftUniqueness

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Classification of Quasi-Derivations of Block Lie Algebras $\mathcal{B}(q)$

This module formalizes Section 2 (`QdBq.tex:207-594`) of `arXiv:2610.12481v2`, proving the
complete internal direct-sum classification of $\mathfrak{QDer}(\mathcal{B}(q))$ for all
$q \in \mathbb{C}$:

1. **Directness (`iSupIndep`) of the five summand subspaces**:
   `adNonzeroSpan`, `idSpan`, `pSpan`, `hSpan`, `qderSummands`, `qderSummandsFour`,
   `qderSummands_eq_zero_of_sum_eq_zero`, `iSupIndep_qderSummands`, and
   `iSupIndep_qderSummandsFour`.
2. **Classification of $\mathfrak{QDer}(\mathcal{B}(q))$ (Theorems 7, 8, 9, Main Theorem, and
   inner derivation decomposition)**:
   - `qder_blockLie_eq_directSum` (Main Theorem, `QdBq.tex:588-590`)
   - `qder_blockLie_zero_eq_directSum` (Theorem 7, $q = 0$)
   - `qder_blockLie_not_int_eq_directSum` (Theorem 8, $q \notin \mathbb{Z}$)
   - `qder_blockLie_int_ne_zero_eq_directSum` (Theorem 9, $q \in \mathbb{Z}^*$)
   - `inn_blockLie_eq_directSum` (`QdBq.tex:592`)

## Main declarations

* `Papers.arxiv_2610_12481.adNonzeroSpan`, `Papers.arxiv_2610_12481.idSpan`,
  `Papers.arxiv_2610_12481.pSpan`, `Papers.arxiv_2610_12481.hSpan`,
  `Papers.arxiv_2610_12481.qderSummands`, `Papers.arxiv_2610_12481.qderSummandsFour`,
  `Papers.arxiv_2610_12481.iSupIndep_qderSummands`,
  `Papers.arxiv_2610_12481.iSupIndep_qderSummandsFour`
* `Papers.arxiv_2610_12481.qder_blockLie_eq_directSum`,
  `Papers.arxiv_2610_12481.qder_blockLie_zero_eq_directSum`,
  `Papers.arxiv_2610_12481.qder_blockLie_not_int_eq_directSum`,
  `Papers.arxiv_2610_12481.qder_blockLie_int_ne_zero_eq_directSum`,
  `Papers.arxiv_2610_12481.inn_blockLie_eq_directSum`

## Source correspondence

* `QdBq.tex` (`arXiv:2610.12481v2`):
  - Theorem (`QdBq.tex:225-227`): `qder_blockLie_zero_eq_directSum`.
  - Theorem (`QdBq.tex:353-355`): `qder_blockLie_not_int_eq_directSum`.
  - Theorem (`QdBq.tex:478-481`): `qder_blockLie_int_ne_zero_eq_directSum`.
  - Main Theorem & inner derivation decomposition (`QdBq.tex:588-593`):
    `qder_blockLie_eq_directSum`, `inn_blockLie_eq_directSum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_12481

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Five summand submodules and internal direct-sum independence (`iSupIndep`) -/

section DirectSumIndependence

/-- Submodule $\langle \mathrm{ad}_{L_{d,k}} \mid d \neq 0,\ k \in \mathbb{Z} \rangle$ of
`Module.End ℂ (BlockLie ℂ q)`. -/
noncomputable def adNonzeroSpan (q : ℂ) : Submodule ℂ (Module.End ℂ (BlockLie ℂ q)) :=
  Submodule.span ℂ (Set.range fun p : {p : ℤ × ℤ // p.1 ≠ 0} ↦
    LieAlgebra.ad ℂ (BlockLie ℂ q) (basisL ℂ q p.1.1 p.1.2))

/-- Definitional unfolding of `adNonzeroSpan`. -/
theorem adNonzeroSpan_def (q : ℂ) :
    adNonzeroSpan q = Submodule.span ℂ (Set.range fun p : {p : ℤ × ℤ // p.1 ≠ 0} ↦
      LieAlgebra.ad ℂ (BlockLie ℂ q) (basisL ℂ q p.1.1 p.1.2)) := by
  rfl

/-- Submodule $\langle \mathrm{id} \rangle$ of `Module.End ℂ (BlockLie ℂ q)`. -/
noncomputable def idSpan (q : ℂ) : Submodule ℂ (Module.End ℂ (BlockLie ℂ q)) :=
  Submodule.span ℂ {(LinearMap.id : Module.End ℂ (BlockLie ℂ q))}

/-- Definitional unfolding of `idSpan`. -/
theorem idSpan_def (q : ℂ) :
    idSpan q = Submodule.span ℂ {(LinearMap.id : Module.End ℂ (BlockLie ℂ q))} := by
  rfl

/-- Submodule $\langle p_k \mid k \in \mathbb{Z} \rangle$ of `Module.End ℂ (BlockLie ℂ q)`. -/
noncomputable def pSpan (q : ℂ) : Submodule ℂ (Module.End ℂ (BlockLie ℂ q)) :=
  Submodule.span ℂ (Set.range (mapP ℂ q))

/-- Definitional unfolding of `pSpan`. -/
theorem pSpan_def (q : ℂ) :
    pSpan q = Submodule.span ℂ (Set.range (mapP ℂ q)) := by
  rfl

/-- Submodule $\langle h_{d,k} \mid d, k \in \mathbb{Z} \rangle$ of `Module.End ℂ (BlockLie ℂ q)`.
-/
noncomputable def hSpan (q : ℂ) : Submodule ℂ (Module.End ℂ (BlockLie ℂ q)) :=
  Submodule.span ℂ (Set.range fun p : ℤ × ℤ ↦ mapH ℂ q p.1 p.2)

/-- Definitional unfolding of `hSpan`. -/
theorem hSpan_def (q : ℂ) :
    hSpan q = Submodule.span ℂ (Set.range fun p : ℤ × ℤ ↦ mapH ℂ q p.1 p.2) := by
  rfl

/-- The 5-tuple of summand submodules decomposing $\mathfrak{QDer}(\mathcal{B}(q))$. -/
noncomputable def qderSummands (q : ℂ) :
    Fin 5 → Submodule ℂ (Module.End ℂ (BlockLie ℂ q)) :=
  ![adNonzeroSpan q, idSpan q, pSpan q, hSpan q, annQSubmodule ℂ (BlockLie ℂ q)]

/-- The 4-tuple of summand submodules decomposing $\mathfrak{QDer}(\mathcal{B}(q))$ for
$q \notin \mathbb{Z}$. -/
noncomputable def qderSummandsFour (q : ℂ) :
    Fin 4 → Submodule ℂ (Module.End ℂ (BlockLie ℂ q)) :=
  ![adNonzeroSpan q, idSpan q, pSpan q, hSpan q]

private theorem exists_finsupp_of_mem_span_range {ι : Type*} {M : Type*} [AddCommGroup M]
    [Module ℂ M] {v : ι → M} {x : M} (hx : x ∈ Submodule.span ℂ (Set.range v)) :
    ∃ c : ι →₀ ℂ, x = ∑ i ∈ c.support, c i • v i := by
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx
  rcases hx with ⟨c, rfl⟩
  exact ⟨c, rfl⟩

/-- Zero-sum uniqueness across the five summands of $\mathfrak{QDer}(\mathcal{B}(q))$: if
$f_0 + f_1 + f_2 + f_3 + f_4 = 0$ with $f_0 \in \mathrm{adNonzeroSpan}$, $f_1 \in \mathrm{idSpan}$,
$f_2 \in \mathrm{pSpan}$, $f_3 \in \mathrm{hSpan}$, and $f_4 \in \mathrm{Ann}^Q$, then every
$f_r = 0$. -/
theorem qderSummands_eq_zero_of_sum_eq_zero {q : ℂ}
    {f₀ f₁ f₂ f₃ f₄ : Module.End ℂ (BlockLie ℂ q)}
    (h₀ : f₀ ∈ adNonzeroSpan q) (h₁ : f₁ ∈ idSpan q) (h₂ : f₂ ∈ pSpan q)
    (h₃ : f₃ ∈ hSpan q) (h₄ : f₄ ∈ annQSubmodule ℂ (BlockLie ℂ q))
    (hsum : f₀ + f₁ + f₂ + f₃ + f₄ = 0) :
    f₀ = 0 ∧ f₁ = 0 ∧ f₂ = 0 ∧ f₃ = 0 ∧ f₄ = 0 := by
  rcases exists_finsupp_of_mem_span_range h₀ with ⟨β, rfl⟩
  rw [idSpan, Submodule.mem_span_singleton] at h₁
  rcases h₁ with ⟨γ, rfl⟩
  rcases exists_finsupp_of_mem_span_range h₂ with ⟨lam, rfl⟩
  rcases exists_finsupp_of_mem_span_range h₃ with ⟨μ, rfl⟩
  have hβ_eval : ∀ (a b m i : ℤ),
      shiftCoeff (∑ p ∈ β.support, β p • LieAlgebra.ad ℂ (BlockLie ℂ q) (basisL ℂ q p.1.1 p.1.2))
        a b m i =
        if ha : a ≠ 0 then
          β ⟨(a, b), ha⟩ * ((m : ℂ) * ((b : ℂ) + q) - (a : ℂ) * ((i : ℂ) + q))
        else 0 := by
    intro a b m i
    rw [shiftCoeff_finset_sum]
    by_cases ha : a ≠ 0
    · rw [dite_eq_left_of_eq_true (eq_true ha)]
      let tgt : {p : ℤ × ℤ // p.1 ≠ 0} := ⟨(a, b), ha⟩
      by_cases hmem : tgt ∈ β.support
      · rw [← Finset.add_sum_erase _ _ hmem]
        have hhead : shiftCoeff (β tgt • LieAlgebra.ad ℂ (BlockLie ℂ q) (basisL ℂ q a b))
            a b m i = β tgt * ((m : ℂ) * ((b : ℂ) + q) - (a : ℂ) * ((i : ℂ) + q)) := by
          simp only [shiftCoeff_smul, shiftCoeff_ad_basisL, and_self, ↓reduceIte]
        have htail : ∑ p ∈ β.support.erase tgt,
            shiftCoeff (β p • LieAlgebra.ad ℂ (BlockLie ℂ q) (basisL ℂ q p.1.1 p.1.2)) a b m i =
              0 := by
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          have hp_ne : p ≠ tgt := (Finset.mem_erase.mp hp).1
          have hpair : ¬(p.1.1 = a ∧ p.1.2 = b) := fun ⟨h1, h2⟩ ↦
            hp_ne (Subtype.ext (Prod.ext h1 h2))
          simp only [shiftCoeff_smul, shiftCoeff_ad_basisL, hpair, ↓reduceIte, mul_zero]
        rw [hhead, htail, add_zero]
      · have hβ0 : β tgt = 0 := Finsupp.notMem_support_iff.mp hmem
        rw [hβ0, zero_mul]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hp_ne : p ≠ tgt := fun heq ↦ hmem (heq ▸ hp)
        have hpair : ¬(p.1.1 = a ∧ p.1.2 = b) := fun ⟨h1, h2⟩ ↦
          hp_ne (Subtype.ext (Prod.ext h1 h2))
        simp only [shiftCoeff_smul, shiftCoeff_ad_basisL, hpair, ↓reduceIte, mul_zero]
    · push Not at ha
      subst ha
      simp only [ne_eq, not_true_eq_false, ↓reduceDIte]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hpair : ¬(p.1.1 = 0 ∧ p.1.2 = b) := fun ⟨h1, _⟩ ↦ p.2 h1
      simp only [shiftCoeff_smul, shiftCoeff_ad_basisL, hpair, ↓reduceIte, mul_zero]
  have hlam_eval : ∀ (a b m i : ℤ),
      shiftCoeff (∑ k ∈ lam.support, lam k • mapP ℂ q k) a b m i =
        if a = 0 then lam (b + 1) * ((i : ℂ) + q) else 0 := by
    intro a b m i
    rw [shiftCoeff_finset_sum]
    by_cases ha : a = 0
    · subst ha
      simp only [↓reduceIte]
      by_cases hmem : b + 1 ∈ lam.support
      · rw [← Finset.add_sum_erase _ _ hmem]
        have hhead : shiftCoeff (lam (b + 1) • mapP ℂ q (b + 1)) 0 b m i =
            lam (b + 1) * ((i : ℂ) + q) := by
          simp only [shiftCoeff_smul, shiftCoeff_mapP, and_self, ↓reduceIte]
        have htail : ∑ k ∈ lam.support.erase (b + 1),
            shiftCoeff (lam k • mapP ℂ q k) 0 b m i = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hne : k ≠ b + 1 := (Finset.mem_erase.mp hk).1
          simp only [shiftCoeff_smul, shiftCoeff_mapP, true_and, hne, ↓reduceIte, mul_zero]
        rw [hhead, htail, add_zero]
      · rw [Finsupp.notMem_support_iff.mp hmem, zero_mul]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hk : k = b + 1
        · subst hk
          rw [Finsupp.notMem_support_iff.mp hmem, zero_smul, shiftCoeff_zero]
        · simp only [shiftCoeff_smul, shiftCoeff_mapP, true_and, hk, ↓reduceIte, mul_zero]
    · simp only [ha, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp only [shiftCoeff_smul, shiftCoeff_mapP, ha, false_and, ↓reduceIte, mul_zero]
  have hμ_eval : ∀ (a b m i : ℤ),
      shiftCoeff (∑ p ∈ μ.support, μ p • mapH ℂ q p.1 p.2) a b m i =
        μ (a + 1, b) * (m : ℂ) := by
    intro a b m i
    rw [shiftCoeff_finset_sum]
    by_cases hmem : (a + 1, b) ∈ μ.support
    · rw [← Finset.add_sum_erase _ _ hmem]
      have hhead : shiftCoeff (μ (a + 1, b) • mapH ℂ q (a + 1) b) a b m i =
          μ (a + 1, b) * (m : ℂ) := by
        simp only [shiftCoeff_smul, shiftCoeff_mapH, and_self, ↓reduceIte]
      have htail : ∑ p ∈ μ.support.erase (a + 1, b),
          shiftCoeff (μ p • mapH ℂ q p.1 p.2) a b m i = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hne : ¬(p.1 = a + 1 ∧ p.2 = b) := fun ⟨h1, h2⟩ ↦
          (Finset.mem_erase.mp hp).1 (Prod.ext h1 h2)
        simp only [shiftCoeff_smul, shiftCoeff_mapH, hne, ↓reduceIte, mul_zero]
      rw [hhead, htail, add_zero]
    · rw [Finsupp.notMem_support_iff.mp hmem, zero_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hne : ¬(p.1 = a + 1 ∧ p.2 = b) := by
        rintro ⟨h1, h2⟩
        have hp_eq : p = (a + 1, b) := Prod.ext h1 h2
        exact hmem (hp_eq ▸ hp)
      simp only [shiftCoeff_smul, shiftCoeff_mapH, hne, ↓reduceIte, mul_zero]
  have hf₄_eval : ∀ (a b m i : ℤ), m + a ≠ 0 → shiftCoeff f₄ a b m i = 0 := by
    intro a b m i hma
    rw [shiftCoeff_eq_coord]
    exact coord_eq_zero_of_mem_center (mem_annQSubmodule_iff.mp h₄ _) (Or.inl hma)
  have htotal : ∀ (a b m i : ℤ), m + a ≠ 0 →
      (if ha : a ≠ 0 then
          β ⟨(a, b), ha⟩ * ((m : ℂ) * ((b : ℂ) + q) - (a : ℂ) * ((i : ℂ) + q))
        else 0) +
        γ * (if a = 0 ∧ b = 0 then 1 else 0) +
        (if a = 0 then lam (b + 1) * ((i : ℂ) + q) else 0) +
        μ (a + 1, b) * (m : ℂ) = 0 := by
    intro a b m i hma
    have hc := congr_arg (fun g ↦ shiftCoeff g a b m i) hsum
    simp only [shiftCoeff_add, shiftCoeff_smul, shiftCoeff_id, shiftCoeff_zero,
      hβ_eval, hlam_eval, hμ_eval, hf₄_eval a b m i hma, add_zero] at hc
    exact hc
  have e00_10 := htotal 0 0 1 0 (by omega)
  have e00_11 := htotal 0 0 1 1 (by omega)
  have e00_20 := htotal 0 0 2 0 (by omega)
  simp only [ne_eq, not_true_eq_false, ↓reduceDIte, and_self, ↓reduceIte, zero_add]
    at e00_10 e00_11 e00_20
  have hγ : γ = 0 := by
    push_cast at e00_10 e00_11 e00_20
    linear_combination (1 + q) * e00_10 - q * e00_11 - (e00_20 - e00_10)
  have hlam0 : lam = 0 := by
    ext k
    have e10 := htotal 0 (k - 1) 1 0 (by omega)
    have e11 := htotal 0 (k - 1) 1 1 (by omega)
    have hk : k - 1 + 1 = k := by omega
    simp only [ne_eq, not_true_eq_false, ↓reduceDIte, ↓reduceIte, hγ, zero_mul, zero_add, hk]
      at e10 e11
    change lam k = 0
    push_cast at e10 e11
    linear_combination e11 - e10
  have hβ0 : β = 0 := by
    ext ⟨⟨a, b⟩, ha⟩
    dsimp at ha
    let m₀ : ℤ := if a = -1 then 2 else 1
    have hm₀_add : m₀ + a ≠ 0 := by
      dsimp [m₀]
      split_ifs <;> omega
    have em0 := htotal a b m₀ 0 hm₀_add
    have em1 := htotal a b m₀ 1 hm₀_add
    simp only [ne_eq, ha, not_false_eq_true, ↓reduceDIte, ↓reduceIte, hγ, zero_mul, add_zero]
      at em0 em1
    have hdiff : (a : ℂ) * β ⟨(a, b), ha⟩ = 0 := by
      push_cast at em0 em1
      linear_combination em0 - em1
    change β ⟨(a, b), ha⟩ = 0
    exact (mul_eq_zero.mp hdiff).resolve_left (Int.cast_ne_zero.mpr ha)
  have hμ0 : μ = 0 := by
    ext ⟨d, b⟩
    let a : ℤ := d - 1
    let m₀ : ℤ := if a = -1 then 2 else 1
    have hm₀_ne : m₀ ≠ 0 := by dsimp [m₀]; split_ifs <;> omega
    have hm₀_add : m₀ + a ≠ 0 := by dsimp [m₀, a]; split_ifs <;> omega
    have em0 := htotal a b m₀ 0 hm₀_add
    have ha1 : a + 1 = d := by omega
    rw [hβ0, hγ, hlam0] at em0
    simp only [Finsupp.coe_zero, Pi.zero_apply, zero_mul, dite_eq_ite, ite_self, zero_add, ha1]
      at em0
    change μ (d, b) = 0
    exact (mul_eq_zero.mp em0).resolve_right (Int.cast_ne_zero.mpr hm₀_ne)
  have hf₀_z : (∑ p ∈ β.support,
      β p • LieAlgebra.ad ℂ (BlockLie ℂ q) (basisL ℂ q p.1.1 p.1.2)) = 0 := by simp [hβ0]
  have hf₁_z : γ • (LinearMap.id : Module.End ℂ (BlockLie ℂ q)) = 0 := by simp [hγ]
  have hf₂_z : (∑ k ∈ lam.support, lam k • mapP ℂ q k) = 0 := by simp [hlam0]
  have hf₃_z : (∑ p ∈ μ.support, μ p • mapH ℂ q p.1 p.2) = 0 := by simp [hμ0]
  have hf₄_z : f₄ = 0 := by
    rw [hf₀_z, hf₁_z, hf₂_z, hf₃_z] at hsum
    simpa using hsum
  exact ⟨hf₀_z, hf₁_z, hf₂_z, hf₃_z, hf₄_z⟩

/-- The five summands of $\mathfrak{QDer}(\mathcal{B}(q))$ are internally independent
(`iSupIndep`). -/
theorem iSupIndep_qderSummands (q : ℂ) : iSupIndep (qderSummands q) := by
  rw [iSupIndep_def]
  intro idx
  rw [disjoint_iff]
  ext f
  simp only [Submodule.mem_inf, Submodule.mem_bot]
  refine ⟨fun ⟨hf_i, hf_rest⟩ ↦ ?_, fun hf ↦ by simp [hf]⟩
  fin_cases idx
  · have hle : (⨆ (j : Fin 5) (_ : j ≠ 0), qderSummands q j) ≤
        qderSummands q 1 ⊔ qderSummands q 2 ⊔ qderSummands q 3 ⊔ qderSummands q 4 := by
      refine iSup₂_le fun j hj ↦ ?_
      fin_cases j
      · exact absurd rfl hj
      · exact le_sup_of_le_left (le_sup_of_le_left le_sup_left)
      · exact le_sup_of_le_left (le_sup_of_le_left le_sup_right)
      · exact le_sup_of_le_left le_sup_right
      · exact le_sup_right
    rcases Submodule.mem_sup.mp (hle hf_rest) with ⟨u123, hu123, f₄, hf₄, heq⟩
    rcases Submodule.mem_sup.mp hu123 with ⟨u12, hu12, f₃, hf₃, rfl⟩
    rcases Submodule.mem_sup.mp hu12 with ⟨f₁, hf₁, f₂, hf₂, rfl⟩
    dsimp [qderSummands] at hf_i hf₁ hf₂ hf₃ hf₄
    have h0 : (-f) + f₁ + f₂ + f₃ + f₄ = 0 := by rw [← heq]; abel
    exact neg_eq_zero.mp (qderSummands_eq_zero_of_sum_eq_zero (neg_mem hf_i) hf₁ hf₂ hf₃ hf₄ h0).1
  · have hle : (⨆ (j : Fin 5) (_ : j ≠ 1), qderSummands q j) ≤
        qderSummands q 0 ⊔ qderSummands q 2 ⊔ qderSummands q 3 ⊔ qderSummands q 4 := by
      refine iSup₂_le fun j hj ↦ ?_
      fin_cases j
      · exact le_sup_of_le_left (le_sup_of_le_left le_sup_left)
      · exact absurd rfl hj
      · exact le_sup_of_le_left (le_sup_of_le_left le_sup_right)
      · exact le_sup_of_le_left le_sup_right
      · exact le_sup_right
    rcases Submodule.mem_sup.mp (hle hf_rest) with ⟨u023, hu023, f₄, hf₄, heq⟩
    rcases Submodule.mem_sup.mp hu023 with ⟨u02, hu02, f₃, hf₃, rfl⟩
    rcases Submodule.mem_sup.mp hu02 with ⟨f₀, hf₀, f₂, hf₂, rfl⟩
    dsimp [qderSummands] at hf_i hf₀ hf₂ hf₃ hf₄
    have h0 : f₀ + (-f) + f₂ + f₃ + f₄ = 0 := by rw [← heq]; abel
    exact neg_eq_zero.mp (qderSummands_eq_zero_of_sum_eq_zero hf₀ (neg_mem hf_i) hf₂ hf₃ hf₄ h0).2.1
  · have hle : (⨆ (j : Fin 5) (_ : j ≠ 2), qderSummands q j) ≤
        qderSummands q 0 ⊔ qderSummands q 1 ⊔ qderSummands q 3 ⊔ qderSummands q 4 := by
      refine iSup₂_le fun j hj ↦ ?_
      fin_cases j
      · exact le_sup_of_le_left (le_sup_of_le_left le_sup_left)
      · exact le_sup_of_le_left (le_sup_of_le_left le_sup_right)
      · exact absurd rfl hj
      · exact le_sup_of_le_left le_sup_right
      · exact le_sup_right
    rcases Submodule.mem_sup.mp (hle hf_rest) with ⟨u013, hu013, f₄, hf₄, heq⟩
    rcases Submodule.mem_sup.mp hu013 with ⟨u01, hu01, f₃, hf₃, rfl⟩
    rcases Submodule.mem_sup.mp hu01 with ⟨f₀, hf₀, f₁, hf₁, rfl⟩
    dsimp [qderSummands] at hf_i hf₀ hf₁ hf₃ hf₄
    have h0 : f₀ + f₁ + (-f) + f₃ + f₄ = 0 := by rw [← heq]; abel
    exact neg_eq_zero.mp
      (qderSummands_eq_zero_of_sum_eq_zero hf₀ hf₁ (neg_mem hf_i) hf₃ hf₄ h0).2.2.1
  · have hle : (⨆ (j : Fin 5) (_ : j ≠ 3), qderSummands q j) ≤
        qderSummands q 0 ⊔ qderSummands q 1 ⊔ qderSummands q 2 ⊔ qderSummands q 4 := by
      refine iSup₂_le fun j hj ↦ ?_
      fin_cases j
      · exact le_sup_of_le_left (le_sup_of_le_left le_sup_left)
      · exact le_sup_of_le_left (le_sup_of_le_left le_sup_right)
      · exact le_sup_of_le_left le_sup_right
      · exact absurd rfl hj
      · exact le_sup_right
    rcases Submodule.mem_sup.mp (hle hf_rest) with ⟨u012, hu012, f₄, hf₄, heq⟩
    rcases Submodule.mem_sup.mp hu012 with ⟨u01, hu01, f₂, hf₂, rfl⟩
    rcases Submodule.mem_sup.mp hu01 with ⟨f₀, hf₀, f₁, hf₁, rfl⟩
    dsimp [qderSummands] at hf_i hf₀ hf₁ hf₂ hf₄
    have h0 : f₀ + f₁ + f₂ + (-f) + f₄ = 0 := by rw [← heq]; abel
    exact neg_eq_zero.mp
      (qderSummands_eq_zero_of_sum_eq_zero hf₀ hf₁ hf₂ (neg_mem hf_i) hf₄ h0).2.2.2.1
  · have hle : (⨆ (j : Fin 5) (_ : j ≠ 4), qderSummands q j) ≤
        qderSummands q 0 ⊔ qderSummands q 1 ⊔ qderSummands q 2 ⊔ qderSummands q 3 := by
      refine iSup₂_le fun j hj ↦ ?_
      fin_cases j
      · exact le_sup_of_le_left (le_sup_of_le_left le_sup_left)
      · exact le_sup_of_le_left (le_sup_of_le_left le_sup_right)
      · exact le_sup_of_le_left le_sup_right
      · exact le_sup_right
      · exact absurd rfl hj
    rcases Submodule.mem_sup.mp (hle hf_rest) with ⟨u012, hu012, f₃, hf₃, heq⟩
    rcases Submodule.mem_sup.mp hu012 with ⟨u01, hu01, f₂, hf₂, rfl⟩
    rcases Submodule.mem_sup.mp hu01 with ⟨f₀, hf₀, f₁, hf₁, rfl⟩
    dsimp [qderSummands] at hf_i hf₀ hf₁ hf₂ hf₃
    have h0 : f₀ + f₁ + f₂ + f₃ + (-f) = 0 := by rw [← heq]; abel
    exact neg_eq_zero.mp
      (qderSummands_eq_zero_of_sum_eq_zero hf₀ hf₁ hf₂ hf₃ (neg_mem hf_i) h0).2.2.2.2

/-- The four summands `qderSummandsFour q` are internally independent (`iSupIndep`). -/
theorem iSupIndep_qderSummandsFour (q : ℂ) : iSupIndep (qderSummandsFour q) := by
  have h5 := iSupIndep_qderSummands q
  rw [iSupIndep_def] at h5 ⊢
  intro i
  have hi : qderSummandsFour q i = qderSummands q (Fin.castSucc i) := by
    fin_cases i <;> rfl
  rw [hi]
  refine (h5 (Fin.castSucc i)).mono_right ?_
  refine iSup₂_le fun j hj ↦ ?_
  have hj' : Fin.castSucc j ≠ Fin.castSucc i := fun heq ↦ hj (Fin.castSucc_inj.mp heq)
  have hji : qderSummandsFour q j = qderSummands q (Fin.castSucc j) := by
    fin_cases j <;> rfl
  rw [hji]
  exact le_iSup₂_of_le (Fin.castSucc j) hj' le_rfl

/-- Every summand of `qderSummands q` is contained in `qderLieSubalgebra ℂ (BlockLie ℂ q)`. -/
theorem qderSummands_le_qder (q : ℂ) :
    adNonzeroSpan q ⊔ idSpan q ⊔ pSpan q ⊔ hSpan q ⊔ annQSubmodule ℂ (BlockLie ℂ q) ≤
      (qderLieSubalgebra ℂ (BlockLie ℂ q)).toSubmodule := by
  refine sup_le (sup_le (sup_le (sup_le ?_ ?_) ?_) ?_) annQSubmodule_le_qder
  · rw [adNonzeroSpan, Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact derLieSubalgebra_le_qderLieSubalgebra
      (innLieSubalgebra_le_derLieSubalgebra (ad_mem_innLieSubalgebra _))
  · rw [idSpan, Submodule.span_singleton_le_iff_mem]
    exact mem_qderLieSubalgebra_iff.mpr isQuasiDerivation_id
  · rw [pSpan, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact mem_qderLieSubalgebra_iff.mpr (isQuasiDerivation_mapP q k)
  · rw [hSpan, Submodule.span_le]
    rintro _ ⟨⟨d, k⟩, rfl⟩
    exact mem_qderLieSubalgebra_iff.mpr (isQuasiDerivation_mapH q d k)

end DirectSumIndependence

/-! ### 2. Main Theorem, Theorems 7, 8, 9, and inner derivation decomposition -/

section MainTheorems

/-- Core spanning engine given a base index `j₀ : ℤ` with `(j₀ : ℂ) + q ≠ 0` and
`((j₀ + 1 : ℤ) : ℂ) + q ≠ 0`. -/
private theorem qder_blockLie_le_sup_of_j0 {q : ℂ} (j₀ : ℤ)
    (hj₀_0 : (j₀ : ℂ) + q ≠ 0) (hj₀_1 : (((j₀ + 1 : ℤ) : ℂ)) + q ≠ 0) :
    (qderLieSubalgebra ℂ (BlockLie ℂ q)).toSubmodule ≤
      adNonzeroSpan q ⊔ idSpan q ⊔ pSpan q ⊔ hSpan q ⊔ annQSubmodule ℂ (BlockLie ℂ q) := by
  classical
  intro f hf
  rcases isQuasiDerivation_iff.mp (mem_qderLieSubalgebra_iff.mp hf) with ⟨f', hf'⟩
  let m₁ : ℤ → ℤ := fun a ↦ if a = -1 then 2 else 1
  let S_ad : Finset (ℤ × ℤ) :=
    ((f (basisL ℂ q 0 j₀)).toFinsupp.support.image fun p ↦ (p.1, p.2 - j₀)) ∪
      ((f (basisL ℂ q 1 0)).toFinsupp.support.image fun p ↦ (p.1 - 1, p.2)) ∪
      ((f (basisL ℂ q 2 0)).toFinsupp.support.image fun p ↦ (p.1 - 2, p.2))
  let S_ad_nz : Finset (ℤ × ℤ) := S_ad.filter fun p ↦ p.1 ≠ 0
  let β_fn : ℤ × ℤ → ℂ := fun p ↦
    -shiftCoeff f p.1 p.2 0 j₀ / ((p.1 : ℂ) * ((j₀ : ℂ) + q))
  let f_ad : Module.End ℂ (BlockLie ℂ q) :=
    ∑ p ∈ S_ad_nz, β_fn p • LieAlgebra.ad ℂ (BlockLie ℂ q) (basisL ℂ q p.1 p.2)
  have hf_ad_mem : f_ad ∈ adNonzeroSpan q := by
    refine Submodule.sum_mem _ fun p hp ↦ Submodule.smul_mem _ _ ?_
    have hp_nz : p.1 ≠ 0 := (Finset.mem_filter.mp hp).2
    exact Submodule.subset_span ⟨⟨p, hp_nz⟩, rfl⟩
  let f₁ : Module.End ℂ (BlockLie ℂ q) := f - f_ad
  let μ_nz_fn : ℤ × ℤ → ℂ := fun p ↦ shiftCoeff f₁ p.1 p.2 (m₁ p.1) 0 / ((m₁ p.1 : ℂ))
  let f_h_nz : Module.End ℂ (BlockLie ℂ q) :=
    ∑ p ∈ S_ad_nz, μ_nz_fn p • mapH ℂ q (p.1 + 1) p.2
  let S_b : Finset ℤ :=
    (((f₁ (basisL ℂ q 1 0)).toFinsupp.support.image fun p ↦ p.2) ∪
      ((f₁ (basisL ℂ q 1 1)).toFinsupp.support.image fun p ↦ p.2 - 1)).filter fun b ↦ b ≠ 0
  let lam_nz_fn : ℤ → ℂ := fun b ↦ shiftCoeff f₁ 0 b 1 1 - shiftCoeff f₁ 0 b 1 0
  let μ_z_fn : ℤ → ℂ := fun b ↦ shiftCoeff f₁ 0 b 1 0 - q * lam_nz_fn b
  let lam₀ : ℂ := shiftCoeff f₁ 0 0 1 1 - shiftCoeff f₁ 0 0 1 0
  let μ₀ : ℂ := shiftCoeff f₁ 0 0 2 0 - shiftCoeff f₁ 0 0 1 0
  let γ₀ : ℂ := shiftCoeff f₁ 0 0 1 0 - q * lam₀ - μ₀
  let f_id : Module.End ℂ (BlockLie ℂ q) := γ₀ • LinearMap.id
  let f_p : Module.End ℂ (BlockLie ℂ q) :=
    lam₀ • mapP ℂ q 1 + ∑ b ∈ S_b, lam_nz_fn b • mapP ℂ q (b + 1)
  let f_h : Module.End ℂ (BlockLie ℂ q) :=
    μ₀ • mapH ℂ q 1 0 + (∑ b ∈ S_b, μ_z_fn b • mapH ℂ q 1 b) + f_h_nz
  have hf_id_mem : f_id ∈ idSpan q :=
    Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hf_p_mem : f_p ∈ pSpan q :=
    add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
      (Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨b + 1, rfl⟩))
  have hf_h_mem : f_h ∈ hSpan q := by
    refine add_mem (add_mem ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(1, 0), rfl⟩)
    · exact Submodule.sum_mem _ fun b _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨(1, b), rfl⟩)
    · exact Submodule.sum_mem _ fun p _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨(p.1 + 1, p.2), rfl⟩)
  let f_rem : Module.End ℂ (BlockLie ℂ q) := f₁ - f_id - f_p - f_h
  have hf_rem_qder : f_rem ∈ qderLieSubalgebra ℂ (BlockLie ℂ q) := by
    have hsub_mem : f_ad + f_id + f_p + f_h ∈
        (qderLieSubalgebra ℂ (BlockLie ℂ q)).toSubmodule :=
      qderSummands_le_qder q (Submodule.mem_sup_left
        (add_mem (add_mem (add_mem
          (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left hf_ad_mem)))
          (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right hf_id_mem))))
          (Submodule.mem_sup_left (Submodule.mem_sup_right hf_p_mem)))
          (Submodule.mem_sup_right hf_h_mem)))
    have heq : f_rem = f - (f_ad + f_id + f_p + f_h) := by
      dsimp [f_rem, f₁]; abel
    rw [heq]
    exact sub_mem hf hsub_mem
  rcases isQuasiDerivation_iff.mp (mem_qderLieSubalgebra_iff.mp hf_rem_qder) with
    ⟨f_rem', hf_rem'⟩
  have hfad_sc : ∀ a b m i : ℤ,
      shiftCoeff f_ad a b m i =
        if (a, b) ∈ S_ad_nz then
          β_fn (a, b) * ((m : ℂ) * ((b : ℂ) + q) - (a : ℂ) * ((i : ℂ) + q))
        else 0 := by
    intro a b m i
    dsimp [f_ad]
    rw [shiftCoeff_finset_sum]
    by_cases hmem : (a, b) ∈ S_ad_nz
    · simp only [hmem, ↓reduceIte]
      rw [← Finset.add_sum_erase _ _ hmem]
      have hhead : shiftCoeff (β_fn (a, b) • LieAlgebra.ad ℂ (BlockLie ℂ q) (basisL ℂ q a b))
          a b m i = β_fn (a, b) * ((m : ℂ) * ((b : ℂ) + q) - (a : ℂ) * ((i : ℂ) + q)) := by
        simp only [shiftCoeff_smul, shiftCoeff_ad_basisL, and_self, ↓reduceIte]
      have htail : ∑ p ∈ S_ad_nz.erase (a, b),
          shiftCoeff (β_fn p • LieAlgebra.ad ℂ (BlockLie ℂ q) (basisL ℂ q p.1 p.2)) a b m i =
            0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hne : ¬(p.1 = a ∧ p.2 = b) := fun ⟨h1, h2⟩ ↦
          (Finset.mem_erase.mp hp).1 (Prod.ext h1 h2)
        simp only [shiftCoeff_smul, shiftCoeff_ad_basisL, hne, ↓reduceIte, mul_zero]
      rw [hhead, htail, add_zero]
    · simp only [hmem, ↓reduceIte]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hne : ¬(p.1 = a ∧ p.2 = b) := by
        rintro ⟨h1, h2⟩
        have hp_eq : p = (a, b) := Prod.ext h1 h2
        exact hmem (hp_eq ▸ hp)
      simp only [shiftCoeff_smul, shiftCoeff_ad_basisL, hne, ↓reduceIte, mul_zero]
  have hfp_sc : ∀ a b m i : ℤ,
      shiftCoeff f_p a b m i =
        if a = 0 then
          (if b = 0 then lam₀ else if b ∈ S_b then lam_nz_fn b else 0) * ((i : ℂ) + q)
        else 0 := by
    intro a b m i
    dsimp [f_p]
    rw [shiftCoeff_add, shiftCoeff_smul, shiftCoeff_mapP, shiftCoeff_finset_sum]
    by_cases ha : a = 0
    · subst ha
      simp only [true_and, ↓reduceIte]
      by_cases hb0 : b = 0
      · subst hb0
        have hsum0 : ∑ x ∈ S_b, shiftCoeff (lam_nz_fn x • mapP ℂ q (x + 1)) 0 0 m i = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hne : x + 1 ≠ 0 + 1 := fun h2 ↦ (Finset.mem_filter.mp hx).2 (by omega)
          simp only [shiftCoeff_smul, shiftCoeff_mapP, true_and, hne, ↓reduceIte, mul_zero]
        rw [hsum0]
        simp
      · have h1ne : ¬((1 : ℤ) = b + 1) := by omega
        simp only [h1ne, hb0, ↓reduceIte, mul_zero, zero_add]
        by_cases hmem : b ∈ S_b
        · simp only [hmem, ↓reduceIte]
          rw [← Finset.add_sum_erase _ _ hmem]
          have hhead : shiftCoeff (lam_nz_fn b • mapP ℂ q (b + 1)) 0 b m i =
              lam_nz_fn b * ((i : ℂ) + q) := by
            simp only [shiftCoeff_smul, shiftCoeff_mapP, and_self, ↓reduceIte]
          have htail : ∑ x ∈ S_b.erase b,
              shiftCoeff (lam_nz_fn x • mapP ℂ q (x + 1)) 0 b m i = 0 := by
            refine Finset.sum_eq_zero fun x hx ↦ ?_
            have hne : x + 1 ≠ b + 1 := fun h2 ↦ (Finset.mem_erase.mp hx).1 (by omega)
            simp only [shiftCoeff_smul, shiftCoeff_mapP, true_and, hne, ↓reduceIte, mul_zero]
          rw [hhead, htail, add_zero]
        · simp only [hmem, ↓reduceIte, zero_mul]
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hne : x + 1 ≠ b + 1 := by
            intro h2
            have hx_eq : x = b := by omega
            exact hmem (hx_eq ▸ hx)
          simp only [shiftCoeff_smul, shiftCoeff_mapP, true_and, hne, ↓reduceIte, mul_zero]
    · simp only [ha, false_and, ↓reduceIte, mul_zero, zero_add]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      simp only [shiftCoeff_smul, shiftCoeff_mapP, ha, false_and, ↓reduceIte, mul_zero]
  have hfh_sc : ∀ a b m i : ℤ,
      shiftCoeff f_h a b m i =
        (if a = 0 then
          if b = 0 then μ₀ else if b ∈ S_b then μ_z_fn b else 0
        else if (a, b) ∈ S_ad_nz then μ_nz_fn (a, b) else 0) * (m : ℂ) := by
    intro a b m i
    dsimp [f_h, f_h_nz]
    rw [shiftCoeff_add, shiftCoeff_add, shiftCoeff_smul, shiftCoeff_mapH,
      shiftCoeff_finset_sum, shiftCoeff_finset_sum]
    by_cases ha : a = 0
    · subst ha
      have hnz0 : ∑ p ∈ S_ad_nz, shiftCoeff (μ_nz_fn p • mapH ℂ q (p.1 + 1) p.2) 0 b m i = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hp_nz : p.1 ≠ 0 := (Finset.mem_filter.mp hp).2
        have hne : ¬(p.1 + 1 = 0 + 1 ∧ p.2 = b) := fun ⟨h1, _⟩ ↦ hp_nz (by omega)
        simp only [shiftCoeff_smul, shiftCoeff_mapH, hne, ↓reduceIte, mul_zero]
      simp only [↓reduceIte, hnz0, add_zero]
      by_cases hb0 : b = 0
      · subst hb0
        have hzb0 : ∑ x ∈ S_b, shiftCoeff (μ_z_fn x • mapH ℂ q 1 x) 0 0 m i = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hne : x ≠ 0 := (Finset.mem_filter.mp hx).2
          simp only [shiftCoeff_smul, shiftCoeff_mapH, zero_add, true_and, hne, ↓reduceIte,
            mul_zero]
        rw [hzb0]
        simp
      · have h0b : (0 : ℤ) ≠ b := fun h2 ↦ hb0 h2.symm
        simp only [zero_add, true_and, h0b, hb0, ↓reduceIte, mul_zero, zero_add]
        by_cases hmem : b ∈ S_b
        · simp only [hmem, ↓reduceIte]
          rw [← Finset.add_sum_erase _ _ hmem]
          have hhead : shiftCoeff (μ_z_fn b • mapH ℂ q 1 b) 0 b m i = μ_z_fn b * (m : ℂ) := by
            simp only [shiftCoeff_smul, shiftCoeff_mapH, zero_add, and_self, ↓reduceIte]
          have htail : ∑ x ∈ S_b.erase b, shiftCoeff (μ_z_fn x • mapH ℂ q 1 x) 0 b m i = 0 := by
            refine Finset.sum_eq_zero fun x hx ↦ ?_
            have hne : x ≠ b := (Finset.mem_erase.mp hx).1
            simp only [shiftCoeff_smul, shiftCoeff_mapH, zero_add, true_and, hne, ↓reduceIte,
              mul_zero]
          rw [hhead, htail, add_zero]
        · simp only [hmem, ↓reduceIte, zero_mul]
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hne : x ≠ b := fun h2 ↦ hmem (h2 ▸ hx)
          simp only [shiftCoeff_smul, shiftCoeff_mapH, zero_add, true_and, hne, ↓reduceIte,
            mul_zero]
    · have h0ne : ¬((1 : ℤ) = a + 1 ∧ (0 : ℤ) = b) := fun ⟨h1, _⟩ ↦ ha (by omega)
      have hzb0 : ∑ x ∈ S_b, shiftCoeff (μ_z_fn x • mapH ℂ q 1 x) a b m i = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have hne : ¬((1 : ℤ) = a + 1 ∧ x = b) := fun ⟨h1, _⟩ ↦ ha (by omega)
        simp only [shiftCoeff_smul, shiftCoeff_mapH, hne, ↓reduceIte, mul_zero]
      simp only [h0ne, ha, ↓reduceIte, mul_zero, zero_add, hzb0]
      by_cases hmem : (a, b) ∈ S_ad_nz
      · simp only [hmem, ↓reduceIte]
        rw [← Finset.add_sum_erase _ _ hmem]
        have hhead : shiftCoeff (μ_nz_fn (a, b) • mapH ℂ q (a + 1) b) a b m i =
            μ_nz_fn (a, b) * (m : ℂ) := by
          simp only [shiftCoeff_smul, shiftCoeff_mapH, and_self, ↓reduceIte]
        have htail : ∑ p ∈ S_ad_nz.erase (a, b),
            shiftCoeff (μ_nz_fn p • mapH ℂ q (p.1 + 1) p.2) a b m i = 0 := by
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          have hne : ¬(p.1 + 1 = a + 1 ∧ p.2 = b) := fun ⟨h1, h2⟩ ↦
            (Finset.mem_erase.mp hp).1 (Prod.ext (by omega) h2)
          simp only [shiftCoeff_smul, shiftCoeff_mapH, hne, ↓reduceIte, mul_zero]
        rw [hhead, htail, add_zero]
      · simp only [hmem, ↓reduceIte, zero_mul]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hne : ¬(p.1 + 1 = a + 1 ∧ p.2 = b) := by
          rintro ⟨h1, h2⟩
          have hp_eq : p = (a, b) := Prod.ext (by omega) h2
          exact hmem (hp_eq ▸ hp)
        simp only [shiftCoeff_smul, shiftCoeff_mapH, hne, ↓reduceIte, mul_zero]
  have hf_rem_vanish : ∀ a b m i : ℤ,
      (m + a ≠ 0 ∨ ((i + b : ℤ) : ℂ) + q ≠ 0) → shiftCoeff f_rem a b m i = 0 := by
    intro a b
    by_cases ha : a = 0
    · subst ha
      by_cases hb : b = 0
      · subst hb
        intro m i hmi
        simp only [add_zero] at hmi
        refine shift_zero_zero_unique
          (u := shiftCoeff f_rem 0 0) (v := shiftCoeff f_rem' 0 0)
          (fun m i n j ↦ ?_) ?_ ?_ ?_ m i hmi
        · have hc := shiftCoeff_constraint hf_rem' 0 0 m i n j
          simp only [add_zero] at hc
          linear_combination hc
        · dsimp [f_rem, f_id, γ₀, lam₀, μ₀]
          simp only [shiftCoeff_sub, shiftCoeff_smul, shiftCoeff_id, hfp_sc, hfh_sc,
            and_self, ↓reduceIte]
          push_cast; ring
        · dsimp [f_rem, f_id, γ₀, lam₀, μ₀]
          simp only [shiftCoeff_sub, shiftCoeff_smul, shiftCoeff_id, hfp_sc, hfh_sc,
            and_self, ↓reduceIte]
          push_cast; ring
        · dsimp [f_rem, f_id, γ₀, lam₀, μ₀]
          simp only [shiftCoeff_sub, shiftCoeff_smul, shiftCoeff_id, hfp_sc, hfh_sc,
            and_self, ↓reduceIte]
          push_cast; ring
      · intro m i hmi
        simp only [add_zero] at hmi
        refine shift_zero_nonzero_unique hb
          (u := shiftCoeff f_rem 0 b) (v := shiftCoeff f_rem' 0 b)
          (fun m i n j ↦ ?_) ?_ ?_ m i hmi
        · have hc := shiftCoeff_constraint hf_rem' 0 b m i n j
          simp only [add_zero] at hc
          exact hc
        · dsimp [f_rem, f_id]
          simp only [shiftCoeff_sub, shiftCoeff_smul, shiftCoeff_id, hfp_sc, hfh_sc,
            hb, and_false, ↓reduceIte]
          by_cases hmem : b ∈ S_b
          · simp only [hmem, ↓reduceIte]
            dsimp [lam_nz_fn, μ_z_fn]
            push_cast; ring
          · have h10 : shiftCoeff f₁ 0 b 1 0 = 0 := by
              by_contra hnz
              apply hmem
              refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ ?_, hb⟩
              have hsupp := mem_support_of_shiftCoeff_ne_zero hnz
              rw [Int.zero_add] at hsupp
              exact Finset.mem_image.mpr ⟨(1, b), hsupp, rfl⟩
            simp [hmem, h10]
        · dsimp [f_rem, f_id]
          simp only [shiftCoeff_sub, shiftCoeff_smul, shiftCoeff_id, hfp_sc, hfh_sc,
            hb, and_false, ↓reduceIte]
          by_cases hmem : b ∈ S_b
          · simp only [hmem, ↓reduceIte]
            dsimp [lam_nz_fn, μ_z_fn]
            push_cast; ring
          · have h11 : shiftCoeff f₁ 0 b 1 1 = 0 := by
              by_contra hnz
              apply hmem
              refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ ?_, hb⟩
              exact Finset.mem_image.mpr
                ⟨(1, 1 + b), mem_support_of_shiftCoeff_ne_zero hnz, by omega⟩
            simp [hmem, h11]
    · have hm1_ne0 : m₁ a ≠ 0 := by dsimp [m₁]; split_ifs <;> omega
      have hm1_nea : m₁ a + a ≠ 0 := by dsimp [m₁]; split_ifs <;> omega
      refine shift_nonzero_unique ha
        (u := shiftCoeff f_rem a b) (v := shiftCoeff f_rem' a b)
        (fun m i n j ↦ shiftCoeff_constraint hf_rem' a b m i n j)
        hj₀_0 hj₀_1 hm1_ne0 hm1_nea ?_ ?_
      · have hf1_0j0 : shiftCoeff f₁ a b 0 j₀ = 0 := by
          dsimp [f₁]
          rw [shiftCoeff_sub, hfad_sc]
          by_cases hmem : (a, b) ∈ S_ad_nz
          · simp only [hmem, ↓reduceIte]
            dsimp [β_fn]
            have ha' : (a : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ha
            push_cast
            field_simp
            ring
          · simp only [hmem, ↓reduceIte, sub_zero]
            by_contra hnz
            apply hmem
            refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _ ?_), ha⟩
            exact Finset.mem_image.mpr
              ⟨(0 + a, j₀ + b), mem_support_of_shiftCoeff_ne_zero hnz, by ext <;> simp⟩
        dsimp [f_rem, f_id]
        simp only [shiftCoeff_sub, shiftCoeff_smul, shiftCoeff_id, hfp_sc, hfh_sc,
          ha, false_and, ↓reduceIte, mul_zero, sub_zero, Int.cast_zero]
        exact hf1_0j0
      · dsimp [f_rem, f_id]
        simp only [shiftCoeff_sub, shiftCoeff_smul, shiftCoeff_id, hfp_sc, hfh_sc,
          ha, false_and, ↓reduceIte, mul_zero, sub_zero]
        by_cases hmem : (a, b) ∈ S_ad_nz
        · simp only [hmem, ↓reduceIte]
          dsimp [μ_nz_fn]
          have hm1' : ((m₁ a : ℂ)) ≠ 0 := Int.cast_ne_zero.mpr hm1_ne0
          field_simp
          ring
        · simp only [hmem, ↓reduceIte, zero_mul, sub_zero]
          dsimp [f₁]
          simp only [shiftCoeff_sub, hfad_sc, hmem, ↓reduceIte, sub_zero]
          by_contra hnz
          apply hmem
          dsimp [m₁] at hnz
          split_ifs at hnz with ha1
          · refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ ?_, ha⟩
            exact Finset.mem_image.mpr
              ⟨(2 + a, 0 + b), mem_support_of_shiftCoeff_ne_zero hnz, by ext <;> simp⟩
          · refine Finset.mem_filter.mpr
              ⟨Finset.mem_union_left _ (Finset.mem_union_right _ ?_), ha⟩
            exact Finset.mem_image.mpr
              ⟨(1 + a, 0 + b), mem_support_of_shiftCoeff_ne_zero hnz, by ext <;> simp⟩
  have hf_rem_ann : f_rem ∈ annQSubmodule ℂ (BlockLie ℂ q) := by
    rw [mem_annQSubmodule_iff]
    intro x
    rw [eq_sum_support_coord x, map_sum]
    refine Submodule.sum_mem _ fun p _ ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    change f_rem (basisL ℂ q p.1 p.2) ∈ LieAlgebra.center ℂ (BlockLie ℂ q)
    rw [LieModule.mem_maxTrivSubmodule]
    intro y
    refine ext_coord fun d' k' ↦ ?_
    rw [← lie_skew, coord_neg, coord_zero, neg_eq_zero]
    have hsupp : f_rem (basisL ℂ q p.1 p.2) =
        ∑ r ∈ (f_rem (basisL ℂ q p.1 p.2)).toFinsupp.support,
          coord (f_rem (basisL ℂ q p.1 p.2)) r.1 r.2 • basisL ℂ q r.1 r.2 :=
      eq_sum_support_coord _
    have hbr0 : ⁅f_rem (basisL ℂ q p.1 p.2), y⁆ = 0 := by
      rw [hsupp, sum_lie]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hcr_nz : coord (f_rem (basisL ℂ q p.1 p.2)) r.1 r.2 ≠ 0 := by
        rw [coord_def]
        exact Finsupp.mem_support_iff.mp hr
      have hsc_eq : coord (f_rem (basisL ℂ q p.1 p.2)) r.1 r.2 =
          shiftCoeff f_rem (r.1 - p.1) (r.2 - p.2) p.1 p.2 := by
        rw [shiftCoeff_eq_coord]
        have h1 : p.1 + (r.1 - p.1) = r.1 := by omega
        have h2 : p.2 + (r.2 - p.2) = r.2 := by omega
        rw [h1, h2]
      have hdk : r.1 = 0 ∧ (r.2 : ℂ) + q = 0 := by
        by_contra hnot
        have hor : p.1 + (r.1 - p.1) ≠ 0 ∨ (((p.2 + (r.2 - p.2) : ℤ) : ℂ)) + q ≠ 0 := by
          have h1 : p.1 + (r.1 - p.1) = r.1 := by omega
          have h2 : p.2 + (r.2 - p.2) = r.2 := by omega
          rw [h1, h2]
          tauto
        exact hcr_nz (hsc_eq.trans (hf_rem_vanish _ _ _ _ hor))
      rcases hdk with ⟨hr1, hr2⟩
      have hcent : ⁅basisL ℂ q r.1 r.2, y⁆ = 0 := by
        rw [hr1]
        have hr2_eq : r.2 = -(-r.2) := by omega
        rw [hr2_eq]
        refine eq_zero_of_linear_on_basisL (fun z ↦ ⁅basisL ℂ q 0 (-(-r.2)), z⁆)
          (by simp) (fun a b ↦ by simp [lie_add]) (fun c a ↦ by simp [lie_smul])
          (fun n j ↦ ?_) y
        rw [lie_basisL]
        have hsc0 : ((n : ℂ) * (((-(-r.2) : ℤ) : ℂ) + q) -
            ((0 : ℤ) : ℂ) * ((j : ℂ) + q)) = 0 := by
          push_cast
          linear_combination (n : ℂ) * hr2
        rw [hsc0, zero_smul]
      rw [smul_lie, hcent, smul_zero]
    rw [hbr0, coord_zero]
  have hdecomp : f = f_ad + f_id + f_p + f_h + f_rem := by
    dsimp [f_rem, f₁]; abel
  rw [hdecomp]
  exact add_mem (add_mem (add_mem (add_mem
    (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_sup_left hf_ad_mem))))
    (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_sup_right hf_id_mem)))))
    (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right hf_p_mem))))
    (Submodule.mem_sup_left (Submodule.mem_sup_right hf_h_mem)))
    (Submodule.mem_sup_right hf_rem_ann)

/-- Internal direct-sum decomposition of $\mathfrak{QDer}(\mathcal{B}(0))$ into five independent
subspaces. -/
theorem qder_blockLie_zero_eq_directSum :
    (qderLieSubalgebra ℂ (BlockLie ℂ 0)).toSubmodule =
        adNonzeroSpan 0 ⊔ idSpan 0 ⊔ pSpan 0 ⊔ hSpan 0 ⊔ annQSubmodule ℂ (BlockLie ℂ 0) ∧
      iSupIndep (qderSummands 0) :=
  ⟨le_antisymm (qder_blockLie_le_sup_of_j0 1 (by norm_num) (by norm_num))
    (qderSummands_le_qder 0), iSupIndep_qderSummands 0⟩

/-- If $q \notin \mathbb{Z}$, then $\mathfrak{QDer}(\mathcal{B}(q))$ is the internal direct sum of
the four subspaces $\langle \mathrm{ad}_{L_{d,k}} \mid d \neq 0,\ k \in \mathbb{Z} \rangle \oplus
\langle \mathrm{id} \rangle \oplus \langle p_k \rangle \oplus \langle h_{d,k} \rangle$. -/
theorem qder_blockLie_not_int_eq_directSum {q : ℂ} (hq : ∀ n : ℤ, q ≠ (n : ℂ)) :
    (qderLieSubalgebra ℂ (BlockLie ℂ q)).toSubmodule =
        adNonzeroSpan q ⊔ idSpan q ⊔ pSpan q ⊔ hSpan q ∧
      iSupIndep (qderSummandsFour q) := by
  have hj0 : ((0 : ℤ) : ℂ) + q ≠ 0 := by
    intro h0; exact hq 0 (by push_cast at h0 ⊢; linear_combination h0)
  have hj1 : (((0 + 1 : ℤ) : ℂ)) + q ≠ 0 := by
    intro h1; exact hq (-1) (by push_cast at h1 ⊢; linear_combination h1)
  have h5 := le_antisymm (qder_blockLie_le_sup_of_j0 0 hj0 hj1) (qderSummands_le_qder q)
  rw [annQ_blockLie_eq_bot_of_not_int hq, sup_bot_eq] at h5
  exact ⟨h5, iSupIndep_qderSummandsFour q⟩

/-- If $q_0 \in \mathbb{Z} \setminus \{0\}$, then $\mathfrak{QDer}(\mathcal{B}(q_0))$ is the
internal direct sum of the five subspaces
$\langle \mathrm{ad}_{L_{d,k}} \mid d \neq 0,\ k \in \mathbb{Z} \rangle \oplus \langle \mathrm{id}
\rangle \oplus \langle p_k \rangle \oplus \langle h_{d,k} \rangle \oplus
\mathrm{Ann}^{Q}(\mathcal{B}(q_0))$. -/
theorem qder_blockLie_int_ne_zero_eq_directSum {q₀ : ℤ} (hq₀ : q₀ ≠ 0) :
    (qderLieSubalgebra ℂ (BlockLie ℂ (q₀ : ℂ))).toSubmodule =
        adNonzeroSpan (q₀ : ℂ) ⊔ idSpan (q₀ : ℂ) ⊔ pSpan (q₀ : ℂ) ⊔ hSpan (q₀ : ℂ) ⊔
          annQSubmodule ℂ (BlockLie ℂ (q₀ : ℂ)) ∧
      iSupIndep (qderSummands (q₀ : ℂ)) := by
  let j₀ : ℤ := if q₀ = -1 then -1 else 0
  have hj0 : (j₀ : ℂ) + (q₀ : ℂ) ≠ 0 := by
    dsimp [j₀]
    split_ifs with h1
    · subst h1; norm_num
    · rw [Int.cast_zero, zero_add]
      exact Int.cast_ne_zero.mpr hq₀
  have hj1 : (((j₀ + 1 : ℤ) : ℂ)) + (q₀ : ℂ) ≠ 0 := by
    dsimp [j₀]
    split_ifs with h1
    · subst h1; norm_num
    · have hne : (1 : ℤ) + q₀ ≠ 0 := by omega
      exact_mod_cast hne
  exact ⟨le_antisymm (qder_blockLie_le_sup_of_j0 j₀ hj0 hj1) (qderSummands_le_qder (q₀ : ℂ)),
    iSupIndep_qderSummands (q₀ : ℂ)⟩

/-- For every `q : ℂ`, $\mathfrak{QDer}(\mathcal{B}(q))$ is the internal direct sum
$$\langle \mathrm{ad}_{L_{d,k}} \mid d \neq 0,\ k \in \mathbb{Z} \rangle \oplus \langle \mathrm{id}
\rangle \oplus \langle p_k \rangle \oplus \langle h_{d,k} \rangle \oplus
\mathrm{Ann}^{Q}(\mathcal{B}(q)).$$ -/
theorem qder_blockLie_eq_directSum (q : ℂ) :
    (qderLieSubalgebra ℂ (BlockLie ℂ q)).toSubmodule =
        adNonzeroSpan q ⊔ idSpan q ⊔ pSpan q ⊔ hSpan q ⊔ annQSubmodule ℂ (BlockLie ℂ q) ∧
      iSupIndep (qderSummands q) := by
  by_cases h_int : ∃ q₀ : ℤ, q = (q₀ : ℂ)
  · rcases h_int with ⟨q₀, rfl⟩
    by_cases hq₀ : q₀ = 0
    · subst hq₀
      rw [Int.cast_zero]
      exact qder_blockLie_zero_eq_directSum
    · exact qder_blockLie_int_ne_zero_eq_directSum hq₀
  · push Not at h_int
    refine ⟨?_, iSupIndep_qderSummands q⟩
    rw [annQ_blockLie_eq_bot_of_not_int h_int, sup_bot_eq]
    exact (qder_blockLie_not_int_eq_directSum h_int).1

/-- Submodule $\langle h_{1, k} \mid (k : \mathbb{C}) + q \neq 0 \rangle$ appearing in the inner
derivation decomposition of $\mathcal{B}(q)$. -/
noncomputable def hOneNonCentralSpan (q : ℂ) : Submodule ℂ (Module.End ℂ (BlockLie ℂ q)) :=
  Submodule.span ℂ (Set.range fun k : {k : ℤ // (k : ℂ) + q ≠ 0} ↦ mapH ℂ q 1 k.1)

/-- Definitional unfolding of `hOneNonCentralSpan`. -/
theorem hOneNonCentralSpan_def (q : ℂ) :
    hOneNonCentralSpan q =
      Submodule.span ℂ (Set.range fun k : {k : ℤ // (k : ℂ) + q ≠ 0} ↦ mapH ℂ q 1 k.1) := by
  rfl

/-- Internal direct-sum decomposition of the inner derivations of $\mathcal{B}(q)$:
$\mathrm{Inn}(\mathcal{B}(q)) = \langle \mathrm{ad}_{L_{d,k}} \mid d \neq 0 \rangle \oplus
\langle h_{1,k} \mid (k : \mathbb{C}) + q \neq 0 \rangle$. -/
theorem inn_blockLie_eq_directSum (q : ℂ) :
    (innLieSubalgebra ℂ (BlockLie ℂ q)).toSubmodule =
        adNonzeroSpan q ⊔ hOneNonCentralSpan q ∧
      Disjoint (adNonzeroSpan q) (hOneNonCentralSpan q) := by
  have hle_h : hOneNonCentralSpan q ≤ hSpan q := by
    rw [hOneNonCentralSpan, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨(1, k.1), rfl⟩
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · intro f hf
    rcases mem_innLieSubalgebra_iff.mp hf with ⟨x, rfl⟩
    rw [eq_sum_support_coord x, map_sum]
    refine Submodule.sum_mem _ fun p _ ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    by_cases hp1 : p.1 = 0
    · rcases p with ⟨d, k⟩
      dsimp at hp1
      subst hp1
      by_cases hkq : (k : ℂ) + q = 0
      · have had0 : LieAlgebra.ad ℂ (BlockLie ℂ q) (basisL ℂ q 0 k) = 0 := by
          rw [ad_basisL_zero_eq_smul_mapH, hkq, zero_smul]
        rw [had0]
        exact zero_mem _
      · rw [ad_basisL_zero_eq_smul_mapH]
        exact Submodule.mem_sup_right
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, hkq⟩, rfl⟩))
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨p, hp1⟩, rfl⟩)
  · refine sup_le ?_ ?_
    · rw [adNonzeroSpan, Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      exact ad_mem_innLieSubalgebra _
    · rw [hOneNonCentralSpan, Submodule.span_le]
      rintro _ ⟨⟨k, hk⟩, rfl⟩
      dsimp only
      rw [mapH_one_eq_inv_smul_ad hk]
      exact Submodule.smul_mem _ _ (ad_mem_innLieSubalgebra _)
  · rw [disjoint_iff]
    ext f
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨fun ⟨hf0, hf3⟩ ↦ ?_, fun hf ↦ by simp [hf]⟩
    have h0 : f + 0 + 0 + (-f) + 0 = 0 := by abel
    exact (qderSummands_eq_zero_of_sum_eq_zero hf0 (zero_mem _) (zero_mem _)
      (neg_mem (hle_h hf3)) (zero_mem _) h0).1

/-- Non-vacuity witness for `qder_blockLie_not_int_eq_directSum` (`q ∉ ℤ`) at `q = 1 / 2`. -/
theorem witness_qder_not_int_half :
    (qderLieSubalgebra ℂ (BlockLie ℂ (1 / 2 : ℂ))).toSubmodule =
        adNonzeroSpan (1 / 2) ⊔ idSpan (1 / 2) ⊔ pSpan (1 / 2) ⊔ hSpan (1 / 2) ∧
      iSupIndep (qderSummandsFour (1 / 2)) :=
  qder_blockLie_not_int_eq_directSum half_not_int

/-- Non-vacuity witness for `qder_blockLie_int_ne_zero_eq_directSum` (`q₀ ∈ ℤ*`) at `q₀ = 1`. -/
theorem witness_qder_int_one :
    (qderLieSubalgebra ℂ (BlockLie ℂ ((1 : ℤ) : ℂ))).toSubmodule =
        adNonzeroSpan ((1 : ℤ) : ℂ) ⊔ idSpan ((1 : ℤ) : ℂ) ⊔ pSpan ((1 : ℤ) : ℂ) ⊔
          hSpan ((1 : ℤ) : ℂ) ⊔ annQSubmodule ℂ (BlockLie ℂ ((1 : ℤ) : ℂ)) ∧
      iSupIndep (qderSummands ((1 : ℤ) : ℂ)) :=
  qder_blockLie_int_ne_zero_eq_directSum one_ne_zero

end MainTheorems

end Papers.arxiv_2610_12481
