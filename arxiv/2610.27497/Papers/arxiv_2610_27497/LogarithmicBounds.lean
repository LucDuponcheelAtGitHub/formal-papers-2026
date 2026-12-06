module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chance Sanford, "On a Notion of Density
   Related to Restricted Diophantine Approximation", arXiv:2610.27497,
   https://arxiv.org/abs/2610.27497. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_27497.Defs
public import Papers.arxiv_2610_27497.LogarithmicDensity

import Mathlib.NumberTheory.Bertrand

/-!
# Logarithmic Density Bounds for Diophantine Density

Formalizes Section 3 of *On a Notion of Density Related to Restricted Diophantine Approximation*
(`arXiv:2610.27497`, `main_generalized.tex`, lines 268–473),
relating Diophantine density $\delta(\mathcal{A})$ to the lower and upper logarithmic densities
$\underline{\varepsilon}(\mathcal{A})$ and $\overline{\varepsilon}(\mathcal{A})$:

- **Complement nearest-integer bound and sharpness (Lemma 1)**: counterexamples
  `not_forall_complement_bound_without_nonempty` and `not_forall_complement_bound_univ` showing
  that the complement nearest-integer bound requires $\mathcal{A}^c \cap \{v : v < q\}$ to be
  nonempty ($\mathcal{A}(q) < q - 1$, `complement_bound_nonempty_iff`), followed by the repaired
  existential and infimum bounds `exists_compl_distInt_le_of_countingFn_lt` and
  `sInf_compl_distInt_le_of_countingFn_lt` (see `README.md` for details).
- **Complement lower bound (Theorem 4)**: $1 - \overline{\varepsilon}(\mathcal{A}) \le
  \delta(\mathcal{A}^c)$ (`one_sub_upperLogDensity_le_diophantineDensity_compl` for nonempty sets
  and `one_sub_upperLogDensity_le_diophantineDensity_compl'` unconditionally).
- **Logarithmic upper bound (Theorem 5)**: $\delta(\mathcal{A}) \le
  \underline{\varepsilon}(\mathcal{A})$ via numerator-class counting and Bertrand's postulate
  (`diophantineDensity_le_lowerLogDensity` and `diophantineDensity_le_lowerLogDensity'`).
- **Complement non-simultaneity and Dirichlet-series bridge (Remarks 2–3)**: the combined sandwich
  `one_sub_upperLogDensity_compl_le_diophantineDensity_le_lowerLogDensity`, non-simultaneity
  (`lowerLogDensity_eq_one_of_one_sub_upperLogDensity_compl_pos`,
  `one_sub_upperLogDensity_compl_eq_zero_of_lowerLogDensity_lt_one`), and the Dirichlet-series
  lower bound `one_sub_sInf_summable_le_diophantineDensity_compl`.

## Main declarations

- `Papers.arxiv_2610_27497.not_forall_complement_bound_without_nonempty`,
  `Papers.arxiv_2610_27497.not_forall_complement_bound_univ`,
  `Papers.arxiv_2610_27497.complement_bound_nonempty_iff`,
  `Papers.arxiv_2610_27497.exists_compl_distInt_le_of_countingFn_lt`,
  `Papers.arxiv_2610_27497.sInf_compl_distInt_le_of_countingFn_lt`: sharpness counterexamples and
  repaired complement nearest-integer bounds.
- `Papers.arxiv_2610_27497.one_sub_upperLogDensity_le_diophantineDensity_compl`,
  `Papers.arxiv_2610_27497.one_sub_upperLogDensity_le_diophantineDensity_compl'`: lower bound for
  $\delta(\mathcal{A}^c)$ in terms of $1 - \overline{\varepsilon}(\mathcal{A})$.
- `Papers.arxiv_2610_27497.diophantineDensity_le_lowerLogDensity`,
  `Papers.arxiv_2610_27497.diophantineDensity_le_lowerLogDensity'`: upper bound for
  $\delta(\mathcal{A})$ in terms of $\underline{\varepsilon}(\mathcal{A})$.
- `Papers.arxiv_2610_27497.one_sub_upperLogDensity_compl_le_diophantineDensity_le_lowerLogDensity`,
  `Papers.arxiv_2610_27497.lowerLogDensity_eq_one_of_one_sub_upperLogDensity_compl_pos`,
  `Papers.arxiv_2610_27497.one_sub_upperLogDensity_compl_eq_zero_of_lowerLogDensity_lt_one`,
  `Papers.arxiv_2610_27497.one_sub_sInf_summable_le_diophantineDensity_compl`: sandwich bounds,
  non-simultaneity rigidity, and Dirichlet-series abscissa form.

## Source correspondence

- `main_generalized.tex` (Section 3, lines 268–473):
  - Prefix counting definition and Remark 1 (lines 271–281): `countingFn` (defined in
    `Papers.arxiv_2610_27497.LogarithmicDensity`).
  - Lemma 1 (lines 285–322): `not_forall_complement_bound_without_nonempty`,
    `not_forall_complement_bound_univ`, `complement_bound_nonempty_iff`,
    `exists_compl_distInt_le_of_countingFn_lt`, `sInf_compl_distInt_le_of_countingFn_lt`.
  - Theorem 4 (lines 324–361): `one_sub_upperLogDensity_le_diophantineDensity_compl`,
    `one_sub_upperLogDensity_le_diophantineDensity_compl'`.
  - Theorem 5 (lines 363–436): `diophantineDensity_le_lowerLogDensity`,
    `diophantineDensity_le_lowerLogDensity'`.
  - Remark 2 (lines 439–455):
    `one_sub_upperLogDensity_compl_le_diophantineDensity_le_lowerLogDensity`,
    `lowerLogDensity_eq_one_of_one_sub_upperLogDensity_compl_pos`,
    `one_sub_upperLogDensity_compl_eq_zero_of_lowerLogDensity_lt_one`.
  - Remark 3 (lines 457–472): `lowerLogDensity`, `upperLogDensity`,
    `upperLogDensity_eq_sInf_summable`, and `one_sub_sInf_summable_le_diophantineDensity_compl`.
-/

@[expose] public section

open Asymptotics Filter Set
open scoped Topology

namespace Papers.arxiv_2610_27497

/-! ### Complement Nearest-Integer Bound and Sharpness Counterexamples -/

section ComplementBound

/-- Counterexample showing that the complement nearest-integer bound fails without ensuring
$(\mathcal{A}^c \cap \{v : v < q\}).\mathrm{Nonempty}$, even when $\mathcal{A}$ is nonempty,
$\mathcal{A}^c$ is infinite, $2 \le q$, and $\gcd(p, q) = 1$: take $\mathcal{A} = \{1, 2\}$,
$p = 1$, and $q = 3$. -/
theorem not_forall_complement_bound_without_nonempty :
    ¬ ∀ (A : Set ℕ+) (p : ℤ) (q : ℕ+),
      A.Nonempty → Aᶜ.Infinite → 2 ≤ (q : ℕ) → IsCoprime p (q : ℤ) →
        ∃ v ∈ Aᶜ, (v : ℕ) < (q : ℕ) ∧
          Real.distInt ((v : ℝ) * (p : ℝ) / ((q : ℕ) : ℝ)) ≤
            ((countingFn A q : ℝ) + 1) / ((q : ℕ) : ℝ) := by
  intro h
  let A : Set ℕ+ := {1, 2}
  let p : ℤ := 1
  let q : ℕ+ := 3
  have hA : A.Nonempty := ⟨1, Set.mem_insert 1 _⟩
  have hAc : Aᶜ.Infinite := ((Set.finite_singleton (2 : ℕ+)).insert 1).infinite_compl
  have hq : 2 ≤ (q : ℕ) := by decide
  have hcop : IsCoprime p (q : ℤ) := isCoprime_one_left
  obtain ⟨v, hvAc, hvq, -⟩ := h A p q hA hAc hq hcop
  have hv_mem : v ∈ A := by
    have hv1 : 1 ≤ (v : ℕ) := v.pos
    have hv3 : (v : ℕ) < 3 := hvq
    rcases (by omega : (v : ℕ) = 1 ∨ (v : ℕ) = 2) with h1 | h2
    · exact Or.inl (PNat.coe_injective h1)
    · exact Or.inr (PNat.coe_injective h2)
  exact hvAc hv_mem

/-- Counterexample showing that the literal complement nearest-integer bound also fails for
$\mathcal{A} = \mathbb{N}^+$, $p = 1$, and $q = 2$, where $\mathcal{A}^c = \varnothing$. -/
theorem not_forall_complement_bound_univ :
    ¬ ∀ (A : Set ℕ+) (p : ℤ) (q : ℕ+), IsCoprime p (q : ℤ) →
      ∃ v ∈ Aᶜ, (v : ℕ) < (q : ℕ) ∧
        Real.distInt ((v : ℝ) * (p : ℝ) / ((q : ℕ) : ℝ)) ≤
          ((countingFn A q : ℝ) + 1) / ((q : ℕ) : ℝ) := by
  intro h
  obtain ⟨v, hv, -⟩ := h Set.univ 1 2 isCoprime_one_left
  exact hv (Set.mem_univ v)

/-- Nonemptiness of the complement prefix $\mathcal{A}^c \cap \{v \in \mathbb{N}^+ : v < q\}$ is
equivalent to the strict counting bound $\mathcal{A}(q) < q - 1$. -/
theorem complement_bound_nonempty_iff {A : Set ℕ+} {q : ℕ+} :
    (Aᶜ ∩ {v : ℕ+ | (v : ℕ) < (q : ℕ)}).Nonempty ↔ countingFn A q < (q : ℕ) - 1 := by
  have hsum := countingFn_add_countingFn_compl A (q : ℕ)
  have hpos : (Aᶜ ∩ {v : ℕ+ | (v : ℕ) < (q : ℕ)}).Nonempty ↔ 0 < countingFn Aᶜ (q : ℕ) := by
    rw [countingFn_pos_iff_exists_lt]
    constructor <;> rintro ⟨v, hv⟩ <;> exact ⟨v, hv⟩
  rw [hpos]
  omega

/-- Complement nearest-integer bound: for any subset $\mathcal{A} \subseteq \mathbb{N}^+$ and
coprime pair $(p, q) \in \mathbb{Z} \times \mathbb{N}^+$ with $\mathcal{A}(q) < q - 1$, there
exists $v \in \mathcal{A}^c$ with $v < q$ and
$\|vp/q\|_{\mathbb{Z}} \le (\mathcal{A}(q) + 1) / q$. -/
theorem exists_compl_distInt_le_of_countingFn_lt (A : Set ℕ+) (p : ℤ) (q : ℕ+)
    (hcop : IsCoprime p (q : ℤ)) (hlt : countingFn A q < (q : ℕ) - 1) :
    ∃ v ∈ Aᶜ, (v : ℕ) < (q : ℕ) ∧
      Real.distInt ((v : ℝ) * (p : ℝ) / ((q : ℕ) : ℝ)) ≤
        ((countingFn A q : ℝ) + 1) / ((q : ℕ) : ℝ) := by
  classical
  let m : ℕ := countingFn A q
  have hm_lt : m + 1 < (q : ℕ) := by
    have hq_pos : 0 < (q : ℕ) := q.pos
    change countingFn A q < (q : ℕ) - 1 at hlt
    omega
  obtain ⟨a, b, hab⟩ := hcop
  let qZ : ℤ := ((q : ℕ) : ℤ)
  have hqZ_pos : 0 < qZ := Int.natCast_pos.mpr q.pos
  have hres_pos : ∀ r : ℕ, 1 ≤ r → r ≤ m + 1 → 0 < (a * (r : ℤ)) % qZ := by
    intro r hr1 hr2
    have hr0 : 0 ≤ (a * (r : ℤ)) % qZ := Int.emod_nonneg _ hqZ_pos.ne'
    refine lt_of_le_of_ne hr0 (fun h0 ↦ ?_)
    have hdvd : qZ ∣ a * (r : ℤ) := Int.dvd_of_emod_eq_zero h0.symm
    have hdvd_r : qZ ∣ (r : ℤ) := by
      have heq : (r : ℤ) = p * (a * (r : ℤ)) + qZ * (b * (r : ℤ)) := by
        calc (r : ℤ) = (a * p + b * qZ) * (r : ℤ) := by rw [hab, one_mul]
          _ = p * (a * (r : ℤ)) + qZ * (b * (r : ℤ)) := by ring
      rw [heq]
      exact dvd_add (dvd_mul_of_dvd_right hdvd p) (dvd_mul_right qZ _)
    have hnat : (q : ℕ) ∣ r := Int.ofNat_dvd.mp hdvd_r
    have hle : (q : ℕ) ≤ r := Nat.le_of_dvd hr1 hnat
    omega
  let f : ℕ → ℕ+ := fun r ↦
    if hr : 0 < (a * (r : ℤ)) % qZ then
      ⟨((a * (r : ℤ)) % qZ).toNat, Int.pos_iff_toNat_pos.mp hr⟩
    else 1
  have hf_val : ∀ r : ℕ, 1 ≤ r → r ≤ m + 1 →
      ((f r : ℕ) : ℤ) = (a * (r : ℤ)) % qZ ∧ (f r : ℕ) < (q : ℕ) := by
    intro r hr1 hr2
    have hrpos : 0 < (a * (r : ℤ)) % qZ := hres_pos r hr1 hr2
    have hnat : (f r : ℕ) = ((a * (r : ℤ)) % qZ).toNat := by
      simp only [f, hrpos, ↓reduceDIte]
      rfl
    have hcast : ((f r : ℕ) : ℤ) = (a * (r : ℤ)) % qZ := by
      rw [hnat]
      exact Int.toNat_of_nonneg hrpos.le
    have hlt_qZ : (a * (r : ℤ)) % qZ < qZ := Int.emod_lt_of_pos _ hqZ_pos
    exact ⟨hcast, by omega⟩
  let I : Finset ℕ := Finset.Icc 1 (m + 1)
  have hf_inj : Set.InjOn f (I : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ hfeq
    simp only [Finset.mem_coe, I, Finset.mem_Icc] at hr₁ hr₂
    have h1 := (hf_val r₁ hr₁.1 hr₁.2).1
    have h2 := (hf_val r₂ hr₂.1 hr₂.2).1
    have hmod : (a * (r₁ : ℤ)) % qZ = (a * (r₂ : ℤ)) % qZ := by
      rw [← h1, ← h2, hfeq]
    have hdvd_a : qZ ∣ a * ((r₁ : ℤ) - (r₂ : ℤ)) := by
      have hsub : qZ ∣ a * (r₁ : ℤ) - a * (r₂ : ℤ) :=
        Int.modEq_iff_dvd.mp hmod.symm
      simpa [mul_sub] using hsub
    have hdvd_diff : qZ ∣ (r₁ : ℤ) - (r₂ : ℤ) := by
      have heq : (r₁ : ℤ) - (r₂ : ℤ) =
          p * (a * ((r₁ : ℤ) - (r₂ : ℤ))) + qZ * (b * ((r₁ : ℤ) - (r₂ : ℤ))) := by
        calc (r₁ : ℤ) - (r₂ : ℤ) = (a * p + b * qZ) * ((r₁ : ℤ) - (r₂ : ℤ)) := by rw [hab, one_mul]
          _ = p * (a * ((r₁ : ℤ) - (r₂ : ℤ))) + qZ * (b * ((r₁ : ℤ) - (r₂ : ℤ))) := by ring
      rw [heq]
      exact dvd_add (dvd_mul_of_dvd_right hdvd_a p) (dvd_mul_right qZ _)
    rcases le_or_gt r₁ r₂ with hle | hlt_r
    · have hnat : (q : ℕ) ∣ r₂ - r₁ := by
        refine Int.ofNat_dvd.mp ?_
        rw [Nat.cast_sub hle]
        exact dvd_neg.mp (by simpa [neg_sub] using hdvd_diff)
      rcases Nat.eq_zero_or_pos (r₂ - r₁) with h0 | hpos
      · omega
      · have hqle := Nat.le_of_dvd hpos hnat
        omega
    · have hnat : (q : ℕ) ∣ r₁ - r₂ := by
        refine Int.ofNat_dvd.mp ?_
        rw [Nat.cast_sub hlt_r.le]
        exact hdvd_diff
      have hqle := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt_r) hnat
      omega
  let S : Finset ℕ+ := I.image f
  have hS_card : S.card = m + 1 := by
    rw [Finset.card_image_of_injOn hf_inj, Nat.card_Icc]
    omega
  have hex_notMem : ∃ v ∈ S, v ∉ A := by
    by_contra! hsub
    have hset_sub : (S : Set ℕ+) ⊆ A ∩ {v : ℕ+ | (v : ℕ) < (q : ℕ)} := by
      intro v hvS
      obtain ⟨r, hrI, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hvS)
      simp only [I, Finset.mem_Icc] at hrI
      exact ⟨hsub (f r) (Finset.mem_image_of_mem f (Finset.mem_Icc.mpr hrI)),
        (hf_val r hrI.1 hrI.2).2⟩
    have hncard_le : (S : Set ℕ+).ncard ≤ (A ∩ {v : ℕ+ | (v : ℕ) < (q : ℕ)}).ncard :=
      Set.ncard_le_ncard hset_sub ((finite_setOf_val_lt (q : ℕ)).subset Set.inter_subset_right)
    rw [Set.ncard_coe_finset, hS_card, ← countingFn_def] at hncard_le
    omega
  obtain ⟨v, hvS, hvNotA⟩ := hex_notMem
  obtain ⟨r, hrI, rfl⟩ := Finset.mem_image.mp hvS
  simp only [I, Finset.mem_Icc] at hrI
  obtain ⟨hfr_mod, hfr_lt⟩ := hf_val r hrI.1 hrI.2
  have hdvd_vp : qZ ∣ ((f r : ℕ) : ℤ) * p - (r : ℤ) := by
    have hsub : qZ ∣ a * (r : ℤ) - (a * (r : ℤ)) % qZ :=
      ⟨(a * (r : ℤ)) / qZ, by linarith [Int.mul_ediv_add_emod (a * (r : ℤ)) qZ]⟩
    have hdvd1 : qZ ∣ ((f r : ℕ) : ℤ) - a * (r : ℤ) := by
      rw [hfr_mod]
      simpa [neg_sub] using dvd_neg.mpr hsub
    have heq : ((f r : ℕ) : ℤ) * p - (r : ℤ) =
        (((f r : ℕ) : ℤ) - a * (r : ℤ)) * p - qZ * (b * (r : ℤ)) := by
      calc ((f r : ℕ) : ℤ) * p - (r : ℤ)
          = ((f r : ℕ) : ℤ) * p - (a * p + b * qZ) * (r : ℤ) := by rw [hab, one_mul]
        _ = (((f r : ℕ) : ℤ) - a * (r : ℤ)) * p - qZ * (b * (r : ℤ)) := by ring
    rw [heq]
    exact dvd_sub (dvd_mul_of_dvd_left hdvd1 p) (dvd_mul_right qZ _)
  obtain ⟨k, hk⟩ := hdvd_vp
  have hq_pos : (0 : ℝ) < ((q : ℕ) : ℝ) := by exact_mod_cast q.pos
  have hdiv : ((f r : ℕ) : ℝ) * (p : ℝ) / ((q : ℕ) : ℝ) =
      (r : ℝ) / ((q : ℕ) : ℝ) + (k : ℝ) := by
    have hkR : ((f r : ℕ) : ℝ) * (p : ℝ) - (r : ℝ) = ((q : ℕ) : ℝ) * (k : ℝ) := by
      exact_mod_cast hk
    field_simp [hq_pos.ne']
    linarith
  refine ⟨f r, hvNotA, hfr_lt, ?_⟩
  rw [hdiv, Real.distInt_add_intCast]
  calc Real.distInt ((r : ℝ) / ((q : ℕ) : ℝ))
      ≤ |(r : ℝ) / ((q : ℕ) : ℝ) - ((0 : ℤ) : ℝ)| := Real.distInt_le_abs_sub_int _ 0
    _ = (r : ℝ) / ((q : ℕ) : ℝ) := by
        rw [Int.cast_zero, sub_zero, abs_of_nonneg (by positivity)]
    _ ≤ ((m : ℝ) + 1) / ((q : ℕ) : ℝ) := by
        gcongr
        exact_mod_cast hrI.2

/-- Infimum form of the complement nearest-integer bound: for any $\mathcal{A} \subseteq
\mathbb{N}^+$ and coprime pair $(p, q) \in \mathbb{Z} \times \mathbb{N}^+$ with
$\mathcal{A}(q) < q - 1$, the infimum of $\|vp/q\|_{\mathbb{Z}}$ over $v \in \mathcal{A}^c$ with
$v < q$ is at most $(\mathcal{A}(q) + 1) / q$. -/
theorem sInf_compl_distInt_le_of_countingFn_lt (A : Set ℕ+) (p : ℤ) (q : ℕ+)
    (hcop : IsCoprime p (q : ℤ)) (hlt : countingFn A q < (q : ℕ) - 1) :
    sInf ((fun v : ℕ+ ↦ Real.distInt ((v : ℝ) * (p : ℝ) / ((q : ℕ) : ℝ))) ''
      {v : ℕ+ | v ∈ Aᶜ ∧ (v : ℕ) < (q : ℕ)}) ≤
      ((countingFn A q : ℝ) + 1) / ((q : ℕ) : ℝ) := by
  obtain ⟨v, hvAc, hvq, hdist⟩ := exists_compl_distInt_le_of_countingFn_lt A p q hcop hlt
  have hbdd : BddBelow ((fun v : ℕ+ ↦ Real.distInt ((v : ℝ) * (p : ℝ) / ((q : ℕ) : ℝ))) ''
      {v : ℕ+ | v ∈ Aᶜ ∧ (v : ℕ) < (q : ℕ)}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨w, _, rfl⟩
    exact Real.distInt_nonneg _
  exact (csInf_le hbdd ⟨v, ⟨hvAc, hvq⟩, rfl⟩).trans hdist

end ComplementBound

/-! ### Complement Lower Bound on Diophantine Density -/

section DeltaLowerBound

/-- Lower bound on the Diophantine density of the complement: for every nonempty subset
$\mathcal{A} \subseteq \mathbb{N}^+$,
$1 - \overline{\varepsilon}(\mathcal{A}) \le \delta(\mathcal{A}^c)$. -/
theorem one_sub_upperLogDensity_le_diophantineDensity_compl {A : Set ℕ+} (hA : A.Nonempty) :
    1 - upperLogDensity A ≤ diophantineDensity Aᶜ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  by_cases hε_ge : 1 - upperLogDensity A ≤ ε
  · linarith [diophantineDensity_nonneg Aᶜ]
  · push Not at hε_ge
    let τ : ℝ := upperLogDensity A + ε
    have hτ_gt : upperLogDensity A < τ := lt_add_of_pos_right _ hε
    have hτ_lt : τ < 1 := by linarith
    have hdiff_pos : 0 < 1 - τ := sub_pos.mpr hτ_lt
    have hO : (fun q : ℕ ↦ (countingFn A q : ℝ)) =O[atTop] fun q : ℕ ↦ (q : ℝ) ^ τ :=
      isBigO_rpow_of_upperLogDensity_lt hτ_gt
    obtain ⟨C, hCpos, hC⟩ := hO.exists_pos
    have hpow_lim : Tendsto (fun q : ℕ ↦ 2 * C * (q : ℝ) ^ (-(1 - τ))) atTop (𝓝 0) := by
      have hp := (tendsto_rpow_neg_atTop hdiff_pos).comp tendsto_natCast_atTop_atTop
      simpa only [Function.comp_def, mul_zero] using hp.const_mul (2 * C)
    have hinv_lim : Tendsto (fun q : ℕ ↦ (1 : ℝ) / (q : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hsum_lim :
        Tendsto (fun q : ℕ ↦ 2 * C * (q : ℝ) ^ (-(1 - τ)) + 1 / (q : ℝ)) atTop (𝓝 0) := by
      simpa only [add_zero] using hpow_lim.add hinv_lim
    have hev : ∀ᶠ q : ℕ in atTop,
        ‖(countingFn A q : ℝ)‖ ≤ C * ‖(q : ℝ) ^ τ‖ ∧
        0 < countingFn A q ∧
        2 * C * (q : ℝ) ^ (-(1 - τ)) + 1 / (q : ℝ) < 1 :=
      hC.bound.and ((eventually_countingFn_pos hA).and (hsum_lim.eventually (gt_mem_nhds one_pos)))
    obtain ⟨Q, hQ⟩ := eventually_atTop.mp hev
    let q₀ : ℕ+ := ⟨max Q 2, by omega⟩
    have hexp : IsDiophantineExp Aᶜ (1 - τ) := by
      refine ⟨2 * C, q₀, fun p q hcop hq ↦ ?_⟩
      have hq_ge_Q : Q ≤ (q : ℕ) := (le_max_left Q 2).trans hq
      obtain ⟨hqC, hcpos, hsmall⟩ := hQ (q : ℕ) hq_ge_Q
      have hq_pos : (0 : ℝ) < ((q : ℕ) : ℝ) := by exact_mod_cast q.pos
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
        Real.norm_of_nonneg (Real.rpow_nonneg hq_pos.le τ)] at hqC
      have hc1 : (1 : ℝ) ≤ (countingFn A q : ℝ) := by exact_mod_cast hcpos
      have hmul_small : 2 * C * ((q : ℕ) : ℝ) ^ τ + 1 < ((q : ℕ) : ℝ) := by
        have h1 : (2 * C * ((q : ℕ) : ℝ) ^ (-(1 - τ)) + 1 / ((q : ℕ) : ℝ)) * ((q : ℕ) : ℝ) <
            1 * ((q : ℕ) : ℝ) := mul_lt_mul_of_pos_right hsmall hq_pos
        have hpow_mul : ((q : ℕ) : ℝ) ^ (-(1 - τ)) * ((q : ℕ) : ℝ) = ((q : ℕ) : ℝ) ^ τ := by
          calc ((q : ℕ) : ℝ) ^ (-(1 - τ)) * ((q : ℕ) : ℝ)
              = ((q : ℕ) : ℝ) ^ (-(1 - τ)) * ((q : ℕ) : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = ((q : ℕ) : ℝ) ^ (-(1 - τ) + 1) := (Real.rpow_add hq_pos _ _).symm
            _ = ((q : ℕ) : ℝ) ^ τ := by ring_nf
        have hlhs : (2 * C * ((q : ℕ) : ℝ) ^ (-(1 - τ)) + 1 / ((q : ℕ) : ℝ)) * ((q : ℕ) : ℝ) =
            2 * C * ((q : ℕ) : ℝ) ^ τ + 1 := by
          rw [add_mul, mul_assoc, hpow_mul, one_div_mul_cancel hq_pos.ne']
        linarith
      have hc_lt_real : (countingFn A q : ℝ) < ((q : ℕ) : ℝ) - 1 := by
        have h2c : (countingFn A q : ℝ) ≤ 2 * C * ((q : ℕ) : ℝ) ^ τ := by
          have hrpow_nonneg : 0 ≤ C * ((q : ℕ) : ℝ) ^ τ :=
            mul_nonneg hCpos.le (Real.rpow_nonneg hq_pos.le τ)
          linarith
        linarith
      have hc_lt_nat : countingFn A q < (q : ℕ) - 1 := by
        have hcast : ((countingFn A q : ℝ)) < (((q : ℕ) - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub q.pos, Nat.cast_one]
          exact hc_lt_real
        exact_mod_cast hcast
      obtain ⟨v, hvAc, hvq, hdist⟩ := exists_compl_distInt_le_of_countingFn_lt A p q hcop hc_lt_nat
      refine ⟨v, hvAc, hvq, hdist.trans ?_⟩
      have hnum : (countingFn A q : ℝ) + 1 ≤ 2 * C * ((q : ℕ) : ℝ) ^ τ := by
        calc (countingFn A q : ℝ) + 1 ≤ 2 * (countingFn A q : ℝ) := by linarith
          _ ≤ 2 * (C * ((q : ℕ) : ℝ) ^ τ) := by linarith
          _ = 2 * C * ((q : ℕ) : ℝ) ^ τ := by ring
      calc ((countingFn A q : ℝ) + 1) / ((q : ℕ) : ℝ)
          ≤ (2 * C * ((q : ℕ) : ℝ) ^ τ) / ((q : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hnum hq_pos.le
        _ = (2 * C) * ((q : ℕ) : ℝ) ^ (-(1 - τ)) := by
            rw [mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hq_pos]
            congr 2
            ring
    have hle := le_diophantineDensity hexp
    linarith

/-- Unconditional lower bound $1 - \overline{\varepsilon}(\mathcal{A}) \le \delta(\mathcal{A}^c)$
for every subset $\mathcal{A} \subseteq \mathbb{N}^+$ (including $\mathcal{A} = \varnothing$). -/
theorem one_sub_upperLogDensity_le_diophantineDensity_compl' (A : Set ℕ+) :
    1 - upperLogDensity A ≤ diophantineDensity Aᶜ := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rw [upperLogDensity_empty, sub_zero, Set.compl_empty, diophantineDensity_univ]
  · exact one_sub_upperLogDensity_le_diophantineDensity_compl hA

end DeltaLowerBound

/-! ### Logarithmic Upper Bound on Diophantine Density -/

section DeltaUpperBound

private lemma card_filter_mul_distInt_le {q : ℕ} (hqp : Nat.Prime q) {v : ℕ+}
    (hv_lt : (v : ℕ) < q) (B : ℝ) :
    ((Finset.Ico 1 q).filter (fun p : ℕ ↦ Real.distInt ((v : ℝ) * (p : ℝ) / (q : ℝ)) ≤ B)).card ≤
      ((Finset.Ico 1 q).filter (fun r : ℕ ↦ Real.distInt ((r : ℝ) / (q : ℝ)) ≤ B)).card := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqp.pos
  have hv_pos : 0 < (v : ℕ) := v.pos
  have hv_cop : Nat.Coprime (v : ℕ) q := by
    refine (hqp.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_).symm
    have hle := Nat.le_of_dvd hv_pos hdvd
    omega
  refine Finset.card_le_card_of_injOn (fun p ↦ ((v : ℕ) * p) % q) (fun p hp ↦ ?_)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hp ⊢
    rcases hp with ⟨⟨hp1, _⟩, hdist⟩
    have hndvd_vp : ¬ q ∣ (v : ℕ) * p := by
      intro hdvd
      rcases hqp.dvd_mul.mp hdvd with hdv | hdp
      · have := Nat.le_of_dvd hv_pos hdv
        omega
      · have := Nat.le_of_dvd hp1 hdp
        omega
    have hmod_ne : ((v : ℕ) * p) % q ≠ 0 := fun h0 ↦ hndvd_vp (Nat.dvd_of_mod_eq_zero h0)
    refine ⟨⟨Nat.pos_of_ne_zero hmod_ne, Nat.mod_lt _ hqp.pos⟩, ?_⟩
    have hdecomp : (v : ℕ) * p = q * (((v : ℕ) * p) / q) + ((v : ℕ) * p) % q :=
      (Nat.div_add_mod ((v : ℕ) * p) q).symm
    have hcast : (v : ℝ) * (p : ℝ) =
        (q : ℝ) * ((((v : ℕ) * p) / q : ℕ) : ℝ) + ((((v : ℕ) * p) % q : ℕ) : ℝ) := by
      exact_mod_cast hdecomp
    have hdiv : (v : ℝ) * (p : ℝ) / (q : ℝ) =
        ((((v : ℕ) * p) % q : ℕ) : ℝ) / (q : ℝ) + (((((v : ℕ) * p) / q : ℕ) : ℤ) : ℝ) := by
      calc (v : ℝ) * (p : ℝ) / (q : ℝ)
          = ((q : ℝ) * ((((v : ℕ) * p) / q : ℕ) : ℝ) +
              ((((v : ℕ) * p) % q : ℕ) : ℝ)) / (q : ℝ) := by rw [hcast]
        _ = ((((v : ℕ) * p) % q : ℕ) : ℝ) / (q : ℝ) +
              (((((v : ℕ) * p) / q : ℕ) : ℤ) : ℝ) := by
            rw [Int.cast_natCast]
            field_simp [hq_pos.ne']
            ring
    rw [hdiv, Real.distInt_add_intCast] at hdist
    exact hdist
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hp₁ hp₂
    have hmod : p₁ ≡ p₂ [MOD q] := Nat.ModEq.cancel_left_of_coprime hv_cop.symm heq
    exact hmod.eq_of_lt_of_lt hp₁.1.2 hp₂.1.2

private lemma card_filter_distInt_div_le {C δ : ℝ} (hC : 0 ≤ C) {q : ℕ} (hq : 0 < q) :
    (((Finset.Ico 1 q).filter (fun r : ℕ ↦
        Real.distInt ((r : ℝ) / (q : ℝ)) ≤ C * (q : ℝ) ^ (-δ))).card : ℝ) ≤
      2 * C * (q : ℝ) ^ (1 - δ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  let K : ℕ := Nat.floor (C * (q : ℝ) ^ (1 - δ))
  let R : Finset ℕ := (Finset.Ico 1 q).filter fun r ↦
    Real.distInt ((r : ℝ) / (q : ℝ)) ≤ C * (q : ℝ) ^ (-δ)
  have hR_sub : R ⊆ Finset.Icc 1 K ∪ (Finset.Icc 1 K).image (fun j ↦ q - j) := by
    intro r hr
    simp only [R, Finset.mem_filter, Finset.mem_Ico] at hr
    rcases hr with ⟨⟨hr1, hrq⟩, hdist⟩
    obtain ⟨k, hk⟩ := Real.exists_int_distInt_eq ((r : ℝ) / (q : ℝ))
    have hhalf := Real.distInt_le_half ((r : ℝ) / (q : ℝ))
    rw [hk] at hdist hhalf
    have hr_pos : (0 : ℝ) < (r : ℝ) / (q : ℝ) := div_pos (by exact_mod_cast hr1) hq_pos
    have hr_lt : (r : ℝ) / (q : ℝ) < 1 := (div_lt_one hq_pos).mpr (by exact_mod_cast hrq)
    have hbounds := abs_le.mp hhalf
    have hk_gt : (-1 : ℤ) < k := by exact_mod_cast (by linarith : (-1 : ℝ) < (k : ℝ))
    have hk_lt : k < (2 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < 2)
    have hpow_mul : (q : ℝ) ^ (-δ) * (q : ℝ) = (q : ℝ) ^ (1 - δ) := by
      calc (q : ℝ) ^ (-δ) * (q : ℝ)
          = (q : ℝ) ^ (-δ) * (q : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (q : ℝ) ^ (-δ + 1) := (Real.rpow_add hq_pos _ _).symm
        _ = (q : ℝ) ^ (1 - δ) := by ring_nf
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simp only [Int.cast_zero, sub_zero, abs_of_pos hr_pos] at hdist
      have hr_le : (r : ℝ) ≤ C * (q : ℝ) ^ (1 - δ) := by
        have hmul := mul_le_mul_of_nonneg_right hdist hq_pos.le
        rw [div_mul_cancel₀ _ hq_pos.ne', mul_assoc, hpow_mul] at hmul
        exact hmul
      exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hr1, Nat.le_floor hr_le⟩)
    · have h1r : |(r : ℝ) / (q : ℝ) - ((1 : ℤ) : ℝ)| = 1 - (r : ℝ) / (q : ℝ) := by
        rw [Int.cast_one, abs_of_nonpos (by linarith)]
        ring
      rw [h1r] at hdist
      have hqr_le : ((q - r : ℕ) : ℝ) ≤ C * (q : ℝ) ^ (1 - δ) := by
        have hmul := mul_le_mul_of_nonneg_right hdist hq_pos.le
        rw [sub_mul, one_mul, div_mul_cancel₀ _ hq_pos.ne', mul_assoc, hpow_mul] at hmul
        rw [Nat.cast_sub hrq.le]
        exact hmul
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q - r, ?_, by omega⟩)
      exact Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor hqr_le⟩
  have hcard_nat : R.card ≤ 2 * K := by
    calc R.card ≤ (Finset.Icc 1 K ∪ (Finset.Icc 1 K).image (fun j ↦ q - j)).card :=
          Finset.card_le_card hR_sub
      _ ≤ (Finset.Icc 1 K).card + ((Finset.Icc 1 K).image (fun j ↦ q - j)).card :=
          Finset.card_union_le _ _
      _ ≤ (Finset.Icc 1 K).card + (Finset.Icc 1 K).card :=
          Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * K := by rw [Nat.card_Icc]; omega
  have hK_le : (K : ℝ) ≤ C * (q : ℝ) ^ (1 - δ) :=
    Nat.floor_le (mul_nonneg hC (Real.rpow_nonneg hq_pos.le _))
  have hcard_real : (R.card : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast hcard_nat
  linarith

private lemma rpow_le_countingFn_of_prime {A : Set ℕ+} {δ C : ℝ} (hCpos : 0 < C)
    {q : ℕ} (hqp : Nat.Prime q)
    (hq : ∀ p : ℤ, IsCoprime p (q : ℤ) →
      ∃ v ∈ A, (v : ℕ) < q ∧ Real.distInt ((v : ℝ) * (p : ℝ) / (q : ℝ)) ≤ C * (q : ℝ) ^ (-δ)) :
    (q : ℝ) ^ δ ≤ 4 * C * (countingFn A q : ℝ) := by
  classical
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqp.pos
  let S : Finset ℕ+ := ((finite_setOf_val_lt q).subset (Set.inter_subset_right (s := A))).toFinset
  have hS_mem : ∀ v : ℕ+, v ∈ S ↔ v ∈ A ∧ (v : ℕ) < q := fun v ↦ by
    simp only [S, Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_ofPred_eq]
  have hS_card : S.card = countingFn A q := by
    rw [countingFn_def]
    exact (Set.ncard_eq_toFinset_card _ _).symm
  let P : ℕ+ → Finset ℕ := fun v ↦
    (Finset.Ico 1 q).filter fun p ↦
      Real.distInt ((v : ℝ) * (p : ℝ) / (q : ℝ)) ≤ C * (q : ℝ) ^ (-δ)
  have hcover : Finset.Ico 1 q ⊆ S.biUnion P := by
    intro p hp
    simp only [Finset.mem_Ico] at hp
    have hndvd : ¬ q ∣ p := fun hdvd ↦ by
      have hle := Nat.le_of_dvd hp.1 hdvd
      omega
    have hcop : IsCoprime (p : ℤ) (q : ℤ) := by
      rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_natCast]
      exact (hqp.coprime_iff_not_dvd.mpr hndvd).symm
    obtain ⟨v, hvA, hvq, hdist⟩ := hq (p : ℤ) hcop
    refine Finset.mem_biUnion.mpr ⟨v, (hS_mem v).mpr ⟨hvA, hvq⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hp, hdist⟩
  let R : Finset ℕ := (Finset.Ico 1 q).filter fun r ↦
    Real.distInt ((r : ℝ) / (q : ℝ)) ≤ C * (q : ℝ) ^ (-δ)
  have hP_le_R : ∀ v ∈ S, (P v).card ≤ R.card := fun v hvS ↦
    card_filter_mul_distInt_le hqp ((hS_mem v).mp hvS).2 _
  have hR_card : (R.card : ℝ) ≤ 2 * C * (q : ℝ) ^ (1 - δ) :=
    card_filter_distInt_div_le hCpos.le hqp.pos
  have hsum_nat : q - 1 ≤ countingFn A q * R.card := by
    calc q - 1 = (Finset.Ico 1 q).card := by rw [Nat.card_Ico]
      _ ≤ (S.biUnion P).card := Finset.card_le_card hcover
      _ ≤ ∑ v ∈ S, (P v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ S, R.card := Finset.sum_le_sum hP_le_R
      _ = S.card * R.card := by rw [Finset.sum_const, smul_eq_mul]
      _ = countingFn A q * R.card := by rw [hS_card]
  have hsum_real : (q : ℝ) - 1 ≤ (countingFn A q : ℝ) * (2 * C * (q : ℝ) ^ (1 - δ)) := by
    have h1 : ((q - 1 : ℕ) : ℝ) ≤ ((countingFn A q * R.card : ℕ) : ℝ) := by
      exact_mod_cast hsum_nat
    rw [Nat.cast_sub hqp.one_lt.le, Nat.cast_one, Nat.cast_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hR_card (Nat.cast_nonneg _))
  have hhalf_q : (q : ℝ) / 2 ≤ (q : ℝ) - 1 := by
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.two_le
    linarith
  have hpow_pos : 0 < (q : ℝ) ^ (δ - 1) := Real.rpow_pos_of_pos hq_pos _
  have hmul := mul_le_mul_of_nonneg_right (hhalf_q.trans hsum_real) hpow_pos.le
  have hlhs : (q : ℝ) / 2 * (q : ℝ) ^ (δ - 1) = (1 / 2 : ℝ) * (q : ℝ) ^ δ := by
    calc (q : ℝ) / 2 * (q : ℝ) ^ (δ - 1)
        = (1 / 2 : ℝ) * ((q : ℝ) ^ (1 : ℝ) * (q : ℝ) ^ (δ - 1)) := by
            rw [Real.rpow_one]; ring
      _ = (1 / 2 : ℝ) * (q : ℝ) ^ (1 + (δ - 1)) := by rw [Real.rpow_add hq_pos]
      _ = (1 / 2 : ℝ) * (q : ℝ) ^ δ := by ring_nf
  have hrhs : (countingFn A q : ℝ) * (2 * C * (q : ℝ) ^ (1 - δ)) * (q : ℝ) ^ (δ - 1) =
      2 * C * (countingFn A q : ℝ) := by
    calc (countingFn A q : ℝ) * (2 * C * (q : ℝ) ^ (1 - δ)) * (q : ℝ) ^ (δ - 1)
        = 2 * C * (countingFn A q : ℝ) * ((q : ℝ) ^ (1 - δ) * (q : ℝ) ^ (δ - 1)) := by ring
      _ = 2 * C * (countingFn A q : ℝ) * (q : ℝ) ^ ((1 - δ) + (δ - 1)) := by
          rw [Real.rpow_add hq_pos]
      _ = 2 * C * (countingFn A q : ℝ) := by
          rw [show (1 - δ) + (δ - 1) = 0 by ring, Real.rpow_zero, mul_one]
  linarith

private lemma rpow_isBigO_countingFn_of_isDiophantineExp {A : Set ℕ+} {δ : ℝ} (hδ : 0 ≤ δ)
    (hexp : IsDiophantineExp A δ) :
    (fun n : ℕ ↦ (n : ℝ) ^ δ) =O[atTop] fun n : ℕ ↦ (countingFn A n : ℝ) := by
  obtain ⟨C, hCpos, q₀, hq₀_two, hq₀⟩ := hexp.exists_pos_const
  refine IsBigO.of_bound (4 * C * (2 : ℝ) ^ δ) ?_
  filter_upwards [eventually_ge_atTop (2 * (q₀ : ℕ))] with N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hN_pos.le δ),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  let m : ℕ := N / 2
  have hm_ge : (q₀ : ℕ) ≤ m := by omega
  obtain ⟨q, hqp, hmq, hq2m⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have hqq₀ : (q₀ : ℕ) ≤ q := by omega
  have hq_le_N : q ≤ N := by omega
  have hN_lt_2q : N < 2 * q := by omega
  have hhalf : (N : ℝ) / 2 ≤ (q : ℝ) := by
    have hcast : (N : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hN_lt_2q.le
    linarith
  have hrpow_le : (N : ℝ) ^ δ ≤ (2 : ℝ) ^ δ * (q : ℝ) ^ δ := by
    have hpow : ((N : ℝ) / 2) ^ δ ≤ (q : ℝ) ^ δ :=
      Real.rpow_le_rpow (by positivity) hhalf hδ
    have hsplit : ((N : ℝ) / 2) ^ δ = (2 : ℝ) ^ (-δ) * (N : ℝ) ^ δ := by
      rw [div_eq_mul_inv, Real.mul_rpow hN_pos.le (by positivity),
        Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, mul_comm]
    rw [hsplit] at hpow
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ δ := Real.rpow_pos_of_pos zero_lt_two δ
    have hmul := mul_le_mul_of_nonneg_left hpow h2pos.le
    have hcancel : (2 : ℝ) ^ δ * ((2 : ℝ) ^ (-δ) * (N : ℝ) ^ δ) = (N : ℝ) ^ δ := by
      rw [← mul_assoc, ← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero, one_mul]
    linarith
  have hq_bound : (q : ℝ) ^ δ ≤ 4 * C * (countingFn A q : ℝ) :=
    rpow_le_countingFn_of_prime hCpos hqp fun p hcop ↦ hq₀ p ⟨q, hqp.pos⟩ hcop hqq₀
  have hc_mono : (countingFn A q : ℝ) ≤ (countingFn A N : ℝ) := by
    exact_mod_cast countingFn_mono_right A hq_le_N
  calc (N : ℝ) ^ δ ≤ (2 : ℝ) ^ δ * (q : ℝ) ^ δ := hrpow_le
    _ ≤ (2 : ℝ) ^ δ * (4 * C * (countingFn A q : ℝ)) :=
        mul_le_mul_of_nonneg_left hq_bound (by positivity)
    _ ≤ (2 : ℝ) ^ δ * (4 * C * (countingFn A N : ℝ)) := by
        gcongr
    _ = 4 * C * (2 : ℝ) ^ δ * (countingFn A N : ℝ) := by ring

/-- Upper bound on Diophantine density: for every nonempty subset $\mathcal{A} \subseteq
\mathbb{N}^+$, $\delta(\mathcal{A}) \le \underline{\varepsilon}(\mathcal{A})$. -/
theorem diophantineDensity_le_lowerLogDensity {A : Set ℕ+} (hA : A.Nonempty) :
    diophantineDensity A ≤ lowerLogDensity A := by
  rw [diophantineDensity_eq_sSup_of_nonempty hA]
  refine csSup_le ⟨0, isDiophantineExp_zero_of_nonempty hA⟩ fun δ hδ ↦ ?_
  rcases le_or_gt δ 0 with hδ0 | hδ0
  · exact hδ0.trans (lowerLogDensity_nonneg A)
  · exact le_lowerLogDensity_of_rpow_isBigO
      (rpow_isBigO_countingFn_of_isDiophantineExp hδ0.le hδ)

/-- Unconditional upper bound $\delta(\mathcal{A}) \le \underline{\varepsilon}(\mathcal{A})$
for every subset $\mathcal{A} \subseteq \mathbb{N}^+$ (including $\mathcal{A} = \varnothing$). -/
theorem diophantineDensity_le_lowerLogDensity' (A : Set ℕ+) :
    diophantineDensity A ≤ lowerLogDensity A := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rw [diophantineDensity_empty, lowerLogDensity_empty]
  · exact diophantineDensity_le_lowerLogDensity hA

end DeltaUpperBound

/-! ### Sandwich Bounds, Complement Non-Simultaneity, and Dirichlet Series -/

section Remarks

/-- Combined logarithmic-density sandwich for every subset $\mathcal{A} \subseteq \mathbb{N}^+$:
$1 - \overline{\varepsilon}(\mathcal{A}^c) \le \delta(\mathcal{A}) \le
\underline{\varepsilon}(\mathcal{A})$. -/
theorem one_sub_upperLogDensity_compl_le_diophantineDensity_le_lowerLogDensity (A : Set ℕ+) :
    1 - upperLogDensity Aᶜ ≤ diophantineDensity A ∧
      diophantineDensity A ≤ lowerLogDensity A :=
  ⟨by simpa only [compl_compl] using one_sub_upperLogDensity_le_diophantineDensity_compl' Aᶜ,
    diophantineDensity_le_lowerLogDensity' A⟩

/-- If the complement lower bound for $\mathcal{A}$ is strictly positive, i.e.
$0 < 1 - \overline{\varepsilon}(\mathcal{A}^c)$, then the logarithmic upper bound collapses to
$\underline{\varepsilon}(\mathcal{A}) = 1$. -/
theorem lowerLogDensity_eq_one_of_one_sub_upperLogDensity_compl_pos {A : Set ℕ+}
    (h : 0 < 1 - upperLogDensity Aᶜ) : lowerLogDensity A = 1 :=
  lowerLogDensity_eq_one_of_upperLogDensity_compl_lt_one (sub_pos.mp h)

/-- If the logarithmic upper bound for $\mathcal{A}$ is nontrivial, i.e.
$\underline{\varepsilon}(\mathcal{A}) < 1$, then the complement lower bound vanishes:
$1 - \overline{\varepsilon}(\mathcal{A}^c) = 0$. -/
theorem one_sub_upperLogDensity_compl_eq_zero_of_lowerLogDensity_lt_one {A : Set ℕ+}
    (h : lowerLogDensity A < 1) : 1 - upperLogDensity Aᶜ = 0 := by
  rw [upperLogDensity_compl_eq_one_of_lowerLogDensity_lt_one h, sub_self]

/-- Dirichlet-series abscissa form of the complement lower bound:
$1 - \inf\{\nu > 0 : \sum_{a \in \mathcal{A}} a^{-\nu} < \infty\} \le
\delta(\mathcal{A}^c)$. -/
theorem one_sub_sInf_summable_le_diophantineDensity_compl (A : Set ℕ+) :
    1 - sInf {ν : ℝ | 0 < ν ∧ Summable (fun a : A ↦ ((a : ℕ) : ℝ) ^ (-ν))} ≤
      diophantineDensity Aᶜ := by
  rw [← upperLogDensity_eq_sInf_summable A]
  exact one_sub_upperLogDensity_le_diophantineDensity_compl' A

end Remarks

end Papers.arxiv_2610_27497
