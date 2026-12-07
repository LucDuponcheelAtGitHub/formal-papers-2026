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

public import Papers.arxiv_2607_02377.GaloisFoundations
import Mathlib.Tactic

/-!
# Galois Connection Duality, Evasiveness, and Wei-Type Partition (`arXiv:2607.02377v4`)

Formalization of Subsections 3.6--3.12 of Jianhua Zheng, Yang Xu, Yidan Chen, Haibin Kan, and
Guangyue Han, *Generalized Rank Weight and Extended Generalized Poset Weight Defined For Codes
Over Rings: A Galois Connection Approach* (`arXiv:2607.02377v4`), proved under standard Lean
axioms.

## Main declarations

- **Order-duality between $\varphi$ and $\tau$**: `dual_le_iff`, `le_dual_iff`, `left_le_iff`,
  `le_left_iff`.
- **Generalized Singleton equality and MDS discrepancy**:
  `left_eq_generalized_singleton_of_ge_mul`, `left_eq_generalized_singleton_iff_le_dual`,
  `dual_eq_div_add_two_iff_isLeast`, `dual_le_div_iff_left_le_sub_div`.
- **Near-extremal and quasi-extremal weight regimes**: `dual_one_le_div_and_div_le`,
  `apply_one_dual_one_eq_pair`, `dvd_and_apply_one_add_dual_one_eq_iff`,
  `profile_and_weight_of_add_eq_m`, `profile_and_weight_of_dvd_of_add_eq_m`,
  `apply_one_add_dual_one_eq_add_one_iff`, `profile_and_weight_of_add_ge_m_add_one`,
  `apply_one_add_dual_one_ge_add_one_iff`.
- **Evasive property and Wei-type duality**: `IsEvasiveGalois`, `isEvasiveGalois_self_iff`,
  `le_and_isEvasiveGalois_sub_of_isEvasiveGalois`, `isEvasiveGalois_iff_le_dual`,
  `isEvasiveGalois_self_iff_le_dual_one`, `weiSetA`, `weiSetB`,
  `weiSetA_inter_weiSetB_eq_empty`, `weiSetA_union_weiSetB_eq_Icc`.

## Source correspondence

- Subsection 3.6: Theorem 3.5 (`dual_le_iff`, `le_dual_iff`, `left_le_iff`, `le_left_iff`).
- Subsection 3.7: Theorem 3.6 (`left_eq_generalized_singleton_of_ge_mul`,
  `left_eq_generalized_singleton_iff_le_dual`) and Corollary 3.1
  (`dual_eq_div_add_two_iff_isLeast`).
- Subsection 3.8: Proposition 3.5 (`dual_le_div_iff_left_le_sub_div`).
- Subsection 3.9: Proposition 3.6 (`dual_one_le_div_and_div_le`,
  `apply_one_add_dual_one_le_of_dvd_of_ne`, `eq_mul_of_apply_one_add_dual_one_eq`), Corollary 3.2
  (`apply_one_dual_one_eq_pair`), Corollary 3.3 (`dvd_and_apply_one_add_dual_one_eq_iff`),
  Theorem 3.7 (`profile_and_weight_of_add_eq_m`), and Theorem 3.8
  (`profile_and_weight_of_dvd_of_add_eq_m`).
- Subsection 3.10: Theorem 3.9 (`apply_one_add_dual_one_eq_add_one_iff`), Theorem 3.10
  (`profile_and_weight_of_add_ge_m_add_one`), and Proposition 3.7
  (`apply_one_add_dual_one_ge_add_one_iff`).
- Subsection 3.11: Definition 3.1 (`IsEvasiveGalois`), Proposition 3.8
  (`apply_le_sub_of_mul_add_one_le`, `isEvasiveGalois_self_iff`,
  `le_and_isEvasiveGalois_sub_of_isEvasiveGalois`), Theorem 3.11 (`isEvasiveGalois_iff_le_dual`),
  and Corollary 3.4 (`isEvasiveGalois_self_iff_le_dual_one`).
- Subsection 3.12: Theorem 3.12 (`weiSetA`, `weiSetB`, `weiSetA_inter_weiSetB_eq_empty`,
  `weiSetA_union_weiSetB_eq_Icc`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_02377

/-! ### Mutual order-duality between $\varphi$ and $\tau$ -/

section DualityTheorem

variable {k m w : ℤ} {φ ψ τ : ℤ → ℤ}

/-- Upper bound characterization of the dual lower adjoint $\tau(c) \le l$ in terms of $\varphi$
for $c \in [0, w m - k]$ and $l \in \mathbb{Z}$. -/
theorem dual_le_iff (hk : 0 ≤ k) (hw : 0 < w)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ)
    (hτ : IsIntGaloisConnection (Set.Icc 0 (w * m - k)) (Set.Icc 0 m) τ (dualProfile m w k ψ)) :
    ∀ c ∈ Set.Icc 0 (w * m - k), ∀ l : ℤ,
      τ c ≤ l ↔ c ≤ w * l ∧ (w * l - k + 1 ≤ c → φ (c + k - w * l) ≤ m - l) := by
  intro c hc l
  rcases hτ.mapsTo_left hc with ⟨hτc0, hτcm⟩
  rcases hc with ⟨hc0, hcwmk⟩
  by_cases hl0 : l < 0
  · have hwl : w * l < 0 := Int.mul_neg_of_pos_of_neg hw hl0
    exact ⟨fun _ ↦ by omega, fun ⟨h1, _⟩ ↦ by omega⟩
  · by_cases hlm : m < l
    · have hwl1 : w * m < w * l := Int.mul_lt_mul_of_pos_left hlm hw
      have hwl2 : w * (m + 1) ≤ w * l := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      exact ⟨fun _ ↦ ⟨by linarith, fun _ ↦ by linarith⟩, fun _ ↦ by omega⟩
    · have hl_mem : l ∈ Set.Icc 0 m := ⟨by omega, by omega⟩
      have hml_mem : m - l ∈ Set.Icc 0 m := ⟨by omega, by omega⟩
      rcases h.mapsTo_right hml_mem with ⟨hψml0, hψmlk⟩
      rw [hτ.le_iff_le ⟨hc0, hcwmk⟩ hl_mem, dualProfile_apply]
      refine ⟨fun hle ↦ ⟨by linarith, fun hge ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
      · exact (h.le_iff_le ⟨by omega, by omega⟩ hml_mem).mpr (by linarith)
      · by_cases hge : w * l - k + 1 ≤ c
        · have hψ_ge := (h.le_iff_le ⟨by omega, by omega⟩ hml_mem).mp (h2 hge)
          linarith
        · linarith

/-- Lower bound characterization of the dual lower adjoint $l \le \tau(c)$ in terms of $\varphi$
for $c \in [0, w m - k]$ and $l \in \mathbb{Z}$. -/
theorem le_dual_iff (hk : 0 ≤ k) (hw : 0 < w)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ)
    (hτ : IsIntGaloisConnection (Set.Icc 0 (w * m - k)) (Set.Icc 0 m) τ (dualProfile m w k ψ)) :
    ∀ c ∈ Set.Icc 0 (w * m - k), ∀ l : ℤ,
      l ≤ τ c ↔ w * (l - 1) - k + 1 ≤ c ∧
        (c ≤ w * (l - 1) → m - l + 2 ≤ φ (c - w * (l - 1) + k)) := by
  intro c hc l
  have h1 := dual_le_iff hk hw h hτ c hc (l - 1)
  have h2 : l ≤ τ c ↔ ¬ (τ c ≤ l - 1) := by omega
  rw [h2, h1]
  have heq : c + k - w * (l - 1) = c - w * (l - 1) + k := by ring
  rw [heq]
  refine ⟨fun hnot ↦ ⟨?_, fun hcle ↦ ?_⟩, fun ⟨hge, himp⟩ ⟨hcle, himp2⟩ ↦ ?_⟩
  · by_contra hlt; exact hnot ⟨by linarith, fun _ ↦ by omega⟩
  · by_contra hlt; exact hnot ⟨hcle, fun _ ↦ by omega⟩
  · have := himp hcle; have := himp2 hge; omega

/-- Upper bound characterization of the primal lower adjoint $\varphi(a) \le b$ in terms of
$\tau$ for $a \in [0, k]$ and $b \in \mathbb{Z}$. -/
theorem left_le_iff (hk : 0 ≤ k) (hm : 0 ≤ m) (hw : 0 < w)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) (hψ0 : ψ 0 = 0)
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w)
    (hτ : IsIntGaloisConnection (Set.Icc 0 (w * m - k)) (Set.Icc 0 m) τ (dualProfile m w k ψ)) :
    ∀ a ∈ Set.Icc 0 k, ∀ b : ℤ,
      φ a ≤ b ↔ a ≤ w * b ∧ (k + 1 - w * (m - b) ≤ a → τ (a + w * (m - b) - k) ≤ m - b) := by
  intro a ha b
  have hk' : 0 ≤ w * m - k := by have := le_mul_of_step_bound hk hm h hψ0 hstep; omega
  have heq1 : w * m - (w * m - k) = k := by ring
  have heq2 : dualProfile m w (w * m - k) (dualProfile m w k ψ) = ψ :=
    funext (dualProfile_dualProfile m w k ψ)
  have h' : IsIntGaloisConnection (Set.Icc 0 (w * m - (w * m - k))) (Set.Icc 0 m)
      φ (dualProfile m w (w * m - k) (dualProfile m w k ψ)) := by rwa [heq1, heq2]
  have ha' : a ∈ Set.Icc 0 (w * m - (w * m - k)) := by rwa [heq1]
  have hdual := dual_le_iff hk' hw hτ h' a ha' b
  have heq3 : w * b - (w * m - k) + 1 = k + 1 - w * (m - b) := by ring
  have heq4 : a + (w * m - k) - w * b = a + w * (m - b) - k := by ring
  rwa [heq3, heq4] at hdual

/-- Lower bound characterization of the primal lower adjoint $b \le \varphi(a)$ in terms of
$\tau$ for $a \in [0, k]$ and $b \in \mathbb{Z}$. -/
theorem le_left_iff (hk : 0 ≤ k) (hm : 0 ≤ m) (hw : 0 < w)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) (hψ0 : ψ 0 = 0)
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w)
    (hτ : IsIntGaloisConnection (Set.Icc 0 (w * m - k)) (Set.Icc 0 m) τ (dualProfile m w k ψ)) :
    ∀ a ∈ Set.Icc 0 k, ∀ b : ℤ,
      b ≤ φ a ↔ k + 1 - w * (m - b + 1) ≤ a ∧
        (a ≤ w * (b - 1) → m - b + 2 ≤ τ (a + w * (m - b + 1) - k)) := by
  intro a ha b
  have hk' : 0 ≤ w * m - k := by have := le_mul_of_step_bound hk hm h hψ0 hstep; omega
  have heq1 : w * m - (w * m - k) = k := by ring
  have heq2 : dualProfile m w (w * m - k) (dualProfile m w k ψ) = ψ :=
    funext (dualProfile_dualProfile m w k ψ)
  have h' : IsIntGaloisConnection (Set.Icc 0 (w * m - (w * m - k))) (Set.Icc 0 m)
      φ (dualProfile m w (w * m - k) (dualProfile m w k ψ)) := by rwa [heq1, heq2]
  have ha' : a ∈ Set.Icc 0 (w * m - (w * m - k)) := by rwa [heq1]
  have hdual := le_dual_iff hk' hw hτ h' a ha' b
  have heq3 : w * (b - 1) - (w * m - k) + 1 = k + 1 - w * (m - b + 1) := by ring
  have heq4 : a - w * (b - 1) + (w * m - k) = a + w * (m - b + 1) - k := by ring
  rwa [heq3, heq4] at hdual

end DualityTheorem

/-! ### Necessary and sufficient conditions for attaining the generalized Singleton bound -/

section GeneralizedSingletonEquality

variable {k m w : ℤ} {φ ψ τ : ℤ → ℤ}

private lemma modEq_singleton_arg_eq {k m w γ a : ℤ} (hw : 0 < w) (hmod : a ≡ γ [ZMOD w]) :
    a + w * (m - (m - (k - a) / w) + 1) - k =
      ⌈((k - γ + 1 : ℤ) : ℚ) / (w : ℚ)⌉ * w - k + γ := by
  rw [ceil_div_eq_add_sub_one_div (k - γ + 1) hw]
  rcases Int.ModEq.dvd hmod.symm with ⟨q, hq⟩
  have ha_eq : a = γ + w * q := by linarith
  have hka : k - a = (k - γ) + w * (-q) := by linarith
  have hdiv1 : (k - a) / w = (k - γ) / w - q := by
    rw [hka, Int.add_mul_ediv_left (k - γ) (-q) (by omega)]; ring
  have hkgw : k - γ + 1 + w - 1 = (k - γ) + w * 1 := by ring
  have hdiv2 : (k - γ + 1 + w - 1) / w = (k - γ) / w + 1 := by
    rw [hkgw, Int.add_mul_ediv_left (k - γ) 1 (by omega)]
  rw [hdiv1, hdiv2, ha_eq]; ring

/-- When $k \ge w(m - 1) + \gamma$ with $\gamma \in [1, w]$, every $a \in [0, k]$ congruent to
$\gamma$ modulo $w$ satisfies $\varphi(a) = m - (k - a) / w$. -/
theorem left_eq_generalized_singleton_of_ge_mul (hk : 0 ≤ k) (hm : 0 ≤ m) (hw : 0 < w)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) (hψ0 : ψ 0 = 0)
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w) :
    ∀ γ ∈ Set.Icc 1 w, w * (m - 1) + γ ≤ k →
      ∀ a ∈ Set.Icc 0 k, a ≡ γ [ZMOD w] → φ a = m - (k - a) / w := by
  intro γ ⟨hγ1, hγw⟩ hkγ a ha hmod
  have hτ := isIntGaloisConnection_dualWeight hk hm h hψ0 hstep
  have hup := generalized_singleton_bound hk hm hw h hψ0 hstep a ha
  have hlow : m - (k - a) / w ≤ φ a := by
    rw [le_left_iff hk hm hw h hψ0 hstep hτ a ha (m - (k - a) / w)]
    have hmodw : (k - a) % w < w := Int.emod_lt_of_pos (k - a) hw
    have hdiv : w * ((k - a) / w) + (k - a) % w = k - a := Int.mul_ediv_add_emod (k - a) w
    refine ⟨by linarith, fun hale ↦ ?_⟩
    exfalso
    have harg := modEq_singleton_arg_eq (m := m) (k := k) hw hmod
    rw [ceil_div_eq_add_sub_one_div (k - γ + 1) hw] at harg
    have hge : m ≤ (k - γ + 1 + w - 1) / w := (le_div_iff_mul_le hw).mpr (by linarith)
    have hmul := Int.mul_le_mul_of_nonneg_right hge (by omega : 0 ≤ w)
    linarith
  omega

/-- Dual lower-bound criterion characterizing $\varphi(a) = m - (k - a) / w$ for
$a \equiv \gamma \pmod w$ when $k \le w(m - 1) + \gamma - 1$. -/
theorem left_eq_generalized_singleton_iff_le_dual (hk : 0 ≤ k) (hm : 0 ≤ m) (hw : 0 < w)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) (hψ0 : ψ 0 = 0)
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w)
    (hτ : IsIntGaloisConnection (Set.Icc 0 (w * m - k)) (Set.Icc 0 m) τ (dualProfile m w k ψ)) :
    ∀ γ ∈ Set.Icc 1 w, k ≤ w * (m - 1) + γ - 1 →
      ∀ a ∈ Set.Icc 0 k, a ≡ γ [ZMOD w] →
        (φ a = m - (k - a) / w ↔
          (k - a) / w + 2 ≤ τ (⌈((k - γ + 1 : ℤ) : ℚ) / (w : ℚ)⌉ * w - k + γ)) := by
  intro γ ⟨hγ1, hγw⟩ hkγ a ha hmod
  have hup := generalized_singleton_bound hk hm hw h hψ0 hstep a ha
  have hiff : φ a = m - (k - a) / w ↔ m - (k - a) / w ≤ φ a := by omega
  rw [hiff, le_left_iff hk hm hw h hψ0 hstep hτ a ha (m - (k - a) / w)]
  have hmodw : (k - a) % w < w := Int.emod_lt_of_pos (k - a) hw
  have hdiv : w * ((k - a) / w) + (k - a) % w = k - a := Int.mul_ediv_add_emod (k - a) w
  have h1 : k + 1 - w * (m - (m - (k - a) / w) + 1) ≤ a := by linarith
  have harg := modEq_singleton_arg_eq (m := m) (k := k) hw hmod
  have h2 : a ≤ w * (m - (k - a) / w - 1) := by
    have hle : ⌈((k - γ + 1 : ℤ) : ℚ) / (w : ℚ)⌉ ≤ m - 1 := (ceil_div_le_iff hw).mpr (by linarith)
    have hmul := Int.mul_le_mul_of_nonneg_right hle (by omega : 0 ≤ w)
    linarith
  have heq : m - (m - (k - a) / w) + 2 = (k - a) / w + 2 := by ring
  rw [harg, heq]
  exact ⟨fun ⟨_, himp⟩ ↦ himp h2, fun hge ↦ ⟨h1, fun _ ↦ hge⟩⟩

/-- Dual weight equality characterizing the least index $a \equiv \gamma \pmod w$ in $[0, k]$ at
which $\varphi$ attains the generalized Singleton bound. -/
theorem dual_eq_div_add_two_iff_isLeast (hk : 0 ≤ k) (hm : 0 ≤ m) (hw : 0 < w)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) (hψ0 : ψ 0 = 0)
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w)
    (hτ : IsIntGaloisConnection (Set.Icc 0 (w * m - k)) (Set.Icc 0 m) τ (dualProfile m w k ψ)) :
    ∀ γ ∈ Set.Icc 1 w, k ≤ w * (m - 1) + γ - 1 →
      ∀ a ∈ Set.Icc 0 k, a ≡ γ [ZMOD w] →
        (τ (⌈((k - γ + 1 : ℤ) : ℚ) / (w : ℚ)⌉ * w - k + γ) = (k - a) / w + 2 ↔
          φ a = m - (k - a) / w ∧
            IsLeast {c ∈ Set.Icc 0 k | c ≡ γ [ZMOD w] ∧ φ c = m - (k - c) / w} a) := by
  intro γ hγ hkγ a ⟨ha0, hak⟩ hmod
  have ha : a ∈ Set.Icc 0 k := ⟨ha0, hak⟩
  have hiff_a :=
    left_eq_generalized_singleton_iff_le_dual hk hm hw h hψ0 hstep hτ γ hγ hkγ a ha hmod
  set c₀ := ⌈((k - γ + 1 : ℤ) : ℚ) / (w : ℚ)⌉ * w - k + γ
  change φ a = m - (k - a) / w ↔ (k - a) / w + 2 ≤ τ c₀ at hiff_a
  refine ⟨fun hθ ↦ ?_, fun ⟨hφa, hleast⟩ ↦ ?_⟩
  · have hφa : φ a = m - (k - a) / w := hiff_a.mpr (by omega)
    refine ⟨hφa, ⟨ha, hmod, hφa⟩, ?_⟩
    rintro c ⟨hc, hmodc, hφc⟩
    have hθ_ge : (k - c) / w + 2 ≤ τ c₀ :=
      (left_eq_generalized_singleton_iff_le_dual hk hm hw h hψ0 hstep hτ γ hγ hkγ c hc hmodc).mp
        hφc
    rcases Int.ModEq.dvd (hmod.trans hmodc.symm) with ⟨q, hq⟩
    have hka : k - a = (k - c) + w * q := by linarith
    have hdiv_eq : (k - a) / w = (k - c) / w + q := by
      rw [hka, Int.add_mul_ediv_left (k - c) q (by omega)]
    have hca0 : 0 ≤ w * q := Int.mul_nonneg (by omega) (by omega)
    omega
  · have hge : (k - a) / w + 2 ≤ τ c₀ := hiff_a.mp hφa
    suffices hle : τ c₀ ≤ (k - a) / w + 2 by omega
    by_cases haw : w ≤ a
    · have haw_mem : a - w ∈ Set.Icc 0 k := ⟨by omega, by omega⟩
      have hmod_aw : a - w ≡ γ [ZMOD w] := (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩).trans hmod
      have hne : φ (a - w) ≠ m - (k - (a - w)) / w := fun heq ↦ by
        have := hleast.2 ⟨haw_mem, hmod_aw, heq⟩; omega
      have hnot_ge : ¬ ((k - (a - w)) / w + 2 ≤ τ c₀) := fun hge_aw ↦
        hne ((left_eq_generalized_singleton_iff_le_dual hk hm hw h hψ0 hstep hτ
          γ hγ hkγ (a - w) haw_mem hmod_aw).mpr hge_aw)
      have hdiv_aw : (k - (a - w)) / w = (k - a) / w + 1 := by
        have heq : k - (a - w) = (k - a) + w * 1 := by ring
        rw [heq, Int.add_mul_ediv_left (k - a) 1 (by omega)]
      omega
    · rcases hγ with ⟨hγ1, hγw⟩
      have ha_le_γ : a ≤ γ := by
        rcases Int.ModEq.dvd hmod.symm with ⟨q, hq⟩
        have hq_le : q ≤ 0 := by
          by_contra hgt
          have h1 := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ q) (by omega : 0 ≤ w)
          linarith
        have h2 : w * q ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hq_le
        linarith
      have hc0_eq : c₀ = w - (k - γ) % w := by
        dsimp [c₀]
        rw [ceil_div_eq_add_sub_one_div (k - γ + 1) hw]
        have heq : k - γ + 1 + w - 1 = (k - γ) + w * 1 := by ring
        rw [heq, Int.add_mul_ediv_left (k - γ) 1 (by omega)]
        have hdiv := Int.mul_ediv_add_emod (k - γ) w
        linarith
      have hmod0 : 0 ≤ (k - γ) % w := Int.emod_nonneg (k - γ) (by omega)
      have hmodw : (k - γ) % w < w := Int.emod_lt_of_pos (k - γ) hw
      have hle_m1 : ⌈((k - γ + 1 : ℤ) : ℚ) / (w : ℚ)⌉ ≤ m - 1 :=
        (ceil_div_le_iff hw).mpr (by linarith)
      have hmul_m1 := Int.mul_le_mul_of_nonneg_right hle_m1 (by omega : 0 ≤ w)
      have hc0_mem : c₀ ∈ Set.Icc 0 (w * m - k) := ⟨by omega, by dsimp [c₀]; linarith⟩
      have hbd := dual_generalized_singleton_bound_div hk hm hw h hψ0 hstep hτ c₀ hc0_mem
      have hdiv_c0 : (k + c₀ + w - 1) / w = (k - γ) / w + 2 := by
        rw [hc0_eq]
        have hdiv := Int.mul_ediv_add_emod (k - γ) w
        have heq : k + (w - (k - γ) % w) + w - 1 = (γ + w - 1) + w * ((k - γ) / w + 1) := by
          linarith
        rw [heq, Int.add_mul_ediv_left (γ + w - 1) ((k - γ) / w + 1) (by omega)]
        have hγw1 : (γ + w - 1) / w = 1 := by
          rw [← ceil_div_eq_add_sub_one_div γ hw]
          exact le_antisymm ((ceil_div_le_iff hw).mpr (by linarith))
            ((le_ceil_div_iff hw).mpr (by linarith))
        omega
      have hdiv_mono : (k - γ) / w ≤ (k - a) / w := Int.ediv_le_ediv hw (by omega)
      omega

end GeneralizedSingletonEquality

/-! ### MDS discrepancy invariance -/

section MdsDiscrepancy

variable {k m w : ℤ} {φ ψ τ : ℤ → ℤ}

/-- When $w \mid k$, $\tau(c) \le k / w$ if and only if $\varphi(c) \le m - k / w$ for every
$c \in [1, \min(k, w m - k)]$. -/
theorem dual_le_div_iff_left_le_sub_div (hk : 0 ≤ k) (hw : 0 < w)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ)
    (hτ : IsIntGaloisConnection (Set.Icc 0 (w * m - k)) (Set.Icc 0 m) τ (dualProfile m w k ψ))
    (hdvd : w ∣ k) :
    ∀ c ∈ Set.Icc 1 (min k (w * m - k)), τ c ≤ k / w ↔ φ c ≤ m - k / w := by
  intro c ⟨hc1, hcmin⟩
  have hck : c ≤ k := le_trans hcmin (min_le_left _ _)
  have hcwmk : c ≤ w * m - k := le_trans hcmin (min_le_right _ _)
  have hwk : w * (k / w) = k := Int.mul_ediv_cancel' hdvd
  rw [dual_le_iff hk hw h hτ c ⟨by omega, hcwmk⟩ (k / w), hwk]
  have heq : c + k - k = c := by ring
  rw [heq]
  exact ⟨fun ⟨_, himp⟩ ↦ himp (by omega), fun hle ↦ ⟨hck, fun _ ↦ hle⟩⟩

end MdsDiscrepancy

/-! ### Near-extremal regime $\varphi(1) + \tau(1) = m$ -/

section NearSingletonSum

variable {k m w : ℤ} {φ ψ τ : ℤ → ℤ}

/-- When $w \mid k$ and $\varphi(1) + \tau(1) \ne m + 2$, one has
$\tau(1) \le k / w \le m - \varphi(1)$. -/
theorem dual_one_le_div_and_div_le (hk1 : 1 ≤ k) (hm : 0 ≤ m) (hw : 0 < w) (hkm : k ≤ w * m - 1)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) (hψ0 : ψ 0 = 0)
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w)
    (hτ : IsIntGaloisConnection (Set.Icc 0 (w * m - k)) (Set.Icc 0 m) τ (dualProfile m w k ψ))
    (hdvd : w ∣ k) (hne : φ 1 + τ 1 ≠ m + 2) : τ 1 ≤ k / w ∧ k / w ≤ m - φ 1 := by
  have hwk : w * (k / w) = k := Int.mul_ediv_cancel' hdvd
  have hbd := mul_dual_one_sub_one_le_and_le_mul hk1 hm hkm h hψ0 hstep hτ
  have hiff := singleton_eq_iff_dual_singleton_eq_and_add_eq hk1 hm hw hkm h hψ0 hstep hτ
  have hne1 : k ≠ w * (m - φ 1 + 1) := fun heq ↦ hne (hiff.2.mp (hiff.1.mp heq))
  have hne2 : k ≠ w * (τ 1 - 1) := fun heq ↦ hne (hiff.2.mp heq)
  have h1 : τ 1 - 1 ≤ k / w := le_of_mul_le_mul_left (by linarith [hbd.1]) hw
  have h2 : k / w ≤ m - φ 1 + 1 := le_of_mul_le_mul_left (by linarith [hbd.2]) hw
  have h1_ne : k / w ≠ τ 1 - 1 := fun heq ↦ hne2 (by rw [← hwk, heq])
  have h2_ne : k / w ≠ m - φ 1 + 1 := fun heq ↦ hne1 (by rw [← hwk, heq])
  omega

/-- When $w \mid k$ and $\varphi(1) + \tau(1) \ne m + 2$, one has $\varphi(1) + \tau(1) \le m$. -/
theorem apply_one_add_dual_one_le_of_dvd_of_ne (hk1 : 1 ≤ k) (hm : 0 ≤ m) (hw : 0 < w)
    (hkm : k ≤ w * m - 1) (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ)
    (hψ0 : ψ 0 = 0) (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w)
    (hτ : IsIntGaloisConnection (Set.Icc 0 (w * m - k)) (Set.Icc 0 m) τ (dualProfile m w k ψ))
    (hdvd : w ∣ k) (hne : φ 1 + τ 1 ≠ m + 2) : φ 1 + τ 1 ≤ m := by
  have h1 := dual_one_le_div_and_div_le hk1 hm hw hkm h hψ0 hstep hτ hdvd hne
  omega

/-- When $w \mid k$ and $\varphi(1) + \tau(1) = m$, one has
$k = w \tau(1) = w(m - \varphi(1))$. -/
theorem eq_mul_of_apply_one_add_dual_one_eq (hk1 : 1 ≤ k) (hm : 0 ≤ m) (hw : 0 < w)
    (hkm : k ≤ w * m - 1) (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ)
    (hψ0 : ψ 0 = 0) (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w)
    (hτ : IsIntGaloisConnection (Set.Icc 0 (w * m - k)) (Set.Icc 0 m) τ (dualProfile m w k ψ))
    (hdvd : w ∣ k) (hsum : φ 1 + τ 1 = m) : k = w * τ 1 ∧ k = w * (m - φ 1) := by
  have h1 := dual_one_le_div_and_div_le hk1 hm hw hkm h hψ0 hstep hτ hdvd (by omega)
  have hwk : w * (k / w) = k := Int.mul_ediv_cancel' hdvd
  have hkw : k / w = τ 1 := by omega
  have hkw2 : k / w = m - φ 1 := by omega
  exact ⟨by rw [← hwk, hkw], by rw [← hwk, hkw2]⟩

/-- Classification of the pair $(\varphi(1), \tau(1))$ when $\varphi(1) + \tau(1) = m$. -/
theorem apply_one_dual_one_eq_pair (hk1 : 1 ≤ k) (hm : 0 ≤ m) (hw : 0 < w) (hkm : k ≤ w * m - 1)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) (hψ0 : ψ 0 = 0)
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w)
    (hτ : IsIntGaloisConnection (Set.Icc 0 (w * m - k)) (Set.Icc 0 m) τ (dualProfile m w k ψ))
    (hsum : φ 1 + τ 1 = m) :
    (φ 1 = m - ⌈(k : ℚ) / (w : ℚ)⌉ ∧ τ 1 = ⌈(k : ℚ) / (w : ℚ)⌉) ∨
      (φ 1 = m - k / w ∧ τ 1 = k / w) := by
  have hbd := mul_dual_one_sub_one_le_and_le_mul hk1 hm hkm h hψ0 hstep hτ
  have hiff := singleton_eq_iff_dual_singleton_eq_and_add_eq hk1 hm hw hkm h hψ0 hstep hτ
  have hne1 : k ≠ w * (m - φ 1 + 1) := fun heq ↦ by have := hiff.2.mp (hiff.1.mp heq); omega
  have hne2 : k ≠ w * (τ 1 - 1) := fun heq ↦ by have := hiff.2.mp heq; omega
  have he_le : τ 1 ≤ ⌈(k : ℚ) / (w : ℚ)⌉ := (le_ceil_div_iff hw).mpr (by omega)
  have hd_le : φ 1 ≤ m - k / w := by
    by_contra hgt
    have h1 : w * (m - φ 1 + 1) ≤ k := (le_div_iff_mul_le hw).mp (by omega)
    omega
  have hceil_le : ⌈(k : ℚ) / (w : ℚ)⌉ ≤ k / w + 1 := by
    rw [ceil_div_le_iff hw]
    have hdiv := Int.mul_ediv_add_emod k w
    have hmod : k % w < w := Int.emod_lt_of_pos k hw
    linarith
  omega

/-- Characterization of $w \mid k$ and $\varphi(1) + \tau(1) = m$ in terms of $\varphi(1)$ and
$\varphi(w + 1)$. -/
theorem dvd_and_apply_one_add_dual_one_eq_iff (hk1 : 1 ≤ k) (hm : 0 ≤ m) (hw : 0 < w)
    (hkm : k ≤ w * m - 1) (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ)
    (hψ0 : ψ 0 = 0) (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w)
    (hτ : IsIntGaloisConnection (Set.Icc 0 (w * m - k)) (Set.Icc 0 m) τ (dualProfile m w k ψ)) :
    (w ∣ k ∧ φ 1 + τ 1 = m) ↔ (k = w * (m - φ 1) ∧ (φ 1 ≤ m - 2 → φ (w + 1) = φ 1 + 2)) := by
  have hk0 : 0 ≤ k := by omega
  have h1wmk : (1 : ℤ) ∈ Set.Icc 0 (w * m - k) := ⟨by omega, by omega⟩
  refine ⟨fun ⟨hdvd, hsum⟩ ↦ ?_, fun ⟨hkeq, himp⟩ ↦ ?_⟩
  · have hkeq := (eq_mul_of_apply_one_add_dual_one_eq hk1 hm hw hkm h hψ0 hstep hτ hdvd hsum).2
    refine ⟨hkeq, fun hd_le ↦ ?_⟩
    have hge : m - φ 1 ≤ τ 1 := by omega
    rw [le_dual_iff hk0 hw h hτ 1 h1wmk (m - φ 1)] at hge
    have hle_w : (1 : ℤ) ≤ w * (m - φ 1 - 1) := by
      have := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ m - φ 1 - 1) (by omega : 0 ≤ w)
      linarith
    have hφ_ge := hge.2 hle_w
    have heq1 : 1 - w * (m - φ 1 - 1) + k = w + 1 := by linarith
    have heq2 : m - (m - φ 1) + 2 = φ 1 + 2 := by ring
    rw [heq1, heq2] at hφ_ge
    have hw1_mem : w + 1 ∈ Set.Icc 0 k := by
      have := Int.mul_le_mul_of_nonneg_left (by omega : 2 ≤ m - φ 1) (by omega : 0 ≤ w)
      exact ⟨by omega, by linarith⟩
    have hφ_le := generalized_singleton_bound hk0 hm hw h hψ0 hstep (w + 1) hw1_mem
    have hdiv : (k - (w + 1)) / w = m - φ 1 - 2 := by
      have heq3 : k - (w + 1) = (w - 1) + w * (m - φ 1 - 2) := by linarith
      rw [heq3, Int.add_mul_ediv_left (w - 1) (m - φ 1 - 2) (by omega)]
      have hw1_div : (w - 1) / w = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
      omega
    omega
  · have hdvd : w ∣ k := ⟨m - φ 1, hkeq⟩
    have hiff := singleton_eq_iff_dual_singleton_eq_and_add_eq hk1 hm hw hkm h hψ0 hstep hτ
    have hne : φ 1 + τ 1 ≠ m + 2 := fun heq ↦ by
      have hkeq2 := hiff.1.mpr (hiff.2.mpr heq)
      linarith
    have hsum_le := apply_one_add_dual_one_le_of_dvd_of_ne hk1 hm hw hkm h hψ0 hstep hτ hdvd hne
    have he1 : 1 ≤ τ 1 := one_le_dual_apply_one hk0 hm hkm h hτ
    refine ⟨hdvd, ?_⟩
    by_cases hd_le : φ 1 ≤ m - 2
    · have hφw1 := himp hd_le
      have hge : m - φ 1 ≤ τ 1 := by
        rw [le_dual_iff hk0 hw h hτ 1 h1wmk (m - φ 1)]
        have heq1 : 1 - w * (m - φ 1 - 1) + k = w + 1 := by linarith
        rw [heq1]
        exact ⟨by linarith, fun _ ↦ by omega⟩
      omega
    · omega

/-- Explicit formulas for $\psi$ and $\varphi$ in terms of
$\theta = \max \{a \in [1, k] \mid \varphi(a) = \varphi(1)\}$ when $\varphi(1) + \tau(1) = m$. -/
theorem profile_and_weight_of_add_eq_m (hk1 : 1 ≤ k) (hm : 0 ≤ m) (hw : 0 < w)
    (hkm : k ≤ w * m - 1) (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ)
    (hψ0 : ψ 0 = 0) (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w)
    (hτ : IsIntGaloisConnection (Set.Icc 0 (w * m - k)) (Set.Icc 0 m) τ (dualProfile m w k ψ))
    (hsum : φ 1 + τ 1 = m) :
    let θ := sSup {a ∈ Set.Icc 1 k | φ a = φ 1}
    ψ (φ 1) = θ ∧ (∀ t ∈ Set.Icc (φ 1 + 1) m, ψ t = k - w * (m - t)) ∧
      (∀ c ∈ Set.Icc 1 θ, φ c = φ 1) ∧
      (∀ a ∈ Set.Icc (θ + 1) k, φ a = m - (k - a) / w) := by
  have hk0 : 0 ≤ k := by omega
  have h1k : (1 : ℤ) ∈ Set.Icc 0 k := ⟨by omega, hk1⟩
  have hd_mem : φ 1 ∈ Set.Icc 0 m := h.mapsTo_left h1k
  have hd1 : 1 ≤ φ 1 := one_le_apply_one_left hk1 hm h hψ0
  have h1_le_ψd : 1 ≤ ψ (φ 1) := h.le_right_left h1k
  have hset_eq : {a ∈ Set.Icc 1 k | φ a = φ 1} = Set.Icc 1 (ψ (φ 1)) := by
    have hfib := fiber_left_eq_Icc h (φ 1) ⟨hd1, hd_mem.2⟩
    have hd1_zero : ψ (φ 1 - 1) = 0 := by
      have hmem : φ 1 - 1 ∈ Set.Icc 0 (φ 1 - 1) := ⟨by omega, le_rfl⟩
      rw [← zero_fiber_right_eq_Icc hk1 h] at hmem
      exact hmem.2
    rw [hd1_zero, zero_add] at hfib
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    have hiff : (0 ≤ a ∧ a ≤ k) ∧ φ a = φ 1 ↔ 1 ≤ a ∧ a ≤ ψ (φ 1) := by
      simpa only [Set.mem_ofPred_eq, Set.mem_Icc] using Set.ext_iff.mp hfib a
    refine ⟨fun ⟨⟨ha1, hak⟩, hφa⟩ ↦ hiff.mp ⟨⟨by omega, hak⟩, hφa⟩, fun ⟨ha1, ha2⟩ ↦ ?_⟩
    have h' := hiff.mpr ⟨ha1, ha2⟩
    exact ⟨⟨ha1, h'.1.2⟩, h'.2⟩
  have hθ_eq : sSup {a ∈ Set.Icc 1 k | φ a = φ 1} = ψ (φ 1) := by
    rw [hset_eq]
    exact IsGreatest.csSup_eq ⟨⟨h1_le_ψd, le_rfl⟩, fun _ hx ↦ hx.2⟩
  dsimp only
  rw [hθ_eq]
  refine ⟨rfl, fun t ⟨ht1, htm⟩ ↦ right_eq_of_ge_sub_dual_one hkm hτ t ⟨by omega, htm⟩,
    fun c hc ↦ ?_, fun a ⟨ha1, hak⟩ ↦ ?_⟩
  · have hmem : c ∈ Set.Icc 1 (ψ (φ 1)) := hc
    rw [← hset_eq] at hmem
    exact hmem.2
  · have ha_mem : a ∈ Set.Icc 0 k := ⟨by omega, hak⟩
    have hnot : ¬ (φ a ≤ φ 1) := by rw [h.le_iff_le ha_mem hd_mem]; omega
    exact left_eq_generalized_singleton_of_ge hk0 hm hw hkm h hψ0 hstep hτ a ha_mem (by omega)

/-- Explicit formulas for $\psi$, $\varphi$, $\eta$, and $\tau$ when $w \mid k$ and
$\varphi(1) + \tau(1) = m$. -/
theorem profile_and_weight_of_dvd_of_add_eq_m (hk1 : 1 ≤ k) (hm : 0 ≤ m) (hw : 0 < w)
    (hkm : k ≤ w * m - 1) (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ)
    (hψ0 : ψ 0 = 0) (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w)
    (hτ : IsIntGaloisConnection (Set.Icc 0 (w * m - k)) (Set.Icc 0 m) τ (dualProfile m w k ψ))
    (hdvd : w ∣ k) (hsum : φ 1 + τ 1 = m) :
    let θ := sSup {a ∈ Set.Icc 1 k | φ a = φ 1}
    (ψ (φ 1) = θ ∧ ∀ t ∈ Set.Icc (φ 1 + 1) m, ψ t = w * (t - φ 1)) ∧
      ((∀ c ∈ Set.Icc 1 θ, φ c = φ 1) ∧
        ∀ a ∈ Set.Icc (θ + 1) k, φ a = φ 1 + ⌈(a : ℚ) / (w : ℚ)⌉) ∧
      (dualProfile m w k ψ (τ 1) = θ ∧
        ∀ l ∈ Set.Icc (τ 1 + 1) m, dualProfile m w k ψ l = w * (l - τ 1)) ∧
      ((∀ c ∈ Set.Icc 1 θ, τ c = τ 1) ∧
        ∀ a ∈ Set.Icc (θ + 1) (w * m - k), τ a = ⌈(a : ℚ) / (w : ℚ)⌉ + τ 1) := by
  have hk0 : 0 ≤ k := by omega
  have h1k : (1 : ℤ) ∈ Set.Icc 0 k := ⟨by omega, hk1⟩
  have h1wmk : (1 : ℤ) ∈ Set.Icc 0 (w * m - k) := ⟨by omega, by omega⟩
  have hkeq := eq_mul_of_apply_one_add_dual_one_eq hk1 hm hw hkm h hψ0 hstep hτ hdvd hsum
  have h37 := profile_and_weight_of_add_eq_m hk1 hm hw hkm h hψ0 hstep hτ hsum
  dsimp only at h37 ⊢
  rcases h37 with ⟨hψd, hψt, hφc, hφa⟩
  have hceil_div_sub : ∀ a : ℤ, m - (k - a) / w = φ 1 + ⌈(a : ℚ) / (w : ℚ)⌉ := by
    intro a
    rw [ceil_div_eq_add_sub_one_div a hw]
    have hka : k - a = w * (m - φ 1) - a := by linarith [hkeq.2]
    have hsub := sub_div_eq_add_sub_one_div (m - φ 1) a w hw
    rw [hka]
    omega
  have hηe : dualProfile m w k ψ (τ 1) = sSup {a ∈ Set.Icc 1 k | φ a = φ 1} := by
    simp only [dualProfile_apply]
    have heq : m - τ 1 = φ 1 := by omega
    rw [heq, hψd]
    linarith [hkeq.1]
  refine ⟨⟨hψd, fun t ht ↦ ?_⟩, ⟨hφc, fun a ha ↦ ?_⟩, ⟨hηe, fun l ⟨hl1, hlm⟩ ↦ ?_⟩,
    ⟨fun c ⟨hc1, hcθ⟩ ↦ ?_, fun a ⟨ha1, hawmk⟩ ↦ ?_⟩⟩
  · rw [hψt t ht]; linarith [hkeq.2]
  · rw [hφa a ha, hceil_div_sub a]
  · rw [dualProfile_eq_of_ge_sub_apply_one (w := w) hk1 h l ⟨by omega, hlm⟩]
    linarith [hkeq.1]
  · have h1_le_θ : 1 ≤ sSup {a ∈ Set.Icc 1 k | φ a = φ 1} := hψd ▸ h.le_right_left h1k
    have hθ_le_wmk : sSup {a ∈ Set.Icc 1 k | φ a = φ 1} ≤ w * m - k := by
      rw [← hηe]
      exact (dualProfile_mapsTo hk0 hm h hψ0 hstep (hτ.mapsTo_left h1wmk)).2
    have hc_mem : c ∈ Set.Icc 0 (w * m - k) := ⟨by omega, by omega⟩
    have hτ1_le : τ 1 ≤ τ c := hτ.monotoneOn_left h1wmk hc_mem hc1
    have hτc_le : τ c ≤ τ 1 := by
      rw [hτ.le_iff_le hc_mem (hτ.mapsTo_left h1wmk), hηe]
      exact hcθ
    omega
  · have h1_le_θ : 1 ≤ sSup {a ∈ Set.Icc 1 k | φ a = φ 1} := hψd ▸ h.le_right_left h1k
    have ha_mem : a ∈ Set.Icc 0 (w * m - k) := ⟨by omega, hawmk⟩
    have he_mem : τ 1 ∈ Set.Icc 0 m := hτ.mapsTo_left h1wmk
    have hnot : ¬ (τ a ≤ τ 1) := by rw [hτ.le_iff_le ha_mem he_mem, hηe]; omega
    have hτa_eq :=
      dual_eq_generalized_singleton_of_ge_div hk1 hm hw h hψ0 hstep hτ a ha_mem (by omega)
    rw [hτa_eq, ceil_div_eq_add_sub_one_div a hw]
    have heq : a + k + w - 1 = (a + w - 1) + w * τ 1 := by linarith [hkeq.1]
    rw [heq, Int.add_mul_ediv_left (a + w - 1) (τ 1) (by omega)]

end NearSingletonSum

/-! ### Quasi-extremal regime $\varphi(1) + \tau(1) = m + 1$ -/

section QuasiSingletonSum

variable {k m w : ℤ} {φ ψ τ : ℤ → ℤ}

/-- Equivalence of the characterizations of $\varphi(1) + \tau(1) = m + 1$ in terms of
non-divisibility $w \nmid k$ and ceiling division $\lceil k / w \rceil$. -/
theorem apply_one_add_dual_one_eq_add_one_iff (hk1 : 1 ≤ k) (hm : 0 ≤ m) (hw : 0 < w)
    (hkm : k ≤ w * m - 1) (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ)
    (hψ0 : ψ 0 = 0) (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w)
    (hτ : IsIntGaloisConnection (Set.Icc 0 (w * m - k)) (Set.Icc 0 m) τ (dualProfile m w k ψ)) :
    (φ 1 + τ 1 = m + 1 ↔
      ¬ (w ∣ k) ∧ φ 1 = m - ⌈(k : ℚ) / (w : ℚ)⌉ + 1 ∧ τ 1 = ⌈(k : ℚ) / (w : ℚ)⌉) ∧
    (φ 1 + τ 1 = m + 1 ↔ ⌈(k : ℚ) / (w : ℚ)⌉ = m - φ 1 + 1 ∧ m - φ 1 + 1 = τ 1) := by
  have h12 : φ 1 + τ 1 = m + 1 →
      ¬ (w ∣ k) ∧ φ 1 = m - ⌈(k : ℚ) / (w : ℚ)⌉ + 1 ∧ τ 1 = ⌈(k : ℚ) / (w : ℚ)⌉ := by
    intro hsum
    have hnot_dvd : ¬ (w ∣ k) := fun hdvd ↦ by
      have := apply_one_add_dual_one_le_of_dvd_of_ne hk1 hm hw hkm h hψ0 hstep hτ hdvd (by omega)
      omega
    have hbd := mul_dual_one_sub_one_le_and_le_mul hk1 hm hkm h hψ0 hstep hτ
    have hiff := singleton_eq_iff_dual_singleton_eq_and_add_eq hk1 hm hw hkm h hψ0 hstep hτ
    have hne2 : k ≠ w * (τ 1 - 1) := fun heq ↦ by have := hiff.2.mp heq; omega
    have he_le : τ 1 ≤ ⌈(k : ℚ) / (w : ℚ)⌉ := (le_ceil_div_iff hw).mpr (by omega)
    have hd_le : ⌈(k : ℚ) / (w : ℚ)⌉ ≤ m - φ 1 + 1 := (ceil_div_le_iff hw).mpr hbd.2
    exact ⟨hnot_dvd, by omega, by omega⟩
  refine ⟨⟨h12, fun ⟨_, hd, he⟩ ↦ by omega⟩, ⟨fun hsum ↦ ?_, fun ⟨_, h2⟩ ↦ by omega⟩⟩
  rcases h12 hsum with ⟨_, hd, he⟩
  omega

/-- Explicit formulas for $\psi$, $\eta$, $\varphi$, and $\tau$ whenever
$\varphi(1) + \tau(1) \ge m + 1$. -/
theorem profile_and_weight_of_add_ge_m_add_one (hk1 : 1 ≤ k) (hm : 0 ≤ m) (hw : 0 < w)
    (hkm : k ≤ w * m - 1) (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ)
    (hψ0 : ψ 0 = 0) (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w)
    (hτ : IsIntGaloisConnection (Set.Icc 0 (w * m - k)) (Set.Icc 0 m) τ (dualProfile m w k ψ))
    (hsum : m + 1 ≤ φ 1 + τ 1) :
    (∀ t ∈ Set.Icc (φ 1) m, ψ t = k - w * (m - t)) ∧
      (∀ l ∈ Set.Icc (τ 1) m, dualProfile m w k ψ l = w * l - k) ∧
      (∀ a ∈ Set.Icc 1 k, φ a = m - (k - a) / w) ∧
      (∀ c ∈ Set.Icc 1 (w * m - k), τ c = ⌈((c + k : ℤ) : ℚ) / (w : ℚ)⌉) := by
  have hk0 : 0 ≤ k := by omega
  refine ⟨fun t ⟨ht1, htm⟩ ↦ right_eq_of_ge_sub_dual_one hkm hτ t ⟨by omega, htm⟩,
    fun l ⟨hl1, hlm⟩ ↦ dualProfile_eq_of_ge_sub_apply_one (w := w) hk1 h l ⟨by omega, hlm⟩,
    fun a ⟨ha1, hak⟩ ↦ ?_, fun c ⟨hc1, hcwmk⟩ ↦ ?_⟩
  · have ha_mem : a ∈ Set.Icc 0 k := ⟨by omega, hak⟩
    have hφ1_le : φ 1 ≤ φ a := h.monotoneOn_left ⟨by omega, hk1⟩ ha_mem ha1
    exact left_eq_generalized_singleton_of_ge hk0 hm hw hkm h hψ0 hstep hτ a ha_mem (by omega)
  · have hc_mem : c ∈ Set.Icc 0 (w * m - k) := ⟨by omega, hcwmk⟩
    have hτ1_le : τ 1 ≤ τ c := hτ.monotoneOn_left ⟨by omega, by omega⟩ hc_mem hc1
    exact dual_eq_generalized_singleton_of_ge_ceil hk1 hm hw h hψ0 hstep hτ c hc_mem (by omega)

/-- Necessary and sufficient condition on $k$ and $\varphi(k - w(m - \varphi(1)) + 1)$ for
$\varphi(1) + \tau(1) \ge m + 1$. -/
theorem apply_one_add_dual_one_ge_add_one_iff (hk1 : 1 ≤ k) (hm : 0 ≤ m) (hw : 0 < w)
    (hkm : k ≤ w * m - 1) (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ)
    (hψ0 : ψ 0 = 0) (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w)
    (hτ : IsIntGaloisConnection (Set.Icc 0 (w * m - k)) (Set.Icc 0 m) τ (dualProfile m w k ψ)) :
    m + 1 ≤ φ 1 + τ 1 ↔
      w * (m - φ 1) + 1 ≤ k ∧ (φ 1 ≤ m - 1 → φ (k - w * (m - φ 1) + 1) = φ 1 + 1) := by
  have hk0 : 0 ≤ k := by omega
  rcases h.mapsTo_left (x := 1) ⟨by omega, hk1⟩ with ⟨hφ1_0, hφ1_m⟩
  refine ⟨fun hsum ↦ ?_, fun ⟨hk_ge, himp⟩ ↦ ?_⟩
  · have hsum_le := apply_one_add_dual_one_le hk1 hm hw hkm h hψ0 hstep hτ
    have hk_ge : w * (m - φ 1) + 1 ≤ k := by
      by_cases hsum2 : φ 1 + τ 1 = m + 2
      · have hiff := singleton_eq_iff_dual_singleton_eq_and_add_eq hk1 hm hw hkm h hψ0 hstep hτ
        have hk_mds := hiff.1.mpr (hiff.2.mpr hsum2)
        linarith
      · have h39 :=
          (apply_one_add_dual_one_eq_add_one_iff hk1 hm hw hkm h hψ0 hstep hτ).2.mp (by omega)
        have hceil : m - φ 1 + 1 ≤ ⌈(k : ℚ) / (w : ℚ)⌉ := by omega
        rw [le_ceil_div_iff hw] at hceil
        linarith
    refine ⟨hk_ge, fun hd_le ↦ ?_⟩
    have h310 := (profile_and_weight_of_add_ge_m_add_one hk1 hm hw hkm h hψ0 hstep hτ hsum).2.2.1
    have ha_mem : k - w * (m - φ 1) + 1 ∈ Set.Icc 1 k := by
      have := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ m - φ 1) (by omega : 0 ≤ w)
      exact ⟨by omega, by linarith⟩
    rw [h310 (k - w * (m - φ 1) + 1) ha_mem]
    have hdiv : (k - (k - w * (m - φ 1) + 1)) / w = m - φ 1 - 1 := by
      have heq : k - (k - w * (m - φ 1) + 1) = (w - 1) + w * (m - φ 1 - 1) := by ring
      rw [heq, Int.add_mul_ediv_left (w - 1) (m - φ 1 - 1) (by omega)]
      have hw1_div : (w - 1) / w = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
      omega
    omega
  · have he1 : 1 ≤ τ 1 := one_le_dual_apply_one hk0 hm hkm h hτ
    by_cases hd_le : φ 1 ≤ m - 1
    · have ha_mem : k - w * (m - φ 1) + 1 ∈ Set.Icc 0 k := by
        have := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ m - φ 1) (by omega : 0 ≤ w)
        exact ⟨by omega, by linarith⟩
      have hφ_ge : φ 1 + 1 ≤ φ (k - w * (m - φ 1) + 1) := by rw [himp hd_le]
      rw [le_left_iff hk0 hm hw h hψ0 hstep hτ (k - w * (m - φ 1) + 1) ha_mem (φ 1 + 1)] at hφ_ge
      have hle_w : k - w * (m - φ 1) + 1 ≤ w * (φ 1 + 1 - 1) := by
        have h1 := singleton_bound hk1 hm h hψ0 hstep
        linarith
      have hτ_ge := hφ_ge.2 hle_w
      have heq : k - w * (m - φ 1) + 1 + w * (m - (φ 1 + 1) + 1) - k = 1 := by ring
      rw [heq] at hτ_ge
      omega
    · omega

end QuasiSingletonSum

/-! ### Evasive property of lower adjoints -/

/-- The $(h, r)$-evasive property $k \ge w(h + 1)$ and $\varphi(k - w(h + 1) + 1) \ge m - r$. -/
def IsEvasiveGalois (k m w : ℤ) (φ : ℤ → ℤ) (h r : ℤ) : Prop :=
  w * (h + 1) ≤ k ∧ m - r ≤ φ (k - w * (h + 1) + 1)

theorem isEvasiveGalois_def (k m w : ℤ) (φ : ℤ → ℤ) (h r : ℤ) :
    IsEvasiveGalois k m w φ h r = (w * (h + 1) ≤ k ∧ m - r ≤ φ (k - w * (h + 1) + 1)) := by rfl

@[simp, grind =] theorem isEvasiveGalois_iff {k m w : ℤ} {φ : ℤ → ℤ} {h r : ℤ} :
    IsEvasiveGalois k m w φ h r ↔ w * (h + 1) ≤ k ∧ m - r ≤ φ (k - w * (h + 1) + 1) := Iff.rfl

section EvasiveProperty

variable {k m w : ℤ} {φ ψ τ : ℤ → ℤ}

/-- When $h \ge 0$ and $k \ge w(h + 1)$, one has $\varphi(k - w(h + 1) + 1) \le m - h$. -/
theorem apply_le_sub_of_mul_add_one_le (hk : 0 ≤ k) (hm : 0 ≤ m) (hw : 0 < w)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) (hψ0 : ψ 0 = 0)
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w) {h_idx : ℤ} (hh0 : 0 ≤ h_idx)
    (hhk : w * (h_idx + 1) ≤ k) : φ (k - w * (h_idx + 1) + 1) ≤ m - h_idx := by
  have ha_mem : k - w * (h_idx + 1) + 1 ∈ Set.Icc 0 k := by
    have := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ h_idx + 1) (by omega : 0 ≤ w)
    exact ⟨by omega, by linarith⟩
  have hbd := generalized_singleton_bound hk hm hw h hψ0 hstep (k - w * (h_idx + 1) + 1) ha_mem
  have hdiv : (k - (k - w * (h_idx + 1) + 1)) / w = h_idx := by
    have heq : k - (k - w * (h_idx + 1) + 1) = (w - 1) + w * h_idx := by ring
    rw [heq, Int.add_mul_ediv_left (w - 1) h_idx (by omega)]
    have hw1_div : (w - 1) / w = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
    omega
  omega

/-- When $h \ge 0$ and $k \ge w(h + 1)$, $(h, h)$-evasiveness is equivalent to
$\varphi(k - w(h + 1) + 1) = m - h$. -/
theorem isEvasiveGalois_self_iff (hk : 0 ≤ k) (hm : 0 ≤ m) (hw : 0 < w)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) (hψ0 : ψ 0 = 0)
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w) {h_idx : ℤ} (hh0 : 0 ≤ h_idx)
    (hhk : w * (h_idx + 1) ≤ k) :
    IsEvasiveGalois k m w φ h_idx h_idx ↔ φ (k - w * (h_idx + 1) + 1) = m - h_idx := by
  have hup := apply_le_sub_of_mul_add_one_le hk hm hw h hψ0 hstep hh0 hhk
  rw [isEvasiveGalois_iff]
  exact ⟨fun ⟨_, hlow⟩ ↦ by omega, fun heq ↦ ⟨hhk, by omega⟩⟩

/-- If $\varphi$ is $(h, r)$-evasive with $h \ge 0$, then $h \le r$ and $\varphi$ is
$(h - a, r - a)$-evasive for every $a \in [0, h]$. -/
theorem le_and_isEvasiveGalois_sub_of_isEvasiveGalois (hk : 0 ≤ k) (hm : 0 ≤ m) (hw : 0 < w)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) (hψ0 : ψ 0 = 0)
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w) {h_idx r : ℤ} (hh0 : 0 ≤ h_idx)
    (hev : IsEvasiveGalois k m w φ h_idx r) :
    h_idx ≤ r ∧ ∀ a ∈ Set.Icc 0 h_idx, IsEvasiveGalois k m w φ (h_idx - a) (r - a) := by
  rcases hev with ⟨hhk, hφ_ge⟩
  have hup := apply_le_sub_of_mul_add_one_le hk hm hw h hψ0 hstep hh0 hhk
  refine ⟨by omega, fun a ⟨ha0, hah⟩ ↦ ?_⟩
  have hwa : 0 ≤ w * a := Int.mul_nonneg (by omega) ha0
  have hwa_eq : w * (h_idx - a + 1) = w * (h_idx + 1) - w * a := by ring
  refine ⟨by linarith, ?_⟩
  have hx1_mem : k - w * (h_idx + 1) + 1 ∈ Set.Icc 0 k := by
    have := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ h_idx + 1) (by omega : 0 ≤ w)
    exact ⟨by omega, by linarith⟩
  have hx2_mem : k - w * (h_idx - a + 1) + 1 ∈ Set.Icc 0 k := by
    have := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ h_idx - a + 1) (by omega : 0 ≤ w)
    exact ⟨by linarith, by linarith⟩
  have hstep_a := apply_add_sub_div_le hm hw h hψ0 hstep
    (k - w * (h_idx + 1) + 1) hx1_mem (k - w * (h_idx - a + 1) + 1) hx2_mem (by linarith)
  have hdiff : (k - w * (h_idx - a + 1) + 1) - (k - w * (h_idx + 1) + 1) = w * a := by ring
  rw [hdiff, Int.mul_ediv_cancel_left a (by omega)] at hstep_a
  omega

/-- Duality characterization of $(h, r)$-evasiveness via the dual weight inequality
$\tau(w(r - h) + 1) \ge r + 2$. -/
theorem isEvasiveGalois_iff_le_dual (hk : 0 ≤ k) (hm : 0 ≤ m) (hw : 0 < w)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) (hψ0 : ψ 0 = 0)
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w)
    (hτ : IsIntGaloisConnection (Set.Icc 0 (w * m - k)) (Set.Icc 0 m) τ (dualProfile m w k ψ))
    {h_idx r : ℤ} (hh0 : 0 ≤ h_idx) (hhr : h_idx ≤ r)
    (hhk : w * (h_idx + 1) ≤ k) (hkr : k ≤ w * (m + h_idx - r) - 1) :
    IsEvasiveGalois k m w φ h_idx r ↔ r + 2 ≤ τ (w * (r - h_idx) + 1) := by
  rw [isEvasiveGalois_iff]
  have ha_mem : k - w * (h_idx + 1) + 1 ∈ Set.Icc 0 k := by
    have := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ h_idx + 1) (by omega : 0 ≤ w)
    exact ⟨by omega, by linarith⟩
  rw [le_left_iff hk hm hw h hψ0 hstep hτ (k - w * (h_idx + 1) + 1) ha_mem (m - r)]
  have h1 : k + 1 - w * (m - (m - r) + 1) ≤ k - w * (h_idx + 1) + 1 := by
    have := Int.mul_le_mul_of_nonneg_left hhr (by omega : 0 ≤ w)
    linarith
  have h2 : k - w * (h_idx + 1) + 1 ≤ w * (m - r - 1) := by linarith
  have heq1 : m - (m - r) + 2 = r + 2 := by ring
  have heq2 :
      k - w * (h_idx + 1) + 1 + w * (m - (m - r) + 1) - k = w * (r - h_idx) + 1 := by ring
  rw [heq1, heq2]
  exact ⟨fun ⟨_, _, himp⟩ ↦ himp h2, fun hge ↦ ⟨hhk, h1, fun _ ↦ hge⟩⟩

/-- For $h \in [0, m - 2]$ and $w(h + 1) \le k \le w m - 1$, $(h, h)$-evasiveness is equivalent to
$\tau(1) \ge h + 2$. -/
theorem isEvasiveGalois_self_iff_le_dual_one (hk : 0 ≤ k) (hm : 0 ≤ m) (hw : 0 < w)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) (hψ0 : ψ 0 = 0)
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w)
    (hτ : IsIntGaloisConnection (Set.Icc 0 (w * m - k)) (Set.Icc 0 m) τ (dualProfile m w k ψ))
    {h_idx : ℤ} (hh : h_idx ∈ Set.Icc 0 (m - 2)) (hhk : w * (h_idx + 1) ≤ k)
    (hkm : k ≤ w * m - 1) :
    IsEvasiveGalois k m w φ h_idx h_idx ↔ h_idx + 2 ≤ τ 1 := by
  have hiff := isEvasiveGalois_iff_le_dual hk hm hw h hψ0 hstep hτ hh.1 le_rfl hhk (by linarith)
  have heq : w * (h_idx - h_idx) + 1 = 1 := by ring
  rwa [heq] at hiff

end EvasiveProperty

/-! ### Wei-type duality partition -/

/-- The primal Wei set $\mathcal{A}_{\gamma}$ of values $\varphi(u)$ for $u \in [1, k]$ with
$u \equiv \gamma + k \pmod w$. -/
def weiSetA (k w : ℤ) (φ : ℤ → ℤ) (γ : ℤ) : Set ℤ :=
  {x | ∃ u ∈ Set.Icc 1 k, u ≡ γ + k [ZMOD w] ∧ φ u = x}

theorem weiSetA_def (k w : ℤ) (φ : ℤ → ℤ) (γ : ℤ) :
    weiSetA k w φ γ = {x | ∃ u ∈ Set.Icc 1 k, u ≡ γ + k [ZMOD w] ∧ φ u = x} := by rfl

@[simp, grind =] theorem mem_weiSetA {k w : ℤ} {φ : ℤ → ℤ} {γ x : ℤ} :
    x ∈ weiSetA k w φ γ ↔ ∃ u ∈ Set.Icc 1 k, u ≡ γ + k [ZMOD w] ∧ φ u = x := Iff.rfl

/-- The dual Wei set $\mathcal{B}_{\gamma}$ of values $m + 1 - \tau(v)$ for $v \in [1, w m - k]$
with $v \equiv \gamma \pmod w$. -/
def weiSetB (k m w : ℤ) (τ : ℤ → ℤ) (γ : ℤ) : Set ℤ :=
  {x | ∃ v ∈ Set.Icc 1 (w * m - k), v ≡ γ [ZMOD w] ∧ m + 1 - τ v = x}

theorem weiSetB_def (k m w : ℤ) (τ : ℤ → ℤ) (γ : ℤ) :
    weiSetB k m w τ γ =
      {x | ∃ v ∈ Set.Icc 1 (w * m - k), v ≡ γ [ZMOD w] ∧ m + 1 - τ v = x} := by rfl

@[simp, grind =] theorem mem_weiSetB {k m w : ℤ} {τ : ℤ → ℤ} {γ x : ℤ} :
    x ∈ weiSetB k m w τ γ ↔
      ∃ v ∈ Set.Icc 1 (w * m - k), v ≡ γ [ZMOD w] ∧ m + 1 - τ v = x := Iff.rfl

section WeiDuality

variable {k m w : ℤ} {φ ψ τ : ℤ → ℤ}

private lemma mem_Icc_and_apply_eq_iff_mem_fiber_left
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) {u x : ℤ} (hx : x ∈ Set.Icc 1 m) :
    (u ∈ Set.Icc 1 k ∧ φ u = x) ↔ u ∈ Set.Icc (ψ (x - 1) + 1) (ψ x) := by
  rcases hx with ⟨hx1, hxm⟩
  have hfib := fiber_left_eq_Icc h x ⟨hx1, hxm⟩
  have hiff : (u ∈ Set.Icc 0 k ∧ φ u = x) ↔ u ∈ Set.Icc (ψ (x - 1) + 1) (ψ x) := by
    simpa only [Set.mem_ofPred_eq] using Set.ext_iff.mp hfib u
  rcases h.mapsTo_right (x := x - 1) ⟨by omega, by omega⟩ with ⟨hψx1_0, _⟩
  refine ⟨fun ⟨⟨hu1, huk⟩, hφu⟩ ↦ hiff.mp ⟨⟨by omega, huk⟩, hφu⟩, fun ⟨hu1, hu2⟩ ↦ ?_⟩
  rcases hiff.mpr ⟨hu1, hu2⟩ with ⟨⟨_, huk⟩, hφu⟩
  exact ⟨⟨by omega, huk⟩, hφu⟩

/-- Disjointness part of Wei-type duality:
$\mathcal{A}_{\gamma} \cap \mathcal{B}_{\gamma} = \emptyset$ for every $\gamma \in \mathbb{Z}$. -/
theorem weiSetA_inter_weiSetB_eq_empty (hk : 0 ≤ k) (hm : 0 ≤ m) (hw : 0 < w)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) (hψ0 : ψ 0 = 0)
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w)
    (hτ : IsIntGaloisConnection (Set.Icc 0 (w * m - k)) (Set.Icc 0 m) τ (dualProfile m w k ψ))
    (γ : ℤ) : weiSetA k w φ γ ∩ weiSetB k m w τ γ = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, mem_weiSetA, mem_weiSetB, Set.mem_empty_iff_false, iff_false,
    not_and]
  rintro ⟨u, ⟨hu1, huk⟩, hmodu, rfl⟩ ⟨v, hv, hmodv, hτv⟩
  have hu0 : u ∈ Set.Icc 0 k := ⟨by omega, huk⟩
  rcases h.mapsTo_left hu0 with ⟨_, hφu_m⟩
  have hφ1 : 1 ≤ φ 1 := one_le_apply_one_left (by omega) hm h hψ0
  have hφu_1 : 1 ≤ φ u := hφ1.trans (h.monotoneOn_left ⟨by omega, by omega⟩ hu0 hu1)
  have hx_mem : φ u ∈ Set.Icc 1 m := ⟨hφu_1, hφu_m⟩
  have hmx_mem : m + 1 - φ u ∈ Set.Icc 1 m := ⟨by omega, by omega⟩
  have hu_fib : u ∈ Set.Icc (ψ (φ u - 1) + 1) (ψ (φ u)) :=
    (mem_Icc_and_apply_eq_iff_mem_fiber_left h hx_mem).mp ⟨⟨hu1, huk⟩, rfl⟩
  have hv_fib : v ∈ Set.Icc (dualProfile m w k ψ (m + 1 - φ u - 1) + 1)
      (dualProfile m w k ψ (m + 1 - φ u)) :=
    (mem_Icc_and_apply_eq_iff_mem_fiber_left hτ hmx_mem).mp ⟨hv, by omega⟩
  simp only [dualProfile_apply, Set.mem_Icc] at hu_fib hv_fib
  have heq1 : m - (m + 1 - φ u - 1) = φ u := by ring
  have heq2 : m - (m + 1 - φ u) = φ u - 1 := by ring
  rw [heq1, heq2] at hv_fib
  have hst := hstep (φ u) hx_mem
  set u' := v + k - w * (m - φ u)
  have hu'_low : ψ (φ u) + 1 ≤ u' := by dsimp [u']; linarith [hv_fib.1]
  have hu'_high : u' ≤ ψ (φ u - 1) + w := by dsimp [u']; linarith [hv_fib.2]
  have hmod_diff : u' ≡ u [ZMOD w] := by
    have h1 : u' ≡ v + k [ZMOD w] := Int.modEq_iff_dvd.mpr ⟨m - φ u, by dsimp [u']; ring⟩
    exact (h1.trans (hmodv.add_right k)).trans hmodu.symm
  rcases Int.ModEq.dvd hmod_diff.symm with ⟨q, hq⟩
  have hdiff_pos : 0 < w * q := by linarith [hu_fib.2, hu'_low]
  have hdiff_lt : w * q < w := by linarith [hu_fib.1, hu'_high]
  have hq1 : 1 ≤ q := by
    by_contra hlt
    have : w * q ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    omega
  have := Int.mul_le_mul_of_nonneg_left hq1 (by omega : 0 ≤ w)
  linarith

/-- Exhaustion part of Wei-type duality: $\mathcal{A}_{\gamma} \cup \mathcal{B}_{\gamma} = [1, m]$
for every $\gamma \in \mathbb{Z}$. -/
theorem weiSetA_union_weiSetB_eq_Icc (hk : 0 ≤ k) (hm : 0 ≤ m) (hw : 0 < w)
    (h : IsIntGaloisConnection (Set.Icc 0 k) (Set.Icc 0 m) φ ψ) (hψ0 : ψ 0 = 0)
    (hstep : ∀ l ∈ Set.Icc 1 m, ψ l - ψ (l - 1) ≤ w)
    (hτ : IsIntGaloisConnection (Set.Icc 0 (w * m - k)) (Set.Icc 0 m) τ (dualProfile m w k ψ))
    (γ : ℤ) : weiSetA k w φ γ ∪ weiSetB k m w τ γ = Set.Icc 1 m := by
  ext x
  simp only [Set.mem_union, mem_weiSetA, mem_weiSetB, Set.mem_Icc]
  refine ⟨fun hx ↦ ?_, fun ⟨hx1, hxm⟩ ↦ ?_⟩
  · rcases hx with ⟨u, ⟨hu1, huk⟩, _, rfl⟩ | ⟨v, ⟨hv1, hvwmk⟩, _, rfl⟩
    · have hu0 : u ∈ Set.Icc 0 k := ⟨by omega, huk⟩
      rcases h.mapsTo_left hu0 with ⟨_, hφu_m⟩
      have hφ1 : 1 ≤ φ 1 := one_le_apply_one_left (by omega) hm h hψ0
      exact ⟨hφ1.trans (h.monotoneOn_left ⟨by omega, by omega⟩ hu0 hu1), hφu_m⟩
    · have hv0 : v ∈ Set.Icc 0 (w * m - k) := ⟨by omega, hvwmk⟩
      rcases hτ.mapsTo_left hv0 with ⟨_, hτv_m⟩
      have hτ1 : 1 ≤ τ 1 := one_le_dual_apply_one hk hm (by omega) h hτ
      have hτv_1 : 1 ≤ τ v := hτ1.trans (hτ.monotoneOn_left ⟨by omega, by omega⟩ hv0 hv1)
      omega
  · have hx : x ∈ Set.Icc 1 m := ⟨hx1, hxm⟩
    set A := ψ (x - 1)
    set z := A + 1 + (γ + k - (A + 1)) % w
    have hmod0 : 0 ≤ (γ + k - (A + 1)) % w := Int.emod_nonneg _ (by omega)
    have hmodw : (γ + k - (A + 1)) % w < w := Int.emod_lt_of_pos _ hw
    have hz_mod : z ≡ γ + k [ZMOD w] := by
      dsimp [z]
      rw [Int.modEq_iff_dvd]
      refine ⟨(γ + k - (A + 1)) / w, ?_⟩
      have hdiv := Int.mul_ediv_add_emod (γ + k - (A + 1)) w
      linarith
    have hst := hstep x hx
    have hmono : A ≤ ψ x := h.monotoneOn_right ⟨by omega, by omega⟩ ⟨by omega, hxm⟩ (by omega)
    by_cases hzx : z ≤ ψ x
    · left
      have hz_fib : z ∈ Set.Icc (ψ (x - 1) + 1) (ψ x) := ⟨by dsimp [z, A]; linarith, hzx⟩
      rcases (mem_Icc_and_apply_eq_iff_mem_fiber_left h hx).mpr hz_fib with ⟨hz_mem, hφz⟩
      exact ⟨z, hz_mem, hz_mod, hφz⟩
    · right
      set v := z - k + w * (m - x)
      have hv_mod : v ≡ γ [ZMOD w] := by
        have h2 : v + k ≡ z [ZMOD w] := Int.modEq_iff_dvd.mpr ⟨-(m - x), by dsimp [v]; ring⟩
        exact (h2.trans hz_mod).add_right_cancel' k
      have hmx_mem : m + 1 - x ∈ Set.Icc 1 m := ⟨by omega, by omega⟩
      have hv_fib : v ∈ Set.Icc (dualProfile m w k ψ (m + 1 - x - 1) + 1)
          (dualProfile m w k ψ (m + 1 - x)) := by
        simp only [dualProfile_apply, Set.mem_Icc]
        have heq1 : m - (m + 1 - x - 1) = x := by ring
        have heq2 : m - (m + 1 - x) = x - 1 := by ring
        rw [heq1, heq2]
        exact ⟨by dsimp [v]; linarith, by dsimp [v, z, A]; linarith⟩
      rcases (mem_Icc_and_apply_eq_iff_mem_fiber_left hτ hmx_mem).mpr hv_fib with ⟨hv_mem, hτv⟩
      exact ⟨v, hv_mem, hv_mod, by omega⟩

end WeiDuality

end Papers.arxiv_2607_02377
