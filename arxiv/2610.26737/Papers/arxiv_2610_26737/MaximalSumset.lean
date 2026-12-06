module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Harrison Lemley and David Chew,
"The sum-product conjecture holds for fixed-field lattice product constructions",
arXiv:2610.26737 (v1), https://arxiv.org/abs/2610.26737. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2610_26737.Collisions
public import Papers.arxiv_2610_26737.Defs

import Papers.arxiv_2610_26737.MultiplicativeLattices
import Papers.arxiv_2610_26737.Separation

/-!
# Asymptotically Maximal Sumsets from Logarithmic Separation

This module establishes the unordered additive collision bound and the resulting asymptotically
maximal sumset theorem for lattice product sets $A = P \cdot G$ in a fixed number field $F$
whenever the coefficient set $P$ has logarithmic ratio height $R(P) \le C_h \log Y$ and $G$ is a
full-dimensional multiplicative lattice subset of rank $\rho \ge 1$ at scale $Y \ge 2$.

Fixing a place $v$ of $F$ at which the local logarithmic linear functional on $\Gamma$ is nonzero,
unordered pairs $\{x, y\} \subseteq A^*$ are partitioned into *bad* pairs with
$|\lambda_v(x) - \lambda_v(y)| \le H_Y$ and *good* pairs with larger local logarithmic separation.
The local Diophantine translate-separation estimate forces the sum map $\{x, y\} \mapsto x + y$ to
be injective on good pairs, while the $\rho$-dimensional strip bound controls the number of bad
pairs by $O\bigl(M^2 Y^{2\rho - 1} (\log Y)^{\rho + 4}\bigr)$. Combining the collision bound with
the normalized collision identity and two-sided size bounds on $A$ yields
$|A + A| / |A|^2 = 1 / 2 + O\bigl((\log Y)^{3\rho + 4} / Y\bigr)$.

## Main declarations

* `Papers.arxiv_2610_26737.exists_unorderedCollisionExcess_mulLatticeProd_le`: unordered collision
  upper bound $\mathrm{Col}_{\mathrm{un}}(P G) \le C\,|P \setminus \{0\}|^2 Y^{2\rho - 1} (\log
  Y)^{\rho + 4}$ for low-ratio-height lattice products.
* `Papers.arxiv_2610_26737.exists_maximal_sumset_of_low_ratioHeight_explicit`: explicit-exponent
  maximal sumset estimate $\bigl||A + A| / |A|^2 - 1 / 2\bigr| \le K (\log Y)^{3\rho + 4} / Y$ for
  $A = P G$.
* `Papers.arxiv_2610_26737.exists_maximal_sumset_of_low_ratioHeight`: asymptotically maximal sumset
  theorem for low-ratio-height lattice products with uniform exponent $C > 0$ and implied constant
  $K > 0$.

## Source correspondence

Anchored to `arXiv:2610.26737v1` (`main.tex`):
* Section 3.4, Proposition 3.8 (`\label{prop:collision-bound}`):
  `Papers.arxiv_2610_26737.exists_unorderedCollisionExcess_mulLatticeProd_le`.
* Section 3, Theorem 3.1 (`\label{thm:maximal}`) and Section 3.5:
  `Papers.arxiv_2610_26737.exists_maximal_sumset_of_low_ratioHeight_explicit`,
  `Papers.arxiv_2610_26737.exists_maximal_sumset_of_low_ratioHeight`.

## Formalization notes

None.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2610_26737

open NumberField

section Helpers

variable {F : Type*} [Field F]

/-- Monotonicity absorption $(1 : \mathbb{R}) \le (\log 2)^{-k} (\log Y)^k$ for $Y \ge 2$. -/
private lemma one_le_div_log_two_pow_mul_log_pow {Y : ℝ} (hY : 2 ≤ Y) (k : ℕ) :
    1 ≤ (1 / (Real.log 2) ^ k) * (Real.log Y) ^ k := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hle : Real.log 2 ≤ Real.log Y := Real.log_le_log two_pos hY
  rw [one_div_mul_eq_div, one_le_div (pow_pos hlog2 k)]
  exact pow_le_pow_left₀ hlog2.le hle k

/-- Every element of `mulLatticeProd (P \ {0}) G` is nonzero in $F$. -/
private lemma ne_zero_of_mem_mulLatticeProd_sdiff_zero {Γ : Subgroup Fˣ} {P : Set F} {G : Set Γ}
    {x : F} (hx : x ∈ mulLatticeProd (P \ {0}) G) : x ≠ 0 := by
  rw [← sdiff_zero_mulLatticeProd] at hx
  exact hx.2

variable [NumberField F]

/-- Every unordered pair in `Sym2 F` can be written with its first coordinate having at least as
large a $v$-adic absolute value as its second. -/
private lemma exists_mk_eq_and_placeAbsVal_le (v : TauCeti.GlobalNumberFields.Place F)
    (p : Sym2 F) :
    ∃ x₁ x₂ : F, p = s(x₁, x₂) ∧ placeAbsVal v x₂ ≤ placeAbsVal v x₁ := by
  rcases p with ⟨a, b⟩
  rcases le_total (placeAbsVal v b) (placeAbsVal v a) with h | h
  · exact ⟨a, b, rfl, h⟩
  · exact ⟨b, a, Sym2.eq_swap, h⟩

/-- If $0 < |y|_v \le |x|_v$ and $|\lambda_v(x) - \lambda_v(y)| > H$, then
$|y|_v < e^{-H} |x|_v$. -/
private lemma placeAbsVal_lt_exp_neg_mul_of_not_abs_placeLog_sub_le
    (v : TauCeti.GlobalNumberFields.Place F) {x y : F} {H : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hle : placeAbsVal v y ≤ placeAbsVal v x) (hgood : ¬(|placeLog v x - placeLog v y| ≤ H)) :
    placeAbsVal v y < Real.exp (-H) * placeAbsVal v x := by
  have hx_pos : 0 < placeAbsVal v x := AbsoluteValue.pos (placeAbsVal v) hx
  have hy_pos : 0 < placeAbsVal v y := AbsoluteValue.pos (placeAbsVal v) hy
  have hlog_le : placeLog v y ≤ placeLog v x := by
    rw [placeLog_def, placeLog_def]
    exact Real.log_le_log hy_pos hle
  have hgt : H < placeLog v x - placeLog v y := by
    have hlt := lt_of_not_ge hgood
    rwa [abs_of_nonneg (sub_nonneg.mpr hlog_le)] at hlt
  have hexp_lt : Real.exp (placeLog v y) < Real.exp (-H + placeLog v x) :=
    Real.exp_lt_exp.mpr (by linarith)
  rwa [placeLog_def, Real.exp_log hy_pos, Real.exp_add, placeLog_def,
    Real.exp_log hx_pos] at hexp_lt

/-- Ordered case of injectivity of sums on good unordered pairs: if $x_1 + x_2 = x_3 + x_4$ for
elements of $A^* = (P \setminus \{0\}) G$ ordered so that $|x_2|_v \le |x_1|_v$,
$|x_4|_v \le |x_3|_v \le |x_1|_v$, and both pairs violate the badness bound
$H_Y = C_{\mathrm{sep}} (\log Y)^{\rho + 4} + \log 4$, then $x_1 = x_3$ and $x_2 = x_4$. -/
private lemma eq_of_add_eq_of_good_ordered
    {Γ : Subgroup Fˣ} {ρ : ℕ}
    (v : TauCeti.GlobalNumberFields.Place F)
    {C_sep Y : ℝ} {P : Set F} {G : Set Γ}
    (hsep : ∀ {m m' : F}, m ∈ P \ {0} → m' ∈ P \ {0} → ∀ {g g' : Γ}, g ∈ G → g' ∈ G →
      m * (((g : Γ) : Fˣ) : F) ≠ m' * (((g' : Γ) : Fˣ) : F) →
      Real.exp (-C_sep * (Real.log Y) ^ (ρ + 4)) ≤
        placeAbsVal v ((m * (((g : Γ) : Fˣ) : F)) / (m' * (((g' : Γ) : Fˣ) : F)) - 1))
    {x₁ x₂ x₃ x₄ : F}
    (hx₁ : x₁ ∈ mulLatticeProd (P \ {0}) G) (hx₂ : x₂ ∈ mulLatticeProd (P \ {0}) G)
    (hx₃ : x₃ ∈ mulLatticeProd (P \ {0}) G) (hx₄ : x₄ ∈ mulLatticeProd (P \ {0}) G)
    (hg₁₂ : ¬(|placeLog v x₁ - placeLog v x₂| ≤ C_sep * (Real.log Y) ^ (ρ + 4) + Real.log 4))
    (hg₃₄ : ¬(|placeLog v x₃ - placeLog v x₄| ≤ C_sep * (Real.log Y) ^ (ρ + 4) + Real.log 4))
    (hle₁₂ : placeAbsVal v x₂ ≤ placeAbsVal v x₁)
    (hle₃₄ : placeAbsVal v x₄ ≤ placeAbsVal v x₃)
    (hle₃₁ : placeAbsVal v x₃ ≤ placeAbsVal v x₁)
    (hsum : x₁ + x₂ = x₃ + x₄) :
    x₁ = x₃ ∧ x₂ = x₄ := by
  set H_Y : ℝ := C_sep * (Real.log Y) ^ (ρ + 4) + Real.log 4
  have hx₁_ne : x₁ ≠ 0 := ne_zero_of_mem_mulLatticeProd_sdiff_zero hx₁
  have hx₂_ne : x₂ ≠ 0 := ne_zero_of_mem_mulLatticeProd_sdiff_zero hx₂
  have hx₃_ne : x₃ ≠ 0 := ne_zero_of_mem_mulLatticeProd_sdiff_zero hx₃
  have hx₄_ne : x₄ ≠ 0 := ne_zero_of_mem_mulLatticeProd_sdiff_zero hx₄
  have hx₁_pos : 0 < placeAbsVal v x₁ := AbsoluteValue.pos (placeAbsVal v) hx₁_ne
  have hx₂_lt : placeAbsVal v x₂ < Real.exp (-H_Y) * placeAbsVal v x₁ :=
    placeAbsVal_lt_exp_neg_mul_of_not_abs_placeLog_sub_le v hx₁_ne hx₂_ne hle₁₂ hg₁₂
  have hx₄_lt₃ : placeAbsVal v x₄ < Real.exp (-H_Y) * placeAbsVal v x₃ :=
    placeAbsVal_lt_exp_neg_mul_of_not_abs_placeLog_sub_le v hx₃_ne hx₄_ne hle₃₄ hg₃₄
  have hx₄_lt : placeAbsVal v x₄ < Real.exp (-H_Y) * placeAbsVal v x₁ :=
    hx₄_lt₃.trans_le (mul_le_mul_of_nonneg_left hle₃₁ (Real.exp_pos _).le)
  have hdiff : x₃ - x₁ = x₂ - x₄ := by
    calc x₃ - x₁ = (x₃ + x₄) - x₁ - x₄ := by ring
      _ = (x₁ + x₂) - x₁ - x₄ := by rw [hsum]
      _ = x₂ - x₄ := by ring
  have hdiv_eq : x₃ / x₁ - 1 = (x₂ - x₄) / x₁ := by
    rw [← hdiff, sub_div, div_self hx₁_ne]
  have htri : placeAbsVal v (x₂ - x₄) ≤ placeAbsVal v x₂ + placeAbsVal v x₄ := by
    rw [sub_eq_add_neg, ← (placeAbsVal v).map_neg x₄]
    exact (placeAbsVal v).add_le x₂ (-x₄)
  have hquot_lt : placeAbsVal v (x₃ / x₁ - 1) < 2 * Real.exp (-H_Y) := by
    rw [hdiv_eq, map_div₀, div_lt_iff₀ hx₁_pos]
    linarith
  have hexp_H : 2 * Real.exp (-H_Y) < Real.exp (-C_sep * (Real.log Y) ^ (ρ + 4)) := by
    have hsplit : -H_Y = -C_sep * (Real.log Y) ^ (ρ + 4) + (-Real.log 4) := by
      dsimp only [H_Y]
      ring
    rw [hsplit, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    have hexp_pos : 0 < Real.exp (-C_sep * (Real.log Y) ^ (ρ + 4)) := Real.exp_pos _
    linarith
  have hlt_sep : placeAbsVal v (x₃ / x₁ - 1) < Real.exp (-C_sep * (Real.log Y) ^ (ρ + 4)) :=
    hquot_lt.trans hexp_H
  have hx₁₃ : x₁ = x₃ := by
    by_contra hne
    obtain ⟨m₁, hm₁, g₁, hg₁, hx₁_eq⟩ := mem_mulLatticeProd_iff.mp hx₁
    obtain ⟨m₃, hm₃, g₃, hg₃, hx₃_eq⟩ := mem_mulLatticeProd_iff.mp hx₃
    have hne' : m₃ * (((g₃ : Γ) : Fˣ) : F) ≠ m₁ * (((g₁ : Γ) : Fˣ) : F) := by
      rw [hx₃_eq, hx₁_eq]
      exact Ne.symm hne
    have hge := hsep hm₃ hm₁ hg₃ hg₁ hne'
    rw [hx₃_eq, hx₁_eq] at hge
    linarith
  refine ⟨hx₁₃, ?_⟩
  rw [hx₁₃] at hsum
  exact add_left_cancel hsum

end Helpers

section MaximalSumset

variable {F : Type*} [Field F] [NumberField F]

private lemma ncard_bad_unorderedPairs_le
    {Γ : Subgroup Fˣ} {ρ : ℕ} (hρ : 1 ≤ ρ)
    (ψ : (Γ ⧸ CommGroup.torsion Γ) ≃* Multiplicative (Fin ρ → ℤ))
    (v : TauCeti.GlobalNumberFields.Place F)
    {c_G C_G C_strip H_Y Y : ℝ} (hCG : 1 ≤ C_G) (hCstrip_pos : 0 < C_strip)
    (hHY_pos : 0 < H_Y) (hY : 2 ≤ Y)
    {P : Set F} {G : Set Γ} (hP : P.Finite) (hG : IsMulLatticeSetAt ψ c_G C_G Y G)
    (hstrip_Y : ∀ {a b : ℝ}, a ≤ b →
      ({g' ∈ G | placeLog v (((g' : Γ) : Fˣ) : F) ∈ Set.Icc a b}.ncard : ℝ) ≤
        C_strip * Y ^ (ρ - 1) * (b - a + 1)) :
    ({p ∈ unorderedPairs (mulLatticeProd (P \ {0}) G) |
        Sym2.lift ⟨fun x y ↦ |placeLog v x - placeLog v y| ≤ H_Y,
          fun x y ↦ by dsimp only; rw [abs_sub_comm]⟩ p}.ncard : ℝ) ≤
      ((Nat.card (CommGroup.torsion Γ) : ℝ) * (3 * C_G) ^ ρ + 1) * C_strip *
        ((P \ {0}).ncard : ℝ) ^ 2 * Y ^ (2 * ρ - 1) * (2 * H_Y + 1) := by
  classical
  have hG_fin : G.Finite := ((isMulLatticeSetAt_iff ψ).mp hG).1
  have hPstar_fin : (P \ {0}).Finite := hP.sdiff
  set Pstar : Set F := P \ {0}
  set M : ℕ := Pstar.ncard
  set Astar : Set F := mulLatticeProd Pstar G
  set C_box : ℝ := (Nat.card (CommGroup.torsion Γ) : ℝ) * (3 * C_G) ^ ρ + 1
  have hCbox_pos : 0 < C_box := by positivity
  let bad : Sym2 F → Prop :=
    Sym2.lift ⟨fun x y ↦ |placeLog v x - placeLog v y| ≤ H_Y,
      fun x y ↦ by dsimp only; rw [abs_sub_comm]⟩
  let SP : Finset F := hPstar_fin.toFinset
  let SG : Finset Γ := hG_fin.toFinset
  let T : Finset (F × Γ × F) := SP ×ˢ (SG ×ˢ SP)
  let fib : F × Γ × F → Finset Γ := fun t ↦
    SG.filter fun g' ↦
      |placeLog v (t.1 * ((t.2.1 : Fˣ) : F)) - placeLog v (t.2.2 * ((g' : Fˣ) : F))| ≤ H_Y
  let pairMap : (Σ _ : F × Γ × F, Γ) → Sym2 F :=
    fun q ↦ s(q.1.1 * ((q.1.2.1 : Fˣ) : F), q.1.2.2 * ((q.2 : Fˣ) : F))
  have hbad_sub :
      {p ∈ unorderedPairs Astar | bad p} ⊆ ↑((T.sigma fib).image pairMap) := by
    rintro ⟨x, y⟩ hp
    obtain ⟨hxA, hyA⟩ := mk_mem_unorderedPairs_iff.mp hp.1
    have hxy_bad : |placeLog v x - placeLog v y| ≤ H_Y := hp.2
    obtain ⟨m, hm, g, hg, rfl⟩ := mem_mulLatticeProd_iff.mp hxA
    obtain ⟨m', hm', g', hg', rfl⟩ := mem_mulLatticeProd_iff.mp hyA
    rw [Finset.coe_image, Set.mem_image]
    refine ⟨⟨(m, g, m'), g'⟩, ?_, rfl⟩
    rw [Finset.mem_coe, Finset.mem_sigma]
    refine ⟨?_, ?_⟩
    · simp only [T, SP, SG, Finset.mem_product, Set.Finite.mem_toFinset]
      exact ⟨hm, hg, hm'⟩
    · simp only [fib, SG, Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨hg', hxy_bad⟩
  have hbad_le_sum :
      {p ∈ unorderedPairs Astar | bad p}.ncard ≤ ∑ t ∈ T, (fib t).card := by
    calc {p ∈ unorderedPairs Astar | bad p}.ncard
        ≤ (((T.sigma fib).image pairMap : Finset (Sym2 F)) : Set (Sym2 F)).ncard :=
          Set.ncard_le_ncard hbad_sub (Finset.finite_toSet _)
      _ = ((T.sigma fib).image pairMap).card := Set.ncard_coe_finset _
      _ ≤ (T.sigma fib).card := Finset.card_image_le
      _ = ∑ t ∈ T, (fib t).card := Finset.card_sigma T fib
  have hfib_le : ∀ t ∈ T, ((fib t).card : ℝ) ≤ C_strip * Y ^ (ρ - 1) * (2 * H_Y + 1) := by
    rintro ⟨m, g, m'⟩ ht
    simp only [T, SP, SG, Finset.mem_product, Set.Finite.mem_toFinset] at ht
    have hm'_ne : m' ≠ 0 := ht.2.2.2
    set c : ℝ := placeLog v (m * ((g : Fˣ) : F)) - placeLog v m'
    have hsub_strip :
        (fib (m, g, m') : Set Γ) ⊆
          {g' ∈ G | placeLog v (((g' : Γ) : Fˣ) : F) ∈ Set.Icc (c - H_Y) (c + H_Y)} := by
      intro g' hg'
      rw [Finset.mem_coe] at hg'
      simp only [fib, SG, Finset.mem_filter, Set.Finite.mem_toFinset] at hg'
      refine ⟨hg'.1, ?_⟩
      have hdiff_c :
          placeLog v (m * ((g : Fˣ) : F)) - placeLog v (m' * ((g' : Fˣ) : F)) =
            c - placeLog v (((g' : Γ) : Fˣ) : F) := by
        rw [placeLog_mul v hm'_ne (g' : Fˣ).ne_zero]
        dsimp only [c]; ring
      have habs := hg'.2
      rw [hdiff_c, abs_sub_le_iff] at habs
      exact ⟨by linarith, by linarith⟩
    have hstrip_fin :
        {g' ∈ G | placeLog v (((g' : Γ) : Fˣ) : F) ∈ Set.Icc (c - H_Y) (c + H_Y)}.Finite :=
      hG_fin.subset fun _ h ↦ h.1
    have hcard_strip :
        (fib (m, g, m')).card ≤
          {g' ∈ G | placeLog v (((g' : Γ) : Fˣ) : F) ∈ Set.Icc (c - H_Y) (c + H_Y)}.ncard := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub_strip hstrip_fin
    have hstrip_real := hstrip_Y (a := c - H_Y) (b := c + H_Y) (by linarith)
    have hlen_eq : (c + H_Y) - (c - H_Y) + 1 = 2 * H_Y + 1 := by ring
    rw [hlen_eq] at hstrip_real
    exact (Nat.cast_le.mpr hcard_strip).trans hstrip_real
  have hT_card : (T.card : ℝ) = (M : ℝ) ^ 2 * (G.ncard : ℝ) := by
    have hSP : SP.card = M := by rw [← Set.ncard_coe_finset SP, Set.Finite.coe_toFinset]
    have hSG : SG.card = G.ncard := by rw [← Set.ncard_coe_finset SG, Set.Finite.coe_toFinset]
    rw [Finset.card_product, Finset.card_product, Nat.cast_mul, Nat.cast_mul, hSP, hSG]
    ring
  have hG_ub : (G.ncard : ℝ) ≤ C_box * Y ^ ρ := by
    calc (G.ncard : ℝ)
        ≤ (Nat.card (CommGroup.torsion Γ) : ℝ) * (3 * C_G * Y) ^ ρ :=
          ncard_le_of_isMulLatticeSetAt ψ hCG hY hG
      _ = ((Nat.card (CommGroup.torsion Γ) : ℝ) * (3 * C_G) ^ ρ) * Y ^ ρ := by
          rw [mul_pow, ← mul_assoc]
      _ ≤ C_box * Y ^ ρ := by dsimp only [C_box]; gcongr; linarith
  have hYpow_eq : Y ^ ρ * Y ^ (ρ - 1) = Y ^ (2 * ρ - 1) := by
    rw [← pow_add]; congr 1; omega
  calc ({p ∈ unorderedPairs Astar | bad p}.ncard : ℝ)
      ≤ ((∑ t ∈ T, (fib t).card : ℕ) : ℝ) := by exact_mod_cast hbad_le_sum
    _ = ∑ t ∈ T, ((fib t).card : ℝ) := Nat.cast_sum _ _
    _ ≤ ∑ _t ∈ T, C_strip * Y ^ (ρ - 1) * (2 * H_Y + 1) := Finset.sum_le_sum hfib_le
    _ = (T.card : ℝ) * (C_strip * Y ^ (ρ - 1) * (2 * H_Y + 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (M : ℝ) ^ 2 * (G.ncard : ℝ) * (C_strip * Y ^ (ρ - 1) * (2 * H_Y + 1)) := by rw [hT_card]
    _ ≤ (M : ℝ) ^ 2 * (C_box * Y ^ ρ) * (C_strip * Y ^ (ρ - 1) * (2 * H_Y + 1)) := by gcongr
    _ = C_box * C_strip * (M : ℝ) ^ 2 * (Y ^ ρ * Y ^ (ρ - 1)) * (2 * H_Y + 1) := by ring
    _ = C_box * C_strip * (M : ℝ) ^ 2 * Y ^ (2 * ρ - 1) * (2 * H_Y + 1) := by rw [hYpow_eq]

/-- **Unordered collision bound for low-ratio-height lattice products**: for a subgroup
$\Gamma \le F^\times$ of torsion-free rank $\rho \ge 1$ with quotient isomorphism
$\psi : \Gamma / \Gamma_{\mathrm{tors}} \xrightarrow{\sim} \mathbb{Z}^\rho$ and fixed parameters
$C_h > 0$, $c_G > 0$, and $C_G \ge 1$, there exists $C > 0$ such that whenever $Y \ge 2$,
$P \subseteq F$ is finite with $P \setminus \{0\}$ nonempty and $R(P) \le C_h \log Y$, and
$G \subseteq \Gamma$ satisfies `IsMulLatticeSetAt ψ c_G C_G Y G`, the product set $A = P \cdot G$
satisfies $\mathrm{Col}_{\mathrm{un}}(A) \le C\,|P \setminus \{0\}|^2 Y^{2\rho - 1}
(\log Y)^{\rho + 4}$. -/
theorem exists_unorderedCollisionExcess_mulLatticeProd_le
    {Γ : Subgroup Fˣ} {ρ : ℕ} (hρ : 1 ≤ ρ)
    (ψ : (Γ ⧸ CommGroup.torsion Γ) ≃* Multiplicative (Fin ρ → ℤ))
    {C_h c_G C_G : ℝ} (hCh : 0 < C_h) (hcG : 0 < c_G) (hCG : 1 ≤ C_G) :
    ∃ C > 0, ∀ {Y : ℝ}, 2 ≤ Y → ∀ {P : Set F} {G : Set Γ},
      P.Finite → (P \ {0}).Nonempty →
      ratioHeight P ≤ C_h * Real.log Y →
      IsMulLatticeSetAt ψ c_G C_G Y G →
      (unorderedCollisionExcess (mulLatticeProd P G) : ℝ) ≤
        C * ((P \ {0}).ncard : ℝ) ^ 2 * Y ^ (2 * ρ - 1) * (Real.log Y) ^ (ρ + 4) := by
  classical
  obtain ⟨v, -, hv⟩ := exists_nontrivial_place_of_pos_rank ψ hρ
  obtain ⟨C_sep, hCsep_pos, hsep_all⟩ :=
    exists_bounded_translate_separation ψ v hCh (c_G := c_G) hCG
  obtain ⟨C_strip, hCstrip_pos, hstrip⟩ := exists_strip_Icc_ncard_le ψ hCG hv
  obtain ⟨_, -, C₁, hC₁_pos, hsize⟩ :=
    low_ratioHeight_mulLatticeProd_size_bounds ψ hCh hcG hCG
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  set K_H : ℝ := 2 * C_sep + (2 * Real.log 4 + 1) * (1 / (Real.log 2) ^ (ρ + 4))
  have hKH_pos : 0 < K_H := by positivity
  set C_box : ℝ := (Nat.card (CommGroup.torsion Γ) : ℝ) * (3 * C_G) ^ ρ + 1
  have hCbox_pos : 0 < C_box := by positivity
  set C_bad : ℝ := C_box * C_strip * K_H
  set C_zero : ℝ := (C₁ + 1) * (1 / (Real.log 2) ^ (ρ + 4))
  refine ⟨C_bad + C_zero, by positivity, ?_⟩
  intro Y hY P G hP hPne hRP hG
  have hG_fin : G.Finite := ((isMulLatticeSetAt_iff ψ).mp hG).1
  have hPstar_fin : (P \ {0}).Finite := hP.sdiff
  set Pstar : Set F := P \ {0}
  set M : ℕ := Pstar.ncard
  set A : Set F := mulLatticeProd P G
  set Astar : Set F := mulLatticeProd Pstar G
  have hA_fin : A.Finite := finite_mulLatticeProd hP hG_fin
  have hAstar_fin : Astar.Finite := finite_mulLatticeProd hPstar_fin hG_fin
  have hlogY_ge : Real.log 2 ≤ Real.log Y := Real.log_le_log two_pos hY
  have hlogY_pos : 0 < Real.log Y := hlog2.trans_le hlogY_ge
  set H_Y : ℝ := C_sep * (Real.log Y) ^ (ρ + 4) + Real.log 4
  have hHY_pos : 0 < H_Y := by positivity
  let bad : Sym2 F → Prop :=
    Sym2.lift ⟨fun x y ↦ |placeLog v x - placeLog v y| ≤ H_Y,
      fun x y ↦ by dsimp only; rw [abs_sub_comm]⟩
  -- Step A: good unordered representations have injective sums
  have hgood_inj : Set.InjOn addSum {p ∈ unorderedPairs Astar | ¬bad p} := by
    intro p hp q hq hsum_eq
    obtain ⟨a₁, a₂, rfl, ha_le⟩ := exists_mk_eq_and_placeAbsVal_le v p
    obtain ⟨b₁, b₂, rfl, hb_le⟩ := exists_mk_eq_and_placeAbsVal_le v q
    have ha_mem : a₁ ∈ Astar ∧ a₂ ∈ Astar := mk_mem_unorderedPairs_iff.mp hp.1
    have hb_mem : b₁ ∈ Astar ∧ b₂ ∈ Astar := mk_mem_unorderedPairs_iff.mp hq.1
    have ha_good : ¬(|placeLog v a₁ - placeLog v a₂| ≤ H_Y) := hp.2
    have hb_good : ¬(|placeLog v b₁ - placeLog v b₂| ≤ H_Y) := hq.2
    rw [addSum_mk, addSum_mk] at hsum_eq
    have hsep_inst := fun {m m' : F} (hm : m ∈ P \ {0}) (hm' : m' ∈ P \ {0})
        {g g' : Γ} (hg : g ∈ G) (hg' : g' ∈ G)
        (hne : m * (((g : Γ) : Fˣ) : F) ≠ m' * (((g' : Γ) : Fˣ) : F)) ↦
      hsep_all hY hP hRP hG hm hm' hg hg' hne
    rcases le_total (placeAbsVal v b₁) (placeAbsVal v a₁) with hba | hab
    · obtain ⟨rfl, rfl⟩ := eq_of_add_eq_of_good_ordered v hsep_inst ha_mem.1 ha_mem.2
        hb_mem.1 hb_mem.2 ha_good hb_good ha_le hb_le hba hsum_eq
      rfl
    · obtain ⟨rfl, rfl⟩ := eq_of_add_eq_of_good_ordered v hsep_inst hb_mem.1 hb_mem.2
        ha_mem.1 ha_mem.2 hb_good ha_good hb_le ha_le hab hsum_eq.symm
      rfl
  -- Step B & C: bound collision excess of A* via bad unordered pairs and strip bound
  have hcol_Astar_nat : unorderedCollisionExcess Astar ≤ {p ∈ unorderedPairs Astar | bad p}.ncard :=
    unorderedCollisionExcess_le_ncard_filter_of_injOn_compl hAstar_fin bad hgood_inj
  have hbad_bound := ncard_bad_unorderedPairs_le hρ ψ v hCG hCstrip_pos hHY_pos hY hP hG
    (fun hab ↦ hstrip hY hG hab)
  have h2HY_le : 2 * H_Y + 1 ≤ K_H * (Real.log Y) ^ (ρ + 4) := by
    have h1 := one_le_div_log_two_pow_mul_log_pow hY (ρ + 4)
    have hscale :
        2 * Real.log 4 + 1 ≤
          ((2 * Real.log 4 + 1) * (1 / (Real.log 2) ^ (ρ + 4))) * (Real.log Y) ^ (ρ + 4) := by
      calc 2 * Real.log 4 + 1
          = (2 * Real.log 4 + 1) * 1 := (mul_one _).symm
        _ ≤ (2 * Real.log 4 + 1) * ((1 / (Real.log 2) ^ (ρ + 4)) * (Real.log Y) ^ (ρ + 4)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ((2 * Real.log 4 + 1) * (1 / (Real.log 2) ^ (ρ + 4))) * (Real.log Y) ^ (ρ + 4) :=
            (mul_assoc _ _ _).symm
    calc 2 * H_Y + 1
        = 2 * C_sep * (Real.log Y) ^ (ρ + 4) + (2 * Real.log 4 + 1) := by dsimp only [H_Y]; ring
      _ ≤ 2 * C_sep * (Real.log Y) ^ (ρ + 4) +
            ((2 * Real.log 4 + 1) * (1 / (Real.log 2) ^ (ρ + 4))) * (Real.log Y) ^ (ρ + 4) :=
            add_le_add_right hscale _
      _ = K_H * (Real.log Y) ^ (ρ + 4) := by dsimp only [K_H]; ring
  have hcol_Astar :
      (unorderedCollisionExcess Astar : ℝ) ≤
        C_bad * (M : ℝ) ^ 2 * Y ^ (2 * ρ - 1) * (Real.log Y) ^ (ρ + 4) := by
    calc (unorderedCollisionExcess Astar : ℝ)
        ≤ ({p ∈ unorderedPairs Astar | bad p}.ncard : ℝ) := by exact_mod_cast hcol_Astar_nat
      _ ≤ C_box * C_strip * (M : ℝ) ^ 2 * Y ^ (2 * ρ - 1) * (2 * H_Y + 1) := hbad_bound
      _ ≤ C_box * C_strip * (M : ℝ) ^ 2 * Y ^ (2 * ρ - 1) * (K_H * (Real.log Y) ^ (ρ + 4)) :=
          mul_le_mul_of_nonneg_left h2HY_le (by positivity)
      _ = C_bad * (M : ℝ) ^ 2 * Y ^ (2 * ρ - 1) * (Real.log Y) ^ (ρ + 4) := by
          dsimp only [C_bad]; ring
  -- Step D: adjoin possible 0
  have hadjoin_nat :
      unorderedCollisionExcess A ≤ unorderedCollisionExcess Astar + Astar.ncard + 1 := by
    have h := unorderedCollisionExcess_le_sdiff_zero hA_fin
    rwa [sdiff_zero_mulLatticeProd] at h
  obtain ⟨-, hAstar_le_A, hA_le_C1, -, -⟩ := hsize hY hP hPne hRP hG
  have hAstar_ub : (Astar.ncard : ℝ) ≤ C₁ * ((M : ℝ) * Y ^ ρ) :=
    (Nat.cast_le.mpr hAstar_le_A).trans hA_le_C1
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr ((Set.ncard_pos hPstar_fin).mpr hPne)
  have hM_le_sq : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  have hY_pow_le : Y ^ ρ ≤ Y ^ (2 * ρ - 1) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have hMY_le : (M : ℝ) * Y ^ ρ ≤ (M : ℝ) ^ 2 * Y ^ (2 * ρ - 1) :=
    mul_le_mul hM_le_sq hY_pow_le (by positivity) (by positivity)
  have h1_le_M2Y : (1 : ℝ) ≤ (M : ℝ) ^ 2 * Y ^ (2 * ρ - 1) := by
    have hY_ge1 : (1 : ℝ) ≤ Y ^ ρ := one_le_pow₀ (by linarith)
    exact (one_le_mul_of_one_le_of_one_le hM1 hY_ge1).trans hMY_le
  have hextra :
      (Astar.ncard : ℝ) + 1 ≤
        C_zero * (M : ℝ) ^ 2 * Y ^ (2 * ρ - 1) * (Real.log Y) ^ (ρ + 4) := by
    have h1 := one_le_div_log_two_pow_mul_log_pow hY (ρ + 4)
    have hstep1 : (Astar.ncard : ℝ) + 1 ≤ (C₁ + 1) * ((M : ℝ) ^ 2 * Y ^ (2 * ρ - 1)) := by
      calc (Astar.ncard : ℝ) + 1
          ≤ C₁ * ((M : ℝ) * Y ^ ρ) + 1 := add_le_add_left hAstar_ub 1
        _ ≤ C₁ * ((M : ℝ) ^ 2 * Y ^ (2 * ρ - 1)) + (M : ℝ) ^ 2 * Y ^ (2 * ρ - 1) :=
            add_le_add (mul_le_mul_of_nonneg_left hMY_le hC₁_pos.le) h1_le_M2Y
        _ = (C₁ + 1) * ((M : ℝ) ^ 2 * Y ^ (2 * ρ - 1)) := by ring
    calc (Astar.ncard : ℝ) + 1
        ≤ ((C₁ + 1) * ((M : ℝ) ^ 2 * Y ^ (2 * ρ - 1))) * 1 := by rw [mul_one]; exact hstep1
      _ ≤ ((C₁ + 1) * ((M : ℝ) ^ 2 * Y ^ (2 * ρ - 1))) *
            ((1 / (Real.log 2) ^ (ρ + 4)) * (Real.log Y) ^ (ρ + 4)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C_zero * (M : ℝ) ^ 2 * Y ^ (2 * ρ - 1) * (Real.log Y) ^ (ρ + 4) := by
          dsimp only [C_zero]; ring
  calc (unorderedCollisionExcess A : ℝ)
      ≤ (unorderedCollisionExcess Astar : ℝ) + ((Astar.ncard : ℝ) + 1) := by
          have hreal : (unorderedCollisionExcess A : ℝ) ≤
              (unorderedCollisionExcess Astar : ℝ) + (Astar.ncard : ℝ) + 1 := by
            exact_mod_cast hadjoin_nat
          linarith
    _ ≤ C_bad * (M : ℝ) ^ 2 * Y ^ (2 * ρ - 1) * (Real.log Y) ^ (ρ + 4) +
          C_zero * (M : ℝ) ^ 2 * Y ^ (2 * ρ - 1) * (Real.log Y) ^ (ρ + 4) :=
        add_le_add hcol_Astar hextra
    _ = (C_bad + C_zero) * (M : ℝ) ^ 2 * Y ^ (2 * ρ - 1) * (Real.log Y) ^ (ρ + 4) := by ring

/-- **Explicit-exponent asymptotically maximal sumsets for low-ratio-height products**: for a
subgroup $\Gamma \le F^\times$ of torsion-free rank $\rho \ge 1$ with quotient isomorphism
$\psi : \Gamma / \Gamma_{\mathrm{tors}} \xrightarrow{\sim} \mathbb{Z}^\rho$ and fixed parameters
$C_h > 0$, $c_G > 0$, and $C_G \ge 1$, there exists $K > 0$ such that for any $Y \ge 2$, any finite
$P \subseteq F$ with $P \setminus \{0\}$ nonempty and $R(P) \le C_h \log Y$, and any
$G \subseteq \Gamma$ satisfying `IsMulLatticeSetAt ψ c_G C_G Y G`, the product set $A = P \cdot G$
satisfies $\bigl||A + A| / |A|^2 - 1 / 2\bigr| \le K (\log Y)^{3\rho + 4} / Y$. -/
theorem exists_maximal_sumset_of_low_ratioHeight_explicit
    {Γ : Subgroup Fˣ} {ρ : ℕ} (hρ : 1 ≤ ρ)
    (ψ : (Γ ⧸ CommGroup.torsion Γ) ≃* Multiplicative (Fin ρ → ℤ))
    {C_h c_G C_G : ℝ} (hCh : 0 < C_h) (hcG : 0 < c_G) (hCG : 1 ≤ C_G) :
    ∃ K > 0, ∀ {Y : ℝ}, 2 ≤ Y → ∀ {P : Set F} {G : Set Γ},
      P.Finite → (P \ {0}).Nonempty →
      ratioHeight P ≤ C_h * Real.log Y →
      IsMulLatticeSetAt ψ c_G C_G Y G →
      |(((mulLatticeProd P G + mulLatticeProd P G).ncard : ℝ) /
          ((mulLatticeProd P G).ncard : ℝ) ^ 2) - 1 / 2| ≤
        K * (Real.log Y) ^ (3 * ρ + 4) / Y := by
  obtain ⟨C_col, hCcol_pos, hcol⟩ :=
    exists_unorderedCollisionExcess_mulLatticeProd_le hρ ψ hCh hcG hCG
  obtain ⟨c₁, hc₁_pos, _, -, hsize⟩ :=
    low_ratioHeight_mulLatticeProd_size_bounds ψ hCh hcG hCG
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K₁ : ℝ := (1 / (2 * c_G)) * (1 / (Real.log 2) ^ (3 * ρ + 4))
  set K₂ : ℝ := C_col / c₁ ^ 2
  refine ⟨K₁ + K₂, by positivity, ?_⟩
  intro Y hY P G hP hPne hRP hG
  have hY_pos : 0 < Y := by linarith
  have hlogY_pos : 0 < Real.log Y := hlog2.trans_le (Real.log_le_log two_pos hY)
  have hG_fin : G.Finite := ((isMulLatticeSetAt_iff ψ).mp hG).1
  set M : ℕ := (P \ {0}).ncard
  set A : Set F := mulLatticeProd P G
  set Astar : Set F := mulLatticeProd (P \ {0}) G
  have hA_fin : A.Finite := finite_mulLatticeProd hP hG_fin
  have hPstar_fin : (P \ {0}).Finite := hP.sdiff
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr ((Set.ncard_pos hPstar_fin).mpr hPne)
  obtain ⟨hAstar_lb, hAstar_le_A, -, -, hA_lb_G⟩ := hsize hY hP hPne hRP hG
  have hA_pos : (0 : ℝ) < (A.ncard : ℝ) :=
    lt_of_lt_of_le (by positivity) hA_lb_G
  have hA_ne : A.Nonempty := (Set.ncard_pos hA_fin).mp (Nat.cast_pos.mp hA_pos)
  have hid := ncard_add_self_div_sq_eq hA_fin hA_ne
  have hdiff_eq :
      ((A + A).ncard : ℝ) / (A.ncard : ℝ) ^ 2 - 1 / 2 =
        1 / (2 * (A.ncard : ℝ)) - (unorderedCollisionExcess A : ℝ) / (A.ncard : ℝ) ^ 2 := by
    linarith
  have habs_le :
      |((A + A).ncard : ℝ) / (A.ncard : ℝ) ^ 2 - 1 / 2| ≤
        1 / (2 * (A.ncard : ℝ)) + (unorderedCollisionExcess A : ℝ) / (A.ncard : ℝ) ^ 2 := by
    rw [hdiff_eq]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  -- Term 1: 1 / (2 * |A|) ≤ K₁ * (log Y)^(3ρ + 4) / Y
  have hY_le_pow : Y ≤ Y ^ ρ := by
    simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ Y) hρ
  have h2A_ge : 2 * c_G * Y ≤ 2 * (A.ncard : ℝ) := by
    have h1 : c_G * Y ≤ c_G * Y ^ ρ := mul_le_mul_of_nonneg_left hY_le_pow hcG.le
    linarith
  have hterm1 : 1 / (2 * (A.ncard : ℝ)) ≤ K₁ * (Real.log Y) ^ (3 * ρ + 4) / Y := by
    have h1 := one_le_div_log_two_pow_mul_log_pow hY (3 * ρ + 4)
    calc 1 / (2 * (A.ncard : ℝ))
        ≤ 1 / (2 * c_G * Y) := one_div_le_one_div_of_le (by positivity) h2A_ge
      _ = ((1 / (2 * c_G)) / Y) * 1 := by field_simp
      _ ≤ ((1 / (2 * c_G)) / Y) *
            ((1 / (Real.log 2) ^ (3 * ρ + 4)) * (Real.log Y) ^ (3 * ρ + 4)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = K₁ * (Real.log Y) ^ (3 * ρ + 4) / Y := by
          dsimp only [K₁]; ring
  -- Term 2: Col_un(A) / |A|^2 ≤ K₂ * (log Y)^(3ρ + 4) / Y
  have hA_lb_star : c₁ * ((M : ℝ) * Y ^ ρ / (Real.log Y) ^ ρ) ≤ (A.ncard : ℝ) :=
    hAstar_lb.trans (Nat.cast_le.mpr hAstar_le_A)
  have hAsq_lb :
      (c₁ * ((M : ℝ) * Y ^ ρ / (Real.log Y) ^ ρ)) ^ 2 ≤ (A.ncard : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hA_lb_star 2
  have hcol_bound := hcol hY hP hPne hRP hG
  have hY2ρ : (Y ^ ρ) ^ 2 = Y ^ (2 * ρ - 1) * Y := by
    rw [← pow_mul, ← pow_succ]
    congr 1
    omega
  have hlog_pow :
      (Real.log Y) ^ (ρ + 4) * ((Real.log Y) ^ ρ) ^ 2 = (Real.log Y) ^ (3 * ρ + 4) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hterm2 :
      (unorderedCollisionExcess A : ℝ) / (A.ncard : ℝ) ^ 2 ≤
        K₂ * (Real.log Y) ^ (3 * ρ + 4) / Y := by
    have hden_pos : 0 < (c₁ * ((M : ℝ) * Y ^ ρ / (Real.log Y) ^ ρ)) ^ 2 := by positivity
    calc (unorderedCollisionExcess A : ℝ) / (A.ncard : ℝ) ^ 2
        ≤ (C_col * (M : ℝ) ^ 2 * Y ^ (2 * ρ - 1) * (Real.log Y) ^ (ρ + 4)) /
            (A.ncard : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hcol_bound (sq_nonneg _)
      _ ≤ (C_col * (M : ℝ) ^ 2 * Y ^ (2 * ρ - 1) * (Real.log Y) ^ (ρ + 4)) /
            (c₁ * ((M : ℝ) * Y ^ ρ / (Real.log Y) ^ ρ)) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hAsq_lb
      _ = K₂ * (Real.log Y) ^ (3 * ρ + 4) / Y := by
          dsimp only [K₂]
          have hc₁_ne : c₁ ≠ 0 := hc₁_pos.ne'
          have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
          have hY_ne : Y ≠ 0 := hY_pos.ne'
          have hlogY_ne : Real.log Y ≠ 0 := hlogY_pos.ne'
          rw [mul_pow, div_pow, mul_pow, hY2ρ]
          field_simp
          rw [← hlog_pow]
  calc |((A + A).ncard : ℝ) / (A.ncard : ℝ) ^ 2 - 1 / 2|
      ≤ 1 / (2 * (A.ncard : ℝ)) + (unorderedCollisionExcess A : ℝ) / (A.ncard : ℝ) ^ 2 := habs_le
    _ ≤ K₁ * (Real.log Y) ^ (3 * ρ + 4) / Y + K₂ * (Real.log Y) ^ (3 * ρ + 4) / Y :=
        add_le_add hterm1 hterm2
    _ = (K₁ + K₂) * (Real.log Y) ^ (3 * ρ + 4) / Y := by ring

/-- **Asymptotically maximal sumsets for low-ratio-height products**: for a subgroup
$\Gamma \le F^\times$ of torsion-free rank $\rho \ge 1$ with quotient isomorphism
$\psi : \Gamma / \Gamma_{\mathrm{tors}} \xrightarrow{\sim} \mathbb{Z}^\rho$ and fixed constants
$C_h > 0$, $c_G > 0$, and $C_G \ge 1$, there exist constants $C > 0$ and $K > 0$ such that for
every scale $Y \ge 2$, every finite set $P \subseteq F$ with $P \setminus \{0\}$ nonempty and
$R(P) \le C_h \log Y$, and every finite set $G \subseteq \Gamma$ with
$\psi(\pi(G)) \subseteq [-C_G Y, C_G Y]^\rho$ and $|G| \ge c_G Y^\rho$, the product set
$A = P \cdot G$ satisfies $\bigl||A + A| / |A|^2 - 1 / 2\bigr| \le K (\log Y)^C / Y$. -/
theorem exists_maximal_sumset_of_low_ratioHeight
    {Γ : Subgroup Fˣ} {ρ : ℕ} (hρ : 1 ≤ ρ)
    (ψ : (Γ ⧸ CommGroup.torsion Γ) ≃* Multiplicative (Fin ρ → ℤ))
    {C_h c_G C_G : ℝ} (hCh : 0 < C_h) (hcG : 0 < c_G) (hCG : 1 ≤ C_G) :
    ∃ C > (0 : ℝ), ∃ K > 0, ∀ {Y : ℝ}, 2 ≤ Y → ∀ {P : Set F} {G : Set Γ},
      P.Finite → (P \ {0}).Nonempty → G.Finite →
      ratioHeight P ≤ C_h * Real.log Y →
      (∀ g ∈ G, ∀ i : Fin ρ, |(latticeExp ψ g i : ℝ)| ≤ C_G * Y) →
      c_G * Y ^ ρ ≤ (G.ncard : ℝ) →
      |(((mulLatticeProd P G + mulLatticeProd P G).ncard : ℝ) /
          ((mulLatticeProd P G).ncard : ℝ) ^ 2) - 1 / 2| ≤
        K * (Real.log Y) ^ C / Y := by
  obtain ⟨K, hK, hexp⟩ :=
    exists_maximal_sumset_of_low_ratioHeight_explicit hρ ψ hCh hcG hCG
  refine ⟨((3 * ρ + 4 : ℕ) : ℝ), by positivity, K, hK, ?_⟩
  intro Y hY P G hP hPne hG_fin hRP hbox hG_lb
  have hG : IsMulLatticeSetAt ψ c_G C_G Y G :=
    (isMulLatticeSetAt_iff ψ).mpr ⟨hG_fin, hbox, hG_lb⟩
  rw [Real.rpow_natCast]
  exact hexp hY hP hPne hRP hG

end MaximalSumset

end Papers.arxiv_2610_26737
