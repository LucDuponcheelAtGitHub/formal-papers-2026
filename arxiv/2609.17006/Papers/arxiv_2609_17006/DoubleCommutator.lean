module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ihechukwu Chinyere, "Unipotence of a double
   commutator with transvections", arXiv:2609.17006, https://arxiv.org/abs/2609.17006. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17006.RankOneTransvection

import PaperLib.LinearAlgebra.End.RankOne
import TauCeti.LinearAlgebra.Unimodular

/-!
# Annihilating Functionals and Trivial Double Commutators with Transvections (`arXiv:2609.17006v2`)

This module formalizes the annihilating linear functional construction, its dimension-$2$ sharpness,
the main trivial double commutator theorem with nonidentity rank-one transvections, its unimodular
and `LinearEquiv.transvections` refinements, the affirmative unipotence consequence for
Problem 10.46 of the *Kourovka Notebook* over nonzero commutative rings with identity, and concrete
witnesses over $\mathbb{Z}/6\mathbb{Z}$ from Ihechukwu Chinyere, *Unipotence of a double commutator
with transvections* (`arXiv:2609.17006v2`).

Given any nonzero commutative ring $R$ with identity, an $R$-module $V$ equipped with a basis $b$
admitting at least three distinct indices $i, j, k$, and $\sigma \in \mathrm{GL}_R(V)$, we first
construct a nonzero functional $f \in V^*$ annihilating both $v = b_i$ and $\sigma(v)$. Setting
$N = f \otimes v$, $\tau_1 = 1 + N$, and $M = \sigma N \sigma^{-1}$, the commutator
$A = [\sigma, \tau_1] = \sigma \tau_1 \sigma^{-1} \tau_1^{-1} = 1 + M - N - M N$ commutes both with
$1 + M N$ (used as $\tau_2$ when $M N \neq 0$) and, when $M N = 0$, with $\tau_1 = 1 + N$ itself,
yielding $[[\sigma, \tau_1], \tau_2] = 1$ with unimodular direction vectors in both branches.

## Main declarations

- `Module.Basis.exists_dual_ne_zero_apply_eq_zero`,
  `LinearMap.exists_dual_ne_zero_apply_single_eq_zero_and_apply_eq_zero`: existence of a nonzero
  linear functional over a nontrivial commutative ring annihilating a basis vector $b_i$ (or a
  standard basis vector $e_i \in R^n$ for $n \ge 3$) together with an arbitrary vector $w$.
- `LinearMap.eq_zero_of_apply_fin_two_single_eq_zero`,
  `LinearMap.not_exists_dual_ne_zero_fin_two_int`: sharpness of the hypothesis $n \ge 3$ in the
  annihilating-functional construction at $n = 2$.
- `LinearMap.GeneralLinearGroup.exists_unimodular_transvection_double_commutator_eq_one_of_basis`,
  `LinearMap.GeneralLinearGroup.exists_isRankOneTransvection_double_commutator_eq_one_of_basis`:
  coordinate-free basis formulations producing nonidentity rank-one transvections $\tau_1, \tau_2$
  with unimodular direction vectors satisfying $\big[[\sigma, \tau_1], \tau_2\big] = 1$.
- `Matrix.GeneralLinearGroup.exists_isRankOneTransvection_double_commutator_eq_one`,
  `Matrix.GeneralLinearGroup.exists_unimodular_isRankOneTransvection_double_commutator_eq_one`,
  `LinearEquiv.exists_mem_transvections_double_commutator_eq_one`,
  `Matrix.GeneralLinearGroup.exists_isRankOneTransvection_isUnipotent_double_commutator`: main
  matrix theorem on $\mathrm{GL}_n(R)$ for $n \ge 3$, its unimodular-direction refinement, its
  formulation in terms of `LinearEquiv.transvections`, and the resulting unipotence of the double
  commutator.
- `Matrix.GeneralLinearGroup.zmod6ZeroDivisorShear`,
  `Matrix.GeneralLinearGroup.isRankOneTransvection_zmod6ZeroDivisorShear`,
  `Matrix.GeneralLinearGroup.zmod6Fin3Cycle`,
  `Matrix.GeneralLinearGroup.zmod6Fin3Cycle_ne_one`,
  `Matrix.GeneralLinearGroup.not_isUnipotent_zmod6Fin3Cycle`,
  `Matrix.GeneralLinearGroup.exists_double_commutator_eq_one_zmod6Fin3Cycle`: explicit rank-one
  zero-divisor shear and non-identity, non-unipotent $3$-cycle permutation matrix in
  $\mathrm{GL}_3(\mathbb{Z}/6\mathbb{Z})$ witnessing the main theorem over a commutative ring with
  zero divisors.

## Source correspondence

- Lemma `\label{lem:functional}` (`TrivTrans.tex`, lines 149–155):
  `Module.Basis.exists_dual_ne_zero_apply_eq_zero`,
  `LinearMap.exists_dual_ne_zero_apply_single_eq_zero_and_apply_eq_zero`.
- Remark following `\label{lem:functional}` (`TrivTrans.tex`, lines 157–159):
  `LinearMap.eq_zero_of_apply_fin_two_single_eq_zero`,
  `LinearMap.not_exists_dual_ne_zero_fin_two_int`.
- Theorem `\label{main}` and Remark `\label{rem:unimodular}` (`TrivTrans.tex`, lines 78, 129–131,
  161–204):
  `LinearMap.GeneralLinearGroup.exists_unimodular_transvection_double_commutator_eq_one_of_basis`,
  `LinearMap.GeneralLinearGroup.exists_isRankOneTransvection_double_commutator_eq_one_of_basis`,
  `Matrix.GeneralLinearGroup.exists_unimodular_isRankOneTransvection_double_commutator_eq_one`,
  `Matrix.GeneralLinearGroup.exists_isRankOneTransvection_double_commutator_eq_one`,
  `LinearEquiv.exists_mem_transvections_double_commutator_eq_one`.
- Abstract and Introduction — Kourovka Notebook Problem 10.46 unipotence consequence
  (`TrivTrans.tex`, lines 67, 82):
  `Matrix.GeneralLinearGroup.exists_isRankOneTransvection_isUnipotent_double_commutator`.
- Introduction — persistence over nonzero commutative rings with zero divisors
  (`TrivTrans.tex`, line 86):
  `Matrix.GeneralLinearGroup.zmod6_two_mul_three_eq_zero`,
  `Matrix.GeneralLinearGroup.zmod6ZeroDivisorShear`,
  `Matrix.GeneralLinearGroup.zmod6ZeroDivisorShear_def`,
  `Matrix.GeneralLinearGroup.isRankOneTransvection_zmod6ZeroDivisorShear`,
  `Matrix.GeneralLinearGroup.zmod6Fin3Cycle`,
  `Matrix.GeneralLinearGroup.zmod6Fin3Cycle_def`,
  `Matrix.GeneralLinearGroup.zmod6Fin3Cycle_apply`,
  `Matrix.GeneralLinearGroup.zmod6Fin3Cycle_ne_one`,
  `Matrix.GeneralLinearGroup.not_isUnipotent_zmod6Fin3Cycle`,
  `Matrix.GeneralLinearGroup.exists_double_commutator_eq_one_zmod6Fin3Cycle`.

-/

public section

open scoped commutatorElement Matrix

namespace Papers.arxiv_2609_17006

/-! ### Annihilating Linear Functionals and Sharpness at $n = 2$ -/

namespace Module.Basis

/-- Over a nontrivial commutative ring $R$, if an $R$-module $V$ has a basis $b$ with an index $i$
and two distinct indices $j \neq k$ both different from $i$, then for every vector $w \in V$ there
exists a nonzero linear functional $f \in V^*$ satisfying $f(b_i) = 0$ and $f(w) = 0$. -/
theorem exists_dual_ne_zero_apply_eq_zero
    {R V ι : Type*} [CommRing R] [Nontrivial R] [AddCommGroup V] [Module R V]
    (b : Module.Basis ι R V) {i j k : ι} (hji : j ≠ i) (hki : k ≠ i) (hjk : j ≠ k) (w : V) :
    ∃ f : Module.Dual R V, f ≠ 0 ∧ f (b i) = 0 ∧ f w = 0 := by
  classical
  let wj : R := b.coord j w
  let wk : R := b.coord k w
  have hji_zero : b.coord j (b i) = 0 := by simp [hji.symm]
  have hki_zero : b.coord k (b i) = 0 := by simp [hki.symm]
  have hjj_one : b.coord j (b j) = 1 := by simp
  have hkk_one : b.coord k (b k) = 1 := by simp
  by_cases h : wj ≠ 0 ∨ wk ≠ 0
  · refine ⟨wk • b.coord j - wj • b.coord k, ?_, ?_, ?_⟩
    · intro hf0
      rcases h with hwj | hwk
      · have hbk := DFunLike.congr_fun hf0 (b k)
        have hjk_zero : b.coord j (b k) = 0 := by simp [hjk.symm]
        rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, hjk_zero, hkk_one,
          smul_zero, smul_eq_mul, mul_one, zero_sub, LinearMap.zero_apply, neg_eq_zero] at hbk
        exact hwj hbk
      · have hbj := DFunLike.congr_fun hf0 (b j)
        have hkj_zero : b.coord k (b j) = 0 := by simp [hjk]
        rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, hjj_one, hkj_zero,
          smul_zero, sub_zero, smul_eq_mul, mul_one, LinearMap.zero_apply] at hbj
        exact hwk hbj
    · rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, hji_zero, hki_zero,
        smul_zero, smul_zero, sub_zero]
    · change wk • wj - wj • wk = 0
      rw [smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
  · push Not at h
    rcases h with ⟨hwj, -⟩
    refine ⟨b.coord j, ?_, hji_zero, hwj⟩
    intro hf0
    have hbj := DFunLike.congr_fun hf0 (b j)
    rw [hjj_one, LinearMap.zero_apply] at hbj
    exact one_ne_zero hbj

end Module.Basis

private lemma exists_fin_ne_and_ne_of_three_le {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    ∃ j k : Fin n, j ≠ i ∧ k ≠ i ∧ j ≠ k := by
  by_cases hi0 : i.val = 0
  · refine ⟨⟨1, by omega⟩, ⟨2, by omega⟩, ?_, ?_, ?_⟩ <;>
      simp [Fin.ext_iff, hi0]
  · by_cases hi1 : i.val = 1
    · refine ⟨⟨0, by omega⟩, ⟨2, by omega⟩, ?_, ?_, ?_⟩ <;>
        simp [Fin.ext_iff, hi1]
    · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_, ?_, ?_⟩
      · exact fun h ↦ hi0 (congrArg Fin.val h).symm
      · exact fun h ↦ hi1 (congrArg Fin.val h).symm
      · simp [Fin.ext_iff]

namespace LinearMap

/-- Over a nontrivial commutative ring $R$ with $n \ge 3$, for every standard basis index
$i \in \mathrm{Fin}\; n$ and every vector $w \in R^n$ there exists a nonzero linear functional
$f \in (R^n)^*$ annihilating both $e_i = \mathrm{Pi.single}\; i\; 1$ and $w$. -/
theorem exists_dual_ne_zero_apply_single_eq_zero_and_apply_eq_zero
    {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} (hn : 3 ≤ n)
    (i : Fin n) (w : Fin n → R) :
    ∃ f : Module.Dual R (Fin n → R),
      f ≠ 0 ∧ f (Pi.single i 1) = 0 ∧ f w = 0 := by
  obtain ⟨j, k, hji, hki, hjk⟩ := exists_fin_ne_and_ne_of_three_le hn i
  simpa [Pi.basisFun_apply] using
    Module.Basis.exists_dual_ne_zero_apply_eq_zero (Pi.basisFun R (Fin n)) hji hki hjk w

/-- Over any semiring $R$, a linear functional $f \in (R^2)^*$ that vanishes on both standard basis
vectors $e_0$ and $e_1$ of $\mathrm{Fin}\; 2 \to R$ is identically zero. -/
theorem eq_zero_of_apply_fin_two_single_eq_zero {R : Type*} [Semiring R]
    {f : Module.Dual R (Fin 2 → R)}
    (h0 : f (Pi.single 0 1) = 0) (h1 : f (Pi.single 1 1) = 0) :
    f = 0 := by
  apply DFunLike.ext
  intro x
  have hx : x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 := by
    ext i
    fin_cases i <;> simp
  rw [hx, map_add, map_smul, map_smul, h0, h1, smul_zero, smul_zero, add_zero,
    LinearMap.zero_apply]

/-- Over $\mathbb{Z}$ in dimension $n = 2$, no nonzero linear functional on $\mathbb{Z}^2$
simultaneously annihilates both standard basis vectors $e_0$ and $e_1$. -/
theorem not_exists_dual_ne_zero_fin_two_int :
    ¬ ∃ f : Module.Dual ℤ (Fin 2 → ℤ),
      f ≠ 0 ∧ f (Pi.single 0 1) = 0 ∧ f (Pi.single 1 1) = 0 := by
  rintro ⟨f, hf, h0, h1⟩
  exact hf (eq_zero_of_apply_fin_two_single_eq_zero h0 h1)

end LinearMap

/-! ### Trivial Double Commutators with Rank-One Transvections -/

private lemma commutatorElement_eq_one_of_mul_comm {G : Type*} [Group G] {a b : G}
    (h : a * b = b * a) : ⁅a, b⁆ = 1 := by
  rw [commutatorElement_def, h, mul_assoc b a a⁻¹, mul_inv_cancel, mul_one, mul_inv_cancel]

private lemma map_double_commutator_eq_one {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {σ τ₁ τ₂ : G} (h : ⁅⁅σ, τ₁⁆, τ₂⁆ = 1) :
    ⁅⁅e σ, e τ₁⁆, e τ₂⁆ = 1 := by
  have he := congrArg e h
  simpa only [commutatorElement_def, map_mul, map_inv, map_one] using he

namespace LinearMap.GeneralLinearGroup

open _root_.LinearMap (GeneralLinearGroup)
open _root_.LinearMap.GeneralLinearGroup

/-- Coordinate-free unimodular double commutator theorem: over a nontrivial commutative ring $R$, if
an $R$-module $V$ admits a basis $b$ with three distinct indices $i, j, k$, then for every
$\sigma \in \mathrm{GL}_R(V)$ there exist nonidentity rank-one transvections
$\tau_1, \tau_2 \in \mathrm{GL}_R(V)$ given by unimodular direction vectors $u_1, u_2 \in V$ and
nonzero functionals $f_1, f_2 \in V^*$ with $f_1(u_1) = 0$ and $f_2(u_2) = 0$ such that
$\big[[\sigma, \tau_1], \tau_2\big] = 1$. -/
theorem exists_unimodular_transvection_double_commutator_eq_one_of_basis
    {R V ι : Type*} [CommRing R] [Nontrivial R] [AddCommGroup V] [Module R V]
    (b : Module.Basis ι R V) {i j k : ι} (hji : j ≠ i) (hki : k ≠ i) (hjk : j ≠ k)
    (σ : GeneralLinearGroup R V) :
    ∃ (τ₁ τ₂ : GeneralLinearGroup R V) (u₁ u₂ : V) (f₁ f₂ : Module.Dual R V),
      Module.IsUnimodular R u₁ ∧ f₁ ≠ 0 ∧ f₁ u₁ = 0 ∧
        (τ₁ : Module.End R V) = 1 + f₁.smulRight u₁ ∧
      Module.IsUnimodular R u₂ ∧ f₂ ≠ 0 ∧ f₂ u₂ = 0 ∧
        (τ₂ : Module.End R V) = 1 + f₂.smulRight u₂ ∧
      τ₁ ≠ 1 ∧ τ₂ ≠ 1 ∧
      IsRankOneTransvection τ₁ ∧ IsRankOneTransvection τ₂ ∧
      ⁅⁅σ, τ₁⁆, τ₂⁆ = 1 := by
  classical
  let v : V := b i
  let w : V := (σ : Module.End R V) v
  obtain ⟨f, hf_ne, hfv, hfw⟩ := Module.Basis.exists_dual_ne_zero_apply_eq_zero b hji hki hjk w
  have hv_unimod : Module.IsUnimodular R v := b.isUnimodular i
  have hN_ne : f.smulRight v ≠ 0 := Module.IsUnimodular.smulRight_ne_zero hv_unimod hf_ne
  let N : Module.End R V := f.smulRight v
  let τ₁ : GeneralLinearGroup R V := transvection hfv
  have hτ₁_val : (τ₁ : Module.End R V) = 1 + N := val_transvection_eq_one_add_smulRight hfv
  have hτ₁_inv : (↑τ₁⁻¹ : Module.End R V) = 1 - N :=
    val_transvection_inv_eq_one_sub_smulRight hfv
  have hτ₁_trans : IsRankOneTransvection τ₁ := isRankOneTransvection_transvection hfv hN_ne
  let f' : Module.Dual R V := f ∘ₗ (↑σ⁻¹ : Module.End R V)
  let M : Module.End R V := (σ : Module.End R V) * N * (↑σ⁻¹ : Module.End R V)
  have hM_eq : M = f'.smulRight w := Module.End.mul_smulRight_mul_inv v f σ
  have hf'w : f' w = 0 := by
    have hinv_w : (↑σ⁻¹ : Module.End R V) w = v := by
      simpa only [_root_.mul_apply_eq_comp, _root_.one_apply_eq_self, w] using
        DFunLike.congr_fun (Units.inv_mul σ) v
    change f ((↑σ⁻¹ : Module.End R V) w) = 0
    rw [hinv_w, hfv]
  have hN_sq : N * N = 0 := by
    change f.smulRight v * f.smulRight v = 0
    rw [Module.End.smulRight_mul_smulRight_eq_smul, hfv, zero_smul]
  have hM_sq : M * M = 0 := by
    rw [hM_eq, Module.End.smulRight_mul_smulRight_eq_smul, hf'w, zero_smul]
  have hNM : N * M = 0 := by
    change f.smulRight v * M = 0
    rw [hM_eq, Module.End.smulRight_mul_smulRight_eq_smul, hfw, zero_smul]
  have hMN_sq : (M * N) * (M * N) = 0 := by
    rw [mul_assoc M N (M * N), ← mul_assoc N M N, hNM, zero_mul, mul_zero]
  let A : GeneralLinearGroup R V := ⁅σ, τ₁⁆
  have hA_val : (A : Module.End R V) = 1 + M - N - M * N := by
    have hconj : (σ : Module.End R V) * (1 + N) * (↑σ⁻¹ : Module.End R V) = 1 + M := by
      rw [mul_add, mul_one, add_mul, Units.mul_inv]
    change ((σ * τ₁ * σ⁻¹ * τ₁⁻¹ : GeneralLinearGroup R V) : Module.End R V) = 1 + M - N - M * N
    rw [Units.val_mul, Units.val_mul, Units.val_mul, hτ₁_val, hτ₁_inv, hconj]
    simp only [mul_sub, add_mul, mul_one, one_mul]
    abel
  by_cases hMN : M * N ≠ 0
  · let g : Module.Dual R V := f' v • f
    have hMN_eq : M * N = g.smulRight w := by
      change M * f.smulRight v = (f' v • f).smulRight w
      rw [hM_eq, Module.End.smulRight_mul_smulRight_eq_smul]
      ext x
      simp [LinearMap.smulRight_apply, mul_smul]
    have hgw : g w = 0 := by
      simp [g, hfw]
    have hg_ne : g ≠ 0 := by
      intro hg0
      apply hMN
      have h0 : (0 : Module.Dual R V).smulRight w = 0 := by ext x; simp
      rw [hMN_eq, hg0, h0]
    have hw_unimod : Module.IsUnimodular R w := isUnimodular_apply σ hv_unimod
    let τ₂ : GeneralLinearGroup R V := transvection hgw
    have hτ₂_val : (τ₂ : Module.End R V) = 1 + g.smulRight w :=
      val_transvection_eq_one_add_smulRight hgw
    have hτ₂_trans : IsRankOneTransvection τ₂ :=
      isRankOneTransvection_transvection hgw (hMN_eq ▸ hMN)
    have hA_comm : A * τ₂ = τ₂ * A := by
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, hA_val, hτ₂_val, ← hMN_eq]
      have hleft : (1 + M - N - M * N) * (M * N) = M * N := by
        have hNMN : N * (M * N) = 0 := by rw [← mul_assoc, hNM, zero_mul]
        have hMMN : M * (M * N) = 0 := by rw [← mul_assoc, hM_sq, zero_mul]
        simp only [sub_mul, add_mul, one_mul, hMMN, hNMN, hMN_sq, sub_zero, add_zero]
      have hright : (M * N) * (1 + M - N - M * N) = M * N := by
        have hMNM : (M * N) * M = 0 := by rw [mul_assoc, hNM, mul_zero]
        have hMNN : (M * N) * N = 0 := by rw [mul_assoc, hN_sq, mul_zero]
        simp only [mul_sub, mul_add, mul_one, hMNM, hMNN, hMN_sq, sub_zero, add_zero]
      rw [mul_add, mul_one, hleft, add_mul, one_mul, hright]
    exact ⟨τ₁, τ₂, v, w, f, g, hv_unimod, hf_ne, hfv, hτ₁_val, hw_unimod, hg_ne, hgw, hτ₂_val,
      hτ₁_trans.ne_one, hτ₂_trans.ne_one, hτ₁_trans, hτ₂_trans,
      commutatorElement_eq_one_of_mul_comm hA_comm⟩
  · push Not at hMN
    have hA_comm : A * τ₁ = τ₁ * A := by
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, hA_val, hMN, sub_zero, hτ₁_val]
      have hAN : (1 + M - N) * N = N := by
        simp only [sub_mul, add_mul, one_mul, hMN, hN_sq, add_zero, sub_zero]
      have hNA : N * (1 + M - N) = N := by
        simp only [mul_sub, mul_add, mul_one, hNM, hN_sq, add_zero, sub_zero]
      rw [mul_add, mul_one, hAN, add_mul, one_mul, hNA]
    exact ⟨τ₁, τ₁, v, v, f, f, hv_unimod, hf_ne, hfv, hτ₁_val, hv_unimod, hf_ne, hfv, hτ₁_val,
      hτ₁_trans.ne_one, hτ₁_trans.ne_one, hτ₁_trans, hτ₁_trans,
      commutatorElement_eq_one_of_mul_comm hA_comm⟩

/-- Over a nontrivial commutative ring $R$, if an $R$-module $V$ admits a basis $b$ with three
distinct indices $i, j, k$, then for every $\sigma \in \mathrm{GL}_R(V)$ there exist nonidentity
rank-one transvections $\tau_1, \tau_2 \in \mathrm{GL}_R(V)$ such that
$\big[[\sigma, \tau_1], \tau_2\big] = 1$. -/
theorem exists_isRankOneTransvection_double_commutator_eq_one_of_basis
    {R V ι : Type*} [CommRing R] [Nontrivial R] [AddCommGroup V] [Module R V]
    (b : Module.Basis ι R V) {i j k : ι} (hji : j ≠ i) (hki : k ≠ i) (hjk : j ≠ k)
    (σ : GeneralLinearGroup R V) :
    ∃ τ₁ τ₂ : GeneralLinearGroup R V,
      τ₁ ≠ 1 ∧ τ₂ ≠ 1 ∧
        IsRankOneTransvection τ₁ ∧ IsRankOneTransvection τ₂ ∧
        ⁅⁅σ, τ₁⁆, τ₂⁆ = 1 := by
  obtain ⟨τ₁, τ₂, -, -, -, -, -, -, -, -, -, -, -, -, hτ₁_ne, hτ₂_ne, hτ₁, hτ₂, hcomm⟩ :=
    exists_unimodular_transvection_double_commutator_eq_one_of_basis b hji hki hjk σ
  exact ⟨τ₁, τ₂, hτ₁_ne, hτ₂_ne, hτ₁, hτ₂, hcomm⟩

end LinearMap.GeneralLinearGroup

namespace Matrix.GeneralLinearGroup

open _root_.Matrix.GeneralLinearGroup (toLin)

/-- Unimodular-direction refinement on $\mathrm{GL}_n(R)$: over a nontrivial commutative ring $R$
with $n \ge 3$, for every $\sigma \in \mathrm{GL}_n(R)$ there exist nonidentity rank-one
transvections $\tau_1, \tau_2 \in \mathrm{GL}_n(R)$ represented by unimodular direction vectors
$u_1, u_2 \in R^n$ and nonzero linear functionals $f_1, f_2 \in (R^n)^*$ with $f_1(u_1) = 0$ and
$f_2(u_2) = 0$ such that $\big[[\sigma, \tau_1], \tau_2\big] = I_n$. -/
theorem exists_unimodular_isRankOneTransvection_double_commutator_eq_one
    {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} (hn : 3 ≤ n)
    (σ : GL (Fin n) R) :
    ∃ (τ₁ τ₂ : GL (Fin n) R) (u₁ u₂ : Fin n → R) (f₁ f₂ : Module.Dual R (Fin n → R)),
      Module.IsUnimodular R u₁ ∧ f₁ ≠ 0 ∧ f₁ u₁ = 0 ∧
        (τ₁ : Matrix (Fin n) (Fin n) R) = 1 + LinearMap.toMatrix' (f₁.smulRight u₁) ∧
      Module.IsUnimodular R u₂ ∧ f₂ ≠ 0 ∧ f₂ u₂ = 0 ∧
        (τ₂ : Matrix (Fin n) (Fin n) R) = 1 + LinearMap.toMatrix' (f₂.smulRight u₂) ∧
      τ₁ ≠ 1 ∧ τ₂ ≠ 1 ∧
      IsRankOneTransvection τ₁ ∧ IsRankOneTransvection τ₂ ∧
      ⁅⁅σ, τ₁⁆, τ₂⁆ = 1 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let j0 : Fin n := ⟨1, by omega⟩
  let k0 : Fin n := ⟨2, by omega⟩
  have hji : j0 ≠ i0 := by simp [i0, j0, Fin.ext_iff]
  have hki : k0 ≠ i0 := by simp [i0, k0, Fin.ext_iff]
  have hjk : j0 ≠ k0 := by simp [j0, k0, Fin.ext_iff]
  obtain ⟨τ₁', τ₂', u₁, u₂, f₁, f₂, hu₁, hf₁, hf₁u₁, hτ₁'_val, hu₂, hf₂, hf₂u₂, hτ₂'_val, -, -,
      hτ₁', hτ₂', hcomm⟩ :=
    LinearMap.GeneralLinearGroup.exists_unimodular_transvection_double_commutator_eq_one_of_basis
      (Pi.basisFun R (Fin n)) hji hki hjk (toLin σ)
  let τ₁ : GL (Fin n) R := toLin.symm τ₁'
  let τ₂ : GL (Fin n) R := toLin.symm τ₂'
  have hτ₁ : IsRankOneTransvection τ₁ := (isRankOneTransvection_toLin_symm_iff τ₁').mpr hτ₁'
  have hτ₂ : IsRankOneTransvection τ₂ := (isRankOneTransvection_toLin_symm_iff τ₂').mpr hτ₂'
  have hτ₁_mat : (τ₁ : Matrix (Fin n) (Fin n) R) = 1 + LinearMap.toMatrix' (f₁.smulRight u₁) := by
    rw [coe_toLin_symm, hτ₁'_val, map_add, LinearMap.toMatrix'_one]
  have hτ₂_mat : (τ₂ : Matrix (Fin n) (Fin n) R) = 1 + LinearMap.toMatrix' (f₂.smulRight u₂) := by
    rw [coe_toLin_symm, hτ₂'_val, map_add, LinearMap.toMatrix'_one]
  have hcomm_mat : ⁅⁅σ, τ₁⁆, τ₂⁆ = 1 := by
    simpa [τ₁, τ₂] using map_double_commutator_eq_one toLin.symm hcomm
  exact ⟨τ₁, τ₂, u₁, u₂, f₁, f₂, hu₁, hf₁, hf₁u₁, hτ₁_mat, hu₂, hf₂, hf₂u₂, hτ₂_mat,
    hτ₁.ne_one, hτ₂.ne_one, hτ₁, hτ₂, hcomm_mat⟩

/-- Over any nonzero commutative ring $R$ with identity and any $n \ge 3$, for every invertible
matrix $\sigma \in \mathrm{GL}_n(R)$ there exist nonidentity rank-one transvections
$\tau_1, \tau_2 \in \mathrm{GL}_n(R)$ such that $\big[[\sigma, \tau_1], \tau_2\big] = I_n$. -/
theorem exists_isRankOneTransvection_double_commutator_eq_one
    {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} (hn : 3 ≤ n)
    (σ : GL (Fin n) R) :
    ∃ τ₁ τ₂ : GL (Fin n) R,
      τ₁ ≠ 1 ∧ τ₂ ≠ 1 ∧
        IsRankOneTransvection τ₁ ∧ IsRankOneTransvection τ₂ ∧
        ⁅⁅σ, τ₁⁆, τ₂⁆ = 1 := by
  obtain ⟨τ₁, τ₂, -, -, -, -, -, -, -, -, -, -, -, -, hτ₁_ne, hτ₂_ne, hτ₁, hτ₂, hcomm⟩ :=
    exists_unimodular_isRankOneTransvection_double_commutator_eq_one hn σ
  exact ⟨τ₁, τ₂, hτ₁_ne, hτ₂_ne, hτ₁, hτ₂, hcomm⟩

/-- Over any nonzero commutative ring $R$ with identity and any $n \ge 3$, for every invertible
matrix $\sigma \in \mathrm{GL}_n(R)$ there exist nonidentity rank-one transvections
$\tau_1, \tau_2 \in \mathrm{GL}_n(R)$ whose double commutator $\big[[\sigma, \tau_1], \tau_2\big]$
is unipotent. -/
theorem exists_isRankOneTransvection_isUnipotent_double_commutator
    {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} (hn : 3 ≤ n)
    (σ : GL (Fin n) R) :
    ∃ τ₁ τ₂ : GL (Fin n) R,
      τ₁ ≠ 1 ∧ τ₂ ≠ 1 ∧
        IsRankOneTransvection τ₁ ∧ IsRankOneTransvection τ₂ ∧
        IsUnipotent ⁅⁅σ, τ₁⁆, τ₂⁆ := by
  obtain ⟨τ₁, τ₂, hτ₁_ne, hτ₂_ne, hτ₁, hτ₂, hcomm⟩ :=
    exists_isRankOneTransvection_double_commutator_eq_one hn σ
  exact ⟨τ₁, τ₂, hτ₁_ne, hτ₂_ne, hτ₁, hτ₂, hcomm.symm ▸ isUnipotent_one⟩

end Matrix.GeneralLinearGroup

namespace LinearEquiv

/-- Over any nonzero commutative ring $R$ with identity and any $n \ge 3$, for every $R$-linear
automorphism $\sigma : R^n \simeq_R R^n$ there exist nonidentity transvections
$\tau_1, \tau_2 \in \mathrm{LinearEquiv.transvections}\; R\; (R^n)$ satisfying
$\big[[\sigma, \tau_1], \tau_2\big] = 1$. -/
theorem exists_mem_transvections_double_commutator_eq_one
    {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} (hn : 3 ≤ n)
    (σ : (Fin n → R) ≃ₗ[R] (Fin n → R)) :
    ∃ τ₁ τ₂ : (Fin n → R) ≃ₗ[R] (Fin n → R),
      τ₁ ∈ LinearEquiv.transvections R (Fin n → R) ∧ τ₁ ≠ 1 ∧
        τ₂ ∈ LinearEquiv.transvections R (Fin n → R) ∧ τ₂ ≠ 1 ∧
        ⁅⁅σ, τ₁⁆, τ₂⁆ = 1 := by
  let e := LinearMap.GeneralLinearGroup.generalLinearEquiv R (Fin n → R)
  let i0 : Fin n := ⟨0, by omega⟩
  let j0 : Fin n := ⟨1, by omega⟩
  let k0 : Fin n := ⟨2, by omega⟩
  have hji : j0 ≠ i0 := by simp [i0, j0, Fin.ext_iff]
  have hki : k0 ≠ i0 := by simp [i0, k0, Fin.ext_iff]
  have hjk : j0 ≠ k0 := by simp [j0, k0, Fin.ext_iff]
  obtain ⟨τ₁', τ₂', -, -, hτ₁', hτ₂', hcomm⟩ :=
    LinearMap.GeneralLinearGroup.exists_isRankOneTransvection_double_commutator_eq_one_of_basis
      (Pi.basisFun R (Fin n)) hji hki hjk (e.symm σ)
  obtain ⟨hmem₁, hne₁⟩ :=
    (LinearMap.GeneralLinearGroup.isRankOneTransvection_iff_mem_transvections_and_ne_one τ₁').mp
      hτ₁'
  obtain ⟨hmem₂, hne₂⟩ :=
    (LinearMap.GeneralLinearGroup.isRankOneTransvection_iff_mem_transvections_and_ne_one τ₂').mp
      hτ₂'
  refine ⟨e τ₁', e τ₂', hmem₁, ?_, hmem₂, ?_, ?_⟩
  · exact fun h1 ↦ hne₁ (e.injective (h1.trans (map_one e).symm))
  · exact fun h1 ↦ hne₂ (e.injective (h1.trans (map_one e).symm))
  · simpa [e] using map_double_commutator_eq_one e hcomm

end LinearEquiv

/-! ### Concrete Witnesses Over $\mathbb{Z}/6\mathbb{Z}$ (Ring with Zero Divisors) -/

namespace Matrix.GeneralLinearGroup

open _root_.Matrix.GeneralLinearGroup (toLin)

/-- Explicit witness that $\mathbb{Z}/6\mathbb{Z}$ has nonzero zero divisors $2$ and $3$ satisfying
$2 \cdot 3 = 0$. -/
theorem zmod6_two_mul_three_eq_zero :
    (2 : ZMod 6) ≠ 0 ∧ (3 : ZMod 6) ≠ 0 ∧ (2 * 3 : ZMod 6) = 0 := by
  decide

/-- The rank-one elementary shear $I_3 + 2 E_{0, 1} \in \mathrm{GL}_3(\mathbb{Z}/6\mathbb{Z})$ with
zero-divisor off-diagonal entry $2 \in \mathbb{Z}/6\mathbb{Z}$, sending
$(x_0, x_1, x_2) \mapsto (x_0 + 2 x_1, x_1, x_2)$. -/
def zmod6ZeroDivisorShear : GL (Fin 3) (ZMod 6) :=
  toLin.symm
    (LinearMap.GeneralLinearGroup.transvection
      (f := (2 : ZMod 6) • LinearMap.proj (R := ZMod 6) (1 : Fin 3))
      (v := Pi.single (0 : Fin 3) (1 : ZMod 6))
      (by simp))

/-- Explicit definition of `zmod6ZeroDivisorShear` via `toLin.symm` and
`LinearMap.GeneralLinearGroup.transvection`. -/
theorem zmod6ZeroDivisorShear_def :
    zmod6ZeroDivisorShear =
      toLin.symm
        (LinearMap.GeneralLinearGroup.transvection
          (f := (2 : ZMod 6) • LinearMap.proj (R := ZMod 6) (1 : Fin 3))
          (v := Pi.single (0 : Fin 3) (1 : ZMod 6))
          (by simp)) := by
  rfl

/-- Even though its off-diagonal entry $2 \in \mathbb{Z}/6\mathbb{Z}$ is a zero divisor,
`zmod6ZeroDivisorShear` satisfies `IsRankOneTransvection`. -/
theorem isRankOneTransvection_zmod6ZeroDivisorShear :
    IsRankOneTransvection zmod6ZeroDivisorShear := by
  rw [zmod6ZeroDivisorShear_def]
  refine isRankOneTransvection_toLin_symm_transvection (by simp) ?_
  refine LinearMap.smulRight_fin_single_one_ne_zero (fun h0 ↦ ?_) 0
  have h1 := DFunLike.congr_fun h0 (Pi.single (1 : Fin 3) (1 : ZMod 6))
  simp only [LinearMap.smul_apply, LinearMap.proj_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
    LinearMap.zero_apply] at h1
  exact zmod6_two_mul_three_eq_zero.1 h1

/-- The $3$-cycle permutation matrix in $\mathrm{GL}_3(\mathbb{Z}/6\mathbb{Z})$ cycling standard
basis vectors $e_0 \mapsto e_1 \mapsto e_2 \mapsto e_0$. -/
def zmod6Fin3Cycle : GL (Fin 3) (ZMod 6) where
  val := Matrix.of fun i j : Fin 3 ↦ if i = j + 1 then 1 else 0
  inv := Matrix.of fun i j : Fin 3 ↦ if j = i + 1 then 1 else 0
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide

/-- Explicit unit structure definition of `zmod6Fin3Cycle`. -/
theorem zmod6Fin3Cycle_def :
    (zmod6Fin3Cycle : Matrix (Fin 3) (Fin 3) (ZMod 6)) =
      Matrix.of fun i j : Fin 3 ↦ if i = j + 1 then 1 else 0 := by
  rfl

theorem zmod6Fin3Cycle_apply (i j : Fin 3) :
    (zmod6Fin3Cycle : Matrix (Fin 3) (Fin 3) (ZMod 6)) i j = if i = j + 1 then 1 else 0 := by
  rfl

/-- The $3$-cycle matrix `zmod6Fin3Cycle` in $\mathrm{GL}_3(\mathbb{Z}/6\mathbb{Z})$ is distinct
from the identity matrix. -/
theorem zmod6Fin3Cycle_ne_one : zmod6Fin3Cycle ≠ 1 := by
  intro h1
  have h00 : (zmod6Fin3Cycle : Matrix (Fin 3) (Fin 3) (ZMod 6)) 0 0 =
      (1 : Matrix (Fin 3) (Fin 3) (ZMod 6)) 0 0 := by
    rw [h1, Units.val_one]
  revert h00
  decide

/-- The $3$-cycle matrix `zmod6Fin3Cycle` in $\mathrm{GL}_3(\mathbb{Z}/6\mathbb{Z})$ is not
unipotent: modulo $2$, $(P - I_3)$ cycles the three nonzero vectors $(1, 1, 0) \mapsto (1, 0, 1)
\mapsto (0, 1, 1) \mapsto (1, 1, 0)$ of period $3$ and never vanishes on $e_0$. -/
theorem not_isUnipotent_zmod6Fin3Cycle : ¬ IsUnipotent zmod6Fin3Cycle := by
  rw [isUnipotent_def]
  rintro ⟨k, hk⟩
  let φ : ZMod 6 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)
  let B : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
    φ.mapMatrix ((zmod6Fin3Cycle : Matrix (Fin 3) (Fin 3) (ZMod 6)) - 1)
  have hk1 : (((zmod6Fin3Cycle : Matrix (Fin 3) (Fin 3) (ZMod 6)) - 1) ^ (k + 1)) = 0 := by
    rw [pow_succ, hk, zero_mul]
  have hBk : B ^ (k + 1) = 0 := by
    dsimp only [B]
    rw [← map_pow, hk1, map_zero]
  let cyc : Fin 3 → Fin 3 → ZMod 2
    | 0 => ![1, 1, 0]
    | 1 => ![1, 0, 1]
    | 2 => ![0, 1, 1]
  have hB_step : ∀ r : Fin 3, B *ᵥ cyc r = cyc (r + 1) := by
    intro r
    ext i
    fin_cases r <;> fin_cases i <;> decide
  have hB_pow : ∀ m : ℕ, ∃ r : Fin 3,
      (B ^ (m + 1)) *ᵥ Pi.single (0 : Fin 3) (1 : ZMod 2) = cyc r := by
    intro m
    induction m with
    | zero =>
      refine ⟨0, ?_⟩
      ext i
      fin_cases i <;> decide
    | succ m ih =>
      obtain ⟨r, hr⟩ := ih
      refine ⟨r + 1, ?_⟩
      rw [pow_succ' B (m + 1), ← Matrix.mulVec_mulVec, hr, hB_step]
  obtain ⟨r, hr⟩ := hB_pow k
  rw [hBk, Matrix.zero_mulVec] at hr
  have hne : cyc r ≠ 0 := by
    fin_cases r <;> decide
  exact hne hr.symm

/-- Direct instantiation of the main theorem on the non-identity, non-unipotent $3$-cycle
`zmod6Fin3Cycle` over $\mathbb{Z}/6\mathbb{Z}$, exhibiting nonidentity rank-one transvections
$\tau_1, \tau_2 \in \mathrm{GL}_3(\mathbb{Z}/6\mathbb{Z})$ with
$\big[[\mathrm{zmod6Fin3Cycle}, \tau_1], \tau_2\big] = I_3$. -/
theorem exists_double_commutator_eq_one_zmod6Fin3Cycle :
    zmod6Fin3Cycle ≠ 1 ∧ ¬ IsUnipotent zmod6Fin3Cycle ∧
      ∃ τ₁ τ₂ : GL (Fin 3) (ZMod 6),
        τ₁ ≠ 1 ∧ τ₂ ≠ 1 ∧
          IsRankOneTransvection τ₁ ∧ IsRankOneTransvection τ₂ ∧
          ⁅⁅zmod6Fin3Cycle, τ₁⁆, τ₂⁆ = 1 := by
  have : Fact (1 < 6) := ⟨by decide⟩
  exact ⟨zmod6Fin3Cycle_ne_one, not_isUnipotent_zmod6Fin3Cycle,
    exists_isRankOneTransvection_double_commutator_eq_one (by decide) zmod6Fin3Cycle⟩

end Matrix.GeneralLinearGroup

end Papers.arxiv_2609_17006
