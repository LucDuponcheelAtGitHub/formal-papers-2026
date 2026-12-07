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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Complex.Basic
public import PaperLib.Algebra.Lie.BlockAlgebra
public import Papers.arxiv_2610_12481.Defs

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Block Lie Algebras $\mathcal{B}(q)$, Center, Standard Endomorphisms, and Proposition 6

This module formalizes Subsection 1.2 of `arXiv:2610.12481v2` (`QdBq.tex:154-205`):

1. **The Block Lie algebra $\mathcal{B}_R(q)$ (`BlockLie R q`)**:
   Recalled from `PaperLib.Algebra.Lie.BlockAlgebra` (`LieAlgebra.Block R q`) over any
   commutative ring `R` and parameter `q : R` with standard $\mathbb{Z}^2$-graded basis
   $\{L_{m,i} \mid (m, i) \in \mathbb{Z}^2\}$ (`basisL R q m i`) and Lie bracket
   $$[L_{m,i}, L_{n,j}] = \big(n(i+q) - m(j+q)\big) L_{m+n, i+j},$$
   together with coordinate/basis API (`coord`, `mkLinear`, `mkBilin`, `ext_basisL`,
   `ext_basisL₂`), non-abelianness, and the involution Lie isomorphism
   $\mathcal{B}(q) \cong \mathcal{B}(-q)$ (`blockNegLieEquiv`, sending $L_{m,i} \mapsto L_{-m,-i}$).
2. **Center $\mathrm{Ann}(\mathcal{B}(q))$, derived subalgebra, and
   $\mathrm{Ann}^{Q}(\mathcal{B}(q))$**:
   Characterization of `LieAlgebra.center ℂ (BlockLie ℂ q)` ($\langle L_{0,-q} \rangle$ for
   $q \in \mathbb{Z}$ and $\bot$ for $q \notin \mathbb{Z}$), derived-subalgebra membership for all
   basis elements $L_{m,i}$ with $(m, i + 2q) \neq (0, 0)$ (`exists_lie_eq_basisL_of_ne`), and the
   arbitrary-coefficient representation $\sum_{d,k} \sigma_{d,k} g_{d,k}$ of
   `annQSubmodule ℂ (BlockLie ℂ q)` when $q \in \mathbb{Z}$ (`annQFromCoeff`,
   `mem_annQ_blockLie_iff_exists_coeff`) and vanishing when $q \notin \mathbb{Z}$
   (`annQ_blockLie_eq_bot_of_not_int`).
3. **Standard maps $D_1, \dots, D_5$, $g_{d,k}$, $p_k, p'_k, h_{d,k}, h'_{d,k}$ and Proposition 6**:
   Proofs that $p_k$ and $h_{d,k}$ are quasi-derivations of $\mathcal{B}(q)$ with related maps
   $p'_k$ and $h'_{d,k}$, together with $p_1 = D_1 + q\,\mathrm{id}$, $p_{1-q} = D_4$,
   $h_{1,0} = D_2$, $h_{1,-q} = D_3$, $h_{1,k} = \frac{1}{k+q}\mathrm{ad}_{L_{0,k}}$ ($k \neq -q$),
   $\mathrm{ad}_{L_{0,-q}} = 0$, $D_2 \in \mathrm{Inn}(\mathcal{B}(q))$ ($q \neq 0$), and
   $D_5 \in \mathfrak{Der}_{\delta}(\mathcal{B}(q))$ for all $\delta \in \mathbb{C}$
   ($q \in \mathbb{Z}$).

## Main declarations

* `Papers.arxiv_2610_12481.BlockLie`, `Papers.arxiv_2610_12481.basisL`,
  `Papers.arxiv_2610_12481.coord`, `Papers.arxiv_2610_12481.mkLinear`,
  `Papers.arxiv_2610_12481.mkBilin`, `Papers.arxiv_2610_12481.lie_basisL`
* `Papers.arxiv_2610_12481.blockNegLieEquiv`,
  `Papers.arxiv_2610_12481.center_blockLie_eq_span_of_int`,
  `Papers.arxiv_2610_12481.center_blockLie_eq_bot_of_not_int`,
  `Papers.arxiv_2610_12481.annQ_blockLie_eq_bot_of_not_int`,
  `Papers.arxiv_2610_12481.annQFromCoeff`,
  `Papers.arxiv_2610_12481.mem_annQ_blockLie_iff_exists_coeff`
* `Papers.arxiv_2610_12481.mapD1`, `Papers.arxiv_2610_12481.mapD2`,
  `Papers.arxiv_2610_12481.mapD3`, `Papers.arxiv_2610_12481.mapD4`,
  `Papers.arxiv_2610_12481.mapD5`, `Papers.arxiv_2610_12481.mapG`,
  `Papers.arxiv_2610_12481.mapP`, `Papers.arxiv_2610_12481.mapPPrime`,
  `Papers.arxiv_2610_12481.mapH`, `Papers.arxiv_2610_12481.mapHPrime`
* `Papers.arxiv_2610_12481.isQuasiDerivationWith_mapP`,
  `Papers.arxiv_2610_12481.isQuasiDerivationWith_mapH`,
  `Papers.arxiv_2610_12481.isQuasiDerivation_mapP`,
  `Papers.arxiv_2610_12481.isQuasiDerivation_mapH`

## Source correspondence

* `QdBq.tex` (`arXiv:2610.12481v2`):
  - Block Lie algebra, Equation (2), & isomorphism $\mathcal{B}(q) \cong \mathcal{B}(-q)$
    (`QdBq.tex:155-160`): `BlockLie`, `basisL`, `lie_basisL`, `blockNegLieEquiv`.
  - Proposition 5 (`QdBq.tex:161-187`, center, $\mathrm{Ann}^Q$, maps $D_1$--$D_5$, $g_{d,k}$, and
    particular identities): `center_blockLie_eq_span_of_int`,
    `center_blockLie_eq_bot_of_not_int`, `annQ_blockLie_eq_bot_of_not_int`,
    `mem_annQ_blockLie_iff_exists_coeff`, `ad_basisL_zero_neg_eq_zero`,
    `mapD2_mem_inn_of_ne_zero`, `isDeltaDerivation_mapD5`.
  - Proposition 6 (`QdBq.tex:189-205`): `isQuasiDerivationWith_mapP`,
    `isQuasiDerivationWith_mapH`, `isQuasiDerivation_mapP`, `isQuasiDerivation_mapH`,
    `mapP_one_eq`, `mapP_one_sub_eq_mapD4`, `mapH_one_zero_eq_mapD2`, `mapH_one_neg_eq_mapD3`,
    `mapH_one_eq_inv_smul_ad`.
-/

public section

namespace Papers.arxiv_2610_12481

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Carrier, basis, and Lie algebra structure of $\mathcal{B}_R(q)$ -/

section Carrier

/-- The Block Lie algebra $\mathcal{B}_R(q)$ over a commutative ring `R` at parameter `q : R`,
recalled from `LieAlgebra.Block R q`. -/
abbrev BlockLie (R : Type*) [CommRing R] (q : R) : Type _ :=
  LieAlgebra.Block R q

/-- Underlying finitely supported coordinate function `(m, i) ↦ toFinsupp (m, i)`. -/
abbrev BlockLie.toFinsupp {R : Type*} [CommRing R] {q : R} (x : BlockLie R q) :
    (ℤ × ℤ) →₀ R :=
  LieAlgebra.Block.toFinsupp x

/-- Extensionality on `BlockLie R q` via underlying finitely supported coordinate functions. -/
theorem BlockLie.ext {R : Type*} [CommRing R] {q : R} {x y : BlockLie R q}
    (h : x.toFinsupp = y.toFinsupp) : x = y :=
  LieAlgebra.Block.ext h

variable {R : Type*} [CommRing R] {q : R}

theorem toFinsupp_zero : (0 : BlockLie R q).toFinsupp = 0 :=
  LieAlgebra.Block.toFinsupp_zero
theorem toFinsupp_add (x y : BlockLie R q) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp :=
  LieAlgebra.Block.toFinsupp_add x y
theorem toFinsupp_neg (x : BlockLie R q) : (-x).toFinsupp = -x.toFinsupp :=
  LieAlgebra.Block.toFinsupp_neg x
theorem toFinsupp_sub (x y : BlockLie R q) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp :=
  LieAlgebra.Block.toFinsupp_sub x y
theorem toFinsupp_nsmul (n : ℕ) (x : BlockLie R q) :
    (n • x).toFinsupp = n • x.toFinsupp :=
  LieAlgebra.Block.toFinsupp_nsmul n x
theorem toFinsupp_zsmul (n : ℤ) (x : BlockLie R q) :
    (n • x).toFinsupp = n • x.toFinsupp :=
  LieAlgebra.Block.toFinsupp_zsmul n x
theorem toFinsupp_smul (r : R) (x : BlockLie R q) :
    (r • x).toFinsupp = r • x.toFinsupp :=
  LieAlgebra.Block.toFinsupp_smul r x

variable (R q) in
/-- Linear equivalence between `BlockLie R q` and `(ℤ × ℤ) →₀ R`. -/
noncomputable abbrev toFinsuppLinearEquiv : BlockLie R q ≃ₗ[R] ((ℤ × ℤ) →₀ R) :=
  LieAlgebra.Block.toFinsuppLinearEquiv R q

theorem toFinsuppLinearEquiv_apply (x : BlockLie R q) :
    toFinsuppLinearEquiv R q x = x.toFinsupp :=
  LieAlgebra.Block.toFinsuppLinearEquiv_apply x

theorem toFinsuppLinearEquiv_symm_apply (f : (ℤ × ℤ) →₀ R) :
    (toFinsuppLinearEquiv R q).symm f = ⟨f⟩ :=
  LieAlgebra.Block.toFinsuppLinearEquiv_symm_apply f

variable (R q) in
/-- Standard basis element $L_{m,i} \in \mathcal{B}_R(q)$ for `m, i : ℤ`. -/
noncomputable abbrev basisL (m i : ℤ) : BlockLie R q :=
  LieAlgebra.Block.basisL R q m i

variable (R q) in
/-- Standard `ℤ × ℤ`-indexed `R`-module basis of `BlockLie R q`. -/
noncomputable abbrev basis : Module.Basis (ℤ × ℤ) R (BlockLie R q) :=
  LieAlgebra.Block.basis R q

/-- Coordinate of `x : BlockLie R q` at the basis element $L_{m,i}$. -/
abbrev coord (x : BlockLie R q) (m i : ℤ) : R :=
  LieAlgebra.Block.coord x m i

/-- Definitional unfolding of `coord`. -/
theorem coord_def (x : BlockLie R q) (m i : ℤ) :
    coord x m i = x.toFinsupp (m, i) :=
  LieAlgebra.Block.coord_def x m i

theorem coord_zero (m i : ℤ) : coord (0 : BlockLie R q) m i = 0 :=
  LieAlgebra.Block.coord_zero m i

theorem coord_add (x y : BlockLie R q) (m i : ℤ) :
    coord (x + y) m i = coord x m i + coord y m i :=
  LieAlgebra.Block.coord_add x y m i

theorem coord_sub (x y : BlockLie R q) (m i : ℤ) :
    coord (x - y) m i = coord x m i - coord y m i :=
  LieAlgebra.Block.coord_sub x y m i

theorem coord_neg (x : BlockLie R q) (m i : ℤ) :
    coord (-x) m i = -coord x m i :=
  LieAlgebra.Block.coord_neg x m i

theorem coord_smul (r : R) (x : BlockLie R q) (m i : ℤ) :
    coord (r • x) m i = r * coord x m i :=
  LieAlgebra.Block.coord_smul r x m i

/-- Coordinate of `basisL R q m i` at `(d, k)`. -/
theorem coord_basisL (m i d k : ℤ) :
    coord (basisL R q m i) d k = if m = d ∧ i = k then 1 else 0 :=
  LieAlgebra.Block.coord_basisL m i d k

theorem basisL_ne_zero [Nontrivial R] (m i : ℤ) : basisL R q m i ≠ 0 :=
  LieAlgebra.Block.basisL_ne_zero m i

/-- Coordinate-level extensionality on `BlockLie R q`. -/
theorem ext_coord {x y : BlockLie R q} (h : ∀ m i : ℤ, coord x m i = coord y m i) : x = y :=
  LieAlgebra.Block.ext_coord h

variable (R q) in
/-- Coordinate extraction `(m, i)` bundled as an `R`-linear form on `BlockLie R q`. -/
noncomputable abbrev coordLinearMap (m i : ℤ) : BlockLie R q →ₗ[R] R :=
  LieAlgebra.Block.coordLinearMap R q m i

theorem coordLinearMap_apply (m i : ℤ) (x : BlockLie R q) :
    coordLinearMap R q m i x = coord x m i :=
  LieAlgebra.Block.coordLinearMap_apply m i x

variable (R q) in
/-- Construct an `R`-linear map out of `BlockLie R q` from its values on `basisL R q m i`. -/
noncomputable abbrev mkLinear {M : Type*} [AddCommGroup M] [Module R M] (F : ℤ → ℤ → M) :
    BlockLie R q →ₗ[R] M :=
  LieAlgebra.Block.mkLinear R q F

theorem mkLinear_basisL {M : Type*} [AddCommGroup M] [Module R M] (F : ℤ → ℤ → M) (m i : ℤ) :
    mkLinear R q F (basisL R q m i) = F m i :=
  LieAlgebra.Block.mkLinear_basisL F m i

/-- Any element `x : BlockLie R q` decomposes as a finite sum over `x.toFinsupp.support`. -/
theorem eq_sum_support_coord (x : BlockLie R q) :
    x = ∑ p ∈ x.toFinsupp.support, coord x p.1 p.2 • basisL R q p.1 p.2 :=
  LieAlgebra.Block.eq_sum_support_coord x

/-- Any `R`-linear expression vanishing on all `basisL R q m i` vanishes on all of `BlockLie R q`.
-/
theorem eq_zero_of_linear_on_basisL {M : Type*} [AddCommGroup M] [Module R M]
    (f : BlockLie R q → M) (h0 : f 0 = 0)
    (hadd : ∀ x y : BlockLie R q, f (x + y) = f x + f y)
    (hsmul : ∀ (r : R) (x : BlockLie R q), f (r • x) = r • f x)
    (hb : ∀ m i : ℤ, f (basisL R q m i) = 0) (x : BlockLie R q) :
    f x = 0 :=
  LieAlgebra.Block.eq_zero_of_linear_on_basisL f h0 hadd hsmul hb x

/-- Two `R`-linear maps out of `BlockLie R q` agree if they agree on every `basisL R q m i`. -/
theorem ext_basisL {M : Type*} [AddCommGroup M] [Module R M]
    {f g : BlockLie R q →ₗ[R] M}
    (h : ∀ m i : ℤ, f (basisL R q m i) = g (basisL R q m i)) :
    f = g :=
  LieAlgebra.Block.ext_basisL h

/-- Two `R`-bilinear maps on `BlockLie R q` agree if they agree on all basis pairs. -/
theorem ext_basisL₂ {M : Type*} [AddCommGroup M] [Module R M]
    {B₁ B₂ : BlockLie R q →ₗ[R] BlockLie R q →ₗ[R] M}
    (h : ∀ m i n j : ℤ, B₁ (basisL R q m i) (basisL R q n j) =
      B₂ (basisL R q m i) (basisL R q n j)) :
    B₁ = B₂ :=
  LieAlgebra.Block.ext_basisL₂ h

variable (R q) in
/-- Construct an `R`-bilinear map on `BlockLie R q` from its values on `(basisL m i, basisL n j)`.
-/
noncomputable abbrev mkBilin {M : Type*} [AddCommGroup M] [Module R M]
    (G : ℤ → ℤ → ℤ → ℤ → M) :
    BlockLie R q →ₗ[R] BlockLie R q →ₗ[R] M :=
  LieAlgebra.Block.mkBilin R q G

theorem mkBilin_basisL {M : Type*} [AddCommGroup M] [Module R M]
    (G : ℤ → ℤ → ℤ → ℤ → M) (m i n j : ℤ) :
    mkBilin R q G (basisL R q m i) (basisL R q n j) = G m i n j :=
  LieAlgebra.Block.mkBilin_basisL G m i n j

variable (R q) in
/-- Structure constant $n(i+q) - m(j+q)$ of the Block Lie algebra $\mathcal{B}_R(q)$. -/
abbrev blockStructConst (m i n j : ℤ) : R :=
  LieAlgebra.Block.blockStructConst R q m i n j

theorem blockStructConst_def (m i n j : ℤ) :
    blockStructConst R q m i n j = (n : R) * ((i : R) + q) - (m : R) * ((j : R) + q) :=
  LieAlgebra.Block.blockStructConst_def m i n j

theorem blockStructConst_self (m i : ℤ) : blockStructConst R q m i m i = 0 :=
  LieAlgebra.Block.blockStructConst_self m i

theorem blockStructConst_swap (m i n j : ℤ) :
    blockStructConst R q n j m i = -blockStructConst R q m i n j :=
  LieAlgebra.Block.blockStructConst_swap m i n j

variable (R q) in
/-- Bilinear Lie bracket map on `BlockLie R q`. -/
noncomputable abbrev blockBracket : BlockLie R q →ₗ[R] BlockLie R q →ₗ[R] BlockLie R q :=
  LieAlgebra.Block.blockBracket R q

/-- Defining Lie bracket formula on the standard basis of the Block Lie algebra $\mathcal{B}_R(q)$:
`⁅L_{m,i}, L_{n,j}⁆ = (n(i+q) - m(j+q)) • L_{m+n, i+j}`. -/
theorem lie_basisL (m i n j : ℤ) :
    ⁅basisL R q m i, basisL R q n j⁆ =
      ((n : R) * ((i : R) + q) - (m : R) * ((j : R) + q)) • basisL R q (m + n) (i + j) :=
  LieAlgebra.Block.lie_basisL m i n j

/-- Two bilinear expressions in `BlockLie R q` agree if they agree on all basis pairs. -/
theorem eq_of_bilinear_on_basisL {M : Type*} [AddCommGroup M] [Module R M]
    (B : BlockLie R q → BlockLie R q → M)
    (h0L : ∀ y, B 0 y = 0) (h0R : ∀ x, B x 0 = 0)
    (haddL : ∀ x₁ x₂ y, B (x₁ + x₂) y = B x₁ y + B x₂ y)
    (haddR : ∀ x y₁ y₂, B x (y₁ + y₂) = B x y₁ + B x y₂)
    (hsmulL : ∀ (r : R) x y, B (r • x) y = r • B x y)
    (hsmulR : ∀ (r : R) x y, B x (r • y) = r • B x y)
    (hb : ∀ m i n j : ℤ, B (basisL R q m i) (basisL R q n j) = 0)
    (x y : BlockLie R q) :
    B x y = 0 :=
  LieAlgebra.Block.eq_of_bilinear_on_basisL B h0L h0R haddL haddR hsmulL hsmulR hb x y

/-- Coordinate of a bracket `⁅x, L_{n,j}⁆` at `(d, k)`. -/
theorem coord_lie_basisL_right (x : BlockLie R q) (n j d k : ℤ) :
    coord ⁅x, basisL R q n j⁆ d k =
      ((n : R) * (((k - j : ℤ) : R) + q) - ((d - n : ℤ) : R) * ((j : R) + q)) *
        coord x (d - n) (k - j) :=
  LieAlgebra.Block.coord_lie_basisL_right x n j d k

/-- Coordinate of a bracket `⁅L_{m,i}, y⁆` at `(d, k)`. -/
theorem coord_lie_basisL_left (m i : ℤ) (y : BlockLie R q) (d k : ℤ) :
    coord ⁅basisL R q m i, y⁆ d k =
      (((d - m : ℤ) : R) * ((i : R) + q) - (m : R) * (((k - i : ℤ) : R) + q)) *
        coord y (d - m) (k - i) :=
  LieAlgebra.Block.coord_lie_basisL_left m i y d k

variable (R q) in
/-- Involution Lie algebra isomorphism $\mathcal{B}_R(q) \simeq_{\mathrm{Lie}} \mathcal{B}_R(-q)$
given on the basis by $L_{m,i} \mapsto L_{-m,-i}$. -/
noncomputable abbrev blockNegLieEquiv : BlockLie R q ≃ₗ⁅R⁆ BlockLie R (-q) :=
  LieAlgebra.Block.blockNegLieEquiv R q

theorem blockNegLieEquiv_basisL (m i : ℤ) :
    blockNegLieEquiv R q (basisL R q m i) = basisL R (-q) (-m) (-i) :=
  LieAlgebra.Block.blockNegLieEquiv_basisL m i

end Carrier

/-! ### 2. Complex Block Lie algebra $\mathcal{B}(q)$: non-abelianness, center, derived subalgebra,
and standard endomorphisms -/

section ComplexBlock

/-- For every `q : ℂ`, `BlockLie ℂ q` has a nonzero Lie bracket (`⁅L_{1,0}, L_{1,1}⁆ = -L_{2,1}`).
-/
theorem exists_lie_ne_zero_blockLie (q : ℂ) :
    ∃ x y : BlockLie ℂ q, ⁅x, y⁆ ≠ 0 :=
  LieAlgebra.Block.exists_lie_ne_zero q

/-- For `q₀ : ℤ`, `L_{0, -q₀}` is central in `BlockLie ℂ (q₀ : ℂ)` (`ad_{L_{0,-q}} = 0`). -/
theorem ad_basisL_zero_neg_eq_zero (q₀ : ℤ) :
    LieAlgebra.ad ℂ (BlockLie ℂ (q₀ : ℂ)) (basisL ℂ (q₀ : ℂ) 0 (-q₀)) = 0 :=
  LieAlgebra.Block.ad_basisL_zero_neg_eq_zero q₀

/-- Every element `x ∈ LieAlgebra.center ℂ (BlockLie ℂ q)` has `coord x m i = 0` whenever
`m ≠ 0` or `(i : ℂ) + q ≠ 0`. -/
theorem coord_eq_zero_of_mem_center {q : ℂ} {x : BlockLie ℂ q}
    (hx : x ∈ LieAlgebra.center ℂ (BlockLie ℂ q)) {m i : ℤ}
    (hmi : m ≠ 0 ∨ (i : ℂ) + q ≠ 0) :
    coord x m i = 0 :=
  LieAlgebra.Block.coord_eq_zero_of_mem_center hx hmi

/-- For `q₀ : ℤ`, the center $\mathrm{Ann}(\mathcal{B}(q_0))$ as a `ℂ`-submodule equals
$\langle L_{0, -q_0} \rangle$. -/
theorem center_blockLie_eq_span_of_int (q₀ : ℤ) :
    (LieAlgebra.center ℂ (BlockLie ℂ (q₀ : ℂ))).toSubmodule =
      Submodule.span ℂ {basisL ℂ (q₀ : ℂ) 0 (-q₀)} :=
  LieAlgebra.Block.center_eq_span_of_int q₀

/-- When `q ∉ Set.range Int.cast`, the center $\mathrm{Ann}(\mathcal{B}(q))$ is `⊥`. -/
theorem center_blockLie_eq_bot_of_not_int {q : ℂ} (hq : ∀ n : ℤ, q ≠ (n : ℂ)) :
    LieAlgebra.center ℂ (BlockLie ℂ q) = ⊥ :=
  LieAlgebra.Block.center_eq_bot_of_not_int hq

/-- When `q ∉ Set.range Int.cast`, $\mathrm{Ann}^{Q}(\mathcal{B}(q)) = \bot$. -/
theorem annQ_blockLie_eq_bot_of_not_int {q : ℂ} (hq : ∀ n : ℤ, q ≠ (n : ℂ)) :
    annQSubmodule ℂ (BlockLie ℂ q) = ⊥ :=
  LieAlgebra.Block.annQ_eq_bot_of_not_int hq

/-- Every basis vector `L_{m, i}` with `m ≠ 0` or `(i : ℂ) + 2 * q ≠ 0` equals a single bracket in
`BlockLie ℂ q`, hence lies in the derived subalgebra `[B(q), B(q)]`. -/
theorem exists_lie_eq_basisL_of_ne {q : ℂ} {m i : ℤ}
    (h : m ≠ 0 ∨ (i : ℂ) + 2 * q ≠ 0) :
    ∃ x y : BlockLie ℂ q, ⁅x, y⁆ = basisL ℂ q m i :=
  LieAlgebra.Block.exists_lie_eq_basisL_of_ne h

/-- Conversely, for `n₀ : ℤ` and `2 * q = n₀`, the coordinate at `(0, -n₀)` vanishes on every Lie
bracket `⁅x, y⁆` in `BlockLie ℂ q` (`L_{0, -2q} ∉ [B(q), B(q)]`). -/
theorem coord_lie_zero_neg_two_eq_zero {q : ℂ} {n₀ : ℤ} (hn₀ : 2 * q = (n₀ : ℂ))
    (x y : BlockLie ℂ q) :
    coord ⁅x, y⁆ 0 (-n₀) = 0 :=
  LieAlgebra.Block.coord_lie_zero_neg_two_eq_zero hn₀ x y

/-! ### 3. Standard endomorphisms $D_1, \dots, D_5$, $g_{d,k}$, $p_k, p'_k, h_{d,k}, h'_{d,k}$ -/

/-- Standard derivation $D_1(L_{m,i}) = i L_{m,i}$. -/
noncomputable def mapD1 (R : Type*) [CommRing R] (q : R) : Module.End R (BlockLie R q) :=
  mkLinear R q fun m i ↦ (i : R) • basisL R q m i

@[simp]
theorem mapD1_basisL {R : Type*} [CommRing R] (q : R) (m i : ℤ) :
    mapD1 R q (basisL R q m i) = (i : R) • basisL R q m i := by
  unfold mapD1
  simp

/-- Standard derivation $D_2(L_{m,i}) = m L_{m,i}$. -/
noncomputable def mapD2 (R : Type*) [CommRing R] (q : R) : Module.End R (BlockLie R q) :=
  mkLinear R q fun m i ↦ (m : R) • basisL R q m i

@[simp]
theorem mapD2_basisL {R : Type*} [CommRing R] (q : R) (m i : ℤ) :
    mapD2 R q (basisL R q m i) = (m : R) • basisL R q m i := by
  unfold mapD2
  simp

/-- Standard derivation $D_3(L_{m,i}) = m L_{m, i - q_0}$ for integer parameter `q₀ : ℤ`. -/
noncomputable def mapD3 (R : Type*) [CommRing R] (q₀ : ℤ) :
    Module.End R (BlockLie R (q₀ : R)) :=
  mkLinear R (q₀ : R) fun m i ↦ (m : R) • basisL R (q₀ : R) m (i - q₀)

@[simp]
theorem mapD3_basisL {R : Type*} [CommRing R] (q₀ : ℤ) (m i : ℤ) :
    mapD3 R q₀ (basisL R (q₀ : R) m i) = (m : R) • basisL R (q₀ : R) m (i - q₀) := by
  unfold mapD3
  simp

/-- Standard derivation $D_4(L_{m,i}) = (q_0 + i) L_{m, i - q_0}$ for integer parameter `q₀ : ℤ`.
-/
noncomputable def mapD4 (R : Type*) [CommRing R] (q₀ : ℤ) :
    Module.End R (BlockLie R (q₀ : R)) :=
  mkLinear R (q₀ : R) fun m i ↦ (((q₀ + i : ℤ) : R)) • basisL R (q₀ : R) m (i - q₀)

@[simp]
theorem mapD4_basisL {R : Type*} [CommRing R] (q₀ : ℤ) (m i : ℤ) :
    mapD4 R q₀ (basisL R (q₀ : R) m i) =
      (((q₀ + i : ℤ) : R)) • basisL R (q₀ : R) m (i - q₀) := by
  unfold mapD4
  simp

/-- Center-valued map $g_{d,k}(L_{m,i}) = \delta_{d,m}\delta_{k,i} L_{0, -q_0}$ for `q₀ : ℤ`. -/
noncomputable def mapG (R : Type*) [CommRing R] (q₀ d k : ℤ) :
    Module.End R (BlockLie R (q₀ : R)) :=
  mkLinear R (q₀ : R) fun m i ↦
    if d = m ∧ k = i then basisL R (q₀ : R) 0 (-q₀) else 0

@[simp]
theorem mapG_basisL {R : Type*} [CommRing R] (q₀ d k m i : ℤ) :
    mapG R q₀ d k (basisL R (q₀ : R) m i) =
      if d = m ∧ k = i then basisL R (q₀ : R) 0 (-q₀) else 0 := by
  unfold mapG
  simp

/-- Standard map $D_5 = g_{0, -2q_0}$ sending $L_{0, -2q_0} \mapsto L_{0, -q_0}$ and vanishing on
all other basis elements. -/
noncomputable def mapD5 (R : Type*) [CommRing R] (q₀ : ℤ) :
    Module.End R (BlockLie R (q₀ : R)) :=
  mapG R q₀ 0 (-(2 * q₀))

@[simp]
theorem mapD5_basisL {R : Type*} [CommRing R] (q₀ m i : ℤ) :
    mapD5 R q₀ (basisL R (q₀ : R) m i) =
      if m = 0 ∧ i = -(2 * q₀) then basisL R (q₀ : R) 0 (-q₀) else 0 := by
  unfold mapD5
  rw [mapG_basisL]
  by_cases h : m = 0 ∧ i = -(2 * q₀)
  · rcases h with ⟨rfl, rfl⟩
    simp
  · have h' : ¬(0 = m ∧ -(2 * q₀) = i) := fun ⟨h1, h2⟩ ↦ h ⟨h1.symm, h2.symm⟩
    simp only [h, h', ↓reduceIte]

/-- Arbitrary formal sum $\sum_{d,k \in \mathbb{Z}} \sigma_{d,k} g_{d,k}$ in
$\mathrm{Ann}^{Q}(\mathcal{B}(q_0))$ sending $L_{m,i} \mapsto \sigma(m, i) L_{0, -q_0}$. -/
noncomputable def annQFromCoeff (q₀ : ℤ) (σ : ℤ × ℤ → ℂ) :
    Module.End ℂ (BlockLie ℂ (q₀ : ℂ)) :=
  mkLinear ℂ (q₀ : ℂ) fun m i ↦ σ (m, i) • basisL ℂ (q₀ : ℂ) 0 (-q₀)

@[simp]
theorem annQFromCoeff_basisL (q₀ : ℤ) (σ : ℤ × ℤ → ℂ) (m i : ℤ) :
    annQFromCoeff q₀ σ (basisL ℂ (q₀ : ℂ) m i) = σ (m, i) • basisL ℂ (q₀ : ℂ) 0 (-q₀) := by
  unfold annQFromCoeff
  simp

/-- Explicit characterization of $\mathrm{Ann}^{Q}(\mathcal{B}(q_0))$ as arbitrary formal sums
$\sum_{d,k} \sigma_{d,k} g_{d,k}$. -/
theorem mem_annQ_blockLie_iff_exists_coeff (q₀ : ℤ) (g : Module.End ℂ (BlockLie ℂ (q₀ : ℂ))) :
    g ∈ annQSubmodule ℂ (BlockLie ℂ (q₀ : ℂ)) ↔
      ∃ σ : ℤ × ℤ → ℂ, g = annQFromCoeff q₀ σ := by
  rw [mem_annQSubmodule_iff]
  constructor
  · intro hg
    refine ⟨fun p ↦ coord (g (basisL ℂ (q₀ : ℂ) p.1 p.2)) 0 (-q₀), ?_⟩
    refine ext_basisL fun m i ↦ ?_
    have hmem : g (basisL ℂ (q₀ : ℂ) m i) ∈
        (LieAlgebra.center ℂ (BlockLie ℂ (q₀ : ℂ))).toSubmodule := hg _
    rw [center_blockLie_eq_span_of_int q₀, Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    have hc_val : coord (g (basisL ℂ (q₀ : ℂ) m i)) 0 (-q₀) = c := by
      rw [← hc]
      simp
    rw [annQFromCoeff_basisL, hc_val, hc]
  · rintro ⟨σ, rfl⟩ x
    change annQFromCoeff q₀ σ x ∈ (LieAlgebra.center ℂ (BlockLie ℂ (q₀ : ℂ))).toSubmodule
    rw [center_blockLie_eq_span_of_int q₀, eq_sum_support_coord x, map_sum]
    refine Submodule.sum_mem _ fun p _ ↦ ?_
    rw [map_smul, annQFromCoeff_basisL, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- For `q ≠ 0`, $D_2 = q^{-1} \mathrm{ad}_{L_{0,0}} \in \mathrm{Inn}(\mathcal{B}(q))$. -/
theorem mapD2_mem_inn_of_ne_zero {q : ℂ} (hq : q ≠ 0) :
    mapD2 ℂ q ∈ innLieSubalgebra ℂ (BlockLie ℂ q) := by
  rw [mem_innLieSubalgebra_iff]
  refine ⟨q⁻¹ • basisL ℂ q 0 0, ?_⟩
  refine ext_basisL fun m i ↦ ?_
  simp only [map_smul, LinearMap.smul_apply, LieAlgebra.ad_apply, lie_basisL, mapD2_basisL,
    zero_add, smul_smul]
  congr 1
  push_cast
  field_simp
  ring

/-- For every `q₀ : ℤ` and every `δ : ℂ`, $D_5 \in \mathfrak{Der}_{\delta}(\mathcal{B}(q_0))$. -/
theorem isDeltaDerivation_mapD5 (q₀ : ℤ) (δ : ℂ) :
    LieAlgebra.IsDeltaDerivation δ (mapD5 ℂ q₀) := by
  rw [LieAlgebra.isDeltaDerivation_iff]
  intro x y
  have h1 : mapD5 ℂ q₀ ⁅x, y⁆ = 0 := by
    have hcoeff : mapD5 ℂ q₀ =
        LinearMap.toSpanSingleton ℂ (BlockLie ℂ (q₀ : ℂ)) (basisL ℂ (q₀ : ℂ) 0 (-q₀)) ∘ₗ
          coordLinearMap ℂ (q₀ : ℂ) 0 (-(2 * q₀)) := by
      refine ext_basisL fun m i ↦ ?_
      simp only [mapD5_basisL, LinearMap.comp_apply, coordLinearMap_apply, coord_basisL,
        LinearMap.toSpanSingleton_apply]
      by_cases h : m = 0 ∧ i = -(2 * q₀)
      · rcases h with ⟨rfl, rfl⟩
        simp
      · simp only [h, ↓reduceIte, zero_smul]
    rw [hcoeff, LinearMap.comp_apply, coordLinearMap_apply,
      coord_lie_zero_neg_two_eq_zero (n₀ := 2 * q₀) (by push_cast; ring) x y, map_zero]
  have hmem : mapD5 ℂ q₀ ∈ annQSubmodule ℂ (BlockLie ℂ (q₀ : ℂ)) := by
    rw [mem_annQ_blockLie_iff_exists_coeff]
    refine ⟨fun p ↦ if p.1 = 0 ∧ p.2 = -(2 * q₀) then 1 else 0, ?_⟩
    refine ext_basisL fun m i ↦ ?_
    simp only [mapD5_basisL, annQFromCoeff_basisL]
    split_ifs <;> simp
  have h0 := (isQuasiDerivationWith_iff.mp
    (isQuasiDerivationWith_zero_of_mem_annQSubmodule hmem)) x y
  simp only [LinearMap.zero_apply] at h0
  rw [h1, h0, smul_zero]

/-- Quasi-derivation generator $p_k(L_{m,i}) = (i+q) L_{m, k+i-1}$. -/
noncomputable def mapP (R : Type*) [CommRing R] (q : R) (k : ℤ) :
    Module.End R (BlockLie R q) :=
  mkLinear R q fun m i ↦ ((i : R) + q) • basisL R q m (k + i - 1)

@[simp]
theorem mapP_basisL {R : Type*} [CommRing R] (q : R) (k m i : ℤ) :
    mapP R q k (basisL R q m i) = ((i : R) + q) • basisL R q m (k + i - 1) := by
  unfold mapP
  simp

/-- Related map $p'_k(L_{m,i}) = (k + i + 2q - 1) L_{m, k+i-1}$ of $p_k$. -/
noncomputable def mapPPrime (R : Type*) [CommRing R] (q : R) (k : ℤ) :
    Module.End R (BlockLie R q) :=
  mkLinear R q fun m i ↦ ((k : R) + (i : R) + 2 * q - 1) • basisL R q m (k + i - 1)

@[simp]
theorem mapPPrime_basisL {R : Type*} [CommRing R] (q : R) (k m i : ℤ) :
    mapPPrime R q k (basisL R q m i) =
      ((k : R) + (i : R) + 2 * q - 1) • basisL R q m (k + i - 1) := by
  unfold mapPPrime
  simp

/-- Quasi-derivation generator $h_{d,k}(L_{m,i}) = m L_{d+m-1, k+i}$. -/
noncomputable def mapH (R : Type*) [CommRing R] (q : R) (d k : ℤ) :
    Module.End R (BlockLie R q) :=
  mkLinear R q fun m i ↦ (m : R) • basisL R q (d + m - 1) (k + i)

@[simp]
theorem mapH_basisL {R : Type*} [CommRing R] (q : R) (d k m i : ℤ) :
    mapH R q d k (basisL R q m i) = (m : R) • basisL R q (d + m - 1) (k + i) := by
  unfold mapH
  simp

/-- Related map $h'_{d,k}(L_{m,i}) = (d+m-1) L_{d+m-1, k+i}$ of $h_{d,k}$. -/
noncomputable def mapHPrime (R : Type*) [CommRing R] (q : R) (d k : ℤ) :
    Module.End R (BlockLie R q) :=
  mkLinear R q fun m i ↦ (((d + m - 1 : ℤ) : R)) • basisL R q (d + m - 1) (k + i)

@[simp]
theorem mapHPrime_basisL {R : Type*} [CommRing R] (q : R) (d k m i : ℤ) :
    mapHPrime R q d k (basisL R q m i) =
      (((d + m - 1 : ℤ) : R)) • basisL R q (d + m - 1) (k + i) := by
  unfold mapHPrime
  simp

/-! ### 4. Quasi-derivation generators $p_k$ and $h_{d,k}$ and special identities -/

/-- Helper checking `IsQuasiDerivationWith f f'` on `BlockLie R q` purely on basis pairs. -/
theorem isQuasiDerivationWith_of_basisL {R : Type*} [CommRing R] {q : R}
    (f f' : Module.End R (BlockLie R q))
    (hb : ∀ m i n j : ℤ,
      ⁅f (basisL R q m i), basisL R q n j⁆ + ⁅basisL R q m i, f (basisL R q n j)⁆ =
        f' ⁅basisL R q m i, basisL R q n j⁆) :
    IsQuasiDerivationWith f f' := by
  rw [isQuasiDerivationWith_iff]
  intro x y
  exact sub_eq_zero.mp <|
    eq_of_bilinear_on_basisL (fun u v ↦ ⁅f u, v⁆ + ⁅u, f v⁆ - f' ⁅u, v⁆)
      (fun _ ↦ by simp) (fun _ ↦ by simp)
      (fun a b _ ↦ by simp only [map_add, add_lie]; abel)
      (fun _ a b ↦ by simp only [map_add, lie_add]; abel)
      (fun r a _ ↦ by simp only [map_smul, smul_lie, smul_add, smul_sub])
      (fun r _ a ↦ by simp only [map_smul, lie_smul, smul_add, smul_sub])
      (fun m i n j ↦ sub_eq_zero.mpr (hb m i n j)) x y

/-- `mapP R q k` is a quasi-derivation of `BlockLie R q` with related map `mapPPrime R q k`. -/
theorem isQuasiDerivationWith_mapP {R : Type*} [CommRing R] (q : R) (k : ℤ) :
    IsQuasiDerivationWith (mapP R q k) (mapPPrime R q k) := by
  refine isQuasiDerivationWith_of_basisL _ _ fun m i n j ↦ ?_
  simp only [mapP_basisL, smul_lie, lie_smul, lie_basisL, map_smul, mapPPrime_basisL, smul_smul]
  have hidx₁ : k + i - 1 + j = k + (i + j) - 1 := by omega
  have hidx₂ : i + (k + j - 1) = k + (i + j) - 1 := by omega
  rw [hidx₁, hidx₂, ← add_smul]
  congr 1
  push_cast
  ring

/-- `mapP R q k` belongs to `qderLieSubalgebra R (BlockLie R q)`. -/
theorem isQuasiDerivation_mapP {R : Type*} [CommRing R] (q : R) (k : ℤ) :
    IsQuasiDerivation (mapP R q k) :=
  isQuasiDerivation_iff.mpr ⟨mapPPrime R q k, isQuasiDerivationWith_mapP q k⟩

/-- `mapH R q d k` is a quasi-derivation of `BlockLie R q` with related map `mapHPrime R q d k`. -/
theorem isQuasiDerivationWith_mapH {R : Type*} [CommRing R] (q : R) (d k : ℤ) :
    IsQuasiDerivationWith (mapH R q d k) (mapHPrime R q d k) := by
  refine isQuasiDerivationWith_of_basisL _ _ fun m i n j ↦ ?_
  simp only [mapH_basisL, smul_lie, lie_smul, lie_basisL, map_smul, mapHPrime_basisL, smul_smul]
  have hidx₁ : d + m - 1 + n = d + (m + n) - 1 := by omega
  have hidx₂ : k + i + j = k + (i + j) := by omega
  have hidx₃ : m + (d + n - 1) = d + (m + n) - 1 := by omega
  have hidx₄ : i + (k + j) = k + (i + j) := by omega
  rw [hidx₁, hidx₂, hidx₃, hidx₄, ← add_smul]
  congr 1
  push_cast
  ring

/-- `mapH R q d k` belongs to `qderLieSubalgebra R (BlockLie R q)`. -/
theorem isQuasiDerivation_mapH {R : Type*} [CommRing R] (q : R) (d k : ℤ) :
    IsQuasiDerivation (mapH R q d k) :=
  isQuasiDerivation_iff.mpr ⟨mapHPrime R q d k, isQuasiDerivationWith_mapH q d k⟩

/-- Identity $p_1 = D_1 + q\,\mathrm{id}$. -/
theorem mapP_one_eq {R : Type*} [CommRing R] (q : R) :
    mapP R q 1 = mapD1 R q + q • LinearMap.id := by
  refine ext_basisL fun m i ↦ ?_
  have hidx : (1 : ℤ) + i - 1 = i := by omega
  simp [hidx, add_smul]

/-- Identity $p_{1 - q_0} = D_4$ for integer parameter `q₀ : ℤ`. -/
theorem mapP_one_sub_eq_mapD4 {R : Type*} [CommRing R] (q₀ : ℤ) :
    mapP R (q₀ : R) (1 - q₀) = mapD4 R q₀ := by
  refine ext_basisL fun m i ↦ ?_
  have hidx : 1 - q₀ + i - 1 = i - q₀ := by omega
  simp only [mapP_basisL, mapD4_basisL, hidx]
  congr 1
  push_cast
  ring

/-- Identity $h_{1, 0} = D_2$. -/
theorem mapH_one_zero_eq_mapD2 {R : Type*} [CommRing R] (q : R) :
    mapH R q 1 0 = mapD2 R q := by
  refine ext_basisL fun m i ↦ ?_
  have hidx : (1 : ℤ) + m - 1 = m := by omega
  simp [hidx]

/-- Identity $h_{1, -q_0} = D_3$ for integer parameter `q₀ : ℤ`. -/
theorem mapH_one_neg_eq_mapD3 {R : Type*} [CommRing R] (q₀ : ℤ) :
    mapH R (q₀ : R) 1 (-q₀) = mapD3 R q₀ := by
  refine ext_basisL fun m i ↦ ?_
  have hidx₁ : (1 : ℤ) + m - 1 = m := by omega
  have hidx₂ : -q₀ + i = i - q₀ := by omega
  simp [hidx₁, hidx₂]

/-- Relation $\mathrm{ad}_{L_{0, k}} = (k + q) h_{1, k}$. -/
theorem ad_basisL_zero_eq_smul_mapH {R : Type*} [CommRing R] (q : R) (k : ℤ) :
    LieAlgebra.ad R (BlockLie R q) (basisL R q 0 k) = ((k : R) + q) • mapH R q 1 k := by
  refine ext_basisL fun m i ↦ ?_
  have hidx : (1 : ℤ) + m - 1 = m := by omega
  simp only [LieAlgebra.ad_apply, lie_basisL, zero_add, LinearMap.smul_apply, mapH_basisL, hidx,
    smul_smul]
  congr 1
  push_cast
  ring

/-- Identity $h_{1, k} = (k + q)^{-1} \mathrm{ad}_{L_{0, k}}$ when $(k : \mathbb{C}) + q \neq 0$. -/
theorem mapH_one_eq_inv_smul_ad {q : ℂ} {k : ℤ} (hk : (k : ℂ) + q ≠ 0) :
    mapH ℂ q 1 k = ((k : ℂ) + q)⁻¹ • LieAlgebra.ad ℂ (BlockLie ℂ q) (basisL ℂ q 0 k) := by
  rw [ad_basisL_zero_eq_smul_mapH, inv_smul_smul₀ hk]

/-- Each generator $g_{d,k}$ belongs to $\mathrm{Ann}^{Q}(\mathcal{B}(q_0))$ for `q₀ : ℤ`. -/
theorem mapG_mem_annQSubmodule (q₀ d k : ℤ) :
    mapG ℂ q₀ d k ∈ annQSubmodule ℂ (BlockLie ℂ (q₀ : ℂ)) := by
  rw [mem_annQ_blockLie_iff_exists_coeff]
  refine ⟨fun p ↦ if d = p.1 ∧ k = p.2 then 1 else 0, ?_⟩
  refine ext_basisL fun m i ↦ ?_
  simp only [mapG_basisL, annQFromCoeff_basisL]
  split_ifs <;> simp

/-- `1 / 2 : ℂ` is not the image of any integer. -/
theorem half_not_int : ∀ n : ℤ, (1 / 2 : ℂ) ≠ (n : ℂ) := by
  intro n h
  have h2 : (1 : ℂ) = 2 * (n : ℂ) := by linear_combination 2 * h
  have h2z : (1 : ℤ) = 2 * n := by exact_mod_cast h2
  omega

end ComplexBlock

end Papers.arxiv_2610_12481
