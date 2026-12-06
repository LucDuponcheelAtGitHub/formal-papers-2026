module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Bi, Michèle Wigger, "Necessity of
   Cooperative Transmissions for Wireless MapReduce", arXiv:2601.11844 (v1),
   https://arxiv.org/abs/2601.11844. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2601_11844.PrecodingScheme

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Interference Alignment Receiver Column Polynomials and Disjoint-Copy Wronskian

Polynomial layer for the Cadambe–Jafar monomial interference alignment (IA) and zero-forcing (ZF)
multi-slot receiver construction for $\mathsf{K} \ge 5$ nodes and target computation load
$\mathsf{r} = \lfloor (\mathsf{K} - 1) / 2 \rfloor$, building on Algorithm 1 (`PrecodingAssignment`)
and the cofactor ZF effective channel polynomials (`PrecodingScheme`).

## Main declarations

- `LSet`, `StreamIdx`, `StreamIdx.toCoopMsg`, `IntfEffIdx`, `intfCoeffCount`, `card_intfEffIdx`:
  interference sets $\mathcal{L}$, global precoded stream indices, mapping to `CoopMsgIdx`, and
  the count $\Gamma = 2\mathsf{r} \cdot \mathrm{colCount}(\mathsf{K}) \cdot |\mathcal{L}|$ of
  interfering effective channel coefficients per precoding matrix $\mathbf{U}_{\mathcal{L}}$.
- `AllSchemeVar`, `liftSchemeVar`, `SigColIdx`, `IntfColIdx`, `RxColIdx`, `sigBlockCount`,
  `intfBlockCount`, `iaBlockLen`, `card_sigColIdx`, `card_intfColIdx`, `card_rxColIdx`,
  `zero_lt_iaBlockLen`, `card_streamIdx`, `rxColEquiv`: receiver signal/interference column index
  types, exact blocklength $\mathsf{B}_{\mathrm{out}}(\mathsf{K}, \eta)$, and column equivalences.
- `effectiveChannelPolyAll`, `cadambeJafarMonomial`, `rxColPoly`, `linearIndependent_rxColPoly`:
  Cadambe–Jafar alignment monomials and proof that the single-slot receiver column polynomials at
  each receiver $k$ are $\mathbb{C}$-linearly independent whenever the effective channel polynomials
  for each $\mathcal{L}$ are algebraically independent.
- `det_rename_ne_zero_of_linearIndependent`, `rxSquareMatrixPoly`,
  `prod_det_rxSquareMatrixPoly_ne_zero`, `exists_unitInv_eval_ne_zero`:
  disjoint-copy Wronskian determinant nonvanishing and bounded deterministic scalar specialization
  `s₀ i ∈ {(m + 1)⁻¹}`.

## Source correspondence

In `isit2026_ver7.tex` (`arXiv:2601.11844v1`):
- Section IV-B (`isit2026_ver7.tex:465–487`): `sigBlockCount`, `intfBlockCount`,
  `iaBlockLen`, `cadambeJafarMonomial`, `rxColPoly`, `linearIndependent_rxColPoly`,
  `prod_det_rxSquareMatrixPoly_ne_zero`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_11844

open MvPolynomial

/-! ### 1. Combinatorial Stream, Interference, and Receiver Column Index Types -/

/-- Interference sets $\mathcal{L} \in [[\mathsf{K}]]^{\mathsf{K} - 2\mathsf{r}}$. -/
abbrev LSet (K : ℕ) : Type :=
  {L : Finset (Fin K) // L ∈ rSubsets K (interfCard K)}

/-- Global index for a precoded data stream $(\mathcal{L}, (k, \mathcal{T}))$ assigned
precoding matrix $\mathbf{U}_{\mathcal{L}}$ in Algorithm 1. -/
abbrev StreamIdx (K : ℕ) : Type :=
  Σ L : LSet K, PrecodingPairIdx K L.1

/-- Projection from a precoded stream index to its underlying cooperative message index
$(k, \mathcal{T}) \in \mathrm{CoopMsgIdx}\;\mathsf{K}\;\mathsf{r}$. -/
def StreamIdx.toCoopMsg {K : ℕ} (hK : 5 ≤ K) (s : StreamIdx K) :
    CoopMsgIdx K (halfLoad K) :=
  ⟨s.2.1,
    let h := mem_precodingPairs_valid hK s.1.2 s.2.2
    ⟨h.2.2.1, h.2.2.2⟩⟩

lemma StreamIdx.toCoopMsg_def {K : ℕ} (hK : 5 ≤ K) (s : StreamIdx K) :
    s.toCoopMsg hK = ⟨s.2.1,
      let h := mem_precodingPairs_valid hK s.1.2 s.2.2
      ⟨h.2.2.1, h.2.2.2⟩⟩ := by
  rfl

@[simp]
lemma StreamIdx.toCoopMsg_val {K : ℕ} (hK : 5 ≤ K) (s : StreamIdx K) :
    (s.toCoopMsg hK).1 = s.2.1 := by
  rfl

/-- Interfering post-ZF effective channel coefficient indices $(b, p')$ for matrix
$\mathbf{U}_{\mathcal{L}}$ with $p' \in \mathcal{L}$. -/
@[expose]
def IntfEffIdx (K : ℕ) (L : Finset (Fin K)) : Type :=
  {ι : EffCoeffIdx K L // ι.2.1 ∈ L}

instance instDecidableEqIntfEffIdx {K : ℕ} {L : Finset (Fin K)} :
    DecidableEq (IntfEffIdx K L) :=
  inferInstanceAs (DecidableEq {ι : EffCoeffIdx K L // ι.2.1 ∈ L})

instance instFintypeIntfEffIdx {K : ℕ} {L : Finset (Fin K)} :
    Fintype (IntfEffIdx K L) :=
  inferInstanceAs (Fintype {ι : EffCoeffIdx K L // ι.2.1 ∈ L})

/-- Total count $\Gamma = 2\mathsf{r} \cdot \mathrm{colCount}(\mathsf{K}) \cdot
(\mathsf{K} - 2\mathsf{r})$ of interfering effective channel coefficients associated with each
precoding matrix $\mathbf{U}_{\mathcal{L}}$. -/
@[expose]
def intfCoeffCount (K : ℕ) : ℕ :=
  2 * halfLoad K * colCount K * interfCard K

lemma intfCoeffCount_def (K : ℕ) :
    intfCoeffCount K = 2 * halfLoad K * colCount K * interfCard K := by
  rfl

/-- Every interference set $\mathcal{L} \in [[\mathsf{K}]]^{\mathsf{K} - 2\mathsf{r}}$ has exactly
`intfCoeffCount K` interfering effective channel coefficients when $\mathsf{K} \ge 5$. -/
theorem card_intfEffIdx {K : ℕ} (hK : 5 ≤ K) (L : LSet K) :
    Fintype.card (IntfEffIdx K L.1) = intfCoeffCount K := by
  let e : IntfEffIdx K L.1 ≃ PrecodingPairIdx K L.1 × {p' : Fin K // p' ∈ L.1} :=
    { toFun := fun ι ↦ ⟨ι.1.1, ⟨ι.1.2.1, ι.2⟩⟩
      invFun := fun p ↦ ⟨⟨p.1, ⟨p.2.1, Finset.mem_insert_of_mem p.2.2⟩⟩, p.2.2⟩
      left_inv := fun ⟨⟨_, ⟨_, _⟩⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe, card_precodingPairs hK L.2,
    Fintype.card_coe, mem_rSubsets_iff.mp L.2, intfCoeffCount_def]

/-- Global polynomial indeterminates $(\mathbf{s}, \mathbf{h})$ across all interference sets
$\mathcal{L}$ and all directed off-diagonal channel links. -/
abbrev AllSchemeVar (K : ℕ) : Type :=
  StreamIdx K ⊕ OffDiagPair K

/-- Canonical embedding of the single-matrix variables `SchemeVar K L.1` into `AllSchemeVar K`. -/
@[expose]
def liftSchemeVar {K : ℕ} (L : LSet K) : SchemeVar K L.1 ↪ AllSchemeVar K where
  toFun
    | Sum.inl b => Sum.inl ⟨L, b⟩
    | Sum.inr e => Sum.inr e
  inj' := by
    rintro (b₁ | e₁) (b₂ | e₂) h
    · simp only [Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h
      exact congrArg Sum.inl h
    · cases h
    · cases h
    · simp only [Sum.inr.injEq] at h
      exact congrArg Sum.inr h

@[simp]
lemma liftSchemeVar_inl {K : ℕ} (L : LSet K) (b : PrecodingPairIdx K L.1) :
    liftSchemeVar L (Sum.inl b) = Sum.inl ⟨L, b⟩ := by
  rfl

@[simp]
lemma liftSchemeVar_inr {K : ℕ} (L : LSet K) (e : OffDiagPair K) :
    liftSchemeVar L (Sum.inr e) = Sum.inr e := by
  rfl

/-- Desired-signal column indices at receiver `k`: pairs $(s, \alpha)$ with target receiver `k` and
Cadambe–Jafar exponent vector $\alpha \in \{0, \dots, \eta - 1\}^{\Gamma}$. -/
abbrev SigColIdx (K η : ℕ) (k : Fin K) : Type :=
  Σ s : {s : StreamIdx K // s.2.1.1 = k}, (IntfEffIdx K s.1.1.1 → Fin η)

/-- Aligned interference column indices at receiver `k`: pairs $(\mathcal{L}, \beta)$ with
$k \in \mathcal{L}$ and nonzero exponent vector
$\beta \in \{0, \dots, \eta\}^{\Gamma} \setminus \{0\}$. -/
abbrev IntfColIdx (K η : ℕ) (k : Fin K) : Type :=
  Σ L : {L : LSet K // k ∈ L.1}, {β : IntfEffIdx K L.1.1 → Fin (η + 1) // β ≠ 0}

/-- Combined receiver column indices at receiver `k`, partitioning desired signal columns and
aligned interference subspace columns. -/
abbrev RxColIdx (K η : ℕ) (k : Fin K) : Type :=
  SigColIdx K η k ⊕ IntfColIdx K η k

/-- Number of desired-signal dimensions per receiver for Cadambe–Jafar parameter $\eta$. -/
@[expose]
def sigBlockCount (K η : ℕ) : ℕ :=
  Nat.choose (K - 1) (interfCard K) * colCount K * η ^ intfCoeffCount K

lemma sigBlockCount_def (K η : ℕ) :
    sigBlockCount K η =
      Nat.choose (K - 1) (interfCard K) * colCount K * η ^ intfCoeffCount K := by
  rfl

/-- Number of aligned interference dimensions per receiver for Cadambe–Jafar parameter $\eta$. -/
@[expose]
def intfBlockCount (K η : ℕ) : ℕ :=
  Nat.choose (K - 1) (interfCard K - 1) * ((η + 1) ^ intfCoeffCount K - 1)

lemma intfBlockCount_def (K η : ℕ) :
    intfBlockCount K η =
      Nat.choose (K - 1) (interfCard K - 1) * ((η + 1) ^ intfCoeffCount K - 1) := by
  rfl

/-- Channel blocklength $\mathsf{B}_{\mathrm{out}}(\mathsf{K}, \eta)$ of one IA precoded block. -/
@[expose]
def iaBlockLen (K η : ℕ) : ℕ :=
  sigBlockCount K η + intfBlockCount K η

lemma iaBlockLen_def (K η : ℕ) :
    iaBlockLen K η = sigBlockCount K η + intfBlockCount K η := by
  rfl

private lemma card_lSet_notMem {K : ℕ} (k : Fin K) :
    Fintype.card {L : LSet K // k ∉ L.1} = Nat.choose (K - 1) (interfCard K) := by
  let S := (Finset.univ.erase k).powersetCard (interfCard K)
  let e : {L : LSet K // k ∉ L.1} ≃ {A : Finset (Fin K) // A ∈ S} :=
    { toFun := fun ⟨⟨L, hL⟩, hkL⟩ ↦
        ⟨L, Finset.mem_powersetCard.mpr ⟨Finset.subset_erase.mpr ⟨Finset.subset_univ _, hkL⟩,
          mem_rSubsets_iff.mp hL⟩⟩
      invFun := fun ⟨A, hA⟩ ↦
        let h := Finset.mem_powersetCard.mp hA
        ⟨⟨A, mem_rSubsets_iff.mpr h.2⟩, (Finset.subset_erase.mp h.1).2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]

private lemma card_lSet_mem {K : ℕ} (hK : 5 ≤ K) (k : Fin K) :
    Fintype.card {L : LSet K // k ∈ L.1} = Nat.choose (K - 1) (interfCard K - 1) := by
  have h2r : 2 * halfLoad K < K := by
    rw [halfLoad_def]
    omega
  have hcard_pos : 1 ≤ interfCard K := by
    rw [interfCard_def]
    omega
  let S := (Finset.univ.erase k).powersetCard (interfCard K - 1)
  let e : {L : LSet K // k ∈ L.1} ≃ {A : Finset (Fin K) // A ∈ S} :=
    { toFun := fun ⟨⟨L, hL⟩, hkL⟩ ↦
        ⟨L.erase k, Finset.mem_powersetCard.mpr
          ⟨Finset.erase_subset_erase k (Finset.subset_univ L), by
            rw [Finset.card_erase_of_mem hkL, mem_rSubsets_iff.mp hL]⟩⟩
      invFun := fun ⟨A, hA⟩ ↦
        let h := Finset.mem_powersetCard.mp hA
        have hkA : k ∉ A := fun hm ↦ Finset.notMem_erase k Finset.univ (h.1 hm)
        ⟨⟨insert k A, mem_rSubsets_iff.mpr (by
          rw [Finset.card_insert_of_notMem hkA, h.2]
          omega)⟩, Finset.mem_insert_self k A⟩
      left_inv := fun ⟨⟨L, hL⟩, hkL⟩ ↦ Subtype.ext (Subtype.ext (Finset.insert_erase hkL))
      right_inv := fun ⟨A, hA⟩ ↦ by
        have hkA : k ∉ A := fun hm ↦
          Finset.notMem_erase k Finset.univ ((Finset.mem_powersetCard.mp hA).1 hm)
        exact Subtype.ext (Finset.erase_insert hkA) }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]

private lemma card_streamColIdx {K : ℕ} (hK : 5 ≤ K) (k : Fin K) :
    Fintype.card {s : StreamIdx K // s.2.1.1 = k} =
      Nat.choose (K - 1) (interfCard K) * colCount K := by
  let e : {s : StreamIdx K // s.2.1.1 = k} ≃
      Σ L : {L : LSet K // k ∉ L.1}, {b : PrecodingPairIdx K L.1.1 // b.1.1 = k} :=
    { toFun := fun ⟨⟨L, b⟩, hk⟩ ↦
        ⟨⟨L, hk ▸ (mem_precodingPairs_valid hK L.2 b.2).1⟩, ⟨b, hk⟩⟩
      invFun := fun ⟨L, b⟩ ↦ ⟨⟨L.1, b.1⟩, b.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have hcol : ∀ L : {L : LSet K // k ∉ L.1},
      Fintype.card {b : PrecodingPairIdx K L.1.1 // b.1.1 = k} = colCount K := by
    intro L
    let e' : {b : PrecodingPairIdx K L.1.1 // b.1.1 = k} ≃
        {p : Fin K × Finset (Fin K) // p ∈ (precodingPairs K L.1.1).filter fun p ↦ p.1 = k} :=
      { toFun := fun ⟨b, hb⟩ ↦ ⟨b.1, Finset.mem_filter.mpr ⟨b.2, hb⟩⟩
        invFun := fun ⟨p, hp⟩ ↦
          let h := Finset.mem_filter.mp hp
          ⟨⟨p, h.1⟩, h.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Fintype.card_congr e', Fintype.card_coe, card_precodingPairs_col hK L.1.2 L.2]
  simp_rw [hcol, Finset.sum_const, Finset.card_univ, smul_eq_mul, card_lSet_notMem]

/-- Number of desired-signal columns at receiver `k` equals `sigBlockCount K η`. -/
theorem card_sigColIdx {K η : ℕ} (hK : 5 ≤ K) (k : Fin K) :
    Fintype.card (SigColIdx K η k) = sigBlockCount K η := by
  rw [Fintype.card_sigma]
  have hfun : ∀ s : {s : StreamIdx K // s.2.1.1 = k},
      Fintype.card (IntfEffIdx K s.1.1.1 → Fin η) = η ^ intfCoeffCount K := by
    intro s
    rw [Fintype.card_fun, Fintype.card_fin, card_intfEffIdx hK s.1.1]
  simp_rw [hfun, Finset.sum_const, Finset.card_univ, smul_eq_mul, card_streamColIdx hK k,
    sigBlockCount_def]

/-- Number of aligned interference columns at receiver `k` equals `intfBlockCount K η`. -/
theorem card_intfColIdx {K η : ℕ} (hK : 5 ≤ K) (k : Fin K) :
    Fintype.card (IntfColIdx K η k) = intfBlockCount K η := by
  rw [Fintype.card_sigma]
  have hfun : ∀ L : {L : LSet K // k ∈ L.1},
      Fintype.card {β : IntfEffIdx K L.1.1 → Fin (η + 1) // β ≠ 0} =
        (η + 1) ^ intfCoeffCount K - 1 := by
    intro L
    rw [Fintype.card_subtype_compl, Fintype.card_fun, Fintype.card_fin,
      card_intfEffIdx hK L.1]
    have h1 : Fintype.card {β : IntfEffIdx K L.1.1 → Fin (η + 1) // β = 0} = 1 := by
      rw [Fintype.card_eq_one_iff]
      exact ⟨⟨0, rfl⟩, fun ⟨_, h⟩ ↦ Subtype.ext h⟩
    rw [h1]
  simp_rw [hfun, Finset.sum_const, Finset.card_univ, smul_eq_mul, card_lSet_mem hK k,
    intfBlockCount_def]

/-- Total number of receiver columns at node `k` equals `iaBlockLen K η`. -/
theorem card_rxColIdx {K η : ℕ} (hK : 5 ≤ K) (k : Fin K) :
    Fintype.card (RxColIdx K η k) = iaBlockLen K η := by
  rw [Fintype.card_sum, card_sigColIdx hK k, card_intfColIdx hK k, iaBlockLen_def]

/-- The IA blocklength `iaBlockLen K η` is positive for all $\mathsf{K} \ge 5$ and $\eta \ge 1$. -/
theorem zero_lt_iaBlockLen {K η : ℕ} (hK : 5 ≤ K) (hη : 1 ≤ η) : 0 < iaBlockLen K η := by
  have hr2 : 2 ≤ halfLoad K := two_le_halfLoad hK
  have h2r : 2 * halfLoad K < K := by
    rw [halfLoad_def]
    omega
  have hinterf_le : interfCard K ≤ K - 1 := by
    rw [interfCard_def]
    omega
  have hchoose : 0 < Nat.choose (K - 1) (interfCard K) := Nat.choose_pos hinterf_le
  have hcol : 0 < colCount K := by
    rcases Nat.even_or_odd K with heven | hodd
    · rw [colCount_of_even heven]; omega
    · rw [colCount_of_odd hodd]; omega
  have hpow : 0 < η ^ intfCoeffCount K := pow_pos hη _
  rw [iaBlockLen_def, sigBlockCount_def]
  exact Nat.add_pos_left (Nat.mul_pos (Nat.mul_pos hchoose hcol) hpow) _

/-- Total number of precoded streams equals
$\mathsf{K} \binom{\mathsf{K}-1}{\mathsf{K}-2\mathsf{r}} \mathrm{colCount}(\mathsf{K})$. -/
theorem card_streamIdx {K : ℕ} (hK : 5 ≤ K) :
    Fintype.card (StreamIdx K) = K * (Nat.choose (K - 1) (interfCard K) * colCount K) := by
  let e : StreamIdx K ≃ Σ k : Fin K, {s : StreamIdx K // s.2.1.1 = k} :=
    { toFun := fun s ↦ ⟨s.2.1.1, ⟨s, rfl⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, ⟨_, rfl⟩⟩ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp_rw [card_streamColIdx hK, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

/-- Canonical enumeration of receiver `k`'s column indices by `Fin (iaBlockLen K η)`. -/
def rxColEquiv {K η : ℕ} (hK : 5 ≤ K) (k : Fin K) :
    RxColIdx K η k ≃ Fin (iaBlockLen K η) :=
  Fintype.equivFinOfCardEq (card_rxColIdx hK k)

lemma rxColEquiv_def {K η : ℕ} (hK : 5 ≤ K) (k : Fin K) :
    rxColEquiv (η := η) hK k = Fintype.equivFinOfCardEq (card_rxColIdx hK k) := by
  rfl

/-! ### 2. Cadambe–Jafar Monomial Polynomials and Receiver Column Linear Independence -/

/-- Effective post-ZF channel polynomial $g^{(p')}_{b}$ lifted to `AllSchemeVar K`. -/
def effectiveChannelPolyAll (R : Type*) [CommRing R] (K : ℕ) (L : LSet K)
    (ι : EffCoeffIdx K L.1) : MvPolynomial (AllSchemeVar K) R :=
  MvPolynomial.rename (liftSchemeVar L) (effectiveChannelPoly R K L.1 ι)

lemma effectiveChannelPolyAll_def (R : Type*) [CommRing R] (K : ℕ) (L : LSet K)
    (ι : EffCoeffIdx K L.1) :
    effectiveChannelPolyAll R K L ι =
      MvPolynomial.rename (liftSchemeVar L) (effectiveChannelPoly R K L.1 ι) := by
  rfl

/-- Cadambe–Jafar monomial $\prod_{\iota} (g_{\iota})^{\beta(\iota)}$ over the interfering effective
channel polynomials associated with $\mathbf{U}_{\mathcal{L}}$. -/
def cadambeJafarMonomial (R : Type*) [CommRing R] (K : ℕ) (L : LSet K)
    (β : IntfEffIdx K L.1 → ℕ) : MvPolynomial (AllSchemeVar K) R :=
  ∏ ι : IntfEffIdx K L.1, effectiveChannelPolyAll R K L ι.1 ^ β ι

lemma cadambeJafarMonomial_def (R : Type*) [CommRing R] (K : ℕ) (L : LSet K)
    (β : IntfEffIdx K L.1 → ℕ) :
    cadambeJafarMonomial R K L β =
      ∏ ι : IntfEffIdx K L.1, effectiveChannelPolyAll R K L ι.1 ^ β ι := by
  rfl

/-- Single-slot receiver column polynomial at receiver `k` indexed by `RxColIdx K η k`. -/
def rxColPoly (R : Type*) [CommRing R] (K η : ℕ) (k : Fin K) :
    RxColIdx K η k → MvPolynomial (AllSchemeVar K) R
  | Sum.inl ⟨⟨s, hs⟩, α⟩ =>
      effectiveChannelPolyAll R K s.1 ⟨s.2, ⟨k, hs ▸ Finset.mem_insert_self _ _⟩⟩ *
        cadambeJafarMonomial R K s.1 (fun ι ↦ (α ι).1)
  | Sum.inr ⟨⟨L, _⟩, ⟨β, _⟩⟩ =>
      cadambeJafarMonomial R K L (fun ι ↦ (β ι).1)

@[simp]
lemma rxColPoly_inl (R : Type*) [CommRing R] (K η : ℕ) (k : Fin K)
    (s : {s : StreamIdx K // s.2.1.1 = k}) (α : IntfEffIdx K s.1.1.1 → Fin η) :
    rxColPoly R K η k (Sum.inl ⟨s, α⟩) =
      effectiveChannelPolyAll R K s.1.1
          ⟨s.1.2, ⟨k, Finset.mem_insert.mpr (Or.inl s.2.symm)⟩⟩ *
        cadambeJafarMonomial R K s.1.1 (fun ι ↦ (α ι).1) := by
  rfl

@[simp]
lemma rxColPoly_inr (R : Type*) [CommRing R] (K η : ℕ) (k : Fin K)
    (L : {L : LSet K // k ∈ L.1}) (β : {β : IntfEffIdx K L.1.1 → Fin (η + 1) // β ≠ 0}) :
    rxColPoly R K η k (Sum.inr ⟨L, β⟩) =
      cadambeJafarMonomial R K L.1 (fun ι ↦ (β.1 ι).1) := by
  rfl

private def specHom {K : ℕ} (L₀ : LSet K) :
    MvPolynomial (AllSchemeVar K) ℂ →ₐ[ℂ] MvPolynomial (SchemeVar K L₀.1) ℂ :=
  MvPolynomial.aeval fun
    | Sum.inl ⟨L, b⟩ => if h : L = L₀ then X (Sum.inl (h ▸ b)) else 0
    | Sum.inr e => X (Sum.inr e)

private lemma specHom_effectiveChannelPolyAll_self {K : ℕ} (L₀ : LSet K)
    (ι : EffCoeffIdx K L₀.1) :
    specHom L₀ (effectiveChannelPolyAll ℂ K L₀ ι) = effectiveChannelPoly ℂ K L₀.1 ι := by
  rw [effectiveChannelPolyAll_def, specHom, MvPolynomial.aeval_rename]
  have hfun : ((fun v : AllSchemeVar K ↦
      match v with
      | Sum.inl ⟨L, b⟩ => if h : L = L₀ then X (Sum.inl (h ▸ b)) else 0
      | Sum.inr e => X (Sum.inr e)) ∘ liftSchemeVar L₀) =
      (MvPolynomial.X : SchemeVar K L₀.1 → MvPolynomial (SchemeVar K L₀.1) ℂ) := by
    ext (b | e) <;> simp
  rw [hfun, MvPolynomial.aeval_X_left]
  rfl

private lemma specHom_effectiveChannelPolyAll_ne {K : ℕ} {L₀ L : LSet K} (hne : L ≠ L₀)
    (ι : EffCoeffIdx K L.1) :
    specHom L₀ (effectiveChannelPolyAll ℂ K L ι) = 0 := by
  rw [effectiveChannelPolyAll_def, specHom, MvPolynomial.aeval_rename,
    effectiveChannelPoly_apply, map_mul, MvPolynomial.aeval_X]
  simp [hne]

private lemma specHom_cadambeJafarMonomial_ne {K : ℕ} {L₀ L : LSet K} (hne : L ≠ L₀)
    (β : IntfEffIdx K L.1 → ℕ) (hβ : ∃ ι, 0 < β ι) :
    specHom L₀ (cadambeJafarMonomial ℂ K L β) = 0 := by
  obtain ⟨ι₀, hι₀⟩ := hβ
  rw [cadambeJafarMonomial_def, map_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ ι₀) ?_
  rw [map_pow, specHom_effectiveChannelPolyAll_ne hne, zero_pow (Nat.ne_of_gt hι₀)]

private lemma linearIndependent_aeval_monomials {K : ℕ} {L₀ : LSet K}
    (h_indep : AlgebraicIndependent ℂ (effectiveChannelPoly ℂ K L₀.1)) {α : Type*}
    {exp : α → (EffCoeffIdx K L₀.1 →₀ ℕ)} (hexp : Function.Injective exp) :
    LinearIndependent ℂ fun a : α ↦
      MvPolynomial.aeval (effectiveChannelPoly ℂ K L₀.1) (monomial (exp a) (1 : ℂ)) := by
  have hbase : LinearIndependent ℂ fun a : α ↦ (monomial (exp a) (1 : ℂ)) := by
    convert (MvPolynomial.basisMonomials (EffCoeffIdx K L₀.1) ℂ).linearIndependent.comp exp hexp
      using 1
    ext a : 1
    simp [MvPolynomial.coe_basisMonomials]
  exact hbase.map' (MvPolynomial.aeval (effectiveChannelPoly ℂ K L₀.1)).toLinearMap
    (LinearMap.ker_eq_bot.mpr h_indep)

private lemma finsupp_sum_apply {α β M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : α → β →₀ M) (b : β) :
    (∑ a ∈ s, f a) b = ∑ a ∈ s, f a b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha _ => simp [Finset.sum_insert ha]

private def intfToEff {K : ℕ} {L : Finset (Fin K)} (ι : IntfEffIdx K L) : EffCoeffIdx K L :=
  ι.1

private lemma intfToEff_injective {K : ℕ} {L : Finset (Fin K)} :
    Function.Injective (intfToEff : IntfEffIdx K L → EffCoeffIdx K L) :=
  Subtype.coe_injective

private lemma sum_single_apply_of_injective {α γ : Type*} [Fintype γ]
    (u : γ → α) (hu : Function.Injective u) (d : γ → ℕ) (x : γ) :
    (∑ y : γ, Finsupp.single (u y) (d y)) (u x) = d x := by
  classical
  rw [finsupp_sum_apply, Finset.sum_eq_single x]
  · exact Finsupp.single_eq_same
  · intro y _ hy
    exact Finsupp.single_eq_of_ne (hu.ne hy.symm)
  · intro hx
    exact False.elim (hx (Finset.mem_univ x))

private lemma prod_pow_eq_aeval_monomial {α γ R S : Type*} [Fintype γ]
    [CommSemiring R] [CommSemiring S] [Algebra R S] (f : α → S) (u : γ → α) (d : γ → ℕ) :
    (∏ x : γ, f (u x) ^ d x) =
      MvPolynomial.aeval (R := R) f (monomial (∑ x : γ, Finsupp.single (u x) (d x)) (1 : R)) := by
  classical
  rw [MvPolynomial.aeval_monomial, map_one, one_mul]
  induction (Finset.univ : Finset γ) using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    have hsing : ((Finsupp.single (u x) (d x)).prod fun i k ↦ f i ^ k) = f (u x) ^ d x :=
      Finsupp.prod_single_index (pow_zero _)
    rw [Finset.prod_insert hx, Finset.sum_insert hx,
      Finsupp.prod_add_index (fun _ _ ↦ pow_zero _) (fun _ _ _ _ ↦ pow_add _ _ _),
      hsing, ih]

private lemma mul_prod_pow_eq_aeval_monomial {α γ R S : Type*} [Fintype γ]
    [CommSemiring R] [CommSemiring S] [Algebra R S] (f : α → S) (e₀ : α) (u : γ → α)
    (d : γ → ℕ) :
    f e₀ * (∏ x : γ, f (u x) ^ d x) =
      MvPolynomial.aeval (R := R) f
        (monomial (Finsupp.single e₀ 1 + ∑ x : γ, Finsupp.single (u x) (d x)) (1 : R)) := by
  classical
  have hsing : ((Finsupp.single e₀ 1).prod fun i k ↦ f i ^ k) = f e₀ ^ 1 :=
    Finsupp.prod_single_index (pow_zero _)
  rw [MvPolynomial.aeval_monomial, map_one, one_mul,
    Finsupp.prod_add_index (fun _ _ ↦ pow_zero _) (fun _ _ _ _ ↦ pow_add _ _ _),
    hsing, pow_one]
  congr 1
  have h := prod_pow_eq_aeval_monomial (R := R) f u d
  rwa [MvPolynomial.aeval_monomial, map_one, one_mul] at h

private lemma linearIndependent_rxColPoly_intf_branch {K η : ℕ} (hK : 5 ≤ K)
    (h_indep : ∀ L : LSet K, AlgebraicIndependent ℂ (effectiveChannelPoly ℂ K L.1))
    (k : Fin K) (c : RxColIdx K η k → ℂ) (hc : ∑ i, c i • rxColPoly ℂ K η k i = 0)
    (L₀ : LSet K) (hkL₀ : k ∈ L₀.1) :
    ∀ (L : {L : LSet K // k ∈ L.1})
      (β : {β : IntfEffIdx K L.1.1 → Fin (η + 1) // β ≠ 0}),
      L.1 = L₀ → c (Sum.inr ⟨L, β⟩) = 0 := by
  classical
  have hzero : (∑ j : RxColIdx K η k, c j • specHom L₀ (rxColPoly ℂ K η k j)) = 0 := by
    have := congrArg (specHom L₀) hc
    simpa only [map_sum, map_smul, map_zero] using this
  rw [Fintype.sum_sum_type] at hzero
  have hSig0 :
      (∑ x : SigColIdx K η k, c (Sum.inl x) • specHom L₀ (rxColPoly ℂ K η k (Sum.inl x))) = 0 := by
    refine Finset.sum_eq_zero fun ⟨⟨s, hs⟩, α⟩ _ ↦ ?_
    have hne : s.1 ≠ L₀ := fun heq ↦
      (mem_precodingPairs_valid hK s.1.2 s.2.2).1 (hs.symm ▸ heq ▸ hkL₀)
    rw [rxColPoly_inl, map_mul, specHom_effectiveChannelPolyAll_ne hne, zero_mul, smul_zero]
  rw [hSig0, zero_add, Fintype.sum_sigma] at hzero
  have hsum_eq :
      (∑ L : {L : LSet K // k ∈ L.1},
        ∑ β : {β : IntfEffIdx K L.1.1 → Fin (η + 1) // β ≠ 0},
          c (Sum.inr ⟨L, β⟩) • specHom L₀ (rxColPoly ℂ K η k (Sum.inr ⟨L, β⟩))) =
      ∑ β : {β : IntfEffIdx K L₀.1 → Fin (η + 1) // β ≠ 0},
        c (Sum.inr ⟨⟨L₀, hkL₀⟩, β⟩) •
          MvPolynomial.aeval (effectiveChannelPoly ℂ K L₀.1)
            (monomial (∑ ι : IntfEffIdx K L₀.1,
              Finsupp.single (intfToEff ι) (β.1 ι).1) (1 : ℂ)) := by
    refine (Finset.sum_eq_single (⟨L₀, hkL₀⟩ : {L : LSet K // k ∈ L.1}) ?_
      (fun h ↦ False.elim (h (Finset.mem_univ _)))).trans ?_
    · intro L' _ hL'
      refine Finset.sum_eq_zero fun β _ ↦ ?_
      have hne : L'.1 ≠ L₀ := fun heq ↦ hL' (Subtype.ext heq)
      have hβ : ∃ ι, 0 < (β.1 ι).1 := by
        by_contra hnone
        push Not at hnone
        exact β.2 (funext fun ι ↦ Fin.ext (Nat.eq_zero_of_le_zero (hnone ι)))
      rw [rxColPoly_inr, specHom_cadambeJafarMonomial_ne hne _ hβ, smul_zero]
    · refine Finset.sum_congr rfl fun β _ ↦ ?_
      congr 1
      rw [rxColPoly_inr, cadambeJafarMonomial_def, map_prod]
      have hprod :
          (∏ x : IntfEffIdx K L₀.1,
            specHom L₀ (effectiveChannelPolyAll ℂ K L₀ (intfToEff x) ^ (β.1 x).1)) =
            ∏ x : IntfEffIdx K L₀.1, effectiveChannelPoly ℂ K L₀.1 (intfToEff x) ^ (β.1 x).1 := by
        refine Finset.prod_congr rfl fun ι _ ↦ ?_
        rw [map_pow, specHom_effectiveChannelPolyAll_self]
      exact hprod.trans (prod_pow_eq_aeval_monomial (R := ℂ) (effectiveChannelPoly ℂ K L₀.1)
        (intfToEff : IntfEffIdx K L₀.1 → EffCoeffIdx K L₀.1) (fun ι ↦ (β.1 ι).1))
  rw [hsum_eq] at hzero
  have hexp : Function.Injective (fun β : {β : IntfEffIdx K L₀.1 → Fin (η + 1) // β ≠ 0} ↦
      ∑ ι : IntfEffIdx K L₀.1, Finsupp.single (intfToEff ι) (β.1 ι).1) := by
    intro β₁ β₂ h
    refine Subtype.ext (funext fun ι ↦ Fin.ext ?_)
    have h' := congrArg (fun f : EffCoeffIdx K L₀.1 →₀ ℕ ↦ f (intfToEff ι)) h
    have h1 := sum_single_apply_of_injective
      (intfToEff : IntfEffIdx K L₀.1 → EffCoeffIdx K L₀.1) intfToEff_injective
      (fun x ↦ (β₁.1 x).1) ι
    have h2 := sum_single_apply_of_injective
      (intfToEff : IntfEffIdx K L₀.1 → EffCoeffIdx K L₀.1) intfToEff_injective
      (fun x ↦ (β₂.1 x).1) ι
    exact h1.symm.trans (h'.trans h2)
  have hli := linearIndependent_aeval_monomials (h_indep L₀) hexp
  have hcz := Fintype.linearIndependent_iff.mp hli _ hzero
  rintro ⟨L', hkL'⟩ β rfl
  exact hcz β

private lemma linearIndependent_rxColPoly_sig_branch {K η : ℕ}
    (h_indep : ∀ L : LSet K, AlgebraicIndependent ℂ (effectiveChannelPoly ℂ K L.1))
    (k : Fin K) (c : RxColIdx K η k → ℂ) (hc : ∑ i, c i • rxColPoly ℂ K η k i = 0)
    (L₀ : LSet K) (hkL₀ : k ∉ L₀.1) :
    ∀ (s : {s : StreamIdx K // s.2.1.1 = k}) (α : IntfEffIdx K s.1.1.1 → Fin η),
      s.1.1 = L₀ → c (Sum.inl ⟨s, α⟩) = 0 := by
  classical
  have hzero : (∑ j : RxColIdx K η k, c j • specHom L₀ (rxColPoly ℂ K η k j)) = 0 := by
    have := congrArg (specHom L₀) hc
    simpa only [map_sum, map_smul, map_zero] using this
  rw [Fintype.sum_sum_type] at hzero
  have hIntf0 :
      (∑ x : IntfColIdx K η k, c (Sum.inr x) • specHom L₀ (rxColPoly ℂ K η k (Sum.inr x))) = 0 := by
    refine Finset.sum_eq_zero fun ⟨⟨L', hkL'⟩, β⟩ _ ↦ ?_
    have hne : L' ≠ L₀ := fun heq ↦ hkL₀ (heq ▸ hkL')
    have hβ : ∃ ι, 0 < (β.1 ι).1 := by
      by_contra hnone
      push Not at hnone
      exact β.2 (funext fun ι ↦ Fin.ext (Nat.eq_zero_of_le_zero (hnone ι)))
    rw [rxColPoly_inr, specHom_cadambeJafarMonomial_ne hne _ hβ, smul_zero]
  rw [hIntf0, add_zero] at hzero
  let eS : {s : StreamIdx K // s.2.1.1 = k} ≃
      Σ L : LSet K, {b : PrecodingPairIdx K L.1 // b.1.1 = k} :=
    { toFun := fun ⟨⟨L, b⟩, hb⟩ ↦ ⟨L, ⟨b, hb⟩⟩
      invFun := fun ⟨L, ⟨b, hb⟩⟩ ↦ ⟨⟨L, b⟩, hb⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  let Idx := Σ b : {b : PrecodingPairIdx K L₀.1 // b.1.1 = k}, (IntfEffIdx K L₀.1 → Fin η)
  let fIdx : Idx → SigColIdx K η k := fun ⟨b, α⟩ ↦ ⟨⟨⟨L₀, b.1⟩, b.2⟩, α⟩
  let exp : Idx → (EffCoeffIdx K L₀.1 →₀ ℕ) := fun ⟨b, α⟩ ↦
    Finsupp.single ⟨b.1, ⟨k, Finset.mem_insert.mpr (Or.inl b.2.symm)⟩⟩ 1 +
      ∑ ι : IntfEffIdx K L₀.1, Finsupp.single (intfToEff ι) (α ι).1
  have hsum_eq :
      (∑ x : SigColIdx K η k, c (Sum.inl x) • specHom L₀ (rxColPoly ℂ K η k (Sum.inl x))) =
      ∑ p : Idx, c (Sum.inl (fIdx p)) •
        MvPolynomial.aeval (effectiveChannelPoly ℂ K L₀.1) (monomial (exp p) (1 : ℂ)) := by
    rw [Fintype.sum_sigma, ← Equiv.sum_comp eS.symm, Fintype.sum_sigma]
    refine (Finset.sum_eq_single L₀ ?_ (fun h ↦ False.elim (h (Finset.mem_univ _)))).trans ?_
    · intro L _ hL
      refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun α _ ↦ ?_
      change c (Sum.inl ⟨⟨⟨L, b.1⟩, b.2⟩, α⟩) •
        specHom L₀ (rxColPoly ℂ K η k (Sum.inl ⟨⟨⟨L, b.1⟩, b.2⟩, α⟩)) = 0
      rw [rxColPoly_inl, map_mul, specHom_effectiveChannelPolyAll_ne hL, zero_mul, smul_zero]
    · rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      change (∑ α : IntfEffIdx K L₀.1 → Fin η,
          c (Sum.inl (fIdx ⟨b, α⟩)) •
            specHom L₀ (rxColPoly ℂ K η k (Sum.inl (fIdx ⟨b, α⟩)))) =
        ∑ α : IntfEffIdx K L₀.1 → Fin η,
          c (Sum.inl (fIdx ⟨b, α⟩)) •
            MvPolynomial.aeval (effectiveChannelPoly ℂ K L₀.1) (monomial (exp ⟨b, α⟩) (1 : ℂ))
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      congr 1
      change specHom L₀ (effectiveChannelPolyAll ℂ K L₀
            ⟨b.1, ⟨k, Finset.mem_insert.mpr (Or.inl b.2.symm)⟩⟩ *
          cadambeJafarMonomial ℂ K L₀ (fun ι ↦ (α ι).1)) =
        MvPolynomial.aeval (effectiveChannelPoly ℂ K L₀.1) (monomial (exp ⟨b, α⟩) (1 : ℂ))
      rw [map_mul, specHom_effectiveChannelPolyAll_self, cadambeJafarMonomial_def, map_prod]
      have hprod :
          (∏ x : IntfEffIdx K L₀.1,
            specHom L₀ (effectiveChannelPolyAll ℂ K L₀ x.1 ^ (α x).1)) =
            ∏ x : IntfEffIdx K L₀.1, effectiveChannelPoly ℂ K L₀.1 (intfToEff x) ^ (α x).1 := by
        refine Finset.prod_congr rfl fun ι _ ↦ ?_
        rw [map_pow, specHom_effectiveChannelPolyAll_self]
        rfl
      rw [hprod]
      exact mul_prod_pow_eq_aeval_monomial (R := ℂ) (effectiveChannelPoly ℂ K L₀.1)
        ⟨b.1, ⟨k, Finset.mem_insert.mpr (Or.inl b.2.symm)⟩⟩
        (intfToEff : IntfEffIdx K L₀.1 → EffCoeffIdx K L₀.1) (fun ι ↦ (α ι).1)
  rw [hsum_eq] at hzero
  have hexp : Function.Injective exp := by
    rintro ⟨b₁, α₁⟩ ⟨b₂, α₂⟩ heq
    let e_b1 : EffCoeffIdx K L₀.1 := ⟨b₁.1, ⟨k, Finset.mem_insert.mpr (Or.inl b₁.2.symm)⟩⟩
    have h_at_b1 := congrArg (fun f : EffCoeffIdx K L₀.1 →₀ ℕ ↦ f e_b1) heq
    simp only [exp, Finsupp.coe_add, Pi.add_apply] at h_at_b1
    rw [finsupp_sum_apply, finsupp_sum_apply] at h_at_b1
    have hsum0 : ∀ (α : IntfEffIdx K L₀.1 → Fin η),
        (∑ ι : IntfEffIdx K L₀.1, (Finsupp.single (intfToEff ι) (α ι).1) e_b1) = 0 := fun α ↦ by
      refine Finset.sum_eq_zero fun ι _ ↦ Finsupp.single_eq_of_ne ?_
      intro heq_ι
      have hz : k = ι.1.2.1 := congrArg (fun z : EffCoeffIdx K L₀.1 ↦ z.2.1) heq_ι
      exact hkL₀ (hz ▸ ι.2)
    rw [hsum0 α₁, hsum0 α₂, add_zero, add_zero, Finsupp.single_eq_same] at h_at_b1
    have hb_eq : b₁ = b₂ := by
      by_contra hne
      have hne_pair : (⟨b₂.1, ⟨k, Finset.mem_insert.mpr (Or.inl b₂.2.symm)⟩⟩ :
          EffCoeffIdx K L₀.1) ≠ e_b1 := fun hpair ↦
        hne (Subtype.ext (congrArg Sigma.fst hpair)).symm
      rw [Finsupp.single_eq_of_ne hne_pair.symm] at h_at_b1
      exact Nat.one_ne_zero h_at_b1
    subst hb_eq
    congr 1
    refine funext fun ι ↦ Fin.ext ?_
    have h_at_ι := congrArg (fun f : EffCoeffIdx K L₀.1 →₀ ℕ ↦ f (intfToEff ι)) heq
    simp only [exp, Finsupp.coe_add, Pi.add_apply] at h_at_ι
    have hne_ι : (⟨b₁.1, ⟨k, Finset.mem_insert.mpr (Or.inl b₁.2.symm)⟩⟩ :
        EffCoeffIdx K L₀.1) ≠ intfToEff ι := fun hpair ↦ by
      have hz : k = ι.1.2.1 := congrArg (fun z : EffCoeffIdx K L₀.1 ↦ z.2.1) hpair
      exact hkL₀ (hz ▸ ι.2)
    have h1 := sum_single_apply_of_injective
      (intfToEff : IntfEffIdx K L₀.1 → EffCoeffIdx K L₀.1) intfToEff_injective
      (fun x ↦ (α₁ x).1) ι
    have h2 := sum_single_apply_of_injective
      (intfToEff : IntfEffIdx K L₀.1 → EffCoeffIdx K L₀.1) intfToEff_injective
      (fun x ↦ (α₂ x).1) ι
    rw [Finsupp.single_eq_of_ne hne_ι.symm, zero_add, zero_add, h1, h2] at h_at_ι
    exact h_at_ι
  have hli := linearIndependent_aeval_monomials (h_indep L₀) hexp
  have hcz := Fintype.linearIndependent_iff.mp hli _ hzero
  rintro ⟨⟨L, b⟩, hb⟩ α rfl
  exact hcz ⟨⟨b, hb⟩, α⟩

/-- Single-slot receiver column polynomials at node `k` are `ℂ`-linearly independent whenever the
effective channel polynomials for each interference set $\mathcal{L}$ are algebraically
independent over `ℂ`. -/
theorem linearIndependent_rxColPoly {K η : ℕ} (hK : 5 ≤ K)
    (h_indep : ∀ L : LSet K, AlgebraicIndependent ℂ (effectiveChannelPoly ℂ K L.1))
    (k : Fin K) :
    LinearIndependent ℂ (rxColPoly ℂ K η k) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  rcases j with ⟨s, α⟩ | ⟨L, β⟩
  · by_cases hkL : k ∈ s.1.1.1
    · exact False.elim ((mem_precodingPairs_valid hK s.1.1.2 s.1.2.2).1 (s.2.symm ▸ hkL))
    · exact linearIndependent_rxColPoly_sig_branch h_indep k c hc s.1.1 hkL s α rfl
  · exact linearIndependent_rxColPoly_intf_branch hK h_indep k c hc L.1 L.2 L β rfl

/-! ### 3. Disjoint-Copy Wronskian Determinant and Deterministic Specialization -/

/-- If `f : Fin N → MvPolynomial σ F` is `F`-linearly independent over a nontrivial commutative
ring `F`, then the `N × N` matrix whose `i`-th row renames `f` into the `i`-th disjoint copy
`Fin N × σ` has nonzero determinant. -/
theorem det_rename_ne_zero_of_linearIndependent {F σ : Type*} [CommRing F] [Nontrivial F]
    {N : ℕ} {f : Fin N → MvPolynomial σ F} (hf : LinearIndependent F f) :
    (Matrix.of fun i j : Fin N ↦ MvPolynomial.rename (fun s ↦ (i, s)) (f j)).det ≠ 0 := by
  induction N with
  | zero =>
    rw [Matrix.det_isEmpty]
    exact one_ne_zero
  | succ n ih =>
    intro hdet
    let eVar : Fin (n + 1) × σ ≃ (Fin n × σ) ⊕ σ :=
      { toFun := fun ⟨i, s⟩ ↦ Fin.cases (Sum.inr s) (fun i' ↦ Sum.inl (i', s)) i
        invFun := Sum.elim (fun p ↦ (p.1.succ, p.2)) (fun s ↦ (0, s))
        left_inv := fun ⟨i, s⟩ ↦ by cases i using Fin.cases <;> rfl
        right_inv := by rintro (⟨i', s⟩ | s) <;> rfl }
    let eAlg : MvPolynomial (Fin (n + 1) × σ) F ≃ₐ[F]
        MvPolynomial (Fin n × σ) (MvPolynomial σ F) :=
      (MvPolynomial.renameEquiv F eVar).trans (MvPolynomial.sumAlgEquiv F (Fin n × σ) σ)
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1) × σ) F) :=
      Matrix.of fun i j ↦ MvPolynomial.rename (fun s ↦ (i, s)) (f j)
    let M' : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin n × σ) (MvPolynomial σ F)) :=
      eAlg.toRingHom.mapMatrix M
    have hM'_det : M'.det = 0 := by
      change (eAlg.toRingHom.mapMatrix M).det = 0
      rw [← RingHom.map_det, hdet, map_zero]
    rw [Matrix.det_succ_row M' 0] at hM'_det
    have hrow0 : ∀ j : Fin (n + 1), M' 0 j = C (f j) := by
      intro j
      change eAlg (M 0 j) = C (f j)
      simp only [M, Matrix.of_apply, eAlg, AlgEquiv.trans_apply,
        MvPolynomial.renameEquiv_apply, MvPolynomial.rename_rename]
      have hcomp : (eVar ∘ fun s ↦ ((0 : Fin (n + 1)), s)) = Sum.inr := by
        ext s; simp [eVar]
      rw [hcomp]
      have hsum := congrArg (fun φ ↦ φ (f j))
        (MvPolynomial.sumAlgEquiv_comp_rename_inr F (Fin n × σ) σ)
      simpa [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', MvPolynomial.algebraMap_eq] using hsum
    let D : Fin (n + 1) → MvPolynomial (Fin n × σ) F := fun j ↦
      (Matrix.of fun i a : Fin n ↦
        MvPolynomial.rename (fun s ↦ (i, s)) (f (j.succAbove a))).det
    have hsub : ∀ j : Fin (n + 1),
        (M'.submatrix Fin.succ j.succAbove).det =
          MvPolynomial.map (C : F →+* MvPolynomial σ F) (D j) := by
      intro j
      have hmat : M'.submatrix Fin.succ j.succAbove =
          (MvPolynomial.map (C : F →+* MvPolynomial σ F)).mapMatrix
            (Matrix.of fun i a : Fin n ↦
              MvPolynomial.rename (fun s ↦ (i, s)) (f (j.succAbove a))) := by
        refine Matrix.ext fun i a ↦ ?_
        change eAlg (M i.succ (j.succAbove a)) = _
        simp only [M, Matrix.of_apply, eAlg, AlgEquiv.trans_apply,
          MvPolynomial.renameEquiv_apply, MvPolynomial.rename_rename]
        have hcomp : (eVar ∘ fun s ↦ (i.succ, s)) = Sum.inl ∘ (fun s ↦ (i, s)) := by
          ext s; simp [eVar]
        rw [hcomp, ← MvPolynomial.rename_rename]
        have hsum := congrArg
          (fun φ ↦ φ (MvPolynomial.rename (fun s ↦ (i, s)) (f (j.succAbove a))))
          (MvPolynomial.sumAlgEquiv_comp_rename_inl F (Fin n × σ) σ)
        simpa [AlgHom.comp_apply, MvPolynomial.mapAlgHom_apply] using hsum
      rw [hmat, ← RingHom.map_det]
    have hD0_ne : D 0 ≠ 0 := by
      have hf_succ : LinearIndependent F (f ∘ Fin.succ) :=
        hf.comp Fin.succ (Fin.succ_injective n)
      simpa [D, Fin.succAbove_zero] using ih hf_succ
    obtain ⟨μ, hμ⟩ : ∃ μ : (Fin n × σ) →₀ ℕ, (D 0).coeff μ ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact hD0_ne (MvPolynomial.ext _ _ fun μ ↦ by simp [hnone μ])
    have hexpand : (0 : MvPolynomial σ F) =
        ∑ j : Fin (n + 1), ((-1 : F) ^ j.1 * (D j).coeff μ) • f j := by
      have h0 := congrArg
        (fun p : MvPolynomial (Fin n × σ) (MvPolynomial σ F) ↦ p.coeff μ) hM'_det
      rw [MvPolynomial.coeff_sum] at h0
      change (∑ j : Fin (n + 1),
        ((-1 : MvPolynomial (Fin n × σ) (MvPolynomial σ F)) ^ (0 + j.1) *
          M' 0 j * (M'.submatrix Fin.succ j.succAbove).det).coeff μ) = (0 : MvPolynomial σ F) at h0
      refine h0.symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [zero_add, hrow0 j, hsub j]
      have hpow : (-1 : MvPolynomial (Fin n × σ) (MvPolynomial σ F)) ^ j.1 =
          C ((-1 : MvPolynomial σ F) ^ j.1) := by
        simp
      have hpowF : ((-1 : MvPolynomial σ F) ^ j.1) = C ((-1 : F) ^ j.1) := by
        simp
      rw [hpow, mul_comm (C ((-1 : MvPolynomial σ F) ^ j.1)) (C (f j)), ← C_mul,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, hpowF, mul_assoc, ← C_mul,
        mul_comm (f j), ← smul_eq_C_mul]
    have hzero_coeff := Fintype.linearIndependent_iff.mp hf _ hexpand.symm 0
    simp only [Fin.val_zero, pow_zero, one_mul] at hzero_coeff
    exact hμ hzero_coeff

/-- Square `iaBlockLen K η × iaBlockLen K η` polynomial matrix at receiver `k` whose `t`-th row
renames the receiver column polynomials into slot `t`. -/
def rxSquareMatrixPoly (R : Type*) [CommRing R] {K η : ℕ} (hK : 5 ≤ K) (k : Fin K) :
    Matrix (Fin (iaBlockLen K η)) (Fin (iaBlockLen K η))
      (MvPolynomial (Fin (iaBlockLen K η) × AllSchemeVar K) R) :=
  Matrix.of fun t j ↦
    MvPolynomial.rename (fun v ↦ (t, v)) (rxColPoly R K η k ((rxColEquiv hK k).symm j))

lemma rxSquareMatrixPoly_apply (R : Type*) [CommRing R] {K η : ℕ} (hK : 5 ≤ K) (k : Fin K)
    (t j : Fin (iaBlockLen K η)) :
    rxSquareMatrixPoly R hK k t j =
      MvPolynomial.rename (fun v ↦ (t, v)) (rxColPoly R K η k ((rxColEquiv hK k).symm j)) := by
  rfl

/-- Product of all receiver matrix determinants is a nonzero polynomial in the multi-slot
variables `(s, h)`. -/
theorem prod_det_rxSquareMatrixPoly_ne_zero {K η : ℕ} (hK : 5 ≤ K)
    (h_indep : ∀ L : LSet K, AlgebraicIndependent ℂ (effectiveChannelPoly ℂ K L.1)) :
    (∏ k : Fin K, (rxSquareMatrixPoly ℂ hK (η := η) k).det) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
  have hli := (linearIndependent_rxColPoly (η := η) hK h_indep k).comp
    (rxColEquiv (η := η) hK k).symm (rxColEquiv (η := η) hK k).symm.injective
  exact det_rename_ne_zero_of_linearIndependent hli

/-- Any nonzero polynomial over `ℂ` in `σ₁ ⊕ σ₂` can be specialized on `σ₁` to values
`s₀ i ∈ {(m + 1 : ℝ)⁻¹ : m : ℕ} ⊆ (0, 1]` while preserving nonvanishing in `MvPolynomial σ₂ ℂ`. -/
theorem exists_unitInv_eval_ne_zero {σ₁ σ₂ : Type*}
    (P : MvPolynomial (σ₁ ⊕ σ₂) ℂ) (hP : P ≠ 0) :
    ∃ (s₀ : σ₁ → ℝ) (Q : MvPolynomial σ₂ ℂ),
      (∀ i, 0 < s₀ i ∧ s₀ i ≤ 1) ∧ Q ≠ 0 ∧
      ∀ h : σ₂ → ℂ,
        MvPolynomial.eval h Q = MvPolynomial.eval (Sum.elim (fun i ↦ (s₀ i : ℂ)) h) P := by
  classical
  let eAlg : MvPolynomial (σ₁ ⊕ σ₂) ℂ ≃ₐ[ℂ] MvPolynomial σ₂ (MvPolynomial σ₁ ℂ) :=
    (MvPolynomial.renameEquiv ℂ (Equiv.sumComm σ₁ σ₂)).trans (MvPolynomial.sumAlgEquiv ℂ σ₂ σ₁)
  let R := eAlg P
  have hR : R ≠ 0 := fun h ↦ hP (eAlg.injective (h.trans (map_zero eAlg).symm))
  have hsupp : R.support.Nonempty := MvPolynomial.support_nonempty.mpr hR
  obtain ⟨μ, hμ⟩ := hsupp
  let c : MvPolynomial σ₁ ℂ := R.coeff μ
  have hc : c ≠ 0 := MvPolynomial.mem_support_iff.mp hμ
  let T : Set ℂ := Set.range fun m : ℕ ↦ ((m + 1 : ℝ)⁻¹ : ℂ)
  have hT_inf : T.Infinite := by
    refine Set.infinite_range_of_injective fun m₁ m₂ heq ↦ ?_
    have hre : (m₁ + 1 : ℝ)⁻¹ = (m₂ + 1 : ℝ)⁻¹ :=
      Complex.ofReal_injective (by simpa [Complex.ofReal_inv] using heq)
    have hnat : (m₁ + 1 : ℝ) = (m₂ + 1 : ℝ) := inv_inj.mp hre
    exact Nat.cast_injective (add_right_cancel hnat)
  have h_exists : ∃ v ∈ Set.pi Set.univ (fun _ : σ₁ ↦ T), MvPolynomial.eval v c ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hc (MvPolynomial.funext_set (fun _ ↦ T) (fun _ ↦ hT_inf) hnone)
  obtain ⟨v, hvT, hvc⟩ := h_exists
  have hchoice : ∀ i : σ₁, ∃ m : ℕ, ((m + 1 : ℝ)⁻¹ : ℂ) = v i := fun i ↦
    hvT i (Set.mem_univ i)
  choose m hm using hchoice
  let s₀ : σ₁ → ℝ := fun i ↦ (m i + 1 : ℝ)⁻¹
  let Q : MvPolynomial σ₂ ℂ := MvPolynomial.map (MvPolynomial.eval v) R
  refine ⟨s₀, Q, fun i ↦ ?_, ?_, fun h ↦ ?_⟩
  · have hm_pos : (0 : ℝ) < (m i + 1 : ℝ) := by positivity
    have hm_ge : (1 : ℝ) ≤ (m i + 1 : ℝ) := by exact_mod_cast Nat.succ_pos (m i) |>.nat_succ_le
    exact ⟨inv_pos.mpr hm_pos, inv_le_one_of_one_le₀ hm_ge⟩
  · intro hQ0
    apply hvc
    have hcoeff := congrArg (fun q : MvPolynomial σ₂ ℂ ↦ q.coeff μ) hQ0
    simpa [Q, MvPolynomial.coeff_map, c] using hcoeff
  · have hcomp :
        (MvPolynomial.eval₂Hom (MvPolynomial.eval v) h).comp eAlg.toRingHom =
          (MvPolynomial.eval (Sum.elim (fun i ↦ (s₀ i : ℂ)) h)) := by
      refine MvPolynomial.ringHom_ext (fun z ↦ by simp [eAlg]) ?_
      rintro (i | j)
      · simp [eAlg, s₀, ← hm i]
      · simp [eAlg]
    have h1 : MvPolynomial.eval h Q =
        MvPolynomial.eval₂Hom (MvPolynomial.eval v) h R :=
      MvPolynomial.eval_map (MvPolynomial.eval v) h R
    have h2 := congrArg (fun f ↦ f P) hcomp
    simpa [R] using h1.trans h2

end Papers.arxiv_2601_11844
