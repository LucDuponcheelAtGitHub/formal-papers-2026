module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengzhen Ke, Liang Feng Zhang, Huaxiong
   Wang, Li-Ping Wang, "Efficient DPF-based Error-Detecting Information-Theoretic Private
   Information Retrieval Over Rings", arXiv:2604.00411 (v1), https://arxiv.org/abs/2604.00411v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_00411.Preliminaries
public import Mathlib.Data.Nat.Log

import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Key Ring-Based itED-PIR for Binary Databases

This module formalizes Section 3 of Ke, Zhang, Wang, and Wang
(`arXiv:2604.00411v1`):

1. **Construction**: `ringEDPIR dpf`, an `ℓ`-server single-DPF-key
   itED-PIR scheme over the prime-power residue ring `ZMod (p ^ τ)` for binary databases
   `Fin n → Bool`.
2. **Correctness**: `ringEDPIR_isCorrect`, proving that `ringEDPIR dpf`
   is correct whenever `1 ≤ τ` and `dpf` is correct.
3. **Privacy**: `ringEDPIR_isPerfectPrivate`,
   `ringEDPIR_isStatisticallyPrivateWith`, and `ringEDPIR_isStatisticallyPrivate`, showing that
   `ringEDPIR dpf` inherits both perfect and statistical `t`-privacy from `dpf`.
4. **Verifiability**:
   `ringEDPIR_offset_falseAcceptance_le` bounding the false-acceptance probability under fixed
   non-zero offsets by `(p ^ τ - p ^ (τ - 1))⁻¹`, `ringEDPIR_isVerifiable_of_perfectPrivate`
   establishing `(t, (p ^ τ - p ^ (τ - 1))⁻¹)`-verifiability when `dpf` is perfectly `t`-private,
   and `ringEDPIR_isVerifiable_of_statisticallyPrivateWith` establishing
   `(t, (p ^ τ - p ^ (τ - 1))⁻¹ + δ lam)`-verifiability under statistical `t`-privacy.
5. **Communication complexity**: `ringEDPIR_queryComplexity`, `ringEDPIR_ansComplexity`,
   `ringEDPIR_ansBitLen_le`, and `ringEDPIR_commComplexity`.

## Main declarations

- `Papers.arxiv_2604_00411.ringEDPIR`
- `Papers.arxiv_2604_00411.ringEDPIR_isCorrect`
- `Papers.arxiv_2604_00411.ringEDPIR_isPerfectPrivate`
- `Papers.arxiv_2604_00411.ringEDPIR_isStatisticallyPrivateWith`
- `Papers.arxiv_2604_00411.ringEDPIR_isStatisticallyPrivate`
- `Papers.arxiv_2604_00411.card_units_zmod_prime_pow`
- `Papers.arxiv_2604_00411.ringEDPIR_offset_falseAcceptance_le`
- `Papers.arxiv_2604_00411.ringEDPIR_isVerifiable_of_perfectPrivate`
- `Papers.arxiv_2604_00411.ringEDPIR_isVerifiable_of_statisticallyPrivateWith`
- `Papers.arxiv_2604_00411.ringEDPIR_queryComplexity`
- `Papers.arxiv_2604_00411.ringEDPIR_ansComplexity`
- `Papers.arxiv_2604_00411.ringEDPIR_commComplexity`

## Source correspondence

- `arxiv_ver.tex` (Section 3, Theorems 1–4, Lemma 1, Fig. 3).

## Formalization Notes

- For Theorem 3 (`arxiv_ver.tex:725-727`), the paper states `(t, |R*|⁻¹)`-verifiability
  assuming `Π` is `t`-private without distinguishing perfect from statistical `t`-privacy. When `Π`
  is perfectly `t`-private, `ringEDPIR_isVerifiable_of_perfectPrivate` achieves exact bound
  `|R*|⁻¹`; when `Π` is only statistically `t`-private with distance `δ(λ)`,
  `ringEDPIR_isVerifiable_of_statisticallyPrivateWith` achieves `|R*|⁻¹ + δ(λ)` (see
  `README.md#formalization-notes`).
-/

public section

open scoped ENNReal BigOperators

namespace Papers.arxiv_2604_00411

/-! ### Single-Key Ring-Based itED-PIR Construction (Fig. 3) -/

section Construction

private lemma mem_dpf_support_of_mem_bind_pure {ℓ n : ℕ} {G Key Aux : Type*}
    {μ : PMF Aux} {f : Aux → Fin n → G} {dpf : ItDPFScheme ℓ n G Key} {lam : ℕ}
    {p : (Fin ℓ → Key) × Aux}
    (hp : p ∈ (μ.bind fun β ↦ (dpf.gen lam (f β)).bind fun k ↦ PMF.pure (k, β)).support) :
    p.1 ∈ (dpf.gen lam (f p.2)).support := by
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hp
  obtain ⟨β, _, k, hk, rfl⟩ := hp
  exact hk

/-- Single-key `ℓ`-server itED-PIR scheme `Γ = (Que, Ans, Rec)` over the residue ring
`ZMod (p ^ τ)` constructed from an itDPF scheme `dpf` with output group `(ZMod (p ^ τ), +)`
(Fig. 3). Each query consists of a single itDPF key for `f_{α, β}` with `β ← (ZMod (p ^ τ))ˣ`,
and answers are concretely encoded as `Nat.clog 2 (p ^ τ)`-bit strings via `zmodEncode`. -/
@[expose] noncomputable def ringEDPIR {ℓ n p τ : ℕ} [Fact p.Prime] {Key : Type*}
    (dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key) :
    ItEDPIRScheme ℓ n Bool Key (ZMod (p ^ τ)) (ZMod (p ^ τ))ˣ where
  que lam α :=
    (PMF.uniformFintype (ZMod (p ^ τ))ˣ).bind fun β ↦
      (dpf.gen lam (pointFunction n α (β : ZMod (p ^ τ)))).bind fun k ↦
        PMF.pure (k, β)
  ans x q j :=
    ∑ i : Fin n, (if x i then (1 : ZMod (p ^ τ)) else 0) * dpf.eval j q i
  reconstruct a β :=
    let rAgg : ZMod (p ^ τ) := ∑ j : Fin ℓ, a j
    let u : ZMod (p ^ τ) := (β⁻¹ : (ZMod (p ^ τ))ˣ) * rAgg
    if u = 0 then some false else if u = 1 then some true else none
  encodeQuery := dpf.encodeKey
  encodeQuery_injective := dpf.encodeKey_injective
  encodeAns := zmodEncode (p ^ τ)
  encodeAns_injective := zmodEncode_injective (p ^ τ)
  queryBitLen_bdd lam := by
    rcases dpf.keyBitLen_bdd lam with ⟨B, hB⟩
    refine ⟨B, ?_⟩
    rintro m ⟨α, q, j, hq, rfl⟩
    exact hB ⟨pointFunction n α (q.2 : ZMod (p ^ τ)), q.1, j,
      mem_dpf_support_of_mem_bind_pure hq, rfl⟩
  ansBitLen_bdd lam := by
    refine ⟨Nat.clog 2 (p ^ τ), ?_⟩
    rintro m ⟨x, α, q, j, _, rfl⟩
    simp [zmodEncode_length]

/-- Unfolding lemma for `(ringEDPIR dpf).que`. -/
@[simp]
theorem ringEDPIR_que {ℓ n p τ : ℕ} [Fact p.Prime] {Key : Type*}
    (dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key) (lam : ℕ) (α : Fin n) :
    (ringEDPIR dpf).que lam α =
      (PMF.uniformFintype (ZMod (p ^ τ))ˣ).bind fun β ↦
        (dpf.gen lam (pointFunction n α (β : ZMod (p ^ τ)))).bind fun k ↦
          PMF.pure (k, β) := rfl

/-- Unfolding lemma for `(ringEDPIR dpf).ans`. -/
@[simp]
theorem ringEDPIR_ans {ℓ n p τ : ℕ} [Fact p.Prime] {Key : Type*}
    (dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key) (x : Fin n → Bool) (q : Key) (j : Fin ℓ) :
    (ringEDPIR dpf).ans x q j =
      ∑ i : Fin n, (if x i then (1 : ZMod (p ^ τ)) else 0) * dpf.eval j q i := rfl

/-- Unfolding lemma for `(ringEDPIR dpf).reconstruct`. -/
@[simp]
theorem ringEDPIR_reconstruct {ℓ n p τ : ℕ} [Fact p.Prime] {Key : Type*}
    (dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key) (a : Fin ℓ → ZMod (p ^ τ))
    (β : (ZMod (p ^ τ))ˣ) :
    (ringEDPIR dpf).reconstruct a β =
      if (((β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) * ∑ j : Fin ℓ, a j) = 0 then some false
      else if (((β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) * ∑ j : Fin ℓ, a j) = 1 then some true
      else none := rfl

/-- Unfolding lemma for `(ringEDPIR dpf).encodeQuery`. -/
@[simp]
theorem ringEDPIR_encodeQuery {ℓ n p τ : ℕ} [Fact p.Prime] {Key : Type*}
    (dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key) (q : Key) :
    (ringEDPIR dpf).encodeQuery q = dpf.encodeKey q := rfl

/-- Unfolding lemma for `(ringEDPIR dpf).encodeAns`. -/
@[simp]
theorem ringEDPIR_encodeAns {ℓ n p τ : ℕ} [Fact p.Prime] {Key : Type*}
    (dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key) (a : ZMod (p ^ τ)) :
    (ringEDPIR dpf).encodeAns a = zmodEncode (p ^ τ) a := rfl

/-- Per-server query bit-length in `ringEDPIR dpf` is bounded by `dpf.keyBitLen lam`. -/
theorem ringEDPIR_queryBitLen_le {ℓ n p τ : ℕ} [Fact p.Prime] {Key : Type*}
    (dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key) (lam : ℕ) (α : Fin n) (j : Fin ℓ) :
    (ringEDPIR dpf).queryBitLen lam α j ≤ dpf.keyBitLen lam := by
  apply csSup_le'
  rintro m ⟨q, hq, rfl⟩
  exact dpf.encodeKey_length_le_keyBitLen lam α (q.2 : ZMod (p ^ τ)) q.1 j
    (mem_dpf_support_of_mem_bind_pure hq)

/-- Per-server query bit-length in `ringEDPIR dpf` equals `dpf.keyBitLen lam` when every key
generated for `(lam, α, j)` has constant encoded bit-length `dpf.keyBitLen lam`. -/
theorem ringEDPIR_queryBitLen {ℓ n p τ : ℕ} [Fact p.Prime] {Key : Type*}
    (dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key) (lam : ℕ) (α : Fin n) (j : Fin ℓ)
    (hconst : ∀ (β : (ZMod (p ^ τ))ˣ) (k : Fin ℓ → Key),
      k ∈ (dpf.gen lam (pointFunction n α (β : ZMod (p ^ τ)))).support →
        (dpf.encodeKey (k j)).length = dpf.keyBitLen lam) :
    (ringEDPIR dpf).queryBitLen lam α j = dpf.keyBitLen lam := by
  rcases ((ringEDPIR dpf).que lam α).support_nonempty with ⟨q₀, hq₀⟩
  have hk₀ := mem_dpf_support_of_mem_bind_pure hq₀
  have hmem : dpf.keyBitLen lam ∈
      { m : ℕ | ∃ q ∈ ((ringEDPIR dpf).que lam α).support,
        m = ((ringEDPIR dpf).encodeQuery (q.1 j)).length } :=
    ⟨q₀, hq₀, (hconst q₀.2 q₀.1 hk₀).symm⟩
  exact le_antisymm (ringEDPIR_queryBitLen_le dpf lam α j)
    (le_csSup ((ringEDPIR dpf).queryBitLen_local_bdd lam α j) hmem)

/-- Per-server answer bit-length in `ringEDPIR dpf` equals `Nat.clog 2 (p ^ τ)`. -/
@[simp]
theorem ringEDPIR_ansBitLen {ℓ n p τ : ℕ} [Fact p.Prime] {Key : Type*}
    (dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key) (lam : ℕ) (x : Fin n → Bool) (α : Fin n)
    (j : Fin ℓ) :
    (ringEDPIR dpf).ansBitLen lam x α j = Nat.clog 2 (p ^ τ) := by
  rcases ((ringEDPIR dpf).que lam α).support_nonempty with ⟨q₀, hq₀⟩
  have hmem : Nat.clog 2 (p ^ τ) ∈
      { m : ℕ | ∃ q ∈ (ringEDPIR dpf).que lam α |>.support,
        m = ((ringEDPIR dpf).encodeAns ((ringEDPIR dpf).ans x (q.1 j) j)).length } :=
    ⟨q₀, hq₀, by simp only [ringEDPIR_encodeAns, zmodEncode_length]⟩
  refine le_antisymm ?_ (le_csSup ((ringEDPIR dpf).ansBitLen_local_bdd lam x α j) hmem)
  apply csSup_le'
  rintro m ⟨q, _, rfl⟩
  simp only [ringEDPIR_encodeAns, zmodEncode_length]
  exact le_refl _

end Construction

/-! ### Correctness (Theorem 1) -/

section Correctness

/-- When `dpf` is correct and `k` lies in the support of `dpf.gen lam (pointFunction n α β)`,
the sum of honest server responses equals `β * (if x α then 1 else 0)`. -/
theorem ringEDPIR_honest_agg {ℓ n p τ : ℕ} [Fact p.Prime] {Key : Type*}
    {dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key} (hcorr : dpf.IsCorrect)
    (lam : ℕ) (x : Fin n → Bool) (α : Fin n) (β : (ZMod (p ^ τ))ˣ) (k : Fin ℓ → Key)
    (hk : k ∈ (dpf.gen lam (pointFunction n α (β : ZMod (p ^ τ)))).support) :
    ∑ j : Fin ℓ, (ringEDPIR dpf).ans x (k j) j =
      (β : ZMod (p ^ τ)) * (if x α then (1 : ZMod (p ^ τ)) else 0) := by
  calc ∑ j : Fin ℓ, (ringEDPIR dpf).ans x (k j) j
      = ∑ j : Fin ℓ, ∑ i : Fin n,
          (if x i then (1 : ZMod (p ^ τ)) else 0) * dpf.eval j (k j) i := rfl
    _ = ∑ i : Fin n, ∑ j : Fin ℓ,
          (if x i then (1 : ZMod (p ^ τ)) else 0) * dpf.eval j (k j) i := Finset.sum_comm
    _ = ∑ i : Fin n,
          (if x i then (1 : ZMod (p ^ τ)) else 0) * ∑ j : Fin ℓ, dpf.eval j (k j) i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.mul_sum]
    _ = ∑ i : Fin n,
          (if x i then (1 : ZMod (p ^ τ)) else 0) *
            pointFunction n α (β : ZMod (p ^ τ)) i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hcorr lam α (β : ZMod (p ^ τ)) k hk i]
    _ = (if x α then (1 : ZMod (p ^ τ)) else 0) * (β : ZMod (p ^ τ)) := by
        rw [Finset.sum_eq_single α]
        · simp [pointFunction_self]
        · intro i _ hi
          simp [pointFunction_of_ne n _ hi]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ α))
    _ = (β : ZMod (p ^ τ)) * (if x α then (1 : ZMod (p ^ τ)) else 0) := mul_comm _ _

/-- **Theorem 1**: For any positive integer `τ ≥ 1`, the single-key
ring-based itED-PIR scheme `ringEDPIR dpf` is correct whenever `dpf` is correct. -/
theorem ringEDPIR_isCorrect {ℓ n p τ : ℕ} [Fact p.Prime] {Key : Type*}
    {dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key} (hτ : 1 ≤ τ) (hcorr : dpf.IsCorrect) :
    (ringEDPIR dpf).IsCorrect := by
  have hp : p.Prime := Fact.out
  have hgt1 : 1 < p ^ τ := Nat.one_lt_pow (Nat.ne_of_gt hτ) hp.one_lt
  have : Fact (1 < p ^ τ) := ⟨hgt1⟩
  intro lam x α qaux hqaux
  rcases qaux with ⟨k, β⟩
  simp only [ringEDPIR_que, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
    Prod.mk.injEq] at hqaux
  obtain ⟨β', _, k', hk', rfl, rfl⟩ := hqaux
  have hagg := ringEDPIR_honest_agg hcorr lam x α β k hk'
  have hu : ((β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) *
      ∑ j : Fin ℓ, (ringEDPIR dpf).ans x (k j) j =
      if x α then (1 : ZMod (p ^ τ)) else 0 := by
    rw [hagg, ← mul_assoc, Units.inv_mul, one_mul]
  simp only [ringEDPIR_reconstruct, hu]
  cases hx : x α
  · simp
  · simp [one_ne_zero]

end Correctness

/-! ### Privacy (Theorem 2) -/

section Privacy

/-- The `T`-coalition query marginal of `ringEDPIR dpf` is the mixture of `dpf.genMarginal` over
`β ← PMF.uniformFintype (ZMod (p ^ τ))ˣ`. -/
theorem ringEDPIR_queMarginal_eq_genMarginal {ℓ n p τ : ℕ} [Fact p.Prime] {Key : Type*}
    (dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key) (T : Finset (Fin ℓ)) (lam : ℕ) (α : Fin n) :
    (ringEDPIR dpf).queMarginal T lam α =
      (PMF.uniformFintype (ZMod (p ^ τ))ˣ).bind fun β ↦
        dpf.genMarginal T lam (pointFunction n α (β : ZMod (p ^ τ))) := by
  simp only [ItEDPIRScheme.queMarginal_def, ringEDPIR_que, ItDPFScheme.genMarginal_def, PMF.map,
    PMF.bind_bind, PMF.pure_bind]
  rfl

/-- **Theorem 2 (perfect privacy)**: `ringEDPIR dpf` is perfectly
`t`-private whenever `dpf` is perfectly `t`-private. -/
theorem ringEDPIR_isPerfectPrivate {ℓ n p τ t : ℕ} [Fact p.Prime] {Key : Type*}
    {dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key} (hpriv : dpf.IsPerfectPrivate t) :
    (ringEDPIR dpf).IsPerfectPrivate t := by
  intro lam α₀ α₁ T hT
  rw [ringEDPIR_queMarginal_eq_genMarginal, ringEDPIR_queMarginal_eq_genMarginal]
  congr 1
  funext β
  exact hpriv lam α₀ α₁ (β : ZMod (p ^ τ)) (β : ZMod (p ^ τ)) T hT

/-- **Theorem 2 (quantitative statistical privacy)**: if `dpf` is
statistically `t`-private with statistical distance bound `δ`, then `ringEDPIR dpf` is
statistically `t`-private with the same bound `δ`. -/
theorem ringEDPIR_isStatisticallyPrivateWith {ℓ n p τ t : ℕ} [Fact p.Prime] {Key : Type*}
    {dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key} {δ : ℕ → ℝ}
    (hpriv : dpf.IsStatisticallyPrivateWith t δ) :
    (ringEDPIR dpf).IsStatisticallyPrivateWith t δ := by
  intro lam α₀ α₁ T hT
  rw [ringEDPIR_queMarginal_eq_genMarginal, ringEDPIR_queMarginal_eq_genMarginal]
  have h1 : pmfStatDist
      ((PMF.uniformFintype (ZMod (p ^ τ))ˣ).bind fun β ↦
        dpf.genMarginal T lam (pointFunction n α₀ (β : ZMod (p ^ τ))))
      ((PMF.uniformFintype (ZMod (p ^ τ))ˣ).bind fun β ↦
        dpf.genMarginal T lam (pointFunction n α₁ (β : ZMod (p ^ τ)))) ≤
      ∑ β : (ZMod (p ^ τ))ˣ,
        ((PMF.uniformFintype (ZMod (p ^ τ))ˣ) β).toReal *
          pmfStatDist
            (dpf.genMarginal T lam (pointFunction n α₀ (β : ZMod (p ^ τ))))
            (dpf.genMarginal T lam (pointFunction n α₁ (β : ZMod (p ^ τ)))) :=
    pmfStatDist_bind_fintype_le _ _ _
  have h2 : ∑ β : (ZMod (p ^ τ))ˣ,
      ((PMF.uniformFintype (ZMod (p ^ τ))ˣ) β).toReal *
        pmfStatDist
          (dpf.genMarginal T lam (pointFunction n α₀ (β : ZMod (p ^ τ))))
          (dpf.genMarginal T lam (pointFunction n α₁ (β : ZMod (p ^ τ)))) ≤
      ∑ β : (ZMod (p ^ τ))ˣ, ((PMF.uniformFintype (ZMod (p ^ τ))ˣ) β).toReal * δ lam := by
    refine Finset.sum_le_sum fun β _ ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (hpriv lam α₀ α₁ (β : ZMod (p ^ τ)) (β : ZMod (p ^ τ)) T hT) ENNReal.toReal_nonneg
  have hsum1 : ∑ β : (ZMod (p ^ τ))ˣ, ((PMF.uniformFintype (ZMod (p ^ τ))ˣ) β).toReal = 1 :=
    (PMF.uniformFintype (ZMod (p ^ τ))ˣ).isProbDist_toProbDist.sum_eq_one
  calc pmfStatDist _ _
      ≤ ∑ β : (ZMod (p ^ τ))ˣ, ((PMF.uniformFintype (ZMod (p ^ τ))ˣ) β).toReal * δ lam :=
        h1.trans h2
    _ = (∑ β : (ZMod (p ^ τ))ˣ, ((PMF.uniformFintype (ZMod (p ^ τ))ˣ) β).toReal) * δ lam :=
        (Finset.sum_mul _ _ _).symm
    _ = δ lam := by rw [hsum1, one_mul]

/-- **Theorem 2 (statistical privacy)**: `ringEDPIR dpf` is statistically
`t`-private whenever `dpf` is statistically `t`-private. -/
theorem ringEDPIR_isStatisticallyPrivate {ℓ n p τ t : ℕ} [Fact p.Prime] {Key : Type*}
    {dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key}
    (hpriv : dpf.IsStatisticallyPrivate t) :
    (ringEDPIR dpf).IsStatisticallyPrivate t := by
  obtain ⟨δ, hneg, hstat⟩ := hpriv
  exact ⟨δ, hneg, ringEDPIR_isStatisticallyPrivateWith hstat⟩

end Privacy

/-! ### Unit Group Cardinality and Verifiability (Lemma 1 & Theorem 3) -/

section Verifiability

/-- Euler's totient formula for the unit group of `ZMod (p ^ τ)` when `p` is prime and `1 ≤ τ`:
`|(ZMod (p ^ τ))ˣ| = p ^ τ - p ^ (τ - 1)`. -/
theorem card_units_zmod_prime_pow (p τ : ℕ) [Fact p.Prime] (hτ : 1 ≤ τ) :
    Fintype.card (ZMod (p ^ τ))ˣ = p ^ τ - p ^ (τ - 1) := by
  have hp : p.Prime := Fact.out
  rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow hp hτ, Nat.mul_sub_left_distrib,
    mul_one, ← Nat.pow_succ]
  congr 2
  omega

/-- For `b : Bool`, the element `1 - 2 * (if b then 1 else 0)` in `ZMod (p ^ τ)` is either `1` or
`-1`, hence is a unit. -/
theorem one_sub_two_bit_isUnit (p τ : ℕ) (b : Bool) :
    IsUnit (1 - 2 * (if b then (1 : ZMod (p ^ τ)) else 0)) := by
  cases b
  · simp
  · norm_num

/-- In any finite commutative ring `R`, for a unit `u : Rˣ` and any element `Δ : R`, the linear
equation `(u : R) * (β : R) - Δ = 0` has at most one solution `β : Rˣ`. -/
theorem card_filter_unit_mul_sub_eq_zero_le {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (u : Rˣ) (Δ : R) :
    (Finset.univ.filter fun β : Rˣ ↦ (u : R) * (β : R) - Δ = 0).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun β₁ h₁ β₂ h₂ ↦ ?_
  rw [Finset.mem_filter] at h₁ h₂
  have heq₁ : (u : R) * (β₁ : R) = Δ := sub_eq_zero.mp h₁.2
  have heq₂ : (u : R) * (β₂ : R) = Δ := sub_eq_zero.mp h₂.2
  have hmul : (u : R) * (β₁ : R) = (u : R) * (β₂ : R) := heq₁.trans heq₂.symm
  have hval : (β₁ : R) = (β₂ : R) := by
    calc (β₁ : R) = ((u⁻¹ : Rˣ) : R) * ((u : R) * (β₁ : R)) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ((u⁻¹ : Rˣ) : R) * ((u : R) * (β₂ : R)) := by rw [hmul]
      _ = (β₂ : R) := by rw [← mul_assoc, Units.inv_mul, one_mul]
  exact Units.ext hval

/-- Sampling `β` uniformly from `Rˣ` satisfies `(u : R) * (β : R) - Δ = 0` with probability at
most `|Rˣ|⁻¹`. -/
theorem prob_uniform_unit_linear_eq_zero_le {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (u : Rˣ) (Δ : R) :
    (((PMF.uniformFintype Rˣ).bind fun β ↦
      PMF.pure (decide ((u : R) * (β : R) - Δ = 0))) true).toReal ≤
      (Fintype.card Rˣ : ℝ)⁻¹ := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · have hsum : ∑ β : Rˣ, ((PMF.uniformFintype Rˣ) β *
        PMF.pure (decide ((u : R) * (β : R) - Δ = 0)) true).toReal =
        ((Finset.univ.filter fun β : Rˣ ↦ (u : R) * (β : R) - Δ = 0).card : ℝ) *
          (Fintype.card Rˣ : ℝ)⁻¹ := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      by_cases hβ : (u : R) * (β : R) - Δ = 0
      · simp [hβ, PMF.uniformFintype_apply]
      · simp [hβ]
    rw [hsum]
    have hcard : ((Finset.univ.filter fun β : Rˣ ↦ (u : R) * (β : R) - Δ = 0).card : ℝ) ≤ 1 := by
      exact_mod_cast card_filter_unit_mul_sub_eq_zero_le u Δ
    calc ((Finset.univ.filter fun β : Rˣ ↦ (u : R) * (β : R) - Δ = 0).card : ℝ) *
          (Fintype.card Rˣ : ℝ)⁻¹
        ≤ 1 * (Fintype.card Rˣ : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (Fintype.card Rˣ : ℝ)⁻¹ := one_mul _
  · intro β _
    exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

/-- Algebraic characterization of false acceptance in `ringEDPIR`: when honest responses sum to
`β * bit`, adding offset `Δ` causes `reconstruct` to return `some (!bit)` if and only if
`Δ ≠ 0` and `(1 - 2 * bit) * β - Δ = 0`. -/
private lemma ringEDPIR_false_accept_iff {ℓ n p τ : ℕ} [Fact p.Prime] {Key : Type*}
    (dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key) (hτ : 1 ≤ τ) (b : Bool)
    (β : (ZMod (p ^ τ))ˣ) (a' : Fin ℓ → ZMod (p ^ τ)) (Δ : ZMod (p ^ τ))
    (hsum : ∑ j : Fin ℓ, a' j =
      (β : ZMod (p ^ τ)) * (if b then (1 : ZMod (p ^ τ)) else 0) + Δ) :
    ((ringEDPIR dpf).reconstruct a' β ≠ some b ∧ (ringEDPIR dpf).reconstruct a' β ≠ none) ↔
      (Δ ≠ 0 ∧ (1 - 2 * (if b then (1 : ZMod (p ^ τ)) else 0)) * (β : ZMod (p ^ τ)) - Δ = 0) := by
  have hp : p.Prime := Fact.out
  have hgt1 : 1 < p ^ τ := Nat.one_lt_pow (Nat.ne_of_gt hτ) hp.one_lt
  have : Fact (1 < p ^ τ) := ⟨hgt1⟩
  have hu : ((β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) * ∑ j : Fin ℓ, a' j =
      (if b then (1 : ZMod (p ^ τ)) else 0) +
        ((β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) * Δ := by
    rw [hsum, mul_add, ← mul_assoc, Units.inv_mul, one_mul]
  simp only [ringEDPIR_reconstruct, hu]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, mul_zero, sub_zero, one_mul]
    split_ifs with h0 h1
    · simp only [ne_eq, not_true_eq_false, reduceCtorEq, false_and, false_iff, not_and]
      intro _ hβΔ
      have : Δ = (β : ZMod (p ^ τ)) := (sub_eq_zero.mp hβΔ).symm
      rw [this, Units.inv_mul] at h0
      exact one_ne_zero h0
    · simp only [ne_eq, Option.some.injEq, Bool.true_eq_false, not_false_eq_true, reduceCtorEq,
        and_self, true_iff]
      have hΔ : Δ = (β : ZMod (p ^ τ)) := by
        calc Δ = (β : ZMod (p ^ τ)) * (((β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) * Δ) := by
              rw [← mul_assoc, Units.mul_inv, one_mul]
          _ = (β : ZMod (p ^ τ)) * 1 := by rw [h1]
          _ = (β : ZMod (p ^ τ)) := mul_one _
      exact ⟨hΔ ▸ β.ne_zero, sub_eq_zero.mpr hΔ.symm⟩
    · simp only [ne_eq, reduceCtorEq, not_false_eq_true, not_true_eq_false, and_false, false_iff,
        not_and]
      intro _ hβΔ
      have : Δ = (β : ZMod (p ^ τ)) := (sub_eq_zero.mp hβΔ).symm
      rw [this, Units.inv_mul] at h1
      exact h1 rfl
  · simp only [↓reduceIte]
    split_ifs with h0 h1
    · simp only [ne_eq, Option.some.injEq, Bool.false_eq_true, not_false_eq_true, reduceCtorEq,
        and_self, true_iff]
      have hΔ : Δ = -(β : ZMod (p ^ τ)) := by
        have hinvΔ : ((β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) * Δ = -1 :=
          eq_neg_of_add_eq_zero_right h0
        calc Δ = (β : ZMod (p ^ τ)) * (((β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) * Δ) := by
              rw [← mul_assoc, Units.mul_inv, one_mul]
          _ = (β : ZMod (p ^ τ)) * (-1) := by rw [hinvΔ]
          _ = -(β : ZMod (p ^ τ)) := mul_neg_one _
      refine ⟨?_, ?_⟩
      · rw [hΔ]
        exact neg_ne_zero.mpr β.ne_zero
      · rw [hΔ]
        ring
    · simp only [ne_eq, not_true_eq_false, reduceCtorEq, false_and, false_iff, not_and]
      intro _ hβΔ
      have hΔ : Δ = -(β : ZMod (p ^ τ)) := by
        calc Δ = (1 - 2 * (1 : ZMod (p ^ τ))) * (β : ZMod (p ^ τ)) := (sub_eq_zero.mp hβΔ).symm
          _ = -(β : ZMod (p ^ τ)) := by ring
      have h1' : ((β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) * Δ = 0 := by linear_combination h1
      rw [hΔ, mul_neg, Units.inv_mul, neg_eq_zero] at h1'
      exact absurd h1' one_ne_zero
    · simp only [ne_eq, reduceCtorEq, not_false_eq_true, not_true_eq_false, and_false, false_iff,
        not_and]
      intro _ hβΔ
      have hΔ : Δ = -(β : ZMod (p ^ τ)) := by
        calc Δ = (1 - 2 * (1 : ZMod (p ^ τ))) * (β : ZMod (p ^ τ)) := (sub_eq_zero.mp hβΔ).symm
          _ = -(β : ZMod (p ^ τ)) := by ring
      rw [hΔ, mul_neg, Units.inv_mul, add_neg_cancel] at h0
      exact h0 rfl

/-- **Lemma 1**: For any fixed non-zero tampering offsets
`Δ : Fin ℓ → ZMod (p ^ τ)` supported on a coalition `T` (`|T| ≤ t`, `∑ j, Δ j ≠ 0`), the
probability that `ringEDPIR dpf` outputs a valid bit distinct from `x α` is at most
`(p ^ τ - p ^ (τ - 1))⁻¹`. -/
theorem ringEDPIR_offset_falseAcceptance_le {ℓ n p τ t : ℕ} [Fact p.Prime] {Key : Type*}
    {dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key} (hτ : 1 ≤ τ) (hcorr : dpf.IsCorrect)
    (lam : ℕ) (x : Fin n → Bool) (α : Fin n) (T : Finset (Fin ℓ)) (_hT : T.card ≤ t)
    (Δ : Fin ℓ → ZMod (p ^ τ)) (_hsupp : ∀ j ∉ T, Δ j = 0) (hΔ : ∑ j : Fin ℓ, Δ j ≠ 0) :
    (((ringEDPIR dpf).que lam α).bind (fun qaux ↦
      let a' : Fin ℓ → ZMod (p ^ τ) := fun j ↦ (ringEDPIR dpf).ans x (qaux.1 j) j + Δ j
      let y := (ringEDPIR dpf).reconstruct a' qaux.2
      PMF.pure (decide (y ≠ some (x α) ∧ y ≠ none))) true).toReal ≤
      ((p ^ τ - p ^ (τ - 1) : ℕ) : ℝ)⁻¹ := by
  have hp : p.Prime := Fact.out
  have hgt1 : 1 < p ^ τ := Nat.one_lt_pow (Nat.ne_of_gt hτ) hp.one_lt
  have : Fact (1 < p ^ τ) := ⟨hgt1⟩
  let u : (ZMod (p ^ τ))ˣ := (one_sub_two_bit_isUnit p τ (x α)).unit
  have hinner : ∀ β : (ZMod (p ^ τ))ˣ,
      ((dpf.gen lam (pointFunction n α (β : ZMod (p ^ τ)))).bind fun k ↦
        let a' : Fin ℓ → ZMod (p ^ τ) := fun j ↦ (ringEDPIR dpf).ans x (k j) j + Δ j
        let y := (ringEDPIR dpf).reconstruct a' β
        PMF.pure (decide (y ≠ some (x α) ∧ y ≠ none))) true =
      PMF.pure (decide ((u : ZMod (p ^ τ)) * (β : ZMod (p ^ τ)) - ∑ j : Fin ℓ, Δ j = 0)) true := by
    intro β
    rw [PMF.bind_apply]
    have heq : (fun k ↦ dpf.gen lam (pointFunction n α (β : ZMod (p ^ τ))) k *
        PMF.pure (decide (let a' : Fin ℓ → ZMod (p ^ τ) :=
            fun j ↦ (ringEDPIR dpf).ans x (k j) j + Δ j
          let y := (ringEDPIR dpf).reconstruct a' β
          y ≠ some (x α) ∧ y ≠ none)) true) =
        fun k ↦ dpf.gen lam (pointFunction n α (β : ZMod (p ^ τ))) k *
          PMF.pure (decide
            ((u : ZMod (p ^ τ)) * (β : ZMod (p ^ τ)) - ∑ j : Fin ℓ, Δ j = 0)) true := by
      ext k
      by_cases hk : k ∈ (dpf.gen lam (pointFunction n α (β : ZMod (p ^ τ)))).support
      · have hsum : ∑ j : Fin ℓ, ((ringEDPIR dpf).ans x (k j) j + Δ j) =
            (β : ZMod (p ^ τ)) * (if x α then (1 : ZMod (p ^ τ)) else 0) + ∑ j : Fin ℓ, Δ j := by
          rw [Finset.sum_add_distrib, ringEDPIR_honest_agg hcorr lam x α β k hk]
        have hiff := ringEDPIR_false_accept_iff dpf hτ (x α) β
          (fun j ↦ (ringEDPIR dpf).ans x (k j) j + Δ j) (∑ j : Fin ℓ, Δ j) hsum
        have huval : (u : ZMod (p ^ τ)) = 1 - 2 * (if x α then (1 : ZMod (p ^ τ)) else 0) := rfl
        by_cases hcond : (u : ZMod (p ^ τ)) * (β : ZMod (p ^ τ)) - ∑ j : Fin ℓ, Δ j = 0
        · have hleft : (ringEDPIR dpf).reconstruct
              (fun j ↦ (ringEDPIR dpf).ans x (k j) j + Δ j) β ≠ some (x α) ∧
              (ringEDPIR dpf).reconstruct
              (fun j ↦ (ringEDPIR dpf).ans x (k j) j + Δ j) β ≠ none :=
            hiff.mpr ⟨hΔ, huval ▸ hcond⟩
          have hdec : decide ((ringEDPIR dpf).reconstruct
              (fun j ↦ (ringEDPIR dpf).ans x (k j) j + Δ j) β ≠ some (x α) ∧
              (ringEDPIR dpf).reconstruct
              (fun j ↦ (ringEDPIR dpf).ans x (k j) j + Δ j) β ≠ none) = true :=
            decide_eq_true hleft
          rw [hdec, decide_eq_true hcond]
        · have hleft : ¬ ((ringEDPIR dpf).reconstruct
              (fun j ↦ (ringEDPIR dpf).ans x (k j) j + Δ j) β ≠ some (x α) ∧
              (ringEDPIR dpf).reconstruct
              (fun j ↦ (ringEDPIR dpf).ans x (k j) j + Δ j) β ≠ none) :=
            fun hl ↦ hcond (huval ▸ (hiff.mp hl).2)
          have hdec : decide ((ringEDPIR dpf).reconstruct
              (fun j ↦ (ringEDPIR dpf).ans x (k j) j + Δ j) β ≠ some (x α) ∧
              (ringEDPIR dpf).reconstruct
              (fun j ↦ (ringEDPIR dpf).ans x (k j) j + Δ j) β ≠ none) = false :=
            decide_eq_false hleft
          rw [hdec, decide_eq_false hcond]
      · rw [PMF.mem_support_iff, not_not] at hk
        simp [hk]
    rw [heq, ENNReal.tsum_mul_right, (dpf.gen lam (pointFunction n α (β : ZMod (p ^ τ)))).tsum_coe,
      one_mul]
  have houter : (((ringEDPIR dpf).que lam α).bind (fun qaux ↦
      let a' : Fin ℓ → ZMod (p ^ τ) := fun j ↦ (ringEDPIR dpf).ans x (qaux.1 j) j + Δ j
      let y := (ringEDPIR dpf).reconstruct a' qaux.2
      PMF.pure (decide (y ≠ some (x α) ∧ y ≠ none))) true) =
      ((PMF.uniformFintype (ZMod (p ^ τ))ˣ).bind fun β ↦
        PMF.pure (decide
          ((u : ZMod (p ^ τ)) * (β : ZMod (p ^ τ)) - ∑ j : Fin ℓ, Δ j = 0))) true := by
    simp only [ringEDPIR_que, PMF.bind_bind, PMF.pure_bind]
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun β ↦ ?_
    rw [hinner β]
  rw [houter, ← card_units_zmod_prime_pow p τ hτ]
  exact prob_uniform_unit_linear_eq_zero_le u (∑ j : Fin ℓ, Δ j)

/-- Sum rearrangement separating a subset `V : Finset α` from `Finset.univ`. -/
private lemma sum_ite_mem_eq_sum_add_sub {α M : Type*} [Fintype α] [DecidableEq α]
    [AddCommGroup M] (V : Finset α) (f : V → M) (g : α → M) :
    (∑ j : α, if hj : j ∈ V then f ⟨j, hj⟩ else g j) =
      (∑ j : α, g j) + ∑ j : V, (f j - g j.1) := by
  have hpoint : ∀ j : α, (if hj : j ∈ V then f ⟨j, hj⟩ else g j) =
      g j + if hj : j ∈ V then f ⟨j, hj⟩ - g j else 0 := by
    intro j
    by_cases hj : j ∈ V <;> simp [hj]
  simp_rw [hpoint, Finset.sum_add_distrib]
  congr 1
  let h' : α → M := fun j ↦ if hj : j ∈ V then f ⟨j, hj⟩ - g j else 0
  have h1 : (∑ j : α, if hj : j ∈ V then f ⟨j, hj⟩ - g j else 0) =
      ∑ j ∈ Finset.univ, if j ∈ V then h' j else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ V <;> simp [h', hj]
  rw [h1, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_attach V h']
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [h', j.2]

/-- Helper factoring `verExperiment` on `ringEDPIR dpf` through `dpf.genMarginal V`. -/
private theorem ringEDPIR_verExperiment_eq_marginal {ℓ n p τ : ℕ} [Fact p.Prime] {Key : Type*}
    {dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key} (hτ : 1 ≤ τ) (hcorr : dpf.IsCorrect)
    (lam : ℕ) (x : Fin n → Bool) (α : Fin n) (V : Finset (Fin ℓ))
    (adv : (V → Key) → PMF (V → ZMod (p ^ τ))) :
    ((ringEDPIR dpf).verExperiment lam x α V adv) true =
      ((PMF.uniformFintype (ZMod (p ^ τ))ˣ).bind fun β ↦
        (dpf.genMarginal V lam (pointFunction n α (β : ZMod (p ^ τ)))).bind fun qV ↦
          (adv qV).bind fun aHat ↦
            let Δ : ZMod (p ^ τ) := ∑ j : V, (aHat j - (ringEDPIR dpf).ans x (qV j) j.1)
            let u : ZMod (p ^ τ) := 1 - 2 * (if x α then (1 : ZMod (p ^ τ)) else 0)
            PMF.pure (decide (Δ ≠ 0 ∧ u * (β : ZMod (p ^ τ)) - Δ = 0))) true := by
  simp only [ItEDPIRScheme.verExperiment_def, ringEDPIR_que, ItDPFScheme.genMarginal_def, PMF.map,
    PMF.bind_bind, PMF.pure_bind]
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun β ↦ ?_
  congr 1
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun k ↦ ?_
  by_cases hk : k ∈ (dpf.gen lam (pointFunction n α (β : ZMod (p ^ τ)))).support
  · congr 1
    simp only [Function.comp_apply, PMF.pure_bind]
    rw [PMF.bind_apply (adv _), PMF.bind_apply (adv _)]
    refine tsum_congr fun aHat ↦ ?_
    congr 1
    have hsum : ∑ j : Fin ℓ, (if hj : j ∈ V then aHat ⟨j, hj⟩ else
        (ringEDPIR dpf).ans x (k j) j) =
        (β : ZMod (p ^ τ)) * (if x α then (1 : ZMod (p ^ τ)) else 0) +
          ∑ j : V, (aHat j - (ringEDPIR dpf).ans x (k j.1) j.1) := by
      rw [sum_ite_mem_eq_sum_add_sub V aHat (fun j ↦ (ringEDPIR dpf).ans x (k j) j),
        ringEDPIR_honest_agg hcorr lam x α β k hk]
    have hiff := ringEDPIR_false_accept_iff dpf hτ (x α) β
      (fun j ↦ if hj : j ∈ V then aHat ⟨j, hj⟩ else (ringEDPIR dpf).ans x (k j) j)
      (∑ j : V, (aHat j - (ringEDPIR dpf).ans x (k j.1) j.1)) hsum
    by_cases hcond :
        (∑ j : V, (aHat j - (ringEDPIR dpf).ans x (k j.1) j.1)) ≠ 0 ∧
        (1 - 2 * (if x α then (1 : ZMod (p ^ τ)) else 0)) * (β : ZMod (p ^ τ)) -
          (∑ j : V, (aHat j - (ringEDPIR dpf).ans x (k j.1) j.1)) = 0
    · have hdec : decide ((ringEDPIR dpf).reconstruct
          (fun j ↦ if hj : j ∈ V then aHat ⟨j, hj⟩ else (ringEDPIR dpf).ans x (k j) j) β ≠
          some (x α) ∧ (ringEDPIR dpf).reconstruct
          (fun j ↦ if hj : j ∈ V then aHat ⟨j, hj⟩ else (ringEDPIR dpf).ans x (k j) j) β ≠ none) =
          true := decide_eq_true (hiff.mpr hcond)
      rw [hdec, decide_eq_true hcond]
    · have hdec : decide ((ringEDPIR dpf).reconstruct
          (fun j ↦ if hj : j ∈ V then aHat ⟨j, hj⟩ else (ringEDPIR dpf).ans x (k j) j) β ≠
          some (x α) ∧ (ringEDPIR dpf).reconstruct
          (fun j ↦ if hj : j ∈ V then aHat ⟨j, hj⟩ else (ringEDPIR dpf).ans x (k j) j) β ≠ none) =
          false := decide_eq_false (fun hl ↦ hcond (hiff.mp hl))
      rw [hdec, decide_eq_false hcond]
  · rw [PMF.mem_support_iff, not_not] at hk
    simp [hk]

/-- Uniformly averaging over `β : (ZMod (p ^ τ))ˣ` against any fixed marginal `μ₀` bounds the
forged acceptance probability by `|(ZMod (p ^ τ))ˣ|⁻¹`. -/
private theorem prob_marginal_uniform_unit_le {ℓ n p τ : ℕ} [Fact p.Prime] {Key : Type*}
    (dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key) (hτ : 1 ≤ τ)
    (x : Fin n → Bool) (α : Fin n) (V : Finset (Fin ℓ))
    (adv : (V → Key) → PMF (V → ZMod (p ^ τ))) (μ₀ : PMF (V → Key)) :
    (((PMF.uniformFintype (ZMod (p ^ τ))ˣ).bind fun β ↦
      μ₀.bind fun qV ↦
        (adv qV).bind fun aHat ↦
          let Δ : ZMod (p ^ τ) := ∑ j : V, (aHat j - (ringEDPIR dpf).ans x (qV j) j.1)
          let u : ZMod (p ^ τ) := 1 - 2 * (if x α then (1 : ZMod (p ^ τ)) else 0)
          PMF.pure (decide (Δ ≠ 0 ∧ u * (β : ZMod (p ^ τ)) - Δ = 0))) true).toReal ≤
      ((p ^ τ - p ^ (τ - 1) : ℕ) : ℝ)⁻¹ := by
  have hp : p.Prime := Fact.out
  have hgt1 : 1 < p ^ τ := Nat.one_lt_pow (Nat.ne_of_gt hτ) hp.one_lt
  have : Fact (1 < p ^ τ) := ⟨hgt1⟩
  let uUnit : (ZMod (p ^ τ))ˣ := (one_sub_two_bit_isUnit p τ (x α)).unit
  let invCard : ℝ≥0∞ := (Fintype.card (ZMod (p ^ τ))ˣ : ℝ≥0∞)⁻¹
  have hpoint : ∀ (qV : V → Key) (aHat : V → ZMod (p ^ τ)),
      (∑' β : (ZMod (p ^ τ))ˣ, (PMF.uniformFintype (ZMod (p ^ τ))ˣ) β *
        PMF.pure (decide (
          let Δ : ZMod (p ^ τ) := ∑ j : V, (aHat j - (ringEDPIR dpf).ans x (qV j) j.1)
          let u : ZMod (p ^ τ) := 1 - 2 * (if x α then (1 : ZMod (p ^ τ)) else 0)
          Δ ≠ 0 ∧ u * (β : ZMod (p ^ τ)) - Δ = 0)) true) ≤ invCard := by
    intro qV aHat
    set Δ : ZMod (p ^ τ) := ∑ j : V, (aHat j - (ringEDPIR dpf).ans x (qV j) j.1)
    by_cases hΔ : Δ = 0
    · simp [hΔ]
    · have hle_real := prob_uniform_unit_linear_eq_zero_le uUnit Δ
      rw [PMF.bind_apply] at hle_real
      have hterm_eq : (∑' β : (ZMod (p ^ τ))ˣ, (PMF.uniformFintype (ZMod (p ^ τ))ˣ) β *
          PMF.pure (decide (
            let u : ZMod (p ^ τ) := 1 - 2 * (if x α then (1 : ZMod (p ^ τ)) else 0)
            Δ ≠ 0 ∧ u * (β : ZMod (p ^ τ)) - Δ = 0)) true) =
          (∑' β : (ZMod (p ^ τ))ˣ, (PMF.uniformFintype (ZMod (p ^ τ))ˣ) β *
            PMF.pure (decide ((uUnit : ZMod (p ^ τ)) * (β : ZMod (p ^ τ)) - Δ = 0)) true) := by
        refine tsum_congr fun β ↦ ?_
        have huval : (uUnit : ZMod (p ^ τ)) =
            1 - 2 * (if x α then (1 : ZMod (p ^ τ)) else 0) := rfl
        simp [hΔ, huval]
      rw [hterm_eq]
      have hfin_ne_top :
          (∑' β : (ZMod (p ^ τ))ˣ, (PMF.uniformFintype (ZMod (p ^ τ))ˣ) β *
            PMF.pure (decide ((uUnit : ZMod (p ^ τ)) * (β : ZMod (p ^ τ)) - Δ = 0)) true) ≠ ⊤ := by
        rw [tsum_fintype]
        exact ENNReal.sum_ne_top.mpr fun β _ ↦
          ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
      rw [← ENNReal.ofReal_toReal hfin_ne_top]
      calc ENNReal.ofReal
            ((∑' β : (ZMod (p ^ τ))ˣ, (PMF.uniformFintype (ZMod (p ^ τ))ˣ) β *
              PMF.pure (decide ((uUnit : ZMod (p ^ τ)) * (β : ZMod (p ^ τ)) - Δ = 0)) true).toReal)
          ≤ ENNReal.ofReal (Fintype.card (ZMod (p ^ τ))ˣ : ℝ)⁻¹ :=
            ENNReal.ofReal_le_ofReal hle_real
        _ = invCard := by
            rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos),
              ENNReal.ofReal_natCast]
  have henn : (((PMF.uniformFintype (ZMod (p ^ τ))ˣ).bind fun β ↦
      μ₀.bind fun qV ↦
        (adv qV).bind fun aHat ↦
          let Δ : ZMod (p ^ τ) := ∑ j : V, (aHat j - (ringEDPIR dpf).ans x (qV j) j.1)
          let u : ZMod (p ^ τ) := 1 - 2 * (if x α then (1 : ZMod (p ^ τ)) else 0)
          PMF.pure (decide (Δ ≠ 0 ∧ u * (β : ZMod (p ^ τ)) - Δ = 0))) true) ≤ invCard := by
    simp only [PMF.bind_apply]
    calc ∑' β : (ZMod (p ^ τ))ˣ, (PMF.uniformFintype (ZMod (p ^ τ))ˣ) β *
          ∑' qV : V → Key, μ₀ qV *
            ∑' aHat : V → ZMod (p ^ τ), adv qV aHat *
              PMF.pure (decide (
                let Δ : ZMod (p ^ τ) := ∑ j : V, (aHat j - (ringEDPIR dpf).ans x (qV j) j.1)
                let u : ZMod (p ^ τ) := 1 - 2 * (if x α then (1 : ZMod (p ^ τ)) else 0)
                Δ ≠ 0 ∧ u * (β : ZMod (p ^ τ)) - Δ = 0)) true
        = ∑' β : (ZMod (p ^ τ))ˣ, ∑' qV : V → Key, ∑' aHat : V → ZMod (p ^ τ),
            (PMF.uniformFintype (ZMod (p ^ τ))ˣ) β * (μ₀ qV * (adv qV aHat *
              PMF.pure (decide (
                let Δ : ZMod (p ^ τ) := ∑ j : V, (aHat j - (ringEDPIR dpf).ans x (qV j) j.1)
                let u : ZMod (p ^ τ) := 1 - 2 * (if x α then (1 : ZMod (p ^ τ)) else 0)
                Δ ≠ 0 ∧ u * (β : ZMod (p ^ τ)) - Δ = 0)) true)) := by
          refine tsum_congr fun β ↦ ?_
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun qV ↦ ?_
          rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      _ = ∑' qV : V → Key, ∑' aHat : V → ZMod (p ^ τ), ∑' β : (ZMod (p ^ τ))ˣ,
            (PMF.uniformFintype (ZMod (p ^ τ))ˣ) β * (μ₀ qV * (adv qV aHat *
              PMF.pure (decide (
                let Δ : ZMod (p ^ τ) := ∑ j : V, (aHat j - (ringEDPIR dpf).ans x (qV j) j.1)
                let u : ZMod (p ^ τ) := 1 - 2 * (if x α then (1 : ZMod (p ^ τ)) else 0)
                Δ ≠ 0 ∧ u * (β : ZMod (p ^ τ)) - Δ = 0)) true)) := by
          rw [tsum_comm]
          refine tsum_congr fun qV ↦ ?_
          rw [tsum_comm]
      _ = ∑' qV : V → Key, μ₀ qV *
            ∑' aHat : V → ZMod (p ^ τ), adv qV aHat *
              ∑' β : (ZMod (p ^ τ))ˣ, (PMF.uniformFintype (ZMod (p ^ τ))ˣ) β *
                PMF.pure (decide (
                  let Δ : ZMod (p ^ τ) := ∑ j : V, (aHat j - (ringEDPIR dpf).ans x (qV j) j.1)
                  let u : ZMod (p ^ τ) := 1 - 2 * (if x α then (1 : ZMod (p ^ τ)) else 0)
                  Δ ≠ 0 ∧ u * (β : ZMod (p ^ τ)) - Δ = 0)) true := by
          refine tsum_congr fun qV ↦ ?_
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun aHat ↦ ?_
          rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun β ↦ ?_
          ring
      _ ≤ ∑' qV : V → Key, μ₀ qV * ∑' aHat : V → ZMod (p ^ τ), adv qV aHat * invCard := by
          refine tsum_le_tsum fun qV ↦ mul_le_mul_of_nonneg_left ?_ zero_le
          refine tsum_le_tsum fun aHat ↦
            mul_le_mul_of_nonneg_left (hpoint qV aHat) zero_le
      _ = ∑' qV : V → Key, μ₀ qV * ((∑' aHat : V → ZMod (p ^ τ), adv qV aHat) * invCard) := by
          refine tsum_congr fun qV ↦ ?_
          rw [ENNReal.tsum_mul_right]
      _ = ∑' qV : V → Key, μ₀ qV * invCard := by
          refine tsum_congr fun qV ↦ ?_
          rw [(adv qV).tsum_coe, one_mul]
      _ = (∑' qV : V → Key, μ₀ qV) * invCard := ENNReal.tsum_mul_right
      _ = invCard := by rw [μ₀.tsum_coe, one_mul]
  have hinv_ne_top : invCard ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  calc (((PMF.uniformFintype (ZMod (p ^ τ))ˣ).bind fun β ↦
        μ₀.bind fun qV ↦
          (adv qV).bind fun aHat ↦
            let Δ : ZMod (p ^ τ) := ∑ j : V, (aHat j - (ringEDPIR dpf).ans x (qV j) j.1)
            let u : ZMod (p ^ τ) := 1 - 2 * (if x α then (1 : ZMod (p ^ τ)) else 0)
            PMF.pure (decide (Δ ≠ 0 ∧ u * (β : ZMod (p ^ τ)) - Δ = 0))) true).toReal
      ≤ invCard.toReal := (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) hinv_ne_top).mpr henn
    _ = ((p ^ τ - p ^ (τ - 1) : ℕ) : ℝ)⁻¹ := by
        dsimp only [invCard]
        rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, card_units_zmod_prime_pow p τ hτ]

/-- **Theorem 3 (perfect privacy)**: For `τ ≥ 1`, if `dpf` is correct
and perfectly `t`-private, then `ringEDPIR dpf` is `(t, (p ^ τ - p ^ (τ - 1))⁻¹)`-verifiable. -/
theorem ringEDPIR_isVerifiable_of_perfectPrivate {ℓ n p τ t : ℕ} [Fact p.Prime] {Key : Type*}
    {dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key} (hτ : 1 ≤ τ) (hcorr : dpf.IsCorrect)
    (hpriv : dpf.IsPerfectPrivate t) :
    (ringEDPIR dpf).IsVerifiable t (((p ^ τ - p ^ (τ - 1) : ℕ) : ℝ)⁻¹) := by
  intro lam x α V adv hV
  rw [ringEDPIR_verExperiment_eq_marginal hτ hcorr lam x α V adv]
  have heq : ((PMF.uniformFintype (ZMod (p ^ τ))ˣ).bind fun β ↦
      (dpf.genMarginal V lam (pointFunction n α (β : ZMod (p ^ τ)))).bind fun qV ↦
        (adv qV).bind fun aHat ↦
          let Δ : ZMod (p ^ τ) := ∑ j : V, (aHat j - (ringEDPIR dpf).ans x (qV j) j.1)
          let u : ZMod (p ^ τ) := 1 - 2 * (if x α then (1 : ZMod (p ^ τ)) else 0)
          PMF.pure (decide (Δ ≠ 0 ∧ u * (β : ZMod (p ^ τ)) - Δ = 0))) =
      (PMF.uniformFintype (ZMod (p ^ τ))ˣ).bind fun β ↦
        (dpf.genMarginal V lam (pointFunction n α 0)).bind fun qV ↦
          (adv qV).bind fun aHat ↦
            let Δ : ZMod (p ^ τ) := ∑ j : V, (aHat j - (ringEDPIR dpf).ans x (qV j) j.1)
            let u : ZMod (p ^ τ) := 1 - 2 * (if x α then (1 : ZMod (p ^ τ)) else 0)
            PMF.pure (decide (Δ ≠ 0 ∧ u * (β : ZMod (p ^ τ)) - Δ = 0)) := by
    congr 1
    ext β
    rw [hpriv lam α α (β : ZMod (p ^ τ)) 0 V hV]
  rw [heq]
  exact prob_marginal_uniform_unit_le dpf hτ x α V adv
    (dpf.genMarginal V lam (pointFunction n α 0))

/-- **Theorem 3 (statistical privacy with explicit slack)**: For `τ ≥ 1`,
if `dpf` is correct and statistically `t`-private with statistical distance bound `δ`, then
`ringEDPIR dpf` is `(t, (p ^ τ - p ^ (τ - 1))⁻¹ + δ lam)`-verifiable. -/
theorem ringEDPIR_isVerifiable_of_statisticallyPrivateWith {ℓ n p τ t : ℕ} [Fact p.Prime]
    {Key : Type*} {dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key} {δ : ℕ → ℝ}
    (hτ : 1 ≤ τ) (hcorr : dpf.IsCorrect) (hpriv : dpf.IsStatisticallyPrivateWith t δ) :
    (ringEDPIR dpf).IsStatisticallyVerifiable t
      (fun lam ↦ ((p ^ τ - p ^ (τ - 1) : ℕ) : ℝ)⁻¹ + δ lam) := by
  intro lam x α V adv hV
  rw [ringEDPIR_verExperiment_eq_marginal hτ hcorr lam x α V adv]
  let badAt (β : (ZMod (p ^ τ))ˣ) : (V → Key) → PMF Bool := fun qV ↦
    (adv qV).bind fun aHat ↦
      let Δ : ZMod (p ^ τ) := ∑ j : V, (aHat j - (ringEDPIR dpf).ans x (qV j) j.1)
      let u : ZMod (p ^ τ) := 1 - 2 * (if x α then (1 : ZMod (p ^ τ)) else 0)
      PMF.pure (decide (Δ ≠ 0 ∧ u * (β : ZMod (p ^ τ)) - Δ = 0))
  let μ₀ : PMF (V → Key) := dpf.genMarginal V lam (pointFunction n α 0)
  have hpoint : ∀ β : (ZMod (p ^ τ))ˣ,
      (((dpf.genMarginal V lam (pointFunction n α (β : ZMod (p ^ τ)))).bind
        (badAt β)) true).toReal ≤ ((μ₀.bind (badAt β)) true).toReal + δ lam := by
    intro β
    have hdist := distinguishing_advantage_le_pmfStatDist
      (dpf.genMarginal V lam (pointFunction n α (β : ZMod (p ^ τ)))) μ₀ (badAt β) true
    have hstat := hpriv lam α α (β : ZMod (p ^ τ)) 0 V hV
    linarith [(abs_le.mp hdist).2]
  have hbind : ∀ (f : (ZMod (p ^ τ))ˣ → PMF Bool),
      (((PMF.uniformFintype (ZMod (p ^ τ))ˣ).bind f) true).toReal =
        ∑ β : (ZMod (p ^ τ))ˣ,
          ((PMF.uniformFintype (ZMod (p ^ τ))ˣ) β).toReal * (f β true).toReal := by
    intro f
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
    · exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
    · intro β _
      exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  have hsum1 : ∑ β : (ZMod (p ^ τ))ˣ, ((PMF.uniformFintype (ZMod (p ^ τ))ˣ) β).toReal = 1 :=
    (PMF.uniformFintype (ZMod (p ^ τ))ˣ).isProbDist_toProbDist.sum_eq_one
  calc (((PMF.uniformFintype (ZMod (p ^ τ))ˣ).bind fun β ↦
          (dpf.genMarginal V lam (pointFunction n α (β : ZMod (p ^ τ)))).bind
            (badAt β)) true).toReal
      = ∑ β : (ZMod (p ^ τ))ˣ, ((PMF.uniformFintype (ZMod (p ^ τ))ˣ) β).toReal *
          (((dpf.genMarginal V lam (pointFunction n α (β : ZMod (p ^ τ)))).bind
            (badAt β)) true).toReal :=
        hbind _
    _ ≤ ∑ β : (ZMod (p ^ τ))ˣ, ((PMF.uniformFintype (ZMod (p ^ τ))ˣ) β).toReal *
          (((μ₀.bind (badAt β)) true).toReal + δ lam) := by
        refine Finset.sum_le_sum fun β _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (hpoint β) ENNReal.toReal_nonneg
    _ = (∑ β : (ZMod (p ^ τ))ˣ, ((PMF.uniformFintype (ZMod (p ^ τ))ˣ) β).toReal *
          ((μ₀.bind (badAt β)) true).toReal) +
        (∑ β : (ZMod (p ^ τ))ˣ, ((PMF.uniformFintype (ZMod (p ^ τ))ˣ) β).toReal) * δ lam := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = (((PMF.uniformFintype (ZMod (p ^ τ))ˣ).bind fun β ↦ μ₀.bind (badAt β)) true).toReal +
          δ lam := by
        rw [hbind _, hsum1, one_mul]
    _ ≤ ((p ^ τ - p ^ (τ - 1) : ℕ) : ℝ)⁻¹ + δ lam := by
        gcongr
        exact prob_marginal_uniform_unit_le dpf hτ x α V adv μ₀

end Verifiability

/-! ### Query, Answer, and Total Communication Complexity (Theorem 4) -/

section Complexity

/-- Upper bound on total query bit-length across all `ℓ` servers in `ringEDPIR dpf`. -/
theorem ringEDPIR_queryComplexity_le {ℓ n p τ : ℕ} [Fact p.Prime] {Key : Type*}
    (dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key) (lam : ℕ) (α : Fin n) :
    ∑ j : Fin ℓ, (ringEDPIR dpf).queryBitLen lam α j ≤ ℓ * dpf.keyBitLen lam := by
  calc ∑ j : Fin ℓ, (ringEDPIR dpf).queryBitLen lam α j
      ≤ ∑ _j : Fin ℓ, dpf.keyBitLen lam :=
        Finset.sum_le_sum fun j _ ↦ ringEDPIR_queryBitLen_le dpf lam α j
    _ = ℓ * dpf.keyBitLen lam := by simp [Finset.sum_const, smul_eq_mul]

/-- **Theorem 4 (query complexity)**: When every server key generated at `lam` has constant encoded
bit-length `dpf.keyBitLen lam`, the total query bit-length across all `ℓ` servers in
`ringEDPIR dpf` is `ℓ * dpf.keyBitLen lam`. -/
theorem ringEDPIR_queryComplexity {ℓ n p τ : ℕ} [Fact p.Prime] {Key : Type*}
    (dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key) (lam : ℕ) (α : Fin n)
    (hconst : ∀ (α' : Fin n) (β : ZMod (p ^ τ)) (k : Fin ℓ → Key) (j : Fin ℓ),
      k ∈ (dpf.gen lam (pointFunction n α' β)).support →
        (dpf.encodeKey (k j)).length = dpf.keyBitLen lam) :
    ∑ j : Fin ℓ, (ringEDPIR dpf).queryBitLen lam α j = ℓ * dpf.keyBitLen lam := by
  have hper : ∀ j : Fin ℓ, (ringEDPIR dpf).queryBitLen lam α j = dpf.keyBitLen lam :=
    fun j ↦ ringEDPIR_queryBitLen dpf lam α j (fun β k hk ↦ hconst α (β : ZMod (p ^ τ)) k j hk)
  simp [hper, Finset.sum_const, smul_eq_mul]

/-- **Theorem 4 (answer complexity)**: The total answer bit-length across all `ℓ` servers in
`ringEDPIR dpf` is `ℓ * Nat.clog 2 (p ^ τ)`. -/
theorem ringEDPIR_ansComplexity {ℓ n p τ : ℕ} [Fact p.Prime] {Key : Type*}
    (dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key) (lam : ℕ) (x : Fin n → Bool) (α : Fin n) :
    ∑ j : Fin ℓ, (ringEDPIR dpf).ansBitLen lam x α j = ℓ * Nat.clog 2 (p ^ τ) := by
  simp [ringEDPIR_ansBitLen dpf, Finset.sum_const, smul_eq_mul]

/-- The per-answer bit-length of `ringEDPIR dpf` is at most `τ * Nat.clog 2 p`. -/
theorem ringEDPIR_ansBitLen_le {ℓ n p τ : ℕ} [Fact p.Prime] {Key : Type*}
    (dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key) (lam : ℕ) (x : Fin n → Bool) (α : Fin n)
    (j : Fin ℓ) :
    (ringEDPIR dpf).ansBitLen lam x α j ≤ τ * Nat.clog 2 p := by
  rw [ringEDPIR_ansBitLen dpf, Nat.clog_le_iff_le_pow (by norm_num)]
  calc p ^ τ ≤ (2 ^ Nat.clog 2 p) ^ τ :=
        Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) p) τ
    _ = 2 ^ (Nat.clog 2 p * τ) := (pow_mul 2 _ τ).symm
    _ = 2 ^ (τ * Nat.clog 2 p) := by rw [mul_comm]

/-- When `p = 2`, the per-answer bit-length of `ringEDPIR dpf` is exactly `τ`. -/
theorem ringEDPIR_ansBitLen_two {ℓ n τ : ℕ} {Key : Type*}
    (dpf : ItDPFScheme ℓ n (ZMod (2 ^ τ)) Key) (lam : ℕ) (x : Fin n → Bool) (α : Fin n)
    (j : Fin ℓ) :
    (ringEDPIR dpf).ansBitLen lam x α j = τ := by
  rw [ringEDPIR_ansBitLen dpf, Nat.clog_pow 2 τ (by norm_num)]

/-- Upper bound on worst-case communication complexity of `ringEDPIR dpf`. -/
theorem ringEDPIR_commComplexity_le {ℓ n p τ : ℕ} [Fact p.Prime] {Key : Type*}
    (dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key) (lam : ℕ) :
    (ringEDPIR dpf).commComplexity lam ≤ ℓ * (dpf.keyBitLen lam + Nat.clog 2 (p ^ τ)) := by
  refine ItEDPIRScheme.commComplexity_le_of_bounds (ringEDPIR dpf) lam
    (dpf.keyBitLen lam) (Nat.clog 2 (p ^ τ)) ?_ ?_
  · intro α q j hq
    exact dpf.encodeKey_length_le_keyBitLen lam α (q.2 : ZMod (p ^ τ)) q.1 j
      (mem_dpf_support_of_mem_bind_pure hq)
  · intro x α q j _
    simp only [ringEDPIR_encodeAns, zmodEncode_length]
    exact le_refl _

/-- **Theorem 4 (total communication complexity)**: For `0 < n`, when every key generated at `lam`
has constant encoded bit-length `dpf.keyBitLen lam`, the worst-case communication complexity of
`ringEDPIR dpf` is `ℓ * (dpf.keyBitLen lam + Nat.clog 2 (p ^ τ))`. -/
theorem ringEDPIR_commComplexity {ℓ n p τ : ℕ} [Fact p.Prime] {Key : Type*}
    (dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key) (hn : 0 < n) (lam : ℕ)
    (hconst : ∀ (α : Fin n) (β : ZMod (p ^ τ)) (k : Fin ℓ → Key) (j : Fin ℓ),
      k ∈ (dpf.gen lam (pointFunction n α β)).support →
        (dpf.encodeKey (k j)).length = dpf.keyBitLen lam) :
    (ringEDPIR dpf).commComplexity lam = ℓ * (dpf.keyBitLen lam + Nat.clog 2 (p ^ τ)) := by
  refine ItEDPIRScheme.commComplexity_eq_of_const hn (ringEDPIR dpf) lam _ fun x α q hq ↦ ?_
  have hk := mem_dpf_support_of_mem_bind_pure hq
  calc ∑ j : Fin ℓ, (((ringEDPIR dpf).encodeQuery (q.1 j)).length +
          ((ringEDPIR dpf).encodeAns ((ringEDPIR dpf).ans x (q.1 j) j)).length)
      = ∑ j : Fin ℓ, (dpf.keyBitLen lam + Nat.clog 2 (p ^ τ)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [ringEDPIR_encodeQuery, ringEDPIR_encodeAns, zmodEncode_length]
        rw [hconst α (q.2 : ZMod (p ^ τ)) q.1 j hk]
    _ = ℓ * (dpf.keyBitLen lam + Nat.clog 2 (p ^ τ)) := by simp [Finset.sum_const, smul_eq_mul]

end Complexity

end Papers.arxiv_2604_00411
