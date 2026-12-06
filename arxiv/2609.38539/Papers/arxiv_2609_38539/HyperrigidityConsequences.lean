module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: James Tian,
"UCP Extension in Dimension Three", arXiv:2609.38539v1,
https://arxiv.org/abs/2609.38539. Original paper copyright (c) 2026 James Tian,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Papers.arxiv_2609_38539.UniqueExtensionAndBoundary

import PaperLib.Analysis.CStarAlgebra.PureState
import Papers.arxiv_2609_38539.HyperrigidityCounterexample
import TauCeti.Analysis.CStarAlgebra.Quotient

/-!
# Hyperrigidity Reduction and Dimension-Three Counterexamples to Arveson's Conjecture

This module formalizes the hyperrigidity equivalence of Corollary 3.2 and
Corollary 3.3 from James Tian, *UCP Extension in Dimension Three*
(`arXiv:2609.38539v1`, Section 3), together with Arveson's unique-extension characterization of
hyperrigidity (`\cite{MR2823981}`, Theorem 2.1) and an explicit non-vacuity witness on
$S = M_2(\mathbb{C})$. All declarations live inside `namespace Papers.arxiv_2609_38539`.

## Main declarations

- `IsHyperrigid`, `isHyperrigid_iff_forall_hasUniqueExtensionProperty`,
  `isHyperrigid_reducedSystem_iff` (Corollary 3.2, second assertion, `ucp.tex:1077-1078`): a
  finite-dimensional operator subsystem $S \subset A = C^*(S)$ of a nontrivial unital C⋆-algebra
  $A$ is hyperrigid in $A$ if and only if $R(S)$ is hyperrigid in $M_{3r}(A)$.
- `ArvesonHyperrigidityConjecture`, `ArvesonHyperrigidityConjectureDimThree`,
  `not_arvesonHyperrigidityConjectureDimThree_of_counterexample`,
  `not_arvesonHyperrigidityConjectureDimThree`, `not_arvesonHyperrigidityConjecture`:
  unconditional failure of Arveson's hyperrigidity conjecture for three-dimensional operator
  systems via the explicit finite-dimensional counterexample in
  `Papers.arxiv_2609_38539.HyperrigidityCounterexample`.
- `exists_dim_three_reduction_on_mat_two`: explicit non-vacuity witness instantiating the
  dimension-three reduction on $S = M_2(\mathbb{C})$.

## Source correspondence

Cites `ucp.tex` (`arXiv:2609.38539v1`):
- Corollary 3.2 (`ucp.tex:1073-1079`): `IsHyperrigid`,
  `isHyperrigid_iff_forall_hasUniqueExtensionProperty`, `isHyperrigid_reducedSystem_iff`.
- Corollary 3.3 (`ucp.tex:1097-1108`): `ArvesonHyperrigidityConjecture`,
  `ArvesonHyperrigidityConjectureDimThree`,
  `not_arvesonHyperrigidityConjectureDimThree_of_counterexample`,
  `not_arvesonHyperrigidityConjectureDimThree`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_38539

open CStarAlgebra CStarMatrix Filter OperatorSubsystem Topology
open scoped CStarAlgebra ComplexOrder InnerProductSpace Matrix

universe uH

/-- A concrete operator subsystem `S : OperatorSubsystem A` generating `A` (`S.cstarClosure = ⊤`)
is **hyperrigid** in `A` (`\cite{MR2823981}`, Definition 1.1) if for every Hilbert space
`H : Type uH`, every unital $\star$-representation $\pi : A \to \mathcal{B}(H)$, and every
sequence of UCP maps $\Phi_n : A \to \mathcal{B}(H)$, convergence
$\|\Phi_n(x) - \pi(x)\| \to 0$ for all $x \in S$ implies $\|\Phi_n(a) - \pi(a)\| \to 0$ for
all $a \in A$. -/
@[expose, nolint defsWithUnderscore]
def IsHyperrigid {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (S : OperatorSubsystem A) : Prop :=
  S.cstarClosure = ⊤ ∧
    ∀ {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Φ : ℕ → (A →CP (H →L[ℂ] H))),
      (∀ n : ℕ, Φ n 1 = 1) →
      (∀ x : S, Tendsto (fun n ↦ ‖Φ n (x : A) - π (x : A)‖) atTop (𝓝 0)) →
      ∀ a : A, Tendsto (fun n ↦ ‖Φ n a - π a‖) atTop (𝓝 0)

/-! ### Bounded operator sequences $\ell^\infty(\mathbb{N}, \mathcal{B}(H))$ and quotient by $c_0$
-/

section BoundedSequences

private structure BoundedOpSeq (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  seq : ℕ → (H →L[ℂ] H)
  bdd : BddAbove (Set.range fun n ↦ ‖seq n‖)

private noncomputable instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Norm (BoundedOpSeq H) where
  norm f := sSup (Set.range fun n ↦ ‖f.seq n‖)

private lemma norm_seq_le_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (f : BoundedOpSeq H) (n : ℕ) :
    ‖f.seq n‖ ≤ ‖f‖ :=
  le_csSup f.bdd ⟨n, rfl⟩

private lemma norm_boundedOpSeq_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (f : BoundedOpSeq H) :
    0 ≤ ‖f‖ :=
  (norm_nonneg (f.seq 0)).trans (norm_seq_le_norm f 0)

private lemma norm_boundedOpSeq_le_of_forall {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (f : BoundedOpSeq H) {C : ℝ}
    (h : ∀ n : ℕ, ‖f.seq n‖ ≤ C) :
    ‖f‖ ≤ C :=
  csSup_le ⟨‖f.seq 0‖, ⟨0, rfl⟩⟩ (by rintro _ ⟨n, rfl⟩; exact h n)

private instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Zero (BoundedOpSeq H) where
  zero := ⟨0, ⟨0, by rintro _ ⟨n, rfl⟩; simp⟩⟩

private instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : One (BoundedOpSeq H) where
  one := ⟨fun _ ↦ 1, ⟨1, by rintro _ ⟨_, rfl⟩; exact ContinuousLinearMap.norm_id_le⟩⟩

private noncomputable instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Add (BoundedOpSeq H) where
  add f g := ⟨fun n ↦ f.seq n + g.seq n, ⟨‖f‖ + ‖g‖, by
    rintro _ ⟨n, rfl⟩
    exact (norm_add_le _ _).trans (add_le_add (norm_seq_le_norm f n) (norm_seq_le_norm g n))⟩⟩

private instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Neg (BoundedOpSeq H) where
  neg f := ⟨fun n ↦ -f.seq n, by simpa using f.bdd⟩

private noncomputable instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Sub (BoundedOpSeq H) where
  sub f g := ⟨fun n ↦ f.seq n - g.seq n, ⟨‖f‖ + ‖g‖, by
    rintro _ ⟨n, rfl⟩
    exact (norm_sub_le _ _).trans (add_le_add (norm_seq_le_norm f n) (norm_seq_le_norm g n))⟩⟩

private noncomputable instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Mul (BoundedOpSeq H) where
  mul f g := ⟨fun n ↦ f.seq n * g.seq n, ⟨‖f‖ * ‖g‖, by
    rintro _ ⟨n, rfl⟩
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (norm_seq_le_norm f n) (norm_seq_le_norm g n)
        (norm_nonneg _) (norm_boundedOpSeq_nonneg f))⟩⟩

private instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Star (BoundedOpSeq H) where
  star f := ⟨fun n ↦ star (f.seq n), by simpa using f.bdd⟩

private noncomputable instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : SMul ℂ (BoundedOpSeq H) where
  smul c f := ⟨fun n ↦ c • f.seq n, ⟨‖c‖ * ‖f‖, by
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_seq_le_norm f n) (norm_nonneg c)⟩⟩

private lemma boundedOpSeq_ext {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {f g : BoundedOpSeq H} (h : ∀ n : ℕ, f.seq n = g.seq n) :
    f = g := by
  cases f; cases g; congr 1; exact funext h

private noncomputable instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : NormedRing (BoundedOpSeq H) where
  add_assoc _ _ _ := boundedOpSeq_ext fun _ ↦ add_assoc _ _ _
  zero_add _ := boundedOpSeq_ext fun _ ↦ zero_add _
  add_zero _ := boundedOpSeq_ext fun _ ↦ add_zero _
  nsmul n f := ⟨fun k ↦ n • f.seq k, ⟨(n : ℝ) * ‖f‖, by
    rintro _ ⟨k, rfl⟩
    dsimp only
    exact norm_nsmul_le.trans
      (mul_le_mul_of_nonneg_left (norm_seq_le_norm f k) (Nat.cast_nonneg n))⟩⟩
  nsmul_zero _ := boundedOpSeq_ext fun _ ↦ zero_nsmul _
  nsmul_succ _ _ := boundedOpSeq_ext fun _ ↦ succ_nsmul _ _
  zsmul z f := ⟨fun k ↦ z • f.seq k, ⟨‖z‖ * ‖f‖, by
    rintro _ ⟨k, rfl⟩
    dsimp only
    exact (norm_zsmul_le z (f.seq k)).trans
      (mul_le_mul_of_nonneg_left (norm_seq_le_norm f k) (norm_nonneg z))⟩⟩
  zsmul_zero' _ := boundedOpSeq_ext fun _ ↦ zero_zsmul _
  zsmul_succ' _ _ := boundedOpSeq_ext fun _ ↦ SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := boundedOpSeq_ext fun _ ↦ SubNegMonoid.zsmul_neg' _ _
  neg_add_cancel _ := boundedOpSeq_ext fun _ ↦ neg_add_cancel _
  add_comm _ _ := boundedOpSeq_ext fun _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := boundedOpSeq_ext fun _ ↦ sub_eq_add_neg _ _
  mul_assoc _ _ _ := boundedOpSeq_ext fun _ ↦ mul_assoc _ _ _
  one_mul _ := boundedOpSeq_ext fun _ ↦ one_mul _
  mul_one _ := boundedOpSeq_ext fun _ ↦ mul_one _
  zero_mul _ := boundedOpSeq_ext fun _ ↦ zero_mul _
  mul_zero _ := boundedOpSeq_ext fun _ ↦ mul_zero _
  left_distrib _ _ _ := boundedOpSeq_ext fun _ ↦ left_distrib _ _ _
  right_distrib _ _ _ := boundedOpSeq_ext fun _ ↦ right_distrib _ _ _
  npow n f := ⟨fun k ↦ f.seq k ^ n, ⟨max 1 (‖f‖ ^ n), by
    rintro _ ⟨k, rfl⟩
    dsimp only
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [pow_zero]
      exact ContinuousLinearMap.norm_id_le.trans (le_max_left 1 1)
    · exact ((norm_pow_le' (f.seq k) hn).trans
        (pow_le_pow_left₀ (norm_nonneg _) (norm_seq_le_norm f k) n)).trans (le_max_right _ _)⟩⟩
  npow_zero _ := boundedOpSeq_ext fun _ ↦ pow_zero _
  npow_succ _ _ := boundedOpSeq_ext fun _ ↦ pow_succ _ _
  natCast n := ⟨fun _ ↦ (n : H →L[ℂ] H), ⟨‖(n : H →L[ℂ] H)‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩
  natCast_zero := boundedOpSeq_ext fun _ ↦ Nat.cast_zero
  natCast_succ _ := boundedOpSeq_ext fun _ ↦ Nat.cast_succ _
  intCast z := ⟨fun _ ↦ (z : H →L[ℂ] H), ⟨‖(z : H →L[ℂ] H)‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩
  intCast_ofNat _ := boundedOpSeq_ext fun _ ↦ Int.cast_natCast _
  intCast_negSucc _ := boundedOpSeq_ext fun _ ↦ Int.cast_negSucc _
  dist f g := ‖f - g‖
  dist_self f := by
    refine le_antisymm (norm_boundedOpSeq_le_of_forall _ fun n ↦ ?_)
      (norm_boundedOpSeq_nonneg _)
    change ‖f.seq n - f.seq n‖ ≤ 0; simp
  dist_comm f g := by
    refine le_antisymm
      (norm_boundedOpSeq_le_of_forall _ fun n ↦ ?_)
      (norm_boundedOpSeq_le_of_forall _ fun n ↦ ?_)
    · change ‖f.seq n - g.seq n‖ ≤ ‖g - f‖
      rw [norm_sub_rev]
      exact norm_seq_le_norm (g - f) n
    · change ‖g.seq n - f.seq n‖ ≤ ‖f - g‖
      rw [norm_sub_rev]
      exact norm_seq_le_norm (f - g) n
  dist_triangle f g h := by
    refine norm_boundedOpSeq_le_of_forall _ fun n ↦ ?_
    exact (norm_sub_le_norm_sub_add_norm_sub (f.seq n) (g.seq n) (h.seq n)).trans
      (add_le_add (norm_seq_le_norm (f - g) n) (norm_seq_le_norm (g - h) n))
  edist_dist _ _ := by rw [ENNReal.ofReal_eq_coe_nnreal]
  eq_of_dist_eq_zero {f g} h := by
    change ‖f - g‖ = 0 at h
    refine boundedOpSeq_ext fun n ↦ sub_eq_zero.mp (norm_le_zero_iff.mp ?_)
    rw [← h]; exact norm_seq_le_norm (f - g) n
  dist_eq f g := by
    refine le_antisymm
      (norm_boundedOpSeq_le_of_forall _ fun n ↦ ?_)
      (norm_boundedOpSeq_le_of_forall _ fun n ↦ ?_)
    · change ‖f.seq n - g.seq n‖ ≤ ‖-f + g‖
      have hseq : (-f + g).seq n = -(f.seq n - g.seq n) := by
        change -f.seq n + g.seq n = -(f.seq n - g.seq n); abel
      rw [← norm_neg, ← hseq]
      exact norm_seq_le_norm (-f + g) n
    · change ‖-f.seq n + g.seq n‖ ≤ ‖f - g‖
      have hseq : (f - g).seq n = -(-f.seq n + g.seq n) := by
        change f.seq n - g.seq n = -(-f.seq n + g.seq n); abel
      rw [← norm_neg, ← hseq]
      exact norm_seq_le_norm (f - g) n
  norm_mul_le f g :=
    norm_boundedOpSeq_le_of_forall _ fun n ↦
      (ContinuousLinearMap.opNorm_comp_le (f.seq n) (g.seq n)).trans
        (mul_le_mul (norm_seq_le_norm f n) (norm_seq_le_norm g n)
          (norm_nonneg _) (norm_boundedOpSeq_nonneg f))

private instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : StarRing (BoundedOpSeq H) where
  star_involutive _ := boundedOpSeq_ext fun _ ↦ star_involutive _
  star_mul _ _ := boundedOpSeq_ext fun _ ↦ star_mul _ _
  star_add _ _ := boundedOpSeq_ext fun _ ↦ star_add _ _

private noncomputable instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : CStarRing (BoundedOpSeq H) where
  norm_mul_self_le f := by
    rw [← sq]
    have hsq : ∀ n : ℕ, ‖f.seq n‖ ^ 2 ≤ ‖star f * f‖ := fun n ↦ by
      rw [sq, ← CStarRing.norm_star_mul_self]
      exact norm_seq_le_norm (star f * f) n
    have hle : ‖f‖ ≤ Real.sqrt ‖star f * f‖ :=
      norm_boundedOpSeq_le_of_forall f fun n ↦ Real.le_sqrt_of_sq_le (hsq n)
    exact (pow_le_pow_left₀ (norm_boundedOpSeq_nonneg f) hle 2).trans
      (Real.sq_sqrt (norm_boundedOpSeq_nonneg (star f * f))).le

private noncomputable instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : NormedAlgebra ℂ (BoundedOpSeq H) where
  algebraMap :=
    { toFun := fun c ↦ c • (1 : BoundedOpSeq H)
      map_one' := boundedOpSeq_ext fun _ ↦ one_smul _ _
      map_mul' := fun c d ↦ boundedOpSeq_ext fun _ ↦ mul_smul c d _
      map_zero' := boundedOpSeq_ext fun _ ↦ zero_smul _ _
      map_add' := fun c d ↦ boundedOpSeq_ext fun _ ↦ add_smul c d _ }
  commutes' c f := boundedOpSeq_ext fun n ↦ by
    change (c • (1 : H →L[ℂ] H)) * f.seq n = f.seq n * (c • (1 : H →L[ℂ] H))
    simp
  smul_def' _ _ := boundedOpSeq_ext fun _ ↦ Algebra.smul_def _ _
  norm_smul_le c f := by
    refine norm_boundedOpSeq_le_of_forall _ fun n ↦ ?_
    change ‖c • f.seq n‖ ≤ ‖c‖ * ‖f‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_seq_le_norm f n) (norm_nonneg c)

private instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : StarModule ℂ (BoundedOpSeq H) where
  star_smul _ _ := boundedOpSeq_ext fun _ ↦ star_smul _ _

private lemma seq_sum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ι : Type*} (s : Finset ι) (f : ι → BoundedOpSeq H) (k : ℕ) :
    (∑ i ∈ s, f i).seq k = ∑ i ∈ s, (f i).seq k := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (f a).seq k + (∑ i ∈ s, f i).seq k = _
    rw [ih]

private lemma seq_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (f g : BoundedOpSeq H) (k : ℕ) :
    (f * g).seq k = f.seq k * g.seq k := rfl

private lemma seq_star {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (f : BoundedOpSeq H) (k : ℕ) :
    (star f).seq k = star (f.seq k) := rfl

private noncomputable instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : CompleteSpace (BoundedOpSeq H) where
  complete {f} hf := by
    have heval_lip (k : ℕ) : LipschitzWith 1 (fun u : BoundedOpSeq H ↦ u.seq k) :=
      LipschitzWith.of_dist_le_mul fun u v ↦ by
        rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
        exact norm_seq_le_norm (u - v) k
    have hk_lim (k : ℕ) : ∃ T_k : H →L[ℂ] H, Filter.map (fun u : BoundedOpSeq H ↦ u.seq k) f ≤
        𝓝 T_k :=
      CompleteSpace.complete (hf.map (heval_lip k).uniformContinuous)
    let lim : ℕ → (H →L[ℂ] H) := fun k ↦ Classical.choose (hk_lim k)
    have hlim_tendsto (k : ℕ) : Filter.map (fun u : BoundedOpSeq H ↦ u.seq k) f ≤ 𝓝 (lim k) :=
      Classical.choose_spec (hk_lim k)
    obtain ⟨S, hS_mem, hS_diam⟩ := (Metric.cauchy_iff.mp hf).2 1 zero_lt_one
    obtain ⟨u₀, hu₀⟩ := hf.1.nonempty_of_mem hS_mem
    have hlim_bdd : BddAbove (Set.range fun k ↦ ‖lim k‖) := by
      refine ⟨‖u₀‖ + 2, ?_⟩
      rintro _ ⟨k, rfl⟩
      have hev : ∀ᶠ u in f, dist (u.seq k) (lim k) < 1 :=
        hlim_tendsto k (Metric.ball_mem_nhds (lim k) zero_lt_one)
      obtain ⟨u, huS, huk⟩ := hf.1.nonempty_of_mem (Filter.inter_mem hS_mem hev)
      change dist (u.seq k) (lim k) < 1 at huk
      have hdist_u : dist u u₀ < 1 := hS_diam u huS u₀ hu₀
      rw [dist_eq_norm] at huk hdist_u
      calc ‖lim k‖
          ≤ ‖u.seq k‖ + ‖u.seq k - lim k‖ := by
            have := norm_sub_le (u.seq k) (u.seq k - lim k)
            simpa [add_comm] using this
        _ ≤ ‖u‖ + 1 := add_le_add (norm_seq_le_norm u k) huk.le
        _ ≤ (‖u₀‖ + ‖u - u₀‖) + 1 := by
            have := norm_le_insert' u u₀
            linarith
        _ ≤ ‖u₀‖ + 2 := by linarith
    let L : BoundedOpSeq H := ⟨lim, hlim_bdd⟩
    refine ⟨L, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    obtain ⟨T, hT_mem, hT_diam⟩ := (Metric.cauchy_iff.mp hf).2 (ε / 4) (by linarith)
    filter_upwards [hT_mem] with u huT
    rw [dist_eq_norm]
    have hle_half : ‖u - L‖ ≤ ε / 2 := by
      refine norm_boundedOpSeq_le_of_forall _ fun k ↦ ?_
      change ‖u.seq k - lim k‖ ≤ ε / 2
      have hev : ∀ᶠ v in f, dist (v.seq k) (lim k) < ε / 4 :=
        hlim_tendsto k (Metric.ball_mem_nhds (lim k) (by linarith))
      obtain ⟨v, hvT, hvk⟩ := hf.1.nonempty_of_mem (Filter.inter_mem hT_mem hev)
      change dist (v.seq k) (lim k) < ε / 4 at hvk
      have huv : dist u v < ε / 4 := hT_diam u huT v hvT
      rw [dist_eq_norm] at hvk huv
      have huv_k : ‖u.seq k - v.seq k‖ ≤ ε / 4 :=
        (norm_seq_le_norm (u - v) k).trans huv.le
      have htri : ‖u.seq k - lim k‖ < ε / 4 + ε / 4 :=
        (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt (add_lt_add_of_le_of_lt huv_k hvk)
      linarith
    linarith

private noncomputable instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : CStarAlgebra (BoundedOpSeq H) where

private def c0Ideal (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : TwoSidedIdeal (BoundedOpSeq H) :=
  TwoSidedIdeal.mk' { f : BoundedOpSeq H | Tendsto (fun n ↦ ‖f.seq n‖) atTop (𝓝 0) }
    (by change Tendsto (fun _ : ℕ ↦ ‖(0 : H →L[ℂ] H)‖) atTop (𝓝 0); simp)
    (fun {f g} hf hg ↦ by
      change Tendsto (fun n ↦ ‖f.seq n + g.seq n‖) atTop (𝓝 0)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ norm_add_le (f.seq n) (g.seq n)) ?_
      simpa using hf.add hg)
    (fun {f} hf ↦ by
      change Tendsto (fun n ↦ ‖-f.seq n‖) atTop (𝓝 0)
      simpa using hf)
    (fun {f g} hg ↦ by
      change Tendsto (fun n ↦ ‖f.seq n * g.seq n‖) atTop (𝓝 0)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦
        (ContinuousLinearMap.opNorm_comp_le (f.seq n) (g.seq n)).trans
          (mul_le_mul_of_nonneg_right (norm_seq_le_norm f n) (norm_nonneg _))) ?_
      simpa using hg.const_mul ‖f‖)
    (fun {f g} hf ↦ by
      change Tendsto (fun n ↦ ‖f.seq n * g.seq n‖) atTop (𝓝 0)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦
        (ContinuousLinearMap.opNorm_comp_le (f.seq n) (g.seq n)).trans
          (mul_le_mul_of_nonneg_left (norm_seq_le_norm g n) (norm_nonneg _))) ?_
      simpa using hf.mul_const ‖g‖)

private lemma mem_c0Ideal_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {f : BoundedOpSeq H} :
    f ∈ c0Ideal H ↔ Tendsto (fun n ↦ ‖f.seq n‖) atTop (𝓝 0) :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ f

private lemma isClosed_c0Ideal (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : IsClosed (c0Ideal H : Set (BoundedOpSeq H)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u f hu hlim
  rw [SetLike.mem_coe, mem_c0Ideal_iff]
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := hlim (ε / 2) (half_pos hε)
  have huK : Tendsto (fun n ↦ ‖(u K).seq n‖) atTop (𝓝 0) :=
    (mem_c0Ideal_iff).mp (hu K)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp huK (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have h1 : ‖f.seq n - (u K).seq n‖ ≤ dist f (u K) := by
    rw [dist_comm, norm_sub_rev]; exact norm_seq_le_norm (u K - f) n
  have h2 : dist (u K) f < ε / 2 := hK K le_rfl
  have h3 : ‖(u K).seq n‖ < ε / 2 := by
    have := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
  calc ‖f.seq n‖
      ≤ ‖f.seq n - (u K).seq n‖ + ‖(u K).seq n‖ := by
        have h := norm_add_le (f.seq n - (u K).seq n) ((u K).seq n)
        rwa [sub_add_cancel] at h
    _ ≤ dist (u K) f + ‖(u K).seq n‖ := by rw [dist_comm]; linarith
    _ < ε / 2 + ε / 2 := add_lt_add h2 h3
    _ = ε := add_halves ε

private lemma norm_ucp_apply_le {A H : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Φ : A →CP (H →L[ℂ] H)) (hΦ1 : Φ 1 = 1) (a : A) :
    ‖Φ a‖ ≤ ‖a‖ := by
  have hsq : ‖Φ.stinespringOp‖ ^ 2 ≤ 1 := by
    rw [Φ.norm_stinespringOp_sq, hΦ1]
    exact ContinuousLinearMap.norm_id_le
  have hop : ‖Φ.toContinuousLinearMap‖ ≤ 1 := by
    rw [← Φ.norm_stinespringOp_sq_eq_opNorm]
    exact hsq
  exact (Φ.toContinuousLinearMap.le_opNorm a).trans
    (mul_le_of_le_one_left (norm_nonneg a) hop)

end BoundedSequences

/-! ### Arveson's unique-extension characterization and hyperrigidity reduction
-/

section HyperrigidityReduction

/-- **Arveson's unique-extension characterization of hyperrigidity** (`\cite{MR2823981}`,
Theorem 2.1): an operator subsystem $S \subset A$ generating $A$ is hyperrigid in $A$ if and only
if for every Hilbert space $H$ and every unital $\star$-representation
$\pi : A \to \mathcal{B}(H)$, the restriction $\pi|_S$ has the unique extension property. -/
theorem isHyperrigid_iff_forall_hasUniqueExtensionProperty {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (S : OperatorSubsystem A) :
    IsHyperrigid.{uH} S ↔
      S.cstarClosure = ⊤ ∧
        ∀ {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
          (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)),
          HasUniqueExtensionProperty S (π.toAlgHom.toLinearMap.comp S.subtype) := by
  refine ⟨fun ⟨hgen, hhyp⟩ ↦ ⟨hgen, fun {H} _ _ _ π ↦ ?_⟩,
    fun ⟨hgen, huep⟩ ↦ ⟨hgen, fun {H} _ _ _ π Φ hΦ1 hconv a₀ ↦ ?_⟩⟩
  · -- (→) Constant sequence Φ_n = ψ
    let πCP : A →CP (H →L[ℂ] H) :=
      CompletelyPositiveMapClass.toCompletelyPositiveLinearMap π.toNonUnitalStarAlgHom
    have hπCP : πCP ∈ ucpExtensionSet S (π.toAlgHom.toLinearMap.comp S.subtype) :=
      ⟨map_one π, fun _ ↦ rfl⟩
    refine ⟨⟨πCP, hπCP, fun ψ hψ ↦ ?_⟩, fun ψ hψ ↦ ?_⟩
    · refine cp_ext fun a ↦ ?_
      have ht := hhyp π (fun _ ↦ ψ) (fun _ ↦ hψ.1) (fun x ↦ by simp [hψ.2 x]) a
      exact sub_eq_zero.mp (norm_le_zero_iff.mp (tendsto_const_nhds_iff.mp ht).le)
    · have hψ_eq : ψ = πCP := by
        refine cp_ext fun a ↦ ?_
        have ht := hhyp π (fun _ ↦ ψ) (fun _ ↦ hψ.1) (fun x ↦ by simp [hψ.2 x]) a
        exact sub_eq_zero.mp (norm_le_zero_iff.mp (tendsto_const_nhds_iff.mp ht).le)
      exact ⟨π, by rw [hψ_eq]; rfl⟩
  · -- (←) Quotient C⋆-algebra ℓ∞(ℕ, B(H)) / c₀(ℕ, B(H)) and UniversalGNSSpace
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    have hex : ∀ m : ℕ, ∃ n ≥ m, ε ≤ ‖Φ n a₀ - π a₀‖ := fun m ↦ by
      obtain ⟨n, hnm, hdist⟩ := hfreq m
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
      exact ⟨n, hnm, hdist⟩
    let subseq : ℕ → ℕ := Nat.rec (Classical.choose (hex 0))
      fun k prev ↦ Classical.choose (hex (prev + 1))
    have hsubseq_strict : StrictMono subseq := strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_succ_le (Classical.choose_spec (hex (subseq k + 1))).1
    have hsubseq_ge : ∀ k : ℕ, ε ≤ ‖Φ (subseq k) a₀ - π a₀‖ := fun k ↦ by
      cases k with
      | zero => exact (Classical.choose_spec (hex 0)).2
      | succ k => exact (Classical.choose_spec (hex (subseq k + 1))).2
    have : IsClosed (c0Ideal H : Set (BoundedOpSeq H)) := isClosed_c0Ideal H
    let Q := BoundedOpSeq H ⧸ c0Ideal H
    obtain ⟨HQ, _, _, _, ρQ, hρQ_iso⟩ := CStarAlgebra.exists_unital_isometric_starAlgHom Q
    have hΦ_bdd (a : A) : BddAbove (Set.range fun k ↦ ‖Φ (subseq k) a‖) := by
      refine ⟨‖a‖, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact norm_ucp_apply_le (Φ (subseq k)) (hΦ1 (subseq k)) a
    let Ψ : A →CP (HQ →L[ℂ] HQ) :=
      { toLinearMap :=
          { toFun := fun a ↦ ρQ (TwoSidedIdeal.Quotient.mk (c0Ideal H)
              ⟨fun k ↦ Φ (subseq k) a, hΦ_bdd a⟩)
            map_add' := fun a b ↦ by
              have hseq : (⟨fun k ↦ Φ (subseq k) (a + b), hΦ_bdd (a + b)⟩ : BoundedOpSeq H) =
                  ⟨fun k ↦ Φ (subseq k) a, hΦ_bdd a⟩ +
                    ⟨fun k ↦ Φ (subseq k) b, hΦ_bdd b⟩ :=
                boundedOpSeq_ext fun k ↦ map_add (Φ (subseq k)) a b
              rw [hseq, map_add, map_add]
            map_smul' := fun c a ↦ by
              have hseq : (⟨fun k ↦ Φ (subseq k) (c • a), hΦ_bdd (c • a)⟩ : BoundedOpSeq H) =
                  c • ⟨fun k ↦ Φ (subseq k) a, hΦ_bdd a⟩ :=
                boundedOpSeq_ext fun k ↦ map_smul (Φ (subseq k)) c a
              rw [hseq, TwoSidedIdeal.Quotient.mk_smul_complex, map_smul, RingHom.id_apply] }
        map_cstarMatrix_nonneg' := fun m M hM ↦ by
          let _ : PartialOrder (BoundedOpSeq H) := CStarAlgebra.spectralOrder (BoundedOpSeq H)
          have _ : StarOrderedRing (BoundedOpSeq H) :=
            CStarAlgebra.spectralOrderedRing (BoundedOpSeq H)
          let qHom : BoundedOpSeq H →⋆ₙₐ[ℂ] (HQ →L[ℂ] HQ) :=
            { toFun := fun x ↦ ρQ (TwoSidedIdeal.Quotient.mk (c0Ideal H) x)
              map_zero' := by rw [map_zero, map_zero]
              map_add' := fun x y ↦ by rw [map_add, map_add]
              map_mul' := fun x y ↦ by rw [map_mul, map_mul]
              map_smul' := fun c x ↦ by rw [TwoSidedIdeal.Quotient.mk_smul_complex, map_smul]; rfl
              map_star' := fun x ↦ by rw [TwoSidedIdeal.Quotient.mk_star, map_star] }
          obtain ⟨R, hM_eq⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
          let Mseq : CStarMatrix (Fin m) (Fin m) (BoundedOpSeq H) :=
            fun i j ↦ ⟨fun k ↦ Φ (subseq k) ((star R * R) i j), hΦ_bdd ((star R * R) i j)⟩
          have hMseq_nonneg : 0 ≤ Mseq := by
            rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
            intro v
            have hk_pos : ∀ k : ℕ, 0 ≤ ((∑ i : Fin m, ∑ j : Fin m,
                star (v i) * Mseq i j * v j).seq k) := fun k ↦ by
              have hpos_k := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp
                ((Φ (subseq k)).map_cstarMatrix_nonneg' m (star R * R) (star_mul_self_nonneg R))
                (fun i ↦ (v i).seq k)
              simp only [seq_sum, seq_mul, seq_star, Mseq, CStarMatrix.map_apply] at hpos_k ⊢
              exact hpos_k
            have hk_sq : ∀ k : ℕ, ∃ B_k : H →L[ℂ] H,
                star B_k * B_k = (∑ i : Fin m, ∑ j : Fin m,
                  star (v i) * Mseq i j * v j).seq k ∧ ‖B_k‖ ≤
                  Real.sqrt ‖∑ i : Fin m, ∑ j : Fin m, star (v i) * Mseq i j * v j‖ := by
              intro k
              obtain ⟨B_k, hBk⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hk_pos k)
              refine ⟨B_k, hBk.symm, ?_⟩
              apply Real.le_sqrt_of_sq_le
              rw [sq, ← CStarRing.norm_star_mul_self, ← hBk]
              exact norm_seq_le_norm _ k
            let B : BoundedOpSeq H :=
              ⟨fun k ↦ Classical.choose (hk_sq k),
               ⟨Real.sqrt ‖∑ i : Fin m, ∑ j : Fin m, star (v i) * Mseq i j * v j‖, by
                 rintro _ ⟨k, rfl⟩; exact (Classical.choose_spec (hk_sq k)).2⟩⟩
            have hBsq : star B * B = ∑ i : Fin m, ∑ j : Fin m, star (v i) * Mseq i j * v j :=
              boundedOpSeq_ext fun k ↦ (Classical.choose_spec (hk_sq k)).1
            rw [← hBsq]
            exact star_mul_self_nonneg B
          have heq : M.map (fun a ↦ ρQ (TwoSidedIdeal.Quotient.mk (c0Ideal H)
              ⟨fun k ↦ Φ (subseq k) a, hΦ_bdd a⟩)) =
              CStarMatrix.mapₙₐ qHom Mseq := by
            refine CStarMatrix.ext fun i j ↦ ?_
            rw [CStarMatrix.map_apply, CStarMatrix.mapₙₐ_apply]
            have hMij :
                (⟨fun k ↦ Φ (subseq k) (M i j), hΦ_bdd (M i j)⟩ : BoundedOpSeq H) = Mseq i j :=
              boundedOpSeq_ext fun k ↦ by rw [hM_eq]
            rw [hMij]
            rfl
          change 0 ≤ M.map (fun a ↦ ρQ (TwoSidedIdeal.Quotient.mk (c0Ideal H)
              ⟨fun k ↦ Φ (subseq k) a, hΦ_bdd a⟩))
          rw [heq]
          exact map_nonneg (CStarMatrix.mapₙₐ qHom) hMseq_nonneg }
    let πQ : A →⋆ₐ[ℂ] (HQ →L[ℂ] HQ) :=
      { toFun := fun a ↦ ρQ (TwoSidedIdeal.Quotient.mk (c0Ideal H)
          ⟨fun _ ↦ π a, ⟨‖π a‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩)
        map_one' := by
          have hseq : (⟨fun _ : ℕ ↦ π 1, ⟨‖π 1‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩ :
              BoundedOpSeq H) = 1 := boundedOpSeq_ext fun _ ↦ map_one π
          rw [hseq, TwoSidedIdeal.Quotient.mk_one, map_one]
        map_mul' := fun a b ↦ by
          have hseq : (⟨fun _ : ℕ ↦ π (a * b), ⟨‖π (a * b)‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩ :
              BoundedOpSeq H) =
              ⟨fun _ ↦ π a, ⟨‖π a‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩ *
                ⟨fun _ ↦ π b, ⟨‖π b‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩ :=
            boundedOpSeq_ext fun _ ↦ map_mul π a b
          rw [hseq, map_mul, map_mul]
        map_zero' := by
          have hseq : (⟨fun _ : ℕ ↦ π 0, ⟨‖π 0‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩ :
              BoundedOpSeq H) = 0 := boundedOpSeq_ext fun _ ↦ map_zero π
          rw [hseq, map_zero, map_zero]
        map_add' := fun a b ↦ by
          have hseq : (⟨fun _ : ℕ ↦ π (a + b), ⟨‖π (a + b)‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩ :
              BoundedOpSeq H) =
              ⟨fun _ ↦ π a, ⟨‖π a‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩ +
                ⟨fun _ ↦ π b, ⟨‖π b‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩ :=
            boundedOpSeq_ext fun _ ↦ map_add π a b
          rw [hseq, map_add, map_add]
        commutes' := fun c ↦ by
          have hseq : (⟨fun _ : ℕ ↦ π (algebraMap ℂ A c),
              ⟨‖π (algebraMap ℂ A c)‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩ :
              BoundedOpSeq H) = c • (1 : BoundedOpSeq H) :=
            boundedOpSeq_ext fun _ ↦ by
              rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]; rfl
          rw [hseq, TwoSidedIdeal.Quotient.mk_smul_complex, TwoSidedIdeal.Quotient.mk_one,
            map_smul, map_one, Algebra.algebraMap_eq_smul_one]
        map_star' := fun a ↦ by
          have hseq : (⟨fun _ : ℕ ↦ π (star a),
              ⟨‖π (star a)‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩ :
              BoundedOpSeq H) =
              star ⟨fun _ ↦ π a, ⟨‖π a‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩ :=
            boundedOpSeq_ext fun _ ↦ map_star π a
          rw [hseq, TwoSidedIdeal.Quotient.mk_star, map_star] }
    have hΨ_ext : Ψ ∈ ucpExtensionSet S (πQ.toAlgHom.toLinearMap.comp S.subtype) := by
      rw [mem_ucpExtensionSet_iff]
      refine ⟨?_, fun x ↦ ?_⟩
      · change ρQ (TwoSidedIdeal.Quotient.mk (c0Ideal H)
            ⟨fun k ↦ Φ (subseq k) 1, hΦ_bdd 1⟩) = 1
        have hseq : (⟨fun k ↦ Φ (subseq k) 1, hΦ_bdd 1⟩ : BoundedOpSeq H) = 1 :=
          boundedOpSeq_ext fun k ↦ hΦ1 (subseq k)
        rw [hseq, TwoSidedIdeal.Quotient.mk_one, map_one]
      · change ρQ (TwoSidedIdeal.Quotient.mk (c0Ideal H)
            ⟨fun k ↦ Φ (subseq k) (x : A), hΦ_bdd (x : A)⟩) =
          ρQ (TwoSidedIdeal.Quotient.mk (c0Ideal H)
            ⟨fun _ ↦ π (x : A), ⟨‖π (x : A)‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩)
        congr 1
        rw [TwoSidedIdeal.Quotient.eq, mem_c0Ideal_iff]
        exact (hconv x).comp hsubseq_strict.tendsto_atTop
    have hπQ_ext :
        CompletelyPositiveMapClass.toCompletelyPositiveLinearMap πQ.toNonUnitalStarAlgHom ∈
          ucpExtensionSet S (πQ.toAlgHom.toLinearMap.comp S.subtype) :=
      mem_ucpExtensionSet_iff.mpr ⟨map_one πQ, fun _ ↦ rfl⟩
    obtain ⟨⟨_, _, hπQ_uniq⟩, _⟩ := huep πQ
    have hΨ_eq_πQ : Ψ =
        CompletelyPositiveMapClass.toCompletelyPositiveLinearMap πQ.toNonUnitalStarAlgHom :=
      (hπQ_uniq Ψ hΨ_ext).trans (hπQ_uniq _ hπQ_ext).symm
    have ha0 : Ψ a₀ = πQ a₀ := DFunLike.congr_fun hΨ_eq_πQ a₀
    have hmk0 : TwoSidedIdeal.Quotient.mk (c0Ideal H)
        (⟨fun k ↦ Φ (subseq k) a₀, hΦ_bdd a₀⟩ -
          ⟨fun _ ↦ π a₀, ⟨‖π a₀‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact hρQ_iso.injective ha0
    rw [TwoSidedIdeal.Quotient.eq_zero_iff_mem, mem_c0Ideal_iff] at hmk0
    have hlim_ge : ε ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds hmk0 hsubseq_ge
    linarith

private def conjStarAlgEquiv {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (U : H ≃ₗᵢ[ℂ] K) : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (K →L[ℂ] K) where
  toFun T := U.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (T.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  invFun T := U.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (T.comp U.toContinuousLinearEquiv.toContinuousLinearMap)
  left_inv T := by ext x; simp
  right_inv T := by ext k; simp
  map_mul' T₁ T₂ := by ext k; simp
  map_add' T₁ T₂ := by ext k; simp
  map_smul' c T := by ext k; simp
  map_star' T := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint]
    refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ ?_
    calc ⟪U (T.adjoint (U.symm x)), y⟫_ℂ
        = ⟪T.adjoint (U.symm x), U.symm y⟫_ℂ :=
            LinearIsometryEquiv.inner_map_eq_flip U (T.adjoint (U.symm x)) y
      _ = ⟪U.symm x, T (U.symm y)⟫_ℂ := ContinuousLinearMap.adjoint_inner_left T _ _
      _ = ⟪x, U (T (U.symm y))⟫_ℂ := by
            rw [← inner_conj_symm,
              ← LinearIsometryEquiv.inner_map_eq_flip U (T (U.symm y)) x, inner_conj_symm]

private lemma exists_unitary_amplifyStarAlgHom_of_matrix_rep {m : ℕ} [NeZero m]
    {A : Type*} {K : Type uH} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (πM : CStarMatrix (Fin m) (Fin m) A →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    ∃ (H : Type uH) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (U : PiLp 2 (fun _ : Fin m ↦ H) ≃ₗᵢ[ℂ] K),
      πM = (conjStarAlgEquiv U).toStarAlgHom.comp (amplifyStarAlgHom m π) := by
  let i₀ : Fin m := ⟨0, NeZero.pos m⟩
  let E (i j : Fin m) : K →L[ℂ] K := πM (scalarStarAlgHom (Fin m) A (stdBasis i j))
  have hE_mul (i j k l : Fin m) : E i j * E k l = if j = k then E i l else 0 := by
    dsimp [E]
    rw [← map_mul, ← map_mul, stdBasis_mul]
    split_ifs <;> simp
  have hE_star (i j : Fin m) : star (E i j) = E j i := by
    dsimp [E]
    rw [← map_star, ← map_star, star_stdBasis]
  have hE_sum : ∑ j : Fin m, E j j = 1 := by
    dsimp [E]
    rw [← map_sum, ← map_sum]
    have hsum1 : ∑ j : Fin m, stdBasis j j = (1 : CStarMatrix (Fin m) (Fin m) ℂ) := by
      refine CStarMatrix.ext fun a b ↦ ?_
      simp only [CStarMatrix.sum_apply, stdBasis_apply, CStarMatrix.one_apply]
      by_cases hab : a = b
      · subst hab; rw [Finset.sum_eq_single a] <;> simp
      · simp [hab]
    rw [hsum1, map_one, map_one]
  let P₀ : K →L[ℂ] K := E i₀ i₀
  have hP₀_idem : P₀ * P₀ = P₀ := by simpa [P₀] using hE_mul i₀ i₀ i₀ i₀
  have hP₀_adj : P₀.adjoint = P₀ := by
    rw [← ContinuousLinearMap.star_eq_adjoint]; simpa [P₀] using hE_star i₀ i₀
  let H : Submodule ℂ K := LinearMap.range P₀.toLinearMap
  have hH_mem_iff (v : K) : v ∈ H ↔ P₀ v = v := by
    refine ⟨?_, fun hv ↦ ⟨v, hv⟩⟩
    rintro ⟨w, rfl⟩
    exact DFunLike.congr_fun hP₀_idem w
  have hH_closed : IsClosed (H : Set K) := by
    have heq : (H : Set K) = (fun v : K ↦ P₀ v - v) ⁻¹' {0} := by
      ext v; simp [SetLike.mem_coe, hH_mem_iff, sub_eq_zero]
    rw [heq]
    exact isClosed_singleton.preimage (P₀.continuous.sub continuous_id)
  have : CompleteSpace H := hH_closed.completeSpace_coe
  let cornerOp (a : A) : H →L[ℂ] H :=
    let f : H →ₗ[ℂ] H :=
      { toFun := fun ξ ↦ ⟨πM (singleEntry i₀ i₀ a) ξ.1, by
          rw [hH_mem_iff]
          have hcomm : P₀ * πM (singleEntry i₀ i₀ a) = πM (singleEntry i₀ i₀ a) := by
            dsimp [P₀, E]
            rw [scalarStarAlgHom_stdBasis_eq_singleEntry_one, ← map_mul,
              singleEntry_mul_singleEntry]
            simp
          calc P₀ (πM (singleEntry i₀ i₀ a) ξ.1)
              = (P₀ * πM (singleEntry i₀ i₀ a)) ξ.1 := rfl
            _ = πM (singleEntry i₀ i₀ a) ξ.1 := by rw [hcomm]⟩
        map_add' := fun ξ η ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun c ξ ↦ Subtype.ext (map_smul _ _ _) }
    f.mkContinuous ‖πM (singleEntry i₀ i₀ a)‖ fun ξ ↦
      (πM (singleEntry i₀ i₀ a)).le_opNorm ξ.1
  let π : A →⋆ₐ[ℂ] (H →L[ℂ] H) :=
    { toFun := cornerOp
      map_one' := by
        ext ξ
        change πM (singleEntry i₀ i₀ 1) ξ.1 = ξ.1
        rw [← scalarStarAlgHom_stdBasis_eq_singleEntry_one]
        exact (hH_mem_iff ξ.1).mp ξ.2
      map_mul' := fun a b ↦ by
        ext ξ
        change πM (singleEntry i₀ i₀ (a * b)) ξ.1 =
          πM (singleEntry i₀ i₀ a) (πM (singleEntry i₀ i₀ b) ξ.1)
        have hmul : singleEntry i₀ i₀ (a * b) =
            singleEntry i₀ i₀ a * singleEntry i₀ i₀ b := by
          rw [singleEntry_mul_singleEntry]; simp
        rw [hmul, map_mul]; rfl
      map_zero' := by
        ext ξ; change πM (singleEntry i₀ i₀ 0) ξ.1 = 0
        simp [singleEntry_zero]
      map_add' := fun a b ↦ by
        ext ξ
        change πM (singleEntry i₀ i₀ (a + b)) ξ.1 =
          πM (singleEntry i₀ i₀ a) ξ.1 + πM (singleEntry i₀ i₀ b) ξ.1
        rw [singleEntry_add, map_add]; rfl
      commutes' := fun c ↦ by
        ext ξ
        change πM (singleEntry i₀ i₀ (algebraMap ℂ A c)) ξ.1 = c • ξ.1
        rw [Algebra.algebraMap_eq_smul_one, singleEntry_smul, map_smul,
          ← scalarStarAlgHom_stdBasis_eq_singleEntry_one, _root_.smul_apply,
          (hH_mem_iff ξ.1).mp ξ.2]
      map_star' := fun a ↦ by
        rw [ContinuousLinearMap.star_eq_adjoint]
        refine ContinuousLinearMap.eq_adjoint_iff _ _ |>.mpr fun ξ η ↦ ?_
        change ⟪πM (singleEntry i₀ i₀ (star a)) ξ.1, η.1⟫_ℂ =
          ⟪ξ.1, πM (singleEntry i₀ i₀ a) η.1⟫_ℂ
        rw [← star_singleEntry, map_star, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_left] }
  let Ulin : PiLp 2 (fun _ : Fin m ↦ H) ≃ₗ[ℂ] K :=
    { toFun := fun x ↦ ∑ j : Fin m, E j i₀ (x.ofLp j).1
      invFun := fun k ↦ (WithLp.equiv 2 (Fin m → H)).symm fun j ↦
        ⟨E i₀ j k, by
          rw [hH_mem_iff]
          have hmul : P₀ * E i₀ j = E i₀ j := by simpa [P₀] using hE_mul i₀ i₀ i₀ j
          calc P₀ (E i₀ j k) = (P₀ * E i₀ j) k := rfl
            _ = E i₀ j k := by rw [hmul]⟩
      map_add' := fun x y ↦ by
        simp only [PiLp.add_apply, Submodule.coe_add, map_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [PiLp.smul_apply, Submodule.coe_smul, map_smul, Finset.smul_sum,
          RingHom.id_apply]
      left_inv := fun x ↦ PiLp.ext fun j ↦ Subtype.ext <| by
        change E i₀ j (∑ l : Fin m, E l i₀ (x.ofLp l).1) = (x.ofLp j).1
        rw [map_sum, Finset.sum_eq_single j]
        · have hmul : E i₀ j (E j i₀ (x.ofLp j).1) = P₀ (x.ofLp j).1 := by
            have := DFunLike.congr_fun (hE_mul i₀ j j i₀) (x.ofLp j).1
            simpa [P₀] using this
          rw [hmul, (hH_mem_iff (x.ofLp j).1).mp (x.ofLp j).2]
        · intro l _ hl
          have := DFunLike.congr_fun (hE_mul i₀ j l i₀) (x.ofLp l).1
          simpa [Ne.symm hl] using this
        · intro hj; exact absurd (Finset.mem_univ j) hj
      right_inv := fun k ↦ by
        change ∑ j : Fin m, E j i₀ (E i₀ j k) = k
        have hterm (j : Fin m) : E j i₀ (E i₀ j k) = E j j k := by
          have := DFunLike.congr_fun (hE_mul j i₀ i₀ j) k
          simpa using this
        simp_rw [hterm, ← _root_.sum_apply, hE_sum, _root_.one_apply_eq_self] }
  let U : PiLp 2 (fun _ : Fin m ↦ H) ≃ₗᵢ[ℂ] K :=
    { Ulin with
      norm_map' := fun x ↦ by
        have hinner : (⟪Ulin x, Ulin x⟫_ℂ : ℂ) = ⟪x, x⟫_ℂ := by
          rw [PiLp.inner_apply]
          change ⟪∑ j : Fin m, E j i₀ (x.ofLp j).1, ∑ l : Fin m, E l i₀ (x.ofLp l).1⟫_ℂ =
            ∑ j : Fin m, ⟪x.ofLp j, x.ofLp j⟫_ℂ
          rw [sum_inner]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [inner_sum, Finset.sum_eq_single j]
          · have hadj : (E j i₀).adjoint = E i₀ j := by
              rw [← ContinuousLinearMap.star_eq_adjoint]; exact hE_star j i₀
            rw [← ContinuousLinearMap.adjoint_inner_right, hadj]
            have hmul : E i₀ j (E j i₀ (x.ofLp j).1) = P₀ (x.ofLp j).1 := by
              have := DFunLike.congr_fun (hE_mul i₀ j j i₀) (x.ofLp j).1
              simpa [P₀] using this
            rw [hmul, (hH_mem_iff (x.ofLp j).1).mp (x.ofLp j).2]; rfl
          · intro l _ hl
            have hadj : (E j i₀).adjoint = E i₀ j := by
              rw [← ContinuousLinearMap.star_eq_adjoint]; exact hE_star j i₀
            rw [← ContinuousLinearMap.adjoint_inner_right, hadj]
            have hzero := DFunLike.congr_fun (hE_mul i₀ j l i₀) (x.ofLp l).1
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm hl)] at hzero
            change (E i₀ j) ((E l i₀) (x.ofLp l).1) = 0 at hzero
            rw [hzero, inner_zero_right]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at hinner
        have hsqR : ‖Ulin x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast hinner
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsqR }
  refine ⟨H, inferInstance, inferInstance, inferInstance, π, U, StarAlgHom.ext fun M ↦ ?_⟩
  ext k
  obtain ⟨x, rfl⟩ := U.surjective k
  change πM M (U x) = U ((amplifyStarAlgHom m π M) (U.symm (U x)))
  rw [LinearIsometryEquiv.symm_apply_apply]
  change πM M (∑ l : Fin m, E l i₀ (x.ofLp l).1) =
    ∑ j : Fin m, E j i₀ (∑ l : Fin m, π (M j l) (x.ofLp l)).1
  rw [map_sum]
  simp_rw [Submodule.coe_sum, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hMcol : M * scalarStarAlgHom (Fin m) A (stdBasis l i₀) =
      ∑ j : Fin m, scalarStarAlgHom (Fin m) A (stdBasis j i₀) *
        singleEntry i₀ i₀ (M j l) := by
    refine CStarMatrix.ext fun p q ↦ ?_
    simp only [CStarMatrix.mul_apply, scalarStarAlgHom_apply, stdBasis_apply,
      Algebra.algebraMap_eq_smul_one, CStarMatrix.sum_apply, singleEntry_apply]
    rw [Finset.sum_eq_single l, Finset.sum_eq_single p]
    · by_cases hq : i₀ = q
      · subst hq; simp
      · simp [hq]
    · intro j _ hj; simp [hj]
    · intro hp; exact absurd (Finset.mem_univ p) hp
    · intro r _ hr; simp [hr.symm]
    · intro hl; exact absurd (Finset.mem_univ l) hl
  have happ := DFunLike.congr_fun (congrArg πM hMcol) (x.ofLp l).1
  change πM M (E l i₀ (x.ofLp l).1) =
    ∑ j : Fin m, E j i₀ (πM (singleEntry i₀ i₀ (M j l)) (x.ofLp l).1)
  simpa [E, map_mul, map_sum] using happ

/-- **Hyperrigidity equivalence** (Corollary 3.2, second assertion, `ucp.tex:1077-1078`): a
finite-dimensional operator subsystem $S \subset A = C^*(S)$ of a nontrivial unital C⋆-algebra $A$
is hyperrigid in $A$ if and only if $R(S)$ is hyperrigid in $M_{3r}(A)$. -/
theorem isHyperrigid_reducedSystem_iff {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Nontrivial A] (S : OperatorSubsystem A) [FiniteDimensional ℂ S] :
    IsHyperrigid.{uH} S ↔ IsHyperrigid.{uH} (reducedSystem S) := by
  have hr : NeZero (reductionRank S) := ⟨by have := one_le_reductionRank S; omega⟩
  have hfin : Nonempty (Fin (3 * reductionRank S)) :=
    Fin.pos_iff_nonempty.mp (by have := one_le_reductionRank S; omega)
  rw [isHyperrigid_iff_forall_hasUniqueExtensionProperty S,
    isHyperrigid_iff_forall_hasUniqueExtensionProperty (reducedSystem S)]
  constructor
  · rintro ⟨hgen, huep⟩
    refine ⟨cstarClosure_reducedSystem S hgen, fun {K} _ _ _ πM ↦ ?_⟩
    obtain ⟨H, _, _, _, π, U, hπM⟩ := exists_unitary_amplifyStarAlgHom_of_matrix_rep πM
    have hφ_ucp : IsSubsystemUCP S (π.toAlgHom.toLinearMap.comp S.subtype) :=
      ⟨by simp, fun k M hM ↦ by
        have heq : M.map (π.toAlgHom.toLinearMap.comp S.subtype) =
            CStarMatrix.mapₙₐ π.toNonUnitalStarAlgHom (M.map S.subtype) := by ext i j; rfl
        rw [heq]
        exact map_nonneg (CStarMatrix.mapₙₐ π.toNonUnitalStarAlgHom) hM⟩
    have huep_amp : HasUniqueExtensionProperty (reducedSystem S)
        ((amplifyStarAlgHom (3 * reductionRank S) π).toAlgHom.toLinearMap.comp
          (reducedSystem S).subtype) := by
      have hrest_eq : (amplifyStarAlgHom (3 * reductionRank S) π).toAlgHom.toLinearMap.comp
          (reducedSystem S).subtype =
          (starAlgEquivToLinearMap (blockOpEquiv (3 * reductionRank S) H)).comp
            (reducedMap S (π.toAlgHom.toLinearMap.comp S.subtype)) := by
        refine LinearMap.ext fun M ↦ ?_
        apply (blockOpEquiv (3 * reductionRank S) H).symm.injective
        ext i j
        rfl
      rw [hrest_eq]
      exact (hasUniqueExtensionProperty_conj_equiv (reducedSystem S) _
        (blockOpEquiv (3 * reductionRank S) H)).mp
        ((hasUniqueExtensionProperty_reducedMap_iff S hφ_ucp).mp (huep π))
    have hπM_eq : πM.toAlgHom.toLinearMap.comp (reducedSystem S).subtype =
        (starAlgEquivToLinearMap (conjStarAlgEquiv U)).comp
          ((amplifyStarAlgHom (3 * reductionRank S) π).toAlgHom.toLinearMap.comp
            (reducedSystem S).subtype) := by
      refine LinearMap.ext fun M ↦ ?_
      exact DFunLike.congr_fun hπM M.1
    rw [hπM_eq]
    exact (hasUniqueExtensionProperty_conj_equiv (reducedSystem S) _ (conjStarAlgEquiv U)).mp
      huep_amp
  · rintro ⟨hgenR, huepR⟩
    have hgen : S.cstarClosure = ⊤ := by
      by_contra hne
      let I_S := S.cstarClosure
      let M_S : StarSubalgebra ℂ
          (CStarMatrix (Fin (3 * reductionRank S)) (Fin (3 * reductionRank S)) A) :=
        { carrier := { M | ∀ i j, M i j ∈ I_S }
          mul_mem' := fun {M N} hM hN i j ↦ by
            change (∑ k : Fin (3 * reductionRank S), M i k * N k j) ∈ I_S
            exact I_S.sum_mem fun k _ ↦ I_S.mul_mem (hM i k) (hN k j)
          one_mem' := fun i j ↦ by
            rw [CStarMatrix.one_apply]; split_ifs
            · exact I_S.one_mem
            · exact I_S.zero_mem
          add_mem' := fun {M N} hM hN i j ↦ I_S.add_mem (hM i j) (hN i j)
          zero_mem' := fun _ _ ↦ I_S.zero_mem
          algebraMap_mem' := fun c i j ↦ by
            rw [CStarMatrix.algebraMap_apply]; split_ifs
            · exact I_S.algebraMap_mem c
            · exact I_S.zero_mem
          star_mem' := fun {M} hM i j ↦ I_S.star_mem' (hM j i) }
      have hM_closed : IsClosed
          (M_S : Set (CStarMatrix (Fin (3 * reductionRank S))
            (Fin (3 * reductionRank S)) A)) := by
        have heq : (M_S : Set (CStarMatrix (Fin (3 * reductionRank S))
            (Fin (3 * reductionRank S)) A)) =
            ⋂ i : Fin (3 * reductionRank S), ⋂ j : Fin (3 * reductionRank S),
              (fun M : CStarMatrix (Fin (3 * reductionRank S))
                (Fin (3 * reductionRank S)) A ↦ M i j) ⁻¹' (I_S : Set A) := by
          ext M; change (∀ i j, M i j ∈ I_S) ↔ _; simp
        rw [heq]
        have hI_closed : IsClosed (I_S : Set A) := S.isClosed_cstarClosure
        exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
          hI_closed.preimage ((continuous_apply j).comp (continuous_apply i))
      have hR_sub :
          (reducedSystem S : Set (CStarMatrix (Fin (3 * reductionRank S))
            (Fin (3 * reductionRank S)) A)) ⊆
            (M_S : Set (CStarMatrix (Fin (3 * reductionRank S))
              (Fin (3 * reductionRank S)) A)) := by
        intro M hM i j
        exact S.subset_cstarClosure (reducedSystem_le_matrixSubsystem S hM i j)
      have hM_top : M_S = ⊤ := by
        have hle := (reducedSystem S).cstarClosure_minimal (S := M_S) hR_sub hM_closed
        rw [hgenR] at hle
        exact top_unique hle
      apply hne
      refine top_unique fun a _ ↦ ?_
      let i₀ : Fin (3 * reductionRank S) := ⟨0, by have := one_le_reductionRank S; omega⟩
      have hmem : singleEntry i₀ i₀ a ∈ M_S := hM_top.symm ▸ trivial
      simpa using hmem i₀ i₀
    refine ⟨hgen, fun {H} _ _ _ π ↦ ?_⟩
    have hφ_ucp : IsSubsystemUCP S (π.toAlgHom.toLinearMap.comp S.subtype) :=
      ⟨by simp, fun k M hM ↦ by
        have heq : M.map (π.toAlgHom.toLinearMap.comp S.subtype) =
            CStarMatrix.mapₙₐ π.toNonUnitalStarAlgHom (M.map S.subtype) := by ext i j; rfl
        rw [heq]
        exact map_nonneg (CStarMatrix.mapₙₐ π.toNonUnitalStarAlgHom) hM⟩
    have huep_amp : HasUniqueExtensionProperty (reducedSystem S)
        ((amplifyStarAlgHom (3 * reductionRank S) π).toAlgHom.toLinearMap.comp
          (reducedSystem S).subtype) :=
      huepR (amplifyStarAlgHom (3 * reductionRank S) π)
    have hrest_eq : (amplifyStarAlgHom (3 * reductionRank S) π).toAlgHom.toLinearMap.comp
        (reducedSystem S).subtype =
        (starAlgEquivToLinearMap (blockOpEquiv (3 * reductionRank S) H)).comp
          (reducedMap S (π.toAlgHom.toLinearMap.comp S.subtype)) := by
      refine LinearMap.ext fun M ↦ ?_
      apply (blockOpEquiv (3 * reductionRank S) H).symm.injective
      ext i j
      rfl
    rw [hrest_eq] at huep_amp
    exact (hasUniqueExtensionProperty_reducedMap_iff S hφ_ucp).mpr
      ((hasUniqueExtensionProperty_conj_equiv (reducedSystem S) _
        (blockOpEquiv (3 * reductionRank S) H)).mpr huep_amp)

end HyperrigidityReduction

/-! ### Failure of Arveson's hyperrigidity conjecture in dimension three -/

section CounterexampleDimThree

universe uA

/-- **Arveson's hyperrigidity conjecture** (`\cite{MR2823981}`, Conjecture 4.3): every concrete
operator subsystem $S \subset A = C^*(S)$ for which every irreducible unital
$\star$-representation of $A$ is a boundary representation for $S$ is hyperrigid in $A$. -/
@[expose, nolint defsWithUnderscore]
def ArvesonHyperrigidityConjecture : Prop :=
  ∀ {A : Type uA} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    (S : OperatorSubsystem A),
    S.cstarClosure = ⊤ →
    (∀ {H : Type uA} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)),
      π.toNonUnitalStarAlgHom.IsIrreducible → IsBoundaryRepresentation S π) →
    IsHyperrigid.{uA} S

/-- **Arveson's hyperrigidity conjecture in dimension three**: every three-dimensional concrete
operator subsystem $S \subset A = C^*(S)$ for which every irreducible unital
$\star$-representation of $A$ is a boundary representation for $S$ is hyperrigid in $A$. -/
@[expose, nolint defsWithUnderscore]
def ArvesonHyperrigidityConjectureDimThree : Prop :=
  ∀ {A : Type uA} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    (S : OperatorSubsystem A),
    Module.finrank ℂ S = 3 →
    S.cstarClosure = ⊤ →
    (∀ {H : Type uA} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)),
      π.toNonUnitalStarAlgHom.IsIrreducible → IsBoundaryRepresentation S π) →
    IsHyperrigid.{uA} S

/-- Unconditional reduction of any finite-dimensional counterexample `S` to a three-dimensional
counterexample `reducedSystem S`. -/
theorem not_arvesonHyperrigidityConjectureDimThree_of_counterexample
    {A : Type uA} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    (S : OperatorSubsystem A) [FiniteDimensional ℂ S]
    (hgen : S.cstarClosure = ⊤)
    (hbnd : ∀ {H : Type uA} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)),
      π.toNonUnitalStarAlgHom.IsIrreducible → IsBoundaryRepresentation S π)
    (hnot_hyp : ¬ IsHyperrigid.{uA} S) :
    ¬ ArvesonHyperrigidityConjectureDimThree.{uA} := by
  intro hconj
  have hr : NeZero (reductionRank S) := ⟨by have := one_le_reductionRank S; omega⟩
  have hfin : Nonempty (Fin (3 * reductionRank S)) :=
    Fin.pos_iff_nonempty.mp (by have := one_le_reductionRank S; omega)
  have hdim3 : Module.finrank ℂ (reducedSystem S) = 3 := finrank_reducedSystem S
  have hgen3 : (reducedSystem S).cstarClosure = ⊤ := cstarClosure_reducedSystem S hgen
  have hbnd3 : ∀ {K : Type uA} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (πM : CStarMatrix (Fin (3 * reductionRank S)) (Fin (3 * reductionRank S)) A →⋆ₐ[ℂ]
        (K →L[ℂ] K)),
      πM.toNonUnitalStarAlgHom.IsIrreducible →
        IsBoundaryRepresentation (reducedSystem S) πM := by
    intro K _ _ _ πM hπM_irr
    obtain ⟨H, _, _, _, π, U, hπM⟩ := exists_unitary_amplifyStarAlgHom_of_matrix_rep πM
    have hamp_irr :
        (amplifyStarAlgHom (3 * reductionRank S) π).toNonUnitalStarAlgHom.IsIrreducible := by
      rw [NonUnitalStarAlgHom.isIrreducible_iff_ne_zero_and_commutant_eq_bot] at hπM_irr ⊢
      refine ⟨fun h0 ↦ hπM_irr.1 (NonUnitalStarAlgHom.ext fun M ↦ ?_), ?_⟩
      · change πM M = 0
        rw [hπM, StarAlgHom.comp_apply]
        have hM0 : amplifyStarAlgHom (3 * reductionRank S) π M = 0 := DFunLike.congr_fun h0 M
        rw [hM0, map_zero]
      · refine eq_bot_iff.mpr fun T hT ↦ ?_
        rw [NonUnitalStarAlgHom.mem_commutant_iff] at hT
        have hadT : conjStarAlgEquiv U T ∈ πM.toNonUnitalStarAlgHom.commutant := by
          rw [NonUnitalStarAlgHom.mem_commutant_iff]
          intro M
          change conjStarAlgEquiv U T * πM M = πM M * conjStarAlgEquiv U T
          rw [hπM, StarAlgHom.comp_apply]
          change conjStarAlgEquiv U T *
            conjStarAlgEquiv U (amplifyStarAlgHom (3 * reductionRank S) π M) =
            conjStarAlgEquiv U (amplifyStarAlgHom (3 * reductionRank S) π M) *
              conjStarAlgEquiv U T
          rw [← map_mul, ← map_mul]
          exact congrArg (conjStarAlgEquiv U) (hT M)
        have hadT_bot : conjStarAlgEquiv U T ∈ (⊥ : VonNeumannAlgebra K).toStarSubalgebra := by
          rw [← hπM_irr.2]; exact hadT
        rw [VonNeumannAlgebra.toStarSubalgebra_bot, StarSubalgebra.mem_bot] at hadT_bot
        obtain ⟨c, hc⟩ := hadT_bot
        have hT_scal : T = algebraMap ℂ _ c :=
          (conjStarAlgEquiv U).injective
            (hc.symm.trans (AlgHom.commutes (conjStarAlgEquiv U).toStarAlgHom.toAlgHom c).symm)
        have hT_bot : T ∈
            (⊥ : VonNeumannAlgebra
              (PiLp 2 (fun _ : Fin (3 * reductionRank S) ↦ H))).toStarSubalgebra := by
          rw [hT_scal, VonNeumannAlgebra.toStarSubalgebra_bot, StarSubalgebra.mem_bot]
          exact ⟨c, rfl⟩
        exact hT_bot
    have hπ_irr : π.toNonUnitalStarAlgHom.IsIrreducible :=
      (isIrreducible_amplifyStarAlgHom_iff (3 * reductionRank S) π).mpr hamp_irr
    have hamp_bnd : IsBoundaryRepresentation (reducedSystem S)
        (amplifyStarAlgHom (3 * reductionRank S) π) :=
      (isBoundaryRepresentation_reducedSystem_iff S π).mp (hbnd π hπ_irr)
    refine ⟨hπM_irr, ?_⟩
    have hrest_eq : πM.toAlgHom.toLinearMap.comp (reducedSystem S).subtype =
        (starAlgEquivToLinearMap (conjStarAlgEquiv U)).comp
          ((amplifyStarAlgHom (3 * reductionRank S) π).toAlgHom.toLinearMap.comp
            (reducedSystem S).subtype) := by
      refine LinearMap.ext fun M ↦ ?_
      exact DFunLike.congr_fun hπM M.1
    rw [hrest_eq]
    exact (hasUniqueExtensionProperty_conj_equiv (reducedSystem S) _ (conjStarAlgEquiv U)).mp
      hamp_bnd.2
  have hhyp3 : IsHyperrigid.{uA} (reducedSystem S) := hconj (reducedSystem S) hdim3 hgen3 hbnd3
  exact hnot_hyp ((isHyperrigid_reducedSystem_iff S).mpr hhyp3)

/-- **Failure of Arveson's hyperrigidity conjecture in dimension three**
(Corollary 3.3, `ucp.tex:1097-1100`): Arveson's hyperrigidity conjecture fails for
three-dimensional operator systems. -/
theorem not_arvesonHyperrigidityConjectureDimThree :
    ¬ ArvesonHyperrigidityConjectureDimThree.{uA} := by
  obtain ⟨A, _, _, _, _, S, _, hgen, hbnd, H₀, _, _, _, σ, hnot_uep⟩ :=
    exists_finiteDim_boundary_all_irreps_not_uep.{uA}
  have hnot_hyp : ¬ IsHyperrigid.{uA} S := fun hhyp ↦
    hnot_uep (((isHyperrigid_iff_forall_hasUniqueExtensionProperty S).mp hhyp).2 σ)
  exact not_arvesonHyperrigidityConjectureDimThree_of_counterexample S hgen hbnd hnot_hyp

/-- Arveson's hyperrigidity conjecture fails for finite-dimensional operator systems. -/
theorem not_arvesonHyperrigidityConjecture :
    ¬ ArvesonHyperrigidityConjecture.{uA} := by
  intro hconj
  obtain ⟨A, _, _, _, _, S, _, hgen, hbnd, H₀, _, _, _, σ, hnot_uep⟩ :=
    exists_finiteDim_boundary_all_irreps_not_uep.{uA}
  exact hnot_uep (((isHyperrigid_iff_forall_hasUniqueExtensionProperty S).mp
    (hconj S hgen hbnd)).2 σ)

end CounterexampleDimThree

/-! ### Non-vacuity witness on $S = M_2(\mathbb{C})$ -/

section NonVacuityWitness

/-- Explicit non-vacuity check on the nontrivial noncommutative C⋆-algebra $A = M_2(\mathbb{C})$
with $S = \top : \mathrm{OperatorSubsystem}(M_2(\mathbb{C}))$: all hypotheses of
`ucp_extension_reduction_dim_three` are jointly satisfied, yielding a three-dimensional
operator subsystem $R(S) \subset M_{3r}(M_2(\mathbb{C}))$ generating $M_{3r}(M_2(\mathbb{C}))$
with an affine bijection of UCP extension sets for the identity map $\mathrm{id}_S$. -/
theorem exists_dim_three_reduction_on_mat_two :
    let A := CStarMatrix (Fin 2) (Fin 2) ℂ
    let S : OperatorSubsystem A := ⊤
    Nontrivial A ∧
      S.cstarClosure = ⊤ ∧
      Module.finrank ℂ (reducedSystem S) = 3 ∧
      (reducedSystem S).cstarClosure = ⊤ ∧
      ∃ T : S.matrixSubsystem (Fin (3 * (reductionRank S))),
        (reducedSystem S).carrier =
          Submodule.span ℂ ({1,
            (T : CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) A),
            star (T : CStarMatrix (Fin (3 * (reductionRank S)))
              (Fin (3 * (reductionRank S))) A)} :
            Set (CStarMatrix (Fin (3 * (reductionRank S)))
              (Fin (3 * (reductionRank S))) A)) ∧
        StarSubalgebra.topologicalClosure
          (StarAlgebra.adjoin ℂ ({(T : CStarMatrix (Fin (3 * (reductionRank S)))
            (Fin (3 * (reductionRank S))) A)} :
            Set (CStarMatrix (Fin (3 * (reductionRank S)))
              (Fin (3 * (reductionRank S))) A))) = ⊤ := by
  intro A S
  have hfinA : Module.Finite ℂ A :=
    show Module.Finite ℂ (Matrix (Fin 2) (Fin 2) ℂ) from inferInstance
  have : FiniteDimensional ℂ S := Module.Finite.equiv (OperatorSubsystem.topEquiv A)
  have hgen : S.cstarClosure = ⊤ := OperatorSubsystem.cstarClosure_top
  obtain ⟨hdim3, hgen3, _, hT⟩ := ucp_extension_reduction_dim_three.{0, 0} S hgen
  exact ⟨inferInstance, hgen, hdim3, hgen3, hT⟩

end NonVacuityWitness

end Papers.arxiv_2609_38539

end
