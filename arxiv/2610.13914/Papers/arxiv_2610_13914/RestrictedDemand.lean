module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tati V D N Eswar and Jithin Ravi, "Heterogeneous Demand-Private Coded Caching: Exact
Characterization for Two Users and Two Files", arXiv:2610.13914 (v1),
https://arxiv.org/abs/2610.13914. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2610_13914.Model

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Restricted Demand Subset Reduction and Scheme Operations

Formalizes Definition 1 of the $(N, NK, \mathbf{M}_{\mathrm{exp}},
\mathbf{F}, R)$ $\mathcal{D}_{\mathcal{RS}}$-non-private heterogeneous coded caching scheme,
Theorem 1 (`results.tex`, Section III-A; proved in `apdx.tex`, Appendix A) reducing
demand-private coded caching to $\mathcal{D}_{\mathcal{RS}}$-non-private coded caching in both the
one-shot and normalized blocklength-$n$ settings, the stronger library-leakage secrecy property
$I(\overline{D}_{-k}; Z_k, X_{\overline{D}}, D_k, \overline{W}) = 0$ (`discussion.tex` Section V),
stack-swapping symmetry for $N = K = 2$, and deterministic block concatenation for memory-sharing.

## Main declarations

- `Papers.arxiv_2610_13914.splitBitsEquiv`: canonical binary-word concatenation
  equivalence `Fin (2 ^ (a + b)) ≃ Fin (2 ^ a) × Fin (2 ^ b)`.
- `Papers.arxiv_2610_13914.expUserEquiv`,
  `Papers.arxiv_2610_13914.expCacheSize`,
  `Papers.arxiv_2610_13914.cyclicShift`,
  `Papers.arxiv_2610_13914.IsRestrictedDemand`: expanded $NK$-user indexing,
  expanded cache vector $\mathbf{M}_{\mathrm{exp}}$, cyclic demand shifts, and restricted demand
  subset $\mathcal{D}_{\mathcal{RS}} \subseteq [N]^{NK}$ (`results.tex`, Definition 1).
- `Papers.arxiv_2610_13914.RestrictedDemandNonPrivateScheme`: $(N, NK,
  \mathbf{M}_{\mathrm{exp}}, \mathbf{F}, R)$ $\mathcal{D}_{\mathcal{RS}}$-non-private
  heterogeneous scheme (`results.tex`).
- `Papers.arxiv_2610_13914.RestrictedDemandNonPrivateScheme.toDemandPrivateScheme`,
  `Papers.arxiv_2610_13914.RestrictedDemandNonPrivateScheme.toDemandPrivateScheme_maxRate`,
  `Papers.arxiv_2610_13914.IsAchievablePrivateTuple.of_restrictedDemand_seq`,
  `Papers.arxiv_2610_13914.IsAchievablePrivateTuple.of_restrictedDemand`:
  one-shot and normalized blocklength-$n$ virtual-user reductions.
- `Papers.arxiv_2610_13914.RestrictedDemandNonPrivateScheme.stronger_secrecy`:
  stronger secrecy $I(\overline{D}_{-k}; Z_k, X_{\overline{D}}, D_k, \overline{W}) = 0$
  (`discussion.tex`, eq. (90)).
- `Papers.arxiv_2610_13914.RestrictedDemandNonPrivateScheme.swapStacks`,
  `Papers.arxiv_2610_13914.RestrictedDemandNonPrivateScheme.append`,
  `Papers.arxiv_2610_13914.RestrictedDemandNonPrivateScheme.nsmul`,
  `Papers.arxiv_2610_13914.RestrictedDemandNonPrivateScheme.combineThree`:
  user-stack exchange and deterministic block-concatenation operations for memory-sharing.

## Source correspondence

In `results.tex`, `apdx.tex`, and `discussion.tex`:
- Definition 1 (`results.tex`, Section III-A): `expCacheSize`, `cyclicShift`,
  `IsRestrictedDemand`, `RestrictedDemandNonPrivateScheme`.
- Table I (`results.tex`): `drsDemandOfPattern`,
  `isRestrictedDemand_fin_two_iff`.
- Theorem 1 (`results.tex`; `apdx.tex`):
  `RestrictedDemandNonPrivateScheme.toDemandPrivateScheme`,
  `RestrictedDemandNonPrivateScheme.toDemandPrivateScheme_maxRate`,
  `IsAchievablePrivateTuple.of_restrictedDemand_seq`,
  `IsAchievablePrivateTuple.of_restrictedDemand`.
- Stronger secrecy (`discussion.tex`, Section V, eq. (90)):
  `RestrictedDemandNonPrivateScheme.stronger_secrecy`.
- Stack symmetry & memory-sharing concatenation (`results.tex` Section IV-A & `apdx2.tex`):
  `RestrictedDemandNonPrivateScheme.swapStacks`, `RestrictedDemandNonPrivateScheme.append`,
  `RestrictedDemandNonPrivateScheme.nsmul`, `RestrictedDemandNonPrivateScheme.combineThree`.

## Formalization Notes

In `apdx.tex` line 17, the virtual-user delivery message
$X_{\overline{D}} = (E^{(np)}(\overline{W}, \overline{D}^{(np)}),
\overline{S} \ominus \overline{D})$
appends $\overline{S} \ominus \overline{D} \in [N]^K$ ($K \lceil \log_2 N \rceil$ bits) to the
$R$-bit non-private broadcast. In the one-shot reduction `toDemandPrivateScheme`, this yields rate
$R + K \lceil \log_2 N \rceil$; in the normalized blocklength-$n$ limit
(`IsAchievablePrivateTuple.of_restrictedDemand_seq` and
`IsAchievablePrivateTuple.of_restrictedDemand`), the $O(1)/n$ overhead vanishes and rate $R$
is achieved identically.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_2610_13914

section BitSplitting

/-- Canonical equivalence splitting an $(a + b)$-bit integer into an $a$-bit high word and a
$b$-bit low word. -/
@[expose] def splitBitsEquiv (a b : ℕ) : Fin (2 ^ (a + b)) ≃ Fin (2 ^ a) × Fin (2 ^ b) where
  toFun x :=
    (⟨x.1 / 2 ^ b,
      Nat.div_lt_of_lt_mul
        (lt_of_lt_of_eq x.2 ((Nat.pow_add 2 a b).trans (Nat.mul_comm (2 ^ a) (2 ^ b))))⟩,
     ⟨x.1 % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩)
  invFun p :=
    ⟨p.1.1 * 2 ^ b + p.2.1,
      lt_of_lt_of_le
        (Nat.add_lt_add_left p.2.2 (p.1.1 * 2 ^ b))
        (le_trans
          (le_of_eq (Nat.succ_mul p.1.1 (2 ^ b)).symm)
          (le_trans
            (Nat.mul_le_mul_right (2 ^ b) p.1.2)
            (le_of_eq (Nat.pow_add 2 a b).symm)))⟩
  left_inv x :=
    Fin.ext ((congrArg (· + x.1 % 2 ^ b) (Nat.mul_comm (x.1 / 2 ^ b) (2 ^ b))).trans
      (Nat.div_add_mod x.1 (2 ^ b)))
  right_inv p := by
    ext
    · dsimp only
      rw [Nat.mul_comm p.1.1 (2 ^ b), Nat.mul_add_div (Nat.two_pow_pos b),
        Nat.div_eq_of_lt p.2.2, add_zero]
    · dsimp only
      rw [Nat.mul_comm p.1.1 (2 ^ b), Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]

/-- Definitional unfolding of `splitBitsEquiv`. -/
lemma splitBitsEquiv_def (a b : ℕ) (x : Fin (2 ^ (a + b))) :
    splitBitsEquiv a b x =
      (⟨x.1 / 2 ^ b,
        Nat.div_lt_of_lt_mul
          (lt_of_lt_of_eq x.2 ((Nat.pow_add 2 a b).trans (Nat.mul_comm (2 ^ a) (2 ^ b))))⟩,
       ⟨x.1 % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩) := rfl

/-- First projection of `splitBitsEquiv`. -/
@[simp] lemma splitBitsEquiv_fst_val (a b : ℕ) (x : Fin (2 ^ (a + b))) :
    (splitBitsEquiv a b x).1.1 = x.1 / 2 ^ b := rfl

/-- Second projection of `splitBitsEquiv`. -/
@[simp] lemma splitBitsEquiv_snd_val (a b : ℕ) (x : Fin (2 ^ (a + b))) :
    (splitBitsEquiv a b x).2.1 = x.1 % 2 ^ b := rfl

/-- Value of `(splitBitsEquiv a b).symm`. -/
@[simp] lemma splitBitsEquiv_symm_val (a b : ℕ) (p : Fin (2 ^ a) × Fin (2 ^ b)) :
    ((splitBitsEquiv a b).symm p).1 = p.1.1 * 2 ^ b + p.2.1 := rfl

end BitSplitting

section RestrictedDemandDef

/-- Equivalence indexing the $NK$ virtual users either by `(stack, position) : Fin K × Fin N`
or linearly as `Fin (N * K)`. -/
@[expose] def expUserEquiv (N K : ℕ) [NeZero N] : Fin K × Fin N ≃ Fin (N * K) where
  toFun p :=
    ⟨p.1.1 * N + p.2.1,
      lt_of_lt_of_le
        (Nat.add_lt_add_left p.2.2 (p.1.1 * N))
        (le_trans
          (le_of_eq (Nat.succ_mul p.1.1 N).symm)
          (le_trans
            (Nat.mul_le_mul_right N p.1.2)
            (le_of_eq (Nat.mul_comm K N))))⟩
  invFun u :=
    (⟨u.1 / N, Nat.div_lt_of_lt_mul u.2⟩,
     ⟨u.1 % N, Nat.mod_lt _ (NeZero.pos N)⟩)
  left_inv p := by
    ext
    · dsimp only
      rw [Nat.mul_comm p.1.1 N, Nat.mul_add_div (NeZero.pos N),
        Nat.div_eq_of_lt p.2.2, add_zero]
    · dsimp only
      rw [Nat.mul_comm p.1.1 N, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]
  right_inv u :=
    Fin.ext ((congrArg (· + u.1 % N) (Nat.mul_comm (u.1 / N) N)).trans (Nat.div_add_mod u.1 N))

/-- Value of `expUserEquiv N K p`. -/
@[simp] lemma expUserEquiv_val (N K : ℕ) [NeZero N] (p : Fin K × Fin N) :
    (expUserEquiv N K p).1 = p.1.1 * N + p.2.1 := rfl

/-- Expanded cache size vector $\mathbf{M}_{\mathrm{exp}}$ assigning cache capacity $M_k$ to
every virtual user in stack $k$. -/
@[expose] def expCacheSize {N K : ℕ} [NeZero N] (M : Fin K → ℕ) (u : Fin (N * K)) : ℕ :=
  M ((expUserEquiv N K).symm u).1

/-- Definitional unfolding of `expCacheSize`. -/
lemma expCacheSize_def {N K : ℕ} [NeZero N] (M : Fin K → ℕ) (u : Fin (N * K)) :
    expCacheSize M u = M ((expUserEquiv N K).symm u).1 := rfl

/-- Every virtual user $(k, j)$ in stack $k$ has cache capacity $M_k$. -/
@[simp] lemma expCacheSize_expUserEquiv {N K : ℕ} [NeZero N] (M : Fin K → ℕ)
    (k : Fin K) (j : Fin N) :
    expCacheSize M (expUserEquiv N K (k, j)) = M k := by
  simp [expCacheSize_def]

/-- Cyclic shift $\Psi^r(\mathbb{I})$ of $\mathbb{I} = (0, 1, \dots, N-1)$ by $r \in [N]$,
defined at coordinate $j$ by $j \ominus r \in \mathrm{Fin}\,N$. -/
@[expose] def cyclicShift {N : ℕ} (r : Fin N) (j : Fin N) : Fin N :=
  j - r

/-- Definitional unfolding of `cyclicShift`. -/
lemma cyclicShift_def {N : ℕ} (r j : Fin N) :
    cyclicShift r j = j - r := rfl

/-- At position $j = s$ with shift $r = s \ominus d$, `cyclicShift (s - d) s = d`. -/
@[simp] lemma cyclicShift_sub_self {N : ℕ} [NeZero N] (s d : Fin N) :
    cyclicShift (s - d) s = d :=
  sub_sub_cancel s d

/-- Restricted demand subset $\mathcal{D}_{\mathcal{RS}} \subseteq [N]^{NK}$ consisting of
demand vectors whose restriction to each stack $k \in [K]$ is a cyclic shift of
$(0, 1, \dots, N-1)$. -/
@[expose] def IsRestrictedDemand {N K : ℕ} [NeZero N] (d : DemandSpace N (N * K)) : Prop :=
  ∀ k : Fin K, ∃ r : Fin N, ∀ j : Fin N, d (expUserEquiv N K (k, j)) = cyclicShift r j

/-- Definitional unfolding of `IsRestrictedDemand`. -/
lemma isRestrictedDemand_def {N K : ℕ} [NeZero N] (d : DemandSpace N (N * K)) :
    IsRestrictedDemand d =
      ∀ k : Fin K, ∃ r : Fin N, ∀ j : Fin N, d (expUserEquiv N K (k, j)) = cyclicShift r j := rfl

/-- Expanded demand vector $\overline{D}^{(np)}(\overline{d}, \overline{s})$ constructed by
shifting stack $k$ by $s_k \ominus d_k$. -/
@[expose] def expandedDemand {N K : ℕ} [NeZero N] (d : DemandSpace N K) (s : DemandSpace N K) :
    DemandSpace N (N * K) :=
  fun u =>
    let p := (expUserEquiv N K).symm u
    cyclicShift (s p.1 - d p.1) p.2

/-- Definitional unfolding of `expandedDemand`. -/
lemma expandedDemand_def {N K : ℕ} [NeZero N] (d s : DemandSpace N K) (u : Fin (N * K)) :
    expandedDemand d s u =
      let p := (expUserEquiv N K).symm u
      cyclicShift (s p.1 - d p.1) p.2 := rfl

/-- At virtual user $(k, s_k)$, `expandedDemand d s` requests file $d_k$. -/
@[simp] lemma expandedDemand_at_rand {N K : ℕ} [NeZero N] (d s : DemandSpace N K) (k : Fin K) :
    expandedDemand d s (expUserEquiv N K (k, s k)) = d k := by
  simp [expandedDemand_def]

/-- `expandedDemand d s` belongs to $\mathcal{D}_{\mathcal{RS}}$ for all
$\overline{d}, \overline{s}$. -/
theorem expandedDemand_mem_drs {N K : ℕ} [NeZero N] (d s : DemandSpace N K) :
    IsRestrictedDemand (expandedDemand d s) :=
  fun k => ⟨s k - d k, fun j => by simp [expandedDemand_def]⟩

/-- Demand vector in $\mathcal{D}_{\mathcal{RS}}$ for $N = K = 2$ indexed by demand pattern
$\overline{c} = (c_0, c_1) \in \{0, 1\}^2$. -/
@[expose] def drsDemandOfPattern (c : Fin 2 × Fin 2) : DemandSpace 2 (2 * 2) :=
  fun u =>
    let p := (expUserEquiv 2 2).symm u
    cyclicShift (if p.1 = 0 then c.1 else c.2) p.2

/-- Definitional unfolding of `drsDemandOfPattern`. -/
lemma drsDemandOfPattern_def (c : Fin 2 × Fin 2) (u : Fin (2 * 2)) :
    drsDemandOfPattern c u =
      let p := (expUserEquiv 2 2).symm u
      cyclicShift (if p.1 = 0 then c.1 else c.2) p.2 := rfl

/-- Evaluation of `drsDemandOfPattern` at virtual user `(k, j)`. -/
@[simp] lemma drsDemandOfPattern_expUserEquiv (c : Fin 2 × Fin 2) (k j : Fin 2) :
    drsDemandOfPattern c (expUserEquiv 2 2 (k, j)) =
      cyclicShift (if k = 0 then c.1 else c.2) j := by
  rw [drsDemandOfPattern_def]
  dsimp only
  rw [Equiv.symm_apply_apply]

/-- Characterization of $\mathcal{D}_{\mathcal{RS}}$ for $N = K = 2$ by the four demand patterns
$\overline{c} \in \{0, 1\}^2$. -/
theorem isRestrictedDemand_fin_two_iff (d : DemandSpace 2 (2 * 2)) :
    IsRestrictedDemand d ↔ ∃ c : Fin 2 × Fin 2, d = drsDemandOfPattern c := by
  refine ⟨fun hd => ?_, fun ⟨c, hc⟩ => ?_⟩
  · obtain ⟨r₀, hr₀⟩ := hd 0
    obtain ⟨r₁, hr₁⟩ := hd 1
    refine ⟨(r₀, r₁), funext fun u => ?_⟩
    obtain ⟨⟨k, j⟩, rfl⟩ := (expUserEquiv 2 2).surjective u
    rcases k with ⟨_ | _ | k, hk⟩
    · rw [show (⟨0, hk⟩ : Fin 2) = 0 from rfl]
      simpa [drsDemandOfPattern_def] using hr₀ j
    · rw [show (⟨0 + 1, hk⟩ : Fin 2) = 1 from rfl]
      simpa [drsDemandOfPattern_def] using hr₁ j
    · omega
  · subst hc
    intro k
    rcases k with ⟨_ | _ | k, hk⟩
    · rw [show (⟨0, hk⟩ : Fin 2) = 0 from rfl]
      exact ⟨c.1, fun j => by rw [drsDemandOfPattern_expUserEquiv]; rfl⟩
    · rw [show (⟨0 + 1, hk⟩ : Fin 2) = 1 from rfl]
      exact ⟨c.2, fun j => by rw [drsDemandOfPattern_expUserEquiv]; rfl⟩
    · omega

/-- $(N, NK, \mathbf{M}_{\mathrm{exp}}, \mathbf{F}, R)$ $\mathcal{D}_{\mathcal{RS}}$-non-private
heterogeneous coded caching scheme. -/
structure RestrictedDemandNonPrivateScheme (N K : ℕ) [NeZero N] (M : Fin K → ℕ)
    (F : Fin N → ℕ) (R : ℕ) where
  /-- Cache encoding function
  $C^{(np)}_u : \prod_{i=0}^{N-1} [2^{F_i}] \to [2^{M_{\mathrm{exp}, u}}]$ for virtual user $u$. -/
  cacheEnc : (u : Fin (N * K)) → FileLibrary F → Fin (2 ^ expCacheSize M u)
  /-- Delivery encoding function
  $E^{(np)} : [N]^{NK} \times \prod_{i=0}^{N-1} [2^{F_i}] \to [2^R]$. -/
  deliveryEnc : DemandSpace N (N * K) → FileLibrary F → Fin (2 ^ R)
  /-- Decoding function $G^{(np)}_u : [N]^{NK} \times [2^R] \times [2^{M_{\mathrm{exp}, u}}] \to
  [2^{F_{d_u}}]$ for virtual user $u$. -/
  dec : (u : Fin (N * K)) → (d : DemandSpace N (N * K)) → Fin (2 ^ R) →
    Fin (2 ^ expCacheSize M u) → Fin (2 ^ F (d u))
  /-- Zero-error recovery for every virtual user $u \in [NK]$ whenever
  $\overline{d} \in \mathcal{D}_{\mathcal{RS}}$. -/
  dec_eq : ∀ (u : Fin (N * K)) (w : FileLibrary F) (d : DemandSpace N (N * K)),
    IsRestrictedDemand d → dec u d (deliveryEnc d w) (cacheEnc u w) = w (d u)

/-- Convenient constructor for `RestrictedDemandNonPrivateScheme` indexed by stack-position
pairs `(k, j) : Fin K × Fin N` with explicit cache size `M k`. -/
@[expose] def RestrictedDemandNonPrivateScheme.ofProd {N K : ℕ} [NeZero N] {M : Fin K → ℕ}
    {F : Fin N → ℕ} {R : ℕ}
    (cacheEnc : (k : Fin K) → (j : Fin N) → FileLibrary F → Fin (2 ^ M k))
    (deliveryEnc : DemandSpace N (N * K) → FileLibrary F → Fin (2 ^ R))
    (dec : (k : Fin K) → (j : Fin N) → (d : DemandSpace N (N * K)) → Fin (2 ^ R) →
      Fin (2 ^ M k) → Fin (2 ^ F (d (expUserEquiv N K (k, j)))))
    (dec_eq : ∀ (k : Fin K) (j : Fin N) (w : FileLibrary F) (d : DemandSpace N (N * K)),
      IsRestrictedDemand d →
        dec k j d (deliveryEnc d w) (cacheEnc k j w) = w (d (expUserEquiv N K (k, j)))) :
    RestrictedDemandNonPrivateScheme N K M F R where
  cacheEnc u w := cacheEnc ((expUserEquiv N K).symm u).1 ((expUserEquiv N K).symm u).2 w
  deliveryEnc := deliveryEnc
  dec u d x c :=
    (dec ((expUserEquiv N K).symm u).1 ((expUserEquiv N K).symm u).2 d x c).cast
      (congrArg (2 ^ F ·) (congrArg d ((expUserEquiv N K).apply_symm_apply u)))
  dec_eq u w d hd := by
    obtain ⟨⟨k, j⟩, rfl⟩ := (expUserEquiv N K).surjective u
    ext
    simp only [Fin.val_cast]
    generalize hp : (expUserEquiv N K).symm (expUserEquiv N K (k, j)) = p
    have hpk : p = (k, j) := by rw [← hp, Equiv.symm_apply_apply]
    subst hpk
    exact congrArg Fin.val (dec_eq k j w d hd)

end RestrictedDemandDef

section VirtualUserReduction

/-- Number of bits required to represent $\overline{s} \ominus \overline{d} \in [N]^K$. -/
@[expose] def demandBits (N K : ℕ) : ℕ :=
  K * Nat.clog 2 N

/-- Definitional unfolding of `demandBits`. -/
lemma demandBits_def (N K : ℕ) :
    demandBits N K = K * Nat.clog 2 N := rfl

/-- Injective encoding of $\overline{s} \ominus \overline{d} \in [N]^K$ into
`Fin (2 ^ demandBits N K)`. -/
@[expose] def encodeDemandVec {N K : ℕ} (v : DemandSpace N K) : Fin (2 ^ demandBits N K) :=
  Fin.castLE
    (le_trans
      (le_of_eq ((Fintype.card_fun (α := Fin K) (β := Fin N)).trans
        (congrArg₂ (· ^ ·) (Fintype.card_fin N) (Fintype.card_fin K))))
      (le_trans
        (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) N) K)
        (le_of_eq ((Nat.pow_mul 2 (Nat.clog 2 N) K).symm.trans
          (congrArg (2 ^ ·) (Nat.mul_comm (Nat.clog 2 N) K))))))
    (Fintype.equivFin (DemandSpace N K) v)

/-- Left inverse decoding `Fin (2 ^ demandBits N K)` back to `[N]^K`. -/
@[expose] def decodeDemandVec {N K : ℕ} [NeZero N] (y : Fin (2 ^ demandBits N K)) :
    DemandSpace N K :=
  Function.invFun encodeDemandVec y

private lemma encodeDemandVec_injective (N K : ℕ) :
    Function.Injective (encodeDemandVec (N := N) (K := K)) := by
  intro u v huv
  have h1 : (Fintype.equivFin (DemandSpace N K) u).1 =
      (Fintype.equivFin (DemandSpace N K) v).1 :=
    congrArg (@Fin.val (2 ^ demandBits N K)) huv
  exact (Fintype.equivFin (DemandSpace N K)).injective (Fin.ext h1)

@[simp] private lemma decodeDemandVec_encodeDemandVec {N K : ℕ} [NeZero N]
    (v : DemandSpace N K) :
    decodeDemandVec (encodeDemandVec v) = v :=
  Function.leftInverse_invFun (encodeDemandVec_injective N K) v

private lemma indepFun_deleteRand_rest {N K : ℕ} (F : Fin N → ℕ) {S : Fin K → ℕ}
    (pS : ∀ k, PMF (Fin (S k))) (pD : Fin K → PMF (Fin N)) (k : Fin K) :
    (fun ω : SampleSpace F S => deleteDepIdx k ω.2.1) ⟂ᵢ[jointMeasure F pS pD]
      (fun ω => (ω.1, ω.2.1 k, ω.2.2)) := by
  have hpi : iIndepFun (fun j (s : RandSpace S) => s j) (randMeasure pS) :=
    iIndepFun_pi (X := fun _ => id) fun _ => measurable_id.aemeasurable
  let S₁ : Finset (Fin K) := Finset.univ.filter (· ≠ k)
  let S₂ : Finset (Fin K) := {k}
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_singleton] at hj1 hj2
    exact hj1 hj2
  have hind_fin := hpi.indepFun_finset S₁ S₂ hdisj fun _ => Measurable.of_discrete
  let φ₁ : (∀ j : S₁, Fin (S j)) → (∀ j : {j : Fin K // j ≠ k}, Fin (S j.1)) :=
    fun f j => f ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩
  let φ₂ : (∀ j : S₂, Fin (S j)) → Fin (S k) := fun f => f ⟨k, Finset.mem_singleton_self k⟩
  have hind_s : deleteDepIdx k ⟂ᵢ[randMeasure pS] (fun s : RandSpace S => s k) :=
    hind_fin.comp (φ := φ₁) (ψ := φ₂) Measurable.of_discrete Measurable.of_discrete
  let P := jointMeasure F pS pD
  have hmap_s : ∀ {α : Type} [MeasurableSpace α] (g : RandSpace S → α),
      P.map (fun ω => g ω.2.1) = (randMeasure pS).map g := fun g => by
    change P.map (g ∘ randRV) = _
    rw [← Measure.map_map Measurable.of_discrete Measurable.of_discrete, jointMeasure_map_randRV]
  have hs_pair : (fun ω : SampleSpace F S => deleteDepIdx k ω.2.1) ⟂ᵢ[P] (fun ω => ω.2.1 k) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable] at hind_s ⊢
    have h1 := hmap_s (fun s => (deleteDepIdx k s, s k))
    have h2 := hmap_s (deleteDepIdx k)
    have h3 := hmap_s (fun s => s k)
    change P.map (fun ω => (deleteDepIdx k ω.2.1, ω.2.1 k)) =
      (P.map (fun ω => deleteDepIdx k ω.2.1)).prod (P.map (fun ω => ω.2.1 k))
    rw [h1, h2, h3]
    exact hind_s
  have hs_rest : (fun ω : SampleSpace F S => (deleteDepIdx k ω.2.1, ω.2.1 k)) ⟂ᵢ[P]
      (fun ω => (ω.1, ω.2.2)) := by
    have hwd : (fun ω : SampleSpace F S => ω.2.1) ⟂ᵢ[P] (fun ω => (ω.1, ω.2.2)) := by
      have h1 : (fun ω : SampleSpace F S => ω.1) ⟂ᵢ[P] (fun ω => ω.2) := by
        dsimp only [P]
        rw [jointMeasure_def]
        exact indepFun_prod (X := id) (Y := id) measurable_id measurable_id
      have h2 : (fun ω : SampleSpace F S => ω.2.1) ⟂ᵢ[P] (fun ω => ω.2.2) := by
        dsimp only [P]
        rw [jointMeasure_def, indepFun_iff_map_prod_eq_prod_map_map
          Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
        have hproj : ((fileMeasure F).prod ((randMeasure pS).prod (demandMeasure N K pD))).map
            (fun ω : SampleSpace F S => (ω.2.1, ω.2.2)) =
            (randMeasure pS).prod (demandMeasure N K pD) := by
          have hc : (fun ω : SampleSpace F S => (ω.2.1, ω.2.2)) = Prod.snd := rfl
          rw [hc, ← Measure.snd, Measure.snd_prod]
        have hmr : ((fileMeasure F).prod ((randMeasure pS).prod (demandMeasure N K pD))).map
            (fun ω : SampleSpace F S => ω.2.1) = randMeasure pS :=
          jointMeasure_map_randRV F pS pD
        have hmd : ((fileMeasure F).prod ((randMeasure pS).prod (demandMeasure N K pD))).map
            (fun ω : SampleSpace F S => ω.2.2) = demandMeasure N K pD :=
          jointMeasure_map_demandRV F pS pD
        rw [hproj, hmr, hmd]
      have h3 := indepFun_prod_right_of_indepFun Measurable.of_discrete Measurable.of_discrete
        Measurable.of_discrete h2 h1.symm
      exact h3.comp (φ := id) (ψ := Prod.swap) measurable_id measurable_swap
    exact hwd.comp (φ := fun s => (deleteDepIdx k s, s k)) (ψ := id)
      Measurable.of_discrete measurable_id
  have hfinal := indepFun_prod_right_of_indepFun Measurable.of_discrete Measurable.of_discrete
    Measurable.of_discrete hs_pair hs_rest
  let ψ : Fin (S k) × (FileLibrary F × DemandSpace N K) →
      FileLibrary F × Fin (S k) × DemandSpace N K :=
    fun t => (t.2.1, t.1, t.2.2)
  exact hfinal.comp (φ := id) (ψ := ψ) measurable_id Measurable.of_discrete

private lemma map_deleteRand_uniform {N K : ℕ} [NeZero N] (F : Fin N → ℕ)
    (pD : Fin K → PMF (Fin N)) (k : Fin K) :
    (jointMeasure F (fun _ : Fin K => PMF.uniformFintype (Fin N)) pD).map
        (fun ω => deleteDepIdx k ω.2.1) =
      (PMF.uniformFintype ({j : Fin K // j ≠ k} → Fin N)).toMeasure := by
  have hcomp : (fun ω : SampleSpace F (fun _ => N) => deleteDepIdx k ω.2.1) =
      deleteDepIdx k ∘ randRV := rfl
  rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    jointMeasure_map_randRV]
  refine Measure.ext_iff_singleton.mpr fun g => ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton g),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton g), PMF.uniformFintype_apply]
  have hpre : deleteDepIdx k ⁻¹' ({g} : Set ({j : Fin K // j ≠ k} → Fin N)) =
      Set.pi Set.univ (fun j : Fin K => if h : j ≠ k then {g ⟨j, h⟩} else Set.univ) := by
    ext s; simp only [Set.mem_preimage, Set.mem_singleton_iff, deleteDepIdx_def, funext_iff,
      Set.mem_pi, Set.mem_univ, forall_true_left]
    refine ⟨fun hs j => ?_, fun hs ⟨j, hj⟩ => ?_⟩
    · by_cases h : j ≠ k
      · simp [h, hs ⟨j, h⟩]
      · simp [h]
    · have h := hs j; split_ifs at h; exact h
  rw [hpre, randMeasure_def, Measure.pi_pi]
  have hterm : ∀ j : Fin K,
      (PMF.uniformFintype (Fin N)).toMeasure
        (if h : j ≠ k then {g ⟨j, h⟩} else Set.univ) =
      if j ≠ k then (N : ℝ≥0∞)⁻¹ else 1 := fun j => by
    by_cases h : j ≠ k
    · simp [h, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        PMF.uniformFintype_apply]
    · simp [h]
  simp_rw [hterm]
  rw [← Finset.prod_filter, Finset.prod_const, Fintype.card_fun, Fintype.card_fin,
    Fintype.subtype_card, Nat.cast_pow, ENNReal.inv_pow]

/-- One-shot virtual-user reduction: any $(N, NK, \mathbf{M}_{\mathrm{exp}}, \mathbf{F}, R)$
$\mathcal{D}_{\mathcal{RS}}$-non-private scheme yields an $(N, K, \mathbf{M}, \mathbf{F},
R + K \lceil \log_2 N \rceil)$ demand-private scheme with uniform secret keys
$S_k \sim \mathrm{Unif}([N])$. -/
@[expose] def RestrictedDemandNonPrivateScheme.toDemandPrivateScheme {N K : ℕ} [NeZero N]
    {M : Fin K → ℕ} {F : Fin N → ℕ} {R : ℕ}
    (np : RestrictedDemandNonPrivateScheme N K M F R) (pD : Fin K → PMF (Fin N)) :
    DemandPrivateScheme N K M F pD :=
  let hsup : Finset.univ.sup (fun _ : DemandSpace N K => R + demandBits N K) =
      R + demandBits N K :=
    le_antisymm (Finset.sup_le fun _ _ => le_rfl)
      (Finset.le_sup (f := fun _ : DemandSpace N K => R + demandBits N K)
        (Finset.mem_univ (fun _ => 0)))
  let hsup2 : 2 ^ Finset.univ.sup (fun _ : DemandSpace N K => R + demandBits N K) =
      2 ^ (R + demandBits N K) := congrArg (2 ^ ·) hsup
  let hcache2 : ∀ (k : Fin K) (s_k : Fin N),
      2 ^ expCacheSize M (expUserEquiv N K (k, s_k)) = 2 ^ M k :=
    fun k s_k => congrArg (2 ^ ·) (expCacheSize_expUserEquiv M k s_k)
  let hcache2_symm : ∀ (k : Fin K) (s_k : Fin N),
      2 ^ M k = 2 ^ expCacheSize M (expUserEquiv N K (k, s_k)) :=
    fun k s_k => (hcache2 k s_k).symm
  { randCard := fun _ => N
    randCard_pos := fun _ => NeZero.pos N
    randPMF := fun _ => PMF.uniformFintype (Fin N)
    rate := fun _ => R + demandBits N K
    cacheEnc := fun k s_k w =>
      (np.cacheEnc (expUserEquiv N K (k, s_k)) w).cast (hcache2 k s_k)
    deliveryEnc := fun d w s =>
      (splitBitsEquiv R (demandBits N K)).symm
        (np.deliveryEnc (expandedDemand d s) w, encodeDemandVec (s - d))
    dec := fun k d_k s_k x c_k =>
      let pair := splitBitsEquiv R (demandBits N K) (x.cast hsup2)
      let diff := decodeDemandVec pair.2
      let d_exp : DemandSpace N (N * K) := fun u =>
        let p := (expUserEquiv N K).symm u
        cyclicShift (diff p.1) p.2
      if hidx : d_exp (expUserEquiv N K (k, s_k)) = d_k then
        (np.dec (expUserEquiv N K (k, s_k)) d_exp pair.1
          (c_k.cast (hcache2_symm k s_k))).cast (congrArg (2 ^ F ·) hidx)
      else 0
    dec_eq := fun k w s d => by
      have hcast :
          (Fin.castLE (Nat.pow_le_pow_right (by decide)
            (Finset.le_sup (f := fun _ : DemandSpace N K => R + demandBits N K)
              (Finset.mem_univ d)))
            ((splitBitsEquiv R (demandBits N K)).symm
              (np.deliveryEnc (expandedDemand d s) w, encodeDemandVec (s - d)))).cast hsup2 =
          (splitBitsEquiv R (demandBits N K)).symm
            (np.deliveryEnc (expandedDemand d s) w, encodeDemandVec (s - d)) := by
        ext; simp only [Fin.val_cast, Fin.val_castLE]
      have hcast_c :
          ((np.cacheEnc (expUserEquiv N K (k, s k)) w).cast (hcache2 k (s k))).cast
            (hcache2_symm k (s k)) =
            np.cacheEnc (expUserEquiv N K (k, s k)) w := by
        ext; simp only [Fin.val_cast]
      have hexp_eq :
          (fun u : Fin (N * K) =>
            let p := (expUserEquiv N K).symm u
            cyclicShift ((s - d) p.1) p.2) = expandedDemand d s := rfl
      have hdec := np.dec_eq (expUserEquiv N K (k, s k)) w (expandedDemand d s)
        (expandedDemand_mem_drs d s)
      ext
      dsimp only
      rw [hcast, Equiv.apply_symm_apply, decodeDemandVec_encodeDemandVec]
      split_ifs with hidx
      · simp only [Fin.val_cast]
        rw [hcast_c]
        change (np.dec (expUserEquiv N K (k, s k)) (expandedDemand d s)
          (np.deliveryEnc (expandedDemand d s) w)
          (np.cacheEnc (expUserEquiv N K (k, s k)) w)).1 = (w (d k)).1
        rw [hdec]
        exact congrArg (fun i => (w i).1) (expandedDemand_at_rand d s k)
      · exact absurd (expandedDemand_at_rand d s k) hidx
    private_cond := fun k => by
      rw [mutualInfoRV_eq_zero_iff_indepFun Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable]
      let P := jointMeasure F (fun _ : Fin K => PMF.uniformFintype (Fin N)) pD
      have hrest := indepFun_otherDemands_rest F (fun _ : Fin K => PMF.uniformFintype (Fin N)) pD k
      have h12 : otherDemandsRV (F := F) (S := fun _ => N) k ⟂ᵢ[P]
          (fun ω => (ω.1, ω.2.1 k, ω.2.2 k)) :=
        hrest.comp (φ := id)
          (ψ := fun t : FileLibrary F × RandSpace (fun _ => N) × Fin N => (t.1, t.2.1 k, t.2.2))
          measurable_id Measurable.of_discrete
      have hdel := indepFun_deleteRand_rest F (fun _ : Fin K => PMF.uniformFintype (Fin N)) pD k
      have h12S : (fun ω : SampleSpace F (fun _ => N) =>
          (otherDemandsRV k ω, (ω.1, ω.2.1 k, ω.2.2 k))) ⟂ᵢ[P]
          (fun ω => deleteDepIdx k ω.2.1) := by
        let g : FileLibrary F × Fin N × DemandSpace N K →
            ({j : Fin K // j ≠ k} → Fin N) × (FileLibrary F × Fin N × Fin N) :=
          fun t => (deleteIdx k t.2.2, (t.1, t.2.1, t.2.2 k))
        exact hdel.symm.comp (φ := g) (ψ := id) Measurable.of_discrete measurable_id
      let f : ({j : Fin K // j ≠ k} → Fin N) × (FileLibrary F × Fin N × Fin N) →
          ({j : Fin K // j ≠ k} → Fin N) :=
        fun t j => -t.1 j
      have hotp := indepFun_fst_prod_add_of_uniform
        (G := {j : Fin K // j ≠ k} → Fin N)
        Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
        h12 h12S (map_deleteRand_uniform F pD k) f
      let reconstruct : (FileLibrary F × Fin N × Fin N) × ({j : Fin K // j ≠ k} → Fin N) →
          (Fin (2 ^ M k) × Fin N) × Fin N ×
            Fin (2 ^ (Finset.univ.sup (fun _ : DemandSpace N K => R + demandBits N K))) :=
        fun t =>
          let diff : DemandSpace N K := fun j =>
            if h : j = k then t.1.2.1 - t.1.2.2 else t.2 ⟨j, h⟩
          let d_exp : DemandSpace N (N * K) := fun u =>
            let p := (expUserEquiv N K).symm u
            cyclicShift (diff p.1) p.2
          (((np.cacheEnc (expUserEquiv N K (k, t.1.2.1)) t.1.1).cast (hcache2 k t.1.2.1),
            t.1.2.1),
           t.1.2.2,
           Fin.castLE (Nat.pow_le_pow_right (by decide)
             (Finset.le_sup (f := fun _ : DemandSpace N K => R + demandBits N K)
               (Finset.mem_univ (fun _ => 0))))
             ((splitBitsEquiv R (demandBits N K)).symm
               (np.deliveryEnc d_exp t.1.1, encodeDemandVec diff)))
      have hcomp : (fun ω : SampleSpace F (fun _ => N) =>
          (((np.cacheEnc (expUserEquiv N K (k, ω.2.1 k)) ω.1).cast (hcache2 k (ω.2.1 k)),
            ω.2.1 k),
           ω.2.2 k,
           Fin.castLE (Nat.pow_le_pow_right (by decide)
             (Finset.le_sup (f := fun _ : DemandSpace N K => R + demandBits N K)
               (Finset.mem_univ ω.2.2)))
             ((splitBitsEquiv R (demandBits N K)).symm
               (np.deliveryEnc (expandedDemand ω.2.2 ω.2.1) ω.1,
                encodeDemandVec (ω.2.1 - ω.2.2))))) =
          reconstruct ∘ fun ω => ((ω.1, ω.2.1 k, ω.2.2 k),
            f (otherDemandsRV k ω, (ω.1, ω.2.1 k, ω.2.2 k)) + deleteDepIdx k ω.2.1) := by
        funext ω
        have hdiff_eq : (fun j : Fin K =>
            if h : j = k then ω.2.1 k - ω.2.2 k
            else (f (otherDemandsRV k ω, (ω.1, ω.2.1 k, ω.2.2 k)) + deleteDepIdx k ω.2.1) ⟨j, h⟩) =
            ω.2.1 - ω.2.2 := by
          funext j; by_cases h : j = k
          · simp only [h, ↓reduceDIte, Pi.sub_apply]; rw [h]
          · simp only [h, ↓reduceDIte, Pi.add_apply, Pi.sub_apply, f, otherDemandsRV_apply,
              deleteIdx_apply, deleteDepIdx_apply, neg_add_eq_sub]
        have hexp_eq : (fun u : Fin (N * K) =>
            let p := (expUserEquiv N K).symm u
            cyclicShift (if h : p.1 = k then ω.2.1 k - ω.2.2 k
              else (f (otherDemandsRV k ω, (ω.1, ω.2.1 k, ω.2.2 k)) +
                deleteDepIdx k ω.2.1) ⟨p.1, h⟩) p.2) =
            expandedDemand ω.2.2 ω.2.1 := by
          funext u
          exact congrArg (fun r => cyclicShift r ((expUserEquiv N K).symm u).2)
            (congrFun hdiff_eq ((expUserEquiv N K).symm u).1)
        dsimp only [reconstruct, Function.comp_apply]
        rw [hexp_eq, hdiff_eq]
      rw [hcomp]
      exact hotp.comp (φ := id) (ψ := reconstruct) measurable_id Measurable.of_discrete }

/-- Worst-case broadcast rate of the one-shot virtual-user reduction
`toDemandPrivateScheme`: $R + K \lceil \log_2 N \rceil$. -/
@[simp] theorem RestrictedDemandNonPrivateScheme.toDemandPrivateScheme_maxRate
    {N K : ℕ} [NeZero N] {M : Fin K → ℕ} {F : Fin N → ℕ} {R : ℕ}
    (np : RestrictedDemandNonPrivateScheme N K M F R) (pD : Fin K → PMF (Fin N)) :
    (np.toDemandPrivateScheme pD).maxRate = R + demandBits N K := by
  rw [DemandPrivateScheme.maxRate_def]
  refine le_antisymm (Finset.sup_le fun _ _ => le_rfl) ?_
  exact Finset.le_sup (f := (np.toDemandPrivateScheme pD).rate) (Finset.mem_univ (fun _ => 0))

/-- Shared-randomness alphabet size of `toDemandPrivateScheme`: $N$ for every user $k$. -/
@[simp] theorem RestrictedDemandNonPrivateScheme.toDemandPrivateScheme_randCard
    {N K : ℕ} [NeZero N] {M : Fin K → ℕ} {F : Fin N → ℕ} {R : ℕ}
    (np : RestrictedDemandNonPrivateScheme N K M F R) (pD : Fin K → PMF (Fin N)) (k : Fin K) :
    (np.toDemandPrivateScheme pD).randCard k = N := rfl

/-- Stronger secrecy property for the virtual-user construction: the demand-private scheme
constructed via `toDemandPrivateScheme` satisfies
$I(\overline{D}_{-k}; Z_k, X_{\overline{D}}, D_k, \overline{W}) = 0$, i.e., demand privacy holds
even if user $k$ is additionally given the entire file library $\overline{W}$. -/
theorem RestrictedDemandNonPrivateScheme.stronger_secrecy {N K : ℕ} [NeZero N]
    {M : Fin K → ℕ} {F : Fin N → ℕ} {R : ℕ}
    (np : RestrictedDemandNonPrivateScheme N K M F R) (pD : Fin K → PMF (Fin N)) (k : Fin K) :
    let sch := np.toDemandPrivateScheme pD
    mutualInfoBitsRV (otherDemandsRV k)
      (fun ω => (sch.cacheContentRV k ω, sch.txRV ω, demandAtRV k ω, filesRV ω))
      (jointMeasure F sch.randPMF pD) = 0 := by
  intro sch
  rw [mutualInfoBitsRV_eq_zero_iff_indepFun Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable]
  let P := jointMeasure F (fun _ : Fin K => PMF.uniformFintype (Fin N)) pD
  have hrest := indepFun_otherDemands_rest F (fun _ : Fin K => PMF.uniformFintype (Fin N)) pD k
  have h12 : otherDemandsRV (F := F) (S := fun _ => N) k ⟂ᵢ[P]
      (fun ω => (ω.1, ω.2.1 k, ω.2.2 k)) :=
    hrest.comp (φ := id)
      (ψ := fun t : FileLibrary F × RandSpace (fun _ => N) × Fin N => (t.1, t.2.1 k, t.2.2))
      measurable_id Measurable.of_discrete
  have hdel := indepFun_deleteRand_rest F (fun _ : Fin K => PMF.uniformFintype (Fin N)) pD k
  have h12S : (fun ω : SampleSpace F (fun _ => N) =>
      (otherDemandsRV k ω, (ω.1, ω.2.1 k, ω.2.2 k))) ⟂ᵢ[P]
      (fun ω => deleteDepIdx k ω.2.1) := by
    let g : FileLibrary F × Fin N × DemandSpace N K →
        ({j : Fin K // j ≠ k} → Fin N) × (FileLibrary F × Fin N × Fin N) :=
      fun t => (deleteIdx k t.2.2, (t.1, t.2.1, t.2.2 k))
    exact hdel.symm.comp (φ := g) (ψ := id) Measurable.of_discrete measurable_id
  let f : ({j : Fin K // j ≠ k} → Fin N) × (FileLibrary F × Fin N × Fin N) →
      ({j : Fin K // j ≠ k} → Fin N) :=
    fun t j => -t.1 j
  have hotp := indepFun_fst_prod_add_of_uniform
    (G := {j : Fin K // j ≠ k} → Fin N)
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
    h12 h12S (map_deleteRand_uniform F pD k) f
  have hle : R + demandBits N K ≤ sch.maxRate := by
    have h0 := sch.rate_le_maxRate (fun _ => 0)
    have hrate : sch.rate (fun _ => 0) = R + demandBits N K := rfl
    linarith
  let reconstruct : (FileLibrary F × Fin N × Fin N) × ({j : Fin K // j ≠ k} → Fin N) →
      (Fin (2 ^ M k) × Fin N) ×
        Fin (2 ^ sch.maxRate) × Fin N × FileLibrary F :=
    fun t =>
      let diff : DemandSpace N K := fun j =>
        if h : j = k then t.1.2.1 - t.1.2.2 else t.2 ⟨j, h⟩
      let d_exp : DemandSpace N (N * K) := fun u =>
        let p := (expUserEquiv N K).symm u
        cyclicShift (diff p.1) p.2
      (((np.cacheEnc (expUserEquiv N K (k, t.1.2.1)) t.1.1).cast
          (congrArg (2 ^ ·) (expCacheSize_expUserEquiv M k t.1.2.1)), t.1.2.1),
       Fin.castLE (Nat.pow_le_pow_right (by decide) hle)
         ((splitBitsEquiv R (demandBits N K)).symm
           (np.deliveryEnc d_exp t.1.1, encodeDemandVec diff)),
       t.1.2.2, t.1.1)
  have hcomp : (fun ω : SampleSpace F (fun _ => N) =>
      (((np.cacheEnc (expUserEquiv N K (k, ω.2.1 k)) ω.1).cast
          (congrArg (2 ^ ·) (expCacheSize_expUserEquiv M k (ω.2.1 k))), ω.2.1 k),
       Fin.castLE (Nat.pow_le_pow_right (by decide) (sch.rate_le_maxRate ω.2.2))
         ((splitBitsEquiv R (demandBits N K)).symm
           (np.deliveryEnc (expandedDemand ω.2.2 ω.2.1) ω.1,
            encodeDemandVec (ω.2.1 - ω.2.2))),
       ω.2.2 k, ω.1)) =
      reconstruct ∘ fun ω => ((ω.1, ω.2.1 k, ω.2.2 k),
        f (otherDemandsRV k ω, (ω.1, ω.2.1 k, ω.2.2 k)) + deleteDepIdx k ω.2.1) := by
    funext ω
    have hdiff_eq : (fun j : Fin K =>
        if h : j = k then ω.2.1 k - ω.2.2 k
        else (f (otherDemandsRV k ω, (ω.1, ω.2.1 k, ω.2.2 k)) + deleteDepIdx k ω.2.1) ⟨j, h⟩) =
        ω.2.1 - ω.2.2 := by
      funext j; by_cases h : j = k
      · simp only [h, ↓reduceDIte, Pi.sub_apply]; rw [h]
      · simp only [h, ↓reduceDIte, Pi.add_apply, Pi.sub_apply, f, otherDemandsRV_apply,
          deleteIdx_apply, deleteDepIdx_apply, neg_add_eq_sub]
    have hexp_eq : (fun u : Fin (N * K) =>
        let p := (expUserEquiv N K).symm u
        cyclicShift (if h : p.1 = k then ω.2.1 k - ω.2.2 k
          else (f (otherDemandsRV k ω, (ω.1, ω.2.1 k, ω.2.2 k)) +
            deleteDepIdx k ω.2.1) ⟨p.1, h⟩) p.2) =
        expandedDemand ω.2.2 ω.2.1 := by
      funext u
      exact congrArg (fun r => cyclicShift r ((expUserEquiv N K).symm u).2)
        (congrFun hdiff_eq ((expUserEquiv N K).symm u).1)
    dsimp only [reconstruct, Function.comp_apply]
    rw [hexp_eq, hdiff_eq]
    ext <;> rfl
  have hgoal : (fun ω : SampleSpace F sch.randCard =>
      (sch.cacheContentRV k ω, sch.txRV ω, demandAtRV k ω, filesRV ω)) =
      (fun ω : SampleSpace F (fun _ => N) =>
        (((np.cacheEnc (expUserEquiv N K (k, ω.2.1 k)) ω.1).cast
            (congrArg (2 ^ ·) (expCacheSize_expUserEquiv M k (ω.2.1 k))), ω.2.1 k),
         Fin.castLE (Nat.pow_le_pow_right (by decide) (sch.rate_le_maxRate ω.2.2))
           ((splitBitsEquiv R (demandBits N K)).symm
             (np.deliveryEnc (expandedDemand ω.2.2 ω.2.1) ω.1,
              encodeDemandVec (ω.2.1 - ω.2.2))),
         ω.2.2 k, ω.1)) := by
    funext ω
    simp only [DemandPrivateScheme.cacheContentRV_def, DemandPrivateScheme.txRV_def,
      demandAtRV_apply, filesRV_apply]
    dsimp only [sch, RestrictedDemandNonPrivateScheme.toDemandPrivateScheme]
  rw [hgoal]
  change otherDemandsRV (F := F) (S := fun _ => N) k ⟂ᵢ[P] _
  rw [hcomp]
  exact hotp.comp (φ := id) (ψ := reconstruct) measurable_id Measurable.of_discrete

/-- Normalized blocklength-$n$ virtual-user reduction: any sequence of
$\mathcal{D}_{\mathcal{RS}}$-non-private schemes at blocklengths $n_m \to \infty$ achieving
normalized memory–rate tuple $(\mathbf{M}, \mathbf{F}, R)$ yields an achievable demand-private
tuple $(N, K, \mathbf{M}, \mathbf{F}, R)$. -/
theorem IsAchievablePrivateTuple.of_restrictedDemand_seq {N K : ℕ} [NeZero N]
    {M : Fin K → ℝ} {F : Fin N → ℝ} {R : ℝ}
    (n : ℕ → ℕ) (F_seq : ℕ → Fin N → ℕ) (M_seq : ℕ → Fin K → ℕ) (R_seq : ℕ → ℕ)
    (np : ∀ m : ℕ, RestrictedDemandNonPrivateScheme N K (M_seq m) (F_seq m) (R_seq m))
    (hn : ∀ m : ℕ, 0 < n m)
    (hntend : Filter.Tendsto (fun m => (n m : ℝ)) Filter.atTop Filter.atTop)
    (hFle : ∀ i : Fin N, ∀ m : ℕ, (n m : ℝ) * F i ≤ (F_seq m i : ℝ))
    (hFtend : ∀ i : Fin N, Filter.Tendsto (fun m => (F_seq m i : ℝ) / (n m : ℝ))
      Filter.atTop (nhds (F i)))
    (hM : ∀ k : Fin K, ∀ ε > (0 : ℝ), ∀ᶠ m in Filter.atTop,
      (M_seq m k : ℝ) / (n m : ℝ) ≤ M k + ε)
    (hR : ∀ ε > (0 : ℝ), ∀ᶠ m in Filter.atTop,
      (R_seq m : ℝ) / (n m : ℝ) ≤ R + ε) :
    IsAchievablePrivateTuple N K M F R := by
  let sch : ∀ m : ℕ, DemandPrivateScheme N K (M_seq m) (F_seq m) (uniformDemandPMF N K) :=
    fun m => (np m).toDemandPrivateScheme (uniformDemandPMF N K)
  refine ⟨n, F_seq, M_seq, sch, hn, hntend, hFle, hFtend, hM, ?_, ?_⟩
  · intro ε hε
    have hconst : Filter.Tendsto (fun m => (demandBits N K : ℝ) / (n m : ℝ))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hntend
    have h1 := hR (ε / 2) (half_pos hε)
    have h2 : ∀ᶠ m in Filter.atTop, (demandBits N K : ℝ) / (n m : ℝ) ≤ ε / 2 :=
      hconst.eventually (Iic_mem_nhds (half_pos hε))
    refine (h1.and h2).mono fun m ⟨hm1, hm2⟩ => ?_
    have hsup : (sch m).maxRate = R_seq m + demandBits N K := by
      rw [DemandPrivateScheme.maxRate_def]
      refine le_antisymm (Finset.sup_le fun d _ => ?_) ?_
      · dsimp only [sch, RestrictedDemandNonPrivateScheme.toDemandPrivateScheme]
        exact le_rfl
      · exact Finset.le_sup (f := fun d : DemandSpace N K => (sch m).rate d)
          (Finset.mem_univ (fun _ => 0))
    rw [hsup, Nat.cast_add, add_div]
    linarith
  · intro k
    have hcard : ∀ m : ℕ, (sch m).randCard k = N := fun m => by
      dsimp only [sch, RestrictedDemandNonPrivateScheme.toDemandPrivateScheme]
    simp_rw [hcard]
    exact tendsto_const_nhds.div_atTop hntend

end VirtualUserReduction

section SchemeOperations

/-- Reindexes a `FileLibrary` along a pointwise equality of file sizes. -/
def castFileLibrary {N : ℕ} {F₁ F₂ : Fin N → ℕ} (h : ∀ i, F₁ i = F₂ i)
    (w : FileLibrary F₁) : FileLibrary F₂ :=
  fun i => (w i).cast (congrArg (2 ^ ·) (h i))

@[simp]
lemma castFileLibrary_val {N : ℕ} {F₁ F₂ : Fin N → ℕ} (h : ∀ i, F₁ i = F₂ i)
    (w : FileLibrary F₁) (i : Fin N) :
    (castFileLibrary h w i).1 = (w i).1 := by
  simp only [castFileLibrary, Fin.val_cast]

/-- Stack-swapping symmetry for $N = K = 2$: exchanging Stack 0 and Stack 1 transforms a
$\mathcal{D}_{\mathcal{RS}}$-non-private scheme at cache sizes `(M₀, M₁)` into one at cache
sizes `(M₁, M₀)` with identical rate $R$. -/
def RestrictedDemandNonPrivateScheme.swapStacks {M₀ M₁ : ℕ} {F : Fin 2 → ℕ} {R : ℕ}
    (np : RestrictedDemandNonPrivateScheme 2 2 ![M₀, M₁] F R) :
    RestrictedDemandNonPrivateScheme 2 2 ![M₁, M₀] F R :=
  let swapUser : Fin (2 * 2) ≃ Fin (2 * 2) :=
    (expUserEquiv 2 2).symm.trans ((Equiv.prodCongr otherUser (Equiv.refl (Fin 2))).trans
      (expUserEquiv 2 2))
  let swapDemand : DemandSpace 2 (2 * 2) → DemandSpace 2 (2 * 2) :=
    fun d u => d (swapUser u)
  have hswap_apply : ∀ (k j : Fin 2),
      swapUser (expUserEquiv 2 2 (k, j)) = expUserEquiv 2 2 (otherUser k, j) := fun k j => by
    dsimp [swapUser]
    simp only [Equiv.symm_apply_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]
  have hswap_invol : ∀ u : Fin (2 * 2), swapUser (swapUser u) = u := fun u => by
    obtain ⟨⟨k, j⟩, rfl⟩ := (expUserEquiv 2 2).surjective u
    rw [hswap_apply, hswap_apply, otherUser_otherUser]
  have hcache : ∀ u : Fin (2 * 2),
      expCacheSize (![M₀, M₁] : Fin 2 → ℕ) (swapUser u) =
        expCacheSize (![M₁, M₀] : Fin 2 → ℕ) u := fun u => by
    obtain ⟨⟨k, j⟩, rfl⟩ := (expUserEquiv 2 2).surjective u
    rw [hswap_apply, expCacheSize_expUserEquiv, expCacheSize_expUserEquiv]
    rcases k with ⟨_ | _ | k, hk⟩
    · rw [show (⟨0, hk⟩ : Fin 2) = 0 from rfl]; rfl
    · rw [show (⟨0 + 1, hk⟩ : Fin 2) = 1 from rfl]; rfl
    · omega
  let hcache2 : ∀ u : Fin (2 * 2),
      2 ^ expCacheSize (![M₀, M₁] : Fin 2 → ℕ) (swapUser u) =
        2 ^ expCacheSize (![M₁, M₀] : Fin 2 → ℕ) u := fun u => congrArg (2 ^ ·) (hcache u)
  let hcache2_symm : ∀ u : Fin (2 * 2),
      2 ^ expCacheSize (![M₁, M₀] : Fin 2 → ℕ) u =
        2 ^ expCacheSize (![M₀, M₁] : Fin 2 → ℕ) (swapUser u) := fun u => (hcache2 u).symm
  have hdrs : ∀ {d : DemandSpace 2 (2 * 2)}, IsRestrictedDemand d →
      IsRestrictedDemand (swapDemand d) := fun {d} hd k => by
    obtain ⟨r, hr⟩ := hd (otherUser k)
    refine ⟨r, fun j => ?_⟩
    dsimp [swapDemand]
    rw [hswap_apply]
    exact hr j
  { cacheEnc := fun u w => (np.cacheEnc (swapUser u) w).cast (hcache2 u)
    deliveryEnc := fun d w => np.deliveryEnc (swapDemand d) w
    dec := fun u d x c =>
      (np.dec (swapUser u) (swapDemand d) x (c.cast (hcache2_symm u))).cast
        (by dsimp [swapDemand]; rw [hswap_invol u])
    dec_eq := fun u w d hd => by
      have hcast : ((np.cacheEnc (swapUser u) w).cast (hcache2 u)).cast
          (hcache2_symm u) = np.cacheEnc (swapUser u) w := by
        ext; simp only [Fin.val_cast]
      have hdec := np.dec_eq (swapUser u) w (swapDemand d) (hdrs hd)
      have hsu : swapDemand d (swapUser u) = d u := by
        dsimp [swapDemand]; rw [hswap_invol u]
      ext
      simp only [Fin.val_cast, hcast, hdec]
      exact congrArg (fun i => (w i).1) hsu }

/-- Trivial empty-file $\mathcal{D}_{\mathcal{RS}}$-non-private scheme achieving $(0, 0, 0)$
when all files have size $0$. -/
def RestrictedDemandNonPrivateScheme.zero (N K : ℕ) [NeZero N] :
    RestrictedDemandNonPrivateScheme N K (fun _ => 0) (fun _ => 0) 0 where
  cacheEnc _ _ := 0
  deliveryEnc _ _ := 0
  dec _ _ _ _ := 0
  dec_eq u w d _ := by
    have hw : (w (d u)).1 < 2 ^ 0 := (w (d u)).2
    ext
    simp only [Fin.val_zero]
    omega

/-- Deterministic block concatenation of two $\mathcal{D}_{\mathcal{RS}}$-non-private schemes,
adding file sizes, cache capacities, and transmission rates. -/
def RestrictedDemandNonPrivateScheme.append {N K : ℕ} [NeZero N]
    {M₁ M₂ : Fin K → ℕ} {F₁ F₂ : Fin N → ℕ} {R₁ R₂ : ℕ}
    (np₁ : RestrictedDemandNonPrivateScheme N K M₁ F₁ R₁)
    (np₂ : RestrictedDemandNonPrivateScheme N K M₂ F₂ R₂) :
    RestrictedDemandNonPrivateScheme N K (fun k => M₁ k + M₂ k) (fun i => F₁ i + F₂ i) (R₁ + R₂) :=
  let w₁Of : FileLibrary (fun i => F₁ i + F₂ i) → FileLibrary F₁ :=
    fun w i => (splitBitsEquiv (F₁ i) (F₂ i) (w i)).1
  let w₂Of : FileLibrary (fun i => F₁ i + F₂ i) → FileLibrary F₂ :=
    fun w i => (splitBitsEquiv (F₁ i) (F₂ i) (w i)).2
  let hcache : ∀ u : Fin (N * K),
      expCacheSize M₁ u + expCacheSize M₂ u = expCacheSize (fun k => M₁ k + M₂ k) u :=
    fun _ => rfl
  let hcache2 : ∀ u : Fin (N * K),
      2 ^ (expCacheSize M₁ u + expCacheSize M₂ u) =
        2 ^ expCacheSize (fun k => M₁ k + M₂ k) u := fun u => congrArg (2 ^ ·) (hcache u)
  let hcache2_symm : ∀ u : Fin (N * K),
      2 ^ expCacheSize (fun k => M₁ k + M₂ k) u =
        2 ^ (expCacheSize M₁ u + expCacheSize M₂ u) := fun u => (hcache2 u).symm
  { cacheEnc := fun u w =>
      ((splitBitsEquiv (expCacheSize M₁ u) (expCacheSize M₂ u)).symm
        (np₁.cacheEnc u (w₁Of w), np₂.cacheEnc u (w₂Of w))).cast (hcache2 u)
    deliveryEnc := fun d w =>
      (splitBitsEquiv R₁ R₂).symm (np₁.deliveryEnc d (w₁Of w), np₂.deliveryEnc d (w₂Of w))
    dec := fun u d x c =>
      let xp := splitBitsEquiv R₁ R₂ x
      let cp := splitBitsEquiv (expCacheSize M₁ u) (expCacheSize M₂ u) (c.cast (hcache2_symm u))
      (splitBitsEquiv (F₁ (d u)) (F₂ (d u))).symm
        (np₁.dec u d xp.1 cp.1, np₂.dec u d xp.2 cp.2)
    dec_eq := fun u w d hd => by
      have hc : (((splitBitsEquiv (expCacheSize M₁ u) (expCacheSize M₂ u)).symm
          (np₁.cacheEnc u (w₁Of w), np₂.cacheEnc u (w₂Of w))).cast (hcache2 u)).cast
          (hcache2_symm u) =
          (splitBitsEquiv (expCacheSize M₁ u) (expCacheSize M₂ u)).symm
            (np₁.cacheEnc u (w₁Of w), np₂.cacheEnc u (w₂Of w)) := by
        ext; simp only [Fin.val_cast]
      have h1 := np₁.dec_eq u (w₁Of w) d hd
      have h2 := np₂.dec_eq u (w₂Of w) d hd
      have h3 := (splitBitsEquiv (F₁ (d u)) (F₂ (d u))).symm_apply_apply (w (d u))
      dsimp only
      rw [hc, Equiv.apply_symm_apply, Equiv.apply_symm_apply, h1, h2]
      exact h3 }

/-- $c$-fold deterministic block repetition of a $\mathcal{D}_{\mathcal{RS}}$-non-private scheme,
scaling file sizes, cache capacities, and transmission rate by $c \in \mathbb{N}$. -/
def RestrictedDemandNonPrivateScheme.nsmul {N K : ℕ} [NeZero N]
    {M : Fin K → ℕ} {F : Fin N → ℕ} {R : ℕ}
    (c : ℕ) (np : RestrictedDemandNonPrivateScheme N K M F R) :
    RestrictedDemandNonPrivateScheme N K (fun k => c * M k) (fun i => c * F i) (c * R) :=
  Nat.rec
    (motive := fun n =>
      RestrictedDemandNonPrivateScheme N K (fun k => n * M k) (fun i => n * F i) (n * R))
    (let z := RestrictedDemandNonPrivateScheme.zero N K
     let hF0 : ∀ i : Fin N, 0 * F i = (fun _ => 0) i := fun i => zero_mul (F i)
     let hM0 : ∀ u : Fin (N * K),
         2 ^ expCacheSize (fun _ : Fin K => 0) u = 2 ^ expCacheSize (fun k => 0 * M k) u :=
       fun u => congrArg (2 ^ ·) (by simp only [expCacheSize_def, zero_mul])
     let hM0_symm : ∀ u : Fin (N * K),
         2 ^ expCacheSize (fun k => 0 * M k) u = 2 ^ expCacheSize (fun _ : Fin K => 0) u :=
       fun u => (hM0 u).symm
     let hR0 : 2 ^ (0 : ℕ) = 2 ^ (0 * R) := congrArg (2 ^ ·) (zero_mul R).symm
     let hR0_symm : 2 ^ (0 * R) = 2 ^ (0 : ℕ) := hR0.symm
     { cacheEnc := fun u w => (z.cacheEnc u (castFileLibrary hF0 w)).cast (hM0 u)
       deliveryEnc := fun d w => (z.deliveryEnc d (castFileLibrary hF0 w)).cast hR0
       dec := fun u d x c_u =>
         (z.dec u d (x.cast hR0_symm) (c_u.cast (hM0_symm u))).cast
           (congrArg (2 ^ ·) (hF0 (d u)).symm)
       dec_eq := fun u w d _ => by
         have hw : (w (d u)).1 < 2 ^ (0 * F (d u)) := (w (d u)).2
         rw [zero_mul, pow_zero] at hw
         ext
         simp only [Fin.val_cast]
         change (0 : Fin (2 ^ 0)).1 = (w (d u)).1
         rw [Fin.val_zero]
         omega })
    (fun c' prev =>
      let comb := prev.append np
      let hF : ∀ i, (c' + 1) * F i = c' * F i + F i := fun i => Nat.succ_mul c' (F i)
      let hF_symm : ∀ i, 2 ^ (c' * F i + F i) = 2 ^ ((c' + 1) * F i) :=
        fun i => congrArg (2 ^ ·) (hF i).symm
      let hM : ∀ k, c' * M k + M k = (c' + 1) * M k := fun k => (Nat.succ_mul c' (M k)).symm
      let hR : c' * R + R = (c' + 1) * R := (Nat.succ_mul c' R).symm
      let hR2 : 2 ^ (c' * R + R) = 2 ^ ((c' + 1) * R) := congrArg (2 ^ ·) hR
      let hR2_symm : 2 ^ ((c' + 1) * R) = 2 ^ (c' * R + R) := hR2.symm
      let hMc2 : ∀ u, 2 ^ expCacheSize (fun k => c' * M k + M k) u =
          2 ^ expCacheSize (fun k => (c' + 1) * M k) u :=
        fun u => congrArg (2 ^ ·) (by simp only [expCacheSize_def, hM])
      let hMc2_symm : ∀ u, 2 ^ expCacheSize (fun k => (c' + 1) * M k) u =
          2 ^ expCacheSize (fun k => c' * M k + M k) u := fun u => (hMc2 u).symm
      { cacheEnc := fun u w =>
          (comb.cacheEnc u (castFileLibrary hF w)).cast (hMc2 u)
        deliveryEnc := fun d w =>
          (comb.deliveryEnc d (castFileLibrary hF w)).cast hR2
        dec := fun u d x c_u =>
          (comb.dec u d (x.cast hR2_symm) (c_u.cast (hMc2_symm u))).cast (hF_symm (d u))
        dec_eq := fun u w d hd => by
          have hc : ((comb.cacheEnc u (castFileLibrary hF w)).cast (hMc2 u)).cast
              (hMc2_symm u) = comb.cacheEnc u (castFileLibrary hF w) := by
            ext; simp only [Fin.val_cast]
          have hx : ((comb.deliveryEnc d (castFileLibrary hF w)).cast hR2).cast hR2_symm =
              comb.deliveryEnc d (castFileLibrary hF w) := by
            ext; simp only [Fin.val_cast]
          have hdec := comb.dec_eq u (castFileLibrary hF w) d hd
          ext
          rw [Fin.val_cast, hc, hx, hdec, castFileLibrary_val] })
    c

/-- Three-way time/memory-sharing concatenation of schemes for common file sizes $\mathbf{F}$
with integer block counts $c_0, c_1, c_2 \in \mathbb{N}$. -/
def RestrictedDemandNonPrivateScheme.combineThree {N K : ℕ} [NeZero N]
    {M₀ M₁ M₂ : Fin K → ℕ} {F : Fin N → ℕ} {R₀ R₁ R₂ : ℕ}
    (c₀ c₁ c₂ : ℕ)
    (np₀ : RestrictedDemandNonPrivateScheme N K M₀ F R₀)
    (np₁ : RestrictedDemandNonPrivateScheme N K M₁ F R₁)
    (np₂ : RestrictedDemandNonPrivateScheme N K M₂ F R₂) :
    RestrictedDemandNonPrivateScheme N K
      (fun k => c₀ * M₀ k + c₁ * M₁ k + c₂ * M₂ k)
      (fun i => (c₀ + c₁ + c₂) * F i)
      (c₀ * R₀ + c₁ * R₁ + c₂ * R₂) :=
  let comb := ((np₀.nsmul c₀).append (np₁.nsmul c₁)).append (np₂.nsmul c₂)
  let hF : ∀ i, (c₀ + c₁ + c₂) * F i = c₀ * F i + c₁ * F i + c₂ * F i := fun i =>
    (Nat.add_mul (c₀ + c₁) c₂ (F i)).trans (congrArg (· + c₂ * F i) (Nat.add_mul c₀ c₁ (F i)))
  let hF_symm : ∀ i, 2 ^ (c₀ * F i + c₁ * F i + c₂ * F i) = 2 ^ ((c₀ + c₁ + c₂) * F i) :=
    fun i => congrArg (2 ^ ·) (hF i).symm
  { cacheEnc := fun u w => comb.cacheEnc u (castFileLibrary hF w)
    deliveryEnc := fun d w => comb.deliveryEnc d (castFileLibrary hF w)
    dec := fun u d x c_u => (comb.dec u d x c_u).cast (hF_symm (d u))
    dec_eq := fun u w d hd => by
      have hdec := comb.dec_eq u (castFileLibrary hF w) d hd
      ext
      rw [Fin.val_cast, hdec, castFileLibrary_val] }

end SchemeOperations

/-- Single-scheme normalized virtual-user reduction (Theorem 1): any
$\mathcal{D}_{\mathcal{RS}}$-non-private scheme at $(N, K, \mathbf{M}, \mathbf{F}, R)$ induces
an achievable normalized demand-private tuple $(N, K, \mathbf{M}, \mathbf{F}, R)$ via block
repetition ($n_m = m + 1$). -/
theorem IsAchievablePrivateTuple.of_restrictedDemand {N K : ℕ} [NeZero N]
    {M : Fin K → ℕ} {F : Fin N → ℕ} {R : ℕ}
    (np : RestrictedDemandNonPrivateScheme N K M F R) :
    IsAchievablePrivateTuple N K (fun k => (M k : ℝ)) (fun i => (F i : ℝ)) (R : ℝ) := by
  refine IsAchievablePrivateTuple.of_restrictedDemand_seq
    (fun m => m + 1) (fun m i => (m + 1) * F i) (fun m k => (m + 1) * M k)
    (fun m => (m + 1) * R) (fun m => np.nsmul (m + 1)) (fun m => Nat.succ_pos m) ?_
    (fun i m => by push_cast; exact le_rfl) (fun i => ?_) (fun k ε hε => ?_) (fun ε hε => ?_)
  · rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨m, hm⟩ := exists_nat_ge b
    exact ⟨m, fun n hn => le_trans hm (by exact_mod_cast Nat.le_succ_of_le hn)⟩
  · refine tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨0, fun m _ => ?_⟩)
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    push_cast; rw [mul_div_cancel_left₀ _ hm]
  · refine Filter.eventually_atTop.2 ⟨0, fun m _ => ?_⟩
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    push_cast; rw [mul_div_cancel_left₀ _ hm]; linarith
  · refine Filter.eventually_atTop.2 ⟨0, fun m _ => ?_⟩
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    push_cast; rw [mul_div_cancel_left₀ _ hm]; linarith

end Papers.arxiv_2610_13914
end
