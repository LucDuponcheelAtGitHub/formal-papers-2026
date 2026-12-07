module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yotam Svoray, "The Algebraicity Problem for
   Hard-Core Entropy Constants on the Discrete Hypertori", arXiv:2608.28332v2,
   https://arxiv.org/abs/2608.28332. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SymmetricPerron
public import PaperLib.NumberTheory.AlgebraicIntegers.PisotSalem
public import Papers.arxiv_2608_28332.Defs

import PaperLib.Combinatorics.SimpleGraph.RegularIndepSet
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Existence, Envelopes, Dimensional Decay, and Spectral Asymptotics of `κ_d`

Existence, two-sided envelopes, logarithmic convergence rates, dimensional monotonicity, explicit
conflict-graph and Kahn–Zhao bounds, large-dimension limit `κ_d → √2`, and symmetric
Perron–Frobenius spectral asymptotics for hard-core entropy constants on discrete hypertori
(`arXiv:2608.28332v2`), verified under standard Lean axioms.

## Main declarations

- **Existence, infimum, envelopes, and convergence rate**: `hardCoreConst_eq_iInf_grid`,
  `tendsto_gridRoot_hardCoreConst`, `tendsto_torusRoot_hardCoreConst`,
  `hardCoreConst_pow_mul_two_zpow_le_indepCountTorus`, `indepCountTorus_le_hardCoreConst_pow_succ`,
  `abs_div_log_indepCountTorus_sub_log_hardCoreConst_le`.
- **Golden-ratio value, parity bounds, dimensional decay, and `d → ∞` limit**:
  `hardCoreConst_one_eq_goldenRatio`, `sqrt_two_le_hardCoreConst`, `hardCoreConst_le_sqrt_three`,
  `hardCoreConst_succ_le`, `conflictLowerBound_le_hardCoreConst`, `hardCoreConst_le_kahn_zhao`,
  `hardCoreConst_sub_sqrt_two_lt`, `tendsto_hardCoreConst_sqrt_two`.
- **Symmetric Perron–Frobenius and strip transfer-matrix asymptotics**:
  `exists_eigenvalue_eq_transferSpectralRadius`, `isIntegral_transferSpectralRadius`,
  `norm_conjugate_le_transferSpectralRadius`, `transferSpectralRadius_mono`,
  `tendsto_transferSpectralRadius_rpow`, `trace_transferMatrix_two_three_cubed`,
  `indepCountTorus_two_three`, `indepCountTorus_two_three_lt_transferSpectralRadius_cubed`,
  `tendsto_gridSpectralRadius_rpow`.

## Source correspondence

Corresponds to `v6.tex`:
- `\label{thm:existence}`: `indepCountTorus_le_indepCountGrid` through
  `abs_div_log_indepCountTorus_sub_log_hardCoreConst_le`.
- `\label{ex:lucas}` & `\label{lem:naive_bound}`: `hardCoreConst_one_eq_goldenRatio` through
  `mem_exceptionalSet_iff_torusRoot_eq`.
- `\label{thm:decreasing}`: `indepCountTorus_succ_le_pow` through `tendsto_hardCoreConst_sqrt_two`.
- `\label{prop:Perron_Frob}`, Remark 2.16 (`v6.tex:554–556`), & `\label{prop:mu}`:
  `isHermitian_transferMatrix_real` through
  `indepCountTorus_two_three_lt_transferSpectralRadius_cubed`.
-/

@[expose] public section

namespace Papers.arxiv_2608_28332

open Filter Matrix Polynomial SimpleGraph Topology
open scoped RealInnerProductSpace

/-! ### 1. Edge Deletion, Box Monotonicity, Submultiplicativity, and Buffering -/

private def deletePairEdge {V : Type*} (G : SimpleGraph V) (a b : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a))
  symm := ⟨fun _ _ ⟨hadj, hnot⟩ ↦ ⟨hadj.symm, by tauto⟩⟩
  loopless := ⟨fun x ⟨hadj, _⟩ ↦ G.loopless.irrefl x hadj⟩

private theorem card_indepSets_deletePairEdge_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (a b : V) :
    (deletePairEdge G a b).indepSets.card ≤ 2 * G.indepSets.card := by
  classical
  let H := deletePairEdge G a b
  have hmem_erase : ∀ {S : Finset V}, S ∈ H.indepSets → S.erase b ∈ G.indepSets := fun hS ↦ by
    rw [SimpleGraph.mem_indepSets_iff] at hS ⊢; intro x hx y hy hne hadj
    rw [Finset.mem_coe, Finset.mem_erase] at hx hy; refine hS hx.2 hy.2 hne ⟨hadj, ?_⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [exact hy.1 rfl; exact hx.1 rfl]
  have hmem_keep : ∀ {S : Finset V}, S ∈ H.indepSets → ¬ (a ∈ S ∧ b ∈ S) → S ∈ G.indepSets :=
    fun hS hnot ↦ SimpleGraph.mem_indepSets_iff.mpr fun x hx y hy hne hadj ↦
      (SimpleGraph.mem_indepSets_iff.mp hS) hx hy hne ⟨hadj, by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [exact hnot ⟨hx, hy⟩; exact hnot ⟨hy, hx⟩]⟩
  let φ (S : H.indepSets) : Bool × G.indepSets :=
    if h : a ∈ S.1 ∧ b ∈ S.1 then (true, ⟨S.1.erase b, hmem_erase S.2⟩)
    else (false, ⟨S.1, hmem_keep S.2 h⟩)
  have hinj : Function.Injective φ := fun S₁ S₂ hφ ↦ by
    dsimp only [φ] at hφ; split_ifs at hφ with h₁ h₂ h₂
    · have herase : S₁.1.erase b = S₂.1.erase b :=
        congr_arg (fun p : Bool × G.indepSets ↦ p.2.1) hφ
      exact Subtype.ext (by rw [← Finset.insert_erase h₁.2, ← Finset.insert_erase h₂.2, herase])
    · simp at hφ
    · simp at hφ
    · exact Subtype.ext (congr_arg (fun p : Bool × G.indepSets ↦ p.2.1) hφ)
  calc H.indepSets.card = Fintype.card H.indepSets := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (Bool × G.indepSets) := Fintype.card_le_of_injective φ hinj
    _ = 2 * G.indepSets.card := by rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe]

private theorem card_indepSets_le_two_pow_mul_of_cover {V : Type*} [Fintype V]
    (s : Finset (V × V)) : ∀ (G H : SimpleGraph V),
      (∀ u v, G.Adj u v → H.Adj u v ∨ (u, v) ∈ s ∨ (v, u) ∈ s) →
      H.indepSets.card ≤ 2 ^ s.card * G.indepSets.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro G H hcov; rw [Finset.card_empty, pow_zero, one_mul]
    refine Finset.card_le_card fun S hS ↦ SimpleGraph.mem_indepSets_iff.mpr fun x hx y hy hne ha ↦
      ?_
    rcases hcov x y ha with hH | h | h <;>
      [exact (SimpleGraph.mem_indepSets_iff.mp hS) hx hy hne hH; simp at h; simp at h]
  | @insert p s' hp ih =>
    intro G H hcov; rw [Finset.card_insert_of_notMem hp, pow_succ']
    let G' := deletePairEdge G p.1 p.2
    have hcov' : ∀ u v, G'.Adj u v → H.Adj u v ∨ (u, v) ∈ s' ∨ (v, u) ∈ s' := by
      intro u v ⟨hadj, hnot⟩; rcases hcov u v hadj with hH | h1 | h2
      · exact Or.inl hH
      · exact (Finset.mem_insert.mp h1).elim (fun h ↦ False.elim (hnot (Or.inl
          ⟨congr_arg Prod.fst h, congr_arg Prod.snd h⟩))) (Or.inr ∘ Or.inl)
      · exact (Finset.mem_insert.mp h2).elim (fun h ↦ False.elim (hnot (Or.inr
          ⟨congr_arg Prod.snd h, congr_arg Prod.fst h⟩))) (Or.inr ∘ Or.inr)
    exact (ih G' H hcov').trans ((Nat.mul_le_mul_left _
      (card_indepSets_deletePairEdge_le G p.1 p.2)).trans_eq (by ring))

private theorem card_indepSets_le_pow_of_block {V ι W : Type*} [Fintype V] [Fintype ι]
    [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W} (pt : ι → W → V)
    (hpt : ∀ q, Function.Injective (pt q)) (hadj : ∀ q u v, H.Adj u v → G.Adj (pt q u) (pt q v))
    (hsurj : ∀ x : V, ∃ q u, pt q u = x) :
    G.indepSets.card ≤ H.indepSets.card ^ Fintype.card ι := by
  classical
  let restrict (S : G.indepSets) (q : ι) : H.indepSets := ⟨Finset.univ.filter (pt q · ∈ S.1), by
    rw [SimpleGraph.mem_indepSets_iff]; intro u hu v hv hne huv
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    exact (SimpleGraph.mem_indepSets_iff.mp S.2) hu hv ((hpt q).ne hne) (hadj q u v huv)⟩
  have hinj : Function.Injective restrict := fun S₁ S₂ hEq ↦ Subtype.ext <| by
    ext x; obtain ⟨q, u, rfl⟩ := hsurj x
    simpa [restrict] using eq_iff_iff.mp (congr_arg (u ∈ ·.1) (congr_fun hEq q))
  calc G.indepSets.card = Fintype.card G.indepSets := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (ι → H.indepSets) := Fintype.card_le_of_injective restrict hinj
    _ = H.indepSets.card ^ Fintype.card ι := by rw [Fintype.card_fun, Fintype.card_coe]

private theorem pow_card_indepSets_le_of_blocks {V ι W : Type*} [Fintype V] [Fintype ι]
    [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W} (pt : ι → W → V)
    (hpt : ∀ q₁ u₁ q₂ u₂, pt q₁ u₁ = pt q₂ u₂ → q₁ = q₂ ∧ u₁ = u₂)
    (hsep : ∀ q₁ u₁ q₂ u₂, G.Adj (pt q₁ u₁) (pt q₂ u₂) → q₁ = q₂ ∧ H.Adj u₁ u₂) :
    H.indepSets.card ^ Fintype.card ι ≤ G.indepSets.card := by
  classical
  let glue (F : ι → H.indepSets) : G.indepSets :=
    ⟨(Finset.univ.sigma fun q ↦ (F q).1).image fun p ↦ pt p.1 p.2, by
      rw [SimpleGraph.mem_indepSets_iff]; intro x hx y hy hne hadj
      rcases Finset.mem_image.mp hx with ⟨⟨q₁, u₁⟩, h₁, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨⟨q₂, u₂⟩, h₂, rfl⟩
      obtain ⟨rfl, hu_adj⟩ := hsep q₁ u₁ q₂ u₂ hadj
      exact (SimpleGraph.mem_indepSets_iff.mp (F q₁).2) (Finset.mem_sigma.mp h₁).2
        (Finset.mem_sigma.mp h₂).2 (fun h ↦ hne (by subst h; rfl)) hu_adj⟩
  have hinj : Function.Injective glue := fun F₁ F₂ hEq ↦ funext fun q ↦ Subtype.ext <| by
    ext u; have hmem := eq_iff_iff.mp (congr_arg (pt q u ∈ ·.1) hEq)
    have hiff (F) : pt q u ∈ (glue F).1 ↔ u ∈ (F q).1 := by
      simp only [glue, Finset.mem_image, Finset.mem_sigma, Finset.mem_univ, true_and, Sigma.exists]
      exact ⟨fun ⟨q', u', hu', h⟩ ↦ by obtain ⟨rfl, rfl⟩ := hpt q' u' q u h; exact hu',
        fun hu ↦ ⟨q, u, hu, rfl⟩⟩
    rwa [hiff F₁, hiff F₂] at hmem
  calc H.indepSets.card ^ Fintype.card ι
      = Fintype.card (ι → H.indepSets) := by rw [Fintype.card_fun, Fintype.card_coe]
    _ ≤ Fintype.card G.indepSets := Fintype.card_le_of_injective glue hinj
    _ = G.indepSets.card := Fintype.card_coe _

private def finToZModEquiv (d n : ℕ) [NeZero n] : (Fin d → Fin n) ≃ (Fin d → ZMod n) where
  toFun u i := ((u i : ℕ) : ZMod n)
  invFun x i := ⟨(x i).val, (x i).val_lt⟩
  left_inv u := by ext i; exact ZMod.val_natCast_of_lt (u i).isLt
  right_inv x := by ext i; exact ZMod.natCast_zmod_val (x i)

private theorem card_indepSets_comap_equiv {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph W) (e : V ≃ W) : (G.comap e).indepSets.card = G.indepSets.card := by
  classical
  refine Finset.card_bij (fun S _ ↦ S.map e.toEmbedding) (fun S hS ↦ ?_)
    (fun S₁ _ S₂ _ hEq ↦ Finset.map_injective e.toEmbedding hEq)
    (fun T hT ↦ ⟨T.map e.symm.toEmbedding, ?_, by ext x; simp⟩)
  · rw [SimpleGraph.mem_indepSets_iff] at hS ⊢; intro x hx y hy hne hadj
    rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩; rcases Finset.mem_map.mp hy with ⟨v, hv, rfl⟩
    exact hS hu hv (fun h ↦ hne (congr_arg e h)) hadj
  · rw [SimpleGraph.mem_indepSets_iff] at hT ⊢; intro u hu v hv hne hadj
    rcases Finset.mem_map.mp hu with ⟨x, hx, rfl⟩; rcases Finset.mem_map.mp hv with ⟨y, hy, rfl⟩
    exact hT hx hy (fun h ↦ hne (congr_arg e.symm h)) (by simpa [SimpleGraph.comap_adj] using hadj)

private theorem gridGraph_le_comap_torusGraph (d n : ℕ) [NeZero n] :
    gridGraph d n ≤ (torusGraph d n).comap (finToZModEquiv d n) := by
  have hdir {u v : Fin d → Fin n} (i : Fin d) (hc : ∀ j ≠ i, u j = v j)
      (hs : (u i : ℕ) + 1 = (v i : ℕ)) :
      finToZModEquiv d n u - finToZModEquiv d n v = -Pi.single i 1 := by
    ext j; by_cases hj : j = i
    · subst hj; simp only [finToZModEquiv, Equiv.coe_fn_mk, Pi.sub_apply, Pi.neg_apply,
        Pi.single_eq_same, ← hs, Nat.cast_add, Nat.cast_one]; abel
    · simp [finToZModEquiv, hj, hc j hj]
  intro u v hadj; rw [SimpleGraph.comap_adj, torusGraph_adj_iff]
  refine ⟨(finToZModEquiv d n).injective.ne ((gridGraph d n).ne_of_adj hadj), ?_⟩
  rcases gridGraph_adj_iff.mp hadj with ⟨i, hc, hs | hs⟩
  · exact ⟨i, Or.inr (hdir i hc hs)⟩
  · exact ⟨i, Or.inl (by have h := hdir i (fun j hj ↦ (hc j hj).symm) hs; linear_combination -h)⟩

private theorem grid_tiling_edge_bound {d k n : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    indepCountGrid d n ^ (k ^ d) ≤ 2 ^ (d * k ^ d * n ^ (d - 1)) * indepCountTorus d (k * n) := by
  classical
  have : NeZero (k * n) := ⟨Nat.pos_iff_ne_zero.mp (Nat.mul_pos hk hn)⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [indepCountTorus_eq_card_indepSets, Nat.add_sub_cancel]
  let N := k * n; let e := finToZModEquiv (m + 1) N; let G := (torusGraph (m + 1) N).comap e
  rw [← card_indepSets_comap_equiv (torusGraph (m + 1) N) e]
  let H : SimpleGraph (Fin (m + 1) → Fin N) :=
    { Adj := fun u v ↦ (∀ j, (u j : ℕ) / n = (v j : ℕ) / n) ∧ (gridGraph (m + 1) n).Adj
        (fun j ↦ ⟨(u j : ℕ) % n, Nat.mod_lt _ hn⟩) (fun j ↦ ⟨(v j : ℕ) % n, Nat.mod_lt _ hn⟩)
      symm := ⟨fun _ _ ⟨hq, hadj⟩ ↦ ⟨fun j ↦ (hq j).symm, hadj.symm⟩⟩
      loopless := ⟨fun _ ⟨_, hadj⟩ ↦ (gridGraph (m + 1) n).loopless.irrefl _ hadj⟩ }
  let pt (q : Fin (m + 1) → Fin k) (u : Fin (m + 1) → Fin n) (j : Fin (m + 1)) : Fin N :=
    ⟨(q j : ℕ) * n + (u j : ℕ), by
      have := Nat.mul_le_mul_right n (q j).isLt; have := (u j).isLt; dsimp [N]; nlinarith⟩
  have hdiv (q u j) : (pt q u j : ℕ) / n = (q j : ℕ) := by
    dsimp [pt]; rw [mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt (u j).isLt, add_zero]
  have hmod (q u j) : (pt q u j : ℕ) % n = (u j : ℕ) := by
    dsimp [pt]; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (u j).isLt]
  have hH_card : indepCountGrid (m + 1) n ^ (k ^ (m + 1)) ≤ H.indepSets.card := by
    simpa [indepCountGrid_def] using pow_card_indepSets_le_of_blocks (G := H)
      (H := gridGraph (m + 1) n) pt
      (fun q₁ u₁ q₂ u₂ h ↦ ⟨funext fun j ↦ Fin.ext (by rw [← hdiv q₁ u₁ j, ← hdiv q₂ u₂ j, h]),
        funext fun j ↦ Fin.ext (by rw [← hmod q₁ u₁ j, ← hmod q₂ u₂ j, h])⟩)
      (fun q₁ u₁ q₂ u₂ ⟨hq, hadj⟩ ↦ ⟨funext fun j ↦ Fin.ext
        (by rw [← hdiv q₁ u₁ j, ← hdiv q₂ u₂ j, hq j]), by
          rwa [show (fun j ↦ (⟨(pt q₁ u₁ j : ℕ) % n, Nat.mod_lt _ hn⟩ : Fin n)) = u₁ from
                funext fun j ↦ Fin.ext (hmod q₁ u₁ j),
              show (fun j ↦ (⟨(pt q₂ u₂ j : ℕ) % n, Nat.mod_lt _ hn⟩ : Fin n)) = u₂ from
                funext fun j ↦ Fin.ext (hmod q₂ u₂ j)] at hadj⟩)
  let nextMod (a : Fin N) : Fin N := ⟨((a.val : ZMod N) + 1).val, ((a.val : ZMod N) + 1).val_lt⟩
  let cutPair : Fin (m + 1) × Fin k × (Fin m → Fin N) →
      (Fin (m + 1) → Fin N) × (Fin (m + 1) → Fin N) := fun ⟨i, q, w⟩ ↦
    let ui : Fin N := ⟨(q : ℕ) * n + (n - 1), by
      have := Nat.mul_le_mul_right n q.isLt; have := Nat.sub_add_cancel hn; dsimp [N]; nlinarith⟩
    (i.insertNth ui w, i.insertNth (nextMod ui) w)
  let s := Finset.univ.image cutPair
  have hs_card : s.card ≤ (m + 1) * k ^ (m + 1) * n ^ m :=
    Finset.card_image_le.trans_eq (by simp [N, mul_pow, pow_succ']; ring)
  have hstep_aux (u v : Fin (m + 1) → Fin N) (i : Fin (m + 1))
      (hdiff : e v - e u = Pi.single i 1) : H.Adj u v ∨ (u, v) ∈ s := by
    have hcoord (j) (hj : j ≠ i) : u j = v j := by
      have hcj := congr_fun hdiff j; rw [Pi.sub_apply, Pi.single_eq_of_ne hj, sub_eq_zero] at hcj
      exact Fin.ext (by simpa [e, finToZModEquiv, ZMod.val_natCast_of_lt (u j).isLt,
        ZMod.val_natCast_of_lt (v j).isLt] using congr_arg ZMod.val hcj.symm)
    have hmod_eq : ((v i : ℕ) : ZMod N) = ((u i : ℕ) : ZMod N) + 1 := by
      have hi := congr_fun hdiff i
      simp only [e, finToZModEquiv, Equiv.coe_fn_mk, Pi.sub_apply, Pi.single_eq_same] at hi
      exact eq_add_of_sub_eq' hi
    by_cases hrem : (u i : ℕ) % n < n - 1
    · left; have hrem_lt : (u i : ℕ) % n + 1 < n := by omega
      have hui_lt : (u i : ℕ) + 1 < N := by
        have := Nat.div_add_mod (u i : ℕ) n
        have := Nat.mul_le_mul_left n (Nat.div_lt_of_lt_mul (by simp [N, mul_comm]) :
          (u i : ℕ) / n < k); dsimp [N]; nlinarith
      have hvi_eq : (v i : ℕ) = (u i : ℕ) + 1 := by
        have hv := congr_arg ZMod.val (show ((v i : ℕ) : ZMod N) = (((u i : ℕ) + 1 : ℕ) : ZMod N)
          by push_cast; exact hmod_eq)
        rwa [ZMod.val_natCast_of_lt (v i).isLt, ZMod.val_natCast_of_lt hui_lt] at hv
      have hv_decomp : (v i : ℕ) = n * ((u i : ℕ) / n) + ((u i : ℕ) % n + 1) := by
        have := Nat.div_add_mod (u i : ℕ) n; omega
      refine ⟨fun j ↦ ?_, gridGraph_adj_iff.mpr ⟨i, fun j hj ↦ Fin.ext (by simp [hcoord j hj]),
        Or.inl (by dsimp only; rw [hv_decomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt])⟩⟩
      by_cases hj : j = i
      · subst hj; rw [hv_decomp, Nat.mul_add_div hn, Nat.div_eq_of_lt hrem_lt, add_zero]
      · rw [hcoord j hj]
    · right; have hrem_eq : (u i : ℕ) % n = n - 1 := by have := Nat.mod_lt (u i : ℕ) hn; omega
      let q : Fin k := ⟨(u i : ℕ) / n, Nat.div_lt_of_lt_mul (by simp [N, mul_comm])⟩
      have hui_val : (q : ℕ) * n + (n - 1) = (u i : ℕ) := by
        dsimp [q]; have hdiv := Nat.div_add_mod (u i : ℕ) n; rw [hrem_eq] at hdiv; nlinarith
      refine Finset.mem_image.mpr ⟨(i, q, i.removeNth u), Finset.mem_univ _,
        Prod.ext (funext fun j ↦ Fin.ext ?_) (funext fun j ↦ Fin.ext ?_)⟩
      · by_cases hj : j = i
        · subst hj; simp [cutPair, hui_val]
        · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
          simp [cutPair, Fin.insertNth_apply_succAbove, Fin.removeNth]
      · by_cases hj : j = i
        · subst hj
          simp only [cutPair, nextMod, Fin.insertNth_apply_same]
          rw [hui_val, ← hmod_eq, ZMod.val_natCast_of_lt (v j).isLt]
        · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
          simp [cutPair, Fin.insertNth_apply_succAbove, Fin.removeNth,
            hcoord (i.succAbove l) (i.succAbove_ne l)]
  have hcov (u v) (hadj : G.Adj u v) : H.Adj u v ∨ (u, v) ∈ s ∨ (v, u) ∈ s := by
    rcases (torusGraph_adj_iff.mp (SimpleGraph.comap_adj.mp hadj)) with ⟨_, i, hdiff | hdiff⟩
    · exact (hstep_aux v u i hdiff).imp (·.symm) Or.inr
    · exact (hstep_aux u v i (by linear_combination -hdiff)).imp id Or.inl
  exact hH_card.trans ((card_indepSets_le_two_pow_mul_of_cover s G H hcov).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hs_card)))

/-- Deleting wraparound edges from `T_d(n)` to obtain `B_d(n)` gives `a_d(n) ≤ b_d(n)`. -/
theorem indepCountTorus_le_indepCountGrid {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    indepCountTorus d n ≤ indepCountGrid d n := by
  have : NeZero n := ⟨by omega⟩; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [indepCountTorus_eq_card_indepSets, indepCountGrid_def,
    ← card_indepSets_comap_equiv (torusGraph (m + 1) n) (finToZModEquiv (m + 1) n)]
  exact Finset.card_le_card fun S hS ↦ SimpleGraph.mem_indepSets_iff.mpr fun x hx y hy hne hadj ↦
    (SimpleGraph.mem_indepSets_iff.mp hS) hx hy hne (gridGraph_le_comap_torusGraph (m + 1) n hadj)

/-- Deleting at most `d * n ^ (d - 1)` wraparound edges bounds `b_d(n) ≤ 2^{d n^{d-1}} a_d(n)`. -/
theorem indepCountGrid_le_two_pow_mul_indepCountTorus {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    indepCountGrid d n ≤ 2 ^ (d * n ^ (d - 1)) * indepCountTorus d n := by
  simpa using grid_tiling_edge_bound hd (le_refl 1) hn

/-- Monotonicity `b_d(m) ≤ b_d(n)` of grid independent-set counts for `m ≤ n`. -/
theorem indepCountGrid_mono {d m n : ℕ} (hmn : m ≤ n) :
    indepCountGrid d m ≤ indepCountGrid d n := by
  rw [indepCountGrid_def, indepCountGrid_def]
  let emb : (Fin d → Fin m) ↪ (Fin d → Fin n) := ⟨fun u i ↦ Fin.castLE hmn (u i),
    fun u v huv ↦ funext fun i ↦ Fin.castLE_injective hmn (congr_fun huv i)⟩
  refine Finset.card_le_card_of_injOn (·.map emb) (fun S hS ↦ ?_)
    (fun S₁ _ S₂ _ hEq ↦ Finset.map_injective emb hEq)
  rw [Finset.mem_coe, SimpleGraph.mem_indepSets_iff] at hS ⊢; intro x hx y hy hne hadj
  rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩; rcases Finset.mem_map.mp hy with ⟨v, hv, rfl⟩
  rcases gridGraph_adj_iff.mp hadj with ⟨i, hcoord, hstep⟩
  exact hS hu hv (fun h ↦ hne (congr_arg emb h))
    (gridGraph_adj_iff.mpr ⟨i, fun j hj ↦ Fin.castLE_injective hmn (hcoord j hj), hstep⟩)

/-- Submultiplicativity `b_d(k * n) ≤ b_d(n) ^ (k ^ d)` along multiples for `k, n ≥ 1`. -/
theorem indepCountGrid_mul_le {d k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    indepCountGrid d (k * n) ≤ indepCountGrid d n ^ (k ^ d) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  let pt (q : Fin d → Fin (k' + 1)) (u : Fin d → Fin n) (i : Fin d) : Fin ((k' + 1) * n) :=
    ⟨(q i : ℕ) * n + (u i : ℕ), by
      have := Nat.mul_le_mul_right n (q i).isLt; have := (u i).isLt; nlinarith⟩
  simpa [indepCountGrid_def] using card_indepSets_le_pow_of_block
    (G := gridGraph d ((k' + 1) * n)) (H := gridGraph d n) pt
    (fun q u v h ↦ funext fun i ↦ Fin.ext <| by
      have hi := congr_arg Fin.val (congr_fun h i); dsimp [pt] at hi; omega)
    (fun q u v hadj ↦ by
      rcases gridGraph_adj_iff.mp hadj with ⟨i, hc, hs⟩
      exact gridGraph_adj_iff.mpr ⟨i, fun j hj ↦ by simp [pt, hc j hj], by dsimp [pt]; omega⟩)
    (fun x ↦ ⟨fun i ↦ ⟨(x i : ℕ) / n, Nat.div_lt_of_lt_mul (by nlinarith [(x i).isLt])⟩,
      fun i ↦ ⟨(x i : ℕ) % n, Nat.mod_lt _ hn⟩, funext fun i ↦ Fin.ext <| by
        dsimp [pt]; have := Nat.div_add_mod (x i : ℕ) n; nlinarith⟩)

/-- Supermultiplicativity via empty buffer layers: `b_d(n) ^ (k ^ d) ≤ b_d(k * (n + 1) - 1)`. -/
theorem indepCountGrid_pow_le_buffer {d k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    indepCountGrid d n ^ (k ^ d) ≤ indepCountGrid d (k * (n + 1) - 1) := by
  let N := k * (n + 1) - 1
  have hN : N + 1 = k * (n + 1) :=
    Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 1 * 2) (Nat.mul_le_mul hk (Nat.succ_le_succ hn)))
  have hdiv {q : Fin k} {a : ℕ} (ha : a < n + 1) : ((q : ℕ) * (n + 1) + a) / (n + 1) = q := by
    rw [mul_comm, Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt ha, add_zero]
  have hcoord_inj {q₁ q₂ : Fin k} {u₁ u₂ : Fin n}
      (h : (q₁ : ℕ) * (n + 1) + (u₁ : ℕ) = (q₂ : ℕ) * (n + 1) + (u₂ : ℕ)) : q₁ = q₂ ∧ u₁ = u₂ := by
    have hq : (q₁ : ℕ) = (q₂ : ℕ) := by
      simpa [hdiv (Nat.lt_succ_of_lt u₁.isLt), hdiv (Nat.lt_succ_of_lt u₂.isLt)] using
        congr_arg (· / (n + 1)) h
    exact ⟨Fin.ext hq, Fin.ext (by rw [hq] at h; omega)⟩
  have hstep_inj {q₁ q₂ : Fin k} {u₁ u₂ : Fin n}
      (h : ((q₁ : ℕ) * (n + 1) + (u₁ : ℕ)) + 1 = (q₂ : ℕ) * (n + 1) + (u₂ : ℕ)) :
      q₁ = q₂ ∧ (u₁ : ℕ) + 1 = (u₂ : ℕ) := by
    have hq : (q₁ : ℕ) = (q₂ : ℕ) := by
      simpa [Nat.add_assoc, hdiv (Nat.succ_lt_succ u₁.isLt), hdiv (Nat.lt_succ_of_lt u₂.isLt)]
        using congr_arg (· / (n + 1)) h
    exact ⟨Fin.ext hq, by rw [hq] at h; omega⟩
  let pt (q : Fin d → Fin k) (u : Fin d → Fin n) (i : Fin d) : Fin N :=
    ⟨(q i : ℕ) * (n + 1) + (u i : ℕ), by nlinarith [(q i).isLt, (u i).isLt]⟩
  simpa [indepCountGrid_def, N] using pow_card_indepSets_le_of_blocks (G := gridGraph d N)
    (H := gridGraph d n) pt
    (fun q₁ u₁ q₂ u₂ h ↦ ⟨funext fun i ↦ (hcoord_inj (congr_arg Fin.val (congr_fun h i))).1,
      funext fun i ↦ (hcoord_inj (congr_arg Fin.val (congr_fun h i))).2⟩)
    (fun q₁ u₁ q₂ u₂ hadj ↦ by
      rcases gridGraph_adj_iff.mp hadj with ⟨i, hcoord, hstep⟩
      refine ⟨funext fun j ↦ ?_, gridGraph_adj_iff.mpr ⟨i,
        fun j hj ↦ (hcoord_inj (congr_arg Fin.val (hcoord j hj))).2,
        hstep.imp (fun h ↦ (hstep_inj h).2) (fun h ↦ (hstep_inj h).2)⟩⟩
      by_cases hj : j = i
      · subst hj; exact hstep.elim (fun h ↦ (hstep_inj h).1) (fun h ↦ (hstep_inj h).1.symm)
      · exact (hcoord_inj (congr_arg Fin.val (hcoord j hj))).1)

/-! ### 2. Existence, Infimum Characterization, Two-Sided Envelope, and Convergence Rate -/

private noncomputable def gridRoot (d n : ℕ) : ℝ := (indepCountGrid d n : ℝ) ^ (1 / ((n : ℝ) ^ d))
private noncomputable def gridInfConst (d : ℕ) : ℝ := ⨅ n : {n : ℕ // 1 ≤ n}, gridRoot d n.1
private theorem one_le_gridRoot (d n : ℕ) : 1 ≤ gridRoot d n :=
  Real.one_le_rpow (by exact_mod_cast one_le_indepCountGrid d n) (by positivity)
private theorem bddBelow_range_gridRoot (d : ℕ) :
    BddBelow (Set.range fun n : {n : ℕ // 1 ≤ n} ↦ gridRoot d n.1) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; exact one_le_gridRoot d n.1⟩
private theorem one_le_gridInfConst (d : ℕ) : 1 ≤ gridInfConst d :=
  le_ciInf fun n ↦ one_le_gridRoot d n.1
private theorem gridInfConst_le_gridRoot {d n : ℕ} (hn : 1 ≤ n) :
    gridInfConst d ≤ gridRoot d n := ciInf_le (bddBelow_range_gridRoot d) ⟨n, hn⟩

private theorem tendsto_gridRoot_gridInfConst (d : ℕ) :
    Tendsto (gridRoot d) atTop (𝓝 (gridInfConst d)) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn using ha.trans_le (gridInfConst_le_gridRoot hn)
  · obtain ⟨⟨m, hm⟩, hmb⟩ := exists_lt_of_ciInf_lt hb
    have hlim : Tendsto (fun n : ℕ ↦ (gridRoot d m) ^ ((1 + (m : ℝ) / (n : ℝ)) ^ d))
        atTop (𝓝 ((gridRoot d m) ^ ((1 + (0 : ℝ)) ^ d))) :=
      tendsto_const_nhds.rpow ((tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).pow d)
        (Or.inl (by linarith [one_le_gridRoot d m]))
    rw [add_zero, one_pow, Real.rpow_one] at hlim
    filter_upwards [eventually_ge_atTop m, hlim.eventually (gt_mem_nhds hmb)] with n hnm hnb
    have hn_le : n ≤ (n / m + 1) * m := by
      have := Nat.div_add_mod n m; have := Nat.mod_lt n hm; nlinarith
    have hgrid := (indepCountGrid_mono (d := d) hn_le).trans
      (indepCountGrid_mul_le (Nat.le_add_left 1 _) hm)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hm.trans hnm)
    have hnd_pos : (0 : ℝ) < (n : ℝ) ^ d := by positivity
    have hmd_pos : (0 : ℝ) < (m : ℝ) ^ d := by positivity
    have hstep1 : gridRoot d n ≤ (gridRoot d m) ^ ((((n / m + 1 : ℕ) * (m : ℝ)) / (n : ℝ)) ^ d) :=
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hgrid) (by positivity)).trans_eq <|
        by dsimp only [gridRoot]; rw [Nat.cast_pow, ← Real.rpow_natCast,
            ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg _),
            Nat.cast_pow, div_pow, mul_pow]; congr 1; field_simp [hmd_pos.ne', hnd_pos.ne']
    have hrat_le : ((n / m + 1 : ℕ) * (m : ℝ)) / (n : ℝ) ≤ 1 + (m : ℝ) / (n : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_div]; gcongr
      exact (div_le_one hn_pos).mpr (by exact_mod_cast Nat.div_mul_le_self n m)
    exact (hstep1.trans (Real.rpow_le_rpow_of_exponent_le (one_le_gridRoot d m)
      (pow_le_pow_left₀ (by positivity) hrat_le d))).trans_lt hnb

private theorem tendsto_torusRoot_gridInfConst {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (torusRoot d) atTop (𝓝 (gridInfConst d)) := by
  have hlower_lim : Tendsto (fun n : ℕ ↦ gridRoot d n * (2 : ℝ) ^ (-(d : ℝ) / (n : ℝ)))
      atTop (𝓝 (gridInfConst d * (2 : ℝ) ^ (0 : ℝ))) :=
    (tendsto_gridRoot_gridInfConst d).mul (tendsto_const_nhds.rpow
      (by simpa using (tendsto_const_nhds (x := -(d : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      (Or.inl (by norm_num)))
  rw [Real.rpow_zero, mul_one] at hlower_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim (tendsto_gridRoot_gridInfConst d)
    ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hnd1_ne : (n : ℝ) ^ (d - 1) ≠ 0 := by positivity
    have hpow_eq : ((d * n ^ (d - 1) : ℕ) : ℝ) / ((n : ℝ) ^ d) = (d : ℝ) / (n : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_pow, show (n : ℝ) ^ d = (n : ℝ) * (n : ℝ) ^ (d - 1) by
        rw [← pow_succ', Nat.sub_add_cancel hd]]; field_simp [hn_pos.ne', hnd1_ne]
    have hrpow : gridRoot d n ≤ (2 : ℝ) ^ ((d : ℝ) / (n : ℝ)) * torusRoot d n :=
      (Real.rpow_le_rpow (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (indepCountGrid_le_two_pow_mul_indepCountTorus hd hn))
        (by positivity)).trans_eq (by
          rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), torusRoot_def,
            Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            mul_one_div, hpow_eq])
    exact (mul_le_mul_of_nonneg_right hrpow (by positivity)).trans_eq (by
      rw [mul_right_comm, ← Real.rpow_add (by norm_num), neg_div, add_neg_cancel, Real.rpow_zero,
        one_mul])
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [torusRoot_def]; exact Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast indepCountTorus_le_indepCountGrid hd hn) (by positivity)

/-- Infimum formula `κ_d = ⨅ n ≥ 1, b_d(n) ^ (1 / n^d)` for `d ≥ 1`. -/
theorem hardCoreConst_eq_iInf_grid {d : ℕ} (hd : 1 ≤ d) :
    hardCoreConst d =
      ⨅ n : {n : ℕ // 1 ≤ n}, (indepCountGrid d n.1 : ℝ) ^ (1 / ((n.1 : ℝ) ^ d)) := by
  rw [hardCoreConst_def]; exact (tendsto_torusRoot_gridInfConst hd).limUnder_eq

/-- Convergence `b_d(n) ^ (1 / n^d) → κ_d` for `d ≥ 1`. -/
theorem tendsto_gridRoot_hardCoreConst {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun n : ℕ ↦ (indepCountGrid d n : ℝ) ^ (1 / ((n : ℝ) ^ d))) atTop
      (𝓝 (hardCoreConst d)) := by
  rw [hardCoreConst_eq_iInf_grid hd]; exact tendsto_gridRoot_gridInfConst d

/-- Convergence `γ_n = a_d(n) ^ (1 / n^d) → κ_d` for `d ≥ 1`. -/
theorem tendsto_torusRoot_hardCoreConst {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (torusRoot d) atTop (𝓝 (hardCoreConst d)) := by
  have heq : hardCoreConst d = gridInfConst d := hardCoreConst_eq_iInf_grid hd
  rw [heq]; exact tendsto_torusRoot_gridInfConst hd

private theorem one_le_hardCoreConst_aux {d : ℕ} (hd : 1 ≤ d) : 1 ≤ hardCoreConst d := by
  have heq : hardCoreConst d = gridInfConst d := hardCoreConst_eq_iInf_grid hd
  rw [heq]; exact one_le_gridInfConst d

/-- Lower grid envelope `κ_d ^ (n^d) ≤ b_d(n)` for `d, n ≥ 1`. -/
theorem hardCoreConst_pow_le_indepCountGrid {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    hardCoreConst d ^ (n ^ d) ≤ (indepCountGrid d n : ℝ) := by
  have hnd_pos : (0 : ℝ) < (n : ℝ) ^ d := by positivity
  exact (pow_le_pow_left₀ (zero_le_one.trans (one_le_hardCoreConst_aux hd))
    ((hardCoreConst_eq_iInf_grid hd).trans_le (gridInfConst_le_gridRoot hn)) _).trans_eq <| by
      dsimp only [gridRoot]; rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
        Nat.cast_pow, one_div, inv_mul_cancel₀ hnd_pos.ne', Real.rpow_one]

/-- Upper grid envelope `b_d(n) ≤ κ_d ^ ((n + 1)^d)` for `d, n ≥ 1`. -/
theorem indepCountGrid_le_hardCoreConst_pow_succ {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    (indepCountGrid d n : ℝ) ≤ hardCoreConst d ^ ((n + 1) ^ d) := by
  let N (k : ℕ) : ℕ := k * (n + 1) - 1
  have hN_tendsto : Tendsto N atTop atTop := tendsto_atTop_mono (f := id) (fun k ↦ by
    rcases k with _ | k <;> [simp [N];
      (dsimp only [N, id]; have := Nat.mul_le_mul_left (k + 1) (by omega : 2 ≤ n + 1); omega)])
    tendsto_id
  have hrat : Tendsto (fun k : ℕ ↦ ((N k : ℝ) / (k : ℝ)) ^ d) atTop (𝓝 (((n + 1 : ℝ)) ^ d)) := by
    have hsub : Tendsto (fun k : ℕ ↦ (n + 1 : ℝ) - 1 / (k : ℝ)) atTop (𝓝 ((n + 1 : ℝ) - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at hsub; refine (hsub.congr' ?_).pow d
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    dsimp only [N]; rw [Nat.cast_sub (Nat.mul_pos hk (by omega)), Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, sub_div, mul_div_cancel_left₀ _ hk_ne]
  have hκ_pos : 0 < hardCoreConst d := zero_lt_one.trans_le (one_le_hardCoreConst_aux hd)
  have hlim := ((tendsto_gridRoot_hardCoreConst hd).comp hN_tendsto).rpow hrat (Or.inl hκ_pos.ne')
  rw [show (hardCoreConst d) ^ (((n + 1 : ℝ)) ^ d) = hardCoreConst d ^ ((n + 1) ^ d) by
    rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_pow, Real.rpow_natCast]] at hlim
  refine ge_of_tendsto hlim ?_; filter_upwards [eventually_ge_atTop 1] with k hk
  have hkd_pos : (0 : ℝ) < (k : ℝ) ^ d := by positivity
  have hNk_pos : 1 ≤ N k :=
    Nat.le_sub_one_of_lt (le_trans (by decide : 2 ≤ 1 * 2) (Nat.mul_le_mul hk (by omega)))
  have hNd_pos : (0 : ℝ) < (N k : ℝ) ^ d := by positivity
  calc (indepCountGrid d n : ℝ)
      = (((indepCountGrid d n ^ (k ^ d) : ℕ) : ℝ)) ^ (1 / ((k : ℝ) ^ d)) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
          Nat.cast_pow, one_div, mul_inv_cancel₀ hkd_pos.ne', Real.rpow_one]
    _ ≤ (indepCountGrid d (N k) : ℝ) ^ (1 / ((k : ℝ) ^ d)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _)
          (by exact_mod_cast indepCountGrid_pow_le_buffer (d := d) hk hn) (by positivity)
    _ = (gridRoot d (N k)) ^ (((N k : ℝ) / (k : ℝ)) ^ d) := by
        dsimp only [gridRoot]; rw [← Real.rpow_mul (Nat.cast_nonneg _), div_pow]
        congr 1; field_simp [hNd_pos.ne', hkd_pos.ne']

/-- Lower torus envelope `κ_d ^ (n^d) * 2 ^ (-d n^{d-1}) ≤ a_d(n)` for `d, n ≥ 1`. -/
theorem hardCoreConst_pow_mul_two_zpow_le_indepCountTorus {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    hardCoreConst d ^ (n ^ d) * (2 : ℝ) ^ (-(d * n ^ (d - 1) : ℤ)) ≤
      (indepCountTorus d n : ℝ) := by
  have hdel : (indepCountGrid d n : ℝ) ≤ (2 : ℝ) ^ (d * n ^ (d - 1)) * (indepCountTorus d n : ℝ) :=
    by exact_mod_cast indepCountGrid_le_two_pow_mul_indepCountTorus hd hn
  rw [_root_.zpow_neg, ← Nat.cast_pow, ← Nat.cast_mul, zpow_natCast]
  have hne : (2 : ℝ) ^ (d * n ^ (d - 1)) ≠ 0 := by positivity
  exact (mul_le_mul_of_nonneg_right ((hardCoreConst_pow_le_indepCountGrid hd hn).trans hdel)
    (by positivity)).trans_eq (by field_simp [hne])

/-- Upper torus envelope `a_d(n) ≤ κ_d ^ ((n + 1)^d)` for `d, n ≥ 1`. -/
theorem indepCountTorus_le_hardCoreConst_pow_succ {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    (indepCountTorus d n : ℝ) ≤ hardCoreConst d ^ ((n + 1) ^ d) :=
  (Nat.cast_le.mpr (indepCountTorus_le_indepCountGrid hd hn)).trans
    (indepCountGrid_le_hardCoreConst_pow_succ hd hn)

/-- Effective logarithmic convergence rate `|(1 / n^d) log a_d(n) - log κ_d| ≤ d log 2 / n`. -/
theorem abs_div_log_indepCountTorus_sub_log_hardCoreConst_le {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    |(1 / ((n : ℝ) ^ d)) * Real.log (indepCountTorus d n) - Real.log (hardCoreConst d)| ≤
      (d : ℝ) * Real.log 2 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hnd_pos : (0 : ℝ) < (n : ℝ) ^ d := by positivity
  have hκ_pos : 0 < hardCoreConst d := zero_lt_one.trans_le (one_le_hardCoreConst_aux hd)
  have ha_pos : (0 : ℝ) < indepCountTorus d n := by exact_mod_cast indepCountTorus_pos hn
  have hb_pos : (0 : ℝ) < indepCountGrid d n := by exact_mod_cast indepCountGrid_pos d n
  have hnd_eq : (n : ℝ) ^ d = (n : ℝ) * (n : ℝ) ^ (d - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hd]
  have hnd1_ne : (n : ℝ) ^ (d - 1) ≠ 0 := by positivity
  have hgrid_low : Real.log (hardCoreConst d) ≤
      (1 / ((n : ℝ) ^ d)) * Real.log (indepCountGrid d n) := by
    have hlog := Real.log_le_log (pow_pos hκ_pos _) (hardCoreConst_pow_le_indepCountGrid hd hn)
    rw [Real.log_pow, Nat.cast_pow] at hlog; rwa [one_div, le_inv_mul_iff₀ hnd_pos]
  have hgrid_high : (1 / ((n : ℝ) ^ d)) * Real.log (indepCountGrid d n) ≤
      Real.log (hardCoreConst d) + (d : ℝ) * Real.log 2 / (n : ℝ) := by
    have hkn_tendsto : Tendsto (fun k : ℕ ↦ k * n) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ Nat.le_mul_of_pos_right k hn) tendsto_id
    refine ge_of_tendsto ((((tendsto_torusRoot_hardCoreConst hd).comp hkn_tendsto).log
      hκ_pos.ne').add tendsto_const_nhds) ?_; filter_upwards [eventually_ge_atTop 1] with k hk
    have hkd_pos : (0 : ℝ) < (k : ℝ) ^ d := by positivity
    have htile : ((indepCountGrid d n : ℝ) ^ (k ^ d)) ≤
        (2 : ℝ) ^ (d * k ^ d * n ^ (d - 1)) * (indepCountTorus d (k * n) : ℝ) := by
      exact_mod_cast grid_tiling_edge_bound hd hk hn
    have hakn_pos : (0 : ℝ) < indepCountTorus d (k * n) := by
      exact_mod_cast indepCountTorus_pos (Nat.mul_pos hk hn)
    have hlog_tile := Real.log_le_log (pow_pos hb_pos _) htile
    rw [Real.log_pow, Real.log_mul (by positivity) hakn_pos.ne', Real.log_pow,
      Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow] at hlog_tile
    have hdiv := div_le_div_of_nonneg_right hlog_tile (mul_pos hkd_pos hnd_pos).le
    rw [add_div, show (k : ℝ) ^ d * Real.log (indepCountGrid d n) / ((k : ℝ) ^ d * (n : ℝ) ^ d) =
          (1 / ((n : ℝ) ^ d)) * Real.log (indepCountGrid d n) by
            field_simp [hkd_pos.ne', hnd_pos.ne'],
        show ((d : ℝ) * (k : ℝ) ^ d * (n : ℝ) ^ (d - 1) * Real.log 2) /
          ((k : ℝ) ^ d * (n : ℝ) ^ d) = (d : ℝ) * Real.log 2 / (n : ℝ) by
            rw [hnd_eq]; field_simp [hkd_pos.ne', hn_pos.ne', hnd1_ne],
        show Real.log (indepCountTorus d (k * n)) / ((k : ℝ) ^ d * (n : ℝ) ^ d) =
          Real.log (torusRoot d (k * n)) by
            rw [torusRoot_def, Real.log_rpow hakn_pos, Nat.cast_mul, mul_pow]; ring,
        add_comm] at hdiv; exact hdiv
  have htorus_le_grid : (1 / ((n : ℝ) ^ d)) * Real.log (indepCountTorus d n) ≤
      (1 / ((n : ℝ) ^ d)) * Real.log (indepCountGrid d n) :=
    mul_le_mul_of_nonneg_left
      (Real.log_le_log ha_pos (by exact_mod_cast indepCountTorus_le_indepCountGrid hd hn))
      (by positivity)
  have hgrid_le_torus : (1 / ((n : ℝ) ^ d)) * Real.log (indepCountGrid d n) ≤
      (1 / ((n : ℝ) ^ d)) * Real.log (indepCountTorus d n) + (d : ℝ) * Real.log 2 / (n : ℝ) := by
    have hlog := Real.log_le_log hb_pos (show (indepCountGrid d n : ℝ) ≤
      (2 : ℝ) ^ (d * n ^ (d - 1)) * (indepCountTorus d n : ℝ) by
        exact_mod_cast indepCountGrid_le_two_pow_mul_indepCountTorus hd hn)
    rw [Real.log_mul (by positivity) ha_pos.ne', Real.log_pow, Nat.cast_mul, Nat.cast_pow] at hlog
    have hdiv := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 1 / ((n : ℝ) ^ d) by positivity)
    have hsimp : (1 / ((n : ℝ) ^ d)) * ((d : ℝ) * (n : ℝ) ^ (d - 1) * Real.log 2) =
        (d : ℝ) * Real.log 2 / (n : ℝ) := by rw [hnd_eq]; field_simp [hn_pos.ne', hnd1_ne]
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### 3. One-Dimensional Golden Ratio Value and Elementary Parity Bounds -/

private theorem tendsto_two_mul_atTop : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
  tendsto_atTop_mono (f := id) (fun m ↦ by dsimp [id]; omega) tendsto_id

/-- In dimension `d = 1`, the hard-core entropy constant equals the golden ratio `φ`. -/
theorem hardCoreConst_one_eq_goldenRatio : hardCoreConst 1 = Real.goldenRatio := by
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hψ_sq_lt_one : Real.goldenConj ^ 2 < 1 := by
    have hneg := Real.goldenConj_neg
    have h5 : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hgt : -1 < Real.goldenConj := by rw [Real.goldenConj]; linarith
    nlinarith
  have hupper_lim : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (1 / (2 * (m : ℝ))) * Real.goldenRatio)
      atTop (𝓝 ((2 : ℝ) ^ (0 : ℝ) * Real.goldenRatio)) :=
    (tendsto_const_nhds.rpow (tendsto_const_nhds.div_atTop
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop))
      (Or.inl (by norm_num))).mul tendsto_const_nhds
  rw [Real.rpow_zero, one_mul] at hupper_lim
  refine tendsto_nhds_unique
    ((tendsto_torusRoot_hardCoreConst (le_refl 1)).comp tendsto_two_mul_atTop)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_)
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hψ_nn : 0 ≤ Real.goldenConj ^ (2 * m) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
    have hval : (indepCountTorus 1 (2 * m) : ℝ) =
        Real.goldenRatio ^ (2 * m) + Real.goldenConj ^ (2 * m) := by
      rw [indepCountTorus_one_eq_lucas (by omega), lucas_eq_goldenRatio_pow_add_goldenConj_pow]
    have hm_ne : (2 * (m : ℝ)) ≠ 0 := by positivity
    rw [Function.comp_apply, torusRoot_def, pow_one]
    exact (show Real.goldenRatio = (Real.goldenRatio ^ (2 * m)) ^ (1 / ((2 * m : ℕ) : ℝ)) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hφ_pos.le, Nat.cast_mul, Nat.cast_ofNat,
        one_div, mul_inv_cancel₀ hm_ne, Real.rpow_one]).trans_le
      (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity))
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hψ_le_one : Real.goldenConj ^ (2 * m) ≤ 1 := by
      rw [pow_mul]; exact pow_le_one₀ (sq_nonneg _) hψ_sq_lt_one.le
    have hone_le_φ : 1 ≤ Real.goldenRatio ^ (2 * m) := one_le_pow₀ Real.one_lt_goldenRatio.le
    have hval : (indepCountTorus 1 (2 * m) : ℝ) =
        Real.goldenRatio ^ (2 * m) + Real.goldenConj ^ (2 * m) := by
      rw [indepCountTorus_one_eq_lucas (by omega), lucas_eq_goldenRatio_pow_add_goldenConj_pow]
    have hm_ne : (2 * (m : ℝ)) ≠ 0 := by positivity
    rw [Function.comp_apply, torusRoot_def, pow_one]
    exact (Real.rpow_le_rpow (Nat.cast_nonneg _) (show (indepCountTorus 1 (2 * m) : ℝ) ≤
      2 * Real.goldenRatio ^ (2 * m) by linarith) (by positivity)).trans_eq (by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul hφ_pos.le, Nat.cast_mul, Nat.cast_ofNat, mul_one_div, div_self hm_ne,
          Real.rpow_one])

private theorem cast_even_pow_div_two {d m : ℕ} (hd : 1 ≤ d) :
    (((2 * m) ^ d / 2 : ℕ) : ℝ) = ((2 * m : ℕ) : ℝ) ^ d / 2 := by
  obtain ⟨q, hq⟩ : 2 ∣ (2 * m) ^ d := by
    rw [← Nat.sub_add_cancel hd, pow_succ']; exact dvd_mul_of_dvd_left (dvd_mul_right 2 m) _
  rw [hq, Nat.mul_div_cancel_left q (by decide),
    show (((2 * m : ℕ) : ℝ) ^ d) = 2 * (q : ℝ) by exact_mod_cast hq]; ring

/-- Elementary parity lower bound `√2 ≤ κ_d` for all `d ≥ 1`. -/
theorem sqrt_two_le_hardCoreConst {d : ℕ} (hd : 1 ≤ d) : Real.sqrt 2 ≤ hardCoreConst d := by
  refine ge_of_tendsto ((tendsto_torusRoot_hardCoreConst hd).comp tendsto_two_mul_atTop) ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hnd_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) ^ d := by positivity
  rw [Function.comp_apply, torusRoot_def]
  exact (show Real.sqrt 2 = (((2 ^ ((2 * m) ^ d / 2) : ℕ) : ℝ)) ^ (1 / (((2 * m : ℕ) : ℝ) ^ d)) by
    rw [Real.sqrt_eq_rpow, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), cast_even_pow_div_two hd]
    congr 1; field_simp [hnd_pos.ne']).trans_le (Real.rpow_le_rpow (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (two_pow_le_indepCountTorus_of_even hd (by omega) (even_two_mul m)))
      (by positivity))

/-- Elementary edge-matching upper bound `κ_d ≤ √3` for all `d ≥ 1`. -/
theorem hardCoreConst_le_sqrt_three {d : ℕ} (hd : 1 ≤ d) : hardCoreConst d ≤ Real.sqrt 3 := by
  refine le_of_tendsto ((tendsto_torusRoot_hardCoreConst hd).comp tendsto_two_mul_atTop) ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hnd_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) ^ d := by positivity
  rw [Function.comp_apply, torusRoot_def]
  exact (Real.rpow_le_rpow (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (indepCountTorus_le_three_pow_of_even hd (by omega) (even_two_mul m)))
    (by positivity)).trans_eq (by
      rw [Real.sqrt_eq_rpow, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num), cast_even_pow_div_two hd]; congr 1; field_simp [hnd_pos.ne'])

/-- Every hard-core entropy constant `κ_d` (`d ≥ 1`) is strictly greater than `1`. -/
theorem one_lt_hardCoreConst {d : ℕ} (hd : 1 ≤ d) : 1 < hardCoreConst d :=
  ((Real.lt_sqrt (by norm_num)).mpr (by norm_num)).trans_le (sqrt_two_le_hardCoreConst hd)

/-- Every hard-core entropy constant `κ_d` (`d ≥ 1`) is strictly positive. -/
theorem hardCoreConst_pos {d : ℕ} (hd : 1 ≤ d) : 0 < hardCoreConst d :=
  zero_lt_one.trans (one_lt_hardCoreConst hd)

/-- Every hard-core entropy constant `κ_d` (`d ≥ 1`) is at most `2`. -/
theorem hardCoreConst_le_two {d : ℕ} (hd : 1 ≤ d) : hardCoreConst d ≤ 2 :=
  (hardCoreConst_le_sqrt_three hd).trans (Real.sqrt_le_iff.mpr (by norm_num))

/-- For `d ≥ 1`, `n ∈ E_d` if and only if `1 ≤ n` and `γ_n = κ_d`. -/
theorem mem_exceptionalSet_iff_torusRoot_eq {d n : ℕ} (hd : 1 ≤ d) :
    n ∈ exceptionalSet d ↔ 1 ≤ n ∧ torusRoot d n = hardCoreConst d :=
  mem_exceptionalSet_iff_torusRoot_eq_of_nonneg (hardCoreConst_pos hd).le

/-! ### 4. Dimensional Monotonicity, Conflict-Graph / Kahn–Zhao Bounds, and `d → ∞` Limit -/

/-- Layer-slicing upper bound `a_{d+1}(n) ≤ a_d(n)^n` for `n ≥ 1`. -/
theorem indepCountTorus_succ_le_pow {d n : ℕ} (hn : 1 ≤ n) :
    indepCountTorus (d + 1) n ≤ indepCountTorus d n ^ n := by
  have : NeZero n := ⟨by omega⟩
  rw [indepCountTorus_eq_card_indepSets, indepCountTorus_eq_card_indepSets]
  simpa [ZMod.card] using card_indepSets_le_pow_of_block
    (G := torusGraph (d + 1) n) (H := torusGraph d n)
    (fun (z : ZMod n) (x : Fin d → ZMod n) ↦ Fin.snoc x z)
    (fun z x y hxy ↦ by simpa [Fin.init_snoc] using congr_arg Fin.init hxy)
    (fun z x y hadj ↦ by
      have hne_snoc : Fin.snoc (α := fun _ ↦ ZMod n) x z ≠
          Fin.snoc (α := fun _ ↦ ZMod n) y z := fun h ↦
        hadj.ne (by simpa [Fin.init_snoc] using congr_arg Fin.init h)
      rcases torusGraph_adj_iff.mp hadj with ⟨_, i, hs | hs⟩
      · refine torusGraph_adj_iff.mpr ⟨hne_snoc, i.castSucc, Or.inl (funext fun j ↦ ?_)⟩
        refine Fin.lastCases (by simp) (fun k ↦ ?_) j
        simpa [Fin.snoc_castSucc, Pi.single_apply, Fin.castSucc_inj] using congr_fun hs k
      · refine torusGraph_adj_iff.mpr ⟨hne_snoc, i.castSucc, Or.inr (funext fun j ↦ ?_)⟩
        refine Fin.lastCases (by simp) (fun k ↦ ?_) j
        simpa [Fin.snoc_castSucc, Pi.single_apply, Fin.castSucc_inj] using congr_fun hs k)
    (fun u ↦ ⟨u (Fin.last d), Fin.init u, Fin.snoc_init_self u⟩)

/-- Dimensional monotonicity `κ_{d+1} ≤ κ_d` for every `d ≥ 1`. -/
theorem hardCoreConst_succ_le {d : ℕ} (hd : 1 ≤ d) : hardCoreConst (d + 1) ≤ hardCoreConst d := by
  refine le_of_tendsto_of_tendsto (tendsto_torusRoot_hardCoreConst (Nat.le_add_left 1 d))
    (tendsto_torusRoot_hardCoreConst hd) ?_; filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hnd_pos : (0 : ℝ) < (n : ℝ) ^ d := by positivity
  rw [torusRoot_def, torusRoot_def]
  exact (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (indepCountTorus_succ_le_pow hn))
    (by positivity)).trans_eq (by
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), pow_succ']
      congr 1; field_simp [hn_pos.ne', hnd_pos.ne'])

/-- Antitonicity of `d ↦ κ_d` on `{d : ℕ | 1 ≤ d}`. -/
theorem hardCoreConst_anti : AntitoneOn hardCoreConst (Set.Ici 1) := by
  intro a ha b hb hab
  clear hb
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k hak ih => exact (hardCoreConst_succ_le (ha.trans hak)).trans ih

/-- Strict positivity of the conflict-graph improvement factor over `√2` for `d ≥ 1`. -/
theorem sqrt_two_lt_conflictLowerBound {d : ℕ} (hd : 1 ≤ d) :
    Real.sqrt 2 <
      Real.sqrt 2 * (1 + (2 : ℝ) ^ (-(2 * d : ℤ))) ^ (1 / (2 * (2 * (d : ℝ) ^ 2 + 1))) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hpow : 1 < (1 + (2 : ℝ) ^ (-(2 * d : ℤ))) ^ (1 / (2 * (2 * (d : ℝ) ^ 2 + 1))) :=
    Real.one_lt_rpow (by linarith [show (0 : ℝ) < (2 : ℝ) ^ (-(2 * d : ℤ)) by positivity])
      (by positivity)
  nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]

private theorem exists_indep_subset_card_ge {V : Type*} (Γ : SimpleGraph V) (N : V → Finset V)
    (Δ : ℕ) (hcov : ∀ u v, Γ.Adj u v → v ∈ N u) (hdeg : ∀ u, (N u).card ≤ Δ) (O : Finset V) :
    ∃ U ⊆ O, Γ.IsIndepSet (U : Set V) ∧ O.card ≤ (Δ + 1) * U.card := by
  classical
  induction O using Finset.strongInduction with
  | H O ih =>
    rcases O.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · exact ⟨∅, Finset.Subset.refl _, by simp [SimpleGraph.IsIndepSet], by simp⟩
    · obtain ⟨U', hU'O', hU'_ind, hU'_card⟩ := ih (O \ insert u (N u))
        ((Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr ⟨u, hu, by simp⟩)
      have hu_not : u ∉ U' := fun h ↦ (Finset.mem_sdiff.mp (hU'O' h)).2 (Finset.mem_insert_self u _)
      refine ⟨insert u U', Finset.insert_subset hu (hU'O'.trans Finset.sdiff_subset),
        fun x hx y hy hne hadj ↦ ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_insert] at hx hy
        rcases hx with rfl | hxU <;> rcases hy with rfl | hyU
        · exact hne rfl
        · exact (Finset.mem_sdiff.mp (hU'O' hyU)).2 (Finset.mem_insert_of_mem (hcov x y hadj))
        · exact (Finset.mem_sdiff.mp (hU'O' hxU)).2 (Finset.mem_insert_of_mem (hcov y x hadj.symm))
        · exact hU'_ind hxU hyU hne hadj
      · exact ((Finset.card_le_card fun z hz ↦ if h : z ∈ insert u (N u) then
          Finset.mem_union_right _ h else Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, h⟩)
          ).trans (Finset.card_union_le _ _)).trans ((Nat.add_le_add hU'_card
            ((Finset.card_insert_le u _).trans (Nat.add_le_add_right (hdeg u) 1))).trans_eq
            (by rw [Finset.card_insert_of_notMem hu_not]; ring))

private theorem sum_powerset_pow_card {α : Type*} (U : Finset α) (c : ℝ) :
    ∑ S ∈ U.powerset, c ^ S.card = (1 + c) ^ U.card := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U' ha ih =>
    have himg : ∑ T ∈ U'.powerset.image (insert a), c ^ T.card =
        c * ∑ S ∈ U'.powerset, c ^ S.card := by
      rw [Finset.sum_image (fun S₁ h₁ S₂ h₂ hEq ↦ by
        have ha₁ : a ∉ S₁ := fun h ↦ ha (Finset.mem_powerset.mp h₁ h)
        have ha₂ : a ∉ S₂ := fun h ↦ ha (Finset.mem_powerset.mp h₂ h)
        simpa [ha₁, ha₂] using congr_arg (Finset.erase · a) hEq), Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [Finset.card_insert_of_notMem fun h ↦ ha (Finset.mem_powerset.mp hS h), pow_succ']
    rw [Finset.powerset_insert, Finset.sum_union (Finset.disjoint_left.mpr fun T hT₁ hT₂ ↦ by
      rcases Finset.mem_image.mp hT₂ with ⟨S, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hT₁ (Finset.mem_insert_self a S))),
      himg, ih, Finset.card_insert_of_notMem ha, pow_succ']
    ring

private theorem even_sum_val_add_single_aux {d n : ℕ} [NeZero n] (hn : 2 ≤ n) (heven : Even n)
    (x : Fin d → ZMod n) (i : Fin d) :
    Even (∑ j : Fin d, ((x + (Pi.single i 1 : Fin d → ZMod n)) j).val) ↔
      ¬ Even (∑ j : Fin d, (x j).val) := by
  classical
  let e : Fin d → ZMod n := Pi.single i 1
  have hmod : ((x i) + 1).val % 2 = ((x i).val + 1) % 2 := by
    rw [ZMod.val_add, ZMod.val_one'' (by omega), Nat.mod_mod_of_dvd _ heven.two_dvd]
  have herase : ∑ j ∈ Finset.univ.erase i, ((x + e) j).val =
      ∑ j ∈ Finset.univ.erase i, (x j).val :=
    Finset.sum_congr rfl fun j hj ↦ by simp [e, Finset.ne_of_mem_erase hj]
  have hsum : (∑ j : Fin d, ((x + e) j).val) % 2 = ((∑ j : Fin d, (x j).val) + 1) % 2 := by
    rw [← Finset.sum_erase_add Finset.univ (fun j : Fin d ↦ ((x + e) j).val) (Finset.mem_univ i),
      ← Finset.sum_erase_add Finset.univ (fun j : Fin d ↦ (x j).val) (Finset.mem_univ i),
      herase, Pi.add_apply, show e i = 1 from Pi.single_eq_same i 1]
    omega
  rw [Nat.even_iff, Nat.even_iff]
  change (∑ j : Fin d, ((x + e) j).val) % 2 = 0 ↔ ¬ (∑ j : Fin d, (x j).val) % 2 = 0; omega

/-- Conflict-graph lower bound `√2 * (1 + 2^{-2d}) ^ (1 / [2(2d^2 + 1)]) ≤ κ_d` for `d ≥ 1`. -/
theorem conflictLowerBound_le_hardCoreConst {d : ℕ} (hd : 1 ≤ d) :
    Real.sqrt 2 * (1 + (2 : ℝ) ^ (-(2 * d : ℤ))) ^ (1 / (2 * (2 * (d : ℝ) ^ 2 + 1))) ≤
      hardCoreConst d := by
  classical
  refine ge_of_tendsto ((tendsto_torusRoot_hardCoreConst hd).comp tendsto_two_mul_atTop) ?_
  filter_upwards [eventually_ge_atTop 3] with m hm
  let n := 2 * m; have hn6 : 6 ≤ n := by dsimp [n]; omega
  have heven : Even n := even_two_mul m; have : NeZero n := ⟨by omega⟩
  let P (x : Fin d → ZMod n) : Prop := Even (∑ j : Fin d, (x j).val)
  let E := Finset.univ.filter P; let O := Finset.univ.filter (¬ P ·)
  let e₀ : Fin d → ZMod n := Pi.single ⟨0, hd⟩ 1
  have hflip (x) : P (x + e₀) ↔ ¬ P x := even_sum_val_add_single_aux (by omega) heven x ⟨0, hd⟩
  have hOE_map : O = E.map ⟨(· + e₀), add_left_injective e₀⟩ := by
    ext y; simp only [O, E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun hy ↦ ⟨y - e₀, by have hf := hflip (y - e₀); rw [sub_add_cancel] at hf; tauto,
      sub_add_cancel y e₀⟩, fun ⟨x, hx, hxy⟩ h ↦ by subst hxy; exact (hflip x).mp h hx⟩
  have hEO_card : E.card = n ^ d / 2 ∧ O.card = n ^ d / 2 := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset _)) P
    have hcard_eq : O.card = E.card := by rw [hOE_map, Finset.card_map]
    have huniv : (Finset.univ : Finset (Fin d → ZMod n)).card = n ^ d := by simp [ZMod.card]
    change E.card + O.card = _ at hsum; omega
  have hadj_flip {x y : Fin d → ZMod n} (hadj : (torusGraph d n).Adj x y) : P x ↔ ¬ P y := by
    rcases torusGraph_adj_iff.mp hadj with ⟨_, i, hsub | hsub⟩
    · rw [eq_add_of_sub_eq' hsub]; exact even_sum_val_add_single_aux (by omega) heven y i
    · have hyx : y = x + Pi.single i 1 := by linear_combination -hsub
      have hf := even_sum_val_add_single_aux (by omega) heven x i; dsimp [P]; rw [hyx, hf]; tauto
  have hreg := isRegularOfDegree_torusGraph_of_three_le (d := d) (n := n) (by omega)
  let NT (u : Fin d → ZMod n) := Finset.univ.filter ((torusGraph d n).Adj u)
  have hNT_sub (u) (hu : u ∈ O) : NT u ⊆ E := fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ w,
    by have := hadj_flip (Finset.mem_filter.mp hw).2; have := (Finset.mem_filter.mp hu).2; tauto⟩
  have hNT_card (u) : (NT u).card = 2 * d := by
    rw [show NT u = (torusGraph d n).neighborFinset u by ext w; simp [NT, mem_neighborFinset],
      SimpleGraph.card_neighborFinset_eq_degree, hreg u]
  let Γ : SimpleGraph (Fin d → ZMod n) :=
    { Adj := fun u v ↦ u ≠ v ∧ ¬ Disjoint (NT u) (NT v)
      symm := ⟨fun _ _ ⟨hne, hnd⟩ ↦ ⟨hne.symm, fun hd ↦ hnd hd.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  let step : Fin d × Fin d × Bool → (Fin d → ZMod n) := fun ⟨i, j, b⟩ ↦
    if i = j then if b then Pi.single i 1 + Pi.single i 1 else -Pi.single i 1 - Pi.single i 1
    else if i < j then Pi.single i 1 + (if b then Pi.single j 1 else -Pi.single j 1)
    else -Pi.single j 1 + (if b then Pi.single i 1 else -Pi.single i 1)
  let NΓ (u : Fin d → ZMod n) := Finset.univ.image fun p : Fin d × Fin d × Bool ↦ u + step p
  have hadj_step {x y : Fin d → ZMod n} (hadj : (torusGraph d n).Adj x y) :
      ∃ (i : Fin d) (s : Bool), y = x + if s then Pi.single i 1 else -Pi.single i 1 := by
    rcases torusGraph_adj_iff.mp hadj with ⟨_, i, h | h⟩ <;>
      [exact ⟨i, false, by simp; linear_combination -h⟩;
       exact ⟨i, true, by simp; linear_combination -h⟩]
  have hNΓ_cov (u v) (hadj : Γ.Adj u v) : v ∈ NΓ u := by
    rcases hadj with ⟨hne, hnd⟩; obtain ⟨w, hwu, hwv⟩ := Finset.not_disjoint_iff.mp hnd
    obtain ⟨p, sp, rfl⟩ := hadj_step (Finset.mem_filter.mp hwu).2
    obtain ⟨q, sq, hvw⟩ := hadj_step ((Finset.mem_filter.mp hwv).2).symm
    subst hvw; refine Finset.mem_image.mpr ?_
    by_cases hpq : p = q
    · subst hpq; cases sp <;> cases sq
      · exact ⟨(p, p, false), Finset.mem_univ _, by simp [step]; abel⟩
      · exact False.elim (hne (by simp))
      · exact False.elim (hne (by simp))
      · exact ⟨(p, p, true), Finset.mem_univ _, by simp [step]; abel⟩
    · by_cases hlt : p < q
      · cases sp
        · exact ⟨(q, p, sq), Finset.mem_univ _, by simp [step, Ne.symm hpq, asymm hlt]; abel⟩
        · exact ⟨(p, q, sq), Finset.mem_univ _, by simp [step, hpq, hlt]; abel⟩
      · have hgt : q < p := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hpq)
        cases sq
        · exact ⟨(p, q, sp), Finset.mem_univ _, by simp [step, hpq, hlt]; abel⟩
        · exact ⟨(q, p, sp), Finset.mem_univ _, by simp [step, Ne.symm hpq, hgt]; abel⟩
  obtain ⟨U, hUO, hU_ind, hU_card⟩ := exists_indep_subset_card_ge Γ NΓ (2 * d ^ 2) hNΓ_cov
    (fun u ↦ Finset.card_image_le.trans_eq (by simp; ring)) O
  let NS (S : Finset (Fin d → ZMod n)) := S.biUnion NT
  have hNS_sub {S} (hSU : S ⊆ U) : NS S ⊆ E :=
    Finset.biUnion_subset.mpr fun u hu ↦ hNT_sub u (hUO (hSU hu))
  have hNS_card {S} (hSU : S ⊆ U) : (NS S).card = 2 * d * S.card := by
    rw [Finset.card_biUnion (fun u hu v hv huv ↦ by
      by_contra hnd; exact hU_ind (hSU hu) (hSU hv) huv ⟨huv, hnd⟩),
      Finset.sum_congr rfl fun u _ ↦ hNT_card u, Finset.sum_const, smul_eq_mul, mul_comm]
  let pairs := U.powerset.sigma fun S ↦ (E \ NS S).powerset
  have hpairs_le : pairs.card ≤ indepCountTorus d n := by
    rw [indepCountTorus_eq_card_indepSets]
    refine Finset.card_le_card_of_injOn (fun p ↦ p.1 ∪ p.2) (fun p hp ↦ ?_)
      (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_)
    · rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_powerset, Finset.mem_powerset] at hp
      rw [Finset.mem_coe, SimpleGraph.mem_indepSets_iff]
      intro x hx y hy _ hadj; rw [Finset.mem_coe, Finset.mem_union] at hx hy
      rcases hx with hx1 | hx2 <;> rcases hy with hy1 | hy2
      · have := (Finset.mem_filter.mp (hUO (hp.1 hx1))).2
        have := (Finset.mem_filter.mp (hUO (hp.1 hy1))).2; exact absurd (hadj_flip hadj) (by tauto)
      · exact (Finset.mem_sdiff.mp (hp.2 hy2)).2
          (Finset.mem_biUnion.mpr ⟨x, hx1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩)
      · exact (Finset.mem_sdiff.mp (hp.2 hx2)).2
          (Finset.mem_biUnion.mpr ⟨y, hy1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩⟩)
      · have := (Finset.mem_filter.mp (Finset.sdiff_subset (hp.2 hx2))).2
        have := (Finset.mem_filter.mp (Finset.sdiff_subset (hp.2 hy2))).2
        exact absurd (hadj_flip hadj) (by tauto)
    · rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_powerset, Finset.mem_powerset] at hp₁ hp₂
      have hdisj : Disjoint O E := Finset.disjoint_filter.mpr fun _ _ hO hE ↦ hO hE
      have hinter {A B C : Finset (Fin d → ZMod n)} (hA : A ⊆ C) (hBC : Disjoint B C) :
          (A ∪ B) ∩ C = A := by rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hA,
        Finset.disjoint_iff_inter_eq_empty.mp hBC, Finset.union_empty]
      have h1 : p₁.1 = p₂.1 := by
        simpa [hinter (hp₁.1.trans hUO) (Disjoint.mono_left (hp₁.2.trans Finset.sdiff_subset)
            hdisj.symm), hinter (hp₂.1.trans hUO) (Disjoint.mono_left
            (hp₂.2.trans Finset.sdiff_subset) hdisj.symm)] using congr_arg (· ∩ O) hEq
      have h2 : p₁.2 = p₂.2 := by
        have hEq' : p₁.2 ∪ p₁.1 = p₂.2 ∪ p₂.1 := by simpa [Finset.union_comm] using hEq
        simpa [hinter (hp₁.2.trans Finset.sdiff_subset) (Disjoint.mono_left (hp₁.1.trans hUO)
            hdisj), hinter (hp₂.2.trans Finset.sdiff_subset) (Disjoint.mono_left (hp₂.1.trans hUO)
            hdisj)] using congr_arg (· ∩ E) hEq'
      cases p₁; cases p₂; dsimp only at h1 h2; subst h1 h2; rfl
  have hpairs_real : (2 : ℝ) ^ (n ^ d / 2) *
      (1 + (2 : ℝ) ^ (-(2 * d : ℤ))) ^ U.card ≤ (indepCountTorus d n : ℝ) := by
    refine le_trans ?_ (Nat.cast_le.mpr hpairs_le); rw [Finset.card_sigma, Nat.cast_sum]
    have hterm (S) (hS : S ∈ U.powerset) : (((E \ NS S).powerset.card : ℕ) : ℝ) =
        (2 : ℝ) ^ (n ^ d / 2) * ((2 : ℝ) ^ (-(2 * d : ℤ))) ^ S.card := by
      have hSU := Finset.mem_powerset.mp hS
      have hle_E : 2 * d * S.card ≤ n ^ d / 2 :=
        hEO_card.1 ▸ hNS_card hSU ▸ Finset.card_le_card (hNS_sub hSU)
      rw [Finset.card_powerset, Finset.card_sdiff_of_subset (hNS_sub hSU), hEO_card.1,
        hNS_card hSU, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ),
        Nat.cast_sub hle_E, ← Real.rpow_natCast (2 : ℝ) (n ^ d / 2), ← Real.rpow_intCast (2 : ℝ),
        ← Real.rpow_natCast _ S.card, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add (by norm_num)]
      congr 1; push_cast; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_powerset_pow_card]
  have hnd_pos : (0 : ℝ) < (n : ℝ) ^ d := by positivity
  have hhalf : ((n ^ d / 2 : ℕ) : ℝ) = (n : ℝ) ^ d / 2 := cast_even_pow_div_two hd
  have hU_ge : (n : ℝ) ^ d / (2 * (2 * (d : ℝ) ^ 2 + 1)) ≤ (U.card : ℝ) := by
    have h1 : ((n ^ d / 2 : ℕ) : ℝ) ≤ ((2 * d ^ 2 + 1 : ℕ) : ℝ) * (U.card : ℝ) := by
      exact_mod_cast (hEO_card.2 ▸ hU_card)
    rw [hhalf] at h1; push_cast at h1; rw [div_le_iff₀ (by positivity)]; linarith
  have hbase_ge : 1 ≤ 1 + (2 : ℝ) ^ (-(2 * d : ℤ)) := by
    linarith [show (0 : ℝ) < (2 : ℝ) ^ (-(2 * d : ℤ)) by positivity]
  calc Real.sqrt 2 * (1 + (2 : ℝ) ^ (-(2 * d : ℤ))) ^ (1 / (2 * (2 * (d : ℝ) ^ 2 + 1)))
      = ((2 : ℝ) ^ (n ^ d / 2)) ^ (1 / ((n : ℝ) ^ d)) * ((1 + (2 : ℝ) ^ (-(2 * d : ℤ))) ^
          ((n : ℝ) ^ d / (2 * (2 * (d : ℝ) ^ 2 + 1)))) ^ (1 / ((n : ℝ) ^ d)) := by
        congr 1
        · rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), hhalf]
          congr 1; field_simp [hnd_pos.ne']
        · rw [← Real.rpow_mul (by positivity)]; congr 1; field_simp [hnd_pos.ne']
    _ ≤ ((2 : ℝ) ^ (n ^ d / 2) * (1 + (2 : ℝ) ^ (-(2 * d : ℤ))) ^ U.card) ^
          (1 / ((n : ℝ) ^ d)) := by
        rw [Real.mul_rpow (by positivity) (by positivity)]; gcongr
        rw [← Real.rpow_natCast _ U.card]; exact Real.rpow_le_rpow_of_exponent_le hbase_ge hU_ge
    _ ≤ (torusRoot d ∘ fun m ↦ 2 * m) m := by
        rw [Function.comp_apply, torusRoot_def]
        exact Real.rpow_le_rpow (by positivity) hpairs_real (by positivity)

/-- Kahn–Zhao regular upper bound `κ_d ≤ (2^{2d + 1} - 1) ^ (1 / (4d))` for `d ≥ 1`. -/
theorem hardCoreConst_le_kahn_zhao {d : ℕ} (hd : 1 ≤ d) :
    hardCoreConst d ≤ ((2 ^ (2 * d + 1) - 1 : ℕ) : ℝ) ^ (1 / (4 * (d : ℝ))) := by
  refine le_of_tendsto (tendsto_torusRoot_hardCoreConst hd) ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have : NeZero n := ⟨by omega⟩
  have hkz := (isRegularOfDegree_torusGraph_of_three_le (d := d) (n := n) hn).card_indepSets_le_rpow
    (by omega)
  rw [← indepCountTorus_eq_card_indepSets,
    show (Fintype.card (Fin d → ZMod n) : ℝ) = (n : ℝ) ^ d by simp [ZMod.card]] at hkz
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  have hnd_pos : (0 : ℝ) < (n : ℝ) ^ d := by positivity
  rw [torusRoot_def]
  exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hkz (by positivity)).trans_eq (by
    rw [← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_mul, Nat.cast_ofNat]
    congr 1; field_simp [hd_ne, hnd_pos.ne']; ring)

/-- Nonnegativity `0 ≤ κ_d - √2` for `d ≥ 1`. -/
theorem hardCoreConst_sub_sqrt_two_nonneg {d : ℕ} (hd : 1 ≤ d) :
    0 ≤ hardCoreConst d - Real.sqrt 2 := sub_nonneg.mpr (sqrt_two_le_hardCoreConst hd)

/-- Explicit upper bound `κ_d - √2 < √2 * (e - 1) * log 2 / (4d)` for `d ≥ 1`. -/
theorem hardCoreConst_sub_sqrt_two_lt {d : ℕ} (hd : 1 ≤ d) :
    hardCoreConst d - Real.sqrt 2 <
      Real.sqrt 2 * (Real.exp 1 - 1) * Real.log 2 / (4 * (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hbase_lt : ((2 ^ (2 * d + 1) - 1 : ℕ) : ℝ) < (2 : ℝ) ^ (2 * d + 1) := by
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]; linarith
  have hlt1 : ((2 ^ (2 * d + 1) - 1 : ℕ) : ℝ) ^ (1 / (4 * (d : ℝ))) <
      Real.sqrt 2 * (2 : ℝ) ^ (1 / (4 * (d : ℝ))) :=
    (Real.rpow_lt_rpow (Nat.cast_nonneg _) hbase_lt (by positivity)).trans_eq (by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_one, show ((2 * (d : ℝ) + 1) * (1 / (4 * (d : ℝ)))) =
          (1 / 2 : ℝ) + 1 / (4 * (d : ℝ)) by field_simp [hd_pos.ne']; ring,
        Real.rpow_add (by norm_num), ← Real.sqrt_eq_rpow])
  let t : ℝ := Real.log 2 / (4 * (d : ℝ))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt_one : Real.log 2 < 1 := by
    simpa using Real.log_lt_log (by norm_num)
      (by simpa [one_add_one_eq_two] using Real.add_one_lt_exp one_ne_zero : (2 : ℝ) < Real.exp 1)
  have ht_pos : 0 ≤ t := by dsimp [t]; positivity
  have ht_le_one : t ≤ 1 := by
    dsimp [t]; rw [div_le_one (by positivity)]; linarith [show (1 : ℝ) ≤ d by exact_mod_cast hd]
  have hconv : (2 : ℝ) ^ (1 / (4 * (d : ℝ))) ≤ 1 + (Real.exp 1 - 1) * t := by
    rw [show (2 : ℝ) ^ (1 / (4 * (d : ℝ))) = Real.exp t by
      rw [Real.rpow_def_of_pos (by norm_num)]; dsimp [t]; ring_nf]
    have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
      (sub_nonneg.mpr ht_le_one) ht_pos (by ring)
    rw [Real.exp_zero] at hc; simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hc; linarith
  have hlt2 := ((hardCoreConst_le_kahn_zhao hd).trans_lt hlt1).trans_le
    (mul_le_mul_of_nonneg_left hconv (Real.sqrt_nonneg 2))
  dsimp only [t] at hlt2
  linarith [show Real.sqrt 2 * (1 + (Real.exp 1 - 1) * (Real.log 2 / (4 * (d : ℝ)))) =
    Real.sqrt 2 + Real.sqrt 2 * (Real.exp 1 - 1) * Real.log 2 / (4 * (d : ℝ)) by ring]

/-- Large-dimension limit `lim_{d → ∞} κ_d = √2`. -/
theorem tendsto_hardCoreConst_sqrt_two : Tendsto hardCoreConst atTop (𝓝 (Real.sqrt 2)) := by
  have hupper : Tendsto (fun d : ℕ ↦ Real.sqrt 2 +
      Real.sqrt 2 * (Real.exp 1 - 1) * Real.log 2 / (4 * (d : ℝ))) atTop (𝓝 (Real.sqrt 2 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4) tendsto_natCast_atTop_atTop))
  rw [add_zero] at hupper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with d hd using sqrt_two_le_hardCoreConst hd
  · filter_upwards [eventually_ge_atTop 1] with d hd; linarith [hardCoreConst_sub_sqrt_two_lt hd]

/-! ### 5. Symmetric Perron–Frobenius Theory and Strip Transfer-Matrix Asymptotics -/

/-- The real transfer matrix `M_d(n)` over `ℝ` is Hermitian (real symmetric). -/
theorem isHermitian_transferMatrix_real (d n : ℕ) [NeZero n] :
    ((transferMatrix d n).map (Int.castRingHom ℝ)).IsHermitian := by
  ext I J; simp [Matrix.conjTranspose_apply, transferMatrix_apply, disjoint_comm]

/-- The spectral radius `λ_d(n)` is attained as a real eigenvalue of `M_d(n)`. -/
theorem exists_eigenvalue_eq_transferSpectralRadius (d n : ℕ) [NeZero n] :
    ∃ I : (torusGraph (d - 1) n).indepSets,
      (isHermitian_transferMatrix_real d n).eigenvalues I = transferSpectralRadius d n := by
  have : Nonempty (torusGraph (d - 1) n).indepSets :=
    ⟨⟨∅, (torusGraph (d - 1) n).empty_mem_indepSets⟩⟩
  rw [transferSpectralRadius_eq_perronRoot]
  refine (isHermitian_transferMatrix_real d n).exists_eigenvalues_eq_perronRoot fun I J ↦ ?_
  simp only [Matrix.map_apply, Int.coe_castRingHom]
  exact_mod_cast transferMatrix_apply_nonneg d n I J

/-- Every eigenvalue of `M_d(n)` has absolute value at most `λ_d(n)`. -/
theorem abs_eigenvalue_le_transferSpectralRadius (d n : ℕ) [NeZero n]
    (I : (torusGraph (d - 1) n).indepSets) :
    |(isHermitian_transferMatrix_real d n).eigenvalues I| ≤ transferSpectralRadius d n := by
  rw [transferSpectralRadius_eq_perronRoot]
  exact (isHermitian_transferMatrix_real d n).abs_eigenvalues_le_perronRoot I

/-- For every `n ≥ 1`, the spectral radius `λ_d(n)` satisfies `1 ≤ λ_d(n)`. -/
theorem one_le_transferSpectralRadius {d n : ℕ} (hn : 1 ≤ n) :
    1 ≤ transferSpectralRadius d n := by
  classical
  have : NeZero n := ⟨by omega⟩; rw [transferSpectralRadius_eq_perronRoot]
  let x : (torusGraph (d - 1) n).indepSets → ℝ :=
    Pi.single ⟨∅, (torusGraph (d - 1) n).empty_mem_indepSets⟩ 1
  have hray :=
    (isHermitian_transferMatrix_real d n).dotProduct_mulVec_le_perronRoot_mul_dotProduct x
  have hxx : x ⬝ᵥ x = 1 := by simp [x]
  have hxAx : x ⬝ᵥ (((transferMatrix d n).map (Int.castRingHom ℝ)) *ᵥ x) = 1 := by
    simp [x, Matrix.mulVec_single]
  rwa [hxx, hxAx, mul_one] at hray

/-- Strict positivity `0 < λ_d(n)` for `n ≥ 1`. -/
theorem transferSpectralRadius_pos {d n : ℕ} (hn : 1 ≤ n) : 0 < transferSpectralRadius d n :=
  zero_lt_one.trans_le (one_le_transferSpectralRadius hn)

private theorem aeval_charpoly_transferSpectralRadius (d n : ℕ) [NeZero n] :
    Polynomial.aeval (transferSpectralRadius d n) (transferMatrix d n).charpoly = 0 := by
  obtain ⟨I₀, hI₀⟩ := exists_eigenvalue_eq_transferSpectralRadius d n
  have hmap : ((transferMatrix d n).map (Int.castRingHom ℝ)).charpoly =
      (transferMatrix d n).charpoly.map (algebraMap ℤ ℝ) := by
    simpa using (transferMatrix d n).charpoly_map (algebraMap ℤ ℝ)
  rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← hmap,
    (isHermitian_transferMatrix_real d n).charpoly_eq, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ I₀) (by simp [hI₀])

/-- The spectral radius `λ_d(n)` is an algebraic integer (`IsIntegral ℤ`). -/
theorem isIntegral_transferSpectralRadius (d n : ℕ) :
    IsIntegral ℤ (transferSpectralRadius d n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [transferSpectralRadius_zero]; exact isIntegral_zero
  · have : NeZero n := ⟨hn⟩
    exact ⟨(transferMatrix d n).charpoly, (transferMatrix d n).charpoly_monic,
      aeval_charpoly_transferSpectralRadius d n⟩

/-- Every complex Galois conjugate `α` of `λ_d(n)` satisfies `‖α‖ ≤ λ_d(n)`. -/
theorem norm_conjugate_le_transferSpectralRadius (d n : ℕ) :
    ∀ α ∈ (minpoly ℚ (transferSpectralRadius d n)).rootSet ℂ,
      ‖α‖ ≤ transferSpectralRadius d n := by
  rcases eq_or_ne n 0 with rfl | hn
  · intro α hα; have h0 := (Polynomial.mem_rootSet.mp hα).2
    rw [transferSpectralRadius_zero, minpoly.zero, Polynomial.aeval_X] at h0; simp [h0]
  · have : NeZero n := ⟨hn⟩; intro α hα
    let pℚ : ℚ[X] := (transferMatrix d n).charpoly.map (algebraMap ℤ ℚ)
    have hp_aeval : Polynomial.aeval (transferSpectralRadius d n) pℚ = 0 := by
      rw [Polynomial.aeval_map_algebraMap]; exact aeval_charpoly_transferSpectralRadius d n
    have hα_p : Polynomial.aeval α pℚ = 0 :=
      aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ _ hp_aeval) (Polynomial.mem_rootSet.mp hα).2
    let A := (transferMatrix d n).map (Int.castRingHom ℝ)
    have hmap_C : pℚ.map (algebraMap ℚ ℂ) = A.charpoly.map (algebraMap ℝ ℂ) := by
      have h1 : A.charpoly = (transferMatrix d n).charpoly.map (algebraMap ℤ ℝ) := by
        simpa [A] using (transferMatrix d n).charpoly_map (algebraMap ℤ ℝ)
      rw [h1, Polynomial.map_map, Polynomial.map_map]; congr 1
    have hprod : Polynomial.eval α (A.charpoly.map (algebraMap ℝ ℂ)) = 0 := by
      rw [← hmap_C, Polynomial.eval_map, ← Polynomial.aeval_def]; exact hα_p
    rw [(isHermitian_transferMatrix_real d n).charpoly_eq, Polynomial.map_prod] at hprod
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, RCLike.ofReal_real_eq_id,
      id_eq, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero] at hprod
    obtain ⟨I, rfl⟩ := hprod
    simpa [Complex.norm_real] using abs_eigenvalue_le_transferSpectralRadius d n I

private theorem perronRoot_submatrix_le_of_isHermitian {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] {A : Matrix κ κ ℝ} (hH : A.IsHermitian) (hnn : ∀ i j, 0 ≤ A i j) (e : ι ↪ κ) :
    Matrix.perronRoot (A.submatrix e e) ≤ Matrix.perronRoot A := by
  classical
  let A' := A.submatrix e e
  have hH' : A'.IsHermitian := by
    ext i j; simpa [A', Matrix.conjTranspose_apply] using congr_fun (congr_fun hH (e i)) (e j)
  obtain ⟨i₀, hi₀⟩ := hH'.exists_eigenvalues_eq_perronRoot fun i j ↦ hnn (e i) (e j)
  let v : ι → ℝ := ⇑(hH'.eigenvectorBasis i₀)
  have hvv : v ⬝ᵥ v = 1 := by
    have h1 : ⟪hH'.eigenvectorBasis i₀, hH'.eigenvectorBasis i₀⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, hH'.eigenvectorBasis.orthonormal.1 i₀, one_pow]
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h1
  have hvA'v : v ⬝ᵥ (A' *ᵥ v) = Matrix.perronRoot A' := by
    rw [hH'.mulVec_eigenvectorBasis i₀, dotProduct_smul, smul_eq_mul, hi₀, hvv, mul_one]
  let w : κ → ℝ := ∑ i : ι, Pi.single (e i) (v i)
  have hw_apply (i : ι) : w (e i) = v i := by
    simp [w, Finset.sum_apply, Pi.single_apply, e.injective.eq_iff]
  have hww : w ⬝ᵥ w = 1 := by
    rw [show w ⬝ᵥ w = ∑ i : ι, w (e i) * v i by
      dsimp [w]; rw [dotProduct_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp,
      Finset.sum_congr rfl fun i _ ↦ by rw [hw_apply i]]; exact hvv
  have hwAw : w ⬝ᵥ (A *ᵥ w) = Matrix.perronRoot A' := by
    have hAw (i : ι) : (A *ᵥ w) (e i) = (A' *ᵥ v) i := by
      dsimp [w]; rw [Matrix.mulVec_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.mulVec_single, A']
    rw [show w ⬝ᵥ (A *ᵥ w) = ∑ i : ι, v i * (A *ᵥ w) (e i) by
      dsimp [w]; rw [sum_dotProduct]; exact Finset.sum_congr rfl fun i _ ↦ by simp,
      Finset.sum_congr rfl fun i _ ↦ by rw [hAw i]]; exact hvA'v
  have hray := hH.dotProduct_mulVec_le_perronRoot_mul_dotProduct w
  rwa [hwAw, hww, mul_one] at hray

private theorem perronRoot_disjointMatrix_le {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : V ↪ W) (hf : ∀ u v, H.Adj (f u) (f v) → G.Adj u v)
    {AG : Matrix G.indepSets G.indepSets ℝ} {AH : Matrix H.indepSets H.indepSets ℝ}
    (hH : AH.IsHermitian) (hnn : ∀ I J, 0 ≤ AH I J)
    (hAG : ∀ I J, (Disjoint I.1 J.1 ∧ AG I J = 1) ∨ (¬ Disjoint I.1 J.1 ∧ AG I J = 0))
    (hAH : ∀ I J, (Disjoint I.1 J.1 ∧ AH I J = 1) ∨ (¬ Disjoint I.1 J.1 ∧ AH I J = 0)) :
    Matrix.perronRoot AG ≤ Matrix.perronRoot AH := by
  let emb : G.indepSets ↪ H.indepSets :=
    ⟨fun I ↦ ⟨I.1.map f, SimpleGraph.mem_indepSets_iff.mpr fun x hx y hy hne hadj ↦ by
        rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩; rcases Finset.mem_map.mp hy with ⟨v, hv, rfl⟩
        exact (SimpleGraph.mem_indepSets_iff.mp I.2) hu hv (fun h ↦ hne (congr_arg f h))
          (hf u v hadj)⟩,
      fun I J hEq ↦ Subtype.ext (Finset.map_injective f (congr_arg Subtype.val hEq))⟩
  have hsub : AG = AH.submatrix emb emb := by
    ext I J; rw [Matrix.submatrix_apply]
    have hd : Disjoint (emb I).1 (emb J).1 ↔ Disjoint I.1 J.1 := by
      change Disjoint (I.1.map f) (J.1.map f) ↔ _; simp
    rcases hAG I J with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hAH (emb I) (emb J) with ⟨h3, h4⟩ | ⟨h3, h4⟩
      <;> [rw [h2, h4]; exact absurd (hd.mpr h1) h3; exact absurd (hd.mp h3) h1; rw [h2, h4]]
  have : Nonempty G.indepSets := ⟨⟨∅, G.empty_mem_indepSets⟩⟩
  rw [hsub]; exact perronRoot_submatrix_le_of_isHermitian hH hnn emb

/-- Principal-submatrix comparison `λ_d(n) ≤ η_d(n)` between torus and strip transfer matrices. -/
theorem transferSpectralRadius_le_gridSpectralRadius (d n : ℕ) :
    transferSpectralRadius d n ≤ gridSpectralRadius d n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [transferSpectralRadius_zero]; exact gridSpectralRadius_nonneg d 0
  · have : NeZero n := ⟨hn⟩
    rw [transferSpectralRadius_eq_perronRoot, gridSpectralRadius_def]
    let φ := finToZModEquiv (d - 1) n
    refine perronRoot_disjointMatrix_le φ.symm.toEmbedding (fun x y hadj ↦ ?_)
      (by ext I J; simp [Matrix.conjTranspose_apply, gridTransferMatrix_apply, disjoint_comm])
      (fun I J ↦ by simp only [Matrix.map_apply, Int.coe_castRingHom]; exact_mod_cast
        gridTransferMatrix_apply_nonneg d n I J)
      (fun I J ↦ by by_cases h : Disjoint I.1 J.1 <;> [left; right] <;>
        simp [transferMatrix_apply, h])
      (fun I J ↦ by by_cases h : Disjoint I.1 J.1 <;> [left; right] <;>
        simp [gridTransferMatrix_apply, h])
    have hxy := gridGraph_le_comap_torusGraph (d - 1) n hadj; rw [SimpleGraph.comap_adj] at hxy
    change (torusGraph (d - 1) n).Adj (φ (φ.symm x)) (φ (φ.symm y)) at hxy
    rwa [φ.apply_symm_apply, φ.apply_symm_apply] at hxy

/-- Principal-submatrix bound `η_d(n) ≤ λ_d(n + 1)` embedding `B_{d-1}(n)` in `T_{d-1}(n + 1)`. -/
theorem gridSpectralRadius_le_transferSpectralRadius_succ (d n : ℕ) :
    gridSpectralRadius d n ≤ transferSpectralRadius d (n + 1) := by
  rw [gridSpectralRadius_def, transferSpectralRadius_eq_perronRoot]
  let ψFun (u : Fin (d - 1) → Fin n) (j : Fin (d - 1)) : ZMod (n + 1) := (u j : ℕ)
  let ψ : (Fin (d - 1) → Fin n) ↪ (Fin (d - 1) → ZMod (n + 1)) := ⟨ψFun,
    fun u v huv ↦ funext fun j ↦ Fin.ext <| by
      simpa [ψFun, ZMod.val_natCast_of_lt (lt_trans (u j).isLt (Nat.lt_succ_self n)),
        ZMod.val_natCast_of_lt (lt_trans (v j).isLt (Nat.lt_succ_self n))] using
          congr_arg ZMod.val (congr_fun huv j)⟩
  have hstep_grid {u v : Fin (d - 1) → Fin n} (i : Fin (d - 1))
      (hdiff : ψ u - ψ v = Pi.single i 1) : (gridGraph (d - 1) n).Adj u v := by
    have hcoord (j) (hj : j ≠ i) : u j = v j := Fin.ext <| by
      have hcj := congr_fun hdiff j; rw [Pi.sub_apply, Pi.single_eq_of_ne hj, sub_eq_zero] at hcj
      change ((u j : ℕ) : ZMod (n + 1)) = ((v j : ℕ) : ZMod (n + 1)) at hcj
      simpa [ZMod.val_natCast_of_lt (lt_trans (u j).isLt (Nat.lt_succ_self n)),
        ZMod.val_natCast_of_lt (lt_trans (v j).isLt (Nat.lt_succ_self n))] using
          congr_arg ZMod.val hcj
    have hi := congr_fun hdiff i; rw [Pi.sub_apply, Pi.single_eq_same] at hi
    change ((u i : ℕ) : ZMod (n + 1)) - ((v i : ℕ) : ZMod (n + 1)) = 1 at hi
    have hval := congr_arg ZMod.val (show ((u i : ℕ) : ZMod (n + 1)) =
      (((v i : ℕ) + 1 : ℕ) : ZMod (n + 1)) by push_cast; exact eq_add_of_sub_eq' hi)
    rw [ZMod.val_natCast_of_lt (lt_trans (u i).isLt (Nat.lt_succ_self n)),
      ZMod.val_natCast_of_lt (Nat.succ_lt_succ (v i).isLt)] at hval
    exact gridGraph_adj_iff.mpr ⟨i, hcoord, Or.inr hval.symm⟩
  refine perronRoot_disjointMatrix_le ψ (fun u v hadj ↦ ?_)
    (isHermitian_transferMatrix_real d (n + 1))
    (fun I J ↦ by simp only [Matrix.map_apply, Int.coe_castRingHom]; exact_mod_cast
      transferMatrix_apply_nonneg d (n + 1) I J)
    (fun I J ↦ by by_cases h : Disjoint I.1 J.1 <;> [left; right] <;>
      simp [gridTransferMatrix_apply, h])
    (fun I J ↦ by by_cases h : Disjoint I.1 J.1 <;> [left; right] <;>
      simp [transferMatrix_apply, h])
  rcases torusGraph_adj_iff.mp hadj with ⟨_, i, hdiff | hdiff⟩ <;>
    [exact hstep_grid i hdiff; exact (hstep_grid i (by linear_combination -hdiff)).symm]

/-- Spectral monotonicity `λ_d(n) ≤ λ_d(n + 1)` of torus transfer matrices. -/
theorem transferSpectralRadius_mono (d n : ℕ) :
    transferSpectralRadius d n ≤ transferSpectralRadius d (n + 1) :=
  (transferSpectralRadius_le_gridSpectralRadius d n).trans
    (gridSpectralRadius_le_transferSpectralRadius_succ d n)

private theorem trace_pow_eq_sum_eigenvalues_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hH : A.IsHermitian) (m : ℕ) :
    (A ^ m).trace = ∑ i : ι, (hH.eigenvalues i) ^ m := by
  let U := hH.eigenvectorUnitary
  have hspec : A = Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal hH.eigenvalues) := by
    simpa [Function.comp_def] using hH.spectral_theorem
  have hpow : A ^ m = Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal (hH.eigenvalues ^ m)) := by
    conv_lhs => rw [hspec]
    rw [← map_pow, Matrix.diagonal_pow]
  rw [hpow, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal]; rfl

private theorem tendsto_of_even_and_odd {α : Type*} {f : ℕ → α} {l : Filter α}
    (heven : Tendsto (fun k ↦ f (2 * k)) atTop l)
    (hodd : Tendsto (fun k ↦ f (2 * k + 1)) atTop l) : Tendsto f atTop l := fun s hs ↦ by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (heven hs)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hodd hs)
  refine eventually_atTop.mpr ⟨2 * max N₀ N₁ + 1, fun n hn ↦ ?_⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩ <;> [exact hN₀ k (by omega); exact hN₁ k (by omega)]

private theorem tendsto_add_div_self {x : ℕ → ℝ} (hx : Tendsto x atTop atTop) (c : ℝ) :
    Tendsto (fun k ↦ (x k + c) / x k) atTop (𝓝 1) := by
  have h : Tendsto (fun k ↦ 1 + c / x k) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hx)
  rw [add_zero] at h; refine h.congr' ?_
  filter_upwards [hx.eventually_gt_atTop 0] with k hk; rw [add_div, div_self hk.ne']

private theorem tendsto_rpow_of_subseq_ratio {g : ℕ → ℝ} {L : ℝ} (hL : 0 < L) (m : ℕ)
    (hnn : ∀ n, 0 ≤ g n) {a b : ℕ → ℕ}
    (hga : Tendsto (fun k ↦ g (a k) ^ (1 / ((a k : ℕ) : ℝ) ^ m)) atTop (𝓝 L))
    (hrat : Tendsto (fun k ↦ ((a k : ℕ) : ℝ) / ((b k : ℕ) : ℝ)) atTop (𝓝 1))
    (ha : ∀ᶠ k in atTop, 1 ≤ a k) (hb : ∀ᶠ k in atTop, 1 ≤ b k) :
    Tendsto (fun k ↦ g (a k) ^ (1 / ((b k : ℕ) : ℝ) ^ m)) atTop (𝓝 L) := by
  have hlim := hga.rpow (hrat.pow m) (Or.inl hL.ne')
  rw [one_pow, Real.rpow_one] at hlim; refine hlim.congr' ?_
  filter_upwards [ha, hb] with k hak hbk
  have ha0 : (0 : ℝ) < ((a k : ℕ) : ℝ) ^ m := by positivity
  have hb0 : (0 : ℝ) < ((b k : ℕ) : ℝ) ^ m := by positivity
  rw [← Real.rpow_mul (hnn (a k)), div_pow]; congr 1; field_simp [ha0.ne', hb0.ne']

/-- For `d ≥ 2`, the normalized spectral radii `λ_d(n) ^ (1 / n^{d-1})` converge to `κ_d`. -/
theorem tendsto_transferSpectralRadius_rpow {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun n : ℕ ↦ transferSpectralRadius d n ^ (1 / ((n : ℝ) ^ (d - 1)))) atTop
      (𝓝 (hardCoreConst d)) := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hd_sub : 1 ≤ d - 1 := by omega
  let f (n : ℕ) : ℝ := transferSpectralRadius d n ^ (1 / ((n : ℝ) ^ (d - 1)))
  have hκ_pos : 0 < hardCoreConst d := hardCoreConst_pos hd1
  have htr_real {n : ℕ} [NeZero n] (hn2 : 2 ≤ n) :
      (indepCountTorus d n : ℝ) = (((transferMatrix d n).map (Int.castRingHom ℝ)) ^ n).trace := by
    rw [← RingHom.mapMatrix_apply, ← map_pow, RingHom.mapMatrix_apply,
      show (((transferMatrix d n) ^ n).map (Int.castRingHom ℝ)).trace =
        (((transferMatrix d n) ^ n).trace : ℝ) by simp [Matrix.trace]]
    exact_mod_cast indepCountTorus_eq_trace_transferMatrix_pow hd1 hn2
  have heven : Tendsto (fun k : ℕ ↦ f (2 * k)) atTop (𝓝 (hardCoreConst d)) := by
    have hnum : Tendsto (fun k : ℕ ↦ torusRoot d (2 * k)) atTop (𝓝 (hardCoreConst d)) :=
      (tendsto_torusRoot_hardCoreConst hd1).comp tendsto_two_mul_atTop
    have hexp : Tendsto (fun k : ℕ ↦ 1 / ((2 * k : ℕ) : ℝ)) atTop (𝓝 0) := by
      simp only [Nat.cast_mul, Nat.cast_ofNat]
      exact tendsto_const_nhds.div_atTop
        (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop)
    have hden : Tendsto (fun k : ℕ ↦ (torusRoot (d - 1) (2 * k)) ^ (1 / ((2 * k : ℕ) : ℝ)))
        atTop (𝓝 ((hardCoreConst (d - 1)) ^ (0 : ℝ))) :=
      ((tendsto_torusRoot_hardCoreConst hd_sub).comp tendsto_two_mul_atTop).rpow hexp
        (Or.inl (hardCoreConst_pos hd_sub).ne')
    rw [Real.rpow_zero] at hden
    have hlow_lim := hnum.div hden one_ne_zero; rw [div_one] at hlow_lim
    have hbounds (k : ℕ) (hk : 1 ≤ k) :
        torusRoot d (2 * k) / (torusRoot (d - 1) (2 * k)) ^ (1 / ((2 * k : ℕ) : ℝ)) ≤ f (2 * k) ∧
          f (2 * k) ≤ torusRoot d (2 * k) := by
      let n := 2 * k
      have hn2 : 2 ≤ n := by dsimp only [n]; omega
      have hn1 : 1 ≤ n := by omega
      have : NeZero n := NeZero.of_pos hn1
      have hH := isHermitian_transferMatrix_real d n
      have hn_pos : (0 : ℝ) < n := by positivity
      have hnd1_pos : (0 : ℝ) < (n : ℝ) ^ (d - 1) := by positivity
      have hnd_eq : (n : ℝ) ^ d = (n : ℝ) * (n : ℝ) ^ (d - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hd1]
      have hlam_nn := transferSpectralRadius_nonneg d n
      have hfn_eq : f n = (transferSpectralRadius d n ^ n) ^ (1 / ((n : ℝ) ^ d)) := by
        dsimp only [f]; rw [← Real.rpow_natCast _ n, ← Real.rpow_mul hlam_nn, hnd_eq]
        congr 1; field_simp [hn_pos.ne', hnd1_pos.ne']
      refine ⟨?_, ?_⟩
      · have htr_le : (indepCountTorus d n : ℝ) ≤
            (indepCountTorus (d - 1) n : ℝ) * transferSpectralRadius d n ^ n := by
          rw [htr_real hn2, trace_pow_eq_sum_eigenvalues_pow hH n]
          exact ((Finset.sum_le_sum fun I _ ↦ by rw [← abs_pow]; exact le_abs_self _).trans
            (Finset.sum_le_sum fun I _ ↦ pow_le_pow_left₀ (abs_nonneg _)
              (abs_eigenvalue_le_transferSpectralRadius d n I) n)).trans_eq (by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe,
              ← indepCountTorus_eq_card_indepSets, nsmul_eq_mul])
        have hroot_le : torusRoot d n ≤ (torusRoot (d - 1) n) ^ (1 / (n : ℝ)) * f n := by
          rw [torusRoot_def]
          exact (Real.rpow_le_rpow (Nat.cast_nonneg _) htr_le (by positivity)).trans_eq (by
            rw [Real.mul_rpow (Nat.cast_nonneg _) (pow_nonneg hlam_nn n), ← hfn_eq]
            congr 1; rw [torusRoot_def, ← Real.rpow_mul (Nat.cast_nonneg _), hnd_eq]
            congr 1; field_simp [hn_pos.ne', hnd1_pos.ne'])
        refine (div_le_iff₀' ?_).mpr hroot_le; rw [torusRoot_def]
        exact Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (by exact_mod_cast indepCountTorus_pos hn1)
          _) _
      · obtain ⟨I₀, hI₀⟩ := exists_eigenvalue_eq_transferSpectralRadius d n
        rw [hfn_eq, torusRoot_def]
        refine Real.rpow_le_rpow (pow_nonneg hlam_nn n) ?_ (by positivity)
        rw [htr_real hn2, trace_pow_eq_sum_eigenvalues_pow hH n, ← hI₀]
        exact Finset.single_le_sum (fun I _ ↦ (even_two_mul k).pow_nonneg (hH.eigenvalues I))
          (Finset.mem_univ I₀)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hnum ?_ ?_ <;>
      filter_upwards [eventually_ge_atTop 1] with k hk
    · exact (hbounds k hk).1
    · exact (hbounds k hk).2
  have hodd_x : Tendsto (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℝ)) atTop atTop := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    exact (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop
      ).atTop_add tendsto_const_nhds
  have hlow_odd := tendsto_rpow_of_subseq_ratio hκ_pos (d - 1) (transferSpectralRadius_nonneg d)
    (a := fun k ↦ 2 * k) (b := fun k ↦ 2 * k + 1) heven
    ((tendsto_add_div_self hodd_x (-1)).congr fun k ↦ by push_cast; ring)
    (by filter_upwards [eventually_ge_atTop 1] with k hk; omega)
    (by filter_upwards [eventually_ge_atTop 1] with k hk; omega)
  have hhigh_odd := tendsto_rpow_of_subseq_ratio hκ_pos (d - 1) (transferSpectralRadius_nonneg d)
    (a := fun k ↦ 2 * (k + 1)) (b := fun k ↦ 2 * k + 1) (heven.comp (tendsto_add_atTop_nat 1))
    ((tendsto_add_div_self hodd_x 1).congr fun k ↦ by push_cast; ring)
    (by filter_upwards [eventually_ge_atTop 1] with k hk; omega)
    (by filter_upwards [eventually_ge_atTop 1] with k hk; omega)
  refine tendsto_of_even_and_odd heven
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_odd hhigh_odd ?_ ?_)
  · filter_upwards [eventually_ge_atTop 1] with k _ using Real.rpow_le_rpow
      (transferSpectralRadius_nonneg d _) (transferSpectralRadius_mono d (2 * k)) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with k _; rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
    exact Real.rpow_le_rpow (transferSpectralRadius_nonneg d _)
      (transferSpectralRadius_mono d (2 * k + 1)) (by positivity)

/-- For `d ≥ 2`, the normalized strip spectral radii `η_d(n) ^ (1 / n^{d-1})` converge to `κ_d`. -/
theorem tendsto_gridSpectralRadius_rpow {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun n : ℕ ↦ gridSpectralRadius d n ^ (1 / ((n : ℝ) ^ (d - 1)))) atTop
      (𝓝 (hardCoreConst d)) := by
  have hf := tendsto_transferSpectralRadius_rpow hd
  have hupper := tendsto_rpow_of_subseq_ratio (hardCoreConst_pos (by omega)) (d - 1)
    (transferSpectralRadius_nonneg d) (a := fun n ↦ n + 1) (b := id)
    (hf.comp (tendsto_add_atTop_nat 1))
    ((tendsto_add_div_self tendsto_natCast_atTop_atTop 1).congr fun n ↦ by simp)
    (by filter_upwards [eventually_ge_atTop 1] with n hn; omega) (eventually_ge_atTop 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hf hupper ?_ ?_ <;>
    filter_upwards [eventually_ge_atTop 1] with n _
  · exact Real.rpow_le_rpow (transferSpectralRadius_nonneg d n)
      (transferSpectralRadius_le_gridSpectralRadius d n) (by positivity)
  · exact Real.rpow_le_rpow (gridSpectralRadius_nonneg d n)
      (gridSpectralRadius_le_transferSpectralRadius_succ d n) (by positivity)

/-! ### 6. Odd-Exponent Trace Lower-Bound Counterexample (Remark 2.16, `v6.tex:554–556`) -/

private theorem torusGraph_one_three_adj {x y : Fin 1 → ZMod 3} (hne : x ≠ y) :
    (torusGraph 1 3).Adj x y := by
  rw [torusGraph_adj_iff]; refine ⟨hne, 0, ?_⟩
  have hsub : x 0 - y 0 ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hne (funext fun i ↦ by fin_cases i; exact h)
  have hlt := ZMod.val_lt (x 0 - y 0)
  have hval : x 0 - y 0 = 1 ∨ x 0 - y 0 = -1 := by
    rcases (by omega : (x 0 - y 0).val = 0 ∨ (x 0 - y 0).val = 1 ∨ (x 0 - y 0).val = 2) with
      h0 | h1 | h2
    · exact absurd (ZMod.val_injective 3 (h0.trans (by decide))) hsub
    · exact Or.inl (ZMod.val_injective 3 (h1.trans (by decide)))
    · exact Or.inr (ZMod.val_injective 3 (h2.trans (by decide)))
  exact hval.imp (fun h1 ↦ funext fun i ↦ by fin_cases i; simpa using h1)
    (fun hm1 ↦ funext fun i ↦ by fin_cases i; simpa using hm1)

private noncomputable def indepSetsOneThreeEquiv :
    Option (ZMod 3) ≃ (torusGraph 1 3).indepSets where
  toFun | none => ⟨∅, (torusGraph 1 3).empty_mem_indepSets⟩
        | some a => ⟨{fun _ ↦ a}, (torusGraph 1 3).singleton_mem_indepSets _⟩
  invFun I := if (fun _ : Fin 1 ↦ (0 : ZMod 3)) ∈ I.1 then some 0
    else if (fun _ : Fin 1 ↦ (1 : ZMod 3)) ∈ I.1 then some 1
    else if (fun _ : Fin 1 ↦ (2 : ZMod 3)) ∈ I.1 then some 2 else none
  left_inv o := by cases o with | none => simp | some a => fin_cases a <;> decide
  right_inv I := by
    have hsub : ∀ x ∈ I.1, ∀ y ∈ I.1, x = y := fun x hx y hy ↦ by
      by_contra hne
      exact (SimpleGraph.mem_indepSets_iff.mp I.2) hx hy hne (torusGraph_one_three_adj hne)
    rcases I.1.eq_empty_or_nonempty with hempty | ⟨x, hx⟩
    · exact Subtype.ext (by simp [hempty])
    · have hx_eq : I.1 = {fun _ ↦ x 0} := by
        ext y; simp only [Finset.mem_singleton]
        exact ⟨fun hy ↦ by rw [hsub y hy x hx]; ext i; fin_cases i; rfl,
          fun hy ↦ by rw [hy, show (fun _ : Fin 1 ↦ x 0) = x by ext i; fin_cases i; rfl]; exact hx⟩
      apply Subtype.ext; simp only [hx_eq, Finset.mem_singleton]
      generalize x 0 = a; fin_cases a <;> decide

private def transferMatrixTwoThreeModel : Matrix (Option (ZMod 3)) (Option (ZMod 3)) ℤ :=
  Matrix.of fun o₁ o₂ ↦ match o₁, o₂ with
    | none, _ => 1 | _, none => 1 | some a, some b => if a = b then 0 else 1

private theorem submatrix_transferMatrix_two_three :
    (transferMatrix 2 3).submatrix indepSetsOneThreeEquiv indepSetsOneThreeEquiv =
      transferMatrixTwoThreeModel := by
  have hinj : ∀ b c : ZMod 3, ((fun _ : Fin 1 ↦ b) = fun _ ↦ c) ↔ b = c :=
    fun b c ↦ ⟨fun h ↦ congr_fun h 0, fun h ↦ by subst h; rfl⟩
  ext o₁ o₂; cases o₁ <;> cases o₂ <;>
    simp [indepSetsOneThreeEquiv, transferMatrixTwoThreeModel, transferMatrix_apply, hinj]

/-- At `d = 2, n = 3`, `tr(M_2(3)^3) = 34` (Remark 2.16, `v6.tex:555`). -/
theorem trace_transferMatrix_two_three_cubed : (transferMatrix 2 3 ^ 3).trace = 34 := by
  let e := indepSetsOneThreeEquiv
  have hpow : ∀ k : ℕ, ((transferMatrix 2 3).submatrix e e) ^ k =
      (transferMatrix 2 3 ^ k).submatrix e e := fun k ↦ by
    induction k with
    | zero => ext i j; simp [Matrix.one_apply, e.injective.eq_iff]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]; ext i j; simp only [Matrix.mul_apply, Matrix.submatrix_apply]
      exact e.sum_comp fun l ↦ (transferMatrix 2 3 ^ k) (e i) l * transferMatrix 2 3 l (e j)
  have htr : (transferMatrix 2 3 ^ 3).trace = (transferMatrixTwoThreeModel ^ 3).trace := by
    have h1 : ((transferMatrix 2 3 ^ 3).submatrix e e).trace = (transferMatrix 2 3 ^ 3).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
      exact e.sum_comp fun I ↦ (transferMatrix 2 3 ^ 3) I I
    rw [← h1, ← hpow 3, submatrix_transferMatrix_two_three]
  rw [htr]; decide

/-- At `d = 2, n = 3`, `T_2(3)` has `a_2(3) = 34` independent sets (Remark 2.16, `v6.tex:555`). -/
theorem indepCountTorus_two_three : indepCountTorus 2 3 = 34 := by
  apply Nat.cast_injective (R := ℤ)
  rw [indepCountTorus_eq_trace_transferMatrix_pow (by decide) (by decide),
    trace_transferMatrix_two_three_cubed]; rfl

/-- Odd-exponent counterexample to `λ_d(n)^m ≤ tr(M_d(n)^m)` (Remark 2.16, `v6.tex:554–556`): at
`d = 2, n = 3`, `a_2(3) = tr(M_2(3)^3) = 34 < 36 < λ_2(3)^3`. -/
theorem indepCountTorus_two_three_lt_transferSpectralRadius_cubed :
    (indepCountTorus 2 3 : ℝ) < transferSpectralRadius 2 3 ^ 3 ∧
      ((transferMatrix 2 3 ^ 3).trace : ℝ) < transferSpectralRadius 2 3 ^ 3 := by
  classical
  let w : Option (ZMod 3) → ℤ | none => 4 | some _ => 3
  let x : (torusGraph 1 3).indepSets → ℝ := fun I ↦ (w (indepSetsOneThreeEquiv.symm I) : ℝ)
  have hx_eq (o : Option (ZMod 3)) : x (indepSetsOneThreeEquiv o) = (w o : ℝ) := by simp [x]
  have hxx : x ⬝ᵥ x = 43 := by
    change ∑ I, x I * x I = 43
    rw [← indepSetsOneThreeEquiv.sum_comp (fun I ↦ x I * x I)]; simp_rw [hx_eq]
    exact_mod_cast (by decide : (∑ o : Option (ZMod 3), w o * w o) = 43)
  have hxAx : x ⬝ᵥ (((transferMatrix 2 3).map (Int.castRingHom ℝ)) *ᵥ x) = 142 := by
    change ∑ I, x I * (∑ J, (transferMatrix 2 3 I J : ℝ) * x J) = 142
    rw [← indepSetsOneThreeEquiv.sum_comp]; simp_rw [← indepSetsOneThreeEquiv.sum_comp, hx_eq]
    have hsub (o₁ o₂ : Option (ZMod 3)) :
        transferMatrix 2 3 (indepSetsOneThreeEquiv o₁) (indepSetsOneThreeEquiv o₂) =
          transferMatrixTwoThreeModel o₁ o₂ :=
      congr_fun (congr_fun submatrix_transferMatrix_two_three o₁) o₂
    simp_rw [hsub]
    exact_mod_cast (by decide : (∑ o₁ : Option (ZMod 3),
      w o₁ * ∑ o₂ : Option (ZMod 3), transferMatrixTwoThreeModel o₁ o₂ * w o₂) = 142)
  have hray :=
    (isHermitian_transferMatrix_real 2 3).dotProduct_mulVec_le_perronRoot_mul_dotProduct x
  rw [hxx, hxAx, ← transferSpectralRadius_eq_perronRoot 2 3] at hray
  have hle : (142 / 43 : ℝ) ≤ transferSpectralRadius 2 3 := by linarith
  have h36 : (36 : ℝ) < transferSpectralRadius 2 3 ^ 3 :=
    lt_of_lt_of_le (by norm_num : (36 : ℝ) < (142 / 43 : ℝ) ^ 3)
      (pow_le_pow_left₀ (by positivity) hle 3)
  rw [indepCountTorus_two_three, trace_transferMatrix_two_three_cubed]
  exact ⟨(by norm_num : ((34 : ℕ) : ℝ) < 36).trans h36,
    (by norm_num : ((34 : ℤ) : ℝ) < 36).trans h36⟩

end Papers.arxiv_2608_28332
