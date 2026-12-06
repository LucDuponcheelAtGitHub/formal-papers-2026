module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Axenovich, Patrick Schmitteckert,
   "Non-isomorphic graphs have distinct vertex-Ramsey classes", arXiv:2610.03704,
   https://arxiv.org/abs/2610.03704v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_03704.Defs
import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows
import PaperLib.Combinatorics.SimpleGraph.Kneser

/-!
# Separation of Ordinary Vertex-Ramsey Classes

This module formalizes the ordinary (non-induced) vertex-Ramsey separation half of the main
theorem of `Vertex-Ramsey-ArXiv-v1.tex` (`arXiv:2610.03704v1`)
under standard Lean axioms: for any positive integer `k ≥ 1` and any two non-isomorphic finite
nonempty simple graphs `H₁` and `H₂`, their `k`-color vertex-Ramsey classes `ℛ^k(H₁)` and
`ℛ^k(H₂)` (as well as their finite counterparts) are distinct.

Following the paper's proof, after dispatching `k = 1` via `1`-color self-membership and mutual
subgraph antisymmetry, we treat `k ≥ 2` in two cases:
- When `|V(H₁)| < |V(H₂)|`, the complete graph `K_{k(|V(H₁)| - 1) + 1}` belongs to `ℛ^k(H₁)` by
  the pigeonhole principle, while a balanced `k`-coloring mod `k` gives color classes of size at
  most `|V(H₁)| < |V(H₂)|`, certifying `K_{k(|V(H₁)| - 1) + 1} ∉ ℛ^k(H₂)`.
- When `|V(H₁)| = |V(H₂)| = n` and `H₁` is not a subgraph of `H₂`, the join
  `G = H₂ ∨ K_{(k - 1)(n - 1)}` (`joinTopFin`) belongs to `ℛ^k(H₂)` because every `k`-coloring
  has a color class of size at least `n` inducing `G' ∨ K_{n - ℓ}` around an `ℓ`-vertex induced
  piece of `H₂`, whereas coloring `V(H₂)` with color `0` and partitioning `K_{(k - 1)(n - 1)}`
  into `k - 1` color classes of size `n - 1` prevents any monochromatic copy of `H₁`.

## Main declarations

- `Papers.arxiv_2610_03704.isVertexRamsey_top_fin`,
  `Papers.arxiv_2610_03704.not_isVertexRamsey_top_fin_of_lt_card`:
  pigeonhole membership and balanced-coloring non-membership for `K_{k(|W₁| - 1) + 1}` when
  `|W₁| < |W₂|`.
- `Papers.arxiv_2610_03704.joinTopFin`: complete join `H ∨ K_m` of a graph `H` with `K_m`.
- `Papers.arxiv_2610_03704.isVertexRamsey_joinTopFin`,
  `Papers.arxiv_2610_03704.not_isVertexRamsey_joinTopFin_of_not_isContained`:
  vertex-Ramsey membership of `H₂ ∨ K_{(k - 1)(n - 1)}` for `H₂` and non-membership for `H₁`
  when `|W₁| = |W₂| = n`, `2 ≤ k`, and `¬ H₁ ⊑ H₂`.
- `Papers.arxiv_2610_03704.exists_fin_vertexRamsey_ne`,
  `Papers.arxiv_2610_03704.vertexRamseyClass_ne`:
  finite separating graph witness on `Fin m` (`m > 0`) and distinctness of `vertexRamseyClass`
  and `finiteVertexRamseyClass` for non-isomorphic finite nonempty graphs.

## Source correspondence

- `Vertex-Ramsey-ArXiv-v1.tex` (`arXiv:2610.03704v1`):
  - Section 1, Theorem 1.1 (ordinary vertex-Ramsey half `ℛ^k(H₁) ≠ ℛ^k(H₂)`):
    `exists_fin_vertexRamsey_ne`, `vertexRamseyClass_ne`.
  - Section 3 (lines 201–209): `k = 1` reduction, distinct-order witness
    `K_{k(n - 1) + 1}` (`isVertexRamsey_top_fin`, `not_isVertexRamsey_top_fin_of_lt_card`), and
    equal-order join witness `H₂ ∨ K_{(k - 1)(n - 1)}` (`joinTopFin`,
    `isVertexRamsey_joinTopFin`, `not_isVertexRamsey_joinTopFin_of_not_isContained`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_03704

open SimpleGraph

universe u

section DistinctOrders

/-- The complete graph on `k * (|W₁| - 1) + 1` vertices is `k`-color vertex-Ramsey for any finite
nonempty graph `H₁` on `W₁`. -/
theorem isVertexRamsey_top_fin (k : ℕ) {W₁ : Type*} [Finite W₁] [Nonempty W₁]
    (H₁ : SimpleGraph W₁) :
    (⊤ : SimpleGraph (Fin (k * (Nat.card W₁ - 1) + 1))).IsVertexRamsey (fun _ : Fin k ↦ H₁) := by
  apply isVertexRamsey_top_of_sum_lt
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.card_fin]
  omega

/-- If `1 ≤ k`, `1 ≤ |W₁|`, and `|W₁| < |W₂|` for a finite vertex type `W₂`, then the complete
graph on `k * (|W₁| - 1) + 1` vertices is not `k`-color vertex-Ramsey for `H₂`: coloring vertex
`x` by `x mod k` gives color classes of size at most `|W₁| < |W₂|`. -/
theorem not_isVertexRamsey_top_fin_of_lt_card {k : ℕ} (hk : 1 ≤ k)
    {W₁ W₂ : Type*} [Finite W₂] (H₂ : SimpleGraph W₂)
    (hW₁ : 1 ≤ Nat.card W₁) (hlt : Nat.card W₁ < Nat.card W₂) :
    ¬ (⊤ : SimpleGraph (Fin (k * (Nat.card W₁ - 1) + 1))).IsVertexRamsey
      (fun _ : Fin k ↦ H₂) := by
  intro hR
  have := Fintype.ofFinite W₂
  let c : Fin (k * (Nat.card W₁ - 1) + 1) → Fin k :=
    fun x ↦ ⟨x.1 % k, Nat.mod_lt x.1 hk⟩
  obtain ⟨i, f, hf⟩ := isVertexRamsey_iff.mp hR c
  have hdiv_lt : ∀ w : W₂, (f w).1 / k < Nat.card W₁ := by
    intro w
    rw [Nat.div_lt_iff_lt_mul hk]
    have hfw : (f w).1 < k * (Nat.card W₁ - 1) + 1 := (f w).2
    have hmul : k * (Nat.card W₁ - 1) + k = Nat.card W₁ * k := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hW₁, Nat.mul_comm]
    omega
  let g : W₂ → Fin (Nat.card W₁) := fun w ↦ ⟨(f w).1 / k, hdiv_lt w⟩
  have hginj : Function.Injective g := by
    intro u v huv
    have hq : (f u).1 / k = (f v).1 / k := congrArg Fin.val huv
    have hru : (f u).1 % k = i.1 := congrArg Fin.val (hf u)
    have hrv : (f v).1 % k = i.1 := congrArg Fin.val (hf v)
    have hval : (f u).1 = (f v).1 := by
      rw [← Nat.div_add_mod (f u).1 k, ← Nat.div_add_mod (f v).1 k, hq, hru, hrv]
    exact f.injective (Fin.ext hval)
  have hle : Nat.card W₂ ≤ Nat.card W₁ := by
    rw [Nat.card_eq_fintype_card]
    simpa using Fintype.card_le_of_injective g hginj
  omega

end DistinctOrders

section EqualOrdersJoin

/-- Complete join `H ∨ K_m` of a simple graph `H` on `W` with the complete graph on `Fin m`. -/
@[nolint defsWithUnderscore]
def joinTopFin {W : Type*} (H : SimpleGraph W) (m : ℕ) : SimpleGraph (W ⊕ Fin m) :=
  H.completeJoin (⊤ : SimpleGraph (Fin m))

/-- Definitional unfolding of `joinTopFin`. -/
theorem joinTopFin_def {W : Type*} (H : SimpleGraph W) (m : ℕ) :
    joinTopFin H m = H.completeJoin (⊤ : SimpleGraph (Fin m)) := by rfl

@[simp, grind =]
theorem joinTopFin_adj_inl {W : Type*} (H : SimpleGraph W) (m : ℕ) (u v : W) :
    (joinTopFin H m).Adj (.inl u) (.inl v) ↔ H.Adj u v := by
  rw [joinTopFin_def, completeJoin_adj_inl]

@[simp, grind =]
theorem joinTopFin_adj_inr {W : Type*} (H : SimpleGraph W) (m : ℕ) (u v : Fin m) :
    (joinTopFin H m).Adj (.inr u) (.inr v) ↔ u ≠ v := by
  rw [joinTopFin_def, completeJoin_adj_inr, top_adj]

@[simp]
theorem joinTopFin_adj_inl_inr {W : Type*} (H : SimpleGraph W) (m : ℕ) (u : W) (v : Fin m) :
    (joinTopFin H m).Adj (.inl u) (.inr v) := by
  rw [joinTopFin_def]
  exact completeJoin_adj_inl_inr H ⊤ u v

@[simp]
theorem joinTopFin_adj_inr_inl {W : Type*} (H : SimpleGraph W) (m : ℕ) (u : Fin m) (v : W) :
    (joinTopFin H m).Adj (.inr u) (.inl v) := by
  rw [joinTopFin_def]
  exact completeJoin_adj_inr_inl H ⊤ u v

/-- For any finite nonempty graph `H₂` on `n` vertices, the join `H₂ ∨ K_{(k - 1)(n - 1)}` is
`k`-color vertex-Ramsey for `H₂`: by pigeonhole some color class has at least `n` vertices, so
its intersection `S₂` with `V(H₂)` together with `n - |S₂|` monochromatic universal vertices in
`K_{(k - 1)(n - 1)}` contains a monochromatic copy of `H₂`. -/
theorem isVertexRamsey_joinTopFin {k n : ℕ} {W₂ : Type*} [Finite W₂] [Nonempty W₂]
    (H₂ : SimpleGraph W₂) (hcard : Nat.card W₂ = n) :
    (joinTopFin H₂ ((k - 1) * (n - 1))).IsVertexRamsey (fun _ : Fin k ↦ H₂) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [isVertexRamsey_iff]
    intro c
    obtain ⟨w₀⟩ := ‹Nonempty W₂›
    exact Fin.elim0 (c (.inl w₀))
  · classical
    cases nonempty_fintype W₂
    have hn : Fintype.card W₂ = n := by rwa [← Nat.card_eq_fintype_card]
    have hn_pos : 0 < n := hn ▸ Fintype.card_pos
    let m : ℕ := (k - 1) * (n - 1)
    rw [isVertexRamsey_iff]
    intro c
    have hsum_lt :
        ∑ _ : Fin k, (n - 1) < ∑ i : Fin k, Fintype.card {v : W₂ ⊕ Fin m // c v = i} := by
      have hcard_tot :
          Fintype.card (W₂ ⊕ Fin m) = ∑ i : Fin k, Fintype.card {v // c v = i} := by
        rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv c), Fintype.card_sigma]
      rw [← hcard_tot, Fintype.card_sum, hn, Fintype.card_fin]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hkmul : k * (n - 1) = m + (n - 1) := by
        calc
          k * (n - 1) = (k - 1 + 1) * (n - 1) := by rw [Nat.sub_add_cancel hk]
          _ = m + (n - 1) := Nat.add_one_mul (k - 1) (n - 1)
      omega
    obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt hsum_lt
    let S₂ : Finset W₂ := Finset.univ.filter (fun w ↦ c (.inl w) = i)
    let S_R : Finset (Fin m) := Finset.univ.filter (fun x ↦ c (.inr x) = i)
    have hfib_eq : Finset.univ.filter (fun v : W₂ ⊕ Fin m ↦ c v = i) = S₂.disjSum S_R := by
      ext (w | x) <;> simp [S₂, S_R]
    have hcard_ge : n ≤ S₂.card + S_R.card := by
      have hsub : Fintype.card {v : W₂ ⊕ Fin m // c v = i} = S₂.card + S_R.card := by
        rw [Fintype.card_of_subtype (Finset.univ.filter (fun v : W₂ ⊕ Fin m ↦ c v = i))
          (fun _ ↦ Finset.mem_filter_univ _), hfib_eq, Finset.card_disjSum]
      omega
    have hcompl_le : Fintype.card {w : W₂ // w ∉ S₂} ≤ Fintype.card {x : Fin m // x ∈ S_R} := by
      have h1 : Fintype.card {w : W₂ // w ∉ S₂} = n - S₂.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, hn]
      have h2 : Fintype.card {x : Fin m // x ∈ S_R} = S_R.card := Fintype.card_coe S_R
      omega
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcompl_le
    let φ : W₂ → W₂ ⊕ Fin m := fun w ↦
      if hw : w ∈ S₂ then .inl w else .inr (e ⟨w, hw⟩).1
    have hφ_adj : ∀ {u v : W₂}, H₂.Adj u v → (joinTopFin H₂ m).Adj (φ u) (φ v) := by
      intro u v hadj
      dsimp only [φ]
      split_ifs with hu hv hv
      · exact (joinTopFin_adj_inl H₂ m u v).mpr hadj
      · exact joinTopFin_adj_inl_inr H₂ m u _
      · exact joinTopFin_adj_inr_inl H₂ m _ v
      · rw [joinTopFin_adj_inr]
        intro heq
        apply hadj.ne
        have heq' : e ⟨u, hu⟩ = e ⟨v, hv⟩ := Subtype.ext heq
        exact congrArg Subtype.val (e.injective heq')
    have hφ_inj : Function.Injective φ := by
      intro u v huv
      dsimp only [φ] at huv
      split_ifs at huv with hu hv hv
      · exact Sum.inl.inj huv
      · have heq : e ⟨u, hu⟩ = e ⟨v, hv⟩ := Subtype.ext (Sum.inr.inj huv)
        exact congrArg Subtype.val (e.injective heq)
    refine ⟨i, ⟨⟨φ, hφ_adj⟩, hφ_inj⟩, fun w ↦ ?_⟩
    change c (φ w) = i
    dsimp only [φ]
    split_ifs with hw
    · exact (Finset.mem_filter.mp hw).2
    · exact (Finset.mem_filter.mp (e ⟨w, hw⟩).2).2

/-- If `2 ≤ k`, `H₁` and `H₂` are finite graphs of the same order `n`, and `¬ H₁ ⊑ H₂`, then
`H₂ ∨ K_{(k - 1)(n - 1)}` is not `k`-color vertex-Ramsey for `H₁`: coloring `V(H₂)` with `0` and
partitioning `K_{(k - 1)(n - 1)}` into `k - 1` color classes of size `n - 1` avoids any
monochromatic copy of `H₁`. -/
theorem not_isVertexRamsey_joinTopFin_of_not_isContained {k n : ℕ} (hk : 2 ≤ k)
    {W₁ W₂ : Type*} [Finite W₁] [Finite W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (hcard₁ : Nat.card W₁ = n) (hcard₂ : Nat.card W₂ = n) (hnot : ¬ H₁ ⊑ H₂) :
    ¬ (joinTopFin H₂ ((k - 1) * (n - 1))).IsVertexRamsey (fun _ : Fin k ↦ H₁) := by
  classical
  cases nonempty_fintype W₁
  cases nonempty_fintype W₂
  have hn₁ : Fintype.card W₁ = n := by rwa [← Nat.card_eq_fintype_card]
  have hn₂ : Fintype.card W₂ = n := by rwa [← Nat.card_eq_fintype_card]
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hle1 : Fintype.card W₁ ≤ 1 := by omega
    have hsub : Subsingleton W₁ := Fintype.card_le_one_iff_subsingleton.mp hle1
    let e : W₁ ≃ W₂ := Fintype.equivOfCardEq (hn₁.trans hn₂.symm)
    refine hnot ⟨⟨⟨e, ?_⟩, e.injective⟩⟩
    intro u v hadj
    exact False.elim (hadj.ne (Subsingleton.elim u v))
  intro hR
  let m : ℕ := (k - 1) * (n - 1)
  have hc_inr_lt : ∀ x : Fin m, x.1 / (n - 1) + 1 < k := fun x ↦ by
    have hdiv : x.1 / (n - 1) < k - 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr x.2
    omega
  let c : W₂ ⊕ Fin m → Fin k := fun
    | .inl _ => ⟨0, by omega⟩
    | .inr x => ⟨x.1 / (n - 1) + 1, hc_inr_lt x⟩
  obtain ⟨i, f, hf⟩ := isVertexRamsey_iff.mp hR c
  by_cases hi0 : i.1 = 0
  · have hinl : ∀ w : W₁, ∃ y : W₂, f w = .inl y := by
      intro w
      have hcw : (c (f w)).1 = i.1 := congrArg Fin.val (hf w)
      rcases hfw : f w with y | x
      · exact ⟨y, rfl⟩
      · rw [hfw, hi0] at hcw
        change x.1 / (n - 1) + 1 = 0 at hcw
        exact absurd hcw (Nat.succ_ne_zero _)
    let g : W₁ → W₂ := fun w ↦ (hinl w).choose
    have hg : ∀ w : W₁, f w = .inl (g w) := fun w ↦ (hinl w).choose_spec
    have hghom : ∀ {u v : W₁}, H₁.Adj u v → H₂.Adj (g u) (g v) := by
      intro u v hadj
      have hadj' := f.toHom.map_adj hadj
      rwa [Copy.toHom_apply, Copy.toHom_apply, hg u, hg v, joinTopFin_adj_inl] at hadj'
    have hginj : Function.Injective g := by
      intro u v huv
      have hfu : f u = f v := by rw [hg u, hg v, huv]
      exact f.injective hfu
    exact hnot ⟨⟨⟨g, hghom⟩, hginj⟩⟩
  · have hinr : ∀ w : W₁, ∃ x : Fin m, f w = .inr x ∧ x.1 / (n - 1) + 1 = i.1 := by
      intro w
      have hcw : (c (f w)).1 = i.1 := congrArg Fin.val (hf w)
      rcases hfw : f w with y | x
      · rw [hfw] at hcw
        change 0 = i.1 at hcw
        exact False.elim (hi0 hcw.symm)
      · rw [hfw] at hcw
        change x.1 / (n - 1) + 1 = i.1 at hcw
        exact ⟨x, rfl, hcw⟩
    let ψ : W₁ → Fin (n - 1) := fun w ↦
      ⟨((hinr w).choose).1 % (n - 1), Nat.mod_lt _ (by omega)⟩
    have hψ_inj : Function.Injective ψ := by
      intro u v huv
      have hrem : ((hinr u).choose).1 % (n - 1) = ((hinr v).choose).1 % (n - 1) :=
        congrArg Fin.val huv
      have hqu : ((hinr u).choose).1 / (n - 1) + 1 = i.1 := (hinr u).choose_spec.2
      have hqv : ((hinr v).choose).1 / (n - 1) + 1 = i.1 := (hinr v).choose_spec.2
      have hquot : ((hinr u).choose).1 / (n - 1) = ((hinr v).choose).1 / (n - 1) := by omega
      have hxval : ((hinr u).choose).1 = ((hinr v).choose).1 := by
        rw [← Nat.div_add_mod ((hinr u).choose).1 (n - 1),
          ← Nat.div_add_mod ((hinr v).choose).1 (n - 1), hquot, hrem]
      have hxeq : (hinr u).choose = (hinr v).choose := Fin.ext hxval
      have hfu : f u = f v := by
        rw [(hinr u).choose_spec.1, (hinr v).choose_spec.1, hxeq]
      exact f.injective hfu
    have hcard_le : Fintype.card W₁ ≤ Fintype.card (Fin (n - 1)) :=
      Fintype.card_le_of_injective ψ hψ_inj
    rw [hn₁, Fintype.card_fin] at hcard_le
    omega

end EqualOrdersJoin

section ClassSeparation

private lemma exists_fin_of_sep {k : ℕ} {V W₁ W₂ : Type*} [Finite V] [Nonempty V]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (G₀ : SimpleGraph V)
    (hsep : ¬ (G₀.IsVertexRamsey (fun _ : Fin k ↦ H₁) ↔
      G₀.IsVertexRamsey (fun _ : Fin k ↦ H₂))) :
    ∃ (m : ℕ) (G : SimpleGraph (Fin m)), 0 < m ∧
      ¬ (G.IsVertexRamsey (fun _ : Fin k ↦ H₁) ↔
        G.IsVertexRamsey (fun _ : Fin k ↦ H₂)) := by
  let e : Fin (Nat.card V) ≃ V := (Finite.equivFin V).symm
  let hiso : G₀.comap e ≃g G₀ := Iso.comap e G₀
  refine ⟨Nat.card V, G₀.comap e, Nat.card_pos, fun h ↦ hsep ?_⟩
  rwa [← hiso.isVertexRamsey_iff, ← hiso.isVertexRamsey_iff]

/-- For any positive integer `k ≥ 1` and any two non-isomorphic finite nonempty graphs `H₁` and
`H₂`, there exists a finite nonempty graph `G` on `Fin m` (`0 < m`) separating the `k`-color
vertex-Ramsey properties for `H₁` and `H₂`. -/
theorem exists_fin_vertexRamsey_ne {k : ℕ} (hk : 1 ≤ k)
    {W₁ W₂ : Type*} [Finite W₁] [Nonempty W₁] [Finite W₂] [Nonempty W₂]
    (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) (hiso : ¬ Nonempty (H₁ ≃g H₂)) :
    ∃ (m : ℕ) (G : SimpleGraph (Fin m)), 0 < m ∧
      ¬ (G.IsVertexRamsey (fun _ : Fin k ↦ H₁) ↔
        G.IsVertexRamsey (fun _ : Fin k ↦ H₂)) := by
  cases nonempty_fintype W₁
  cases nonempty_fintype W₂
  obtain rfl | hk2 : k = 1 ∨ 2 ≤ k := by omega
  · by_cases h₂₁ : H₂ ⊑ H₁
    · have h₁₂ : ¬ H₁ ⊑ H₂ := fun h₁₂ ↦ hiso (iso_of_isContained_of_isContained h₁₂ h₂₁)
      refine exists_fin_of_sep H₂ (fun hiff ↦ h₁₂ ?_)
      exact (isVertexRamsey_one_iff_isContained H₂ H₁).mp
        (hiff.mpr (isVertexRamsey_one_self H₂))
    · refine exists_fin_of_sep H₁ (fun hiff ↦ h₂₁ ?_)
      exact (isVertexRamsey_one_iff_isContained H₁ H₂).mp
        (hiff.mp (isVertexRamsey_one_self H₁))
  · rcases lt_trichotomy (Nat.card W₁) (Nat.card W₂) with hlt | heq | hgt
    · refine ⟨k * (Nat.card W₁ - 1) + 1, ⊤, by omega, fun hiff ↦ ?_⟩
      exact not_isVertexRamsey_top_fin_of_lt_card hk H₂ Nat.card_pos hlt
        (hiff.mp (isVertexRamsey_top_fin k H₁))
    · by_cases h₁₂ : H₁ ⊑ H₂
      · have h₂₁ : ¬ H₂ ⊑ H₁ := fun h₂₁ ↦ hiso (iso_of_isContained_of_isContained h₁₂ h₂₁)
        let n := Nat.card W₁
        have : Nonempty (W₁ ⊕ Fin ((k - 1) * (n - 1))) :=
          ⟨.inl (Classical.arbitrary W₁)⟩
        refine exists_fin_of_sep (joinTopFin H₁ ((k - 1) * (n - 1))) (fun hiff ↦ ?_)
        exact not_isVertexRamsey_joinTopFin_of_not_isContained hk2 heq.symm rfl h₂₁
          (hiff.mp (isVertexRamsey_joinTopFin H₁ rfl))
      · let n := Nat.card W₁
        have : Nonempty (W₂ ⊕ Fin ((k - 1) * (n - 1))) :=
          ⟨.inl (Classical.arbitrary W₂)⟩
        refine exists_fin_of_sep (joinTopFin H₂ ((k - 1) * (n - 1))) (fun hiff ↦ ?_)
        exact not_isVertexRamsey_joinTopFin_of_not_isContained hk2 rfl heq.symm h₁₂
          (hiff.mpr (isVertexRamsey_joinTopFin H₂ heq.symm))
    · refine ⟨k * (Nat.card W₂ - 1) + 1, ⊤, by omega, fun hiff ↦ ?_⟩
      exact not_isVertexRamsey_top_fin_of_lt_card hk H₁ Nat.card_pos hgt
        (hiff.mpr (isVertexRamsey_top_fin k H₂))

/-- Any two non-isomorphic finite nonempty graphs have distinct `k`-color vertex-Ramsey classes
and distinct finite `k`-color vertex-Ramsey classes for every `k ≥ 1`. -/
theorem vertexRamseyClass_ne {k : ℕ} (hk : 1 ≤ k)
    {W₁ W₂ : Type*} [Finite W₁] [Nonempty W₁] [Finite W₂] [Nonempty W₂]
    (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) (hiso : ¬ Nonempty (H₁ ≃g H₂)) :
    vertexRamseyClass.{u} k H₁ ≠ vertexRamseyClass.{u} k H₂ ∧
      finiteVertexRamseyClass.{u} k H₁ ≠ finiteVertexRamseyClass.{u} k H₂ := by
  obtain ⟨m, G, hm, hsep⟩ := exists_fin_vertexRamsey_ne hk H₁ H₂ hiso
  exact vertexRamseyClass_ne_of_fin_witness hm G hsep

/-- Concrete instantiation: for every `k ≥ 1`, the `2`-vertex edgeless graph `2K₁` and the
`2`-vertex complete graph `K₂` have distinct `k`-color vertex-Ramsey classes and distinct finite
`k`-color vertex-Ramsey classes. -/
theorem vertexRamseyClass_ne_bot_top_fin_two {k : ℕ} (hk : 1 ≤ k) :
    vertexRamseyClass.{u} k (⊥ : SimpleGraph (Fin 2)) ≠
      vertexRamseyClass.{u} k (⊤ : SimpleGraph (Fin 2)) ∧
    finiteVertexRamseyClass.{u} k (⊥ : SimpleGraph (Fin 2)) ≠
      finiteVertexRamseyClass.{u} k (⊤ : SimpleGraph (Fin 2)) := by
  refine vertexRamseyClass_ne hk _ _ ?_
  rintro ⟨e⟩
  have hadj : (⊤ : SimpleGraph (Fin 2)).Adj (e 0) (e 1) := by
    simp [e.injective.ne]
  have hbot : (⊥ : SimpleGraph (Fin 2)).Adj 0 1 := e.map_adj_iff.mp hadj
  simp at hbot

end ClassSeparation

end Papers.arxiv_2610_03704
