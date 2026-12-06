module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Hilal Hama Karim, "Induced
   planar Turán numbers", arXiv:2604.25829, https://arxiv.org/abs/2604.25829. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25829.Defs

import Mathlib.Tactic.Ring

/-!
# Extremal Family $G_k$ for $\Theta_4^{\mathrm{ind}}$-Free Planar Graphs

Defines the recursive graph family `thetaFourExtremalGraph k` (`G_k`, `main.tex:411-538, 567-569`)
on `ThetaFourVert k` (`36 * k + 20` vertices, `96 * k + 48` edges) and proves its vertex count,
edge count, and $\Theta_4^{\mathrm{ind}}$-freeness.

* `shell40Graph`: the 40-vertex one-step building shell consisting of `G_0` (`20` vertices), the
  `16` connector vertices, and the `4` outer corners `{xx, yy, zz, ww}` of `G_{k-1}` forming
  `16` edge-disjoint $K_4$ blocks plus the inner 4-cycle `xx - yy - zz - ww - xx`.
* `g0Graph`: the `20`-vertex base graph $G_0$ (induced on the outer `20` vertices of `shell40Graph`,
  `8` edge-disjoint $K_4$ blocks, `48` edges).
* `ThetaFourVert k`, `thetaFourExtremalGraph k`, `thetaFourOuterCorner k`: inductive recursive
  construction gluing `shell40Graph` onto `G_{k-1}`'s outer 4-cycle `thetaFourOuterCorner (k - 1)`.

## Main declarations

* `shell40Graph`, `g0Graph`, `ThetaFourVert`, `thetaFourOuterCorner`, `thetaFourExtremalGraph`.
* `card_thetaFourVert`, `natCard_thetaFourVert`, `thetaFourExtremalGraph_ncard_edgeSet`.
* `isInducedSubgraphFree_thetaFour_thetaFourExtremalGraph`.

## Source correspondence

Corresponds to `main.tex` (arXiv:2604.25829):
* Figure `\ref{figrTheta4}` (`main.tex:411-538`) and `main.tex:567-569`: `shell40Graph`,
  `g0Graph`, `thetaFourExtremalGraph`, `card_thetaFourVert`,
  `thetaFourExtremalGraph_ncard_edgeSet`,
  `isInducedSubgraphFree_thetaFour_thetaFourExtremalGraph`.

## Formalization notes

None.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2604_25829

section ShellDefinitions

/-- Vertex alias for the 40-vertex one-step shell: `Fin 36` (`G_0` + 16 connector vertices)
disjoint-summed with `Fin 4` (the outer 4-cycle `{xx, yy, zz, ww}` of `G_{k-1}`). -/
abbrev Shell40Vert : Type := Fin 36 ⊕ Fin 4

/-- The 16 edge-disjoint $K_4$ blocks forming the shell `G_k \ (G_{k-1} \ {xx,yy,zz,ww})`
from Figure `\ref{figrTheta4}` (`main.tex:442-529`). -/
@[expose] def shellK4Blocks : List (Shell40Vert × Shell40Vert × Shell40Vert × Shell40Vert) :=
  let svA : Shell40Vert := .inl 0; let svB : Shell40Vert := .inl 1
  let svC : Shell40Vert := .inl 2; let svD : Shell40Vert := .inl 3
  let svX : Shell40Vert := .inl 4; let svY : Shell40Vert := .inl 5
  let svZ : Shell40Vert := .inl 6; let svW : Shell40Vert := .inl 7
  let sva1 : Shell40Vert := .inl 8; let sva2 : Shell40Vert := .inl 9
  let sva3 : Shell40Vert := .inl 10; let svb1 : Shell40Vert := .inl 11
  let svb2 : Shell40Vert := .inl 12; let svb3 : Shell40Vert := .inl 13
  let svc1 : Shell40Vert := .inl 14; let svc2 : Shell40Vert := .inl 15
  let svc3 : Shell40Vert := .inl 16; let svd1 : Shell40Vert := .inl 17
  let svd2 : Shell40Vert := .inl 18; let svd3 : Shell40Vert := .inl 19
  let svaa1 : Shell40Vert := .inl 20; let svaa2 : Shell40Vert := .inl 21
  let svaa3 : Shell40Vert := .inl 22; let svbb1 : Shell40Vert := .inl 23
  let svbb2 : Shell40Vert := .inl 24; let svbb3 : Shell40Vert := .inl 25
  let svcc1 : Shell40Vert := .inl 26; let svcc2 : Shell40Vert := .inl 27
  let svcc3 : Shell40Vert := .inl 28; let svdd1 : Shell40Vert := .inl 29
  let svdd2 : Shell40Vert := .inl 30; let svdd3 : Shell40Vert := .inl 31
  let svxx1 : Shell40Vert := .inl 32; let svyy1 : Shell40Vert := .inl 33
  let svzz1 : Shell40Vert := .inl 34; let svww1 : Shell40Vert := .inl 35
  let svxx : Shell40Vert := .inr 0; let svyy : Shell40Vert := .inr 1
  let svzz : Shell40Vert := .inr 2; let svww : Shell40Vert := .inr 3
  [ (svA, svB, sva1, sva2), (svX, svY, sva2, sva3),
    (svB, svC, svb2, svb3), (svY, svZ, svb1, svb2),
    (svC, svD, svc2, svc3), (svZ, svW, svc1, svc2),
    (svA, svD, svd1, svd2), (svX, svW, svd2, svd3),
    (svX, svaa1, svaa2, svaa3), (svY, svbb1, svbb2, svbb3),
    (svZ, svcc1, svcc2, svcc3), (svW, svdd1, svdd2, svdd3),
    (svxx, svxx1, svaa1, svbb1), (svyy, svyy1, svbb2, svcc2),
    (svzz, svzz1, svcc1, svdd1), (svww, svww1, svaa2, svdd2) ]

/-- Six oriented pairs of a 4-tuple forming a $K_4$ block. -/
@[expose] def k4Pairs (a b c d : Shell40Vert) : List (Shell40Vert × Shell40Vert) :=
  [(a, b), (a, c), (a, d), (b, c), (b, d), (c, d)]

/-- Definitional expansion of `k4Pairs`. -/
theorem k4Pairs_def (a b c d : Shell40Vert) :
    k4Pairs a b c d = [(a, b), (a, c), (a, d), (b, c), (b, d), (c, d)] := rfl

/-- Four oriented edges of the inner 4-cycle `{xx, yy, zz, ww}` of `shell40Graph`. -/
@[expose] def inner4Pairs : List (Shell40Vert × Shell40Vert) :=
  [(.inr 0, .inr 1), (.inr 1, .inr 2), (.inr 2, .inr 3), (.inr 3, .inr 0)]

/-- Definitional expansion of `inner4Pairs`. -/
theorem inner4Pairs_def :
    inner4Pairs = [(.inr 0, .inr 1), (.inr 1, .inr 2), (.inr 2, .inr 3), (.inr 3, .inr 0)] := rfl

/-- Canonical 100-element directed edge list of `shell40Graph` (`96` block edges plus `4` inner
4-cycle edges). -/
@[expose] def shell40DirEdges : List (Shell40Vert × Shell40Vert) :=
  shellK4Blocks.flatMap (fun (a, b, c, d) ↦ k4Pairs a b c d) ++ inner4Pairs

/-- Definitional expansion of `shell40DirEdges`. -/
theorem shell40DirEdges_def :
    shell40DirEdges =
      shellK4Blocks.flatMap (fun (a, b, c, d) ↦ k4Pairs a b c d) ++ inner4Pairs := rfl

/-- Boolean adjacency function on `Shell40Vert`: two vertices are adjacent iff `(u, v)` or `(v, u)`
appears in `shell40DirEdges`. -/
@[expose] def shell40AdjB (u v : Shell40Vert) : Bool :=
  shell40DirEdges.any fun p ↦ (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)

private lemma shell40AdjB_symm {u v : Shell40Vert} : shell40AdjB u v = shell40AdjB v u := by
  simp only [shell40AdjB, Bool.or_comm]

private lemma shell40DirEdges_irrefl :
    shell40DirEdges.all (fun p ↦ p.1 != p.2) = true := by
  decide

private lemma shell40AdjB_self (u : Shell40Vert) : shell40AdjB u u = false := by
  rw [Bool.eq_false_iff]
  intro h
  simp only [shell40AdjB, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨p, hp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
  · have hirr := (List.all_eq_true.mp shell40DirEdges_irrefl) p hp
    simp only [bne_iff_ne, ne_eq] at hirr
    exact hirr (h1.trans h2.symm)

/-- The 40-vertex one-step building shell graph (`G_0` + 16 connector vertices + inner 4-cycle
`{xx, yy, zz, ww}`). -/
@[expose] def shell40Graph : SimpleGraph Shell40Vert where
  Adj u v := shell40AdjB u v = true
  symm := ⟨fun _ _ h ↦ by rwa [shell40AdjB_symm]⟩
  loopless := ⟨fun _ h ↦ by simp [shell40AdjB_self] at h⟩

/-- Definitional expansion of `shell40Graph.Adj`. -/
theorem shell40Graph_def : shell40Graph.Adj = fun u v ↦ shell40AdjB u v = true := rfl

instance instDecidableRelShell40GraphAdj : DecidableRel shell40Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (shell40AdjB u v = true))

@[simp]
theorem shell40Graph_adj (u v : Shell40Vert) : shell40Graph.Adj u v ↔ shell40AdjB u v = true :=
  Iff.rfl

/-- Structural equivalence between `shell40Graph.Adj u v` and membership of `(u, v)` or `(v, u)`
in `shell40DirEdges`. -/
theorem shell40Graph_adj_iff_mem_dirEdges (u v : Shell40Vert) :
    shell40Graph.Adj u v ↔ (u, v) ∈ shell40DirEdges ∨ (v, u) ∈ shell40DirEdges := by
  simp only [shell40Graph_adj, shell40AdjB, List.any_eq_true, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨a, b⟩, hab, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl hab
    · exact Or.inr hab
  · rintro (h | h)
    · exact ⟨(u, v), h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(v, u), h, Or.inr ⟨rfl, rfl⟩⟩


/-- The 20-vertex base graph $G_0$ (`main.tex:411-459`), induced on the first 20 vertices of
`shell40Graph`. -/
@[expose] def g0Graph : SimpleGraph (Fin 20) where
  Adj u v := shell40Graph.Adj (.inl (Fin.castLE (by decide) u)) (.inl (Fin.castLE (by decide) v))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ shell40Graph.loopless.irrefl _ h⟩

/-- Definitional expansion of `g0Graph.Adj`. -/
theorem g0Graph_def :
    g0Graph.Adj = fun u v ↦
      shell40Graph.Adj (.inl (Fin.castLE (by decide) u)) (.inl (Fin.castLE (by decide) v)) :=
  rfl

instance instDecidableRelG0GraphAdj : DecidableRel g0Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    (shell40Graph.Adj (.inl (Fin.castLE (by decide) u)) (.inl (Fin.castLE (by decide) v))))

@[simp]
theorem g0Graph_adj (u v : Fin 20) :
    g0Graph.Adj u v ↔
      shell40Graph.Adj (.inl (Fin.castLE (by decide) u)) (.inl (Fin.castLE (by decide) v)) :=
  Iff.rfl

end ShellDefinitions

section RecursiveFamily

/-- Recursive vertex type `ThetaFourVert k` of `G_k`, having `36 * k + 20` vertices. -/
@[expose] def ThetaFourVert : ℕ → Type
  | 0 => Fin 20
  | k + 1 => Fin 36 ⊕ ThetaFourVert k

instance instFintypeThetaFourVert (k : ℕ) : Fintype (ThetaFourVert k) := by
  induction k with
  | zero => exact inferInstanceAs (Fintype (Fin 20))
  | succ k ih =>
    let _ := ih
    exact inferInstanceAs (Fintype (Fin 36 ⊕ ThetaFourVert k))

instance instDecidableEqThetaFourVert (k : ℕ) : DecidableEq (ThetaFourVert k) := by
  induction k with
  | zero => exact inferInstanceAs (DecidableEq (Fin 20))
  | succ k ih =>
    let _ := ih
    exact inferInstanceAs (DecidableEq (Fin 36 ⊕ ThetaFourVert k))

theorem card_thetaFourVert (k : ℕ) : Fintype.card (ThetaFourVert k) = 36 * k + 20 := by
  induction k with
  | zero => change Fintype.card (Fin 20) = 20; simp
  | succ k ih =>
    change Fintype.card (Fin 36 ⊕ ThetaFourVert k) = 36 * (k + 1) + 20
    rw [Fintype.card_sum, Fintype.card_fin, ih]
    omega

theorem natCard_thetaFourVert (k : ℕ) : Nat.card (ThetaFourVert k) = 36 * k + 20 := by
  rw [Nat.card_eq_fintype_card, card_thetaFourVert]

/-- The four outer corner vertices `{A, B, C, D}` of `ThetaFourVert k`. -/
@[expose] def thetaFourOuterCorner : (k : ℕ) → Fin 4 → ThetaFourVert k
  | 0, j => Fin.castLE (by decide) j
  | _ + 1, j => .inl (Fin.castLE (by decide) j)

@[simp]
theorem thetaFourOuterCorner_zero (j : Fin 4) :
    thetaFourOuterCorner 0 j = Fin.castLE (by decide) j := rfl

@[simp]
theorem thetaFourOuterCorner_succ (k : ℕ) (j : Fin 4) :
    thetaFourOuterCorner (k + 1) j = .inl (Fin.castLE (by decide) j) := rfl

theorem thetaFourOuterCorner_injective (k : ℕ) :
    Function.Injective (thetaFourOuterCorner k) := by
  cases k with
  | zero => intro i j hij; exact Fin.castLE_injective (by decide) hij
  | succ k => intro i j hij; exact Fin.castLE_injective (by decide) (Sum.inl_injective hij)

/-- The $\Theta_4^{\mathrm{ind}}$-free extremal graph family `G_k` (`main.tex:411-538, 567-569`). -/
@[expose] def thetaFourExtremalGraph : (k : ℕ) → SimpleGraph (ThetaFourVert k)
  | 0 => g0Graph
  | k + 1 =>
    { Adj := fun u v ↦ match u, v with
        | .inl u', .inl v' => shell40Graph.Adj (.inl u') (.inl v')
        | .inl u', .inr y =>
          ∃ j : Fin 4, y = thetaFourOuterCorner k j ∧ shell40Graph.Adj (.inl u') (.inr j)
        | .inr x, .inl v' =>
          ∃ j : Fin 4, x = thetaFourOuterCorner k j ∧ shell40Graph.Adj (.inr j) (.inl v')
        | .inr x, .inr y => (thetaFourExtremalGraph k).Adj x y
      symm := ⟨by
        rintro (u | x) (v | y) h
        · exact h.symm
        · rcases h with ⟨j, hy, hadj⟩; exact ⟨j, hy, hadj.symm⟩
        · rcases h with ⟨j, hx, hadj⟩; exact ⟨j, hx, hadj.symm⟩
        · exact h.symm⟩
      loopless := ⟨by
        rintro (u | x) h
        · exact shell40Graph.loopless.irrefl (.inl u) h
        · exact (thetaFourExtremalGraph k).loopless.irrefl x h⟩ }

instance instDecidableRelThetaFourExtremalGraphAdj (k : ℕ) :
    DecidableRel (thetaFourExtremalGraph k).Adj := by
  induction k with
  | zero => exact instDecidableRelG0GraphAdj
  | succ k ih =>
    let _ := ih
    rintro (u | x) (v | y)
    · exact inferInstanceAs (Decidable (shell40Graph.Adj (.inl u) (.inl v)))
    · exact inferInstanceAs (Decidable
        (∃ j : Fin 4, y = thetaFourOuterCorner k j ∧ shell40Graph.Adj (.inl u) (.inr j)))
    · exact inferInstanceAs (Decidable
        (∃ j : Fin 4, x = thetaFourOuterCorner k j ∧ shell40Graph.Adj (.inr j) (.inl v)))
    · exact ih x y

@[simp]
theorem thetaFourExtremalGraph_zero_adj (u v : Fin 20) :
    (thetaFourExtremalGraph 0).Adj u v ↔ g0Graph.Adj u v := Iff.rfl

@[simp]
theorem thetaFourExtremalGraph_succ_adj_inl_inl (k : ℕ) (u v : Fin 36) :
    (thetaFourExtremalGraph (k + 1)).Adj (.inl u) (.inl v) ↔
      shell40Graph.Adj (.inl u) (.inl v) := Iff.rfl

@[simp]
theorem thetaFourExtremalGraph_succ_adj_inl_inr (k : ℕ) (u : Fin 36) (y : ThetaFourVert k) :
    (thetaFourExtremalGraph (k + 1)).Adj (.inl u) (.inr y) ↔
      ∃ j : Fin 4, y = thetaFourOuterCorner k j ∧ shell40Graph.Adj (.inl u) (.inr j) := Iff.rfl

@[simp]
theorem thetaFourExtremalGraph_succ_adj_inr_inl (k : ℕ) (x : ThetaFourVert k) (v : Fin 36) :
    (thetaFourExtremalGraph (k + 1)).Adj (.inr x) (.inl v) ↔
      ∃ j : Fin 4, x = thetaFourOuterCorner k j ∧ shell40Graph.Adj (.inr j) (.inl v) := Iff.rfl

@[simp]
theorem thetaFourExtremalGraph_succ_adj_inr_inr (k : ℕ) (x y : ThetaFourVert k) :
    (thetaFourExtremalGraph (k + 1)).Adj (.inr x) (.inr y) ↔
      (thetaFourExtremalGraph k).Adj x y := Iff.rfl

theorem thetaFourOuterCorner_adj_iff (k : ℕ) (i j : Fin 4) :
    (thetaFourExtremalGraph k).Adj (thetaFourOuterCorner k i) (thetaFourOuterCorner k j) ↔
      (cycleGraph 4).Adj i j := by
  cases k with
  | zero =>
    change g0Graph.Adj (Fin.castLE (by decide) i) (Fin.castLE (by decide) j) ↔
      (cycleGraph 4).Adj i j
    fin_cases i <;> fin_cases j <;> decide
  | succ k =>
    change shell40Graph.Adj (.inl (Fin.castLE (by decide) i)) (.inl (Fin.castLE (by decide) j)) ↔
      (cycleGraph 4).Adj i j
    fin_cases i <;> fin_cases j <;> decide

/-- Induced subgraph embedding of `shell40Graph` into `thetaFourExtremalGraph (k + 1)`. -/
def shell40Embedding (k : ℕ) : shell40Graph ↪g thetaFourExtremalGraph (k + 1) where
  toFun
    | .inl u => .inl u
    | .inr j => .inr (thetaFourOuterCorner k j)
  inj' := by
    rintro (u | i) (v | j) h
    · exact congrArg Sum.inl (Sum.inl_injective h)
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · exact congrArg Sum.inr (thetaFourOuterCorner_injective k (Sum.inr_injective h))
  map_rel_iff' := by
    rintro (u | i) (v | j)
    · change (thetaFourExtremalGraph (k + 1)).Adj (.inl u) (.inl v) ↔
        shell40Graph.Adj (.inl u) (.inl v)
      exact thetaFourExtremalGraph_succ_adj_inl_inl k u v
    · change (thetaFourExtremalGraph (k + 1)).Adj (.inl u) (.inr (thetaFourOuterCorner k j)) ↔
        shell40Graph.Adj (.inl u) (.inr j)
      rw [thetaFourExtremalGraph_succ_adj_inl_inr]
      exact ⟨fun ⟨j', hj', hadj⟩ ↦ by rwa [thetaFourOuterCorner_injective k hj'],
        fun hadj ↦ ⟨j, rfl, hadj⟩⟩
    · change (thetaFourExtremalGraph (k + 1)).Adj (.inr (thetaFourOuterCorner k i)) (.inl v) ↔
        shell40Graph.Adj (.inr i) (.inl v)
      rw [thetaFourExtremalGraph_succ_adj_inr_inl]
      exact ⟨fun ⟨i', hi', hadj⟩ ↦ by rwa [thetaFourOuterCorner_injective k hi'],
        fun hadj ↦ ⟨i, rfl, hadj⟩⟩
    · change (thetaFourExtremalGraph (k + 1)).Adj (.inr (thetaFourOuterCorner k i))
          (.inr (thetaFourOuterCorner k j)) ↔ shell40Graph.Adj (.inr i) (.inr j)
      rw [thetaFourExtremalGraph_succ_adj_inr_inr, thetaFourOuterCorner_adj_iff]
      fin_cases i <;> fin_cases j <;> decide

@[simp]
theorem shell40Embedding_inl (k : ℕ) (u : Fin 36) :
    shell40Embedding k (.inl u) = .inl u := by rfl

@[simp]
theorem shell40Embedding_inr (k : ℕ) (j : Fin 4) :
    shell40Embedding k (.inr j) = .inr (thetaFourOuterCorner k j) := by rfl

end RecursiveFamily

section EdgeCount

private def toG0Vert? : Shell40Vert → Option (Fin 20)
  | .inl i => if h : i.1 < 20 then some ⟨i.1, h⟩ else none
  | .inr _ => none

private lemma toG0Vert_castLE (a : Fin 20) (h : 20 ≤ 36) :
    toG0Vert? (.inl (Fin.castLE h a)) = some a := by
  simp [toG0Vert?, a.isLt]

private def g0DirEdges : List (Fin 20 × Fin 20) :=
  shell40DirEdges.filterMap fun p ↦
    match toG0Vert? p.1, toG0Vert? p.2 with
    | some u, some v => some (u, v)
    | _, _ => none

private def g0Sym2Code : Sym2 (Fin 20) → ℕ :=
  Sym2.lift ⟨fun u v ↦ min u.1 v.1 * 20 + max u.1 v.1,
    fun u v ↦ by simp only [min_comm, max_comm]⟩

private lemma g0Graph_card_edgeFinset : g0Graph.edgeFinset.card = 48 := by
  classical
  let L : List (Sym2 (Fin 20)) := g0DirEdges.map fun p ↦ s(p.1, p.2)
  have hmem : ∀ u v : Fin 20, s(u, v) ∈ L ↔ g0Graph.Adj u v := by
    intro u v
    rw [g0Graph_adj, shell40Graph_adj_iff_mem_dirEdges]
    have hback : ∀ (x : Shell40Vert) (a : Fin 20),
        toG0Vert? x = some a → x = .inl (Fin.castLE (by decide) a) := by
      rintro (i | j) a hx
      · simp only [toG0Vert?] at hx
        split_ifs at hx with h
        obtain rfl := Option.some.inj hx; exact congrArg Sum.inl (Fin.ext rfl)
      · simp [toG0Vert?] at hx
    simp only [L, List.mem_map, Prod.exists, Sym2.eq_iff, g0DirEdges, List.mem_filterMap]
    constructor
    · rintro ⟨a, b, ⟨x, y, hxy, hmatch⟩, hab⟩
      cases hx : toG0Vert? x <;> cases hy : toG0Vert? y <;>
        simp only [hx, hy, Option.some.injEq, reduceCtorEq] at hmatch
      obtain ⟨rfl, rfl⟩ := hmatch
      obtain rfl := hback x _ hx; obtain rfl := hback y _ hy
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [left; right] <;> exact hxy
    · rintro (h | h)
      · exact ⟨u, v, ⟨.inl (Fin.castLE (by decide) u), .inl (Fin.castLE (by decide) v),
          h, by simp [toG0Vert_castLE]⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨v, u, ⟨.inl (Fin.castLE (by decide) v), .inl (Fin.castLE (by decide) u),
          h, by simp [toG0Vert_castLE]⟩, Or.inr ⟨rfl, rfl⟩⟩
  have hfin : g0Graph.edgeFinset = L.toFinset := by
    ext e; induction e using Sym2.ind with | _ u v => simp [List.mem_toFinset, hmem]
  have hcodes : (g0DirEdges.map fun p ↦ min p.1.1 p.2.1 * 20 + max p.1.1 p.2.1).Nodup := by
    decide
  have hmap : L.map g0Sym2Code =
      g0DirEdges.map fun p ↦ min p.1.1 p.2.1 * 20 + max p.1.1 p.2.1 := by
    simp [L, g0Sym2Code]
  have hnodup : L.Nodup := List.Nodup.of_map g0Sym2Code (hmap ▸ hcodes)
  have hlen : g0DirEdges.length = 48 := by decide
  rw [hfin, List.toFinset_card_of_nodup hnodup, List.length_map, hlen]

private def toFin36? : Shell40Vert → Option (Fin 36)
  | .inl i => some i
  | .inr _ => none

private def shell36DirEdges : List (Fin 36 × Fin 36) :=
  shell40DirEdges.filterMap fun p ↦
    match toFin36? p.1, toFin36? p.2 with
    | some u, some v => some (u, v)
    | _, _ => none

private def shell36Sym2Code : Sym2 (Fin 36) → ℕ :=
  Sym2.lift ⟨fun u v ↦ min u.1 v.1 * 36 + max u.1 v.1,
    fun u v ↦ by simp only [min_comm, max_comm]⟩

private lemma shell36_card_edgeFinset :
    (shell40Graph.comap (Sum.inl : Fin 36 → Shell40Vert)).edgeFinset.card = 84 := by
  classical
  let L : List (Sym2 (Fin 36)) := shell36DirEdges.map fun p ↦ s(p.1, p.2)
  have hmem : ∀ u v : Fin 36, s(u, v) ∈ L ↔ shell40Graph.Adj (.inl u) (.inl v) := by
    intro u v
    rw [shell40Graph_adj_iff_mem_dirEdges]
    have hback : ∀ (x : Shell40Vert) (a : Fin 36), toFin36? x = some a → x = .inl a := by
      rintro (i | j) a hx
      · exact congrArg Sum.inl (Option.some.inj hx)
      · simp [toFin36?] at hx
    simp only [L, List.mem_map, Prod.exists, Sym2.eq_iff, shell36DirEdges, List.mem_filterMap]
    constructor
    · rintro ⟨a, b, ⟨x, y, hxy, hmatch⟩, hab⟩
      cases hx : toFin36? x <;> cases hy : toFin36? y <;>
        simp only [hx, hy, Option.some.injEq, reduceCtorEq] at hmatch
      obtain ⟨rfl, rfl⟩ := hmatch
      obtain rfl := hback x _ hx; obtain rfl := hback y _ hy
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [left; right] <;> exact hxy
    · rintro (h | h)
      · exact ⟨u, v, ⟨.inl u, .inl v, h, by simp [toFin36?]⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨v, u, ⟨.inl v, .inl u, h, by simp [toFin36?]⟩, Or.inr ⟨rfl, rfl⟩⟩
  have hfin : (shell40Graph.comap (Sum.inl : Fin 36 → Shell40Vert)).edgeFinset = L.toFinset := by
    ext e; induction e using Sym2.ind with | _ u v => simp [List.mem_toFinset, hmem]
  have hcodes : (shell36DirEdges.map fun p ↦ min p.1.1 p.2.1 * 36 + max p.1.1 p.2.1).Nodup := by
    decide
  have hmap : L.map shell36Sym2Code =
      shell36DirEdges.map fun p ↦ min p.1.1 p.2.1 * 36 + max p.1.1 p.2.1 := by
    simp [L, shell36Sym2Code]
  have hnodup : L.Nodup := List.Nodup.of_map shell36Sym2Code (hmap ▸ hcodes)
  have hlen : shell36DirEdges.length = 84 := by decide
  rw [hfin, List.toFinset_card_of_nodup hnodup, List.length_map, hlen]

private def crossDirEdges : List (Fin 36 × Fin 4) :=
  shell40DirEdges.filterMap fun p ↦
    match p with
    | (.inl u, .inr j) => some (u, j)
    | (.inr j, .inl u) => some (u, j)
    | _ => none

private lemma shell40_cross_card :
    ((Finset.univ : Finset (Fin 36 × Fin 4)).filter
      fun p ↦ shell40Graph.Adj (.inl p.1) (.inr p.2)).card = 12 := by
  have hfin : ((Finset.univ : Finset (Fin 36 × Fin 4)).filter
      fun p ↦ shell40Graph.Adj (.inl p.1) (.inr p.2)) = crossDirEdges.toFinset := by
    ext ⟨u, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
      shell40Graph_adj_iff_mem_dirEdges, crossDirEdges, List.mem_filterMap]
    constructor
    · rintro (h | h)
      · exact ⟨(.inl u, .inr j), h, rfl⟩
      · exact ⟨(.inr j, .inl u), h, rfl⟩
    · rintro ⟨⟨a | a, b | b⟩, hab, hmatch⟩
      · simp at hmatch
      · obtain ⟨rfl, rfl⟩ := Option.some.inj hmatch; exact Or.inl hab
      · obtain ⟨rfl, rfl⟩ := Option.some.inj hmatch; exact Or.inr hab
      · simp at hmatch
  have hnodup : crossDirEdges.Nodup := by decide
  have hlen : crossDirEdges.length = 12 := by decide
  rw [hfin, List.toFinset_card_of_nodup hnodup, hlen]

theorem thetaFourExtremalGraph_ncard_edgeSet (k : ℕ) :
    (thetaFourExtremalGraph k).edgeSet.ncard = 96 * k + 48 := by
  induction k with
  | zero =>
    change g0Graph.edgeSet.ncard = 48
    classical
    rw [← g0Graph.coe_edgeFinset, Set.ncard_coe_finset, g0Graph_card_edgeFinset]
  | succ k ih =>
    classical
    let G : SimpleGraph (Fin 36 ⊕ ThetaFourVert k) := thetaFourExtremalGraph (k + 1)
    change G.edgeSet.ncard = 96 * (k + 1) + 48
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
    let f1 : Sym2 (Fin 36) → Sym2 (Fin 36 ⊕ ThetaFourVert k) := Sym2.map Sum.inl
    let f2 : (Fin 36 × Fin 4) → Sym2 (Fin 36 ⊕ ThetaFourVert k) :=
      fun p ↦ s(.inl p.1, .inr (thetaFourOuterCorner k p.2))
    let f3 : Sym2 (ThetaFourVert k) → Sym2 (Fin 36 ⊕ ThetaFourVert k) := Sym2.map Sum.inr
    let S1 := (shell40Graph.comap (Sum.inl : Fin 36 → Shell40Vert)).edgeFinset.image f1
    let S2 := ((Finset.univ : Finset (Fin 36 × Fin 4)).filter
      fun p ↦ shell40Graph.Adj (.inl p.1) (.inr p.2)).image f2
    let S3 := (thetaFourExtremalGraph k).edgeFinset.image f3
    have hS1 : ∀ a b : Fin 36 ⊕ ThetaFourVert k, s(a, b) ∈ S1 ↔
        ∃ u v : Fin 36, a = .inl u ∧ b = .inl v ∧ shell40Graph.Adj (.inl u) (.inl v) := by
      intro a b
      simp only [S1, f1, Finset.mem_image, mem_edgeFinset]
      constructor
      · rintro ⟨e', he', hee'⟩
        induction e' using Sym2.ind with | _ u' v' =>
        rw [Sym2.map_mk, Sym2.eq_iff] at hee'
        rcases hee' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨u', v', rfl, rfl, he'⟩
        · exact ⟨v', u', rfl, rfl, he'.symm⟩
      · rintro ⟨u, v, rfl, rfl, h⟩; exact ⟨s(u, v), h, rfl⟩
    have hS2 : ∀ a b : Fin 36 ⊕ ThetaFourVert k, s(a, b) ∈ S2 ↔
        (∃ u j, a = .inl u ∧ b = .inr (thetaFourOuterCorner k j) ∧
          shell40Graph.Adj (.inl u) (.inr j)) ∨
        (∃ u j, a = .inr (thetaFourOuterCorner k j) ∧ b = .inl u ∧
          shell40Graph.Adj (.inl u) (.inr j)) := by
      intro a b
      simp only [S2, f2, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨u, j⟩, hp, hpe⟩
        rw [Sym2.eq_iff] at hpe
        rcases hpe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨u, j, rfl, rfl, hp⟩
        · exact Or.inr ⟨u, j, rfl, rfl, hp⟩
      · rintro (⟨u, j, rfl, rfl, h⟩ | ⟨u, j, rfl, rfl, h⟩)
        · exact ⟨(u, j), h, rfl⟩
        · exact ⟨(u, j), h, Sym2.eq_swap⟩
    have hS3 : ∀ a b : Fin 36 ⊕ ThetaFourVert k, s(a, b) ∈ S3 ↔
        ∃ x y : ThetaFourVert k, a = .inr x ∧ b = .inr y ∧ (thetaFourExtremalGraph k).Adj x y := by
      intro a b
      simp only [S3, f3, Finset.mem_image, mem_edgeFinset]
      constructor
      · rintro ⟨e', he', hee'⟩
        induction e' using Sym2.ind with | _ x' y' =>
        rw [Sym2.map_mk, Sym2.eq_iff] at hee'
        rcases hee' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨x', y', rfl, rfl, he'⟩
        · exact ⟨y', x', rfl, rfl, he'.symm⟩
      · rintro ⟨x, y, rfl, rfl, h⟩; exact ⟨s(x, y), h, rfl⟩
    have hpart : G.edgeFinset = S1 ∪ S2 ∪ S3 := by
      ext e; induction e using Sym2.ind with | _ a b =>
      simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_union]
      rw [hS1, hS2, hS3]
      rcases a with u | x <;> rcases b with v | y <;> constructor
      · exact fun h ↦ Or.inl (Or.inl ⟨u, v, rfl, rfl, h⟩)
      · rintro ((⟨u', v', h1, h2, h⟩ | (⟨_, _, _, h2, _⟩ | ⟨_, _, h1, _, _⟩)) | ⟨_, _, h1, _, _⟩)
        · obtain rfl := Sum.inl_injective h1; obtain rfl := Sum.inl_injective h2; exact h
        · simp at h2
        · simp at h1
        · simp at h1
      · rintro ⟨j, rfl, h⟩; exact Or.inl (Or.inr (Or.inl ⟨u, j, rfl, rfl, h⟩))
      · rintro ((⟨_, _, _, h2, _⟩ | (⟨u', j, h1, h2, h⟩ | ⟨_, _, h1, _, _⟩)) | ⟨_, _, h1, _, _⟩)
        · simp at h2
        · obtain rfl := Sum.inl_injective h1; obtain rfl := Sum.inr_injective h2; exact ⟨j, rfl, h⟩
        · simp at h1
        · simp at h1
      · rintro ⟨j, rfl, h⟩; exact Or.inl (Or.inr (Or.inr ⟨v, j, rfl, rfl, h.symm⟩))
      · rintro ((⟨_, _, h1, _, _⟩ | (⟨_, _, h1, _, _⟩ | ⟨v', j, h1, h2, h⟩)) | ⟨_, _, _, h2, _⟩)
        · simp at h1
        · simp at h1
        · obtain rfl := Sum.inr_injective h1; obtain rfl := Sum.inl_injective h2
          exact ⟨j, rfl, h.symm⟩
        · simp at h2
      · exact fun h ↦ Or.inr ⟨x, y, rfl, rfl, h⟩
      · rintro ((⟨_, _, h1, _, _⟩ | (⟨_, _, h1, _, _⟩ | ⟨_, _, _, h2, _⟩)) | ⟨x', y', h1, h2, h⟩)
        · simp at h1
        · simp at h1
        · simp at h2
        · obtain rfl := Sum.inr_injective h1; obtain rfl := Sum.inr_injective h2; exact h
    have hd12 : Disjoint S1 S2 := by
      refine Finset.disjoint_left.mpr fun e h1 h2 ↦ ?_
      induction e using Sym2.ind with | _ a b =>
      rw [hS1] at h1; rw [hS2] at h2
      obtain ⟨u, v, rfl, rfl, _⟩ := h1
      rcases h2 with ⟨_, _, _, h, _⟩ | ⟨_, _, h, _, _⟩ <;> simp at h
    have hd123 : Disjoint (S1 ∪ S2) S3 := by
      refine Finset.disjoint_left.mpr fun e h12 h3 ↦ ?_
      induction e using Sym2.ind with | _ a b =>
      rw [hS3] at h3
      obtain ⟨x, y, rfl, rfl, _⟩ := h3
      rcases Finset.mem_union.mp h12 with h1 | h2
      · rw [hS1] at h1; obtain ⟨_, _, h, _, _⟩ := h1; simp at h
      · rw [hS2] at h2
        rcases h2 with ⟨_, _, h, _, _⟩ | ⟨_, _, _, h, _⟩ <;> simp at h
    have hf1 : Function.Injective f1 := Sym2.map.injective Sum.inl_injective
    have hf2 : Function.Injective f2 := by
      rintro ⟨u₁, j₁⟩ ⟨u₂, j₂⟩ h
      simp only [f2] at h; rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (Sum.inl_injective h1)
          (thetaFourOuterCorner_injective k (Sum.inr_injective h2))
      · simp at h1
    have hf3 : Function.Injective f3 := Sym2.map.injective Sum.inr_injective
    rw [hpart, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12,
      Finset.card_image_of_injective _ hf1, Finset.card_image_of_injective _ hf2,
      Finset.card_image_of_injective _ hf3, shell36_card_edgeFinset, shell40_cross_card,
      ← (thetaFourExtremalGraph k).coe_edgeFinset, Set.ncard_coe_finset] at *
    omega

theorem thetaFourExtremalGraph_card_edgeFinset (k : ℕ) :
    (thetaFourExtremalGraph k).edgeFinset.card = 96 * k + 48 := by
  classical
  rw [← Set.ncard_coe_finset, (thetaFourExtremalGraph k).coe_edgeFinset,
    thetaFourExtremalGraph_ncard_edgeSet k]

end EdgeCount

section ThetaFourFree

private def shell40Neighbors (v : Shell40Vert) : List Shell40Vert :=
  shell40DirEdges.filterMap fun (x, y) ↦
    if x == v then some y else if y == v then some x else none

private lemma mem_shell40Neighbors_iff (u v : Shell40Vert) :
    v ∈ shell40Neighbors u ↔ shell40Graph.Adj u v := by
  rw [shell40Graph_adj_iff_mem_dirEdges, shell40Neighbors, List.mem_filterMap]
  constructor
  · rintro ⟨⟨x, y⟩, hxy, hres⟩
    rcases eq_or_ne x u with rfl | hxu
    · simp only [beq_self_eq_true, ite_true, Option.some.injEq] at hres
      subst hres; exact Or.inl hxy
    · rcases eq_or_ne y u with rfl | hyu
      · simp only [beq_iff_eq, hxu, ite_false, beq_self_eq_true, ite_true,
          Option.some.injEq] at hres
        subst hres; exact Or.inr hxy
      · simp [beq_iff_eq, hxu, hyu] at hres
  · rintro (h | h)
    · exact ⟨(u, v), h, by simp⟩
    · refine ⟨(v, u), h, ?_⟩
      rcases eq_or_ne v u with rfl | hvu
      · simp
      · simp [beq_iff_eq, hvu]

private lemma shell40_dirEdges_common_nb_adj_true :
    (shell40DirEdges.all fun (a, c) ↦
      let na := shell40Neighbors a
      let nc := shell40Neighbors c
      let cn := na.filter (fun w ↦ w ∈ nc)
      cn.all fun b ↦
        let nb := shell40Neighbors b
        cn.all fun d ↦ b == d || d ∈ nb) = true := by
  decide

private lemma shell40Graph_isInducedSubgraphFree_thetaFour :
    shell40Graph.IsInducedSubgraphFree thetaFourGraph := by
  rw [isInducedSubgraphFree_thetaFourGraph_iff]
  have aux : ∀ ⦃a c b d : Shell40Vert⦄, (a, c) ∈ shell40DirEdges →
      b ≠ d → shell40Graph.Adj a b → shell40Graph.Adj c b →
      shell40Graph.Adj a d → shell40Graph.Adj c d → shell40Graph.Adj b d := by
    intro a c b d hac hbd hab hcb had hcd
    have hall := (List.all_eq_true.mp shell40_dirEdges_common_nb_adj_true) (a, c) hac
    dsimp only at hall
    have hb_cn : b ∈ (shell40Neighbors a).filter (fun w ↦ w ∈ shell40Neighbors c) := by
      simp only [List.mem_filter, decide_eq_true_eq, mem_shell40Neighbors_iff]
      exact ⟨hab, hcb⟩
    have hd_cn : d ∈ (shell40Neighbors a).filter (fun w ↦ w ∈ shell40Neighbors c) := by
      simp only [List.mem_filter, decide_eq_true_eq, mem_shell40Neighbors_iff]
      exact ⟨had, hcd⟩
    have hres := (List.all_eq_true.mp ((List.all_eq_true.mp hall) b hb_cn)) d hd_cn
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, mem_shell40Neighbors_iff] at hres
    exact hres.resolve_left hbd
  intro a c b d hac hbd hab hcb had hcd
  rw [shell40Graph_adj_iff_mem_dirEdges] at hac
  rcases hac with hac | hca
  · exact aux hac hbd hab hcb had hcd
  · exact aux hca hbd hcb hab hcd had

private lemma g0Graph_isInducedSubgraphFree_thetaFour :
    g0Graph.IsInducedSubgraphFree thetaFourGraph := by
  let f : g0Graph ↪g shell40Graph :=
    { toFun := fun u ↦ .inl (Fin.castLE (by decide) u)
      inj' := fun _ _ h ↦ Fin.castLE_injective (by decide) (Sum.inl_injective h)
      map_rel_iff' := Iff.rfl }
  exact fun ⟨e⟩ ↦ shell40Graph_isInducedSubgraphFree_thetaFour ⟨e.trans f⟩

private lemma shell40_unique_inr_check :
    ((List.finRange 36).all fun u ↦
      let ns := shell40Neighbors (.inl u)
      (List.finRange 4).all fun j₁ ↦ (List.finRange 4).all fun j₂ ↦
        !(Sum.inr j₁ ∈ ns && Sum.inr j₂ ∈ ns && j₁ != j₂)) = true := by
  decide

private lemma shell40_unique_inr_neighbor {u : Fin 36} {j₁ j₂ : Fin 4}
    (h₁ : shell40Graph.Adj (.inl u) (.inr j₁)) (h₂ : shell40Graph.Adj (.inl u) (.inr j₂)) :
    j₁ = j₂ := by
  by_contra hne
  have h1 := (List.all_eq_true.mp shell40_unique_inr_check) u (List.mem_finRange u)
  have h2 := (List.all_eq_true.mp h1) j₁ (List.mem_finRange j₁)
  have h3 := (List.all_eq_true.mp h2) j₂ (List.mem_finRange j₂)
  simp only [Bool.not_eq_true', Bool.and_eq_false_eq_eq_false_or_eq_false,
    decide_eq_false_iff_not, bne_eq_false_iff_eq, mem_shell40Neighbors_iff] at h3
  rcases h3 with (h | h) | h
  · exact h h₁
  · exact h h₂
  · exact hne h

private lemma thetaFourExtremalGraph_succ_inl_nbr_in_range {k : ℕ} {u : Fin 36}
    {w : ThetaFourVert (k + 1)} (hw : (thetaFourExtremalGraph (k + 1)).Adj (.inl u) w) :
    ∃ z : Shell40Vert, shell40Embedding k z = w := by
  rcases w with v | y
  · exact ⟨.inl v, rfl⟩
  · simp only [thetaFourExtremalGraph_succ_adj_inl_inr] at hw
    rcases hw with ⟨j, rfl, _⟩
    exact ⟨.inr j, rfl⟩

/-- Every graph `thetaFourExtremalGraph k` in the family $G_k$ is $\Theta_4^{\mathrm{ind}}$-free
(`main.tex:567-569`). -/
theorem isInducedSubgraphFree_thetaFour_thetaFourExtremalGraph (k : ℕ) :
    (thetaFourExtremalGraph k).IsInducedSubgraphFree thetaFourGraph := by
  induction k with
  | zero => exact g0Graph_isInducedSubgraphFree_thetaFour
  | succ k ih =>
    rw [isInducedSubgraphFree_thetaFourGraph_iff]
    have hshell : ∀ ⦃a c b d : ThetaFourVert (k + 1)⦄,
        (∃ a', shell40Embedding k a' = a) → (∃ c', shell40Embedding k c' = c) →
        (∃ b', shell40Embedding k b' = b) → (∃ d', shell40Embedding k d' = d) →
        (thetaFourExtremalGraph (k + 1)).Adj a c → b ≠ d →
        (thetaFourExtremalGraph (k + 1)).Adj a b → (thetaFourExtremalGraph (k + 1)).Adj c b →
        (thetaFourExtremalGraph (k + 1)).Adj a d → (thetaFourExtremalGraph (k + 1)).Adj c d →
        (thetaFourExtremalGraph (k + 1)).Adj b d := by
      rintro _ _ _ _ ⟨a', rfl⟩ ⟨c', rfl⟩ ⟨b', rfl⟩ ⟨d', rfl⟩ hac hbd hab hcb had hcd
      have hfree := isInducedSubgraphFree_thetaFourGraph_iff.mp
        shell40Graph_isInducedSubgraphFree_thetaFour
      have hbd' : b' ≠ d' := fun h ↦ hbd (congrArg (shell40Embedding k) h)
      exact (shell40Embedding k).map_rel_iff.mpr (hfree ((shell40Embedding k).map_rel_iff.mp hac)
        hbd' ((shell40Embedding k).map_rel_iff.mp hab) ((shell40Embedding k).map_rel_iff.mp hcb)
        ((shell40Embedding k).map_rel_iff.mp had) ((shell40Embedding k).map_rel_iff.mp hcd))
    intro a c b d hac hbd hab hcb had hcd
    rcases a with u | x <;> rcases c with v | y
    · exact hshell ⟨.inl u, rfl⟩ (thetaFourExtremalGraph_succ_inl_nbr_in_range hac)
        (thetaFourExtremalGraph_succ_inl_nbr_in_range hab)
        (thetaFourExtremalGraph_succ_inl_nbr_in_range had) hac hbd hab hcb had hcd
    · exact hshell ⟨.inl u, rfl⟩ (thetaFourExtremalGraph_succ_inl_nbr_in_range hac)
        (thetaFourExtremalGraph_succ_inl_nbr_in_range hab)
        (thetaFourExtremalGraph_succ_inl_nbr_in_range had) hac hbd hab hcb had hcd
    · exact hshell (thetaFourExtremalGraph_succ_inl_nbr_in_range hac.symm) ⟨.inl v, rfl⟩
        (thetaFourExtremalGraph_succ_inl_nbr_in_range hcb)
        (thetaFourExtremalGraph_succ_inl_nbr_in_range hcd) hac hbd hab hcb had hcd
    · have hxy_ne : x ≠ y := fun h ↦ hac.ne (congrArg Sum.inr h)
      have h_in_inr : ∀ w : ThetaFourVert (k + 1),
          (thetaFourExtremalGraph (k + 1)).Adj (.inr x) w →
          (thetaFourExtremalGraph (k + 1)).Adj (.inr y) w →
          ∃ z : ThetaFourVert k, w = .inr z := by
        rintro (w' | z) h1 h2
        · exfalso
          simp only [thetaFourExtremalGraph_succ_adj_inr_inl] at h1 h2
          rcases h1 with ⟨j₁, rfl, hj₁⟩
          rcases h2 with ⟨j₂, rfl, hj₂⟩
          exact hxy_ne (congrArg (thetaFourOuterCorner k)
            (shell40_unique_inr_neighbor hj₁.symm hj₂.symm))
        · exact ⟨z, rfl⟩
      obtain ⟨b', rfl⟩ := h_in_inr b hab hcb
      obtain ⟨d', rfl⟩ := h_in_inr d had hcd
      have hbd' : b' ≠ d' := fun h ↦ hbd (congrArg Sum.inr h)
      exact isInducedSubgraphFree_thetaFourGraph_iff.mp ih hac hbd' hab hcb had hcd

end ThetaFourFree

end Papers.arxiv_2604_25829
