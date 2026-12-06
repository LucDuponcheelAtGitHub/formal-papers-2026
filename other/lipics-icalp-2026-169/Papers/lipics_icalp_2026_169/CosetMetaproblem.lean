module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Bodirsky and Armin Weiß, "The
   Complexity of Finding Coset-Generating Polymorphisms and the Promise Metaproblem",
   lipics-icalp-2026-169, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2026.169. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2026_169.GroupCosets
public import Papers.lipics_icalp_2026_169.PromiseMeta
public import Papers.lipics_icalp_2026_169.PromiseMetaHard
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Classes.P.Closure
import CslibFrontier.Computability.Complexity.Problems.Graph
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# NP-Completeness of Detecting Coset-Generating Polymorphisms (Theorem 1 / Theorem 13)

This module formalizes Section 7's main hardness results:
- `toCosetStructure`: polynomial-time reduction from `MatchingBipartite` to `Meta sigmaHeap`;
- **Remark 15 / Maltsev promise** (`toCosetStructure_satisfies_sigmaMaltsev`): the image structure
  always admits a Maltsev polymorphism (the ternary discriminator preserves all 2-element unary
  relations);
- **Theorem 1 / Theorem 13** (`theorem13_meta_sigmaHeap_npComplete`,
  `cosetStructure_npComplete`): deciding whether a finite structure is a coset structure
  (equivalently `Meta sigmaHeap`) is NP-complete, even under the Maltsev promise;
- **Corollary 14** (`corollary14_matchingBipartite_in_P_of_pcmeta_sigmaHeap`,
  `corollary14_P_eq_NP_of_pcmeta_sigmaHeap`): `PCMeta(sigmaHeap, sigmaHeap)` cannot be in `P`
  unless `P = NP` (and unconditionally implies `MatchingBipartite ∈ P`).
-/

public section

namespace Papers.lipics_icalp_2026_169

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Polynomial-Time Reduction from `MatchingBipartite` to `Meta sigmaHeap` -/

/-- Bounded binary-to-unary clamping helper `min x cap`, computable in polynomial time when `cap`
is unary and `x` is binary. -/
private def clampUnary (cap x : ℕ) : ℕ :=
  Cslib.BitString.boundedBinaryValue cap (encNat x).reverse

private theorem clampUnary_eq_min (cap x : ℕ) : clampUnary cap x = min x cap := by
  simp [clampUnary, encNat_apply, Cslib.BitString.boundedBinaryValue_eq,
    Cslib.BitString.binaryValue_reverse_bits, Nat.min_comm]

/-- Polynomial-time reduction sending a finite graph `G` to a finite unary relational structure
of domain size `4 * p` (`p ≥ 5` prime with `|V(G')| ≤ 2 * p`) whose unary relations encode the
edges of `normWithStar G`. -/
@[expose] public def toCosetStructure (G : Graph) : RelStructure :=
  let n := G.distinctVertices.length
  let G' := normWithStar G
  let p := findPrimeGe5 (n + 5)
  { card := 4 * p
    rels := G'.edges.map fun e => (1, [[min e.1 (n + 5)], [min e.2 (n + 5)]]) }

private lemma polyTime_cons {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {hd : α → β} {tl : α → List β}
    (hhd : ComputableInPolyTime hd encA encB)
    (htl : ComputableInPolyTime tl encA (encList encB)) :
    ComputableInPolyTime (fun x => hd x :: tl x) encA (encList encB) :=
  (cons encB).comp (hhd.prod htl)

@[fun_prop]
theorem computableInPolyTime_toCosetStructure :
    ComputableInPolyTime toCosetStructure encGraph encRelStructure := by
  unfold toCosetStructure
  dsimp only
  have hn : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length) encGraph encUnary :=
    (ComputableInPolyTime.length encNat).comp Graph.computableInPolyTime_distinctVertices
  have hn5 : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length + 5)
      encGraph encUnary :=
    unary_add' hn (const 5)
  have hp : ComputableInPolyTime (fun G : Graph => findPrimeGe5 (G.distinctVertices.length + 5))
      encGraph encUnary :=
    computableInPolyTime_findPrimeGe5.comp hn5
  have hcard : ComputableInPolyTime
      (fun G : Graph => 4 * findPrimeGe5 (G.distinctVertices.length + 5)) encGraph encUnary :=
    unary_mul' (const 4) hp
  have hedges : ComputableInPolyTime (fun G : Graph => (normWithStar G).edges) encGraph
      (encList (encPair encNat encNat)) :=
    (encGraph_edges_polyTime id').comp computableInPolyTime_normWithStar
  have hbody : ComputableInPolyTime
      (fun q : Graph × (ℕ × ℕ) =>
        (1, [[min q.2.1 (q.1.distinctVertices.length + 5)],
             [min q.2.2 (q.1.distinctVertices.length + 5)]]))
      (encPair encGraph (encPair encNat encNat))
      (encPair encUnary (encList (encList encUnary))) := by
    have hcap : ComputableInPolyTime
        (fun q : Graph × (ℕ × ℕ) => q.1.distinctVertices.length + 5)
        (encPair encGraph (encPair encNat encNat)) encUnary :=
      hn5.comp (fst _ _)
    have he1Bits : ComputableInPolyTime (fun q : Graph × (ℕ × ℕ) => (encNat q.2.1).reverse)
        (encPair encGraph (encPair encNat encNat)) encBits :=
      bitsReverse.comp ((of_eq (f := encNat) (encOut := encBits) fun _ => rfl).comp
        ((fst _ _).comp (snd _ _)))
    have he2Bits : ComputableInPolyTime (fun q : Graph × (ℕ × ℕ) => (encNat q.2.2).reverse)
        (encPair encGraph (encPair encNat encNat)) encBits :=
      bitsReverse.comp ((of_eq (f := encNat) (encOut := encBits) fun _ => rfl).comp
        ((snd _ _).comp (snd _ _)))
    have hm1 : ComputableInPolyTime
        (fun q : Graph × (ℕ × ℕ) => min q.2.1 (q.1.distinctVertices.length + 5))
        (encPair encGraph (encPair encNat encNat)) encUnary := by
      convert bitsBoundedBinaryValueWithInput hcap he1Bits using 1
      ext q
      exact (clampUnary_eq_min _ _).symm
    have hm2 : ComputableInPolyTime
        (fun q : Graph × (ℕ × ℕ) => min q.2.2 (q.1.distinctVertices.length + 5))
        (encPair encGraph (encPair encNat encNat)) encUnary := by
      convert bitsBoundedBinaryValueWithInput hcap he2Bits using 1
      ext q
      exact (clampUnary_eq_min _ _).symm
    have ht1 : ComputableInPolyTime
        (fun q : Graph × (ℕ × ℕ) => [min q.2.1 (q.1.distinctVertices.length + 5)])
        (encPair encGraph (encPair encNat encNat)) (encList encUnary) :=
      polyTime_cons hm1 (const [])
    have ht2 : ComputableInPolyTime
        (fun q : Graph × (ℕ × ℕ) => [min q.2.2 (q.1.distinctVertices.length + 5)])
        (encPair encGraph (encPair encNat encNat)) (encList encUnary) :=
      polyTime_cons hm2 (const [])
    have htups : ComputableInPolyTime
        (fun q : Graph × (ℕ × ℕ) =>
          [[min q.2.1 (q.1.distinctVertices.length + 5)],
           [min q.2.2 (q.1.distinctVertices.length + 5)]])
        (encPair encGraph (encPair encNat encNat)) (encList (encList encUnary)) :=
      polyTime_cons ht1 (polyTime_cons ht2 (const []))
    exact (const 1).prod htups
  have hrels := mapWithInput
    (f := fun G e => (1, [[min e.1 (G.distinctVertices.length + 5)],
                          [min e.2 (G.distinctVertices.length + 5)]]))
    hedges hbody
  exact encRelStructure_mk_polyTime hcard hrels

theorem toCosetStructure_rels_eq (G : Graph) :
    (toCosetStructure G).rels = (normWithStar G).edges.map fun e => (1, [[e.1], [e.2]]) := by
  simp only [toCosetStructure]
  apply List.map_congr_left
  intro e he
  obtain ⟨h1, h2, _⟩ := normWithStar_edges_bounded G e he
  rw [Nat.min_eq_left h1.le, Nat.min_eq_left h2.le]

theorem toCosetStructure_card_pos (G : Graph) : 0 < (toCosetStructure G).card := by
  have hp := findPrimeGe5_spec (G.distinctVertices.length + 5)
  simp only [toCosetStructure]
  omega

theorem toCosetStructure_wellFormed (G : Graph) : (toCosetStructure G).WellFormed := by
  rw [RelStructure.wellFormed_iff]
  intro r hr t ht
  rw [toCosetStructure_rels_eq] at hr
  simp only [List.mem_map] at hr
  obtain ⟨e, he, rfl⟩ := hr
  obtain ⟨h1, h2, _⟩ := normWithStar_edges_bounded G e he
  have hp := findPrimeGe5_spec (G.distinctVertices.length + 5)
  have hcard_ge : G.distinctVertices.length + 5 ≤ (toCosetStructure G).card := by
    simp only [toCosetStructure]; omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · refine ⟨rfl, fun x hx => ?_⟩
    simp only [List.mem_singleton] at hx; subst hx; omega
  · refine ⟨rfl, fun x hx => ?_⟩
    simp only [List.mem_singleton] at hx; subst hx; omega

/-- Every structure `toCosetStructure G` has a Maltsev polymorphism (namely the ternary
discriminator, which preserves all unary relations of cardinality at most 2 — in fact all unary
relations). This captures the Maltsev promise observation in Section 7. -/
theorem toCosetStructure_satisfies_sigmaMaltsev (G : Graph) :
    toCosetStructure G ∈ Meta sigmaMaltsev := by
  refine ⟨toCosetStructure_wellFormed G, toCosetStructure_card_pos G, ?_⟩
  rw [RelStructure.satisfiesIds_iff, satisfies_sigmaMaltsev_iff]
  let B := toCosetStructure G
  let disc : (Fin 3 → Fin B.card) → Fin B.card := fun a => if a 0 = a 1 then a 2 else a 0
  refine ⟨disc, fun i => ?_, fun x y => ⟨by simp [disc], by
      dsimp only [disc]; by_cases h : y = x <;> simp [h]⟩⟩
  intro a ha
  have hi := i.isLt
  have har : (B.rels[i.1]).1 = 1 := by
    have hrel := congrArg (List.map Prod.fst) (toCosetStructure_rels_eq G)
    have hr := congrArg (fun l : List ℕ => l.getD i.1 0) hrel
    have hlt1 : i.1 < B.rels.length := i.isLt
    have hlt2 : i.1 < ((normWithStar G).edges.map fun e => (1, [[e.1], [e.2]])).length := by
      simp [← toCosetStructure_rels_eq]
    simp only [List.map_map, List.getD_eq_getElem?_getD] at hr
    simpa [B, List.getElem?_eq_getElem hlt1, List.getElem?_map,
      show i.1 < (normWithStar G).edges.length by simpa using hlt2] using hr
  change (List.ofFn fun p : Fin (B.rels[i.1]).1 => (disc (fun j => a j p) : ℕ)) ∈ (B.rels[i.1]).2
  have hp0 : ∀ p : Fin (B.rels[i.1]).1, p = ⟨0, by rw [har]; exact Nat.zero_lt_one⟩ := fun p =>
    Fin.ext (Nat.lt_one_iff.mp (lt_of_lt_of_eq p.isLt har))
  let p0 : Fin (B.rels[i.1]).1 := ⟨0, by rw [har]; exact Nat.zero_lt_one⟩
  have hsingle (v : Fin B.card) :
      (List.ofFn fun _ : Fin (B.rels[i.1]).1 => (v : ℕ)) = [(v : ℕ)] :=
    List.ext_getElem (by simp [har]) fun k hk _ => by
      rcases k with _ | k
      · simp
      · simp [har] at hk
  have harg : (List.ofFn fun p : Fin (B.rels[i.1]).1 => (disc (fun j => a j p) : ℕ)) =
      [(disc (fun j => a j p0) : ℕ)] := by
    apply List.ext_getElem (by simp [har])
    intro k hk1 hk2
    rcases k with _ | k
    · simp [p0]
    · simp [har] at hk1
  rw [harg]
  dsimp only [disc]
  split_ifs with h01
  · have hmem2 := ha 2
    change (List.ofFn fun p : Fin (B.rels[i.1]).1 => (a 2 p : ℕ)) ∈ (B.rels[i.1]).2 at hmem2
    rwa [show (List.ofFn fun p : Fin (B.rels[i.1]).1 => (a 2 p : ℕ)) = [(a 2 p0 : ℕ)] by
      apply List.ext_getElem (by simp [har])
      intro k hk1 hk2
      rcases k with _ | k
      · simp [p0]
      · simp [har] at hk1] at hmem2
  · have hmem0 := ha 0
    change (List.ofFn fun p : Fin (B.rels[i.1]).1 => (a 0 p : ℕ)) ∈ (B.rels[i.1]).2 at hmem0
    rwa [show (List.ofFn fun p : Fin (B.rels[i.1]).1 => (a 0 p : ℕ)) = [(a 0 p0 : ℕ)] by
      apply List.ext_getElem (by simp [har])
      intro k hk1 hk2
      rcases k with _ | k
      · simp [p0]
      · simp [har] at hk1] at hmem0

/-! ### Correctness of `toCosetStructure` Reduction -/

private lemma list_ofFn_len1 {n : ℕ} (hn : n = 1) (v : ℕ) :
    (List.ofFn fun _ : Fin n => v) = [v] := by
  subst hn; simp

private theorem mem_meta_sigmaHeap_forward_aux (G : Graph) {α : Type} [Group α] [Finite α]
    (eFin : Fin (toCosetStructure G).card ≃ α)
    (hmPoly : (toCosetStructure G).IsPoly
      (fun x : Fin 3 → Fin (toCosetStructure G).card =>
        eFin.symm (eFin (x 0) * (eFin (x 1))⁻¹ * eFin (x 2))))
    (hcard : Nat.card α = 4 * findPrimeGe5 (G.distinctVertices.length + 5)) :
    G ∈ MatchingBipartite := by
  classical
  let n := G.distinctVertices.length
  let G' := normWithStar G
  let p := findPrimeGe5 (n + 5)
  obtain ⟨hp5, hpPrime, hn2p⟩ := findPrimeGe5_spec (n + 5)
  let f : {v // v ∈ G'.vertices} → α := fun v =>
    eFin ⟨v.1, by
      have hv := v.2
      simp only [G', normWithStar_vertices, List.mem_range] at hv
      change v.1 < 4 * p
      omega⟩
  have hf : Function.Injective f := fun a b hab => by
    apply Subtype.ext
    exact congrArg Fin.val (eFin.injective hab)
  have hu0_mem : n ∈ G'.vertices := by simp [G', normWithStar_vertices, n]
  have hv_mem (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) : n + k ∈ G'.vertices := by
    simp only [G', normWithStar_vertices, List.mem_range]; omega
  let u₀ : {v // v ∈ G'.vertices} := ⟨n, hu0_mem⟩
  let v₁ : {v // v ∈ G'.vertices} := ⟨n + 1, hv_mem 1 (by omega) (by omega)⟩
  let v₂ : {v // v ∈ G'.vertices} := ⟨n + 2, hv_mem 2 (by omega) (by omega)⟩
  let v₃ : {v // v ∈ G'.vertices} := ⟨n + 3, hv_mem 3 (by omega) (by omega)⟩
  let v₄ : {v // v ∈ G'.vertices} := ⟨n + 4, hv_mem 4 (by omega) (by omega)⟩
  have hcos : ∀ u v : {v // v ∈ G'.vertices}, G'.induced.Adj u v →
      IsOrderTwoCoset ({f u, f v} : Set α) := by
    intro u v huv
    rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at huv
    obtain ⟨hne, hor⟩ := huv
    have hex_edge : ∃ a b : ℕ, (a, b) ∈ G'.edges ∧
        ((a = u.1 ∧ b = v.1) ∨ (a = v.1 ∧ b = u.1)) := by
      rcases hor with h | h
      · exact ⟨u.1, v.1, h, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨v.1, u.1, h, Or.inr ⟨rfl, rfl⟩⟩
    obtain ⟨a, b, hab, hpair⟩ := hex_edge
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hab
    have hidx_B : idx < (toCosetStructure G).rels.length := by
      rw [toCosetStructure_rels_eq, List.length_map]; exact hidx
    have hget_B : (toCosetStructure G).rels[idx]'hidx_B = (1, [[a], [b]]) := by
      have h1 := congrArg (fun l => l[idx]?) (toCosetStructure_rels_eq G)
      rw [List.getElem?_eq_getElem hidx_B, List.getElem?_map, List.getElem?_eq_getElem hidx] at h1
      simpa [hget] using Option.some.inj h1
    have har : ((toCosetStructure G).rels[idx]'hidx_B).1 = 1 := congrArg Prod.fst hget_B
    let Rα : Set (Fin ((toCosetStructure G).rels[idx]'hidx_B).1 → α) :=
      {y | (fun pos => eFin.symm (y pos)) ∈ (toCosetStructure G).relSet ⟨idx, hidx_B⟩}
    have hRpoly : Cslib.Logic.IsPolymorphism (fun x : Fin 3 → α => x 0 * (x 1)⁻¹ * x 2) Rα := by
      intro x hx
      have hp' := hmPoly ⟨idx, hidx_B⟩ (fun j pos => eFin.symm (x j pos)) hx
      change (fun pos => eFin.symm (x 0 pos * (x 1 pos)⁻¹ * x 2 pos)) ∈
        (toCosetStructure G).relSet ⟨idx, hidx_B⟩
      have heqf : (fun pos => eFin.symm (x 0 pos * (x 1 pos)⁻¹ * x 2 pos)) =
          (fun pos => eFin.symm (eFin (eFin.symm (x 0 pos)) * (eFin (eFin.symm (x 1 pos)))⁻¹ *
            eFin (eFin.symm (x 2 pos)))) := by
        ext pos; simp only [Equiv.apply_symm_apply]
      rw [heqf]
      exact hp'
    have ha_lt : a < (toCosetStructure G).card := by
      have hb := (normWithStar_edges_bounded G (a, b) hab).1
      change a < 4 * p; omega
    have hb_lt : b < (toCosetStructure G).card := by
      have hb := (normWithStar_edges_bounded G (a, b) hab).2.1
      change b < 4 * p; omega
    have hne_ab : a ≠ b := (normWithStar_edges_bounded G (a, b) hab).2.2
    let aα : α := eFin ⟨a, ha_lt⟩
    let bα : α := eFin ⟨b, hb_lt⟩
    let fA : Fin ((toCosetStructure G).rels[idx]'hidx_B).1 → α := fun _ => aα
    let fB : Fin ((toCosetStructure G).rels[idx]'hidx_B).1 → α := fun _ => bα
    have hfA_mem : fA ∈ Rα := by
      change (List.ofFn fun pos => (eFin.symm (fA pos) : ℕ)) ∈
        ((toCosetStructure G).rels[idx]'hidx_B).2
      simp only [fA, aα, Equiv.symm_apply_apply]
      rw [congrArg Prod.snd hget_B, list_ofFn_len1 har a]
      simp
    have hfB_mem : fB ∈ Rα := by
      change (List.ofFn fun pos => (eFin.symm (fB pos) : ℕ)) ∈
        ((toCosetStructure G).rels[idx]'hidx_B).2
      simp only [fB, bα, Equiv.symm_apply_apply]
      rw [congrArg Prod.snd hget_B, list_ofFn_len1 har b]
      simp
    have hR_ne : Rα.Nonempty := ⟨fA, hfA_mem⟩
    obtain ⟨g, H, hcosEQ⟩ := (lemma9_coset_iff hR_ne).1 hRpoly
    let p0 : Fin ((toCosetStructure G).rels[idx]'hidx_B).1 :=
      ⟨0, by rw [har]; exact Nat.zero_lt_one⟩
    have hp0_eq : ∀ q : Fin ((toCosetStructure G).rels[idx]'hidx_B).1, q = p0 := fun q =>
      Fin.ext (Nat.lt_one_iff.mp (lt_of_lt_of_eq q.isLt har))
    let H0 : Subgroup α :=
      { carrier := {x | ∃ h ∈ H, x = h p0}
        mul_mem' := fun ⟨h1, hh1, hx1⟩ ⟨h2, hh2, hx2⟩ =>
          ⟨h1 * h2, H.mul_mem hh1 hh2, by subst hx1 hx2; rfl⟩
        one_mem' := ⟨1, H.one_mem, rfl⟩
        inv_mem' := fun ⟨h1, hh1, hx1⟩ => ⟨h1⁻¹, H.inv_mem hh1, by subst hx1; rfl⟩ }
    have hf_elem_iff (t : α) :
        t ∈ {x | ∃ h ∈ H0, x = g p0 * h} ↔ t = aα ∨ t = bα := by
      constructor
      · rintro ⟨h, ⟨hFull, hhFull, rfl⟩, rfl⟩
        let xFull : Fin ((toCosetStructure G).rels[idx]'hidx_B).1 → α :=
          fun q => g q * hFull q
        have hxR : xFull ∈ Rα := by rw [hcosEQ]; exact ⟨hFull, hhFull, rfl⟩
        change (List.ofFn fun q => (eFin.symm (xFull q) : ℕ)) ∈
          ((toCosetStructure G).rels[idx]'hidx_B).2 at hxR
        rw [congrArg Prod.snd hget_B] at hxR
        have hlist : (List.ofFn fun q => (eFin.symm (xFull q) : ℕ)) =
            [(eFin.symm (xFull p0) : ℕ)] :=
          List.ext_getElem (by simp [har]) fun k hk _ => by
            rcases k with _ | k
            · simp [p0]
            · simp [har] at hk
        rw [hlist] at hxR
        simp only [List.mem_cons, List.not_mem_nil, or_false, List.cons.injEq, and_true] at hxR
        rcases hxR with h | h
        · left; apply eFin.symm.injective; apply Fin.ext; simpa [xFull, aα] using h
        · right; apply eFin.symm.injective; apply Fin.ext; simpa [xFull, bα] using h
      · rintro (rfl | rfl)
        · have hfA' : fA ∈ {x | ∃ h ∈ H, x = g * h} := by rwa [← hcosEQ]
          obtain ⟨hFull, hhFull, hEq⟩ := hfA'
          refine ⟨hFull p0, ⟨hFull, hhFull, rfl⟩, ?_⟩
          exact congrFun hEq p0
        · have hfB' : fB ∈ {x | ∃ h ∈ H, x = g * h} := by rwa [← hcosEQ]
          obtain ⟨hFull, hhFull, hEq⟩ := hfB'
          refine ⟨hFull p0, ⟨hFull, hhFull, rfl⟩, ?_⟩
          exact congrFun hEq p0
    have hcardH0 : Nat.card H0 = 2 := by
      let Sset : Set α := {aα, bα}
      let eH0 : H0 ≃ Sset :=
        { toFun := fun h => ⟨g p0 * h.1, (hf_elem_iff _).1 ⟨h.1, h.2, rfl⟩⟩
          invFun := fun y =>
            have hy2 : y.1 = aα ∨ y.1 = bα := by
              have hy' := y.2
              simp only [Sset, Set.mem_insert_iff, Set.mem_singleton_iff] at hy'
              exact hy'
            have hy : y.1 ∈ {x | ∃ h ∈ H0, x = g p0 * h} :=
              (hf_elem_iff y.1).2 hy2
            ⟨(g p0)⁻¹ * y.1, by obtain ⟨h, hh, heq⟩ := hy; rw [heq, inv_mul_cancel_left]; exact hh⟩
          left_inv := fun h => Subtype.ext (inv_mul_cancel_left _ h.1)
          right_inv := fun y => Subtype.ext (mul_inv_cancel_left _ y.1) }
      rw [Nat.card_congr eH0]
      have hne_fin : aα ≠ bα := fun h => hne_ab (congrArg Fin.val (eFin.injective h))
      have : Fintype Sset := Fintype.ofFinite Sset
      rw [Nat.card_eq_fintype_card, Fintype.card_of_finset' ({aα, bα} : Finset α)
        (fun x => by simp [Sset])]
      simp [hne_fin]
    have hSet_eq : ({f u, f v} : Set α) = {x | ∃ h ∈ H0, x = g p0 * h} := by
      ext x
      rw [hf_elem_iff]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      have hfa : ∀ w : {v // v ∈ G'.vertices}, w.1 = a → f w = aα := fun w hw => by
        dsimp only [f, aα]; congr 1; exact Fin.ext hw
      have hfb : ∀ w : {v // v ∈ G'.vertices}, w.1 = b → f w = bα := fun w hw => by
        dsimp only [f, bα]; congr 1; exact Fin.ext hw
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [hfa u rfl, hfb v rfl]
      · simp [hfa v rfl, hfb u rfl, or_comm]
    exact ⟨g p0, H0, hcardH0, hSet_eq⟩
  have hG' : G' ∈ MatchingBipartite := by
    apply matchingBipartite_of_orderTwoCoset_graph hpPrime hp5 hcard f hf u₀ v₁ v₂ v₃ v₄
    · intro h; have h1 : n + 1 = n + 2 := congrArg Subtype.val h; omega
    · intro h; have h1 : n + 1 = n + 3 := congrArg Subtype.val h; omega
    · intro h; have h1 : n + 1 = n + 4 := congrArg Subtype.val h; omega
    · intro h; have h1 : n + 2 = n + 3 := congrArg Subtype.val h; omega
    · intro h; have h1 : n + 2 = n + 4 := congrArg Subtype.val h; omega
    · intro h; have h1 : n + 3 = n + 4 := congrArg Subtype.val h; omega
    · exact Graph.induced_adj.2 (normWithStar_star_adj G 1 (by omega) (by omega))
    · exact Graph.induced_adj.2 (normWithStar_star_adj G 2 (by omega) (by omega))
    · exact Graph.induced_adj.2 (normWithStar_star_adj G 3 (by omega) (by omega))
    · exact Graph.induced_adj.2 (normWithStar_star_adj G 4 (by omega) (by omega))
    · exact hcos
  exact (normWithStar_mem_iff G).1 hG'

private def FinGrpCarrier (N : ℕ) := Fin N

private theorem mem_meta_sigmaHeap_forward (G : Graph)
    (hs : toCosetStructure G ∈ Meta sigmaHeap) : G ∈ MatchingBipartite := by
  obtain ⟨_, hpos, hsat⟩ := hs
  obtain ⟨m, hmPoly, grp, hmGrp⟩ :=
    (RelStructure.isCosetStructure_iff_satisfies_sigmaHeap hpos).2 hsat
  let α := FinGrpCarrier (toCosetStructure G).card
  let hfin : Finite α := Finite.of_equiv (Fin (toCosetStructure G).card) (Equiv.refl _)
  let eFin : Fin (toCosetStructure G).card ≃ α := Equiv.refl _
  have hmPoly' : (toCosetStructure G).IsPoly
      (fun x : Fin 3 → Fin (toCosetStructure G).card =>
        eFin.symm (@HMul.hMul α α α (@instHMul α grp.toMulOneClass.toMul)
          (@HMul.hMul α α α (@instHMul α grp.toMulOneClass.toMul)
            (eFin (x 0)) (@Inv.inv α grp.toInv (eFin (x 1))))
          (eFin (x 2)))) := by
    convert hmPoly using 1
    funext x
    have h := hmGrp (x 0) (x 1) (x 2)
    have hx : ![x 0, x 1, x 2] = x := by
      ext j; fin_cases j <;> rfl
    rw [hx] at h
    exact h.symm
  have hcard : Nat.card α = 4 * findPrimeGe5 (G.distinctVertices.length + 5) := by
    rw [Nat.card_congr eFin.symm, Nat.card_fin]
    rfl
  exact @mem_meta_sigmaHeap_forward_aux G α grp hfin eFin hmPoly' hcard

private theorem exists_dihedral_inj_of_matchingBipartite (G : Graph)
    (hG : G ∈ MatchingBipartite) :
    ∃ ι : Fin (G.distinctVertices.length + 5) →
        DihedralGroup (2 * findPrimeGe5 (G.distinctVertices.length + 5)),
      Function.Injective ι ∧
      ∀ e, ∀ he : e ∈ (normWithStar G).edges,
        IsOrderTwoCoset
          ({ι ⟨e.1, (normWithStar_edges_bounded G e he).1⟩,
            ι ⟨e.2, (normWithStar_edges_bounded G e he).2.1⟩} :
            Set (DihedralGroup (2 * findPrimeGe5 (G.distinctVertices.length + 5)))) := by
  classical
  have hG' : normWithStar G ∈ MatchingBipartite := (normWithStar_mem_iff G).2 hG
  rw [mem_matchingBipartite_iff, hasMatchingBipartitePartition_iff_coloring] at hG'
  obtain ⟨col, hcol⟩ := hG'
  let n := G.distinctVertices.length
  let N := n + 5
  let G' := normWithStar G
  let p := findPrimeGe5 N
  obtain ⟨hp5, hpPrime, hN2p⟩ := findPrimeGe5_spec N
  have hp_pos : 0 < p := hpPrime.pos
  have hp_ne0 : NeZero (2 * p) := ⟨by omega⟩
  have hmono_unique (u v₁ v₂ : Fin N)
      (ha1 : G'.toSimpleGraph.Adj u.1 v₁.1) (ha2 : G'.toSimpleGraph.Adj u.1 v₂.1)
      (hc1 : col u.1 = col v₁.1) (hc2 : col u.1 = col v₂.1) : v₁ = v₂ :=
    Fin.ext (hcol u.1 (List.mem_range.2 u.2) v₁.1 (List.mem_range.2 v₁.2)
      v₂.1 (List.mem_range.2 v₂.2) ha1 ha2 hc1 hc2)
  let partner (u : Fin N) : Option (Fin N) :=
    (List.finRange N).find? fun v => decide (G'.toSimpleGraph.Adj u.1 v.1 ∧ col u.1 = col v.1)
  have partner_some_iff (u v : Fin N) :
      partner u = some v ↔ G'.toSimpleGraph.Adj u.1 v.1 ∧ col u.1 = col v.1 := by
    constructor
    · intro h
      have hpred := (List.find?_eq_some_iff_append.1 h).1
      simpa using hpred
    · intro huv
      have hex : ∃ w, partner u = some w := by
        cases hf : partner u with
        | none =>
          have hfn := List.find?_eq_none.1 hf v (List.mem_finRange v)
          simp [huv] at hfn
        | some w => exact ⟨w, rfl⟩
      obtain ⟨w, hw⟩ := hex
      have hw_spec : G'.toSimpleGraph.Adj u.1 w.1 ∧ col u.1 = col w.1 := by
        simpa using (List.find?_eq_some_iff_append.1 hw).1
      obtain rfl : v = w := hmono_unique u v w huv.1 hw_spec.1 huv.2 hw_spec.2
      exact hw
  have partner_symm {u v : Fin N} (h : partner u = some v) : partner v = some u := by
    have huv := (partner_some_iff u v).1 h
    exact (partner_some_iff v u).2 ⟨huv.1.symm, huv.2.symm⟩
  have partner_ne {u v : Fin N} (h : partner u = some v) : u ≠ v := by
    have huv := (partner_some_iff u v).1 h
    intro heq
    subst heq
    exact G'.toSimpleGraph.loopless.irrefl u.1 huv.1
  let pairs0 : List (Fin N) := (List.finRange N).filter fun u =>
    match partner u with
    | some v => decide (u.1 < v.1)
    | none => false
  let pairs1 : List (Fin N) := pairs0.filterMap partner
  let singles : List (Fin N) := (List.finRange N).filter fun u => (partner u).isNone
  let singlesT : List (Fin N) := singles.filter fun u => col u.1
  let singlesF : List (Fin N) := singles.filter fun u => !col u.1
  have hp0_nd : pairs0.Nodup := (List.nodup_finRange N).filter _
  have hp0_spec : ∀ u ∈ pairs0, ∃ v, partner u = some v ∧ u.1 < v.1 := by
    intro u hu
    simp only [pairs0, List.mem_filter, List.mem_finRange, true_and] at hu
    by_cases hn : (partner u).isSome
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hn
      rw [hv] at hu
      exact ⟨v, hv, of_decide_eq_true hu⟩
    · have hnone : partner u = none := Option.not_isSome_iff_eq_none.1 hn
      rw [hnone] at hu
      simp at hu
  have hp1_mem_iff (w : Fin N) : w ∈ pairs1 ↔ ∃ u ∈ pairs0, partner u = some w := by
    simp [pairs1]
  have hp1_spec : ∀ w ∈ pairs1, ∃ u, partner w = some u ∧ u.1 < w.1 := by
    intro w hw
    obtain ⟨u, hu, huw⟩ := (hp1_mem_iff w).1 hw
    obtain ⟨v, hv, huv⟩ := hp0_spec u hu
    rw [hv] at huw; obtain rfl := Option.some.inj huw
    exact ⟨u, partner_symm hv, huv⟩
  have hfilt_map : ∀ l : List (Fin N), (∀ u ∈ l, ∃ v, partner u = some v) →
      l.filterMap partner = l.map fun u => (partner u).getD u := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a tl ih =>
      intro hall
      obtain ⟨v, hv⟩ := hall a List.mem_cons_self
      simp only [List.filterMap_cons, hv, List.map_cons, Option.getD_some]
      congr 1
      exact ih fun x hx => hall x (List.mem_cons_of_mem a hx)
  have hmap : pairs1 = pairs0.map fun u => (partner u).getD u :=
    hfilt_map pairs0 fun u hu => let ⟨v, hv, _⟩ := hp0_spec u hu; ⟨v, hv⟩
  have hp1_nd : pairs1.Nodup := by
    rw [hmap]
    have hind : ∀ l : List (Fin N), l.Nodup → (∀ u ∈ l, ∃ v, partner u = some v) →
        (l.map fun u => (partner u).getD u).Nodup := by
      intro l
      induction l with
      | nil => intro _ _; exact List.nodup_nil
      | cons a tl ih =>
        intro hnd hall
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hnd.2 fun x hx => hall x (List.mem_cons_of_mem a hx)⟩
        intro hmem
        rw [List.mem_map] at hmem
        obtain ⟨b, hbtl, hab⟩ := hmem
        obtain ⟨va, hva⟩ := hall a List.mem_cons_self
        obtain ⟨vb, hvb⟩ := hall b (List.mem_cons_of_mem a hbtl)
        simp only [hva, hvb, Option.getD_some] at hab
        subst hab
        have h1 := partner_symm hva
        have h2 := partner_symm hvb
        rw [h1] at h2
        obtain rfl := Option.some.inj h2
        exact hnd.1 hbtl
    exact hind pairs0 hp0_nd fun u hu => let ⟨v, hv, _⟩ := hp0_spec u hu; ⟨v, hv⟩
  have hs_nd : singles.Nodup := (List.nodup_finRange N).filter _
  have hsT_nd : singlesT.Nodup := hs_nd.filter _
  have hsF_nd : singlesF.Nodup := hs_nd.filter _
  have hp1_len : pairs1.length = pairs0.length := by rw [hmap, List.length_map]
  have hpart_disj01 : ∀ u ∈ pairs0, u ∉ pairs1 := fun u hu hp1 => by
    obtain ⟨v₁, hv₁, hlt1⟩ := hp0_spec u hu
    obtain ⟨v₂, hv₂, hlt2⟩ := hp1_spec u hp1
    rw [hv₁] at hv₂
    obtain rfl := Option.some.inj hv₂
    omega
  have hpart_disj0s : ∀ u ∈ pairs0, u ∉ singles := fun u hu hs => by
    obtain ⟨v, hv, _⟩ := hp0_spec u hu
    simp [singles, hv] at hs
  have hpart_disj1s : ∀ u ∈ pairs1, u ∉ singles := fun u hu hs => by
    obtain ⟨v, hv, _⟩ := hp1_spec u hu
    simp [singles, hv] at hs
  have hdisj_all : (pairs0 ++ pairs1 ++ singles).Nodup := by
    refine List.Nodup.append ?_ hs_nd ?_
    · refine List.Nodup.append hp0_nd hp1_nd ?_
      exact fun x hx1 hx2 => hpart_disj01 x hx1 hx2
    · intro x hx1 hx2
      rcases List.mem_append.1 hx1 with h0 | h1
      · exact hpart_disj0s x h0 hx2
      · exact hpart_disj1s x h1 hx2
  have hsub_len : (pairs0 ++ pairs1 ++ singles).length ≤ N := by
    have hcard_fin : (pairs0 ++ pairs1 ++ singles).toFinset.card ≤ Fintype.card (Fin N) :=
      Finset.card_le_univ _
    rw [Fintype.card_fin, List.toFinset_card_of_nodup hdisj_all] at hcard_fin
    exact hcard_fin
  have hlen_bound : 2 * pairs0.length + singles.length ≤ N := by
    simp only [List.length_append, hp1_len] at hsub_len
    omega
  let K := pairs0.length
  have hKp : K ≤ p := by omega
  let freeIdx : List ℕ := (List.range p).drop K ++ (List.range (2 * p)).drop (p + K)
  have hfree_len : freeIdx.length = 2 * p - 2 * K := by
    simp only [freeIdx, List.length_append, List.length_drop, List.length_range]
    omega
  have hfree_lt : ∀ k ∈ freeIdx, k < 2 * p := fun k hk => by
    simp only [freeIdx, List.mem_append] at hk
    rcases hk with h | h
    · have := List.mem_range.1 (List.mem_of_mem_drop h); omega
    · have := List.mem_range.1 (List.mem_of_mem_drop h); omega
  have hfree_nd : freeIdx.Nodup := by
    refine List.Nodup.append List.nodup_range.drop List.nodup_range.drop ?_
    intro k hk1 hk2
    have h1 := List.mem_range.1 (List.mem_of_mem_drop hk1)
    have h2 : p + K ≤ k := by
      have hm := List.mem_iff_getElem.1 hk2
      obtain ⟨idx, hidx, rfl⟩ := hm
      simp only [List.getElem_drop, List.getElem_range]
      omega
    omega
  have hfree_mod : ∀ k ∈ freeIdx, K ≤ k % p := fun k hk => by
    simp only [freeIdx, List.mem_append] at hk
    rcases hk with h | h
    · obtain ⟨idx, _, rfl⟩ := List.mem_iff_getElem.1 h
      simp only [List.getElem_drop, List.getElem_range]
      have hlt : K + idx < p := by
        have h1 := List.mem_range.1 (List.mem_of_mem_drop h)
        simpa [List.getElem_drop, List.getElem_range] using h1
      rw [Nat.mod_eq_of_lt hlt]
      omega
    · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 h
      simp only [List.getElem_drop, List.getElem_range] at hidx ⊢
      have hlt : K + idx < p := by
        simp only [List.length_drop, List.length_range] at hidx; omega
      have hmod : (p + K + idx) % p = K + idx := by
        rw [add_assoc, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
      rw [hmod]
      omega
  have hsT_le : singlesT.length ≤ freeIdx.length := by
    have h1 : singlesT.length ≤ singles.length := List.length_filter_le _ _
    omega
  have hsF_le : singlesF.length ≤ freeIdx.length := by
    have h1 : singlesF.length ≤ singles.length := List.length_filter_le _ _
    omega
  let ι : Fin N → DihedralGroup (2 * p) := fun u =>
    if hu0 : u ∈ pairs0 then
      let idx := pairs0.idxOf u
      if col u.1 then DihedralGroup.sr (idx : ZMod (2 * p))
      else DihedralGroup.r (idx : ZMod (2 * p))
    else if hu1 : u ∈ pairs1 then
      let u0 := (partner u).getD u
      let idx := pairs0.idxOf u0
      if col u.1 then DihedralGroup.sr ((idx + p : ℕ) : ZMod (2 * p))
      else DihedralGroup.r ((idx + p : ℕ) : ZMod (2 * p))
    else if col u.1 then
      DihedralGroup.sr ((freeIdx.getD (singlesT.idxOf u) 0 : ℕ) : ZMod (2 * p))
    else
      DihedralGroup.r ((freeIdx.getD (singlesF.idxOf u) 0 : ℕ) : ZMod (2 * p))
  have hcov : ∀ u : Fin N, u ∈ pairs0 ∨ u ∈ pairs1 ∨ u ∈ singles := fun u => by
    cases hp : partner u with
    | none => right; right; simp [singles, hp]
    | some v =>
      rcases lt_trichotomy u.1 v.1 with hlt | heq | hgt
      · left
        simp only [pairs0, List.mem_filter, List.mem_finRange, true_and, hp]
        exact decide_eq_true hlt
      · exact absurd (Fin.ext heq) (partner_ne hp)
      · right; left
        rw [hp1_mem_iff]
        refine ⟨v, ?_, partner_symm hp⟩
        simp only [pairs0, List.mem_filter, List.mem_finRange, true_and, partner_symm hp]
        exact decide_eq_true hgt
  have hι_p0 (u : Fin N) (h : u ∈ pairs0) : ι u =
      if col u.1 then DihedralGroup.sr (pairs0.idxOf u : ZMod (2 * p))
      else DihedralGroup.r (pairs0.idxOf u : ZMod (2 * p)) := by
    dsimp only [ι]; exact dite_eq_left h
  have hι_p1 (u : Fin N) (h : u ∈ pairs1) : ι u =
      if col u.1 then DihedralGroup.sr (((pairs0.idxOf ((partner u).getD u) +
        p : ℕ) : ZMod (2 * p)))
      else DihedralGroup.r (((pairs0.idxOf ((partner u).getD u) + p : ℕ) : ZMod (2 * p))) := by
    dsimp only [ι]
    rw [dite_eq_right (fun h0 => hpart_disj01 u h0 h), dite_eq_left h]
  have hι_s (u : Fin N) (h0 : u ∉ pairs0) (h1 : u ∉ pairs1) : ι u =
      if col u.1 then DihedralGroup.sr ((freeIdx.getD (singlesT.idxOf u) 0 : ℕ) : ZMod (2 * p))
      else DihedralGroup.r ((freeIdx.getD (singlesF.idxOf u) 0 : ℕ) : ZMod (2 * p)) := by
    dsimp only [ι]
    rw [dite_eq_right h0, dite_eq_right h1]
  have hcol_match (u : Fin N) :
      (∃ k : ZMod (2 * p), ι u = DihedralGroup.sr k) ↔ col u.1 = true := by
    dsimp only [ι]
    by_cases h1 : u ∈ pairs0 <;> by_cases h2 : u ∈ pairs1 <;> cases hc : col u.1 <;>
      simp [h1, h2]
  have hzmod_inj {a b : ℕ} (ha : a < 2 * p) (hb : b < 2 * p)
      (h : (a : ZMod (2 * p)) = (b : ZMod (2 * p))) : a = b := by
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
  have hι_inj : Function.Injective ι := by
    intro u₁ u₂ heq
    have hc12 : col u₁.1 = col u₂.1 := by
      have h1 := hcol_match u₁
      have h2 := hcol_match u₂
      rw [heq] at h1
      cases c1 : col u₁.1 <;> cases c2 : col u₂.1 <;>
        simp only [c1, c2, Bool.false_eq_true, iff_false, iff_true] at h1 h2 ⊢ <;>
        tauto
    have extract_eq {a b : ZMod (2 * p)} (c : Bool)
        (h : (if c = true then DihedralGroup.sr a else DihedralGroup.r a) =
             (if c = true then DihedralGroup.sr b else DihedralGroup.r b)) : a = b := by
      cases c <;> simpa using h
    rcases hcov u₁ with h1 | h1 | h1 <;> rcases hcov u₂ with h2 | h2 | h2
    · -- both in pairs0
      rw [hι_p0 u₁ h1, hι_p0 u₂ h2, ← hc12] at heq
      have hzeq := extract_eq (col u₁.1) heq
      have hi1 := List.idxOf_lt_length_iff.2 h1
      have hi2 := List.idxOf_lt_length_iff.2 h2
      have hinj := hzmod_inj (by omega) (by omega) hzeq
      have hget := congrArg (fun i => pairs0.getD i u₁) hinj
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some,
        List.getElem_idxOf hi1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2,
        Option.getD_some, List.getElem_idxOf hi2] at hget
      exact hget
    · -- u1 in pairs0, u2 in pairs1
      exfalso
      rw [hι_p0 u₁ h1, hι_p1 u₂ h2, ← hc12] at heq
      have hzeq := extract_eq (col u₁.1) heq
      have hi1 := List.idxOf_lt_length_iff.2 h1
      have ⟨u₀, hu₀, _⟩ := hp1_spec u₂ h2
      have hu₀0 : u₀ ∈ pairs0 := by
        obtain ⟨u₀', hu₀', hu₀'p⟩ := (hp1_mem_iff u₂).1 h2
        rw [partner_symm hu₀'p] at hu₀
        obtain rfl := Option.some.inj hu₀
        exact hu₀'
      have hi2 := List.idxOf_lt_length_iff.2 hu₀0
      have hu2p : (partner u₂).getD u₂ = u₀ := by simp [hu₀]
      rw [hu2p] at hzeq
      have hinj := hzmod_inj (by omega) (by omega) hzeq
      omega
    · -- u1 in pairs0, u2 in singles
      exfalso
      rw [hι_p0 u₁ h1, hι_s u₂ (fun h => hpart_disj0s u₂ h h2)
        (fun h => hpart_disj1s u₂ h h2), ← hc12] at heq
      have hi1 := List.idxOf_lt_length_iff.2 h1
      cases hc : col u₁.1
      · have h2F : u₂ ∈ singlesF := by simp [singlesF, h2, ← hc12, hc]
        have hs2F := List.idxOf_lt_length_iff.2 h2F
        have hlt2 : singlesF.idxOf u₂ < freeIdx.length := hs2F.trans_le hsF_le
        have hmem2 : freeIdx.getD (singlesF.idxOf u₂) 0 ∈ freeIdx := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2, Option.getD_some]
          exact List.getElem_mem hlt2
        rw [hc, ite_eq_right (by decide), ite_eq_right (by decide)] at heq
        have hinj := hzmod_inj (by omega) (hfree_lt _ hmem2) (DihedralGroup.r.inj heq)
        have hmod := hfree_mod _ hmem2
        rw [← hinj, Nat.mod_eq_of_lt (by omega)] at hmod
        omega
      · have h2T : u₂ ∈ singlesT := by simp [singlesT, h2, ← hc12, hc]
        have hs2T := List.idxOf_lt_length_iff.2 h2T
        have hlt2 : singlesT.idxOf u₂ < freeIdx.length := hs2T.trans_le hsT_le
        have hmem2 : freeIdx.getD (singlesT.idxOf u₂) 0 ∈ freeIdx := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2, Option.getD_some]
          exact List.getElem_mem hlt2
        rw [hc, ite_eq_left rfl, ite_eq_left rfl] at heq
        have hinj := hzmod_inj (by omega) (hfree_lt _ hmem2) (DihedralGroup.sr.inj heq)
        have hmod := hfree_mod _ hmem2
        rw [← hinj, Nat.mod_eq_of_lt (by omega)] at hmod
        omega
    · -- u1 in pairs1, u2 in pairs0
      exfalso
      rw [hι_p1 u₁ h1, hι_p0 u₂ h2, ← hc12] at heq
      have hzeq := extract_eq (col u₁.1) heq
      have hi2 := List.idxOf_lt_length_iff.2 h2
      have ⟨u₀, hu₀, _⟩ := hp1_spec u₁ h1
      have hu₀0 : u₀ ∈ pairs0 := by
        obtain ⟨u₀', hu₀', hu₀'p⟩ := (hp1_mem_iff u₁).1 h1
        rw [partner_symm hu₀'p] at hu₀
        obtain rfl := Option.some.inj hu₀
        exact hu₀'
      have hi1 := List.idxOf_lt_length_iff.2 hu₀0
      have hu1p : (partner u₁).getD u₁ = u₀ := by simp [hu₀]
      rw [hu1p] at hzeq
      have hinj := hzmod_inj (by omega) (by omega) hzeq
      omega
    · -- both in pairs1
      rw [hι_p1 u₁ h1, hι_p1 u₂ h2, ← hc12] at heq
      have hzeq := extract_eq (col u₁.1) heq
      have ⟨u₀₁, hu₀₁, _⟩ := hp1_spec u₁ h1
      have ⟨u₀₂, hu₀₂, _⟩ := hp1_spec u₂ h2
      have hu₀₁0 : u₀₁ ∈ pairs0 := by
        obtain ⟨x, hx, hxp⟩ := (hp1_mem_iff u₁).1 h1
        rw [partner_symm hxp] at hu₀₁; obtain rfl := Option.some.inj hu₀₁; exact hx
      have hu₀₂0 : u₀₂ ∈ pairs0 := by
        obtain ⟨x, hx, hxp⟩ := (hp1_mem_iff u₂).1 h2
        rw [partner_symm hxp] at hu₀₂; obtain rfl := Option.some.inj hu₀₂; exact hx
      have hi1 := List.idxOf_lt_length_iff.2 hu₀₁0
      have hi2 := List.idxOf_lt_length_iff.2 hu₀₂0
      have hp_eq1 : (partner u₁).getD u₁ = u₀₁ := by simp [hu₀₁]
      have hp_eq2 : (partner u₂).getD u₂ = u₀₂ := by simp [hu₀₂]
      rw [hp_eq1, hp_eq2] at hzeq
      have hinj := hzmod_inj (by omega) (by omega) hzeq
      have hu₀eq : u₀₁ = u₀₂ := by
        have hget := congrArg (fun i => pairs0.getD i u₀₁) (by omega : pairs0.idxOf u₀₁ =
          pairs0.idxOf u₀₂)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some,
          List.getElem_idxOf hi1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2,
          Option.getD_some, List.getElem_idxOf hi2] at hget
        exact hget
      subst hu₀eq
      have hp1' := partner_symm hu₀₁
      have hp2' := partner_symm hu₀₂
      rw [hp1'] at hp2'
      exact Option.some.inj hp2'
    · -- u1 in pairs1, u2 in singles
      exfalso
      rw [hι_p1 u₁ h1, hι_s u₂ (fun h => hpart_disj0s u₂ h h2)
        (fun h => hpart_disj1s u₂ h h2), ← hc12] at heq
      have ⟨u₀, hu₀, _⟩ := hp1_spec u₁ h1
      have hu₀0 : u₀ ∈ pairs0 := by
        obtain ⟨x, hx, hxp⟩ := (hp1_mem_iff u₁).1 h1
        rw [partner_symm hxp] at hu₀; obtain rfl := Option.some.inj hu₀; exact hx
      have hi1 := List.idxOf_lt_length_iff.2 hu₀0
      have hp_eq1 : (partner u₁).getD u₁ = u₀ := by simp [hu₀]
      rw [hp_eq1] at heq
      cases hc : col u₁.1
      · have h2F : u₂ ∈ singlesF := by simp [singlesF, h2, ← hc12, hc]
        have hs2F := List.idxOf_lt_length_iff.2 h2F
        have hlt2 : singlesF.idxOf u₂ < freeIdx.length := hs2F.trans_le hsF_le
        have hmem2 : freeIdx.getD (singlesF.idxOf u₂) 0 ∈ freeIdx := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2, Option.getD_some]
          exact List.getElem_mem hlt2
        rw [hc, ite_eq_right (by decide), ite_eq_right (by decide)] at heq
        have hinj := hzmod_inj (by omega) (hfree_lt _ hmem2) (DihedralGroup.r.inj heq)
        have hmod := hfree_mod _ hmem2
        rw [← hinj, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod
        omega
      · have h2T : u₂ ∈ singlesT := by simp [singlesT, h2, ← hc12, hc]
        have hs2T := List.idxOf_lt_length_iff.2 h2T
        have hlt2 : singlesT.idxOf u₂ < freeIdx.length := hs2T.trans_le hsT_le
        have hmem2 : freeIdx.getD (singlesT.idxOf u₂) 0 ∈ freeIdx := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2, Option.getD_some]
          exact List.getElem_mem hlt2
        rw [hc, ite_eq_left rfl, ite_eq_left rfl] at heq
        have hinj := hzmod_inj (by omega) (hfree_lt _ hmem2) (DihedralGroup.sr.inj heq)
        have hmod := hfree_mod _ hmem2
        rw [← hinj, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod
        omega
    · -- u1 in singles, u2 in pairs0
      exfalso
      rw [hι_s u₁ (fun h => hpart_disj0s u₁ h h1)
        (fun h => hpart_disj1s u₁ h h1), hι_p0 u₂ h2, ← hc12] at heq
      have hi2 := List.idxOf_lt_length_iff.2 h2
      cases hc : col u₁.1
      · have h1F : u₁ ∈ singlesF := by simp [singlesF, h1, hc]
        have hs1F := List.idxOf_lt_length_iff.2 h1F
        have hlt1 : singlesF.idxOf u₁ < freeIdx.length := hs1F.trans_le hsF_le
        have hmem1 : freeIdx.getD (singlesF.idxOf u₁) 0 ∈ freeIdx := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1, Option.getD_some]
          exact List.getElem_mem hlt1
        rw [hc, ite_eq_right (by decide), ite_eq_right (by decide)] at heq
        have hinj := hzmod_inj (hfree_lt _ hmem1) (by omega) (DihedralGroup.r.inj heq)
        have hmod := hfree_mod _ hmem1
        rw [hinj, Nat.mod_eq_of_lt (by omega)] at hmod
        omega
      · have h1T : u₁ ∈ singlesT := by simp [singlesT, h1, hc]
        have hs1T := List.idxOf_lt_length_iff.2 h1T
        have hlt1 : singlesT.idxOf u₁ < freeIdx.length := hs1T.trans_le hsT_le
        have hmem1 : freeIdx.getD (singlesT.idxOf u₁) 0 ∈ freeIdx := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1, Option.getD_some]
          exact List.getElem_mem hlt1
        rw [hc, ite_eq_left rfl, ite_eq_left rfl] at heq
        have hinj := hzmod_inj (hfree_lt _ hmem1) (by omega) (DihedralGroup.sr.inj heq)
        have hmod := hfree_mod _ hmem1
        rw [hinj, Nat.mod_eq_of_lt (by omega)] at hmod
        omega
    · -- u1 in singles, u2 in pairs1
      exfalso
      rw [hι_s u₁ (fun h => hpart_disj0s u₁ h h1)
        (fun h => hpart_disj1s u₁ h h1), hι_p1 u₂ h2, ← hc12] at heq
      have ⟨u₀, hu₀, _⟩ := hp1_spec u₂ h2
      have hu₀0 : u₀ ∈ pairs0 := by
        obtain ⟨x, hx, hxp⟩ := (hp1_mem_iff u₂).1 h2
        rw [partner_symm hxp] at hu₀; obtain rfl := Option.some.inj hu₀; exact hx
      have hi2 := List.idxOf_lt_length_iff.2 hu₀0
      have hp_eq2 : (partner u₂).getD u₂ = u₀ := by simp [hu₀]
      rw [hp_eq2] at heq
      cases hc : col u₁.1
      · have h1F : u₁ ∈ singlesF := by simp [singlesF, h1, hc]
        have hs1F := List.idxOf_lt_length_iff.2 h1F
        have hlt1 : singlesF.idxOf u₁ < freeIdx.length := hs1F.trans_le hsF_le
        have hmem1 : freeIdx.getD (singlesF.idxOf u₁) 0 ∈ freeIdx := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1, Option.getD_some]
          exact List.getElem_mem hlt1
        rw [hc, ite_eq_right (by decide), ite_eq_right (by decide)] at heq
        have hinj := hzmod_inj (hfree_lt _ hmem1) (by omega) (DihedralGroup.r.inj heq)
        have hmod := hfree_mod _ hmem1
        rw [hinj, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod
        omega
      · have h1T : u₁ ∈ singlesT := by simp [singlesT, h1, hc]
        have hs1T := List.idxOf_lt_length_iff.2 h1T
        have hlt1 : singlesT.idxOf u₁ < freeIdx.length := hs1T.trans_le hsT_le
        have hmem1 : freeIdx.getD (singlesT.idxOf u₁) 0 ∈ freeIdx := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1, Option.getD_some]
          exact List.getElem_mem hlt1
        rw [hc, ite_eq_left rfl, ite_eq_left rfl] at heq
        have hinj := hzmod_inj (hfree_lt _ hmem1) (by omega) (DihedralGroup.sr.inj heq)
        have hmod := hfree_mod _ hmem1
        rw [hinj, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod
        omega
    · -- both in singles
      rw [hι_s u₁ (fun h => hpart_disj0s u₁ h h1) (fun h => hpart_disj1s u₁ h h1),
        hι_s u₂ (fun h => hpart_disj0s u₂ h h2) (fun h => hpart_disj1s u₂ h h2), ← hc12] at heq
      cases hc : col u₁.1
      · have h1F : u₁ ∈ singlesF := by simp [singlesF, h1, hc]
        have h2F : u₂ ∈ singlesF := by simp [singlesF, h2, ← hc12, hc]
        have hs1F := List.idxOf_lt_length_iff.2 h1F
        have hs2F := List.idxOf_lt_length_iff.2 h2F
        have hlt1 : singlesF.idxOf u₁ < freeIdx.length := hs1F.trans_le hsF_le
        have hlt2 : singlesF.idxOf u₂ < freeIdx.length := hs2F.trans_le hsF_le
        have hmem1 : freeIdx.getD (singlesF.idxOf u₁) 0 ∈ freeIdx := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1, Option.getD_some]
          exact List.getElem_mem hlt1
        have hmem2 : freeIdx.getD (singlesF.idxOf u₂) 0 ∈ freeIdx := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2, Option.getD_some]
          exact List.getElem_mem hlt2
        rw [hc, ite_eq_right (by decide), ite_eq_right (by decide)] at heq
        have hnat := hzmod_inj (hfree_lt _ hmem1) (hfree_lt _ hmem2) (DihedralGroup.r.inj heq)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1, Option.getD_some,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2, Option.getD_some] at hnat
        have hidxeq := hfree_nd.getElem_inj_iff.1 hnat
        have hget := congrArg (fun i => singlesF.getD i u₁) hidxeq
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs1F, Option.getD_some,
          List.getElem_idxOf hs1F, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs2F,
          Option.getD_some, List.getElem_idxOf hs2F] at hget
        exact hget
      · have h1T : u₁ ∈ singlesT := by simp [singlesT, h1, hc]
        have h2T : u₂ ∈ singlesT := by simp [singlesT, h2, ← hc12, hc]
        have hs1T := List.idxOf_lt_length_iff.2 h1T
        have hs2T := List.idxOf_lt_length_iff.2 h2T
        have hlt1 : singlesT.idxOf u₁ < freeIdx.length := hs1T.trans_le hsT_le
        have hlt2 : singlesT.idxOf u₂ < freeIdx.length := hs2T.trans_le hsT_le
        have hmem1 : freeIdx.getD (singlesT.idxOf u₁) 0 ∈ freeIdx := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1, Option.getD_some]
          exact List.getElem_mem hlt1
        have hmem2 : freeIdx.getD (singlesT.idxOf u₂) 0 ∈ freeIdx := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2, Option.getD_some]
          exact List.getElem_mem hlt2
        rw [hc, ite_eq_left rfl, ite_eq_left rfl] at heq
        have hnat := hzmod_inj (hfree_lt _ hmem1) (hfree_lt _ hmem2) (DihedralGroup.sr.inj heq)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1, Option.getD_some,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2, Option.getD_some] at hnat
        have hidxeq := hfree_nd.getElem_inj_iff.1 hnat
        have hget := congrArg (fun i => singlesT.getD i u₁) hidxeq
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs1T, Option.getD_some,
          List.getElem_idxOf hs1T, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs2T,
          Option.getD_some, List.getElem_idxOf hs2T] at hget
        exact hget
  refine ⟨ι, hι_inj, fun e he => ?_⟩
  have hb := normWithStar_edges_bounded G e he
  let u : Fin N := ⟨e.1, hb.1⟩
  let v : Fin N := ⟨e.2, hb.2.1⟩
  have hne : ι u ≠ ι v := fun h => hb.2.2 (congrArg Fin.val (hι_inj h))
  rw [lemma17_dihedral_orderTwoCosets_pair hp_pos hne]
  by_cases hcc : col u.1 = col v.1
  · left
    have hadj : G'.toSimpleGraph.Adj u.1 v.1 :=
      Graph.toSimpleGraph_adj.2 ⟨hb.2.2, Or.inl he⟩
    have hpu : partner u = some v := (partner_some_iff u v).2 ⟨hadj, hcc⟩
    have hpv : partner v = some u := partner_symm hpu
    rcases lt_or_gt_of_ne (show u.1 ≠ v.1 from hb.2.2) with hlt | hgt
    · have hu0 : u ∈ pairs0 := by
        simp only [pairs0, List.mem_filter, List.mem_finRange, true_and, hpu]
        exact decide_eq_true hlt
      have hv1 : v ∈ pairs1 := (hp1_mem_iff v).2 ⟨u, hu0, hpu⟩
      have hvp : (partner v).getD v = u := by simp [hpv]
      rw [hι_p0 u hu0, hι_p1 v hv1, hvp, ← hcc]
      cases col u.1
      · simp [DihedralGroup.r_mul_r, ← Nat.cast_add]
      · simp [DihedralGroup.sr_mul_r, ← Nat.cast_add]
    · have hv0 : v ∈ pairs0 := by
        simp only [pairs0, List.mem_filter, List.mem_finRange, true_and, hpv]
        exact decide_eq_true hgt
      have hu1 : u ∈ pairs1 := (hp1_mem_iff u).2 ⟨v, hv0, hpv⟩
      have hup : (partner u).getD u = v := by simp [hpu]
      rw [hι_p1 u hu1, hι_p0 v hv0, hup, ← hcc]
      have hp_mod : ((pairs0.idxOf v : ℕ) : ZMod (2 * p)) =
          ((pairs0.idxOf v + p : ℕ) : ZMod (2 * p)) + (p : ZMod (2 * p)) := by
        have h1 : (pairs0.idxOf v + p + p : ℕ) = pairs0.idxOf v + (2 * p) := by omega
        calc ((pairs0.idxOf v : ℕ) : ZMod (2 * p))
            = ((pairs0.idxOf v : ℕ) : ZMod (2 * p)) + ((2 * p : ℕ) : ZMod (2 * p)) := by
                rw [ZMod.natCast_self, add_zero]
          _ = ((pairs0.idxOf v + (2 * p) : ℕ) : ZMod (2 * p)) := by rw [Nat.cast_add]
          _ = ((pairs0.idxOf v + p + p : ℕ) : ZMod (2 * p)) := by rw [← h1]
          _ = ((pairs0.idxOf v + p : ℕ) : ZMod (2 * p)) + (p : ZMod (2 * p)) := by
                rw [Nat.cast_add]
      cases col u.1
      · simp only [Bool.false_eq_true, ↓reduceIte, DihedralGroup.r_mul_r]
        exact congrArg DihedralGroup.r hp_mod
      · simp only [↓reduceIte, DihedralGroup.sr_mul_r]
        exact congrArg DihedralGroup.sr hp_mod
  · right
    rcases hu_d : ι u with ku | lu <;> rcases hv_d : ι v with kv | lv
    · exfalso
      have hfu : col u.1 ≠ true := fun h => by
        obtain ⟨k, hk⟩ := (hcol_match u).2 h
        rw [hu_d] at hk; cases hk
      have hfv : col v.1 ≠ true := fun h => by
        obtain ⟨k, hk⟩ := (hcol_match v).2 h
        rw [hv_d] at hk; cases hk
      have huf : col u.1 = false := Bool.eq_false_iff.2 hfu
      have hvf : col v.1 = false := Bool.eq_false_iff.2 hfv
      exact hcc (huf.trans hvf.symm)
    · exact ⟨ku, lv, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨kv, lu, Or.inr ⟨rfl, rfl⟩⟩
    · exfalso
      have htu : col u.1 = true := (hcol_match u).1 ⟨lu, hu_d⟩
      have htv : col v.1 = true := (hcol_match v).1 ⟨lv, hv_d⟩
      exact hcc (htu.trans htv.symm)

@[instance_reducible]
private def groupOfEquiv {α G : Type*} [Group G] (e : α ≃ G) : Group α where
  mul a b := e.symm (e a * e b)
  one := e.symm 1
  inv a := e.symm (e a)⁻¹
  div a b := e.symm (e a * (e b)⁻¹)
  npow n a := e.symm (e a ^ n)
  zpow z a := e.symm (e a ^ z)
  mul_assoc a b c := e.injective (by
    change e (e.symm (e (e.symm (e a * e b)) * e c)) =
      e (e.symm (e a * e (e.symm (e b * e c))))
    simp [mul_assoc])
  one_mul a := e.injective (by
    change e (e.symm (e (e.symm 1) * e a)) = e a; simp)
  mul_one a := e.injective (by
    change e (e.symm (e a * e (e.symm 1))) = e a; simp)
  inv_mul_cancel a := e.injective (by
    change e (e.symm (e (e.symm (e a)⁻¹) * e a)) = e (e.symm 1); simp)
  div_eq_mul_inv a b := e.injective (by
    change e (e.symm (e a * (e b)⁻¹)) = e (e.symm (e a * e (e.symm (e b)⁻¹))); simp)
  npow_zero a := e.injective (by
    change e (e.symm (e a ^ 0)) = e (e.symm 1); simp)
  npow_succ n a := e.injective (by
    change e (e.symm (e a ^ (n + 1))) = e (e.symm (e (e.symm (e a ^ n)) * e a))
    simp [pow_succ])
  zpow_zero' a := e.injective (by
    change e (e.symm (e a ^ (0 : ℤ))) = e (e.symm 1); simp)
  zpow_succ' n a := e.injective (by
    change e (e.symm (e a ^ (Int.ofNat n.succ))) =
      e (e.symm (e (e.symm (e a ^ (n : ℤ))) * e a))
    rw [e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply, Int.ofNat_eq_natCast,
      zpow_natCast, zpow_natCast, pow_succ])
  zpow_neg' n a := e.injective (by
    change e (e.symm (e a ^ Int.negSucc n)) =
      e (e.symm (e (e.symm (e a ^ ((n + 1 : ℕ) : ℤ))))⁻¹)
    rw [e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply, zpow_negSucc, zpow_natCast])

private theorem groupOfEquiv_mul {α G : Type*} [Group G] (e : α ≃ G) (a b : α) :
    @HMul.hMul α α α (@instHMul α (groupOfEquiv e).toMulOneClass.toMul) a b =
      e.symm (e a * e b) := rfl

private theorem groupOfEquiv_inv {α G : Type*} [Group G] (e : α ≃ G) (a : α) :
    @Inv.inv α (groupOfEquiv e).toInv a = e.symm (e a)⁻¹ := rfl

private theorem mem_meta_sigmaHeap_backward (G : Graph)
    (hG : G ∈ MatchingBipartite) : toCosetStructure G ∈ Meta sigmaHeap := by
  classical
  obtain ⟨ι, hι_inj, hedge_cos⟩ := exists_dihedral_inj_of_matchingBipartite G hG
  let n := G.distinctVertices.length
  let N := n + 5
  let G' := normWithStar G
  let p := findPrimeGe5 N
  obtain ⟨hp5, hpPrime, hN2p⟩ := findPrimeGe5_spec N
  have hp_pos : 0 < p := hpPrime.pos
  have hp_ne0 : NeZero (2 * p) := ⟨by omega⟩
  have hzmod_inj {a b : ℕ} (ha : a < 2 * p) (hb : b < 2 * p)
      (h : (a : ZMod (2 * p)) = (b : ZMod (2 * p))) : a = b := by
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
  let B := toCosetStructure G
  have hBcard : B.card = 4 * p := rfl
  let allD : List (DihedralGroup (2 * p)) :=
    (List.finRange (2 * p)).map (fun i : Fin (2 * p) => DihedralGroup.r (i.1 : ZMod (2 * p))) ++
    (List.finRange (2 * p)).map (fun i : Fin (2 * p) => DihedralGroup.sr (i.1 : ZMod (2 * p)))
  have hallD_len : allD.length = 4 * p := by
    simp only [allD, List.length_append, List.length_map, List.length_finRange]; omega
  have hallD_nd : allD.Nodup := by
    refine List.Nodup.append ?_ ?_ ?_
    · refine (List.nodup_finRange (2 * p)).map fun a b h => Fin.ext ?_
      exact hzmod_inj a.2 b.2 (DihedralGroup.r.inj h)
    · refine (List.nodup_finRange (2 * p)).map fun a b h => Fin.ext ?_
      exact hzmod_inj a.2 b.2 (DihedralGroup.sr.inj h)
    · intro x h1 h2
      simp only [List.mem_map, List.mem_finRange, true_and] at h1 h2
      obtain ⟨_, rfl⟩ := h1
      obtain ⟨_, h2'⟩ := h2
      cases h2'
  have hallD_mem : ∀ d : DihedralGroup (2 * p), d ∈ allD := fun d => by
    simp only [allD, List.mem_append, List.mem_map, List.mem_finRange, true_and]
    rcases d with k | l
    · left; exact ⟨⟨k.val, ZMod.val_lt k⟩, by simp⟩
    · right; exact ⟨⟨l.val, ZMod.val_lt l⟩, by simp⟩
  let used : List (DihedralGroup (2 * p)) := (List.finRange N).map ι
  have hused_len : used.length = N := by simp [used]
  have hused_nd : used.Nodup := (List.nodup_finRange N).map hι_inj
  let rest : List (DihedralGroup (2 * p)) := allD.filter fun d => !used.contains d
  have hrest_nd : rest.Nodup := hallD_nd.filter _
  let enumD : List (DihedralGroup (2 * p)) := used ++ rest
  have henum_nd : enumD.Nodup := by
    refine List.Nodup.append hused_nd hrest_nd fun d h1 h2 => ?_
    simp only [rest, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h2
    exact h2.2 h1
  have henum_mem : ∀ d : DihedralGroup (2 * p), d ∈ enumD := fun d => by
    by_cases h : d ∈ used
    · exact List.mem_append_left _ h
    · refine List.mem_append_right _ (List.mem_filter.2 ⟨hallD_mem d, ?_⟩)
      simp [h]
  have henum_len : enumD.length = B.card := by
    have hfs : enumD.toFinset = allD.toFinset := by
      ext d
      simp only [List.mem_toFinset]
      exact ⟨fun _ => hallD_mem d, fun _ => henum_mem d⟩
    have hc := congrArg Finset.card hfs
    rw [List.toFinset_card_of_nodup henum_nd, List.toFinset_card_of_nodup hallD_nd, hallD_len] at hc
    exact hc.trans hBcard.symm
  let toD : Fin B.card → DihedralGroup (2 * p) := fun x => enumD[x.1]'(by omega)
  have htod_bij : Function.Bijective toD := by
    constructor
    · intro a b hab
      exact Fin.ext (henum_nd.getElem_inj_iff.1 hab)
    · intro d
      obtain ⟨k, hk, hkd⟩ := List.mem_iff_getElem.1 (henum_mem d)
      exact ⟨⟨k, by omega⟩, hkd⟩
  let eD : Fin B.card ≃ DihedralGroup (2 * p) := Equiv.ofBijective toD htod_bij
  have heD_ι (u : Fin N) : eD ⟨u.1, by rw [hBcard]; omega⟩ = ι u := by
    change enumD[u.1]'(by omega) = ι u
    have huN : u.1 < used.length := by rw [hused_len]; exact u.2
    rw [List.getElem_append_left huN]
    simp [used]
  let grp : Group (Fin B.card) := groupOfEquiv eD
  let m : (Fin 3 → Fin B.card) → Fin B.card :=
    fun a => eD.symm (eD (a 0) * (eD (a 1))⁻¹ * eD (a 2))
  have hmGrp : ∀ x y z : Fin B.card, m ![x, y, z] =
      @HMul.hMul _ _ _ (@instHMul _ grp.toMulOneClass.toMul)
        (@HMul.hMul _ _ _ (@instHMul _ grp.toMulOneClass.toMul) x (@Inv.inv _ grp.toInv y)) z :=
    fun x y z => by
      have h0 : (![x, y, z] : Fin 3 → Fin B.card) 0 = x := rfl
      have h1 : (![x, y, z] : Fin 3 → Fin B.card) 1 = y := rfl
      have h2 : (![x, y, z] : Fin 3 → Fin B.card) 2 = z := rfl
      dsimp only [m, grp]
      rw [h0, h1, h2, groupOfEquiv_mul, groupOfEquiv_inv, groupOfEquiv_mul,
        eD.apply_symm_apply, eD.apply_symm_apply]
  have hmPoly : B.IsPoly m := by
    intro r a ha
    have hr_edges : r.1 < G'.edges.length := by
      have hlen : B.rels.length = G'.edges.length := by
        rw [show B.rels = _ from toCosetStructure_rels_eq G, List.length_map]
      exact lt_of_lt_of_eq r.isLt hlen
    let e := G'.edges[r.1]'hr_edges
    have he : e ∈ G'.edges := List.getElem_mem hr_edges
    have hb := normWithStar_edges_bounded G e he
    let u : Fin N := ⟨e.1, hb.1⟩
    let v : Fin N := ⟨e.2, hb.2.1⟩
    have hget_B : B.rels[r.1]'r.isLt = (1, [[e.1], [e.2]]) := by
      have h1 := congrArg (fun l => l[r.1]?) (toCosetStructure_rels_eq G)
      rw [List.getElem?_eq_getElem r.isLt, List.getElem?_map,
        List.getElem?_eq_getElem hr_edges] at h1
      exact Option.some.inj h1
    have har : (B.rels[r.1]'r.isLt).1 = 1 := congrArg Prod.fst hget_B
    let p0 : Fin (B.rels[r.1]'r.isLt).1 := ⟨0, by rw [har]; exact Nat.zero_lt_one⟩
    have hp0_eq : ∀ q : Fin (B.rels[r.1]'r.isLt).1, q = p0 := fun q =>
      Fin.ext (Nat.lt_one_iff.mp (lt_of_lt_of_eq q.isLt har))
    let u₀ : Fin B.card := ⟨e.1, by rw [hBcard]; omega⟩
    let v₀ : Fin B.card := ⟨e.2, by rw [hBcard]; omega⟩
    let R_D : Set (Fin (B.rels[r.1]'r.isLt).1 → DihedralGroup (2 * p)) :=
      {y | (fun pos => eD.symm (y pos)) ∈ B.relSet r}
    have hRne : R_D.Nonempty := by
      refine ⟨fun _ => ι u, ?_⟩
      change (List.ofFn fun _ : Fin (B.rels[r.1]'r.isLt).1 => (eD.symm (ι u)).1) ∈
        (B.rels[r.1]'r.isLt).2
      have hedu : eD.symm (ι u) = u₀ := by
        apply eD.injective; rw [eD.apply_symm_apply]; exact (heD_ι u).symm
      rw [hedu, congrArg Prod.snd hget_B, list_ofFn_len1 har u₀.1]
      simp [u₀]
    obtain ⟨gD, HD, _, hcosD⟩ := hedge_cos e he
    let g1 : Fin (B.rels[r.1]'r.isLt).1 → DihedralGroup (2 * p) := fun _ => gD
    let H1 : Subgroup (Fin (B.rels[r.1]'r.isLt).1 → DihedralGroup (2 * p)) :=
      { carrier := {h | h p0 ∈ HD}
        mul_mem' := fun ha' hb' => HD.mul_mem ha' hb'
        one_mem' := HD.one_mem
        inv_mem' := fun ha' => HD.inv_mem ha' }
    have hcos_eq : R_D = {x | ∃ h ∈ H1, x = g1 * h} := by
      ext x
      have hx_list : (List.ofFn fun q : Fin (B.rels[r.1]'r.isLt).1 => (eD.symm (x q)).1) =
          [(eD.symm (x p0)).1] := by
        rw [show (fun q : Fin (B.rels[r.1]'r.isLt).1 => (eD.symm (x q)).1) =
            fun _ => (eD.symm (x p0)).1 from
          funext fun q => congrArg Fin.val (congrArg (fun q' => eD.symm (x q')) (hp0_eq q)),
          list_ofFn_len1 har _]
      have hmem_iff : x ∈ R_D ↔ eD.symm (x p0) = u₀ ∨ eD.symm (x p0) = v₀ := by
        change (List.ofFn fun q : Fin (B.rels[r.1]'r.isLt).1 => (eD.symm (x q)).1) ∈
          (B.rels[r.1]'r.isLt).2 ↔ _
        rw [hx_list, congrArg Prod.snd hget_B]
        simp only [List.mem_cons, List.not_mem_nil, or_false, List.cons.injEq, and_true]
        constructor
        · rintro (h | h) <;> [exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)]
        · rintro (h | h) <;> [exact Or.inl (congrArg Fin.val h); exact Or.inr (congrArg Fin.val h)]
      rw [hmem_iff]
      constructor
      · intro hxuv
        have hxD : x p0 ∈ ({ι u, ι v} : Set (DihedralGroup (2 * p))) := by
          rcases hxuv with h | h
          · left
            have hx0 : x p0 = eD u₀ := by rw [← h, eD.apply_symm_apply]
            rw [hx0]; exact heD_ι u
          · right
            have hx0 : x p0 = eD v₀ := by rw [← h, eD.apply_symm_apply]
            rw [hx0]; exact heD_ι v
        rw [hcosD] at hxD
        obtain ⟨hD, hhD, hEq⟩ := hxD
        refine ⟨fun _ => hD, hhD, ?_⟩
        ext q
        rw [hp0_eq q]
        exact hEq
      · rintro ⟨h, hhH, rfl⟩
        have hxD : (g1 * h) p0 ∈ {y | ∃ h' ∈ HD, y = gD * h'} := ⟨h p0, hhH, rfl⟩
        rw [← hcosD] at hxD
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxD
        rcases hxD with hxD | hxD
        · left; apply eD.injective; rw [eD.apply_symm_apply, hxD]; exact (heD_ι u).symm
        · right; apply eD.injective; rw [eD.apply_symm_apply, hxD]; exact (heD_ι v).symm
    have hRDpoly := (lemma9_coset_iff hRne).2 ⟨g1, H1, hcos_eq⟩
    have haD : ∀ j : Fin 3, (fun pos => eD (a j pos)) ∈ R_D := fun j => by
      change (fun pos => eD.symm (eD (a j pos))) ∈ B.relSet r
      simpa only [Equiv.symm_apply_apply] using ha j
    have hres := hRDpoly (fun j pos => eD (a j pos)) haD
    change (fun pos => eD.symm (eD (a 0 pos) * (eD (a 1 pos))⁻¹ * eD (a 2 pos))) ∈
      B.relSet r at hres
    exact hres
  have hBsat : B.SatisfiesIds sigmaHeap :=
    (RelStructure.isCosetStructure_iff_satisfies_sigmaHeap (toCosetStructure_card_pos G)).1
      ⟨m, hmPoly, grp, hmGrp⟩
  exact ⟨toCosetStructure_wellFormed G, toCosetStructure_card_pos G, hBsat⟩

/-- Correctness equivalence for `toCosetStructure`. -/
theorem toCosetStructure_mem_iff (G : Graph) :
    toCosetStructure G ∈ Meta sigmaHeap ↔ G ∈ MatchingBipartite :=
  ⟨mem_meta_sigmaHeap_forward G, mem_meta_sigmaHeap_backward G⟩

/-- **Theorem 1 / Theorem 13 (NP-hardness)**: `Meta sigmaHeap` (deciding whether a finite
structure admits a coset-generating polymorphism) is NP-hard. -/
theorem theorem13_meta_sigmaHeap_npHard : NPHard encRelStructure (Meta sigmaHeap) :=
  NPHard.trans matchingBipartite_npHard
    ⟨toCosetStructure, computableInPolyTime_toCosetStructure,
      fun G => (toCosetStructure_mem_iff G).symm⟩

/-- Finite explicit list of identities defining `sigmaHeap`. -/
@[expose] public def sigmaHeapIds : List (Identity (singleSymSig 3)) :=
  [(Term.app () ![.var 0, .var 0, .var 1], .var 1),
   (Term.app () ![.var 1, .var 0, .var 0], .var 1),
   (Term.app () ![.var 0, .var 1, Term.app () ![.var 2, .var 3, .var 4]],
    Term.app () ![Term.app () ![.var 0, .var 1, .var 2], .var 3, .var 4])]

theorem sigmaHeap_eq_ids : ∀ e, e ∈ sigmaHeap ↔ e ∈ sigmaHeapIds := fun e => by
  simp only [mem_sigmaHeap_iff, mem_sigmaMaltsev_iff, sigmaHeapIds, List.mem_cons,
    List.not_mem_nil, or_false]
  tauto

local instance instFiniteSingleSymSig3 : Finite (singleSymSig 3).Sym :=
  inferInstanceAs (Finite Unit)

/-- Decidable equality instance on `Unit`-indexed signature `(singleSymSig 3).Sym`. -/
local instance instDecidableEqSingleSymSig3 : DecidableEq (singleSymSig 3).Sym :=
  inferInstanceAs (DecidableEq Unit)

/-- **Theorem 1 / Theorem 13 (NP-completeness)**: `Meta sigmaHeap` is NP-complete. -/
theorem theorem13_meta_sigmaHeap_npComplete : NPComplete encRelStructure (Meta sigmaHeap) :=
  ⟨meta_mem_NP sigmaHeapIds sigmaHeap_eq_ids, theorem13_meta_sigmaHeap_npHard⟩

/-- **Theorem 1 / Theorem 13 (coset-structure formulation)**: deciding whether a finite positive
well-formed relational structure is a coset structure is NP-complete. -/
theorem cosetStructure_npComplete :
    NPComplete encRelStructure {B | B.WellFormed ∧ 0 < B.card ∧ B.IsCosetStructure} := by
  have heq : ({B | B.WellFormed ∧ 0 < B.card ∧ B.IsCosetStructure} : Set RelStructure) =
      Meta sigmaHeap := by
    ext B
    simp only [Set.mem_ofPred_eq, mem_meta_iff]
    exact and_congr_right fun _ => and_congr_right fun hc =>
      RelStructure.isCosetStructure_iff_satisfies_sigmaHeap hc
  simpa only [heq] using theorem13_meta_sigmaHeap_npComplete

/-- Promise problem capturing **Remark 15**: distinguishing `Pol(B) |= sigmaHeap` from
`Pol(B) |≠ sigmaHeap` under the promise that `Pol(B) |= sigmaMaltsev`. -/
@[expose] public def PMaltsevHeap : PromiseProblem RelStructure where
  yes := Meta sigmaHeap
  no := (Meta sigmaHeap)ᶜ ∩ Meta sigmaMaltsev
  disjoint := Set.disjoint_left.2 fun _ h1 h2 => h2.1 h1

/-- **Remark 15**: Finding a coset-generating polymorphism remains NP-hard even on structures
promised to admit a Maltsev polymorphism. -/
theorem remark15_meta_sigmaHeap_under_maltsev_promise_npHard :
    PromiseProblem.NPHard encRelStructure PMaltsevHeap := by
  refine (PromiseProblem.npHard_ofSet_iff.2 matchingBipartite_npHard).trans
    ⟨toCosetStructure, computableInPolyTime_toCosetStructure, fun G hG => ?_, fun G hG => ?_⟩
  · exact (toCosetStructure_mem_iff G).2 hG
  · refine ⟨fun h => hG ((toCosetStructure_mem_iff G).1 h),
      toCosetStructure_satisfies_sigmaMaltsev G⟩

/-- **Corollary 14 (polymorphism creation / graph consequence)**: If `PCMeta(sigmaHeap, sigmaHeap)`
is computable in polynomial time, then `MatchingBipartite ∈ P`. -/
theorem corollary14_matchingBipartite_in_P_of_pcmeta_sigmaHeap
    (hpc : PCMetaInP sigmaHeap sigmaHeap [()]) :
    MatchingBipartite ∈ P encGraph := by
  have hsyms : ∀ f : (singleSymSig 3).Sym, f ∈ ([()] : List _) := fun () => List.mem_cons_self
  have hnd : ([()] : List (singleSymSig 3).Sym).Nodup := List.nodup_singleton ()
  have hpmeta : PMeta (entails_refl sigmaHeap) ∈ PromiseP encRelStructure :=
    observation5_pmeta_of_pcmeta hsyms hnd sigmaHeap_eq_ids hpc
  obtain ⟨f, hf, hspec⟩ := mem_PromiseP_iff.1 hpmeta
  have hmetaP : Meta sigmaHeap ∈ P encRelStructure := by
    refine mem_P.2 ⟨f, hf, fun B => ⟨fun hB => hspec.1 B hB, fun ht => ?_⟩⟩
    by_contra hno
    have hfalse := hspec.2 B hno
    rw [hfalse] at ht
    cases ht
  obtain ⟨g, hg, hgspec⟩ := mem_P.1 hmetaP
  refine mem_P.2 ⟨fun G => g (toCosetStructure G), hg.comp computableInPolyTime_toCosetStructure,
    fun G => ?_⟩
  rw [← toCosetStructure_mem_iff G, hgspec]

/-- **Corollary 14 (`P = NP` collapse)**: Unless `P = NP`, there is no polynomial-time algorithm
solving `PCMeta(sigmaHeap, sigmaHeap)`. -/
theorem corollary14_P_eq_NP_of_pcmeta_sigmaHeap
    (hpc : PCMetaInP sigmaHeap sigmaHeap [()])
    {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc :=
  matchingBipartite_npComplete.P_eq_NP_of_mem_P
    (corollary14_matchingBipartite_in_P_of_pcmeta_sigmaHeap hpc) enc

end Papers.lipics_icalp_2026_169
