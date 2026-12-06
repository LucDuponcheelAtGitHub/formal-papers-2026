module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgi Butbaia, Paul Orland, Coco Huang,
   Davide Passaro, Lucas Fagan, Michele Tarquini, Hailong Dao, David Eisenbud, Ali Shehper,
   Sergei Gukov, "Hierarchical Reinforcement Learning for Sparse-Reward Search in Commutative
   Algebra", arXiv:2606.22922 (v1), https://arxiv.org/abs/2606.22922v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22922.Defs

import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Syzygy-Aware Message Passing (SConv) and Permutation Equivariance

This module formalizes the Syzygy-Aware Graph Convolution (`SConv`) preprocessing and
cross-attention message-passing architecture from `arXiv:2606.22922v1`:

1. **Preprocessing (`alg:sconvPrep`)**: `sconvPreprocess` expands binary inclusion-mask
   embeddings across variables and adds node binary-feature embeddings.
2. **Scaled dot-product cross-attention and message passing (`alg:sconv`)**:
   `scaledDotProductAttn`, `crossAttention`, and `sconvMessagePassing` aggregating over
   neighbors in $E_1(G_{\max}) \cup E_{\mathrm{irr}}$ via `MEAN`.
3. **Node-permutation equivariance (`src/sconv.tex:12`)**:
   `sconvPreprocess_perm` and `sconv_perm_equivariant` showing equivariance under arbitrary graph
   node permutations `Equiv.Perm U`.
4. **Variable-permutation invariance of reducibility and SConv symmetry**:
   `mapSubset`, `mapIdeal`, `maxGraphPermIso`, `isReducibleEdge_map_equiv`, `irredEdgeRel`,
   `sconvEdgeRel`, and `sconv_varPerm_equivariant` showing that variable permutations
   `Equiv.Perm (Fin n)` preserve level-`1` adjacency and irreducible edges and commute with
   end-to-end `SConv` message passing on `maxGraph (Fin n) d`.

## Main declarations

* `Papers.arxiv_2606_22922.sconvPreprocess`,
  `Papers.arxiv_2606_22922.scaledDotProductAttn`,
  `Papers.arxiv_2606_22922.crossAttention`,
  `Papers.arxiv_2606_22922.sconvMessagePassing`.
* `Papers.arxiv_2606_22922.sconvPreprocess_perm`,
  `Papers.arxiv_2606_22922.sconv_perm_equivariant`.
* `Papers.arxiv_2606_22922.mapSubset`, `Papers.arxiv_2606_22922.mapIdeal`,
  `Papers.arxiv_2606_22922.maxGraphPermIso`,
  `Papers.arxiv_2606_22922.isReducibleEdge_map_equiv`,
  `Papers.arxiv_2606_22922.irredEdgeRel`, `Papers.arxiv_2606_22922.sconvEdgeRel`,
  `Papers.arxiv_2606_22922.sconv_varPerm_equivariant`.

## Source correspondence

Corresponds to `arXiv:2606.22922v1`:
- `src/sconv.tex` (lines 12, 27–32): `crossAttention`, `sconv_perm_equivariant`.
- `src/appendices/training.tex` (`\label{alg:sconvPrep}`, lines 4–23; Alg. 3, lines 25–54):
  `sconvPreprocess`, `scaledDotProductAttn`, `sconvMessagePassing`, `irredEdgeRel`, `sconvEdgeRel`.

## Formalization notes

None for these definitions and equivariance results.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2606_22922

/-! ### 1. SConv Preprocessing and Cross-Attention Message Passing -/

section SConvDefs

/-- Preprocessing layer (`alg:sconvPrep`): embeds the binary inclusion mask `m` via `φ_me`,
expands it across `n` variable positions, and adds the node feature embedding `φ_ne (x u)`. -/
def sconvPreprocess {U X : Type*} {n d_e : ℕ}
    (φ_me : Bool → Fin d_e → ℝ) (φ_ne : X → Fin n → Fin d_e → ℝ)
    (m : U → Bool) (x : U → X) (u : U) (var : Fin n) (c : Fin d_e) : ℝ :=
  φ_ne (x u) var c + φ_me (m u) c

/-- Definitional formula for `sconvPreprocess`. -/
theorem sconvPreprocess_def {U X : Type*} {n d_e : ℕ}
    (φ_me : Bool → Fin d_e → ℝ) (φ_ne : X → Fin n → Fin d_e → ℝ)
    (m : U → Bool) (x : U → X) :
    sconvPreprocess φ_me φ_ne m x = fun u var c ↦ φ_ne (x u) var c + φ_me (m u) c := (rfl)

/-- Evaluation formula for `sconvPreprocess`. -/
@[simp, grind =]
theorem sconvPreprocess_apply {U X : Type*} {n d_e : ℕ}
    (φ_me : Bool → Fin d_e → ℝ) (φ_ne : X → Fin n → Fin d_e → ℝ)
    (m : U → Bool) (x : U → X) (u : U) (var : Fin n) (c : Fin d_e) :
    sconvPreprocess φ_me φ_ne m x u var c = φ_ne (x u) var c + φ_me (m u) c := (rfl)

/-- Single-head scaled dot-product attention `softmax(Q Kᵀ / √d_f) V` over `Fin n`. -/
noncomputable def scaledDotProductAttn {n d_f : ℕ}
    (Q K V : Fin n → Fin d_f → ℝ) (p : Fin n) (c : Fin d_f) : ℝ :=
  let score : Fin n → ℝ := fun q ↦ (∑ j : Fin d_f, Q p j * K q j) / Real.sqrt (d_f : ℝ)
  let denom : ℝ := ∑ q : Fin n, Real.exp (score q)
  ∑ q : Fin n, (Real.exp (score q) / denom) * V q c

/-- Definitional formula for `scaledDotProductAttn`. -/
theorem scaledDotProductAttn_def {n d_f : ℕ} (Q K V : Fin n → Fin d_f → ℝ) :
    scaledDotProductAttn Q K V = fun p c ↦
      let score : Fin n → ℝ := fun q ↦ (∑ j : Fin d_f, Q p j * K q j) / Real.sqrt (d_f : ℝ)
      let denom : ℝ := ∑ q : Fin n, Real.exp (score q)
      ∑ q : Fin n, (Real.exp (score q) / denom) * V q c := (rfl)

/-- Evaluation formula for `scaledDotProductAttn`. -/
@[simp, grind =]
theorem scaledDotProductAttn_apply {n d_f : ℕ}
    (Q K V : Fin n → Fin d_f → ℝ) (p : Fin n) (c : Fin d_f) :
    scaledDotProductAttn Q K V p c =
      let score : Fin n → ℝ := fun q ↦ (∑ j : Fin d_f, Q p j * K q j) / Real.sqrt (d_f : ℝ)
      let denom : ℝ := ∑ q : Fin n, Real.exp (score q)
      ∑ q : Fin n, (Real.exp (score q) / denom) * V q c := (rfl)

/-- Multi-head cross-attention `CrossAttn(Q, K, V) ∈ ℝ^{n × H × d_f}` (`src/sconv.tex:30`,
`src/appendices/training.tex:42`). -/
noncomputable def crossAttention {n H d_f : ℕ}
    (Q K V : Fin n → Fin H → Fin d_f → ℝ) (p : Fin n) (h : Fin H) (c : Fin d_f) : ℝ :=
  scaledDotProductAttn (fun p' c' ↦ Q p' h c') (fun q' c' ↦ K q' h c')
    (fun q' c' ↦ V q' h c') p c

/-- Definitional formula for `crossAttention`. -/
theorem crossAttention_def {n H d_f : ℕ} (Q K V : Fin n → Fin H → Fin d_f → ℝ) :
    crossAttention Q K V = fun p h c ↦
      scaledDotProductAttn (fun p' c' ↦ Q p' h c') (fun q' c' ↦ K q' h c')
        (fun q' c' ↦ V q' h c') p c := (rfl)

/-- Evaluation formula for `crossAttention`. -/
@[simp, grind =]
theorem crossAttention_apply {n H d_f : ℕ}
    (Q K V : Fin n → Fin H → Fin d_f → ℝ) (p : Fin n) (h : Fin H) (c : Fin d_f) :
    crossAttention Q K V p h c =
      scaledDotProductAttn (fun p' c' ↦ Q p' h c') (fun q' c' ↦ K q' h c')
        (fun q' c' ↦ V q' h c') p c := (rfl)

/-- Linear feature projection `xFeat W ∈ ℝ^{n × H × d_f}` (`training.tex:36-39`). -/
def linProj {n d_e H d_f : ℕ}
    (xFeat : Fin n → Fin d_e → ℝ) (W : Fin d_e → Fin H → Fin d_f → ℝ)
    (var : Fin n) (h : Fin H) (c : Fin d_f) : ℝ :=
  ∑ e : Fin d_e, xFeat var e * W e h c

/-- Definitional formula for `linProj`. -/
theorem linProj_def {n d_e H d_f : ℕ}
    (xFeat : Fin n → Fin d_e → ℝ) (W : Fin d_e → Fin H → Fin d_f → ℝ) :
    linProj xFeat W = fun var h c ↦ ∑ e : Fin d_e, xFeat var e * W e h c := (rfl)

/-- Evaluation formula for `linProj`. -/
@[simp, grind =]
theorem linProj_apply {n d_e H d_f : ℕ}
    (xFeat : Fin n → Fin d_e → ℝ) (W : Fin d_e → Fin H → Fin d_f → ℝ)
    (var : Fin n) (h : Fin H) (c : Fin d_f) :
    linProj xFeat W var h c = ∑ e : Fin d_e, xFeat var e * W e h c := (rfl)

/-- SConv message-passing layer (`training.tex:25-54`): projects node features via
`W_Q, W_K, W_V`, evaluates `f_MLP ∘ crossAttention` along every edge in `edgeRel`, and aggregates
per node by `MEAN` over neighbors `{j | edgeRel i j}`. -/
noncomputable def sconvMessagePassing {U : Type*} [Fintype U] {n d_e H d_f : ℕ}
    (edgeRel : U → U → Prop) [DecidableRel edgeRel]
    (xTilde : U → Fin n → Fin d_e → ℝ)
    (W_Q W_K W_V : Fin d_e → Fin H → Fin d_f → ℝ)
    (f_MLP : (Fin n → Fin H → Fin d_f → ℝ) → Fin d_f → ℝ)
    (i : U) (c : Fin d_f) : ℝ :=
  let neigh : Finset U := Finset.univ.filter fun j : U ↦ edgeRel i j
  let msg : U → Fin d_f → ℝ := fun j ↦
    f_MLP (crossAttention (linProj (xTilde i) W_Q) (linProj (xTilde j) W_K)
      (linProj (xTilde j) W_V))
  (neigh.card : ℝ)⁻¹ * ∑ j ∈ neigh, msg j c

/-- Definitional formula for `sconvMessagePassing`. -/
theorem sconvMessagePassing_def {U : Type*} [Fintype U] {n d_e H d_f : ℕ}
    (edgeRel : U → U → Prop) [DecidableRel edgeRel]
    (xTilde : U → Fin n → Fin d_e → ℝ)
    (W_Q W_K W_V : Fin d_e → Fin H → Fin d_f → ℝ)
    (f_MLP : (Fin n → Fin H → Fin d_f → ℝ) → Fin d_f → ℝ) :
    sconvMessagePassing edgeRel xTilde W_Q W_K W_V f_MLP = fun i c ↦
      let neigh : Finset U := Finset.univ.filter fun j : U ↦ edgeRel i j
      let msg : U → Fin d_f → ℝ := fun j ↦
        f_MLP (crossAttention (linProj (xTilde i) W_Q) (linProj (xTilde j) W_K)
          (linProj (xTilde j) W_V))
      (neigh.card : ℝ)⁻¹ * ∑ j ∈ neigh, msg j c := (rfl)

/-- Evaluation formula for `sconvMessagePassing`. -/
@[simp, grind =]
theorem sconvMessagePassing_apply {U : Type*} [Fintype U] {n d_e H d_f : ℕ}
    (edgeRel : U → U → Prop) [DecidableRel edgeRel]
    (xTilde : U → Fin n → Fin d_e → ℝ)
    (W_Q W_K W_V : Fin d_e → Fin H → Fin d_f → ℝ)
    (f_MLP : (Fin n → Fin H → Fin d_f → ℝ) → Fin d_f → ℝ)
    (i : U) (c : Fin d_f) :
    sconvMessagePassing edgeRel xTilde W_Q W_K W_V f_MLP i c =
      let neigh : Finset U := Finset.univ.filter fun j : U ↦ edgeRel i j
      let msg : U → Fin d_f → ℝ := fun j ↦
        f_MLP (crossAttention (linProj (xTilde i) W_Q) (linProj (xTilde j) W_K)
          (linProj (xTilde j) W_V))
      (neigh.card : ℝ)⁻¹ * ∑ j ∈ neigh, msg j c := (rfl)

end SConvDefs

/-! ### 2. Node-Permutation Equivariance -/

section NodePermutationEquivariance

/-- `sconvPreprocess` is equivariant under arbitrary node permutations `σ : Equiv.Perm U`. -/
theorem sconvPreprocess_perm {U X : Type*} {n d_e : ℕ}
    (φ_me : Bool → Fin d_e → ℝ) (φ_ne : X → Fin n → Fin d_e → ℝ)
    (m : U → Bool) (x : U → X) (σ : Equiv.Perm U) (u : U) :
    sconvPreprocess φ_me φ_ne (m ∘ σ.symm) (x ∘ σ.symm) u =
      sconvPreprocess φ_me φ_ne m x (σ.symm u) := by
  ext var c
  simp only [sconvPreprocess_apply, Function.comp_apply]

/-- `sconvMessagePassing` is equivariant under arbitrary node permutations `σ : Equiv.Perm U`
acting simultaneously on node features `xTilde` and edge relation `edgeRel`
(`src/sconv.tex:12`). -/
theorem sconv_perm_equivariant {U : Type*} [Fintype U] {n d_e H d_f : ℕ}
    (σ : Equiv.Perm U)
    (edgeRel edgeRel' : U → U → Prop) [DecidableRel edgeRel] [DecidableRel edgeRel']
    (hedge : ∀ i j : U, edgeRel' i j ↔ edgeRel (σ.symm i) (σ.symm j))
    (xTilde : U → Fin n → Fin d_e → ℝ)
    (W_Q W_K W_V : Fin d_e → Fin H → Fin d_f → ℝ)
    (f_MLP : (Fin n → Fin H → Fin d_f → ℝ) → Fin d_f → ℝ) (i : U) :
    sconvMessagePassing edgeRel' (xTilde ∘ σ.symm) W_Q W_K W_V f_MLP i =
      sconvMessagePassing edgeRel xTilde W_Q W_K W_V f_MLP (σ.symm i) := by
  ext c
  simp only [sconvMessagePassing_apply]
  have hcard :
      (Finset.univ.filter fun j : U ↦ edgeRel' i j).card =
        (Finset.univ.filter fun j : U ↦ edgeRel (σ.symm i) j).card := by
    refine Finset.card_equiv σ.symm fun j ↦ ?_
    simp [hedge]
  have hsum :
      (∑ j ∈ Finset.univ.filter (fun j : U ↦ edgeRel' i j),
          f_MLP (crossAttention (linProj ((xTilde ∘ σ.symm) i) W_Q)
            (linProj ((xTilde ∘ σ.symm) j) W_K)
            (linProj ((xTilde ∘ σ.symm) j) W_V)) c) =
        ∑ j ∈ Finset.univ.filter (fun j : U ↦ edgeRel (σ.symm i) j),
          f_MLP (crossAttention (linProj (xTilde (σ.symm i)) W_Q)
            (linProj (xTilde j) W_K) (linProj (xTilde j) W_V)) c := by
    refine Finset.sum_equiv σ.symm (fun j ↦ ?_) (fun j _ ↦ rfl)
    simp [hedge]
  rw [hcard, hsum]

end NodePermutationEquivariance

/-! ### 3. Variable-Permutation Invariance of Reducibility and SConv Symmetry -/

section VariablePermutationEquivariance

/-- Permuting variables via `π : Equiv.Perm V` gives a bijection on `d`-element subsets. -/
def mapSubset {V : Type*} (π : Equiv.Perm V) {d : ℕ} :
    {s : Finset V // s.card = d} ≃ {s : Finset V // s.card = d} where
  toFun s := ⟨s.1.map π.toEmbedding, by simp [s.2]⟩
  invFun s := ⟨s.1.map π.symm.toEmbedding, by simp [s.2]⟩
  left_inv s := Subtype.ext (by ext x; simp)
  right_inv s := Subtype.ext (by ext x; simp)

/-- Underlying finset of `mapSubset π s`. -/
@[simp, grind =]
theorem mapSubset_apply_val {V : Type*} (π : Equiv.Perm V) {d : ℕ}
    (s : {s : Finset V // s.card = d}) :
    (mapSubset π s).1 = s.1.map π.toEmbedding := (rfl)

/-- Inverse evaluation of `mapSubset π`. -/
@[simp, grind =]
theorem mapSubset_symm_apply_val {V : Type*} (π : Equiv.Perm V) {d : ℕ}
    (s : {s : Finset V // s.card = d}) :
    ((mapSubset π).symm s).1 = s.1.map π.symm.toEmbedding := (rfl)

/-- Image of a generator family `S` under a variable permutation `π : Equiv.Perm V`. -/
def mapIdeal {V : Type*} (π : Equiv.Perm V) {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) : Finset {s : Finset V // s.card = d} :=
  S.map (mapSubset π).toEmbedding

/-- Definitional formula for `mapIdeal`. -/
theorem mapIdeal_def {V : Type*} (π : Equiv.Perm V) {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) :
    mapIdeal π S = S.map (mapSubset π).toEmbedding := (rfl)

/-- Membership characterization for `mapIdeal`. -/
@[simp, grind =]
theorem mem_mapIdeal_iff {V : Type*} (π : Equiv.Perm V) {d : ℕ}
    {S : Finset {s : Finset V // s.card = d}} {t : {s : Finset V // s.card = d}} :
    t ∈ mapIdeal π S ↔ (mapSubset π).symm t ∈ S := by
  rw [mapIdeal_def, Finset.mem_map]
  constructor
  · rintro ⟨s, hs, rfl⟩
    simpa using hs
  · intro hmem
    exact ⟨(mapSubset π).symm t, hmem, by simp⟩

/-- Mapping a member `s ∈ S` lands in `mapIdeal π S`. -/
theorem mem_mapIdeal_of_mem {V : Type*} (π : Equiv.Perm V) {d : ℕ}
    {S : Finset {s : Finset V // s.card = d}} {s : {s : Finset V // s.card = d}}
    (hs : s ∈ S) : mapSubset π s ∈ mapIdeal π S :=
  (mem_mapIdeal_iff π).mpr (by simpa using hs)

/-- Permutation of `maxFamily V d` induced by a variable permutation `π : Equiv.Perm V`. -/
def maxFamilyPerm {V : Type*} [Fintype V] {d : ℕ}
    (π : Equiv.Perm V) : maxFamily V d ≃ maxFamily V d where
  toFun u := ⟨mapSubset π u.1, mem_maxFamily d _⟩
  invFun u := ⟨(mapSubset π).symm u.1, mem_maxFamily d _⟩
  left_inv u := Subtype.ext ((mapSubset π).symm_apply_apply u.1)
  right_inv u := Subtype.ext ((mapSubset π).apply_symm_apply u.1)

/-- Evaluation of `maxFamilyPerm`. -/
@[simp, grind =]
theorem maxFamilyPerm_apply_val {V : Type*} [Fintype V] {d : ℕ}
    (π : Equiv.Perm V) (u : maxFamily V d) :
    (maxFamilyPerm π u).1 = mapSubset π u.1 := (rfl)

/-- Inverse evaluation of `maxFamilyPerm`. -/
@[simp, grind =]
theorem maxFamilyPerm_symm_apply_val {V : Type*} [Fintype V] {d : ℕ}
    (π : Equiv.Perm V) (u : maxFamily V d) :
    ((maxFamilyPerm π).symm u).1 = (mapSubset π).symm u.1 := (rfl)

private lemma card_sdiff_map_eq {V : Type*} [DecidableEq V] (π : Equiv.Perm V) (a b : Finset V) :
    ((a.map π.toEmbedding) \ (b.map π.toEmbedding)).card = (a \ b).card := by
  have hsdiff : (a.map π.toEmbedding) \ (b.map π.toEmbedding) = (a \ b).map π.toEmbedding := by
    ext x
    simp [Finset.mem_sdiff]
  rw [hsdiff, Finset.card_map]

private lemma card_inter_map_eq {V : Type*} [DecidableEq V] (π : Equiv.Perm V) (a b : Finset V) :
    ((a.map π.toEmbedding) ∩ (b.map π.toEmbedding)).card = (a ∩ b).card := by
  have hinter : (a.map π.toEmbedding) ∩ (b.map π.toEmbedding) = (a ∩ b).map π.toEmbedding := by
    ext x
    simp [Finset.mem_inter]
  rw [hinter, Finset.card_map]

/-- Every variable permutation `π : Equiv.Perm V` induces a graph automorphism of
`maxGraph V d`. -/
def maxGraphPermIso {V : Type*} [Fintype V] [DecidableEq V] (d : ℕ) (π : Equiv.Perm V) :
    maxGraph V d ≃g maxGraph V d where
  toEquiv := maxFamilyPerm π
  map_rel_iff' {u v} := by
    simp only [maxGraph_def, SimpleGraph.generatorGraph_adj, maxFamilyPerm_apply_val,
      mapSubset_apply_val, card_inter_map_eq]

private lemma rename_squarefreeMonomial {V : Type*} (R : Type*) [CommRing R]
    (π : Equiv.Perm V) (s : Finset V) :
    MvPolynomial.rename π (MvPolynomial.squarefreeMonomial R s) =
      MvPolynomial.squarefreeMonomial R (s.map π.toEmbedding) := by
  rw [MvPolynomial.squarefreeMonomial_def, MvPolynomial.squarefreeMonomial_def, map_prod,
    Finset.prod_map]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

private lemma rename_syzygyGen {V : Type*} [DecidableEq V] (R : Type*) [CommRing R]
    {d : ℕ} (S : Finset {s : Finset V // s.card = d}) (π : Equiv.Perm V) (u v w : S) :
    MvPolynomial.renameEquiv R π (syzygyGen R S u v w) =
      syzygyGen R (mapIdeal π S)
        ⟨mapSubset π u.1, mem_mapIdeal_of_mem π u.2⟩
        ⟨mapSubset π v.1, mem_mapIdeal_of_mem π v.2⟩
        ⟨mapSubset π w.1, mem_mapIdeal_of_mem π w.2⟩ := by
  have heq_u : (⟨mapSubset π w.1, mem_mapIdeal_of_mem π w.2⟩ : mapIdeal π S) =
      ⟨mapSubset π u.1, mem_mapIdeal_of_mem π u.2⟩ ↔ w = u := by
    refine ⟨fun h ↦ Subtype.ext ((mapSubset π).injective (congrArg Subtype.val h)),
      fun h ↦ Subtype.ext (congrArg (fun x : S ↦ mapSubset π x.1) h)⟩
  have heq_v : (⟨mapSubset π w.1, mem_mapIdeal_of_mem π w.2⟩ : mapIdeal π S) =
      ⟨mapSubset π v.1, mem_mapIdeal_of_mem π v.2⟩ ↔ w = v := by
    refine ⟨fun h ↦ Subtype.ext ((mapSubset π).injective (congrArg Subtype.val h)),
      fun h ↦ Subtype.ext (congrArg (fun x : S ↦ mapSubset π x.1) h)⟩
  have hsdiff_uv : (mapSubset π u.1).1 \ (mapSubset π v.1).1 =
      (u.1.1 \ v.1.1).map π.toEmbedding := by
    ext x; simp
  have hsdiff_vu : (mapSubset π v.1).1 \ (mapSubset π u.1).1 =
      (v.1.1 \ u.1.1).map π.toEmbedding := by
    ext x; simp
  rw [MvPolynomial.renameEquiv_apply]
  simp only [syzygyGen_apply, map_sub, heq_u, heq_v, hsdiff_uv, hsdiff_vu]
  split_ifs
  · simp [rename_squarefreeMonomial]
  · simp [rename_squarefreeMonomial]
  · simp [rename_squarefreeMonomial]
  · simp

/-- Variable permutations `π : Equiv.Perm V` preserve and reflect edge reducibility over any
commutative ring `R`. -/
theorem isReducibleEdge_map_equiv {V : Type*} [DecidableEq V] (R : Type*) [CommRing R]
    {d : ℕ} (S : Finset {s : Finset V // s.card = d}) (π : Equiv.Perm V) (u v : S) :
    IsReducibleEdge R (mapIdeal π S)
        ⟨mapSubset π u.1, mem_mapIdeal_of_mem π u.2⟩
        ⟨mapSubset π v.1, mem_mapIdeal_of_mem π v.2⟩ ↔
      IsReducibleEdge R S u v := by
  classical
  let eS : S ≃ mapIdeal π S :=
    { toFun := fun x ↦ ⟨mapSubset π x.1, mem_mapIdeal_of_mem π x.2⟩
      invFun := fun y ↦ ⟨(mapSubset π).symm y.1, mem_mapIdeal_iff π |>.mp y.2⟩
      left_inv := fun x ↦ Subtype.ext ((mapSubset π).symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext ((mapSubset π).apply_symm_apply y.1) }
  have heS : ∀ x : S, eS x = ⟨mapSubset π x.1, mem_mapIdeal_of_mem π x.2⟩ := fun _ ↦ rfl
  let eP : S × S ≃ mapIdeal π S × mapIdeal π S := Equiv.prodCongr eS eS
  have heP_mem : ∀ e : S × S, eP e ∈ levelEdges (mapIdeal π S) 1 ↔ e ∈ levelEdges S 1 := by
    intro e
    rw [mem_levelEdges_iff, mem_levelEdges_iff]
    change ((mapSubset π e.1.1).1 \ (mapSubset π e.2.1).1).card = 1 ↔
      (e.1.1.1 \ e.2.1.1).card = 1
    rw [mapSubset_apply_val, mapSubset_apply_val, card_sdiff_map_eq]
  rw [isReducibleEdge_iff_exists_coeff, isReducibleEdge_iff_exists_coeff]
  constructor
  · rintro ⟨r', hr'⟩
    refine ⟨fun e ↦ (MvPolynomial.renameEquiv R π).symm (r' (eP e)), ?_⟩
    funext w
    have hw := congrArg (fun f : mapIdeal π S → MvPolynomial V R ↦
      (MvPolynomial.renameEquiv R π).symm (f (eS w))) hr'
    have hinv : (MvPolynomial.renameEquiv R π).symm
        (syzygyGen R (mapIdeal π S)
          ⟨mapSubset π u.1, mem_mapIdeal_of_mem π u.2⟩
          ⟨mapSubset π v.1, mem_mapIdeal_of_mem π v.2⟩ (eS w)) = syzygyGen R S u v w := by
      rw [heS w, ← rename_syzygyGen R S π u v w, AlgEquiv.symm_apply_apply]
    rw [hinv] at hw
    rw [hw]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    symm
    refine Finset.sum_equiv eP (fun e ↦ (heP_mem e).symm) fun e _ ↦ ?_
    change (fun e : S × S ↦ (MvPolynomial.renameEquiv R π).symm (r' (eP e))) e *
        syzygyGen R S e.1 e.2 w =
      (MvPolynomial.renameEquiv R π).symm (r' (eP e)) *
        (MvPolynomial.renameEquiv R π).symm (syzygyGen R (mapIdeal π S) (eS e.1) (eS e.2) (eS w))
    rw [heS e.1, heS e.2, heS w, ← rename_syzygyGen R S π e.1 e.2 w, AlgEquiv.symm_apply_apply]
  · rintro ⟨r, hr⟩
    refine ⟨fun e' ↦ MvPolynomial.renameEquiv R π (r (eP.symm e')), ?_⟩
    funext w'
    obtain ⟨w, rfl⟩ := eS.surjective w'
    have hw := congrArg (fun f : S → MvPolynomial V R ↦
      MvPolynomial.renameEquiv R π (f w)) hr
    rw [rename_syzygyGen R S π u v w] at hw
    rw [← heS w] at hw
    rw [hw]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    refine Finset.sum_equiv eP (fun e ↦ (heP_mem e).symm) fun e _ ↦ ?_
    change MvPolynomial.renameEquiv R π (r e) *
        MvPolynomial.renameEquiv R π (syzygyGen R S e.1 e.2 w) =
      MvPolynomial.renameEquiv R π (r (eP.symm (eP e))) *
        syzygyGen R (mapIdeal π S) (eS e.1) (eS e.2) (eS w)
    rw [Equiv.symm_apply_apply, heS e.1, heS e.2, heS w, rename_syzygyGen R S π e.1 e.2 w]

/-- Irreducible edge relation on `maxFamily V d` determined by generator family `S` (`E_irr`). -/
def irredEdgeRel {V : Type*} [Fintype V] [DecidableEq V] (k : Type*) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) (u v : maxFamily V d) : Prop :=
  ∃ (hu : u.1 ∈ S) (hv : v.1 ∈ S),
    1 < (u.1.1 \ v.1.1).card ∧ ¬ IsReducibleEdge k S ⟨u.1, hu⟩ ⟨v.1, hv⟩

/-- Definitional formula for `irredEdgeRel`. -/
theorem irredEdgeRel_def {V : Type*} [Fintype V] [DecidableEq V] (k : Type*) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) (u v : maxFamily V d) :
    irredEdgeRel k S u v =
      (∃ (hu : u.1 ∈ S) (hv : v.1 ∈ S),
        1 < (u.1.1 \ v.1.1).card ∧ ¬ IsReducibleEdge k S ⟨u.1, hu⟩ ⟨v.1, hv⟩) := (rfl)

/-- Characterization of `irredEdgeRel`. -/
@[simp, grind =]
theorem irredEdgeRel_iff {V : Type*} [Fintype V] [DecidableEq V] (k : Type*) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) (u v : maxFamily V d) :
    irredEdgeRel k S u v ↔
      ∃ (hu : u.1 ∈ S) (hv : v.1 ∈ S),
        1 < (u.1.1 \ v.1.1).card ∧ ¬ IsReducibleEdge k S ⟨u.1, hu⟩ ⟨v.1, hv⟩ := Iff.rfl

/-- Augmented SConv edge relation `E₁(G_max(d, n)) ∪ E_irr(S)` (`training.tex:34, 49`). -/
def sconvEdgeRel {V : Type*} [Fintype V] [DecidableEq V] (k : Type*) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) (u v : maxFamily V d) : Prop :=
  (maxGraph V d).Adj u v ∨ irredEdgeRel k S u v

/-- Definitional formula for `sconvEdgeRel`. -/
theorem sconvEdgeRel_def {V : Type*} [Fintype V] [DecidableEq V] (k : Type*) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) (u v : maxFamily V d) :
    sconvEdgeRel k S u v = ((maxGraph V d).Adj u v ∨ irredEdgeRel k S u v) := (rfl)

/-- Characterization of `sconvEdgeRel`. -/
@[simp, grind =]
theorem sconvEdgeRel_iff {V : Type*} [Fintype V] [DecidableEq V] (k : Type*) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) (u v : maxFamily V d) :
    sconvEdgeRel k S u v ↔ (maxGraph V d).Adj u v ∨ irredEdgeRel k S u v := Iff.rfl

private lemma irredEdgeRel_mapIdeal_iff {V : Type*} [Fintype V] [DecidableEq V]
    (k : Type*) [Field k] {d : ℕ} (S : Finset {s : Finset V // s.card = d})
    (π : Equiv.Perm V) (u v : maxFamily V d) :
    irredEdgeRel k (mapIdeal π S) (maxFamilyPerm π u) (maxFamilyPerm π v) ↔
      irredEdgeRel k S u v := by
  simp only [irredEdgeRel_iff, maxFamilyPerm_apply_val]
  constructor
  · rintro ⟨hu', hv', hcard, hnirr⟩
    have hu : u.1 ∈ S := by simpa using (mem_mapIdeal_iff π).mp hu'
    have hv : v.1 ∈ S := by simpa using (mem_mapIdeal_iff π).mp hv'
    refine ⟨hu, hv, ?_, ?_⟩
    · simpa [mapSubset_apply_val, card_sdiff_map_eq] using hcard
    · rwa [← isReducibleEdge_map_equiv k S π ⟨u.1, hu⟩ ⟨v.1, hv⟩]
  · rintro ⟨hu, hv, hcard, hnirr⟩
    have hu' : mapSubset π u.1 ∈ mapIdeal π S := mem_mapIdeal_of_mem π hu
    have hv' : mapSubset π v.1 ∈ mapIdeal π S := mem_mapIdeal_of_mem π hv
    refine ⟨hu', hv', ?_, ?_⟩
    · simpa [mapSubset_apply_val, card_sdiff_map_eq] using hcard
    · rwa [isReducibleEdge_map_equiv k S π ⟨u.1, hu⟩ ⟨v.1, hv⟩]

private lemma sconvEdgeRel_mapIdeal_iff {V : Type*} [Fintype V] [DecidableEq V]
    (k : Type*) [Field k] {d : ℕ} (S : Finset {s : Finset V // s.card = d})
    (π : Equiv.Perm V) (u v : maxFamily V d) :
    sconvEdgeRel k (mapIdeal π S) (maxFamilyPerm π u) (maxFamilyPerm π v) ↔
      sconvEdgeRel k S u v := by
  rw [sconvEdgeRel_iff, sconvEdgeRel_iff, irredEdgeRel_mapIdeal_iff]
  have hadj : (maxGraph V d).Adj (maxFamilyPerm π u) (maxFamilyPerm π v) ↔
      (maxGraph V d).Adj u v := (maxGraphPermIso d π).map_rel_iff
  rw [hadj]

private lemma scaledDotProductAttn_perm {n d_f : ℕ} (π : Equiv.Perm (Fin n))
    (Q K V : Fin n → Fin d_f → ℝ) (p : Fin n) (c : Fin d_f) :
    scaledDotProductAttn (fun q ↦ Q (π.symm q)) (fun q ↦ K (π.symm q))
        (fun q ↦ V (π.symm q)) p c =
      scaledDotProductAttn Q K V (π.symm p) c := by
  simp only [scaledDotProductAttn_apply]
  let f : Fin n → ℝ := fun q ↦
    Real.exp ((∑ j : Fin d_f, Q (π.symm p) j * K q j) / Real.sqrt (d_f : ℝ))
  have hdenom : (∑ q : Fin n, f (π.symm q)) = ∑ q : Fin n, f q := Equiv.sum_comp π.symm f
  dsimp only [f] at hdenom
  rw [hdenom]
  let g : Fin n → ℝ := fun q ↦
    (Real.exp ((∑ j : Fin d_f, Q (π.symm p) j * K q j) / Real.sqrt (d_f : ℝ)) /
      ∑ q' : Fin n, Real.exp ((∑ j : Fin d_f, Q (π.symm p) j * K q' j) /
        Real.sqrt (d_f : ℝ))) * V q c
  exact Equiv.sum_comp π.symm g

private lemma crossAttention_perm {n H d_f : ℕ} (π : Equiv.Perm (Fin n))
    (Q K V : Fin n → Fin H → Fin d_f → ℝ) (p : Fin n) (h : Fin H) (c : Fin d_f) :
    crossAttention (fun q ↦ Q (π.symm q)) (fun q ↦ K (π.symm q))
        (fun q ↦ V (π.symm q)) p h c =
      crossAttention Q K V (π.symm p) h c := by
  rw [crossAttention_apply, crossAttention_apply]
  exact scaledDotProductAttn_perm π (fun p' c' ↦ Q p' h c') (fun q' c' ↦ K q' h c')
    (fun q' c' ↦ V q' h c') p c

/-- End-to-end variable-permutation equivariance of `SConv` on `maxGraph (Fin n) d` augmented with
`E_irr(S)`: when `φ_ne` acts pointwise on variables and `f_MLP` is invariant under variable-axis
permutations, permuting the ambient variables by `π : Equiv.Perm (Fin n)` transforms `S` to
`mapIdeal π S` and permutes the node outputs of `sconvMessagePassing` by `maxFamilyPerm π`. -/
theorem sconv_varPerm_equivariant {n d d_e H d_f : ℕ} (k : Type*) [Field k]
    (π : Equiv.Perm (Fin n)) (S : Finset {s : Finset (Fin n) // s.card = d})
    (φ_me : Bool → Fin d_e → ℝ) (φ_bit : Bool → Fin d_e → ℝ)
    (W_Q W_K W_V : Fin d_e → Fin H → Fin d_f → ℝ)
    (f_MLP : (Fin n → Fin H → Fin d_f → ℝ) → Fin d_f → ℝ)
    (hf_inv : ∀ (σ : Equiv.Perm (Fin n)) (t : Fin n → Fin H → Fin d_f → ℝ),
      f_MLP (fun p ↦ t (σ p)) = f_MLP t)
    [DecidableRel (sconvEdgeRel k (mapIdeal π S))]
    [DecidableRel (sconvEdgeRel k S)]
    (u : maxFamily (Fin n) d) :
    let φ_ne : BitVec n → Fin n → Fin d_e → ℝ := fun b var ↦ φ_bit (b.getLsbD var.1)
    let x_S : maxFamily (Fin n) d → BitVec n := fun v ↦ finsetToBitVec v.1.1
    let m₁ : maxFamily (Fin n) d → Bool := fun v ↦ decide (v.1 ∈ mapIdeal π S)
    let m₀ : maxFamily (Fin n) d → Bool := fun v ↦ decide (v.1 ∈ S)
    sconvMessagePassing (sconvEdgeRel k (mapIdeal π S))
        (sconvPreprocess φ_me φ_ne m₁ x_S) W_Q W_K W_V f_MLP (maxFamilyPerm π u) =
      sconvMessagePassing (sconvEdgeRel k S)
        (sconvPreprocess φ_me φ_ne m₀ x_S) W_Q W_K W_V f_MLP u := by
  intro φ_ne x_S m₁ m₀
  have hm : ∀ v : maxFamily (Fin n) d, m₁ (maxFamilyPerm π v) = m₀ v := fun v ↦ by
    simp only [m₁, m₀, maxFamilyPerm_apply_val, mem_mapIdeal_iff, Equiv.symm_apply_apply]
  have hx : ∀ (v : maxFamily (Fin n) d) (var : Fin n),
      φ_ne (x_S (maxFamilyPerm π v)) var = φ_ne (x_S v) (π.symm var) := fun v var ↦ by
    simp only [φ_ne, x_S, maxFamilyPerm_apply_val, mapSubset_apply_val,
      getLsbD_finsetToBitVec_fin, Finset.mem_map, Equiv.coe_toEmbedding]
    have hmem : (∃ a ∈ v.1.1, π a = var) ↔ π.symm var ∈ v.1.1 :=
      ⟨fun ⟨a, ha, hpa⟩ ↦ (π.eq_symm_apply.mpr hpa) ▸ ha,
       fun h ↦ ⟨π.symm var, h, π.apply_symm_apply var⟩⟩
    simp only [hmem]
  have hxTilde : ∀ (v : maxFamily (Fin n) d) (var : Fin n),
      sconvPreprocess φ_me φ_ne m₁ x_S (maxFamilyPerm π v) var =
        sconvPreprocess φ_me φ_ne m₀ x_S v (π.symm var) := fun v var ↦ by
    ext c
    simp only [sconvPreprocess_apply]
    rw [hx v var, hm v]
  have hproj : ∀ (v : maxFamily (Fin n) d) (W : Fin d_e → Fin H → Fin d_f → ℝ) (var : Fin n),
      linProj (sconvPreprocess φ_me φ_ne m₁ x_S (maxFamilyPerm π v)) W var =
        linProj (sconvPreprocess φ_me φ_ne m₀ x_S v) W (π.symm var) := fun v W var ↦ by
    ext h c
    simp only [linProj_apply]
    exact Finset.sum_congr rfl fun e _ ↦ by rw [hxTilde v var]
  ext c
  simp only [sconvMessagePassing_apply]
  have hcard :
      (Finset.univ.filter fun j : maxFamily (Fin n) d ↦
          sconvEdgeRel k (mapIdeal π S) (maxFamilyPerm π u) j).card =
        (Finset.univ.filter fun j : maxFamily (Fin n) d ↦ sconvEdgeRel k S u j).card := by
    refine Finset.card_equiv (maxFamilyPerm π).symm fun j ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [Equiv.apply_symm_apply] using
      sconvEdgeRel_mapIdeal_iff k S π u ((maxFamilyPerm π).symm j)
  have hsum :
      (∑ j ∈ Finset.univ.filter (fun j : maxFamily (Fin n) d ↦
            sconvEdgeRel k (mapIdeal π S) (maxFamilyPerm π u) j),
          f_MLP (crossAttention
            (linProj (sconvPreprocess φ_me φ_ne m₁ x_S (maxFamilyPerm π u)) W_Q)
            (linProj (sconvPreprocess φ_me φ_ne m₁ x_S j) W_K)
            (linProj (sconvPreprocess φ_me φ_ne m₁ x_S j) W_V)) c) =
        ∑ j ∈ Finset.univ.filter (fun j : maxFamily (Fin n) d ↦ sconvEdgeRel k S u j),
          f_MLP (crossAttention
            (linProj (sconvPreprocess φ_me φ_ne m₀ x_S u) W_Q)
            (linProj (sconvPreprocess φ_me φ_ne m₀ x_S j) W_K)
            (linProj (sconvPreprocess φ_me φ_ne m₀ x_S j) W_V)) c := by
    refine Finset.sum_equiv (maxFamilyPerm π).symm (fun j ↦ ?_) (fun j _ ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [Equiv.apply_symm_apply] using
        sconvEdgeRel_mapIdeal_iff k S π u ((maxFamilyPerm π).symm j)
    · have hj_eq : j = maxFamilyPerm π ((maxFamilyPerm π).symm j) :=
        ((maxFamilyPerm π).apply_symm_apply j).symm
      have hattn :
          crossAttention
              (linProj (sconvPreprocess φ_me φ_ne m₁ x_S (maxFamilyPerm π u)) W_Q)
              (linProj (sconvPreprocess φ_me φ_ne m₁ x_S j) W_K)
              (linProj (sconvPreprocess φ_me φ_ne m₁ x_S j) W_V) =
            fun p ↦ crossAttention
              (linProj (sconvPreprocess φ_me φ_ne m₀ x_S u) W_Q)
              (linProj (sconvPreprocess φ_me φ_ne m₀ x_S ((maxFamilyPerm π).symm j)) W_K)
              (linProj (sconvPreprocess φ_me φ_ne m₀ x_S ((maxFamilyPerm π).symm j)) W_V)
              (π.symm p) := by
        ext p h c'
        have hq : linProj (sconvPreprocess φ_me φ_ne m₁ x_S (maxFamilyPerm π u)) W_Q =
            fun var ↦ linProj (sconvPreprocess φ_me φ_ne m₀ x_S u) W_Q (π.symm var) :=
          funext (hproj u W_Q)
        have hk : linProj (sconvPreprocess φ_me φ_ne m₁ x_S j) W_K =
            fun var ↦ linProj (sconvPreprocess φ_me φ_ne m₀ x_S
              ((maxFamilyPerm π).symm j)) W_K (π.symm var) := by
          have hk0 := funext (hproj ((maxFamilyPerm π).symm j) W_K)
          rwa [← hj_eq] at hk0
        have hv : linProj (sconvPreprocess φ_me φ_ne m₁ x_S j) W_V =
            fun var ↦ linProj (sconvPreprocess φ_me φ_ne m₀ x_S
              ((maxFamilyPerm π).symm j)) W_V (π.symm var) := by
          have hv0 := funext (hproj ((maxFamilyPerm π).symm j) W_V)
          rwa [← hj_eq] at hv0
        rw [hq, hk, hv, crossAttention_perm]
      rw [hattn, hf_inv π.symm]
  rw [hcard, hsum]

end VariablePermutationEquivariance

end Papers.arxiv_2606_22922
