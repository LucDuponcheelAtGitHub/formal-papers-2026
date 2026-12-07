module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muskan Khaneja, Prasant Singh, "Minimum
   Schubert Codewords and Second-Minimum Grassmann Codewords", arXiv:2609.04916 (v2),
   https://arxiv.org/abs/2609.04916v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.AlgebraicGeometry.FlagVarieties.CompleteFlag
public import PaperLib.LinearAlgebra.Grassmannian.Basic
public import Papers.arxiv_2609_04916.Decomposability
public import Papers.arxiv_2609_04916.DimensionSeq

/-!
# Partial Flags, Schubert Varieties, and Schubert Decomposability

This module formalizes the geometric definitions and structural results for partial flags and
Schubert varieties from Section 2 of Muskan Khaneja and Prasant Singh, *Minimum Schubert Codewords
and Second-Minimum Grassmann Codewords* (`arXiv:2609.04916v2`):

1. **Partial flags and Schubert varieties**: `PartialFlag F V α` (defined via canonical
   `Module.PartialFlag`), `schubertVariety A` ($\Omega_\alpha(\ell, m)$), the block-endpoint
   characterization, $\Omega_{\mathrm{top}}(\ell, m) = G(\ell, V)$, existence of flag-adapted
   bases, and flag truncation `partialFlagTruncate`.
2. **Schubert decomposability**: `IsSchubertDecomposable A f` (Definition 2.1), equivalence with
   complete decomposability for the top sequence, and existence of Schubert decomposable elements
   for every partial flag.

## Main declarations

- `Papers.arxiv_2609_04916.PartialFlag`, `Papers.arxiv_2609_04916.partialFlagTruncate`,
  `Papers.arxiv_2609_04916.schubertVariety`,
  `Papers.arxiv_2609_04916.mem_schubertVariety_iff_isBlockEndpoint`,
  `Papers.arxiv_2609_04916.IsSchubertDecomposable`,
  `Papers.arxiv_2609_04916.exists_isSchubertDecomposable`,
  `Papers.arxiv_2609_04916.counterexample_blockEndpoint_schubertVariety_omits_last`,
  `Papers.arxiv_2609_04916.counterexample_blockEndpoint_schubertVariety_blockIndex`,
  `Papers.arxiv_2609_04916.counterexample_isSchubertDecomposable_omits_last`.

## Source correspondence

- Section 2 (`main.tex`, lines 130–185): partial flags, Schubert
  varieties, block-endpoint characterization, and Definition 2.1.

## Formalization Notes

- Section 2 (`main.tex`, lines 164–180): `main.tex` line 164 defines $p_{u+1} = \ell$, whereas
  line 166 writes $\Omega_\alpha(\ell, m) = \{L \in G(\ell, V) : \dim(L \cap A_{p_i}) \ge i \text{
  for } i = 1, 2, \dots, u\}$ (omitting $p_{u+1} = \ell$ and writing $i$ for $p_i$), and
  Definition 2.1 (line 178) writes $i = 1, \dots, u$ (omitting $p_{u+1} = \ell$). Both
  `mem_schubertVariety_iff_isBlockEndpoint` and `IsSchubertDecomposable` include the terminal
  endpoint $p_{u+1} = \ell$ and use $p_i$, matching Ghorpade–Singh [Def. 2.1] and the proof usage
  at `main.tex:449`; see `counterexample_blockEndpoint_schubertVariety_omits_last`,
  `counterexample_blockEndpoint_schubertVariety_blockIndex`, and
  `counterexample_isSchubertDecomposable_omits_last`.
-/

public section

namespace Papers.arxiv_2609_04916

open scoped BigOperators

section PartialFlagAndSchubertVariety

/-- A partial flag $A_1 \subset A_2 \subset \dots \subset A_\ell$ of subspaces of $V$ adapted to a
dimension sequence $\alpha \in I(\ell, m)$, satisfying $\dim_F A_i = \alpha_i$, reusing
`Module.PartialFlag`. -/
abbrev PartialFlag (F V : Type*) [Field F] [AddCommGroup V] [Module F V]
    {ℓ m : ℕ} (α : DimensionSeq ℓ m) : Type _ :=
  Module.PartialFlag F α.seq V

/-- Truncating a partial flag $A_1 \subset \dots \subset A_{\ell+1}$ to
$A_1 \subset \dots \subset A_\ell$. -/
def partialFlagTruncate {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {ℓ m : ℕ} {α : DimensionSeq (ℓ + 1) m} (A : PartialFlag F V α) :
    PartialFlag F V α.truncate where
  subspace i := A.subspace i.castSucc
  finiteDimensional := A.finiteDimensional
  mono _ _ h := A.mono (Fin.castSucc_le_castSucc_iff.mpr h)
  finrank_subspace i := (A.finrank_subspace i.castSucc).trans (α.truncate_apply i).symm

/-- Entrywise evaluation of `partialFlagTruncate`. -/
@[simp, grind =]
theorem partialFlagTruncate_subspace {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {ℓ m : ℕ} {α : DimensionSeq (ℓ + 1) m} (A : PartialFlag F V α) (i : Fin ℓ) :
    (partialFlagTruncate A).subspace i = A.subspace i.castSucc := by
  rfl

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private lemma card_filter_le_fin {ℓ : ℕ} (p : Fin ℓ) :
    (Finset.univ.filter (· ≤ p)).card = p.1 + 1 := by
  have hmap : Finset.univ.filter (· ≤ p) =
      Finset.univ.map (Fin.castLEEmb (Nat.succ_le_of_lt p.2)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply, Fin.le_def]
    exact ⟨fun h ↦ ⟨⟨k.1, Nat.lt_succ_of_le h⟩, rfl⟩,
      fun ⟨r, hr⟩ ↦ hr ▸ Nat.le_of_lt_succ r.2⟩
  rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- The Schubert variety $\Omega_\alpha(\ell, m) \subseteq G(\ell, V)$ associated to a partial flag
$A$ of dimension sequence $\alpha \in I(\ell, m)$. -/
def schubertVariety {ℓ m : ℕ} {α : DimensionSeq ℓ m} (A : PartialFlag F V α) :
    Set (Grassmannian F ℓ V) :=
  {L : Grassmannian F ℓ V |
    ∀ i : Fin ℓ, i.1 + 1 ≤ Module.finrank F ↥(L.submodule ⊓ A.subspace i)}

/-- Definitional unfolding of `schubertVariety`. -/
theorem schubertVariety_def {ℓ m : ℕ} {α : DimensionSeq ℓ m} (A : PartialFlag F V α) :
    schubertVariety A =
      {L : Grassmannian F ℓ V |
        ∀ i : Fin ℓ, i.1 + 1 ≤ Module.finrank F ↥(L.submodule ⊓ A.subspace i)} := by
  rfl

/-- Membership characterization for `schubertVariety`. -/
@[simp, grind =]
theorem mem_schubertVariety_iff {ℓ m : ℕ} {α : DimensionSeq ℓ m} (A : PartialFlag F V α)
    (L : Grassmannian F ℓ V) :
    L ∈ schubertVariety A ↔
      ∀ i : Fin ℓ, i.1 + 1 ≤ Module.finrank F ↥(L.submodule ⊓ A.subspace i) := by
  rfl

/-- Every subspace $L \in \Omega_\alpha(\ell, m)$ (with $1 \le \ell$) is contained in $A_\ell$. -/
theorem le_last_of_mem_schubertVariety {ℓ m : ℕ} {α : DimensionSeq ℓ m}
    {A : PartialFlag F V α} {L : Grassmannian F ℓ V} (hL : L ∈ schubertVariety A) (hℓ : 1 ≤ ℓ) :
    L.submodule ≤ A.subspace ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ := by
  let last : Fin ℓ := ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩
  have h1 : (ℓ - 1) + 1 ≤ Module.finrank F ↥(L.submodule ⊓ A.subspace last) := hL last
  have hle : Module.finrank F L.submodule ≤ Module.finrank F ↥(L.submodule ⊓ A.subspace last) := by
    rw [L.finrank_submodule]; exact (Nat.sub_add_cancel hℓ).symm.trans_le h1
  exact inf_eq_left.mp (Submodule.eq_of_le_of_finrank_le inf_le_left hle)

/-- **Block-endpoint characterization of $\Omega_\alpha(\ell, m)$**: a point $L \in G(\ell, V)$
belongs to `schubertVariety A` iff $\dim_F(L \cap A_p) \ge p + 1$ at every block endpoint $p$. -/
theorem mem_schubertVariety_iff_isBlockEndpoint [FiniteDimensional F V] {ℓ m : ℕ}
    {α : DimensionSeq ℓ m} (A : PartialFlag F V α) (L : Grassmannian F ℓ V) :
    L ∈ schubertVariety A ↔
      ∀ p : Fin ℓ, α.IsBlockEndpoint p →
        p.1 + 1 ≤ Module.finrank F ↥(L.submodule ⊓ A.subspace p) := by
  refine ⟨fun hL p _ ↦ hL p, fun hp j ↦ ?_⟩
  obtain ⟨p, hjp, hbp, hsub, _⟩ := α.exists_isBlockEndpoint_ge j
  have hAj_le_Ap : A.subspace j ≤ A.subspace p := A.mono hjp
  have hinf : (L.submodule ⊓ A.subspace p) ⊓ A.subspace j = L.submodule ⊓ A.subspace j := by
    rw [inf_assoc, inf_of_le_right hAj_le_Ap]
  have hsup_dim : Module.finrank F ↥((L.submodule ⊓ A.subspace p) ⊔ A.subspace j) ≤ α p := by
    rw [← A.finrank_subspace p]; exact Submodule.finrank_mono (sup_le inf_le_right hAj_le_Ap)
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq (L.submodule ⊓ A.subspace p) (A.subspace j)
  rw [hinf, A.finrank_subspace j] at hmod
  have := hp p hbp; have := α.index_add_one_le j; have := α.index_add_one_le p; omega

/-- For the top consecutive dimension sequence $\alpha = (m - \ell + 1, \dots, m)$,
$\Omega_\alpha(\ell, m) = G(\ell, V)$. -/
theorem schubertVariety_top [FiniteDimensional F V] {ℓ m : ℕ} (h : ℓ ≤ m)
    (hdim : Module.finrank F V = m) (A : PartialFlag F V (DimensionSeq.top ℓ m h)) :
    schubertVariety A = Set.univ := by
  ext L; simp only [mem_schubertVariety_iff, Set.mem_univ, iff_true]; intro i
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq L.submodule (A.subspace i)
  rw [L.finrank_submodule, A.finrank_subspace, DimensionSeq.top_apply] at hmod
  have := (Submodule.finrank_le (L.submodule ⊔ A.subspace i)).trans_eq hdim; omega

/-- For any consecutive dimension sequence $\alpha \in I(\ell, m)$ with $1 \le \ell$,
$L \in \Omega_\alpha(\ell, m)$ iff $L \subseteq A_{\ell-1}$. -/
theorem mem_schubertVariety_iff_le_last_of_isConsecutive [FiniteDimensional F V] {ℓ m : ℕ}
    {α : DimensionSeq ℓ m} (hα : α.IsConsecutive) (hℓ : 1 ≤ ℓ) (A : PartialFlag F V α)
    (L : Grassmannian F ℓ V) :
    L ∈ schubertVariety A ↔ L.submodule ≤ A.subspace ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ := by
  refine ⟨fun hL ↦ le_last_of_mem_schubertVariety hL hℓ, fun hL ↦ ?_⟩
  rw [mem_schubertVariety_iff_isBlockEndpoint]
  intro p hp
  have hlast : p.1 + 1 = ℓ := (hα.isBlockEndpoint_iff p).mp hp
  have hp_eq : p = ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
  subst hp_eq; rw [inf_of_le_left hL, L.finrank_submodule]; omega

/-- If $W_0, \dots, W_{r-1}$ are subspaces of a finite-dimensional vector space $M$ satisfying
$\dim_F W_i \ge i + 1$ for all $i \in \mathrm{Fin}\,r$, then there exists a linearly independent
family $v : \mathrm{Fin}\,r \to M$ with $v_i \in W_i$ for all $i$. -/
theorem exists_linearIndependent_mem_of_le_finrank {M : Type*} [AddCommGroup M] [Module F M]
    [FiniteDimensional F M] {r : ℕ} (W : Fin r → Submodule F M)
    (hW : ∀ i : Fin r, i.1 + 1 ≤ Module.finrank F (W i)) :
    ∃ v : Fin r → M, LinearIndependent F v ∧ ∀ i : Fin r, v i ∈ W i := by
  induction r with
  | zero => exact ⟨Fin.elim0, linearIndependent_empty_type, fun i ↦ i.elim0⟩
  | succ r ih =>
    obtain ⟨v, hv, hmem⟩ := ih (W ∘ Fin.castSucc) (fun i ↦ hW i.castSucc)
    set S := Submodule.span F (Set.range v)
    have hdimS : Module.finrank F S = r := by rw [finrank_span_eq_card hv, Fintype.card_fin]
    have hdimW : r + 1 ≤ Module.finrank F (W (Fin.last r)) := hW (Fin.last r)
    have hnot_le : ¬ W (Fin.last r) ≤ S := fun hle ↦ by have := Submodule.finrank_mono hle; omega
    obtain ⟨x, hxW, hxS⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
    refine ⟨Fin.snoc v x, ?_, fun i ↦ ?_⟩
    · rw [Fintype.linearIndependent_iff] at hv ⊢
      intro g hg
      rw [Fin.sum_univ_castSucc] at hg
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at hg
      have hglast : g (Fin.last r) = 0 := by
        by_contra hne
        apply hxS
        have h1 : g (Fin.last r) • x = -∑ i : Fin r, g i.castSucc • v i :=
          eq_neg_of_add_eq_zero_right hg
        have hx_eq : x = -((g (Fin.last r))⁻¹ • ∑ i : Fin r, g i.castSucc • v i) := by
          calc x = (g (Fin.last r))⁻¹ • (g (Fin.last r) • x) := (inv_smul_smul₀ hne x).symm
            _ = -((g (Fin.last r))⁻¹ • ∑ i : Fin r, g i.castSucc • v i) := by rw [h1, smul_neg]
        rw [hx_eq]
        exact Submodule.neg_mem _ (Submodule.smul_mem _ _
          (Submodule.sum_mem _ fun i _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))))
      rw [hglast, zero_smul, add_zero] at hg
      intro i
      exact i.lastCases hglast (fun i ↦ hv (g ∘ Fin.castSucc) hg i)
    · exact i.lastCases (by simpa using hxW) (fun i ↦ by simpa using hmem i)

/-- Every $L \in \Omega_\alpha(\ell, m)$ admits a flag-adapted basis $u$ of $L$ with
$(u\,i : V) \in A\,i$ for all $i \in \mathrm{Fin}\,\ell$. -/
theorem exists_basis_mem_of_mem_schubertVariety {ℓ m : ℕ}
    {α : DimensionSeq ℓ m} {A : PartialFlag F V α} {L : Grassmannian F ℓ V}
    (hL : L ∈ schubertVariety A) :
    ∃ u : Module.Basis (Fin ℓ) F L.submodule, ∀ i : Fin ℓ, (u i : V) ∈ A.subspace i := by
  let _ := A.finiteDimensional
  let W : Fin ℓ → Submodule F L.submodule := fun i ↦ (A.subspace i).comap L.submodule.subtype
  have hW : ∀ i : Fin ℓ, i.1 + 1 ≤ Module.finrank F (W i) := by
    intro i
    have heq := Submodule.map_comap_subtype L.submodule (A.subspace i)
    have hfin := (Submodule.equivMapOfInjective L.submodule.subtype
      L.submodule.injective_subtype (W i)).finrank_eq
    rw [heq] at hfin; rw [hfin]; exact hL i
  obtain ⟨v, hv, hmem⟩ := exists_linearIndependent_mem_of_le_finrank W hW
  have hspan : ⊤ ≤ Submodule.span F (Set.range v) := by
    rw [Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card hv).trans (by simp [L.finrank_submodule]))]
  exact ⟨Module.Basis.mk hv hspan, fun i ↦ by rw [Module.Basis.mk_apply]; exact hmem i⟩

/-- An element $f \in \bigwedge^{m-\ell} V$ is *Schubert decomposable* with respect to a partial
flag $A$ of dimension sequence $\alpha \in I(\ell, m)$ if $f$ is completely decomposable and
$\dim_F(V_f \cap A_p) = \alpha_p - (p + 1)$ at every block endpoint $p$ of $\alpha$. -/
def IsSchubertDecomposable {ℓ m : ℕ} {α : DimensionSeq ℓ m} (A : PartialFlag F V α)
    (f : ⋀[F]^(m - ℓ) V) : Prop :=
  IsDecomposable f ∧
    ∀ p : Fin ℓ, α.IsBlockEndpoint p →
      Module.finrank F ↥(annihilatorSubspace f ⊓ A.subspace p) = α p - (p.1 + 1)

/-- Definitional unfolding of `IsSchubertDecomposable`. -/
theorem isSchubertDecomposable_def {ℓ m : ℕ} {α : DimensionSeq ℓ m} (A : PartialFlag F V α)
    (f : ⋀[F]^(m - ℓ) V) :
    IsSchubertDecomposable A f =
      (IsDecomposable f ∧
        ∀ p : Fin ℓ, α.IsBlockEndpoint p →
          Module.finrank F ↥(annihilatorSubspace f ⊓ A.subspace p) = α p - (p.1 + 1)) := by
  rfl

/-- Unfolding characterization of `IsSchubertDecomposable`. -/
@[simp, grind =]
theorem isSchubertDecomposable_iff {ℓ m : ℕ} {α : DimensionSeq ℓ m} (A : PartialFlag F V α)
    (f : ⋀[F]^(m - ℓ) V) :
    IsSchubertDecomposable A f ↔
      IsDecomposable f ∧
        ∀ p : Fin ℓ, α.IsBlockEndpoint p →
          Module.finrank F ↥(annihilatorSubspace f ⊓ A.subspace p) = α p - (p.1 + 1) := by
  rfl

/-- Every Schubert decomposable element is completely decomposable. -/
theorem IsSchubertDecomposable.isDecomposable {ℓ m : ℕ} {α : DimensionSeq ℓ m}
    {A : PartialFlag F V α} {f : ⋀[F]^(m - ℓ) V} (hf : IsSchubertDecomposable A f) :
    IsDecomposable f := hf.1

/-- For the top consecutive dimension sequence $\alpha = (m - \ell + 1, \dots, m)$, Schubert
decomposability coincides with complete decomposability. -/
theorem isSchubertDecomposable_top_iff [FiniteDimensional F V] {ℓ m : ℕ} (h : ℓ ≤ m)
    (hdim : Module.finrank F V = m) (A : PartialFlag F V (DimensionSeq.top ℓ m h))
    (f : ⋀[F]^(m - ℓ) V) : IsSchubertDecomposable A f ↔ IsDecomposable f := by
  refine ⟨fun hf ↦ hf.1, fun hf ↦ ⟨hf, fun p hp ↦ ?_⟩⟩
  have hlast : p.1 + 1 = ℓ :=
    ((DimensionSeq.isConsecutive_top ℓ m h).isBlockEndpoint_iff p).mp hp
  have hAp_dim : Module.finrank F (A.subspace p) = Module.finrank F V := by
    rw [A.finrank_subspace, DimensionSeq.top_apply, hlast, hdim]; omega
  rw [Submodule.eq_top_of_finrank_eq hAp_dim, inf_top_eq, hf.finrank_annihilatorSubspace,
    DimensionSeq.top_apply]; omega

private noncomputable def coordSubspace {m : ℕ} (e : Module.Basis (Fin m) F V)
    (S : Finset (Fin m)) : Submodule F V :=
  Submodule.span F (e '' (S : Set (Fin m)))

private lemma mem_coordSubspace_iff {m : ℕ} (e : Module.Basis (Fin m) F V) (S : Finset (Fin m))
    (x : V) : x ∈ coordSubspace e S ↔ ∀ j : Fin m, j ∉ S → e.repr x j = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨i, hi, rfl⟩
      intro j hj; have hij : i ≠ j := fun h ↦ hj (h ▸ hi); simp [Module.Basis.repr_self, hij]
    | zero => intro j _; simp
    | add _ _ _ _ hy hz => intro j hj; simp [hy j hj, hz j hj]
    | smul _ _ _ hy => intro j hj; simp [hy j hj]
  · rw [← e.sum_repr x]
    have hsum : ∑ j : Fin m, e.repr x j • e j = ∑ j ∈ S, e.repr x j • e j :=
      (Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by rw [hx j hj, zero_smul]).symm
    rw [hsum]
    exact Submodule.sum_mem _ fun j hj ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)

private lemma coordSubspace_inf {m : ℕ} (e : Module.Basis (Fin m) F V) (S T : Finset (Fin m)) :
    coordSubspace e S ⊓ coordSubspace e T = coordSubspace e (S ∩ T) := by
  ext x; simp only [Submodule.mem_inf, mem_coordSubspace_iff, Finset.mem_inter, not_and_or]
  exact ⟨fun ⟨hS, hT⟩ j hj ↦ hj.elim (hS j) (hT j),
    fun h ↦ ⟨fun j hj ↦ h j (Or.inl hj), fun j hj ↦ h j (Or.inr hj)⟩⟩

private lemma finrank_coordSubspace {m : ℕ} (e : Module.Basis (Fin m) F V) (S : Finset (Fin m)) :
    Module.finrank F (coordSubspace e S) = S.card := by
  have himg : e '' (S : Set (Fin m)) = Set.range (fun j : S ↦ e j.1) := by ext x; simp
  have hli : LinearIndependent F (fun j : S ↦ e j.1) :=
    e.linearIndependent.comp Subtype.val Subtype.val_injective
  rw [coordSubspace, himg, finrank_span_eq_card hli, Fintype.card_coe]

/-- For every partial flag $A$ adapted to $\alpha \in I(\ell, m)$ in an $m$-dimensional vector
space $V$, there exists a Schubert decomposable exterior vector $f \in \bigwedge^{m-\ell} V$. -/
theorem exists_isSchubertDecomposable [FiniteDimensional F V] {ℓ m : ℕ}
    {α : DimensionSeq ℓ m} (hdim : Module.finrank F V = m) (A : PartialFlag F V α) :
    ∃ f : ⋀[F]^(m - ℓ) V, IsSchubertDecomposable A f := by
  classical
  let U : Fin m → Submodule F V := fun j ↦ ⨅ (i : Fin ℓ) (_ : j.1 < α i), A.subspace i
  have hU : ∀ j : Fin m, j.1 + 1 ≤ Module.finrank F (U j) := fun j ↦ by
    let Sj : Finset (Fin ℓ) := Finset.univ.filter (fun i : Fin ℓ ↦ j.1 < α i)
    by_cases hSj : Sj.Nonempty
    · let i₀ : Fin ℓ := Sj.min' hSj
      have hi₀_lt : j.1 < α i₀ := (Finset.mem_filter.mp (Sj.min'_mem hSj)).2
      have hle_U : A.subspace i₀ ≤ U j := le_iInf₂ fun i hi ↦
        A.mono (Sj.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
      have hdim_le : α i₀ ≤ Module.finrank F (U j) := by
        rw [← A.finrank_subspace i₀]; exact Submodule.finrank_mono hle_U
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hSj
      have htop : U j = ⊤ := by
        simp only [U, iInf_eq_top]; intro i hi
        have : i ∈ Sj := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        rw [hSj] at this; exact (Finset.notMem_empty i this).elim
      rw [htop, finrank_top, hdim]; exact j.2
  obtain ⟨v, hv, hvU⟩ := exists_linearIndependent_mem_of_le_finrank U hU
  have hspan : ⊤ ≤ Submodule.span F (Set.range v) := by
    rw [Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hv).trans (by simp [hdim]))]
  let e : Module.Basis (Fin m) F V := Module.Basis.mk hv hspan
  have he_apply : ∀ j : Fin m, e j = v j := Module.Basis.mk_apply hv hspan
  let S : Fin ℓ → Finset (Fin m) := fun i ↦ Finset.univ.filter (fun j : Fin m ↦ j.1 < α i)
  have hS_card : ∀ i : Fin ℓ, (S i).card = α i := fun i ↦ by
    have hmap : S i = Finset.univ.map (Fin.castLEEmb (α.le_m i)) := by
      ext j
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castLEEmb_apply]
      exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.2⟩
    rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hA_eq : ∀ i : Fin ℓ, A.subspace i = coordSubspace e (S i) := fun i ↦ by
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · rw [coordSubspace, Submodule.span_le]
      rintro x ⟨j, hj, rfl⟩
      have hUj : U j ≤ A.subspace i := iInf₂_le i (Finset.mem_filter.mp hj).2
      rw [he_apply]; exact hUj (hvU j)
    · rw [finrank_coordSubspace, hS_card, A.finrank_subspace]
  let jumpEmb : Fin ℓ ↪ Fin m :=
    ⟨fun i ↦ ⟨α i - 1, by have := α.pos i; have := α.le_m i; omega⟩, fun i k hik ↦ by
      have := α.pos i; have := α.pos k; have heq : α i - 1 = α k - 1 := congr_arg Fin.val hik
      exact α.strictMono.injective (by omega)⟩
  let J : Finset (Fin m) := Finset.univ.map jumpEmb
  let T : Finset (Fin m) := Jᶜ
  have hT_card : T.card = m - ℓ := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  let t₀ : Set.powersetCard (Fin m) (m - ℓ) := ⟨T, Set.powersetCard.mem_iff.mpr hT_card⟩
  let w : Fin (m - ℓ) → V := e ∘ Set.powersetCard.ofFinEmbEquiv.symm t₀
  have hw_li : LinearIndependent F w :=
    e.linearIndependent.comp _ (Set.powersetCard.ofFinEmbEquiv.symm t₀).injective
  let f : ⋀[F]^(m - ℓ) V := exteriorPower.ιMulti F (m - ℓ) w
  have hf_ann : annihilatorSubspace f = coordSubspace e T := by
    rw [annihilatorSubspace_ιMulti hw_li, coordSubspace, Set.range_comp]
    congr 2; ext j; exact Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t₀ j
  refine ⟨f, isDecomposable_ιMulti_of_linearIndependent hw_li, fun p _ ↦ ?_⟩
  rw [hf_ann, hA_eq p, coordSubspace_inf, finrank_coordSubspace]
  have hJS : J ∩ S p = (Finset.univ.filter (· ≤ p)).map jumpEmb := by
    ext j
    simp only [J, S, Finset.mem_inter, Finset.mem_map, Finset.mem_univ, true_and,
      Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨k, rfl⟩, hlt⟩
      change α k - 1 < α p at hlt; have := α.pos k
      exact ⟨k, α.strictMono.le_iff_le.mp (by omega), rfl⟩
    · rintro ⟨k, hkp, rfl⟩
      refine ⟨⟨k, rfl⟩, ?_⟩
      change α k - 1 < α p; have := α.pos k; have := α.strictMono.monotone hkp; omega
  have hTS : T ∩ S p = S p \ (J ∩ S p) := by ext j; simp [T, and_comm]
  rw [hTS, Finset.card_sdiff_of_subset Finset.inter_subset_right, hS_card p, hJS,
    Finset.card_map, card_filter_le_fin]

section CounterexamplesBlockEndpoints

private noncomputable def coordFlag [FiniteDimensional F V] {ℓ m : ℕ}
    (b : Module.Basis (Fin m) F V) (α : DimensionSeq ℓ m) : PartialFlag F V α where
  subspace i := coordSubspace b (Finset.univ.filter fun j : Fin m ↦ j.1 < α i)
  finiteDimensional := inferInstance
  mono _ _ hij := by
    dsimp only [coordSubspace]
    exact Submodule.span_mono (Set.image_mono fun j hj ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact lt_of_lt_of_le hj (α.strictMono.monotone hij))
  finrank_subspace i := by
    rw [finrank_coordSubspace]
    have hmap : Finset.univ.filter (fun j : Fin m ↦ j.1 < α i) =
        Finset.univ.map (Fin.castLEEmb (α.le_m i)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castLEEmb_apply]
      exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.2⟩
    rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma coordFlag_subspace_eq [FiniteDimensional F V] {ℓ m : ℕ}
    (b : Module.Basis (Fin m) F V) (α : DimensionSeq ℓ m) (i : Fin ℓ) :
    (coordFlag b α).subspace i =
      coordSubspace b (Finset.univ.filter fun j : Fin m ↦ j.1 < α i) :=
  rfl

/-- **Counterexample 1 for printed block-endpoint formula (`main.tex:166`)**: for $\ell = 2$,
$m = 4$, and non-consecutive $\alpha = (1, 3) \in I(2, 4)$ ($u = 1$, $p_1 = 1$, $p_2 = 2$),
omitting the terminal endpoint $p_{u+1} = 2$ admits a partial flag $A$ and
$L \in G(2, V)$ satisfying $\dim(L \cap A_p) \ge p$ at every interior block endpoint ($p < \ell$),
yet $L \notin \Omega_\alpha(2, 4)$. -/
theorem counterexample_blockEndpoint_schubertVariety_omits_last
    [FiniteDimensional F V] (b : Module.Basis (Fin 4) F V) :
    let α : DimensionSeq 2 4 :=
      ⟨![1, 3], fun i ↦ by fin_cases i <;> decide, fun i ↦ by fin_cases i <;> decide,
        fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
    ∃ (A : PartialFlag F V α) (L : Grassmannian F 2 V),
      (∀ p : Fin 2, p.1 + 1 < 2 → α.IsBlockEndpoint p →
        p.1 + 1 ≤ Module.finrank F ↥(L.submodule ⊓ A.subspace p)) ∧
      L ∉ schubertVariety A := by
  let α : DimensionSeq 2 4 :=
    ⟨![1, 3], fun i ↦ by fin_cases i <;> decide, fun i ↦ by fin_cases i <;> decide,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  let A : PartialFlag F V α := coordFlag b α
  let L : Grassmannian F 2 V :=
    ⟨coordSubspace b {0, 3}, inferInstance, by rw [finrank_coordSubspace]; decide⟩
  have hL_sub : L.submodule = coordSubspace b {0, 3} := rfl
  refine ⟨A, L, fun p hp _ ↦ ?_, fun hL ↦ ?_⟩
  · have hp0 : p = 0 := Fin.ext (by omega)
    subst hp0
    have hinf : L.submodule ⊓ A.subspace 0 = coordSubspace b {0} := by
      rw [hL_sub, show A.subspace 0 = coordSubspace b _ from coordFlag_subspace_eq b α 0,
        coordSubspace_inf]
      congr 1
    rw [hinf, finrank_coordSubspace]; decide
  · have h1 := hL ⟨1, by decide⟩
    have hinf : L.submodule ⊓ A.subspace ⟨1, by decide⟩ = coordSubspace b {0} := by
      rw [hL_sub,
        show A.subspace ⟨1, by decide⟩ = coordSubspace b _ from
          coordFlag_subspace_eq b α ⟨1, by decide⟩,
        coordSubspace_inf]
      congr 1
    rw [hinf, finrank_coordSubspace] at h1
    revert h1; decide

/-- **Counterexample 2 for printed block-endpoint formula (`main.tex:166`)**: for $\ell = 3$,
$m = 5$, and $\alpha = (1, 2, 4) \in I(3, 5)$ ($u = 1$, $p_1 = 2$, $p_2 = 3$), replacing $p_i$ by
the block index $i$ admits a partial flag $A$ and $L \in G(3, V)$ satisfying
$\dim(L \cap A_{p_1}) = 1 \ge 1$ and $\dim(L \cap A_{p_2}) = 3 \ge 2$, yet
$L \notin \Omega_\alpha(3, 5)$. -/
theorem counterexample_blockEndpoint_schubertVariety_blockIndex
    [FiniteDimensional F V] (b : Module.Basis (Fin 5) F V) :
    let α : DimensionSeq 3 5 :=
      ⟨![1, 2, 4], fun i ↦ by fin_cases i <;> decide, fun i ↦ by fin_cases i <;> decide,
        fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
    ∃ (A : PartialFlag F V α) (L : Grassmannian F 3 V),
      1 ≤ Module.finrank F ↥(L.submodule ⊓ A.subspace ⟨1, by decide⟩) ∧
      2 ≤ Module.finrank F ↥(L.submodule ⊓ A.subspace ⟨2, by decide⟩) ∧
      L ∉ schubertVariety A := by
  let α : DimensionSeq 3 5 :=
    ⟨![1, 2, 4], fun i ↦ by fin_cases i <;> decide, fun i ↦ by fin_cases i <;> decide,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  let A : PartialFlag F V α := coordFlag b α
  let L : Grassmannian F 3 V :=
    ⟨coordSubspace b {0, 2, 3}, inferInstance, by rw [finrank_coordSubspace]; decide⟩
  have hL_sub : L.submodule = coordSubspace b {0, 2, 3} := rfl
  have hinf1 : L.submodule ⊓ A.subspace ⟨1, by decide⟩ = coordSubspace b {0} := by
    rw [hL_sub,
      show A.subspace ⟨1, by decide⟩ = coordSubspace b _ from
        coordFlag_subspace_eq b α ⟨1, by decide⟩,
      coordSubspace_inf]
    congr 1
  have hinf2 : L.submodule ⊓ A.subspace ⟨2, by decide⟩ = coordSubspace b {0, 2, 3} := by
    rw [hL_sub,
      show A.subspace ⟨2, by decide⟩ = coordSubspace b _ from
        coordFlag_subspace_eq b α ⟨2, by decide⟩,
      coordSubspace_inf]
    congr 1
  refine ⟨A, L, ?_, ?_, fun hL ↦ ?_⟩
  · rw [hinf1, finrank_coordSubspace]; decide
  · rw [hinf2, finrank_coordSubspace]; decide
  · have h1 := hL ⟨1, by decide⟩
    rw [hinf1, finrank_coordSubspace] at h1
    revert h1; decide

/-- **Counterexample for printed Definition 2.1 (`main.tex:178`)**: for $\ell = 2$, $m = 4$, and
non-consecutive $\alpha = (1, 3) \in I(2, 4)$ ($u = 1$, $p_1 = 1$, $p_2 = 2$), the exterior
product $f = b_1 \wedge b_2 \in \bigwedge^2 V$ is completely decomposable and satisfies
$\dim(V_f \cap A_{p_i}) = \alpha_{p_i} - p_i$ at every interior block endpoint ($i = 1, \dots, u$),
yet fails at the terminal endpoint $p_{u+1} = 2$ and is not Schubert decomposable. -/
theorem counterexample_isSchubertDecomposable_omits_last
    [FiniteDimensional F V] (b : Module.Basis (Fin 4) F V) :
    let α : DimensionSeq 2 4 :=
      ⟨![1, 3], fun i ↦ by fin_cases i <;> decide, fun i ↦ by fin_cases i <;> decide,
        fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
    ∃ A : PartialFlag F V α,
      let f : ⋀[F]^(4 - 2) V := exteriorPower.ιMulti F (4 - 2) ![b 1, b 2]
      IsDecomposable f ∧
        (∀ p : Fin 2, p.1 + 1 < 2 → α.IsBlockEndpoint p →
          Module.finrank F ↥(annihilatorSubspace f ⊓ A.subspace p) = α p - (p.1 + 1)) ∧
        ¬ IsSchubertDecomposable A f := by
  let α : DimensionSeq 2 4 :=
    ⟨![1, 3], fun i ↦ by fin_cases i <;> decide, fun i ↦ by fin_cases i <;> decide,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  let A : PartialFlag F V α := coordFlag b α
  let idx : Fin 2 → Fin 4 := ![1, 2]
  have hidx_inj : Function.Injective idx := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [idx]
  have hli : LinearIndependent F (b ∘ idx) := b.linearIndependent.comp idx hidx_inj
  let f : ⋀[F]^(4 - 2) V := exteriorPower.ιMulti F (4 - 2) (b ∘ idx)
  have hf_eq : f = exteriorPower.ιMulti F (4 - 2) ![b 1, b 2] := by
    congr 1
  have hf_ann : annihilatorSubspace f = coordSubspace b {1, 2} := by
    rw [annihilatorSubspace_ιMulti hli, coordSubspace]
    congr 1; ext x; simp only [Set.mem_range, Function.comp_apply, Set.mem_image, Finset.mem_coe,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> [exact ⟨1, Or.inl rfl, rfl⟩; exact ⟨2, Or.inr rfl, rfl⟩]
    · rintro ⟨j, rfl | rfl, rfl⟩ <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
  refine ⟨A, ?_⟩
  rw [← hf_eq]
  refine ⟨isDecomposable_ιMulti_of_linearIndependent hli, fun p hp _ ↦ ?_, fun hf_sd ↦ ?_⟩
  · have hp0 : p = 0 := Fin.ext (by omega)
    subst hp0
    have hinf : annihilatorSubspace f ⊓ A.subspace 0 = coordSubspace b ∅ := by
      rw [hf_ann, show A.subspace 0 = coordSubspace b _ from coordFlag_subspace_eq b α 0,
        coordSubspace_inf]
      congr 1
    rw [hinf, finrank_coordSubspace]; decide
  · have h1 := ((isSchubertDecomposable_iff A f).mp hf_sd).2 ⟨1, by decide⟩
      (α.isBlockEndpoint_last (by decide))
    have hinf : annihilatorSubspace f ⊓ A.subspace ⟨1, by decide⟩ = coordSubspace b {1, 2} := by
      rw [hf_ann,
        show A.subspace ⟨1, by decide⟩ = coordSubspace b _ from
          coordFlag_subspace_eq b α ⟨1, by decide⟩,
        coordSubspace_inf]
      congr 1
    rw [hinf, finrank_coordSubspace] at h1
    revert h1; decide

end CounterexamplesBlockEndpoints

end PartialFlagAndSchubertVariety

end Papers.arxiv_2609_04916
