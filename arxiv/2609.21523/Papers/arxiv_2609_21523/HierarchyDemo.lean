module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Katende, "What Must Survive? Exact
   Task-Information--State Frontiers Under Partial Task Revelation", arXiv:2609.21523 (v2),
   https://arxiv.org/abs/2609.21523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21523.Defs
public import Mathlib.Order.SupIndep

import Papers.arxiv_2609_21523.HierarchyFrontier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Hierarchical Multi-Task Realization and Numerical Table (Section 3.3)

Formalizes the concrete Euclidean realization `hierarchyOp` of the two-level hierarchical
task family $W_{j,\ell} = W_0 \oplus G_j \oplus V_{j,\ell}$ of Katende (arXiv:2609.21523v2,
Section 3.3), proves its closed-form and no-advice frontiers (`hierarchyOp_exactFrontier`,
`hierarchyOp_exactFrontier_total`), and verifies the $(q = 8, L = 16, c = 64, h = 256, g = 8)$
numerical table (`hierarchyOp_benchmark_table`).

## Source correspondence

- `main.tex` (arXiv:2609.21523v2): Section 3.3 (L415–465),
  eq. `eq:hierarchy` (L416–423) and numerical table (L450–464).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21523

open Module InnerProductSpace

section HierarchyDemo

/-- Canonical coordinate equivalence splitting $\mathbb{R}^{c + q h + q L g}$ into universal,
family-level, and task-specific orthogonal coordinate blocks. -/
def hierarchyEquiv (c q L h g : ℕ) :
    Fin c ⊕ (Fin q × Fin h) ⊕ (Fin q × Fin L × Fin g) ≃ Fin (c + q * h + q * L * g) :=
  (Equiv.sumCongr (Equiv.refl (Fin c))
    (Equiv.sumCongr finProdFinEquiv
      (((Equiv.refl (Fin q)).prodCongr finProdFinEquiv).trans finProdFinEquiv))).trans
    ((Equiv.sumAssoc (Fin c) (Fin (q * h)) (Fin (q * (L * g)))).symm.trans
      (((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin (q * (L * g))))).trans
        finSumFinEquiv).trans (finCongr (by rw [Nat.mul_assoc]))))

/-- Concrete Euclidean realization of the two-level hierarchical task family on
$\mathbb{R}^{c + q h + q L g}$, retaining coordinates $W_0 \oplus G_j \oplus V_{j,\ell}$. -/
noncomputable def hierarchyOp (c q L h g : ℕ) (u : Fin q × Fin L) :
    EuclideanSpace ℝ (Fin (c + q * h + q * L * g)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (c + h + g)) where
  toFun x := WithLp.toLp 2 (fun idx : Fin (c + h + g) ↦
    match finSumFinEquiv.symm idx with
    | .inl idx0 =>
      match finSumFinEquiv.symm idx0 with
      | .inl i => x (hierarchyEquiv c q L h g (.inl i))
      | .inr j => x (hierarchyEquiv c q L h g (.inr (.inl (u.1, j))))
    | .inr k => x (hierarchyEquiv c q L h g (.inr (.inr (u.1, u.2, k)))))
  map_add' x y := by
    ext idx
    simp only [PiLp.add_apply]
    rcases finSumFinEquiv.symm idx with idx0 | k
    · dsimp only
      rcases finSumFinEquiv.symm idx0 with i | j <;> dsimp only
    · dsimp only
  map_smul' α x := by
    ext idx
    simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]
    rcases finSumFinEquiv.symm idx with idx0 | k
    · dsimp only
      rcases finSumFinEquiv.symm idx0 with i | j <;> dsimp only
    · dsimp only

private lemma hierarchyOp_apply_W0 (c q L h g : ℕ) (u : Fin q × Fin L)
    (x : EuclideanSpace ℝ (Fin (c + q * h + q * L * g))) (i : Fin c) :
    hierarchyOp c q L h g u x (finSumFinEquiv (.inl (finSumFinEquiv (.inl i)))) =
      x (hierarchyEquiv c q L h g (.inl i)) := by
  change (match finSumFinEquiv.symm (finSumFinEquiv (.inl (finSumFinEquiv (.inl i)))) with
    | .inl idx0 => match finSumFinEquiv.symm idx0 with
      | .inl i' => x (hierarchyEquiv c q L h g (.inl i'))
      | .inr j => x (hierarchyEquiv c q L h g (.inr (.inl (u.1, j))))
    | .inr k => x (hierarchyEquiv c q L h g (.inr (.inr (u.1, u.2, k))))) = _
  simp

private lemma hierarchyOp_apply_G (c q L h g : ℕ) (u : Fin q × Fin L)
    (x : EuclideanSpace ℝ (Fin (c + q * h + q * L * g))) (j : Fin h) :
    hierarchyOp c q L h g u x (finSumFinEquiv (.inl (finSumFinEquiv (.inr j)))) =
      x (hierarchyEquiv c q L h g (.inr (.inl (u.1, j)))) := by
  change (match finSumFinEquiv.symm (finSumFinEquiv (.inl (finSumFinEquiv (.inr j)))) with
    | .inl idx0 => match finSumFinEquiv.symm idx0 with
      | .inl i => x (hierarchyEquiv c q L h g (.inl i))
      | .inr j' => x (hierarchyEquiv c q L h g (.inr (.inl (u.1, j'))))
    | .inr k => x (hierarchyEquiv c q L h g (.inr (.inr (u.1, u.2, k))))) = _
  simp

private lemma hierarchyOp_apply_V (c q L h g : ℕ) (u : Fin q × Fin L)
    (x : EuclideanSpace ℝ (Fin (c + q * h + q * L * g))) (k : Fin g) :
    hierarchyOp c q L h g u x (finSumFinEquiv (.inr k)) =
      x (hierarchyEquiv c q L h g (.inr (.inr (u.1, u.2, k)))) := by
  change (match finSumFinEquiv.symm (finSumFinEquiv (.inr k)) with
    | .inl idx0 => match finSumFinEquiv.symm idx0 with
      | .inl i => x (hierarchyEquiv c q L h g (.inl i))
      | .inr j => x (hierarchyEquiv c q L h g (.inr (.inl (u.1, j))))
    | .inr k' => x (hierarchyEquiv c q L h g (.inr (.inr (u.1, u.2, k')))) ) = _
  simp

private noncomputable def coordUnitVecH {n : ℕ} (k : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single k 1

private def hierSub {c q L h g : ℕ}
    (P : Fin c ⊕ (Fin q × Fin h) ⊕ (Fin q × Fin L × Fin g) → Prop) :
    Submodule ℝ (EuclideanSpace ℝ (Fin (c + q * h + q * L * g))) where
  carrier := { x | ∀ z, ¬ P z → x (hierarchyEquiv c q L h g z) = 0 }
  zero_mem' _ _ := rfl
  add_mem' hx hy z hz := by simp [hx z hz, hy z hz]
  smul_mem' _ _ hx z hz := by simp [hx z hz]

private theorem hierarchyOp_decomp (c q L h g : ℕ) :
    let E := EuclideanSpace ℝ (Fin (c + q * h + q * L * g))
    let W0 : Submodule ℝ E := hierSub (fun z ↦ match z with | .inl _ => True | _ => False)
    let G : Fin q → Submodule ℝ E := fun j ↦
      hierSub (fun z ↦ match z with | .inr (.inl (j', _)) => j' = j | _ => False)
    let V : Fin q × Fin L → Submodule ℝ E := fun u ↦
      hierSub (fun z ↦ match z with | .inr (.inr (j', ℓ', _)) => (j', ℓ') = u | _ => False)
    (∀ j ℓ, rowSpace (hierarchyOp c q L h g (j, ℓ)) = W0 ⊔ G j ⊔ V (j, ℓ)) ∧
    iSupIndep (fun s : Option (Fin q ⊕ (Fin q × Fin L)) ↦
      match s with | none => W0 | some (.inl j) => G j | some (.inr u) => V u) ∧
    Module.finrank ℝ W0 = c ∧
    (∀ j : Fin q, Module.finrank ℝ (G j) = h) ∧
    (∀ u : Fin q × Fin L, Module.finrank ℝ (V u) = g) := by
  classical
  intro E W0 G V
  let e := hierarchyEquiv c q L h g
  have hrow : ∀ j ℓ, rowSpace (hierarchyOp c q L h g (j, ℓ)) = W0 ⊔ G j ⊔ V (j, ℓ) := fun j ℓ ↦ by
    let P_u : Fin c ⊕ (Fin q × Fin h) ⊕ (Fin q × Fin L × Fin g) → Prop := fun z ↦
      match z with
      | .inl _ => True
      | .inr (.inl (j', _)) => j' = j
      | .inr (.inr (j', ℓ', _)) => (j', ℓ') = (j, ℓ)
    let S_u := hierSub P_u
    have hker : ∀ x : E, x ∈ LinearMap.ker (hierarchyOp c q L h g (j, ℓ)) ↔
        x ∈ hierSub (fun z ↦ ¬ P_u z) := fun x ↦ by
      rw [LinearMap.mem_ker]
      change _ ↔ ∀ z, ¬ ¬ P_u z → x (e z) = 0
      simp only [not_not]
      constructor
      · intro hx z hz
        rcases z with i | ⟨j', a⟩ | ⟨j', ℓ', k⟩
        · have h0 := congrArg (fun y ↦ y (finSumFinEquiv (.inl (finSumFinEquiv (.inl i))))) hx
          rw [hierarchyOp_apply_W0] at h0
          simpa [e] using h0
        · change j' = j at hz; subst hz
          have h0 := congrArg (fun y ↦ y (finSumFinEquiv (.inl (finSumFinEquiv (.inr a))))) hx
          rw [hierarchyOp_apply_G] at h0
          simpa [e] using h0
        · change (j', ℓ') = (j, ℓ) at hz; cases hz
          have h0 := congrArg (fun y ↦ y (finSumFinEquiv (.inr k))) hx
          rw [hierarchyOp_apply_V] at h0
          simpa [e] using h0
      · intro hx
        ext idx
        rcases hidx : finSumFinEquiv.symm idx with idx0 | k
        · have h1 : idx = finSumFinEquiv (.inl idx0) :=
            (Equiv.symm_apply_eq finSumFinEquiv).mp hidx
          subst h1
          rcases hidx0 : finSumFinEquiv.symm idx0 with i | a
          · have h2 : idx0 = finSumFinEquiv (.inl i) :=
              (Equiv.symm_apply_eq finSumFinEquiv).mp hidx0
            subst h2
            rw [hierarchyOp_apply_W0]
            simpa [e] using hx (.inl i) trivial
          · have h2 : idx0 = finSumFinEquiv (.inr a) :=
              (Equiv.symm_apply_eq finSumFinEquiv).mp hidx0
            subst h2
            rw [hierarchyOp_apply_G]
            simpa [e] using hx (.inr (.inl (j, a))) rfl
        · have h1 : idx = finSumFinEquiv (.inr k) :=
            (Equiv.symm_apply_eq finSumFinEquiv).mp hidx
          subst h1
          rw [hierarchyOp_apply_V]
          simpa [e] using hx (.inr (.inr (j, ℓ, k))) rfl
    have horth : S_uᗮ = LinearMap.ker (hierarchyOp c q L h g (j, ℓ)) := by
      ext x
      rw [Submodule.mem_orthogonal, hker]
      change (∀ u ∈ S_u, ⟪u, x⟫_ℝ = 0) ↔ ∀ z, ¬ ¬ P_u z → x (e z) = 0
      simp only [not_not]
      constructor
      · intro hx z hz
        have h0 := hx (coordUnitVecH (e z)) fun z' hz' ↦ by
          simp only [coordUnitVecH, PiLp.single_apply]
          split_ifs with heq
          · have hzinj := e.injective heq
            subst hzinj; exact absurd hz hz'
          · rfl
        have hinn : ⟪coordUnitVecH (e z), x⟫_ℝ = x (e z) := by
          rw [coordUnitVecH, EuclideanSpace.inner_single_left]
          simp
        simpa [hinn] using h0
      · intro hx y hy
        rw [PiLp.inner_apply]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hk : k = e (e.symm k) := (e.apply_symm_apply k).symm
        rw [hk]
        by_cases hp : P_u (e.symm k)
        · have hxk := hx (e.symm k) hp
          change ⟪y.ofLp (e (e.symm k)), x.ofLp (e (e.symm k))⟫_ℝ = 0
          have hxk' : x.ofLp (e (e.symm k)) = 0 := hxk
          rw [hxk', inner_zero_right]
        · have hyk := hy (e.symm k) hp
          change ⟪y.ofLp (e (e.symm k)), x.ofLp (e (e.symm k))⟫_ℝ = 0
          have hyk' : y.ofLp (e (e.symm k)) = 0 := hyk
          rw [hyk', inner_zero_left]
    have hrow_Su : rowSpace (hierarchyOp c q L h g (j, ℓ)) = S_u := by
      rw [rowSpace_def, ← horth, Submodule.orthogonal_orthogonal]
    rw [hrow_Su]
    refine le_antisymm ?_ ?_
    · intro x hx
      let x0 : E := WithLp.toLp 2 (fun k ↦ match e.symm k with
        | .inl i => x (e (.inl i))
        | _ => 0)
      let xG : E := WithLp.toLp 2 (fun k ↦ match e.symm k with
        | .inr (.inl (j', a)) => if j' = j then x (e (.inr (.inl (j', a)))) else 0
        | _ => 0)
      let xV : E := WithLp.toLp 2 (fun k ↦ match e.symm k with
        | .inr (.inr (j', ℓ', b)) =>
          if (j', ℓ') = (j, ℓ) then x (e (.inr (.inr (j', ℓ', b)))) else 0
        | _ => 0)
      have hx0 : x0 ∈ W0 := fun z hz ↦ by
        rcases z with i | ⟨j', a⟩ | ⟨j', ℓ', b⟩
        · exact absurd trivial hz
        · simp [x0, e]
        · simp [x0, e]
      have hxG : xG ∈ G j := fun z hz ↦ by
        rcases z with i | ⟨j', a⟩ | ⟨j', ℓ', b⟩
        · simp [xG, e]
        · simp [xG, e, hz]
        · simp [xG, e]
      have hxV : xV ∈ V (j, ℓ) := fun z hz ↦ by
        rcases z with i | ⟨j', a⟩ | ⟨j', ℓ', b⟩
        · simp [xV, e]
        · simp [xV, e]
        · simp [xV, e, hz]
      have hsum : x = x0 + xG + xV := by
        ext k
        dsimp only [E]
        rcases hzk : e.symm k with i | ⟨j', a⟩ | ⟨j', ℓ', b⟩
        · have : k = e (.inl i) := (Equiv.symm_apply_eq e).mp hzk
          subst this; simp [x0, xG, xV, e]
        · have : k = e (.inr (.inl (j', a))) := (Equiv.symm_apply_eq e).mp hzk
          subst this
          by_cases hjj : j' = j
          · subst hjj; simp [x0, xG, xV, e]
          · have hx_zero : x (e (.inr (.inl (j', a)))) = 0 := hx _ hjj
            simp [x0, xG, xV, e, hjj, hx_zero]
        · have : k = e (.inr (.inr (j', ℓ', b))) := (Equiv.symm_apply_eq e).mp hzk
          subst this
          by_cases huu : (j', ℓ') = (j, ℓ)
          · cases huu; simp [x0, xG, xV, e]
          · have hx_zero : x (e (.inr (.inr (j', ℓ', b)))) = 0 := hx _ huu
            simp [x0, xG, xV, e, hx_zero]
      rw [hsum]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.mem_sup_left hx0))
        (Submodule.mem_sup_left (Submodule.mem_sup_right hxG))) (Submodule.mem_sup_right hxV)
    · refine sup_le (sup_le ?_ ?_) ?_
      · intro x hx z hz
        rcases z with i | ⟨j', a⟩ | ⟨j', ℓ', b⟩
        · exact absurd trivial hz
        · exact hx (.inr (.inl (j', a))) (by simp)
        · exact hx (.inr (.inr (j', ℓ', b))) (by simp)
      · intro x hx z hz
        rcases z with i | ⟨j', a⟩ | ⟨j', ℓ', b⟩
        · exact hx (.inl i) (by simp)
        · exact hx (.inr (.inl (j', a))) hz
        · exact hx (.inr (.inr (j', ℓ', b))) (by simp)
      · intro x hx z hz
        rcases z with i | ⟨j', a⟩ | ⟨j', ℓ', b⟩
        · exact hx (.inl i) (by simp)
        · exact hx (.inr (.inl (j', a))) (by simp)
        · exact hx (.inr (.inr (j', ℓ', b))) hz
  let owner : Fin c ⊕ (Fin q × Fin h) ⊕ (Fin q × Fin L × Fin g) →
      Option (Fin q ⊕ (Fin q × Fin L))
    | .inl _ => none
    | .inr (.inl (j, _)) => some (.inl j)
    | .inr (.inr (j, ℓ, _)) => some (.inr (j, ℓ))
  have hmem_zero : ∀ (s : Option (Fin q ⊕ (Fin q × Fin L))) (x : E),
      x ∈ (match s with | none => W0 | some (.inl j) => G j | some (.inr u) => V u) →
      ∀ z, owner z ≠ s → x (e z) = 0 := by
    intro s x hx z hne
    rcases s with _ | (j | ⟨j, ℓ⟩) <;> rcases z with i | ⟨j', a⟩ | ⟨j', ℓ', b⟩
    · exact absurd rfl hne
    · exact hx (.inr (.inl (j', a))) (by simp)
    · exact hx (.inr (.inr (j', ℓ', b))) (by simp)
    · exact hx (.inl i) (by simp)
    · exact hx (.inr (.inl (j', a))) fun heq ↦ hne (by simp [owner, heq])
    · exact hx (.inr (.inr (j', ℓ', b))) (by simp)
    · exact hx (.inl i) (by simp)
    · exact hx (.inr (.inl (j', a))) (by simp)
    · exact hx (.inr (.inr (j', ℓ', b))) fun heq ↦ hne (by simp [owner, heq])
  have hind : iSupIndep (fun s : Option (Fin q ⊕ (Fin q × Fin L)) ↦
      match s with | none => W0 | some (.inl j) => G j | some (.inr u) => V u) := by
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro S v hv hsum s hs
    ext k
    have hk : k = e (e.symm k) := (e.apply_symm_apply k).symm
    rw [hk]
    by_cases hown : owner (e.symm k) = s
    · have hsum_k : (∑ s' ∈ S, v s') (e (e.symm k)) = 0 := by rw [hsum]; rfl
      rw [WithLp.ofLp_sum, Finset.sum_apply] at hsum_k
      have hsingle : (∑ s' ∈ S, v s' (e (e.symm k))) = v s (e (e.symm k)) := by
        rw [Finset.sum_eq_single s]
        · intro s' hs' hne
          exact hmem_zero s' (v s') (hv s' hs') (e.symm k) (hown ▸ hne.symm)
        · intro h; exact absurd hs h
      rw [hsingle] at hsum_k
      exact hsum_k
    · exact hmem_zero s (v s) (hv s hs) (e.symm k) hown
  let eW0 : W0 ≃ₗ[ℝ] (Fin c → ℝ) :=
    { toFun := fun x i ↦ x.1 (e (.inl i))
      invFun := fun f ↦ ⟨WithLp.toLp 2 (fun k ↦ match e.symm k with
          | .inl i => f i | _ => 0), fun z hz ↦ by
        rcases z with i | ⟨j, a⟩ | ⟨j, ℓ, b⟩
        · exact absurd trivial hz
        · simp [e]
        · simp [e]⟩
      left_inv := fun x ↦ by
        apply Subtype.ext; ext k
        rcases hz : e.symm k with i | ⟨j, a⟩ | ⟨j, ℓ, b⟩
        · have : k = e (.inl i) := (Equiv.symm_apply_eq e).mp hz
          subst this; simp
        · have : k = e (.inr (.inl (j, a))) := (Equiv.symm_apply_eq e).mp hz
          subst this
          have h0 := x.2 (.inr (.inl (j, a))) (by simp)
          simpa using h0.symm
        · have : k = e (.inr (.inr (j, ℓ, b))) := (Equiv.symm_apply_eq e).mp hz
          subst this
          have h0 := x.2 (.inr (.inr (j, ℓ, b))) (by simp)
          simpa using h0.symm
      right_inv := fun f ↦ by ext i; simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let eG : ∀ j : Fin q, G j ≃ₗ[ℝ] (Fin h → ℝ) := fun j ↦
    { toFun := fun x a ↦ x.1 (e (.inr (.inl (j, a))))
      invFun := fun f ↦ ⟨WithLp.toLp 2 (fun k ↦ match e.symm k with
          | .inr (.inl (j', a)) => if j' = j then f a else 0 | _ => 0), fun z hz ↦ by
        rcases z with i | ⟨j', a⟩ | ⟨j', ℓ, b⟩
        · simp [e]
        · simp [e, hz]
        · simp [e]⟩
      left_inv := fun x ↦ by
        apply Subtype.ext; ext k
        rcases hz : e.symm k with i | ⟨j', a⟩ | ⟨j', ℓ, b⟩
        · have : k = e (.inl i) := (Equiv.symm_apply_eq e).mp hz
          subst this
          have h0 := x.2 (.inl i) (by simp)
          simpa using h0.symm
        · have : k = e (.inr (.inl (j', a))) := (Equiv.symm_apply_eq e).mp hz
          subst this
          by_cases hjj : j' = j
          · subst hjj; simp
          · have h0 := x.2 (.inr (.inl (j', a))) hjj
            simpa [hjj] using h0.symm
        · have : k = e (.inr (.inr (j', ℓ, b))) := (Equiv.symm_apply_eq e).mp hz
          subst this
          have h0 := x.2 (.inr (.inr (j', ℓ, b))) (by simp)
          simpa using h0.symm
      right_inv := fun f ↦ by ext a; simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let eV : ∀ u : Fin q × Fin L, V u ≃ₗ[ℝ] (Fin g → ℝ) := fun u ↦
    { toFun := fun x b ↦ x.1 (e (.inr (.inr (u.1, u.2, b))))
      invFun := fun f ↦ ⟨WithLp.toLp 2 (fun k ↦ match e.symm k with
          | .inr (.inr (j', ℓ', b)) => if (j', ℓ') = u then f b else 0 | _ => 0), fun z hz ↦ by
        rcases z with i | ⟨j', a⟩ | ⟨j', ℓ', b⟩
        · simp [e]
        · simp [e]
        · simp [e, hz]⟩
      left_inv := fun x ↦ by
        apply Subtype.ext; ext k
        rcases hz : e.symm k with i | ⟨j', a⟩ | ⟨j', ℓ', b⟩
        · have : k = e (.inl i) := (Equiv.symm_apply_eq e).mp hz
          subst this
          have h0 := x.2 (.inl i) (by simp)
          simpa using h0.symm
        · have : k = e (.inr (.inl (j', a))) := (Equiv.symm_apply_eq e).mp hz
          subst this
          have h0 := x.2 (.inr (.inl (j', a))) (by simp)
          simpa using h0.symm
        · have : k = e (.inr (.inr (j', ℓ', b))) := (Equiv.symm_apply_eq e).mp hz
          subst this
          by_cases huu : (j', ℓ') = u
          · obtain ⟨hj', hℓ'⟩ := Prod.ext_iff.mp huu
            subst hj'; subst hℓ'
            simp [e]
          · have h0 := x.2 (.inr (.inr (j', ℓ', b))) huu
            simpa [huu] using h0.symm
      right_inv := fun f ↦ by ext b; simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨hrow, hind, ?_, ?_, ?_⟩
  · rw [eW0.finrank_eq, finrank_pi]; simp
  · intro j; rw [(eG j).finrank_eq, finrank_pi]; simp
  · intro u; rw [(eV u).finrank_eq, finrank_pi]; simp

/-- Closed-form two-level frontier for the concrete realization `hierarchyOp` when `q ≤ K ≤ q * L`
and `g * L ≤ h`. -/
theorem hierarchyOp_exactFrontier {c q L h g K : ℕ} (hq : 1 ≤ q) (hL : 1 ≤ L)
    (hge : g * L ≤ h) (hKq : q ≤ K) (hKqL : K ≤ q * L) :
    let k_K := min L (K / q)
    exactFrontier (hierarchyOp c q L h g) K = c + h + g * Nat.ceil ((L : ℝ) / k_K) := by
  obtain ⟨hrow, hind, hc, hh, hg⟩ := hierarchyOp_decomp c q L h g
  exact exactFrontier_hierarchy hq hL (hierarchyOp c q L h g) _ _ _ hrow hind hc hh hg hge hKq hKqL

/-- Joint no-advice frontier (`K = 1`) for `hierarchyOp`. -/
theorem hierarchyOp_exactFrontier_total {c q L h g : ℕ} (hq : 1 ≤ q) (hL : 1 ≤ L) :
    exactFrontier (hierarchyOp c q L h g) 1 = c + q * h + (q * L) * g := by
  obtain ⟨hrow, hind, hc, hh, hg⟩ := hierarchyOp_decomp c q L h g
  exact exactFrontier_hierarchy_total hq hL (hierarchyOp c q L h g) _ _ _ hrow hind hc hh hg

/-- Numerical benchmark verification for Section 3.3 (`q = 8`, `L = 16`, `c = 64`, `h = 256`,
`g = 8`): `p_0^* = 3136`, `p_3^* = 448`, `p_4^* = 384`, `p_5^* = 352`, `p_6^* = 336`,
`p_7^* = 328`. -/
theorem hierarchyOp_benchmark_table :
    let T := hierarchyOp 64 8 16 256 8
    bitExactFrontier T 0 = 3136 ∧
    bitExactFrontier T 3 = 448 ∧
    bitExactFrontier T 4 = 384 ∧
    bitExactFrontier T 5 = 352 ∧
    bitExactFrontier T 6 = 336 ∧
    bitExactFrontier T 7 = 328 := by
  dsimp only
  have hb0 : bitExactFrontier (hierarchyOp 64 8 16 256 8) 0 = 64 + 8 * 256 + (8 * 16) * 8 := by
    rw [bitExactFrontier_def, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    simpa using hierarchyOp_exactFrontier_total (c := 64) (q := 8) (L := 16) (h := 256) (g := 8)
      (by decide) (by decide)
  have hb3 : bitExactFrontier (hierarchyOp 64 8 16 256 8) 3 =
      64 + 256 + 8 * Nat.ceil ((16 : ℝ) / (min 16 (8 / 8) : ℕ)) := by
    rw [bitExactFrontier_def, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    simpa using hierarchyOp_exactFrontier (c := 64) (q := 8) (L := 16) (h := 256) (g := 8)
      (K := 8) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hb4 : bitExactFrontier (hierarchyOp 64 8 16 256 8) 4 =
      64 + 256 + 8 * Nat.ceil ((16 : ℝ) / (min 16 (16 / 8) : ℕ)) := by
    rw [bitExactFrontier_def, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    simpa using hierarchyOp_exactFrontier (c := 64) (q := 8) (L := 16) (h := 256) (g := 8)
      (K := 16) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hb5 : bitExactFrontier (hierarchyOp 64 8 16 256 8) 5 =
      64 + 256 + 8 * Nat.ceil ((16 : ℝ) / (min 16 (32 / 8) : ℕ)) := by
    rw [bitExactFrontier_def, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    simpa using hierarchyOp_exactFrontier (c := 64) (q := 8) (L := 16) (h := 256) (g := 8)
      (K := 32) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hb6 : bitExactFrontier (hierarchyOp 64 8 16 256 8) 6 =
      64 + 256 + 8 * Nat.ceil ((16 : ℝ) / (min 16 (64 / 8) : ℕ)) := by
    rw [bitExactFrontier_def, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    simpa using hierarchyOp_exactFrontier (c := 64) (q := 8) (L := 16) (h := 256) (g := 8)
      (K := 64) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hb7 : bitExactFrontier (hierarchyOp 64 8 16 256 8) 7 =
      64 + 256 + 8 * Nat.ceil ((16 : ℝ) / (min 16 (128 / 8) : ℕ)) := by
    rw [bitExactFrontier_def, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    simpa using hierarchyOp_exactFrontier (c := 64) (q := 8) (L := 16) (h := 256) (g := 8)
      (K := 128) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hc3 : Nat.ceil ((16 : ℝ) / (min 16 (8 / 8) : ℕ)) = 16 := by norm_num
  have hc4 : Nat.ceil ((16 : ℝ) / (min 16 (16 / 8) : ℕ)) = 8 := by norm_num
  have hc5 : Nat.ceil ((16 : ℝ) / (min 16 (32 / 8) : ℕ)) = 4 := by norm_num
  have hc6 : Nat.ceil ((16 : ℝ) / (min 16 (64 / 8) : ℕ)) = 2 := by norm_num
  have hc7 : Nat.ceil ((16 : ℝ) / (min 16 (128 / 8) : ℕ)) = 1 := by norm_num
  rw [hb0, hb3, hc3, hb4, hc4, hb5, hc5, hb6, hc6, hb7, hc7]
  decide

end HierarchyDemo

end Papers.arxiv_2609_21523
