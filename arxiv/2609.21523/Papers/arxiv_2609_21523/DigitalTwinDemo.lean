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

import Papers.arxiv_2609_21523.ExactFrontier
import Papers.arxiv_2609_21523.SchedulingLPT
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Domain-Decomposed Digital-Twin Demonstration (Section 3.2)

Formalizes the domain-decomposed finite-element / reduced-order digital-twin frontier of Katende
(arXiv:2609.21523v2, Section 3.2, eqs. `eq:digitaltwin` and `eq:weightedrom`):

- Interface/interior state splitting `digitalTwinEquiv` and regional task operators
  `digitalTwinOp rΓ g u` mapping $x = (x_\Gamma, x_1, \dots, x_m) \mapsto (x_\Gamma, x_u)$.
- Exact stacked rank $r_\Gamma + \sum_{u \in C} g_u$, exact common core dimension $r_\Gamma$,
  globally direct quotient innovations (`iSupIndep`), weighted frontier `eq:weightedrom`,
  uniform frontier `eq:digitaltwin`, and the $(m = 64, r_\Gamma = 256, g = 128)$ table.

## Source correspondence

- `main.tex` (arXiv:2609.21523v2): Section 3.2 (L377–409),
  eqs. `eq:digitaltwin` (L391–395) and `eq:weightedrom` (L403–408).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21523

open Module InnerProductSpace

section DigitalTwin

/-- Canonical coordinate equivalence splitting $\mathbb{R}^{r_\Gamma + \sum_u g_u}$ into
shared interface coordinates $\mathbb{R}^{r_\Gamma}$ and regional interior blocks
$\bigoplus_u \mathbb{R}^{g_u}$. -/
def digitalTwinEquiv (m rΓ : ℕ) (g : Fin m → ℕ) :
    Fin rΓ ⊕ (u : Fin m) × Fin (g u) ≃ Fin (rΓ + ∑ u : Fin m, g u) :=
  (Equiv.sumCongr (Equiv.refl (Fin rΓ)) finSigmaFinEquiv).trans finSumFinEquiv

/-- Domain-decomposed digital-twin task operator $T_u x = (x_\Gamma, x_u)$ projecting the joint
interface/interior state $x = (x_\Gamma, x_1, \dots, x_m)$ onto interface coordinates and
subdomain $u$'s interior coordinates. -/
noncomputable def digitalTwinOp {m : ℕ} (rΓ : ℕ) (g : Fin m → ℕ) (u : Fin m) :
    EuclideanSpace ℝ (Fin (rΓ + ∑ v : Fin m, g v)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (rΓ + g u)) where
  toFun x := WithLp.toLp 2 (fun idx : Fin (rΓ + g u) ↦
    match finSumFinEquiv.symm idx with
    | .inl i => x (digitalTwinEquiv m rΓ g (.inl i))
    | .inr j => x (digitalTwinEquiv m rΓ g (.inr ⟨u, j⟩)))
  map_add' x y := by
    ext idx
    simp only [PiLp.add_apply]
    rcases finSumFinEquiv.symm idx with i | j <;> rfl
  map_smul' c x := by
    ext idx
    simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]
    rcases finSumFinEquiv.symm idx with i | j <;> rfl

lemma digitalTwinOp_apply_left {m : ℕ} (rΓ : ℕ) (g : Fin m → ℕ) (u : Fin m)
    (x : EuclideanSpace ℝ (Fin (rΓ + ∑ v : Fin m, g v))) (i : Fin rΓ) :
    digitalTwinOp rΓ g u x (finSumFinEquiv (.inl i)) =
      x (digitalTwinEquiv m rΓ g (.inl i)) := by
  change (match finSumFinEquiv.symm (finSumFinEquiv (.inl i)) with
    | .inl i' => x (digitalTwinEquiv m rΓ g (.inl i'))
    | .inr j => x (digitalTwinEquiv m rΓ g (.inr ⟨u, j⟩))) = _
  simp

lemma digitalTwinOp_apply_right {m : ℕ} (rΓ : ℕ) (g : Fin m → ℕ) (u : Fin m)
    (x : EuclideanSpace ℝ (Fin (rΓ + ∑ v : Fin m, g v))) (j : Fin (g u)) :
    digitalTwinOp rΓ g u x (finSumFinEquiv (.inr j)) =
      x (digitalTwinEquiv m rΓ g (.inr ⟨u, j⟩)) := by
  change (match finSumFinEquiv.symm (finSumFinEquiv (.inr j)) with
    | .inl i => x (digitalTwinEquiv m rΓ g (.inl i))
    | .inr j' => x (digitalTwinEquiv m rΓ g (.inr ⟨u, j'⟩))) = _
  simp

/-- Stacked rank of any nonempty subset of digital-twin regional tasks equals
$r_\Gamma + \sum_{u \in C} g_u$. -/
theorem stackedRank_digitalTwinOp {m : ℕ} (rΓ : ℕ) (g : Fin m → ℕ) {C : Finset (Fin m)}
    (hC : C.Nonempty) :
    stackedRank (digitalTwinOp rΓ g) C = rΓ + ∑ u ∈ C, g u := by
  classical
  let e := digitalTwinEquiv m rΓ g
  let Q : Type := (Fin rΓ → ℝ) × (∀ u : C, Fin (g u.1) → ℝ)
  obtain ⟨u₀, hu₀⟩ := hC
  let proj : StackedCodomain (fun u : Fin m ↦ rΓ + g u) C →ₗ[ℝ] Q :=
    { toFun := fun Y ↦
        (fun i ↦ Y ⟨u₀, hu₀⟩ (finSumFinEquiv (.inl i)),
         fun u j ↦ Y u (finSumFinEquiv (.inr j)))
      map_add' := fun _ _ ↦ Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ funext fun _ ↦ rfl)
      map_smul' := fun _ _ ↦ Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ funext fun _ ↦ rfl) }
  let lift : Q →ₗ[ℝ] EuclideanSpace ℝ (Fin (rΓ + ∑ v : Fin m, g v)) :=
    { toFun := fun q ↦ WithLp.toLp 2 (fun k ↦
        match e.symm k with
        | .inl i => q.1 i
        | .inr ⟨v, j⟩ => if hv : v ∈ C then q.2 ⟨v, hv⟩ j else 0)
      map_add' := fun q₁ q₂ ↦ by
        ext k
        simp only [PiLp.add_apply]
        rcases e.symm k with i | ⟨v, j⟩
        · rfl
        · dsimp only; split_ifs <;> first | rfl | simp
      map_smul' := fun c q ↦ by
        ext k
        simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]
        rcases e.symm k with i | ⟨v, j⟩
        · rfl
        · dsimp only; split_ifs <;> first | rfl | simp }
  have hproj_lift : ∀ q : Q, proj (stackedOp (digitalTwinOp rΓ g) C (lift q)) = q := fun q ↦ by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun u ↦ funext fun j ↦ ?_)
    · dsimp only [proj, lift, LinearMap.coe_mk, AddHom.coe_mk]
      rw [stackedOp_apply, digitalTwinOp_apply_left]
      change (match e.symm (e (.inl i)) with
        | .inl i' => q.1 i'
        | .inr ⟨v, j⟩ => if hv : v ∈ C then q.2 ⟨v, hv⟩ j else 0) = q.1 i
      simp
    · dsimp only [proj, lift, LinearMap.coe_mk, AddHom.coe_mk]
      rw [stackedOp_apply, digitalTwinOp_apply_right]
      change (match e.symm (e (.inr ⟨u.1, j⟩)) with
        | .inl i' => q.1 i'
        | .inr ⟨v, j'⟩ => if hv : v ∈ C then q.2 ⟨v, hv⟩ j' else 0) = q.2 u j
      simp [u.2]
  have hsurj : Function.Surjective
      (proj.comp (LinearMap.range (stackedOp (digitalTwinOp rΓ g) C)).subtype) := by
    intro q
    exact ⟨⟨stackedOp (digitalTwinOp rΓ g) C (lift q), LinearMap.mem_range_self _ _⟩,
      hproj_lift q⟩
  have hinj : Function.Injective
      (proj.comp (LinearMap.range (stackedOp (digitalTwinOp rΓ g) C)).subtype) := by
    intro y₁ y₂ hy
    obtain ⟨x₁, hx₁⟩ := y₁.2
    obtain ⟨x₂, hx₂⟩ := y₂.2
    have hq₁ : ∀ i, x₁ (e (.inl i)) = x₂ (e (.inl i)) := fun i ↦ by
      have hi := congrArg (fun q : Q ↦ q.1 i) hy
      change (proj y₁.1).1 i = (proj y₂.1).1 i at hi
      rw [← hx₁, ← hx₂] at hi
      dsimp only [proj, LinearMap.coe_mk, AddHom.coe_mk] at hi
      rw [stackedOp_apply, stackedOp_apply, digitalTwinOp_apply_left, digitalTwinOp_apply_left]
        at hi
      exact hi
    have hq₂ : ∀ (u : C) j, x₁ (e (.inr ⟨u.1, j⟩)) = x₂ (e (.inr ⟨u.1, j⟩)) := fun u j ↦ by
      have hj := congrArg (fun q : Q ↦ q.2 u j) hy
      change (proj y₁.1).2 u j = (proj y₂.1).2 u j at hj
      rw [← hx₁, ← hx₂] at hj
      dsimp only [proj, LinearMap.coe_mk, AddHom.coe_mk] at hj
      rw [stackedOp_apply, stackedOp_apply, digitalTwinOp_apply_right, digitalTwinOp_apply_right]
        at hj
      exact hj
    apply Subtype.ext
    rw [← hx₁, ← hx₂]
    ext u idx
    simp only [stackedOp_apply]
    rcases hidx : finSumFinEquiv.symm idx with i | j
    · have : idx = finSumFinEquiv (.inl i) := (Equiv.symm_apply_eq finSumFinEquiv).mp hidx
      subst this
      rw [digitalTwinOp_apply_left, digitalTwinOp_apply_left, hq₁ i]
    · have : idx = finSumFinEquiv (.inr j) := (Equiv.symm_apply_eq finSumFinEquiv).mp hidx
      subst this
      rw [digitalTwinOp_apply_right, digitalTwinOp_apply_right, hq₂ u j]
  let eqv := LinearEquiv.ofBijective
    (proj.comp (LinearMap.range (stackedOp (digitalTwinOp rΓ g) C)).subtype) ⟨hinj, hsurj⟩
  rw [stackedRank_def, taskRank_def, eqv.finrank_eq]
  change finrank ℝ Q = rΓ + ∑ u ∈ C, g u
  rw [finrank_prod, finrank_pi, finrank_pi_fintype]
  simp only [finrank_pi, Fintype.card_fin, Finset.sum_coe_sort]

private noncomputable def coordUnitVec {n : ℕ} (k : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single k 1

private lemma mem_rowSpace_digitalTwinOp {m : ℕ} (rΓ : ℕ) (g : Fin m → ℕ) (u : Fin m)
    (x : EuclideanSpace ℝ (Fin (rΓ + ∑ v : Fin m, g v))) :
    x ∈ rowSpace (digitalTwinOp rΓ g u) ↔
      ∀ v : Fin m, v ≠ u → ∀ j : Fin (g v),
        x (digitalTwinEquiv m rΓ g (.inr ⟨v, j⟩)) = 0 := by
  classical
  let e := digitalTwinEquiv m rΓ g
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin (rΓ + ∑ v : Fin m, g v))) :=
    { carrier := { y | ∀ v : Fin m, v ≠ u → ∀ j : Fin (g v), y (e (.inr ⟨v, j⟩)) = 0 }
      zero_mem' := fun _ _ _ ↦ rfl
      add_mem' := fun hx hy v hv j ↦ by simp [hx v hv j, hy v hv j]
      smul_mem' := fun c _ hx v hv j ↦ by simp [hx v hv j] }
  have hker : ∀ y, y ∈ LinearMap.ker (digitalTwinOp rΓ g u) ↔
      (∀ i : Fin rΓ, y (e (.inl i)) = 0) ∧
      (∀ j : Fin (g u), y (e (.inr ⟨u, j⟩)) = 0) := fun y ↦ by
    rw [LinearMap.mem_ker]
    constructor
    · intro hy
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · have h := congrArg (fun z ↦ z (finSumFinEquiv (.inl i))) hy
        rw [digitalTwinOp_apply_left] at h
        simpa [e] using h
      · have h := congrArg (fun z ↦ z (finSumFinEquiv (.inr j))) hy
        rw [digitalTwinOp_apply_right] at h
        simpa [e] using h
    · rintro ⟨hi, hj⟩
      ext idx
      rcases hidx : finSumFinEquiv.symm idx with i | j
      · have : idx = finSumFinEquiv (.inl i) := (Equiv.symm_apply_eq finSumFinEquiv).mp hidx
        subst this
        rw [digitalTwinOp_apply_left]
        simpa [e] using hi i
      · have : idx = finSumFinEquiv (.inr j) := (Equiv.symm_apply_eq finSumFinEquiv).mp hidx
        subst this
        rw [digitalTwinOp_apply_right]
        simpa [e] using hj j
  have hS_orth : Sᗮ = LinearMap.ker (digitalTwinOp rΓ g u) := by
    ext y
    rw [Submodule.mem_orthogonal, hker]
    constructor
    · intro hy
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · have h0 := hy (coordUnitVec (e (.inl i))) fun v _ j' ↦ by
          simp only [coordUnitVec, PiLp.single_apply]
          split_ifs with heq
          · have hinj := e.injective heq
            cases hinj
          · rfl
        have hinn : ⟪coordUnitVec (e (.inl i)), y⟫_ℝ = y (e (.inl i)) := by
          rw [coordUnitVec, EuclideanSpace.inner_single_left]
          simp
        simpa [hinn] using h0
      · have h0 := hy (coordUnitVec (e (.inr ⟨u, j⟩))) fun v hv j' ↦ by
          simp only [coordUnitVec, PiLp.single_apply]
          split_ifs with heq
          · have hinj := e.injective heq
            simp only [Sum.inr.injEq, Sigma.mk.inj_iff] at hinj
            exact absurd hinj.1 hv
          · rfl
        have hinn : ⟪coordUnitVec (e (.inr ⟨u, j⟩)), y⟫_ℝ = y (e (.inr ⟨u, j⟩)) := by
          rw [coordUnitVec, EuclideanSpace.inner_single_left]
          simp
        simpa [hinn] using h0
    · rintro ⟨hi, hj⟩ z hz
      rw [PiLp.inner_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rcases hk : e.symm k with i | ⟨v, j⟩
      · have hke : k = e (.inl i) := (Equiv.symm_apply_eq e).mp hk
        subst hke; simp [hi i]
      · have hke : k = e (.inr ⟨v, j⟩) := (Equiv.symm_apply_eq e).mp hk
        subst hke
        by_cases hvu : v = u
        · subst hvu; simp [hj j]
        · simp [hz v hvu j]
  have hrow : rowSpace (digitalTwinOp rΓ g u) = S := by
    rw [rowSpace_def, ← hS_orth, Submodule.orthogonal_orthogonal]
  rw [hrow]
  rfl

/-- For `m ≥ 2`, the common core of `digitalTwinOp rΓ g` has exact dimension `rΓ`, each quotient
innovation has dimension `g u`, and the quotient innovations are globally direct (`iSupIndep`). -/
theorem digitalTwinOp_core_and_iSupIndep {m : ℕ} (hm : 2 ≤ m) (rΓ : ℕ) (g : Fin m → ℕ) :
    Module.finrank ℝ (commonCore (digitalTwinOp rΓ g)) = rΓ ∧
    (∀ u : Fin m, Module.finrank ℝ (quotientInnovation (digitalTwinOp rΓ g) u) = g u) ∧
    iSupIndep (quotientInnovation (digitalTwinOp rΓ g)) := by
  classical
  let e := digitalTwinEquiv m rΓ g
  let E := EuclideanSpace ℝ (Fin (rΓ + ∑ v : Fin m, g v))
  have hcore_mem : ∀ x : E, x ∈ commonCore (digitalTwinOp rΓ g) ↔
      ∀ v : Fin m, ∀ j : Fin (g v), x (e (.inr ⟨v, j⟩)) = 0 := fun x ↦ by
    dsimp only [E] at x
    rw [commonCore_def, Submodule.mem_iInf]
    simp_rw [mem_rowSpace_digitalTwinOp rΓ g]
    constructor
    · intro h v j
      have hex : ∃ u : Fin m, u ≠ v := by
        by_cases hv : v.1 = 0
        · exact ⟨⟨1, hm⟩, fun heq ↦ by have h1 : (1 : ℕ) = v.1 := congrArg Fin.val heq; omega⟩
        · exact ⟨⟨0, by omega⟩, fun heq ↦ hv (congrArg Fin.val heq).symm⟩
      obtain ⟨u, huv⟩ := hex
      exact h u v huv.symm j
    · intro h u v _ j
      exact h v j
  let coreEquiv : commonCore (digitalTwinOp rΓ g) ≃ₗ[ℝ] (Fin rΓ → ℝ) :=
    { toFun := fun x i ↦ x.1 (e (.inl i))
      invFun := fun f ↦ ⟨WithLp.toLp 2 (fun k ↦ match e.symm k with
          | .inl i => f i
          | .inr _ => 0), by
        rw [hcore_mem]
        intro v j
        change (match e.symm (e (.inr ⟨v, j⟩)) with | .inl i => f i | .inr _ => 0) = 0
        simp⟩
      left_inv := fun x ↦ by
        apply Subtype.ext; ext k
        rcases hk : e.symm k with i | ⟨v, j⟩
        · have hke : k = e (.inl i) := (Equiv.symm_apply_eq e).mp hk
          subst hke; simp
        · have hke : k = e (.inr ⟨v, j⟩) := (Equiv.symm_apply_eq e).mp hk
          subst hke
          have hx := (hcore_mem x.1).mp x.2 v j
          simpa using hx.symm
      right_inv := fun f ↦ by ext i; simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hc : Module.finrank ℝ (commonCore (digitalTwinOp rΓ g)) = rΓ := by
    rw [coreEquiv.finrank_eq, finrank_pi]
    simp
  have hg : ∀ u : Fin m, Module.finrank ℝ (quotientInnovation (digitalTwinOp rΓ g) u) = g u := by
    intro u
    have h2 := stackedRank_eq_finrank_commonCore_add_biSup (digitalTwinOp rΓ g)
      (Finset.singleton_nonempty u)
    have h3 := stackedRank_digitalTwinOp rΓ g (Finset.singleton_nonempty u)
    have hsup_eq : (⨆ v ∈ ({u} : Finset (Fin m)), quotientInnovation (digitalTwinOp rΓ g) v) =
        quotientInnovation (digitalTwinOp rΓ g) u := by
      refine le_antisymm (iSup₂_le fun v hv ↦ ?_) (le_biSup _ (Finset.mem_singleton_self u))
      rw [Finset.mem_singleton.mp hv]
    rw [hsup_eq, hc] at h2
    rw [Finset.sum_singleton] at h3
    omega
  have hind : iSupIndep (quotientInnovation (digitalTwinOp rΓ g)) := by
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s q hq hsum u hu
    have hrep : ∀ v : Fin m, ∃ x : E,
        v ∈ s → x ∈ rowSpace (digitalTwinOp rΓ g v) ∧
          (commonCore (digitalTwinOp rΓ g)).mkQ x = q v := by
      intro v
      by_cases hv : v ∈ s
      · have hqv := hq v hv
        rw [quotientInnovation_def, Submodule.mem_map] at hqv
        obtain ⟨x, hxW, hxq⟩ := hqv
        exact ⟨x, fun _ ↦ ⟨hxW, hxq⟩⟩
      · exact ⟨0, fun h ↦ absurd h hv⟩
    let x : Fin m → E := fun v ↦ (hrep v).choose
    have hxW : ∀ v ∈ s, x v ∈ rowSpace (digitalTwinOp rΓ g v) :=
      fun v hv ↦ ((hrep v).choose_spec hv).1
    have hxq : ∀ v ∈ s, (commonCore (digitalTwinOp rΓ g)).mkQ (x v) = q v :=
      fun v hv ↦ ((hrep v).choose_spec hv).2
    have hsum_core : (∑ v ∈ s, x v) ∈ commonCore (digitalTwinOp rΓ g) := by
      rw [← Submodule.ker_mkQ (commonCore (digitalTwinOp rΓ g)), LinearMap.mem_ker, map_sum]
      calc ∑ v ∈ s, (commonCore (digitalTwinOp rΓ g)).mkQ (x v)
          = ∑ v ∈ s, q v := Finset.sum_congr rfl fun v hv ↦ hxq v hv
        _ = 0 := hsum
    have hxu_core : x u ∈ commonCore (digitalTwinOp rΓ g) := by
      rw [hcore_mem] at hsum_core ⊢
      intro v j
      by_cases hvu : v = u
      · subst v
        have hsum0 := hsum_core u j
        rw [WithLp.ofLp_sum, Finset.sum_apply] at hsum0
        have hsingle : (∑ w ∈ s, x w (e (.inr ⟨u, j⟩))) = x u (e (.inr ⟨u, j⟩)) := by
          refine Finset.sum_eq_single u ?_ ?_
          · intro w hw hwu
            exact (mem_rowSpace_digitalTwinOp rΓ g w (x w)).mp (hxW w hw) u hwu.symm j
          · intro h; exact absurd hu h
        simpa [hsingle] using hsum0
      · exact (mem_rowSpace_digitalTwinOp rΓ g u (x u)).mp (hxW u hu) v hvu j
    rw [← hxq u hu, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact hxu_core
  exact ⟨hc, hg, hind⟩

/-- **Weighted digital-twin frontier (`eq:weightedrom`)**: for `1 ≤ m` and `1 ≤ K`,
$p^*(K) = r_\Gamma + M_K(g)$. -/
theorem digitalTwinOp_exactFrontier {m : ℕ} (hm : 1 ≤ m) (rΓ : ℕ) (g : Fin m → ℕ)
    {K : ℕ} (hK : 1 ≤ K) :
    exactFrontier (digitalTwinOp rΓ g) K = rΓ + makespan g K := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [exactFrontier_eq_sInf_sup_stackedRank _ hK, makespan_def g hK]
  let S₁ : Set ℕ := { d : ℕ | ∃ P : Finpartition (Finset.univ : Finset (Fin m)),
    P.parts.card ≤ K ∧ P.parts.sup (fun C ↦ stackedRank (digitalTwinOp rΓ g) C) = d }
  let S₂ : Set ℕ := { d : ℕ | ∃ P : Finpartition (Finset.univ : Finset (Fin m)),
    P.parts.card ≤ K ∧ P.parts.sup (fun C ↦ ∑ u ∈ C, g u) = d }
  have hP_ind : (Finset.univ : Finset (Fin m)) ≠ ⊥ := Finset.univ_nonempty.ne_empty
  have hS₁_ne : S₁.Nonempty := ⟨_, Finpartition.indiscrete hP_ind, by simp [hK], rfl⟩
  have hS₂_ne : S₂.Nonempty := ⟨_, Finpartition.indiscrete hP_ind, by simp [hK], rfl⟩
  have hsup_eq : ∀ P : Finpartition (Finset.univ : Finset (Fin m)),
      P.parts.sup (fun C ↦ stackedRank (digitalTwinOp rΓ g) C) =
        rΓ + P.parts.sup (fun C ↦ ∑ u ∈ C, g u) := fun P ↦ by
    have hPne : P.parts.Nonempty :=
      ⟨_, (P.exists_mem (Finset.mem_univ (⟨0, hm⟩ : Fin m))).choose_spec.1⟩
    obtain ⟨C₀, hC₀⟩ := hPne
    have hcell : ∀ C ∈ P.parts, stackedRank (digitalTwinOp rΓ g) C = rΓ + ∑ u ∈ C, g u :=
      fun C hC ↦ stackedRank_digitalTwinOp rΓ g (Finset.nonempty_iff_ne_empty.mpr (P.ne_bot hC))
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun C hC ↦ ?_
      rw [hcell C hC]
      exact Nat.add_le_add_left (Finset.le_sup (f := fun D ↦ ∑ u ∈ D, g u) hC) rΓ
    · have hc_le : rΓ ≤ P.parts.sup (fun C ↦ stackedRank (digitalTwinOp rΓ g) C) := by
        have h0 : rΓ ≤ stackedRank (digitalTwinOp rΓ g) C₀ := by
          rw [hcell C₀ hC₀]; exact Nat.le_add_right _ _
        exact h0.trans (Finset.le_sup (f := fun C ↦ stackedRank (digitalTwinOp rΓ g) C) hC₀)
      refine Nat.add_le_of_le_sub' hc_le (Finset.sup_le fun C hC ↦ ?_)
      have h1 := Finset.le_sup (f := fun D ↦ stackedRank (digitalTwinOp rΓ g) D) hC
      rw [hcell C hC] at h1
      omega
  refine le_antisymm ?_ ?_
  · obtain ⟨d, ⟨P, hcard, hsup⟩, hd⟩ :=
      (⟨sInf S₂, Nat.sInf_mem hS₂_ne, rfl⟩ : ∃ d, d ∈ S₂ ∧ sInf S₂ = d)
    have h1 : P.parts.sup (fun C ↦ stackedRank (digitalTwinOp rΓ g) C) = rΓ + d := by
      rw [hsup_eq P, hsup]
    change sInf S₁ ≤ rΓ + sInf S₂
    rw [hd]
    exact h1 ▸ Nat.sInf_le (s := S₁) ⟨P, hcard, rfl⟩
  · refine le_csInf hS₁_ne ?_
    rintro d ⟨P, hcard, rfl⟩
    rw [hsup_eq P]
    exact Nat.add_le_add_left (Nat.sInf_le (s := S₂) ⟨P, hcard, rfl⟩) rΓ

/-- **Uniform digital-twin frontier (`eq:digitaltwin`)**: when all regions have the same
interior dimension `g₀`, $p^*(K) = r_\Gamma + g_0 \lceil m/K \rceil$. -/
theorem digitalTwinOp_exactFrontier_const {m : ℕ} (hm : 1 ≤ m) (rΓ g₀ : ℕ)
    {K : ℕ} (hK : 1 ≤ K) :
    exactFrontier (digitalTwinOp rΓ (fun _ : Fin m ↦ g₀)) K =
      rΓ + g₀ * Nat.ceil ((m : ℝ) / K) := by
  have hne : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [digitalTwinOp_exactFrontier hm rΓ (fun _ ↦ g₀) hK,
    @makespan_const (Fin m) _ _ hne g₀ K hK, Fintype.card_fin]

/-- Numerical benchmark verification for Section 3.2 (`m = 64`, `r_Γ = 256`, `g = 128`):
`p_0^* = 8448`, `p_3^* = 1280`, `p_6^* = 384`. -/
theorem digitalTwinOp_benchmark_table :
    let T := digitalTwinOp 256 (fun _ : Fin 64 ↦ 128)
    bitExactFrontier T 0 = 8448 ∧
    bitExactFrontier T 3 = 1280 ∧
    bitExactFrontier T 6 = 384 := by
  dsimp only
  have hb0 : bitExactFrontier (digitalTwinOp 256 (fun _ : Fin 64 ↦ 128)) 0 =
      256 + 128 * Nat.ceil ((64 : ℝ) / 1) := by
    rw [bitExactFrontier_def]
    simpa using digitalTwinOp_exactFrontier_const (by decide : 1 ≤ 64) 256 128 (by decide : 1 ≤ 1)
  have hb3 : bitExactFrontier (digitalTwinOp 256 (fun _ : Fin 64 ↦ 128)) 3 =
      256 + 128 * Nat.ceil ((64 : ℝ) / 8) := by
    rw [bitExactFrontier_def]
    simpa using digitalTwinOp_exactFrontier_const (by decide : 1 ≤ 64) 256 128 (by decide : 1 ≤ 8)
  have hb6 : bitExactFrontier (digitalTwinOp 256 (fun _ : Fin 64 ↦ 128)) 6 =
      256 + 128 * Nat.ceil ((64 : ℝ) / 64) := by
    rw [bitExactFrontier_def]
    simpa using digitalTwinOp_exactFrontier_const (by decide : 1 ≤ 64) 256 128 (by decide : 1 ≤ 64)
  have hc0 : Nat.ceil ((64 : ℝ) / 1) = 64 := by norm_num
  have hc3 : Nat.ceil ((64 : ℝ) / 8) = 8 := by norm_num
  have hc6 : Nat.ceil ((64 : ℝ) / 64) = 1 := by norm_num
  rw [hb0, hc0, hb3, hc3, hb6, hc6]
  decide

end DigitalTwin

end Papers.arxiv_2609_21523
