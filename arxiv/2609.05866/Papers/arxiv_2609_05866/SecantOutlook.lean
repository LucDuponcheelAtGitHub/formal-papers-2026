module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Hoa Dinh, "Demailly's Conjecture in
   Quantum Language and Its Solution", arXiv:2609.05866 (v2), https://arxiv.org/abs/2609.05866.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_05866.FockSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive

import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Section 4: Outlook — The Opposite Support Transition for Powers of Forms

This module formalizes Section 4 (*Outlook: the opposite support transition for powers of forms*) of
Trung Hoa Dinh, *Demailly's Conjecture in Quantum Language and Its Solution* (`arXiv:2609.05866v2`),
under standard Lean axioms:

1. **Terracini secant synthesis and positive constraint operator**: for a finite family
   `G : ι → S_d` of degree-`d` homogeneous forms and `k ≥ 1`, the block multiplication maps
   `terraciniBlock` (`H ↦ H * G_i^(k-1)`), the direct-sum synthesis operator `terraciniSynthesis`
   (`Φ_G : S_d^ι →ₗ[ℂ] S_{kd}`), and the positive constraint operator `terraciniConstraintOp`
   (`K_G = Φ_G Φ_G* = ∑_i (· G_i^(k-1))(· G_i^(k-1))* ≥ 0`).
2. **Support–kernel duality and endpoint nondefectivity**: the exact kernel identity
   `ker K_G = (∑_i G_i^(k-1) S_d)^⊥` (`ker_terraciniConstraintOp_eq_orthogonal_iSup`) and the
   nondefectivity equivalence `Ran Φ_G = S_{kd} ↔ ker K_G = 0`
   (`endpointNondefective_iff_ker_eq_bot`).
3. **Cubic phase-cycling polarization**: the fourth-root-of-unity polarization identity
   `cubic_phase_cycling` (`eq:phasecycling`) extracting `(3 choose r) P^(3-r) Q^r` over any
   commutative `ℂ`-algebra `A`, together with its degree-`3d` homogeneous specialization.
4. **Intended-domain nondefectivity and defectivity witnesses**: concrete binary-form checks at
   `n = 1, k = 2, d = 1` exhibiting both `ker K_G = ⊥` (`G = (y_0, y_1)`) and a nontrivial dark
   polynomial `y_1^2 ∈ ker K_G` (`G = (y_0)`).
-/

public section

namespace Papers.arxiv_2609_05866

open MvPolynomial
open scoped InnerProductSpace

/-! ### 1. Finite-Dimensionality of `FischerHomogeneous` and `TerraciniDomain` -/

/-- Each homogeneous Fischer sector `FischerHomogeneous n d` is finite-dimensional over `ℂ`. -/
noncomputable scoped instance instModuleFiniteFischerHomogeneous (n d : ℕ) :
    Module.Finite ℂ (FischerHomogeneous n d) :=
  Module.Finite.equiv (fischerBargmannUnitary n d).toLinearEquiv.symm

/-- Direct-sum Hilbert space `S_d^ι = ⊕_{i ∈ ι} S_d` carrying the `ℓ²` inner product. -/
abbrev TerraciniDomain (n d : ℕ) (ι : Type*) : Type _ :=
  PiLp 2 (fun _ : ι ↦ FischerHomogeneous n d)

/-- `TerraciniDomain n d ι` is finite-dimensional over `ℂ` for any finite index type `ι`. -/
noncomputable scoped instance instModuleFiniteTerraciniDomain (n d : ℕ) {ι : Type*}
    [Finite ι] : Module.Finite ℂ (TerraciniDomain n d ι) :=
  Module.Finite.equiv (WithLp.linearEquiv 2 ℂ (ι → FischerHomogeneous n d)).symm

/-- Dimension of the degree-`d` Fischer sector: `dim S_d = (n + 1).multichoose d`. -/
theorem finrank_fischerHomogeneous (n d : ℕ) :
    Module.finrank ℂ (FischerHomogeneous n d) = (n + 1).multichoose d := by
  rw [LinearEquiv.finrank_eq (fischerBargmannUnitary n d).toLinearEquiv, finrank_bosonicSector]

/-! ### 2. Terracini Secant Synthesis `Φ_G` and Positive Constraint Operator `K_G` -/

/-- Multiplying a degree-`d` homogeneous polynomial by the `(k - 1)`-st power of another
degree-`d` homogeneous polynomial yields a degree-`k * d` homogeneous polynomial (`1 ≤ k`). -/
theorem mul_pow_sub_one_mem_homogeneousSubmodule {n k d : ℕ} (hk : 1 ≤ k)
    (g h : homogeneousSubmodule (Fin (n + 1)) ℂ d) :
    h.1 * g.1 ^ (k - 1) ∈ homogeneousSubmodule (Fin (n + 1)) ℂ (k * d) := by
  rw [mem_homogeneousSubmodule]
  have hh : h.1.IsHomogeneous d := (mem_homogeneousSubmodule d h.1).mp h.2
  have hg : (g.1 ^ (k - 1)).IsHomogeneous ((k - 1) * d) := by
    simpa [Nat.mul_comm] using ((mem_homogeneousSubmodule d g.1).mp g.2).pow (k - 1)
  have hmul : (h.1 * g.1 ^ (k - 1)).IsHomogeneous (d + (k - 1) * d) := hh.mul hg
  rwa [show d + (k - 1) * d = k * d by
    calc d + (k - 1) * d = 1 * d + (k - 1) * d := by rw [one_mul]
      _ = (1 + (k - 1)) * d := by rw [add_mul]
      _ = k * d := by rw [Nat.add_sub_cancel' hk]] at hmul

/-- Single tangent block `H ↦ H * G_i^(k - 1)` from `S_d` to `S_{kd}` for `1 ≤ k`. -/
noncomputable def terraciniBlock {n k d : ℕ} {ι : Type*} (hk : 1 ≤ k)
    (G : ι → homogeneousSubmodule (Fin (n + 1)) ℂ d) (i : ι) :
    FischerHomogeneous n d →ₗ[ℂ] FischerHomogeneous n (k * d) where
  toFun u := fischerHomogeneousEquiv n (k * d)
    ⟨((fischerHomogeneousEquiv n d).symm u).1 * (G i).1 ^ (k - 1),
      mul_pow_sub_one_mem_homogeneousSubmodule hk (G i) ((fischerHomogeneousEquiv n d).symm u)⟩
  map_add' u v := by
    apply (fischerHomogeneousEquiv n (k * d)).symm.injective
    ext1
    simp [add_mul]
  map_smul' c u := by
    apply (fischerHomogeneousEquiv n (k * d)).symm.injective
    ext1
    simp

/-- Polynomial evaluation of `terraciniBlock hk G i u`. -/
@[simp, grind =]
theorem ofFischer_terraciniBlock {n k d : ℕ} {ι : Type*} (hk : 1 ≤ k)
    (G : ι → homogeneousSubmodule (Fin (n + 1)) ℂ d) (i : ι) (u : FischerHomogeneous n d) :
    (terraciniBlock hk G i u : FischerSpace (Fin (n + 1)) ℂ).ofFischer =
      u.1.ofFischer * (G i).1 ^ (k - 1) := by
  have h1 : (terraciniBlock hk G i u : FischerSpace (Fin (n + 1)) ℂ) =
      FischerSpace.toFischer
        (((fischerHomogeneousEquiv n d).symm u).1 * (G i).1 ^ (k - 1)) :=
    coe_fischerHomogeneousEquiv_apply n (k * d) _
  rw [h1, FischerSpace.ofFischer_toFischer, coe_fischerHomogeneousEquiv_symm_apply]

/-- Action of `terraciniBlock` in `homogeneousSubmodule` coordinates. -/
theorem terraciniBlock_fischerHomogeneousEquiv {n k d : ℕ} {ι : Type*} (hk : 1 ≤ k)
    (G : ι → homogeneousSubmodule (Fin (n + 1)) ℂ d) (i : ι)
    (p : homogeneousSubmodule (Fin (n + 1)) ℂ d) :
    terraciniBlock hk G i (fischerHomogeneousEquiv n d p) =
      fischerHomogeneousEquiv n (k * d)
        ⟨p.1 * (G i).1 ^ (k - 1), mul_pow_sub_one_mem_homogeneousSubmodule hk (G i) p⟩ := by
  apply Subtype.ext
  apply FischerSpace.ext
  rw [ofFischer_terraciniBlock, coe_fischerHomogeneousEquiv_apply,
    coe_fischerHomogeneousEquiv_apply, FischerSpace.ofFischer_toFischer,
    FischerSpace.ofFischer_toFischer]

/-- Terracini secant synthesis operator `Φ_G : S_d^ι →ₗ[ℂ] S_{kd}`, sending
`(H_i)_i` to `∑_i H_i * G_i^(k - 1)`. -/
noncomputable def terraciniSynthesis {n k d : ℕ} {ι : Type*} [Fintype ι] (hk : 1 ≤ k)
    (G : ι → homogeneousSubmodule (Fin (n + 1)) ℂ d) :
    TerraciniDomain n d ι →ₗ[ℂ] FischerHomogeneous n (k * d) where
  toFun H := ∑ i : ι, terraciniBlock hk G i (H i)
  map_add' H₁ H₂ := by
    simp [map_add, Finset.sum_add_distrib]
  map_smul' c H := by
    simp [map_smul, Finset.smul_sum]

/-- Evaluation of `terraciniSynthesis hk G` on a direct-sum tuple `H`. -/
@[simp, grind =]
theorem terraciniSynthesis_apply {n k d : ℕ} {ι : Type*} [Fintype ι] (hk : 1 ≤ k)
    (G : ι → homogeneousSubmodule (Fin (n + 1)) ℂ d) (H : TerraciniDomain n d ι) :
    terraciniSynthesis hk G H = ∑ i : ι, terraciniBlock hk G i (H i) := (rfl)

/-- Polynomial representation of `terraciniSynthesis hk G H`. -/
theorem ofFischer_terraciniSynthesis {n k d : ℕ} {ι : Type*} [Fintype ι] (hk : 1 ≤ k)
    (G : ι → homogeneousSubmodule (Fin (n + 1)) ℂ d) (H : TerraciniDomain n d ι) :
    (terraciniSynthesis hk G H : FischerSpace (Fin (n + 1)) ℂ).ofFischer =
      ∑ i : ι, (H i).1.ofFischer * (G i).1 ^ (k - 1) := by
  rw [terraciniSynthesis_apply, Submodule.coe_sum]
  have hsum : ∀ (s : Finset ι) (f : ι → FischerSpace (Fin (n + 1)) ℂ),
      (∑ i ∈ s, f i).ofFischer = ∑ i ∈ s, (f i).ofFischer :=
    fun s f ↦ map_sum FischerSpace.equiv.symm.toLinearMap f s
  rw [hsum]
  exact Finset.sum_congr rfl fun i _ ↦ ofFischer_terraciniBlock hk G i (H i)

private noncomputable def terraciniProj (n d : ℕ) {ι : Type*} (i : ι) :
    TerraciniDomain n d ι →ₗ[ℂ] FischerHomogeneous n d :=
  LinearMap.proj i ∘ₗ (WithLp.linearEquiv 2 ℂ (ι → FischerHomogeneous n d)).toLinearMap

private noncomputable def terraciniInj (n d : ℕ) {ι : Type*} [DecidableEq ι] (i : ι) :
    FischerHomogeneous n d →ₗ[ℂ] TerraciniDomain n d ι :=
  (WithLp.linearEquiv 2 ℂ (ι → FischerHomogeneous n d)).symm.toLinearMap ∘ₗ
    LinearMap.single ℂ (fun _ : ι ↦ FischerHomogeneous n d) i

private lemma terraciniSynthesis_eq_sum_comp {n k d : ℕ} {ι : Type*} [Fintype ι] (hk : 1 ≤ k)
    (G : ι → homogeneousSubmodule (Fin (n + 1)) ℂ d) :
    terraciniSynthesis hk G = ∑ i : ι, terraciniBlock hk G i ∘ₗ terraciniProj n d i := by
  ext H
  simp [terraciniProj]

private lemma terraciniProj_adjoint {n d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) :
    (terraciniProj n d i).adjoint = terraciniInj n d i := by
  symm
  rw [LinearMap.eq_adjoint_iff]
  intro u H
  rw [PiLp.inner_apply]
  change (∑ j : ι, ⟪(Pi.single i u : ι → FischerHomogeneous n d) j, H j⟫_ℂ) = ⟪u, H i⟫_ℂ
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

private lemma terraciniProj_comp_terraciniInj {n d : ℕ} {ι : Type*} [DecidableEq ι] (i j : ι) :
    terraciniProj n d i ∘ₗ terraciniInj n d j =
      if i = j then LinearMap.id else 0 := by
  by_cases h : i = j
  · subst h
    rw [ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne]
    refine LinearMap.ext fun u ↦ ?_
    simp [terraciniProj, terraciniInj]
  · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq h]
    refine LinearMap.ext fun u ↦ ?_
    simp [terraciniProj, terraciniInj, h]

/-- Evaluation of `terraciniSynthesis` on a single-summand vector. -/
theorem terraciniSynthesis_single {n k d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hk : 1 ≤ k) (G : ι → homogeneousSubmodule (Fin (n + 1)) ℂ d) (i : ι)
    (u : FischerHomogeneous n d) :
    terraciniSynthesis hk G (WithLp.toLp 2 (Pi.single i u)) = terraciniBlock hk G i u := by
  rw [terraciniSynthesis_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- The range of `Φ_G` is the internal sum `∑_i G_i^(k - 1) S_d` inside `S_{kd}`. -/
theorem range_terraciniSynthesis {n k d : ℕ} {ι : Type*} [Fintype ι] (hk : 1 ≤ k)
    (G : ι → homogeneousSubmodule (Fin (n + 1)) ℂ d) :
    LinearMap.range (terraciniSynthesis hk G) =
      ⨆ i : ι, LinearMap.range (terraciniBlock hk G i) := by
  classical
  refine le_antisymm ?_ (iSup_le ?_)
  · rintro _ ⟨H, rfl⟩
    rw [terraciniSynthesis_apply]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.mem_iSup_of_mem i ⟨H i, rfl⟩
  · rintro i _ ⟨u, rfl⟩
    exact ⟨WithLp.toLp 2 (Pi.single i u), terraciniSynthesis_single hk G i u⟩

/-- Membership in `Ran Φ_G` in polynomial coordinates: `v ∈ Ran Φ_G` iff
`v = ∑_i H_i * G_i^(k - 1)` for some `(H_i)_i ∈ S_d^ι`. -/
theorem mem_range_terraciniSynthesis_iff {n k d : ℕ} {ι : Type*} [Fintype ι] (hk : 1 ≤ k)
    (G : ι → homogeneousSubmodule (Fin (n + 1)) ℂ d) (v : FischerHomogeneous n (k * d)) :
    v ∈ LinearMap.range (terraciniSynthesis hk G) ↔
      ∃ H : ι → homogeneousSubmodule (Fin (n + 1)) ℂ d,
        v.1.ofFischer = ∑ i : ι, (H i).1 * (G i).1 ^ (k - 1) := by
  constructor
  · rintro ⟨H, rfl⟩
    refine ⟨fun i ↦ (fischerHomogeneousEquiv n d).symm (H i), ?_⟩
    rw [ofFischer_terraciniSynthesis]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coe_fischerHomogeneousEquiv_symm_apply]
  · rintro ⟨H, hv⟩
    refine ⟨WithLp.toLp 2 (fun i ↦ fischerHomogeneousEquiv n d (H i)), ?_⟩
    apply Subtype.ext
    apply FischerSpace.ext
    rw [ofFischer_terraciniSynthesis, hv]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((fischerHomogeneousEquiv n d (H i) : FischerSpace (Fin (n + 1)) ℂ).ofFischer) *
        (G i).1 ^ (k - 1) = _
    rw [coe_fischerHomogeneousEquiv_apply, FischerSpace.ofFischer_toFischer]

/-- Terracini constraint operator `K_G = Φ_G ∘ Φ_G*` on `S_{kd}`. -/
noncomputable def terraciniConstraintOp {n k d : ℕ} {ι : Type*} [Fintype ι] (hk : 1 ≤ k)
    (G : ι → homogeneousSubmodule (Fin (n + 1)) ℂ d) :
    FischerHomogeneous n (k * d) →ₗ[ℂ] FischerHomogeneous n (k * d) :=
  terraciniSynthesis hk G ∘ₗ (terraciniSynthesis hk G).adjoint

/-- Definitional expansion `K_G = Φ_G ∘ Φ_G*`. -/
theorem terraciniConstraintOp_def {n k d : ℕ} {ι : Type*} [Fintype ι] (hk : 1 ≤ k)
    (G : ι → homogeneousSubmodule (Fin (n + 1)) ℂ d) :
    terraciniConstraintOp hk G =
      terraciniSynthesis hk G ∘ₗ (terraciniSynthesis hk G).adjoint := (rfl)

/-- Block-sum decomposition `K_G = ∑_i Φ_{G,i} ∘ Φ_{G,i}*`. -/
theorem terraciniConstraintOp_eq_sum_adjoint {n k d : ℕ} {ι : Type*} [Fintype ι] (hk : 1 ≤ k)
    (G : ι → homogeneousSubmodule (Fin (n + 1)) ℂ d) :
    terraciniConstraintOp hk G =
      ∑ i : ι, terraciniBlock hk G i ∘ₗ (terraciniBlock hk G i).adjoint := by
  classical
  refine LinearMap.ext fun v ↦ ?_
  rw [terraciniConstraintOp_def, LinearMap.comp_apply, terraciniSynthesis_eq_sum_comp hk G,
    map_sum, LinearMap.sum_apply]
  simp only [LinearMap.adjoint_comp, terraciniProj_adjoint, LinearMap.comp_apply]
  conv_rhs => rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsumv : (∑ j : ι, terraciniInj n d j ∘ₗ (terraciniBlock hk G j).adjoint) v =
      ∑ j : ι, terraciniInj n d j ((terraciniBlock hk G j).adjoint v) :=
    LinearMap.sum_apply _ _ _
  rw [hsumv, map_sum, LinearMap.comp_apply]
  congr 1
  rw [Finset.sum_eq_single i]
  · have h1 := LinearMap.congr_fun
      (terraciniProj_comp_terraciniInj (n := n) (d := d) i i)
      ((terraciniBlock hk G i).adjoint v)
    simpa using h1
  · intro j _ hji
    have h1 := LinearMap.congr_fun
      (terraciniProj_comp_terraciniInj (n := n) (d := d) i j)
      ((terraciniBlock hk G j).adjoint v)
    simpa [hji.symm] using h1
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Positivity of the constraint operator `K_G = Φ_G Φ_G* ≥ 0`. -/
theorem terraciniConstraintOp_isPositive {n k d : ℕ} {ι : Type*} [Fintype ι] (hk : 1 ≤ k)
    (G : ι → homogeneousSubmodule (Fin (n + 1)) ℂ d) :
    (terraciniConstraintOp hk G).IsPositive :=
  LinearMap.isPositive_self_comp_adjoint (terraciniSynthesis hk G)

/-- Self-adjointness of `K_G`. -/
theorem terraciniConstraintOp_isSelfAdjoint {n k d : ℕ} {ι : Type*} [Fintype ι] (hk : 1 ≤ k)
    (G : ι → homogeneousSubmodule (Fin (n + 1)) ℂ d) :
    IsSelfAdjoint (terraciniConstraintOp hk G) :=
  (terraciniConstraintOp_isPositive hk G).isSelfAdjoint

/-- Quadratic form of `K_G`: `⟪v, K_G v⟫ = ∑_i ‖Φ_{G,i}* v‖^2`. -/
theorem inner_terraciniConstraintOp_self {n k d : ℕ} {ι : Type*} [Fintype ι] (hk : 1 ≤ k)
    (G : ι → homogeneousSubmodule (Fin (n + 1)) ℂ d) (v : FischerHomogeneous n (k * d)) :
    ⟪v, terraciniConstraintOp hk G v⟫_ℂ =
      ∑ i : ι, (‖(terraciniBlock hk G i).adjoint v‖ ^ 2 : ℂ) := by
  rw [terraciniConstraintOp_eq_sum_adjoint, LinearMap.sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.comp_apply, ← LinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]
  simp

/-- Kernel of `K_G` is the orthogonal complement of `Ran Φ_G`. -/
theorem ker_terraciniConstraintOp_eq_orthogonal {n k d : ℕ} {ι : Type*} [Fintype ι] (hk : 1 ≤ k)
    (G : ι → homogeneousSubmodule (Fin (n + 1)) ℂ d) :
    LinearMap.ker (terraciniConstraintOp hk G) =
      (LinearMap.range (terraciniSynthesis hk G))ᗮ := by
  rw [terraciniConstraintOp_def, LinearMap.ker_self_comp_adjoint, LinearMap.orthogonal_range]

/-- **Support–kernel identity (`ker K_G = (∑_i G_i^(k-1) S_d)^⊥`)**. -/
theorem ker_terraciniConstraintOp_eq_orthogonal_iSup {n k d : ℕ} {ι : Type*} [Fintype ι]
    (hk : 1 ≤ k) (G : ι → homogeneousSubmodule (Fin (n + 1)) ℂ d) :
    LinearMap.ker (terraciniConstraintOp hk G) =
      (⨆ i : ι, LinearMap.range (terraciniBlock hk G i))ᗮ := by
  rw [ker_terraciniConstraintOp_eq_orthogonal, range_terraciniSynthesis]

/-- Fischer-orthogonality characterization of `ker K_G`: `v ∈ ker K_G` iff `v` is
Fischer-orthogonal to `H * G_i^(k - 1)` for every `i` and `H ∈ S_d`. -/
theorem mem_ker_terraciniConstraintOp_iff_fischerInner {n k d : ℕ} {ι : Type*} [Fintype ι]
    (hk : 1 ≤ k) (G : ι → homogeneousSubmodule (Fin (n + 1)) ℂ d)
    (v : FischerHomogeneous n (k * d)) :
    v ∈ LinearMap.ker (terraciniConstraintOp hk G) ↔
      ∀ (i : ι) (H : homogeneousSubmodule (Fin (n + 1)) ℂ d),
        fischerInner (H.1 * (G i).1 ^ (k - 1)) v.1.ofFischer = 0 := by
  rw [ker_terraciniConstraintOp_eq_orthogonal_iSup, Submodule.mem_orthogonal]
  constructor
  · intro hv i H
    have hmem : terraciniBlock hk G i (fischerHomogeneousEquiv n d H) ∈
        ⨆ j : ι, LinearMap.range (terraciniBlock hk G j) :=
      Submodule.mem_iSup_of_mem i ⟨fischerHomogeneousEquiv n d H, rfl⟩
    have h0 := hv _ hmem
    change fischerInner
        ((terraciniBlock hk G i (fischerHomogeneousEquiv n d H) :
          FischerSpace (Fin (n + 1)) ℂ).ofFischer) v.1.ofFischer = 0 at h0
    rw [ofFischer_terraciniBlock, coe_fischerHomogeneousEquiv_apply,
      FischerSpace.ofFischer_toFischer] at h0
    exact h0
  · intro hall u hu
    rw [← range_terraciniSynthesis] at hu
    obtain ⟨H, rfl⟩ := hu
    rw [terraciniSynthesis_apply, sum_inner]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    change fischerInner
        ((terraciniBlock hk G i (H i) : FischerSpace (Fin (n + 1)) ℂ).ofFischer)
        v.1.ofFischer = 0
    rw [ofFischer_terraciniBlock, ← coe_fischerHomogeneousEquiv_symm_apply]
    exact hall i ((fischerHomogeneousEquiv n d).symm (H i))

/-- Range of `K_G = Φ_G Φ_G*` coincides with `Ran Φ_G`. -/
theorem range_terraciniConstraintOp_eq_range {n k d : ℕ} {ι : Type*} [Fintype ι] (hk : 1 ≤ k)
    (G : ι → homogeneousSubmodule (Fin (n + 1)) ℂ d) :
    LinearMap.range (terraciniConstraintOp hk G) =
      LinearMap.range (terraciniSynthesis hk G) :=
  LinearMap.range_self_comp_adjoint (terraciniSynthesis hk G)

/-- **Endpoint nondefectivity criterion**: `Φ_G` is surjective onto `S_{kd}` iff `ker K_G = ⊥`. -/
theorem endpointNondefective_iff_ker_eq_bot {n k d : ℕ} {ι : Type*} [Fintype ι] (hk : 1 ≤ k)
    (G : ι → homogeneousSubmodule (Fin (n + 1)) ℂ d) :
    Function.Surjective (terraciniSynthesis hk G) ↔
      LinearMap.ker (terraciniConstraintOp hk G) = ⊥ := by
  rw [← LinearMap.range_eq_top, ker_terraciniConstraintOp_eq_orthogonal,
    Submodule.orthogonal_eq_bot_iff]

/-- **Full-support characterization**: `Ran Φ_G = ⊤` iff `ker K_G = ⊥`. -/
theorem range_terraciniSynthesis_eq_top_iff_ker_eq_bot {n k d : ℕ} {ι : Type*} [Fintype ι]
    (hk : 1 ≤ k) (G : ι → homogeneousSubmodule (Fin (n + 1)) ℂ d) :
    LinearMap.range (terraciniSynthesis hk G) = ⊤ ↔
      LinearMap.ker (terraciniConstraintOp hk G) = ⊥ := by
  rw [ker_terraciniConstraintOp_eq_orthogonal, Submodule.orthogonal_eq_bot_iff]

/-- **Secant span characterization**: `∑_i G_i^(k - 1) S_d = S_{kd}` iff `ker K_G = ⊥`. -/
theorem iSup_range_terraciniBlock_eq_top_iff_ker_eq_bot {n k d : ℕ} {ι : Type*} [Fintype ι]
    (hk : 1 ≤ k) (G : ι → homogeneousSubmodule (Fin (n + 1)) ℂ d) :
    (⨆ i : ι, LinearMap.range (terraciniBlock hk G i)) = ⊤ ↔
      LinearMap.ker (terraciniConstraintOp hk G) = ⊥ := by
  rw [← range_terraciniSynthesis, range_terraciniSynthesis_eq_top_iff_ker_eq_bot]

/-! ### 3. Cubic Phase-Cycling Polarization (`eq:phasecycling`) -/

private lemma add_smul_cube {A : Type*} [CommRing A] [Algebra ℂ A] (c : ℂ) (P Q : A) :
    (P + c • Q) ^ 3 =
      P ^ 3 + (3 * c) • (P ^ 2 * Q) + (3 * c ^ 2) • (P * Q ^ 2) + (c ^ 3) • Q ^ 3 := by
  simp only [Algebra.smul_def, map_mul, map_pow, map_ofNat]
  ring

private lemma phase_sum_coeff (r k : Fin 4) :
    (4 : ℂ)⁻¹ * ∑ l : Fin 4, Complex.I ^ (-((r : ℤ) * (l : ℤ))) *
        (Complex.I ^ (l : ℕ)) ^ (k : ℕ) =
      if r = k then 1 else 0 := by
  have h4 : (4 : ℝ)⁻¹ * (1 + 1 + 1 + 1) = 1 := by norm_num
  fin_cases r <;> fin_cases k <;>
    · simp only [Fin.sum_univ_four, zpow_neg]
      apply Complex.ext <;> simp [pow_succ, h4]

/-- **Cubic phase-cycling polarization identity (`eq:phasecycling`)**: for any commutative
`ℂ`-algebra `A`, elements `P, Q : A`, and `r ∈ {0, 1, 2, 3}`,
`4⁻¹ ∑_{l=0}^3 i^{-rl} (P + i^l Q)^3 = (3 choose r) P^{3 - r} Q^r`. -/
theorem cubic_phase_cycling {A : Type*} [CommRing A] [Algebra ℂ A] (P Q : A) (r : Fin 4) :
    ((4 : ℂ)⁻¹) • ∑ l : Fin 4, (Complex.I ^ (-((r : ℤ) * (l : ℤ)))) •
        (P + (Complex.I ^ (l : ℕ)) • Q) ^ 3 =
      ((Nat.choose 3 (r : ℕ) : ℂ)) • (P ^ (3 - (r : ℕ)) * Q ^ (r : ℕ)) := by
  simp only [add_smul_cube, smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul]
  have h0 := phase_sum_coeff r 0
  have h1 := phase_sum_coeff r 1
  have h2 := phase_sum_coeff r 2
  have h3 := phase_sum_coeff r 3
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, mul_one] at h0 h1 h2 h3
  have hc1 : (4 : ℂ)⁻¹ * ∑ l : Fin 4,
      Complex.I ^ (-((r : ℤ) * (l : ℤ))) * (3 * Complex.I ^ (l : ℕ)) =
      3 * ((4 : ℂ)⁻¹ * ∑ l : Fin 4,
        Complex.I ^ (-((r : ℤ) * (l : ℤ))) * Complex.I ^ (l : ℕ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  have hc2 : (4 : ℂ)⁻¹ * ∑ l : Fin 4,
      Complex.I ^ (-((r : ℤ) * (l : ℤ))) * (3 * (Complex.I ^ (l : ℕ)) ^ 2) =
      3 * ((4 : ℂ)⁻¹ * ∑ l : Fin 4,
        Complex.I ^ (-((r : ℤ) * (l : ℤ))) * (Complex.I ^ (l : ℕ)) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  have hc3 : (4 : ℂ)⁻¹ * ∑ l : Fin 4,
      Complex.I ^ (-((r : ℤ) * (l : ℤ))) * (Complex.I ^ (l : ℕ)) ^ 3 =
      if r = 3 then 1 else 0 := by
    simpa using h3
  rw [hc1, hc2, h0, h1, h2, hc3]
  fin_cases r <;> simp

/-- Natural-number version of `cubic_phase_cycling` summed over `Finset.range 4` for `r ≤ 3`. -/
theorem cubic_phase_cycling_nat {A : Type*} [CommRing A] [Algebra ℂ A] (P Q : A)
    {r : ℕ} (hr : r ≤ 3) :
    ((4 : ℂ)⁻¹) • ∑ l ∈ Finset.range 4, (Complex.I ^ (-((r : ℤ) * (l : ℤ)))) •
        (P + (Complex.I ^ l) • Q) ^ 3 =
      ((Nat.choose 3 r : ℂ)) • (P ^ (3 - r) * Q ^ r) := by
  have h := cubic_phase_cycling P Q ⟨r, Nat.lt_succ_of_le hr⟩
  rwa [← Fin.sum_univ_eq_sum_range]

/-- Degree-`3d` homogeneous specialization of `cubic_phase_cycling` in `ℂ[y_0, ..., y_n]`:
when `P, Q ∈ S_d`, each phase-cycled term extracts `(3 choose r) P^(3-r) Q^r ∈ S_{3d}`. -/
theorem cubic_phase_cycling_homogeneous {n d : ℕ}
    (P Q : homogeneousSubmodule (Fin (n + 1)) ℂ d) (r : Fin 4) :
    ((4 : ℂ)⁻¹) • ∑ l : Fin 4, (Complex.I ^ (-((r : ℤ) * (l : ℤ)))) •
        (P.1 + (Complex.I ^ (l : ℕ)) • Q.1) ^ 3 =
      ((Nat.choose 3 (r : ℕ) : ℂ)) • (P.1 ^ (3 - (r : ℕ)) * Q.1 ^ (r : ℕ)) ∧
      P.1 ^ (3 - (r : ℕ)) * Q.1 ^ (r : ℕ) ∈
        homogeneousSubmodule (Fin (n + 1)) ℂ (3 * d) := by
  refine ⟨cubic_phase_cycling P.1 Q.1 r, ?_⟩
  rw [mem_homogeneousSubmodule]
  have hP : (P.1 ^ (3 - (r : ℕ))).IsHomogeneous ((3 - (r : ℕ)) * d) := by
    simpa [Nat.mul_comm] using ((mem_homogeneousSubmodule d P.1).mp P.2).pow (3 - (r : ℕ))
  have hQ : (Q.1 ^ (r : ℕ)).IsHomogeneous ((r : ℕ) * d) := by
    simpa [Nat.mul_comm] using ((mem_homogeneousSubmodule d Q.1).mp Q.2).pow (r : ℕ)
  have hmul := hP.mul hQ
  rwa [show (3 - (r : ℕ)) * d + (r : ℕ) * d = 3 * d by
    rw [← add_mul, Nat.sub_add_cancel (Nat.le_of_lt_succ r.2)]] at hmul

/-! ### 4. Intended-Domain Nondefectivity and Defectivity Witnesses -/

/-- Nondefectivity witness (`k = 2, d = 1`): for the coordinate basis forms `(y_0, ..., y_n)` in
`S_1`, the Terracini synthesis operator `Φ_G : S_1^{n+1} →ₗ[ℂ] S_2` is surjective. -/
theorem terraciniSynthesis_coord_linear_surjective (n : ℕ) :
    Function.Surjective
      (terraciniSynthesis (n := n) (k := 2) (d := 1) (by decide)
        (fun i : Fin (n + 1) ↦
          ⟨X i, (mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X ℂ i)⟩)) := by
  intro v
  let q := (fischerHomogeneousEquiv n (2 * 1)).symm v
  have hq : q.1.IsHomogeneous 2 := by
    simpa using (mem_homogeneousSubmodule (2 * 1) q.1).mp q.2
  let H : Fin (n + 1) → homogeneousSubmodule (Fin (n + 1)) ℂ 1 := fun i ↦
    ⟨(2 : ℂ)⁻¹ • pderiv i q.1, Submodule.smul_mem _ _
      ((mem_homogeneousSubmodule 1 _).mpr (by simpa using hq.pderiv))⟩
  refine ⟨WithLp.toLp 2 (fun i ↦ fischerHomogeneousEquiv n 1 (H i)), ?_⟩
  apply Subtype.ext
  apply FischerSpace.ext
  rw [ofFischer_terraciniSynthesis]
  have hsum : (∑ i : Fin (n + 1),
      ((fischerHomogeneousEquiv n 1 (H i) : FischerSpace (Fin (n + 1)) ℂ).ofFischer) *
        (X i : MvPolynomial (Fin (n + 1)) ℂ) ^ (2 - 1)) =
      (2 : ℂ)⁻¹ • ∑ i : Fin (n + 1), X i * pderiv i q.1 := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coe_fischerHomogeneousEquiv_apply, FischerSpace.ofFischer_toFischer]
    simp [H, mul_comm (X i)]
  rw [hsum, hq.sum_X_mul_pderiv, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have htwo : (2 : ℂ)⁻¹ * ((2 : ℕ) : ℂ) = 1 := by norm_num
  rw [htwo, one_smul]
  exact coe_fischerHomogeneousEquiv_symm_apply n (2 * 1) v

/-- Nondefectivity witness (`n = 1, k = 2, d = 1`): for binary linear forms `(y_0, y_1)`, the
constraint operator `K_G` has trivial kernel `ker K_G = ⊥`. -/
theorem ker_terraciniConstraintOp_binary_linear_eq_bot :
    LinearMap.ker
      (terraciniConstraintOp (n := 1) (k := 2) (d := 1) (by decide)
        (fun i : Fin 2 ↦
          ⟨X i, (mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X ℂ i)⟩)) = ⊥ :=
  (endpointNondefective_iff_ker_eq_bot (n := 1) (k := 2) (d := 1) (by decide) _).mp
    (terraciniSynthesis_coord_linear_surjective 1)

/-- Defectivity witness (`n = 1, k = 2, d = 1`): for the single binary linear form `G_0 = y_0`,
the quadratic form `y_1^2` is a nonzero element of `ker K_G`. -/
theorem mem_ker_terraciniConstraintOp_single_linear :
    let G : Fin 1 → homogeneousSubmodule (Fin 2) ℂ 1 :=
      fun _ ↦ ⟨X 0, (mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X ℂ 0)⟩
    let v : FischerHomogeneous 1 (2 * 1) :=
      fischerHomogeneousEquiv 1 (2 * 1)
        ⟨X 1 ^ 2, (mem_homogeneousSubmodule (2 * 1) _).mpr (by
          simpa using (isHomogeneous_X ℂ (1 : Fin 2)).pow 2)⟩
    v ≠ 0 ∧ v ∈ LinearMap.ker (terraciniConstraintOp (n := 1) (k := 2) (d := 1) (by decide) G) := by
  intro G v
  refine ⟨?_, ?_⟩
  · intro hv0
    have hq0 := congrArg (fun x ↦ ((fischerHomogeneousEquiv 1 (2 * 1)).symm x :
      MvPolynomial (Fin 2) ℂ)) hv0
    simp only [v, LinearEquiv.symm_apply_apply, map_zero, ZeroMemClass.coe_zero] at hq0
    exact pow_ne_zero 2 (X_ne_zero (1 : Fin 2)) hq0
  · rw [mem_ker_terraciniConstraintOp_iff_fischerInner]
    intro _ H
    have hv_of : v.1.ofFischer = monomial (Finsupp.single (1 : Fin 2) 2) (1 : ℂ) := by
      have h1 : (v : FischerSpace (Fin 2) ℂ) = FischerSpace.toFischer (X (1 : Fin 2) ^ 2) :=
        coe_fischerHomogeneousEquiv_apply 1 (2 * 1) _
      rw [h1, FischerSpace.ofFischer_toFischer, X, monomial_pow, one_pow, Finsupp.smul_single,
        smul_eq_mul, mul_one]
    have hcoeff : (H.1 * (G 0).1).coeff (Finsupp.single (1 : Fin 2) 2) = 0 := by
      dsimp only [G]
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have hsum_a : a.1 + a.2 = Finsupp.single (1 : Fin 2) 2 := Finset.mem_antidiagonal.mp ha
      have ha2_0 : a.2 0 = 0 := by
        have h0 := congrFun (congrArg DFunLike.coe hsum_a) 0
        simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte] at h0
        omega
      have hne : a.2 ≠ Finsupp.single (0 : Fin 2) 1 := fun heq ↦ by
        have h0 := congrFun (congrArg DFunLike.coe heq) 0
        simp [ha2_0] at h0
      simp [MvPolynomial.coeff_X, hne.symm]
    rw [hv_of, fischerInner_def]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [coeff_monomial]
    by_cases hα : Finsupp.single (1 : Fin 2) 2 = α
    · subst hα
      simp [Fin.eq_zero _, hcoeff]
    · simp [hα]

/-- Defectivity witness (`n = 1, k = 2, d = 1`): for a single binary form `G_0 = y_0`,
`Φ_G` is not surjective onto `S_2`. -/
theorem not_surjective_terraciniSynthesis_single_linear :
    ¬ Function.Surjective
      (terraciniSynthesis (n := 1) (k := 2) (d := 1) (by decide)
        (fun _ : Fin 1 ↦
          ⟨X 0, (mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X ℂ 0)⟩)) := by
  rw [endpointNondefective_iff_ker_eq_bot]
  intro hbot
  obtain ⟨hv_ne, hv_mem⟩ := mem_ker_terraciniConstraintOp_single_linear
  rw [hbot, Submodule.mem_bot] at hv_mem
  exact hv_ne hv_mem

end Papers.arxiv_2609_05866

