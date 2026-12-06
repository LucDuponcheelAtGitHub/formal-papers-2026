module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Harrison Lemley and David Chew,
"The sum-product conjecture holds for fixed-field lattice product constructions",
arXiv:2610.26737 (v1), https://arxiv.org/abs/2610.26737. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2610_26737.Defs

import TauCeti.NumberTheory.Height.NumberField
import TauCeti.NumberTheory.NumberField.SUnits.ExponentHeight

/-!
# Multiplicative Lattices, Height Counting, Multiplication Fibers, and Strip Estimates

Results on finitely generated multiplicative subgroups $\Gamma \le F^\times$ of a number field $F$,
their local logarithmic functionals, height sublevel counting, multiplication-map fibers on
lattice product sets $A = P \cdot G$, and one-dimensional strip estimates, proved in Lean with
standard axioms:

1. **Local logarithmic linear functional and existence of a nontrivial place**:
   `Papers.arxiv_2610_26737.placeExpLinearMap` realizes
   $\ell_v(x_1, \ldots, x_\rho) = \sum_i x_i \lambda_v(\gamma_i)$ for a torsion-free coordinate
   isomorphism $\psi : \Gamma / \Gamma_{\mathrm{tors}} \simeq \mathbb{Z}^\rho$ and place $v$,
   factoring $\lambda_v(g) = \ell_v(\psi(\pi(g)))$ on $\Gamma$ and admitting a place with
   $\ell_v \ne 0$ whenever $\rho \ge 1$.
2. **Height counting in finitely generated multiplicative subgroups**:
   for any finitely generated subgroup $\Gamma_0 \le F^\times$ of torsion-free rank $r$, the number
   of elements $\gamma \in \Gamma_0$ of absolute logarithmic Weil height $h(\gamma) \le T$ is
   $O_{F, \Gamma_0}((T + 1)^r)$.
3. **Fibers and cardinality bounds for lattice product sets**:
   every fiber of $(m, g) \mapsto m g$ on $(P \setminus \{0\}) \times G \to P^* G$ has size
   $O_{F, \Gamma, \psi}((1 + R(P))^\rho)$, yielding two-sided size estimates for $A^* = P^* G$ and
   $A = P G$ when $R(P) \le C_h \log Y$ and $G$ is full-dimensional at scale $Y \ge 2$.
4. **Strip bound**:
   at any place $v$ where $\ell_v \ne 0$, the number of $g \in G$ whose local logarithm
   $\lambda_v(g)$ falls in a bounded order-connected interval $J \subseteq \mathbb{R}$ is bounded
   by $O_{F, \Gamma, \psi, C_G, v}(Y^{\rho - 1} (\mathrm{length}(J) + 1))$.

## Main declarations

* `Papers.arxiv_2610_26737.placeExpLinearMap`, `Papers.arxiv_2610_26737.placeExpLinearMap_apply`,
  `Papers.arxiv_2610_26737.placeExpLinearMap_latticeExp`,
  `Papers.arxiv_2610_26737.placeExpLinearMap_ne_zero_iff`,
  `Papers.arxiv_2610_26737.exists_nontrivial_place_of_pos_rank`: real linear functional $\ell_v$
  factoring $\lambda_v$ through $\psi \circ \pi$, nonvanishing characterization, and existence of a
  nontrivial place when $\rho \ge 1$.
* `Papers.arxiv_2610_26737.exists_ncard_absLogHeight₁_le_of_mulEquiv`,
  `Papers.arxiv_2610_26737.exists_ncard_absLogHeight₁_le_fg_subgroup_bound`,
  `Papers.arxiv_2610_26737.exists_ncard_setOf_mem_fg_subgroup_absLogHeight₁_le`: height-counting
  upper bound $|\{\gamma \in \Gamma_0 : h(\gamma) \le T\}| \le C (T + 1)^r$ for a subgroup with an
  explicit rank-$r$ torsion-free quotient isomorphism and for an arbitrary finitely generated
  subgroup $\Gamma_0 \le F^\times$.
* `Papers.arxiv_2610_26737.exists_mul_fiber_ncard_le`,
  `Papers.arxiv_2610_26737.exists_ncard_sdiff_zero_mulLatticeProd_bounds`,
  `Papers.arxiv_2610_26737.low_ratioHeight_mulLatticeProd_size_bounds`: multiplication-map fiber
  bound $O((1 + R(P))^\rho)$, general cardinality bounds on $P^* G$, and specialization to low
  ratio-height coefficient sets and full-dimensional lattice subsets at scale $Y \ge 2$.
* `Papers.arxiv_2610_26737.exists_strip_ncard_le`,
  `Papers.arxiv_2610_26737.exists_strip_Icc_ncard_le`: strip estimate $|\{g \in G : \lambda_v(g) \in
  J\}| \le C Y^{\rho - 1} (\mathrm{vol}(J) + 1)$ for bounded order-connected intervals $J \subseteq
  \mathbb{R}$ and its specialization to closed intervals $[a, b]$.

## Source correspondence

Anchored to `arXiv:2610.26737v1` (`main.tex`):
* `\label{lem:nontrivial-place}`: `Papers.arxiv_2610_26737.placeExpLinearMap`,
  `Papers.arxiv_2610_26737.placeExpLinearMap_latticeExp`,
  `Papers.arxiv_2610_26737.placeExpLinearMap_ne_zero_iff`,
  `Papers.arxiv_2610_26737.exists_nontrivial_place_of_pos_rank`.
* `\label{lem:Gamma-height-count}`:
  `Papers.arxiv_2610_26737.exists_ncard_absLogHeight₁_le_of_mulEquiv`,
  `Papers.arxiv_2610_26737.exists_ncard_absLogHeight₁_le_fg_subgroup_bound`,
  `Papers.arxiv_2610_26737.exists_ncard_setOf_mem_fg_subgroup_absLogHeight₁_le`.
* `\label{lem:A-size}`, `\label{eq:low-height-size}`, `\label{eq:A-at-least-G}`:
  `Papers.arxiv_2610_26737.exists_mul_fiber_ncard_le`,
  `Papers.arxiv_2610_26737.exists_ncard_sdiff_zero_mulLatticeProd_bounds`,
  `Papers.arxiv_2610_26737.low_ratioHeight_mulLatticeProd_size_bounds`.
* `\label{lem:strip-bound}`: `Papers.arxiv_2610_26737.exists_strip_ncard_le`,
  `Papers.arxiv_2610_26737.exists_strip_Icc_ncard_le`.

## Formalization notes

None.
-/

public section

open IsDedekindDomain
open scoped NumberField

namespace Papers.arxiv_2610_26737

open NumberField

section LatticeHelpers

variable {F : Type*} [Field F]

private lemma coe_subgroup_prod_zpow {Γ₀ : Subgroup Fˣ} {ι : Type*} (s : Finset ι) (f : ι → Γ₀)
    (z : ι → ℤ) :
    (((∏ i ∈ s, f i ^ z i : Γ₀) : Fˣ) : F) = ∏ i ∈ s, (((f i : Γ₀) : Fˣ) : F) ^ z i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Subgroup.coe_mul, Units.val_mul, Subgroup.coe_zpow,
      Units.val_zpow_eq_zpow_val, ih, Finset.prod_insert ha]

private lemma isOfFinOrder_subgroup_iff_coe {Γ₀ : Subgroup Fˣ} (g : Γ₀) :
    IsOfFinOrder g ↔ IsOfFinOrder (((g : Γ₀) : Fˣ) : F) := by
  rw [isOfFinOrder_iff_pow_eq_one, isOfFinOrder_iff_pow_eq_one]
  refine exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    have h1 : (((g ^ n : Γ₀) : Fˣ) : F) = 1 := by rw [h]; rfl
    simpa using h1
  · intro h
    apply Subtype.ext
    apply Units.ext
    simpa using h

private lemma latticeTorsionPart_prod_latticeExp_injective {Γ₀ : Subgroup Fˣ} {r : ℕ}
    (ψ₀ : (Γ₀ ⧸ CommGroup.torsion Γ₀) ≃* Multiplicative (Fin r → ℤ)) :
    Function.Injective (fun g : Γ₀ ↦ (latticeTorsionPart ψ₀ g, latticeExp ψ₀ g)) := by
  intro g₁ g₂ h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  dsimp only at h1 h2
  rw [eq_latticeTorsionPart_mul_prod_zpow ψ₀ g₁, eq_latticeTorsionPart_mul_prod_zpow ψ₀ g₂,
    h1, h2]

end LatticeHelpers

private lemma int_mem_Icc_floor_of_abs_le {z : ℤ} {M : ℝ} (hz : |(z : ℝ)| ≤ M) :
    z ∈ Finset.Icc (-↑⌊M⌋₊) (↑⌊M⌋₊) := by
  rw [Finset.mem_Icc]
  have h := abs_le.mp hz
  have hlt_up : ((z : ℤ) : ℝ) < ((⌊M⌋₊ + 1 : ℤ) : ℝ) := by
    push_cast
    exact h.2.trans_lt (Nat.lt_floor_add_one M)
  have hlt_lo : ((-z : ℤ) : ℝ) < ((⌊M⌋₊ + 1 : ℤ) : ℝ) := by
    push_cast
    exact (neg_le.mp h.1).trans_lt (Nat.lt_floor_add_one M)
  have hleB : z < (⌊M⌋₊ : ℤ) + 1 := Int.cast_lt.mp hlt_up
  have hgeB : -z < (⌊M⌋₊ : ℤ) + 1 := Int.cast_lt.mp hlt_lo
  omega

section NontrivialPlace

variable {F : Type*} [Field F] [NumberField F]

private lemma placeLog_prod (v : TauCeti.GlobalNumberFields.Place F) {ι : Type*} (s : Finset ι)
    {f : ι → F} (hf : ∀ i ∈ s, f i ≠ 0) :
    placeLog v (∏ i ∈ s, f i) = ∑ i ∈ s, placeLog v (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod0 : (∏ i ∈ s, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hs0
    rw [Finset.prod_insert ha, placeLog_mul v ha0 hprod0, ih hs0, Finset.sum_insert ha]

private lemma placeLog_unit_eq_zero_iff (v : TauCeti.GlobalNumberFields.Place F) (u : Fˣ) :
    placeLog v (u : F) = 0 ↔ placeAbsVal v (u : F) = 1 := by
  have hpos : 0 < placeAbsVal v (u : F) := AbsoluteValue.pos (placeAbsVal v) u.ne_zero
  rw [placeLog_def, Real.log_eq_zero]
  constructor
  · rintro (h0 | h1 | hneg)
    · exact absurd h0 hpos.ne'
    · exact h1
    · linarith
  · exact Or.inr ∘ Or.inl

/-- The real linear functional $\ell_v : \mathbb{R}^\rho \to \mathbb{R}$ sending
$x \mapsto \sum_{i=1}^\rho x_i \lambda_v(\gamma_i)$, where $\gamma_1, \ldots, \gamma_\rho \in
\Gamma$ are the chosen basis lifts associated to $\psi : \Gamma / \Gamma_{\mathrm{tors}}
\xrightarrow{\sim} \mathbb{Z}^\rho$. -/
noncomputable def placeExpLinearMap {Γ : Subgroup Fˣ} {ρ : ℕ}
    (ψ : (Γ ⧸ CommGroup.torsion Γ) ≃* Multiplicative (Fin ρ → ℤ))
    (v : TauCeti.GlobalNumberFields.Place F) : (Fin ρ → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i : Fin ρ, x i * placeLog v (((latticeBasisGen ψ i : Γ) : Fˣ) : F)
  map_add' x y := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]

@[simp, grind =]
theorem placeExpLinearMap_apply {Γ : Subgroup Fˣ} {ρ : ℕ}
    (ψ : (Γ ⧸ CommGroup.torsion Γ) ≃* Multiplicative (Fin ρ → ℤ))
    (v : TauCeti.GlobalNumberFields.Place F) (x : Fin ρ → ℝ) :
    placeExpLinearMap ψ v x =
      ∑ i : Fin ρ, x i * placeLog v (((latticeBasisGen ψ i : Γ) : Fˣ) : F) :=
  (rfl)

/-- For every $g \in \Gamma$, evaluating `placeExpLinearMap ψ v` at the exponent vector of $g$
recovers its local logarithm $\lambda_v(g)$. -/
theorem placeExpLinearMap_latticeExp {Γ : Subgroup Fˣ} {ρ : ℕ}
    (ψ : (Γ ⧸ CommGroup.torsion Γ) ≃* Multiplicative (Fin ρ → ℤ))
    (v : TauCeti.GlobalNumberFields.Place F) (g : Γ) :
    placeExpLinearMap ψ v (fun i ↦ (latticeExp ψ g i : ℝ)) =
      placeLog v (((g : Γ) : Fˣ) : F) := by
  have hdecomp : (((g : Γ) : Fˣ) : F) =
      (((latticeTorsionPart ψ g : Γ) : Fˣ) : F) *
        ∏ i : Fin ρ, (((latticeBasisGen ψ i : Γ) : Fˣ) : F) ^ latticeExp ψ g i := by
    conv_lhs => rw [eq_latticeTorsionPart_mul_prod_zpow ψ g]
    rw [Subgroup.coe_mul, Units.val_mul, coe_subgroup_prod_zpow]
  have hξ0 : (((latticeTorsionPart ψ g : Γ) : Fˣ) : F) ≠ 0 :=
    ((latticeTorsionPart ψ g : Γ) : Fˣ).ne_zero
  have hfac0 : ∀ i ∈ (Finset.univ : Finset (Fin ρ)),
      (((latticeBasisGen ψ i : Γ) : Fˣ) : F) ^ latticeExp ψ g i ≠ 0 :=
    fun i _ ↦ zpow_ne_zero _ (latticeBasisGen ψ i : Fˣ).ne_zero
  have hprod0 : (∏ i : Fin ρ, (((latticeBasisGen ψ i : Γ) : Fˣ) : F) ^ latticeExp ψ g i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hfac0
  rw [hdecomp, placeLog_mul v hξ0 hprod0,
    placeLog_eq_zero_of_isOfFinOrder (isOfFinOrder_latticeTorsionPart ψ g) v, zero_add,
    placeLog_prod v Finset.univ hfac0, placeExpLinearMap_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [placeLog_zpow]

/-- The linear functional `placeExpLinearMap ψ v` is nonzero if and only if at least one basis lift
$\gamma_i$ has local absolute value $|\gamma_i|_v \ne 1$. -/
theorem placeExpLinearMap_ne_zero_iff {Γ : Subgroup Fˣ} {ρ : ℕ}
    (ψ : (Γ ⧸ CommGroup.torsion Γ) ≃* Multiplicative (Fin ρ → ℤ))
    (v : TauCeti.GlobalNumberFields.Place F) :
    placeExpLinearMap ψ v ≠ 0 ↔
      ∃ i : Fin ρ, placeAbsVal v (((latticeBasisGen ψ i : Γ) : Fˣ) : F) ≠ 1 := by
  classical
  constructor
  · intro hne
    by_contra! hall
    apply hne
    refine LinearMap.ext fun x ↦ ?_
    rw [placeExpLinearMap_apply, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h0 : placeLog v (((latticeBasisGen ψ i : Γ) : Fˣ) : F) = 0 :=
      (placeLog_unit_eq_zero_iff v (latticeBasisGen ψ i : Fˣ)).mpr (hall i)
    rw [h0, mul_zero]
  · rintro ⟨i, hi⟩ hzero
    have hval := LinearMap.congr_fun hzero (Pi.single i (1 : ℝ))
    rw [placeExpLinearMap_apply, LinearMap.zero_apply,
      Finset.sum_eq_single i
        (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, zero_mul])
        (fun hi' ↦ absurd (Finset.mem_univ i) hi'),
      Pi.single_eq_same, one_mul] at hval
    exact hi ((placeLog_unit_eq_zero_iff v (latticeBasisGen ψ i : Fˣ)).mp hval)

/-- Whenever the torsion-free rank $\rho$ of $\Gamma$ is at least $1$, there exists a place $v$ of
$F$ at which $|\gamma_i|_v \ne 1$ for some $i$ and consequently `placeExpLinearMap ψ v ≠ 0`. -/
theorem exists_nontrivial_place_of_pos_rank {Γ : Subgroup Fˣ} {ρ : ℕ}
    (ψ : (Γ ⧸ CommGroup.torsion Γ) ≃* Multiplicative (Fin ρ → ℤ)) (hρ : 1 ≤ ρ) :
    ∃ v : TauCeti.GlobalNumberFields.Place F,
      (∃ i : Fin ρ, placeAbsVal v (((latticeBasisGen ψ i : Γ) : Fˣ) : F) ≠ 1) ∧
        placeExpLinearMap ψ v ≠ 0 := by
  let i₀ : Fin ρ := ⟨0, hρ⟩
  set g₀ : Γ := latticeBasisGen ψ i₀
  set x₀ : F := ((g₀ : Fˣ) : F)
  have hx₀ : x₀ ≠ 0 := (g₀ : Fˣ).ne_zero
  have hnot_fin : ¬ IsOfFinOrder x₀ := by
    intro hfin
    have hgtor : g₀ ∈ CommGroup.torsion Γ :=
      (CommGroup.mem_torsion g₀).mpr ((isOfFinOrder_subgroup_iff_coe g₀).mpr hfin)
    have hexp0 : latticeExp ψ g₀ = 0 := latticeExp_of_mem_torsion ψ hgtor
    have hexp1 : latticeExp ψ g₀ i₀ = 1 := by
      rw [latticeExp_latticeBasisGen ψ i₀, Pi.single_eq_same]
    rw [hexp0, Pi.zero_apply] at hexp1
    exact zero_ne_one hexp1
  have hheight_ne : absLogHeight₁ x₀ ≠ 0 :=
    mt (absLogHeight₁_eq_zero_iff_isOfFinOrder hx₀).mp hnot_fin
  have hex : ∃ v : TauCeti.GlobalNumberFields.Place F, placeAbsVal v x₀ ≠ 1 := by
    by_contra! hall
    apply hheight_ne
    rw [absLogHeight₁_eq_finsum_placeWeight_mul_log_max]
    have hzero : ∀ v : TauCeti.GlobalNumberFields.Place F,
        (placeWeight v : ℝ) * Real.log (max 1 (placeAbsVal v x₀)) = 0 := by
      intro v
      rw [hall v, max_self, Real.log_one, mul_zero]
    simp_rw [hzero, finsum_zero, mul_zero]
  obtain ⟨v, hv⟩ := hex
  exact ⟨v, ⟨i₀, hv⟩, (placeExpLinearMap_ne_zero_iff ψ v).mpr ⟨i₀, hv⟩⟩

end NontrivialPlace

/-! ### Height counting in finitely generated multiplicative groups -/

section HeightCounting

variable {F : Type*} [Field F] [NumberField F]

private lemma finite_setOf_absLogHeight₁_le (Γ₀ : Subgroup Fˣ) (T : ℝ) :
    {γ : Γ₀ | absLogHeight₁ (((γ : Γ₀) : Fˣ) : F) ≤ T}.Finite := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have hfin : {z : F | Height.logHeight₁ z ≤ (Module.finrank ℚ F : ℝ) * T}.Finite :=
    finite_setOfPred_logHeight₁_le F ((Module.finrank ℚ F : ℝ) * T)
  have hinj : Function.Injective (fun γ : Γ₀ ↦ (((γ : Γ₀) : Fˣ) : F)) :=
    Units.val_injective.comp Subtype.val_injective
  refine hfin.preimage hinj.injOn |>.subset fun γ hγ ↦ ?_
  change Height.logHeight₁ (((γ : Γ₀) : Fˣ) : F) ≤ (Module.finrank ℚ F : ℝ) * T
  have hdiv : absLogHeight₁ (((γ : Γ₀) : Fˣ) : F) ≤ T := hγ
  rw [absLogHeight₁_eq_div, div_le_iff₀ hd] at hdiv
  linarith

/-- **Height counting with an explicit coordinate isomorphism**: for any subgroup
$\Gamma_0 \le F^\times$ equipped with an isomorphism
$\psi_0 : \Gamma_0 / (\Gamma_0)_{\mathrm{tors}} \xrightarrow{\sim} \mathbb{Z}^r$, there exists
$C > 0$ such that $|\{\gamma \in \Gamma_0 : h(\gamma) \le T\}| \le C (T + 1)^r$ for all $T \ge 0$.
-/
theorem exists_ncard_absLogHeight₁_le_of_mulEquiv {Γ₀ : Subgroup Fˣ} {r : ℕ}
    (ψ₀ : (Γ₀ ⧸ CommGroup.torsion Γ₀) ≃* Multiplicative (Fin r → ℤ)) :
    ∃ C > 0, ∀ T : ℝ, 0 ≤ T →
      ({γ : Γ₀ | absLogHeight₁ (((γ : Γ₀) : Fˣ) : F) ≤ T}.ncard : ℝ) ≤ C * (T + 1) ^ r := by
  classical
  let γBase : Fin r → F := fun i ↦ (((latticeBasisGen ψ₀ i : Γ₀) : Fˣ) : F)
  have hγ0 : ∀ i : Fin r, γBase i ≠ 0 := fun i ↦ (latticeBasisGen ψ₀ i : Fˣ).ne_zero
  have hfin_sup : ∀ i : Fin r,
      (Function.mulSupport fun v : HeightOneSpectrum (𝓞 F) ↦
        HeightOneSpectrum.adicAbv F v (γBase i)).Finite :=
    fun i ↦ TauCeti.GlobalNumberFields.hasFiniteMulSupport_adicAbv (hγ0 i)
  let S : Finset (HeightOneSpectrum (𝓞 F)) :=
    Finset.univ.biUnion fun i : Fin r ↦ (hfin_sup i).toFinset
  have hγS : ∀ j : Fin r, ∀ v ∉ S, HeightOneSpectrum.adicAbv F v (γBase j) = 1 := by
    intro j v hv
    have hvj : v ∉ (hfin_sup j).toFinset :=
      fun hmem ↦ hv (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hmem⟩)
    rw [Set.Finite.mem_toFinset] at hvj
    exact Function.notMem_mulSupport.mp hvj
  have hγ_ind : ∀ z : Fin r → ℤ, IsOfFinOrder (∏ j : Fin r, γBase j ^ z j) → z = 0 := by
    intro z hfin
    set g : Γ₀ := ∏ j : Fin r, latticeBasisGen ψ₀ j ^ z j
    have hcoe : (((g : Γ₀) : Fˣ) : F) = ∏ j : Fin r, γBase j ^ z j :=
      coe_subgroup_prod_zpow Finset.univ (latticeBasisGen ψ₀) z
    rw [← hcoe] at hfin
    have hgtor : g ∈ CommGroup.torsion Γ₀ :=
      (CommGroup.mem_torsion g).mpr ((isOfFinOrder_subgroup_iff_coe g).mpr hfin)
    have hexp0 : latticeExp ψ₀ g = 0 := latticeExp_of_mem_torsion ψ₀ hgtor
    rw [latticeExp_prod_latticeBasisGen_zpow ψ₀ z] at hexp0
    exact hexp0
  obtain ⟨κ, hκ, hbound⟩ :=
    TauCeti.NumberField.SUnit.exists_abs_le_mul_logHeight₁ hγ0 hγS hγ_ind
  have hd_pos : (0 : ℝ) < Module.finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have hd_ne : (Module.finrank ℚ F : ℝ) ≠ 0 := hd_pos.ne'
  set K : ℝ := max 1 (κ * (Module.finrank ℚ F : ℝ))
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  have htor_fin : Finite (CommGroup.torsion Γ₀) := finite_torsion_subgroup Γ₀
  let _ : Fintype (CommGroup.torsion Γ₀) := Fintype.ofFinite (CommGroup.torsion Γ₀)
  have htor_pos : (0 : ℝ) < Nat.card (CommGroup.torsion Γ₀) :=
    Nat.cast_pos.mpr Nat.card_pos
  refine ⟨(Nat.card (CommGroup.torsion Γ₀) : ℝ) * (2 * K) ^ r, by positivity, fun T hT ↦ ?_⟩
  set B : ℕ := ⌊K * T⌋₊
  have hKT_nonneg : 0 ≤ K * T := mul_nonneg hK_pos.le hT
  let box : Finset (Fin r → ℤ) := Fintype.piFinset fun _ : Fin r ↦ Finset.Icc (-↑B) (↑B)
  set univTor : Finset (CommGroup.torsion Γ₀) := Finset.univ
  let encode : Γ₀ → CommGroup.torsion Γ₀ × (Fin r → ℤ) :=
    fun γ ↦ (latticeTorsionPart ψ₀ γ, latticeExp ψ₀ γ)
  have hencode_inj : Function.Injective encode := latticeTorsionPart_prod_latticeExp_injective ψ₀
  set sublevel : Set Γ₀ := {γ : Γ₀ | absLogHeight₁ (((γ : Γ₀) : Fˣ) : F) ≤ T}
  have hmaps : encode '' sublevel ⊆ ↑(univTor ×ˢ box) := by
    rintro _ ⟨γ, hγ, rfl⟩
    rw [Finset.coe_product, Set.mem_prod]
    refine ⟨Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro j
    dsimp only [encode]
    have hdecomp : (((γ : Γ₀) : Fˣ) : F) =
        (((latticeTorsionPart ψ₀ γ : Γ₀) : Fˣ) : F) *
          ∏ i : Fin r, γBase i ^ latticeExp ψ₀ γ i := by
      conv_lhs => rw [eq_latticeTorsionPart_mul_prod_zpow ψ₀ γ]
      rw [Subgroup.coe_mul, Units.val_mul, coe_subgroup_prod_zpow]
    have hj_abs : |(latticeExp ψ₀ γ j : ℝ)| ≤ K * T := by
      have h1 := hbound (((latticeTorsionPart ψ₀ γ : Γ₀) : Fˣ) : F)
        (isOfFinOrder_latticeTorsionPart ψ₀ γ) (latticeExp ψ₀ γ) j
      rw [← hdecomp] at h1
      have hlog : Height.logHeight₁ (((γ : Γ₀) : Fˣ) : F) =
          (Module.finrank ℚ F : ℝ) * absLogHeight₁ (((γ : Γ₀) : Fˣ) : F) := by
        rw [absLogHeight₁_eq_div, mul_div_cancel₀ _ hd_ne]
      rw [hlog] at h1
      have hγT : absLogHeight₁ (((γ : Γ₀) : Fˣ) : F) ≤ T := hγ
      calc |(latticeExp ψ₀ γ j : ℝ)|
          ≤ (κ * (Module.finrank ℚ F : ℝ)) * absLogHeight₁ (((γ : Γ₀) : Fˣ) : F) := by linarith
        _ ≤ K * T := mul_le_mul (le_max_right _ _) hγT (zero_le_absLogHeight₁ _) hK_pos.le
    exact int_mem_Icc_floor_of_abs_le hj_abs
  have hcard_le : sublevel.ncard ≤ Nat.card (CommGroup.torsion Γ₀) * (2 * B + 1) ^ r := by
    calc sublevel.ncard
        = (encode '' sublevel).ncard := (Set.ncard_image_of_injective sublevel hencode_inj).symm
      _ ≤ (↑(univTor ×ˢ box) : Set (CommGroup.torsion Γ₀ × (Fin r → ℤ))).ncard :=
          Set.ncard_le_ncard hmaps (Finset.finite_toSet _)
      _ = Nat.card (CommGroup.torsion Γ₀) * (2 * B + 1) ^ r := by
          rw [Set.ncard_coe_finset, Finset.card_product, Finset.card_univ,
            Nat.card_eq_fintype_card, Fintype.card_piFinset_const, Int.card_Icc]
          congr 2
          omega
  calc (sublevel.ncard : ℝ)
      ≤ (Nat.card (CommGroup.torsion Γ₀) : ℝ) * ((2 * B + 1 : ℕ) : ℝ) ^ r := by
        exact_mod_cast hcard_le
    _ ≤ (Nat.card (CommGroup.torsion Γ₀) : ℝ) * ((2 * K) * (T + 1)) ^ r := by
        gcongr
        have hB : (B : ℝ) ≤ K * T := Nat.floor_le hKT_nonneg
        push_cast
        linarith
    _ = (Nat.card (CommGroup.torsion Γ₀) : ℝ) * (2 * K) ^ r * (T + 1) ^ r := by
        rw [mul_pow, ← mul_assoc]

/-- **Height counting in a finitely generated multiplicative subgroup**: for any finitely generated
subgroup $\Gamma_0 \le F^\times$ of torsion-free rank $r = \mathrm{finrank}_{\mathbb{Z}}
(\Gamma_0 / (\Gamma_0)_{\mathrm{tors}})$, there exists $C > 0$ such that
$|\{\gamma \in \Gamma_0 : h(\gamma) \le T\}| \le C (T + 1)^r$ for all $T \ge 0$. -/
theorem exists_ncard_absLogHeight₁_le_fg_subgroup_bound (Γ₀ : Subgroup Fˣ) (hΓ₀ : Γ₀.FG) :
    ∃ C > 0, ∀ T : ℝ, 0 ≤ T →
      ({γ : Γ₀ | absLogHeight₁ (((γ : Γ₀) : Fˣ) : F) ≤ T}.ncard : ℝ) ≤
        C * (T + 1) ^ Module.finrank ℤ (Additive (Γ₀ ⧸ CommGroup.torsion Γ₀)) := by
  have hfg_grp : Group.FG Γ₀ := (Group.fg_iff_subgroup_fg Γ₀).mpr hΓ₀
  have hfg_quot : Group.FG (Γ₀ ⧸ CommGroup.torsion Γ₀) :=
    Group.fg_of_surjective (QuotientGroup.mk'_surjective (CommGroup.torsion Γ₀))
  have hfg_add : AddGroup.FG (Additive (Γ₀ ⧸ CommGroup.torsion Γ₀)) :=
    GroupFG.iff_add_fg.mp hfg_quot
  have hfin_mod : Module.Finite ℤ (Additive (Γ₀ ⧸ CommGroup.torsion Γ₀)) :=
    Module.Finite.iff_addGroup_fg.mpr hfg_add
  have htf : Module.IsTorsionFree ℤ (Additive (Γ₀ ⧸ CommGroup.torsion Γ₀)) := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun n a hna ↦ ?_
    by_cases hn : n = 0
    · exact Or.inl hn
    · right
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (Additive.toMul a)
      have ha : a = Additive.ofMul (QuotientGroup.mk g) := by rw [hg, ofMul_toMul]
      rw [ha] at hna ⊢
      have hzpow : QuotientGroup.mk (g ^ n) = (1 : Γ₀ ⧸ CommGroup.torsion Γ₀) := by
        have h1 : Additive.ofMul ((QuotientGroup.mk g : Γ₀ ⧸ CommGroup.torsion Γ₀) ^ n) = 0 := by
          rwa [ofMul_zpow]
        rw [← QuotientGroup.mk_zpow] at h1
        exact Additive.ofMul.injective h1
      have htor_zpow : g ^ n ∈ CommGroup.torsion Γ₀ := (QuotientGroup.eq_one_iff _).mp hzpow
      obtain ⟨k, hk_pos, hk⟩ :=
        isOfFinOrder_iff_pow_eq_one.mp ((CommGroup.mem_torsion _).mp htor_zpow)
      have hnatAbs_pos : 0 < n.natAbs := Int.natAbs_pos.mpr hn
      have hpow_natAbs : (g ^ n.natAbs) ^ k = 1 := by
        rcases Int.natAbs_eq n with hn_eq | hn_eq
        · have hcast : g ^ n = g ^ n.natAbs := by
            conv_lhs => rw [hn_eq]
            rw [zpow_natCast]
          rwa [← hcast]
        · have hcast : g ^ n = (g ^ n.natAbs)⁻¹ := by
            conv_lhs => rw [hn_eq]
            rw [zpow_neg, zpow_natCast]
          rw [hcast, inv_pow, inv_eq_one] at hk
          exact hk
      have hgtor : g ∈ CommGroup.torsion Γ₀ := by
        rw [CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
        exact ⟨n.natAbs * k, Nat.mul_pos hnatAbs_pos hk_pos, by rwa [pow_mul]⟩
      have hmk1 : (QuotientGroup.mk g : Γ₀ ⧸ CommGroup.torsion Γ₀) = 1 :=
        (QuotientGroup.eq_one_iff g).mpr hgtor
      rw [hmk1, ofMul_one]
  have hfree : Module.Free ℤ (Additive (Γ₀ ⧸ CommGroup.torsion Γ₀)) :=
    Module.free_of_finite_type_torsion_free'
  let b := Module.finBasis ℤ (Additive (Γ₀ ⧸ CommGroup.torsion Γ₀))
  let ψ₀ : (Γ₀ ⧸ CommGroup.torsion Γ₀) ≃*
      Multiplicative (Fin (Module.finrank ℤ (Additive (Γ₀ ⧸ CommGroup.torsion Γ₀))) → ℤ) :=
    { toFun q := Multiplicative.ofAdd (b.equivFun (Additive.ofMul q))
      invFun z := Additive.toMul (b.equivFun.symm (Multiplicative.toAdd z))
      left_inv q := by
        dsimp only
        rw [toAdd_ofAdd, LinearEquiv.symm_apply_apply, toMul_ofMul]
      right_inv z := by
        dsimp only
        rw [ofMul_toMul, LinearEquiv.apply_symm_apply, ofAdd_toAdd]
      map_mul' q₁ q₂ := by rw [ofMul_mul, map_add, ofAdd_add] }
  exact exists_ncard_absLogHeight₁_le_of_mulEquiv ψ₀

/-- Ambient-field formulation of height counting for a finitely generated subgroup
$\Gamma_0 \le F^\times$: the set of $x \in F$ lying in the image of $\Gamma_0$ with $h(x) \le T$
has cardinality bounded by $C (T + 1)^r$ for all $T \ge 0$. -/
theorem exists_ncard_setOf_mem_fg_subgroup_absLogHeight₁_le (Γ₀ : Subgroup Fˣ) (hΓ₀ : Γ₀.FG) :
    ∃ C > 0, ∀ T : ℝ, 0 ≤ T →
      ({x : F | (∃ γ : Γ₀, ((γ : Fˣ) : F) = x) ∧ absLogHeight₁ x ≤ T}.ncard : ℝ) ≤
        C * (T + 1) ^ Module.finrank ℤ (Additive (Γ₀ ⧸ CommGroup.torsion Γ₀)) := by
  obtain ⟨C, hC, hbound⟩ := exists_ncard_absLogHeight₁_le_fg_subgroup_bound Γ₀ hΓ₀
  refine ⟨C, hC, fun T hT ↦ ?_⟩
  have hinj : Function.Injective (fun γ : Γ₀ ↦ (((γ : Γ₀) : Fˣ) : F)) :=
    Units.val_injective.comp Subtype.val_injective
  have himg : (fun γ : Γ₀ ↦ (((γ : Γ₀) : Fˣ) : F)) ''
      {γ : Γ₀ | absLogHeight₁ (((γ : Γ₀) : Fˣ) : F) ≤ T} =
        {x : F | (∃ γ : Γ₀, ((γ : Fˣ) : F) = x) ∧ absLogHeight₁ x ≤ T} := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨γ, hγ, rfl⟩
      exact ⟨⟨γ, rfl⟩, hγ⟩
    · rintro ⟨⟨γ, rfl⟩, hγ⟩
      exact ⟨γ, hγ, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ hinj]
  exact hbound T hT

end HeightCounting

/-! ### Fibers of the multiplication map and lattice product set sizes -/

section MultiplicationFibers

variable {F : Type*} [Field F] [NumberField F]

/-- Every fiber of the multiplication map $(P \setminus \{0\}) \times G \to (P \setminus \{0\}) G$,
$(m, g) \mapsto m g$, has cardinality at most $C (1 + R(P))^\rho$, where $C > 0$ depends only on
$F$, $\Gamma$, and $\psi$. -/
theorem exists_mul_fiber_ncard_le {Γ : Subgroup Fˣ} {ρ : ℕ}
    (ψ : (Γ ⧸ CommGroup.torsion Γ) ≃* Multiplicative (Fin ρ → ℤ)) :
    ∃ C > 0, ∀ {P : Set F}, P.Finite → (P \ {0}).Nonempty → ∀ {G : Set Γ}, G.Finite →
      ∀ {x : F}, x ∈ mulLatticeProd (P \ {0}) G →
        ({p : F × Γ | p.1 ∈ P \ {0} ∧ p.2 ∈ G ∧ p.1 * ((p.2 : Fˣ) : F) = x}.ncard : ℝ) ≤
          C * (1 + ratioHeight P) ^ ρ := by
  obtain ⟨C, hC, hcount⟩ := exists_ncard_absLogHeight₁_le_of_mulEquiv ψ
  refine ⟨C, hC, ?_⟩
  rintro P hP - G - x hx
  obtain ⟨m₀, hm₀, g₀, -, hx_eq⟩ := mem_mulLatticeProd_iff.mp hx
  have hm₀_ne : m₀ ≠ 0 := hm₀.2
  set fib : Set (F × Γ) := {p : F × Γ | p.1 ∈ P \ {0} ∧ p.2 ∈ G ∧ p.1 * ((p.2 : Fˣ) : F) = x}
  set sublevel : Set Γ := {γ : Γ | absLogHeight₁ (((γ : Γ) : Fˣ) : F) ≤ ratioHeight P}
  let φ : F × Γ → Γ := fun p ↦ p.2 / g₀
  have hinj : Set.InjOn φ fib := by
    rintro ⟨m₁, g₁⟩ h₁ ⟨m₂, g₂⟩ h₂ hφ
    have hg : g₁ = g₂ := div_left_inj.mp hφ
    subst hg
    have hm_eq : m₁ * ((g₁ : Fˣ) : F) = m₂ * ((g₁ : Fˣ) : F) := h₁.2.2.trans h₂.2.2.symm
    exact Prod.ext (mul_right_cancel₀ (g₁ : Fˣ).ne_zero hm_eq) rfl
  have hmaps : φ '' fib ⊆ sublevel := by
    rintro _ ⟨⟨m, g⟩, ⟨hm, -, hmg⟩, rfl⟩
    change absLogHeight₁ (((g / g₀ : Γ) : Fˣ) : F) ≤ ratioHeight P
    have hm_ne : m ≠ 0 := hm.2
    have hg₀_ne : ((g₀ : Fˣ) : F) ≠ 0 := (g₀ : Fˣ).ne_zero
    have hratio : (((g / g₀ : Γ) : Fˣ) : F) = m₀ / m := by
      rw [Subgroup.coe_div, Units.val_div_eq_div_val, div_eq_div_iff hg₀_ne hm_ne]
      calc ((g : Fˣ) : F) * m = m * ((g : Fˣ) : F) := mul_comm _ _
        _ = m₀ * ((g₀ : Fˣ) : F) := hmg.trans hx_eq.symm
    rw [hratio]
    exact absLogHeight₁_div_le_ratioHeight hP hm₀ hm
  have hcard_le : fib.ncard ≤ sublevel.ncard := by
    rw [← hinj.ncard_image]
    exact Set.ncard_le_ncard hmaps (finite_setOf_absLogHeight₁_le Γ (ratioHeight P))
  calc (fib.ncard : ℝ)
      ≤ (sublevel.ncard : ℝ) := by exact_mod_cast hcard_le
    _ ≤ C * (ratioHeight P + 1) ^ ρ := hcount (ratioHeight P) (ratioHeight_nonneg P)
    _ = C * (1 + ratioHeight P) ^ ρ := by rw [add_comm]

/-- For every finite $P \subseteq F$ with $P^* := P \setminus \{0\}$ nonempty and every finite
nonempty $G \subseteq \Gamma$, the nonzero product set $A^* := P^* G$ satisfies
$c |P^*| |G| / (1 + R(P))^\rho \le |A^*| \le |P^*| |G|$ for a constant $c > 0$ depending only on
$F$, $\Gamma$, and $\psi$. -/
theorem exists_ncard_sdiff_zero_mulLatticeProd_bounds {Γ : Subgroup Fˣ} {ρ : ℕ}
    (ψ : (Γ ⧸ CommGroup.torsion Γ) ≃* Multiplicative (Fin ρ → ℤ)) :
    ∃ c > 0, ∀ {P : Set F}, P.Finite → (P \ {0}).Nonempty →
      ∀ {G : Set Γ}, G.Finite → G.Nonempty →
        c * (((P \ {0}).ncard : ℝ) * (G.ncard : ℝ)) / (1 + ratioHeight P) ^ ρ ≤
          ((mulLatticeProd (P \ {0}) G).ncard : ℝ) ∧
          (mulLatticeProd (P \ {0}) G).ncard ≤ (P \ {0}).ncard * G.ncard := by
  classical
  obtain ⟨C, hC, hfib⟩ := exists_mul_fiber_ncard_le ψ
  refine ⟨C⁻¹, inv_pos.mpr hC, ?_⟩
  rintro P hP hPne G hG -
  set Pstar : Set F := P \ {0}
  set Astar : Set F := mulLatticeProd Pstar G
  have hPstar_fin : Pstar.Finite := hP.subset Set.sdiff_subset
  let SP : Finset F := hPstar_fin.toFinset
  let SG : Finset Γ := hG.toFinset
  let S : Finset (F × Γ) := SP ×ˢ SG
  let mulMap : F × Γ → F := fun p ↦ p.1 * ((p.2 : Fˣ) : F)
  let SA : Finset F := S.image mulMap
  have hSA_coe : (SA : Set F) = Astar := by
    ext x
    simp only [SA, S, SP, SG, Astar, mulMap, Finset.coe_image, Finset.coe_product,
      Set.Finite.coe_toFinset, Set.mem_image, Set.mem_prod, Prod.exists, mem_mulLatticeProd_iff]
    exact ⟨fun ⟨a, b, ⟨ha, hb⟩, hab⟩ ↦ ⟨a, ha, b, hb, hab⟩,
      fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨a, b, ⟨ha, hb⟩, hab⟩⟩
  have hPcard : Pstar.ncard = SP.card := by
    rw [← Set.ncard_coe_finset SP, Set.Finite.coe_toFinset]
  have hGcard : G.ncard = SG.card := by
    rw [← Set.ncard_coe_finset SG, Set.Finite.coe_toFinset]
  have hAcard : Astar.ncard = SA.card := by
    rw [← hSA_coe, Set.ncard_coe_finset]
  have hupper : Astar.ncard ≤ Pstar.ncard * G.ncard := by
    rw [hAcard, hPcard, hGcard, ← Finset.card_product]
    exact Finset.card_image_le
  refine ⟨?_, hupper⟩
  have hsum_card : S.card = ∑ x ∈ SA, (S.filter fun p ↦ mulMap p = x).card :=
    Finset.card_eq_sum_card_image mulMap S
  have hterm_le : ∀ x ∈ SA,
      ((S.filter fun p ↦ mulMap p = x).card : ℝ) ≤ C * (1 + ratioHeight P) ^ ρ := by
    intro x hx
    have hxA : x ∈ Astar := hSA_coe ▸ Finset.mem_coe.mpr hx
    have hcoe_eq : ((S.filter fun p ↦ mulMap p = x : Finset (F × Γ)) : Set (F × Γ)) =
        {p : F × Γ | p.1 ∈ Pstar ∧ p.2 ∈ G ∧ p.1 * ((p.2 : Fˣ) : F) = x} := by
      ext ⟨m, g⟩
      simp [S, SP, SG, mulMap, and_assoc]
    rw [← Set.ncard_coe_finset, hcoe_eq]
    exact hfib hP hPne hG hxA
  have hprod_le : (Pstar.ncard : ℝ) * (G.ncard : ℝ) ≤
      (Astar.ncard : ℝ) * (C * (1 + ratioHeight P) ^ ρ) := by
    have hcast : ((S.card : ℕ) : ℝ) = (Pstar.ncard : ℝ) * (G.ncard : ℝ) := by
      rw [hPcard, hGcard, Finset.card_product, Nat.cast_mul]
    rw [← hcast, hsum_card, Nat.cast_sum]
    calc (∑ x ∈ SA, ((S.filter fun p ↦ mulMap p = x).card : ℝ))
        ≤ ∑ _x ∈ SA, C * (1 + ratioHeight P) ^ ρ := Finset.sum_le_sum hterm_le
      _ = (Astar.ncard : ℝ) * (C * (1 + ratioHeight P) ^ ρ) := by
          rw [Finset.sum_const, hAcard, nsmul_eq_mul]
  have hR_pos : 0 < (1 + ratioHeight P) ^ ρ :=
    pow_pos (by linarith [ratioHeight_nonneg P]) ρ
  rw [div_le_iff₀ hR_pos]
  have h1 : C⁻¹ * (((Pstar.ncard : ℝ) * (G.ncard : ℝ))) ≤
      (Astar.ncard : ℝ) * (1 + ratioHeight P) ^ ρ := by
    calc C⁻¹ * ((Pstar.ncard : ℝ) * (G.ncard : ℝ))
        ≤ C⁻¹ * ((Astar.ncard : ℝ) * (C * (1 + ratioHeight P) ^ ρ)) :=
          mul_le_mul_of_nonneg_left hprod_le (inv_nonneg.mpr hC.le)
      _ = (Astar.ncard : ℝ) * (1 + ratioHeight P) ^ ρ := by
          field_simp
  exact h1

/-- Cardinality bounds for $A = P \cdot G$ and $A^* = (P \setminus \{0\}) \cdot G$ when $Y \ge 2$,
$R(P) \le C_h \log Y$, and $G$ is full-dimensional at scale $Y$ with parameters $(c_G, C_G)$:
$c_1 M Y^\rho / (\log Y)^\rho \le |A^*| \le |A| \le C_1 M Y^\rho$ (with $M = |P \setminus \{0\}|$)
and $|G| \le |A|$ with $c_G Y^\rho \le |A|$. -/
theorem low_ratioHeight_mulLatticeProd_size_bounds {Γ : Subgroup Fˣ} {ρ : ℕ}
    (ψ : (Γ ⧸ CommGroup.torsion Γ) ≃* Multiplicative (Fin ρ → ℤ))
    {C_h c_G C_G : ℝ} (hCh : 0 < C_h) (hcG : 0 < c_G) (hCG : 1 ≤ C_G) :
    ∃ c₁ > 0, ∃ C₁ > 0, ∀ {Y : ℝ}, 2 ≤ Y → ∀ {P : Set F}, P.Finite → (P \ {0}).Nonempty →
      ratioHeight P ≤ C_h * Real.log Y → ∀ {G : Set Γ}, IsMulLatticeSetAt ψ c_G C_G Y G →
        c₁ * (((P \ {0}).ncard : ℝ) * Y ^ ρ / (Real.log Y) ^ ρ) ≤
          ((mulLatticeProd (P \ {0}) G).ncard : ℝ) ∧
          (mulLatticeProd (P \ {0}) G).ncard ≤ (mulLatticeProd P G).ncard ∧
          ((mulLatticeProd P G).ncard : ℝ) ≤ C₁ * (((P \ {0}).ncard : ℝ) * Y ^ ρ) ∧
          G.ncard ≤ (mulLatticeProd P G).ncard ∧
          c_G * Y ^ ρ ≤ ((mulLatticeProd P G).ncard : ℝ) := by
  obtain ⟨c, hc, hbounds⟩ := exists_ncard_sdiff_zero_mulLatticeProd_bounds ψ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K_R : ℝ := 1 / Real.log 2 + C_h
  have hKR_pos : 0 < K_R := by positivity
  have htor_fin : Finite (CommGroup.torsion Γ) := finite_torsion_subgroup Γ
  let _ : Fintype (CommGroup.torsion Γ) := Fintype.ofFinite (CommGroup.torsion Γ)
  have htor_pos : (0 : ℝ) < Nat.card (CommGroup.torsion Γ) := Nat.cast_pos.mpr Nat.card_pos
  set C₁ : ℝ := (Nat.card (CommGroup.torsion Γ) : ℝ) * (3 * C_G) ^ ρ + 1
  refine ⟨c * c_G / K_R ^ ρ, by positivity, C₁, by positivity, ?_⟩
  intro Y hY P hP hPne hRP G hG
  have hG_fin : G.Finite := (isMulLatticeSetAt_iff ψ).mp hG |>.1
  have hG_lb : c_G * Y ^ ρ ≤ (G.ncard : ℝ) := (isMulLatticeSetAt_iff ψ).mp hG |>.2.2
  have hY_pos : 0 < Y := by linarith
  have hGcard_pos : 0 < G.ncard := by
    have hpos : (0 : ℝ) < (G.ncard : ℝ) := lt_of_lt_of_le (by positivity) hG_lb
    exact Nat.cast_pos.mp hpos
  have hGne : G.Nonempty := (Set.ncard_pos hG_fin).mp hGcard_pos
  obtain ⟨hlow_raw, hup_raw⟩ := hbounds hP hPne hG_fin hGne
  set M : ℕ := (P \ {0}).ncard
  set A : Set F := mulLatticeProd P G
  set Astar : Set F := mulLatticeProd (P \ {0}) G
  have hPstar_fin : (P \ {0}).Finite := hP.subset Set.sdiff_subset
  have hA_fin : A.Finite := finite_mulLatticeProd hP hG_fin
  have hAstar_fin : Astar.Finite := finite_mulLatticeProd hPstar_fin hG_fin
  have hAstar_eq : Astar = A \ {0} := (sdiff_zero_mulLatticeProd P G).symm
  -- Part 1: lower bound on |A*|
  have hlogY_ge : Real.log 2 ≤ Real.log Y := Real.log_le_log two_pos hY
  have hlogY_pos : 0 < Real.log Y := hlog2.trans_le hlogY_ge
  have h1_le : 1 ≤ (1 / Real.log 2) * Real.log Y := by
    calc (1 : ℝ) = (1 / Real.log 2) * Real.log 2 := (one_div_mul_cancel hlog2.ne').symm
      _ ≤ (1 / Real.log 2) * Real.log Y := mul_le_mul_of_nonneg_left hlogY_ge (by positivity)
  have hRP_bound : 1 + ratioHeight P ≤ K_R * Real.log Y := by
    have h : 1 + ratioHeight P ≤ (1 / Real.log 2) * Real.log Y + C_h * Real.log Y :=
      add_le_add h1_le hRP
    linarith [show (1 / Real.log 2) * Real.log Y + C_h * Real.log Y = K_R * Real.log Y by ring]
  have hpow_RP : (1 + ratioHeight P) ^ ρ ≤ K_R ^ ρ * (Real.log Y) ^ ρ := by
    calc (1 + ratioHeight P) ^ ρ
        ≤ (K_R * Real.log Y) ^ ρ :=
          pow_le_pow_left₀ (by linarith [ratioHeight_nonneg P]) hRP_bound ρ
      _ = K_R ^ ρ * (Real.log Y) ^ ρ := mul_pow _ _ _
  have hpart1 : c * c_G / K_R ^ ρ * ((M : ℝ) * Y ^ ρ / (Real.log Y) ^ ρ) ≤ (Astar.ncard : ℝ) := by
    have hnum : c * ((M : ℝ) * (c_G * Y ^ ρ)) ≤ c * ((M : ℝ) * (G.ncard : ℝ)) := by gcongr
    have hden_pos : 0 < (1 + ratioHeight P) ^ ρ :=
      pow_pos (by linarith [ratioHeight_nonneg P]) ρ
    calc c * c_G / K_R ^ ρ * ((M : ℝ) * Y ^ ρ / (Real.log Y) ^ ρ)
        = (c * ((M : ℝ) * (c_G * Y ^ ρ))) / (K_R ^ ρ * (Real.log Y) ^ ρ) := by ring
      _ ≤ (c * ((M : ℝ) * (c_G * Y ^ ρ))) / (1 + ratioHeight P) ^ ρ :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hpow_RP
      _ ≤ (c * ((M : ℝ) * (G.ncard : ℝ))) / (1 + ratioHeight P) ^ ρ :=
          div_le_div_of_nonneg_right hnum hden_pos.le
      _ ≤ (Astar.ncard : ℝ) := hlow_raw
  -- Part 2: |A*| ≤ |A|
  have hsub_A : Astar ⊆ A := by
    rw [hAstar_eq]
    exact Set.sdiff_subset
  have hpart2 : Astar.ncard ≤ A.ncard := Set.ncard_le_ncard hsub_A hA_fin
  -- Part 3: |A| ≤ C₁ * M * Y^ρ
  have hA_sub_ins : A ⊆ insert 0 Astar := by
    intro x hx
    by_cases hx0 : x = 0
    · exact Set.mem_insert_iff.mpr (Or.inl hx0)
    · right
      rw [hAstar_eq]
      exact ⟨hx, hx0⟩
  have hA_le_add_one : A.ncard ≤ Astar.ncard + 1 := by
    calc A.ncard
        ≤ (insert (0 : F) Astar).ncard := Set.ncard_le_ncard hA_sub_ins (hAstar_fin.insert 0)
      _ ≤ Astar.ncard + 1 := Set.ncard_insert_le 0 Astar
  have hM_pos : 1 ≤ M := (Set.ncard_pos hPstar_fin).mpr hPne
  have hM_real : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM_pos
  have hYpow_ge : (1 : ℝ) ≤ Y ^ ρ := one_le_pow₀ (by linarith)
  have h1_le_MY : (1 : ℝ) ≤ (M : ℝ) * Y ^ ρ := one_le_mul_of_one_le_of_one_le hM_real hYpow_ge
  have hG_ub := ncard_le_of_isMulLatticeSetAt ψ hCG hY hG
  have hpart3 : (A.ncard : ℝ) ≤ C₁ * ((M : ℝ) * Y ^ ρ) := by
    have hA1 : (A.ncard : ℝ) ≤ (M : ℝ) * (G.ncard : ℝ) + 1 := by
      have hcast1 : (A.ncard : ℝ) ≤ (Astar.ncard : ℝ) + 1 := by exact_mod_cast hA_le_add_one
      have hcast2 : (Astar.ncard : ℝ) ≤ (M : ℝ) * (G.ncard : ℝ) := by exact_mod_cast hup_raw
      linarith
    calc (A.ncard : ℝ)
        ≤ (M : ℝ) * (G.ncard : ℝ) + 1 := hA1
      _ ≤ (M : ℝ) * ((Nat.card (CommGroup.torsion Γ) : ℝ) * (3 * C_G * Y) ^ ρ) +
            (M : ℝ) * Y ^ ρ := by
          gcongr
      _ = C₁ * ((M : ℝ) * Y ^ ρ) := by
          simp only [C₁, mul_pow]
          ring
  -- Part 4: |G| ≤ |A| and c_G * Y^ρ ≤ |A|
  obtain ⟨m₀, hm₀⟩ := hPne
  have hpart4a : G.ncard ≤ A.ncard := ncard_ge_of_mem_sdiff_zero hm₀ hP hG_fin
  have hpart4b : c_G * Y ^ ρ ≤ (A.ncard : ℝ) :=
    hG_lb.trans (by exact_mod_cast hpart4a)
  exact ⟨hpart1, hpart2, hpart3, hpart4a, hpart4b⟩

end MultiplicationFibers

/-! ### Strip estimate for local logarithms -/

section StripEstimate

variable {F : Type*} [Field F] [NumberField F]

private lemma strip_coord_fiber_card_le {Γ : Subgroup Fˣ} {ρ : ℕ}
    (ψ : (Γ ⧸ CommGroup.torsion Γ) ≃* Multiplicative (Fin ρ → ℤ))
    (v : TauCeti.GlobalNumberFields.Place F) (i₀ : Fin ρ)
    (hL_ne : placeLog v (((latticeBasisGen ψ i₀ : Γ) : Fˣ) : F) ≠ 0)
    {J : Set ℝ} (hJ : J.OrdConnected) (hJ_bdd : Bornology.IsBounded J)
    (fibZ : Finset (Fin ρ → ℤ))
    (hfib_mem : ∀ z ∈ fibZ, placeExpLinearMap ψ v (fun i ↦ (z i : ℝ)) ∈ J)
    (hfib_agree : ∀ z₁ ∈ fibZ, ∀ z₂ ∈ fibZ, ∀ j : Fin ρ, j ≠ i₀ → z₁ j = z₂ j) :
    (fibZ.card : ℝ) ≤
      max 1 |placeLog v (((latticeBasisGen ψ i₀ : Γ) : Fˣ) : F)|⁻¹ *
        (MeasureTheory.volume.real J + 1) := by
  classical
  set L : ℝ := placeLog v (((latticeBasisGen ψ i₀ : Γ) : Fˣ) : F)
  have hL_pos : 0 < |L| := abs_pos.mpr hL_ne
  set K_L : ℝ := max 1 |L|⁻¹
  have hKL1 : 1 ≤ K_L := le_max_left _ _
  let S : Finset ℤ := fibZ.image fun z ↦ z i₀
  have hinj_coord : Set.InjOn (fun z : Fin ρ → ℤ ↦ z i₀) (fibZ : Set (Fin ρ → ℤ)) := by
    intro z₁ hz₁ z₂ hz₂ h_eq
    ext i
    by_cases hi : i = i₀
    · subst hi; exact h_eq
    · exact hfib_agree z₁ (Finset.mem_coe.mp hz₁) z₂ (Finset.mem_coe.mp hz₂) i hi
  have hcard_eq : fibZ.card = S.card := (Finset.card_image_of_injOn hinj_coord).symm
  rw [hcard_eq]
  have hvol_nonneg : 0 ≤ MeasureTheory.volume.real J := MeasureTheory.measureReal_nonneg
  rcases S.eq_empty_or_nonempty with hSempty | hSne
  · rw [hSempty, Finset.card_empty, Nat.cast_zero]
    positivity
  · set mMin : ℤ := S.min' hSne
    set mMax : ℤ := S.max' hSne
    obtain ⟨z₁, hz₁, hz₁_eq⟩ := Finset.mem_image.mp (S.min'_mem hSne)
    obtain ⟨z₂, hz₂, hz₂_eq⟩ := Finset.mem_image.mp (S.max'_mem hSne)
    set x₁ : Fin ρ → ℝ := fun i ↦ (z₁ i : ℝ)
    set x₂ : Fin ρ → ℝ := fun i ↦ (z₂ i : ℝ)
    set u₁ : ℝ := placeExpLinearMap ψ v x₁
    set u₂ : ℝ := placeExpLinearMap ψ v x₂
    have hu₁ : u₁ ∈ J := hfib_mem z₁ hz₁
    have hu₂ : u₂ ∈ J := hfib_mem z₂ hz₂
    have hdiff_eval : u₂ - u₁ = ((mMax : ℝ) - (mMin : ℝ)) * L := by
      have hsub : u₂ - u₁ = placeExpLinearMap ψ v (x₂ - x₁) :=
        (map_sub (placeExpLinearMap ψ v) x₂ x₁).symm
      rw [hsub, placeExpLinearMap_apply, Finset.sum_eq_single i₀]
      · simp only [Pi.sub_apply, x₂, x₁, hz₂_eq, hz₁_eq, mMin, mMax, L]
      · intro j _ hj
        simp [x₂, x₁, hfib_agree z₂ hz₂ z₁ hz₁ j hj]
      · exact fun hi₀' ↦ absurd (Finset.mem_univ i₀) hi₀'
    have hm_le : mMin ≤ mMax := S.min'_le mMax (S.max'_mem hSne)
    have hdiff_nonneg : 0 ≤ (mMax : ℝ) - (mMin : ℝ) :=
      sub_nonneg.mpr (Int.cast_le.mpr hm_le)
    have habs_diff : ((mMax : ℝ) - (mMin : ℝ)) * |L| = |u₂ - u₁| := by
      calc ((mMax : ℝ) - (mMin : ℝ)) * |L|
          = |((mMax : ℝ) - (mMin : ℝ))| * |L| := by rw [abs_of_nonneg hdiff_nonneg]
        _ = |((mMax : ℝ) - (mMin : ℝ)) * L| := (abs_mul _ _).symm
        _ = |u₂ - u₁| := by rw [hdiff_eval]
    have huIcc_sub : Set.Icc (min u₁ u₂) (max u₁ u₂) ⊆ J :=
      hJ.out (by rcases min_choice u₁ u₂ with h | h <;> rwa [h])
        (by rcases max_choice u₁ u₂ with h | h <;> rwa [h])
    have habs_le_vol : |u₂ - u₁| ≤ MeasureTheory.volume.real J := by
      have hvol_Icc : MeasureTheory.volume.real (Set.Icc (min u₁ u₂) (max u₁ u₂)) =
          |u₂ - u₁| := by
        rw [Real.volume_real_Icc_of_le (min_le_max), max_sub_min_eq_abs, abs_sub_comm]
      rw [← hvol_Icc]
      exact MeasureTheory.measureReal_mono huIcc_sub hJ_bdd.measure_lt_top.ne
    have hdiff_le : (mMax : ℝ) - (mMin : ℝ) ≤ |L|⁻¹ * MeasureTheory.volume.real J := by
      rw [inv_mul_eq_div, le_div_iff₀ hL_pos]
      linarith
    have hS_sub : S ⊆ Finset.Icc mMin mMax := fun m hm ↦
      Finset.mem_Icc.mpr ⟨S.min'_le m hm, S.le_max' m hm⟩
    have hScard_nat : S.card ≤ (mMax + 1 - mMin).toNat :=
      (Finset.card_le_card hS_sub).trans (Int.card_Icc mMin mMax).le
    have htoNat_cast : (((mMax + 1 - mMin).toNat : ℕ) : ℝ) = (mMax : ℝ) - (mMin : ℝ) + 1 := by
      have htoNat_int : (((mMax + 1 - mMin).toNat : ℕ) : ℤ) = mMax + 1 - mMin :=
        Int.toNat_of_nonneg (by omega)
      have hreal := congrArg (Int.cast (R := ℝ)) htoNat_int
      push_cast at hreal
      linarith
    calc (S.card : ℝ)
        ≤ (((mMax + 1 - mMin).toNat : ℕ) : ℝ) := by exact_mod_cast hScard_nat
      _ = (mMax : ℝ) - (mMin : ℝ) + 1 := htoNat_cast
      _ ≤ |L|⁻¹ * MeasureTheory.volume.real J + 1 := by linarith
      _ ≤ K_L * MeasureTheory.volume.real J + K_L :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) hvol_nonneg) hKL1
      _ = K_L * (MeasureTheory.volume.real J + 1) := by ring

/-- **Strip bound**: at any place $v$ of $F$ with `placeExpLinearMap ψ v ≠ 0` and for fixed
$C_G \ge 1$, there exists $C > 0$ (depending only on $F$, $\Gamma$, $\psi$, $C_G$, and $v$) such
that for every scale $Y \ge 2$, every set $G \subseteq \Gamma$ satisfying
`IsMulLatticeSetAt ψ c_G C_G Y G`, and every bounded order-connected interval
$J \subseteq \mathbb{R}$,
$|\{g \in G : \lambda_v(g) \in J\}| \le C Y^{\rho - 1} (\mathrm{vol}(J) + 1)$. -/
theorem exists_strip_ncard_le {Γ : Subgroup Fˣ} {ρ : ℕ}
    (ψ : (Γ ⧸ CommGroup.torsion Γ) ≃* Multiplicative (Fin ρ → ℤ))
    {C_G : ℝ} (hCG : 1 ≤ C_G)
    {v : TauCeti.GlobalNumberFields.Place F} (hv : placeExpLinearMap ψ v ≠ 0) :
    ∃ C > 0, ∀ {c_G Y : ℝ}, 2 ≤ Y → ∀ {G : Set Γ}, IsMulLatticeSetAt ψ c_G C_G Y G →
      ∀ {J : Set ℝ}, J.OrdConnected → Bornology.IsBounded J →
        ({g ∈ G | placeLog v (((g : Γ) : Fˣ) : F) ∈ J}.ncard : ℝ) ≤
          C * Y ^ (ρ - 1) * (MeasureTheory.volume.real J + 1) := by
  classical
  obtain ⟨i₀, hi₀_abs⟩ := (placeExpLinearMap_ne_zero_iff ψ v).mp hv
  set L : ℝ := placeLog v (((latticeBasisGen ψ i₀ : Γ) : Fˣ) : F)
  have hL_ne : L ≠ 0 :=
    mt (placeLog_unit_eq_zero_iff v (latticeBasisGen ψ i₀ : Fˣ)).mp hi₀_abs
  set K_L : ℝ := max 1 |L|⁻¹
  have hKL1 : 1 ≤ K_L := le_max_left _ _
  have hKL_pos : 0 < K_L := zero_lt_one.trans_le hKL1
  have htor_fin : Finite (CommGroup.torsion Γ) := finite_torsion_subgroup Γ
  let _ : Fintype (CommGroup.torsion Γ) := Fintype.ofFinite (CommGroup.torsion Γ)
  have htor_pos : (0 : ℝ) < Nat.card (CommGroup.torsion Γ) := Nat.cast_pos.mpr Nat.card_pos
  set C : ℝ := (Nat.card (CommGroup.torsion Γ) : ℝ) * (3 * C_G) ^ (ρ - 1) * K_L
  refine ⟨C, by positivity, ?_⟩
  intro c_G Y hY G hG J hJ hJ_bdd
  have hbox : ∀ g ∈ G, ∀ i : Fin ρ, |(latticeExp ψ g i : ℝ)| ≤ C_G * Y :=
    ((isMulLatticeSetAt_iff ψ).mp hG).2.1
  set B : ℕ := ⌊C_G * Y⌋₊
  have hCY_nonneg : 0 ≤ C_G * Y := by positivity
  let boxAll : Finset (Fin ρ → ℤ) := Fintype.piFinset fun _ : Fin ρ ↦ Finset.Icc (-↑B) (↑B)
  let Rest := {i : Fin ρ // i ≠ i₀}
  let boxRest : Finset (Rest → ℤ) := Fintype.piFinset fun _ : Rest ↦ Finset.Icc (-↑B) (↑B)
  let proj : (Fin ρ → ℤ) → (Rest → ℤ) := fun z j ↦ z j.1
  let E : Finset (Fin ρ → ℤ) :=
    boxAll.filter fun z ↦ placeExpLinearMap ψ v (fun i ↦ (z i : ℝ)) ∈ J
  have hproj_maps : ∀ z ∈ E, proj z ∈ boxRest := by
    intro z hz
    have hz_box : z ∈ boxAll := (Finset.mem_filter.mp hz).1
    rw [Fintype.mem_piFinset] at hz_box ⊢
    exact fun j ↦ hz_box j.1
  have hE_fiber : E.card = ∑ z' ∈ boxRest, (E.filter fun z ↦ proj z = z').card :=
    Finset.card_eq_sum_card_fiberwise hproj_maps
  have hfiber_le : ∀ z' ∈ boxRest,
      ((E.filter fun z ↦ proj z = z').card : ℝ) ≤ K_L * (MeasureTheory.volume.real J + 1) := by
    intro z' _
    refine strip_coord_fiber_card_le ψ v i₀ hL_ne hJ hJ_bdd (E.filter fun z ↦ proj z = z')
      (fun _ hz ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2) ?_
    intro z₁ hz₁ z₂ hz₂ j hj
    exact congrFun ((Finset.mem_filter.mp hz₁).2.trans (Finset.mem_filter.mp hz₂).2.symm) ⟨j, hj⟩
  have hcard_Rest : Fintype.card Rest = ρ - 1 := by
    dsimp only [Rest]
    rw [Fintype.card_of_subtype (Finset.univ.erase i₀) fun i ↦ by simp [and_comm],
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  have hboxRest_card : (boxRest.card : ℝ) ≤ (3 * C_G * Y) ^ (ρ - 1) := by
    have hcard_eq : boxRest.card = (2 * B + 1) ^ (ρ - 1) := by
      dsimp only [boxRest]
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, hcard_Rest, Int.card_Icc]
      congr 1
      omega
    rw [hcard_eq, Nat.cast_pow]
    gcongr
    have hB : (B : ℝ) ≤ C_G * Y := Nat.floor_le hCY_nonneg
    have h2 : 2 ≤ C_G * Y := by nlinarith
    push_cast
    linarith
  have hvol_nonneg : 0 ≤ MeasureTheory.volume.real J := MeasureTheory.measureReal_nonneg
  have hE_le : (E.card : ℝ) ≤
      (3 * C_G * Y) ^ (ρ - 1) * (K_L * (MeasureTheory.volume.real J + 1)) := by
    rw [hE_fiber, Nat.cast_sum]
    calc (∑ z' ∈ boxRest, ((E.filter fun z ↦ proj z = z').card : ℝ))
        ≤ ∑ _z' ∈ boxRest, K_L * (MeasureTheory.volume.real J + 1) :=
          Finset.sum_le_sum hfiber_le
      _ = (boxRest.card : ℝ) * (K_L * (MeasureTheory.volume.real J + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * C_G * Y) ^ (ρ - 1) * (K_L * (MeasureTheory.volume.real J + 1)) :=
          mul_le_mul_of_nonneg_right hboxRest_card (by positivity)
  set strip : Set Γ := {g ∈ G | placeLog v (((g : Γ) : Fˣ) : F) ∈ J}
  set univTor : Finset (CommGroup.torsion Γ) := Finset.univ
  let encode : Γ → CommGroup.torsion Γ × (Fin ρ → ℤ) :=
    fun g ↦ (latticeTorsionPart ψ g, latticeExp ψ g)
  have hencode_inj : Function.Injective encode := latticeTorsionPart_prod_latticeExp_injective ψ
  have hmaps : encode '' strip ⊆ ↑(univTor ×ˢ E) := by
    rintro _ ⟨g, ⟨hgG, hgJ⟩, rfl⟩
    rw [Finset.coe_product, Set.mem_prod]
    refine ⟨Finset.mem_coe.mpr (Finset.mem_univ _), Finset.mem_coe.mpr ?_⟩
    rw [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro i
      dsimp only [encode]
      exact int_mem_Icc_floor_of_abs_le (hbox g hgG i)
    · dsimp only [encode]
      rw [placeExpLinearMap_latticeExp ψ v g]
      exact hgJ
  have hstrip_nat : strip.ncard ≤ Nat.card (CommGroup.torsion Γ) * E.card := by
    calc strip.ncard
        = (encode '' strip).ncard := (Set.ncard_image_of_injective strip hencode_inj).symm
      _ ≤ (↑(univTor ×ˢ E) : Set (CommGroup.torsion Γ × (Fin ρ → ℤ))).ncard :=
          Set.ncard_le_ncard hmaps (Finset.finite_toSet _)
      _ = Nat.card (CommGroup.torsion Γ) * E.card := by
          rw [Set.ncard_coe_finset, Finset.card_product, Finset.card_univ,
            Nat.card_eq_fintype_card]
  calc (strip.ncard : ℝ)
      ≤ (Nat.card (CommGroup.torsion Γ) : ℝ) * (E.card : ℝ) := by exact_mod_cast hstrip_nat
    _ ≤ (Nat.card (CommGroup.torsion Γ) : ℝ) *
          ((3 * C_G * Y) ^ (ρ - 1) * (K_L * (MeasureTheory.volume.real J + 1))) :=
        mul_le_mul_of_nonneg_left hE_le (Nat.cast_nonneg _)
    _ = C * Y ^ (ρ - 1) * (MeasureTheory.volume.real J + 1) := by
        simp only [C, mul_pow]
        ring

/-- Closed-interval specialization of the strip bound: for $a \le b$,
$|\{g \in G : \lambda_v(g) \in [a, b]\}| \le C Y^{\rho - 1} (b - a + 1)$. -/
theorem exists_strip_Icc_ncard_le {Γ : Subgroup Fˣ} {ρ : ℕ}
    (ψ : (Γ ⧸ CommGroup.torsion Γ) ≃* Multiplicative (Fin ρ → ℤ))
    {C_G : ℝ} (hCG : 1 ≤ C_G)
    {v : TauCeti.GlobalNumberFields.Place F} (hv : placeExpLinearMap ψ v ≠ 0) :
    ∃ C > 0, ∀ {c_G Y : ℝ}, 2 ≤ Y → ∀ {G : Set Γ}, IsMulLatticeSetAt ψ c_G C_G Y G →
      ∀ {a b : ℝ}, a ≤ b →
        ({g ∈ G | placeLog v (((g : Γ) : Fˣ) : F) ∈ Set.Icc a b}.ncard : ℝ) ≤
          C * Y ^ (ρ - 1) * (b - a + 1) := by
  obtain ⟨C, hC, hstrip⟩ := exists_strip_ncard_le ψ hCG hv
  refine ⟨C, hC, ?_⟩
  intro c_G Y hY G hG a b hab
  have h1 := hstrip hY hG Set.ordConnected_Icc (Metric.isBounded_Icc a b)
  rwa [Real.volume_real_Icc_of_le hab] at h1

end StripEstimate

end Papers.arxiv_2610_26737
