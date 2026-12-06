module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianira N. Alfarano, Rakhi Pratihar, Adrien
   Vinçotte, "Code distances of matrix rank-metric codes under Add-and-Remove transformations",
   arXiv:2610.03460 (v1), https://arxiv.org/abs/2610.03460. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_03460.Defs
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount

/-!
# Section 3: Subcode Distances under Add-and-Remove for General Matrix Codes

This module formalizes Section 3 of
*"Code distances of matrix rank-metric codes under Add-and-Remove transformations"*
(`arXiv:2610.03460v1`) by Gianira N. Alfarano, Rakhi Pratihar, and Adrien Vinçotte.

## Main Results

* `Papers.arxiv_2610_03460.subcodeDist_Cs_ge_subcodeDist_C` (Eq. (7)),
  `subcodeDist_D_ge_subcodeDist_Cs` (Eq. (8)),
  `subcodeDist_D_le_subcodeDist_Cs` (Eq. (9)),
  `subcodeDist_D_ge_subcodeDist_C` (Eq. (10)),
  `subcodeDist_D_le_subcodeDist_C` (Eq. (11)), and
  `prop_general_subcodeDist_bounds`: Proposition 5.
* `Papers.arxiv_2610_03460.delsarteDual_inf_A_eq_delsarteDual_inf_D`,
  `AddRemoveDecomposition.dual`, and `inAddRemove_delsarteDual`: Remark 6
  (Delsarte duality interchanges $\ell_s$ and $\ell_a$).
* `Papers.arxiv_2610_03460.subcodeDist_eq_of_const_on_Icc` and
  `subcodeDist_delsarteDual_eq_of_const_on_Icc`: Corollary 7.
-/

public section

namespace Papers.arxiv_2610_03460

open Module Matrix RankMetric

/-! ### Proposition 5: Subcode Distance Inequalities -/

section Primal

/-- Codimension intersection lower bound: if $E, U \le W$ and $U$ has codimension $\ell$ in $W$
($\dim_F(U) + \ell = \dim_F(W)$), then $\dim_F(E) \le \dim_F(E \cap U) + \ell$. -/
private lemma finrank_le_finrank_inf_add_codim
    {m n F : Type*} [Finite m] [Finite n] [Field F]
    {W E U : Submodule F (Matrix m n F)} {l : ℕ}
    (hE : E ≤ W) (hU : U ≤ W) (hcodim : Module.finrank F U + l = Module.finrank F W) :
    Module.finrank F E ≤ Module.finrank F (E ⊓ U : Submodule F (Matrix m n F)) + l := by
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq E U
  have hsup : Module.finrank F (E ⊔ U : Submodule F (Matrix m n F)) ≤ Module.finrank F W :=
    Submodule.finrank_mono (sup_le hE hU)
  omega

variable {m n F : Type*} [Finite m] [Fintype n] [Field F]

/-- **Proposition 5, Eq. (7)**: for
$\mathcal{D} = \mathcal{C}_s \oplus \mathcal{A} \in
\mathrm{AddRemove}(\mathcal{C}, \ell_a, \ell_s)$ and $1 \le i \le k - \ell_s$,
$$\alpha_i(\mathcal{C}_s) \ge \alpha_{i + \ell_s}(\mathcal{C}).$$ -/
theorem subcodeDist_Cs_ge_subcodeDist_C
    {C D : Submodule F (Matrix m n F)} {la ls : ℕ}
    (d : AddRemoveDecomposition C D la ls) {i : ℕ}
    (hi : 1 ≤ i) (hi_le : i ≤ Module.finrank F C - ls) :
    subcodeDist C (i + ls) ≤ subcodeDist d.Cs i := by
  have hls : ls ≤ Module.finrank F C := d.ls_le_finrank_C
  have hils : i + ls ≤ Module.finrank F C := by omega
  obtain ⟨E, hEC, hdimE, hdE⟩ :=
    exists_subcode_finrank_eq_and_minRankDist_eq_subcodeDist hils
  have hinf_ge : i ≤ Module.finrank F (E ⊓ d.Cs : Submodule F (Matrix m n F)) := by
    have h1 := finrank_le_finrank_inf_add_codim hEC d.Cs_le_C d.finrank_Cs_add_ls
    omega
  obtain ⟨W, hW_inf, hdimW⟩ :=
    Submodule.exists_le_and_finrank_eq (E ⊓ d.Cs) hinf_ge
  have hW_ne : W ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdimW
    omega
  have hW_E : W ≤ E := hW_inf.trans inf_le_left
  have hW_Cs : W ≤ d.Cs := hW_inf.trans inf_le_right
  calc subcodeDist C (i + ls)
    _ = minRankDist (E : Set (Matrix m n F)) := hdE.symm
    _ ≤ minRankDist (W : Set (Matrix m n F)) := minRankDist_anti hW_ne hW_E
    _ ≤ subcodeDist d.Cs i := minRankDist_le_subcodeDist_of_finrank_eq hW_Cs hdimW

omit [Finite m] in
/-- **Proposition 5, Eq. (8)**: for
$\mathcal{D} = \mathcal{C}_s \oplus \mathcal{A} \in
\mathrm{AddRemove}(\mathcal{C}, \ell_a, \ell_s)$ and $1 \le i \le k - \ell_s$,
$$\alpha_i(\mathcal{D}) \ge \alpha_i(\mathcal{C}_s).$$ -/
theorem subcodeDist_D_ge_subcodeDist_Cs
    {C D : Submodule F (Matrix m n F)} {la ls : ℕ}
    (d : AddRemoveDecomposition C D la ls) (i : ℕ) :
    subcodeDist d.Cs i ≤ subcodeDist D i :=
  subcodeDist_mono_subcode d.Cs_le_D i

/-- **Proposition 5, Eq. (9)**: for
$\mathcal{D} = \mathcal{C}_s \oplus \mathcal{A} \in
\mathrm{AddRemove}(\mathcal{C}, \ell_a, \ell_s)$ and $\ell_a < i \le k - \ell_s + \ell_a$,
$$\alpha_i(\mathcal{D}) \le \alpha_{i - \ell_a}(\mathcal{C}_s).$$ -/
theorem subcodeDist_D_le_subcodeDist_Cs
    {C D : Submodule F (Matrix m n F)} {la ls : ℕ}
    (d : AddRemoveDecomposition C D la ls) {i : ℕ}
    (hla : la < i) (hi_le : i ≤ Module.finrank F C - ls + la) :
    subcodeDist D i ≤ subcodeDist d.Cs (i - la) := by
  have hiD : i ≤ Module.finrank F D := d.finrank_D.symm ▸ hi_le
  obtain ⟨E, hED, hdimE, hdE⟩ :=
    exists_subcode_finrank_eq_and_minRankDist_eq_subcodeDist hiD
  set r := Module.finrank F (E ⊓ d.Cs : Submodule F (Matrix m n F))
  have hr_ge : i - la ≤ r := by
    have h1 := finrank_le_finrank_inf_add_codim hED d.Cs_le_D
      d.finrank_D_eq_finrank_Cs_add_la.symm
    omega
  have hr_le : r ≤ Module.finrank F d.Cs :=
    Submodule.finrank_mono inf_le_right
  have hila_pos : 1 ≤ i - la := by omega
  have hinf_ne : (E ⊓ d.Cs : Submodule F (Matrix m n F)) ≠ ⊥ := by
    intro hbot
    have hr0 : r = 0 := by dsimp [r]; rw [hbot, finrank_bot]
    omega
  calc subcodeDist D i
    _ = minRankDist (E : Set (Matrix m n F)) := hdE.symm
    _ ≤ minRankDist ((E ⊓ d.Cs : Submodule F (Matrix m n F)) : Set (Matrix m n F)) :=
      minRankDist_anti hinf_ne inf_le_left
    _ ≤ subcodeDist d.Cs r :=
      minRankDist_le_subcodeDist_of_finrank_eq inf_le_right rfl
    _ ≤ subcodeDist d.Cs (i - la) :=
      subcodeDist_anti_index hila_pos hr_ge hr_le

/-- **Proposition 5, Eq. (10)**: for
$\mathcal{D} = \mathcal{C}_s \oplus \mathcal{A} \in
\mathrm{AddRemove}(\mathcal{C}, \ell_a, \ell_s)$ and $1 \le i \le k - \ell_s$,
$$\alpha_i(\mathcal{D}) \ge \alpha_{i + \ell_s}(\mathcal{C}).$$ -/
theorem subcodeDist_D_ge_subcodeDist_C
    {C D : Submodule F (Matrix m n F)} {la ls : ℕ}
    (d : AddRemoveDecomposition C D la ls) {i : ℕ}
    (hi : 1 ≤ i) (hi_le : i ≤ Module.finrank F C - ls) :
    subcodeDist C (i + ls) ≤ subcodeDist D i :=
  (subcodeDist_Cs_ge_subcodeDist_C d hi hi_le).trans (subcodeDist_D_ge_subcodeDist_Cs d i)

/-- `InAddRemove` version of Eq. (10). -/
theorem subcodeDist_ge_of_inAddRemove
    {C D : Submodule F (Matrix m n F)} {la ls : ℕ}
    (h : InAddRemove C la ls D) {i : ℕ}
    (hi : 1 ≤ i) (hi_le : i ≤ Module.finrank F C - ls) :
    subcodeDist C (i + ls) ≤ subcodeDist D i := by
  rcases h with ⟨d⟩
  exact subcodeDist_D_ge_subcodeDist_C d hi hi_le

/-- **Proposition 5, Eq. (11)**: for
$\mathcal{D} = \mathcal{C}_s \oplus \mathcal{A} \in
\mathrm{AddRemove}(\mathcal{C}, \ell_a, \ell_s)$ and $\ell_a < i \le k - \ell_s + \ell_a$,
$$\alpha_i(\mathcal{D}) \le \alpha_{i - \ell_a}(\mathcal{C}).$$ -/
theorem subcodeDist_D_le_subcodeDist_C
    {C D : Submodule F (Matrix m n F)} {la ls : ℕ}
    (d : AddRemoveDecomposition C D la ls) {i : ℕ}
    (hla : la < i) (hi_le : i ≤ Module.finrank F C - ls + la) :
    subcodeDist D i ≤ subcodeDist C (i - la) :=
  (subcodeDist_D_le_subcodeDist_Cs d hla hi_le).trans
    (subcodeDist_mono_subcode d.Cs_le_C (i - la))

/-- `InAddRemove` version of Eq. (11). -/
theorem subcodeDist_le_of_inAddRemove
    {C D : Submodule F (Matrix m n F)} {la ls : ℕ}
    (h : InAddRemove C la ls D) {i : ℕ}
    (hla : la < i) (hi_le : i ≤ Module.finrank F C - ls + la) :
    subcodeDist D i ≤ subcodeDist C (i - la) := by
  rcases h with ⟨d⟩
  exact subcodeDist_D_le_subcodeDist_C d hla hi_le

/-- **Proposition 5**: complete five-inequality summary of subcode
distance bounds under Add-and-Remove transformations. -/
theorem prop_general_subcodeDist_bounds
    {C D : Submodule F (Matrix m n F)} {la ls : ℕ}
    (d : AddRemoveDecomposition C D la ls) :
    (∀ i, 1 ≤ i → i ≤ Module.finrank F C - ls →
      subcodeDist C (i + ls) ≤ subcodeDist d.Cs i) ∧
    (∀ i, 1 ≤ i → i ≤ Module.finrank F C - ls →
      subcodeDist d.Cs i ≤ subcodeDist D i) ∧
    (∀ i, la < i → i ≤ Module.finrank F C - ls + la →
      subcodeDist D i ≤ subcodeDist d.Cs (i - la)) ∧
    (∀ i, 1 ≤ i → i ≤ Module.finrank F C - ls →
      subcodeDist C (i + ls) ≤ subcodeDist D i) ∧
    (∀ i, la < i → i ≤ Module.finrank F C - ls + la →
      subcodeDist D i ≤ subcodeDist C (i - la)) :=
  ⟨fun _ hi hle ↦ subcodeDist_Cs_ge_subcodeDist_C d hi hle,
   fun i _ _ ↦ subcodeDist_D_ge_subcodeDist_Cs d i,
   fun _ hla hle ↦ subcodeDist_D_le_subcodeDist_Cs d hla hle,
   fun _ hi hle ↦ subcodeDist_D_ge_subcodeDist_C d hi hle,
   fun _ hla hle ↦ subcodeDist_D_le_subcodeDist_C d hla hle⟩

/-! ### Corollary 7 (Primal): Constant-Interval Subcode Distances -/

/-- **Corollary 7**: let
$\mathcal{D} = \mathcal{C}_s \oplus \mathcal{A} \in
\mathrm{AddRemove}(\mathcal{C}, \ell_a, \ell_s)$ and $\ell_a < i \le k - \ell_s$. If the
subcode distances of $\mathcal{C}$ with indices in $[i - \ell_a, i + \ell_s]$ are all equal to $v$,
then $\alpha_i(\mathcal{D}) = v$. -/
theorem subcodeDist_eq_of_const_on_Icc
    {C D : Submodule F (Matrix m n F)} {la ls : ℕ}
    (h : InAddRemove C la ls D) {i v : ℕ}
    (hla : la < i) (hi_le : i ≤ Module.finrank F C - ls)
    (hconst : ∀ j ∈ Set.Icc (i - la) (i + ls), subcodeDist C j = v) :
    subcodeDist D i = v := by
  have hi_pos : 1 ≤ i := by omega
  have hi_upper : i ≤ Module.finrank F C - ls + la := by omega
  have hlow : v ≤ subcodeDist D i := by
    rw [← hconst (i + ls) ⟨by omega, le_rfl⟩]
    exact subcodeDist_ge_of_inAddRemove h hi_pos hi_le
  have hhigh : subcodeDist D i ≤ v := by
    rw [← hconst (i - la) ⟨le_rfl, by omega⟩]
    exact subcodeDist_le_of_inAddRemove h hla hi_upper
  exact le_antisymm hhigh hlow

end Primal

/-! ### Remark 6: Delsarte Duality and Add-and-Remove -/

/-- Remark 6: for $\mathcal{D} = \mathcal{C}_s \oplus \mathcal{A} \in
\mathrm{AddRemove}(\mathcal{C}, \ell_a, \ell_s)$,
$\dim_{\mathbb{F}_q}(\mathcal{C} + \mathcal{D}) = \dim_{\mathbb{F}_q}(\mathcal{C}) + \ell_a$
because $\mathcal{C} \cap \mathcal{D} = \mathcal{C}_s$. -/
theorem finrank_sup_eq_add_la {m n F : Type*} [Finite m] [Finite n] [Field F]
    {C D : Submodule F (Matrix m n F)} {la ls : ℕ}
    (d : AddRemoveDecomposition C D la ls) :
    Module.finrank F (C ⊔ D : Submodule F (Matrix m n F)) = Module.finrank F C + la := by
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq C D
  rw [d.inf_eq_Cs, d.finrank_D_eq_finrank_Cs_add_la] at hmod
  omega

section Duality

variable {m n F : Type*} [Fintype m] [Fintype n] [Field F]

/-- Remark 6: $\mathcal{C}^\perp \cap \mathcal{D}^\perp = (\mathcal{C} + \mathcal{D})^\perp$. -/
theorem delsarteDual_inf_eq_delsarteDual_sup (C D : Submodule F (Matrix m n F)) :
    delsarteDual C ⊓ delsarteDual D = delsarteDual (C ⊔ D) :=
  (delsarteDual_sup C D).symm

/-- Remark 6: $\mathcal{C}^\perp \cap \mathcal{D}^\perp$ has codimension $\ell_a$ in
$\mathcal{C}^\perp$. -/
theorem finrank_delsarteDual_inf_add_la
    {C D : Submodule F (Matrix m n F)} {la ls : ℕ}
    (d : AddRemoveDecomposition C D la ls) :
    Module.finrank F (delsarteDual C ⊓ delsarteDual D : Submodule F (Matrix m n F)) + la =
      Module.finrank F (delsarteDual C) := by
  rw [delsarteDual_inf_eq_delsarteDual_sup]
  have h1 := finrank_add_finrank_delsarteDual (C ⊔ D)
  have h2 := finrank_add_finrank_delsarteDual C
  have h3 := finrank_sup_eq_add_la d
  omega

/-- Remark 6: $\mathcal{C}^\perp \cap \mathcal{D}^\perp$ has codimension $\ell_s$ in
$\mathcal{D}^\perp$. -/
theorem finrank_delsarteDual_inf_add_ls
    {C D : Submodule F (Matrix m n F)} {la ls : ℕ}
    (d : AddRemoveDecomposition C D la ls) :
    Module.finrank F (delsarteDual C ⊓ delsarteDual D : Submodule F (Matrix m n F)) + ls =
      Module.finrank F (delsarteDual D) := by
  rw [delsarteDual_inf_eq_delsarteDual_sup]
  have h1 := finrank_add_finrank_delsarteDual (C ⊔ D)
  have h2 := finrank_add_finrank_delsarteDual D
  have h3 := finrank_sup_eq_add_la d
  have h4 := d.finrank_Cs_add_ls
  have h5 := d.finrank_D_eq_finrank_Cs_add_la
  omega

/-- Remark 6: $\mathcal{E} := \mathcal{C}^\perp \cap \mathcal{A}^\perp =
\mathcal{C}^\perp \cap \mathcal{D}^\perp$ because $\mathcal{C}^\perp \le \mathcal{C}_s^\perp$
and $\mathcal{D} = \mathcal{C}_s \oplus \mathcal{A}$. -/
theorem delsarteDual_inf_A_eq_delsarteDual_inf_D
    {C D : Submodule F (Matrix m n F)} {la ls : ℕ}
    (d : AddRemoveDecomposition C D la ls) :
    delsarteDual C ⊓ delsarteDual d.A = delsarteDual C ⊓ delsarteDual D := by
  have hD : delsarteDual D = delsarteDual d.Cs ⊓ delsarteDual d.A := by
    rw [← delsarteDual_sup, d.sup_eq_D]
  have hle : delsarteDual C ≤ delsarteDual d.Cs := fun Y hY ↦
    mem_delsarteDual_iff.mpr fun X hX ↦ mem_delsarteDual_iff.mp hY X (d.Cs_le_C hX)
  rw [hD, ← inf_assoc, inf_of_le_left hle]

/-- **Remark 6 (explicit decomposition)**: every
`AddRemoveDecomposition C D la ls` induces a dual `AddRemoveDecomposition (delsarteDual C)
(delsarteDual D) ls la` with kept subcode
$\mathcal{E} = \mathcal{C}^\perp \cap \mathcal{D}^\perp =
\mathcal{C}^\perp \cap \mathcal{A}^\perp$. -/
@[nolint defsWithUnderscore]
noncomputable def AddRemoveDecomposition.dual
    {C D : Submodule F (Matrix m n F)} {la ls : ℕ}
    (d : AddRemoveDecomposition C D la ls) :
    AddRemoveDecomposition (delsarteDual C) (delsarteDual D) ls la :=
  addRemoveDecompositionOfCodim
    (finrank_delsarteDual_inf_add_la d)
    (finrank_delsarteDual_inf_add_ls d)

@[simp, grind =]
theorem AddRemoveDecomposition.dual_Cs
    {C D : Submodule F (Matrix m n F)} {la ls : ℕ}
    (d : AddRemoveDecomposition C D la ls) :
    d.dual.Cs = delsarteDual C ⊓ delsarteDual D := by rfl

theorem AddRemoveDecomposition.dual_Cs_eq_inf_delsarteDual_A
    {C D : Submodule F (Matrix m n F)} {la ls : ℕ}
    (d : AddRemoveDecomposition C D la ls) :
    d.dual.Cs = delsarteDual C ⊓ delsarteDual d.A := by
  rw [d.dual_Cs, delsarteDual_inf_A_eq_delsarteDual_inf_D]

/-- **Remark 6**: if
$\mathcal{D} \in \mathrm{AddRemove}(\mathcal{C}, \ell_a, \ell_s)$, then
$\mathcal{D}^\perp \in \mathrm{AddRemove}(\mathcal{C}^\perp, \ell_s, \ell_a)$. -/
theorem inAddRemove_delsarteDual
    {C D : Submodule F (Matrix m n F)} {la ls : ℕ}
    (h : InAddRemove C la ls D) :
    InAddRemove (delsarteDual C) ls la (delsarteDual D) := by
  rcases h with ⟨d⟩
  exact ⟨d.dual⟩

/-- **Corollary 7 (Dual statement)**: by Remark 6,
if $\mathcal{D} \in
\mathrm{AddRemove}(\mathcal{C}, \ell_a, \ell_s)$, $\ell_s < i \le
\dim_{\mathbb{F}_q}(\mathcal{C}^\perp) - \ell_a$, and the subcode distances of
$\mathcal{C}^\perp$ on $[i - \ell_s, i + \ell_a]$ are all equal to $v$, then
$\alpha_i(\mathcal{D}^\perp) = v$. -/
theorem subcodeDist_delsarteDual_eq_of_const_on_Icc
    {C D : Submodule F (Matrix m n F)} {la ls : ℕ}
    (h : InAddRemove C la ls D) {i v : ℕ}
    (hls : ls < i) (hi_le : i ≤ Module.finrank F (delsarteDual C) - la)
    (hconst : ∀ j ∈ Set.Icc (i - ls) (i + la), subcodeDist (delsarteDual C) j = v) :
    subcodeDist (delsarteDual D) i = v :=
  subcodeDist_eq_of_const_on_Icc (inAddRemove_delsarteDual h) hls hi_le hconst

end Duality

end Papers.arxiv_2610_03460
