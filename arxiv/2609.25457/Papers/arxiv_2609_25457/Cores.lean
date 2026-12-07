module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cellarosi, "Density of large
   holes among power-free lattice points", arXiv:2609.25457 (v2),
   https://arxiv.org/abs/2609.25457v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.PiLex
public import Papers.arxiv_2609_25457.LatticeWindow

/-!
# Cores, Deep Points, Representatives, and Density Hierarchy

Formalizes lexicographic minima, component inradius, $R$-cores, $R$-deep points, representatives
of finite $R$-large components and finite components of deep points, and the density hierarchy
$\lambda_{d,r,q}(R) \le \kappa_{d,r,q}(R) \le \eta_{d,r,q}(R)$ from Section 1 of Francesco
Cellarosi, *Density of large holes among power-free lattice points* (`arXiv:2609.25457v2`,
`power_free_lattice_holes_v56.tex`), under standard Lean axioms.

## Main declarations

- `lexMin`, `lexMin_mem`, `lexMin_le`, `lexMin_eq_iff`: lexicographically least element of a
  nonempty finite subset of $\mathbb{Z}^d$.
- `componentInrad`, `coreSet`, `mem_coreSet_iff_dist_gt`, `mem_coreSet_iff_window_subset_W`,
  `inrad_gt_iff_core_nonempty`: inradius and $R$-cores of components of $\mathcal{W}_{d,r}$.
- `repSet`, `deepSet`, `deepRepSet`, `repDensity`, `deepRepDensity`, `deepDensity`:
  representative and deep-point sets and densities.
- `coreSet_eq_inter_deepSet`, `repSet_subset_deepRepSet`, `deepRepSet_subset_deepSet`,
  `repDensity_le_deepRepDensity`, `deepRepDensity_le_deepDensity`: core decomposition and density
  hierarchy.

## Source correspondence

`power_free_lattice_holes_v56.tex`:
- `\label{def:representatives}`: `lexMin`,
  `componentInrad`, `coreSet`, `mem_coreSet_iff_dist_gt`, `mem_coreSet_iff_window_subset_W`,
  `inrad_gt_iff_core_nonempty`, `repSet`, `repDensity`.
- `\label{def:deep}`:
  `deepSet`, `deepDensity`, `deepRepSet`, `deepRepDensity`.
- `\label{rk:core(H)=HcapC}`: `coreSet_eq_inter_deepSet`.
- `\label{eq:density-hierarchy}`: `repDensity_le_deepRepDensity`, `deepRepDensity_le_deepDensity`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_25457

open Filter Finset
open scoped ENNReal

/-! ### Lexicographic minimum, inradius, cores, deep points, and representatives -/

section CoresAndDeep

/-- The lexicographically least element of a nonempty finite set $S \subseteq \mathbb{Z}^d$. -/
noncomputable def lexMin {d : ℕ} (S : Set (Fin d → ℤ)) (hfin : S.Finite) (hne : S.Nonempty) :
    Fin d → ℤ :=
  ofLex ((hfin.toFinset.image toLex).min' (by
    obtain ⟨x, hx⟩ := hne; exact ⟨toLex x, mem_image_of_mem _ (hfin.mem_toFinset.mpr hx)⟩))

theorem lexMin_def {d : ℕ} (S : Set (Fin d → ℤ)) (hfin : S.Finite) (hne : S.Nonempty) :
    lexMin S hfin hne = ofLex ((hfin.toFinset.image toLex).min' (by
      obtain ⟨x, hx⟩ := hne; exact ⟨toLex x, mem_image_of_mem _ (hfin.mem_toFinset.mpr hx)⟩)) :=
  rfl

/-- The lexicographical minimum lies in the set $S$. -/
theorem lexMin_mem {d : ℕ} {S : Set (Fin d → ℤ)} (hfin : S.Finite) (hne : S.Nonempty) :
    lexMin S hfin hne ∈ S := by
  let T : Finset (Lex (Fin d → ℤ)) := hfin.toFinset.image toLex
  have hT : T.Nonempty := by
    obtain ⟨x, hx⟩ := hne; exact ⟨toLex x, mem_image_of_mem _ (hfin.mem_toFinset.mpr hx)⟩
  obtain ⟨y, hy, hy_eq⟩ := mem_image.mp (Finset.min'_mem T hT)
  have heq : lexMin S hfin hne = y := by rw [lexMin_def, ← hy_eq, ofLex_toLex]
  exact heq ▸ hfin.mem_toFinset.mp hy

/-- The lexicographical minimum is less than or equal to every element of $S$. -/
theorem lexMin_le {d : ℕ} {S : Set (Fin d → ℤ)} (hfin : S.Finite) (hne : S.Nonempty)
    {x : Fin d → ℤ} (hx : x ∈ S) : toLex (lexMin S hfin hne) ≤ toLex x := by
  let T : Finset (Lex (Fin d → ℤ)) := hfin.toFinset.image toLex
  have hT : T.Nonempty := by
    obtain ⟨y, hy⟩ := hne; exact ⟨toLex y, mem_image_of_mem _ (hfin.mem_toFinset.mpr hy)⟩
  simpa [lexMin_def, toLex_ofLex] using
    Finset.min'_le T _ (mem_image_of_mem _ (hfin.mem_toFinset.mpr hx))

theorem lexMin_eq_iff {d : ℕ} {S : Set (Fin d → ℤ)} (hfin : S.Finite) (hne : S.Nonempty)
    {x : Fin d → ℤ} : x = lexMin S hfin hne ↔ x ∈ S ∧ ∀ y ∈ S, toLex x ≤ toLex y := by
  refine ⟨by rintro rfl; exact ⟨lexMin_mem hfin hne, fun y hy ↦ lexMin_le hfin hne hy⟩, ?_⟩
  rintro ⟨hx, hmin⟩
  exact toLex.injective (le_antisymm (hmin _ (lexMin_mem hfin hne)) (lexMin_le hfin hne hx))

/-- The $\ell_q$-inradius
$\mathrm{inrad}_q(H) = \sup_{h \in H} \mathrm{dist}_q(h, \mathcal{V}_{d,r})$
of a connected component $H$ of $\mathcal{W}_{d,r}$. -/
noncomputable def componentInrad (d r : ℕ) (q : ℝ≥0∞)
    (H : (inducedLatticeGraph (nonRFreeSet d r)).ConnectedComponent) : ℝ :=
  sSup ((fun h : nonRFreeSet d r ↦ lqSetDist d q h.1 (rFreeSet d r)) '' H.supp)

theorem componentInrad_def (d r : ℕ) (q : ℝ≥0∞)
    (H : (inducedLatticeGraph (nonRFreeSet d r)).ConnectedComponent) :
    componentInrad d r q H =
      sSup ((fun h : nonRFreeSet d r ↦ lqSetDist d q h.1 (rFreeSet d r)) '' H.supp) := rfl

/-- The $R$-core $\mathrm{Core}_{q,R}(H) = \{h \in H : h + P_{d,q}(R) \subseteq H\}$ of a
connected component $H$ of $\mathcal{W}_{d,r}$. -/
noncomputable def coreSet (d r : ℕ) (q : ℝ≥0∞) (R : ℝ)
    (H : (inducedLatticeGraph (nonRFreeSet d r)).ConnectedComponent) : Set (Fin d → ℤ) :=
  {h | h ∈ Subtype.val '' H.supp ∧ (fun n ↦ h + n) '' window d q R ⊆ Subtype.val '' H.supp}

theorem coreSet_def (d r : ℕ) (q : ℝ≥0∞) (R : ℝ)
    (H : (inducedLatticeGraph (nonRFreeSet d r)).ConnectedComponent) :
    coreSet d r q R H =
      {h | h ∈ Subtype.val '' H.supp ∧ (fun n ↦ h + n) '' window d q R ⊆ Subtype.val '' H.supp} :=
  rfl

theorem mem_coreSet_iff {d r : ℕ} {q : ℝ≥0∞} {R : ℝ}
    {H : (inducedLatticeGraph (nonRFreeSet d r)).ConnectedComponent} {h : Fin d → ℤ} :
    h ∈ coreSet d r q R H ↔
      h ∈ Subtype.val '' H.supp ∧ (fun n ↦ h + n) '' window d q R ⊆ Subtype.val '' H.supp :=
  Iff.rfl

theorem coreSet_subset_verts (d r : ℕ) (q : ℝ≥0∞) (R : ℝ)
    (H : (inducedLatticeGraph (nonRFreeSet d r)).ConnectedComponent) :
    coreSet d r q R H ⊆ Subtype.val '' H.supp := fun _ hx ↦ hx.1

/-- Equivalence between $h + P_{d,q}(R) \subseteq H$ and
$h + P_{d,q}(R) \subseteq \mathcal{W}_{d,r}$ for $h \in H$ ($1 \le q \le \infty$, $R \ge 0$). -/
theorem mem_coreSet_iff_window_subset_W {d r : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R)
    {H : (inducedLatticeGraph (nonRFreeSet d r)).ConnectedComponent} {h : Fin d → ℤ}
    (hh : h ∈ Subtype.val '' H.supp) :
    h ∈ coreSet d r q R H ↔ (fun n ↦ h + n) '' window d q R ⊆ nonRFreeSet d r := by
  rw [mem_coreSet_iff]
  refine ⟨fun ⟨_, hsub⟩ _ hn ↦ by obtain ⟨v, _, rfl⟩ := hsub hn; exact v.2, fun hsub ↦ ⟨hh, ?_⟩⟩
  obtain ⟨⟨h₀, hh₀⟩, hh₀_supp, rfl⟩ := hh
  rintro _ ⟨n, hn, rfl⟩
  let φ : inducedLatticeGraph (window d q R) →g inducedLatticeGraph (nonRFreeSet d r) :=
    { toFun := fun v ↦ ⟨h₀ + v.1, hsub ⟨v.1, v.2, rfl⟩⟩
      map_rel' := fun {u v} huv ↦ by
        rw [inducedLatticeGraph_adj, latticeGraph_adj_def] at huv ⊢
        simpa [add_sub_add_left_eq_sub] using huv }
  have hreach : (inducedLatticeGraph (nonRFreeSet d r)).Reachable
      ⟨h₀ + n, hsub ⟨n, hn, rfl⟩⟩ ⟨h₀, hh₀⟩ := by
    have hcon := window_preconnected hq hR ⟨n, hn⟩ ⟨0, zero_mem_windowFinset hR⟩
    simpa [φ, add_zero] using hcon.map φ
  refine ⟨⟨h₀ + n, hsub ⟨n, hn, rfl⟩⟩, ?_, rfl⟩
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hh₀_supp ⊢
  exact (SimpleGraph.ConnectedComponent.sound hreach).trans hh₀_supp

/-- Equivalence between $h \in \mathrm{Core}_{q,R}(H)$ and
$\mathrm{dist}_q(h, \mathcal{V}_{d,r}) > R$ for $h \in H$ ($d, r \ge 1$, $1 \le q \le \infty$,
$R \ge 0$). -/
theorem mem_coreSet_iff_dist_gt {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {R : ℝ} (hR : 0 ≤ R) {H : (inducedLatticeGraph (nonRFreeSet d r)).ConnectedComponent}
    {h : Fin d → ℤ} (hh : h ∈ Subtype.val '' H.supp) :
    h ∈ coreSet d r q R H ↔ R < lqSetDist d q h (rFreeSet d r) := by
  rw [mem_coreSet_iff_window_subset_W hq hR hh, lqSetDist_gt_iff hq (rFreeSet_nonempty hd hr)]
  constructor
  · intro hsub v hv; by_contra hle; push Not at hle
    have hn_mem : v - h ∈ window d q R := by
      rw [mem_window_iff hq]
      have heq : (fun i : Fin d ↦ ((v - h) i : ℝ)) = -(fun i : Fin d ↦ (h i : ℝ) - v i) := by
        ext i; simp
      rwa [heq, lqNorm_neg]
    exact hv (by simpa [add_sub_cancel] using hsub ⟨v - h, hn_mem, rfl⟩)
  · rintro hall _ ⟨n, hn, rfl⟩
    rw [mem_window_iff hq] at hn; by_contra hnotW
    have hlt := hall (h + n) hnotW
    have hdist : lqDist d q h (h + n) = lqNorm d q (fun i ↦ (n i : ℝ)) := by
      rw [lqDist_def, ← lqNorm_neg]; congr 1 with i; simp
    rw [hdist] at hlt; exact (hlt.trans_le hn).false

/-- A finite component $H$ of $\mathcal{W}_{d,r}$ has $\mathrm{inrad}_q(H) > R$ iff its
$R$-core is nonempty ($d, r \ge 1$, $1 \le q \le \infty$, $R \ge 0$). -/
theorem inrad_gt_iff_core_nonempty {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {R : ℝ} (hR : 0 ≤ R) {H : (inducedLatticeGraph (nonRFreeSet d r)).ConnectedComponent}
    (hfin : H.supp.Finite) :
    R < componentInrad d r q H ↔ (coreSet d r q R H).Nonempty := by
  rw [componentInrad, lt_csSup_iff (hfin.image _).bddAbove (H.nonempty_supp.image _)]
  exact ⟨fun ⟨_, ⟨h, hh, rfl⟩, hgt⟩ ↦
      ⟨h.1, (mem_coreSet_iff_dist_gt hd hr hq hR ⟨h, hh, rfl⟩).mpr hgt⟩,
    fun ⟨_, hh⟩ ↦ by
      obtain ⟨h', hh', rfl⟩ := hh.1
      exact ⟨_, ⟨h', hh', rfl⟩, (mem_coreSet_iff_dist_gt hd hr hq hR ⟨h', hh', rfl⟩).mp hh⟩⟩

/-- The set $\mathcal{S}_{d,r,q}(R)$ of representatives of finite $R$-large components of
$\mathcal{W}_{d,r}$. -/
noncomputable def repSet (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) : Set (Fin d → ℤ) :=
  {x | ∃ (H : (inducedLatticeGraph (nonRFreeSet d r)).ConnectedComponent)
      (hfin : H.supp.Finite) (hne : (coreSet d r q R H).Nonempty),
      x = lexMin (coreSet d r q R H)
        ((hfin.image Subtype.val).subset (coreSet_subset_verts d r q R H)) hne}

/-- The set $\mathcal{C}_{d,r,q}(R) =
\{x \in \mathbb{Z}^d : x + P_{d,q}(R) \subseteq \mathcal{W}_{d,r}\}$ of $R$-deep points. -/
noncomputable def deepSet (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) : Set (Fin d → ℤ) :=
  {x | (fun n ↦ x + n) '' window d q R ⊆ nonRFreeSet d r}

/-- The set $\mathcal{S}^{\mathrm{deep}}_{d,r,q}(R)$ of representatives of finite components of
$\mathcal{C}_{d,r,q}(R)$. -/
noncomputable def deepRepSet (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) : Set (Fin d → ℤ) :=
  {x | ∃ (K : (inducedLatticeGraph (deepSet d r q R)).ConnectedComponent)
      (hfin : K.supp.Finite),
      x = lexMin (Subtype.val '' K.supp) (hfin.image Subtype.val)
        (K.nonempty_supp.image Subtype.val)}

theorem repSet_def (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) : repSet d r q R =
    {x | ∃ (H : (inducedLatticeGraph (nonRFreeSet d r)).ConnectedComponent)
        (hfin : H.supp.Finite) (hne : (coreSet d r q R H).Nonempty),
        x = lexMin (coreSet d r q R H)
          ((hfin.image Subtype.val).subset (coreSet_subset_verts d r q R H)) hne} := rfl

theorem deepSet_def (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) :
    deepSet d r q R = {x | (fun n ↦ x + n) '' window d q R ⊆ nonRFreeSet d r} := rfl

theorem deepRepSet_def (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) : deepRepSet d r q R =
    {x | ∃ (K : (inducedLatticeGraph (deepSet d r q R)).ConnectedComponent)
        (hfin : K.supp.Finite), x = lexMin (Subtype.val '' K.supp)
        (hfin.image Subtype.val) (K.nonempty_supp.image Subtype.val)} := rfl

@[grind =]
theorem mem_deepSet_iff {d r : ℕ} {q : ℝ≥0∞} {R : ℝ} {x : Fin d → ℤ} :
    x ∈ deepSet d r q R ↔ (fun n ↦ x + n) '' window d q R ⊆ nonRFreeSet d r := Iff.rfl

theorem mem_deepSet_iff_forall {d r : ℕ} {q : ℝ≥0∞} {R : ℝ} {x : Fin d → ℤ} :
    x ∈ deepSet d r q R ↔ ∀ n ∈ window d q R, x + n ∈ nonRFreeSet d r :=
  ⟨fun h _ hn ↦ h ⟨_, hn, rfl⟩, fun h _ ⟨_, hn, hy⟩ ↦ hy ▸ h _ hn⟩

theorem mem_repSet_iff {d r : ℕ} {q : ℝ≥0∞} {R : ℝ} {x : Fin d → ℤ} :
    x ∈ repSet d r q R ↔
      ∃ H : (inducedLatticeGraph (nonRFreeSet d r)).ConnectedComponent,
        H.supp.Finite ∧ x ∈ coreSet d r q R H ∧
          ∀ y ∈ coreSet d r q R H, toLex x ≤ toLex y :=
  ⟨fun ⟨H, hfin, hne, hx⟩ ↦ ⟨H, hfin, hx ▸ lexMin_mem _ hne, fun _ hy ↦ hx ▸ lexMin_le _ hne hy⟩,
    fun ⟨H, hfin, hx, hmin⟩ ↦ ⟨H, hfin, ⟨x, hx⟩, (lexMin_eq_iff _ ⟨x, hx⟩).mpr ⟨hx, hmin⟩⟩⟩

theorem mem_deepRepSet_iff {d r : ℕ} {q : ℝ≥0∞} {R : ℝ} {x : Fin d → ℤ} :
    x ∈ deepRepSet d r q R ↔
      ∃ K : (inducedLatticeGraph (deepSet d r q R)).ConnectedComponent,
        K.supp.Finite ∧ x ∈ Subtype.val '' K.supp ∧
          ∀ y ∈ Subtype.val '' K.supp, toLex x ≤ toLex y :=
  ⟨fun ⟨K, hfin, hx⟩ ↦ ⟨K, hfin, hx ▸ lexMin_mem _ _, fun _ hy ↦ hx ▸ lexMin_le _ _ hy⟩,
    fun ⟨K, hfin, hx, hmin⟩ ↦ ⟨K, hfin, (lexMin_eq_iff _ _).mpr ⟨hx, hmin⟩⟩⟩

theorem deepSet_subset_nonRFreeSet {d r : ℕ} {q : ℝ≥0∞} {R : ℝ} (hR : 0 ≤ R) :
    deepSet d r q R ⊆ nonRFreeSet d r := fun _ hx ↦ by
  simpa using hx ⟨0, zero_mem_windowFinset hR, rfl⟩

/-- The representative density $\lambda_{d,r,q}(R) = \mathrm{dens}(\mathcal{S}_{d,r,q}(R))$. -/
noncomputable def repDensity (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) : ℝ := latDensity d (repSet d r q R)

/-- The deep-representative density
$\kappa_{d,r,q}(R) = \mathrm{dens}(\mathcal{S}^{\mathrm{deep}}_{d,r,q}(R))$. -/
noncomputable def deepRepDensity (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) : ℝ :=
  latDensity d (deepRepSet d r q R)

/-- The deep-point density $\eta_{d,r,q}(R) = \mathrm{dens}(\mathcal{C}_{d,r,q}(R))$. -/
noncomputable def deepDensity (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) : ℝ := latDensity d (deepSet d r q R)

theorem repDensity_def (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) :
    repDensity d r q R = latDensity d (repSet d r q R) := rfl

theorem deepRepDensity_def (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) :
    deepRepDensity d r q R = latDensity d (deepRepSet d r q R) := rfl

theorem deepDensity_def (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) :
    deepDensity d r q R = latDensity d (deepSet d r q R) := rfl

/-- For any component $H$ of $\mathcal{W}_{d,r}$,
$\mathrm{Core}_{q,R}(H) = H \cap \mathcal{C}_{d,r,q}(R)$ ($1 \le q \le \infty$, $R \ge 0$). -/
theorem coreSet_eq_inter_deepSet {d r : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R)
    (H : (inducedLatticeGraph (nonRFreeSet d r)).ConnectedComponent) :
    coreSet d r q R H = (Subtype.val '' H.supp) ∩ deepSet d r q R := by
  ext h
  exact ⟨fun hh ↦ ⟨hh.1, (mem_coreSet_iff_window_subset_W hq hR hh.1).mp hh⟩,
    fun ⟨hhH, hhC⟩ ↦ (mem_coreSet_iff_window_subset_W hq hR hhH).mpr hhC⟩

theorem repSet_subset_deepRepSet {d r : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R) :
    repSet d r q R ⊆ deepRepSet d r q R := by
  intro x hx; rw [mem_repSet_iff] at hx
  obtain ⟨H, hfinH, hxCore, hminCore⟩ := hx
  have hxinter : x ∈ (Subtype.val '' H.supp) ∩ deepSet d r q R := by
    rwa [← coreSet_eq_inter_deepSet hq hR H]
  obtain ⟨⟨x₀, hx₀W⟩, hx₀H, rfl⟩ := hxinter.1
  let K := (inducedLatticeGraph (deepSet d r q R)).connectedComponentMk ⟨x₀, hxinter.2⟩
  have hsub_W := deepSet_subset_nonRFreeSet (d := d) (r := r) (q := q) hR
  let ι : inducedLatticeGraph (deepSet d r q R) →g inducedLatticeGraph (nonRFreeSet d r) :=
    { toFun := fun v ↦ ⟨v.1, hsub_W v.2⟩, map_rel' := fun huv ↦ huv }
  have hK_sub_H : Subtype.val '' K.supp ⊆ Subtype.val '' H.supp := by
    rintro y ⟨v, hvK, rfl⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hvK hx₀H
    refine ⟨⟨v.1, hsub_W v.2⟩, ?_, rfl⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
    have hreach := (SimpleGraph.ConnectedComponent.exact hvK).map ι
    exact (SimpleGraph.ConnectedComponent.sound hreach).trans hx₀H
  have hK_sub_core : Subtype.val '' K.supp ⊆ coreSet d r q R H := by
    rw [coreSet_eq_inter_deepSet hq hR H]
    rintro y ⟨v, hvK, rfl⟩; exact ⟨hK_sub_H ⟨v, hvK, rfl⟩, v.2⟩
  have hK_fin : K.supp.Finite :=
    ((hfinH.image Subtype.val).subset hK_sub_H).of_finite_image Subtype.coe_injective.injOn
  rw [mem_deepRepSet_iff]
  exact ⟨K, hK_fin, ⟨⟨x₀, hxinter.2⟩, rfl, rfl⟩, fun y hy ↦ hminCore y (hK_sub_core hy)⟩

theorem deepRepSet_subset_deepSet (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) :
    deepRepSet d r q R ⊆ deepSet d r q R := fun _ hx ↦ by
  rw [mem_deepRepSet_iff] at hx; obtain ⟨_, _, ⟨v, _, rfl⟩, _⟩ := hx; exact v.2

/-- $\lambda_{d,r,q}(R) \le \kappa_{d,r,q}(R)$ whenever both densities exist. -/
theorem repDensity_le_deepRepDensity {d r : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R)
    (h₁ : ∃ L₁, HasLatDensity d (repSet d r q R) L₁)
    (h₂ : ∃ L₂, HasLatDensity d (deepRepSet d r q R) L₂) :
    repDensity d r q R ≤ deepRepDensity d r q R :=
  HasLatDensity.mono_latDensity (repSet_subset_deepRepSet hq hR) h₁ h₂

/-- $\kappa_{d,r,q}(R) \le \eta_{d,r,q}(R)$ whenever both densities exist. -/
theorem deepRepDensity_le_deepDensity {d r : ℕ} {q : ℝ≥0∞} {R : ℝ}
    (h₁ : ∃ L₁, HasLatDensity d (deepRepSet d r q R) L₁)
    (h₂ : ∃ L₂, HasLatDensity d (deepSet d r q R) L₂) :
    deepRepDensity d r q R ≤ deepDensity d r q R :=
  HasLatDensity.mono_latDensity (deepRepSet_subset_deepSet d r q R) h₁ h₂

end CoresAndDeep

end Papers.arxiv_2609_25457
