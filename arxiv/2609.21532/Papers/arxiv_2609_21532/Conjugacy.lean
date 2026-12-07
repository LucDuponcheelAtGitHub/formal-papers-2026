module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel González-Regadera, Raúl M. Falcón,
   María Dolores Frau, "Critical sets of Latin squares based on autoparatopisms",
   arXiv:2609.21532 (v1), https://arxiv.org/abs/2609.21532, DOI:
   https://doi.org/10.1007/s10623-026-01959-y. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21532.Defs

/-!
# Conjugacy Classes of Autoparatopisms and Normal-Form Reduction

Conjugacy and main-class invariance of $\Theta$-critical sets, self-contained Mendis--Wanless
normal-form conjugation in $S_3 \wr S_\alpha$, and correctness of the conjugacy-class
critical-set size spectrum algorithm for `arXiv:2609.21532v1` (*Critical sets of Latin squares
based on autoparatopisms*), proved under standard Lean axioms inside
`namespace Papers.arxiv_2609_21532`:

- Conjugation transport of autoparatopism sets and subgroups under `actPartial` and
  `actLatinSquare`, together with explicit multiplicative isomorphisms
  `partialAutoparatopismGroupEquiv` and `autoparatopismGroupEquiv`.
- Simultaneous paratopism transport of $\Theta$-completability, unique $\Theta$-completability,
  and $\Theta$-critical sets (`thetaCriticalSetsConjEquiv`), preserving filled-cell counts,
  `scsTheta`, `lcsTheta`, and `criticalSetSizeSpectrum`.
- Conjugacy invariance of $\mathrm{CS}_\Theta(L)$, $\mathrm{scs}_\Theta(L)$, and
  $\mathrm{lcs}_\Theta(L)$ within $\mathrm{Apar}(L)$, and main-class bijections between dependent
  autoparatopism--critical-set pairs of paratopic Latin squares.
- Elementary proof of Mendis--Wanless normal-form conjugation (`exists_conj_inNormalForm`),
  deducing `wanless_normalForm_and_equiv` and the soundness of normal-form evaluation per
  conjugacy class of $\mathrm{Apar}(L)$.

## Main declarations

- `Papers.arxiv_2609_21532.partialAutoparatopisms_actPartial`,
  `Papers.arxiv_2609_21532.partialAutoparatopismGroupEquiv`,
  `Papers.arxiv_2609_21532.mem_autoparatopismGroup_actLatinSquare_iff`,
  `Papers.arxiv_2609_21532.autoparatopismGroup_actLatinSquare_carrier`,
  `Papers.arxiv_2609_21532.autoparatopismGroupEquiv`.
- `Papers.arxiv_2609_21532.isThetaCompletableTo_actPartial_conj_iff`,
  `Papers.arxiv_2609_21532.isUniquelyThetaCompletableTo_actPartial_conj_iff`,
  `Papers.arxiv_2609_21532.isThetaCriticalSet_actPartial_conj_iff`,
  `Papers.arxiv_2609_21532.thetaCriticalSetsConjEquiv`,
  `Papers.arxiv_2609_21532.scsTheta_conj_actLatinSquare`,
  `Papers.arxiv_2609_21532.lcsTheta_conj_actLatinSquare`.
- `Papers.arxiv_2609_21532.thetaCriticalSetsEquivOfConj`,
  `Papers.arxiv_2609_21532.scsTheta_eq_of_conj_autoparatopismGroup`,
  `Papers.arxiv_2609_21532.lcsTheta_eq_of_conj_autoparatopismGroup`,
  `Papers.arxiv_2609_21532.AutoparatopismCriticalPair`,
  `Papers.arxiv_2609_21532.autoparatopismCriticalPairEquivOfParatopic`.
- `Papers.arxiv_2609_21532.exists_conj_inNormalForm`,
  `Papers.arxiv_2609_21532.wanless_normalForm_and_equiv`,
  `Papers.arxiv_2609_21532.criticalSetSizeSpectrum`,
  `Papers.arxiv_2609_21532.alg2StepSpectrum`,
  `Papers.arxiv_2609_21532.alg2StepSpectrum_eq_criticalSetSizeSpectrum`.

## Source correspondence

`main_arxiv.tex` (`arXiv:2609.21532v1`, Section 3, lines 389--454):
- Lemma 3.1 (lines 393--400): `partialAutoparatopisms_actPartial`,
  `partialAutoparatopismGroupEquiv`, `mem_autoparatopismGroup_actLatinSquare_iff`,
  `autoparatopismGroup_actLatinSquare_carrier`, `autoparatopismGroupEquiv`.
- Proposition 3.2 (lines 406--411):
  `thetaCriticalSetsEquivOfConj`, `scsTheta_eq_of_conj_autoparatopismGroup`,
  `lcsTheta_eq_of_conj_autoparatopismGroup`, `thetaCriticalSetsEquivOfIsConj`,
  `scsTheta_eq_of_isConj`, `lcsTheta_eq_of_isConj`.
- Proposition 3.3 (lines 417--421):
  `AutoparatopismCriticalPair`, `autoparatopismCriticalPairEquivOfAct`,
  `autoparatopismCriticalPairEquivOfParatopic`.
- Theorem 3.4 (lines 423--432): `exists_conj_inNormalForm`,
  `wanless_normalForm_and_equiv`, `wanless_normalForm_and_sizes`.
- Algorithm 2 (lines 436--453): `criticalSetSizeSpectrum`,
  `criticalSetSizeSpectrum_conj_actLatinSquare`,
  `criticalSetSizeSpectrum_eq_of_conj_autoparatopismGroup`, `conjClassSizeSpectrum`,
  `alg2StepSpectrum`, `alg2StepSpectrum_eq_criticalSetSizeSpectrum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21532

/-! ### Conjugation of autoparatopisms of partial and total Latin squares -/

/-- A paratopism `Θ₂` fixes `actPartial Θ₀ P` iff `Θ₀⁻¹ * Θ₂ * Θ₀` fixes the partial Latin
square `P`. -/
theorem mem_partialAutoparatopisms_actPartial_iff {α : Type*} {P : α → α → Option α}
    (hP : IsPartialLatinSquare P) (Θ₀ Θ₂ : Paratopism α) :
    Θ₂ ∈ partialAutoparatopisms (actPartial Θ₀ P) ↔
      Θ₀⁻¹ * Θ₂ * Θ₀ ∈ partialAutoparatopisms P := by
  rw [mem_partialAutoparatopisms_iff, mem_partialAutoparatopisms_iff]
  constructor
  · intro h
    calc
      actPartial (Θ₀⁻¹ * Θ₂ * Θ₀) P
        = actPartial (Θ₀⁻¹ * Θ₂) (actPartial Θ₀ P) := by
          rw [actPartial_mul hP (Θ₀⁻¹ * Θ₂) Θ₀, mul_assoc]
      _ = actPartial Θ₀⁻¹ (actPartial Θ₂ (actPartial Θ₀ P)) := by
          rw [actPartial_mul (isPartialLatinSquare_actPartial hP Θ₀) Θ₀⁻¹ Θ₂]
      _ = actPartial Θ₀⁻¹ (actPartial Θ₀ P) := by rw [h]
      _ = P := actPartial_inv_self hP Θ₀
  · intro h
    calc
      actPartial Θ₂ (actPartial Θ₀ P)
        = actPartial Θ₀ (actPartial (Θ₀⁻¹ * Θ₂ * Θ₀) P) := by
          rw [actPartial_mul hP, actPartial_mul hP]
          simp [mul_assoc]
      _ = actPartial Θ₀ P := by rw [h]

/-- Conjugating `Θ₁` by `Θ₀` yields an autoparatopism of `actPartial Θ₀ P` iff `Θ₁` is an
autoparatopism of `P`. -/
theorem conj_mem_partialAutoparatopisms_actPartial_iff {α : Type*} {P : α → α → Option α}
    (hP : IsPartialLatinSquare P) (Θ₀ Θ₁ : Paratopism α) :
    Θ₀ * Θ₁ * Θ₀⁻¹ ∈ partialAutoparatopisms (actPartial Θ₀ P) ↔
      Θ₁ ∈ partialAutoparatopisms P := by
  rw [mem_partialAutoparatopisms_actPartial_iff hP]
  have hconj : Θ₀⁻¹ * (Θ₀ * Θ₁ * Θ₀⁻¹) * Θ₀ = Θ₁ := by simp [mul_assoc]
  rw [hconj]

/-- The autoparatopism set of `actPartial Θ₀ P` is the conjugate of `partialAutoparatopisms P`
by `Θ₀`. -/
theorem partialAutoparatopisms_actPartial {α : Type*} {P : α → α → Option α}
    (hP : IsPartialLatinSquare P) (Θ₀ : Paratopism α) :
    partialAutoparatopisms (actPartial Θ₀ P) =
      (fun Θ₁ ↦ Θ₀ * Θ₁ * Θ₀⁻¹) '' partialAutoparatopisms P := by
  ext Θ₂
  rw [mem_partialAutoparatopisms_actPartial_iff hP, Set.mem_image]
  refine ⟨fun h ↦ ⟨Θ₀⁻¹ * Θ₂ * Θ₀, h, by simp [mul_assoc]⟩, ?_⟩
  rintro ⟨Θ₁, hΘ₁, rfl⟩
  simpa [mul_assoc] using hΘ₁

/-- Multiplicative isomorphism $\mathrm{Apar}(P) \simeq^* \mathrm{Apar}(P^{\Theta_0})$ given by
conjugation $\Theta_1 \mapsto \Theta_0 \Theta_1 \Theta_0^{-1}$. -/
def partialAutoparatopismGroupEquiv {α : Type*} {P : α → α → Option α}
    (hP : IsPartialLatinSquare P) (Θ₀ : Paratopism α) :
    partialAutoparatopismGroup P hP ≃*
      partialAutoparatopismGroup (actPartial Θ₀ P) (isPartialLatinSquare_actPartial hP Θ₀) where
  toFun g := ⟨Θ₀ * g.1 * Θ₀⁻¹, by
    rw [mem_partialAutoparatopismGroup_iff, ← mem_partialAutoparatopisms_iff,
      conj_mem_partialAutoparatopisms_actPartial_iff hP Θ₀ g.1, mem_partialAutoparatopisms_iff]
    exact mem_partialAutoparatopismGroup_iff hP |>.mp g.2⟩
  invFun g := ⟨Θ₀⁻¹ * g.1 * Θ₀, by
    rw [mem_partialAutoparatopismGroup_iff, ← mem_partialAutoparatopisms_iff,
      ← mem_partialAutoparatopisms_actPartial_iff hP Θ₀ g.1, mem_partialAutoparatopisms_iff]
    exact mem_partialAutoparatopismGroup_iff (isPartialLatinSquare_actPartial hP Θ₀) |>.mp g.2⟩
  left_inv g := Subtype.ext (by simp [mul_assoc])
  right_inv g := Subtype.ext (by simp [mul_assoc])
  map_mul' a b := Subtype.ext (by simp [mul_assoc])

@[simp]
lemma coe_partialAutoparatopismGroupEquiv_apply {α : Type*} {P : α → α → Option α}
    (hP : IsPartialLatinSquare P) (Θ₀ : Paratopism α) (g : partialAutoparatopismGroup P hP) :
    ((partialAutoparatopismGroupEquiv hP Θ₀ g :
      partialAutoparatopismGroup (actPartial Θ₀ P) (isPartialLatinSquare_actPartial hP Θ₀)) :
        Paratopism α) = Θ₀ * (g : Paratopism α) * Θ₀⁻¹ := by rfl

@[simp]
lemma coe_partialAutoparatopismGroupEquiv_symm_apply {α : Type*} {P : α → α → Option α}
    (hP : IsPartialLatinSquare P) (Θ₀ : Paratopism α)
    (g : partialAutoparatopismGroup (actPartial Θ₀ P) (isPartialLatinSquare_actPartial hP Θ₀)) :
    ((partialAutoparatopismGroupEquiv hP Θ₀).symm g : Paratopism α) =
      Θ₀⁻¹ * (g : Paratopism α) * Θ₀ := by rfl

/-- A paratopism `Θ₂` belongs to `autoparatopismGroup (actLatinSquare Θ₀ L)` iff
`Θ₀⁻¹ * Θ₂ * Θ₀` belongs to `autoparatopismGroup L`. -/
theorem mem_autoparatopismGroup_actLatinSquare_iff {α : Type*} (L : LatinSquare α)
    (Θ₀ Θ₂ : Paratopism α) :
    Θ₂ ∈ autoparatopismGroup (actLatinSquare Θ₀ L) ↔
      Θ₀⁻¹ * Θ₂ * Θ₀ ∈ autoparatopismGroup L := by
  rw [mem_autoparatopismGroup_iff, mem_autoparatopismGroup_iff]
  constructor
  · intro h
    calc
      actLatinSquare (Θ₀⁻¹ * Θ₂ * Θ₀) L
        = actLatinSquare Θ₀⁻¹ (actLatinSquare Θ₂ (actLatinSquare Θ₀ L)) := by
          rw [actLatinSquare_mul, actLatinSquare_mul]
      _ = actLatinSquare Θ₀⁻¹ (actLatinSquare Θ₀ L) := by rw [h]
      _ = L := actLatinSquare_inv_self Θ₀ L
  · intro h
    calc
      actLatinSquare Θ₂ (actLatinSquare Θ₀ L)
        = actLatinSquare Θ₀ (actLatinSquare (Θ₀⁻¹ * Θ₂ * Θ₀) L) := by
          rw [← actLatinSquare_mul, ← actLatinSquare_mul]
          simp [mul_assoc]
      _ = actLatinSquare Θ₀ L := by rw [h]

/-- Conjugating `Θ₁` by `Θ₀` belongs to `autoparatopismGroup (actLatinSquare Θ₀ L)` iff
`Θ₁ ∈ autoparatopismGroup L`. -/
theorem conj_mem_autoparatopismGroup_actLatinSquare_iff {α : Type*} (L : LatinSquare α)
    (Θ₀ Θ₁ : Paratopism α) :
    Θ₀ * Θ₁ * Θ₀⁻¹ ∈ autoparatopismGroup (actLatinSquare Θ₀ L) ↔
      Θ₁ ∈ autoparatopismGroup L := by
  rw [mem_autoparatopismGroup_actLatinSquare_iff]
  have hconj : Θ₀⁻¹ * (Θ₀ * Θ₁ * Θ₀⁻¹) * Θ₀ = Θ₁ := by simp [mul_assoc]
  rw [hconj]

/-- Simultaneously conjugating `Θ` by `Θ₀` and acting on `L` by `Θ₀` preserves membership in
`fixedLatinSquares`. -/
theorem actLatinSquare_mem_fixedLatinSquares_conj_iff {α : Type*} (L : LatinSquare α)
    (Θ₀ Θ : Paratopism α) :
    actLatinSquare Θ₀ L ∈ fixedLatinSquares (Θ₀ * Θ * Θ₀⁻¹) ↔ L ∈ fixedLatinSquares Θ := by
  rw [mem_fixedLatinSquares_iff, mem_fixedLatinSquares_iff]
  exact conj_mem_autoparatopismGroup_actLatinSquare_iff L Θ₀ Θ

/-- Carrier equality $\mathrm{Apar}(L^{\Theta_0}) = \Theta_0 \mathrm{Apar}(L) \Theta_0^{-1}$ for
bundled Latin squares. -/
theorem autoparatopismGroup_actLatinSquare_carrier {α : Type*} (L : LatinSquare α)
    (Θ₀ : Paratopism α) :
    (autoparatopismGroup (actLatinSquare Θ₀ L) : Set (Paratopism α)) =
      (fun Θ₁ ↦ Θ₀ * Θ₁ * Θ₀⁻¹) '' (autoparatopismGroup L : Set (Paratopism α)) := by
  ext Θ₂
  simp only [SetLike.mem_coe, mem_autoparatopismGroup_actLatinSquare_iff, Set.mem_image]
  refine ⟨fun h ↦ ⟨Θ₀⁻¹ * Θ₂ * Θ₀, h, by simp [mul_assoc]⟩, ?_⟩
  rintro ⟨Θ₁, hΘ₁, rfl⟩
  simpa [mul_assoc] using hΘ₁

/-- Multiplicative isomorphism $\mathrm{Apar}(L) \simeq^* \mathrm{Apar}(L^{\Theta_0})$ given by
conjugation $\Theta_1 \mapsto \Theta_0 \Theta_1 \Theta_0^{-1}$. -/
def autoparatopismGroupEquiv {α : Type*} (L : LatinSquare α) (Θ₀ : Paratopism α) :
    autoparatopismGroup L ≃* autoparatopismGroup (actLatinSquare Θ₀ L) where
  toFun g := ⟨Θ₀ * g.1 * Θ₀⁻¹,
    (conj_mem_autoparatopismGroup_actLatinSquare_iff L Θ₀ g.1).mpr g.2⟩
  invFun g := ⟨Θ₀⁻¹ * g.1 * Θ₀,
    (mem_autoparatopismGroup_actLatinSquare_iff L Θ₀ g.1).mp g.2⟩
  left_inv g := Subtype.ext (by simp [mul_assoc])
  right_inv g := Subtype.ext (by simp [mul_assoc])
  map_mul' a b := Subtype.ext (by simp [mul_assoc])

@[simp]
lemma coe_autoparatopismGroupEquiv_apply {α : Type*} (L : LatinSquare α) (Θ₀ : Paratopism α)
    (g : autoparatopismGroup L) :
    (autoparatopismGroupEquiv L Θ₀ g : Paratopism α) = Θ₀ * (g : Paratopism α) * Θ₀⁻¹ := by rfl

@[simp]
lemma coe_autoparatopismGroupEquiv_symm_apply {α : Type*} (L : LatinSquare α) (Θ₀ : Paratopism α)
    (g : autoparatopismGroup (actLatinSquare Θ₀ L)) :
    ((autoparatopismGroupEquiv L Θ₀).symm g : Paratopism α) =
      Θ₀⁻¹ * (g : Paratopism α) * Θ₀ := by rfl

/-! ### Transport of $\Theta$-completability, $\Theta$-critical sets, and size spectra -/

private lemma isPartialLatinSquare_of_partialRefines {α : Type*} {Q P : α → α → Option α}
    (hQP : PartialRefines Q P) (hP : IsPartialLatinSquare P) :
    IsPartialLatinSquare Q := by
  rw [isPartialLatinSquare_iff] at hP ⊢
  exact ⟨fun r c₁ c₂ s h₁ h₂ ↦ hP.1 r c₁ c₂ s (hQP r c₁ s h₁) (hQP r c₂ s h₂),
    fun c r₁ r₂ s h₁ h₂ ↦ hP.2 c r₁ r₂ s (hQP r₁ c s h₁) (hQP r₂ c s h₂)⟩

/-- Simultaneous action of `Θ₀` on `P`, `L`, and `Θ` preserves and reflects
`IsThetaCompletableTo`. -/
theorem isThetaCompletableTo_actPartial_conj_iff {α : Type*} {P : α → α → Option α}
    (hP : IsPartialLatinSquare P) (Θ₀ Θ : Paratopism α) (L : LatinSquare α) :
    IsThetaCompletableTo (Θ₀ * Θ * Θ₀⁻¹) (actPartial Θ₀ P) (actLatinSquare Θ₀ L) ↔
      IsThetaCompletableTo Θ P L := by
  rw [isThetaCompletableTo_iff, isThetaCompletableTo_iff,
    actLatinSquare_mem_fixedLatinSquares_conj_iff, partialExtends_actPartial_iff hP L Θ₀]
  exact ⟨fun h ↦ ⟨hP, h.2⟩, fun h ↦ ⟨isPartialLatinSquare_actPartial hP Θ₀, h.2⟩⟩

/-- Simultaneous action of `Θ₀` on `P` and `Θ` preserves and reflects `IsThetaCompletable`. -/
theorem isThetaCompletable_actPartial_conj_iff {α : Type*} {P : α → α → Option α}
    (hP : IsPartialLatinSquare P) (Θ₀ Θ : Paratopism α) :
    IsThetaCompletable (Θ₀ * Θ * Θ₀⁻¹) (actPartial Θ₀ P) ↔ IsThetaCompletable Θ P := by
  rw [isThetaCompletable_iff, isThetaCompletable_iff]
  refine ⟨fun ⟨L₂, hL₂⟩ ↦ ⟨actLatinSquare Θ₀⁻¹ L₂, ?_⟩,
    fun ⟨L₁, hL₁⟩ ↦ ⟨actLatinSquare Θ₀ L₁,
      (isThetaCompletableTo_actPartial_conj_iff hP Θ₀ Θ L₁).mpr hL₁⟩⟩
  rw [← isThetaCompletableTo_actPartial_conj_iff hP Θ₀ Θ, actLatinSquare_self_inv]
  exact hL₂

private lemma isUniquelyThetaCompletableTo_actPartial_conj {α : Type*} {P : α → α → Option α}
    (hP : IsPartialLatinSquare P) (Θ₀ Θ : Paratopism α) {L : LatinSquare α}
    (hU : IsUniquelyThetaCompletableTo Θ P L) :
    IsUniquelyThetaCompletableTo (Θ₀ * Θ * Θ₀⁻¹) (actPartial Θ₀ P) (actLatinSquare Θ₀ L) := by
  rw [isUniquelyThetaCompletableTo_iff] at hU ⊢
  refine ⟨(isThetaCompletableTo_actPartial_conj_iff hP Θ₀ Θ L).mpr hU.1, fun L₂ hL₂ hExt₂ ↦ ?_⟩
  have hL₁ : actLatinSquare Θ₀⁻¹ L₂ ∈ fixedLatinSquares Θ := by
    rwa [← actLatinSquare_mem_fixedLatinSquares_conj_iff _ Θ₀ Θ, actLatinSquare_self_inv]
  have hExt₁ : PartialExtends P (actLatinSquare Θ₀⁻¹ L₂) := by
    rwa [← partialExtends_actPartial_iff hP _ Θ₀, actLatinSquare_self_inv]
  simpa using congrArg (actLatinSquare Θ₀) (hU.2 _ hL₁ hExt₁)

/-- Simultaneous action of `Θ₀` on `P`, `L`, and `Θ` preserves and reflects
`IsUniquelyThetaCompletableTo`. -/
theorem isUniquelyThetaCompletableTo_actPartial_conj_iff {α : Type*} {P : α → α → Option α}
    (hP : IsPartialLatinSquare P) (Θ₀ Θ : Paratopism α) (L : LatinSquare α) :
    IsUniquelyThetaCompletableTo (Θ₀ * Θ * Θ₀⁻¹) (actPartial Θ₀ P) (actLatinSquare Θ₀ L) ↔
      IsUniquelyThetaCompletableTo Θ P L := by
  refine ⟨fun h ↦ ?_, isUniquelyThetaCompletableTo_actPartial_conj hP Θ₀ Θ⟩
  have h' := isUniquelyThetaCompletableTo_actPartial_conj
    (isPartialLatinSquare_actPartial hP Θ₀) Θ₀⁻¹ (Θ₀ * Θ * Θ₀⁻¹) h
  rwa [actPartial_inv_self hP Θ₀, actLatinSquare_inv_self,
    show Θ₀⁻¹ * (Θ₀ * Θ * Θ₀⁻¹) * Θ₀⁻¹⁻¹ = Θ by simp [mul_assoc]] at h'

/-- Simultaneous action of `Θ₀` on `P` and `Θ` preserves and reflects
`IsUniquelyThetaCompletable`. -/
theorem isUniquelyThetaCompletable_actPartial_conj_iff {α : Type*} {P : α → α → Option α}
    (hP : IsPartialLatinSquare P) (Θ₀ Θ : Paratopism α) :
    IsUniquelyThetaCompletable (Θ₀ * Θ * Θ₀⁻¹) (actPartial Θ₀ P) ↔
      IsUniquelyThetaCompletable Θ P := by
  rw [isUniquelyThetaCompletable_iff, isUniquelyThetaCompletable_iff]
  refine ⟨fun ⟨L₂, hL₂⟩ ↦ ⟨actLatinSquare Θ₀⁻¹ L₂, ?_⟩,
    fun ⟨L₁, hL₁⟩ ↦ ⟨actLatinSquare Θ₀ L₁,
      (isUniquelyThetaCompletableTo_actPartial_conj_iff hP Θ₀ Θ L₁).mpr hL₁⟩⟩
  rwa [← isUniquelyThetaCompletableTo_actPartial_conj_iff hP Θ₀ Θ, actLatinSquare_self_inv]

private lemma isThetaCriticalSet_actPartial_conj {α : Type*} {P : α → α → Option α}
    (hP : IsPartialLatinSquare P) (Θ₀ Θ : Paratopism α) {L : LatinSquare α}
    (hC : IsThetaCriticalSet Θ P L) :
    IsThetaCriticalSet (Θ₀ * Θ * Θ₀⁻¹) (actPartial Θ₀ P) (actLatinSquare Θ₀ L) := by
  rw [isThetaCriticalSet_iff] at hC ⊢
  refine ⟨(isUniquelyThetaCompletableTo_actPartial_conj_iff hP Θ₀ Θ L).mpr hC.1,
    fun Q₂ hQ₂P hne₂ hUQ₂ ↦ ?_⟩
  have hQ₂ : IsPartialLatinSquare Q₂ :=
    isPartialLatinSquare_of_partialRefines hQ₂P (isPartialLatinSquare_actPartial hP Θ₀)
  have hQ₁ : IsPartialLatinSquare (actPartial Θ₀⁻¹ Q₂) := isPartialLatinSquare_actPartial hQ₂ Θ₀⁻¹
  have hRef₁ : PartialRefines (actPartial Θ₀⁻¹ Q₂) P := by
    rwa [← partialRefines_actPartial_iff hQ₁ hP Θ₀, actPartial_self_inv hQ₂ Θ₀]
  have hne₁ : actPartial Θ₀⁻¹ Q₂ ≠ P := fun hEq ↦ hne₂ (by rw [← actPartial_self_inv hQ₂ Θ₀, hEq])
  apply hC.2 (actPartial Θ₀⁻¹ Q₂) hRef₁ hne₁
  rwa [← isUniquelyThetaCompletable_actPartial_conj_iff hQ₁ Θ₀ Θ, actPartial_self_inv hQ₂ Θ₀]

/-- Simultaneous action of `Θ₀` on `P`, `L`, and `Θ` preserves and reflects
`IsThetaCriticalSet`. -/
theorem isThetaCriticalSet_actPartial_conj_iff {α : Type*} {P : α → α → Option α}
    (hP : IsPartialLatinSquare P) (Θ₀ Θ : Paratopism α) (L : LatinSquare α) :
    IsThetaCriticalSet (Θ₀ * Θ * Θ₀⁻¹) (actPartial Θ₀ P) (actLatinSquare Θ₀ L) ↔
      IsThetaCriticalSet Θ P L := by
  refine ⟨fun h ↦ ?_, isThetaCriticalSet_actPartial_conj hP Θ₀ Θ⟩
  have h' := isThetaCriticalSet_actPartial_conj
    (isPartialLatinSquare_actPartial hP Θ₀) Θ₀⁻¹ (Θ₀ * Θ * Θ₀⁻¹) h
  rwa [actPartial_inv_self hP Θ₀, actLatinSquare_inv_self,
    show Θ₀⁻¹ * (Θ₀ * Θ * Θ₀⁻¹) * Θ₀⁻¹⁻¹ = Θ by simp [mul_assoc]] at h'

/-- Membership form of `isThetaCriticalSet_actPartial_conj_iff` on `thetaCriticalSets`. -/
theorem mem_thetaCriticalSets_actPartial_conj_iff {α : Type*} {P : α → α → Option α}
    (hP : IsPartialLatinSquare P) (Θ₀ Θ : Paratopism α) (L : LatinSquare α) :
    actPartial Θ₀ P ∈ thetaCriticalSets (Θ₀ * Θ * Θ₀⁻¹) (actLatinSquare Θ₀ L) ↔
      P ∈ thetaCriticalSets Θ L := by
  rw [mem_thetaCriticalSets_iff, mem_thetaCriticalSets_iff]
  exact isThetaCriticalSet_actPartial_conj_iff hP Θ₀ Θ L

private lemma isPartialLatinSquare_of_mem_thetaCriticalSets {α : Type*} {Θ : Paratopism α}
    {L : LatinSquare α} {P : α → α → Option α} (hP : P ∈ thetaCriticalSets Θ L) :
    IsPartialLatinSquare P :=
  (isThetaCompletableTo_iff.mp
    (isUniquelyThetaCompletableTo_iff.mp
      (isThetaCriticalSet_iff.mp (mem_thetaCriticalSets_iff.mp hP)).1).1).1

/-- Size-preserving bijection $\mathrm{CS}_\Theta(L) \simeq
\mathrm{CS}_{\Theta_0 \Theta \Theta_0^{-1}}(L^{\Theta_0})$ induced by `actPartial Θ₀`. -/
noncomputable def thetaCriticalSetsConjEquiv {α : Type*} (Θ₀ Θ : Paratopism α)
    (L : LatinSquare α) :
    thetaCriticalSets Θ L ≃ thetaCriticalSets (Θ₀ * Θ * Θ₀⁻¹) (actLatinSquare Θ₀ L) where
  toFun P := ⟨actPartial Θ₀ P.1,
    (mem_thetaCriticalSets_actPartial_conj_iff
      (isPartialLatinSquare_of_mem_thetaCriticalSets P.2) Θ₀ Θ L).mpr P.2⟩
  invFun Q := ⟨actPartial Θ₀⁻¹ Q.1, by
    have hQ : IsPartialLatinSquare Q.1 := isPartialLatinSquare_of_mem_thetaCriticalSets Q.2
    have hQ' : IsPartialLatinSquare (actPartial Θ₀⁻¹ Q.1) :=
      isPartialLatinSquare_actPartial hQ Θ₀⁻¹
    rw [← mem_thetaCriticalSets_actPartial_conj_iff hQ' Θ₀ Θ L, actPartial_self_inv hQ Θ₀]
    exact Q.2⟩
  left_inv P := Subtype.ext <|
    actPartial_inv_self (isPartialLatinSquare_of_mem_thetaCriticalSets P.2) Θ₀
  right_inv Q := Subtype.ext <|
    actPartial_self_inv (isPartialLatinSquare_of_mem_thetaCriticalSets Q.2) Θ₀

@[simp]
lemma coe_thetaCriticalSetsConjEquiv_apply {α : Type*} (Θ₀ Θ : Paratopism α)
    (L : LatinSquare α) (P : thetaCriticalSets Θ L) :
    (thetaCriticalSetsConjEquiv Θ₀ Θ L P : α → α → Option α) = actPartial Θ₀ P.1 := by rfl

@[simp]
lemma coe_thetaCriticalSetsConjEquiv_symm_apply {α : Type*} (Θ₀ Θ : Paratopism α)
    (L : LatinSquare α)
    (Q : thetaCriticalSets (Θ₀ * Θ * Θ₀⁻¹) (actLatinSquare Θ₀ L)) :
    ((thetaCriticalSetsConjEquiv Θ₀ Θ L).symm Q : α → α → Option α) =
      actPartial Θ₀⁻¹ Q.1 := by rfl

/-- `thetaCriticalSetsConjEquiv` preserves `LatinSquare.filledCellCount`. -/
theorem filledCellCount_thetaCriticalSetsConjEquiv {α : Type*} [Fintype α]
    (Θ₀ Θ : Paratopism α) (L : LatinSquare α) (P : thetaCriticalSets Θ L) :
    LatinSquare.filledCellCount (thetaCriticalSetsConjEquiv Θ₀ Θ L P : α → α → Option α) =
      LatinSquare.filledCellCount (P : α → α → Option α) :=
  filledCellCount_actPartial (isPartialLatinSquare_of_mem_thetaCriticalSets P.2) Θ₀

/-- The feasible size spectrum $\{|P| : P \in \mathrm{CS}_\Theta(L)\}$ of $\Theta$-critical sets
of `L`. -/
def criticalSetSizeSpectrum {α : Type*} [Fintype α] (Θ : Paratopism α)
    (L : LatinSquare α) : Set ℕ :=
  LatinSquare.filledCellCount '' thetaCriticalSets Θ L

lemma criticalSetSizeSpectrum_def {α : Type*} [Fintype α] (Θ : Paratopism α)
    (L : LatinSquare α) :
    criticalSetSizeSpectrum Θ L = LatinSquare.filledCellCount '' thetaCriticalSets Θ L := by rfl

@[simp, grind =]
lemma mem_criticalSetSizeSpectrum_iff {α : Type*} [Fintype α] {Θ : Paratopism α}
    {L : LatinSquare α} {k : ℕ} :
    k ∈ criticalSetSizeSpectrum Θ L ↔
      ∃ P ∈ thetaCriticalSets Θ L, LatinSquare.filledCellCount P = k := by rfl

@[simp]
theorem sInf_criticalSetSizeSpectrum {α : Type*} [Fintype α] (Θ : Paratopism α)
    (L : LatinSquare α) :
    sInf (criticalSetSizeSpectrum Θ L) = scsTheta Θ L := by
  rw [criticalSetSizeSpectrum_def, scsTheta_def]

@[simp]
theorem sSup_criticalSetSizeSpectrum {α : Type*} [Fintype α] (Θ : Paratopism α)
    (L : LatinSquare α) :
    sSup (criticalSetSizeSpectrum Θ L) = lcsTheta Θ L := by
  rw [criticalSetSizeSpectrum_def, lcsTheta_def]

/-- Simultaneous conjugation of `Θ` by `Θ₀` and action of `Θ₀` on `L` preserves the feasible
critical-set size spectrum. -/
@[simp]
theorem criticalSetSizeSpectrum_conj_actLatinSquare {α : Type*} [Fintype α]
    (Θ₀ Θ : Paratopism α) (L : LatinSquare α) :
    criticalSetSizeSpectrum (Θ₀ * Θ * Θ₀⁻¹) (actLatinSquare Θ₀ L) =
      criticalSetSizeSpectrum Θ L := by
  ext k
  simp only [mem_criticalSetSizeSpectrum_iff]
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    refine ⟨((thetaCriticalSetsConjEquiv Θ₀ Θ L).symm ⟨Q, hQ⟩).1,
      ((thetaCriticalSetsConjEquiv Θ₀ Θ L).symm ⟨Q, hQ⟩).2, ?_⟩
    have hEq := filledCellCount_thetaCriticalSetsConjEquiv Θ₀ Θ L
      ((thetaCriticalSetsConjEquiv Θ₀ Θ L).symm ⟨Q, hQ⟩)
    rw [Equiv.apply_symm_apply] at hEq
    exact hEq.symm
  · rintro ⟨P, hP, rfl⟩
    exact ⟨(thetaCriticalSetsConjEquiv Θ₀ Θ L ⟨P, hP⟩).1,
      (thetaCriticalSetsConjEquiv Θ₀ Θ L ⟨P, hP⟩).2,
      filledCellCount_thetaCriticalSetsConjEquiv Θ₀ Θ L ⟨P, hP⟩⟩

/-- Simultaneous conjugation of `Θ` by `Θ₀` and action of `Θ₀` on `L` preserves `scsTheta`. -/
@[simp]
theorem scsTheta_conj_actLatinSquare {α : Type*} [Fintype α] (Θ₀ Θ : Paratopism α)
    (L : LatinSquare α) :
    scsTheta (Θ₀ * Θ * Θ₀⁻¹) (actLatinSquare Θ₀ L) = scsTheta Θ L := by
  rw [← sInf_criticalSetSizeSpectrum, ← sInf_criticalSetSizeSpectrum,
    criticalSetSizeSpectrum_conj_actLatinSquare]

/-- Simultaneous conjugation of `Θ` by `Θ₀` and action of `Θ₀` on `L` preserves `lcsTheta`. -/
@[simp]
theorem lcsTheta_conj_actLatinSquare {α : Type*} [Fintype α] (Θ₀ Θ : Paratopism α)
    (L : LatinSquare α) :
    lcsTheta (Θ₀ * Θ * Θ₀⁻¹) (actLatinSquare Θ₀ L) = lcsTheta Θ L := by
  rw [← sSup_criticalSetSizeSpectrum, ← sSup_criticalSetSizeSpectrum,
    criticalSetSizeSpectrum_conj_actLatinSquare]

/-! ### Conjugacy invariance within $\mathrm{Apar}(L)$ -/

/-- Explicit size-preserving bijection $\mathrm{CS}_{\Theta_1}(L) \simeq
\mathrm{CS}_{\Theta_2}(L)$ associated with a specific conjugating autoparatopism
`Θ₃ ∈ autoparatopismGroup L` satisfying `Θ₂ = Θ₃ * Θ₁ * Θ₃⁻¹`. -/
noncomputable def thetaCriticalSetsEquivOfConjBy {α : Type*} {L : LatinSquare α}
    {Θ₁ Θ₂ : Paratopism α} (Θ₃ : Paratopism α) (hΘ₃ : Θ₃ ∈ autoparatopismGroup L)
    (hEq : Θ₂ = Θ₃ * Θ₁ * Θ₃⁻¹) :
    thetaCriticalSets Θ₁ L ≃ thetaCriticalSets Θ₂ L :=
  (thetaCriticalSetsConjEquiv Θ₃ Θ₁ L).trans <|
    Equiv.cast (by rw [hEq, mem_autoparatopismGroup_iff.mp hΘ₃])

/-- Bijection $\mathrm{CS}_{\Theta_1}(L) \simeq \mathrm{CS}_{\Theta_2}(L)$ whenever `Θ₁` and `Θ₂`
are conjugate by an element of `autoparatopismGroup L`. -/
noncomputable def thetaCriticalSetsEquivOfConj {α : Type*} {L : LatinSquare α}
    {Θ₁ Θ₂ : Paratopism α}
    (hconj : ∃ Θ₃ ∈ autoparatopismGroup L, Θ₂ = Θ₃ * Θ₁ * Θ₃⁻¹) :
    thetaCriticalSets Θ₁ L ≃ thetaCriticalSets Θ₂ L :=
  thetaCriticalSetsEquivOfConjBy hconj.choose hconj.choose_spec.1 hconj.choose_spec.2

/-- Autoparatopisms conjugate within `autoparatopismGroup L` have identical critical-set size
spectra. -/
theorem criticalSetSizeSpectrum_eq_of_conj_autoparatopismGroup {α : Type*} [Fintype α]
    {L : LatinSquare α} {Θ₁ Θ₂ : Paratopism α}
    (hconj : ∃ Θ₃ ∈ autoparatopismGroup L, Θ₂ = Θ₃ * Θ₁ * Θ₃⁻¹) :
    criticalSetSizeSpectrum Θ₁ L = criticalSetSizeSpectrum Θ₂ L := by
  rcases hconj with ⟨Θ₃, hΘ₃, rfl⟩
  calc
    criticalSetSizeSpectrum Θ₁ L
      = criticalSetSizeSpectrum (Θ₃ * Θ₁ * Θ₃⁻¹) (actLatinSquare Θ₃ L) :=
        (criticalSetSizeSpectrum_conj_actLatinSquare Θ₃ Θ₁ L).symm
    _ = criticalSetSizeSpectrum (Θ₃ * Θ₁ * Θ₃⁻¹) L := by
        rw [mem_autoparatopismGroup_iff.mp hΘ₃]

/-- Autoparatopisms conjugate within `autoparatopismGroup L` share the same smallest critical-set
size `scsTheta`. -/
theorem scsTheta_eq_of_conj_autoparatopismGroup {α : Type*} [Fintype α] {L : LatinSquare α}
    {Θ₁ Θ₂ : Paratopism α}
    (hconj : ∃ Θ₃ ∈ autoparatopismGroup L, Θ₂ = Θ₃ * Θ₁ * Θ₃⁻¹) :
    scsTheta Θ₁ L = scsTheta Θ₂ L := by
  rw [← sInf_criticalSetSizeSpectrum, ← sInf_criticalSetSizeSpectrum,
    criticalSetSizeSpectrum_eq_of_conj_autoparatopismGroup hconj]

/-- Autoparatopisms conjugate within `autoparatopismGroup L` share the same largest critical-set
size `lcsTheta`. -/
theorem lcsTheta_eq_of_conj_autoparatopismGroup {α : Type*} [Fintype α] {L : LatinSquare α}
    {Θ₁ Θ₂ : Paratopism α}
    (hconj : ∃ Θ₃ ∈ autoparatopismGroup L, Θ₂ = Θ₃ * Θ₁ * Θ₃⁻¹) :
    lcsTheta Θ₁ L = lcsTheta Θ₂ L := by
  rw [← sSup_criticalSetSizeSpectrum, ← sSup_criticalSetSizeSpectrum,
    criticalSetSizeSpectrum_eq_of_conj_autoparatopismGroup hconj]

/-- Subgroup conjugacy `IsConj g₁ g₂` in `autoparatopismGroup L` unfolded in `Paratopism α`. -/
theorem isConj_autoparatopismGroup_iff {α : Type*} {L : LatinSquare α}
    {g₁ g₂ : autoparatopismGroup L} :
    IsConj g₁ g₂ ↔
      ∃ Θ₃ ∈ autoparatopismGroup L,
        (g₂ : Paratopism α) = Θ₃ * (g₁ : Paratopism α) * Θ₃⁻¹ := by
  rw [isConj_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c.1, c.2, (congrArg Subtype.val hc).symm⟩, ?_⟩
  rintro ⟨Θ₃, hΘ₃, hEq⟩
  exact ⟨⟨Θ₃, hΘ₃⟩, Subtype.ext hEq.symm⟩

/-- Bijection between `thetaCriticalSets` for conjugate elements of `autoparatopismGroup L`. -/
noncomputable def thetaCriticalSetsEquivOfIsConj {α : Type*} {L : LatinSquare α}
    {g₁ g₂ : autoparatopismGroup L} (hconj : IsConj g₁ g₂) :
    thetaCriticalSets (g₁ : Paratopism α) L ≃ thetaCriticalSets (g₂ : Paratopism α) L :=
  thetaCriticalSetsEquivOfConj (isConj_autoparatopismGroup_iff.mp hconj)

/-- Conjugacy invariance of `scsTheta` for `IsConj` elements of `autoparatopismGroup L`. -/
theorem scsTheta_eq_of_isConj {α : Type*} [Fintype α] {L : LatinSquare α}
    {g₁ g₂ : autoparatopismGroup L} (hconj : IsConj g₁ g₂) :
    scsTheta (g₁ : Paratopism α) L = scsTheta (g₂ : Paratopism α) L :=
  scsTheta_eq_of_conj_autoparatopismGroup (isConj_autoparatopismGroup_iff.mp hconj)

/-- Conjugacy invariance of `lcsTheta` for `IsConj` elements of `autoparatopismGroup L`. -/
theorem lcsTheta_eq_of_isConj {α : Type*} [Fintype α] {L : LatinSquare α}
    {g₁ g₂ : autoparatopismGroup L} (hconj : IsConj g₁ g₂) :
    lcsTheta (g₁ : Paratopism α) L = lcsTheta (g₂ : Paratopism α) L :=
  lcsTheta_eq_of_conj_autoparatopismGroup (isConj_autoparatopismGroup_iff.mp hconj)

/-! ### Main-class invariance of autoparatopism-based critical sets -/

/-- Dependent pair type bundling an autoparatopism $\Theta \in \mathrm{Apar}(L)$ with a
$\Theta$-critical set $P \in \mathrm{CS}_\Theta(L)$. -/
abbrev AutoparatopismCriticalPair {α : Type*} (L : LatinSquare α) :=
  Σ Θ : autoparatopismGroup L, thetaCriticalSets (Θ : Paratopism α) L

/-- Explicit size-preserving bijection between `AutoparatopismCriticalPair L₁` and
`AutoparatopismCriticalPair L₂` induced by a paratopism `Θ₀` sending `L₁` to `L₂`. -/
noncomputable def autoparatopismCriticalPairEquivOfAct {α : Type*} {L₁ L₂ : LatinSquare α}
    (Θ₀ : Paratopism α) (hΘ₀ : actLatinSquare Θ₀ L₁ = L₂) :
    AutoparatopismCriticalPair L₁ ≃ AutoparatopismCriticalPair L₂ :=
  hΘ₀ ▸ Equiv.sigmaCongr (autoparatopismGroupEquiv L₁ Θ₀).toEquiv
    fun g ↦ thetaCriticalSetsConjEquiv Θ₀ (g : Paratopism α) L₁

/-- `autoparatopismCriticalPairEquivOfAct` preserves `LatinSquare.filledCellCount`. -/
@[simp]
theorem filledCellCount_autoparatopismCriticalPairEquivOfAct {α : Type*} [Fintype α]
    {L₁ L₂ : LatinSquare α} (Θ₀ : Paratopism α) (hΘ₀ : actLatinSquare Θ₀ L₁ = L₂)
    (p : AutoparatopismCriticalPair L₁) :
    LatinSquare.filledCellCount
        ((autoparatopismCriticalPairEquivOfAct Θ₀ hΘ₀ p).2 : α → α → Option α) =
      LatinSquare.filledCellCount (p.2 : α → α → Option α) := by
  subst hΘ₀
  exact filledCellCount_thetaCriticalSetsConjEquiv Θ₀ (p.1 : Paratopism α) L₁ p.2

/-- Paratopic Latin squares admit a size-preserving bijection between their dependent pairs of
autoparatopisms and associated critical sets. -/
noncomputable def autoparatopismCriticalPairEquivOfParatopic {α : Type*} {L₁ L₂ : LatinSquare α}
    (h : AreParatopic L₁ L₂) :
    AutoparatopismCriticalPair L₁ ≃ AutoparatopismCriticalPair L₂ :=
  autoparatopismCriticalPairEquivOfAct
    (areParatopic_iff.mp h).choose (areParatopic_iff.mp h).choose_spec

/-- `autoparatopismCriticalPairEquivOfParatopic` preserves `LatinSquare.filledCellCount`. -/
@[simp]
theorem filledCellCount_autoparatopismCriticalPairEquivOfParatopic {α : Type*} [Fintype α]
    {L₁ L₂ : LatinSquare α} (h : AreParatopic L₁ L₂) (p : AutoparatopismCriticalPair L₁) :
    LatinSquare.filledCellCount
        ((autoparatopismCriticalPairEquivOfParatopic h p).2 : α → α → Option α) =
      LatinSquare.filledCellCount (p.2 : α → α → Option α) :=
  filledCellCount_autoparatopismCriticalPairEquivOfAct
    (areParatopic_iff.mp h).choose (areParatopic_iff.mp h).choose_spec p

/-! ### Self-contained Mendis--Wanless normal-form conjugation -/

private lemma perm_finThree_ext_zero_one {π τ : Equiv.Perm (Fin 3)}
    (h0 : π 0 = τ 0) (h1 : π 1 = τ 1) : π = τ := by
  obtain ⟨k, hk⟩ := π.surjective (τ 2)
  have h2 : π 2 = τ 2 := by
    rcases k with ⟨v, hv⟩
    match v with
    | 0 => exact absurd (τ.injective (h0.symm.trans hk)) (by decide)
    | 1 => exact absurd (τ.injective (h1.symm.trans hk)) (by decide)
    | 2 => exact hk
    | _ + 3 => omega
  refine Equiv.ext fun ⟨v, hv⟩ ↦ ?_
  match v with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | _ + 3 => omega

private lemma exists_conj_perm_finThree (π : Equiv.Perm (Fin 3)) :
    ∃ σ : Equiv.Perm (Fin 3),
      σ⁻¹ * π * σ = 1 ∨ σ⁻¹ * π * σ = Equiv.swap 0 1 ∨ σ⁻¹ * π * σ = cycle012 := by
  rcases h0 : π 0 with ⟨v0, hv0⟩
  rcases h1 : π 1 with ⟨v1, hv1⟩
  match v0, v1 with
  | 0, 0 | 1, 1 | 2, 2 => exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  | 0, 1 =>
    have hπ : π = 1 := perm_finThree_ext_zero_one h0 h1
    exact ⟨1, Or.inl (by rw [hπ]; exact perm_finThree_ext_zero_one (by decide) (by decide))⟩
  | 1, 0 =>
    have hπ : π = Equiv.swap 0 1 := perm_finThree_ext_zero_one h0 h1
    exact ⟨1, Or.inr (Or.inl
      (by rw [hπ]; exact perm_finThree_ext_zero_one (by decide) (by decide)))⟩
  | 2, 1 =>
    have hπ : π = Equiv.swap 0 2 := perm_finThree_ext_zero_one h0 h1
    exact ⟨Equiv.swap 1 2, Or.inr (Or.inl
      (by rw [hπ]; exact perm_finThree_ext_zero_one (by decide) (by decide)))⟩
  | 0, 2 =>
    have hπ : π = Equiv.swap 1 2 := perm_finThree_ext_zero_one h0 h1
    exact ⟨Equiv.swap 0 2, Or.inr (Or.inl
      (by rw [hπ]; exact perm_finThree_ext_zero_one (by decide) (by decide)))⟩
  | 1, 2 =>
    have hπ : π = cycle012 := perm_finThree_ext_zero_one
      (h0.trans (show (1 : Fin 3) = cycle012 0 by rw [cycle012_def]; decide))
      (h1.trans (show (2 : Fin 3) = cycle012 1 by rw [cycle012_def]; decide))
    exact ⟨1, Or.inr (Or.inr (by
      rw [hπ, cycle012_def]
      exact perm_finThree_ext_zero_one (by decide) (by decide)))⟩
  | 2, 0 =>
    have hπ : π = cycle012⁻¹ := perm_finThree_ext_zero_one
      (h0.trans (show (2 : Fin 3) = cycle012⁻¹ 0 by rw [cycle012_def]; decide))
      (h1.trans (show (0 : Fin 3) = cycle012⁻¹ 1 by rw [cycle012_def]; decide))
    exact ⟨Equiv.swap 0 1, Or.inr (Or.inr (by
      rw [hπ, cycle012_def]
      exact perm_finThree_ext_zero_one (by decide) (by decide)))⟩
  | _ + 3, _ | _, _ + 3 => omega

private lemma coordPerm_ofPair_one_conj {α : Type*} (u : Fin 3 → Equiv.Perm α)
    (Θ' : Paratopism α) :
    (Paratopism.ofPair 1 u * Θ' * (Paratopism.ofPair 1 u)⁻¹).coordPerm = Θ'.coordPerm := by
  simp

private lemma compPerm_ofPair_one_conj_apply {α : Type*} (u : Fin 3 → Equiv.Perm α)
    (Θ' : Paratopism α) (i : Fin 3) :
    (Paratopism.ofPair 1 u * Θ' * (Paratopism.ofPair 1 u)⁻¹).compPerm i =
      u (Θ'.coordPerm⁻¹ i) * Θ'.compPerm i * (u i)⁻¹ := by
  simp [mul_assoc]

/-- Every paratopism `Θ : Paratopism α` is conjugate in $S_3 \wr S_\alpha$ to a paratopism in
$\mathfrak{P}(\alpha)$ (`IsIsotopism`, `IsTypeI`, or `IsTypeII`). -/
theorem exists_conj_inNormalForm {α : Type*} (Θ : Paratopism α) :
    ∃ Θ₀ : Paratopism α, (Θ₀ * Θ * Θ₀⁻¹).InNormalForm := by
  obtain ⟨σ, hσ⟩ := exists_conj_perm_finThree Θ.coordPerm
  let Φ : Paratopism α := Paratopism.ofPair σ 1
  let Θ' : Paratopism α := Φ * Θ * Φ⁻¹
  have hΘ'coord : Θ'.coordPerm = σ⁻¹ * Θ.coordPerm * σ := by
    simp [Θ', Φ, mul_assoc]
  rcases hσ with h1 | hswap | hcyc
  · refine ⟨Φ, Paratopism.inNormalForm_iff.mpr (Or.inl ?_)⟩
    rw [Paratopism.isIsotopism_iff]
    exact hΘ'coord.trans h1
  · let u : Fin 3 → Equiv.Perm α := ![Θ'.compPerm 0, 1, 1]
    let Ψ : Paratopism α := Paratopism.ofPair 1 u
    refine ⟨Ψ * Φ, Paratopism.inNormalForm_iff.mpr (Or.inr (Or.inl ?_))⟩
    have hmul : (Ψ * Φ) * Θ * (Ψ * Φ)⁻¹ = Ψ * Θ' * Ψ⁻¹ := by simp [Θ', mul_assoc]
    rw [hmul, Paratopism.isTypeI_iff, coordPerm_ofPair_one_conj,
      compPerm_ofPair_one_conj_apply, hΘ'coord.trans hswap]
    have hswap0 : (Equiv.swap (0 : Fin 3) 1)⁻¹ 0 = 1 := by decide
    rw [hswap0]
    exact ⟨rfl, by simp [u]⟩
  · let u : Fin 3 → Equiv.Perm α := ![Θ'.compPerm 0, Θ'.compPerm 0 * Θ'.compPerm 1, 1]
    let Ψ : Paratopism α := Paratopism.ofPair 1 u
    refine ⟨Ψ * Φ, Paratopism.inNormalForm_iff.mpr (Or.inr (Or.inr ?_))⟩
    have hmul : (Ψ * Φ) * Θ * (Ψ * Φ)⁻¹ = Ψ * Θ' * Ψ⁻¹ := by simp [Θ', mul_assoc]
    rw [hmul, Paratopism.isTypeII_iff, coordPerm_ofPair_one_conj,
      compPerm_ofPair_one_conj_apply, compPerm_ofPair_one_conj_apply, hΘ'coord.trans hcyc]
    have hcyc0 : cycle012⁻¹ 0 = 2 := by rw [cycle012_def]; decide
    have hcyc1 : cycle012⁻¹ 1 = 0 := by rw [cycle012_def]; decide
    rw [hcyc0, hcyc1]
    exact ⟨rfl, by simp [u], by simp [u, mul_assoc]⟩

/-- For every Latin square $L \in \mathcal{L}(\Theta)$, there exists a paratopism `Θ₀` such that
$\Theta_0 \Theta \Theta_0^{-1} \in \mathfrak{P}(\alpha)$,
$L^{\Theta_0} \in \mathcal{L}(\Theta_0 \Theta \Theta_0^{-1})$, and $\mathrm{CS}_\Theta(L)$ is in
bijection with $\mathrm{CS}_{\Theta_0 \Theta \Theta_0^{-1}}(L^{\Theta_0})$. -/
theorem wanless_normalForm_and_equiv {α : Type*} {Θ : Paratopism α} {L : LatinSquare α}
    (hL : L ∈ fixedLatinSquares Θ) :
    ∃ Θ₀ : Paratopism α,
      (Θ₀ * Θ * Θ₀⁻¹).InNormalForm ∧
        actLatinSquare Θ₀ L ∈ fixedLatinSquares (Θ₀ * Θ * Θ₀⁻¹) ∧
        Nonempty (thetaCriticalSets Θ L ≃
          thetaCriticalSets (Θ₀ * Θ * Θ₀⁻¹) (actLatinSquare Θ₀ L)) := by
  obtain ⟨Θ₀, hNF⟩ := exists_conj_inNormalForm Θ
  exact ⟨Θ₀, hNF, (actLatinSquare_mem_fixedLatinSquares_conj_iff L Θ₀ Θ).mpr hL,
    ⟨thetaCriticalSetsConjEquiv Θ₀ Θ L⟩⟩

/-- Finite-carrier refinement of `wanless_normalForm_and_equiv` recording simultaneous equality
of `criticalSetSizeSpectrum`, `scsTheta`, and `lcsTheta`. -/
theorem wanless_normalForm_and_sizes {α : Type*} [Fintype α] {Θ : Paratopism α}
    {L : LatinSquare α} (hL : L ∈ fixedLatinSquares Θ) :
    ∃ Θ₀ : Paratopism α,
      (Θ₀ * Θ * Θ₀⁻¹).InNormalForm ∧
        actLatinSquare Θ₀ L ∈ fixedLatinSquares (Θ₀ * Θ * Θ₀⁻¹) ∧
        criticalSetSizeSpectrum (Θ₀ * Θ * Θ₀⁻¹) (actLatinSquare Θ₀ L) =
          criticalSetSizeSpectrum Θ L ∧
        scsTheta (Θ₀ * Θ * Θ₀⁻¹) (actLatinSquare Θ₀ L) = scsTheta Θ L ∧
        lcsTheta (Θ₀ * Θ * Θ₀⁻¹) (actLatinSquare Θ₀ L) = lcsTheta Θ L := by
  obtain ⟨Θ₀, hNF⟩ := exists_conj_inNormalForm Θ
  exact ⟨Θ₀, hNF, (actLatinSquare_mem_fixedLatinSquares_conj_iff L Θ₀ Θ).mpr hL,
    criticalSetSizeSpectrum_conj_actLatinSquare Θ₀ Θ L,
    scsTheta_conj_actLatinSquare Θ₀ Θ L,
    lcsTheta_conj_actLatinSquare Θ₀ Θ L⟩

/-! ### Normal-form conjugacy-class size-spectrum algorithm -/

/-- Well-defined critical-set size spectrum map on the quotient
`ConjClasses (autoparatopismGroup L)` of conjugacy classes $\mathrm{Apar}(L)/{\sim}$. -/
noncomputable def conjClassSizeSpectrum {α : Type*} [Fintype α] (L : LatinSquare α) :
    ConjClasses (autoparatopismGroup L) → Set ℕ :=
  Quotient.lift (fun g : autoparatopismGroup L ↦ criticalSetSizeSpectrum (g : Paratopism α) L)
    fun _ _ hconj ↦
      criticalSetSizeSpectrum_eq_of_conj_autoparatopismGroup
        (isConj_autoparatopismGroup_iff.mp hconj)

@[simp]
theorem conjClassSizeSpectrum_mk {α : Type*} [Fintype α] (L : LatinSquare α)
    (g : autoparatopismGroup L) :
    conjClassSizeSpectrum L (ConjClasses.mk g) =
      criticalSetSizeSpectrum (g : Paratopism α) L := by rfl

/-- Normal-form conjugator chosen in the `else` branch of `MainSizes`: identity if `Θ` is already
in $\mathfrak{P}(\alpha)$, and a Mendis--Wanless conjugator otherwise. -/
noncomputable def alg2NormalFormConj {α : Type*} (Θ : Paratopism α) : Paratopism α := by
  classical
  exact if Θ.InNormalForm then 1 else (exists_conj_inNormalForm Θ).choose

/-- Conjugating `Θ` by `alg2NormalFormConj Θ` always yields an element of
$\mathfrak{P}(\alpha)$. -/
theorem inNormalForm_alg2NormalFormConj {α : Type*} (Θ : Paratopism α) :
    (alg2NormalFormConj Θ * Θ * (alg2NormalFormConj Θ)⁻¹).InNormalForm := by
  classical
  dsimp only [alg2NormalFormConj]
  split_ifs with hNF
  · simpa using hNF
  · exact (exists_conj_inNormalForm Θ).choose_spec

/-- Single-representative evaluation step of `MainSizes`: evaluate `criticalSetSizeSpectrum`
directly when `g` lies in $\mathfrak{P}(\alpha)$, and via a normal-form conjugate on
$L^{\Theta_0}$ otherwise. -/
noncomputable def alg2StepSpectrum {α : Type*} [Fintype α] (L : LatinSquare α)
    (g : autoparatopismGroup L) : Set ℕ := by
  classical
  exact if (g : Paratopism α).InNormalForm then
    criticalSetSizeSpectrum (g : Paratopism α) L
  else
    let Θ₀ := (exists_conj_inNormalForm (g : Paratopism α)).choose
    criticalSetSizeSpectrum (Θ₀ * (g : Paratopism α) * Θ₀⁻¹) (actLatinSquare Θ₀ L)

/-- Soundness of the `MainSizes` loop body: whether or not a conjugacy-class representative
`g ∈ autoparatopismGroup L` lies in $\mathfrak{P}(\alpha)$, `alg2StepSpectrum L g` computes the
exact conjugacy-class size spectrum `conjClassSizeSpectrum L (ConjClasses.mk g)`. -/
@[simp]
theorem alg2StepSpectrum_eq_criticalSetSizeSpectrum {α : Type*} [Fintype α] (L : LatinSquare α)
    (g : autoparatopismGroup L) :
    alg2StepSpectrum L g = criticalSetSizeSpectrum (g : Paratopism α) L := by
  classical
  dsimp only [alg2StepSpectrum]
  split_ifs with hNF
  · rfl
  · exact criticalSetSizeSpectrum_conj_actLatinSquare _ (g : Paratopism α) L

/-- `alg2StepSpectrum L g` coincides with `conjClassSizeSpectrum L (ConjClasses.mk g)` on every
conjugacy-class representative `g`. -/
theorem alg2StepSpectrum_eq_conjClassSizeSpectrum {α : Type*} [Fintype α] (L : LatinSquare α)
    (g : autoparatopismGroup L) :
    alg2StepSpectrum L g = conjClassSizeSpectrum L (ConjClasses.mk g) :=
  alg2StepSpectrum_eq_criticalSetSizeSpectrum L g

/-- Main-class invariance of the conjugacy-class size-spectrum table: acting on `L` by `Θ₀`
intertwines `conjClassSizeSpectrum` via `autoparatopismGroupEquiv L Θ₀`. -/
theorem conjClassSizeSpectrum_actLatinSquare_mk {α : Type*} [Fintype α] (L : LatinSquare α)
    (Θ₀ : Paratopism α) (g : autoparatopismGroup L) :
    conjClassSizeSpectrum (actLatinSquare Θ₀ L)
        (ConjClasses.mk (autoparatopismGroupEquiv L Θ₀ g)) =
      conjClassSizeSpectrum L (ConjClasses.mk g) := by
  rw [conjClassSizeSpectrum_mk, conjClassSizeSpectrum_mk, coe_autoparatopismGroupEquiv_apply,
    criticalSetSizeSpectrum_conj_actLatinSquare]

end Papers.arxiv_2609_21532
