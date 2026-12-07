module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jiaqi Liao, "EKR Results for Cuspidal
Representations of GL_2(q)" ("EKR Results for Some Cuspidal Representations"),
arXiv:2610.38472 (v3), https://arxiv.org/abs/2610.38472. Original paper copyright (c) 2026
Jiaqi Liao, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2610_38472.GL2Conjugacy
public import TauCeti.RepresentationTheory.CharacterTable.GL2.Table

import TauCeti.Algebra.Group.Units.Basic

/-!
# Universe-Polymorphic Character Table of `GL₂(𝔽_q)`

This module formalizes the universe-polymorphic classification of irreducible characters of
`GL (Fin 2) F` and the 16 character-table evaluation theorems from Section 2.1 of
`arXiv:2610.38472v3`:

1. **Irreducible character classification**: `irreducibleCharacters_GL2_eq_union_univ` classifies
   all complex irreducible characters of `GL (Fin 2) F` (for `F : Type*` in any universe) into the
   four families `TauCeti.GL2Linear`, `TauCeti.GL2SteinbergTwist`, `TauCeti.GL2PrincipalSeries`
   (`α ≠ β`), and `TauCeti.GL2CuspidalVirtualCharacter` (`λ^q ≠ λ`).
2. **Character-table values**: all 16 character formulas evaluating `L_α`, `S_α`, `P_{α,β}`, and
   `W_λ` on the representatives `gl2C1`, `gl2C2`, `gl2C3`, and `gl2C4`.

## Main declarations

* `Papers.arxiv_2610_38472.irreducibleCharacters_GL2_eq_union_univ`
* `Papers.arxiv_2610_38472.character_GL2Linear_gl2C1`,
  `Papers.arxiv_2610_38472.character_GL2Linear_gl2C2`,
  `Papers.arxiv_2610_38472.character_GL2Linear_gl2C3`,
  `Papers.arxiv_2610_38472.character_GL2Linear_gl2C4`
* `Papers.arxiv_2610_38472.character_GL2SteinbergTwist_gl2C1`,
  `Papers.arxiv_2610_38472.character_GL2SteinbergTwist_gl2C2`,
  `Papers.arxiv_2610_38472.character_GL2SteinbergTwist_gl2C3`,
  `Papers.arxiv_2610_38472.character_GL2SteinbergTwist_gl2C4`
* `Papers.arxiv_2610_38472.character_GL2PrincipalSeries_gl2C1`,
  `Papers.arxiv_2610_38472.character_GL2PrincipalSeries_gl2C2`,
  `Papers.arxiv_2610_38472.character_GL2PrincipalSeries_gl2C3`,
  `Papers.arxiv_2610_38472.character_GL2PrincipalSeries_gl2C4`
* `Papers.arxiv_2610_38472.gl2CuspidalVirtualCharacter_gl2C1`,
  `Papers.arxiv_2610_38472.gl2CuspidalVirtualCharacter_gl2C2`,
  `Papers.arxiv_2610_38472.gl2CuspidalVirtualCharacter_gl2C3`,
  `Papers.arxiv_2610_38472.gl2CuspidalVirtualCharacter_gl2C4`

## Source correspondence

Corresponds to `EKR06.tex` (`arXiv:2610.38472v3`):
* Section 2.1, `\label{table}`: `irreducibleCharacters_GL2_eq_union_univ` and the 16 character-value
  formulas.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_38472

open _root_.Matrix

/-! ### 1. Universe-Polymorphic Character Classification -/

section CharacterTableUniv

private theorem irreducibleCharacters_comp_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {θ : G → ℂ} (hθ : θ ∈ TauCeti.irreducibleCharacters ℂ G) :
    θ ∘ e.symm ∈ TauCeti.irreducibleCharacters ℂ H := by
  obtain ⟨n, ρ, hρ, rfl⟩ := TauCeti.mem_irreducibleCharacters_iff.mp hθ
  let ρ' : Representation ℂ H (Fin n → ℂ) := ρ.comp e.symm.toMonoidHom
  have hρ' : ρ'.IsIrreducible := by
    let _ : Nontrivial (Fin n → ℂ) := hρ.nontrivial
    let _ : Nontrivial (Subrepresentation ρ') := ⟨⟨⊥, ⊤, fun h ↦ by
      have hne : (⊥ : Submodule ℂ (Fin n → ℂ)) ≠ ⊤ := bot_ne_top
      exact hne (congrArg Subrepresentation.toSubmodule h)⟩⟩
    refine ⟨fun S ↦ ?_⟩
    let S₀ : Subrepresentation ρ :=
      { toSubmodule := S.toSubmodule
        apply_mem_toSubmodule := fun g {v} hv ↦ by
          have := S.apply_mem_toSubmodule (e g) hv
          simpa [ρ'] using this }
    rcases hρ.2 S₀ with hbot | htop
    · left
      exact Subrepresentation.toSubmodule_injective
        (by simpa [S₀] using congrArg Subrepresentation.toSubmodule hbot)
    · right
      exact Subrepresentation.toSubmodule_injective
        (by simpa [S₀] using congrArg Subrepresentation.toSubmodule htop)
  refine TauCeti.mem_irreducibleCharacters_iff.mpr ⟨n, ρ', hρ', ?_⟩
  ext h; simp [ρ', Representation.character]

private lemma isConj_map_gl2NonSplitTorusHom {F K : Type*} [Field F] [Field K] [Algebra F K]
    [Algebra.IsQuadraticExtension F K] {F₀ K₀ : Type*} [Field F₀] [Field K₀] [Algebra F₀ K₀]
    [Algebra.IsQuadraticExtension F₀ K₀] (eF : F ≃+* F₀) (eK : K ≃+* K₀)
    (halg : ∀ x : F, algebraMap F₀ K₀ (eF x) = eK (algebraMap F K x))
    {x : Kˣ} (hx : (x : K) ∉ Set.range (algebraMap F K)) :
    (Units.mapEquiv eK.toMulEquiv x : K₀) ∉ Set.range (algebraMap F₀ K₀) ∧
      IsConj (Matrix.GeneralLinearGroup.mapEquiv (Fin 2) eF (TauCeti.GL2NonSplitTorusHom F K x))
        (TauCeti.GL2NonSplitTorusHom F₀ K₀ (Units.mapEquiv eK.toMulEquiv x)) := by
  have hx₀ : (Units.mapEquiv eK.toMulEquiv x : K₀) ∉ Set.range (algebraMap F₀ K₀) := by
    rintro ⟨a₀, ha₀⟩
    obtain ⟨a, rfl⟩ := eF.surjective a₀
    rw [halg] at ha₀
    exact hx ⟨a, eK.injective ha₀⟩
  refine ⟨hx₀, TauCeti.isConj_gl2NonSplitTorusHom_of_trace_of_det
    (t := eF (Algebra.trace F K (x : K))) (d := eF (Algebra.norm F (x : K))) hx₀ ?_ ?_ ?_⟩
  · change eK (x : K) * eK (x : K) =
      algebraMap F₀ K₀ (eF (Algebra.trace F K (x : K))) * eK (x : K) -
      algebraMap F₀ K₀ (eF (Algebra.norm F (x : K)))
    rw [halg, halg, ← map_mul, ← map_mul, ← map_sub]
    congr 1
    have hx2 := Algebra.IsQuadraticExtension.sq_eq_trace_smul_sub_norm F (x : K)
    rwa [pow_two, Algebra.smul_def] at hx2
  · change Matrix.trace (eF.mapMatrix _) = eF (Algebra.trace F K (x : K))
    rw [RingEquiv.mapMatrix_apply, Matrix.trace_fin_two,
      ← TauCeti.GL2NonSplitTorus.trace_gl2NonSplitTorusHom, Matrix.trace_fin_two]
    simp
  · change Matrix.det (eF.mapMatrix _) = eF (Algebra.norm F (x : K))
    rw [RingEquiv.mapMatrix_apply, Matrix.det_fin_two,
      ← TauCeti.GL2NonSplitTorus.val_det_gl2NonSplitTorusHom,
      Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
    simp

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
  [Algebra.IsQuadraticExtension F K]

/-- Universe-polymorphic classification of `TauCeti.irreducibleCharacters ℂ (GL (Fin 2) F)` into
the four families `TauCeti.GL2Linear`, `TauCeti.GL2SteinbergTwist`, `TauCeti.GL2PrincipalSeries`,
and `TauCeti.GL2CuspidalVirtualCharacter`. -/
theorem irreducibleCharacters_GL2_eq_union_univ {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    TauCeti.irreducibleCharacters ℂ (GL (Fin 2) F) =
      Set.range (fun α : Fˣ →* ℂˣ ↦ (TauCeti.GL2Linear F α).character) ∪
        Set.range (fun α : Fˣ →* ℂˣ ↦ (TauCeti.GL2SteinbergTwist F α).character) ∪
        (fun p : (Fˣ →* ℂˣ) × (Fˣ →* ℂˣ) ↦ (TauCeti.GL2PrincipalSeries F p.1 p.2).character) ''
          {p | p.1 ≠ p.2} ∪
        (fun lam : Kˣ →* ℂˣ ↦ (TauCeti.GL2CuspidalVirtualCharacter F K lam ψ).1) ''
          {lam | lam.comp (powMonoidHom (Fintype.card F)) ≠ lam} := by
  classical
  have : Finite K := Module.finite_of_finite F
  let _ := Fintype.ofFinite K
  obtain ⟨p, _, n, hp_prime, hcardF⟩ := FiniteField.card' F
  have : Fact p.Prime := ⟨hp_prime⟩
  let F₀ := GaloisField p n
  let _ : Fintype F₀ := Fintype.ofFinite F₀
  have hcard_F₀ : Fintype.card F₀ = Fintype.card F := by
    rw [hcardF, ← Nat.card_eq_fintype_card, GaloisField.card p n n.ne_zero]
  let eF : F ≃+* F₀ := FiniteField.ringEquivOfCardEq hcard_F₀.symm
  have hcard_K : Fintype.card K = p ^ (2 * n.val) := by
    rw [← Nat.card_eq_fintype_card, natCard_quadratic_eq_sq F K, hcardF,
      ← pow_mul, mul_comm]
  let K₀ := GaloisField p (2 * n.val)
  let _ : Fintype K₀ := Fintype.ofFinite K₀
  have hcard_K₀ : Fintype.card K₀ = Fintype.card K := by
    rw [hcard_K, ← Nat.card_eq_fintype_card, GaloisField.card p (2 * n.val) (by positivity)]
  let eK : K ≃+* K₀ := FiniteField.ringEquivOfCardEq hcard_K₀.symm
  let _ : Algebra F₀ K₀ := (RingHom.comp eK.toRingHom
    ((algebraMap F K).comp eF.symm.toRingHom)).toAlgebra
  have halg : ∀ x : F, algebraMap F₀ K₀ (eF x) = eK (algebraMap F K x) := fun x ↦ by
    change eK (algebraMap F K (eF.symm (eF x))) = _; simp
  let _ : Algebra.IsQuadraticExtension F₀ K₀ := ⟨by
    have hcard0 : Fintype.card F₀ ^ Module.finrank F₀ K₀ = Fintype.card F₀ ^ 2 := by
      rw [← Module.card_eq_pow_finrank, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        GaloisField.card p (2 * n.val) (by positivity), GaloisField.card p n n.ne_zero,
        ← pow_mul, mul_comm]
    exact Nat.pow_right_injective Fintype.one_lt_card hcard0⟩
  let eG : GL (Fin 2) F ≃* GL (Fin 2) F₀ := Matrix.GeneralLinearGroup.mapEquiv (Fin 2) eF
  let eFu : Fˣ ≃* F₀ˣ := Units.mapEquiv eF.toMulEquiv
  let eKu : Kˣ ≃* K₀ˣ := Units.mapEquiv eK.toMulEquiv
  have heG_scalar : ∀ a : Fˣ, eG (Matrix.GeneralLinearGroup.scalar (Fin 2) a) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (eFu a) := fun a ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [eG, eFu, Matrix.scalar_apply]
  have heG_diag : ∀ a b : Fˣ, eG (TauCeti.diagGL ![a, b]) = TauCeti.diagGL ![eFu a, eFu b] :=
    fun a b ↦ by
      ext i j; fin_cases i <;> fin_cases j <;> simp [eG, eFu]
  have heG_jordan : ∀ a : Fˣ,
      eG (TauCeti.jordanGL a (1 : F)) = TauCeti.jordanGL (eFu a) (1 : F₀) := fun a ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [eG, eFu]
  have heG_det : ∀ g : GL (Fin 2) F,
      Matrix.GeneralLinearGroup.det (eG g) = eFu (Matrix.GeneralLinearGroup.det g) := fun g ↦ by
    ext; simp [eG, eFu, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  have heG_norm : ∀ z : Kˣ,
      eFu (TauCeti.Algebra.normUnits F z) = TauCeti.Algebra.normUnits F₀ (eKu z) := fun z ↦ by
    apply Units.ext
    apply (algebraMap F₀ K₀).injective
    have h1 : ((eFu (TauCeti.Algebra.normUnits F z) : F₀ˣ) : F₀) =
        eF (Algebra.norm F (z : K)) := by simp [eFu, TauCeti.Algebra.coe_normUnits]
    rw [h1, halg, algebraMap_norm_eq_pow_succ, map_pow,
      TauCeti.Algebra.coe_normUnits, algebraMap_norm_eq_pow_succ, hcard_F₀]
    rfl
  have hst_pt : ∀ (α : Fˣ →* ℂˣ) (g : GL (Fin 2) F),
      (TauCeti.GL2SteinbergTwist F α).character g =
        (TauCeti.GL2SteinbergTwist F₀ (α.comp eFu.symm.toMonoidHom)).character (eG g) := fun α ↦ by
    have hcf : TauCeti.ClassFunction.ofFDRep (TauCeti.GL2SteinbergTwist F α) =
        ⟨(TauCeti.GL2SteinbergTwist F₀ (α.comp eFu.symm.toMonoidHom)).character ∘ eG,
          TauCeti.ClassFunction.mem_iff.mpr fun s t ↦ by
            simpa only [Function.comp_apply, map_mul, map_inv] using
              FDRep.char_conj (TauCeti.GL2SteinbergTwist F₀ (α.comp eFu.symm.toMonoidHom))
                (eG s) (eG t)⟩ :=
      TauCeti.ClassFunction.ext_gl2NormalForm K
        (fun a ↦ by
          rw [TauCeti.ClassFunction.ofFDRep_apply]
          dsimp only [Function.comp_apply]
          rw [heG_scalar, TauCeti.character_GL2SteinbergTwist_scalar,
            TauCeti.character_GL2SteinbergTwist_scalar, hcard_F₀]
          simp)
        (fun a b hab ↦ by
          rw [TauCeti.ClassFunction.ofFDRep_apply]
          dsimp only [Function.comp_apply]
          rw [heG_diag, TauCeti.character_GL2SteinbergTwist_diagGL _ hab,
            TauCeti.character_GL2SteinbergTwist_diagGL _ (eFu.injective.ne hab)]
          simp)
        (fun a ↦ by
          rw [TauCeti.ClassFunction.ofFDRep_apply]
          dsimp only [Function.comp_apply]
          rw [heG_jordan, TauCeti.character_GL2SteinbergTwist_jordanGL _ a one_ne_zero,
            TauCeti.character_GL2SteinbergTwist_jordanGL _ (eFu a) one_ne_zero])
        (fun x hx ↦ by
          obtain ⟨hx₀, hconj⟩ := isConj_map_gl2NonSplitTorusHom eF eK halg hx
          rw [TauCeti.ClassFunction.ofFDRep_apply]
          dsimp only [Function.comp_apply]
          have hc₀ := TauCeti.ClassFunction.eq_of_isConj
            (TauCeti.ClassFunction.ofFDRep
              (TauCeti.GL2SteinbergTwist F₀ (α.comp eFu.symm.toMonoidHom))) hconj
          simp only [TauCeti.ClassFunction.ofFDRep_apply] at hc₀
          rw [TauCeti.character_GL2SteinbergTwist_gl2NonSplitTorusHom _ hx, hc₀,
            TauCeti.character_GL2SteinbergTwist_gl2NonSplitTorusHom _ hx₀]
          have hnx : TauCeti.Algebra.normUnits F₀ (Units.mapEquiv eK.toMulEquiv x) =
              eFu (TauCeti.Algebra.normUnits F x) := (heG_norm x).symm
          rw [hnx]
          simp)
    intro g
    exact (TauCeti.ClassFunction.ofFDRep_apply _ g).symm.trans
      (congrFun (congrArg Subtype.val hcf) g)
  have hps_pt : ∀ (α β : Fˣ →* ℂˣ) (g : GL (Fin 2) F),
      (TauCeti.GL2PrincipalSeries F α β).character g =
        (TauCeti.GL2PrincipalSeries F₀ (α.comp eFu.symm.toMonoidHom)
          (β.comp eFu.symm.toMonoidHom)).character (eG g) := fun α β ↦ by
    have hcf : TauCeti.ClassFunction.ofFDRep (TauCeti.GL2PrincipalSeries F α β) =
        ⟨(TauCeti.GL2PrincipalSeries F₀ (α.comp eFu.symm.toMonoidHom)
            (β.comp eFu.symm.toMonoidHom)).character ∘ eG,
          TauCeti.ClassFunction.mem_iff.mpr fun s t ↦ by
            simpa only [Function.comp_apply, map_mul, map_inv] using
              FDRep.char_conj (TauCeti.GL2PrincipalSeries F₀ (α.comp eFu.symm.toMonoidHom)
                (β.comp eFu.symm.toMonoidHom)) (eG s) (eG t)⟩ :=
      TauCeti.ClassFunction.ext_gl2NormalForm K
        (fun a ↦ by
          rw [TauCeti.ClassFunction.ofFDRep_apply]
          dsimp only [Function.comp_apply]
          rw [heG_scalar, TauCeti.character_GL2PrincipalSeries_scalar,
            TauCeti.character_GL2PrincipalSeries_scalar, hcard_F₀]
          simp)
        (fun a b hab ↦ by
          rw [TauCeti.ClassFunction.ofFDRep_apply]
          dsimp only [Function.comp_apply]
          rw [heG_diag, TauCeti.character_GL2PrincipalSeries_diagGL _ _ hab,
            TauCeti.character_GL2PrincipalSeries_diagGL _ _ (eFu.injective.ne hab)]
          simp)
        (fun a ↦ by
          rw [TauCeti.ClassFunction.ofFDRep_apply]
          dsimp only [Function.comp_apply]
          rw [heG_jordan, TauCeti.character_GL2PrincipalSeries_jordanGL _ _ a one_ne_zero,
            TauCeti.character_GL2PrincipalSeries_jordanGL _ _ (eFu a) one_ne_zero]
          simp)
        (fun x hx ↦ by
          obtain ⟨hx₀, hconj⟩ := isConj_map_gl2NonSplitTorusHom eF eK halg hx
          rw [TauCeti.ClassFunction.ofFDRep_apply]
          dsimp only [Function.comp_apply]
          have hc₀ := TauCeti.ClassFunction.eq_of_isConj
            (TauCeti.ClassFunction.ofFDRep (TauCeti.GL2PrincipalSeries F₀
              (α.comp eFu.symm.toMonoidHom) (β.comp eFu.symm.toMonoidHom))) hconj
          simp only [TauCeti.ClassFunction.ofFDRep_apply] at hc₀
          rw [TauCeti.character_GL2PrincipalSeries_gl2NonSplitTorusHom _ _ hx, hc₀,
            TauCeti.character_GL2PrincipalSeries_gl2NonSplitTorusHom _ _ hx₀])
    intro g
    exact (TauCeti.ClassFunction.ofFDRep_apply _ g).symm.trans
      (congrFun (congrArg Subtype.val hcf) g)
  let ψ₀ : AddChar F₀ ℂ := ψ.compAddMonoidHom eF.symm.toAddMonoidHom
  have hψ₀ : ψ₀ ≠ 1 := fun h ↦ by
    have h1 : ψ = 1 := AddChar.ext_iff.mpr fun x ↦ by
      have := DFunLike.congr_fun h (eF x)
      simpa [ψ₀] using this
    exact hψ h1
  have hcls₀ := TauCeti.irreducibleCharacters_GL2_eq_union F₀ K₀ hψ₀
  ext θ
  constructor
  · intro hθ
    have hθ₀ : θ ∘ eG.symm ∈ TauCeti.irreducibleCharacters ℂ (GL (Fin 2) F₀) :=
      irreducibleCharacters_comp_mulEquiv eG hθ
    rw [hcls₀] at hθ₀
    rcases hθ₀ with (((⟨α₀, hα₀⟩ | ⟨α₀, hα₀⟩) | ⟨⟨α₀, β₀⟩, hαβ₀, hα₀⟩) | ⟨lam₀, hlam₀, hlam⟩)
    · left; left; left
      refine ⟨α₀.comp eFu.toMonoidHom, funext fun g ↦ ?_⟩
      have hg := congrFun hα₀ (eG g)
      simpa only [Function.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        eG.symm_apply_apply, TauCeti.character_GL2Linear, heG_det] using hg
    · left; left; right
      refine ⟨α₀.comp eFu.toMonoidHom, funext fun g ↦ ?_⟩
      have hg := congrFun hα₀ (eG g)
      simp only [Function.comp_apply, eG.symm_apply_apply] at hg
      have h1 := hst_pt (α₀.comp eFu.toMonoidHom) g
      have hcomp : (α₀.comp eFu.toMonoidHom).comp eFu.symm.toMonoidHom = α₀ :=
        MonoidHom.ext fun u ↦ by simp
      rw [hcomp] at h1
      exact h1.trans hg
    · left; right
      refine ⟨(α₀.comp eFu.toMonoidHom, β₀.comp eFu.toMonoidHom), fun h ↦ hαβ₀
        (MonoidHom.ext fun u ↦ by
          obtain ⟨v, rfl⟩ := eFu.surjective u
          exact DFunLike.congr_fun h v),
        funext fun g ↦ ?_⟩
      have hg := congrFun hα₀ (eG g)
      simp only [Function.comp_apply, eG.symm_apply_apply] at hg
      have h1 := hps_pt (α₀.comp eFu.toMonoidHom) (β₀.comp eFu.toMonoidHom) g
      have hcompα : (α₀.comp eFu.toMonoidHom).comp eFu.symm.toMonoidHom = α₀ :=
        MonoidHom.ext fun u ↦ by simp
      have hcompβ : (β₀.comp eFu.toMonoidHom).comp eFu.symm.toMonoidHom = β₀ :=
        MonoidHom.ext fun u ↦ by simp
      rw [hcompα, hcompβ] at h1
      exact h1.trans hg
    · right
      refine ⟨lam₀.comp eKu.toMonoidHom, fun h ↦ hlam₀ (MonoidHom.ext fun z₀ ↦ by
        obtain ⟨z, rfl⟩ := eKu.surjective z₀
        have hz := DFunLike.congr_fun h z
        simp only [MonoidHom.comp_apply, powMonoidHom_apply, map_pow] at hz ⊢
        rw [hcard_F₀]; exact hz),
        funext fun g ↦ ?_⟩
      have hg := congrFun hlam (eG g)
      simp only [Function.comp_apply, eG.symm_apply_apply] at hg
      have hcusp : TauCeti.GL2CuspidalVirtualCharacter F K (lam₀.comp eKu.toMonoidHom) ψ =
          ⟨(TauCeti.GL2CuspidalVirtualCharacter F₀ K₀ lam₀ ψ₀).1 ∘ eG,
            TauCeti.ClassFunction.mem_iff.mpr fun s t ↦ by
              simpa only [Function.comp_apply, map_mul, map_inv] using
                (TauCeti.ClassFunction.eq_of_isConj
                  (TauCeti.GL2CuspidalVirtualCharacter F₀ K₀ lam₀ ψ₀)
                  (isConj_iff.mpr ⟨eG t, rfl⟩)).symm⟩ :=
        TauCeti.ClassFunction.ext_gl2NormalForm K
          (fun a ↦ by
            have halg_u : Units.map (algebraMap F₀ K₀ : F₀ →* K₀) (eFu a) =
                eKu (Units.map (algebraMap F K : F →* K) a) := Units.ext (halg (a : F))
            dsimp only [Function.comp_apply]
            rw [heG_scalar, TauCeti.GL2CuspidalVirtualCharacter_apply_scalar,
              TauCeti.GL2CuspidalVirtualCharacter_apply_scalar, halg_u, hcard_F₀]
            rfl)
          (fun a b hab ↦ by
            dsimp only [Function.comp_apply]
            rw [heG_diag, TauCeti.GL2CuspidalVirtualCharacter_apply_diagGL _ _ (t := ![a, b])
                (by simpa using hab),
              TauCeti.GL2CuspidalVirtualCharacter_apply_diagGL _ _ (t := ![eFu a, eFu b])
                (by simpa using eFu.injective.ne hab)])
          (fun a ↦ by
            have halg_u : Units.map (algebraMap F₀ K₀ : F₀ →* K₀) (eFu a) =
                eKu (Units.map (algebraMap F K : F →* K) a) := Units.ext (halg (a : F))
            dsimp only [Function.comp_apply]
            rw [heG_jordan, TauCeti.GL2CuspidalVirtualCharacter_apply_jordanGL _ hψ a one_ne_zero,
              TauCeti.GL2CuspidalVirtualCharacter_apply_jordanGL _ hψ₀ (eFu a) one_ne_zero, halg_u]
            rfl)
          (fun x hx ↦ by
            obtain ⟨hx₀, hconj⟩ := isConj_map_gl2NonSplitTorusHom eF eK halg hx
            dsimp only [Function.comp_apply]
            rw [TauCeti.GL2CuspidalVirtualCharacter_apply_gl2NonSplitTorusHom _ _ hx,
              TauCeti.ClassFunction.eq_of_isConj
                (TauCeti.GL2CuspidalVirtualCharacter F₀ K₀ lam₀ ψ₀) hconj,
              TauCeti.GL2CuspidalVirtualCharacter_apply_gl2NonSplitTorusHom _ _ hx₀, hcard_F₀]
            simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_pow]
            rfl)
      exact (congrFun (congrArg Subtype.val hcusp) g).trans hg
  · rintro (((⟨α, rfl⟩ | ⟨α, rfl⟩) | ⟨⟨α, β⟩, hαβ, rfl⟩) | ⟨lam, hlam, rfl⟩)
    · exact TauCeti.character_GL2Linear_mem_irreducibleCharacters α
    · have hmem : (TauCeti.GL2SteinbergTwist F₀ (α.comp eFu.symm.toMonoidHom)).character ∈
          TauCeti.irreducibleCharacters ℂ (GL (Fin 2) F₀) :=
        TauCeti.character_GL2SteinbergTwist_mem_irreducibleCharacters F₀ _
      have htrans := irreducibleCharacters_comp_mulEquiv eG.symm hmem
      convert htrans using 1
      ext g
      simpa only [Function.comp_apply, MulEquiv.symm_symm] using hst_pt α g
    · have hαβ' : α ≠ β := hαβ
      have hne₀ : α.comp eFu.symm.toMonoidHom ≠ β.comp eFu.symm.toMonoidHom := fun h ↦ hαβ'
        (MonoidHom.ext fun u ↦ by
          have hu := DFunLike.congr_fun h (eFu u)
          simpa using hu)
      have hmem : (TauCeti.GL2PrincipalSeries F₀ (α.comp eFu.symm.toMonoidHom)
          (β.comp eFu.symm.toMonoidHom)).character ∈
          TauCeti.irreducibleCharacters ℂ (GL (Fin 2) F₀) :=
        TauCeti.character_GL2PrincipalSeries_mem_irreducibleCharacters F₀ hne₀
      have htrans := irreducibleCharacters_comp_mulEquiv eG.symm hmem
      convert htrans using 1
      ext g
      simpa only [Function.comp_apply, MulEquiv.symm_symm] using hps_pt α β g
    · exact TauCeti.GL2CuspidalVirtualCharacter_mem_irreducibleCharacters hlam hψ

end CharacterTableUniv

/-! ### 2. Character-Table Values on `c₁, c₂, c₃, c₄` -/

section CharacterValuesLinear

variable {F : Type*} [Field F]

/-- Linear character `L_α` at `c₁(x)`. -/
theorem character_GL2Linear_gl2C1 (α : Fˣ →* ℂˣ) (x : Fˣ) :
    (TauCeti.GL2Linear F α).character (gl2C1 x) = (α (x ^ 2) : ℂ) := by
  rw [gl2C1_def]
  exact TauCeti.character_GL2Linear_scalar α x

/-- Linear character `L_α` at `c₂(x)`. -/
theorem character_GL2Linear_gl2C2 (α : Fˣ →* ℂˣ) (x : Fˣ) :
    (TauCeti.GL2Linear F α).character (gl2C2 x) = (α (x ^ 2) : ℂ) := by
  rw [gl2C2_def]
  exact TauCeti.character_GL2Linear_jordanGL α x 1

/-- Linear character `L_α` at `c₃(x, y)`. -/
theorem character_GL2Linear_gl2C3 (α : Fˣ →* ℂˣ) (x y : Fˣ) :
    (TauCeti.GL2Linear F α).character (gl2C3 x y) = (α (x * y) : ℂ) := by
  rw [gl2C3_def]
  exact TauCeti.character_GL2Linear_diagGL α x y

/-- Linear character `L_α` at `c₄(z)`. -/
theorem character_GL2Linear_gl2C4 {K : Type*} [Field K] [Algebra F K]
    [Algebra.IsQuadraticExtension F K] {ε : Fˣ} {r : K}
    (hr_sq : r ^ 2 = algebraMap F K (ε : F)) (hns : ¬ IsSquare (ε : F)) (α : Fˣ →* ℂˣ)
    (z : Kˣ) :
    (TauCeti.GL2Linear F α).character (gl2C4 r hr_sq hns z) =
      (α (TauCeti.Algebra.normUnits F z) : ℂ) := by
  rw [TauCeti.character_GL2Linear, det_gl2C4]

end CharacterValuesLinear

section CharacterValuesSplit

variable {F : Type*} [Field F] [Fintype F]

/-- Steinberg twist `S_α` at `c₁(x)`. -/
theorem character_GL2SteinbergTwist_gl2C1 (α : Fˣ →* ℂˣ) (x : Fˣ) :
    (TauCeti.GL2SteinbergTwist F α).character (gl2C1 x) = (Fintype.card F : ℂ) * α (x ^ 2) := by
  rw [gl2C1_def]
  exact TauCeti.character_GL2SteinbergTwist_scalar α x

/-- Steinberg twist `S_α` at `c₂(x)`. -/
theorem character_GL2SteinbergTwist_gl2C2 (α : Fˣ →* ℂˣ) (x : Fˣ) :
    (TauCeti.GL2SteinbergTwist F α).character (gl2C2 x) = 0 := by
  rw [gl2C2_def]
  exact TauCeti.character_GL2SteinbergTwist_jordanGL α x one_ne_zero

/-- Steinberg twist `S_α` at `c₃(x, y)` (`x ≠ y`). -/
theorem character_GL2SteinbergTwist_gl2C3 (α : Fˣ →* ℂˣ) {x y : Fˣ} (hxy : x ≠ y) :
    (TauCeti.GL2SteinbergTwist F α).character (gl2C3 x y) = (α (x * y) : ℂ) := by
  rw [gl2C3_def]
  exact TauCeti.character_GL2SteinbergTwist_diagGL α hxy

/-- Principal-series character `P_{α,β}` at `c₁(x)`. -/
theorem character_GL2PrincipalSeries_gl2C1 (α β : Fˣ →* ℂˣ) (x : Fˣ) :
    (TauCeti.GL2PrincipalSeries F α β).character (gl2C1 x) =
      ((Fintype.card F : ℂ) + 1) * ((α x : ℂ) * (β x : ℂ)) := by
  rw [gl2C1_def]
  exact TauCeti.character_GL2PrincipalSeries_scalar α β x

/-- Principal-series character `P_{α,β}` at `c₂(x)`. -/
theorem character_GL2PrincipalSeries_gl2C2 (α β : Fˣ →* ℂˣ) (x : Fˣ) :
    (TauCeti.GL2PrincipalSeries F α β).character (gl2C2 x) = (α x : ℂ) * (β x : ℂ) := by
  rw [gl2C2_def]
  exact TauCeti.character_GL2PrincipalSeries_jordanGL α β x one_ne_zero

/-- Principal-series character `P_{α,β}` at `c₃(x, y)` (`x ≠ y`). -/
theorem character_GL2PrincipalSeries_gl2C3 (α β : Fˣ →* ℂˣ) {x y : Fˣ} (hxy : x ≠ y) :
    (TauCeti.GL2PrincipalSeries F α β).character (gl2C3 x y) =
      (α x : ℂ) * (β y : ℂ) + (α y : ℂ) * (β x : ℂ) := by
  rw [gl2C3_def]
  exact TauCeti.character_GL2PrincipalSeries_diagGL α β hxy

end CharacterValuesSplit

section CharacterValuesQuadratic

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
  [Algebra.IsQuadraticExtension F K]

/-- Steinberg twist `S_α` at `c₄(z)` (`z ∉ F`). -/
theorem character_GL2SteinbergTwist_gl2C4 {ε : Fˣ} {r : K}
    (hr_sq : r ^ 2 = algebraMap F K (ε : F)) (hns : ¬ IsSquare (ε : F)) (α : Fˣ →* ℂˣ)
    {z : Kˣ} (hz : (z : K) ∉ Set.range (algebraMap F K)) :
    (TauCeti.GL2SteinbergTwist F α).character (gl2C4 r hr_sq hns z) =
      -(α (TauCeti.Algebra.normUnits F z) : ℂ) := by
  have hc := TauCeti.ClassFunction.eq_of_isConj
    (TauCeti.ClassFunction.ofFDRep (TauCeti.GL2SteinbergTwist F α))
    (isConj_gl2C4_gl2NonSplitTorusHom hr_sq hns hz)
  simp only [TauCeti.ClassFunction.ofFDRep_apply] at hc
  rw [hc, TauCeti.character_GL2SteinbergTwist_gl2NonSplitTorusHom α hz]

/-- Principal-series character `P_{α,β}` at `c₄(z)` (`z ∉ F`). -/
theorem character_GL2PrincipalSeries_gl2C4 {ε : Fˣ} {r : K}
    (hr_sq : r ^ 2 = algebraMap F K (ε : F)) (hns : ¬ IsSquare (ε : F)) (α β : Fˣ →* ℂˣ)
    {z : Kˣ} (hz : (z : K) ∉ Set.range (algebraMap F K)) :
    (TauCeti.GL2PrincipalSeries F α β).character (gl2C4 r hr_sq hns z) = 0 := by
  have hc := TauCeti.ClassFunction.eq_of_isConj
    (TauCeti.ClassFunction.ofFDRep (TauCeti.GL2PrincipalSeries F α β))
    (isConj_gl2C4_gl2NonSplitTorusHom hr_sq hns hz)
  simp only [TauCeti.ClassFunction.ofFDRep_apply] at hc
  rw [hc, TauCeti.character_GL2PrincipalSeries_gl2NonSplitTorusHom α β hz]

/-- Cuspidal character `W_λ` at `c₁(x)`. -/
theorem gl2CuspidalVirtualCharacter_gl2C1 (lam : Kˣ →* ℂˣ) (ψ : AddChar F ℂ) (x : Fˣ) :
    (TauCeti.GL2CuspidalVirtualCharacter F K lam ψ).1 (gl2C1 x) =
      ((Fintype.card F : ℂ) - 1) * lam (Units.map (algebraMap F K : F →* K) x) := by
  rw [gl2C1_def]
  exact TauCeti.GL2CuspidalVirtualCharacter_apply_scalar lam ψ x

/-- Cuspidal character `W_λ` at `c₂(x)`. -/
theorem gl2CuspidalVirtualCharacter_gl2C2 (lam : Kˣ →* ℂˣ) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    (x : Fˣ) :
    (TauCeti.GL2CuspidalVirtualCharacter F K lam ψ).1 (gl2C2 x) =
      -(lam (Units.map (algebraMap F K : F →* K) x) : ℂ) := by
  rw [gl2C2_def]
  exact TauCeti.GL2CuspidalVirtualCharacter_apply_jordanGL lam hψ x one_ne_zero

/-- Cuspidal character `W_λ` at `c₃(x, y)` (`x ≠ y`). -/
theorem gl2CuspidalVirtualCharacter_gl2C3 (lam : Kˣ →* ℂˣ) (ψ : AddChar F ℂ) {x y : Fˣ}
    (hxy : x ≠ y) :
    (TauCeti.GL2CuspidalVirtualCharacter F K lam ψ).1 (gl2C3 x y) = 0 := by
  rw [gl2C3_def]
  exact TauCeti.GL2CuspidalVirtualCharacter_apply_diagGL lam ψ (by simpa using hxy)

/-- Cuspidal character `W_λ` at `c₄(z)` (`z ∉ F`). -/
theorem gl2CuspidalVirtualCharacter_gl2C4 {ε : Fˣ} {r : K}
    (hr_sq : r ^ 2 = algebraMap F K (ε : F)) (hns : ¬ IsSquare (ε : F)) (lam : Kˣ →* ℂˣ)
    (ψ : AddChar F ℂ) {z : Kˣ} (hz : (z : K) ∉ Set.range (algebraMap F K)) :
    (TauCeti.GL2CuspidalVirtualCharacter F K lam ψ).1 (gl2C4 r hr_sq hns z) =
      -((lam z : ℂ) + lam (z ^ Fintype.card F)) := by
  rw [TauCeti.ClassFunction.eq_of_isConj (TauCeti.GL2CuspidalVirtualCharacter F K lam ψ)
      (isConj_gl2C4_gl2NonSplitTorusHom hr_sq hns hz),
    TauCeti.GL2CuspidalVirtualCharacter_apply_gl2NonSplitTorusHom lam ψ hz]

end CharacterValuesQuadratic

end Papers.arxiv_2610_38472
