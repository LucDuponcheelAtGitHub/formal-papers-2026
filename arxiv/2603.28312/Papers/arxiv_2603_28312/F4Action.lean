module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhui Shen, Zhiyang Tan, "Coxeter Graphs
   for Super Weyl Groups of Exceptional Classical Lie Superalgebras", arXiv:2603.28312,
   https://arxiv.org/abs/2603.28312v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2603_28312.F4Basic
import Mathlib.Data.Finset.Image

/-!
# Generating Reflections and Super Weyl Group Action for $F(4)$

Formalization of the reflection action on the 576 fundamental systems of $F(4)$ in Section 3.2
of Yuhui Shen and Zhiyang Tan, *Coxeter Graphs for Super Weyl Groups of Exceptional Classical Lie
Superalgebras* (`arXiv:2603.28312v2`).

## Main declarations

- `Papers.arxiv_2603_28312.reflectionFinsetF4`: action of the 5 generating reflections on a
  finite set of roots in the $F(4)$ weight space.
- `Papers.arxiv_2603_28312.stepParamF4`,
  `Papers.arxiv_2603_28312.reflectionFinsetF4_paramToFundSysF4`: explicit transition formula on
  the 576-element parameter space `FundSysParamF4` under each generating reflection.
- `Papers.arxiv_2603_28312.reflectionFinsetF4_mem_fundamentalSystemsF4`,
  `Papers.arxiv_2603_28312.reflectionFinsetF4_involutive`: invariance and involutivity of the 5
  generating reflections on `fundamentalSystemsF4 K`.
- `Papers.arxiv_2603_28312.genF4`, `Papers.arxiv_2603_28312.genF4_inv`,
  `Papers.arxiv_2603_28312.genF4_injective`, `Papers.arxiv_2603_28312.superWeylGroupF4`: the
  5 involutive permutation generators and the super Weyl group $\widehat{\mathscr{C}}(F(4))$.

## Source correspondence

- `Exceptional.tex` (`arXiv:2603.28312v2`, Section 3.2, lines
  538–620): reflection action on the 6 families of fundamental systems of $F(4)$.
-/

public section

namespace Papers.arxiv_2603_28312

/-! ### Reflection action and super Weyl group $\widehat{\mathscr{C}}(F(4))$ -/

section ReflectionGroup

variable (K : Type*) [Field K]

/-- Action of the `i`-th generating reflection (`i = 0, 1, 2, 3, 4`, corresponding to
$\varepsilon_1 - \varepsilon_2, \varepsilon_3 - \varepsilon_1, \varepsilon_3, \gamma, -\delta$)
on a finite set of roots in the $F(4)$ weight space. -/
@[expose] noncomputable def reflectionFinsetF4 [DecidableEq K] (i : Fin 5)
    (F : Finset (Fin 4 → K)) : Finset (Fin 4 → K) :=
  match i with
  | 3 => LieSuperalgebra.oddRootReflectionFinset (bilinFormF4 K) (extStdPiF4 K 3) F
  | _ => LieSuperalgebra.evenRootReflectionFinset (bilinFormF4 K) (extStdPiF4 K i) F

/-- Combinatorial transition map on the 576-element parameter space `FundSysParamF4` induced by
the `i`-th generating reflection (`i = 0, 1, 2, 3, 4`). -/
@[expose] def stepParamF4 (i : Fin 5) (p : FundSysParamF4) : FundSysParamF4 :=
  let ⟨c, u₀, u₁, u₂, u₃, τ⟩ := p
  match i with
  | 0 => ⟨c, u₀, u₂, u₁, u₃, Equiv.swap 0 1 * τ⟩
  | 1 => ⟨c, u₀, u₃, u₂, u₁, Equiv.swap 0 2 * τ⟩
  | 2 => ⟨c, u₀, u₁, u₂, !u₃, τ⟩
  | 4 => ⟨c, !u₀, u₁, u₂, u₃, τ⟩
  | 3 =>
    let a₀ := u₀
    let a₁ := ![u₁, u₂, u₃] (τ 0)
    let a₂ := ![u₁, u₂, u₃] (τ 1)
    let a₃ := ![u₁, u₂, u₃] (τ 2)
    if c = 0 ∧ (a₀ == a₁ && a₁ == a₂ && a₂ == a₃) then
      ⟨1, u₀, !u₁, !u₂, !u₃, τ * Equiv.swap 0 2⟩
    else if c = 1 ∧ (a₀ != a₁ && a₁ == a₂ && a₂ == a₃) then
      ⟨0, u₀, !u₁, !u₂, !u₃, τ * Equiv.swap 0 2⟩
    else if c = 1 ∧ (a₀ != a₁ && a₁ == a₂ && a₂ != a₃) then ⟨2, u₀, u₁, u₂, u₃, τ⟩
    else if c = 2 ∧ (a₀ != a₁ && a₁ == a₂ && a₂ != a₃) then ⟨1, u₀, u₁, u₂, u₃, τ⟩
    else if c = 2 ∧ (a₀ != a₁ && a₁ != a₂ && a₂ != a₃) then ⟨3, u₀, u₁, u₂, u₃, τ⟩
    else if c = 3 ∧ (a₀ != a₁ && a₁ != a₂ && a₂ != a₃) then ⟨2, u₀, u₁, u₂, u₃, τ⟩
    else if c = 3 ∧ (a₀ == a₁ && a₁ != a₂ && a₂ == a₃) then ⟨5, u₀, u₁, u₂, u₃, τ⟩
    else if c = 5 ∧ (a₀ == a₁ && a₁ != a₂ && a₂ == a₃) then ⟨3, u₀, u₁, u₂, u₃, τ⟩
    else if c = 3 ∧ (a₀ != a₁ && a₁ != a₂ && a₂ == a₃) then ⟨4, u₀, u₁, u₂, u₃, τ⟩
    else if c = 4 ∧ (a₀ != a₁ && a₁ != a₂ && a₂ == a₃) then ⟨3, u₀, u₁, u₂, u₃, τ⟩
    else p

@[simp] theorem stepParamF4_apply_zero (p : FundSysParamF4) :
    stepParamF4 0 p = ⟨p.1, p.2.1, p.2.2.2.1, p.2.2.1, p.2.2.2.2.1,
      Equiv.swap 0 1 * p.2.2.2.2.2⟩ := rfl

@[simp] theorem stepParamF4_apply_one (p : FundSysParamF4) :
    stepParamF4 1 p = ⟨p.1, p.2.1, p.2.2.2.2.1, p.2.2.2.1, p.2.2.1,
      Equiv.swap 0 2 * p.2.2.2.2.2⟩ := rfl

@[simp] theorem stepParamF4_apply_two (p : FundSysParamF4) :
    stepParamF4 2 p = ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, !p.2.2.2.2.1, p.2.2.2.2.2⟩ := rfl

@[simp] theorem stepParamF4_apply_four (p : FundSysParamF4) :
    stepParamF4 4 p = ⟨p.1, !p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩ := rfl

@[simp] theorem stepParamF4_apply_three (c : Fin 6) (u₀ u₁ u₂ u₃ : Bool) (τ : Equiv.Perm (Fin 3)) :
    stepParamF4 3 ⟨c, u₀, u₁, u₂, u₃, τ⟩ =
      let a₀ := u₀
      let a₁ := ![u₁, u₂, u₃] (τ 0)
      let a₂ := ![u₁, u₂, u₃] (τ 1)
      let a₃ := ![u₁, u₂, u₃] (τ 2)
      if c = 0 ∧ (a₀ == a₁ && a₁ == a₂ && a₂ == a₃) then
        ⟨1, u₀, !u₁, !u₂, !u₃, τ * Equiv.swap 0 2⟩
      else if c = 1 ∧ (a₀ != a₁ && a₁ == a₂ && a₂ == a₃) then
        ⟨0, u₀, !u₁, !u₂, !u₃, τ * Equiv.swap 0 2⟩
      else if c = 1 ∧ (a₀ != a₁ && a₁ == a₂ && a₂ != a₃) then ⟨2, u₀, u₁, u₂, u₃, τ⟩
      else if c = 2 ∧ (a₀ != a₁ && a₁ == a₂ && a₂ != a₃) then ⟨1, u₀, u₁, u₂, u₃, τ⟩
      else if c = 2 ∧ (a₀ != a₁ && a₁ != a₂ && a₂ != a₃) then ⟨3, u₀, u₁, u₂, u₃, τ⟩
      else if c = 3 ∧ (a₀ != a₁ && a₁ != a₂ && a₂ != a₃) then ⟨2, u₀, u₁, u₂, u₃, τ⟩
      else if c = 3 ∧ (a₀ == a₁ && a₁ != a₂ && a₂ == a₃) then ⟨5, u₀, u₁, u₂, u₃, τ⟩
      else if c = 5 ∧ (a₀ == a₁ && a₁ != a₂ && a₂ == a₃) then ⟨3, u₀, u₁, u₂, u₃, τ⟩
      else if c = 3 ∧ (a₀ != a₁ && a₁ != a₂ && a₂ == a₃) then ⟨4, u₀, u₁, u₂, u₃, τ⟩
      else if c = 4 ∧ (a₀ != a₁ && a₁ != a₂ && a₂ == a₃) then ⟨3, u₀, u₁, u₂, u₃, τ⟩
      else ⟨c, u₀, u₁, u₂, u₃, τ⟩ := rfl

private lemma evenRootReflection_F4_linear (α : Fin 4 → K) :
    let f := LieSuperalgebra.evenRootReflection (bilinFormF4 K) α
    (∀ u v, f (u + v) = f u + f v) ∧ (∀ u v, f (u - v) = f u - f v) ∧
      (∀ u, f (-u) = -f u) ∧ (∀ (a : K) u, f (a • u) = a • f u) := by
  refine ⟨fun u v ↦ ?_, fun u v ↦ ?_, fun u ↦ ?_, fun a u ↦ ?_⟩
  · simp only [LieSuperalgebra.evenRootReflection_def, map_add, LinearMap.add_apply]; module
  · simp only [LieSuperalgebra.evenRootReflection_def, map_sub, LinearMap.sub_apply]; module
  · simp only [LieSuperalgebra.evenRootReflection_def, map_neg, LinearMap.neg_apply]; module
  · simp only [LieSuperalgebra.evenRootReflection_def, map_smul, LinearMap.smul_apply,
      smul_eq_mul]; module

private lemma caseSetF4_image [DecidableEq K] (f : (Fin 4 → K) → (Fin 4 → K))
    (hadd : ∀ u v, f (u + v) = f u + f v) (hsub : ∀ u v, f (u - v) = f u - f v)
    (hneg : ∀ u, f (-u) = -f u) (hsmul : ∀ (a : K) u, f (a • u) = a • f u)
    (c : Fin 6) (d e₁ e₂ e₃ : Fin 4 → K) :
    (caseSetF4 K c d e₁ e₂ e₃).image f = caseSetF4 K c (f d) (f e₁) (f e₂) (f e₃) := by
  fin_cases c <;> simp [hadd, hsub, hneg, hsmul]

private lemma r0F4_apply [CharZero K] (v : Fin 4 → K) :
    LieSuperalgebra.evenRootReflection (bilinFormF4 K) (extStdPiF4 K 0) v =
      ![v 1, v 0, v 2, v 3] := by
  ext j; have h2 : (2 : K) ≠ 0 := by norm_num
  fin_cases j <;> simp [LieSuperalgebra.evenRootReflection_def, bilinFormF4_apply] <;>
    field_simp [h2] <;> ring

private lemma r1F4_apply [CharZero K] (v : Fin 4 → K) :
    LieSuperalgebra.evenRootReflection (bilinFormF4 K) (extStdPiF4 K 1) v =
      ![v 2, v 1, v 0, v 3] := by
  ext j; have h2 : (2 : K) ≠ 0 := by norm_num
  fin_cases j <;> simp [LieSuperalgebra.evenRootReflection_def, bilinFormF4_apply] <;>
    field_simp [h2] <;> ring

/-- Reflection across $\varepsilon_3$ (`extStdPiF4 K 2`) negates the 3rd coordinate
($\varepsilon_3$). -/
theorem r2F4_apply (v : Fin 4 → K) :
    LieSuperalgebra.evenRootReflection (bilinFormF4 K) (extStdPiF4 K 2) v =
      ![v 0, v 1, -v 2, v 3] := by
  ext j; fin_cases j <;> simp [LieSuperalgebra.evenRootReflection_def, bilinFormF4_apply]; ring

/-- Reflection across $-\delta$ (`extStdPiF4 K 4`) negates the 4th coordinate ($\delta$). -/
theorem r4F4_apply [CharZero K] (v : Fin 4 → K) :
    LieSuperalgebra.evenRootReflection (bilinFormF4 K) (extStdPiF4 K 4) v =
      ![v 0, v 1, v 2, -v 3] := by
  ext j; have hm3 : (-3 : K) ≠ 0 := by norm_num
  fin_cases j <;> simp [LieSuperalgebra.evenRootReflection_def, bilinFormF4_apply];
    field_simp [hm3]; ring

/-- Expansion of the standard isotropic odd root $\gamma$ in the signed basis
$(s\delta, t_{\tau(0)}\varepsilon_{\tau(0)}, t_{\tau(1)}\varepsilon_{\tau(1)},
t_{\tau(2)}\varepsilon_{\tau(2)})$. -/
theorem γF4_eq_linComb [CharZero K] (u₀ u₁ u₂ u₃ : Bool) (τ : Equiv.Perm (Fin 3)) :
    let d := boolSignF4 K u₀ • δF4 K
    let e₁ := signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 0
    let e₂ := signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 1
    let e₃ := signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 2
    γF4 K = linCombF4 K d e₁ e₂ e₃ (boolSignF4 K u₀ / 2)
      (boolSignF4 K (![u₁, u₂, u₃] (τ 0)) / 2)
      (boolSignF4 K (![u₁, u₂, u₃] (τ 1)) / 2)
      (boolSignF4 K (![u₁, u₂, u₃] (τ 2)) / 2) := by
  ext j
  simp only [γF4_def, oddRootOfSigns_def, linCombF4_def, signedEpsF4_def, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  have hsq : ∀ b : Bool, (boolSignF4 K b / 2) * boolSignF4 K b = 1 / 2 := by
    intro b; cases b
    · simp; norm_num
    · simp
  have h01 : τ 0 ≠ τ 1 := τ.injective.ne (by decide)
  have h02 : τ 0 ≠ τ 2 := τ.injective.ne (by decide)
  have h12 : τ 1 ≠ τ 2 := τ.injective.ne (by decide)
  generalize τ 0 = i₀, τ 1 = i₁, τ 2 = i₂ at h01 h02 h12
  fin_cases j <;> fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;>
    simp at h01 h02 h12 ⊢ <;> simp [hsq]

private lemma signedEpsF4_neg_swap02 (u₁ u₂ u₃ : Bool) (τ : Equiv.Perm (Fin 3)) (r : Fin 3) :
    signedEpsF4 K (boolSignF4 K (!u₁)) (boolSignF4 K (!u₂)) (boolSignF4 K (!u₃))
      (τ * Equiv.swap 0 2) r =
    -signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ (Equiv.swap 0 2 r) := by
  simp only [signedEpsF4_def, Equiv.Perm.coe_mul, Function.comp_apply, ← neg_smul]
  congr 1
  generalize τ (Equiv.swap 0 2 r) = idx
  fin_cases idx <;> [cases u₁; cases u₂; cases u₃] <;> simp

@[simp] private lemma extStdPiF4_mk0 : extStdPiF4 K ⟨0, by decide⟩ = ε₁F4 K - ε₂F4 K := rfl
@[simp] private lemma extStdPiF4_mk1 : extStdPiF4 K ⟨1, by decide⟩ = ε₃F4 K - ε₁F4 K := rfl
@[simp] private lemma extStdPiF4_mk2 : extStdPiF4 K ⟨2, by decide⟩ = ε₃F4 K := rfl
@[simp] private lemma extStdPiF4_mk3 : extStdPiF4 K ⟨3, by decide⟩ = γF4 K := rfl
@[simp] private lemma extStdPiF4_mk4 : extStdPiF4 K ⟨4, by decide⟩ = -δF4 K := rfl

private lemma linCombF4_neg_delta (e₁ e₂ e₃ : Fin 4 → K) (a₀ a₁ a₂ a₃ : K) :
    linCombF4 K ((-1 : K) • δF4 K) e₁ e₂ e₃ a₀ a₁ a₂ a₃ =
    linCombF4 K (1 • δF4 K) e₁ e₂ e₃ (-a₀) a₁ a₂ a₃ := by
  ext j; simp only [linCombF4_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma linCombF4_neg_all_swap02 (u₁ u₂ u₃ : Bool) (τ : Equiv.Perm (Fin 3))
    (c₀ c₁ c₂ c₃ : K) :
    linCombF4 K (1 • δF4 K)
      (signedEpsF4 K (boolSignF4 K (!u₁)) (boolSignF4 K (!u₂)) (boolSignF4 K (!u₃))
        (τ * Equiv.swap 0 2) 0)
      (signedEpsF4 K (boolSignF4 K (!u₁)) (boolSignF4 K (!u₂)) (boolSignF4 K (!u₃))
        (τ * Equiv.swap 0 2) 1)
      (signedEpsF4 K (boolSignF4 K (!u₁)) (boolSignF4 K (!u₂)) (boolSignF4 K (!u₃))
        (τ * Equiv.swap 0 2) 2) c₀ c₁ c₂ c₃ =
    linCombF4 K (1 • δF4 K)
      (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 0)
      (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 1)
      (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 2)
      c₀ (-c₃) (-c₂) (-c₁) := by
  have h1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := rfl
  rw [signedEpsF4_neg_swap02, signedEpsF4_neg_swap02, signedEpsF4_neg_swap02]
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, h1]
  ext j; simp only [linCombF4_def, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring

private lemma oddReflection_setup [CharZero K]
    (u₁ u₂ u₃ : Bool) (τ : Equiv.Perm (Fin 3)) :
    (∀ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : K,
      bilinFormF4 K
        (linCombF4 K (boolSignF4 K true • δF4 K)
          (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 0)
          (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 1)
          (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 2) a₀ a₁ a₂ a₃)
        (linCombF4 K (boolSignF4 K true • δF4 K)
          (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 0)
          (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 1)
          (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 2) b₀ b₁ b₂ b₃) =
      -3 * a₀ * b₀ + a₁ * b₁ + a₂ * b₂ + a₃ * b₃) ∧
    (∀ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : K,
      linCombF4 K (boolSignF4 K true • δF4 K)
        (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 0)
        (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 1)
        (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 2) a₀ a₁ a₂ a₃ =
      linCombF4 K (boolSignF4 K true • δF4 K)
        (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 0)
        (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 1)
        (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 2) b₀ b₁ b₂ b₃ ↔
      a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃) ∧
    (γF4 K =
      linCombF4 K (boolSignF4 K true • δF4 K)
        (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 0)
        (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 1)
        (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 2)
        (boolSignF4 K true / 2) (boolSignF4 K (![u₁, u₂, u₃] (τ 0)) / 2)
        (boolSignF4 K (![u₁, u₂, u₃] (τ 1)) / 2) (boolSignF4 K (![u₁, u₂, u₃] (τ 2)) / 2)) ∧
    (∀ a₀ a₁ a₂ a₃ : K,
      -linCombF4 K (boolSignF4 K true • δF4 K)
        (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 0)
        (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 1)
        (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 2) a₀ a₁ a₂ a₃ =
      linCombF4 K (boolSignF4 K true • δF4 K)
        (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 0)
        (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 1)
        (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 2)
        (-a₀) (-a₁) (-a₂) (-a₃)) ∧
    (∀ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : K,
      linCombF4 K (boolSignF4 K true • δF4 K)
        (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 0)
        (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 1)
        (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 2) a₀ a₁ a₂ a₃ +
      linCombF4 K (boolSignF4 K true • δF4 K)
        (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 0)
        (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 1)
        (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 2) b₀ b₁ b₂ b₃ =
      linCombF4 K (boolSignF4 K true • δF4 K)
        (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 0)
        (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 1)
        (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 2)
        (a₀ + b₀) (a₁ + b₁) (a₂ + b₂) (a₃ + b₃)) :=
  ⟨linCombF4_bilin K true u₁ u₂ u₃ τ, linCombF4_eq_iff K true u₁ u₂ u₃ τ,
    γF4_eq_linComb K true u₁ u₂ u₃ τ, linCombF4_neg K _ _ _ _, linCombF4_add K _ _ _ _⟩

private abbrev QuadZ := ℤ × ℤ × ℤ × ℤ

private def embedQuadZ (d e₀ e₁ e₂ : Fin 4 → K) (q : QuadZ) : Fin 4 → K :=
  linCombF4 K d e₀ e₁ e₂ ((q.1 : K) / 2) ((q.2.1 : K) / 2) ((q.2.2.1 : K) / 2) ((q.2.2.2 : K) / 2)

private def bilinQuadZ (a b : QuadZ) : ℤ :=
  -3 * a.1 * b.1 + a.2.1 * b.2.1 + a.2.2.1 * b.2.2.1 + a.2.2.2 * b.2.2.2

private def negQuadZ (a : QuadZ) : QuadZ := (-a.1, -a.2.1, -a.2.2.1, -a.2.2.2)

private def addQuadZ (a b : QuadZ) : QuadZ :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)

private def flipQuadZ (q : QuadZ) : QuadZ := (q.1, -q.2.2.2, -q.2.2.1, -q.2.1)

private def oddReflQuadZ (g : QuadZ) (S : Finset QuadZ) (a : QuadZ) : QuadZ :=
  if g ∈ S then
    if a = g then negQuadZ g else if bilinQuadZ a g = 0 then a else addQuadZ a g
  else if negQuadZ g ∈ S then
    if a = negQuadZ g then g
    else if bilinQuadZ a (negQuadZ g) = 0 then a else addQuadZ a (negQuadZ g)
  else a

private def oddReflListZ (g : QuadZ) (L : List QuadZ) (a : QuadZ) : QuadZ :=
  if g ∈ L then
    if a = g then negQuadZ g else if bilinQuadZ a g = 0 then a else addQuadZ a g
  else if negQuadZ g ∈ L then
    if a = negQuadZ g then g
    else if bilinQuadZ a (negQuadZ g) = 0 then a else addQuadZ a (negQuadZ g)
  else a

private lemma oddReflQuadZ_toFinset (g : QuadZ) (L : List QuadZ) (a : QuadZ) :
    oddReflQuadZ g L.toFinset a = oddReflListZ g L a := by
  simp only [oddReflQuadZ, oddReflListZ, List.mem_toFinset]

private lemma oddRootReflectionElem_embedQuadZ [DecidableEq K] [CharZero K]
    (d e₀ e₁ e₂ : Fin 4 → K)
    (hbi : ∀ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : K,
      bilinFormF4 K (linCombF4 K d e₀ e₁ e₂ a₀ a₁ a₂ a₃)
        (linCombF4 K d e₀ e₁ e₂ b₀ b₁ b₂ b₃) =
      -3 * a₀ * b₀ + a₁ * b₁ + a₂ * b₂ + a₃ * b₃)
    (heq : ∀ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : K,
      linCombF4 K d e₀ e₁ e₂ a₀ a₁ a₂ a₃ =
      linCombF4 K d e₀ e₁ e₂ b₀ b₁ b₂ b₃ ↔
      a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃)
    (hneg : ∀ a₀ a₁ a₂ a₃ : K,
      -linCombF4 K d e₀ e₁ e₂ a₀ a₁ a₂ a₃ =
      linCombF4 K d e₀ e₁ e₂ (-a₀) (-a₁) (-a₂) (-a₃))
    (hadd : ∀ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : K,
      linCombF4 K d e₀ e₁ e₂ a₀ a₁ a₂ a₃ +
      linCombF4 K d e₀ e₁ e₂ b₀ b₁ b₂ b₃ =
      linCombF4 K d e₀ e₁ e₂ (a₀ + b₀) (a₁ + b₁) (a₂ + b₂) (a₃ + b₃))
    (S : Finset QuadZ) (g a : QuadZ) :
    LieSuperalgebra.oddRootReflectionElem (bilinFormF4 K)
      (embedQuadZ K d e₀ e₁ e₂ g) (S.image (embedQuadZ K d e₀ e₁ e₂))
      (embedQuadZ K d e₀ e₁ e₂ a) =
    embedQuadZ K d e₀ e₁ e₂ (oddReflQuadZ g S a) := by
  have h2 : (2 : K) ≠ 0 := by norm_num
  have h4 : (4 : K) ≠ 0 := by norm_num
  have hinj_div : ∀ m n : ℤ, ((m : K) / 2 = (n : K) / 2) → m = n := by
    intro m n h
    have hmul : (m : K) / 2 * 2 = (n : K) / 2 * 2 := congrArg (· * 2) h
    rw [div_mul_cancel₀ _ h2, div_mul_cancel₀ _ h2] at hmul
    exact Int.cast_inj.mp hmul
  have hinj : Function.Injective (embedQuadZ K d e₀ e₁ e₂) := by
    intro x y h
    rw [embedQuadZ, embedQuadZ, heq] at h
    exact Prod.ext (hinj_div _ _ h.1)
      (Prod.ext (hinj_div _ _ h.2.1)
        (Prod.ext (hinj_div _ _ h.2.2.1) (hinj_div _ _ h.2.2.2)))
  have hcast_neg : ∀ q : QuadZ,
      -embedQuadZ K d e₀ e₁ e₂ q = embedQuadZ K d e₀ e₁ e₂ (negQuadZ q) :=
    fun q ↦ by simp only [embedQuadZ, negQuadZ, hneg, Int.cast_neg, neg_div]
  have hcast_add : ∀ p q : QuadZ,
      embedQuadZ K d e₀ e₁ e₂ p + embedQuadZ K d e₀ e₁ e₂ q =
      embedQuadZ K d e₀ e₁ e₂ (addQuadZ p q) :=
    fun p q ↦ by simp only [embedQuadZ, addQuadZ, hadd, Int.cast_add, add_div]
  have hcast_bi : ∀ p q : QuadZ,
      bilinFormF4 K (embedQuadZ K d e₀ e₁ e₂ p) (embedQuadZ K d e₀ e₁ e₂ q) = 0 ↔
      bilinQuadZ p q = 0 := by
    intro p q
    have hmul : bilinFormF4 K (embedQuadZ K d e₀ e₁ e₂ p) (embedQuadZ K d e₀ e₁ e₂ q) =
        ((bilinQuadZ p q : ℤ) : K) / 4 := by
      simp only [embedQuadZ, bilinQuadZ, hbi]; push_cast; ring
    rw [hmul, div_eq_zero_iff, or_iff_left h4, Int.cast_eq_zero]
  have hmem : ∀ q : QuadZ,
      embedQuadZ K d e₀ e₁ e₂ q ∈ S.image (embedQuadZ K d e₀ e₁ e₂) ↔ q ∈ S :=
    fun q ↦ ⟨fun h ↦ let ⟨x, hx, hxq⟩ := Finset.mem_image.mp h; hinj hxq ▸ hx,
      fun h ↦ Finset.mem_image.mpr ⟨q, h, rfl⟩⟩
  rw [LieSuperalgebra.oddRootReflectionElem_def]
  simp only [hmem, hcast_neg, hcast_add, hcast_bi, hinj.eq_iff, oddReflQuadZ]
  split_ifs <;> rfl

private lemma oddRootReflectionFinset_embedQuadZ [DecidableEq K] [CharZero K]
    (d e₀ e₁ e₂ : Fin 4 → K)
    (hbi : ∀ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : K,
      bilinFormF4 K (linCombF4 K d e₀ e₁ e₂ a₀ a₁ a₂ a₃)
        (linCombF4 K d e₀ e₁ e₂ b₀ b₁ b₂ b₃) =
      -3 * a₀ * b₀ + a₁ * b₁ + a₂ * b₂ + a₃ * b₃)
    (heq : ∀ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : K,
      linCombF4 K d e₀ e₁ e₂ a₀ a₁ a₂ a₃ =
      linCombF4 K d e₀ e₁ e₂ b₀ b₁ b₂ b₃ ↔
      a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃)
    (hneg : ∀ a₀ a₁ a₂ a₃ : K,
      -linCombF4 K d e₀ e₁ e₂ a₀ a₁ a₂ a₃ =
      linCombF4 K d e₀ e₁ e₂ (-a₀) (-a₁) (-a₂) (-a₃))
    (hadd : ∀ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : K,
      linCombF4 K d e₀ e₁ e₂ a₀ a₁ a₂ a₃ +
      linCombF4 K d e₀ e₁ e₂ b₀ b₁ b₂ b₃ =
      linCombF4 K d e₀ e₁ e₂ (a₀ + b₀) (a₁ + b₁) (a₂ + b₂) (a₃ + b₃))
    (S : Finset QuadZ) (g : QuadZ) :
    LieSuperalgebra.oddRootReflectionFinset (bilinFormF4 K)
      (embedQuadZ K d e₀ e₁ e₂ g) (S.image (embedQuadZ K d e₀ e₁ e₂)) =
    (S.image (oddReflQuadZ g S)).image (embedQuadZ K d e₀ e₁ e₂) := by
  rw [LieSuperalgebra.oddRootReflectionFinset_def]
  ext v
  simp only [Finset.mem_image, exists_exists_and_eq_and,
    oddRootReflectionElem_embedQuadZ K d e₀ e₁ e₂ hbi heq hneg hadd S g]

private def caseListZ (c : Fin 6) (s₀ : ℤ) : List QuadZ :=
  match c with
  | 0 => [(s₀, 1, 1, 1), (0, -2, 0, 0), (0, 2, -2, 0), (0, 0, 2, -2)]
  | 1 => [(s₀, -1, -1, 1), (-s₀, 1, 1, 1), (0, 2, -2, 0), (0, 0, 2, -2)]
  | 2 => [(s₀, -1, 1, -1), (-s₀, 1, 1, -1), (0, 2, -2, 0), (0, 0, 0, 2)]
  | 3 => [(s₀, 1, -1, -1), (-s₀, 1, -1, 1), (0, 0, 2, -2), (s₀, -1, 1, 1)]
  | 4 => [(-s₀, 1, -1, -1), (2 * s₀, 0, 0, 0), (0, 0, 2, -2), (0, 0, 0, 2)]
  | 5 => [(-s₀, -1, 1, 1), (2 * s₀, 0, 0, 0), (0, 2, -2, 0), (0, 0, 2, -2)]

private def caseSetZ (c : Fin 6) (s₀ : ℤ) : Finset QuadZ :=
  match c with
  | 0 => {(s₀, 1, 1, 1), (0, -2, 0, 0), (0, 2, -2, 0), (0, 0, 2, -2)}
  | 1 => {(s₀, -1, -1, 1), (-s₀, 1, 1, 1), (0, 2, -2, 0), (0, 0, 2, -2)}
  | 2 => {(s₀, -1, 1, -1), (-s₀, 1, 1, -1), (0, 2, -2, 0), (0, 0, 0, 2)}
  | 3 => {(s₀, 1, -1, -1), (-s₀, 1, -1, 1), (0, 0, 2, -2), (s₀, -1, 1, 1)}
  | 4 => {(-s₀, 1, -1, -1), (2 * s₀, 0, 0, 0), (0, 0, 2, -2), (0, 0, 0, 2)}
  | 5 => {(-s₀, -1, 1, 1), (2 * s₀, 0, 0, 0), (0, 2, -2, 0), (0, 0, 2, -2)}

private lemma caseSetZ_eq_toFinset (c : Fin 6) (s₀ : ℤ) :
    (caseListZ c s₀).toFinset = caseSetZ c s₀ := by
  ext q; fin_cases c <;> simp [caseListZ, caseSetZ]

private def stepBranch3 (c : Fin 6) (u₀ a₁ a₂ a₃ : Bool) : Fin 6 × Bool :=
  if c = 0 ∧ (u₀ == a₁ && a₁ == a₂ && a₂ == a₃) then (1, true)
  else if c = 1 ∧ (u₀ != a₁ && a₁ == a₂ && a₂ == a₃) then (0, true)
  else if c = 1 ∧ (u₀ != a₁ && a₁ == a₂ && a₂ != a₃) then (2, false)
  else if c = 2 ∧ (u₀ != a₁ && a₁ == a₂ && a₂ != a₃) then (1, false)
  else if c = 2 ∧ (u₀ != a₁ && a₁ != a₂ && a₂ != a₃) then (3, false)
  else if c = 3 ∧ (u₀ != a₁ && a₁ != a₂ && a₂ != a₃) then (2, false)
  else if c = 3 ∧ (u₀ == a₁ && a₁ != a₂ && a₂ == a₃) then (5, false)
  else if c = 5 ∧ (u₀ == a₁ && a₁ != a₂ && a₂ == a₃) then (3, false)
  else if c = 3 ∧ (u₀ != a₁ && a₁ != a₂ && a₂ == a₃) then (4, false)
  else if c = 4 ∧ (u₀ != a₁ && a₁ != a₂ && a₂ == a₃) then (3, false)
  else (c, false)

private def stepTargetListZ (c : Fin 6) (u₀ a₁ a₂ a₃ : Bool) : List QuadZ :=
  let s₀ : ℤ := if u₀ then 1 else -1
  let br := stepBranch3 c u₀ a₁ a₂ a₃
  if br.2 then (caseListZ br.1 s₀).map flipQuadZ else caseListZ br.1 s₀

private def stepTargetSetZ (c : Fin 6) (u₀ a₁ a₂ a₃ : Bool) : Finset QuadZ :=
  let s₀ : ℤ := if u₀ then 1 else -1
  let br := stepBranch3 c u₀ a₁ a₂ a₃
  if br.2 then (caseSetZ br.1 s₀).image flipQuadZ else caseSetZ br.1 s₀

private lemma stepTargetListZ_toFinset (c : Fin 6) (u₀ a₁ a₂ a₃ : Bool) :
    (stepTargetListZ c u₀ a₁ a₂ a₃).toFinset = stepTargetSetZ c u₀ a₁ a₂ a₃ := by
  dsimp only [stepTargetListZ, stepTargetSetZ]
  cases (stepBranch3 c u₀ a₁ a₂ a₃).2
  · simp only [Bool.false_eq_true, ↓reduceIte, caseSetZ_eq_toFinset]
  · simp only [↓reduceIte]; ext q; simp [← caseSetZ_eq_toFinset]

private lemma oddReflListZ_caseListZ_mem :
    ∀ (c : Fin 6) (u₀ a₁ a₂ a₃ : Bool),
      let s₀ : ℤ := if u₀ then 1 else -1
      let g : QuadZ := (1, if a₁ then 1 else -1, if a₂ then 1 else -1, if a₃ then 1 else -1)
      (∀ x ∈ caseListZ c s₀, oddReflListZ g (caseListZ c s₀) x ∈
        stepTargetListZ c u₀ a₁ a₂ a₃) ∧
      (∀ y ∈ stepTargetListZ c u₀ a₁ a₂ a₃, ∃ x ∈ caseListZ c s₀,
        oddReflListZ g (caseListZ c s₀) x = y) := by
  decide

private lemma oddReflQuadZ_caseSetZ (c : Fin 6) (u₀ a₁ a₂ a₃ : Bool) :
    let s₀ : ℤ := if u₀ then 1 else -1
    let g : QuadZ := (1, if a₁ then 1 else -1, if a₂ then 1 else -1, if a₃ then 1 else -1)
    (caseSetZ c s₀).image (oddReflQuadZ g (caseSetZ c s₀)) =
      stepTargetSetZ c u₀ a₁ a₂ a₃ := by
  dsimp only
  obtain ⟨h1, h2⟩ := oddReflListZ_caseListZ_mem c u₀ a₁ a₂ a₃
  rw [← stepTargetListZ_toFinset, ← caseSetZ_eq_toFinset]
  refine Finset.ext fun y ↦ ?_
  simp only [oddReflQuadZ_toFinset, Finset.mem_image, List.mem_toFinset]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ h1 x hx, h2 y⟩

private lemma paramToFundSysF4_eq_embedQuadZ [DecidableEq K] [CharZero K]
    (c : Fin 6) (u₀ u₁ u₂ u₃ : Bool) (τ : Equiv.Perm (Fin 3)) :
    paramToFundSysF4 K ⟨c, u₀, u₁, u₂, u₃, τ⟩ =
    (caseSetZ c (if u₀ then 1 else -1)).image
      (embedQuadZ K (δF4 K)
        (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 0)
        (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 1)
        (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 2)) := by
  have h1 : (1 : K) • δF4 K = δF4 K := one_smul K _
  simp only [paramToFundSysF4_apply, caseSetF4_eq_linComb, caseSetZ]
  cases u₀ <;> fin_cases c <;>
    simp only [embedQuadZ, boolSignF4_true, boolSignF4_false, linCombF4_neg_delta, h1, ↓reduceIte,
      Finset.image_insert, Finset.image_singleton, neg_zero] <;>
    push_cast <;> norm_num

private lemma stepTargetSetZ_embedQuadZ [DecidableEq K] [CharZero K]
    (c : Fin 6) (u₀ u₁ u₂ u₃ : Bool) (τ : Equiv.Perm (Fin 3)) :
    (stepTargetSetZ c u₀ (![u₁, u₂, u₃] (τ 0)) (![u₁, u₂, u₃] (τ 1))
      (![u₁, u₂, u₃] (τ 2))).image
      (embedQuadZ K (δF4 K)
        (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 0)
        (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 1)
        (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 2)) =
    paramToFundSysF4 K (stepParamF4 3 ⟨c, u₀, u₁, u₂, u₃, τ⟩) := by
  have hflip : ∀ c' : Fin 6, ∀ u₀ : Bool,
      ((caseSetZ c' (if u₀ then 1 else -1)).image flipQuadZ).image
        (embedQuadZ K (δF4 K)
          (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 0)
          (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 1)
          (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 2)) =
      paramToFundSysF4 K ⟨c', u₀, !u₁, !u₂, !u₃, τ * Equiv.swap 0 2⟩ := by
    intro c' u₀'
    rw [paramToFundSysF4_eq_embedQuadZ, Finset.image_image]
    refine Finset.image_congr fun q _ ↦ ?_
    simpa [embedQuadZ, flipQuadZ, neg_div] using
      (linCombF4_neg_all_swap02 K u₁ u₂ u₃ τ ((q.1 : K) / 2) ((q.2.1 : K) / 2)
        ((q.2.2.1 : K) / 2) ((q.2.2.2 : K) / 2)).symm
  have hstep : stepParamF4 3 ⟨c, u₀, u₁, u₂, u₃, τ⟩ =
      let br := stepBranch3 c u₀ (![u₁, u₂, u₃] (τ 0)) (![u₁, u₂, u₃] (τ 1))
        (![u₁, u₂, u₃] (τ 2))
      if br.2 then ⟨br.1, u₀, !u₁, !u₂, !u₃, τ * Equiv.swap 0 2⟩
      else ⟨br.1, u₀, u₁, u₂, u₃, τ⟩ := by
    generalize ha₁ : ![u₁, u₂, u₃] (τ 0) = a₁
    generalize ha₂ : ![u₁, u₂, u₃] (τ 1) = a₂
    generalize ha₃ : ![u₁, u₂, u₃] (τ 2) = a₃
    dsimp only [stepParamF4, stepBranch3]
    rw [ha₁, ha₂, ha₃]
    fin_cases c <;> cases u₀ <;> cases a₁ <;> cases a₂ <;> cases a₃ <;> rfl
  rw [hstep]
  dsimp only [stepTargetSetZ]
  cases (stepBranch3 c u₀ (![u₁, u₂, u₃] (τ 0)) (![u₁, u₂, u₃] (τ 1))
      (![u₁, u₂, u₃] (τ 2))).2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (paramToFundSysF4_eq_embedQuadZ K _ u₀ u₁ u₂ u₃ τ).symm
  · simp only [↓reduceIte]
    exact hflip _ u₀

private lemma oddReflection_caseSetF4 [DecidableEq K] [CharZero K]
    (c : Fin 6) (u₀ u₁ u₂ u₃ : Bool) (τ : Equiv.Perm (Fin 3)) :
    LieSuperalgebra.oddRootReflectionFinset (bilinFormF4 K) (γF4 K)
      (paramToFundSysF4 K ⟨c, u₀, u₁, u₂, u₃, τ⟩) =
    paramToFundSysF4 K (stepParamF4 3 ⟨c, u₀, u₁, u₂, u₃, τ⟩) := by
  obtain ⟨hbi, heq, hγ, hneg, hadd⟩ := oddReflection_setup K u₁ u₂ u₃ τ
  have h1 : (1 : K) • δF4 K = δF4 K := one_smul K _
  simp only [boolSignF4_true, h1] at hbi heq hγ hneg hadd
  let e₀ := signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 0
  let e₁ := signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 1
  let e₂ := signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ 2
  have hγ_eq : γF4 K = embedQuadZ K (δF4 K) e₀ e₁ e₂
      (1, if ![u₁, u₂, u₃] (τ 0) then 1 else -1, if ![u₁, u₂, u₃] (τ 1) then 1 else -1,
        if ![u₁, u₂, u₃] (τ 2) then 1 else -1) := by
    rw [hγ]; simp only [embedQuadZ, e₀, e₁, e₂]
    cases ![u₁, u₂, u₃] (τ 0) <;> cases ![u₁, u₂, u₃] (τ 1) <;> cases ![u₁, u₂, u₃] (τ 2) <;>
      simp [boolSignF4_true, boolSignF4_false]
  have hL : paramToFundSysF4 K ⟨c, u₀, u₁, u₂, u₃, τ⟩ =
      (caseSetZ c (if u₀ then 1 else -1)).image (embedQuadZ K (δF4 K) e₀ e₁ e₂) :=
    paramToFundSysF4_eq_embedQuadZ K c u₀ u₁ u₂ u₃ τ
  rw [hL, hγ_eq, oddRootReflectionFinset_embedQuadZ K (δF4 K) e₀ e₁ e₂ hbi heq hneg hadd,
    oddReflQuadZ_caseSetZ]
  exact stepTargetSetZ_embedQuadZ K c u₀ u₁ u₂ u₃ τ

private lemma evenReflection_paramToFundSysF4 [DecidableEq K] (α : Fin 4 → K)
    {c : Fin 6} {u₀ u₁ u₂ u₃ : Bool} {τ : Equiv.Perm (Fin 3)}
    {u₀' u₁' u₂' u₃' : Bool} {τ' : Equiv.Perm (Fin 3)}
    (hd : LieSuperalgebra.evenRootReflection (bilinFormF4 K) α (boolSignF4 K u₀ • δF4 K) =
      boolSignF4 K u₀' • δF4 K)
    (he : ∀ r : Fin 3, LieSuperalgebra.evenRootReflection (bilinFormF4 K) α
      (signedEpsF4 K (boolSignF4 K u₁) (boolSignF4 K u₂) (boolSignF4 K u₃) τ r) =
      signedEpsF4 K (boolSignF4 K u₁') (boolSignF4 K u₂') (boolSignF4 K u₃') τ' r) :
    LieSuperalgebra.evenRootReflectionFinset (bilinFormF4 K) α
      (paramToFundSysF4 K ⟨c, u₀, u₁, u₂, u₃, τ⟩) =
    paramToFundSysF4 K ⟨c, u₀', u₁', u₂', u₃', τ'⟩ := by
  obtain ⟨ha, hs, hn, hsm⟩ := evenRootReflection_F4_linear K α
  simp only [LieSuperalgebra.evenRootReflectionFinset_def, paramToFundSysF4_apply,
    caseSetF4_image K _ ha hs hn hsm, hd, he 0, he 1, he 2]

/-- Action of the `i`-th generating reflection on the parameterized fundamental system
`paramToFundSysF4 K p`. -/
theorem reflectionFinsetF4_paramToFundSysF4 [DecidableEq K] [CharZero K]
    (i : Fin 5) (p : FundSysParamF4) :
    reflectionFinsetF4 K i (paramToFundSysF4 K p) = paramToFundSysF4 K (stepParamF4 i p) := by
  rcases p with ⟨c, u₀, u₁, u₂, u₃, τ⟩
  fin_cases i
  · refine evenReflection_paramToFundSysF4 K (extStdPiF4 K 0)
      (by ext j; fin_cases j <;> simp [LieSuperalgebra.evenRootReflection_def, bilinFormF4_apply])
      (fun r ↦ ?_)
    ext j; have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := rfl
    simp only [r0F4_apply, signedEpsF4_def, Equiv.Perm.coe_mul, Function.comp_apply]
    generalize τ r = idx
    fin_cases idx <;> fin_cases j <;> dsimp only <;>
      simp [Equiv.swap_apply_left, Equiv.swap_apply_right, h2]
  · refine evenReflection_paramToFundSysF4 K (extStdPiF4 K 1)
      (by ext j; fin_cases j <;> simp [LieSuperalgebra.evenRootReflection_def, bilinFormF4_apply])
      (fun r ↦ ?_)
    ext j; have h1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := rfl
    simp only [r1F4_apply, signedEpsF4_def, Equiv.Perm.coe_mul, Function.comp_apply]
    generalize τ r = idx
    fin_cases idx <;> fin_cases j <;> dsimp only <;>
      simp [Equiv.swap_apply_left, Equiv.swap_apply_right, h1]
  · refine evenReflection_paramToFundSysF4 K (extStdPiF4 K 2)
      (by ext j; fin_cases j <;> simp [LieSuperalgebra.evenRootReflection_def, bilinFormF4_apply])
      (fun r ↦ ?_)
    ext j; simp only [r2F4_apply, signedEpsF4_def]
    generalize τ r = idx; fin_cases idx <;> [skip; skip; cases u₃] <;> fin_cases j <;> simp
  · exact oddReflection_caseSetF4 K c u₀ u₁ u₂ u₃ τ
  · refine evenReflection_paramToFundSysF4 K (extStdPiF4 K 4)
      (by ext j; cases u₀ <;> fin_cases j <;>
        simp [LieSuperalgebra.evenRootReflection_def, bilinFormF4_apply]; norm_num)
      (fun r ↦ ?_)
    ext j; simp only [r4F4_apply, signedEpsF4_def]
    generalize τ r = idx; fin_cases idx <;> fin_cases j <;> simp

/-- The 576 fundamental systems of $F(4)$ are closed under all 5 generating reflections. -/
theorem reflectionFinsetF4_mem_fundamentalSystemsF4 [DecidableEq K] [CharZero K]
    (i : Fin 5) {F : Finset (Fin 4 → K)} (hF : F ∈ fundamentalSystemsF4 K) :
    reflectionFinsetF4 K i F ∈ fundamentalSystemsF4 K := by
  rcases (mem_fundamentalSystemsF4 K).mp hF with ⟨p, rfl⟩
  rw [reflectionFinsetF4_paramToFundSysF4]
  exact paramToFundSysF4_mem_fundamentalSystemsF4 K (stepParamF4 i p)

/-- Each of the 5 generating reflections acts involutively on `fundamentalSystemsF4 K`. -/
theorem reflectionFinsetF4_involutive [DecidableEq K] [CharZero K]
    (i : Fin 5) {F : Finset (Fin 4 → K)} (hF : F ∈ fundamentalSystemsF4 K) :
    reflectionFinsetF4 K i (reflectionFinsetF4 K i F) = F := by
  have hsym := bilinFormF4_isSymm K
  have hev : ∀ j : Fin 5, j ≠ 3 →
      LieSuperalgebra.evenRootReflectionFinset (bilinFormF4 K) (extStdPiF4 K j)
        (LieSuperalgebra.evenRootReflectionFinset (bilinFormF4 K) (extStdPiF4 K j) F) = F :=
    fun j hj ↦ LieSuperalgebra.evenRootReflectionFinset_involutive hsym
      (by fin_cases j <;> simp at hj <;> simp [bilinFormF4_apply]) F
  fin_cases i
  · exact hev 0 (by decide)
  · exact hev 1 (by decide)
  · exact hev 2 (by decide)
  · exact LieSuperalgebra.oddRootReflectionFinset_involutive (bilinFormF4_γ_γ K)
      (fun x hx ↦ fundamentalSystemsF4_no_opp K hF x hx)
  · exact hev 4 (by decide)

/-- The 5 involutive reflection generators $\widehat{r}_1, \dots, \widehat{r}_5$ of the super
Weyl group acting on the 576 fundamental systems of $F(4)$. -/
@[expose] noncomputable def genF4 [DecidableEq K] [CharZero K] (i : Fin 5) :
    Equiv.Perm (fundamentalSystemsF4 K) where
  toFun F := ⟨reflectionFinsetF4 K i F.1, reflectionFinsetF4_mem_fundamentalSystemsF4 K i F.2⟩
  invFun F := ⟨reflectionFinsetF4 K i F.1, reflectionFinsetF4_mem_fundamentalSystemsF4 K i F.2⟩
  left_inv F := Subtype.ext (reflectionFinsetF4_involutive K i F.2)
  right_inv F := Subtype.ext (reflectionFinsetF4_involutive K i F.2)

/-- Each generating reflection `genF4 K i` is an involution (`genF4 K i * genF4 K i = 1`). -/
theorem genF4_inv [DecidableEq K] [CharZero K] (i : Fin 5) : genF4 K i * genF4 K i = 1 := by
  ext F : 1; exact Subtype.ext (reflectionFinsetF4_involutive K i F.2)

/-- The 5 generating reflections `genF4 K 0, ..., genF4 K 4` are pairwise distinct. -/
theorem genF4_injective [DecidableEq K] [CharZero K] : Function.Injective (genF4 K) := by
  intro i j hij
  let σ₀ : Equiv.Perm (Fin 3) :=
    { toFun := ![2, 0, 1], invFun := ![1, 2, 0],
      left_inv := by intro x; fin_cases x <;> rfl,
      right_inv := by intro x; fin_cases x <;> rfl }
  let p₀ : FundSysParamF4 := ⟨0, true, true, true, true, σ₀⟩
  have hp₀ := paramToFundSysF4_mem_fundamentalSystemsF4 K p₀
  have hval := congrArg (fun g : Equiv.Perm (fundamentalSystemsF4 K) ↦ (g ⟨_, hp₀⟩).1) hij
  dsimp only [genF4, Equiv.coe_fn_mk] at hval
  rw [reflectionFinsetF4_paramToFundSysF4, reflectionFinsetF4_paramToFundSysF4] at hval
  have hp_eq := paramToFundSysF4_injective K hval
  have hp0 := congrArg (fun q : FundSysParamF4 ↦ (q.1, q.2.1, q.2.2.2.2.1, q.2.2.2.2.2 0)) hp_eq
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hp0 (by decide)

/-- The super Weyl group $\widehat{\mathscr{C}}(F(4))$ generated by the 5 reflections in
`extStdPiF4 K` acting on `fundamentalSystemsF4 K`. -/
@[expose] noncomputable def superWeylGroupF4 [DecidableEq K] [CharZero K] :
    Subgroup (Equiv.Perm (fundamentalSystemsF4 K)) := LieSuperalgebra.superWeylGroup (genF4 K)

end ReflectionGroup

end Papers.arxiv_2603_28312
