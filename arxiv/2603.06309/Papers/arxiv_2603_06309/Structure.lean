module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanat Abdukhalikov, Gyanendra K. Verma,
   "Quasi-twisted codes and their connection with additive constacyclic codes over finite
   fields", arXiv:2603.06309 (v1), https://arxiv.org/abs/2603.06309. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2603_06309.QuotientRing

/-!
# Algebraic Structure of Index-2 Quasi-Twisted Codes

Formalization of Section 3 (`\label{structure}`) and Lemma 4.6 of Abdukhalikov and Verma,
*Quasi-twisted codes and their connection with additive constacyclic codes over finite fields*
(`arXiv:2603.06309v2`), in Lean under standard Lean axioms.

## Main declarations

* `IsCanonicalGenPair`, `codeOfGenPair`, `codeOfLowerGenPair`, `codeOfSingleGen`,
  `mem_codeOfGenPair_iff`, `mem_codeOfLowerGenPair_iff`, `mem_codeOfSingleGen_iff`.
* `finrank_ideal_span_toConstacyclicQuot`, `finrank_codeOfGenPair`, `finrank_codeOfLowerGenPair`,
  `exists_isCanonicalGenPair_and_finrank`, `codeOfGenPair_eq_iff` (Theorem 3.1).
* `mul_dvd_X_pow_sub_C_mul_iff_gcd_dvd`, `mul_dvd_X_pow_sub_C_mul_iff_gcd_dvd_of_coprime`
  (Remark 3.1), `X_pow_sub_C_dvd_mul_of_exists_single_gen`,
  `exists_single_gen_of_X_pow_sub_C_dvd_mul`, `exists_single_gen_of_X_pow_sub_C_dvd_mul_of_coprime`,
  `exists_single_gen_iff_X_pow_sub_C_dvd_mul_of_coprime` (Theorem 3.2),
  `example_3_1_not_single_gen_zmod_two` (Example 3.1).
* `finrank_codeOfSingleGen` (Lemma 4.6), `natCast_ne_zero_iff_coprime_card`.

## Source correspondence

* Section 3 (`\label{structure}`): Theorem 3.1 (`\label{qtcode}`, `\label{eqqt}`),
  Remark 3.1 (`\label{remgcd1}`), Theorem 3.2 (`\label{2to1}`), Example 3.1.
* Section 4 (`\label{dualcodes}`): Lemma 4.6 (dimension of one-generator index-2 QT codes).

## Formalization notes

None.
-/

public section

open Finset Polynomial TauCeti

namespace Papers.arxiv_2603_06309

local notation "CQuot" => ConstacyclicQuot
local notation "toCQuot" => toConstacyclicQuot
local notation "QTCode2" => QuasiTwistedCode2

/-- Canonical generator-pair conditions for an index-`2` `lam`-quasi-twisted code. -/
def IsCanonicalGenPair {F : Type*} [CommRing F] (m : ℕ) (lam : F) (g₁₁ g₁₂ g₂₂ : F[X]) : Prop :=
  g₁₁ ∣ (X ^ m - C lam) ∧ g₂₂ ∣ (X ^ m - C lam) ∧ g₁₂.degree < g₂₂.degree ∧
    g₁₁ * g₂₂ ∣ (X ^ m - C lam) * g₁₂

/-- Defining equation for `IsCanonicalGenPair`. -/
theorem isCanonicalGenPair_def {F : Type*} [CommRing F] (m : ℕ) (lam : F)
    (g₁₁ g₁₂ g₂₂ : F[X]) :
    IsCanonicalGenPair m lam g₁₁ g₁₂ g₂₂ = (g₁₁ ∣ (X ^ m - C lam) ∧ g₂₂ ∣ (X ^ m - C lam) ∧
      g₁₂.degree < g₂₂.degree ∧ g₁₁ * g₂₂ ∣ (X ^ m - C lam) * g₁₂) := by
  rfl

/-- Unfolding `IsCanonicalGenPair`. -/
@[simp, grind =]
theorem isCanonicalGenPair_iff {F : Type*} [CommRing F] {m : ℕ} {lam : F} {g₁₁ g₁₂ g₂₂ : F[X]} :
    IsCanonicalGenPair m lam g₁₁ g₁₂ g₂₂ ↔ g₁₁ ∣ (X ^ m - C lam) ∧ g₂₂ ∣ (X ^ m - C lam) ∧
      g₁₂.degree < g₂₂.degree ∧ g₁₁ * g₂₂ ∣ (X ^ m - C lam) * g₁₂ := by
  exact Iff.rfl

/-- Under `IsCanonicalGenPair m lam g₁₁ g₁₂ g₂₂` (`m ≠ 0`), `g₁₁ ≠ 0`. -/
theorem IsCanonicalGenPair.g₁₁_ne_zero {F : Type*} [CommRing F] [Nontrivial F] {m : ℕ} [NeZero m]
    {lam : F} {g₁₁ g₁₂ g₂₂ : F[X]} (h : IsCanonicalGenPair m lam g₁₁ g₁₂ g₂₂) : g₁₁ ≠ 0 :=
  ne_zero_of_dvd_X_pow_sub_C h.1

/-- Under `IsCanonicalGenPair m lam g₁₁ g₁₂ g₂₂` (`m ≠ 0`), `g₂₂ ≠ 0`. -/
theorem IsCanonicalGenPair.g₂₂_ne_zero {F : Type*} [CommRing F] [Nontrivial F] {m : ℕ} [NeZero m]
    {lam : F} {g₁₁ g₁₂ g₂₂ : F[X]} (h : IsCanonicalGenPair m lam g₁₁ g₁₂ g₂₂) : g₂₂ ≠ 0 :=
  ne_zero_of_dvd_X_pow_sub_C h.2.1

/-- Under `IsCanonicalGenPair m lam g₁₁ g₁₂ g₂₂` (`m ≠ 0`), `g₁₁.natDegree ≤ m`. -/
theorem IsCanonicalGenPair.natDegree_g₁₁_le {F : Type*} [CommRing F] [IsDomain F] {m : ℕ}
    [NeZero m] {lam : F} {g₁₁ g₁₂ g₂₂ : F[X]} (h : IsCanonicalGenPair m lam g₁₁ g₁₂ g₂₂) :
    g₁₁.natDegree ≤ m :=
  natDegree_le_of_dvd_X_pow_sub_C h.1

/-- Under `IsCanonicalGenPair m lam g₁₁ g₁₂ g₂₂` (`m ≠ 0`), `g₂₂.natDegree ≤ m`. -/
theorem IsCanonicalGenPair.natDegree_g₂₂_le {F : Type*} [CommRing F] [IsDomain F] {m : ℕ}
    [NeZero m] {lam : F} {g₁₁ g₁₂ g₂₂ : F[X]} (h : IsCanonicalGenPair m lam g₁₁ g₁₂ g₂₂) :
    g₂₂.natDegree ≤ m :=
  natDegree_le_of_dvd_X_pow_sub_C h.2.1

/-- Under `IsCanonicalGenPair` (`m ≠ 0`), `g₁₂.natDegree < g₂₂.natDegree ∨ g₁₂ = 0`. -/
theorem IsCanonicalGenPair.natDegree_g₁₂_lt_or_eq_zero {F : Type*} [CommRing F] [Nontrivial F]
    {m : ℕ} [NeZero m] {lam : F} {g₁₁ g₁₂ g₂₂ : F[X]}
    (h : IsCanonicalGenPair m lam g₁₁ g₁₂ g₂₂) : g₁₂.natDegree < g₂₂.natDegree ∨ g₁₂ = 0 := by
  by_cases hg₁₂ : g₁₂ = 0
  · exact Or.inr hg₁₂
  · have hdeg := h.2.2.1
    rw [degree_eq_natDegree hg₁₂, degree_eq_natDegree h.g₂₂_ne_zero, Nat.cast_lt] at hdeg
    exact Or.inl hdeg

/-- Under `IsCanonicalGenPair m lam g₁₁ g₁₂ g₂₂` (`m ≠ 0`), `g₁₂.natDegree ≤ m - 1`. -/
theorem IsCanonicalGenPair.natDegree_g₁₂_le_sub_one {F : Type*} [CommRing F] [IsDomain F] {m : ℕ}
    [NeZero m] {lam : F} {g₁₁ g₁₂ g₂₂ : F[X]} (h : IsCanonicalGenPair m lam g₁₁ g₁₂ g₂₂) :
    g₁₂.natDegree ≤ m - 1 := by
  rcases h.natDegree_g₁₂_lt_or_eq_zero with hlt | rfl
  · have hle := h.natDegree_g₂₂_le; omega
  · simp

/-- Under `IsCanonicalGenPair m lam g₁₁ g₁₂ g₂₂` (`m ≠ 0`), `g₁₂.natDegree ≤ m`. -/
theorem IsCanonicalGenPair.natDegree_g₁₂_le {F : Type*} [CommRing F] [IsDomain F] {m : ℕ}
    [NeZero m] {lam : F} {g₁₁ g₁₂ g₂₂ : F[X]} (h : IsCanonicalGenPair m lam g₁₁ g₁₂ g₂₂) :
    g₁₂.natDegree ≤ m :=
  h.natDegree_g₁₂_le_sub_one.trans (Nat.sub_le m 1)

/-- The index-`2` `lam`-quasi-twisted code generated by `(g₁₁, g₁₂)` and `(0, g₂₂)`. -/
noncomputable def codeOfGenPair {F : Type*} [CommRing F] (m : ℕ) (lam : F)
    (g₁₁ g₁₂ g₂₂ : F[X]) : QTCode2 F m lam :=
  Submodule.span (CQuot F m lam)
    {(toCQuot m lam g₁₁, toCQuot m lam g₁₂), (0, toCQuot m lam g₂₂)}

/-- The index-`2` `lam`-quasi-twisted code generated by `(f₁₁, 0)` and `(f₂₁, f₂₂)`. -/
noncomputable def codeOfLowerGenPair {F : Type*} [CommRing F] (m : ℕ) (lam : F)
    (f₁₁ f₂₁ f₂₂ : F[X]) : QTCode2 F m lam :=
  Submodule.span (CQuot F m lam)
    {(toCQuot m lam f₁₁, 0), (toCQuot m lam f₂₁, toCQuot m lam f₂₂)}

/-- The one-generator index-`2` `lam`-quasi-twisted code generated by `(g₁₁, g₁₂)`. -/
noncomputable def codeOfSingleGen {F : Type*} [CommRing F] (m : ℕ) (lam : F)
    (g₁₁ g₁₂ : F[X]) : QTCode2 F m lam :=
  Submodule.span (CQuot F m lam) {(toCQuot m lam g₁₁, toCQuot m lam g₁₂)}

/-- Explicit membership characterization for `codeOfGenPair m lam g₁₁ g₁₂ g₂₂`. -/
theorem mem_codeOfGenPair_iff {F : Type*} [CommRing F] {m : ℕ} {lam : F} {g₁₁ g₁₂ g₂₂ : F[X]}
    {x : CQuot F m lam × CQuot F m lam} :
    x ∈ codeOfGenPair m lam g₁₁ g₁₂ g₂₂ ↔ ∃ u v : CQuot F m lam,
      u * toCQuot m lam g₁₁ = x.1 ∧ u * toCQuot m lam g₁₂ + v * toCQuot m lam g₂₂ = x.2 := by
  rw [codeOfGenPair, Submodule.mem_span_pair]
  refine ⟨fun ⟨u, v, h⟩ ↦ ⟨u, v, ?_⟩, fun ⟨u, v, h₁, h₂⟩ ↦ ⟨u, v, ?_⟩⟩
  · exact ⟨by simpa [Prod.smul_mk, smul_eq_mul] using congrArg Prod.fst h,
      by simpa [Prod.smul_mk, smul_eq_mul] using congrArg Prod.snd h⟩
  · ext <;> [simpa [Prod.smul_mk, smul_eq_mul] using h₁;
      simpa [Prod.smul_mk, smul_eq_mul] using h₂]

/-- Explicit membership characterization for `codeOfLowerGenPair m lam f₁₁ f₂₁ f₂₂`. -/
theorem mem_codeOfLowerGenPair_iff {F : Type*} [CommRing F] {m : ℕ} {lam : F}
    {f₁₁ f₂₁ f₂₂ : F[X]} {x : CQuot F m lam × CQuot F m lam} :
    x ∈ codeOfLowerGenPair m lam f₁₁ f₂₁ f₂₂ ↔ ∃ u v : CQuot F m lam,
      u * toCQuot m lam f₁₁ + v * toCQuot m lam f₂₁ = x.1 ∧ v * toCQuot m lam f₂₂ = x.2 := by
  rw [codeOfLowerGenPair, Submodule.mem_span_pair]
  refine ⟨fun ⟨u, v, h⟩ ↦ ⟨u, v, ?_⟩, fun ⟨u, v, h₁, h₂⟩ ↦ ⟨u, v, ?_⟩⟩
  · exact ⟨by simpa [Prod.smul_mk, smul_eq_mul] using congrArg Prod.fst h,
      by simpa [Prod.smul_mk, smul_eq_mul] using congrArg Prod.snd h⟩
  · ext <;> [simpa [Prod.smul_mk, smul_eq_mul] using h₁;
      simpa [Prod.smul_mk, smul_eq_mul] using h₂]

/-- Explicit membership characterization for `codeOfSingleGen m lam g₁₁ g₁₂`. -/
theorem mem_codeOfSingleGen_iff {F : Type*} [CommRing F] {m : ℕ} {lam : F} {g₁₁ g₁₂ : F[X]}
    {x : CQuot F m lam × CQuot F m lam} :
    x ∈ codeOfSingleGen m lam g₁₁ g₁₂ ↔
      ∃ u : CQuot F m lam, u * toCQuot m lam g₁₁ = x.1 ∧ u * toCQuot m lam g₁₂ = x.2 := by
  rw [codeOfSingleGen, Submodule.mem_span_singleton]
  refine ⟨fun ⟨u, h⟩ ↦ ⟨u, ?_⟩, fun ⟨u, h₁, h₂⟩ ↦ ⟨u, ?_⟩⟩
  · exact ⟨by simpa [Prod.smul_mk, smul_eq_mul] using congrArg Prod.fst h,
      by simpa [Prod.smul_mk, smul_eq_mul] using congrArg Prod.snd h⟩
  · ext <;> [simpa [Prod.smul_mk, smul_eq_mul] using h₁;
      simpa [Prod.smul_mk, smul_eq_mul] using h₂]

/-- Over a field `F`, `Ideal.span {toConstacyclicQuot m lam g}` has dimension `m - g.natDegree`. -/
theorem finrank_ideal_span_toConstacyclicQuot {F : Type*} [Field F] {m : ℕ} [NeZero m] {lam : F}
    {g : F[X]} (hg : g ∣ X ^ m - C lam) :
    Module.finrank F (Ideal.span {toCQuot m lam g}) = m - g.natDegree := by
  let I : Submodule F (CQuot F m lam) := (Ideal.span {toCQuot m lam g}).restrictScalars F
  let e := constacyclicQuotEquivFun F m lam
  have hmap : I.map e.toLinearMap = cyclicCodeOfGenPoly m g := by
    ext v; rw [Submodule.mem_map, mem_cyclicCodeOfGenPoly]; constructor
    · rintro ⟨a, ha, rfl⟩; change a ∈ Ideal.span {toCQuot m lam g} at ha
      rw [← toConstacyclicQuot_reprPoly m lam a, mem_span_toConstacyclicQuot_iff_dvd hg] at ha
      rw [LinearEquiv.coe_coe, constacyclicQuotEquivFun_apply,
        codewordToPoly_polyToCodeword_of_degree_lt (degree_reprPoly_lt m lam a)]; exact ha
    · intro hdvd; refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
      change e.symm v ∈ Ideal.span {toCQuot m lam g}
      dsimp only [e]; rw [constacyclicQuotEquivFun_symm_apply]
      exact (mem_span_toConstacyclicQuot_iff_dvd hg).mpr hdvd
  change Module.finrank F I = m - g.natDegree
  rw [← LinearEquiv.finrank_map_eq e I, hmap, finrank_cyclicCodeOfGenPoly_of_dvd_X_pow_sub_C hg]

/-- Projecting `codeOfGenPair m lam g₁₁ g₁₂ g₂₂` onto the first coordinate yields `⟨g₁₁⟩`. -/
theorem map_fst_codeOfGenPair {F : Type*} [CommRing F] (m : ℕ) (lam : F) (g₁₁ g₁₂ g₂₂ : F[X]) :
    (codeOfGenPair m lam g₁₁ g₁₂ g₂₂).map
        (LinearMap.fst (CQuot F m lam) (CQuot F m lam) (CQuot F m lam)) =
      Ideal.span {toCQuot m lam g₁₁} := by
  ext a; rw [Submodule.mem_map, Ideal.mem_span_singleton]; constructor
  · rintro ⟨⟨x₁, x₂⟩, hx, rfl⟩; obtain ⟨u, _, h₁, _⟩ := mem_codeOfGenPair_iff.mp hx
    exact ⟨u, by rw [mul_comm]; exact h₁.symm⟩
  · rintro ⟨u, rfl⟩; refine ⟨(toCQuot m lam g₁₁ * u, toCQuot m lam g₁₂ * u), ?_, rfl⟩
    rw [mem_codeOfGenPair_iff]; exact ⟨u, 0, mul_comm _ _, by ring⟩

/-- Characterization of `(0, b) ∈ codeOfGenPair m lam g₁₁ g₁₂ g₂₂` via `b ∈ ⟨g₂₂⟩`. -/
theorem zero_mk_mem_codeOfGenPair_iff {F : Type*} [CommRing F] [IsDomain F] {m : ℕ} [NeZero m]
    {lam : F} {g₁₁ g₁₂ g₂₂ : F[X]} (hg₁₁ : g₁₁ ∣ X ^ m - C lam)
    (hdvd : g₁₁ * g₂₂ ∣ (X ^ m - C lam) * g₁₂) {b : CQuot F m lam} :
    (0, b) ∈ codeOfGenPair m lam g₁₁ g₁₂ g₂₂ ↔ b ∈ Ideal.span {toCQuot m lam g₂₂} := by
  rw [mem_codeOfGenPair_iff, Ideal.mem_span_singleton]; constructor
  · rintro ⟨u, v, hu, hb⟩; dsimp only at hu hb
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
    change toCQuot m lam p * toCQuot m lam g₁₁ = 0 at hu
    rw [← map_mul, toConstacyclicQuot_eq_zero_iff] at hu
    obtain ⟨q, hq⟩ := hu; obtain ⟨r, hr⟩ := hdvd
    have hg₁₁0 : g₁₁ ≠ 0 := ne_zero_of_dvd_X_pow_sub_C hg₁₁
    have hpg : p * g₁₂ = g₂₂ * (r * q) := mul_left_cancel₀ hg₁₁0 <| by
      calc
        g₁₁ * (p * g₁₂) = ((X ^ m - C lam) * g₁₂) * q := by
          rw [← mul_assoc, mul_comm g₁₁, hq]; ring
        _ = g₁₁ * (g₂₂ * (r * q)) := by rw [hr]; ring
    refine ⟨toCQuot m lam (r * q) + v, ?_⟩; rw [← hb]; symm
    change toCQuot m lam g₂₂ * (toCQuot m lam (r * q) + v) =
      toCQuot m lam p * toCQuot m lam g₁₂ + v * toCQuot m lam g₂₂
    rw [mul_add, ← map_mul, ← map_mul, hpg, mul_comm v]
  · rintro ⟨v, rfl⟩; exact ⟨0, v, zero_mul _, by ring⟩

/-- Dimension formula for `codeOfGenPair m lam g₁₁ g₁₂ g₂₂`. -/
theorem finrank_codeOfGenPair {F : Type*} [Field F] {m : ℕ} [NeZero m] {lam : F}
    {g₁₁ g₁₂ g₂₂ : F[X]} (hg₁₁ : g₁₁ ∣ X ^ m - C lam) (hg₂₂ : g₂₂ ∣ X ^ m - C lam)
    (hdvd : g₁₁ * g₂₂ ∣ (X ^ m - C lam) * g₁₂) :
    Module.finrank F (codeOfGenPair m lam g₁₁ g₁₂ g₂₂) = 2 * m - g₁₁.natDegree - g₂₂.natDegree := by
  let R := CQuot F m lam
  let C : Submodule F (R × R) := (codeOfGenPair m lam g₁₁ g₁₂ g₂₂).restrictScalars F
  let I₁ : Submodule F R := (Ideal.span {toCQuot m lam g₁₁}).restrictScalars F
  let I₂ : Submodule F R := (Ideal.span {toCQuot m lam g₂₂}).restrictScalars F
  let π : C →ₗ[F] R :=
    { toFun := fun x ↦ x.1.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hrange : LinearMap.range π = I₁ := by
    ext a; change (∃ y : C, y.1.1 = a) ↔ a ∈ Ideal.span {toCQuot m lam g₁₁}
    rw [← map_fst_codeOfGenPair m lam g₁₁ g₁₂ g₂₂, Submodule.mem_map]
    exact ⟨fun ⟨⟨x, hx⟩, hxa⟩ ↦ ⟨x, hx, hxa⟩, fun ⟨x, hx, hxa⟩ ↦ ⟨⟨x, hx⟩, hxa⟩⟩
  let φ : I₂ →ₗ[F] LinearMap.ker π :=
    { toFun := fun b ↦ ⟨⟨(0, b.1), (zero_mk_mem_codeOfGenPair_iff hg₁₁ hdvd).mpr b.2⟩, rfl⟩
      map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (Prod.ext (zero_add 0).symm rfl))
      map_smul' := fun c _ ↦ Subtype.ext (Subtype.ext (Prod.ext (smul_zero c).symm rfl)) }
  have hbij : Function.Bijective φ := by
    refine ⟨fun b₁ b₂ hb ↦ Subtype.ext (congrArg (fun z : LinearMap.ker π ↦ z.1.1.2) hb), ?_⟩
    rintro ⟨⟨⟨a, b⟩, hC⟩, hker⟩; change a = 0 at hker; subst hker
    exact ⟨⟨b, (zero_mk_mem_codeOfGenPair_iff hg₁₁ hdvd).mp hC⟩, rfl⟩
  have hdim := LinearMap.finrank_range_add_finrank_ker π
  have hI₁ : Module.finrank F I₁ = m - g₁₁.natDegree := finrank_ideal_span_toConstacyclicQuot hg₁₁
  have hI₂ : Module.finrank F I₂ = m - g₂₂.natDegree := finrank_ideal_span_toConstacyclicQuot hg₂₂
  rw [hrange, ← (LinearEquiv.ofBijective φ hbij).finrank_eq, hI₁, hI₂] at hdim
  have hd₁ := natDegree_le_of_dvd_X_pow_sub_C hg₁₁
  have hd₂ := natDegree_le_of_dvd_X_pow_sub_C hg₂₂
  change Module.finrank F C = 2 * m - g₁₁.natDegree - g₂₂.natDegree; omega

/-- Dimension formula for `codeOfLowerGenPair m lam f₁₁ f₂₁ f₂₂`. -/
theorem finrank_codeOfLowerGenPair {F : Type*} [Field F] {m : ℕ} [NeZero m] {lam : F}
    {f₁₁ f₂₁ f₂₂ : F[X]} (hf₁₁ : f₁₁ ∣ X ^ m - C lam) (hf₂₂ : f₂₂ ∣ X ^ m - C lam)
    (hdvd : f₁₁ * f₂₂ ∣ (X ^ m - C lam) * f₂₁) :
    Module.finrank F (codeOfLowerGenPair m lam f₁₁ f₂₁ f₂₂) =
      2 * m - f₁₁.natDegree - f₂₂.natDegree := by
  let R := CQuot F m lam; let sw : (R × R) ≃ₗ[R] (R × R) := LinearEquiv.prodComm R R R
  have hmap : (codeOfLowerGenPair m lam f₁₁ f₂₁ f₂₂).map sw.toLinearMap =
      codeOfGenPair m lam f₂₂ f₂₁ f₁₁ := by
    rw [codeOfLowerGenPair, codeOfGenPair, Submodule.map_span]; congr 1; ext x
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨y, hy, hxy⟩ ↦ ?_, fun hx ↦ ?_⟩
    · rcases hy with rfl | rfl <;> [exact Or.inr hxy.symm; exact Or.inl hxy.symm]
    · rcases hx with rfl | rfl
      · exact ⟨(toCQuot m lam f₂₁, toCQuot m lam f₂₂), Or.inr rfl, rfl⟩
      · exact ⟨(toCQuot m lam f₁₁, 0), Or.inl rfl, rfl⟩
  have hfin : Module.finrank F (codeOfLowerGenPair m lam f₁₁ f₂₁ f₂₂) =
      Module.finrank F (codeOfGenPair m lam f₂₂ f₂₁ f₁₁) := by
    rw [← hmap]
    exact (sw.restrictScalars F).finrank_map_eq
      ((codeOfLowerGenPair m lam f₁₁ f₂₁ f₂₂).restrictScalars F) |>.symm
  rw [hfin, finrank_codeOfGenPair hf₂₂ hf₁₁ (mul_comm f₂₂ f₁₁ ▸ hdvd)]
  have hd₁ := natDegree_le_of_dvd_X_pow_sub_C hf₁₁
  have hd₂ := natDegree_le_of_dvd_X_pow_sub_C hf₂₂; omega

private lemma exists_monic_dvd_X_pow_sub_C_span_eq {F : Type*} [Field F] {m : ℕ} [NeZero m]
    {lam : F} (I : Ideal (CQuot F m lam)) :
    ∃ g : F[X], g.Monic ∧ g ∣ (X ^ m - C lam) ∧ I = Ideal.span {toCQuot m lam g} := by
  let J : Ideal F[X] := I.comap (toCQuot m lam)
  have hmem : X ^ m - C lam ∈ J := by
    rw [Ideal.mem_comap, toConstacyclicQuot_X_pow_sub_C]; exact I.zero_mem
  let g₀ : F[X] := Submodule.IsPrincipal.generator J
  have hJ : J = Ideal.span {g₀} := (Submodule.IsPrincipal.span_singleton_generator J).symm
  have hdvd₀ : g₀ ∣ X ^ m - C lam := by rw [← Ideal.mem_span_singleton, ← hJ]; exact hmem
  have hg₀ : g₀ ≠ 0 := ne_zero_of_dvd_X_pow_sub_C hdvd₀
  let g : F[X] := C (g₀.leadingCoeff⁻¹) * g₀
  have hg_monic : g.Monic := by
    rw [Polynomial.Monic, leadingCoeff_mul, leadingCoeff_C,
      inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hg₀)]
  have hu : IsUnit (C g₀.leadingCoeff⁻¹ : F[X]) :=
    isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hg₀)).isUnit
  have hspan_g : Ideal.span {g} = J := by rw [hJ, Ideal.span_singleton_mul_left_unit hu]
  have hdvd : g ∣ X ^ m - C lam := by rw [← Ideal.mem_span_singleton, hspan_g]; exact hmem
  refine ⟨g, hg_monic, hdvd, ?_⟩
  ext a; obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a; change f ∈ J ↔ _
  rw [← hspan_g, Ideal.mem_span_singleton, mem_span_toConstacyclicQuot_iff_dvd hdvd]

/-- Existence of canonical monic upper-triangular generators and dimension formula for any
index-`2` quasi-twisted code. -/
theorem exists_isCanonicalGenPair_and_finrank {F : Type*} [Field F] {m : ℕ} [NeZero m] {lam : F}
    (C : QTCode2 F m lam) :
    ∃ g₁₁ g₁₂ g₂₂ : F[X], g₁₁.Monic ∧ g₂₂.Monic ∧ IsCanonicalGenPair m lam g₁₁ g₁₂ g₂₂ ∧
      C = codeOfGenPair m lam g₁₁ g₁₂ g₂₂ ∧
      Module.finrank F C = 2 * m - g₁₁.natDegree - g₂₂.natDegree := by
  let R := CQuot F m lam; let q := toCQuot m lam
  let I₁ : Ideal R := C.map (LinearMap.fst R R R)
  let I₂ : Ideal R := C.comap (LinearMap.inr R R R)
  obtain ⟨g₁₁, hg₁₁_mon, hg₁₁_dvd, hI₁⟩ := exists_monic_dvd_X_pow_sub_C_span_eq I₁
  obtain ⟨g₂₂, hg₂₂_mon, hg₂₂_dvd, hI₂⟩ := exists_monic_dvd_X_pow_sub_C_span_eq I₂
  have hq₁₁ : q g₁₁ ∈ I₁ := by rw [hI₁]; exact Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨⟨a₀, b₀⟩, hC₀, ha₀⟩ := Submodule.mem_map.mp hq₁₁; change a₀ = q g₁₁ at ha₀; subst ha₀
  obtain ⟨f₀, rfl⟩ := Ideal.Quotient.mk_surjective b₀; let g₁₂ : F[X] := f₀ %ₘ g₂₂
  have hdeg₁₂ : g₁₂.degree < g₂₂.degree := degree_modByMonic_lt f₀ hg₂₂_mon
  have hg₂_mem : (0, q g₂₂) ∈ C := by
    change q g₂₂ ∈ I₂; rw [hI₂]; exact Ideal.subset_span (Set.mem_singleton _)
  have hg₁_mem : (q g₁₁, q g₁₂) ∈ C := by
    have hsub : (q g₁₁, q g₁₂) = (q g₁₁, q f₀) - q (f₀ /ₘ g₂₂) • (0, q g₂₂) := by
      ext
      · simp
      · change q (f₀ %ₘ g₂₂) = q f₀ - q (f₀ /ₘ g₂₂) * q g₂₂
        rw [← map_mul, ← map_sub, mul_comm, ← modByMonic_eq_sub_mul_div]
    rw [hsub]; exact C.sub_mem hC₀ (C.smul_mem _ hg₂_mem)
  have hC_eq : C = codeOfGenPair m lam g₁₁ g₁₂ g₂₂ := by
    refine le_antisymm ?_ ?_
    · rintro ⟨a, b⟩ hab; have ha : a ∈ I₁ := ⟨(a, b), hab, rfl⟩
      rw [hI₁, Ideal.mem_span_singleton] at ha; obtain ⟨u, rfl⟩ := ha
      have hb : b - u * q g₁₂ ∈ I₂ := by
        change (0, b - u * q g₁₂) ∈ C
        have heq : (0, b - u * q g₁₂) = (q g₁₁ * u, b) - u • (q g₁₁, q g₁₂) := by
          ext <;> simp [mul_comm]
        rw [heq]; exact C.sub_mem hab (C.smul_mem u hg₁_mem)
      rw [hI₂, Ideal.mem_span_singleton] at hb; obtain ⟨v, hv⟩ := hb
      rw [mem_codeOfGenPair_iff]
      exact ⟨u, v, mul_comm _ _, by rw [mul_comm v, ← hv, add_sub_cancel]⟩
    · rw [codeOfGenPair, Submodule.span_le]
      rintro x (rfl | rfl) <;> [exact hg₁_mem; exact hg₂_mem]
  have hdvd : g₁₁ * g₂₂ ∣ (X ^ m - Polynomial.C lam) * g₁₂ := by
    obtain ⟨k, hk⟩ := hg₁₁_dvd
    have hk_mem : q k • (q g₁₁, q g₁₂) ∈ C := C.smul_mem (q k) hg₁_mem
    have hk_fst : q k * q g₁₁ = 0 := by
      rw [← map_mul, mul_comm, ← hk, toConstacyclicQuot_X_pow_sub_C]
    have hk_snd : q (k * g₁₂) ∈ I₂ := by
      change (0, q (k * g₁₂)) ∈ C; rw [map_mul, ← hk_fst]; exact hk_mem
    rw [hI₂, mem_span_toConstacyclicQuot_iff_dvd hg₂₂_dvd] at hk_snd
    rw [hk, mul_assoc]; exact mul_dvd_mul_left g₁₁ hk_snd
  refine ⟨g₁₁, g₁₂, g₂₂, hg₁₁_mon, hg₂₂_mon, ⟨hg₁₁_dvd, hg₂₂_dvd, hdeg₁₂, hdvd⟩, hC_eq, ?_⟩
  rw [hC_eq, finrank_codeOfGenPair hg₁₁_dvd hg₂₂_dvd hdvd]

/-- Uniqueness of canonical monic upper-triangular generators for an index-`2` quasi-twisted
code. -/
theorem codeOfGenPair_eq_iff {F : Type*} [Field F] {m : ℕ} [NeZero m] {lam : F}
    {g₁₁ g₁₂ g₂₂ g₁₁' g₁₂' g₂₂' : F[X]} (h : IsCanonicalGenPair m lam g₁₁ g₁₂ g₂₂)
    (h' : IsCanonicalGenPair m lam g₁₁' g₁₂' g₂₂') (hg₁₁ : g₁₁.Monic) (hg₂₂ : g₂₂.Monic)
    (hg₁₁' : g₁₁'.Monic) (hg₂₂' : g₂₂'.Monic) :
    codeOfGenPair m lam g₁₁ g₁₂ g₂₂ = codeOfGenPair m lam g₁₁' g₁₂' g₂₂' ↔
      g₁₁ = g₁₁' ∧ g₂₂ = g₂₂' ∧ g₁₂ = g₁₂' := by
  refine ⟨fun hC ↦ ?_, fun ⟨rfl, rfl, rfl⟩ ↦ rfl⟩
  have hspan₁ : Ideal.span {toCQuot m lam g₁₁} = Ideal.span {toCQuot m lam g₁₁'} := by
    rw [← map_fst_codeOfGenPair m lam g₁₁ g₁₂ g₂₂, hC, map_fst_codeOfGenPair]
  have hdvd₁ : g₁₁ ∣ g₁₁' := by
    rw [← mem_span_toConstacyclicQuot_iff_dvd h.1, hspan₁]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hdvd₁' : g₁₁' ∣ g₁₁ := by
    rw [← mem_span_toConstacyclicQuot_iff_dvd h'.1, ← hspan₁]
    exact Ideal.subset_span (Set.mem_singleton _)
  have heq₁ : g₁₁ = g₁₁' :=
    eq_of_monic_of_associated hg₁₁ hg₁₁' (associated_of_dvd_dvd hdvd₁ hdvd₁')
  have hspan₂ : Ideal.span {toCQuot m lam g₂₂} = Ideal.span {toCQuot m lam g₂₂'} := by
    ext b
    rw [← zero_mk_mem_codeOfGenPair_iff h.1 h.2.2.2, hC,
      zero_mk_mem_codeOfGenPair_iff h'.1 h'.2.2.2]
  have hdvd₂ : g₂₂ ∣ g₂₂' := by
    rw [← mem_span_toConstacyclicQuot_iff_dvd h.2.1, hspan₂]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hdvd₂' : g₂₂' ∣ g₂₂ := by
    rw [← mem_span_toConstacyclicQuot_iff_dvd h'.2.1, ← hspan₂]
    exact Ideal.subset_span (Set.mem_singleton _)
  have heq₂ : g₂₂ = g₂₂' :=
    eq_of_monic_of_associated hg₂₂ hg₂₂' (associated_of_dvd_dvd hdvd₂ hdvd₂')
  subst heq₁ heq₂; refine ⟨rfl, rfl, ?_⟩
  have hmem₁ : (toCQuot m lam g₁₁, toCQuot m lam g₁₂) ∈ codeOfGenPair m lam g₁₁ g₁₂' g₂₂ := by
    rw [← hC, codeOfGenPair]; exact Submodule.subset_span (Set.mem_insert _ _)
  have hmem₁' : (toCQuot m lam g₁₁, toCQuot m lam g₁₂') ∈ codeOfGenPair m lam g₁₁ g₁₂' g₂₂ :=
    Submodule.subset_span (Set.mem_insert _ _)
  have hdiff : (0, toCQuot m lam (g₁₂ - g₁₂')) ∈ codeOfGenPair m lam g₁₁ g₁₂' g₂₂ := by
    simpa [map_sub] using (codeOfGenPair m lam g₁₁ g₁₂' g₂₂).sub_mem hmem₁ hmem₁'
  rw [zero_mk_mem_codeOfGenPair_iff h.1 h'.2.2.2,
    mem_span_toConstacyclicQuot_iff_dvd h.2.1] at hdiff
  have hmod0 : (g₁₂ - g₁₂') %ₘ g₂₂ = 0 := (modByMonic_eq_zero_iff_dvd hg₂₂).mpr hdiff
  have hmod_self : (g₁₂ - g₁₂') %ₘ g₂₂ = g₁₂ - g₁₂' := (modByMonic_eq_self_iff hg₂₂).mpr
    ((degree_sub_le g₁₂ g₁₂').trans_lt (max_lt h.2.2.1 h'.2.2.1))
  exact sub_eq_zero.mp (hmod_self.symm.trans hmod0)

private lemma isUnit_of_mul_self_dvd_X_pow_sub_C {F : Type*} [Field F] {m : ℕ} [NeZero m]
    {lam : F} (hm : (m : F) ≠ 0) (hlam : lam ≠ 0) {d : F[X]} (hd : d * d ∣ X ^ m - C lam) :
    IsUnit d := by
  have hd_left : d ∣ X ^ m - C lam := dvd_trans (dvd_mul_right d d) hd; obtain ⟨r, hr⟩ := hd
  have hderiv : Polynomial.derivative (X ^ m - C lam) = C (m : F) * X ^ (m - 1) := by
    rw [derivative_sub, derivative_X_pow, derivative_C, sub_zero]
  have hderiv_dvd : d ∣ C (m : F) * X ^ (m - 1) := by
    rw [← hderiv]; refine ⟨Polynomial.derivative d * r + Polynomial.derivative (d * r), ?_⟩
    rw [show X ^ m - C lam = d * (d * r) by rw [hr, mul_assoc], derivative_mul]; ring
  have hcomb : d ∣ X * (C (m : F) * X ^ (m - 1)) - C (m : F) * (X ^ m - C lam) := dvd_sub
    (dvd_mul_of_dvd_right hderiv_dvd X) (dvd_mul_of_dvd_right hd_left (C (m : F)))
  have hXpow : X * (C (m : F) * X ^ (m - 1)) = C (m : F) * X ^ m := by
    rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel (NeZero.pos m)]
  have hC : X * (C (m : F) * X ^ (m - 1)) - C (m : F) * (X ^ m - C lam) = C ((m : F) * lam) := by
    rw [hXpow, map_mul]; ring
  rw [hC] at hcomb; exact isUnit_of_dvd_unit hcomb (isUnit_C.mpr (mul_ne_zero hm hlam).isUnit)

/-- Any two complementary factors `a * b = X ^ m - C lam` (`(m : F) ≠ 0`, `lam ≠ 0`) are
coprime. -/
theorem isCoprime_of_mul_eq_X_pow_sub_C {F : Type*} [Field F] {m : ℕ} [NeZero m] {lam : F}
    (hm : (m : F) ≠ 0) (hlam : lam ≠ 0) {a b : F[X]} (hab : a * b = X ^ m - C lam) :
    IsCoprime a b := by
  classical
  let d := EuclideanDomain.gcd a b
  have hd_sq : d * d ∣ X ^ m - C lam := hab ▸ mul_dvd_mul (EuclideanDomain.gcd_dvd_left a b)
    (EuclideanDomain.gcd_dvd_right a b)
  obtain ⟨u, hu⟩ := isUnit_of_mul_self_dvd_X_pow_sub_C hm hlam hd_sq
  have hbez := EuclideanDomain.gcd_eq_gcd_ab a b
  change d = a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b at hbez
  refine ⟨↑u⁻¹ * EuclideanDomain.gcdA a b, ↑u⁻¹ * EuclideanDomain.gcdB a b, ?_⟩
  calc
    (↑u⁻¹ * EuclideanDomain.gcdA a b) * a + (↑u⁻¹ * EuclideanDomain.gcdB a b) * b = ↑u⁻¹ * d := by
      rw [hbez]; ring
    _ = 1 := by rw [← hu, Units.inv_mul]

/-- Divisibility `g₁₁ * g₂₂ ∣ (X ^ m - C lam) * g₁₂` is equivalent to `gcd g₁₁ g₂₂ ∣ g₁₂` when
`(m : F) ≠ 0` and `lam ≠ 0`. -/
theorem mul_dvd_X_pow_sub_C_mul_iff_gcd_dvd {F : Type*} [Field F] [DecidableEq F] {m : ℕ}
    [NeZero m] {lam : F} (hm : (m : F) ≠ 0) (hlam : lam ≠ 0) {g₁₁ g₁₂ g₂₂ : F[X]}
    (hg₁₁ : g₁₁ ∣ X ^ m - C lam) (hg₂₂ : g₂₂ ∣ X ^ m - C lam) :
    g₁₁ * g₂₂ ∣ (X ^ m - C lam) * g₁₂ ↔ EuclideanDomain.gcd g₁₁ g₂₂ ∣ g₁₂ := by
  let g := EuclideanDomain.gcd g₁₁ g₂₂; have hg₁ : g ∣ g₁₁ := EuclideanDomain.gcd_dvd_left g₁₁ g₂₂
  have hg₂ : g ∣ g₂₂ := EuclideanDomain.gcd_dvd_right g₁₁ g₂₂
  have hgP : g ∣ X ^ m - C lam := dvd_trans hg₁ hg₁₁
  have hg0 : g ≠ 0 := ne_zero_of_dvd_X_pow_sub_C hgP
  obtain ⟨g₁₁', hg₁₁'⟩ := hg₁; obtain ⟨g₂₂', hg₂₂'⟩ := hg₂
  have hcop' : IsCoprime g₁₁' g₂₂' := by
    refine ⟨EuclideanDomain.gcdA g₁₁ g₂₂, EuclideanDomain.gcdB g₁₁ g₂₂, ?_⟩
    apply mul_left_cancel₀ hg0
    calc
      g * (EuclideanDomain.gcdA g₁₁ g₂₂ * g₁₁' + EuclideanDomain.gcdB g₁₁ g₂₂ * g₂₂') =
          (g * g₁₁') * EuclideanDomain.gcdA g₁₁ g₂₂ +
            (g * g₂₂') * EuclideanDomain.gcdB g₁₁ g₂₂ := by ring
      _ = g * 1 := by rw [← hg₁₁', ← hg₂₂', mul_one, ← EuclideanDomain.gcd_eq_gcd_ab g₁₁ g₂₂]
  obtain ⟨p₀, hp₀⟩ := hgP
  have hd₁ : g₁₁' ∣ p₀ := (mul_dvd_mul_iff_left hg0).mp (by rw [← hg₁₁', ← hp₀]; exact hg₁₁)
  have hd₂ : g₂₂' ∣ p₀ := (mul_dvd_mul_iff_left hg0).mp (by rw [← hg₂₂', ← hp₀]; exact hg₂₂)
  obtain ⟨u, hu⟩ := hcop'.mul_dvd hd₁ hd₂
  have hP : X ^ m - C lam = (g * g₁₁' * g₂₂') * u := by rw [hp₀, hu]; ring
  have hL0 : g * g₁₁' * g₂₂' ≠ 0 := ne_zero_of_dvd_X_pow_sub_C ⟨u, hP⟩
  have hcop_gu : IsCoprime g u := (isCoprime_of_mul_eq_X_pow_sub_C hm hlam
    (show g * (g₁₁' * g₂₂' * u) = X ^ m - C lam by rw [hP]; ring)).of_mul_right_right
  have hmul : g₁₁ * g₂₂ = (g * g₁₁' * g₂₂') * g := by rw [hg₁₁', hg₂₂']; ring
  change g₁₁ * g₂₂ ∣ (X ^ m - C lam) * g₁₂ ↔ g ∣ g₁₂
  rw [hmul, hP, mul_assoc (g * g₁₁' * g₂₂') u g₁₂, mul_dvd_mul_iff_left hL0]
  exact ⟨hcop_gu.dvd_of_dvd_mul_left, fun h ↦ dvd_mul_of_dvd_right h u⟩

/-- If `codeOfGenPair m lam g₁₁ g₁₂ g₂₂` is generated by one element, then
`(X ^ m - C lam) ∣ g₁₁ * g₂₂`. -/
theorem X_pow_sub_C_dvd_mul_of_exists_single_gen {F : Type*} [CommRing F] {m : ℕ} {lam : F}
    {g₁₁ g₁₂ g₂₂ : F[X]}
    (hsingle : ∃ h₁ h₂ : F[X], codeOfGenPair m lam g₁₁ g₁₂ g₂₂ = codeOfSingleGen m lam h₁ h₂) :
    (X ^ m - C lam) ∣ g₁₁ * g₂₂ := by
  obtain ⟨h₁, h₂, hC⟩ := hsingle
  have hg₁ : (toCQuot m lam g₁₁, toCQuot m lam g₁₂) ∈ codeOfSingleGen m lam h₁ h₂ := by
    rw [← hC, codeOfGenPair]; exact Submodule.subset_span (Set.mem_insert _ _)
  have hg₂ : (0, toCQuot m lam g₂₂) ∈ codeOfSingleGen m lam h₁ h₂ := by
    rw [← hC, codeOfGenPair]
    exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  obtain ⟨a, ha₁, _⟩ := mem_codeOfSingleGen_iff.mp hg₁
  obtain ⟨b, hb₁, hb₂⟩ := mem_codeOfSingleGen_iff.mp hg₂; dsimp only at ha₁ hb₁ hb₂
  rw [← toConstacyclicQuot_eq_zero_iff, map_mul, ← ha₁, ← hb₂]
  calc
    a * toCQuot m lam h₁ * (b * toCQuot m lam h₂) =
        a * (b * toCQuot m lam h₁) * toCQuot m lam h₂ := by ring
    _ = 0 := by rw [hb₁, mul_zero, zero_mul]

/-- When `(m : F) ≠ 0`, `lam ≠ 0`, `IsCanonicalGenPair m lam g₁₁ g₁₂ g₂₂`, and
`(X ^ m - C lam) ∣ g₁₁ * g₂₂`, `codeOfGenPair m lam g₁₁ g₁₂ g₂₂` is generated by one element. -/
theorem exists_single_gen_of_X_pow_sub_C_dvd_mul {F : Type*} [Field F] {m : ℕ} [NeZero m]
    {lam : F} (hm : (m : F) ≠ 0) (hlam : lam ≠ 0) {g₁₁ g₁₂ g₂₂ : F[X]}
    (h : IsCanonicalGenPair m lam g₁₁ g₁₂ g₂₂) (hdvd : (X ^ m - C lam) ∣ g₁₁ * g₂₂) :
    ∃ h₁ h₂ : F[X], codeOfGenPair m lam g₁₁ g₁₂ g₂₂ = codeOfSingleGen m lam h₁ h₂ := by
  obtain ⟨k₁, hk₁⟩ := h.1; obtain ⟨k₂, hk₂⟩ := h.2.1; obtain ⟨v, hv⟩ := hdvd
  have hg₁₁0 : g₁₁ ≠ 0 := h.g₁₁_ne_zero
  have hg₂₂_eq : g₂₂ = k₁ * v := mul_left_cancel₀ hg₁₁0 (by rw [hv, hk₁, mul_assoc])
  have hP_fact : k₁ * (v * k₂) = X ^ m - C lam := by rw [← mul_assoc, ← hg₂₂_eq, ← hk₂]
  obtain ⟨f, u, hbez⟩ := (isCoprime_of_mul_eq_X_pow_sub_C hm hlam hP_fact).of_mul_right_right
  have hs_dvd : g₂₂ ∣ k₁ * g₁₂ :=
    (mul_dvd_mul_iff_left hg₁₁0).mp (by rw [← mul_assoc, ← hk₁]; exact h.2.2.2)
  obtain ⟨s, hs⟩ := hs_dvd
  let b : F[X] := f * (1 - s); let h₁ : F[X] := g₁₁; let h₂ : F[X] := g₁₂ + b * g₂₂
  refine ⟨h₁, h₂, ?_⟩; let q := toCQuot m lam
  have hk₁_h₁ : q k₁ * q h₁ = 0 := by
    rw [← map_mul, mul_comm, ← hk₁, toConstacyclicQuot_X_pow_sub_C]
  have hk₁_h₂ : q k₁ * q h₂ = q g₂₂ := by
    rw [← map_mul, toConstacyclicQuot_eq_iff]; refine ⟨-(u * (1 - s)), ?_⟩
    have hfk : f * k₁ = 1 - u * k₂ := eq_sub_of_add_eq hbez
    calc
      k₁ * h₂ - g₂₂ = g₂₂ * s + (f * k₁) * (1 - s) * g₂₂ - g₂₂ := by
        dsimp [h₂, b]; rw [← hs]; ring
      _ = (X ^ m - C lam) * -(u * (1 - s)) := by rw [hfk, hk₂]; ring
  have hg₂_mem : (0, q g₂₂) ∈ codeOfSingleGen m lam h₁ h₂ :=
    mem_codeOfSingleGen_iff.mpr ⟨q k₁, hk₁_h₁, hk₁_h₂⟩
  have hg₁_mem : (q g₁₁, q g₁₂) ∈ codeOfSingleGen m lam h₁ h₂ := by
    have heq : (q g₁₁, q g₁₂) = (q h₁, q h₂) - q b • (0, q g₂₂) := by
      ext
      · simp [h₁]
      · change q g₁₂ = q (g₁₂ + b * g₂₂) - q b * q g₂₂; rw [map_add, map_mul, add_sub_cancel_right]
    rw [heq]
    exact (codeOfSingleGen m lam h₁ h₂).sub_mem (Submodule.subset_span (Set.mem_singleton _))
      ((codeOfSingleGen m lam h₁ h₂).smul_mem (q b) hg₂_mem)
  refine le_antisymm ?_ ?_
  · rw [codeOfGenPair, Submodule.span_le]; rintro x (rfl | rfl) <;> [exact hg₁_mem; exact hg₂_mem]
  · rw [codeOfSingleGen, Submodule.span_le, Set.singleton_subset_iff]
    have heq : (q h₁, q h₂) = (q g₁₁, q g₁₂) + q b • (0, q g₂₂) := by
      ext
      · simp [h₁]
      · change q (g₁₂ + b * g₂₂) = q g₁₂ + q b * q g₂₂; rw [map_add, map_mul]
    rw [heq]
    exact (codeOfGenPair m lam g₁₁ g₁₂ g₂₂).add_mem (Submodule.subset_span (Set.mem_insert _ _))
      ((codeOfGenPair m lam g₁₁ g₁₂ g₂₂).smul_mem (q b) (Submodule.subset_span
        (Set.mem_insert_of_mem _ (Set.mem_singleton _))))

private local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma X_add_one_eq_X_sub_C_one_zmod_two : (X + 1 : (ZMod 2)[X]) = X - C 1 := by
  have h1 : (1 : (ZMod 2)[X]) = -1 := by
    rw [← map_one C, ← map_neg C]; exact congrArg C (by decide : (1 : ZMod 2) = -1)
  rw [map_one, sub_eq_add_neg, ← h1]

private lemma sq_X_add_one_dvd_of_eval_one_ne_zero {u v : (ZMod 2)[X]}
    (hdvd : (X + 1) ^ 2 ∣ u * v) (hu : u.eval 1 ≠ 0) : (X + 1) ^ 2 ∣ v := by
  have hX1 := X_add_one_eq_X_sub_C_one_zmod_two; obtain ⟨q, hq⟩ := hdvd
  have hv1 : v.eval 1 = 0 := by
    have hev := congrArg (Polynomial.eval 1) hq
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, (by decide : (1 + 1 : ZMod 2) = 0), zero_pow (by decide : 2 ≠ 0),
      zero_mul] at hev
    exact (mul_eq_zero.mp hev).resolve_left hu
  have hd1 : (X + 1 : (ZMod 2)[X]) ∣ v := by rw [hX1, dvd_iff_isRoot]; exact hv1
  obtain ⟨v', rfl⟩ := hd1
  have hX1_ne : (X + 1 : (ZMod 2)[X]) ≠ 0 := hX1 ▸ (monic_X_sub_C 1).ne_zero
  have hq' : u * v' = (X + 1) * q := mul_left_cancel₀ hX1_ne <| by
    calc
      (X + 1) * (u * v') = (X + 1) ^ 2 * q := by rw [← hq]; ring
      _ = (X + 1) * ((X + 1) * q) := by ring
  have hv'1 : v'.eval 1 = 0 := by
    have hev := congrArg (Polynomial.eval 1) hq'
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      (by decide : (1 + 1 : ZMod 2) = 0), zero_mul] at hev
    exact (mul_eq_zero.mp hev).resolve_left hu
  have hd2 : (X + 1 : (ZMod 2)[X]) ∣ v' := by rw [hX1, dvd_iff_isRoot]; exact hv'1
  obtain ⟨v'', rfl⟩ := hd2; exact ⟨v'', by ring⟩

/-- Counterexample over `ZMod 2` (`m = 6`, `lam = 1`): `(X ^ 6 - C 1) ∣ g₁₁ * g₂₂` holds for a
canonical generator pair whose code is not generated by one element. -/
theorem example_3_1_not_single_gen_zmod_two :
    let g₁₁ : (ZMod 2)[X] := (X + 1) * (X ^ 2 + X + 1)
    let g₁₂ : (ZMod 2)[X] := X * (X + 1) * (X ^ 2 + X + 1)
    let g₂₂ : (ZMod 2)[X] := (X + 1) * (X ^ 2 + X + 1) ^ 2
    IsCanonicalGenPair 6 (1 : ZMod 2) g₁₁ g₁₂ g₂₂ ∧
      (X ^ 6 - C (1 : ZMod 2)) ∣ g₁₁ * g₂₂ ∧
      ¬ ∃ h₁ h₂ : (ZMod 2)[X],
        codeOfGenPair 6 (1 : ZMod 2) g₁₁ g₁₂ g₂₂ = codeOfSingleGen 6 (1 : ZMod 2) h₁ h₂ := by
  dsimp only; set g₁₁ : (ZMod 2)[X] := (X + 1) * (X ^ 2 + X + 1)
  set g₁₂ : (ZMod 2)[X] := X * (X + 1) * (X ^ 2 + X + 1)
  set g₂₂ : (ZMod 2)[X] := (X + 1) * (X ^ 2 + X + 1) ^ 2
  have hg₁₂_eq : g₁₂ = X * g₁₁ := by dsimp [g₁₁, g₁₂]; ring
  have hg₂₂_eq' : g₂₂ = (X ^ 2 + (X + 1)) * g₁₁ := by dsimp [g₁₁, g₂₂]; ring
  have h20 : (2 : (ZMod 2)[X]) = 0 := by
    change Polynomial.C (2 : ZMod 2) = 0; rw [(by decide : (2 : ZMod 2) = 0), map_zero]
  have hfact : (X ^ 6 - C (1 : ZMod 2)) = (X + 1) ^ 2 * (X ^ 2 + X + 1) ^ 2 := by
    rw [map_one, show (X ^ 6 - 1 : (ZMod 2)[X]) = (X + 1) ^ 2 * (X ^ 2 + X + 1) ^ 2 - 2 *
      (2 * X ^ 5 + 4 * X ^ 4 + 5 * X ^ 3 + 4 * X ^ 2 + 2 * X + 1) by ring, h20, zero_mul, sub_zero]
  have hg₁₁_dvd : g₁₁ ∣ (X ^ 6 - C (1 : ZMod 2)) :=
    ⟨(X + 1) * (X ^ 2 + X + 1), by rw [hfact]; dsimp [g₁₁]; ring⟩
  have hg₂₂_dvd : g₂₂ ∣ (X ^ 6 - C (1 : ZMod 2)) := ⟨X + 1, by rw [hfact]; dsimp [g₂₂]; ring⟩
  have hmul_dvd : (X ^ 6 - C (1 : ZMod 2)) ∣ g₁₁ * g₂₂ :=
    ⟨X ^ 2 + X + 1, by rw [hfact]; dsimp [g₁₁, g₂₂]; ring⟩
  have hcan_dvd : g₁₁ * g₂₂ ∣ (X ^ 6 - C (1 : ZMod 2)) * g₁₂ :=
    ⟨X * (X + 1), by rw [hfact]; dsimp [g₁₁, g₁₂, g₂₂]; ring⟩
  have hmon₁ : (X + 1 : (ZMod 2)[X]).Monic := by
    simpa only [map_one] using monic_X_add_C (1 : ZMod 2)
  have hdeg_X1 : (X + 1 : (ZMod 2)[X]).degree = 1 := by
    simpa only [map_one] using degree_X_add_C (1 : ZMod 2)
  have hdeg_X2 : (X ^ 2 + (X + 1) : (ZMod 2)[X]).degree = 2 := by
    rw [degree_add_eq_left_of_degree_lt (by rw [hdeg_X1, degree_X_pow]; decide), degree_X_pow]; rfl
  have hg₁₁0 : g₁₁ ≠ 0 := ne_zero_of_dvd_X_pow_sub_C hg₁₁_dvd
  have hdeg_g₁₂ : g₁₂.degree = ((1 + g₁₁.natDegree : ℕ) : WithBot ℕ) := by
    rw [hg₁₂_eq, degree_mul, degree_X, degree_eq_natDegree hg₁₁0]; rfl
  have hdeg_g₂₂ : g₂₂.degree = ((2 + g₁₁.natDegree : ℕ) : WithBot ℕ) := by
    rw [hg₂₂_eq', degree_mul, hdeg_X2, degree_eq_natDegree hg₁₁0]; rfl
  have hdeg_lt : g₁₂.degree < g₂₂.degree := by
    rw [hdeg_g₁₂, hdeg_g₂₂]
    exact Nat.cast_lt.mpr (Nat.add_lt_add_right (by decide : 1 < 2) _)
  refine ⟨⟨hg₁₁_dvd, hg₂₂_dvd, hdeg_lt, hcan_dvd⟩, hmul_dvd, ?_⟩
  rintro ⟨h₁, h₂, hC⟩
  have hsq_dvd_P : (X + 1 : (ZMod 2)[X]) ^ 2 ∣ (X ^ 6 - C (1 : ZMod 2)) :=
    ⟨(X ^ 2 + X + 1) ^ 2, hfact⟩
  have hnot_X1 : ¬ ((X + 1 : (ZMod 2)[X]) ^ 2 ∣ (X + 1)) := by
    rintro ⟨q, hq⟩
    have hq' : (1 : (ZMod 2)[X]) = (X + 1) * q :=
      mul_left_cancel₀ hmon₁.ne_zero (by rw [mul_one, ← mul_assoc, ← sq, ← hq])
    have hev := congrArg (Polynomial.eval 1) hq'
    simp only [Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      (by decide : (1 + 1 : ZMod 2) = 0), zero_mul] at hev
    exact one_ne_zero hev
  have hnot_g₁₁ : ¬ ((X + 1 : (ZMod 2)[X]) ^ 2 ∣ g₁₁) := fun h ↦
    hnot_X1 (sq_X_add_one_dvd_of_eval_one_ne_zero
      (by simpa only [g₁₁, mul_comm (X + 1)] using h)
      (by simp only [eval_pow, eval_add, eval_X, eval_one]; decide))
  have hnot_g₂₂ : ¬ ((X + 1 : (ZMod 2)[X]) ^ 2 ∣ g₂₂) := fun h ↦
    hnot_X1 (sq_X_add_one_dvd_of_eval_one_ne_zero
      (by simpa only [g₂₂, mul_comm (X + 1)] using h)
      (by simp only [eval_pow, eval_add, eval_X, eval_one]; decide))
  let q := toCQuot 6 (1 : ZMod 2)
  have hmem₁ : (q g₁₁, q g₁₂) ∈ codeOfSingleGen 6 (1 : ZMod 2) h₁ h₂ := by
    rw [← hC, codeOfGenPair]; exact Submodule.subset_span (Set.mem_insert _ _)
  have hmem₂ : (0, q g₂₂) ∈ codeOfSingleGen 6 (1 : ZMod 2) h₁ h₂ := by
    rw [← hC, codeOfGenPair]
    exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  obtain ⟨u, hu₁, hu₂⟩ := mem_codeOfSingleGen_iff.mp hmem₁
  obtain ⟨v, hv₁, hv₂⟩ := mem_codeOfSingleGen_iff.mp hmem₂
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
  change q a * q h₁ = q g₁₁ at hu₁; change q a * q h₂ = q g₁₂ at hu₂
  change q b * q h₁ = 0 at hv₁; change q b * q h₂ = q g₂₂ at hv₂
  rw [← map_mul, toConstacyclicQuot_eq_iff] at hu₁ hu₂ hv₂
  rw [← map_mul, toConstacyclicQuot_eq_zero_iff] at hv₁
  have hd₁ : (X + 1) ^ 2 ∣ a * h₁ - g₁₁ := dvd_trans hsq_dvd_P hu₁
  have hd₂ : (X + 1) ^ 2 ∣ a * h₂ - X * g₁₁ := hg₁₂_eq ▸ dvd_trans hsq_dvd_P hu₂
  have hd₃ : (X + 1) ^ 2 ∣ b * h₁ := dvd_trans hsq_dvd_P hv₁
  have hd₄ : (X + 1) ^ 2 ∣ b * h₂ - g₂₂ := dvd_trans hsq_dvd_P hv₂
  have hd_rel₁ : (X + 1) ^ 2 ∣ a * (h₂ - X * h₁) := by
    rw [show a * (h₂ - X * h₁) = (a * h₂ - X * g₁₁) - X * (a * h₁ - g₁₁) by ring]
    exact dvd_sub hd₂ (dvd_mul_of_dvd_right hd₁ X)
  have hd_rel₂ : (X + 1) ^ 2 ∣ b * (h₂ - X * h₁) - g₂₂ := by
    rw [show b * (h₂ - X * h₁) - g₂₂ = (b * h₂ - g₂₂) - X * (b * h₁) by ring]
    exact dvd_sub hd₄ (dvd_mul_of_dvd_right hd₃ X)
  have hX1 := X_add_one_eq_X_sub_C_one_zmod_two
  by_cases ha1 : a.eval 1 = 0
  · have hda : (X + 1 : (ZMod 2)[X]) ∣ a := by rw [hX1, dvd_iff_isRoot]; exact ha1
    by_cases hh1 : h₁.eval 1 = 0
    · have hdh : (X + 1 : (ZMod 2)[X]) ∣ h₁ := by rw [hX1, dvd_iff_isRoot]; exact hh1
      have hsq_ah : (X + 1) ^ 2 ∣ a * h₁ := by rw [sq]; exact mul_dvd_mul hda hdh
      exact hnot_g₁₁ ((dvd_sub_right hsq_ah).mp hd₁)
    · have hsq_b := sq_X_add_one_dvd_of_eval_one_ne_zero (mul_comm b h₁ ▸ hd₃) hh1
      exact hnot_g₂₂ ((dvd_sub_right (dvd_mul_of_dvd_left hsq_b h₂)).mp hd₄)
  · have hsq_diff := sq_X_add_one_dvd_of_eval_one_ne_zero hd_rel₁ ha1
    exact hnot_g₂₂ ((dvd_sub_right (dvd_mul_of_dvd_right hsq_diff b)).mp hd_rel₂)

/-- Dimension formula `m - (EuclideanDomain.gcd g₁₁ g₁₂).natDegree` for
`codeOfSingleGen m lam g₁₁ g₁₂` when `g₁₁ ∣ X ^ m - C lam` (without requiring `(m : F) ≠ 0`). -/
theorem finrank_codeOfSingleGen {F : Type*} [Field F] [DecidableEq F] {m : ℕ} [NeZero m]
    {lam : F} {g₁₁ g₁₂ : F[X]} (hg₁₁ : g₁₁ ∣ X ^ m - C lam) :
    Module.finrank F (codeOfSingleGen m lam g₁₁ g₁₂) =
      m - (EuclideanDomain.gcd g₁₁ g₁₂).natDegree := by
  let R := CQuot F m lam; let q := toCQuot m lam; let g := EuclideanDomain.gcd g₁₁ g₁₂
  have hg_dvd : g ∣ X ^ m - C lam := dvd_trans (EuclideanDomain.gcd_dvd_left g₁₁ g₁₂) hg₁₁
  have hg0 : g ≠ 0 := ne_zero_of_dvd_X_pow_sub_C hg_dvd; obtain ⟨k, hk⟩ := hg_dvd
  have hk_dvd : k ∣ X ^ m - C lam := ⟨g, by rw [hk, mul_comm]⟩
  have hk0 : k ≠ 0 := ne_zero_of_dvd_X_pow_sub_C hk_dvd
  let φ : R →ₗ[F] R × R :=
    { toFun := fun r ↦ (r * q g₁₁, r * q g₁₂)
      map_add' := fun r₁ r₂ ↦ by ext <;> simp [add_mul]
      map_smul' := fun c r ↦ by ext <;> simp [Algebra.smul_def, mul_assoc] }
  have hrange : LinearMap.range φ = (codeOfSingleGen m lam g₁₁ g₁₂).restrictScalars F := by
    ext x; change (∃ r : R, φ r = x) ↔ x ∈ codeOfSingleGen m lam g₁₁ g₁₂
    rw [mem_codeOfSingleGen_iff]
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, congrArg Prod.fst hr, congrArg Prod.snd hr⟩,
      fun ⟨r, h₁, h₂⟩ ↦ ⟨r, Prod.ext h₁ h₂⟩⟩
  have hker : LinearMap.ker φ = (Ideal.span {q k}).restrictScalars F := by
    ext r; obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
    change (q f * q g₁₁, q f * q g₁₂) = (0, 0) ↔ q f ∈ Ideal.span {q k}
    rw [mem_span_toConstacyclicQuot_iff_dvd hk_dvd, Prod.mk.injEq, ← map_mul, ← map_mul,
      toConstacyclicQuot_eq_zero_iff, toConstacyclicQuot_eq_zero_iff]
    constructor
    · rintro ⟨hd₁, hd₂⟩
      have hbez : f * g = (f * g₁₁) * EuclideanDomain.gcdA g₁₁ g₁₂ +
          (f * g₁₂) * EuclideanDomain.gcdB g₁₁ g₁₂ := by
        calc
          f * g = f * (g₁₁ * EuclideanDomain.gcdA g₁₁ g₁₂ +
              g₁₂ * EuclideanDomain.gcdB g₁₁ g₁₂) := by rw [← EuclideanDomain.gcd_eq_gcd_ab g₁₁ g₁₂]
          _ = (f * g₁₁) * EuclideanDomain.gcdA g₁₁ g₁₂ +
              (f * g₁₂) * EuclideanDomain.gcdB g₁₁ g₁₂ := by ring
      have hd_fg : X ^ m - C lam ∣ f * g := hbez ▸ dvd_add (dvd_mul_of_dvd_left hd₁ _)
        (dvd_mul_of_dvd_left hd₂ _)
      exact (mul_dvd_mul_iff_left hg0).mp (by rw [← hk, mul_comm g f]; exact hd_fg)
    · rintro ⟨w, rfl⟩; obtain ⟨w₁, hw₁⟩ := EuclideanDomain.gcd_dvd_left g₁₁ g₁₂
      obtain ⟨w₂, hw₂⟩ := EuclideanDomain.gcd_dvd_right g₁₁ g₁₂
      exact ⟨⟨w * w₁, by rw [hk, hw₁]; ring⟩, ⟨w * w₂, by rw [hk, hw₂]; ring⟩⟩
  have hdim := LinearMap.finrank_range_add_finrank_ker φ
  have hker_dim : Module.finrank F (LinearMap.ker φ) = m - k.natDegree := by
    rw [hker]; exact finrank_ideal_span_toConstacyclicQuot hk_dvd
  have hrange_dim : Module.finrank F (LinearMap.range φ) =
      Module.finrank F (codeOfSingleGen m lam g₁₁ g₁₂) := by
    rw [hrange]; rfl
  have hR : Module.finrank F R = m := finrank_constacyclicQuot F m lam
  have hsum_deg : g.natDegree + k.natDegree = m := by
    rw [← natDegree_mul hg0 hk0, ← hk, natDegree_X_pow_sub_C]
  change Module.finrank F (codeOfSingleGen m lam g₁₁ g₁₂) = m - g.natDegree; omega

/-- Over a finite field `F`, `(m : F) ≠ 0` is equivalent to `Nat.Coprime m (Nat.card F)`. -/
theorem natCast_ne_zero_iff_coprime_card {F : Type*} [Field F] [Finite F] (m : ℕ) :
    (m : F) ≠ 0 ↔ Nat.Coprime m (Nat.card F) := by
  let _ := Fintype.ofFinite F
  obtain ⟨n, hp, hcard⟩ := FiniteField.card F (ringChar F)
  rw [Nat.card_eq_fintype_card, hcard, ne_eq, CharP.cast_eq_zero_iff F (ringChar F) m,
    Nat.coprime_pow_right_iff n.pos, Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]

/-- Finite-field specialization of `mul_dvd_X_pow_sub_C_mul_iff_gcd_dvd` under the paper's
coprimality hypothesis `Nat.Coprime m (Nat.card F)` (Remark 3.1). -/
theorem mul_dvd_X_pow_sub_C_mul_iff_gcd_dvd_of_coprime {F : Type*} [Field F] [Finite F]
    [DecidableEq F] {m : ℕ} [NeZero m] (hm : Nat.Coprime m (Nat.card F)) {lam : F} (hlam : lam ≠ 0)
    {g₁₁ g₁₂ g₂₂ : F[X]} (hg₁₁ : g₁₁ ∣ X ^ m - C lam) (hg₂₂ : g₂₂ ∣ X ^ m - C lam) :
    g₁₁ * g₂₂ ∣ (X ^ m - C lam) * g₁₂ ↔ EuclideanDomain.gcd g₁₁ g₂₂ ∣ g₁₂ :=
  mul_dvd_X_pow_sub_C_mul_iff_gcd_dvd ((natCast_ne_zero_iff_coprime_card m).mpr hm) hlam hg₁₁ hg₂₂

/-- Finite-field converse of Theorem 3.2 under the paper's coprimality hypothesis
`Nat.Coprime m (Nat.card F)`. -/
theorem exists_single_gen_of_X_pow_sub_C_dvd_mul_of_coprime {F : Type*} [Field F] [Finite F]
    {m : ℕ} [NeZero m] (hm : Nat.Coprime m (Nat.card F)) {lam : F} (hlam : lam ≠ 0)
    {g₁₁ g₁₂ g₂₂ : F[X]} (h : IsCanonicalGenPair m lam g₁₁ g₁₂ g₂₂)
    (hdvd : (X ^ m - C lam) ∣ g₁₁ * g₂₂) :
    ∃ h₁ h₂ : F[X], codeOfGenPair m lam g₁₁ g₁₂ g₂₂ = codeOfSingleGen m lam h₁ h₂ :=
  exists_single_gen_of_X_pow_sub_C_dvd_mul
    ((natCast_ne_zero_iff_coprime_card m).mpr hm) hlam h hdvd

/-- Full equivalence of Theorem 3.2 under `[Finite F]` and `Nat.Coprime m (Nat.card F)`:
`codeOfGenPair m lam g₁₁ g₁₂ g₂₂` is 1-generator iff `(X ^ m - C lam) ∣ g₁₁ * g₂₂`. -/
theorem exists_single_gen_iff_X_pow_sub_C_dvd_mul_of_coprime {F : Type*} [Field F] [Finite F]
    {m : ℕ} [NeZero m] (hm : Nat.Coprime m (Nat.card F)) {lam : F} (hlam : lam ≠ 0)
    {g₁₁ g₁₂ g₂₂ : F[X]} (h : IsCanonicalGenPair m lam g₁₁ g₁₂ g₂₂) :
    (∃ h₁ h₂ : F[X], codeOfGenPair m lam g₁₁ g₁₂ g₂₂ = codeOfSingleGen m lam h₁ h₂) ↔
      (X ^ m - C lam) ∣ g₁₁ * g₂₂ :=
  ⟨X_pow_sub_C_dvd_mul_of_exists_single_gen,
    exists_single_gen_of_X_pow_sub_C_dvd_mul_of_coprime hm hlam h⟩

end Papers.arxiv_2603_06309
