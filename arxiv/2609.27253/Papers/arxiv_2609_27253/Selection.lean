module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yibo Gao, Yulin Peng, Hanlin Xu, "Bounded
   joins of biclosed sets", arXiv:2609.27253, https://arxiv.org/abs/2609.27253v2. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2609_27253.Defs

import PaperLib.GroupTheory.Coxeter.ShortInversionClosure
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.Coxeter.ChainProperty
import TauCeti.GroupTheory.Coxeter.Dihedral
import TauCeti.GroupTheory.Coxeter.Matsumoto

/-!
# Root Selection and Braid-Move Invariance of Least Carriers

Let `cs : CoxeterSystem M W` be an arbitrary Coxeter system on a group `W` with simple reflections
indexed by `B`, acting on `B →₀ ℝ` via `cs.geometricRepresentation` with positive geometric roots
`cs.posGeometricRoots` (`Φ⁺`), left root inversions `cs.rootInversions w` (`I(w)`), and right root
inversions `cs.rightRootInversions w` (`I_R(w)`). Working in full generality under standard Lean
axioms without any finiteness hypothesis on `B` or `W`, this module establishes the root-selection
theorem for `arXiv:2609.27253v2`:

1. **Internal dihedral suffix least-carrier length bound
   (`braid_internal_leastCarrier_length_lt`)**: for distinct `s, t : B` with `M s t ≠ 0` and any
   `x : W` such that `w_H * x` is reduced (`w_H = cs.wordProd (braidWord M s t)`), along any
   internal left-weak cover `u ⋖_L v = s_s * u` (`x <_L u` and `v <_L w_H * x`) between `x` and
   `w_H * x`, the least carriers `p = min 𝒞_v(u⁻¹ α_s)` and `q_r = min 𝒞_{s_r x}(x⁻¹ α_r)` exist
   for `r ∈ {s, t}` and satisfy `cs.length q_r < cs.length p`.
2. **Root selection in Bruhat intervals (`exists_bruhatCovBy_and_isLeastCarrier`)**: for every
   strict Bruhat pair `y <_B w` in `W`, there exists `β ∈ cs.rightRootInversions w` such that
   `y ⋖_B y * t_β ≤_B w` and `carriers cs w β` admits a least element in left weak order.

## Main declarations

* `Papers.arxiv_2609_27253.braid_internal_leastCarrier_length_lt`
* `Papers.arxiv_2609_27253.exists_bruhatCovBy_and_isLeastCarrier`

## Source correspondence

`main.tex` (`arXiv:2609.27253v2`):

* Subsection 3.4, Lemma 3.8: `braid_internal_leastCarrier_length_lt`.
* Subsection 3.4, Proposition 3.9:
  `exists_bruhatCovBy_and_isLeastCarrier`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_27253

/-! ### Internal helpers for dihedral suffixes and descending Bruhat chains -/

section BraidLemma

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Transport of simple roots by `g⁻¹` remains positive when `i` is not a left descent of `g`,
producing the reflection `g⁻¹ * s_i * g`. -/
private lemma inv_apply_single_mem_posGeometricRoots_and_reflection {g : W} {i : B}
    (hi : ¬ cs.IsLeftDescent g i) :
    ∃ hβ : cs.geometricRepresentation g⁻¹ (Finsupp.single i 1) ∈ cs.posGeometricRoots,
      (cs.reflectionOfPosRoot ⟨_, hβ⟩).1 = g⁻¹ * cs.simple i * g := by
  have hnotR : ¬ cs.IsRightDescent g⁻¹ i := by
    rwa [cs.isRightDescent_inv_iff]
  have hβ : cs.geometricRepresentation g⁻¹ (Finsupp.single i 1) ∈ cs.posGeometricRoots :=
    (cs.geometricRepresentation_single_mem_posGeometricRoots_iff g⁻¹ i).mpr hnotR
  refine ⟨hβ, ?_⟩
  have hcoe := cs.reflectionOfPosRoot_coe_of_eq (β := ⟨_, hβ⟩) (u := g⁻¹) (i := i) rfl
  simpa [inv_inv] using hcoe

/-- Left descents in `J` of `g * x` agree with those of `g` when `g ∈ cs.parabolic J` and
length is additive across `cs.parabolic J * x`. -/
private lemma isLeftDescent_mul_iff_of_mem_parabolic {J : Set B} {g x : W}
    (hg : g ∈ cs.parabolic J)
    (hx : ∀ h ∈ cs.parabolic J, cs.length (h * x) = cs.length h + cs.length x)
    {r : B} (hr : r ∈ J) :
    cs.IsLeftDescent (g * x) r ↔ cs.IsLeftDescent g r := by
  have hrg : cs.simple r * g ∈ cs.parabolic J :=
    mul_mem (cs.simple_mem_parabolic hr) hg
  have h1 : cs.length (g * x) = cs.length g + cs.length x := hx g hg
  have h2 : cs.length (cs.simple r * (g * x)) = cs.length (cs.simple r * g) + cs.length x := by
    rw [← mul_assoc]
    exact hx (cs.simple r * g) hrg
  rw [cs.isLeftDescent_iff, cs.isLeftDescent_iff, h1, h2]
  omega

/-- Descending Bruhat chains in `cs.parabolicSystem J` preserve right-weak upper bounds
`a ≤_R z * x` when `cs.rootInversions a` is disjoint from `cs.posSubRoots (cs.parabolic J)`. -/
private lemma rightWeakLE_parabolic_mul_of_bruhatLE {J : Set B} {a x : W}
    (ha : cs.rootInversions a ∩ cs.posSubRoots (cs.parabolic J) = ∅)
    (hx : ∀ g ∈ cs.parabolic J, cs.length (g * x) = cs.length g + cs.length x) :
    ∀ (d : ℕ) {yH zH : cs.parabolic J},
      (cs.parabolicSystem J).length zH - (cs.parabolicSystem J).length yH = d →
      (cs.parabolicSystem J).BruhatLE yH zH →
      cs.RightWeakLE a (zH.1 * x) →
      cs.RightWeakLE a (yH.1 * x)
  | 0, yH, zH, hd, hyz, haz => by
      have hle := hyz.length_le
      have heq : yH = zH := by
        by_contra hne
        have hlt := hyz.length_lt_of_ne hne
        omega
      rwa [heq]
  | d + 1, yH, zH, hd, hyz, haz => by
      let csJ := cs.parabolicSystem J
      have hne : yH ≠ zH := by
        rintro rfl
        simp at hd
      obtain ⟨zH', hyz', hstep, hlen'⟩ := hyz.exists_bruhatStep_of_ne hne
      obtain ⟨tJ, htJ, hzH_eq, -⟩ := csJ.bruhatStep_iff.mp hstep
      let γJ : csJ.posGeometricRoots := csJ.reflectionOfPosRoot.symm ⟨tJ, htJ⟩
      have hγJ_coe : (csJ.reflectionOfPosRoot γJ).1 = tJ := by simp [γJ]
      have hzH'_eq : zH' = tJ * zH := by
        rw [hzH_eq, ← mul_assoc, htJ.mul_self, one_mul]
      have hγ_pos : cs.parabolicRootEmb J γJ.1 ∈ cs.posGeometricRoots :=
        (cs.parabolicRootEmb_mem_posGeometricRoots_iff J γJ.1).mpr γJ.2
      let γ : cs.posGeometricRoots := ⟨cs.parabolicRootEmb J γJ.1, hγ_pos⟩
      have ht_coe : (tJ : W) = (cs.reflectionOfPosRoot γ).1 := by
        rw [← hγJ_coe]
        exact parabolicSystem_reflectionOfPosRoot cs J γJ
      have hzH'_mul : zH'.1 * x = (cs.reflectionOfPosRoot γ).1 * (zH.1 * x) := by
        rw [hzH'_eq, Subgroup.coe_mul, ht_coe, mul_assoc]
      have hγ_sub : γ.1 ∈ cs.posSubRoots (cs.parabolic J) := by
        rw [← cs.parabolicRootEmb_image_posGeometricRoots J]
        exact ⟨γJ.1, γJ.2, rfl⟩
      have hγ_not_a : γ.1 ∉ cs.rootInversions a := fun hmem ↦ by
        have hmem_inter : γ.1 ∈ cs.rootInversions a ∩ cs.posSubRoots (cs.parabolic J) :=
          ⟨hmem, hγ_sub⟩
        rw [ha] at hmem_inter
        exact hmem_inter
      have hlen_zx : cs.length (zH'.1 * x) + 1 = cs.length (zH.1 * x) := by
        rw [hx zH'.1 zH'.2, hx zH.1 zH.2, ← cs.parabolicSystem_length J zH',
          ← cs.parabolicSystem_length J zH]
        omega
      have hcov_zx : cs.BruhatCovBy ((cs.reflectionOfPosRoot γ).1 * (zH.1 * x)) (zH.1 * x) := by
        rw [← hzH'_mul]
        refine cs.bruhatCovBy_iff_bruhatStep.mpr ⟨?_, hlen_zx⟩
        have hz_eq : zH.1 * x = (cs.reflectionOfPosRoot γ).1 * (zH'.1 * x) := by
          rw [hzH'_mul, ← mul_assoc, (cs.reflectionOfPosRoot γ).2.mul_self, one_mul]
        rw [hz_eq]
        exact cs.bruhatStep_mul_left (cs.reflectionOfPosRoot γ).2 (by rw [← hz_eq]; omega)
      have haz' : cs.RightWeakLE a (zH'.1 * x) := by
        rw [hzH'_mul]
        exact cs.rightWeakLE_reflectionOfPosRoot_mul_of_notMem_rootInversions haz hγ_not_a hcov_zx
      have hd' : csJ.length zH' - csJ.length yH = d := by
        have hle := hyz'.length_le
        dsimp only [csJ] at hlen' hle ⊢
        omega
      exact rightWeakLE_parabolic_mul_of_bruhatLE ha hx d hd' hyz' haz'

/-- Along an internal left-weak cover `u ⋖_L v = s_s * u` (`x <_L u` and `v <_L w_H * x`) on a
reduced dihedral-longest suffix interval `[x, w_H * x]_L` (`s ≠ t`, `M s t ≠ 0`), the least
carriers `p = min 𝒞_v(u⁻¹ α_s)` and `q_r = min 𝒞_{s_r * x}(x⁻¹ α_r)` (`r ∈ {s, t}`) exist and
satisfy `cs.length q_r < cs.length p`. -/
theorem braid_internal_leastCarrier_length_lt {s t : B} (hst : s ≠ t) (hM : M s t ≠ 0)
    {x u v : W}
    (hred : cs.length (cs.wordProd (CoxeterSystem.braidWord M s t) * x) =
      cs.length (cs.wordProd (CoxeterSystem.braidWord M s t)) + cs.length x)
    (hu_gt : cs.LeftWeakLE x u ∧ x ≠ u)
    (hv_lt : cs.LeftWeakLE v (cs.wordProd (CoxeterSystem.braidWord M s t) * x) ∧
      v ≠ cs.wordProd (CoxeterSystem.braidWord M s t) * x)
    (hv_eq : v = cs.simple s * u) (hcov : LeftWeakCovBy cs u v) :
    (∃ p, IsLeastCarrier cs v (cs.geometricRepresentation u⁻¹ (Finsupp.single s 1)) p) ∧
      (∀ r ∈ ({s, t} : Set B),
        ∃ q, IsLeastCarrier cs (cs.simple r * x)
          (cs.geometricRepresentation x⁻¹ (Finsupp.single r 1)) q) ∧
      ∀ p, IsLeastCarrier cs v (cs.geometricRepresentation u⁻¹ (Finsupp.single s 1)) p →
        ∀ r ∈ ({s, t} : Set B), ∀ q,
          IsLeastCarrier cs (cs.simple r * x)
            (cs.geometricRepresentation x⁻¹ (Finsupp.single r 1)) q →
            cs.length q < cs.length p := by
  set J : Set B := {s, t}
  set wH : W := cs.wordProd (CoxeterSystem.braidWord M s t)
  set β : B →₀ ℝ := cs.geometricRepresentation u⁻¹ (Finsupp.single s 1)
  let η : B → (B →₀ ℝ) := fun r ↦ cs.geometricRepresentation x⁻¹ (Finsupp.single r 1)
  have hx_min : x ∈ cs.minRightCosetReps (cs.parabolic J) :=
    (cs.length_wordProd_braidWord_mul_eq_add_iff hM x).mp hred
  have htfae_x := cs.mem_minRightCosetReps_parabolic_tfae J x
  have hx_noL : ∀ r ∈ J, ¬ cs.IsLeftDescent x r := (htfae_x.out 1 2).mp hx_min
  have hx_add : ∀ g ∈ cs.parabolic J, cs.length (g * x) = cs.length g + cs.length x :=
    (htfae_x.out 1 4).mp hx_min
  -- Step 1: Least carrier `p₀ = a⁻¹ * v` of `β` below `v`, and `q₀ r` of `η r` below `s_r * x`.
  have hnotL_u_s : ¬ cs.IsLeftDescent u s := by
    rw [cs.isLeftDescent_iff, ← hv_eq]
    have := hcov.length_add_one_eq
    omega
  obtain ⟨hβ_pos, htβ_eq⟩ := inv_apply_single_mem_posGeometricRoots_and_reflection cs hnotL_u_s
  have hvtβ : v * (cs.reflectionOfPosRoot ⟨β, hβ_pos⟩).1 = u := by
    calc v * (cs.reflectionOfPosRoot ⟨β, hβ_pos⟩).1
        = (cs.simple s * u) * (u⁻¹ * cs.simple s * u) := by rw [hv_eq, htβ_eq]
      _ = (cs.simple s * cs.simple s) * u := by group
      _ = u := by rw [cs.simple_mul_simple_self, one_mul]
  have hcov_v : cs.BruhatCovBy (v * (cs.reflectionOfPosRoot ⟨β, hβ_pos⟩).1) v := by
    rw [hvtβ]
    exact hcov.bruhatCovBy
  set a : W := cs.rightWeakInf v u
  have hp₀ : IsLeastCarrier cs v β (a⁻¹ * v) := by
    have h := isLeastCarrier_of_bruhatCovBy_mul_reflection ⟨β, hβ_pos⟩ hcov_v
    simpa [a, hvtβ] using h
  have hq_ex : ∀ r ∈ J, ∃ b_r : W,
      b_r = cs.rightWeakInf (cs.simple r * x) x ∧
      IsLeastCarrier cs (cs.simple r * x) (η r) (b_r⁻¹ * (cs.simple r * x)) := by
    intro r hr
    obtain ⟨hη_pos, htη_eq⟩ :=
      inv_apply_single_mem_posGeometricRoots_and_reflection cs (hx_noL r hr)
    have hcov_rx_L : LeftWeakCovBy cs x (cs.simple r * x) :=
      leftWeakCovBy_simple_mul_of_not_isLeftDescent (hx_noL r hr)
    have hrxtη : cs.simple r * x * (cs.reflectionOfPosRoot ⟨η r, hη_pos⟩).1 = x := by
      calc cs.simple r * x * (cs.reflectionOfPosRoot ⟨η r, hη_pos⟩).1
          = cs.simple r * x * (x⁻¹ * cs.simple r * x) := by rw [htη_eq]
        _ = (cs.simple r * cs.simple r) * x := by group
        _ = x := by rw [cs.simple_mul_simple_self, one_mul]
    have hcov_rx : cs.BruhatCovBy
        (cs.simple r * x * (cs.reflectionOfPosRoot ⟨η r, hη_pos⟩).1) (cs.simple r * x) := by
      rw [hrxtη]
      exact hcov_rx_L.bruhatCovBy
    refine ⟨cs.rightWeakInf (cs.simple r * x) x, rfl, ?_⟩
    have h := isLeastCarrier_of_bruhatCovBy_mul_reflection ⟨η r, hη_pos⟩ hcov_rx
    simpa [hrxtη] using h
  refine ⟨⟨a⁻¹ * v, hp₀⟩, fun r hr ↦ by obtain ⟨b_r, -, hq⟩ := hq_ex r hr; exact ⟨_, hq⟩, ?_⟩
  intro p hp r hr q hq
  obtain ⟨b_r, hb_r_eq, hq₀⟩ := hq_ex r hr
  have hp_eq : p = a⁻¹ * v := hp.unique hp₀
  have hq_eq : q = b_r⁻¹ * (cs.simple r * x) := hq.unique hq₀
  -- Step 2: Dihedral factors `u = uH * x`, `v = vH * x` in `cs.parabolic J`.
  set uH : W := u * x⁻¹
  set vH : W := v * x⁻¹
  have hu_mul : uH * x = u := inv_mul_cancel_right u x
  have hv_mul : vH * x = v := inv_mul_cancel_right v x
  have hvH_eq_suH : vH = cs.simple s * uH := by
    dsimp only [vH, uH]
    rw [hv_eq, mul_assoc]
  have huH_len_x : cs.length uH + cs.length x = cs.length u := cs.leftWeakLE_iff.mp hu_gt.1
  have hv_le_x : cs.LeftWeakLE x v := hu_gt.1.trans hcov.leftWeakLE
  have hvH_len_x : cs.length vH + cs.length x = cs.length v := cs.leftWeakLE_iff.mp hv_le_x
  have hvH_le_wH : cs.LeftWeakLE vH wH := by
    rw [cs.leftWeakLE_iff]
    have hwHx := cs.leftWeakLE_iff.mp hv_lt.1
    have hrew : wH * x * v⁻¹ = wH * vH⁻¹ := by
      dsimp only [vH]
      group
    rw [hrew, hred] at hwHx
    omega
  have huH_le_vH : cs.LeftWeakLE uH vH := by
    rw [cs.leftWeakLE_iff]
    have huv := cs.leftWeakLE_iff.mp hcov.leftWeakLE
    have hrew : vH * uH⁻¹ = v * u⁻¹ := by
      dsimp only [vH, uH]
      group
    rw [hrew]
    omega
  have hwH_mem : wH ∈ cs.parabolic J :=
    cs.wordProd_alternatingWord_mem_parabolic s t (M s t)
  have hvH_mem : vH ∈ cs.parabolic J :=
    mem_parabolic_of_bruhatLE hvH_le_wH.bruhatLE hwH_mem
  have huH_mem : uH ∈ cs.parabolic J :=
    mem_parabolic_of_bruhatLE huH_le_vH.bruhatLE hvH_mem
  have huH_ne_one : uH ≠ 1 := by
    intro h1
    apply hu_gt.2
    rw [← hu_mul, h1, one_mul]
  have hvH_ne_wH : vH ≠ wH := by
    intro hw
    apply hv_lt.2
    rw [← hv_mul, hw]
  have huH_len_pos : 0 < cs.length uH :=
    Nat.pos_of_ne_zero fun h0 ↦ huH_ne_one (cs.length_eq_zero_iff.mp h0)
  have hvH_len_eq : cs.length vH = cs.length uH + 1 := by
    have := hcov.length_add_one_eq
    omega
  have hvH_len_ge_two : 2 ≤ cs.length vH := by omega
  -- Step 3: Singleton left descents of `u` and `v` in `J`, so `a` has no left descent in `J`.
  have hvH_L_s : cs.IsLeftDescent vH s := by
    have hsu : cs.simple s * vH = uH := by
      rw [hvH_eq_suH, cs.simple_mul_simple_cancel_left]
    rw [cs.isLeftDescent_iff, hsu]
    omega
  have hvH_notL_t : ¬ cs.IsLeftDescent vH t := by
    intro htL
    have hwH_le_vH : cs.RightWeakLE wH vH :=
      cs.wordProd_alternatingWord_rightWeakLE_of_isLeftDescent_pair hst hvH_L_s htL
    have hlt : cs.length vH < cs.length wH := hvH_le_wH.length_lt_of_ne hvH_ne_wH
    have hle : cs.length wH ≤ cs.length vH := hwH_le_vH.length_le
    omega
  have hv_notL_t : ¬ cs.IsLeftDescent v t := by
    rw [← hv_mul, isLeftDescent_mul_iff_of_mem_parabolic cs hvH_mem hx_add (by simp [J])]
    exact hvH_notL_t
  have ha_noL : ∀ k ∈ J, ¬ cs.IsLeftDescent a k := by
    intro k hk hdesc
    have hsk_a : cs.RightWeakLE (cs.simple k) a :=
      cs.simple_rightWeakLE_iff_isLeftDescent.mpr hdesc
    have hsk_v : cs.IsLeftDescent v k :=
      cs.simple_rightWeakLE_iff_isLeftDescent.mp (hsk_a.trans (cs.rightWeakInf_le_left v u))
    have hsk_u : cs.IsLeftDescent u k :=
      cs.simple_rightWeakLE_iff_isLeftDescent.mp (hsk_a.trans (cs.rightWeakInf_le_right v u))
    rcases (by simpa [J] using hk : k = s ∨ k = t) with rfl | rfl
    · exact hnotL_u_s hsk_u
    · exact hv_notL_t hsk_v
  have ha_disj : cs.rootInversions a ∩ cs.posSubRoots (cs.parabolic J) = ∅ :=
    ((cs.mem_minRightCosetReps_parabolic_tfae J a).out 2 3).mp ha_noL
  -- Step 4: `1, s_r ≤_B vH` in `cs.parabolicSystem J`, hence `a ≤_R x` and `a ≤_R s_r * x`.
  let vHJ : cs.parabolic J := ⟨vH, hvH_mem⟩
  have hav : cs.RightWeakLE a (vHJ.1 * x) := by
    change cs.RightWeakLE a (vH * x)
    rw [hv_mul]
    exact cs.rightWeakInf_le_left v u
  have ha_le_x : cs.RightWeakLE a x := by
    have h1_le : (cs.parabolicSystem J).BruhatLE 1 vHJ :=
      (cs.parabolicSystem J).one_bruhatLE vHJ
    have h := rightWeakLE_parabolic_mul_of_bruhatLE cs ha_disj hx_add
      ((cs.parabolicSystem J).length vHJ - (cs.parabolicSystem J).length 1) rfl h1_le hav
    simpa using h
  have hr_le_vH : cs.BruhatLE (cs.simple r) vH := by
    obtain ⟨ω, hω_red, hωJ, hω_prod⟩ := cs.exists_isReduced_wordProd_eq_of_mem_parabolic hvH_mem
    have hω_len : 2 ≤ ω.length := by
      rw [← hω_red.eq, hω_prod]
      exact hvH_len_ge_two
    match ω, hω_len with
    | k₁ :: k₂ :: ω₀, _ =>
      have hne12 : k₁ ≠ k₂ := (List.isChain_cons_cons.mp hω_red.isChain_ne).1
      have hk₁ : k₁ = s ∨ k₁ = t := by simpa [J] using hωJ k₁ (by simp)
      have hk₂ : k₂ = s ∨ k₂ = t := by simpa [J] using hωJ k₂ (by simp)
      have hr_st : r = s ∨ r = t := by simpa [J] using hr
      have hr_mem : r ∈ k₁ :: k₂ :: ω₀ := by
        rcases hr_st with rfl | rfl <;> rcases hk₁ with rfl | rfl <;> rcases hk₂ with rfl | rfl
        · exact absurd rfl hne12
        · simp
        · simp
        · exact absurd rfl hne12
        · exact absurd rfl hne12
        · simp
        · simp
        · exact absurd rfl hne12
      have hsub : [r].Sublist (k₁ :: k₂ :: ω₀) := List.singleton_sublist.mpr hr_mem
      have hb := cs.bruhatLE_wordProd_of_sublist hω_red hsub
      simpa [hω_prod] using hb
  let rJ : cs.parabolic J := ⟨cs.simple r, cs.simple_mem_parabolic hr⟩
  have hrJ_le : (cs.parabolicSystem J).BruhatLE rJ vHJ :=
    (parabolicSystem_bruhatLE_iff cs J rJ vHJ).mpr hr_le_vH
  have ha_le_rx : cs.RightWeakLE a (cs.simple r * x) :=
    rightWeakLE_parabolic_mul_of_bruhatLE cs ha_disj hx_add
      ((cs.parabolicSystem J).length vHJ - (cs.parabolicSystem J).length rJ) rfl hrJ_le hav
  have ha_le_br : cs.RightWeakLE a b_r := by
    rw [hb_r_eq]
    exact cs.le_rightWeakInf ha_le_rx ha_le_x
  -- Step 5: Compare lengths `cs.length q < cs.length p`.
  have ha_len_v : cs.length a + cs.length p = cs.length v := by
    rw [hp_eq]
    exact cs.rightWeakLE_iff.mp (cs.rightWeakInf_le_left v u)
  have hbr_len_rx : cs.length b_r + cs.length q = cs.length (cs.simple r * x) := by
    rw [hq_eq, hb_r_eq]
    exact cs.rightWeakLE_iff.mp (cs.rightWeakInf_le_left (cs.simple r * x) x)
  have hrx_len : cs.length (cs.simple r * x) = cs.length x + 1 :=
    (cs.not_isLeftDescent_iff.mp (hx_noL r hr))
  have ha_le_br_len : cs.length a ≤ cs.length b_r := ha_le_br.length_le
  omega

end BraidLemma

/-! ### Root selection in Bruhat intervals -/

section RootSelection

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Right root inversions of a single simple reflection `cs.simple i`. -/
private lemma rightRootInversions_simple_eq (i : B) :
    cs.rightRootInversions (cs.simple i) = {Finsupp.single i 1} := by
  rw [cs.rightRootInversions_def, (cs.isReflection_simple i).inv]
  have h := cs.rootInversions_mul_simple_of_not_isRightDescent (cs.not_isRightDescent_one i)
  simpa [cs.rootInversions_one] using h

/-- Every suffix `ω.drop i` of a reduced word `ω` precedes `cs.wordProd ω` in left weak order. -/
private lemma leftWeakLE_wordProd_drop {ω : List B} (hω : cs.IsReduced ω) (i : ℕ) :
    cs.LeftWeakLE (cs.wordProd (ω.drop i)) (cs.wordProd ω) := by
  have htake : cs.IsReduced (ω.take i) := hω.take i
  have hdrop : cs.IsReduced (ω.drop i) := hω.drop i
  have happ : cs.wordProd (ω.take i) * cs.wordProd (ω.drop i) = cs.wordProd ω := by
    rw [← cs.wordProd_append, List.take_append_drop]
  have hmul : cs.wordProd ω * (cs.wordProd (ω.drop i))⁻¹ = cs.wordProd (ω.take i) := by
    rw [← happ, mul_inv_cancel_right]
  rw [cs.leftWeakLE_iff, hmul, htake.eq, hdrop.eq, hω.eq,
    ← List.length_append, List.take_append_drop]

/-- Monotonicity of `cs.wordProd (ω.drop ·)` along suffixes of a reduced word `ω`. -/
private lemma leftWeakLE_wordProd_drop_of_le {ω : List B} (hω : cs.IsReduced ω) {i k : ℕ}
    (hik : i ≤ k) :
    cs.LeftWeakLE (cs.wordProd (ω.drop k)) (cs.wordProd (ω.drop i)) := by
  have h := leftWeakLE_wordProd_drop cs (hω.drop i) (k - i)
  rwa [List.drop_drop, Nat.add_sub_of_le hik] at h

/-- Single-step suffix factorization and relative right root inversion along a reduced word. -/
private lemma rightRootInversions_wordProd_drop_step {ω : List B} (hω : cs.IsReduced ω)
    (j : Fin ω.length) :
    cs.wordProd (ω.drop j.1) = cs.simple ω[j.1] * cs.wordProd (ω.drop (j.1 + 1)) ∧
      LeftWeakCovBy cs (cs.wordProd (ω.drop (j.1 + 1))) (cs.wordProd (ω.drop j.1)) ∧
      cs.rightRootInversions (cs.wordProd (ω.drop j.1)) \
          cs.rightRootInversions (cs.wordProd (ω.drop (j.1 + 1))) =
        {cs.geometricRepresentation (cs.wordProd (ω.drop (j.1 + 1)))⁻¹
          (Finsupp.single ω[j.1] 1)} := by
  have hcons : ω.drop j.1 = ω[j.1] :: ω.drop (j.1 + 1) := List.drop_eq_getElem_cons j.2
  have hprod : cs.wordProd (ω.drop j.1) = cs.simple ω[j.1] * cs.wordProd (ω.drop (j.1 + 1)) := by
    rw [hcons, cs.wordProd_cons]
  have hlen_j : cs.length (cs.wordProd (ω.drop j.1)) = ω.length - j.1 := by
    rw [(hω.drop j.1).eq, List.length_drop]
  have hlen_succ : cs.length (cs.wordProd (ω.drop (j.1 + 1))) = ω.length - (j.1 + 1) := by
    rw [(hω.drop (j.1 + 1)).eq, List.length_drop]
  have hcov : LeftWeakCovBy cs (cs.wordProd (ω.drop (j.1 + 1))) (cs.wordProd (ω.drop j.1)) :=
    leftWeakCovBy_iff_exists_simple_mul.mpr ⟨ω[j.1], hprod, by omega⟩
  have hadd : cs.length (cs.simple ω[j.1] * cs.wordProd (ω.drop (j.1 + 1))) =
      cs.length (cs.simple ω[j.1]) + cs.length (cs.wordProd (ω.drop (j.1 + 1))) := by
    rw [← hprod, cs.length_simple]
    omega
  obtain ⟨hunion, hdisj⟩ := cs.rightRootInversions_mul_of_length_add hadd
  rw [rightRootInversions_simple_eq cs ω[j.1], Set.image_singleton] at hunion hdisj
  have hsdiff : cs.rightRootInversions (cs.wordProd (ω.drop j.1)) \
      cs.rightRootInversions (cs.wordProd (ω.drop (j.1 + 1))) =
        {cs.geometricRepresentation (cs.wordProd (ω.drop (j.1 + 1)))⁻¹
          (Finsupp.single ω[j.1] 1)} := by
    rw [hprod, hunion, Set.union_comm, Set.union_sdiff_right, hdisj.symm.sdiff_eq_left]
  exact ⟨hprod, hcov, hsdiff⟩

/-- Every right root inversion `β` of `cs.wordProd ω` enters at a unique suffix step `j` of a
reduced word `ω`. -/
private lemma existsUnique_drop_entry {ω : List B} {β : B →₀ ℝ} (hω : cs.IsReduced ω)
    (hβ : β ∈ cs.rightRootInversions (cs.wordProd ω)) :
    ∃! j : Fin ω.length,
      β ∈ cs.rightRootInversions (cs.wordProd (ω.drop j.1)) \
        cs.rightRootInversions (cs.wordProd (ω.drop (j.1 + 1))) := by
  have hex : ∃ j : Fin ω.length,
      β ∈ cs.rightRootInversions (cs.wordProd (ω.drop j.1)) \
        cs.rightRootInversions (cs.wordProd (ω.drop (j.1 + 1))) := by
    by_contra hnone
    push Not at hnone
    have hall : ∀ k ≤ ω.length, β ∈ cs.rightRootInversions (cs.wordProd (ω.drop k)) := by
      intro k
      induction k with
      | zero => intro _; simpa using hβ
      | succ k ih =>
        intro hk
        have hprev := ih (Nat.le_of_succ_le hk)
        by_contra hnot
        exact hnone ⟨k, hk⟩ ⟨hprev, hnot⟩
    have hlast := hall ω.length le_rfl
    simp [cs.rightRootInversions_one] at hlast
  obtain ⟨j₀, hj₀⟩ := hex
  refine ⟨j₀, hj₀, fun j₁ hj₁ ↦ ?_⟩
  rcases lt_trichotomy j₁.1 j₀.1 with hlt | heq | hgt
  · exfalso
    have hsub := cs.leftWeakLE_iff_rightRootInversions_subset.mp
      (leftWeakLE_wordProd_drop_of_le cs hω (Nat.succ_le_of_lt hlt))
    exact hj₁.2 (hsub hj₀.1)
  · exact Fin.ext heq
  · exfalso
    have hsub := cs.leftWeakLE_iff_rightRootInversions_subset.mp
      (leftWeakLE_wordProd_drop_of_le cs hω (Nat.succ_le_of_lt hgt))
    exact hj₀.2 (hsub hj₁.1)

/-- Reflection cover and least-carrier existence at the unique entry index of `β` in `ω`. -/
private lemma drop_entry_spec {ω : List B} {β : B →₀ ℝ} (hω : cs.IsReduced ω) {j : Fin ω.length}
    (hj : β ∈ cs.rightRootInversions (cs.wordProd (ω.drop j.1)) \
      cs.rightRootInversions (cs.wordProd (ω.drop (j.1 + 1)))) :
    β = cs.geometricRepresentation (cs.wordProd (ω.drop (j.1 + 1)))⁻¹
        (Finsupp.single ω[j.1] 1) ∧
      (∃ hβ : β ∈ cs.posGeometricRoots,
        cs.wordProd (ω.drop j.1) * (cs.reflectionOfPosRoot ⟨β, hβ⟩).1 =
          cs.wordProd (ω.drop (j.1 + 1)) ∧
        LeftWeakCovBy cs (cs.wordProd (ω.drop j.1) * (cs.reflectionOfPosRoot ⟨β, hβ⟩).1)
          (cs.wordProd (ω.drop j.1))) ∧
      ∃ p, IsLeastCarrier cs (cs.wordProd (ω.drop j.1)) β p := by
  obtain ⟨hprod, hcov, hsdiff⟩ := rightRootInversions_wordProd_drop_step cs hω j
  have hβ_eq : β = cs.geometricRepresentation (cs.wordProd (ω.drop (j.1 + 1)))⁻¹
      (Finsupp.single ω[j.1] 1) := by
    rw [hsdiff, Set.mem_singleton_iff] at hj
    exact hj
  have hβ_pos : β ∈ cs.posGeometricRoots :=
    cs.rightRootInversions_subset_posGeometricRoots _ hj.1
  have ht_eq : (cs.reflectionOfPosRoot ⟨β, hβ_pos⟩).1 =
      (cs.wordProd (ω.drop (j.1 + 1)))⁻¹ * cs.simple ω[j.1] * cs.wordProd (ω.drop (j.1 + 1)) := by
    have h := cs.reflectionOfPosRoot_coe_of_eq (β := ⟨β, hβ_pos⟩)
      (u := (cs.wordProd (ω.drop (j.1 + 1)))⁻¹) (i := ω[j.1]) hβ_eq.symm
    simpa [inv_inv] using h
  have hmul_refl : cs.wordProd (ω.drop j.1) * (cs.reflectionOfPosRoot ⟨β, hβ_pos⟩).1 =
      cs.wordProd (ω.drop (j.1 + 1)) := by
    calc cs.wordProd (ω.drop j.1) * (cs.reflectionOfPosRoot ⟨β, hβ_pos⟩).1
        = (cs.simple ω[j.1] * cs.wordProd (ω.drop (j.1 + 1))) *
            ((cs.wordProd (ω.drop (j.1 + 1)))⁻¹ * cs.simple ω[j.1] *
              cs.wordProd (ω.drop (j.1 + 1))) := by rw [hprod, ht_eq]
      _ = (cs.simple ω[j.1] * cs.simple ω[j.1]) * cs.wordProd (ω.drop (j.1 + 1)) := by group
      _ = cs.wordProd (ω.drop (j.1 + 1)) := by rw [cs.simple_mul_simple_self, one_mul]
  have hcov_refl : LeftWeakCovBy cs
      (cs.wordProd (ω.drop j.1) * (cs.reflectionOfPosRoot ⟨β, hβ_pos⟩).1)
      (cs.wordProd (ω.drop j.1)) := by
    rwa [hmul_refl]
  have hp_least : IsLeastCarrier cs (cs.wordProd (ω.drop j.1)) β
      ((cs.rightWeakInf (cs.wordProd (ω.drop j.1))
        (cs.wordProd (ω.drop j.1) * (cs.reflectionOfPosRoot ⟨β, hβ_pos⟩).1))⁻¹ *
        cs.wordProd (ω.drop j.1)) :=
    isLeastCarrier_of_bruhatCovBy_mul_reflection ⟨β, hβ_pos⟩ hcov_refl.bruhatCovBy
  exact ⟨hβ_eq, ⟨hβ_pos, hmul_refl, hcov_refl⟩, ⟨_, hp_least⟩⟩

/-- The least carrier `P_w(ω) = min 𝒞_{w_j}(β)` associated to a reduced expression `ω` and a right
root inversion `β` of `cs.wordProd ω`, where `j` is the unique suffix entry index of `β`. -/
private noncomputable def wordLeastCarrier {ω : List B} {β : B →₀ ℝ}
    (hω : cs.IsReduced ω) (hβ : β ∈ cs.rightRootInversions (cs.wordProd ω)) : W :=
  (drop_entry_spec cs hω (existsUnique_drop_entry cs hω hβ).choose_spec.1).2.2.choose

/-- `wordLeastCarrier` is the least carrier of `β` below `cs.wordProd (ω.drop j.1)` at the entry
index `j` of `β`. -/
private lemma isLeastCarrier_wordLeastCarrier_of_entry {ω : List B} {β : B →₀ ℝ}
    (hω : cs.IsReduced ω) (hβ : β ∈ cs.rightRootInversions (cs.wordProd ω))
    {j : Fin ω.length}
    (hj : β ∈ cs.rightRootInversions (cs.wordProd (ω.drop j.1)) \
      cs.rightRootInversions (cs.wordProd (ω.drop (j.1 + 1)))) :
    IsLeastCarrier cs (cs.wordProd (ω.drop j.1)) β (wordLeastCarrier cs hω hβ) := by
  have hjeq : j = (existsUnique_drop_entry cs hω hβ).choose :=
    (existsUnique_drop_entry cs hω hβ).unique hj (existsUnique_drop_entry cs hω hβ).choose_spec.1
  subst hjeq
  exact (drop_entry_spec cs hω (existsUnique_drop_entry cs hω hβ).choose_spec.1).2.2.choose_spec

/-- Uniqueness characterization of `wordLeastCarrier` at any entry index `j`. -/
private lemma wordLeastCarrier_eq_of_entry {ω : List B} {β : B →₀ ℝ}
    (hω : cs.IsReduced ω) (hβ : β ∈ cs.rightRootInversions (cs.wordProd ω))
    {j : Fin ω.length}
    (hj : β ∈ cs.rightRootInversions (cs.wordProd (ω.drop j.1)) \
      cs.rightRootInversions (cs.wordProd (ω.drop (j.1 + 1))))
    {p : W} (hp : IsLeastCarrier cs (cs.wordProd (ω.drop j.1)) β p) :
    wordLeastCarrier cs hω hβ = p :=
  (isLeastCarrier_wordLeastCarrier_of_entry cs hω hβ hj).unique hp

/-- Terminal suffix and entry root of a reduced word `pre ++ braidWord M a b ++ suf` (`M a b ≠ 0`)
at the last position `pre.length + M a b - 1` of the braid block. -/
private lemma braidBlock_last_entry {pre suf : List B} {a b : B} (hM : M a b ≠ 0)
    (hω : cs.IsReduced (pre ++ CoxeterSystem.braidWord M a b ++ suf)) :
    let ω := pre ++ CoxeterSystem.braidWord M a b ++ suf
    let idx : Fin ω.length := ⟨pre.length + (M a b - 1), by
      have hbw : (CoxeterSystem.braidWord M a b).length = M a b :=
        CoxeterSystem.length_alternatingWord a b (M a b)
      rw [List.length_append, List.length_append, hbw]
      have hsub : M a b - 1 < M a b := Nat.sub_lt (Nat.pos_of_ne_zero hM) zero_lt_one
      omega⟩
    cs.wordProd (ω.drop idx.1) = cs.simple b * cs.wordProd suf ∧
      cs.rightRootInversions (cs.wordProd (ω.drop idx.1)) \
          cs.rightRootInversions (cs.wordProd (ω.drop (idx.1 + 1))) =
        {cs.geometricRepresentation (cs.wordProd suf)⁻¹ (Finsupp.single b 1)} := by
  intro ω idx
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hM
  have hbw_drop : (CoxeterSystem.braidWord M a b).drop (M a b - 1) = [b] := by
    change (CoxeterSystem.alternatingWord a b (M a b)).drop (M a b - 1) = [b]
    rw [hn, Nat.succ_sub_one, CoxeterSystem.alternatingWord_succ, List.concat_eq_append]
    have hlen : (CoxeterSystem.alternatingWord b a n).length = n :=
      CoxeterSystem.length_alternatingWord b a n
    conv_lhs => arg 1; rw [← hlen]
    exact List.drop_left
  have hbw_len : (CoxeterSystem.braidWord M a b).length = M a b :=
    CoxeterSystem.length_alternatingWord a b (M a b)
  have hdrop_idx : ω.drop idx.1 = b :: suf := by
    dsimp only [ω, idx]
    rw [List.append_assoc, List.drop_append]
    have h1 : pre.length ≤ pre.length + (M a b - 1) := Nat.le_add_right _ _
    have h2 : pre.length + (M a b - 1) - pre.length = M a b - 1 := Nat.add_sub_cancel_left _ _
    rw [List.drop_of_length_le h1, List.nil_append, h2, List.drop_append]
    have h3 : M a b - 1 - (CoxeterSystem.braidWord M a b).length = 0 := by rw [hbw_len]; omega
    rw [h3, List.drop_zero, hbw_drop, List.singleton_append]
  have hdrop_succ : ω.drop (idx.1 + 1) = suf := by
    dsimp only [ω, idx]
    have hsum : pre.length + (M a b - 1) + 1 = (pre ++ CoxeterSystem.braidWord M a b).length := by
      rw [List.length_append, hbw_len]
      omega
    rw [hsum, List.drop_left]
  obtain ⟨-, -, hsdiff⟩ := rightRootInversions_wordProd_drop_step cs hω idx
  have hget : ω[idx.1] = b := by
    have hcons := List.drop_eq_getElem_cons idx.2
    rw [hdrop_idx] at hcons
    exact (List.cons.inj hcons).1.symm
  refine ⟨?_, ?_⟩
  · rw [hdrop_idx, cs.wordProd_cons]
  · rw [hsdiff, hdrop_succ, hget]

/-- Initial suffix and entry root of a reduced word `pre ++ braidWord M a b ++ suf` (`M a b ≠ 0`)
at the first position `pre.length` of the braid block. -/
private lemma braidBlock_first_entry {pre suf : List B} {a b : B} (hM : M a b ≠ 0)
    (hω : cs.IsReduced (pre ++ CoxeterSystem.braidWord M a b ++ suf)) :
    let ω := pre ++ CoxeterSystem.braidWord M a b ++ suf
    let idx : Fin ω.length := ⟨pre.length, by
      have hbw : (CoxeterSystem.braidWord M a b).length = M a b :=
        CoxeterSystem.length_alternatingWord a b (M a b)
      rw [List.length_append, List.length_append, hbw]
      have hpos := Nat.pos_of_ne_zero hM
      omega⟩
    cs.wordProd (ω.drop idx.1) =
        cs.wordProd (CoxeterSystem.braidWord M a b) * cs.wordProd suf ∧
      cs.rightRootInversions (cs.wordProd (ω.drop idx.1)) \
          cs.rightRootInversions (cs.wordProd (ω.drop (idx.1 + 1))) =
        {cs.geometricRepresentation (cs.wordProd suf)⁻¹ (Finsupp.single a 1)} := by
  intro ω idx
  have hbw_len : (CoxeterSystem.braidWord M a b).length = M a b :=
    CoxeterSystem.length_alternatingWord a b (M a b)
  have hbw_pos : 0 < (CoxeterSystem.braidWord M a b).length := by
    rw [hbw_len]; exact Nat.pos_of_ne_zero hM
  have hdrop_idx : ω.drop idx.1 = CoxeterSystem.braidWord M a b ++ suf := by
    dsimp only [ω, idx]
    rw [List.append_assoc, List.drop_left]
  have hdrop_succ : ω.drop (idx.1 + 1) = (CoxeterSystem.braidWord M a b).drop 1 ++ suf := by
    dsimp only [ω, idx]
    rw [List.append_assoc, List.drop_append]
    have h1 : pre.length ≤ pre.length + 1 := Nat.le_add_right _ _
    have h2 : pre.length + 1 - pre.length = 1 := Nat.add_sub_cancel_left _ _
    rw [List.drop_of_length_le h1, List.nil_append, h2,
      List.drop_append_of_le_length (Nat.succ_le_of_lt hbw_pos)]
  set i₀ := (CoxeterSystem.braidWord M a b)[0]'hbw_pos
  have hget : ω[idx.1] = i₀ := by
    have hcons := List.drop_eq_getElem_cons idx.2
    have hbw_cons := List.drop_eq_getElem_cons hbw_pos
    rw [List.drop_zero] at hbw_cons
    rw [hdrop_idx, hbw_cons, List.cons_append] at hcons
    exact (List.cons.inj hcons).1.symm
  have hprod_drop1 : cs.wordProd ((CoxeterSystem.braidWord M a b).drop 1) =
      cs.simple i₀ * cs.wordProd (CoxeterSystem.braidWord M a b) := by
    have hbw_cons := List.drop_eq_getElem_cons hbw_pos
    rw [List.drop_zero] at hbw_cons
    have h1 : cs.wordProd (CoxeterSystem.braidWord M a b) =
        cs.simple i₀ * cs.wordProd ((CoxeterSystem.braidWord M a b).drop 1) := by
      conv_lhs => rw [hbw_cons, cs.wordProd_cons]
    rw [h1, cs.simple_mul_simple_cancel_left]
  have hlast_ba : (CoxeterSystem.braidWord M b a)[M a b - 1]'(by
      rw [CoxeterSystem.length_alternatingWord, M.symmetric b a]
      exact Nat.sub_lt (Nat.pos_of_ne_zero hM) zero_lt_one) = a := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hM
    have hMba : M b a = n + 1 := by rw [M.symmetric b a, hn]
    change (CoxeterSystem.alternatingWord b a (M b a))[M a b - 1]'(by
      rw [CoxeterSystem.length_alternatingWord, hMba, hn]; omega) = a
    rw [CoxeterSystem.getElem_alternatingWord b a (M b a) (M a b - 1)
      (by rw [hMba, hn]; omega)]
    have hsum : M b a + (M a b - 1) = 2 * n + 1 := by omega
    have hodd : ¬ Even (M b a + (M a b - 1)) := by
      rw [hsum]
      rintro ⟨k, hk⟩
      omega
    exact ite_eq_right_iff.mpr fun he ↦ absurd he hodd
  obtain ⟨-, -, hsdiff⟩ := rightRootInversions_wordProd_drop_step cs hω idx
  refine ⟨?_, ?_⟩
  · rw [hdrop_idx, cs.wordProd_append]
  · rw [hsdiff, hdrop_succ, cs.wordProd_append, hprod_drop1, hget, mul_inv_rev, map_mul,
      mul_apply_eq_comp, cs.geometricRepresentation_inv_simple_mul_wordProd_braidWord_single hM,
      hlast_ba]

/-- The candidate set `mathscrP` of suffix-root pairs `(c, β)` below `w` avoiding `I_R(y)` with
`c * t_β ⋖_L c`. -/
private def rootSelectPairs (y w : W) : Set (W × (B →₀ ℝ)) :=
  {p | cs.LeftWeakLE p.1 w ∧ p.2 ∈ cs.posGeometricRoots \ cs.rightRootInversions y ∧
    ∃ hβ : p.2 ∈ cs.posGeometricRoots,
      LeftWeakCovBy cs (p.1 * (cs.reflectionOfPosRoot ⟨p.2, hβ⟩).1) p.1}

/-- Canceling a common left-weak suffix `d` on the right preserves `cs.BruhatLE`. -/
private lemma bruhatLE_mul_inv_of_leftWeakLE :
    ∀ (n : ℕ) {y w d : W},
      cs.length d = n →
      cs.BruhatLE y w →
      cs.LeftWeakLE d y →
      cs.LeftWeakLE d w →
      cs.BruhatLE (y * d⁻¹) (w * d⁻¹)
  | 0, y, w, d, hd0, hyw, _, _ => by
      rw [cs.length_eq_zero_iff.mp hd0, inv_one, mul_one, mul_one]
      exact hyw
  | n + 1, y, w, d, hdn, hyw, hdy, hdw => by
      have hd_ne : d ≠ 1 := fun h1 ↦ by rw [h1, cs.length_one] at hdn; omega
      obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hd_ne
      set d₁ := d * cs.simple i
      have hd₁_len : cs.length d₁ = n := by
        have := cs.isRightDescent_iff.mp hi
        dsimp only [d₁] at *; omega
      have hsi_d : cs.LeftWeakLE (cs.simple i) d :=
        cs.simple_leftWeakLE_iff_isRightDescent.mpr hi
      have hy_i : cs.IsRightDescent y i :=
        cs.simple_leftWeakLE_iff_isRightDescent.mp (hsi_d.trans hdy)
      have hw_i : cs.IsRightDescent w i :=
        cs.simple_leftWeakLE_iff_isRightDescent.mp (hsi_d.trans hdw)
      have hyw_i : cs.BruhatLE (y * cs.simple i) (w * cs.simple i) := by
        have hL : cs.IsLeftDescent y⁻¹ i := cs.isLeftDescent_inv_iff.mpr hy_i
        have hinv := (hyw.inv.simple_mul_simple_mul_of_isLeftDescent hL).inv
        have h1 : (cs.simple i * y⁻¹)⁻¹ = y * cs.simple i := by
          rw [mul_inv_rev, inv_inv, (cs.isReflection_simple i).inv]
        have h2 : (cs.simple i * w⁻¹)⁻¹ = w * cs.simple i := by
          rw [mul_inv_rev, inv_inv, (cs.isReflection_simple i).inv]
        rwa [h1, h2] at hinv
      have hd₁_inv_mul : ∀ g : W, g * cs.simple i * d₁⁻¹ = g * d⁻¹ := fun g ↦ by
        dsimp only [d₁]
        rw [mul_inv_rev, (cs.isReflection_simple i).inv, ← mul_assoc, mul_assoc g,
          cs.simple_mul_simple_self, mul_one]
      have hd₁_y : cs.LeftWeakLE d₁ (y * cs.simple i) := by
        rw [cs.leftWeakLE_iff, hd₁_inv_mul]
        have h1 := cs.leftWeakLE_iff.mp hdy
        have h2 := cs.isRightDescent_iff.mp hy_i
        omega
      have hd₁_w : cs.LeftWeakLE d₁ (w * cs.simple i) := by
        rw [cs.leftWeakLE_iff, hd₁_inv_mul]
        have h1 := cs.leftWeakLE_iff.mp hdw
        have h2 := cs.isRightDescent_iff.mp hw_i
        omega
      have ih := bruhatLE_mul_inv_of_leftWeakLE n hd₁_len hyw_i hd₁_y hd₁_w
      rwa [hd₁_inv_mul, hd₁_inv_mul] at ih

/-- Braid-move invariance of `wordLeastCarrier` for a minimal-length pair `(c, β)` in
`rootSelectPairs cs y w`. -/
private lemma wordLeastCarrier_eq_of_isBraidMove {y w c : W} {β : B →₀ ℝ}
    (hmin : ∀ p ∈ rootSelectPairs cs y w, cs.length c ≤ cs.length p.1)
    (hβ_not_y : β ∉ cs.rightRootInversions y)
    {ω₁ ω₂ : List B} (hmv : CoxeterSystem.IsBraidMove M ω₁ ω₂)
    (hω₁ : cs.IsReduced ω₁) (hprod₁ : cs.wordProd ω₁ = w)
    (hβ₁ : β ∈ cs.rightRootInversions (cs.wordProd ω₁))
    (hP₁ : wordLeastCarrier cs hω₁ hβ₁ = c) :
    wordLeastCarrier cs
      (((CoxeterSystem.BraidEquivalent.of_isBraidMove hmv).isReduced_iff cs).mp hω₁)
      (hmv.wordProd_eq cs ▸ hβ₁) = c := by
  have hω₂ : cs.IsReduced ω₂ :=
    ((CoxeterSystem.BraidEquivalent.of_isBraidMove hmv).isReduced_iff cs).mp hω₁
  have hprod₂ : cs.wordProd ω₂ = w := (hmv.wordProd_eq cs).symm.trans hprod₁
  have hβ₂ : β ∈ cs.rightRootInversions (cs.wordProd ω₂) := hmv.wordProd_eq cs ▸ hβ₁
  cases hmv with
  | mk pre suf i j =>
    by_cases hij : i = j
    · subst hij
      exact hP₁
    by_cases hM : M i j = 0
    · have hMji : M j i = 0 := M.symmetric j i ▸ hM
      have hbw1 : CoxeterSystem.braidWord M i j = [] := by
        simp [CoxeterSystem.braidWord, hM, CoxeterSystem.alternatingWord]
      have hbw2 : CoxeterSystem.braidWord M j i = [] := by
        simp [CoxeterSystem.braidWord, hMji, CoxeterSystem.alternatingWord]
      have heq_words :
          pre ++ CoxeterSystem.braidWord M j i ++ suf =
            pre ++ CoxeterSystem.braidWord M i j ++ suf := by
        rw [hbw1, hbw2]
      have hω₁' : cs.IsReduced (pre ++ CoxeterSystem.braidWord M j i ++ suf) :=
        heq_words ▸ hω₁
      have hβ₁' : β ∈ cs.rightRootInversions
          (cs.wordProd (pre ++ CoxeterSystem.braidWord M j i ++ suf)) :=
        heq_words ▸ hβ₁
      have hP₁' : wordLeastCarrier cs hω₁' hβ₁' = c := by
        revert hω₁' hβ₁'
        rw [heq_words]
        intro _ _
        exact hP₁
      exact hP₁'
    -- Non-degenerate braid move: `i ≠ j` and `M i j ≥ 2`.
    have hMji : M j i ≠ 0 := M.symmetric j i ▸ hM
    have hM_ne_one : M i j ≠ 1 := M.off_diagonal i j hij
    set m := M i j
    have hm_ge_two : 2 ≤ m := by omega
    have hbw1_len : (CoxeterSystem.braidWord M i j).length = m :=
      CoxeterSystem.length_alternatingWord i j m
    have hbw2_len : (CoxeterSystem.braidWord M j i).length = m := by
      rw [CoxeterSystem.length_alternatingWord, M.symmetric j i]
    set ω₁' := pre ++ CoxeterSystem.braidWord M i j ++ suf
    set ω₂' := pre ++ CoxeterSystem.braidWord M j i ++ suf
    set k := pre.length
    set l := k + m
    set x := cs.wordProd suf
    set wH := cs.wordProd (CoxeterSystem.braidWord M i j)
    have hwH_comm : cs.wordProd (CoxeterSystem.braidWord M j i) = wH :=
      cs.wordProd_braidWord_eq j i
    have hlen_eq : ω₁'.length = ω₂'.length := by
      simp [ω₁', ω₂', hbw1_len, hbw2_len]
    -- `wH * x` is reduced, so `x ∈ cs.minRightCosetReps (cs.parabolic {i, j})`.
    have hdrop1_k : ω₁'.drop k = CoxeterSystem.braidWord M i j ++ suf := by
      dsimp only [ω₁', k]; rw [List.append_assoc, List.drop_left]
    have hdrop1_l : ω₁'.drop l = suf := by
      dsimp only [ω₁', l, k]
      have hl_len : pre.length + m = (pre ++ CoxeterSystem.braidWord M i j).length := by
        rw [List.length_append, hbw1_len]
      rw [hl_len, List.drop_left]
    have hred_wHx : cs.length (wH * x) = cs.length wH + cs.length x := by
      have hk_red : cs.IsReduced (CoxeterSystem.braidWord M i j ++ suf) :=
        hdrop1_k ▸ hω₁.drop k
      have hl_red : cs.IsReduced suf := hdrop1_l ▸ hω₁.drop l
      have hbw_red := cs.isReduced_braidWord i j
      rw [← cs.wordProd_append, hk_red.eq, List.length_append, ← hbw_red.eq,
        ← hl_red.eq]
    have hx_min : x ∈ cs.minRightCosetReps (cs.parabolic {i, j}) :=
      (cs.length_wordProd_braidWord_mul_eq_add_iff hM x).mp hred_wHx
    -- Suffix-product agreement outside the interior of the braid block.
    have hdrop_le_k : ∀ n ≤ k, cs.wordProd (ω₂'.drop n) = cs.wordProd (ω₁'.drop n) := by
      intro n hn
      dsimp only [ω₁', ω₂']
      rw [List.append_assoc, List.append_assoc, List.drop_append_of_le_length hn,
        List.drop_append_of_le_length hn, cs.wordProd_append, cs.wordProd_append,
        cs.wordProd_append, cs.wordProd_append, hwH_comm]
    have hdrop_ge_l : ∀ n, l ≤ n → ω₂'.drop n = ω₁'.drop n := by
      intro n hn
      dsimp only [ω₁', ω₂', l, k, m] at hn ⊢
      have hbw_len2 : (pre ++ CoxeterSystem.braidWord M j i).length = pre.length + m := by
        rw [List.length_append, hbw2_len]
      have hbw_len1 : (pre ++ CoxeterSystem.braidWord M i j).length = pre.length + m := by
        rw [List.length_append, hbw1_len]
      have hn2 : (pre ++ CoxeterSystem.braidWord M j i).length ≤ n := by omega
      have hn1 : (pre ++ CoxeterSystem.braidWord M i j).length ≤ n := by omega
      have h1 : (pre ++ CoxeterSystem.braidWord M j i ++ suf).drop n =
          suf.drop (n - (pre.length + m)) := by
        rw [List.drop_append, List.drop_of_length_le hn2, List.nil_append, hbw_len2]
      have h2 : (pre ++ CoxeterSystem.braidWord M i j ++ suf).drop n =
          suf.drop (n - (pre.length + m)) := by
        rw [List.drop_append, List.drop_of_length_le hn1, List.nil_append, hbw_len1]
      exact h1.trans h2.symm
    -- Unique entry index `j₁` of `β` in `ω₁'`.
    let j₁ : Fin ω₁'.length := (existsUnique_drop_entry cs hω₁ hβ₁).choose
    have hj₁ : β ∈ cs.rightRootInversions (cs.wordProd (ω₁'.drop j₁.1)) \
        cs.rightRootInversions (cs.wordProd (ω₁'.drop (j₁.1 + 1))) :=
      (existsUnique_drop_entry cs hω₁ hβ₁).choose_spec.1
    have hc_least : IsLeastCarrier cs (cs.wordProd (ω₁'.drop j₁.1)) β c := by
      rw [← hP₁]
      exact isLeastCarrier_wordLeastCarrier_of_entry cs hω₁ hβ₁ hj₁
    -- Split into the three position cases relative to `[k, l)`.
    by_cases hout : j₁.1 < k ∨ l ≤ j₁.1
    · -- Case 1: `j₁ < k` or `l ≤ j₁` (suffix step unchanged).
      let j₂ : Fin ω₂'.length := ⟨j₁.1, hlen_eq ▸ j₁.2⟩
      have heq_curr : cs.wordProd (ω₂'.drop j₂.1) = cs.wordProd (ω₁'.drop j₁.1) := by
        rcases hout with hlt | hge
        · exact hdrop_le_k j₁.1 hlt.le
        · rw [hdrop_ge_l j₁.1 hge]
      have heq_next : cs.wordProd (ω₂'.drop (j₂.1 + 1)) = cs.wordProd (ω₁'.drop (j₁.1 + 1)) := by
        rcases hout with hlt | hge
        · exact hdrop_le_k (j₁.1 + 1) (Nat.succ_le_of_lt hlt)
        · rw [hdrop_ge_l (j₁.1 + 1) (Nat.le_succ_of_le hge)]
      have hj₂ : β ∈ cs.rightRootInversions (cs.wordProd (ω₂'.drop j₂.1)) \
          cs.rightRootInversions (cs.wordProd (ω₂'.drop (j₂.1 + 1))) := by
        rwa [heq_curr, heq_next]
      refine wordLeastCarrier_eq_of_entry cs hω₂ hβ₂ hj₂ ?_
      rwa [heq_curr]
    push Not at hout
    obtain ⟨hk_le, hlt_l⟩ := hout
    by_cases hend : j₁.1 = k ∨ j₁.1 = l - 1
    · -- Case 2: `j₁ = k` or `j₁ = l - 1` (boundary root of the braid block).
      rcases hend with hj_eq_k | hj_eq_last
      · -- Subcase 2a: `j₁ = k` in `ω₁'` corresponds to `l - 1` in `ω₂'`.
        obtain ⟨hprod1_k, hsdiff1_k⟩ := braidBlock_first_entry cs hM hω₁
        have hj₁_val : j₁.1 = pre.length := hj_eq_k
        have hβ_eq_xi : β = cs.geometricRepresentation x⁻¹ (Finsupp.single i 1) := by
          have hm : β ∈ cs.rightRootInversions (cs.wordProd (ω₁'.drop pre.length)) \
              cs.rightRootInversions (cs.wordProd (ω₁'.drop (pre.length + 1))) :=
            hj₁_val ▸ hj₁
          rw [hsdiff1_k, Set.mem_singleton_iff] at hm
          exact hm
        have hc_z : IsLeastCarrier cs (wH * x) β c := by
          have hc' : IsLeastCarrier cs (cs.wordProd (ω₁'.drop pre.length)) β c :=
            hj₁_val ▸ hc_least
          rwa [hprod1_k] at hc'
        obtain ⟨hprod2_last, hsdiff2_last⟩ := braidBlock_last_entry cs hMji hω₂
        let idx₂ : Fin ω₂'.length := ⟨pre.length + (M j i - 1), by
          simp only [ω₂', List.length_append, hbw2_len]
          have : M j i = m := M.symmetric j i
          omega⟩
        have hj₂_entry : β ∈ cs.rightRootInversions (cs.wordProd (ω₂'.drop idx₂.1)) \
            cs.rightRootInversions (cs.wordProd (ω₂'.drop (idx₂.1 + 1))) := by
          change β ∈ cs.rightRootInversions
              (cs.wordProd (ω₂'.drop (pre.length + (M j i - 1)))) \
            cs.rightRootInversions
              (cs.wordProd (ω₂'.drop (pre.length + (M j i - 1) + 1)))
          rw [hsdiff2_last, Set.mem_singleton_iff]
          exact hβ_eq_xi
        have hb_le_z : cs.LeftWeakLE (cs.wordProd (ω₂'.drop idx₂.1)) (wH * x) := by
          have hdrop2_k : cs.wordProd (ω₂'.drop pre.length) = wH * x := by
            dsimp only [ω₂']
            rw [List.append_assoc, List.drop_left, cs.wordProd_append, hwH_comm]
          rw [← hdrop2_k]
          exact leftWeakLE_wordProd_drop_of_le cs hω₂ (Nat.le_add_right _ _)
        have hb_mem : cs.wordProd (ω₂'.drop idx₂.1) ∈ carriers cs (wH * x) β :=
          mem_carriers.mpr ⟨hb_le_z, hj₂_entry.1⟩
        exact wordLeastCarrier_eq_of_entry cs hω₂ hβ₂ hj₂_entry
          (isLeastCarrier_of_mem_carriers hc_z hb_mem)
      · -- Subcase 2b: `j₁ = l - 1` in `ω₁'` corresponds to `k` in `ω₂'`.
        obtain ⟨hprod1_last, hsdiff1_last⟩ := braidBlock_last_entry cs hM hω₁
        have hj₁_val : j₁.1 = pre.length + (M i j - 1) := by
          dsimp only [l, k, m] at hj_eq_last
          omega
        have hβ_eq_xj : β = cs.geometricRepresentation x⁻¹ (Finsupp.single j 1) := by
          have hm : β ∈ cs.rightRootInversions
              (cs.wordProd (ω₁'.drop (pre.length + (M i j - 1)))) \
            cs.rightRootInversions
              (cs.wordProd (ω₁'.drop (pre.length + (M i j - 1) + 1))) :=
            hj₁_val ▸ hj₁
          rw [hsdiff1_last, Set.mem_singleton_iff] at hm
          exact hm
        have hc_b : IsLeastCarrier cs (cs.simple j * x) β c := by
          have hc' : IsLeastCarrier cs
              (cs.wordProd (ω₁'.drop (pre.length + (M i j - 1)))) β c :=
            hj₁_val ▸ hc_least
          rwa [hprod1_last] at hc'
        have hβ_sx : β ∈ cs.rightRootInversions (cs.simple j * x) := by
          have hm : β ∈ cs.rightRootInversions
              (cs.wordProd (ω₁'.drop (pre.length + (M i j - 1)))) \
            cs.rightRootInversions
              (cs.wordProd (ω₁'.drop (pre.length + (M i j - 1) + 1))) :=
            hj₁_val ▸ hj₁
          rw [← hprod1_last]
          exact hm.1
        obtain ⟨hprod2_k, hsdiff2_k⟩ := braidBlock_first_entry cs hMji hω₂
        let idx₂ : Fin ω₂'.length := ⟨pre.length, by
          simp only [ω₂', List.length_append, hbw2_len]; omega⟩
        have hj₂_entry : β ∈ cs.rightRootInversions (cs.wordProd (ω₂'.drop idx₂.1)) \
            cs.rightRootInversions (cs.wordProd (ω₂'.drop (idx₂.1 + 1))) := by
          change β ∈ cs.rightRootInversions (cs.wordProd (ω₂'.drop pre.length)) \
            cs.rightRootInversions (cs.wordProd (ω₂'.drop (pre.length + 1)))
          rw [hsdiff2_k, Set.mem_singleton_iff]
          exact hβ_eq_xj
        have hp₂_z : IsLeastCarrier cs (wH * x) β (wordLeastCarrier cs hω₂ hβ₂) := by
          have hp₂ := isLeastCarrier_wordLeastCarrier_of_entry cs hω₂ hβ₂ hj₂_entry
          change IsLeastCarrier cs (cs.wordProd (ω₂'.drop pre.length)) β _ at hp₂
          rwa [hprod2_k, hwH_comm] at hp₂
        have hb_le_z : cs.LeftWeakLE (cs.simple j * x) (wH * x) := by
          have h1 : cs.wordProd (ω₁'.drop pre.length) = wH * x := by
            rw [hdrop1_k, cs.wordProd_append]
          rw [← hprod1_last, ← h1]
          exact leftWeakLE_wordProd_drop_of_le cs hω₁ (Nat.le_add_right _ _)
        have hb_mem : cs.simple j * x ∈ carriers cs (wH * x) β := by
          rw [mem_carriers]
          exact ⟨hb_le_z, hβ_sx⟩
        exact (isLeastCarrier_of_mem_carriers hp₂_z hb_mem).unique hc_b
    -- Case 3: `k < j₁ < l - 1` (interior step; ruled out by Lemma 3.8 and `2`-closedness).
    push Not at hend
    have hk_lt : k < j₁.1 := lt_of_le_of_ne hk_le (Ne.symm hend.1)
    have hlt_last : j₁.1 < l - 1 := lt_of_le_of_ne (by omega) hend.2
    exfalso
    set v := cs.wordProd (ω₁'.drop j₁.1)
    set u := cs.wordProd (ω₁'.drop (j₁.1 + 1))
    set s₀ := ω₁'[j₁.1]
    obtain ⟨hv_su, hcov_uv, -⟩ := rightRootInversions_wordProd_drop_step cs hω₁ j₁
    obtain ⟨hβ_u_eq, -, -⟩ := drop_entry_spec cs hω₁ hj₁
    have hs₀_ij : s₀ = i ∨ s₀ = j := by
      have hbw_len' : (CoxeterSystem.braidWord M i j).length = M i j := hbw1_len
      have hk' : pre.length ≤ j₁.1 := hk_le
      have hlt_bw' : j₁.1 - pre.length < (CoxeterSystem.braidWord M i j).length := by
        have hm' : m = M i j := rfl
        have hl' : l = pre.length + m := rfl
        omega
      have hlt' : j₁.1 - pre.length < (CoxeterSystem.braidWord M i j ++ suf).length :=
        Nat.lt_of_lt_of_le hlt_bw' (by rw [List.length_append]; exact Nat.le_add_right _ _)
      have hget1 : s₀ = (CoxeterSystem.braidWord M i j ++ suf)[j₁.1 - pre.length]'hlt' := by
        have hdrop_j1 : (pre ++ CoxeterSystem.braidWord M i j ++ suf).drop j₁.1 =
            (CoxeterSystem.braidWord M i j ++ suf).drop (j₁.1 - pre.length) := by
          rw [List.append_assoc, List.drop_append, List.drop_of_length_le hk', List.nil_append]
        have hc1 := List.drop_eq_getElem_cons j₁.2
        have hc2 := List.drop_eq_getElem_cons hlt'
        change (pre ++ CoxeterSystem.braidWord M i j ++ suf).drop j₁.1 =
          s₀ :: ω₁'.drop (j₁.1 + 1) at hc1
        rw [hdrop_j1, hc2] at hc1
        exact (List.cons.inj hc1).1.symm
      have hget2 : (CoxeterSystem.braidWord M i j ++ suf)[j₁.1 - pre.length]'hlt' =
          (CoxeterSystem.braidWord M i j)[j₁.1 - pre.length]'hlt_bw' :=
        List.getElem_append_left hlt_bw'
      rw [hget1, hget2]
      change (CoxeterSystem.alternatingWord i j (M i j))[j₁.1 - pre.length]'(by
        rw [CoxeterSystem.length_alternatingWord]; rw [← hbw_len']; exact hlt_bw') = i ∨ _
      rw [CoxeterSystem.getElem_alternatingWord i j (M i j) (j₁.1 - pre.length) (by
        rw [← hbw_len']; exact hlt_bw')]
      split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    classical
    let t₀ := if s₀ = i then j else i
    have ht₀_eq : ∀ {a}, s₀ = a → t₀ = if a = i then j else i := fun h ↦ by dsimp only [t₀]; rw [h]
    have ht₀_i : s₀ = i → t₀ = j := fun h ↦ by rw [ht₀_eq h]; simp
    have ht₀_j : s₀ = j → t₀ = i := fun h ↦ by rw [ht₀_eq h]; simp [Ne.symm hij]
    have hst₀ : s₀ ≠ t₀ := by
      rcases hs₀_ij with hs | hs
      · rw [hs, ht₀_i hs]; exact hij
      · rw [hs, ht₀_j hs]; exact Ne.symm hij
    have hM₀ : M s₀ t₀ ≠ 0 := by
      rcases hs₀_ij with hs | hs
      · rw [hs, ht₀_i hs]; exact hM
      · rw [hs, ht₀_j hs]; exact hMji
    have hwH₀ : cs.wordProd (CoxeterSystem.braidWord M s₀ t₀) = wH := by
      rcases hs₀_ij with hs | hs
      · rw [hs, ht₀_i hs]
      · rw [hs, ht₀_j hs]; exact hwH_comm
    have hset₀ : ({s₀, t₀} : Set B) = {i, j} := by
      rcases hs₀_ij with hs | hs
      · rw [hs, ht₀_i hs]
      · rw [hs, ht₀_j hs, Set.pair_comm]
    have hu_gt : cs.LeftWeakLE x u ∧ x ≠ u := by
      have hle : cs.LeftWeakLE x u := by
        dsimp only [x, u]
        rw [← hdrop1_l]
        exact leftWeakLE_wordProd_drop_of_le cs hω₁ (by omega)
      refine ⟨hle, fun heq ↦ ?_⟩
      have hlen_x : cs.length x = ω₁'.length - l := by
        dsimp only [x]; rw [← hdrop1_l, (hω₁.drop l).eq, List.length_drop]
      have hlen_u : cs.length u = ω₁'.length - (j₁.1 + 1) := by
        dsimp only [u]; rw [(hω₁.drop (j₁.1 + 1)).eq, List.length_drop]
      have hlt_ω : l ≤ ω₁'.length := by
        simp only [ω₁', l, k, List.length_append, hbw1_len]; omega
      rw [heq] at hlen_x
      omega
    have hv_lt : cs.LeftWeakLE v (wH * x) ∧ v ≠ wH * x := by
      have hprod_k : cs.wordProd (ω₁'.drop k) = wH * x := by
        rw [hdrop1_k, cs.wordProd_append]
      have hle : cs.LeftWeakLE v (wH * x) := by
        rw [← hprod_k]
        exact leftWeakLE_wordProd_drop_of_le cs hω₁ hk_lt.le
      refine ⟨hle, fun heq ↦ ?_⟩
      have hlen_v : cs.length v = ω₁'.length - j₁.1 := by
        dsimp only [v]; rw [(hω₁.drop j₁.1).eq, List.length_drop]
      have hlen_k : cs.length (wH * x) = ω₁'.length - k := by
        rw [← hprod_k, (hω₁.drop k).eq, List.length_drop]
      have hk_ω : j₁.1 < ω₁'.length := j₁.2
      rw [heq] at hlen_v
      omega
    have hred₀ : cs.length (cs.wordProd (CoxeterSystem.braidWord M s₀ t₀) * x) =
        cs.length (cs.wordProd (CoxeterSystem.braidWord M s₀ t₀)) + cs.length x := by
      rwa [hwH₀]
    have hv_lt₀ : cs.LeftWeakLE v (cs.wordProd (CoxeterSystem.braidWord M s₀ t₀) * x) ∧
        v ≠ cs.wordProd (CoxeterSystem.braidWord M s₀ t₀) * x := by
      rwa [hwH₀]
    obtain ⟨-, hq_ex, hq_lt⟩ := braid_internal_leastCarrier_length_lt cs hst₀ hM₀ hred₀
      hu_gt hv_lt₀ hv_su hcov_uv
    have hc_least' : IsLeastCarrier cs v
        (cs.geometricRepresentation u⁻¹ (Finsupp.single s₀ 1)) c := by
      rwa [← hβ_u_eq]
    -- Show both `x⁻¹ α_i` and `x⁻¹ α_j` belong to `cs.rightRootInversions y` by minimality of `c`.
    have hη_in_y : ∀ r ∈ ({i, j} : Set B),
        cs.geometricRepresentation x⁻¹ (Finsupp.single r 1) ∈ cs.rightRootInversions y := by
      intro r hr
      have hr₀ : r ∈ ({s₀, t₀} : Set B) := hset₀.symm ▸ hr
      obtain ⟨q_r, hq_r⟩ := hq_ex r hr₀
      have hlen_lt : cs.length q_r < cs.length c := hq_lt c hc_least' r hr₀ q_r hq_r
      have hrx_le_w : cs.LeftWeakLE (cs.simple r * x) w := by
        rcases (by simpa using hr : r = i ∨ r = j) with rfl | rfl
        · obtain ⟨hprod2_last, -⟩ := braidBlock_last_entry cs hMji hω₂
          rw [← hprod2_last, ← hprod₂]
          exact leftWeakLE_wordProd_drop cs hω₂ _
        · obtain ⟨hprod1_last, -⟩ := braidBlock_last_entry cs hM hω₁
          rw [← hprod1_last, ← hprod₁]
          exact leftWeakLE_wordProd_drop cs hω₁ _
      have hqr_le_w : cs.LeftWeakLE q_r w := hq_r.leftWeakLE.trans hrx_le_w
      have hη_pos : cs.geometricRepresentation x⁻¹ (Finsupp.single r 1) ∈ cs.posGeometricRoots :=
        cs.rightRootInversions_subset_posGeometricRoots _ hq_r.mem_rightRootInversions
      have hqr_cov : LeftWeakCovBy cs
          (q_r * (cs.reflectionOfPosRoot ⟨_, hη_pos⟩).1) q_r :=
        leftWeakCovBy_mul_reflection_of_isLeastCarrier hη_pos hq_r
      by_contra hnot_y
      have hmemP : (q_r, cs.geometricRepresentation x⁻¹ (Finsupp.single r 1)) ∈
          rootSelectPairs cs y w :=
        ⟨hqr_le_w, ⟨hη_pos, hnot_y⟩, hη_pos, hqr_cov⟩
      have hle_c := hmin _ hmemP
      dsimp only at hle_c
      omega
    have hβ_sdiff : β ∈ cs.rightRootInversions (wH * x) \ cs.rightRootInversions x := by
      refine ⟨?_, ?_⟩
      · exact (cs.leftWeakLE_iff_rightRootInversions_subset.mp hv_lt.1) hj₁.1
      · intro hβx
        exact hj₁.2 ((cs.leftWeakLE_iff_rightRootInversions_subset.mp hu_gt.1) hβx)
    have hβ_cone := (cs.rightRootInversions_wordProd_braidWord_mul_sdiff hM hx_min).2 hβ_sdiff
    have hy_closed : cs.IsTwoClosed (cs.rightRootInversions y) := by
      rw [cs.rightRootInversions_def]
      exact cs.isTwoClosed_rootInversions y⁻¹
    have hβ_in_y : β ∈ cs.rightRootInversions y :=
      ((cs.isTwoClosed_def _).mp hy_closed).2
        (hη_in_y i (by simp)) (hη_in_y j (by simp)) hβ_cone
    exact hβ_not_y hβ_in_y

/-- For every strict Bruhat inequality `y <_B w`, there exists `β ∈ cs.rightRootInversions w` such
that `y ⋖_B y * t_β ≤_B w` and `carriers cs w β` has a least element in left weak order. -/
theorem exists_bruhatCovBy_and_isLeastCarrier {y w : W} (hyw : cs.BruhatLE y w ∧ y ≠ w) :
    ∃ (β : B →₀ ℝ) (hβ : β ∈ cs.rightRootInversions w),
      cs.BruhatCovBy y
        (y * (cs.reflectionOfPosRoot ⟨β, cs.rightRootInversions_subset_posGeometricRoots w hβ⟩).1) ∧
      cs.BruhatLE
        (y * (cs.reflectionOfPosRoot ⟨β, cs.rightRootInversions_subset_posGeometricRoots w hβ⟩).1)
        w ∧
      ∃ p, IsLeastCarrier cs w β p := by
  classical
  -- Step 1: Nonemptiness of `rootSelectPairs cs y w` and minimal-length selection `(c, β)`.
  have hlen_yw : cs.length y < cs.length w := hyw.1.length_lt_of_ne hyw.2
  have hnot_sub : ¬ cs.rightRootInversions w ⊆ cs.rightRootInversions y := by
    intro hsub
    have hcard := Set.ncard_le_ncard hsub (cs.finite_rightRootInversions y)
    rw [cs.ncard_rightRootInversions, cs.ncard_rightRootInversions] at hcard
    omega
  obtain ⟨β₀, hβ₀_w, hβ₀_not_y⟩ := Set.not_subset.mp hnot_sub
  have hex_P : ∃ n : ℕ, ∃ p ∈ rootSelectPairs cs y w, cs.length p.1 = n := by
    obtain ⟨ω_w, hω_w, hprod_w⟩ := cs.exists_isReduced w
    have hβ₀_ω : β₀ ∈ cs.rightRootInversions (cs.wordProd ω_w) := hprod_w ▸ hβ₀_w
    let j₀ := (existsUnique_drop_entry cs hω_w hβ₀_ω).choose
    have hj₀ := (existsUnique_drop_entry cs hω_w hβ₀_ω).choose_spec.1
    obtain ⟨-, ⟨hβ₀_pos, -, hcov₀⟩, -⟩ := drop_entry_spec cs hω_w hj₀
    have hle₀ : cs.LeftWeakLE (cs.wordProd (ω_w.drop j₀.1)) w :=
      hprod_w ▸ leftWeakLE_wordProd_drop cs hω_w j₀.1
    exact ⟨_, (cs.wordProd (ω_w.drop j₀.1), β₀),
      ⟨hle₀, ⟨hβ₀_pos, hβ₀_not_y⟩, hβ₀_pos, hcov₀⟩, rfl⟩
  let p_min := (Nat.find_spec hex_P).choose
  obtain ⟨hp_mem, hp_len⟩ := (Nat.find_spec hex_P).choose_spec
  let c := p_min.1
  let β := p_min.2
  have hmin : ∀ p ∈ rootSelectPairs cs y w, cs.length c ≤ cs.length p.1 := by
    intro p hp
    change cs.length p_min.1 ≤ cs.length p.1
    rw [hp_len]
    exact Nat.find_min' hex_P ⟨p, hp, rfl⟩
  obtain ⟨hcw, ⟨hβ_pos_tmp, hβ_not_y⟩, hβ_pos, hcov_c⟩ := hp_mem
  change cs.LeftWeakLE c w at hcw
  change β ∉ cs.rightRootInversions y at hβ_not_y
  change LeftWeakCovBy cs (c * (cs.reflectionOfPosRoot ⟨β, hβ_pos⟩).1) c at hcov_c
  set tβ := (cs.reflectionOfPosRoot ⟨β, hβ_pos⟩).1
  set d := c * tβ
  -- Show `β ∈ cs.rightRootInversions c`, hence `β ∈ cs.rightRootInversions w`.
  have hc_least_self : ∃ q, IsLeastCarrier cs c β q :=
    ⟨_, isLeastCarrier_of_bruhatCovBy_mul_reflection ⟨β, hβ_pos⟩ hcov_c.bruhatCovBy⟩
  have hβ_c : β ∈ cs.rightRootInversions c := by
    obtain ⟨q, hq⟩ := hc_least_self
    exact (cs.leftWeakLE_iff_rightRootInversions_subset.mp hq.leftWeakLE) hq.mem_rightRootInversions
  have hβ_w : β ∈ cs.rightRootInversions w :=
    (cs.leftWeakLE_iff_rightRootInversions_subset.mp hcw) hβ_c
  -- Step 2: Every reduced word `ω` of `w` satisfies `cs.length c ≤ cs.length (wordLeastCarrier)`.
  have hlen_le_wordLeastCarrier : ∀ (ω : List B) (hω : cs.IsReduced ω) (hprod : cs.wordProd ω = w),
      cs.length c ≤ cs.length (wordLeastCarrier cs hω (hprod ▸ hβ_w)) := by
    intro ω hω hprod
    have hβ_ω : β ∈ cs.rightRootInversions (cs.wordProd ω) := hprod ▸ hβ_w
    let j := (existsUnique_drop_entry cs hω hβ_ω).choose
    have hj := (existsUnique_drop_entry cs hω hβ_ω).choose_spec.1
    have hp_least : IsLeastCarrier cs (cs.wordProd (ω.drop j.1)) β
        (wordLeastCarrier cs hω hβ_ω) :=
      isLeastCarrier_wordLeastCarrier_of_entry cs hω hβ_ω hj
    have hp_le_w : cs.LeftWeakLE (wordLeastCarrier cs hω hβ_ω) w :=
      hp_least.leftWeakLE.trans (hprod ▸ leftWeakLE_wordProd_drop cs hω j.1)
    have hp_cov : LeftWeakCovBy cs
        (wordLeastCarrier cs hω hβ_ω * tβ) (wordLeastCarrier cs hω hβ_ω) :=
      leftWeakCovBy_mul_reflection_of_isLeastCarrier hβ_pos hp_least
    exact hmin (wordLeastCarrier cs hω hβ_ω, β)
      ⟨hp_le_w, ⟨hβ_pos, hβ_not_y⟩, hβ_pos, hp_cov⟩
  -- Step 3: Build a reduced expression `ω₀` of `w` through `d ⋖_L c` with `wordLeastCarrier = c`.
  obtain ⟨s', hc_eq_s'd, hd_len_add⟩ := leftWeakCovBy_iff_exists_simple_mul.mp hcov_c
  obtain ⟨ω_d, hω_d, hprod_d⟩ := cs.exists_isReduced d
  obtain ⟨ω_pre, hω_pre, hprod_pre⟩ := cs.exists_isReduced (w * c⁻¹)
  set ω₀ := ω_pre ++ (s' :: ω_d)
  have hprod₀ : cs.wordProd ω₀ = w := by
    dsimp only [ω₀]
    rw [cs.wordProd_append, cs.wordProd_cons, ← hprod_pre, ← hprod_d, ← hc_eq_s'd,
      inv_mul_cancel_right]
  have hω₀ : cs.IsReduced ω₀ := by
    rw [CoxeterSystem.IsReduced, hprod₀]
    dsimp only [ω₀]
    rw [List.length_append, List.length_cons, ← hω_pre.eq, ← hω_d.eq, ← hprod_pre, ← hprod_d]
    have hcw_len := cs.leftWeakLE_iff.mp hcw
    omega
  have hβ_not_d : β ∉ cs.rightRootInversions d := by
    intro hβd
    have hd_pos : cs.geometricRepresentation d β ∈ cs.posGeometricRoots := by
      have hd_mul : d * tβ = c := by
        dsimp only [d, tβ]
        rw [mul_assoc, (cs.reflectionOfPosRoot ⟨β, hβ_pos⟩).2.mul_self, mul_one]
      refine (cs.length_mul_reflectionOfPosRoot_gt_iff d ⟨β, hβ_pos⟩).mp ?_
      change cs.length d < cs.length (d * tβ)
      rw [hd_mul]
      omega
    exact cs.disjoint_posGeometricRoots_negGeometricRoots.le_bot
      ⟨hd_pos, (cs.mem_rightRootInversions.mp hβd).2⟩
  have hP_ω₀ : wordLeastCarrier cs hω₀ (hprod₀ ▸ hβ_w) = c := by
    let idx₀ : Fin ω₀.length := ⟨ω_pre.length, by simp [ω₀]⟩
    have hdrop0 : ω₀.drop idx₀.1 = s' :: ω_d := by
      dsimp only [ω₀, idx₀]; rw [List.drop_left]
    have hdrop0_succ : ω₀.drop (idx₀.1 + 1) = ω_d := by
      dsimp only [ω₀, idx₀]
      have hcons : ω_pre ++ (s' :: ω_d) = (ω_pre ++ [s']) ++ ω_d := by simp
      rw [hcons]
      have hlen : ω_pre.length + 1 = (ω_pre ++ [s']).length := by simp
      rw [hlen, List.drop_left]
    have hprod_idx0 : cs.wordProd (ω₀.drop idx₀.1) = c := by
      rw [hdrop0, cs.wordProd_cons, ← hprod_d, ← hc_eq_s'd]
    have hj₀ : β ∈ cs.rightRootInversions (cs.wordProd (ω₀.drop idx₀.1)) \
        cs.rightRootInversions (cs.wordProd (ω₀.drop (idx₀.1 + 1))) := by
      rw [hprod_idx0, hdrop0_succ, ← hprod_d]
      exact ⟨hβ_c, hβ_not_d⟩
    have hp₀_least := isLeastCarrier_wordLeastCarrier_of_entry cs hω₀ (hprod₀ ▸ hβ_w) hj₀
    rw [hprod_idx0] at hp₀_least
    have hle_c : cs.LeftWeakLE (wordLeastCarrier cs hω₀ (hprod₀ ▸ hβ_w)) c :=
      hp₀_least.leftWeakLE
    have hge_len := hlen_le_wordLeastCarrier ω₀ hω₀ hprod₀
    by_contra hne
    have hlt_len := hle_c.length_lt_of_ne hne
    omega
  -- Step 4: Matsumoto connectivity gives `wordLeastCarrier = c` for all reduced words of `w`.
  have hP_all : ∀ (ω : List B) (hω : cs.IsReduced ω) (hprod : cs.wordProd ω = w),
      wordLeastCarrier cs hω (hprod ▸ hβ_w) = c := by
    intro ω hω hprod
    have hbe : CoxeterSystem.BraidEquivalent M ω₀ ω :=
      TauCeti.braidEquivalent_of_isReduced_wordProd_eq cs hω₀ hω (hprod₀.trans hprod.symm)
    let Motive : List B → List B → Prop := fun u₁ u₂ ↦
      ((cs.IsReduced u₁ ∧ cs.wordProd u₁ = w) ↔ (cs.IsReduced u₂ ∧ cs.wordProd u₂ = w)) ∧
        ∀ (hu₁ : cs.IsReduced u₁) (hp₁ : cs.wordProd u₁ = w)
          (hu₂ : cs.IsReduced u₂) (hp₂ : cs.wordProd u₂ = w),
          wordLeastCarrier cs hu₁ (hp₁ ▸ hβ_w) = c ↔
            wordLeastCarrier cs hu₂ (hp₂ ▸ hβ_w) = c
    have hrel : Motive ω₀ ω := by
      refine CoxeterSystem.BraidEquivalent.induction_on hbe ?_ ?_ ?_ ?_
      · intro u₁ u₂ hmv
        have hred_iff := (CoxeterSystem.BraidEquivalent.of_isBraidMove hmv).isReduced_iff cs
        have hprod_eq := hmv.wordProd_eq cs
        refine ⟨by rw [hred_iff, hprod_eq], fun hu₁ hp₁ hu₂ hp₂ ↦ ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩⟩
        · exact wordLeastCarrier_eq_of_isBraidMove cs hmin hβ_not_y hmv hu₁ hp₁ (hp₁ ▸ hβ_w) h1
        · exact wordLeastCarrier_eq_of_isBraidMove cs hmin hβ_not_y hmv.symm hu₂ hp₂
            (hp₂ ▸ hβ_w) h2
      · intro u; exact ⟨Iff.rfl, fun _ _ _ _ ↦ Iff.rfl⟩
      · intro u₁ u₂ ih
        exact ⟨ih.1.symm, fun hu₂ hp₂ hu₁ hp₁ ↦ (ih.2 hu₁ hp₁ hu₂ hp₂).symm⟩
      · intro u₁ u₂ u₃ ih₁₂ ih₂₃
        refine ⟨ih₁₂.1.trans ih₂₃.1, fun hu₁ hp₁ hu₃ hp₃ ↦ ?_⟩
        obtain ⟨hu₂, hp₂⟩ := ih₁₂.1.mp ⟨hu₁, hp₁⟩
        exact (ih₁₂.2 hu₁ hp₁ hu₂ hp₂).trans (ih₂₃.2 hu₂ hp₂ hu₃ hp₃)
    exact (hrel.2 hω₀ hprod₀ hω hprod).mp hP_ω₀
  -- Step 5: Deduce `IsLeastCarrier cs w β c`.
  have hc_least_w : IsLeastCarrier cs w β c := by
    rw [isLeastCarrier_iff]
    refine ⟨mem_carriers.mpr ⟨hcw, hβ_c⟩, fun b hb ↦ ?_⟩
    obtain ⟨hbw, hβ_b⟩ := mem_carriers.mp hb
    obtain ⟨ω_b, hω_b, hprod_b⟩ := cs.exists_isReduced b
    obtain ⟨ω_wb, hω_wb, hprod_wb⟩ := cs.exists_isReduced (w * b⁻¹)
    set ω := ω_wb ++ ω_b
    have hprod_ω : cs.wordProd ω = w := by
      dsimp only [ω]
      rw [cs.wordProd_append, ← hprod_wb, ← hprod_b, inv_mul_cancel_right]
    have hω_red : cs.IsReduced ω := by
      rw [CoxeterSystem.IsReduced, hprod_ω]
      dsimp only [ω]
      rw [List.length_append, ← hω_wb.eq, ← hω_b.eq, ← hprod_wb, ← hprod_b]
      exact (cs.leftWeakLE_iff.mp hbw).symm
    let j := (existsUnique_drop_entry cs hω_red (hprod_ω ▸ hβ_w)).choose
    have hj := (existsUnique_drop_entry cs hω_red (hprod_ω ▸ hβ_w)).choose_spec.1
    have hc_wj : IsLeastCarrier cs (cs.wordProd (ω.drop j.1)) β c := by
      rw [← hP_all ω hω_red hprod_ω]
      exact isLeastCarrier_wordLeastCarrier_of_entry cs hω_red (hprod_ω ▸ hβ_w) hj
    have hge_wb : ω_wb.length ≤ j.1 := by
      by_contra hlt
      push Not at hlt
      have hdrop_b : cs.wordProd (ω.drop ω_wb.length) = b := by
        dsimp only [ω]; rw [List.drop_left, ← hprod_b]
      have hsub := cs.leftWeakLE_iff_rightRootInversions_subset.mp
        (leftWeakLE_wordProd_drop_of_le cs hω_red (Nat.succ_le_of_lt hlt))
      rw [hdrop_b] at hsub
      exact hj.2 (hsub hβ_b)
    have hwj_le_b : cs.LeftWeakLE (cs.wordProd (ω.drop j.1)) b := by
      have hdrop_eq : ω.drop j.1 = ω_b.drop (j.1 - ω_wb.length) := by
        dsimp only [ω]
        rw [List.drop_append, List.drop_of_length_le hge_wb, List.nil_append]
      rw [hdrop_eq, hprod_b]
      exact leftWeakLE_wordProd_drop cs hω_b _
    exact hc_wj.leftWeakLE.trans hwj_le_b
  -- Step 6: Show `cs.LeftWeakLE d y`, cancel `d` on the right, and apply lifting + subword.
  have hd_le_y : cs.LeftWeakLE d y := by
    rw [cs.leftWeakLE_iff_rightRootInversions_subset]
    intro γ hγ_d
    by_contra hγ_not_y
    have hγ_ωd : γ ∈ cs.rightRootInversions (cs.wordProd ω_d) := hprod_d ▸ hγ_d
    let jγ := (existsUnique_drop_entry cs hω_d hγ_ωd).choose
    have hjγ := (existsUnique_drop_entry cs hω_d hγ_ωd).choose_spec.1
    obtain ⟨-, ⟨hγ_pos, -, hcov_γ⟩, -⟩ := drop_entry_spec cs hω_d hjγ
    set bγ := cs.wordProd (ω_d.drop jγ.1)
    have hbγ_le_d : cs.LeftWeakLE bγ d := hprod_d ▸ leftWeakLE_wordProd_drop cs hω_d jγ.1
    have hbγ_le_w : cs.LeftWeakLE bγ w := hbγ_le_d.trans (hcov_c.leftWeakLE.trans hcw)
    have hle_c := hmin (bγ, γ) ⟨hbγ_le_w, ⟨hγ_pos, hγ_not_y⟩, hγ_pos, hcov_γ⟩
    change cs.length c ≤ cs.length bγ at hle_c
    have hle_d : cs.length bγ ≤ cs.length d := hbγ_le_d.length_le
    omega
  have hd_le_w : cs.LeftWeakLE d w := hcov_c.leftWeakLE.trans hcw
  set y' := y * d⁻¹
  set w' := w * d⁻¹
  have hy_mul : y' * d = y := inv_mul_cancel_right y d
  have hw_mul : w' * d = w := inv_mul_cancel_right w d
  have hy'_len : cs.length y' + cs.length d = cs.length y := cs.leftWeakLE_iff.mp hd_le_y
  have hw'_len : cs.length w' + cs.length d = cs.length w := cs.leftWeakLE_iff.mp hd_le_w
  have hy'w' : cs.BruhatLE y' w' :=
    bruhatLE_mul_inv_of_leftWeakLE cs (cs.length d) rfl hyw.1 hd_le_y hd_le_w
  have hw'_s' : cs.IsRightDescent w' s' := by
    rw [cs.isRightDescent_iff]
    have hcw_len := cs.leftWeakLE_iff.mp hcw
    have hrew : w * c⁻¹ = w' * cs.simple s' := by
      rw [← hw_mul, hc_eq_s'd]
      calc w' * d * (cs.simple s' * d)⁻¹
          = w' * (d * d⁻¹) * (cs.simple s')⁻¹ := by group
        _ = w' * cs.simple s' := by rw [mul_inv_cancel, mul_one, (cs.isReflection_simple s').inv]
    rw [hrew] at hcw_len
    omega
  have hy's'_le_w' : cs.BruhatLE (y' * cs.simple s') w' :=
    hy'w'.mul_simple_of_isRightDescent s' hw'_s'
  have htβ_conj : tβ = d⁻¹ * cs.simple s' * d := by
    have hd_tβ : c⁻¹ * d = tβ := by
      dsimp only [d]; exact inv_mul_cancel_left c tβ
    rw [← hd_tβ]
    calc c⁻¹ * d = (cs.simple s' * d)⁻¹ * d := by rw [hc_eq_s'd]
      _ = d⁻¹ * (cs.simple s')⁻¹ * d := by rw [mul_inv_rev]
      _ = d⁻¹ * cs.simple s' * d := by rw [(cs.isReflection_simple s').inv]
  have hytβ_eq : y * tβ = y' * cs.simple s' * d := by
    rw [← hy_mul, htβ_conj]
    group
  have hytβ_gt : cs.length y < cs.length (y * tβ) := by
    refine (cs.length_mul_reflectionOfPosRoot_gt_iff y ⟨β, hβ_pos⟩).mpr ?_
    have hyβ_root : cs.geometricRepresentation y β ∈ cs.geometricRoots :=
      (cs.geometricRepresentation_apply_mem_geometricRoots_iff y).mpr
        (cs.mem_posGeometricRoots.mp hβ_pos).1
    refine (cs.mem_posGeometricRoots_iff_not_mem_negGeometricRoots hyβ_root).mpr fun hneg ↦ ?_
    exact hβ_not_y (cs.mem_rightRootInversions.mpr ⟨hβ_pos, hneg⟩)
  have hytβ_le_len : cs.length (y * tβ) ≤ cs.length y + 1 := by
    rw [hytβ_eq]
    have h1 := cs.length_mul_le (y' * cs.simple s') d
    have h2 := cs.length_mul_le y' (cs.simple s')
    rw [cs.length_simple] at h2
    omega
  have hytβ_len : cs.length y + 1 = cs.length (y * tβ) := by omega
  have hcov_y_ytβ : cs.BruhatCovBy y (y * tβ) := by
    refine cs.bruhatCovBy_iff_bruhatStep.mpr ⟨?_, hytβ_len⟩
    have htβ_refl : cs.IsReflection tβ := (cs.reflectionOfPosRoot ⟨β, hβ_pos⟩).2
    have hinv_eq : (y * tβ)⁻¹ = tβ * y⁻¹ := by rw [mul_inv_rev, htβ_refl.inv]
    have hstep_inv : cs.BruhatStep y⁻¹ (y * tβ)⁻¹ := by
      rw [hinv_eq]
      exact cs.bruhatStep_mul_left htβ_refl (by
        rw [← hinv_eq, cs.length_inv, cs.length_inv]
        omega)
    simpa using hstep_inv.inv
  have hytβ_le_w : cs.BruhatLE (y * tβ) w := by
    obtain ⟨ω_w', hω_w', hprod_w'⟩ := cs.exists_isReduced w'
    obtain ⟨σ, hσ_sub, hprod_σ⟩ := hy's'_le_w'.exists_sublist_wordProd_eq ω_w' hprod_w'.symm
    have hred_app : cs.IsReduced (ω_w' ++ ω_d) := by
      rw [CoxeterSystem.IsReduced, cs.wordProd_append, ← hprod_w', ← hprod_d, hw_mul,
        List.length_append, ← hω_w'.eq, ← hω_d.eq, ← hprod_w', ← hprod_d, hw'_len]
    have hsub_app : (σ ++ ω_d).Sublist (ω_w' ++ ω_d) := hσ_sub.append (List.Sublist.refl ω_d)
    have hb := cs.bruhatLE_wordProd_of_sublist hred_app hsub_app
    rwa [cs.wordProd_append, cs.wordProd_append, hprod_σ, ← hprod_d, ← hytβ_eq, ← hprod_w',
      hw_mul] at hb
  refine ⟨β, hβ_w, ?_, ?_, ⟨c, hc_least_w⟩⟩
  · exact hcov_y_ytβ
  · exact hytβ_le_w

end RootSelection

end Papers.arxiv_2609_27253

end
