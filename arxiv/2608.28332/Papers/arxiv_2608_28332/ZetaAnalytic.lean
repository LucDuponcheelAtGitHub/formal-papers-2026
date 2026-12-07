module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yotam Svoray, "The Algebraicity Problem for
   Hard-Core Entropy Constants on the Discrete Hypertori", arXiv:2608.28332v2,
   https://arxiv.org/abs/2608.28332. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Papers.arxiv_2608_28332.PrimePowerCongruence

import Mathlib.GroupTheory.Exponent
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# General Action Congruences and Archimedean Behavior of the Torus Zeta Series

Formalizes the general `G_k`-set and `ℤ^d`-subshift Dold congruences (`\label{rem:gener_action}`),
the zero Archimedean radius of convergence and irrationality of `ζ_d(X)` for `d ≥ 2`
(`\label{thm:zeta}`), and the `d = 1` closed-form identity `ζ_1(X) = exp(X) / (1 - X - X^2)` with
strictly positive Archimedean radius (Remark 3.16, `arXiv:2608.28332v2`), verified under standard
Lean axioms.

## Main declarations

- **General `G_k`-set & `ℤ^d`-subshift Dold congruences (`\label{rem:gener_action}`)**:
  `card_modEq_of_fixed_nsmul_equiv`, `subshiftPeriodicCount`,
  `moebiusDivisorSum_subshiftPeriodicCount_nonneg`, `dvd_moebiusDivisorSum_subshiftPeriodicCount`,
  `isDoldCongruent_subshiftPeriodicCount`.
- **Archimedean divergence & irrationality for `d ≥ 2` (`\label{thm:zeta}`)**:
  `radius_zetaSeries_eq_zero`, `not_isRational_zetaSeries`.
- **Rational-exponential closed form & positive radius at `d = 1` (Remark 3.16)**:
  `one_sub_X_sub_X_sq_mul_modifiedZetaSeries_one`, `one_sub_X_sub_X_sq_mul_zetaSeries_one`,
  `radius_zetaSeries_one_pos`.

## Source correspondence

Corresponds to `v6.tex`:
- Remark 3.13 `\label{rem:gener_action}` (`v6.tex:702–704`): `card_modEq_of_fixed_nsmul_equiv`
  through `isDoldCongruent_subshiftPeriodicCount`.
- Proposition 3.15 `\label{thm:zeta}` (`v6.tex:728–733`): `radius_zetaSeries_eq_zero`,
  `not_isRational_zetaSeries`.
- Remark 3.16 (`v6.tex:735–737`): `one_sub_X_sub_X_sq_mul_modifiedZetaSeries_one`,
  `one_sub_X_sub_X_sq_mul_zetaSeries_one`, `radius_zetaSeries_one_pos`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_28332

open Filter Polynomial

/-! ### 1. General `G_k`-Set and `ℤ^d`-Subshift Congruences (`\label{rem:gener_action}`) -/

private theorem card_vadd_orbit_eq_index {G Y : Type*} [AddCommGroup G] [Finite G] [DecidableEq Y]
    [AddAction G Y] (y : Y) :
    (by let _ : Fintype G := Fintype.ofFinite G
        exact (Finset.univ.image fun g : G ↦ g +ᵥ y).card) =
      (AddAction.stabilizer G y).index := by
  let _ : Fintype G := Fintype.ofFinite G
  let orb := Finset.univ.image fun g : G ↦ g +ᵥ y
  have himg_eq : ∀ g₁ g₂ : G, g₁ +ᵥ y = g₂ +ᵥ y ↔ -g₁ + g₂ ∈ AddAction.stabilizer G y :=
    fun g₁ g₂ ↦ by
      rw [AddAction.mem_stabilizer_iff, add_vadd]
      refine ⟨fun h ↦ by rw [← h, neg_vadd_vadd], fun h ↦ ?_⟩
      have h' := congr_arg (g₁ +ᵥ ·) h
      rwa [vadd_neg_vadd, eq_comm] at h'
  let φ : G ⧸ AddAction.stabilizer G y → orb := Quotient.lift
    (fun g ↦ ⟨g +ᵥ y, Finset.mem_image.mpr ⟨g, Finset.mem_univ g, rfl⟩⟩)
    fun g₁ g₂ hrel ↦ Subtype.ext ((himg_eq g₁ g₂).mpr (QuotientAddGroup.leftRel_apply.mp hrel))
  have hbij : Function.Bijective φ := ⟨fun q₁ q₂ hφ ↦ by
    obtain ⟨g₁, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨g₂, rfl⟩ := Quotient.exists_rep q₂
    exact QuotientAddGroup.eq.mpr ((himg_eq g₁ g₂).mp (congr_arg Subtype.val hφ)), fun ⟨_, hz⟩ ↦ by
      rcases Finset.mem_image.mp hz with ⟨g, _, rfl⟩; exact ⟨QuotientAddGroup.mk g, rfl⟩⟩
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card,
    ← Nat.card_congr (Equiv.ofBijective φ hbij)]; rfl

private theorem dvd_card_of_vadd_invariant {G Y : Type*} [AddCommGroup G] [Finite G]
    [AddAction G Y] {m : ℕ} (S : Finset Y) (hinv : ∀ y ∈ S, ∀ g : G, g +ᵥ y ∈ S)
    (hdvd : ∀ y ∈ S, m ∣ (AddAction.stabilizer G y).index) : m ∣ S.card := by
  classical
  let _ : Fintype G := Fintype.ofFinite G; generalize hc : S.card = c
  induction c using Nat.strong_induction_on generalizing S with
  | ind c ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
    · subst hc; exact dvd_zero m
    · let orb := Finset.univ.image fun g : G ↦ g +ᵥ y₀
      have horb_sub : orb ⊆ S := fun _ hz ↦ by
        rcases Finset.mem_image.mp hz with ⟨g, _, rfl⟩; exact hinv y₀ hy₀ g
      have horb_pos : 0 < orb.card :=
        Finset.card_pos.mpr ⟨y₀, Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, zero_vadd G y₀⟩⟩
      have hsdiff_card := Finset.card_sdiff_add_card_eq_card horb_sub
      have hsdiff_inv : ∀ z ∈ S \ orb, ∀ g : G, g +ᵥ z ∈ S \ orb := fun z hz g ↦ by
        rcases Finset.mem_sdiff.mp hz with ⟨hzS, hznot⟩
        refine Finset.mem_sdiff.mpr ⟨hinv z hzS g, fun himg ↦ hznot ?_⟩
        rcases Finset.mem_image.mp himg with ⟨h, _, hEq⟩
        exact Finset.mem_image.mpr ⟨-g + h, Finset.mem_univ _,
          by rw [add_vadd, hEq, neg_vadd_vadd]⟩
      rw [← hc, ← hsdiff_card]
      exact dvd_add (ih (S \ orb).card (by omega) (S \ orb) hsdiff_inv
        (fun z hz ↦ hdvd z (Finset.mem_sdiff.mp hz).1) rfl)
        (card_vadd_orbit_eq_index (G := G) y₀ ▸ hdvd y₀ hy₀)

/-- General prime-power `G_k`-set congruence (Remark 3.13 `\label{rem:gener_action}`,
`v6.tex:702–704`): for `G_k = (ℤ / p^k ℤ)^d` (`p` prime, `k ≥ 1`) acting on a finite type `X_k`
whose `p^{k-1} G_k`-fixed subset is in bijection with `X_prev`,
`|X_k| ≡ |X_prev| (mod p^k)`. -/
theorem card_modEq_of_fixed_nsmul_equiv {d p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    {X_k X_prev : Type*} [Finite X_k] [AddAction (Fin d → ZMod (p ^ k)) X_k]
    (hequiv : {x : X_k // ∀ g : Fin d → ZMod (p ^ k), (p ^ (k - 1) • g) +ᵥ x = x} ≃ X_prev) :
    Nat.card X_k ≡ Nat.card X_prev [MOD p ^ k] := by
  classical
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let _ : Fintype X_k := Fintype.ofFinite X_k
  let G := Fin d → ZMod (p ^ k)
  let F : Finset X_k := Finset.univ.filter fun x ↦ ∀ g : G, (p ^ (k - 1) • g) +ᵥ x = x
  let S : Finset X_k := Finset.univ \ F
  have hF_card : F.card = Nat.card X_prev := by
    rw [← Fintype.card_coe F, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr ((Equiv.subtypeEquivRight fun x ↦ Finset.mem_filter.trans
      (and_iff_right (Finset.mem_univ x))).trans hequiv)
  have htot : S.card + F.card = Nat.card X_k := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hS_inv : ∀ x ∈ S, ∀ g : G, g +ᵥ x ∈ S := fun x hx g ↦ by
    rcases Finset.mem_sdiff.mp hx with ⟨_, hxnot⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦ hxnot (Finset.mem_filter.mpr
      ⟨Finset.mem_univ x, fun h ↦ ?_⟩)⟩
    have hh := (Finset.mem_filter.mp hmem).2 h
    rw [← add_vadd, add_comm, add_vadd] at hh
    simpa [neg_vadd_vadd] using congr_arg (-g +ᵥ ·) hh
  have hS_dvd : ∀ x ∈ S, p ^ k ∣ (AddAction.stabilizer G x).index := fun x hx ↦ by
    have hxnot := (Finset.mem_sdiff.mp hx).2
    refine prime_pow_dvd_index_of_not_le hp hk (AddAction.stabilizer G x) fun hle ↦ hxnot ?_
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun g ↦
      AddAction.mem_stabilizer_iff.mp (hle ⟨g, trivial, rfl⟩)⟩
  obtain ⟨q, hq⟩ := dvd_card_of_vadd_invariant S hS_inv hS_dvd
  rw [← htot, hF_card, hq, add_comm]
  exact (Nat.ModEq.add_left (Nat.card X_prev) (Nat.modEq_zero_iff_dvd.mpr ⟨q, rfl⟩)).trans
    (by rw [add_zero])

/-- Number `b_X(n)` of `nℤ^d`-periodic configurations in a `ℤ^d`-subshift
`X : SymbolicDynamics.FullShift.Subshift A (Fin d → ℤ)` (`n ≥ 1`, `0` at `n = 0`). -/
noncomputable def subshiftPeriodicCount {A : Type*} [TopologicalSpace A] {d : ℕ}
    (X : SymbolicDynamics.FullShift.Subshift A (Fin d → ℤ)) (n : ℕ) : ℕ :=
  if n = 0 then 0 else
    Nat.card {x : (Fin d → ℤ) → A // x ∈ X.carrier ∧
      ∀ g : Fin d → ℤ, SymbolicDynamics.FullShift.shift ((n : ℤ) • g) x = x}

theorem subshiftPeriodicCount_def {A : Type*} [TopologicalSpace A] {d : ℕ}
    (X : SymbolicDynamics.FullShift.Subshift A (Fin d → ℤ)) (n : ℕ) :
    subshiftPeriodicCount X n = if n = 0 then 0 else
      Nat.card {x : (Fin d → ℤ) → A // x ∈ X.carrier ∧
        ∀ g : Fin d → ℤ, SymbolicDynamics.FullShift.shift ((n : ℤ) • g) x = x} := by
  unfold subshiftPeriodicCount; rfl

@[simp, grind =]
theorem subshiftPeriodicCount_zero {A : Type*} [TopologicalSpace A] {d : ℕ}
    (X : SymbolicDynamics.FullShift.Subshift A (Fin d → ℤ)) :
    subshiftPeriodicCount X 0 = 0 := by
  rw [subshiftPeriodicCount_def]; simp

@[ext]
private structure TorusConfig (A : Type*) (d n : ℕ) where
  run : (Fin d → ZMod n) → A

private instance instAddActionTorusConfig (A : Type*) (d n : ℕ) :
    AddAction (Fin d → ZMod n) (TorusConfig A d n) where
  vadd g f := ⟨fun u ↦ f.run (g + u)⟩
  zero_vadd f := by ext u; exact congr_arg f.run (zero_add u)
  add_vadd g₁ g₂ f := by ext u; exact congr_arg f.run (by abel)

@[simp]
private theorem vadd_torusConfig_run {A : Type*} {d n : ℕ} (g : Fin d → ZMod n)
    (f : TorusConfig A d n) (u : Fin d → ZMod n) :
    (g +ᵥ f).run u = f.run (g + u) := rfl

private theorem stabilizer_vadd_torusConfig {A : Type*} {d n : ℕ} (g : Fin d → ZMod n)
    (f : TorusConfig A d n) :
    AddAction.stabilizer (Fin d → ZMod n) (g +ᵥ f) =
      AddAction.stabilizer (Fin d → ZMod n) f := by
  ext h; simp only [AddAction.mem_stabilizer_iff]
  refine ⟨fun hh ↦ ?_, fun hh ↦ by rw [← add_vadd, add_comm, add_vadd, hh]⟩
  rw [← add_vadd, add_comm, add_vadd] at hh
  simpa [neg_vadd_vadd] using congr_arg (-g +ᵥ ·) hh

private theorem moebiusDivisorSum_subshiftPeriodicCount_eq_card {A : Type*} [TopologicalSpace A]
    [Finite A] {d n : ℕ} [NeZero n] (X : SymbolicDynamics.FullShift.Subshift A (Fin d → ℤ))
    (hn : 1 ≤ n) :
    Dynamics.moebiusDivisorSum (fun m ↦ (subshiftPeriodicCount X m : ℤ)) n =
      (Nat.card {f : TorusConfig A d n //
        (fun u : Fin d → ℤ ↦ f.run (fun i ↦ (u i : ZMod n))) ∈ X.carrier ∧
          AddMonoid.exponent ((Fin d → ZMod n) ⧸
            AddAction.stabilizer (Fin d → ZMod n) f) = n} : ℤ) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype (TorusConfig A d n) :=
    Fintype.ofEquiv ((Fin d → ZMod n) → A)
      ⟨TorusConfig.mk, TorusConfig.run, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩
  let G := Fin d → ZMod n
  let liftCfg (f : TorusConfig A d n) : (Fin d → ℤ) → A := fun u ↦ f.run (fun i ↦ (u i : ZMod n))
  let Y : Finset (TorusConfig A d n) := Finset.univ.filter fun f ↦ liftCfg f ∈ X.carrier
  let expOf (f : TorusConfig A d n) : ℕ := AddMonoid.exponent (G ⧸ AddAction.stabilizer G f)
  let Q (r : ℕ) : ℤ := ({f ∈ Y | expOf f = r}.card : ℤ)
  have hexp_dvd : ∀ f : TorusConfig A d n, ∀ e : ℕ,
      expOf f ∣ e ↔ AddSubgroup.map (nsmulAddMonoidHom e) (⊤ : AddSubgroup G) ≤
        AddAction.stabilizer G f := fun f e ↦ by
    rw [AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero]
    refine ⟨fun h _ ⟨g, _, hgx⟩ ↦ ?_, fun h q ↦ ?_⟩
    · have hq := h (QuotientAddGroup.mk g)
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hq; exact hgx ▸ hq
    · obtain ⟨g, rfl⟩ := Quotient.exists_rep q
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]; exact h ⟨g, trivial, rfl⟩
  have hcount : ∀ e : ℕ, e ∣ n → 1 ≤ e →
      subshiftPeriodicCount X e =
        {f ∈ Y | AddSubgroup.map (nsmulAddMonoidHom e) (⊤ : AddSubgroup G) ≤
          AddAction.stabilizer G f}.card := fun e hen he1 ↦ by
    have he0 : e ≠ 0 := by omega
    rw [subshiftPeriodicCount_def, ite_eq_right_iff.mpr fun h ↦ absurd h he0,
      ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun ⟨x, hxX, hxper⟩ ↦
          ⟨⟨fun z ↦ x (fun i ↦ ((z i).val : ℤ))⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ?_⟩, ?_⟩⟩
        invFun := fun ⟨f, hf⟩ ↦ ⟨liftCfg f, (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2,
          fun g ↦ funext fun u ↦ by
            have hle := (Finset.mem_filter.mp hf).2
            have hmem : e • (fun i ↦ (g i : ZMod n)) ∈ AddAction.stabilizer G f :=
              hle ⟨fun i ↦ (g i : ZMod n), trivial, rfl⟩
            have hfun := congr_fun (congr_arg TorusConfig.run
              (AddAction.mem_stabilizer_iff.mp hmem)) (fun i ↦ (u i : ZMod n))
            have harg : (fun i : Fin d ↦ (((e : ℤ) * g i + u i : ℤ) : ZMod n)) =
                (e • fun i ↦ (g i : ZMod n)) + fun i ↦ (u i : ZMod n) := by
              ext i; simp [nsmul_eq_mul]
            rw [SymbolicDynamics.FullShift.shift_apply]; dsimp [liftCfg]
            rw [harg, ← vadd_torusConfig_run]; exact hfun⟩
        left_inv := fun ⟨x, hxX, hxper⟩ ↦ Subtype.ext <| funext fun u ↦ ?_
        right_inv := fun ⟨⟨run⟩, hf⟩ ↦ Subtype.ext <| congr_arg TorusConfig.mk <| funext fun z ↦ by
          dsimp [liftCfg]; congr 1; ext i; simp }
    · have hlift : (fun u : Fin d → ℤ ↦ x (fun i ↦ (((u i : ZMod n).val : ℤ)))) = x := by
        funext u
        let v : Fin d → ℤ := fun i ↦ ((u i : ZMod n).val : ℤ)
        have hdvd_i : ∀ i : Fin d, (e : ℤ) ∣ (u i - v i) := fun i ↦
          dvd_trans (Int.ofNat_dvd.mpr hen)
            ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (by simp [v]))
        let q : Fin d → ℤ := fun i ↦ (u i - v i) / (e : ℤ)
        have hu : (e : ℤ) • q + v = u := funext fun i ↦ by
          simp [q, Int.mul_ediv_cancel' (hdvd_i i)]
        have hsh := congr_fun (hxper q) v
        rw [SymbolicDynamics.FullShift.shift_apply, hu] at hsh
        exact hsh.symm
      dsimp [liftCfg]; rwa [hlift]
    · rintro _ ⟨g, _, rfl⟩
      rw [AddAction.mem_stabilizer_iff]; ext z; rw [vadd_torusConfig_run]; dsimp
      let v1 : Fin d → ℤ := fun i ↦ (((e • g + z) i).val : ℤ)
      let v2 : Fin d → ℤ := fun i ↦ ((e : ℤ) * ((g i).val : ℤ) + ((z i).val : ℤ))
      have hdvd_12 : ∀ i : Fin d, (e : ℤ) ∣ (v1 i - v2 i) := fun i ↦
        dvd_trans (Int.ofNat_dvd.mpr hen)
          ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
            (by dsimp [G, v1, v2]; simp [nsmul_eq_mul]))
      let q : Fin d → ℤ := fun i ↦ (v1 i - v2 i) / (e : ℤ)
      have hv1 : v1 = (e : ℤ) • (q + fun i ↦ ((g i).val : ℤ)) + fun i ↦ ((z i).val : ℤ) :=
        funext fun i ↦ by
          have hq := Int.mul_ediv_cancel' (hdvd_12 i)
          dsimp [q, v1, v2] at hq ⊢; linarith
      have hsh := congr_fun (hxper (q + fun i ↦ ((g i).val : ℤ))) (fun i ↦ ((z i).val : ℤ))
      rw [SymbolicDynamics.FullShift.shift_apply, ← hv1] at hsh
      exact hsh
    · dsimp [liftCfg]
      let v : Fin d → ℤ := fun i ↦ ((u i : ZMod n).val : ℤ)
      have hdvd_i : ∀ i : Fin d, (e : ℤ) ∣ (u i - v i) := fun i ↦
        dvd_trans (Int.ofNat_dvd.mpr hen)
          ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (by simp [v]))
      let q : Fin d → ℤ := fun i ↦ (u i - v i) / (e : ℤ)
      have hu : (e : ℤ) • q + v = u := funext fun i ↦ by
        simp [q, Int.mul_ediv_cancel' (hdvd_i i)]
      have hsh := congr_fun (hxper q) v
      rw [SymbolicDynamics.FullShift.shift_apply, hu] at hsh
      exact hsh.symm
  have hsum_div : ∀ e : ℕ, e ∣ n → 1 ≤ e →
      (subshiftPeriodicCount X e : ℤ) = ∑ r ∈ e.divisors, Q r := fun e hen he1 ↦ by
    rw [hcount e hen he1]
    have hpart : {f ∈ Y | AddSubgroup.map (nsmulAddMonoidHom e) (⊤ : AddSubgroup G) ≤
        AddAction.stabilizer G f} = e.divisors.biUnion fun r ↦ {f ∈ Y | expOf f = r} := by
      ext f; simp only [Finset.mem_filter, Finset.mem_biUnion, Nat.mem_divisors]
      exact ⟨fun ⟨hfY, hle⟩ ↦ ⟨expOf f, ⟨(hexp_dvd f e).mpr hle, by omega⟩, hfY, rfl⟩,
        fun ⟨r, ⟨hr_dvd, _⟩, hfY, hr⟩ ↦ ⟨hfY, (hexp_dvd f e).mp (hr ▸ hr_dvd)⟩⟩
    have hdisj : (e.divisors : Set ℕ).PairwiseDisjoint fun r ↦ {f ∈ Y | expOf f = r} :=
      fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart, Finset.card_biUnion hdisj]; push_cast; rfl
  let g' : ℕ → ℤ := fun m ↦ ∑ r ∈ m.divisors, Q r
  have hg'_inv : Dynamics.moebiusDivisorSum g' n = Q n :=
    (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := Q) (g := g')).mp (fun _ _ ↦ rfl) n hn
  have hQn : Q n = (Nat.card {f : TorusConfig A d n // liftCfg f ∈ X.carrier ∧ expOf f = n} :
      ℤ) := by
    dsimp [Q]; congr 1
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun f ↦ by simp [Y])
  rw [← hQn, ← hg'_inv, Dynamics.moebiusDivisorSum_eq_sum_divisors,
    Dynamics.moebiusDivisorSum_eq_sum_divisors]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hedvd := (Nat.mem_divisors.mp he).1
  rw [hsum_div e hedvd (Nat.pos_of_dvd_of_pos hedvd hn)]

/-- Nonnegativity `0 ≤ ∑_{e ∣ n} μ(n / e) b_X(e)` for every finite-alphabet `ℤ^d`-subshift `X`
and `n ≥ 1` (Remark 3.13 `\label{rem:gener_action}`, `v6.tex:702–704`). -/
theorem moebiusDivisorSum_subshiftPeriodicCount_nonneg {A : Type*} [TopologicalSpace A] [Finite A]
    {d n : ℕ} (X : SymbolicDynamics.FullShift.Subshift A (Fin d → ℤ)) (hn : 1 ≤ n) :
    0 ≤ Dynamics.moebiusDivisorSum (fun m ↦ (subshiftPeriodicCount X m : ℤ)) n := by
  have : NeZero n := ⟨by omega⟩
  rw [moebiusDivisorSum_subshiftPeriodicCount_eq_card X hn]
  exact Nat.cast_nonneg _

/-- Dold divisibility `n ∣ ∑_{e ∣ n} μ(n / e) b_X(e)` for every finite-alphabet `ℤ^d`-subshift `X`
and `n ≥ 1` (Remark 3.13 `\label{rem:gener_action}`, `v6.tex:702–704`). -/
theorem dvd_moebiusDivisorSum_subshiftPeriodicCount {A : Type*} [TopologicalSpace A] [Finite A]
    {d n : ℕ} (X : SymbolicDynamics.FullShift.Subshift A (Fin d → ℤ)) (hn : 1 ≤ n) :
    (n : ℤ) ∣ Dynamics.moebiusDivisorSum (fun m ↦ (subshiftPeriodicCount X m : ℤ)) n := by
  classical
  have : NeZero n := ⟨by omega⟩
  rw [moebiusDivisorSum_subshiftPeriodicCount_eq_card X hn]
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype (TorusConfig A d n) :=
    Fintype.ofEquiv ((Fin d → ZMod n) → A)
      ⟨TorusConfig.mk, TorusConfig.run, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩
  let S : Finset (TorusConfig A d n) := Finset.univ.filter fun f ↦
    (fun u : Fin d → ℤ ↦ f.run (fun i ↦ (u i : ZMod n))) ∈ X.carrier ∧
      AddMonoid.exponent ((Fin d → ZMod n) ⧸ AddAction.stabilizer (Fin d → ZMod n) f) = n
  have hcard : Nat.card {f : TorusConfig A d n //
      (fun u : Fin d → ℤ ↦ f.run (fun i ↦ (u i : ZMod n))) ∈ X.carrier ∧
        AddMonoid.exponent ((Fin d → ZMod n) ⧸ AddAction.stabilizer (Fin d → ZMod n) f) = n} =
      S.card := by
    rw [← Fintype.card_coe S, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun f ↦ by simp [S])
  have hS_inv : ∀ f ∈ S, ∀ g : Fin d → ZMod n, g +ᵥ f ∈ S := fun f hf g ↦ by
    rcases (Finset.mem_filter.mp hf).2 with ⟨hfX, hexp⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · have hsh : SymbolicDynamics.FullShift.shift (fun i : Fin d ↦ ((g i).val : ℤ))
          (fun u : Fin d → ℤ ↦ f.run (fun i ↦ (u i : ZMod n))) =
            fun u : Fin d → ℤ ↦ (g +ᵥ f).run (fun i ↦ (u i : ZMod n)) := by
        funext u; rw [SymbolicDynamics.FullShift.shift_apply, vadd_torusConfig_run]
        congr 1; ext i; simp
      exact hsh ▸ X.mapsTo (fun i ↦ ((g i).val : ℤ)) hfX
    · rwa [stabilizer_vadd_torusConfig g f]
  have hS_dvd : ∀ f ∈ S, n ∣ (AddAction.stabilizer (Fin d → ZMod n) f).index := fun f hf ↦ by
    have hdvd : AddMonoid.exponent ((Fin d → ZMod n) ⧸ AddAction.stabilizer (Fin d → ZMod n) f) ∣
        (AddAction.stabilizer (Fin d → ZMod n) f).index := AddGroup.exponent_dvd_nat_card
    rwa [(Finset.mem_filter.mp hf).2.2] at hdvd
  rw [hcard]
  exact_mod_cast dvd_card_of_vadd_invariant S hS_inv hS_dvd

/-- For every finite-alphabet `ℤ^d`-subshift `X`, the periodic-point count `b_X` satisfies Dold's
congruences with nonnegative quotients (`∑_{e ∣ n} μ(n / e) b_X(e) ∈ n ℤ_{≥ 0}`,
Remark 3.13 `\label{rem:gener_action}`, `v6.tex:702–704`). -/
theorem isDoldCongruent_subshiftPeriodicCount {A : Type*} [TopologicalSpace A] [Finite A] {d : ℕ}
    (X : SymbolicDynamics.FullShift.Subshift A (Fin d → ℤ)) :
    Dynamics.IsDoldCongruent (fun m ↦ (subshiftPeriodicCount X m : ℤ)) ∧
      ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ,
        Dynamics.moebiusDivisorSum (fun m ↦ (subshiftPeriodicCount X m : ℤ)) n =
          (n : ℤ) * (k : ℤ) := by
  refine ⟨fun n hn ↦ dvd_moebiusDivisorSum_subshiftPeriodicCount X hn, fun n hn ↦ ?_⟩
  obtain ⟨c, hc⟩ := dvd_moebiusDivisorSum_subshiftPeriodicCount X hn
  have hc_nn : 0 ≤ c :=
    nonneg_of_mul_nonneg_right (hc ▸ moebiusDivisorSum_subshiftPeriodicCount_nonneg X hn) (by omega)
  exact ⟨c.toNat, by rw [hc, Int.toNat_of_nonneg hc_nn]⟩

/-! ### 2. Archimedean Divergence and Irrationality of `ζ_d(X)` for `d ≥ 2` (`\label{thm:zeta}`) -/

private theorem coeff_pow_nonneg {f : PowerSeries ℚ} (hf : ∀ n, 0 ≤ PowerSeries.coeff n f) :
    ∀ k n : ℕ, 0 ≤ PowerSeries.coeff n (f ^ k) := fun k ↦ by
  induction k with
  | zero => intro n; rw [pow_zero, PowerSeries.coeff_one]; split_ifs <;> norm_num
  | succ k ih =>
    intro n; rw [pow_succ, PowerSeries.coeff_mul]
    exact Finset.sum_nonneg fun ij _ ↦ mul_nonneg (ih ij.1) (hf ij.2)

private theorem le_coeff_zetaSeries {d n : ℕ} (hn : 1 ≤ n) :
    (indepCountTorus d n : ℚ) / (n : ℚ) ≤ PowerSeries.coeff n (zetaSeries d) := by
  let L : PowerSeries ℚ :=
    PowerSeries.mk fun m ↦ if m = 0 then 0 else (indepCountTorus d m : ℚ) / (m : ℚ)
  have hL_nn : ∀ m, 0 ≤ PowerSeries.coeff m L := fun m ↦ by
    simp only [L, PowerSeries.coeff_mk]; split_ifs <;> [norm_num; positivity]
  rw [zetaSeries_eq_subst_exp, PowerSeries.coeff_subst_eq_sum_range _ (by simp) n]
  simpa [L, show n ≠ 0 by omega] using Finset.single_le_sum
    (f := fun k ↦ PowerSeries.coeff k (PowerSeries.exp ℚ) • PowerSeries.coeff n (L ^ k))
    (fun k _ ↦ by
      rw [smul_eq_mul, PowerSeries.coeff_exp]
      exact mul_nonneg (by positivity) (coeff_pow_nonneg hL_nn k n))
    (Finset.mem_range.mpr (by omega : 1 < n + 1))

private theorem one_le_coeff_zetaSeries_mul_pow {d : ℕ} (hd : 2 ≤ d) {r : ℝ}
    {m : ℕ} (hm : 1 ≤ m) (hr_nonneg : 0 ≤ r) (hmr : 1 ≤ (2 : ℝ) ^ (m - 1) * r) :
    1 ≤ ((PowerSeries.coeff (2 * m) (zetaSeries d) : ℚ) : ℝ) * r ^ (2 * m) := by
  have hc_ge : ((indepCountTorus d (2 * m) : ℚ) / ((2 * m : ℕ) : ℚ) : ℝ) ≤
      ((PowerSeries.coeff (2 * m) (zetaSeries d) : ℚ) : ℝ) := by
    exact_mod_cast le_coeff_zetaSeries (d := d) (n := 2 * m) (by omega)
  have hdiv2 : 2 * m ^ 2 ≤ (2 * m) ^ d / 2 := (show (2 * m) ^ 2 / 2 = 2 * m ^ 2 by
    rw [show (2 * m) ^ 2 = 2 * (2 * m ^ 2) by ring, Nat.mul_div_right _ (by decide)]) ▸
      Nat.div_le_div_right (Nat.pow_le_pow_right (by omega) hd)
  have hindep : (2 : ℝ) ^ (2 * m ^ 2) ≤ indepCountTorus d (2 * m) := by
    exact_mod_cast le_trans (Nat.pow_le_pow_right (by decide) hdiv2)
      (two_pow_le_indepCountTorus_of_even (by omega) (by omega) (even_two_mul m))
  have hexp : 2 * m ^ 2 = 2 * m + 2 * m * (m - 1) := by
    cases m with | zero => omega | succ k => simp only [Nat.add_sub_cancel]; ring
  have hdiv1 : 1 ≤ ((2 : ℝ) ^ (2 * m)) / (2 * m : ℝ) := by
    rw [one_le_div (by positivity)]; exact_mod_cast (2 * m).lt_two_pow_self.le
  have hmr_pow : 1 ≤ ((2 : ℝ) ^ (m - 1) * r) ^ (2 * m) := one_le_pow₀ hmr
  calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
    _ ≤ (((2 : ℝ) ^ (2 * m)) / (2 * m : ℝ)) * (((2 : ℝ) ^ (m - 1) * r) ^ (2 * m)) := by gcongr
    _ = ((2 : ℝ) ^ (2 * m ^ 2)) / (2 * m : ℝ) * r ^ (2 * m) := by
          rw [hexp, pow_add, pow_mul', mul_pow]; ring
    _ ≤ ((indepCountTorus d (2 * m) : ℝ) / (2 * m : ℝ)) * r ^ (2 * m) := by gcongr
    _ = ((indepCountTorus d (2 * m) : ℚ) / ((2 * m : ℕ) : ℚ) : ℝ) * r ^ (2 * m) := by push_cast; rfl
    _ ≤ ((PowerSeries.coeff (2 * m) (zetaSeries d) : ℚ) : ℝ) * r ^ (2 * m) := by gcongr

/-- For every `d ≥ 2`, the formal torus zeta series `ζ_d(X)` has Archimedean radius `0`. -/
theorem radius_zetaSeries_eq_zero {d : ℕ} (hd : 2 ≤ d) :
    (FormalMultilinearSeries.ofScalars ℝ fun n ↦
      ((PowerSeries.coeff n (zetaSeries d) : ℚ) : ℝ)).radius = 0 := by
  let c : ℕ → ℝ := fun n ↦ ((PowerSeries.coeff n (zetaSeries d) : ℚ) : ℝ)
  suffices (FormalMultilinearSeries.ofScalars ℝ c).radius ≤ 0 from le_bot_iff.mp this
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · exfalso; have hr_pos : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr0)
    have htend := (FormalMultilinearSeries.summable_norm_mul_pow _ hr).tendsto_atTop_zero
    obtain ⟨N, hN⟩ := exists_nat_ge (1 / (r : ℝ))
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp htend).2 1 zero_lt_one)
    let m : ℕ := max M N + 1
    have hN_le : (N : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by
      exact_mod_cast le_trans (by omega : N ≤ m - 1) (Nat.le_of_lt (m - 1).lt_two_pow_self)
    have hmr : 1 ≤ (2 : ℝ) ^ (m - 1) * (r : ℝ) := by
      calc (1 : ℝ) = (1 / (r : ℝ)) * (r : ℝ) := (one_div_mul_cancel hr_pos.ne').symm
        _ ≤ (N : ℝ) * (r : ℝ) := by gcongr
        _ ≤ (2 : ℝ) ^ (m - 1) * (r : ℝ) := by gcongr
    have hge := one_le_coeff_zetaSeries_mul_pow hd (by omega : 1 ≤ m) hr_pos.le hmr
    have hlt1 := hM (2 * m) (by omega); rw [FormalMultilinearSeries.ofScalars_norm] at hlt1
    linarith [le_trans hge (by gcongr; exact le_abs_self _ :
      c (2 * m) * (r : ℝ) ^ (2 * m) ≤ ‖c (2 * m)‖ * (r : ℝ) ^ (2 * m))]

/-- For every `d ≥ 2`, `ζ_d(X)` is not a rational function in `ℚ(X)` regular at `0`. -/
theorem not_isRational_zetaSeries {d : ℕ} (hd : 2 ≤ d) :
    ¬ ∃ P Q : ℚ[X], Q.eval 0 ≠ 0 ∧ (Q : PowerSeries ℚ) * zetaSeries d = (P : PowerSeries ℚ) := by
  rintro ⟨P, Q, hQ0, hQP⟩
  let c : ℕ → ℝ := fun n ↦ ((PowerSeries.coeff n (zetaSeries d) : ℚ) : ℝ)
  have hq0_pos : 0 < |((Q.coeff 0 : ℚ) : ℝ)| :=
    abs_pos.mpr (by rw [Polynomial.coeff_zero_eq_eval_zero]; exact_mod_cast hQ0)
  let SQ : ℝ := ∑ j ∈ Q.support, |((Q.coeff j : ℚ) : ℝ)|
  let K : ℝ := SQ / |((Q.coeff 0 : ℚ) : ℝ)| + 1
  have hK_ge_one : 1 ≤ K := by
    have hSQ : 0 ≤ SQ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have := div_nonneg hSQ hq0_pos.le; dsimp [K]; linarith
  let C : ℝ := 1 + ∑ k ∈ Finset.range (P.natDegree + 1), |c k|
  have hC_pos : 0 < C := by
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.range (P.natDegree + 1)) ↦ abs_nonneg (c k)
    dsimp [C]; linarith
  have hgeom : ∀ n : ℕ, |c n| ≤ C * K ^ n := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hnP : n ≤ P.natDegree
      · have := Finset.single_le_sum (f := fun k ↦ |c k|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_range.mpr (by omega : n < P.natDegree + 1))
        exact le_trans (by dsimp [C]; linarith : |c n| ≤ C * 1)
          (by gcongr; exact one_le_pow₀ hK_ge_one)
      · have hn_pos : 1 ≤ n := by omega
        have hmul := congr_arg (PowerSeries.coeff n) hQP
        rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.sum_range_succ'] at hmul
        simp only [Polynomial.coeff_coe, Nat.sub_zero] at hmul
        have hcast : (∑ i ∈ Finset.range n, ((Q.coeff (i + 1) : ℚ) : ℝ) * c (n - (i + 1))) +
            ((Q.coeff 0 : ℚ) : ℝ) * c n = 0 := by dsimp [c]; exact_mod_cast hmul
        have hsum_Q : ∑ i ∈ Finset.range n, |((Q.coeff (i + 1) : ℚ) : ℝ)| ≤ SQ := by
          calc ∑ i ∈ Finset.range n, |((Q.coeff (i + 1) : ℚ) : ℝ)|
              ≤ ∑ j ∈ Finset.range (n + 1), |((Q.coeff j : ℚ) : ℝ)| := by
                rw [Finset.sum_range_succ']; linarith [abs_nonneg ((Q.coeff 0 : ℚ) : ℝ)]
            _ = ∑ j ∈ Finset.range (n + 1) with Q.coeff j ≠ 0, |((Q.coeff j : ℚ) : ℝ)| := by
                rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
                split_ifs with h0 <;> [rfl; (push Not at h0; rw [h0]; simp)]
            _ ≤ SQ := Finset.sum_le_sum_of_subset_of_nonneg
                (fun j hj ↦ Polynomial.mem_support_iff.mpr (Finset.mem_filter.mp hj).2)
                (fun _ _ _ ↦ abs_nonneg _)
        have habs_prod : |((Q.coeff 0 : ℚ) : ℝ)| * |c n| ≤ SQ * (C * K ^ (n - 1)) := by
          rw [← abs_mul, show ((Q.coeff 0 : ℚ) : ℝ) * c n =
            -∑ i ∈ Finset.range n, ((Q.coeff (i + 1) : ℚ) : ℝ) * c (n - (i + 1)) by linarith,
            abs_neg]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _)
            (le_trans (Finset.sum_le_sum fun i hi ↦ ?_) (by rw [← Finset.sum_mul]; gcongr))
          have := Finset.mem_range.mp hi; rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (le_trans (ih (n - (i + 1)) (by omega))
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK_ge_one (by omega)) hC_pos.le))
            (abs_nonneg _)
        have hle_K : SQ / |((Q.coeff 0 : ℚ) : ℝ)| ≤ K := by dsimp [K]; linarith
        calc |c n| ≤ (SQ / |((Q.coeff 0 : ℚ) : ℝ)|) * (C * K ^ (n - 1)) := by
              rw [div_mul_eq_mul_div, le_div_iff₀ hq0_pos]; linarith
          _ ≤ K * (C * K ^ (n - 1)) := by gcongr
          _ = C * K ^ n := by rw [← mul_left_comm, ← pow_succ', Nat.sub_add_cancel hn_pos]
  let r₀ : NNReal := ⟨1 / K, by positivity⟩
  have hrad := (FormalMultilinearSeries.ofScalars ℝ c).le_radius_of_bound C (r := r₀) fun n ↦ by
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]; change |c n| * (1 / K) ^ n ≤ C
    calc |c n| * (1 / K) ^ n ≤ (C * K ^ n) * (1 / K) ^ n := by gcongr; exact hgeom n
      _ = C * (K * (1 / K)) ^ n := by rw [mul_assoc, ← mul_pow]
      _ = C := by rw [mul_one_div_cancel (by positivity), one_pow, mul_one]
  rw [radius_zetaSeries_eq_zero hd] at hrad
  exact (by positivity : (0 : ℝ) < 1 / K).ne'
    (congr_arg NNReal.toReal (ENNReal.coe_eq_zero.mp (le_bot_iff.mp hrad)))

/-! ### 3. Closed Form and Positive Radius at `d = 1` (Remark 3.16, `v6.tex:735–737`) -/

private theorem modifiedIndepCountTorus_one_eq_lucas {n : ℕ} (hn : 1 ≤ n) :
    modifiedIndepCountTorus 1 n = Nat.lucas n := by
  rcases eq_or_ne n 1 with rfl | hn1
  · rw [modifiedIndepCountTorus_one, Nat.lucas_one]
  · rw [modifiedIndepCountTorus_of_ne_one 1 hn1, indepCountTorus_one_eq_lucas (by omega)]

/-- In dimension `d = 1`, `(1 - X - X^2) * ζ̂_1(X) = 1` in `ℚ⟦X⟧`
(Remark 3.16, `v6.tex:735–737`). -/
theorem one_sub_X_sub_X_sq_mul_modifiedZetaSeries_one :
    (1 - PowerSeries.X - PowerSeries.X ^ 2 : PowerSeries ℚ) * modifiedZetaSeries 1 = 1 := by
  let Q : PowerSeries ℚ := 1 - PowerSeries.X - PowerSeries.X ^ 2
  have hQ0 : PowerSeries.constantCoeff Q = 1 := by simp [Q]
  have hZ0 : PowerSeries.constantCoeff (modifiedZetaSeries 1) = 1 := by
    rw [modifiedZetaSeries_eq_subst_exp]
    exact PowerSeries.constantCoeff_subst_exp (by simp)
  have hlogQ : PowerSeries.logOf Q =
      PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • -(Nat.lucas n : ℚ) := by
    have hQ_eq : Q = 1 - PowerSeries.C (1 : ℚ) * PowerSeries.X +
        PowerSeries.C (-1 : ℚ) * PowerSeries.X ^ 2 := by
      simp [Q, sub_eq_add_neg]
    rw [hQ_eq]
    exact PowerSeries.logOf_one_sub_C_mul_X_add_C_mul_X_sq (1 : ℚ) (-1 : ℚ)
      (t := fun n ↦ (Nat.lucas n : ℚ)) (by simp [Nat.lucas_zero]) (by simp [Nat.lucas_one])
      fun n ↦ by rw [Nat.lucas_add_two]; push_cast; ring
  have hlogZ : PowerSeries.logOf (modifiedZetaSeries 1) =
      PowerSeries.mk fun n ↦ if n = 0 then 0 else (modifiedIndepCountTorus 1 n : ℚ) / (n : ℚ) := by
    rw [modifiedZetaSeries_eq_subst_exp, PowerSeries.logOf_subst_exp (by simp)]
  refine (PowerSeries.logOf_inj (by rw [map_mul, hQ0, hZ0, mul_one])
    PowerSeries.constantCoeff_one).mp ?_
  rw [PowerSeries.logOf_mul hQ0 hZ0, hlogQ, hlogZ, PowerSeries.logOf_one]
  ext n; simp only [map_add, PowerSeries.coeff_mk, map_zero]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn0,
      modifiedIndepCountTorus_one_eq_lucas (Nat.one_le_iff_ne_zero.mpr hn0), smul_eq_mul]
    ring

/-- In dimension `d = 1`, `(1 - X - X^2) * ζ_1(X) = exp(X)` in `ℚ⟦X⟧`
(Remark 3.16, `v6.tex:735–737`). -/
theorem one_sub_X_sub_X_sq_mul_zetaSeries_one :
    (1 - PowerSeries.X - PowerSeries.X ^ 2 : PowerSeries ℚ) * zetaSeries 1 = PowerSeries.exp ℚ := by
  rw [zetaSeries_eq_exp_mul_modifiedZetaSeries 1, mul_left_comm,
    one_sub_X_sub_X_sq_mul_modifiedZetaSeries_one, mul_one]

/-- Sharpness of Proposition 3.15 (`\label{thm:zeta}`) at `d = 1` (Remark 3.16,
`v6.tex:735–737`): `ζ_1(X) = exp(X) / (1 - X - X^2)` has strictly positive Archimedean radius of
convergence. -/
theorem radius_zetaSeries_one_pos :
    0 < (FormalMultilinearSeries.ofScalars ℝ fun n ↦
      ((PowerSeries.coeff n (zetaSeries 1) : ℚ) : ℝ)).radius := by
  let c : ℕ → ℝ := fun n ↦ ((PowerSeries.coeff n (zetaSeries 1) : ℚ) : ℝ)
  have hid := one_sub_X_sub_X_sq_mul_zetaSeries_one
  have hc0 : c 0 = 1 := by
    have h0 := congr_arg (PowerSeries.coeff 0) hid
    simp only [sub_mul, one_mul, sq, mul_assoc, map_sub, PowerSeries.coeff_zero_eq_constantCoeff,
      map_mul, PowerSeries.constantCoeff_X, zero_mul, sub_zero, PowerSeries.constantCoeff_exp] at h0
    rw [← PowerSeries.coeff_zero_eq_constantCoeff] at h0
    dsimp [c]; exact_mod_cast h0
  have hc1 : c 1 = 2 := by
    have h1 := congr_arg (PowerSeries.coeff 1) hid
    simp only [sub_mul, one_mul, sq, mul_assoc, map_sub, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_zero_X_mul, sub_zero, PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.coeff_exp, Nat.factorial_one, Nat.cast_one, div_one,
      Algebra.algebraMap_self, RingHom.id_apply] at h1
    rw [← PowerSeries.coeff_zero_eq_constantCoeff] at h1
    have h1_real : c 1 - c 0 = 1 := by dsimp [c]; exact_mod_cast h1
    linarith
  have hrec : ∀ n : ℕ, c (n + 2) = c (n + 1) + c n + 1 / ((n + 2).factorial : ℝ) := fun n ↦ by
    have hn := congr_arg (Rat.cast (K := ℝ)) (congr_arg (PowerSeries.coeff (n + 2)) hid)
    simp only [sub_mul, one_mul, sq, mul_assoc, map_sub, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply] at hn
    push_cast at hn
    dsimp [c]; linarith
  have hbound : ∀ n : ℕ, 0 ≤ c n ∧ c n ≤ (3 : ℝ) ^ n := fun n ↦ by
    induction n using Nat.twoStepInduction with
    | zero => exact ⟨by linarith, by norm_num [hc0]⟩
    | one => exact ⟨by linarith, by norm_num [hc1]⟩
    | more k ih0 ih1 =>
      have hfac_ge : (1 : ℝ) ≤ ((k + 2).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos (k + 2)
      have hinv_nn : (0 : ℝ) ≤ 1 / ((k + 2).factorial : ℝ) := by positivity
      have hinv_le : 1 / ((k + 2).factorial : ℝ) ≤ 1 := div_le_one_of_le₀ hfac_ge (by positivity)
      have hpow1 : (1 : ℝ) ≤ (3 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
      have hpow_le : (3 : ℝ) ^ k ≤ (3 : ℝ) ^ (k + 1) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
      rw [hrec k, pow_succ]
      exact ⟨by linarith [ih0.1, ih1.1], by linarith [ih0.2, ih1.2]⟩
  let r₀ : NNReal := ⟨1 / 3, by positivity⟩
  have hrad := (FormalMultilinearSeries.ofScalars ℝ c).le_radius_of_bound 1 (r := r₀) fun n ↦ by
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, abs_of_nonneg (hbound n).1]
    change c n * (1 / 3 : ℝ) ^ n ≤ 1
    calc c n * (1 / 3 : ℝ) ^ n ≤ (3 : ℝ) ^ n * (1 / 3 : ℝ) ^ n := by gcongr; exact (hbound n).2
      _ = (3 * (1 / 3 : ℝ)) ^ n := (mul_pow _ _ _).symm
      _ = 1 := by norm_num
  exact lt_of_lt_of_le (by exact_mod_cast (by positivity : (0 : ℝ) < 1 / 3)) hrad

end Papers.arxiv_2608_28332
