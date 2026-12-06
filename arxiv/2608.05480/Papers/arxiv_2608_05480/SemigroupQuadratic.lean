module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenny Lau, Ken Ono, "Modularity of Point
   Counts for the Curves $X^a=Y^b$: New Rogers--Ramanujan Identities", arXiv:2608.05480,
   https://arxiv.org/abs/2608.05480. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumberTheory.NumericalSemigroup.CurvePointCount
public import PaperLib.RingTheory.HabiroRing.QAnalogue

/-!
# Semigroup Gap Progressions, Gaussian Reciprocity, and Quadratic Form Reindexing

This module formalizes the semigroup-theoretic and combinatorial foundations of
Kenny Lau and Ken Ono, *"Modularity of Point Counts for the Curves $X^a = Y^b$: New
Rogers–Ramanujan Identities"* (`arXiv:2608.05480v1`) under standard Lean axioms:
concrete curve examples $(3, 4)$ (`pairRectToGap_three_four`) and $(2, 3)$ (§1), integer-indexed
Gaussian polynomials and $q$-reciprocity (`qBinom_inv`) (§2), and the $a = 3$ gap progressions,
step kernel `semigroupU_three`, 0-indexed fixed-boundary coordinate bijections (`r : Fin k → ℤ`,
where `r j` represents $r_{j + 1}$ in 1-indexed notation), quadratic form reindexing Lemma 3.2,
and Gaussian weight reduction to $B_{\boldsymbol{r},s}$ (§3.1).
-/

public section

namespace Papers.arxiv_2608_05480

/-! ### §1 Concrete semigroup gap examples: $(3, 4)$ and $(2, 3)$ -/

/-- Divisibility order $i \preceq_{a,b} j$ induced by $\Gamma_{a,b}$. -/
def semigroupLe (a b i j : ℕ) : Prop := i ≤ j ∧ j - i ∈ AddSubmonoid.pairSemigroup a b

@[simp, grind =] theorem semigroupLe_iff {a b i j : ℕ} :
    semigroupLe a b i j ↔ i ≤ j ∧ j - i ∈ AddSubmonoid.pairSemigroup a b := by rfl

/-- Frobenius number $f_{3,4} = 5$: $5 \in \mathcal{G}_{3,4}$ and every gap is at most $5$. -/
theorem frobenius_three_four :
    5 ∈ AddSubmonoid.pairGapFinset 3 4 ∧ ∀ g ∈ AddSubmonoid.pairGapFinset 3 4, g ≤ 5 :=
  ⟨AddSubmonoid.frobenius_mem_pairGapFinset (by decide) (by decide) (by decide),
    fun _ hg ↦ AddSubmonoid.le_frobenius_of_mem_pairGapFinset (by decide) (by decide)
      (by decide) hg⟩

/-- Explicit gap set $\mathcal{G}_{3,4} = \{1, 2, 5\}$. -/
theorem pairGapFinset_three_four : AddSubmonoid.pairGapFinset 3 4 = {1, 2, 5} := by
  ext n; simp only [AddSubmonoid.mem_pairGapFinset, AddSubmonoid.mem_pairSemigroup_iff,
    Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hlt, hnot⟩ ↦ ?_, ?_⟩
  · by_contra! hne; rcases hne with ⟨h1, h2, h5⟩
    rcases (by omega : n = 0 ∨ n = 3 ∨ n = 4 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨
        n = 11) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hnot ⟨0, 0, rfl⟩, hnot ⟨1, 0, rfl⟩, hnot ⟨0, 1, rfl⟩, hnot ⟨2, 0, rfl⟩,
      hnot ⟨1, 1, rfl⟩, hnot ⟨0, 2, rfl⟩, hnot ⟨3, 0, rfl⟩, hnot ⟨2, 1, rfl⟩, hnot ⟨1, 2, rfl⟩]
  · rintro (rfl | rfl | rfl) <;> refine ⟨by omega, ?_⟩ <;> (rintro ⟨u, v, h⟩; omega)

/-- Cell labels $g_{3,4}(x, y) = 12 - 3x - 4y$ on $\mathcal{Y}_{3,4}$. -/
theorem pairRectToGap_three_four :
    AddSubmonoid.pairRectToGap 3 4 (1, 1) = 5 ∧ AddSubmonoid.pairRectToGap 3 4 (1, 2) = 1 ∧
      AddSubmonoid.pairRectToGap 3 4 (2, 1) = 2 := by simp [AddSubmonoid.pairRectToGap_apply]

/-- Anti-diagonal rectangle $\mathcal{Y}_{3,4} = \{(1, 1), (1, 2), (2, 1)\}$. -/
theorem pairRectFinset_three_four :
    AddSubmonoid.pairRectFinset 3 4 = {(1, 1), (1, 2), (2, 1)} := by
  ext ⟨x, y⟩
  simp only [AddSubmonoid.mem_pairRectFinset, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq]; omega

/-- Poset relations on $\mathcal{G}_{3,4}$: $1 \preceq 5$, $2 \preceq 5$, and $1, 2$ are
incomparable. -/
theorem semigroupOrder_three_four :
    semigroupLe 3 4 1 5 ∧ semigroupLe 3 4 2 5 ∧
      ¬ semigroupLe 3 4 1 2 ∧ ¬ semigroupLe 3 4 2 1 := by
  simp only [semigroupLe_iff, AddSubmonoid.mem_pairSemigroup_iff]
  refine ⟨⟨by omega, 0, 1, by omega⟩, ⟨by omega, 1, 0, by omega⟩, ?_, ?_⟩
  · rintro ⟨_, u, v, h⟩; omega
  · rintro ⟨hle, _⟩; omega

/-- Explicit gap set $\mathcal{G}_{2,3} = \{1\}$. -/
theorem pairGapFinset_two_three : AddSubmonoid.pairGapFinset 2 3 = {1} := by
  ext n; simp only [AddSubmonoid.mem_pairGapFinset, AddSubmonoid.mem_pairSemigroup_iff,
    Finset.mem_singleton]
  refine ⟨fun ⟨hlt, hnot⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hne
    rcases (by omega : n = 0 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5) with rfl | rfl | rfl | rfl | rfl
    exacts [hnot ⟨0, 0, rfl⟩, hnot ⟨1, 0, rfl⟩, hnot ⟨0, 1, rfl⟩, hnot ⟨2, 0, rfl⟩,
      hnot ⟨1, 1, rfl⟩]
  · subst h; exact ⟨by omega, fun ⟨u, v, h⟩ ↦ by omega⟩

/-- Rogers–Ramanujan sum reduction of $Z_{2,3}(q)$ on $\lVert q \rVert < 1$. -/
theorem semigroupThetaSeries_two_three {q : ℂ} (hq : ‖q‖ < 1) :
    AddSubmonoid.semigroupThetaSeries 2 3 q =
      ∑' m : ℕ, q ^ (m ^ 2) / TauCeti.qPochhammer q q m := by
  rw [AddSubmonoid.semigroupThetaSeries_eq_tsum_subtype]
  let mkVec : ℕ → AddSubmonoid.semigroupIntCone 2 3 := fun m ↦
    ⟨fun k ↦ if k = 1 then m else 0, AddSubmonoid.mem_semigroupIntCone_iff.mpr
      ⟨fun k hk ↦ by
        have hk1 : k ≠ 1 := hk 1 (by rw [pairGapFinset_two_three]; simp)
        simp [hk1],
       fun i hi j hj _ _ ↦ by
        rw [pairGapFinset_two_three, Finset.mem_singleton] at hi hj; subst hi hj; exact le_rfl⟩⟩
  let e : ℕ ≃ AddSubmonoid.semigroupIntCone 2 3 :=
    { toFun := mkVec, invFun := fun n ↦ n.1 1, left_inv := fun m ↦ by simp [mkVec]
      right_inv := fun n ↦ Subtype.ext <| funext fun k ↦ by
        by_cases hk : k = 1
        · subst hk; simp [mkVec]
        · have hnot : ∀ g ∈ AddSubmonoid.pairGapFinset 2 3, k ≠ (g : ℤ) := by
            rw [pairGapFinset_two_three]; simpa using hk
          simp [mkVec, hk, (AddSubmonoid.mem_semigroupIntCone_iff.mp n.2).1 k hnot] }
  rw [← e.tsum_eq]; refine tsum_congr fun m ↦ ?_
  have hQ : AddSubmonoid.semigroupQuadForm 2 3 (fun k ↦ ((e m).1 k : ℤ)) = ((m ^ 2 : ℕ) : ℤ) := by
    simp [e, mkVec, AddSubmonoid.semigroupQuadForm_def, pairGapFinset_two_three]; ring
  have hp_ne : TauCeti.qPochhammer q q m ≠ 0 :=
    TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ hk ↦ by
      have h1 : ‖q * q ^ k‖ < 1 := by
        rw [← pow_succ', norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
      rw [hk, norm_one] at h1; exact lt_irrefl 1 h1
  have hP : AddSubmonoid.semigroupPochhammerProd 2 3 (e m).1 q = (TauCeti.qPochhammer q q m)⁻¹ := by
    have he1 (x : ℤ) : (e m).1 x = if x = 1 then m else 0 := rfl
    rw [AddSubmonoid.semigroupPochhammerProd_def, pairGapFinset_two_three, Finset.prod_singleton]
    simp only [he1, Nat.cast_one, Nat.cast_ofNat, ite_true,
      show (1 : ℤ) - ((2 + 3 : ℕ) : ℤ) ≠ 1 by omega, show (1 : ℤ) - 2 ≠ 1 by omega,
      show (1 : ℤ) - 3 ≠ 1 by omega, ite_false, Nat.sub_zero]
    field_simp [hp_ne]
  rw [hQ, Int.toNat_natCast, hP, div_eq_mul_inv]

/-! ### §2 Integer-indexed Gaussian polynomials and $q$-reciprocity -/

/-- Integer-indexed Gaussian polynomial $\binom{N}{j}_q$ (`0` outside `0 ≤ j ≤ N`). -/
def intQBinom {R : Type*} [CommRing R] (q : R) (N j : ℤ) : R :=
  if 0 ≤ j ∧ j ≤ N then QAnalogue.qBinom q N.toNat j.toNat else 0

theorem intQBinom_def {R : Type*} [CommRing R] (q : R) (N j : ℤ) :
    intQBinom q N j = if 0 ≤ j ∧ j ≤ N then QAnalogue.qBinom q N.toNat j.toNat else 0 := by rfl

@[simp, grind =] theorem intQBinom_natCast {R : Type*} [CommRing R] (q : R) (N j : ℕ) :
    intQBinom q (N : ℤ) (j : ℤ) = QAnalogue.qBinom q N j := by
  rw [intQBinom_def]; split_ifs with h
  · simp
  · exact (QAnalogue.qBinom_eq_zero_of_lt q (by omega)).symm

/-- Evaluation of `intQBinom q N j` when `0 ≤ j` and `j ≤ N`. -/
theorem intQBinom_of_nonneg_of_le {R : Type*} [CommRing R] (q : R) {N j : ℤ}
    (hj : 0 ≤ j) (hjN : j ≤ N) :
    intQBinom q N j = QAnalogue.qBinom q N.toNat j.toNat := by
  rw [intQBinom_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hj, hjN⟩ h]

/-- `intQBinom q N j = 0` for negative lower index `j < 0`. -/
theorem intQBinom_of_lt_zero {R : Type*} [CommRing R] (q : R) {N j : ℤ} (hj : j < 0) :
    intQBinom q N j = 0 := by rw [intQBinom_def, ite_eq_right_iff.mpr]; omega

/-- `intQBinom q N j = 0` when `N < j`. -/
theorem intQBinom_of_gt {R : Type*} [CommRing R] (q : R) {N j : ℤ} (hjN : N < j) :
    intQBinom q N j = 0 := by rw [intQBinom_def, ite_eq_right_iff.mpr]; omega

/-- Nonvanishing of `intQBinom q N j` forces `0 ≤ j` and `j ≤ N`. -/
theorem nonneg_and_le_of_intQBinom_ne_zero {R : Type*} [CommRing R] {q : R} {N j : ℤ}
    (h : intQBinom q N j ≠ 0) : 0 ≤ j ∧ j ≤ N := by
  by_contra hnot; exact h (by rw [intQBinom_def, ite_eq_right_iff.mpr fun hh ↦ absurd hh hnot])

/-- Ring homomorphisms commute with `intQBinom`. -/
theorem map_intQBinom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q : R) (N j : ℤ) :
    f (intQBinom q N j) = intQBinom (f q) N j := by
  rw [intQBinom_def, intQBinom_def]; split_ifs
  · exact QAnalogue.map_qBinom f q N.toNat j.toNat
  · exact map_zero f

/-- Unit $q$-reciprocity: $\binom{N}{j}_{u^{-1}} = u^{-j(N - j)} \binom{N}{j}_u$. -/
theorem qBinom_inv_unit {R : Type*} [CommRing R] (u : Rˣ) :
    ∀ N j : ℕ, QAnalogue.qBinom (↑u⁻¹ : R) N j =
      ↑(u ^ (-((j * (N - j) : ℕ) : ℤ))) * QAnalogue.qBinom (↑u : R) N j
  | 0, 0 | 0, _ + 1 | _ + 1, 0 => by simp
  | N + 1, j + 1 => by
    by_cases hlt : N < j
    · rw [QAnalogue.qBinom_eq_zero_of_lt _ (by omega),
        QAnalogue.qBinom_eq_zero_of_lt _ (by omega), mul_zero]
    · push Not at hlt
      rcases eq_or_lt_of_le hlt with rfl | hjN
      · simp
      · rw [QAnalogue.qBinom_succ_succ, qBinom_inv_unit u N (j + 1), qBinom_inv_unit u N j,
          QAnalogue.qBinom_succ_succ' (↑u : R) N j]
        have hexp1 : (↑u⁻¹ : R) ^ (j + 1) * ↑(u ^ (-(((j + 1) * (N - (j + 1)) : ℕ) : ℤ))) =
            ↑(u ^ (-(((j + 1) * (N + 1 - (j + 1)) : ℕ) : ℤ))) := by
          have he : -((j + 1 : ℕ) : ℤ) + -(((j + 1) * (N - (j + 1)) : ℕ) : ℤ) =
              -(((j + 1) * (N + 1 - (j + 1)) : ℕ) : ℤ) := by
            rw [Nat.succ_sub_succ N j, show N - j = N - (j + 1) + 1 by omega]; push_cast; ring
          rw [← Units.val_pow_eq_pow_val, ← zpow_natCast u⁻¹ (j + 1), inv_zpow', ← Units.val_mul,
            ← zpow_add, he]
        have hexp2 : ↑(u ^ (-((j * (N - j) : ℕ) : ℤ))) =
            ↑(u ^ (-(((j + 1) * (N + 1 - (j + 1)) : ℕ) : ℤ))) * (↑u : R) ^ (N - j) := by
          have he : -(((j + 1) * (N + 1 - (j + 1)) : ℕ) : ℤ) + ((N - j : ℕ) : ℤ) =
              -((j * (N - j) : ℕ) : ℤ) := by rw [Nat.succ_sub_succ]; push_cast; ring
          rw [← Units.val_pow_eq_pow_val, ← zpow_natCast u (N - j), ← Units.val_mul, ← zpow_add, he]
        rw [← mul_assoc, hexp1, hexp2]; ring

/-- Field $q$-reciprocity: for `q ≠ 0` in a field `K`,
$\binom{N}{j}_{q^{-1}} = q^{-j(N - j)} \binom{N}{j}_q$. -/
theorem qBinom_inv {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (N j : ℕ) :
    QAnalogue.qBinom q⁻¹ N j = q ^ (-((j * (N - j) : ℕ) : ℤ)) * QAnalogue.qBinom q N j := by
  simpa using qBinom_inv_unit (Units.mk0 q hq) N j

/-- Integer-indexed $q$-reciprocity over a field `K` for `q ≠ 0`. -/
theorem intQBinom_inv {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (N j : ℤ) :
    intQBinom q⁻¹ N j = q ^ (-j * (N - j)) * intQBinom q N j := by
  rw [intQBinom_def, intQBinom_def]; split_ifs with h
  · rw [qBinom_inv hq]
    have hle : j.toNat ≤ N.toNat := by omega
    rw [show -((j.toNat * (N.toNat - j.toNat) : ℕ) : ℤ) = -j * (N - j) by
      rw [Nat.cast_mul, Nat.cast_sub hle, Int.toNat_of_nonneg (h.1.trans h.2),
        Int.toNat_of_nonneg h.1]; ring]
  · simp

/-! ### §3.1 Semigroup quadratic form for $a = 3$ and Lemma 3.2 -/

/-- Explicit step kernel $U_{3,b}$ for $b \ge 3$: $+1$ on $[0, 2]$, $-1$ on $[b, b + 2]$, and $0$
elsewhere. -/
theorem semigroupU_three {b : ℕ} (hb : 3 ≤ b) (x : ℤ) :
    AddSubmonoid.semigroupU 3 b x =
      if 0 ≤ x ∧ x ≤ 2 then 1 else if (b : ℤ) ≤ x ∧ x ≤ (b : ℤ) + 2 then -1 else 0 := by
  rw [AddSubmonoid.semigroupU_def]; split_ifs <;> omega

/-- Disjointness of the residue-$1$ and residue-$2$ progressions in $\mathcal{G}_{3, 3k - 1}$. -/
theorem disjoint_gapProg_three_mul_sub_one (k : ℕ) :
    Disjoint ((Finset.range (2 * k - 1)).image fun t ↦ 3 * t + 1)
      ((Finset.range (k - 1)).image fun t ↦ 3 * t + 2) := by
  rw [Finset.disjoint_left]; intro x hx1 hx2
  obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp hx1
  obtain ⟨t₂, _, heq⟩ := Finset.mem_image.mp hx2; omega

/-- Residue-progression decomposition of $\mathcal{G}_{3, 3k - 1}$ for $k \ge 1$. -/
theorem pairGapFinset_three_mul_sub_one {k : ℕ} (hk : 1 ≤ k) :
    AddSubmonoid.pairGapFinset 3 (3 * k - 1) =
      ((Finset.range (2 * k - 1)).image fun t ↦ 3 * t + 1) ∪
        ((Finset.range (k - 1)).image fun t ↦ 3 * t + 2) := by
  ext n; simp only [AddSubmonoid.mem_pairGapFinset, AddSubmonoid.mem_pairSemigroup_iff,
    Finset.mem_union, Finset.mem_image, Finset.mem_range]
  refine ⟨fun ⟨hlt, hnot⟩ ↦ ?_, ?_⟩
  · rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h0 | h1 | h2
    · exact False.elim (hnot ⟨n / 3, 0, by omega⟩)
    · left; refine ⟨n / 3, ?_, by omega⟩
      by_contra hge; exact hnot ⟨n / 3 - (2 * k - 1), 2, by omega⟩
    · right; refine ⟨n / 3, ?_, by omega⟩
      by_contra hge; exact hnot ⟨n / 3 - (k - 1), 1, by omega⟩
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · refine ⟨by omega, ?_⟩; rintro ⟨u, _ | _ | v, huv⟩
      · omega
      · omega
      · simp only [Nat.add_mul, one_mul] at huv; omega
    · refine ⟨by omega, ?_⟩; rintro ⟨u, _ | v, huv⟩
      · omega
      · simp only [Nat.add_mul, one_mul] at huv; omega

/-- Disjointness of the residue-$1$ and residue-$2$ progressions in $\mathcal{G}_{3, 3k + 1}$. -/
theorem disjoint_gapProg_three_mul_add_one (k : ℕ) :
    Disjoint ((Finset.range k).image fun t ↦ 3 * t + 1)
      ((Finset.range (2 * k)).image fun t ↦ 3 * t + 2) := by
  rw [Finset.disjoint_left]; intro x hx1 hx2
  obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp hx1
  obtain ⟨t₂, _, heq⟩ := Finset.mem_image.mp hx2; omega

/-- Residue-progression decomposition of $\mathcal{G}_{3, 3k + 1}$ for all $k \in \mathbb{N}$. -/
theorem pairGapFinset_three_mul_add_one (k : ℕ) :
    AddSubmonoid.pairGapFinset 3 (3 * k + 1) =
      ((Finset.range k).image fun t ↦ 3 * t + 1) ∪
        ((Finset.range (2 * k)).image fun t ↦ 3 * t + 2) := by
  ext n; simp only [AddSubmonoid.mem_pairGapFinset, AddSubmonoid.mem_pairSemigroup_iff,
    Finset.mem_union, Finset.mem_image, Finset.mem_range]
  refine ⟨fun ⟨hlt, hnot⟩ ↦ ?_, ?_⟩
  · rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h0 | h1 | h2
    · exact False.elim (hnot ⟨n / 3, 0, by omega⟩)
    · left; refine ⟨n / 3, ?_, by omega⟩
      by_contra hge; exact hnot ⟨n / 3 - k, 1, by omega⟩
    · right; refine ⟨n / 3, ?_, by omega⟩
      by_contra hge; exact hnot ⟨n / 3 - 2 * k, 2, by omega⟩
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · refine ⟨by omega, ?_⟩; rintro ⟨u, _ | v, huv⟩
      · omega
      · simp only [Nat.add_mul, one_mul] at huv; omega
    · refine ⟨by omega, ?_⟩; rintro ⟨u, _ | _ | v, huv⟩
      · omega
      · omega
      · simp only [Nat.add_mul, one_mul] at huv; omega

/-- Support condition on $\mathbb{Z}^{\mathcal{G}_{3,b}}$: `n t = 0` outside
`AddSubmonoid.pairGapFinset 3 b`. -/
def IsSupportedOnGaps3 (b : ℕ) (n : ℤ → ℤ) : Prop :=
  ∀ t : ℤ, (∀ g ∈ AddSubmonoid.pairGapFinset 3 b, t ≠ (g : ℤ)) → n t = 0

@[simp, grind =] theorem isSupportedOnGaps3_iff {b : ℕ} {n : ℤ → ℤ} :
    IsSupportedOnGaps3 b n ↔
      ∀ t : ℤ, (∀ g ∈ AddSubmonoid.pairGapFinset 3 b, t ≠ (g : ℤ)) → n t = 0 := by rfl

/-- Fixed-boundary condition for $a = 3$ with 0-indexed `r : Fin k → ℤ` (`r j` represents
$r_{j + 1}$ at gap index $2b - 3(j + 1)$). -/
def HasFixedBoundary3 (b k : ℕ) (r : Fin k → ℤ) (n : ℤ → ℤ) : Prop :=
  IsSupportedOnGaps3 b n ∧ ∀ j : Fin k, n (2 * (b : ℤ) - 3 * ((j : ℕ) + 1)) = r j

@[simp, grind =] theorem hasFixedBoundary3_iff {b k : ℕ} {r : Fin k → ℤ} {n : ℤ → ℤ} :
    HasFixedBoundary3 b k r n ↔
      IsSupportedOnGaps3 b n ∧ ∀ j : Fin k, n (2 * (b : ℤ) - 3 * ((j : ℕ) + 1)) = r j := by rfl

/-- Predecessor extension $a_{i - 1}$ for 0-indexed `a : Fin ℓ → ℤ` with $a_0 = s$. -/
def extAPrev {ℓ : ℕ} (s : ℤ) (a : Fin ℓ → ℤ) (i : Fin ℓ) : ℤ :=
  if (i : ℕ) = 0 then s else a ⟨(i : ℕ) - 1, by omega⟩

theorem extAPrev_def {ℓ : ℕ} (s : ℤ) (a : Fin ℓ → ℤ) (i : Fin ℓ) :
    extAPrev s a i = if (i : ℕ) = 0 then s else a ⟨(i : ℕ) - 1, by omega⟩ := by rfl

@[simp, grind =] theorem extAPrev_mk_zero {ℓ : ℕ} (hℓ : 0 < ℓ) (s : ℤ) (a : Fin ℓ → ℤ) :
    extAPrev s a ⟨0, hℓ⟩ = s := by simp [extAPrev_def]

@[simp, grind =] theorem extAPrev_mk_succ {ℓ : ℕ} (m : ℕ) (hm : m + 1 < ℓ) (s : ℤ)
    (a : Fin ℓ → ℤ) : extAPrev s a ⟨m + 1, hm⟩ = a ⟨m, by omega⟩ := by simp [extAPrev_def]

theorem extAPrev_zero {ℓ : ℕ} (s : ℤ) (a : Fin ℓ → ℤ) {i : Fin ℓ} (hi : (i : ℕ) = 0) :
    extAPrev s a i = s := by simp [extAPrev_def, hi]

theorem extAPrev_of_ne_zero {ℓ : ℕ} (s : ℤ) (a : Fin ℓ → ℤ) {i : Fin ℓ} (hi : (i : ℕ) ≠ 0) :
    extAPrev s a i = a ⟨(i : ℕ) - 1, by omega⟩ := by simp [extAPrev_def, hi]

/-- Successor extension $a_{i + 1}$ for 0-indexed `a : Fin ℓ → ℤ` with $a_{\ell + 1} = 0$. -/
def extANext {ℓ : ℕ} (a : Fin ℓ → ℤ) (i : Fin ℓ) : ℤ :=
  if h : (i : ℕ) + 1 < ℓ then a ⟨(i : ℕ) + 1, h⟩ else 0

theorem extANext_def {ℓ : ℕ} (a : Fin ℓ → ℤ) (i : Fin ℓ) :
    extANext a i = if h : (i : ℕ) + 1 < ℓ then a ⟨(i : ℕ) + 1, h⟩ else 0 := by rfl

theorem extANext_of_lt {ℓ : ℕ} (a : Fin ℓ → ℤ) {i : Fin ℓ} (hi : (i : ℕ) + 1 < ℓ) :
    extANext a i = a ⟨(i : ℕ) + 1, hi⟩ := by simp [extANext_def, hi]

theorem extANext_of_ge {ℓ : ℕ} (a : Fin ℓ → ℤ) {i : Fin ℓ} (hi : ℓ ≤ (i : ℕ) + 1) :
    extANext a i = 0 := by rw [extANext_def, dite_eq_right_iff]; intro hlt; omega

/-- Successor extension $z_{i + 1}$ for 0-indexed `z : Fin ℓ → ℤ` with $z_{\ell + 1} = 0$. -/
def extZNext {ℓ : ℕ} (z : Fin ℓ → ℤ) (i : Fin ℓ) : ℤ :=
  if h : (i : ℕ) + 1 < ℓ then z ⟨(i : ℕ) + 1, h⟩ else 0

theorem extZNext_def {ℓ : ℕ} (z : Fin ℓ → ℤ) (i : Fin ℓ) :
    extZNext z i = if h : (i : ℕ) + 1 < ℓ then z ⟨(i : ℕ) + 1, h⟩ else 0 := by rfl

theorem extZNext_of_lt {ℓ : ℕ} (z : Fin ℓ → ℤ) {i : Fin ℓ} (hi : (i : ℕ) + 1 < ℓ) :
    extZNext z i = z ⟨(i : ℕ) + 1, hi⟩ := by simp [extZNext_def, hi]

theorem extZNext_of_ge {ℓ : ℕ} (z : Fin ℓ → ℤ) {i : Fin ℓ} (hi : ℓ ≤ (i : ℕ) + 1) :
    extZNext z i = 0 := by rw [extZNext_def, dite_eq_right_iff]; intro hlt; omega

/-- Minus-class quadratic exponent $E^-(a, z)$ on 0-indexed `r a z : Fin ℓ → ℤ` ($a_0 = s$). -/
def expMinus {ℓ : ℕ} (r : Fin ℓ → ℤ) (s : ℤ) (a z : Fin ℓ → ℤ) : ℤ :=
  ∑ i : Fin ℓ, ((a i) ^ 2 + (z i) ^ 2 + a i * z i + z i * extAPrev s a i - r i * (a i + z i))

theorem expMinus_def {ℓ : ℕ} (r : Fin ℓ → ℤ) (s : ℤ) (a z : Fin ℓ → ℤ) :
    expMinus r s a z = ∑ i : Fin ℓ,
      ((a i) ^ 2 + (z i) ^ 2 + a i * z i + z i * extAPrev s a i - r i * (a i + z i)) := by rfl

/-- Plus-class quadratic exponent $E^+(a, z)$ on 0-indexed tuples `r a z : Fin ℓ → ℤ`. -/
def expPlus {ℓ : ℕ} (r : Fin ℓ → ℤ) (a z : Fin ℓ → ℤ) : ℤ :=
  ∑ i : Fin ℓ, ((a i) ^ 2 + (z i) ^ 2 + a i * z i + extANext a i * z i - r i * (extANext a i + z i))

theorem expPlus_def {ℓ : ℕ} (r : Fin ℓ → ℤ) (a z : Fin ℓ → ℤ) :
    expPlus r a z = ∑ i : Fin ℓ,
      ((a i) ^ 2 + (z i) ^ 2 + a i * z i + extANext a i * z i - r i * (extANext a i + z i)) := by
  rfl

/-- Free $A$-coordinates $a_i = n_{3(k - i) - 2}$ (`i : Fin (k - 1)`) for $b = 3k - 1$. -/
def coordsAMinus (k : ℕ) (n : ℤ → ℤ) : Fin (k - 1) → ℤ :=
  fun i ↦ n (3 * ((k : ℤ) - ((i : ℕ) + 1)) - 2)

theorem coordsAMinus_def (k : ℕ) (n : ℤ → ℤ) :
    coordsAMinus k n = fun i : Fin (k - 1) ↦ n (3 * ((k : ℤ) - ((i : ℕ) + 1)) - 2) := by rfl

@[simp, grind =] theorem coordsAMinus_apply (k : ℕ) (n : ℤ → ℤ) (i : Fin (k - 1)) :
    coordsAMinus k n i = n (3 * ((k : ℤ) - ((i : ℕ) + 1)) - 2) := by rfl

/-- Free $Z$-coordinates $z_i = n_{3(k - i) - 1}$ (`i : Fin (k - 1)`) for $b = 3k - 1$. -/
def coordsZMinus (k : ℕ) (n : ℤ → ℤ) : Fin (k - 1) → ℤ :=
  fun i ↦ n (3 * ((k : ℤ) - ((i : ℕ) + 1)) - 1)

theorem coordsZMinus_def (k : ℕ) (n : ℤ → ℤ) :
    coordsZMinus k n = fun i : Fin (k - 1) ↦ n (3 * ((k : ℤ) - ((i : ℕ) + 1)) - 1) := by rfl

@[simp, grind =] theorem coordsZMinus_apply (k : ℕ) (n : ℤ → ℤ) (i : Fin (k - 1)) :
    coordsZMinus k n i = n (3 * ((k : ℤ) - ((i : ℕ) + 1)) - 1) := by rfl

/-- Inverse reconstruction of `n : ℤ → ℤ` for $b = 3k - 1$ from `(r, a, z)`. -/
def buildGapVecMinus (k : ℕ) (r : Fin k → ℤ) (a z : Fin (k - 1) → ℤ) (t : ℤ) : ℤ :=
  if 0 ≤ t then
    let q := (t / 3).toNat
    if t % 3 = 1 then
      if hq1 : q < k - 1 then a ⟨k - 2 - q, by omega⟩
      else if hq2 : q < 2 * k - 1 then r ⟨2 * k - 2 - q, by omega⟩ else 0
    else if t % 3 = 2 then if hq : q < k - 1 then z ⟨k - 2 - q, by omega⟩ else 0 else 0
  else 0

theorem buildGapVecMinus_def (k : ℕ) (r : Fin k → ℤ) (a z : Fin (k - 1) → ℤ) (t : ℤ) :
    buildGapVecMinus k r a z t =
      if 0 ≤ t then
        let q := (t / 3).toNat
        if t % 3 = 1 then
          if hq1 : q < k - 1 then a ⟨k - 2 - q, by omega⟩
          else if hq2 : q < 2 * k - 1 then r ⟨2 * k - 2 - q, by omega⟩ else 0
        else if t % 3 = 2 then if hq : q < k - 1 then z ⟨k - 2 - q, by omega⟩ else 0 else 0
      else 0 := by rfl

/-- `buildGapVecMinus k r a z` satisfies `HasFixedBoundary3 (3 * k - 1) k r` when `1 ≤ k`. -/
theorem hasFixedBoundary3_buildGapVecMinus {k : ℕ} (hk : 1 ≤ k) (r : Fin k → ℤ)
    (a z : Fin (k - 1) → ℤ) :
    HasFixedBoundary3 (3 * k - 1) k r (buildGapVecMinus k r a z) := by
  refine ⟨fun t ht ↦ ?_, fun j ↦ ?_⟩
  · rw [buildGapVecMinus_def]; dsimp only
    split_ifs with h0 hrem1 hq1 hq2 hrem2 hq3
    · exact False.elim <| ht (3 * (t / 3).toNat + 1) (by
        rw [pairGapFinset_three_mul_sub_one hk, Finset.mem_union]
        exact Or.inl (Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (by omega), rfl⟩)) (by omega)
    · exact False.elim <| ht (3 * (t / 3).toNat + 1) (by
        rw [pairGapFinset_three_mul_sub_one hk, Finset.mem_union]
        exact Or.inl (Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr hq2, rfl⟩)) (by omega)
    · rfl
    · exact False.elim <| ht (3 * (t / 3).toNat + 2) (by
        rw [pairGapFinset_three_mul_sub_one hk, Finset.mem_union]
        exact Or.inr (Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr hq3, rfl⟩)) (by omega)
    · rfl
    · rfl
    · rfl
  · rw [buildGapVecMinus_def]; have := j.2; dsimp only
    split_ifs <;> first | omega | (congr 1; ext; dsimp; omega)

@[simp, grind =] theorem coordsAMinus_buildGapVecMinus (k : ℕ) (r : Fin k → ℤ)
    (a z : Fin (k - 1) → ℤ) : coordsAMinus k (buildGapVecMinus k r a z) = a := by
  ext i; rw [coordsAMinus_apply, buildGapVecMinus_def]; have := i.2; dsimp only
  split_ifs <;> first | omega | (congr 1; ext; dsimp; omega)

@[simp, grind =] theorem coordsZMinus_buildGapVecMinus (k : ℕ) (r : Fin k → ℤ)
    (a z : Fin (k - 1) → ℤ) : coordsZMinus k (buildGapVecMinus k r a z) = z := by
  ext i; rw [coordsZMinus_apply, buildGapVecMinus_def]; have := i.2; dsimp only
  split_ifs <;> first | omega | (congr 1; ext; dsimp; omega)

/-- Reconstruction identity for $b = 3k - 1$ (`1 ≤ k`). -/
theorem buildGapVecMinus_coords {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℤ} {n : ℤ → ℤ}
    (hn : HasFixedBoundary3 (3 * k - 1) k r n) :
    buildGapVecMinus k r (coordsAMinus k n) (coordsZMinus k n) = n := by
  ext t; rw [buildGapVecMinus_def]; dsimp only
  have hnot (hb : t < 0 ∨ t % 3 = 0 ∨ (t % 3 = 1 ∧ 2 * k - 1 ≤ (t / 3).toNat) ∨
      (t % 3 = 2 ∧ k - 1 ≤ (t / 3).toNat)) : 0 = n t :=
    (hn.1 t fun g hg ↦ by
      rw [pairGapFinset_three_mul_sub_one hk, Finset.mem_union, Finset.mem_image,
        Finset.mem_image] at hg
      rcases hg with (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) <;> (rw [Finset.mem_range] at hm; omega)).symm
  split_ifs with h0 hrem1 hq1 hq2 hrem2 hq3
  · rw [coordsAMinus_apply]; congr 1; dsimp; omega
  · rw [← hn.2 ⟨2 * k - 2 - (t / 3).toNat, by omega⟩]; congr 1; dsimp; omega
  · exact hnot (Or.inr (Or.inr (Or.inl ⟨hrem1, by omega⟩)))
  · rw [coordsZMinus_apply]; congr 1; dsimp; omega
  · exact hnot (Or.inr (Or.inr (Or.inr ⟨hrem2, by omega⟩)))
  · exact hnot (Or.inr (Or.inl (by omega)))
  · exact hnot (Or.inl (by omega))

/-- Bijection between fixed-boundary vectors for $b = 3k - 1$ (`1 ≤ k`) and free coordinates. -/
def fixedBoundaryMinusEquiv {k : ℕ} (hk : 1 ≤ k) (r : Fin k → ℤ) :
    {n : ℤ → ℤ // HasFixedBoundary3 (3 * k - 1) k r n} ≃
      (Fin (k - 1) → ℤ) × (Fin (k - 1) → ℤ) where
  toFun n := (coordsAMinus k n.1, coordsZMinus k n.1)
  invFun p := ⟨buildGapVecMinus k r p.1 p.2, hasFixedBoundary3_buildGapVecMinus hk r p.1 p.2⟩
  left_inv n := Subtype.ext (buildGapVecMinus_coords hk n.2)
  right_inv p := Prod.ext (coordsAMinus_buildGapVecMinus k r p.1 p.2)
    (coordsZMinus_buildGapVecMinus k r p.1 p.2)

/-- Free $A$-coordinates $a_i = n_{3(k - i) + 2}$ (`i : Fin k`) for $b = 3k + 1$. -/
def coordsAPlus (k : ℕ) (n : ℤ → ℤ) : Fin k → ℤ :=
  fun i ↦ n (3 * ((k : ℤ) - ((i : ℕ) + 1)) + 2)

theorem coordsAPlus_def (k : ℕ) (n : ℤ → ℤ) :
    coordsAPlus k n = fun i : Fin k ↦ n (3 * ((k : ℤ) - ((i : ℕ) + 1)) + 2) := by rfl

@[simp, grind =] theorem coordsAPlus_apply (k : ℕ) (n : ℤ → ℤ) (i : Fin k) :
    coordsAPlus k n i = n (3 * ((k : ℤ) - ((i : ℕ) + 1)) + 2) := by rfl

/-- Free $Z$-coordinates $z_i = n_{3(k - i) + 1}$ (`i : Fin k`) for $b = 3k + 1$. -/
def coordsZPlus (k : ℕ) (n : ℤ → ℤ) : Fin k → ℤ :=
  fun i ↦ n (3 * ((k : ℤ) - ((i : ℕ) + 1)) + 1)

theorem coordsZPlus_def (k : ℕ) (n : ℤ → ℤ) :
    coordsZPlus k n = fun i : Fin k ↦ n (3 * ((k : ℤ) - ((i : ℕ) + 1)) + 1) := by rfl

@[simp, grind =] theorem coordsZPlus_apply (k : ℕ) (n : ℤ → ℤ) (i : Fin k) :
    coordsZPlus k n i = n (3 * ((k : ℤ) - ((i : ℕ) + 1)) + 1) := by rfl

/-- Inverse reconstruction of `n : ℤ → ℤ` for $b = 3k + 1$ from `(r, a, z)`. -/
def buildGapVecPlus (k : ℕ) (r a z : Fin k → ℤ) (t : ℤ) : ℤ :=
  if 0 ≤ t then
    let q := (t / 3).toNat
    if t % 3 = 1 then if hq : q < k then z ⟨k - 1 - q, by omega⟩ else 0
    else if t % 3 = 2 then
      if hq1 : q < k then a ⟨k - 1 - q, by omega⟩
      else if hq2 : q < 2 * k then r ⟨2 * k - 1 - q, by omega⟩ else 0
    else 0
  else 0

theorem buildGapVecPlus_def (k : ℕ) (r a z : Fin k → ℤ) (t : ℤ) :
    buildGapVecPlus k r a z t =
      if 0 ≤ t then
        let q := (t / 3).toNat
        if t % 3 = 1 then if hq : q < k then z ⟨k - 1 - q, by omega⟩ else 0
        else if t % 3 = 2 then
          if hq1 : q < k then a ⟨k - 1 - q, by omega⟩
          else if hq2 : q < 2 * k then r ⟨2 * k - 1 - q, by omega⟩ else 0
        else 0
      else 0 := by rfl

/-- `buildGapVecPlus k r a z` satisfies `HasFixedBoundary3 (3 * k + 1) k r` for all `k : ℕ`. -/
theorem hasFixedBoundary3_buildGapVecPlus (k : ℕ) (r a z : Fin k → ℤ) :
    HasFixedBoundary3 (3 * k + 1) k r (buildGapVecPlus k r a z) := by
  refine ⟨fun t ht ↦ ?_, fun j ↦ ?_⟩
  · rw [buildGapVecPlus_def]; dsimp only
    split_ifs with h0 hrem1 hq1 hrem2 hq2 hq3
    · exact False.elim <| ht (3 * (t / 3).toNat + 1) (by
        rw [pairGapFinset_three_mul_add_one, Finset.mem_union]
        exact Or.inl (Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr hq1, rfl⟩)) (by omega)
    · rfl
    · exact False.elim <| ht (3 * (t / 3).toNat + 2) (by
        rw [pairGapFinset_three_mul_add_one, Finset.mem_union]
        exact Or.inr (Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (by omega), rfl⟩)) (by omega)
    · exact False.elim <| ht (3 * (t / 3).toNat + 2) (by
        rw [pairGapFinset_three_mul_add_one, Finset.mem_union]
        exact Or.inr (Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr hq3, rfl⟩)) (by omega)
    · rfl
    · rfl
    · rfl
  · rw [buildGapVecPlus_def]; have := j.2; dsimp only
    split_ifs <;> first | omega | (congr 1; ext; dsimp; omega)

@[simp, grind =] theorem coordsAPlus_buildGapVecPlus (k : ℕ) (r a z : Fin k → ℤ) :
    coordsAPlus k (buildGapVecPlus k r a z) = a := by
  ext i; rw [coordsAPlus_apply, buildGapVecPlus_def]; have := i.2; dsimp only
  split_ifs <;> first | omega | (congr 1; ext; dsimp; omega)

@[simp, grind =] theorem coordsZPlus_buildGapVecPlus (k : ℕ) (r a z : Fin k → ℤ) :
    coordsZPlus k (buildGapVecPlus k r a z) = z := by
  ext i; rw [coordsZPlus_apply, buildGapVecPlus_def]; have := i.2; dsimp only
  split_ifs <;> first | omega | (congr 1; ext; dsimp; omega)

/-- Reconstruction identity for $b = 3k + 1$. -/
theorem buildGapVecPlus_coords {k : ℕ} {r : Fin k → ℤ} {n : ℤ → ℤ}
    (hn : HasFixedBoundary3 (3 * k + 1) k r n) :
    buildGapVecPlus k r (coordsAPlus k n) (coordsZPlus k n) = n := by
  ext t; rw [buildGapVecPlus_def]; dsimp only
  have hnot (hb : t < 0 ∨ t % 3 = 0 ∨ (t % 3 = 1 ∧ k ≤ (t / 3).toNat) ∨
      (t % 3 = 2 ∧ 2 * k ≤ (t / 3).toNat)) : 0 = n t :=
    (hn.1 t fun g hg ↦ by
      rw [pairGapFinset_three_mul_add_one, Finset.mem_union, Finset.mem_image,
        Finset.mem_image] at hg
      rcases hg with (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) <;> (rw [Finset.mem_range] at hm; omega)).symm
  split_ifs with h0 hrem1 hq1 hrem2 hq2 hq3
  · rw [coordsZPlus_apply]; congr 1; dsimp; omega
  · exact hnot (Or.inr (Or.inr (Or.inl ⟨hrem1, by omega⟩)))
  · rw [coordsAPlus_apply]; congr 1; dsimp; omega
  · rw [← hn.2 ⟨2 * k - 1 - (t / 3).toNat, by omega⟩]; congr 1; dsimp; omega
  · exact hnot (Or.inr (Or.inr (Or.inr ⟨hrem2, by omega⟩)))
  · exact hnot (Or.inr (Or.inl (by omega)))
  · exact hnot (Or.inl (by omega))

/-- Bijection between fixed-boundary vectors for $b = 3k + 1$ and free coordinate pairs. -/
def fixedBoundaryPlusEquiv (k : ℕ) (r : Fin k → ℤ) :
    {n : ℤ → ℤ // HasFixedBoundary3 (3 * k + 1) k r n} ≃ (Fin k → ℤ) × (Fin k → ℤ) where
  toFun n := (coordsAPlus k n.1, coordsZPlus k n.1)
  invFun p := ⟨buildGapVecPlus k r p.1 p.2, hasFixedBoundary3_buildGapVecPlus k r p.1 p.2⟩
  left_inv n := Subtype.ext (buildGapVecPlus_coords n.2)
  right_inv p := Prod.ext (coordsAPlus_buildGapVecPlus k r p.1 p.2)
    (coordsZPlus_buildGapVecPlus k r p.1 p.2)

private lemma sum_rev_Ico (a m : ℕ) (F : ℕ → ℤ) :
    (∑ t ∈ Finset.Ico a (a + m), F t) = ∑ i : Fin m, F (a + m - 1 - i.1) :=
  Finset.sum_bij (fun t ht ↦ ⟨a + m - 1 - t, by rw [Finset.mem_Ico] at ht; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun t₁ ht₁ t₂ ht₂ h ↦ by
      have h' := congrArg Fin.val h; dsimp at h'; rw [Finset.mem_Ico] at ht₁ ht₂; omega)
    (fun i _ ↦ ⟨a + m - 1 - i.1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by ext; dsimp; omega⟩)
    (fun t ht ↦ by rw [Finset.mem_Ico] at ht; dsimp; congr 1; omega)

private lemma sum_rev_range (m : ℕ) (F : ℕ → ℤ) :
    (∑ t ∈ Finset.range m, F t) = ∑ i : Fin m, F (m - 1 - i.1) := by
  simpa [Nat.zero_add] using sum_rev_Ico 0 m F

private lemma sum_pairGapFinset_three_mul_sub_one {k : ℕ} (hk : 1 ≤ k) (F : ℕ → ℤ) :
    ∑ g ∈ AddSubmonoid.pairGapFinset 3 (3 * k - 1), F g =
      (∑ j : Fin k, F (3 * (2 * k - 2 - j.1) + 1)) +
        (∑ i : Fin (k - 1), F (3 * (k - 2 - i.1) + 1)) +
        (∑ i : Fin (k - 1), F (3 * (k - 2 - i.1) + 2)) := by
  rw [pairGapFinset_three_mul_sub_one hk, Finset.sum_union (disjoint_gapProg_three_mul_sub_one k),
    Finset.sum_image fun _ _ _ _ h ↦ by omega, Finset.sum_image fun _ _ _ _ h ↦ by omega]
  have hsplit : Finset.range (2 * k - 1) =
      Finset.range (k - 1) ∪ Finset.Ico (k - 1) (k - 1 + k) := by
    ext t; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (k - 1)) (Finset.Ico (k - 1) (k - 1 + k)) := by
    rw [Finset.disjoint_left]; intro t ht1 ht2
    rw [Finset.mem_range] at ht1; rw [Finset.mem_Ico] at ht2; omega
  rw [hsplit, Finset.sum_union hdisj, sum_rev_range (k - 1) (fun t ↦ F (3 * t + 1)),
    sum_rev_Ico (k - 1) k (fun t ↦ F (3 * t + 1)),
    sum_rev_range (k - 1) (fun t ↦ F (3 * t + 2)),
    show k - 1 - 1 = k - 2 by omega, show k - 1 + k - 1 = 2 * k - 2 by omega]; ring

private lemma sum_pairGapFinset_three_mul_add_one (k : ℕ) (F : ℕ → ℤ) :
    ∑ g ∈ AddSubmonoid.pairGapFinset 3 (3 * k + 1), F g =
      (∑ j : Fin k, F (3 * (2 * k - 1 - j.1) + 2)) +
        (∑ i : Fin k, F (3 * (k - 1 - i.1) + 2)) +
        (∑ i : Fin k, F (3 * (k - 1 - i.1) + 1)) := by
  rw [pairGapFinset_three_mul_add_one, Finset.sum_union (disjoint_gapProg_three_mul_add_one k),
    Finset.sum_image fun _ _ _ _ h ↦ by omega, Finset.sum_image fun _ _ _ _ h ↦ by omega]
  have hsplit : Finset.range (2 * k) = Finset.range k ∪ Finset.Ico k (k + k) := by
    ext t; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range k) (Finset.Ico k (k + k)) := by
    rw [Finset.disjoint_left]; intro t ht1 ht2
    rw [Finset.mem_range] at ht1; rw [Finset.mem_Ico] at ht2; omega
  rw [hsplit, Finset.sum_union hdisj, sum_rev_range k (fun t ↦ F (3 * t + 1)),
    sum_rev_range k (fun t ↦ F (3 * t + 2)), sum_rev_Ico k k (fun t ↦ F (3 * t + 2)),
    show k + k - 1 = 2 * k - 1 by omega]; ring

private lemma sum_diag_semigroupU_three {b L m d : ℕ} (hb : 3 ≤ b) (hmL : m ≤ L + 1)
    (hmb : 3 * m ≤ b + 2) (v : Fin m → ℤ) :
    (∑ i₁ : Fin m, ∑ i₂ : Fin m,
      AddSubmonoid.semigroupU 3 b
        (((3 * (L - i₂.1) + d : ℕ) : ℤ) - ((3 * (L - i₁.1) + d : ℕ) : ℤ)) * v i₁ * v i₂) =
      ∑ i : Fin m, (v i) ^ 2 := by
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Finset.sum_eq_single i₁]
  · rw [sub_self, AddSubmonoid.semigroupU_zero (by decide) (by omega)]; ring
  · intro i₂ _ hi; rw [semigroupU_three hb]
    have := i₁.2; have := i₂.2; have : i₁.1 ≠ i₂.1 := fun h ↦ hi (Fin.ext h.symm)
    split_ifs <;> [omega; omega; ring]
  · intro h; exact False.elim (h (Finset.mem_univ i₁))

private lemma sum_zero_semigroupU_three {b m₁ m₂ : ℕ} (hb : 3 ≤ b) (f : Fin m₁ → ℤ)
    (g : Fin m₂ → ℤ) (u : Fin m₁ → ℤ) (v : Fin m₂ → ℤ)
    (h0 : ∀ i j, ¬ ((0 ≤ g j - f i ∧ g j - f i ≤ 2) ∨
      ((b : ℤ) ≤ g j - f i ∧ g j - f i ≤ (b : ℤ) + 2))) :
    (∑ i : Fin m₁, ∑ j : Fin m₂, AddSubmonoid.semigroupU 3 b (g j - f i) * u i * v j) = 0 :=
  Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
    have := h0 i j; rw [semigroupU_three hb]; split_ifs <;> [tauto; tauto; ring]

private lemma sum_single_pos_semigroupU_three {b m : ℕ} (hb : 3 ≤ b) (x : ℤ) (g : Fin m → ℤ)
    (c : ℤ) (v : Fin m → ℤ) (j₀ : Fin m) (hhit : 0 ≤ g j₀ - x ∧ g j₀ - x ≤ 2)
    (hoff : ∀ j : Fin m, j ≠ j₀ → ¬ ((0 ≤ g j - x ∧ g j - x ≤ 2) ∨
      ((b : ℤ) ≤ g j - x ∧ g j - x ≤ (b : ℤ) + 2))) :
    (∑ j : Fin m, AddSubmonoid.semigroupU 3 b (g j - x) * c * v j) = c * v j₀ := by
  rw [Finset.sum_eq_single j₀]
  · rw [semigroupU_three hb, ite_eq_left_iff.mpr fun h ↦ absurd hhit h]; ring
  · intro j _ hj; have := hoff j hj; rw [semigroupU_three hb]; split_ifs <;> [tauto; tauto; ring]
  · intro h; exact False.elim (h (Finset.mem_univ j₀))

private lemma sum_single_neg_semigroupU_three {b m : ℕ} (hb : 3 ≤ b) (x : ℤ) (g : Fin m → ℤ)
    (c : ℤ) (v : Fin m → ℤ) (j₀ : Fin m) (hhit : (b : ℤ) ≤ g j₀ - x ∧ g j₀ - x ≤ (b : ℤ) + 2)
    (hoff : ∀ j : Fin m, j ≠ j₀ → ¬ ((0 ≤ g j - x ∧ g j - x ≤ 2) ∨
      ((b : ℤ) ≤ g j - x ∧ g j - x ≤ (b : ℤ) + 2))) :
    (∑ j : Fin m, AddSubmonoid.semigroupU 3 b (g j - x) * c * v j) = -(v j₀ * c) := by
  rw [Finset.sum_eq_single j₀]
  · rw [semigroupU_three hb]; split_ifs <;> first | omega | ring
  · intro j _ hj; have := hoff j hj; rw [semigroupU_three hb]; split_ifs <;> [tauto; tauto; ring]
  · intro h; exact False.elim (h (Finset.mem_univ j₀))

/-- **Lemma 3.2(1)** (`\eqref{eq:Qminus}`): for $b = 3k - 1$ with $k \ge 2$ and any
fixed-boundary vector `n`, $Q_{3, 3k - 1}(n) = \sum_{j = 1}^k r_j^2 + E^-(a, z)$. -/
theorem semigroupQuadForm_three_mul_sub_one {k : ℕ} (hk : 2 ≤ k) {r : Fin k → ℤ} {n : ℤ → ℤ}
    (hn : HasFixedBoundary3 (3 * k - 1) k r n) :
    AddSubmonoid.semigroupQuadForm 3 (3 * k - 1) n =
      (∑ j : Fin k, (r j) ^ 2) +
        expMinus (fun i : Fin (k - 1) ↦ r ⟨i.1, by omega⟩) (r ⟨k - 1, by omega⟩)
          (coordsAMinus k n) (coordsZMinus k n) := by
  have hk1 : 1 ≤ k := by omega
  set a := coordsAMinus k n; set z := coordsZMinus k n
  have hnR (j : Fin k) : n ((3 * (2 * k - 2 - j.1) + 1 : ℕ) : ℤ) = r j := by
    rw [show ((3 * (2 * k - 2 - j.1) + 1 : ℕ) : ℤ) =
      2 * ((3 * k - 1 : ℕ) : ℤ) - 3 * ((j : ℕ) + 1) by have := j.2; omega, hn.2 j]
  have hnA (i : Fin (k - 1)) : n ((3 * (k - 2 - i.1) + 1 : ℕ) : ℤ) = a i := by
    change _ = n (3 * ((k : ℤ) - ((i : ℕ) + 1)) - 2); congr 1; have := i.2; omega
  have hnZ (i : Fin (k - 1)) : n ((3 * (k - 2 - i.1) + 2 : ℕ) : ℤ) = z i := by
    change _ = n (3 * ((k : ℤ) - ((i : ℕ) + 1)) - 1); congr 1; have := i.2; omega
  rw [AddSubmonoid.semigroupQuadForm_def, sum_pairGapFinset_three_mul_sub_one hk1]
  simp_rw [sum_pairGapFinset_three_mul_sub_one hk1, Finset.sum_add_distrib, hnR, hnA, hnZ]
  set b := 3 * k - 1; have hb3 : 3 ≤ b := by omega
  have hRA := sum_zero_semigroupU_three hb3 (fun j : Fin k ↦ ((3 * (2 * k - 2 - j.1) + 1 : ℕ) : ℤ))
    (fun i : Fin (k - 1) ↦ ((3 * (k - 2 - i.1) + 1 : ℕ) : ℤ)) r a fun j i ↦ by
      have := j.2; have := i.2; omega
  have hRZ := sum_zero_semigroupU_three hb3 (fun j : Fin k ↦ ((3 * (2 * k - 2 - j.1) + 1 : ℕ) : ℤ))
    (fun i : Fin (k - 1) ↦ ((3 * (k - 2 - i.1) + 2 : ℕ) : ℤ)) r z fun j i ↦ by
      have := j.2; have := i.2; omega
  have hAZ : (∑ i₁ : Fin (k - 1), ∑ i₂ : Fin (k - 1),
      AddSubmonoid.semigroupU 3 b
        (((3 * (k - 2 - i₂.1) + 2 : ℕ) : ℤ) - ((3 * (k - 2 - i₁.1) + 1 : ℕ) : ℤ)) *
        a i₁ * z i₂) = ∑ i : Fin (k - 1), a i * z i :=
    Finset.sum_congr rfl fun i₁ _ ↦ sum_single_pos_semigroupU_three hb3 _
      (fun i₂ : Fin (k - 1) ↦ ((3 * (k - 2 - i₂.1) + 2 : ℕ) : ℤ)) (a i₁) z i₁
      (by have := i₁.2; omega) fun i₂ hi ↦ by
        have := i₁.2; have := i₂.2; have : i₁.1 ≠ i₂.1 := fun h ↦ hi (Fin.ext h.symm); omega
  have hAR : (∑ i : Fin (k - 1), ∑ j : Fin k,
      AddSubmonoid.semigroupU 3 b
        (((3 * (2 * k - 2 - j.1) + 1 : ℕ) : ℤ) - ((3 * (k - 2 - i.1) + 1 : ℕ) : ℤ)) *
        a i * r j) = ∑ i : Fin (k - 1), -(r ⟨i.1, by omega⟩ * a i) :=
    Finset.sum_congr rfl fun i _ ↦ sum_single_neg_semigroupU_three hb3 _
      (fun j : Fin k ↦ ((3 * (2 * k - 2 - j.1) + 1 : ℕ) : ℤ)) (a i) r ⟨i.1, by omega⟩
      (by dsimp; have := i.2; omega) fun j hj ↦ by
        have := i.2; have := j.2; have : j.1 ≠ i.1 := fun h ↦ hj (Fin.ext h); omega
  have hZR_ZA : (∑ i : Fin (k - 1), ∑ j : Fin k,
      AddSubmonoid.semigroupU 3 b
        (((3 * (2 * k - 2 - j.1) + 1 : ℕ) : ℤ) - ((3 * (k - 2 - i.1) + 2 : ℕ) : ℤ)) *
        z i * r j) +
      (∑ i₁ : Fin (k - 1), ∑ i₂ : Fin (k - 1),
        AddSubmonoid.semigroupU 3 b
          (((3 * (k - 2 - i₂.1) + 1 : ℕ) : ℤ) - ((3 * (k - 2 - i₁.1) + 2 : ℕ) : ℤ)) *
          z i₁ * a i₂) =
      ∑ i : Fin (k - 1), (z i * extAPrev (r ⟨k - 1, by omega⟩) a i - r ⟨i.1, by omega⟩ * z i) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi0 : i.1 = 0
    · have hZA0 : (∑ i₂ : Fin (k - 1),
          AddSubmonoid.semigroupU 3 b
            (((3 * (k - 2 - i₂.1) + 1 : ℕ) : ℤ) - ((3 * (k - 2 - i.1) + 2 : ℕ) : ℤ)) *
            z i * a i₂) = 0 :=
        Finset.sum_eq_zero fun i₂ _ ↦ by
          rw [semigroupU_three hb3]; have := i₂.2; split_ifs <;> [omega; omega; ring]
      let j₀ : Fin k := ⟨0, by omega⟩; let j_last : Fin k := ⟨k - 1, by omega⟩
      have hne_j : j₀ ≠ j_last := fun h ↦ by
        have := congrArg Fin.val h; dsimp [j₀, j_last] at this; omega
      have hZR0 : (∑ j : Fin k,
          AddSubmonoid.semigroupU 3 b
            (((3 * (2 * k - 2 - j.1) + 1 : ℕ) : ℤ) - ((3 * (k - 2 - i.1) + 2 : ℕ) : ℤ)) *
            z i * r j) = -(r j₀ * z i) + z i * r j_last := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_j.symm, Finset.mem_univ j_last⟩)]
        have hrest : ∑ j ∈ (Finset.univ.erase j₀).erase j_last,
            AddSubmonoid.semigroupU 3 b
              (((3 * (2 * k - 2 - j.1) + 1 : ℕ) : ℤ) - ((3 * (k - 2 - i.1) + 2 : ℕ) : ℤ)) *
              z i * r j = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hj1 : j.1 ≠ k - 1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
            have hj2 : j.1 ≠ 0 :=
              fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h)
            rw [semigroupU_three hb3]; have := j.2; split_ifs <;> [omega; omega; ring]
        rw [hrest, add_zero,
          show AddSubmonoid.semigroupU 3 b
            (((3 * (2 * k - 2 - j₀.1) + 1 : ℕ) : ℤ) - ((3 * (k - 2 - i.1) + 2 : ℕ) : ℤ)) = -1 by
            rw [semigroupU_three hb3]; dsimp [j₀]; split_ifs <;> omega,
          show AddSubmonoid.semigroupU 3 b
            (((3 * (2 * k - 2 - j_last.1) + 1 : ℕ) : ℤ) - ((3 * (k - 2 - i.1) + 2 : ℕ) : ℤ)) = 1 by
            rw [semigroupU_three hb3]; dsimp [j_last]; split_ifs <;> omega]; ring
      rw [hZA0, hZR0, extAPrev_zero _ _ hi0, show (⟨i.1, by omega⟩ : Fin k) = j₀ from Fin.ext hi0]
      ring
    · have hZR_pos := sum_single_neg_semigroupU_three hb3 ((3 * (k - 2 - i.1) + 2 : ℕ) : ℤ)
        (fun j : Fin k ↦ ((3 * (2 * k - 2 - j.1) + 1 : ℕ) : ℤ)) (z i) r ⟨i.1, by omega⟩
        (by dsimp; have := i.2; omega) fun j hj ↦ by
          have := i.2; have := j.2; have : j.1 ≠ i.1 := fun h ↦ hj (Fin.ext h); omega
      have hZA_pos := sum_single_pos_semigroupU_three hb3 ((3 * (k - 2 - i.1) + 2 : ℕ) : ℤ)
        (fun i₂ : Fin (k - 1) ↦ ((3 * (k - 2 - i₂.1) + 1 : ℕ) : ℤ)) (z i) a ⟨i.1 - 1, by omega⟩
        (by dsimp; have := i.2; omega) fun i₂ hi₂ ↦ by
          have := i.2; have := i₂.2; have : i₂.1 ≠ i.1 - 1 := fun h ↦ hi₂ (Fin.ext h); omega
      rw [hZR_pos, hZA_pos, extAPrev_of_ne_zero _ _ hi0]; ring
  rw [sum_diag_semigroupU_three hb3 (by omega) (by omega) r, hRA, hRZ,
    sum_diag_semigroupU_three hb3 (by omega) (by omega) a,
    sum_diag_semigroupU_three hb3 (by omega) (by omega) z, hAZ, hAR, expMinus_def]
  have hlin : ∑ i : Fin (k - 1),
      ((a i) ^ 2 + (z i) ^ 2 + a i * z i +
        z i * extAPrev (r ⟨k - 1, by omega⟩) a i - r ⟨i.1, by omega⟩ * (a i + z i)) =
      (∑ i : Fin (k - 1), (a i) ^ 2) + (∑ i : Fin (k - 1), (z i) ^ 2) +
        (∑ i : Fin (k - 1), a i * z i) + (∑ i : Fin (k - 1), -(r ⟨i.1, by omega⟩ * a i)) +
        ∑ i : Fin (k - 1),
          (z i * extAPrev (r ⟨k - 1, by omega⟩) a i - r ⟨i.1, by omega⟩ * z i) := by
    simp only [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlin, ← hZR_ZA]; ring

/-- **Lemma 3.2(2)** (`\eqref{eq:Qplus}`): for $b = 3k + 1$ with $k \ge 1$ and any
fixed-boundary vector `n`, $Q_{3, 3k + 1}(n) = \sum_{j = 1}^k r_j^2 + E^+(a, z)$. -/
theorem semigroupQuadForm_three_mul_add_one {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℤ} {n : ℤ → ℤ}
    (hn : HasFixedBoundary3 (3 * k + 1) k r n) :
    AddSubmonoid.semigroupQuadForm 3 (3 * k + 1) n =
      (∑ j : Fin k, (r j) ^ 2) + expPlus r (coordsAPlus k n) (coordsZPlus k n) := by
  set a := coordsAPlus k n; set z := coordsZPlus k n
  have hnR (j : Fin k) : n ((3 * (2 * k - 1 - j.1) + 2 : ℕ) : ℤ) = r j := by
    rw [show ((3 * (2 * k - 1 - j.1) + 2 : ℕ) : ℤ) =
      2 * ((3 * k + 1 : ℕ) : ℤ) - 3 * ((j : ℕ) + 1) by have := j.2; omega, hn.2 j]
  have hnA (i : Fin k) : n ((3 * (k - 1 - i.1) + 2 : ℕ) : ℤ) = a i := by
    change _ = n (3 * ((k : ℤ) - ((i : ℕ) + 1)) + 2); congr 1; have := i.2; omega
  have hnZ (i : Fin k) : n ((3 * (k - 1 - i.1) + 1 : ℕ) : ℤ) = z i := by
    change _ = n (3 * ((k : ℤ) - ((i : ℕ) + 1)) + 1); congr 1; have := i.2; omega
  rw [AddSubmonoid.semigroupQuadForm_def, sum_pairGapFinset_three_mul_add_one k]
  simp_rw [sum_pairGapFinset_three_mul_add_one k, Finset.sum_add_distrib, hnR, hnA, hnZ]
  set b := 3 * k + 1; have hb3 : 3 ≤ b := by omega
  have hRA := sum_zero_semigroupU_three hb3 (fun j : Fin k ↦ ((3 * (2 * k - 1 - j.1) + 2 : ℕ) : ℤ))
    (fun i : Fin k ↦ ((3 * (k - 1 - i.1) + 2 : ℕ) : ℤ)) r a fun j i ↦ by
      have := j.2; have := i.2; omega
  have hRZ := sum_zero_semigroupU_three hb3 (fun j : Fin k ↦ ((3 * (2 * k - 1 - j.1) + 2 : ℕ) : ℤ))
    (fun i : Fin k ↦ ((3 * (k - 1 - i.1) + 1 : ℕ) : ℤ)) r z fun j i ↦ by
      have := j.2; have := i.2; omega
  have hZA : (∑ i₁ : Fin k, ∑ i₂ : Fin k,
      AddSubmonoid.semigroupU 3 b
        (((3 * (k - 1 - i₂.1) + 2 : ℕ) : ℤ) - ((3 * (k - 1 - i₁.1) + 1 : ℕ) : ℤ)) *
        z i₁ * a i₂) = ∑ i : Fin k, a i * z i := by
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [mul_comm (a i₁) (z i₁)]
    exact sum_single_pos_semigroupU_three hb3 _
      (fun i₂ : Fin k ↦ ((3 * (k - 1 - i₂.1) + 2 : ℕ) : ℤ)) (z i₁) a i₁
      (by have := i₁.2; omega) fun i₂ hi ↦ by
        have := i₁.2; have := i₂.2; have : i₁.1 ≠ i₂.1 := fun h ↦ hi (Fin.ext h.symm); omega
  have hZR : (∑ i : Fin k, ∑ j : Fin k,
      AddSubmonoid.semigroupU 3 b
        (((3 * (2 * k - 1 - j.1) + 2 : ℕ) : ℤ) - ((3 * (k - 1 - i.1) + 1 : ℕ) : ℤ)) *
        z i * r j) = ∑ i : Fin k, -(r i * z i) :=
    Finset.sum_congr rfl fun i _ ↦ sum_single_neg_semigroupU_three hb3 _
      (fun j : Fin k ↦ ((3 * (2 * k - 1 - j.1) + 2 : ℕ) : ℤ)) (z i) r i
      (by have := i.2; omega) fun j hj ↦ by
        have := i.2; have := j.2; have : j.1 ≠ i.1 := fun h ↦ hj (Fin.ext h); omega
  have hAZ : (∑ i₁ : Fin k, ∑ i₂ : Fin k,
      AddSubmonoid.semigroupU 3 b
        (((3 * (k - 1 - i₂.1) + 1 : ℕ) : ℤ) - ((3 * (k - 1 - i₁.1) + 2 : ℕ) : ℤ)) *
        a i₁ * z i₂) = ∑ i₂ : Fin k, extANext a i₂ * z i₂ := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    by_cases hlt : i₂.1 + 1 < k
    · rw [extANext_of_lt a hlt, mul_comm _ (z i₂)]
      simpa only [sub_zero, mul_assoc, mul_comm (z i₂)] using sum_single_pos_semigroupU_three hb3
        (0 : ℤ) (fun i₁ : Fin k ↦ ((3 * (k - 1 - i₂.1) + 1 : ℕ) : ℤ) -
          ((3 * (k - 1 - i₁.1) + 2 : ℕ) : ℤ)) (z i₂) a ⟨i₂.1 + 1, hlt⟩
        (by dsimp; omega) fun i₁ hi₁ ↦ by
          dsimp; have := i₁.2; have := i₂.2
          have : i₁.1 ≠ i₂.1 + 1 := fun h ↦ hi₁ (Fin.ext h); omega
    · rw [extANext_of_ge a (by omega), zero_mul]
      exact Finset.sum_eq_zero fun i₁ _ ↦ by
        rw [semigroupU_three hb3]; have := i₁.2; have := i₂.2; split_ifs <;> [omega; omega; ring]
  have hAR : (∑ i : Fin k, ∑ j : Fin k,
      AddSubmonoid.semigroupU 3 b
        (((3 * (2 * k - 1 - j.1) + 2 : ℕ) : ℤ) - ((3 * (k - 1 - i.1) + 2 : ℕ) : ℤ)) *
        a i * r j) = ∑ j : Fin k, -(r j * extANext a j) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hlt : j.1 + 1 < k
    · rw [Finset.sum_eq_single ⟨j.1 + 1, hlt⟩, extANext_of_lt a hlt]
      · dsimp only; rw [semigroupU_three hb3]; split_ifs <;> [omega; ring; omega]
      · intro i _ hi; rw [semigroupU_three hb3]
        have := i.2; have := j.2; have : i.1 ≠ j.1 + 1 := fun h ↦ hi (Fin.ext h)
        split_ifs <;> [omega; omega; ring]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · rw [extANext_of_ge a (by omega), mul_zero, neg_zero]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [semigroupU_three hb3]; have := i.2; have := j.2; split_ifs <;> [omega; omega; ring]
  rw [sum_diag_semigroupU_three hb3 (by omega) (by omega) r, hRA, hRZ,
    sum_diag_semigroupU_three hb3 (by omega) (by omega) a,
    sum_diag_semigroupU_three hb3 (by omega) (by omega) z, hZA, hZR, hAZ, hAR, expPlus_def]
  have hlin : ∑ i : Fin k,
      ((a i) ^ 2 + (z i) ^ 2 + a i * z i + extANext a i * z i - r i * (extANext a i + z i)) =
      (∑ i : Fin k, (a i) ^ 2) + (∑ i : Fin k, (z i) ^ 2) + (∑ i : Fin k, a i * z i) +
        (∑ i : Fin k, extANext a i * z i) + (∑ i : Fin k, -(r i * extANext a i)) +
        ∑ i : Fin k, -(r i * z i) := by
    simp only [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlin]; ring

/-! ### Admissible coordinate box and Gaussian product reduction (`\eqref{eq:Baz}`) -/

/-- Admissible coordinate inequalities $s = a_0 \ge a_1 \ge \cdots \ge a_\ell \ge 0$ and
$r_i \ge z_i \ge z_{i + 1}$ on 0-indexed `ℕ`-tuples. -/
def AdmissibleAZ {ℓ : ℕ} (r : Fin ℓ → ℕ) (s : ℕ) (a z : Fin ℓ → ℕ) : Prop :=
  (∀ i : Fin ℓ, a i ≤ if (i : ℕ) = 0 then s else a ⟨(i : ℕ) - 1, by omega⟩) ∧
    ∀ i : Fin ℓ, (if h : (i : ℕ) + 1 < ℓ then z ⟨(i : ℕ) + 1, h⟩ else 0) ≤ z i ∧ z i ≤ r i

@[simp, grind =] theorem admissibleAZ_iff {ℓ : ℕ} {r : Fin ℓ → ℕ} {s : ℕ} {a z : Fin ℓ → ℕ} :
    AdmissibleAZ r s a z ↔
      (∀ i : Fin ℓ, a i ≤ if (i : ℕ) = 0 then s else a ⟨(i : ℕ) - 1, by omega⟩) ∧
        ∀ i : Fin ℓ,
          (if h : (i : ℕ) + 1 < ℓ then z ⟨(i : ℕ) + 1, h⟩ else 0) ≤ z i ∧ z i ≤ r i := by rfl

private lemma apply_le_of_admissibleAZ_left {ℓ : ℕ} {r : Fin ℓ → ℕ} {s : ℕ} {a z : Fin ℓ → ℕ}
    (h : AdmissibleAZ r s a z) : ∀ (m : ℕ) (hm : m < ℓ), a ⟨m, hm⟩ ≤ s
  | 0, hm => by simpa using h.1 ⟨0, hm⟩
  | m + 1, hm => by
    have hstep := h.1 ⟨m + 1, hm⟩
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hstep
    exact hstep.trans (apply_le_of_admissibleAZ_left h m (by omega))

private lemma finite_admissibleAZ {ℓ : ℕ} (r : Fin ℓ → ℕ) (s : ℕ) :
    ({p : (Fin ℓ → ℕ) × (Fin ℓ → ℕ) | AdmissibleAZ r s p.1 p.2}).Finite := by
  let S : Set ((Fin ℓ → ℕ) × (Fin ℓ → ℕ)) := {p | AdmissibleAZ r s p.1 p.2}
  let B : ℕ := max s (Finset.univ.sup r) + 1
  let toBox : S → (Fin ℓ → Fin B) × (Fin ℓ → Fin B) := fun p ↦
    (fun i ↦ ⟨p.1.1 i, Nat.lt_succ_of_le
      ((apply_le_of_admissibleAZ_left p.2 i.1 i.2).trans (le_max_left _ _))⟩,
     fun i ↦ ⟨p.1.2 i, Nat.lt_succ_of_le
      ((p.2.2 i).2.trans ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)))⟩)
  refine @Set.toFinite _ S (Finite.of_injective toBox fun p₁ p₂ heq ↦ Subtype.ext <| Prod.ext ?_ ?_)
  · exact funext fun i ↦ congrArg Fin.val (congrFun (congrArg Prod.fst heq) i)
  · exact funext fun i ↦ congrArg Fin.val (congrFun (congrArg Prod.snd heq) i)

/-- Finite `Finset` of all admissible `(a, z)` coordinate pairs for given `r` and `s`. -/
noncomputable def admissibleAZFinset {ℓ : ℕ} (r : Fin ℓ → ℕ) (s : ℕ) :
    Finset ((Fin ℓ → ℕ) × (Fin ℓ → ℕ)) := (finite_admissibleAZ r s).toFinset

@[simp, grind =] theorem mem_admissibleAZFinset {ℓ : ℕ} {r : Fin ℓ → ℕ} {s : ℕ}
    {p : (Fin ℓ → ℕ) × (Fin ℓ → ℕ)} :
    p ∈ admissibleAZFinset r s ↔ AdmissibleAZ r s p.1 p.2 := by simp [admissibleAZFinset]

/-- Fermionic Gaussian weight $B_{\boldsymbol{r}, s}(\boldsymbol{a}, \boldsymbol{z})$. -/
def fermionicWeightB {R : Type*} [CommRing R] (q : R) {ℓ : ℕ} (r : Fin ℓ → ℕ) (s : ℕ)
    (a z : Fin ℓ → ℕ) : R :=
  ∏ i : Fin ℓ,
    QAnalogue.qBinom q (if (i : ℕ) = 0 then s else a ⟨(i : ℕ) - 1, by omega⟩) (a i) *
      QAnalogue.qBinom q (r i - if h : (i : ℕ) + 1 < ℓ then z ⟨(i : ℕ) + 1, h⟩ else 0)
        (z i - if h : (i : ℕ) + 1 < ℓ then z ⟨(i : ℕ) + 1, h⟩ else 0)

theorem fermionicWeightB_def {R : Type*} [CommRing R] (q : R) {ℓ : ℕ} (r : Fin ℓ → ℕ) (s : ℕ)
    (a z : Fin ℓ → ℕ) :
    fermionicWeightB q r s a z = ∏ i : Fin ℓ,
      QAnalogue.qBinom q (if (i : ℕ) = 0 then s else a ⟨(i : ℕ) - 1, by omega⟩) (a i) *
        QAnalogue.qBinom q (r i - if h : (i : ℕ) + 1 < ℓ then z ⟨(i : ℕ) + 1, h⟩ else 0)
          (z i - if h : (i : ℕ) + 1 < ℓ then z ⟨(i : ℕ) + 1, h⟩ else 0) := by rfl

/-- Integer-coordinate Gaussian weight $B_{\boldsymbol{r}, s}(\boldsymbol{a}, \boldsymbol{z})$. -/
def intFermionicWeightB {R : Type*} [CommRing R] (q : R) {ℓ : ℕ} (r : Fin ℓ → ℤ) (s : ℤ)
    (a z : Fin ℓ → ℤ) : R :=
  ∏ i : Fin ℓ, intQBinom q (extAPrev s a i) (a i) *
    intQBinom q (r i - extZNext z i) (z i - extZNext z i)

theorem intFermionicWeightB_def {R : Type*} [CommRing R] (q : R) {ℓ : ℕ} (r : Fin ℓ → ℤ) (s : ℤ)
    (a z : Fin ℓ → ℤ) :
    intFermionicWeightB q r s a z = ∏ i : Fin ℓ, intQBinom q (extAPrev s a i) (a i) *
      intQBinom q (r i - extZNext z i) (z i - extZNext z i) := by rfl

private lemma nonneg_of_extZNext_le {ℓ : ℕ} {z : Fin ℓ → ℤ} (h : ∀ i : Fin ℓ, extZNext z i ≤ z i) :
    ∀ (d : ℕ) (i : Fin ℓ), ℓ - 1 - i.1 = d → 0 ≤ z i
  | 0, i, hd => by
    have hge : ℓ ≤ (i : ℕ) + 1 := by have := i.2; omega
    simpa [extZNext_of_ge z hge] using h i
  | d + 1, i, hd => by
    by_cases hlt : (i : ℕ) + 1 < ℓ
    · exact (nonneg_of_extZNext_le h d ⟨(i : ℕ) + 1, hlt⟩ (by dsimp; omega)).trans
        (by simpa [extZNext_of_lt z hlt] using h i)
    · have hge : ℓ ≤ (i : ℕ) + 1 := by omega
      simpa [extZNext_of_ge z hge] using h i

/-- Nonvanishing of `intFermionicWeightB` for nonnegative `(r, s)` forces `a, z ≥ 0` and
`AdmissibleAZ r s (a ·.toNat) (z ·.toNat)`. -/
theorem admissibleAZ_of_intFermionicWeightB_ne_zero {R : Type*} [CommRing R] {q : R} {ℓ : ℕ}
    {r : Fin ℓ → ℕ} {s : ℕ} {a z : Fin ℓ → ℤ}
    (hne : intFermionicWeightB q (fun i ↦ (r i : ℤ)) (s : ℤ) a z ≠ 0) :
    (∀ i : Fin ℓ, 0 ≤ a i) ∧ (∀ i : Fin ℓ, 0 ≤ z i) ∧
      AdmissibleAZ r s (fun i ↦ (a i).toNat) (fun i ↦ (z i).toNat) := by
  rw [intFermionicWeightB_def] at hne
  have hfac (i : Fin ℓ) : intQBinom q (extAPrev (s : ℤ) a i) (a i) *
      intQBinom q ((r i : ℤ) - extZNext z i) (z i - extZNext z i) ≠ 0 :=
    fun h0 ↦ hne (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  have ha_ineq (i : Fin ℓ) := nonneg_and_le_of_intQBinom_ne_zero (left_ne_zero_of_mul (hfac i))
  have hz_ineq (i : Fin ℓ) := nonneg_and_le_of_intQBinom_ne_zero (right_ne_zero_of_mul (hfac i))
  have ha_nn : ∀ i : Fin ℓ, 0 ≤ a i := fun i ↦ (ha_ineq i).1
  have hz_step : ∀ i : Fin ℓ, extZNext z i ≤ z i := fun i ↦ by have := (hz_ineq i).1; omega
  have hz_nn : ∀ i : Fin ℓ, 0 ≤ z i := fun i ↦ nonneg_of_extZNext_le hz_step (ℓ - 1 - i.1) i rfl
  refine ⟨ha_nn, hz_nn, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hle := (ha_ineq i).2; rw [extAPrev_def] at hle; dsimp only
    split_ifs at hle ⊢ with hi0
    · omega
    · have := ha_nn ⟨i.1 - 1, by omega⟩; omega
  · have h1 := (hz_ineq i).1; have h2 := (hz_ineq i).2; rw [extZNext_def] at h1 h2; dsimp only
    split_ifs at h1 h2 ⊢ with hlt
    · have := hz_nn ⟨i.1 + 1, hlt⟩; have := hz_nn i; omega
    · have := hz_nn i; omega

/-- On `AdmissibleAZ r s a z`, `intFermionicWeightB` coincides with `fermionicWeightB`. -/
theorem intFermionicWeightB_natCast_of_admissibleAZ {R : Type*} [CommRing R] (q : R) {ℓ : ℕ}
    {r : Fin ℓ → ℕ} {s : ℕ} {a z : Fin ℓ → ℕ} (hadm : AdmissibleAZ r s a z) :
    intFermionicWeightB q (fun i ↦ (r i : ℤ)) (s : ℤ) (fun i ↦ (a i : ℤ)) (fun i ↦ (z i : ℤ)) =
      fermionicWeightB q r s a z := by
  rw [intFermionicWeightB_def, fermionicWeightB_def]; refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hprev : extAPrev (s : ℤ) (fun t ↦ (a t : ℤ)) i =
      (((if (i : ℕ) = 0 then s else a ⟨(i : ℕ) - 1, by omega⟩) : ℕ) : ℤ) := by
    rw [extAPrev_def]; split_ifs <;> rfl
  have hnext : extZNext (fun t ↦ (z t : ℤ)) i =
      (((if h : (i : ℕ) + 1 < ℓ then z ⟨(i : ℕ) + 1, h⟩ else 0) : ℕ) : ℤ) := by
    rw [extZNext_def]; split_ifs <;> rfl
  have hz1 := (hadm.2 i).1; have hz2 := (hadm.2 i).2
  rw [hprev, hnext, intQBinom_natCast, ← Nat.cast_sub (hz1.trans hz2), ← Nat.cast_sub hz1,
    intQBinom_natCast]

/-- For nonnegative integer tuples satisfying `AdmissibleAZ`, `intFermionicWeightB` equals
`fermionicWeightB` on their `toNat` coordinates. -/
theorem intFermionicWeightB_eq_fermionicWeightB_of_nonneg {R : Type*} [CommRing R] (q : R) {ℓ : ℕ}
    {r : Fin ℓ → ℕ} {s : ℕ} {a z : Fin ℓ → ℤ} (ha : ∀ i, 0 ≤ a i) (hz : ∀ i, 0 ≤ z i)
    (hadm : AdmissibleAZ r s (fun i ↦ (a i).toNat) (fun i ↦ (z i).toNat)) :
    intFermionicWeightB q (fun i ↦ (r i : ℤ)) (s : ℤ) a z =
      fermionicWeightB q r s (fun i ↦ (a i).toNat) (fun i ↦ (z i).toNat) := by
  have ha' : a = fun i ↦ (((a i).toNat : ℕ) : ℤ) := funext fun i ↦ (Int.toNat_of_nonneg (ha i)).symm
  have hz' : z = fun i ↦ (((z i).toNat : ℕ) : ℤ) := funext fun i ↦ (Int.toNat_of_nonneg (hz i)).symm
  nth_rw 1 [ha', hz']; exact intFermionicWeightB_natCast_of_admissibleAZ q hadm

private def finRevEquiv (m : ℕ) : Fin m ≃ Fin m where
  toFun j := ⟨m - 1 - j.1, by omega⟩
  invFun i := ⟨m - 1 - i.1, by omega⟩
  left_inv j := by ext; dsimp; omega
  right_inv i := by ext; dsimp; omega

/-- Gaussian product factor in Theorem 3.1(i) (`b = 3k + 1`, 0-indexed `r : Fin k → ℕ`). -/
def fixedBoundaryGaussianPlus {R : Type*} [CommRing R] (q : R) (k : ℕ) (r : Fin k → ℕ)
    (n : ℤ → ℤ) : R :=
  ∏ j : Fin k,
    intQBinom q (n (3 * ((j : ℕ) + 1 : ℤ) + 2)) (n (3 * ((j : ℕ) + 1 : ℤ) - 1)) *
      intQBinom q ((r ⟨k - 1 - (j : ℕ), by omega⟩ : ℤ) - n (3 * ((j : ℕ) + 1 : ℤ) - 5))
        (n (3 * ((j : ℕ) + 1 : ℤ) - 2) - n (3 * ((j : ℕ) + 1 : ℤ) - 5))

theorem fixedBoundaryGaussianPlus_def {R : Type*} [CommRing R] (q : R) (k : ℕ) (r : Fin k → ℕ)
    (n : ℤ → ℤ) :
    fixedBoundaryGaussianPlus q k r n = ∏ j : Fin k,
      intQBinom q (n (3 * ((j : ℕ) + 1 : ℤ) + 2)) (n (3 * ((j : ℕ) + 1 : ℤ) - 1)) *
        intQBinom q ((r ⟨k - 1 - (j : ℕ), by omega⟩ : ℤ) - n (3 * ((j : ℕ) + 1 : ℤ) - 5))
          (n (3 * ((j : ℕ) + 1 : ℤ) - 2) - n (3 * ((j : ℕ) + 1 : ℤ) - 5)) := by rfl

/-- Exact identification of the Theorem 3.1(i) Gaussian product with `intFermionicWeightB` for
$b = 3k + 1$ (`1 ≤ k`). -/
theorem fixedBoundaryGaussianPlus_eq_intFermionicWeightB {R : Type*} [CommRing R] (q : R)
    {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ} {n : ℤ → ℤ}
    (hn : HasFixedBoundary3 (3 * k + 1) k (fun j ↦ (r j : ℤ)) n) :
    fixedBoundaryGaussianPlus q k r n =
      intFermionicWeightB q (fun i ↦ (r i : ℤ)) (r ⟨k - 1, by omega⟩ : ℤ)
        (coordsAPlus k n) (coordsZPlus k n) := by
  rw [fixedBoundaryGaussianPlus_def, intFermionicWeightB_def]
  refine (Finset.prod_congr rfl fun j _ ↦ ?_).trans ((finRevEquiv k).prod_comp fun i ↦
    intQBinom q (extAPrev (r ⟨k - 1, by omega⟩ : ℤ) (coordsAPlus k n) i) (coordsAPlus k n i) *
      intQBinom q ((r i : ℤ) - extZNext (coordsZPlus k n) i)
        (coordsZPlus k n i - extZNext (coordsZPlus k n) i))
  have hj := j.2; set i : Fin k := finRevEquiv k j
  have hA_cur : n (3 * ((j : ℕ) + 1 : ℤ) - 1) = coordsAPlus k n i := by
    rw [coordsAPlus_apply]; dsimp [i, finRevEquiv]; congr 1; omega
  have hZ_cur : n (3 * ((j : ℕ) + 1 : ℤ) - 2) = coordsZPlus k n i := by
    rw [coordsZPlus_apply]; dsimp [i, finRevEquiv]; congr 1; omega
  have hA_prev : n (3 * ((j : ℕ) + 1 : ℤ) + 2) =
      extAPrev (r ⟨k - 1, by omega⟩ : ℤ) (coordsAPlus k n) i := by
    by_cases hi0 : (i : ℕ) = 0
    · have hbnd : n (2 * ((3 * k + 1 : ℕ) : ℤ) - 3 * (((⟨k - 1, by omega⟩ : Fin k) : ℕ) + 1)) =
          (r ⟨k - 1, by omega⟩ : ℤ) := hn.2 ⟨k - 1, by omega⟩
      rw [extAPrev_zero _ _ hi0, ← hbnd]; dsimp [i, finRevEquiv] at hi0 ⊢; congr 1; omega
    · rw [extAPrev_of_ne_zero _ _ hi0, coordsAPlus_apply]
      dsimp [i, finRevEquiv] at hi0 ⊢; congr 1; omega
  have hZ_next : n (3 * ((j : ℕ) + 1 : ℤ) - 5) = extZNext (coordsZPlus k n) i := by
    by_cases hlt : (i : ℕ) + 1 < k
    · rw [extZNext_of_lt _ hlt, coordsZPlus_apply]; dsimp [i, finRevEquiv] at hlt ⊢; congr 1; omega
    · rw [extZNext_of_ge _ (by omega)]; dsimp [i, finRevEquiv] at hlt
      rw [show 3 * ((j : ℕ) + 1 : ℤ) - 5 = -2 by omega]; exact hn.1 (-2) fun g _ ↦ by omega
  rw [hA_cur, hZ_cur, hA_prev, hZ_next]; rfl

/-- Gaussian product factor in Theorem 3.1(ii) (`b = 3k - 1`, 0-indexed `r : Fin k → ℕ`). -/
def fixedBoundaryGaussianMinus {R : Type*} [CommRing R] (q : R) (k : ℕ) (r : Fin k → ℕ)
    (n : ℤ → ℤ) : R :=
  ∏ j : Fin (k - 1),
    intQBinom q (n (3 * ((j : ℕ) + 1 : ℤ) + 1)) (n (3 * ((j : ℕ) + 1 : ℤ) - 2)) *
      intQBinom q ((r ⟨k - 2 - (j : ℕ), by omega⟩ : ℤ) - n (3 * ((j : ℕ) + 1 : ℤ) - 4))
        (n (3 * ((j : ℕ) + 1 : ℤ) - 1) - n (3 * ((j : ℕ) + 1 : ℤ) - 4))

theorem fixedBoundaryGaussianMinus_def {R : Type*} [CommRing R] (q : R) (k : ℕ) (r : Fin k → ℕ)
    (n : ℤ → ℤ) :
    fixedBoundaryGaussianMinus q k r n = ∏ j : Fin (k - 1),
      intQBinom q (n (3 * ((j : ℕ) + 1 : ℤ) + 1)) (n (3 * ((j : ℕ) + 1 : ℤ) - 2)) *
        intQBinom q ((r ⟨k - 2 - (j : ℕ), by omega⟩ : ℤ) - n (3 * ((j : ℕ) + 1 : ℤ) - 4))
          (n (3 * ((j : ℕ) + 1 : ℤ) - 1) - n (3 * ((j : ℕ) + 1 : ℤ) - 4)) := by rfl

/-- Exact identification of the Theorem 3.1(ii) Gaussian product with `intFermionicWeightB` for
$b = 3k - 1$ (`2 ≤ k`). -/
theorem fixedBoundaryGaussianMinus_eq_intFermionicWeightB {R : Type*} [CommRing R] (q : R)
    {k : ℕ} (hk : 2 ≤ k) {r : Fin k → ℕ} {n : ℤ → ℤ}
    (hn : HasFixedBoundary3 (3 * k - 1) k (fun j ↦ (r j : ℤ)) n) :
    fixedBoundaryGaussianMinus q k r n =
      intFermionicWeightB q (fun i : Fin (k - 1) ↦ (r ⟨i.1, by omega⟩ : ℤ))
        (r ⟨k - 1, by omega⟩ : ℤ) (coordsAMinus k n) (coordsZMinus k n) := by
  rw [fixedBoundaryGaussianMinus_def, intFermionicWeightB_def]
  refine (Finset.prod_congr rfl fun j _ ↦ ?_).trans ((finRevEquiv (k - 1)).prod_comp fun i ↦
    intQBinom q (extAPrev (r ⟨k - 1, by omega⟩ : ℤ) (coordsAMinus k n) i) (coordsAMinus k n i) *
      intQBinom q ((r ⟨i.1, by omega⟩ : ℤ) - extZNext (coordsZMinus k n) i)
        (coordsZMinus k n i - extZNext (coordsZMinus k n) i))
  have hj := j.2; set i : Fin (k - 1) := finRevEquiv (k - 1) j
  have hA_cur : n (3 * ((j : ℕ) + 1 : ℤ) - 2) = coordsAMinus k n i := by
    rw [coordsAMinus_apply]; dsimp [i, finRevEquiv]; congr 1; omega
  have hZ_cur : n (3 * ((j : ℕ) + 1 : ℤ) - 1) = coordsZMinus k n i := by
    rw [coordsZMinus_apply]; dsimp [i, finRevEquiv]; congr 1; omega
  have hA_prev : n (3 * ((j : ℕ) + 1 : ℤ) + 1) =
      extAPrev (r ⟨k - 1, by omega⟩ : ℤ) (coordsAMinus k n) i := by
    by_cases hi0 : (i : ℕ) = 0
    · have hbnd : n (2 * ((3 * k - 1 : ℕ) : ℤ) - 3 * (((⟨k - 1, by omega⟩ : Fin k) : ℕ) + 1)) =
          (r ⟨k - 1, by omega⟩ : ℤ) := hn.2 ⟨k - 1, by omega⟩
      rw [extAPrev_zero _ _ hi0, ← hbnd]; dsimp [i, finRevEquiv] at hi0 ⊢; congr 1; omega
    · rw [extAPrev_of_ne_zero _ _ hi0, coordsAMinus_apply]
      dsimp [i, finRevEquiv] at hi0 ⊢; congr 1; omega
  have hZ_next : n (3 * ((j : ℕ) + 1 : ℤ) - 4) = extZNext (coordsZMinus k n) i := by
    by_cases hlt : (i : ℕ) + 1 < k - 1
    · rw [extZNext_of_lt _ hlt, coordsZMinus_apply]; dsimp [i, finRevEquiv] at hlt ⊢; congr 1; omega
    · rw [extZNext_of_ge _ (by omega)]; dsimp [i, finRevEquiv] at hlt
      rw [show 3 * ((j : ℕ) + 1 : ℤ) - 4 = -1 by omega]; exact hn.1 (-1) fun g _ ↦ by omega
  rw [hA_cur, hZ_cur, hA_prev, hZ_next]
  dsimp [i, finRevEquiv]; congr 4

end Papers.arxiv_2608_05480
