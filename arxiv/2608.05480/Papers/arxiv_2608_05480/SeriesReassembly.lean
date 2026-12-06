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
public import Papers.arxiv_2608_05480.SemigroupQuadratic

/-!
# The HJO Series Reassembly and the $(3, 10)$ Curve Reduction

This module formalizes §3.6 (Lemma 3.8, `\label{lem:reassemble}`) and the §1 $(a, b) = (3, 10)$
example of Kenny Lau and Ken Ono, *"Modularity of Point Counts for the Curves $X^a = Y^b$: New
Rogers–Ramanujan Identities"* (`arXiv:2608.05480v1`) under standard Lean axioms:

1. **Cone coordinate equivalences**: explicit bijections between `AddSubmonoid.semigroupIntCone 3 b`
   for $b = 3k \mp 1$ and pairs `(r, (a, z))` consisting of an antitone boundary tuple
   `r : Fin k → ℕ` and an admissible free-coordinate pair `(a, z)`.
2. **Fixed-boundary series $S_b(\boldsymbol{r})$**: `fixedBoundarySeriesPlus` and
   `fixedBoundarySeriesMinus`, together with their infinite-sum identifications over
   `HasFixedBoundary3`.
3. **Pochhammer telescoping and Lemma 3.8**: factor-by-factor identification of
   $\Pi_{3,b}(\boldsymbol{n})$ with the Gaussian boundary-chain product and absolute Fubini
   reassembly of $Z_{3, 3k \mp 1}(q)$.
4. **Example $(a, b) = (3, 10)$**: Frobenius number $17$, $\mathcal{G}_{3,10}$, quadratic form
   $Q_{3,10}$, integer cone inequalities, and explicit $q$-series expansion of $Z_{3,10}(q)$.
-/

public section

namespace Papers.arxiv_2608_05480

/-! ### §1 Telescoping $q$-binomial chains and antitone tuple helpers -/

private lemma qPochhammer_self_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (d : ℕ) :
    TauCeti.qPochhammer q q d ≠ 0 :=
  TauCeti.qPochhammer_ne_zero_iff.mpr fun m _ hm ↦ by
    have h1 : ‖q * q ^ m‖ < 1 := by
      rw [← pow_succ', norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m)
    rw [hm, norm_one] at h1; exact lt_irrefl 1 h1

private lemma qBinom_mul_qPochhammer {R : Type*} [CommRing R] (q : R) {m j : ℕ} (h : j ≤ m) :
    QAnalogue.qBinom q m j * (TauCeti.qPochhammer q q j * TauCeti.qPochhammer q q (m - j)) =
      TauCeti.qPochhammer q q m := by
  have eq_poch (d : ℕ) : TauCeti.qPochhammer q q d = (1 - q) ^ d * QAnalogue.qFactorial q d := by
    rw [TauCeti.qPochhammer_def, ← QAnalogue.qPochhammer_def,
      QAnalogue.qPochhammer_self_eq_one_sub_pow_mul_qFactorial]
  rw [eq_poch j, eq_poch (m - j), eq_poch m]
  calc QAnalogue.qBinom q m j * (((1 - q) ^ j * QAnalogue.qFactorial q j) *
        ((1 - q) ^ (m - j) * QAnalogue.qFactorial q (m - j)))
      = ((1 - q) ^ j * (1 - q) ^ (m - j)) *
          (QAnalogue.qBinom q m j *
            (QAnalogue.qFactorial q j * QAnalogue.qFactorial q (m - j))) := by ring
    _ = (1 - q) ^ m * QAnalogue.qFactorial q m := by
        rw [← pow_add, Nat.add_sub_of_le h, QAnalogue.qBinom_mul_qFactorial q h]

private lemma qBinom_eq_div_qPochhammer {q : ℂ} (hq : ‖q‖ < 1) {m j : ℕ} (h : j ≤ m) :
    QAnalogue.qBinom q m j =
      TauCeti.qPochhammer q q m / (TauCeti.qPochhammer q q j * TauCeti.qPochhammer q q (m - j)) :=
  (eq_div_iff (mul_ne_zero (qPochhammer_self_ne_zero hq j)
    (qPochhammer_self_ne_zero hq (m - j)))).mpr (qBinom_mul_qPochhammer q h)

private lemma prod_qBinom_chain_range {R : Type*} [CommRing R] (q : R) (u : ℕ → ℕ) :
    ∀ (m : ℕ), (∀ i < m, u (i + 1) ≤ u i) →
      (∏ i ∈ Finset.range m, QAnalogue.qBinom q (u i) (u (i + 1))) *
        (TauCeti.qPochhammer q q (u m) *
          ∏ i ∈ Finset.range m, TauCeti.qPochhammer q q (u i - u (i + 1))) =
        TauCeti.qPochhammer q q (u 0)
  | 0, _ => by simp
  | m + 1, hu => by
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    calc ((∏ i ∈ Finset.range m, QAnalogue.qBinom q (u i) (u (i + 1))) *
            QAnalogue.qBinom q (u m) (u (m + 1))) *
          (TauCeti.qPochhammer q q (u (m + 1)) *
            ((∏ i ∈ Finset.range m, TauCeti.qPochhammer q q (u i - u (i + 1))) *
              TauCeti.qPochhammer q q (u m - u (m + 1))))
        = (∏ i ∈ Finset.range m, QAnalogue.qBinom q (u i) (u (i + 1))) *
            ((QAnalogue.qBinom q (u m) (u (m + 1)) *
              (TauCeti.qPochhammer q q (u (m + 1)) * TauCeti.qPochhammer q q (u m - u (m + 1)))) *
              ∏ i ∈ Finset.range m, TauCeti.qPochhammer q q (u i - u (i + 1))) := by ring
      _ = TauCeti.qPochhammer q q (u 0) := by
          rw [qBinom_mul_qPochhammer q (hu m (Nat.lt_succ_self m))]
          exact prod_qBinom_chain_range q u m fun i hi ↦ hu i (Nat.lt_succ_of_lt hi)

private lemma prod_prev_sub_mul_last {M : Type*} [CommMonoid M] (f : ℕ → M) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (s : ℕ) (a : Fin ℓ → ℕ) :
    f (a ⟨ℓ - 1, by omega⟩) *
        (∏ i : Fin ℓ, f ((if (i : ℕ) = 0 then s else a ⟨(i : ℕ) - 1, by omega⟩) - a i)) =
      f (s - a ⟨0, by omega⟩) *
        ∏ i : Fin ℓ, f (a i - if h : (i : ℕ) + 1 < ℓ then a ⟨(i : ℕ) + 1, h⟩ else 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0)
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    Nat.add_sub_cancel, Fin.val_castSucc, Fin.val_last, lt_self_iff_false, ↓reduceDIte,
    Nat.sub_zero]
  have hmid : (∏ j : Fin m, f (a ⟨j.1, by omega⟩ - a j.succ)) =
      ∏ j : Fin m, f (a j.castSucc - if h : j.1 + 1 < m + 1 then a ⟨j.1 + 1, h⟩ else 0) :=
    Finset.prod_congr rfl fun j _ ↦ by
      rw [dite_eq_left_of_eq_true (eq_true (by omega : j.1 + 1 < m + 1))]; rfl
  rw [hmid]; ac_rfl

private lemma antitone_fin_iff_succ {k : ℕ} {r : Fin k → ℕ} :
    Antitone r ↔ ∀ i : Fin (k - 1), r ⟨i.1 + 1, by omega⟩ ≤ r ⟨i.1, by omega⟩ := by
  refine ⟨fun hr i ↦ hr (Fin.mk_le_mk.mpr (Nat.le_succ i.1)), fun h ↦ ?_⟩
  suffices ∀ (d : ℕ) (x y : Fin k), y.1 - x.1 = d → x ≤ y → r y ≤ r x from
    fun x y hxy ↦ this (y.1 - x.1) x y rfl hxy
  intro d; induction d with
  | zero =>
    intro x y hd hxy
    obtain rfl : x = y := Fin.ext (by have := Fin.le_def.mp hxy; omega)
    exact le_rfl
  | succ d ih =>
    intro x y hd hxy
    have hx1 : x.1 + 1 < k := by have := y.2; omega
    exact (ih ⟨x.1 + 1, hx1⟩ y (by dsimp; omega) (Fin.mk_le_mk.mpr (by omega))).trans
      (h ⟨x.1, by omega⟩)

private lemma prod_qBinom_chain_eq_zero_of_not_antitone {R : Type*} [CommRing R] (q : R) {k : ℕ}
    {r : Fin k → ℕ} (hr : ¬ Antitone r) :
    (∏ i : Fin (k - 1), QAnalogue.qBinom q (r ⟨i.1, by omega⟩) (r ⟨i.1 + 1, by omega⟩)) = 0 := by
  rw [antitone_fin_iff_succ] at hr; push Not at hr
  obtain ⟨i, hi⟩ := hr
  exact Finset.prod_eq_zero (Finset.mem_univ i) (QAnalogue.qBinom_eq_zero_of_lt q hi)

/-! ### §2 Step characterization and coordinate equivalences for the integer cone -/

private lemma mem_semigroupIntCone_three_iff_step {b : ℕ} (hb : 2 ≤ b) (hcop : Nat.Coprime 3 b)
    (n : ℤ → ℕ) :
    n ∈ AddSubmonoid.semigroupIntCone 3 b ↔
      (∀ t : ℤ, (∀ g ∈ AddSubmonoid.pairGapFinset 3 b, t ≠ (g : ℤ)) → n t = 0) ∧
        ∀ g ∈ AddSubmonoid.pairGapFinset 3 b,
          n ((g : ℤ) - 3) ≤ n (g : ℤ) ∧ n ((g : ℤ) - (b : ℤ)) ≤ n (g : ℤ) := by
  have h3 : 3 ∈ AddSubmonoid.pairSemigroup 3 b :=
    AddSubmonoid.mem_pairSemigroup_iff.mpr ⟨1, 0, by omega⟩
  have hb_mem : b ∈ AddSubmonoid.pairSemigroup 3 b :=
    AddSubmonoid.mem_pairSemigroup_iff.mpr ⟨0, 1, by omega⟩
  refine ⟨fun hn ↦ ⟨(AddSubmonoid.mem_semigroupIntCone_iff.mp hn).1, fun g hg ↦
    ⟨AddSubmonoid.apply_sub_le_of_mem_semigroupIntCone hn hg h3,
      AddSubmonoid.apply_sub_le_of_mem_semigroupIntCone hn hg hb_mem⟩⟩, ?_⟩
  rintro ⟨hsupp, hstep⟩
  rw [AddSubmonoid.mem_semigroupIntCone_iff]
  refine ⟨hsupp, fun i hi j hj hji hij ↦ ?_⟩
  have hmul3 (u x : ℕ) :
      x + 3 * u ∈ AddSubmonoid.pairGapFinset 3 b → n (x : ℤ) ≤ n ((x + 3 * u : ℕ) : ℤ) := by
    induction u with
    | zero => intro _; simp
    | succ u ih =>
      intro hgap
      by_cases hx0 : x + 3 * u = 0
      · have hx : x = 0 := by omega
        have h0_out : ∀ g ∈ AddSubmonoid.pairGapFinset 3 b, (0 : ℤ) ≠ (g : ℤ) := fun g hg heq ↦ by
          obtain rfl : g = 0 := by omega
          exact (AddSubmonoid.mem_pairGapFinset.mp hg).2 (AddSubmonoid.zero_mem _)
        rw [hx, Nat.cast_zero, hsupp 0 h0_out]; exact Nat.zero_le _
      · have hprev : x + 3 * u ∈ AddSubmonoid.pairGapFinset 3 b := by
          rw [AddSubmonoid.mem_pairGapFinset] at hgap ⊢
          exact ⟨by omega, fun hmem ↦ hgap.2 (by
            simpa [show (x + 3 * u) + 3 = x + 3 * (u + 1) by omega] using
              AddSubmonoid.add_mem _ hmem h3)⟩
        have h2 := (hstep (x + 3 * (u + 1)) hgap).1
        rw [show ((x + 3 * (u + 1) : ℕ) : ℤ) - 3 = ((x + 3 * u : ℕ) : ℤ) by omega] at h2
        exact (ih hprev).trans h2
  obtain ⟨u, v, huv⟩ := AddSubmonoid.mem_pairSemigroup_iff.mp hij
  have hi_le := AddSubmonoid.le_frobenius_of_mem_pairGapFinset (by decide) (by omega) hcop hi
  have hj_pos : 1 ≤ j := by
    by_contra hj0
    obtain rfl : j = 0 := by omega
    exact (AddSubmonoid.mem_pairGapFinset.mp hj).2 (AddSubmonoid.zero_mem _)
  rcases v with _ | _ | v
  · have hi_eq : i = j + 3 * u := by omega
    rw [hi_eq]; exact hmul3 u j (hi_eq ▸ hi)
  · have hib_eq : i - b = j + 3 * u := by omega
    have hib_gap : i - b ∈ AddSubmonoid.pairGapFinset 3 b := by
      rw [AddSubmonoid.mem_pairGapFinset] at hi ⊢
      exact ⟨by omega, fun hmem ↦ hi.2 (by
        simpa [show i - b + b = i by omega] using AddSubmonoid.add_mem _ hmem hb_mem)⟩
    have h2 := (hstep i hi).2
    rw [show (i : ℤ) - (b : ℤ) = ((i - b : ℕ) : ℤ) by omega] at h2
    exact (hib_eq ▸ hmul3 u j (hib_eq ▸ hib_gap)).trans h2
  · simp only [Nat.add_mul, one_mul] at huv; omega

/-- Boundary coordinates `r j = n (2b - 3(j + 1))` (`j : Fin k`) of `n : ℤ → ℕ`. -/
def natCoordsR (b k : ℕ) (n : ℤ → ℕ) : Fin k → ℕ :=
  fun j ↦ n (2 * (b : ℤ) - 3 * ((j : ℕ) + 1))

theorem natCoordsR_def (b k : ℕ) (n : ℤ → ℕ) :
    natCoordsR b k n = fun j : Fin k ↦ n (2 * (b : ℤ) - 3 * ((j : ℕ) + 1)) := by rfl

@[simp, grind =] theorem natCoordsR_apply (b k : ℕ) (n : ℤ → ℕ) (j : Fin k) :
    natCoordsR b k n j = n (2 * (b : ℤ) - 3 * ((j : ℕ) + 1)) := by rfl

/-- Free `ℕ`-valued $A$-coordinates for $b = 3k - 1$. -/
def natCoordsAMinus (k : ℕ) (n : ℤ → ℕ) : Fin (k - 1) → ℕ :=
  fun i ↦ n (3 * ((k : ℤ) - ((i : ℕ) + 1)) - 2)

theorem natCoordsAMinus_def (k : ℕ) (n : ℤ → ℕ) :
    natCoordsAMinus k n = fun i : Fin (k - 1) ↦ n (3 * ((k : ℤ) - ((i : ℕ) + 1)) - 2) := by rfl

@[simp, grind =] theorem natCoordsAMinus_apply (k : ℕ) (n : ℤ → ℕ) (i : Fin (k - 1)) :
    natCoordsAMinus k n i = n (3 * ((k : ℤ) - ((i : ℕ) + 1)) - 2) := by rfl

/-- Free `ℕ`-valued $Z$-coordinates for $b = 3k - 1$. -/
def natCoordsZMinus (k : ℕ) (n : ℤ → ℕ) : Fin (k - 1) → ℕ :=
  fun i ↦ n (3 * ((k : ℤ) - ((i : ℕ) + 1)) - 1)

theorem natCoordsZMinus_def (k : ℕ) (n : ℤ → ℕ) :
    natCoordsZMinus k n = fun i : Fin (k - 1) ↦ n (3 * ((k : ℤ) - ((i : ℕ) + 1)) - 1) := by rfl

@[simp, grind =] theorem natCoordsZMinus_apply (k : ℕ) (n : ℤ → ℕ) (i : Fin (k - 1)) :
    natCoordsZMinus k n i = n (3 * ((k : ℤ) - ((i : ℕ) + 1)) - 1) := by rfl

/-- Free `ℕ`-valued $A$-coordinates for $b = 3k + 1$. -/
def natCoordsAPlus (k : ℕ) (n : ℤ → ℕ) : Fin k → ℕ :=
  fun i ↦ n (3 * ((k : ℤ) - ((i : ℕ) + 1)) + 2)

theorem natCoordsAPlus_def (k : ℕ) (n : ℤ → ℕ) :
    natCoordsAPlus k n = fun i : Fin k ↦ n (3 * ((k : ℤ) - ((i : ℕ) + 1)) + 2) := by rfl

@[simp, grind =] theorem natCoordsAPlus_apply (k : ℕ) (n : ℤ → ℕ) (i : Fin k) :
    natCoordsAPlus k n i = n (3 * ((k : ℤ) - ((i : ℕ) + 1)) + 2) := by rfl

/-- Free `ℕ`-valued $Z$-coordinates for $b = 3k + 1$. -/
def natCoordsZPlus (k : ℕ) (n : ℤ → ℕ) : Fin k → ℕ :=
  fun i ↦ n (3 * ((k : ℤ) - ((i : ℕ) + 1)) + 1)

theorem natCoordsZPlus_def (k : ℕ) (n : ℤ → ℕ) :
    natCoordsZPlus k n = fun i : Fin k ↦ n (3 * ((k : ℤ) - ((i : ℕ) + 1)) + 1) := by rfl

@[simp, grind =] theorem natCoordsZPlus_apply (k : ℕ) (n : ℤ → ℕ) (i : Fin k) :
    natCoordsZPlus k n i = n (3 * ((k : ℤ) - ((i : ℕ) + 1)) + 1) := by rfl

private lemma coprime_three_mul_sub_one {k : ℕ} (hk : 1 ≤ k) : Nat.Coprime 3 (3 * k - 1) := by
  rw [Nat.Prime.coprime_iff_not_dvd (by decide)]; omega

private lemma coprime_three_mul_add_one (k : ℕ) : Nat.Coprime 3 (3 * k + 1) := by
  rw [Nat.Prime.coprime_iff_not_dvd (by decide)]; omega

private lemma hasFixedBoundary3_natCast_iff (b k : ℕ) (n : ℤ → ℕ) :
    HasFixedBoundary3 b k (fun j ↦ (natCoordsR b k n j : ℤ)) (fun t ↦ (n t : ℤ)) ↔
      ∀ t : ℤ, (∀ g ∈ AddSubmonoid.pairGapFinset 3 b, t ≠ (g : ℤ)) → n t = 0 := by
  simp [hasFixedBoundary3_iff, isSupportedOnGaps3_iff]

/-- Coordinate characterization of `AddSubmonoid.semigroupIntCone 3 (3 * k - 1)` for `2 ≤ k`. -/
theorem mem_semigroupIntCone_three_mul_sub_one_iff {k : ℕ} (hk : 2 ≤ k) {n : ℤ → ℕ} :
    n ∈ AddSubmonoid.semigroupIntCone 3 (3 * k - 1) ↔
      HasFixedBoundary3 (3 * k - 1) k (fun j ↦ (natCoordsR (3 * k - 1) k n j : ℤ))
          (fun t ↦ (n t : ℤ)) ∧
        Antitone (natCoordsR (3 * k - 1) k n) ∧
        AdmissibleAZ (fun i ↦ natCoordsR (3 * k - 1) k n ⟨i.1, by omega⟩)
          (natCoordsR (3 * k - 1) k n ⟨k - 1, by omega⟩)
          (natCoordsAMinus k n) (natCoordsZMinus k n) := by
  have hk1 : 1 ≤ k := by omega
  have mem1 {m : ℕ} (hm : m < 2 * k - 1) :
      3 * m + 1 ∈ AddSubmonoid.pairGapFinset 3 (3 * k - 1) := by
    rw [pairGapFinset_three_mul_sub_one hk1, Finset.mem_union]
    exact Or.inl (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm, rfl⟩)
  have mem2 {m : ℕ} (hm : m < k - 1) :
      3 * m + 2 ∈ AddSubmonoid.pairGapFinset 3 (3 * k - 1) := by
    rw [pairGapFinset_three_mul_sub_one hk1, Finset.mem_union]
    exact Or.inr (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm, rfl⟩)
  rw [hasFixedBoundary3_natCast_iff,
    mem_semigroupIntCone_three_iff_step (by omega) (coprime_three_mul_sub_one hk1),
    antitone_fin_iff_succ, admissibleAZ_iff]
  refine and_congr_right fun hsupp ↦ ⟨fun hstep ↦ ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ⟨?_, ?_⟩⟩,
    fun ⟨hr, ha, hz⟩ g hg ↦ ?_⟩
  · have h1 := (hstep _ (mem1 (m := 2 * k - 2 - i.1) (by omega))).1
    simp only [natCoordsR_apply]; convert h1 using 2 <;> (have := i.2; omega)
  · split_ifs with hi0
    · have h1 := (hstep _ (mem1 (m := k - 1) (by omega))).1
      simp only [natCoordsAMinus_apply, natCoordsR_apply]; convert h1 using 2 <;> omega
    · have h1 := (hstep _ (mem1 (m := k - 2 - (i.1 - 1)) (by omega))).1
      simp only [natCoordsAMinus_apply]; convert h1 using 2 <;> (have := i.2; omega)
  · split_ifs with hlt
    · have h1 := (hstep _ (mem2 (m := k - 2 - i.1) (by omega))).1
      simp only [natCoordsZMinus_apply]; convert h1 using 2 <;> omega
    · exact Nat.zero_le _
  · have h2 := (hstep _ (mem1 (m := 2 * k - 2 - i.1) (by omega))).2
    simp only [natCoordsZMinus_apply, natCoordsR_apply]; convert h2 using 2 <;> (have := i.2; omega)
  · rw [pairGapFinset_three_mul_sub_one hk1, Finset.mem_union, Finset.mem_image,
      Finset.mem_image] at hg
    rcases hg with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) <;> rw [Finset.mem_range] at ht
    · by_cases ht1 : t < k - 1
      · refine ⟨?_, by rw [hsupp _ fun _ _ ↦ by omega]; exact Nat.zero_le _⟩
        by_cases ht0 : t = 0
        · subst ht0; rw [hsupp _ fun _ _ ↦ by omega]; exact Nat.zero_le _
        · have hA := ha ⟨k - 2 - (t - 1), by omega⟩
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by dsimp; omega)] at hA
          simp only [natCoordsAMinus_apply] at hA; convert hA using 2 <;> omega
      · by_cases htk : t = k - 1
        · refine ⟨?_, by rw [hsupp _ fun _ _ ↦ by omega]; exact Nat.zero_le _⟩
          have hA := ha ⟨0, by omega⟩
          rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hA
          simp only [natCoordsAMinus_apply, natCoordsR_apply] at hA; convert hA using 2 <;> omega
        · have idx_lt : 2 * k - 2 - t < k - 1 := by omega
          refine ⟨?_, ?_⟩
          · have hR := hr ⟨2 * k - 2 - t, idx_lt⟩
            simp only [natCoordsR_apply] at hR; convert hR using 2 <;> omega
          · have hZ := (hz ⟨2 * k - 2 - t, idx_lt⟩).2
            simp only [natCoordsZMinus_apply, natCoordsR_apply] at hZ; convert hZ using 2 <;> omega
    · refine ⟨?_, by rw [hsupp _ fun _ _ ↦ by omega]; exact Nat.zero_le _⟩
      by_cases ht0 : t = 0
      · subst ht0; rw [hsupp _ fun _ _ ↦ by omega]; exact Nat.zero_le _
      · have hZ := (hz ⟨k - 2 - t, by omega⟩).1
        rw [dite_eq_left_of_eq_true (eq_true (by dsimp; omega))] at hZ
        simp only [natCoordsZMinus_apply] at hZ; convert hZ using 2 <;> omega

/-- Coordinate characterization of `AddSubmonoid.semigroupIntCone 3 (3 * k + 1)` for `1 ≤ k`. -/
theorem mem_semigroupIntCone_three_mul_add_one_iff {k : ℕ} (hk : 1 ≤ k) {n : ℤ → ℕ} :
    n ∈ AddSubmonoid.semigroupIntCone 3 (3 * k + 1) ↔
      HasFixedBoundary3 (3 * k + 1) k (fun j ↦ (natCoordsR (3 * k + 1) k n j : ℤ))
          (fun t ↦ (n t : ℤ)) ∧
        Antitone (natCoordsR (3 * k + 1) k n) ∧
        AdmissibleAZ (natCoordsR (3 * k + 1) k n)
          (natCoordsR (3 * k + 1) k n ⟨k - 1, by omega⟩)
          (natCoordsAPlus k n) (natCoordsZPlus k n) := by
  have mem1 {m : ℕ} (hm : m < k) :
      3 * m + 1 ∈ AddSubmonoid.pairGapFinset 3 (3 * k + 1) := by
    rw [pairGapFinset_three_mul_add_one, Finset.mem_union]
    exact Or.inl (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm, rfl⟩)
  have mem2 {m : ℕ} (hm : m < 2 * k) :
      3 * m + 2 ∈ AddSubmonoid.pairGapFinset 3 (3 * k + 1) := by
    rw [pairGapFinset_three_mul_add_one, Finset.mem_union]
    exact Or.inr (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm, rfl⟩)
  rw [hasFixedBoundary3_natCast_iff,
    mem_semigroupIntCone_three_iff_step (by omega) (coprime_three_mul_add_one k),
    antitone_fin_iff_succ, admissibleAZ_iff]
  refine and_congr_right fun hsupp ↦ ⟨fun hstep ↦ ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ⟨?_, ?_⟩⟩,
    fun ⟨hr, ha, hz⟩ g hg ↦ ?_⟩
  · have h1 := (hstep _ (mem2 (m := 2 * k - 1 - i.1) (by omega))).1
    simp only [natCoordsR_apply]; convert h1 using 2 <;> (have := i.2; omega)
  · split_ifs with hi0
    · have h1 := (hstep _ (mem2 (m := k) (by omega))).1
      simp only [natCoordsAPlus_apply, natCoordsR_apply]; convert h1 using 2 <;> omega
    · have h1 := (hstep _ (mem2 (m := k - 1 - (i.1 - 1)) (by omega))).1
      simp only [natCoordsAPlus_apply]; convert h1 using 2 <;> (have := i.2; omega)
  · split_ifs with hlt
    · have h1 := (hstep _ (mem1 (m := k - 1 - i.1) (by omega))).1
      simp only [natCoordsZPlus_apply]; convert h1 using 2 <;> omega
    · exact Nat.zero_le _
  · have h2 := (hstep _ (mem2 (m := 2 * k - 1 - i.1) (by omega))).2
    simp only [natCoordsZPlus_apply, natCoordsR_apply]; convert h2 using 2 <;> (have := i.2; omega)
  · rw [pairGapFinset_three_mul_add_one, Finset.mem_union, Finset.mem_image,
      Finset.mem_image] at hg
    rcases hg with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) <;> rw [Finset.mem_range] at ht
    · refine ⟨?_, by rw [hsupp _ fun _ _ ↦ by omega]; exact Nat.zero_le _⟩
      by_cases ht0 : t = 0
      · subst ht0; rw [hsupp _ fun _ _ ↦ by omega]; exact Nat.zero_le _
      · have hZ := (hz ⟨k - 1 - t, by omega⟩).1
        rw [dite_eq_left_of_eq_true (eq_true (by dsimp; omega))] at hZ
        simp only [natCoordsZPlus_apply] at hZ; convert hZ using 2 <;> omega
    · by_cases htk : t < k
      · refine ⟨?_, by rw [hsupp _ fun _ _ ↦ by omega]; exact Nat.zero_le _⟩
        by_cases ht0 : t = 0
        · subst ht0; rw [hsupp _ fun _ _ ↦ by omega]; exact Nat.zero_le _
        · have hA := ha ⟨k - 1 - (t - 1), by omega⟩
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by dsimp; omega)] at hA
          simp only [natCoordsAPlus_apply] at hA; convert hA using 2 <;> omega
      · refine ⟨?_, ?_⟩
        · by_cases hteq : t = k
          · have hA := ha ⟨0, by omega⟩
            rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hA
            simp only [natCoordsAPlus_apply, natCoordsR_apply] at hA; convert hA using 2 <;> omega
          · have hR := hr ⟨2 * k - 1 - t, by omega⟩
            simp only [natCoordsR_apply] at hR; convert hR using 2 <;> omega
        · have hZ := (hz ⟨2 * k - 1 - t, by omega⟩).2
          simp only [natCoordsZPlus_apply, natCoordsR_apply] at hZ; convert hZ using 2 <;> omega

private lemma toNat_buildGapVecMinus_props {k : ℕ} (hk : 1 ≤ k) (r : Fin k → ℕ)
    (a z : Fin (k - 1) → ℕ) :
    let v : ℤ → ℕ := fun t ↦
      (buildGapVecMinus k (fun j ↦ (r j : ℤ)) (fun i ↦ (a i : ℤ)) (fun i ↦ (z i : ℤ)) t).toNat
    (∀ t, (v t : ℤ) =
      buildGapVecMinus k (fun j ↦ (r j : ℤ)) (fun i ↦ (a i : ℤ)) (fun i ↦ (z i : ℤ)) t) ∧
      natCoordsR (3 * k - 1) k v = r ∧ natCoordsAMinus k v = a ∧ natCoordsZMinus k v = z ∧
      HasFixedBoundary3 (3 * k - 1) k (fun j ↦ (r j : ℤ)) (fun t ↦ (v t : ℤ)) := by
  intro v
  have hv : ∀ t, (v t : ℤ) =
      buildGapVecMinus k (fun j ↦ (r j : ℤ)) (fun i ↦ (a i : ℤ)) (fun i ↦ (z i : ℤ)) t :=
    fun t ↦ Int.toNat_of_nonneg (by rw [buildGapVecMinus_def]; dsimp only; split_ifs <;> positivity)
  have hbnd0 := hasFixedBoundary3_buildGapVecMinus hk (fun j ↦ (r j : ℤ))
    (fun i ↦ (a i : ℤ)) (fun i ↦ (z i : ℤ))
  have hbnd : HasFixedBoundary3 (3 * k - 1) k (fun j ↦ (r j : ℤ)) (fun t ↦ (v t : ℤ)) := by
    rwa [funext hv]
  have hR : natCoordsR (3 * k - 1) k v = r :=
    funext fun j ↦ Nat.cast_injective ((hasFixedBoundary3_iff.mp hbnd).2 j)
  have hA : natCoordsAMinus k v = a := funext fun i ↦ Nat.cast_injective <| by
    have hv' := hv (3 * ((k : ℤ) - ((i : ℕ) + 1)) - 2)
    rw [natCoordsAMinus_apply, hv']
    simpa [coordsAMinus_apply] using congrFun (coordsAMinus_buildGapVecMinus k
      (fun j ↦ (r j : ℤ)) (fun i ↦ (a i : ℤ)) (fun i ↦ (z i : ℤ))) i
  have hZ : natCoordsZMinus k v = z := funext fun i ↦ Nat.cast_injective <| by
    have hv' := hv (3 * ((k : ℤ) - ((i : ℕ) + 1)) - 1)
    rw [natCoordsZMinus_apply, hv']
    simpa [coordsZMinus_apply] using congrFun (coordsZMinus_buildGapVecMinus k
      (fun j ↦ (r j : ℤ)) (fun i ↦ (a i : ℤ)) (fun i ↦ (z i : ℤ))) i
  exact ⟨hv, hR, hA, hZ, hbnd⟩

private lemma toNat_buildGapVecPlus_props (k : ℕ) (r a z : Fin k → ℕ) :
    let v : ℤ → ℕ := fun t ↦
      (buildGapVecPlus k (fun j ↦ (r j : ℤ)) (fun i ↦ (a i : ℤ)) (fun i ↦ (z i : ℤ)) t).toNat
    (∀ t, (v t : ℤ) =
      buildGapVecPlus k (fun j ↦ (r j : ℤ)) (fun i ↦ (a i : ℤ)) (fun i ↦ (z i : ℤ)) t) ∧
      natCoordsR (3 * k + 1) k v = r ∧ natCoordsAPlus k v = a ∧ natCoordsZPlus k v = z ∧
      HasFixedBoundary3 (3 * k + 1) k (fun j ↦ (r j : ℤ)) (fun t ↦ (v t : ℤ)) := by
  intro v
  have hv : ∀ t, (v t : ℤ) =
      buildGapVecPlus k (fun j ↦ (r j : ℤ)) (fun i ↦ (a i : ℤ)) (fun i ↦ (z i : ℤ)) t :=
    fun t ↦ Int.toNat_of_nonneg (by rw [buildGapVecPlus_def]; dsimp only; split_ifs <;> positivity)
  have hbnd : HasFixedBoundary3 (3 * k + 1) k (fun j ↦ (r j : ℤ)) (fun t ↦ (v t : ℤ)) := by
    rw [funext hv]
    exact hasFixedBoundary3_buildGapVecPlus k (fun j ↦ (r j : ℤ)) (fun i ↦ (a i : ℤ))
      (fun i ↦ (z i : ℤ))
  have hR : natCoordsR (3 * k + 1) k v = r :=
    funext fun j ↦ Nat.cast_injective ((hasFixedBoundary3_iff.mp hbnd).2 j)
  have hA : natCoordsAPlus k v = a := funext fun i ↦ Nat.cast_injective <| by
    have hv' := hv (3 * ((k : ℤ) - ((i : ℕ) + 1)) + 2)
    rw [natCoordsAPlus_apply, hv']
    simpa [coordsAPlus_apply] using congrFun (coordsAPlus_buildGapVecPlus k
      (fun j ↦ (r j : ℤ)) (fun i ↦ (a i : ℤ)) (fun i ↦ (z i : ℤ))) i
  have hZ : natCoordsZPlus k v = z := funext fun i ↦ Nat.cast_injective <| by
    have hv' := hv (3 * ((k : ℤ) - ((i : ℕ) + 1)) + 1)
    rw [natCoordsZPlus_apply, hv']
    simpa [coordsZPlus_apply] using congrFun (coordsZPlus_buildGapVecPlus k
      (fun j ↦ (r j : ℤ)) (fun i ↦ (a i : ℤ)) (fun i ↦ (z i : ℤ))) i
  exact ⟨hv, hR, hA, hZ, hbnd⟩

private lemma sigma_admissible_ext {k ℓ : ℕ} {F : (Fin k → ℕ) → Fin ℓ → ℕ}
    {G : (Fin k → ℕ) → ℕ}
    {rx ry : Fin k → ℕ} {hrx : Antitone rx} {hry : Antitone ry}
    {ax ay zx zy : Fin ℓ → ℕ}
    {hx : AdmissibleAZ (F rx) (G rx) ax zx} {hy : AdmissibleAZ (F ry) (G ry) ay zy}
    (hr : rx = ry) (ha : ax = ay) (hz : zx = zy) :
    (⟨⟨rx, hrx⟩, ⟨(ax, zx), hx⟩⟩ : Σ r : {r : Fin k → ℕ // Antitone r},
      {p : (Fin ℓ → ℕ) × (Fin ℓ → ℕ) // AdmissibleAZ (F r.1) (G r.1) p.1 p.2}) =
      ⟨⟨ry, hry⟩, ⟨(ay, zy), hy⟩⟩ := by
  subst hr ha hz; rfl

/-- Explicit coordinate equivalence for `AddSubmonoid.semigroupIntCone 3 (3 * k - 1)` (`2 ≤ k`). -/
def semigroupIntConeMinusEquiv {k : ℕ} (hk : 2 ≤ k) :
    AddSubmonoid.semigroupIntCone 3 (3 * k - 1) ≃
      Σ r : {r : Fin k → ℕ // Antitone r},
        {p : (Fin (k - 1) → ℕ) × (Fin (k - 1) → ℕ) //
          AdmissibleAZ (fun i ↦ r.1 ⟨i.1, by omega⟩) (r.1 ⟨k - 1, by omega⟩) p.1 p.2} where
  toFun n :=
    have hn := (mem_semigroupIntCone_three_mul_sub_one_iff hk).mp n.2
    ⟨⟨natCoordsR (3 * k - 1) k n.1, hn.2.1⟩,
      ⟨(natCoordsAMinus k n.1, natCoordsZMinus k n.1), hn.2.2⟩⟩
  invFun x :=
    have hp := toNat_buildGapVecMinus_props (by omega : 1 ≤ k) x.1.1 x.2.1.1 x.2.1.2
    ⟨_, (mem_semigroupIntCone_three_mul_sub_one_iff hk).mpr
      ⟨by rw [hp.2.1]; exact hp.2.2.2.2, hp.2.1.symm ▸ x.1.2,
        by rw [hp.2.1, hp.2.2.1, hp.2.2.2.1]; exact x.2.2⟩⟩
  left_inv n := Subtype.ext <| funext fun t ↦ by
    have hbnd := ((mem_semigroupIntCone_three_mul_sub_one_iff hk).mp n.2).1
    have hA : (fun i ↦ (natCoordsAMinus k n.1 i : ℤ)) = coordsAMinus k (fun s ↦ (n.1 s : ℤ)) :=
      funext fun i ↦ by simp
    have hZ : (fun i ↦ (natCoordsZMinus k n.1 i : ℤ)) = coordsZMinus k (fun s ↦ (n.1 s : ℤ)) :=
      funext fun i ↦ by simp
    dsimp only; rw [hA, hZ, congrFun (buildGapVecMinus_coords (by omega : 1 ≤ k) hbnd) t,
      Int.toNat_natCast]
  right_inv x := by
    rcases x with ⟨⟨r, hr⟩, ⟨⟨a, z⟩, hadm⟩⟩
    have hp := toNat_buildGapVecMinus_props (by omega : 1 ≤ k) r a z
    exact sigma_admissible_ext (F := fun r i ↦ r ⟨i.1, by omega⟩) (G := fun r ↦ r ⟨k - 1, by omega⟩)
      hp.2.1 hp.2.2.1 hp.2.2.2.1

/-- Explicit coordinate equivalence for `AddSubmonoid.semigroupIntCone 3 (3 * k + 1)` (`1 ≤ k`). -/
def semigroupIntConePlusEquiv {k : ℕ} (hk : 1 ≤ k) :
    AddSubmonoid.semigroupIntCone 3 (3 * k + 1) ≃
      Σ r : {r : Fin k → ℕ // Antitone r},
        {p : (Fin k → ℕ) × (Fin k → ℕ) // AdmissibleAZ r.1 (r.1 ⟨k - 1, by omega⟩) p.1 p.2} where
  toFun n :=
    have hn := (mem_semigroupIntCone_three_mul_add_one_iff hk).mp n.2
    ⟨⟨natCoordsR (3 * k + 1) k n.1, hn.2.1⟩,
      ⟨(natCoordsAPlus k n.1, natCoordsZPlus k n.1), hn.2.2⟩⟩
  invFun x :=
    have hp := toNat_buildGapVecPlus_props k x.1.1 x.2.1.1 x.2.1.2
    ⟨_, (mem_semigroupIntCone_three_mul_add_one_iff hk).mpr
      ⟨by rw [hp.2.1]; exact hp.2.2.2.2, hp.2.1.symm ▸ x.1.2,
        by rw [hp.2.1, hp.2.2.1, hp.2.2.2.1]; exact x.2.2⟩⟩
  left_inv n := Subtype.ext <| funext fun t ↦ by
    have hbnd := ((mem_semigroupIntCone_three_mul_add_one_iff hk).mp n.2).1
    have hA : (fun i ↦ (natCoordsAPlus k n.1 i : ℤ)) = coordsAPlus k (fun s ↦ (n.1 s : ℤ)) :=
      funext fun i ↦ by simp
    have hZ : (fun i ↦ (natCoordsZPlus k n.1 i : ℤ)) = coordsZPlus k (fun s ↦ (n.1 s : ℤ)) :=
      funext fun i ↦ by simp
    dsimp only; rw [hA, hZ, congrFun (buildGapVecPlus_coords hbnd) t, Int.toNat_natCast]
  right_inv x := by
    rcases x with ⟨⟨r, hr⟩, ⟨⟨a, z⟩, hadm⟩⟩
    have hp := toNat_buildGapVecPlus_props k r a z
    exact sigma_admissible_ext (F := fun r ↦ r) (G := fun r ↦ r ⟨k - 1, by omega⟩)
      hp.2.1 hp.2.2.1 hp.2.2.2.1

/-! ### §3 Fixed-boundary sums $S_b(\boldsymbol{r})$ and infinite-sum identifications -/

/-- Fixed-boundary series $S_{3k + 1}(\boldsymbol{r})$ (`\eqref{eq:sum-plus}` LHS) as a finite sum
over `admissibleAZFinset`. -/
noncomputable def fixedBoundarySeriesPlus {R : Type*} [CommRing R] (q : R) (k : ℕ)
    (r : Fin k → ℕ) : R :=
  ∑ p ∈ admissibleAZFinset r (if h : 1 ≤ k then r ⟨k - 1, by omega⟩ else 0),
    q ^ (AddSubmonoid.semigroupQuadForm 3 (3 * k + 1)
      (buildGapVecPlus k (fun j ↦ (r j : ℤ)) (fun i ↦ (p.1 i : ℤ)) (fun i ↦ (p.2 i : ℤ)))).toNat *
      fermionicWeightB q r (if h : 1 ≤ k then r ⟨k - 1, by omega⟩ else 0) p.1 p.2

theorem fixedBoundarySeriesPlus_def {R : Type*} [CommRing R] (q : R) (k : ℕ) (r : Fin k → ℕ) :
    fixedBoundarySeriesPlus q k r =
      ∑ p ∈ admissibleAZFinset r (if h : 1 ≤ k then r ⟨k - 1, by omega⟩ else 0),
        q ^ (AddSubmonoid.semigroupQuadForm 3 (3 * k + 1)
          (buildGapVecPlus k (fun j ↦ (r j : ℤ)) (fun i ↦ (p.1 i : ℤ))
            (fun i ↦ (p.2 i : ℤ)))).toNat *
          fermionicWeightB q r (if h : 1 ≤ k then r ⟨k - 1, by omega⟩ else 0) p.1 p.2 := by rfl

/-- Evaluation of `fixedBoundarySeriesPlus` for `1 ≤ k` via `expPlus`. -/
theorem fixedBoundarySeriesPlus_of_one_le {R : Type*} [CommRing R] (q : R) {k : ℕ} (hk : 1 ≤ k)
    (r : Fin k → ℕ) :
    fixedBoundarySeriesPlus q k r =
      ∑ p ∈ admissibleAZFinset r (r ⟨k - 1, by omega⟩),
        q ^ ((∑ j : Fin k, (r j : ℤ) ^ 2) +
          expPlus (fun j ↦ (r j : ℤ)) (fun i ↦ (p.1 i : ℤ)) (fun i ↦ (p.2 i : ℤ))).toNat *
          fermionicWeightB q r (r ⟨k - 1, by omega⟩) p.1 p.2 := by
  rw [fixedBoundarySeriesPlus_def, dite_eq_left_of_eq_true (eq_true hk)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hbnd := hasFixedBoundary3_buildGapVecPlus k (fun j ↦ (r j : ℤ)) (fun i ↦ (p.1 i : ℤ))
    (fun i ↦ (p.2 i : ℤ))
  rw [semigroupQuadForm_three_mul_add_one hk hbnd, coordsAPlus_buildGapVecPlus,
    coordsZPlus_buildGapVecPlus]

/-- For `1 ≤ k` and `Antitone r`, `fixedBoundarySeriesPlus q k r` over `ℂ` equals the infinite sum
over all `HasFixedBoundary3` integer vectors (left-hand side of `\eqref{eq:sum-plus}`). -/
theorem fixedBoundarySeriesPlus_eq_tsum (q : ℂ) {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ}
    (hr : Antitone r) :
    fixedBoundarySeriesPlus q k r =
      ∑' n : {n : ℤ → ℤ // HasFixedBoundary3 (3 * k + 1) k (fun j ↦ (r j : ℤ)) n},
        q ^ AddSubmonoid.semigroupQuadForm 3 (3 * k + 1) n.1 *
          fixedBoundaryGaussianPlus q k r n.1 := by
  classical
  rw [fixedBoundarySeriesPlus_def, dite_eq_left_of_eq_true (eq_true hk)]
  let e : ((Fin k → ℤ) × (Fin k → ℤ)) ≃
      {n : ℤ → ℤ // HasFixedBoundary3 (3 * k + 1) k (fun j ↦ (r j : ℤ)) n} :=
    { toFun := fun p ↦ ⟨buildGapVecPlus k (fun j ↦ (r j : ℤ)) p.1 p.2,
        hasFixedBoundary3_buildGapVecPlus k _ p.1 p.2⟩
      invFun := fun n ↦ (coordsAPlus k n.1, coordsZPlus k n.1)
      left_inv := fun p ↦ Prod.ext (coordsAPlus_buildGapVecPlus k _ p.1 p.2)
        (coordsZPlus_buildGapVecPlus k _ p.1 p.2)
      right_inv := fun n ↦ Subtype.ext (buildGapVecPlus_coords n.2) }
  rw [← e.tsum_eq]
  let S : Finset ((Fin k → ℤ) × (Fin k → ℤ)) :=
    (admissibleAZFinset r (r ⟨k - 1, by omega⟩)).map
      ⟨fun p ↦ (fun i ↦ (p.1 i : ℤ), fun i ↦ (p.2 i : ℤ)), fun p₁ p₂ h ↦
        Prod.ext (funext fun i ↦ Nat.cast_injective (congrFun (congrArg Prod.fst h) i))
          (funext fun i ↦ Nat.cast_injective (congrFun (congrArg Prod.snd h) i))⟩
  have hvan (p : (Fin k → ℤ) × (Fin k → ℤ)) (hp : p ∉ S) :
      q ^ AddSubmonoid.semigroupQuadForm 3 (3 * k + 1) (e p).1 *
        fixedBoundaryGaussianPlus q k r (e p).1 = 0 := by
    suffices hB : fixedBoundaryGaussianPlus q k r (e p).1 = 0 by rw [hB, mul_zero]
    by_contra hne
    rw [fixedBoundaryGaussianPlus_eq_intFermionicWeightB q hk (e p).2] at hne
    have he_val : (e p).1 = buildGapVecPlus k (fun j ↦ (r j : ℤ)) p.1 p.2 := rfl
    rw [he_val, coordsAPlus_buildGapVecPlus, coordsZPlus_buildGapVecPlus] at hne
    obtain ⟨ha, hz, hadm⟩ := admissibleAZ_of_intFermionicWeightB_ne_zero hne
    exact hp (Finset.mem_map.mpr ⟨((fun i ↦ (p.1 i).toNat), (fun i ↦ (p.2 i).toNat)),
      mem_admissibleAZFinset.mpr hadm,
      Prod.ext (funext fun i ↦ Int.toNat_of_nonneg (ha i))
        (funext fun i ↦ Int.toNat_of_nonneg (hz i))⟩)
  rw [tsum_eq_sum hvan, Finset.sum_map]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hadm := mem_admissibleAZFinset.mp hp
  have hprops := toNat_buildGapVecPlus_props k r p.1 p.2
  let cElem := (semigroupIntConePlusEquiv hk).symm ⟨⟨r, hr⟩, ⟨p, hadm⟩⟩
  let vZ := buildGapVecPlus k (fun j ↦ (r j : ℤ)) (fun i ↦ (p.1 i : ℤ)) (fun i ↦ (p.2 i : ℤ))
  have hQ_nn : 0 ≤ AddSubmonoid.semigroupQuadForm 3 (3 * k + 1) vZ := by
    rw [show vZ = fun t ↦ (cElem.1 t : ℤ) from (funext hprops.1).symm]
    exact AddSubmonoid.semigroupQuadForm_nonneg_of_mem_semigroupIntCone (by decide) (by omega)
      (coprime_three_mul_add_one k) cElem.2
  have hB : fixedBoundaryGaussianPlus q k r vZ =
      fermionicWeightB q r (r ⟨k - 1, by omega⟩) p.1 p.2 := by
    rw [fixedBoundaryGaussianPlus_eq_intFermionicWeightB q hk
      (hasFixedBoundary3_buildGapVecPlus k _ _ _)]
    rw [coordsAPlus_buildGapVecPlus, coordsZPlus_buildGapVecPlus,
      intFermionicWeightB_natCast_of_admissibleAZ q hadm]
  change q ^ (AddSubmonoid.semigroupQuadForm 3 (3 * k + 1) vZ).toNat *
      fermionicWeightB q r (r ⟨k - 1, by omega⟩) p.1 p.2 =
    q ^ AddSubmonoid.semigroupQuadForm 3 (3 * k + 1) vZ * fixedBoundaryGaussianPlus q k r vZ
  rw [hB, ← zpow_natCast q, Int.toNat_of_nonneg hQ_nn]

/-- Fixed-boundary series $S_{3k - 1}(\boldsymbol{r})$ (`\eqref{eq:sum-minus}` LHS) as a finite sum
over `admissibleAZFinset`. -/
noncomputable def fixedBoundarySeriesMinus {R : Type*} [CommRing R] (q : R) (k : ℕ)
    (r : Fin k → ℕ) : R :=
  ∑ p ∈ admissibleAZFinset (fun i : Fin (k - 1) ↦ r ⟨i.1, by omega⟩)
      (if h : 1 ≤ k then r ⟨k - 1, by omega⟩ else 0),
    q ^ (AddSubmonoid.semigroupQuadForm 3 (3 * k - 1)
      (buildGapVecMinus k (fun j ↦ (r j : ℤ)) (fun i ↦ (p.1 i : ℤ)) (fun i ↦ (p.2 i : ℤ)))).toNat *
      fermionicWeightB q (fun i : Fin (k - 1) ↦ r ⟨i.1, by omega⟩)
        (if h : 1 ≤ k then r ⟨k - 1, by omega⟩ else 0) p.1 p.2

theorem fixedBoundarySeriesMinus_def {R : Type*} [CommRing R] (q : R) (k : ℕ) (r : Fin k → ℕ) :
    fixedBoundarySeriesMinus q k r =
      ∑ p ∈ admissibleAZFinset (fun i : Fin (k - 1) ↦ r ⟨i.1, by omega⟩)
          (if h : 1 ≤ k then r ⟨k - 1, by omega⟩ else 0),
        q ^ (AddSubmonoid.semigroupQuadForm 3 (3 * k - 1)
          (buildGapVecMinus k (fun j ↦ (r j : ℤ)) (fun i ↦ (p.1 i : ℤ))
            (fun i ↦ (p.2 i : ℤ)))).toNat *
          fermionicWeightB q (fun i : Fin (k - 1) ↦ r ⟨i.1, by omega⟩)
            (if h : 1 ≤ k then r ⟨k - 1, by omega⟩ else 0) p.1 p.2 := by rfl

/-- Evaluation of `fixedBoundarySeriesMinus` for `2 ≤ k` via `expMinus`. -/
theorem fixedBoundarySeriesMinus_of_two_le {R : Type*} [CommRing R] (q : R) {k : ℕ} (hk : 2 ≤ k)
    (r : Fin k → ℕ) :
    fixedBoundarySeriesMinus q k r =
      ∑ p ∈ admissibleAZFinset (fun i : Fin (k - 1) ↦ r ⟨i.1, by omega⟩) (r ⟨k - 1, by omega⟩),
        q ^ ((∑ j : Fin k, (r j : ℤ) ^ 2) +
          expMinus (fun i : Fin (k - 1) ↦ (r ⟨i.1, by omega⟩ : ℤ)) (r ⟨k - 1, by omega⟩ : ℤ)
            (fun i ↦ (p.1 i : ℤ)) (fun i ↦ (p.2 i : ℤ))).toNat *
          fermionicWeightB q (fun i : Fin (k - 1) ↦ r ⟨i.1, by omega⟩) (r ⟨k - 1, by omega⟩)
            p.1 p.2 := by
  have hk1 : 1 ≤ k := by omega
  rw [fixedBoundarySeriesMinus_def, dite_eq_left_of_eq_true (eq_true hk1)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hbnd := hasFixedBoundary3_buildGapVecMinus hk1 (fun j ↦ (r j : ℤ)) (fun i ↦ (p.1 i : ℤ))
    (fun i ↦ (p.2 i : ℤ))
  rw [semigroupQuadForm_three_mul_sub_one hk hbnd, coordsAMinus_buildGapVecMinus,
    coordsZMinus_buildGapVecMinus]

/-- For `2 ≤ k` and `Antitone r`, `fixedBoundarySeriesMinus q k r` over `ℂ` equals the infinite sum
over all `HasFixedBoundary3` integer vectors (left-hand side of `\eqref{eq:sum-minus}`). -/
theorem fixedBoundarySeriesMinus_eq_tsum (q : ℂ) {k : ℕ} (hk : 2 ≤ k) {r : Fin k → ℕ}
    (hr : Antitone r) :
    fixedBoundarySeriesMinus q k r =
      ∑' n : {n : ℤ → ℤ // HasFixedBoundary3 (3 * k - 1) k (fun j ↦ (r j : ℤ)) n},
        q ^ AddSubmonoid.semigroupQuadForm 3 (3 * k - 1) n.1 *
          fixedBoundaryGaussianMinus q k r n.1 := by
  classical
  have hk1 : 1 ≤ k := by omega
  rw [fixedBoundarySeriesMinus_def, dite_eq_left_of_eq_true (eq_true hk1)]
  let e : ((Fin (k - 1) → ℤ) × (Fin (k - 1) → ℤ)) ≃
      {n : ℤ → ℤ // HasFixedBoundary3 (3 * k - 1) k (fun j ↦ (r j : ℤ)) n} :=
    { toFun := fun p ↦ ⟨buildGapVecMinus k (fun j ↦ (r j : ℤ)) p.1 p.2,
        hasFixedBoundary3_buildGapVecMinus hk1 _ p.1 p.2⟩
      invFun := fun n ↦ (coordsAMinus k n.1, coordsZMinus k n.1)
      left_inv := fun p ↦ Prod.ext (coordsAMinus_buildGapVecMinus k _ p.1 p.2)
        (coordsZMinus_buildGapVecMinus k _ p.1 p.2)
      right_inv := fun n ↦ Subtype.ext (buildGapVecMinus_coords hk1 n.2) }
  rw [← e.tsum_eq]
  let S : Finset ((Fin (k - 1) → ℤ) × (Fin (k - 1) → ℤ)) :=
    (admissibleAZFinset (fun i : Fin (k - 1) ↦ r ⟨i.1, by omega⟩) (r ⟨k - 1, by omega⟩)).map
      ⟨fun p ↦ (fun i ↦ (p.1 i : ℤ), fun i ↦ (p.2 i : ℤ)), fun p₁ p₂ h ↦
        Prod.ext (funext fun i ↦ Nat.cast_injective (congrFun (congrArg Prod.fst h) i))
          (funext fun i ↦ Nat.cast_injective (congrFun (congrArg Prod.snd h) i))⟩
  have hvan (p : (Fin (k - 1) → ℤ) × (Fin (k - 1) → ℤ)) (hp : p ∉ S) :
      q ^ AddSubmonoid.semigroupQuadForm 3 (3 * k - 1) (e p).1 *
        fixedBoundaryGaussianMinus q k r (e p).1 = 0 := by
    suffices hB : fixedBoundaryGaussianMinus q k r (e p).1 = 0 by rw [hB, mul_zero]
    by_contra hne
    rw [fixedBoundaryGaussianMinus_eq_intFermionicWeightB q hk (e p).2] at hne
    have he_val : (e p).1 = buildGapVecMinus k (fun j ↦ (r j : ℤ)) p.1 p.2 := rfl
    rw [he_val, coordsAMinus_buildGapVecMinus, coordsZMinus_buildGapVecMinus] at hne
    obtain ⟨ha, hz, hadm⟩ := admissibleAZ_of_intFermionicWeightB_ne_zero hne
    exact hp (Finset.mem_map.mpr ⟨((fun i ↦ (p.1 i).toNat), (fun i ↦ (p.2 i).toNat)),
      mem_admissibleAZFinset.mpr hadm,
      Prod.ext (funext fun i ↦ Int.toNat_of_nonneg (ha i))
        (funext fun i ↦ Int.toNat_of_nonneg (hz i))⟩)
  rw [tsum_eq_sum hvan, Finset.sum_map]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hadm := mem_admissibleAZFinset.mp hp
  have hprops := toNat_buildGapVecMinus_props hk1 r p.1 p.2
  let cElem := (semigroupIntConeMinusEquiv hk).symm ⟨⟨r, hr⟩, ⟨p, hadm⟩⟩
  let vZ := buildGapVecMinus k (fun j ↦ (r j : ℤ)) (fun i ↦ (p.1 i : ℤ)) (fun i ↦ (p.2 i : ℤ))
  have hQ_nn : 0 ≤ AddSubmonoid.semigroupQuadForm 3 (3 * k - 1) vZ := by
    rw [show vZ = fun t ↦ (cElem.1 t : ℤ) from (funext hprops.1).symm]
    exact AddSubmonoid.semigroupQuadForm_nonneg_of_mem_semigroupIntCone (by decide) (by omega)
      (coprime_three_mul_sub_one hk1) cElem.2
  have hB : fixedBoundaryGaussianMinus q k r vZ =
      fermionicWeightB q (fun i ↦ r ⟨i.1, by omega⟩) (r ⟨k - 1, by omega⟩) p.1 p.2 := by
    rw [fixedBoundaryGaussianMinus_eq_intFermionicWeightB q hk
      (hasFixedBoundary3_buildGapVecMinus hk1 _ _ _)]
    rw [coordsAMinus_buildGapVecMinus, coordsZMinus_buildGapVecMinus,
      intFermionicWeightB_natCast_of_admissibleAZ q hadm]
  change q ^ (AddSubmonoid.semigroupQuadForm 3 (3 * k - 1) vZ).toNat *
      fermionicWeightB q (fun i ↦ r ⟨i.1, by omega⟩) (r ⟨k - 1, by omega⟩) p.1 p.2 =
    q ^ AddSubmonoid.semigroupQuadForm 3 (3 * k - 1) vZ * fixedBoundaryGaussianMinus q k r vZ
  rw [hB, ← zpow_natCast q, Int.toNat_of_nonneg hQ_nn]

/-! ### §4 Pochhammer product decompositions (`\eqref{eq:Poch-minus}`, `\eqref{eq:Poch-plus}`) -/

private lemma prod_rev_Ico {M : Type*} [CommMonoid M] (a m : ℕ) (F : ℕ → M) :
    (∏ t ∈ Finset.Ico a (a + m), F t) = ∏ i : Fin m, F (a + m - 1 - i.1) :=
  Finset.prod_bij (fun t ht ↦ ⟨a + m - 1 - t, by rw [Finset.mem_Ico] at ht; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun t₁ ht₁ t₂ ht₂ h ↦ by
      have h' := congrArg Fin.val h; dsimp at h'; rw [Finset.mem_Ico] at ht₁ ht₂; omega)
    (fun i _ ↦ ⟨a + m - 1 - i.1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by ext; dsimp; omega⟩)
    (fun t ht ↦ by rw [Finset.mem_Ico] at ht; dsimp; congr 1; omega)

private lemma prod_rev_range {M : Type*} [CommMonoid M] (m : ℕ) (F : ℕ → M) :
    (∏ t ∈ Finset.range m, F t) = ∏ i : Fin m, F (m - 1 - i.1) := by
  simpa [Nat.zero_add] using prod_rev_Ico 0 m F

private lemma prod_pairGapFinset_three_mul_sub_one {M : Type*} [CommMonoid M] {k : ℕ} (hk : 1 ≤ k)
    (F : ℕ → M) :
    ∏ g ∈ AddSubmonoid.pairGapFinset 3 (3 * k - 1), F g =
      (∏ j : Fin k, F (3 * (2 * k - 2 - j.1) + 1)) *
        (∏ i : Fin (k - 1), F (3 * (k - 2 - i.1) + 1)) *
        (∏ i : Fin (k - 1), F (3 * (k - 2 - i.1) + 2)) := by
  rw [pairGapFinset_three_mul_sub_one hk, Finset.prod_union (disjoint_gapProg_three_mul_sub_one k),
    Finset.prod_image fun _ _ _ _ h ↦ by omega, Finset.prod_image fun _ _ _ _ h ↦ by omega]
  have hsplit : Finset.range (2 * k - 1) =
      Finset.range (k - 1) ∪ Finset.Ico (k - 1) (k - 1 + k) := by
    ext t; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (k - 1)) (Finset.Ico (k - 1) (k - 1 + k)) := by
    rw [Finset.disjoint_left]; intro t ht1 ht2
    rw [Finset.mem_range] at ht1; rw [Finset.mem_Ico] at ht2; omega
  rw [hsplit, Finset.prod_union hdisj, prod_rev_range (k - 1) (fun t ↦ F (3 * t + 1)),
    prod_rev_Ico (k - 1) k (fun t ↦ F (3 * t + 1)),
    prod_rev_range (k - 1) (fun t ↦ F (3 * t + 2)),
    show k - 1 - 1 = k - 2 by omega, show k - 1 + k - 1 = 2 * k - 2 by omega]
  ac_rfl

private lemma prod_pairGapFinset_three_mul_add_one {M : Type*} [CommMonoid M] (k : ℕ) (F : ℕ → M) :
    ∏ g ∈ AddSubmonoid.pairGapFinset 3 (3 * k + 1), F g =
      (∏ j : Fin k, F (3 * (2 * k - 1 - j.1) + 2)) *
        (∏ i : Fin k, F (3 * (k - 1 - i.1) + 2)) *
        (∏ i : Fin k, F (3 * (k - 1 - i.1) + 1)) := by
  rw [pairGapFinset_three_mul_add_one, Finset.prod_union (disjoint_gapProg_three_mul_add_one k),
    Finset.prod_image fun _ _ _ _ h ↦ by omega, Finset.prod_image fun _ _ _ _ h ↦ by omega]
  have hsplit : Finset.range (2 * k) = Finset.range k ∪ Finset.Ico k (k + k) := by
    ext t; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range k) (Finset.Ico k (k + k)) := by
    rw [Finset.disjoint_left]; intro t ht1 ht2
    rw [Finset.mem_range] at ht1; rw [Finset.mem_Ico] at ht2; omega
  rw [hsplit, Finset.prod_union hdisj, prod_rev_range k (fun t ↦ F (3 * t + 1)),
    prod_rev_range k (fun t ↦ F (3 * t + 2)), prod_rev_Ico k k (fun t ↦ F (3 * t + 2)),
    show k + k - 1 = 2 * k - 1 by omega]
  ac_rfl

private lemma poch_cancel_small {q : ℂ} (hq : ‖q‖ < 1) {u v : ℕ} :
    TauCeti.qPochhammer q q (u - 0) /
      (TauCeti.qPochhammer q q (u - v) * TauCeti.qPochhammer q q (u - 0)) =
      (TauCeti.qPochhammer q q (u - v))⁻¹ := by
  rw [Nat.sub_zero]; have hp := qPochhammer_self_ne_zero hq u; field_simp [hp]

/-- Explicit Pochhammer decomposition `\eqref{eq:Poch-minus}` for $b = 3k - 1$ (`2 ≤ k`). -/
theorem semigroupPochhammerProd_three_mul_sub_one_expanded {k : ℕ} (hk : 2 ≤ k) {q : ℂ}
    (hq : ‖q‖ < 1) {n : ℤ → ℕ} (hn : n ∈ AddSubmonoid.semigroupIntCone 3 (3 * k - 1)) :
    let r := natCoordsR (3 * k - 1) k n
    let a := natCoordsAMinus k n
    let z := natCoordsZMinus k n
    AddSubmonoid.semigroupPochhammerProd 3 (3 * k - 1) n q =
      (∏ i : Fin (k - 1),
        TauCeti.qPochhammer q q
            (r ⟨i.1, by omega⟩ - if h : i.1 + 1 < k - 1 then z ⟨i.1 + 1, h⟩ else 0) /
          (TauCeti.qPochhammer q q (r ⟨i.1, by omega⟩ - r ⟨i.1 + 1, by omega⟩) *
            TauCeti.qPochhammer q q (r ⟨i.1, by omega⟩ - z i))) *
        (TauCeti.qPochhammer q q (r ⟨k - 1, by omega⟩ - a ⟨0, by omega⟩))⁻¹ *
        ∏ i : Fin (k - 1),
          (TauCeti.qPochhammer q q
              (a i - if h : i.1 + 1 < k - 1 then a ⟨i.1 + 1, h⟩ else 0) *
            TauCeti.qPochhammer q q
              (z i - if h : i.1 + 1 < k - 1 then z ⟨i.1 + 1, h⟩ else 0))⁻¹ := by
  intro r a z
  have hsupp := (hasFixedBoundary3_natCast_iff _ _ _).mp
    ((mem_semigroupIntCone_three_mul_sub_one_iff hk).mp hn).1
  have hneg {t : ℤ} (ht : t < 0) : n t = 0 := hsupp t fun g _ ↦ by omega
  let b := 3 * k - 1
  let F (g : ℕ) : ℂ :=
    TauCeti.qPochhammer q q (n (g : ℤ) - n ((g : ℤ) - ((3 + b : ℕ) : ℤ))) /
      (TauCeti.qPochhammer q q (n (g : ℤ) - n ((g : ℤ) - (3 : ℕ))) *
        TauCeti.qPochhammer q q (n (g : ℤ) - n ((g : ℤ) - (b : ℕ))))
  rw [AddSubmonoid.semigroupPochhammerProd_def, prod_pairGapFinset_three_mul_sub_one (by omega) F]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - 1 ≠ 0)
  obtain rfl : k = m + 2 := by omega
  rw [Fin.prod_univ_castSucc (n := m + 1) (f := fun j : Fin (m + 2) ↦
    F (3 * (2 * (m + 2) - 2 - j.1) + 1))]
  have hR_init : (∏ i : Fin (m + 1), F (3 * (2 * (m + 2) - 2 - (i.castSucc : ℕ)) + 1)) =
      ∏ i : Fin (m + 2 - 1),
        TauCeti.qPochhammer q q
            (r ⟨i.1, by omega⟩ - if h : i.1 + 1 < m + 2 - 1 then z ⟨i.1 + 1, h⟩ else 0) /
          (TauCeti.qPochhammer q q (r ⟨i.1, by omega⟩ - r ⟨i.1 + 1, by omega⟩) *
            TauCeti.qPochhammer q q (r ⟨i.1, by omega⟩ - z i)) :=
    Finset.prod_congr rfl fun i _ ↦ by
      have hi := i.2; dsimp only [F, b, Fin.val_castSucc]
      have h1 : n ((3 * (2 * (m + 2) - 2 - i.1) + 1 : ℕ) : ℤ) = r ⟨i.1, by omega⟩ := by
        simp only [r, natCoordsR_apply]; congr 1; omega
      have h2 : n (((3 * (2 * (m + 2) - 2 - i.1) + 1 : ℕ) : ℤ) - (3 : ℕ)) =
          r ⟨i.1 + 1, by omega⟩ := by simp only [r, natCoordsR_apply]; congr 1; omega
      have h3 : n (((3 * (2 * (m + 2) - 2 - i.1) + 1 : ℕ) : ℤ) -
          ((3 * (m + 2) - 1 : ℕ) : ℤ)) = z i := by
        simp only [z, natCoordsZMinus_apply]; congr 1; omega
      have h4 : n (((3 * (2 * (m + 2) - 2 - i.1) + 1 : ℕ) : ℤ) -
          ((3 + (3 * (m + 2) - 1) : ℕ) : ℤ)) =
          if h : i.1 + 1 < m + 2 - 1 then z ⟨i.1 + 1, h⟩ else 0 := by
        split_ifs with hlt
        · simp only [z, natCoordsZMinus_apply]; congr 1; omega
        · exact hneg (by omega)
      rw [h1, h2, h3, h4]
  have hR_last : F (3 * (2 * (m + 2) - 2 - (Fin.last (m + 1) : ℕ)) + 1) =
      (TauCeti.qPochhammer q q (r ⟨m + 2 - 1, by omega⟩ - a ⟨0, by omega⟩))⁻¹ := by
    dsimp only [F, b, Fin.val_last]
    have h1 : n ((3 * (2 * (m + 2) - 2 - (m + 1)) + 1 : ℕ) : ℤ) = r ⟨m + 2 - 1, by omega⟩ := by
      simp only [r, natCoordsR_apply]; congr 1; omega
    have h2 : n (((3 * (2 * (m + 2) - 2 - (m + 1)) + 1 : ℕ) : ℤ) - (3 : ℕ)) = a ⟨0, by omega⟩ := by
      simp only [a, natCoordsAMinus_apply]; congr 1; omega
    rw [h1, h2, hneg (by omega), hneg (by omega)]; exact poch_cancel_small hq
  have hA_prod : (∏ i : Fin (m + 2 - 1), F (3 * (m + 2 - 2 - i.1) + 1)) =
      ∏ i : Fin (m + 2 - 1),
        (TauCeti.qPochhammer q q
          (a i - if h : i.1 + 1 < m + 2 - 1 then a ⟨i.1 + 1, h⟩ else 0))⁻¹ :=
    Finset.prod_congr rfl fun i _ ↦ by
      have hi := i.2; dsimp only [F, b]
      have h1 : n ((3 * (m + 2 - 2 - i.1) + 1 : ℕ) : ℤ) = a i := by
        simp only [a, natCoordsAMinus_apply]; congr 1; omega
      have h2 : n (((3 * (m + 2 - 2 - i.1) + 1 : ℕ) : ℤ) - (3 : ℕ)) =
          if h : i.1 + 1 < m + 2 - 1 then a ⟨i.1 + 1, h⟩ else 0 := by
        split_ifs with hlt
        · simp only [a, natCoordsAMinus_apply]; congr 1; omega
        · exact hneg (by omega)
      rw [h1, h2, hneg (by omega), hneg (by omega)]; exact poch_cancel_small hq
  have hZ_prod : (∏ i : Fin (m + 2 - 1), F (3 * (m + 2 - 2 - i.1) + 2)) =
      ∏ i : Fin (m + 2 - 1),
        (TauCeti.qPochhammer q q
          (z i - if h : i.1 + 1 < m + 2 - 1 then z ⟨i.1 + 1, h⟩ else 0))⁻¹ :=
    Finset.prod_congr rfl fun i _ ↦ by
      have hi := i.2; dsimp only [F, b]
      have h1 : n ((3 * (m + 2 - 2 - i.1) + 2 : ℕ) : ℤ) = z i := by
        simp only [z, natCoordsZMinus_apply]; congr 1; omega
      have h2 : n (((3 * (m + 2 - 2 - i.1) + 2 : ℕ) : ℤ) - (3 : ℕ)) =
          if h : i.1 + 1 < m + 2 - 1 then z ⟨i.1 + 1, h⟩ else 0 := by
        split_ifs with hlt
        · simp only [z, natCoordsZMinus_apply]; congr 1; omega
        · exact hneg (by omega)
      rw [h1, h2, hneg (by omega), hneg (by omega)]; exact poch_cancel_small hq
  rw [hR_init, hR_last, hA_prod, hZ_prod, mul_assoc (_ * _), ← Finset.prod_mul_distrib]
  simp_rw [mul_inv]

/-- Explicit Pochhammer decomposition `\eqref{eq:Poch-plus}` for $b = 3k + 1$ (`1 ≤ k`). -/
theorem semigroupPochhammerProd_three_mul_add_one_expanded {k : ℕ} (hk : 1 ≤ k) {q : ℂ}
    (hq : ‖q‖ < 1) {n : ℤ → ℕ} (hn : n ∈ AddSubmonoid.semigroupIntCone 3 (3 * k + 1)) :
    let r := natCoordsR (3 * k + 1) k n
    let a := natCoordsAPlus k n
    let z := natCoordsZPlus k n
    AddSubmonoid.semigroupPochhammerProd 3 (3 * k + 1) n q =
      (∏ i : Fin (k - 1),
        TauCeti.qPochhammer q q (r ⟨i.1, by omega⟩ - z ⟨i.1 + 1, by omega⟩) /
          (TauCeti.qPochhammer q q (r ⟨i.1, by omega⟩ - r ⟨i.1 + 1, by omega⟩) *
            TauCeti.qPochhammer q q (r ⟨i.1, by omega⟩ - z ⟨i.1, by omega⟩))) *
        (TauCeti.qPochhammer q q (r ⟨k - 1, by omega⟩) /
          (TauCeti.qPochhammer q q (r ⟨k - 1, by omega⟩ - a ⟨0, by omega⟩) *
            TauCeti.qPochhammer q q (r ⟨k - 1, by omega⟩ - z ⟨k - 1, by omega⟩))) *
        ∏ i : Fin k,
          (TauCeti.qPochhammer q q (a i - if h : i.1 + 1 < k then a ⟨i.1 + 1, h⟩ else 0) *
            TauCeti.qPochhammer q q (z i - if h : i.1 + 1 < k then z ⟨i.1 + 1, h⟩ else 0))⁻¹ := by
  intro r a z
  have hsupp := (hasFixedBoundary3_natCast_iff _ _ _).mp
    ((mem_semigroupIntCone_three_mul_add_one_iff hk).mp hn).1
  have hneg {t : ℤ} (ht : t < 0) : n t = 0 := hsupp t fun g _ ↦ by omega
  let b := 3 * k + 1
  let F (g : ℕ) : ℂ :=
    TauCeti.qPochhammer q q (n (g : ℤ) - n ((g : ℤ) - ((3 + b : ℕ) : ℤ))) /
      (TauCeti.qPochhammer q q (n (g : ℤ) - n ((g : ℤ) - (3 : ℕ))) *
        TauCeti.qPochhammer q q (n (g : ℤ) - n ((g : ℤ) - (b : ℕ))))
  rw [AddSubmonoid.semigroupPochhammerProd_def, prod_pairGapFinset_three_mul_add_one k F]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Fin.prod_univ_castSucc (n := m) (f := fun j : Fin (m + 1) ↦
    F (3 * (2 * (m + 1) - 1 - j.1) + 2))]
  have hR_init : (∏ i : Fin m, F (3 * (2 * (m + 1) - 1 - (i.castSucc : ℕ)) + 2)) =
      ∏ i : Fin (m + 1 - 1),
        TauCeti.qPochhammer q q (r ⟨i.1, by omega⟩ - z ⟨i.1 + 1, by omega⟩) /
          (TauCeti.qPochhammer q q (r ⟨i.1, by omega⟩ - r ⟨i.1 + 1, by omega⟩) *
            TauCeti.qPochhammer q q (r ⟨i.1, by omega⟩ - z ⟨i.1, by omega⟩)) :=
    Finset.prod_congr rfl fun i _ ↦ by
      have hi := i.2; dsimp only [F, b, Fin.val_castSucc]
      have h1 : n ((3 * (2 * (m + 1) - 1 - i.1) + 2 : ℕ) : ℤ) = r ⟨i.1, by omega⟩ := by
        simp only [r, natCoordsR_apply]; congr 1; omega
      have h2 : n (((3 * (2 * (m + 1) - 1 - i.1) + 2 : ℕ) : ℤ) - (3 : ℕ)) =
          r ⟨i.1 + 1, by omega⟩ := by simp only [r, natCoordsR_apply]; congr 1; omega
      have h3 : n (((3 * (2 * (m + 1) - 1 - i.1) + 2 : ℕ) : ℤ) -
          ((3 * (m + 1) + 1 : ℕ) : ℤ)) = z ⟨i.1, by omega⟩ := by
        simp only [z, natCoordsZPlus_apply]; congr 1; omega
      have h4 : n (((3 * (2 * (m + 1) - 1 - i.1) + 2 : ℕ) : ℤ) -
          ((3 + (3 * (m + 1) + 1) : ℕ) : ℤ)) = z ⟨i.1 + 1, by omega⟩ := by
        simp only [z, natCoordsZPlus_apply]; congr 1; omega
      rw [h1, h2, h3, h4]
  have hR_last : F (3 * (2 * (m + 1) - 1 - (Fin.last m : ℕ)) + 2) =
      TauCeti.qPochhammer q q (r ⟨m + 1 - 1, by omega⟩) /
        (TauCeti.qPochhammer q q (r ⟨m + 1 - 1, by omega⟩ - a ⟨0, by omega⟩) *
          TauCeti.qPochhammer q q (r ⟨m + 1 - 1, by omega⟩ - z ⟨m + 1 - 1, by omega⟩)) := by
    dsimp only [F, b, Fin.val_last]
    have h1 : n ((3 * (2 * (m + 1) - 1 - m) + 2 : ℕ) : ℤ) = r ⟨m + 1 - 1, by omega⟩ := by
      simp only [r, natCoordsR_apply]; congr 1; omega
    have h2 : n (((3 * (2 * (m + 1) - 1 - m) + 2 : ℕ) : ℤ) - (3 : ℕ)) = a ⟨0, by omega⟩ := by
      simp only [a, natCoordsAPlus_apply]; congr 1; omega
    have h3 : n (((3 * (2 * (m + 1) - 1 - m) + 2 : ℕ) : ℤ) - ((3 * (m + 1) + 1 : ℕ) : ℤ)) =
        z ⟨m + 1 - 1, by omega⟩ := by simp only [z, natCoordsZPlus_apply]; congr 1; omega
    rw [h1, h2, h3, hneg (by omega), Nat.sub_zero]
  have hA_prod : (∏ i : Fin (m + 1), F (3 * (m + 1 - 1 - i.1) + 2)) =
      ∏ i : Fin (m + 1),
        (TauCeti.qPochhammer q q
          (a i - if h : i.1 + 1 < m + 1 then a ⟨i.1 + 1, h⟩ else 0))⁻¹ :=
    Finset.prod_congr rfl fun i _ ↦ by
      have hi := i.2; dsimp only [F, b]
      have h1 : n ((3 * (m + 1 - 1 - i.1) + 2 : ℕ) : ℤ) = a i := by
        simp only [a, natCoordsAPlus_apply]; congr 1; omega
      have h2 : n (((3 * (m + 1 - 1 - i.1) + 2 : ℕ) : ℤ) - (3 : ℕ)) =
          if h : i.1 + 1 < m + 1 then a ⟨i.1 + 1, h⟩ else 0 := by
        split_ifs with hlt
        · simp only [a, natCoordsAPlus_apply]; congr 1; omega
        · exact hneg (by omega)
      rw [h1, h2, hneg (by omega), hneg (by omega)]; exact poch_cancel_small hq
  have hZ_prod : (∏ i : Fin (m + 1), F (3 * (m + 1 - 1 - i.1) + 1)) =
      ∏ i : Fin (m + 1),
        (TauCeti.qPochhammer q q
          (z i - if h : i.1 + 1 < m + 1 then z ⟨i.1 + 1, h⟩ else 0))⁻¹ :=
    Finset.prod_congr rfl fun i _ ↦ by
      have hi := i.2; dsimp only [F, b]
      have h1 : n ((3 * (m + 1 - 1 - i.1) + 1 : ℕ) : ℤ) = z i := by
        simp only [z, natCoordsZPlus_apply]; congr 1; omega
      have h2 : n (((3 * (m + 1 - 1 - i.1) + 1 : ℕ) : ℤ) - (3 : ℕ)) =
          if h : i.1 + 1 < m + 1 then z ⟨i.1 + 1, h⟩ else 0 := by
        split_ifs with hlt
        · simp only [z, natCoordsZPlus_apply]; congr 1; omega
        · exact hneg (by omega)
      rw [h1, h2, hneg (by omega), hneg (by omega)]; exact poch_cancel_small hq
  rw [hR_init, hR_last, hA_prod, hZ_prod, mul_assoc (_ * _), ← Finset.prod_mul_distrib]
  simp_rw [mul_inv]

private lemma chain_factor_eq_inv {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ}
    (hr : Antitone r) :
    (TauCeti.qPochhammer q q (r ⟨0, by omega⟩))⁻¹ *
        (∏ i : Fin (k - 1), QAnalogue.qBinom q (r ⟨i.1, by omega⟩) (r ⟨i.1 + 1, by omega⟩)) =
      (TauCeti.qPochhammer q q (r ⟨k - 1, by omega⟩) *
        ∏ i : Fin (k - 1),
          TauCeti.qPochhammer q q (r ⟨i.1, by omega⟩ - r ⟨i.1 + 1, by omega⟩))⁻¹ := by
  let u : ℕ → ℕ := fun t ↦ if h : t < k then r ⟨t, h⟩ else 0
  have hu_at {t : ℕ} (ht : t < k) : u t = r ⟨t, ht⟩ := dite_eq_left_of_eq_true (eq_true ht)
  have hu := prod_qBinom_chain_range q u (k - 1) fun t ht ↦ by
    rw [hu_at (by omega), hu_at (by omega)]; exact (antitone_fin_iff_succ.mp hr) ⟨t, ht⟩
  have h1 : (∏ t ∈ Finset.range (k - 1), QAnalogue.qBinom q (u t) (u (t + 1))) =
      ∏ i : Fin (k - 1), QAnalogue.qBinom q (r ⟨i.1, by omega⟩) (r ⟨i.1 + 1, by omega⟩) := by
    rw [← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [hu_at (by omega), hu_at (by omega)]
  have h2 : (∏ t ∈ Finset.range (k - 1), TauCeti.qPochhammer q q (u t - u (t + 1))) =
      ∏ i : Fin (k - 1),
        TauCeti.qPochhammer q q (r ⟨i.1, by omega⟩ - r ⟨i.1 + 1, by omega⟩) := by
    rw [← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [hu_at (by omega), hu_at (by omega)]
  rw [h1, h2, hu_at (by omega : k - 1 < k), hu_at (by omega : 0 < k)] at hu
  have hp0 := qPochhammer_self_ne_zero hq (r ⟨0, by omega⟩)
  have hp_rhs : TauCeti.qPochhammer q q (r ⟨k - 1, by omega⟩) *
      (∏ i : Fin (k - 1),
        TauCeti.qPochhammer q q (r ⟨i.1, by omega⟩ - r ⟨i.1 + 1, by omega⟩)) ≠ 0 :=
    mul_ne_zero (qPochhammer_self_ne_zero hq _)
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ qPochhammer_self_ne_zero hq _)
  apply mul_right_cancel₀ hp_rhs
  rw [inv_mul_cancel₀ hp_rhs, mul_assoc, hu, inv_mul_cancel₀ hp0]

private lemma fermionicWeightB_eq_pochhammer {q : ℂ} (hq : ‖q‖ < 1) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {r : Fin ℓ → ℕ} {s : ℕ} {a z : Fin ℓ → ℕ} (hadm : AdmissibleAZ r s a z) :
    fermionicWeightB q r s a z =
      (TauCeti.qPochhammer q q s *
          (TauCeti.qPochhammer q q (s - a ⟨0, by omega⟩))⁻¹ *
          ∏ i : Fin ℓ,
            (TauCeti.qPochhammer q q (a i - if h : i.1 + 1 < ℓ then a ⟨i.1 + 1, h⟩ else 0))⁻¹) *
        ∏ i : Fin ℓ,
          TauCeti.qPochhammer q q (r i - if h : i.1 + 1 < ℓ then z ⟨i.1 + 1, h⟩ else 0) /
            (TauCeti.qPochhammer q q (z i - if h : i.1 + 1 < ℓ then z ⟨i.1 + 1, h⟩ else 0) *
              TauCeti.qPochhammer q q (r i - z i)) := by
  rw [admissibleAZ_iff] at hadm
  rw [fermionicWeightB_def, Finset.prod_mul_distrib]
  congr 1
  · let u : ℕ → ℕ := fun t ↦ if t = 0 then s else if h : t - 1 < ℓ then a ⟨t - 1, h⟩ else 0
    have hu_succ (i : Fin ℓ) : u (i.1 + 1) = a i := by
      dsimp only [u]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero _),
        dite_eq_left_of_eq_true (eq_true (by omega : (i.1 + 1) - 1 < ℓ))]; congr 1
    have hu_coe (i : Fin ℓ) : u i.1 = if (i : ℕ) = 0 then s else a ⟨(i : ℕ) - 1, by omega⟩ := by
      rcases eq_or_ne (i : ℕ) 0 with hi0 | hi0
      · simp [u, hi0]
      · dsimp only [u]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi0,
          dite_eq_left_of_eq_true (eq_true (by omega : (i : ℕ) - 1 < ℓ)),
          ite_eq_right_iff.mpr fun h ↦ absurd h hi0]
    have hu := prod_qBinom_chain_range q u ℓ fun t ht ↦ by
      rw [hu_succ ⟨t, ht⟩, hu_coe ⟨t, ht⟩]; exact hadm.1 ⟨t, ht⟩
    have hprod_a : (∏ t ∈ Finset.range ℓ, QAnalogue.qBinom q (u t) (u (t + 1))) =
        ∏ i : Fin ℓ, QAnalogue.qBinom q
          (if (i : ℕ) = 0 then s else a ⟨(i : ℕ) - 1, by omega⟩) (a i) := by
      rw [← Fin.prod_univ_eq_prod_range]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [hu_coe i, hu_succ i]
    have huℓ : u ℓ = a ⟨ℓ - 1, by omega⟩ := by
      dsimp only [u]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : ℓ ≠ 0),
        dite_eq_left_of_eq_true (eq_true (by omega : ℓ - 1 < ℓ))]
    have hp_eq : (∏ t ∈ Finset.range ℓ, TauCeti.qPochhammer q q (u t - u (t + 1))) =
        ∏ i : Fin ℓ, TauCeti.qPochhammer q q
          ((if (i : ℕ) = 0 then s else a ⟨(i : ℕ) - 1, by omega⟩) - a i) := by
      rw [← Fin.prod_univ_eq_prod_range]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [hu_coe i, hu_succ i]
    have hprod_p : TauCeti.qPochhammer q q (u ℓ) *
        (∏ t ∈ Finset.range ℓ, TauCeti.qPochhammer q q (u t - u (t + 1))) =
        TauCeti.qPochhammer q q (s - a ⟨0, by omega⟩) *
          ∏ i : Fin ℓ, TauCeti.qPochhammer q q
            (a i - if h : i.1 + 1 < ℓ then a ⟨i.1 + 1, h⟩ else 0) := by
      rw [huℓ, hp_eq]; exact prod_prev_sub_mul_last (TauCeti.qPochhammer q q) hℓ s a
    have hden_ne : TauCeti.qPochhammer q q (s - a ⟨0, by omega⟩) *
        (∏ i : Fin ℓ, TauCeti.qPochhammer q q
          (a i - if h : i.1 + 1 < ℓ then a ⟨i.1 + 1, h⟩ else 0)) ≠ 0 :=
      mul_ne_zero (qPochhammer_self_ne_zero hq _)
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ qPochhammer_self_ne_zero hq _)
    have hu0 : u 0 = s := rfl
    rw [hprod_a, hprod_p, hu0] at hu
    apply mul_right_cancel₀ hden_ne
    calc ((∏ i : Fin ℓ, QAnalogue.qBinom q
          (if (i : ℕ) = 0 then s else a ⟨(i : ℕ) - 1, by omega⟩) (a i)) *
        (TauCeti.qPochhammer q q (s - a ⟨0, by omega⟩) *
          ∏ i : Fin ℓ, TauCeti.qPochhammer q q
            (a i - if h : i.1 + 1 < ℓ then a ⟨i.1 + 1, h⟩ else 0)))
      _ = TauCeti.qPochhammer q q s := hu
      _ = TauCeti.qPochhammer q q s *
          (((TauCeti.qPochhammer q q (s - a ⟨0, by omega⟩)) *
            ∏ i : Fin ℓ, TauCeti.qPochhammer q q
              (a i - if h : i.1 + 1 < ℓ then a ⟨i.1 + 1, h⟩ else 0))⁻¹ *
          (TauCeti.qPochhammer q q (s - a ⟨0, by omega⟩) *
            ∏ i : Fin ℓ, TauCeti.qPochhammer q q
              (a i - if h : i.1 + 1 < ℓ then a ⟨i.1 + 1, h⟩ else 0))) := by
          rw [inv_mul_cancel₀ hden_ne, mul_one]
      _ = (TauCeti.qPochhammer q q s *
            (TauCeti.qPochhammer q q (s - a ⟨0, by omega⟩))⁻¹ *
            ∏ i : Fin ℓ, (TauCeti.qPochhammer q q
              (a i - if h : i.1 + 1 < ℓ then a ⟨i.1 + 1, h⟩ else 0))⁻¹) *
          (TauCeti.qPochhammer q q (s - a ⟨0, by omega⟩) *
            ∏ i : Fin ℓ, TauCeti.qPochhammer q q
              (a i - if h : i.1 + 1 < ℓ then a ⟨i.1 + 1, h⟩ else 0)) := by
          rw [mul_inv, Finset.prod_inv_distrib]; ring
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hz1 := (hadm.2 i).1; have hz2 := (hadm.2 i).2
    rw [qBinom_eq_div_qPochhammer hq (by omega : z i - _ ≤ r i - _),
      show (r i - if h : (i : ℕ) + 1 < ℓ then z ⟨(i : ℕ) + 1, h⟩ else 0) -
          (z i - if h : (i : ℕ) + 1 < ℓ then z ⟨(i : ℕ) + 1, h⟩ else 0) = r i - z i by omega]

/-- Gaussian telescoping identity (`main.tex:1683–1686`) for $b = 3k - 1$ (`2 ≤ k`). -/
theorem semigroupPochhammerProd_three_mul_sub_one_eq_gaussian {k : ℕ} (hk : 2 ≤ k) {q : ℂ}
    (hq : ‖q‖ < 1) {n : ℤ → ℕ} (hn : n ∈ AddSubmonoid.semigroupIntCone 3 (3 * k - 1)) :
    let r := natCoordsR (3 * k - 1) k n
    let a := natCoordsAMinus k n
    let z := natCoordsZMinus k n
    AddSubmonoid.semigroupPochhammerProd 3 (3 * k - 1) n q =
      (TauCeti.qPochhammer q q (r ⟨0, by omega⟩))⁻¹ *
        (∏ i : Fin (k - 1), QAnalogue.qBinom q (r ⟨i.1, by omega⟩) (r ⟨i.1 + 1, by omega⟩)) *
        fermionicWeightB q (fun i ↦ r ⟨i.1, by omega⟩) (r ⟨k - 1, by omega⟩) a z := by
  intro r a z
  obtain ⟨_, hr, hadm⟩ := (mem_semigroupIntCone_three_mul_sub_one_iff hk).mp hn
  rw [semigroupPochhammerProd_three_mul_sub_one_expanded hk hq hn,
    chain_factor_eq_inv hq (by omega) hr, fermionicWeightB_eq_pochhammer hq (by omega) hadm]
  have hps := qPochhammer_self_ne_zero hq (r ⟨k - 1, by omega⟩)
  simp only [div_eq_mul_inv, mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  calc _ = _ * (TauCeti.qPochhammer q q (r ⟨k - 1, by omega⟩) *
        (TauCeti.qPochhammer q q (r ⟨k - 1, by omega⟩))⁻¹) := by
        rw [mul_inv_cancel₀ hps, mul_one]
    _ = _ := by ring

/-- Gaussian telescoping identity (`main.tex:1683–1686`) for $b = 3k + 1$ (`1 ≤ k`). -/
theorem semigroupPochhammerProd_three_mul_add_one_eq_gaussian {k : ℕ} (hk : 1 ≤ k) {q : ℂ}
    (hq : ‖q‖ < 1) {n : ℤ → ℕ} (hn : n ∈ AddSubmonoid.semigroupIntCone 3 (3 * k + 1)) :
    let r := natCoordsR (3 * k + 1) k n
    let a := natCoordsAPlus k n
    let z := natCoordsZPlus k n
    AddSubmonoid.semigroupPochhammerProd 3 (3 * k + 1) n q =
      (TauCeti.qPochhammer q q (r ⟨0, by omega⟩))⁻¹ *
        (∏ i : Fin (k - 1), QAnalogue.qBinom q (r ⟨i.1, by omega⟩) (r ⟨i.1 + 1, by omega⟩)) *
        fermionicWeightB q r (r ⟨k - 1, by omega⟩) a z := by
  intro r a z
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain rfl : k = m + 1 := by omega
  obtain ⟨_, hr, hadm⟩ := (mem_semigroupIntCone_three_mul_add_one_iff hk).mp hn
  rw [semigroupPochhammerProd_three_mul_add_one_expanded hk hq hn,
    chain_factor_eq_inv hq hk hr, fermionicWeightB_eq_pochhammer hq hk hadm]
  change Antitone r at hr
  let G (i : Fin (m + 1)) : ℂ :=
    TauCeti.qPochhammer q q (r i - if h : i.1 + 1 < m + 1 then z ⟨i.1 + 1, h⟩ else 0) /
      (TauCeti.qPochhammer q q (z i - if h : i.1 + 1 < m + 1 then z ⟨i.1 + 1, h⟩ else 0) *
        TauCeti.qPochhammer q q (r i - z i))
  let Zi (i : Fin (m + 1)) : ℂ :=
    (TauCeti.qPochhammer q q (z i - if h : i.1 + 1 < m + 1 then z ⟨i.1 + 1, h⟩ else 0))⁻¹
  have hG_split : (∏ i : Fin (m + 1), G i) =
      (∏ i : Fin (m + 1 - 1),
        TauCeti.qPochhammer q q (r ⟨i.1, by omega⟩ - z ⟨i.1 + 1, by omega⟩) /
          TauCeti.qPochhammer q q (r ⟨i.1, by omega⟩ - z ⟨i.1, by omega⟩)) *
        (TauCeti.qPochhammer q q (r ⟨m + 1 - 1, by omega⟩) /
          TauCeti.qPochhammer q q (r ⟨m + 1 - 1, by omega⟩ - z ⟨m + 1 - 1, by omega⟩)) *
        ∏ i : Fin (m + 1), Zi i := by
    rw [Fin.prod_univ_castSucc G]
    have hcast : (∏ i : Fin m, G i.castSucc) =
        (∏ i : Fin (m + 1 - 1),
          (TauCeti.qPochhammer q q (r ⟨i.1, by omega⟩ - z ⟨i.1 + 1, by omega⟩) /
            TauCeti.qPochhammer q q (r ⟨i.1, by omega⟩ - z ⟨i.1, by omega⟩)) * Zi i.castSucc) :=
      Finset.prod_congr rfl fun i _ ↦ by
        dsimp only [G, Zi, Fin.val_castSucc]
        rw [dite_eq_left_of_eq_true (eq_true (by omega : i.1 + 1 < m + 1))]
        have hcs : i.castSucc = ⟨i.1, by omega⟩ := rfl
        rw [hcs]; ring
    have hlast : G (Fin.last m) =
        (TauCeti.qPochhammer q q (r ⟨m + 1 - 1, by omega⟩) /
            TauCeti.qPochhammer q q (r ⟨m + 1 - 1, by omega⟩ - z ⟨m + 1 - 1, by omega⟩)) *
          Zi (Fin.last m) := by
      dsimp only [G, Zi, Fin.val_last]
      rw [dite_eq_right_of_eq_false (eq_false (by omega : ¬ m + 1 < m + 1)), Nat.sub_zero]
      have hl : (Fin.last m : Fin (m + 1)) = ⟨m + 1 - 1, by omega⟩ := rfl
      rw [hl]; ring
    rw [hcast, Finset.prod_mul_distrib, hlast]
    set P := ∏ i : Fin (m + 1 - 1),
      TauCeti.qPochhammer q q (r ⟨i.1, by omega⟩ - z ⟨i.1 + 1, by omega⟩) /
        TauCeti.qPochhammer q q (r ⟨i.1, by omega⟩ - z ⟨i.1, by omega⟩)
    set Q := TauCeti.qPochhammer q q (r ⟨m + 1 - 1, by omega⟩) /
      TauCeti.qPochhammer q q (r ⟨m + 1 - 1, by omega⟩ - z ⟨m + 1 - 1, by omega⟩)
    set Zc := ∏ i : Fin m, Zi i.castSucc
    calc (P * Zc) * (Q * Zi (Fin.last m))
        = (P * Q) * (Zc * Zi (Fin.last m)) := by ring
      _ = (P * Q) * ∏ i : Fin (m + 1), Zi i := by rw [← Fin.prod_univ_castSucc Zi]
  change _ = ((TauCeti.qPochhammer q q (r ⟨m + 1 - 1, by omega⟩) *
        ∏ i : Fin (m + 1 - 1),
          TauCeti.qPochhammer q q (r ⟨i.1, by omega⟩ - r ⟨i.1 + 1, by omega⟩))⁻¹) *
      ((TauCeti.qPochhammer q q (r ⟨m + 1 - 1, by omega⟩) *
          (TauCeti.qPochhammer q q (r ⟨m + 1 - 1, by omega⟩ - a ⟨0, by omega⟩))⁻¹ *
          ∏ i : Fin (m + 1),
            (TauCeti.qPochhammer q q
              (a i - if h : i.1 + 1 < m + 1 then a ⟨i.1 + 1, h⟩ else 0))⁻¹) *
        ∏ i : Fin (m + 1), G i)
  rw [hG_split]; dsimp only [Zi]
  have hps := qPochhammer_self_ne_zero hq (r ⟨m + 1 - 1, by omega⟩)
  simp only [div_eq_mul_inv, mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  calc _ = _ * (TauCeti.qPochhammer q q (r ⟨m + 1 - 1, by omega⟩) *
        (TauCeti.qPochhammer q q (r ⟨m + 1 - 1, by omega⟩))⁻¹) := by
        rw [mul_inv_cancel₀ hps, mul_one]
    _ = _ := by ring

/-! ### §5 Lemma 3.8: The HJO Series Reassembly (`\label{lem:reassemble}`) -/

private lemma summable_norm_and_tsum_reassemble {b k ℓ : ℕ} (hb : 0 < b) (hcop : Nat.Coprime 3 b)
    {q : ℂ} (hq : ‖q‖ < 1)
    (box : (Fin k → ℕ) → Finset ((Fin ℓ → ℕ) × (Fin ℓ → ℕ)))
    (e : AddSubmonoid.semigroupIntCone 3 b ≃
      Σ r : {r : Fin k → ℕ // Antitone r}, {p : (Fin ℓ → ℕ) × (Fin ℓ → ℕ) // p ∈ box r.1})
    (chain : (Fin k → ℕ) → ℂ)
    (hchain0 : ∀ r : Fin k → ℕ, ¬ Antitone r → chain r = 0)
    (S : (Fin k → ℕ) → ℂ)
    (fiberTerm : (Fin k → ℕ) → (Fin ℓ → ℕ) × (Fin ℓ → ℕ) → ℂ)
    (hS : ∀ r : {r : Fin k → ℕ // Antitone r}, S r.1 = ∑ p ∈ box r.1, fiberTerm r.1 p)
    (hTerm : ∀ (r : {r : Fin k → ℕ // Antitone r})
      (p : {p : (Fin ℓ → ℕ) × (Fin ℓ → ℕ) // p ∈ box r.1}),
      q ^ (AddSubmonoid.semigroupQuadForm 3 b (fun t ↦ ((e.symm ⟨r, p⟩).1 t : ℤ))).toNat *
        AddSubmonoid.semigroupPochhammerProd 3 b (e.symm ⟨r, p⟩).1 q =
        chain r.1 * fiberTerm r.1 p.1) :
    (Summable fun r : Fin k → ℕ ↦ ‖chain r * S r‖) ∧
      (AddSubmonoid.semigroupThetaSeries 3 b q =
        ∑' r : {r : Fin k → ℕ // Antitone r}, chain r.1 * S r.1) ∧
      (AddSubmonoid.semigroupThetaSeries 3 b q = ∑' r : Fin k → ℕ, chain r * S r) := by
  let f : AddSubmonoid.semigroupIntCone 3 b → ℂ := fun n ↦
    q ^ (AddSubmonoid.semigroupQuadForm 3 b (fun t ↦ (n.1 t : ℤ))).toNat *
      AddSubmonoid.semigroupPochhammerProd 3 b n.1 q
  have hf_norm : Summable fun n : AddSubmonoid.semigroupIntCone 3 b ↦ ‖f n‖ := by
    have hfull :=
      (AddSubmonoid.summable_norm_semigroupThetaTerm (by decide) hb hcop hq).comp_injective
        (Subtype.val_injective (p := (· ∈ AddSubmonoid.semigroupIntCone 3 b)))
    refine hfull.congr fun n ↦ ?_
    dsimp [Function.comp, f]
    rw [AddSubmonoid.semigroupThetaTerm_of_mem q n.2]
  let g : (Σ r : {r : Fin k → ℕ // Antitone r}, {p // p ∈ box r.1}) → ℂ := fun x ↦ f (e.symm x)
  have hg_norm : Summable fun x ↦ ‖g x‖ := e.symm.summable_iff.mpr hf_norm
  have hg : Summable g := Summable.of_norm hg_norm
  have hfiber_sum (r : {r : Fin k → ℕ // Antitone r}) :
      (∑' p : {p // p ∈ box r.1}, g ⟨r, p⟩) = chain r.1 * S r.1 := by
    have hfin : (∑' p : {p // p ∈ box r.1}, g ⟨r, p⟩) =
        ∑ p ∈ (box r.1).attach, chain r.1 * fiberTerm r.1 p.1 := by
      rw [tsum_fintype]; exact Finset.sum_congr rfl fun p _ ↦ hTerm r p
    rw [hfin, Finset.sum_attach (box r.1) (fun p ↦ chain r.1 * fiberTerm r.1 p),
      ← Finset.mul_sum, ← hS r]
  have hsub_norm : Summable fun r : {r : Fin k → ℕ // Antitone r} ↦ ‖chain r.1 * S r.1‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_) hg_norm.sigma
    rw [← hfiber_sum r, tsum_fintype, tsum_fintype]
    exact norm_sum_le _ _
  have hsupp_sub : Function.support (fun r : Fin k → ℕ ↦ chain r * S r) ⊆
      Set.range (Subtype.val : {r : Fin k → ℕ // Antitone r} → Fin k → ℕ) := fun r hr ↦ by
    by_contra hna
    have hnot : ¬ Antitone r := fun ha ↦ hna ⟨⟨r, ha⟩, rfl⟩
    exact hr (by dsimp only; rw [hchain0 r hnot, zero_mul])
  have hfull_norm : Summable fun r : Fin k → ℕ ↦ ‖chain r * S r‖ :=
    (Function.Injective.summable_iff Subtype.val_injective fun r hr ↦ by
      have hnot : ¬ Antitone r := fun ha ↦ hr ⟨⟨r, ha⟩, rfl⟩
      simp [hchain0 r hnot]).mp hsub_norm
  have htsum_sub : AddSubmonoid.semigroupThetaSeries 3 b q =
      ∑' r : {r : Fin k → ℕ // Antitone r}, chain r.1 * S r.1 := by
    rw [AddSubmonoid.semigroupThetaSeries_eq_tsum_subtype, ← e.symm.tsum_eq]
    exact hg.tsum_sigma.trans (tsum_congr hfiber_sum)
  have htsum_full : (∑' r : {r : Fin k → ℕ // Antitone r}, chain r.1 * S r.1) =
      ∑' r : Fin k → ℕ, chain r * S r :=
    Function.Injective.tsum_eq Subtype.val_injective hsupp_sub
  exact ⟨hfull_norm, htsum_sub, htsum_sub.trans htsum_full⟩

private lemma reassemble_minus_all {k : ℕ} (hk : 2 ≤ k) {q : ℂ} (hq : ‖q‖ < 1) :
    (Summable fun r : Fin k → ℕ ↦
      ‖(TauCeti.qPochhammer q q (r ⟨0, by omega⟩))⁻¹ *
        (∏ i : Fin (k - 1), QAnalogue.qBinom q (r ⟨i.1, by omega⟩) (r ⟨i.1 + 1, by omega⟩)) *
        fixedBoundarySeriesMinus q k r‖) ∧
      (AddSubmonoid.semigroupThetaSeries 3 (3 * k - 1) q =
        ∑' r : {r : Fin k → ℕ // Antitone r},
          (TauCeti.qPochhammer q q (r.1 ⟨0, by omega⟩))⁻¹ *
            (∏ i : Fin (k - 1),
              QAnalogue.qBinom q (r.1 ⟨i.1, by omega⟩) (r.1 ⟨i.1 + 1, by omega⟩)) *
            fixedBoundarySeriesMinus q k r.1) ∧
      (AddSubmonoid.semigroupThetaSeries 3 (3 * k - 1) q =
        ∑' r : Fin k → ℕ,
          (TauCeti.qPochhammer q q (r ⟨0, by omega⟩))⁻¹ *
            (∏ i : Fin (k - 1), QAnalogue.qBinom q (r ⟨i.1, by omega⟩) (r ⟨i.1 + 1, by omega⟩)) *
            fixedBoundarySeriesMinus q k r) := by
  let e' : AddSubmonoid.semigroupIntCone 3 (3 * k - 1) ≃
      Σ r : {r : Fin k → ℕ // Antitone r},
        {p // p ∈ admissibleAZFinset (fun i : Fin (k - 1) ↦ r.1 ⟨i.1, by omega⟩)
          (r.1 ⟨k - 1, by omega⟩)} :=
    (semigroupIntConeMinusEquiv hk).trans
      (Equiv.sigmaCongrRight fun r ↦ Equiv.subtypeEquivRight fun p ↦ mem_admissibleAZFinset.symm)
  refine summable_norm_and_tsum_reassemble (by omega) (coprime_three_mul_sub_one (by omega)) hq
    (fun r ↦ admissibleAZFinset (fun i : Fin (k - 1) ↦ r ⟨i.1, by omega⟩) (r ⟨k - 1, by omega⟩))
    e' (fun r ↦ (TauCeti.qPochhammer q q (r ⟨0, by omega⟩))⁻¹ *
      ∏ i : Fin (k - 1), QAnalogue.qBinom q (r ⟨i.1, by omega⟩) (r ⟨i.1 + 1, by omega⟩))
    (fun r hr ↦ by rw [prod_qBinom_chain_eq_zero_of_not_antitone q hr, mul_zero])
    (fixedBoundarySeriesMinus q k)
    (fun r p ↦ q ^ (AddSubmonoid.semigroupQuadForm 3 (3 * k - 1)
      (buildGapVecMinus k (fun j ↦ (r j : ℤ)) (fun i ↦ (p.1 i : ℤ)) (fun i ↦ (p.2 i : ℤ)))).toNat *
      fermionicWeightB q (fun i : Fin (k - 1) ↦ r ⟨i.1, by omega⟩) (r ⟨k - 1, by omega⟩) p.1 p.2)
    (fun r ↦ by
      rw [fixedBoundarySeriesMinus_def, dite_eq_left_of_eq_true (eq_true (by omega : 1 ≤ k))])
    fun r p ↦ ?_
  have hp := toNat_buildGapVecMinus_props (by omega : 1 ≤ k) r.1 p.1.1 p.1.2
  let c := e'.symm ⟨r, p⟩
  change q ^ (AddSubmonoid.semigroupQuadForm 3 (3 * k - 1) (fun t ↦ (c.1 t : ℤ))).toNat *
    AddSubmonoid.semigroupPochhammerProd 3 (3 * k - 1) c.1 q = _
  rw [semigroupPochhammerProd_three_mul_sub_one_eq_gaussian hk hq c.2]
  have hc_val : c.1 = fun t ↦ (buildGapVecMinus k (fun j ↦ (r.1 j : ℤ))
      (fun i ↦ (p.1.1 i : ℤ)) (fun i ↦ (p.1.2 i : ℤ)) t).toNat := rfl
  have hc_cast : (fun t ↦ (c.1 t : ℤ)) = buildGapVecMinus k (fun j ↦ (r.1 j : ℤ))
      (fun i ↦ (p.1.1 i : ℤ)) (fun i ↦ (p.1.2 i : ℤ)) := by
    rw [hc_val]; exact funext hp.1
  have hR : natCoordsR (3 * k - 1) k c.1 = r.1 := by rw [hc_val]; exact hp.2.1
  have hA : natCoordsAMinus k c.1 = p.1.1 := by rw [hc_val]; exact hp.2.2.1
  have hZ : natCoordsZMinus k c.1 = p.1.2 := by rw [hc_val]; exact hp.2.2.2.1
  rw [hc_cast, hR, hA, hZ]; ring

/-- Absolute summability of the HJO boundary-chain series for $b = 3k - 1$ (`2 ≤ k`). -/
theorem summable_norm_reassemble_minus {k : ℕ} (hk : 2 ≤ k) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun r : Fin k → ℕ ↦
      ‖(TauCeti.qPochhammer q q (r ⟨0, by omega⟩))⁻¹ *
        (∏ i : Fin (k - 1), QAnalogue.qBinom q (r ⟨i.1, by omega⟩) (r ⟨i.1 + 1, by omega⟩)) *
        fixedBoundarySeriesMinus q k r‖ :=
  (reassemble_minus_all hk hq).1

/-- **Lemma 3.8(1)** (`\label{lem:reassemble}`, antitone subtype) for $b = 3k - 1$ (`2 ≤ k`). -/
theorem semigroupThetaSeries_three_mul_sub_one_eq_reassemble_antitone {k : ℕ} (hk : 2 ≤ k)
    {q : ℂ} (hq : ‖q‖ < 1) :
    AddSubmonoid.semigroupThetaSeries 3 (3 * k - 1) q =
      ∑' r : {r : Fin k → ℕ // Antitone r},
        (TauCeti.qPochhammer q q (r.1 ⟨0, by omega⟩))⁻¹ *
          (∏ i : Fin (k - 1), QAnalogue.qBinom q (r.1 ⟨i.1, by omega⟩) (r.1 ⟨i.1 + 1, by omega⟩)) *
          fixedBoundarySeriesMinus q k r.1 :=
  (reassemble_minus_all hk hq).2.1

/-- **Lemma 3.8(1)** (`\label{lem:reassemble}`, `\eqref{eq:reassemble}`) for $b = 3k - 1$
(`2 ≤ k`). -/
theorem semigroupThetaSeries_three_mul_sub_one_eq_reassemble {k : ℕ} (hk : 2 ≤ k) {q : ℂ}
    (hq : ‖q‖ < 1) :
    AddSubmonoid.semigroupThetaSeries 3 (3 * k - 1) q =
      ∑' r : Fin k → ℕ,
        (TauCeti.qPochhammer q q (r ⟨0, by omega⟩))⁻¹ *
          (∏ i : Fin (k - 1), QAnalogue.qBinom q (r ⟨i.1, by omega⟩) (r ⟨i.1 + 1, by omega⟩)) *
          fixedBoundarySeriesMinus q k r :=
  (reassemble_minus_all hk hq).2.2

private lemma reassemble_plus_all {k : ℕ} (hk : 1 ≤ k) {q : ℂ} (hq : ‖q‖ < 1) :
    (Summable fun r : Fin k → ℕ ↦
      ‖(TauCeti.qPochhammer q q (r ⟨0, by omega⟩))⁻¹ *
        (∏ i : Fin (k - 1), QAnalogue.qBinom q (r ⟨i.1, by omega⟩) (r ⟨i.1 + 1, by omega⟩)) *
        fixedBoundarySeriesPlus q k r‖) ∧
      (AddSubmonoid.semigroupThetaSeries 3 (3 * k + 1) q =
        ∑' r : {r : Fin k → ℕ // Antitone r},
          (TauCeti.qPochhammer q q (r.1 ⟨0, by omega⟩))⁻¹ *
            (∏ i : Fin (k - 1),
              QAnalogue.qBinom q (r.1 ⟨i.1, by omega⟩) (r.1 ⟨i.1 + 1, by omega⟩)) *
            fixedBoundarySeriesPlus q k r.1) ∧
      (AddSubmonoid.semigroupThetaSeries 3 (3 * k + 1) q =
        ∑' r : Fin k → ℕ,
          (TauCeti.qPochhammer q q (r ⟨0, by omega⟩))⁻¹ *
            (∏ i : Fin (k - 1), QAnalogue.qBinom q (r ⟨i.1, by omega⟩) (r ⟨i.1 + 1, by omega⟩)) *
            fixedBoundarySeriesPlus q k r) := by
  let e' : AddSubmonoid.semigroupIntCone 3 (3 * k + 1) ≃
      Σ r : {r : Fin k → ℕ // Antitone r},
        {p // p ∈ admissibleAZFinset r.1 (r.1 ⟨k - 1, by omega⟩)} :=
    (semigroupIntConePlusEquiv hk).trans
      (Equiv.sigmaCongrRight fun r ↦ Equiv.subtypeEquivRight fun p ↦ mem_admissibleAZFinset.symm)
  refine summable_norm_and_tsum_reassemble (by omega) (coprime_three_mul_add_one k) hq
    (fun r ↦ admissibleAZFinset r (r ⟨k - 1, by omega⟩))
    e' (fun r ↦ (TauCeti.qPochhammer q q (r ⟨0, by omega⟩))⁻¹ *
      ∏ i : Fin (k - 1), QAnalogue.qBinom q (r ⟨i.1, by omega⟩) (r ⟨i.1 + 1, by omega⟩))
    (fun r hr ↦ by rw [prod_qBinom_chain_eq_zero_of_not_antitone q hr, mul_zero])
    (fixedBoundarySeriesPlus q k)
    (fun r p ↦ q ^ (AddSubmonoid.semigroupQuadForm 3 (3 * k + 1)
      (buildGapVecPlus k (fun j ↦ (r j : ℤ)) (fun i ↦ (p.1 i : ℤ)) (fun i ↦ (p.2 i : ℤ)))).toNat *
      fermionicWeightB q r (r ⟨k - 1, by omega⟩) p.1 p.2)
    (fun r ↦ by rw [fixedBoundarySeriesPlus_def, dite_eq_left_of_eq_true (eq_true hk)])
    fun r p ↦ ?_
  have hp := toNat_buildGapVecPlus_props k r.1 p.1.1 p.1.2
  let c := e'.symm ⟨r, p⟩
  change q ^ (AddSubmonoid.semigroupQuadForm 3 (3 * k + 1) (fun t ↦ (c.1 t : ℤ))).toNat *
    AddSubmonoid.semigroupPochhammerProd 3 (3 * k + 1) c.1 q = _
  rw [semigroupPochhammerProd_three_mul_add_one_eq_gaussian hk hq c.2]
  have hc_val : c.1 = fun t ↦ (buildGapVecPlus k (fun j ↦ (r.1 j : ℤ))
      (fun i ↦ (p.1.1 i : ℤ)) (fun i ↦ (p.1.2 i : ℤ)) t).toNat := rfl
  have hc_cast : (fun t ↦ (c.1 t : ℤ)) = buildGapVecPlus k (fun j ↦ (r.1 j : ℤ))
      (fun i ↦ (p.1.1 i : ℤ)) (fun i ↦ (p.1.2 i : ℤ)) := by
    rw [hc_val]; exact funext hp.1
  have hR : natCoordsR (3 * k + 1) k c.1 = r.1 := by rw [hc_val]; exact hp.2.1
  have hA : natCoordsAPlus k c.1 = p.1.1 := by rw [hc_val]; exact hp.2.2.1
  have hZ : natCoordsZPlus k c.1 = p.1.2 := by rw [hc_val]; exact hp.2.2.2.1
  rw [hc_cast, hR, hA, hZ]; ring

/-- Absolute summability of the HJO boundary-chain series for $b = 3k + 1$ (`1 ≤ k`). -/
theorem summable_norm_reassemble_plus {k : ℕ} (hk : 1 ≤ k) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun r : Fin k → ℕ ↦
      ‖(TauCeti.qPochhammer q q (r ⟨0, by omega⟩))⁻¹ *
        (∏ i : Fin (k - 1), QAnalogue.qBinom q (r ⟨i.1, by omega⟩) (r ⟨i.1 + 1, by omega⟩)) *
        fixedBoundarySeriesPlus q k r‖ :=
  (reassemble_plus_all hk hq).1

/-- **Lemma 3.8(2)** (`\label{lem:reassemble}`, antitone subtype) for $b = 3k + 1$ (`1 ≤ k`). -/
theorem semigroupThetaSeries_three_mul_add_one_eq_reassemble_antitone {k : ℕ} (hk : 1 ≤ k)
    {q : ℂ} (hq : ‖q‖ < 1) :
    AddSubmonoid.semigroupThetaSeries 3 (3 * k + 1) q =
      ∑' r : {r : Fin k → ℕ // Antitone r},
        (TauCeti.qPochhammer q q (r.1 ⟨0, by omega⟩))⁻¹ *
          (∏ i : Fin (k - 1), QAnalogue.qBinom q (r.1 ⟨i.1, by omega⟩) (r.1 ⟨i.1 + 1, by omega⟩)) *
          fixedBoundarySeriesPlus q k r.1 :=
  (reassemble_plus_all hk hq).2.1

/-- **Lemma 3.8(2)** (`\label{lem:reassemble}`, `\eqref{eq:reassemble}`) for $b = 3k + 1$
(`1 ≤ k`). -/
theorem semigroupThetaSeries_three_mul_add_one_eq_reassemble {k : ℕ} (hk : 1 ≤ k) {q : ℂ}
    (hq : ‖q‖ < 1) :
    AddSubmonoid.semigroupThetaSeries 3 (3 * k + 1) q =
      ∑' r : Fin k → ℕ,
        (TauCeti.qPochhammer q q (r ⟨0, by omega⟩))⁻¹ *
          (∏ i : Fin (k - 1), QAnalogue.qBinom q (r ⟨i.1, by omega⟩) (r ⟨i.1 + 1, by omega⟩)) *
          fixedBoundarySeriesPlus q k r :=
  (reassemble_plus_all hk hq).2.2

/-! ### §6 Example $(a, b) = (3, 10)$ semigroup, cone, and explicit $q$-series -/

/-- Frobenius number $f_{3,10} = 17$: $17 \in \mathcal{G}_{3,10}$ and every gap is at most $17$. -/
theorem frobenius_three_ten :
    17 ∈ AddSubmonoid.pairGapFinset 3 10 ∧ ∀ g ∈ AddSubmonoid.pairGapFinset 3 10, g ≤ 17 :=
  ⟨AddSubmonoid.frobenius_mem_pairGapFinset (by decide) (by decide) (by decide),
    fun _ hg ↦ AddSubmonoid.le_frobenius_of_mem_pairGapFinset (by decide) (by decide)
      (by decide) hg⟩

/-- Explicit gap set $\mathcal{G}_{3,10} = \{1, 2, 4, 5, 7, 8, 11, 14, 17\}$. -/
theorem pairGapFinset_three_ten :
    AddSubmonoid.pairGapFinset 3 10 = {1, 2, 4, 5, 7, 8, 11, 14, 17} := by
  have h := pairGapFinset_three_mul_add_one 3
  simpa using h.trans (by decide)

/-- Explicit quadratic form $Q_{3,10}(\boldsymbol{n})$ on $\mathcal{G}_{3,10}$. -/
theorem semigroupQuadForm_three_ten (n : ℤ → ℤ) :
    AddSubmonoid.semigroupQuadForm 3 10 n =
      (∑ g ∈ ({1, 2, 4, 5, 7, 8, 11, 14, 17} : Finset ℕ), (n g) ^ 2) +
        n 1 * n 2 + n 2 * n 4 + n 4 * n 5 + n 5 * n 7 + n 7 * n 8 -
        n 1 * n 11 - n 2 * n 14 - n 4 * n 14 - n 5 * n 17 - n 7 * n 17 := by
  rw [AddSubmonoid.semigroupQuadForm_def, pairGapFinset_three_ten]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
    or_false, not_false_eq_true, Finset.sum_singleton, Nat.cast_one, Nat.cast_ofNat,
    semigroupU_three (by decide : 3 ≤ 10)]
  norm_num
  ring

/-- Explicit linear inequality description of $\mathbb{Z}^{\mathcal{G}} \cap \mathcal{C}_{3,10}$. -/
theorem mem_semigroupIntCone_three_ten_iff {n : ℤ → ℕ} :
    n ∈ AddSubmonoid.semigroupIntCone 3 10 ↔
      (∀ k : ℤ, (∀ g ∈ ({1, 2, 4, 5, 7, 8, 11, 14, 17} : Finset ℕ), k ≠ (g : ℤ)) → n k = 0) ∧
        (n 2 ≤ n 5 ∧ n 5 ≤ n 8 ∧ n 8 ≤ n 11 ∧ n 11 ≤ n 14 ∧ n 14 ≤ n 17) ∧
        (n 1 ≤ n 4 ∧ n 4 ≤ n 7) ∧
        (n 7 ≤ n 17 ∧ n 4 ≤ n 14 ∧ n 1 ≤ n 11) := by
  rw [mem_semigroupIntCone_three_iff_step (by decide) (by decide), pairGapFinset_three_ten]
  refine and_congr_right fun hsupp ↦ ?_
  have hneg {t : ℤ} (ht : t < 0) : n t = 0 := by
    refine hsupp t fun g hg ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_one,
    Nat.cast_ofNat]
  norm_num only
  simp only [hneg (by decide : (-2 : ℤ) < 0), hneg (by decide : (-9 : ℤ) < 0),
    hneg (by decide : (-1 : ℤ) < 0), hneg (by decide : (-8 : ℤ) < 0),
    hneg (by decide : (-6 : ℤ) < 0), hneg (by decide : (-5 : ℤ) < 0),
    hneg (by decide : (-3 : ℤ) < 0), Nat.zero_le, true_and, and_true]
  tauto

/-- Explicit $q$-series sum side of $Z_{3,10}(q)$ on $\lVert q \rVert < 1$. -/
theorem semigroupThetaSeries_three_ten_eq_explicit {q : ℂ} (hq : ‖q‖ < 1) :
    AddSubmonoid.semigroupThetaSeries 3 10 q =
      ∑' n : {n : ℤ → ℕ // n ∈ AddSubmonoid.semigroupIntCone 3 10},
        q ^ (AddSubmonoid.semigroupQuadForm 3 10 (fun t ↦ (n.1 t : ℤ))).toNat *
          ((TauCeti.qPochhammer q q (n.1 11) * TauCeti.qPochhammer q q (n.1 14 - n.1 1) *
              TauCeti.qPochhammer q q (n.1 17 - n.1 4)) /
            (TauCeti.qPochhammer q q (n.1 11 - n.1 1) *
              TauCeti.qPochhammer q q (n.1 14 - n.1 4) *
              TauCeti.qPochhammer q q (n.1 17 - n.1 7))) *
          ∏ g ∈ ({1, 2, 4, 5, 7, 8, 11, 14, 17} : Finset ℕ),
            (TauCeti.qPochhammer q q (n.1 (g : ℤ) - n.1 ((g : ℤ) - 3)))⁻¹ := by
  rw [AddSubmonoid.semigroupThetaSeries_eq_tsum_subtype]
  refine tsum_congr fun n ↦ ?_
  have hsupp := (mem_semigroupIntCone_three_ten_iff.mp n.2).1
  have hneg {t : ℤ} (ht : t < 0) : n.1 t = 0 := by
    refine hsupp t fun g hg ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rw [mul_assoc _ (_ / _)]
  congr 1
  rw [AddSubmonoid.semigroupPochhammerProd_def, pairGapFinset_three_ten]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
    or_false, not_false_eq_true, Finset.prod_singleton, Nat.cast_one, Nat.cast_ofNat]
  norm_num only
  rw [hneg (by decide : (-12 : ℤ) < 0), hneg (by decide : (-9 : ℤ) < 0),
    hneg (by decide : (-11 : ℤ) < 0), hneg (by decide : (-8 : ℤ) < 0),
    hneg (by decide : (-6 : ℤ) < 0), hneg (by decide : (-5 : ℤ) < 0),
    hneg (by decide : (-3 : ℤ) < 0), hneg (by decide : (-2 : ℤ) < 0),
    hneg (by decide : (-1 : ℤ) < 0)]
  simp only [Nat.sub_zero]
  have hp1 := qPochhammer_self_ne_zero hq (n.1 1)
  have hp2 := qPochhammer_self_ne_zero hq (n.1 2)
  have hp4 := qPochhammer_self_ne_zero hq (n.1 4)
  have hp5 := qPochhammer_self_ne_zero hq (n.1 5)
  have hp7 := qPochhammer_self_ne_zero hq (n.1 7)
  have hp8 := qPochhammer_self_ne_zero hq (n.1 8)
  have hp11_1 := qPochhammer_self_ne_zero hq (n.1 11 - n.1 1)
  have hp14_4 := qPochhammer_self_ne_zero hq (n.1 14 - n.1 4)
  have hp17_7 := qPochhammer_self_ne_zero hq (n.1 17 - n.1 7)
  have hd4 := qPochhammer_self_ne_zero hq (n.1 4 - n.1 1)
  have hd5 := qPochhammer_self_ne_zero hq (n.1 5 - n.1 2)
  have hd7 := qPochhammer_self_ne_zero hq (n.1 7 - n.1 4)
  have hd8 := qPochhammer_self_ne_zero hq (n.1 8 - n.1 5)
  have hd11 := qPochhammer_self_ne_zero hq (n.1 11 - n.1 8)
  have hd14 := qPochhammer_self_ne_zero hq (n.1 14 - n.1 11)
  have hd17 := qPochhammer_self_ne_zero hq (n.1 17 - n.1 14)
  simp only [inv_eq_one_div]
  field_simp [hp1, hp2, hp4, hp5, hp7, hp8, hp11_1, hp14_4, hp17_7,
    hd4, hd5, hd7, hd8, hd11, hd14, hd17]

end Papers.arxiv_2608_05480
