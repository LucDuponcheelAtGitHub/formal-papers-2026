module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Amit, Lucas Chen, Christopher
   Housholder, Joshua Im, Joshua Khan, Steven J. Miller, Mateo Palomares, Devayani Pradhan,
   "Product and Quotient Set Dominance in Finite Groups", arXiv:2610.12912v1,
   https://arxiv.org/abs/2610.12912v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_12912.CharacterFormula

/-!
# Concrete Forbiddance Digraphs, Loop-Deletion Example, and Counterexample `C_6 × S_3`

Formalization of the concrete forbiddance digraph example in Section 3, the
directed-to-undirected loop-deletion example in Section 4, and
the `C_6 × S_3` (`GAP ID (36, 12)`) first-moment evaluation in Section 8 of Amit et al.,
*Product and Quotient Set Dominance in Finite Groups* (`arXiv:2610.12912v1`), under standard Lean
axioms:

1. **Direct-product conjugacy, fixed-point, and divisor Lucas helpers**:
   `conjClasses_isConj_prod_iff`, `conjClassesProdEquiv`, `conjClasses_card_carrier_mk_prod`,
   `forbProdFixedCount_prod`, `forbProdFixedCount_two_mul_orderOf`, and `prod_divisors_*`.
2. **Section 3 Example & Figure 1**:
   explicit forbiddance digraph `forbProdDigraph (Equiv.Perm (Fin 4)) s4ForbProdElt` in `S_4` for
   `g = (1 2 3)`, verifying cycle multiplicities `c(1) = 1`, `c(2) = 1`, `c(3) = 3`, `c(6) = 2`
   (one self-loop, one `2`-cycle, three `3`-cycles, and two `6`-cycles), the `7`-element
   independent set `s4Fig1IndepSet`, and exact index
   `i(F_P((1 2 3))) = 1 * 3 * 4^3 * 18^2 = 62208`.
3. **Section 4 Loop-Deletion Example & Figure 2**:
   explicit `4`-vertex digraph `fig2Digraph` (`0 → 1`, `0 ↔ 2`, `2 → 3`, self-loop `3 → 3`) with
   Merrifield–Simmons index `5`, equal to the simple-graph Merrifield–Simmons index after deleting
   its looped vertex `3`.
4. **Section 8 Counterexample `C_6 × S_3` (`GAP ID (36, 12)`)**:
   exact evaluation `momentSum (Multiplicative (ZMod 6) × DihedralGroup 3) 1 = -86815800 < 0`
   across all `18` conjugacy classes via `momentSum_one_eq_sum_conjClasses_rep`.

## Main declarations

- `conjClasses_isConj_prod_iff`, `conjClassesProdEquiv`, `conjClasses_card_carrier_mk_prod`,
  `forbProdFixedCount_prod`, `forbProdFixedCount_two_mul_orderOf`, `prod_divisors_two`,
  `prod_divisors_four`, `prod_divisors_six`, `prod_divisors_eight`, `prod_divisors_twelve`,
  `prod_divisors_sixteen`
- `s4ForbProdElt`, `s4Fig1IndepSet`, `s4Fig1IndepSet_card`, `s4Fig1IndepSet_mem_indepFinsets`,
  `s4ForbProdElt_notMem_prodSet`, `s4_fig1_edges_witness`, `s4_forbProdPerm_cycle_witness`,
  `s4_forbProdDigraph_merrifieldSimmonsIndex`
- `fig2Digraph`, `fig2Digraph_merrifieldSimmonsIndex`,
  `fig2Digraph_loopDeleted_merrifieldSimmonsIndex`
- `momentSum_one_c6_prod_d3`, `momentSum_one_c6_prod_d3_neg`

## Source correspondence

`main.tex` (`arXiv:2610.12912v1`):
- Section 3 (`lines 339–380`): `s4ForbProdElt`, `s4Fig1IndepSet`,
  `s4Fig1IndepSet_card`, `s4Fig1IndepSet_mem_indepFinsets`, `s4ForbProdElt_notMem_prodSet`,
  `s4_fig1_edges_witness`, `s4_forbProdPerm_cycle_witness`,
  `s4_forbProdDigraph_merrifieldSimmonsIndex`.
- Section 4 (`lines 735–760`): `fig2Digraph`,
  `fig2Digraph_merrifieldSimmonsIndex`, `fig2Digraph_loopDeleted_merrifieldSimmonsIndex`.
- Section 8 (`lines 1248–1250`): `momentSum_one_c6_prod_d3`, `momentSum_one_c6_prod_d3_neg`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_12912

open scoped Finset

/-- In a direct product of groups `G × H`, two pairs are conjugate if and only if both
coordinates are conjugate. -/
theorem conjClasses_isConj_prod_iff {G H : Type*} [Group G] [Group H] {a₁ b₁ : G} {a₂ b₂ : H} :
    IsConj (a₁, a₂) (b₁, b₂) ↔ IsConj a₁ b₁ ∧ IsConj a₂ b₂ := by
  simp only [isConj_iff, Prod.exists, Prod.ext_iff, Prod.fst_mul, Prod.snd_mul,
    Prod.fst_inv, Prod.snd_inv]
  exact ⟨fun ⟨c₁, c₂, h₁, h₂⟩ ↦ ⟨⟨c₁, h₁⟩, ⟨c₂, h₂⟩⟩,
    fun ⟨⟨c₁, h₁⟩, ⟨c₂, h₂⟩⟩ ↦ ⟨c₁, c₂, h₁, h₂⟩⟩

/-- Canonical equivalence `ConjClasses (G × H) ≃ ConjClasses G × ConjClasses H`. -/
def conjClassesProdEquiv (G H : Type*) [Group G] [Group H] :
    ConjClasses (G × H) ≃ ConjClasses G × ConjClasses H where
  toFun c := (ConjClasses.map (MonoidHom.fst G H) c, ConjClasses.map (MonoidHom.snd G H) c)
  invFun p := Quotient.liftOn₂ (s₁ := IsConj.setoid G) (s₂ := IsConj.setoid H) p.1 p.2
    (fun g h ↦ ConjClasses.mk (g, h)) fun _ _ _ _ hg hh ↦
      ConjClasses.mk_eq_mk_iff_isConj.mpr (conjClasses_isConj_prod_iff.mpr ⟨hg, hh⟩)
  left_inv c := by obtain ⟨⟨g, h⟩, rfl⟩ := ConjClasses.exists_rep c; rfl
  right_inv p := by
    rcases p with ⟨cg, ch⟩
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep cg; obtain ⟨h, rfl⟩ := ConjClasses.exists_rep ch; rfl

@[simp]
theorem conjClassesProdEquiv_apply {G H : Type*} [Group G] [Group H] (c : ConjClasses (G × H)) :
    conjClassesProdEquiv G H c =
      (ConjClasses.map (MonoidHom.fst G H) c, ConjClasses.map (MonoidHom.snd G H) c) := by rfl

@[simp]
theorem conjClassesProdEquiv_symm_apply_mk {G H : Type*} [Group G] [Group H] (g : G) (h : H) :
    (conjClassesProdEquiv G H).symm (ConjClasses.mk g, ConjClasses.mk h) =
      ConjClasses.mk (g, h) := by rfl

/-- Conjugacy-class cardinality in a direct product `G × H`:
`|ConjClasses.mk (g, h)| = |ConjClasses.mk g| * |ConjClasses.mk h|`. -/
theorem conjClasses_card_carrier_mk_prod {G H : Type*} [Group G] [Group H] (g : G) (h : H) :
    Nat.card (ConjClasses.mk (g, h)).carrier =
      Nat.card (ConjClasses.mk g).carrier * Nat.card (ConjClasses.mk h).carrier := by
  have heq : (ConjClasses.mk (g, h)).carrier ≃
      (ConjClasses.mk g).carrier × (ConjClasses.mk h).carrier :=
    { toFun := fun ⟨x, hx⟩ ↦ by
        rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj,
          conjClasses_isConj_prod_iff] at hx
        exact (⟨x.1, by
            rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]; exact hx.1⟩,
          ⟨x.2, by
            rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]; exact hx.2⟩)
      invFun := fun ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ ↦ by
        rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj] at hx₁ hx₂
        exact ⟨(x₁, x₂), by
          rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj,
            conjClasses_isConj_prod_iff]
          exact ⟨hx₁, hx₂⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  rw [Nat.card_congr heq, Nat.card_prod]



section DirectProductHelpers

private lemma forbProdPerm_iterate_prod {G H : Type*} [Group G] [Group H] (g : G) (h : H)
    (d : ℕ) (x : G) (y : H) :
    (forbProdPerm (G × H) (g, h))^[d] (x, y) =
      ((forbProdPerm G g)^[d] x, (forbProdPerm H h)^[d] y) := by
  induction d generalizing x y with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [forbProdPerm_apply, Prod.inv_mk, Prod.mk_mul_mk]
    exact ih _ _

/-- Direct-product multiplicativity of product-forbiddance fixed-point counts:
`forbProdFixedCount (G × H) d (g, h) = forbProdFixedCount G d g * forbProdFixedCount H d h`. -/
theorem forbProdFixedCount_prod (G H : Type*) [Group G] [Fintype G] [Group H] [Fintype H]
    (d : ℕ) (g : G) (h : H) :
    forbProdFixedCount (G × H) d (g, h) =
      forbProdFixedCount G d g * forbProdFixedCount H d h := by
  classical
  rw [forbProdFixedCount_eq_card_filter, forbProdFixedCount_eq_card_filter,
    forbProdFixedCount_eq_card_filter, ← Finset.card_product]
  congr 1; ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
    forbProdPerm_iterate_prod, Prod.mk_inj]

end DirectProductHelpers

section LucasAndMoebiusHelpers

/-- `Nat.lucas 3 = 4`. -/
lemma lucas_three : Nat.lucas 3 = 4 := by
  rw [show 3 = 1 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_one, Nat.lucas_two]
/-- `Nat.lucas 4 = 7`. -/
lemma lucas_four : Nat.lucas 4 = 7 := by
  rw [show 4 = 2 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_two, lucas_three]
private lemma lucas_five : Nat.lucas 5 = 11 := by
  rw [show 5 = 3 + 2 from rfl, Nat.lucas_add_two, lucas_three, lucas_four]
/-- `Nat.lucas 6 = 18`. -/
lemma lucas_six : Nat.lucas 6 = 18 := by
  rw [show 6 = 4 + 2 from rfl, Nat.lucas_add_two, lucas_four, lucas_five]
private lemma lucas_seven : Nat.lucas 7 = 29 := by
  rw [show 7 = 5 + 2 from rfl, Nat.lucas_add_two, lucas_five, lucas_six]
/-- `Nat.lucas 8 = 47`. -/
lemma lucas_eight : Nat.lucas 8 = 47 := by
  rw [show 8 = 6 + 2 from rfl, Nat.lucas_add_two, lucas_six, lucas_seven]
private lemma moebius_two_pow {k : ℕ} (hk : 2 ≤ k) : ArithmeticFunction.moebius (2 ^ k) = 0 := by
  rw [ArithmeticFunction.moebius_apply_prime_pow Nat.prime_two (by omega), ite_eq_right (by omega)]
private lemma moebius_six : ArithmeticFunction.moebius 6 = 1 := by
  rw [show (6 : ℕ) = 2 * 3 from rfl, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
    (by decide), ArithmeticFunction.moebius_apply_prime Nat.prime_two,
    ArithmeticFunction.moebius_apply_prime Nat.prime_three]; norm_num
private lemma moebius_twelve : ArithmeticFunction.moebius 12 = 0 := by
  rw [show (12 : ℕ) = 2 ^ 2 * 3 from rfl,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide),
    moebius_two_pow (le_refl 2), zero_mul]

private lemma cycleCount_one_eq {G : Type*} [Group G] [Fintype G] (g : G)
    {n₁ : ℕ} (h₁ : forbProdFixedCount G 1 g = n₁) :
    Digraph.permCycleLengthCount (forbProdPerm G g) 1 = n₁ := by
  have h := mul_permCycleLengthCount_forbProdPerm_eq_sum_moebius g (m := 1) (by decide)
  rw [show (1 : ℕ).divisors = {1} from by decide, Finset.sum_singleton, Nat.div_self (by decide),
    ArithmeticFunction.moebius_apply_one, h₁] at h
  omega

private lemma cycleCount_two_pow_succ_eq {G : Type*} [Group G] [Fintype G] (g : G) (k : ℕ)
    {a b : ℕ} (ha : forbProdFixedCount G (2 ^ k) g = a)
    (hb : forbProdFixedCount G (2 ^ (k + 1)) g = b) :
    Digraph.permCycleLengthCount (forbProdPerm G g) (2 ^ (k + 1)) = (b - a) / 2 ^ (k + 1) := by
  have hm_pos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
  have h := mul_permCycleLengthCount_forbProdPerm_eq_sum_moebius g hm_pos
  rw [Nat.sum_divisors_prime_pow Nat.prime_two] at h
  have hsum_tail : ∑ j ∈ Finset.range k,
      ArithmeticFunction.moebius (2 ^ (k + 1) / 2 ^ j) *
        (forbProdFixedCount G (2 ^ j) g : ℤ) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    rw [Nat.pow_div hjk.le.step (by decide), moebius_two_pow (by omega), zero_mul]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, hsum_tail, zero_add,
    Nat.pow_div (Nat.le_succ k) (by decide), show k + 1 - k = 1 from by omega, pow_one,
    Nat.div_self hm_pos, ArithmeticFunction.moebius_apply_prime Nat.prime_two,
    ArithmeticFunction.moebius_apply_one, ha, hb] at h
  have hle : a ≤ b := by
    have hnn : (0 : ℤ) ≤ -1 * (a : ℤ) + 1 * (b : ℤ) := h ▸ Nat.cast_nonneg _
    omega
  have hnat : 2 ^ (k + 1) * Digraph.permCycleLengthCount (forbProdPerm G g) (2 ^ (k + 1)) =
      b - a := by
    exact_mod_cast (by rw [Nat.cast_sub hle, h]; ring :
      ((2 ^ (k + 1) * Digraph.permCycleLengthCount (forbProdPerm G g) (2 ^ (k + 1)) : ℕ) : ℤ) =
        ((b - a : ℕ) : ℤ))
  rw [← hnat, Nat.mul_div_cancel_left _ hm_pos]

private lemma cycleCount_three_eq {G : Type*} [Group G] [Fintype G] (g : G)
    {n₁ n₃ : ℕ} (h₁ : forbProdFixedCount G 1 g = n₁) (h₃ : forbProdFixedCount G 3 g = n₃) :
    Digraph.permCycleLengthCount (forbProdPerm G g) 3 = (n₃ - n₁) / 3 := by
  have h := mul_permCycleLengthCount_forbProdPerm_eq_sum_moebius g (m := 3) (by decide)
  rw [show (3 : ℕ).divisors = {1, 3} from by decide, Finset.sum_pair (by decide),
    show (3 / 1 : ℕ) = 3 from rfl, show (3 / 3 : ℕ) = 1 from rfl,
    ArithmeticFunction.moebius_apply_prime Nat.prime_three,
    ArithmeticFunction.moebius_apply_one, h₁, h₃] at h; omega

private lemma cycleCount_six_eq {G : Type*} [Group G] [Fintype G] (g : G)
    {n₁ n₂ n₃ n₆ : ℕ} (h₁ : forbProdFixedCount G 1 g = n₁) (h₂ : forbProdFixedCount G 2 g = n₂)
    (h₃ : forbProdFixedCount G 3 g = n₃) (h₆ : forbProdFixedCount G 6 g = n₆) :
    Digraph.permCycleLengthCount (forbProdPerm G g) 6 = (n₆ + n₁ - (n₂ + n₃)) / 6 := by
  have h := mul_permCycleLengthCount_forbProdPerm_eq_sum_moebius g (m := 6) (by decide)
  rw [show (6 : ℕ).divisors = {1, 2, 3, 6} from by decide] at h
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton] at h
  rw [show (6 / 1 : ℕ) = 6 from rfl, show (6 / 2 : ℕ) = 3 from rfl,
    show (6 / 3 : ℕ) = 2 from rfl, show (6 / 6 : ℕ) = 1 from rfl, moebius_six,
    ArithmeticFunction.moebius_apply_prime Nat.prime_three,
    ArithmeticFunction.moebius_apply_prime Nat.prime_two,
    ArithmeticFunction.moebius_apply_one, h₁, h₂, h₃, h₆] at h; omega

private lemma cycleCount_twelve_eq {G : Type*} [Group G] [Fintype G] (g : G)
    {n₂ n₄ n₆ n₁₂ : ℕ} (h₂ : forbProdFixedCount G 2 g = n₂) (h₄ : forbProdFixedCount G 4 g = n₄)
    (h₆ : forbProdFixedCount G 6 g = n₆) (h₁₂ : forbProdFixedCount G 12 g = n₁₂) :
    Digraph.permCycleLengthCount (forbProdPerm G g) 12 = (n₁₂ + n₂ - (n₄ + n₆)) / 12 := by
  have h := mul_permCycleLengthCount_forbProdPerm_eq_sum_moebius g (m := 12) (by decide)
  rw [show (12 : ℕ).divisors = {1, 2, 3, 4, 6, 12} from by decide] at h
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton] at h
  rw [show (12 / 1 : ℕ) = 12 from rfl, show (12 / 2 : ℕ) = 6 from rfl,
    show (12 / 3 : ℕ) = 2 ^ 2 from rfl, show (12 / 4 : ℕ) = 3 from rfl,
    show (12 / 6 : ℕ) = 2 from rfl, show (12 / 12 : ℕ) = 1 from rfl, moebius_twelve, moebius_six,
    moebius_two_pow (le_refl 2), ArithmeticFunction.moebius_apply_prime Nat.prime_three,
    ArithmeticFunction.moebius_apply_prime Nat.prime_two,
    ArithmeticFunction.moebius_apply_one, h₂, h₄, h₆, h₁₂] at h; omega

/-- Divisor Lucas product for an element of order `1`. -/
lemma prod_divisors_two {G : Type*} [Group G] [Fintype G] (g : G) (hord : orderOf g = 1)
    {n₁ n₂ : ℕ} (h₁ : forbProdFixedCount G 1 g = n₁) (h₂ : forbProdFixedCount G 2 g = n₂) :
    ∏ m ∈ (2 * orderOf g).divisors,
      Nat.lucas m ^ Digraph.permCycleLengthCount (forbProdPerm G g) m = 3 ^ ((n₂ - n₁) / 2) := by
  have hc2 := cycleCount_two_pow_succ_eq g 0 (by simpa using h₁) (by simpa using h₂)
  rw [show (2 ^ 1 : ℕ) = 2 from rfl] at hc2
  rw [hord, show (2 * 1 : ℕ).divisors = {1, 2} from by decide, Finset.prod_pair (by decide),
    cycleCount_one_eq g h₁, hc2, Nat.lucas_one, Nat.lucas_two, one_pow, one_mul]

/-- Divisor Lucas product for an element of order `2`. -/
lemma prod_divisors_four {G : Type*} [Group G] [Fintype G] (g : G) (hord : orderOf g = 2)
    {n₁ n₂ n₄ : ℕ} (h₁ : forbProdFixedCount G 1 g = n₁)
    (h₂ : forbProdFixedCount G 2 g = n₂) (h₄ : forbProdFixedCount G 4 g = n₄) :
    ∏ m ∈ (2 * orderOf g).divisors,
      Nat.lucas m ^ Digraph.permCycleLengthCount (forbProdPerm G g) m =
      3 ^ ((n₂ - n₁) / 2) * 7 ^ ((n₄ - n₂) / 4) := by
  have hc2 := cycleCount_two_pow_succ_eq g 0 (by simpa using h₁) (by simpa using h₂)
  have hc4 := cycleCount_two_pow_succ_eq g 1 (by simpa using h₂) (by simpa using h₄)
  rw [show (2 ^ 1 : ℕ) = 2 from rfl] at hc2; rw [show (2 ^ 2 : ℕ) = 4 from rfl] at hc4
  rw [hord, show (2 * 2 : ℕ).divisors = {1, 2, 4} from by decide]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton,
    cycleCount_one_eq g h₁, hc2, hc4, Nat.lucas_one, Nat.lucas_two, lucas_four, one_pow, one_mul]

/-- Divisor Lucas product for an element of order `3`. -/
lemma prod_divisors_six {G : Type*} [Group G] [Fintype G] (g : G) (hord : orderOf g = 3)
    {n₁ n₂ n₃ n₆ : ℕ} (h₁ : forbProdFixedCount G 1 g = n₁) (h₂ : forbProdFixedCount G 2 g = n₂)
    (h₃ : forbProdFixedCount G 3 g = n₃) (h₆ : forbProdFixedCount G 6 g = n₆) :
    ∏ m ∈ (2 * orderOf g).divisors,
      Nat.lucas m ^ Digraph.permCycleLengthCount (forbProdPerm G g) m =
      3 ^ ((n₂ - n₁) / 2) * 4 ^ ((n₃ - n₁) / 3) * 18 ^ ((n₆ + n₁ - (n₂ + n₃)) / 6) := by
  have hc2 := cycleCount_two_pow_succ_eq g 0 (by simpa using h₁) (by simpa using h₂)
  rw [show (2 ^ 1 : ℕ) = 2 from rfl] at hc2
  rw [hord, show (2 * 3 : ℕ).divisors = {1, 2, 3, 6} from by decide]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton,
    cycleCount_one_eq g h₁, hc2, cycleCount_three_eq g h₁ h₃, cycleCount_six_eq g h₁ h₂ h₃ h₆,
    Nat.lucas_one, Nat.lucas_two, lucas_three, lucas_six, one_pow, one_mul, mul_assoc]

/-- Divisor Lucas product for an element of order `4`. -/
lemma prod_divisors_eight {G : Type*} [Group G] [Fintype G] (g : G) (hord : orderOf g = 4)
    {n₁ n₂ n₄ n₈ : ℕ} (h₁ : forbProdFixedCount G 1 g = n₁) (h₂ : forbProdFixedCount G 2 g = n₂)
    (h₄ : forbProdFixedCount G 4 g = n₄) (h₈ : forbProdFixedCount G 8 g = n₈) :
    ∏ m ∈ (2 * orderOf g).divisors,
      Nat.lucas m ^ Digraph.permCycleLengthCount (forbProdPerm G g) m =
      3 ^ ((n₂ - n₁) / 2) * 7 ^ ((n₄ - n₂) / 4) * 47 ^ ((n₈ - n₄) / 8) := by
  have hc2 := cycleCount_two_pow_succ_eq g 0 (by simpa using h₁) (by simpa using h₂)
  have hc4 := cycleCount_two_pow_succ_eq g 1 (by simpa using h₂) (by simpa using h₄)
  have hc8 := cycleCount_two_pow_succ_eq g 2 (by simpa using h₄) (by simpa using h₈)
  rw [show (2 ^ 1 : ℕ) = 2 from rfl] at hc2; rw [show (2 ^ 2 : ℕ) = 4 from rfl] at hc4
  rw [show (2 ^ 3 : ℕ) = 8 from rfl] at hc8
  rw [hord, show (2 * 4 : ℕ).divisors = {1, 2, 4, 8} from by decide]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton,
    cycleCount_one_eq g h₁, hc2, hc4, hc8, Nat.lucas_one, Nat.lucas_two, lucas_four, lucas_eight,
    one_pow, one_mul, mul_assoc]

/-- Divisor Lucas product for an element of order `6` with zero `12`-cycles. -/
lemma prod_divisors_twelve {G : Type*} [Group G] [Fintype G] (g : G) (hord : orderOf g = 6)
    {n₁ n₂ n₃ n₄ n₆ n₁₂ : ℕ} (h₁ : forbProdFixedCount G 1 g = n₁)
    (h₂ : forbProdFixedCount G 2 g = n₂) (h₃ : forbProdFixedCount G 3 g = n₃)
    (h₄ : forbProdFixedCount G 4 g = n₄) (h₆ : forbProdFixedCount G 6 g = n₆)
    (h₁₂ : forbProdFixedCount G 12 g = n₁₂) (hz : n₁₂ + n₂ = n₄ + n₆) :
    ∏ m ∈ (2 * orderOf g).divisors,
      Nat.lucas m ^ Digraph.permCycleLengthCount (forbProdPerm G g) m =
      3 ^ ((n₂ - n₁) / 2) * 4 ^ ((n₃ - n₁) / 3) * 7 ^ ((n₄ - n₂) / 4) *
        18 ^ ((n₆ + n₁ - (n₂ + n₃)) / 6) := by
  have hc2 := cycleCount_two_pow_succ_eq g 0 (by simpa using h₁) (by simpa using h₂)
  have hc4 := cycleCount_two_pow_succ_eq g 1 (by simpa using h₂) (by simpa using h₄)
  rw [show (2 ^ 1 : ℕ) = 2 from rfl] at hc2; rw [show (2 ^ 2 : ℕ) = 4 from rfl] at hc4
  have hc12 : Digraph.permCycleLengthCount (forbProdPerm G g) 12 = 0 := by
    rw [cycleCount_twelve_eq g h₂ h₄ h₆ h₁₂, hz, Nat.sub_self, Nat.zero_div]
  rw [hord, show (2 * 6 : ℕ).divisors = {1, 2, 3, 4, 6, 12} from by decide]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton,
    cycleCount_one_eq g h₁, hc2, cycleCount_three_eq g h₁ h₃, hc4,
    cycleCount_six_eq g h₁ h₂ h₃ h₆, hc12, pow_zero, mul_one,
    Nat.lucas_one, Nat.lucas_two, lucas_three, lucas_four, lucas_six, one_pow, one_mul, mul_assoc]

/-- Divisor Lucas product for an element of order `8` with zero `16`-cycles. -/
lemma prod_divisors_sixteen {G : Type*} [Group G] [Fintype G] (g : G) (hord : orderOf g = 8)
    {n₁ n₂ n₄ n₈ n₁₆ : ℕ} (h₁ : forbProdFixedCount G 1 g = n₁)
    (h₂ : forbProdFixedCount G 2 g = n₂) (h₄ : forbProdFixedCount G 4 g = n₄)
    (h₈ : forbProdFixedCount G 8 g = n₈) (h₁₆ : forbProdFixedCount G 16 g = n₁₆) (hz : n₁₆ = n₈) :
    ∏ m ∈ (2 * orderOf g).divisors,
      Nat.lucas m ^ Digraph.permCycleLengthCount (forbProdPerm G g) m =
      3 ^ ((n₂ - n₁) / 2) * 7 ^ ((n₄ - n₂) / 4) * 47 ^ ((n₈ - n₄) / 8) := by
  have hc2 := cycleCount_two_pow_succ_eq g 0 (by simpa using h₁) (by simpa using h₂)
  have hc4 := cycleCount_two_pow_succ_eq g 1 (by simpa using h₂) (by simpa using h₄)
  have hc8 := cycleCount_two_pow_succ_eq g 2 (by simpa using h₄) (by simpa using h₈)
  have hc16 : Digraph.permCycleLengthCount (forbProdPerm G g) 16 = 0 := by
    have h := cycleCount_two_pow_succ_eq g 3 (by simpa using h₈) (by simpa using h₁₆)
    rw [show (2 ^ 4 : ℕ) = 16 from rfl, hz, Nat.sub_self, Nat.zero_div] at h; exact h
  rw [show (2 ^ 1 : ℕ) = 2 from rfl] at hc2; rw [show (2 ^ 2 : ℕ) = 4 from rfl] at hc4
  rw [show (2 ^ 3 : ℕ) = 8 from rfl] at hc8
  rw [hord, show (2 * 8 : ℕ).divisors = {1, 2, 4, 8, 16} from by decide]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton,
    cycleCount_one_eq g h₁, hc2, hc4, hc8, hc16, pow_zero, mul_one,
    Nat.lucas_one, Nat.lucas_two, lucas_four, lucas_eight, one_pow, one_mul, mul_assoc]

/-- Every vertex is fixed by `(forbProdPerm G g)^[2 * orderOf g]`. -/
lemma forbProdFixedCount_two_mul_orderOf {G : Type*} [Group G] [Fintype G] (g : G) :
    forbProdFixedCount G (2 * orderOf g) g = Fintype.card G := by
  classical
  rw [forbProdFixedCount_eq_card_filter]
  have hfilt : (Finset.univ.filter fun x : G ↦ (forbProdPerm G g)^[2 * orderOf g] x = x) =
      Finset.univ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rw [forbProdPerm_iterate_two_mul, inv_pow, pow_orderOf_eq_one, inv_one, one_mul, mul_one]
  rw [hfilt, Finset.card_univ]

end LucasAndMoebiusHelpers

section S4Figure1Example

/-- The 3-cycle `(1 2 3)` in `Equiv.Perm (Fin 4)` (`0 ↦ 1 ↦ 2 ↦ 0, 3 ↦ 3`). -/
def s4ForbProdElt : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 1 * Equiv.swap 1 2

/-- Definitional unfolding of `s4ForbProdElt`. -/
lemma s4ForbProdElt_def : s4ForbProdElt = Equiv.swap 0 1 * Equiv.swap 1 2 := by rfl

/-- The 7-element independent set `{(1 3 4), (1 4 2), (2 4 3), (2 4), (1 2 4), e, (1 3 4 2)}` of
`forbProdDigraph (Equiv.Perm (Fin 4)) s4ForbProdElt`. -/
def s4Fig1IndepSet : Finset (Equiv.Perm (Fin 4)) :=
  { Equiv.swap 0 2 * Equiv.swap 2 3, Equiv.swap 0 3 * Equiv.swap 3 1,
    Equiv.swap 1 3 * Equiv.swap 3 2, Equiv.swap 1 3, Equiv.swap 0 1 * Equiv.swap 1 3,
    1, Equiv.swap 0 2 * Equiv.swap 2 3 * Equiv.swap 3 1 }

/-- Definitional unfolding of `s4Fig1IndepSet`. -/
lemma s4Fig1IndepSet_def : s4Fig1IndepSet =
    { Equiv.swap 0 2 * Equiv.swap 2 3, Equiv.swap 0 3 * Equiv.swap 3 1,
      Equiv.swap 1 3 * Equiv.swap 3 2, Equiv.swap 1 3, Equiv.swap 0 1 * Equiv.swap 1 3,
      1, Equiv.swap 0 2 * Equiv.swap 2 3 * Equiv.swap 3 1 } := by rfl

/-- `s4Fig1IndepSet` has exact cardinality `7`. -/
theorem s4Fig1IndepSet_card : s4Fig1IndepSet.card = 7 := by decide

/-- `s4Fig1IndepSet` is an independent set of `F_P((1 2 3))` in `S_4`. -/
theorem s4Fig1IndepSet_mem_indepFinsets :
    s4Fig1IndepSet ∈ (forbProdDigraph (Equiv.Perm (Fin 4)) s4ForbProdElt).indepFinsets := by
  rw [Digraph.mem_indepFinsets]; simp only [forbProdDigraph_adj]; decide

/-- `(1 2 3)` does not belong to the product set `s4Fig1IndepSet * s4Fig1IndepSet`. -/
theorem s4ForbProdElt_notMem_prodSet : s4ForbProdElt ∉ prodSet s4Fig1IndepSet := by
  rw [mem_prodSet_iff]
  rintro ⟨x, hx, y, hy, hxy⟩
  exact ((Digraph.mem_indepFinsets _ _).mp s4Fig1IndepSet_mem_indepFinsets hx hy)
    ((forbProdDigraph_adj _ _ _ _).mpr hxy)

/-- Spot-check of directed edges of `F_P((1 2 3))` in `S_4`: the self-loop on `(1 3 2)`, the
2-cycle `1 ↔ (1 2 3)`, and the 6-cycle `(1 3 4) → (1 2)(3 4) → (2 4 3) → (1 3)(2 4) → (1 4 2) →
(1 4)(2 3) → (1 3 4)`. -/
theorem s4_fig1_edges_witness :
    let D := forbProdDigraph (Equiv.Perm (Fin 4)) s4ForbProdElt
    let c132 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 2 1
    let c134 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 2 3
    let c12_34 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
    let c243 : Equiv.Perm (Fin 4) := Equiv.swap 1 3 * Equiv.swap 3 2
    let c13_24 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
    let c142 : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 3 1
    let c14_23 : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
    D.Adj c132 c132 ∧ (D.Adj 1 s4ForbProdElt ∧ D.Adj s4ForbProdElt 1) ∧
      (D.Adj c134 c12_34 ∧ D.Adj c12_34 c243 ∧ D.Adj c243 c13_24 ∧
        D.Adj c13_24 c142 ∧ D.Adj c142 c14_23 ∧ D.Adj c14_23 c134) := by
  intro D c132 c134 c12_34 c243 c13_24 c142 c14_23; simp only [D, forbProdDigraph_adj]; decide

/-- Fixed-point counts `L(d, (1 2 3))` (`d ∈ {1, 2, 3, 6}`) and cycle multiplicities `c(1) = 1`,
`c(2) = 1`, `c(3) = 3`, `c(6) = 2` for `forbProdPerm (Equiv.Perm (Fin 4)) s4ForbProdElt`. -/
theorem s4_forbProdPerm_cycle_witness :
    forbProdFixedCount (Equiv.Perm (Fin 4)) 1 s4ForbProdElt = 1 ∧
      forbProdFixedCount (Equiv.Perm (Fin 4)) 2 s4ForbProdElt = 3 ∧
      forbProdFixedCount (Equiv.Perm (Fin 4)) 3 s4ForbProdElt = 10 ∧
      forbProdFixedCount (Equiv.Perm (Fin 4)) 6 s4ForbProdElt = 24 ∧
      Digraph.permCycleLengthCount (forbProdPerm (Equiv.Perm (Fin 4)) s4ForbProdElt) 1 = 1 ∧
      Digraph.permCycleLengthCount (forbProdPerm (Equiv.Perm (Fin 4)) s4ForbProdElt) 2 = 1 ∧
      Digraph.permCycleLengthCount (forbProdPerm (Equiv.Perm (Fin 4)) s4ForbProdElt) 3 = 3 ∧
      Digraph.permCycleLengthCount (forbProdPerm (Equiv.Perm (Fin 4)) s4ForbProdElt) 6 = 2 := by
  have h1 : forbProdFixedCount (Equiv.Perm (Fin 4)) 1 s4ForbProdElt = 1 := by
    rw [forbProdFixedCount_eq_card_filter]; decide
  have h2 : forbProdFixedCount (Equiv.Perm (Fin 4)) 2 s4ForbProdElt = 3 := by
    rw [forbProdFixedCount_eq_card_filter]; decide
  have h3 : forbProdFixedCount (Equiv.Perm (Fin 4)) 3 s4ForbProdElt = 10 := by
    rw [forbProdFixedCount_eq_card_filter]; decide
  have h6 : forbProdFixedCount (Equiv.Perm (Fin 4)) 6 s4ForbProdElt = 24 := by
    rw [forbProdFixedCount_eq_card_filter]; decide
  exact ⟨h1, h2, h3, h6, cycleCount_one_eq s4ForbProdElt h1,
    cycleCount_two_pow_succ_eq s4ForbProdElt 0 (by simpa using h1) (by simpa using h2),
    cycleCount_three_eq s4ForbProdElt h1 h3, cycleCount_six_eq s4ForbProdElt h1 h2 h3 h6⟩

/-- The exact Merrifield–Simmons index of `F_P((1 2 3))` in `S_4` is
`1 * 3 * 4^3 * 18^2 = 62208`. -/
theorem s4_forbProdDigraph_merrifieldSimmonsIndex :
    (forbProdDigraph (Equiv.Perm (Fin 4)) s4ForbProdElt).merrifieldSimmonsIndex = 62208 := by
  have hord : orderOf s4ForbProdElt = 3 := orderOf_eq_iff (by decide) |>.mpr
    ⟨by decide, fun m hm hpos ↦ by interval_cases m <;> revert hpos <;> decide⟩
  have hcw := s4_forbProdPerm_cycle_witness
  rw [forbProdDigraph_merrifieldSimmonsIndex_eq_prod_divisors, hord,
    show (2 * 3 : ℕ).divisors = {1, 2, 3, 6} from by decide]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton,
    hcw.2.2.2.2.1, hcw.2.2.2.2.2.1, hcw.2.2.2.2.2.2.1, hcw.2.2.2.2.2.2.2,
    Nat.lucas_one, Nat.lucas_two, lucas_three, lucas_six]
  norm_num

end S4Figure1Example

section Figure2Example

/-- Concrete `4`-vertex directed graph on `Fin 4` with directed arcs `0 → 1`, `0 ↔ 2`, `2 → 3`,
and a self-loop `3 → 3`. -/
def fig2Digraph : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 3)

@[simp]
theorem fig2Digraph_adj (u v : Fin 4) :
    fig2Digraph.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 3) := by rfl

/-- Decidable adjacency instance for `fig2Digraph`. -/
local instance instDecidableRelFig2DigraphAdj : DecidableRel fig2Digraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 3)))

/-- `fig2Digraph` has exact Merrifield–Simmons index `5` (`∅`, `{0}`, `{1}`, `{2}`, `{1, 2}`). -/
theorem fig2Digraph_merrifieldSimmonsIndex : fig2Digraph.merrifieldSimmonsIndex = 5 := by
  rw [Digraph.merrifieldSimmonsIndex_def]
  have heq : fig2Digraph.indepFinsets =
      (Finset.univ : Finset (Finset (Fin 4))).filter
        (fun I ↦ ∀ u ∈ I, ∀ v ∈ I, ¬ fig2Digraph.Adj u v) := by
    ext I; simp only [Digraph.mem_indepFinsets, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h u hu v hv ↦ h hu hv, fun h u v hu hv ↦ h u hu v hv⟩
  rw [heq]; decide

/-- Deleting the looped vertex `3` from `fig2Digraph` yields an induced underlying simple graph
and an induced loopless subdigraph both having Merrifield–Simmons index `5`. -/
theorem fig2Digraph_loopDeleted_merrifieldSimmonsIndex :
    (fig2Digraph.toSimpleGraphInclusive.induce
      {v : Fin 4 | ¬ fig2Digraph.Adj v v}).merrifieldSimmonsIndex = 5 ∧
    (fig2Digraph.induce
      {v : Fin 4 | ¬ fig2Digraph.Adj v v}).merrifieldSimmonsIndex = 5 := by
  have hloop : (fig2Digraph.induce {v : Fin 4 | ¬ fig2Digraph.Adj v v}).IsLoopless :=
    fun ⟨_, hv⟩ hadj ↦ hv (Digraph.induce_adj.mp hadj)
  have heq : (fig2Digraph.induce {v : Fin 4 | ¬ fig2Digraph.Adj v v}).toSimpleGraphInclusive =
      fig2Digraph.toSimpleGraphInclusive.induce {v : Fin 4 | ¬ fig2Digraph.Adj v v} := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, Subtype.ext_iff]
  have h1 : (fig2Digraph.toSimpleGraphInclusive.induce
      {v : Fin 4 | ¬ fig2Digraph.Adj v v}).merrifieldSimmonsIndex = 5 := by
    rw [← fig2Digraph.merrifieldSimmonsIndex_eq_toSimpleGraphInclusive_induce,
      fig2Digraph_merrifieldSimmonsIndex]
  refine ⟨h1, ?_⟩
  rw [hloop.merrifieldSimmonsIndex_eq_toSimpleGraphInclusive, heq, h1]

end Figure2Example

section C6ProdD3Counterexample

private def d3ClassIdx : DihedralGroup 3 → Fin 3
  | .r 0 => 0 | .r 1 => 1 | .r 2 => 1 | .sr _ => 2

private lemma d3ClassIdx_conj {x y : DihedralGroup 3} (h : IsConj x y) :
    d3ClassIdx x = d3ClassIdx y := by
  fin_cases x <;> fin_cases y <;> revert h <;> decide

private noncomputable def d3ConjClassesEquiv : ConjClasses (DihedralGroup 3) ≃ Fin 3 where
  toFun := Quotient.lift d3ClassIdx fun _ _ h ↦ d3ClassIdx_conj h
  invFun
    | 0 => ConjClasses.mk (DihedralGroup.r 0)
    | 1 => ConjClasses.mk (DihedralGroup.r 1)
    | 2 => ConjClasses.mk (DihedralGroup.sr 0)
  left_inv c := by
    obtain ⟨x, rfl⟩ := ConjClasses.exists_rep c
    change (match d3ClassIdx x with
      | 0 => ConjClasses.mk (DihedralGroup.r 0)
      | 1 => ConjClasses.mk (DihedralGroup.r 1)
      | 2 => ConjClasses.mk (DihedralGroup.sr 0)) = ConjClasses.mk x
    fin_cases x <;> exact ConjClasses.mk_eq_mk_iff_isConj.mpr (by decide)
  right_inv i := by fin_cases i <;> rfl

private def d3RepFin : Fin 3 → DihedralGroup 3
  | 0 => DihedralGroup.r 0 | 1 => DihedralGroup.r 1 | 2 => DihedralGroup.sr 0

private lemma c6_forbProdFixedCount_even (m : ℕ) (x : Multiplicative (ZMod 6)) :
    forbProdFixedCount (Multiplicative (ZMod 6)) (2 * m) x = 6 := by
  have htop : Subgroup.centralizer ({x ^ m} : Set (Multiplicative (ZMod 6))) = ⊤ :=
    eq_top_iff.mpr fun _ _ ↦ Subgroup.mem_centralizer_iff.mpr fun _ _ ↦ mul_comm _ _
  rw [forbProdFixedCount_two_mul_eq_card_centralizer, htop,
    Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_multiplicative, ZMod.card]

private lemma c6_forbProdFixedCount_one_and_three (k : ZMod 6) :
    forbProdFixedCount (Multiplicative (ZMod 6)) 1 (Multiplicative.ofAdd k) =
      (if k.val % 2 = 0 then 2 else 0) ∧
    forbProdFixedCount (Multiplicative (ZMod 6)) 3 (Multiplicative.ofAdd k) =
      (if k.val % 2 = 0 then 2 else 0) := by
  have h1 : ∀ c : ZMod 6, #{x : Multiplicative (ZMod 6) |
      (forbProdPerm (Multiplicative (ZMod 6)) (Multiplicative.ofAdd c))^[1] x = x} =
      if c.val % 2 = 0 then 2 else 0 := by decide
  have h3 : ∀ c : ZMod 6, #{x : Multiplicative (ZMod 6) |
      (forbProdPerm (Multiplicative (ZMod 6)) (Multiplicative.ofAdd c))^[3] x = x} =
      if c.val % 2 = 0 then 2 else 0 := by decide
  rw [forbProdFixedCount_eq_card_filter, forbProdFixedCount_eq_card_filter]
  exact ⟨h1 k, h3 k⟩

private def d3FixedExpected (j : Fin 3) (d : ℕ) : ℕ :=
  match j, d with
  | 0, 1 | 0, 3 => 4 | 0, 2 | 0, 4 | 0, 6 | 0, 12 => 6
  | 1, 1 => 1 | 1, 2 | 1, 4 => 3 | 1, 3 => 4 | 1, 6 | 1, 12 => 6
  | 2, 1 | 2, 3 => 0 | 2, 2 | 2, 6 => 2 | 2, 4 | 2, 12 => 6 | _, _ => 0

private lemma d3_forbProdFixedCount (j : Fin 3) {d : ℕ}
    (hd : d ∈ ([1, 2, 3, 4, 6, 12] : List ℕ)) :
    forbProdFixedCount (DihedralGroup 3) d (d3RepFin j) = d3FixedExpected j d := by
  have hall : ∀ (j : Fin 3), ∀ d ∈ ([1, 2, 3, 4, 6, 12] : List ℕ),
      #{x : DihedralGroup 3 | (forbProdPerm (DihedralGroup 3) (d3RepFin j))^[d] x = x} =
        d3FixedExpected j d := by decide
  rw [forbProdFixedCount_eq_card_filter]; exact hall j d hd

private lemma d3_card_carrier (j : Fin 3) :
    Nat.card (ConjClasses.mk (d3RepFin j)).carrier = match j with | 0 => 1 | 1 => 2 | 2 => 3 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hbij : ∀ j : Fin 3,
      #{y : DihedralGroup 3 | y ∈ (ConjClasses.mk (d3RepFin j)).carrier} =
        #{y : DihedralGroup 3 | d3ClassIdx y = j} := fun j ↦ by
    congr 1; ext y; simp only [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
    fin_cases j <;> fin_cases y <;> decide
  rw [hbij]; fin_cases j <;> decide

private lemma c6_card_carrier (k : ZMod 6) :
    Nat.card (ConjClasses.mk (Multiplicative.ofAdd k)).carrier = 1 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hf : (Finset.univ.filter fun y : Multiplicative (ZMod 6) ↦
      y ∈ (ConjClasses.mk (Multiplicative.ofAdd k)).carrier) = {Multiplicative.ofAdd k} := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_injective.eq_iff, Finset.mem_singleton]
  rw [hf, Finset.card_singleton]

private noncomputable def c6ProdD3ConjEquiv :
    ConjClasses (Multiplicative (ZMod 6) × DihedralGroup 3) ≃ ZMod 6 × Fin 3 :=
  (conjClassesProdEquiv _ _).trans
    (Equiv.prodCongr
      ((ConjClasses.mkEquiv (α := Multiplicative (ZMod 6))).symm.trans Multiplicative.toAdd)
      d3ConjClassesEquiv)

private def c6ProdD3RepPair (p : ZMod 6 × Fin 3) : Multiplicative (ZMod 6) × DihedralGroup 3 :=
  (Multiplicative.ofAdd p.1, d3RepFin p.2)

private lemma c6ProdD3RepPair_mk (c : ConjClasses (Multiplicative (ZMod 6) × DihedralGroup 3)) :
    ConjClasses.mk (c6ProdD3RepPair (c6ProdD3ConjEquiv c)) = c := by
  obtain ⟨⟨g, h⟩, rfl⟩ := ConjClasses.exists_rep c
  change ConjClasses.mk (Multiplicative.ofAdd (Multiplicative.toAdd g),
    d3RepFin (d3ClassIdx h)) = ConjClasses.mk (g, h)
  rw [ofAdd_toAdd]
  refine ConjClasses.mk_eq_mk_iff_isConj.mpr (conjClasses_isConj_prod_iff.mpr ⟨IsConj.refl g, ?_⟩)
  fin_cases h <;> decide

private noncomputable def c6ProdD3Term (k : ZMod 6) (j : Fin 3) : ℤ :=
  let g := c6ProdD3RepPair (k, j)
  (Nat.card (ConjClasses.mk g).carrier : ℤ) *
    ((Nat.lucas (orderOf g) ^
        (Fintype.card (Multiplicative (ZMod 6) × DihedralGroup 3) / orderOf g) : ℤ) -
      (∏ m ∈ (2 * orderOf g).divisors,
        (Nat.lucas m ^ Digraph.permCycleLengthCount (forbProdPerm _ g) m : ℕ) : ℤ))

private lemma c6ProdD3_orderOf_pair (k : ZMod 6) (j : Fin 3) :
    orderOf (Multiplicative.ofAdd k, d3RepFin j) = match k.val, j.val with
      | 0, 0 => 1 | 0, 1 => 3 | 0, 2 => 2 | 3, 0 => 2 | 3, 1 => 6 | 3, 2 => 2
      | 2, 0 | 4, 0 | 2, 1 | 4, 1 => 3 | _, _ => 6 := by
  have hc6 : orderOf (Multiplicative.ofAdd k) = 6 / Nat.gcd 6 k.val := by
    rw [orderOf_ofAdd_eq_addOrderOf, ← ZMod.natCast_zmod_val k,
      ZMod.addOrderOf_coe _ (by decide), ZMod.val_natCast, Nat.mod_eq_of_lt (ZMod.val_lt k)]
  have hd3 : orderOf (d3RepFin j) = match j.val with | 0 => 1 | 1 => 3 | _ => 2 := by
    fin_cases j <;> simp [d3RepFin, DihedralGroup.orderOf_r_one, DihedralGroup.orderOf_sr]
  have hall : ∀ (a : Fin 6) (b : Fin 3),
      (6 / Nat.gcd 6 a.val).lcm (match b.val with | 0 => 1 | 1 => 3 | _ => 2) =
        match a.val, b.val with
        | 0, 0 => 1 | 0, 1 => 3 | 0, 2 => 2 | 3, 0 => 2 | 3, 1 => 6 | 3, 2 => 2
        | 2, 0 | 4, 0 | 2, 1 | 4, 1 => 3 | _, _ => 6 := by decide
  rw [Prod.orderOf_mk, hc6, hd3]
  exact hall k j

private lemma c6ProdD3_term_eval (k : ZMod 6) (j : Fin 3) :
    c6ProdD3Term k j = match k.val, j.val with
      | 0, 0 => -4782968 | 0, 1 => -34470016 | 0, 2 => 904963104
      | 3, 0 => 0 | 3, 1 => -161558064 | 3, 2 => 904963104
      | 2, 0 | 4, 0 => 11994247 | 2, 1 | 4, 1 => -34470016 | 2, 2 | 4, 2 => -155261691
      | 1, 0 | 5, 0 => -353408265 | 1, 1 | 5, 1 => -161558064 | _, _ => -155261691 := by
  dsimp only [c6ProdD3Term, c6ProdD3RepPair]; rw [← Nat.cast_prod]
  have hcard : Fintype.card (Multiplicative (ZMod 6) × DihedralGroup 3) = 36 := by
    rw [Fintype.card_prod, Fintype.card_multiplicative, ZMod.card, DihedralGroup.card]
  have hcls : Nat.card (ConjClasses.mk (Multiplicative.ofAdd k, d3RepFin j)).carrier =
      match j with | 0 => 1 | 1 => 2 | 2 => 3 := by
    rw [conjClasses_card_carrier_mk_prod, c6_card_carrier, one_mul, d3_card_carrier]
  have hfix : ∀ d ∈ ([1, 2, 3, 4, 6, 12] : List ℕ),
      forbProdFixedCount (Multiplicative (ZMod 6) × DihedralGroup 3) d
        (Multiplicative.ofAdd k, d3RepFin j) =
      (if d % 2 = 0 then 6 else if k.val % 2 = 0 then 2 else 0) * d3FixedExpected j d := by
    intro d hd; rw [forbProdFixedCount_prod, d3_forbProdFixedCount j hd]; congr 1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (c6_forbProdFixedCount_one_and_three k).1
    · exact c6_forbProdFixedCount_even 1 _
    · exact (c6_forbProdFixedCount_one_and_three k).2
    · exact c6_forbProdFixedCount_even 2 _
    · exact c6_forbProdFixedCount_even 3 _
    · exact c6_forbProdFixedCount_even 6 _
  have hf1 := hfix 1 (by simp); have hf2 := hfix 2 (by simp)
  have hf3 := hfix 3 (by simp); have hf4 := hfix 4 (by simp)
  have hf6 := hfix 6 (by simp); have hf12 := hfix 12 (by simp)
  have hord := c6ProdD3_orderOf_pair k j
  rw [hcard, hcls]
  have hk : ∀ z : ZMod 6, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by decide
  have hj : ∀ w : Fin 3, w = 0 ∨ w = 1 ∨ w = 2 := by decide
  rcases hk k with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hj j with rfl | rfl | rfl
  all_goals
    simp only [show (0 : ZMod 6).val = 0 from rfl, show (1 : ZMod 6).val = 1 from rfl,
      show (2 : ZMod 6).val = 2 from rfl, show (3 : ZMod 6).val = 3 from rfl,
      show (4 : ZMod 6).val = 4 from rfl, show (5 : ZMod 6).val = 5 from rfl,
      show (0 : Fin 3).val = 0 from rfl, show (1 : Fin 3).val = 1 from rfl,
      show (2 : Fin 3).val = 2 from rfl] at hf1 hf2 hf3 hf4 hf6 hf12 hord ⊢
    dsimp only [d3FixedExpected] at hf1 hf2 hf3 hf4 hf6 hf12 hord ⊢
    norm_num at hf1 hf2 hf3 hf4 hf6 hf12
    first
    | (rw [prod_divisors_two _ hord hf1 hf2, hord, Nat.lucas_one]; norm_num)
    | (rw [prod_divisors_four _ hord hf1 hf2 hf4, hord, Nat.lucas_two]; norm_num)
    | (rw [prod_divisors_six _ hord hf1 hf2 hf3 hf6, hord, lucas_three]; norm_num)
    | (rw [prod_divisors_twelve _ hord hf1 hf2 hf3 hf4 hf6 hf12 (by decide), hord, lucas_six];
        norm_num)

/-- Exact evaluation of the first moment for `C_6 × S_3` (GAP ID `(36, 12)`):
`momentSum (Multiplicative (ZMod 6) × DihedralGroup 3) 1 = -86815800`. -/
theorem momentSum_one_c6_prod_d3 :
    momentSum (Multiplicative (ZMod 6) × DihedralGroup 3) 1 = -86815800 := by
  classical
  rw [momentSum_one_eq_sum_conjClasses_rep _
    (fun c ↦ c6ProdD3RepPair (c6ProdD3ConjEquiv c)) c6ProdD3RepPair_mk,
    ← Equiv.sum_comp c6ProdD3ConjEquiv.symm]
  simp only [Equiv.apply_symm_apply]
  change ∑ p : ZMod 6 × Fin 3, c6ProdD3Term p.1 p.2 = -86815800
  rw [Fintype.sum_prod_type, show (Finset.univ : Finset (ZMod 6)) = {0, 1, 2, 3, 4, 5} from
    by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Fin.sum_univ_three, c6ProdD3_term_eval,
    show (1 : ZMod 6).val = 1 from rfl, show (2 : ZMod 6).val = 2 from rfl,
    show (3 : ZMod 6).val = 3 from rfl, show (4 : ZMod 6).val = 4 from rfl,
    show (5 : ZMod 6).val = 5 from rfl]
  norm_num

/-- `C_6 × S_3` (`Multiplicative (ZMod 6) × DihedralGroup 3`) satisfies `M_1(C_6 × S_3) < 0`. -/
theorem momentSum_one_c6_prod_d3_neg :
    momentSum (Multiplicative (ZMod 6) × DihedralGroup 3) 1 < 0 := by
  rw [momentSum_one_c6_prod_d3]; norm_num

end C6ProdD3Counterexample

end Papers.arxiv_2610_12912
