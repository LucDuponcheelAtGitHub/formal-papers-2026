module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Rascoussier, Romain Billot, Lina
   Fahed, Christine Solnon, "KAYROS: An Anytime and Exact Solver for the Time-Dependent Vehicle
   Routing Problem with Time Windows - Extended Version", arXiv:2609.29597,
   https://arxiv.org/abs/2609.29597. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Interval.Subdivision
public import Mathlib.Data.PFun
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.LeftRightLim

/-!
# Partial-Function Primitives, Piecewise-Linear Function Classes, and Breakpoint Chains

Core partial-function primitives, left-continuous piecewise-linear function classes, temporal map
subclasses, binary composition bracketings, and breakpoint-chain representations for Florian
Rascoussier, Romain Billot, Lina Fahed, and Christine Solnon, *KAYROS: An Anytime and Exact Solver
for the Time-Dependent Vehicle Routing Problem with Time Windows - Extended Version*
(`arXiv:2609.29597v3`).

## Main declarations

- **Partial real function primitives**:
  `emptyPFun`, `idOn`, `evalTotal`, `domLower`, `domUpper`, `rightLim`, `durationFun`.
- **Piecewise-linear function classes**:
  `IsLCPWL`, `IsNDLCF`, `IsNDCPWLF`, `isNDCPWLF_idOn_Icc`, `isLCPWL_durationFun`,
  `IsLCPWL.exists_subdivision_Ioc`.
- **Domain hypothesis and temporal map subclasses**:
  `MeetsDomainHyp`, `IsOuterTemporal`, `IsInnerTemporal`, `IsAnchoredTemporal`, `Bracketing`,
  `Bracketing.leaves`, `Bracketing.evalPFun`, `Bracketing.evalPFun_eq_foldl`.
- **Breakpoint chains and selected function**:
  `IsBreakpointChain`, `HasNoVerticalRun`, `linearInterp`, `ordinateInterp`, `selectedFun`,
  `RepresentsChain`, `evalTotal_selectedFun_at_first`, `evalTotal_selectedFun_head`,
  `evalTotal_selectedFun_between`, `rightLim_selectedFun_at_last`, `selectedFun_pair_id`.

## Source correspondence

- `main.tex` (`arXiv:2609.29597v3`):
  - `def:selected` (`subsec:taxonomy`): `IsBreakpointChain`, `HasNoVerticalRun`, `linearInterp`,
    `selectedFun`, `RepresentsChain`, `evalTotal_selectedFun_at_first`,
    `evalTotal_selectedFun_head`, `evalTotal_selectedFun_between`,
    `rightLim_selectedFun_at_last`.
  - `def:ndlcf`, `app:taxonomy-proofs`: `emptyPFun`, `idOn`, `evalTotal`, `domLower`, `domUpper`,
    `rightLim`, `durationFun`, `IsLCPWL`, `IsNDLCF`, `IsNDCPWLF`,
    `IsLCPWL.exists_subdivision_Ioc`.
  - `eq:H`, `prop:temporal`: `MeetsDomainHyp`, `IsOuterTemporal`, `IsInnerTemporal`,
    `IsAnchoredTemporal`, `Bracketing`, `Bracketing.leaves`, `Bracketing.evalPFun`,
    `Bracketing.evalPFun_eq_foldl`.
  - `algo:compose_NDLCF` (`subsec:composition`): `ordinateInterp`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set

namespace Papers.arxiv_2609_29597

/-! ### 1. Partial Real Function (`ℝ →. ℝ`) and Interval Primitives -/

/-- The empty partial real function $\bot$, undefined at every timestamp. -/
def emptyPFun : ℝ →. ℝ := fun _ ↦ Part.none
theorem emptyPFun_def : emptyPFun = fun _ ↦ Part.none := rfl
@[simp, grind =] theorem emptyPFun_apply (t : ℝ) : emptyPFun t = Part.none := rfl
theorem notMem_emptyPFun (t y : ℝ) : y ∉ emptyPFun t := by simp

/-- The domain of `emptyPFun` is the empty set. -/
@[simp, grind =] theorem dom_emptyPFun : emptyPFun.Dom = ∅ := by ext t; simp

/-- A partial real function equals `emptyPFun` if and only if its domain is empty. -/
@[simp]
theorem eq_emptyPFun_iff_dom_eq_empty {h : ℝ →. ℝ} : h = emptyPFun ↔ h.Dom = ∅ := by
  refine ⟨by rintro rfl; exact dom_emptyPFun, fun hdom ↦ ?_⟩
  ext t y
  have ht : t ∉ h.Dom := by simp [hdom]
  simp only [emptyPFun_apply, Part.notMem_none, iff_false]
  exact fun hy ↦ ht ((PFun.mem_dom h t).2 ⟨y, hy⟩)

/-- Composing `emptyPFun` on the left yields `emptyPFun`. -/
@[simp, grind =]
theorem emptyPFun_comp (g : ℝ →. ℝ) : emptyPFun.comp g = emptyPFun := by
  rw [eq_emptyPFun_iff_dom_eq_empty]; simp

/-- Composing `emptyPFun` on the right yields `emptyPFun`. -/
@[simp, grind =]
theorem comp_emptyPFun (f : ℝ →. ℝ) : f.comp emptyPFun = emptyPFun := by
  rw [eq_emptyPFun_iff_dom_eq_empty]; ext t; simp

private lemma dom_res_eq (f : ℝ → ℝ) (S : Set ℝ) : (PFun.res f S).Dom = S :=
  PFun.dom_restrict S.subset_univ

/-- The partial identity function $\mathrm{Id}_S$ restricted to a subset `S : Set ℝ`. -/
def idOn (S : Set ℝ) : ℝ →. ℝ := PFun.res id S
theorem idOn_def (S : Set ℝ) : idOn S = PFun.res id S := rfl
@[simp, grind =] theorem dom_idOn (S : Set ℝ) : (idOn S).Dom = S := dom_res_eq id S

@[simp, grind =] theorem mem_idOn {S : Set ℝ} {t y : ℝ} : y ∈ idOn S t ↔ t ∈ S ∧ y = t := by
  rw [idOn_def, PFun.mem_res, id_eq, eq_comm]

@[simp, grind =] theorem idOn_empty : idOn ∅ = emptyPFun := by
  rw [eq_emptyPFun_iff_dom_eq_empty, dom_idOn]

/-- Right-composing a partial function `f` with `idOn S` for `S ⊆ f.Dom` restricts `f` to `S`. -/
theorem comp_idOn_eq_restrict {f : ℝ →. ℝ} {S : Set ℝ} (hS : S ⊆ f.Dom) :
    f.comp (idOn S) = f.restrict hS := by
  ext t y
  change y ∈ (idOn S t).bind (fun x ↦ f x) ↔ y ∈ f.restrict hS t
  rw [Part.mem_bind_iff, PFun.mem_restrict]
  constructor
  · rintro ⟨x, hx, hy⟩
    obtain ⟨htS, rfl⟩ := mem_idOn.1 hx
    exact ⟨htS, hy⟩
  · rintro ⟨htS, hy⟩
    exact ⟨t, mem_idOn.2 ⟨htS, rfl⟩, hy⟩

/-- Totalized evaluation of a partial real function `h`, returning `h(t)` for `t ∈ h.Dom` and `0`
outside `h.Dom`. -/
noncomputable def evalTotal (h : ℝ →. ℝ) (t : ℝ) : ℝ := by
  classical exact if ht : t ∈ h.Dom then h.fn t ht else 0

theorem evalTotal_def (h : ℝ →. ℝ) (t : ℝ) :
    evalTotal h t =
      @dite ℝ (t ∈ h.Dom) (Classical.propDecidable _) (fun ht ↦ h.fn t ht) (fun _ ↦ 0) := rfl

/-- Inside `h.Dom`, `evalTotal h t` agrees with `h.fn t ht`. -/
theorem evalTotal_of_mem_dom {h : ℝ →. ℝ} {t : ℝ} (ht : t ∈ h.Dom) :
    evalTotal h t = h.fn t ht := by
  classical simp [evalTotal_def, ht]

/-- Outside `h.Dom`, `evalTotal h t` evaluates to `0`. -/
theorem evalTotal_of_notMem_dom {h : ℝ →. ℝ} {t : ℝ} (ht : t ∉ h.Dom) :
    evalTotal h t = 0 := by
  classical simp [evalTotal_def, ht]

/-- If `y ∈ h t`, then `evalTotal h t = y`. -/
theorem evalTotal_of_mem {h : ℝ →. ℝ} {t y : ℝ} (hy : y ∈ h t) : evalTotal h t = y := by
  have ht : t ∈ h.Dom := (PFun.mem_dom h t).2 ⟨y, hy⟩
  rw [evalTotal_of_mem_dom ht]
  exact Part.mem_unique (Part.get_mem ht) hy

/-- For `t ∈ h.Dom`, `evalTotal h t` is the defined value of `h t`. -/
theorem evalTotal_mem_of_mem_dom {h : ℝ →. ℝ} {t : ℝ} (ht : t ∈ h.Dom) :
    evalTotal h t ∈ h t := by
  rw [evalTotal_of_mem_dom ht]
  exact Part.get_mem ht

/-- Characterization of `y ∈ h t` in terms of domain membership and `evalTotal`. -/
theorem mem_iff_dom_and_evalTotal {h : ℝ →. ℝ} {t y : ℝ} :
    y ∈ h t ↔ t ∈ h.Dom ∧ evalTotal h t = y :=
  ⟨fun hy ↦ ⟨(PFun.mem_dom h t).2 ⟨y, hy⟩, evalTotal_of_mem hy⟩,
    fun ⟨ht, hy⟩ ↦ hy ▸ evalTotal_mem_of_mem_dom ht⟩

/-- Extensionality of partial real functions via their domains and `evalTotal` on the domain. -/
theorem ext_dom_evalTotal {h₁ h₂ : ℝ →. ℝ} :
    h₁ = h₂ ↔ h₁.Dom = h₂.Dom ∧ ∀ t ∈ h₁.Dom, evalTotal h₁ t = evalTotal h₂ t := by
  refine ⟨by rintro rfl; exact ⟨rfl, fun _ _ ↦ rfl⟩, fun ⟨hdom, heval⟩ ↦ ?_⟩
  ext t y
  rw [mem_iff_dom_and_evalTotal, mem_iff_dom_and_evalTotal]
  exact ⟨fun ⟨ht, hy⟩ ↦ ⟨hdom ▸ ht, (heval t ht).symm.trans hy⟩,
    fun ⟨ht, hy⟩ ↦ ⟨hdom.symm ▸ ht, (heval t (hdom.symm ▸ ht)).trans hy⟩⟩

@[simp, grind =]
theorem evalTotal_emptyPFun (t : ℝ) : evalTotal emptyPFun t = 0 :=
  evalTotal_of_notMem_dom (by simp)

/-- Evaluating `PFun.res f S` via `evalTotal` at `t ∈ S` returns `f t`. -/
theorem evalTotal_res {f : ℝ → ℝ} {S : Set ℝ} {t : ℝ} (ht : t ∈ S) :
    evalTotal (PFun.res f S) t = f t :=
  evalTotal_of_mem ((PFun.mem_res f S t (f t)).2 ⟨ht, rfl⟩)

/-- Evaluating `idOn S` via `evalTotal` at `t ∈ S` returns `t`. -/
theorem evalTotal_idOn {S : Set ℝ} {t : ℝ} (ht : t ∈ S) : evalTotal (idOn S) t = t :=
  evalTotal_res ht

/-- Domain of a partial-function composition `f.comp g` expressed via `evalTotal g`. -/
theorem dom_comp_eq (f g : ℝ →. ℝ) :
    (f.comp g).Dom = { t ∈ g.Dom | evalTotal g t ∈ f.Dom } := by
  ext t
  simp only [PFun.dom_comp, PFun.mem_preimage, mem_iff_dom_and_evalTotal, Set.mem_sep_iff]
  exact ⟨fun ⟨_, hyf, htg, hgy⟩ ↦ ⟨htg, hgy.symm ▸ hyf⟩,
    fun ⟨htg, hf⟩ ↦ ⟨evalTotal g t, hf, htg, rfl⟩⟩

/-- Pointwise evaluation of `f.comp g` on its domain via `evalTotal`. -/
theorem evalTotal_comp {f g : ℝ →. ℝ} {t : ℝ} (ht : t ∈ (f.comp g).Dom) :
    evalTotal (f.comp g) t = evalTotal f (evalTotal g t) := by
  rw [dom_comp_eq] at ht
  apply evalTotal_of_mem
  change evalTotal f (evalTotal g t) ∈ (g t).bind (fun x ↦ f x)
  rw [Part.mem_bind_iff]
  exact ⟨evalTotal g t, evalTotal_mem_of_mem_dom ht.1, evalTotal_mem_of_mem_dom ht.2⟩

/-- Lower endpoint $a_h = \inf \mathrm{dom}(h)$ of the domain of `h`. -/
noncomputable def domLower (h : ℝ →. ℝ) : ℝ := sInf h.Dom

theorem domLower_def (h : ℝ →. ℝ) : domLower h = sInf h.Dom := rfl

/-- Upper endpoint $u_h = \sup \mathrm{dom}(h)$ of the domain of `h`. -/
noncomputable def domUpper (h : ℝ →. ℝ) : ℝ := sSup h.Dom

theorem domUpper_def (h : ℝ →. ℝ) : domUpper h = sSup h.Dom := rfl

/-- Lower endpoint of a partial function with domain `Set.Icc a b` (`a ≤ b`). -/
theorem domLower_of_dom_eq_Icc {h : ℝ →. ℝ} {a b : ℝ} (hab : a ≤ b) (hdom : h.Dom = Set.Icc a b) :
    domLower h = a := by rw [domLower_def, hdom, csInf_Icc hab]

/-- Upper endpoint of a partial function with domain `Set.Icc a b` (`a ≤ b`). -/
theorem domUpper_of_dom_eq_Icc {h : ℝ →. ℝ} {a b : ℝ} (hab : a ≤ b) (hdom : h.Dom = Set.Icc a b) :
    domUpper h = b := by rw [domUpper_def, hdom, csSup_Icc hab]

@[simp, grind =]
theorem domLower_idOn_Icc {a b : ℝ} (hab : a ≤ b) : domLower (idOn (Set.Icc a b)) = a :=
  domLower_of_dom_eq_Icc hab (dom_idOn _)

@[simp, grind =]
theorem domUpper_idOn_Icc {a b : ℝ} (hab : a ≤ b) : domUpper (idOn (Set.Icc a b)) = b :=
  domUpper_of_dom_eq_Icc hab (dom_idOn _)

/-- Ordering `domLower h ≤ domUpper h` when `h.Dom = Set.Icc a b` with `a ≤ b`. -/
theorem domLower_le_domUpper {h : ℝ →. ℝ} {a b : ℝ} (hab : a ≤ b) (hdom : h.Dom = Set.Icc a b) :
    domLower h ≤ domUpper h := by
  rw [domLower_of_dom_eq_Icc hab hdom, domUpper_of_dom_eq_Icc hab hdom]; exact hab

/-- Membership `domLower h ∈ h.Dom` when `h.Dom = Set.Icc a b` with `a ≤ b`. -/
theorem domLower_mem_dom {h : ℝ →. ℝ} {a b : ℝ} (hab : a ≤ b) (hdom : h.Dom = Set.Icc a b) :
    domLower h ∈ h.Dom := by
  rw [domLower_of_dom_eq_Icc hab hdom, hdom]; exact Set.left_mem_Icc.2 hab

/-- Membership `domUpper h ∈ h.Dom` when `h.Dom = Set.Icc a b` with `a ≤ b`. -/
theorem domUpper_mem_dom {h : ℝ →. ℝ} {a b : ℝ} (hab : a ≤ b) (hdom : h.Dom = Set.Icc a b) :
    domUpper h ∈ h.Dom := by
  rw [domUpper_of_dom_eq_Icc hab hdom, hdom]; exact Set.right_mem_Icc.2 hab

/-- Right limit $h(t^+)$ of a partial real function `h` at `t`: equals the strict right limit of
`evalTotal h` along `nhdsWithin t (Set.Ioi t)` when `h.Dom.Nonempty`, `t < domUpper h`, and that
right limit exists, and falls back to `evalTotal h t` otherwise (so $h(u_h^+) = h(u_h)$). -/
noncomputable def rightLim (h : ℝ →. ℝ) (t : ℝ) : ℝ := by
  classical
  exact if h.Dom.Nonempty ∧ t < domUpper h then Function.rightLim (evalTotal h) t else evalTotal h t

theorem rightLim_def (h : ℝ →. ℝ) (t : ℝ) :
    rightLim h t =
      @ite ℝ (h.Dom.Nonempty ∧ t < domUpper h) (Classical.propDecidable _)
        (Function.rightLim (evalTotal h) t) (evalTotal h t) := by
  unfold rightLim; congr

/-- Uniqueness and characterization of `rightLim h t` from a strict right-hand limit on `ℝ` when
`h.Dom.Nonempty` and `t < domUpper h`. -/
theorem rightLim_eq_of_tendsto {h : ℝ →. ℝ} {t y : ℝ}
    (hne : h.Dom.Nonempty) (ht : t < domUpper h)
    (htend : Tendsto (evalTotal h) (nhdsWithin t (Set.Ioi t)) (nhds y)) :
    rightLim h t = y := by
  classical
  simp only [rightLim_def, hne, ht, and_self, ↓reduceIte]
  exact _root_.rightLim_eq_of_tendsto htend

@[simp, grind =]
theorem rightLim_domUpper (h : ℝ →. ℝ) : rightLim h (domUpper h) = evalTotal h (domUpper h) := by
  classical simp [rightLim_def]

@[simp, grind =]
theorem rightLim_emptyPFun (t : ℝ) : rightLim emptyPFun t = 0 := by
  classical simp [rightLim_def]

/-- The associated duration function $\Delta_h(t) = h(t) - t$ on `h.Dom`. -/
noncomputable def durationFun (h : ℝ →. ℝ) : ℝ →. ℝ :=
  PFun.res (fun t ↦ evalTotal h t - t) h.Dom

theorem durationFun_def (h : ℝ →. ℝ) :
    durationFun h = PFun.res (fun t ↦ evalTotal h t - t) h.Dom := rfl

@[simp, grind =]
theorem dom_durationFun (h : ℝ →. ℝ) : (durationFun h).Dom = h.Dom := dom_res_eq _ _

/-- Pointwise evaluation of `durationFun h` on `h.Dom`. -/
theorem evalTotal_durationFun {h : ℝ →. ℝ} {t : ℝ} (ht : t ∈ h.Dom) :
    evalTotal (durationFun h) t = evalTotal h t - t := evalTotal_res ht

@[simp, grind =]
theorem durationFun_emptyPFun : durationFun emptyPFun = emptyPFun := by
  rw [eq_emptyPFun_iff_dom_eq_empty, dom_durationFun, dom_emptyPFun]

/-! ### 2. Left-Continuous Piecewise-Linear Function Classes -/

/-- Class $\mathcal{F}$ of left-continuous piecewise-linear partial functions on compact real
intervals, with `emptyPFun` ($\bot$) adjoined. -/
def IsLCPWL (h : ℝ →. ℝ) : Prop :=
  h.Dom = ∅ ∨ ∃ a u : ℝ, a ≤ u ∧ h.Dom = Set.Icc a u ∧
    (∀ t ∈ Set.Ioc a u, ContinuousWithinAt (evalTotal h) (Set.Iio t) t) ∧
    ∃ (m : ℕ) (s : Fin (m + 1) → ℝ), Order.IsStrictIntervalSubdivision s a u ∧
      ∀ k : Fin m, ∃ c d : ℝ, ∀ t ∈ Set.Ioo (s k.castSucc) (s k.succ),
        evalTotal h t = c * t + d

theorem isLCPWL_def (h : ℝ →. ℝ) :
    IsLCPWL h = (h.Dom = ∅ ∨ ∃ a u : ℝ, a ≤ u ∧ h.Dom = Set.Icc a u ∧
      (∀ t ∈ Set.Ioc a u, ContinuousWithinAt (evalTotal h) (Set.Iio t) t) ∧
      ∃ (m : ℕ) (s : Fin (m + 1) → ℝ), Order.IsStrictIntervalSubdivision s a u ∧
        ∀ k : Fin m, ∃ c d : ℝ, ∀ t ∈ Set.Ioo (s k.castSucc) (s k.succ),
          evalTotal h t = c * t + d) := rfl

@[grind =]
theorem isLCPWL_iff {h : ℝ →. ℝ} :
    IsLCPWL h ↔ (h.Dom = ∅ ∨ ∃ a u : ℝ, a ≤ u ∧ h.Dom = Set.Icc a u ∧
      (∀ t ∈ Set.Ioc a u, ContinuousWithinAt (evalTotal h) (Set.Iio t) t) ∧
      ∃ (m : ℕ) (s : Fin (m + 1) → ℝ), Order.IsStrictIntervalSubdivision s a u ∧
        ∀ k : Fin m, ∃ c d : ℝ, ∀ t ∈ Set.Ioo (s k.castSucc) (s k.succ),
          evalTotal h t = c * t + d) := Iff.rfl

/-- Class $\mathcal{F}_{\mathrm{ND}}$ of non-decreasing left-continuous piecewise-linear partial
functions (NDLCFs) on compact real intervals, with `emptyPFun` adjoined. -/
def IsNDLCF (h : ℝ →. ℝ) : Prop := IsLCPWL h ∧ MonotoneOn (evalTotal h) h.Dom
theorem isNDLCF_def (h : ℝ →. ℝ) : IsNDLCF h = (IsLCPWL h ∧ MonotoneOn (evalTotal h) h.Dom) := rfl
@[grind =] theorem isNDLCF_iff {h : ℝ →. ℝ} :
    IsNDLCF h ↔ IsLCPWL h ∧ MonotoneOn (evalTotal h) h.Dom := Iff.rfl

/-- Class $\mathcal{F}_{\mathrm{ND}}^{\mathrm{c}}$ of non-decreasing continuous piecewise-linear
partial functions (NDCPWLFs) on compact real intervals, with `emptyPFun` adjoined. -/
def IsNDCPWLF (h : ℝ →. ℝ) : Prop := IsNDLCF h ∧ ContinuousOn (evalTotal h) h.Dom
theorem isNDCPWLF_def (h : ℝ →. ℝ) :
    IsNDCPWLF h = (IsNDLCF h ∧ ContinuousOn (evalTotal h) h.Dom) := rfl
@[grind =] theorem isNDCPWLF_iff {h : ℝ →. ℝ} :
    IsNDCPWLF h ↔ IsNDLCF h ∧ ContinuousOn (evalTotal h) h.Dom := Iff.rfl

/-- Every NDLCF belongs to `IsLCPWL`. -/
theorem IsNDLCF.isLCPWL {h : ℝ →. ℝ} (hh : IsNDLCF h) : IsLCPWL h := hh.1
/-- Every NDLCF is monotone on its domain. -/
theorem IsNDLCF.monotoneOn {h : ℝ →. ℝ} (hh : IsNDLCF h) : MonotoneOn (evalTotal h) h.Dom := hh.2
/-- Every NDCPWLF belongs to `IsNDLCF`. -/
theorem IsNDCPWLF.isNDLCF {h : ℝ →. ℝ} (hh : IsNDCPWLF h) : IsNDLCF h := hh.1
/-- Every NDCPWLF is continuous on its domain. -/
theorem IsNDCPWLF.continuousOn {h : ℝ →. ℝ} (hh : IsNDCPWLF h) :
    ContinuousOn (evalTotal h) h.Dom := hh.2

@[simp, grind .] theorem isLCPWL_emptyPFun : IsLCPWL emptyPFun := Or.inl dom_emptyPFun
@[simp, grind .] theorem isNDLCF_emptyPFun : IsNDLCF emptyPFun :=
  ⟨isLCPWL_emptyPFun, by simp [MonotoneOn]⟩
@[simp, grind .] theorem isNDCPWLF_emptyPFun : IsNDCPWLF emptyPFun := ⟨isNDLCF_emptyPFun, by simp⟩

/-- Any non-empty `IsLCPWL` function has domain `[domLower h, domUpper h]` with
`domLower h ≤ domUpper h`. -/
theorem IsLCPWL.dom_eq_Icc_of_nonempty {h : ℝ →. ℝ} (hh : IsLCPWL h) (hne : h.Dom.Nonempty) :
    h.Dom = Set.Icc (domLower h) (domUpper h) ∧ domLower h ≤ domUpper h := by
  rcases hh with hdom | ⟨a, u, hau, hdom, _, _⟩
  · exact False.elim (hne.ne_empty hdom)
  · rw [domLower_of_dom_eq_Icc hau hdom, domUpper_of_dom_eq_Icc hau hdom]
    exact ⟨hdom, hau⟩

/-- The partial identity `idOn (Set.Icc a u)` belongs to `IsNDCPWLF` for all `a u : ℝ` (including
when `u < a`, where `Set.Icc a u = ∅`). -/
theorem isNDCPWLF_idOn_Icc (a u : ℝ) : IsNDCPWLF (idOn (Set.Icc a u)) := by
  rcases lt_or_ge u a with hlt | hau
  · rw [Set.Icc_eq_empty_of_lt hlt, idOn_empty]
    exact isNDCPWLF_emptyPFun
  · have hcontOn : ContinuousOn (evalTotal (idOn (Set.Icc a u))) (Set.Icc a u) :=
      continuousOn_id.congr fun t ht ↦ evalTotal_idOn ht
    have hmonoOn : MonotoneOn (evalTotal (idOn (Set.Icc a u))) (Set.Icc a u) :=
      fun _ hx _ hy hxy ↦ by rw [evalTotal_idOn hx, evalTotal_idOn hy]; exact hxy
    have hleft : ∀ t ∈ Set.Ioc a u,
        ContinuousWithinAt (evalTotal (idOn (Set.Icc a u))) (Set.Iio t) t := by
      intro t ht
      have heq : evalTotal (idOn (Set.Icc a u)) =ᶠ[nhdsWithin t (Set.Iio t)] id := by
        filter_upwards [Ioo_mem_nhdsLT ht.1] with x hx
        exact evalTotal_idOn ⟨hx.1.le, hx.2.le.trans ht.2⟩
      exact continuousWithinAt_id.congr_of_eventuallyEq heq (evalTotal_idOn ⟨ht.1.le, ht.2⟩)
    refine ⟨⟨Or.inr ⟨a, u, hau, dom_idOn _, hleft, ?_⟩, ?_⟩, ?_⟩
    · rcases eq_or_lt_of_le hau with rfl | hlt
      · exact ⟨0, fun _ ↦ a, Order.isStrictIntervalSubdivision_iff.2
          ⟨fun i j hij ↦ by rw [Fin.lt_def] at hij; omega, rfl, rfl⟩, fun k ↦ k.elim0⟩
      · refine ⟨1, fun i ↦ if i = 0 then a else u,
          Order.isStrictIntervalSubdivision_two_iff.2 hlt, fun k ↦ ⟨1, 0, fun t ht ↦ ?_⟩⟩
        have hk : k = 0 := Subsingleton.elim k 0
        subst hk
        have ht' : t ∈ Set.Ioo a u := by simpa using ht
        rw [evalTotal_idOn (Set.Ioo_subset_Icc_self ht')]; ring
    · simpa [dom_idOn] using hmonoOn
    · simpa [dom_idOn] using hcontOn

/-- Subtracting the identity preserves `IsLCPWL`: if `IsLCPWL h`, then `IsLCPWL (durationFun h)`.
-/
theorem isLCPWL_durationFun {h : ℝ →. ℝ} (hh : IsLCPWL h) : IsLCPWL (durationFun h) := by
  rcases hh with hdom | ⟨a, u, hau, hdom, hleft, m, s, hs, hpieces⟩
  · exact Or.inl (by simp [hdom])
  · refine Or.inr ⟨a, u, hau, by simp [hdom], ?_, m, s, hs, fun k ↦ ?_⟩
    · intro t ht
      have ht_dom : t ∈ h.Dom := hdom ▸ Set.Ioc_subset_Icc_self ht
      have heq : evalTotal (durationFun h) =ᶠ[nhdsWithin t (Set.Iio t)]
          fun x ↦ evalTotal h x - x := by
        filter_upwards [Ioo_mem_nhdsLT ht.1] with x hx
        exact evalTotal_durationFun (hdom ▸ ⟨hx.1.le, hx.2.le.trans ht.2⟩)
      exact ((hleft t ht).sub continuousWithinAt_id).congr_of_eventuallyEq heq
        (evalTotal_durationFun ht_dom)
    · obtain ⟨c, d, hcd⟩ := hpieces k
      refine ⟨c - 1, d, fun t ht ↦ ?_⟩
      have ht_dom : t ∈ h.Dom := hdom ▸
        ⟨(hs.isIntervalSubdivision.mem_Icc k.castSucc).1.trans ht.1.le,
          ht.2.le.trans (hs.isIntervalSubdivision.mem_Icc k.succ).2⟩
      rw [evalTotal_durationFun ht_dom, hcd t ht]; ring

/-- On an open interval `(x₀, x₁)` where `evalTotal h` is affine (`c * t + d`), left-continuity at
`x₁` extends the affine formula to `(x₀, x₁]` and yields the right-hand limit `c * x₀ + d` at `x₀`.
-/
theorem evalTotal_eq_on_Ioc_and_tendsto_right_of_Ioo {h : ℝ →. ℝ} {x₀ x₁ c d : ℝ}
    (hlt : x₀ < x₁) (hleft : ContinuousWithinAt (evalTotal h) (Set.Iio x₁) x₁)
    (hIoo : ∀ t ∈ Set.Ioo x₀ x₁, evalTotal h t = c * t + d) :
    (∀ t ∈ Set.Ioc x₀ x₁, evalTotal h t = c * t + d) ∧
      Tendsto (evalTotal h) (nhdsWithin x₀ (Set.Ioi x₀)) (nhds (c * x₀ + d)) := by
  have haff_cont : Continuous fun t : ℝ ↦ c * t + d :=
    (continuous_const.mul continuous_id).add continuous_const
  have hx₁_val : evalTotal h x₁ = c * x₁ + d := by
    have heq_left : evalTotal h =ᶠ[nhdsWithin x₁ (Set.Iio x₁)] fun t ↦ c * t + d := by
      filter_upwards [Ioo_mem_nhdsLT hlt] with t ht using hIoo t ht
    have htend_aff : Tendsto (evalTotal h) (nhdsWithin x₁ (Set.Iio x₁)) (nhds (c * x₁ + d)) :=
      (haff_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' heq_left.symm
    exact tendsto_nhds_unique hleft.tendsto htend_aff
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · rcases eq_or_lt_of_le ht.2 with rfl | htx₁
    · exact hx₁_val
    · exact hIoo t ⟨ht.1, htx₁⟩
  · have heq_right : (fun t ↦ c * t + d) =ᶠ[nhdsWithin x₀ (Set.Ioi x₀)] evalTotal h := by
      filter_upwards [Ioo_mem_nhdsGT hlt] with t ht using (hIoo t ht).symm
    exact (haff_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' heq_right

/-- Every non-empty `IsLCPWL` function admits a strict subdivision of `[domLower h, domUpper h]` on
whose half-open cells `(s k.castSucc, s k.succ]` it is affine with matching right limits at each
left cell endpoint. -/
theorem IsLCPWL.exists_subdivision_Ioc {h : ℝ →. ℝ} (hh : IsLCPWL h) (hne : h.Dom.Nonempty) :
    ∃ (m : ℕ) (s : Fin (m + 1) → ℝ),
      Order.IsStrictIntervalSubdivision s (domLower h) (domUpper h) ∧
      ∀ k : Fin m, ∃ c d : ℝ,
        (∀ t ∈ Set.Ioc (s k.castSucc) (s k.succ), evalTotal h t = c * t + d) ∧
        Tendsto (evalTotal h) (nhdsWithin (s k.castSucc) (Set.Ioi (s k.castSucc)))
          (nhds (c * s k.castSucc + d)) ∧
        rightLim h (s k.castSucc) = c * s k.castSucc + d := by
  rcases hh with hdom | ⟨a, u, hau, hdom, hleft, m, s, hs, hpieces⟩
  · exact False.elim (hne.ne_empty hdom)
  · have ha : domLower h = a := domLower_of_dom_eq_Icc hau hdom
    have hu : domUpper h = u := domUpper_of_dom_eq_Icc hau hdom
    refine ⟨m, s, ha ▸ hu ▸ hs, fun k ↦ ?_⟩
    obtain ⟨c, d, hcd⟩ := hpieces k
    have hlt : s k.castSucc < s k.succ := hs.apply_castSucc_lt_succ k
    have hlo_mem := hs.isIntervalSubdivision.mem_Icc k.castSucc
    have hhi_mem := hs.isIntervalSubdivision.mem_Icc k.succ
    obtain ⟨hIoc, htend⟩ :=
      evalTotal_eq_on_Ioc_and_tendsto_right_of_Ioo hlt
        (hleft _ ⟨hlo_mem.1.trans_lt hlt, hhi_mem.2⟩) hcd
    exact ⟨c, d, hIoc, htend, rightLim_eq_of_tendsto hne (hu ▸ hlt.trans_le hhi_mem.2) htend⟩

/-! ### 3. Domain Hypothesis `(H)` and Temporal Map Subclasses -/

/-- Domain hypothesis `(H)`: when both `f` and `g` have non-empty domains, $a_f \le g(a_g)$. -/
def MeetsDomainHyp (f g : ℝ →. ℝ) : Prop :=
  f.Dom.Nonempty → g.Dom.Nonempty → domLower f ≤ evalTotal g (domLower g)
theorem meetsDomainHyp_def (f g : ℝ →. ℝ) :
    MeetsDomainHyp f g =
      (f.Dom.Nonempty → g.Dom.Nonempty → domLower f ≤ evalTotal g (domLower g)) := rfl
@[grind =] theorem meetsDomainHyp_iff {f g : ℝ →. ℝ} :
    MeetsDomainHyp f g ↔
      (f.Dom.Nonempty → g.Dom.Nonempty → domLower f ≤ evalTotal g (domLower g)) := Iff.rfl
@[simp, grind .] theorem meetsDomainHyp_emptyPFun_left (g : ℝ →. ℝ) : MeetsDomainHyp emptyPFun g :=
  fun hf ↦ by simp at hf
@[simp, grind .] theorem meetsDomainHyp_emptyPFun_right (f : ℝ →. ℝ) : MeetsDomainHyp f emptyPFun :=
  fun _ hg ↦ by simp at hg

/-- Outer temporal map subclass $\mathcal{F}^{\mathrm{out}}_a$ at anchor `a : ℝ`: NDLCFs with
$a_f \le a$ when non-empty and $f(t) \ge t$ throughout `f.Dom`. -/
def IsOuterTemporal (a : ℝ) (f : ℝ →. ℝ) : Prop :=
  IsNDLCF f ∧ (f.Dom.Nonempty → domLower f ≤ a) ∧ ∀ t ∈ f.Dom, t ≤ evalTotal f t
theorem isOuterTemporal_def (a : ℝ) (f : ℝ →. ℝ) :
    IsOuterTemporal a f =
      (IsNDLCF f ∧ (f.Dom.Nonempty → domLower f ≤ a) ∧ ∀ t ∈ f.Dom, t ≤ evalTotal f t) := rfl
@[grind =] theorem isOuterTemporal_iff {a : ℝ} {f : ℝ →. ℝ} :
    IsOuterTemporal a f ↔
      IsNDLCF f ∧ (f.Dom.Nonempty → domLower f ≤ a) ∧ ∀ t ∈ f.Dom, t ≤ evalTotal f t := Iff.rfl

/-- Inner temporal map subclass $\mathcal{F}^{\mathrm{in}}_a$ at anchor `a : ℝ`: NDLCFs with
$a \le a_g$ when non-empty and $g(t) \ge t$ throughout `g.Dom`. -/
def IsInnerTemporal (a : ℝ) (g : ℝ →. ℝ) : Prop :=
  IsNDLCF g ∧ (g.Dom.Nonempty → a ≤ domLower g) ∧ ∀ t ∈ g.Dom, t ≤ evalTotal g t
theorem isInnerTemporal_def (a : ℝ) (g : ℝ →. ℝ) :
    IsInnerTemporal a g =
      (IsNDLCF g ∧ (g.Dom.Nonempty → a ≤ domLower g) ∧ ∀ t ∈ g.Dom, t ≤ evalTotal g t) := rfl
@[grind =] theorem isInnerTemporal_iff {a : ℝ} {g : ℝ →. ℝ} :
    IsInnerTemporal a g ↔
      IsNDLCF g ∧ (g.Dom.Nonempty → a ≤ domLower g) ∧ ∀ t ∈ g.Dom, t ≤ evalTotal g t := Iff.rfl

/-- Anchored temporal map subclass $\mathcal{F}^{\mathrm{anc}}_a =
\mathcal{F}^{\mathrm{out}}_a \cap \mathcal{F}^{\mathrm{in}}_a$ at anchor `a : ℝ`. -/
def IsAnchoredTemporal (a : ℝ) (f : ℝ →. ℝ) : Prop := IsOuterTemporal a f ∧ IsInnerTemporal a f
theorem isAnchoredTemporal_def (a : ℝ) (f : ℝ →. ℝ) :
    IsAnchoredTemporal a f = (IsOuterTemporal a f ∧ IsInnerTemporal a f) := rfl
@[grind =] theorem isAnchoredTemporal_iff {a : ℝ} {f : ℝ →. ℝ} :
    IsAnchoredTemporal a f ↔ IsOuterTemporal a f ∧ IsInnerTemporal a f := Iff.rfl

@[simp, grind .] theorem isOuterTemporal_emptyPFun (a : ℝ) : IsOuterTemporal a emptyPFun :=
  ⟨isNDLCF_emptyPFun, fun h ↦ by simp at h, fun _ ht ↦ by simp at ht⟩
@[simp, grind .] theorem isInnerTemporal_emptyPFun (a : ℝ) : IsInnerTemporal a emptyPFun :=
  ⟨isNDLCF_emptyPFun, fun h ↦ by simp at h, fun _ ht ↦ by simp at ht⟩
@[simp, grind .] theorem isAnchoredTemporal_emptyPFun (a : ℝ) : IsAnchoredTemporal a emptyPFun :=
  ⟨isOuterTemporal_emptyPFun a, isInnerTemporal_emptyPFun a⟩

/-- Every non-empty anchored temporal map at `a` has lower domain endpoint `domLower f = a`. -/
theorem IsAnchoredTemporal.domLower_eq {a : ℝ} {f : ℝ →. ℝ}
    (hf : IsAnchoredTemporal a f) (hne : f.Dom.Nonempty) : domLower f = a :=
  le_antisymm (hf.1.2.1 hne) (hf.2.2.1 hne)

/-- Binary composition tree (bracketing) over operands in `α`, where `node outer inner` represents
composing `outer` onto `inner`. -/
inductive Bracketing (α : Type*) where
  /-- Single leaf operand. -/
  | leaf (val : α)
  /-- Binary composition node applying `outer` after `inner`. -/
  | node (outer inner : Bracketing α)
  deriving DecidableEq

/-- Inner-to-outer list of leaf operands of a bracketing, so `[f₁, f₂, ..., fₖ]` corresponds to the
composition $f_k \circ \dots \circ f_1$. -/
def Bracketing.leaves {α : Type*} : Bracketing α → List α
  | .leaf x => [x]
  | .node o i => i.leaves ++ o.leaves

@[simp, grind =] theorem Bracketing.leaves_leaf {α : Type*} (x : α) :
    (Bracketing.leaf x).leaves = [x] := rfl
@[simp, grind =] theorem Bracketing.leaves_node {α : Type*} (o i : Bracketing α) :
    (Bracketing.node o i).leaves = i.leaves ++ o.leaves := rfl
@[simp] theorem Bracketing.leaves_ne_nil {α : Type*} (b : Bracketing α) : b.leaves ≠ [] := by
  induction b with | leaf _ => simp | node _ _ ih_o _ => simp [ih_o]

/-- Pointwise partial-function evaluation of a bracketing of `ℝ →. ℝ` operands. -/
def Bracketing.evalPFun : Bracketing (ℝ →. ℝ) → (ℝ →. ℝ)
  | .leaf f => f
  | .node o i => o.evalPFun.comp i.evalPFun

@[simp, grind =] theorem Bracketing.evalPFun_leaf (f : ℝ →. ℝ) :
    (Bracketing.leaf f).evalPFun = f := rfl
@[simp, grind =] theorem Bracketing.evalPFun_node (o i : Bracketing (ℝ →. ℝ)) :
    (Bracketing.node o i).evalPFun = o.evalPFun.comp i.evalPFun := rfl

private lemma foldl_comp_pFun_init (fs : List (ℝ →. ℝ)) (init : ℝ →. ℝ) :
    fs.foldl (fun acc f ↦ f.comp acc) init =
      (fs.foldl (fun acc f ↦ f.comp acc) (PFun.id ℝ)).comp init := by
  induction fs generalizing init with
  | nil => exact (PFun.id_comp init).symm
  | cons f rest ih =>
    simp only [List.foldl_cons, PFun.comp_id]
    rw [ih (f.comp init), ih f, PFun.comp_assoc]

/-- Evaluating any bracketing of partial real functions equals the left fold of composition along
its inner-to-outer `leaves` list. -/
theorem Bracketing.evalPFun_eq_foldl (b : Bracketing (ℝ →. ℝ)) :
    b.evalPFun = b.leaves.foldl (fun acc f ↦ f.comp acc) (PFun.id ℝ) := by
  induction b with
  | leaf _ => simp
  | node o i ih_o ih_i =>
    rw [Bracketing.evalPFun_node, Bracketing.leaves_node, List.foldl_append, ← ih_i,
      foldl_comp_pFun_init, ← ih_o]

/-- Any two bracketings with the same inner-to-outer `leaves` list evaluate to the same partial
function. -/
theorem Bracketing.evalPFun_eq_of_leaves_eq {b₁ b₂ : Bracketing (ℝ →. ℝ)}
    (h : b₁.leaves = b₂.leaves) : b₁.evalPFun = b₂.evalPFun := by
  rw [b₁.evalPFun_eq_foldl, b₂.evalPFun_eq_foldl, h]

/-! ### 4. Breakpoint Chains and the Selected Function -/

/-- Breakpoint chain predicate: a finite sequence of points in `ℝ × ℝ` that is non-decreasing in
both coordinates with no two consecutive points equal. -/
def IsBreakpointChain (β : List (ℝ × ℝ)) : Prop :=
  β.IsChain fun p q ↦ p.1 ≤ q.1 ∧ p.2 ≤ q.2 ∧ p ≠ q
theorem isBreakpointChain_def (β : List (ℝ × ℝ)) :
    IsBreakpointChain β = β.IsChain fun p q ↦ p.1 ≤ q.1 ∧ p.2 ≤ q.2 ∧ p ≠ q := rfl
@[grind =] theorem isBreakpointChain_iff {β : List (ℝ × ℝ)} :
    IsBreakpointChain β ↔ β.IsChain fun p q ↦ p.1 ≤ q.1 ∧ p.2 ≤ q.2 ∧ p ≠ q := Iff.rfl
@[simp, grind .] theorem isBreakpointChain_nil : IsBreakpointChain [] := List.isChain_nil
@[simp, grind .] theorem isBreakpointChain_singleton (p : ℝ × ℝ) : IsBreakpointChain [p] :=
  List.isChain_singleton p

/-- Predicate asserting that a breakpoint list carries strictly increasing abscissae (no vertical
runs). -/
def HasNoVerticalRun (β : List (ℝ × ℝ)) : Prop := β.Pairwise fun p q ↦ p.1 < q.1
theorem hasNoVerticalRun_def (β : List (ℝ × ℝ)) :
    HasNoVerticalRun β = β.Pairwise fun p q ↦ p.1 < q.1 := rfl
@[grind =] theorem hasNoVerticalRun_iff {β : List (ℝ × ℝ)} :
    HasNoVerticalRun β ↔ β.Pairwise fun p q ↦ p.1 < q.1 := Iff.rfl
@[simp, grind .] theorem hasNoVerticalRun_nil : HasNoVerticalRun [] := List.Pairwise.nil
@[simp, grind .] theorem hasNoVerticalRun_singleton (p : ℝ × ℝ) : HasNoVerticalRun [p] :=
  List.pairwise_singleton _ p

/-- Linear interpolation in the abscissa parameter `t` between points `p` and `q`. -/
noncomputable def linearInterp (p q : ℝ × ℝ) (t : ℝ) : ℝ :=
  p.2 + (t - p.1) / (q.1 - p.1) * (q.2 - p.2)
theorem linearInterp_def (p q : ℝ × ℝ) (t : ℝ) :
    linearInterp p q t = p.2 + (t - p.1) / (q.1 - p.1) * (q.2 - p.2) := rfl
@[simp, grind =] theorem linearInterp_self_left (p q : ℝ × ℝ) : linearInterp p q p.1 = p.2 := by
  simp [linearInterp]

/-- At `q.1`, `linearInterp p q q.1 = q.2` whenever `p.1 ≠ q.1`. -/
theorem linearInterp_self_right {p q : ℝ × ℝ} (hne : p.1 ≠ q.1) : linearInterp p q q.1 = q.2 := by
  rw [linearInterp_def, div_self (sub_ne_zero.2 hne.symm), one_mul, add_sub_cancel]

/-- Linear interpolation in the ordinate parameter `ev` between points `p` and `q`, returning `p.1`
when `p.1 = q.1` without division by zero on vertical runs. -/
noncomputable def ordinateInterp (p q : ℝ × ℝ) (ev : ℝ) : ℝ :=
  p.1 + (ev - p.2) / (q.2 - p.2) * (q.1 - p.1)
theorem ordinateInterp_def (p q : ℝ × ℝ) (ev : ℝ) :
    ordinateInterp p q ev = p.1 + (ev - p.2) / (q.2 - p.2) * (q.1 - p.1) := rfl
@[simp, grind =] theorem ordinateInterp_self_left (p q : ℝ × ℝ) :
    ordinateInterp p q p.2 = p.1 := by simp [ordinateInterp]

/-- On a vertical run (`p.1 = q.1`), `ordinateInterp p q ev` returns the jump abscissa `p.1`. -/
theorem ordinateInterp_of_fst_eq {p q : ℝ × ℝ} (hfst : p.1 = q.1) (ev : ℝ) :
    ordinateInterp p q ev = p.1 := by simp [ordinateInterp, hfst]

/-- Selected partial function $\mathsf{s}(\beta)$ of a breakpoint list `β`: maps `[]` to
`emptyPFun`, and for `β ≠ []` has domain `[(β.head _).1, (β.getLast _).1]`, taking the minimum
ordinate carried at `t` when `t` is a chain abscissa and linearly interpolating between the last
point left of `t` and the first point right of `t` otherwise. -/
noncomputable def selectedFun (β : List (ℝ × ℝ)) : ℝ →. ℝ := by
  classical
  exact if hβ : β = [] then emptyPFun else
    PFun.res
      (fun t ↦
        if hex : ∃ p ∈ β, p.1 = t then
          let S := ((β.filter fun p ↦ decide (p.1 = t)).map Prod.snd).toFinset
          have hS : S.Nonempty := by
            obtain ⟨p, hp, rfl⟩ := hex
            exact ⟨p.2, List.mem_toFinset.2 (List.mem_map.2 ⟨p, by simp [hp], rfl⟩)⟩
          S.min' hS
        else
          let L := β.filter fun p ↦ decide (p.1 < t)
          let R := β.filter fun p ↦ decide (t < p.1)
          if hLR : L ≠ [] ∧ R ≠ [] then
            linearInterp (L.getLast hLR.1) (R.head hLR.2) t
          else 0)
      (Set.Icc (β.head hβ).1 (β.getLast hβ).1)

@[simp, grind =]
theorem selectedFun_nil : selectedFun [] = emptyPFun := by simp [selectedFun]

/-- Domain of `selectedFun β` for a non-empty list `β`. -/
theorem dom_selectedFun_of_ne_nil {β : List (ℝ × ℝ)} (hβ : β ≠ []) :
    (selectedFun β).Dom = Set.Icc (β.head hβ).1 (β.getLast hβ).1 := by
  classical
  simp only [selectedFun, hβ, ↓reduceDIte]
  exact dom_res_eq _ _

/-- Predicate asserting that `β` is a valid breakpoint chain selecting the partial function `f`. -/
def RepresentsChain (β : List (ℝ × ℝ)) (f : ℝ →. ℝ) : Prop :=
  IsBreakpointChain β ∧ selectedFun β = f

theorem representsChain_def (β : List (ℝ × ℝ)) (f : ℝ →. ℝ) :
    RepresentsChain β f = (IsBreakpointChain β ∧ selectedFun β = f) := rfl

@[grind =]
theorem representsChain_iff {β : List (ℝ × ℝ)} {f : ℝ →. ℝ} :
    RepresentsChain β f ↔ IsBreakpointChain β ∧ selectedFun β = f := Iff.rfl

@[simp, grind =]
theorem representsChain_nil_iff {f : ℝ →. ℝ} : RepresentsChain [] f ↔ f = emptyPFun := by
  simp [RepresentsChain, eq_comm]

/-- Every breakpoint chain is pairwise non-decreasing in both coordinates with distinct entries. -/
theorem IsBreakpointChain.pairwise {β : List (ℝ × ℝ)} (hβ : IsBreakpointChain β) :
    β.Pairwise fun p q ↦ p.1 ≤ q.1 ∧ p.2 ≤ q.2 ∧ p ≠ q := by
  have : IsTrans (ℝ × ℝ) fun p q ↦ p.1 ≤ q.1 ∧ p.2 ≤ q.2 ∧ p ≠ q :=
    ⟨fun p q r hpq hqr ↦
      ⟨hpq.1.trans hqr.1, hpq.2.1.trans hqr.2.1, fun hpr ↦ by
        subst hpr
        exact hpq.2.2 (Prod.ext (le_antisymm hpq.1 hqr.1) (le_antisymm hpq.2.1 hqr.2.1))⟩⟩
  exact List.isChain_iff_pairwise.1 hβ

/-- Every breakpoint chain is pairwise non-decreasing in both coordinates. -/
theorem IsBreakpointChain.pairwise_le {β : List (ℝ × ℝ)} (hβ : IsBreakpointChain β) :
    β.Pairwise fun p q ↦ p.1 ≤ q.1 ∧ p.2 ≤ q.2 :=
  hβ.pairwise.imp fun h ↦ ⟨h.1, h.2.1⟩

/-- Consecutive points in a breakpoint chain sharing an abscissa have strictly increasing
ordinates. -/
theorem IsBreakpointChain.snd_lt_of_fst_eq {β β₁ β₂ : List (ℝ × ℝ)} {p q : ℝ × ℝ}
    (hβ : IsBreakpointChain β) (hsplit : β = β₁ ++ p :: q :: β₂) (hfst : p.1 = q.1) :
    p.2 < q.2 := by
  rw [isBreakpointChain_def, hsplit, List.isChain_append_cons_cons] at hβ
  exact lt_of_le_of_ne hβ.2.1.2.1 fun hsnd ↦ hβ.2.1.2.2 (Prod.ext hfst hsnd)

/-- Every point `p` of a breakpoint chain `β` has abscissa inside
`[(β.head hne).1, (β.getLast hne).1]`. -/
theorem IsBreakpointChain.fst_mem_Icc {β : List (ℝ × ℝ)} (hβ : IsBreakpointChain β)
    (hne : β ≠ []) {p : ℝ × ℝ} (hp : p ∈ β) :
    p.1 ∈ Set.Icc (β.head hne).1 (β.getLast hne).1 := by
  have hpw := hβ.pairwise_le
  constructor
  · have hcons := (List.cons_head_tail hne).symm ▸ hpw
    rw [List.pairwise_cons] at hcons
    rcases List.mem_cons.1 ((List.cons_head_tail hne).symm ▸ hp) with rfl | htail
    · exact le_rfl
    · exact (hcons.1 p htail).1
  · have hlast := (List.dropLast_append_getLast hne).symm ▸ hpw
    rw [List.pairwise_append] at hlast
    rcases List.mem_append.1 ((List.dropLast_append_getLast hne).symm ▸ hp) with hdrop | hmem
    · exact (hlast.2.2 p hdrop (β.getLast hne) (List.mem_singleton_self _)).1
    · rw [List.mem_singleton.1 hmem]

/-- If `β = β₁ ++ p :: β₂` is a breakpoint chain and `p` is the first point at abscissa `p.1`, then
`selectedFun β` evaluates to `p.2` at `p.1`. -/
theorem evalTotal_selectedFun_at_first {β β₁ β₂ : List (ℝ × ℝ)} {p : ℝ × ℝ}
    (hβ : IsBreakpointChain β) (hsplit : β = β₁ ++ p :: β₂) (hfirst : ∀ r ∈ β₁, r.1 < p.1) :
    evalTotal (selectedFun β) p.1 = p.2 := by
  classical
  have hne : β ≠ [] := by simp [hsplit]
  have hp_mem : p ∈ β := by simp [hsplit]
  have hp_dom := hβ.fst_mem_Icc hne hp_mem
  have hex : ∃ q ∈ β, q.1 = p.1 := ⟨p, hp_mem, rfl⟩
  have heval : evalTotal (selectedFun β) p.1 =
      (((β.filter fun q ↦ decide (q.1 = p.1)).map Prod.snd).toFinset).min'
        ⟨p.2, List.mem_toFinset.2 (List.mem_map.2 ⟨p, by simp [hp_mem], rfl⟩)⟩ := by
    simp only [selectedFun, hne, ↓reduceDIte]
    rw [evalTotal_res hp_dom]
    simp only [hex, ↓reduceDIte]
  rw [heval]
  refine le_antisymm (Finset.min'_le _ p.2
      (List.mem_toFinset.2 (List.mem_map.2 ⟨p, by simp [hp_mem], rfl⟩))) ?_
  refine Finset.le_min' _ _ _ fun y hy ↦ ?_
  obtain ⟨q, hq_filt, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
  obtain ⟨hq_mem, hq_eq⟩ := List.mem_filter.1 hq_filt
  have hqp : q.1 = p.1 := of_decide_eq_true hq_eq
  rw [hsplit, List.mem_append, List.mem_cons] at hq_mem
  rcases hq_mem with hq₁ | rfl | hq₂
  · exact False.elim ((hfirst q hq₁).ne hqp)
  · exact le_rfl
  · have hpw := hsplit ▸ hβ.pairwise_le
    rw [List.pairwise_append, List.pairwise_cons] at hpw
    exact (hpw.2.1.1 q hq₂).2

/-- At the first abscissa `(β.head hne).1` of a non-empty breakpoint chain `β`, `selectedFun β`
evaluates to `(β.head hne).2`. -/
theorem evalTotal_selectedFun_head {β : List (ℝ × ℝ)} (hβ : IsBreakpointChain β) (hne : β ≠ []) :
    evalTotal (selectedFun β) (β.head hne).1 = (β.head hne).2 :=
  evalTotal_selectedFun_at_first hβ (List.cons_head_tail hne).symm fun _ hr ↦
    False.elim (List.not_mem_nil hr)

/-- On the open interval `(p.1, q.1)` between consecutive points `p, q` of a breakpoint chain `β`,
`selectedFun β` agrees with `linearInterp p q`. -/
theorem evalTotal_selectedFun_between {β β₁ β₂ : List (ℝ × ℝ)} {p q : ℝ × ℝ} {t : ℝ}
    (hβ : IsBreakpointChain β) (hsplit : β = β₁ ++ p :: q :: β₂) (ht : p.1 < t ∧ t < q.1) :
    evalTotal (selectedFun β) t = linearInterp p q t := by
  classical
  have hne : β ≠ [] := by simp [hsplit]
  have hsplit' : β = (β₁ ++ [p]) ++ (q :: β₂) := by simp [hsplit]
  have hpw := hsplit' ▸ hβ.pairwise_le
  rw [List.pairwise_append] at hpw
  have hleft_lt : ∀ r ∈ β₁ ++ [p], r.1 < t := by
    intro r hr
    rcases List.mem_append.1 hr with hr₁ | hrp
    · have hpw₁ := hpw.1
      rw [List.pairwise_append] at hpw₁
      exact (hpw₁.2.2 r hr₁ p (List.mem_singleton_self p)).1.trans_lt ht.1
    · exact (List.mem_singleton.1 hrp) ▸ ht.1
  have hright_gt : ∀ r ∈ q :: β₂, t < r.1 := by
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr₂
    · exact ht.2
    · have hpw₂ := hpw.2.1
      rw [List.pairwise_cons] at hpw₂
      exact ht.2.trans_le (hpw₂.1 r hr₂).1
  have hno_eq : ¬ ∃ r ∈ β, r.1 = t := by
    rintro ⟨r, hr, rfl⟩
    rcases List.mem_append.1 (hsplit' ▸ hr) with hrl | hrr
    · exact lt_irrefl _ (hleft_lt r hrl)
    · exact lt_irrefl _ (hright_gt r hrr)
  have ht_dom : t ∈ Set.Icc (β.head hne).1 (β.getLast hne).1 :=
    ⟨(hβ.fst_mem_Icc hne (by simp [hsplit] : p ∈ β)).1.trans ht.1.le,
      ht.2.le.trans (hβ.fst_mem_Icc hne (by simp [hsplit] : q ∈ β)).2⟩
  have hL_eq : β.filter (fun r ↦ decide (r.1 < t)) = β₁ ++ [p] := by
    rw [hsplit', List.filter_append,
      List.filter_eq_self.2 (fun r hr ↦ decide_eq_true (hleft_lt r hr)),
      List.filter_eq_nil_iff.2 (fun r hr ↦ by simp [(hright_gt r hr).le]), List.append_nil]
  have hR_eq : β.filter (fun r ↦ decide (t < r.1)) = q :: β₂ := by
    rw [hsplit', List.filter_append,
      List.filter_eq_nil_iff.2 (fun r hr ↦ by simp [(hleft_lt r hr).le]),
      List.filter_eq_self.2 (fun r hr ↦ decide_eq_true (hright_gt r hr)), List.nil_append]
  have hL_ne : β.filter (fun r ↦ decide (r.1 < t)) ≠ [] := by simp [hL_eq]
  have hR_ne : β.filter (fun r ↦ decide (t < r.1)) ≠ [] := by simp [hR_eq]
  simp only [selectedFun, hne, ↓reduceDIte]
  rw [evalTotal_res ht_dom]
  simp only [hno_eq, ↓reduceDIte]
  split_ifs with hLR
  · have hlast_L : (β.filter fun p ↦ decide (p.1 < t)).getLast hLR.1 = p := by simp [hL_eq]
    have hhead_R : (β.filter fun p ↦ decide (t < p.1)).head hLR.2 = q := by simp [hR_eq]
    rw [hlast_L, hhead_R]
  · exact False.elim (hLR ⟨hL_ne, hR_ne⟩)

/-- If `p` and `q` are consecutive points of a breakpoint chain `β` with `p.1 < q.1` (so `p` is the
last point of its vertical run at `p.1`), then `rightLim (selectedFun β) p.1 = p.2`. -/
theorem rightLim_selectedFun_at_last {β β₁ β₂ : List (ℝ × ℝ)} {p q : ℝ × ℝ}
    (hβ : IsBreakpointChain β) (hsplit : β = β₁ ++ p :: q :: β₂) (hpq : p.1 < q.1) :
    rightLim (selectedFun β) p.1 = p.2 := by
  have hne : β ≠ [] := by simp [hsplit]
  have hdom := dom_selectedFun_of_ne_nil hne
  have hp_Icc := hβ.fst_mem_Icc hne (by simp [hsplit] : p ∈ β)
  have hq_Icc := hβ.fst_mem_Icc hne (by simp [hsplit] : q ∈ β)
  have hdom_ne : (selectedFun β).Dom.Nonempty := ⟨p.1, hdom ▸ hp_Icc⟩
  have hp_lt_up : p.1 < domUpper (selectedFun β) := by
    rw [domUpper_of_dom_eq_Icc (hp_Icc.1.trans hp_Icc.2) hdom]
    exact hpq.trans_le hq_Icc.2
  have hcont : Continuous (linearInterp p q) := by
    unfold linearInterp
    exact continuous_const.add (((continuous_id.sub continuous_const).div_const _).mul
      continuous_const)
  have heq : linearInterp p q =ᶠ[nhdsWithin p.1 (Set.Ioi p.1)] evalTotal (selectedFun β) := by
    filter_upwards [Ioo_mem_nhdsGT hpq] with t ht
    exact (evalTotal_selectedFun_between hβ hsplit ht).symm
  have htend : Tendsto (evalTotal (selectedFun β)) (nhdsWithin p.1 (Set.Ioi p.1)) (nhds p.2) := by
    have h0 : Tendsto (linearInterp p q) (nhdsWithin p.1 (Set.Ioi p.1))
        (nhds (linearInterp p q p.1)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [linearInterp_self_left] at h0
    exact h0.congr' heq
  exact rightLim_eq_of_tendsto hdom_ne hp_lt_up htend

/-- Two-breakpoint chain `[(a, a), (u, u)]` with `a < u` represents the partial identity
`idOn (Set.Icc a u)`. -/
theorem selectedFun_pair_id {a u : ℝ} (hlt : a < u) :
    RepresentsChain [(a, a), (u, u)] (idOn (Set.Icc a u)) := by
  have hchain : IsBreakpointChain [(a, a), (u, u)] :=
    List.isChain_pair.2 ⟨hlt.le, hlt.le, fun h ↦ hlt.ne (congrArg Prod.fst h)⟩
  refine ⟨hchain, ext_dom_evalTotal.2 ⟨?_, fun t ht ↦ ?_⟩⟩
  · rw [dom_selectedFun_of_ne_nil (by simp), dom_idOn]
    rfl
  · have htIcc : t ∈ Set.Icc a u := by
      rwa [dom_selectedFun_of_ne_nil (by simp)] at ht
    rw [evalTotal_idOn htIcc]
    rcases eq_or_lt_of_le htIcc.1 with rfl | hta
    · exact evalTotal_selectedFun_head hchain (by simp)
    · rcases eq_or_lt_of_le htIcc.2 with rfl | htu
      · exact evalTotal_selectedFun_at_first hchain (β₁ := [(a, a)]) (β₂ := []) rfl
          (by simp [hta])
      · rw [evalTotal_selectedFun_between hchain (β₁ := []) (β₂ := []) rfl ⟨hta, htu⟩,
          linearInterp_def]
        dsimp only
        rw [div_mul_cancel₀ _ (sub_ne_zero.2 hlt.ne'), add_sub_cancel]

end Papers.arxiv_2609_29597
