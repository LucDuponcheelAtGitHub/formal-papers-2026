module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Korda, "Lyapunov stability of
   polynomial vector fields is undecidable", arXiv:2609.22058 (v2),
   https://arxiv.org/abs/2609.22058. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
public import Papers.arxiv_2609_22058.FormulaSmooth
public import Papers.arxiv_2609_22058.MonitorBase
public import Papers.arxiv_2609_22058.RegisterMachine

/-!
# Parametric Formula Families for Monitor Vector Field and Output

Formalization of `ParamFormula` — symbolic `Formula` families parametrized by `n : ℕ` solely at
computable rational constant leaves — together with explicit constructors `monitorFieldPF` and
`monitorOutputPF` realizing `monitorFieldFormula U n` and `monitorOutputFormula k`, used for
Section 5–6 (`\label{sec:roots}`, `\label{sec:proof}`) of Milan Korda, *"Lyapunov stability of
polynomial vector fields is undecidable"* (`arXiv:2609.22058v2`).

## Main declarations

* **Parametric formula AST**: `ParamFormula`, `ParamFormula.atNat`, `ParamFormula.numAbs`,
  `ParamFormula.IsComputable`, `ParamFormula.numAbs_atNat`.
* **Monitor parametric formulas**: `monitorFieldPF`, `monitorOutputPF`, `monitorFieldPF_atNat`,
  `monitorOutputPF_atNat`, `isComputable_monitorFieldPF`, `isComputable_monitorOutputPF`.

## Source correspondence

- `arnold_arxiv_v2.tex` (`arXiv:2609.22058v2`), Section 5 &
  Section 6 (shape invariance of formulas for `f` and `o` under `n ↦ (f_n, o_n)`).

-/

@[expose] public section

namespace Papers.arxiv_2609_22058

section ParametricFormulas

/-- Symbolic formula family in `d` variables parametrized by `n : ℕ` only at rational constant
leaves `c : ℕ → ℚ`. -/
inductive ParamFormula (d : ℕ) : Type
  /-- Variable leaf `x_i`. -/
  | var (i : Fin d) : ParamFormula d
  /-- Parametrized rational constant `c n`. -/
  | const (c : ℕ → ℚ) : ParamFormula d
  /-- Sum `e₁ + e₂`. -/
  | add (e₁ e₂ : ParamFormula d) : ParamFormula d
  /-- Product `e₁ * e₂`. -/
  | mul (e₁ e₂ : ParamFormula d) : ParamFormula d
  /-- Absolute value `|e|`. -/
  | abs (e : ParamFormula d) : ParamFormula d

namespace ParamFormula

/-- Instantiate `ParamFormula d` at input `n : ℕ`. -/
def atNat {d : ℕ} (n : ℕ) : ParamFormula d → Formula d
  | .var i => .var i
  | .const c => .const (c n)
  | .add e₁ e₂ => .add (e₁.atNat n) (e₂.atNat n)
  | .mul e₁ e₂ => .mul (e₁.atNat n) (e₂.atNat n)
  | .abs e => .abs (e.atNat n)

@[simp] lemma atNat_var {d : ℕ} (n : ℕ) (i : Fin d) :
    (var i).atNat n = Formula.var i := rfl
@[simp] lemma atNat_const {d : ℕ} (n : ℕ) (c : ℕ → ℚ) :
    (const (d := d) c).atNat n = Formula.const (c n) := rfl
@[simp] lemma atNat_add {d : ℕ} (n : ℕ) (e₁ e₂ : ParamFormula d) :
    (add e₁ e₂).atNat n = Formula.add (e₁.atNat n) (e₂.atNat n) := rfl
@[simp] lemma atNat_mul {d : ℕ} (n : ℕ) (e₁ e₂ : ParamFormula d) :
    (mul e₁ e₂).atNat n = Formula.mul (e₁.atNat n) (e₂.atNat n) := rfl
@[simp] lemma atNat_abs {d : ℕ} (n : ℕ) (e : ParamFormula d) :
    (abs e).atNat n = Formula.abs (e.atNat n) := rfl

/-- Fixed number of `abs` nodes in a `ParamFormula d`. -/
def numAbs {d : ℕ} : ParamFormula d → ℕ
  | .var _ => 0
  | .const _ => 0
  | .add e₁ e₂ => e₁.numAbs + e₂.numAbs
  | .mul e₁ e₂ => e₁.numAbs + e₂.numAbs
  | .abs e => e.numAbs + 1

@[simp] lemma numAbs_var {d : ℕ} (i : Fin d) : (var i).numAbs = 0 := rfl
@[simp] lemma numAbs_const {d : ℕ} (c : ℕ → ℚ) : (const (d := d) c).numAbs = 0 := rfl
@[simp] lemma numAbs_add {d : ℕ} (e₁ e₂ : ParamFormula d) :
    (add e₁ e₂).numAbs = e₁.numAbs + e₂.numAbs := rfl
@[simp] lemma numAbs_mul {d : ℕ} (e₁ e₂ : ParamFormula d) :
    (mul e₁ e₂).numAbs = e₁.numAbs + e₂.numAbs := rfl
@[simp] lemma numAbs_abs {d : ℕ} (e : ParamFormula d) : (abs e).numAbs = e.numAbs + 1 := rfl

@[simp] lemma numAbs_atNat {d : ℕ} (n : ℕ) : (e : ParamFormula d) → (e.atNat n).numAbs = e.numAbs
  | .var _ => rfl
  | .const _ => rfl
  | .add e₁ e₂ => by simp [atNat, numAbs, numAbs_atNat n e₁, numAbs_atNat n e₂]
  | .mul e₁ e₂ => by simp [atNat, numAbs, numAbs_atNat n e₁, numAbs_atNat n e₂]
  | .abs e => by simp [atNat, numAbs, numAbs_atNat n e]

/-- Computability certificate for a `ParamFormula d`: every constant leaf `c : ℕ → ℚ` is
computable. -/
def IsComputable {d : ℕ} : ParamFormula d → Prop
  | .var _ => True
  | .const c => Computable c
  | .add e₁ e₂ => e₁.IsComputable ∧ e₂.IsComputable
  | .mul e₁ e₂ => e₁.IsComputable ∧ e₂.IsComputable
  | .abs e => e.IsComputable

lemma isComputable_var {d : ℕ} (i : Fin d) : (var i).IsComputable := trivial
lemma isComputable_const {d : ℕ} {c : ℕ → ℚ} (hc : Computable c) :
    (const (d := d) c).IsComputable := hc
lemma isComputable_add {d : ℕ} {e₁ e₂ : ParamFormula d} (h₁ : e₁.IsComputable)
    (h₂ : e₂.IsComputable) : (add e₁ e₂).IsComputable := ⟨h₁, h₂⟩
lemma isComputable_mul {d : ℕ} {e₁ e₂ : ParamFormula d} (h₁ : e₁.IsComputable)
    (h₂ : e₂.IsComputable) : (mul e₁ e₂).IsComputable := ⟨h₁, h₂⟩
lemma isComputable_abs {d : ℕ} {e : ParamFormula d} (h : e.IsComputable) :
    (abs e).IsComputable := h

/-- Fixed rational constant leaf in `ParamFormula d`. -/
def constFixed {d : ℕ} (q : ℚ) : ParamFormula d := .const (fun _ ↦ q)
/-- Symbolic negation `-e = (-1) * e` in `ParamFormula d`. -/
def neg {d : ℕ} (e : ParamFormula d) : ParamFormula d := .mul (constFixed (-1)) e
/-- Symbolic subtraction `e₁ - e₂` in `ParamFormula d`. -/
def sub {d : ℕ} (e₁ e₂ : ParamFormula d) : ParamFormula d := .add e₁ e₂.neg
/-- Rational scalar multiple `q * e` in `ParamFormula d`. -/
def smulQ {d : ℕ} (q : ℚ) (e : ParamFormula d) : ParamFormula d := .mul (constFixed q) e
/-- Square `e * e` in `ParamFormula d`. -/
def sq {d : ℕ} (e : ParamFormula d) : ParamFormula d := .mul e e
/-- Cube `e * (e * e)` in `ParamFormula d`. -/
def cube {d : ℕ} (e : ParamFormula d) : ParamFormula d := .mul e (.mul e e)
/-- Positive part `(1/2) * (e + |e|)` in `ParamFormula d`. -/
def posPartF {d : ℕ} (e : ParamFormula d) : ParamFormula d := smulQ (1 / 2) (.add e (.abs e))
/-- Saturation `sat(e)` in `ParamFormula d`. -/
def satF {d : ℕ} (e : ParamFormula d) : ParamFormula d :=
  smulQ (1 / 2) (.add ((ParamFormula.abs e).sub (ParamFormula.abs (e.sub (constFixed 1))))
    (constFixed 1))
/-- Bump `χ(e)` in `ParamFormula d`. -/
def bumpF {d : ℕ} (e : ParamFormula d) : ParamFormula d :=
  satF ((constFixed 2).sub (smulQ 8 (ParamFormula.abs e)))
/-- Zero test `Z(e)` in `ParamFormula d`. -/
def zeroTestF {d : ℕ} (e : ParamFormula d) : ParamFormula d :=
  satF ((constFixed (3 / 2)).sub (smulQ 2 e))

/-- Finite sum `∑ i : Fin m, f i` in `ParamFormula d`. -/
def sumFin {d : ℕ} : {m : ℕ} → (Fin m → ParamFormula d) → ParamFormula d
  | 0, _ => constFixed 0
  | _ + 1, f => .add (f 0) (sumFin fun i ↦ f i.succ)

lemma isComputable_constFixed {d : ℕ} (q : ℚ) : (constFixed (d := d) q).IsComputable :=
  Computable.const q
lemma isComputable_neg {d : ℕ} {e : ParamFormula d} (h : e.IsComputable) : e.neg.IsComputable :=
  isComputable_mul (isComputable_constFixed _) h
lemma isComputable_sub {d : ℕ} {e₁ e₂ : ParamFormula d} (h₁ : e₁.IsComputable)
    (h₂ : e₂.IsComputable) : (e₁.sub e₂).IsComputable :=
  isComputable_add h₁ (isComputable_neg h₂)
lemma isComputable_smulQ {d : ℕ} (q : ℚ) {e : ParamFormula d} (h : e.IsComputable) :
    (e.smulQ q).IsComputable := isComputable_mul (isComputable_constFixed _) h
lemma isComputable_sq {d : ℕ} {e : ParamFormula d} (h : e.IsComputable) : e.sq.IsComputable :=
  isComputable_mul h h
lemma isComputable_cube {d : ℕ} {e : ParamFormula d} (h : e.IsComputable) : e.cube.IsComputable :=
  isComputable_mul h (isComputable_mul h h)
lemma isComputable_posPartF {d : ℕ} {e : ParamFormula d} (h : e.IsComputable) :
    e.posPartF.IsComputable :=
  isComputable_smulQ _ (isComputable_add h (isComputable_abs h))
lemma isComputable_satF {d : ℕ} {e : ParamFormula d} (h : e.IsComputable) :
    e.satF.IsComputable :=
  isComputable_smulQ _ (isComputable_add
    (isComputable_sub (isComputable_abs h)
      (isComputable_abs (isComputable_sub h (isComputable_constFixed _))))
    (isComputable_constFixed _))
lemma isComputable_bumpF {d : ℕ} {e : ParamFormula d} (h : e.IsComputable) :
    e.bumpF.IsComputable :=
  isComputable_satF (isComputable_sub (isComputable_constFixed _)
    (isComputable_smulQ _ (isComputable_abs h)))
lemma isComputable_zeroTestF {d : ℕ} {e : ParamFormula d} (h : e.IsComputable) :
    e.zeroTestF.IsComputable :=
  isComputable_satF (isComputable_sub (isComputable_constFixed _) (isComputable_smulQ _ h))
lemma isComputable_sumFin {d : ℕ} : {m : ℕ} → {f : Fin m → ParamFormula d} →
    (∀ i, (f i).IsComputable) → (sumFin f).IsComputable
  | 0, _, _ => isComputable_constFixed 0
  | _ + 1, _, hf => isComputable_add (hf 0) (isComputable_sumFin fun i ↦ hf i.succ)

@[simp] lemma atNat_constFixed {d : ℕ} (n : ℕ) (q : ℚ) :
    (constFixed (d := d) q).atNat n = .const q := rfl
@[simp] lemma atNat_neg {d : ℕ} (n : ℕ) (e : ParamFormula d) :
    e.neg.atNat n = (e.atNat n).neg := rfl
@[simp] lemma atNat_sub {d : ℕ} (n : ℕ) (e₁ e₂ : ParamFormula d) :
    (e₁.sub e₂).atNat n = (e₁.atNat n).sub (e₂.atNat n) := rfl
@[simp] lemma atNat_smulQ {d : ℕ} (n : ℕ) (q : ℚ) (e : ParamFormula d) :
    (e.smulQ q).atNat n = (e.atNat n).smulQ q := rfl
@[simp] lemma atNat_sq {d : ℕ} (n : ℕ) (e : ParamFormula d) :
    e.sq.atNat n = (e.atNat n).sq := rfl
@[simp] lemma atNat_cube {d : ℕ} (n : ℕ) (e : ParamFormula d) :
    e.cube.atNat n = (e.atNat n).cube := rfl
@[simp] lemma atNat_posPartF {d : ℕ} (n : ℕ) (e : ParamFormula d) :
    e.posPartF.atNat n = (e.atNat n).posPartF := rfl
@[simp] lemma atNat_satF {d : ℕ} (n : ℕ) (e : ParamFormula d) :
    e.satF.atNat n = (e.atNat n).satF := by
  simp [satF, Formula.satF_def, Formula.sub_def, Formula.neg_def, Formula.smulQ_def]
@[simp] lemma atNat_bumpF {d : ℕ} (n : ℕ) (e : ParamFormula d) :
    e.bumpF.atNat n = (e.atNat n).bumpF := by
  simp [bumpF, Formula.bumpF_def, Formula.sub_def, Formula.neg_def, Formula.smulQ_def]
@[simp] lemma atNat_zeroTestF {d : ℕ} (n : ℕ) (e : ParamFormula d) :
    e.zeroTestF.atNat n = (e.atNat n).zeroTestF := by
  simp [zeroTestF, Formula.zeroTestF_def, Formula.sub_def, Formula.neg_def, Formula.smulQ_def]
@[simp] lemma atNat_sumFin {d : ℕ} (n : ℕ) : {m : ℕ} → (f : Fin m → ParamFormula d) →
    (sumFin f).atNat n = Formula.sumFin (fun i ↦ (f i).atNat n)
  | 0, _ => rfl
  | _ + 1, f => by simp [sumFin, Formula.sumFin, atNat_sumFin]

end ParamFormula

end ParametricFormulas

/-- Parametric state constructor `mkStatePF h c r q` matching `mkStateF`. -/
def mkStatePF {d k : ℕ} (h c : ParamFormula d) (r : Fin k → ParamFormula d)
    (q : ParamFormula d) : Fin (k + 3) → ParamFormula d
  | ⟨0, _⟩ => h
  | ⟨1, _⟩ => c
  | ⟨i + 2, _⟩ => if hlt : i < k then r ⟨i, hlt⟩ else q

private lemma atNat_mkStatePF {d k : ℕ} (n : ℕ) (h c : ParamFormula d)
    (r : Fin k → ParamFormula d) (q : ParamFormula d) (j : Fin (k + 3)) :
    (mkStatePF h c r q j).atNat n =
      mkStateF (h.atNat n) (c.atNat n) (fun ν ↦ (r ν).atNat n) (q.atNat n) j := by
  rcases j with ⟨_ | _ | m, hm⟩
  · rfl
  · rfl
  · dsimp [mkStatePF]; rw [mkStateF_def]; dsimp; split_ifs <;> rfl

private lemma isComputable_mkStatePF {d k : ℕ} {h c : ParamFormula d}
    {r : Fin k → ParamFormula d} {q : ParamFormula d}
    (hh : h.IsComputable) (hc : c.IsComputable) (hr : ∀ ν, (r ν).IsComputable)
    (hq : q.IsComputable) (j : Fin (k + 3)) : (mkStatePF h c r q j).IsComputable := by
  rcases j with ⟨_ | _ | m, hm⟩
  · exact hh
  · exact hc
  · dsimp [mkStatePF]; split_ifs with hlt
    · exact hr ⟨m, hlt⟩
    · exact hq

/-- Parametric branch instruction `branchInstrPF instr a` matching `branchInstrF`. -/
def branchInstrPF {d k S : ℕ} (instr : RegInstr k S) (a : Fin (k + 3) → ParamFormula d) :
    Fin (k + 3) → ParamFormula d :=
  let ζ := (a idxC).zeroTestF
  match instr with
  | .inc ν q' =>
    mkStatePF (a idxH) ((a idxC).sub (ParamFormula.constFixed 1))
      (fun μ ↦ if μ = ν then .add (a (idxR μ)) ((ParamFormula.constFixed 1).sub ζ)
        else a (idxR μ))
      (((ParamFormula.constFixed 1).sub ζ).mul
        (ParamFormula.constFixed ((q'.val + 1 : ℕ) : ℚ)))
  | .dec ν q0 qpos =>
    let ζν := (a (idxR ν)).zeroTestF
    mkStatePF (a idxH) ((a idxC).sub (ParamFormula.constFixed 1))
      (fun μ ↦ if μ = ν then (a (idxR μ)).sub (((ParamFormula.constFixed 1).sub ζ).mul
        ((ParamFormula.constFixed 1).sub ζν)) else a (idxR μ))
      (((ParamFormula.constFixed 1).sub ζ).mul
        ((ζν.mul (ParamFormula.constFixed ((q0.val + 1 : ℕ) : ℚ))).add
          (((ParamFormula.constFixed 1).sub ζν).mul
            (ParamFormula.constFixed ((qpos.val + 1 : ℕ) : ℚ)))))

private lemma atNat_branchInstrPF {d k S : ℕ} (n : ℕ) (instr : RegInstr k S)
    (a : Fin (k + 3) → ParamFormula d) (j : Fin (k + 3)) :
    (branchInstrPF instr a j).atNat n = branchInstrF instr (fun m ↦ (a m).atNat n) j := by
  cases instr with
  | inc ν q' =>
    dsimp [branchInstrPF]; rw [branchInstrF_def]; dsimp; rw [atNat_mkStatePF]
    congr 1; funext μ; split_ifs <;> rfl
  | dec ν q0 qpos =>
    dsimp [branchInstrPF]; rw [branchInstrF_def]; dsimp; rw [atNat_mkStatePF]
    congr 1; funext μ; split_ifs <;> rfl

private lemma isComputable_branchInstrPF {d k S : ℕ} (instr : RegInstr k S)
    {a : Fin (k + 3) → ParamFormula d} (ha : ∀ m, (a m).IsComputable) (j : Fin (k + 3)) :
    (branchInstrPF instr a j).IsComputable := by
  cases instr with
  | inc ν q' =>
    dsimp [branchInstrPF]
    refine isComputable_mkStatePF (ha idxH)
      (ParamFormula.isComputable_sub (ha idxC) (ParamFormula.isComputable_constFixed 1)) ?_
      (ParamFormula.isComputable_mul
        (ParamFormula.isComputable_sub (ParamFormula.isComputable_constFixed 1)
          (ParamFormula.isComputable_zeroTestF (ha idxC)))
        (ParamFormula.isComputable_constFixed _)) j
    intro μ; split_ifs
    · exact ParamFormula.isComputable_add (ha (idxR μ))
        (ParamFormula.isComputable_sub (ParamFormula.isComputable_constFixed 1)
          (ParamFormula.isComputable_zeroTestF (ha idxC)))
    · exact ha (idxR μ)
  | dec ν q0 qpos =>
    dsimp [branchInstrPF]
    refine isComputable_mkStatePF (ha idxH)
      (ParamFormula.isComputable_sub (ha idxC) (ParamFormula.isComputable_constFixed 1)) ?_
      (ParamFormula.isComputable_mul
        (ParamFormula.isComputable_sub (ParamFormula.isComputable_constFixed 1)
          (ParamFormula.isComputable_zeroTestF (ha idxC)))
        (ParamFormula.isComputable_add
          (ParamFormula.isComputable_mul (ParamFormula.isComputable_zeroTestF (ha (idxR ν)))
            (ParamFormula.isComputable_constFixed _))
          (ParamFormula.isComputable_mul
            (ParamFormula.isComputable_sub (ParamFormula.isComputable_constFixed 1)
              (ParamFormula.isComputable_zeroTestF (ha (idxR ν))))
            (ParamFormula.isComputable_constFixed _)))) j
    intro μ; split_ifs
    · exact ParamFormula.isComputable_sub (ha (idxR μ))
        (ParamFormula.isComputable_mul
          (ParamFormula.isComputable_sub (ParamFormula.isComputable_constFixed 1)
            (ParamFormula.isComputable_zeroTestF (ha idxC)))
          (ParamFormula.isComputable_sub (ParamFormula.isComputable_constFixed 1)
            (ParamFormula.isComputable_zeroTestF (ha (idxR ν)))))
    · exact ha (idxR μ)

private lemma computable_initReg_rat' (k : ℕ) (ν : Fin k) :
    Computable (fun n ↦ (initReg k n ν : ℚ)) := by
  by_cases hν : ν.val = 0
  · exact Computability.computable_rat_ofNat.of_eq fun n ↦ by simp [initReg_def, hν]
  · exact (Computable.const 0).of_eq fun n ↦ by simp [initReg_def, hν]

/-- Parametric branch map `branchMapPF U i a` matching `branchMapF`. -/
def branchMapPF {d k S : ℕ} (U : RegMachine k S) (i : Fin (S + 2))
    (a : Fin (k + 3) → ParamFormula d) : Fin (k + 3) → ParamFormula d :=
  if _h0 : i.val = 0 then
    mkStatePF (.add (a idxH).posPartF (.constFixed 1)) (.add (a idxH).posPartF (.constFixed 1))
      (fun ν ↦ .const fun n ↦ (initReg k n ν : ℚ)) (.constFixed 1)
  else if _hle : i.val ≤ S then
    branchInstrPF (U.prog ⟨i.val - 1, by omega⟩) a
  else
    mkStatePF (a idxH) (a idxC) (fun μ ↦ a (idxR μ)) (.constFixed ((S + 1 : ℕ) : ℚ))

private lemma atNat_branchMapPF {d k S : ℕ} (n : ℕ) (U : RegMachine k S) (i : Fin (S + 2))
    (a : Fin (k + 3) → ParamFormula d) (j : Fin (k + 3)) :
    (branchMapPF U i a j).atNat n = branchMapF U n i (fun m ↦ (a m).atNat n) j := by
  dsimp [branchMapPF]; rw [branchMapF_def]; split_ifs
  · rw [atNat_mkStatePF]; rfl
  · exact atNat_branchInstrPF n _ a j
  · rw [atNat_mkStatePF]; rfl

private lemma isComputable_branchMapPF {d k S : ℕ} (U : RegMachine k S) (i : Fin (S + 2))
    {a : Fin (k + 3) → ParamFormula d} (ha : ∀ m, (a m).IsComputable) (j : Fin (k + 3)) :
    (branchMapPF U i a j).IsComputable := by
  dsimp [branchMapPF]; split_ifs
  · exact isComputable_mkStatePF
      (ParamFormula.isComputable_add (ParamFormula.isComputable_posPartF (ha idxH))
        (ParamFormula.isComputable_constFixed 1))
      (ParamFormula.isComputable_add (ParamFormula.isComputable_posPartF (ha idxH))
        (ParamFormula.isComputable_constFixed 1))
      (fun ν ↦ ParamFormula.isComputable_const (computable_initReg_rat' k ν))
      (ParamFormula.isComputable_constFixed 1) j
  · exact isComputable_branchInstrPF _ ha j
  · exact isComputable_mkStatePF (ha idxH) (ha idxC) (fun μ ↦ ha (idxR μ))
      (ParamFormula.isComputable_constFixed _) j

/-- Parametric real extension `realStepHPF U a j` matching `realStepHF`. -/
def realStepHPF {d k S : ℕ} (U : RegMachine k S)
    (a : Fin (k + 3) → ParamFormula d) (j : Fin (k + 3)) : ParamFormula d :=
  .add (branchMapPF U (Fin.last (S + 1)) a j)
    (ParamFormula.sumFin fun i : Fin (S + 1) ↦
      .mul ((a idxQ).sub (.constFixed (i.val : ℚ))).bumpF
        ((branchMapPF U (Fin.castSucc i) a j).sub (branchMapPF U (Fin.last (S + 1)) a j)))

private lemma atNat_realStepHPF {d k S : ℕ} (n : ℕ) (U : RegMachine k S)
    (a : Fin (k + 3) → ParamFormula d) (j : Fin (k + 3)) :
    (realStepHPF U a j).atNat n = realStepHF U n (fun m ↦ (a m).atNat n) j := by
  rw [realStepHPF, ParamFormula.atNat_add, ParamFormula.atNat_sumFin, realStepHF_def]
  congr 1
  · exact atNat_branchMapPF n U (Fin.last (S + 1)) a j
  · congr 1; funext i
    simp [atNat_branchMapPF]

private lemma isComputable_realStepHPF {d k S : ℕ} (U : RegMachine k S)
    {a : Fin (k + 3) → ParamFormula d} (ha : ∀ m, (a m).IsComputable) (j : Fin (k + 3)) :
    (realStepHPF U a j).IsComputable :=
  ParamFormula.isComputable_add (isComputable_branchMapPF U (Fin.last (S + 1)) ha j)
    (ParamFormula.isComputable_sumFin fun i ↦
      ParamFormula.isComputable_mul
        (ParamFormula.isComputable_bumpF (ParamFormula.isComputable_sub (ha idxQ)
          (ParamFormula.isComputable_constFixed _)))
        (ParamFormula.isComputable_sub (isComputable_branchMapPF U (Fin.castSucc i) ha j)
          (isComputable_branchMapPF U (Fin.last (S + 1)) ha j)))

/-- Parametric formula representing `monKappaF k`. -/
def monKappaPF (k : ℕ) : ParamFormula (3 + 2 * (k + 3)) :=
  .smulQ (2 ^ 20 : ℚ) (.sq (.add (.constFixed 1) (.sq (.var ⟨0, by omega⟩))))

/-- Parametric formula representing `monitorMuF e`. -/
def monitorMuPF {d : ℕ} (e : ParamFormula d) : ParamFormula d :=
  ((ParamFormula.constFixed 1).sub (.smulQ 2 (.abs (e.sub (.constFixed 1))))).posPartF

/-- Parametric formula representing every coordinate `idx` of `monitorFieldFormula U · idx`. -/
def monitorFieldPF {k S : ℕ} (U : RegMachine k S) :
    Fin (3 + 2 * (k + 3)) → ParamFormula (3 + 2 * (k + 3))
  | ⟨0, _⟩ => ParamFormula.constFixed 1
  | ⟨1, _⟩ => (ParamFormula.var ⟨2, by omega⟩).neg
  | ⟨2, _⟩ => ParamFormula.var ⟨1, by omega⟩
  | ⟨j + 3, hj⟩ =>
    if hlt : j < k + 3 then
      ((monKappaPF k).mul (ParamFormula.var ⟨1, by omega⟩).neg.posPartF).mul
        ((ParamFormula.var ⟨3 + (k + 3) + j, by omega⟩).sub
          (ParamFormula.var ⟨3 + j, by omega⟩)).cube
    else
      let i : Fin (k + 3) := ⟨j - (k + 3), by omega⟩
      ((monKappaPF k).mul (ParamFormula.var ⟨1, by omega⟩).posPartF).mul
        ((realStepHPF U (fun m ↦ ParamFormula.var ⟨3 + m.val, by omega⟩) i).sub
          (ParamFormula.var ⟨3 + (k + 3) + i.val, by omega⟩)).cube

/-- Parametric formula representing `monitorOutputFormula k`. -/
def monitorOutputPF (k : ℕ) : ParamFormula (3 + 2 * (k + 3)) :=
  ((monitorMuPF (.add (ParamFormula.var ⟨1, by omega⟩).sq
      (ParamFormula.var ⟨2, by omega⟩).sq)).mul
    (ParamFormula.var ⟨1, by omega⟩).posPartF).mul
    ((ParamFormula.var ⟨3 + (k + 2), by omega⟩).smulQ 4).bumpF

lemma monitorFieldPF_atNat {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (idx : Fin (3 + 2 * (k + 3))) :
    (monitorFieldPF U idx).atNat n = monitorFieldFormula U n idx := by
  rw [monitorFieldFormula_def]
  rcases idx with ⟨v, hj⟩
  match v, hj with
  | 0, _ => rfl
  | 1, _ =>
    simp [monitorFieldPF, Formula.neg_def, ParamFormula.neg, ParamFormula.constFixed]
  | 2, _ => rfl
  | j + 3, _ =>
    dsimp [monitorFieldPF]
    split_ifs with hlt
    · simp [monKappaPF, monKappaF_def, Formula.smulQ_def, Formula.sq_def, Formula.cube_def,
        Formula.sub_def, Formula.neg_def, Formula.posPartF_def, ParamFormula.smulQ,
        ParamFormula.sq, ParamFormula.cube, ParamFormula.sub, ParamFormula.neg,
        ParamFormula.posPartF, ParamFormula.constFixed]
    · simp only [ParamFormula.atNat_mul, ParamFormula.atNat_cube, ParamFormula.atNat_sub,
        ParamFormula.atNat_posPartF, ParamFormula.atNat_var]
      rw [atNat_realStepHPF]
      simp [monKappaPF, monKappaF_def, Formula.smulQ_def, Formula.sq_def, ParamFormula.smulQ,
        ParamFormula.sq, ParamFormula.constFixed]

lemma monitorOutputPF_atNat (k n : ℕ) :
    (monitorOutputPF k).atNat n = monitorOutputFormula k := by
  rw [monitorOutputFormula_def]
  simp [monitorOutputPF, monitorMuPF, monitorMuF_def, Formula.posPartF_def,
    Formula.sub_def, Formula.neg_def, Formula.smulQ_def, Formula.sq_def, ParamFormula.posPartF,
    ParamFormula.sub, ParamFormula.neg, ParamFormula.smulQ, ParamFormula.constFixed]

lemma isComputable_monitorFieldPF {k S : ℕ} (U : RegMachine k S)
    (idx : Fin (3 + 2 * (k + 3))) : (monitorFieldPF U idx).IsComputable := by
  have hK : (monKappaPF k).IsComputable :=
    ParamFormula.isComputable_smulQ _ (ParamFormula.isComputable_sq
      (ParamFormula.isComputable_add (ParamFormula.isComputable_constFixed 1)
        (ParamFormula.isComputable_sq (ParamFormula.isComputable_var _))))
  rcases idx with ⟨v, hj⟩
  match v, hj with
  | 0, _ => exact ParamFormula.isComputable_constFixed 1
  | 1, _ => exact ParamFormula.isComputable_neg (ParamFormula.isComputable_var _)
  | 2, _ => exact ParamFormula.isComputable_var _
  | j + 3, _ =>
    dsimp [monitorFieldPF]; split_ifs
    · exact ParamFormula.isComputable_mul
        (ParamFormula.isComputable_mul hK
          (ParamFormula.isComputable_posPartF
            (ParamFormula.isComputable_neg (ParamFormula.isComputable_var _))))
        (ParamFormula.isComputable_cube
          (ParamFormula.isComputable_sub (ParamFormula.isComputable_var _)
            (ParamFormula.isComputable_var _)))
    · exact ParamFormula.isComputable_mul
        (ParamFormula.isComputable_mul hK
          (ParamFormula.isComputable_posPartF (ParamFormula.isComputable_var _)))
        (ParamFormula.isComputable_cube
          (ParamFormula.isComputable_sub
            (isComputable_realStepHPF U (fun _ ↦ ParamFormula.isComputable_var _) _)
            (ParamFormula.isComputable_var _)))

lemma isComputable_monitorOutputPF (k : ℕ) : (monitorOutputPF k).IsComputable :=
  ParamFormula.isComputable_mul
    (ParamFormula.isComputable_mul
      (ParamFormula.isComputable_posPartF (ParamFormula.isComputable_sub
        (ParamFormula.isComputable_constFixed 1)
        (ParamFormula.isComputable_smulQ 2 (ParamFormula.isComputable_abs
          (ParamFormula.isComputable_sub
            (ParamFormula.isComputable_add
              (ParamFormula.isComputable_sq (ParamFormula.isComputable_var _))
              (ParamFormula.isComputable_sq (ParamFormula.isComputable_var _)))
            (ParamFormula.isComputable_constFixed 1))))))
      (ParamFormula.isComputable_posPartF (ParamFormula.isComputable_var _)))
    (ParamFormula.isComputable_bumpF
      (ParamFormula.isComputable_smulQ 4 (ParamFormula.isComputable_var _)))

end Papers.arxiv_2609_22058
