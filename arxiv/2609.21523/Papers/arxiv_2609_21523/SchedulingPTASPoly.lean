module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Katende, "What Must Survive? Exact
   Task-Information--State Frontiers Under Partial Task Revelation", arXiv:2609.21523 (v2),
   https://arxiv.org/abs/2609.21523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.BinaryNat
public import Papers.arxiv_2609_21523.SchedulingDiv
public import Papers.arxiv_2609_21523.SchedulingDP

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hochbaum--Shmoys PTAS Algorithm and Polynomial-Time Complexity

Defines the Hochbaum--Shmoys (1987) $(1 + 3/s)$-approximation scheduling algorithm
`ptasScheduleList` together with its candidate-makespan (`ptasL₀`, `ptasL₀_def`), large-job
bucketing, configuration assignment, and greedy small-job loop helpers, and proves that
`ptasScheduleList s` runs in polynomial time for every fixed integer parameter `s ≥ 3`
(`computableInPolyTime_ptasScheduleList`).

## Source correspondence

- `main.tex` (arXiv:2609.21523v2): polynomial-time complexity
  of the PTAS in Proposition 2.6 (`prop:ptas`, L239–257), eq. `eq:ptas` (L246–250).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21523

open Computability

section PolyComb

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma pnat {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} (n : ℕ) :
    ComputableInPolyTime ea unaryUnit (fun _ ↦ n) := pconst n
private lemma pbin {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} (n : ℕ) :
    ComputableInPolyTime ea encodeBinaryNat (fun _ ↦ n) := pconst n
private lemma padd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma psub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma peq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma paddB {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_binary
private lemma psubB {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_binary
private lemma pmulB {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_binary
private lemma pdivB {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_binary
private lemma pleB {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_binary
private lemma pltB {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_binary
private lemma peqB {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_binary
private lemma pgetD {α αΓ : Type} {ea : α → List αΓ}
    {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma pappend {α αΓ : Type} {ea : α → List αΓ}
    {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea id (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
private lemma natOfBitsPoly :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryNat natOfBits :=
  computableInPolyTime_stripTrailingFalse.reencode fun L ↦
    (stripTrailingFalse_eq_encodeBinaryNat L).symm
private lemma ptoBin {α αΓ : Type} {ea : α → List αΓ} {f : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) : ComputableInPolyTime ea encodeBinaryNat f :=
  hf.comp unaryToBinaryNat_poly

end PolyComb

/-! ### Section 1: PTAS Algorithm Definitions -/

section PTASAlgorithm

/-- Lower bound `L₀ = max(max_i g_i, ceil(sum g_i / K))` for candidate makespans. -/
def ptasL₀ (K : ℕ) (gs : List ℕ) : ℕ := max (gs.foldr max 0) ((gs.sum + K - 1) / K)

lemma ptasL₀_def (K : ℕ) (gs : List ℕ) :
    ptasL₀ K gs = max (gs.foldr max 0) ((gs.sum + K - 1) / K) := by rfl

/-- Candidate makespan threshold `D = ((s + r) * L₀) / s`. -/
def ptasCandD (s L₀ r : ℕ) : ℕ := ((s + r) * L₀) / s

lemma ptasCandD_def (s L₀ r : ℕ) : ptasCandD s L₀ r = ((s + r) * L₀) / s := by rfl

/-- Predicate distinguishing large jobs (`g_i > D / s`) from small jobs. -/
def ptasIsLarge (s D : ℕ) (gs : List ℕ) (i : ℕ) : Bool := decide (D < s * gs.getD i 0)

lemma ptasIsLarge_def (s D : ℕ) (gs : List ℕ) (i : ℕ) :
    ptasIsLarge s D gs i = decide (D < s * gs.getD i 0) := by rfl

/-- Rounded large-job bucket index `floor(s^2 * g_i / D) - s` in `0 .. ptasT s - 1`. -/
def ptasBucket (s D : ℕ) (gs : List ℕ) (i : ℕ) : ℕ := (s * s * gs.getD i 0) / D - s

lemma ptasBucket_def (s D : ℕ) (gs : List ℕ) (i : ℕ) :
    ptasBucket s D gs i = (s * s * gs.getD i 0) / D - s := by rfl

/-- Total count of large jobs of `gs` falling into bucket `t`. -/
def ptasTargetVec (s D : ℕ) (gs : List ℕ) (t : ℕ) : ℕ :=
  ((List.range gs.length).filter fun i ↦
    ptasIsLarge s D gs i && decide (ptasBucket s D gs i = t)).length

lemma ptasTargetVec_def (s D : ℕ) (gs : List ℕ) (t : ℕ) :
    ptasTargetVec s D gs t = ((List.range gs.length).filter fun i ↦
      ptasIsLarge s D gs i && decide (ptasBucket s D gs i = t)).length := by rfl

/-- Mixed-radix packed DP target index for the large-job bucket counts of `gs`. -/
def ptasTargetIdx (s D : ℕ) (gs : List ℕ) : ℕ :=
  packVec (gs.length + 1) (ptasTargetVec s D gs) (ptasT s)

lemma ptasTargetIdx_def (s D : ℕ) (gs : List ℕ) :
    ptasTargetIdx s D gs = packVec (gs.length + 1) (ptasTargetVec s D gs) (ptasT s) := by rfl

/-- Feasibility check for candidate threshold `ptasCandD s L₀ r` using precomputed DP `tbl`. -/
def ptasFeasibleWith (s m : ℕ) (tbl : List Bool) (K_eff : ℕ) (gs : List ℕ) (L₀ r : ℕ) : Bool :=
  tbl.getD (K_eff * (m + 1) ^ ptasT s + ptasTargetIdx s (ptasCandD s L₀ r) gs) false

lemma ptasFeasibleWith_def (s m : ℕ) (tbl : List Bool) (K_eff : ℕ) (gs : List ℕ) (L₀ r : ℕ) :
    ptasFeasibleWith s m tbl K_eff gs L₀ r =
      tbl.getD (K_eff * (m + 1) ^ ptasT s + ptasTargetIdx s (ptasCandD s L₀ r) gs) false := by
  rfl

/-- Smallest `r ≤ s` for which `ptasFeasibleWith` returns `true` (bounded by `s`). -/
def ptasChooseR (s m : ℕ) (tbl : List Bool) (K_eff : ℕ) (gs : List ℕ) (L₀ : ℕ) : ℕ :=
  ((List.range s).filter fun r ↦
    !((List.range (r + 1)).any fun r' ↦ ptasFeasibleWith s m tbl K_eff gs L₀ r')).length

lemma ptasChooseR_def (s m : ℕ) (tbl : List Bool) (K_eff : ℕ) (gs : List ℕ) (L₀ : ℕ) :
    ptasChooseR s m tbl K_eff gs L₀ = ((List.range s).filter fun r ↦
      !((List.range (r + 1)).any fun r' ↦ ptasFeasibleWith s m tbl K_eff gs L₀ r')).length := by
  rfl

/-- Occurrence index of large job `i` among large jobs sharing its bucket `ptasBucket s D gs i`. -/
def ptasLargeOcc (s D : ℕ) (gs : List ℕ) (i : ℕ) : ℕ :=
  ((List.range i).filter fun i' ↦
    ptasIsLarge s D gs i' && decide (ptasBucket s D gs i' = ptasBucket s D gs i)).length

lemma ptasLargeOcc_def (s D : ℕ) (gs : List ℕ) (i : ℕ) :
    ptasLargeOcc s D gs i = ((List.range i).filter fun i' ↦
      ptasIsLarge s D gs i' && decide (ptasBucket s D gs i' = ptasBucket s D gs i)).length := by
  rfl

/-- Machine index assigned to the `occ`-th large job in bucket `t` given configuration list
`cfgs`. -/
def ptasMachOfLarge (s K : ℕ) (cfgs : List ℕ) (t occ : ℕ) : ℕ :=
  ((List.range K).filter fun j ↦
    decide (((List.range (j + 1)).map fun j' ↦ cfgEntry s (cfgs.getD j' 0) t).sum ≤ occ)).length

lemma ptasMachOfLarge_def (s K : ℕ) (cfgs : List ℕ) (t occ : ℕ) :
    ptasMachOfLarge s K cfgs t occ = ((List.range K).filter fun j ↦
      decide (((List.range (j + 1)).map fun j' ↦
        cfgEntry s (cfgs.getD j' 0) t).sum ≤ occ)).length := by
  rfl

/-- Initial list assigning all large jobs to machines according to `cfgs` (small jobs get `0`). -/
def ptasLargeAssign (s K D : ℕ) (gs cfgs : List ℕ) : List ℕ :=
  (List.range gs.length).map fun i ↦
    if ptasIsLarge s D gs i then
      ptasMachOfLarge s K cfgs (ptasBucket s D gs i) (ptasLargeOcc s D gs i)
    else 0

lemma ptasLargeAssign_def (s K D : ℕ) (gs cfgs : List ℕ) :
    ptasLargeAssign s K D gs cfgs = (List.range gs.length).map fun i ↦
      if ptasIsLarge s D gs i then
        ptasMachOfLarge s K cfgs (ptasBucket s D gs i) (ptasLargeOcc s D gs i)
      else 0 := by
  rfl

/-- Machine loads accumulated from the large-job assignment `largeAss`. -/
def ptasInitLoads (s K D : ℕ) (gs largeAss : List ℕ) : List ℕ :=
  (List.range K).map fun j ↦
    ((List.range gs.length).map fun i ↦
      if ptasIsLarge s D gs i && decide (largeAss.getD i 0 = j) then gs.getD i 0 else 0).sum

lemma ptasInitLoads_def (s K D : ℕ) (gs largeAss : List ℕ) :
    ptasInitLoads s K D gs largeAss = (List.range K).map fun j ↦
      ((List.range gs.length).map fun i ↦
        if ptasIsLarge s D gs i && decide (largeAss.getD i 0 = j) then gs.getD i 0 else 0).sum := by
  rfl

/-- Greedy assignment loop extending `largeAss` by placing each small job `< k` on a minimum-load
machine. -/
def ptasGreedyLoop (s K D : ℕ) (gs largeAss : List ℕ) : ℕ → List ℕ × List ℕ
  | 0 => (ptasInitLoads s K D gs largeAss, largeAss)
  | i + 1 =>
    let st := ptasGreedyLoop s K D gs largeAss i
    if ptasIsLarge s D gs i then st
    else
      let j₀ := minLoadListAux st.1 K
      (st.1.set j₀ (st.1.getD j₀ 0 + gs.getD i 0), st.2.set i j₀)

lemma ptasGreedyLoop_zero (s K D : ℕ) (gs largeAss : List ℕ) :
    ptasGreedyLoop s K D gs largeAss 0 = (ptasInitLoads s K D gs largeAss, largeAss) := by rfl

lemma ptasGreedyLoop_succ (s K D : ℕ) (gs largeAss : List ℕ) (i : ℕ) :
    ptasGreedyLoop s K D gs largeAss (i + 1) =
      let st := ptasGreedyLoop s K D gs largeAss i
      if ptasIsLarge s D gs i then st
      else
        let j₀ := minLoadListAux st.1 K
        (st.1.set j₀ (st.1.getD j₀ 0 + gs.getD i 0), st.2.set i j₀) := by
  rfl

/-- Hochbaum--Shmoys (1987) $(1 + 3/s)$-approximation scheduling algorithm on job-size list `gs`
and machine budget `K`. Returns a list of machine indices of length `gs.length`. -/
def ptasScheduleList (s K : ℕ) (gs : List ℕ) : List ℕ :=
  if K = 0 ∨ gs.length = 0 then List.replicate gs.length 0
  else if gs.length ≤ K then List.range gs.length
  else if gs.sum = 0 then List.replicate gs.length 0
  else
    let m := gs.length
    let K_eff := ptasCountLtBin m K
    let L₀ := ptasL₀ K gs
    let tbl := dpTables s m K_eff
    let r := ptasChooseR s m tbl K_eff gs L₀
    let D := ptasCandD s L₀ r
    let cfgs := dpConfigs s m (ptasTargetIdx s D gs) K_eff
    let largeAss := ptasLargeAssign s K_eff D gs cfgs
    (ptasGreedyLoop s K_eff D gs largeAss m).2

lemma ptasScheduleList_def (s K : ℕ) (gs : List ℕ) :
    ptasScheduleList s K gs =
      if K = 0 ∨ gs.length = 0 then List.replicate gs.length 0
      else if gs.length ≤ K then List.range gs.length
      else if gs.sum = 0 then List.replicate gs.length 0
      else
        let m := gs.length
        let K_eff := ptasCountLtBin m K
        let L₀ := ptasL₀ K gs
        let tbl := dpTables s m K_eff
        let r := ptasChooseR s m tbl K_eff gs L₀
        let D := ptasCandD s L₀ r
        let cfgs := dpConfigs s m (ptasTargetIdx s D gs) K_eff
        let largeAss := ptasLargeAssign s K_eff D gs cfgs
        (ptasGreedyLoop s K_eff D gs largeAss m).2 := by
  rfl

end PTASAlgorithm

/-! ### Section 2: Polynomial-Time Complexity of `ptasScheduleList` -/

section PTASPolyTime

private lemma ptasL₀_poly :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNatList) encodeBinaryNat
      (fun p ↦ ptasL₀ p.1 p.2) := by
  let enc := encodeProdList encodeBinaryNat encodeBinaryNatList
  have hmax : ComputableInPolyTime enc encodeBinaryNat (fun p : ℕ × List ℕ ↦ p.2.foldr max 0) :=
    psnd.comp maxList_poly
  have hsum : ComputableInPolyTime enc encodeBinaryNat (fun p : ℕ × List ℕ ↦ p.2.sum) :=
    psnd.comp computableInPolyTime_sum_binaryNatList
  have hceil : ComputableInPolyTime enc encodeBinaryNat
      (fun p : ℕ × List ℕ ↦ (p.2.sum + p.1 - 1) / p.1) :=
    pdivB (psubB (paddB hsum pfst) (pbin 1)) pfst
  refine (ComputableInPolyTime.ite (pleB hmax hceil) hceil hmax).of_eq fun ⟨K, gs⟩ ↦ ?_
  dsimp only [ptasL₀]; split_ifs with h
  · rw [max_eq_right (decide_eq_true_eq.mp h)]
  · rw [max_eq_left (Nat.le_of_not_ge (fun hle ↦ h (decide_eq_true hle)))]

private lemma ptasCandD_poly (s : ℕ) :
    ComputableInPolyTime (encodeProdList encodeBinaryNat unaryUnit) encodeBinaryNat
      (fun q ↦ ptasCandD s q.1 q.2) :=
  pdivB (pmulB (paddB (pbin s) (ptoBin psnd)) pfst) (pbin s)

private lemma ptasIsLarge_poly (s : ℕ) :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeBinaryNat encodeBinaryNatList) unaryUnit) encodeBool
      (fun q ↦ ptasIsLarge s q.1.1 q.1.2 q.2) :=
  pltB (pfst.comp pfst)
    (pmulB (pbin s) (((pfst.comp psnd).prodMk psnd).comp computableInPolyTime_getD_binaryNatList))

private lemma ptasBucket_poly (s : ℕ) :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeBinaryNat encodeBinaryNatList) unaryUnit)
      encodeBinaryNat (fun q ↦ ptasBucket s q.1.1 q.1.2 q.2) :=
  psubB (pdivB (pmulB (pbin (s * s))
    (((pfst.comp psnd).prodMk psnd).comp computableInPolyTime_getD_binaryNatList))
    (pfst.comp pfst)) (pbin s)

private lemma ptasTargetVec_poly (s : ℕ) :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeBinaryNat encodeBinaryNatList) unaryUnit) unaryUnit
      (fun q ↦ ptasTargetVec s q.1.1 q.1.2 q.2) := by
  let enc := encodeProdList (encodeProdList encodeBinaryNat encodeBinaryNatList) unaryUnit
  have hm : ComputableInPolyTime enc unaryUnit (fun q : (ℕ × List ℕ) × ℕ ↦ q.1.2.length) :=
    (pfst.comp psnd).comp computableInPolyTime_length_binaryNatList
  have harg : ComputableInPolyTime (encodeProdList enc unaryUnit) enc (fun q ↦ (q.1.1, q.2)) :=
    (pfst.comp pfst).prodMk psnd
  exact (hm.count_lt ((harg.comp (ptasIsLarge_poly s)).and
    (peqB (harg.comp (ptasBucket_poly s)) (ptoBin (pfst.comp psnd))))).of_eq fun _ ↦ rfl

private lemma ptasTargetIdx_poly (s : ℕ) :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNatList) unaryUnit
      (fun q ↦ ptasTargetIdx s q.1 q.2) := by
  let enc := encodeProdList encodeBinaryNat encodeBinaryNatList
  have hm : ComputableInPolyTime enc unaryUnit (fun q : ℕ × List ℕ ↦ q.2.length) :=
    psnd.comp computableInPolyTime_length_binaryNatList
  exact packVec_poly (padd hm (pnat 1)) (ptasTargetVec_poly s) (ptasT s)

private lemma ptasChooseR_poly (s : ℕ) :
    ComputableInPolyTime
      (encodeProdList (encodeProdList id unaryUnit)
        (encodeProdList encodeBinaryNatList encodeBinaryNat)) unaryUnit
      (fun x ↦ ptasChooseR s x.2.1.length x.1.1 x.1.2 x.2.1 x.2.2) := by
  let eid := (id : List Bool → List Bool)
  let encX := encodeProdList (encodeProdList eid unaryUnit)
    (encodeProdList encodeBinaryNatList encodeBinaryNat)
  let encR := encodeProdList encX unaryUnit
  let encR' := encodeProdList encR unaryUnit
  have hm : ComputableInPolyTime encR' unaryUnit (fun z ↦ z.1.1.2.1.length) :=
    (pfst.comp (pfst.comp (psnd.comp pfst))).comp computableInPolyTime_length_binaryNatList
  have hD : ComputableInPolyTime encR' encodeBinaryNat
      (fun z ↦ ptasCandD s z.1.1.2.2 z.2) :=
    ((pfst.comp (pfst.comp (psnd.comp psnd))).prodMk psnd).comp (ptasCandD_poly s)
  have hTidx : ComputableInPolyTime encR' unaryUnit
      (fun z ↦ ptasTargetIdx s (ptasCandD s z.1.1.2.2 z.2) z.1.1.2.1) :=
    (hD.prodMk (pfst.comp (pfst.comp (psnd.comp pfst)))).comp (ptasTargetIdx_poly s)
  have htab : ComputableInPolyTime encR' unaryUnit (fun z ↦ (z.1.1.2.1.length + 1) ^ ptasT s) :=
    (padd hm (pnat 1)).comp (pow_const_poly (ptasT s))
  have hpos : ComputableInPolyTime encR' unaryUnit
      (fun z ↦ z.1.1.1.2 * (z.1.1.2.1.length + 1) ^ ptasT s +
        ptasTargetIdx s (ptasCandD s z.1.1.2.2 z.2) z.1.1.2.1) :=
    padd (pmul (pfst.comp (pfst.comp (pfst.comp psnd))) htab) hTidx
  have hfeas : ComputableInPolyTime encR' encodeBool
      (fun z ↦ ptasFeasibleWith s z.1.1.2.1.length z.1.1.1.1 z.1.1.1.2 z.1.1.2.1 z.1.1.2.2 z.2) :=
    pgetD (pfst.comp (pfst.comp (pfst.comp pfst))) hpos
  have hany : ComputableInPolyTime encR encodeBool
      (fun y ↦ !((List.range (y.2 + 1)).any fun r' ↦
        ptasFeasibleWith s y.1.2.1.length y.1.1.1 y.1.1.2 y.1.2.1 y.1.2.2 r')) :=
    ((padd psnd (pnat 1)).exists_lt hfeas).not
  exact ((pnat s).count_lt hany).of_eq fun _ ↦ rfl

private lemma ptasLargeOcc_poly (s : ℕ) :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeBinaryNat encodeBinaryNatList) unaryUnit) unaryUnit
      (fun q ↦ ptasLargeOcc s q.1.1 q.1.2 q.2) := by
  let enc := encodeProdList (encodeProdList encodeBinaryNat encodeBinaryNatList) unaryUnit
  let encP := encodeProdList enc unaryUnit
  have h1 : ComputableInPolyTime encP encodeBool (fun z ↦ ptasIsLarge s z.1.1.1 z.1.1.2 z.2) :=
    ((pfst.comp pfst).prodMk psnd).comp (ptasIsLarge_poly s)
  have h2 : ComputableInPolyTime encP encodeBool
      (fun z ↦ decide (ptasBucket s z.1.1.1 z.1.1.2 z.2 = ptasBucket s z.1.1.1 z.1.1.2 z.1.2)) :=
    peqB (((pfst.comp pfst).prodMk psnd).comp (ptasBucket_poly s))
      (((pfst.comp pfst).prodMk (pfst.comp psnd)).comp (ptasBucket_poly s))
  exact (psnd.count_lt (h1.and h2)).of_eq fun _ ↦ rfl

private lemma ptasMachOfLarge_poly (s : ℕ) (hs : 1 ≤ s) :
    ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit encodeBinaryNatList)
        (encodeProdList encodeBinaryNat unaryUnit)) unaryUnit
      (fun x ↦ ptasMachOfLarge s x.1.1 x.1.2 x.2.1 x.2.2) := by
  let encX := encodeProdList (encodeProdList unaryUnit encodeBinaryNatList)
    (encodeProdList encodeBinaryNat unaryUnit)
  let encJ := encodeProdList encX unaryUnit
  let encJ' := encodeProdList encJ unaryUnit
  have hgetC : ComputableInPolyTime encJ' encodeBinaryNat (fun z ↦ z.1.1.1.2.getD z.2 0) :=
    ((pfst.comp (pfst.comp (pfst.comp psnd))).prodMk psnd).comp
      computableInPolyTime_getD_binaryNatList
  have hcClamp : ComputableInPolyTime encJ' unaryUnit
      (fun z ↦ ptasCountLtBin (validConfigs s).length (z.1.1.1.2.getD z.2 0)) :=
    ptasCountLtBin_poly (pnat (validConfigs s).length) hgetC
  have htClamp : ComputableInPolyTime encJ' unaryUnit
      (fun z ↦ ptasCountLtBin (ptasT s) z.1.1.2.1) :=
    ptasCountLtBin_poly (pnat (ptasT s)) (pfst.comp (pfst.comp (psnd.comp pfst)))
  have hcfg : ComputableInPolyTime encJ' encodeBinaryNat
      (fun z ↦ cfgEntry s (z.1.1.1.2.getD z.2 0) z.1.1.2.1) :=
    (ptoBin ((hcClamp.prodMk htClamp).comp (cfgEntry_poly s hs))).of_eq
      fun _ ↦ (cfgEntry_eq_clamped hs).symm
  have hsum : ComputableInPolyTime encJ encodeBinaryNat
      (fun y ↦ ((List.range (y.2 + 1)).map fun j' ↦ cfgEntry s (y.1.1.2.getD j' 0) y.1.2.1).sum) :=
    ((padd psnd (pnat 1)).build_binaryNatList hcfg).comp computableInPolyTime_sum_binaryNatList
  exact ((pfst.comp pfst).count_lt
    (pleB hsum (ptoBin (pfst.comp (psnd.comp psnd))))).of_eq fun _ ↦ rfl

private lemma ptasLargeAssign_poly (s : ℕ) (hs : 1 ≤ s) :
    ComputableInPolyTime
      (encodeProdList unaryUnit
        (encodeProdList (encodeProdList encodeBinaryNat encodeBinaryNatList) encodeBinaryNatList))
      encodeBinaryNatList (fun x ↦ ptasLargeAssign s x.1 x.2.1.1 x.2.1.2 x.2.2) := by
  let encX := encodeProdList unaryUnit
    (encodeProdList (encodeProdList encodeBinaryNat encodeBinaryNatList) encodeBinaryNatList)
  let encI := encodeProdList encX unaryUnit
  have hm : ComputableInPolyTime encX unaryUnit
      (fun x : ℕ × ((ℕ × List ℕ) × List ℕ) ↦ x.2.1.2.length) :=
    (psnd.comp (pfst.comp psnd)).comp computableInPolyTime_length_binaryNatList
  have hdgsi : ComputableInPolyTime encI
      (encodeProdList (encodeProdList encodeBinaryNat encodeBinaryNatList) unaryUnit)
      (fun q ↦ (q.1.2.1, q.2)) :=
    (pfst.comp (psnd.comp pfst)).prodMk psnd
  have hmach := ((((pfst.comp pfst).prodMk (pfst.comp (psnd.comp psnd))).prodMk
    ((hdgsi.comp (ptasBucket_poly s)).prodMk (hdgsi.comp (ptasLargeOcc_poly s))))).comp
    (ptasMachOfLarge_poly s hs)
  exact (hm.build_binaryNatList
    (ComputableInPolyTime.ite (hdgsi.comp (ptasIsLarge_poly s)) (ptoBin hmach) (pbin 0))).of_eq
      fun _ ↦ rfl

private lemma ptasInitLoads_poly (s : ℕ) :
    ComputableInPolyTime
      (encodeProdList unaryUnit
        (encodeProdList (encodeProdList encodeBinaryNat encodeBinaryNatList) encodeBinaryNatList))
      encodeBinaryNatList (fun x ↦ ptasInitLoads s x.1 x.2.1.1 x.2.1.2 x.2.2) := by
  let encX := encodeProdList unaryUnit
    (encodeProdList (encodeProdList encodeBinaryNat encodeBinaryNatList) encodeBinaryNatList)
  let encJ := encodeProdList encX unaryUnit
  let encI := encodeProdList encJ unaryUnit
  have hlen : ComputableInPolyTime encJ unaryUnit
      (fun y : (ℕ × ((ℕ × List ℕ) × List ℕ)) × ℕ ↦ y.1.2.1.2.length) :=
    (pfst.comp (psnd.comp (pfst.comp psnd))).comp computableInPolyTime_length_binaryNatList
  have hlarge : ComputableInPolyTime encI encodeBool
      (fun z ↦ ptasIsLarge s z.1.1.2.1.1 z.1.1.2.1.2 z.2) :=
    ((pfst.comp (pfst.comp (psnd.comp pfst))).prodMk psnd).comp (ptasIsLarge_poly s)
  have hass : ComputableInPolyTime encI encodeBinaryNat (fun z ↦ z.1.1.2.2.getD z.2 0) :=
    ((pfst.comp (pfst.comp (psnd.comp psnd))).prodMk psnd).comp
      computableInPolyTime_getD_binaryNatList
  have hcond := hlarge.and (peqB hass (ptoBin (pfst.comp psnd)))
  have hval : ComputableInPolyTime encI encodeBinaryNat (fun z ↦ z.1.1.2.1.2.getD z.2 0) :=
    ((pfst.comp (pfst.comp (psnd.comp (pfst.comp psnd)))).prodMk psnd).comp
      computableInPolyTime_getD_binaryNatList
  have hsum : ComputableInPolyTime encJ encodeBinaryNat
      (fun y ↦ ((List.range y.1.2.1.2.length).map fun i ↦
        if ptasIsLarge s y.1.2.1.1 y.1.2.1.2 i && decide (y.1.2.2.getD i 0 = y.2) then
          y.1.2.1.2.getD i 0 else 0).sum) :=
    (hlen.build_binaryNatList (ComputableInPolyTime.ite hcond hval (pbin 0))).comp
      computableInPolyTime_sum_binaryNatList
  exact (pfst.build_binaryNatList hsum).of_eq fun _ ↦ rfl

lemma ptasGreedyLoop_lengths (s K D : ℕ) (gs largeAss : List ℕ)
    (hlen : largeAss.length = gs.length) :
    ∀ k, (ptasGreedyLoop s K D gs largeAss k).1.length = K ∧
      (ptasGreedyLoop s K D gs largeAss k).2.length = gs.length
  | 0 => ⟨by simp [ptasGreedyLoop, ptasInitLoads], hlen⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := ptasGreedyLoop_lengths s K D gs largeAss hlen k
    simp only [ptasGreedyLoop]; split_ifs <;> simp [h1, h2]

private lemma ptasGreedyLoop_bounds (s K D : ℕ) (gs largeAss : List ℕ)
    (hlen : largeAss.length = gs.length) (hsmall : ∀ i < gs.length, largeAss.getD i 0 ≤ K) :
    ∀ k ≤ gs.length,
      (ptasGreedyLoop s K D gs largeAss k).1.length = K ∧
      (ptasGreedyLoop s K D gs largeAss k).2.length = gs.length ∧
      (∀ j < K, (ptasGreedyLoop s K D gs largeAss k).1.getD j 0 ≤ gs.sum + (gs.take k).sum) ∧
      (∀ i < gs.length, (ptasGreedyLoop s K D gs largeAss k).2.getD i 0 ≤ K) := by
  intro k hk; induction k with
  | zero =>
    simp only [ptasGreedyLoop, List.take_zero, List.sum_nil, add_zero]
    refine ⟨by simp [ptasInitLoads], hlen, fun j hj ↦ ?_, hsmall⟩
    dsimp only [ptasInitLoads]
    have hget : ((List.range K).map fun j ↦ ((List.range gs.length).map fun i ↦
        if ptasIsLarge s D gs i && decide (largeAss.getD i 0 = j) then gs.getD i 0 else 0).sum).getD
        j 0 = ((List.range gs.length).map fun i ↦
          if ptasIsLarge s D gs i && decide (largeAss.getD i 0 = j)
          then gs.getD i 0 else 0).sum := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hj]), Option.getD_some,
        List.getElem_map, List.getElem_range]
    rw [hget]
    have hle : ∀ L : List ℕ, ((List.range L.length).map fun i ↦
        if ptasIsLarge s D gs i && decide (largeAss.getD i 0 = j) then L.getD i 0 else 0).sum ≤
        ((List.range L.length).map fun i ↦ L.getD i 0).sum := fun L ↦ by
      have : ∀ (k : ℕ) (f g : ℕ → ℕ), (∀ i, f i ≤ g i) →
          ((List.range k).map f).sum ≤ ((List.range k).map g).sum := fun k f g hfg ↦ by
        induction k with | zero => simp | succ k ihk =>
          simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.sum_append,
            List.sum_cons, List.sum_nil, add_zero]
          exact Nat.add_le_add ihk (hfg k)
      exact this _ _ _ fun i ↦ by split_ifs <;> omega
    have hsum : ∀ L : List ℕ, ((List.range L.length).map fun i ↦ L.getD i 0).sum = L.sum := by
      intro L; induction L with | nil => simp | cons a L ihL =>
        rw [List.length_cons, range_succ_cons]
        simp only [List.map_cons, List.map_map, List.sum_cons, List.getD_cons_zero,
          Function.comp_def, List.getD_cons_succ, ihL]
    exact (hle gs).trans_eq (hsum gs)
  | succ k ih =>
    obtain ⟨hl1, hl2, hsum1, hle2⟩ := ih (by omega)
    simp only [ptasGreedyLoop]
    split_ifs with hL
    · refine ⟨hl1, hl2, fun j hj ↦ (hsum1 j hj).trans ?_, hle2⟩
      rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.sum_append]
      omega
    · set st := ptasGreedyLoop s K D gs largeAss k
      set j₀ := minLoadListAux st.1 K
      have hj₀_le : j₀ ≤ K := minLoadListAux_le st.1 K
      have htake : (gs.take (k + 1)).sum = (gs.take k).sum + gs.getD k 0 := by
        rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.sum_append,
          List.sum_cons, List.sum_nil, add_zero, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hk, Option.getD_some]
      refine ⟨by simp [hl1], by simp [hl2], fun j hj ↦ ?_, fun i hi ↦ ?_⟩
      · have hj₀_lt : j₀ < K := minLoadListAux_lt st.1 K (by omega)
        rw [getD_set_eq _ _ _ _ (by rw [hl1]; exact hj₀_lt), htake, ← add_assoc]
        split_ifs with hjj
        · exact Nat.add_le_add (hsum1 j₀ hj₀_lt) le_rfl
        · exact (hsum1 j hj).trans (Nat.le_add_right _ _)
      · rw [getD_set_eq _ _ _ _ (by rw [hl2]; exact hk)]; split_ifs
        · exact hj₀_le
        · exact hle2 i hi

private lemma ptasGreedyLoop_snd_getD (s K D : ℕ) (gs largeAss : List ℕ)
    (hlen : largeAss.length = gs.length) :
    ∀ k ≤ gs.length, ∀ i < gs.length,
      (ptasGreedyLoop s K D gs largeAss k).2.getD i 0 =
        if k ≤ i ∨ ptasIsLarge s D gs i then largeAss.getD i 0
        else minLoadListAux (ptasGreedyLoop s K D gs largeAss i).1 K
  | 0, _, i, _ => by simp [ptasGreedyLoop]
  | k + 1, hk, i, hi => by
    have ih := ptasGreedyLoop_snd_getD s K D gs largeAss hlen k (by omega) i hi
    have hl2 : (ptasGreedyLoop s K D gs largeAss k).2.length = gs.length :=
      (ptasGreedyLoop_lengths s K D gs largeAss hlen k).2
    simp only [ptasGreedyLoop]
    by_cases hL : ptasIsLarge s D gs k = true
    · simp only [hL, ↓reduceIte, ih]
      by_cases hki : k = i
      · subst hki; simp [hL]
      · have hle : (k + 1 ≤ i) ↔ (k ≤ i) := by omega
        simp only [hle]
    · simp only [hL, Bool.false_eq_true, ↓reduceIte]
      rw [getD_set_eq _ _ _ _ (by rw [hl2]; exact hk)]
      by_cases hki : k = i
      · subst hki; simp [hL]
      · rw [ih]; simp [hki, show (k + 1 ≤ i) ↔ (k ≤ i) from by omega]

private lemma ptasGreedyLoop_poly (s : ℕ) :
    ∃ f : (ℕ × ((ℕ × List ℕ) × List ℕ)) → List ℕ,
      ComputableInPolyTime
        (encodeProdList unaryUnit
          (encodeProdList (encodeProdList encodeBinaryNat encodeBinaryNatList) encodeBinaryNatList))
        encodeBinaryNatList f ∧
        ∀ K D gs largeAss, K ≤ gs.length → largeAss.length = gs.length →
          (∀ i < gs.length, largeAss.getD i 0 ≤ K) →
          f (K, (D, gs), largeAss) = (ptasGreedyLoop s K D gs largeAss gs.length).2 := by
  let eid := (id : List Bool → List Bool)
  let encX := encodeProdList unaryUnit
    (encodeProdList (encodeProdList encodeBinaryNat encodeBinaryNatList) encodeBinaryNatList)
  let encS := encodeProdList (encodeProdList encX unaryUnit) eid
  let bLoad (gs : List ℕ) := (encodeBinaryNatList gs).length
  let init : (ℕ × ((ℕ × List ℕ) × List ℕ)) → List Bool := fun x ↦
    padList (bLoad x.2.1.2) (ptasInitLoads s x.1 x.2.1.1 x.2.1.2 x.2.2)
  let step : ((ℕ × ((ℕ × List ℕ) × List ℕ)) × ℕ) × List Bool → List Bool := fun q ↦
    let K := q.1.1.1; let D := q.1.1.2.1.1; let gs := q.1.1.2.1.2; let largeAss := q.1.1.2.2
    let i := q.1.2; let bl := bLoad gs; let m := gs.length
    let loadsBits := sliceBits q.2 0 (K * bl)
    let assBits := sliceBits q.2 (K * bl) (i * m)
    let j₀ := if K ≤ m ∧ 1 ≤ m then minLoadBitsAux bl m loadsBits K else 0
    let newLoad := natOfBits (sliceBits loadsBits (j₀ * bl) bl) + gs.getD i 0
    let loads' := if ptasIsLarge s D gs i then loadsBits else
      (List.range K).flatMap fun j ↦
        if j = j₀ then padBits bl newLoad else sliceBits loadsBits (j * bl) bl
    let mach_i := if ptasIsLarge s D gs i then largeAss.getD i 0 else j₀
    loads' ++ assBits ++ padBits m mach_i
  have hm0 : ComputableInPolyTime encX unaryUnit (fun x ↦ x.2.1.2.length) :=
    (psnd.comp (pfst.comp psnd)).comp computableInPolyTime_length_binaryNatList
  have hbl0 : ComputableInPolyTime encX unaryUnit (fun x ↦ bLoad x.2.1.2) :=
    (psnd.comp (pfst.comp psnd)).comp (computableInPolyTime_length encodeBinaryNatList)
  have hinitLoads : ComputableInPolyTime encX encodeBinaryNatList
      (fun x ↦ ptasInitLoads s x.1 x.2.1.1 x.2.1.2 x.2.2) := ptasInitLoads_poly s
  have hinit : ComputableInPolyTime encX eid init := by
    refine (pfst.build_flatMap_bool (((pfst.comp hbl0).prodMk
      (((pfst.comp hinitLoads).prodMk psnd).comp computableInPolyTime_getD_binaryNatList)).comp
        padBits_poly)).of_eq fun x ↦ ?_
    have hK_len : (ptasInitLoads s x.1 x.2.1.1 x.2.1.2 x.2.2).length = x.1 := by
      simp [ptasInitLoads]
    dsimp only [Function.comp_apply, init]
    rw [padList_eq_range_flatMap, hK_len]
  have hKS : ComputableInPolyTime encS unaryUnit (fun q ↦ q.1.1.1) := pfst.comp (pfst.comp pfst)
  have hmS : ComputableInPolyTime encS unaryUnit (fun q ↦ q.1.1.2.1.2.length) :=
    (pfst.comp pfst).comp hm0
  have hblS : ComputableInPolyTime encS unaryUnit (fun q ↦ bLoad q.1.1.2.1.2) :=
    (pfst.comp pfst).comp hbl0
  have hlBits : ComputableInPolyTime encS eid
      (fun q ↦ sliceBits q.2 0 (q.1.1.1 * bLoad q.1.1.2.1.2)) :=
    sliceBits_poly psnd (pnat 0) (pmul hKS hblS)
  have haBits : ComputableInPolyTime encS eid
      (fun q ↦ sliceBits q.2 (q.1.1.1 * bLoad q.1.1.2.1.2) (q.1.2 * q.1.1.2.1.2.length)) :=
    sliceBits_poly psnd (pmul hKS hblS) (pmul (pfst.comp psnd) hmS)
  have hj₀ : ComputableInPolyTime encS unaryUnit
      (fun q ↦ if q.1.1.1 ≤ q.1.1.2.1.2.length ∧ 1 ≤ q.1.1.2.1.2.length then
        minLoadBitsAux (bLoad q.1.1.2.1.2) q.1.1.2.1.2.length
          (sliceBits q.2 0 (q.1.1.1 * bLoad q.1.1.2.1.2)) q.1.1.1 else 0) :=
    (((hKS.prodMk hblS).prodMk (hmS.prodMk hlBits)).comp minLoadBitsAux_poly).of_eq fun _ ↦ rfl
  have hlargeS : ComputableInPolyTime encS encodeBool
      (fun q ↦ ptasIsLarge s q.1.1.2.1.1 q.1.1.2.1.2 q.1.2) :=
    ((pfst.comp (pfst.comp (psnd.comp pfst))).prodMk (pfst.comp psnd)).comp (ptasIsLarge_poly s)
  have hgs_i : ComputableInPolyTime encS encodeBinaryNat (fun q ↦ q.1.1.2.1.2.getD q.1.2 0) :=
    ((pfst.comp (pfst.comp (psnd.comp (pfst.comp psnd)))).prodMk (pfst.comp psnd)).comp
      computableInPolyTime_getD_binaryNatList
  have hass_i : ComputableInPolyTime encS encodeBinaryNat (fun q ↦ q.1.1.2.2.getD q.1.2 0) :=
    ((pfst.comp (pfst.comp (psnd.comp psnd))).prodMk (pfst.comp psnd)).comp
      computableInPolyTime_getD_binaryNatList
  have hnewLoad := paddB ((sliceBits_poly hlBits (pmul hj₀ hblS) hblS).comp natOfBitsPoly) hgs_i
  have hloads' := ComputableInPolyTime.ite hlargeS hlBits
    (hKS.build_flatMap_bool (ComputableInPolyTime.ite (peq psnd (pfst.comp hj₀))
      (((pfst.comp hblS).prodMk (pfst.comp hnewLoad)).comp padBits_poly)
      (sliceBits_poly (pfst.comp hlBits) (pmul psnd (pfst.comp hblS)) (pfst.comp hblS))))
  have hmach_i := ComputableInPolyTime.ite hlargeS hass_i (ptoBin hj₀)
  have hstep : ComputableInPolyTime encS eid step :=
    (pappend (pappend hloads' haBits) ((hmS.prodMk hmach_i).comp padBits_poly)).of_eq fun q ↦ by
      simp only [step, Function.comp_apply, decide_eq_true_eq]
  have hflat_len : ∀ (K w : ℕ) (f : ℕ → List Bool), (∀ j < K, (f j).length = w) →
      ((List.range K).flatMap f).length = K * w := fun K w f hf ↦ by
    induction K with | zero => simp | succ K ihK =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append, ihK (fun j hj ↦ hf j (by omega)),
        hf K (Nat.lt_succ_self K), Nat.succ_mul]
  have hlen : ∀ x k,
      (iterUnary step init x k).length = x.1 * bLoad x.2.1.2 + k * x.2.1.2.length := by
    intro x k; induction k with
    | zero =>
      rw [iterUnary_zero]; dsimp only [init]
      rw [padList_length]; simp [ptasInitLoads]
    | succ k _ =>
      rw [iterUnary_succ]; dsimp only [step]
      rw [List.length_append, List.length_append, sliceBits_length, padBits_length]
      by_cases hL : ptasIsLarge s x.2.1.1 x.2.1.2 k = true
      · simp only [hL, ↓reduceIte, sliceBits_length, Nat.succ_mul]; omega
      · simp only [hL, Bool.false_eq_true, ↓reduceIte]
        rw [hflat_len x.1 (bLoad x.2.1.2) _ fun j _ ↦ by
          split_ifs <;> simp [padBits_length, sliceBits_length], Nat.succ_mul]; omega
  have hiter : ComputableInPolyTime encX eid (fun x ↦ iterUnary step init x x.2.1.2.length) :=
    hm0.iterate_unary hinit hstep (Polynomial.C 2 * Polynomial.X ^ 2) fun x j hj ↦ by
      rw [hlen x j]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      have hK_le : x.1 ≤ (encX x).length := by
        simp only [encX, length_encodeProdList, length_unaryUnit]; omega
      have hbl_le : bLoad x.2.1.2 ≤ (encX x).length := by
        simp only [encX, bLoad, length_encodeProdList]; omega
      have hm_le : x.2.1.2.length ≤ (encX x).length :=
        (list_length_le_encodeBinaryNatList x.2.1.2).trans hbl_le
      have h1 : x.1 * bLoad x.2.1.2 ≤ (encX x).length * (encX x).length :=
        Nat.mul_le_mul hK_le hbl_le
      have h2 : j * x.2.1.2.length ≤ (encX x).length * (encX x).length :=
        Nat.mul_le_mul (hj.trans hm_le) hm_le
      rw [sq]; omega
  refine ⟨fun x ↦ (List.range x.2.1.2.length).map fun i ↦
      natOfBits (sliceBits (iterUnary step init x x.2.1.2.length)
        (x.1 * bLoad x.2.1.2 + i * x.2.1.2.length) x.2.1.2.length),
    hm0.build_binaryNatList ((sliceBits_poly (pfst.comp hiter)
      (padd (pmul (pfst.comp pfst) (pfst.comp hbl0))
        (pmul psnd (pfst.comp hm0))) (pfst.comp hm0)).comp natOfBitsPoly), ?_⟩
  intro K D gs largeAss hKm hlen_eq hsmall
  let x := (K, (D, gs), largeAss)
  have hinv : ∀ k ≤ gs.length, iterUnary step init x k =
      padList (bLoad gs) (ptasGreedyLoop s K D gs largeAss k).1 ++
        padList gs.length ((List.range k).map fun i ↦
          (ptasGreedyLoop s K D gs largeAss gs.length).2.getD i 0) := by
    intro k hk; induction k with
    | zero => rw [iterUnary_zero]; dsimp only [x, init, ptasGreedyLoop]; simp
    | succ k ih =>
      have hm1 : 1 ≤ gs.length := by omega
      obtain ⟨hl_len, _, hl_sum, _⟩ :=
        ptasGreedyLoop_bounds s K D gs largeAss hlen_eq hsmall k (by omega)
      have hlb : ∀ j < (ptasGreedyLoop s K D gs largeAss k).1.length,
          (ptasGreedyLoop s K D gs largeAss k).1.getD j 0 < 2 ^ bLoad gs := fun j hj ↦ by
        have ht : (gs.take k).sum ≤ gs.sum := by
          have := List.take_append_drop k gs
          have hs := congr_arg List.sum this; rw [List.sum_append] at hs; omega
        exact ((hl_sum j (hl_len ▸ hj)).trans (by omega)).trans_lt (sum_double_lt_two_pow_len gs)
      rw [iterUnary_succ, ih (by omega)]; dsimp only [step]
      have hlen_l : (padList (bLoad gs) (ptasGreedyLoop s K D gs largeAss k).1).length =
          K * bLoad gs := by rw [padList_length, hl_len]
      have hlen_a : (padList gs.length ((List.range k).map fun i ↦
          (ptasGreedyLoop s K D gs largeAss gs.length).2.getD i 0)).length = k * gs.length := by
        rw [padList_length, List.length_map, List.length_range]
      rw [sliceBits_append_left _ _ _ hlen_l, sliceBits_append_right _ _ _ _ hlen_l hlen_a]
      have hj_eq : (if K ≤ gs.length ∧ 1 ≤ gs.length then minLoadBitsAux (bLoad gs) gs.length
          (padList (bLoad gs) (ptasGreedyLoop s K D gs largeAss k).1) K else 0) =
          minLoadListAux (ptasGreedyLoop s K D gs largeAss k).1 K := by
        rw [ite_eq_left_iff.mpr fun nh ↦ absurd ⟨hKm, hm1⟩ nh]
        exact minLoadBitsAux_eq _ (by rw [hl_len]; exact hKm) hlb K (by rw [hl_len])
      rw [hj_eq]
      have hmach_eq : (if ptasIsLarge s D gs k then largeAss.getD k 0
          else minLoadListAux (ptasGreedyLoop s K D gs largeAss k).1 K) =
          (ptasGreedyLoop s K D gs largeAss gs.length).2.getD k 0 := by
        rw [ptasGreedyLoop_snd_getD s K D gs largeAss hlen_eq gs.length le_rfl k (by omega)]
        simp [show ¬ gs.length ≤ k by omega]
      rw [hmach_eq]
      have hloads_eq : (if ptasIsLarge s D gs k then
          padList (bLoad gs) (ptasGreedyLoop s K D gs largeAss k).1
        else (List.range K).flatMap fun j ↦
          if j = minLoadListAux (ptasGreedyLoop s K D gs largeAss k).1 K then
            padBits (bLoad gs) (natOfBits (sliceBits (padList (bLoad gs)
              (ptasGreedyLoop s K D gs largeAss k).1)
              (minLoadListAux (ptasGreedyLoop s K D gs largeAss k).1 K * bLoad gs) (bLoad gs)) +
              gs.getD k 0)
          else sliceBits (padList (bLoad gs) (ptasGreedyLoop s K D gs largeAss k).1)
            (j * bLoad gs) (bLoad gs)) =
          padList (bLoad gs) (ptasGreedyLoop s K D gs largeAss (k + 1)).1 := by
        by_cases hL : ptasIsLarge s D gs k = true
        · simp [ptasGreedyLoop, hL]
        · simp only [ptasGreedyLoop, hL, Bool.false_eq_true, ↓reduceIte]
          set st := ptasGreedyLoop s K D gs largeAss k
          have hst_len : st.1.length = K := hl_len
          conv_rhs => rw [padList_eq_range_flatMap, List.length_set, hst_len]
          refine List.flatMap_congr fun j hj ↦ ?_
          have hjK : j < K := List.mem_range.mp hj
          have hj₀K : minLoadListAux st.1 K < K := minLoadListAux_lt st.1 K (by omega)
          rw [getD_set_eq _ _ _ _ (by rw [hst_len]; exact hj₀K)]
          by_cases hjj : j = minLoadListAux st.1 K
          · simp only [hjj, ↓reduceIte]
            rw [sliceBits_padList (bLoad gs) st.1 _ (by rw [hst_len]; exact hj₀K),
              natOfBits_padBits_eq (hlb _ (by rw [hst_len]; exact hj₀K))]
          · simp only [hjj, ↓reduceIte, Ne.symm hjj]
            rw [sliceBits_padList (bLoad gs) st.1 j (by rw [hst_len]; exact hjK)]
      rw [hloads_eq, List.append_assoc]; congr 1
      rw [padList_def, padList_def, List.range_succ, List.map_append, List.map_cons, List.map_nil,
        List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  dsimp only; rw [hinv gs.length le_rfl]
  obtain ⟨_, hfin_len, _, hfin_le⟩ :=
    ptasGreedyLoop_bounds s K D gs largeAss hlen_eq hsmall gs.length le_rfl
  set res := (ptasGreedyLoop s K D gs largeAss gs.length).2
  refine List.ext_getElem (by simp [hfin_len]) fun i hi _ ↦ ?_
  simp only [List.length_map, List.length_range] at hi
  have hi_res : i < res.length := by rw [hfin_len]; exact hi
  have hlt_pow : res.getD i 0 < 2 ^ gs.length :=
    ((hfin_le i hi).trans hKm).trans_lt (nat_lt_two_pow_self gs.length)
  simp only [List.getElem_map, List.getElem_range]
  have hpref : (padList (bLoad gs) (ptasGreedyLoop s K D gs largeAss gs.length).1).length =
      K * bLoad gs := by
    rw [padList_length,
      (ptasGreedyLoop_bounds s K D gs largeAss hlen_eq hsmall gs.length le_rfl).1]
  rw [sliceBits_append_right_gen _ _ _ _ (by rw [hpref]; omega), hpref,
    show K * bLoad gs + i * gs.length - K * bLoad gs = i * gs.length by omega,
    sliceBits_padList gs.length _ i (by simp [hi]), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [hi]), Option.getD_some, List.getElem_map,
    List.getElem_range, natOfBits_padBits_eq hlt_pow,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_res, Option.getD_some]

/-- For every fixed `s ≥ 3`, `ptasScheduleList s` runs in polynomial time in the binary encoding
of `(K, gs)`. -/
theorem computableInPolyTime_ptasScheduleList (s : ℕ) (hs : 3 ≤ s) :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNatList)
      encodeBinaryNatList (fun p ↦ ptasScheduleList s p.1 p.2) := by
  have hs1 : 1 ≤ s := by omega
  let eid := (id : List Bool → List Bool)
  let enc := encodeProdList encodeBinaryNat encodeBinaryNatList
  have hm : ComputableInPolyTime enc unaryUnit (fun p : ℕ × List ℕ ↦ p.2.length) :=
    psnd.comp computableInPolyTime_length_binaryNatList
  have hK_eff : ComputableInPolyTime enc unaryUnit (fun p ↦ ptasCountLtBin p.2.length p.1) :=
    ptasCountLtBin_poly hm pfst
  have hL₀ : ComputableInPolyTime enc encodeBinaryNat (fun p ↦ ptasL₀ p.1 p.2) := ptasL₀_poly
  have htbl : ComputableInPolyTime enc eid
      (fun p ↦ dpTables s p.2.length (ptasCountLtBin p.2.length p.1)) :=
    (hm.prodMk hK_eff).comp (dpTables_poly s hs1)
  have hr : ComputableInPolyTime enc unaryUnit
      (fun p ↦ ptasChooseR s p.2.length (dpTables s p.2.length (ptasCountLtBin p.2.length p.1))
        (ptasCountLtBin p.2.length p.1) p.2 (ptasL₀ p.1 p.2)) :=
    ((htbl.prodMk hK_eff).prodMk (psnd.prodMk hL₀)).comp (ptasChooseR_poly s)
  have hD : ComputableInPolyTime enc encodeBinaryNat (fun p ↦ ptasCandD s (ptasL₀ p.1 p.2)
      (ptasChooseR s p.2.length (dpTables s p.2.length (ptasCountLtBin p.2.length p.1))
        (ptasCountLtBin p.2.length p.1) p.2 (ptasL₀ p.1 p.2))) :=
    (hL₀.prodMk hr).comp (ptasCandD_poly s)
  have hTidx := (hD.prodMk psnd).comp (ptasTargetIdx_poly s)
  have hcfgs := ((hm.prodMk hK_eff).prodMk hTidx).comp (dpConfigs_poly s hs1)
  have hlarge := (hK_eff.prodMk ((hD.prodMk psnd).prodMk hcfgs)).comp (ptasLargeAssign_poly s hs1)
  obtain ⟨fg, hfg_poly, hfg_eq⟩ := ptasGreedyLoop_poly s
  have hmain := (hK_eff.prodMk ((hD.prodMk psnd).prodMk hlarge)).comp hfg_poly
  have hzeros : ComputableInPolyTime enc encodeBinaryNatList
      (fun p ↦ List.replicate p.2.length 0) :=
    (hm.build_binaryNatList (pbin 0)).of_eq fun p ↦ by simp
  have hrange : ComputableInPolyTime enc encodeBinaryNatList
      (fun p ↦ List.range p.2.length) :=
    (hm.build_binaryNatList (ptoBin psnd)).of_eq fun _ ↦ List.map_id _
  have hsum : ComputableInPolyTime enc encodeBinaryNat (fun p ↦ p.2.sum) :=
    psnd.comp computableInPolyTime_sum_binaryNatList
  have hc1 := (peqB pfst (pbin 0)).or (peq hm (pnat 0))
  have hc2 := pleB (ptoBin hm) pfst
  have hc3 := peqB hsum (pbin 0)
  refine (ComputableInPolyTime.ite hc1 hzeros
    (ComputableInPolyTime.ite hc2 hrange
      (ComputableInPolyTime.ite hc3 hzeros hmain))).of_eq fun ⟨K, gs⟩ ↦ ?_
  dsimp only [Function.comp_apply, ptasScheduleList]
  have hc1_eq : (decide (K = 0) || decide (gs.length = 0)) = decide (K = 0 ∨ gs.length = 0) := by
    by_cases h1 : K = 0 <;> by_cases h2 : gs.length = 0 <;> simp [h1, h2]
  rw [hc1_eq]
  by_cases h1 : K = 0 ∨ gs.length = 0
  · simp only [h1, decide_true, ↓reduceIte]
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : gs.length ≤ K
    · simp only [h2, decide_true, ↓reduceIte]
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : gs.sum = 0
      · simp only [h3, decide_true, ↓reduceIte]
      · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte]
        set K_eff := ptasCountLtBin gs.length K
        set L₀ := ptasL₀ K gs
        set tbl := dpTables s gs.length K_eff
        set r := ptasChooseR s gs.length tbl K_eff gs L₀
        set D := ptasCandD s L₀ r
        have hidx_lt : ptasTargetIdx s D gs < (gs.length + 1) ^ ptasT s := by
          refine packVec_lt (by omega) _ _ fun t _ ↦ ?_
          rw [ptasTargetVec]
          exact (List.length_filter_le _ _).trans_lt (by simp)
        rw [ite_eq_left_iff.mpr fun nh ↦ absurd hidx_lt nh]
        set cfgs := dpConfigs s gs.length (ptasTargetIdx s D gs) K_eff
        set largeAss := ptasLargeAssign s K_eff D gs cfgs
        refine hfg_eq K_eff D gs largeAss ?_ (by simp [largeAss, ptasLargeAssign]) ?_
        · dsimp only [K_eff]; rw [ptasCountLtBin_eq_min]; exact min_le_right _ _
        · intro i hi
          dsimp only [largeAss, ptasLargeAssign]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi] : i < _),
            Option.getD_some, List.getElem_map, List.getElem_range]
          split_ifs
          · exact (List.length_filter_le _ _).trans (by simp)
          · exact Nat.zero_le _

end PTASPolyTime

end Papers.arxiv_2609_21523
