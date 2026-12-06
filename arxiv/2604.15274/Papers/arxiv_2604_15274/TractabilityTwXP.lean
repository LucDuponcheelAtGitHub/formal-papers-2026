module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Lauerbach, Konstanty
   Junosza-Szaniawski, Marie Diana Sieper, Alexander Wolff, "The Parameterized Complexity of
   Coloring Mixed Graphs", arXiv:2604.15274, https://arxiv.org/abs/2604.15274. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15274.TractabilityCwTw
public import Papers.arxiv_2604_15274.TractabilityTwXPTime

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Corollary 16: `XP` Algorithm Parameterized by Treewidth (`arXiv:2604.15274`)

This module proves polynomial-time computability of `xpGoodCol` and `xpCheckWidthAndColor` with a
unary table cap `P`, combines `ComputableInPolyTime.exists_computableInO_pad` with early-stopping
`ComputableInO.iterate` over width budgets `w = 0, 1, ..., |V|`, and establishes the `XP(tw)` half
(`cor_tw_xp`, under standard Lean axioms with zero megatheorems) and the full combined
**Corollary 16** (`\label{cor:tw-fpt-xp}`, `paper.tex:770–773`).

## Main results

* `Papers.«arxiv-2604.15274».cor_tw_xp`: `MixedColoring ∈ XP encMixedColoringInstance twInstParam`
  (proved purely on standard Lean axioms, without megatheorems).
* `Papers.«arxiv-2604.15274».cor_tw_fpt_xp`: **Corollary 16** (`\label{cor:tw-fpt-xp}`,
  `paper.tex:770–773`) — `MixedColoring` is both `FPT` parameterized by `tw + χ` and `XP`
  parameterized by `tw`.
-/

public section

namespace Papers.arxiv_2604_15274

open Cslib.Complexity PaperLib Turing.MultiTapeTM

/-! ### 1. Polynomial-Time Certificates for `xpGoodCol` and `xpCheckWidthAndColor` -/

private abbrev XPColIn := ((MixedGraphInstance × List ℕ) × ℕ) × (ℕ × ℕ)
private abbrev XPColPar := XPColIn × List (List ℕ)
private abbrev XPColStep := (XPColPar × List ((List ℕ × ℕ) × List ℕ)) × ℕ
private abbrev XPColQ1 := XPColStep × List ℕ
private abbrev XPColQ2 := XPColQ1 × ℕ
private abbrev XPColQ3 := XPColQ2 × List ℕ
private abbrev XPColQ4 := XPColQ3 × ℕ
private abbrev XPColQ5 := XPColQ4 × ℕ
private abbrev XPColQ6 := XPColQ5 × ℕ

private abbrev encXPGV : (MixedGraphInstance × List ℕ) ↪ List Bool :=
  encPair encMixedGraphInstance (encList encNat)
private abbrev encXPColIn : XPColIn ↪ List Bool :=
  encPair (encPair encXPGV encUnary) (encPair encUnary encUnary)
private abbrev encXPColEntry : ((List ℕ × ℕ) × List ℕ) ↪ List Bool :=
  encPair (encPair (encList encUnary) encUnary) (encList encUnary)
private abbrev encXPColTab : List ((List ℕ × ℕ) × List ℕ) ↪ List Bool :=
  encList encXPColEntry
private abbrev encXPColPar : XPColPar ↪ List Bool :=
  encPair encXPColIn (encList (encList encUnary))
private abbrev encXPColStep : XPColStep ↪ List Bool :=
  encPair (encPair encXPColPar encXPColTab) encUnary
private abbrev encXPColQ1 : XPColQ1 ↪ List Bool := encPair encXPColStep (encList encUnary)
private abbrev encXPColQ2 : XPColQ2 ↪ List Bool := encPair encXPColQ1 encUnary
private abbrev encXPColQ3 : XPColQ3 ↪ List Bool := encPair encXPColQ2 (encList encUnary)
private abbrev encXPColQ4 : XPColQ4 ↪ List Bool := encPair encXPColQ3 encUnary
private abbrev encXPColQ5 : XPColQ5 ↪ List Bool := encPair encXPColQ4 encUnary
private abbrev encXPColQ6 : XPColQ6 ↪ List Bool := encPair encXPColQ5 encUnary

private theorem computableInPolyTime_xpColGV1 :
    ComputableInPolyTime (fun q1 : XPColQ1 ↦ q1.1.1.1.1.1.1) encXPColQ1 encXPGV :=
  ((((((ComputableInPolyTime.fst encXPGV encUnary).comp
    (ComputableInPolyTime.fst (encPair encXPGV encUnary) (encPair encUnary encUnary))).comp
    (ComputableInPolyTime.fst encXPColIn (encList (encList encUnary)))).comp
    (ComputableInPolyTime.fst encXPColPar encXPColTab)).comp
    (ComputableInPolyTime.fst (encPair encXPColPar encXPColTab) encUnary)).comp
    (ComputableInPolyTime.fst encXPColStep (encList encUnary)))

private theorem computableInPolyTime_xpColC :
    ComputableInPolyTime
      (fun q2 : XPColQ2 ↦ xpComp q2.1.1.1.1.1.1.1.1 q2.1.1.1.1.1.1.1.2 q2.1.2 q2.2)
      encXPColQ2 (encList encUnary) := by
  have hgv2 : ComputableInPolyTime (fun q2 : XPColQ2 ↦ q2.1.1.1.1.1.1.1) encXPColQ2 encXPGV :=
    computableInPolyTime_xpColGV1.comp (ComputableInPolyTime.fst encXPColQ1 encUnary)
  exact computableInPolyTime_xpComp.comp
    ((hgv2.prod ((ComputableInPolyTime.snd encXPColStep (encList encUnary)).comp
      (ComputableInPolyTime.fst encXPColQ1 encUnary))).prod
      (ComputableInPolyTime.snd encXPColQ1 encUnary))

private theorem computableInPolyTime_xpColS0_core :
    ComputableInPolyTime
      (fun p : (MixedGraphInstance × List ℕ) × (List ℕ × ℕ) ↦
        p.2.1.filter fun s ↦
          (xpComp p.1.1 p.1.2 p.2.1 p.2.2).any fun c ↦ xpUndirAdj p.1.1 p.1.2 s c)
      (encPair encXPGV (encPair (encList encUnary) encUnary)) (encList encUnary) := by
  let encP := encPair encXPGV (encPair (encList encUnary) encUnary)
  have hC : ComputableInPolyTime
      (fun p : (MixedGraphInstance × List ℕ) × (List ℕ × ℕ) ↦
        xpComp p.1.1 p.1.2 p.2.1 p.2.2) encP (encList encUnary) :=
    computableInPolyTime_xpComp.comp
      (((ComputableInPolyTime.fst encXPGV (encPair (encList encUnary) encUnary)).prod
        ((ComputableInPolyTime.fst (encList encUnary) encUnary).comp
          (ComputableInPolyTime.snd encXPGV (encPair (encList encUnary) encUnary)))).prod
        ((ComputableInPolyTime.snd (encList encUnary) encUnary).comp
          (ComputableInPolyTime.snd encXPGV (encPair (encList encUnary) encUnary))))
  refine ComputableInPolyTime.filterWithInput
    ((ComputableInPolyTime.fst (encList encUnary) encUnary).comp
      (ComputableInPolyTime.snd encXPGV (encPair (encList encUnary) encUnary))) ?_
  refine ComputableInPolyTime.anyWithInput (hC.comp (ComputableInPolyTime.fst encP encUnary)) ?_
  exact computableInPolyTime_xpUndirAdj.comp
    ((((ComputableInPolyTime.fst encXPGV (encPair (encList encUnary) encUnary)).comp
      (ComputableInPolyTime.fst encP encUnary)).comp
      (ComputableInPolyTime.fst (encPair encP encUnary) encUnary)).prod
      (((ComputableInPolyTime.snd encP encUnary).comp
        (ComputableInPolyTime.fst (encPair encP encUnary) encUnary)).prod
        (ComputableInPolyTime.snd (encPair encP encUnary) encUnary)))

private theorem computableInPolyTime_xpColS0 :
    ComputableInPolyTime
      (fun q2 : XPColQ2 ↦ q2.1.2.filter fun s ↦
        (xpComp q2.1.1.1.1.1.1.1.1 q2.1.1.1.1.1.1.1.2 q2.1.2 q2.2).any fun c ↦
          xpUndirAdj q2.1.1.1.1.1.1.1.1 q2.1.1.1.1.1.1.1.2 s c)
      encXPColQ2 (encList encUnary) :=
  computableInPolyTime_xpColS0_core.comp
    ((computableInPolyTime_xpColGV1.comp (ComputableInPolyTime.fst encXPColQ1 encUnary)).prod
      (((ComputableInPolyTime.snd encXPColStep (encList encUnary)).comp
        (ComputableInPolyTime.fst encXPColQ1 encUnary)).prod
        (ComputableInPolyTime.snd encXPColQ1 encUnary)))

private abbrev XPColCore :=
  (((MixedGraphInstance × List ℕ) × (List ℕ × ℕ)) ×
    (List ((List ℕ × ℕ) × List ℕ) × List ℕ)) × (ℕ × ℕ)

private abbrev encXPColCore : XPColCore ↪ List Bool :=
  encPair
    (encPair (encPair encXPGV (encPair (encList encUnary) encUnary))
      (encPair encXPColTab (encList encUnary)))
    (encPair encUnary encUnary)

private def xpColPredCore (r : XPColCore) : Bool :=
  let G := r.1.1.1.1; let V := r.1.1.1.2; let S := r.1.1.2.1; let u := r.1.1.2.2
  let good := r.1.2.1; let φ := r.1.2.2; let v := r.2.1; let cv := r.2.2
  let C := xpComp G V S u
  let S₀ := S.filter fun s ↦ C.any fun c ↦ xpUndirAdj G V s c
  xpValidExt G V S φ S₀ v cv &&
    let S₁ := xpInsert V.length S₀ v
    let φ₁ := xpExtendCol S φ v cv S₁
    (C.filter fun z ↦
      decide (z ≠ v) && decide ((xpComp G V S₁ z).headD V.length = z)).all fun z ↦
      decide (((S₁, z), φ₁) ∈ good)

private theorem computableInPolyTime_xpColPred_core :
    ComputableInPolyTime xpColPredCore encXPColCore encBool := by
  unfold xpColPredCore
  let encP := encPair encXPGV (encPair (encList encUnary) encUnary)
  let encL := encPair encP (encPair encXPColTab (encList encUnary))
  have hP : ComputableInPolyTime (fun r : XPColCore ↦ r.1.1) encXPColCore encP :=
    (ComputableInPolyTime.fst encP (encPair encXPColTab (encList encUnary))).comp
      (ComputableInPolyTime.fst encL (encPair encUnary encUnary))
  have hgv : ComputableInPolyTime (fun r : XPColCore ↦ r.1.1.1) encXPColCore encXPGV :=
    (ComputableInPolyTime.fst encXPGV (encPair (encList encUnary) encUnary)).comp hP
  have hVlen : ComputableInPolyTime (fun r : XPColCore ↦ r.1.1.1.2.length) encXPColCore encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      ((ComputableInPolyTime.snd encMixedGraphInstance (encList encNat)).comp hgv)
  have hS : ComputableInPolyTime (fun r : XPColCore ↦ r.1.1.2.1) encXPColCore (encList encUnary) :=
    (ComputableInPolyTime.fst (encList encUnary) encUnary).comp
      ((ComputableInPolyTime.snd encXPGV (encPair (encList encUnary) encUnary)).comp hP)
  have hu : ComputableInPolyTime (fun r : XPColCore ↦ r.1.1.2.2) encXPColCore encUnary :=
    (ComputableInPolyTime.snd (encList encUnary) encUnary).comp
      ((ComputableInPolyTime.snd encXPGV (encPair (encList encUnary) encUnary)).comp hP)
  have hgood : ComputableInPolyTime (fun r : XPColCore ↦ r.1.2.1) encXPColCore encXPColTab :=
    (ComputableInPolyTime.fst encXPColTab (encList encUnary)).comp
      ((ComputableInPolyTime.snd encP (encPair encXPColTab (encList encUnary))).comp
        (ComputableInPolyTime.fst encL (encPair encUnary encUnary)))
  have hφ : ComputableInPolyTime (fun r : XPColCore ↦ r.1.2.2) encXPColCore (encList encUnary) :=
    (ComputableInPolyTime.snd encXPColTab (encList encUnary)).comp
      ((ComputableInPolyTime.snd encP (encPair encXPColTab (encList encUnary))).comp
        (ComputableInPolyTime.fst encL (encPair encUnary encUnary)))
  have hv : ComputableInPolyTime (fun r : XPColCore ↦ r.2.1) encXPColCore encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp
      (ComputableInPolyTime.snd encL (encPair encUnary encUnary))
  have hcv : ComputableInPolyTime (fun r : XPColCore ↦ r.2.2) encXPColCore encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp
      (ComputableInPolyTime.snd encL (encPair encUnary encUnary))
  have hC : ComputableInPolyTime
      (fun r : XPColCore ↦ xpComp r.1.1.1.1 r.1.1.1.2 r.1.1.2.1 r.1.1.2.2)
      encXPColCore (encList encUnary) :=
    computableInPolyTime_xpComp.comp ((hgv.prod hS).prod hu)
  have hS₀ : ComputableInPolyTime
      (fun r : XPColCore ↦ r.1.1.2.1.filter fun s ↦
        (xpComp r.1.1.1.1 r.1.1.1.2 r.1.1.2.1 r.1.1.2.2).any fun c ↦
          xpUndirAdj r.1.1.1.1 r.1.1.1.2 s c)
      encXPColCore (encList encUnary) :=
    computableInPolyTime_xpColS0_core.comp hP
  have hS₁ : ComputableInPolyTime
      (fun r : XPColCore ↦ xpInsert r.1.1.1.2.length
        (r.1.1.2.1.filter fun s ↦
          (xpComp r.1.1.1.1 r.1.1.1.2 r.1.1.2.1 r.1.1.2.2).any fun c ↦
            xpUndirAdj r.1.1.1.1 r.1.1.1.2 s c) r.2.1)
      encXPColCore (encList encUnary) :=
    computableInPolyTime_xpInsert.comp ((hVlen.prod hS₀).prod hv)
  have hφ₁ : ComputableInPolyTime
      (fun r : XPColCore ↦ xpExtendCol r.1.1.2.1 r.1.2.2 r.2.1 r.2.2
        (xpInsert r.1.1.1.2.length
          (r.1.1.2.1.filter fun s ↦
            (xpComp r.1.1.1.1 r.1.1.1.2 r.1.1.2.1 r.1.1.2.2).any fun c ↦
              xpUndirAdj r.1.1.1.1 r.1.1.1.2 s c) r.2.1))
      encXPColCore (encList encUnary) :=
    computableInPolyTime_xpExtendCol.comp (((hS.prod hφ).prod (hv.prod hcv)).prod hS₁)
  have hval : ComputableInPolyTime
      (fun r : XPColCore ↦ xpValidExt r.1.1.1.1 r.1.1.1.2 r.1.1.2.1 r.1.2.2
        (r.1.1.2.1.filter fun s ↦
          (xpComp r.1.1.1.1 r.1.1.1.2 r.1.1.2.1 r.1.1.2.2).any fun c ↦
            xpUndirAdj r.1.1.1.1 r.1.1.1.2 s c) r.2.1 r.2.2)
      encXPColCore encBool :=
    computableInPolyTime_xpValidExt.comp (((hgv.prod (hS.prod hφ)).prod hS₀).prod (hv.prod hcv))
  have hfiltZ : ComputableInPolyTime
      (fun r : XPColCore ↦
        (xpComp r.1.1.1.1 r.1.1.1.2 r.1.1.2.1 r.1.1.2.2).filter fun z ↦
          decide (z ≠ r.2.1) &&
            decide ((xpComp r.1.1.1.1 r.1.1.1.2
              (xpInsert r.1.1.1.2.length
                (r.1.1.2.1.filter fun s ↦
                  (xpComp r.1.1.1.1 r.1.1.1.2 r.1.1.2.1 r.1.1.2.2).any fun c ↦
                    xpUndirAdj r.1.1.1.1 r.1.1.1.2 s c) r.2.1) z).headD r.1.1.1.2.length = z))
      encXPColCore (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput hC ?_
    have hCz : ComputableInPolyTime
        (fun q : XPColCore × ℕ ↦ xpComp q.1.1.1.1.1 q.1.1.1.1.2
          (xpInsert q.1.1.1.1.2.length
            (q.1.1.1.2.1.filter fun s ↦
              (xpComp q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2.1 q.1.1.1.2.2).any fun c ↦
                xpUndirAdj q.1.1.1.1.1 q.1.1.1.1.2 s c) q.1.2.1) q.2)
        (encPair encXPColCore encUnary) (encList encUnary) :=
      computableInPolyTime_xpComp.comp
        (((hgv.comp (ComputableInPolyTime.fst encXPColCore encUnary)).prod
          (hS₁.comp (ComputableInPolyTime.fst encXPColCore encUnary))).prod
          (ComputableInPolyTime.snd encXPColCore encUnary))
    have hne := ComputableInPolyTime.decide_ne
      (ComputableInPolyTime.snd encXPColCore encUnary)
      (hv.comp (ComputableInPolyTime.fst encXPColCore encUnary))
    have hhdZ : ComputableInPolyTime
        (fun q : XPColCore × ℕ ↦ decide ((xpComp q.1.1.1.1.1 q.1.1.1.1.2
          (xpInsert q.1.1.1.1.2.length
            (q.1.1.1.2.1.filter fun s ↦
              (xpComp q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2.1 q.1.1.1.2.2).any fun c ↦
                xpUndirAdj q.1.1.1.1.1 q.1.1.1.1.2 s c) q.1.2.1)
          q.2).headD q.1.1.1.1.2.length = q.2))
        (encPair encXPColCore encUnary) encBool :=
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.decide_ne
          (ComputableInPolyTime.listHeadDWithInput hCz
            (hVlen.comp (ComputableInPolyTime.fst encXPColCore encUnary)))
          (ComputableInPolyTime.snd encXPColCore encUnary))).of_enc_eq fun _ ↦ by simp
    exact ComputableInPolyTime.bool_and' hne hhdZ
  have hallZ : ComputableInPolyTime
      (fun r : XPColCore ↦
        ((xpComp r.1.1.1.1 r.1.1.1.2 r.1.1.2.1 r.1.1.2.2).filter fun z ↦
          decide (z ≠ r.2.1) &&
            decide ((xpComp r.1.1.1.1 r.1.1.1.2
              (xpInsert r.1.1.1.2.length
                (r.1.1.2.1.filter fun s ↦
                  (xpComp r.1.1.1.1 r.1.1.1.2 r.1.1.2.1 r.1.1.2.2).any fun c ↦
                    xpUndirAdj r.1.1.1.1 r.1.1.1.2 s c) r.2.1) z).headD
              r.1.1.1.2.length = z)).all fun z ↦
          decide (((xpInsert r.1.1.1.2.length
            (r.1.1.2.1.filter fun s ↦
              (xpComp r.1.1.1.1 r.1.1.1.2 r.1.1.2.1 r.1.1.2.2).any fun c ↦
                xpUndirAdj r.1.1.1.1 r.1.1.1.2 s c) r.2.1, z),
            xpExtendCol r.1.1.2.1 r.1.2.2 r.2.1 r.2.2
              (xpInsert r.1.1.1.2.length
                (r.1.1.2.1.filter fun s ↦
                  (xpComp r.1.1.1.1 r.1.1.1.2 r.1.1.2.1 r.1.1.2.2).any fun c ↦
                    xpUndirAdj r.1.1.1.1 r.1.1.1.2 s c) r.2.1)) ∈ r.1.2.1))
      encXPColCore encBool := by
    refine ComputableInPolyTime.allWithInput hfiltZ ?_
    exact ComputableInPolyTime.decide_mem
      (hgood.comp (ComputableInPolyTime.fst encXPColCore encUnary))
      (((hS₁.comp (ComputableInPolyTime.fst encXPColCore encUnary)).prod
        (ComputableInPolyTime.snd encXPColCore encUnary)).prod
        (hφ₁.comp (ComputableInPolyTime.fst encXPColCore encUnary)))
  exact ComputableInPolyTime.bool_and' hval hallZ

private abbrev XPColFiltIn :=
  ((MixedGraphInstance × List ℕ) × (List ℕ × ℕ)) ×
    (List ((List ℕ × ℕ) × List ℕ) × (ℕ × ℕ))

private abbrev encXPColFiltIn : XPColFiltIn ↪ List Bool :=
  encPair (encPair encXPGV (encPair (encList encUnary) encUnary))
    (encPair encXPColTab (encPair encUnary encUnary))

private def xpColFiltPhiCore (a : XPColFiltIn) : List (List ℕ) :=
  let G := a.1.1.1; let V := a.1.1.2; let S := a.1.2.1; let u := a.1.2.2
  let good := a.2.1; let k := a.2.2.1; let P := a.2.2.2
  ((xpColorings k S P).filter fun φ ↦ xpProperOn G V S φ).filter fun φ ↦
    (xpComp G V S u).any fun v ↦
      (List.range k).any fun cv ↦
        xpColPredCore ((a.1, (good, φ)), (v, cv))

private theorem computableInPolyTime_xpColFiltPhi_core :
    ComputableInPolyTime xpColFiltPhiCore encXPColFiltIn (encList (encList encUnary)) := by
  unfold xpColFiltPhiCore
  let encP := encPair encXPGV (encPair (encList encUnary) encUnary)
  let encR := encPair encXPColTab (encPair encUnary encUnary)
  have hP : ComputableInPolyTime (fun a : XPColFiltIn ↦ a.1) encXPColFiltIn encP :=
    ComputableInPolyTime.fst encP encR
  have hgv : ComputableInPolyTime (fun a : XPColFiltIn ↦ a.1.1) encXPColFiltIn encXPGV :=
    (ComputableInPolyTime.fst encXPGV (encPair (encList encUnary) encUnary)).comp hP
  have hS : ComputableInPolyTime (fun a : XPColFiltIn ↦ a.1.2.1)
      encXPColFiltIn (encList encUnary) :=
    (ComputableInPolyTime.fst (encList encUnary) encUnary).comp
      ((ComputableInPolyTime.snd encXPGV (encPair (encList encUnary) encUnary)).comp hP)
  have hu : ComputableInPolyTime (fun a : XPColFiltIn ↦ a.1.2.2) encXPColFiltIn encUnary :=
    (ComputableInPolyTime.snd (encList encUnary) encUnary).comp
      ((ComputableInPolyTime.snd encXPGV (encPair (encList encUnary) encUnary)).comp hP)
  have hgood : ComputableInPolyTime (fun a : XPColFiltIn ↦ a.2.1) encXPColFiltIn encXPColTab :=
    (ComputableInPolyTime.fst encXPColTab (encPair encUnary encUnary)).comp
      (ComputableInPolyTime.snd encP encR)
  have hk : ComputableInPolyTime (fun a : XPColFiltIn ↦ a.2.2.1) encXPColFiltIn encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp
      ((ComputableInPolyTime.snd encXPColTab (encPair encUnary encUnary)).comp
        (ComputableInPolyTime.snd encP encR))
  have hPcap : ComputableInPolyTime (fun a : XPColFiltIn ↦ a.2.2.2) encXPColFiltIn encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp
      ((ComputableInPolyTime.snd encXPColTab (encPair encUnary encUnary)).comp
        (ComputableInPolyTime.snd encP encR))
  have hcols : ComputableInPolyTime
      (fun a : XPColFiltIn ↦
        (xpColorings a.2.2.1 a.1.2.1 a.2.2.2).filter fun φ ↦
          xpProperOn a.1.1.1 a.1.1.2 a.1.2.1 φ)
      encXPColFiltIn (encList (encList encUnary)) := by
    refine ComputableInPolyTime.filterWithInput
      (computableInPolyTime_xpColorings.comp ((hk.prod hS).prod hPcap)) ?_
    exact computableInPolyTime_xpProperOn.comp
      ((hgv.comp (ComputableInPolyTime.fst encXPColFiltIn (encList encUnary))).prod
        ((hS.comp (ComputableInPolyTime.fst encXPColFiltIn (encList encUnary))).prod
          (ComputableInPolyTime.snd encXPColFiltIn (encList encUnary))))
  have hC : ComputableInPolyTime
      (fun a : XPColFiltIn ↦ xpComp a.1.1.1 a.1.1.2 a.1.2.1 a.1.2.2)
      encXPColFiltIn (encList encUnary) :=
    computableInPolyTime_xpComp.comp ((hgv.prod hS).prod hu)
  refine ComputableInPolyTime.filterWithInput hcols ?_
  let encA1 := encPair encXPColFiltIn (encList encUnary)
  refine ComputableInPolyTime.anyWithInput
    (hC.comp (ComputableInPolyTime.fst encXPColFiltIn (encList encUnary))) ?_
  let encA2 := encPair encA1 encUnary
  refine ComputableInPolyTime.anyWithInput
    (ComputableInPolyTime.range.comp
      (hk.comp ((ComputableInPolyTime.fst encXPColFiltIn (encList encUnary)).comp
        (ComputableInPolyTime.fst encA1 encUnary)))) ?_
  let encA3 := encPair encA2 encUnary
  have ha3 : ComputableInPolyTime (fun z : ((XPColFiltIn × List ℕ) × ℕ) × ℕ ↦ z.1.1.1)
      encA3 encXPColFiltIn :=
    ((ComputableInPolyTime.fst encXPColFiltIn (encList encUnary)).comp
      (ComputableInPolyTime.fst encA1 encUnary)).comp (ComputableInPolyTime.fst encA2 encUnary)
  have hφ3 : ComputableInPolyTime (fun z : ((XPColFiltIn × List ℕ) × ℕ) × ℕ ↦ z.1.1.2)
      encA3 (encList encUnary) :=
    (ComputableInPolyTime.snd encXPColFiltIn (encList encUnary)).comp
      ((ComputableInPolyTime.fst encA1 encUnary).comp (ComputableInPolyTime.fst encA2 encUnary))
  have hv3 : ComputableInPolyTime (fun z : ((XPColFiltIn × List ℕ) × ℕ) × ℕ ↦ z.1.2)
      encA3 encUnary :=
    (ComputableInPolyTime.snd encA1 encUnary).comp (ComputableInPolyTime.fst encA2 encUnary)
  have hcv3 : ComputableInPolyTime (fun z : ((XPColFiltIn × List ℕ) × ℕ) × ℕ ↦ z.2)
      encA3 encUnary :=
    ComputableInPolyTime.snd encA2 encUnary
  exact computableInPolyTime_xpColPred_core.comp
    (((hP.comp ha3).prod ((hgood.comp ha3).prod hφ3)).prod (hv3.prod hcv3))

private theorem computableInPolyTime_xpColFiltPhi :
    ComputableInPolyTime
      (fun q2 : XPColQ2 ↦
        ((xpColorings q2.1.1.1.1.1.1.2 q2.1.2 q2.1.1.1.1.1.2.2).filter fun φ ↦
            xpProperOn q2.1.1.1.1.1.1.1.1 q2.1.1.1.1.1.1.1.2 q2.1.2 φ).filter fun φ ↦
          (xpComp q2.1.1.1.1.1.1.1.1 q2.1.1.1.1.1.1.1.2 q2.1.2 q2.2).any fun v ↦
            (List.range q2.1.1.1.1.1.1.2).any fun cv ↦
              let S₀ := q2.1.2.filter fun s ↦
                (xpComp q2.1.1.1.1.1.1.1.1 q2.1.1.1.1.1.1.1.2 q2.1.2 q2.2).any fun c ↦
                  xpUndirAdj q2.1.1.1.1.1.1.1.1 q2.1.1.1.1.1.1.1.2 s c
              xpValidExt q2.1.1.1.1.1.1.1.1 q2.1.1.1.1.1.1.1.2 q2.1.2 φ S₀ v cv &&
                let S₁ := xpInsert q2.1.1.1.1.1.1.1.2.length S₀ v
                let φ₁ := xpExtendCol q2.1.2 φ v cv S₁
                ((xpComp q2.1.1.1.1.1.1.1.1 q2.1.1.1.1.1.1.1.2 q2.1.2 q2.2).filter fun z ↦
                  decide (z ≠ v) &&
                    decide ((xpComp q2.1.1.1.1.1.1.1.1 q2.1.1.1.1.1.1.1.2 S₁ z).headD
                      q2.1.1.1.1.1.1.1.2.length = z)).all fun z ↦
                    decide (((S₁, z), φ₁) ∈ q2.1.1.1.2))
      encXPColQ2 (encList (encList encUnary)) := by
  have hin2 : ComputableInPolyTime (fun q2 : XPColQ2 ↦ q2.1.1.1.1.1) encXPColQ2 encXPColIn :=
    ((((ComputableInPolyTime.fst encXPColIn (encList (encList encUnary))).comp
      (ComputableInPolyTime.fst encXPColPar encXPColTab)).comp
      (ComputableInPolyTime.fst (encPair encXPColPar encXPColTab) encUnary)).comp
      (ComputableInPolyTime.fst encXPColStep (encList encUnary))).comp
      (ComputableInPolyTime.fst encXPColQ1 encUnary)
  have hgv2 : ComputableInPolyTime (fun q2 : XPColQ2 ↦ q2.1.1.1.1.1.1.1) encXPColQ2 encXPGV :=
    computableInPolyTime_xpColGV1.comp (ComputableInPolyTime.fst encXPColQ1 encUnary)
  have hk2 : ComputableInPolyTime (fun q2 : XPColQ2 ↦ q2.1.1.1.1.1.1.2) encXPColQ2 encUnary :=
    (ComputableInPolyTime.snd encXPGV encUnary).comp
      ((ComputableInPolyTime.fst (encPair encXPGV encUnary) (encPair encUnary encUnary)).comp hin2)
  have hP2 : ComputableInPolyTime (fun q2 : XPColQ2 ↦ q2.1.1.1.1.1.2.2) encXPColQ2 encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp
      ((ComputableInPolyTime.snd (encPair encXPGV encUnary) (encPair encUnary encUnary)).comp hin2)
  have hgood2 : ComputableInPolyTime (fun q2 : XPColQ2 ↦ q2.1.1.1.2) encXPColQ2 encXPColTab :=
    (((ComputableInPolyTime.snd encXPColPar encXPColTab).comp
      (ComputableInPolyTime.fst (encPair encXPColPar encXPColTab) encUnary)).comp
      (ComputableInPolyTime.fst encXPColStep (encList encUnary))).comp
      (ComputableInPolyTime.fst encXPColQ1 encUnary)
  have hS2 : ComputableInPolyTime (fun q2 : XPColQ2 ↦ q2.1.2) encXPColQ2 (encList encUnary) :=
    (ComputableInPolyTime.snd encXPColStep (encList encUnary)).comp
      (ComputableInPolyTime.fst encXPColQ1 encUnary)
  have hu2 : ComputableInPolyTime (fun q2 : XPColQ2 ↦ q2.2) encXPColQ2 encUnary :=
    ComputableInPolyTime.snd encXPColQ1 encUnary
  exact (computableInPolyTime_xpColFiltPhi_core.comp
    ((hgv2.prod (hS2.prod hu2)).prod (hgood2.prod (hk2.prod hP2)))).of_enc_eq fun _ ↦ rfl

private theorem computableInPolyTime_xpGoodCol_step :
    ComputableInPolyTime
      (fun st : XPColStep ↦
        let G := st.1.1.1.1.1.1; let V := st.1.1.1.1.1.2; let k := st.1.1.1.1.2
        let w := st.1.1.1.2.1; let P := st.1.1.1.2.2; let subs := st.1.1.2
        let good := st.1.2; let sz := st.2 + 1
        let newly := subs.flatMap fun S ↦
          let cols := (xpColorings k S P).filter fun φ ↦ xpProperOn G V S φ
          ((List.range V.length).filter fun u ↦
            !decide (u ∈ S) &&
              let C := xpComp G V S u
              decide (C.headD V.length = u) && decide (C.length = sz)).flatMap fun u ↦
            let C := xpComp G V S u
            let S₀ := S.filter fun s ↦ C.any fun c ↦ xpUndirAdj G V s c
            if decide (S₀.length ≤ w) then
              (cols.filter fun φ ↦
                C.any fun v ↦
                  (List.range k).any fun cv ↦
                    xpValidExt G V S φ S₀ v cv &&
                      let S₁ := xpInsert V.length S₀ v
                      let φ₁ := xpExtendCol S φ v cv S₁
                      (C.filter fun z ↦
                        decide (z ≠ v) &&
                          decide ((xpComp G V S₁ z).headD V.length = z)).all fun z ↦
                          decide (((S₁, z), φ₁) ∈ good)).map fun φ ↦ ((S, u), φ)
            else []
        (good ++ newly).take P)
      encXPColStep encXPColTab := by
  have hPst : ComputableInPolyTime (fun st : XPColStep ↦ st.1.1.1.2.2) encXPColStep encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp
      ((ComputableInPolyTime.snd (encPair encXPGV encUnary) (encPair encUnary encUnary)).comp
        (((ComputableInPolyTime.fst encXPColIn (encList (encList encUnary))).comp
          (ComputableInPolyTime.fst encXPColPar encXPColTab)).comp
          (ComputableInPolyTime.fst (encPair encXPColPar encXPColTab) encUnary)))
  have hgoodSt : ComputableInPolyTime (fun st : XPColStep ↦ st.1.2) encXPColStep encXPColTab :=
    (ComputableInPolyTime.snd encXPColPar encXPColTab).comp
      (ComputableInPolyTime.fst (encPair encXPColPar encXPColTab) encUnary)
  have hsubsSt : ComputableInPolyTime (fun st : XPColStep ↦ st.1.1.2)
      encXPColStep (encList (encList encUnary)) :=
    ((ComputableInPolyTime.snd encXPColIn (encList (encList encUnary))).comp
      (ComputableInPolyTime.fst encXPColPar encXPColTab)).comp
      (ComputableInPolyTime.fst (encPair encXPColPar encXPColTab) encUnary)
  refine ComputableInPolyTime.listTakeWithInput ?_ hPst
  refine ComputableInPolyTime.listAppend' hgoodSt ?_
  refine ComputableInPolyTime.flatMapWithInput hsubsSt ?_
  have hVlen1 : ComputableInPolyTime (fun q1 : XPColQ1 ↦ q1.1.1.1.1.1.1.2.length)
      encXPColQ1 encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      ((ComputableInPolyTime.snd encMixedGraphInstance (encList encNat)).comp
        computableInPolyTime_xpColGV1)
  have hfiltU : ComputableInPolyTime
      (fun q1 : XPColQ1 ↦
        (List.range q1.1.1.1.1.1.1.2.length).filter fun u ↦
          !decide (u ∈ q1.2) &&
            let C := xpComp q1.1.1.1.1.1.1.1 q1.1.1.1.1.1.1.2 q1.2 u
            decide (C.headD q1.1.1.1.1.1.1.2.length = u) && decide (C.length = q1.1.2 + 1))
      encXPColQ1 (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hVlen1) ?_
    have hVlen2 : ComputableInPolyTime (fun q2 : XPColQ2 ↦ q2.1.1.1.1.1.1.1.2.length)
        encXPColQ2 encUnary :=
      hVlen1.comp (ComputableInPolyTime.fst encXPColQ1 encUnary)
    have h1 : ComputableInPolyTime (fun q2 : XPColQ2 ↦ !decide (q2.2 ∈ q2.1.2))
        encXPColQ2 encBool :=
      ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.decide_mem
          ((ComputableInPolyTime.snd encXPColStep (encList encUnary)).comp
            (ComputableInPolyTime.fst encXPColQ1 encUnary))
          (ComputableInPolyTime.snd encXPColQ1 encUnary))
    have hhd : ComputableInPolyTime
        (fun q2 : XPColQ2 ↦
          decide ((xpComp q2.1.1.1.1.1.1.1.1 q2.1.1.1.1.1.1.1.2 q2.1.2 q2.2).headD
            q2.1.1.1.1.1.1.1.2.length = q2.2)) encXPColQ2 encBool :=
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.decide_ne
          (ComputableInPolyTime.listHeadDWithInput computableInPolyTime_xpColC hVlen2)
          (ComputableInPolyTime.snd encXPColQ1 encUnary))).of_enc_eq fun _ ↦ by simp
    have hsz : ComputableInPolyTime
        (fun q2 : XPColQ2 ↦
          decide ((xpComp q2.1.1.1.1.1.1.1.1 q2.1.1.1.1.1.1.1.2 q2.1.2 q2.2).length =
            q2.1.1.2 + 1)) encXPColQ2 encBool :=
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.decide_ne
          ((ComputableInPolyTime.length_list encUnary).comp computableInPolyTime_xpColC)
          (ComputableInPolyTime.unary_add'
            ((ComputableInPolyTime.snd (encPair encXPColPar encXPColTab) encUnary).comp
              ((ComputableInPolyTime.fst encXPColStep (encList encUnary)).comp
                (ComputableInPolyTime.fst encXPColQ1 encUnary)))
            (ComputableInPolyTime.const 1)))).of_enc_eq fun _ ↦ by simp
    exact ComputableInPolyTime.bool_and' h1 (ComputableInPolyTime.bool_and' hhd hsz)
  refine ComputableInPolyTime.flatMapWithInput hfiltU ?_
  have hw2 : ComputableInPolyTime (fun q2 : XPColQ2 ↦ q2.1.1.1.1.1.2.1) encXPColQ2 encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp
      ((ComputableInPolyTime.snd (encPair encXPGV encUnary) (encPair encUnary encUnary)).comp
        (((((ComputableInPolyTime.fst encXPColIn (encList (encList encUnary))).comp
          (ComputableInPolyTime.fst encXPColPar encXPColTab)).comp
          (ComputableInPolyTime.fst (encPair encXPColPar encXPColTab) encUnary)).comp
          (ComputableInPolyTime.fst encXPColStep (encList encUnary))).comp
          (ComputableInPolyTime.fst encXPColQ1 encUnary)))
  have hcondW : ComputableInPolyTime
      (fun q2 : XPColQ2 ↦ decide ((q2.1.2.filter fun s ↦
        (xpComp q2.1.1.1.1.1.1.1.1 q2.1.1.1.1.1.1.1.2 q2.1.2 q2.2).any fun c ↦
          xpUndirAdj q2.1.1.1.1.1.1.1.1 q2.1.1.1.1.1.1.1.2 s c).length ≤ q2.1.1.1.1.1.2.1))
      encXPColQ2 encBool :=
    ComputableInPolyTime.unary_le'
      ((ComputableInPolyTime.length_list encUnary).comp computableInPolyTime_xpColS0) hw2
  refine ComputableInPolyTime.ite' hcondW ?_ (ComputableInPolyTime.const [])
  refine ComputableInPolyTime.mapWithInput computableInPolyTime_xpColFiltPhi ?_
  exact ((((ComputableInPolyTime.snd encXPColStep (encList encUnary)).comp
    (ComputableInPolyTime.fst encXPColQ1 encUnary)).comp
    (ComputableInPolyTime.fst encXPColQ2 (encList encUnary))).prod
    ((ComputableInPolyTime.snd encXPColQ1 encUnary).comp
      (ComputableInPolyTime.fst encXPColQ2 (encList encUnary)))).prod
    (ComputableInPolyTime.snd encXPColQ2 (encList encUnary))

private theorem computableInPolyTime_xpGoodCol :
    ComputableInPolyTime
      (fun p : ((MixedGraphInstance × List ℕ) × ℕ) × (ℕ × ℕ) ↦
        xpGoodCol p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encMixedGraphInstance (encList encNat)) encUnary)
        (encPair encUnary encUnary))
      (encList (encPair (encPair (encList encUnary) encUnary) (encList encUnary))) := by
  let encGV := encPair encMixedGraphInstance (encList encNat)
  let encIn := encPair (encPair encGV encUnary) (encPair encUnary encUnary)
  let encEntry := encPair (encPair (encList encUnary) encUnary) (encList encUnary)
  let encTab := encList encEntry
  let encPar := encPair encIn (encList (encList encUnary))
  let encStep := encPair (encPair encPar encTab) encUnary
  have hstep := computableInPolyTime_xpGoodCol_step
  have hfold_bd : ∀ (p : XPColIn) (i : ℕ),
      let subs := xpSubsets p.1.1.2.length p.2.1 p.2.2
      let st := ((List.range p.1.1.2.length).take i).foldl
        (fun good idx ↦
          let sz := idx + 1
          let newly := subs.flatMap fun S ↦
            let cols := (xpColorings p.1.2 S p.2.2).filter fun φ ↦ xpProperOn p.1.1.1 p.1.1.2 S φ
            ((List.range p.1.1.2.length).filter fun u ↦
              !decide (u ∈ S) &&
                let C := xpComp p.1.1.1 p.1.1.2 S u
                decide (C.headD p.1.1.2.length = u) && decide (C.length = sz)).flatMap fun u ↦
              let C := xpComp p.1.1.1 p.1.1.2 S u
              let S₀ := S.filter fun s ↦ C.any fun c ↦ xpUndirAdj p.1.1.1 p.1.1.2 s c
              if decide (S₀.length ≤ p.2.1) then
                (cols.filter fun φ ↦
                  C.any fun v ↦
                    (List.range p.1.2).any fun cv ↦
                      xpValidExt p.1.1.1 p.1.1.2 S φ S₀ v cv &&
                        let S₁ := xpInsert p.1.1.2.length S₀ v
                        let φ₁ := xpExtendCol S φ v cv S₁
                        (C.filter fun z ↦
                          decide (z ≠ v) &&
                            decide ((xpComp p.1.1.1 p.1.1.2 S₁ z).headD p.1.1.2.length = z)).all
                            fun z ↦ decide (((S₁, z), φ₁) ∈ good)).map fun φ ↦ ((S, u), φ)
              else []
          (good ++ newly).take p.2.2) []
      (encTab st).length ≤
        p.2.2 * (2 * (2 * (2 * ((p.2.1 + 1) * (2 * p.1.1.2.length + 2)) + 1 + p.1.1.2.length) +
          1 + (p.2.1 + 1) * (2 * p.1.2 + 2)) + 2) := by
    intro p i
    rw [List.take_range]
    have hinv : ∀ t,
        let subs := xpSubsets p.1.1.2.length p.2.1 p.2.2
        let st := (List.range t).foldl
          (fun good idx ↦
            let sz := idx + 1
            let newly := subs.flatMap fun S ↦
              let cols := (xpColorings p.1.2 S p.2.2).filter fun φ ↦
                xpProperOn p.1.1.1 p.1.1.2 S φ
              ((List.range p.1.1.2.length).filter fun u ↦
                !decide (u ∈ S) &&
                  let C := xpComp p.1.1.1 p.1.1.2 S u
                  decide (C.headD p.1.1.2.length = u) && decide (C.length = sz)).flatMap fun u ↦
                let C := xpComp p.1.1.1 p.1.1.2 S u
                let S₀ := S.filter fun s ↦ C.any fun c ↦ xpUndirAdj p.1.1.1 p.1.1.2 s c
                if decide (S₀.length ≤ p.2.1) then
                  (cols.filter fun φ ↦
                    C.any fun v ↦
                      (List.range p.1.2).any fun cv ↦
                        xpValidExt p.1.1.1 p.1.1.2 S φ S₀ v cv &&
                          let S₁ := xpInsert p.1.1.2.length S₀ v
                          let φ₁ := xpExtendCol S φ v cv S₁
                          (C.filter fun z ↦
                            decide (z ≠ v) &&
                              decide ((xpComp p.1.1.1 p.1.1.2 S₁ z).headD p.1.1.2.length = z)).all
                              fun z ↦ decide (((S₁, z), φ₁) ∈ good)).map fun φ ↦ ((S, u), φ)
                else []
            (good ++ newly).take p.2.2) []
        st.length ≤ p.2.2 ∧ ∀ e ∈ st,
          e.1.1.length ≤ p.2.1 + 1 ∧ (∀ s ∈ e.1.1, s < p.1.1.2.length) ∧
          e.1.2 < p.1.1.2.length ∧ e.2.length ≤ p.2.1 + 1 ∧ ∀ c ∈ e.2, c < p.1.2 := by
      intro t; induction t with
      | zero => exact ⟨Nat.zero_le _, fun _ h ↦ nomatch h⟩
      | succ t ih =>
        dsimp only
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        refine ⟨List.length_take_le _ _, fun e he ↦ ?_⟩
        rcases List.mem_append.mp (List.mem_of_mem_take he) with h1 | h2
        · exact ih.2 e h1
        · simp only [List.mem_flatMap] at h2
          obtain ⟨S, hS, u, hu, hφ⟩ := h2
          have hu_lt : u < p.1.1.2.length := List.mem_range.mp (List.mem_filter.mp hu).1
          split_ifs at hφ
          · obtain ⟨φ, hφf, rfl⟩ := List.mem_map.mp hφ
            have hφc := (List.mem_filter.mp (List.mem_filter.mp hφf).1).1
            obtain ⟨hSs, hSl⟩ := xpSubsets_inv_uncond p.1.1.2.length p.2.1 p.2.2 S hS
            obtain ⟨hφl, hφlt⟩ := xpColorings_inv_uncond p.1.2 S p.2.2 φ hφc
            exact ⟨hSl, hSs.2, hu_lt, hφl ▸ hSl, hφlt⟩
          · exact nomatch hφ
    obtain ⟨hl, hm⟩ := hinv (min i p.1.1.2.length)
    have h1 := encList_le_of_mem_le encEntry
      (2 * (2 * ((p.2.1 + 1) * (2 * p.1.1.2.length + 2)) + 1 + p.1.1.2.length) + 1 +
        (p.2.1 + 1) * (2 * p.1.2 + 2)) _ (fun e he ↦ by
        obtain ⟨hsl, hsu, hu, hφl, hφc⟩ := hm e he
        have hSenc := (encList_unary_le_of_le p.1.1.2.length e.1.1 fun s hs ↦ (hsu s hs).le).trans
          (Nat.mul_le_mul_right _ hsl)
        have hφenc := (encList_unary_le_of_le p.1.2 e.2 fun c hc ↦ (hφc c hc).le).trans
          (Nat.mul_le_mul_right _ hφl)
        simp only [encEntry, length_encPair, encUnary_apply, List.length_replicate]
        omega)
    exact h1.trans (Nat.mul_le_mul_right _ hl)
  have hsubs : ComputableInPolyTime
      (fun p : XPColIn ↦ xpSubsets p.1.1.2.length p.2.1 p.2.2) encIn (encList (encList encUnary)) :=
    computableInPolyTime_xpSubsets.comp
      (by fun_prop : ComputableInPolyTime
        (fun p : XPColIn ↦ ((p.1.1.2.length, p.2.1), p.2.2))
        encIn (encPair (encPair encUnary encUnary) encUnary))
  have hfold := ComputableInPolyTime.foldlWith (encIn := encIn)
    (par := fun p : XPColIn ↦ (p, xpSubsets p.1.1.2.length p.2.1 p.2.2))
    (list := fun p : XPColIn ↦ List.range p.1.1.2.length)
    (init := fun _ ↦ ([] : List ((List ℕ × ℕ) × List ℕ)))
    (step := fun par good idx ↦
      let sz := idx + 1
      let newly := par.2.flatMap fun S ↦
        let cols := (xpColorings par.1.1.2 S par.1.2.2).filter fun φ ↦
          xpProperOn par.1.1.1.1 par.1.1.1.2 S φ
        ((List.range par.1.1.1.2.length).filter fun u ↦
          !decide (u ∈ S) &&
            let C := xpComp par.1.1.1.1 par.1.1.1.2 S u
            decide (C.headD par.1.1.1.2.length = u) && decide (C.length = sz)).flatMap fun u ↦
          let C := xpComp par.1.1.1.1 par.1.1.1.2 S u
          let S₀ := S.filter fun s ↦ C.any fun c ↦ xpUndirAdj par.1.1.1.1 par.1.1.1.2 s c
          if decide (S₀.length ≤ par.1.2.1) then
            (cols.filter fun φ ↦
              C.any fun v ↦
                (List.range par.1.1.2).any fun cv ↦
                  xpValidExt par.1.1.1.1 par.1.1.1.2 S φ S₀ v cv &&
                    let S₁ := xpInsert par.1.1.1.2.length S₀ v
                    let φ₁ := xpExtendCol S φ v cv S₁
                    (C.filter fun z ↦
                      decide (z ≠ v) &&
                        decide ((xpComp par.1.1.1.1 par.1.1.1.2 S₁ z).headD par.1.1.1.2.length =
                          z)).all fun z ↦ decide (((S₁, z), φ₁) ∈ good)).map fun φ ↦ ((S, u), φ)
          else []
      (good ++ newly).take par.1.2.2)
    (ComputableInPolyTime.id'.prod hsubs)
    (by fun_prop)
    (ComputableInPolyTime.const [])
    hstep
    (B := fun p : XPColIn ↦
      p.2.2 * (2 * (2 * (2 * ((p.2.1 + 1) * (2 * p.1.1.2.length + 2)) + 1 + p.1.1.2.length) +
        1 + (p.2.1 + 1) * (2 * p.1.2 + 2)) + 2))
    (PolyBounded.of_forall_le 256 3 fun p ↦ by
      have hn : p.1.1.2.length ≤ (encIn p).length := by
        calc p.1.1.2.length ≤ (encList encNat p.1.1.2).length := length_le_length_encList _ _
          _ ≤ (encIn p).length := by enc_len [encIn, encGV]
      have hk : p.1.2 ≤ (encIn p).length := by
        have : p.1.2 = (encUnary p.1.2).length := by simp [encUnary_apply]
        rw [this]; enc_len [encIn]
      have hw : p.2.1 ≤ (encIn p).length := by
        have : p.2.1 = (encUnary p.2.1).length := by simp [encUnary_apply]
        rw [this]; enc_len [encIn]
      have hP : p.2.2 ≤ (encIn p).length := by
        have : p.2.2 = (encUnary p.2.2).length := by simp [encUnary_apply]
        rw [this]; enc_len [encIn]
      set L := (encIn p).length
      have h1 : p.2.2 * (2 * (2 * (2 * ((p.2.1 + 1) * (2 * p.1.1.2.length + 2)) + 1 +
            p.1.1.2.length) + 1 + (p.2.1 + 1) * (2 * p.1.2 + 2)) + 2) ≤
          L * (2 * (2 * (2 * ((L + 1) * (2 * L + 2)) + 1 + L) + 1 + (L + 1) * (2 * L + 2)) + 2) :=
        Nat.mul_le_mul hP (by
          have ha := Nat.mul_le_mul (show p.2.1 + 1 ≤ L + 1 by omega)
            (show 2 * p.1.1.2.length + 2 ≤ 2 * L + 2 by omega)
          have hb := Nat.mul_le_mul (show p.2.1 + 1 ≤ L + 1 by omega)
            (show 2 * p.1.2 + 2 ≤ 2 * L + 2 by omega)
          omega)
      have h2 : L * (2 * (2 * (2 * ((L + 1) * (2 * L + 2)) + 1 + L) + 1 +
            (L + 1) * (2 * L + 2)) + 2) ≤ 256 * (L + 1) ^ 3 := by
        have : L * (2 * (2 * (2 * ((L + 1) * (2 * L + 2)) + 1 + L) + 1 +
            (L + 1) * (2 * L + 2)) + 2) + (236 * L ^ 3 + 724 * L ^ 2 + 740 * L + 256) =
            256 * (L + 1) ^ 3 := by ring
        omega
      exact h1.trans h2)
    (fun p i _ ↦ hfold_bd p i)
  exact hfold.of_enc_eq fun _ ↦ rfl

private theorem computableInPolyTime_xpCheckWidthAndColor :
    ComputableInPolyTime
      (fun p : (MixedColoringInstance × ℕ) × ℕ ↦ xpCheckWidthAndColor p.1.1 p.1.2 p.2)
      (encPair (encPair encMixedColoringInstance encUnary) encUnary)
      (encPair encBool encBool) := by
  let encIn := encPair (encPair encMixedColoringInstance encUnary) encUnary
  have hG : ComputableInPolyTime
      (fun p : (MixedColoringInstance × ℕ) × ℕ ↦ p.1.1.graph) encIn encMixedGraphInstance := by
    fun_prop
  have hV : ComputableInPolyTime
      (fun p : (MixedColoringInstance × ℕ) × ℕ ↦ p.1.1.graph.vertices.dedup) encIn
      (encList encNat) :=
    computableInPolyTime_dedupNat'.comp (encMixedGraphInstance_vertices_polyTime hG)
  have hk : ComputableInPolyTime
      (fun p : (MixedColoringInstance × ℕ) × ℕ ↦ xpCappedBudget p.1.1) encIn encUnary :=
    computableInPolyTime_xpCappedBudget.comp (by fun_prop)
  have hreps : ComputableInPolyTime
      (fun p : (MixedColoringInstance × ℕ) × ℕ ↦
        (List.range p.1.1.graph.vertices.dedup.length).filter fun u ↦
          decide ((xpComp p.1.1.graph p.1.1.graph.vertices.dedup [] u).headD
            p.1.1.graph.vertices.dedup.length = u))
      encIn (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput
      (ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list encNat).comp hV)) ?_
    let encQ := encPair encIn encUnary
    have hC : ComputableInPolyTime
        (fun q : ((MixedColoringInstance × ℕ) × ℕ) × ℕ ↦
          xpComp q.1.1.1.graph q.1.1.1.graph.vertices.dedup [] q.2)
        encQ (encList encUnary) :=
      computableInPolyTime_xpComp.comp
        ((((hG.comp (by fun_prop)).prod (hV.comp (by fun_prop))).prod
          (ComputableInPolyTime.const [])).prod (by fun_prop))
    exact (ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.decide_ne
        (ComputableInPolyTime.listHeadDWithInput hC
          ((ComputableInPolyTime.length_list encNat).comp
            (hV.comp (ComputableInPolyTime.fst encIn encUnary))))
        (ComputableInPolyTime.snd encIn encUnary))).of_enc_eq fun _ ↦ by simp
  have hwp : ComputableInPolyTime (fun p : (MixedColoringInstance × ℕ) × ℕ ↦ (p.1.2, p.2))
      encIn (encPair encUnary encUnary) := by fun_prop
  have htd : ComputableInPolyTime
      (fun p : (MixedColoringInstance × ℕ) × ℕ ↦
        xpAllHasTD p.1.1.graph p.1.1.graph.vertices.dedup p.1.2 p.2) encIn encBool := by
    have hgood := computableInPolyTime_xpGoodTD.comp ((hG.prod hV).prod hwp)
    refine ComputableInPolyTime.allWithInput hreps ?_
    exact ComputableInPolyTime.decide_mem (hgood.comp (ComputableInPolyTime.fst _ _))
      ((ComputableInPolyTime.const []).prod (ComputableInPolyTime.snd _ _))
  have hdp : ComputableInPolyTime
      (fun p : (MixedColoringInstance × ℕ) × ℕ ↦
        xpAllDP p.1.1.graph p.1.1.graph.vertices.dedup (xpCappedBudget p.1.1) p.1.2 p.2)
      encIn encBool := by
    have hgood := computableInPolyTime_xpGoodCol.comp (((hG.prod hV).prod hk).prod hwp)
    refine ComputableInPolyTime.allWithInput hreps ?_
    exact ComputableInPolyTime.decide_mem (hgood.comp (ComputableInPolyTime.fst _ _))
      (((ComputableInPolyTime.const []).prod (ComputableInPolyTime.snd _ _)).prod
        (ComputableInPolyTime.const []))
  exact (htd.prod hdp).of_enc_eq fun _ ↦ rfl

/-! ### 2. Padded Exponent, Early-Stopping Width Search, and Corollary 16 (`cor:tw-fpt-xp`) -/

/-- Binary-length padding exponent `(2 * w + 4) * |encNat (|V| + 1)|`. -/
private def xpPadExp (a : MixedColoringInstance × ℕ) : ℕ :=
  (2 * a.2 + 4) * (encNat (a.1.graph.vertices.length + 1)).length

private theorem bits_length_bounds : ∀ m : ℕ, 0 < m →
    m < 2 ^ (encNat m).length ∧ 2 ^ (encNat m).length ≤ 2 * m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    rw [encNat_apply]
    by_cases h1 : m = 1
    · subst h1; simp [Nat.bits]
    · have hdiv_pos : 0 < m / 2 := by omega
      have hdiv_lt : m / 2 < m := Nat.div_lt_self hm (by decide)
      obtain ⟨hl, hu⟩ := ih (m / 2) hdiv_lt hdiv_pos
      rw [encNat_apply] at hl hu
      have hlen : m.bits.length = (m / 2).bits.length + 1 := by
        rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
        · have hk : k ≠ 0 := by omega
          have hdiv : 2 * k / 2 = k := by omega
          rw [hdiv, Nat.bit0_bits k hk]; simp
        · have hdiv : (2 * k + 1) / 2 = k := by omega
          rw [hdiv, Nat.bit1_bits k]; simp
      rw [hlen, pow_succ]
      omega

private theorem pow_le_two_pow_xpPadExp (x : MixedColoringInstance) (w : ℕ) :
    (x.graph.vertices.dedup.length + 1) ^ (2 * w + 4) ≤ 2 ^ xpPadExp (x, w) := by
  have hdedup : x.graph.vertices.dedup.length ≤ x.graph.vertices.length :=
    List.Sublist.length_le (List.dedup_sublist _)
  have h1 := (bits_length_bounds (x.graph.vertices.length + 1) (Nat.succ_pos _)).1
  calc (x.graph.vertices.dedup.length + 1) ^ (2 * w + 4)
      ≤ (x.graph.vertices.length + 1) ^ (2 * w + 4) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (2 ^ (encNat (x.graph.vertices.length + 1)).length) ^ (2 * w + 4) :=
        Nat.pow_le_pow_left h1.le _
    _ = 2 ^ ((encNat (x.graph.vertices.length + 1)).length * (2 * w + 4)) := (pow_mul _ _ _).symm
    _ = 2 ^ xpPadExp (x, w) := by unfold xpPadExp; rw [Nat.mul_comm]

private theorem two_pow_mul_xpPadExp_le (D : ℕ) (x : MixedColoringInstance) (w : ℕ) :
    2 ^ (D * xpPadExp (x, w)) ≤
      2 ^ (D * (2 * w + 4)) * ((encMixedColoringInstance x).length + 1) ^ (D * (2 * w + 4)) := by
  have h2 := (bits_length_bounds (x.graph.vertices.length + 1) (Nat.succ_pos _)).2
  have hV : x.graph.vertices.length ≤ (encMixedColoringInstance x).length := by
    calc x.graph.vertices.length ≤ (encMixedGraphInstance x.graph).length :=
          x.graph.length_vertices_le_enc
      _ ≤ (encMixedColoringInstance x).length := by enc_len [encMixedColoringInstance_apply]
  have hbase : 2 ^ (encNat (x.graph.vertices.length + 1)).length ≤
      2 * ((encMixedColoringInstance x).length + 1) := by omega
  calc 2 ^ (D * xpPadExp (x, w))
      = (2 ^ (encNat (x.graph.vertices.length + 1)).length) ^ (D * (2 * w + 4)) := by
          unfold xpPadExp; rw [← pow_mul]; congr 1; ring
    _ ≤ (2 * ((encMixedColoringInstance x).length + 1)) ^ (D * (2 * w + 4)) :=
          Nat.pow_le_pow_left hbase _
    _ = 2 ^ (D * (2 * w + 4)) * ((encMixedColoringInstance x).length + 1) ^ (D * (2 * w + 4)) :=
          Nat.mul_pow _ _ _

private theorem computableInPolyTime_xpPadExp :
    ComputableInPolyTime xpPadExp (encPair encMixedColoringInstance encUnary) encUnary := by
  unfold xpPadExp
  let encA := encPair encMixedColoringInstance encUnary
  have h2w : ComputableInPolyTime (fun a : MixedColoringInstance × ℕ ↦ 2 * a.2 + 4) encA encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) (by fun_prop))
      (ComputableInPolyTime.const 4)
  have hlenB : ComputableInPolyTime
      (fun a : MixedColoringInstance × ℕ ↦ (encNat (a.1.graph.vertices.length + 1)).length)
      encA encUnary := by
    have hbin : ComputableInPolyTime
        (fun a : MixedColoringInstance × ℕ ↦ a.1.graph.vertices.length + 1) encA encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' (by fun_prop) (ComputableInPolyTime.const 1))
    exact ComputableInPolyTime.length_bits.comp
      ((ComputableInPolyTime.of_eq (f := encNat) (encOut := encBits) fun _ ↦ rfl).comp hbin)
  exact ComputableInPolyTime.unary_mul' h2w hlenB

private abbrev XPState : Type := (MixedColoringInstance × ℕ) × (Bool × Bool)

private abbrev encXPState : XPState ↪ List Bool :=
  encPair (encPair encMixedColoringInstance encUnary) (encPair encBool encBool)

/-- Early-stopping width-increment step: once `found = true`, leaves state unchanged in linear
time without invoking `xpCheckWidthAndColor`. -/
private def xpSearchStep (s : XPState) : XPState :=
  if s.2.1 then s
  else
    let res := xpCheckWidthAndColor s.1.1 s.1.2 (2 ^ xpPadExp s.1)
    ((s.1.1, s.1.2 + 1), res)

/-- Full exact `XP(tw)` decision algorithm for `MixedColoring` (zero megatheorems). -/
private def xpTreewidthDecider (x : MixedColoringInstance) : Bool :=
  if !x.graph.isAcyclicBool then false
  else if decide (x.graph.vertices.dedup.length ≤ xpCappedBudget x) then true
  else (xpSearchStep^[x.graph.vertices.length + 1] ((x, 0), (false, false))).2.2

private theorem xpSearchStep_spec (x : MixedColoringInstance)
    (wStar : ℕ)
    (hmin : ∀ w < wStar,
      xpAllHasTD x.graph x.graph.vertices.dedup w (2 ^ xpPadExp (x, w)) = false)
    (hhit : xpAllHasTD x.graph x.graph.vertices.dedup wStar (2 ^ xpPadExp (x, wStar)) = true) :
    ∀ r : ℕ,
      (r ≤ wStar →
        xpSearchStep^[r] ((x, 0), (false, false)) =
          ((x, r), (false,
            if r = 0 then false
            else xpAllDP x.graph x.graph.vertices.dedup (xpCappedBudget x) (r - 1)
              (2 ^ xpPadExp (x, r - 1))))) ∧
      (wStar < r →
        xpSearchStep^[r] ((x, 0), (false, false)) =
          ((x, wStar + 1), (true,
            xpAllDP x.graph x.graph.vertices.dedup (xpCappedBudget x) wStar
              (2 ^ xpPadExp (x, wStar))))) := by
  intro r
  induction r with
  | zero => exact ⟨fun _ ↦ rfl, fun h ↦ absurd h (Nat.not_lt_zero _)⟩
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    constructor
    · intro hr
      have hprev := ih.1 (by omega)
      rw [hprev]
      simp only [xpSearchStep, Bool.false_eq_true, ↓reduceIte, xpCheckWidthAndColor_eq]
      rw [hmin r (by omega)]
      simp
    · intro hr
      by_cases hlt : wStar < r
      · rw [ih.2 hlt]
        simp [xpSearchStep]
      · have heq : r = wStar := by omega
        subst heq
        rw [ih.1 le_rfl]
        simp only [xpSearchStep, Bool.false_eq_true, ↓reduceIte, xpCheckWidthAndColor_eq]
        rw [hhit]

private theorem exists_min_xpAllHasTD (x : MixedColoringInstance) :
    ∃ wStar ≤ x.graph.toMixedGraph.treewidth,
      (∀ w < wStar,
        xpAllHasTD x.graph x.graph.vertices.dedup w (2 ^ xpPadExp (x, w)) = false) ∧
      xpAllHasTD x.graph x.graph.vertices.dedup wStar (2 ^ xpPadExp (x, wStar)) = true := by
  classical
  set tw := x.graph.toMixedGraph.treewidth
  have htw_ok : xpAllHasTD x.graph x.graph.vertices.dedup tw (2 ^ xpPadExp (x, tw)) = true := by
    apply xpAllHasTD_of_treewidth_le le_rfl
    exact (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)).trans (pow_le_two_pow_xpPadExp x tw)
  have hex : ∃ w, xpAllHasTD x.graph x.graph.vertices.dedup w (2 ^ xpPadExp (x, w)) = true :=
    ⟨tw, htw_ok⟩
  refine ⟨Nat.find hex, Nat.find_min' hex htw_ok, fun w hw ↦ ?_, Nat.find_spec hex⟩
  exact Bool.eq_false_iff.mpr (Nat.find_min hex hw)

private theorem xpTreewidthDecider_eq_true_iff (x : MixedColoringInstance) :
    x ∈ MixedColoring ↔ xpTreewidthDecider x = true := by
  rw [mem_MixedColoring_iff]
  unfold xpTreewidthDecider
  by_cases ha : x.graph.isAcyclicBool = true
  · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hacyc : x.graph.toMixedGraph.IsAcyclic :=
      (MixedGraphInstance.isAcyclicBool_eq_true_iff x.graph).mp ha
    by_cases hbig : x.graph.vertices.dedup.length ≤ xpCappedBudget x
    · simp only [decide_eq_true hbig, ↓reduceIte, iff_true]
      have hcard : Fintype.card {v // v ∈ x.graph.vertices} ≤ x.k := by
        rw [← Fintype.card_congr (xpVertEquiv x.graph), Fintype.card_fin]
        exact hbig.trans (Nat.min_le_right _ _)
      exact x.graph.toMixedGraph.colorable_of_isAcyclic_card_le hacyc hcard
    · simp only [decide_eq_false hbig, Bool.false_eq_true, ↓reduceIte]
      have hdedup_le : x.graph.vertices.dedup.length ≤ x.graph.vertices.length :=
        List.Sublist.length_le (List.dedup_sublist _)
      have hcap_lt : xpCappedBudget x < x.graph.vertices.dedup.length := by omega
      have hcap_eq : xpCappedBudget x = x.k := by
        rw [xpCappedBudget_eq] at hcap_lt ⊢; omega
      have htw_le : x.graph.toMixedGraph.treewidth ≤ x.graph.vertices.length := by
        have h1 := x.graph.toMixedGraph.underlyingGraph.treewidth_le_natCard_sub_one
        have h2 : Nat.card {v // v ∈ x.graph.vertices} = x.graph.vertices.dedup.length := by
          rw [Nat.card_eq_fintype_card, ← Fintype.card_congr (xpVertEquiv x.graph),
            Fintype.card_fin]
        rw [MixedGraph.treewidth_eq_underlying]
        omega
      obtain ⟨wStar, hwStar_le, hmin, hhit⟩ := exists_min_xpAllHasTD x
      have hstep := (xpSearchStep_spec x wStar hmin hhit (x.graph.vertices.length + 1)).2 (by omega)
      rw [hstep]
      dsimp only
      rw [hcap_eq]
      constructor
      · intro hcol
        exact xpAllDP_of_xpAllHasTD_and_colorable (by omega)
          (pow_le_two_pow_xpPadExp x wStar) hhit hcol
      · intro hdp
        exact colorable_of_xpAllDP hdp
  · have haf : x.graph.isAcyclicBool = false := Bool.eq_false_iff.mpr ha
    simp only [haf, Bool.not_false, ↓reduceIte, Bool.false_eq_true, iff_false]
    intro hcol
    exact ha ((MixedGraphInstance.isAcyclicBool_eq_true_iff x.graph).mpr hcol.isAcyclic)

/-- **Corollary 16 (`XP(tw)` half, `\label{cor:tw-fpt-xp}`, `paper.tex:770–773`)**:
`MixedColoring` is in `XP` parameterized by treewidth, proved purely under standard Lean axioms
(without any megatheorem). -/
theorem cor_tw_xp :
    MixedColoring ∈ XP encMixedColoringInstance twInstParam := by
  obtain ⟨Cpad, Dpad, hpadO⟩ :=
    ComputableInPolyTime.exists_computableInO_pad
      computableInPolyTime_xpCheckWidthAndColor computableInPolyTime_xpPadExp
  have hnextW_poly : ComputableInPolyTime
      (fun s : XPState ↦ (s.1.1, s.1.2 + 1)) encXPState
      (encPair encMixedColoringInstance encUnary) :=
    (by fun_prop : ComputableInPolyTime (fun s : XPState ↦ s.1.1) encXPState
      encMixedColoringInstance).prod
      (ComputableInPolyTime.unary_add' (by fun_prop) (ComputableInPolyTime.const 1))
  obtain ⟨Tnw, Snw, hTnw, hSnw, hnextWO⟩ := hnextW_poly.exists_computableInO
  obtain ⟨cnw, dnw, hcnw⟩ := hTnw.exists_le
  obtain ⟨cnws, dnws, hcnws⟩ := hSnw.exists_le
  set Dstep := max Dpad (max dnw dnws)
  set Cstep := Cpad + cnw + cnws + 8
  have hstepO : ComputableInO xpSearchStep encXPState encXPState
      (fun s ↦ 4 * (encXPState s).length +
        if s.2.1 then (encXPState s).length
        else Cstep * 2 ^ (Dpad * xpPadExp s.1) *
          ((encXPState s).length + 1) ^ Dstep + (encXPState s).length + 1)
      (fun s ↦ 4 * (encXPState s).length +
        if s.2.1 then (encXPState s).length
        else Cstep * 2 ^ (Dpad * xpPadExp s.1) *
          ((encXPState s).length + 1) ^ Dstep + (encXPState s).length + 1) := by
    have hcond : ComputableInO (fun s : XPState ↦ s.2.1) encXPState encBool
        (fun s ↦ (encXPState s).length) (fun s ↦ (encXPState s).length) :=
      (ComputableInO.fst encBool encBool).comp_linear (ComputableInO.snd _ _)
    have hid : ComputableInO (fun s : XPState ↦ s) encXPState encXPState
        (fun s ↦ (encXPState s).length) (fun s ↦ (encXPState s).length) :=
      ComputableInO.of_eq fun _ ↦ rfl
    have hfirst : ComputableInO (fun s : XPState ↦ s.1) encXPState
        (encPair encMixedColoringInstance encUnary)
        (fun s ↦ (encXPState s).length) (fun s ↦ (encXPState s).length) :=
      ComputableInO.fst _ _
    have hres := hpadO.comp hfirst
    have helse := hnextWO.prod hres
    have hite := hcond.ite hid helse
    refine (hite.of_enc_eq fun _ ↦ rfl).mono 8 (fun s ↦ ?_) (fun s ↦ ?_)
    · have hpair_le : (encPair encMixedColoringInstance encUnary s.1).length ≤
          (encXPState s).length := by enc_len [encXPState]
      have h1_le : 1 ≤ (encXPState s).length + 1 := Nat.succ_pos _
      have h2p : 1 ≤ 2 ^ (Dpad * xpPadExp s.1) := Nat.one_le_two_pow
      have hT_le : Tnw s ≤ cnw * ((encXPState s).length + 1) ^ Dstep :=
        (hcnw s).trans (Nat.mul_le_mul_left cnw (Nat.pow_le_pow_right h1_le (by omega)))
      have hT_le2 : Tnw s ≤ cnw * 2 ^ (Dpad * xpPadExp s.1) *
          ((encXPState s).length + 1) ^ Dstep := by
        calc Tnw s ≤ cnw * ((encXPState s).length + 1) ^ Dstep := hT_le
          _ = cnw * 1 * ((encXPState s).length + 1) ^ Dstep := by ring
          _ ≤ cnw * 2 ^ (Dpad * xpPadExp s.1) * ((encXPState s).length + 1) ^ Dstep :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left cnw h2p)
      have hP_le : Cpad * 2 ^ (Dpad * xpPadExp s.1) *
            ((encPair encMixedColoringInstance encUnary s.1).length + 1) ^ Dpad ≤
          Cpad * 2 ^ (Dpad * xpPadExp s.1) * ((encXPState s).length + 1) ^ Dstep :=
        Nat.mul_le_mul_left _
          ((Nat.pow_le_pow_left (by omega) Dpad).trans (Nat.pow_le_pow_right h1_le (by omega)))
      have hsum : (cnw + Cpad) * (2 ^ (Dpad * xpPadExp s.1) *
            ((encXPState s).length + 1) ^ Dstep) ≤
          Cstep * (2 ^ (Dpad * xpPadExp s.1) * ((encXPState s).length + 1) ^ Dstep) :=
        Nat.mul_le_mul_right _ (by omega)
      have hsp1 : (cnw + Cpad) * (2 ^ (Dpad * xpPadExp s.1) *
            ((encXPState s).length + 1) ^ Dstep) =
          cnw * 2 ^ (Dpad * xpPadExp s.1) * ((encXPState s).length + 1) ^ Dstep +
          Cpad * 2 ^ (Dpad * xpPadExp s.1) * ((encXPState s).length + 1) ^ Dstep := by ring
      have hsp2 : Cstep * (2 ^ (Dpad * xpPadExp s.1) * ((encXPState s).length + 1) ^ Dstep) =
          Cstep * 2 ^ (Dpad * xpPadExp s.1) * ((encXPState s).length + 1) ^ Dstep := by ring
      split_ifs <;> omega
    · have hpair_le : (encPair encMixedColoringInstance encUnary s.1).length ≤
          (encXPState s).length := by enc_len [encXPState]
      have h1_le : 1 ≤ (encXPState s).length + 1 := Nat.succ_pos _
      have h2p : 1 ≤ 2 ^ (Dpad * xpPadExp s.1) := Nat.one_le_two_pow
      have hS_le : Snw s ≤ cnws * ((encXPState s).length + 1) ^ Dstep :=
        (hcnws s).trans (Nat.mul_le_mul_left cnws (Nat.pow_le_pow_right h1_le (by omega)))
      have hS_le2 : Snw s ≤ cnws * 2 ^ (Dpad * xpPadExp s.1) *
          ((encXPState s).length + 1) ^ Dstep := by
        calc Snw s ≤ cnws * ((encXPState s).length + 1) ^ Dstep := hS_le
          _ = cnws * 1 * ((encXPState s).length + 1) ^ Dstep := by ring
          _ ≤ cnws * 2 ^ (Dpad * xpPadExp s.1) * ((encXPState s).length + 1) ^ Dstep :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left cnws h2p)
      have hP_le : Cpad * 2 ^ (Dpad * xpPadExp s.1) *
            ((encPair encMixedColoringInstance encUnary s.1).length + 1) ^ Dpad ≤
          Cpad * 2 ^ (Dpad * xpPadExp s.1) * ((encXPState s).length + 1) ^ Dstep :=
        Nat.mul_le_mul_left _
          ((Nat.pow_le_pow_left (by omega) Dpad).trans (Nat.pow_le_pow_right h1_le (by omega)))
      have hsum : (cnws + Cpad) * (2 ^ (Dpad * xpPadExp s.1) *
            ((encXPState s).length + 1) ^ Dstep) ≤
          Cstep * (2 ^ (Dpad * xpPadExp s.1) * ((encXPState s).length + 1) ^ Dstep) :=
        Nat.mul_le_mul_right _ (by omega)
      have hsp1 : (cnws + Cpad) * (2 ^ (Dpad * xpPadExp s.1) *
            ((encXPState s).length + 1) ^ Dstep) =
          cnws * 2 ^ (Dpad * xpPadExp s.1) * ((encXPState s).length + 1) ^ Dstep +
          Cpad * 2 ^ (Dpad * xpPadExp s.1) * ((encXPState s).length + 1) ^ Dstep := by ring
      have hsp2 : Cstep * (2 ^ (Dpad * xpPadExp s.1) * ((encXPState s).length + 1) ^ Dstep) =
          Cstep * 2 ^ (Dpad * xpPadExp s.1) * ((encXPState s).length + 1) ^ Dstep := by ring
      split_ifs <;> omega
  let encX := encMixedColoringInstance
  have hn_poly : ComputableInPolyTime (fun x : MixedColoringInstance ↦ x.graph.vertices.length + 1)
      encX encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' (by fun_prop) (ComputableInPolyTime.const 1))
  obtain ⟨Tn, Sn, hTn, hSn, hnO⟩ := hn_poly.exists_computableInO
  obtain ⟨cn, dn, hcn⟩ := hTn.exists_le
  obtain ⟨cns, dns, hcns⟩ := hSn.exists_le
  have hinitO : ComputableInO (fun x : MixedColoringInstance ↦ ((x, 0), (false, false)))
      encX encXPState (fun x ↦ (encX x).length + 1) (fun x ↦ (encX x).length + 1) := by
    have h1 := ((ComputableInO.of_eq (f := id) (encIn := encX) (encMid := encX) fun _ ↦ rfl).prod
      (ComputableInO.const (encIn := encX) (encMid := encUnary) 0)).prod
      (ComputableInO.const (encIn := encX) (encMid := encPair encBool encBool) (false, false))
    exact h1.mono 8 (fun _ ↦ by omega) (fun _ ↦ by omega)
  let E (w : ℕ) : ℕ := Dpad * (2 * w + 4) + Dstep + 2
  let F (w : ℕ) : ℕ := (Cstep + 1) * 17 ^ (Dstep + 1) * 2 ^ (Dpad * (2 * w + 4)) + 64
  have htraj : ∀ (x : MixedColoringInstance) (k : ℕ), k ≤ x.graph.vertices.length + 1 →
      let s := xpSearchStep^[k] ((x, 0), (false, false))
      (encXPState s).length ≤ 16 * ((encX x).length + 1) ∧
      (4 * (encXPState s).length +
        if s.2.1 then (encXPState s).length
        else Cstep * 2 ^ (Dpad * xpPadExp s.1) *
          ((encXPState s).length + 1) ^ Dstep + (encXPState s).length + 1) ≤
      F (twInstParam x) * ((encX x).length + 1) ^ E (twInstParam x) := by
    intro x k hk
    obtain ⟨wStar, hwStar_le, hmin, hhit⟩ := exists_min_xpAllHasTD x
    have hspec := xpSearchStep_spec x wStar hmin hhit k
    set L := (encX x).length + 1
    have hL1 : 1 ≤ L := Nat.succ_pos _
    have hV_le : x.graph.vertices.length ≤ (encMixedColoringInstance x).length := by
      calc x.graph.vertices.length ≤ (encMixedGraphInstance x.graph).length :=
            x.graph.length_vertices_le_enc
        _ ≤ (encMixedColoringInstance x).length := by enc_len [encMixedColoringInstance_apply]
    have htw_le_V : twInstParam x ≤ x.graph.vertices.length := by
      have h1 := x.graph.toMixedGraph.underlyingGraph.treewidth_le_natCard_sub_one
      have h2 : Nat.card {v // v ∈ x.graph.vertices} = x.graph.vertices.dedup.length := by
        rw [Nat.card_eq_fintype_card, ← Fintype.card_congr (xpVertEquiv x.graph),
          Fintype.card_fin]
      have h3 : x.graph.vertices.dedup.length ≤ x.graph.vertices.length :=
        List.Sublist.length_le (List.dedup_sublist _)
      rw [twInstParam_eq, MixedGraph.treewidth_eq_underlying]
      omega
    by_cases hkw : k ≤ wStar
    · rw [hspec.1 hkw]
      have hs_len : (encXPState ((x, k), (false,
          if k = 0 then false
          else xpAllDP x.graph x.graph.vertices.dedup (xpCappedBudget x) (k - 1)
            (2 ^ xpPadExp (x, k - 1))))).length ≤ 16 * L := by
        simp only [encXPState, length_encPair, encUnary_apply, List.length_replicate,
          encBool_apply, List.length_singleton, L, encX]
        omega
      refine ⟨hs_len, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hs1_len : (encXPState ((x, k), (false,
          if k = 0 then false
          else xpAllDP x.graph x.graph.vertices.dedup (xpCappedBudget x) (k - 1)
            (2 ^ xpPadExp (x, k - 1))))).length + 1 ≤ 17 * L := by omega
      have hk_tw : k ≤ twInstParam x := hkw.trans hwStar_le
      have hexp_le : xpPadExp (x, k) ≤ xpPadExp (x, twInstParam x) := by
        unfold xpPadExp
        exact Nat.mul_le_mul_right _ (by omega)
      have h2pow : 2 ^ (Dpad * xpPadExp (x, k)) ≤
          2 ^ (Dpad * (2 * twInstParam x + 4)) * L ^ (Dpad * (2 * twInstParam x + 4)) :=
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left Dpad hexp_le)).trans
          (two_pow_mul_xpPadExp_le Dpad x (twInstParam x))
      have hpoly : ((encXPState ((x, k), (false,
            if k = 0 then false
            else xpAllDP x.graph x.graph.vertices.dedup (xpCappedBudget x) (k - 1)
              (2 ^ xpPadExp (x, k - 1))))).length + 1) ^ Dstep ≤ 17 ^ Dstep * L ^ Dstep := by
        calc _ ≤ (17 * L) ^ Dstep := Nat.pow_le_pow_left hs1_len Dstep
          _ = 17 ^ Dstep * L ^ Dstep := Nat.mul_pow _ _ _
      have hmain : Cstep * 2 ^ (Dpad * xpPadExp (x, k)) *
            ((encXPState ((x, k), (false,
              if k = 0 then false
              else xpAllDP x.graph x.graph.vertices.dedup (xpCappedBudget x) (k - 1)
                (2 ^ xpPadExp (x, k - 1))))).length + 1) ^ Dstep ≤
          Cstep * 17 ^ Dstep * 2 ^ (Dpad * (2 * twInstParam x + 4)) * L ^ E (twInstParam x) := by
        have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left Cstep h2pow) hpoly
        calc _ ≤ (Cstep * (2 ^ (Dpad * (2 * twInstParam x + 4)) *
                L ^ (Dpad * (2 * twInstParam x + 4)))) * (17 ^ Dstep * L ^ Dstep) := h1
          _ = Cstep * 17 ^ Dstep * 2 ^ (Dpad * (2 * twInstParam x + 4)) *
                (L ^ (Dpad * (2 * twInstParam x + 4)) * L ^ Dstep) := by ring
          _ = Cstep * 17 ^ Dstep * 2 ^ (Dpad * (2 * twInstParam x + 4)) *
                L ^ (Dpad * (2 * twInstParam x + 4) + Dstep) := by rw [← pow_add]
          _ ≤ Cstep * 17 ^ Dstep * 2 ^ (Dpad * (2 * twInstParam x + 4)) *
                L ^ E (twInstParam x) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1 (by dsimp only [E]; omega))
      have h17_le : 17 ^ Dstep ≤ 17 ^ (Dstep + 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have h17p : 17 ≤ 17 ^ (Dstep + 1) := Nat.le_self_pow (Nat.succ_ne_zero Dstep) 17
      have h2p : 1 ≤ 2 ^ (Dpad * (2 * twInstParam x + 4)) := Nat.one_le_two_pow
      have hgap : Cstep * 17 ^ Dstep * 2 ^ (Dpad * (2 * twInstParam x + 4)) + 17 ≤
          (Cstep + 1) * 17 ^ (Dstep + 1) * 2 ^ (Dpad * (2 * twInstParam x + 4)) := by
        have h1 : (Cstep + 1) * 17 ^ (Dstep + 1) =
            Cstep * 17 ^ (Dstep + 1) + 17 ^ (Dstep + 1) := by ring
        have h2 : Cstep * 17 ^ Dstep ≤ Cstep * 17 ^ (Dstep + 1) :=
          Nat.mul_le_mul_left Cstep h17_le
        have h3 := Nat.mul_le_mul_right (2 ^ (Dpad * (2 * twInstParam x + 4)))
          (show Cstep * 17 ^ Dstep + 17 ≤ (Cstep + 1) * 17 ^ (Dstep + 1) by omega)
        have h4 : (Cstep * 17 ^ Dstep + 17) * 2 ^ (Dpad * (2 * twInstParam x + 4)) =
            Cstep * 17 ^ Dstep * 2 ^ (Dpad * (2 * twInstParam x + 4)) +
            17 * 2 ^ (Dpad * (2 * twInstParam x + 4)) := by ring
        have h5 : 17 ≤ 17 * 2 ^ (Dpad * (2 * twInstParam x + 4)) :=
          Nat.le_mul_of_pos_right 17 h2p
        omega
      have hL_pow : L ≤ L ^ E (twInstParam x) := Nat.le_self_pow (by dsimp only [E]; omega) L
      have htot : (Cstep * 17 ^ Dstep * 2 ^ (Dpad * (2 * twInstParam x + 4)) + 81) *
          L ^ E (twInstParam x) ≤ F (twInstParam x) * L ^ E (twInstParam x) := by
        refine Nat.mul_le_mul_right _ ?_
        dsimp only [F]
        omega
      have hsp : (Cstep * 17 ^ Dstep * 2 ^ (Dpad * (2 * twInstParam x + 4)) + 81) *
          L ^ E (twInstParam x) =
          Cstep * 17 ^ Dstep * 2 ^ (Dpad * (2 * twInstParam x + 4)) * L ^ E (twInstParam x) +
          81 * L ^ E (twInstParam x) := by ring
      omega
    · rw [hspec.2 (by omega)]
      have hs_len : (encXPState ((x, wStar + 1), (true,
          xpAllDP x.graph x.graph.vertices.dedup (xpCappedBudget x) wStar
            (2 ^ xpPadExp (x, wStar))))).length ≤ 16 * L := by
        simp only [encXPState, length_encPair, encUnary_apply, List.length_replicate,
          encBool_apply, List.length_singleton, L, encX]
        omega
      refine ⟨hs_len, ?_⟩
      simp only [↓reduceIte]
      have hL_pow : L ≤ L ^ E (twInstParam x) := Nat.le_self_pow (by dsimp only [E]; omega) L
      have hF_ge : 80 ≤ F (twInstParam x) := by
        dsimp only [F]
        have h17p : 17 ≤ 17 ^ (Dstep + 1) := Nat.le_self_pow (Nat.succ_ne_zero Dstep) 17
        have h2p : 1 ≤ 2 ^ (Dpad * (2 * twInstParam x + 4)) := Nat.one_le_two_pow
        have h1 : 17 ≤ (Cstep + 1) * 17 ^ (Dstep + 1) * 2 ^ (Dpad * (2 * twInstParam x + 4)) := by
          have ha : 17 ≤ (Cstep + 1) * 17 ^ (Dstep + 1) :=
            h17p.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
          exact ha.trans (Nat.le_mul_of_pos_right _ h2p)
        omega
      have h80 := Nat.mul_le_mul hF_ge hL_pow
      omega
  have hiterO := ComputableInO.iterate hnO hinitO hstepO
    (R := fun x ↦ F (twInstParam x) * ((encX x).length + 1) ^ E (twInstParam x))
    (Q := fun x ↦ F (twInstParam x) * ((encX x).length + 1) ^ E (twInstParam x))
    (B := fun x ↦ 16 * ((encX x).length + 1))
    (fun x k hk ↦ (htraj x k hk).2)
    (fun x k hk ↦ (htraj x k hk).2)
    (fun x k hk ↦ (htraj x k hk).1)
  have hansO : ComputableInO
      (fun x : MixedColoringInstance ↦
        (xpSearchStep^[x.graph.vertices.length + 1] ((x, 0), (false, false))).2.2)
      encX encBool
      (fun x ↦ Tn x + ((encX x).length + 1) +
        (x.graph.vertices.length + 1 + 1) *
          (F (twInstParam x) * ((encX x).length + 1) ^ E (twInstParam x) +
            16 * ((encX x).length + 1) +
            ((encNat (x.graph.vertices.length + 1)).length + 1) ^ 2))
      (fun x ↦ Sn x + ((encX x).length + 1) +
        F (twInstParam x) * ((encX x).length + 1) ^ E (twInstParam x) +
        16 * ((encX x).length + 1) + (encNat (x.graph.vertices.length + 1)).length) :=
    ((ComputableInO.snd encBool encBool).comp_linear
      ((ComputableInO.snd (encPair encX encUnary) (encPair encBool encBool)).comp_linear hiterO))
  have hacyc_poly : ComputableInPolyTime (fun x : MixedColoringInstance ↦ !x.graph.isAcyclicBool)
      encX encBool :=
    ComputableInPolyTime.bool_not.comp
      (MixedGraphInstance.computableInPolyTime_isAcyclicBool.comp (by fun_prop))
  have hbig_poly : ComputableInPolyTime
      (fun x : MixedColoringInstance ↦ decide (x.graph.vertices.dedup.length ≤ xpCappedBudget x))
      encX encBool :=
    ComputableInPolyTime.unary_le'
      ((ComputableInPolyTime.length_list encNat).comp
        (computableInPolyTime_dedupNat'.comp (by fun_prop)))
      computableInPolyTime_xpCappedBudget
  obtain ⟨T1, S1, hT1, hS1, hacycO⟩ := hacyc_poly.exists_computableInO
  obtain ⟨T2, S2, hT2, hS2, hbigO⟩ := hbig_poly.exists_computableInO
  obtain ⟨c1, d1, hc1⟩ := hT1.exists_le; obtain ⟨c1s, d1s, hc1s⟩ := hS1.exists_le
  obtain ⟨c2, d2, hc2⟩ := hT2.exists_le; obtain ⟨c2s, d2s, hc2s⟩ := hS2.exists_le
  have hdecO := hacycO.ite (ComputableInO.const false)
    (hbigO.ite (ComputableInO.const true) hansO)
  let eFin (w : ℕ) : ℕ := max (max (max d1 d1s) (max d2 d2s)) (max (max dn dns) (E w + 3)) + 2
  let fFin (w : ℕ) : ℕ := (c1 + c1s + c2 + c2s + cn + cns + 64) * (F w + 64)
  have hfinal : ComputableInO xpTreewidthDecider encX encBool
      (fun x ↦ fFin (twInstParam x) * ((encX x).length + 1) ^ eFin (twInstParam x))
      (fun x ↦ fFin (twInstParam x) * ((encX x).length + 1) ^ eFin (twInstParam x)) := by
    refine (hdecO.of_enc_eq fun _ ↦ rfl).mono_le (fun x ↦ ?_) (fun x ↦ ?_)
    · set L := (encX x).length + 1
      have hL1 : 1 ≤ L := Nat.succ_pos _
      have hV_le : x.graph.vertices.length ≤ (encX x).length := by
        calc x.graph.vertices.length ≤ (encMixedGraphInstance x.graph).length :=
              x.graph.length_vertices_le_enc
          _ ≤ (encX x).length := by enc_len [encX, encMixedColoringInstance_apply]
      have hbits_le : (encNat (x.graph.vertices.length + 1)).length + 1 ≤ 2 * L := by
        have h2 := (bits_length_bounds (x.graph.vertices.length + 1) (Nat.succ_pos _)).2
        have hlt := Nat.lt_two_pow_self (n := (encNat (x.graph.vertices.length + 1)).length)
        dsimp only [L]; omega
      have hEpow : ∀ d ≤ eFin (twInstParam x), L ^ d ≤ L ^ eFin (twInstParam x) := fun d hd ↦
        Nat.pow_le_pow_right hL1 hd
      have hT1_le : T1 x ≤ c1 * L ^ eFin (twInstParam x) :=
        (hc1 x).trans (Nat.mul_le_mul_left c1 (hEpow d1 (by dsimp only [eFin]; omega)))
      have hT2_le : T2 x ≤ c2 * L ^ eFin (twInstParam x) :=
        (hc2 x).trans (Nat.mul_le_mul_left c2 (hEpow d2 (by dsimp only [eFin]; omega)))
      have hTn_le : Tn x ≤ cn * L ^ eFin (twInstParam x) :=
        (hcn x).trans (Nat.mul_le_mul_left cn (hEpow dn (by dsimp only [eFin]; omega)))
      have hiter_le : (x.graph.vertices.length + 1 + 1) *
            (F (twInstParam x) * L ^ E (twInstParam x) + 16 * L +
              ((encNat (x.graph.vertices.length + 1)).length + 1) ^ 2) ≤
          2 * (F (twInstParam x) + 20) * L ^ eFin (twInstParam x) := by
        have h1 : x.graph.vertices.length + 1 + 1 ≤ 2 * L := by dsimp only [L]; omega
        have h2 : ((encNat (x.graph.vertices.length + 1)).length + 1) ^ 2 ≤ 4 * L ^ 2 := by
          calc _ ≤ (2 * L) ^ 2 := Nat.pow_le_pow_left hbits_le 2
            _ = 4 * L ^ 2 := by ring
        have h3 : L ^ E (twInstParam x) ≤ L ^ (E (twInstParam x) + 2) :=
          Nat.pow_le_pow_right hL1 (by omega)
        have h4 : L ≤ L ^ (E (twInstParam x) + 2) := Nat.le_self_pow (by omega) L
        have h5 : L ^ 2 ≤ L ^ (E (twInstParam x) + 2) := Nat.pow_le_pow_right hL1 (by omega)
        have hmid : F (twInstParam x) * L ^ E (twInstParam x) + 16 * L +
              ((encNat (x.graph.vertices.length + 1)).length + 1) ^ 2 ≤
            (F (twInstParam x) + 20) * L ^ (E (twInstParam x) + 2) := by
          have ha := Nat.mul_le_mul_left (F (twInstParam x)) h3
          have hsp : (F (twInstParam x) + 20) * L ^ (E (twInstParam x) + 2) =
              F (twInstParam x) * L ^ (E (twInstParam x) + 2) +
              20 * L ^ (E (twInstParam x) + 2) := by ring
          omega
        calc _ ≤ (2 * L) * ((F (twInstParam x) + 20) * L ^ (E (twInstParam x) + 2)) :=
              Nat.mul_le_mul h1 hmid
          _ = 2 * (F (twInstParam x) + 20) * (L * L ^ (E (twInstParam x) + 2)) := by ring
          _ = 2 * (F (twInstParam x) + 20) * L ^ (E (twInstParam x) + 3) := by rw [← pow_succ']
          _ ≤ 2 * (F (twInstParam x) + 20) * L ^ eFin (twInstParam x) :=
              Nat.mul_le_mul_left _ (hEpow _ (by dsimp only [eFin]; omega))
      have hL_le : L ≤ L ^ eFin (twInstParam x) := Nat.le_self_pow (by dsimp only [eFin]; omega) L
      have hcoef : c1 + c2 + cn + 2 * (F (twInstParam x) + 20) + 4 ≤ fFin (twInstParam x) := by
        dsimp only [fFin]
        have h1 : (c1 + c1s + c2 + c2s + cn + cns + 64) * (F (twInstParam x) + 64) =
            (c1 + c1s + c2 + c2s + cn + cns + 64) * F (twInstParam x) +
            64 * (c1 + c1s + c2 + c2s + cn + cns + 64) := by ring
        have h2 : 2 * F (twInstParam x) ≤
            (c1 + c1s + c2 + c2s + cn + cns + 64) * F (twInstParam x) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      have hbound := Nat.mul_le_mul_right (L ^ eFin (twInstParam x)) hcoef
      have hsp : (c1 + c2 + cn + 2 * (F (twInstParam x) + 20) + 4) * L ^ eFin (twInstParam x) =
          c1 * L ^ eFin (twInstParam x) + c2 * L ^ eFin (twInstParam x) +
          cn * L ^ eFin (twInstParam x) +
          2 * (F (twInstParam x) + 20) * L ^ eFin (twInstParam x) +
          4 * L ^ eFin (twInstParam x) := by ring
      split_ifs <;> omega
    · set L := (encX x).length + 1
      have hL1 : 1 ≤ L := Nat.succ_pos _
      have hV_le : x.graph.vertices.length ≤ (encX x).length := by
        calc x.graph.vertices.length ≤ (encMixedGraphInstance x.graph).length :=
              x.graph.length_vertices_le_enc
          _ ≤ (encX x).length := by enc_len [encX, encMixedColoringInstance_apply]
      have hbits_le : (encNat (x.graph.vertices.length + 1)).length ≤ 2 * L := by
        have := (bits_length_bounds (x.graph.vertices.length + 1) (Nat.succ_pos _)).2
        have hlt := Nat.lt_two_pow_self (n := (encNat (x.graph.vertices.length + 1)).length)
        dsimp only [L]; omega
      have hEpow : ∀ d ≤ eFin (twInstParam x), L ^ d ≤ L ^ eFin (twInstParam x) := fun d hd ↦
        Nat.pow_le_pow_right hL1 hd
      have hS1_le : S1 x ≤ c1s * L ^ eFin (twInstParam x) :=
        (hc1s x).trans (Nat.mul_le_mul_left c1s (hEpow d1s (by dsimp only [eFin]; omega)))
      have hS2_le : S2 x ≤ c2s * L ^ eFin (twInstParam x) :=
        (hc2s x).trans (Nat.mul_le_mul_left c2s (hEpow d2s (by dsimp only [eFin]; omega)))
      have hSn_le : Sn x ≤ cns * L ^ eFin (twInstParam x) :=
        (hcns x).trans (Nat.mul_le_mul_left cns (hEpow dns (by dsimp only [eFin]; omega)))
      have hF_le : F (twInstParam x) * L ^ E (twInstParam x) ≤
          F (twInstParam x) * L ^ eFin (twInstParam x) :=
        Nat.mul_le_mul_left _ (hEpow _ (by dsimp only [eFin]; omega))
      have hL_le : L ≤ L ^ eFin (twInstParam x) := Nat.le_self_pow (by dsimp only [eFin]; omega) L
      have hcoef : c1s + c2s + cns + F (twInstParam x) + 24 ≤ fFin (twInstParam x) := by
        dsimp only [fFin]
        have h1 : (c1 + c1s + c2 + c2s + cn + cns + 64) * (F (twInstParam x) + 64) =
            (c1 + c1s + c2 + c2s + cn + cns + 64) * F (twInstParam x) +
            64 * (c1 + c1s + c2 + c2s + cn + cns + 64) := by ring
        have h2 : F (twInstParam x) ≤
            (c1 + c1s + c2 + c2s + cn + cns + 64) * F (twInstParam x) :=
          Nat.le_mul_of_pos_left _ (by omega)
        omega
      have hbound := Nat.mul_le_mul_right (L ^ eFin (twInstParam x)) hcoef
      have hsp : (c1s + c2s + cns + F (twInstParam x) + 24) * L ^ eFin (twInstParam x) =
          c1s * L ^ eFin (twInstParam x) + c2s * L ^ eFin (twInstParam x) +
          cns * L ^ eFin (twInstParam x) + F (twInstParam x) * L ^ eFin (twInstParam x) +
          24 * L ^ eFin (twInstParam x) := by ring
      split_ifs <;> omega
  exact mem_XP_iff_exists_computableInO.mpr
    ⟨xpTreewidthDecider, fFin, eFin, hfinal, xpTreewidthDecider_eq_true_iff⟩

/-- **Corollary 16 (`\label{cor:tw-fpt-xp}`, `paper.tex:770–773`)**:
`MixedColoring` is `FPT` parameterized by treewidth plus chromatic number, and `XP` parameterized
by treewidth. -/
theorem cor_tw_fpt_xp :
    MixedColoring ∈ FPT encMixedColoringInstance (fun x ↦ twInstParam x + chiInstParam x) ∧
    MixedColoring ∈ XP encMixedColoringInstance twInstParam :=
  ⟨cor_tw_fpt, cor_tw_xp⟩

end Papers.arxiv_2604_15274
