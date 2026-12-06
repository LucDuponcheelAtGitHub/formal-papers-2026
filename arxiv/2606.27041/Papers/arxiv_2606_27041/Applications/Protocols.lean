module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandru Oltean, Bogdan Macovei, Ioana
   Leuştean, "Formalizing a Many-Sorted Hybrid Polyadic Modal Logic in Lean", arXiv:2606.27041,
   https://arxiv.org/abs/2606.27041. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_27041.Semantics

/-!
# Verification of Security Protocols: BAN Logic (NSPK) and Hybrid Epistemic Protocols (OSS)

This module formalizes Section 4.3 of *Formalizing a Many-Sorted Hybrid Polyadic Modal Logic in
Lean* (`arXiv:2606.27041`), covering both security-protocol applications:

1. **BAN Logic (`BAN`)**: many-sorted signature for agents, messages, and BAN formulas; the
   message-meaning (`MMSK`, `MMPK`), nonce-verification (`NV`), and jurisdiction (`JR`) axiom
   schemas; the Needham–Schroeder Public Key (`NSPK_mutual_authentication`) derivation; and a
   concrete sound Kripke frame `banStandardFrame ∈ Fr(Λ_BAN)`.
2. **Hybrid Logic for Security Protocols (`Protocols`)**: many-sorted signature combining
   send/receive dynamic actions with explicit knowledge (`X`), belief (`B`), and knowledge (`K`);
   the One-Sided Secrecy (`OSS`) axioms and derivation; and a concrete sound Kripke frame
   `protStandardFrame ∈ Fr(Λ_Prot)`.

## Main definitions

- `BANSort`, `BANOp`, `banSymbols`, `BANAxiom`, `banAxioms`, `BANProof`: BAN logic embedding.
- `banStandardFrame`: concrete sound Kripke frame validating `banAxioms`.
- `ProtSort`, `ProtOp`, `protSymbols`, `ProtAxiom`, `protAxioms`, `ProtProof`: hybrid epistemic
  protocol logic embedding.
- `protStandardFrame`: concrete sound Kripke frame validating `protAxioms`.

## Main results

- `BAN.nspkMutualAuthentication`: Needham–Schroeder Public Key mutual authentication proof.
- `BAN.banStandardFrame_mem_frClass` and `BAN.nspk_mutual_authentication_semantic`: soundness of
  BAN and NSPK via Theorem 1 (`soundness`).
- `Protocols.ossCorrect`: verification of the One-Sided Secrecy (`OSS`) protocol property.
- `Protocols.protStandardFrame_mem_frClass` and `Protocols.oss_correct_semantic`: soundness of
  the hybrid protocol logic and `OSS` via Theorem 1 (`soundness`).
-/

public section

namespace Papers.arxiv_2606_27041

/-! ### Part 1: Embedding of BAN Logic and NSPK Mutual Authentication (Section 4.3) -/

/-- Sorts of the BAN logic signature (`Agent`, `Message`, `Formula`, Section 4.3). -/
inductive BANSort : Type
  /-- Protocol principals (`Agent`). -/
  | agent : BANSort
  /-- Cryptographic messages (`Message`). -/
  | message : BANSort
  /-- BAN assertions (`Formula`). -/
  | formula : BANSort
deriving DecidableEq

/-- Polyadic modal operators of the BAN logic signature (Section 4.3). -/
inductive BANOp : List BANSort → BANSort → Type
  /-- Shared-key message `"<->"(Agent, Message, Agent)` (`shareKey`). -/
  | shareKey : BANOp [.agent, .message, .agent] .message
  /-- Encrypted message `"enc"(Message, Message)` (`encrypt`). -/
  | encrypt : BANOp [.message, .message] .message
  /-- Public key `pk(Agent) : Message`. -/
  | pubKey : BANOp [.agent] .message
  /-- Secret (private) key `sk(Agent) : Message`. -/
  | secKey : BANOp [.agent] .message
  /-- Subsort embedding `ι : Message → Formula`. -/
  | msg2Form : BANOp [.message] .formula
  /-- Belief modality `"|≡"(Agent, Formula)` (`believes`). -/
  | believes : BANOp [.agent, .formula] .formula
  /-- Once-said modality `"|~"(Agent, Formula)` (`oncesaid`). -/
  | oncesaid : BANOp [.agent, .formula] .formula
  /-- Sees modality `"◁"(Agent, Formula)` (`sees`). -/
  | sees : BANOp [.agent, .formula] .formula
  /-- Freshness (nonce) modality `"#"(Message)` (`nonce`). -/
  | nonce : BANOp [.message] .formula
  /-- Jurisdiction modality `"|=>"(Agent, Formula)` (`jurisdiction`). -/
  | jurisdiction : BANOp [.agent, .formula] .formula

/-- Constant nominals of `BAN`: built-in `String` names for agents and messages. -/
@[expose] def BANCtNom : BANSort → Type
  | .agent => String
  | .message => String
  | .formula => PEmpty

/-- Signature of the BAN logic application. -/
abbrev banSig : Signature.{0} where
  S := BANSort
  Op := BANOp
  ctNom := BANCtNom

/-- Symbol table of the BAN logic application (`BAN : Symbols`). -/
abbrev banSymbols : Symbols.{0} where
  sig := banSig
  prop := fun _ ↦ String
  nom := fun _ ↦ String
  svar := fun _ ↦ String

/-- Formulas of sort `s` in the BAN logic signature (`BANForm`). -/
abbrev BANForm (s : BANSort) : Type :=
  Form banSymbols s

namespace BAN

/-- Agent constant nominal. -/
@[expose] def agentLit (a : String) : BANForm .agent :=
  .nom (.ctNom a)

/-- Message constant nominal. -/
@[expose] def msgLit (m : String) : BANForm .message :=
  .nom (.ctNom m)

/-- Shared key `i <->_k j`. -/
@[expose] def shareKey (i : BANForm .agent) (k : BANForm .message) (j : BANForm .agent) :
    BANForm .message :=
  .appl BANOp.shareKey (.cons i (.cons k j))

/-- Encrypted message `⦃m⦄_k`. -/
@[expose] def encrypt (m k : BANForm .message) : BANForm .message :=
  .appl BANOp.encrypt (.cons m k)

/-- Public key `pk(i)`. -/
@[expose] def pubKey (i : BANForm .agent) : BANForm .message :=
  .appl BANOp.pubKey i

/-- Secret key `sk(i)`. -/
@[expose] def secKey (i : BANForm .agent) : BANForm .message :=
  .appl BANOp.secKey i

/-- Subsort embedding `ι m`. -/
@[expose] def msg2Form (m : BANForm .message) : BANForm .formula :=
  .appl BANOp.msg2Form m

/-- Belief assertion `i |≡ φ`. -/
@[expose] def believes (i : BANForm .agent) (φ : BANForm .formula) : BANForm .formula :=
  .appl BANOp.believes (.cons i φ)

/-- Once-said assertion `i |~ φ`. -/
@[expose] def oncesaid (i : BANForm .agent) (φ : BANForm .formula) : BANForm .formula :=
  .appl BANOp.oncesaid (.cons i φ)

/-- Sees assertion `i ◁ φ`. -/
@[expose] def sees (i : BANForm .agent) (φ : BANForm .formula) : BANForm .formula :=
  .appl BANOp.sees (.cons i φ)

/-- Freshness assertion `#(m)`. -/
@[expose] def nonce (m : BANForm .message) : BANForm .formula :=
  .appl BANOp.nonce m

/-- Jurisdiction assertion `i |=> φ`. -/
@[expose] def jurisdiction (i : BANForm .agent) (φ : BANForm .formula) : BANForm .formula :=
  .appl BANOp.jurisdiction (.cons i φ)

/-- BAN logic axiom schemas (Section 4.3): `MMSK`, `MMPK`, `NV`, and `JR`. -/
inductive BANAxiom : {s : BANSort} → BANForm s → Type
  /-- Message Meaning for Shared Keys (`MMSK`, Section 4.3). -/
  | mmsk {i j : BANForm .agent} {m k : BANForm .message} :
      BANAxiom
        ((believes i (msg2Form (shareKey i k j))).imp
          ((sees i (msg2Form (encrypt m k))).imp (believes i (oncesaid j (msg2Form m)))))
  /-- Message Meaning for Public Keys (`MMPK`, Section 4.3). -/
  | mmpk {i j : BANForm .agent} {m : BANForm .message} :
      BANAxiom
        ((believes i (msg2Form (pubKey j))).imp
          ((sees i (msg2Form (encrypt m (secKey j)))).imp
            (believes i (oncesaid j (msg2Form m)))))
  /-- Nonce Verification (`NV`, Section 4.3). -/
  | nv {i j : BANForm .agent} {m : BANForm .message} :
      BANAxiom
        ((believes i (oncesaid j (msg2Form m))).imp
          ((believes i (nonce m)).imp (believes i (believes j (msg2Form m)))))
  /-- Jurisdiction (`JR`). -/
  | jr {i j : BANForm .agent} {φ : BANForm .formula} :
      BANAxiom
        ((believes i (jurisdiction j φ)).imp
          ((believes i (believes j φ)).imp (believes i φ)))

/-- BAN axiomatic extension. -/
@[expose] def banAxioms : AxiomSet banSymbols :=
  fun _ ↦ { φ | Nonempty (BANAxiom φ) }

/-- Proofs in $\mathcal{H}_{\mathrm{BAN}}(@, \forall) + \Lambda_{\mathrm{BAN}}$ (`BANProof`). -/
abbrev BANProof {s : BANSort} (φ : BANForm s) : Type :=
  Proof banAxioms s φ

/-- Nonce-verification derived rule (`NV`, Section 4.3). -/
def nvRule {i j : BANForm .agent} {m : BANForm .message}
    (h₁ : BANProof (believes i (oncesaid j (msg2Form m))))
    (h₂ : BANProof (believes i (nonce m))) :
    BANProof (believes i (believes j (msg2Form m))) :=
  .mp (.mp (.ax ⟨BANAxiom.nv⟩) h₁) h₂

/-- Needham–Schroeder Public Key mutual authentication theorem (`NSPK_mutual_authentication`,
Section 4.3): from `B ◁ ι ⦃nB⦄sk(A)`, `B |≡ ι pk(A)`, and `B |≡ #(nB)`, derive
`B |≡ (A |≡ ι nB)`. -/
def nspkMutualAuthentication {A B : BANForm .agent} {nB : BANForm .message}
    (p₃ : BANProof (sees B (msg2Form (encrypt nB (secKey A)))))
    (a₁ : BANProof (believes B (msg2Form (pubKey A))))
    (a₂ : BANProof (believes B (nonce nB))) :
    BANProof (believes B (believes A (msg2Form nB))) := by
  let h₁ : BANProof
      ((believes B (msg2Form (pubKey A))).imp
        ((sees B (msg2Form (encrypt nB (secKey A)))).imp
          (believes B (oncesaid A (msg2Form nB))))) :=
    .ax ⟨BANAxiom.mmpk⟩
  let h₂ : BANProof
      ((sees B (msg2Form (encrypt nB (secKey A)))).imp
        (believes B (oncesaid A (msg2Form nB)))) :=
    .mp h₁ a₁
  let h₃ : BANProof (believes B (oncesaid A (msg2Form nB))) := .mp h₂ p₃
  exact nvRule h₃ a₂

/-! ### Concrete Sound Kripke Frame for BAN Logic -/

/-- Semantic message AST for `banStandardFrame`. -/
inductive SemBANMsg : Type
  /-- Atomic message or nonce name. -/
  | atom : String → SemBANMsg
  /-- Shared-key descriptor. -/
  | shareKey : String → SemBANMsg → String → SemBANMsg
  /-- Encrypted message. -/
  | encrypt : SemBANMsg → SemBANMsg → SemBANMsg
  /-- Public key of an agent. -/
  | pubKey : String → SemBANMsg
  /-- Private key of an agent. -/
  | secKey : String → SemBANMsg

/-- Semantic BAN formula AST for `banStandardFrame`. -/
inductive SemBANFact : Type
  /-- Embedded message. -/
  | msg : SemBANMsg → SemBANFact
  /-- Belief fact. -/
  | bel : String → SemBANFact → SemBANFact
  /-- Once-said fact. -/
  | said : String → SemBANFact → SemBANFact
  /-- Sees fact. -/
  | see : String → SemBANFact → SemBANFact
  /-- Freshness fact. -/
  | fresh : SemBANMsg → SemBANFact
  /-- Jurisdiction fact. -/
  | jur : String → SemBANFact → SemBANFact

/-- Closure of the NSPK initial assumptions under BAN deduction rules in the honest session. -/
inductive ValidBANFact : SemBANFact → Prop
  /-- Initial NSPK assumption `B |≡ ι pk(A)`. -/
  | nspkPubKey : ValidBANFact (.bel "B" (.msg (.pubKey "A")))
  /-- Initial NSPK assumption `B ◁ ι ⦃nB⦄sk(A)`. -/
  | nspkSees : ValidBANFact (.see "B" (.msg (.encrypt (.atom "nB") (.secKey "A"))))
  /-- Initial NSPK assumption `B |≡ #(nB)`. -/
  | nspkFresh : ValidBANFact (.bel "B" (.fresh (.atom "nB")))
  /-- Closure under `MMSK`. -/
  | mmsk {i j : String} {m k : SemBANMsg} :
      ValidBANFact (.bel i (.msg (.shareKey i k j))) →
      ValidBANFact (.see i (.msg (.encrypt m k))) →
      ValidBANFact (.bel i (.said j (.msg m)))
  /-- Closure under `MMPK`. -/
  | mmpk {i j : String} {m : SemBANMsg} :
      ValidBANFact (.bel i (.msg (.pubKey j))) →
      ValidBANFact (.see i (.msg (.encrypt m (.secKey j)))) →
      ValidBANFact (.bel i (.said j (.msg m)))
  /-- Closure under `NV`. -/
  | nv {i j : String} {m : SemBANMsg} :
      ValidBANFact (.bel i (.said j (.msg m))) →
      ValidBANFact (.bel i (.fresh m)) →
      ValidBANFact (.bel i (.bel j (.msg m)))
  /-- Closure under `JR`. -/
  | jr {i j : String} {f : SemBANFact} :
      ValidBANFact (.bel i (.jur j f)) →
      ValidBANFact (.bel i (.bel j f)) →
      ValidBANFact (.bel i f)

/-- No valid BAN fact in the NSPK session closure is a jurisdiction belief. -/
private theorem ValidBANFact.not_jur {i j : String} {f : SemBANFact}
    (h : ValidBANFact (.bel i (.jur j f))) : False := by
  generalize heq : SemBANFact.bel i (.jur j f) = x at h
  induction h generalizing i j f with
  | nspkPubKey => cases heq
  | nspkSees => cases heq
  | nspkFresh => cases heq
  | mmsk => cases heq
  | mmpk => cases heq
  | nv => cases heq
  | jr hJ _ ih _ => exact ih rfl

/-- World family of `banStandardFrame`: `Bool × SemBANFact` separates epistemic session states
(`true`) from syntactic subformula worlds (`false`). -/
@[expose, reducible] def banWorld : BANSort → Type
  | .agent => String
  | .message => SemBANMsg
  | .formula => Bool × SemBANFact

/-- Concrete non-degenerate Kripke frame for BAN logic validating `MMSK`, `MMPK`, `NV`, and `JR`. -/
abbrev banStandardFrame : Frame.{0, 0} banSig where
  W := banWorld
  wNonempty
    | .agent => ⟨"A"⟩
    | .message => ⟨.atom "nB"⟩
    | .formula => ⟨(true, .msg (.atom "nB"))⟩
  R := fun {_ _} op ↦
    match op with
    | .shareKey => { p | p.1 = .shareKey p.2.1 p.2.2.1 p.2.2.2 }
    | .encrypt => { p | p.1 = .encrypt p.2.1 p.2.2 }
    | .pubKey => { p | p.1 = .pubKey p.2 }
    | .secKey => { p | p.1 = .secKey p.2 }
    | .msg2Form => { p | p.1.2 = .msg p.2 }
    | .nonce => { p | p.1.2 = .fresh p.2 }
    | .oncesaid => { p | p.1.1 = false ∧ p.2.2.1 = false ∧ p.1.2 = .said p.2.1 p.2.2.2 }
    | .jurisdiction => { p | p.1.1 = false ∧ p.2.2.1 = false ∧ p.1.2 = .jur p.2.1 p.2.2.2 }
    | .believes =>
        { p | (p.1.1 = false ∧ p.2.2.1 = false ∧ p.1.2 = .bel p.2.1 p.2.2.2) ∨
              (p.1.1 = true ∧ p.2.2.1 = false ∧ ValidBANFact (.bel p.2.1 p.2.2.2)) }
    | .sees =>
        { p | (p.1.1 = false ∧ p.2.2.1 = false ∧ p.1.2 = .see p.2.1 p.2.2.2) ∨
              (p.1.1 = true ∧ p.2.2.1 = false ∧ ValidBANFact (.see p.2.1 p.2.2.2)) }
  ctVal := fun {s} c ↦
    match s, c with
    | .agent, a => a
    | .message, m => .atom m

/-- Every model based on `banStandardFrame` belongs to $Fr(\Lambda_{\mathrm{BAN}})$. -/
theorem banStandardFrame_mem_frClass (M : Model.{0, 0} banSymbols)
    (hfr : M.fr = banStandardFrame) :
    M ∈ FrClass.{0, 0} banAxioms := by
  intro s ψ hψ M' hfr' g w
  rcases hψ with ⟨hAx⟩
  have hEqFr : M'.fr = banStandardFrame := hfr'.trans hfr
  rcases M' with ⟨fr', vp', vn'⟩
  dsimp only at hEqFr
  subst hEqFr
  cases hAx with
  | @mmsk i j m k =>
    rcases w with ⟨st, fW⟩
    rw [Sat.imp_iff, Sat.imp_iff]
    intro hBel hSee
    simp only [believes, sees, msg2Form, shareKey, encrypt, Sat.appl_iff, Sat.cons_iff] at hBel hSee
    obtain ⟨⟨i₁, ⟨st₁, f₁⟩⟩, ⟨hi₁, ⟨m₁, ⟨⟨i₂, k₁, j₁⟩, ⟨hi₂, hk₁, hj₁⟩, hm₁⟩, hf₁⟩⟩, hR₁⟩ := hBel
    obtain ⟨⟨i₃, ⟨st₂, f₂⟩⟩, ⟨hi₃, ⟨m₂, ⟨⟨m₀, k₂⟩, ⟨hm₀, hk₂⟩, hm₂⟩, hf₂⟩⟩, hR₂⟩ := hSee
    change m₁ = .shareKey i₂ k₁ j₁ at hm₁
    change f₁ = .msg m₁ at hf₁
    change m₂ = .encrypt m₀ k₂ at hm₂
    change f₂ = .msg m₂ at hf₂
    subst hm₁ hf₁ hm₂ hf₂
    rcases hR₁ with ⟨hst, hst₁, hfW₁⟩ | ⟨hst, hst₁, hV₁⟩
    · rcases hR₂ with ⟨_, _, hfW₂⟩ | ⟨hst', _, _⟩
      · rw [hfW₁] at hfW₂
        cases hfW₂
      · rw [hst] at hst'
        cases hst'
    · rcases hR₂ with ⟨hst', _, _⟩ | ⟨_, hst₂, hV₂⟩
      · rw [hst] at hst'
        cases hst'
      · have hFalse : ∀ {i₁' i₂' k₁' j₁' : _},
            ValidBANFact (.bel i₁' (.msg (.shareKey i₂' k₁' j₁'))) → False := by
          intro i₁' i₂' k₁' j₁' h
          cases h with
          | jr hJ _ => exact hJ.not_jur
        exact False.elim (hFalse hV₁)
  | @mmpk i j m =>
    rcases w with ⟨st, fW⟩
    rw [Sat.imp_iff, Sat.imp_iff]
    intro hBel hSee
    simp only [believes, sees, msg2Form, pubKey, encrypt, secKey, Sat.appl_iff,
      Sat.cons_iff] at hBel hSee
    obtain ⟨⟨i₁, ⟨st₁, f₁⟩⟩, ⟨hi₁, ⟨m₁, ⟨j₁, hj₁, hm₁⟩, hf₁⟩⟩, hR₁⟩ := hBel
    obtain ⟨⟨i₂, ⟨st₂, f₂⟩⟩, ⟨hi₂, ⟨m₂, ⟨⟨m₀, k₂⟩, ⟨hm₀, ⟨j₂, hj₂, hk₂⟩⟩, hm₂⟩, hf₂⟩⟩, hR₂⟩ := hSee
    change m₁ = .pubKey j₁ at hm₁
    change f₁ = .msg m₁ at hf₁
    change k₂ = .secKey j₂ at hk₂
    change m₂ = .encrypt m₀ k₂ at hm₂
    change f₂ = .msg m₂ at hf₂
    subst hm₁ hf₁ hk₂ hm₂ hf₂
    rcases hR₁ with ⟨hst, _, hfW₁⟩ | ⟨hst, _, hV₁⟩
    · rcases hR₂ with ⟨_, _, hfW₂⟩ | ⟨hst', _, _⟩
      · rw [hfW₁] at hfW₂
        cases hfW₂
      · rw [hst] at hst'
        cases hst'
    · rcases hR₂ with ⟨hst', _, _⟩ | ⟨_, _, hV₂⟩
      · rw [hst] at hst'
        cases hst'
      · cases hV₁ with
        | nspkPubKey =>
          cases hV₂ with
          | nspkSees =>
            simp only [believes, oncesaid, msg2Form, Sat.appl_iff, Sat.cons_iff]
            refine ⟨("B", (false, .said "A" (.msg (.atom "nB")))),
              ⟨hi₁, ⟨("A", (false, .msg (.atom "nB"))),
                ⟨hj₁, ⟨.atom "nB", hm₀, rfl⟩⟩, ⟨rfl, rfl, rfl⟩⟩⟩,
              Or.inr ⟨hst, rfl, ValidBANFact.mmpk ValidBANFact.nspkPubKey ValidBANFact.nspkSees⟩⟩
        | jr hJ _ => exact False.elim hJ.not_jur
  | @nv i j m =>
    rcases w with ⟨st, fW⟩
    rw [Sat.imp_iff, Sat.imp_iff]
    intro hSaid hFresh
    simp only [believes, oncesaid, msg2Form, nonce, Sat.appl_iff, Sat.cons_iff] at hSaid hFresh
    obtain ⟨⟨i₁, ⟨st₁, f₁⟩⟩, ⟨hi₁, ⟨⟨j₁, ⟨st₂, f₂⟩⟩, ⟨hj₁, ⟨m₁, hm₁, hf₂⟩⟩, hRsaid⟩⟩, hR₁⟩ := hSaid
    obtain ⟨⟨i₂, ⟨st₃, f₃⟩⟩, ⟨hi₂, ⟨m₂, hm₂, hf₃⟩⟩, hR₂⟩ := hFresh
    rcases hRsaid with ⟨hst₁, hst₂, hf₁⟩
    dsimp only at hf₁
    change f₂ = .msg m₁ at hf₂
    change f₃ = .fresh m₂ at hf₃
    subst hf₁ hf₂ hf₃
    rcases hR₁ with ⟨hst, _, hfW₁⟩ | ⟨hst, _, hV₁⟩
    · rcases hR₂ with ⟨_, _, hfW₂⟩ | ⟨hst', _, _⟩
      · rw [hfW₁] at hfW₂
        cases hfW₂
      · rw [hst] at hst'
        cases hst'
    · rcases hR₂ with ⟨hst', _, _⟩ | ⟨_, _, hV₂⟩
      · rw [hst] at hst'
        cases hst'
      · cases hV₂ with
        | nspkFresh =>
          cases hV₁ with
          | mmsk hK _ =>
            cases hK with
            | jr hJ _ => exact False.elim hJ.not_jur
          | mmpk hPK hS =>
            cases hPK with
            | nspkPubKey =>
              cases hS with
              | nspkSees =>
                simp only [believes, msg2Form, Sat.appl_iff, Sat.cons_iff]
                refine ⟨("B", (false, .bel "A" (.msg (.atom "nB")))),
                  ⟨hi₁, ⟨("A", (false, .msg (.atom "nB"))),
                    ⟨hj₁, ⟨.atom "nB", hm₁, rfl⟩⟩, Or.inl ⟨rfl, rfl, rfl⟩⟩⟩,
                  Or.inr ⟨hst, rfl,
                    ValidBANFact.nv
                      (ValidBANFact.mmpk ValidBANFact.nspkPubKey ValidBANFact.nspkSees)
                      ValidBANFact.nspkFresh⟩⟩
            | jr hJ _ => exact False.elim hJ.not_jur
          | jr hJ _ => exact False.elim hJ.not_jur
        | jr hJ _ => exact False.elim hJ.not_jur
  | @jr i j φ =>
    rcases w with ⟨st, fW⟩
    rw [Sat.imp_iff, Sat.imp_iff]
    intro hJur hBel
    simp only [believes, jurisdiction, Sat.appl_iff, Sat.cons_iff] at hJur hBel
    obtain ⟨⟨i₁, ⟨st₁, f₁⟩⟩, ⟨hi₁, ⟨⟨j₁, ⟨st₂, f₂⟩⟩, ⟨hj₁, hφ₁⟩, hRjur⟩⟩, hR₁⟩ := hJur
    obtain ⟨⟨i₂, ⟨st₃, f₃⟩⟩, ⟨hi₂, ⟨⟨j₂, ⟨st₄, f₄⟩⟩, ⟨hj₂, hφ₂⟩, hRbel⟩⟩, hR₂⟩ := hBel
    rcases hRjur with ⟨hst₁, hst₂, hf₁⟩
    dsimp only at hf₁
    subst hf₁
    rcases hR₁ with ⟨hst, _, hfW₁⟩ | ⟨hst, _, hV₁⟩
    · rcases hR₂ with ⟨_, hst₃', hfW₂⟩ | ⟨hst', _, _⟩
      · rcases hRbel with ⟨_, _, hf₃⟩ | ⟨hst₃, _, _⟩
        · rw [hfW₁, hf₃] at hfW₂
          cases hfW₂
        · rw [hst₃] at hst₃'
          cases hst₃'
      · rw [hst] at hst'
        cases hst'
    · exact False.elim hV₁.not_jur

/-- Semantic corollary: in any model based on `banStandardFrame`, the NSPK mutual authentication
conclusion holds at every world whenever the three NSPK premises are derivable. -/
theorem nspk_mutual_authentication_semantic {A B : BANForm .agent} {nB : BANForm .message}
    (p₃ : BANProof (sees B (msg2Form (encrypt nB (secKey A)))))
    (a₁ : BANProof (believes B (msg2Form (pubKey A))))
    (a₂ : BANProof (believes B (nonce nB)))
    (M : Model.{0, 0} banSymbols) (hfr : M.fr = banStandardFrame) :
    ValidInModel M (believes B (believes A (msg2Form nB))) :=
  soundness (nspkMutualAuthentication p₃ a₁ a₂) M (banStandardFrame_mem_frClass M hfr)

/-- Non-degeneracy witness for `banStandardFrame`: at the honest session world
`(true, .msg (.atom "nB"))`, the NSPK premises hold and the conclusion
`B |≡ (A |≡ ι nB)` holds, while an unrelated belief `A |≡ ι nB` does not hold. -/
theorem banStandardFrame_nondegenerate (M : Model.{0, 0} banSymbols)
    (hfr : M.fr = banStandardFrame) (g : Assignment banSymbols M.fr) :
    Sat M g (believes (agentLit "B") (believes (agentLit "A") (msg2Form (msgLit "nB"))))
      (hfr ▸ ((true, .msg (.atom "nB")) : banStandardFrame.W .formula)) ∧
    ¬ Sat M g (believes (agentLit "A") (msg2Form (msgLit "nB")))
      (hfr ▸ ((true, .msg (.atom "nB")) : banStandardFrame.W .formula)) := by
  rcases M with ⟨fr, vp, vn⟩
  dsimp only at hfr
  subst hfr
  constructor
  · simp only [believes, msg2Form, agentLit, msgLit, Sat.appl_iff, Sat.cons_iff]
    refine ⟨("B", (false, .bel "A" (.msg (.atom "nB")))),
      ⟨rfl, ⟨("A", (false, .msg (.atom "nB"))),
        ⟨rfl, ⟨.atom "nB", rfl, rfl⟩⟩, Or.inl ⟨rfl, rfl, rfl⟩⟩⟩,
      Or.inr ⟨rfl, rfl,
        ValidBANFact.nv
          (ValidBANFact.mmpk ValidBANFact.nspkPubKey ValidBANFact.nspkSees)
          ValidBANFact.nspkFresh⟩⟩
  · intro h
    simp only [believes, msg2Form, agentLit, msgLit, Sat.appl_iff, Sat.cons_iff] at h
    obtain ⟨⟨aW, ⟨st₁, f₁⟩⟩, ⟨ha, ⟨mW, hm, hf₁⟩⟩, hR⟩ := h
    change aW = "A" at ha
    change mW = .atom "nB" at hm
    change f₁ = .msg mW at hf₁
    subst ha hm hf₁
    rcases hR with ⟨hF, _, _⟩ | ⟨_, _, hV⟩
    · cases hF
    · generalize heq : SemBANFact.bel "A" (.msg (.atom "nB")) = x at hV
      cases hV with
      | jr hJ _ => exact hJ.not_jur
      | _ => simp at heq

end BAN

/-! ### Part 2: Hybrid Logic for Security Protocols and OSS (Section 4.3) -/

/-- Sorts of the hybrid security-protocol signature `Protocols` (Section 4.3). -/
inductive ProtSort : Type
  /-- Agents (`Agent`). -/
  | agent : ProtSort
  /-- Messages (`Msg`). -/
  | msg : ProtSort
  /-- Dynamic send/receive actions (`Act`). -/
  | act : ProtSort
  /-- State-nominal configurations (`StNom`). -/
  | stNom : ProtSort
  /-- Protocol states (`St`). -/
  | st : ProtSort
  /-- Protocol assertions (`Prot`). -/
  | prot : ProtSort
deriving DecidableEq

/-- Polyadic modal operators of the `Protocols` signature (Section 4.3). -/
inductive ProtOp : List ProtSort → ProtSort → Type
  /-- Public key `pk(Agent) : Msg`. -/
  | pk : ProtOp [.agent] .msg
  /-- Message encryption `"⦃_⦄_"(Msg, Msg) : Msg` (`encryption`). -/
  | encryption : ProtOp [.msg, .msg] .msg
  /-- Send action `"send"(Agent, Agent, Msg) : Act` (`send`). -/
  | send : ProtOp [.agent, .agent, .msg] .act
  /-- Receive action `"recv"(Agent, Msg) : Act` (`recv`). -/
  | recv : ProtOp [.agent, .msg] .act
  /-- Explicit knowledge state component `"◁"(Agent, Msg) : StNom` (`explicit`). -/
  | explicit : ProtOp [.agent, .msg] .stNom
  /-- State-nominal composition `"⊔"(StNom, StNom) : StNom` (`comp`). -/
  | comp : ProtOp [.stNom, .stNom] .stNom
  /-- Epistemic belief `"B"(Agent, Prot) : Prot` (`believe`). -/
  | believe : ProtOp [.agent, .prot] .prot
  /-- Epistemic knowledge `"K"(Agent, Prot) : Prot` (`know`). -/
  | know : ProtOp [.agent, .prot] .prot
  /-- Configuration assertion `"⟪_⟫"(StNom) : Prot` (`config`). -/
  | config : ProtOp [.stNom] .prot
  /-- Dynamic action modality `"[_]_"(Act, Prot) : Prot` (`action`). -/
  | action : ProtOp [.act, .prot] .prot
  /-- Explicit knowledge assertion `"X"(Agent, Msg) : Prot` (`explicitKnowledge`). -/
  | explicitKnowledge : ProtOp [.agent, .msg] .prot

/-- Constant nominals of `Protocols` (`builtin String` on agents, messages, state nominals,
states, and protocol assertions). -/
@[expose] def ProtCtNom : ProtSort → Type
  | .agent => String
  | .msg => String
  | .stNom => String
  | .st => String
  | .prot => String
  | .act => PEmpty

/-- Signature of the hybrid security-protocol logic `Protocols`. -/
abbrev protSig : Signature.{0} where
  S := ProtSort
  Op := ProtOp
  ctNom := ProtCtNom

/-- Symbol table of `Protocols`. -/
abbrev protSymbols : Symbols.{0} where
  sig := protSig
  prop := fun _ ↦ String
  nom := fun _ ↦ String
  svar := fun _ ↦ String

/-- Formulas of sort `s` in `Protocols` (`ProtocolsForm`). -/
abbrev ProtForm (s : ProtSort) : Type :=
  Form protSymbols s

namespace Protocols

/-- Agent constant nominal. -/
@[expose] def agentLit (a : String) : ProtForm .agent :=
  .nom (.ctNom a)

/-- Message constant nominal. -/
@[expose] def msgLit (m : String) : ProtForm .msg :=
  .nom (.ctNom m)

/-- State-nominal constant nominal. -/
@[expose] def stNomLit (γ : String) : ProtForm .stNom :=
  .nom (.ctNom γ)

/-- Public key `pk(a)`. -/
@[expose] def pk (a : ProtForm .agent) : ProtForm .msg :=
  .appl ProtOp.pk a

/-- Encryption `⦃m⦄k`. -/
@[expose] def encryption (m k : ProtForm .msg) : ProtForm .msg :=
  .appl ProtOp.encryption (.cons m k)

/-- Send action `send a b m`. -/
@[expose] def send (a b : ProtForm .agent) (m : ProtForm .msg) : ProtForm .act :=
  .appl ProtOp.send (.cons a (.cons b m))

/-- Receive action `recv b m`. -/
@[expose] def recv (b : ProtForm .agent) (m : ProtForm .msg) : ProtForm .act :=
  .appl ProtOp.recv (.cons b m)

/-- Explicit knowledge state component `a ◁ m`. -/
@[expose] def explicit (a : ProtForm .agent) (m : ProtForm .msg) : ProtForm .stNom :=
  .appl ProtOp.explicit (.cons a m)

/-- State-nominal composition `γ₁ ⊔ γ₂`. -/
@[expose] def comp (γ₁ γ₂ : ProtForm .stNom) : ProtForm .stNom :=
  .appl ProtOp.comp (.cons γ₁ γ₂)

/-- Belief formula `B a φ`. -/
@[expose] def believe (a : ProtForm .agent) (φ : ProtForm .prot) : ProtForm .prot :=
  .appl ProtOp.believe (.cons a φ)

/-- Knowledge formula `K a φ`. -/
@[expose] def know (a : ProtForm .agent) (φ : ProtForm .prot) : ProtForm .prot :=
  .appl ProtOp.know (.cons a φ)

/-- Protocol configuration formula `⟪γ⟫`. -/
@[expose] def config (γ : ProtForm .stNom) : ProtForm .prot :=
  .appl ProtOp.config γ

/-- Action modality `[act] φ`. -/
@[expose] def action (act : ProtForm .act) (φ : ProtForm .prot) : ProtForm .prot :=
  .appl ProtOp.action (.cons act φ)

/-- Explicit knowledge formula `X a m`. -/
@[expose] def explicitKnowledge (a : ProtForm .agent) (m : ProtForm .msg) : ProtForm .prot :=
  .appl ProtOp.explicitKnowledge (.cons a m)

/-- Pure term fragment for `Protocols`: formulas built from nominals, state variables,
disjunctions with a term branch, and total protocol constructors (`pk`, `encryption`, `send`,
`recv`, `explicit`, `comp`), guaranteeing world-inhabitation in `protStandardFrame`. -/
@[expose] def IsProtTerm : ∀ {ss : List ProtSort}, FormL protSymbols ss → Bool
  | _, .nom _ => true
  | _, .svar _ => true
  | _, .cons φ ψs => IsProtTerm φ && IsProtTerm ψs
  | _, .appl .pk arg => IsProtTerm arg
  | _, .appl .encryption arg => IsProtTerm arg
  | _, .appl .send arg => IsProtTerm arg
  | _, .appl .recv arg => IsProtTerm arg
  | _, .appl .explicit arg => IsProtTerm arg
  | _, .appl .comp arg => IsProtTerm arg
  | _, .or φ ψ => IsProtTerm φ || IsProtTerm ψ
  | _, _ => false

/-- Axioms for the One-Sided Secrecy (`OSS`) protocol in `Protocols` (Section 4.3).
Parameters not already constrained by the antecedent carry `IsProtTerm` guards so that the RHS
modal applications remain satisfiable in `protStandardFrame`. -/
inductive ProtAxiom : {s : ProtSort} → ProtForm s → Type
  /-- `OSS₁` (Section 4.3): sending `⦃m⦄pk(b)` makes initiator `a` believe `X b m`. -/
  | oss1 (a b : ProtForm .agent) (hb : IsProtTerm b = true := by rfl)
      (m : ProtForm .msg) (γ : ProtForm .stNom) :
      ProtAxiom
        ((config (comp (explicit a m) γ)).imp
          (action (send a b (encryption m (pk b))) (believe a (explicitKnowledge b m))))
  /-- Send transition preserves the initiator's explicit knowledge component `(a ◁ m) ⊔ γ`. -/
  | ossSendConfig (a b : ProtForm .agent) (hb : IsProtTerm b = true := by rfl)
      (m : ProtForm .msg) (γ : ProtForm .stNom) :
      ProtAxiom
        ((config (comp (explicit a m) γ)).imp
          (action (send a b (encryption m (pk b))) (config (comp (explicit a m) γ))))
  /-- `OSS₂` (Section 4.3): receiving `m` in configuration `⟪γ⟫` yields `B b (X a m)`. -/
  | oss2 (a b : ProtForm .agent) (ha : IsProtTerm a = true := by rfl)
      (hb : IsProtTerm b = true := by rfl) (m : ProtForm .msg)
      (hm : IsProtTerm m = true := by rfl) (γ : ProtForm .stNom) :
      ProtAxiom
        ((config γ).imp (action (recv b m) (believe b (explicitKnowledge a m))))
  /-- Honest-channel epistemic promotion from belief to knowledge on explicit possession. -/
  | believeToKnow (b a : ProtForm .agent) (m : ProtForm .msg) :
      ProtAxiom
        ((believe b (explicitKnowledge a m)).imp (know b (explicitKnowledge a m)))

/-- Axiomatic extension for the `Protocols` (`OSS`) application. -/
@[expose] def protAxioms : AxiomSet protSymbols :=
  fun _ ↦ { φ | Nonempty (ProtAxiom φ) }

/-- Proofs in $\mathcal{H}_{\mathrm{Protocols}}(@, \forall) + \Lambda_{\mathrm{OSS}}$
(`ProtocolsProof`). -/
abbrev ProtProof {s : ProtSort} (φ : ProtForm s) : Type :=
  Proof protAxioms s φ

/-- Monotonicity of the dynamic action modality `[act] φ` in its postcondition `φ`. -/
def actionMono {act : ProtForm .act} {φ ψ : ProtForm .prot}
    (h : ProtProof (φ.imp ψ)) :
    ProtProof ((action act φ).imp (action act ψ)) :=
  Proof.applMono ProtOp.action (Context.tail (χ := act) Context.refl) h

/-- **One-Sided Secrecy (`OSS`, Section 4.3)**: starting from `⟪(i ◁ n) ⊔ γ₀⟫`, after
`send i r (⦃n⦄pk(r))` and `recv r n`, the responder `r` knows that the initiator `i` explicitly
knows `n`: `K r (X i n)`. -/
def ossCorrect (i r : ProtForm .agent) (n : ProtForm .msg) (γ₀ : ProtForm .stNom)
    (hi : IsProtTerm i = true := by rfl) (hr : IsProtTerm r = true := by rfl)
    (hn : IsProtTerm n = true := by rfl) :
    ProtProof
      ((config (comp (explicit i n) γ₀)).imp
        (action (send i r (encryption n (pk r)))
          (action (recv r n) (know r (explicitKnowledge i n))))) := by
  have hSend :
      ProtProof
        ((config (comp (explicit i n) γ₀)).imp
          (action (send i r (encryption n (pk r))) (config (comp (explicit i n) γ₀)))) :=
    .ax ⟨ProtAxiom.ossSendConfig i r hr n γ₀⟩
  have hRecv :
      ProtProof
        ((config (comp (explicit i n) γ₀)).imp
          (action (recv r n) (believe r (explicitKnowledge i n)))) :=
    .ax ⟨ProtAxiom.oss2 i r hi hr n hn (comp (explicit i n) γ₀)⟩
  have hKnow :
      ProtProof
        ((believe r (explicitKnowledge i n)).imp (know r (explicitKnowledge i n))) :=
    .ax ⟨ProtAxiom.believeToKnow r i n⟩
  exact Proof.impTrans hSend (actionMono (Proof.impTrans hRecv (actionMono hKnow)))

/-! ### Concrete Sound Kripke Frame for `Protocols` (`OSS`) -/

/-- Semantic message AST for `protStandardFrame`. -/
inductive SemProtMsg : Type
  /-- Atomic message name. -/
  | atom : String → SemProtMsg
  /-- Public key. -/
  | pk : String → SemProtMsg
  /-- Encrypted message. -/
  | enc : SemProtMsg → SemProtMsg → SemProtMsg

/-- Semantic dynamic action AST for `protStandardFrame`. -/
inductive SemProtAct : Type
  /-- Send action. -/
  | send : String → String → SemProtMsg → SemProtAct
  /-- Receive action. -/
  | recv : String → SemProtMsg → SemProtAct

/-- Semantic state-nominal AST for `protStandardFrame`. -/
inductive SemProtStNom : Type
  /-- Atomic state nominal. -/
  | atom : String → SemProtStNom
  /-- Explicit knowledge entry. -/
  | explicit : String → SemProtMsg → SemProtStNom
  /-- State composition. -/
  | comp : SemProtStNom → SemProtStNom → SemProtStNom

/-- Semantic protocol-world states for `protStandardFrame`. -/
inductive SemProtWorld : Type
  /-- Named base world. -/
  | named : String → SemProtWorld
  /-- Configuration state `⟪γ⟫`. -/
  | cfg : SemProtStNom → SemProtWorld
  /-- State after sending `m` from `a` to `b` while preserving `γ`. -/
  | sent : String → String → SemProtMsg → SemProtStNom → SemProtWorld
  /-- State after `b` receives `m`. -/
  | received : String → SemProtMsg → SemProtWorld
  /-- Epistemic world witnessing `X a m`. -/
  | xWorld : String → SemProtMsg → SemProtWorld

/-- World family of `protStandardFrame`. -/
@[expose, reducible] def protWorld : ProtSort → Type
  | .agent => String
  | .msg => SemProtMsg
  | .act => SemProtAct
  | .stNom => SemProtStNom
  | .st => String
  | .prot => SemProtWorld

/-- Concrete sound Kripke frame for the `Protocols` (`OSS`) signature validating every axiom in
`protAxioms`. -/
abbrev protStandardFrame : Frame.{0, 0} protSig where
  W := protWorld
  wNonempty
    | .agent => ⟨"i"⟩
    | .msg => ⟨.atom "n"⟩
    | .act => ⟨.recv "r" (.atom "n")⟩
    | .stNom => ⟨.atom "γ₀"⟩
    | .st => ⟨"s₀"⟩
    | .prot => ⟨.named "p₀"⟩
  R := fun {_ _} op ↦
    match op with
    | .pk => { p | p.1 = .pk p.2 }
    | .encryption => { p | p.1 = .enc p.2.1 p.2.2 }
    | .send => { p | p.1 = .send p.2.1 p.2.2.1 p.2.2.2 }
    | .recv => { p | p.1 = .recv p.2.1 p.2.2 }
    | .explicit => { p | p.1 = .explicit p.2.1 p.2.2 }
    | .comp => { p | p.1 = .comp p.2.1 p.2.2 }
    | .config =>
        { p | p.1 = .cfg p.2 ∨ ∃ a b m, p.1 = .sent a b m p.2 }
    | .explicitKnowledge =>
        { p | p.1 = .xWorld p.2.1 p.2.2 }
    | .believe =>
        { p | (∃ b m γ, p.1 = .sent p.2.1 b m γ ∧ p.2.2 = .xWorld b m) ∨
              (∃ a m, p.1 = .received p.2.1 m ∧ p.2.2 = .xWorld a m) }
    | .know =>
        { p | (∃ b m γ, p.1 = .sent p.2.1 b m γ ∧ p.2.2 = .xWorld b m) ∨
              (∃ a m, p.1 = .received p.2.1 m ∧ p.2.2 = .xWorld a m) }
    | .action =>
        { p | (∃ a b m γ,
                (p.1 = .cfg (.comp (.explicit a m) γ) ∨
                  ∃ a' b' m', p.1 = .sent a' b' m' (.comp (.explicit a m) γ)) ∧
                p.2.1 = .send a b (.enc m (.pk b)) ∧
                p.2.2 = .sent a b m (.comp (.explicit a m) γ)) ∨
              (∃ b m γ,
                (p.1 = .cfg γ ∨ ∃ a' b' m', p.1 = .sent a' b' m' γ) ∧
                p.2.1 = .recv b m ∧
                p.2.2 = .received b m) }
  ctVal := fun {s} c ↦
    match s, c with
    | .agent, a => a
    | .msg, m => .atom m
    | .stNom, γ => .atom γ
    | .st, s₀ => s₀
    | .prot, p₀ => .named p₀

private theorem sat_isProtTerm_exists
    (vp : ∀ {s : ProtSort}, protSymbols.prop s → Set (protStandardFrame.W s))
    (vn : ∀ {s : ProtSort}, protSymbols.nom s → protStandardFrame.W s)
    (g : Assignment protSymbols protStandardFrame) :
    ∀ {ss : List ProtSort} (φ : FormL protSymbols ss), IsProtTerm φ = true →
      ∃ w : WProd protStandardFrame.W ss,
        Sat ({ fr := protStandardFrame, valProp := vp, valNom := vn } :
          Model.{0, 0} protSymbols) g φ w
  | _, .prop _, hφ => by cases hφ
  | _, .nom j, _ =>
    ⟨Model.evalNom ({ fr := protStandardFrame, valProp := vp, valNom := vn } :
      Model.{0, 0} protSymbols) j, rfl⟩
  | _, .svar x, _ => ⟨g _ x, rfl⟩
  | _, .neg _, hφ => by cases hφ
  | _, .or ψ₁ ψ₂, hφ => by
    simp only [IsProtTerm, Bool.or_eq_true] at hφ
    rcases hφ with h₁ | h₂
    · obtain ⟨w, hw⟩ := sat_isProtTerm_exists vp vn g ψ₁ h₁
      exact ⟨w, Or.inl hw⟩
    · obtain ⟨w, hw⟩ := sat_isProtTerm_exists vp vn g ψ₂ h₂
      exact ⟨w, Or.inr hw⟩
  | _, .atNom _ _, hφ => by cases hφ
  | _, .bind _ _, hφ => by cases hφ
  | _, .cons φ₁ φ₂, hφ => by
    simp only [IsProtTerm, Bool.and_eq_true] at hφ
    obtain ⟨w₁, hw₁⟩ := sat_isProtTerm_exists vp vn g φ₁ hφ.1
    obtain ⟨w₂, hw₂⟩ := sat_isProtTerm_exists vp vn g φ₂ hφ.2
    exact ⟨(w₁, w₂), hw₁, hw₂⟩
  | _, .appl op args, hφ => by
    have ih := sat_isProtTerm_exists vp vn g args
    cases op with
    | pk => obtain ⟨w', hw'⟩ := ih hφ; exact ⟨.pk w', w', hw', rfl⟩
    | encryption => obtain ⟨w', hw'⟩ := ih hφ; exact ⟨.enc w'.1 w'.2, w', hw', rfl⟩
    | send => obtain ⟨w', hw'⟩ := ih hφ; exact ⟨.send w'.1 w'.2.1 w'.2.2, w', hw', rfl⟩
    | recv => obtain ⟨w', hw'⟩ := ih hφ; exact ⟨.recv w'.1 w'.2, w', hw', rfl⟩
    | explicit => obtain ⟨w', hw'⟩ := ih hφ; exact ⟨.explicit w'.1 w'.2, w', hw', rfl⟩
    | comp => obtain ⟨w', hw'⟩ := ih hφ; exact ⟨.comp w'.1 w'.2, w', hw', rfl⟩
    | believe => cases hφ
    | know => cases hφ
    | config => cases hφ
    | action => cases hφ
    | explicitKnowledge => cases hφ

/-- Every model based on `protStandardFrame` belongs to $Fr(\Lambda_{\mathrm{OSS}})$. -/
theorem protStandardFrame_mem_frClass (M : Model.{0, 0} protSymbols)
    (hfr : M.fr = protStandardFrame) :
    M ∈ FrClass.{0, 0} protAxioms := by
  intro s ψ hψ M' hfr' g w
  rcases hψ with ⟨hAx⟩
  have hEqFr : M'.fr = protStandardFrame := hfr'.trans hfr
  rcases M' with ⟨fr', vp', vn'⟩
  dsimp only at hEqFr
  subst hEqFr
  cases hAx with
  | oss1 a b hb m γ =>
    rw [Sat.imp_iff]
    intro hCfg
    simp only [config, comp, explicit, Sat.appl_iff, Sat.cons_iff] at hCfg
    obtain ⟨γW, ⟨⟨eW, γ₀W⟩, ⟨⟨⟨aW, mW⟩, ⟨ha, hm⟩, heW⟩, hγ₀⟩, hγW⟩, hwCfg⟩ := hCfg
    obtain ⟨bW, hbW⟩ := sat_isProtTerm_exists vp' vn' g b hb
    change eW = .explicit aW mW at heW
    change γW = .comp eW γ₀W at hγW
    subst heW hγW
    simp only [action, send, encryption, pk, believe, explicitKnowledge,
      Sat.appl_iff, Sat.cons_iff]
    refine ⟨(.send aW bW (.enc mW (.pk bW)), .sent aW bW mW (.comp (.explicit aW mW) γ₀W)),
      ⟨⟨(aW, bW, .enc mW (.pk bW)), ⟨ha, hbW, ⟨(mW, .pk bW), ⟨hm, ⟨bW, hbW, rfl⟩⟩, rfl⟩⟩, rfl⟩,
       ⟨(aW, .xWorld bW mW), ⟨ha, ⟨(bW, mW), ⟨hbW, hm⟩, rfl⟩⟩,
        Or.inl ⟨bW, mW, .comp (.explicit aW mW) γ₀W, rfl, rfl⟩⟩⟩,
      Or.inl ⟨aW, bW, mW, γ₀W, hwCfg, rfl, rfl⟩⟩
  | ossSendConfig a b hb m γ =>
    rw [Sat.imp_iff]
    intro hCfg
    simp only [config, comp, explicit, Sat.appl_iff, Sat.cons_iff] at hCfg
    obtain ⟨γW, ⟨⟨eW, γ₀W⟩, ⟨⟨⟨aW, mW⟩, ⟨ha, hm⟩, heW⟩, hγ₀⟩, hγW⟩, hwCfg⟩ := hCfg
    obtain ⟨bW, hbW⟩ := sat_isProtTerm_exists vp' vn' g b hb
    change eW = .explicit aW mW at heW
    change γW = .comp eW γ₀W at hγW
    subst heW hγW
    simp only [action, send, encryption, pk, config, comp, explicit,
      Sat.appl_iff, Sat.cons_iff]
    refine ⟨(.send aW bW (.enc mW (.pk bW)), .sent aW bW mW (.comp (.explicit aW mW) γ₀W)),
      ⟨⟨(aW, bW, .enc mW (.pk bW)), ⟨ha, hbW, ⟨(mW, .pk bW), ⟨hm, ⟨bW, hbW, rfl⟩⟩, rfl⟩⟩, rfl⟩,
       ⟨.comp (.explicit aW mW) γ₀W,
        ⟨(.explicit aW mW, γ₀W), ⟨⟨(aW, mW), ⟨ha, hm⟩, rfl⟩, hγ₀⟩, rfl⟩,
        Or.inr ⟨aW, bW, mW, rfl⟩⟩⟩,
      Or.inl ⟨aW, bW, mW, γ₀W, hwCfg, rfl, rfl⟩⟩
  | oss2 a b ha hb m hm γ =>
    rw [Sat.imp_iff]
    intro hCfg
    simp only [config, Sat.appl_iff] at hCfg
    obtain ⟨γW, hγW, hwCfg⟩ := hCfg
    obtain ⟨aW, haW⟩ := sat_isProtTerm_exists vp' vn' g a ha
    obtain ⟨bW, hbW⟩ := sat_isProtTerm_exists vp' vn' g b hb
    obtain ⟨mW, hmW⟩ := sat_isProtTerm_exists vp' vn' g m hm
    simp only [action, recv, believe, explicitKnowledge, Sat.appl_iff, Sat.cons_iff]
    refine ⟨(.recv bW mW, .received bW mW),
      ⟨⟨(bW, mW), ⟨hbW, hmW⟩, rfl⟩,
       ⟨(bW, .xWorld aW mW), ⟨hbW, ⟨(aW, mW), ⟨haW, hmW⟩, rfl⟩⟩, Or.inr ⟨aW, mW, rfl, rfl⟩⟩⟩,
      Or.inr ⟨bW, mW, γW, hwCfg, rfl, rfl⟩⟩
  | believeToKnow b a m =>
    rw [Sat.imp_iff]
    intro hBel
    simp only [believe, know, Sat.appl_iff, Sat.cons_iff] at hBel ⊢
    exact hBel

/-- Semantic corollary: in every model based on `protStandardFrame`, the `OSS` security property
is valid by Theorem 1 (`soundness`). -/
theorem oss_correct_semantic (i r : ProtForm .agent) (n : ProtForm .msg) (γ₀ : ProtForm .stNom)
    (hi : IsProtTerm i = true := by rfl) (hr : IsProtTerm r = true := by rfl)
    (hn : IsProtTerm n = true := by rfl)
    (M : Model.{0, 0} protSymbols) (hfr : M.fr = protStandardFrame) :
    ValidInModel M
      ((config (comp (explicit i n) γ₀)).imp
        (action (send i r (encryption n (pk r)))
          (action (recv r n) (know r (explicitKnowledge i n))))) :=
  soundness (ossCorrect i r n γ₀ hi hr hn) M (protStandardFrame_mem_frClass M hfr)

/-- Non-degeneracy witness for `protStandardFrame`: at the initial configuration world
`cfg ((i ◁ n) ⊔ γ₀)`, the `OSS` antecedent holds and `K r (X i n)` does not yet hold before the
protocol executes, whereas the post-execution `OSS` conclusion holds. -/
theorem protStandardFrame_nondegenerate (M : Model.{0, 0} protSymbols)
    (hfr : M.fr = protStandardFrame) (g : Assignment protSymbols M.fr) :
    let w₀ : protStandardFrame.W .prot :=
      .cfg (.comp (.explicit "i" (.atom "n")) (.atom "γ₀"))
    Sat M g (config (comp (explicit (agentLit "i") (msgLit "n")) (stNomLit "γ₀"))) (hfr ▸ w₀) ∧
    ¬ Sat M g (know (agentLit "r") (explicitKnowledge (agentLit "i") (msgLit "n"))) (hfr ▸ w₀) ∧
    Sat M g
      (action (send (agentLit "i") (agentLit "r") (encryption (msgLit "n") (pk (agentLit "r"))))
        (action (recv (agentLit "r") (msgLit "n"))
          (know (agentLit "r") (explicitKnowledge (agentLit "i") (msgLit "n")))))
      (hfr ▸ w₀) := by
  rcases M with ⟨fr, vp, vn⟩
  dsimp only at hfr
  subst hfr
  have hCfg : Sat ⟨protStandardFrame, vp, vn⟩ g
      (config (comp (explicit (agentLit "i") (msgLit "n")) (stNomLit "γ₀")))
      (SemProtWorld.cfg (.comp (.explicit "i" (.atom "n")) (.atom "γ₀"))) := by
    simp only [config, comp, explicit, agentLit, msgLit, stNomLit, Sat.appl_iff, Sat.cons_iff]
    exact ⟨.comp (.explicit "i" (.atom "n")) (.atom "γ₀"),
      ⟨(.explicit "i" (.atom "n"), .atom "γ₀"), ⟨⟨("i", .atom "n"), ⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
      Or.inl rfl⟩
  refine ⟨hCfg, ?_, ?_⟩
  · intro hK
    simp only [know, Sat.appl_iff, Sat.cons_iff] at hK
    obtain ⟨⟨_, _⟩, _, hR⟩ := hK
    rcases hR with ⟨_, _, _, hEq, _⟩ | ⟨_, _, hEq, _⟩ <;> cases hEq
  · have hVal := oss_correct_semantic (agentLit "i") (agentLit "r") (msgLit "n") (stNomLit "γ₀")
      rfl rfl rfl ⟨protStandardFrame, vp, vn⟩ rfl g
      (SemProtWorld.cfg (.comp (.explicit "i" (.atom "n")) (.atom "γ₀")))
    rw [Sat.imp_iff] at hVal
    exact hVal hCfg

/-! ### Counterexamples for Unguarded Section 4.3 (`OSS`) Schemas -/

/-- Counterexample showing why `ProtAxiom.oss1` requires `IsProtTerm b = true`: when `b` is
unsatisfiable (`⊥`), the antecedent `⟪(a ◁ m) ⊔ γ⟫` holds on `protStandardFrame` while the
consequent `[send a b (⦃m⦄pk(b))] B a (X b m)` fails. -/
theorem oss1_unrestricted_unsound :
    let a : ProtForm .agent := agentLit "i"
    let b : ProtForm .agent := FormL.and (.prop "p") (.neg (.prop "p"))
    let m : ProtForm .msg := msgLit "n"
    let γ : ProtForm .stNom := stNomLit "γ₀"
    ∃ M : Model.{0, 0} protSymbols, M.fr = protStandardFrame ∧
      ¬ ValidInModel M
        ((config (comp (explicit a m) γ)).imp
          (action (send a b (encryption m (pk b))) (believe a (explicitKnowledge b m)))) := by
  let M : Model.{0, 0} protSymbols :=
    { fr := protStandardFrame
      valProp := fun _ ↦ ∅
      valNom := fun {s} _ ↦
        match s with
        | .agent => "i"
        | .msg => .atom "n"
        | .act => .recv "r" (.atom "n")
        | .stNom => .atom "γ₀"
        | .st => "s₀"
        | .prot => .named "p₀" }
  refine ⟨M, rfl, fun hVal ↦ ?_⟩
  let g : Assignment protSymbols protStandardFrame := fun s _ ↦ (protStandardFrame.wNonempty s).some
  let w₀ : SemProtWorld := .cfg (.comp (.explicit "i" (.atom "n")) (.atom "γ₀"))
  have hAt := hVal g w₀
  rw [Sat.imp_iff] at hAt
  have hCfg : Sat M g
      (config (comp (explicit (agentLit "i") (msgLit "n")) (stNomLit "γ₀"))) w₀ := by
    simp only [config, comp, explicit, agentLit, msgLit, stNomLit, Sat.appl_iff, Sat.cons_iff]
    exact ⟨.comp (.explicit "i" (.atom "n")) (.atom "γ₀"),
      ⟨(.explicit "i" (.atom "n"), .atom "γ₀"), ⟨⟨("i", .atom "n"), ⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
      Or.inl rfl⟩
  obtain ⟨⟨_, _⟩, ⟨⟨⟨_, bW, _⟩, ⟨_, hbW, _⟩, _⟩, _⟩, _⟩ := hAt hCfg
  simp only [Sat.and_iff, Sat.prop_iff, Sat.neg_iff] at hbW
  exact hbW.2 hbW.1

/-- Counterexample showing why `ProtAxiom.oss2` requires `IsProtTerm` on `a`, `b`, `m`: when
`a = ⊥`, the antecedent `⟪γ⟫` holds on `protStandardFrame` while `[recv b m] B b (X a m)`
fails. -/
theorem oss2_unrestricted_unsound :
    let a : ProtForm .agent := FormL.and (.prop "p") (.neg (.prop "p"))
    let b : ProtForm .agent := agentLit "r"
    let m : ProtForm .msg := msgLit "n"
    let γ : ProtForm .stNom := stNomLit "γ₀"
    ∃ M : Model.{0, 0} protSymbols, M.fr = protStandardFrame ∧
      ¬ ValidInModel M
        ((config γ).imp (action (recv b m) (believe b (explicitKnowledge a m)))) := by
  let M : Model.{0, 0} protSymbols :=
    { fr := protStandardFrame
      valProp := fun _ ↦ ∅
      valNom := fun {s} _ ↦
        match s with
        | .agent => "i"
        | .msg => .atom "n"
        | .act => .recv "r" (.atom "n")
        | .stNom => .atom "γ₀"
        | .st => "s₀"
        | .prot => .named "p₀" }
  refine ⟨M, rfl, fun hVal ↦ ?_⟩
  let g : Assignment protSymbols protStandardFrame := fun s _ ↦ (protStandardFrame.wNonempty s).some
  let w₀ : SemProtWorld := .cfg (.atom "γ₀")
  have hAt := hVal g w₀
  rw [Sat.imp_iff] at hAt
  have hCfg : Sat M g (config (stNomLit "γ₀")) w₀ := by
    simp only [config, stNomLit, Sat.appl_iff]
    exact ⟨.atom "γ₀", rfl, Or.inl rfl⟩
  obtain ⟨⟨_, _⟩, ⟨_, ⟨⟨_, _⟩, ⟨_, ⟨⟨aW, _⟩, ⟨haW, _⟩, _⟩⟩, _⟩⟩, _⟩ := hAt hCfg
  simp only [Sat.and_iff, Sat.prop_iff, Sat.neg_iff] at haW
  exact haW.2 haW.1

end Protocols

end Papers.arxiv_2606_27041

end
