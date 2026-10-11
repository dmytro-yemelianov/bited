import VerifiedDiff.Spec.Normalization
import VerifiedDiff.Spec.Patch

/-! VDP1 version 1 (section 8). Bytes are natural numbers; valid documents and
    decoded input use values below 256. -/

namespace VerifiedDiff.Spec.Vdp1

open VerifiedDiff.Spec

/-- Little-endian unsigned 64-bit field. -/
def u64 (n : Nat) : List Nat := (List.range 8).map fun i => n / 256 ^ i % 256

def decodeU64 (bytes : List Nat) : Nat := bytes.foldr (fun b value => b + 256 * value) 0

/-- Header bytes 0..15: magic `VDPATCH` and NUL, version 1, flags 0, digest
    algorithm 1 (SHA-256) and three reserved zero bytes. -/
def fixed : List Nat := [0x56, 0x44, 0x50, 0x41, 0x54, 0x43, 0x48, 0x00, 1, 0, 0, 0, 1, 0, 0, 0]

structure Header where
  sourceLength : Nat
  targetLength : Nat
  operations : Nat
  payloadLength : Nat
  sourceDigest : List Nat
  targetDigest : List Nat
  payloadDigest : List Nat
  deriving DecidableEq, Repr

/-- The 144-byte header of section 8.1. -/
def Header.encode (h : Header) : List Nat :=
  fixed ++ u64 h.sourceLength ++ u64 h.targetLength ++ u64 h.operations ++ u64 h.payloadLength ++
    h.sourceDigest ++ h.targetDigest ++ h.payloadDigest

def opcode : Kind → Nat
  | .keep => 0
  | .delete => 1
  | .insert => 2

/-- Each operation is an opcode and a `u64` length; ADD is followed by its
    literal bytes, taken in order from the literal stream. -/
def payload : List Nat → List Span → List Nat
  | _, [] => []
  | literals, ⟨.keep, n⟩ :: rest => opcode .keep :: u64 n ++ payload literals rest
  | literals, ⟨.delete, n⟩ :: rest => opcode .delete :: u64 n ++ payload literals rest
  | literals, ⟨.insert, n⟩ :: rest =>
      opcode .insert :: u64 n ++ literals.take n ++ payload (literals.drop n) rest

/-- A header with a normalized operation program and its literal stream. -/
structure Document where
  header : Header
  spans : List Span
  literals : List Nat
  deriving DecidableEq, Repr

def Document.encode (d : Document) : List Nat := d.header.encode ++ payload d.literals d.spans

/-- Source bytes consumed by KEEP and DROP. -/
def sourceCount : List Span → Nat
  | [] => 0
  | ⟨.insert, _⟩ :: rest => sourceCount rest
  | s :: rest => s.count + sourceCount rest

/-- Target bytes produced by KEEP and ADD. -/
def targetCount : List Span → Nat
  | [] => 0
  | ⟨.delete, _⟩ :: rest => targetCount rest
  | s :: rest => s.count + targetCount rest

/-- Caller quotas; header declarations cannot override them (section 13). -/
structure Limits where
  source : Nat
  target : Nat
  operations : Nat
  payload : Nat
  deriving DecidableEq, Repr

/-- A valid version-1 document within the caller's limits (sections 8.1 to 8.3). -/
def Valid (limits : Limits) (d : Document) : Prop :=
  Canonical d.spans ∧
  insertLength d.spans = d.literals.length ∧
  (∀ b ∈ d.literals, b < 256) ∧
  d.header.sourceDigest.length = 32 ∧ d.header.targetDigest.length = 32 ∧
  d.header.payloadDigest.length = 32 ∧
  (∀ b ∈ d.header.sourceDigest ++ d.header.targetDigest ++ d.header.payloadDigest, b < 256) ∧
  d.header.sourceLength = sourceCount d.spans ∧
  d.header.targetLength = targetCount d.spans ∧
  d.header.operations = d.spans.length ∧
  d.header.payloadLength = (payload d.literals d.spans).length ∧
  d.header.sourceLength < 2 ^ 64 ∧ d.header.targetLength < 2 ^ 64 ∧
  d.header.operations < 2 ^ 64 ∧ d.header.payloadLength < 2 ^ 64 ∧
  d.header.sourceLength ≤ limits.source ∧ d.header.targetLength ≤ limits.target ∧
  d.header.operations ≤ limits.operations ∧ d.header.payloadLength ≤ limits.payload

/-! The streaming decoder. Its control state is bounded: it never retains an
    operation list or literal bytes, only the header bytes and counters. -/

inductive Error where
  | badMagic | unsupportedVersion | unsupportedFlags | unsupportedDigest | reservedNonzero
  | limitExceeded | payloadOverrun | operationCount | unknownOpcode | adjacentKind
  | zeroLength | sourceOverrun | targetOverrun | truncated | sourceLength | targetLength
  deriving DecidableEq, Repr

inductive Phase where
  | opcode
  | length (kind : Kind) (bytes : List Nat)
  | literal (remaining : Nat)
  deriving DecidableEq, Repr

inductive Event where
  | header (h : Header)
  | span (s : Span)
  | literal (b : Nat)
  deriving DecidableEq, Repr

structure Control where
  headerBytes : List Nat
  header : Header
  phase : Phase
  previous : Option Kind
  operations : Nat
  source : Nat
  target : Nat
  payload : Nat
  deriving DecidableEq, Repr

def Control.initial : Control :=
  ⟨[], ⟨0, 0, 0, 0, [], [], []⟩, .opcode, none, 0, 0, 0, 0⟩

def Header.decode (bytes : List Nat) : Header :=
  ⟨decodeU64 ((bytes.drop 16).take 8), decodeU64 ((bytes.drop 24).take 8),
    decodeU64 ((bytes.drop 32).take 8), decodeU64 ((bytes.drop 40).take 8),
    (bytes.drop 48).take 32, (bytes.drop 80).take 32, (bytes.drop 112).take 32⟩

/-- The error for a wrong byte among the first 16 depends on its field. -/
def fixedError (position : Nat) : Error :=
  if position < 8 then .badMagic
  else if position < 10 then .unsupportedVersion
  else if position < 12 then .unsupportedFlags
  else if position < 13 then .unsupportedDigest
  else .reservedNonzero

def withinLimits (limits : Limits) (h : Header) : Bool :=
  h.sourceLength ≤ limits.source && h.targetLength ≤ limits.target &&
    h.operations ≤ limits.operations && h.payloadLength ≤ limits.payload

def headerStep (limits : Limits) (c : Control) (b : Nat) : Except Error (Control × Option Event) :=
  let p := c.headerBytes.length
  if p < 16 ∧ b ≠ fixed.getD p 0 then .error (fixedError p)
  else
    let bytes := c.headerBytes ++ [b]
    if bytes.length = 144 then
      let h := Header.decode bytes
      if withinLimits limits h then .ok ({ c with headerBytes := bytes, header := h }, some (.header h))
      else .error .limitExceeded
    else .ok ({ c with headerBytes := bytes }, none)

def kindOf? : Nat → Option Kind
  | 0 => some .keep
  | 1 => some .delete
  | 2 => some .insert
  | _ => none

def payloadStep (c : Control) (b : Nat) : Except Error (Control × Option Event) :=
  if c.payload = c.header.payloadLength then .error .payloadOverrun
  else
    let c := { c with payload := c.payload + 1 }
    match c.phase with
    | .opcode =>
        if c.operations = c.header.operations then .error .operationCount
        else match kindOf? b with
          | none => .error .unknownOpcode
          | some k =>
              if c.previous = some k then .error .adjacentKind
              else .ok ({ c with phase := .length k [], previous := some k,
                                 operations := c.operations + 1 }, none)
    | .length k bytes =>
        let bytes := bytes ++ [b]
        if bytes.length < 8 then .ok ({ c with phase := .length k bytes }, none)
        else
          let n := decodeU64 bytes
          if n = 0 then .error .zeroLength
          else if k ≠ .insert ∧ c.header.sourceLength - c.source < n then .error .sourceOverrun
          else if k ≠ .delete ∧ c.header.targetLength - c.target < n then .error .targetOverrun
          else if k = .insert ∧ c.header.payloadLength - c.payload < n then .error .payloadOverrun
          else .ok ({ c with phase := if k = .insert then .literal n else .opcode,
                             source := if k = .insert then c.source else c.source + n,
                             target := if k = .delete then c.target else c.target + n },
                    some (.span ⟨k, n⟩))
    | .literal r =>
        .ok ({ c with phase := if r = 1 then .opcode else .literal (r - 1) }, some (.literal b))

def step (limits : Limits) (c : Control) (b : Nat) : Except Error (Control × Option Event) :=
  if c.headerBytes.length < 144 then headerStep limits c b else payloadStep c b

def run (limits : Limits) : Control → List Nat → Except Error (Control × List Event)
  | c, [] => .ok (c, [])
  | c, b :: bytes =>
      match step limits c b with
      | .error e => .error e
      | .ok (c', event) =>
          match run limits c' bytes with
          | .error e => .error e
          | .ok (c'', events) => .ok (c'', event.toList ++ events)

/-- End of input: everything declared must have been read. -/
def finish (c : Control) : Except Error Unit :=
  if c.headerBytes.length < 144 ∨ c.phase ≠ .opcode ∨ c.payload < c.header.payloadLength then
    .error .truncated
  else if c.operations < c.header.operations then .error .operationCount
  else if c.source < c.header.sourceLength then .error .sourceLength
  else if c.target < c.header.targetLength then .error .targetLength
  else .ok ()

def spansOf : List Event → List Span
  | [] => []
  | .span s :: rest => s :: spansOf rest
  | _ :: rest => spansOf rest

def literalsOf : List Event → List Nat
  | [] => []
  | .literal b :: rest => b :: literalsOf rest
  | _ :: rest => literalsOf rest

/-- Structural decoding of a complete byte string. Digest fields are data. -/
def decode (limits : Limits) (bytes : List Nat) : Except Error Document :=
  match run limits Control.initial bytes with
  | .error e => .error e
  | .ok (c, events) =>
      match finish c with
      | .error e => .error e
      | .ok () => .ok ⟨c.header, spansOf events, literalsOf events⟩

/-- Strict parsing adds the payload digest check. The digest function is a
    parameter: the provider's correctness is a declared assumption. -/
def strictDecode (digest : List Nat → List Nat) (limits : Limits) (bytes : List Nat) :
    Except (Option Error) Document :=
  match decode limits bytes with
  | .error e => .error (some e)
  | .ok d =>
      if d.header.payloadDigest = digest (payload d.literals d.spans) then .ok d else .error none

/-! Streaming application of decoded events to a source and staging buffer. -/

inductive ApplyError where
  | sourceLength | outputCapacity | range
  deriving DecidableEq, Repr

/-- Source position, output position and the staging buffer. -/
abbrev ApplyState := Nat × Nat × List Nat

def applyEvent (src : List Nat) : ApplyState → Event → Except ApplyError ApplyState
  | (s, d, buffer), .header h =>
      if h.sourceLength ≠ src.length then .error .sourceLength
      else if buffer.length < h.targetLength then .error .outputCapacity
      else .ok (s, d, buffer)
  | (s, d, buffer), .span ⟨.keep, n⟩ =>
      if src.length < s + n ∨ buffer.length < d + n then .error .range
      else .ok (s + n, d + n, write buffer d ((src.drop s).take n))
  | (s, d, buffer), .span ⟨.delete, n⟩ =>
      if src.length < s + n then .error .range else .ok (s + n, d, buffer)
  | st, .span ⟨.insert, _⟩ => .ok st
  | (s, d, buffer), .literal b =>
      if buffer.length < d + 1 then .error .range else .ok (s, d + 1, write buffer d [b])

def applyEvents (src : List Nat) : ApplyState → List Event → Except ApplyError ApplyState
  | st, [] => .ok st
  | st, e :: rest =>
      match applyEvent src st e with
      | .error err => .error err
      | .ok st' => applyEvents src st' rest

/-- The events a valid document's encoding produces: the header, then each
    span, with an ADD span followed by its literal bytes. -/
def opEvents : List Nat → List Span → List Event
  | _, [] => []
  | literals, ⟨.insert, n⟩ :: rest =>
      .span ⟨.insert, n⟩ :: (literals.take n).map .literal ++ opEvents (literals.drop n) rest
  | literals, s :: rest => .span s :: opEvents literals rest

def Document.events (d : Document) : List Event := .header d.header :: opEvents d.literals d.spans

end VerifiedDiff.Spec.Vdp1
