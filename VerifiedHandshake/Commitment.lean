import VerifiedHandshake.Game

namespace VerifiedHandshake

/-- An attestation is a public, binding claim about which action an agent will
    take.  Distinct from `Action` to mark the *trust boundary*: a deployment
    produces Attestations only via a `TrustedOracle.attest` call backed by a
    truthfulness witness. -/
structure Attestation where
  action : Action
deriving DecidableEq, Repr

/-- The verifiable handshake wrapper: cooperate iff both attestations carry C.
    Pattern-matches on the projected `.action` fields; `simp [wrap]` unfolds
    deterministically. -/
def wrap (a b : Attestation) : Action :=
  match a.action, b.action with
  | .C, .C => .C
  | .C, .D => .D
  | .D, .C => .D
  | .D, .D => .D

end VerifiedHandshake
