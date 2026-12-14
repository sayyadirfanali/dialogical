inductive Formula
  | atom (n : Nat)
  | impl (A B : Formula)
  | conj (A B : Formula)
  | disj (A B : Formula)
  | neg  (A : Formula)
  deriving DecidableEq, Repr

inductive Attack
  | grant (A : Formula)  -- grant A (against A → B or ¬A)
  | left                 -- request left (against A ∧ B)
  | right                -- request right (against A ∧ B)
  | which                -- request which (against A ∨ B)
  deriving DecidableEq, Repr

/-- a `Move` can:
1. state the thesis (as a beginning move)
2. attack an earlier move
3. defend against an earlier attack (referred by position)
-/
inductive Move
  | thesis (A : Formula)            -- state thesis (move 0)
  | attack (j : Nat) (a : Attack)   -- attack move j with a
  | defend (j : Nat) (B : Formula)  -- answer attack j with B
  deriving DecidableEq, Repr

def Move.claim : Move → Option Formula
  | .thesis A            => some A
  | .attack _ (.grant A) => some A
  | .attack _ _          => none
  | .defend _ B          => some B

/-- `Play` is just a list of `Move`, where even moves are P's and odd are O's -/
abbrev Play := List Move
