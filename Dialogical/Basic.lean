inductive Formula
  | atom (n : Nat)
  | impl (A B : Formula)
  | and (A B : Formula)
  | or  (A B : Formula)
  | not (A : Formula)

inductive Side | left | right

inductive Attack
  | grant (A : Formula)  -- grant A (against A → B or ¬A)
  | left                 -- request left (against A ∧ B)
  | right                -- request right (against A ∧ B)
  | which                -- request which (against A ∨ B)

/-- a `Move` can:
1. state the thesis (as a beginning move)
2. attack an earlier move
3. defend against an earlier attack (referred by position)
-/
inductive Move
  | thesis (A : Formula)            -- state thesis (move 0)
  | attack (j : Nat) (a : Attack)
  | defend (j : Nat) (B : Formula)  -- answer attack j with B

def Move.claim : Move → Option Formula
  | .thesis A                   => some A
  | .attack _ (Attack.grant A)  => some A
  | .attack _ Attack.left       => none
  | .attack _ Attack.right      => none
  | .attack _ Attack.which      => none
  | .defend _ B                 => some B

/-- `Play` is just a list of `Move` with even moves are P's and odd are O's -/
abbrev Play := List Move
