inductive Formula
  | atom (n : Nat)            -- atomic proposition
  | impl (A B : Formula)      -- `A → B`
  | conj (A B : Formula)      -- `A ∧ B`
  | disj (A B : Formula)      -- `A ∨ B`
  | neg  (A : Formula)        -- `¬A`
  deriving DecidableEq, Repr

inductive Challenge
  | grant (A : Formula)  -- `Y ! A` : grants `A` against A → B or ¬A
  | left                 -- `Y ?L∧` : asks `left` against A ∧ B
  | right                -- `Y ?R∧` : asks `right` against A ∧ B
  | which                -- `Y ?∨`  : asks `which` against A ∨ B
  deriving DecidableEq, Repr

/-- A move is one of:
1. the thesis (`SR0`)
2. a challenge on an earlier move
3. a defence against an earlier challenge, named by its position
-/
inductive Move
  | thesis    (A : Formula)               -- `P ! A`, move 0
  | challenge (j : Nat) (c : Challenge)   -- challenge the move at position j
  | defence   (j : Nat) (B : Formula)     -- `X ! B`, against the challenge at position j
  deriving DecidableEq, Repr

/-- The formula `A` which a move (`X ! A`) states and `none` if the move is a request (`Y ? _`) -/
def Move.statement : Move → Option Formula
  | .thesis A               => some A
  | .challenge _ (.grant A) => some A
  | .challenge _ _          => none
  | .defence _ B            => some B

abbrev Play := List Move

/-- Particle Rules: `Challenge` after a `Formula` -/

inductive IsChallenge : Formula → Challenge → Prop
  -- grant antecedent `A` against `A → B`
  | cImpl  {A B : Formula} : IsChallenge (.impl A B) (.grant A)
  -- grant `A` against `¬A`
  | cNeg   {A : Formula}   : IsChallenge (.neg A) (.grant A)
  -- ask for left side of `A ∧ B`
  | cAndL  {A B : Formula} : IsChallenge (.conj A B) .left
  -- ask for right side of `A ∧ B`
  | cAndR {A B : Formula} : IsChallenge (.conj A B) .right
  -- ask which side of `A ∨ B`
  | cWhich {A B : Formula} : IsChallenge (.disj A B) .which

instance instDecIsChallenge : (A : Formula) → (c : Challenge) → Decidable (IsChallenge A c)
  | .impl A _, .grant C =>
    if h : C = A
    then isTrue (by subst h; exact .cImpl)
    else isFalse (by intro hc; cases hc; exact h rfl)
  | .neg A, .grant C =>
    if h : C = A
    then isTrue (by subst h; exact .cNeg)
    else isFalse (by intro hc; cases hc; exact h rfl)
  | .conj _ _, .left  => isTrue .cAndL
  | .conj _ _, .right => isTrue .cAndR
  | .disj _ _, .which => isTrue .cWhich
  | .atom _, _
  | .impl _ _, .left
  | .impl _ _, .right
  | .impl _ _, .which
  | .conj _ _, .grant _
  | .conj _ _, .which
  | .disj _ _, .grant _
  | .disj _ _, .left
  | .disj _ _, .right
  | .neg _, .left
  | .neg _, .right
  | .neg _, .which =>
    isFalse (by intro h; cases h)

/-- Particle Rules: `Defence` after a `Formula` and `Challenge`
 NB: `IsChallenge` needs to look only at the `Formula` but `IsDefence` needs both `Formula` and `Challenge` to determine legality
-/
inductive IsDefence : Formula → Challenge → Formula → Prop
  -- state `B` after `A` is granted against `A → B`
  | dImpl   {A B : Formula} : IsDefence (.impl A B) (.grant A) B
  -- state `A` after asked left side of `A ∧ B`
  | dAndL   {A B : Formula} : IsDefence (.conj A B) .left A
  -- state `B` after asked right side of `A ∧ B`
  | dAndR  {A B : Formula} : IsDefence (.conj A B) .right B
  -- choose `A` after asked which side of `A ∨ B`
  | dOrL {A B : Formula} : IsDefence (.disj A B) .which A
  -- choose `B` after asked which side of `A ∨ B`
  | dOrR {A B : Formula} : IsDefence (.disj A B) .which B

instance instDecIsDefence : (A : Formula) → (c : Challenge) → (D : Formula) → Decidable (IsDefence A c D)
  | .impl A B, .grant C, D =>
    if h : C = A ∧ D = B
    then isTrue (by rcases h with ⟨rfl, rfl⟩; exact .dImpl)
    else isFalse (by intro hd; cases hd; exact h ⟨rfl, rfl⟩)
  | .conj A _, .left, D =>
    if h : D = A
    then isTrue (by subst h; exact .dAndL)
    else isFalse (by intro hd; cases hd; exact h rfl)
  | .conj _ B, .right, D =>
    if h : D = B
    then isTrue (by subst h; exact .dAndR)
    else isFalse (by intro hd; cases hd; exact h rfl)
  | .disj A B, .which, D =>
    if h : D = A
    then isTrue (by subst h; exact .dOrL)
    else if h' : D = B
      then isTrue (by subst h'; exact .dOrR)
      else isFalse (by intro hd; cases hd <;> first | exact h rfl | exact h' rfl)
  | .atom _, _, _
  | .impl _ _, .left, _
  | .impl _ _, .right, _
  | .impl _ _, .which, _
  | .conj _ _, .grant _, _
  | .conj _ _, .which, _
  | .disj _ _, .grant _, _
  | .disj _ _, .left, _
  | .disj _ _, .right, _
  | .neg _, _, _ =>
    isFalse (by intro h; cases h)

/-- Player -/
inductive Player
  | P
  | O
  deriving DecidableEq, Repr

def Player.other : Player → Player
  | .P => .O
  | .O => .P

def Player.rank : Player → Nat
  | .P => 2
  | .O => 1

-- player at move `i`
def playerAt (i : Nat) : Player :=
  if i % 2 = 0 then .P else .O

-- formula stated at position `j`, if any
def statementAt (p : Play) (j : Nat) : Option Formula := p[j]?.bind Move.statement

-- challenge at position `j`, if any
def challengeAt (p : Play) (j : Nat) : Option (Nat × Challenge) :=
  match p[j]? with
  | some (.challenge k c) => some (k, c)
  | _ => none

-- does move `m` defend against the challenge at position `j`
def Move.defends (m : Move) (j : Nat) : Bool :=
  match m with
  | .defence i _ => i == j
  | _ => false

-- is move at `j` a challenge and no move defends against it
def isOpen (p : Play) (j : Nat) : Bool :=
  (challengeAt p j).isSome && !(p.any (fun x => x.defends j))

-- latest open challenge made by player `X`
def lastOpenChallenge (p : Play) (X : Player) : Option Nat :=
  ((List.range p.length).filter (fun i => playerAt i == X && isOpen p i)).getLast?

-- player `X` stated formula `A` somewhere in play `p`
def stated (p : Play) (X : Player) (A : Formula) : Bool :=
  (List.range p.length).any fun i =>
    playerAt i == X && statementAt p i == some A

-- how many moves in play `p` challenge the move at position `j` (`SR1c`)
def challengeCount (p : Play) (j : Nat) : Nat :=
  ((List.range p.length).filter fun i =>
    (challengeAt p i).map Prod.fst == some j).length

-- how many moves in `p` defend against the challenge at position `j` (`SR1c`)
def defenceCount (p : Play) (j : Nat) : Nat :=
  (p.filter (·.defends j)).length

namespace Examples

def A : Formula := .atom 0
def B : Formula := .atom 1

def lem : Play :=
  [ .thesis (.disj A (.neg A)), -- 0 P: `A ∨ ¬A`
    .challenge 0 .which,        -- 1 O: ask which?
    .defence 1 (.neg A),         -- 2 P: defend `¬A`
    .challenge 2 (.grant A) ]    -- 3 O: grant `A`

example : isOpen lem 1 = false := by decide
example : isOpen lem 3 = true := by decide
example : lastOpenChallenge lem .O = some 3 := by decide
example : lastOpenChallenge lem .P = none := by decide

-- page 6: `A ∨ B → B ∧ A`
def p6 : Play :=
  [ .thesis (.impl (.disj A B) (.conj B A)), -- 0 P: `A ∨ B → B ∧ A`
    .challenge 0 (.grant (.disj A B)),       -- 1 O: grant `A ∨ B`
    .defence 1 (.conj B A),                  -- 2 P: state (defend) `B ∧ A`
    .challenge 2 .left,                      -- 3 O: demand left
    .challenge 1 .which,                     -- 4 P: ask which? for `A ∨ B`
    .defence 4 B,                            -- 5 O: state `B`
    .defence 3 B ]                           -- 6 P: state `B`

example : stated p6 .O B = true := by decide
example : stated (p6.take 5) .O B = false := by decide
example : challengeCount p6 1 = 1 := by decide
example : defenceCount p6 3 = 1 := by decide
example : defenceCount p6 1 = 1 := by decide

end Examples
