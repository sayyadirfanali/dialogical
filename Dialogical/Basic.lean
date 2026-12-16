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

-- challenges which can be played after `A`
def listChallenges : Formula → List Challenge
  | .impl A _ => [.grant A]
  | .neg A    => [.grant A]
  | .conj _ _ => [.left, .right]
  | .disj _ _ => [.which]
  | .atom _   => []

theorem mem_listChallenges {A : Formula} {c : Challenge} :
    IsChallenge A c → c ∈ listChallenges A := by
  intro h; cases h <;> simp [listChallenges]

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

-- defences which can be played after challenge `c` on `A`
def listDefences : Formula → Challenge → List Formula
  | .impl A B, .grant C => if C = A then [B] else []
  | .conj A _, .left    => [A]
  | .conj _ B, .right   => [B]
  | .disj A B, .which   => [A, B]
  | _, _                => []

theorem mem_listDefences {A : Formula} {c : Challenge} {B : Formula} :
    IsDefence A c B → B ∈ listDefences A c := by
  intro h; cases h <;> simp [listDefences]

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

-- how many moves in play `p` challenge the move at position `j` (rank limit)
def challengeCount (p : Play) (j : Nat) : Nat :=
  ((List.range p.length).filter fun i =>
    (challengeAt p i).map Prod.fst == some j).length

-- how many moves in `p` defend against the challenge at position `j` (`SR1c`)
def defenceCount (p : Play) (j : Nat) : Nat :=
  (p.filter (·.defends j)).length

/-- Structural Rules -/

-- `SR1i` or `SR1c`
inductive Variant
  | intuitionistic
  | classical
  deriving DecidableEq, Repr

-- there is a statement at `j` and `c` properly challenges it
def IsChallengeAt (p : Play) (j : Nat) (c : Challenge) : Prop :=
  match statementAt p j with
  | some A => IsChallenge A c
  | none => False

instance (p : Play) (j : Nat) (c : Challenge) : Decidable (IsChallengeAt p j c) := by
  unfold IsChallengeAt; split <;> infer_instance

-- there is a challenge at `j` and `B` properly defends it
def IsDefenceAt (p : Play) (j : Nat) (B : Formula) : Prop :=
  match challengeAt p j with
  | some (k, c) =>
    match statementAt p k with
    | some A => IsDefence A c B
    | none => False
  | none => False

instance (p : Play) (j : Nat) (B : Formula) : Decidable (IsDefenceAt p j B) := by
  unfold IsDefenceAt
  repeat' split
  all_goals infer_instance

-- `SR1`: may the next player defend against the challenge at j?
def DefenceRule (v : Variant) (p : Play) (j : Nat) : Prop :=
  match v with
  | .intuitionistic =>
    -- `SR1i`: only the opponent's last open challenge
    lastOpenChallenge p (playerAt p.length).other = some j
  | .classical =>
    -- `SR1c`: any earlier challenge of the opponent, at most rank-many times
    defenceCount p j < (playerAt p.length).rank

instance (v : Variant) (p : Play) (j : Nat) : Decidable (DefenceRule v p j) := by
  unfold DefenceRule; split <;> infer_instance

-- Formal Rule (`SR2.1`)
def FormalRule (p : Play) (m : Move) : Prop :=
  match m.statement with
  | some (.atom n) => playerAt p.length = .P → stated p .O (.atom n) = true
  | _ => True

instance (p : Play) (m : Move) : Decidable (FormalRule p m) := by
  unfold FormalRule; split <;> infer_instance

-- is move `m` legal given play `p` (at some stage)
def LegalMove (v : Variant) (p : Play) (m : Move) : Prop :=
  FormalRule p m ∧
  match m with
  | .thesis _ => p = []
  | .challenge j c =>
    playerAt j = (playerAt p.length).other ∧
    challengeCount p j < (playerAt p.length).rank ∧
    IsChallengeAt p j c
  | .defence j B =>
    playerAt j = (playerAt p.length).other ∧
    DefenceRule v p j ∧
    IsDefenceAt p j B

instance (v : Variant) (p : Play) (m : Move) : Decidable (LegalMove v p m) := by
  unfold LegalMove; split <;> infer_instance

def LegalPlay (v : Variant) (p : Play) : Prop :=
  ∀ i (h : i < p.length), LegalMove v (p.take i) p[i]

instance (v : Variant) (p : Play) : Decidable (LegalPlay v p) := by
  unfold LegalPlay; infer_instance

-- moves that refer to position `j` and follow particle rules
def listMovesAt (p : Play) (j : Nat) : List Move :=
  let cs := match statementAt p j with
    | some A => (listChallenges A).map (Move.challenge j)
    | none => []
  let ds := match challengeAt p j with
    | some (k, c) =>
      match statementAt p k with
      | some A => (listDefences A c).map (Move.defence j)
      | none => []
    | none => []
  cs ++ ds

def candidates (p : Play) : List Move :=
  (List.range p.length).flatMap (listMovesAt p)

theorem lt_of_statementAt {p : Play} {j : Nat} {A : Formula}
    (h : statementAt p j = some A) :
    j < p.length := by
  rcases Nat.lt_or_ge j p.length with hj | hj
  · exact hj
  · simp [statementAt, List.getElem?_eq_none hj] at h

theorem lt_of_challengeAt {p : Play} {j k : Nat} {c : Challenge}
    (h : challengeAt p j = some (k, c)) :
    j < p.length := by
  rcases Nat.lt_or_ge j p.length with hj | hj
  · exact hj
  · simp [challengeAt, List.getElem?_eq_none hj] at h

theorem mem_candidates_of_legal {v : Variant} {p : Play} {m : Move}
    (hp : p ≠ [])
    (h : LegalMove v p m) :
    m ∈ candidates p := by
  cases m with
  | thesis A => simp only [LegalMove] at h; exact absurd h.2 hp
  | challenge j c =>
    simp only [LegalMove] at h
    obtain ⟨_, _, _, hc⟩ := h
    unfold IsChallengeAt at hc
    cases hA : statementAt p j with
    | none => simp [hA] at hc
    | some A =>
      simp only [hA] at hc
      simp only [candidates, List.mem_flatMap, List.mem_range]
      refine ⟨j, lt_of_statementAt hA, ?_⟩
      simp only [listMovesAt, hA, List.mem_append, List.mem_map]
      exact Or.inl ⟨c, mem_listChallenges hc, rfl⟩
  | defence j B =>
    simp only [LegalMove] at h
    obtain ⟨_, _, _, hd⟩ := h
    unfold IsDefenceAt at hd
    cases hc : challengeAt p j with
    | none => simp [hc] at hd
    | some kc =>
      obtain ⟨k, c⟩ := kc
      cases hA : statementAt p k with
      | none => simp [hc, hA] at hd
      | some A =>
        simp only [hc, hA] at hd
        simp only [candidates, List.mem_flatMap, List.mem_range]
        refine ⟨j, lt_of_challengeAt hc, ?_⟩
        simp only [listMovesAt, hc, hA, List.mem_append, List.mem_map]
        exact Or.inr ⟨B, mem_listDefences hd, rfl⟩

-- game is stuck when player with turn has no legal move
def Stuck (v : Variant) (p : Play) : Prop :=
  ∀ m, ¬ LegalMove v p m

theorem stuck_iff {v : Variant} {p : Play}
    (hp : p ≠ []) :
    Stuck v p ↔ ∀ m ∈ candidates p, ¬ LegalMove v p m :=
  ⟨fun h m _ => h m, fun h m hm => h m (mem_candidates_of_legal hp hm) hm⟩

instance (v : Variant) (p : Play) : Decidable (Stuck v p) :=
  if hp : p = [] then
    isFalse (fun h => h (.thesis (.impl (.atom 0) (.atom 0)))
      (by subst hp; cases v <;> decide))
  else
    decidable_of_iff _ (stuck_iff hp).symm

-- `SR3`: `X` wins if the play is legal ∧ game is stuck with opponent's turn
def Wins (v : Variant) (X : Player) (p : Play) : Prop :=
  LegalPlay v p ∧ playerAt p.length = X.other ∧ Stuck v p

instance (v : Variant) (X : Player) (p : Play) : Decidable (Wins v X p) := by
  unfold Wins; infer_instance

namespace Examples

def A : Formula := .atom 0
def B : Formula := .atom 1

example : listChallenges (.conj A B) = [.left, .right] := by decide
example : listChallenges A = [] := by decide
example : listDefences (.impl A B) (.grant A) = [B] := by decide
example : listDefences (.impl A B) (.grant B) = [] := by decide
example : listDefences (.neg A) (.grant A) = [] := by decide

def lem : Play :=
  [ .thesis (.disj A (.neg A)), -- 0 P: `A ∨ ¬A`
    .challenge 0 .which,        -- 1 O: ask which?
    .defence 1 (.neg A),        -- 2 P: defend `¬A`
    .challenge 2 (.grant A) ]   -- 3 O: grant `A`

example : isOpen lem 1 = false := by decide
example : isOpen lem 3 = true := by decide
example : lastOpenChallenge lem .O = some 3 := by decide
example : lastOpenChallenge lem .P = none := by decide

-- page 6: `A ∨ B → B ∧ A` (our move `k` is the paper's `k + 2`)
def ex : Play :=
  [ .thesis (.impl (.disj A B) (.conj B A)), -- 0 P: `A ∨ B → B ∧ A`
    .challenge 0 (.grant (.disj A B)),       -- 1 O: grant `A ∨ B`
    .defence 1 (.conj B A),                  -- 2 P: state (defend) `B ∧ A`
    .challenge 2 .left,                      -- 3 O: demand left
    .challenge 1 .which,                     -- 4 P: ask which? for `A ∨ B`
    .defence 4 B,                            -- 5 O: state `B`
    .defence 3 B ]                           -- 6 P: state `B`

example : stated ex .O B = true := by decide
example : stated (ex.take 5) .O B = false := by decide
example : challengeCount ex 1 = 1 := by decide
example : defenceCount ex 3 = 1 := by decide
example : defenceCount ex 1 = 1 := by decide

-- `P` returns to challenge `1` (illegal under `SR1i`, legal under `SR1c`)
example : ¬ LegalMove .intuitionistic lem (.defence 1 A) := by decide
example : LegalMove .classical lem (.defence 1 A) := by decide

-- move `4` is legal
example : LegalMove .intuitionistic (ex.take 4) (.challenge 1 .which) := by decide
-- stating `B` at move `4` breaks the formal rule
example : ¬ LegalMove .intuitionistic (ex.take 4) (.defence 3 B) := by decide
-- after `O` states `B` at move `5`, move 6 becomes legal
example : LegalMove .intuitionistic (ex.take 6) (.defence 3 B) := by decide

example : LegalPlay .intuitionistic ex := by decide
example : LegalPlay .intuitionistic lem := by decide
example : ¬ LegalPlay .intuitionistic (lem ++ [.defence 1 A]) := by decide
example : LegalPlay .classical (lem ++ [.defence 1 A]) := by decide

example : Wins .intuitionistic .P ex := by decide
example : Wins .intuitionistic .O lem := by decide

end Examples
