import Dialogical.Basic

namespace Examples

def A : Formula := .atom 0
def B : Formula := .atom 1

-- Particle Rules
example : IsChallenge (.impl A B) (.grant A) := by decide
example : ¬ IsChallenge (.impl A B) (.grant B) := by decide
example : ¬ IsChallenge (.conj A B) .which := by decide
example : IsDefence (.conj A B) .right B := by decide
example : ¬ IsDefence (.conj A B) .left B := by decide
example : IsDefence (.disj A B) .which B := by decide
example : listChallenges (.conj A B) = [.left, .right] := by decide
example : listChallenges A = [] := by decide
example : listDefences (.impl A B) (.grant A) = [B] := by decide
example : listDefences (.impl A B) (.grant B) = [] := by decide
example : listDefences (.neg A) (.grant A) = [] := by decide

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

-- move `4` is legal
example : LegalMove .intuitionistic (ex.take 4) (.challenge 1 .which) := by decide
-- stating `B` at move `4` breaks the formal rule
example : ¬ LegalMove .intuitionistic (ex.take 4) (.defence 3 B) := by decide
-- after `O` states `B` at move `5`, move 6 becomes legal
example : LegalMove .intuitionistic (ex.take 6) (.defence 3 B) := by decide

example : LegalPlay .intuitionistic ex := by decide
example : Wins .intuitionistic .P ex := by decide

-- `A ∨ ¬A`
def lem : Play :=
  [ .thesis (.disj A (.neg A)), -- 0 P: `A ∨ ¬A`
    .challenge 0 .which,        -- 1 O: ask which?
    .defence 1 (.neg A),        -- 2 P: defend `¬A`
    .challenge 2 (.grant A) ]   -- 3 O: grant `A`

example : isOpen lem 1 = false := by decide
example : isOpen lem 3 = true := by decide
example : lastOpenChallenge lem .O = some 3 := by decide
example : lastOpenChallenge lem .P = none := by decide

example : LegalPlay .intuitionistic lem := by decide
example : ¬ LegalPlay .intuitionistic (lem ++ [.defence 1 A]) := by decide
example : LegalPlay .classical (lem ++ [.defence 1 A]) := by decide

-- `P` returns to challenge `1` (illegal under `SR1i`, legal under `SR1c`)
theorem lem_variants :
    ¬ LegalMove .intuitionistic lem (.defence 1 A) ∧
    LegalMove .classical lem (.defence 1 A) := by decide

theorem lem_intuitionistic : Wins .intuitionistic .O lem := by decide

theorem lem_classical : Wins .classical .P (lem ++ [.defence 1 A]) := by decide

-- `¬¬A → A`
def dne : Play :=
  [ .thesis (.impl (.neg (.neg A)) A),     -- 0 P: `¬¬A → A`
    .challenge 0 (.grant (.neg (.neg A))), -- 1 O: grant `¬¬A`
    .challenge 1 (.grant (.neg A)),        -- 2 P: grant `¬A` against `¬¬A`
    .challenge 2 (.grant A) ]              -- 3 O: grant `A` against `¬A`

theorem dne_variants :
    ¬ LegalMove .intuitionistic dne (.defence 1 A) ∧
    LegalMove .classical dne (.defence 1 A) := by decide

theorem dne_intuitionistic :
    Wins .intuitionistic .O
      (dne ++ [.challenge 1 (.grant (.neg A)), .challenge 4 (.grant A)]) := by decide

theorem dne_classical : Wins .classical .P (dne ++ [.defence 1 A]) := by decide

end Examples
