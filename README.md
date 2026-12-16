# dialogical

Lean 4 exploration of dialogical logic with a propositional scope.
We follow the basic framework described in section 5.1 of Rahman & Gallois (2024), "Dialogical Logic and Constructive Type Theory: New Explorations".

We use core Lean only, without Mathlib, and no proof uses `Classical.choice` (fully constructive).

The particle rules, which give the local meaning of the logical constants, are defined on their own and never mention a player.
The structural rules, which give global meaning, are defined on top of them.
The rule that separates intuitionistic from classical play (SR1i or SR1c) is a single parameter, so the same play can be checked under both.

## Dialogical Logic

Dialogical logic tries to explain validity of a proposition through a dialogue-like game.

### Players
There are two players in the game:
1. Proponent (P) states the thesis and must defend it.
2. Opponent (O) tries to challenge it by various means described by rules.

### Moves
Each move has a form and a role.

By form, a move is:
1. Statement (!) which asserts a formula.
2. Request (?) which asks the other player for something.

By role, a move is:
1. Thesis which states the proposition and can only be played at the beginning.
2. Challenge on an earlier statement of the other player.
3. Defence against an earlier challenge of the other player.

Requests are always challenges, and defences are always statements.
Apart from the thesis, every kind of move can be played by either player.

### Rules
There are two different levels of rules:
1. Particle rules describe the local meaning of each logical constant by defining how a statement can be challenged and how it can be defended. For example, a conjunction is challenged by asking for one side of the challenger's choice, and a disjunction is challenged by asking the defender to choose a side. These rules are the same for both players.

2. Structural rules organise the global gameplay. They describe who starts the game and which moves can be played and when the game ends.

An interesting aspect of dialogical logic is that the structural rules chosen can give rise to different logical systems, even when the particle rules remain the same. For example, both classical and intuitionistic logic share the same particle rules but differ on a single structural rule.

One structural rule plays a special role. The formal rule (SR2.1) says that P may state an atom only after O has stated it, and that atoms cannot be challenged. So P can only win by using what O has conceded, and the outcome depends on the form of the thesis rather than the content of its atoms.

Refer to the paper for a more detailed description of rules.

## Formalisation

The formalisation is built in layers: formulas and moves, then the particle and structural rules, and finally whole plays and winning.

Since we're working in propositional logic, every `Formula` is built from atoms with `→`, `∧`, `∨` and `¬`.

```lean
inductive Formula
  | atom (n : Nat)
  | impl (A B : Formula)
  | conj (A B : Formula)
  | disj (A B : Formula)
  | neg  (A : Formula)
```

Every `Move` is the thesis, a challenge on the statement at some earlier position, or a defence against the challenge at some earlier position.

```lean
inductive Challenge
  | grant (A : Formula)  -- `Y ! A` against `A → B` or `¬A`
  | left                 -- `Y ?L∧`
  | right                -- `Y ?R∧`
  | which                -- `Y ?∨`

inductive Move
  | thesis    (A : Formula)               -- `P ! A`, move 0
  | challenge (j : Nat) (c : Challenge)   -- challenge the move at position j
  | defence   (j : Nat) (B : Formula)     -- defend against the challenge at position j
```

A `Play` is the list of moves in order, with P at even positions and O at odd ones.

`Play` is plain data and legality is checked separately. So, an illegal move can still be written down and shown to be illegal.

Particle rules are defined by predicates `IsChallenge` and `IsDefence` which encode Table 5.1 from paper.

It is important to note that no particle rule mentions a player (same for `P` and `O`).

```lean
inductive IsChallenge : Formula → Challenge → Prop
  | cImpl  : IsChallenge (.impl A B) (.grant A)
  | cNeg   : IsChallenge (.neg A) (.grant A)
  | cAndL  : IsChallenge (.conj A B) .left
  | cAndR  : IsChallenge (.conj A B) .right
  | cWhich : IsChallenge (.disj A B) .which

inductive IsDefence : Formula → Challenge → Formula → Prop
  | dImpl : IsDefence (.impl A B) (.grant A) B
  | dAndL : IsDefence (.conj A B) .left A
  | dAndR : IsDefence (.conj A B) .right B
  | dOrL  : IsDefence (.disj A B) .which A
  | dOrR  : IsDefence (.disj A B) .which B
```

Structural rules are described by predicate `LegalMove v p m` which states that a move `m` may follow play `p` (variant `v` selects intuitionistic `SR1i` or classical `SR1c`).
It checks that:
- the move refers to an earlier move of the opponent
- the particle rules hold for the statement or challenge it refers to
- the repetition ranks, the `DefenceRule` and the `FormalRule` are respected

```lean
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
```

`LegalPlay` describes a legal game and holds only when every move was legal when it was played.

```lean
def LegalPlay (v : Variant) (p : Play) : Prop :=
  ∀ i (h : i < p.length), LegalMove v (p.take i) p[i]
```

`Wins` follows SR3: the play is legal, it is the opponent's turn, and the opponent has no legal move.

To check this, the code lists the moves the particle rules make available and proves that every legal move is among them.

```lean
def Stuck (v : Variant) (p : Play) : Prop :=
  ∀ m, ¬ LegalMove v p m

def Wins (v : Variant) (X : Player) (p : Play) : Prop :=
  LegalPlay v p ∧ playerAt p.length = X.other ∧ Stuck v p
```

## Notation

| Paper                                | Lean                                   |
|--------------------------------------|----------------------------------------|
| P, O                                 | even and odd positions in a play       |
| `X ! A` (statement)                  | a move whose `statement` is `some A`   |
| `Y ! A` against `A → B` or `¬A`      | `Challenge.grant A`                    |
| `Y ?L∧`, `Y ?R∧`                     | `Challenge.left`, `Challenge.right`    |
| `Y ?∨`                               | `Challenge.which`                      |
| challenge on move `j`                | `Move.challenge j c`                   |
| defence against the challenge at `j` | `Move.defence j B`                     |
| SR1i, SR1c                           | `Variant.intuitionistic`, `.classical` |

## Results

### Theorems (`Theorems.lean`)

- Every move and play legal under `SR1i` is also legal under `SR1c` (`legalMove_classical_of_intuitionistic`, `legalPlay_classical_of_intuitionistic`). The converse fails, as shown in examples. So, `SR1i` is strictly more restrictive.
- A challenge always states a smaller formula than the statement it challenges, and a defence a smaller formula than the challenged statement (`size_lt_of_isChallenge`, `size_lt_of_isDefence`). These are the basic lemmas for the planned termination proof.
- Atoms cannot be challenged (`not_isChallenge_atom`).
- A challenge on a negation has no defence (`not_isDefence_neg`)
- The thesis can never be an atom (`not_legal_atomic_thesis`), and the formal rule never restricts O (`formalRule_of_O`).
- At most one player wins a play (`wins_unique`).

### Examples (`Examples.lean`)

1. `A ∨ B → B ∧ A` (example play from paper): The play is legal and P wins, as in the paper. At move 4 (move 6 in paper), P cannot yet state `B`, because O has not stated it and doing so breaks the formal rule.
2. `A ∧ (A → B) → B`: P wins under `SR1i`. He asks O for both parts of her conjunction (which needs rank 2), grants `A` to O's implication, and answers with the `B` that O concedes.
3. `A ∨ ¬A` (Law of Excluded Middle): in a particular play, P wins under `SR1c` but loses under `SR1i`.
4. `¬¬A → A` (Double Negation Elimination): the same pattern as `A ∨ ¬A`.
5. `(A → B) ∧ B → A` (Aristotle's fallacy of the consequent): P would like to conclude `A`, but O never stated it, so the move breaks the formal rule. P has no other legal move, and O wins under both `SR1i` and `SR1c`.

We must mention that at this stage these results are about single plays. Proving validity or invalidity needs strategies which are planned later.

No proof uses any classical axioms. This can be checked by running `lake build` which checks this via `Axioms.lean`.

## Design Choices

- As stated, a `Play` is just a list of `Move`s, so an illegal move can be written down and then shown to be illegal.
- We fix ranks at O = 1 and P = 2 which are the values the paper suggests (`SR0`) but don't make the fixing a move in the play. So, our move `k` corresponds to move `k + 2` in paper for any play.
- Everything is shared between the intuitionistic and classical games except `SR1` rule, which reflects the remark that these logics differ in a single structural rule.
- `SR3` talks about all possible moves and to prove that winning is decidable, it lists the available candidate moves at each position, and proves that every legal move is among them.
- `SR2.1` is implemented as `FormalRule` but the Socratic rule (`SR2.2`) for material plays is not implemented yet.

## Next Steps

- **Strategies and Validity:** define winning strategies for P, and validity as the existence of one.
- **Termination:** prove that every legal play has bounded length, using the shrinking theorems of formula size together with the repetition ranks.
- **Felscher-style Result:** show that provability in some system, say sequent calculus, gives P a winning strategy, scoped for propositional logic.
- **Local Reasons:** extend the framework towards Immanent Reasoning II.

## Reference

S. Rahman and L. Gallois, "Dialogical Logic and Constructive Type Theory: New Explorations", in A. Klev (ed.), *The Architecture and Archaeology of Modern Logic*, Springer, 2024, pp. 31–61.

## Authorship

I made the core model while Claude and Gemini assisted with decidability instances and proofs. I have reviewed all the theorems and definitions manually. The proofs have been verified by the Lean kernel.

## Contact
Irfan Ali | irfanali.org
