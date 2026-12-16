import Dialogical.Basic
import Dialogical.Theorems
import Dialogical.Examples

/-! ## Basic.lean: Theorems -/

#print axioms mem_listChallenges
#print axioms mem_listDefences
#print axioms lt_of_statementAt
#print axioms lt_of_challengeAt
#print axioms mem_candidates_of_legal
#print axioms stuck_iff

/-! ## Basic.lean: Decidability Instances -/

#print axioms instDecIsChallenge
#print axioms instDecIsDefence

-- Wrapper definitions to transitively check all unnamed Decidable instances
def checkDecFormalRule (p : Play) (m : Move) : Decidable (FormalRule p m) := inferInstance
def checkDecLegalMove (v : Variant) (p : Play) (m : Move) : Decidable (LegalMove v p m) := inferInstance
def checkDecLegalPlay (v : Variant) (p : Play) : Decidable (LegalPlay v p) := inferInstance
def checkDecStuck (v : Variant) (p : Play) : Decidable (Stuck v p) := inferInstance
def checkDecWins (v : Variant) (X : Player) (p : Play) : Decidable (Wins v X p) := inferInstance

#print axioms checkDecFormalRule
#print axioms checkDecLegalMove
#print axioms checkDecLegalPlay
#print axioms checkDecStuck
#print axioms checkDecWins

/-! ## Theorems.lean -/

#print axioms not_isChallenge_atom
#print axioms not_isDefence_neg
#print axioms size_lt_of_isChallenge
#print axioms size_lt_of_isDefence
#print axioms not_legal_atomic_thesis
#print axioms formalRule_of_O
#print axioms Player.rank_pos
#print axioms isOpen_of_lastOpenChallenge
#print axioms any_defends_false_of_isOpen
#print axioms defenceCount_eq_zero
#print axioms legalMove_classical_of_intuitionistic
#print axioms legalPlay_classical_of_intuitionistic
#print axioms wins_unique

/-! ## Examples.lean -/

#print axioms Examples.lem_variants
#print axioms Examples.lem_intuitionistic
#print axioms Examples.lem_classical
#print axioms Examples.dne_variants
#print axioms Examples.dne_intuitionistic
#print axioms Examples.dne_classical
#print axioms Examples.mp_P_wins
#print axioms Examples.consequent_illegal
#print axioms Examples.consequent_O_wins
