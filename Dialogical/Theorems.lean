import Dialogical.Basic

-- particle rules

theorem not_isChallenge_atom (n : Nat) (c : Challenge) :
    ¬ IsChallenge (.atom n) c := by
  intro h; cases h

theorem not_isDefence_neg (A : Formula) (c : Challenge) (B : Formula) :
    ¬ IsDefence (.neg A) c B := by
  intro h; cases h

def Formula.size : Formula → Nat
  | .atom _   => 1
  | .impl A B => A.size + B.size + 1
  | .conj A B => A.size + B.size + 1
  | .disj A B => A.size + B.size + 1
  | .neg A    => A.size + 1

theorem size_lt_of_isChallenge {A C : Formula}
    (h : IsChallenge A (.grant C)) :
    C.size < A.size := by
  cases h <;> (simp only [Formula.size]; omega)

theorem size_lt_of_isDefence {A B : Formula} {c : Challenge}
    (h : IsDefence A c B) :
    B.size < A.size := by
  cases h <;> (simp only [Formula.size]; omega)

-- formal rule (`SR2.1`)

theorem not_legal_atomic_thesis (v : Variant) (n : Nat) :
    ¬ LegalMove v [] (.thesis (.atom n)) := by
  intro h
  have h1 := h.1
  simp only [FormalRule, Move.statement] at h1
  have h2 := h1 rfl
  simp [stated] at h2

theorem formalRule_of_O {p : Play} {m : Move}
    (h : playerAt p.length = .O) :
    FormalRule p m := by
  unfold FormalRule
  split
  · intro hP; rw [h] at hP; cases hP
  · trivial

-- `SR1i` and `SR1c`

theorem Player.rank_pos (X : Player) : 0 < X.rank := by
  cases X <;> decide

theorem isOpen_of_lastOpenChallenge {p : Play} {X : Player} {j : Nat}
    (h : lastOpenChallenge p X = some j) :
    isOpen p j = true := by
  unfold lastOpenChallenge at h
  have hm := List.mem_of_getLast? h
  rw [List.mem_filter] at hm
  simp only [Bool.and_eq_true] at hm
  exact hm.2.2

theorem any_defends_false_of_isOpen {p : Play} {j : Nat}
    (h : isOpen p j = true) :
    p.any (·.defends j) = false := by
  unfold isOpen at h
  cases hp : p.any (·.defends j) with
  | false => rfl
  | true => rw [hp] at h; simp at h

theorem defenceCount_eq_zero {p : Play} {j : Nat}
    (h : p.any (·.defends j) = false) :
    defenceCount p j = 0 := by
  unfold defenceCount
  induction p with
  | nil => rfl
  | cons m ms ih =>
    cases hm : m.defends j
    · rw [List.any_cons, hm, Bool.false_or] at h
      rw [List.filter_cons_of_neg (by simp [hm])]
      exact ih h
    · rw [List.any_cons, hm, Bool.true_or] at h
      cases h

-- every move legal under `SR1i` is legal under `SR1c`
theorem legalMove_classical_of_intuitionistic {p : Play} {m : Move}
    (h : LegalMove .intuitionistic p m) :
    LegalMove .classical p m := by
  cases m with
  | thesis A => exact h
  | challenge j c => exact h
  | defence j B =>
    simp only [LegalMove] at h ⊢
    obtain ⟨hf, hj, hd, hdef⟩ := h
    refine ⟨hf, hj, ?_, hdef⟩
    simp only [DefenceRule] at hd ⊢
    rw [defenceCount_eq_zero (any_defends_false_of_isOpen (isOpen_of_lastOpenChallenge hd))]
    exact Player.rank_pos _

-- every play legal under `SR1i` is legal under `SR1c`
theorem legalPlay_classical_of_intuitionistic {p : Play}
    (h : LegalPlay .intuitionistic p) :
    LegalPlay .classical p :=
  fun i hi => legalMove_classical_of_intuitionistic (h i hi)

-- `SR3`
theorem wins_unique {v : Variant} {X : Player} {p : Play}
    (h : Wins v X p) :
    ¬ Wins v X.other p := by
  intro h'
  have e := h.2.1.symm.trans h'.2.1
  cases X <;> simp [Player.other] at e
