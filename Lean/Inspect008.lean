import NineAudit
/- S.A.I.L. | Astra | 008. Check the types directly in a new module. -/
open Three
example {T : Type} [DecidableEq T] {w s : List T} {f : T → Int}
    (h : Feasible w s f) (len : s.length = 9) :
    ∃ a b c : List T, a.Perm s ∧ b.Perm s ∧ c.Perm s ∧ Feasible (a ++ b ++ c) s f := by
  obtain ⟨v,hv,a,b,c,ha,hb,hc,eq⟩ := nineTasks h len
  exact ⟨a,b,c,ha,hb,hc,eq ▸ hv⟩
example {T : Type} [DecidableEq T] {w s : List T} {f : T → Int}
    (h : Feasible w s f) (len : s.length ≤ 9) :
    ∃ v, Feasible v s f ∧ ThreeRounds s v := upToNine h len
example {T : Type} [DecidableEq T] {w s : List T} {f : T → Int}
    (h : Feasible w s f) (no : ¬ ∃ v, Feasible v s f ∧ ThreeRounds s v) :
    10 ≤ s.length := necessaryTen h no
#check @Three.nineTasks
#check @Three.upToNine
#check @Three.necessaryTen
#check @Audit.nine_core
#print axioms Three.nineTasks
#print axioms Three.upToNine
#print axioms Three.necessaryTen
#print axioms Audit.nine_core
#print axioms Nine.covered
#print axioms Nine.no_placement
#print axioms Three.claimA7
