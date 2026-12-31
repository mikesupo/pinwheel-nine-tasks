import NineAudit
import Example9
/- Pinwheel V, Section 3. Letters A, B, C, D, E, F, G, H, R have codes 1 to 9. -/
namespace Three.ExampleV
set_option maxRecDepth 20000

def f (i : Nat) : Int := ([10,10,6,6,8,8,8,8,3] : List Int).getD (i-1) 0
def input : List Nat := [1,2,3,4,5,6,7,8,3, 4,1,2,5,6,7,8,9,3, 4,9,1,2,5,6,7,8,9]
def a : List Nat := [1,2,6,3,4,5,7,8,9]
def b : List Nat := [3,4,6,2,1,7,5,8,9]
def c : List Nat := [3,4,6,9,7,2,8,5,1]
def slack (p : Nat) : Int := total (fun i => 9 - f i) (tasks9.erase p)

theorem exampleV :
    Feasible input tasks9 f ∧
    (∀ p ∈ tasks9, 8 ≤ slack p) ∧ slack 9 = 8 ∧
    ¬ Window input tasks9 7 ∧
    Feasible (a ++ b ++ c) tasks9 f ∧ ThreeRounds tasks9 (a ++ b ++ c) := by
  refine ⟨of_feasibleB (by decide +kernel), ?_, by decide +kernel, ?_,
          of_feasibleB (by decide +kernel), a,b,c,by decide +kernel,by decide +kernel,
          by decide +kernel,rfl⟩
  · have checked : tasks9.all (fun p => decide (8 ≤ slack p)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp checked p hp)
  · intro h
    exact absurd h.1 (by decide +kernel)

#print axioms exampleV
end Three.ExampleV
