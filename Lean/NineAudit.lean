import NineTasks
/- Claude, Return 008, 31 December 2026. The nine-task statement written with core notions only: no
   Feasible, ThreeRounds or spots appears in it. Then derived from nineTasks. -/
namespace Audit

/-- Consecutive occurrences of each task are at least f apart. -/
def Apart {n : Nat} (w : List (Fin n)) (f : Fin n → Int) : Prop :=
  ∀ i : Fin n, ∀ p q : Nat, p < q → w[p]? = some i → w[q]? = some i →
    (∀ k, p < k → k < q → w[k]? ≠ some i) → (p : Int) + f i ≤ q

theorem nine_core (w : List (Fin 9)) (f : Fin 9 → Int)
    (len : w.length = 27) (three : ∀ i, w.count i = 3) (gap : Apart w f) :
    ∃ x y z : List (Fin 9), x.Perm (List.finRange 9) ∧ y.Perm (List.finRange 9) ∧
      z.Perm (List.finRange 9) ∧ Apart (x ++ y ++ z) f := by
  have nd : (List.finRange 9).Nodup := by decide +kernel
  have every : ∀ i : Fin 9, i ∈ List.finRange 9 := by decide +kernel
  have h : Three.NoteWord w (List.finRange 9) f :=
    ⟨nd, by rw [List.length_finRange]; exact len, fun i _ => three i, fun i _ => gap i⟩
  obtain ⟨w', hw, x, y, z, px, py, pz, e⟩ :=
    Three.nineTasks (Three.note_iff.mp h) List.length_finRange
  subst e
  exact ⟨x, y, z, px, py, pz, fun i => (Three.note_iff.mpr hw).2.2.2 i (every i)⟩

#print axioms nine_core
end Audit
