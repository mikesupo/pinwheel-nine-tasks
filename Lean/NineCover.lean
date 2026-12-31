import NinePatterns
/- Claude, Return 008, 31 December 2026. Every nine gaps, largest first, is below a round pattern,
   or contains an impossible core, or leaves deletion slack at most seven at the smallest gap. -/
namespace Nine

def dominated (core G : List Nat) : Bool :=
  Nat.ble core.length G.length && (List.zipWith Nat.ble core G).all id

def coreGaps : List (List Nat) := cores.map gapsOf

def bounds : List (List Nat) := patterns.map (·.1)

/-- Keep the bounds whose next entry allows v, and drop that entry. -/
def step (v : Nat) : List Nat → Option (List Nat)
  | [] => none
  | x :: r => bif Nat.ble v x then some r else none

/-- A branch that needs no further gaps. -/
def closed (ws : List (List Nat)) (pre : List Nat) (last : Nat) : Bool :=
  coreGaps.any (dominated · pre) || ws.any (fun c => c.all (Nat.ble last))

/-- `pre` is the list of gaps chosen so far, `n` the number still to choose, `last` their limit,
    `ws` the unread tails of the bounds that dominate `pre`. -/
noncomputable def cov (n : Nat) : List (List Nat) → List Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => List (List Nat) → List Nat → Nat → Bool)
    (fun ws pre last => closed ws pre last || Nat.ble (65 + pre.getD 8 0) pre.sum)
    (fun m deeper ws pre last =>
      closed ws pre last || Nat.ble 65 (pre.sum + m) ||
        (List.range' 1 last).all (fun v => deeper (ws.filterMap (step v)) (pre ++ [v]) v)) n

theorem cov_zero (ws : List (List Nat)) (pre : List Nat) (last : Nat) :
    cov 0 ws pre last = (closed ws pre last || Nat.ble (65 + pre.getD 8 0) pre.sum) := rfl

theorem cov_succ (n : Nat) (ws : List (List Nat)) (pre : List Nat) (last : Nat) :
    cov (n+1) ws pre last = (closed ws pre last || Nat.ble 65 (pre.sum + n) ||
      (List.range' 1 last).all (fun v => cov n (ws.filterMap (step v)) (pre ++ [v]) v)) := rfl

/-- The check below one first gap `v`. -/
noncomputable def branch (v : Nat) : Bool := cov 8 (bounds.filterMap (step v)) [v] v

theorem bounds_length : ∀ c ∈ bounds, c.length = 9 := by
  have : bounds.all (fun c => Nat.beq c.length 9) = true := by decide +kernel
  intro c hc
  exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp this c hc)

theorem cov_split (n : Nat) (ws : List (List Nat)) (pre : List Nat) (last : Nat)
    (each : ∀ v ∈ List.range' 1 last, cov n (ws.filterMap (step v)) (pre ++ [v]) v = true) :
    cov (n+1) ws pre last = true := by
  rw [cov_succ, Bool.or_eq_true]
  exact Or.inr (List.all_eq_true.mpr each)

/-- The check below the first two gaps `v` and `u`. -/
noncomputable def twig (v u : Nat) : Bool :=
  cov 7 ((bounds.filterMap (step v)).filterMap (step u)) [v, u] u

set_option maxRecDepth 100000 in
theorem branch01 : branch 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem branch02 : branch 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem branch03 : branch 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem branch04 : branch 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem branch05 : branch 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem branch06 : branch 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem branch07 : branch 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig08_01 : twig 8 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig08_02 : twig 8 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig08_03 : twig 8 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig08_04 : twig 8 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig08_05 : twig 8 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig08_06 : twig 8 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig08_07 : twig 8 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig08_08 : twig 8 8 = true := by decide +kernel

theorem branch08 : branch 8 = true := by
  refine cov_split 7 _ _ _ ?_
  have e : List.range' 1 8 = [1, 2, 3, 4, 5, 6, 7, 8] := by decide +kernel
  rw [e]
  refine List.forall_mem_cons.mpr ⟨twig08_01, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig08_02, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig08_03, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig08_04, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig08_05, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig08_06, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig08_07, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig08_08, ?_⟩
  exact List.forall_mem_nil _

set_option maxRecDepth 100000 in
theorem twig09_01 : twig 9 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig09_02 : twig 9 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig09_03 : twig 9 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig09_04 : twig 9 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig09_05 : twig 9 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig09_06 : twig 9 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig09_07 : twig 9 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig09_08 : twig 9 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig09_09 : twig 9 9 = true := by decide +kernel

theorem branch09 : branch 9 = true := by
  refine cov_split 7 _ _ _ ?_
  have e : List.range' 1 9 = [1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide +kernel
  rw [e]
  refine List.forall_mem_cons.mpr ⟨twig09_01, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig09_02, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig09_03, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig09_04, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig09_05, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig09_06, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig09_07, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig09_08, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig09_09, ?_⟩
  exact List.forall_mem_nil _

set_option maxRecDepth 100000 in
theorem twig10_01 : twig 10 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig10_02 : twig 10 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig10_03 : twig 10 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig10_04 : twig 10 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig10_05 : twig 10 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig10_06 : twig 10 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig10_07 : twig 10 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig10_08 : twig 10 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig10_09 : twig 10 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig10_10 : twig 10 10 = true := by decide +kernel

theorem branch10 : branch 10 = true := by
  refine cov_split 7 _ _ _ ?_
  have e : List.range' 1 10 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := by decide +kernel
  rw [e]
  refine List.forall_mem_cons.mpr ⟨twig10_01, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig10_02, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig10_03, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig10_04, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig10_05, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig10_06, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig10_07, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig10_08, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig10_09, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig10_10, ?_⟩
  exact List.forall_mem_nil _

set_option maxRecDepth 100000 in
theorem twig11_01 : twig 11 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig11_02 : twig 11 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig11_03 : twig 11 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig11_04 : twig 11 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig11_05 : twig 11 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig11_06 : twig 11 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig11_07 : twig 11 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig11_08 : twig 11 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig11_09 : twig 11 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig11_10 : twig 11 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig11_11 : twig 11 11 = true := by decide +kernel

theorem branch11 : branch 11 = true := by
  refine cov_split 7 _ _ _ ?_
  have e : List.range' 1 11 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := by decide +kernel
  rw [e]
  refine List.forall_mem_cons.mpr ⟨twig11_01, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig11_02, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig11_03, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig11_04, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig11_05, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig11_06, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig11_07, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig11_08, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig11_09, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig11_10, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig11_11, ?_⟩
  exact List.forall_mem_nil _

set_option maxRecDepth 100000 in
theorem twig12_01 : twig 12 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig12_02 : twig 12 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig12_03 : twig 12 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig12_04 : twig 12 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig12_05 : twig 12 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig12_06 : twig 12 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig12_07 : twig 12 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig12_08 : twig 12 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig12_09 : twig 12 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig12_10 : twig 12 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig12_11 : twig 12 11 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig12_12 : twig 12 12 = true := by decide +kernel

theorem branch12 : branch 12 = true := by
  refine cov_split 7 _ _ _ ?_
  have e : List.range' 1 12 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] := by decide +kernel
  rw [e]
  refine List.forall_mem_cons.mpr ⟨twig12_01, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig12_02, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig12_03, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig12_04, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig12_05, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig12_06, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig12_07, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig12_08, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig12_09, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig12_10, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig12_11, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig12_12, ?_⟩
  exact List.forall_mem_nil _

set_option maxRecDepth 100000 in
theorem twig13_01 : twig 13 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig13_02 : twig 13 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig13_03 : twig 13 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig13_04 : twig 13 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig13_05 : twig 13 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig13_06 : twig 13 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig13_07 : twig 13 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig13_08 : twig 13 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig13_09 : twig 13 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig13_10 : twig 13 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig13_11 : twig 13 11 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig13_12 : twig 13 12 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem twig13_13 : twig 13 13 = true := by decide +kernel

theorem branch13 : branch 13 = true := by
  refine cov_split 7 _ _ _ ?_
  have e : List.range' 1 13 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] := by decide +kernel
  rw [e]
  refine List.forall_mem_cons.mpr ⟨twig13_01, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig13_02, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig13_03, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig13_04, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig13_05, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig13_06, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig13_07, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig13_08, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig13_09, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig13_10, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig13_11, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig13_12, ?_⟩
  refine List.forall_mem_cons.mpr ⟨twig13_13, ?_⟩
  exact List.forall_mem_nil _

theorem branches : ∀ v ∈ List.range' 1 13, branch v = true := by
  have e : List.range' 1 13 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] := by decide +kernel
  rw [e]
  refine List.forall_mem_cons.mpr ⟨branch01, ?_⟩
  refine List.forall_mem_cons.mpr ⟨branch02, ?_⟩
  refine List.forall_mem_cons.mpr ⟨branch03, ?_⟩
  refine List.forall_mem_cons.mpr ⟨branch04, ?_⟩
  refine List.forall_mem_cons.mpr ⟨branch05, ?_⟩
  refine List.forall_mem_cons.mpr ⟨branch06, ?_⟩
  refine List.forall_mem_cons.mpr ⟨branch07, ?_⟩
  refine List.forall_mem_cons.mpr ⟨branch08, ?_⟩
  refine List.forall_mem_cons.mpr ⟨branch09, ?_⟩
  refine List.forall_mem_cons.mpr ⟨branch10, ?_⟩
  refine List.forall_mem_cons.mpr ⟨branch11, ?_⟩
  refine List.forall_mem_cons.mpr ⟨branch12, ?_⟩
  refine List.forall_mem_cons.mpr ⟨branch13, ?_⟩
  exact List.forall_mem_nil _

theorem cov_true : cov 9 bounds [] 13 = true := by
  rw [cov_succ, Bool.or_eq_true]
  exact Or.inr (List.all_eq_true.mpr branches)

def Below (a b : List Nat) : Prop := ∀ k, k < a.length → a.getD k 0 ≤ b.getD k 0

def Covered (G : List Nat) : Prop :=
  (∃ c ∈ bounds, Below G c) ∨ (∃ core ∈ coreGaps, core.length ≤ G.length ∧ Below core G) ∨
    65 + G.getD 8 0 ≤ G.sum

theorem below_of_dominated {core G : List Nat} (h : dominated core G = true) :
    core.length ≤ G.length ∧ Below core G := by
  unfold dominated at h
  rw [Bool.and_eq_true] at h
  have l := Nat.le_of_ble_eq_true h.1
  refine ⟨l, fun k hk => ?_⟩
  have hg : k < G.length := by omega
  have hz : k < (List.zipWith Nat.ble core G).length := by rw [List.length_zipWith]; omega
  have := List.all_eq_true.mp h.2 _ (List.getElem_mem hz)
  rw [List.getElem_zipWith] at this
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
    List.getElem?_eq_getElem hg]
  exact Nat.le_of_ble_eq_true this

theorem sum_app (a b : List Nat) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons x a ih => rw [List.cons_append, List.sum_cons, List.sum_cons, ih, Nat.add_assoc]

theorem sum_floor : ∀ (l : List Nat) (n : Nat), l.length = n+1 → (∀ x ∈ l, 1 ≤ x) →
    l.getD n 0 + n ≤ l.sum := by
  intro l
  induction l with
  | nil => intro n h; simp at h
  | cons x xs ih =>
    intro n h pos
    cases n with
    | zero =>
      have : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
      subst this; simp
    | succ n =>
      have := ih n (by simpa using h) (fun y hy => pos y (List.mem_cons_of_mem _ hy))
      have := pos x List.mem_cons_self
      rw [List.getD_cons_succ, List.sum_cons]
      omega

theorem cov_sound : ∀ (n : Nat) (ws : List (List Nat)) (pre : List Nat) (last : Nat),
    cov n ws pre last = true → pre.length + n = 9 →
    (∀ c ∈ ws, ∃ front, front ++ c ∈ bounds ∧ front.length = pre.length ∧ Below pre front) →
    ∀ suf : List Nat, suf.length = n → suf.Pairwise (fun a b => b ≤ a) →
      (∀ x ∈ suf, 1 ≤ x ∧ x ≤ last) → Covered (pre ++ suf) := by
  intro n
  induction n with
  | zero =>
    intro ws pre last h len inv suf sl _ _
    have : suf = [] := List.eq_nil_of_length_eq_zero sl
    subst this
    rw [List.append_nil]
    rw [cov_zero, closed, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · obtain ⟨core, hc, d⟩ := List.any_eq_true.mp h
      exact Or.inr (Or.inl ⟨core, hc, below_of_dominated d⟩)
    · obtain ⟨c, hc, _⟩ := List.any_eq_true.mp h
      obtain ⟨front, mem, fl, le⟩ := inv c hc
      have := bounds_length _ mem
      rw [List.length_append] at this
      have : c = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this
      rw [List.append_nil] at mem
      exact Or.inl ⟨front, mem, le⟩
    · exact Or.inr (Or.inr (Nat.le_of_ble_eq_true h))
  | succ n ih =>
    intro ws pre last h len inv suf sl desc range
    rw [cov_succ, closed, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h
    · obtain ⟨core, hc, d⟩ := List.any_eq_true.mp h
      obtain ⟨l, b⟩ := below_of_dominated d
      refine Or.inr (Or.inl ⟨core, hc, by rw [List.length_append]; omega, fun k hk => ?_⟩)
      have : k < pre.length := by omega
      have e : (pre ++ suf).getD k 0 = pre.getD k 0 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left this]
      rw [e]; exact b k hk
    · obtain ⟨c, hc, all⟩ := List.any_eq_true.mp h
      obtain ⟨front, mem, fl, le⟩ := inv c hc
      have cl := bounds_length _ mem
      rw [List.length_append] at cl
      refine Or.inl ⟨front ++ c, mem, fun k hk => ?_⟩
      rw [List.length_append] at hk
      by_cases l : k < pre.length
      · have e1 : (pre ++ suf).getD k 0 = pre.getD k 0 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left l]
        have e2 : (front ++ c).getD k 0 = front.getD k 0 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega)]
        rw [e1, e2]; exact le k l
      · have ks : k - pre.length < suf.length := by omega
        have kc : k - pre.length < c.length := by omega
        have e1 : (pre ++ suf).getD k 0 = suf[k - pre.length] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
            List.getElem?_eq_getElem ks]; rfl
        have e2 : (front ++ c).getD k 0 = c[k - pre.length] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), fl,
            List.getElem?_eq_getElem kc]; rfl
        rw [e1, e2]
        have a := (range _ (List.getElem_mem ks)).2
        have b := Nat.le_of_ble_eq_true (List.all_eq_true.mp all _ (List.getElem_mem kc))
        omega
    · have s := sum_floor suf n sl (fun x hx => (range x hx).1)
      have h' := Nat.le_of_ble_eq_true h
      refine Or.inr (Or.inr ?_)
      have e : (pre ++ suf).getD 8 0 = suf.getD n 0 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega)]
        congr 2; omega
      rw [e, sum_app]
      omega
    · cases suf with
      | nil => simp at sl
      | cons v rest =>
        rw [List.pairwise_cons] at desc
        have rv := range v List.mem_cons_self
        have mem : v ∈ List.range' 1 last := by rw [List.mem_range'_1]; omega
        have next := List.all_eq_true.mp h v mem
        have inv' : ∀ c ∈ ws.filterMap (step v), ∃ front, front ++ c ∈ bounds ∧
            front.length = (pre ++ [v]).length ∧ Below (pre ++ [v]) front := by
          intro c hc
          obtain ⟨c0, h0, st⟩ := List.mem_filterMap.mp hc
          cases c0 with
          | nil => simp [step] at st
          | cons x r =>
            rw [step] at st
            cases b : Nat.ble v x
            · rw [b] at st; simp at st
            · rw [b] at st
              have : r = c := by simpa using st
              subst this
              obtain ⟨front, m, fl, le⟩ := inv _ h0
              refine ⟨front ++ [x], by simpa using m, by simp [fl], fun k hk => ?_⟩
              rw [List.length_append, List.length_singleton] at hk
              by_cases l : k < pre.length
              · have e1 : (pre ++ [v]).getD k 0 = pre.getD k 0 := by
                  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                    List.getElem?_append_left l]
                have e2 : (front ++ [x]).getD k 0 = front.getD k 0 := by
                  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                    List.getElem?_append_left (by omega)]
                rw [e1, e2]; exact le k l
              · have e1 : (pre ++ [v]).getD k 0 = v := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
                  have : k - pre.length = 0 := by omega
                  rw [this]; rfl
                have e2 : (front ++ [x]).getD k 0 = x := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
                  have : k - front.length = 0 := by omega
                  rw [this]; rfl
                rw [e1, e2]; exact Nat.le_of_ble_eq_true b
        have := ih _ _ _ next (by rw [List.length_append, List.length_singleton]; omega) inv' rest
          (by simpa using sl) desc.2
          (fun x hx => ⟨(range x (List.mem_cons_of_mem _ hx)).1, desc.1 x hx⟩)
        simpa using this

theorem covered (G : List Nat) (len : G.length = 9) (desc : G.Pairwise (fun a b => b ≤ a))
    (range : ∀ x ∈ G, 1 ≤ x ∧ x ≤ 13) : Covered G := by
  have := cov_sound 9 bounds [] 13 cov_true rfl
    (fun c hc => ⟨[], by simpa using hc, rfl, fun k hk => by simp at hk⟩) G len desc range
  simpa using this

#print axioms covered
end Nine
