/- Claude, Return 008, 31 December 2026. Search for disjoint spaced triples in 27 slots, and why a
   finished search proves that none exists. Slots are numbered from 0. -/
namespace Nine

/-- The three slots of one task as a bit mask. -/
def mask (p q r : Nat) : Nat := Nat.lor (Nat.lor (2^p) (2^q)) (2^r)

/-- All (first slot, mask) of one task with gap g among 27 slots. -/
def triples (g : Nat) : List (Nat × Nat) :=
  (List.range 27).flatMap fun p => (List.range 27).flatMap fun q => (List.range 27).filterMap fun r =>
    if p + g ≤ q ∧ q + g ≤ r then some (p, mask p q r) else none

theorem mem_triples {g p q r : Nat} (a : p + g ≤ q) (b : q + g ≤ r) (c : r < 27) :
    (p, mask p q r) ∈ triples g := by
  unfold triples
  refine List.mem_flatMap.mpr ⟨p, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨q, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_filterMap.mpr ⟨r, List.mem_range.mpr c, ?_⟩
  rw [if_pos ⟨a, b⟩]

/-- Choose `k` more candidates, later in the list each time and disjoint from the slots already
    `used`, then hand the used slots to `next`. True when every such choice makes `next` true.
    Written with recursors so that the kernel evaluates it directly. -/
noncomputable def choose (next : Nat → Bool) (k : Nat) : List (Nat × Nat) → Nat → Bool :=
  Nat.rec (motive := fun _ => List (Nat × Nat) → Nat → Bool) (fun _ used => next used)
    (fun _ deeper cs =>
      List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
        (fun c rest later used =>
          (bif Nat.beq (Nat.land used c.2) 0 then deeper rest (Nat.lor used c.2) else true)
            && later used) cs) k

/-- Groups of tasks of equal gap: how many, and the candidates. True when they cannot be placed. -/
noncomputable def search (groups : List (Nat × List (Nat × Nat))) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => false)
    (fun group _ next used => choose next group.1 group.2 used) groups

theorem search_cons (k : Nat) (cs : List (Nat × Nat)) (rest : List (Nat × List (Nat × Nat)))
    (used : Nat) : search ((k, cs) :: rest) used = choose (search rest) k cs used := rfl

theorem choose_zero (next : Nat → Bool) (cs : List (Nat × Nat)) (used : Nat) :
    choose next 0 cs used = next used := rfl

theorem choose_nil (next : Nat → Bool) (k used : Nat) : choose next (k+1) [] used = true := rfl

theorem choose_cons (next : Nat → Bool) (k : Nat) (c : Nat × Nat) (rest : List (Nat × Nat))
    (used : Nat) : choose next (k+1) (c :: rest) used =
      ((bif Nat.beq (Nat.land used c.2) 0 then choose next k rest (Nat.lor used c.2) else true)
        && choose next (k+1) rest used) := rfl

/-- The branches whose first choice is among the first `n` candidates. -/
noncomputable def front (next : Nat → Bool) (k used : Nat) (n : Nat) : List (Nat × Nat) → Bool :=
  Nat.rec (motive := fun _ => List (Nat × Nat) → Bool) (fun _ => true)
    (fun _ deeper cs =>
      List.rec (motive := fun _ => Bool) true
        (fun c rest _ =>
          (bif Nat.beq (Nat.land used c.2) 0 then choose next k rest (Nat.lor used c.2) else true)
            && deeper rest) cs) n

theorem choose_front (next : Nat → Bool) (k used : Nat) : ∀ (n : Nat) (cs : List (Nat × Nat)),
    choose next (k+1) cs used = (front next k used n cs && choose next (k+1) (cs.drop n) used) := by
  intro n
  induction n with
  | zero => intro cs; rfl
  | succ n ih =>
    intro cs
    cases cs with
    | nil => rfl
    | cons c rest =>
      rw [choose_cons, ih rest, ← Bool.and_assoc]; rfl

/-- The first choice may be checked in pieces of `size` candidates. -/
theorem choose_pieces (next : Nat → Bool) (k used size : Nat) : ∀ (n : Nat) (cs : List (Nat × Nat)),
    cs.length ≤ n * size → (∀ j < n, front next k used size (cs.drop (j * size)) = true) →
    choose next (k+1) cs used = true := by
  intro n
  induction n with
  | zero =>
    intro cs len _
    have : cs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; rfl
  | succ n ih =>
    intro cs len done
    rw [choose_front next k used size cs, Bool.and_eq_true]
    refine ⟨by simpa using done 0 (by omega), ih _ ?_ (fun j hj => ?_)⟩
    · rw [List.length_drop, Nat.succ_mul] at *; omega
    · rw [List.drop_drop]
      have := done (j+1) (by omega)
      rwa [Nat.succ_mul, Nat.add_comm] at this

structure Use where
  g : Nat
  p : Nat
  q : Nat
  r : Nat

def Use.m (x : Use) : Nat := mask x.p x.q x.r
def Spaced (x : Use) : Prop := x.p + x.g ≤ x.q ∧ x.q + x.g ≤ x.r ∧ x.r < 27
def Apart (x y : Use) : Prop := Nat.land x.m y.m = 0

theorem land_lor {a b c : Nat} (h : Nat.land a c = 0) (k : Nat.land b c = 0) :
    Nat.land (Nat.lor a b) c = 0 := by
  change a &&& c = 0 at h
  change b &&& c = 0 at k
  change (a ||| b) &&& c = 0
  apply Nat.eq_of_testBit_eq
  intro i
  have x := congrArg (fun n => n.testBit i) h
  have y := congrArg (fun n => n.testBit i) k
  simp only [Nat.testBit_and, Nat.zero_testBit] at x y
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit]
  revert x y
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> simp

theorem mask_apart {p q r a b c : Nat}
    (h : ∀ x, (x = p ∨ x = q ∨ x = r) → (x = a ∨ x = b ∨ x = c) → False) :
    Nat.land (mask p q r) (mask a b c) = 0 := by
  change (2^p ||| 2^q ||| 2^r) &&& (2^a ||| 2^b ||| 2^c) = 0
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit, Nat.testBit_and, Bool.and_eq_false_iff]
  by_cases l : i = p ∨ i = q ∨ i = r
  · right
    have n : ¬ (i = a ∨ i = b ∨ i = c) := h i l
    have na : a ≠ i := fun e => n (Or.inl e.symm)
    have nb : b ≠ i := fun e => n (Or.inr (Or.inl e.symm))
    have nc : c ≠ i := fun e => n (Or.inr (Or.inr e.symm))
    simp [Nat.testBit_or, Nat.testBit_two_pow, na, nb, nc]
  · left
    have np : p ≠ i := fun e => l (Or.inl e.symm)
    have nq : q ≠ i := fun e => l (Or.inr (Or.inl e.symm))
    have nr : r ≠ i := fun e => l (Or.inr (Or.inr e.symm))
    simp [Nat.testBit_or, Nat.testBit_two_pow, np, nq, nr]

theorem first_bit (x : Use) : x.m.testBit x.p = true := by
  change (2^x.p ||| 2^x.q ||| 2^x.r).testBit x.p = true
  simp [Nat.testBit_or, Nat.testBit_two_pow]

theorem apart_first {x y : Use} (h : Apart x y) : x.p ≠ y.p := by
  intro e
  have a := first_bit x
  have b := first_bit y
  rw [← e] at b
  change x.m &&& y.m = 0 at h
  have := congrArg (fun n => n.testBit x.p) h
  simp only [Nat.testBit_and, a, b, Nat.zero_testBit] at this
  exact Bool.noConfusion this

def after (used : Nat) (picked : List (Nat × Nat)) : Nat :=
  picked.foldl (fun u c => Nat.lor u c.2) used

theorem choose_false (next : Nat → Bool) : ∀ (cs : List (Nat × Nat)) (picked : List (Nat × Nat))
    (used : Nat), picked.Sublist cs → (∀ c ∈ picked, Nat.land used c.2 = 0) →
    picked.Pairwise (fun a b => Nat.land a.2 b.2 = 0) → next (after used picked) = false →
    choose next picked.length cs used = false := by
  intro cs
  induction cs with
  | nil =>
    intro picked used sub _ _ done
    have : picked = [] := List.sublist_nil.mp sub
    subst this; exact done
  | cons c rest ih =>
    intro picked used sub free apart done
    cases picked with
    | nil => exact done
    | cons d more =>
      rw [List.length_cons, choose_cons]
      cases sub with
      | cons _ sub =>
        have := ih (d :: more) used sub free apart done
        rw [List.length_cons] at this
        rw [this, Bool.and_false]
      | cons₂ _ sub =>
        rw [List.pairwise_cons] at apart
        have here : Nat.beq (Nat.land used c.2) 0 = true := by
          rw [free c List.mem_cons_self]; rfl
        have := ih more (Nat.lor used c.2) sub
          (fun x hx => land_lor (free x (List.mem_cons_of_mem _ hx)) (apart.1 x hx))
          apart.2 done
        rw [here, cond_true, this, Bool.false_and]

/-- A list whose first slots never decrease contains every strictly increasing choice from it. -/
theorem sublist_of_increasing : ∀ (cs picked : List (Nat × Nat)),
    cs.Pairwise (fun a b => a.1 ≤ b.1) → picked.Pairwise (fun a b => a.1 < b.1) →
    (∀ c ∈ picked, c ∈ cs) → picked.Sublist cs := by
  intro cs
  induction cs with
  | nil =>
    intro picked _ _ mem
    cases picked with
    | nil => exact List.Sublist.slnil
    | cons d _ => exact absurd (mem d List.mem_cons_self) List.not_mem_nil
  | cons c rest ih =>
    intro picked sorted inc mem
    rw [List.pairwise_cons] at sorted
    cases picked with
    | nil => exact List.nil_sublist _
    | cons d more =>
      have inc' := List.pairwise_cons.mp inc
      by_cases e : d = c
      · subst e
        refine List.Sublist.cons₂ _ (ih more sorted.2 inc'.2 (fun x hx => ?_))
        rcases List.mem_cons.mp (mem x (List.mem_cons_of_mem _ hx)) with h | h
        · have := inc'.1 x hx; rw [h] at this; omega
        · exact h
      · have dr : d ∈ rest := by
          rcases List.mem_cons.mp (mem d List.mem_cons_self) with h | h
          · exact absurd h e
          · exact h
        refine List.Sublist.cons _ (ih (d :: more) sorted.2 inc (fun x hx => ?_))
        rcases List.mem_cons.mp (mem x hx) with h | h
        · rcases List.mem_cons.mp hx with k | k
          · exact absurd (k.symm.trans h) e
          · have a := inc'.1 x k
            have b := sorted.1 d dr
            rw [h] at a
            omega
        · exact h

variable (T : Nat → List (Nat × Nat)) (hT : ∀ g, T g = triples g)
  (hS : ∀ g ∈ [6,7,8,9,10,11,12,13], (T g).Pairwise (fun a b => a.1 ≤ b.1))

/-- The gaps of the groups (count, gap), one per task. -/
def gapsOf (groups : List (Nat × Nat)) : List Nat := groups.flatMap (fun x => List.replicate x.1 x.2)

def tasksOf (groups : List (Nat × Nat)) : List (Nat × List (Nat × Nat)) :=
  groups.map (fun x => (x.1, T x.2))

include hT hS

theorem search_false : ∀ (groups : List (Nat × Nat)) (B : List Use) (used : Nat),
    (∀ x ∈ groups, x.2 ∈ [6,7,8,9,10,11,12,13]) → B.map Use.g = gapsOf groups →
    (∀ x ∈ B, Spaced x) → B.Pairwise Apart → B.Pairwise (fun x y => x.g = y.g → x.p < y.p) →
    (∀ x ∈ B, Nat.land used x.m = 0) → search (tasksOf T groups) used = false := by
  intro groups
  induction groups with
  | nil => intros; rfl
  | cons h rest ih =>
    obtain ⟨k, g⟩ := h
    intro B used known gaps sp ap ord free
    have gk : g ∈ [6,7,8,9,10,11,12,13] := known (k, g) List.mem_cons_self
    have gs : gapsOf ((k, g) :: rest) = List.replicate k g ++ gapsOf rest := rfl
    rw [gs] at gaps
    have g1 : (B.take k).map Use.g = List.replicate k g := by
      rw [List.map_take, gaps, List.take_left' List.length_replicate]
    have g2 : (B.drop k).map Use.g = gapsOf rest := by
      rw [List.map_drop, gaps, List.drop_left' List.length_replicate]
    have all : ∀ x ∈ B.take k, x.g = g := fun x hx =>
      List.eq_of_mem_replicate (g1 ▸ List.mem_map_of_mem hx)
    have split := (List.take_append_drop k B).symm
    rw [split] at ap ord
    obtain ⟨ap1, ap2, cross⟩ := List.pairwise_append.mp ap
    obtain ⟨ord1, ord2, _⟩ := List.pairwise_append.mp ord
    let picked := (B.take k).map (fun x => (x.p, x.m))
    have len : picked.length = k := by
      have := congrArg List.length g1
      simpa [picked] using this
    have sub : picked.Sublist (T g) := by
      apply sublist_of_increasing _ _ (hS g gk)
      · rw [List.pairwise_map]
        exact ord1.imp_of_mem (fun hx hy h => h ((all _ hx).trans (all _ hy).symm))
      · intro c hc
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
        obtain ⟨a, b, c⟩ := sp x (List.mem_of_mem_take hx)
        rw [all x hx] at a b
        rw [hT]; exact mem_triples a b c
    change choose (search (tasksOf T rest)) k (T g) used = false
    rw [← len]
    refine choose_false _ _ _ _ sub ?_ ?_ ?_
    · intro c hc
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
      exact free x (List.mem_of_mem_take hx)
    · rw [List.pairwise_map]; exact ap1
    · have fold : ∀ (l : List (Nat × Nat)) (u v : Nat), Nat.land u v = 0 →
          (∀ c ∈ l, Nat.land c.2 v = 0) → Nat.land (after u l) v = 0 := by
        intro l
        induction l with
        | nil => intro u v h _; exact h
        | cons c l ih =>
          intro u v h each
          exact ih _ v (land_lor h (each c List.mem_cons_self))
            (fun d hd => each d (List.mem_cons_of_mem _ hd))
      refine ih (B.drop k) _ (fun x hx => known x (List.mem_cons_of_mem _ hx)) g2
        (fun x hx => sp x (List.mem_of_mem_drop hx)) ap2 ord2 (fun x hx => ?_)
      refine fold picked used x.m (free x (List.mem_of_mem_drop hx)) (fun c hc => ?_)
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hc
      exact cross y hy x hx

/-- A finished search for groups of gaps, largest first, excludes every placement, in any order. -/
theorem no_placement (groups : List (Nat × Nat))
    (known : ∀ x ∈ groups, x.2 ∈ [6,7,8,9,10,11,12,13])
    (desc : (gapsOf groups).Pairwise (fun a b => b ≤ a))
    (done : search (tasksOf T groups) 0 = true)
    (B : List Use) (gaps : B.map Use.g = gapsOf groups) (sp : ∀ x ∈ B, Spaced x)
    (ap : B.Pairwise Apart) : False := by
  let le : Use → Use → Bool := fun x y => decide (y.g < x.g ∨ (x.g = y.g ∧ x.p ≤ y.p))
  have perm := List.mergeSort_perm B le
  have sorted : (B.mergeSort le).Pairwise (fun x y => le x y = true) := by
    apply List.sorted_mergeSort
    · intro a b c ab bc
      simp only [le, decide_eq_true_eq] at ab bc ⊢
      omega
    · intro a b
      simp only [le, Bool.or_eq_true, decide_eq_true_eq]
      omega
  have ap' : (B.mergeSort le).Pairwise Apart := by
    refine (perm.pairwise_iff ?_).mpr ap
    intro x y h
    change x.m &&& y.m = 0 at h
    change y.m &&& x.m = 0
    rw [Nat.and_comm]; exact h
  have gs : (B.mergeSort le).map Use.g = gapsOf groups := by
    refine List.Perm.eq_of_sorted (le := fun a b => b ≤ a) ?_ ?_ desc (gaps ▸ perm.map Use.g)
    · intro a b _ _ x y; omega
    · rw [List.pairwise_map]
      refine sorted.imp ?_
      intro x y h
      simp only [le, decide_eq_true_eq] at h
      omega
  have ord : (B.mergeSort le).Pairwise (fun x y => x.g = y.g → x.p < y.p) := by
    refine (sorted.and ap').imp ?_
    intro x y ⟨h, a⟩ e
    simp only [le, decide_eq_true_eq] at h
    have := apart_first a
    omega
  have := search_false T hT hS groups (B.mergeSort le) 0 known gs
    (fun x hx => sp x (perm.mem_iff.mp hx)) ap' ord (fun x _ => Nat.zero_and x.m)
  rw [done] at this
  exact Bool.noConfusion this

/-- Linear test that first slots never decrease. -/
def rising : List (Nat × Nat) → Bool
  | a :: b :: l => Nat.ble a.1 b.1 && rising (b :: l)
  | _ => true

omit hT hS in
theorem pairwise_of_rising : ∀ l : List (Nat × Nat), rising l = true →
    l.Pairwise (fun a b => a.1 ≤ b.1) := by
  intro l
  induction l with
  | nil => intro _; exact List.Pairwise.nil
  | cons a l ih =>
    intro h
    cases l with
    | nil => exact List.pairwise_singleton _ _
    | cons b l =>
      rw [rising, Bool.and_eq_true] at h
      have p := ih h.2
      have ab := Nat.le_of_ble_eq_true h.1
      refine List.pairwise_cons.mpr ⟨fun x hx => ?_, p⟩
      rcases List.mem_cons.mp hx with e | e
      · subst e; exact ab
      · exact Nat.le_trans ab ((List.pairwise_cons.mp p).1 x e)

#print axioms no_placement
end Nine
