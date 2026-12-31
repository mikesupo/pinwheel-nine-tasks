import ClaimA
import NineCover
/- Claude, Return 008, 31 December 2026. S.A.I.L., Michael S. Moniz.
   Every feasible nine-task instance has three complete rounds. Uses Astra's `claimA7` (Pinwheel IV)
   for a pivot with deletion slack at most seven. -/
namespace Three
variable {T : Type} [DecidableEq T] {w s : List T} {f g : T → Int}

theorem feasible_mono (h : Feasible w s g) (le : ∀ i ∈ s, f i ≤ g i) : Feasible w s f := by
  obtain ⟨nd, len, occ⟩ := h
  refine ⟨nd, len, fun i hi => ?_⟩
  obtain ⟨p, q, r, e, a, b⟩ := occ i hi
  have := le i hi
  exact ⟨p, q, r, e, by omega, by omega⟩

theorem spots_increasing (w : List T) (i : T) : (spots w i).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

/-- Gaps below one change nothing. -/
theorem feasible_clamp (h : Feasible w s f) : Feasible w s (fun i => max 1 (f i)) := by
  obtain ⟨nd, len, occ⟩ := h
  refine ⟨nd, len, fun i hi => ?_⟩
  obtain ⟨p, q, r, e, a, b⟩ := occ i hi
  have inc := spots_increasing w i
  rw [e] at inc
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at inc
  have pq : p < q := inc.1 q (Or.inl rfl)
  have qr : q < r := inc.2.1 r rfl
  refine ⟨p, q, r, e, ?_, ?_⟩
  · change (p : Int) + max 1 (f i) ≤ q
    omega
  · change (q : Int) + max 1 (f i) ≤ r
    omega

def look : List T → List Nat → T → Nat
  | a :: t, b :: u, i => if a = i then b else look t u i
  | _, _, _ => 0

theorem map_look : ∀ (t : List T) (u : List Nat), t.Nodup → t.length = u.length →
    t.map (look t u) = u := by
  intro t
  induction t with
  | nil => intro u _ h; cases u with
    | nil => rfl
    | cons => simp at h
  | cons a t ih =>
    intro u nd h
    cases u with
    | nil => simp at h
    | cons b u =>
      rw [List.nodup_cons] at nd
      rw [List.map_cons]
      congr 1
      · simp [look]
      · refine Eq.trans (List.map_congr_left (fun i hi => ?_)) (ih u nd.2 (by simpa using h))
        have : a ≠ i := fun e => nd.1 (e ▸ hi)
        simp [look, this]

/-- A row of columns handed out along the list t. -/
theorem row_look {t : List T} {u : List Nat} (nd : t.Nodup) (lt : t.length = 9) (lu : u.length = 9)
    (nu : u.Nodup) (rg : ∀ x ∈ u, 1 ≤ x ∧ x ≤ 9) :
    Row t (fun i => (look t u i : Int)) := by
  have m := map_look t u nd (by omega)
  refine ⟨?_, fun i hi => ?_⟩
  · unfold Unique
    have : t.map (fun i => (look t u i : Int)) = u.map Int.ofNat := by
      conv => rhs; rw [← m]
      rw [List.map_map]; rfl
    rw [this]
    unfold List.Nodup at nu ⊢
    rw [List.pairwise_map]
    exact nu.imp (fun ne e => ne (Int.ofNat.inj e))
  · have : look t u i ∈ u := by
      have := List.mem_map_of_mem (f := look t u) hi
      rwa [m] at this
    have := rg _ this
    rw [lt]
    dsimp only
    omega

def validPattern (x : List Nat × List Nat × List Nat × List Nat) : Bool :=
  let row (r : List Nat) := decide (r.length = 9 ∧ r.Nodup ∧ ∀ a ∈ r, 1 ≤ a ∧ a ≤ 9)
  row x.2.1 && row x.2.2.1 && row x.2.2.2 &&
  (List.range 9).all (fun k => decide (x.2.1.getD k 0 + x.1.getD k 0 ≤ 9 + x.2.2.1.getD k 0 ∧
    x.2.2.1.getD k 0 + x.1.getD k 0 ≤ 9 + x.2.2.2.getD k 0))

set_option maxRecDepth 100000 in
theorem patterns_valid : Nine.patterns.all validPattern = true := by decide +kernel

omit [DecidableEq T] in
theorem total_nat (g : T → Int) : ∀ l : List T, (∀ i ∈ l, 1 ≤ g i) →
    total (fun i => g i - 9) l = ((l.map (fun i => (g i).toNat)).sum : Int) - 9 * l.length := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro pos
    have := ih (fun i hi => pos i (List.mem_cons_of_mem _ hi))
    have := pos a List.mem_cons_self
    simp only [total, List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- Nine tasks: every feasible word can be replaced by three complete rounds. Any integer gaps. -/
theorem nineTasks (h : Feasible w s f) (len : s.length = 9) :
    ∃ w', Feasible w' s f ∧ ThreeRounds s w' := by
  let g : T → Int := fun i => max 1 (f i)
  have hg : Feasible w s g := feasible_clamp h
  suffices ∃ w', Feasible w' s g ∧ ThreeRounds s w' by
    obtain ⟨w', a, b⟩ := this
    exact ⟨w', feasible_mono a (fun i _ => by simp only [g]; omega), b⟩
  have gpos : ∀ i, 1 ≤ g i := fun i => by simp only [g]; omega
  have nd := hg.1
  have wl : w.length = 27 := by rw [hg.2.1, len]
  -- the three slots of every task
  let P : T → Nat := fun i => (spots w i).getD 0 0
  let Q : T → Nat := fun i => (spots w i).getD 1 0
  let R : T → Nat := fun i => (spots w i).getD 2 0
  have slots : ∀ i ∈ s, spots w i = [P i, Q i, R i] ∧ (P i : Int) + g i ≤ Q i ∧
      (Q i : Int) + g i ≤ R i ∧ R i < 27 := by
    intro i hi
    obtain ⟨p, q, r, e, a, b⟩ := hg.2.2 i hi
    have hr : r < w.length := (mem_spots (w := w) (i := i) (k := r) (by rw [e]; simp)).1
    have eP : P i = p := by simp only [P, e, List.getD_cons_zero]
    have eQ : Q i = q := by simp only [Q, e, List.getD_cons_succ, List.getD_cons_zero]
    have eR : R i = r := by simp only [R, e, List.getD_cons_succ, List.getD_cons_zero]
    rw [eP, eQ, eR]
    exact ⟨e, a, b, by omega⟩
  -- tasks by decreasing gap
  let le : T → T → Bool := fun a b => decide (g b ≤ g a)
  let t := s.mergeSort le
  have tp : t.Perm s := List.mergeSort_perm s le
  have tn : t.Nodup := tp.nodup_iff.mpr nd
  have tl : t.length = 9 := by rw [tp.length_eq, len]
  have sorted : t.Pairwise (fun a b => g b ≤ g a) := by
    have : t.Pairwise (fun a b => le a b = true) := by
      apply List.sorted_mergeSort
      · intro a b c x y
        simp only [le, decide_eq_true_eq] at x y ⊢
        omega
      · intro a b
        simp only [le, Bool.or_eq_true, decide_eq_true_eq]
        omega
    exact this.imp (fun h => by simpa [le] using h)
  let G := t.map (fun i => (g i).toNat)
  have Gl : G.length = 9 := by simp [G, tl]
  have Gd : G.Pairwise (fun a b => b ≤ a) := by
    rw [List.pairwise_map]
    exact sorted.imp (fun h => by omega)
  have Gr : ∀ x ∈ G, 1 ≤ x ∧ x ≤ 13 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have a := slots i (tp.mem_iff.mp hi)
    have := gpos i
    omega
  have at_ : ∀ k (hk : k < t.length), G.getD k 0 = (g t[k]).toNat := by
    intro k hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < G.length)]
    simp [G]
  -- a pivot of smallest gap
  have h8 : 8 < t.length := by omega
  have mem8 : t[8] ∈ s := tp.mem_iff.mp (List.getElem_mem h8)
  by_cases D : - total (fun i => g i - (s.length : Int)) (s.erase t[8]) ≤ 7
  · exact claimA7 hg mem8 D
  have small : ¬ (65 + G.getD 8 0 ≤ G.sum) := by
    have split := total_perm (fun i => g i - 9) (List.perm_cons_erase mem8)
    have whole := total_perm (fun i => g i - 9) tp
    rw [total_nat g t (fun i _ => gpos i), tl] at whole
    rw [len] at D
    simp only [total] at split
    have e : (((t.map (fun i => (g i).toNat)).sum : Nat) : Int) = (G.sum : Int) := rfl
    have a := at_ 8 h8
    have := gpos t[8]
    have nine : ((9 : Nat) : Int) = 9 := rfl
    rw [nine] at D
    omega
  rcases Nine.covered G Gl Gd Gr with ⟨c, hc, below⟩ | ⟨core, hc, cl, below⟩ | bad
  · -- round pattern
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    have valid := List.all_eq_true.mp patterns_valid x hx
    obtain ⟨c, U, V, Z⟩ := x
    simp only [validPattern, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at valid
    obtain ⟨⟨⟨⟨lu, nu, ru⟩, ⟨lv, nv, rv⟩⟩, ⟨lz, nz, rz⟩⟩, gaps⟩ := valid
    refine word_of nd ⟨fun i => (look t U i : Int), fun i => (look t V i : Int),
      fun i => (look t Z i : Int), row_perm tp (row_look tn tl lu nu ru),
      row_perm tp (row_look tn tl lv nv rv), row_perm tp (row_look tn tl lz nz rz), ?_⟩
    intro i hi
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (tp.mem_iff.mpr hi)
    have val : ∀ (W : List Nat), W.length = 9 → look t W t[k] = W.getD k 0 := by
      intro W lW
      have m := map_look t W tn (by omega)
      have := congrArg (fun l => l.getD k 0) m
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk,
        Option.map_some', Option.getD_some] at this
      rw [this, List.getD_eq_getElem?_getD]
    have b := below k (by omega)
    rw [at_ k hk] at b
    have := gaps k (by omega)
    have := gpos t[k]
    dsimp only at b ⊢
    rw [val U lu, val V lv, val Z lz, len]
    omega
  · -- impossible core
    exfalso
    obtain ⟨groups, hg0, rfl⟩ := List.mem_map.mp hc
    have facts : Nine.cores.all (fun c => decide ((∀ x ∈ c, x.2 ∈ [6,7,8,9,10,11,12,13]) ∧
        (Nine.gapsOf c).Pairwise (fun a b => b ≤ a))) = true := by decide +kernel
    obtain ⟨known, desc⟩ : (∀ x ∈ groups, x.2 ∈ [6,7,8,9,10,11,12,13]) ∧
        (Nine.gapsOf groups).Pairwise (fun a b => b ≤ a) := by
      simpa using List.all_eq_true.mp facts groups hg0
    have done := Nine.cores_done groups hg0
    generalize e : Nine.gapsOf groups = core at cl below
    let B := List.zipWith (fun c i => Nine.Use.mk c (P i) (Q i) (R i)) core t
    have Bl : B.length = core.length := by simp only [B, List.length_zipWith]; omega
    have get : ∀ k (hk : k < B.length), B[k] =
        Nine.Use.mk (core[k]'(by omega)) (P (t[k]'(by omega))) (Q (t[k]'(by omega)))
          (R (t[k]'(by omega))) := by
      intro k hk
      simp only [B, List.getElem_zipWith]
    refine Nine.no_placement Nine.table Nine.table_eq Nine.table_sorted groups known desc done B ?_ ?_ ?_
    · rw [e]
      apply List.ext_getElem (by rw [List.length_map, Bl])
      intro k hk _
      rw [List.getElem_map, get]
    · intro x hx
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
      have kt : k < t.length := by omega
      have kc : k < core.length := by omega
      have a := slots t[k] (tp.mem_iff.mp (List.getElem_mem kt))
      have b := below k kc
      rw [at_ k kt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem kc,
        Option.getD_some] at b
      rw [get]
      have := gpos t[k]
      refine ⟨?_, ?_, a.2.2.2⟩ <;> dsimp only <;> omega
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj ij
      have it : i < t.length := by omega
      have jt : j < t.length := by omega
      have ne : t[i] ≠ t[j] := (List.pairwise_iff_getElem.mp tn) i j it jt ij
      have a := (slots t[i] (tp.mem_iff.mp (List.getElem_mem it))).1
      have b := (slots t[j] (tp.mem_iff.mp (List.getElem_mem jt))).1
      rw [get, get]
      refine Nine.mask_apart (fun x hx hy => ne ?_)
      have x1 : x ∈ spots w t[i] := by rw [a]; simpa using hx
      have x2 : x ∈ spots w t[j] := by rw [b]; simpa using hy
      exact Option.some.inj ((mem_spots x1).2.symm.trans (mem_spots x2).2)
  · exact absurd bad small

/-- With Pinwheel IV's `upToEight`, every instance of at most nine tasks. -/
theorem upToNine (h : Feasible w s f) (small : s.length ≤ 9) :
    ∃ w', Feasible w' s f ∧ ThreeRounds s w' := by
  by_cases e : s.length = 9
  · exact nineTasks h e
  obtain ⟨w', a, b⟩ := upToEight (feasible_clamp h) (fun i _ => by omega) (by omega)
  exact ⟨w', feasible_mono a (fun i _ => by omega), b⟩

/-- Ten tasks are now the first place where rounds could fail. -/
theorem necessaryTen (h : Feasible w s f) (no : ¬ ∃ w', Feasible w' s f ∧ ThreeRounds s w') :
    10 ≤ s.length :=
  Classical.byContradiction (fun c => no (upToNine h (by omega)))

#check @nineTasks
#check @upToNine
#print axioms nineTasks
#print axioms upToNine
#print axioms necessaryTen
end Three
