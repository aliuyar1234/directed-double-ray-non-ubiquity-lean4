import Cylinder.Crossing

namespace Cylinder

/-- A positive (true) or negative (false) port on a seam. -/
structure Port where
  pos : Bool
  g : Int
  a : Int
  deriving DecidableEq, Repr

def Fit (m : Int) (p : Port) : Prop := 0 ≤ p.a ∧ p.a ≤ p.g ∧ p.g < m

theorem Fit.lane {m : Int} {p : Port} (hp : Fit m p) : Lane m p.a := by
  unfold Fit at hp; unfold Lane; omega

theorem Fit.range {m : Int} {p : Port} (hp : Fit m p) : 0 ≤ p.g ∧ p.g < m := by
  unfold Fit at hp; omega

def entry (m : Int) (p : Port) : Cell :=
  if p.pos then leftC m p.g p.a else topC m p.g p.a

def finish (m : Int) (p : Port) : Cell :=
  if p.pos then rightC m p.g p.a else botC m p.g p.a

def Local (m : Int) (U : Cell → Prop) (p q : Port) : Prop :=
  Fit m p ∧ Fit m q ∧ ∃ k, Run m U (entry m p) (liftBy m k (finish m q))

/-- A forward excursion may not pass the group g in the cyclic order. -/
def Advance (g a b : Int) : Prop :=
  (a < g → a < b ∧ b ≤ g) ∧ (g < a → a < b ∨ b ≤ g)

def Separate {α : Type} (U V : α → Prop) : Prop := ∀ x, U x → V x → False

def Guard (m : Int) (V : Cell → Prop) (g : Int) : Prop :=
  0 ≤ g ∧ g < m ∧ ∃ a b, Lane m a ∧ Lane m b ∧
    ∀ z : Int, Run m V (topC m (g+m*z) a) (botC m (g+m*z) b)

variable {m i j k l g a b : Int} {p q r s : Port} {U V : Cell → Prop}

theorem canon (hm : 0 < m) (hj : 0 ≤ j ∧ j < m) (hk : 0 ≤ k ∧ k < m)
    (e : j = k+m*l) : j = k := by
  rcases Int.lt_trichotomy l 0 with lt|eq|gt
  · have := Int.mul_le_mul_of_nonneg_left (show l ≤ -1 by omega) (show 0 ≤ m by omega)
    rw [Int.mul_neg, Int.mul_one] at this
    omega
  · rw [eq, Int.mul_zero] at e
    omega
  · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ l by omega) (show 0 ≤ m by omega)
    rw [Int.mul_one] at this
    omega

theorem advance_of_lift (hm : 0 < m) (hg : 0 ≤ g ∧ g < m) (hi : 0 ≤ i ∧ i < m)
    (hj : 0 ≤ j ∧ j < m) (lt : i < j+m*k)
    (bar : ∀ z : Int, ¬ (i < g+m*z ∧ g+m*z < j+m*k)) :
    Advance g i j := by
  constructor
  · intro a
    have e := bar 0
    rw [Int.mul_zero] at e
    have := canon (j:=j+m*k) (k:=j) (l:=k) hm (by omega) hj rfl
    omega
  · intro a
    have e := bar 1
    rw [Int.mul_one] at e
    by_cases h : j+m*k < m
    · have := canon (j:=j+m*k) (k:=j) (l:=k) hm (by omega) hj rfl
      omega
    · have := canon (j:=j+m*k-m) (k:=j) (l:=k-1) hm (by omega) hj
        (by rw [Int.mul_sub, Int.mul_one]; omega)
      omega

theorem pos_run (h : Local m U p q) (e : p.pos = true) (f : q.pos = true) :
    ∃ k, Run m U (leftC m p.g p.a) (rightC m (q.g+m*k) q.a) := by
  obtain ⟨_,_,k,h⟩ := h
  exact ⟨k,by simpa only [entry, finish, e, f, ite_true, lift_right] using h⟩

theorem neg_run (h : Local m V r s) (e : r.pos = false) (f : s.pos = false)
    (z : Int) :
    ∃ k, Run m V (topC m (r.g+m*k) r.a) (botC m (s.g+m*z) s.a) := by
  obtain ⟨_,_,k,h⟩ := h
  simp only [entry, finish, e, f, Bool.false_eq_true, ite_false, lift_bot] at h
  have v := lift_run h (z-k)
  rw [lift_top,lift_bot,show s.g+m*k+m*(z-k)=s.g+m*z by grind] at v
  exact ⟨_,v⟩

theorem guard_of_pair (hm : 0 < m) (sep : Separate U V)
    (A : Local m U p q) (e : p.pos = true) (f : q.pos = true)
    (B : Local m V r s) (u : r.pos = false) (v : s.pos = false) :
    r.g = s.g ∧ Guard m V s.g := by
  obtain ⟨z,lz,rz⟩ : ∃ z : Int, p.g < s.g+m*z ∧ s.g+m*z ≤ p.g+m := by
    have := A.1.range
    have := B.2.1.range
    by_cases h : p.g < s.g
    · exact ⟨0, by rw [Int.mul_zero]; omega⟩
    · exact ⟨1, by rw [Int.mul_one]; omega⟩
  obtain ⟨k,X⟩ := pos_run A e f
  obtain ⟨l,Y⟩ := neg_run B u v z
  have eq := (passage hm A.1.lane A.2.1.lane B.1.lane B.2.1.lane X Y sep lz rz).2.1
  have same := canon (l:=z-l) hm B.1.range B.2.1.range
    (by rw [Int.mul_sub]; omega)
  refine ⟨same,B.2.1.range.1,B.2.1.range.2,r.a,s.a,B.1.lane,B.2.1.lane,?_⟩
  intro t
  rw [eq] at Y
  have w := lift_run Y (t-z)
  rw [lift_top,lift_bot,show s.g+m*z+m*(t-z)=s.g+m*t by grind] at w
  exact w

theorem forced (hm : 0 < m) (sep : Separate U V) (G : Guard m V g)
    (A : Local m U p q) (e : p.pos = true) (f : q.pos = true) :
    p.g = g ∧ q.g = g := by
  obtain ⟨gl,gh,c,d,hc,hd,F⟩ := G
  obtain ⟨k,X⟩ := pos_run A e f
  obtain ⟨z,lz,rz⟩ : ∃ z : Int, p.g < g+m*z ∧ g+m*z ≤ p.g+m := by
    have := A.1.range
    by_cases h : p.g < g
    · exact ⟨0, by rw [Int.mul_zero]; omega⟩
    · exact ⟨1, by rw [Int.mul_one]; omega⟩
  obtain ⟨aa,_,bb⟩ := passage hm A.1.lane A.2.1.lane hc hd X (F z) sep lz rz
  have pg := canon (l:=z-1) hm A.1.range ⟨gl,gh⟩ (by rw [Int.mul_sub,Int.mul_one]; omega)
  have pq := canon hm A.1.range A.2.1.range aa
  exact ⟨pg,pq.symm.trans pg⟩

theorem excursion (hm : 0 < m) (sep : Separate U V) (G : Guard m V g)
    (A : Local m U p q) (e : p.pos ≠ q.pos) : Advance g p.g q.g := by
  obtain ⟨gl,gh,c,d,hc,hd,F⟩ := G
  obtain ⟨hp,hq,k,X⟩ := A
  cases ep : p.pos <;> cases eq : q.pos
  · exact False.elim (e (ep.trans eq.symm))
  · simp only [entry, finish, ep, eq, Bool.false_eq_true, ite_false, ite_true, lift_right] at X
    have h := fun z => cap_high hm hp.lane hq.lane hc hd X (F z) sep
    apply advance_of_lift (k:=k+1) hm ⟨gl,gh⟩ hp.range hq.range
    · rw [Int.mul_add,Int.mul_one]
      have := (h 0).1
      omega
    · intro z
      rw [Int.mul_add,Int.mul_one]
      have := (h z).2
      omega
  · simp only [entry, finish, ep, eq, Bool.false_eq_true, ite_false, ite_true, lift_bot] at X
    have h := fun z => cap_low hm hp.lane hq.lane hc hd X (F z) sep
    exact advance_of_lift hm ⟨gl,gh⟩ hp.range hq.range (h 0).1 (fun z => (h z).2)
  · exact False.elim (e (ep.trans eq.symm))

end Cylinder
