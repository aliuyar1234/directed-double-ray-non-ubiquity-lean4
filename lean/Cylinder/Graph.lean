import Cylinder.Local

namespace Cylinder

/-- Seam t precedes strip t. Equal modular positions are the same vertex. -/
structure Mark where
  level : Nat
  port : Port
  deriving DecidableEq, Repr

inductive Vertex where
  | seam (x : Mark)
  | grid (t : Nat) (z : Cell)
  deriving DecidableEq, Repr

open Vertex

def width (t : Nat) : Int := (t : Int) + 3
def even (t : Nat) : Bool := decide (t % 2 = 0)

theorem wide (t : Nat) : 3 ≤ width t := by unfold width; omega
theorem width_pos (t : Nat) : 0 < width t := by have := wide t; omega
theorem alternate (t : Nat) : even (t+1) = !(even t) := by
  apply Bool.eq_iff_iff.mpr
  simp [even]
  omega

def enterMark (t : Nat) (p : Port) : Mark :=
  ⟨if p.pos = even t then t else t+1,p⟩
def exitMark (t : Nat) (p : Port) : Mark :=
  ⟨if p.pos = even t then t+1 else t,p⟩

/-- One step in the increasing-coordinate description of strip t. -/
inductive Piece (t : Nat) : Vertex → Vertex → Prop where
  | enter (p : Port) (fit : Fit (width t) p) :
    Piece t (seam (enterMark t p)) (grid t (loc (width t) (entry (width t) p)))
  | move (p q : Cell) (start : Inside (width t) p) (last : Inside (width t) q)
      (step : p.unit q) :
    Piece t (grid t (loc (width t) p)) (grid t (loc (width t) q))
  | leave (q : Port) (fit : Fit (width t) q) :
    Piece t (grid t (loc (width t) (finish (width t) q))) (seam (exitMark t q))

def Edge (x y : Vertex) : Prop :=
  ∃ t, if even t then Piece t x y else Piece t y x

theorem piece_ne {t : Nat} {x y : Vertex} (h : Piece t x y) : x ≠ y := by
  cases h with
  | enter => simp
  | leave => simp
  | move _ _ _ _ e => exact fun g => step_loc_ne e _ (Vertex.grid.inj g).2

theorem loopless (x : Vertex) : ¬ Edge x x := by
  rintro ⟨t,h⟩
  have g : Piece t x x := by simpa only [ite_self] using h
  exact piece_ne g rfl

theorem fit_entry {m : Int} {p : Port} (hm : 3 ≤ m) (h : Fit m p) : Inside m (entry m p) := by
  unfold entry
  split
  · exact inside_left hm h.lane _
  · exact inside_top hm h.lane _

theorem fit_finish {m : Int} {p : Port} (hm : 3 ≤ m) (h : Fit m p) : Inside m (finish m p) := by
  unfold finish
  split
  · exact inside_right hm h.lane _
  · exact inside_bot hm h.lane _

def SeamOK (x : Mark) : Prop := Fit (width x.level) x.port
def GridOK (t : Nat) (z : Cell) : Prop :=
  0 ≤ z.x ∧ z.x < width t * width t ∧ 0 < z.y ∧ z.y < width t * width t

def Valid : Vertex → Prop
  | seam x => SeamOK x
  | grid t z => GridOK t z

variable {x y : Vertex} {t s : Nat} {a b : Mark} {c d : Cell}

theorem piece_valid (h : Piece t x y) : Valid x ∧ Valid y := by
  cases h with
  | enter p hp =>
    refine ⟨?_,loc_bounds (width_pos _) (fit_entry (wide t) hp)⟩
    simp only [Valid, SeamOK, enterMark, Fit, width] at *
    split <;> omega
  | leave p hp =>
    refine ⟨loc_bounds (width_pos _) (fit_finish (wide t) hp),?_⟩
    simp only [Valid, SeamOK, exitMark, Fit, width] at *
    split <;> omega
  | move _ _ u v _ => exact ⟨loc_bounds (width_pos _) u,loc_bounds (width_pos _) v⟩

theorem edge_valid (h : Edge x y) : Valid x ∧ Valid y := by
  obtain ⟨_,h⟩ := h
  split at h
  · exact piece_valid h
  · exact (piece_valid h).symm

theorem no_seam_edge (h : Edge (seam a) (seam b)) : False := by
  obtain ⟨_,h⟩ := h
  split at h <;> cases h

theorem from_grid (h : Edge (grid t c) y) :
    if even t then Piece t (grid t c) y else Piece t y (grid t c) := by
  obtain ⟨s,h⟩ := h
  have st : s = t := by split at h <;> cases h <;> rfl
  subst s
  exact h

theorem to_grid (h : Edge x (grid t d)) :
    if even t then Piece t x (grid t d) else Piece t (grid t d) x := by
  obtain ⟨s,h⟩ := h
  have st : s = t := by split at h <;> cases h <;> rfl
  subst s
  exact h

theorem grid_same (h : Edge (grid t c) (grid s d)) : t = s := by
  have v := from_grid h
  split at v <;> cases v <;> rfl

def Strip (U : Vertex → Prop) (t : Nat) (c : Cell) : Prop := U (grid t c)
def Marks (U : Vertex → Prop) (x : Mark) : Prop := U (seam x)
def Core (E : Vertex → Vertex → Prop) (t : Nat) (c d : Cell) : Prop := E (grid t c) (grid t d)

def Trip (E : Vertex → Vertex → Prop) (U : Vertex → Prop) (t : Nat) (a b : Mark) : Prop :=
  ∃ c d : Cell, E (seam a) (grid t c) ∧ Walk (Core E t) (Strip U t) c d ∧ E (grid t d) (seam b)

def Jump (U : Vertex → Prop) (a b : Mark) : Prop := ∃ t, Trip Edge U t a b

def Classified (U : Vertex → Prop) (t : Nat) (a b : Mark) : Prop :=
  ∃ p q, a = enterMark t p ∧ b = exitMark t q ∧ Local (width t) (Strip U t) p q

variable {U : Vertex → Prop}

theorem unwrap {p q : Cell} (X : Walk (Core (Piece t) t) (Strip U t) c d)
    (ip : Inside (width t) p) (pc : loc (width t) p = c) (qd : loc (width t) q = d) :
    ∃ k, Run (width t) (Strip U t) p (liftBy (width t) k q) := by
  induction X generalizing p with
  | stop v =>
    obtain ⟨k,eq⟩ := lift_exists (qd.trans pc.symm)
    exact ⟨k, by rw [eq]; exact .stop ⟨ip,by rw [pc]; exact v⟩⟩
  | @step u v w m e X ih =>
    unfold Core at e
    cases e with
    | move y z _ iz step =>
      obtain ⟨k,eq⟩ := lift_exists pc.symm
      obtain ⟨l,L⟩ := ih (lift_inside iz k) (loc_lift _ _ _) qd
      exact ⟨l,.step ⟨ip,by rw [pc]; exact m⟩ (by rw [← eq]; exact lift_step step _ _) L⟩

theorem classify_piece (h : Trip (Piece t) U t a b) : Classified U t a b := by
  obtain ⟨_,_,e,X,f⟩ := h
  cases e with
  | enter p hp =>
    cases f with
    | leave q hq =>
      exact ⟨p,q,rfl,rfl,hp,hq,unwrap X (fit_entry (wide t) hp) rfl rfl⟩

theorem classify (h : Trip Edge U t a b) :
    if even t then Classified U t a b else Classified U t b a := by
  obtain ⟨c,d,e,X,f⟩ := h
  have l := to_grid e
  have r := from_grid f
  split
  next h =>
    simp only [h,ite_true] at l r
    apply classify_piece
    refine ⟨c,d,l,?_,r⟩
    exact X.map id (fun _ z => z) (fun _ _ _ _ g => by
      simpa [h,Core] using from_grid g)
  next h =>
    simp [h] at l r
    apply classify_piece
    refine ⟨d,c,r,?_,l⟩
    exact X.reverse (fun _ _ g => by simpa [h,Core] using from_grid g)

end Cylinder
