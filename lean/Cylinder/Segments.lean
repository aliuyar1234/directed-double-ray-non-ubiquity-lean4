import Cylinder.Turns

namespace Cylinder

open Vertex

def Zone (t : Nat) (U : Cell → Prop) (a : Mark) (x : Vertex) : Prop :=
  x = seam a ∨ ∃ z, x = grid t z ∧ U z

def PathBit (t : Nat) (U : Cell → Prop) (a b : Mark) : Prop :=
  Walk Edge (fun x => Zone t U a x ∨ x = seam b) (seam a) (seam b)

variable {U : Cell → Prop} {t : Nat} {p q : Port} {i a : Int}

theorem piece_walk (hp : Fit (width t) p) (hq : Fit (width t) q)
    (w : Run (width t) U (entry (width t) p) (finish (width t) q)) :
    Walk (Piece t) (fun x => Zone t U (enterMark t p) x ∨ x = seam (exitMark t q))
      (seam (enterMark t p)) (seam (exitMark t q)) := by
  refine .step (.inl (.inl rfl)) (.enter p hp) ?_
  apply Walk.snoc _ (.leave q hq) (.inr rfl)
  exact w.map (fun x => grid t (loc (width t) x))
    (fun _ m => .inl (.inr ⟨_,rfl,m.2⟩)) (fun x y l r e => .move x y l.1 r.1 e)

theorem even_walk (ht : even t = true) (hp : Fit (width t) p) (hq : Fit (width t) q)
    (w : Run (width t) U (entry (width t) p) (finish (width t) q)) :
    PathBit t U (enterMark t p) (exitMark t q) :=
  (piece_walk hp hq w).map id (fun _ h => h)
    (fun _ _ _ _ e => ⟨t,by rw [ite_eq_left ht]; exact e⟩)

theorem odd_walk (ht : even t = false) (hp : Fit (width t) p) (hq : Fit (width t) q)
    (w : Run (width t) U (entry (width t) p) (finish (width t) q)) :
    PathBit t U (exitMark t q) (enterMark t p) := by
  have v := (piece_walk hp hq w).reverse (F:=Edge)
    (fun _ _ e => ⟨t,by simp [ht]; exact e⟩)
  apply v.grow
  intro x h
  rcases h with (h|h)|h
  · exact .inr h
  · exact .inl (.inr h)
  · exact .inl (.inl h)

theorem straight_pos (h : 0 ≤ a ∧ a ≤ i ∧ i < width t) :
    PathBit t (Row (width t) i a) ⟨t,⟨true,i,a⟩⟩ ⟨t+1,⟨true,i,a⟩⟩ := by
  have fit : Fit (width t) ⟨true,i,a⟩ := h
  have w : Run (width t) (Row (width t) i a)
      (entry (width t) ⟨true,i,a⟩) (finish (width t) ⟨true,i,a⟩) := row_run (wide t) fit.lane i
  cases ht : even t
  · simpa [exitMark,enterMark,ht] using odd_walk ht fit fit w
  · simpa [exitMark,enterMark,ht] using even_walk ht fit fit w

theorem straight_neg (h : 0 ≤ a ∧ a ≤ i ∧ i < width t) :
    PathBit t (Col (width t) i a) ⟨t+1,⟨false,i,a⟩⟩ ⟨t,⟨false,i,a⟩⟩ := by
  have fit : Fit (width t) ⟨false,i,a⟩ := h
  have w : Run (width t) (Col (width t) i a)
      (entry (width t) ⟨false,i,a⟩) (finish (width t) ⟨false,i,a⟩) := col_run (wide t) fit.lane i
  cases ht : even t
  · simpa [exitMark,enterMark,ht] using odd_walk ht fit fit w
  · simpa [exitMark,enterMark,ht] using even_walk ht fit fit w

theorem curved (ht : even t = true) (h : 0 ≤ a ∧ a ≤ (t:Int)) :
    PathBit t (Turn (width t) t a)
      ⟨t+1,⟨false,t,a⟩⟩ ⟨t+1,⟨true,t,(t:Int)-a⟩⟩ := by
  have fit : Fit (width t) ⟨false,t,a⟩ := by simp only [Fit,width]; omega
  have out : Fit (width t) ⟨true,t,(t:Int)-a⟩ := by simp only [Fit,width]; omega
  have w := bend_run (m:=width t) (by omega) rfl h
  simpa [exitMark,enterMark,ht] using even_walk ht fit out w

end Cylinder
