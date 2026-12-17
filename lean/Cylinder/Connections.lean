import Cylinder.Segments
import Cylinder.Boundary

namespace Cylinder

open Vertex

variable {m i j a b : Int} {t : Nat} {p q : Port}

def Free (m : Int) := Run m (fun _ => True)

theorem low_bend (hm : 3 ≤ m) (ha : Lane m a) (hb : Lane m b)
    (lo : i < j) (hi : j < i+m) :
    Free m (leftC m i a) (botC m j b) := by
  have pos : 0 < m := by omega
  let z : Cell := ⟨m*i+a,m*j+b⟩
  have iz : Inside m z := ⟨i,j,lane_band ha _,lane_band hb _,lo,hi⟩
  have e := band_sep pos (lane_band ha i) (band0 pos j) lo
  have v := Int.mul_le_mul_of_nonneg_left (show i+1 ≤ j by omega) (show 0 ≤ m by omega)
  unfold Lane at hb
  apply Walk.join (y:=z)
  · exact span_run pos (inside_left hm ha _) iz (Int.le_refl _)
      (by simp only [leftC,z]; omega) (.inl rfl) (fun _ _ _ => True.intro)
  · exact span_run pos iz (inside_bot hm hb _) (by simp only [botC,z]; omega)
      (Int.le_refl _) (.inr rfl) (fun _ _ _ => True.intro)

theorem high_bend (hm : 3 ≤ m) (ha : Lane m a) (hb : Lane m b)
    (lo : j < i) (hi : i < j+m) :
    Free m (topC m i a) (rightC m j b) := by
  have pos : 0 < m := by omega
  let z : Cell := ⟨m*j+b,m*i+a⟩
  have iz : Inside m z := ⟨j,i,lane_band hb _,lane_band ha _,lo,hi⟩
  have e := band_sep pos (lane_band ha i) (band0 pos (j+m)) hi
  have v := Int.mul_le_mul_of_nonneg_left (show i-m+1 ≤ j by omega) (show 0 ≤ m by omega)
  unfold Lane at hb
  apply Walk.join (y:=z)
  · exact span_run pos (inside_top hm ha _) iz (by simp only [topC,z]; omega)
      (Int.le_refl _) (.inr rfl) (fun _ _ _ => True.intro)
  · exact span_run pos iz (inside_right hm hb _) (Int.le_refl _)
      (by simp only [rightC,z]; omega) (.inl rfl) (fun _ _ _ => True.intro)

theorem one_bend (hm : 3 ≤ m) (hp : Fit m p) (hq : Fit m q)
    (e : p.pos ≠ q.pos) (u : p.g ≠ q.g) :
    ∃ k, Free m (entry m p) (liftBy m k (finish m q)) := by
  have rp := hp.range
  have rq := hq.range
  cases h : p.pos <;> cases g : q.pos
  · exact False.elim (e (h.trans g.symm))
  · simp [entry,finish,h,g,lift_right]
    by_cases z : q.g < p.g
    · exact ⟨0,high_bend hm hp.lane hq.lane (by rw [Int.mul_zero]; omega)
        (by rw [Int.mul_zero]; omega)⟩
    · exact ⟨-1,high_bend hm hp.lane hq.lane (by rw [Int.mul_neg,Int.mul_one]; omega)
        (by rw [Int.mul_neg,Int.mul_one]; omega)⟩
  · simp [entry,finish,h,g,lift_bot]
    by_cases z : p.g < q.g
    · exact ⟨0,low_bend hm hp.lane hq.lane (by rw [Int.mul_zero]; omega)
        (by rw [Int.mul_zero]; omega)⟩
    · exact ⟨1,low_bend hm hp.lane hq.lane (by rw [Int.mul_one]; omega)
        (by rw [Int.mul_one]; omega)⟩
  · exact False.elim (e (h.trans g.symm))

def height : Vertex → Nat
  | seam x => x.level
  | grid k _ => k

def Window (t : Nat) (v : Vertex) : Prop := t ≤ height v ∧ height v ≤ t+1

theorem bent_piece (hp : Fit (width t) p) (hq : Fit (width t) q)
    (e : p.pos ≠ q.pos) (u : p.g ≠ q.g) :
    Walk (Piece t) (Window t) (seam (enterMark t p)) (seam (exitMark t q)) := by
  obtain ⟨k,X⟩ := one_bend (wide t) hp hq e u
  have first : Window t (seam (enterMark t p)) := by
    simp only [Window,height,enterMark]; split <;> omega
  have last : Window t (seam (exitMark t q)) := by
    simp only [Window,height,exitMark]; split <;> omega
  have ex := Piece.leave q hq
  rw [← loc_lift (width t) k (finish (width t) q)] at ex
  refine .step first (.enter p hp) (Walk.snoc ?_ ex last)
  exact X.map (fun x => grid t (loc (width t) x)) (fun _ _ => ⟨Nat.le_refl _,Nat.le_succ _⟩)
    (fun x y l r step => .move x y l.1 r.1 step)

theorem bent_edge (hp : Fit (width t) p) (hq : Fit (width t) q)
    (e : p.pos ≠ q.pos) (u : p.g ≠ q.g) :
    Walk Edge (Window t)
      (seam ⟨if p.pos then t else t+1,p⟩) (seam ⟨if q.pos then t+1 else t,q⟩) := by
  cases ht : even t
  · have X := (bent_piece hq hp (Ne.symm e) (Ne.symm u)).reverse (F:=Edge)
      (fun _ _ r => ⟨t,by simp [ht]; exact r⟩)
    cases h : p.pos <;> cases g : q.pos <;> simpa [ht,h,g,enterMark,exitMark] using X
  · have X := (bent_piece hp hq e u).map (F:=Edge) (V:=Window t) id (fun _ w => w)
      (fun _ _ _ _ r => ⟨t,by simp [ht]; exact r⟩)
    cases h : p.pos <;> cases g : q.pos <;> simpa [ht,h,g,enterMark,exitMark] using X

def BandWindow (t : Nat) (x : Vertex) : Prop := t ≤ height x ∧ height x ≤ t+2

def Across (t : Nat) (p q : Port) : Prop :=
  Walk Edge (BandWindow t) (seam ⟨t+1,p⟩) (seam ⟨t+1,q⟩)

theorem across_one (hp : Fit (width t) p) (hq : Fit (width t) q)
    (e : p.pos ≠ q.pos) (u : p.g ≠ q.g) : Across t p q := by
  cases h : p.pos <;> cases g : q.pos
  · exact False.elim (e (h.trans g.symm))
  · have X := bent_edge hp hq e u
    simp [h,g] at X
    exact X.grow (by intro x m; unfold Window at m; unfold BandWindow; omega)
  · have hp' : Fit (width (t+1)) p := by unfold Fit width at *; omega
    have hq' : Fit (width (t+1)) q := by unfold Fit width at *; omega
    have X := bent_edge hp' hq' e u
    simp only [h,g,Bool.false_eq_true,ite_true,ite_false] at X
    exact X.grow (by intro x m; unfold Window at m; unfold BandWindow; omega)
  · exact False.elim (e (h.trans g.symm))

theorem auxiliary_port (t : Nat) (s : Bool) (x y : Int) :
    ∃ r : Port, Fit (width t) r ∧ r.pos = s ∧ x ≠ r.g ∧ y ≠ r.g := by
  have g := wide t
  by_cases a : x ≠ 0 ∧ y ≠ 0
  · exact ⟨⟨s,0,0⟩,by simp [Fit]; omega,rfl,a⟩
  by_cases b : x ≠ 1 ∧ y ≠ 1
  · exact ⟨⟨s,1,0⟩,by simp [Fit]; omega,rfl,b⟩
  exact ⟨⟨s,2,0⟩,by simp [Fit]; omega,rfl,by simp; omega⟩

theorem across_same (hp : Fit (width t) p) (hq : Fit (width t) q)
    (e : p.pos = q.pos) : Across t p q := by
  obtain ⟨r,hr,w,x,y⟩ := auxiliary_port t (!p.pos) p.g q.g
  exact Walk.join (across_one hp hr (by rw [w]; simp) x)
    (across_one hr hq (by rw [w,e]; simp) (Ne.symm y))

theorem across_all (hp : Fit (width t) p) (hq : Fit (width t) q) : Across t p q := by
  by_cases e : p.pos = q.pos
  · exact across_same hp hq e
  obtain ⟨r,hr,w,_,y⟩ := auxiliary_port t p.pos p.g q.g
  exact Walk.join (across_same hp hr w.symm) (across_one hr hq (by rw [w]; exact e) (Ne.symm y))

theorem fits_link {U : Vertex → Prop} (h : Link U t p q) :
    Fit (width t) p ∧ Fit (width t) q := by
  unfold Link at h
  split at h
  · exact ⟨h.1,h.2.1⟩
  · exact ⟨h.2.1,h.1⟩

theorem arm_port {dir : Bool} {f : Nat → Vertex} (A : Arm dir f) :
    ∃ N, ∀ t, N ≤ t → ∃ p, Fit (width t) p ∧ Image f (seam ⟨t+1,p⟩) := by
  cases dir
  · obtain ⟨N,h⟩ := arm_down A
    refine ⟨N,?_⟩
    intro k le
    obtain ⟨_,_,l,r,w⟩ := h k le
    obtain ⟨p,q,m,_,X⟩ := travel_down_mark w l r
    exact ⟨p,(fits_link (shape X).2.2).1,m⟩
  · obtain ⟨N,h⟩ := arm_up A
    refine ⟨N,?_⟩
    intro k le
    obtain ⟨_,_,l,r,w⟩ := h k le
    obtain ⟨p,q,_,m,X⟩ := travel_up w l r
    exact ⟨q,(fits_link (shape X).2.2).2,m⟩

end Cylinder
