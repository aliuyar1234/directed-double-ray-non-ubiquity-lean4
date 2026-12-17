import Cylinder.Rails

namespace Cylinder

/-- The three bends join column a of group i to row i-a of the same
    group. In the lift, the intermediate row group is -1 and the
    intermediate column group is i+1. Here m = i+3. -/
def Bend (m i a : Int) (p : Cell) : Prop :=
  (p.x ≤ -m+(i-a) ∧ p.y = m*i+a) ∨
  (p.x = -m+(i-a) ∧ m*i+a ≤ p.y ∧ p.y ≤ m*(i+1)+a) ∨
  (-m+(i-a) ≤ p.x ∧ p.x ≤ m*i+(i-a) ∧ p.y = m*(i+1)+a) ∨
  (p.x = m*i+(i-a) ∧ m*(i+1)+a ≤ p.y ∧ p.y < m*(i+m))

def Turn (m i a : Int) (z : Cell) : Prop :=
  ∃ p, Bend m i a p ∧ loc m p = z

variable {m i a b : Int} {p q z : Cell}

theorem bend_run (hi : 0 ≤ i) (hm : m = i+3) (ha : 0 ≤ a ∧ a ≤ i) :
    Run m (Turn m i a) (topC m i a) (rightC m i (i-a)) := by
  have pos : 0 < m := by omega
  have u : Lane m a := by unfold Lane; omega
  have v : Lane m (i-a) := by unfold Lane; omega
  let X : Cell := ⟨-m+(i-a),m*i+a⟩
  let Y : Cell := ⟨-m+(i-a),m*(i+1)+a⟩
  let Z : Cell := ⟨m*i+(i-a),m*(i+1)+a⟩
  have bx : Band m (-1) (-m+(i-a)) := by
    simpa only [Int.mul_neg,Int.mul_one] using lane_band v (-1)
  have ix : Inside m X := ⟨-1,i,bx,lane_band u i,by omega,by omega⟩
  have iy : Inside m Y := ⟨-1,i+1,bx,lane_band u _,by omega,by omega⟩
  have iz : Inside m Z := ⟨i,i+1,lane_band v _,lane_band u _,by omega,by omega⟩
  have neg : m*(i-m+1) = -(m+m) := by
    rw [show i-m+1 = -(1+1) by omega,Int.mul_neg,Int.mul_add,Int.mul_one]
  have add : m*(i+1) = m*i+m := by rw [Int.mul_add,Int.mul_one]
  have bound := band_sep pos (lane_band u (i+1)) (band0 pos (i+m)) (by omega)
  have nonneg := Int.mul_nonneg (show 0 ≤ m by omega) hi
  have first : Run m (Turn m i a) (topC m i a) X := by
    apply span_run pos (inside_top (by omega) u _) ix (by simp only [topC,X]; omega)
      (Int.le_refl _) (.inr rfl)
    intro w x y
    simp only [topC,X] at x y
    exact ⟨w,.inl (by omega),rfl⟩
  have second : Run m (Turn m i a) X Y := by
    apply span_run pos ix iy (Int.le_refl _) (by simp only [X,Y]; omega) (.inl rfl)
    intro w x y
    simp only [X,Y] at x y
    exact ⟨w,.inr (.inl (by omega)),rfl⟩
  have third : Run m (Turn m i a) Y Z := by
    apply span_run pos iy iz (by simp only [Y,Z]; omega) (Int.le_refl _) (.inr rfl)
    intro w x y
    simp only [Y,Z] at x y
    exact ⟨w,.inr (.inr (.inl (by omega))),rfl⟩
  have fourth : Run m (Turn m i a) Z (rightC m i (i-a)) := by
    apply span_run pos iz (inside_right (by omega) v _) (Int.le_refl _)
      (by simp only [Z,rightC]; omega) (.inl rfl)
    intro w x y
    simp only [Z,rightC] at x y
    exact ⟨w,.inr (.inr (.inr (by omega))),rfl⟩
  exact first.join (second.join (third.join fourth))

theorem bend_height (hi : 0 ≤ i) (hm : m = i+3) (ha : 0 ≤ a ∧ a ≤ i)
    (h : Bend m i a p) : m*i ≤ p.y ∧ p.y < m*i+m*m := by
  have s := band_sep (show 0 < m by omega)
    (lane_band (show Lane m a by unfold Lane; omega) (i+1)) (band0 (by omega) (i+m)) (by omega)
  have x : m*(i+1) = m*i+m := by rw [Int.mul_add,Int.mul_one]
  have y : m*(i+m) = m*i+m*m := by rw [Int.mul_add]
  unfold Bend at h
  omega

theorem bend_unique (hi : 0 ≤ i) (hm : m = i+3) (ha : 0 ≤ a ∧ a ≤ i) (hb : 0 ≤ b ∧ b ≤ i)
    (h : Bend m i a p) (g : Bend m i b p) : a = b := by
  have x : m*(i+1) = m*i+m := by rw [Int.mul_add,Int.mul_one]
  have nonneg := Int.mul_nonneg (show 0 ≤ m by omega) hi
  unfold Bend at h g
  omega

theorem turn_unique (hi : 0 ≤ i) (hm : m = i+3) (ha : 0 ≤ a ∧ a ≤ i) (hb : 0 ≤ b ∧ b ≤ i)
    (h : Turn m i a z) (g : Turn m i b z) : a = b := by
  obtain ⟨p,h,e⟩ := h
  obtain ⟨q,g,f⟩ := g
  obtain ⟨k,eq⟩ := lift_exists (e.trans f.symm)
  have yp : 0 ≤ p.y-m*i ∧ p.y-m*i < m*m := by
    have := bend_height hi hm ha h
    omega
  have yq : 0 ≤ q.y-m*i ∧ q.y-m*i < m*m := by
    have := bend_height hi hm hb g
    omega
  have yn : q.y-m*i = (p.y-m*i) + m*m*k := by
    rw [← eq]; simp only [liftBy]; omega
  have y := canon (l:=k) (m:=m*m) (Int.mul_pos (by omega) (by omega)) yq yp yn
  have d : m*m*k = 0 := by omega
  have same : p = q := by
    rw [← eq]
    simp [liftBy,d]
  rw [← same] at g
  exact bend_unique hi hm ha hb h g

end Cylinder
