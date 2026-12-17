import Cylinder.Graph

namespace Cylinder

/-- All grid positions on the ordinary row and column of a chosen lane. -/
def Row (m i a : Int) (p : Cell) : Prop :=
  ∃ x, Inside m x ∧ loc m x = p ∧ x.x = m*i+a

def Col (m i a : Int) (p : Cell) : Prop :=
  ∃ x, Inside m x ∧ loc m x = p ∧ x.y = m*i+a

variable {m i j a b k : Int} {p q z : Cell} {U : Cell → Prop}

theorem band_any (hm : 0 < m) (a : Int) : Band m (a/m) a := by
  have := Int.emod_add_mul_ediv a m
  have := Int.emod_nonneg a (show m ≠ 0 by omega)
  have := Int.emod_lt_of_pos a hm
  unfold Band
  rw [Int.mul_add,Int.mul_one]
  omega

theorem between_inside (hm : 0 < m) (A : Inside m p) (B : Inside m q)
    (x : p.x ≤ z.x ∧ z.x ≤ q.x) (y : p.y ≤ z.y ∧ z.y ≤ q.y)
    (straight : p.x = q.x ∨ p.y = q.y) : Inside m z := by
  obtain ⟨i,j,h,g,lo,hi⟩ := A
  obtain ⟨l,r,u,v,s,t⟩ := B
  have w := band_any hm z.x
  have c := band_any hm z.y
  have := band_le hm h w x.1
  have := band_le hm w u x.2
  have := band_le hm g c y.1
  have := band_le hm c v y.2
  refine ⟨_,_,w,c,?_⟩
  rcases straight with e|e
  · rw [e] at h
    have := band_unique hm h u
    omega
  · rw [e] at g
    have := band_unique hm g v
    omega

theorem lattice_span {W : Cell → Prop}
    (x : p.x ≤ q.x) (y : p.y ≤ q.y)
    (all : ∀ z : Cell, p.x ≤ z.x ∧ z.x ≤ q.x → p.y ≤ z.y ∧ z.y ≤ q.y → W z) :
    Walk Cell.unit W p q := by
  have aux (n : Nat) (u : Cell) (lo : p.x ≤ u.x ∧ p.y ≤ u.y)
      (hi : u.x ≤ q.x ∧ u.y ≤ q.y) (d : q.x-u.x+(q.y-u.y) = n) :
      Walk Cell.unit W u q := by
    induction n generalizing u with
    | zero =>
      have e : u = q := Cell.eq_axis (by unfold Cell.time; omega) (by omega) (by omega)
      exact e ▸ Walk.stop (all u (by omega) (by omega))
    | succ n ih =>
      have h := all u (by omega) (by omega)
      by_cases k : u.x < q.x
      · exact .step h (y:=⟨u.x+1,u.y⟩) (.inl ⟨rfl,rfl⟩)
          (ih _ (by simp only; omega) (by simp only; omega) (by simp only; omega))
      · exact .step h (y:=⟨u.x,u.y+1⟩) (.inr ⟨rfl,rfl⟩)
          (ih _ (by simp only; omega) (by simp only; omega) (by simp only; omega))
  exact aux (q.x-p.x+(q.y-p.y)).toNat p (by omega) ⟨x,y⟩ (by omega)

theorem span_run (hm : 0 < m) (A : Inside m p) (B : Inside m q)
    (x : p.x ≤ q.x) (y : p.y ≤ q.y) (s : p.x = q.x ∨ p.y = q.y)
    (all : ∀ z : Cell, p.x ≤ z.x ∧ z.x ≤ q.x → p.y ≤ z.y ∧ z.y ≤ q.y → U (loc m z)) :
    Run m U p q :=
  lattice_span x y (fun z l r => ⟨between_inside hm A B l r s,all z l r⟩)

theorem row_run (hm : 3 ≤ m) (ha : Lane m a) (i : Int) :
    Run m (Row m i a) (leftC m i a) (rightC m i a) := by
  have lo := inside_left hm ha i
  have hi := inside_right hm ha i
  have lt := Int.mul_lt_mul_of_pos_left (show i+1 < i+m by omega) (show 0 < m by omega)
  apply span_run (by omega) lo hi (Int.le_refl _) (by simp only [leftC,rightC]; omega) (.inl rfl)
  intro z l r
  exact ⟨z,between_inside (by omega) lo hi l r (.inl rfl),rfl,by simp only [leftC,rightC] at l; omega⟩

theorem col_run (hm : 3 ≤ m) (ha : Lane m a) (i : Int) :
    Run m (Col m i a) (topC m i a) (botC m i a) := by
  have lo := inside_top hm ha i
  have hi := inside_bot hm ha i
  have lt := Int.mul_lt_mul_of_pos_left (show i-m+1 < i by omega) (show 0 < m by omega)
  apply span_run (by omega) lo hi (by simp only [topC,botC]; omega) (Int.le_refl _) (.inr rfl)
  intro z l r
  exact ⟨z,between_inside (by omega) lo hi l r (.inr rfl),rfl,by simp only [topC,botC] at r; omega⟩

theorem same_lane (hm : 0 < m) (ha : Lane m a) (hb : Lane m b)
    (e : m*i+a + m*m*k = m*i+b) : a = b := by
  have h := lift_band (lane_band ha i) k
  rw [e] at h
  have := band_unique hm h (lane_band hb i)
  have d : m*k = 0 := by omega
  rw [Int.mul_assoc,d,Int.mul_zero] at e
  omega

theorem row_unique (hm : 0 < m) (ha : Lane m a) (hb : Lane m b)
    (h : Row m i a z) (g : Row m i b z) : a = b := by
  obtain ⟨x,_,e,v⟩ := h
  obtain ⟨y,_,f,w⟩ := g
  obtain ⟨k,d⟩ := lift_exists (e.trans f.symm)
  exact same_lane (i:=i) (k:=k) hm ha hb (by rw [← v,← w,← d]; rfl)

theorem col_unique (hm : 0 < m) (ha : Lane m a) (hb : Lane m b)
    (h : Col m i a z) (g : Col m i b z) : a = b := by
  obtain ⟨x,_,e,v⟩ := h
  obtain ⟨y,_,f,w⟩ := g
  obtain ⟨k,d⟩ := lift_exists (e.trans f.symm)
  exact same_lane (i:=i) (k:=k) hm ha hb (by rw [← v,← w,← d]; rfl)

theorem row_col (hm : 0 < m) (ha : Lane m a) (hb : Lane m b)
    (h : Row m i a z) (g : Col m i b z) : False := by
  obtain ⟨x,_,e,v⟩ := h
  obtain ⟨y,⟨r,s,hr,hs,rs,sr⟩,f,w⟩ := g
  obtain ⟨k,d⟩ := lift_exists (e.trans f.symm)
  have vy : y.x = m*i+a + m*m*k := by rw [← d,← v]; rfl
  rw [vy] at hr
  rw [w] at hs
  have ri := band_unique hm hr (lift_band (lane_band ha i) k)
  have si := band_unique hm hs (lane_band hb i)
  have q := canon (j:=s-r) (k:=0) (l:=-k) hm (by omega) (by omega)
    (by rw [Int.mul_neg]; omega)
  omega

end Cylinder
