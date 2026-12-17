import Cylinder.Walk

namespace Cylinder

/-- A band comprises m consecutive row or column positions. -/
def Band (m i x : Int) : Prop := m*i ≤ x ∧ x < m*(i+1)

def Inside (m : Int) (z : Cell) : Prop :=
  ∃ i j : Int, Band m i z.x ∧ Band m j z.y ∧ i < j ∧ j < i+m

def Lane (m a : Int) : Prop := 0 ≤ a ∧ a < m

def leftC (m i a : Int) : Cell := ⟨m*i+a, m*(i+1)⟩
def rightC (m i a : Int) : Cell := ⟨m*i+a, m*(i+m)-1⟩
def topC (m i a : Int) : Cell := ⟨m*(i-m+1), m*i+a⟩
def botC (m i a : Int) : Cell := ⟨m*i-1, m*i+a⟩

/-- A representative of the simultaneous translation orbit. -/
def loc (m : Int) (z : Cell) : Cell := ⟨z.x % (m*m), z.y-z.x⟩
def liftBy (m k : Int) (z : Cell) : Cell := ⟨z.x + m*m*k, z.y + m*m*k⟩

def On (m : Int) (U : Cell → Prop) (z : Cell) : Prop := Inside m z ∧ U (loc m z)

abbrev Run (m : Int) (U : Cell → Prop) := Walk Cell.unit (On m U)

variable {m i j k a b x y : Int} {U V : Cell → Prop} {p q : Cell}

theorem lane_band (h : Lane m a) (i : Int) : Band m i (m*i+a) := by
  unfold Band
  rw [Int.mul_add, Int.mul_one]
  unfold Lane at h
  omega

theorem band_sep (hm : 0 < m) (h : Band m i x) (g : Band m j y) (e : i < j) : x < y := by
  have := Int.mul_le_mul_of_nonneg_left (show i+1 ≤ j by omega) (show 0 ≤ m by omega)
  unfold Band at *
  omega

theorem band_le (hm : 0 < m) (h : Band m i x) (g : Band m j y) (e : x ≤ y) : i ≤ j := by
  have : ¬ j < i := fun z => (Int.not_lt.mpr e) (band_sep hm g h z)
  omega

theorem band_unique (hm : 0 < m) (h : Band m i x) (g : Band m j x) : i = j :=
  Int.le_antisymm (band_le hm h g (Int.le_refl _)) (band_le hm g h (Int.le_refl _))

theorem band0 (hm : 0 < m) (i : Int) : Band m i (m*i) := by
  simpa only [Int.add_zero] using lane_band (show Lane m 0 by unfold Lane; omega) i

theorem band1 (hm : 0 < m) (i : Int) : Band m (i-1) (m*i-1) := by
  unfold Band
  rw [Int.sub_add_cancel, Int.mul_sub, Int.mul_one]
  omega

theorem inside_left (hm : 3 ≤ m) (h : Lane m a) (i : Int) : Inside m (leftC m i a) :=
  ⟨i,i+1,lane_band h i,band0 (by omega) _,by omega,by omega⟩
theorem inside_right (hm : 3 ≤ m) (h : Lane m a) (i : Int) : Inside m (rightC m i a) :=
  ⟨i,i+m-1,lane_band h i,band1 (by omega) _,by omega,by omega⟩
theorem inside_top (hm : 3 ≤ m) (h : Lane m a) (i : Int) : Inside m (topC m i a) :=
  ⟨i-m+1,i,band0 (by omega) _,lane_band h i,by omega,by omega⟩
theorem inside_bot (hm : 3 ≤ m) (h : Lane m a) (i : Int) : Inside m (botC m i a) :=
  ⟨i-1,i,band1 (by omega) _,lane_band h i,by omega,by omega⟩

theorem loc_lift (m k : Int) (z : Cell) : loc m (liftBy m k z) = loc m z := by
  simp only [loc, liftBy, Int.add_mul_emod_self_left]
  congr 1
  omega

theorem lift_exists (e : loc m p = loc m q) : ∃ k, liftBy m k p = q := by
  simp only [loc, Cell.mk.injEq] at e
  refine ⟨q.x / (m*m) - p.x / (m*m), ?_⟩
  have h := Int.emod_add_mul_ediv p.x (m*m)
  have g := Int.emod_add_mul_ediv q.x (m*m)
  cases q
  simp only [liftBy, Int.mul_sub, Cell.mk.injEq] at *
  omega

theorem lift_band (h : Band m i x) (k : Int) : Band m (i+m*k) (x+m*m*k) := by
  unfold Band at *
  constructor <;> grind

theorem lift_inside (h : Inside m p) (k : Int) : Inside m (liftBy m k p) := by
  obtain ⟨i,j,h,g,lt,gt⟩ := h
  exact ⟨i+m*k,j+m*k,lift_band h k,lift_band g k,by omega,by omega⟩

theorem lift_on (h : On m U p) (k : Int) : On m U (liftBy m k p) :=
  ⟨lift_inside h.1 k, by rw [loc_lift]; exact h.2⟩

theorem lift_step (h : p.unit q) (m k : Int) : (liftBy m k p).unit (liftBy m k q) := by
  simp only [Cell.unit, liftBy] at *
  omega

theorem lift_run (h : Run m U p q) (k : Int) :
    Run m U (liftBy m k p) (liftBy m k q) :=
  h.map _ (fun _ u => lift_on u k) (fun _ _ _ _ e => lift_step e m k)

theorem lift_left (m i a k : Int) : liftBy m k (leftC m i a) = leftC m (i+m*k) a := by
  simp only [liftBy, leftC, Cell.mk.injEq]
  constructor <;> grind
theorem lift_right (m i a k : Int) : liftBy m k (rightC m i a) = rightC m (i+m*k) a := by
  simp only [liftBy, rightC, Cell.mk.injEq]
  constructor <;> grind
theorem lift_top (m i a k : Int) : liftBy m k (topC m i a) = topC m (i+m*k) a := by
  simp only [liftBy, topC, Cell.mk.injEq]
  constructor <;> grind
theorem lift_bot (m i a k : Int) : liftBy m k (botC m i a) = botC m (i+m*k) a := by
  simp only [liftBy, botC, Cell.mk.injEq]
  constructor <;> grind

theorem bounds (hm : 0 < m) (h : Inside m p) : 0 < p.y-p.x ∧ p.y-p.x < m*m := by
  obtain ⟨i,j,g,f,lt,gt⟩ := h
  have u := band_sep hm g f lt
  have d : Band m (i+m) (p.x + m*m) := by
    simpa only [Int.mul_one] using lift_band g 1
  have v := band_sep hm f d gt
  omega

theorem loc_bounds (hm : 0 < m) (h : Inside m p) :
    0 ≤ (loc m p).x ∧ (loc m p).x < m*m ∧ 0 < (loc m p).y ∧ (loc m p).y < m*m := by
  have pos := Int.mul_pos hm hm
  exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ pos, bounds hm h⟩

theorem step_loc_ne (e : p.unit q) (m : Int) : loc m p ≠ loc m q := by
  intro eq
  simp only [loc, Cell.mk.injEq] at eq
  unfold Cell.unit at e
  omega

end Cylinder
