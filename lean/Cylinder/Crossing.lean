import Cylinder.Grid

/-! Local order constraints for the cylindrical strip. Every occupied
    diagonal of fixed coordinate sum is examined by Cell.crossing. -/
namespace Cylinder

variable {m i j k l a b c d h : Int} {U V : Cell → Prop}

theorem left_high (hm : 0 < m) (ha : Lane m a) (i : Int) :
    Cell.high (On m U) (leftC m i a) := by
  intro p hp eq
  obtain ⟨r,s,x,y,lt,_⟩ := hp.1
  simp only [Cell.time, leftC] at *
  by_cases e : p.x ≤ m*i+a
  · exact e
  have ir := band_le hm (lane_band ha i) x (by omega)
  have := Int.mul_le_mul_of_nonneg_left (show i+1 ≤ s by omega) (show 0 ≤ m by omega)
  unfold Band at y
  omega

theorem right_low (hm : 0 < m) (ha : Lane m a) (i : Int) :
    Cell.low (On m U) (rightC m i a) := by
  intro p hp eq
  obtain ⟨r,s,x,y,_,lt⟩ := hp.1
  simp only [Cell.time, rightC] at *
  by_cases e : m*i+a ≤ p.x
  · exact e
  have ir := band_le hm x (lane_band ha i) (by omega)
  have := Int.mul_le_mul_of_nonneg_left (show s+1 ≤ i+m by omega) (show 0 ≤ m by omega)
  unfold Band at y
  omega

theorem top_low (hm : 0 < m) (ha : Lane m a) (i : Int) :
    Cell.low (On m U) (topC m i a) := by
  intro p hp eq
  obtain ⟨r,s,x,y,_,lt⟩ := hp.1
  simp only [Cell.time, topC] at *
  by_cases e : m*(i-m+1) ≤ p.x
  · exact e
  have ir := band_le hm (lane_band ha i) y (by omega)
  have := Int.mul_le_mul_of_nonneg_left (show i-m+1 ≤ r by omega) (show 0 ≤ m by omega)
  unfold Band at x
  omega

theorem bot_high (hm : 0 < m) (ha : Lane m a) (i : Int) :
    Cell.high (On m U) (botC m i a) := by
  intro p hp eq
  obtain ⟨r,s,x,y,lt,_⟩ := hp.1
  simp only [Cell.time, botC] at *
  by_cases e : p.x ≤ m*i-1
  · exact e
  have ir := band_le hm y (lane_band ha i) (by omega)
  have := Int.mul_le_mul_of_nonneg_left (show r+1 ≤ i by omega) (show 0 ≤ m by omega)
  unfold Band at x
  omega

theorem left_bot (hm : 0 < m) (ha : Lane m a) (hb : Lane m b) (ij : i < j) :
    (leftC m i a).time ≤ (botC m j b).time := by
  have := Int.mul_le_mul_of_nonneg_left (show i+1 ≤ j by omega) (show 0 ≤ m by omega)
  have e := lane_band ha i
  simp only [Cell.time, leftC, botC]
  unfold Band at e
  unfold Lane at hb
  omega

theorem top_right (hm : 0 < m) (ha : Lane m a) (hb : Lane m b) (ij : i < j+m) :
    (topC m i a).time ≤ (rightC m j b).time := by
  have v := Int.mul_le_mul_of_nonneg_left (show i+1 ≤ j+m by omega) (show 0 ≤ m by omega)
  have w := Int.mul_le_mul_of_nonneg_left (show i-m+1 ≤ j by omega) (show 0 ≤ m by omega)
  have e := lane_band ha i
  simp only [Cell.time, topC, rightC]
  unfold Band at e
  unfold Lane at hb
  omega

theorem top_incr (hm : 0 < m) (ha : Lane m a) (hb : Lane m b) (ij : i < j) :
    (topC m i a).time < (topC m j b).time := by
  have v := band_sep hm (lane_band ha i) (lane_band hb j) ij
  have w := Int.mul_lt_mul_of_pos_left (show i-m+1 < j-m+1 by omega) hm
  simp only [Cell.time, topC]
  omega

theorem bot_incr (hm : 0 < m) (ha : Lane m a) (hb : Lane m b) (ij : i < j) :
    (botC m i a).time < (botC m j b).time := by
  have v := band_sep hm (lane_band ha i) (lane_band hb j) ij
  have w := Int.mul_lt_mul_of_pos_left ij hm
  simp only [Cell.time, botC]
  omega

theorem runs_away (m : Int) (apart : ∀ x, U x → V x → False) :
    ∀ x, On m U x → On m V x → False := fun _ p q => apart _ p.2 q.2

theorem passage (hm : 0 < m)
    (ha : Lane m a) (hb : Lane m b) (hc : Lane m c) (hd : Lane m d)
    (A : Run m U (leftC m i a) (rightC m k b))
    (B : Run m V (topC m l c) (botC m j d))
    (apart : ∀ x, U x → V x → False) (ij : i < j) (ji : j ≤ i+m) :
    i = k ∧ l = j ∧ j = i+m := by
  have ik := band_le hm (lane_band ha i) (lane_band hb k) (Cell.mono A).1
  have lj := band_le hm (lane_band hc l) (lane_band hd j) (Cell.mono B).2
  have no : ¬ l < k+m := fun lt =>
    Cell.crossing A B (runs_away m apart) (left_bot hm ha hd ij) (top_right hm hc hb lt)
      (fun _ => left_high hm ha _) (fun _ => top_low hm hc _)
      (fun _ => right_low hm hb _) (fun _ => bot_high hm hd _)
  omega

theorem cap_low (hm : 0 < m)
    (ha : Lane m a) (hb : Lane m b) (hc : Lane m c) (hd : Lane m d)
    (A : Run m U (leftC m i a) (botC m j b))
    (B : Run m V (topC m h c) (botC m h d))
    (apart : ∀ x, U x → V x → False) :
    i < j ∧ ¬ (i < h ∧ h < j) := by
  have v := band_le hm (lane_band ha i) (band1 hm j) (Cell.mono A).1
  refine ⟨by omega, ?_⟩
  rintro ⟨ih,hj⟩
  have eq := bot_incr hm hd hb hj
  exact Cell.crossing A B (runs_away m apart) (left_bot hm ha hd ih)
    (Int.le_trans (Cell.times B) (Int.le_of_lt eq)) (fun _ => left_high hm ha _)
    (fun _ => top_low hm hc _) (fun e => False.elim (by omega)) (fun _ => bot_high hm hd _)

theorem cap_high (hm : 0 < m)
    (ha : Lane m a) (hb : Lane m b) (hc : Lane m c) (hd : Lane m d)
    (A : Run m U (topC m i a) (rightC m k b))
    (B : Run m V (topC m h c) (botC m h d))
    (apart : ∀ x, U x → V x → False) :
    i < k+m ∧ ¬ (i < h ∧ h < k+m) := by
  have v := band_le hm (lane_band ha i) (band1 hm (k+m)) (Cell.mono A).2
  refine ⟨by omega, ?_⟩
  rintro ⟨ih,hj⟩
  have eq := top_incr hm ha hc ih
  exact Cell.crossing A B (runs_away m apart)
    (Int.le_trans (Int.le_of_lt eq) (Cell.times B)) (top_right hm hc hb hj)
    (fun e => False.elim (by omega)) (fun _ => top_low hm hc _)
    (fun _ => right_low hm hb _) (fun _ => bot_high hm hd _)

end Cylinder
