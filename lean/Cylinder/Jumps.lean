import Cylinder.Rays

namespace Cylinder

open Vertex

abbrev Travel (U : Vertex → Prop) := Walk (Jump U) (Marks U)

/-- Compress all completed trips, retaining the segment after the last seam. -/
inductive Seen (U : Vertex → Prop) (a : Mark) : Vertex → Prop where
  | door {b : Mark} (past : Travel U a b) : Seen U a (seam b)
  | inside {b : Mark} {t : Nat} {c d : Cell} (past : Travel U a b)
      (inlet : Edge (seam b) (grid t c))
      (segment : Walk (Core Edge t) (Strip U t) c d) : Seen U a (grid t d)

variable {U : Vertex → Prop} {a b : Mark} {x y : Vertex}

theorem seen_next (v : Seen U a x) (e : Edge x y) (m : U y) : Seen U a y := by
  cases v with
  | door r =>
    cases y with
    | seam => exact False.elim (no_seam_edge e)
    | grid => exact .inside r e (.stop m)
  | @inside b t c d r h s =>
    cases y with
    | seam w => exact .door (r.snoc ⟨t,c,d,h,s,e⟩ m)
    | grid k z =>
      have u := grid_same e
      subst k
      exact .inside r h (s.snoc e m)

theorem seen_walk (w : Walk Edge U x y) (v : Seen U a x) : Seen U a y := by
  induction w with
  | stop => exact v
  | step _ e r ih => exact ih (seen_next v e r.first)

theorem compress (w : Walk Edge U (seam a) (seam b)) : Travel U a b := by
  have v := seen_walk w (Seen.door (a:=a) (.stop w.first))
  cases v with
  | door h => exact h

theorem arm_segment {f : Nat → Vertex} {dir : Bool} (A : Arm dir f)
    {n k : Nat} (le : n ≤ k) :
    if dir then Walk Edge (Image f) (f n) (f k) else Walk Edge (Image f) (f k) (f n) := by
  induction le with
  | refl => simp only [ite_self]; exact .stop ⟨_,rfl⟩
  | @step i _ ih =>
    have e := A.2 i
    cases dir
    · simp at e ih ⊢
      exact .step ⟨_,rfl⟩ e ih
    · simp at e ih ⊢
      exact ih.snoc e ⟨_,rfl⟩

def Up (U : Vertex → Prop) (t : Nat) : Prop :=
  ∃ a b, a.level ≤ t ∧ t < b.level ∧ Travel U a b

def Down (U : Vertex → Prop) (t : Nat) : Prop :=
  ∃ a b, a.level ≤ t ∧ t < b.level ∧ Travel U b a

theorem arm_up {f : Nat → Vertex} (A : Arm true f) :
    ∃ B, ∀ t, B ≤ t → Up (Image f) t := by
  obtain ⟨n,a,_,_,e⟩ := arm_unbounded A 0 0
  refine ⟨a.level,?_⟩
  intro t le
  obtain ⟨k,b,nk,lt,g⟩ := arm_unbounded A n t
  refine ⟨a,b,le,lt,compress ?_⟩
  rw [← e,← g]
  exact arm_segment A nk

theorem arm_down {f : Nat → Vertex} (A : Arm false f) :
    ∃ B, ∀ t, B ≤ t → Down (Image f) t := by
  obtain ⟨n,a,_,_,e⟩ := arm_unbounded A 0 0
  refine ⟨a.level,?_⟩
  intro t le
  obtain ⟨k,b,nk,lt,g⟩ := arm_unbounded A n t
  refine ⟨a,b,le,lt,compress ?_⟩
  rw [← e,← g]
  exact arm_segment A nk

theorem jump_range {t : Nat} (w : Trip Edge U t a b) :
    (a.level = t ∨ a.level = t+1) ∧ (b.level = t ∨ b.level = t+1) := by
  have h := classify w
  split at h <;> obtain ⟨p,q,e,f,_⟩ := h <;> subst a b <;>
    simp only [enterMark,exitMark] <;> split <;> split <;> omega

theorem as_mark {n : Nat} {x : Mark} (e : x.level = n) : x = ⟨n,x.port⟩ := by
  rw [← e]

theorem travel_up {t : Nat} (A : Travel U a b) (l : a.level ≤ t) (r : t < b.level) :
    ∃ p q, Marks U ⟨t,p⟩ ∧ Marks U ⟨t+1,q⟩ ∧ Trip Edge U t ⟨t,p⟩ ⟨t+1,q⟩ := by
  induction A with
  | stop => omega
  | @step x y z u e v ih =>
    by_cases h : y.level ≤ t
    · exact ih h r
    obtain ⟨s,w⟩ := e
    have := jump_range w
    have eq : s = t := by omega
    subst s
    have ex : x = ⟨t,x.port⟩ := as_mark (by omega)
    have ey : y = ⟨t+1,y.port⟩ := as_mark (by omega)
    exact ⟨x.port,y.port,ex ▸ u,ey ▸ v.first,by simpa only [← ex, ← ey] using w⟩

theorem travel_down_mark {t : Nat} (A : Travel U a b) (l : b.level ≤ t) (r : t < a.level) :
    ∃ p q, Marks U ⟨t+1,p⟩ ∧ Marks U ⟨t,q⟩ ∧ Trip Edge U t ⟨t+1,p⟩ ⟨t,q⟩ := by
  induction A with
  | stop => omega
  | @step x y z u e v ih =>
    by_cases h : t < y.level
    · exact ih l h
    obtain ⟨s,w⟩ := e
    have := jump_range w
    have eq : s = t := by omega
    subst s
    have ex : x = ⟨t+1,x.port⟩ := as_mark (by omega)
    have ey : y = ⟨t,y.port⟩ := as_mark (by omega)
    exact ⟨x.port,y.port,ex ▸ u,ey ▸ v.first,by simpa only [← ex,← ey] using w⟩

theorem travel_down {t : Nat} (A : Travel U a b) (l : b.level ≤ t) (r : t < a.level) :
    ∃ p q, Trip Edge U t ⟨t+1,p⟩ ⟨t,q⟩ := by
  obtain ⟨p,q,_,_,w⟩ := travel_down_mark A l r
  exact ⟨p,q,w⟩

end Cylinder
