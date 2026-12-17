import Cylinder.Jumps

namespace Cylinder

/-- This records the actual direction of travel across a strip. -/
def Link (U : Vertex → Prop) (t : Nat) (p q : Port) : Prop :=
  if even t then Local (width t) (Strip U t) p q else Local (width t) (Strip U t) q p

abbrev Locked (V : Vertex → Prop) (t : Nat) (i : Int) := Guard (width t) (Strip V t) i

variable {U V : Vertex → Prop} {t : Nat} {x y : Mark} {p q : Port} {i j : Int}

theorem shape (h : Trip Edge U t x y) :
    x.level = (if x.port.pos then t else t+1) ∧
    y.level = (if y.port.pos then t+1 else t) ∧ Link U t x.port y.port := by
  have v := classify h
  cases ht : even t <;> simp [ht] at v <;> obtain ⟨p,q,e,f,X⟩ := v <;> subst x y <;>
    cases ep : p.pos <;> cases eq : q.pos <;> simp [Link,enterMark,exitMark,ht,ep,eq,X]

theorem shape_up (h : Trip Edge U t x y) (l : x.level = t) (r : y.level = t+1) :
    x.port.pos = true ∧ y.port.pos = true ∧ Link U t x.port y.port := by
  obtain ⟨u,v,w⟩ := shape h
  exact ⟨by split at u <;> simp_all,by split at v <;> simp_all,w⟩

theorem shape_down (h : Trip Edge U t x y) (l : x.level = t+1) (r : y.level = t) :
    x.port.pos = false ∧ y.port.pos = false ∧ Link U t x.port y.port := by
  obtain ⟨u,v,w⟩ := shape h
  exact ⟨by split at u <;> simp_all,by split at v <;> simp_all,w⟩

theorem separate_strip (S : Separate U V) (t : Nat) : Separate (Strip U t) (Strip V t) :=
  fun _ a b => S _ a b

theorem lock_exists (S : Separate U V) (a : Up U t) (b : Down V t) : ∃ i, Locked V t i := by
  obtain ⟨_,_,l,r,A⟩ := a
  obtain ⟨_,_,m,n,B⟩ := b
  obtain ⟨p,q,_,_,hp⟩ := travel_up A l r
  obtain ⟨v,w,hv⟩ := travel_down B m n
  obtain ⟨e,f,X⟩ := shape_up hp rfl rfl
  obtain ⟨g,h,Y⟩ := shape_down hv rfl rfl
  unfold Link at X Y
  split at X
  next evenEq =>
    rw [ite_eq_left evenEq] at Y
    exact ⟨_,(guard_of_pair (width_pos _) (separate_strip S _) X e f Y g h).2⟩
  next oddEq =>
    rw [ite_eq_right oddEq] at Y
    exact ⟨_,(guard_of_pair (width_pos _) (separate_strip S _) X f e Y h g).2⟩

theorem force_link (S : Separate U V) (G : Locked V t i) (A : Link U t p q)
    (e : p.pos = true) (f : q.pos = true) : p.g = i ∧ q.g = i ∧ Fit (width t) p := by
  unfold Link at A
  split at A
  · have := forced (width_pos _) (separate_strip S _) G A e f
    exact ⟨this.1,this.2,A.1⟩
  · have := forced (width_pos _) (separate_strip S _) G A f e
    exact ⟨this.2,this.1,A.2.1⟩

theorem port_hit (S : Separate U V) (G : Locked V t i) (a : Up U t) :
    ∃ z, 0 ≤ z ∧ z ≤ i ∧ Marks U ⟨t,⟨true,i,z⟩⟩ := by
  obtain ⟨_,_,l,r,A⟩ := a
  obtain ⟨p,q,u,_,hp⟩ := travel_up A l r
  obtain ⟨e,f,X⟩ := shape_up hp rfl rfl
  obtain ⟨pg,_,fit⟩ := force_link S G X e f
  change p.g = i at pg
  change p.pos = true at e
  change Fit _ p at fit
  refine ⟨p.a,fit.1,by rw [← pg]; exact fit.2.1,?_⟩
  rw [← pg,← e]
  exact u

def Cyclic (i j a : Int) : Prop :=
  (i < j ∧ i ≤ a ∧ a < j) ∨ (j < i ∧ (i ≤ a ∨ a < j))

/-- The allowed subset of a separating seam depends on the port sign. -/
def Sector (orientation : Bool) (i j : Int) (p : Port) : Prop :=
  if p.pos then
    if orientation then Cyclic (-i) (-j) (-p.g) else Cyclic i j p.g
  else
    if orientation then Cyclic j i p.g else Cyclic (-j) (-i) (-p.g)

theorem initial_sector (or : Bool) (neq : i ≠ j) (e : p.pos = true) (g : p.g = i) :
    Sector or i j p := by
  cases or <;> simp [Sector,Cyclic,e,g] <;> omega

theorem final_sector (or : Bool) (e : p.pos = true) (g : p.g = j)
    (v : Sector or i j p) : False := by
  cases or <;> simp [Sector,Cyclic,e,g] at v <;> omega

theorem right_excursion (S : Separate U V) (G : Locked V (t+1) j)
    (A : Link U (t+1) p q) (e : p.pos = true) (f : q.pos = false)
    (v : Sector (even t) i j p) : Sector (even t) i j q := by
  unfold Link at A
  rw [alternate] at A
  cases h : even t <;> simp [h] at A
  · have u := excursion (width_pos _) (separate_strip S _) G A (by simp [e,f])
    simp [Sector,Cyclic,e,f,h] at v ⊢
    unfold Advance at u
    omega
  · have u := excursion (width_pos _) (separate_strip S _) G A (by simp [e,f])
    simp [Sector,Cyclic,e,f,h] at v ⊢
    unfold Advance at u
    omega

theorem left_excursion (S : Separate U V) (G : Locked V t i)
    (A : Link U t p q) (e : p.pos = false) (f : q.pos = true)
    (v : Sector (even t) i j p) : Sector (even t) i j q := by
  unfold Link at A
  cases h : even t <;> simp [h] at A
  · have u := excursion (width_pos _) (separate_strip S _) G A (by simp [e,f])
    simp [Sector,Cyclic,e,f,h] at v ⊢
    unfold Advance at u
    omega
  · have u := excursion (width_pos _) (separate_strip S _) G A (by simp [e,f])
    simp [Sector,Cyclic,e,f,h] at v ⊢
    unfold Advance at u
    omega

end Cylinder
