import Cylinder.Obstruction
import Cylinder.Packs

namespace Cylinder

/-- An opposite passage meeting the common positive passage in the sense
    of sharing its strip must use the same group of negative ports. -/
theorem negative_hit {U V W : Vertex → Prop} {t : Nat} {i : Int}
    (S : Separate U V) (G : Locked V t i) (T : Separate U W)
    (a : Up U t) (b : Down W t) :
    ∃ z, 0 ≤ z ∧ z ≤ i ∧ Marks W ⟨t,⟨false,i,z⟩⟩ := by
  obtain ⟨_,_,u,v,A⟩ := a
  obtain ⟨_,_,c,d,B⟩ := b
  obtain ⟨p,q,_,_,hp⟩ := travel_up A u v
  obtain ⟨r,s,_,ms,hr⟩ := travel_down_mark B c d
  obtain ⟨e,f,X⟩ := shape_up hp rfl rfl
  obtain ⟨g,h,Y⟩ := shape_down hr rfl rfl
  have locked := force_link S G X e f
  have aeq : s.g = i ∧ Fit (width t) s := by
    unfold Link at X Y
    split at X
    next ht =>
      rw [ite_eq_left ht] at Y
      have L := (guard_of_pair (width_pos _) (separate_strip T _) X e f Y g h).2
      have v := forced (width_pos _) (separate_strip T _) L X e f
      exact ⟨v.1.symm.trans locked.1,Y.2.1⟩
    next ht =>
      rw [ite_eq_right ht] at Y
      have L := guard_of_pair (width_pos _) (separate_strip T _) X f e Y h g
      have v := forced (width_pos _) (separate_strip T _) L.2 X f e
      exact ⟨L.1.trans (v.1.symm.trans locked.2.1),Y.1⟩
  change s.pos = false at h
  refine ⟨s.a,aeq.2.1,by rw [← aeq.1]; exact aeq.2.2.1,?_⟩
  rw [← aeq.1,← h]
  exact ms

theorem no_mixed_reverse (g : Nat → Vertex) (f : Nat → Nat → Vertex)
    (A : Arm true g) (B : ∀ i, Arm false (f i))
    (sep : ∀ i, Separate (Image g) (Image (f i)))
    (disj : ∀ k l x, Image (f k) x → Image (f l) x → k = l) : False := by
  obtain ⟨i,N,L⟩ := stable A (B 0) (sep 0)
  obtain ⟨M,Y⟩ := uniform_tail (fun k => Down (Image (f k))) (fun k => arm_down (B k)) (i.toNat+1)
  obtain ⟨r,Z⟩ := arm_up A
  let t := max r (max M N)
  let P := fun (k z : Nat) => Marks (Image (f k)) ⟨t,⟨false,i,z⟩⟩
  apply finite_collision i.toNat P
  · intro k le
    obtain ⟨z,lo,hi,h⟩ := negative_hit (sep 0) (L t (by unfold t; omega))
      (sep k) (Z t (by unfold t; omega)) (Y t (by unfold t; omega) k le)
    exact ⟨z.toNat,by omega,by unfold P; simpa only [Int.toNat_of_nonneg lo] using h⟩
  · exact fun k l z u v => disj k l _ u v

/-- The two halves of each of the finite pack of lines. -/
theorem mixed_finite (n : Nat) :
    ∃ f g : Fin n → Nat → Vertex,
      (∀ i k, Edge (f i k) (f i (k+1))) ∧
      (∀ i k, Edge (g i (k+1)) (g i k)) ∧
      (∀ i j k l, f i k = f j l → i = j ∧ k = l) ∧
      (∀ i j k l, g i k = g j l → i = j ∧ k = l) ∧
      (∀ i j k l, f i k ≠ g j l) := by
  obtain ⟨d,h,inj⟩ := finite_packs n
  refine ⟨fun i k => d i k,fun i k => d i (-(k:Int)-1),fun i k => h i k,?_,?_,?_,?_⟩
  · intro i k
    have e := h i (-((k+1 : Nat):Int)-1)
    rw [show -((k+1 : Nat):Int)-1+1 = -(k:Int)-1 by omega] at e
    exact e
  · intro i j k l e
    have v := inj i j k l e
    exact ⟨v.1,by omega⟩
  · intro i j k l e
    have v := inj i j (-(k:Int)-1) (-(l:Int)-1) e
    exact ⟨v.1,by omega⟩
  · intro i j k l e
    have v := (inj i j k (-(l:Int)-1) e).2
    omega

theorem fixed_sign (b : Bool) :
    ¬ (∃ (r : Nat → Vertex) (f : Nat → Nat → Vertex),
      (∀ k l, r k = r l → k = l) ∧
      (∀ i j k l, f i k = f j l → i = j ∧ k = l) ∧
      (∀ k, if b then Edge (r k) (r (k+1)) else Edge (r (k+1)) (r k)) ∧
      (∀ i k, if b then Edge (f i (k+1)) (f i k) else Edge (f i k) (f i (k+1))) ∧
      (∀ i k l, r k ≠ f i l)) := by
  rintro ⟨r,f,u,v,a,h,sep⟩
  have disj : ∀ k l x, Image (f k) x → Image (f l) x → k = l := by
    rintro k l x ⟨m,rfl⟩ ⟨n,e⟩
    exact (v _ _ _ _ e).1.symm
  have apart (i : Nat) : Separate (Image r) (Image (f i)) := by
    rintro x ⟨m,rfl⟩ ⟨n,e⟩
    exact sep i m n e.symm
  cases b
  · exact no_mixed f r (fun i => ⟨fun k l e => (v i i k l e).2,h i⟩) ⟨u,a⟩
      (fun i x j k => apart i x k j) disj
  · exact no_mixed_reverse r f ⟨u,a⟩ (fun i => ⟨fun k l e => (v i i k l e).2,h i⟩) apart disj

end Cylinder
