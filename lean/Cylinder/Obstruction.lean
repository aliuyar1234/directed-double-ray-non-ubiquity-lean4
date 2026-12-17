import Cylinder.Barrier

namespace Cylinder

/-- A direct pigeonhole argument with no assumption that the witnesses
    in a given row are unique. -/
theorem finite_collision (n : Nat) (P : Nat → Nat → Prop)
    (cover : ∀ k, k ≤ n+1 → ∃ z, z ≤ n ∧ P k z)
    (uniq : ∀ k l z, P k z → P l z → k = l) : False := by
  induction n generalizing P with
  | zero =>
    obtain ⟨z,h,X⟩ := cover 0 (by omega)
    obtain ⟨w,g,Y⟩ := cover 1 (by omega)
    have e : w = z := by omega
    have := uniq _ _ _ X (e ▸ Y)
    omega
  | succ n ih =>
    obtain ⟨z,h,X⟩ := cover (n+2) (by omega)
    let Q := fun k a => k ≤ n+1 ∧ a ≤ n ∧ (P k a ∨ (a = z ∧ P k (n+1)))
    apply ih Q
    · intro k le
      obtain ⟨w,g,Y⟩ := cover k (by omega)
      by_cases hw : w ≤ n
      · exact ⟨w,hw,le,hw,.inl Y⟩
      have ne : w ≠ z := fun e => by
        have := uniq _ _ _ X (e ▸ Y)
        omega
      have e : w = n+1 := by omega
      exact ⟨z,by omega,le,by omega,.inr ⟨rfl,e ▸ Y⟩⟩
    · rintro k l a ⟨kl,_,u⟩ ⟨ll,_,v⟩
      rcases u with u|⟨eq,u⟩ <;> rcases v with v|⟨eq',v⟩
      · exact uniq _ _ _ u v
      · have := uniq _ _ _ X (eq' ▸ u)
        omega
      · have := uniq _ _ _ X (eq ▸ v)
        omega
      · exact uniq _ _ _ u v

theorem uniform_tail (P : Nat → Nat → Prop) (h : ∀ i, ∃ B, ∀ t, B ≤ t → P i t)
    (n : Nat) : ∃ B, ∀ t, B ≤ t → ∀ i, i ≤ n → P i t := by
  induction n with
  | zero =>
    obtain ⟨B,hB⟩ := h 0
    refine ⟨B,?_⟩
    intro t l i e
    have g : i = 0 := by omega
    exact g.symm ▸ hB t l
  | succ n ih =>
    obtain ⟨A,u⟩ := ih
    obtain ⟨B,v⟩ := h (n+1)
    refine ⟨max A B,?_⟩
    intro t l i e
    by_cases g : i = n+1
    · exact g.symm ▸ v t (by omega)
    · exact u t (by omega) i (by omega)

/-- Even one backward arm is incompatible with an infinite disjoint
    family of forward arms in this graph. -/
theorem no_mixed (f : Nat → Nat → Vertex) (g : Nat → Vertex)
    (A : ∀ i, Arm true (f i)) (B : Arm false g)
    (sep : ∀ i, Separate (Image (f i)) (Image g))
    (disj : ∀ k l x, Image (f k) x → Image (f l) x → k = l) : False := by
  obtain ⟨i,N,L⟩ := stable (A 0) B (sep 0)
  obtain ⟨M,Y⟩ := uniform_tail (fun k => Up (Image (f k))) (fun k => arm_up (A k)) (i.toNat+1)
  let t := max M N
  let P := fun (k z : Nat) => Marks (Image (f k)) ⟨t,⟨true,i,z⟩⟩
  apply finite_collision i.toNat P
  · intro k le
    obtain ⟨z,lo,hi,h⟩ := port_hit (sep k) (L t (Nat.le_max_right _ _))
      (Y t (Nat.le_max_left _ _) k le)
    exact ⟨z.toNat,by omega,by unfold P; simpa only [Int.toNat_of_nonneg lo] using h⟩
  · exact fun k l z u v => disj k l _ u v

theorem no_infinite :
    ¬ (∃ d : Nat → Int → Vertex,
      (∀ i z, Edge (d i z) (d i (z+1))) ∧
      (∀ i j x y, d i x = d j y → i = j ∧ x = y)) := by
  rintro ⟨d,h,inj⟩
  let f := fun (i n : Nat) => d i n
  let g := fun (n : Nat) => d 0 (-(n : Int)-1)
  apply no_mixed f g
  · intro i
    constructor
    · intro k l e
      have := (inj i i k l e).2
      omega
    · intro n
      exact h i n
  · constructor
    · intro k l e
      have := (inj 0 0 (-(k : Int)-1) (-(l : Int)-1) e).2
      omega
    · intro n
      change Edge (g (n+1)) (g n)
      unfold g
      have e := h 0 (-((n+1 : Nat) : Int)-1)
      rw [show -((n+1 : Nat) : Int)-1+1 = -(n : Int)-1 by omega] at e
      exact e
  · rintro i x ⟨n,rfl⟩ ⟨m,e⟩
    have := (inj 0 i (-(m : Int)-1) n e).2
    omega
  · rintro k l x ⟨m,rfl⟩ ⟨n,e⟩
    exact (inj l k n m e).1.symm

end Cylinder
