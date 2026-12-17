import Cylinder.Walk

/-! Gluing finite walks in successive disjoint sets into a directed line. -/
namespace Cylinder

variable {α : Type} {E : α → α → Prop} {U : α → Prop} {a b : α}

structure Simple (E : α → α → Prop) (U : α → Prop) (a b : α) where
  len : Nat
  atN : Nat → α
  head : atN 0 = a
  last : atN len = b
  mem : ∀ i, i ≤ len → U (atN i)
  next : ∀ i, i < len → E (atN i) (atN (i+1))
  unique : ∀ i j, i ≤ len → j ≤ len → atN i = atN j → i = j

theorem simplify_walk (h : Walk E U a b) : Nonempty (Simple E U a b) := by
  classical
  induction h with
  | @stop a m =>
    exact ⟨⟨0,fun _ => a,rfl,rfl,fun _ _ => m,by intro i h; omega,by intro i j u v _; omega⟩⟩
  | @step a b c m e _ ih =>
    obtain ⟨p⟩ := ih
    by_cases q : ∃ k, k ≤ p.len ∧ p.atN k = a
    · obtain ⟨k,l,eq⟩ := q
      refine ⟨⟨p.len-k,fun i => p.atN (k+i),eq,?_,?_,?_,?_⟩⟩
      · change p.atN (k+(p.len-k)) = c
        rw [show k+(p.len-k) = p.len by omega]
        exact p.last
      · intro i g
        exact p.mem _ (by omega)
      · intro i g
        exact p.next (k+i) (by omega)
      · intro i j il jl v
        have := p.unique (k+i) (k+j) (by omega) (by omega) v
        omega
    · let f : Nat → α := fun n => match n with
        | 0 => a
        | i+1 => p.atN i
      refine ⟨⟨p.len+1,f,rfl,p.last,?_,?_,?_⟩⟩
      · rintro (_|i) l
        · exact m
        · exact p.mem i (by omega)
      · rintro (_|i) l
        · change E a (p.atN 0)
          rw [p.head]
          exact e
        · exact p.next i (by omega)
      · rintro (_|i) (_|j) il jl v
        · rfl
        · exact False.elim (q ⟨j,by omega,v.symm⟩)
        · exact False.elim (q ⟨i,by omega,v⟩)
        · exact congrArg Nat.succ (p.unique i j (by omega) (by omega) v)

theorem order_chain (R : α → α → Prop) (t : ∀ x y z, R x y → R y z → R x z)
    (f : Int → α) (h : ∀ z, R (f z) (f (z+1))) (x y : Int) (l : x < y) : R (f x) (f y) := by
  have v (n : Nat) : R (f x) (f (x+n+1)) := by
    induction n with
    | zero => simpa using h x
    | succ n ih =>
      have u := t _ _ _ ih (h (x+n+1))
      rw [show x+((n+1 : Nat):Int)+1 = x+n+1+1 by omega]
      exact u
  have u := v (y-x-1).toNat
  rw [show x+((y-x-1).toNat : Int)+1 = y by omega] at u
  exact u

def iterateFrom (f : α → α) (a : α) : Nat → α
  | 0 => a
  | n+1 => f (iterateFrom f a n)

theorem line_of_steps (x : α) (R : α → α → Prop)
    (irr : ∀ y, ¬ R y y) (trans : ∀ u v w, R u v → R v w → R u w)
    (succ : ∀ u, ∃ v, R u v ∧ E u v) (pred : ∀ v, ∃ u, R u v ∧ E u v) :
    ∃ f : Int → α, (∀ z, E (f z) (f (z+1))) ∧ (∀ i j, f i = f j → i = j) := by
  obtain ⟨s,hs⟩ := Classical.skolem.mp succ
  obtain ⟨p,hp⟩ := Classical.skolem.mp pred
  let f : Int → α
    | .ofNat n => iterateFrom s x n
    | .negSucc n => iterateFrom p x (n+1)
  have both (z : Int) : R (f z) (f (z+1)) ∧ E (f z) (f (z+1)) := by
    cases z with
    | ofNat n =>
      rw [show Int.ofNat n + 1 = Int.ofNat (n+1) by rfl]
      exact hs (iterateFrom s x n)
    | negSucc n =>
      cases n with
      | zero => exact hp x
      | succ n =>
        rw [show Int.negSucc (n+1) + 1 = Int.negSucc n by omega]
        exact hp (iterateFrom p x (n+1))
  refine ⟨f,fun z => (both z).2,?_⟩
  intro i j eq
  have str := order_chain R trans f (fun z => (both z).1)
  rcases Int.lt_trichotomy i j with l|l|l
  · have := str i j l
    rw [eq] at this
    exact False.elim (irr _ this)
  · exact l
  · have := str j i l
    rw [eq] at this
    exact False.elim (irr _ this)

structure Chain (E : α → α → Prop) where
  mark : Int → α
  zone : Int → α → Prop
  atMark : ∀ z, zone z (mark z)
  separate : ∀ i j x, zone i x → zone j x → i = j
  segment : ∀ z, Walk E (fun x => zone z x ∨ x = mark (z+1)) (mark z) (mark (z+1))

namespace Chain
variable (C : Chain E)

theorem line :
    ∃ f : Int → α, (∀ z, E (f z) (f (z+1))) ∧
      (∀ i j, f i = f j → i = j) ∧ (∀ n, ∃ z, C.zone z (f n)) := by
  let p := fun z => Classical.choice (simplify_walk (C.segment z))
  have pos (z : Int) : 0 < (p z).len := by
    by_cases l : (p z).len = 0
    · have h := (p z).last
      rw [l,(p z).head] at h
      have := C.separate z (z+1) _ (C.atMark z) (by rw [h]; exact C.atMark _)
      omega
    · omega
  let A := {x : Int × Nat // x.2 < (p x.1).len}
  let val : A → α := fun x => (p x.val.1).atN x.val.2
  have mem (x : A) : C.zone x.val.1 (val x) := by
    obtain ⟨⟨z,k⟩,l⟩ := x
    change k < (p z).len at l
    rcases (p z).mem k (Nat.le_of_lt l) with u|u
    · exact u
    · have := (p z).unique k (p z).len (Nat.le_of_lt l) (Nat.le_refl _) (u.trans (p z).last.symm)
      omega
  have inj (x y : A) (eq : val x = val y) : x = y := by
    have same := C.separate _ _ _ (mem x) (eq.symm ▸ mem y)
    obtain ⟨⟨i,k⟩,h⟩ := x
    obtain ⟨⟨j,l⟩,g⟩ := y
    change i = j at same
    subst j
    have := (p i).unique k l (Nat.le_of_lt h) (Nat.le_of_lt g) eq
    subst l
    rfl
  let R : A → A → Prop := fun x y =>
    x.val.1 < y.val.1 ∨ (x.val.1 = y.val.1 ∧ x.val.2 < y.val.2)
  let F : A → A → Prop := fun x y => E (val x) (val y)
  have succ (x : A) : ∃ y, R x y ∧ F x y := by
    obtain ⟨⟨z,k⟩,l⟩ := x
    change k < (p z).len at l
    have e := (p z).next k l
    by_cases h : k+1 < (p z).len
    · exact ⟨⟨(z,k+1),h⟩,.inr ⟨rfl,Nat.lt_succ_self _⟩,e⟩
    · refine ⟨⟨(z+1,0),pos _⟩,.inl (show z < z+1 by omega),?_⟩
      change E ((p z).atN k) ((p (z+1)).atN 0)
      rw [show k+1 = (p z).len by omega,(p z).last] at e
      rw [(p (z+1)).head]
      exact e
  have pred (y : A) : ∃ x, R x y ∧ F x y := by
    obtain ⟨⟨z,k⟩,l⟩ := y
    change k < (p z).len at l
    cases k with
    | succ k =>
      have h : k < (p z).len := by omega
      exact ⟨⟨(z,k),h⟩,.inr ⟨rfl,Nat.lt_succ_self _⟩,(p z).next k h⟩
    | zero =>
      let k := (p (z-1)).len-1
      have h : k < (p (z-1)).len := by have := pos (z-1); unfold k; omega
      refine ⟨⟨(z-1,k),h⟩,.inl (show z-1 < z by omega),?_⟩
      change E ((p (z-1)).atN k) ((p z).atN 0)
      have e := (p (z-1)).next k h
      rw [show k+1 = (p (z-1)).len by unfold k at *; omega,(p (z-1)).last] at e
      have u := ((p z).head).trans (congrArg C.mark (Int.sub_add_cancel z 1).symm)
      rw [u]
      exact e
  obtain ⟨f,h,g⟩ := line_of_steps ⟨(0,0),pos 0⟩ R
    (by intro x; unfold R; omega) (by intro x y z u v; unfold R at *; omega) succ pred
  exact ⟨fun z => val (f z),h,fun i j e => g _ _ (inj _ _ e),fun z => ⟨_,mem (f z)⟩⟩

end Chain
end Cylinder
