import Cylinder.Graph

namespace Cylinder

/-- A property holds for arbitrarily large natural numbers. -/
def Often (P : Nat → Prop) : Prop := ∀ n, ∃ k, n ≤ k ∧ P k

theorem Often.imp {P Q : Nat → Prop} (h : Often P) (f : ∀ k, P k → Q k) : Often Q := by
  intro n
  obtain ⟨k,g,p⟩ := h n
  exact ⟨k,g,f k p⟩

theorem often_or {P Q : Nat → Prop} (h : Often (fun k => P k ∨ Q k)) : Often P ∨ Often Q := by
  classical
  by_cases e : Often P
  · exact .inl e
  · unfold Often at e
    simp only [Classical.not_forall, not_exists, not_and] at e
    obtain ⟨n,f⟩ := e
    right
    intro m
    obtain ⟨k,g,d⟩ := h (max m n)
    exact ⟨k,by omega,d.resolve_left (f k (by omega))⟩

theorem often_bound {P : Nat → Nat → Prop} (n : Nat)
    (h : Often (fun k => ∃ a : Nat, a ≤ n ∧ P k a)) :
    ∃ a, a ≤ n ∧ Often (fun k => P k a) := by
  induction n with
  | zero =>
    refine ⟨0,by omega,h.imp ?_⟩
    rintro k ⟨a,m,p⟩
    have e : a = 0 := by omega
    exact e ▸ p
  | succ n ih =>
    have u : Often (fun k => P k (n+1) ∨ ∃ a : Nat, a ≤ n ∧ P k a) := by
      apply h.imp
      rintro k ⟨a,m,p⟩
      by_cases e : a = n+1
      · exact .inl (e ▸ p)
      · exact .inr ⟨a,by omega,p⟩
    rcases often_or u with g|g
    · exact ⟨n+1,by omega,g⟩
    · obtain ⟨a,l,d⟩ := ih g
      exact ⟨a,by omega,d⟩

theorem often_int {P : Nat → Int → Prop} (n : Int)
    (h : Often (fun k => ∃ a : Int, 0 ≤ a ∧ a ≤ n ∧ P k a)) :
    ∃ a, 0 ≤ a ∧ a ≤ n ∧ Often (fun k => P k a) := by
  have v : Often (fun k => ∃ a : Nat, a ≤ n.toNat ∧ P k a) := by
    apply h.imp
    rintro k ⟨a,l,w,p⟩
    exact ⟨a.toNat,by omega,by simpa only [Int.toNat_of_nonneg l] using p⟩
  obtain ⟨a,e,g⟩ := often_bound (P:=fun k a => P k a) _ v
  obtain ⟨_,_,b,l,w,_⟩ := h 0
  exact ⟨a,by omega,by omega,g⟩

theorem often_never {α : Type} {f : Nat → α} (inj : ∀ i j, f i = f j → i = j)
    {x : α} (h : Often (fun k => f k = x)) : False := by
  obtain ⟨i,_,h₁⟩ := h 0
  obtain ⟨j,l,h₂⟩ := h (i+1)
  have := inj i j (h₁.trans h₂.symm)
  omega

open Vertex

def Arm (forward : Bool) (f : Nat → Vertex) : Prop :=
  (∀ i j, f i = f j → i = j) ∧
  ∀ n, if forward then Edge (f n) (f (n+1)) else Edge (f (n+1)) (f n)

def Image (f : Nat → Vertex) (x : Vertex) : Prop := ∃ k, f k = x

variable {forward : Bool} {f : Nat → Vertex}

theorem arm_valid (A : Arm forward f) (n : Nat) : Valid (f n) := by
  have h := A.2 n
  split at h
  · exact (edge_valid h).1
  · exact (edge_valid h).2

theorem arm_no_cell (A : Arm forward f) (t : Nat)
    (h : Often (fun k => ∃ p, f k = grid t p)) : False := by
  let B := width t * width t
  have g : Often (fun k => ∃ x, 0 ≤ x ∧ x ≤ B ∧
      ∃ y, 0 ≤ y ∧ y ≤ B ∧ f k = grid t ⟨x,y⟩) := by
    apply h.imp
    rintro k ⟨⟨x,y⟩,e⟩
    have u := arm_valid A k
    rw [e] at u
    change 0 ≤ x ∧ x < B ∧ 0 < y ∧ y < B at u
    exact ⟨x,by omega,by omega,y,by omega,by omega,e⟩
  obtain ⟨x,_,_,h₁⟩ := often_int B g
  obtain ⟨y,_,_,h₂⟩ := often_int B h₁
  exact often_never A.1 h₂

theorem arm_seams (A : Arm forward f) : Often (fun k => ∃ x, f k = seam x) := by
  classical
  apply Classical.byContradiction
  intro h
  unfold Often at h
  simp only [Classical.not_forall,not_exists,not_and] at h
  obtain ⟨n,h⟩ := h
  have cell (k : Nat) (nk : n ≤ k) : ∃ t p, f k = grid t p := by
    cases e : f k with
    | seam x => exact False.elim (h k nk x e)
    | grid t p => exact ⟨t,p,rfl⟩
  obtain ⟨t,p,v⟩ := cell n (Nat.le_refl _)
  have fixed (k : Nat) (nk : n ≤ k) : ∃ q, f k = grid t q := by
    induction nk with
    | refl => exact ⟨p,v⟩
    | @step k le ih =>
      obtain ⟨q,g⟩ := ih
      obtain ⟨s,w,e⟩ := cell (k+1) (Nat.le.step le)
      have u := A.2 k
      rw [g,e] at u
      have st : s = t := by
        split at u
        · exact (grid_same u).symm
        · exact grid_same u
      exact ⟨w,st ▸ e⟩
  exact arm_no_cell A t (fun m => ⟨max m n,by omega,fixed _ (by omega)⟩)

theorem arm_unbounded (A : Arm forward f) (n B : Nat) :
    ∃ k x, n ≤ k ∧ B < x.level ∧ f k = seam x := by
  classical
  apply Classical.byContradiction
  intro h
  simp only [not_exists,not_and] at h
  have g : Often (fun k => ∃ t, t ≤ B ∧ ∃ p, f k = seam ⟨t,p⟩) := by
    intro m
    obtain ⟨k,l,⟨t,p⟩,e⟩ := arm_seams A (max m n)
    have no : ¬ B < t := fun lt => h k ⟨t,p⟩ (by omega) lt e
    exact ⟨k,by omega,t,by omega,p,e⟩
  obtain ⟨t,_,g⟩ := often_bound B g
  have r : Often (fun k => ∃ i, 0 ≤ i ∧ i ≤ width t ∧
      ∃ a, 0 ≤ a ∧ a ≤ i ∧ ∃ sign, f k = seam ⟨t,⟨sign,i,a⟩⟩) := by
    apply g.imp
    rintro k ⟨⟨b,i,a⟩,e⟩
    have u := arm_valid A k
    rw [e] at u
    change 0 ≤ a ∧ a ≤ i ∧ i < width t at u
    exact ⟨i,by omega,by omega,a,by omega,by omega,b,e⟩
  obtain ⟨i,_,_,g⟩ := often_int _ r
  obtain ⟨a,_,_,g⟩ := often_int _ g
  have b : Often (fun k => f k = seam ⟨t,⟨true,i,a⟩⟩ ∨ f k = seam ⟨t,⟨false,i,a⟩⟩) := by
    apply g.imp
    rintro k ⟨s,e⟩
    cases s
    · exact .inr e
    · exact .inl e
  rcases often_or b with l|l <;> exact often_never A.1 l

end Cylinder
