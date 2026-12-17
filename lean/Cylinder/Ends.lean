import Cylinder.Connections
import Cylinder.Lines

/-! The example has a single directed end. The paths witnessing the
    comparison of the two ends of any arms live in separate finite windows. -/
namespace Cylinder

theorem min_witness {P : Nat → Prop} (h : ∃ n, P n) : ∃ n, P n ∧ ∀ l, P l → n ≤ l := by
  obtain ⟨n,h⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases v : ∃ k, k < n ∧ P k
    · obtain ⟨k,lt,hk⟩ := v
      exact ih k lt hk
    · refine ⟨n,h,?_⟩
      intro l u
      have : ¬ l < n := fun e => v ⟨l,e,u⟩
      omega

def Connector (f g : Nat → Vertex) (n : Nat) (p : Nat → Vertex) : Prop :=
  Image f (p 0) ∧ Image g (p n) ∧
  (∀ i, i < n → Edge (p i) (p (i+1))) ∧
  (∀ i j, i ≤ n → j ≤ n → p i = p j → i = j) ∧
  ∀ i, 0 < i → i < n → ¬ Image f (p i) ∧ ¬ Image g (p i)

theorem trim {f g : Nat → Vertex} {a b : Vertex} {U : Vertex → Prop}
    (W : Walk Edge U a b) (ha : Image f a) (hb : Image g b) :
    ∃ (n : Nat) (p : Nat → Vertex), Connector f g n p ∧ ∀ k, k ≤ n → U (p k) := by
  obtain ⟨s⟩ := simplify_walk W
  let P := fun n => ∃ k, k+n ≤ s.len ∧ Image f (s.atN k) ∧ Image g (s.atN (k+n))
  have ok : P s.len := by
    refine ⟨0,by omega,?_,?_⟩
    · rwa [s.head]
    · rwa [Nat.zero_add,s.last]
  obtain ⟨n,⟨k,m,u,v⟩,minimal⟩ := min_witness (P:=P) ⟨_,ok⟩
  refine ⟨n,fun i => s.atN (k+i),⟨u,v,?_,?_,?_⟩,?_⟩
  · intro i l
    exact s.next _ (by omega)
  · intro i j x y e
    have := s.unique (k+i) (k+j) (by omega) (by omega) e
    omega
  · intro i l r
    constructor
    · intro z
      have le := minimal (n-i) ⟨k+i,by omega,z,by rw [show k+i+(n-i)=k+n by omega]; exact v⟩
      omega
    · intro z
      have le := minimal i ⟨k,by omega,u,z⟩
      omega
  · intro i l
    exact s.mem _ (by omega)

theorem one_end {d e : Bool} {f g : Nat → Vertex} (A : Arm d f) (B : Arm e g) :
    ∃ (len : Nat → Nat) (p : Nat → Nat → Vertex),
      (∀ n, Connector f g (len n) (p n)) ∧
      (∀ n m i j, i ≤ len n → j ≤ len m → p n i = p m j → n = m) := by
  obtain ⟨a,u⟩ := arm_port A
  obtain ⟨b,v⟩ := arm_port B
  let t := fun n => max a b + 3*n
  have all (n : Nat) : ∃ (x : Nat × (Nat → Vertex)),
      Connector f g x.1 x.2 ∧ ∀ k, k ≤ x.1 → BandWindow (t n) (x.2 k) := by
    obtain ⟨p,hp,w⟩ := u (t n) (by unfold t; omega)
    obtain ⟨q,hq,y⟩ := v (t n) (by unfold t; omega)
    obtain ⟨l,path,r,s⟩ := trim (across_all hp hq) w y
    exact ⟨(l,path),r,s⟩
  obtain ⟨F,H⟩ := Classical.skolem.mp all
  refine ⟨fun n => (F n).1,fun n => (F n).2,fun n => (H n).1,?_⟩
  intro n m i j l r eq
  have x := (H n).2 i l
  have y := (H m).2 j r
  change (F n).2 i = (F m).2 j at eq
  rw [eq] at x
  unfold BandWindow t at x y
  omega

end Cylinder
