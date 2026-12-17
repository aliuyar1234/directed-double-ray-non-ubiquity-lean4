import Cylinder.Segments
import Cylinder.Lines

namespace Cylinder

open Vertex

/-- Seam marks, ordered from the remote negative tail to the remote positive tail. -/
def joint (n : Nat) (a z : Int) : Mark :=
  if z ≤ 0 then ⟨n+(-z).toNat+1,⟨false,n,a⟩⟩
  else ⟨n+z.toNat,⟨true,n,n-a⟩⟩

def slab (n : Nat) (z : Int) : Nat := n + z.natAbs

def corridor (n : Nat) (a z : Int) : Cell → Prop :=
  if z < 0 then Col (width (slab n z)) n a
  else if z = 0 then Turn (width (slab n z)) n a
  else Row (width (slab n z)) n (n-a)

def part (n : Nat) (a z : Int) := Zone (slab n z) (corridor n a z) (joint n a z)

variable {n : Nat} {a b z w : Int}

theorem bit (hn : even n = true) (ha : 0 ≤ a ∧ a ≤ (n:Int)) (z : Int) :
    PathBit (slab n z) (corridor n a z) (joint n a z) (joint n a (z+1)) := by
  rcases Int.lt_trichotomy z 0 with l|e|g
  · have u : z+1 ≤ 0 := by omega
    have v : z ≤ 0 := by omega
    simp only [corridor,l,ite_true,joint,v,u]
    rw [show n+(-z).toNat+1 = slab n z+1 by unfold slab; omega,
        show n+(-(z+1)).toNat+1 = slab n z by unfold slab; omega]
    apply straight_neg
    unfold width slab
    omega
  · subst z
    simpa [slab,corridor,joint] using curved hn ha
  · have u : ¬z+1 ≤ 0 := by omega
    have v : ¬z ≤ 0 := by omega
    have h : ¬z < 0 := by omega
    have e : z ≠ 0 := by omega
    simp only [corridor,h,e,ite_false,joint,v,u]
    rw [show n+z.toNat = slab n z by unfold slab; omega,
        show n+(z+1).toNat = slab n z+1 by unfold slab; omega]
    apply straight_pos
    unfold width slab
    omega

theorem joint_inj (eq : joint n a z = joint n b w) : a = b ∧ z = w := by
  unfold joint at eq
  split at eq <;> split at eq <;> simp at eq <;> omega

theorem corridor_inj (ha : 0 ≤ a ∧ a ≤ (n:Int)) (hb : 0 ≤ b ∧ b ≤ (n:Int))
    (eq : slab n z = slab n w) {p : Cell}
    (u : corridor n a z p) (v : corridor n b w p) : a = b ∧ z = w := by
  have absEq : z.natAbs = w.natAbs := by unfold slab at eq; omega
  have pos := width_pos (slab n w)
  have size : (n:Int) < width (slab n w) := by unfold width slab; omega
  have la : Lane (width (slab n w)) a := by unfold Lane; omega
  have lb : Lane (width (slab n w)) b := by unfold Lane; omega
  have ra : Lane (width (slab n w)) (n-a) := by unfold Lane; omega
  have rb : Lane (width (slab n w)) (n-b) := by unfold Lane; omega
  unfold corridor at u v
  rw [eq] at u
  split at u
  next =>
    split at v
    next => exact ⟨col_unique pos la lb u v,by omega⟩
    next =>
      split at v
      next => omega
      next => exact False.elim (row_col pos rb la v u)
  next =>
    split at u
    next =>
      have ew : w = 0 := by omega
      subst w
      simp only [Int.lt_irrefl,ite_false,ite_true] at v
      exact ⟨turn_unique (by omega) rfl ha hb u v,by omega⟩
    next =>
      split at v
      next => exact False.elim (row_col pos ra lb u v)
      next =>
        split at v
        next => omega
        next =>
          have := row_unique pos ra rb u v
          omega

theorem part_inj (ha : 0 ≤ a ∧ a ≤ (n:Int)) (hb : 0 ≤ b ∧ b ≤ (n:Int))
    {x : Vertex} (u : part n a z x) (v : part n b w x) : a = b ∧ z = w := by
  rcases u with u|⟨p,u,h⟩ <;> rcases v with v|⟨q,v,g⟩
  · exact joint_inj (Vertex.seam.inj (u.symm.trans v))
  · have := u.symm.trans v; contradiction
  · have := u.symm.trans v; contradiction
  · obtain ⟨e,rfl⟩ := Vertex.grid.inj (u.symm.trans v)
    exact corridor_inj ha hb e h g

def assembled (hn : even n = true) (ha : 0 ≤ a ∧ a ≤ (n:Int)) : Chain Edge where
  mark z := seam (joint n a z)
  zone z := part n a z
  atMark _ := .inl rfl
  separate _ _ _ u v := (part_inj ha ha u v).2
  segment := bit hn ha

theorem finite_packs (k : Nat) :
    ∃ d : Fin k → Int → Vertex,
      (∀ i z, Edge (d i z) (d i (z+1))) ∧
      (∀ i j x y, d i x = d j y → i = j ∧ x = y) := by
  let n := k+k
  have hn : even n = true := by simp [even,n]; omega
  have good (i : Fin k) : 0 ≤ (i.val:Int) ∧ (i.val:Int) ≤ (n:Int) := by
    unfold n
    omega
  obtain ⟨f,w⟩ := Classical.skolem.mp (fun i : Fin k => (assembled hn (good i)).line)
  refine ⟨f,fun i => (w i).1,?_⟩
  intro i j x y eq
  obtain ⟨z,u⟩ := (w i).2.2 x
  obtain ⟨v,h⟩ := (w j).2.2 y
  have same := (part_inj (good i) (good j) (z:=z) (w:=v) u (eq.symm ▸ h)).1
  have e : i = j := Fin.ext (Int.ofNat_inj.mp same)
  subst j
  exact ⟨rfl,(w i).2.1 _ _ eq⟩

end Cylinder
