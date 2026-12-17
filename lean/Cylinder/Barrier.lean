import Cylinder.Boundary

namespace Cylinder

/-- If the occupied groups differed, all reachable marks from the left
    would lie here. There are no marks to the right of the middle seam. -/
def Region (t : Nat) (i j : Int) (x : Mark) : Prop :=
  x.level ≤ t ∨ (x.level = t+1 ∧ Sector (even t) i j x.port)

variable {U V : Vertex → Prop} {t : Nat} {x y : Mark} {i j : Int}

theorem middle (S : Separate U V) (G : Locked V t i) (H : Locked V (t+1) j)
    (w : Jump U x y) (a : x.level = t+1) (b : y.level = t+1)
    (v : Sector (even t) i j x.port) : Sector (even t) i j y.port := by
  obtain ⟨k,X⟩ := w
  obtain ⟨ex,ey,L⟩ := shape X
  cases h : x.port.pos <;> cases f : y.port.pos <;> simp [h,f] at ex ey
  · omega
  · have eq : k = t := by omega
    subst k
    exact left_excursion S G L h f v
  · have eq : k = t+1 := by omega
    rw [eq] at L
    exact right_excursion S H L h f v
  · omega

theorem stays (S : Separate U V) (G : Locked V t i) (H : Locked V (t+1) j)
    (neq : i ≠ j) (w : Jump U x y) (r : Region t i j x) : Region t i j y := by
  by_cases ly : y.level ≤ t
  · exact .inl ly
  obtain ⟨k,X⟩ := w
  have ran := jump_range X
  rcases r with lx|⟨lx,s⟩
  · have eq : k = t := by omega
    subst k
    obtain ⟨a,b,L⟩ := shape_up X (by omega) (by omega)
    have e := force_link S G L a b
    exact .inr ⟨by omega,initial_sector _ neq b e.2.1⟩
  · by_cases eq : y.level = t+1
    · exact .inr ⟨eq,middle S G H ⟨k,X⟩ lx eq s⟩
    have e : k = t+1 := by omega
    subst k
    obtain ⟨a,b,L⟩ := shape_up X (by omega) (by omega)
    have g := force_link S H L a b
    exact False.elim (final_sector _ a g.1 s)

theorem barrier (S : Separate U V) (G : Locked V t i) (H : Locked V (t+1) j)
    (w : Travel U x y) (a : x.level ≤ t) (b : t+1 < y.level) : i = j := by
  apply Classical.byContradiction
  intro neq
  have closed {l r : Mark} (Z : Travel U l r) (u : Region t i j l) : Region t i j r := by
    induction Z with
    | stop => exact u
    | step _ e _ ih => exact ih (stays S G H neq e u)
  have := closed w (.inl a)
  unfold Region at this
  omega

theorem crosses_two {f : Nat → Vertex} (A : Arm true f) :
    ∃ B, ∀ t, B ≤ t → ∃ x y, x.level ≤ t ∧ t+1 < y.level ∧ Travel (Image f) x y := by
  obtain ⟨n,a,_,_,e⟩ := arm_unbounded A 0 0
  refine ⟨a.level,?_⟩
  intro t le
  obtain ⟨k,b,nk,lt,g⟩ := arm_unbounded A n (t+1)
  refine ⟨a,b,le,lt,compress ?_⟩
  rw [← e,← g]
  exact arm_segment A nk

/-- A single positive arm disjoint from a negative arm forces a fixed
    finite group from some strip onwards. -/
theorem stable {f g : Nat → Vertex} (A : Arm true f) (B : Arm false g)
    (sep : Separate (Image f) (Image g)) :
    ∃ i N, ∀ t, N ≤ t → Locked (Image g) t i := by
  obtain ⟨l,u⟩ := arm_up A
  obtain ⟨r,v⟩ := arm_down B
  obtain ⟨d,w⟩ := crosses_two A
  let N := max l (max r d)
  have cover (t : Nat) (h : N ≤ t) : ∃ i, Locked (Image g) t i :=
    lock_exists sep (u t (by unfold N at h; omega)) (v t (by unfold N at h; omega))
  obtain ⟨i,X⟩ := cover N (Nat.le_refl _)
  refine ⟨i,N,?_⟩
  intro t le
  induction le with
  | refl => exact X
  | @step t nt ih =>
    obtain ⟨j,Y⟩ := cover (t+1) (Nat.le.step nt)
    obtain ⟨_,_,a,b,Z⟩ := w t (Nat.le_trans (show d ≤ N by unfold N; omega) nt)
    have eq := barrier sep ih Y Z a b
    exact eq.symm ▸ Y

end Cylinder
