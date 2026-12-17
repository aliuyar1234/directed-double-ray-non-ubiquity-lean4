import Cylinder.Connections

namespace Cylinder

/-- An elementary coding suffices both for countability and for a
    finite bound on the set of possible neighbours of any vertex. -/
def pairN (a b : Nat) : Nat := (a+b)*(a+b)+a

theorem pairN_le {a b c d : Nat} (h : a ≤ c) (k : b ≤ d) : pairN a b ≤ pairN c d :=
  Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add h k) (Nat.add_le_add h k)) h

theorem pairN_lt {a b c d : Nat} (h : a+b < c+d) : pairN a b < pairN c d := by
  have v := Nat.mul_le_mul (show a+b+1 ≤ c+d from h) (show a+b+1 ≤ c+d from h)
  rw [Nat.succ_mul,Nat.mul_succ] at v
  unfold pairN
  omega

theorem pairN_inj {a b c d : Nat} (h : pairN a b = pairN c d) : a = c ∧ b = d := by
  have l : ¬ a+b < c+d := fun g => (Nat.ne_of_lt (pairN_lt g)) h
  have r : ¬ c+d < a+b := fun g => (Nat.ne_of_lt (pairN_lt g)) h.symm
  have e : a+b = c+d := by omega
  unfold pairN at h
  rw [e] at h
  omega

def intKey (x : Int) : Nat := if x < 0 then 2*x.natAbs+1 else 2*x.natAbs

theorem intKey_inj {x y : Int} (e : intKey x = intKey y) : x = y := by
  unfold intKey at e
  split at e <;> split at e <;> omega

def code : Vertex → Nat
  | .seam x => pairN x.level (pairN (if x.port.pos then 1 else 0)
      (pairN (intKey x.port.g) (intKey x.port.a)))
  | .grid t z => pairN t (pairN 2 (pairN (intKey z.x) (intKey z.y)))

theorem code_inj (x y : Vertex) (e : code x = code y) : x = y := by
  cases x <;> cases y <;> simp only [code] at e
  · rename_i u v
    obtain ⟨l,h⟩ := pairN_inj e
    obtain ⟨r,g⟩ := pairN_inj h
    obtain ⟨a,b⟩ := pairN_inj g
    cases u with
    | mk m p =>
      cases v with
      | mk n q =>
        cases p; cases q
        simp only at l r a b
        have := intKey_inj a
        have := intKey_inj b
        split at r <;> split at r <;> simp_all
  · have := (pairN_inj (pairN_inj e).2).1
    split at this <;> omega
  · have := (pairN_inj (pairN_inj e).2).1
    split at this <;> omega
  · rename_i _ c _ d
    obtain ⟨l,h⟩ := pairN_inj e
    obtain ⟨a,b⟩ := pairN_inj (pairN_inj h).2
    have ax := intKey_inj a
    have byEq := intKey_inj b
    cases c; cases d
    simp_all

def localBound (n : Nat) : Nat :=
  let b := 2*(width n * width n).toNat
  pairN n (pairN 2 (pairN b b))

theorem code_bound (n : Nat) (x : Vertex) (v : Valid x) (le : height x ≤ n) :
    code x ≤ localBound n := by
  have big : width (height x) ≤ width n := by unfold width; omega
  have pos := wide n
  have lo : width n ≤ width n * width n := by
    have h := Int.mul_le_mul_of_nonneg_left (show 1 ≤ width n by omega) (show 0 ≤ width n by omega)
    rw [Int.mul_one] at h
    exact h
  have top : width (height x) * width (height x) ≤ width n * width n := by
    have p := wide (height x)
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left big (by omega))
      (Int.mul_le_mul_of_nonneg_right big (by omega))
  cases x with
  | seam a =>
    change a.level ≤ n at le
    change width a.level ≤ width n at big
    change Fit _ _ at v
    unfold Fit at v
    apply pairN_le le
    apply pairN_le (by split <;> omega)
    apply pairN_le <;> unfold intKey <;> split <;> omega
  | grid t z =>
    change t ≤ n at le
    change width t * width t ≤ width n * width n at top
    change GridOK t z at v
    unfold GridOK at v
    apply pairN_le le
    apply pairN_le (Nat.le_refl _)
    apply pairN_le <;> unfold intKey <;> split <;> omega

theorem piece_level {t : Nat} {x y : Vertex} (h : Piece t x y) :
    height y ≤ height x + 1 ∧ height x ≤ height y + 1 := by
  cases h <;> simp only [height,enterMark,exitMark] <;> try split <;> omega
  omega

theorem around (x : Vertex) :
    ∃ B, ∀ y, Edge x y ∨ Edge y x → code y ≤ B := by
  refine ⟨localBound (height x + 1),?_⟩
  intro y h
  rcases h with e|e
  · apply code_bound _ y (edge_valid e).2
    obtain ⟨t,h⟩ := e
    split at h
    · exact (piece_level h).1
    · exact (piece_level h).2
  · apply code_bound _ y (edge_valid e).1
    obtain ⟨t,h⟩ := e
    split at h
    · exact (piece_level h).2
    · exact (piece_level h).1

end Cylinder
