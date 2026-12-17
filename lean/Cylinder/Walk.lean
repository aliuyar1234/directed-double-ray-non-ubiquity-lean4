import Std

/-! Finite walks with a specified support, and a discrete crossing argument. -/
namespace Cylinder

universe u v
variable {α : Type u} {β : Type v}

inductive Walk (E : α → α → Prop) (U : α → Prop) : α → α → Prop where
  | stop {x : α} (mem : U x) : Walk E U x x
  | step {x y z : α} (mem : U x) (edge : E x y) (rest : Walk E U y z) : Walk E U x z

namespace Walk
variable {E : α → α → Prop} {U : α → Prop} {x y z : α}

theorem first (h : Walk E U x y) : U x := by cases h <;> assumption

theorem last (h : Walk E U x y) : U y := by induction h <;> assumption

theorem join (h : Walk E U x y) (g : Walk E U y z) : Walk E U x z := by
  induction h with
  | stop => exact g
  | step m e _ ih => exact .step m e (ih g)

theorem snoc (h : Walk E U x y) (e : E y z) (m : U z) : Walk E U x z :=
  h.join (.step h.last e (.stop m))

theorem reverse {F : α → α → Prop} (h : Walk E U x y)
    (r : ∀ a b, E a b → F b a) : Walk F U y x := by
  induction h with
  | stop m => exact .stop m
  | step m e _ ih => exact ih.snoc (r _ _ e) m

theorem map {F : β → β → Prop} {V : β → Prop} (h : Walk E U x y) (f : α → β)
    (m : ∀ a, U a → V (f a)) (e : ∀ a b, U a → U b → E a b → F (f a) (f b)) :
    Walk F V (f x) (f y) := by
  induction h with
  | stop u => exact .stop (m _ u)
  | step u a g ih => exact .step (m _ u) (e _ _ u g.first a) ih

theorem grow {V : α → Prop} (h : Walk E U x y) (m : ∀ a, U a → V a) : Walk E V x y :=
  h.map id m (fun _ _ _ _ e => e)

end Walk

structure Cell where
  x : Int
  y : Int
  deriving DecidableEq, Repr

namespace Cell
def time (p : Cell) : Int := p.x + p.y

def unit (p q : Cell) : Prop :=
  (q.x = p.x + 1 ∧ q.y = p.y) ∨ (q.x = p.x ∧ q.y = p.y + 1)

def high (U : Cell → Prop) (p : Cell) : Prop :=
  ∀ q, U q → q.time = p.time → q.x ≤ p.x

def low (U : Cell → Prop) (p : Cell) : Prop :=
  ∀ q, U q → q.time = p.time → p.x ≤ q.x

variable {U V : Cell → Prop} {a b c d : Cell}

theorem mono (h : Walk unit U a b) : a.x ≤ b.x ∧ a.y ≤ b.y := by
  induction h with
  | stop => exact ⟨Int.le_refl _, Int.le_refl _⟩
  | step _ e _ ih => unfold unit at e; omega

theorem times (h : Walk unit U a b) : a.time ≤ b.time := by
  have := mono h
  unfold time
  omega

theorem suffix (h : Walk unit U a b) (t : Int) (l : a.time ≤ t) (r : t ≤ b.time) :
    ∃ p, p.time = t ∧ Walk unit U p b := by
  induction h with
  | stop u => exact ⟨_, Int.le_antisymm l r, .stop u⟩
  | @step x y z u e g ih =>
    by_cases h : x.time = t
    · exact ⟨_, h, .step u e g⟩
    · apply ih
      · unfold unit at e
        unfold time at *
        omega
      · exact r

theorem eq_axis {u v : Cell} (s : u.time = v.time) (a : u.x ≤ v.x) (b : v.x ≤ u.x) :
    u = v := by
  cases u; cases v
  simp [time] at *
  omega

theorem sweep (A : Walk unit U a b) (B : Walk unit V c d)
    (away : ∀ x, U x → V x → False) (same : a.time = c.time) (start : c.x ≤ a.x)
    (pEnd : b.time ≤ d.time → low V b) (qEnd : d.time ≤ b.time → high U d) :
    False := by
  induction A generalizing c with
  | @stop a ha =>
    have e := pEnd (by have := times B; omega) c B.first same.symm
    have eq := eq_axis same e start
    exact away _ ha (eq ▸ B.first)
  | @step a a' b ha e A ih =>
    cases B with
    | stop v =>
      have k := qEnd (by have := times (Walk.step ha e A); omega) a ha same
      have eq := eq_axis same k start
      exact away _ ha (eq ▸ v)
    | @step _ c' _ hc f B =>
      have neq : a ≠ c := fun eq => away _ ha (eq ▸ hc)
      have strict : c.x < a.x := by
        have h : ¬ a.x ≤ c.x := fun le => neq (eq_axis same le start)
        omega
      apply ih B
      · unfold time at *
        unfold unit at e f
        omega
      · unfold unit at e f
        omega
      · exact pEnd
      · exact qEnd

theorem crossing (A : Walk unit U a b) (B : Walk unit V c d)
    (away : ∀ x, U x → V x → False)
    (ad : a.time ≤ d.time) (cb : c.time ≤ b.time)
    (pStart : c.time ≤ a.time → high V a) (qStart : a.time ≤ c.time → low U c)
    (pEnd : b.time ≤ d.time → low V b) (qEnd : d.time ≤ b.time → high U d) :
    False := by
  rcases Int.le_total c.time a.time with hl|hl
  · obtain ⟨q,hq,B'⟩ := suffix B _ hl ad
    exact sweep A B' away hq.symm (pStart hl _ B'.first hq) pEnd qEnd
  · obtain ⟨p,hp,A'⟩ := suffix A _ hl cb
    exact sweep A' B away hp (qStart hl _ A'.first hp) pEnd qEnd

end Cell
end Cylinder
