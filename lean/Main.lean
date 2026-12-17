import Interface
import Cylinder

/-- The consistently directed double ray is not vertex-ubiquitous. -/
theorem directedDoubleRayCounterexample :
    ∃ (V : Type) (E : V → V → Prop),
      (∀ v : V, ¬ E v v) ∧
      (∀ n : Nat, ∃ d : Fin n → Int → V,
        (∀ i z, E (d i z) (d i (z+1))) ∧
        (∀ i j x y, d i x = d j y → i = j ∧ x = y)) ∧
      ¬ (∃ d : Nat → Int → V,
        (∀ i z, E (d i z) (d i (z+1))) ∧
        (∀ i j x y, d i x = d j y → i = j ∧ x = y)) :=
  ⟨Cylinder.Vertex, Cylinder.Edge, Cylinder.loopless, Cylinder.finite_packs, Cylinder.no_infinite⟩

example : DirectedDoubleRayCounterexample := directedDoubleRayCounterexample

#print axioms directedDoubleRayCounterexample

/-- A second formulation, with the host universe arbitrary. -/
theorem notUbiquitous.{u} :
    ¬ (∀ (V : Type u) (E : V → V → Prop),
      (∀ n : Nat, ∃ d : Fin n → Int → V,
        (∀ i x y, d i x = d i y → x = y) ∧
        (∀ i x y, y = x+1 → E (d i x) (d i y)) ∧
        (∀ i j, i ≠ j → ∀ x y, d i x ≠ d j y)) →
      (∃ d : Nat → Int → V,
        (∀ i x y, d i x = d i y → x = y) ∧
        (∀ i x y, y = x+1 → E (d i x) (d i y)) ∧
        (∀ i j, i ≠ j → ∀ x y, d i x ≠ d j y))) := by
  obtain ⟨V,E,_,packs,no⟩ := directedDoubleRayCounterexample
  intro positive
  apply no
  specialize positive (ULift.{u} V) (fun x y => E x.down y.down)
  have forcing : ∀ n : Nat, ∃ d : Fin n → Int → ULift.{u} V,
      (∀ i x y, d i x = d i y → x = y) ∧
      (∀ i x y, y = x+1 → E (d i x).down (d i y).down) ∧
      (∀ i j, i ≠ j → ∀ x y, d i x ≠ d j y) := by
    intro n
    obtain ⟨f,adj,inj⟩ := packs n
    refine ⟨fun i x => ULift.up (f i x),?_,?_,?_⟩
    · exact fun i x y h => (inj i i x y (congrArg ULift.down h)).2
    · rintro i x _ rfl
      exact adj i x
    · exact fun i j ne x y h => ne (inj i j x y (congrArg ULift.down h)).1
  obtain ⟨d,inj,adj,apart⟩ := positive forcing
  refine ⟨fun i z => (d i z).down,fun i z => adj i z _ rfl,?_⟩
  intro i j x y h
  have eq : d i x = d j y := congrArg ULift.up h
  by_cases e : i = j
  · subst j
    exact ⟨rfl,inj i x y eq⟩
  · exact False.elim (apart i j e x y eq)

universe u
example : NotUbiquitous.{u} := notUbiquitous.{u}

#print axioms notUbiquitous

/-- All conclusions using exactly the same host and arc relation. -/
theorem oneEndedObstruction : OneEndedObstruction :=
  ⟨Cylinder.Vertex, Cylinder.Edge, Cylinder.code,
    Cylinder.loopless, ⟨Cylinder.code_inj, Cylinder.around⟩,
    fun _ _ _ _ A B => Cylinder.one_end A B,
    Cylinder.finite_packs, Cylinder.no_infinite, Cylinder.mixed_finite, Cylinder.fixed_sign⟩

#print axioms oneEndedObstruction
