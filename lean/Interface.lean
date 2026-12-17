/- A digraph is given by its vertex type and arc relation. Each integer line
   is an injective arc-preserving map. Joint injectivity also expresses
   vertex-disjointness of different lines. This statement imports no project code. -/
def DirectedDoubleRayCounterexample : Prop :=
  ∃ (V : Type) (E : V → V → Prop),
    (∀ v : V, ¬ E v v) ∧
    (∀ n : Nat, ∃ d : Fin n → Int → V,
      (∀ i z, E (d i z) (d i (z+1))) ∧
      (∀ i j x y, d i x = d j y → i = j ∧ x = y)) ∧
    ¬ (∃ d : Nat → Int → V,
      (∀ i z, E (d i z) (d i (z+1))) ∧
      (∀ i j x y, d i x = d j y → i = j ∧ x = y))

/-- The negation of the universal implication, separating injectivity on
    each line from disjointness between different lines. -/
def NotUbiquitous.{u} : Prop :=
  ¬ (∀ (V : Type u) (E : V → V → Prop),
    (∀ n : Nat, ∃ d : Fin n → Int → V,
      (∀ i x y, d i x = d i y → x = y) ∧
      (∀ i x y, y = x+1 → E (d i x) (d i y)) ∧
      (∀ i j, i ≠ j → ∀ x y, d i x ≠ d j y)) →
    (∃ d : Nat → Int → V,
      (∀ i x y, d i x = d i y → x = y) ∧
      (∀ i x y, y = x+1 → E (d i x) (d i y)) ∧
      (∀ i j, i ≠ j → ∀ x y, d i x ≠ d j y)))

/-- The same countable, locally finite example has one directed end.
    The path families in the third clause witness reachability in either
    order because the two input arms are universally quantified. -/
def OneEndedObstruction : Prop :=
  ∃ (V : Type) (E : V → V → Prop) (code : V → Nat),
    (∀ v : V, ¬ E v v) ∧
    ((∀ x y, code x = code y → x = y) ∧
     (∀ x, ∃ B, ∀ y, E x y ∨ E y x → code y ≤ B)) ∧
    (∀ (d e : Bool) (f g : Nat → V),
      ((∀ i j, f i = f j → i = j) ∧
        ∀ k, if d then E (f k) (f (k+1)) else E (f (k+1)) (f k)) →
      ((∀ i j, g i = g j → i = j) ∧
        ∀ k, if e then E (g k) (g (k+1)) else E (g (k+1)) (g k)) →
      ∃ (len : Nat → Nat) (p : Nat → Nat → V),
        (∀ n,
          (∃ i, f i = p n 0) ∧ (∃ j, g j = p n (len n)) ∧
          (∀ i, i < len n → E (p n i) (p n (i+1))) ∧
          (∀ i j, i ≤ len n → j ≤ len n → p n i = p n j → i = j) ∧
          ∀ i, 0 < i → i < len n →
            (¬ ∃ j, f j = p n i) ∧ (¬ ∃ j, g j = p n i)) ∧
        (∀ n m i j, i ≤ len n → j ≤ len m → p n i = p m j → n = m)) ∧
    (∀ n : Nat, ∃ d : Fin n → Int → V,
      (∀ i z, E (d i z) (d i (z+1))) ∧
      (∀ i j x y, d i x = d j y → i = j ∧ x = y)) ∧
    (¬ ∃ d : Nat → Int → V,
      (∀ i z, E (d i z) (d i (z+1))) ∧
      (∀ i j x y, d i x = d j y → i = j ∧ x = y)) ∧
    (∀ n : Nat, ∃ f g : Fin n → Nat → V,
      (∀ i k, E (f i k) (f i (k+1))) ∧
      (∀ i k, E (g i (k+1)) (g i k)) ∧
      (∀ i j k l, f i k = f j l → i = j ∧ k = l) ∧
      (∀ i j k l, g i k = g j l → i = j ∧ k = l) ∧
      (∀ i j k l, f i k ≠ g j l)) ∧
    (∀ b : Bool, ¬ ∃ (r : Nat → V) (f : Nat → Nat → V),
      (∀ k l, r k = r l → k = l) ∧
      (∀ i j k l, f i k = f j l → i = j ∧ k = l) ∧
      (∀ k, if b then E (r k) (r (k+1)) else E (r (k+1)) (r k)) ∧
      (∀ i k, if b then E (f i (k+1)) (f i k) else E (f i k) (f i (k+1))) ∧
      (∀ i k l, r k ≠ f i l))
