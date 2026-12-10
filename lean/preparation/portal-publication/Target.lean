import Mathlib

def wishpool_target_prop : Prop := (
(
  let extendEndpoints : Array ℕ → ℕ → Array ℕ := fun table n =>
    let indegree := ((Finset.range n).filter fun i => 1 ≤ i ∧ n ≤ table[i]!).card
    table.push (2 * n - indegree)
  let endpointTable : ℕ → Array ℕ :=
    Nat.rec (motive := fun _ => Array ℕ) ([0] : List ℕ).toArray
      (fun n table => extendEndpoints table (n + 1))
  let jacoRight : ℕ → ℕ := fun n => (endpointTable n).back!
  let adjacent : ℕ → ℕ → Prop := fun i j =>
    (i < j ∧ j ≤ jacoRight i) ∨ (j < i ∧ i ≤ jacoRight j)
  let Vertex : ℕ → Type := fun n => ↑(Finset.Icc (1 : ℕ) n)
  let jaco : (n : ℕ) → SimpleGraph (Vertex n) := fun n =>
    { Adj := fun a b => adjacent a.1 b.1
      symm := ⟨fun _ _ h => h.elim Or.inr Or.inl⟩
      loopless := ⟨fun _ h =>
        h.elim (fun h => Nat.lt_irrefl _ h.1) (fun h => Nat.lt_irrefl _ h.1)⟩ }
  let decAdj : (n : ℕ) → DecidableRel (jaco n).Adj := fun n a b =>
    (inferInstance : Decidable
      ((a.1 < b.1 ∧ b.1 ≤ jacoRight a.1) ∨
        (b.1 < a.1 ∧ a.1 ≤ jacoRight b.1)))
  let maxDegree : ℕ → ℕ := fun n =>
    letI : DecidableRel (jaco n).Adj := decAdj n
    (jaco n).maxDegree
  let uniqueJaconian : ℕ → Prop := fun n =>
    letI : DecidableRel (jaco n).Adj := decAdj n
    ∃! v : Vertex n, (jaco n).degree v = maxDegree n
  ∀ n m : ℕ, 3 ≤ n → 3 ≤ m → n ≠ m →
    ((uniqueJaconian n ∨ uniqueJaconian m) →
      maxDegree (n + m) = maxDegree n + maxDegree m) ∧
    ((¬ uniqueJaconian n ∧ ¬ uniqueJaconian m) →
      maxDegree (n + m) = maxDegree n + maxDegree m + 1)
)
)
