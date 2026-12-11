-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.ConceptDynamics.GraphColoring.JacoAdditionLawRefutation

open D5.S0.Certificates
open D5.S3.ConceptDynamics.GraphColoring

private def frozenTable : ℕ → Array ℕ :=
  Nat.rec (motive := fun _ => Array ℕ) ([0] : List ℕ).toArray
    (fun n table => JacoExponentialDominationRefutation.extendEndpoints table (n + 1))

private theorem frozenTable_eq (n : ℕ) :
    frozenTable n = JacoExponentialDominationRefutation.endpointTable n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change JacoExponentialDominationRefutation.extendEndpoints (frozenTable n) (n + 1) =
      JacoExponentialDominationRefutation.endpointTable (n + 1)
    rw [JacoExponentialDominationRefutation.endpointTable, ih]

private def frozenAdjacent (i j : ℕ) : Prop :=
  (i < j ∧ j ≤ (frozenTable i).back!) ∨ (j < i ∧ i ≤ (frozenTable j).back!)

private def frozenGraph (n : ℕ) :
    SimpleGraph (JacoDomPathDiameterRefutation.Vertex n) where
  Adj a b := frozenAdjacent a.1 b.1
  symm := ⟨fun _ _ h => h.elim Or.inr Or.inl⟩
  loopless := ⟨fun _ h =>
    h.elim (fun h => Nat.lt_irrefl _ h.1) (fun h => Nat.lt_irrefl _ h.1)⟩

private def frozenDecAdj (n : ℕ) : DecidableRel (frozenGraph n).Adj := fun n₁ n₂ =>
  (inferInstance : Decidable
    ((n₁.1 < n₂.1 ∧ n₂.1 ≤ (frozenTable n₁.1).back!) ∨
      (n₂.1 < n₁.1 ∧ n₁.1 ≤ (frozenTable n₂.1).back!)))

private theorem frozenGraph_eq : frozenGraph = JacoDomPathDiameterRefutation.jaco := by
  funext n
  ext a b
  simp only [frozenGraph, frozenAdjacent, JacoDomPathDiameterRefutation.jaco,
    JacoExponentialDominationRefutation.Adj, JacoExponentialDominationRefutation.jacoRight,
    frozenTable_eq]

private def claimWith
    (G : (n : ℕ) → SimpleGraph (JacoDomPathDiameterRefutation.Vertex n))
    (decAdj : (n : ℕ) → DecidableRel (G n).Adj) : Prop :=
  let maxDegree : ℕ → ℕ := fun n =>
    letI : DecidableRel (G n).Adj := decAdj n
    (G n).maxDegree
  let uniqueJaconian : ℕ → Prop := fun n =>
    letI : DecidableRel (G n).Adj := decAdj n
    ∃! v : JacoDomPathDiameterRefutation.Vertex n, (G n).degree v = maxDegree n
  ∀ n m : ℕ, 3 ≤ n → 3 ≤ m → n ≠ m →
    ((uniqueJaconian n ∨ uniqueJaconian m) →
      maxDegree (n + m) = maxDegree n + maxDegree m) ∧
    ((¬ uniqueJaconian n ∧ ¬ uniqueJaconian m) →
      maxDegree (n + m) = maxDegree n + maxDegree m + 1)

private theorem claimWith_congr
    (G H : (n : ℕ) → SimpleGraph (JacoDomPathDiameterRefutation.Vertex n))
    (h : G = H)
    (decG : (n : ℕ) → DecidableRel (G n).Adj)
    (decH : (n : ℕ) → DecidableRel (H n).Adj) :
    claimWith G decG = claimWith H decH := by
  subst H
  have same : decG = decH := Subsingleton.elim _ _
  cases same
  rfl

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  change ¬ claimWith frozenGraph frozenDecAdj
  rw [claimWith_congr frozenGraph JacoDomPathDiameterRefutation.jaco frozenGraph_eq
    frozenDecAdj (fun _ => inferInstance)]
  exact JacoAdditionLawRefutation.result
