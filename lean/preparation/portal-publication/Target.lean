import Mathlib.RingTheory.Ideal.Basic
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Separation.CompletelyRegular

open scoped BigOperators Topology

universe u

/-- The zeros of a continuous real-valued function. -/
def EstajiZeroSet.zeroSet {X : Type u} [TopologicalSpace X] (f : C(X, ℝ)) : Set X :=
  {x | f x = 0}

/-- The closure of ideal membership under enlarging zero sets. -/
def EstajiZeroSet.IsZIdeal {X : Type u} [TopologicalSpace X] (Q : Ideal C(X, ℝ)) : Prop :=
  ∀ ⦃g h : C(X, ℝ)⦄, g ∈ Q → EstajiZeroSet.zeroSet g ⊆ EstajiZeroSet.zeroSet h → h ∈ Q

/-- If a product of n + 1 factors lies in a proper n-absorbing ideal, some
factor can be omitted and the remaining product still lies in the ideal. -/
def EstajiZeroSet.IsNAbsorbing {X : Type u} [TopologicalSpace X]
    (Q : Ideal C(X, ℝ)) (n : ℕ) : Prop :=
  Q ≠ ⊤ ∧
    ∀ a : Fin (n + 1) → C(X, ℝ), (∏ i, a i) ∈ Q →
      ∃ j : Fin (n + 1), (∏ i : Fin n, a (j.succAbove i)) ∈ Q

/-- Functions whose zero sets contain the zero set of some member of I. -/
def EstajiZeroSet.zClosure {X : Type u} [TopologicalSpace X] (I : Ideal C(X, ℝ)) :
    Set C(X, ℝ) :=
  {h | ∃ g ∈ I, EstajiZeroSet.zeroSet g ⊆ EstajiZeroSet.zeroSet h}

/-- The common zero set K(Q) of the functions in Q. -/
def EstajiZeroSet.commonZeroSet {X : Type u} [TopologicalSpace X] (Q : Ideal C(X, ℝ)) : Set X :=
  {x | ∀ h ∈ Q, x ∈ EstajiZeroSet.zeroSet h}

/-- Estaji's Problems 6.2 and 6.3, arXiv:2611.26977v1, Section 6, p. 10. -/
def wishpool_target_prop : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [CompletelyRegularSpace X]
    (n m k : ℕ) (P : Fin m → Ideal C(X, ℝ)) (Q : Ideal C(X, ℝ)) (f : Fin k → C(X, ℝ)),
    1 ≤ n → (∀ j, (P j).IsPrime) → Q = (⨅ j, P j) →
      EstajiZeroSet.IsNAbsorbing Q n → EstajiZeroSet.IsZIdeal Q →
        (EstajiZeroSet.zClosure (Q ⊓ ⨅ i, Ideal.span ({f i} : Set C(X, ℝ))) =
          (Q : Set C(X, ℝ)) ↔
          (⋃ i, EstajiZeroSet.zeroSet (f i)) ⊆ EstajiZeroSet.commonZeroSet Q)
