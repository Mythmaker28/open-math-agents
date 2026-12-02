import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra

open scoped BigOperators Classical

namespace MO508996

/-- The incidence constraint in the arithmetic reduction is solvable for
every finite subgroup lattice, independently of the three involution classes. -/
theorem exists_top_weights (G : Type) [Group G] [Fintype (Subgroup G)] :
    ∃ w : Subgroup G → ℤ, ∀ K : Subgroup G,
      (∑ H : Subgroup G, if K ≤ H then w H else 0) =
        if K = ⊤ then 1 else 0 := by
  classical
  letI : LocallyFiniteOrder (Subgroup G) := Fintype.toLocallyFiniteOrder
  refine ⟨fun H => IncidenceAlgebra.mu ℤ H ⊤, fun K => ?_⟩
  rw [← Finset.sum_filter]
  have hset : Finset.univ.filter (fun H : Subgroup G => K ≤ H) = Finset.Icc K ⊤ := by
    ext H
    simp
  rw [hset]
  exact IncidenceAlgebra.sum_Icc_mu_left K ⊤

end MO508996

#print axioms MO508996.exists_top_weights
