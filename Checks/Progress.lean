import Checks.Final

#print axioms JohnNirenberg.dimensionFree
#print axioms JohnNirenberg.johnNirenberg
#print axioms JohnNirenberg.exists_constants
#print axioms JohnNirenberg.Three.tensorEstimate

example : JohnNirenberg.Three.ParentConstruction → Target.statement :=
  JohnNirenberg.Three.dimensionFree_of_parents

#print axioms JohnNirenberg.Three.dimensionFree_of_parents
#print axioms JohnNirenberg.Mesh.comparison_all
#print axioms JohnNirenberg.Law.gap_convex

#print axioms JohnNirenberg.Masks.boolean_moment
#print axioms JohnNirenberg.Masks.Change.norm_bound
#print axioms JohnNirenberg.Masks.comparisons
#print axioms JohnNirenberg.Three.tangent
#print axioms JohnNirenberg.Three.grid_bound
#print axioms JohnNirenberg.Three.mass
#print axioms JohnNirenberg.Three.Entropy.product_bound
#print axioms JohnNirenberg.Three.sensitivity_le
#print axioms JohnNirenberg.Three.scalar_energy
#print axioms JohnNirenberg.Three.parent_energy
#print axioms JohnNirenberg.Three.pairing_lower
#print axioms JohnNirenberg.Three.parents
#print axioms JohnNirenberg.Three.dimensionFree_of_tensor
