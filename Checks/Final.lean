import JohnNirenberg
import Checks.Target

/-! Portable statement and axiom checks, built by the default Lake target.
The independent definitions in Checks.Target import only the basic definitions. -/

example : Target.statement := JohnNirenberg.dimensionFree
example : Target.exponential := JohnNirenberg.johnNirenberg
example : Target.existence := JohnNirenberg.exists_constants

/-- info: 'JohnNirenberg.dimensionFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JohnNirenberg.dimensionFree

/-- info: 'JohnNirenberg.johnNirenberg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JohnNirenberg.johnNirenberg

/-- info: 'JohnNirenberg.exists_constants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JohnNirenberg.exists_constants
