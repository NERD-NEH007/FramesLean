/-
Audit: pins each headline proof to its statement in `Statement.lean` and prints its axioms.
-/
module

public import Symmetry2n.Main
public import Symmetry2n.Existence

namespace Symmetry2n

#check (theoremA_groupBound : TheoremA_GroupBound)
#check (theoremA_noLargeRotation : TheoremA_NoLargeRotation)
#check (theoremA_orbitBound : TheoremA_OrbitBound)
#check (maximizerExists : MaximizerExists)

example : type_of% @theoremA_groupBound = TheoremA_GroupBound := rfl
example : type_of% @theoremA_noLargeRotation = TheoremA_NoLargeRotation := rfl
example : type_of% @theoremA_orbitBound = TheoremA_OrbitBound := rfl
example : type_of% @maximizerExists = MaximizerExists := rfl

#print axioms theoremA_groupBound
#print axioms theoremA_noLargeRotation
#print axioms theoremA_orbitBound
#print axioms maximizerExists

end Symmetry2n
