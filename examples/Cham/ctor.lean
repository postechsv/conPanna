import conPanna.Maude.Tactic.DumpModel

/-!
A chemical abstract machine with membranes (Berry and Boudol, "The chemical abstract
machine", TCS 96, 1992): the solutions. A solution is a bag of molecules: tokens, and cells
`cell S` holding a solution `S` behind a membrane. The sort is cyclic: `cell`'s argument
is a solution, the bag sort itself.

Declared Maude-style: the molecules are constructors of `Solution`, and `union` is ACU
with identity `empty`; `#quotient_model` generates the quotient.
-/

namespace Cham

namespace Free
inductive Solution where
  | empty
  | tok
  | cell (S : Solution)
  | union (S T : Solution)
end Free

attribute [assoc, comm, id Free.Solution.empty] Free.Solution.union
#quotient_model

end Cham
