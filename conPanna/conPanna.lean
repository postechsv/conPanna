import conPanna.Core.Unification
import conPanna.Signature.Tactic.QuotientModel
import conPanna.Core.Narrowing
import conPanna.Maude.Tactic.DumpModel
import conPanna.Core.Tactic.Unify
import conPanna.Certification.Tactic.Certify
import conPanna.Core.Tactic.Match
import conPanna.Obligation.Tactic.Obligations
import conPanna.Obligation.Tactic.Defer
import conPanna.Core.Subsumption
import conPanna.Core.Tactic.Narrow

/-! Everything: unification, narrowing and the `narrow`
tactic, the model dumper, the Maude tactics (unify with certificates, match), certificate
checking by reflection (`certify_comp`, `certify_sound`), deferred obligations (`later`, `laterAx`), and subsumption by
matching. -/
