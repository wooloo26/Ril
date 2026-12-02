import AccessModel
import AccessModel.Examples.All
import AuditSupport

#check AccessModel.CoreVerification.verified
#print axioms AccessModel.CoreVerification.verified
#print axioms AccessModel.Provenance.verified_program
#print axioms AccessModel.Provenance.verified_machine
#print axioms AccessModel.Provenance.machine_progress
#print axioms AccessModel.Provenance.Examples.divergent_loop_steps
#print axioms AccessModel.Provenance.Examples.divergent_recursion_steps
#print axioms AccessModel.Provenance.summarize_at_call
#print axioms AccessModel.Provenance.Examples.exceptional_cleanup_executes
#print axioms AccessModel.Provenance.Examples.diverging_cleanup_stays_in_first_cleanup_call
#print axioms AccessModel.complete_sources_given_lowering

def main : IO Unit :=
  IO.println "Mathematical core certificate and imported declarations passed the transitive axiom audit."

audit_access
