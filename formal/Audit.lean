import AccessModel
import AccessModel.Examples.All
import AuditSupport

#check AccessModel.CoreVerification.verified
#print axioms AccessModel.CoreVerification.verified
#print axioms AccessModel.StructuredJoin.collect_ordered
#print axioms AccessModel.StructuredJoin.transfer_once
#print axioms AccessModel.Provenance.verified_program
#print axioms AccessModel.Provenance.verified_machine
#print axioms AccessModel.Provenance.machine_progress
#print axioms AccessModel.Provenance.Examples.divergent_loop_steps
#print axioms AccessModel.Provenance.Examples.divergent_recursion_steps
#print axioms AccessModel.Provenance.summarize_at_call
#print axioms AccessModel.Provenance.Examples.exceptional_cleanup_executes
#print axioms AccessModel.Provenance.Examples.diverging_cleanup_stays_in_first_cleanup_call
#print axioms AccessModel.complete_sources_given_lowering
#print axioms AccessModel.PassSoundness.sroa_sound
#print axioms AccessModel.PassSoundness.specialize_ctl_prune_and_demote_sound
#print axioms AccessModel.PassSoundness.derive_tier1_inplace_sound
#print axioms AccessModel.PassSoundness.derive_tier2_shallow_copy_sound
#print axioms AccessModel.Layout.bvAlignUpMask_eq_alignUp
#print axioms AccessModel.Layout.layoutFieldsChecked_sound

def main : IO Unit :=
  IO.println "Mathematical core certificate and imported declarations passed the transitive axiom audit."

audit_access
