import RW1274

/-!
# What this audit checks

The first commands display the exact final bound, including its specialization
to the certified parameter pair. `UpperBound` is printed so its quantifiers
are visible. The remaining commands report the transitive logical axioms
used by those theorems and representative proof components.

The last group checks the construction of the execution, the attempt bound,
prefix consistency and the competitive bound for this execution.
-/

-- Final statements, with all hypotheses visible.
#check RW1274.weighted_completion_bound
#check RW1274.weighted_completion_bound RW1274.parameters
#check RW1274.rw_competitive
#print RW1274.UpperBound

-- Transitive logical dependencies of the final theorems.
#print axioms RW1274.weighted_completion_bound
#print axioms RW1274.parameters
#print axioms RW1274.rw_competitive

-- Representative components, including every structural classification.
#print axioms RW1274.parameters_exist
#print axioms RW1274.n_closed
#print axioms RW1274.event_bound
#print axioms RW1274.event_bound_strict
#print axioms RW1274.one_completion_before_last_interruption
#print axioms RW1274.Execution.Contiguous.event_bound
#print axioms RW1274.OfflineSchedule.capacity
#print axioms RW1274.Execution.exists_maximal_block
#print axioms RW1274.three_heavy_jobs
#print axioms RW1274.lightest_reduction
#print axioms RW1274.Block.property_five
#print axioms RW1274.Block.first_arrival_starts
#print axioms RW1274.finite_parent_bound
#print axioms RW1274.WaitingEpisode.stop_bound
#print axioms RW1274.Block.light_prior_case
#print axioms RW1274.Block.medium_prior_case
#print axioms RW1274.JoinedEpisodes.stop_bound
#print axioms RW1274.JoinedEpisodes.classify
#print axioms RW1274.heavy_prior_classification
#print axioms RW1274.Parameters.six_job_identity
#print axioms RW1274.Parameters.final_chain
#print axioms RW1274.earlier_completion_case_bound
#print axioms RW1274.final_chain_reduction

-- The constructed execution for finite inputs.
#check RW1274.rwExecution_prefix
#check RW1274.causal_weighted_completion_bound
#print axioms RW1274.TraceConstruction.execution_exists
#print axioms RW1274.TraceConstruction.Run.prefix
#print axioms RW1274.rwExecution_length
#print axioms RW1274.rwExecution_prefix
#print axioms RW1274.causal_weighted_completion_bound
