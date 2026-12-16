import RW1274.CausalFinal

/-!
# RW: exact competitive bound for unit jobs with restarts

The import above brings in the whole development.
Start with `RW1274/Model.lean` for the specification and
`RW1274/Final.lean` for the theorem. Read the contradiction argument in
`RW1274/Assembly.lean` next, then follow whichever structural case is of
interest. `PROOF_GUIDE.md` maps the paper's notation and cases to the files.

`rw_competitive` assembles the three proved reductions directly.
`weighted_completion_bound` states its conclusion with the input, execution,
offline schedule and exact ratio R visible. The namespace RW1274 is only
the project's name, inherited from the paper's rounded title.

`RW1274/CausalFinal.lean` constructs an execution for every finite input.
`causal_weighted_completion_bound` applies the bound to this execution.
-/
