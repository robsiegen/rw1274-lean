import RW1274.Events
import RW1274.Parameters
import RW1274.Model
import RW1274.Offline
import RW1274.Arithmetic
import RW1274.ExecutionEvents
import RW1274.Block
import RW1274.CaseBounds
import RW1274.BlockBounds
import RW1274.MaximalBlock
import RW1274.Normalization
import RW1274.Arrival
import RW1274.HeavyCount
import RW1274.NoCompletion
import RW1274.CaseAnalysis
import RW1274.Assembly
import RW1274.FiniteChain
import RW1274.Episode
import RW1274.FinalReduction
import RW1274.LightSuffix
import RW1274.LightestSetup
import RW1274.LightestReduction
import RW1274.WaitingEpisode
import RW1274.PriorEpisode
import RW1274.LightPriorCase
import RW1274.MediumPriorCase
import RW1274.PriorAssembly
import RW1274.JoinedEpisodes
import RW1274.HeadEpisode
import RW1274.JoinedClassification
import RW1274.PriorCount
import RW1274.HeavyPriorCase
import RW1274.Final
import RW1274.CausalFinal

/-!
# RW: exact competitive bound for unit jobs with restarts

This file imports the whole development; its import order is not the best
reading order. Start with `RW1274/Model.lean` for the specification and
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
