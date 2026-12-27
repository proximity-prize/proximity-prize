import ProximityPrize.SubmissionLower.SeaSky112
import ProximityPrize.SubmissionLower.TwiceSky112
import ProximityPrize.SubmissionLower.LiftDichotomy
set_option Elab.async false
set_option linter.all false

set_option autoImplicit false

theorem Iris71.Geo.high7101 : GoalPacket7101.ExcludeAt 250500000000000000 980 5433 :=
  Atlas71.Lift.Dichotomy.exclude Iris71.Geo.highSea7101 Twice.Iris71.Geo.high7101
