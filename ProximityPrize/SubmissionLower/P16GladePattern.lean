import ProximityPrize.SubmissionLower.P17ShoreGridGroup
import ProximityPrize.SubmissionLower.P17Coast6x18Group
import ProximityPrize.SubmissionLower.P17Coast6x18Group
import ProximityPrize.SubmissionLower.P17Coast6x18Group
import ProximityPrize.SubmissionLower.P17Coast8x12Group
import ProximityPrize.SubmissionLower.P16Coast8x13
import ProximityPrize.SubmissionLower.P16Coast8x14
import ProximityPrize.SubmissionLower.P16Coast8x15
import ProximityPrize.SubmissionLower.P17Coast8x16Group
import ProximityPrize.SubmissionLower.P16Coast8x17
import ProximityPrize.SubmissionLower.P17Coast6x18Group
import ProximityPrize.SubmissionLower.P17Coast8x16Group
import ProximityPrize.SubmissionLower.P17Coast8x12Group
import ProximityPrize.SubmissionLower.P17Coast9x17Group
import ProximityPrize.SubmissionLower.P17Coast9x17Group
import ProximityPrize.SubmissionLower.P17Coast9x17Group
import ProximityPrize.SubmissionLower.P16Coast9x20
import ProximityPrize.SubmissionLower.P17FenceBirch0Group
import ProximityPrize.SubmissionLower.P17FenceBirch0Group
import ProximityPrize.SubmissionLower.P17FenceTree0Group
import ProximityPrize.SubmissionLower.P17LeadRows0Group
import ProximityPrize.SubmissionLower.P17LeadRows0Group
import ProximityPrize.SubmissionLower.P17LeadRows10Group
import ProximityPrize.SubmissionLower.P17LeadRows10Group
import ProximityPrize.SubmissionLower.P17LeadRows10Group
import ProximityPrize.SubmissionLower.P17LeadRows10Group
import ProximityPrize.SubmissionLower.P17LeadRows10Group
import ProximityPrize.SubmissionLower.P17LeadRows10Group
import ProximityPrize.SubmissionLower.P17LeadRows10Group
import ProximityPrize.SubmissionLower.P17LeadRows17Group
import ProximityPrize.SubmissionLower.P17LeadRows0Group
import ProximityPrize.SubmissionLower.P17LeadRows17Group
import ProximityPrize.SubmissionLower.P17LeadRows0Group
import ProximityPrize.SubmissionLower.P17LeadRows17Group
import ProximityPrize.SubmissionLower.P17LeadRows17Group
import ProximityPrize.SubmissionLower.P17LeadRows22Group
import ProximityPrize.SubmissionLower.P17LeadRows0Group
import ProximityPrize.SubmissionLower.P17LeadRows17Group
import ProximityPrize.SubmissionLower.P17LeadRows17Group
import ProximityPrize.SubmissionLower.P17LeadRows22Group
import ProximityPrize.SubmissionLower.P17LeadRows22Group
import ProximityPrize.SubmissionLower.P17LeadRows8Group
import ProximityPrize.SubmissionLower.P17LeadRows8Group
import ProximityPrize.SubmissionLower.P16North47
import ProximityPrize.SubmissionLower.P17PearBank2Group
import ProximityPrize.SubmissionLower.P17Pond7x5Group
import ProximityPrize.SubmissionLower.P17Pond7x5Group
import ProximityPrize.SubmissionLower.P17Pond7x5Group
import ProximityPrize.SubmissionLower.P17Pond7x8Group
import ProximityPrize.SubmissionLower.P17Pond7x8Group
import ProximityPrize.SubmissionLower.P17UpperRow1Group
import ProximityPrize.SubmissionLower.P17UpperRow1Group
import ProximityPrize.SubmissionLower.P17UpperRow15Group
import ProximityPrize.SubmissionLower.P17UpperRow26Group
import ProximityPrize.SubmissionLower.P17UpperRow26Group
import ProximityPrize.SubmissionLower.P17UpperRow20Group
import ProximityPrize.SubmissionLower.P17UpperRow15Group
import ProximityPrize.SubmissionLower.P17UpperRow26Group
import ProximityPrize.SubmissionLower.P17UpperRow26Group
import ProximityPrize.SubmissionLower.P17UpperRow20Group
import ProximityPrize.SubmissionLower.P17UpperRow20Group
import ProximityPrize.SubmissionLower.P17UpperRow15Group
import ProximityPrize.SubmissionLower.P17UpperRow26Group
import ProximityPrize.SubmissionLower.P17UpperRow23Group
import ProximityPrize.SubmissionLower.P17UpperRow23Group
import ProximityPrize.SubmissionLower.P17UpperRow23Group
import ProximityPrize.SubmissionLower.P17UpperRow23Group
import ProximityPrize.SubmissionLower.P17UpperRow1Group
import ProximityPrize.SubmissionLower.P17UpperRow30Group
import ProximityPrize.SubmissionLower.P17UpperRow23Group
import ProximityPrize.SubmissionLower.P17UpperRow26Group
import ProximityPrize.SubmissionLower.P17UpperRow30Group
import ProximityPrize.SubmissionLower.P17UpperRow20Group
import ProximityPrize.SubmissionLower.P17UpperRow1Group

set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact Tests Raw Layers
theorem laneBand5 : Boundary Mode 5 15 21 :=
  Boundary.push (i:=15) (u:=5) (P:=Mode) (Mode.viaGraph (by decide +kernel)) <|
  Boundary.push (i:=16) (u:=5) (P:=Mode) (Mode.lead Swell.lane5_16) <|
  Boundary.push (i:=17) (u:=5) (P:=Mode) (Mode.river Swell.lane5_17) <|
  Boundary.push (i:=18) (u:=5) (P:=Mode) (Mode.river Swell.lane5_18) <|
  Boundary.push (i:=19) (u:=5) (P:=Mode) (Mode.river Swell.lane5_19) <|
  Boundary.push (i:=20) (u:=5) (P:=Mode) (Mode.viaSolo degreeTwenty) <|
  Boundary.stop
theorem laneBand6 : Boundary Mode 6 2 24 :=
  Boundary.push (i:=2) (u:=6) (P:=Mode) (Mode.dual (by unfold Special;decide) (by decide +kernel)) <|
  Boundary.push (i:=3) (u:=6) (P:=Mode) (Mode.dual (by unfold Special;decide) (by decide +kernel)) <|
  Boundary.push (i:=4) (u:=6) (P:=Mode) (Mode.dual (by unfold Special;decide) (by decide +kernel)) <|
  Boundary.push (i:=5) (u:=6) (P:=Mode) (Mode.dual (by unfold Special;decide) (by decide +kernel)) <|
  Boundary.push (i:=6) (u:=6) (P:=Mode) (Mode.dual (by unfold Special;decide) (by decide +kernel)) <|
  Boundary.push (i:=7) (u:=6) (P:=Mode) (Mode.dual (by unfold Special;decide) (by decide +kernel)) <|
  Boundary.push (i:=8) (u:=6) (P:=Mode) (Mode.dual (by unfold Special;decide) (by decide +kernel)) <|
  Boundary.push (i:=9) (u:=6) (P:=Mode) (Mode.dual (by unfold Special;decide) (by decide +kernel)) <|
  Boundary.push (i:=10) (u:=6) (P:=Mode) (Mode.dual (by unfold Special;decide) (by decide +kernel)) <|
  Boundary.push (i:=11) (u:=6) (P:=Mode) (Mode.dual (by unfold Special;decide) (by decide +kernel)) <|
  Boundary.push (i:=12) (u:=6) (P:=Mode) (Mode.dual (by unfold Special;decide) (by decide +kernel)) <|
  Boundary.push (i:=13) (u:=6) (P:=Mode) (Mode.dual (by unfold Special;decide) (by decide +kernel)) <|
  Boundary.push (i:=14) (u:=6) (P:=Mode) (Mode.dual (by unfold Special;decide) (by decide +kernel)) <|
  Boundary.push (i:=15) (u:=6) (P:=Mode) (Mode.dual (by unfold Special;decide) (by decide +kernel)) <|
  Boundary.push (i:=16) (u:=6) (P:=Mode) (Mode.dual (by unfold Special;decide) (by decide +kernel)) <|
  Boundary.push (i:=17) (u:=6) (P:=Mode) (Mode.dual (by unfold Special;decide) (by decide +kernel)) <|
  Boundary.push (i:=18) (u:=6) (P:=Mode) (Mode.closed (by decide) Swell.lane6_18) <|
  Boundary.push (i:=19) (u:=6) (P:=Mode) (Mode.lead Swell.lane6_19) <|
  Boundary.push (i:=20) (u:=6) (P:=Mode) (Mode.river Swell.lane6_20) <|
  Boundary.push (i:=21) (u:=6) (P:=Mode) (Mode.river Swell.lane6_21) <|
  Boundary.push (i:=22) (u:=6) (P:=Mode) (Mode.river Swell.lane6_22) <|
  Boundary.push (i:=23) (u:=6) (P:=Mode) (Mode.lead Swell.coast6at23) <|
  Boundary.stop
theorem laneBand7 : Boundary Mode 7 3 27 :=
  Boundary.push (i:=3) (u:=7) (P:=Mode) (Mode.river Swell.lane7_3) <|
  Boundary.push (i:=4) (u:=7) (P:=Mode) (Mode.river Swell.lane7_4) <|
  Boundary.push (i:=5) (u:=7) (P:=Mode) (Mode.closed (by decide) Swell.lane7_5) <|
  Boundary.push (i:=6) (u:=7) (P:=Mode) (Mode.closed (by decide) Swell.lane7_6) <|
  Boundary.push (i:=7) (u:=7) (P:=Mode) (Mode.closed (by decide) Swell.lane7_7) <|
  Boundary.push (i:=8) (u:=7) (P:=Mode) (Mode.closed (by decide) Swell.lane7_8) <|
  Boundary.push (i:=9) (u:=7) (P:=Mode) (Mode.closed (by decide) Swell.lane7_9) <|
  Boundary.push (i:=10) (u:=7) (P:=Mode) (Mode.dual (by unfold Special;decide) (by decide +kernel)) <|
  Boundary.push (i:=11) (u:=7) (P:=Mode) (Mode.dual (by unfold Special;decide) (by decide +kernel)) <|
  Boundary.push (i:=12) (u:=7) (P:=Mode) (Mode.dual (by unfold Special;decide) (by decide +kernel)) <|
  Boundary.push (i:=13) (u:=7) (P:=Mode) (Mode.dual (by unfold Special;decide) (by decide +kernel)) <|
  Boundary.push (i:=14) (u:=7) (P:=Mode) (Mode.dual (by unfold Special;decide) (by decide +kernel)) <|
  Boundary.push (i:=15) (u:=7) (P:=Mode) (Mode.dual (by unfold Special;decide) (by decide +kernel)) <|
  Boundary.push (i:=16) (u:=7) (P:=Mode) (Mode.dual (by unfold Special;decide) (by decide +kernel)) <|
  Boundary.push (i:=17) (u:=7) (P:=Mode) (Mode.dual (by unfold Special;decide) (by decide +kernel)) <|
  Boundary.push (i:=18) (u:=7) (P:=Mode) (Mode.pear (by decide) (by decide +kernel) Swell.lane7_18) <|
  Boundary.push (i:=19) (u:=7) (P:=Mode) (Mode.closed (by decide) Swell.lane7_19) <|
  Boundary.push (i:=20) (u:=7) (P:=Mode) (Mode.closed (by decide) Swell.lane7_20) <|
  Boundary.push (i:=21) (u:=7) (P:=Mode) (Mode.lead Swell.lane7_21) <|
  Boundary.push (i:=22) (u:=7) (P:=Mode) (Mode.river Swell.lane7_22) <|
  Boundary.push (i:=23) (u:=7) (P:=Mode) (Mode.river Swell.lane7_23) <|
  Boundary.push (i:=24) (u:=7) (P:=Mode) (Mode.river Swell.lane7_24) <|
  Boundary.push (i:=25) (u:=7) (P:=Mode) (Mode.river Swell.lane7_25) <|
  Boundary.push (i:=26) (u:=7) (P:=Mode) (Mode.viaGrid gate7at26 (by decide +kernel)) <|
  Boundary.stop
theorem laneBand8 : Boundary Mode 8 3 29 :=
  Boundary.push (i:=3) (u:=8) (P:=Mode) (Mode.river Swell.lane8_3) <|
  Boundary.push (i:=4) (u:=8) (P:=Mode) (Mode.river Swell.lane8_4) <|
  Boundary.push (i:=5) (u:=8) (P:=Mode) (Mode.river Swell.lane8_5) <|
  Boundary.push (i:=6) (u:=8) (P:=Mode) (Mode.river Swell.lane8_6) <|
  Boundary.push (i:=7) (u:=8) (P:=Mode) (Mode.river Swell.lane8_7) <|
  Boundary.push (i:=8) (u:=8) (P:=Mode) (Mode.river Swell.lane8_8) <|
  Boundary.push (i:=9) (u:=8) (P:=Mode) (Mode.lead Swell.lane8_9) <|
  Boundary.push (i:=10) (u:=8) (P:=Mode) (Mode.lead Swell.lane8_10) <|
  Boundary.push (i:=11) (u:=8) (P:=Mode) (Mode.lead Swell.lane8_11) <|
  Boundary.push (i:=12) (u:=8) (P:=Mode) (Mode.closed (by decide) Swell.lane8_12) <|
  Boundary.push (i:=13) (u:=8) (P:=Mode) (Mode.crown (by decide) (by decide +kernel) Swell.lane8_13) <|
  Boundary.push (i:=14) (u:=8) (P:=Mode) (Mode.crown (by decide) (by decide +kernel) Swell.lane8_14) <|
  Boundary.push (i:=15) (u:=8) (P:=Mode) (Mode.closed (by decide) Swell.lane8_15) <|
  Boundary.push (i:=16) (u:=8) (P:=Mode) (Mode.crown (by decide) (by decide +kernel) Swell.lane8_16) <|
  Boundary.push (i:=17) (u:=8) (P:=Mode) (Mode.crown (by decide) (by decide +kernel) Swell.lane8_17) <|
  Boundary.push (i:=18) (u:=8) (P:=Mode) (Mode.closed (by decide) Swell.lane8_18) <|
  Boundary.push (i:=19) (u:=8) (P:=Mode) (Mode.closed (by decide) Swell.lane8_19) <|
  Boundary.push (i:=20) (u:=8) (P:=Mode) (Mode.closed (by decide) Swell.lane8_20) <|
  Boundary.push (i:=21) (u:=8) (P:=Mode) (Mode.lead Swell.lane8_21) <|
  Boundary.push (i:=22) (u:=8) (P:=Mode) (Mode.lead Swell.lane8_22) <|
  Boundary.push (i:=23) (u:=8) (P:=Mode) (Mode.lead Swell.lane8_23) <|
  Boundary.push (i:=24) (u:=8) (P:=Mode) (Mode.lead Swell.lane8_24) <|
  Boundary.push (i:=25) (u:=8) (P:=Mode) (Mode.river Swell.lane8_25) <|
  Boundary.push (i:=26) (u:=8) (P:=Mode) (Mode.river Swell.lane8_26) <|
  Boundary.push (i:=27) (u:=8) (P:=Mode) (Mode.river Swell.lane8_27) <|
  Boundary.push (i:=28) (u:=8) (P:=Mode) (Mode.lead Swell.coast8at28) <|
  Boundary.stop
theorem laneBand9 : Boundary Mode 9 3 32 :=
  Boundary.push (i:=3) (u:=9) (P:=Mode) (Mode.river Swell.lane9_3) <|
  Boundary.push (i:=4) (u:=9) (P:=Mode) (Mode.river Swell.lane9_4) <|
  Boundary.push (i:=5) (u:=9) (P:=Mode) (Mode.river Swell.lane9_5) <|
  Boundary.push (i:=6) (u:=9) (P:=Mode) (Mode.river Swell.lane9_6) <|
  Boundary.push (i:=7) (u:=9) (P:=Mode) (Mode.river Swell.lane9_7) <|
  Boundary.push (i:=8) (u:=9) (P:=Mode) (Mode.river Swell.lane9_8) <|
  Boundary.push (i:=9) (u:=9) (P:=Mode) (Mode.river Swell.lane9_9) <|
  Boundary.push (i:=10) (u:=9) (P:=Mode) (Mode.river Swell.lane9_10) <|
  Boundary.push (i:=11) (u:=9) (P:=Mode) (Mode.river Swell.lane9_11) <|
  Boundary.push (i:=12) (u:=9) (P:=Mode) (Mode.river Swell.lane9_12) <|
  Boundary.push (i:=13) (u:=9) (P:=Mode) (Mode.lead Swell.lane9_13) <|
  Boundary.push (i:=14) (u:=9) (P:=Mode) (Mode.lead Swell.lane9_14) <|
  Boundary.push (i:=15) (u:=9) (P:=Mode) (Mode.lead Swell.lane9_15) <|
  Boundary.push (i:=16) (u:=9) (P:=Mode) (Mode.lead Swell.lane9_16) <|
  Boundary.push (i:=17) (u:=9) (P:=Mode) (Mode.closed (by decide) Swell.lane9_17) <|
  Boundary.push (i:=18) (u:=9) (P:=Mode) (Mode.closed (by decide) Swell.lane9_18) <|
  Boundary.push (i:=19) (u:=9) (P:=Mode) (Mode.closed (by decide) Swell.lane9_19) <|
  Boundary.push (i:=20) (u:=9) (P:=Mode) (Mode.closed (by decide) Swell.lane9_20) <|
  Boundary.push (i:=21) (u:=9) (P:=Mode) (Mode.lead Swell.lane9_21) <|
  Boundary.push (i:=22) (u:=9) (P:=Mode) (Mode.lead Swell.lane9_22) <|
  Boundary.push (i:=23) (u:=9) (P:=Mode) (Mode.lead Swell.lane9_23) <|
  Boundary.push (i:=24) (u:=9) (P:=Mode) (Mode.lead Swell.lane9_24) <|
  Boundary.push (i:=25) (u:=9) (P:=Mode) (Mode.lead Swell.lane9_25) <|
  Boundary.push (i:=26) (u:=9) (P:=Mode) (Mode.lead Swell.lane9_26) <|
  Boundary.push (i:=27) (u:=9) (P:=Mode) (Mode.river Swell.lane9_27) <|
  Boundary.push (i:=28) (u:=9) (P:=Mode) (Mode.river Swell.lane9_28) <|
  Boundary.push (i:=29) (u:=9) (P:=Mode) (Mode.river Swell.lane9_29) <|
  Boundary.push (i:=30) (u:=9) (P:=Mode) (Mode.lead Swell.coast9at30) <|
  Boundary.push (i:=31) (u:=9) (P:=Mode) (Mode.lead Swell.coast9at31) <|
  Boundary.stop
theorem laneBand10 : Boundary Mode 10 4 35 :=
  Boundary.push (i:=4) (u:=10) (P:=Mode) (Mode.river Swell.lane10_4) <|
  Boundary.push (i:=5) (u:=10) (P:=Mode) (Mode.river Swell.lane10_5) <|
  Boundary.push (i:=6) (u:=10) (P:=Mode) (Mode.river Swell.lane10_6) <|
  Boundary.push (i:=7) (u:=10) (P:=Mode) (Mode.river Swell.lane10_7) <|
  Boundary.push (i:=8) (u:=10) (P:=Mode) (Mode.river Swell.lane10_8) <|
  Boundary.push (i:=9) (u:=10) (P:=Mode) (Mode.river Swell.lane10_9) <|
  Boundary.push (i:=10) (u:=10) (P:=Mode) (Mode.river Swell.lane10_10) <|
  Boundary.push (i:=11) (u:=10) (P:=Mode) (Mode.river Swell.lane10_11) <|
  Boundary.push (i:=12) (u:=10) (P:=Mode) (Mode.river Swell.lane10_12) <|
  Boundary.push (i:=13) (u:=10) (P:=Mode) (Mode.river Swell.lane10_13) <|
  Boundary.push (i:=14) (u:=10) (P:=Mode) (Mode.river Swell.lane10_14) <|
  Boundary.push (i:=15) (u:=10) (P:=Mode) (Mode.river Swell.lane10_15) <|
  Boundary.push (i:=16) (u:=10) (P:=Mode) (Mode.river Swell.lane10_16) <|
  Boundary.push (i:=17) (u:=10) (P:=Mode) (Mode.lead Swell.lane10_17) <|
  Boundary.push (i:=18) (u:=10) (P:=Mode) (Mode.lead Swell.lane10_18) <|
  Boundary.push (i:=19) (u:=10) (P:=Mode) (Mode.lead Swell.lane10_19) <|
  Boundary.push (i:=20) (u:=10) (P:=Mode) (Mode.lead Swell.lane10_20) <|
  Boundary.push (i:=21) (u:=10) (P:=Mode) (Mode.lead Swell.lane10_21) <|
  Boundary.push (i:=22) (u:=10) (P:=Mode) (Mode.lead Swell.lane10_22) <|
  Boundary.push (i:=23) (u:=10) (P:=Mode) (Mode.lead Swell.lane10_23) <|
  Boundary.push (i:=24) (u:=10) (P:=Mode) (Mode.lead Swell.lane10_24) <|
  Boundary.push (i:=25) (u:=10) (P:=Mode) (Mode.lead Swell.lane10_25) <|
  Boundary.push (i:=26) (u:=10) (P:=Mode) (Mode.lead Swell.lane10_26) <|
  Boundary.push (i:=27) (u:=10) (P:=Mode) (Mode.lead Swell.lane10_27) <|
  Boundary.push (i:=28) (u:=10) (P:=Mode) (Mode.lead Swell.lane10_28) <|
  Boundary.push (i:=29) (u:=10) (P:=Mode) (Mode.river Swell.lane10_29) <|
  Boundary.push (i:=30) (u:=10) (P:=Mode) (Mode.river Swell.lane10_30) <|
  Boundary.push (i:=31) (u:=10) (P:=Mode) (Mode.lead Swell.coast10at31) <|
  Boundary.push (i:=32) (u:=10) (P:=Mode) (Mode.lead Swell.coast10at32) <|
  Boundary.push (i:=33) (u:=10) (P:=Mode) (Mode.lead Swell.coast10at33) <|
  Boundary.push (i:=34) (u:=10) (P:=Mode) (Mode.lead Swell.coast10at34) <|
  Boundary.stop
theorem laneBand11 : Boundary Mode 11 4 35 :=
  Boundary.push (i:=4) (u:=11) (P:=Mode) (Mode.river Swell.lane11_4) <|
  Boundary.push (i:=5) (u:=11) (P:=Mode) (Mode.river Swell.lane11_5) <|
  Boundary.push (i:=6) (u:=11) (P:=Mode) (Mode.river Swell.lane11_6) <|
  Boundary.push (i:=7) (u:=11) (P:=Mode) (Mode.river Swell.lane11_7) <|
  Boundary.push (i:=8) (u:=11) (P:=Mode) (Mode.river Swell.lane11_8) <|
  Boundary.push (i:=9) (u:=11) (P:=Mode) (Mode.river Swell.lane11_9) <|
  Boundary.push (i:=10) (u:=11) (P:=Mode) (Mode.river Swell.lane11_10) <|
  Boundary.push (i:=11) (u:=11) (P:=Mode) (Mode.river Swell.lane11_11) <|
  Boundary.push (i:=12) (u:=11) (P:=Mode) (Mode.river Swell.lane11_12) <|
  Boundary.push (i:=13) (u:=11) (P:=Mode) (Mode.river Swell.lane11_13) <|
  Boundary.push (i:=14) (u:=11) (P:=Mode) (Mode.river Swell.lane11_14) <|
  Boundary.push (i:=15) (u:=11) (P:=Mode) (Mode.river Swell.lane11_15) <|
  Boundary.push (i:=16) (u:=11) (P:=Mode) (Mode.river Swell.lane11_16) <|
  Boundary.push (i:=17) (u:=11) (P:=Mode) (Mode.river Swell.lane11_17) <|
  Boundary.push (i:=18) (u:=11) (P:=Mode) (Mode.river Swell.lane11_18) <|
  Boundary.push (i:=19) (u:=11) (P:=Mode) (Mode.river Swell.lane11_19) <|
  Boundary.push (i:=20) (u:=11) (P:=Mode) (Mode.lead Swell.lane11_20) <|
  Boundary.push (i:=21) (u:=11) (P:=Mode) (Mode.lead Swell.lane11_21) <|
  Boundary.push (i:=22) (u:=11) (P:=Mode) (Mode.lead Swell.lane11_22) <|
  Boundary.push (i:=23) (u:=11) (P:=Mode) (Mode.lead Swell.lane11_23) <|
  Boundary.push (i:=24) (u:=11) (P:=Mode) (Mode.lead Swell.lane11_24) <|
  Boundary.push (i:=25) (u:=11) (P:=Mode) (Mode.lead Swell.lane11_25) <|
  Boundary.push (i:=26) (u:=11) (P:=Mode) (Mode.lead Swell.lane11_26) <|
  Boundary.push (i:=27) (u:=11) (P:=Mode) (Mode.lead Swell.lane11_27) <|
  Boundary.push (i:=28) (u:=11) (P:=Mode) (Mode.lead Swell.lane11_28) <|
  Boundary.push (i:=29) (u:=11) (P:=Mode) (Mode.lead Swell.lane11_29) <|
  Boundary.push (i:=30) (u:=11) (P:=Mode) (Mode.lead Swell.lane11_30) <|
  Boundary.push (i:=31) (u:=11) (P:=Mode) (Mode.lead Swell.coast11at31) <|
  Boundary.push (i:=32) (u:=11) (P:=Mode) (Mode.lead Swell.coast11at32) <|
  Boundary.push (i:=33) (u:=11) (P:=Mode) (Mode.lead Swell.coast11at33) <|
  Boundary.push (i:=34) (u:=11) (P:=Mode) (Mode.lead Swell.coast11at34) <|
  Boundary.stop
theorem laneBand12 : Boundary Mode 12 4 28 :=
  Boundary.push (i:=4) (u:=12) (P:=Mode) (Mode.river Swell.lane12_4) <|
  Boundary.push (i:=5) (u:=12) (P:=Mode) (Mode.river Swell.lane12_5) <|
  Boundary.push (i:=6) (u:=12) (P:=Mode) (Mode.river Swell.lane12_6) <|
  Boundary.push (i:=7) (u:=12) (P:=Mode) (Mode.river Swell.lane12_7) <|
  Boundary.push (i:=8) (u:=12) (P:=Mode) (Mode.river Swell.lane12_8) <|
  Boundary.push (i:=9) (u:=12) (P:=Mode) (Mode.river Swell.lane12_9) <|
  Boundary.push (i:=10) (u:=12) (P:=Mode) (Mode.river Swell.lane12_10) <|
  Boundary.push (i:=11) (u:=12) (P:=Mode) (Mode.river Swell.lane12_11) <|
  Boundary.push (i:=12) (u:=12) (P:=Mode) (Mode.river Swell.lane12_12) <|
  Boundary.push (i:=13) (u:=12) (P:=Mode) (Mode.river Swell.lane12_13) <|
  Boundary.push (i:=14) (u:=12) (P:=Mode) (Mode.river Swell.lane12_14) <|
  Boundary.push (i:=15) (u:=12) (P:=Mode) (Mode.river Swell.lane12_15) <|
  Boundary.push (i:=16) (u:=12) (P:=Mode) (Mode.river Swell.lane12_16) <|
  Boundary.push (i:=17) (u:=12) (P:=Mode) (Mode.river Swell.lane12_17) <|
  Boundary.push (i:=18) (u:=12) (P:=Mode) (Mode.river Swell.lane12_18) <|
  Boundary.push (i:=19) (u:=12) (P:=Mode) (Mode.river Swell.lane12_19) <|
  Boundary.push (i:=20) (u:=12) (P:=Mode) (Mode.lead Swell.lane12_20) <|
  Boundary.push (i:=21) (u:=12) (P:=Mode) (Mode.lead Swell.lane12_21) <|
  Boundary.push (i:=22) (u:=12) (P:=Mode) (Mode.lead Swell.lane12_22) <|
  Boundary.push (i:=23) (u:=12) (P:=Mode) (Mode.lead Swell.lane12_23) <|
  Boundary.push (i:=24) (u:=12) (P:=Mode) (Mode.lead Swell.lane12_24) <|
  Boundary.push (i:=25) (u:=12) (P:=Mode) (Mode.lead Swell.lane12_25) <|
  Boundary.push (i:=26) (u:=12) (P:=Mode) (Mode.lead Swell.lane12_26) <|
  Boundary.push (i:=27) (u:=12) (P:=Mode) (Mode.lead Swell.lane12_27) <|
  Boundary.stop

theorem allModes {b u : ℕ} (hm : core b u) (hu : u≤12) (hb : u=12 → b≤27) : Mode b u := by
  unfold core narrow at hm
  have hl : 5≤u := by omega
  interval_cases u
  · exact laneBand5 b (by omega) (by omega)
  · exact laneBand6 b (by omega) (by omega)
  · exact laneBand7 b (by omega) (by omega)
  · exact laneBand8 b (by omega) (by omega)
  · exact laneBand9 b (by omega) (by omega)
  · exact laneBand10 b (by omega) (by omega)
  · exact laneBand11 b (by omega) (by omega)
  · exact laneBand12 b (by omega) (by omega)
end Pine71.Credits
