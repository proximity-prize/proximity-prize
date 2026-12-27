import ProximityPrize.SubmissionBinaryLower.Binary6410PointSurplus
import ProximityPrize.SubmissionBinaryLower.KeyLookup68
set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6410CertsT3
open B6407IntSmallCerts B6410PointSurplus
set_option maxHeartbeats 1950000
set_option maxRecDepth 65536
noncomputable def checkT3Entry (c:T3Cert):Bool:=
 B6410TiltedT3.recoveryRow c || B6410PointSurplus.checkT3Cert c
