import ProximityPrize.SubmissionLower.P17LeadBoundGroup
import ProximityPrize.SubmissionLower.P17FenceBirch0Group
import ProximityPrize.SubmissionLower.P17FenceBirch0Group
import ProximityPrize.SubmissionLower.P17ShoreGridGroup
import ProximityPrize.SubmissionLower.P17ShoreGridGroup
import ProximityPrize.SubmissionLower.P17ShoreGridGroup
import ProximityPrize.SubmissionLower.P17FenceHill0Group
import ProximityPrize.SubmissionLower.P17FenceHill0Group
import ProximityPrize.SubmissionLower.P17FenceHill10Group
import ProximityPrize.SubmissionLower.P17FenceHill10Group
import ProximityPrize.SubmissionLower.P16FenceHill7
import ProximityPrize.SubmissionLower.P17FenceRockGroup
import ProximityPrize.SubmissionLower.P17FenceIce1Group
import ProximityPrize.SubmissionLower.P17FenceTree0Group
import ProximityPrize.SubmissionLower.P17FenceTree0Group
import ProximityPrize.SubmissionLower.P17FenceTree2Group

set_option linter.all false
set_option Elab.async false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4800000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact Tests Raw Layers
theorem edge9 : Boundary Wall 9 30 55 :=
  Boundary.push (P:=Wall) (i:=30) (u:=9) (Strip.join strip1at65000 (Strip.peak (b:=30) (u:=9) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast9at30)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=31) (u:=9) (Strip.join strip2at18765 (Strip.join strip113at65000 (Strip.peak (b:=31) (u:=9) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast9at31)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=32) (u:=9) (Strip.summit (Summit.grid gate9at32)) <|
  Boundary.push (P:=Wall) (i:=33) (u:=9) (Strip.summit (Summit.grid gate9at33)) <|
  Boundary.push (P:=Wall) (i:=34) (u:=9) (Strip.summit (Summit.grid gate9at34)) <|
  Boundary.push (P:=Wall) (i:=35) (u:=9) (Strip.summit (Summit.grid gate9at35)) <|
  Boundary.push (P:=Wall) (i:=36) (u:=9) (Strip.summit (Summit.grid gate9at36)) <|
  Boundary.push (P:=Wall) (i:=37) (u:=9) (Strip.summit (Summit.grid gate9at37)) <|
  Boundary.push (P:=Wall) (i:=38) (u:=9) (Strip.summit (Summit.grid gate9at38)) <|
  Boundary.push (P:=Wall) (i:=39) (u:=9) (Strip.summit (Summit.grid gate9at39)) <|
  Boundary.push (P:=Wall) (i:=40) (u:=9) (Strip.summit (Summit.grid gate9at40)) <|
  Boundary.push (P:=Wall) (i:=41) (u:=9) (Strip.summit (Summit.grid gate9at41)) <|
  Boundary.push (P:=Wall) (i:=42) (u:=9) (Strip.summit (Summit.grid gate9at42)) <|
  Boundary.push (P:=Wall) (i:=43) (u:=9) (Strip.summit (Summit.grid gate9at43)) <|
  Boundary.push (P:=Wall) (i:=44) (u:=9) (Strip.summit (Summit.grid gate9at44)) <|
  Boundary.push (P:=Wall) (i:=45) (u:=9) (Strip.summit (Summit.grid gate9at45)) <|
  Boundary.push (P:=Wall) (i:=46) (u:=9) (Strip.summit (Summit.grid gate9at46)) <|
  Boundary.push (P:=Wall) (i:=47) (u:=9) (Strip.summit (Summit.grid gate9at47)) <|
  Boundary.push (P:=Wall) (i:=48) (u:=9) (Strip.summit (Summit.grid gate9at48)) <|
  Boundary.push (P:=Wall) (i:=49) (u:=9) (Strip.summit (Summit.grid gate9at49)) <|
  Boundary.push (P:=Wall) (i:=50) (u:=9) (Strip.summit (Summit.grid gate9at50)) <|
  Boundary.push (P:=Wall) (i:=51) (u:=9) (Strip.summit (Summit.grid gate9at51)) <|
  Boundary.push (P:=Wall) (i:=52) (u:=9) (Strip.summit (Summit.grid gate9at52)) <|
  Boundary.push (P:=Wall) (i:=53) (u:=9) (Strip.summit (Summit.grid gate9at53)) <|
  Boundary.push (P:=Wall) (i:=54) (u:=9) (Strip.summit (Summit.grid gate9at54)) <|
  Boundary.stop
theorem edge10 : Boundary Wall 10 31 54 :=
  Boundary.push (P:=Wall) (i:=31) (u:=10) (Strip.join strip3at20850 (Strip.join strip114at65000 (Strip.peak (b:=31) (u:=10) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast10at31)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=32) (u:=10) (Strip.join strip4at20850 (Strip.join strip174at65000 (Strip.peak (b:=32) (u:=10) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast10at32)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=33) (u:=10) (Strip.join strip5at20850 (Strip.join strip177at65000 (Strip.peak (b:=33) (u:=10) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast10at33)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=34) (u:=10) (Strip.join strip6at20850 (Strip.join strip182at65000 (Strip.peak (b:=34) (u:=10) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast10at34)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=35) (u:=10) (Strip.summit (Summit.grid gate10at35)) <|
  Boundary.push (P:=Wall) (i:=36) (u:=10) (Strip.summit (Summit.grid gate10at36)) <|
  Boundary.push (P:=Wall) (i:=37) (u:=10) (Strip.summit (Summit.grid gate10at37)) <|
  Boundary.push (P:=Wall) (i:=38) (u:=10) (Strip.summit (Summit.grid gate10at38)) <|
  Boundary.push (P:=Wall) (i:=39) (u:=10) (Strip.summit (Summit.grid gate10at39)) <|
  Boundary.push (P:=Wall) (i:=40) (u:=10) (Strip.summit (Summit.grid gate10at40)) <|
  Boundary.push (P:=Wall) (i:=41) (u:=10) (Strip.summit (Summit.grid gate10at41)) <|
  Boundary.push (P:=Wall) (i:=42) (u:=10) (Strip.summit (Summit.grid gate10at42)) <|
  Boundary.push (P:=Wall) (i:=43) (u:=10) (Strip.summit (Summit.grid gate10at43)) <|
  Boundary.push (P:=Wall) (i:=44) (u:=10) (Strip.summit (Summit.grid gate10at44)) <|
  Boundary.push (P:=Wall) (i:=45) (u:=10) (Strip.summit (Summit.grid gate10at45)) <|
  Boundary.push (P:=Wall) (i:=46) (u:=10) (Strip.summit (Summit.grid gate10at46)) <|
  Boundary.push (P:=Wall) (i:=47) (u:=10) (Strip.summit (Summit.grid gate10at47)) <|
  Boundary.push (P:=Wall) (i:=48) (u:=10) (Strip.summit (Summit.grid gate10at48)) <|
  Boundary.push (P:=Wall) (i:=49) (u:=10) (Strip.summit (Summit.grid gate10at49)) <|
  Boundary.push (P:=Wall) (i:=50) (u:=10) (Strip.summit (Summit.grid gate10at50)) <|
  Boundary.push (P:=Wall) (i:=51) (u:=10) (Strip.summit (Summit.grid gate10at51)) <|
  Boundary.push (P:=Wall) (i:=52) (u:=10) (Strip.summit (Summit.grid gate10at52)) <|
  Boundary.push (P:=Wall) (i:=53) (u:=10) (Strip.summit (Summit.grid gate10at53)) <|
  Boundary.stop
theorem edge11 : Boundary Wall 11 31 52 :=
  Boundary.push (P:=Wall) (i:=31) (u:=11) (Strip.join strip7at22935 (Strip.join strip169at65000 (Strip.peak (b:=31) (u:=11) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast11at31)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=32) (u:=11) (Strip.join strip8at22935 (Strip.join strip175at65000 (Strip.peak (b:=32) (u:=11) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast11at32)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=33) (u:=11) (Strip.join strip9at22935 (Strip.join strip178at65000 (Strip.peak (b:=33) (u:=11) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast11at33)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=34) (u:=11) (Strip.join strip10at22935 (Strip.join strip183at65000 (Strip.peak (b:=34) (u:=11) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast11at34)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=35) (u:=11) (Strip.join strip11at22935 (Strip.summit frost11at35) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=36) (u:=11) (Strip.join strip12at22935 (Strip.summit frost11at36) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=37) (u:=11) (Strip.join strip13at22935 (Strip.summit frost11at37) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=38) (u:=11) (Strip.summit (Summit.grid gate11at38)) <|
  Boundary.push (P:=Wall) (i:=39) (u:=11) (Strip.summit (Summit.grid gate11at39)) <|
  Boundary.push (P:=Wall) (i:=40) (u:=11) (Strip.summit (Summit.grid gate11at40)) <|
  Boundary.push (P:=Wall) (i:=41) (u:=11) (Strip.summit (Summit.grid gate11at41)) <|
  Boundary.push (P:=Wall) (i:=42) (u:=11) (Strip.summit (Summit.grid gate11at42)) <|
  Boundary.push (P:=Wall) (i:=43) (u:=11) (Strip.summit (Summit.grid gate11at43)) <|
  Boundary.push (P:=Wall) (i:=44) (u:=11) (Strip.summit (Summit.grid gate11at44)) <|
  Boundary.push (P:=Wall) (i:=45) (u:=11) (Strip.summit (Summit.grid gate11at45)) <|
  Boundary.push (P:=Wall) (i:=46) (u:=11) (Strip.summit (Summit.grid gate11at46)) <|
  Boundary.push (P:=Wall) (i:=47) (u:=11) (Strip.summit (Summit.grid gate11at47)) <|
  Boundary.push (P:=Wall) (i:=48) (u:=11) (Strip.summit (Summit.grid gate11at48)) <|
  Boundary.push (P:=Wall) (i:=49) (u:=11) (Strip.summit (Summit.grid gate11at49)) <|
  Boundary.push (P:=Wall) (i:=50) (u:=11) (Strip.summit (Summit.grid gate11at50)) <|
  Boundary.push (P:=Wall) (i:=51) (u:=11) (Strip.summit (Summit.grid gate11at51)) <|
  Boundary.stop
theorem edge12 : Boundary Wall 12 28 49 :=
  Boundary.push (P:=Wall) (i:=28) (u:=12) (Strip.join strip14at24936 (Strip.join strip115at65000 (Strip.peak (b:=28) (u:=12) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast12at28)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=29) (u:=12) (Strip.join strip15at25020 (Strip.join strip160at65000 (Strip.peak (b:=29) (u:=12) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast12at29)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=30) (u:=12) (Strip.join strip16at25020 (Strip.join strip164at65000 (Strip.peak (b:=30) (u:=12) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast12at30)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=31) (u:=12) (Strip.join strip17at25020 (Strip.join strip170at65000 (Strip.peak (b:=31) (u:=12) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast12at31)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=32) (u:=12) (Strip.join strip18at25020 (Strip.join strip176at65000 (Strip.peak (b:=32) (u:=12) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast12at32)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=33) (u:=12) (Strip.join strip19at25020 (Strip.join strip179at65000 (Strip.peak (b:=33) (u:=12) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast12at33)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=34) (u:=12) (Strip.join strip20at25020 (Strip.join strip184at65000 (Strip.peak (b:=34) (u:=12) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast12at34)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=35) (u:=12) (Strip.join strip21at25020 (Strip.join strip187at65000 (Strip.summit frost12at35) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=36) (u:=12) (Strip.join strip22at25020 (Strip.join strip190at65000 (Strip.summit frost12at36) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=37) (u:=12) (Strip.join strip23at25020 (Strip.summit frost12at37) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=38) (u:=12) (Strip.join strip24at25020 (Strip.summit frost12at38) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=39) (u:=12) (Strip.join strip25at25020 (Strip.summit frost12at39) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=40) (u:=12) (Strip.join strip26at25020 (Strip.summit frost12at40) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=41) (u:=12) (Strip.summit (Summit.grid gate12at41)) <|
  Boundary.push (P:=Wall) (i:=42) (u:=12) (Strip.summit (Summit.grid gate12at42)) <|
  Boundary.push (P:=Wall) (i:=43) (u:=12) (Strip.summit (Summit.grid gate12at43)) <|
  Boundary.push (P:=Wall) (i:=44) (u:=12) (Strip.summit (Summit.grid gate12at44)) <|
  Boundary.push (P:=Wall) (i:=45) (u:=12) (Strip.summit (Summit.grid gate12at45)) <|
  Boundary.push (P:=Wall) (i:=46) (u:=12) (Strip.summit (Summit.grid gate12at46)) <|
  Boundary.push (P:=Wall) (i:=47) (u:=12) (Strip.summit (Summit.grid gate12at47)) <|
  Boundary.push (P:=Wall) (i:=48) (u:=12) (Strip.summit (Summit.grid gate12at48)) <|
  Boundary.stop
end Pine71.Credits
