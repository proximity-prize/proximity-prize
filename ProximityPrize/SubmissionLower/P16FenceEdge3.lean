import ProximityPrize.SubmissionLower.P17LeadBoundGroup
import ProximityPrize.SubmissionLower.P17FenceBirch3Group
import ProximityPrize.SubmissionLower.P17FenceBirch4Group
import ProximityPrize.SubmissionLower.P17FenceBirch3Group
import ProximityPrize.SubmissionLower.P17ShoreGridGroup
import ProximityPrize.SubmissionLower.P17FenceHill0Group
import ProximityPrize.SubmissionLower.P17FenceHill10Group
import ProximityPrize.SubmissionLower.P17FenceHill10Group
import ProximityPrize.SubmissionLower.P17FenceHill10Group
import ProximityPrize.SubmissionLower.P17FenceHill0Group
import ProximityPrize.SubmissionLower.P17FenceHill3Group
import ProximityPrize.SubmissionLower.P17FenceHill3Group
import ProximityPrize.SubmissionLower.P17FenceHill3Group
import ProximityPrize.SubmissionLower.P16FenceHill7
import ProximityPrize.SubmissionLower.P17FenceHill3Group
import ProximityPrize.SubmissionLower.P17FenceHill3Group
import ProximityPrize.SubmissionLower.P17FenceIce1Group
import ProximityPrize.SubmissionLower.P17FenceIce1Group
import ProximityPrize.SubmissionLower.P17FenceTree2Group
import ProximityPrize.SubmissionLower.P17FenceTree2Group
import ProximityPrize.SubmissionLower.P17FenceTree4Group
import ProximityPrize.SubmissionLower.P17FenceTree4Group
import ProximityPrize.SubmissionLower.P17FenceTree4Group
import ProximityPrize.SubmissionLower.P17FenceTree7Group

set_option linter.all false
set_option Elab.async false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4800000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact Tests Raw Layers
theorem edge13 : Boundary Wall 13 5 46 :=
  Boundary.push (P:=Wall) (i:=5) (u:=13) (Strip.join strip27at19642 (Strip.join strip104at65000 (Strip.peak (b:=5) (u:=13) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast13at5)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=6) (u:=13) (Strip.join strip28at19933 (Strip.join strip105at65000 (Strip.peak (b:=6) (u:=13) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast13at6)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=7) (u:=13) (Strip.join strip29at20224 (Strip.join strip119at65000 (Strip.peak (b:=7) (u:=13) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast13at7)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=8) (u:=13) (Strip.join strip30at20515 (Strip.join strip121at65000 (Strip.peak (b:=8) (u:=13) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast13at8)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=9) (u:=13) (Strip.join strip31at20806 (Strip.join strip106at65000 (Strip.peak (b:=9) (u:=13) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast13at9)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=10) (u:=13) (Strip.join strip32at21097 (Strip.join strip124at65000 (Strip.peak (b:=10) (u:=13) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast13at10)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=11) (u:=13) (Strip.join strip33at21388 (Strip.join strip126at65000 (Strip.peak (b:=11) (u:=13) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast13at11)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=12) (u:=13) (Strip.join strip34at21679 (Strip.join strip128at65000 (Strip.peak (b:=12) (u:=13) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast13at12)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=13) (u:=13) (Strip.join strip35at21970 (Strip.join strip130at65000 (Strip.peak (b:=13) (u:=13) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast13at13)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=14) (u:=13) (Strip.join strip36at22261 (Strip.join strip132at65000 (Strip.peak (b:=14) (u:=13) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast13at14)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=15) (u:=13) (Strip.join strip37at22552 (Strip.join strip134at65000 (Strip.peak (b:=15) (u:=13) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast13at15)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=16) (u:=13) (Strip.join strip38at22843 (Strip.join strip136at65000 (Strip.peak (b:=16) (u:=13) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast13at16)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=17) (u:=13) (Strip.join strip39at23134 (Strip.join strip138at65000 (Strip.peak (b:=17) (u:=13) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast13at17)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=18) (u:=13) (Strip.join strip40at23425 (Strip.join strip140at65000 (Strip.peak (b:=18) (u:=13) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast13at18)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=19) (u:=13) (Strip.join strip41at23716 (Strip.join strip142at65000 (Strip.peak (b:=19) (u:=13) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast13at19)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=20) (u:=13) (Strip.join strip42at24007 (Strip.join strip144at65000 (Strip.peak (b:=20) (u:=13) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast13at20)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=21) (u:=13) (Strip.join strip43at24298 (Strip.join strip146at65000 (Strip.peak (b:=21) (u:=13) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast13at21)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=22) (u:=13) (Strip.join strip44at24589 (Strip.join strip147at65000 (Strip.peak (b:=22) (u:=13) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast13at22)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=23) (u:=13) (Strip.join strip45at24880 (Strip.join strip149at65000 (Strip.peak (b:=23) (u:=13) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast13at23)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=24) (u:=13) (Strip.join strip46at25171 (Strip.join strip151at65000 (Strip.peak (b:=24) (u:=13) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast13at24)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=25) (u:=13) (Strip.join strip47at25462 (Strip.join strip107at65000 (Strip.peak (b:=25) (u:=13) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast13at25)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=26) (u:=13) (Strip.join strip48at25753 (Strip.join strip154at65000 (Strip.peak (b:=26) (u:=13) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast13at26)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=27) (u:=13) (Strip.join strip49at26044 (Strip.join strip156at65000 (Strip.peak (b:=27) (u:=13) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast13at27)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=28) (u:=13) (Strip.join strip50at26335 (Strip.join strip159at65000 (Strip.peak (b:=28) (u:=13) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast13at28)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=29) (u:=13) (Strip.join strip51at26626 (Strip.join strip161at65000 (Strip.peak (b:=29) (u:=13) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast13at29)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=30) (u:=13) (Strip.join strip52at26917 (Strip.join strip165at65000 (Strip.join strip166at226000 (Strip.peak (b:=30) (u:=13) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast13at30)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=31) (u:=13) (Strip.join strip53at27105 (Strip.join strip171at65000 (Strip.join strip172at226000 (Strip.peak (b:=31) (u:=13) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast13at31)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=32) (u:=13) (Strip.join strip54at27105 (Strip.join strip108at65000 (Strip.join strip109at226000 (Strip.peak (b:=32) (u:=13) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast13at32)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=33) (u:=13) (Strip.join strip55at27105 (Strip.join strip180at65000 (Strip.peak (b:=33) (u:=13) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast13at33)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=34) (u:=13) (Strip.join strip56at27105 (Strip.join strip185at65000 (Strip.peak (b:=34) (u:=13) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast13at34)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=35) (u:=13) (Strip.join strip57at27105 (Strip.join strip188at65000 (Strip.summit frost13at35) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=36) (u:=13) (Strip.join strip58at27105 (Strip.join strip191at65000 (Strip.summit frost13at36) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=37) (u:=13) (Strip.join strip59at27105 (Strip.join strip193at65000 (Strip.summit frost13at37) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=38) (u:=13) (Strip.join strip60at27105 (Strip.join strip195at65000 (Strip.summit frost13at38) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=39) (u:=13) (Strip.join strip61at27105 (Strip.summit frost13at39) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=40) (u:=13) (Strip.join strip62at27105 (Strip.summit frost13at40) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=41) (u:=13) (Strip.join strip63at27105 (Strip.summit frost13at41) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=42) (u:=13) (Strip.join strip64at27105 (Strip.summit frost13at42) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=43) (u:=13) (Strip.summit (Summit.grid gate13at43)) <|
  Boundary.push (P:=Wall) (i:=44) (u:=13) (Strip.summit (Summit.grid gate13at44)) <|
  Boundary.push (P:=Wall) (i:=45) (u:=13) (Strip.join strip65at27105 (Strip.summit frost13at45) (by decide +kernel)) <|
  Boundary.stop
end Pine71.Credits
