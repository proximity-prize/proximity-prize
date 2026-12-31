import ProximityPrize.SubmissionLower.P17CreditAsh0Group
import ProximityPrize.SubmissionLower.P17CreditElm0Group
import ProximityPrize.SubmissionLower.P17CreditToll1Group
import ProximityPrize.SubmissionLower.P17CreditToll5Group
import ProximityPrize.SubmissionLower.P17FenceAspen0Group
import ProximityPrize.SubmissionLower.P17FenceSoloGroup
import ProximityPrize.SubmissionLower.P17FenceTax0Group
import ProximityPrize.SubmissionLower.P17LeadBoundGroup
import ProximityPrize.SubmissionLower.P17FenceBirch0Group
import ProximityPrize.SubmissionLower.P17ShoreGridGroup

section PartP16FenceHill0
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 35000000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact Tests Raw Layers

def rally0at65000 : Offers 28 8 65000000000000000 := book [
  (10,[lone ash10,lone ash10,lone ash10,lone ash10,lone ash10]),
  (5,[lone ash25,lone ash25,lone ash10,lone ash10,lone ash10,lone ash10,lone ash10,lone ash10,lone ash10,lone elm47]),
  (2,[lone ash25,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33]),
  (2,[lone elm38,duo elm38 stoneBid37,duo stoneBid37 stoneBid22,lone stoneBid37,duo stoneBid37 stoneBid22])]
theorem strip0at65000 : Strip 28 8 65000000000000000 93000000000000000 :=
  Strip.prove (x:=65000000000000000) (d:=2232) (I:=rally0at65000) (Spectrum.ready28_8_65000_184_77) (by decide)
    logTag0Pass (by decide +kernel)

def rally1at65000 : Offers 30 9 65000000000000000 := book [
  (10,[lone ash10,lone ash10,lone ash10,lone ash10]),
  (5,[lone ash10,lone ash10,lone ash10,lone ash10,lone ash10]),
  (2,[lone elm38,lone elm38,lone elm38,lone elm38])]
theorem strip1at65000 : Strip 30 9 65000000000000000 93000000000000000 :=
  Strip.prove (x:=65000000000000000) (d:=2232) (I:=rally1at65000) (Spectrum.ready30_9_65000_184_77) (by decide)
    logTag1Pass (by decide +kernel)

def rally2at18765 : Offers 31 9 18765000000000000 := book [
  (11,[lone ash30,lone ash30,lone ash30,lone elm59]),
  (6,[lone ash16,lone ash16,lone ash16,lone ash16,lone ash16,lone ash16,lone stoneBid104,lone stoneBid104,lone elm59,lone elm59,lone elm59]),
  (2,[lone elm2,lone elm2,lone ash38,lone ash38,lone ash38,lone ash38,lone ash38,lone ash38,lone ash38,lone ash38,lone elm38,lone stoneBid46]),
  (2,[lone elm2,lone elm2,lone ash38,lone ash38,lone ash38,lone ash38,lone ash38,lone ash38]),
  (3,[lone elm2,lone stoneBid42])]
theorem strip2at18765 : Strip 31 9 18765000000000000 65000000000000000 :=
  Strip.prove (x:=18765000000000000) (d:=2596) (I:=rally2at18765) (Spectrum.ready31_9_18765_184_77) (by decide)
    logTag2Pass (by decide +kernel)

def rally3at20850 : Offers 31 10 20850000000000000 := book [
  (11,[lone ash16,lone stoneBid104,lone stoneBid104,lone elm59]),
  (6,[lone elm2,lone elm2,lone elm2,lone elm2,lone ash38,lone ash38,lone ash38,lone stoneBid46,lone stoneBid46,lone stoneBid46]),
  (2,[lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone ash38,lone ash38]),
  (2,[lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2])]
theorem strip3at20850 : Strip 31 10 20850000000000000 65000000000000000 :=
  Strip.prove (x:=20850000000000000) (d:=2596) (I:=rally3at20850) (Spectrum.ready31_10_20850_184_77) (by decide)
    logTag3Pass (by decide +kernel)

def rally4at20850 : Offers 32 10 20850000000000000 := book [
  (11,[lone stoneBid104,lone stoneBid104,lone stoneBid108,lone elm59]),
  (6,[lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone stoneBid46,lone stoneBid46,lone stoneBid46,lone stoneBid46]),
  (2,[lone ash12,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2]),
  (2,[lone ash12,lone ash12,lone elm2,lone elm2,lone elm2,lone elm2])]
theorem strip4at20850 : Strip 32 10 20850000000000000 65000000000000000 :=
  Strip.prove (x:=20850000000000000) (d:=2596) (I:=rally4at20850) (Spectrum.ready32_10_20850_184_77) (by decide)
    logTag4Pass (by decide +kernel)

def rally5at20850 : Offers 33 10 20850000000000000 := book [
  (11,[lone stoneBid147,lone stoneBid108,lone stoneBid108,lone elm59]),
  (6,[lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone stoneBid46,lone stoneBid46,lone stoneBid46,lone stoneBid46,lone stoneBid46]),
  (2,[lone ash12,lone ash12,lone ash12,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone stoneBid46]),
  (2,[lone ash12,lone ash12,lone stoneBid92,lone elm2,lone elm2])]
theorem strip5at20850 : Strip 33 10 20850000000000000 65000000000000000 :=
  Strip.prove (x:=20850000000000000) (d:=2596) (I:=rally5at20850) (Spectrum.ready33_10_20850_184_77) (by decide)
    logTag5Pass (by decide +kernel)

def rally6at20850 : Offers 34 10 20850000000000000 := book [
  (11,[lone stoneBid108,lone stoneBid108,lone stoneBid108,lone elm59]),
  (6,[lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone stoneBid46,lone stoneBid46,lone stoneBid46,lone stoneBid46]),
  (2,[lone ash12,lone ash12,lone ash12,lone ash12,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2]),
  (2,[lone ash12,lone stoneBid92,lone stoneBid92,lone stoneBid98,lone stoneBid98])]
theorem strip6at20850 : Strip 34 10 20850000000000000 65000000000000000 :=
  Strip.prove (x:=20850000000000000) (d:=2596) (I:=rally6at20850) (Spectrum.ready34_10_20850_184_77) (by decide)
    logTag6Pass (by decide +kernel)

def rally7at22935 : Offers 31 11 22935000000000000 := book [
  (11,[lone elm2,lone elm2,lone stoneBid46,lone stoneBid46]),
  (6,[lone ash12,lone ash12,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone stoneBid46,lone stoneBid46,lone stoneBid46]),
  (2,[lone ash12,lone ash12,lone ash12,lone ash12,lone stoneBid92,lone stoneBid92,lone elm2,lone elm2,lone elm2]),
  (2,[lone stoneBid60,lone stoneBid60,lone stoneBid60,lone stoneBid60,lone stoneBid60])]
theorem strip7at22935 : Strip 31 11 22935000000000000 65000000000000000 :=
  Strip.prove (x:=22935000000000000) (d:=2596) (I:=rally7at22935) (Spectrum.ready31_11_22935_184_77) (by decide)
    logTag7Pass (by decide +kernel)

def rally8at22935 : Offers 32 11 22935000000000000 := book [
  (11,[lone elm2,lone stoneBid46,lone stoneBid46,lone stoneBid46]),
  (6,[lone ash12,lone ash12,lone ash12,lone elm2,lone elm2,lone elm2,lone stoneBid46,lone stoneBid46,lone stoneBid46]),
  (2,[lone ash12,lone ash12,lone ash12,lone stoneBid92,lone stoneBid92,lone stoneBid98,lone stoneBid98,lone stoneBid98,lone elm2]),
  (2,[lone stoneBid60,lone stoneBid60,lone stoneBid60,lone stoneBid60])]
theorem strip8at22935 : Strip 32 11 22935000000000000 65000000000000000 :=
  Strip.prove (x:=22935000000000000) (d:=2596) (I:=rally8at22935) (Spectrum.ready32_11_22935_184_77) (by decide)
    logTag8Pass (by decide +kernel)

def rally9at22935 : Offers 33 11 22935000000000000 := book [
  (11,[lone stoneBid46,lone stoneBid46,lone stoneBid46,lone elm52]),
  (6,[lone ash12,lone ash12,lone ash12,lone ash12,lone stoneBid105,lone stoneBid46,lone stoneBid46,lone stoneBid46,lone stoneBid46]),
  (2,[lone ash12,lone ash12,lone stoneBid92,lone stoneBid92,lone stoneBid98,lone stoneBid98,lone stoneBid98,lone stoneBid98,lone stoneBid105]),
  (2,[lone stoneBid60,lone stoneBid60,lone stoneBid60,lone stoneBid60])]
theorem strip9at22935 : Strip 33 11 22935000000000000 65000000000000000 :=
  Strip.prove (x:=22935000000000000) (d:=2596) (I:=rally9at22935) (Spectrum.ready33_11_22935_184_77) (by decide)
    logTag9Pass (by decide +kernel)

def rally10at22935 : Offers 34 11 22935000000000000 := book [
  (11,[lone stoneBid109,lone stoneBid110,lone stoneBid110,lone elm52]),
  (6,[lone ash12,lone ash12,lone ash12,lone stoneBid105,lone stoneBid105,lone stoneBid46,lone stoneBid46,lone stoneBid46,lone stoneBid46]),
  (2,[lone stoneBid134,lone stoneBid92,lone stoneBid92,lone stoneBid98,lone stoneBid98,lone stoneBid98,lone stoneBid98,lone stoneBid105,lone stoneBid106]),
  (2,[lone stoneBid88,lone stoneBid60,lone stoneBid60,lone stoneBid60])]
theorem strip10at22935 : Strip 34 11 22935000000000000 65000000000000000 :=
  Strip.prove (x:=22935000000000000) (d:=2596) (I:=rally10at22935) (Spectrum.ready34_11_22935_184_77) (by decide)
    logTag10Pass (by decide +kernel)

def rally11at22935 : Offers 35 11 22935000000000000 := book [
  (11,[lone stoneBid110,lone stoneBid110,lone stoneBid114,lone elm52]),
  (6,[lone ash12,lone ash12,lone stoneBid105,lone stoneBid105,lone stoneBid105,lone stoneBid110,lone stoneBid113,lone stoneBid115,lone elm24]),
  (2,[lone stoneBid92,lone stoneBid92,lone stoneBid98,lone stoneBid98,lone stoneBid98,lone stoneBid98,lone stoneBid105,lone stoneBid106,lone stoneBid106]),
  (2,[lone stoneBid93,lone stoneBid93,lone stoneBid60,lone stoneBid60])]
theorem strip11at22935 : Strip 35 11 22935000000000000 65000000000000000 :=
  Strip.prove (x:=22935000000000000) (d:=2596) (I:=rally11at22935) (Spectrum.ready35_11_22935_184_77) (by decide)
    logTag11Pass (by decide +kernel)

def rally12at22935 : Offers 36 11 22935000000000000 := book [
  (11,[lone stoneBid148,lone stoneBid114,lone stoneBid114,lone elm52]),
  (6,[lone ash12,lone stoneBid105,lone stoneBid105,lone stoneBid105,lone stoneBid105,lone stoneBid113,lone stoneBid115,lone stoneBid115,lone elm24]),
  (2,[lone stoneBid137,lone stoneBid98,lone stoneBid98,lone stoneBid98,lone stoneBid98,lone stoneBid105,lone stoneBid106,lone stoneBid106,lone stoneBid111]),
  (2,[lone stoneBid93,lone stoneBid99,lone stoneBid99,lone stoneBid60])]
theorem strip12at22935 : Strip 36 11 22935000000000000 65000000000000000 :=
  Strip.prove (x:=22935000000000000) (d:=2596) (I:=rally12at22935) (Spectrum.ready36_11_22935_184_77) (by decide)
    logTag12Pass (by decide +kernel)

def rally13at22935 : Offers 37 11 22935000000000000 := book [
  (11,[lone stoneBid114,lone stoneBid114,lone stoneBid114,lone stoneBid114]),
  (6,[lone stoneBid105,lone stoneBid105,lone stoneBid105,lone stoneBid105,lone stoneBid105,lone stoneBid115,lone stoneBid115,lone stoneBid117]),
  (2,[lone stoneBid98,lone stoneBid98,lone stoneBid98,lone stoneBid98,lone stoneBid105,lone stoneBid106,lone stoneBid106,lone stoneBid111,lone stoneBid111]),
  (2,[lone stoneBid99,lone stoneBid99,lone stoneBid102,lone stoneBid103])]
theorem strip13at22935 : Strip 37 11 22935000000000000 65000000000000000 :=
  Strip.prove (x:=22935000000000000) (d:=2596) (I:=rally13at22935) (Spectrum.ready37_11_22935_184_77) (by decide)
    logTag13Pass (by decide +kernel)

def rally14at24936 : Offers 28 12 24936000000000000 := book [
  (11,[lone ash12,lone ash12,lone ash12,lone elm24]),
  (6,[lone ash12,lone ash12,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone elm24]),
  (2,[lone ash12,lone ash12,lone stoneBid60,lone stoneBid60,lone stoneBid60,lone stoneBid60,lone stoneBid60,lone stoneBid60,lone stoneBid60]),
  (2,[lone stoneBid59,lone stoneBid59,lone stoneBid61])]
theorem strip14at24936 : Strip 28 12 24936000000000000 65000000000000000 :=
  Strip.prove (x:=24936000000000000) (d:=2596) (I:=rally14at24936) (Spectrum.ready28_12_24936_184_77) (by decide)
    logTag14Pass (by decide +kernel)

def rally15at25020 : Offers 29 12 25020000000000000 := book [
  (11,[lone ash12,lone ash12,lone ash12,lone elm24]),
  (6,[lone ash12,lone ash12,lone ash12,lone ash12,lone elm2,lone elm2,lone elm2,lone elm2,lone elm24]),
  (2,[lone ash12,lone stoneBid60,lone stoneBid60,lone stoneBid60,lone stoneBid60,lone stoneBid60,lone stoneBid60,lone stoneBid60,lone stoneBid60]),
  (2,[lone stoneBid59,lone stoneBid61,lone stoneBid61])]
theorem strip15at25020 : Strip 29 12 25020000000000000 65000000000000000 :=
  Strip.prove (x:=25020000000000000) (d:=2596) (I:=rally15at25020) (Spectrum.ready29_12_25020_184_77) (by decide)
    logTag15Pass (by decide +kernel)
end Pine71.Credits
end PartP16FenceHill0

section PartP16FenceEdge1
set_option linter.all false
set_option Elab.async false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4800000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact Tests Raw Layers
theorem edge5 : Boundary Wall 5 21 61 :=
  Boundary.push (P:=Wall) (i:=21) (u:=5) (Strip.summit (Summit.grid gate5at21)) <|
  Boundary.push (P:=Wall) (i:=22) (u:=5) (Strip.summit (Summit.grid gate5at22)) <|
  Boundary.push (P:=Wall) (i:=23) (u:=5) (Strip.summit (Summit.grid gate5at23)) <|
  Boundary.push (P:=Wall) (i:=24) (u:=5) (Strip.summit (Summit.grid gate5at24)) <|
  Boundary.push (P:=Wall) (i:=25) (u:=5) (Strip.summit (Summit.grid gate5at25)) <|
  Boundary.push (P:=Wall) (i:=26) (u:=5) (Strip.summit (Summit.grid gate5at26)) <|
  Boundary.push (P:=Wall) (i:=27) (u:=5) (Strip.summit (Summit.grid gate5at27)) <|
  Boundary.push (P:=Wall) (i:=28) (u:=5) (Strip.summit (Summit.grid gate5at28)) <|
  Boundary.push (P:=Wall) (i:=29) (u:=5) (Strip.summit (Summit.grid gate5at29)) <|
  Boundary.push (P:=Wall) (i:=30) (u:=5) (Strip.summit (Summit.grid gate5at30)) <|
  Boundary.push (P:=Wall) (i:=31) (u:=5) (Strip.summit (Summit.grid gate5at31)) <|
  Boundary.push (P:=Wall) (i:=32) (u:=5) (Strip.summit (Summit.grid gate5at32)) <|
  Boundary.push (P:=Wall) (i:=33) (u:=5) (Strip.summit (Summit.grid gate5at33)) <|
  Boundary.push (P:=Wall) (i:=34) (u:=5) (Strip.summit (Summit.grid gate5at34)) <|
  Boundary.push (P:=Wall) (i:=35) (u:=5) (Strip.summit (Summit.grid gate5at35)) <|
  Boundary.push (P:=Wall) (i:=36) (u:=5) (Strip.summit (Summit.grid gate5at36)) <|
  Boundary.push (P:=Wall) (i:=37) (u:=5) (Strip.summit (Summit.grid gate5at37)) <|
  Boundary.push (P:=Wall) (i:=38) (u:=5) (Strip.summit (Summit.grid gate5at38)) <|
  Boundary.push (P:=Wall) (i:=39) (u:=5) (Strip.summit (Summit.grid gate5at39)) <|
  Boundary.push (P:=Wall) (i:=40) (u:=5) (Strip.summit (Summit.grid gate5at40)) <|
  Boundary.push (P:=Wall) (i:=41) (u:=5) (Strip.summit (Summit.grid gate5at41)) <|
  Boundary.push (P:=Wall) (i:=42) (u:=5) (Strip.summit (Summit.grid gate5at42)) <|
  Boundary.push (P:=Wall) (i:=43) (u:=5) (Strip.summit (Summit.grid gate5at43)) <|
  Boundary.push (P:=Wall) (i:=44) (u:=5) (Strip.summit (Summit.grid gate5at44)) <|
  Boundary.push (P:=Wall) (i:=45) (u:=5) (Strip.summit (Summit.grid gate5at45)) <|
  Boundary.push (P:=Wall) (i:=46) (u:=5) (Strip.summit (Summit.grid gate5at46)) <|
  Boundary.push (P:=Wall) (i:=47) (u:=5) (Strip.summit (Summit.grid gate5at47)) <|
  Boundary.push (P:=Wall) (i:=48) (u:=5) (Strip.summit (Summit.grid gate5at48)) <|
  Boundary.push (P:=Wall) (i:=49) (u:=5) (Strip.summit (Summit.grid gate5at49)) <|
  Boundary.push (P:=Wall) (i:=50) (u:=5) (Strip.summit (Summit.grid gate5at50)) <|
  Boundary.push (P:=Wall) (i:=51) (u:=5) (Strip.summit (Summit.grid gate5at51)) <|
  Boundary.push (P:=Wall) (i:=52) (u:=5) (Strip.summit (Summit.grid gate5at52)) <|
  Boundary.push (P:=Wall) (i:=53) (u:=5) (Strip.summit (Summit.grid gate5at53)) <|
  Boundary.push (P:=Wall) (i:=54) (u:=5) (Strip.summit (Summit.grid gate5at54)) <|
  Boundary.push (P:=Wall) (i:=55) (u:=5) (Strip.summit (Summit.grid gate5at55)) <|
  Boundary.push (P:=Wall) (i:=56) (u:=5) (Strip.summit (Summit.grid gate5at56)) <|
  Boundary.push (P:=Wall) (i:=57) (u:=5) (Strip.summit (Summit.grid gate5at57)) <|
  Boundary.push (P:=Wall) (i:=58) (u:=5) (Strip.summit (Summit.grid gate5at58)) <|
  Boundary.push (P:=Wall) (i:=59) (u:=5) (Strip.summit (Summit.grid gate5at59)) <|
  Boundary.push (P:=Wall) (i:=60) (u:=5) (Strip.summit (Summit.grid gate5at60)) <|
  Boundary.stop
theorem edge6 : Boundary Wall 6 23 59 :=
  Boundary.push (P:=Wall) (i:=23) (u:=6) (Strip.peak (b:=23) (u:=6) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast6at23)) <|
  Boundary.push (P:=Wall) (i:=24) (u:=6) (Strip.summit (Summit.grid gate6at24)) <|
  Boundary.push (P:=Wall) (i:=25) (u:=6) (Strip.summit (Summit.grid gate6at25)) <|
  Boundary.push (P:=Wall) (i:=26) (u:=6) (Strip.summit (Summit.grid gate6at26)) <|
  Boundary.push (P:=Wall) (i:=27) (u:=6) (Strip.summit (Summit.grid gate6at27)) <|
  Boundary.push (P:=Wall) (i:=28) (u:=6) (Strip.summit (Summit.grid gate6at28)) <|
  Boundary.push (P:=Wall) (i:=29) (u:=6) (Strip.summit (Summit.grid gate6at29)) <|
  Boundary.push (P:=Wall) (i:=30) (u:=6) (Strip.summit (Summit.grid gate6at30)) <|
  Boundary.push (P:=Wall) (i:=31) (u:=6) (Strip.summit (Summit.grid gate6at31)) <|
  Boundary.push (P:=Wall) (i:=32) (u:=6) (Strip.summit (Summit.grid gate6at32)) <|
  Boundary.push (P:=Wall) (i:=33) (u:=6) (Strip.summit (Summit.grid gate6at33)) <|
  Boundary.push (P:=Wall) (i:=34) (u:=6) (Strip.summit (Summit.grid gate6at34)) <|
  Boundary.push (P:=Wall) (i:=35) (u:=6) (Strip.summit (Summit.grid gate6at35)) <|
  Boundary.push (P:=Wall) (i:=36) (u:=6) (Strip.summit (Summit.grid gate6at36)) <|
  Boundary.push (P:=Wall) (i:=37) (u:=6) (Strip.summit (Summit.grid gate6at37)) <|
  Boundary.push (P:=Wall) (i:=38) (u:=6) (Strip.summit (Summit.grid gate6at38)) <|
  Boundary.push (P:=Wall) (i:=39) (u:=6) (Strip.summit (Summit.grid gate6at39)) <|
  Boundary.push (P:=Wall) (i:=40) (u:=6) (Strip.summit (Summit.grid gate6at40)) <|
  Boundary.push (P:=Wall) (i:=41) (u:=6) (Strip.summit (Summit.grid gate6at41)) <|
  Boundary.push (P:=Wall) (i:=42) (u:=6) (Strip.summit (Summit.grid gate6at42)) <|
  Boundary.push (P:=Wall) (i:=43) (u:=6) (Strip.summit (Summit.grid gate6at43)) <|
  Boundary.push (P:=Wall) (i:=44) (u:=6) (Strip.summit (Summit.grid gate6at44)) <|
  Boundary.push (P:=Wall) (i:=45) (u:=6) (Strip.summit (Summit.grid gate6at45)) <|
  Boundary.push (P:=Wall) (i:=46) (u:=6) (Strip.summit (Summit.grid gate6at46)) <|
  Boundary.push (P:=Wall) (i:=47) (u:=6) (Strip.summit (Summit.grid gate6at47)) <|
  Boundary.push (P:=Wall) (i:=48) (u:=6) (Strip.summit (Summit.grid gate6at48)) <|
  Boundary.push (P:=Wall) (i:=49) (u:=6) (Strip.summit (Summit.grid gate6at49)) <|
  Boundary.push (P:=Wall) (i:=50) (u:=6) (Strip.summit (Summit.grid gate6at50)) <|
  Boundary.push (P:=Wall) (i:=51) (u:=6) (Strip.summit (Summit.grid gate6at51)) <|
  Boundary.push (P:=Wall) (i:=52) (u:=6) (Strip.summit (Summit.grid gate6at52)) <|
  Boundary.push (P:=Wall) (i:=53) (u:=6) (Strip.summit (Summit.grid gate6at53)) <|
  Boundary.push (P:=Wall) (i:=54) (u:=6) (Strip.summit (Summit.grid gate6at54)) <|
  Boundary.push (P:=Wall) (i:=55) (u:=6) (Strip.summit (Summit.grid gate6at55)) <|
  Boundary.push (P:=Wall) (i:=56) (u:=6) (Strip.summit (Summit.grid gate6at56)) <|
  Boundary.push (P:=Wall) (i:=57) (u:=6) (Strip.summit (Summit.grid gate6at57)) <|
  Boundary.push (P:=Wall) (i:=58) (u:=6) (Strip.summit (Summit.grid gate6at58)) <|
  Boundary.stop
theorem edge7 : Boundary Wall 7 26 58 :=
  Boundary.push (P:=Wall) (i:=26) (u:=7) (Strip.summit (Summit.grid gate7at26)) <|
  Boundary.push (P:=Wall) (i:=27) (u:=7) (Strip.summit (Summit.grid gate7at27)) <|
  Boundary.push (P:=Wall) (i:=28) (u:=7) (Strip.summit (Summit.grid gate7at28)) <|
  Boundary.push (P:=Wall) (i:=29) (u:=7) (Strip.summit (Summit.grid gate7at29)) <|
  Boundary.push (P:=Wall) (i:=30) (u:=7) (Strip.summit (Summit.grid gate7at30)) <|
  Boundary.push (P:=Wall) (i:=31) (u:=7) (Strip.summit (Summit.grid gate7at31)) <|
  Boundary.push (P:=Wall) (i:=32) (u:=7) (Strip.summit (Summit.grid gate7at32)) <|
  Boundary.push (P:=Wall) (i:=33) (u:=7) (Strip.summit (Summit.grid gate7at33)) <|
  Boundary.push (P:=Wall) (i:=34) (u:=7) (Strip.summit (Summit.grid gate7at34)) <|
  Boundary.push (P:=Wall) (i:=35) (u:=7) (Strip.summit (Summit.grid gate7at35)) <|
  Boundary.push (P:=Wall) (i:=36) (u:=7) (Strip.summit (Summit.grid gate7at36)) <|
  Boundary.push (P:=Wall) (i:=37) (u:=7) (Strip.summit (Summit.grid gate7at37)) <|
  Boundary.push (P:=Wall) (i:=38) (u:=7) (Strip.summit (Summit.grid gate7at38)) <|
  Boundary.push (P:=Wall) (i:=39) (u:=7) (Strip.summit (Summit.grid gate7at39)) <|
  Boundary.push (P:=Wall) (i:=40) (u:=7) (Strip.summit (Summit.grid gate7at40)) <|
  Boundary.push (P:=Wall) (i:=41) (u:=7) (Strip.summit (Summit.grid gate7at41)) <|
  Boundary.push (P:=Wall) (i:=42) (u:=7) (Strip.summit (Summit.grid gate7at42)) <|
  Boundary.push (P:=Wall) (i:=43) (u:=7) (Strip.summit (Summit.grid gate7at43)) <|
  Boundary.push (P:=Wall) (i:=44) (u:=7) (Strip.summit (Summit.grid gate7at44)) <|
  Boundary.push (P:=Wall) (i:=45) (u:=7) (Strip.summit (Summit.grid gate7at45)) <|
  Boundary.push (P:=Wall) (i:=46) (u:=7) (Strip.summit (Summit.grid gate7at46)) <|
  Boundary.push (P:=Wall) (i:=47) (u:=7) (Strip.summit (Summit.grid gate7at47)) <|
  Boundary.push (P:=Wall) (i:=48) (u:=7) (Strip.summit (Summit.grid gate7at48)) <|
  Boundary.push (P:=Wall) (i:=49) (u:=7) (Strip.summit (Summit.grid gate7at49)) <|
  Boundary.push (P:=Wall) (i:=50) (u:=7) (Strip.summit (Summit.grid gate7at50)) <|
  Boundary.push (P:=Wall) (i:=51) (u:=7) (Strip.summit (Summit.grid gate7at51)) <|
  Boundary.push (P:=Wall) (i:=52) (u:=7) (Strip.summit (Summit.grid gate7at52)) <|
  Boundary.push (P:=Wall) (i:=53) (u:=7) (Strip.summit (Summit.grid gate7at53)) <|
  Boundary.push (P:=Wall) (i:=54) (u:=7) (Strip.summit (Summit.grid gate7at54)) <|
  Boundary.push (P:=Wall) (i:=55) (u:=7) (Strip.summit (Summit.grid gate7at55)) <|
  Boundary.push (P:=Wall) (i:=56) (u:=7) (Strip.summit (Summit.grid gate7at56)) <|
  Boundary.push (P:=Wall) (i:=57) (u:=7) (Strip.summit (Summit.grid gate7at57)) <|
  Boundary.stop
theorem edge8 : Boundary Wall 8 28 57 :=
  Boundary.push (P:=Wall) (i:=28) (u:=8) (Strip.join strip0at65000 (Strip.peak (b:=28) (u:=8) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast8at28)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=29) (u:=8) (Strip.summit (Summit.grid gate8at29)) <|
  Boundary.push (P:=Wall) (i:=30) (u:=8) (Strip.summit (Summit.grid gate8at30)) <|
  Boundary.push (P:=Wall) (i:=31) (u:=8) (Strip.summit (Summit.grid gate8at31)) <|
  Boundary.push (P:=Wall) (i:=32) (u:=8) (Strip.summit (Summit.grid gate8at32)) <|
  Boundary.push (P:=Wall) (i:=33) (u:=8) (Strip.summit (Summit.grid gate8at33)) <|
  Boundary.push (P:=Wall) (i:=34) (u:=8) (Strip.summit (Summit.grid gate8at34)) <|
  Boundary.push (P:=Wall) (i:=35) (u:=8) (Strip.summit (Summit.grid gate8at35)) <|
  Boundary.push (P:=Wall) (i:=36) (u:=8) (Strip.summit (Summit.grid gate8at36)) <|
  Boundary.push (P:=Wall) (i:=37) (u:=8) (Strip.summit (Summit.grid gate8at37)) <|
  Boundary.push (P:=Wall) (i:=38) (u:=8) (Strip.summit (Summit.grid gate8at38)) <|
  Boundary.push (P:=Wall) (i:=39) (u:=8) (Strip.summit (Summit.grid gate8at39)) <|
  Boundary.push (P:=Wall) (i:=40) (u:=8) (Strip.summit (Summit.grid gate8at40)) <|
  Boundary.push (P:=Wall) (i:=41) (u:=8) (Strip.summit (Summit.grid gate8at41)) <|
  Boundary.push (P:=Wall) (i:=42) (u:=8) (Strip.summit (Summit.grid gate8at42)) <|
  Boundary.push (P:=Wall) (i:=43) (u:=8) (Strip.summit (Summit.grid gate8at43)) <|
  Boundary.push (P:=Wall) (i:=44) (u:=8) (Strip.summit (Summit.grid gate8at44)) <|
  Boundary.push (P:=Wall) (i:=45) (u:=8) (Strip.summit (Summit.grid gate8at45)) <|
  Boundary.push (P:=Wall) (i:=46) (u:=8) (Strip.summit (Summit.grid gate8at46)) <|
  Boundary.push (P:=Wall) (i:=47) (u:=8) (Strip.summit (Summit.grid gate8at47)) <|
  Boundary.push (P:=Wall) (i:=48) (u:=8) (Strip.summit (Summit.grid gate8at48)) <|
  Boundary.push (P:=Wall) (i:=49) (u:=8) (Strip.summit (Summit.grid gate8at49)) <|
  Boundary.push (P:=Wall) (i:=50) (u:=8) (Strip.summit (Summit.grid gate8at50)) <|
  Boundary.push (P:=Wall) (i:=51) (u:=8) (Strip.summit (Summit.grid gate8at51)) <|
  Boundary.push (P:=Wall) (i:=52) (u:=8) (Strip.summit (Summit.grid gate8at52)) <|
  Boundary.push (P:=Wall) (i:=53) (u:=8) (Strip.summit (Summit.grid gate8at53)) <|
  Boundary.push (P:=Wall) (i:=54) (u:=8) (Strip.summit (Summit.grid gate8at54)) <|
  Boundary.push (P:=Wall) (i:=55) (u:=8) (Strip.summit (Summit.grid gate8at55)) <|
  Boundary.push (P:=Wall) (i:=56) (u:=8) (Strip.summit (Summit.grid gate8at56)) <|
  Boundary.stop
end Pine71.Credits
end PartP16FenceEdge1

section PartP16FenceHill1
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 35000000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact Tests Raw Layers

def rally16at25020 : Offers 30 12 25020000000000000 := book [
  (11,[lone ash12,lone ash12,lone stoneBid105,lone elm24]),
  (6,[lone ash12,lone ash12,lone ash12,lone stoneBid98,lone stoneBid98,lone stoneBid98,lone stoneBid98,lone stoneBid105,lone stoneBid46]),
  (2,[lone stoneBid60,lone stoneBid60,lone stoneBid60,lone stoneBid60,lone stoneBid60,lone stoneBid60,lone stoneBid60,lone stoneBid60,lone stoneBid60]),
  (2,[lone stoneBid61,lone stoneBid61,lone stoneBid61])]
theorem strip16at25020 : Strip 30 12 25020000000000000 65000000000000000 :=
  Strip.prove (x:=25020000000000000) (d:=2596) (I:=rally16at25020) (Spectrum.ready30_12_25020_184_77) (by decide)
    logTag16Pass (by decide +kernel)

def rally17at25020 : Offers 31 12 25020000000000000 := book [
  (11,[lone ash12,lone stoneBid105,lone stoneBid105,lone elm52]),
  (6,[lone ash12,lone ash12,lone stoneBid98,lone stoneBid98,lone stoneBid98,lone stoneBid98,lone stoneBid105,lone stoneBid106,lone elm24]),
  (2,[lone stoneBid84,lone stoneBid84,lone stoneBid60,lone stoneBid60,lone stoneBid60,lone stoneBid60,lone stoneBid60,lone stoneBid60,lone stoneBid60]),
  (2,[lone stoneBid61,lone stoneBid61,lone stoneBid61])]
theorem strip17at25020 : Strip 31 12 25020000000000000 65000000000000000 :=
  Strip.prove (x:=25020000000000000) (d:=2596) (I:=rally17at25020) (Spectrum.ready31_12_25020_184_77) (by decide)
    logTag17Pass (by decide +kernel)

def rally18at25020 : Offers 32 12 25020000000000000 := book [
  (11,[lone stoneBid105,lone stoneBid105,lone stoneBid105,lone stoneBid105]),
  (6,[lone ash12,lone stoneBid98,lone stoneBid98,lone stoneBid98,lone stoneBid98,lone stoneBid105,lone stoneBid106,lone stoneBid106,lone elm52]),
  (2,[lone stoneBid133,lone stoneBid88,lone stoneBid88,lone stoneBid60,lone stoneBid60,lone stoneBid60,lone stoneBid60,lone stoneBid60,lone stoneBid60]),
  (2,[lone stoneBid61,lone stoneBid61,lone stoneBid61])]
theorem strip18at25020 : Strip 32 12 25020000000000000 65000000000000000 :=
  Strip.prove (x:=25020000000000000) (d:=2596) (I:=rally18at25020) (Spectrum.ready32_12_25020_184_77) (by decide)
    logTag18Pass (by decide +kernel)

def rally19at25020 : Offers 33 12 25020000000000000 := book [
  (11,[lone stoneBid105,lone stoneBid105,lone stoneBid105,lone stoneBid113]),
  (6,[lone stoneBid98,lone stoneBid98,lone stoneBid98,lone stoneBid98,lone stoneBid105,lone stoneBid106,lone stoneBid106,lone stoneBid111,lone elm52]),
  (2,[lone stoneBid88,lone stoneBid88,lone stoneBid93,lone stoneBid93,lone stoneBid60,lone stoneBid60,lone stoneBid60,lone stoneBid60,lone stoneBid60]),
  (2,[lone stoneBid61,lone stoneBid61,lone stoneBid61,lone stoneBid61])]
theorem strip19at25020 : Strip 33 12 25020000000000000 65000000000000000 :=
  Strip.prove (x:=25020000000000000) (d:=2596) (I:=rally19at25020) (Spectrum.ready33_12_25020_184_77) (by decide)
    logTag19Pass (by decide +kernel)

def rally20at25020 : Offers 34 12 25020000000000000 := book [
  (11,[lone stoneBid105,lone stoneBid105,lone stoneBid113,lone stoneBid115]),
  (6,[lone stoneBid98,lone stoneBid98,lone stoneBid98,lone stoneBid105,lone stoneBid106,lone stoneBid106,lone stoneBid111,lone stoneBid113,lone stoneBid115]),
  (2,[lone stoneBid135,lone stoneBid93,lone stoneBid93,lone stoneBid99,lone stoneBid99,lone stoneBid102,lone stoneBid60,lone stoneBid60,lone stoneBid60]),
  (2,[lone stoneBid89,lone stoneBid61,lone stoneBid61,lone stoneBid61])]
theorem strip20at25020 : Strip 34 12 25020000000000000 65000000000000000 :=
  Strip.prove (x:=25020000000000000) (d:=2596) (I:=rally20at25020) (Spectrum.ready34_12_25020_184_77) (by decide)
    logTag20Pass (by decide +kernel)

def rally21at25020 : Offers 35 12 25020000000000000 := book [
  (11,[lone stoneBid105,lone stoneBid113,lone stoneBid115,lone stoneBid115]),
  (6,[lone stoneBid98,lone stoneBid98,lone stoneBid98,lone stoneBid106,lone stoneBid106,lone stoneBid111,lone stoneBid113,lone stoneBid115,lone stoneBid115]),
  (2,[lone stoneBid93,lone stoneBid93,lone stoneBid99,lone stoneBid99,lone stoneBid102,lone stoneBid103,lone stoneBid103,lone stoneBid106,lone stoneBid60]),
  (2,[lone stoneBid94,lone stoneBid96,lone stoneBid61,lone stoneBid61])]
theorem strip21at25020 : Strip 35 12 25020000000000000 65000000000000000 :=
  Strip.prove (x:=25020000000000000) (d:=2596) (I:=rally21at25020) (Spectrum.ready35_12_25020_184_77) (by decide)
    logTag21Pass (by decide +kernel)

def rally22at25020 : Offers 36 12 25020000000000000 := book [
  (11,[lone stoneBid113,lone stoneBid115,lone stoneBid115,lone stoneBid117]),
  (6,[lone stoneBid142,lone stoneBid98,lone stoneBid106,lone stoneBid106,lone stoneBid111,lone stoneBid113,lone stoneBid115,lone stoneBid115,lone stoneBid117]),
  (2,[lone stoneBid138,lone stoneBid99,lone stoneBid99,lone stoneBid102,lone stoneBid103,lone stoneBid103,lone stoneBid106,lone stoneBid106,lone stoneBid112]),
  (2,[lone stoneBid96,lone stoneBid99,lone stoneBid100,lone stoneBid102])]
theorem strip22at25020 : Strip 36 12 25020000000000000 65000000000000000 :=
  Strip.prove (x:=25020000000000000) (d:=2596) (I:=rally22at25020) (Spectrum.ready36_12_25020_184_77) (by decide)
    logTag22Pass (by decide +kernel)

def rally23at25020 : Offers 37 12 25020000000000000 := book [
  (11,[lone stoneBid115,lone stoneBid115,lone stoneBid117,lone stoneBid118]),
  (6,[lone stoneBid143,lone stoneBid106,lone stoneBid106,lone stoneBid111,lone stoneBid111,lone stoneBid115,lone stoneBid115,lone stoneBid117,lone stoneBid119]),
  (2,[lone stoneBid99,lone stoneBid99,lone stoneBid102,lone stoneBid103,lone stoneBid103,lone stoneBid106,lone stoneBid106,lone stoneBid112,lone stoneBid112]),
  (2,[lone stoneBid99,lone stoneBid100,lone stoneBid102,lone stoneBid63])]
theorem strip23at25020 : Strip 37 12 25020000000000000 65000000000000000 :=
  Strip.prove (x:=25020000000000000) (d:=2596) (I:=rally23at25020) (Spectrum.ready37_12_25020_184_77) (by decide)
    logTag23Pass (by decide +kernel)

def rally24at25020 : Offers 38 12 25020000000000000 := book [
  (11,[lone stoneBid149,lone stoneBid117,lone stoneBid118,lone stoneBid118]),
  (6,[lone stoneBid106,lone stoneBid106,lone stoneBid111,lone stoneBid111,lone stoneBid111,lone stoneBid111,lone stoneBid117,lone stoneBid119,lone stoneBid119]),
  (2,[lone stoneBid140,lone stoneBid102,lone stoneBid103,lone stoneBid103,lone stoneBid103,lone stoneBid106,lone stoneBid112,lone stoneBid112,lone stoneBid116]),
  (2,[lone stoneBid100,lone stoneBid102,lone stoneBid63,lone stoneBid63])]
theorem strip24at25020 : Strip 38 12 25020000000000000 65000000000000000 :=
  Strip.prove (x:=25020000000000000) (d:=2596) (I:=rally24at25020) (Spectrum.ready38_12_25020_184_77) (by decide)
    logTag24Pass (by decide +kernel)

def rally25at25020 : Offers 39 12 25020000000000000 := book [
  (11,[lone stoneBid117,lone stoneBid118,lone stoneBid118,lone stoneBid118]),
  (6,[lone stoneBid144,lone stoneBid111,lone stoneBid111,lone stoneBid111,lone stoneBid111,lone stoneBid117,lone stoneBid119,lone stoneBid119,lone stoneBid121]),
  (2,[lone stoneBid102,lone stoneBid103,lone stoneBid103,lone stoneBid103,lone stoneBid103,lone stoneBid112,lone stoneBid112,lone stoneBid116,lone stoneBid116]),
  (2,[lone stoneBid100,lone stoneBid63,lone stoneBid63,lone stoneBid63])]
theorem strip25at25020 : Strip 39 12 25020000000000000 65000000000000000 :=
  Strip.prove (x:=25020000000000000) (d:=2596) (I:=rally25at25020) (Spectrum.ready39_12_25020_184_77) (by decide)
    logTag25Pass (by decide +kernel)

def rally26at25020 : Offers 40 12 25020000000000000 := book [
  (11,[lone stoneBid118,lone stoneBid118,lone stoneBid118,lone stoneBid118]),
  (6,[lone stoneBid111,lone stoneBid111,lone stoneBid111,lone stoneBid111,lone stoneBid111,lone stoneBid119,lone stoneBid119,lone stoneBid121,lone stoneBid121]),
  (2,[lone stoneBid103,lone stoneBid103,lone stoneBid103,lone stoneBid103,lone stoneBid112,lone stoneBid112,lone stoneBid116,lone stoneBid116,lone stoneBid116]),
  (2,[lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63])]
theorem strip26at25020 : Strip 40 12 25020000000000000 65000000000000000 :=
  Strip.prove (x:=25020000000000000) (d:=2596) (I:=rally26at25020) (Spectrum.ready40_12_25020_184_77) (by decide)
    logTag26Pass (by decide +kernel)

def rally27at19642 : Offers 5 13 19642000000000000 := book [
  (11,[lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42]),
  (6,[lone ash39,lone ash39,lone ash39,lone ash39,lone ash39,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42]),
  (2,[lone ash39,lone ash39,lone ash39,lone stoneBid51,lone stoneBid51,lone stoneBid51,lone stoneBid51,lone stoneBid47,lone stoneBid47,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42]),
  (2,[lone ash39,lone ash39,lone stoneBid50,lone stoneBid51,lone stoneBid52,lone stoneBid53,lone stoneBid54,lone stoneBid34,lone stoneBid34,lone stoneBid28,lone stoneBid28]),
  (3,[lone stoneBid32,lone stoneBid33])]
theorem strip27at19642 : Strip 5 13 19642000000000000 65000000000000000 :=
  Strip.prove (x:=19642000000000000) (d:=2596) (I:=rally27at19642) (Spectrum.ready5_13_19642_184_77) (by decide)
    logTag27Pass (by decide +kernel)

def rally28at19933 : Offers 6 13 19933000000000000 := book [
  (11,[lone stoneBid74,lone stoneBid43,lone stoneBid43,lone stoneBid43]),
  (6,[lone ash39,lone ash39,lone ash39,lone ash39,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42]),
  (2,[lone ash39,lone ash39,lone stoneBid51,lone stoneBid51,lone stoneBid51,lone stoneBid51,lone stoneBid47,lone stoneBid47,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42]),
  (2,[lone ash39,lone stoneBid50,lone stoneBid51,lone stoneBid52,lone stoneBid53,lone stoneBid54,lone stoneBid34,lone stoneBid34,lone stoneBid28,lone stoneBid28]),
  (3,[lone stoneBid33])]
theorem strip28at19933 : Strip 6 13 19933000000000000 65000000000000000 :=
  Strip.prove (x:=19933000000000000) (d:=2596) (I:=rally28at19933) (Spectrum.ready6_13_19933_184_77) (by decide)
    logTag28Pass (by decide +kernel)

def rally29at20224 : Offers 7 13 20224000000000000 := book [
  (11,[lone stoneBid43,lone stoneBid43,lone stoneBid43,lone stoneBid43]),
  (6,[lone ash39,lone ash39,lone ash39,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42]),
  (2,[lone ash39,lone stoneBid51,lone stoneBid51,lone stoneBid51,lone stoneBid51,lone stoneBid47,lone stoneBid47,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42]),
  (2,[lone stoneBid50,lone stoneBid51,lone stoneBid52,lone stoneBid53,lone stoneBid54,lone stoneBid34,lone stoneBid34,lone stoneBid28,lone stoneBid28])]
theorem strip29at20224 : Strip 7 13 20224000000000000 65000000000000000 :=
  Strip.prove (x:=20224000000000000) (d:=2596) (I:=rally29at20224) (Spectrum.ready7_13_20224_184_77) (by decide)
    logTag29Pass (by decide +kernel)

def rally30at20515 : Offers 8 13 20515000000000000 := book [
  (11,[lone elm27,lone elm27,lone elm27,lone ash40]),
  (6,[lone ash39,lone ash39,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42]),
  (2,[lone stoneBid51,lone stoneBid51,lone stoneBid51,lone stoneBid51,lone stoneBid47,lone stoneBid47,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42]),
  (2,[lone stoneBid50,lone stoneBid52,lone stoneBid53,lone stoneBid54,lone stoneBid34,lone stoneBid34,lone stoneBid28,lone stoneBid28,lone stoneBid28])]
theorem strip30at20515 : Strip 8 13 20515000000000000 65000000000000000 :=
  Strip.prove (x:=20515000000000000) (d:=2596) (I:=rally30at20515) (Spectrum.ready8_13_20515_184_77) (by decide)
    logTag30Pass (by decide +kernel)

def rally31at20806 : Offers 9 13 20806000000000000 := book [
  (11,[lone elm27,lone elm27,lone ash40,lone ash40]),
  (6,[lone ash39,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42]),
  (2,[lone stoneBid70,lone stoneBid51,lone stoneBid51,lone stoneBid51,lone stoneBid47,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42]),
  (2,[lone stoneBid52,lone stoneBid53,lone stoneBid54,lone stoneBid34,lone stoneBid34,lone stoneBid28,lone stoneBid28,lone stoneBid28])]
theorem strip31at20806 : Strip 9 13 20806000000000000 65000000000000000 :=
  Strip.prove (x:=20806000000000000) (d:=2596) (I:=rally31at20806) (Spectrum.ready9_13_20806_184_77) (by decide)
    logTag31Pass (by decide +kernel)
end Pine71.Credits
end PartP16FenceHill1

section PartP16FenceHill2
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 35000000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact Tests Raw Layers

def rally32at21097 : Offers 10 13 21097000000000000 := book [
  (11,[lone elm27,lone ash40,lone ash40,lone ash40]),
  (6,[lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42]),
  (2,[lone stoneBid71,lone stoneBid51,lone stoneBid51,lone stoneBid51,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42]),
  (2,[lone stoneBid53,lone stoneBid54,lone stoneBid34,lone stoneBid34,lone stoneBid28,lone stoneBid28,lone stoneBid28])]
theorem strip32at21097 : Strip 10 13 21097000000000000 65000000000000000 :=
  Strip.prove (x:=21097000000000000) (d:=2596) (I:=rally32at21097) (Spectrum.ready10_13_21097_184_77) (by decide)
    logTag32Pass (by decide +kernel)

def rally33at21388 : Offers 11 13 21388000000000000 := book [
  (11,[lone ash40,lone ash40,lone ash40,lone ash40]),
  (6,[lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42]),
  (2,[lone stoneBid71,lone stoneBid51,lone stoneBid51,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42]),
  (2,[lone stoneBid54,lone stoneBid34,lone stoneBid34,lone stoneBid28,lone stoneBid28,lone stoneBid28])]
theorem strip33at21388 : Strip 11 13 21388000000000000 65000000000000000 :=
  Strip.prove (x:=21388000000000000) (d:=2596) (I:=rally33at21388) (Spectrum.ready11_13_21388_184_77) (by decide)
    logTag33Pass (by decide +kernel)

def rally34at21679 : Offers 12 13 21679000000000000 := book [
  (11,[lone ash40,lone ash40,lone ash40,lone ash40]),
  (6,[lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42]),
  (2,[lone stoneBid71,lone stoneBid71,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42]),
  (2,[lone stoneBid34,lone stoneBid34,lone stoneBid28,lone stoneBid28,lone stoneBid28,lone stoneBid29])]
theorem strip34at21679 : Strip 12 13 21679000000000000 65000000000000000 :=
  Strip.prove (x:=21679000000000000) (d:=2596) (I:=rally34at21679) (Spectrum.ready12_13_21679_184_77) (by decide)
    logTag34Pass (by decide +kernel)

def rally35at21970 : Offers 13 13 21970000000000000 := book [
  (11,[lone ash40,lone ash40,lone ash40,lone ash40]),
  (6,[lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42]),
  (2,[lone stoneBid71,lone stoneBid73,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42]),
  (2,[lone stoneBid34,lone stoneBid28,lone stoneBid28,lone stoneBid28,lone stoneBid29])]
theorem strip35at21970 : Strip 13 13 21970000000000000 65000000000000000 :=
  Strip.prove (x:=21970000000000000) (d:=2596) (I:=rally35at21970) (Spectrum.ready13_13_21970_184_77) (by decide)
    logTag35Pass (by decide +kernel)

def rally36at22261 : Offers 14 13 22261000000000000 := book [
  (11,[lone ash40,lone ash40,lone ash40,lone elm44]),
  (6,[lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42]),
  (2,[lone stoneBid73,lone stoneBid75,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42]),
  (2,[lone stoneBid28,lone stoneBid28,lone stoneBid28,lone stoneBid29])]
theorem strip36at22261 : Strip 14 13 22261000000000000 65000000000000000 :=
  Strip.prove (x:=22261000000000000) (d:=2596) (I:=rally36at22261) (Spectrum.ready14_13_22261_184_77) (by decide)
    logTag36Pass (by decide +kernel)

def rally37at22552 : Offers 15 13 22552000000000000 := book [
  (11,[lone ash40,lone ash40,lone elm44,lone elm44]),
  (6,[lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid45]),
  (2,[lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42]),
  (2,[lone stoneBid28,lone stoneBid28,lone stoneBid29,lone stoneBid30])]
theorem strip37at22552 : Strip 15 13 22552000000000000 65000000000000000 :=
  Strip.prove (x:=22552000000000000) (d:=2596) (I:=rally37at22552) (Spectrum.ready15_13_22552_184_77) (by decide)
    logTag37Pass (by decide +kernel)

def rally38at22843 : Offers 16 13 22843000000000000 := book [
  (11,[lone ash40,lone elm44,lone elm44,lone elm24]),
  (6,[lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45]),
  (2,[lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42]),
  (2,[lone stoneBid28,lone stoneBid29,lone stoneBid30])]
theorem strip38at22843 : Strip 16 13 22843000000000000 65000000000000000 :=
  Strip.prove (x:=22843000000000000) (d:=2596) (I:=rally38at22843) (Spectrum.ready16_13_22843_184_77) (by decide)
    logTag38Pass (by decide +kernel)

def rally39at23134 : Offers 17 13 23134000000000000 := book [
  (11,[lone elm44,lone elm44,lone elm44,lone elm24]),
  (6,[lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid45,lone stoneBid45,lone stoneBid45]),
  (2,[lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid51,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42]),
  (2,[lone stoneBid29,lone stoneBid30])]
theorem strip39at23134 : Strip 17 13 23134000000000000 65000000000000000 :=
  Strip.prove (x:=23134000000000000) (d:=2596) (I:=rally39at23134) (Spectrum.ready17_13_23134_184_77) (by decide)
    logTag39Pass (by decide +kernel)

def rally40at23425 : Offers 18 13 23425000000000000 := book [
  (11,[lone elm44,lone elm44,lone elm44,lone elm24]),
  (6,[lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid75,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45]),
  (2,[lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42]),
  (2,[lone stoneBid30,lone stoneBid31])]
theorem strip40at23425 : Strip 18 13 23425000000000000 65000000000000000 :=
  Strip.prove (x:=23425000000000000) (d:=2596) (I:=rally40at23425) (Spectrum.ready18_13_23425_184_77) (by decide)
    logTag40Pass (by decide +kernel)

def rally41at23716 : Offers 19 13 23716000000000000 := book [
  (11,[lone elm44,lone elm44,lone elm44,lone elm24]),
  (6,[lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45]),
  (2,[lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid47,lone stoneBid42,lone stoneBid42,lone stoneBid42]),
  (2,[lone stoneBid31])]
theorem strip41at23716 : Strip 19 13 23716000000000000 65000000000000000 :=
  Strip.prove (x:=23716000000000000) (d:=2596) (I:=rally41at23716) (Spectrum.ready19_13_23716_184_77) (by decide)
    logTag41Pass (by decide +kernel)

def rally42at24007 : Offers 20 13 24007000000000000 := book [
  (11,[lone ash12,lone ash12,lone elm2,lone elm24]),
  (6,[lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45]),
  (2,[lone ash40,lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid47,lone stoneBid47,lone stoneBid47,lone stoneBid47]),
  (2,[lone stoneBid31,lone stoneBid31])]
theorem strip42at24007 : Strip 20 13 24007000000000000 65000000000000000 :=
  Strip.prove (x:=24007000000000000) (d:=2596) (I:=rally42at24007) (Spectrum.ready20_13_24007_184_77) (by decide)
    logTag42Pass (by decide +kernel)

def rally43at24298 : Offers 21 13 24298000000000000 := book [
  (11,[lone ash12,lone elm2,lone elm2,lone elm24]),
  (6,[lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45]),
  (2,[lone ash40,lone ash40,lone stoneBid75,lone stoneBid75,lone stoneBid47,lone stoneBid47,lone stoneBid47,lone stoneBid47]),
  (2,[lone stoneBid31,lone stoneBid31])]
theorem strip43at24298 : Strip 21 13 24298000000000000 65000000000000000 :=
  Strip.prove (x:=24298000000000000) (d:=2596) (I:=rally43at24298) (Spectrum.ready21_13_24298_184_77) (by decide)
    logTag43Pass (by decide +kernel)

def rally44at24589 : Offers 22 13 24589000000000000 := book [
  (11,[lone elm2,lone elm2,lone elm2,lone elm24]),
  (6,[lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45]),
  (2,[lone ash40,lone ash40,lone ash40,lone stoneBid57,lone stoneBid47,lone stoneBid47,lone stoneBid47,lone stoneBid47]),
  (2,[lone stoneBid31,lone stoneBid31])]
theorem strip44at24589 : Strip 22 13 24589000000000000 65000000000000000 :=
  Strip.prove (x:=24589000000000000) (d:=2596) (I:=rally44at24589) (Spectrum.ready22_13_24589_184_77) (by decide)
    logTag44Pass (by decide +kernel)

def rally45at24880 : Offers 23 13 24880000000000000 := book [
  (11,[lone ash12,lone ash12,lone ash12,lone elm24]),
  (6,[lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid75,lone elm2,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45]),
  (2,[lone ash40,lone ash40,lone stoneBid57,lone stoneBid57,lone stoneBid58,lone stoneBid59,lone stoneBid47,lone stoneBid47]),
  (2,[lone stoneBid31,lone stoneBid31])]
theorem strip45at24880 : Strip 23 13 24880000000000000 65000000000000000 :=
  Strip.prove (x:=24880000000000000) (d:=2596) (I:=rally45at24880) (Spectrum.ready23_13_24880_184_77) (by decide)
    logTag45Pass (by decide +kernel)

def rally46at25171 : Offers 24 13 25171000000000000 := book [
  (11,[lone ash12,lone ash12,lone ash12,lone elm24]),
  (6,[lone ash12,lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45]),
  (2,[lone ash40,lone stoneBid57,lone stoneBid57,lone stoneBid58,lone stoneBid59,lone stoneBid59,lone stoneBid61,lone stoneBid47]),
  (2,[lone stoneBid41,lone stoneBid31])]
theorem strip46at25171 : Strip 24 13 25171000000000000 65000000000000000 :=
  Strip.prove (x:=25171000000000000) (d:=2596) (I:=rally46at25171) (Spectrum.ready24_13_25171_184_77) (by decide)
    logTag46Pass (by decide +kernel)

def rally47at25462 : Offers 25 13 25462000000000000 := book [
  (11,[lone ash12,lone ash12,lone ash12,lone elm52]),
  (6,[lone ash12,lone ash12,lone ash12,lone ash12,lone stoneBid88,lone stoneBid88,lone stoneBid93,lone stoneBid93,lone elm24,lone elm24]),
  (2,[lone stoneBid57,lone stoneBid57,lone stoneBid58,lone stoneBid59,lone stoneBid59,lone stoneBid61,lone stoneBid61,lone stoneBid61]),
  (2,[lone stoneBid41,lone stoneBid41])]
theorem strip47at25462 : Strip 25 13 25462000000000000 65000000000000000 :=
  Strip.prove (x:=25462000000000000) (d:=2596) (I:=rally47at25462) (Spectrum.ready25_13_25462_184_77) (by decide)
    logTag47Pass (by decide +kernel)
end Pine71.Credits
end PartP16FenceHill2
