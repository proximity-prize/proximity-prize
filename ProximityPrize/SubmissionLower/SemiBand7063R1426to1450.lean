import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan1426to1450
theorem fp : FracPrice 1426 49175 4278 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,420000,590104,590104⟩
def g1 : Grid := ⟨4000,1276,2933,⟨1373183523,6341037574554,2280210678702,68679467117232480⟩,13909470669600⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 4000 1276 638 420000 55635157359472014288 := approveClipFast 4000 1276 638 420000 100 760 3269 55635157359472014288 (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,5250,2787914,2824784⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 1426 1450 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 4000 1312 807 420000 51897799070777419776 := approveClipFast 4000 1312 807 420000 0 940 3097 51897799070777419776 (by decide +kernel)
theorem e5 : Band.Earn 4000 1312 807 5250 460668236465455776 := approveClipFast 4000 1312 807 5250 0 940 3097 460668236465455776 (by decide +kernel)
theorem e6 : Band.Earn 4000 1276 638 5250 508341169397574288 := approveClipFast 4000 1276 638 5250 100 760 3269 508341169397574288 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1312,420000,5250,12,777,379,646,807,638,1276,6⟩,767,777,649,11,10,0,5313,173378,3147416,273810,3147416,294665,25634,⟨2744,6,667,59,49,75,11,116,31,3005700520015,425,137⟩,⟨31534,6,667,104,501,276,20,423,86,43,1044,292⟩,4021,1312,1738,162⟩
theorem ts1 : SoundFracSemi r1 1450 49175 4278 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 1426 1450 49175 4278 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 1426 1450 g0 g1 g0loss 51897799070777419776 460668236465455776 55635157359472014288 508341169397574288 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 1426 1450 49175 4278 569850) 22 126230834494205361 := ⟨r1,131,398,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1770,726⟩) 1450 164671534675008054 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 1426 1450 49175 4278 569850) := schedule (strip auxSeed1 empty ⟨1770,726⟩) 1450 164671534675008054 12455950995838033 [⟨22,100000000,126230834494205361⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 1426 1450 49175 4278 569850) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1426 1450 49175 4278 569850) 22 126230834494205361 := ⟨r1,131,398,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1450 164671534675008054 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1426 1450 49175 4278 569850) := schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1450 164671534675008054 24923083271898139 [⟨22,100000000,126230834494205361⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1426 1450 49175 4278 569850) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1426 1450 49175 4278 569850) 22 126230834494205361 := ⟨r1,131,398,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1450 164671534675008054 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1426 1450 49175 4278 569850) := schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1450 164671534675008054 37390215547958245 [⟨22,100000000,126230834494205361⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1426 1450 49175 4278 569850) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 1426 1450 49175 4278 569850 164671534675008054 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched1_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched1_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched1_2))⟩
def auxSeed3 : Seed := ⟨g0,5050,2743817,2779946⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 1426 1450 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e7 : Band.Earn 4000 1312 801 420000 52143229873705089960 := approveClipFast 4000 1312 801 420000 0 1070 3103 52143229873705089960 (by decide +kernel)
theorem e8 : Band.Earn 4000 1312 801 5050 438066998841845160 := approveClipFast 4000 1312 801 5050 0 1070 3103 438066998841845160 (by decide +kernel)
theorem e9 : Band.Earn 4000 1276 638 5050 481758015116646288 := approveClipFast 4000 1276 638 5050 100 760 3269 481758015116646288 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1312,420000,5050,12,772,373,664,801,638,1276,5⟩,762,772,667,9,8,0,5945,194160,2541546,221102,2541546,242169,21067,⟨3398,6,667,71,50,75,12,128,32,3005700630016,503,161⟩,⟨39052,6,667,118,516,312,21,489,91,45,1194,325⟩,4917,1574,1897,176⟩
theorem ts3 : SoundFracSemi r3 1450 49175 4278 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 1426 1450 49175 4278 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 1426 1450 g0 g1 g0loss 52143229873705089960 438066998841845160 55635157359472014288 481758015116646288 g0ok g1ok g0lossok fp e7 e8 e2 e9 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1426 1450 49175 4278 469800) 21 172860799867467996 := ⟨r3,108,399,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1770,726⟩) 1450 216708374820112111 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1426 1450 49175 4278 469800) := schedule (strip auxSeed3 empty ⟨1770,726⟩) 1450 216708374820112111 14232865868366017 [⟨21,100000000,172860799867467996⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1426 1450 49175 4278 469800) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1426 1450 49175 4278 469800) 21 172860799867467996 := ⟨r3,108,399,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1450 216708374820112111 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1426 1450 49175 4278 469800) := schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1450 216708374820112111 28478508092522977 [⟨21,100000000,172860799867467996⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1426 1450 49175 4278 469800) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1426 1450 49175 4278 469800) 21 172860799867467996 := ⟨r3,108,399,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1450 216708374820112111 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1426 1450 49175 4278 469800) := schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1450 216708374820112111 42724150316679936 [⟨21,100000000,172860799867467996⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1426 1450 49175 4278 469800) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 1426 1450 49175 4278 469800 216708374820112111 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched3_2))⟩
theorem e10 : Band.Earn 4000 1312 793 420000 52466470437518248608 := approveClipFast 4000 1312 793 420000 0 1070 3111 52466470437518248608 (by decide +kernel)
theorem e11 : Band.Earn 4000 1312 793 4850 416349802978744608 := approveClipFast 4000 1312 793 4850 0 1070 3111 416349802978744608 (by decide +kernel)
theorem e12 : Band.Earn 4000 1276 638 4850 455174860835718288 := approveClipFast 4000 1276 638 4850 100 760 3269 455174860835718288 (by decide +kernel)
def auxSeed6 : Seed := ⟨g0,4850,2696084,2731409⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 1426 1450 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,420000,4850,12,767,379,672,793,638,1276,6⟩,757,767,675,8,7,0,6057,197842,2129659,185270,2129659,205953,17916,⟨4055,6,667,78,54,88,12,140,35,3006200690017,551,177⟩,⟨46604,6,667,130,548,310,23,530,99,48,1307,357⟩,5501,1768,2031,187⟩
theorem ts6 : SoundFracSemi r6 1450 49175 4278 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 1426 1450 49175 4278 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 1426 1450 g0 g1 g0loss 52466470437518248608 416349802978744608 55635157359472014288 455174860835718288 g0ok g1ok g0lossok fp e10 e11 e2 e12 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1426 1450 49175 4278 413250) 21 216377944826436337 := ⟨r6,95,388,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 1450 260225519779080452 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1426 1450 49175 4278 413250) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 1450 260225519779080452 14232865868366017 [⟨21,100000000,216377944826436337⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1426 1450 49175 4278 413250) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1426 1450 49175 4278 413250) 21 216377944826436337 := ⟨r6,95,388,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1450 260225519779080452 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1426 1450 49175 4278 413250) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1450 260225519779080452 28478508092522977 [⟨21,100000000,216377944826436337⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1426 1450 49175 4278 413250) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1426 1450 49175 4278 413250) 21 216377944826436337 := ⟨r6,95,388,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1450 260225519779080452 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1426 1450 49175 4278 413250) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1450 260225519779080452 42724150316679936 [⟨21,100000000,216377944826436337⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1426 1450 49175 4278 413250) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 1426 1450 49175 4278 413250 260225519779080452 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨569850,101093331415375657,164671534675008054⟩,⟨469800,49056491270271600,216708374820112111⟩,⟨413250,5539346311303259,260225519779080452⟩]
theorem gate : doorsSemantic d0 1426 1450 49175 4278 stops := ⟨f1,f3,f6,trivial⟩
def ticket : Ticket := ⟨454926752519319404545,346785501741414913,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 1426 1450 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 1450 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[22754],[47344,45481],[60317,59190,48289]],[(0,413250),(413250,47749),(460999,8801),(469800,38948),(508748,8801),(517549,38948),(556497,47749),(604246,47749),(651995,47749),(699744,47749),(747493,47749),(795242,47749),(842991,47749),(890740,47749),(938489,47749),(986238,190996),(1177234,2130863033)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 1426 1450 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 1426 1450 49175 4278 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan1426to1450
