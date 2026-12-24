import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan3601to3625
theorem fp : FracPrice 3601 51350 10803 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3976,1310,2923,⟨1429576192,6589502571392,2434787735520,70293384313137792⟩,14397679607040⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 69452765014477368
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,1220000,589135,589135⟩
def g1 : Grid := ⟨3976,1158,2896,⟨1143087200,5187901425400,1726824723480,57303565510400928⟩,11519415921252⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 3976 1158 579 1220000 139510312460988081912 := approveClipFast 3976 1158 579 1220000 96 747 3316 139510312460988081912 (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,5002,5980365,6016257⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 3601 3625 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 3976 1310 685 1220000 161578620621545632272 := approveClipFast 3976 1310 685 1220000 48 907 3176 161578620621545632272 (by decide +kernel)
theorem e5 : Band.Earn 3976 1310 685 5002 471717659426424840 := approveClipFast 3976 1310 685 5002 50 907 3176 471717659426424840 (by decide +kernel)
theorem e6 : Band.Earn 3976 1158 579 5002 412085555175233304 := approveClipFast 3976 1158 579 5002 97 747 3316 412085555175233304 (by decide +kernel)
def r1 : Suite := ⟨⟨3976,1310,1220000,5002,5,687,345,621,685,579,1158,6⟩,680,682,622,12,12,1,15250,172276,2828029,594960,5322127,1119667,235555,⟨3023,6,663,56,58,60,13,107,35,4006500510060,410,135⟩,⟨14369,6,663,74,279,168,17,282,58,29,723,204⟩,7307,2406,1145,88⟩
theorem ts1 : SoundFracSemi r1 3625 51350 10803 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 3601 3625 51350 10803 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 3601 3625 g0 g1 g0loss 161578620621545632272 471717659426424840 139510312460988081912 412085555175233304 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1762,724⟩) 3601 3625 51350 10803 717750) 44 114123094243585893 := ⟨r1,66,342,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1762,724⟩) 3625 120621911416854346 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1762,724⟩) 3601 3625 51350 10803 717750) := schedule (strip auxSeed1 empty ⟨1762,724⟩) 3625 120621911416854346 1702156272248933 [⟨44,100000000,114123094243585893⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1762,724⟩) 3601 3625 51350 10803 717750) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1762,724⟩ ⟨2869,1048⟩) 3601 3625 51350 10803 717750) 44 114123094243585893 := ⟨r1,66,342,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1762,724⟩ ⟨2869,1048⟩) 3625 120621911416854346 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1762,724⟩ ⟨2869,1048⟩) 3601 3625 51350 10803 717750) := schedule (strip auxSeed1 ⟨1762,724⟩ ⟨2869,1048⟩) 3625 120621911416854346 3404312543900530 [⟨44,100000000,114123094243585893⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1762,724⟩ ⟨2869,1048⟩) 3601 3625 51350 10803 717750) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2869,1048⟩ (finish auxSeed1)) 3601 3625 51350 10803 717750) 44 114123094243585893 := ⟨r1,66,342,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2869,1048⟩ (finish auxSeed1)) 3625 120621911416854346 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2869,1048⟩ (finish auxSeed1)) 3601 3625 51350 10803 717750) := schedule (strip auxSeed1 ⟨2869,1048⟩ (finish auxSeed1)) 3625 120621911416854346 5106468815552127 [⟨44,100000000,114123094243585893⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2869,1048⟩ (finish auxSeed1)) 3601 3625 51350 10803 717750) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 3601 3625 51350 10803 717750 120621911416854346 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1762,724⟩ sched1_0 (WindowCoverSemantic.more ⟨1762,724⟩ ⟨2869,1048⟩ sched1_1 (WindowCoverSemantic.last ⟨2869,1048⟩ sched1_2))⟩
def g2 : Grid := ⟨3976,1180,2901,⟨1183014747,5381312523522,1820217241710,59128162994279328⟩,11929277137212⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def auxSeed2 : Seed := ⟨g0,4812,5865330,5900455⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 3601 3625 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e7 : Band.Earn 3976 1310 677 1220000 162450952247015743752 := approveClipFast 3976 1310 677 1220000 54 900 3182 162450952247015743752 (by decide +kernel)
theorem e8 : Band.Earn 3976 1310 677 4812 449633227602151080 := approveClipFast 3976 1310 677 4812 55 900 3182 449633227602151080 (by decide +kernel)
theorem e9 : Band.Earn 3976 1180 590 1220000 143247322013703213744 := approveClipFast 3976 1180 590 1220000 98 763 3302 143247322013703213744 (by decide +kernel)
theorem e10 : Band.Earn 3976 1180 590 4812 400463786002795056 := approveClipFast 3976 1180 590 4812 98 763 3302 400463786002795056 (by decide +kernel)
def r2 : Suite := ⟨⟨3976,1310,1220000,4812,5,682,344,622,677,590,1180,6⟩,676,677,623,11,11,1,15385,173799,2550150,536500,4134750,869867,183002,⟨3353,6,663,60,60,59,14,108,39,4006800540059,432,145⟩,⟨15935,6,663,79,284,154,19,297,61,29,768,217⟩,6709,2252,1183,98⟩
theorem ts2 : SoundFracSemi r2 3625 51350 10803 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 3601 3625 51350 10803 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 3601 3625 g0 g2 g0loss 162450952247015743752 449633227602151080 143247322013703213744 400463786002795056 g0ok g2ok g0lossok fp e7 e8 e9 e10 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1762,724⟩) 3601 3625 51350 10803 652500) 43 132544315554607145 := ⟨r2,60,338,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1762,724⟩) 3625 139167736127745189 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1762,724⟩) 3601 3625 51350 10803 652500) := schedule (strip auxSeed2 empty ⟨1762,724⟩) 3625 139167736127745189 1820870002684588 [⟨43,100000000,132544315554607145⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1762,724⟩) 3601 3625 51350 10803 652500) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1762,724⟩ ⟨2869,1048⟩) 3601 3625 51350 10803 652500) 43 132544315554607145 := ⟨r2,60,338,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1762,724⟩ ⟨2869,1048⟩) 3625 139167736127745189 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1762,724⟩ ⟨2869,1048⟩) 3601 3625 51350 10803 652500) := schedule (strip auxSeed2 ⟨1762,724⟩ ⟨2869,1048⟩) 3625 139167736127745189 3641740004730181 [⟨43,100000000,132544315554607145⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1762,724⟩ ⟨2869,1048⟩) 3601 3625 51350 10803 652500) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2869,1048⟩ (finish auxSeed2)) 3601 3625 51350 10803 652500) 43 132544315554607145 := ⟨r2,60,338,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2869,1048⟩ (finish auxSeed2)) 3625 139167736127745189 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2869,1048⟩ (finish auxSeed2)) 3601 3625 51350 10803 652500) := schedule (strip auxSeed2 ⟨2869,1048⟩ (finish auxSeed2)) 3625 139167736127745189 5462610006775774 [⟨43,100000000,132544315554607145⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2869,1048⟩ (finish auxSeed2)) 3601 3625 51350 10803 652500) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 3601 3625 51350 10803 652500 139167736127745189 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1762,724⟩ sched2_0 (WindowCoverSemantic.more ⟨1762,724⟩ ⟨2869,1048⟩ sched2_1 (WindowCoverSemantic.last ⟨2869,1048⟩ sched2_2))⟩
def g3 : Grid := ⟨3976,1166,2898,⟨1157544064,5257856912096,1760437032816,57964834017320256⟩,11669414756580⟩
theorem g3ok : Ready g3 := Ready.ok _ (by decide +kernel)
def auxSeed3 : Seed := ⟨g0,4618,5738108,5772385⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 3601 3625 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e11 : Band.Earn 3976 1310 669 1220000 163341079289820483984 := approveClipFast 3976 1310 669 1220000 62 893 3189 163341079289820483984 (by decide +kernel)
theorem e12 : Band.Earn 3976 1310 669 4618 426824948876230656 := approveClipFast 3976 1310 669 4618 63 893 3189 426824948876230656 (by decide +kernel)
theorem e13 : Band.Earn 3976 1166 583 1220000 140870277153969225192 := approveClipFast 3976 1166 583 1220000 97 754 3310 140870277153969225192 (by decide +kernel)
theorem e14 : Band.Earn 3976 1166 583 4618 371594333878528104 := approveClipFast 3976 1166 583 4618 97 754 3310 371594333878528104 (by decide +kernel)
def r3 : Suite := ⟨⟨3976,1310,1220000,4618,5,676,342,621,669,583,1166,6⟩,672,676,622,11,10,0,15415,174142,2379836,500669,2379836,549724,115650,⟨3593,6,663,61,63,63,14,115,39,4007200550063,442,147⟩,⟨17075,6,663,84,277,164,19,311,62,30,812,228⟩,4249,1414,1199,121⟩
theorem ts3 : SoundFracSemi r3 3625 51350 10803 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 3601 3625 51350 10803 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 3601 3625 g0 g3 g0loss 163341079289820483984 426824948876230656 140870277153969225192 371594333878528104 g0ok g3ok g0lossok fp e11 e12 e13 e14 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1762,724⟩) 3601 3625 51350 10803 598125) 41 152737444090063110 := ⟨r3,55,334,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1762,724⟩) 3625 159646519375712472 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1762,724⟩) 3601 3625 51350 10803 598125) := schedule (strip auxSeed3 empty ⟨1762,724⟩) 3625 159646519375712472 2093577776545243 [⟨41,100000000,152737444090063110⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1762,724⟩) 3601 3625 51350 10803 598125) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1762,724⟩ ⟨2869,1048⟩) 3601 3625 51350 10803 598125) 41 152737444090063110 := ⟨r3,55,334,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1762,724⟩ ⟨2869,1048⟩) 3625 159646519375712472 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1762,724⟩ ⟨2869,1048⟩) 3601 3625 51350 10803 598125) := schedule (strip auxSeed3 ⟨1762,724⟩ ⟨2869,1048⟩) 3625 159646519375712472 4187155552355790 [⟨41,100000000,152737444090063110⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1762,724⟩ ⟨2869,1048⟩) 3601 3625 51350 10803 598125) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2869,1048⟩ (finish auxSeed3)) 3601 3625 51350 10803 598125) 41 152737444090063110 := ⟨r3,55,334,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2869,1048⟩ (finish auxSeed3)) 3625 159646519375712472 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2869,1048⟩ (finish auxSeed3)) 3601 3625 51350 10803 598125) := schedule (strip auxSeed3 ⟨2869,1048⟩ (finish auxSeed3)) 3625 159646519375712472 6280733328166337 [⟨41,100000000,152737444090063110⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2869,1048⟩ (finish auxSeed3)) 3601 3625 51350 10803 598125) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 3601 3625 51350 10803 598125 159646519375712472 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1762,724⟩ sched3_0 (WindowCoverSemantic.more ⟨1762,724⟩ ⟨2869,1048⟩ sched3_1 (WindowCoverSemantic.last ⟨2869,1048⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,4429,5603449,5636829⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 3601 3625 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e15 : Band.Earn 3976 1310 665 1220000 163858694600669520024 := approveClipFast 3976 1310 665 1220000 77 879 3203 163858694600669520024 (by decide +kernel)
theorem e16 : Band.Earn 3976 1310 665 4429 403198227253093824 := approveClipFast 3976 1310 665 4429 77 879 3203 403198227253093824 (by decide +kernel)
theorem e17 : Band.Earn 3976 1166 583 4429 349745852452114728 := approveClipFast 3976 1166 583 4429 97 754 3310 349745852452114728 (by decide +kernel)
def r4 : Suite := ⟨⟨3976,1310,1220000,4429,5,670,338,621,665,583,1166,6⟩,667,670,622,10,9,0,15636,176630,2124152,446878,1930061,406045,85423,⟨4025,6,663,66,65,78,13,126,39,4007300600078,483,157⟩,⟨19130,6,663,90,286,143,22,313,70,34,850,248⟩,4288,1394,1243,139⟩
theorem ts4 : SoundFracSemi r4 3625 51350 10803 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 3601 3625 51350 10803 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 3601 3625 g0 g3 g0loss 163858694600669520024 403198227253093824 140870277153969225192 349745852452114728 g0ok g3ok g0lossok fp e15 e16 e13 e17 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1762,724⟩) 3601 3625 51350 10803 532875) 39 179827185254329731 := ⟨r4,49,332,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1762,724⟩) 3625 187584813833886356 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1762,724⟩) 3601 3625 51350 10803 532875) := schedule (strip auxSeed4 empty ⟨1762,724⟩) 3625 187584813833886356 2423577973573187 [⟨39,100000000,179827185254329731⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1762,724⟩) 3601 3625 51350 10803 532875) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1762,724⟩ ⟨2869,1048⟩) 3601 3625 51350 10803 532875) 39 179827185254329731 := ⟨r4,49,332,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1762,724⟩ ⟨2869,1048⟩) 3625 187584813833886356 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1762,724⟩ ⟨2869,1048⟩) 3601 3625 51350 10803 532875) := schedule (strip auxSeed4 ⟨1762,724⟩ ⟨2869,1048⟩) 3625 187584813833886356 4847155946295871 [⟨39,100000000,179827185254329731⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1762,724⟩ ⟨2869,1048⟩) 3601 3625 51350 10803 532875) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2869,1048⟩ (finish auxSeed4)) 3601 3625 51350 10803 532875) 39 179827185254329731 := ⟨r4,49,332,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2869,1048⟩ (finish auxSeed4)) 3625 187584813833886356 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2869,1048⟩ (finish auxSeed4)) 3601 3625 51350 10803 532875) := schedule (strip auxSeed4 ⟨2869,1048⟩ (finish auxSeed4)) 3625 187584813833886356 7270733919018556 [⟨39,100000000,179827185254329731⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2869,1048⟩ (finish auxSeed4)) 3601 3625 51350 10803 532875) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 3601 3625 51350 10803 532875 187584813833886356 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1762,724⟩ sched4_0 (WindowCoverSemantic.more ⟨1762,724⟩ ⟨2869,1048⟩ sched4_1 (WindowCoverSemantic.last ⟨2869,1048⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4255,5468904,5501387⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 3601 3625 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e18 : Band.Earn 3976 1310 657 1220000 164750308014900672504 := approveClipFast 3976 1310 657 1220000 84 872 3210 164750308014900672504 (by decide +kernel)
theorem e19 : Band.Earn 3976 1310 657 4255 382621829246240544 := approveClipFast 3976 1310 657 4255 85 872 3210 382621829246240544 (by decide +kernel)
theorem e20 : Band.Earn 3976 1166 583 4255 329631377488115112 := approveClipFast 3976 1166 583 4255 97 754 3310 329631377488115112 (by decide +kernel)
def r5 : Suite := ⟨⟨3976,1310,1220000,4255,5,663,335,620,657,583,1166,7⟩,660,663,621,8,8,0,15720,177588,1805561,379853,1655901,348368,73289,⟨4735,6,663,79,63,80,14,139,41,4007300700080,556,183⟩,⟨22506,6,663,99,302,167,22,348,74,36,939,270⟩,5157,1698,1322,147⟩
theorem ts5 : SoundFracSemi r5 3625 51350 10803 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 3601 3625 51350 10803 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 3601 3625 g0 g3 g0loss 164750308014900672504 382621829246240544 140870277153969225192 329631377488115112 g0ok g3ok g0lossok fp e18 e19 e13 e20 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1762,724⟩) 3601 3625 51350 10803 467625) 37 232993314189980217 := ⟨r5,43,328,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1762,724⟩) 3625 241994127046499628 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1762,724⟩) 3601 3625 51350 10803 467625) := schedule (strip auxSeed5 empty ⟨1762,724⟩) 3625 241994127046499628 2826742059860839 [⟨37,100000000,232993314189980217⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1762,724⟩) 3601 3625 51350 10803 467625) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1762,724⟩ ⟨2869,1048⟩) 3601 3625 51350 10803 467625) 37 232993314189980217 := ⟨r5,43,328,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1762,724⟩ ⟨2869,1048⟩) 3625 241994127046499628 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1762,724⟩ ⟨2869,1048⟩) 3601 3625 51350 10803 467625) := schedule (strip auxSeed5 ⟨1762,724⟩ ⟨2869,1048⟩) 3625 241994127046499628 5653484118729694 [⟨37,100000000,232993314189980217⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1762,724⟩ ⟨2869,1048⟩) 3601 3625 51350 10803 467625) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2869,1048⟩ (finish auxSeed5)) 3601 3625 51350 10803 467625) 37 232993314189980217 := ⟨r5,43,328,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2869,1048⟩ (finish auxSeed5)) 3625 241994127046499628 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2869,1048⟩ (finish auxSeed5)) 3601 3625 51350 10803 467625) := schedule (strip auxSeed5 ⟨2869,1048⟩ (finish auxSeed5)) 3625 241994127046499628 8480226177598548 [⟨37,100000000,232993314189980217⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2869,1048⟩ (finish auxSeed5)) 3601 3625 51350 10803 467625) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 3601 3625 51350 10803 467625 241994127046499628 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1762,724⟩ sched5_0 (WindowCoverSemantic.more ⟨1762,724⟩ ⟨2869,1048⟩ sched5_1 (WindowCoverSemantic.last ⟨2869,1048⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4173,5401609,5433643⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 3601 3625 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e21 : Band.Earn 3976 1310 655 1220000 164990695833175950216 := approveClipFast 3976 1310 655 1220000 89 868 3214 164990695833175950216 (by decide +kernel)
theorem e22 : Band.Earn 3976 1310 655 4173 372280468942565496 := approveClipFast 3976 1310 655 4173 90 868 3214 372280468942565496 (by decide +kernel)
theorem e23 : Band.Earn 3976 1166 583 4173 320152142160253224 := approveClipFast 3976 1166 583 4173 97 754 3310 320152142160253224 (by decide +kernel)
def r6 : Suite := ⟨⟨3976,1310,1220000,4173,5,660,333,620,655,583,1166,7⟩,657,660,621,8,7,0,15830,178830,1657482,348700,1528764,321621,67662,⟨5158,6,663,79,69,87,14,142,44,4008000700087,559,187⟩,⟨24517,6,663,107,295,168,23,368,76,37,1007,288⟩,5231,1750,1367,152⟩
theorem ts6 : SoundFracSemi r6 3625 51350 10803 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 3601 3625 51350 10803 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 3601 3625 g0 g3 g0loss 164990695833175950216 372280468942565496 140870277153969225192 320152142160253224 g0ok g3ok g0lossok fp e21 e22 e13 e23 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1762,724⟩) 3601 3625 51350 10803 435000) 36 252070603894734620 := ⟨r6,40,327,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1762,724⟩) 3625 261796420577981749 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1762,724⟩) 3601 3625 51350 10803 435000) := schedule (strip auxSeed6 empty ⟨1762,724⟩) 3625 261796420577981749 3062187635652063 [⟨36,100000000,252070603894734620⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1762,724⟩) 3601 3625 51350 10803 435000) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1762,724⟩ ⟨2869,1048⟩) 3601 3625 51350 10803 435000) 36 252070603894734620 := ⟨r6,40,327,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1762,724⟩ ⟨2869,1048⟩) 3625 261796420577981749 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1762,724⟩ ⟨2869,1048⟩) 3601 3625 51350 10803 435000) := schedule (strip auxSeed6 ⟨1762,724⟩ ⟨2869,1048⟩) 3625 261796420577981749 6124375270229518 [⟨36,100000000,252070603894734620⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1762,724⟩ ⟨2869,1048⟩) 3601 3625 51350 10803 435000) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2869,1048⟩ (finish auxSeed6)) 3601 3625 51350 10803 435000) 36 252070603894734620 := ⟨r6,40,327,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2869,1048⟩ (finish auxSeed6)) 3625 261796420577981749 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2869,1048⟩ (finish auxSeed6)) 3601 3625 51350 10803 435000) := schedule (strip auxSeed6 ⟨2869,1048⟩ (finish auxSeed6)) 3625 261796420577981749 9186562904806972 [⟨36,100000000,252070603894734620⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2869,1048⟩ (finish auxSeed6)) 3601 3625 51350 10803 435000) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 3601 3625 51350 10803 435000 261796420577981749 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1762,724⟩ sched6_0 (WindowCoverSemantic.more ⟨1762,724⟩ ⟨2869,1048⟩ sched6_1 (WindowCoverSemantic.last ⟨2869,1048⟩ sched6_2))⟩
def stops : List Stop := [⟨717750,145189300743397365,120621911416854346⟩,⟨652500,126643476032506522,139167736127745189⟩,⟨598125,106164692784539239,159646519375712472⟩,⟨532875,78226398326365355,187584813833886356⟩,⟨467625,23817085113752083,241994127046499628⟩,⟨435000,4014791582269962,261796420577981749⟩]
theorem gate : doorsSemantic d0 3601 3625 51350 10803 stops := ⟨f1,f2,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨465326970762755372401,355253300061422041,1001119,[]⟩
theorem fit : fitAllPlus d0 g0loss 3601 3625 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 3625 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[20258],[36875,34660],[54937,53976,48646],[60851,60071,55889,38904],[64551,63859,60203,46781,35053],[67571,66940,63639,52150,43518,33905]],[(0,435000),(435000,47749),(482749,47749),(530498,2377),(532875,45372),(578247,2377),(580624,30248),(610872,15124),(625996,2377),(628373,30248),(658621,15124),(673745,2377),(676122,45372),(721494,2377),(723871,45372),(769243,50126),(819369,45372),(864741,47749),(912490,47749),(960239,47749),(1007988,95498),(1103486,2130965056)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 3601 3625 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 3601 3625 51350 10803 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan3601to3625
