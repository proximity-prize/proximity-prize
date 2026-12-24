import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan2676to2700
theorem fp : FracPrice 2676 50425 8028 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,980000,591533,591533⟩
def g1 : Grid := ⟨4000,1204,2921,⟨1235906991,5665608782370,1939561023330,62379792963978912⟩,12530697238620⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 4000 1204 602 980000 120172242975303994272 := approveClipFast 4000 1204 602 980000 100 760 3310 120172242975303994272 (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,5359,4750760,4788011⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 2676 2700 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 4000 1312 731 980000 128215007753119622712 := approveClipFast 4000 1312 731 980000 30 940 3173 128215007753119622712 (by decide +kernel)
theorem e5 : Band.Earn 4000 1312 731 5359 507903505675528248 := approveClipFast 4000 1312 731 5359 30 940 3173 507903505675528248 (by decide +kernel)
theorem e6 : Band.Earn 4000 1204 602 5359 484249404683930112 := approveClipFast 4000 1204 602 5359 100 760 3310 484249404683930112 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1312,980000,5359,7,717,352,632,731,602,1204,6⟩,709,710,634,12,11,1,13595,177855,3106653,494600,4674294,744179,118478,⟨2780,6,667,56,53,62,12,112,32,3006200490016,406,133⟩,⟨17458,6,667,82,304,202,17,297,71,35,786,233⟩,5759,1888,1306,116⟩
theorem ts1 : SoundFracSemi r1 2700 50425 8028 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 2676 2700 50425 8028 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 2676 2700 g0 g1 g0loss 128215007753119622712 507903505675528248 120172242975303994272 484249404683930112 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2676 2700 50425 8028 688500) 36 115203685561706145 := ⟨r1,85,365,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1770,726⟩) 2700 124896156665756901 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2676 2700 50425 8028 688500) := schedule (strip auxSeed1 empty ⟨1770,726⟩) 2700 124896156665756901 3048662292139638 [⟨36,100000000,115203685561706145⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2676 2700 50425 8028 688500) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2676 2700 50425 8028 688500) 36 115203685561706145 := ⟨r1,85,365,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2700 124896156665756901 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2676 2700 50425 8028 688500) := schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2700 124896156665756901 6100061263911547 [⟨36,100000000,115203685561706145⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2676 2700 50425 8028 688500) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2676 2700 50425 8028 688500) 36 115203685561706145 := ⟨r1,85,365,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2700 124896156665756901 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2676 2700 50425 8028 688500) := schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2700 124896156665756901 9151460235683456 [⟨36,100000000,115203685561706145⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2676 2700 50425 8028 688500) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 2676 2700 50425 8028 688500 124896156665756901 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched1_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched1_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched1_2))⟩
def auxSeed3 : Seed := ⟨g0,4914,4565392,4600981⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 2676 2700 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e10 : Band.Earn 4000 1312 715 980000 129540759245020594296 := approveClipFast 4000 1312 715 980000 75 940 3189 129540759245020594296 (by decide +kernel)
theorem e11 : Band.Earn 4000 1312 715 4914 455603933330150472 := approveClipFast 4000 1312 715 4914 75 940 3189 455603933330150472 (by decide +kernel)
theorem e12 : Band.Earn 4000 1204 602 4914 429602455562226912 := approveClipFast 4000 1204 602 4914 100 760 3310 429602455562226912 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1312,980000,4914,7,706,349,632,715,602,1204,6⟩,701,706,634,11,10,0,13740,179754,2714303,432135,2714303,452155,71986,⟨3182,6,667,60,56,83,11,125,31,4006400540015,449,141⟩,⟨19981,6,667,88,324,208,18,315,73,37,840,247⟩,4297,1350,1338,143⟩
theorem ts3 : SoundFracSemi r3 2700 50425 8028 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 2676 2700 50425 8028 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 2676 2700 g0 g1 g0loss 129540759245020594296 455603933330150472 120172242975303994272 429602455562226912 g0ok g1ok g0lossok fp e10 e11 e2 e12 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2676 2700 50425 8028 599400) 33 141465399027943750 := ⟨r3,74,357,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1770,726⟩) 2700 153865265483034098 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2676 2700 50425 8028 599400) := schedule (strip auxSeed3 empty ⟨1770,726⟩) 2700 153865265483034098 3928961202008678 [⟨33,100000000,141465399027943750⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2676 2700 50425 8028 599400) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2676 2700 50425 8028 599400) 33 141465399027943750 := ⟨r3,74,357,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2700 153865265483034098 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2676 2700 50425 8028 599400) := schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2700 153865265483034098 7861449297804590 [⟨33,100000000,141465399027943750⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2676 2700 50425 8028 599400) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2676 2700 50425 8028 599400) 33 141465399027943750 := ⟨r3,74,357,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2700 153865265483034098 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2676 2700 50425 8028 599400) := schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2700 153865265483034098 11793937393600501 [⟨33,100000000,141465399027943750⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2676 2700 50425 8028 599400) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 2676 2700 50425 8028 599400 153865265483034098 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,4702,4464745,4499432⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 2676 2700 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e13 : Band.Earn 4000 1312 691 980000 131778931285939171392 := approveClipFast 4000 1312 691 980000 75 940 3213 131778931285939171392 (by decide +kernel)
theorem e14 : Band.Earn 4000 1312 691 4702 437032450831014288 := approveClipFast 4000 1312 691 4702 75 940 3213 437032450831014288 (by decide +kernel)
theorem e15 : Band.Earn 4000 1204 602 4702 403568403396381792 := approveClipFast 4000 1204 602 4702 100 760 3310 403568403396381792 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1312,980000,4702,7,700,355,632,691,602,1204,6⟩,695,700,634,10,9,0,13450,175956,2374816,378086,2374816,398347,63419,⟨3636,6,667,65,59,93,11,137,32,4006700590016,488,153⟩,⟨22837,6,667,95,338,237,18,347,75,38,914,263⟩,4749,1490,1399,149⟩
theorem ts4 : SoundFracSemi r4 2700 50425 8028 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 2676 2700 50425 8028 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 2676 2700 g0 g1 g0loss 131778931285939171392 437032450831014288 120172242975303994272 403568403396381792 g0ok g1ok g0lossok fp e13 e14 e2 e15 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2676 2700 50425 8028 550800) 33 166475014741424290 := ⟨r4,68,345,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1770,726⟩) 2700 178874881196514638 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2676 2700 50425 8028 550800) := schedule (strip auxSeed4 empty ⟨1770,726⟩) 2700 178874881196514638 3928961202008678 [⟨33,100000000,166475014741424290⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2676 2700 50425 8028 550800) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2676 2700 50425 8028 550800) 33 166475014741424290 := ⟨r4,68,345,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2700 178874881196514638 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2676 2700 50425 8028 550800) := schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2700 178874881196514638 7861449297804590 [⟨33,100000000,166475014741424290⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2676 2700 50425 8028 550800) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2676 2700 50425 8028 550800) 33 166475014741424290 := ⟨r4,68,345,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2700 178874881196514638 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2676 2700 50425 8028 550800) := schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2700 178874881196514638 11793937393600501 [⟨33,100000000,166475014741424290⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2676 2700 50425 8028 550800) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 2676 2700 50425 8028 550800 178874881196514638 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4415,4313096,4346423⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 2676 2700 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e16 : Band.Earn 4000 1312 697 980000 131229716171303783304 := approveClipFast 4000 1312 697 980000 75 940 3207 131229716171303783304 (by decide +kernel)
theorem e17 : Band.Earn 4000 1312 697 4415 396207988450725384 := approveClipFast 4000 1312 697 4415 75 940 3207 396207988450725384 (by decide +kernel)
theorem e18 : Band.Earn 4000 1204 602 4415 368324191266204672 := approveClipFast 4000 1204 602 4415 100 760 3310 368324191266204672 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1312,980000,4415,7,690,342,631,697,602,1204,6⟩,685,690,633,9,8,0,14007,183261,2024635,322335,2024635,343745,54726,⟨4265,6,667,72,63,108,11,160,31,4007000660015,556,167⟩,⟨26787,6,667,104,357,231,20,369,83,42,990,289⟩,5548,1668,1468,156⟩
theorem ts5 : SoundFracSemi r5 2700 50425 8028 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 2676 2700 50425 8028 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 2676 2700 g0 g1 g0loss 131229716171303783304 396207988450725384 120172242975303994272 368324191266204672 g0ok g1ok g0lossok fp e16 e17 e2 e18 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2676 2700 50425 8028 477900) 30 202468250991366916 := ⟨r5,59,348,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1770,726⟩) 2700 218716371066087812 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2676 2700 50425 8028 477900) := schedule (strip auxSeed5 empty ⟨1770,726⟩) 2700 218716371066087812 5183575277222956 [⟨30,100000000,202468250991366916⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2676 2700 50425 8028 477900) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2676 2700 50425 8028 477900) 30 202468250991366916 := ⟨r5,59,348,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2700 218716371066087812 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2676 2700 50425 8028 477900) := schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2700 218716371066087812 10371803672280608 [⟨30,100000000,202468250991366916⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2676 2700 50425 8028 477900) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2676 2700 50425 8028 477900) 30 202468250991366916 := ⟨r5,59,348,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2700 218716371066087812 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2676 2700 50425 8028 477900) := schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2700 218716371066087812 15560032067338260 [⟨30,100000000,202468250991366916⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2676 2700 50425 8028 477900) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 2676 2700 50425 8028 477900 218716371066087812 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched5_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched5_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4242,4211774,4244192⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 2676 2700 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e19 : Band.Earn 4000 1312 689 980000 131960477273951893392 := approveClipFast 4000 1312 689 980000 75 940 3215 131960477273951893392 (by decide +kernel)
theorem e20 : Band.Earn 4000 1312 689 4242 375772572466138512 := approveClipFast 4000 1312 689 4242 75 940 3215 375772572466138512 (by decide +kernel)
theorem e21 : Band.Earn 4000 1204 602 4242 347079422281812192 := approveClipFast 4000 1204 602 4242 100 760 3310 347079422281812192 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,980000,4242,7,684,340,631,689,602,1204,6⟩,680,684,633,8,7,0,14103,184525,1808234,287883,1584196,252214,40154,⟨4775,6,667,79,64,103,12,166,33,4007100720016,598,181⟩,⟨29993,6,667,113,357,257,20,389,89,44,1064,313⟩,5329,1614,1523,179⟩
theorem ts6 : SoundFracSemi r6 2700 50425 8028 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 2676 2700 50425 8028 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 2676 2700 g0 g1 g0loss 131960477273951893392 375772572466138512 120172242975303994272 347079422281812192 g0ok g1ok g0lossok fp e19 e20 e2 e21 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2676 2700 50425 8028 429300) 28 241540259613199966 := ⟨r6,53,344,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 2700 261302581607745235 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2676 2700 50425 8028 429300) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 2700 261302581607745235 6331702451258726 [⟨28,100000000,241540259613199966⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2676 2700 50425 8028 429300) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2676 2700 50425 8028 429300) 28 241540259613199966 := ⟨r6,53,344,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2700 261302581607745235 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2676 2700 50425 8028 429300) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2700 261302581607745235 12669088654758768 [⟨28,100000000,241540259613199966⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2676 2700 50425 8028 429300) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2676 2700 50425 8028 429300) 28 241540259613199966 := ⟨r6,53,344,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2700 261302581607745235 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2676 2700 50425 8028 429300) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2700 261302581607745235 19006474858258809 [⟨28,100000000,241540259613199966⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2676 2700 50425 8028 429300) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 2676 2700 50425 8028 429300 261302581607745235 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨688500,140868709424626810,124896156665756901⟩,⟨599400,111899600607349613,153865265483034098⟩,⟨550800,86889984893869073,178874881196514638⟩,⟨477900,47048495024295899,218716371066087812⟩,⟨429300,4462284482638476,261302581607745235⟩]
theorem gate : doorsSemantic d0 2676 2700 50425 8028 stops := ⟨f1,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨463548915264386924545,353357272126374913,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 2676 2700 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 2700 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[21021],[46393,44869],[56977,55980,43878],[62011,61173,51659,37534],[66978,66260,58459,48579,39431]],[(0,429300),(429300,48600),(477900,47749),(525649,47749),(573398,47749),(621147,47749),(668896,47749),(716645,47749),(764394,47749),(812143,47749),(859892,237894),(1097786,2130965633)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 2676 2700 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 2676 2700 50425 8028 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan2676to2700
