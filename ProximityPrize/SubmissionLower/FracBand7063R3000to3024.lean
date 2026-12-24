import ProximityPrize.SubmissionLower.FractionRoute7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan3000to3024
theorem fp : FracPrice 3000 17 3 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3500,1148,2572,⟨967739375,3924351453750,1444526864550,36902689074625920⟩,8578575696588⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 36465544062340800
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,960000,531909,531909⟩
def d5249_g0 : Seed := ⟨g0,5249,4825274,4859582⟩
theorem d5249_g0s : SafePlus d5249_g0 g0loss 3000 3024 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def g1 : Grid := ⟨3500,1040,2553,⟨809165621,3240565805580,1097213808600,31336407196831392⟩,7176716293164⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 31037110883052600
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3500 1148 649 960000 73131554138046785496 := approveClipFast 3500 1148 649 960000 16 825 2769 73131554138046785496 (by decide +kernel)
theorem e1 : Band.Earn 3500 1148 649 5249 300960329714246520 := approveClipFast 3500 1148 649 5249 16 825 2769 300960329714246520 (by decide +kernel)
theorem e2 : Band.Earn 3500 1040 520 960000 67826829515822309880 := approveClipFast 3500 1040 520 960000 86 672 2906 67826829515822309880 (by decide +kernel)
theorem e3 : Band.Earn 3500 1040 520 5249 283815125891069832 := approveClipFast 3500 1040 520 5249 87 672 2906 283815125891069832 (by decide +kernel)
def r2521 : Suite := ⟨⟨3500,1148,960000,5249,6,634,313,555,649,520,1040,6⟩,626,628,557,12,12,1,9894,135094,2470208,435919,4196130,740493,130675,⟨2342,6,584,49,51,70,10,118,23,69,409,119⟩,⟨13270,6,584,69,293,155,17,274,55,27,685,191⟩,6506,1894,1204,94⟩
theorem ts2521 : SoundFracExact r2521 3024 17 3 := SoundFracExact.ok _ _ _ _ (by decide +kernel)
theorem t2521 : PreparedSemantic r2521 3000 3024 17 3 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2521 3000 3024 g0 g1 g0loss 73131554138046785496 300960329714246520 67826829515822309880 283815125891069832 g0ok g1ok g0lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts2521.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem l0_0_0 : testStripSemantic d0 d5249_g0 (strip d5249_g0 empty ⟨910,402⟩) 3000 3024 17 3 716688 38 98286464881049737 := ⟨r2521,79,321,t2521,by decide +kernel⟩
def r2558 : Suite := ⟨⟨3500,1148,960000,5249,6,634,311,555,649,520,1040,6⟩,625,628,557,12,12,1,9975,136206,2439451,430491,4728917,834514,147267,⟨2372,6,584,49,52,70,10,124,22,70,415,118⟩,⟨13437,6,584,70,287,157,17,277,55,27,694,193⟩,7539,2144,1212,88⟩
theorem ts2558 : SoundFracExact r2558 3024 17 3 := SoundFracExact.ok _ _ _ _ (by decide +kernel)
theorem t2558 : PreparedSemantic r2558 3000 3024 17 3 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2558 3000 3024 g0 g1 g0loss 73131554138046785496 300960329714246520 67826829515822309880 283815125891069832 g0ok g1ok g0lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts2558.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem l0_0_1 : testStripSemantic d0 d5249_g0 (strip d5249_g0 empty ⟨910,402⟩) 3000 3024 17 3 716688 37 97622095726724015 := ⟨r2558,79,327,t2558,by decide +kernel⟩
theorem s0_0 : Schedule (strip d5249_g0 empty ⟨910,402⟩) 3024 102594404572781635 (testStripSemantic d0 d5249_g0 (strip d5249_g0 empty ⟨910,402⟩) 3000 3024 17 3 716688) := schedule (strip d5249_g0 empty ⟨910,402⟩) 3024 102594404572781635 727282838532411 [⟨38,2564651,98286464881049737⟩,⟨37,100000000,97622095726724015⟩] (testStripSemantic d0 d5249_g0 (strip d5249_g0 empty ⟨910,402⟩) 3000 3024 17 3 716688) (by decide +kernel) ⟨l0_0_0,l0_0_1,trivial⟩
theorem l0_1_0 : testStripSemantic d0 d5249_g0 (strip d5249_g0 ⟨910,402⟩ ⟨1505,608⟩) 3000 3024 17 3 716688 38 98286464881049737 := ⟨r2521,79,321,t2521,by decide +kernel⟩
theorem l0_1_1 : testStripSemantic d0 d5249_g0 (strip d5249_g0 ⟨910,402⟩ ⟨1505,608⟩) 3000 3024 17 3 716688 37 97622095726724015 := ⟨r2558,79,327,t2558,by decide +kernel⟩
theorem s0_1 : Schedule (strip d5249_g0 ⟨910,402⟩ ⟨1505,608⟩) 3024 102594404572781635 (testStripSemantic d0 d5249_g0 (strip d5249_g0 ⟨910,402⟩ ⟨1505,608⟩) 3000 3024 17 3 716688) := schedule (strip d5249_g0 ⟨910,402⟩ ⟨1505,608⟩) 3024 102594404572781635 1673795418836737 [⟨38,2564651,98286464881049737⟩,⟨37,100000000,97622095726724015⟩] (testStripSemantic d0 d5249_g0 (strip d5249_g0 ⟨910,402⟩ ⟨1505,608⟩) 3000 3024 17 3 716688) (by decide +kernel) ⟨l0_1_0,l0_1_1,trivial⟩
def r2485 : Suite := ⟨⟨3500,1148,960000,5249,6,634,318,555,649,520,1040,6⟩,625,628,557,12,12,1,9691,132314,2385126,420904,4626538,816448,144079,⟨2426,6,584,49,53,72,10,122,23,71,413,119⟩,⟨13743,6,584,70,302,161,17,278,56,28,695,194⟩,7509,2164,1226,89⟩
theorem ts2485 : SoundFracExact r2485 3024 17 3 := SoundFracExact.ok _ _ _ _ (by decide +kernel)
theorem t2485 : PreparedSemantic r2485 3000 3024 17 3 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2485 3000 3024 g0 g1 g0loss 73131554138046785496 300960329714246520 67826829515822309880 283815125891069832 g0ok g1ok g0lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts2485.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem l0_2_0 : testStripSemantic d0 d5249_g0 (strip d5249_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3000 3024 17 3 716688 39 100088629228736433 := ⟨r2485,79,316,t2485,by decide +kernel⟩
theorem l0_2_1 : testStripSemantic d0 d5249_g0 (strip d5249_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3000 3024 17 3 716688 37 97622095726724015 := ⟨r2558,79,327,t2558,by decide +kernel⟩
theorem s0_2 : Schedule (strip d5249_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3024 102594404572781635 (testStripSemantic d0 d5249_g0 (strip d5249_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3000 3024 17 3 716688) := schedule (strip d5249_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3024 102594404572781635 2542851944726188 [⟨39,5003968,100088629228736433⟩,⟨37,100000000,97622095726724015⟩] (testStripSemantic d0 d5249_g0 (strip d5249_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3000 3024 17 3 716688) (by decide +kernel) ⟨l0_2_0,l0_2_1,trivial⟩
theorem l0_3_0 : testStripSemantic d0 d5249_g0 (strip d5249_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3000 3024 17 3 716688 39 100088629228736433 := ⟨r2485,79,316,t2485,by decide +kernel⟩
theorem l0_3_1 : testStripSemantic d0 d5249_g0 (strip d5249_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3000 3024 17 3 716688 37 97622095726724015 := ⟨r2558,79,327,t2558,by decide +kernel⟩
theorem s0_3 : Schedule (strip d5249_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3024 102594404572781635 (testStripSemantic d0 d5249_g0 (strip d5249_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3000 3024 17 3 716688) := schedule (strip d5249_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3024 102594404572781635 3465280927878901 [⟨39,5003968,100088629228736433⟩,⟨37,100000000,97622095726724015⟩] (testStripSemantic d0 d5249_g0 (strip d5249_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3000 3024 17 3 716688) (by decide +kernel) ⟨l0_3_0,l0_3_1,trivial⟩
theorem l0_4_0 : testStripSemantic d0 d5249_g0 (strip d5249_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3000 3024 17 3 716688 39 100088629228736433 := ⟨r2485,79,316,t2485,by decide +kernel⟩
theorem l0_4_1 : testStripSemantic d0 d5249_g0 (strip d5249_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3000 3024 17 3 716688 37 97622095726724015 := ⟨r2558,79,327,t2558,by decide +kernel⟩
theorem s0_4 : Schedule (strip d5249_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3024 102594404572781635 (testStripSemantic d0 d5249_g0 (strip d5249_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3000 3024 17 3 716688) := schedule (strip d5249_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3024 102594404572781635 4365379319934770 [⟨39,5003968,100088629228736433⟩,⟨37,100000000,97622095726724015⟩] (testStripSemantic d0 d5249_g0 (strip d5249_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3000 3024 17 3 716688) (by decide +kernel) ⟨l0_4_0,l0_4_1,trivial⟩
def r2449 : Suite := ⟨⟨3500,1148,960000,5249,6,634,324,555,649,520,1040,6⟩,625,628,557,12,12,1,9448,128979,2338561,412687,4538785,800962,141346,⟨2474,6,584,49,54,73,10,124,23,73,415,119⟩,⟨14017,6,584,71,300,164,17,283,56,28,706,196⟩,7553,2166,1238,90⟩
theorem ts2449 : SoundFracExact r2449 3024 17 3 := SoundFracExact.ok _ _ _ _ (by decide +kernel)
theorem t2449 : PreparedSemantic r2449 3000 3024 17 3 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2449 3000 3024 g0 g1 g0loss 73131554138046785496 300960329714246520 67826829515822309880 283815125891069832 g0ok g1ok g0lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts2449.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem l0_5_0 : testStripSemantic d0 d5249_g0 (strip d5249_g0 ⟨3115,1080⟩ (finish d5249_g0)) 3000 3024 17 3 716688 40 102292383581312119 := ⟨r2449,79,310,t2449,by decide +kernel⟩
theorem l0_5_1 : testStripSemantic d0 d5249_g0 (strip d5249_g0 ⟨3115,1080⟩ (finish d5249_g0)) 3000 3024 17 3 716688 37 97622095726724015 := ⟨r2558,79,327,t2558,by decide +kernel⟩
theorem s0_5 : Schedule (strip d5249_g0 ⟨3115,1080⟩ (finish d5249_g0)) 3024 102594404572781635 (testStripSemantic d0 d5249_g0 (strip d5249_g0 ⟨3115,1080⟩ (finish d5249_g0)) 3000 3024 17 3 716688) := schedule (strip d5249_g0 ⟨3115,1080⟩ (finish d5249_g0)) 3024 102594404572781635 4527612668521656 [⟨40,7329239,102292383581312119⟩,⟨37,100000000,97622095726724015⟩] (testStripSemantic d0 d5249_g0 (strip d5249_g0 ⟨3115,1080⟩ (finish d5249_g0)) 3000 3024 17 3 716688) (by decide +kernel) ⟨l0_5_0,l0_5_1,trivial⟩
theorem f0 : windowSemantic d0 3000 3024 17 3 716688 102594404572781635 := ⟨d5249_g0,g0loss,g0ok,g0lossok,d5249_g0s,WindowCoverSemantic.more empty ⟨910,402⟩ s0_0 (WindowCoverSemantic.more ⟨910,402⟩ ⟨1505,608⟩ s0_1 (WindowCoverSemantic.more ⟨1505,608⟩ ⟨2100,804⟩ s0_2 (WindowCoverSemantic.more ⟨2100,804⟩ ⟨2625,952⟩ s0_3 (WindowCoverSemantic.more ⟨2625,952⟩ ⟨3115,1080⟩ s0_4 (WindowCoverSemantic.last ⟨3115,1080⟩ s0_5)))))⟩
def d4982_g0 : Seed := ⟨g0,4982,4729130,4762668⟩
theorem d4982_g0s : SafePlus d4982_g0 g0loss 3000 3024 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def g2 : Grid := ⟨3500,1056,2556,⟨831967293,3338112471964,1145029581872,32141660740229664⟩,7378795217220⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 31824304840309344
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
theorem e4 : Band.Earn 3500 1148 643 960000 73478686429665617184 := approveClipFast 3500 1148 643 960000 22 818 2775 73478686429665617184 (by decide +kernel)
theorem e5 : Band.Earn 3500 1148 643 4982 282242863854167040 := approveClipFast 3500 1148 643 4982 22 818 2775 282242863854167040 (by decide +kernel)
theorem e6 : Band.Earn 3500 1056 528 960000 69281709239408064120 := approveClipFast 3500 1056 528 960000 87 683 2897 69281709239408064120 (by decide +kernel)
theorem e7 : Band.Earn 3500 1056 528 4982 270461498474128104 := approveClipFast 3500 1056 528 4982 88 683 2897 270461498474128104 (by decide +kernel)
def r2021 : Suite := ⟨⟨3500,1148,960000,4982,6,629,309,555,643,528,1056,6⟩,624,629,557,12,11,0,10056,137318,2408559,425039,2408559,439176,77501,⟨2402,6,584,49,53,71,10,121,23,71,412,119⟩,⟨13609,6,584,72,272,159,17,280,55,27,709,197⟩,3861,1148,1188,119⟩
theorem ts2021 : SoundFracExact r2021 3024 17 3 := SoundFracExact.ok _ _ _ _ (by decide +kernel)
theorem t2021 : PreparedSemantic r2021 3000 3024 17 3 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2021 3000 3024 g0 g2 g0loss 73478686429665617184 282242863854167040 69281709239408064120 270461498474128104 g0ok g2ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2021.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem l1_0_0 : testStripSemantic d0 d4982_g0 (strip d4982_g0 empty ⟨910,402⟩) 3000 3024 17 3 671328 36 108188091711881628 := ⟨r2021,74,322,t2021,by decide +kernel⟩
theorem s1_0 : Schedule (strip d4982_g0 empty ⟨910,402⟩) 3024 113798363888657162 (testStripSemantic d0 d4982_g0 (strip d4982_g0 empty ⟨910,402⟩) 3000 3024 17 3 671328) := schedule (strip d4982_g0 empty ⟨910,402⟩) 3024 113798363888657162 851710475172331 [⟨36,100000000,108188091711881628⟩] (testStripSemantic d0 d4982_g0 (strip d4982_g0 empty ⟨910,402⟩) 3000 3024 17 3 671328) (by decide +kernel) ⟨l1_0_0,trivial⟩
def r1989 : Suite := ⟨⟨3500,1148,960000,4982,6,629,313,555,643,528,1056,6⟩,624,629,557,12,11,0,9894,135094,2378007,419648,2378007,433692,76533,⟨2433,6,584,49,53,72,10,118,24,70,409,120⟩,⟨13784,6,584,72,278,161,17,279,56,28,708,198⟩,3832,1148,1196,120⟩
theorem ts1989 : SoundFracExact r1989 3024 17 3 := SoundFracExact.ok _ _ _ _ (by decide +kernel)
theorem t1989 : PreparedSemantic r1989 3000 3024 17 3 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1989 3000 3024 g0 g2 g0loss 73478686429665617184 282242863854167040 69281709239408064120 270461498474128104 g0ok g2ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1989.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem l1_1_0 : testStripSemantic d0 d4982_g0 (strip d4982_g0 ⟨910,402⟩ ⟨1505,608⟩) 3000 3024 17 3 671328 37 109326465186189005 := ⟨r1989,74,316,t1989,by decide +kernel⟩
theorem l1_1_1 : testStripSemantic d0 d4982_g0 (strip d4982_g0 ⟨910,402⟩ ⟨1505,608⟩) 3000 3024 17 3 671328 36 108188091711881628 := ⟨r2021,74,322,t2021,by decide +kernel⟩
theorem s1_1 : Schedule (strip d4982_g0 ⟨910,402⟩ ⟨1505,608⟩) 3024 113798363888657162 (testStripSemantic d0 d4982_g0 (strip d4982_g0 ⟨910,402⟩ ⟨1505,608⟩) 3000 3024 17 3 671328) := schedule (strip d4982_g0 ⟨910,402⟩ ⟨1505,608⟩) 3024 113798363888657162 1809445080368428 [⟨37,2632171,109326465186189005⟩,⟨36,100000000,108188091711881628⟩] (testStripSemantic d0 d4982_g0 (strip d4982_g0 ⟨910,402⟩ ⟨1505,608⟩) 3000 3024 17 3 671328) (by decide +kernel) ⟨l1_1_0,l1_1_1,trivial⟩
theorem l1_2_0 : testStripSemantic d0 d4982_g0 (strip d4982_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3000 3024 17 3 671328 37 109326465186189005 := ⟨r1989,74,316,t1989,by decide +kernel⟩
theorem l1_2_1 : testStripSemantic d0 d4982_g0 (strip d4982_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3000 3024 17 3 671328 36 108188091711881628 := ⟨r2021,74,322,t2021,by decide +kernel⟩
theorem s1_2 : Schedule (strip d4982_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3024 113798363888657162 (testStripSemantic d0 d4982_g0 (strip d4982_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3000 3024 17 3 671328) := schedule (strip d4982_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3024 113798363888657162 2965857349148491 [⟨37,2632171,109326465186189005⟩,⟨36,100000000,108188091711881628⟩] (testStripSemantic d0 d4982_g0 (strip d4982_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3000 3024 17 3 671328) (by decide +kernel) ⟨l1_2_0,l1_2_1,trivial⟩
def r1958 : Suite := ⟨⟨3500,1148,960000,4982,6,629,318,555,643,528,1056,6⟩,624,629,557,12,11,0,9691,132314,2339816,412908,2339816,426837,75324,⟨2473,6,584,49,54,73,10,124,23,73,415,119⟩,⟨14009,6,584,72,287,164,17,283,56,28,712,198⟩,3892,1148,1205,121⟩
theorem ts1958 : SoundFracExact r1958 3024 17 3 := SoundFracExact.ok _ _ _ _ (by decide +kernel)
theorem t1958 : PreparedSemantic r1958 3000 3024 17 3 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1958 3000 3024 g0 g2 g0loss 73478686429665617184 282242863854167040 69281709239408064120 270461498474128104 g0ok g2ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1958.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem l1_3_0 : testStripSemantic d0 d4982_g0 (strip d4982_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3000 3024 17 3 671328 38 111654627260609693 := ⟨r1958,74,311,t1958,by decide +kernel⟩
theorem l1_3_1 : testStripSemantic d0 d4982_g0 (strip d4982_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3000 3024 17 3 671328 36 108188091711881628 := ⟨r2021,74,322,t2021,by decide +kernel⟩
theorem s1_3 : Schedule (strip d4982_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3024 113798363888657162 (testStripSemantic d0 d4982_g0 (strip d4982_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3000 3024 17 3 671328) := schedule (strip d4982_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3024 113798363888657162 3738734290602499 [⟨38,5132481,111654627260609693⟩,⟨36,100000000,108188091711881628⟩] (testStripSemantic d0 d4982_g0 (strip d4982_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3000 3024 17 3 671328) (by decide +kernel) ⟨l1_3_0,l1_3_1,trivial⟩
theorem l1_4_0 : testStripSemantic d0 d4982_g0 (strip d4982_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3000 3024 17 3 671328 38 111654627260609693 := ⟨r1958,74,311,t1958,by decide +kernel⟩
theorem l1_4_1 : testStripSemantic d0 d4982_g0 (strip d4982_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3000 3024 17 3 671328 36 108188091711881628 := ⟨r2021,74,322,t2021,by decide +kernel⟩
theorem s1_4 : Schedule (strip d4982_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3024 113798363888657162 (testStripSemantic d0 d4982_g0 (strip d4982_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3000 3024 17 3 671328) := schedule (strip d4982_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3024 113798363888657162 4709861536368201 [⟨38,5132481,111654627260609693⟩,⟨36,100000000,108188091711881628⟩] (testStripSemantic d0 d4982_g0 (strip d4982_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3000 3024 17 3 671328) (by decide +kernel) ⟨l1_4_0,l1_4_1,trivial⟩
theorem l1_5_0 : testStripSemantic d0 d4982_g0 (strip d4982_g0 ⟨3115,1080⟩ (finish d4982_g0)) 3000 3024 17 3 671328 38 111654627260609693 := ⟨r1958,74,311,t1958,by decide +kernel⟩
theorem l1_5_1 : testStripSemantic d0 d4982_g0 (strip d4982_g0 ⟨3115,1080⟩ (finish d4982_g0)) 3000 3024 17 3 671328 36 108188091711881628 := ⟨r2021,74,322,t2021,by decide +kernel⟩
theorem s1_5 : Schedule (strip d4982_g0 ⟨3115,1080⟩ (finish d4982_g0)) 3024 113798363888657162 (testStripSemantic d0 d4982_g0 (strip d4982_g0 ⟨3115,1080⟩ (finish d4982_g0)) 3000 3024 17 3 671328) := schedule (strip d4982_g0 ⟨3115,1080⟩ (finish d4982_g0)) 3024 113798363888657162 5260499885823784 [⟨38,5132481,111654627260609693⟩,⟨36,100000000,108188091711881628⟩] (testStripSemantic d0 d4982_g0 (strip d4982_g0 ⟨3115,1080⟩ (finish d4982_g0)) 3000 3024 17 3 671328) (by decide +kernel) ⟨l1_5_0,l1_5_1,trivial⟩
theorem f1 : windowSemantic d0 3000 3024 17 3 671328 113798363888657162 := ⟨d4982_g0,g0loss,g0ok,g0lossok,d4982_g0s,WindowCoverSemantic.more empty ⟨910,402⟩ s1_0 (WindowCoverSemantic.more ⟨910,402⟩ ⟨1505,608⟩ s1_1 (WindowCoverSemantic.more ⟨1505,608⟩ ⟨2100,804⟩ s1_2 (WindowCoverSemantic.more ⟨2100,804⟩ ⟨2625,952⟩ s1_3 (WindowCoverSemantic.more ⟨2625,952⟩ ⟨3115,1080⟩ s1_4 (WindowCoverSemantic.last ⟨3115,1080⟩ s1_5)))))⟩
def d4537_g0 : Seed := ⟨g0,4537,4543747,4575802⟩
theorem d4537_g0s : SafePlus d4537_g0 g0loss 3000 3024 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e8 : Band.Earn 3500 1148 629 960000 74292430925927366208 := approveClipFast 3500 1148 629 960000 36 804 2789 74292430925927366208 (by decide +kernel)
theorem e9 : Band.Earn 3500 1148 629 4537 251630795383929936 := approveClipFast 3500 1148 629 4537 37 804 2789 251630795383929936 (by decide +kernel)
theorem e10 : Band.Earn 3500 1040 520 4537 233445368349346824 := approveClipFast 3500 1040 520 4537 87 672 2906 233445368349346824 (by decide +kernel)
def r1184 : Suite := ⟨⟨3500,1148,960000,4537,6,619,306,551,629,520,1040,6⟩,614,619,553,11,10,0,9943,135778,2116829,373558,2116829,388629,68581,⟨2733,6,584,53,55,80,10,131,24,79,446,128⟩,⟨15485,6,584,77,288,180,17,301,58,29,760,210⟩,4236,1216,1209,121⟩
theorem ts1184 : SoundFracExact r1184 3024 17 3 := SoundFracExact.ok _ _ _ _ (by decide +kernel)
theorem t1184 : PreparedSemantic r1184 3000 3024 17 3 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1184 3000 3024 g0 g1 g0loss 74292430925927366208 251630795383929936 67826829515822309880 233445368349346824 g0ok g1ok g0lossok fp e8 e9 e2 e10 (by decide +kernel) P hm
  exact ts1184.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem l2_0_0 : testStripSemantic d0 d4537_g0 (strip d4537_g0 empty ⟨910,402⟩) 3000 3024 17 3 616896 34 118117013380483598 := ⟨r1184,68,313,t1184,by decide +kernel⟩
def r1209 : Suite := ⟨⟨3500,1148,960000,4537,6,619,305,551,629,520,1040,6⟩,614,619,553,11,10,0,9983,136330,2123694,374769,2123694,389869,68800,⟨2724,6,584,53,55,80,10,122,26,75,437,130⟩,⟨15435,6,584,77,287,180,17,300,58,29,759,210⟩,4147,1234,1207,121⟩
theorem ts1209 : SoundFracExact r1209 3024 17 3 := SoundFracExact.ok _ _ _ _ (by decide +kernel)
theorem t1209 : PreparedSemantic r1209 3000 3024 17 3 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1209 3000 3024 g0 g1 g0loss 74292430925927366208 251630795383929936 67826829515822309880 233445368349346824 g0ok g1ok g0lossok fp e8 e9 e2 e10 (by decide +kernel) P hm
  exact ts1209.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem l2_0_1 : testStripSemantic d0 d4537_g0 (strip d4537_g0 empty ⟨910,402⟩) 3000 3024 17 3 616896 33 117678125414754028 := ⟨r1209,68,318,t1209,by decide +kernel⟩
theorem s2_0 : Schedule (strip d4537_g0 empty ⟨910,402⟩) 3024 124236085798728719 (testStripSemantic d0 d4537_g0 (strip d4537_g0 empty ⟨910,402⟩) 3000 3024 17 3 616896) := schedule (strip d4537_g0 empty ⟨910,402⟩) 3024 124236085798728719 1006220191228084 [⟨34,2857899,118117013380483598⟩,⟨33,100000000,117678125414754028⟩] (testStripSemantic d0 d4537_g0 (strip d4537_g0 empty ⟨910,402⟩) 3000 3024 17 3 616896) (by decide +kernel) ⟨l2_0_0,l2_0_1,trivial⟩
theorem l2_1_0 : testStripSemantic d0 d4537_g0 (strip d4537_g0 ⟨910,402⟩ ⟨1505,608⟩) 3000 3024 17 3 616896 34 118117013380483598 := ⟨r1184,68,313,t1184,by decide +kernel⟩
theorem l2_1_1 : testStripSemantic d0 d4537_g0 (strip d4537_g0 ⟨910,402⟩ ⟨1505,608⟩) 3000 3024 17 3 616896 33 117678125414754028 := ⟨r1209,68,318,t1209,by decide +kernel⟩
theorem s2_1 : Schedule (strip d4537_g0 ⟨910,402⟩ ⟨1505,608⟩) 3024 124236085798728719 (testStripSemantic d0 d4537_g0 (strip d4537_g0 ⟨910,402⟩ ⟨1505,608⟩) 3000 3024 17 3 616896) := schedule (strip d4537_g0 ⟨910,402⟩ ⟨1505,608⟩) 3024 124236085798728719 2315752080465921 [⟨34,2857899,118117013380483598⟩,⟨33,100000000,117678125414754028⟩] (testStripSemantic d0 d4537_g0 (strip d4537_g0 ⟨910,402⟩ ⟨1505,608⟩) 3000 3024 17 3 616896) (by decide +kernel) ⟨l2_1_0,l2_1_1,trivial⟩
def r1160 : Suite := ⟨⟨3500,1148,960000,4537,6,619,312,551,629,520,1040,6⟩,614,619,553,11,10,0,9702,132466,2075636,366288,2075636,381187,67268,⟨2787,6,584,53,56,82,10,129,25,79,444,129⟩,⟨15792,6,584,78,289,153,19,283,64,32,748,218⟩,4218,1226,1221,123⟩
theorem ts1160 : SoundFracExact r1160 3024 17 3 := SoundFracExact.ok _ _ _ _ (by decide +kernel)
theorem t1160 : PreparedSemantic r1160 3000 3024 17 3 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1160 3000 3024 g0 g1 g0loss 74292430925927366208 251630795383929936 67826829515822309880 233445368349346824 g0ok g1ok g0lossok fp e8 e9 e2 e10 (by decide +kernel) P hm
  exact ts1160.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem l2_2_0 : testStripSemantic d0 d4537_g0 (strip d4537_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3000 3024 17 3 616896 35 120727636375955042 := ⟨r1160,68,307,t1160,by decide +kernel⟩
theorem l2_2_1 : testStripSemantic d0 d4537_g0 (strip d4537_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3000 3024 17 3 616896 33 117678125414754028 := ⟨r1209,68,318,t1209,by decide +kernel⟩
theorem s2_2 : Schedule (strip d4537_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3024 124236085798728719 (testStripSemantic d0 d4537_g0 (strip d4537_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3000 3024 17 3 616896) := schedule (strip d4537_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3024 124236085798728719 3488137098389832 [⟨35,5560970,120727636375955042⟩,⟨33,100000000,117678125414754028⟩] (testStripSemantic d0 d4537_g0 (strip d4537_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3000 3024 17 3 616896) (by decide +kernel) ⟨l2_2_0,l2_2_1,trivial⟩
theorem l2_3_0 : testStripSemantic d0 d4537_g0 (strip d4537_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3000 3024 17 3 616896 35 120727636375955042 := ⟨r1160,68,307,t1160,by decide +kernel⟩
theorem l2_3_1 : testStripSemantic d0 d4537_g0 (strip d4537_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3000 3024 17 3 616896 33 117678125414754028 := ⟨r1209,68,318,t1209,by decide +kernel⟩
theorem s2_3 : Schedule (strip d4537_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3024 124236085798728719 (testStripSemantic d0 d4537_g0 (strip d4537_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3000 3024 17 3 616896) := schedule (strip d4537_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3024 124236085798728719 4753471780355145 [⟨35,5560970,120727636375955042⟩,⟨33,100000000,117678125414754028⟩] (testStripSemantic d0 d4537_g0 (strip d4537_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3000 3024 17 3 616896) (by decide +kernel) ⟨l2_3_0,l2_3_1,trivial⟩
def r1136 : Suite := ⟨⟨3500,1148,960000,4537,6,619,318,551,629,520,1040,6⟩,614,619,553,11,10,0,9461,129155,2034444,359019,2034444,373745,65955,⟨2844,6,584,53,58,84,10,127,26,79,442,130⟩,⟨16112,6,584,78,300,155,19,288,64,32,753,218⟩,4199,1236,1234,124⟩
theorem ts1136 : SoundFracExact r1136 3024 17 3 := SoundFracExact.ok _ _ _ _ (by decide +kernel)
theorem t1136 : PreparedSemantic r1136 3000 3024 17 3 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1136 3000 3024 g0 g1 g0loss 74292430925927366208 251630795383929936 67826829515822309880 233445368349346824 g0ok g1ok g0lossok fp e8 e9 e2 e10 (by decide +kernel) P hm
  exact ts1136.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem l2_4_0 : testStripSemantic d0 d4537_g0 (strip d4537_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3000 3024 17 3 616896 36 123431638879278392 := ⟨r1136,68,301,t1136,by decide +kernel⟩
theorem l2_4_1 : testStripSemantic d0 d4537_g0 (strip d4537_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3000 3024 17 3 616896 33 117678125414754028 := ⟨r1209,68,318,t1209,by decide +kernel⟩
theorem s2_4 : Schedule (strip d4537_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3024 124236085798728719 (testStripSemantic d0 d4537_g0 (strip d4537_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3000 3024 17 3 616896) := schedule (strip d4537_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3024 124236085798728719 5515651125813383 [⟨36,8124538,123431638879278392⟩,⟨33,100000000,117678125414754028⟩] (testStripSemantic d0 d4537_g0 (strip d4537_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3000 3024 17 3 616896) (by decide +kernel) ⟨l2_4_0,l2_4_1,trivial⟩
theorem l2_5_0 : testStripSemantic d0 d4537_g0 (strip d4537_g0 ⟨3115,1080⟩ (finish d4537_g0)) 3000 3024 17 3 616896 36 123431638879278392 := ⟨r1136,68,301,t1136,by decide +kernel⟩
theorem l2_5_1 : testStripSemantic d0 d4537_g0 (strip d4537_g0 ⟨3115,1080⟩ (finish d4537_g0)) 3000 3024 17 3 616896 33 117678125414754028 := ⟨r1209,68,318,t1209,by decide +kernel⟩
theorem s2_5 : Schedule (strip d4537_g0 ⟨3115,1080⟩ (finish d4537_g0)) 3024 124236085798728719 (testStripSemantic d0 d4537_g0 (strip d4537_g0 ⟨3115,1080⟩ (finish d4537_g0)) 3000 3024 17 3 616896) := schedule (strip d4537_g0 ⟨3115,1080⟩ (finish d4537_g0)) 3024 124236085798728719 6160495779661245 [⟨36,8124538,123431638879278392⟩,⟨33,100000000,117678125414754028⟩] (testStripSemantic d0 d4537_g0 (strip d4537_g0 ⟨3115,1080⟩ (finish d4537_g0)) 3000 3024 17 3 616896) (by decide +kernel) ⟨l2_5_0,l2_5_1,trivial⟩
theorem f2 : windowSemantic d0 3000 3024 17 3 616896 124236085798728719 := ⟨d4537_g0,g0loss,g0ok,g0lossok,d4537_g0s,WindowCoverSemantic.more empty ⟨910,402⟩ s2_0 (WindowCoverSemantic.more ⟨910,402⟩ ⟨1505,608⟩ s2_1 (WindowCoverSemantic.more ⟨1505,608⟩ ⟨2100,804⟩ s2_2 (WindowCoverSemantic.more ⟨2100,804⟩ ⟨2625,952⟩ s2_3 (WindowCoverSemantic.more ⟨2625,952⟩ ⟨3115,1080⟩ s2_4 (WindowCoverSemantic.last ⟨3115,1080⟩ s2_5)))))⟩
def r1188 : Suite := ⟨⟨3500,1148,960000,4537,6,619,306,555,629,520,1040,6⟩,614,619,557,10,10,0,10177,138986,1983134,349964,1983134,365880,64567,⟨2917,6,584,57,54,86,10,130,26,81,469,138⟩,⟨16529,6,584,79,304,146,20,291,65,32,762,221⟩,4506,1326,1250,125⟩
theorem ts1188 : SoundFracExact r1188 3024 17 3 := SoundFracExact.ok _ _ _ _ (by decide +kernel)
theorem t1188 : PreparedSemantic r1188 3000 3024 17 3 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1188 3000 3024 g0 g1 g0loss 74292430925927366208 251630795383929936 67826829515822309880 233445368349346824 g0ok g1ok g0lossok fp e8 e9 e2 e10 (by decide +kernel) P hm
  exact ts1188.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem l3_0_0 : testStripSemantic d0 d4537_g0 (strip d4537_g0 empty ⟨910,402⟩) 3000 3024 17 3 580608 34 133423556191667187 := ⟨r1188,64,313,t1188,by decide +kernel⟩
def r1213 : Suite := ⟨⟨3500,1148,960000,4537,6,619,305,555,629,520,1040,6⟩,614,619,557,10,10,0,10218,139542,1989566,351099,1989566,367048,64773,⟨2908,6,584,57,54,85,10,134,25,82,473,137⟩,⟨16475,6,584,79,302,146,20,290,65,32,761,221⟩,4546,1318,1248,125⟩
theorem ts1213 : SoundFracExact r1213 3024 17 3 := SoundFracExact.ok _ _ _ _ (by decide +kernel)
theorem t1213 : PreparedSemantic r1213 3000 3024 17 3 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1213 3000 3024 g0 g1 g0loss 74292430925927366208 251630795383929936 67826829515822309880 233445368349346824 g0ok g1ok g0lossok fp e8 e9 e2 e10 (by decide +kernel) P hm
  exact ts1213.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem l3_0_1 : testStripSemantic d0 d4537_g0 (strip d4537_g0 empty ⟨910,402⟩) 3000 3024 17 3 580608 33 133022358646406638 := ⟨r1213,64,318,t1213,by decide +kernel⟩
theorem s3_0 : Schedule (strip d4537_g0 empty ⟨910,402⟩) 3024 140108086126388402 (testStripSemantic d0 d4537_g0 (strip d4537_g0 empty ⟨910,402⟩) 3000 3024 17 3 580608) := schedule (strip d4537_g0 empty ⟨910,402⟩) 3024 140108086126388402 1006220191228084 [⟨34,2857899,133423556191667187⟩,⟨33,100000000,133022358646406638⟩] (testStripSemantic d0 d4537_g0 (strip d4537_g0 empty ⟨910,402⟩) 3000 3024 17 3 580608) (by decide +kernel) ⟨l3_0_0,l3_0_1,trivial⟩
theorem l3_1_0 : testStripSemantic d0 d4537_g0 (strip d4537_g0 ⟨910,402⟩ ⟨1505,608⟩) 3000 3024 17 3 580608 34 133423556191667187 := ⟨r1188,64,313,t1188,by decide +kernel⟩
theorem l3_1_1 : testStripSemantic d0 d4537_g0 (strip d4537_g0 ⟨910,402⟩ ⟨1505,608⟩) 3000 3024 17 3 580608 33 133022358646406638 := ⟨r1213,64,318,t1213,by decide +kernel⟩
theorem s3_1 : Schedule (strip d4537_g0 ⟨910,402⟩ ⟨1505,608⟩) 3024 140108086126388402 (testStripSemantic d0 d4537_g0 (strip d4537_g0 ⟨910,402⟩ ⟨1505,608⟩) 3000 3024 17 3 580608) := schedule (strip d4537_g0 ⟨910,402⟩ ⟨1505,608⟩) 3024 140108086126388402 2315752080465921 [⟨34,2857899,133423556191667187⟩,⟨33,100000000,133022358646406638⟩] (testStripSemantic d0 d4537_g0 (strip d4537_g0 ⟨910,402⟩ ⟨1505,608⟩) 3000 3024 17 3 580608) (by decide +kernel) ⟨l3_1_0,l3_1_1,trivial⟩
theorem l3_2_0 : testStripSemantic d0 d4537_g0 (strip d4537_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3000 3024 17 3 580608 34 133423556191667187 := ⟨r1188,64,313,t1188,by decide +kernel⟩
theorem l3_2_1 : testStripSemantic d0 d4537_g0 (strip d4537_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3000 3024 17 3 580608 33 133022358646406638 := ⟨r1213,64,318,t1213,by decide +kernel⟩
theorem s3_2 : Schedule (strip d4537_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3024 140108086126388402 (testStripSemantic d0 d4537_g0 (strip d4537_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3000 3024 17 3 580608) := schedule (strip d4537_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3024 140108086126388402 3795744010786613 [⟨34,2857899,133423556191667187⟩,⟨33,100000000,133022358646406638⟩] (testStripSemantic d0 d4537_g0 (strip d4537_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3000 3024 17 3 580608) (by decide +kernel) ⟨l3_2_0,l3_2_1,trivial⟩
def r1164 : Suite := ⟨⟨3500,1148,960000,4537,6,619,312,555,629,520,1040,6⟩,614,619,557,10,10,0,9934,135650,1944543,343154,1944543,358874,63330,⟨2975,6,584,58,55,76,11,128,27,76,473,141⟩,⟨16857,6,584,79,316,149,20,296,65,32,767,221⟩,4557,1360,1262,126⟩
theorem ts1164 : SoundFracExact r1164 3024 17 3 := SoundFracExact.ok _ _ _ _ (by decide +kernel)
theorem t1164 : PreparedSemantic r1164 3000 3024 17 3 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1164 3000 3024 g0 g1 g0loss 74292430925927366208 251630795383929936 67826829515822309880 233445368349346824 g0ok g1ok g0lossok fp e8 e9 e2 e10 (by decide +kernel) P hm
  exact ts1164.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem l3_3_0 : testStripSemantic d0 d4537_g0 (strip d4537_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3000 3024 17 3 580608 35 138113856083739239 := ⟨r1164,64,307,t1164,by decide +kernel⟩
theorem l3_3_1 : testStripSemantic d0 d4537_g0 (strip d4537_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3000 3024 17 3 580608 33 133022358646406638 := ⟨r1213,64,318,t1213,by decide +kernel⟩
theorem s3_3 : Schedule (strip d4537_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3024 140108086126388402 (testStripSemantic d0 d4537_g0 (strip d4537_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3000 3024 17 3 580608) := schedule (strip d4537_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3024 140108086126388402 4753471780355145 [⟨35,5560970,138113856083739239⟩,⟨33,100000000,133022358646406638⟩] (testStripSemantic d0 d4537_g0 (strip d4537_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3000 3024 17 3 580608) (by decide +kernel) ⟨l3_3_0,l3_3_1,trivial⟩
theorem l3_4_0 : testStripSemantic d0 d4537_g0 (strip d4537_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3000 3024 17 3 580608 35 138113856083739239 := ⟨r1164,64,307,t1164,by decide +kernel⟩
theorem l3_4_1 : testStripSemantic d0 d4537_g0 (strip d4537_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3000 3024 17 3 580608 33 133022358646406638 := ⟨r1213,64,318,t1213,by decide +kernel⟩
theorem s3_4 : Schedule (strip d4537_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3024 140108086126388402 (testStripSemantic d0 d4537_g0 (strip d4537_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3000 3024 17 3 580608) := schedule (strip d4537_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3024 140108086126388402 5988174650116283 [⟨35,5560970,138113856083739239⟩,⟨33,100000000,133022358646406638⟩] (testStripSemantic d0 d4537_g0 (strip d4537_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3000 3024 17 3 580608) (by decide +kernel) ⟨l3_4_0,l3_4_1,trivial⟩
theorem l3_5_0 : testStripSemantic d0 d4537_g0 (strip d4537_g0 ⟨3115,1080⟩ (finish d4537_g0)) 3000 3024 17 3 580608 35 138113856083739239 := ⟨r1164,64,307,t1164,by decide +kernel⟩
theorem l3_5_1 : testStripSemantic d0 d4537_g0 (strip d4537_g0 ⟨3115,1080⟩ (finish d4537_g0)) 3000 3024 17 3 580608 33 133022358646406638 := ⟨r1213,64,318,t1213,by decide +kernel⟩
theorem s3_5 : Schedule (strip d4537_g0 ⟨3115,1080⟩ (finish d4537_g0)) 3024 140108086126388402 (testStripSemantic d0 d4537_g0 (strip d4537_g0 ⟨3115,1080⟩ (finish d4537_g0)) 3000 3024 17 3 580608) := schedule (strip d4537_g0 ⟨3115,1080⟩ (finish d4537_g0)) 3024 140108086126388402 6688262875668318 [⟨35,5560970,138113856083739239⟩,⟨33,100000000,133022358646406638⟩] (testStripSemantic d0 d4537_g0 (strip d4537_g0 ⟨3115,1080⟩ (finish d4537_g0)) 3000 3024 17 3 580608) (by decide +kernel) ⟨l3_5_0,l3_5_1,trivial⟩
theorem f3 : windowSemantic d0 3000 3024 17 3 580608 140108086126388402 := ⟨d4537_g0,g0loss,g0ok,g0lossok,d4537_g0s,WindowCoverSemantic.more empty ⟨910,402⟩ s3_0 (WindowCoverSemantic.more ⟨910,402⟩ ⟨1505,608⟩ s3_1 (WindowCoverSemantic.more ⟨1505,608⟩ ⟨2100,804⟩ s3_2 (WindowCoverSemantic.more ⟨2100,804⟩ ⟨2625,952⟩ s3_3 (WindowCoverSemantic.more ⟨2625,952⟩ ⟨3115,1080⟩ s3_4 (WindowCoverSemantic.last ⟨3115,1080⟩ s3_5)))))⟩
def d4359_g0 : Seed := ⟨g0,4359,4458998,4490376⟩
theorem d4359_g0s : SafePlus d4359_g0 g0loss 3000 3024 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e11 : Band.Earn 3500 1148 623 960000 74642882377555780488 := approveClipFast 3500 1148 623 960000 42 798 2795 74642882377555780488 (by decide +kernel)
theorem e12 : Band.Earn 3500 1148 623 4359 239280748751275488 := approveClipFast 3500 1148 623 4359 43 798 2795 239280748751275488 (by decide +kernel)
theorem e13 : Band.Earn 3500 1056 528 4359 225442458617596776 := approveClipFast 3500 1056 528 4359 88 683 2897 225442458617596776 (by decide +kernel)
def r863 : Suite := ⟨⟨3500,1148,960000,4359,6,614,305,554,623,528,1056,6⟩,609,614,556,10,9,0,10159,138736,1810590,319515,1810590,336016,59297,⟨3195,6,584,58,59,93,10,141,26,88,486,140⟩,⟨18104,6,584,84,305,159,20,312,66,33,813,232⟩,4694,1354,1282,128⟩
theorem ts863 : SoundFracExact r863 3024 17 3 := SoundFracExact.ok _ _ _ _ (by decide +kernel)
theorem t863 : PreparedSemantic r863 3000 3024 17 3 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r863 3000 3024 g0 g2 g0loss 74642882377555780488 239280748751275488 69281709239408064120 225442458617596776 g0ok g2ok g0lossok fp e11 e12 e6 e13 (by decide +kernel) P hm
  exact ts863.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem l4_0_0 : testStripSemantic d0 d4359_g0 (strip d4359_g0 empty ⟨910,402⟩) 3000 3024 17 3 544320 33 143481049750451485 := ⟨r863,60,309,t863,by decide +kernel⟩
def r884 : Suite := ⟨⟨3500,1148,960000,4359,6,614,303,554,623,528,1056,6⟩,609,614,556,10,9,0,10240,139846,1822489,321615,1822489,338188,59680,⟨3174,6,584,58,59,93,10,140,26,87,485,140⟩,⟨17986,6,584,84,302,158,20,310,66,33,811,232⟩,4684,1352,1278,128⟩
theorem ts884 : SoundFracExact r884 3024 17 3 := SoundFracExact.ok _ _ _ _ (by decide +kernel)
theorem t884 : PreparedSemantic r884 3000 3024 17 3 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r884 3000 3024 g0 g2 g0loss 74642882377555780488 239280748751275488 69281709239408064120 225442458617596776 g0ok g2ok g0lossok fp e11 e12 e6 e13 (by decide +kernel) P hm
  exact ts884.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem l4_0_1 : testStripSemantic d0 d4359_g0 (strip d4359_g0 empty ⟨910,402⟩) 3000 3024 17 3 544320 32 142349490649318221 := ⟨r884,60,314,t884,by decide +kernel⟩
theorem s4_0 : Schedule (strip d4359_g0 empty ⟨910,402⟩) 3024 149722135201854664 (testStripSemantic d0 d4359_g0 (strip d4359_g0 empty ⟨910,402⟩) 3000 3024 17 3 544320) := schedule (strip d4359_g0 empty ⟨910,402⟩) 3024 149722135201854664 1097641224783841 [⟨33,2942001,143481049750451485⟩,⟨32,100000000,142349490649318221⟩] (testStripSemantic d0 d4359_g0 (strip d4359_g0 empty ⟨910,402⟩) 3000 3024 17 3 544320) (by decide +kernel) ⟨l4_0_0,l4_0_1,trivial⟩
theorem l4_1_0 : testStripSemantic d0 d4359_g0 (strip d4359_g0 ⟨910,402⟩ ⟨1505,608⟩) 3000 3024 17 3 544320 33 143481049750451485 := ⟨r863,60,309,t863,by decide +kernel⟩
theorem l4_1_1 : testStripSemantic d0 d4359_g0 (strip d4359_g0 ⟨910,402⟩ ⟨1505,608⟩) 3000 3024 17 3 544320 32 142349490649318221 := ⟨r884,60,314,t884,by decide +kernel⟩
theorem s4_1 : Schedule (strip d4359_g0 ⟨910,402⟩ ⟨1505,608⟩) 3024 149722135201854664 (testStripSemantic d0 d4359_g0 (strip d4359_g0 ⟨910,402⟩ ⟨1505,608⟩) 3000 3024 17 3 544320) := schedule (strip d4359_g0 ⟨910,402⟩ ⟨1505,608⟩) 3024 149722135201854664 2526151802614909 [⟨33,2942001,143481049750451485⟩,⟨32,100000000,142349490649318221⟩] (testStripSemantic d0 d4359_g0 (strip d4359_g0 ⟨910,402⟩ ⟨1505,608⟩) 3000 3024 17 3 544320) (by decide +kernel) ⟨l4_1_0,l4_1_1,trivial⟩
theorem l4_2_0 : testStripSemantic d0 d4359_g0 (strip d4359_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3000 3024 17 3 544320 33 143481049750451485 := ⟨r863,60,309,t863,by decide +kernel⟩
theorem l4_2_1 : testStripSemantic d0 d4359_g0 (strip d4359_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3000 3024 17 3 544320 32 142349490649318221 := ⟨r884,60,314,t884,by decide +kernel⟩
theorem s4_2 : Schedule (strip d4359_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3024 149722135201854664 (testStripSemantic d0 d4359_g0 (strip d4359_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3000 3024 17 3 544320) := schedule (strip d4359_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3024 149722135201854664 4140609720702117 [⟨33,2942001,143481049750451485⟩,⟨32,100000000,142349490649318221⟩] (testStripSemantic d0 d4359_g0 (strip d4359_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3000 3024 17 3 544320) (by decide +kernel) ⟨l4_2_0,l4_2_1,trivial⟩
def r843 : Suite := ⟨⟨3500,1148,960000,4359,6,614,311,554,623,528,1056,6⟩,609,614,556,10,9,0,9916,135406,1774894,313216,1774894,329498,58146,⟨3259,6,584,58,60,83,11,139,27,83,484,141⟩,⟨18468,6,584,85,307,162,20,314,67,33,821,235⟩,4676,1362,1295,129⟩
theorem ts843 : SoundFracExact r843 3024 17 3 := SoundFracExact.ok _ _ _ _ (by decide +kernel)
theorem t843 : PreparedSemantic r843 3000 3024 17 3 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r843 3000 3024 g0 g2 g0loss 74642882377555780488 239280748751275488 69281709239408064120 225442458617596776 g0ok g2ok g0lossok fp e11 e12 e6 e13 (by decide +kernel) P hm
  exact ts843.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem l4_3_0 : testStripSemantic d0 d4359_g0 (strip d4359_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3000 3024 17 3 544320 34 146565596263913985 := ⟨r843,60,303,t843,by decide +kernel⟩
theorem l4_3_1 : testStripSemantic d0 d4359_g0 (strip d4359_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3000 3024 17 3 544320 32 142349490649318221 := ⟨r884,60,314,t884,by decide +kernel⟩
theorem s4_3 : Schedule (strip d4359_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3024 149722135201854664 (testStripSemantic d0 d4359_g0 (strip d4359_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3000 3024 17 3 544320) := schedule (strip d4359_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3024 149722135201854664 5172664242198243 [⟨34,5720169,146565596263913985⟩,⟨32,100000000,142349490649318221⟩] (testStripSemantic d0 d4359_g0 (strip d4359_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3000 3024 17 3 544320) (by decide +kernel) ⟨l4_3_0,l4_3_1,trivial⟩
theorem l4_4_0 : testStripSemantic d0 d4359_g0 (strip d4359_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3000 3024 17 3 544320 34 146565596263913985 := ⟨r843,60,303,t843,by decide +kernel⟩
theorem l4_4_1 : testStripSemantic d0 d4359_g0 (strip d4359_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3000 3024 17 3 544320 32 142349490649318221 := ⟨r884,60,314,t884,by decide +kernel⟩
theorem s4_4 : Schedule (strip d4359_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3024 149722135201854664 (testStripSemantic d0 d4359_g0 (strip d4359_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3000 3024 17 3 544320) := schedule (strip d4359_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3024 149722135201854664 6516251346374934 [⟨34,5720169,146565596263913985⟩,⟨32,100000000,142349490649318221⟩] (testStripSemantic d0 d4359_g0 (strip d4359_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3000 3024 17 3 544320) (by decide +kernel) ⟨l4_4_0,l4_4_1,trivial⟩
def r824 : Suite := ⟨⟨3500,1148,960000,4359,6,614,316,554,623,528,1056,6⟩,609,614,556,10,9,0,9714,132631,1745147,307967,1745147,324067,57188,⟨3315,6,584,58,61,84,11,137,28,84,482,142⟩,⟨18783,6,584,85,317,165,20,319,67,33,826,235⟩,4657,1372,1306,131⟩
theorem ts824 : SoundFracExact r824 3024 17 3 := SoundFracExact.ok _ _ _ _ (by decide +kernel)
theorem t824 : PreparedSemantic r824 3000 3024 17 3 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r824 3000 3024 g0 g2 g0loss 74642882377555780488 239280748751275488 69281709239408064120 225442458617596776 g0ok g2ok g0lossok fp e11 e12 e6 e13 (by decide +kernel) P hm
  exact ts824.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem l4_5_0 : testStripSemantic d0 d4359_g0 (strip d4359_g0 ⟨3115,1080⟩ (finish d4359_g0)) 3000 3024 17 3 544320 35 149353749675812271 := ⟨r824,60,298,t824,by decide +kernel⟩
theorem l4_5_1 : testStripSemantic d0 d4359_g0 (strip d4359_g0 ⟨3115,1080⟩ (finish d4359_g0)) 3000 3024 17 3 544320 32 142349490649318221 := ⟨r884,60,314,t884,by decide +kernel⟩
theorem s4_5 : Schedule (strip d4359_g0 ⟨3115,1080⟩ (finish d4359_g0)) 3024 149722135201854664 (testStripSemantic d0 d4359_g0 (strip d4359_g0 ⟨3115,1080⟩ (finish d4359_g0)) 3000 3024 17 3 544320) := schedule (strip d4359_g0 ⟨3115,1080⟩ (finish d4359_g0)) 3024 149722135201854664 6688262875668318 [⟨35,8351133,149353749675812271⟩,⟨32,100000000,142349490649318221⟩] (testStripSemantic d0 d4359_g0 (strip d4359_g0 ⟨3115,1080⟩ (finish d4359_g0)) 3000 3024 17 3 544320) (by decide +kernel) ⟨l4_5_0,l4_5_1,trivial⟩
theorem f4 : windowSemantic d0 3000 3024 17 3 544320 149722135201854664 := ⟨d4359_g0,g0loss,g0ok,g0lossok,d4359_g0s,WindowCoverSemantic.more empty ⟨910,402⟩ s4_0 (WindowCoverSemantic.more ⟨910,402⟩ ⟨1505,608⟩ s4_1 (WindowCoverSemantic.more ⟨1505,608⟩ ⟨2100,804⟩ s4_2 (WindowCoverSemantic.more ⟨2100,804⟩ ⟨2625,952⟩ s4_3 (WindowCoverSemantic.more ⟨2625,952⟩ ⟨3115,1080⟩ s4_4 (WindowCoverSemantic.last ⟨3115,1080⟩ s4_5)))))⟩
def d4181_g0 : Seed := ⟨g0,4181,4367035,4397677⟩
theorem d4181_g0s : SafePlus d4181_g0 g0loss 3000 3024 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e14 : Band.Earn 3500 1148 617 960000 74994447329408136600 := approveClipFast 3500 1148 617 960000 49 792 2801 74994447329408136600 (by decide +kernel)
theorem e15 : Band.Earn 3500 1148 617 4181 226807072432589736 := approveClipFast 3500 1148 617 4181 50 792 2801 226807072432589736 (by decide +kernel)
theorem e16 : Band.Earn 3500 1056 528 4181 212579875801444968 := approveClipFast 3500 1056 528 4181 88 683 2897 212579875801444968 (by decide +kernel)
def r626 : Suite := ⟨⟨3500,1148,960000,4181,6,609,302,553,617,528,1056,6⟩,604,609,555,9,8,0,10221,139594,1654973,292054,1654973,309173,54560,⟨3496,6,584,63,59,88,11,148,27,88,523,151⟩,⟨19806,6,584,90,302,173,20,330,68,34,867,246⟩,5132,1482,1313,131⟩
theorem ts626 : SoundFracExact r626 3024 17 3 := SoundFracExact.ok _ _ _ _ (by decide +kernel)
theorem t626 : PreparedSemantic r626 3000 3024 17 3 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r626 3000 3024 g0 g2 g0loss 74994447329408136600 226807072432589736 69281709239408064120 212579875801444968 g0ok g2ok g0lossok fp e14 e15 e6 e16 (by decide +kernel) P hm
  exact ts626.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem l5_0_0 : testStripSemantic d0 d4181_g0 (strip d4181_g0 empty ⟨910,402⟩) 3000 3024 17 3 508032 31 161347313827196257 := ⟨r626,56,310,t626,by decide +kernel⟩
theorem s5_0 : Schedule (strip d4181_g0 empty ⟨910,402⟩) 3024 169722751077280896 (testStripSemantic d0 d4181_g0 (strip d4181_g0 empty ⟨910,402⟩) 3000 3024 17 3 508032) := schedule (strip d4181_g0 empty ⟨910,402⟩) 3024 169722751077280896 1316579916348391 [⟨31,100000000,161347313827196257⟩] (testStripSemantic d0 d4181_g0 (strip d4181_g0 empty ⟨910,402⟩) 3000 3024 17 3 508032) (by decide +kernel) ⟨l5_0_0,trivial⟩
def r610 : Suite := ⟨⟨3500,1148,960000,4181,6,609,305,553,617,528,1056,6⟩,604,609,555,9,8,0,10100,137932,1638551,289156,1638551,306155,54027,⟨3531,6,584,63,60,89,11,145,28,89,520,152⟩,⟨20005,6,584,90,307,175,20,333,68,34,870,246⟩,5102,1492,1320,132⟩
theorem ts610 : SoundFracExact r610 3024 17 3 := SoundFracExact.ok _ _ _ _ (by decide +kernel)
theorem t610 : PreparedSemantic r610 3000 3024 17 3 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r610 3000 3024 g0 g2 g0loss 74994447329408136600 226807072432589736 69281709239408064120 212579875801444968 g0ok g2ok g0lossok fp e14 e15 e6 e16 (by decide +kernel) P hm
  exact ts610.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem l5_1_0 : testStripSemantic d0 d4181_g0 (strip d4181_g0 ⟨910,402⟩ ⟨1505,608⟩) 3000 3024 17 3 508032 32 163138148114861942 := ⟨r610,56,304,t610,by decide +kernel⟩
theorem l5_1_1 : testStripSemantic d0 d4181_g0 (strip d4181_g0 ⟨910,402⟩ ⟨1505,608⟩) 3000 3024 17 3 508032 31 161347313827196257 := ⟨r626,56,310,t626,by decide +kernel⟩
theorem s5_1 : Schedule (strip d4181_g0 ⟨910,402⟩ ⟨1505,608⟩) 3024 169722751077280896 (testStripSemantic d0 d4181_g0 (strip d4181_g0 ⟨910,402⟩ ⟨1505,608⟩) 3000 3024 17 3 508032) := schedule (strip d4181_g0 ⟨910,402⟩ ⟨1505,608⟩) 3024 169722751077280896 2762831356261691 [⟨32,3031204,163138148114861942⟩,⟨31,100000000,161347313827196257⟩] (testStripSemantic d0 d4181_g0 (strip d4181_g0 ⟨910,402⟩ ⟨1505,608⟩) 3000 3024 17 3 508032) (by decide +kernel) ⟨l5_1_0,l5_1_1,trivial⟩
theorem l5_2_0 : testStripSemantic d0 d4181_g0 (strip d4181_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3000 3024 17 3 508032 32 163138148114861942 := ⟨r610,56,304,t610,by decide +kernel⟩
theorem l5_2_1 : testStripSemantic d0 d4181_g0 (strip d4181_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3000 3024 17 3 508032 31 161347313827196257 := ⟨r626,56,310,t626,by decide +kernel⟩
theorem s5_2 : Schedule (strip d4181_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3024 169722751077280896 (testStripSemantic d0 d4181_g0 (strip d4181_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3000 3024 17 3 508032) := schedule (strip d4181_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3024 169722751077280896 4528550643138715 [⟨32,3031204,163138148114861942⟩,⟨31,100000000,161347313827196257⟩] (testStripSemantic d0 d4181_g0 (strip d4181_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3000 3024 17 3 508032) (by decide +kernel) ⟨l5_2_0,l5_2_1,trivial⟩
def r594 : Suite := ⟨⟨3500,1148,960000,4181,6,609,310,553,617,528,1056,6⟩,604,609,555,9,8,0,9898,135162,1611181,284326,1611181,301125,53139,⟨3591,6,584,63,61,91,11,143,29,91,518,153⟩,⟨20344,6,584,91,308,178,20,338,68,34,881,248⟩,5083,1502,1331,133⟩
theorem ts594 : SoundFracExact r594 3024 17 3 := SoundFracExact.ok _ _ _ _ (by decide +kernel)
theorem t594 : PreparedSemantic r594 3000 3024 17 3 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r594 3000 3024 g0 g2 g0loss 74994447329408136600 226807072432589736 69281709239408064120 212579875801444968 g0ok g2ok g0lossok fp e14 e15 e6 e16 (by decide +kernel) P hm
  exact ts594.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem l5_3_0 : testStripSemantic d0 d4181_g0 (strip d4181_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3000 3024 17 3 508032 33 166207844020380842 := ⟨r594,56,299,t594,by decide +kernel⟩
theorem l5_3_1 : testStripSemantic d0 d4181_g0 (strip d4181_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3000 3024 17 3 508032 31 161347313827196257 := ⟨r626,56,310,t626,by decide +kernel⟩
theorem s5_3 : Schedule (strip d4181_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3024 169722751077280896 (testStripSemantic d0 d4181_g0 (strip d4181_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3000 3024 17 3 508032) := schedule (strip d4181_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3024 169722751077280896 5642631268681296 [⟨33,5888760,166207844020380842⟩,⟨31,100000000,161347313827196257⟩] (testStripSemantic d0 d4181_g0 (strip d4181_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3000 3024 17 3 508032) (by decide +kernel) ⟨l5_3_0,l5_3_1,trivial⟩
theorem l5_4_0 : testStripSemantic d0 d4181_g0 (strip d4181_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3000 3024 17 3 508032 33 166207844020380842 := ⟨r594,56,299,t594,by decide +kernel⟩
theorem l5_4_1 : testStripSemantic d0 d4181_g0 (strip d4181_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3000 3024 17 3 508032 31 161347313827196257 := ⟨r626,56,310,t626,by decide +kernel⟩
theorem s5_4 : Schedule (strip d4181_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3024 169722751077280896 (testStripSemantic d0 d4181_g0 (strip d4181_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3000 3024 17 3 508032) := schedule (strip d4181_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3024 169722751077280896 7108291178399789 [⟨33,5888760,166207844020380842⟩,⟨31,100000000,161347313827196257⟩] (testStripSemantic d0 d4181_g0 (strip d4181_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3000 3024 17 3 508032) (by decide +kernel) ⟨l5_4_0,l5_4_1,trivial⟩
theorem l5_5_0 : testStripSemantic d0 d4181_g0 (strip d4181_g0 ⟨3115,1080⟩ (finish d4181_g0)) 3000 3024 17 3 508032 33 166207844020380842 := ⟨r594,56,299,t594,by decide +kernel⟩
theorem l5_5_1 : testStripSemantic d0 d4181_g0 (strip d4181_g0 ⟨3115,1080⟩ (finish d4181_g0)) 3000 3024 17 3 508032 31 161347313827196257 := ⟨r626,56,310,t626,by decide +kernel⟩
theorem s5_5 : Schedule (strip d4181_g0 ⟨3115,1080⟩ (finish d4181_g0)) 3024 169722751077280896 (testStripSemantic d0 d4181_g0 (strip d4181_g0 ⟨3115,1080⟩ (finish d4181_g0)) 3000 3024 17 3 508032) := schedule (strip d4181_g0 ⟨3115,1080⟩ (finish d4181_g0)) 3024 169722751077280896 7939334233848490 [⟨33,5888760,166207844020380842⟩,⟨31,100000000,161347313827196257⟩] (testStripSemantic d0 d4181_g0 (strip d4181_g0 ⟨3115,1080⟩ (finish d4181_g0)) 3000 3024 17 3 508032) (by decide +kernel) ⟨l5_5_0,l5_5_1,trivial⟩
theorem f5 : windowSemantic d0 3000 3024 17 3 508032 169722751077280896 := ⟨d4181_g0,g0loss,g0ok,g0lossok,d4181_g0s,WindowCoverSemantic.more empty ⟨910,402⟩ s5_0 (WindowCoverSemantic.more ⟨910,402⟩ ⟨1505,608⟩ s5_1 (WindowCoverSemantic.more ⟨1505,608⟩ ⟨2100,804⟩ s5_2 (WindowCoverSemantic.more ⟨2100,804⟩ ⟨2625,952⟩ s5_3 (WindowCoverSemantic.more ⟨2625,952⟩ ⟨3115,1080⟩ s5_4 (WindowCoverSemantic.last ⟨3115,1080⟩ s5_5)))))⟩
def d4048_g0 : Seed := ⟨g0,4048,4293043,4323093⟩
theorem d4048_g0s : SafePlus d4048_g0 g0loss 3000 3024 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e17 : Band.Earn 3500 1148 612 960000 75288274448333632416 := approveClipFast 3500 1148 612 960000 54 787 2806 75288274448333632416 (by decide +kernel)
theorem e18 : Band.Earn 3500 1148 612 4048 217521793477463832 := approveClipFast 3500 1148 612 4048 55 787 2806 217521793477463832 (by decide +kernel)
theorem e19 : Band.Earn 3500 1056 528 4048 202969069539938280 := approveClipFast 3500 1056 528 4048 88 683 2897 202969069539938280 (by decide +kernel)
def r446 : Suite := ⟨⟨3500,1148,960000,4048,6,605,300,553,612,528,1056,6⟩,601,605,555,8,8,0,10302,140701,1545390,272715,1305180,230325,40645,⟨3743,6,584,69,57,94,11,153,28,94,564,164⟩,⟨21210,6,584,92,322,171,21,347,69,34,896,251⟩,4760,1384,1337,150⟩
theorem ts446 : SoundFracExact r446 3024 17 3 := SoundFracExact.ok _ _ _ _ (by decide +kernel)
theorem t446 : PreparedSemantic r446 3000 3024 17 3 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r446 3000 3024 g0 g2 g0loss 75288274448333632416 217521793477463832 69281709239408064120 202969069539938280 g0ok g2ok g0lossok fp e17 e18 e6 e19 (by decide +kernel) P hm
  exact ts446.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem l6_0_0 : testStripSemantic d0 d4048_g0 (strip d4048_g0 empty ⟨910,402⟩) 3000 3024 17 3 471744 30 187052817705745150 := ⟨r446,52,307,t446,by decide +kernel⟩
theorem s6_0 : Schedule (strip d4048_g0 empty ⟨910,402⟩) 3024 196193987032913918 (testStripSemantic d0 d4048_g0 (strip d4048_g0 empty ⟨910,402⟩) 3000 3024 17 3 471744) := schedule (strip d4048_g0 empty ⟨910,402⟩) 3024 196193987032913918 1448145100832603 [⟨30,100000000,187052817705745150⟩] (testStripSemantic d0 d4048_g0 (strip d4048_g0 empty ⟨910,402⟩) 3000 3024 17 3 471744) (by decide +kernel) ⟨l6_0_0,trivial⟩
def r433 : Suite := ⟨⟨3500,1148,960000,4048,6,605,303,553,612,528,1056,6⟩,600,605,555,8,7,0,10181,139040,1490843,263090,1490843,280692,49534,⟨3880,6,584,70,59,97,11,149,30,97,566,168⟩,⟨21986,6,584,98,297,177,21,354,70,35,939,264⟩,5672,1684,1362,136⟩
theorem ts433 : SoundFracExact r433 3024 17 3 := SoundFracExact.ok _ _ _ _ (by decide +kernel)
theorem t433 : PreparedSemantic r433 3000 3024 17 3 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r433 3000 3024 g0 g2 g0loss 75288274448333632416 217521793477463832 69281709239408064120 202969069539938280 g0ok g2ok g0lossok fp e17 e18 e6 e19 (by decide +kernel) P hm
  exact ts433.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem l6_1_0 : testStripSemantic d0 d4048_g0 (strip d4048_g0 ⟨910,402⟩ ⟨1505,608⟩) 3000 3024 17 3 471744 31 190070387150461004 := ⟨r433,52,302,t433,by decide +kernel⟩
theorem l6_1_1 : testStripSemantic d0 d4048_g0 (strip d4048_g0 ⟨910,402⟩ ⟨1505,608⟩) 3000 3024 17 3 471744 30 187052817705745150 := ⟨r446,52,307,t446,by decide +kernel⟩
theorem s6_1 : Schedule (strip d4048_g0 ⟨910,402⟩ ⟨1505,608⟩) 3024 196193987032913918 (testStripSemantic d0 d4048_g0 (strip d4048_g0 ⟨910,402⟩ ⟨1505,608⟩) 3000 3024 17 3 471744) := schedule (strip d4048_g0 ⟨910,402⟩ ⟨1505,608⟩) 3024 196193987032913918 3030025343322033 [⟨31,3125987,190070387150461004⟩,⟨30,100000000,187052817705745150⟩] (testStripSemantic d0 d4048_g0 (strip d4048_g0 ⟨910,402⟩ ⟨1505,608⟩) 3000 3024 17 3 471744) (by decide +kernel) ⟨l6_1_0,l6_1_1,trivial⟩
theorem l6_2_0 : testStripSemantic d0 d4048_g0 (strip d4048_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3000 3024 17 3 471744 31 190070387150461004 := ⟨r433,52,302,t433,by decide +kernel⟩
theorem l6_2_1 : testStripSemantic d0 d4048_g0 (strip d4048_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3000 3024 17 3 471744 30 187052817705745150 := ⟨r446,52,307,t446,by decide +kernel⟩
theorem s6_2 : Schedule (strip d4048_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3024 196193987032913918 (testStripSemantic d0 d4048_g0 (strip d4048_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3000 3024 17 3 471744) := schedule (strip d4048_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3024 196193987032913918 4966507704543335 [⟨31,3125987,190070387150461004⟩,⟨30,100000000,187052817705745150⟩] (testStripSemantic d0 d4048_g0 (strip d4048_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3000 3024 17 3 471744) (by decide +kernel) ⟨l6_2_0,l6_2_1,trivial⟩
theorem l6_3_0 : testStripSemantic d0 d4048_g0 (strip d4048_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3000 3024 17 3 471744 31 190070387150461004 := ⟨r433,52,302,t433,by decide +kernel⟩
theorem l6_3_1 : testStripSemantic d0 d4048_g0 (strip d4048_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3000 3024 17 3 471744 30 187052817705745150 := ⟨r446,52,307,t446,by decide +kernel⟩
theorem s6_3 : Schedule (strip d4048_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3024 196193987032913918 (testStripSemantic d0 d4048_g0 (strip d4048_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3000 3024 17 3 471744) := schedule (strip d4048_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3024 196193987032913918 6768126812263478 [⟨31,3125987,190070387150461004⟩,⟨30,100000000,187052817705745150⟩] (testStripSemantic d0 d4048_g0 (strip d4048_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3000 3024 17 3 471744) (by decide +kernel) ⟨l6_3_0,l6_3_1,trivial⟩
def r421 : Suite := ⟨⟨3500,1148,960000,4048,6,605,309,553,612,528,1056,6⟩,600,605,555,8,7,0,9939,135716,1460759,257781,1460759,275122,48550,⟨3960,6,584,70,60,99,11,156,29,99,573,167⟩,⟨22439,6,584,98,307,155,23,338,76,38,923,270⟩,5749,1676,1376,137⟩
theorem ts421 : SoundFracExact r421 3024 17 3 := SoundFracExact.ok _ _ _ _ (by decide +kernel)
theorem t421 : PreparedSemantic r421 3000 3024 17 3 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r421 3000 3024 g0 g2 g0loss 75288274448333632416 217521793477463832 69281709239408064120 202969069539938280 g0ok g2ok g0lossok fp e17 e18 e6 e19 (by decide +kernel) P hm
  exact ts421.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem l6_4_0 : testStripSemantic d0 d4048_g0 (strip d4048_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3000 3024 17 3 471744 32 194458220951553327 := ⟨r421,52,296,t421,by decide +kernel⟩
theorem l6_4_1 : testStripSemantic d0 d4048_g0 (strip d4048_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3000 3024 17 3 471744 30 187052817705745150 := ⟨r446,52,307,t446,by decide +kernel⟩
theorem s6_4 : Schedule (strip d4048_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3024 196193987032913918 (testStripSemantic d0 d4048_g0 (strip d4048_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3000 3024 17 3 471744) := schedule (strip d4048_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3024 196193987032913918 7774279335387631 [⟨32,6067602,194458220951553327⟩,⟨30,100000000,187052817705745150⟩] (testStripSemantic d0 d4048_g0 (strip d4048_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3000 3024 17 3 471744) (by decide +kernel) ⟨l6_4_0,l6_4_1,trivial⟩
theorem l6_5_0 : testStripSemantic d0 d4048_g0 (strip d4048_g0 ⟨3115,1080⟩ (finish d4048_g0)) 3000 3024 17 3 471744 32 194458220951553327 := ⟨r421,52,296,t421,by decide +kernel⟩
theorem l6_5_1 : testStripSemantic d0 d4048_g0 (strip d4048_g0 ⟨3115,1080⟩ (finish d4048_g0)) 3000 3024 17 3 471744 30 187052817705745150 := ⟨r446,52,307,t446,by decide +kernel⟩
theorem s6_5 : Schedule (strip d4048_g0 ⟨3115,1080⟩ (finish d4048_g0)) 3024 196193987032913918 (testStripSemantic d0 d4048_g0 (strip d4048_g0 ⟨3115,1080⟩ (finish d4048_g0)) 3000 3024 17 3 471744) := schedule (strip d4048_g0 ⟨3115,1080⟩ (finish d4048_g0)) 3024 196193987032913918 8683184259319950 [⟨32,6067602,194458220951553327⟩,⟨30,100000000,187052817705745150⟩] (testStripSemantic d0 d4048_g0 (strip d4048_g0 ⟨3115,1080⟩ (finish d4048_g0)) 3000 3024 17 3 471744) (by decide +kernel) ⟨l6_5_0,l6_5_1,trivial⟩
theorem f6 : windowSemantic d0 3000 3024 17 3 471744 196193987032913918 := ⟨d4048_g0,g0loss,g0ok,g0lossok,d4048_g0s,WindowCoverSemantic.more empty ⟨910,402⟩ s6_0 (WindowCoverSemantic.more ⟨910,402⟩ ⟨1505,608⟩ s6_1 (WindowCoverSemantic.more ⟨1505,608⟩ ⟨2100,804⟩ s6_2 (WindowCoverSemantic.more ⟨2100,804⟩ ⟨2625,952⟩ s6_3 (WindowCoverSemantic.more ⟨2625,952⟩ ⟨3115,1080⟩ s6_4 (WindowCoverSemantic.last ⟨3115,1080⟩ s6_5)))))⟩
def d3870_g0 : Seed := ⟨g0,3870,4186061,4215254⟩
theorem d3870_g0s : SafePlus d3870_g0 g0loss 3000 3024 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e20 : Band.Earn 3500 1148 605 960000 75700976090002322832 := approveClipFast 3500 1148 605 960000 61 780 2813 75700976090002322832 (by decide +kernel)
theorem e21 : Band.Earn 3500 1148 605 3870 205040346009051240 := approveClipFast 3500 1148 605 3870 62 780 2813 205040346009051240 (by decide +kernel)
theorem e22 : Band.Earn 3500 1040 520 3870 186259092674727096 := approveClipFast 3500 1040 520 3870 87 672 2906 186259092674727096 (by decide +kernel)
def r181 : Suite := ⟨⟨3500,1148,960000,3870,6,599,298,551,605,520,1040,6⟩,594,599,553,8,7,0,10265,140193,1346671,237647,1346671,255820,45144,⟨4296,6,584,70,65,107,11,159,31,106,576,169⟩,⟨24340,6,584,101,327,167,23,356,78,39,959,278⟩,5791,1700,1401,139⟩
theorem ts181 : SoundFracExact r181 3024 17 3 := SoundFracExact.ok _ _ _ _ (by decide +kernel)
theorem t181 : PreparedSemantic r181 3000 3024 17 3 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r181 3000 3024 g0 g1 g0loss 75700976090002322832 205040346009051240 67826829515822309880 186259092674727096 g0ok g1ok g0lossok fp e20 e21 e2 e22 (by decide +kernel) P hm
  exact ts181.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem l7_0_0 : testStripSemantic d0 d3870_g0 (strip d3870_g0 empty ⟨910,402⟩) 3000 3024 17 3 435456 29 203345384533315431 := ⟨r181,48,301,t181,by decide +kernel⟩
theorem s7_0 : Schedule (strip d3870_g0 empty ⟨910,402⟩) 3024 213350188490660604 (testStripSemantic d0 d3870_g0 (strip d3870_g0 empty ⟨910,402⟩) 3000 3024 17 3 435456) := schedule (strip d3870_g0 empty ⟨910,402⟩) 3024 213350188490660604 1597840396255707 [⟨29,100000000,203345384533315431⟩] (testStripSemantic d0 d3870_g0 (strip d3870_g0 empty ⟨910,402⟩) 3000 3024 17 3 435456) (by decide +kernel) ⟨l7_0_0,trivial⟩
theorem l7_1_0 : testStripSemantic d0 d3870_g0 (strip d3870_g0 ⟨910,402⟩ ⟨1505,608⟩) 3000 3024 17 3 435456 29 203345384533315431 := ⟨r181,48,301,t181,by decide +kernel⟩
theorem s7_1 : Schedule (strip d3870_g0 ⟨910,402⟩ ⟨1505,608⟩) 3024 213350188490660604 (testStripSemantic d0 d3870_g0 (strip d3870_g0 ⟨910,402⟩ ⟨1505,608⟩) 3000 3024 17 3 435456) := schedule (strip d3870_g0 ⟨910,402⟩ ⟨1505,608⟩) 3024 213350188490660604 3677328535184310 [⟨29,100000000,203345384533315431⟩] (testStripSemantic d0 d3870_g0 (strip d3870_g0 ⟨910,402⟩ ⟨1505,608⟩) 3000 3024 17 3 435456) (by decide +kernel) ⟨l7_1_0,trivial⟩
def r173 : Suite := ⟨⟨3500,1148,960000,3870,6,599,304,551,605,520,1040,6⟩,594,599,553,8,7,0,10024,136882,1319404,232836,1319404,250726,44245,⟨4385,6,584,70,67,109,11,162,31,109,579,169⟩,⟨24843,6,584,101,338,170,23,362,78,39,965,278⟩,5825,1702,1415,141⟩
theorem ts173 : SoundFracExact r173 3024 17 3 := SoundFracExact.ok _ _ _ _ (by decide +kernel)
theorem t173 : PreparedSemantic r173 3000 3024 17 3 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r173 3000 3024 g0 g1 g0loss 75700976090002322832 205040346009051240 67826829515822309880 186259092674727096 g0ok g1ok g0lossok fp e20 e21 e2 e22 (by decide +kernel) P hm
  exact ts173.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem l7_2_0 : testStripSemantic d0 d3870_g0 (strip d3870_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3000 3024 17 3 435456 30 208084840044399008 := ⟨r173,48,295,t173,by decide +kernel⟩
theorem l7_2_1 : testStripSemantic d0 d3870_g0 (strip d3870_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3000 3024 17 3 435456 29 203345384533315431 := ⟨r181,48,301,t181,by decide +kernel⟩
theorem s7_2 : Schedule (strip d3870_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3024 213350188490660604 (testStripSemantic d0 d3870_g0 (strip d3870_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3000 3024 17 3 435456) := schedule (strip d3870_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3024 213350188490660604 5462808380466450 [⟨30,3226891,208084840044399008⟩,⟨29,100000000,203345384533315431⟩] (testStripSemantic d0 d3870_g0 (strip d3870_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3000 3024 17 3 435456) (by decide +kernel) ⟨l7_2_0,l7_2_1,trivial⟩
theorem l7_3_0 : testStripSemantic d0 d3870_g0 (strip d3870_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3000 3024 17 3 435456 30 208084840044399008 := ⟨r173,48,295,t173,by decide +kernel⟩
theorem l7_3_1 : testStripSemantic d0 d3870_g0 (strip d3870_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3000 3024 17 3 435456 29 203345384533315431 := ⟨r181,48,301,t181,by decide +kernel⟩
theorem s7_3 : Schedule (strip d3870_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3024 213350188490660604 (testStripSemantic d0 d3870_g0 (strip d3870_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3000 3024 17 3 435456) := schedule (strip d3870_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3024 213350188490660604 7444462400867700 [⟨30,3226891,208084840044399008⟩,⟨29,100000000,203345384533315431⟩] (testStripSemantic d0 d3870_g0 (strip d3870_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3000 3024 17 3 435456) (by decide +kernel) ⟨l7_3_0,l7_3_1,trivial⟩
def r166 : Suite := ⟨⟨3500,1148,960000,3870,6,599,309,551,605,520,1040,6⟩,594,599,553,8,7,0,9823,134122,1296682,228826,1296682,246481,43496,⟨4461,6,584,70,68,111,11,160,32,108,577,170⟩,⟨25279,6,584,102,340,173,23,368,78,39,977,280⟩,5806,1712,1428,142⟩
theorem ts166 : SoundFracExact r166 3024 17 3 := SoundFracExact.ok _ _ _ _ (by decide +kernel)
theorem t166 : PreparedSemantic r166 3000 3024 17 3 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r166 3000 3024 g0 g1 g0loss 75700976090002322832 205040346009051240 67826829515822309880 186259092674727096 g0ok g1ok g0lossok fp e20 e21 e2 e22 (by decide +kernel) P hm
  exact ts166.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem l7_4_0 : testStripSemantic d0 d3870_g0 (strip d3870_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3000 3024 17 3 435456 31 212075825882526964 := ⟨r166,48,290,t166,by decide +kernel⟩
theorem l7_4_1 : testStripSemantic d0 d3870_g0 (strip d3870_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3000 3024 17 3 435456 29 203345384533315431 := ⟨r181,48,301,t181,by decide +kernel⟩
theorem s7_4 : Schedule (strip d3870_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3024 213350188490660604 (testStripSemantic d0 d3870_g0 (strip d3870_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3000 3024 17 3 435456) := schedule (strip d3870_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3024 213350188490660604 8526131484247598 [⟨31,6257659,212075825882526964⟩,⟨29,100000000,203345384533315431⟩] (testStripSemantic d0 d3870_g0 (strip d3870_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3000 3024 17 3 435456) (by decide +kernel) ⟨l7_4_0,l7_4_1,trivial⟩
theorem l7_5_0 : testStripSemantic d0 d3870_g0 (strip d3870_g0 ⟨3115,1080⟩ (finish d3870_g0)) 3000 3024 17 3 435456 31 212075825882526964 := ⟨r166,48,290,t166,by decide +kernel⟩
theorem l7_5_1 : testStripSemantic d0 d3870_g0 (strip d3870_g0 ⟨3115,1080⟩ (finish d3870_g0)) 3000 3024 17 3 435456 29 203345384533315431 := ⟨r181,48,301,t181,by decide +kernel⟩
theorem s7_5 : Schedule (strip d3870_g0 ⟨3115,1080⟩ (finish d3870_g0)) 3024 213350188490660604 (testStripSemantic d0 d3870_g0 (strip d3870_g0 ⟨3115,1080⟩ (finish d3870_g0)) 3000 3024 17 3 435456) := schedule (strip d3870_g0 ⟨3115,1080⟩ (finish d3870_g0)) 3024 213350188490660604 9522936789769929 [⟨31,6257659,212075825882526964⟩,⟨29,100000000,203345384533315431⟩] (testStripSemantic d0 d3870_g0 (strip d3870_g0 ⟨3115,1080⟩ (finish d3870_g0)) 3000 3024 17 3 435456) (by decide +kernel) ⟨l7_5_0,l7_5_1,trivial⟩
theorem f7 : windowSemantic d0 3000 3024 17 3 435456 213350188490660604 := ⟨d3870_g0,g0loss,g0ok,g0lossok,d3870_g0s,WindowCoverSemantic.more empty ⟨910,402⟩ s7_0 (WindowCoverSemantic.more ⟨910,402⟩ ⟨1505,608⟩ s7_1 (WindowCoverSemantic.more ⟨1505,608⟩ ⟨2100,804⟩ s7_2 (WindowCoverSemantic.more ⟨2100,804⟩ ⟨2625,952⟩ s7_3 (WindowCoverSemantic.more ⟨2625,952⟩ ⟨3115,1080⟩ s7_4 (WindowCoverSemantic.last ⟨3115,1080⟩ s7_5)))))⟩
def d3762_g0 : Seed := ⟨g0,3762,4116217,4144851⟩
theorem d3762_g0s : SafePlus d3762_g0 g0loss 3000 3024 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def g3 : Grid := ⟨3500,1048,2555,⟨820535625,3289173877500,1120965834100,31738177461375840⟩,7280806346520⟩
theorem g3ok : Ready g3 := Ready.ok _ (by decide +kernel)
def g3loss : ℤ := 31429894738493496
theorem g3lossok : GoodLoss g3 g3loss := checkLossFull_ok _ _ g3ok (by decide +kernel)
theorem e23 : Band.Earn 3500 1148 599 960000 76056063567977839176 := approveClipFast 3500 1148 599 960000 68 773 2819 76056063567977839176 (by decide +kernel)
theorem e24 : Band.Earn 3500 1148 599 3762 197764711648508016 := approveClipFast 3500 1148 599 3762 69 773 2819 197764711648508016 (by decide +kernel)
theorem e25 : Band.Earn 3500 1048 524 960000 68554740321084954744 := approveClipFast 3500 1048 524 960000 87 678 2901 68554740321084954744 (by decide +kernel)
theorem e26 : Band.Earn 3500 1048 524 3762 180462139210003608 := approveClipFast 3500 1048 524 3762 87 678 2901 180462139210003608 (by decide +kernel)
def r46 : Suite := ⟨⟨3500,1148,960000,3762,6,595,296,551,599,524,1048,6⟩,591,595,553,7,6,0,10345,141297,1242904,219336,1066028,188122,33198,⟨4654,6,584,78,63,100,12,162,33,100,627,187⟩,⟨26372,6,584,110,311,168,24,378,79,39,1035,297⟩,5539,1652,1438,161⟩
theorem ts46 : SoundFracExact r46 3024 17 3 := SoundFracExact.ok _ _ _ _ (by decide +kernel)
theorem t46 : PreparedSemantic r46 3000 3024 17 3 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r46 3000 3024 g0 g3 g0loss 76056063567977839176 197764711648508016 68554740321084954744 180462139210003608 g0ok g3ok g0lossok fp e23 e24 e25 e26 (by decide +kernel) P hm
  exact ts46.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem l8_0_0 : testStripSemantic d0 d3762_g0 (strip d3762_g0 empty ⟨910,402⟩) 3000 3024 17 3 399168 28 242482535907331099 := ⟨r46,44,299,t46,by decide +kernel⟩
theorem s8_0 : Schedule (strip d3762_g0 empty ⟨910,402⟩) 3024 253495157611519185 (testStripSemantic d0 d3762_g0 (strip d3762_g0 empty ⟨910,402⟩) 3000 3024 17 3 399168) := schedule (strip d3762_g0 empty ⟨910,402⟩) 3024 253495157611519185 1768899532531226 [⟨28,100000000,242482535907331099⟩] (testStripSemantic d0 d3762_g0 (strip d3762_g0 empty ⟨910,402⟩) 3000 3024 17 3 399168) (by decide +kernel) ⟨l8_0_0,trivial⟩
theorem l8_1_0 : testStripSemantic d0 d3762_g0 (strip d3762_g0 ⟨910,402⟩ ⟨1505,608⟩) 3000 3024 17 3 399168 28 242482535907331099 := ⟨r46,44,299,t46,by decide +kernel⟩
theorem s8_1 : Schedule (strip d3762_g0 ⟨910,402⟩ ⟨1505,608⟩) 3024 253495157611519185 (testStripSemantic d0 d3762_g0 (strip d3762_g0 ⟨910,402⟩ ⟨1505,608⟩) 3000 3024 17 3 399168) := schedule (strip d3762_g0 ⟨910,402⟩ ⟨1505,608⟩) 3024 253495157611519185 4071010309974840 [⟨28,100000000,242482535907331099⟩] (testStripSemantic d0 d3762_g0 (strip d3762_g0 ⟨910,402⟩ ⟨1505,608⟩) 3000 3024 17 3 399168) (by decide +kernel) ⟨l8_1_0,trivial⟩
def r42 : Suite := ⟨⟨3500,1148,960000,3762,6,595,302,551,599,524,1048,6⟩,591,595,553,7,6,0,10104,137986,1217653,214880,1044660,184351,32532,⟨4751,6,584,78,64,118,11,165,33,112,630,187⟩,⟨26919,6,584,110,320,171,24,381,80,40,1038,298⟩,5571,1654,1453,162⟩
theorem ts42 : SoundFracExact r42 3024 17 3 := SoundFracExact.ok _ _ _ _ (by decide +kernel)
theorem t42 : PreparedSemantic r42 3000 3024 17 3 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r42 3000 3024 g0 g3 g0loss 76056063567977839176 197764711648508016 68554740321084954744 180462139210003608 g0ok g3ok g0lossok fp e23 e24 e25 e26 (by decide +kernel) P hm
  exact ts42.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem l8_2_0 : testStripSemantic d0 d3762_g0 (strip d3762_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3000 3024 17 3 399168 29 248074359654313451 := ⟨r42,44,293,t42,by decide +kernel⟩
theorem l8_2_1 : testStripSemantic d0 d3762_g0 (strip d3762_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3000 3024 17 3 399168 28 242482535907331099 := ⟨r46,44,299,t46,by decide +kernel⟩
theorem s8_2 : Schedule (strip d3762_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3024 253495157611519185 (testStripSemantic d0 d3762_g0 (strip d3762_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3000 3024 17 3 399168) := schedule (strip d3762_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3024 253495157611519185 6027500906017630 [⟨29,3334529,248074359654313451⟩,⟨28,100000000,242482535907331099⟩] (testStripSemantic d0 d3762_g0 (strip d3762_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3000 3024 17 3 399168) (by decide +kernel) ⟨l8_2_0,l8_2_1,trivial⟩
theorem l8_3_0 : testStripSemantic d0 d3762_g0 (strip d3762_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3000 3024 17 3 399168 29 248074359654313451 := ⟨r42,44,293,t42,by decide +kernel⟩
theorem l8_3_1 : testStripSemantic d0 d3762_g0 (strip d3762_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3000 3024 17 3 399168 28 242482535907331099 := ⟨r46,44,299,t46,by decide +kernel⟩
theorem s8_3 : Schedule (strip d3762_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3024 253495157611519185 (testStripSemantic d0 d3762_g0 (strip d3762_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3000 3024 17 3 399168) := schedule (strip d3762_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3024 253495157611519185 8213999236453691 [⟨29,3334529,248074359654313451⟩,⟨28,100000000,242482535907331099⟩] (testStripSemantic d0 d3762_g0 (strip d3762_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3000 3024 17 3 399168) (by decide +kernel) ⟨l8_3_0,l8_3_1,trivial⟩
theorem l8_4_0 : testStripSemantic d0 d3762_g0 (strip d3762_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3000 3024 17 3 399168 29 248074359654313451 := ⟨r42,44,293,t42,by decide +kernel⟩
theorem l8_4_1 : testStripSemantic d0 d3762_g0 (strip d3762_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3000 3024 17 3 399168 28 242482535907331099 := ⟨r46,44,299,t46,by decide +kernel⟩
theorem s8_4 : Schedule (strip d3762_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3024 253495157611519185 (testStripSemantic d0 d3762_g0 (strip d3762_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3000 3024 17 3 399168) := schedule (strip d3762_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3024 253495157611519185 10347565795400937 [⟨29,3334529,248074359654313451⟩,⟨28,100000000,242482535907331099⟩] (testStripSemantic d0 d3762_g0 (strip d3762_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3000 3024 17 3 399168) (by decide +kernel) ⟨l8_4_0,l8_4_1,trivial⟩
def r38 : Suite := ⟨⟨3500,1148,960000,3762,6,595,307,551,599,524,1048,6⟩,591,595,553,7,6,0,9903,135226,1196611,211166,1026854,181209,31978,⟨4834,6,584,78,66,120,11,172,32,117,637,186⟩,⟨27393,6,584,111,323,174,24,387,80,40,1050,300⟩,5641,1648,1465,164⟩
theorem ts38 : SoundFracExact r38 3024 17 3 := SoundFracExact.ok _ _ _ _ (by decide +kernel)
theorem t38 : PreparedSemantic r38 3000 3024 17 3 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r38 3000 3024 g0 g3 g0loss 76056063567977839176 197764711648508016 68554740321084954744 180462139210003608 g0ok g3ok g0lossok fp e23 e24 e25 e26 (by decide +kernel) P hm
  exact ts38.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem l8_5_0 : testStripSemantic d0 d3762_g0 (strip d3762_g0 ⟨3115,1080⟩ (finish d3762_g0)) 3000 3024 17 3 399168 30 253034348720194298 := ⟨r38,44,288,t38,by decide +kernel⟩
theorem l8_5_1 : testStripSemantic d0 d3762_g0 (strip d3762_g0 ⟨3115,1080⟩ (finish d3762_g0)) 3000 3024 17 3 399168 28 242482535907331099 := ⟨r46,44,299,t46,by decide +kernel⟩
theorem s8_5 : Schedule (strip d3762_g0 ⟨3115,1080⟩ (finish d3762_g0)) 3024 253495157611519185 (testStripSemantic d0 d3762_g0 (strip d3762_g0 ⟨3115,1080⟩ (finish d3762_g0)) 3000 3024 17 3 399168) := schedule (strip d3762_g0 ⟨3115,1080⟩ (finish d3762_g0)) 3024 253495157611519185 10474559186572489 [⟨30,6460021,253034348720194298⟩,⟨28,100000000,242482535907331099⟩] (testStripSemantic d0 d3762_g0 (strip d3762_g0 ⟨3115,1080⟩ (finish d3762_g0)) 3000 3024 17 3 399168) (by decide +kernel) ⟨l8_5_0,l8_5_1,trivial⟩
theorem f8 : windowSemantic d0 3000 3024 17 3 399168 253495157611519185 := ⟨d3762_g0,g0loss,g0ok,g0lossok,d3762_g0s,WindowCoverSemantic.more empty ⟨910,402⟩ s8_0 (WindowCoverSemantic.more ⟨910,402⟩ ⟨1505,608⟩ s8_1 (WindowCoverSemantic.more ⟨1505,608⟩ ⟨2100,804⟩ s8_2 (WindowCoverSemantic.more ⟨2100,804⟩ ⟨2625,952⟩ s8_3 (WindowCoverSemantic.more ⟨2625,952⟩ ⟨3115,1080⟩ s8_4 (WindowCoverSemantic.last ⟨3115,1080⟩ s8_5)))))⟩
def d3690_g0 : Seed := ⟨g0,3690,4067383,4095627⟩
theorem d3690_g0s : SafePlus d3690_g0 g0loss 3000 3024 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e27 : Band.Earn 3500 1148 596 960000 76234071512597058864 := approveClipFast 3500 1148 596 960000 71 770 2822 76234071512597058864 (by decide +kernel)
theorem e28 : Band.Earn 3500 1148 596 3690 192667119519143952 := approveClipFast 3500 1148 596 3690 72 770 2822 192667119519143952 (by decide +kernel)
theorem e29 : Band.Earn 3500 1056 528 3690 177099380505205992 := approveClipFast 3500 1056 528 3690 88 683 2897 177099380505205992 (by decide +kernel)
def r2 : Suite := ⟨⟨3500,1148,960000,3690,6,592,295,550,596,528,1056,6⟩,588,592,552,7,6,0,10327,141041,1167321,205997,1006040,177536,31329,⟨4956,6,584,78,67,123,11,176,32,120,641,186⟩,⟨28080,6,584,111,335,178,24,396,80,40,1059,300⟩,5706,1656,1469,164⟩
theorem ts2 : SoundFracExact r2 3024 17 3 := SoundFracExact.ok _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 3000 3024 17 3 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 3000 3024 g0 g2 g0loss 76234071512597058864 192667119519143952 69281709239408064120 177099380505205992 g0ok g2ok g0lossok fp e27 e28 e6 e29 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem l9_0_0 : testStripSemantic d0 d3690_g0 (strip d3690_g0 empty ⟨910,402⟩) 3000 3024 17 3 381024 27 254829476754987925 := ⟨r2,42,299,t2,by decide +kernel⟩
theorem s9_0 : Schedule (strip d3690_g0 empty ⟨910,402⟩) 3024 266957473234639113 (testStripSemantic d0 d3690_g0 (strip d3690_g0 empty ⟨910,402⟩) 3000 3024 17 3 381024) := schedule (strip d3690_g0 empty ⟨910,402⟩) 3024 266957473234639113 1965273810992350 [⟨27,100000000,254829476754987925⟩] (testStripSemantic d0 d3690_g0 (strip d3690_g0 empty ⟨910,402⟩) 3000 3024 17 3 381024) (by decide +kernel) ⟨l9_0_0,trivial⟩
theorem l9_1_0 : testStripSemantic d0 d3690_g0 (strip d3690_g0 ⟨910,402⟩ ⟨1505,608⟩) 3000 3024 17 3 381024 27 254829476754987925 := ⟨r2,42,299,t2,by decide +kernel⟩
theorem s9_1 : Schedule (strip d3690_g0 ⟨910,402⟩ ⟨1505,608⟩) 3024 266957473234639113 (testStripSemantic d0 d3690_g0 (strip d3690_g0 ⟨910,402⟩ ⟨1505,608⟩) 3000 3024 17 3 381024) := schedule (strip d3690_g0 ⟨910,402⟩ ⟨1505,608⟩) 3024 266957473234639113 4522953282160002 [⟨27,100000000,254829476754987925⟩] (testStripSemantic d0 d3690_g0 (strip d3690_g0 ⟨910,402⟩ ⟨1505,608⟩) 3000 3024 17 3 381024) (by decide +kernel) ⟨l9_1_0,trivial⟩
def r1 : Suite := ⟨⟨3500,1148,960000,3690,6,592,298,550,596,528,1056,6⟩,588,592,552,7,6,0,10206,139389,1155382,203891,995890,175745,31013,⟨5007,6,584,79,67,124,11,173,33,118,644,189⟩,⟨28370,6,584,112,334,179,24,396,81,40,1065,303⟩,5749,1688,1477,165⟩
theorem ts1 : SoundFracExact r1 3024 17 3 := SoundFracExact.ok _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 3000 3024 17 3 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 3000 3024 g0 g2 g0loss 76234071512597058864 192667119519143952 69281709239408064120 177099380505205992 g0ok g2ok g0lossok fp e27 e28 e6 e29 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem l9_2_0 : testStripSemantic d0 d3690_g0 (strip d3690_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3000 3024 17 3 381024 28 260396064744727721 := ⟨r1,42,294,t1,by decide +kernel⟩
theorem l9_2_1 : testStripSemantic d0 d3690_g0 (strip d3690_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3000 3024 17 3 381024 27 254829476754987925 := ⟨r2,42,299,t2,by decide +kernel⟩
theorem s9_2 : Schedule (strip d3690_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3024 266957473234639113 (testStripSemantic d0 d3690_g0 (strip d3690_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3000 3024 17 3 381024) := schedule (strip d3690_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3024 266957473234639113 6672783814936078 [⟨28,3449598,260396064744727721⟩,⟨27,100000000,254829476754987925⟩] (testStripSemantic d0 d3690_g0 (strip d3690_g0 ⟨1505,608⟩ ⟨2100,804⟩) 3000 3024 17 3 381024) (by decide +kernel) ⟨l9_2_0,l9_2_1,trivial⟩
theorem l9_3_0 : testStripSemantic d0 d3690_g0 (strip d3690_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3000 3024 17 3 381024 28 260396064744727721 := ⟨r1,42,294,t1,by decide +kernel⟩
theorem l9_3_1 : testStripSemantic d0 d3690_g0 (strip d3690_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3000 3024 17 3 381024 27 254829476754987925 := ⟨r2,42,299,t2,by decide +kernel⟩
theorem s9_3 : Schedule (strip d3690_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3024 266957473234639113 (testStripSemantic d0 d3690_g0 (strip d3690_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3000 3024 17 3 381024) := schedule (strip d3690_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3024 266957473234639113 9093360916160960 [⟨28,3449598,260396064744727721⟩,⟨27,100000000,254829476754987925⟩] (testStripSemantic d0 d3690_g0 (strip d3690_g0 ⟨2100,804⟩ ⟨2625,952⟩) 3000 3024 17 3 381024) (by decide +kernel) ⟨l9_3_0,l9_3_1,trivial⟩
theorem l9_4_0 : testStripSemantic d0 d3690_g0 (strip d3690_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3000 3024 17 3 381024 28 260396064744727721 := ⟨r1,42,294,t1,by decide +kernel⟩
theorem l9_4_1 : testStripSemantic d0 d3690_g0 (strip d3690_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3000 3024 17 3 381024 27 254829476754987925 := ⟨r2,42,299,t2,by decide +kernel⟩
theorem s9_4 : Schedule (strip d3690_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3024 266957473234639113 (testStripSemantic d0 d3690_g0 (strip d3690_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3000 3024 17 3 381024) := schedule (strip d3690_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3024 266957473234639113 11455339557826286 [⟨28,3449598,260396064744727721⟩,⟨27,100000000,254829476754987925⟩] (testStripSemantic d0 d3690_g0 (strip d3690_g0 ⟨2625,952⟩ ⟨3115,1080⟩) 3000 3024 17 3 381024) (by decide +kernel) ⟨l9_4_0,l9_4_1,trivial⟩
def r0 : Suite := ⟨⟨3500,1148,960000,3690,6,592,304,550,596,528,1056,6⟩,588,592,552,7,6,0,9965,136083,1131505,199677,975588,172162,30381,⟨5113,6,584,79,69,110,12,172,34,110,643,190⟩,⟨28969,6,584,112,345,183,24,403,81,40,1072,303⟩,5744,1698,1492,166⟩
theorem ts0 : SoundFracExact r0 3024 17 3 := SoundFracExact.ok _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 3000 3024 17 3 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 3000 3024 g0 g2 g0loss 76234071512597058864 192667119519143952 69281709239408064120 177099380505205992 g0ok g2ok g0lossok fp e27 e28 e6 e29 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem l9_5_0 : testStripSemantic d0 d3690_g0 (strip d3690_g0 ⟨3115,1080⟩ (finish d3690_g0)) 3000 3024 17 3 381024 29 266472167389781937 := ⟨r0,42,288,t0,by decide +kernel⟩
theorem l9_5_1 : testStripSemantic d0 d3690_g0 (strip d3690_g0 ⟨3115,1080⟩ (finish d3690_g0)) 3000 3024 17 3 381024 27 254829476754987925 := ⟨r2,42,299,t2,by decide +kernel⟩
theorem s9_5 : Schedule (strip d3690_g0 ⟨3115,1080⟩ (finish d3690_g0)) 3024 266957473234639113 (testStripSemantic d0 d3690_g0 (strip d3690_g0 ⟨3115,1080⟩ (finish d3690_g0)) 3000 3024 17 3 381024) := schedule (strip d3690_g0 ⟨3115,1080⟩ (finish d3690_g0)) 3024 266957473234639113 11557318249154853 [⟨29,6675925,266472167389781937⟩,⟨27,100000000,254829476754987925⟩] (testStripSemantic d0 d3690_g0 (strip d3690_g0 ⟨3115,1080⟩ (finish d3690_g0)) 3000 3024 17 3 381024) (by decide +kernel) ⟨l9_5_0,l9_5_1,trivial⟩
theorem f9 : windowSemantic d0 3000 3024 17 3 381024 266957473234639113 := ⟨d3690_g0,g0loss,g0ok,g0lossok,d3690_g0s,WindowCoverSemantic.more empty ⟨910,402⟩ s9_0 (WindowCoverSemantic.more ⟨910,402⟩ ⟨1505,608⟩ s9_1 (WindowCoverSemantic.more ⟨1505,608⟩ ⟨2100,804⟩ s9_2 (WindowCoverSemantic.more ⟨2100,804⟩ ⟨2625,952⟩ s9_3 (WindowCoverSemantic.more ⟨2625,952⟩ ⟨3115,1080⟩ s9_4 (WindowCoverSemantic.last ⟨3115,1080⟩ s9_5)))))⟩
def stops : List Stop := [⟨716688,165319968634895548,102594404572781635⟩,⟨671328,154116009319020021,113798363888657162⟩,⟨616896,143678287408948464,124236085798728719⟩,⟨580608,127806287081288781,140108086126388402⟩,⟨544320,118192238005822519,149722135201854664⟩,⟨508032,98191622130396287,169722751077280896⟩,⟨471744,71720386174763265,196193987032913918⟩,⟨435456,54564184717016579,213350188490660604⟩,⟨399168,14419215596157998,253495157611519185⟩,⟨381024,956899973038070,266957473234639113⟩]
theorem gate : doorsSemantic d0 3000 3024 17 3 stops := ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,trivial⟩
def ticket : Ticket := ⟨312047592673233500161,271851037957033920,1001276,[⟨381024,381024,14243,[14243]⟩,⟨399168,399168,35596,[35596]⟩,⟨428782,381024,63271,[28487,63271]⟩,⟨435456,387698,83788,[28487,83788]⟩,⟨446926,399168,111260,[71192,111260]⟩,⟨471744,423986,121931,[71192,121931]⟩,⟨476540,381024,163339,[42730,106789,163339]⟩,⟨483214,387698,164114,[42730,153333,164114]⟩,⟨494684,399168,182897,[106789,166891,182897]⟩,⟨508032,412516,203183,[106789,166891,203183]⟩,⟨524298,381024,259492,[56974,142385,239050,259492]⟩,⟨542442,399168,270911,[142385,222521,243863,270911]⟩,⟨544320,401046,288254,[142385,222521,243863,288254]⟩,⟨572056,381024,358689,[71218,177982,304829,338639,358689]⟩,⟨580608,389576,366372,[71218,278152,304829,338639,366372]⟩,⟨590200,399168,369872,[177982,278152,304829,338639,369872]⟩,⟨616896,425864,384647,[177982,304829,338639,360318,384647]⟩,⟨619814,381024,461577,[85461,213578,365795,406367,432382,461577]⟩,⟨667572,381024,538506,[99705,249175,426760,474095,504445,538506,538506]⟩,⟨671328,384780,551291,[99705,249175,426760,474095,504445,538506,551291]⟩,⟨715330,381024,630047,[113949,284771,487726,541823,576509,615436,615436,630047]⟩,⟨716688,382382,645013,[113949,284771,487726,541823,576509,615436,615436,645013]⟩,⟨763088,381024,725640,[128192,320368,548692,609551,648573,692366,692366,708803,725640]⟩,⟨810846,381024,806267,[142436,355964,609658,677279,720636,769295,769295,787558,806267,806267]⟩,⟨858604,381024,886893,[156680,391560,670624,745006,792700,846225,846225,866314,886893,886893,886893]⟩,⟨906362,381024,967520,[170923,427157,731590,812734,864764,923154,923154,945070,967520,967520,967520,967520]⟩,⟨954120,381024,1048147,[185167,462753,792555,880462,936827,1000084,1000084,1023826,1048147,1048147,1048147,1048147,1048147]⟩]⟩
theorem tab : ticket.ok d0 3024 stops = true := by decide +kernel
theorem fit : fitAllPlus d0 g0loss 3000 3024 271049453323771183 stops = true := by decide +kernel
theorem fees : ticket.ready d0 3024 = true := by decide +kernel
theorem cert : Works 3000 3024 271049453323771183 := collectRankSemantic d0 g0loss 3000 3024 17 3 271049453323771183 stops ticket g0ok g0lossok fp gate fees tab fit
#print axioms cert
end Koala7054.Scan3000to3024
