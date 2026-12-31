import ProximityPrize.SubmissionLower.P17DualFlightGroup
import ProximityPrize.SubmissionLower.P17Slateord9_17Group
import ProximityPrize.SubmissionLower.P17Vale6x11Group
import ProximityPrize.SubmissionLower.P16GladeYield

section PartP16DualTest
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 42000000
set_option maxRecDepth 36000
namespace Pine71.Bevel
theorem approve14p0 : DuoTicket.works ⟨132140,135654,206139,356435,32798,331482,5265,411312975371759562041,325207102112173514611,343602943450915261858⟩ 14 6 356500 140508 30305 60608 2 4225064 4915 198089105174431494563796 2303680 = true := by decide +kernel
theorem approve14p1 : DuoTicket.works ⟨135654,139169,211621,356486,32085,331443,5262,411547174880613687947,327172513388590645051,343434037675095315005⟩ 14 6 356500 140508 30305 60608 2 4225064 4915 198089105174431494563796 2303680 = true := by decide +kernel
theorem approve14p2 : DuoTicket.works ⟨139169,142683,217104,356482,31372,331377,5257,411693641245924117625,329062036264033443868,343259299937374645460⟩ 14 6 356500 140508 30305 60608 2 4225064 4915 198089105174431494563796 2303680 = true := by decide +kernel
theorem approve14p3 : DuoTicket.works ⟨142683,146198,222586,356476,30659,331337,5254,411777710731368103190,330897317606880692903,343102314063860341418⟩ 14 6 356500 140508 30305 60608 2 4225064 4915 198089105174431494563796 2303680 = true := by decide +kernel
theorem approve14p4 : DuoTicket.works ⟨146198,149713,228069,356482,29946,331337,5254,411794525674462636811,332685330454110166856,342968403219969810479⟩ 14 6 356500 140508 30305 60608 2 4225064 4915 198089105174431494563796 2303680 = true := by decide +kernel
theorem approve15p0 : DuoTicket.works ⟨132140,135654,206139,356066,31372,332198,5161,417568053662976684111,333669693519302910685,351593917075235717405⟩ 15 6 356500 140798 30660 61318 2 4066596 4760 206219444083586457856994 2375800 = true := by decide +kernel
theorem approve15p1 : DuoTicket.works ⟨135654,139169,211621,356196,30659,332266,5166,417766303572194190516,335646000503007442868,351473042403506870875⟩ 15 6 356500 140798 30660 61318 2 4066596 4760 206219444083586457856994 2375800 = true := by decide +kernel
theorem approve15p2 : DuoTicket.works ⟨139169,142683,217104,356284,29946,332320,5170,417879610678419468376,337550798013340014880,351352409808518155862⟩ 15 6 356500 140798 30660 61318 2 4066596 4760 206219444083586457856994 2375800 = true := by decide +kernel
theorem approve15p3 : DuoTicket.works ⟨142683,146198,222586,356345,29233,332375,5174,417916438845849211845,339392751163955890471,351242116540696674204⟩ 15 6 356500 140798 30660 61318 2 4066596 4760 206219444083586457856994 2375800 = true := by decide +kernel
theorem approve15p4 : DuoTicket.works ⟨146198,149713,228069,356376,28520,332429,5178,417868279265999349798,341163700327952668621,351134207100237903702⟩ 15 6 356500 140798 30660 61318 2 4066596 4760 206219444083586457856994 2375800 = true := by decide +kernel
theorem approve16p0 : DuoTicket.works ⟨132140,136533,206139,352672,25668,333017,5140,414151266126038516542,344606549885491923649,359464230523049189652⟩ 16 6 356500 141700 30861 61720 2 3915343 4240 215716609325743064824587 2413920 = true := by decide +kernel
theorem approve16p1 : DuoTicket.works ⟨136533,140926,212992,355553,28520,333011,5140,422410995409110858195,344681325514703529206,359255638619904903407⟩ 16 6 356500 141700 30861 61720 2 3915343 4240 215716609325743064824587 2413920 = true := by decide +kernel
theorem approve16p2 : DuoTicket.works ⟨140926,145319,219845,356480,29946,332073,5072,427645016668955275624,345499224343895113068,358754095214705506669⟩ 16 6 356500 141700 30861 61720 2 3915343 4240 215716609325743064824587 2413920 = true := by decide +kernel
theorem approve16p3 : DuoTicket.works ⟨145319,149713,226698,356246,29233,331700,5045,427984275144169062415,347575355908412888726,358447908975546270900⟩ 16 6 356500 141700 30861 61720 2 3915343 4240 215716609325743064824587 2413920 = true := by decide +kernel
theorem approve17p0 : DuoTicket.works ⟨132140,136533,206139,352208,17825,338558,5150,428851166280543406473,377907375342984761914,388791114858129002837⟩ 17 6 356500 143832 31842 63682 2 4067986 4027 232479786911565799258201 2486040 = true := by decide +kernel
theorem approve17p1 : DuoTicket.works ⟨136533,140926,212992,356473,22103,339003,5149,441578936988360542268,377907375342984761914,389845793151492720746⟩ 17 6 356500 143832 31842 63682 2 4067986 4027 232479786911565799258201 2486040 = true := by decide +kernel
theorem approve17p2 : DuoTicket.works ⟨140926,145319,219845,356473,22103,338459,5149,441578936988360542268,377907375342984761914,388181283523365583666⟩ 17 6 356500 143832 31842 63682 2 4067986 4027 232479786911565799258201 2486040 = true := by decide +kernel
theorem approve17p3 : DuoTicket.works ⟨145319,149713,226698,356473,22103,337914,5149,441578936988360542268,377907375342984761914,386516773895238446585⟩ 17 6 356500 143832 31842 63682 2 4067986 4027 232479786911565799258201 2486040 = true := by decide +kernel
theorem approve13p0 : DuoTicket.works ⟨132140,135068,206139,344982,31050,321461,5295,367961679899032181819,292382137806409208126,308529111435015430835⟩ 13 6 345000 137583 30419 60836 2 4134799 4105 178044927070678868572116 2237560 = true := by decide +kernel
theorem approve13p1 : DuoTicket.works ⟨135068,137997,210707,344984,30360,321487,5297,367909885146402469439,293915004762011893514,308434027369173980222⟩ 13 6 345000 137583 30419 60836 2 4134799 4105 178044927070678868572116 2237560 = true := by decide +kernel
theorem approve13p2 : DuoTicket.works ⟨137997,140926,215276,344983,30360,320987,5258,369019108175428770755,294804147601308026875,308072834934178094579⟩ 13 6 345000 137583 30419 60836 2 4134799 4105 178044927070678868572116 2237560 = true := by decide +kernel
theorem approve13p3 : DuoTicket.works ⟨140926,143855,219845,344976,29670,321038,5262,368886844632052703876,296276773882089131555,307992980938717202957⟩ 13 6 345000 137583 30419 60836 2 4134799 4105 178044927070678868572116 2237560 = true := by decide +kernel
theorem approve13p4 : DuoTicket.works ⟨143855,146784,224414,344985,28980,321128,5269,368710531022585278376,297720843282464729512,307938284530155877555⟩ 13 6 345000 137583 30419 60836 2 4134799 4105 178044927070678868572116 2237560 = true := by decide +kernel
theorem approve13p5 : DuoTicket.works ⟨146784,149713,228984,344987,28980,320654,5232,369771656709980103905,298594742887069677955,307598292319319547220⟩ 13 6 345000 137583 30419 60836 2 4134799 4105 178044927070678868572116 2237560 = true := by decide +kernel
end Pine71.Bevel
end PartP16DualTest

section PartP16DualPlan
set_option autoImplicit false
set_option maxHeartbeats 560000000
set_option maxRecDepth 96000
set_option Elab.async false
set_option linter.all false

namespace Pine71.Bevel
open Swell
def DuoPlan (b j : ℕ) :=
  ∀ n : ℕ, 132140 ≤ n → n ≤ 149713 → ∃ a w z p l d c, ∃ x : DuoTicket,
    Affine.Firm 1 b 6 2 6 a w z p l d c ∧
    x.works b 6 a w z p 2 l d c j = true ∧ x.low≤n ∧ n≤x.high
end Pine71.Bevel
namespace Pine71.Swell.Affine
theorem curveDouble14e0 : pageMix ((10,2,true),true) 14 6 356500 140508 4225064 4915 2632 21526532 [⟨3409,21635255⟩,⟨4446,21984331⟩,⟨5482,22451367⟩,⟨6865,23177593⟩,⟨7901,23772438⟩,⟨9284,24615869⟩,⟨10667,25504561⟩,⟨12511,26747684⟩,⟨13333,26783611⟩,⟨14429,26982816⟩,⟨15525,27320861⟩,⟨16988,27941824⟩,⟨18084,28508369⟩,⟨19547,29371921⟩,⟨21009,30333813⟩,⟨22959,31737727⟩,⟨25014,33333830⟩,⟨26189,34289454⟩,⟨27756,35604071⟩,⟨30498,37994820⟩,⟨32064,39402250⟩,⟨34154,41319204⟩,⟨36895,43888392⟩,⟨40551,47391998⟩,⟨44206,50962211⟩,⟨46295,53026870⟩,⟨49081,55802915⟩,⟨53193,59939221⟩,⟨58676,65511582⟩,⟨64159,71133629⟩,⟨67292,74363683⟩,⟨71471,78688477⟩,⟨76954,84386354⟩,⟨84265,92017092⟩,⟨91576,99677427⟩,⟨95754,104065731⟩,⟨101325,109927187⟩,⟨106922,115825883⟩,⟨111720,120950582⟩,⟨140508,151720404⟩]=true := by decide +kernel
theorem grantDouble14e0 : Voucher ((10,2,true),true) 14 6 2 6 356500 140508 30305 60608 4225064 4915 198089105174431494563796 := by
  apply voucher (v:=6) curveDouble14e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem curveDouble14e1 : pageMix ((10,2,false),true) 14 6 356500 140508 4225064 4915 2596 21232887 [⟨3362,21340014⟩,⟨4385,21684338⟩,⟨5408,22145562⟩,⟨6772,22861907⟩,⟨7794,23448774⟩,⟨9158,24280690⟩,⟨10521,25156578⟩,⟨12340,26382888⟩,⟨13163,26419973⟩,⟨14261,26622399⟩,⟨15359,26965275⟩,⟨16823,27593296⟩,⟨17921,28166179⟩,⟨19385,29037476⟩,⟨20849,30007683⟩,⟨22802,31422687⟩,⟨24860,33029883⟩,⟨26036,33991001⟩,⟨27606,35314025⟩,⟨30351,37716760⟩,⟨31920,39131752⟩,⟨34012,41056529⟩,⟨36757,43636546⟩,⟨40417,47152252⟩,⟨44077,50734499⟩,⟨46169,52805791⟩,⟨48959,55590308⟩,⟨53076,59737525⟩,⟨58567,65324741⟩,⟨64057,70959669⟩,⟨67194,74196731⟩,⟨71378,78530189⟩,⟨76868,84239394⟩,⟨84189,91885219⟩,⟨91510,99559995⟩,⟨95693,103955561⟩,⟨101272,109827875⟩,⟨106877,115737214⟩,⟨111681,120867322⟩,⟨140508,151679077⟩]=true := by decide +kernel
theorem grantDouble14e1 : Voucher ((10,2,false),true) 14 6 2 6 356500 140508 30305 60608 4225064 4915 198089105174431494563796 := by
  apply voucher (v:=6) curveDouble14e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem curveDouble14e2 : pageMix ((10,2,false),false) 14 6 356500 140508 4225064 4915 4640 37945949 [⟨5226,37986056⟩,⟨6009,38137006⟩,⟨6792,38364938⟩,⟨7836,38750675⟩,⟨9662,39572270⟩,⟨10706,40099478⟩,⟨12098,40849210⟩,⟨13924,41895980⟩,⟨16360,43379416⟩,⟨18796,44942651⟩,⟨20188,45866596⟩,⟨22044,47129633⟩,⟨22740,47136300⟩,⟨23670,47213685⟩,⟨24599,47360795⟩,⟨25838,47652579⟩,⟨26767,47934742⟩,⟨28006,48385311⟩,⟨29245,48910848⟩,⟨30898,49713073⟩,⟨31827,50208539⟩,⟨33066,50913493⟩,⟨34305,51663874⟩,⟨35958,52727539⟩,⟨37197,53566443⟩,⟨38849,54733932⟩,⟨40501,55951030⟩,⟨42705,57641992⟩,⟨44873,59370092⟩,⟨47764,61759052⟩,⟨50655,64229310⟩,⟨52307,65672137⟩,⟨54511,67628022⟩,⟨57402,70240829⟩,⟨59054,71755156⟩,⟨61258,73796904⟩,⟨62910,75341924⟩,⟨65113,77419934⟩,⟨67316,79516303⟩,⟨70254,82337642⟩]=true := by decide +kernel
theorem grantDouble14e2 : Voucher ((10,2,false),false) 14 6 2 6 356500 140508 30305 60608 4225064 4915 198089105174431494563796 := by
  apply voucher (v:=5) curveDouble14e2
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
namespace Pine71.Spire.Third.Cliff
open Pine71.Swell
theorem costDouble14q6 : Affine.Firm 1 14 6 2 6 356500 140508 30305 60608 4225064 4915 198089105174431494563796 := by
  intro σ hs
  rw [Affine.Stage,if_neg (by decide : ¬(1:ℕ)=0),if_pos rfl] at hs
  obtain ⟨fast,x,rfl⟩ := hs
  cases fast <;> cases x
  · exact Affine.grantDouble14e2
  · exact Affine.grantDouble14e2
  · exact Affine.grantDouble14e1
  · exact Affine.grantDouble14e0
end Pine71.Spire.Third.Cliff

namespace Pine71.Bevel
open Spire.Third.Cliff
theorem lane14 : DuoPlan 14 2303680 := by
  intro n hl hr
  by_cases h0 : n≤135654
  · refine ⟨_,_,_,_,_,_,_,_,costDouble14q6,approve14p0,?_,?_⟩ <;> dsimp only <;> omega
  by_cases h1 : n≤139169
  · refine ⟨_,_,_,_,_,_,_,_,costDouble14q6,approve14p1,?_,?_⟩ <;> dsimp only <;> omega
  by_cases h2 : n≤142683
  · refine ⟨_,_,_,_,_,_,_,_,costDouble14q6,approve14p2,?_,?_⟩ <;> dsimp only <;> omega
  by_cases h3 : n≤146198
  · refine ⟨_,_,_,_,_,_,_,_,costDouble14q6,approve14p3,?_,?_⟩ <;> dsimp only <;> omega
  refine ⟨_,_,_,_,_,_,_,_,costDouble14q6,approve14p4,?_,?_⟩ <;> dsimp only <;> omega
end Pine71.Bevel
namespace Pine71.Swell.Affine
theorem curveDouble15e0 : pageMix ((10,2,true),true) 15 6 356500 140798 4066596 4760 2739 22408258 [⟨3548,22521254⟩,⟨4627,22884291⟩,⟨5706,23370588⟩,⟨7146,24126646⟩,⟨8225,24746127⟩,⟨9664,25623641⟩,⟨11103,26548233⟩,⟨13023,27842484⟩,⟨14254,27930074⟩,⟨14957,28071870⟩,⟨15896,28346353⟩,⟨17538,29016333⟩,⟨18476,29486825⟩,⟨19728,30194835⟩,⟨21369,31236367⟩,⟨23559,32783355⟩,⟨25748,34466681⟩,⟨26999,35477247⟩,⟨28668,36870550⟩,⟨30309,38283062⟩,⟨32499,40222640⟩,⟨34688,42212669⟩,⟨37608,44931462⟩,⟨39797,47008831⟩,⟨42717,49822279⟩,⟨45636,52674555⟩,⟨49530,56529190⟩,⟨53635,60641520⟩,⟨59109,66185347⟩,⟨64582,71780670⟩,⟨67710,74997225⟩,⟨71881,79303634⟩,⟨77354,84979361⟩,⟨84653,92584069⟩,⟨91951,100219267⟩,⟨96121,104593319⟩,⟨101683,110438202⟩,⟨104077,112965582⟩,⟨107270,116377997⟩,⟨140798,152212530⟩]=true := by decide +kernel
theorem grantDouble15e0 : Voucher ((10,2,true),true) 15 6 2 6 356500 140798 30660 61318 4066596 4760 206219444083586457856994 := by
  apply voucher (v:=6) curveDouble15e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem curveDouble15e1 : pageMix ((10,2,false),true) 15 6 356500 140798 4066596 4760 2700 22085020 [⟨3497,22196445⟩,⟨4561,22554538⟩,⟨5624,23033712⟩,⟨7043,23778819⟩,⟨8106,24389155⟩,⟨9525,25254532⟩,⟨10943,26165696⟩,⟨12835,27441142⟩,⟨14068,27530846⟩,⟨14772,27674974⟩,⟨15712,27953402⟩,⟨17356,28631861⟩,⟨18295,29107583⟩,⟨19549,29823173⟩,⟨21193,30875036⟩,⟨23386,32434925⟩,⟨25579,34131355⟩,⟨26832,35148904⟩,⟨28503,36550609⟩,⟨30147,37971876⟩,⟨32340,39921703⟩,⟨34532,41921366⟩,⟨37456,44652162⟩,⟨39648,46737967⟩,⟨42572,49562016⟩,⟨45496,52425225⟩,⟨49395,56291951⟩,⟨53506,60416859⟩,⟨58988,65976315⟩,⟨64469,71586214⟩,⟨67601,74810124⟩,⟨71779,79127689⟩,⟨77260,84816285⟩,⟨84570,92437708⟩,⟨91879,100088899⟩,⟨96055,104471523⟩,⟨101625,110327579⟩,⟨104023,112858469⟩,⟨107221,116276280⟩,⟨140798,152163582⟩]=true := by decide +kernel
theorem grantDouble15e1 : Voucher ((10,2,false),true) 15 6 2 6 356500 140798 30660 61318 4066596 4760 206219444083586457856994 := by
  apply voucher (v:=6) curveDouble15e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem curveDouble15e2 : pageMix ((10,2,false),false) 15 6 356500 140798 4066596 4760 4833 39524641 [⟨5444,39566475⟩,⟨6259,39723588⟩,⟨7074,39960753⟩,⟨8162,40362627⟩,⟨10064,41218226⟩,⟨11151,41767027⟩,⟨12601,42547828⟩,⟨14503,43637949⟩,⟨17040,45182607⟩,⟨19577,46810378⟩,⟨21026,47771997⟩,⟨22960,49087912⟩,⟨23645,49093176⟩,⟨24560,49164297⟩,⟨25474,49300938⟩,⟨26694,49573842⟩,⟨27608,49838633⟩,⟨28827,50262865⟩,⟨30046,50759272⟩,⟨31673,51519818⟩,⟨32587,51990531⟩,⟨33806,52661544⟩,⟨35025,53377208⟩,⟨36652,54394211⟩,⟨37871,55197484⟩,⟨39497,56317740⟩,⟨41123,57487646⟩,⟨43291,59114991⟩,⟨45424,60781397⟩,⟨48269,63089816⟩,⟨51114,65481088⟩,⟨52740,66879754⟩,⟨54908,68776400⟩,⟨57753,71313968⟩,⟨59379,72786255⟩,⟨61547,74771471⟩,⟨63172,76274634⟩,⟨65340,78298450⟩,⟨67508,80341383⟩,⟨70399,83092262⟩]=true := by decide +kernel
theorem grantDouble15e2 : Voucher ((10,2,false),false) 15 6 2 6 356500 140798 30660 61318 4066596 4760 206219444083586457856994 := by
  apply voucher (v:=5) curveDouble15e2
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
namespace Pine71.Spire.Third.Cliff
open Pine71.Swell
theorem costDouble15q6 : Affine.Firm 1 15 6 2 6 356500 140798 30660 61318 4066596 4760 206219444083586457856994 := by
  intro σ hs
  rw [Affine.Stage,if_neg (by decide : ¬(1:ℕ)=0),if_pos rfl] at hs
  obtain ⟨fast,x,rfl⟩ := hs
  cases fast <;> cases x
  · exact Affine.grantDouble15e2
  · exact Affine.grantDouble15e2
  · exact Affine.grantDouble15e1
  · exact Affine.grantDouble15e0
end Pine71.Spire.Third.Cliff

namespace Pine71.Bevel
open Spire.Third.Cliff
theorem lane15 : DuoPlan 15 2375800 := by
  intro n hl hr
  by_cases h0 : n≤135654
  · refine ⟨_,_,_,_,_,_,_,_,costDouble15q6,approve15p0,?_,?_⟩ <;> dsimp only <;> omega
  by_cases h1 : n≤139169
  · refine ⟨_,_,_,_,_,_,_,_,costDouble15q6,approve15p1,?_,?_⟩ <;> dsimp only <;> omega
  by_cases h2 : n≤142683
  · refine ⟨_,_,_,_,_,_,_,_,costDouble15q6,approve15p2,?_,?_⟩ <;> dsimp only <;> omega
  by_cases h3 : n≤146198
  · refine ⟨_,_,_,_,_,_,_,_,costDouble15q6,approve15p3,?_,?_⟩ <;> dsimp only <;> omega
  refine ⟨_,_,_,_,_,_,_,_,costDouble15q6,approve15p4,?_,?_⟩ <;> dsimp only <;> omega
end Pine71.Bevel
namespace Pine71.Swell.Affine
theorem curveDouble16e0 : pageMix ((10,2,true),true) 16 6 356500 141700 3915343 4240 2844 23268989 [⟨3684,23386235⟩,⟨4805,23763355⟩,⟨5925,24268088⟩,⟨7420,25052934⟩,⟨8540,25695880⟩,⟨10035,26607456⟩,⟨11529,27567315⟩,⟨13523,28911360⟩,⟨14758,28995533⟩,⟨15463,29133178⟩,⟨16405,29400662⟩,⟨18052,30056033⟩,⟨18993,30517687⟩,⟨20249,31213850⟩,⟨21896,32240812⟩,⟨22837,32875805⟩,⟨24092,33768497⟩,⟨26288,35435240⟩,⟨27543,36437278⟩,⟨29218,37820800⟩,⟨30865,39224912⟩,⟨33061,41153104⟩,⟨35257,43134239⟩,⟨38186,45843068⟩,⟨40382,47914658⟩,⟨43311,50721754⟩,⟨46239,53569343⟩,⟨50145,57419905⟩,⟨53233,60498122⟩,⟨57351,64640711⟩,⟨61469,68818325⟩,⟨66960,74432053⟩,⟨71078,78668214⟩,⟨76569,84344692⟩,⟨82060,90047174⟩,⟨89382,97683308⟩,⟨91517,99915686⟩,⟨96856,105615599⟩,⟨116074,126151816⟩,⟨141700,153539009⟩]=true := by decide +kernel
theorem grantDouble16e0 : Voucher ((10,2,true),true) 16 6 2 6 356500 141700 30861 61720 3915343 4240 215716609325743064824587 := by
  apply voucher (v:=6) curveDouble16e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem curveDouble16e1 : pageMix ((10,2,false),true) 16 6 356500 141700 3915343 4240 2802 22922324 [⟨3630,23038059⟩,⟨4734,23409622⟩,⟨5838,23907271⟩,⟨7310,24680179⟩,⟨8414,25314026⟩,⟨9886,26211682⟩,⟨11358,27157493⟩,⟨13322,28481422⟩,⟨14558,28567260⟩,⟨15265,28707453⟩,⟨16208,28978981⟩,⟨17858,29643516⟩,⟨18800,30110616⟩,⟨20058,30814649⟩,⟨21707,31851674⟩,⟨23907,33393463⟩,⟨26107,35073844⟩,⟨27364,36083166⟩,⟨29041,37475491⟩,⟨30690,38887865⟩,⟨32890,40827650⟩,⟨35089,42818873⟩,⟨38023,45541207⟩,⟨40222,47621641⟩,⟨43156,50440809⟩,⟨46089,53299799⟩,⟨50001,57164015⟩,⟨53094,60252657⟩,⟨57219,64408764⟩,⟨61343,68598185⟩,⟨66843,74227773⟩,⟨70967,78474495⟩,⟨76467,84165467⟩,⟨81966,89880813⟩,⟨89300,97534736⟩,⟨91438,99771642⟩,⟨92201,100579374⟩,⟨96785,105477433⟩,⟨116034,126047241⟩,⟨141700,153477602⟩]=true := by decide +kernel
theorem grantDouble16e1 : Voucher ((10,2,false),true) 16 6 2 6 356500 141700 30861 61720 3915343 4240 215716609325743064824587 := by
  apply voucher (v:=6) curveDouble16e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem curveDouble16e2 : pageMix ((10,2,false),false) 16 6 356500 141700 3915343 4240 4993 40823753 [⟨5624,40867088⟩,⟨6466,41029508⟩,⟨7308,41274594⟩,⟨8431,41689403⟩,⟨10396,42573265⟩,⟨11518,43139671⟩,⟨13016,43946214⟩,⟨14980,45071725⟩,⟨17600,46666705⟩,⟨20220,48347518⟩,⟨21717,49340876⟩,⟨23714,50699508⟩,⟨24395,50703742⟩,⟨25304,50771175⟩,⟨26212,50901663⟩,⟨27424,51163322⟩,⟨28332,51417897⟩,⟨29544,51827046⟩,⟨30755,52306464⟩,⟨32371,53042409⟩,⟨33279,53498748⟩,⟨34491,54150665⟩,⟨35702,54846333⟩,⟨37318,55836107⟩,⟨38529,56619016⟩,⟨40145,57712595⟩,⟨41760,58855296⟩,⟨43915,60448017⟩,⟨46035,62080865⟩,⟨48862,64345132⟩,⟨51688,66692750⟩,⟨53303,68066931⟩,⟨55458,69933040⟩,⟨58284,72429976⟩,⟨59899,73879458⟩,⟨62054,75836376⟩,⟨63669,77318537⟩,⟨65823,79314279⟩,⟨67977,81329733⟩,⟨70850,84045473⟩]=true := by decide +kernel
theorem grantDouble16e2 : Voucher ((10,2,false),false) 16 6 2 6 356500 141700 30861 61720 3915343 4240 215716609325743064824587 := by
  apply voucher (v:=5) curveDouble16e2
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
namespace Pine71.Spire.Third.Cliff
open Pine71.Swell
theorem costDouble16q6 : Affine.Firm 1 16 6 2 6 356500 141700 30861 61720 3915343 4240 215716609325743064824587 := by
  intro σ hs
  rw [Affine.Stage,if_neg (by decide : ¬(1:ℕ)=0),if_pos rfl] at hs
  obtain ⟨fast,x,rfl⟩ := hs
  cases fast <;> cases x
  · exact Affine.grantDouble16e2
  · exact Affine.grantDouble16e2
  · exact Affine.grantDouble16e1
  · exact Affine.grantDouble16e0
end Pine71.Spire.Third.Cliff

namespace Pine71.Bevel
open Spire.Third.Cliff
theorem lane16 : DuoPlan 16 2413920 := by
  intro n hl hr
  by_cases h0 : n≤136533
  · refine ⟨_,_,_,_,_,_,_,_,costDouble16q6,approve16p0,?_,?_⟩ <;> dsimp only <;> omega
  by_cases h1 : n≤140926
  · refine ⟨_,_,_,_,_,_,_,_,costDouble16q6,approve16p1,?_,?_⟩ <;> dsimp only <;> omega
  by_cases h2 : n≤145319
  · refine ⟨_,_,_,_,_,_,_,_,costDouble16q6,approve16p2,?_,?_⟩ <;> dsimp only <;> omega
  refine ⟨_,_,_,_,_,_,_,_,costDouble16q6,approve16p3,?_,?_⟩ <;> dsimp only <;> omega
end Pine71.Bevel
namespace Pine71.Swell.Affine
theorem curveDouble17e0 : pageMix ((10,2,true),true) 17 6 356500 143832 4067986 4027 2838 23207362 [⟨3675,23324489⟩,⟨4793,23700726⟩,⟨5910,24204177⟩,⟨7401,24986984⟩,⟨8518,25628242⟩,⟨10009,26537416⟩,⟨11499,27494736⟩,⟨13487,28834761⟩,⟨14743,28922598⟩,⟨15460,29065170⟩,⟨16418,29341674⟩,⟨18093,30017678⟩,⟨19050,30493089⟩,⟨20327,31208952⟩,⟨22001,32263235⟩,⟨22958,32914876⟩,⟨24235,33830819⟩,⟨26468,35538231⟩,⟨27744,36563776⟩,⟨29447,37978906⟩,⟨31121,39413816⟩,⟨33355,41384967⟩,⟨35588,43408254⟩,⟨38567,46173884⟩,⟨40800,48287534⟩,⟨43778,51150244⟩,⟨46756,54054230⟩,⟨50728,57979056⟩,⟨53868,61115577⟩,⟨58056,65336282⟩,⟨62244,69591714⟩,⟨67828,75308444⟩,⟨70819,78387015⟩,⟨74807,82506633⟩,⟨78795,86640854⟩,⟨84114,92173992⟩,⟨86906,95085917⟩,⟨90629,99062930⟩,⟨113430,123426061⟩,⟨143832,155916650⟩]=true := by decide +kernel
theorem grantDouble17e0 : Voucher ((10,2,true),true) 17 6 2 6 356500 143832 31842 63682 4067986 4027 232479786911565799258201 := by
  apply voucher (v:=6) curveDouble17e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem curveDouble17e1 : pageMix ((10,2,false),true) 17 6 356500 143832 4067986 4027 2794 22859424 [⟨3619,22974588⟩,⟨4720,23344992⟩,⟨5821,23841222⟩,⟨7290,24612542⟩,⟨8391,25244685⟩,⟨9859,26139927⟩,⟨11327,27083193⟩,⟨13285,28403098⟩,⟨14542,28492819⟩,⟨15261,28637998⟩,⟨16220,28918647⟩,⟨17897,29603548⟩,⟨18856,30084990⟩,⟨20135,30808866⟩,⟨21812,31874044⟩,⟨22771,32532088⟩,⟨24050,33455996⟩,⟨26287,35177243⟩,⟨27565,36210162⟩,⟨29270,37634192⟩,⟨30947,39078309⟩,⟨33184,41060269⟩,⟨35421,43094623⟩,⟨38404,45872899⟩,⟨40641,47996376⟩,⟨43624,50871197⟩,⟨46606,53785629⟩,⟨50584,57724113⟩,⟨53729,60871055⟩,⟨57924,65105270⟩,⟨62118,69372492⟩,⟨67711,75105057⟩,⟨70706,78190906⟩,⟨74701,82321617⟩,⟨78695,86465566⟩,⟨84022,92011230⟩,⟨86818,94929343⟩,⟨90547,98909352⟩,⟨113383,123310545⟩,⟨143832,155851916⟩]=true := by decide +kernel
theorem grantDouble17e1 : Voucher ((10,2,false),true) 17 6 2 6 356500 143832 31842 63682 4067986 4027 232479786911565799258201 := by
  apply voucher (v:=6) curveDouble17e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem curveDouble17e2 : pageMix ((10,2,false),false) 17 6 356500 143832 4067986 4027 4953 40500559 [⟨5579,40543492⟩,⟨6414,40704493⟩,⟨7249,40947472⟩,⟨8364,41359286⟩,⟨10313,42235942⟩,⟨11426,42797797⟩,⟨12912,43597873⟩,⟨14861,44714793⟩,⟨17460,46297010⟩,⟨20059,47964365⟩,⟨21544,48949766⟩,⟨23526,50298207⟩,⟨24225,50303577⟩,⟨25158,50375690⟩,⟨26090,50514343⟩,⟨27334,50791383⟩,⟨28266,51060280⟩,⟨29510,51491585⟩,⟨30754,51996449⟩,⟨32413,52769531⟩,⟨33345,53248102⟩,⟨34589,53930978⟩,⟨35833,54659438⟩,⟨37492,55693951⟩,⟨38735,56511183⟩,⟨40394,57651747⟩,⟨42052,58842315⟩,⟨44264,60499654⟩,⟨46440,62196817⟩,⟨49342,64547917⟩,⟨52244,66983767⟩,⟨53902,68408154⟩,⟨56114,70340995⟩,⟨59016,72926573⟩,⟨60674,74426302⟩,⟨62886,76449854⟩,⟨64544,77982148⟩,⟨66756,80045263⟩,⟨68967,82127030⟩,⟨71916,84930973⟩]=true := by decide +kernel
theorem grantDouble17e2 : Voucher ((10,2,false),false) 17 6 2 6 356500 143832 31842 63682 4067986 4027 232479786911565799258201 := by
  apply voucher (v:=5) curveDouble17e2
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
namespace Pine71.Spire.Third.Cliff
open Pine71.Swell
theorem costDouble17q6 : Affine.Firm 1 17 6 2 6 356500 143832 31842 63682 4067986 4027 232479786911565799258201 := by
  intro σ hs
  rw [Affine.Stage,if_neg (by decide : ¬(1:ℕ)=0),if_pos rfl] at hs
  obtain ⟨fast,x,rfl⟩ := hs
  cases fast <;> cases x
  · exact Affine.grantDouble17e2
  · exact Affine.grantDouble17e2
  · exact Affine.grantDouble17e1
  · exact Affine.grantDouble17e0
end Pine71.Spire.Third.Cliff

namespace Pine71.Bevel
open Spire.Third.Cliff
theorem lane17 : DuoPlan 17 2486040 := by
  intro n hl hr
  by_cases h0 : n≤136533
  · refine ⟨_,_,_,_,_,_,_,_,costDouble17q6,approve17p0,?_,?_⟩ <;> dsimp only <;> omega
  by_cases h1 : n≤140926
  · refine ⟨_,_,_,_,_,_,_,_,costDouble17q6,approve17p1,?_,?_⟩ <;> dsimp only <;> omega
  by_cases h2 : n≤145319
  · refine ⟨_,_,_,_,_,_,_,_,costDouble17q6,approve17p2,?_,?_⟩ <;> dsimp only <;> omega
  refine ⟨_,_,_,_,_,_,_,_,costDouble17q6,approve17p3,?_,?_⟩ <;> dsimp only <;> omega
end Pine71.Bevel
namespace Pine71.Swell.Affine
theorem curveDouble13e0 : pageMix ((10,2,true),true) 13 6 345000 137583 4134799 4105 2421 19806705 [⟨3136,19906614⟩,⟨4090,20227700⟩,⟨5044,20657801⟩,⟨6317,21326373⟩,⟨7271,21874234⟩,⟨8543,22650096⟩,⟨9815,23467561⟩,⟨11512,24611702⟩,⟨12322,24650712⟩,⟨13402,24860283⟩,⟨14482,25212410⟩,⟨15922,25853413⟩,⟨17002,26435440⟩,⟨18442,27317335⟩,⟨19882,28295925⟩,⟨21803,29718474⟩,⟨23828,31329849⟩,⟨24985,32291393⟩,⟨26528,33611644⟩,⟨29228,36006632⟩,⟨30771,37414546⟩,⟨32829,39328148⟩,⟨35529,41889597⟩,⟨37072,43374895⟩,⟨39130,45376290⟩,⟨42730,48923696⟩,⟨44788,50973553⟩,⟨47532,53727081⟩,⟨50569,56797542⟩,⟨54620,60923856⟩,⟨58670,65077507⟩,⟨64071,70651496⟩,⟨68121,74852085⟩,⟨73522,80476090⟩,⟨78923,86120656⟩,⟨86125,93672717⟩,⟨89275,96983874⟩,⟨93476,101473448⟩,⟨112379,121676178⟩,⟨137583,148615180⟩]=true := by decide +kernel
theorem grantDouble13e0 : Voucher ((10,2,true),true) 13 6 2 6 345000 137583 30419 60836 4134799 4105 178044927070678868572116 := by
  apply voucher (v:=6) curveDouble13e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem curveDouble13e1 : pageMix ((10,2,false),true) 13 6 345000 137583 4134799 4105 2392 19567295 [⟨3098,19665982⟩,⟨4041,19983407⟩,⟨4983,20408141⟩,⟨6241,21068877⟩,⟨7183,21609877⟩,⟨8440,22376625⟩,⟨9697,23184495⟩,⟨11373,24314528⟩,⟨12183,24354214⟩,⟨13265,24566743⟩,⟨14346,24922932⟩,⟨15788,25570677⟩,⟨16869,26157891⟩,⟨18311,27047233⟩,⟨19752,28032539⟩,⟨21675,29464151⟩,⟨23702,31084461⟩,⟨24860,32050729⟩,⟨26406,33378430⟩,⟨29109,35783815⟩,⟨30654,37197546⟩,⟨32714,39117899⟩,⟨35417,41687945⟩,⟨36962,43178161⟩,⟨39022,45185194⟩,⟨42626,48742292⟩,⟨44686,50797079⟩,⟨47433,53557196⟩,⟨50473,56634257⟩,⟨54528,60768858⟩,⟨58583,64931333⟩,⟨63990,70515792⟩,⟨68045,74724372⟩,⟨73452,80357926⟩,⟨78858,86010601⟩,⟨86068,93574370⟩,⟨89221,96889398⟩,⟨93427,101383452⟩,⟨112351,121608846⟩,⟨137583,148577972⟩]=true := by decide +kernel
theorem grantDouble13e1 : Voucher ((10,2,false),true) 13 6 2 6 345000 137583 30419 60836 4134799 4105 178044927070678868572116 := by
  apply voucher (v:=6) curveDouble13e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem curveDouble13e2 : pageMix ((10,2,false),false) 13 6 345000 137583 4134799 4105 4291 35104897 [⟨4834,35141927⟩,⟨5558,35281446⟩,⟨6282,35492168⟩,⟨7248,35849087⟩,⟨8938,36609620⟩,⟨9904,37097550⟩,⟨11192,37791429⟩,⟨12882,38760466⟩,⟨15136,40133388⟩,⟨17389,41579483⟩,⟨18677,42434554⟩,⟨20395,43603890⟩,⟨21094,43612457⟩,⟨22027,43697908⟩,⟨22960,43858140⟩,⟨24204,44173185⟩,⟨25137,44476113⟩,⟨26381,44957348⟩,⟨27625,45515993⟩,⟨29284,46364346⟩,⟨30216,46886149⟩,⟨31460,47627099⟩,⟨32704,48413539⟩,⟨34363,49524515⟩,⟨35606,50398012⟩,⟨37265,51611924⟩,⟨38924,52874302⟩,⟨41136,54622618⟩,⟨43312,56404868⟩,⟨44556,57448008⟩,⟨46215,58863530⟩,⟨49117,61398637⟩,⟨50776,62877443⟩,⟨52988,64878297⟩,⟨55890,67547552⟩,⟨57548,69092441⟩,⟨59760,71173446⟩,⟨63630,74862272⟩,⟨65841,76993692⟩,⟨68791,79861011⟩]=true := by decide +kernel
theorem grantDouble13e2 : Voucher ((10,2,false),false) 13 6 2 6 345000 137583 30419 60836 4134799 4105 178044927070678868572116 := by
  apply voucher (v:=5) curveDouble13e2
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
namespace Pine71.Spire.Third.Cliff
open Pine71.Swell
theorem costDouble13q6 : Affine.Firm 1 13 6 2 6 345000 137583 30419 60836 4134799 4105 178044927070678868572116 := by
  intro σ hs
  rw [Affine.Stage,if_neg (by decide : ¬(1:ℕ)=0),if_pos rfl] at hs
  obtain ⟨fast,x,rfl⟩ := hs
  cases fast <;> cases x
  · exact Affine.grantDouble13e2
  · exact Affine.grantDouble13e2
  · exact Affine.grantDouble13e1
  · exact Affine.grantDouble13e0
end Pine71.Spire.Third.Cliff

namespace Pine71.Bevel
open Spire.Third.Cliff
theorem lane13 : DuoPlan 13 2237560 := by
  intro n hl hr
  by_cases h0 : n≤135068
  · refine ⟨_,_,_,_,_,_,_,_,costDouble13q6,approve13p0,?_,?_⟩ <;> dsimp only <;> omega
  by_cases h1 : n≤137997
  · refine ⟨_,_,_,_,_,_,_,_,costDouble13q6,approve13p1,?_,?_⟩ <;> dsimp only <;> omega
  by_cases h2 : n≤140926
  · refine ⟨_,_,_,_,_,_,_,_,costDouble13q6,approve13p2,?_,?_⟩ <;> dsimp only <;> omega
  by_cases h3 : n≤143855
  · refine ⟨_,_,_,_,_,_,_,_,costDouble13q6,approve13p3,?_,?_⟩ <;> dsimp only <;> omega
  by_cases h4 : n≤146784
  · refine ⟨_,_,_,_,_,_,_,_,costDouble13q6,approve13p4,?_,?_⟩ <;> dsimp only <;> omega
  refine ⟨_,_,_,_,_,_,_,_,costDouble13q6,approve13p5,?_,?_⟩ <;> dsimp only <;> omega
end Pine71.Bevel
end PartP16DualPlan

section PartP16DualGuard
set_option linter.all false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4200000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell
open Spire.Third.Cliff

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

variable {f z₀ i' : ℕ}




variable {T : Pay}
local notation "alt" => altitude (131071+D.natDegree) H
local notation "sz" => H.totalDegree
local notation "wt" => Raw.index H
local notation "bw" => Banner.width (toE H)
local notation "tp" => Bevel.topPair H


def topDuo (b : ℕ) := if b=13 then 2237560 else if b=14 then 2303680 else if b=15 then 2375800 else
    if b=16 then 2413920 else 2486040

theorem planDuo (hl : 13≤b) (hr : b≤17) : DuoPlan b (topDuo b) := by
  interval_cases b
  · exact lane13
  · exact lane14
  · exact lane15
  · exact lane16
  · exact lane17

theorem Trace.thin (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H)
    (hμ : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hw : endWeight H=2) (hu : wt=6) (hb : 13≤sz ∧ sz≤17)
    (hplus : Affine.extraIncome sz wt < (hits fam jets H).card)
    (htp : tp=2) (hbw : bw=6)
    (hL : alt≤topDuo sz)
    (hcomp : Spire.Comparison (grid ρ) (word ρ fam) (131071+D.natDegree)) :
    Spire.Sparse (grid ρ) (word ρ fam) (131071+D.natDegree) := by
  intro U V s Q hV hheight hden hQ
  by_contra! hmass
  have hhq := Spire.compare_count (grid_inj ρ) IRSProfile.card_index hcomp hV hheight hden hQ
  have hx : 132140+s ≤ 149713 := by have := τ.short;omega
  obtain ⟨a,w,z₀,p,l,d,c,x,firm,ok,hlo,hhi⟩ :=
    planDuo hb.1 hb.2 (132140+s) (by omega) hx
  refine τ.dense g hh hμ hw (by omega) hb.2 hplus (by omega) hu (fun _ => hbw) hV hheight hden
    hQ hmass (a:=a) (w:=w) (z₀:=z₀) (p:=p) (l:=l) (d:=d) (c:=c) (x:=x) ?_ ?_ hlo hhi hL
  · rw [hu,htp,hbw]
    exact firm
  rw [hu,htp]
  exact ok

end Pine71.Swell
end
end PartP16DualGuard

section PartP16DualChoice
namespace Pine71.Contact
def Special (b u : ℕ) := (u=6 ∧ 2≤b ∧ b≤17) ∨ (u=7 ∧ 10≤b ∧ b≤17)
end Pine71.Contact

section PackP16GladeSlot
set_option linter.all false
set_option Elab.async false

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4200000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell
open Spire.Third.Cliff

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

variable {f z₀ i' : ℕ}




variable {T : Pay}
local notation "alt" => altitude (131071+D.natDegree) H
local notation "sz" => H.totalDegree
local notation "wt" => Raw.index H
local notation "bw" => Banner.width (toE H)
local notation "tp" => Bevel.topPair H

open Spire Spire.Third

theorem three_size (ha : Station H v) (hw : wt=7 ∨ wt=6 ∧ endWeight H=1) :
    3≤v ∧ v≤wt := by
  obtain ⟨⟨a,b,c⟩,hl,rfl,hp,_⟩ := ha
  obtain ⟨x,hx,he⟩ := located hp
  have hc : Finsupp.weight Clipped.tag x ≤ endWeight H := Finset.le_sup hx
  rw [Clipped.tag_eq] at hc
  simp only [triplet,Slot.mk.injEq] at he
  simp only [Slot.load,Slot.size] at hl ⊢
  omega

theorem two_peak (hn : H≠0) (hu : wt=6) (hr : endWeight H=2) : Station H 2 := by
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (Finsupp.weight Clipped.tag)
  change endWeight H = _ at he
  have ht : ord x ≤ wt := Finset.le_sup hx
  rw [ord_eq] at ht
  rw [Clipped.tag_eq] at he
  refine ⟨triplet x,?_,?_,pencil_ne hx,.inl (.inl ?_)⟩ <;>
    simp only [triplet,Slot.load,Slot.size,Slot.mk.injEq] <;> omega

theorem three_peak (hn : H≠0) (hu : wt=6) (hf : tp=3) : Station H 3 := by
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (Finsupp.weight DoubleCut.tag)
  change tp = _ at he
  have ht : ord x ≤ wt := Finset.le_sup hx
  rw [ord_eq] at ht
  rw [DoubleCut.tag_eq] at he
  refine ⟨triplet x,?_,?_,pencil_ne hx,.inl (.inr (.inr (.inr ?_)))⟩ <;>
    simp only [triplet,Slot.load,Slot.size,Slot.mk.injEq] <;> omega

theorem seven_peak (hn : toE H≠0) (hu : wt=7) (hq : bw=7) : Station H 3 := by
  obtain ⟨x,hx,he⟩ := (toE H).support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (Finsupp.weight Banner.scale)
  change bw = Banner.tail x at he
  rw [Raw.base_support] at hx
  have ht : ord x ≤ wt := Finset.le_sup hx
  rw [ord_eq] at ht
  rw [Banner.tail_eq] at he
  refine ⟨triplet x,?_,?_,pencil_ne hx,.inl (.inr (.inr (.inl ?_)))⟩ <;>
    simp only [triplet,Slot.load,Slot.size,Slot.mk.injEq] <;> omega

theorem lone_seven (ha : Station H 7) (hu : wt=7) (hc : Ceiling H wt 7) :
    Plane.Lone (toE H) ∧ 7≤(toE H).degreeOf 1 := by
  constructor
  · intro x hx
    rw [Raw.base_support] at hx
    have ht : ord x ≤ wt := Finset.le_sup hx
    rcases le_or_gt (ord x) 6 with ht'|ht'
    · exact .inl ht'
    right
    have hh := hc (triplet x) (by rw [triplet_load];omega) (pencil_ne hx)
    simp only [triplet,Slot.size] at hh
    rw [ord_eq] at ht
    omega
  obtain ⟨⟨a,b,c⟩,hl,hs,hp,_⟩ := ha
  obtain ⟨x,hx,he⟩ := located hp
  refine le_trans ?_ (MvPolynomial.le_degreeOf_of_mem_support 1 (s:=x) (by rw [Raw.base_support]; exact hx))
  simp only [triplet,Slot.mk.injEq] at he
  simp only [Slot.load,Slot.size] at hl hs
  omega

end Pine71.Swell
end
end
end PackP16GladeSlot

section PackP16GladePattern
set_option linter.all false
set_option Elab.async false

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4200000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell
open Spire.Third.Cliff

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

variable {f z₀ i' : ℕ}




variable {T : Pay}
local notation "alt" => altitude (131071+D.natDegree) H
local notation "sz" => H.totalDegree
local notation "wt" => Raw.index H
local notation "bw" => Banner.width (toE H)
local notation "tp" => Bevel.topPair H

open Spire Spire.Third

theorem span_size (hn : H ≠ 0) : tp ≤ sz := by
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (Finsupp.weight DoubleCut.tag)
  change tp = _ at he
  rw [DoubleCut.tag_eq] at he
  have ht : x.degree ≤ sz := Finset.le_sup (f:=fun y => y.degree) hx
  have hc := triplet_degree x
  simp only [triplet,Slot.size] at hc
  omega

theorem glade_fuel (sp : Special b u) (hb : 3≤b) : 90000000000 ≤ Timber.fuel b u := by
  rcases sp with ⟨rfl,_,hr⟩|⟨rfl,hl,hr⟩
  · interval_cases b <;> decide +kernel
  · clear hb
    interval_cases b <;> decide +kernel

theorem choose_pattern (g : Inlet ρ fam R E) (hh : PrimeCase fam jets R H)
    (sp : Special sz wt) :
    ∃ l h m v, Station H v ∧ (l≤v ∧ v≤h) ∧ Pattern sz wt (endWeight H) tp bw l h m ∧
      (m=5 → pderiv 2 (pderiv 3 (toE H))≠0 ∨ bw=7) ∧
      (endWeight H=2 → m≠0 → 8≤sz ∧ (wt=7 → bw=7 ∨ tp=3 ∧ Plane.Lone (toE H) ∧ 7≤(toE H).degreeOf 1)) ∧
      (endWeight H=2 → tp=2 → bw=6) := by
  have hn := hh.prime.ne_zero
  have hn' := hh.full.prime.ne_zero
  obtain ⟨v,hv,hc,hb⟩ := origin hn
  obtain ⟨hl,hr⟩ := ends hh
  have hw := (Banner.width_bound (toE H)).trans hh.full.index.le
  have hm := Plane.partial_width hh.full.derivative
  have ha := widthSix (toE H) hn'
  rw [DoubleCut.base_top] at ha
  have span := brook_span (toE H) hn'
  rw [DoubleCut.base_pair,DoubleCut.base_top] at span
  change 2*tp≤bw ∧ bw≤2*tp+endWeight H ∧ bw≤3*tp at span
  have hs := span_size hn
  rcases sp with ⟨hu,hb₁,hb₂⟩|⟨hu,hb₁,hb₂⟩
  · have hq : endWeight H=1 ∨ endWeight H=2 := by omega
    rcases hq with he|he
    · have hp : pderiv 2 (pderiv 3 (toE H)) ≠ 0 := by
        obtain ⟨table⟩ := g.table
        have ht : endWeight (toE H) ≤ 1 := by rw [DoubleCut.base_top,he]
        by_cases hd : sz≤16
        · exact hh.close_sixteen table g.seed hu hb₁ hd ht
        exact hh.close_seventeen table g.seed hu (by omega) ht
      have hq := Plane.mixed_width hp
      have hsize := three_size hv (.inr ⟨hu,he⟩)
      by_cases hf : tp=2
      · refine ⟨3,min 6 sz,5,v,hv,by omega,?_,fun _ => .inl hp,by omega,by omega⟩
        rw [hu,he,hf,show bw=5 by omega]
        exact .sixWing (by omega)
      have hf' : tp=3 := by omega
      refine ⟨3,3,5,3,three_peak hn hu hf',by omega,?_,fun _ => .inl hp,by omega,by omega⟩
      rw [hu,he,hf',show bw=6 by omega]
      exact .sixWide (by omega)
    have hq : bw=6 := by omega
    have fast : (if 8≤sz then 1 else 0)≠0 → 8≤sz := by split <;> omega
    by_cases hf : tp=2
    · refine ⟨2,2,if 8≤sz then 1 else 0,2,two_peak hn hu he,by omega,?_,by split <;> omega,
        fun _ h => ⟨fast h,by omega⟩,by omega⟩
      rw [hu,he,hf,hq]
      exact .sixTwo
    have hf' : tp=3 := by omega
    refine ⟨3,3,if 8≤sz then 1 else 0,3,three_peak hn hu hf',by omega,?_,by split <;> omega,
      fun _ h => ⟨fast h,by omega⟩,by omega⟩
    rw [hu,he,hf',hq]
    exact .sixThree (by omega)
  have hsize := three_size hv (.inl hu)
  by_cases hq : bw=7
  · have hf : tp=3 := by omega
    have htop := seven_peak hn' hu hq
    by_cases he : endWeight H=1
    · refine ⟨3,3,5,3,htop,by omega,?_,fun _ => .inr hq,by omega,by omega⟩
      rw [hu,he,hf,hq]
      exact .sevenWide
    refine ⟨3,3,1,3,htop,by omega,?_,by omega,fun _ _ => ⟨by omega,fun _ => .inl hq⟩,by omega⟩
    rw [hu,show endWeight H=2 by omega,hf,hq]
    exact .sevenHigh
  by_cases he : endWeight H=1
  · refine ⟨3,7,6,v,hv,by omega,?_,by omega,by omega,by omega⟩
    rw [hu,he]
    rcases show tp=1 ∨ tp=2 ∨ tp=3 by omega with hf|hf|hf
    · rw [hf,show bw=3 by omega]
      exact .sevenOne
    · rcases show bw=4 ∨ bw=5 by omega with h|h
      · rw [hf,h]
        exact .sevenLow
      rw [hf,h]
      exact .sevenMid
    rw [hf,show bw=6 by omega]
    exact .sevenFull
  have he' : endWeight H=2 := by omega
  have hq' : bw=6 := by omega
  by_cases hf : tp=2
  · refine ⟨3,7,0,v,hv,by omega,?_,by omega,by omega,by omega⟩
    rw [hu,he',hf,hq']
    exact .sevenTwo
  have hf' : tp=3 := by omega
  by_cases hn₁ : sz≤15
  · refine ⟨3,7,0,v,hv,by omega,?_,by omega,by omega,by omega⟩
    rw [hu,he',hf',hq']
    exact .sevenThree hn₁
  by_cases hn₂ : v≤6
  · refine ⟨3,6,0,v,hv,by omega,?_,by omega,by omega,by omega⟩
    rw [hu,he',hf',hq']
    exact .sevenNarrow (by omega)
  have : v=7 := by omega
  subst v
  refine ⟨7,7,1,7,hv,by omega,?_,by omega,fun _ _ => ⟨by omega,fun _ => .inr ⟨hf',lone_seven hv hu hc⟩⟩,by omega⟩
  rw [hu,he',hf',hq']
  exact .sevenLone (by omega)

end Pine71.Swell
end
end
end PackP16GladePattern
end PartP16DualChoice
