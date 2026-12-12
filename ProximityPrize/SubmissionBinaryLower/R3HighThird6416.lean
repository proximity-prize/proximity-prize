import ProximityPrize.SubmissionBinaryLower.SmallGateKerD6410
import ProximityPrize.SubmissionBinaryLower.ScalarEquation
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.R3HighThird6416

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6402LocalMoments B6407TotalDegree B6410BoostedTicket
open B6407GateOrdinary (count)
open B6407MixedTotal (three)
open B6407HybridP64 (BadOn6407)
open B6401FactorBound (G_val)
open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3500000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem moments_add (w s a b : ℕ) :
    moments w s (a+b)=moments w s a+∑ d∈Finset.range b,momentsAt w s (a+d) := by
  unfold moments
  rw [Finset.sum_range_add]
private theorem sourceChunk0 : (∑ d∈Finset.range 256,momentsAt 1048575 219 (0+d))=(32212, 5425994, 5689559020622, 1080485251239869) := by decide +kernel
private theorem sourceSum256 : moments 1048575 219 256=(32212, 5425994, 5689559020622, 1080485251239869) := by
  simpa only [zero_add,moments] using sourceChunk0
private theorem sourceChunk256 : (∑ d∈Finset.range 256,momentsAt 1048575 219 (256+d))=(56192, 21549696, 22596466344192, 8987555765260416) := by decide +kernel
private theorem sourceSum512 : moments 1048575 219 512=(88404, 26975690, 28286025364814, 10068041016500285) := by
  rw [show 512=256+256 from rfl,moments_add,sourceSum256,sourceChunk256]
  decide +kernel
private theorem sourceChunk512 : (∑ d∈Finset.range 256,momentsAt 1048575 219 (512+d))=(56192, 35934848, 37680377102592, 24418429259223168) := by decide +kernel
private theorem sourceSum768 : moments 1048575 219 768=(144596, 62910538, 65966402467406, 34486470275723453) := by
  rw [show 768=512+256 from rfl,moments_add,sourceSum512,sourceChunk512]
  decide +kernel
private theorem sourceChunk768 : (∑ d∈Finset.range 256,momentsAt 1048575 219 (768+d))=(56192, 50320000, 52764287860992, 47572265061486720) := by decide +kernel
private theorem sourceSum1024 : moments 1048575 219 1024=(200788, 113230538, 118730690328398, 82058735337210173) := by
  rw [show 1024=768+256 from rfl,moments_add,sourceSum768,sourceChunk768]
  decide +kernel
private theorem sourceChunk1024 : (∑ d∈Finset.range 256,momentsAt 1048575 219 (1024+d))=(56192, 64705152, 67848198619392, 78449063172051072) := by decide +kernel
private theorem sourceSum1280 : moments 1048575 219 1280=(256980, 177935690, 186578888947790, 160507798509261245) := by
  rw [show 1280=1024+256 from rfl,moments_add,sourceSum1024,sourceChunk1024]
  decide +kernel
private theorem sourceChunk1280 : (∑ d∈Finset.range 256,momentsAt 1048575 219 (1280+d))=(56192, 79090304, 82932109377792, 117048823590916224) := by decide +kernel
private theorem sourceSum1536 : moments 1048575 219 1536=(313172, 257025994, 269510998325582, 277556622100177469) := by
  rw [show 1536=1280+256 from rfl,moments_add,sourceSum1280,sourceChunk1280]
  decide +kernel
private theorem sourceChunk1536 : (∑ d∈Finset.range 256,momentsAt 1048575 219 (1536+d))=(56192, 93475456, 98016020136192, 163371546318082176) := by decide +kernel
private theorem sourceSum1792 : moments 1048575 219 1792=(369364, 350501450, 367527018461774, 440928168418259645) := by
  rw [show 1792=1536+256 from rfl,moments_add,sourceSum1536,sourceChunk1536]
  decide +kernel
private theorem sourceChunk1792 : (∑ d∈Finset.range 256,momentsAt 1048575 219 (1792+d))=(56192, 107860608, 113099930894592, 217417231353548928) := by decide +kernel
private theorem sourceSum2048 : moments 1048575 219 2048=(425556, 458362058, 480626949356366, 658345399771808573) := by
  rw [show 2048=1792+256 from rfl,moments_add,sourceSum1792,sourceChunk1792]
  decide +kernel
private theorem sourceChunk2048 : (∑ d∈Finset.range 256,momentsAt 1048575 219 (2048+d))=(56192, 122245760, 128183841652992, 279185878697316480) := by decide +kernel
private theorem sourceSum2304 : moments 1048575 219 2304=(481748, 580607818, 608810791009358, 937531278469125053) := by
  rw [show 2304=2048+256 from rfl,moments_add,sourceSum2048,sourceChunk2048]
  decide +kernel
private theorem sourceChunk2304 : (∑ d∈Finset.range 256,momentsAt 1048575 219 (2304+d))=(56192, 136630912, 143267752411392, 348677488349384832) := by decide +kernel
private theorem sourceSum2560 : moments 1048575 219 2560=(537940, 717238730, 752078543420750, 1286208766818509885) := by
  rw [show 2560=2304+256 from rfl,moments_add,sourceSum2304,sourceChunk2304]
  decide +kernel
private theorem sourceChunk2560 : (∑ d∈Finset.range 256,momentsAt 1048575 219 (2560+d))=(56192, 151016064, 158351663169792, 425892060309753984) := by decide +kernel
private theorem sourceSum2816 : moments 1048575 219 2816=(594132, 868254794, 910430206590542, 1712100827128263869) := by
  rw [show 2816=2560+256 from rfl,moments_add,sourceSum2560,sourceChunk2560]
  decide +kernel
private theorem sourceChunk2816 : (∑ d∈Finset.range 256,momentsAt 1048575 219 (2816+d))=(56192, 165401216, 173435573928192, 510829594578423936) := by decide +kernel
private theorem sourceSum3072 : moments 1048575 219 3072=(650324, 1033656010, 1083865780518734, 2222930421706687805) := by
  rw [show 3072=2816+256 from rfl,moments_add,sourceSum2816,sourceChunk2816]
  decide +kernel
private theorem sourceChunk3072 : (∑ d∈Finset.range 256,momentsAt 1048575 219 (3072+d))=(56192, 179786368, 188519484686592, 603490091155394688) := by decide +kernel
private theorem sourceSum3328 : moments 1048575 219 3328=(706516, 1213442378, 1272385265205326, 2826420512862082493) := by
  rw [show 3328=3072+256 from rfl,moments_add,sourceSum3072,sourceChunk3072]
  decide +kernel
private theorem sourceChunk3328 : (∑ d∈Finset.range 256,momentsAt 1048575 219 (3328+d))=(56192, 194171520, 203603395444992, 703873550040666240) := by decide +kernel
private theorem sourceSum3584 : moments 1048575 219 3584=(762708, 1407613898, 1475988660650318, 3530294062902748733) := by
  rw [show 3584=3328+256 from rfl,moments_add,sourceSum3328,sourceChunk3328]
  decide +kernel
private theorem sourceChunk3584 : (∑ d∈Finset.range 256,momentsAt 1048575 219 (3584+d))=(56192, 208556672, 218687306203392, 811979971234238592) := by decide +kernel
private theorem sourceSum3840 : moments 1048575 219 3840=(818900, 1616170570, 1694675966853710, 4342274034136987325) := by
  rw [show 3840=3584+256 from rfl,moments_add,sourceSum3584,sourceChunk3584]
  decide +kernel
private theorem sourceChunk3840 : (∑ d∈Finset.range 256,momentsAt 1048575 219 (3840+d))=(56192, 222941824, 233771216961792, 927809354736111744) := by decide +kernel
private theorem sourceSum4096 : moments 1048575 219 4096=(875092, 1839112394, 1928447183815502, 5270083388873099069) := by
  rw [show 4096=3840+256 from rfl,moments_add,sourceSum3840,sourceChunk3840]
  decide +kernel
private theorem sourceChunk4096 : (∑ d∈Finset.range 256,momentsAt 1048575 219 (4096+d))=(56192, 237326976, 248855127720192, 1051361700546285696) := by decide +kernel
private theorem sourceSum4352 : moments 1048575 219 4352=(931284, 2076439370, 2177302311535694, 6321445089419384765) := by
  rw [show 4352=4096+256 from rfl,moments_add,sourceSum4096,sourceChunk4096]
  decide +kernel
private theorem sourceChunk4352 : (∑ d∈Finset.range 256,momentsAt 1048575 219 (4352+d))=(56192, 251712128, 263939038478592, 1182637008664760448) := by decide +kernel
private theorem sourceSum4608 : moments 1048575 219 4608=(987476, 2328151498, 2441241350014286, 7504082098084145213) := by
  rw [show 4608=4352+256 from rfl,moments_add,sourceSum4352,sourceChunk4352]
  decide +kernel
private theorem sourceChunk4608 : (∑ d∈Finset.range 256,momentsAt 1048575 219 (4608+d))=(56192, 266097280, 279022949236992, 1321635279091536000) := by decide +kernel
private theorem sourceSum4864 : moments 1048575 219 4864=(1043668, 2594248778, 2720264299251278, 8825717377175681213) := by
  rw [show 4864=4608+256 from rfl,moments_add,sourceSum4608,sourceChunk4608]
  decide +kernel
private theorem sourceChunk4864 : (∑ d∈Finset.range 256,momentsAt 1048575 219 (4864+d))=(56192, 280482432, 294106859995392, 1468356511826612352) := by decide +kernel
private theorem sourceSum5120 : moments 1048575 219 5120=(1099860, 2874731210, 3014371159246670, 10294073889002293565) := by
  rw [show 5120=4864+256 from rfl,moments_add,sourceSum4864,sourceChunk4864]
  decide +kernel
private theorem sourceChunk5120 : (∑ d∈Finset.range 256,momentsAt 1048575 219 (5120+d))=(56192, 294867584, 309190770753792, 1622800706869989504) := by decide +kernel
private theorem sourceSum5376 : moments 1048575 219 5376=(1156052, 3169598794, 3323561930000462, 11916874595872283069) := by
  rw [show 5376=5120+256 from rfl,moments_add,sourceSum5120,sourceChunk5120]
  decide +kernel
private theorem sourceChunk5376 : (∑ d∈Finset.range 256,momentsAt 1048575 219 (5376+d))=(56192, 309252736, 324274681512192, 1784967864221667456) := by decide +kernel
private theorem sourceSum5632 : moments 1048575 219 5632=(1212244, 3478851530, 3647836611512654, 13701842460093950525) := by
  rw [show 5632=5376+256 from rfl,moments_add,sourceSum5376,sourceChunk5376]
  decide +kernel
private theorem sourceChunk5632 : (∑ d∈Finset.range 256,momentsAt 1048575 219 (5632+d))=(56192, 323637888, 339358592270592, 1954857983881646208) := by decide +kernel
private theorem sourceSum5888 : moments 1048575 219 5888=(1268436, 3802489418, 3987195203783246, 15656700443975596733) := by
  rw [show 5888=5632+256 from rfl,moments_add,sourceSum5632,sourceChunk5632]
  decide +kernel
private theorem sourceChunk5888 : (∑ d∈Finset.range 256,momentsAt 1048575 219 (5888+d))=(56192, 338023040, 354442503028992, 2132471065849925760) := by decide +kernel
private theorem sourceSum6144 : moments 1048575 219 6144=(1324628, 4140512458, 4341637706812238, 17789171509825522493) := by
  rw [show 6144=5888+256 from rfl,moments_add,sourceSum5888,sourceChunk5888]
  decide +kernel
private theorem sourceChunk6144 : (∑ d∈Finset.range 256,momentsAt 1048575 219 (6144+d))=(56192, 352408192, 369526413787392, 2317807110126506112) := by decide +kernel
private theorem sourceSum6400 : moments 1048575 219 6400=(1380820, 4492920650, 4711164120599630, 20106978619952028605) := by
  rw [show 6400=6144+256 from rfl,moments_add,sourceSum6144,sourceChunk6144]
  decide +kernel
private theorem sourceChunk6400 : (∑ d∈Finset.range 256,momentsAt 1048575 219 (6400+d))=(56192, 366793344, 384610324545792, 2510866116711387264) := by decide +kernel
private theorem sourceSum6656 : moments 1048575 219 6656=(1437012, 4859713994, 5095774445145422, 22617844736663415869) := by
  rw [show 6656=6400+256 from rfl,moments_add,sourceSum6400,sourceChunk6400]
  decide +kernel
private theorem sourceChunk6656 : (∑ d∈Finset.range 256,momentsAt 1048575 219 (6656+d))=(56192, 381178496, 399694235304192, 2711648085604569216) := by decide +kernel
private theorem sourceSum6912 : moments 1048575 219 6912=(1493204, 5240892490, 5495468680449614, 25329492822267985085) := by
  rw [show 6912=6656+256 from rfl,moments_add,sourceSum6656,sourceChunk6656]
  decide +kernel
private theorem sourceChunk6912 : (∑ d∈Finset.range 256,momentsAt 1048575 219 (6912+d))=(56192, 395563648, 414778146062592, 2920153016806051968) := by decide +kernel
private theorem sourceSum7168 : moments 1048575 219 7168=(1549396, 5636456138, 5910246826512206, 28249645839074037053) := by
  rw [show 7168=6912+256 from rfl,moments_add,sourceSum6912,sourceChunk6912]
  decide +kernel
private theorem sourceChunk7168 : (∑ d∈Finset.range 256,momentsAt 1048575 219 (7168+d))=(56192, 409948800, 429862056820992, 3136380910315835520) := by decide +kernel
private theorem sourceSum7424 : moments 1048575 219 7424=(1605588, 6046404938, 6340108883333198, 31386026749389872573) := by
  rw [show 7424=7168+256 from rfl,moments_add,sourceSum7168,sourceChunk7168]
  decide +kernel
private theorem sourceChunk7424 : (∑ d∈Finset.range 256,momentsAt 1048575 219 (7424+d))=(56192, 424333952, 444945967579392, 3360331766133919872) := by decide +kernel
private theorem sourceSum7680 : moments 1048575 219 7680=(1661780, 6470738890, 6785054850912590, 34746358515523792445) := by
  rw [show 7680=7424+256 from rfl,moments_add,sourceSum7424,sourceChunk7424]
  decide +kernel
private theorem sourceChunk7680 : (∑ d∈Finset.range 256,momentsAt 1048575 219 (7680+d))=(56192, 438719104, 460029878337792, 3592005584260305024) := by decide +kernel
private theorem sourceSum7936 : moments 1048575 219 7936=(1717972, 6909457994, 7245084729250382, 38338364099784097469) := by
  rw [show 7936=7680+256 from rfl,moments_add,sourceSum7680,sourceChunk7680]
  decide +kernel
private theorem sourceChunk7936 : (∑ d∈Finset.range 256,momentsAt 1048575 219 (7936+d))=(56192, 453104256, 475113789096192, 3831402364694990976) := by decide +kernel
private theorem sourceSum8192 : moments 1048575 219 8192=(1774164, 7362562250, 7720198518346574, 42169766464479088445) := by
  rw [show 8192=7936+256 from rfl,moments_add,sourceSum7936,sourceChunk7936]
  decide +kernel
private theorem sourceChunk8192 : (∑ d∈Finset.range 256,momentsAt 1048575 219 (8192+d))=(56192, 467489408, 490197699854592, 4078522107437977728) := by decide +kernel
private theorem sourceSum8448 : moments 1048575 219 8448=(1830356, 7830051658, 8210396218201166, 46248288571917066173) := by
  rw [show 8448=8192+256 from rfl,moments_add,sourceSum8192,sourceChunk8192]
  decide +kernel
private theorem sourceChunk8448 : (∑ d∈Finset.range 57,momentsAt 1048575 219 (8448+d))=(12511, 106043236, 111194284821921, 942486308667495396) := by decide +kernel
private theorem sourceSum8505 : moments 1048575 219 8505=(1842867, 7936094894, 8321590503023087, 47190774880584561569) := by
  rw [show 8505=8448+57 from rfl,moments_add,sourceSum8448,sourceChunk8448]
  decide +kernel
private theorem sourceMoments : moments 1048575 219 8505=(1842867, 7936094894, 8321590503023087, 47190774880584561569) := sourceSum8505
private theorem cofactorChunk0 : (∑ d∈Finset.range 256,momentsAt 1048575 218 (0+d))=(32174, 5416988, 5680115562475, 1078242370157030) := by decide +kernel
private theorem cofactorSum256 : moments 1048575 218 256=(32174, 5416988, 5680115562475, 1078242370157030) := by
  simpa only [zero_add,moments] using cofactorChunk0
private theorem cofactorChunk256 : (∑ d∈Finset.range 256,momentsAt 1048575 218 (256+d))=(55936, 21451392, 22493387283328, 8946507481261440) := by decide +kernel
private theorem cofactorSum512 : moments 1048575 218 512=(88110, 26868380, 28173502845803, 10024749851418470) := by
  rw [show 512=256+256 from rfl,moments_add,cofactorSum256,cofactorChunk256]
  decide +kernel
private theorem cofactorChunk512 : (∑ d∈Finset.range 256,momentsAt 1048575 218 (512+d))=(55936, 35771008, 37508578630528, 24307012312475008) := by decide +kernel
private theorem cofactorSum768 : moments 1048575 218 768=(144046, 62639388, 65682081476331, 34331762163893478) := by
  rw [show 768=512+256 from rfl,moments_add,cofactorSum512,cofactorChunk512]
  decide +kernel
private theorem cofactorChunk768 : (∑ d∈Finset.range 256,momentsAt 1048575 218 (768+d))=(55936, 50090624, 52523769977728, 47355295113454976) := by decide +kernel
private theorem cofactorSum1024 : moments 1048575 218 1024=(199982, 112730012, 118205851454059, 81687057277348454) := by
  rw [show 1024=768+256 from rfl,moments_add,cofactorSum768,cofactorChunk768]
  decide +kernel
private theorem cofactorChunk1024 : (∑ d∈Finset.range 256,momentsAt 1048575 218 (1024+d))=(55936, 64410240, 67538961324928, 78091355884201344) := by decide +kernel
private theorem cofactorSum1280 : moments 1048575 218 1280=(255918, 177140252, 185744812778987, 159778413161549798) := by
  rw [show 1280=1024+256 from rfl,moments_add,cofactorSum1024,cofactorChunk1024]
  decide +kernel
private theorem cofactorChunk1280 : (∑ d∈Finset.range 256,momentsAt 1048575 218 (1280+d))=(55936, 78729856, 82554152672128, 116515194624714112) := by decide +kernel
private theorem cofactorSum1536 : moments 1048575 218 1536=(311854, 255870108, 268298965451115, 276293607786263910) := by
  rw [show 1536=1280+256 from rfl,moments_add,cofactorSum1280,cofactorChunk1280]
  decide +kernel
private theorem cofactorChunk1536 : (∑ d∈Finset.range 256,momentsAt 1048575 218 (1536+d))=(55936, 93049472, 97569344019328, 162626811334993280) := by decide +kernel
private theorem cofactorSum1792 : moments 1048575 218 1792=(367790, 348919580, 365868309470443, 438920419121257190) := by
  rw [show 1792=1536+256 from rfl,moments_add,cofactorSum1536,cofactorChunk1536]
  decide +kernel
private theorem cofactorChunk1792 : (∑ d∈Finset.range 256,momentsAt 1048575 218 (1792+d))=(55936, 107369088, 112584535366528, 216426206015038848) := by decide +kernel
private theorem cofactorSum2048 : moments 1048575 218 2048=(423726, 456288668, 478452844836971, 655346625136296038) := by
  rw [show 2048=1792+256 from rfl,moments_add,cofactorSum1792,cofactorChunk1792]
  decide +kernel
private theorem cofactorChunk2048 : (∑ d∈Finset.range 256,momentsAt 1048575 218 (2048+d))=(55936, 121688704, 127599726713728, 277913378664850816) := by decide +kernel
private theorem cofactorSum2304 : moments 1048575 218 2304=(479662, 577977372, 606052571550699, 933260003801146854) := by
  rw [show 2304=2048+256 from rfl,moments_add,cofactorSum2048,cofactorChunk2048]
  decide +kernel
private theorem cofactorChunk2304 : (∑ d∈Finset.range 256,momentsAt 1048575 218 (2304+d))=(55936, 136008320, 142614918060928, 347088329284429184) := by decide +kernel
private theorem cofactorSum2560 : moments 1048575 218 2560=(535598, 713985692, 748667489611627, 1280348333085576038) := by
  rw [show 2560=2304+256 from rfl,moments_add,cofactorSum2304,cofactorChunk2304]
  decide +kernel
private theorem cofactorChunk2560 : (∑ d∈Finset.range 256,momentsAt 1048575 218 (2560+d))=(55936, 150327936, 157630109408128, 423951057873773952) := by decide +kernel
private theorem cofactorSum2816 : moments 1048575 218 2816=(591534, 864313628, 906297599019755, 1704299390959349990) := by
  rw [show 2816=2560+256 from rfl,moments_add,cofactorSum2560,cofactorChunk2560]
  decide +kernel
private theorem cofactorChunk2816 : (∑ d∈Finset.range 256,momentsAt 1048575 218 (2816+d))=(55936, 164647552, 172645300755328, 508501564432885120) := by decide +kernel
private theorem cofactorSum3072 : moments 1048575 218 3072=(647470, 1028961180, 1078942899775083, 2212800955392235110) := by
  rw [show 3072=2816+256 from rfl,moments_add,cofactorSum2816,cofactorChunk2816]
  decide +kernel
private theorem cofactorChunk3072 : (∑ d∈Finset.range 256,momentsAt 1048575 218 (3072+d))=(55936, 178967168, 187660492102528, 600739848961762688) := by decide +kernel
private theorem cofactorSum3328 : moments 1048575 218 3328=(703406, 1207928348, 1266603391877611, 2813540804353997798) := by
  rw [show 3328=3072+256 from rfl,moments_add,cofactorSum3072,cofactorChunk3072]
  decide +kernel
private theorem cofactorChunk3328 : (∑ d∈Finset.range 256,momentsAt 1048575 218 (3328+d))=(55936, 193286784, 202675683449728, 700665911460406656) := by decide +kernel
private theorem cofactorSum3584 : moments 1048575 218 3584=(759342, 1401215132, 1469279075327339, 3514206715814404454) := by
  rw [show 3584=3328+256 from rfl,moments_add,cofactorSum3328,cofactorChunk3328]
  decide +kernel
private theorem cofactorChunk3584 : (∑ d∈Finset.range 256,momentsAt 1048575 218 (3584+d))=(55936, 207606400, 217690874796928, 808279751928817024) := by decide +kernel
private theorem cofactorSum3840 : moments 1048575 218 3840=(815278, 1608821532, 1686969950124267, 4322486467743221478) := by
  rw [show 3840=3584+256 from rfl,moments_add,cofactorSum3584,cofactorChunk3584]
  decide +kernel
private theorem cofactorChunk3840 : (∑ d∈Finset.range 256,momentsAt 1048575 218 (3840+d))=(55936, 221926016, 232706066144128, 923581370366993792) := by decide +kernel
private theorem cofactorSum4096 : moments 1048575 218 4096=(871214, 1830747548, 1919676016268395, 5246067838110215270) := by
  rw [show 4096=3840+256 from rfl,moments_add,cofactorSum3840,cofactorChunk3840]
  decide +kernel
private theorem cofactorChunk4096 : (∑ d∈Finset.range 256,momentsAt 1048575 218 (4096+d))=(55936, 236245632, 247721257491328, 1046570766774936960) := by decide +kernel
private theorem cofactorSum4352 : moments 1048575 218 4352=(927150, 2066993180, 2167397273759723, 6292638604885152230) := by
  rw [show 4352=4096+256 from rfl,moments_add,cofactorSum4096,cofactorChunk4096]
  decide +kernel
private theorem cofactorChunk4352 : (∑ d∈Finset.range 256,momentsAt 1048575 218 (4352+d))=(55936, 250565248, 262736448838528, 1177247941152646528) := by decide +kernel
private theorem cofactorSum4608 : moments 1048575 218 4608=(983086, 2317558428, 2430133722598251, 7469886546037798758) := by
  rw [show 4608=4352+256 from rfl,moments_add,cofactorSum4352,cofactorChunk4352]
  decide +kernel
private theorem cofactorChunk4608 : (∑ d∈Finset.range 256,momentsAt 1048575 218 (4608+d))=(55936, 264884864, 277751640185728, 1315612893500122496) := by decide +kernel
private theorem cofactorSum4864 : moments 1048575 218 4864=(1039022, 2582443292, 2707885362783979, 8785499439537921254) := by
  rw [show 4864=4608+256 from rfl,moments_add,cofactorSum4608,cofactorChunk4608]
  decide +kernel
private theorem cofactorChunk4864 : (∑ d∈Finset.range 256,momentsAt 1048575 218 (4864+d))=(55936, 279204480, 292766831532928, 1461665623817364864) := by decide +kernel
private theorem cofactorSum5120 : moments 1048575 218 5120=(1094958, 2861647772, 3000652194316907, 10247165063355286118) := by
  rw [show 5120=4864+256 from rfl,moments_add,cofactorSum4864,cofactorChunk4864]
  decide +kernel
private theorem cofactorChunk5120 : (∑ d∈Finset.range 256,momentsAt 1048575 218 (5120+d))=(55936, 293524096, 307782022880128, 1615406132104373632) := by decide +kernel
private theorem cofactorSum5376 : moments 1048575 218 5376=(1150894, 3155171868, 3308434217197035, 11862571195459659750) := by
  rw [show 5376=5120+256 from rfl,moments_add,cofactorSum5120,cofactorChunk5120]
  decide +kernel
private theorem cofactorChunk5376 : (∑ d∈Finset.range 256,momentsAt 1048575 218 (5376+d))=(55936, 307843712, 322797214227328, 1776834418361148800) := by decide +kernel
private theorem cofactorSum5632 : moments 1048575 218 5632=(1206830, 3463015580, 3631231431424363, 13639405613820808550) := by
  rw [show 5632=5376+256 from rfl,moments_add,cofactorSum5376,cofactorChunk5376]
  decide +kernel
private theorem cofactorChunk5632 : (∑ d∈Finset.range 256,momentsAt 1048575 218 (5632+d))=(55936, 322163328, 337812405574528, 1945950482587690368) := by decide +kernel
private theorem cofactorSum5888 : moments 1048575 218 5888=(1262766, 3785178908, 3969043836998891, 15585356096408498918) := by
  rw [show 5888=5632+256 from rfl,moments_add,cofactorSum5632,cofactorChunk5632]
  decide +kernel
private theorem cofactorChunk5888 : (∑ d∈Finset.range 256,momentsAt 1048575 218 (5888+d))=(55936, 336482944, 352827596921728, 2122754324783998336) := by decide +kernel
private theorem cofactorSum6144 : moments 1048575 218 6144=(1318702, 4121661852, 4321871433920619, 17708110421192497254) := by
  rw [show 6144=5888+256 from rfl,moments_add,cofactorSum5888,cofactorChunk5888]
  decide +kernel
private theorem cofactorChunk6144 : (∑ d∈Finset.range 256,momentsAt 1048575 218 (6144+d))=(55936, 350802560, 367842788268928, 2307245944950072704) := by decide +kernel
private theorem cofactorSum6400 : moments 1048575 218 6400=(1374638, 4472464412, 4689714222189547, 20015356366142569958) := by
  rw [show 6400=6144+256 from rfl,moments_add,cofactorSum6144,cofactorChunk6144]
  decide +kernel
private theorem cofactorChunk6400 : (∑ d∈Finset.range 256,momentsAt 1048575 218 (6400+d))=(55936, 365122176, 382857979616128, 2499425343085913472) := by decide +kernel
private theorem cofactorSum6656 : moments 1048575 218 6656=(1430574, 4837586588, 5072572201805675, 22514781709228483430) := by
  rw [show 6656=6400+256 from rfl,moments_add,cofactorSum6400,cofactorChunk6400]
  decide +kernel
private theorem cofactorChunk6656 : (∑ d∈Finset.range 256,momentsAt 1048575 218 (6656+d))=(55936, 379441792, 397873170963328, 2699292519191520640) := by decide +kernel
private theorem cofactorSum6912 : moments 1048575 218 6912=(1486510, 5217028380, 5470445372769003, 25214074228420004070) := by
  rw [show 6912=6656+256 from rfl,moments_add,cofactorSum6656,cofactorChunk6656]
  decide +kernel
private theorem cofactorChunk6912 : (∑ d∈Finset.range 256,momentsAt 1048575 218 (6912+d))=(55936, 393761408, 412888362310528, 2906847473266894208) := by decide +kernel
private theorem cofactorSum7168 : moments 1048575 218 7168=(1542446, 5610789788, 5883333735079531, 28120921701686898278) := by
  rw [show 7168=6912+256 from rfl,moments_add,cofactorSum6912,cofactorChunk6912]
  decide +kernel
private theorem cofactorChunk7168 : (∑ d∈Finset.range 256,momentsAt 1048575 218 (7168+d))=(55936, 408081024, 427903553657728, 3122090205312034176) := by decide +kernel
private theorem cofactorSum7424 : moments 1048575 218 7424=(1598382, 6018870812, 6311237288737259, 31243011906998932454) := by
  rw [show 7424=7168+256 from rfl,moments_add,cofactorSum7168,cofactorChunk7168]
  decide +kernel
private theorem cofactorChunk7424 : (∑ d∈Finset.range 256,momentsAt 1048575 218 (7424+d))=(55936, 422400640, 442918745004928, 3345020715326940544) := by decide +kernel
private theorem cofactorSum7680 : moments 1048575 218 7680=(1654318, 6441271452, 6754156033742187, 34588032622325872998) := by
  rw [show 7680=7424+256 from rfl,moments_add,cofactorSum7424,cofactorChunk7424]
  decide +kernel
private theorem cofactorChunk7680 : (∑ d∈Finset.range 256,momentsAt 1048575 218 (7680+d))=(55936, 436720256, 457933936352128, 3575639003311613312) := by decide +kernel
private theorem cofactorSum7936 : moments 1048575 218 7936=(1710254, 6877991708, 7212089970094315, 38163671625637486310) := by
  rw [show 7936=7680+256 from rfl,moments_add,cofactorSum7680,cofactorChunk7680]
  decide +kernel
private theorem cofactorChunk7936 : (∑ d∈Finset.range 256,momentsAt 1048575 218 (7936+d))=(55936, 451039872, 472949127699328, 3813945069266052480) := by decide +kernel
private theorem cofactorSum8192 : moments 1048575 218 8192=(1766190, 7329031580, 7685039097793643, 41977616694903538790) := by
  rw [show 8192=7936+256 from rfl,moments_add,cofactorSum7936,cofactorChunk7936]
  decide +kernel
private theorem cofactorChunk8192 : (∑ d∈Finset.range 256,momentsAt 1048575 218 (8192+d))=(55936, 465359488, 487964319046528, 4059938913190258048) := by decide +kernel
private theorem cofactorSum8448 : moments 1048575 218 8448=(1822126, 7794391068, 8173003416840171, 46037555608093796838) := by
  rw [show 8448=8192+256 from rfl,moments_add,cofactorSum8192,cofactorChunk8192]
  decide +kernel
private theorem cofactorChunk8448 : (∑ d∈Finset.range 52,momentsAt 1048575 218 (8448+d))=(11362, 96275894, 100952494315426, 855423528683497670) := by decide +kernel
private theorem cofactorSum8500 : moments 1048575 218 8500=(1833488, 7890666962, 8273955911155597, 46892979136777294508) := by
  rw [show 8500=8448+52 from rfl,moments_add,cofactorSum8448,cofactorChunk8448]
  decide +kernel
private theorem cofactorMoments : moments 1048575 218 8500=(1833488, 7890666962, 8273955911155597, 46892979136777294508) := cofactorSum8500
private theorem local_998_199 : rankKerD 2998 218=1894695348 ∧ localMoment 2998 218=3925303611510 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_999_199 : rankKerD 2999 218=1895982040 ∧ localMoment 2999 218=3929232703255 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_1000_199 : rankKerD 3000 218=1897269169 ∧ localMoment 3000 218=3933164416126 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_1000_200 : rankKerD 3000 219=1905639040 ∧ localMoment 3000 219=3951166797795 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_1247_199 : rankKerD 4128 218=3627413053 ∧ localMoment 4128 218=10246778562110 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_1250_200 : rankKerD 4131 219=3648944344 ∧ localMoment 4131 219=10316134898065 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private def sourcePart (q : ℕ) (W : ℤ) : ℤ :=
  (W+1)*((300000000*(q:ℤ)+1)*1842867-q*7936094894)-
    ((300000000*(q:ℤ)+1)*8321590503023087-q*47190774880584561569)

private def cofactorPart (q H : ℕ) (W WF : ℤ) : ℤ :=
  (W-WF+2)*((300000000*(q:ℤ)-H+1)*1833488-q*7890666962)-
    ((300000000*(q:ℤ)-H+1)*8273955911155597-q*46892979136777294508)

/-- A lower bound on twice the exact quotient dimension surplus. -/
def margin (q H : ℕ) (WF n₀ n₁ n₃ : ℤ) : ℤ :=
  let W := 8889761999+2262*n₃
  sourcePart q W-cofactorPart q H W WF-
    2*groupedCost 3000 219 1131 q (300000000*q) H n₀ n₁ n₃

private theorem margin_affine (q H : ℕ)
    (lo : 5*q≤H) (hi : H≤106*q) (qp : 0<q) (WF n₀ n₁ n₃ : ℤ)
    (a : 0<margin q (5*q) WF n₀ n₁ n₃) (b : 0<margin q (106*q) WF n₀ n₁ n₃) :
    0<margin q H WF n₀ n₁ n₃ := by
  have eq : 101*(q:ℤ)*margin q H WF n₀ n₁ n₃=
      (106*(q:ℤ)-H)*margin q (5*q) WF n₀ n₁ n₃+
      ((H:ℤ)-5*q)*margin q (106*q) WF n₀ n₁ n₃ := by
    unfold margin sourcePart cofactorPart groupedCost localCost
    push_cast
    ring
  by_contra! fail
  have z0 : 0≤106*(q:ℤ)-H := by omega
  have z1 : 0≤(H:ℤ)-5*q := by omega
  have no := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤101*(q:ℤ)) fail
  rcases (show 0<106*(q:ℤ)-H ∨ 0<(H:ℤ)-5*q by omega) with h|h
  · have a' := mul_pos h a
    have b' := mul_nonneg z1 b.le
    omega
  · have a' := mul_nonneg z0 a.le
    have b' := mul_pos h b
    omega

private theorem high_weight_arith (q H wf c3 : ℕ) (hq : q = 1 ∨ q = 2)
    (hH : H ≤ 106 * q) (wcap : wf ≤ 5872020) (thirdLo : 12601 ≤ c3) :
    let W := weight 3000 1131 c3
    let T := 300000000 * q
    H ≤ T ∧ q * (219 + 2 * (3000 + 1131)) ≤ T - H + 1 ∧ wf ≤ W ∧
      wY * 8504 ≤ W ∧ wY * (8504 - 5) ≤ W - wf ∧
      q * 8504 ≤ T + 1 ∧ q * (8504 - 5) ≤ T - H + 1 ∧
      (W : ℤ) = 8889761999 + 2262 * (c3 : ℤ) := by
  dsimp only [weight, wY]
  have hpos : 1 ≤ 2 * (3000 * 1481627 + 1131 * c3) := by omega
  rcases hq with rfl | rfl <;> refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩ <;>
    (rw [Nat.cast_sub hpos]; push_cast; ring)

private theorem surplus_of_margin {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3)
    (hH : mixed q f.F≤106*q) (wcap : f.WF≤5872020) (thirdLo : 12601 ≤ (three f).card)
    (positive : 0<margin q (mixed q f.F) f.WF (count f.k 0) (count f.k 1) (count f.k 3)) :
    Surplus f 3000 219 1131 8504 (300000000*q) := by
  let W := weight 3000 1131 (three f).card
  let H := mixed q f.F
  let T := 300000000*q
  have h3 : (three f).card = count f.k 3 := by
    unfold three count
    congr 1
  obtain ⟨ht, loc, hw, sw, cw, st, ct, wc0⟩ := high_weight_arith q H f.WF (three f).card hq hH wcap thirdLo
  have hw' : f.WF ≤ W := hw
  have ht' : H ≤ T := ht
  have wc : (W:ℤ)=8889761999+2262*(count f.k 3:ℤ) := by
    rw [← h3]
    exact wc0
  have se := dimension_eq_moments 1048575 W 219 q T 8504 1 (by decide) (by decide) sw st
  have ce := dimension_eq_moments 1048575 (W-f.WF) 218 q (T-H) 8499 2 (by decide) (by decide) cw ct
  dsimp only at se ce
  rw [sourceMoments] at se
  rw [cofactorMoments] at ce
  dsimp only at se ce
  zify [hw',ht'] at se ce
  have sl : (linearDimension wY W 219 q T 8504 1:ℤ)=sourcePart q W := by
    unfold sourcePart
    change (linearDimension 1048575 W 219 q (300000000*q) 8504 1:ℤ) = _
    dsimp only [T] at se
    push_cast at se
    linear_combination se
  have cl : (linearDimension wY (W-f.WF) 218 q (T-H) 8499 2:ℤ)=cofactorPart q H W f.WF := by
    unfold cofactorPart
    change (linearDimension 1048575 (W-f.WF) 218 q (300000000*q - H) 8499 2:ℤ) = _
    dsimp only [T] at ce
    push_cast at ce
    linear_combination ce
  apply surplus_of_linear f 3000 219 1131 8504 T kcap ht loc sw cw
  dsimp only
  rw [sl,cl,wc]
  unfold margin at positive
  linarith only [positive]

attribute [local irreducible] rankKerD localMoment

private theorem encoded (q : ℕ) (hq : q=1 ∨ q=2) (upper : Bool) (WF n₀ n₁ n₃ : ℤ) :
    margin q ((if upper then 106 else 5)*q) WF n₀ n₁ n₃=
      if q=1 then
        if upper=false then -3047603297909915182188+550038501999086*WF+1544276857800200*n₀+772007331522974*n₁+12017637929486*n₃
        else -3047595380745787936189+550038316816798*WF+1544276337888358*n₀+772007071611190*n₁+12086511288532*n₃
      else
        if upper=false then -6095206585661143331030+1100077002164684*WF+3088553710452758*n₀+1544014660472564*n₁+24035275818872*n₃
        else -6095190751332888839032+1100076631800108*WF+3088552670629074*n₀+1544014140648996*n₁+24173022536964*n₃
    := by
  rcases hq with rfl|rfl <;> cases upper <;>
    norm_num [margin,sourcePart,cofactorPart,groupedCost,localCost,
      local_998_199.1, local_998_199.2, local_999_199.1, local_999_199.2, local_1000_199.1, local_1000_199.2, local_1000_200.1, local_1000_200.2, local_1247_199.1, local_1247_199.2, local_1250_200.1, local_1250_200.2] <;> ring

private def witness (q : ℕ) : B6407IntFarkas.CapWitness :=
  if q=1 then ⟨true,29,5036203194,127,3727,429325,296689610,5068970922,0,0⟩ else ⟨true,29,2528054568,253,3742,429310,296699903,5068970922,0,0⟩

theorem price (q : ℕ) (hq : q=1 ∨ q=2) :
    B6410CapSound.allowance 3000 9380 9993919877 4592649 q (300023214*q) (100000000000000000*q) (witness q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel

private theorem pay {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3) (hH : mixed q f.F≤106*q)
    (wcap : f.WF≤5872020) (thirdLo : 12601 ≤ (three f).card) (ncap : (three f).card≤21142)
    (positive : 0<margin q (mixed q f.F) f.WF (count f.k 0) (count f.k 1) (count f.k 3))
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481627≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,three f⊆Az z)
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)≤20971) :
    S.card≤100000000000000000*q := by
  have wt : weight 3000 1131 (three f).card+219*(f.WF-(wY-1))≤9993919877 := by
    unfold weight
    norm_num [wY]
    omega
  have ht : 300000000*q+219*mixed q f.F≤300023214*q := by omega
  exact labels_of_surplus hq f 3000 219 1131 8504 (300000000*q) 9993919877 (300023214*q) 20971 (100000000000000000*q) (witness q)
    (by decide) (by decide) (hH.trans (Nat.mul_le_mul_right q (by decide))) kcap
    (surplus_of_margin hq f kcap hH wcap thirdLo positive) wt ht (price q hq) S P Az deg van many agree bad forced gap

/-- The order-three-boosted ticket removes the high-weight part of the native shell. -/
theorem labels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3)
    (hlo : 5*q≤mixed q f.F) (hhi : mixed q f.F≤106*q)
    (ncap : (three f).card≤21142) (thirdLo : 12601 ≤ (three f).card) (low : 5540541≤f.WF) (high : f.WF≤5872020)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481627≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,three f⊆Az z)
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)≤20971) :
    S.card≤100000000000000000*q := by
  have fp (upper : Bool) :
      0<margin q ((if upper then 106 else 5)*q) f.WF (count f.k 0) (count f.k 1) (count f.k 3) := by
    rw [encoded q hq upper]
    have wl : (5540541:ℤ)≤f.WF := by exact_mod_cast low
    have h3 : (three f).card = count f.k 3 := by
      unfold three count
      congr 1
    have n3 : (count f.k 3:ℤ)≤21142 := by exact_mod_cast (h3 ▸ ncap)
    have n3lo : (12601 : ℤ) ≤ (count f.k 3 : ℤ) := by exact_mod_cast (h3 ▸ thirdLo)
    have n0 : 0≤(count f.k 0:ℤ) := by positivity
    have n1 : 0≤(count f.k 1:ℤ) := by positivity
    rcases hq with rfl|rfl <;> cases upper <;>
      simp only [ite_true, ite_false, show (2:ℕ) ≠ 1 by decide, show (true = false) ↔ False by decide] <;>
      linarith only [wl,n3,n0,n1,n3lo]
  exact pay hq f kcap hhi high thirdLo ncap
    (margin_affine q _ hlo hhi (by omega) _ _ _ _ (fp false) (fp true))
    S P Az deg van many agree bad forced gap

/-- Scalar list bound for the high-weight native shell (`5540541 ≤ f.WF ≤ 5872020`). -/
theorem scalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = B6401FactorBound.cLiftZ F₀)
    (kcap : ∀ i, f.k i ≤ 3)
    (hlo : 5 * 1 ≤ mixed 1 f.F) (hhi : mixed 1 f.F ≤ 106 * 1)
    (ncap : (three f).card ≤ 21142) (thirdLo : 12601 ≤ (three f).card) (low : 5540541 ≤ f.WF) (high : f.WF ≤ 5872020)
    (S : Finset (K[X]))
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481627 ≤ (Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i).card)
    (forced : ∀ P ∈ S, three f ⊆ Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i) :
    S.card ≤ 9380 := by
  classical
  have fp (upper : Bool) :
      0 < margin 1 ((if upper then 106 else 5) * 1) f.WF (count f.k 0) (count f.k 1) (count f.k 3) := by
    rw [encoded 1 (Or.inl rfl) upper]
    have wl : (5540541 : ℤ) ≤ f.WF := by exact_mod_cast low
    have h3 : (three f).card = count f.k 3 := by unfold three count; congr 1
    have n3 : (count f.k 3 : ℤ) ≤ 21142 := by exact_mod_cast (h3 ▸ ncap)
    have n3lo : (12601 : ℤ) ≤ (count f.k 3 : ℤ) := by exact_mod_cast (h3 ▸ thirdLo)
    have n0 : 0 ≤ (count f.k 0 : ℤ) := by positivity
    have n1 : 0 ≤ (count f.k 1 : ℤ) := by positivity
    cases upper <;> simp only [ite_true, ite_false, show (true = false) ↔ False by decide] <;>
      linarith only [wl, n3, n0, n1, n3lo]
  have surp : Surplus f 3000 219 1131 8504 (300000000 * 1) :=
    surplus_of_margin (Or.inl rfl) f kcap hhi high thirdLo (margin_affine 1 _ hlo hhi (by decide) _ _ _ _ (fp false) (fp true))
  let H := mixed 1 f.F
  let W := weight 3000 1131 (three f).card
  have hT : H ≤ 300000000 * 1 := hhi.trans (by decide)
  have budget := surp
  unfold Surplus at budget
  rw [← f.fw] at budget
  obtain ⟨Q, E, qn, qd, exc, zcap, _, _, roots⟩ := B6407MixedTotal.regular_capture_cleared
    (R := Fin 0) (w := wY) (W := W) (WF := f.WF) (s := 219) (q := 1) (T := 300000000 * 1) (H := H) (J := 8504)
    (by decide) (by decide) hT BinaryIRSProfile.domain (B6407HybridP64.linePow u (fun _ => 0) 1)
    (B6407HybridP64.linePow_natDegree_le u (fun _ => 0) 1) f.k (depth f 3000 1131) (fun _ => 0)
    Fin.elim0 (fun _ => 0) (fun _ h => (h rfl).elim) ∅ (three f) 3000 0 1131 1481627 (by decide) (by decide)
    (fun _ h => (Finset.notMem_empty _ h).elim)
    (fun i => by simp [depth]) (fun i => by simp) (by simp [W, weight])
    f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
    (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
    (fun r => r.elim0) (fun r => r.elim0) (by simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] using budget)
  simp only [Fintype.card_fin, zero_mul] at exc
  have emp : E = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero exc)
  have ht : 300000000 * 1 + 219 * H ≤ 300023214 := by omega
  have hroom : (∅ : Finset K).card + 300023214 < Fintype.card K := by
    rw [Finset.card_empty, zero_add, BF64.card_ext3]; decide
  exact ((B6402ScalarEquation.count Q qn 300023214 (fun j a => (zcap j a).trans ht) ∅ hroom S fun z _ P hP => by
    have hvan : evalContact (evalZContact f.F z) P = 0 := by
      rw [lift, B6401FactorBound.evalZContact_cLiftZ]; exact onF P hP
    exact roots z (by simp [emp]) P (Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i)
      (deg P hP) hvan (fun i => by rw [B6407HybridP64.eval_linePow]; simp) (many P hP) (forced P hP)).trans qd).trans (by decide)

end ProximityPrize.SubmissionBinaryLower.R3HighThird6416
