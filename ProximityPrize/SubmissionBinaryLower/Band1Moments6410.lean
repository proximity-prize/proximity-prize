import ProximityPrize.SubmissionBinaryLower.H16TotalMomentReceipts6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6410Band1Moments
open B6407TotalDegree
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2500000

private theorem moments_add (w s a b : ℕ) :
    moments w s (a+b)=moments w s a+∑ d∈Finset.range b,momentsAt w s (a+d) := by
  unfold moments
  rw [Finset.sum_range_add]

private theorem chunk_700_0 : (∑ d ∈ Finset.range 256, momentsAt 1048575 700 (0+d)) = (32896, 5592320, 5863964147840, 1122949134311360) := by decide +kernel
private theorem chunk_700_256 : (∑ d ∈ Finset.range 256, momentsAt 1048575 700 (256+d)) = (98432, 39146752, 41048285905024, 16867898760961984) := by decide +kernel
private theorem chunk_700_512 : (∑ d ∈ Finset.range 256, momentsAt 1048575 700 (512+d)) = (161656, 104533550, 109611215734236, 71782007990939031) := by decide +kernel
private theorem chunk_700_768 : (∑ d ∈ Finset.range 256, momentsAt 1048575 700 (768+d)) = (179328, 160588160, 168388667152000, 151818918549798400) := by decide +kernel
private theorem chunk_700_1024 : (∑ d ∈ Finset.range 256, momentsAt 1048575 700 (1024+d)) = (179328, 206496128, 216526614697600, 250357246759616000) := by decide +kernel
private theorem chunk_700_1280 : (∑ d ∈ Finset.range 256, momentsAt 1048575 700 (1280+d)) = (179328, 252404096, 264664562243200, 373542204112780800) := by decide +kernel
private theorem chunk_700_1536 : (∑ d ∈ Finset.range 256, momentsAt 1048575 700 (1536+d)) = (179328, 298312064, 312802509788800, 521373790609292800) := by decide +kernel
private theorem chunk_700_1792 : (∑ d ∈ Finset.range 256, momentsAt 1048575 700 (1792+d)) = (179328, 344220032, 360940457334400, 693852006249152000) := by decide +kernel
private theorem chunk_700_2048 : (∑ d ∈ Finset.range 256, momentsAt 1048575 700 (2048+d)) = (179328, 390128000, 409078404880000, 890976851032358400) := by decide +kernel
private theorem chunk_700_2304 : (∑ d ∈ Finset.range 256, momentsAt 1048575 700 (2304+d)) = (179328, 436035968, 457216352425600, 1112748324958912000) := by decide +kernel
private theorem chunk_700_2560 : (∑ d ∈ Finset.range 256, momentsAt 1048575 700 (2560+d)) = (179328, 481943936, 505354299971200, 1359166428028812800) := by decide +kernel
private theorem chunk_700_2816 : (∑ d ∈ Finset.range 256, momentsAt 1048575 700 (2816+d)) = (179328, 527851904, 553492247516800, 1630231160242060800) := by decide +kernel
private theorem chunk_700_3072 : (∑ d ∈ Finset.range 256, momentsAt 1048575 700 (3072+d)) = (179328, 573759872, 601630195062400, 1925942521598656000) := by decide +kernel
private theorem chunk_700_3328 : (∑ d ∈ Finset.range 256, momentsAt 1048575 700 (3328+d)) = (179328, 619667840, 649768142608000, 2246300512098598400) := by decide +kernel
private theorem chunk_700_3584 : (∑ d ∈ Finset.range 256, momentsAt 1048575 700 (3584+d)) = (179328, 665575808, 697906090153600, 2591305131741888000) := by decide +kernel
private theorem chunk_700_3840 : (∑ d ∈ Finset.range 256, momentsAt 1048575 700 (3840+d)) = (179328, 711483776, 746044037699200, 2960956380528524800) := by decide +kernel
private theorem chunk_700_4096 : (∑ d ∈ Finset.range 256, momentsAt 1048575 700 (4096+d)) = (179328, 757391744, 794181985244800, 3355254258458508800) := by decide +kernel
private theorem chunk_700_4352 : (∑ d ∈ Finset.range 256, momentsAt 1048575 700 (4352+d)) = (179328, 803299712, 842319932790400, 3774198765531840000) := by decide +kernel
private theorem chunk_700_4608 : (∑ d ∈ Finset.range 256, momentsAt 1048575 700 (4608+d)) = (179328, 849207680, 890457880336000, 4217789901748518400) := by decide +kernel
private theorem chunk_700_4864 : (∑ d ∈ Finset.range 256, momentsAt 1048575 700 (4864+d)) = (179328, 895115648, 938595827881600, 4686027667108544000) := by decide +kernel
private theorem chunk_700_5120 : (∑ d ∈ Finset.range 256, momentsAt 1048575 700 (5120+d)) = (179328, 941023616, 986733775427200, 5178912061611916800) := by decide +kernel
private theorem chunk_700_5376 : (∑ d ∈ Finset.range 256, momentsAt 1048575 700 (5376+d)) = (179328, 986931584, 1034871722972800, 5696443085258636800) := by decide +kernel
private theorem chunk_700_5632 : (∑ d ∈ Finset.range 256, momentsAt 1048575 700 (5632+d)) = (179328, 1032839552, 1083009670518400, 6238620738048704000) := by decide +kernel
private theorem chunk_700_5888 : (∑ d ∈ Finset.range 256, momentsAt 1048575 700 (5888+d)) = (179328, 1078747520, 1131147618064000, 6805445019982118400) := by decide +kernel
private theorem chunk_700_6144 : (∑ d ∈ Finset.range 256, momentsAt 1048575 700 (6144+d)) = (179328, 1124655488, 1179285565609600, 7396915931058880000) := by decide +kernel
private theorem chunk_700_6400 : (∑ d ∈ Finset.range 256, momentsAt 1048575 700 (6400+d)) = (179328, 1170563456, 1227423513155200, 8013033471278988800) := by decide +kernel
private theorem chunk_700_6656 : (∑ d ∈ Finset.range 256, momentsAt 1048575 700 (6656+d)) = (179328, 1216471424, 1275561460700800, 8653797640642444800) := by decide +kernel
private theorem chunk_700_6912 : (∑ d ∈ Finset.range 256, momentsAt 1048575 700 (6912+d)) = (179328, 1262379392, 1323699408246400, 9319208439149248000) := by decide +kernel
private theorem chunk_700_7168 : (∑ d ∈ Finset.range 256, momentsAt 1048575 700 (7168+d)) = (179328, 1308287360, 1371837355792000, 10009265866799398400) := by decide +kernel
private theorem chunk_700_7424 : (∑ d ∈ Finset.range 256, momentsAt 1048575 700 (7424+d)) = (179328, 1354195328, 1419975303337600, 10723969923592896000) := by decide +kernel
private theorem chunk_700_7680 : (∑ d ∈ Finset.range 256, momentsAt 1048575 700 (7680+d)) = (179328, 1400103296, 1468113250883200, 11463320609529740800) := by decide +kernel
private theorem chunk_700_7936 : (∑ d ∈ Finset.range 256, momentsAt 1048575 700 (7936+d)) = (179328, 1446011264, 1516251198428800, 12227317924609932800) := by decide +kernel
private theorem chunk_700_8192 : (∑ d ∈ Finset.range 256, momentsAt 1048575 700 (8192+d)) = (179328, 1491919232, 1564389145974400, 13015961868833472000) := by decide +kernel
private theorem chunk_700_8448 : (∑ d ∈ Finset.range 233, momentsAt 1048575 700 (8448+d)) = (163217, 1397790388, 1465687999011750, 12552926289462746400) := by decide +kernel

private theorem prefix_700_256 : moments 1048575 700 256 = (32896, 5592320, 5863964147840, 1122949134311360) := by
  simpa [moments] using chunk_700_0

private theorem prefix_700_512 : moments 1048575 700 512 = (131328, 44739072, 46912250052864, 17990847895273344) := by
  calc
    _ = moments 1048575 700 256 + ∑ d ∈ Finset.range 256, momentsAt 1048575 700 (256+d) := moments_add _ _ 256 256
    _ = _ := by rw [prefix_700_256, chunk_700_256]; rfl

private theorem prefix_700_768 : moments 1048575 700 768 = (292984, 149272622, 156523465787100, 89772855886212375) := by
  calc
    _ = moments 1048575 700 512 + ∑ d ∈ Finset.range 256, momentsAt 1048575 700 (512+d) := moments_add _ _ 512 256
    _ = _ := by rw [prefix_700_512, chunk_700_512]; rfl

private theorem prefix_700_1024 : moments 1048575 700 1024 = (472312, 309860782, 324912132939100, 241591774436010775) := by
  calc
    _ = moments 1048575 700 768 + ∑ d ∈ Finset.range 256, momentsAt 1048575 700 (768+d) := moments_add _ _ 768 256
    _ = _ := by rw [prefix_700_768, chunk_700_768]; rfl

private theorem prefix_700_1280 : moments 1048575 700 1280 = (651640, 516356910, 541438747636700, 491949021195626775) := by
  calc
    _ = moments 1048575 700 1024 + ∑ d ∈ Finset.range 256, momentsAt 1048575 700 (1024+d) := moments_add _ _ 1024 256
    _ = _ := by rw [prefix_700_1024, chunk_700_1024]; rfl

private theorem prefix_700_1536 : moments 1048575 700 1536 = (830968, 768761006, 806103309879900, 865491225308407575) := by
  calc
    _ = moments 1048575 700 1280 + ∑ d ∈ Finset.range 256, momentsAt 1048575 700 (1280+d) := moments_add _ _ 1280 256
    _ = _ := by rw [prefix_700_1280, chunk_700_1280]; rfl

private theorem prefix_700_1792 : moments 1048575 700 1792 = (1010296, 1067073070, 1118905819668700, 1386865015917700375) := by
  calc
    _ = moments 1048575 700 1536 + ∑ d ∈ Finset.range 256, momentsAt 1048575 700 (1536+d) := moments_add _ _ 1536 256
    _ = _ := by rw [prefix_700_1536, chunk_700_1536]; rfl

private theorem prefix_700_2048 : moments 1048575 700 2048 = (1189624, 1411293102, 1479846277003100, 2080717022166852375) := by
  calc
    _ = moments 1048575 700 1792 + ∑ d ∈ Finset.range 256, momentsAt 1048575 700 (1792+d) := moments_add _ _ 1792 256
    _ = _ := by rw [prefix_700_1792, chunk_700_1792]; rfl

private theorem prefix_700_2304 : moments 1048575 700 2304 = (1368952, 1801421102, 1888924681883100, 2971693873199210775) := by
  calc
    _ = moments 1048575 700 2048 + ∑ d ∈ Finset.range 256, momentsAt 1048575 700 (2048+d) := moments_add _ _ 2048 256
    _ = _ := by rw [prefix_700_2048, chunk_700_2048]; rfl

private theorem prefix_700_2560 : moments 1048575 700 2560 = (1548280, 2237457070, 2346141034308700, 4084442198158122775) := by
  calc
    _ = moments 1048575 700 2304 + ∑ d ∈ Finset.range 256, momentsAt 1048575 700 (2304+d) := moments_add _ _ 2304 256
    _ = _ := by rw [prefix_700_2304, chunk_700_2304]; rfl

private theorem prefix_700_2816 : moments 1048575 700 2816 = (1727608, 2719401006, 2851495334279900, 5443608626186935575) := by
  calc
    _ = moments 1048575 700 2560 + ∑ d ∈ Finset.range 256, momentsAt 1048575 700 (2560+d) := moments_add _ _ 2560 256
    _ = _ := by rw [prefix_700_2560, chunk_700_2560]; rfl

private theorem prefix_700_3072 : moments 1048575 700 3072 = (1906936, 3247252910, 3404987581796700, 7073839786428996375) := by
  calc
    _ = moments 1048575 700 2816 + ∑ d ∈ Finset.range 256, momentsAt 1048575 700 (2816+d) := moments_add _ _ 2816 256
    _ = _ := by rw [prefix_700_2816, chunk_700_2816]; rfl

private theorem prefix_700_3328 : moments 1048575 700 3328 = (2086264, 3821012782, 4006617776859100, 8999782308027652375) := by
  calc
    _ = moments 1048575 700 3072 + ∑ d ∈ Finset.range 256, momentsAt 1048575 700 (3072+d) := moments_add _ _ 3072 256
    _ = _ := by rw [prefix_700_3072, chunk_700_3072]; rfl

private theorem prefix_700_3584 : moments 1048575 700 3584 = (2265592, 4440680622, 4656385919467100, 11246082820126250775) := by
  calc
    _ = moments 1048575 700 3328 + ∑ d ∈ Finset.range 256, momentsAt 1048575 700 (3328+d) := moments_add _ _ 3328 256
    _ = _ := by rw [prefix_700_3328, chunk_700_3328]; rfl

private theorem prefix_700_3840 : moments 1048575 700 3840 = (2444920, 5106256430, 5354292009620700, 13837387951868138775) := by
  calc
    _ = moments 1048575 700 3584 + ∑ d ∈ Finset.range 256, momentsAt 1048575 700 (3584+d) := moments_add _ _ 3584 256
    _ = _ := by rw [prefix_700_3584, chunk_700_3584]; rfl

private theorem prefix_700_4096 : moments 1048575 700 4096 = (2624248, 5817740206, 6100336047319900, 16798344332396663575) := by
  calc
    _ = moments 1048575 700 3840 + ∑ d ∈ Finset.range 256, momentsAt 1048575 700 (3840+d) := moments_add _ _ 3840 256
    _ = _ := by rw [prefix_700_3840, chunk_700_3840]; rfl

private theorem prefix_700_4352 : moments 1048575 700 4352 = (2803576, 6575131950, 6894518032564700, 20153598590855172375) := by
  calc
    _ = moments 1048575 700 4096 + ∑ d ∈ Finset.range 256, momentsAt 1048575 700 (4096+d) := moments_add _ _ 4096 256
    _ = _ := by rw [prefix_700_4096, chunk_700_4096]; rfl

private theorem prefix_700_4608 : moments 1048575 700 4608 = (2982904, 7378431662, 7736837965355100, 23927797356387012375) := by
  calc
    _ = moments 1048575 700 4352 + ∑ d ∈ Finset.range 256, momentsAt 1048575 700 (4352+d) := moments_add _ _ 4352 256
    _ = _ := by rw [prefix_700_4352, chunk_700_4352]; rfl

private theorem prefix_700_4864 : moments 1048575 700 4864 = (3162232, 8227639342, 8627295845691100, 28145587258135530775) := by
  calc
    _ = moments 1048575 700 4608 + ∑ d ∈ Finset.range 256, momentsAt 1048575 700 (4608+d) := moments_add _ _ 4608 256
    _ = _ := by rw [prefix_700_4608, chunk_700_4608]; rfl

private theorem prefix_700_5120 : moments 1048575 700 5120 = (3341560, 9122754990, 9565891673572700, 32831614925244074775) := by
  calc
    _ = moments 1048575 700 4864 + ∑ d ∈ Finset.range 256, momentsAt 1048575 700 (4864+d) := moments_add _ _ 4864 256
    _ = _ := by rw [prefix_700_4864, chunk_700_4864]; rfl

private theorem prefix_700_5376 : moments 1048575 700 5376 = (3520888, 10063778606, 10552625448999900, 38010526986855991575) := by
  calc
    _ = moments 1048575 700 5120 + ∑ d ∈ Finset.range 256, momentsAt 1048575 700 (5120+d) := moments_add _ _ 5120 256
    _ = _ := by rw [prefix_700_5120, chunk_700_5120]; rfl

private theorem prefix_700_5632 : moments 1048575 700 5632 = (3700216, 11050710190, 11587497171972700, 43706970072114628375) := by
  calc
    _ = moments 1048575 700 5376 + ∑ d ∈ Finset.range 256, momentsAt 1048575 700 (5376+d) := moments_add _ _ 5376 256
    _ = _ := by rw [prefix_700_5376, chunk_700_5376]; rfl

private theorem prefix_700_5888 : moments 1048575 700 5888 = (3879544, 12083549742, 12670506842491100, 49945590810163332375) := by
  calc
    _ = moments 1048575 700 5632 + ∑ d ∈ Finset.range 256, momentsAt 1048575 700 (5632+d) := moments_add _ _ 5632 256
    _ = _ := by rw [prefix_700_5632, chunk_700_5632]; rfl

private theorem prefix_700_6144 : moments 1048575 700 6144 = (4058872, 13162297262, 13801654460555100, 56751035830145450775) := by
  calc
    _ = moments 1048575 700 5888 + ∑ d ∈ Finset.range 256, momentsAt 1048575 700 (5888+d) := moments_add _ _ 5888 256
    _ = _ := by rw [prefix_700_5888, chunk_700_5888]; rfl

private theorem prefix_700_6400 : moments 1048575 700 6400 = (4238200, 14286952750, 14980940026164700, 64147951761204330775) := by
  calc
    _ = moments 1048575 700 6144 + ∑ d ∈ Finset.range 256, momentsAt 1048575 700 (6144+d) := moments_add _ _ 6144 256
    _ = _ := by rw [prefix_700_6144, chunk_700_6144]; rfl

private theorem prefix_700_6656 : moments 1048575 700 6656 = (4417528, 15457516206, 16208363539319900, 72160985232483319575) := by
  calc
    _ = moments 1048575 700 6400 + ∑ d ∈ Finset.range 256, momentsAt 1048575 700 (6400+d) := moments_add _ _ 6400 256
    _ = _ := by rw [prefix_700_6400, chunk_700_6400]; rfl

private theorem prefix_700_6912 : moments 1048575 700 6912 = (4596856, 16673987630, 17483925000020700, 80814782873125764375) := by
  calc
    _ = moments 1048575 700 6656 + ∑ d ∈ Finset.range 256, momentsAt 1048575 700 (6656+d) := moments_add _ _ 6656 256
    _ = _ := by rw [prefix_700_6656, chunk_700_6656]; rfl

private theorem prefix_700_7168 : moments 1048575 700 7168 = (4776184, 17936367022, 18807624408267100, 90133991312275012375) := by
  calc
    _ = moments 1048575 700 6912 + ∑ d ∈ Finset.range 256, momentsAt 1048575 700 (6912+d) := moments_add _ _ 6912 256
    _ = _ := by rw [prefix_700_6912, chunk_700_6912]; rfl

private theorem prefix_700_7424 : moments 1048575 700 7424 = (4955512, 19244654382, 20179461764059100, 100143257179074410775) := by
  calc
    _ = moments 1048575 700 7168 + ∑ d ∈ Finset.range 256, momentsAt 1048575 700 (7168+d) := moments_add _ _ 7168 256
    _ = _ := by rw [prefix_700_7168, chunk_700_7168]; rfl

private theorem prefix_700_7680 : moments 1048575 700 7680 = (5134840, 20598849710, 21599437067396700, 110867227102667306775) := by
  calc
    _ = moments 1048575 700 7424 + ∑ d ∈ Finset.range 256, momentsAt 1048575 700 (7424+d) := moments_add _ _ 7424 256
    _ = _ := by rw [prefix_700_7424, chunk_700_7424]; rfl

private theorem prefix_700_7936 : moments 1048575 700 7936 = (5314168, 21998953006, 23067550318279900, 122330547712197047575) := by
  calc
    _ = moments 1048575 700 7680 + ∑ d ∈ Finset.range 256, momentsAt 1048575 700 (7680+d) := moments_add _ _ 7680 256
    _ = _ := by rw [prefix_700_7680, chunk_700_7680]; rfl

private theorem prefix_700_8192 : moments 1048575 700 8192 = (5493496, 23444964270, 24583801516708700, 134557865636806980375) := by
  calc
    _ = moments 1048575 700 7936 + ∑ d ∈ Finset.range 256, momentsAt 1048575 700 (7936+d) := moments_add _ _ 7936 256
    _ = _ := by rw [prefix_700_7936, chunk_700_7936]; rfl

private theorem prefix_700_8448 : moments 1048575 700 8448 = (5672824, 24936883502, 26148190662683100, 147573827505640452375) := by
  calc
    _ = moments 1048575 700 8192 + ∑ d ∈ Finset.range 256, momentsAt 1048575 700 (8192+d) := moments_add _ _ 8192 256
    _ = _ := by rw [prefix_700_8192, chunk_700_8192]; rfl

theorem source_moments : moments 1048575 700 8681 = (5836041, 26334673890, 27613878661694850, 160126753795103198775) := by
  calc
    _ = moments 1048575 700 8448 + ∑ d ∈ Finset.range 233, momentsAt 1048575 700 (8448+d) := moments_add _ _ 8448 233
    _ = _ := by rw [prefix_700_8448, chunk_700_8448]; rfl

private theorem chunk_699_0 : (∑ d ∈ Finset.range 256, momentsAt 1048575 699 (0+d)) = (32896, 5592320, 5863964147840, 1122949134311360) := by decide +kernel
private theorem chunk_699_256 : (∑ d ∈ Finset.range 256, momentsAt 1048575 699 (256+d)) = (98432, 39146752, 41048285905024, 16867898760961984) := by decide +kernel
private theorem chunk_699_512 : (∑ d ∈ Finset.range 256, momentsAt 1048575 699 (512+d)) = (161588, 104483706, 109558950609502, 71743670202815509) := by decide +kernel
private theorem chunk_699_768 : (∑ d ∈ Finset.range 256, momentsAt 1048575 699 (768+d)) = (179072, 160359040, 168148417827072, 151602429479360640) := by decide +kernel
private theorem chunk_699_1024 : (∑ d ∈ Finset.range 256, momentsAt 1048575 699 (1024+d)) = (179072, 206201472, 216217645961472, 250000157819705472) := by decide +kernel
private theorem chunk_699_1280 : (∑ d ∈ Finset.range 256, momentsAt 1048575 699 (1280+d)) = (179072, 252043904, 264286874095872, 373009330964863104) := by decide +kernel
private theorem chunk_699_1536 : (∑ d ∈ Finset.range 256, momentsAt 1048575 699 (1536+d)) = (179072, 297886336, 312356102230272, 520629948914833536) := by decide +kernel
private theorem chunk_699_1792 : (∑ d ∈ Finset.range 256, momentsAt 1048575 699 (1792+d)) = (179072, 343728768, 360425330364672, 692862011669616768) := by decide +kernel
private theorem chunk_699_2048 : (∑ d ∈ Finset.range 256, momentsAt 1048575 699 (2048+d)) = (179072, 389571200, 408494558499072, 889705519229212800) := by decide +kernel
private theorem chunk_699_2304 : (∑ d ∈ Finset.range 256, momentsAt 1048575 699 (2304+d)) = (179072, 435413632, 456563786633472, 1111160471593621632) := by decide +kernel
private theorem chunk_699_2560 : (∑ d ∈ Finset.range 256, momentsAt 1048575 699 (2560+d)) = (179072, 481256064, 504633014767872, 1357226868762843264) := by decide +kernel
private theorem chunk_699_2816 : (∑ d ∈ Finset.range 256, momentsAt 1048575 699 (2816+d)) = (179072, 527098496, 552702242902272, 1627904710736877696) := by decide +kernel
private theorem chunk_699_3072 : (∑ d ∈ Finset.range 256, momentsAt 1048575 699 (3072+d)) = (179072, 572940928, 600771471036672, 1923193997515724928) := by decide +kernel
private theorem chunk_699_3328 : (∑ d ∈ Finset.range 256, momentsAt 1048575 699 (3328+d)) = (179072, 618783360, 648840699171072, 2243094729099384960) := by decide +kernel
private theorem chunk_699_3584 : (∑ d ∈ Finset.range 256, momentsAt 1048575 699 (3584+d)) = (179072, 664625792, 696909927305472, 2587606905487857792) := by decide +kernel
private theorem chunk_699_3840 : (∑ d ∈ Finset.range 256, momentsAt 1048575 699 (3840+d)) = (179072, 710468224, 744979155439872, 2956730526681143424) := by decide +kernel
private theorem chunk_699_4096 : (∑ d ∈ Finset.range 256, momentsAt 1048575 699 (4096+d)) = (179072, 756310656, 793048383574272, 3350465592679241856) := by decide +kernel
private theorem chunk_699_4352 : (∑ d ∈ Finset.range 256, momentsAt 1048575 699 (4352+d)) = (179072, 802153088, 841117611708672, 3768812103482153088) := by decide +kernel
private theorem chunk_699_4608 : (∑ d ∈ Finset.range 256, momentsAt 1048575 699 (4608+d)) = (179072, 847995520, 889186839843072, 4211770059089877120) := by decide +kernel
private theorem chunk_699_4864 : (∑ d ∈ Finset.range 256, momentsAt 1048575 699 (4864+d)) = (179072, 893837952, 937256067977472, 4679339459502413952) := by decide +kernel
private theorem chunk_699_5120 : (∑ d ∈ Finset.range 256, momentsAt 1048575 699 (5120+d)) = (179072, 939680384, 985325296111872, 5171520304719763584) := by decide +kernel
private theorem chunk_699_5376 : (∑ d ∈ Finset.range 256, momentsAt 1048575 699 (5376+d)) = (179072, 985522816, 1033394524246272, 5688312594741926016) := by decide +kernel
private theorem chunk_699_5632 : (∑ d ∈ Finset.range 256, momentsAt 1048575 699 (5632+d)) = (179072, 1031365248, 1081463752380672, 6229716329568901248) := by decide +kernel
private theorem chunk_699_5888 : (∑ d ∈ Finset.range 256, momentsAt 1048575 699 (5888+d)) = (179072, 1077207680, 1129532980515072, 6795731509200689280) := by decide +kernel
private theorem chunk_699_6144 : (∑ d ∈ Finset.range 256, momentsAt 1048575 699 (6144+d)) = (179072, 1123050112, 1177602208649472, 7386358133637290112) := by decide +kernel
private theorem chunk_699_6400 : (∑ d ∈ Finset.range 256, momentsAt 1048575 699 (6400+d)) = (179072, 1168892544, 1225671436783872, 8001596202878703744) := by decide +kernel
private theorem chunk_699_6656 : (∑ d ∈ Finset.range 256, momentsAt 1048575 699 (6656+d)) = (179072, 1214734976, 1273740664918272, 8641445716924930176) := by decide +kernel
private theorem chunk_699_6912 : (∑ d ∈ Finset.range 256, momentsAt 1048575 699 (6912+d)) = (179072, 1260577408, 1321809893052672, 9305906675775969408) := by decide +kernel
private theorem chunk_699_7168 : (∑ d ∈ Finset.range 256, momentsAt 1048575 699 (7168+d)) = (179072, 1306419840, 1369879121187072, 9994979079431821440) := by decide +kernel
private theorem chunk_699_7424 : (∑ d ∈ Finset.range 256, momentsAt 1048575 699 (7424+d)) = (179072, 1352262272, 1417948349321472, 10708662927892486272) := by decide +kernel
private theorem chunk_699_7680 : (∑ d ∈ Finset.range 256, momentsAt 1048575 699 (7680+d)) = (179072, 1398104704, 1466017577455872, 11446958221157963904) := by decide +kernel
private theorem chunk_699_7936 : (∑ d ∈ Finset.range 256, momentsAt 1048575 699 (7936+d)) = (179072, 1443947136, 1514086805590272, 12209864959228254336) := by decide +kernel
private theorem chunk_699_8192 : (∑ d ∈ Finset.range 256, momentsAt 1048575 699 (8192+d)) = (179072, 1489789568, 1562156033724672, 12997383142103357568) := by decide +kernel
private theorem chunk_699_8448 : (∑ d ∈ Finset.range 228, momentsAt 1048575 699 (8448+d)) = (159486, 1365439446, 1431765611388936, 12258786233177190246) := by decide +kernel

private theorem prefix_699_256 : moments 1048575 699 256 = (32896, 5592320, 5863964147840, 1122949134311360) := by
  simpa [moments] using chunk_699_0

private theorem prefix_699_512 : moments 1048575 699 512 = (131328, 44739072, 46912250052864, 17990847895273344) := by
  calc
    _ = moments 1048575 699 256 + ∑ d ∈ Finset.range 256, momentsAt 1048575 699 (256+d) := moments_add _ _ 256 256
    _ = _ := by rw [prefix_699_256, chunk_699_256]; rfl

private theorem prefix_699_768 : moments 1048575 699 768 = (292916, 149222778, 156471200662366, 89734518098088853) := by
  calc
    _ = moments 1048575 699 512 + ∑ d ∈ Finset.range 256, momentsAt 1048575 699 (512+d) := moments_add _ _ 512 256
    _ = _ := by rw [prefix_699_512, chunk_699_512]; rfl

private theorem prefix_699_1024 : moments 1048575 699 1024 = (471988, 309581818, 324619618489438, 241336947577449493) := by
  calc
    _ = moments 1048575 699 768 + ∑ d ∈ Finset.range 256, momentsAt 1048575 699 (768+d) := moments_add _ _ 768 256
    _ = _ := by rw [prefix_699_768, chunk_699_768]; rfl

private theorem prefix_699_1280 : moments 1048575 699 1280 = (651060, 515783290, 540837264450910, 491337105397154965) := by
  calc
    _ = moments 1048575 699 1024 + ∑ d ∈ Finset.range 256, momentsAt 1048575 699 (1024+d) := moments_add _ _ 1024 256
    _ = _ := by rw [prefix_699_1024, chunk_699_1024]; rfl

private theorem prefix_699_1536 : moments 1048575 699 1536 = (830132, 767827194, 805124138546782, 864346436362018069) := by
  calc
    _ = moments 1048575 699 1280 + ∑ d ∈ Finset.range 256, momentsAt 1048575 699 (1280+d) := moments_add _ _ 1280 256
    _ = _ := by rw [prefix_699_1280, chunk_699_1280]; rfl

private theorem prefix_699_1792 : moments 1048575 699 1792 = (1009204, 1065713530, 1117480240777054, 1384976385276851605) := by
  calc
    _ = moments 1048575 699 1536 + ∑ d ∈ Finset.range 256, momentsAt 1048575 699 (1536+d) := moments_add _ _ 1536 256
    _ = _ := by rw [prefix_699_1536, chunk_699_1536]; rfl

private theorem prefix_699_2048 : moments 1048575 699 2048 = (1188276, 1409442298, 1477905571141726, 2077838396946468373) := by
  calc
    _ = moments 1048575 699 1792 + ∑ d ∈ Finset.range 256, momentsAt 1048575 699 (1792+d) := moments_add _ _ 1792 256
    _ = _ := by rw [prefix_699_1792, chunk_699_1792]; rfl

private theorem prefix_699_2304 : moments 1048575 699 2304 = (1367348, 1799013498, 1886400129640798, 2967543916175681173) := by
  calc
    _ = moments 1048575 699 2048 + ∑ d ∈ Finset.range 256, momentsAt 1048575 699 (2048+d) := moments_add _ _ 2048 256
    _ = _ := by rw [prefix_699_2048, chunk_699_2048]; rfl

private theorem prefix_699_2560 : moments 1048575 699 2560 = (1546420, 2234427130, 2342963916274270, 4078704387769302805) := by
  calc
    _ = moments 1048575 699 2304 + ∑ d ∈ Finset.range 256, momentsAt 1048575 699 (2304+d) := moments_add _ _ 2304 256
    _ = _ := by rw [prefix_699_2304, chunk_699_2304]; rfl

private theorem prefix_699_2816 : moments 1048575 699 2816 = (1725492, 2715683194, 2847596931042142, 5435931256532146069) := by
  calc
    _ = moments 1048575 699 2560 + ∑ d ∈ Finset.range 256, momentsAt 1048575 699 (2560+d) := moments_add _ _ 2560 256
    _ = _ := by rw [prefix_699_2560, chunk_699_2560]; rfl

private theorem prefix_699_3072 : moments 1048575 699 3072 = (1904564, 3242781690, 3400299173944414, 7063835967269023765) := by
  calc
    _ = moments 1048575 699 2816 + ∑ d ∈ Finset.range 256, momentsAt 1048575 699 (2816+d) := moments_add _ _ 2816 256
    _ = _ := by rw [prefix_699_2816, chunk_699_2816]; rfl

private theorem prefix_699_3328 : moments 1048575 699 3328 = (2083636, 3815722618, 4001070644981086, 8987029964784748693) := by
  calc
    _ = moments 1048575 699 3072 + ∑ d ∈ Finset.range 256, momentsAt 1048575 699 (3072+d) := moments_add _ _ 3072 256
    _ = _ := by rw [prefix_699_3072, chunk_699_3072]; rfl

private theorem prefix_699_3584 : moments 1048575 699 3584 = (2262708, 4434505978, 4649911344152158, 11230124693884133653) := by
  calc
    _ = moments 1048575 699 3328 + ∑ d ∈ Finset.range 256, momentsAt 1048575 699 (3328+d) := moments_add _ _ 3328 256
    _ = _ := by rw [prefix_699_3328, chunk_699_3328]; rfl

private theorem prefix_699_3840 : moments 1048575 699 3840 = (2441780, 5099131770, 5346821271457630, 13817731599371991445) := by
  calc
    _ = moments 1048575 699 3584 + ∑ d ∈ Finset.range 256, momentsAt 1048575 699 (3584+d) := moments_add _ _ 3584 256
    _ = _ := by rw [prefix_699_3584, chunk_699_3584]; rfl

private theorem prefix_699_4096 : moments 1048575 699 4096 = (2620852, 5809599994, 6091800426897502, 16774462126053134869) := by
  calc
    _ = moments 1048575 699 3840 + ∑ d ∈ Finset.range 256, momentsAt 1048575 699 (3840+d) := moments_add _ _ 3840 256
    _ = _ := by rw [prefix_699_3840, chunk_699_3840]; rfl

private theorem prefix_699_4352 : moments 1048575 699 4352 = (2799924, 6565910650, 6884848810471774, 20124927718732376725) := by
  calc
    _ = moments 1048575 699 4096 + ∑ d ∈ Finset.range 256, momentsAt 1048575 699 (4096+d) := moments_add _ _ 4096 256
    _ = _ := by rw [prefix_699_4096, chunk_699_4096]; rfl

private theorem prefix_699_4608 : moments 1048575 699 4608 = (2978996, 7368063738, 7725966422180446, 23893739822214529813) := by
  calc
    _ = moments 1048575 699 4352 + ∑ d ∈ Finset.range 256, momentsAt 1048575 699 (4352+d) := moments_add _ _ 4352 256
    _ = _ := by rw [prefix_699_4352, chunk_699_4352]; rfl

private theorem prefix_699_4864 : moments 1048575 699 4864 = (3158068, 8216059258, 8615153262023518, 28105509881304406933) := by
  calc
    _ = moments 1048575 699 4608 + ∑ d ∈ Finset.range 256, momentsAt 1048575 699 (4608+d) := moments_add _ _ 4608 256
    _ = _ := by rw [prefix_699_4608, chunk_699_4608]; rfl

private theorem prefix_699_5120 : moments 1048575 699 5120 = (3337140, 9109897210, 9552409330000990, 32784849340806820885) := by
  calc
    _ = moments 1048575 699 4864 + ∑ d ∈ Finset.range 256, momentsAt 1048575 699 (4864+d) := moments_add _ _ 4864 256
    _ = _ := by rw [prefix_699_4864, chunk_699_4864]; rfl

private theorem prefix_699_5376 : moments 1048575 699 5376 = (3516212, 10049577594, 10537734626112862, 37956369645526584469) := by
  calc
    _ = moments 1048575 699 5120 + ∑ d ∈ Finset.range 256, momentsAt 1048575 699 (5120+d) := moments_add _ _ 5120 256
    _ = _ := by rw [prefix_699_5120, chunk_699_5120]; rfl

private theorem prefix_699_5632 : moments 1048575 699 5632 = (3695284, 11035100410, 11571129150359134, 43644682240268510485) := by
  calc
    _ = moments 1048575 699 5376 + ∑ d ∈ Finset.range 256, momentsAt 1048575 699 (5376+d) := moments_add _ _ 5376 256
    _ = _ := by rw [prefix_699_5376, chunk_699_5376]; rfl

private theorem prefix_699_5888 : moments 1048575 699 5888 = (3874356, 12066465658, 12652592902739806, 49874398569837411733) := by
  calc
    _ = moments 1048575 699 5632 + ∑ d ∈ Finset.range 256, momentsAt 1048575 699 (5632+d) := moments_add _ _ 5632 256
    _ = _ := by rw [prefix_699_5632, chunk_699_5632]; rfl

private theorem prefix_699_6144 : moments 1048575 699 6144 = (4053428, 13143673338, 13782125883254878, 56670130079038101013) := by
  calc
    _ = moments 1048575 699 5888 + ∑ d ∈ Finset.range 256, momentsAt 1048575 699 (5888+d) := moments_add _ _ 5888 256
    _ = _ := by rw [prefix_699_5888, chunk_699_5888]; rfl

private theorem prefix_699_6400 : moments 1048575 699 6400 = (4232500, 14266723450, 14959728091904350, 64056488212675391125) := by
  calc
    _ = moments 1048575 699 6144 + ∑ d ∈ Finset.range 256, momentsAt 1048575 699 (6144+d) := moments_add _ _ 6144 256
    _ = _ := by rw [prefix_699_6144, chunk_699_6144]; rfl

private theorem prefix_699_6656 : moments 1048575 699 6656 = (4411572, 15435615994, 16185399528688222, 72058084415554094869) := by
  calc
    _ = moments 1048575 699 6400 + ∑ d ∈ Finset.range 256, momentsAt 1048575 699 (6400+d) := moments_add _ _ 6400 256
    _ = _ := by rw [prefix_699_6400, chunk_699_6400]; rfl

private theorem prefix_699_6912 : moments 1048575 699 6912 = (4590644, 16650350970, 17459140193606494, 80699530132479025045) := by
  calc
    _ = moments 1048575 699 6656 + ∑ d ∈ Finset.range 256, momentsAt 1048575 699 (6656+d) := moments_add _ _ 6656 256
    _ = _ := by rw [prefix_699_6656, chunk_699_6656]; rfl

private theorem prefix_699_7168 : moments 1048575 699 7168 = (4769716, 17910928378, 18780950086659166, 90005436808254994453) := by
  calc
    _ = moments 1048575 699 6912 + ∑ d ∈ Finset.range 256, momentsAt 1048575 699 (6912+d) := moments_add _ _ 6912 256
    _ = _ := by rw [prefix_699_6912, chunk_699_6912]; rfl

private theorem prefix_699_7424 : moments 1048575 699 7424 = (4948788, 19217348218, 20150829207846238, 100000415887686815893) := by
  calc
    _ = moments 1048575 699 7168 + ∑ d ∈ Finset.range 256, momentsAt 1048575 699 (7168+d) := moments_add _ _ 7168 256
    _ = _ := by rw [prefix_699_7168, chunk_699_7168]; rfl

private theorem prefix_699_7680 : moments 1048575 699 7680 = (5127860, 20569610490, 21568777557167710, 110709078815579302165) := by
  calc
    _ = moments 1048575 699 7424 + ∑ d ∈ Finset.range 256, momentsAt 1048575 699 (7424+d) := moments_add _ _ 7424 256
    _ = _ := by rw [prefix_699_7424, chunk_699_7424]; rfl

private theorem prefix_699_7936 : moments 1048575 699 7936 = (5306932, 21967715194, 23034795134623582, 122156037036737266069) := by
  calc
    _ = moments 1048575 699 7680 + ∑ d ∈ Finset.range 256, momentsAt 1048575 699 (7680+d) := moments_add _ _ 7680 256
    _ = _ := by rw [prefix_699_7680, chunk_699_7680]; rfl

private theorem prefix_699_8192 : moments 1048575 699 8192 = (5486004, 23411662330, 24548881940213854, 134365901995965520405) := by
  calc
    _ = moments 1048575 699 7936 + ∑ d ∈ Finset.range 256, momentsAt 1048575 699 (7936+d) := moments_add _ _ 7936 256
    _ = _ := by rw [prefix_699_7936, chunk_699_7936]; rfl

private theorem prefix_699_8448 : moments 1048575 699 8448 = (5665076, 24901451898, 26111037973938526, 147363285138068877973) := by
  calc
    _ = moments 1048575 699 8192 + ∑ d ∈ Finset.range 256, momentsAt 1048575 699 (8192+d) := moments_add _ _ 8192 256
    _ = _ := by rw [prefix_699_8192, chunk_699_8192]; rfl

theorem cofactor_moments : moments 1048575 699 8676 = (5824562, 26266891344, 27542803585327462, 159622071371246068219) := by
  calc
    _ = moments 1048575 699 8448 + ∑ d ∈ Finset.range 228, momentsAt 1048575 699 (8448+d) := moments_add _ _ 8448 228
    _ = _ := by rw [prefix_699_8448, chunk_699_8448]; rfl

end ProximityPrize.SubmissionBinaryLower.B6410Band1Moments
