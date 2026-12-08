import ProximityPrize.SubmissionBinaryLower.GradedShearAffineMoments6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407BetaMarked

open B6407GradedShear
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 6000

private theorem moments_add (w s J a b : ℕ) :
    affineMoments w s J (a+b)=affineMoments w s J a+
      ∑ d∈Finset.range b,affineMomentAt w s J (a+d) := by
  unfold affineMoments
  rw [Finset.sum_range_add]

private theorem chunk_4850_0 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (0+d)) = ![32896,5592320,0,5863964147840,1122949134311360,0,0,0] := by decide +kernel

private theorem chunk_4850_256 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (256+d)) = ![98432,39146752,0,41048285905024,16867898760961984,0,0,0] := by decide +kernel

private theorem chunk_4850_512 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (512+d)) = ![163968,106255616,0,111416929419392,73127594891009984,0,0,0] := by decide +kernel

private theorem chunk_4850_768 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (768+d)) = ![229504,206918912,0,216969894690944,196923596633972672,0,0,0] := by decide +kernel

private theorem chunk_4850_1024 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (1024+d)) = ![295040,341136640,0,357707181719680,415277463099367360,0,0,0] := by decide +kernel

private theorem chunk_4850_1280 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (1280+d)) = ![360576,508908800,0,533628790505600,755210753396711360,0,0,0] := by decide +kernel

private theorem chunk_4850_1536 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (1536+d)) = ![426112,710235392,0,744734721048704,1243745026635521984,0,0,0] := by decide +kernel

private theorem chunk_4850_1792 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (1792+d)) = ![491648,945116416,0,991024973348992,1907901841925316544,0,0,0] := by decide +kernel

private theorem chunk_4850_2048 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (2048+d)) = ![557184,1213551872,0,1272499547406464,2774702758375612352,0,0,0] := by decide +kernel

private theorem chunk_4850_2304 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (2304+d)) = ![622720,1515541760,0,1589158443221120,3871169335095926720,0,0,0] := by decide +kernel

private theorem chunk_4850_2560 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (2560+d)) = ![688256,1851086080,0,1941001660792960,5224323131195776960,0,0,0] := by decide +kernel

private theorem chunk_4850_2816 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (2816+d)) = ![753792,2220184832,0,2328029200121984,6861185705784680384,0,0,0] := by decide +kernel

private theorem chunk_4850_3072 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (3072+d)) = ![819328,2622838016,0,2750241061208192,8808778617972154304,0,0,0] := by decide +kernel

private theorem chunk_4850_3328 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (3328+d)) = ![884864,3059045632,0,3207637244051584,11094123426867716032,0,0,0] := by decide +kernel

private theorem chunk_4850_3584 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (3584+d)) = ![950400,3528807680,0,3700217748652160,13744241691580882880,0,0,0] := by decide +kernel

private theorem chunk_4850_3840 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (3840+d)) = ![1015936,4032124160,0,4227982575009920,16786154971221172160,0,0,0] := by decide +kernel

private theorem chunk_4850_4096 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (4096+d)) = ![1081472,4568995072,0,4790931723124864,20246884824898101184,0,0,0] := by decide +kernel

private theorem chunk_4850_4352 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (4352+d)) = ![1147008,5139420416,0,5389065192996992,24153452811721187264,0,0,0] := by decide +kernel

private theorem chunk_4850_4608 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (4608+d)) = ![1212446,5742924024,0,6021883687241459,28530454475036277612,0,0,0] := by decide +kernel

private theorem chunk_4850_4864 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (4864+d)) = ![1241728,6198085248,0,6499154228041600,32447638787211849600,0,0,0] := by decide +kernel

private theorem chunk_4850_5120 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (5120+d)) = ![1241728,6515967616,0,6832477732067200,35860537339784982400,0,0,0] := by decide +kernel

private theorem chunk_4850_5376 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (5376+d)) = ![1241728,6833849984,0,7165801236092800,39444097526419222400,0,0,0] := by decide +kernel

private theorem chunk_4850_5632 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (5632+d)) = ![1241728,7151732352,0,7499124740118400,43198319347114569600,0,0,0] := by decide +kernel

private theorem chunk_4850_5888 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (5888+d)) = ![1241728,7469614720,0,7832448244144000,47123202801871024000,0,0,0] := by decide +kernel

private theorem chunk_4850_6144 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (6144+d)) = ![1241728,7787497088,0,8165771748169600,51218747890688585600,0,0,0] := by decide +kernel

private theorem chunk_4850_6400 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (6400+d)) = ![1241728,8105379456,0,8499095252195200,55484954613567254400,0,0,0] := by decide +kernel

private theorem chunk_4850_6656 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (6656+d)) = ![1241728,8423261824,0,8832418756220800,59921822970507030400,0,0,0] := by decide +kernel

private theorem chunk_4850_6912 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (6912+d)) = ![1241728,8741144192,0,9165742260246400,64529352961507913600,0,0,0] := by decide +kernel

private theorem chunk_4850_7168 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (7168+d)) = ![1241728,9059026560,0,9499065764272000,69307544586569904000,0,0,0] := by decide +kernel

private theorem chunk_4850_7424 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (7424+d)) = ![1241728,9376908928,0,9832389268297600,74256397845693001600,0,0,0] := by decide +kernel

private theorem chunk_4850_7680 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (7680+d)) = ![1241728,9694791296,0,10165712772323200,79375912738877206400,0,0,0] := by decide +kernel

private theorem chunk_4850_7936 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (7936+d)) = ![1241728,10012673664,0,10499036276348800,84666089266122518400,0,0,0] := by decide +kernel

private theorem chunk_4850_8192 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (8192+d)) = ![1241728,10330556032,0,10832359780374400,90126927427428937600,0,0,0] := by decide +kernel

private theorem chunk_4850_8448 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (8448+d)) = ![1241728,10648438400,0,11165683284400000,95758427222796464000,0,0,0] := by decide +kernel

private theorem chunk_4850_8704 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (8704+d)) = ![1241728,10966320768,0,11499006788425600,101560588652225097600,0,0,0] := by decide +kernel

private theorem chunk_4850_8960 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (8960+d)) = ![1241728,11284203136,0,11832330292451200,107533411715714838400,0,0,0] := by decide +kernel

private theorem chunk_4850_9216 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (9216+d)) = ![1241728,11602085504,0,12165653796476800,113676896413265686400,0,0,0] := by decide +kernel

private theorem chunk_4850_9472 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (9472+d)) = ![1241728,11919967872,0,12498977300502400,119991042744877641600,0,0,0] := by decide +kernel

private theorem chunk_4850_9728 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (9728+d)) = ![1241728,12237850240,0,12832300804528000,126475850710550704000,0,0,0] := by decide +kernel

private theorem chunk_4850_9984 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (9984+d)) = ![1241728,12555732608,0,13165624308553600,133131320310284873600,0,0,0] := by decide +kernel

private theorem chunk_4850_10240 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (10240+d)) = ![1241728,12873614976,0,13498947812579200,139957451544080150400,0,0,0] := by decide +kernel

private theorem chunk_4850_10496 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (10496+d)) = ![1241728,13191497344,0,13832271316604800,146954244411936534400,0,0,0] := by decide +kernel

private theorem chunk_4850_10752 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (10752+d)) = ![1241728,13509379712,0,14165594820630400,154121698913854025600,0,0,0] := by decide +kernel

private theorem chunk_4850_11008 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (11008+d)) = ![1241728,13827262080,0,14498918324656000,161459815049832624000,0,0,0] := by decide +kernel

private theorem chunk_4850_11264 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (11264+d)) = ![1241728,14145144448,0,14832241828681600,168968592819872329600,0,0,0] := by decide +kernel

private theorem chunk_4850_11520 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (11520+d)) = ![1241728,14463026816,0,15165565332707200,176648032223973142400,0,0,0] := by decide +kernel

private theorem chunk_4850_11776 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (11776+d)) = ![1241728,14780909184,0,15498888836732800,184498133262135062400,0,0,0] := by decide +kernel

private theorem chunk_4850_12032 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (12032+d)) = ![1241728,15098791552,0,15832212340758400,192518895934358089600,0,0,0] := by decide +kernel

private theorem chunk_4850_12288 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (12288+d)) = ![1241728,15416673920,0,16165535844784000,200710320240642224000,0,0,0] := by decide +kernel

private theorem chunk_4850_12544 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (12544+d)) = ![1241728,15734556288,0,16498859348809600,209072406180987465600,0,0,0] := by decide +kernel

private theorem chunk_4850_12800 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (12800+d)) = ![1241728,16052438656,0,16832182852835200,217605153755393814400,0,0,0] := by decide +kernel

private theorem chunk_4850_13056 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (13056+d)) = ![1241728,16370321024,0,17165506356860800,226308562963861270400,0,0,0] := by decide +kernel

private theorem chunk_4850_13312 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (13312+d)) = ![1241728,16688203392,0,17498829860886400,235182633806389833600,0,0,0] := by decide +kernel

private theorem chunk_4850_13568 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (13568+d)) = ![1241728,17006085760,0,17832153364912000,244227366282979504000,0,0,0] := by decide +kernel

private theorem chunk_4850_13824 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (13824+d)) = ![1241728,17323968128,0,18165476868937600,253442760393630281600,0,0,0] := by decide +kernel

private theorem chunk_4850_14080 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (14080+d)) = ![1241728,17641850496,0,18498800372963200,262828816138342166400,0,0,0] := by decide +kernel

private theorem chunk_4850_14336 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (14336+d)) = ![1241728,17959732864,0,18832123876988800,272385533517115158400,0,0,0] := by decide +kernel

private theorem chunk_4850_14592 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (14592+d)) = ![1241728,18277615232,0,19165447381014400,282112912529949257600,0,0,0] := by decide +kernel

private theorem chunk_4850_14848 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (14848+d)) = ![1241728,18595497600,0,19498770885040000,292010953176844464000,0,0,0] := by decide +kernel

private theorem chunk_4850_15104 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (15104+d)) = ![1241728,18913379968,0,19832094389065600,302079655457800777600,0,0,0] := by decide +kernel

private theorem chunk_4850_15360 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (15360+d)) = ![1241728,19231262336,0,20165417893091200,312319019372818198400,0,0,0] := by decide +kernel

private theorem chunk_4850_15616 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (15616+d)) = ![1241728,19549144704,0,20498741397116800,322729044921896726400,0,0,0] := by decide +kernel

private theorem chunk_4850_15872 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (15872+d)) = ![1241728,19867027072,0,20832064901142400,333309732105036361600,0,0,0] := by decide +kernel

private theorem chunk_4850_16128 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (16128+d)) = ![1241728,20184909440,0,21165388405168000,344061080922237104000,0,0,0] := by decide +kernel

private theorem chunk_4850_16384 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (16384+d)) = ![1241728,20502791808,0,21498711909193600,354983091373498953600,0,0,0] := by decide +kernel

private theorem chunk_4850_16640 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (16640+d)) = ![1241728,20820674176,0,21832035413219200,366075763458821910400,0,0,0] := by decide +kernel

private theorem chunk_4850_16896 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (16896+d)) = ![1241728,21138556544,0,22165358917244800,377339097178205974400,0,0,0] := by decide +kernel

private theorem chunk_4850_17152 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (17152+d)) = ![1241728,21456438912,0,22498682421270400,388773092531651145600,0,0,0] := by decide +kernel

private theorem chunk_4850_17408 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (17408+d)) = ![1241728,21774321280,0,22832005925296000,400377749519157424000,0,0,0] := by decide +kernel

private theorem chunk_4850_17664 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (17664+d)) = ![1241728,22092203648,0,23165329429321600,412153068140724809600,0,0,0] := by decide +kernel

private theorem chunk_4850_17920 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (17920+d)) = ![1241728,22410086016,0,23498652933347200,424099048396353302400,0,0,0] := by decide +kernel

private theorem chunk_4850_18176 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (18176+d)) = ![1241728,22727968384,0,23831976437372800,436215690286042902400,0,0,0] := by decide +kernel

private theorem chunk_4850_18432 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (18432+d)) = ![1241728,23045850752,0,24165299941398400,448502993809793609600,0,0,0] := by decide +kernel

private theorem chunk_4850_18688 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (18688+d)) = ![1241728,23363733120,0,24498623445424000,460960958967605424000,0,0,0] := by decide +kernel

private theorem chunk_4850_18944 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (18944+d)) = ![1241728,23681615488,0,24831946949449600,473589585759478345600,0,0,0] := by decide +kernel

private theorem chunk_4850_19200 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (19200+d)) = ![1241728,23999497856,0,25165270453475200,486388874185412374400,0,0,0] := by decide +kernel

private theorem chunk_4850_19456 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (19456+d)) = ![1241728,24317380224,0,25498593957500800,499358824245407510400,0,0,0] := by decide +kernel

private theorem chunk_4850_19712 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (19712+d)) = ![1241728,24635262592,0,25831917461526400,512499435939463753600,0,0,0] := by decide +kernel

private theorem chunk_4850_19968 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (19968+d)) = ![1241728,24953144960,0,26165240965552000,525810709267581104000,0,0,0] := by decide +kernel

private theorem chunk_4850_20224 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (20224+d)) = ![1238568,25206395848,15160080,26430793515518760,537906523743357214660,325129522818108060,310068006560,802374560] := by decide +kernel

private theorem chunk_4850_20480 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (20480+d)) = ![1188608,24492841216,245238016,25682577973370880,529230320378516154560,5305729721750202560,5059943585280,57088058880] := by decide +kernel

private theorem chunk_4850_20736 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (20736+d)) = ![1123072,23429814528,519145728,24567914785955840,512548534324474636480,11363072690975500480,10836682233344,246109382144] := by decide +kernel

private theorem chunk_4850_20992 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (20992+d)) = ![1057536,22333233408,759499008,23418067276783616,494552965435125770432,16824392988740004032,16045008803328,551229040128] := by decide +kernel

private theorem chunk_4850_21248 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (21248+d)) = ![992000,21203097856,966297856,22233035445854208,475216592151360039104,21662669055934195904,20659153491456,946677229056] := by decide +kernel

private theorem chunk_4850_21504 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (21504+d)) = ![926464,20039407872,1139542272,21012819293167616,454512392914067925184,25850879333448558784,24653346493952,1406684145152] := by decide +kernel

private theorem chunk_4850_21760 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (21760+d)) = ![860928,18842163456,1279232256,19757418818723840,432413346164139911360,29362002262173575360,28001818007040,1905479984640] := by decide +kernel

private theorem chunk_4850_22016 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (22016+d)) = ![795392,17611364608,1385367808,18466834022522880,408892430342466480320,32169016282999728320,30678798226944,2417294943744] := by decide +kernel

private theorem chunk_4850_22272 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (22272+d)) = ![729856,16347011328,1457948928,17141064904564736,383922623889938114752,34244899836817500352,32658517349888,2916359218688] := by decide +kernel

private theorem chunk_4850_22528 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (22528+d)) = ![664320,15049103616,1496975616,15780111464849408,357476905247445297344,35562631364517374144,33915205572096,3376903005696] := by decide +kernel

private theorem chunk_4850_22784 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (22784+d)) = ![598784,13717641472,1502447872,14383973703376896,329528252855878510784,36095189306989832384,34423093089792,3773156500992] := by decide +kernel

private theorem chunk_4850_23040 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (23040+d)) = ![533248,12352624896,1474365696,12952651620147200,300049645156128237760,35815552105125357760,34156410099200,4079349900800] := by decide +kernel

private theorem chunk_4850_23296 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (23296+d)) = ![467712,10954053888,1412729088,11486145215160320,269014060589084960960,34696698199814432960,33089386796544,4269713401344] := by decide +kernel

private theorem chunk_4850_23552 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (23552+d)) = ![402176,9521928448,1317538048,9984454488416256,236394477595639163072,32711606031947540672,31196253378048,4318477198848] := by decide +kernel

private theorem chunk_4850_23808 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (23808+d)) = ![336640,8056248576,1188792576,8447579439915008,202163874616681326784,29833254042415163584,28451240039936,4199871489536] := by decide +kernel

private theorem chunk_4850_24064 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (24064+d)) = ![271104,6557014272,1026492672,6875520069656576,166295230093101934784,26034620672107784384,24828576978432,3888126469632] := by decide +kernel

private theorem chunk_4850_24320 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (24320+d)) = ![205568,5024225536,830638336,5268276377640960,128761522465791469760,21288684361915885760,20302494389760,3357472335360] := by decide +kernel

private theorem chunk_4850_24576 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (24576+d)) = ![140032,3457882368,601229568,3625848363868160,89535730175640414400,15568423552729950400,14847222470144,2582139282944] := by decide +kernel

private theorem chunk_4850_24832 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (24832+d)) = ![74496,1857984768,338266368,1948236028338176,48590831663539251392,8846816685440460992,8436991415808,1536357508608] := by decide +kernel

private theorem chunk_4850_25088 :
    (∑ d∈Finset.range 163,affineMomentAt 1048575 4850 20400 (25088+d)) = ![13285,334009283,62995283,350233720211239,8805539102084832158,1660771209775556558,1583836646773,298732873573] := by decide +kernel

private theorem prefix_4850_256 : affineMoments 1048575 4850 20400 256 = ![32896,5592320,0,5863964147840,1122949134311360,0,0,0] := by
  simpa only [affineMoments,Nat.zero_add] using chunk_4850_0

private theorem prefix_4850_512 : affineMoments 1048575 4850 20400 512 = ![131328,44739072,0,46912250052864,17990847895273344,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 256 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (256+d) :=
      moments_add _ _ _ 256 256
    _ = _ := by rw [prefix_4850_256,chunk_4850_256]; decide +kernel

private theorem prefix_4850_768 : affineMoments 1048575 4850 20400 768 = ![295296,150994688,0,158329179472256,91118442786283328,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 512 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (512+d) :=
      moments_add _ _ _ 512 256
    _ = _ := by rw [prefix_4850_512,chunk_4850_512]; decide +kernel

private theorem prefix_4850_1024 : affineMoments 1048575 4850 20400 1024 = ![524800,357913600,0,375299074163200,288042039420256000,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 768 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (768+d) :=
      moments_add _ _ _ 768 256
    _ = _ := by rw [prefix_4850_768,chunk_4850_768]; decide +kernel

private theorem prefix_4850_1280 : affineMoments 1048575 4850 20400 1280 = ![819840,699050240,0,733006255882880,703319502519623360,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 1024 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (1024+d) :=
      moments_add _ _ _ 1024 256
    _ = _ := by rw [prefix_4850_1024,chunk_4850_1024]; decide +kernel

private theorem prefix_4850_1536 : affineMoments 1048575 4850 20400 1536 = ![1180416,1207959040,0,1266635046388480,1458530255916334720,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 1280 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (1280+d) :=
      moments_add _ _ _ 1280 256
    _ = _ := by rw [prefix_4850_1280,chunk_4850_1280]; decide +kernel

private theorem prefix_4850_1792 : affineMoments 1048575 4850 20400 1792 = ![1606528,1918194432,0,2011369767437184,2702275282551856704,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 1536 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (1536+d) :=
      moments_add _ _ _ 1536 256
    _ = _ := by rw [prefix_4850_1536,chunk_4850_1536]; decide +kernel

private theorem prefix_4850_2048 : affineMoments 1048575 4850 20400 2048 = ![2098176,2863310848,0,3002394740786176,4610177124477173248,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 1792 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (1792+d) :=
      moments_add _ _ _ 1792 256
    _ = _ := by rw [prefix_4850_1792,chunk_4850_1792]; decide +kernel

private theorem prefix_4850_2304 : affineMoments 1048575 4850 20400 2304 = ![2655360,4076862720,0,4274894288192640,7384879882852785600,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 2048 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (2048+d) :=
      moments_add _ _ _ 2048 256
    _ = _ := by rw [prefix_4850_2048,chunk_4850_2048]; decide +kernel

private theorem prefix_4850_2560 : affineMoments 1048575 4850 20400 2560 = ![3278080,5592404480,0,5864052731413760,11256049217948712320,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 2304 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (2304+d) :=
      moments_add _ _ _ 2304 256
    _ = _ := by rw [prefix_4850_2304,chunk_4850_2304]; decide +kernel

private theorem prefix_4850_2816 : affineMoments 1048575 4850 20400 2816 = ![3966336,7443490560,0,7805054392206720,16480372349144489280,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 2560 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (2560+d) :=
      moments_add _ _ _ 2560 256
    _ = _ := by rw [prefix_4850_2560,chunk_4850_2560]; decide +kernel

private theorem prefix_4850_3072 : affineMoments 1048575 4850 20400 3072 = ![4720128,9663675392,0,10133083592328704,23341558054929169664,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 2816 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (2816+d) :=
      moments_add _ _ _ 2816 256
    _ = _ := by rw [prefix_4850_2816,chunk_4850_2816]; decide +kernel

private theorem prefix_4850_3328 : affineMoments 1048575 4850 20400 3328 = ![5539456,12286513408,0,12883324653536896,32150336672901323968,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 3072 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (3072+d) :=
      moments_add _ _ _ 3072 256
    _ = _ := by rw [prefix_4850_3072,chunk_4850_3072]; decide +kernel

private theorem prefix_4850_3584 : affineMoments 1048575 4850 20400 3584 = ![6424320,15345559040,0,16090961897588480,43244460099769040000,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 3328 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (3328+d) :=
      moments_add _ _ _ 3328 256
    _ = _ := by rw [prefix_4850_3328,chunk_4850_3328]; decide +kernel

private theorem prefix_4850_3840 : affineMoments 1048575 4850 20400 3840 = ![7374720,18874366720,0,19791179646240640,56988701791349922880,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 3584 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (3584+d) :=
      moments_add _ _ _ 3584 256
    _ = _ := by rw [prefix_4850_3584,chunk_4850_3584]; decide +kernel

private theorem prefix_4850_4096 : affineMoments 1048575 4850 20400 4096 = ![8390656,22906490880,0,24019162221250560,73774856762571095040,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 3840 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (3840+d) :=
      moments_add _ _ _ 3840 256
    _ = _ := by rw [prefix_4850_3840,chunk_4850_3840]; decide +kernel

private theorem prefix_4850_4352 : affineMoments 1048575 4850 20400 4352 = ![9472128,27475485952,0,28810093944375424,94021741587469196224,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 4096 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (4096+d) :=
      moments_add _ _ _ 4096 256
    _ = _ := by rw [prefix_4850_4096,chunk_4850_4096]; decide +kernel

private theorem prefix_4850_4608 : affineMoments 1048575 4850 20400 4608 = ![10619136,32614906368,0,34199159137372416,118175194399190383488,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 4352 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (4352+d) :=
      moments_add _ _ _ 4352 256
    _ = _ := by rw [prefix_4850_4352,chunk_4850_4352]; decide +kernel

private theorem prefix_4850_4864 : affineMoments 1048575 4850 20400 4864 = ![11831582,38357830392,0,40221042824613875,146705648874226661100,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 4608 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (4608+d) :=
      moments_add _ _ _ 4608 256
    _ = _ := by rw [prefix_4850_4608,chunk_4850_4608]; decide +kernel

private theorem prefix_4850_5120 : affineMoments 1048575 4850 20400 5120 = ![13073310,44555915640,0,46720197052655475,179153287661438510700,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 4864 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (4864+d) :=
      moments_add _ _ _ 4864 256
    _ = _ := by rw [prefix_4850_4864,chunk_4850_4864]; decide +kernel

private theorem prefix_4850_5376 : affineMoments 1048575 4850 20400 5376 = ![14315038,51071883256,0,53552674784722675,215013825001223493100,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 5120 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (5120+d) :=
      moments_add _ _ _ 5120 256
    _ = _ := by rw [prefix_4850_5120,chunk_4850_5120]; decide +kernel

private theorem prefix_4850_5632 : affineMoments 1048575 4850 20400 5632 = ![15556766,57905733240,0,60718476020815475,254457922527642715500,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 5376 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (5376+d) :=
      moments_add _ _ _ 5376 256
    _ = _ := by rw [prefix_4850_5376,chunk_4850_5376]; decide +kernel

private theorem prefix_4850_5888 : affineMoments 1048575 4850 20400 5888 = ![16798494,65057465592,0,68217600760933875,297656241874757285100,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 5632 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (5632+d) :=
      moments_add _ _ _ 5632 256
    _ = _ := by rw [prefix_4850_5632,chunk_4850_5632]; decide +kernel

private theorem prefix_4850_6144 : affineMoments 1048575 4850 20400 6144 = ![18040222,72527080312,0,76050049005077875,344779444676628309100,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 5888 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (5888+d) :=
      moments_add _ _ _ 5888 256
    _ = _ := by rw [prefix_4850_5888,chunk_4850_5888]; decide +kernel

private theorem prefix_4850_6400 : affineMoments 1048575 4850 20400 6400 = ![19281950,80314577400,0,84215820753247475,395998192567316894700,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 6144 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (6144+d) :=
      moments_add _ _ _ 6144 256
    _ = _ := by rw [prefix_4850_6144,chunk_4850_6144]; decide +kernel

private theorem prefix_4850_6656 : affineMoments 1048575 4850 20400 6656 = ![20523678,88419956856,0,92714916005442675,451483147180884149100,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 6400 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (6400+d) :=
      moments_add _ _ _ 6400 256
    _ = _ := by rw [prefix_4850_6400,chunk_4850_6400]; decide +kernel

private theorem prefix_4850_6912 : affineMoments 1048575 4850 20400 6912 = ![21765406,96843218680,0,101547334761663475,511404970151391179500,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 6656 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (6656+d) :=
      moments_add _ _ _ 6656 256
    _ = _ := by rw [prefix_4850_6656,chunk_4850_6656]; decide +kernel

private theorem prefix_4850_7168 : affineMoments 1048575 4850 20400 7168 = ![23007134,105584362872,0,110713077021909875,575934323112899093100,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 6912 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (6912+d) :=
      moments_add _ _ _ 6912 256
    _ = _ := by rw [prefix_4850_6912,chunk_4850_6912]; decide +kernel

private theorem prefix_4850_7424 : affineMoments 1048575 4850 20400 7424 = ![24248862,114643389432,0,120212142786181875,645241867699468997100,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 7168 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (7168+d) :=
      moments_add _ _ _ 7168 256
    _ = _ := by rw [prefix_4850_7168,chunk_4850_7168]; decide +kernel

private theorem prefix_4850_7680 : affineMoments 1048575 4850 20400 7680 = ![25490590,124020298360,0,130044532054479475,719498265545161998700,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 7424 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (7424+d) :=
      moments_add _ _ _ 7424 256
    _ = _ := by rw [prefix_4850_7424,chunk_4850_7424]; decide +kernel

private theorem prefix_4850_7936 : affineMoments 1048575 4850 20400 7936 = ![26732318,133715089656,0,140210244826802675,798874178284039205100,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 7680 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (7680+d) :=
      moments_add _ _ _ 7680 256
    _ = _ := by rw [prefix_4850_7680,chunk_4850_7680]; decide +kernel

private theorem prefix_4850_8192 : affineMoments 1048575 4850 20400 8192 = ![27974046,143727763320,0,150709281103151475,883540267550161723500,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 7936 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (7936+d) :=
      moments_add _ _ _ 7936 256
    _ = _ := by rw [prefix_4850_7936,chunk_4850_7936]; decide +kernel

private theorem prefix_4850_8448 : affineMoments 1048575 4850 20400 8448 = ![29215774,154058319352,0,161541640883525875,973667194977590661100,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 8192 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (8192+d) :=
      moments_add _ _ _ 8192 256
    _ = _ := by rw [prefix_4850_8192,chunk_4850_8192]; decide +kernel

private theorem prefix_4850_8704 : affineMoments 1048575 4850 20400 8704 = ![30457502,164706757752,0,172707324167925875,1069425622200387125100,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 8448 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (8448+d) :=
      moments_add _ _ _ 8448 256
    _ = _ := by rw [prefix_4850_8448,chunk_4850_8448]; decide +kernel

private theorem prefix_4850_8960 : affineMoments 1048575 4850 20400 8960 = ![31699230,175673078520,0,184206330956351475,1170986210852612222700,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 8704 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (8704+d) :=
      moments_add _ _ _ 8704 256
    _ = _ := by rw [prefix_4850_8704,chunk_4850_8704]; decide +kernel

private theorem prefix_4850_9216 : affineMoments 1048575 4850 20400 9216 = ![32940958,186957281656,0,196038661248802675,1278519622568327061100,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 8960 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (8960+d) :=
      moments_add _ _ _ 8960 256
    _ = _ := by rw [prefix_4850_8960,chunk_4850_8960]; decide +kernel

private theorem prefix_4850_9472 : affineMoments 1048575 4850 20400 9472 = ![34182686,198559367160,0,208204315045279475,1392196518981592747500,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 9216 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (9216+d) :=
      moments_add _ _ _ 9216 256
    _ = _ := by rw [prefix_4850_9216,chunk_4850_9216]; decide +kernel

private theorem prefix_4850_9728 : affineMoments 1048575 4850 20400 9728 = ![35424414,210479335032,0,220703292345781875,1512187561726470389100,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 9472 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (9472+d) :=
      moments_add _ _ _ 9472 256
    _ = _ := by rw [prefix_4850_9472,chunk_4850_9472]; decide +kernel

private theorem prefix_4850_9984 : affineMoments 1048575 4850 20400 9984 = ![36666142,222717185272,0,233535593150309875,1638663412437021093100,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 9728 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (9728+d) :=
      moments_add _ _ _ 9728 256
    _ = _ := by rw [prefix_4850_9728,chunk_4850_9728]; decide +kernel

private theorem prefix_4850_10240 : affineMoments 1048575 4850 20400 10240 = ![37907870,235272917880,0,246701217458863475,1771794732747305966700,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 9984 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (9984+d) :=
      moments_add _ _ _ 9984 256
    _ = _ := by rw [prefix_4850_9984,chunk_4850_9984]; decide +kernel

private theorem prefix_4850_10496 : affineMoments 1048575 4850 20400 10496 = ![39149598,248146532856,0,260200165271442675,1911752184291386117100,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 10240 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (10240+d) :=
      moments_add _ _ _ 10240 256
    _ = _ := by rw [prefix_4850_10240,chunk_4850_10240]; decide +kernel

private theorem prefix_4850_10752 : affineMoments 1048575 4850 20400 10752 = ![40391326,261338030200,0,274032436588047475,2058706428703322651500,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 10496 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (10496+d) :=
      moments_add _ _ _ 10496 256
    _ = _ := by rw [prefix_4850_10496,chunk_4850_10496]; decide +kernel

private theorem prefix_4850_11008 : affineMoments 1048575 4850 20400 11008 = ![41633054,274847409912,0,288198031408677875,2212828127617176677100,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 10752 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (10752+d) :=
      moments_add _ _ _ 10752 256
    _ = _ := by rw [prefix_4850_10752,chunk_4850_10752]; decide +kernel

private theorem prefix_4850_11264 : affineMoments 1048575 4850 20400 11264 = ![42874782,288674671992,0,302696949733333875,2374287942667009301100,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 11008 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (11008+d) :=
      moments_add _ _ _ 11008 256
    _ = _ := by rw [prefix_4850_11008,chunk_4850_11008]; decide +kernel

private theorem prefix_4850_11520 : affineMoments 1048575 4850 20400 11520 = ![44116510,302819816440,0,317529191562015475,2543256535486881630700,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 11264 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (11264+d) :=
      moments_add _ _ _ 11264 256
    _ = _ := by rw [prefix_4850_11264,chunk_4850_11264]; decide +kernel

private theorem prefix_4850_11776 : affineMoments 1048575 4850 20400 11776 = ![45358238,317282843256,0,332694756894722675,2719904567710854773100,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 11520 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (11520+d) :=
      moments_add _ _ _ 11520 256
    _ = _ := by rw [prefix_4850_11520,chunk_4850_11520]; decide +kernel

private theorem prefix_4850_12032 : affineMoments 1048575 4850 20400 12032 = ![46599966,332063752440,0,348193645731455475,2904402700972989835500,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 11776 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (11776+d) :=
      moments_add _ _ _ 11776 256
    _ = _ := by rw [prefix_4850_11776,chunk_4850_11776]; decide +kernel

private theorem prefix_4850_12288 : affineMoments 1048575 4850 20400 12288 = ![47841694,347162543992,0,364025858072213875,3096921596907347925100,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 12032 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (12032+d) :=
      moments_add _ _ _ 12032 256
    _ = _ := by rw [prefix_4850_12032,chunk_4850_12032]; decide +kernel

private theorem prefix_4850_12544 : affineMoments 1048575 4850 20400 12544 = ![49083422,362579217912,0,380191393916997875,3297631917147990149100,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 12288 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (12288+d) :=
      moments_add _ _ _ 12288 256
    _ = _ := by rw [prefix_4850_12288,chunk_4850_12288]; decide +kernel

private theorem prefix_4850_12800 : affineMoments 1048575 4850 20400 12800 = ![50325150,378313774200,0,396690253265807475,3506704323328977614700,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 12544 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (12544+d) :=
      moments_add _ _ _ 12544 256
    _ = _ := by rw [prefix_4850_12544,chunk_4850_12544]; decide +kernel

private theorem prefix_4850_13056 : affineMoments 1048575 4850 20400 13056 = ![51566878,394366212856,0,413522436118642675,3724309477084371429100,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 12800 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (12800+d) :=
      moments_add _ _ _ 12800 256
    _ = _ := by rw [prefix_4850_12800,chunk_4850_12800]; decide +kernel

private theorem prefix_4850_13312 : affineMoments 1048575 4850 20400 13312 = ![52808606,410736533880,0,430687942475503475,3950618040048232699500,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 13056 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (13056+d) :=
      moments_add _ _ _ 13056 256
    _ = _ := by rw [prefix_4850_13056,chunk_4850_13056]; decide +kernel

private theorem prefix_4850_13568 : affineMoments 1048575 4850 20400 13568 = ![54050334,427424737272,0,448186772336389875,4185800673854622533100,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 13312 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (13312+d) :=
      moments_add _ _ _ 13312 256
    _ = _ := by rw [prefix_4850_13312,chunk_4850_13312]; decide +kernel

private theorem prefix_4850_13824 : affineMoments 1048575 4850 20400 13824 = ![55292062,444430823032,0,466018925701301875,4430028040137602037100,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 13568 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (13568+d) :=
      moments_add _ _ _ 13568 256
    _ = _ := by rw [prefix_4850_13568,chunk_4850_13568]; decide +kernel

private theorem prefix_4850_14080 : affineMoments 1048575 4850 20400 14080 = ![56533790,461754791160,0,484184402570239475,4683470800531232318700,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 13824 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (13824+d) :=
      moments_add _ _ _ 13824 256
    _ = _ := by rw [prefix_4850_13824,chunk_4850_13824]; decide +kernel

private theorem prefix_4850_14336 : affineMoments 1048575 4850 20400 14336 = ![57775518,479396641656,0,502683202943202675,4946299616669574485100,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 14080 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (14080+d) :=
      moments_add _ _ _ 14080 256
    _ = _ := by rw [prefix_4850_14080,chunk_4850_14080]; decide +kernel

private theorem prefix_4850_14592 : affineMoments 1048575 4850 20400 14592 = ![59017246,497356374520,0,521515326820191475,5218685150186689643500,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 14336 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (14336+d) :=
      moments_add _ _ _ 14336 256
    _ = _ := by rw [prefix_4850_14336,chunk_4850_14336]; decide +kernel

private theorem prefix_4850_14848 : affineMoments 1048575 4850 20400 14848 = ![60258974,515633989752,0,540680774201205875,5500798062716638901100,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 14592 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (14592+d) :=
      moments_add _ _ _ 14592 256
    _ = _ := by rw [prefix_4850_14592,chunk_4850_14592]; decide +kernel

private theorem prefix_4850_15104 : affineMoments 1048575 4850 20400 15104 = ![61500702,534229487352,0,560179545086245875,5792809015893483365100,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 14848 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (14848+d) :=
      moments_add _ _ _ 14848 256
    _ = _ := by rw [prefix_4850_14848,chunk_4850_14848]; decide +kernel

private theorem prefix_4850_15360 : affineMoments 1048575 4850 20400 15360 = ![62742430,553142867320,0,580011639475311475,6094888671351284142700,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 15104 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (15104+d) :=
      moments_add _ _ _ 15104 256
    _ = _ := by rw [prefix_4850_15104,chunk_4850_15104]; decide +kernel

private theorem prefix_4850_15616 : affineMoments 1048575 4850 20400 15616 = ![63984158,572374129656,0,600177057368402675,6407207690724102341100,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 15360 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (15360+d) :=
      moments_add _ _ _ 15360 256
    _ = _ := by rw [prefix_4850_15360,chunk_4850_15360]; decide +kernel

private theorem prefix_4850_15872 : affineMoments 1048575 4850 20400 15872 = ![65225886,591923274360,0,620675798765519475,6729936735645999067500,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 15616 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (15616+d) :=
      moments_add _ _ _ 15616 256
    _ = _ := by rw [prefix_4850_15616,chunk_4850_15616]; decide +kernel

private theorem prefix_4850_16128 : affineMoments 1048575 4850 20400 16128 = ![66467614,611790301432,0,641507863666661875,7063246467751035429100,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 15872 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (15872+d) :=
      moments_add _ _ _ 15872 256
    _ = _ := by rw [prefix_4850_15872,chunk_4850_15872]; decide +kernel

private theorem prefix_4850_16384 : affineMoments 1048575 4850 20400 16384 = ![67709342,631975210872,0,662673252071829875,7407307548673272533100,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 16128 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (16128+d) :=
      moments_add _ _ _ 16128 256
    _ = _ := by rw [prefix_4850_16128,chunk_4850_16128]; decide +kernel

private theorem prefix_4850_16640 : affineMoments 1048575 4850 20400 16640 = ![68951070,652478002680,0,684171963981023475,7762290640046771486700,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 16384 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (16384+d) :=
      moments_add _ _ _ 16384 256
    _ = _ := by rw [prefix_4850_16384,chunk_4850_16384]; decide +kernel

private theorem prefix_4850_16896 : affineMoments 1048575 4850 20400 16896 = ![70192798,673298676856,0,706003999394242675,8128366403505593397100,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 16640 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (16640+d) :=
      moments_add _ _ _ 16640 256
    _ = _ := by rw [prefix_4850_16640,chunk_4850_16640]; decide +kernel

private theorem prefix_4850_17152 : affineMoments 1048575 4850 20400 17152 = ![71434526,694437233400,0,728169358311487475,8505705500683799371500,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 16896 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (16896+d) :=
      moments_add _ _ _ 16896 256
    _ = _ := by rw [prefix_4850_16896,chunk_4850_16896]; decide +kernel

private theorem prefix_4850_17408 : affineMoments 1048575 4850 20400 17408 = ![72676254,715893672312,0,750668040732757875,8894478593215450517100,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 17152 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (17152+d) :=
      moments_add _ _ _ 17152 256
    _ = _ := by rw [prefix_4850_17152,chunk_4850_17152]; decide +kernel

private theorem prefix_4850_17664 : affineMoments 1048575 4850 20400 17664 = ![73917982,737667993592,0,773500046658053875,9294856342734607941100,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 17408 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (17408+d) :=
      moments_add _ _ _ 17408 256
    _ = _ := by rw [prefix_4850_17408,chunk_4850_17408]; decide +kernel

private theorem prefix_4850_17920 : affineMoments 1048575 4850 20400 17920 = ![75159710,759760197240,0,796665376087375475,9707009410875332750700,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 17664 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (17664+d) :=
      moments_add _ _ _ 17664 256
    _ = _ := by rw [prefix_4850_17664,chunk_4850_17664]; decide +kernel

private theorem prefix_4850_18176 : affineMoments 1048575 4850 20400 18176 = ![76401438,782170283256,0,820164029020722675,10131108459271686053100,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 17920 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (17920+d) :=
      moments_add _ _ _ 17920 256
    _ = _ := by rw [prefix_4850_17920,chunk_4850_17920]; decide +kernel

private theorem prefix_4850_18432 : affineMoments 1048575 4850 20400 18432 = ![77643166,804898251640,0,843996005458095475,10567324149557728955500,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 18176 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (18176+d) :=
      moments_add _ _ _ 18176 256
    _ = _ := by rw [prefix_4850_18176,chunk_4850_18176]; decide +kernel

private theorem prefix_4850_18688 : affineMoments 1048575 4850 20400 18688 = ![78884894,827944102392,0,868161305399493875,11015827143367522565100,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 18432 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (18432+d) :=
      moments_add _ _ _ 18432 256
    _ = _ := by rw [prefix_4850_18432,chunk_4850_18432]; decide +kernel

private theorem prefix_4850_18944 : affineMoments 1048575 4850 20400 18944 = ![80126622,851307835512,0,892659928844917875,11476788102335127989100,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 18688 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (18688+d) :=
      moments_add _ _ _ 18688 256
    _ = _ := by rw [prefix_4850_18688,chunk_4850_18688]; decide +kernel

private theorem prefix_4850_19200 : affineMoments 1048575 4850 20400 19200 = ![81368350,874989451000,0,917491875794367475,11950377688094606334700,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 18944 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (18944+d) :=
      moments_add _ _ _ 18944 256
    _ = _ := by rw [prefix_4850_18944,chunk_4850_18944]; decide +kernel

private theorem prefix_4850_19456 : affineMoments 1048575 4850 20400 19456 = ![82610078,898988948856,0,942657146247842675,12436766562280018709100,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 19200 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (19200+d) :=
      moments_add _ _ _ 19200 256
    _ = _ := by rw [prefix_4850_19200,chunk_4850_19200]; decide +kernel

private theorem prefix_4850_19712 : affineMoments 1048575 4850 20400 19712 = ![83851806,923306329080,0,968155740205343475,12936125386525426219500,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 19456 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (19456+d) :=
      moments_add _ _ _ 19456 256
    _ = _ := by rw [prefix_4850_19456,chunk_4850_19456]; decide +kernel

private theorem prefix_4850_19968 : affineMoments 1048575 4850 20400 19968 = ![85093534,947941591672,0,993987657666869875,13448624822464889973100,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 19712 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (19712+d) :=
      moments_add _ _ _ 19712 256
    _ = _ := by rw [prefix_4850_19712,chunk_4850_19712]; decide +kernel

private theorem prefix_4850_20224 : affineMoments 1048575 4850 20400 20224 = ![86335262,972894736632,0,1020152898632421875,13974435531732471077100,0,0,0] := by
  calc
    _ = affineMoments 1048575 4850 20400 19968 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (19968+d) :=
      moments_add _ _ _ 19968 256
    _ = _ := by rw [prefix_4850_19968,chunk_4850_19968]; decide +kernel

private theorem prefix_4850_20480 : affineMoments 1048575 4850 20400 20480 = ![87573830,998101132480,15160080,1046583692147940635,14512342055475828291760,325129522818108060,310068006560,802374560] := by
  calc
    _ = affineMoments 1048575 4850 20400 20224 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (20224+d) :=
      moments_add _ _ _ 20224 256
    _ = _ := by rw [prefix_4850_20224,chunk_4850_20224]; decide +kernel

private theorem prefix_4850_20736 : affineMoments 1048575 4850 20400 20736 = ![88762438,1022593973696,260398096,1072266270121311515,15041572375854344446320,5630859244568310620,5370011591840,57890433440] := by
  calc
    _ = affineMoments 1048575 4850 20400 20480 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (20480+d) :=
      moments_add _ _ _ 20480 256
    _ = _ := by rw [prefix_4850_20480,chunk_4850_20480]; decide +kernel

private theorem prefix_4850_20992 : affineMoments 1048575 4850 20400 20992 = ![89885510,1046023788224,779543824,1096834184907267355,15554120910178819082800,16993931935543811100,16206693825184,303999815584] := by
  calc
    _ = affineMoments 1048575 4850 20400 20736 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (20736+d) :=
      moments_add _ _ _ 20736 256
    _ = _ := by rw [prefix_4850_20736,chunk_4850_20736]; decide +kernel

private theorem prefix_4850_21248 : affineMoments 1048575 4850 20400 21248 = ![90943046,1068357021632,1539042832,1120252252184050971,16048673875613944853232,33818324924283815132,32251702628512,855228855712] := by
  calc
    _ = affineMoments 1048575 4850 20400 20992 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (20992+d) :=
      moments_add _ _ _ 20992 256
    _ = _ := by rw [prefix_4850_20992,chunk_4850_20992]; decide +kernel

private theorem prefix_4850_21504 : affineMoments 1048575 4850 20400 21504 = ![91935046,1089560119488,2505340688,1142485287629905179,16523890467765304892336,55480993980218011036,52910856119968,1801906084768] := by
  calc
    _ = affineMoments 1048575 4850 20400 21248 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (21248+d) :=
      moments_add _ _ _ 21248 256
    _ = _ := by rw [prefix_4850_21248,chunk_4850_21248]; decide +kernel

private theorem prefix_4850_21760 : affineMoments 1048575 4850 20400 21760 = ![92861510,1109599527360,3644882960,1163498106923072795,16978402860679372817520,81331873313666569820,77564202613920,3208590229920] := by
  calc
    _ = affineMoments 1048575 4850 20400 21504 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (21504+d) :=
      moments_add _ _ _ 21504 256
    _ = _ := by rw [prefix_4850_21504,chunk_4850_21504]; decide +kernel

private theorem prefix_4850_22016 : affineMoments 1048575 4850 20400 22016 = ![93722438,1128441690816,4924115216,1183255525741796635,17410816206843512728880,110693875575840145180,105566020620960,5114070214560] := by
  calc
    _ = affineMoments 1048575 4850 20400 21760 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (21760+d) :=
      moments_add _ _ _ 21760 256
    _ = _ := by rw [prefix_4850_21760,chunk_4850_21760]; decide +kernel

private theorem prefix_4850_22272 : affineMoments 1048575 4850 20400 22272 = ![94517830,1146053055424,6309483024,1201722359764319515,17819708637185979209200,142862891858839873500,136244818847904,7531365158304] := by
  calc
    _ = affineMoments 1048575 4850 20400 22016 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (22016+d) :=
      moments_add _ _ _ 22016 256
    _ = _ := by rw [prefix_4850_22016,chunk_4850_22016]; decide +kernel

private theorem prefix_4850_22528 : affineMoments 1048575 4850 20400 22528 = ![95247686,1162400066752,7767431952,1218863424668884251,18203631261075917323952,177107791695657373852,168903336197792,10447724376992] := by
  calc
    _ = affineMoments 1048575 4850 20400 22272 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (22272+d) :=
      moments_add _ _ _ 22272 256
    _ = _ := by rw [prefix_4850_22272,chunk_4850_22272]; decide +kernel

private theorem prefix_4850_22784 : affineMoments 1048575 4850 20400 22784 = ![95912006,1177449170368,9264407568,1234643536133733659,18561108166323362621296,212670423060174747996,202818541769888,13824627382688] := by
  calc
    _ = affineMoments 1048575 4850 20400 22528 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (22528+d) :=
      moments_add _ _ _ 22528 256
    _ = _ := by rw [prefix_4850_22528,chunk_4850_22528]; decide +kernel

private theorem prefix_4850_23040 : affineMoments 1048575 4850 20400 23040 = ![96510790,1191166811840,10766855440,1249027509837110555,18890636419179241132080,248765612367164580380,237241634859680,17597783883680] := by
  calc
    _ = affineMoments 1048575 4850 20400 22784 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (22784+d) :=
      moments_add _ _ _ 22784 256
    _ = _ := by rw [prefix_4850_22784,chunk_4850_22784]; decide +kernel

private theorem prefix_4850_23296 : affineMoments 1048575 4850 20400 23296 = ![97044038,1203519436736,12241221136,1261980161457257755,19190686064335369369840,284581164472289938140,271398044958880,21677133784480] := by
  calc
    _ = affineMoments 1048575 4850 20400 23040 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (23040+d) :=
      moments_add _ _ _ 23040 256
    _ = _ := by rw [prefix_4850_23040,chunk_4850_23040]; decide +kernel

private theorem prefix_4850_23552 : affineMoments 1048575 4850 20400 23552 = ![97511750,1214473490624,13653950224,1273466306672418075,19459700124924454330800,319277862672104371100,304487431755424,25946847185824] := by
  calc
    _ = affineMoments 1048575 4850 20400 23296 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (23296+d) :=
      moments_add _ _ _ 23296 256
    _ = _ := by rw [prefix_4850_23296,chunk_4850_23296]; decide +kernel

private theorem prefix_4850_23808 : affineMoments 1048575 4850 20400 23808 = ![97913926,1223995419072,14971488272,1283450761160834331,19696094602520093493872,351989468704051911772,335683685133472,30265324384672] := by
  calc
    _ = affineMoments 1048575 4850 20400 23552 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (23552+d) :=
      moments_add _ _ _ 23552 256
    _ = _ := by rw [prefix_4850_23552,chunk_4850_23552]; decide +kernel

private theorem prefix_4850_24064 : affineMoments 1048575 4850 20400 24064 = ![98250566,1232051667648,16160280848,1291898340600749339,19898258477136774820656,381822722746467075356,364134925173408,34465195874208] := by
  calc
    _ = affineMoments 1048575 4850 20400 23808 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (23808+d) :=
      moments_add _ _ _ 23808 256
    _ = _ := by rw [prefix_4850_23808,chunk_4850_23808]; decide +kernel

private theorem prefix_4850_24320 : affineMoments 1048575 4850 20400 24320 = ![98521670,1238608681920,17186773520,1298773860670405915,20064553707229876755440,407857343418574859740,388963502151840,38353322343840] := by
  calc
    _ = affineMoments 1048575 4850 20400 24064 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (24064+d) :=
      moments_add _ _ _ 24064 256
    _ = _ := by rw [prefix_4850_24064,chunk_4850_24064]; decide +kernel

private theorem prefix_4850_24576 : affineMoments 1048575 4850 20400 24576 = ![98727238,1243632907456,18017411856,1304042137048046875,20193315229695668225200,429146027780490745500,409265996541600,41710794679200] := by
  calc
    _ = affineMoments 1048575 4850 20400 24320 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (24320+d) :=
      moments_add _ _ _ 24320 256
    _ = _ := by rw [prefix_4850_24320,chunk_4850_24320]; decide +kernel

private theorem prefix_4850_24832 : affineMoments 1048575 4850 20400 24832 = ![98867270,1247090789824,18618641424,1307667985411915035,20282850959871308639600,444714451333220695900,424113219011744,44292933962144] := by
  calc
    _ = affineMoments 1048575 4850 20400 24576 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (24576+d) :=
      moments_add _ _ _ 24576 256
    _ = _ := by rw [prefix_4850_24576,chunk_4850_24576]; decide +kernel

private theorem prefix_4850_25088 : affineMoments 1048575 4850 20400 25088 = ![98941766,1248948774592,18956907792,1309616221440253211,20331441791534847890992,453561268018661156892,432550210427552,45829291470752] := by
  calc
    _ = affineMoments 1048575 4850 20400 24832 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4850 20400 (24832+d) :=
      moments_add _ _ _ 24832 256
    _ = _ := by rw [prefix_4850_24832,chunk_4850_24832]; decide +kernel

theorem source_moments : affineMoments 1048575 4850 20400 25251 = ![98955051,1249282783875,19019903075,1309966455160464450,20340247330636932723150,455222039228436713450,434134047074325,46128024344325] := by
  calc
    _ = affineMoments 1048575 4850 20400 25088 + ∑ d∈Finset.range 163,affineMomentAt 1048575 4850 20400 (25088+d) :=
      moments_add _ _ _ 25088 163
    _ = _ := by rw [prefix_4850_25088,chunk_4850_25088]; decide +kernel

private theorem chunk_4849_0 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (0+d)) = ![32896,5592320,0,5863964147840,1122949134311360,0,0,0] := by decide +kernel

private theorem chunk_4849_256 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (256+d)) = ![98432,39146752,0,41048285905024,16867898760961984,0,0,0] := by decide +kernel

private theorem chunk_4849_512 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (512+d)) = ![163968,106255616,0,111416929419392,73127594891009984,0,0,0] := by decide +kernel

private theorem chunk_4849_768 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (768+d)) = ![229504,206918912,0,216969894690944,196923596633972672,0,0,0] := by decide +kernel

private theorem chunk_4849_1024 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (1024+d)) = ![295040,341136640,0,357707181719680,415277463099367360,0,0,0] := by decide +kernel

private theorem chunk_4849_1280 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (1280+d)) = ![360576,508908800,0,533628790505600,755210753396711360,0,0,0] := by decide +kernel

private theorem chunk_4849_1536 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (1536+d)) = ![426112,710235392,0,744734721048704,1243745026635521984,0,0,0] := by decide +kernel

private theorem chunk_4849_1792 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (1792+d)) = ![491648,945116416,0,991024973348992,1907901841925316544,0,0,0] := by decide +kernel

private theorem chunk_4849_2048 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (2048+d)) = ![557184,1213551872,0,1272499547406464,2774702758375612352,0,0,0] := by decide +kernel

private theorem chunk_4849_2304 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (2304+d)) = ![622720,1515541760,0,1589158443221120,3871169335095926720,0,0,0] := by decide +kernel

private theorem chunk_4849_2560 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (2560+d)) = ![688256,1851086080,0,1941001660792960,5224323131195776960,0,0,0] := by decide +kernel

private theorem chunk_4849_2816 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (2816+d)) = ![753792,2220184832,0,2328029200121984,6861185705784680384,0,0,0] := by decide +kernel

private theorem chunk_4849_3072 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (3072+d)) = ![819328,2622838016,0,2750241061208192,8808778617972154304,0,0,0] := by decide +kernel

private theorem chunk_4849_3328 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (3328+d)) = ![884864,3059045632,0,3207637244051584,11094123426867716032,0,0,0] := by decide +kernel

private theorem chunk_4849_3584 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (3584+d)) = ![950400,3528807680,0,3700217748652160,13744241691580882880,0,0,0] := by decide +kernel

private theorem chunk_4849_3840 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (3840+d)) = ![1015936,4032124160,0,4227982575009920,16786154971221172160,0,0,0] := by decide +kernel

private theorem chunk_4849_4096 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (4096+d)) = ![1081472,4568995072,0,4790931723124864,20246884824898101184,0,0,0] := by decide +kernel

private theorem chunk_4849_4352 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (4352+d)) = ![1147008,5139420416,0,5389065192996992,24153452811721187264,0,0,0] := by decide +kernel

private theorem chunk_4849_4608 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (4608+d)) = ![1212432,5742856040,0,6021812400986552,28530108308747568420,0,0,0] := by decide +kernel

private theorem chunk_4849_4864 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (4864+d)) = ![1241472,6196807552,0,6497814469199872,32440950584908157952,0,0,0] := by decide +kernel

private theorem chunk_4849_5120 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (5120+d)) = ![1241472,6514624384,0,6831069253814272,35853145588467241984,0,0,0] := by decide +kernel

private theorem chunk_4849_5376 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (5376+d)) = ![1241472,6832441216,0,7164324038428672,39435967041748898816,0,0,0] := by decide +kernel

private theorem chunk_4849_5632 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (5632+d)) = ![1241472,7150258048,0,7497578823043072,43189414944753128448,0,0,0] := by decide +kernel

private theorem chunk_4849_5888 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (5888+d)) = ![1241472,7468074880,0,7830833607657472,47113489297479930880,0,0,0] := by decide +kernel

private theorem chunk_4849_6144 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (6144+d)) = ![1241472,7785891712,0,8164088392271872,51208190099929306112,0,0,0] := by decide +kernel

private theorem chunk_4849_6400 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (6400+d)) = ![1241472,8103708544,0,8497343176886272,55473517352101254144,0,0,0] := by decide +kernel

private theorem chunk_4849_6656 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (6656+d)) = ![1241472,8421525376,0,8830597961500672,59909471053995774976,0,0,0] := by decide +kernel

private theorem chunk_4849_6912 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (6912+d)) = ![1241472,8739342208,0,9163852746115072,64516051205612868608,0,0,0] := by decide +kernel

private theorem chunk_4849_7168 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (7168+d)) = ![1241472,9057159040,0,9497107530729472,69293257806952535040,0,0,0] := by decide +kernel

private theorem chunk_4849_7424 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (7424+d)) = ![1241472,9374975872,0,9830362315343872,74241090858014774272,0,0,0] := by decide +kernel

private theorem chunk_4849_7680 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (7680+d)) = ![1241472,9692792704,0,10163617099958272,79359550358799586304,0,0,0] := by decide +kernel

private theorem chunk_4849_7936 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (7936+d)) = ![1241472,10010609536,0,10496871884572672,84648636309306971136,0,0,0] := by decide +kernel

private theorem chunk_4849_8192 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (8192+d)) = ![1241472,10328426368,0,10830126669187072,90108348709536928768,0,0,0] := by decide +kernel

private theorem chunk_4849_8448 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (8448+d)) = ![1241472,10646243200,0,11163381453801472,95738687559489459200,0,0,0] := by decide +kernel

private theorem chunk_4849_8704 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (8704+d)) = ![1241472,10964060032,0,11496636238415872,101539652859164562432,0,0,0] := by decide +kernel

private theorem chunk_4849_8960 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (8960+d)) = ![1241472,11281876864,0,11829891023030272,107511244608562238464,0,0,0] := by decide +kernel

private theorem chunk_4849_9216 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (9216+d)) = ![1241472,11599693696,0,12163145807644672,113653462807682487296,0,0,0] := by decide +kernel

private theorem chunk_4849_9472 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (9472+d)) = ![1241472,11917510528,0,12496400592259072,119966307456525308928,0,0,0] := by decide +kernel

private theorem chunk_4849_9728 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (9728+d)) = ![1241472,12235327360,0,12829655376873472,126449778555090703360,0,0,0] := by decide +kernel

private theorem chunk_4849_9984 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (9984+d)) = ![1241472,12553144192,0,13162910161487872,133103876103378670592,0,0,0] := by decide +kernel

private theorem chunk_4849_10240 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (10240+d)) = ![1241472,12870961024,0,13496164946102272,139928600101389210624,0,0,0] := by decide +kernel

private theorem chunk_4849_10496 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (10496+d)) = ![1241472,13188777856,0,13829419730716672,146923950549122323456,0,0,0] := by decide +kernel

private theorem chunk_4849_10752 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (10752+d)) = ![1241472,13506594688,0,14162674515331072,154089927446578009088,0,0,0] := by decide +kernel

private theorem chunk_4849_11008 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (11008+d)) = ![1241472,13824411520,0,14495929299945472,161426530793756267520,0,0,0] := by decide +kernel

private theorem chunk_4849_11264 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (11264+d)) = ![1241472,14142228352,0,14829184084559872,168933760590657098752,0,0,0] := by decide +kernel

private theorem chunk_4849_11520 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (11520+d)) = ![1241472,14460045184,0,15162438869174272,176611616837280502784,0,0,0] := by decide +kernel

private theorem chunk_4849_11776 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (11776+d)) = ![1241472,14777862016,0,15495693653788672,184460099533626479616,0,0,0] := by decide +kernel

private theorem chunk_4849_12032 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (12032+d)) = ![1241472,15095678848,0,15828948438403072,192479208679695029248,0,0,0] := by decide +kernel

private theorem chunk_4849_12288 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (12288+d)) = ![1241472,15413495680,0,16162203223017472,200668944275486151680,0,0,0] := by decide +kernel

private theorem chunk_4849_12544 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (12544+d)) = ![1241472,15731312512,0,16495458007631872,209029306320999846912,0,0,0] := by decide +kernel

private theorem chunk_4849_12800 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (12800+d)) = ![1241472,16049129344,0,16828712792246272,217560294816236114944,0,0,0] := by decide +kernel

private theorem chunk_4849_13056 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (13056+d)) = ![1241472,16366946176,0,17161967576860672,226261909761194955776,0,0,0] := by decide +kernel

private theorem chunk_4849_13312 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (13312+d)) = ![1241472,16684763008,0,17495222361475072,235134151155876369408,0,0,0] := by decide +kernel

private theorem chunk_4849_13568 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (13568+d)) = ![1241472,17002579840,0,17828477146089472,244177019000280355840,0,0,0] := by decide +kernel

private theorem chunk_4849_13824 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (13824+d)) = ![1241472,17320396672,0,18161731930703872,253390513294406915072,0,0,0] := by decide +kernel

private theorem chunk_4849_14080 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (14080+d)) = ![1241472,17638213504,0,18494986715318272,262774634038256047104,0,0,0] := by decide +kernel

private theorem chunk_4849_14336 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (14336+d)) = ![1241472,17956030336,0,18828241499932672,272329381231827751936,0,0,0] := by decide +kernel

private theorem chunk_4849_14592 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (14592+d)) = ![1241472,18273847168,0,19161496284547072,282054754875122029568,0,0,0] := by decide +kernel

private theorem chunk_4849_14848 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (14848+d)) = ![1241472,18591664000,0,19494751069161472,291950754968138880000,0,0,0] := by decide +kernel

private theorem chunk_4849_15104 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (15104+d)) = ![1241472,18909480832,0,19828005853775872,302017381510878303232,0,0,0] := by decide +kernel

private theorem chunk_4849_15360 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (15360+d)) = ![1241472,19227297664,0,20161260638390272,312254634503340299264,0,0,0] := by decide +kernel

private theorem chunk_4849_15616 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (15616+d)) = ![1241472,19545114496,0,20494515423004672,322662513945524868096,0,0,0] := by decide +kernel

private theorem chunk_4849_15872 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (15872+d)) = ![1241472,19862931328,0,20827770207619072,333241019837432009728,0,0,0] := by decide +kernel

private theorem chunk_4849_16128 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (16128+d)) = ![1241472,20180748160,0,21161024992233472,343990152179061724160,0,0,0] := by decide +kernel

private theorem chunk_4849_16384 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (16384+d)) = ![1241472,20498564992,0,21494279776847872,354909910970414011392,0,0,0] := by decide +kernel

private theorem chunk_4849_16640 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (16640+d)) = ![1241472,20816381824,0,21827534561462272,366000296211488871424,0,0,0] := by decide +kernel

private theorem chunk_4849_16896 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (16896+d)) = ![1241472,21134198656,0,22160789346076672,377261307902286304256,0,0,0] := by decide +kernel

private theorem chunk_4849_17152 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (17152+d)) = ![1241472,21452015488,0,22494044130691072,388692946042806309888,0,0,0] := by decide +kernel

private theorem chunk_4849_17408 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (17408+d)) = ![1241472,21769832320,0,22827298915305472,400295210633048888320,0,0,0] := by decide +kernel

private theorem chunk_4849_17664 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (17664+d)) = ![1241472,22087649152,0,23160553699919872,412068101673014039552,0,0,0] := by decide +kernel

private theorem chunk_4849_17920 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (17920+d)) = ![1241472,22405465984,0,23493808484534272,424011619162701763584,0,0,0] := by decide +kernel

private theorem chunk_4849_18176 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (18176+d)) = ![1241472,22723282816,0,23827063269148672,436125763102112060416,0,0,0] := by decide +kernel

private theorem chunk_4849_18432 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (18432+d)) = ![1241472,23041099648,0,24160318053763072,448410533491244930048,0,0,0] := by decide +kernel

private theorem chunk_4849_18688 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (18688+d)) = ![1241472,23358916480,0,24493572838377472,460865930330100372480,0,0,0] := by decide +kernel

private theorem chunk_4849_18944 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (18944+d)) = ![1241472,23676733312,0,24826827622991872,473491953618678387712,0,0,0] := by decide +kernel

private theorem chunk_4849_19200 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (19200+d)) = ![1241472,23994550144,0,25160082407606272,486288603356978975744,0,0,0] := by decide +kernel

private theorem chunk_4849_19456 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (19456+d)) = ![1241472,24312366976,0,25493337192220672,499255879545002136576,0,0,0] := by decide +kernel

private theorem chunk_4849_19712 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (19712+d)) = ![1241472,24630183808,0,25826591976835072,512393782182747870208,0,0,0] := by decide +kernel

private theorem chunk_4849_19968 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (19968+d)) = ![1241472,24948000640,0,26159846761449472,525702311270216176640,0,0,0] := by decide +kernel

private theorem chunk_4849_20224 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (20224+d)) = ![1237986,25194522962,16711324,26418343905335906,537652547043026991907,358374665046083399,341773078724,928914420] := by decide +kernel

private theorem chunk_4849_20480 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (20480+d)) = ![1187328,24466463744,249721856,25654919217123968,528660337995093399104,5402605642632947776,5152331762176,59004787200] := by decide +kernel

private theorem chunk_4849_20736 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (20736+d)) = ![1121792,23403109376,523039744,24539912432915072,511964302702103762496,11448248720367953984,10917912513024,249993894400] := by decide +kernel

private theorem chunk_4849_20992 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (20992+d)) = ![1056256,22306200576,762803200,23389721326948992,493954308652248323648,16897552467796682816,16114779195904,556645128704] := by decide +kernel

private theorem chunk_4849_21248 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (21248+d)) = ![990720,21175737344,969012224,22204345899225728,474603334286417565248,21723495325809616960,20717162007040,953188686336] := by decide +kernel

private theorem chunk_4849_21504 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (21504+d)) = ![925184,20011719680,1141666816,20983786149745280,453884358045501969984,25899055735297239104,24699291142656,1413854763520] := by decide +kernel

private theorem chunk_4849_21760 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (21760+d)) = ![859648,18814147584,1280766976,19728042078507648,431770358370392020544,29397212137150031936,28035396798976,1912873556480] := by decide +kernel

private theorem chunk_4849_22016 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (22016+d)) = ![794112,17583021056,1386312704,18437113685512832,408234313701978199616,32190942972258478144,30699709172224,2424475261440] := by decide +kernel

private theorem chunk_4849_22272 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (22272+d)) = ![728576,16318340096,1458304000,17111000970760832,383249202481150989888,34253226681513060416,32666458458624,2922890074624] := by decide +kernel

private theorem chunk_4849_22528 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (22528+d)) = ![663040,15020104704,1496740864,15749703934251648,356788003148800874048,35557041705804261440,33909874854400,3382348192256] := by decide +kernel

private theorem chunk_4849_22784 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (22784+d)) = ![597504,13688314880,1501623296,14353222575985280,328823694145818334784,36075366486022563904,34404188555776,3777079810560] := by decide +kernel

private theorem chunk_4849_23040 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (23040+d)) = ![531968,12322970624,1472951296,12921556895961728,299329253913093854784,35781179463058450496,34123629758976,4081315125760] := by decide +kernel

private theorem chunk_4849_23296 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (23296+d)) = ![466432,10924071936,1410724864,11454706894180992,268277660891517916736,34647459077802403904,33042428660224,4269284334080] := by decide +kernel

private theorem chunk_4849_23552 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (23552+d)) = ![400896,9491618816,1314944000,9952672570643072,235641893521981003328,32647183771144906816,31134815455744,4315217631744] := by decide +kernel

private theorem chunk_4849_23808 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (23808+d)) = ![335360,8025611264,1185608704,8415453925347968,201394930245373597248,29753331983976441920,28375020341760,4193345214976] := by decide +kernel

private theorem chunk_4849_24064 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (24064+d)) = ![269824,6526049280,1022718976,6843050958295680,165509749502586181184,25938882157187491904,24737273514496,3877897280000] := by decide +kernel

private theorem chunk_4849_24320 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (24320+d)) = ![204288,4992932864,826274816,5235463669486208,127959329734509237824,21176812731668539456,20195805170176,3343104023040] := by decide +kernel

private theorem chunk_4849_24576 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (24576+d)) = ![138752,3426262016,596276224,3592692058919552,88716649382033249856,15440102148310067264,14724845505024,2563195640320] := by decide +kernel

private theorem chunk_4849_24832 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (24832+d)) = ![73216,1826036736,332723200,1914736126595712,47754686886048699968,8701728848002558016,8298624715264,1512402328064] := by decide +kernel

private theorem chunk_4849_25088 :
    (∑ d∈Finset.range 158,affineMomentAt 1048575 4849 20396 (25088+d)) = ![12482,313799613,59216741,329042369333616,8272199547651435031,1561051382723003095,1488736300937,280951651501] := by decide +kernel

private theorem prefix_4849_256 : affineMoments 1048575 4849 20396 256 = ![32896,5592320,0,5863964147840,1122949134311360,0,0,0] := by
  simpa only [affineMoments,Nat.zero_add] using chunk_4849_0

private theorem prefix_4849_512 : affineMoments 1048575 4849 20396 512 = ![131328,44739072,0,46912250052864,17990847895273344,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 256 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (256+d) :=
      moments_add _ _ _ 256 256
    _ = _ := by rw [prefix_4849_256,chunk_4849_256]; decide +kernel

private theorem prefix_4849_768 : affineMoments 1048575 4849 20396 768 = ![295296,150994688,0,158329179472256,91118442786283328,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 512 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (512+d) :=
      moments_add _ _ _ 512 256
    _ = _ := by rw [prefix_4849_512,chunk_4849_512]; decide +kernel

private theorem prefix_4849_1024 : affineMoments 1048575 4849 20396 1024 = ![524800,357913600,0,375299074163200,288042039420256000,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 768 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (768+d) :=
      moments_add _ _ _ 768 256
    _ = _ := by rw [prefix_4849_768,chunk_4849_768]; decide +kernel

private theorem prefix_4849_1280 : affineMoments 1048575 4849 20396 1280 = ![819840,699050240,0,733006255882880,703319502519623360,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 1024 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (1024+d) :=
      moments_add _ _ _ 1024 256
    _ = _ := by rw [prefix_4849_1024,chunk_4849_1024]; decide +kernel

private theorem prefix_4849_1536 : affineMoments 1048575 4849 20396 1536 = ![1180416,1207959040,0,1266635046388480,1458530255916334720,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 1280 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (1280+d) :=
      moments_add _ _ _ 1280 256
    _ = _ := by rw [prefix_4849_1280,chunk_4849_1280]; decide +kernel

private theorem prefix_4849_1792 : affineMoments 1048575 4849 20396 1792 = ![1606528,1918194432,0,2011369767437184,2702275282551856704,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 1536 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (1536+d) :=
      moments_add _ _ _ 1536 256
    _ = _ := by rw [prefix_4849_1536,chunk_4849_1536]; decide +kernel

private theorem prefix_4849_2048 : affineMoments 1048575 4849 20396 2048 = ![2098176,2863310848,0,3002394740786176,4610177124477173248,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 1792 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (1792+d) :=
      moments_add _ _ _ 1792 256
    _ = _ := by rw [prefix_4849_1792,chunk_4849_1792]; decide +kernel

private theorem prefix_4849_2304 : affineMoments 1048575 4849 20396 2304 = ![2655360,4076862720,0,4274894288192640,7384879882852785600,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 2048 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (2048+d) :=
      moments_add _ _ _ 2048 256
    _ = _ := by rw [prefix_4849_2048,chunk_4849_2048]; decide +kernel

private theorem prefix_4849_2560 : affineMoments 1048575 4849 20396 2560 = ![3278080,5592404480,0,5864052731413760,11256049217948712320,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 2304 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (2304+d) :=
      moments_add _ _ _ 2304 256
    _ = _ := by rw [prefix_4849_2304,chunk_4849_2304]; decide +kernel

private theorem prefix_4849_2816 : affineMoments 1048575 4849 20396 2816 = ![3966336,7443490560,0,7805054392206720,16480372349144489280,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 2560 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (2560+d) :=
      moments_add _ _ _ 2560 256
    _ = _ := by rw [prefix_4849_2560,chunk_4849_2560]; decide +kernel

private theorem prefix_4849_3072 : affineMoments 1048575 4849 20396 3072 = ![4720128,9663675392,0,10133083592328704,23341558054929169664,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 2816 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (2816+d) :=
      moments_add _ _ _ 2816 256
    _ = _ := by rw [prefix_4849_2816,chunk_4849_2816]; decide +kernel

private theorem prefix_4849_3328 : affineMoments 1048575 4849 20396 3328 = ![5539456,12286513408,0,12883324653536896,32150336672901323968,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 3072 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (3072+d) :=
      moments_add _ _ _ 3072 256
    _ = _ := by rw [prefix_4849_3072,chunk_4849_3072]; decide +kernel

private theorem prefix_4849_3584 : affineMoments 1048575 4849 20396 3584 = ![6424320,15345559040,0,16090961897588480,43244460099769040000,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 3328 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (3328+d) :=
      moments_add _ _ _ 3328 256
    _ = _ := by rw [prefix_4849_3328,chunk_4849_3328]; decide +kernel

private theorem prefix_4849_3840 : affineMoments 1048575 4849 20396 3840 = ![7374720,18874366720,0,19791179646240640,56988701791349922880,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 3584 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (3584+d) :=
      moments_add _ _ _ 3584 256
    _ = _ := by rw [prefix_4849_3584,chunk_4849_3584]; decide +kernel

private theorem prefix_4849_4096 : affineMoments 1048575 4849 20396 4096 = ![8390656,22906490880,0,24019162221250560,73774856762571095040,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 3840 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (3840+d) :=
      moments_add _ _ _ 3840 256
    _ = _ := by rw [prefix_4849_3840,chunk_4849_3840]; decide +kernel

private theorem prefix_4849_4352 : affineMoments 1048575 4849 20396 4352 = ![9472128,27475485952,0,28810093944375424,94021741587469196224,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 4096 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (4096+d) :=
      moments_add _ _ _ 4096 256
    _ = _ := by rw [prefix_4849_4096,chunk_4849_4096]; decide +kernel

private theorem prefix_4849_4608 : affineMoments 1048575 4849 20396 4608 = ![10619136,32614906368,0,34199159137372416,118175194399190383488,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 4352 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (4352+d) :=
      moments_add _ _ _ 4352 256
    _ = _ := by rw [prefix_4849_4352,chunk_4849_4352]; decide +kernel

private theorem prefix_4849_4864 : affineMoments 1048575 4849 20396 4864 = ![11831568,38357762408,0,40220971538358968,146705302707937951908,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 4608 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (4608+d) :=
      moments_add _ _ _ 4608 256
    _ = _ := by rw [prefix_4849_4608,chunk_4849_4608]; decide +kernel

private theorem prefix_4849_5120 : affineMoments 1048575 4849 20396 5120 = ![13073040,44554569960,0,46718786007558840,179146253292846109860,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 4864 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (4864+d) :=
      moments_add _ _ _ 4864 256
    _ = _ := by rw [prefix_4849_4864,chunk_4849_4864]; decide +kernel

private theorem prefix_4849_5376 : affineMoments 1048575 4849 20396 5376 = ![14314512,51069194344,0,53549855261373112,214999398881313351844,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 5120 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (5120+d) :=
      moments_add _ _ _ 5120 256
    _ = _ := by rw [prefix_4849_5120,chunk_4849_5120]; decide +kernel

private theorem prefix_4849_5632 : affineMoments 1048575 4849 20396 5632 = ![15555984,57901635560,0,60714179299801784,254435365923062250660,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 5376 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (5376+d) :=
      moments_add _ _ _ 5376 256
    _ = _ := by rw [prefix_4849_5376,chunk_4849_5376]; decide +kernel

private theorem prefix_4849_5888 : affineMoments 1048575 4849 20396 5888 = ![16797456,65051893608,0,68211758122844856,297624780867815379108,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 5632 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (5632+d) :=
      moments_add _ _ _ 5632 256
    _ = _ := by rw [prefix_4849_5632,chunk_4849_5632]; decide +kernel

private theorem prefix_4849_6144 : affineMoments 1048575 4849 20396 6144 = ![18038928,72519968488,0,76042591730502328,344738270165295309988,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 5888 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (5888+d) :=
      moments_add _ _ _ 5888 256
    _ = _ := by rw [prefix_4849_5888,chunk_4849_5888]; decide +kernel

private theorem prefix_4849_6400 : affineMoments 1048575 4849 20396 6400 = ![19280400,80305860200,0,84206680122774200,395946460265224616100,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 6144 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (6144+d) :=
      moments_add _ _ _ 6144 256
    _ = _ := by rw [prefix_4849_6144,chunk_4849_6144]; decide +kernel

private theorem prefix_4849_6656 : affineMoments 1048575 4849 20396 6656 = ![20521872,88409568744,0,92704023299660472,451419977617325870244,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 6400 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (6400+d) :=
      moments_add _ _ _ 6400 256
    _ = _ := by rw [prefix_4849_6400,chunk_4849_6400]; decide +kernel

private theorem prefix_4849_6912 : affineMoments 1048575 4849 20396 6912 = ![21763344,96831094120,0,101534621261161144,511329448671321645220,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 6656 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (6656+d) :=
      moments_add _ _ _ 6656 256
    _ = _ := by rw [prefix_4849_6656,chunk_4849_6656]; decide +kernel

private theorem prefix_4849_7168 : affineMoments 1048575 4849 20396 7168 = ![23004816,105570436328,0,110698474007276216,575845499876934513828,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 6912 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (6912+d) :=
      moments_add _ _ _ 6912 256
    _ = _ := by rw [prefix_4849_6912,chunk_4849_6912]; decide +kernel

private theorem prefix_4849_7424 : affineMoments 1048575 4849 20396 7424 = ![24246288,114627595368,0,120195581538005688,645138757683887048868,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 7168 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (7168+d) :=
      moments_add _ _ _ 7168 256
    _ = _ := by rw [prefix_4849_7168,chunk_4849_7168]; decide +kernel

private theorem prefix_4849_7680 : affineMoments 1048575 4849 20396 7680 = ![25487760,124002571240,0,130025943853349560,719379848541901823140,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 7424 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (7424+d) :=
      moments_add _ _ _ 7424 256
    _ = _ := by rw [prefix_4849_7424,chunk_4849_7424]; decide +kernel

private theorem prefix_4849_7936 : affineMoments 1048575 4849 20396 7936 = ![26729232,133695363944,0,140189560953307832,798739398900701409444,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 7680 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (7680+d) :=
      moments_add _ _ _ 7680 256
    _ = _ := by rw [prefix_4849_7680,chunk_4849_7680]; decide +kernel

private theorem prefix_4849_8192 : affineMoments 1048575 4849 20396 8192 = ![27970704,143705973480,0,150686432837880504,883388035210008380580,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 7936 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (7936+d) :=
      moments_add _ _ _ 7936 256
    _ = _ := by rw [prefix_4849_7936,chunk_4849_7936]; decide +kernel

private theorem prefix_4849_8448 : affineMoments 1048575 4849 20396 8448 = ![29212176,154034399848,0,161516559507067576,973496383919545309348,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 8192 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (8192+d) :=
      moments_add _ _ _ 8192 256
    _ = _ := by rw [prefix_4849_8192,chunk_4849_8192]; decide +kernel

private theorem prefix_4849_8704 : affineMoments 1048575 4849 20396 8704 = ![30453648,164680643048,0,172679940960869048,1069235071479034768548,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 8448 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (8448+d) :=
      moments_add _ _ _ 8448 256
    _ = _ := by rw [prefix_4849_8448,chunk_4849_8448]; decide +kernel

private theorem prefix_4849_8960 : affineMoments 1048575 4849 20396 8960 = ![31695120,175644703080,0,184176577199284920,1170774724338199330980,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 8704 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (8704+d) :=
      moments_add _ _ _ 8704 256
    _ = _ := by rw [prefix_4849_8704,chunk_4849_8704]; decide +kernel

private theorem prefix_4849_9216 : affineMoments 1048575 4849 20396 9216 = ![32936592,186926579944,0,196006468222315192,1278285968946761569444,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 8960 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (8960+d) :=
      moments_add _ _ _ 8960 256
    _ = _ := by rw [prefix_4849_8960,chunk_4849_8960]; decide +kernel

private theorem prefix_4849_9472 : affineMoments 1048575 4849 20396 9472 = ![34178064,198526273640,0,208169614029959864,1391939431754444056740,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 9216 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (9216+d) :=
      moments_add _ _ _ 9216 256
    _ = _ := by rw [prefix_4849_9216,chunk_4849_9216]; decide +kernel

private theorem prefix_4849_9728 : affineMoments 1048575 4849 20396 9728 = ![35419536,210443784168,0,220666014622218936,1511905739210969365668,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 9472 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (9472+d) :=
      moments_add _ _ _ 9472 256
    _ = _ := by rw [prefix_4849_9472,chunk_4849_9472]; decide +kernel

private theorem prefix_4849_9984 : affineMoments 1048575 4849 20396 9984 = ![36661008,222679111528,0,233495669999092408,1638355517766060069028,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 9728 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (9728+d) :=
      moments_add _ _ _ 9728 256
    _ = _ := by rw [prefix_4849_9728,chunk_4849_9728]; decide +kernel

private theorem prefix_4849_10240 : affineMoments 1048575 4849 20396 10240 = ![37902480,235232255720,0,246658580160580280,1771459393869438739620,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 9984 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (9984+d) :=
      moments_add _ _ _ 9984 256
    _ = _ := by rw [prefix_4849_9984,chunk_4849_9984]; decide +kernel

private theorem prefix_4849_10496 : affineMoments 1048575 4849 20396 10496 = ![39143952,248103216744,0,260154745106682552,1911387993970827950244,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 10240 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (10240+d) :=
      moments_add _ _ _ 10240 256
    _ = _ := by rw [prefix_4849_10240,chunk_4849_10240]; decide +kernel

private theorem prefix_4849_10752 : affineMoments 1048575 4849 20396 10752 = ![40385424,261291994600,0,273984164837399224,2058311944519950273700,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 10496 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (10496+d) :=
      moments_add _ _ _ 10496 256
    _ = _ := by rw [prefix_4849_10496,chunk_4849_10496]; decide +kernel

private theorem prefix_4849_11008 : affineMoments 1048575 4849 20396 11008 = ![41626896,274798589288,0,288146839352730296,2212401871966528282788,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 10752 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (10752+d) :=
      moments_add _ _ _ 10752 256
    _ = _ := by rw [prefix_4849_10752,chunk_4849_10752]; decide +kernel

private theorem prefix_4849_11264 : affineMoments 1048575 4849 20396 11264 = ![42868368,288623000808,0,302642768652675768,2373828402760284550308,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 11008 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (11008+d) :=
      moments_add _ _ _ 11008 256
    _ = _ := by rw [prefix_4849_11008,chunk_4849_11008]; decide +kernel

private theorem prefix_4849_11520 : affineMoments 1048575 4849 20396 11520 = ![44109840,302765229160,0,317471952737235640,2542762163350941649060,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 11264 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (11264+d) :=
      moments_add _ _ _ 11264 256
    _ = _ := by rw [prefix_4849_11264,chunk_4849_11264]; decide +kernel

private theorem prefix_4849_11776 : affineMoments 1048575 4849 20396 11776 = ![45351312,317225274344,0,332634391606409912,2719373780188222151844,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 11520 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (11520+d) :=
      moments_add _ _ _ 11520 256
    _ = _ := by rw [prefix_4849_11520,chunk_4849_11520]; decide +kernel

private theorem prefix_4849_12032 : affineMoments 1048575 4849 20396 12032 = ![46592784,332003136360,0,348130085260198584,2903833879721848631460,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 11776 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (11776+d) :=
      moments_add _ _ _ 11776 256
    _ = _ := by rw [prefix_4849_11776,chunk_4849_11776]; decide +kernel

private theorem prefix_4849_12288 : affineMoments 1048575 4849 20396 12288 = ![47834256,347098815208,0,363959033698601656,3096313088401543660708,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 12032 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (12032+d) :=
      moments_add _ _ _ 12032 256
    _ = _ := by rw [prefix_4849_12032,chunk_4849_12032]; decide +kernel

private theorem prefix_4849_12544 : affineMoments 1048575 4849 20396 12544 = ![49075728,362512310888,0,380121236921619128,3296982032677029812388,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 12288 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (12288+d) :=
      moments_add _ _ _ 12288 256
    _ = _ := by rw [prefix_4849_12288,chunk_4849_12288]; decide +kernel

private theorem prefix_4849_12800 : affineMoments 1048575 4849 20396 12800 = ![50317200,378243623400,0,396616694929251000,3506011338998029659300,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 12544 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (12544+d) :=
      moments_add _ _ _ 12544 256
    _ = _ := by rw [prefix_4849_12544,chunk_4849_12544]; decide +kernel

private theorem prefix_4849_13056 : affineMoments 1048575 4849 20396 13056 = ![51558672,394292752744,0,413445407721497272,3723571633814265774244,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 12800 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (12800+d) :=
      moments_add _ _ _ 12800 256
    _ = _ := by rw [prefix_4849_12800,chunk_4849_12800]; decide +kernel

private theorem prefix_4849_13312 : affineMoments 1048575 4849 20396 13312 = ![52800144,410659698920,0,430607375298357944,3949833543575460730020,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 13056 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (13056+d) :=
      moments_add _ _ _ 13056 256
    _ = _ := by rw [prefix_4849_13056,chunk_4849_13056]; decide +kernel

private theorem prefix_4849_13568 : affineMoments 1048575 4849 20396 13568 = ![54041616,427344461928,0,448102597659833016,4184967694731337099428,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 13312 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (13312+d) :=
      moments_add _ _ _ 13312 256
    _ = _ := by rw [prefix_4849_13312,chunk_4849_13312]; decide +kernel

private theorem prefix_4849_13824 : affineMoments 1048575 4849 20396 13824 = ![55283088,444347041768,0,465931074805922488,4429144713731617455268,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 13568 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (13568+d) :=
      moments_add _ _ _ 13568 256
    _ = _ := by rw [prefix_4849_13568,chunk_4849_13568]; decide +kernel

private theorem prefix_4849_14080 : affineMoments 1048575 4849 20396 14080 = ![56524560,461667438440,0,484092806736626360,4682535227026024370340,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 13824 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (13824+d) :=
      moments_add _ _ _ 13824 256
    _ = _ := by rw [prefix_4849_13824,chunk_4849_13824]; decide +kernel

private theorem prefix_4849_14336 : affineMoments 1048575 4849 20396 14336 = ![57766032,479305651944,0,502587793451944632,4945309861064280417444,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 14080 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (14080+d) :=
      moments_add _ _ _ 14080 256
    _ = _ := by rw [prefix_4849_14080,chunk_4849_14080]; decide +kernel

private theorem prefix_4849_14592 : affineMoments 1048575 4849 20396 14592 = ![59007504,497261682280,0,521416034951877304,5217639242296108169380,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 14336 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (14336+d) :=
      moments_add _ _ _ 14336 256
    _ = _ := by rw [prefix_4849_14336,chunk_4849_14336]; decide +kernel

private theorem prefix_4849_14848 : affineMoments 1048575 4849 20396 14848 = ![60248976,515535529448,0,540577531236424376,5499693997171230198948,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 14592 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (14592+d) :=
      moments_add _ _ _ 14592 256
    _ = _ := by rw [prefix_4849_14592,chunk_4849_14592]; decide +kernel

private theorem prefix_4849_15104 : affineMoments 1048575 4849 20396 15104 = ![61490448,534127193448,0,560072282305585848,5791644752139369078948,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 14848 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (14848+d) :=
      moments_add _ _ _ 14848 256
    _ = _ := by rw [prefix_4849_14848,chunk_4849_14848]; decide +kernel

private theorem prefix_4849_15360 : affineMoments 1048575 4849 20396 15360 = ![62731920,553036674280,0,579900288159361720,6093662133650247382180,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 15104 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (15104+d) :=
      moments_add _ _ _ 15104 256
    _ = _ := by rw [prefix_4849_15104,chunk_4849_15104]; decide +kernel

private theorem prefix_4849_15616 : affineMoments 1048575 4849 20396 15616 = ![63973392,572263971944,0,600061548797751992,6405916768153587681444,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 15360 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (15360+d) :=
      moments_add _ _ _ 15360 256
    _ = _ := by rw [prefix_4849_15360,chunk_4849_15360]; decide +kernel

private theorem prefix_4849_15872 : affineMoments 1048575 4849 20396 15872 = ![65214864,591809086440,0,620556064220756664,6728579282099112549540,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 15616 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (15616+d) :=
      moments_add _ _ _ 15616 256
    _ = _ := by rw [prefix_4849_15616,chunk_4849_15616]; decide +kernel

private theorem prefix_4849_16128 : affineMoments 1048575 4849 20396 16128 = ![66456336,611672017768,0,641383834428375736,7061820301936544559268,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 15872 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (15872+d) :=
      moments_add _ _ _ 15872 256
    _ = _ := by rw [prefix_4849_15872,chunk_4849_15872]; decide +kernel

private theorem prefix_4849_16384 : affineMoments 1048575 4849 20396 16384 = ![67697808,631852765928,0,662544859420609208,7405810454115606283428,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 16128 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (16128+d) :=
      moments_add _ _ _ 16128 256
    _ = _ := by rw [prefix_4849_16128,chunk_4849_16128]; decide +kernel

private theorem prefix_4849_16640 : affineMoments 1048575 4849 20396 16640 = ![68939280,652351330920,0,684039139197457080,7760720365086020294820,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 16384 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (16384+d) :=
      moments_add _ _ _ 16384 256
    _ = _ := by rw [prefix_4849_16384,chunk_4849_16384]; decide +kernel

private theorem prefix_4849_16896 : affineMoments 1048575 4849 20396 16896 = ![70180752,673167712744,0,705866673758919352,8126720661297509166244,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 16640 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (16640+d) :=
      moments_add _ _ _ 16640 256
    _ = _ := by rw [prefix_4849_16640,chunk_4849_16640]; decide +kernel

private theorem prefix_4849_17152 : affineMoments 1048575 4849 20396 17152 = ![71422224,694301911400,0,728027463104996024,8503981969199795470500,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 16896 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (16896+d) :=
      moments_add _ _ _ 16896 256
    _ = _ := by rw [prefix_4849_16896,chunk_4849_16896]; decide +kernel

private theorem prefix_4849_17408 : affineMoments 1048575 4849 20396 17408 = ![72663696,715753926888,0,750521507235687096,8892674915242601780388,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 17152 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (17152+d) :=
      moments_add _ _ _ 17152 256
    _ = _ := by rw [prefix_4849_17152,chunk_4849_17152]; decide +kernel

private theorem prefix_4849_17664 : affineMoments 1048575 4849 20396 17664 = ![73905168,737523759208,0,773348806150992568,9292970125875650668708,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 17408 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (17408+d) :=
      moments_add _ _ _ 17408 256
    _ = _ := by rw [prefix_4849_17408,chunk_4849_17408]; decide +kernel

private theorem prefix_4849_17920 : affineMoments 1048575 4849 20396 17920 = ![75146640,759611408360,0,796509359850912440,9705038227548664708260,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 17664 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (17664+d) :=
      moments_add _ _ _ 17664 256
    _ = _ := by rw [prefix_4849_17664,chunk_4849_17664]; decide +kernel

private theorem prefix_4849_18176 : affineMoments 1048575 4849 20396 18176 = ![76388112,782016874344,0,820003168335446712,10129049846711366471844,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 17920 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (17920+d) :=
      moments_add _ _ _ 17920 256
    _ = _ := by rw [prefix_4849_17920,chunk_4849_17920]; decide +kernel

private theorem prefix_4849_18432 : affineMoments 1048575 4849 20396 18432 = ![77629584,804740157160,0,843830231604595384,10565175609813478532260,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 18176 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (18176+d) :=
      moments_add _ _ _ 18176 256
    _ = _ := by rw [prefix_4849_18176,chunk_4849_18176]; decide +kernel

private theorem prefix_4849_18688 : affineMoments 1048575 4849 20396 18688 = ![78871056,827781256808,0,867990549658358456,11013586143304723462308,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 18432 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (18432+d) :=
      moments_add _ _ _ 18432 256
    _ = _ := by rw [prefix_4849_18432,chunk_4849_18432]; decide +kernel

private theorem prefix_4849_18944 : affineMoments 1048575 4849 20396 18944 = ![80112528,851140173288,0,892484122496735928,11474452073634823834788,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 18688 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (18688+d) :=
      moments_add _ _ _ 18688 256
    _ = _ := by rw [prefix_4849_18688,chunk_4849_18688]; decide +kernel

private theorem prefix_4849_19200 : affineMoments 1048575 4849 20396 19200 = ![81354000,874816906600,0,917310950119727800,11947944027253502222500,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 18944 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (18944+d) :=
      moments_add _ _ _ 18944 256
    _ = _ := by rw [prefix_4849_18944,chunk_4849_18944]; decide +kernel

private theorem prefix_4849_19456 : affineMoments 1048575 4849 20396 19456 = ![82595472,898811456744,0,942471032527334072,12434232630610481198244,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 19200 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (19200+d) :=
      moments_add _ _ _ 19200 256
    _ = _ := by rw [prefix_4849_19200,chunk_4849_19200]; decide +kernel

private theorem prefix_4849_19712 : affineMoments 1048575 4849 20396 19712 = ![83836944,923123823720,0,967964369719554744,12933488510155483334820,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 19456 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (19456+d) :=
      moments_add _ _ _ 19456 256
    _ = _ := by rw [prefix_4849_19456,chunk_4849_19456]; decide +kernel

private theorem prefix_4849_19968 : affineMoments 1048575 4849 20396 19968 = ![85078416,947754007528,0,993790961696389816,13445882292338231205028,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 19712 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (19712+d) :=
      moments_add _ _ _ 19712 256
    _ = _ := by rw [prefix_4849_19712,chunk_4849_19712]; decide +kernel

private theorem prefix_4849_20224 : affineMoments 1048575 4849 20396 20224 = ![86319888,972702008168,0,1019950808457839288,13971584603608447381668,0,0,0] := by
  calc
    _ = affineMoments 1048575 4849 20396 19968 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (19968+d) :=
      moments_add _ _ _ 19968 256
    _ = _ := by rw [prefix_4849_19968,chunk_4849_19968]; decide +kernel

private theorem prefix_4849_20480 : affineMoments 1048575 4849 20396 20480 = ![87557874,997896531130,16711324,1046369152363175194,14509237150651474373575,358374665046083399,341773078724,928914420] := by
  calc
    _ = affineMoments 1048575 4849 20396 20224 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (20224+d) :=
      moments_add _ _ _ 20224 256
    _ = _ := by rw [prefix_4849_20224,chunk_4849_20224]; decide +kernel

private theorem prefix_4849_20736 : affineMoments 1048575 4849 20396 20736 = ![88745202,1022362994874,266433180,1072024071580299162,15037897488646567772679,5760980307679031175,5494104840900,59933701620] := by
  calc
    _ = affineMoments 1048575 4849 20396 20480 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (20480+d) :=
      moments_add _ _ _ 20480 256
    _ = _ := by rw [prefix_4849_20480,chunk_4849_20480]; decide +kernel

private theorem prefix_4849_20992 : affineMoments 1048575 4849 20396 20992 = ![89866994,1045766104250,789472924,1096563984013214234,15549861791348671535175,17209229028046985159,16412017353924,309927596020] := by
  calc
    _ = affineMoments 1048575 4849 20396 20736 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (20736+d) :=
      moments_add _ _ _ 20736 256
    _ = _ := by rw [prefix_4849_20736,chunk_4849_20736]; decide +kernel

private theorem prefix_4849_21248 : affineMoments 1048575 4849 20396 21248 = ![90923250,1068072304826,1552276124,1119953705340163226,16043816100000919858823,34106781495843667975,32526796549828,866572724724] := by
  calc
    _ = affineMoments 1048575 4849 20396 20992 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (20992+d) :=
      moments_add _ _ _ 20992 256
    _ = _ := by rw [prefix_4849_20992,chunk_4849_20992]; decide +kernel

private theorem prefix_4849_21504 : affineMoments 1048575 4849 20396 21504 = ![91913970,1089248042170,2521288348,1142158051239388954,16518419434287337424071,55830276821653284935,53243958556868,1819761411060] := by
  calc
    _ = affineMoments 1048575 4849 20396 21248 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (21248+d) :=
      moments_add _ _ _ 21248 256
    _ = _ := by rw [prefix_4849_21248,chunk_4849_21248]; decide +kernel

private theorem prefix_4849_21760 : affineMoments 1048575 4849 20396 21760 = ![92839154,1109259761850,3662955164,1163141837389134234,16972303792332839394055,81729332556950524039,77943249699524,3233616174580] := by
  calc
    _ = affineMoments 1048575 4849 20396 21504 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (21504+d) :=
      moments_add _ _ _ 21504 256
    _ = _ := by rw [prefix_4849_21504,chunk_4849_21504]; decide +kernel

private theorem prefix_4849_22016 : affineMoments 1048575 4849 20396 22016 = ![93698802,1128073909434,4943722140,1182869879467641882,17404074150703231414599,111126544694100555975,105978646498500,5146489731060] := by
  calc
    _ = affineMoments 1048575 4849 20396 21760 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (21760+d) :=
      moments_add _ _ _ 21760 256
    _ = _ := by rw [prefix_4849_21760,chunk_4849_21760]; decide +kernel

private theorem prefix_4849_22272 : affineMoments 1048575 4849 20396 22272 = ![94492914,1145656930490,6330034844,1201306993153154714,17812308464405209614215,143317487666359034119,136678355670724,7570964992500] := by
  calc
    _ = affineMoments 1048575 4849 20396 22016 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (22016+d) :=
      moments_add _ _ _ 22016 256
    _ = _ := by rw [prefix_4849_22016,chunk_4849_22016]; decide +kernel

private theorem prefix_4849_22528 : affineMoments 1048575 4849 20396 22528 = ![95221490,1161975270586,7788338844,1218417994123915546,18195557666886360604103,177570714347872094535,169344814129348,10493855067124] := by
  calc
    _ = affineMoments 1048575 4849 20396 22272 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (22272+d) :=
      moments_add _ _ _ 22272 256
    _ = _ := by rw [prefix_4849_22272,chunk_4849_22272]; decide +kernel

private theorem prefix_4849_22784 : affineMoments 1048575 4849 20396 22784 = ![95884530,1176995375290,9285079708,1234167698058167194,18552345670035161478151,213127756053676355975,203254688983748,13876203259380] := by
  calc
    _ = affineMoments 1048575 4849 20396 22528 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (22528+d) :=
      moments_add _ _ _ 22528 256
    _ = _ := by rw [prefix_4849_22528,chunk_4849_22528]; decide +kernel

private theorem prefix_4849_23040 : affineMoments 1048575 4849 20396 23040 = ![96482034,1190683690170,10786703004,1248520920634152474,18881169364180979812935,249203122539698919879,237658877539524,17653283069940] := by
  calc
    _ = affineMoments 1048575 4849 20396 22784 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (22784+d) :=
      moments_add _ _ _ 22784 256
    _ = _ := by rw [prefix_4849_22784,chunk_4849_22784]; decide +kernel

private theorem prefix_4849_23296 : affineMoments 1048575 4849 20396 23296 = ![97014002,1203006660794,12259654300,1261442477530114202,19180498618094073667719,284984302002757370375,271782507298500,21734598195700] := by
  calc
    _ = affineMoments 1048575 4849 20396 23040 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (23040+d) :=
      moments_add _ _ _ 23040 256
    _ = _ := by rw [prefix_4849_23040,chunk_4849_23040]; decide +kernel

private theorem prefix_4849_23552 : affineMoments 1048575 4849 20396 23552 = ![97480434,1213930732730,13670379164,1272897184424295194,19448776278985591584455,319631761080559774279,304824935958724,26003882529780] := by
  calc
    _ = affineMoments 1048575 4849 20396 23296 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (23296+d) :=
      moments_add _ _ _ 23296 256
    _ = _ := by rw [prefix_4849_23296,chunk_4849_23296]; decide +kernel

private theorem prefix_4849_23808 : affineMoments 1048575 4849 20396 23808 = ![97881330,1223422351546,14985323164,1282849856994938266,19684418172507572587783,352278944851704681095,335959751414468,30319100161524] := by
  calc
    _ = affineMoments 1048575 4849 20396 23552 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (23552+d) :=
      moments_add _ _ _ 23552 256
    _ = _ := by rw [prefix_4849_23552,chunk_4849_23552]; decide +kernel

private theorem prefix_4849_24064 : affineMoments 1048575 4849 20396 24064 = ![98216690,1231447962810,16170931868,1291265310920286234,19885813102752946185031,382032276835681123015,364334771756228,34512445376500] := by
  calc
    _ = affineMoments 1048575 4849 20396 23808 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (23808+d) :=
      moments_add _ _ _ 23808 256
    _ = _ := by rw [prefix_4849_23808,chunk_4849_23808]; decide +kernel

private theorem prefix_4849_24320 : affineMoments 1048575 4849 20396 24320 = ![98486514,1237974012090,17193650844,1298108361878581914,20051322852255532366215,407971158992868614919,389072045270724,38390342656500] := by
  calc
    _ = affineMoments 1048575 4849 20396 24064 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (24064+d) :=
      moments_add _ _ _ 24064 256
    _ = _ := by rw [prefix_4849_24064,chunk_4849_24064]; decide +kernel

private theorem prefix_4849_24576 : affineMoments 1048575 4849 20396 24576 = ![98690802,1242966944954,18019925660,1303343825548068122,20179282181990041604039,429147971724537154375,409267850440900,41733446679540] := by
  calc
    _ = affineMoments 1048575 4849 20396 24320 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (24320+d) :=
      moments_add _ _ _ 24320 256
    _ = _ := by rw [prefix_4849_24320,chunk_4849_24320]; decide +kernel

private theorem prefix_4849_24832 : affineMoments 1048575 4849 20396 24832 = ![98829554,1246393206970,18616201884,1306936517606987674,20267998831372074853895,444588073872847221639,423992695945924,44296642319860] := by
  calc
    _ = affineMoments 1048575 4849 20396 24576 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (24576+d) :=
      moments_add _ _ _ 24576 256
    _ = _ := by rw [prefix_4849_24576,chunk_4849_24576]; decide +kernel

private theorem prefix_4849_25088 : affineMoments 1048575 4849 20396 25088 = ![98902770,1248219243706,18948925084,1308851253733583386,20315753518258123553863,453289802720849779655,432291320661188,45809044647924] := by
  calc
    _ = affineMoments 1048575 4849 20396 24832 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4849 20396 (24832+d) :=
      moments_add _ _ _ 24832 256
    _ = _ := by rw [prefix_4849_24832,chunk_4849_24832]; decide +kernel

theorem cofactor_moments : affineMoments 1048575 4849 20396 25246 = ![98915252,1248533043319,19008141825,1309180296102917002,20324025717805774988894,454850854103572782750,433780056962125,46089996299425] := by
  calc
    _ = affineMoments 1048575 4849 20396 25088 + ∑ d∈Finset.range 158,affineMomentAt 1048575 4849 20396 (25088+d) :=
      moments_add _ _ _ 25088 158
    _ = _ := by rw [prefix_4849_25088,chunk_4849_25088]; decide +kernel

end ProximityPrize.SubmissionBinaryLower.B6407BetaMarked
