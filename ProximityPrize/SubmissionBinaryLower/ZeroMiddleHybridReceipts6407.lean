import ProximityPrize.SubmissionBinaryLower.GradedShearAffineMoments6407
import ProximityPrize.SubmissionBinaryLower.LocalMoments
import ProximityPrize.SubmissionBinaryLower.B6401IntSmallCerts
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid

open B6407GradedShear B6402LocalMoments B6401ContactKerD
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

private theorem moment_add (w s J a b : ℕ) :
    affineMoments w s J (a+b)=affineMoments w s J a+
      ∑ d∈Finset.range b,affineMomentAt w s J (a+d) := by
  unfold affineMoments
  rw [Finset.sum_range_add]

private def localSlice (m s q : ℕ) :=
  let n:=m-q
  basic q n + (if q+1≤s then basic (q+1) n else 0) +
      (if q+2≤s then high q n (s-q+1-2) else 0)

private theorem sum_add (f : ℕ→ℕ) (a b av bv : ℕ)
    (left : (∑ j∈Finset.range a,f j)=av)
    (right : (∑ j∈Finset.range b,f (a+j))=bv) :
    (∑ j∈Finset.range (a+b),f j)=av+bv := by
  rw [Finset.sum_range_add,left,right]

private theorem chunk_2760_0 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (0+d)) = ![32896,5592320,0,5863964147840,1122949134311360,0,0,0] := by decide +kernel

private theorem chunk_2760_256 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (256+d)) = ![98432,39146752,0,41048285905024,16867898760961984,0,0,0] := by decide +kernel

private theorem chunk_2760_512 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (512+d)) = ![163968,106255616,0,111416929419392,73127594891009984,0,0,0] := by decide +kernel

private theorem chunk_2760_768 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (768+d)) = ![229504,206918912,0,216969894690944,196923596633972672,0,0,0] := by decide +kernel

private theorem chunk_2760_1024 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (1024+d)) = ![295040,341136640,0,357707181719680,415277463099367360,0,0,0] := by decide +kernel

private theorem chunk_2760_1280 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (1280+d)) = ![360576,508908800,0,533628790505600,755210753396711360,0,0,0] := by decide +kernel

private theorem chunk_2760_1536 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (1536+d)) = ![426112,710235392,0,744734721048704,1243745026635521984,0,0,0] := by decide +kernel

private theorem chunk_2760_1792 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (1792+d)) = ![491648,945116416,0,991024973348992,1907901841925316544,0,0,0] := by decide +kernel

private theorem chunk_2760_2048 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (2048+d)) = ![557184,1213551872,0,1272499547406464,2774702758375612352,0,0,0] := by decide +kernel

private theorem chunk_2760_2304 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (2304+d)) = ![622720,1515541760,0,1589158443221120,3871169335095926720,0,0,0] := by decide +kernel

private theorem chunk_2760_2560 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (2560+d)) = ![686688,1846700636,0,1936403198207600,5211461684252863790,0,0,0] := by decide +kernel

private theorem chunk_2760_2816 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (2816+d)) = ![706688,2080136064,0,2181177698256000,6424343227469187840,0,0,0] := by decide +kernel

private theorem chunk_2760_3072 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (3072+d)) = ![706688,2261048192,0,2370877632873600,7589669641851882240,0,0,0] := by decide +kernel

private theorem chunk_2760_3328 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (3328+d)) = ![706688,2441960320,0,2560577567491200,8852122422758787840,0,0,0] := by decide +kernel

private theorem chunk_2760_3584 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (3584+d)) = ![706688,2622872448,0,2750277502108800,10211701570189904640,0,0,0] := by decide +kernel

private theorem chunk_2760_3840 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (3840+d)) = ![706688,2803784576,0,2939977436726400,11668407084145232640,0,0,0] := by decide +kernel

private theorem chunk_2760_4096 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (4096+d)) = ![706688,2984696704,0,3129677371344000,13222238964624771840,0,0,0] := by decide +kernel

private theorem chunk_2760_4352 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (4352+d)) = ![706688,3165608832,0,3319377305961600,14873197211628522240,0,0,0] := by decide +kernel

private theorem chunk_2760_4608 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (4608+d)) = ![706688,3346520960,0,3509077240579200,16621281825156483840,0,0,0] := by decide +kernel

private theorem chunk_2760_4864 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (4864+d)) = ![706688,3527433088,0,3698777175196800,18466492805208656640,0,0,0] := by decide +kernel

private theorem chunk_2760_5120 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (5120+d)) = ![706688,3708345216,0,3888477109814400,20408830151785040640,0,0,0] := by decide +kernel

private theorem chunk_2760_5376 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (5376+d)) = ![706688,3889257344,0,4078177044432000,22448293864885635840,0,0,0] := by decide +kernel

private theorem chunk_2760_5632 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (5632+d)) = ![706688,4070169472,0,4267876979049600,24584883944510442240,0,0,0] := by decide +kernel

private theorem chunk_2760_5888 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (5888+d)) = ![706688,4251081600,0,4457576913667200,26818600390659459840,0,0,0] := by decide +kernel

private theorem chunk_2760_6144 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (6144+d)) = ![706688,4431993728,0,4647276848284800,29149443203332688640,0,0,0] := by decide +kernel

private theorem chunk_2760_6400 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (6400+d)) = ![706688,4612905856,0,4836976782902400,31577412382530128640,0,0,0] := by decide +kernel

private theorem chunk_2760_6656 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (6656+d)) = ![706688,4793817984,0,5026676717520000,34102507928251779840,0,0,0] := by decide +kernel

private theorem chunk_2760_6912 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (6912+d)) = ![706688,4974730112,0,5216376652137600,36724729840497642240,0,0,0] := by decide +kernel

private theorem chunk_2760_7168 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (7168+d)) = ![706688,5155642240,0,5406076586755200,39444078119267715840,0,0,0] := by decide +kernel

private theorem chunk_2760_7424 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (7424+d)) = ![706688,5336554368,0,5595776521372800,42260552764562000640,0,0,0] := by decide +kernel

private theorem chunk_2760_7680 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (7680+d)) = ![706688,5517466496,0,5785476455990400,45174153776380496640,0,0,0] := by decide +kernel

private theorem chunk_2760_7936 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (7936+d)) = ![706688,5698378624,0,5975176390608000,48184881154723203840,0,0,0] := by decide +kernel

private theorem chunk_2760_8192 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (8192+d)) = ![706688,5879290752,0,6164876325225600,51292734899590122240,0,0,0] := by decide +kernel

private theorem chunk_2760_8448 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (8448+d)) = ![706688,6060202880,0,6354576259843200,54497715010981251840,0,0,0] := by decide +kernel

private theorem chunk_2760_8704 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (8704+d)) = ![706688,6241115008,0,6544276194460800,57799821488896592640,0,0,0] := by decide +kernel

private theorem chunk_2760_8960 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (8960+d)) = ![706688,6422027136,0,6733976129078400,61199054333336144640,0,0,0] := by decide +kernel

private theorem chunk_2760_9216 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (9216+d)) = ![706688,6602939264,0,6923676063696000,64695413544299907840,0,0,0] := by decide +kernel

private theorem chunk_2760_9472 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (9472+d)) = ![706688,6783851392,0,7113375998313600,68288899121787882240,0,0,0] := by decide +kernel

private theorem chunk_2760_9728 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (9728+d)) = ![706688,6964763520,0,7303075932931200,71979511065800067840,0,0,0] := by decide +kernel

private theorem chunk_2760_9984 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (9984+d)) = ![706688,7145675648,0,7492775867548800,75767249376336464640,0,0,0] := by decide +kernel

private theorem chunk_2760_10240 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (10240+d)) = ![706688,7326587776,0,7682475802166400,79652114053397072640,0,0,0] := by decide +kernel

private theorem chunk_2760_10496 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (10496+d)) = ![706688,7507499904,0,7872175736784000,83634105096981891840,0,0,0] := by decide +kernel

private theorem chunk_2760_10752 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (10752+d)) = ![706688,7688412032,0,8061875671401600,87713222507090922240,0,0,0] := by decide +kernel

private theorem chunk_2760_11008 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (11008+d)) = ![706688,7869324160,0,8251575606019200,91889466283724163840,0,0,0] := by decide +kernel

private theorem chunk_2760_11264 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (11264+d)) = ![706688,8050236288,0,8441275540636800,96162836426881616640,0,0,0] := by decide +kernel

private theorem chunk_2760_11520 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (11520+d)) = ![706688,8231148416,0,8630975475254400,100533332936563280640,0,0,0] := by decide +kernel

private theorem chunk_2760_11776 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (11776+d)) = ![706688,8412060544,0,8820675409872000,105000955812769155840,0,0,0] := by decide +kernel

private theorem chunk_2760_12032 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (12032+d)) = ![706688,8592972672,0,9010375344489600,109565705055499242240,0,0,0] := by decide +kernel

private theorem chunk_2760_12288 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (12288+d)) = ![706688,8773884800,0,9200075279107200,114227580664753539840,0,0,0] := by decide +kernel

private theorem chunk_2760_12544 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (12544+d)) = ![706688,8954796928,0,9389775213724800,118986582640532048640,0,0,0] := by decide +kernel

private theorem chunk_2760_12800 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (12800+d)) = ![706688,9135709056,0,9579475148342400,123842710982834768640,0,0,0] := by decide +kernel

private theorem chunk_2760_13056 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (13056+d)) = ![706688,9316621184,0,9769175082960000,128795965691661699840,0,0,0] := by decide +kernel

private theorem chunk_2760_13312 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (13312+d)) = ![706688,9497533312,0,9958875017577600,133846346767012842240,0,0,0] := by decide +kernel

private theorem chunk_2760_13568 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (13568+d)) = ![706688,9678445440,0,10148574952195200,138993854208888195840,0,0,0] := by decide +kernel

private theorem chunk_2760_13824 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (13824+d)) = ![706688,9859357568,0,10338274886812800,144238488017287760640,0,0,0] := by decide +kernel

private theorem chunk_2760_14080 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (14080+d)) = ![706688,10040269696,0,10527974821430400,149580248192211536640,0,0,0] := by decide +kernel

private theorem chunk_2760_14336 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (14336+d)) = ![706688,10221181824,0,10717674756048000,155019134733659523840,0,0,0] := by decide +kernel

private theorem chunk_2760_14592 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (14592+d)) = ![706688,10402093952,0,10907374690665600,160555147641631722240,0,0,0] := by decide +kernel

private theorem chunk_2760_14848 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (14848+d)) = ![706688,10583006080,0,11097074625283200,166188286916128131840,0,0,0] := by decide +kernel

private theorem chunk_2760_15104 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (15104+d)) = ![706688,10763918208,0,11286774559900800,171918552557148752640,0,0,0] := by decide +kernel

private theorem chunk_2760_15360 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (15360+d)) = ![706688,10944830336,0,11476474494518400,177745944564693584640,0,0,0] := by decide +kernel

private theorem chunk_2760_15616 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (15616+d)) = ![706688,11125742464,0,11666174429136000,183670462938762627840,0,0,0] := by decide +kernel

private theorem chunk_2760_15872 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (15872+d)) = ![706688,11306654592,0,11855874363753600,189692107679355882240,0,0,0] := by decide +kernel

private theorem chunk_2760_16128 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (16128+d)) = ![706688,11487566720,0,12045574298371200,195810878786473347840,0,0,0] := by decide +kernel

private theorem chunk_2760_16384 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (16384+d)) = ![706688,11668478848,0,12235274232988800,202026776260115024640,0,0,0] := by decide +kernel

private theorem chunk_2760_16640 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (16640+d)) = ![706688,11849390976,0,12424974167606400,208339800100280912640,0,0,0] := by decide +kernel

private theorem chunk_2760_16896 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (16896+d)) = ![706688,12030303104,0,12614674102224000,214749950306971011840,0,0,0] := by decide +kernel

private theorem chunk_2760_17152 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (17152+d)) = ![706688,12211215232,0,12804374036841600,221257226880185322240,0,0,0] := by decide +kernel

private theorem chunk_2760_17408 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (17408+d)) = ![706688,12392127360,0,12994073971459200,227861629819923843840,0,0,0] := by decide +kernel

private theorem chunk_2760_17664 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (17664+d)) = ![706688,12573039488,0,13183773906076800,234563159126186576640,0,0,0] := by decide +kernel

private theorem chunk_2760_17920 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (17920+d)) = ![706688,12753951616,0,13373473840694400,241361814798973520640,0,0,0] := by decide +kernel

private theorem chunk_2760_18176 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (18176+d)) = ![706688,12934863744,0,13563173775312000,248257596838284675840,0,0,0] := by decide +kernel

private theorem chunk_2760_18432 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (18432+d)) = ![706688,13115775872,0,13752873709929600,255250505244120042240,0,0,0] := by decide +kernel

private theorem chunk_2760_18688 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (18688+d)) = ![706688,13296688000,0,13942573644547200,262340540016479619840,0,0,0] := by decide +kernel

private theorem chunk_2760_18944 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (18944+d)) = ![706688,13477600128,0,14132273579164800,269527701155363408640,0,0,0] := by decide +kernel

private theorem chunk_2760_19200 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (19200+d)) = ![706688,13658512256,0,14321973513782400,276811988660771408640,0,0,0] := by decide +kernel

private theorem chunk_2760_19456 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (19456+d)) = ![706688,13839424384,0,14511673448400000,284193402532703619840,0,0,0] := by decide +kernel

private theorem chunk_2760_19712 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (19712+d)) = ![706688,14020336512,0,14701373383017600,291671942771160042240,0,0,0] := by decide +kernel

private theorem chunk_2760_19968 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (19968+d)) = ![706688,14201248640,0,14891073317635200,299247609376140675840,0,0,0] := by decide +kernel

private theorem chunk_2760_20224 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (20224+d)) = ![706688,14382160768,0,15080773252252800,306920402347645520640,0,0,0] := by decide +kernel

private theorem chunk_2760_20480 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (20480+d)) = ![706688,14563072896,0,15270473186870400,314690321685674576640,0,0,0] := by decide +kernel

private theorem chunk_2760_20736 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (20736+d)) = ![706688,14743985024,0,15460173121488000,322557367390227843840,0,0,0] := by decide +kernel

private theorem chunk_2760_20992 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (20992+d)) = ![706688,14924897152,0,15649873056105600,330521539461305322240,0,0,0] := by decide +kernel

private theorem chunk_2760_21248 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (21248+d)) = ![706688,15105809280,0,15839572990723200,338582837898907011840,0,0,0] := by decide +kernel

private theorem chunk_2760_21504 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (21504+d)) = ![706688,15286721408,0,16029272925340800,346741262703032912640,0,0,0] := by decide +kernel

private theorem chunk_2760_21760 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (21760+d)) = ![706688,15467633536,0,16218972859958400,354996813873683024640,0,0,0] := by decide +kernel

private theorem chunk_2760_22016 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (22016+d)) = ![706688,15648545664,0,16408672794576000,363349491410857347840,0,0,0] := by decide +kernel

private theorem chunk_2760_22272 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (22272+d)) = ![706688,15829457792,0,16598372729193600,371799295314555882240,0,0,0] := by decide +kernel

private theorem chunk_2760_22528 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (22528+d)) = ![706688,16010369920,0,16788072663811200,380346225584778627840,0,0,0] := by decide +kernel

private theorem chunk_2760_22784 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (22784+d)) = ![706688,16191282048,0,16977772598428800,388990282221525584640,0,0,0] := by decide +kernel

private theorem chunk_2760_23040 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (23040+d)) = ![706688,16372194176,0,17167472533046400,397731465224796752640,0,0,0] := by decide +kernel

private theorem chunk_2760_23296 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (23296+d)) = ![706688,16553106304,0,17357172467664000,406569774594592131840,0,0,0] := by decide +kernel

private theorem chunk_2760_23552 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (23552+d)) = ![706688,16734018432,0,17546872402281600,415505210330911722240,0,0,0] := by decide +kernel

private theorem chunk_2760_23808 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (23808+d)) = ![706688,16914930560,0,17736572336899200,424537772433755523840,0,0,0] := by decide +kernel

private theorem chunk_2760_24064 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (24064+d)) = ![706688,17095842688,0,17926272271516800,433667460903123536640,0,0,0] := by decide +kernel

private theorem chunk_2760_24320 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (24320+d)) = ![706688,17276754816,0,18115972206134400,442894275739015760640,0,0,0] := by decide +kernel

private theorem chunk_2760_24576 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (24576+d)) = ![702032,17342201248,12553328,18184597698716240,449215648970076908440,326433707395107640,311311756544,805188464] := by decide +kernel

private theorem chunk_2760_24832 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (24832+d)) = ![649216,16202708608,144350848,16989754210702336,424022895881644012352,3781325479921731392,3606156638208,35638412928] := by decide +kernel

private theorem chunk_2760_25088 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (25088+d)) = ![583680,14716384896,279060096,15431232347460608,389072614312421241664,7381082197983102784,7039155664896,136604190336] := by decide +kernel

private theorem chunk_2760_25344 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (25344+d)) = ![518144,13196506752,380214912,13837526162461696,352428172097580593984,10156962469090543424,9686444111872,281828263552] := by decide +kernel

private theorem chunk_2760_25600 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (25600+d)) = ![452608,11643074176,447815296,12208635655705600,314062547678012552000,12081944734134536000,11522252175360,445540828800] := by decide +kernel

private theorem chunk_2760_25856 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (25856+d)) = ![387072,10056087168,481861248,10544560827192320,273948719494607598400,13129007434005563200,12520810051584,601972082304] := by decide +kernel

private theorem chunk_2760_26112 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (26112+d)) = ![321536,8435545728,482352768,8845301676921856,232059665988256215872,13271129009594107712,12656347936768,725352220288] := by decide +kernel

private theorem chunk_2760_26368 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (26368+d)) = ![256000,6781449856,449289856,7110858204894208,188368365599848887104,12481287901790652224,11903096027136,789911438976] := by decide +kernel

private theorem chunk_2760_26624 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (26624+d)) = ![190464,5093799552,382672512,5341230411109376,142847796770276094784,10732462551485679424,10235284518912,769879934592] := by decide +kernel

private theorem chunk_2760_26880 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (26880+d)) = ![124928,3372594816,282500736,3536418295567360,95470937940428321600,7997631399569672000,7627143608320,639487903360] := by decide +kernel

private theorem chunk_2760_27136 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (27136+d)) = ![59392,1617835648,148774528,1696421858268160,46210767551196050240,4249772886933112640,4052903491584,372965541504] := by decide +kernel

private theorem chunk_2760_27392 :
    (∑ d∈Finset.range 104,affineMomentAt 1048575 2760 24735 (27392+d)) = ![5408,148320692,14553812,155525354875280,4265467211575666330,418547558735615530,399158475456,39169935636] := by decide +kernel

private theorem prefix_2760_256 : affineMoments 1048575 2760 24735 256 = ![32896,5592320,0,5863964147840,1122949134311360,0,0,0] := by
  simpa only [zero_add,affineMoments] using chunk_2760_0

private theorem prefix_2760_512 : affineMoments 1048575 2760 24735 512 = ![131328,44739072,0,46912250052864,17990847895273344,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 256 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (256+d) :=
      moment_add _ _ _ 256 256
    _ = _ := by rw [prefix_2760_256,chunk_2760_256]; decide +kernel

private theorem prefix_2760_768 : affineMoments 1048575 2760 24735 768 = ![295296,150994688,0,158329179472256,91118442786283328,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 512 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (512+d) :=
      moment_add _ _ _ 512 256
    _ = _ := by rw [prefix_2760_512,chunk_2760_512]; decide +kernel

private theorem prefix_2760_1024 : affineMoments 1048575 2760 24735 1024 = ![524800,357913600,0,375299074163200,288042039420256000,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 768 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (768+d) :=
      moment_add _ _ _ 768 256
    _ = _ := by rw [prefix_2760_768,chunk_2760_768]; decide +kernel

private theorem prefix_2760_1280 : affineMoments 1048575 2760 24735 1280 = ![819840,699050240,0,733006255882880,703319502519623360,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 1024 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (1024+d) :=
      moment_add _ _ _ 1024 256
    _ = _ := by rw [prefix_2760_1024,chunk_2760_1024]; decide +kernel

private theorem prefix_2760_1536 : affineMoments 1048575 2760 24735 1536 = ![1180416,1207959040,0,1266635046388480,1458530255916334720,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 1280 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (1280+d) :=
      moment_add _ _ _ 1280 256
    _ = _ := by rw [prefix_2760_1280,chunk_2760_1280]; decide +kernel

private theorem prefix_2760_1792 : affineMoments 1048575 2760 24735 1792 = ![1606528,1918194432,0,2011369767437184,2702275282551856704,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 1536 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (1536+d) :=
      moment_add _ _ _ 1536 256
    _ = _ := by rw [prefix_2760_1536,chunk_2760_1536]; decide +kernel

private theorem prefix_2760_2048 : affineMoments 1048575 2760 24735 2048 = ![2098176,2863310848,0,3002394740786176,4610177124477173248,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 1792 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (1792+d) :=
      moment_add _ _ _ 1792 256
    _ = _ := by rw [prefix_2760_1792,chunk_2760_1792]; decide +kernel

private theorem prefix_2760_2304 : affineMoments 1048575 2760 24735 2304 = ![2655360,4076862720,0,4274894288192640,7384879882852785600,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 2048 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (2048+d) :=
      moment_add _ _ _ 2048 256
    _ = _ := by rw [prefix_2760_2048,chunk_2760_2048]; decide +kernel

private theorem prefix_2760_2560 : affineMoments 1048575 2760 24735 2560 = ![3278080,5592404480,0,5864052731413760,11256049217948712320,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 2304 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (2304+d) :=
      moment_add _ _ _ 2304 256
    _ = _ := by rw [prefix_2760_2304,chunk_2760_2304]; decide +kernel

private theorem prefix_2760_2816 : affineMoments 1048575 2760 24735 2816 = ![3964768,7439105116,0,7800455929621360,16467510902201576110,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 2560 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (2560+d) :=
      moment_add _ _ _ 2560 256
    _ = _ := by rw [prefix_2760_2560,chunk_2760_2560]; decide +kernel

private theorem prefix_2760_3072 : affineMoments 1048575 2760 24735 3072 = ![4671456,9519241180,0,9981633627877360,22891854129670763950,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 2816 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (2816+d) :=
      moment_add _ _ _ 2816 256
    _ = _ := by rw [prefix_2760_2816,chunk_2760_2816]; decide +kernel

private theorem prefix_2760_3328 : affineMoments 1048575 2760 24735 3328 = ![5378144,11780289372,0,12352511260750960,30481523771522646190,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 3072 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (3072+d) :=
      moment_add _ _ _ 3072 256
    _ = _ := by rw [prefix_2760_3072,chunk_2760_3072]; decide +kernel

private theorem prefix_2760_3584 : affineMoments 1048575 2760 24735 3584 = ![6084832,14222249692,0,14913088828242160,39333646194281434030,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 3328 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (3328+d) :=
      moment_add _ _ _ 3328 256
    _ = _ := by rw [prefix_2760_3328,chunk_2760_3328]; decide +kernel

private theorem prefix_2760_3840 : affineMoments 1048575 2760 24735 3840 = ![6791520,16845122140,0,17663366330350960,49545347764471338670,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 3584 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (3584+d) :=
      moment_add _ _ _ 3584 256
    _ = _ := by rw [prefix_2760_3584,chunk_2760_3584]; decide +kernel

private theorem prefix_2760_4096 : affineMoments 1048575 2760 24735 4096 = ![7498208,19648906716,0,20603343767077360,61213754848616571310,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 3840 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (3840+d) :=
      moment_add _ _ _ 3840 256
    _ = _ := by rw [prefix_2760_3840,chunk_2760_3840]; decide +kernel

private theorem prefix_2760_4352 : affineMoments 1048575 2760 24735 4352 = ![8204896,22633603420,0,23733021138421360,74435993813241343150,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 4096 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (4096+d) :=
      moment_add _ _ _ 4096 256
    _ = _ := by rw [prefix_2760_4096,chunk_2760_4096]; decide +kernel

private theorem prefix_2760_4608 : affineMoments 1048575 2760 24735 4608 = ![8911584,25799212252,0,27052398444382960,89309191024869865390,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 4352 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (4352+d) :=
      moment_add _ _ _ 4352 256
    _ = _ := by rw [prefix_2760_4352,chunk_2760_4352]; decide +kernel

private theorem prefix_2760_4864 : affineMoments 1048575 2760 24735 4864 = ![9618272,29145733212,0,30561475684962160,105930472850026349230,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 4608 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (4608+d) :=
      moment_add _ _ _ 4608 256
    _ = _ := by rw [prefix_2760_4608,chunk_2760_4608]; decide +kernel

private theorem prefix_2760_5120 : affineMoments 1048575 2760 24735 5120 = ![10324960,32673166300,0,34260252860158960,124396965655235005870,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 4864 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (4864+d) :=
      moment_add _ _ _ 4864 256
    _ = _ := by rw [prefix_2760_4864,chunk_2760_4864]; decide +kernel

private theorem prefix_2760_5376 : affineMoments 1048575 2760 24735 5376 = ![11031648,36381511516,0,38148729969973360,144805795807020046510,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 5120 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (5120+d) :=
      moment_add _ _ _ 5120 256
    _ = _ := by rw [prefix_2760_5120,chunk_2760_5120]; decide +kernel

private theorem prefix_2760_5632 : affineMoments 1048575 2760 24735 5632 = ![11738336,40270768860,0,42226907014405360,167254089671905682350,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 5376 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (5376+d) :=
      moment_add _ _ _ 5376 256
    _ = _ := by rw [prefix_2760_5376,chunk_2760_5376]; decide +kernel

private theorem prefix_2760_5888 : affineMoments 1048575 2760 24735 5888 = ![12445024,44340938332,0,46494783993454960,191838973616416124590,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 5632 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (5632+d) :=
      moment_add _ _ _ 5632 256
    _ = _ := by rw [prefix_2760_5632,chunk_2760_5632]; decide +kernel

private theorem prefix_2760_6144 : affineMoments 1048575 2760 24735 6144 = ![13151712,48592019932,0,50952360907122160,218657574007075584430,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 5888 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (5888+d) :=
      moment_add _ _ _ 5888 256
    _ = _ := by rw [prefix_2760_5888,chunk_2760_5888]; decide +kernel

private theorem prefix_2760_6400 : affineMoments 1048575 2760 24735 6400 = ![13858400,53024013660,0,55599637755406960,247807017210408273070,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 6144 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (6144+d) :=
      moment_add _ _ _ 6144 256
    _ = _ := by rw [prefix_2760_6144,chunk_2760_6144]; decide +kernel

private theorem prefix_2760_6656 : affineMoments 1048575 2760 24735 6656 = ![14565088,57636919516,0,60436614538309360,279384429592938401710,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 6400 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (6400+d) :=
      moment_add _ _ _ 6400 256
    _ = _ := by rw [prefix_2760_6400,chunk_2760_6400]; decide +kernel

private theorem prefix_2760_6912 : affineMoments 1048575 2760 24735 6912 = ![15271776,62430737500,0,65463291255829360,313486937521190181550,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 6656 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (6656+d) :=
      moment_add _ _ _ 6656 256
    _ = _ := by rw [prefix_2760_6656,chunk_2760_6656]; decide +kernel

private theorem prefix_2760_7168 : affineMoments 1048575 2760 24735 7168 = ![15978464,67405467612,0,70679667907966960,350211667361687823790,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 6912 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (6912+d) :=
      moment_add _ _ _ 6912 256
    _ = _ := by rw [prefix_2760_6912,chunk_2760_6912]; decide +kernel

private theorem prefix_2760_7424 : affineMoments 1048575 2760 24735 7424 = ![16685152,72561109852,0,76085744494722160,389655745480955539630,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 7168 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (7168+d) :=
      moment_add _ _ _ 7168 256
    _ = _ := by rw [prefix_2760_7168,chunk_2760_7168]; decide +kernel

private theorem prefix_2760_7680 : affineMoments 1048575 2760 24735 7680 = ![17391840,77897664220,0,81681521016094960,431916298245517540270,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 7424 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (7424+d) :=
      moment_add _ _ _ 7424 256
    _ = _ := by rw [prefix_2760_7424,chunk_2760_7424]; decide +kernel

private theorem prefix_2760_7936 : affineMoments 1048575 2760 24735 7936 = ![18098528,83415130716,0,87466997472085360,477090452021898036910,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 7680 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (7680+d) :=
      moment_add _ _ _ 7680 256
    _ = _ := by rw [prefix_2760_7680,chunk_2760_7680]; decide +kernel

private theorem prefix_2760_8192 : affineMoments 1048575 2760 24735 8192 = ![18805216,89113509340,0,93442173862693360,525275333176621240750,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 7936 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (7936+d) :=
      moment_add _ _ _ 7936 256
    _ = _ := by rw [prefix_2760_7936,chunk_2760_7936]; decide +kernel

private theorem prefix_2760_8448 : affineMoments 1048575 2760 24735 8448 = ![19511904,94992800092,0,99607050187918960,576568068076211362990,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 8192 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (8192+d) :=
      moment_add _ _ _ 8192 256
    _ = _ := by rw [prefix_2760_8192,chunk_2760_8192]; decide +kernel

private theorem prefix_2760_8704 : affineMoments 1048575 2760 24735 8704 = ![20218592,101053002972,0,105961626447762160,631065783087192614830,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 8448 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (8448+d) :=
      moment_add _ _ _ 8448 256
    _ = _ := by rw [prefix_2760_8448,chunk_2760_8448]; decide +kernel

private theorem prefix_2760_8960 : affineMoments 1048575 2760 24735 8960 = ![20925280,107294117980,0,112505902642222960,688865604576089207470,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 8704 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (8704+d) :=
      moment_add _ _ _ 8704 256
    _ = _ := by rw [prefix_2760_8704,chunk_2760_8704]; decide +kernel

private theorem prefix_2760_9216 : affineMoments 1048575 2760 24735 9216 = ![21631968,113716145116,0,119239878771301360,750064658909425352110,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 8960 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (8960+d) :=
      moment_add _ _ _ 8960 256
    _ = _ := by rw [prefix_2760_8960,chunk_2760_8960]; decide +kernel

private theorem prefix_2760_9472 : affineMoments 1048575 2760 24735 9472 = ![22338656,120319084380,0,126163554834997360,814760072453725259950,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 9216 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (9216+d) :=
      moment_add _ _ _ 9216 256
    _ = _ := by rw [prefix_2760_9216,chunk_2760_9216]; decide +kernel

private theorem prefix_2760_9728 : affineMoments 1048575 2760 24735 9728 = ![23045344,127102935772,0,133276930833310960,883048971575513142190,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 9472 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (9472+d) :=
      moment_add _ _ _ 9472 256
    _ = _ := by rw [prefix_2760_9472,chunk_2760_9472]; decide +kernel

private theorem prefix_2760_9984 : affineMoments 1048575 2760 24735 9984 = ![23752032,134067699292,0,140580006766242160,955028482641313210030,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 9728 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (9728+d) :=
      moment_add _ _ _ 9728 256
    _ = _ := by rw [prefix_2760_9728,chunk_2760_9728]; decide +kernel

private theorem prefix_2760_10240 : affineMoments 1048575 2760 24735 10240 = ![24458720,141213374940,0,148072782633790960,1030795732017649674670,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 9984 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (9984+d) :=
      moment_add _ _ _ 9984 256
    _ = _ := by rw [prefix_2760_9984,chunk_2760_9984]; decide +kernel

private theorem prefix_2760_10496 : affineMoments 1048575 2760 24735 10496 = ![25165408,148539962716,0,155755258435957360,1110447846071046747310,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 10240 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (10240+d) :=
      moment_add _ _ _ 10240 256
    _ = _ := by rw [prefix_2760_10240,chunk_2760_10240]; decide +kernel

private theorem prefix_2760_10752 : affineMoments 1048575 2760 24735 10752 = ![25872096,156047462620,0,163627434172741360,1194081951168028639150,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 10496 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (10496+d) :=
      moment_add _ _ _ 10496 256
    _ = _ := by rw [prefix_2760_10496,chunk_2760_10496]; decide +kernel

private theorem prefix_2760_11008 : affineMoments 1048575 2760 24735 11008 = ![26578784,163735874652,0,171689309844142960,1281795173675119561390,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 10752 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (10752+d) :=
      moment_add _ _ _ 10752 256
    _ = _ := by rw [prefix_2760_10752,chunk_2760_10752]; decide +kernel

private theorem prefix_2760_11264 : affineMoments 1048575 2760 24735 11264 = ![27285472,171605198812,0,179940885450162160,1373684639958843725230,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 11008 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (11008+d) :=
      moment_add _ _ _ 11008 256
    _ = _ := by rw [prefix_2760_11008,chunk_2760_11008]; decide +kernel

private theorem prefix_2760_11520 : affineMoments 1048575 2760 24735 11520 = ![27992160,179655435100,0,188382160990798960,1469847476385725341870,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 11264 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (11264+d) :=
      moment_add _ _ _ 11264 256
    _ = _ := by rw [prefix_2760_11264,chunk_2760_11264]; decide +kernel

private theorem prefix_2760_11776 : affineMoments 1048575 2760 24735 11776 = ![28698848,187886583516,0,197013136466053360,1570380809322288622510,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 11520 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (11520+d) :=
      moment_add _ _ _ 11520 256
    _ = _ := by rw [prefix_2760_11520,chunk_2760_11520]; decide +kernel

private theorem prefix_2760_12032 : affineMoments 1048575 2760 24735 12032 = ![29405536,196298644060,0,205833811875925360,1675381765135057778350,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 11776 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (11776+d) :=
      moment_add _ _ _ 11776 256
    _ = _ := by rw [prefix_2760_11776,chunk_2760_11776]; decide +kernel

private theorem prefix_2760_12288 : affineMoments 1048575 2760 24735 12288 = ![30112224,204891616732,0,214844187220414960,1784947470190557020590,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 12032 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (12032+d) :=
      moment_add _ _ _ 12032 256
    _ = _ := by rw [prefix_2760_12032,chunk_2760_12032]; decide +kernel

private theorem prefix_2760_12544 : affineMoments 1048575 2760 24735 12544 = ![30818912,213665501532,0,224044262499522160,1899175050855310560430,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 12288 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (12288+d) :=
      moment_add _ _ _ 12288 256
    _ = _ := by rw [prefix_2760_12288,chunk_2760_12288]; decide +kernel

private theorem prefix_2760_12800 : affineMoments 1048575 2760 24735 12800 = ![31525600,222620298460,0,233434037713246960,2018161633495842609070,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 12544 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (12544+d) :=
      moment_add _ _ _ 12544 256
    _ = _ := by rw [prefix_2760_12544,chunk_2760_12544]; decide +kernel

private theorem prefix_2760_13056 : affineMoments 1048575 2760 24735 13056 = ![32232288,231756007516,0,243013512861589360,2142004344478677377710,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 12800 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (12800+d) :=
      moment_add _ _ _ 12800 256
    _ = _ := by rw [prefix_2760_12800,chunk_2760_12800]; decide +kernel

private theorem prefix_2760_13312 : affineMoments 1048575 2760 24735 13312 = ![32938976,241072628700,0,252782687944549360,2270800310170339077550,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 13056 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (13056+d) :=
      moment_add _ _ _ 13056 256
    _ = _ := by rw [prefix_2760_13056,chunk_2760_13056]; decide +kernel

private theorem prefix_2760_13568 : affineMoments 1048575 2760 24735 13568 = ![33645664,250570162012,0,262741562962126960,2404646656937351919790,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 13312 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (13312+d) :=
      moment_add _ _ _ 13312 256
    _ = _ := by rw [prefix_2760_13312,chunk_2760_13312]; decide +kernel

private theorem prefix_2760_13824 : affineMoments 1048575 2760 24735 13824 = ![34352352,260248607452,0,272890137914322160,2543640511146240115630,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 13568 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (13568+d) :=
      moment_add _ _ _ 13568 256
    _ = _ := by rw [prefix_2760_13568,chunk_2760_13568]; decide +kernel

private theorem prefix_2760_14080 : affineMoments 1048575 2760 24735 14080 = ![35059040,270107965020,0,283228412801134960,2687878999163527876270,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 13824 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (13824+d) :=
      moment_add _ _ _ 13824 256
    _ = _ := by rw [prefix_2760_13824,chunk_2760_13824]; decide +kernel

private theorem prefix_2760_14336 : affineMoments 1048575 2760 24735 14336 = ![35765728,280148234716,0,293756387622565360,2837459247355739412910,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 14080 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (14080+d) :=
      moment_add _ _ _ 14080 256
    _ = _ := by rw [prefix_2760_14080,chunk_2760_14080]; decide +kernel

private theorem prefix_2760_14592 : affineMoments 1048575 2760 24735 14592 = ![36472416,290369416540,0,304474062378613360,2992478382089398936750,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 14336 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (14336+d) :=
      moment_add _ _ _ 14336 256
    _ = _ := by rw [prefix_2760_14336,chunk_2760_14336]; decide +kernel

private theorem prefix_2760_14848 : affineMoments 1048575 2760 24735 14848 = ![37179104,300771510492,0,315381437069278960,3153033529731030658990,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 14592 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (14592+d) :=
      moment_add _ _ _ 14592 256
    _ = _ := by rw [prefix_2760_14592,chunk_2760_14592]; decide +kernel

private theorem prefix_2760_15104 : affineMoments 1048575 2760 24735 15104 = ![37885792,311354516572,0,326478511694562160,3319221816647158790830,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 14848 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (14848+d) :=
      moment_add _ _ _ 14848 256
    _ = _ := by rw [prefix_2760_14848,chunk_2760_14848]; decide +kernel

private theorem prefix_2760_15360 : affineMoments 1048575 2760 24735 15360 = ![38592480,322118434780,0,337765286254462960,3491140369204307543470,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 15104 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (15104+d) :=
      moment_add _ _ _ 15104 256
    _ = _ := by rw [prefix_2760_15104,chunk_2760_15104]; decide +kernel

private theorem prefix_2760_15616 : affineMoments 1048575 2760 24735 15616 = ![39299168,333063265116,0,349241760748981360,3668886313769001128110,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 15360 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (15360+d) :=
      moment_add _ _ _ 15360 256
    _ = _ := by rw [prefix_2760_15360,chunk_2760_15360]; decide +kernel

private theorem prefix_2760_15872 : affineMoments 1048575 2760 24735 15872 = ![40005856,344189007580,0,360907935178117360,3852556776707763755950,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 15616 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (15616+d) :=
      moment_add _ _ _ 15616 256
    _ = _ := by rw [prefix_2760_15616,chunk_2760_15616]; decide +kernel

private theorem prefix_2760_16128 : affineMoments 1048575 2760 24735 16128 = ![40712544,355495662172,0,372763809541870960,4042248884387119638190,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 15872 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (15872+d) :=
      moment_add _ _ _ 15872 256
    _ = _ := by rw [prefix_2760_15872,chunk_2760_15872]; decide +kernel

private theorem prefix_2760_16384 : affineMoments 1048575 2760 24735 16384 = ![41419232,366983228892,0,384809383840242160,4238059763173592986030,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 16128 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (16128+d) :=
      moment_add _ _ _ 16128 256
    _ = _ := by rw [prefix_2760_16128,chunk_2760_16128]; decide +kernel

private theorem prefix_2760_16640 : affineMoments 1048575 2760 24735 16640 = ![42125920,378651707740,0,397044658073230960,4440086539433708010670,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 16384 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (16384+d) :=
      moment_add _ _ _ 16384 256
    _ = _ := by rw [prefix_2760_16384,chunk_2760_16384]; decide +kernel

private theorem prefix_2760_16896 : affineMoments 1048575 2760 24735 16896 = ![42832608,390501098716,0,409469632240837360,4648426339533988923310,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 16640 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (16640+d) :=
      moment_add _ _ _ 16640 256
    _ = _ := by rw [prefix_2760_16640,chunk_2760_16640]; decide +kernel

private theorem prefix_2760_17152 : affineMoments 1048575 2760 24735 17152 = ![43539296,402531401820,0,422084306343061360,4863176289840959935150,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 16896 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (16896+d) :=
      moment_add _ _ _ 16896 256
    _ = _ := by rw [prefix_2760_16896,chunk_2760_16896]; decide +kernel

private theorem prefix_2760_17408 : affineMoments 1048575 2760 24735 17408 = ![44245984,414742617052,0,434888680379902960,5084433516721145257390,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 17152 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (17152+d) :=
      moment_add _ _ _ 17152 256
    _ = _ := by rw [prefix_2760_17152,chunk_2760_17152]; decide +kernel

private theorem prefix_2760_17664 : affineMoments 1048575 2760 24735 17664 = ![44952672,427134744412,0,447882754351362160,5312295146541069101230,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 17408 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (17408+d) :=
      moment_add _ _ _ 17408 256
    _ = _ := by rw [prefix_2760_17408,chunk_2760_17408]; decide +kernel

private theorem prefix_2760_17920 : affineMoments 1048575 2760 24735 17920 = ![45659360,439707783900,0,461066528257438960,5546858305667255677870,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 17664 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (17664+d) :=
      moment_add _ _ _ 17664 256
    _ = _ := by rw [prefix_2760_17664,chunk_2760_17664]; decide +kernel

private theorem prefix_2760_18176 : affineMoments 1048575 2760 24735 18176 = ![46366048,452461735516,0,474440002098133360,5788220120466229198510,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 17920 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (17920+d) :=
      moment_add _ _ _ 17920 256
    _ = _ := by rw [prefix_2760_17920,chunk_2760_17920]; decide +kernel

private theorem prefix_2760_18432 : affineMoments 1048575 2760 24735 18432 = ![47072736,465396599260,0,488003175873445360,6036477717304513874350,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 18176 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (18176+d) :=
      moment_add _ _ _ 18176 256
    _ = _ := by rw [prefix_2760_18176,chunk_2760_18176]; decide +kernel

private theorem prefix_2760_18688 : affineMoments 1048575 2760 24735 18688 = ![47779424,478512375132,0,501756049583374960,6291728222548633916590,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 18432 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (18432+d) :=
      moment_add _ _ _ 18432 256
    _ = _ := by rw [prefix_2760_18432,chunk_2760_18432]; decide +kernel

private theorem prefix_2760_18944 : affineMoments 1048575 2760 24735 18944 = ![48486112,491809063132,0,515698623227922160,6554068762565113536430,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 18688 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (18688+d) :=
      moment_add _ _ _ 18688 256
    _ = _ := by rw [prefix_2760_18688,chunk_2760_18688]; decide +kernel

private theorem prefix_2760_19200 : affineMoments 1048575 2760 24735 19200 = ![49192800,505286663260,0,529830896807086960,6823596463720476945070,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 18944 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (18944+d) :=
      moment_add _ _ _ 18944 256
    _ = _ := by rw [prefix_2760_18944,chunk_2760_18944]; decide +kernel

private theorem prefix_2760_19456 : affineMoments 1048575 2760 24735 19456 = ![49899488,518945175516,0,544152870320869360,7100408452381248353710,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 19200 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (19200+d) :=
      moment_add _ _ _ 19200 256
    _ = _ := by rw [prefix_2760_19200,chunk_2760_19200]; decide +kernel

private theorem prefix_2760_19712 : affineMoments 1048575 2760 24735 19712 = ![50606176,532784599900,0,558664543769269360,7384601854913951973550,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 19456 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (19456+d) :=
      moment_add _ _ _ 19456 256
    _ = _ := by rw [prefix_2760_19456,chunk_2760_19456]; decide +kernel

private theorem prefix_2760_19968 : affineMoments 1048575 2760 24735 19968 = ![51312864,546804936412,0,573365917152286960,7676273797685112015790,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 19712 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (19712+d) :=
      moment_add _ _ _ 19712 256
    _ = _ := by rw [prefix_2760_19712,chunk_2760_19712]; decide +kernel

private theorem prefix_2760_20224 : affineMoments 1048575 2760 24735 20224 = ![52019552,561006185052,0,588256990469922160,7975521407061252691630,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 19968 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (19968+d) :=
      moment_add _ _ _ 19968 256
    _ = _ := by rw [prefix_2760_19968,chunk_2760_19968]; decide +kernel

private theorem prefix_2760_20480 : affineMoments 1048575 2760 24735 20480 = ![52726240,575388345820,0,603337763722174960,8282441809408898212270,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 20224 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (20224+d) :=
      moment_add _ _ _ 20224 256
    _ = _ := by rw [prefix_2760_20224,chunk_2760_20224]; decide +kernel

private theorem prefix_2760_20736 : affineMoments 1048575 2760 24735 20736 = ![53432928,589951418716,0,618608236909045360,8597132131094572788910,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 20480 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (20480+d) :=
      moment_add _ _ _ 20480 256
    _ = _ := by rw [prefix_2760_20480,chunk_2760_20480]; decide +kernel

private theorem prefix_2760_20992 : affineMoments 1048575 2760 24735 20992 = ![54139616,604695403740,0,634068410030533360,8919689498484800632750,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 20736 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (20736+d) :=
      moment_add _ _ _ 20736 256
    _ = _ := by rw [prefix_2760_20736,chunk_2760_20736]; decide +kernel

private theorem prefix_2760_21248 : affineMoments 1048575 2760 24735 21248 = ![54846304,619620300892,0,649718283086638960,9250211037946105954990,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 20992 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (20992+d) :=
      moment_add _ _ _ 20992 256
    _ = _ := by rw [prefix_2760_20992,chunk_2760_20992]; decide +kernel

private theorem prefix_2760_21504 : affineMoments 1048575 2760 24735 21504 = ![55552992,634726110172,0,665557856077362160,9588793875845012966830,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 21248 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (21248+d) :=
      moment_add _ _ _ 21248 256
    _ = _ := by rw [prefix_2760_21248,chunk_2760_21248]; decide +kernel

private theorem prefix_2760_21760 : affineMoments 1048575 2760 24735 21760 = ![56259680,650012831580,0,681587129002702960,9935535138548045879470,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 21504 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (21504+d) :=
      moment_add _ _ _ 21504 256
    _ = _ := by rw [prefix_2760_21504,chunk_2760_21504]; decide +kernel

private theorem prefix_2760_22016 : affineMoments 1048575 2760 24735 22016 = ![56966368,665480465116,0,697806101862661360,10290531952421728904110,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 21760 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (21760+d) :=
      moment_add _ _ _ 21760 256
    _ = _ := by rw [prefix_2760_21760,chunk_2760_21760]; decide +kernel

private theorem prefix_2760_22272 : affineMoments 1048575 2760 24735 22272 = ![57673056,681129010780,0,714214774657237360,10653881443832586251950,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 22016 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (22016+d) :=
      moment_add _ _ _ 22016 256
    _ = _ := by rw [prefix_2760_22016,chunk_2760_22016]; decide +kernel

private theorem prefix_2760_22528 : affineMoments 1048575 2760 24735 22528 = ![58379744,696958468572,0,730813147386430960,11025680739147142134190,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 22272 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (22272+d) :=
      moment_add _ _ _ 22272 256
    _ = _ := by rw [prefix_2760_22272,chunk_2760_22272]; decide +kernel

private theorem prefix_2760_22784 : affineMoments 1048575 2760 24735 22784 = ![59086432,712968838492,0,747601220050242160,11406026964731920762030,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 22528 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (22528+d) :=
      moment_add _ _ _ 22528 256
    _ = _ := by rw [prefix_2760_22528,chunk_2760_22528]; decide +kernel

private theorem prefix_2760_23040 : affineMoments 1048575 2760 24735 23040 = ![59793120,729160120540,0,764578992648670960,11795017246953446346670,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 22784 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (22784+d) :=
      moment_add _ _ _ 22784 256
    _ = _ := by rw [prefix_2760_22784,chunk_2760_22784]; decide +kernel

private theorem prefix_2760_23296 : affineMoments 1048575 2760 24735 23296 = ![60499808,745532314716,0,781746465181717360,12192748712178243099310,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 23040 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (23040+d) :=
      moment_add _ _ _ 23040 256
    _ = _ := by rw [prefix_2760_23040,chunk_2760_23040]; decide +kernel

private theorem prefix_2760_23552 : affineMoments 1048575 2760 24735 23552 = ![61206496,762085421020,0,799103637649381360,12599318486772835231150,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 23296 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (23296+d) :=
      moment_add _ _ _ 23296 256
    _ = _ := by rw [prefix_2760_23296,chunk_2760_23296]; decide +kernel

private theorem prefix_2760_23808 : affineMoments 1048575 2760 24735 23808 = ![61913184,778819439452,0,816650510051662960,13014823697103746953390,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 23552 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (23552+d) :=
      moment_add _ _ _ 23552 256
    _ = _ := by rw [prefix_2760_23552,chunk_2760_23552]; decide +kernel

private theorem prefix_2760_24064 : affineMoments 1048575 2760 24735 24064 = ![62619872,795734370012,0,834387082388562160,13439361469537502477230,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 23808 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (23808+d) :=
      moment_add _ _ _ 23808 256
    _ = _ := by rw [prefix_2760_23808,chunk_2760_23808]; decide +kernel

private theorem prefix_2760_24320 : affineMoments 1048575 2760 24735 24320 = ![63326560,812830212700,0,852313354660078960,13873028930440626013870,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 24064 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (24064+d) :=
      moment_add _ _ _ 24064 256
    _ = _ := by rw [prefix_2760_24064,chunk_2760_24064]; decide +kernel

private theorem prefix_2760_24576 : affineMoments 1048575 2760 24735 24576 = ![64033248,830106967516,0,870429326866213360,14315923206179641774510,0,0,0] := by
  calc
    _ = affineMoments 1048575 2760 24735 24320 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (24320+d) :=
      moment_add _ _ _ 24320 256
    _ = _ := by rw [prefix_2760_24320,chunk_2760_24320]; decide +kernel

private theorem prefix_2760_24832 : affineMoments 1048575 2760 24735 24832 = ![64735280,847449168764,12553328,888613924564929600,14765138855149718682950,326433707395107640,311311756544,805188464] := by
  calc
    _ = affineMoments 1048575 2760 24735 24576 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (24576+d) :=
      moment_add _ _ _ 24576 256
    _ = _ := by rw [prefix_2760_24576,chunk_2760_24576]; decide +kernel

private theorem prefix_2760_25088 : affineMoments 1048575 2760 24735 25088 = ![65384496,863651877372,156904176,905603678775631936,15189161751031362695302,4107759187316839032,3917468394752,36443601392] := by
  calc
    _ = affineMoments 1048575 2760 24735 24832 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (24832+d) :=
      moment_add _ _ _ 24832 256
    _ = _ := by rw [prefix_2760_24832,chunk_2760_24832]; decide +kernel

private theorem prefix_2760_25344 : affineMoments 1048575 2760 24735 25344 = ![65968176,878368262268,435964272,921034911123092544,15578234365343783936966,11488841385299941816,10956624059648,173047791728] := by
  calc
    _ = affineMoments 1048575 2760 24735 25088 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (25088+d) :=
      moment_add _ _ _ 25088 256
    _ = _ := by rw [prefix_2760_25088,chunk_2760_25088]; decide +kernel

private theorem prefix_2760_25600 : affineMoments 1048575 2760 24735 25600 = ![66486320,891564769020,816179184,934872437285554240,15930662537441364530950,21645803854390485240,20643068171520,454876055280] := by
  calc
    _ = affineMoments 1048575 2760 24735 25344 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (25344+d) :=
      moment_add _ _ _ 25344 256
    _ = _ := by rw [prefix_2760_25344,chunk_2760_25344]; decide +kernel

private theorem prefix_2760_25856 : affineMoments 1048575 2760 24735 25856 = ![66938928,903207843196,1263994480,947081072941259840,16244725085119377082950,33727748588525021240,32165320346880,900416884080] := by
  calc
    _ = affineMoments 1048575 2760 24735 25600 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (25600+d) :=
      moment_add _ _ _ 25600 256
    _ = _ := by rw [prefix_2760_25600,chunk_2760_25600]; decide +kernel

private theorem prefix_2760_26112 : affineMoments 1048575 2760 24735 26112 = ![67326000,913263930364,1745855728,957625633768452160,16518673804613984681350,46856756022530584440,44686130398464,1502388966384] := by
  calc
    _ = affineMoments 1048575 2760 24735 25856 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (25856+d) :=
      moment_add _ _ _ 25856 256
    _ = _ := by rw [prefix_2760_25856,chunk_2760_25856]; decide +kernel

private theorem prefix_2760_26368 : affineMoments 1048575 2760 24735 26368 = ![67647536,921699476092,2228208496,966470935445374016,16750733470602240897222,60127885032124692152,57342478335232,2227741186672] := by
  calc
    _ = affineMoments 1048575 2760 24735 26112 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (26112+d) :=
      moment_add _ _ _ 26112 256
    _ = _ := by rw [prefix_2760_26112,chunk_2760_26112]; decide +kernel

private theorem prefix_2760_26624 : affineMoments 1048575 2760 24735 26624 = ![67903536,928480925948,2677498352,973581793650268224,16939101836202089784326,72609172933915344376,69245574362368,3017652625648] := by
  calc
    _ = affineMoments 1048575 2760 24735 26368 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (26368+d) :=
      moment_add _ _ _ 26368 256
    _ = _ := by rw [prefix_2760_26368,chunk_2760_26368]; decide +kernel

private theorem prefix_2760_26880 : affineMoments 1048575 2760 24735 26880 = ![68094000,933574725500,3060170864,978923024061377600,17081949632972365879110,83341635485401023800,79480858881280,3787532560240] := by
  calc
    _ = affineMoments 1048575 2760 24735 26624 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (26624+d) :=
      moment_add _ _ _ 26624 256
    _ = _ := by rw [prefix_2760_26624,chunk_2760_26624]; decide +kernel

private theorem prefix_2760_27136 : affineMoments 1048575 2760 24735 27136 = ![68218928,936947320316,3342671600,982459442356944960,17177420570912794200710,91339266884970695800,87108002489600,4427020463600] := by
  calc
    _ = affineMoments 1048575 2760 24735 26880 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (26880+d) :=
      moment_add _ _ _ 26880 256
    _ = _ := by rw [prefix_2760_26880,chunk_2760_26880]; decide +kernel

private theorem prefix_2760_27392 : affineMoments 1048575 2760 24735 27392 = ![68278320,938565155964,3491446128,984155864215213120,17223631338463990250950,95589039771903808440,91160905981184,4799986005104] := by
  calc
    _ = affineMoments 1048575 2760 24735 27136 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2760 24735 (27136+d) :=
      moment_add _ _ _ 27136 256
    _ = _ := by rw [prefix_2760_27136,chunk_2760_27136]; decide +kernel

theorem source_13 : affineMoments 1048575 2760 24735 27496 = ![68283728,938713476656,3505999940,984311389570088400,17227896805675565917280,96007587330639423970,91560064456640,4839155940740] := by
  calc
    _ = affineMoments 1048575 2760 24735 27392 + ∑ d∈Finset.range 104,affineMomentAt 1048575 2760 24735 (27392+d) :=
      moment_add _ _ _ 27392 104
    _ = _ := by rw [prefix_2760_27392,chunk_2760_27392]; decide +kernel

private theorem chunk_2759_0 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (0+d)) = ![32896,5592320,0,5863964147840,1122949134311360,0,0,0] := by decide +kernel

private theorem chunk_2759_256 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (256+d)) = ![98432,39146752,0,41048285905024,16867898760961984,0,0,0] := by decide +kernel

private theorem chunk_2759_512 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (512+d)) = ![163968,106255616,0,111416929419392,73127594891009984,0,0,0] := by decide +kernel

private theorem chunk_2759_768 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (768+d)) = ![229504,206918912,0,216969894690944,196923596633972672,0,0,0] := by decide +kernel

private theorem chunk_2759_1024 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (1024+d)) = ![295040,341136640,0,357707181719680,415277463099367360,0,0,0] := by decide +kernel

private theorem chunk_2759_1280 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (1280+d)) = ![360576,508908800,0,533628790505600,755210753396711360,0,0,0] := by decide +kernel

private theorem chunk_2759_1536 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (1536+d)) = ![426112,710235392,0,744734721048704,1243745026635521984,0,0,0] := by decide +kernel

private theorem chunk_2759_1792 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (1792+d)) = ![491648,945116416,0,991024973348992,1907901841925316544,0,0,0] := by decide +kernel

private theorem chunk_2759_2048 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (2048+d)) = ![557184,1213551872,0,1272499547406464,2774702758375612352,0,0,0] := by decide +kernel

private theorem chunk_2759_2304 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (2304+d)) = ![622720,1515541760,0,1589158443221120,3871169335095926720,0,0,0] := by decide +kernel

private theorem chunk_2759_2560 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (2560+d)) = ![686632,1846544564,0,1936239545164732,5211005567896418474,0,0,0] := by decide +kernel

private theorem chunk_2759_2816 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (2816+d)) = ![706432,2079382656,0,2180387694168832,6422016779516025216,0,0,0] := by decide +kernel

private theorem chunk_2759_3072 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (3072+d)) = ![706432,2260229248,0,2370018909375232,7586921119455975808,0,0,0] := by decide +kernel

private theorem chunk_2759_3328 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (3328+d)) = ![706432,2441075840,0,2559650124581632,8848916641581603200,0,0,0] := by decide +kernel

private theorem chunk_2759_3584 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (3584+d)) = ![706432,2621922432,0,2749281339788032,10208003345892907392,0,0,0] := by decide +kernel

private theorem chunk_2759_3840 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (3840+d)) = ![706432,2802769024,0,2938912554994432,11664181232389888384,0,0,0] := by decide +kernel

private theorem chunk_2759_4096 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (4096+d)) = ![706432,2983615616,0,3128543770200832,13217450301072546176,0,0,0] := by decide +kernel

private theorem chunk_2759_4352 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (4352+d)) = ![706432,3164462208,0,3318174985407232,14867810551940880768,0,0,0] := by decide +kernel

private theorem chunk_2759_4608 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (4608+d)) = ![706432,3345308800,0,3507806200613632,16615261984994892160,0,0,0] := by decide +kernel

private theorem chunk_2759_4864 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (4864+d)) = ![706432,3526155392,0,3697437415820032,18459804600234580352,0,0,0] := by decide +kernel

private theorem chunk_2759_5120 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (5120+d)) = ![706432,3707001984,0,3887068631026432,20401438397659945344,0,0,0] := by decide +kernel

private theorem chunk_2759_5376 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (5376+d)) = ![706432,3887848576,0,4076699846232832,22440163377270987136,0,0,0] := by decide +kernel

private theorem chunk_2759_5632 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (5632+d)) = ![706432,4068695168,0,4266331061439232,24575979539067705728,0,0,0] := by decide +kernel

private theorem chunk_2759_5888 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (5888+d)) = ![706432,4249541760,0,4455962276645632,26808886883050101120,0,0,0] := by decide +kernel

private theorem chunk_2759_6144 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (6144+d)) = ![706432,4430388352,0,4645593491852032,29138885409218173312,0,0,0] := by decide +kernel

private theorem chunk_2759_6400 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (6400+d)) = ![706432,4611234944,0,4835224707058432,31565975117571922304,0,0,0] := by decide +kernel

private theorem chunk_2759_6656 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (6656+d)) = ![706432,4792081536,0,5024855922264832,34090156008111348096,0,0,0] := by decide +kernel

private theorem chunk_2759_6912 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (6912+d)) = ![706432,4972928128,0,5214487137471232,36711428080836450688,0,0,0] := by decide +kernel

private theorem chunk_2759_7168 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (7168+d)) = ![706432,5153774720,0,5404118352677632,39429791335747230080,0,0,0] := by decide +kernel

private theorem chunk_2759_7424 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (7424+d)) = ![706432,5334621312,0,5593749567884032,42245245772843686272,0,0,0] := by decide +kernel

private theorem chunk_2759_7680 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (7680+d)) = ![706432,5515467904,0,5783380783090432,45157791392125819264,0,0,0] := by decide +kernel

private theorem chunk_2759_7936 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (7936+d)) = ![706432,5696314496,0,5973011998296832,48167428193593629056,0,0,0] := by decide +kernel

private theorem chunk_2759_8192 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (8192+d)) = ![706432,5877161088,0,6162643213503232,51274156177247115648,0,0,0] := by decide +kernel

private theorem chunk_2759_8448 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (8448+d)) = ![706432,6058007680,0,6352274428709632,54477975343086279040,0,0,0] := by decide +kernel

private theorem chunk_2759_8704 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (8704+d)) = ![706432,6238854272,0,6541905643916032,57778885691111119232,0,0,0] := by decide +kernel

private theorem chunk_2759_8960 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (8960+d)) = ![706432,6419700864,0,6731536859122432,61176887221321636224,0,0,0] := by decide +kernel

private theorem chunk_2759_9216 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (9216+d)) = ![706432,6600547456,0,6921168074328832,64671979933717830016,0,0,0] := by decide +kernel

private theorem chunk_2759_9472 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (9472+d)) = ![706432,6781394048,0,7110799289535232,68264163828299700608,0,0,0] := by decide +kernel

private theorem chunk_2759_9728 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (9728+d)) = ![706432,6962240640,0,7300430504741632,71953438905067248000,0,0,0] := by decide +kernel

private theorem chunk_2759_9984 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (9984+d)) = ![706432,7143087232,0,7490061719948032,75739805164020472192,0,0,0] := by decide +kernel

private theorem chunk_2759_10240 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (10240+d)) = ![706432,7323933824,0,7679692935154432,79623262605159373184,0,0,0] := by decide +kernel

private theorem chunk_2759_10496 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (10496+d)) = ![706432,7504780416,0,7869324150360832,83603811228483950976,0,0,0] := by decide +kernel

private theorem chunk_2759_10752 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (10752+d)) = ![706432,7685627008,0,8058955365567232,87681451033994205568,0,0,0] := by decide +kernel

private theorem chunk_2759_11008 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (11008+d)) = ![706432,7866473600,0,8248586580773632,91856182021690136960,0,0,0] := by decide +kernel

private theorem chunk_2759_11264 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (11264+d)) = ![706432,8047320192,0,8438217795980032,96128004191571745152,0,0,0] := by decide +kernel

private theorem chunk_2759_11520 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (11520+d)) = ![706432,8228166784,0,8627849011186432,100496917543639030144,0,0,0] := by decide +kernel

private theorem chunk_2759_11776 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (11776+d)) = ![706432,8409013376,0,8817480226392832,104962922077891991936,0,0,0] := by decide +kernel

private theorem chunk_2759_12032 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (12032+d)) = ![706432,8589859968,0,9007111441599232,109526017794330630528,0,0,0] := by decide +kernel

private theorem chunk_2759_12288 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (12288+d)) = ![706432,8770706560,0,9196742656805632,114186204692954945920,0,0,0] := by decide +kernel

private theorem chunk_2759_12544 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (12544+d)) = ![706432,8951553152,0,9386373872012032,118943482773764938112,0,0,0] := by decide +kernel

private theorem chunk_2759_12800 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (12800+d)) = ![706432,9132399744,0,9576005087218432,123797852036760607104,0,0,0] := by decide +kernel

private theorem chunk_2759_13056 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (13056+d)) = ![706432,9313246336,0,9765636302424832,128749312481941952896,0,0,0] := by decide +kernel

private theorem chunk_2759_13312 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (13312+d)) = ![706432,9494092928,0,9955267517631232,133797864109308975488,0,0,0] := by decide +kernel

private theorem chunk_2759_13568 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (13568+d)) = ![706432,9674939520,0,10144898732837632,138943506918861674880,0,0,0] := by decide +kernel

private theorem chunk_2759_13824 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (13824+d)) = ![706432,9855786112,0,10334529948044032,144186240910600051072,0,0,0] := by decide +kernel

private theorem chunk_2759_14080 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (14080+d)) = ![706432,10036632704,0,10524161163250432,149526066084524104064,0,0,0] := by decide +kernel

private theorem chunk_2759_14336 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (14336+d)) = ![706432,10217479296,0,10713792378456832,154962982440633833856,0,0,0] := by decide +kernel

private theorem chunk_2759_14592 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (14592+d)) = ![706432,10398325888,0,10903423593663232,160496989978929240448,0,0,0] := by decide +kernel

private theorem chunk_2759_14848 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (14848+d)) = ![706432,10579172480,0,11093054808869632,166128088699410323840,0,0,0] := by decide +kernel

private theorem chunk_2759_15104 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (15104+d)) = ![706432,10760019072,0,11282686024076032,171856278602077084032,0,0,0] := by decide +kernel

private theorem chunk_2759_15360 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (15360+d)) = ![706432,10940865664,0,11472317239282432,177681559686929521024,0,0,0] := by decide +kernel

private theorem chunk_2759_15616 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (15616+d)) = ![706432,11121712256,0,11661948454488832,183603931953967634816,0,0,0] := by decide +kernel

private theorem chunk_2759_15872 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (15872+d)) = ![706432,11302558848,0,11851579669695232,189623395403191425408,0,0,0] := by decide +kernel

private theorem chunk_2759_16128 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (16128+d)) = ![706432,11483405440,0,12041210884901632,195739950034600892800,0,0,0] := by decide +kernel

private theorem chunk_2759_16384 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (16384+d)) = ![706432,11664252032,0,12230842100108032,201953595848196036992,0,0,0] := by decide +kernel

private theorem chunk_2759_16640 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (16640+d)) = ![706432,11845098624,0,12420473315314432,208264332843976857984,0,0,0] := by decide +kernel

private theorem chunk_2759_16896 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (16896+d)) = ![706432,12025945216,0,12610104530520832,214672161021943355776,0,0,0] := by decide +kernel

private theorem chunk_2759_17152 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (17152+d)) = ![706432,12206791808,0,12799735745727232,221177080382095530368,0,0,0] := by decide +kernel

private theorem chunk_2759_17408 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (17408+d)) = ![706432,12387638400,0,12989366960933632,227779090924433381760,0,0,0] := by decide +kernel

private theorem chunk_2759_17664 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (17664+d)) = ![706432,12568484992,0,13178998176140032,234478192648956909952,0,0,0] := by decide +kernel

private theorem chunk_2759_17920 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (17920+d)) = ![706432,12749331584,0,13368629391346432,241274385555666114944,0,0,0] := by decide +kernel

private theorem chunk_2759_18176 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (18176+d)) = ![706432,12930178176,0,13558260606552832,248167669644560996736,0,0,0] := by decide +kernel

private theorem chunk_2759_18432 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (18432+d)) = ![706432,13111024768,0,13747891821759232,255158044915641555328,0,0,0] := by decide +kernel

private theorem chunk_2759_18688 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (18688+d)) = ![706432,13291871360,0,13937523036965632,262245511368907790720,0,0,0] := by decide +kernel

private theorem chunk_2759_18944 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (18944+d)) = ![706432,13472717952,0,14127154252172032,269430069004359702912,0,0,0] := by decide +kernel

private theorem chunk_2759_19200 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (19200+d)) = ![706432,13653564544,0,14316785467378432,276711717821997291904,0,0,0] := by decide +kernel

private theorem chunk_2759_19456 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (19456+d)) = ![706432,13834411136,0,14506416682584832,284090457821820557696,0,0,0] := by decide +kernel

private theorem chunk_2759_19712 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (19712+d)) = ![706432,14015257728,0,14696047897791232,291566289003829500288,0,0,0] := by decide +kernel

private theorem chunk_2759_19968 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (19968+d)) = ![706432,14196104320,0,14885679112997632,299139211368024119680,0,0,0] := by decide +kernel

private theorem chunk_2759_20224 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (20224+d)) = ![706432,14376950912,0,15075310328204032,306809224914404415872,0,0,0] := by decide +kernel

private theorem chunk_2759_20480 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (20480+d)) = ![706432,14557797504,0,15264941543410432,314576329642970388864,0,0,0] := by decide +kernel

private theorem chunk_2759_20736 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (20736+d)) = ![706432,14738644096,0,15454572758616832,322440525553722038656,0,0,0] := by decide +kernel

private theorem chunk_2759_20992 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (20992+d)) = ![706432,14919490688,0,15644203973823232,330401812646659365248,0,0,0] := by decide +kernel

private theorem chunk_2759_21248 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (21248+d)) = ![706432,15100337280,0,15833835189029632,338460190921782368640,0,0,0] := by decide +kernel

private theorem chunk_2759_21504 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (21504+d)) = ![706432,15281183872,0,16023466404236032,346615660379091048832,0,0,0] := by decide +kernel

private theorem chunk_2759_21760 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (21760+d)) = ![706432,15462030464,0,16213097619442432,354868221018585405824,0,0,0] := by decide +kernel

private theorem chunk_2759_22016 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (22016+d)) = ![706432,15642877056,0,16402728834648832,363217872840265439616,0,0,0] := by decide +kernel

private theorem chunk_2759_22272 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (22272+d)) = ![706432,15823723648,0,16592360049855232,371664615844131150208,0,0,0] := by decide +kernel

private theorem chunk_2759_22528 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (22528+d)) = ![706432,16004570240,0,16781991265061632,380208450030182537600,0,0,0] := by decide +kernel

private theorem chunk_2759_22784 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (22784+d)) = ![706432,16185416832,0,16971622480268032,388849375398419601792,0,0,0] := by decide +kernel

private theorem chunk_2759_23040 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (23040+d)) = ![706432,16366263424,0,17161253695474432,397587391948842342784,0,0,0] := by decide +kernel

private theorem chunk_2759_23296 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (23296+d)) = ![706432,16547110016,0,17350884910680832,406422499681450760576,0,0,0] := by decide +kernel

private theorem chunk_2759_23552 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (23552+d)) = ![706432,16727956608,0,17540516125887232,415354698596244855168,0,0,0] := by decide +kernel

private theorem chunk_2759_23808 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (23808+d)) = ![706432,16908803200,0,17730147341093632,424383988693224626560,0,0,0] := by decide +kernel

private theorem chunk_2759_24064 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (24064+d)) = ![706432,17089649792,0,17919778556300032,433510369972390074752,0,0,0] := by decide +kernel

private theorem chunk_2759_24320 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (24320+d)) = ![706432,17270496384,0,18109409771506432,442733842433741199744,0,0,0] := by decide +kernel

private theorem chunk_2759_24576 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (24576+d)) = ![701382,17326113076,13597150,18167728044486982,448798104765297386011,353557758473771075,337179293500,908176850] := by decide +kernel

private theorem chunk_2759_24832 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (24832+d)) = ![647936,16170760576,146655360,16956254303985792,423186750980003178688,3841625788130556736,3663663551744,36729843584] := by decide +kernel

private theorem chunk_2759_25088 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (25088+d)) = ![582400,14684109184,280774784,15397388843950208,388219229504065202368,7426406004332608320,7082379859200,138538676096] := by decide +kernel

private theorem chunk_2759_25344 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (25344+d)) = ![516864,13163903360,381339776,13803339062157440,351557371460950894784,10186993114735246144,9715083597056,284169596800] := by decide +kernel

private theorem chunk_2759_25600 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (25600+d)) = ![451328,11610143104,448350336,12174104958607488,313174155291550738624,12096365560228952896,11536004961536,447852801920] := by decide +kernel

private theorem chunk_2759_25856 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (25856+d)) = ![385792,10022828416,481806464,10509686533300352,273042559436755216576,13127501781704211264,12519374148864,603818487680] := by decide +kernel

private theorem chunk_2759_26112 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (26112+d)) = ![320256,8401959296,481708160,8810083786236032,231135562337454811328,13253380220051503936,12639421355264,726296850304] := by decide +kernel

private theorem chunk_2759_26368 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (26368+d)) = ![254720,6747535744,448055424,7075296717414528,187426142434540005568,12446979316161313600,11870376776960,789518086016] := by decide +kernel

private theorem chunk_2759_26624 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (26624+d)) = ![189184,5059557760,380848256,5305325326835840,141887278168901281984,10681277510924122944,10186470610176,767712391040] := by decide +kernel

private theorem chunk_2759_26880 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (26880+d)) = ![123648,3338025344,280086656,3500169614499968,94491947981429123264,7929253245230414656,7561933051136,635109961600] := by decide +kernel

private theorem chunk_2759_27136 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (27136+d)) = ![58112,1582938496,145770624,1659829580406912,45213130313014012096,4163884959970671424,3970994296064,365940993920] := by decide +kernel

private theorem chunk_2759_27392 :
    (∑ d∈Finset.range 99,affineMomentAt 1048575 2759 24731 (27392+d)) = ![4900,134380050,13198150,140907547571350,3864321834735178425,379537275748121575,361955331500,35551883850] := by decide +kernel

private theorem prefix_2759_256 : affineMoments 1048575 2759 24731 256 = ![32896,5592320,0,5863964147840,1122949134311360,0,0,0] := by
  simpa only [zero_add,affineMoments] using chunk_2759_0

private theorem prefix_2759_512 : affineMoments 1048575 2759 24731 512 = ![131328,44739072,0,46912250052864,17990847895273344,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 256 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (256+d) :=
      moment_add _ _ _ 256 256
    _ = _ := by rw [prefix_2759_256,chunk_2759_256]; decide +kernel

private theorem prefix_2759_768 : affineMoments 1048575 2759 24731 768 = ![295296,150994688,0,158329179472256,91118442786283328,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 512 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (512+d) :=
      moment_add _ _ _ 512 256
    _ = _ := by rw [prefix_2759_512,chunk_2759_512]; decide +kernel

private theorem prefix_2759_1024 : affineMoments 1048575 2759 24731 1024 = ![524800,357913600,0,375299074163200,288042039420256000,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 768 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (768+d) :=
      moment_add _ _ _ 768 256
    _ = _ := by rw [prefix_2759_768,chunk_2759_768]; decide +kernel

private theorem prefix_2759_1280 : affineMoments 1048575 2759 24731 1280 = ![819840,699050240,0,733006255882880,703319502519623360,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 1024 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (1024+d) :=
      moment_add _ _ _ 1024 256
    _ = _ := by rw [prefix_2759_1024,chunk_2759_1024]; decide +kernel

private theorem prefix_2759_1536 : affineMoments 1048575 2759 24731 1536 = ![1180416,1207959040,0,1266635046388480,1458530255916334720,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 1280 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (1280+d) :=
      moment_add _ _ _ 1280 256
    _ = _ := by rw [prefix_2759_1280,chunk_2759_1280]; decide +kernel

private theorem prefix_2759_1792 : affineMoments 1048575 2759 24731 1792 = ![1606528,1918194432,0,2011369767437184,2702275282551856704,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 1536 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (1536+d) :=
      moment_add _ _ _ 1536 256
    _ = _ := by rw [prefix_2759_1536,chunk_2759_1536]; decide +kernel

private theorem prefix_2759_2048 : affineMoments 1048575 2759 24731 2048 = ![2098176,2863310848,0,3002394740786176,4610177124477173248,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 1792 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (1792+d) :=
      moment_add _ _ _ 1792 256
    _ = _ := by rw [prefix_2759_1792,chunk_2759_1792]; decide +kernel

private theorem prefix_2759_2304 : affineMoments 1048575 2759 24731 2304 = ![2655360,4076862720,0,4274894288192640,7384879882852785600,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 2048 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (2048+d) :=
      moment_add _ _ _ 2048 256
    _ = _ := by rw [prefix_2759_2048,chunk_2759_2048]; decide +kernel

private theorem prefix_2759_2560 : affineMoments 1048575 2759 24731 2560 = ![3278080,5592404480,0,5864052731413760,11256049217948712320,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 2304 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (2304+d) :=
      moment_add _ _ _ 2304 256
    _ = _ := by rw [prefix_2759_2304,chunk_2759_2304]; decide +kernel

private theorem prefix_2759_2816 : affineMoments 1048575 2759 24731 2816 = ![3964712,7438949044,0,7800292276578492,16467054785845130794,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 2560 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (2560+d) :=
      moment_add _ _ _ 2560 256
    _ = _ := by rw [prefix_2759_2560,chunk_2759_2560]; decide +kernel

private theorem prefix_2759_3072 : affineMoments 1048575 2759 24731 3072 = ![4671144,9518331700,0,9980679970747324,22889071565361156010,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 2816 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (2816+d) :=
      moment_add _ _ _ 2816 256
    _ = _ := by rw [prefix_2759_2816,chunk_2759_2816]; decide +kernel

private theorem prefix_2759_3328 : affineMoments 1048575 2759 24731 3328 = ![5377576,11778560948,0,12350698880122556,30475992684817131818,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 3072 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (3072+d) :=
      moment_add _ _ _ 3072 256
    _ = _ := by rw [prefix_2759_3072,chunk_2759_3072]; decide +kernel

private theorem prefix_2759_3584 : affineMoments 1048575 2759 24731 3584 = ![6084008,14219636788,0,14910349004704188,39324909326398735018,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 3328 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (3328+d) :=
      moment_add _ _ _ 3328 256
    _ = _ := by rw [prefix_2759_3328,chunk_2759_3328]; decide +kernel

private theorem prefix_2759_3840 : affineMoments 1048575 2759 24731 3840 = ![6790440,16841559220,0,17659630344492220,49532912672291642410,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 3584 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (3584+d) :=
      moment_add _ _ _ 3584 256
    _ = _ := by rw [prefix_2759_3584,chunk_2759_3584]; decide +kernel

private theorem prefix_2759_4096 : affineMoments 1048575 2759 24731 4096 = ![7496872,19644328244,0,20598542899486652,61197093904681530794,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 3840 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (3840+d) :=
      moment_add _ _ _ 3840 256
    _ = _ := by rw [prefix_2759_3840,chunk_2759_3840]; decide +kernel

private theorem prefix_2759_4352 : affineMoments 1048575 2759 24731 4352 = ![8203304,22627943860,0,23727086669687484,74414544205754076970,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 4096 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (4096+d) :=
      moment_add _ _ _ 4096 256
    _ = _ := by rw [prefix_2759_4096,chunk_2759_4096]; decide +kernel

private theorem prefix_2759_4608 : affineMoments 1048575 2759 24731 4608 = ![8909736,25792406068,0,27045261655094716,89282354757694957738,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 4352 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (4352+d) :=
      moment_add _ _ _ 4352 256
    _ = _ := by rw [prefix_2759_4352,chunk_2759_4352]; decide +kernel

private theorem prefix_2759_4864 : affineMoments 1048575 2759 24731 4864 = ![9616168,29137714868,0,30553067855708348,105897616742689849898,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 4608 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (4608+d) :=
      moment_add _ _ _ 4608 256
    _ = _ := by rw [prefix_2759_4608,chunk_2759_4608]; decide +kernel

private theorem prefix_2759_5120 : affineMoments 1048575 2759 24731 5120 = ![10322600,32663870260,0,34250505271528380,124357421342924430250,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 4864 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (4864+d) :=
      moment_add _ _ _ 4864 256
    _ = _ := by rw [prefix_2759_4864,chunk_2759_4864]; decide +kernel

private theorem prefix_2759_5376 : affineMoments 1048575 2759 24731 5376 = ![11029032,36370872244,0,38137573902554812,144758859740584375594,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 5120 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (5120+d) :=
      moment_add _ _ _ 5120 256
    _ = _ := by rw [prefix_2759_5120,chunk_2759_5120]; decide +kernel

private theorem prefix_2759_5632 : affineMoments 1048575 2759 24731 5632 = ![11735464,40258720820,0,42214273748787644,167199023117855362730,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 5376 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (5376+d) :=
      moment_add _ _ _ 5376 256
    _ = _ := by rw [prefix_2759_5376,chunk_2759_5376]; decide +kernel

private theorem prefix_2759_5888 : affineMoments 1048575 2759 24731 5888 = ![12441896,44327415988,0,46480604810226876,191775002656923068458,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 5632 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (5632+d) :=
      moment_add _ _ _ 5632 256
    _ = _ := by rw [prefix_2759_5632,chunk_2759_5632]; decide +kernel

private theorem prefix_2759_6144 : affineMoments 1048575 2759 24731 6144 = ![13148328,48576957748,0,50936567086872508,218583889539973169578,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 5888 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (5888+d) :=
      moment_add _ _ _ 5888 256
    _ = _ := by rw [prefix_2759_5888,chunk_2759_5888]; decide +kernel

private theorem prefix_2759_6400 : affineMoments 1048575 2759 24731 6400 = ![13854760,53007346100,0,55582160578724540,247722774949191342890,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 6144 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (6144+d) :=
      moment_add _ _ _ 6144 256
    _ = _ := by rw [prefix_2759_6144,chunk_2759_6144]; decide +kernel

private theorem prefix_2759_6656 : affineMoments 1048575 2759 24731 6656 = ![14561192,57618581044,0,60417385285782972,279288750066763265194,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 6400 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (6400+d) :=
      moment_add _ _ _ 6400 256
    _ = _ := by rw [prefix_2759_6400,chunk_2759_6400]; decide +kernel

private theorem prefix_2759_6912 : affineMoments 1048575 2759 24731 6912 = ![15267624,62410662580,0,65442241208047804,313378906074874613290,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 6656 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (6656+d) :=
      moment_add _ _ _ 6656 256
    _ = _ := by rw [prefix_2759_6656,chunk_2759_6656]; decide +kernel

private theorem prefix_2759_7168 : affineMoments 1048575 2759 24731 7168 = ![15974056,67383590708,0,70656728345519036,350090334155711063978,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 6912 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (6912+d) :=
      moment_add _ _ _ 6912 256
    _ = _ := by rw [prefix_2759_6912,chunk_2759_6912]; decide +kernel

private theorem prefix_2759_7424 : affineMoments 1048575 2759 24731 7424 = ![16680488,72537365428,0,76060846698196668,389520125491458294058,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 7168 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (7168+d) :=
      moment_add _ _ _ 7168 256
    _ = _ := by rw [prefix_2759_7168,chunk_2759_7168]; decide +kernel

private theorem prefix_2759_7680 : affineMoments 1048575 2759 24731 7680 = ![17386920,77871986740,0,81654596266080700,431765371264301980330,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 7424 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (7424+d) :=
      moment_add _ _ _ 7424 256
    _ = _ := by rw [prefix_2759_7424,chunk_2759_7424]; decide +kernel

private theorem prefix_2759_7936 : affineMoments 1048575 2759 24731 7936 = ![18093352,83387454644,0,87437977049171132,476923162656427799594,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 7680 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (7680+d) :=
      moment_add _ _ _ 7680 256
    _ = _ := by rw [prefix_2759_7680,chunk_2759_7680]; decide +kernel

private theorem prefix_2759_8192 : affineMoments 1048575 2759 24731 8192 = ![18799784,89083769140,0,93410989047467964,525090590850021428650,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 7936 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (7936+d) :=
      moment_add _ _ _ 7936 256
    _ = _ := by rw [prefix_2759_7936,chunk_2759_7936]; decide +kernel

private theorem prefix_2759_8448 : affineMoments 1048575 2759 24731 8448 = ![19506216,94960930228,0,99573632260971196,576364747027268544298,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 8192 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (8192+d) :=
      moment_add _ _ _ 8192 256
    _ = _ := by rw [prefix_2759_8192,chunk_2759_8192]; decide +kernel

private theorem prefix_2759_8704 : affineMoments 1048575 2759 24731 8704 = ![20212648,101018937908,0,105925906689680828,630842722370354823338,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 8448 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (8448+d) :=
      moment_add _ _ _ 8448 256
    _ = _ := by rw [prefix_2759_8448,chunk_2759_8448]; decide +kernel

private theorem prefix_2759_8960 : affineMoments 1048575 2759 24731 8960 = ![20919080,107257792180,0,112467812333596860,688621608061465942570,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 8704 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (8704+d) :=
      moment_add _ _ _ 8704 256
    _ = _ := by rw [prefix_2759_8704,chunk_2759_8704]; decide +kernel

private theorem prefix_2759_9216 : affineMoments 1048575 2759 24731 9216 = ![21625512,113677493044,0,119199349192719292,749798495282787578794,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 8960 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (8960+d) :=
      moment_add _ _ _ 8960 256
    _ = _ := by rw [prefix_2759_8960,chunk_2759_8960]; decide +kernel

private theorem prefix_2759_9472 : affineMoments 1048575 2759 24731 9472 = ![22331944,120278040500,0,126120517267048124,814470475216505408810,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 9216 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (9216+d) :=
      moment_add _ _ _ 9216 256
    _ = _ := by rw [prefix_2759_9216,chunk_2759_9216]; decide +kernel

private theorem prefix_2759_9728 : affineMoments 1048575 2759 24731 9728 = ![23038376,127059434548,0,133231316556583356,882734639044805109418,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 9472 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (9472+d) :=
      moment_add _ _ _ 9472 256
    _ = _ := by rw [prefix_2759_9472,chunk_2759_9472]; decide +kernel

private theorem prefix_2759_9984 : affineMoments 1048575 2759 24731 9984 = ![23744808,134021675188,0,140531747061324988,954688077949872357418,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 9728 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (9728+d) :=
      moment_add _ _ _ 9728 256
    _ = _ := by rw [prefix_2759_9728,chunk_2759_9728]; decide +kernel

private theorem prefix_2759_10240 : affineMoments 1048575 2759 24731 10240 = ![24451240,141164762420,0,148021808781273020,1030427883113892829610,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 9984 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (9984+d) :=
      moment_add _ _ _ 9984 256
    _ = _ := by rw [prefix_2759_9984,chunk_2759_9984]; decide +kernel

private theorem prefix_2759_10496 : affineMoments 1048575 2759 24731 10496 = ![25157672,148488696244,0,155701501716427452,1110051145719052202794,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 10240 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (10240+d) :=
      moment_add _ _ _ 10240 256
    _ = _ := by rw [prefix_2759_10240,chunk_2759_10240]; decide +kernel

private theorem prefix_2759_10752 : affineMoments 1048575 2759 24731 10752 = ![25864104,155993476660,0,163570825866788284,1193654956947536153770,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 10496 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (10496+d) :=
      moment_add _ _ _ 10496 256
    _ = _ := by rw [prefix_2759_10496,chunk_2759_10496]; decide +kernel

private theorem prefix_2759_11008 : affineMoments 1048575 2759 24731 11008 = ![26570536,163679103668,0,171629781232355516,1281336407981530359338,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 10752 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (10752+d) :=
      moment_add _ _ _ 10752 256
    _ = _ := by rw [prefix_2759_10752,chunk_2759_10752]; decide +kernel

private theorem prefix_2759_11264 : affineMoments 1048575 2759 24731 11264 = ![27276968,171545577268,0,179878367813129148,1373192590003220496298,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 11008 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (11008+d) :=
      moment_add _ _ _ 11008 256
    _ = _ := by rw [prefix_2759_11008,chunk_2759_11008]; decide +kernel

private theorem prefix_2759_11520 : affineMoments 1048575 2759 24731 11520 = ![27983400,179592897460,0,188316585609109180,1469320594194792241450,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 11264 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (11264+d) :=
      moment_add _ _ _ 11264 256
    _ = _ := by rw [prefix_2759_11264,chunk_2759_11264]; decide +kernel

private theorem prefix_2759_11776 : affineMoments 1048575 2759 24731 11776 = ![28689832,187821064244,0,196944434620295612,1569817511738431271594,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 11520 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (11520+d) :=
      moment_add _ _ _ 11520 256
    _ = _ := by rw [prefix_2759_11520,chunk_2759_11520]; decide +kernel

private theorem prefix_2759_12032 : affineMoments 1048575 2759 24731 12032 = ![29396264,196230077620,0,205761914846688444,1674780433816323263530,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 11776 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (11776+d) :=
      moment_add _ _ _ 11776 256
    _ = _ := by rw [prefix_2759_11776,chunk_2759_11776]; decide +kernel

private theorem prefix_2759_12288 : affineMoments 1048575 2759 24731 12288 = ![30102696,204819937588,0,214769026288287676,1784306451610653894058,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 12032 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (12032+d) :=
      moment_add _ _ _ 12032 256
    _ = _ := by rw [prefix_2759_12032,chunk_2759_12032]; decide +kernel

private theorem prefix_2759_12544 : affineMoments 1048575 2759 24731 12544 = ![30809128,213590644148,0,223965768945093308,1898492656303608839978,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 12288 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (12288+d) :=
      moment_add _ _ _ 12288 256
    _ = _ := by rw [prefix_2759_12288,chunk_2759_12288]; decide +kernel

private theorem prefix_2759_12800 : affineMoments 1048575 2759 24731 12800 = ![31515560,222542197300,0,233352142817105340,2017436139077373778090,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 12544 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (12544+d) :=
      moment_add _ _ _ 12544 256
    _ = _ := by rw [prefix_2759_12544,chunk_2759_12544]; decide +kernel

private theorem prefix_2759_13056 : affineMoments 1048575 2759 24731 13056 = ![32221992,231674597044,0,242928147904323772,2141233991114134385194,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 12800 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (12800+d) :=
      moment_add _ _ _ 12800 256
    _ = _ := by rw [prefix_2759_12800,chunk_2759_12800]; decide +kernel

private theorem prefix_2759_13312 : affineMoments 1048575 2759 24731 13312 = ![32928424,240987843380,0,252693784206748604,2269983303596076338090,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 13056 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (13056+d) :=
      moment_add _ _ _ 13056 256
    _ = _ := by rw [prefix_2759_13056,chunk_2759_13056]; decide +kernel

private theorem prefix_2759_13568 : affineMoments 1048575 2759 24731 13568 = ![33634856,250481936308,0,262649051724379836,2403781167705385313578,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 13312 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (13312+d) :=
      moment_add _ _ _ 13312 256
    _ = _ := by rw [prefix_2759_13312,chunk_2759_13312]; decide +kernel

private theorem prefix_2759_13824 : affineMoments 1048575 2759 24731 13824 = ![34341288,260156875828,0,272793950457217468,2542724674624246988458,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 13568 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (13568+d) :=
      moment_add _ _ _ 13568 256
    _ = _ := by rw [prefix_2759_13568,chunk_2759_13568]; decide +kernel

private theorem prefix_2759_14080 : affineMoments 1048575 2759 24731 14080 = ![35047720,270012661940,0,283128480405261500,2686910915534847039530,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 13824 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (13824+d) :=
      moment_add _ _ _ 13824 256
    _ = _ := by rw [prefix_2759_13824,chunk_2759_13824]; decide +kernel

private theorem prefix_2759_14336 : affineMoments 1048575 2759 24731 14336 = ![35754152,280049294644,0,293652641568511932,2836436981619371143594,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 14080 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (14080+d) :=
      moment_add _ _ _ 14080 256
    _ = _ := by rw [prefix_2759_14080,chunk_2759_14080]; decide +kernel

private theorem prefix_2759_14592 : affineMoments 1048575 2759 24731 14592 = ![36460584,290266773940,0,304366433946968764,2991399964060004977450,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 14336 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (14336+d) :=
      moment_add _ _ _ 14336 256
    _ = _ := by rw [prefix_2759_14336,chunk_2759_14336]; decide +kernel

private theorem prefix_2759_14848 : affineMoments 1048575 2759 24731 14848 = ![37167016,300665099828,0,315269857540631996,3151896954038934217898,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 14592 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (14592+d) :=
      moment_add _ _ _ 14592 256
    _ = _ := by rw [prefix_2759_14592,chunk_2759_14592]; decide +kernel

private theorem prefix_2759_15104 : affineMoments 1048575 2759 24731 15104 = ![37873448,311244272308,0,326362912349501628,3318025042738344541738,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 14848 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (14848+d) :=
      moment_add _ _ _ 14848 256
    _ = _ := by rw [prefix_2759_14848,chunk_2759_14848]; decide +kernel

private theorem prefix_2759_15360 : affineMoments 1048575 2759 24731 15360 = ![38579880,322004291380,0,337645598373577660,3489881321340421625770,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 15104 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (15104+d) :=
      moment_add _ _ _ 15104 256
    _ = _ := by rw [prefix_2759_15104,chunk_2759_15104]; decide +kernel

private theorem prefix_2759_15616 : affineMoments 1048575 2759 24731 15616 = ![39286312,332945157044,0,349117915612860092,3667562881027351146794,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 15360 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (15360+d) :=
      moment_add _ _ _ 15360 256
    _ = _ := by rw [prefix_2759_15360,chunk_2759_15360]; decide +kernel

private theorem prefix_2759_15872 : affineMoments 1048575 2759 24731 15872 = ![39992744,344066869300,0,360779864067348924,3851166812981318781610,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 15616 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (15616+d) :=
      moment_add _ _ _ 15616 256
    _ = _ := by rw [prefix_2759_15616,chunk_2759_15616]; decide +kernel

private theorem prefix_2759_16128 : affineMoments 1048575 2759 24731 16128 = ![40699176,355369428148,0,372631443737044156,4040790208384510207018,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 15872 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (15872+d) :=
      moment_add _ _ _ 15872 256
    _ = _ := by rw [prefix_2759_15872,chunk_2759_15872]; decide +kernel

private theorem prefix_2759_16384 : affineMoments 1048575 2759 24731 16384 = ![41405608,366852833588,0,384672654621945788,4236530158419111099818,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 16128 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (16128+d) :=
      moment_add _ _ _ 16128 256
    _ = _ := by rw [prefix_2759_16128,chunk_2759_16128]; decide +kernel

private theorem prefix_2759_16640 : affineMoments 1048575 2759 24731 16640 = ![42112040,378517085620,0,396903496722053820,4438483754267307136810,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 16384 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (16384+d) :=
      moment_add _ _ _ 16384 256
    _ = _ := by rw [prefix_2759_16384,chunk_2759_16384]; decide +kernel

private theorem prefix_2759_16896 : affineMoments 1048575 2759 24731 16896 = ![42818472,390362184244,0,409323970037368252,4646748087111283994794,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 16640 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (16640+d) :=
      moment_add _ _ _ 16640 256
    _ = _ := by rw [prefix_2759_16640,chunk_2759_16640]; decide +kernel

private theorem prefix_2759_17152 : affineMoments 1048575 2759 24731 17152 = ![43524904,402388129460,0,421934074567889084,4861420248133227350570,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 16896 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (16896+d) :=
      moment_add _ _ _ 16896 256
    _ = _ := by rw [prefix_2759_16896,chunk_2759_16896]; decide +kernel

private theorem prefix_2759_17408 : affineMoments 1048575 2759 24731 17408 = ![44231336,414594921268,0,434733810313616316,5082597328515322880938,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 17152 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (17152+d) :=
      moment_add _ _ _ 17152 256
    _ = _ := by rw [prefix_2759_17152,chunk_2759_17152]; decide +kernel

private theorem prefix_2759_17664 : affineMoments 1048575 2759 24731 17664 = ![44937768,426982559668,0,447723177274549948,5310376419439756262698,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 17408 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (17408+d) :=
      moment_add _ _ _ 17408 256
    _ = _ := by rw [prefix_2759_17408,chunk_2759_17408]; decide +kernel

private theorem prefix_2759_17920 : affineMoments 1048575 2759 24731 17920 = ![45644200,439551044660,0,460902175450689980,5544854612088713172650,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 17664 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (17664+d) :=
      moment_add _ _ _ 17664 256
    _ = _ := by rw [prefix_2759_17664,chunk_2759_17664]; decide +kernel

private theorem prefix_2759_18176 : affineMoments 1048575 2759 24731 18176 = ![46350632,452300376244,0,474270804842036412,5786128997644379287594,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 17920 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (17920+d) :=
      moment_add _ _ _ 17920 256
    _ = _ := by rw [prefix_2759_17920,chunk_2759_17920]; decide +kernel

private theorem prefix_2759_18432 : affineMoments 1048575 2759 24731 18432 = ![47057064,465230554420,0,487829065448589244,6034296667288940284330,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 18176 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (18176+d) :=
      moment_add _ _ _ 18176 256
    _ = _ := by rw [prefix_2759_18176,chunk_2759_18176]; decide +kernel

private theorem prefix_2759_18688 : affineMoments 1048575 2759 24731 18688 = ![47763496,478341579188,0,501576957270348476,6289454712204581839658,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 18432 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (18432+d) :=
      moment_add _ _ _ 18432 256
    _ = _ := by rw [prefix_2759_18432,chunk_2759_18432]; decide +kernel

private theorem prefix_2759_18944 : affineMoments 1048575 2759 24731 18944 = ![48469928,491633450548,0,515514480307314108,6551700223573489630378,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 18688 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (18688+d) :=
      moment_add _ _ _ 18688 256
    _ = _ := by rw [prefix_2759_18688,chunk_2759_18688]; decide +kernel

private theorem prefix_2759_19200 : affineMoments 1048575 2759 24731 19200 = ![49176360,505106168500,0,529641634559486140,6821130292577849333290,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 18944 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (18944+d) :=
      moment_add _ _ _ 18944 256
    _ = _ := by rw [prefix_2759_18944,chunk_2759_18944]; decide +kernel

private theorem prefix_2759_19456 : affineMoments 1048575 2759 24731 19456 = ![49882792,518759733044,0,543958420026864572,7097842010399846625194,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 19200 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (19200+d) :=
      moment_add _ _ _ 19200 256
    _ = _ := by rw [prefix_2759_19200,chunk_2759_19200]; decide +kernel

private theorem prefix_2759_19712 : affineMoments 1048575 2759 24731 19712 = ![50589224,532594144180,0,558464836709449404,7381932468221667182890,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 19456 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (19456+d) :=
      moment_add _ _ _ 19456 256
    _ = _ := by rw [prefix_2759_19456,chunk_2759_19456]; decide +kernel

private theorem prefix_2759_19968 : affineMoments 1048575 2759 24731 19968 = ![51295656,546609401908,0,573160884607240636,7673498757225496683178,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 19712 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (19712+d) :=
      moment_add _ _ _ 19712 256
    _ = _ := by rw [prefix_2759_19712,chunk_2759_19712]; decide +kernel

private theorem prefix_2759_20224 : affineMoments 1048575 2759 24731 20224 = ![52002088,560805506228,0,588046563720238268,7972637968593520802858,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 19968 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (19968+d) :=
      moment_add _ _ _ 19968 256
    _ = _ := by rw [prefix_2759_19968,chunk_2759_19968]; decide +kernel

private theorem prefix_2759_20480 : affineMoments 1048575 2759 24731 20480 = ![52708520,575182457140,0,603121874048442300,8279447193507925218730,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 20224 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (20224+d) :=
      moment_add _ _ _ 20224 256
    _ = _ := by rw [prefix_2759_20224,chunk_2759_20224]; decide +kernel

private theorem prefix_2759_20736 : affineMoments 1048575 2759 24731 20736 = ![53414952,589740254644,0,618386815591852732,8594023523150895607594,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 20480 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (20480+d) :=
      moment_add _ _ _ 20480 256
    _ = _ := by rw [prefix_2759_20480,chunk_2759_20480]; decide +kernel

private theorem prefix_2759_20992 : affineMoments 1048575 2759 24731 20992 = ![54121384,604478898740,0,633841388350469564,8916464048704617646250,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 20736 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (20736+d) :=
      moment_add _ _ _ 20736 256
    _ = _ := by rw [prefix_2759_20736,chunk_2759_20736]; decide +kernel

private theorem prefix_2759_21248 : affineMoments 1048575 2759 24731 21248 = ![54827816,619398389428,0,649485592324292796,9246865861351277011498,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 20992 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (20992+d) :=
      moment_add _ _ _ 20992 256
    _ = _ := by rw [prefix_2759_20992,chunk_2759_20992]; decide +kernel

private theorem prefix_2759_21504 : affineMoments 1048575 2759 24731 21504 = ![55534248,634498726708,0,665319427513322428,9585326052273059380138,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 21248 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (21248+d) :=
      moment_add _ _ _ 21248 256
    _ = _ := by rw [prefix_2759_21248,chunk_2759_21248]; decide +kernel

private theorem prefix_2759_21760 : affineMoments 1048575 2759 24731 21760 = ![56240680,649779910580,0,681342893917558460,9931941712652150428970,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 21504 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (21504+d) :=
      moment_add _ _ _ 21504 256
    _ = _ := by rw [prefix_2759_21504,chunk_2759_21504]; decide +kernel

private theorem prefix_2759_22016 : affineMoments 1048575 2759 24731 22016 = ![56947112,665241941044,0,697555991537000892,10286809933670735834794,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 21760 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (21760+d) :=
      moment_add _ _ _ 21760 256
    _ = _ := by rw [prefix_2759_21760,chunk_2759_21760]; decide +kernel

private theorem prefix_2759_22272 : affineMoments 1048575 2759 24731 22272 = ![57653544,680884818100,0,713958720371649724,10650027806511001274410,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 22016 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (22016+d) :=
      moment_add _ _ _ 22016 256
    _ = _ := by rw [prefix_2759_22016,chunk_2759_22016]; decide +kernel

private theorem prefix_2759_22528 : affineMoments 1048575 2759 24731 22528 = ![58359976,696708541748,0,730551080421504956,11021692422355132424618,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 22272 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (22272+d) :=
      moment_add _ _ _ 22272 256
    _ = _ := by rw [prefix_2759_22272,chunk_2759_22272]; decide +kernel

private theorem prefix_2759_22784 : affineMoments 1048575 2759 24731 22784 = ![59066408,712713111988,0,747333071686566588,11401900872385314962218,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 22528 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (22528+d) :=
      moment_add _ _ _ 22528 256
    _ = _ := by rw [prefix_2759_22528,chunk_2759_22528]; decide +kernel

private theorem prefix_2759_23040 : affineMoments 1048575 2759 24731 23040 = ![59772840,728898528820,0,764304694166834620,11790750247783734564010,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 22784 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (22784+d) :=
      moment_add _ _ _ 22784 256
    _ = _ := by rw [prefix_2759_22784,chunk_2759_22784]; decide +kernel

private theorem prefix_2759_23296 : affineMoments 1048575 2759 24731 23296 = ![60479272,745264792244,0,781465947862309052,12188337639732576906794,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 23040 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (23040+d) :=
      moment_add _ _ _ 23040 256
    _ = _ := by rw [prefix_2759_23040,chunk_2759_23040]; decide +kernel

private theorem prefix_2759_23552 : affineMoments 1048575 2759 24731 23552 = ![61185704,761811902260,0,798816832772989884,12594760139414027667370,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 23296 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (23296+d) :=
      moment_add _ _ _ 23296 256
    _ = _ := by rw [prefix_2759_23296,chunk_2759_23296]; decide +kernel

private theorem prefix_2759_23808 : affineMoments 1048575 2759 24731 23808 = ![61892136,778539858868,0,816357348898877116,13010114838010272522538,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 23552 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (23552+d) :=
      moment_add _ _ _ 23552 256
    _ = _ := by rw [prefix_2759_23552,chunk_2759_23552]; decide +kernel

private theorem prefix_2759_24064 : affineMoments 1048575 2759 24731 24064 = ![62598568,795448662068,0,834087496239970748,13434498826703497149098,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 23808 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (23808+d) :=
      moment_add _ _ _ 23808 256
    _ = _ := by rw [prefix_2759_23808,chunk_2759_23808]; decide +kernel

private theorem prefix_2759_24320 : affineMoments 1048575 2759 24731 24320 = ![63305000,812538311860,0,852007274796270780,13868009196675887223850,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 24064 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (24064+d) :=
      moment_add _ _ _ 24064 256
    _ = _ := by rw [prefix_2759_24064,chunk_2759_24064]; decide +kernel

private theorem prefix_2759_24576 : affineMoments 1048575 2759 24731 24576 = ![64011432,829808808244,0,870116684567777212,14310743039109628423594,0,0,0] := by
  calc
    _ = affineMoments 1048575 2759 24731 24320 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (24320+d) :=
      moment_add _ _ _ 24320 256
    _ = _ := by rw [prefix_2759_24320,chunk_2759_24320]; decide +kernel

private theorem prefix_2759_24832 : affineMoments 1048575 2759 24731 24832 = ![64712814,847134921320,13597150,888284412612264194,14759541143874925809605,353557758473771075,337179293500,908176850] := by
  calc
    _ = affineMoments 1048575 2759 24731 24576 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (24576+d) :=
      moment_add _ _ _ 24576 256
    _ = _ := by rw [prefix_2759_24576,chunk_2759_24576]; decide +kernel

private theorem prefix_2759_25088 : affineMoments 1048575 2759 24731 25088 = ![65360750,863305681896,160252510,905240666916249986,15182727894854928988293,4195183546604327811,4000842845244,37638020434] := by
  calc
    _ = affineMoments 1048575 2759 24731 24832 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (24832+d) :=
      moment_add _ _ _ 24832 256
    _ = _ := by rw [prefix_2759_24832,chunk_2759_24832]; decide +kernel

private theorem prefix_2759_25344 : affineMoments 1048575 2759 24731 25344 = ![65943150,877989791080,441027294,920638055760200194,15570947124358994190661,11621589550936936131,11083222704444,176176696530] := by
  calc
    _ = affineMoments 1048575 2759 24731 25088 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (25088+d) :=
      moment_add _ _ _ 25088 256
    _ = _ := by rw [prefix_2759_25088,chunk_2759_25088]; decide +kernel

private theorem prefix_2759_25600 : affineMoments 1048575 2759 24731 25600 = ![66460014,891153694440,822367070,934441394822357634,15922504495819945085445,21808582665672182275,20798306301500,460346293330] := by
  calc
    _ = affineMoments 1048575 2759 24731 25344 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (25344+d) :=
      moment_add _ _ _ 25344 256
    _ = _ := by rw [prefix_2759_25344,chunk_2759_25344]; decide +kernel

private theorem prefix_2759_25856 : affineMoments 1048575 2759 24731 25856 = ![66911342,902763837544,1270717406,946615499780965122,16235678651111495824069,33904948225901135171,32334311263036,908199095250] := by
  calc
    _ = affineMoments 1048575 2759 24731 25600 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (25600+d) :=
      moment_add _ _ _ 25600 256
    _ = _ := by rw [prefix_2759_25600,chunk_2759_25600]; decide +kernel

private theorem prefix_2759_26112 : affineMoments 1048575 2759 24731 26112 = ![67297134,912786665960,1752523870,957125186314265474,16508721210548251040645,47032450007605346435,44853685411900,1512017582930] := by
  calc
    _ = affineMoments 1048575 2759 24731 25856 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (25856+d) :=
      moment_add _ _ _ 25856 256
    _ = _ := by rw [prefix_2759_25856,chunk_2759_25856]; decide +kernel

private theorem prefix_2759_26368 : affineMoments 1048575 2759 24731 26368 = ![67617390,921188625256,2234232030,965935270100501506,16739856772885705851973,60285830227656850371,57493106767164,2238314433234] := by
  calc
    _ = affineMoments 1048575 2759 24731 26112 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (26112+d) :=
      moment_add _ _ _ 26112 256
    _ = _ := by rw [prefix_2759_26112,chunk_2759_26112]; decide +kernel

private theorem prefix_2759_26624 : affineMoments 1048575 2759 24731 26624 = ![67872110,927936161000,2682287454,973010566817916034,16927282915320245857541,72732809543818163971,69363483544124,3027832519250] := by
  calc
    _ = affineMoments 1048575 2759 24731 26368 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (26368+d) :=
      moment_add _ _ _ 26368 256
    _ = _ := by rw [prefix_2759_26368,chunk_2759_26368]; decide +kernel

private theorem prefix_2759_26880 : affineMoments 1048575 2759 24731 26880 = ![68061294,932995718760,3063135710,978315892144751874,17069170193489147139525,83414087054742286915,79549954154300,3795544910290] := by
  calc
    _ = affineMoments 1048575 2759 24731 26624 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (26624+d) :=
      moment_add _ _ _ 26624 256
    _ = _ := by rw [prefix_2759_26624,chunk_2759_26624]; decide +kernel

private theorem prefix_2759_27136 : affineMoments 1048575 2759 24731 27136 = ![68184942,936333744104,3343222366,981816061759251842,17163662141470576262789,91343340299972701571,87111887205436,4430654871890] := by
  calc
    _ = affineMoments 1048575 2759 24731 26880 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (26880+d) :=
      moment_add _ _ _ 26880 256
    _ = _ := by rw [prefix_2759_26880,chunk_2759_26880]; decide +kernel

private theorem prefix_2759_27392 : affineMoments 1048575 2759 24731 27392 = ![68243054,937916682600,3488992990,983475891339658754,17208875271783590274885,95507225259943372995,91082881501500,4796595865810] := by
  calc
    _ = affineMoments 1048575 2759 24731 27136 + ∑ d∈Finset.range 256,affineMomentAt 1048575 2759 24731 (27136+d) :=
      moment_add _ _ _ 27136 256
    _ = _ := by rw [prefix_2759_27136,chunk_2759_27136]; decide +kernel

theorem cofactor_13 : affineMoments 1048575 2759 24731 27491 = ![68247954,938051062650,3502191140,983616798887230104,17212739593618325453310,95886762535691494570,91444836833000,4832147749660] := by
  calc
    _ = affineMoments 1048575 2759 24731 27392 + ∑ d∈Finset.range 99,affineMomentAt 1048575 2759 24731 (27392+d) :=
      moment_add _ _ _ 27392 99
    _ = _ := by rw [prefix_2759_27392,chunk_2759_27392]; decide +kernel

abbrev source_16 := source_13
abbrev cofactor_16 := cofactor_13

private theorem rank_8519_2759 : rankKerD 8519 2759 = 171354575000 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private theorem lchunk_8519_2759_0 :
    (∑ d∈Finset.range 256,localSlice 8519 2759 (0+d)) = 158752608928832 := by decide +kernel

private theorem lchunk_8519_2759_256 :
    (∑ d∈Finset.range 256,localSlice 8519 2759 (256+d)) = 146428865840192 := by decide +kernel

private theorem lchunk_8519_2759_512 :
    (∑ d∈Finset.range 256,localSlice 8519 2759 (512+d)) = 134620007121984 := by decide +kernel

private theorem lchunk_8519_2759_768 :
    (∑ d∈Finset.range 256,localSlice 8519 2759 (768+d)) = 123321737806912 := by decide +kernel

private theorem lchunk_8519_2759_1024 :
    (∑ d∈Finset.range 256,localSlice 8519 2759 (1024+d)) = 112529762927680 := by decide +kernel

private theorem lchunk_8519_2759_1280 :
    (∑ d∈Finset.range 256,localSlice 8519 2759 (1280+d)) = 102239787516992 := by decide +kernel

private theorem lchunk_8519_2759_1536 :
    (∑ d∈Finset.range 256,localSlice 8519 2759 (1536+d)) = 92447516607552 := by decide +kernel

private theorem lchunk_8519_2759_1792 :
    (∑ d∈Finset.range 256,localSlice 8519 2759 (1792+d)) = 83148655232064 := by decide +kernel

private theorem lchunk_8519_2759_2048 :
    (∑ d∈Finset.range 256,localSlice 8519 2759 (2048+d)) = 74338908423232 := by decide +kernel

private theorem lchunk_8519_2759_2304 :
    (∑ d∈Finset.range 256,localSlice 8519 2759 (2304+d)) = 66013981213760 := by decide +kernel

private theorem lchunk_8519_2759_2560 :
    (∑ d∈Finset.range 200,localSlice 8519 2759 (2560+d)) = 45981608292810 := by decide +kernel

private theorem lprefix_8519_2759_256 :
    (∑ d∈Finset.range 256,localSlice 8519 2759 d) = 158752608928832 := by
  simpa only [Nat.zero_add] using lchunk_8519_2759_0

private theorem lprefix_8519_2759_512 :
    (∑ d∈Finset.range 512,localSlice 8519 2759 d) = 305181474769024 := by
  exact sum_add (localSlice 8519 2759) 256 256 _ _ lprefix_8519_2759_256 lchunk_8519_2759_256

private theorem lprefix_8519_2759_768 :
    (∑ d∈Finset.range 768,localSlice 8519 2759 d) = 439801481891008 := by
  exact sum_add (localSlice 8519 2759) 512 256 _ _ lprefix_8519_2759_512 lchunk_8519_2759_512

private theorem lprefix_8519_2759_1024 :
    (∑ d∈Finset.range 1024,localSlice 8519 2759 d) = 563123219697920 := by
  exact sum_add (localSlice 8519 2759) 768 256 _ _ lprefix_8519_2759_768 lchunk_8519_2759_768

private theorem lprefix_8519_2759_1280 :
    (∑ d∈Finset.range 1280,localSlice 8519 2759 d) = 675652982625600 := by
  exact sum_add (localSlice 8519 2759) 1024 256 _ _ lprefix_8519_2759_1024 lchunk_8519_2759_1024

private theorem lprefix_8519_2759_1536 :
    (∑ d∈Finset.range 1536,localSlice 8519 2759 d) = 777892770142592 := by
  exact sum_add (localSlice 8519 2759) 1280 256 _ _ lprefix_8519_2759_1280 lchunk_8519_2759_1280

private theorem lprefix_8519_2759_1792 :
    (∑ d∈Finset.range 1792,localSlice 8519 2759 d) = 870340286750144 := by
  exact sum_add (localSlice 8519 2759) 1536 256 _ _ lprefix_8519_2759_1536 lchunk_8519_2759_1536

private theorem lprefix_8519_2759_2048 :
    (∑ d∈Finset.range 2048,localSlice 8519 2759 d) = 953488941982208 := by
  exact sum_add (localSlice 8519 2759) 1792 256 _ _ lprefix_8519_2759_1792 lchunk_8519_2759_1792

private theorem lprefix_8519_2759_2304 :
    (∑ d∈Finset.range 2304,localSlice 8519 2759 d) = 1027827850405440 := by
  exact sum_add (localSlice 8519 2759) 2048 256 _ _ lprefix_8519_2759_2048 lchunk_8519_2759_2048

private theorem lprefix_8519_2759_2560 :
    (∑ d∈Finset.range 2560,localSlice 8519 2759 d) = 1093841831619200 := by
  exact sum_add (localSlice 8519 2759) 2304 256 _ _ lprefix_8519_2759_2304 lchunk_8519_2759_2304

private theorem lprefix_8519_2759_2760 :
    (∑ d∈Finset.range 2760,localSlice 8519 2759 d) = 1139823439912010 := by
  exact sum_add (localSlice 8519 2759) 2560 200 _ _ lprefix_8519_2759_2560 lchunk_8519_2759_2560

theorem local_8519_2759 : rankKerD 8519 2759=171354575000 ∧ localMoment 8519 2759=1139823439912010 :=
  ⟨rank_8519_2759, lprefix_8519_2759_2760⟩

private theorem rank_8520_2759 : rankKerD 8520 2759 = 171397789460 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private theorem lchunk_8520_2759_0 :
    (∑ d∈Finset.range 256,localSlice 8520 2759 (0+d)) = 158801493352640 := by decide +kernel

private theorem lchunk_8520_2759_256 :
    (∑ d∈Finset.range 256,localSlice 8520 2759 (256+d)) = 146475205632192 := by decide +kernel

private theorem lchunk_8520_2759_512 :
    (∑ d∈Finset.range 256,localSlice 8520 2759 (512+d)) = 134663852613824 := by decide +kernel

private theorem lchunk_8520_2759_768 :
    (∑ d∈Finset.range 256,localSlice 8520 2759 (768+d)) = 123363139330240 := by decide +kernel

private theorem lchunk_8520_2759_1024 :
    (∑ d∈Finset.range 256,localSlice 8520 2759 (1024+d)) = 112568770814144 := by decide +kernel

private theorem lchunk_8520_2759_1280 :
    (∑ d∈Finset.range 256,localSlice 8520 2759 (1280+d)) = 102276452098240 := by decide +kernel

private theorem lchunk_8520_2759_1536 :
    (∑ d∈Finset.range 256,localSlice 8520 2759 (1536+d)) = 92481888215232 := by decide +kernel

private theorem lchunk_8520_2759_1792 :
    (∑ d∈Finset.range 256,localSlice 8520 2759 (1792+d)) = 83180784197824 := by decide +kernel

private theorem lchunk_8520_2759_2048 :
    (∑ d∈Finset.range 256,localSlice 8520 2759 (2048+d)) = 74368845078720 := by decide +kernel

private theorem lchunk_8520_2759_2304 :
    (∑ d∈Finset.range 256,localSlice 8520 2759 (2304+d)) = 66041775890624 := by decide +kernel

private theorem lchunk_8520_2759_2560 :
    (∑ d∈Finset.range 200,localSlice 8520 2759 (2560+d)) = 46001815891470 := by decide +kernel

private theorem lprefix_8520_2759_256 :
    (∑ d∈Finset.range 256,localSlice 8520 2759 d) = 158801493352640 := by
  simpa only [Nat.zero_add] using lchunk_8520_2759_0

private theorem lprefix_8520_2759_512 :
    (∑ d∈Finset.range 512,localSlice 8520 2759 d) = 305276698984832 := by
  exact sum_add (localSlice 8520 2759) 256 256 _ _ lprefix_8520_2759_256 lchunk_8520_2759_256

private theorem lprefix_8520_2759_768 :
    (∑ d∈Finset.range 768,localSlice 8520 2759 d) = 439940551598656 := by
  exact sum_add (localSlice 8520 2759) 512 256 _ _ lprefix_8520_2759_512 lchunk_8520_2759_512

private theorem lprefix_8520_2759_1024 :
    (∑ d∈Finset.range 1024,localSlice 8520 2759 d) = 563303690928896 := by
  exact sum_add (localSlice 8520 2759) 768 256 _ _ lprefix_8520_2759_768 lchunk_8520_2759_768

private theorem lprefix_8520_2759_1280 :
    (∑ d∈Finset.range 1280,localSlice 8520 2759 d) = 675872461743040 := by
  exact sum_add (localSlice 8520 2759) 1024 256 _ _ lprefix_8520_2759_1024 lchunk_8520_2759_1024

private theorem lprefix_8520_2759_1536 :
    (∑ d∈Finset.range 1536,localSlice 8520 2759 d) = 778148913841280 := by
  exact sum_add (localSlice 8520 2759) 1280 256 _ _ lprefix_8520_2759_1280 lchunk_8520_2759_1280

private theorem lprefix_8520_2759_1792 :
    (∑ d∈Finset.range 1792,localSlice 8520 2759 d) = 870630802056512 := by
  exact sum_add (localSlice 8520 2759) 1536 256 _ _ lprefix_8520_2759_1536 lchunk_8520_2759_1536

private theorem lprefix_8520_2759_2048 :
    (∑ d∈Finset.range 2048,localSlice 8520 2759 d) = 953811586254336 := by
  exact sum_add (localSlice 8520 2759) 1792 256 _ _ lprefix_8520_2759_1792 lchunk_8520_2759_1792

private theorem lprefix_8520_2759_2304 :
    (∑ d∈Finset.range 2304,localSlice 8520 2759 d) = 1028180431333056 := by
  exact sum_add (localSlice 8520 2759) 2048 256 _ _ lprefix_8520_2759_2048 lchunk_8520_2759_2048

private theorem lprefix_8520_2759_2560 :
    (∑ d∈Finset.range 2560,localSlice 8520 2759 d) = 1094222207223680 := by
  exact sum_add (localSlice 8520 2759) 2304 256 _ _ lprefix_8520_2759_2304 lchunk_8520_2759_2304

private theorem lprefix_8520_2759_2760 :
    (∑ d∈Finset.range 2760,localSlice 8520 2759 d) = 1140224023115150 := by
  exact sum_add (localSlice 8520 2759) 2560 200 _ _ lprefix_8520_2759_2560 lchunk_8520_2759_2560

theorem local_8520_2759 : rankKerD 8520 2759=171397789460 ∧ localMoment 8520 2759=1140224023115150 :=
  ⟨rank_8520_2759, lprefix_8520_2759_2760⟩

private theorem rank_8520_2760 : rankKerD 8520 2760 = 171450680600 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private theorem lchunk_8520_2760_0 :
    (∑ d∈Finset.range 256,localSlice 8520 2760 (0+d)) = 158825453525440 := by decide +kernel

private theorem lchunk_8520_2760_256 :
    (∑ d∈Finset.range 256,localSlice 8520 2760 (256+d)) = 146497901746624 := by decide +kernel

private theorem lchunk_8520_2760_512 :
    (∑ d∈Finset.range 256,localSlice 8520 2760 (512+d)) = 134685318224320 := by decide +kernel

private theorem lchunk_8520_2760_768 :
    (∑ d∈Finset.range 256,localSlice 8520 2760 (768+d)) = 123383407991232 := by decide +kernel

private theorem lchunk_8520_2760_1024 :
    (∑ d∈Finset.range 256,localSlice 8520 2760 (1024+d)) = 112587876080064 := by decide +kernel

private theorem lchunk_8520_2760_1280 :
    (∑ d∈Finset.range 256,localSlice 8520 2760 (1280+d)) = 102294427523520 := by decide +kernel

private theorem lchunk_8520_2760_1536 :
    (∑ d∈Finset.range 256,localSlice 8520 2760 (1536+d)) = 92498767354304 := by decide +kernel

private theorem lchunk_8520_2760_1792 :
    (∑ d∈Finset.range 256,localSlice 8520 2760 (1792+d)) = 83196600605120 := by decide +kernel

private theorem lchunk_8520_2760_2048 :
    (∑ d∈Finset.range 256,localSlice 8520 2760 (2048+d)) = 74383632308672 := by decide +kernel

private theorem lchunk_8520_2760_2304 :
    (∑ d∈Finset.range 256,localSlice 8520 2760 (2304+d)) = 66055567497664 := by decide +kernel

private theorem lchunk_8520_2760_2560 :
    (∑ d∈Finset.range 201,localSlice 8520 2760 (2560+d)) = 46230907527830 := by decide +kernel

private theorem lprefix_8520_2760_256 :
    (∑ d∈Finset.range 256,localSlice 8520 2760 d) = 158825453525440 := by
  simpa only [Nat.zero_add] using lchunk_8520_2760_0

private theorem lprefix_8520_2760_512 :
    (∑ d∈Finset.range 512,localSlice 8520 2760 d) = 305323355272064 := by
  exact sum_add (localSlice 8520 2760) 256 256 _ _ lprefix_8520_2760_256 lchunk_8520_2760_256

private theorem lprefix_8520_2760_768 :
    (∑ d∈Finset.range 768,localSlice 8520 2760 d) = 440008673496384 := by
  exact sum_add (localSlice 8520 2760) 512 256 _ _ lprefix_8520_2760_512 lchunk_8520_2760_512

private theorem lprefix_8520_2760_1024 :
    (∑ d∈Finset.range 1024,localSlice 8520 2760 d) = 563392081487616 := by
  exact sum_add (localSlice 8520 2760) 768 256 _ _ lprefix_8520_2760_768 lchunk_8520_2760_768

private theorem lprefix_8520_2760_1280 :
    (∑ d∈Finset.range 1280,localSlice 8520 2760 d) = 675979957567680 := by
  exact sum_add (localSlice 8520 2760) 1024 256 _ _ lprefix_8520_2760_1024 lchunk_8520_2760_1024

private theorem lprefix_8520_2760_1536 :
    (∑ d∈Finset.range 1536,localSlice 8520 2760 d) = 778274385091200 := by
  exact sum_add (localSlice 8520 2760) 1280 256 _ _ lprefix_8520_2760_1280 lchunk_8520_2760_1280

private theorem lprefix_8520_2760_1792 :
    (∑ d∈Finset.range 1792,localSlice 8520 2760 d) = 870773152445504 := by
  exact sum_add (localSlice 8520 2760) 1536 256 _ _ lprefix_8520_2760_1536 lchunk_8520_2760_1536

private theorem lprefix_8520_2760_2048 :
    (∑ d∈Finset.range 2048,localSlice 8520 2760 d) = 953969753050624 := by
  exact sum_add (localSlice 8520 2760) 1792 256 _ _ lprefix_8520_2760_1792 lchunk_8520_2760_1792

private theorem lprefix_8520_2760_2304 :
    (∑ d∈Finset.range 2304,localSlice 8520 2760 d) = 1028353385359296 := by
  exact sum_add (localSlice 8520 2760) 2048 256 _ _ lprefix_8520_2760_2048 lchunk_8520_2760_2048

private theorem lprefix_8520_2760_2560 :
    (∑ d∈Finset.range 2560,localSlice 8520 2760 d) = 1094408952856960 := by
  exact sum_add (localSlice 8520 2760) 2304 256 _ _ lprefix_8520_2760_2304 lchunk_8520_2760_2304

private theorem lprefix_8520_2760_2761 :
    (∑ d∈Finset.range 2761,localSlice 8520 2760 d) = 1140639860384790 := by
  exact sum_add (localSlice 8520 2760) 2560 201 _ _ lprefix_8520_2760_2560 lchunk_8520_2760_2560

theorem local_8520_2760 : rankKerD 8520 2760=171450680600 ∧ localMoment 8520 2760=1140639860384790 :=
  ⟨rank_8520_2760, lprefix_8520_2760_2761⟩

private theorem rank_8867_2759 : rankKerD 8867 2759 = 186726433262 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private theorem lchunk_8867_2759_0 :
    (∑ d∈Finset.range 256,localSlice 8867 2759 (0+d)) = 176375677827136 := by decide +kernel

private theorem lchunk_8867_2759_256 :
    (∑ d∈Finset.range 256,localSlice 8867 2759 (256+d)) = 163150575138880 := by decide +kernel

private theorem lchunk_8867_2759_512 :
    (∑ d∈Finset.range 256,localSlice 8867 2759 (512+d)) = 150457872234560 := by decide +kernel

private theorem lchunk_8867_2759_768 :
    (∑ d∈Finset.range 256,localSlice 8867 2759 (768+d)) = 138293274146880 := by decide +kernel

private theorem lchunk_8867_2759_1024 :
    (∑ d∈Finset.range 256,localSlice 8867 2759 (1024+d)) = 126652485908544 := by decide +kernel

private theorem lchunk_8867_2759_1280 :
    (∑ d∈Finset.range 256,localSlice 8867 2759 (1280+d)) = 115531212552256 := by decide +kernel

private theorem lchunk_8867_2759_1536 :
    (∑ d∈Finset.range 256,localSlice 8867 2759 (1536+d)) = 104925159110720 := by decide +kernel

private theorem lchunk_8867_2759_1792 :
    (∑ d∈Finset.range 256,localSlice 8867 2759 (1792+d)) = 94830030616640 := by decide +kernel

private theorem lchunk_8867_2759_2048 :
    (∑ d∈Finset.range 256,localSlice 8867 2759 (2048+d)) = 85241532102720 := by decide +kernel

private theorem lchunk_8867_2759_2304 :
    (∑ d∈Finset.range 256,localSlice 8867 2759 (2304+d)) = 76155368601664 := by decide +kernel

private theorem lchunk_8867_2759_2560 :
    (∑ d∈Finset.range 200,localSlice 8867 2759 (2560+d)) = 53368244678658 := by decide +kernel

private theorem lprefix_8867_2759_256 :
    (∑ d∈Finset.range 256,localSlice 8867 2759 d) = 176375677827136 := by
  simpa only [Nat.zero_add] using lchunk_8867_2759_0

private theorem lprefix_8867_2759_512 :
    (∑ d∈Finset.range 512,localSlice 8867 2759 d) = 339526252966016 := by
  exact sum_add (localSlice 8867 2759) 256 256 _ _ lprefix_8867_2759_256 lchunk_8867_2759_256

private theorem lprefix_8867_2759_768 :
    (∑ d∈Finset.range 768,localSlice 8867 2759 d) = 489984125200576 := by
  exact sum_add (localSlice 8867 2759) 512 256 _ _ lprefix_8867_2759_512 lchunk_8867_2759_512

private theorem lprefix_8867_2759_1024 :
    (∑ d∈Finset.range 1024,localSlice 8867 2759 d) = 628277399347456 := by
  exact sum_add (localSlice 8867 2759) 768 256 _ _ lprefix_8867_2759_768 lchunk_8867_2759_768

private theorem lprefix_8867_2759_1280 :
    (∑ d∈Finset.range 1280,localSlice 8867 2759 d) = 754929885256000 := by
  exact sum_add (localSlice 8867 2759) 1024 256 _ _ lprefix_8867_2759_1024 lchunk_8867_2759_1024

private theorem lprefix_8867_2759_1536 :
    (∑ d∈Finset.range 1536,localSlice 8867 2759 d) = 870461097808256 := by
  exact sum_add (localSlice 8867 2759) 1280 256 _ _ lprefix_8867_2759_1280 lchunk_8867_2759_1280

private theorem lprefix_8867_2759_1792 :
    (∑ d∈Finset.range 1792,localSlice 8867 2759 d) = 975386256918976 := by
  exact sum_add (localSlice 8867 2759) 1536 256 _ _ lprefix_8867_2759_1536 lchunk_8867_2759_1536

private theorem lprefix_8867_2759_2048 :
    (∑ d∈Finset.range 2048,localSlice 8867 2759 d) = 1070216287535616 := by
  exact sum_add (localSlice 8867 2759) 1792 256 _ _ lprefix_8867_2759_1792 lchunk_8867_2759_1792

private theorem lprefix_8867_2759_2304 :
    (∑ d∈Finset.range 2304,localSlice 8867 2759 d) = 1155457819638336 := by
  exact sum_add (localSlice 8867 2759) 2048 256 _ _ lprefix_8867_2759_2048 lchunk_8867_2759_2048

private theorem lprefix_8867_2759_2560 :
    (∑ d∈Finset.range 2560,localSlice 8867 2759 d) = 1231613188240000 := by
  exact sum_add (localSlice 8867 2759) 2304 256 _ _ lprefix_8867_2759_2304 lchunk_8867_2759_2304

private theorem lprefix_8867_2759_2760 :
    (∑ d∈Finset.range 2760,localSlice 8867 2759 d) = 1284981432918658 := by
  exact sum_add (localSlice 8867 2759) 2560 200 _ _ lprefix_8867_2759_2560 lchunk_8867_2759_2560

theorem local_8867_2759 : rankKerD 8867 2759=186726433262 ∧ localMoment 8867 2759=1284981432918658 :=
  ⟨rank_8867_2759, lprefix_8867_2759_2760⟩

private theorem rank_8868_2760 : rankKerD 8868 2760 = 186829550366 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private theorem lchunk_8868_2760_0 :
    (∑ d∈Finset.range 256,localSlice 8868 2760 (0+d)) = 176453838571968 := by decide +kernel

private theorem lchunk_8868_2760_256 :
    (∑ d∈Finset.range 256,localSlice 8868 2760 (256+d)) = 163224790354368 := by decide +kernel

private theorem lchunk_8868_2760_512 :
    (∑ d∈Finset.range 256,localSlice 8868 2760 (512+d)) = 150528225806784 := by decide +kernel

private theorem lchunk_8868_2760_768 :
    (∑ d∈Finset.range 256,localSlice 8868 2760 (768+d)) = 138359849961920 := by decide +kernel

private theorem lchunk_8868_2760_1024 :
    (∑ d∈Finset.range 256,localSlice 8868 2760 (1024+d)) = 126715367852480 := by decide +kernel

private theorem lchunk_8868_2760_1280 :
    (∑ d∈Finset.range 256,localSlice 8868 2760 (1280+d)) = 115590484511168 := by decide +kernel

private theorem lchunk_8868_2760_1536 :
    (∑ d∈Finset.range 256,localSlice 8868 2760 (1536+d)) = 104980904970688 := by decide +kernel

private theorem lchunk_8868_2760_1792 :
    (∑ d∈Finset.range 256,localSlice 8868 2760 (1792+d)) = 94882334263744 := by decide +kernel

private theorem lchunk_8868_2760_2048 :
    (∑ d∈Finset.range 256,localSlice 8868 2760 (2048+d)) = 85290477423040 := by decide +kernel

private theorem lchunk_8868_2760_2304 :
    (∑ d∈Finset.range 256,localSlice 8868 2760 (2304+d)) = 76201039481280 := by decide +kernel

private theorem lchunk_8868_2760_2560 :
    (∑ d∈Finset.range 201,localSlice 8868 2760 (2560+d)) = 53656549461778 := by decide +kernel

private theorem lprefix_8868_2760_256 :
    (∑ d∈Finset.range 256,localSlice 8868 2760 d) = 176453838571968 := by
  simpa only [Nat.zero_add] using lchunk_8868_2760_0

private theorem lprefix_8868_2760_512 :
    (∑ d∈Finset.range 512,localSlice 8868 2760 d) = 339678628926336 := by
  exact sum_add (localSlice 8868 2760) 256 256 _ _ lprefix_8868_2760_256 lchunk_8868_2760_256

private theorem lprefix_8868_2760_768 :
    (∑ d∈Finset.range 768,localSlice 8868 2760 d) = 490206854733120 := by
  exact sum_add (localSlice 8868 2760) 512 256 _ _ lprefix_8868_2760_512 lchunk_8868_2760_512

private theorem lprefix_8868_2760_1024 :
    (∑ d∈Finset.range 1024,localSlice 8868 2760 d) = 628566704695040 := by
  exact sum_add (localSlice 8868 2760) 768 256 _ _ lprefix_8868_2760_768 lchunk_8868_2760_768

private theorem lprefix_8868_2760_1280 :
    (∑ d∈Finset.range 1280,localSlice 8868 2760 d) = 755282072547520 := by
  exact sum_add (localSlice 8868 2760) 1024 256 _ _ lprefix_8868_2760_1024 lchunk_8868_2760_1024

private theorem lprefix_8868_2760_1536 :
    (∑ d∈Finset.range 1536,localSlice 8868 2760 d) = 870872557058688 := by
  exact sum_add (localSlice 8868 2760) 1280 256 _ _ lprefix_8868_2760_1280 lchunk_8868_2760_1280

private theorem lprefix_8868_2760_1792 :
    (∑ d∈Finset.range 1792,localSlice 8868 2760 d) = 975853462029376 := by
  exact sum_add (localSlice 8868 2760) 1536 256 _ _ lprefix_8868_2760_1536 lchunk_8868_2760_1536

private theorem lprefix_8868_2760_2048 :
    (∑ d∈Finset.range 2048,localSlice 8868 2760 d) = 1070735796293120 := by
  exact sum_add (localSlice 8868 2760) 1792 256 _ _ lprefix_8868_2760_1792 lchunk_8868_2760_1792

private theorem lprefix_8868_2760_2304 :
    (∑ d∈Finset.range 2304,localSlice 8868 2760 d) = 1156026273716160 := by
  exact sum_add (localSlice 8868 2760) 2048 256 _ _ lprefix_8868_2760_2048 lchunk_8868_2760_2048

private theorem lprefix_8868_2760_2560 :
    (∑ d∈Finset.range 2560,localSlice 8868 2760 d) = 1232227313197440 := by
  exact sum_add (localSlice 8868 2760) 2304 256 _ _ lprefix_8868_2760_2304 lchunk_8868_2760_2304

private theorem lprefix_8868_2760_2761 :
    (∑ d∈Finset.range 2761,localSlice 8868 2760 d) = 1285883862659218 := by
  exact sum_add (localSlice 8868 2760) 2560 201 _ _ lprefix_8868_2760_2560 lchunk_8868_2760_2560

theorem local_8868_2760 : rankKerD 8868 2760=186829550366 ∧ localMoment 8868 2760=1285883862659218 :=
  ⟨rank_8868_2760, lprefix_8868_2760_2761⟩

private theorem rank_9238_2759 : rankKerD 9238 2759 = 203850341539 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private theorem lchunk_9238_2759_0 :
    (∑ d∈Finset.range 256,localSlice 9238 2759 (0+d)) = 196546510082752 := by decide +kernel

private theorem lchunk_9238_2759_256 :
    (∑ d∈Finset.range 256,localSlice 9238 2759 (256+d)) = 182325511852736 := by decide +kernel

private theorem lchunk_9238_2759_512 :
    (∑ d∈Finset.range 256,localSlice 9238 2759 (512+d)) = 168655586448064 := by decide +kernel

private theorem lchunk_9238_2759_768 :
    (∑ d∈Finset.range 256,localSlice 9238 2759 (768+d)) = 155532438901440 := by decide +kernel

private theorem lchunk_9238_2759_1024 :
    (∑ d∈Finset.range 256,localSlice 9238 2759 (1024+d)) = 142951774245568 := by decide +kernel

private theorem lchunk_9238_2759_1280 :
    (∑ d∈Finset.range 256,localSlice 9238 2759 (1280+d)) = 130909297513152 := by decide +kernel

private theorem lchunk_9238_2759_1536 :
    (∑ d∈Finset.range 256,localSlice 9238 2759 (1536+d)) = 119400713736896 := by decide +kernel

private theorem lchunk_9238_2759_1792 :
    (∑ d∈Finset.range 256,localSlice 9238 2759 (1792+d)) = 108421727949504 := by decide +kernel

private theorem lchunk_9238_2759_2048 :
    (∑ d∈Finset.range 256,localSlice 9238 2759 (2048+d)) = 97968045183680 := by decide +kernel

private theorem lchunk_9238_2759_2304 :
    (∑ d∈Finset.range 256,localSlice 9238 2759 (2304+d)) = 88035370472128 := by decide +kernel

private theorem lchunk_9238_2759_2560 :
    (∑ d∈Finset.range 200,localSlice 9238 2759 (2560+d)) = 62051400322632 := by decide +kernel

private theorem lprefix_9238_2759_256 :
    (∑ d∈Finset.range 256,localSlice 9238 2759 d) = 196546510082752 := by
  simpa only [Nat.zero_add] using lchunk_9238_2759_0

private theorem lprefix_9238_2759_512 :
    (∑ d∈Finset.range 512,localSlice 9238 2759 d) = 378872021935488 := by
  exact sum_add (localSlice 9238 2759) 256 256 _ _ lprefix_9238_2759_256 lchunk_9238_2759_256

private theorem lprefix_9238_2759_768 :
    (∑ d∈Finset.range 768,localSlice 9238 2759 d) = 547527608383552 := by
  exact sum_add (localSlice 9238 2759) 512 256 _ _ lprefix_9238_2759_512 lchunk_9238_2759_512

private theorem lprefix_9238_2759_1024 :
    (∑ d∈Finset.range 1024,localSlice 9238 2759 d) = 703060047284992 := by
  exact sum_add (localSlice 9238 2759) 768 256 _ _ lprefix_9238_2759_768 lchunk_9238_2759_768

private theorem lprefix_9238_2759_1280 :
    (∑ d∈Finset.range 1280,localSlice 9238 2759 d) = 846011821530560 := by
  exact sum_add (localSlice 9238 2759) 1024 256 _ _ lprefix_9238_2759_1024 lchunk_9238_2759_1024

private theorem lprefix_9238_2759_1536 :
    (∑ d∈Finset.range 1536,localSlice 9238 2759 d) = 976921119043712 := by
  exact sum_add (localSlice 9238 2759) 1280 256 _ _ lprefix_9238_2759_1280 lchunk_9238_2759_1280

private theorem lprefix_9238_2759_1792 :
    (∑ d∈Finset.range 1792,localSlice 9238 2759 d) = 1096321832780608 := by
  exact sum_add (localSlice 9238 2759) 1536 256 _ _ lprefix_9238_2759_1536 lchunk_9238_2759_1536

private theorem lprefix_9238_2759_2048 :
    (∑ d∈Finset.range 2048,localSlice 9238 2759 d) = 1204743560730112 := by
  exact sum_add (localSlice 9238 2759) 1792 256 _ _ lprefix_9238_2759_1792 lchunk_9238_2759_1792

private theorem lprefix_9238_2759_2304 :
    (∑ d∈Finset.range 2304,localSlice 9238 2759 d) = 1302711605913792 := by
  exact sum_add (localSlice 9238 2759) 2048 256 _ _ lprefix_9238_2759_2048 lchunk_9238_2759_2048

private theorem lprefix_9238_2759_2560 :
    (∑ d∈Finset.range 2560,localSlice 9238 2759 d) = 1390746976385920 := by
  exact sum_add (localSlice 9238 2759) 2304 256 _ _ lprefix_9238_2759_2304 lchunk_9238_2759_2304

private theorem lprefix_9238_2759_2760 :
    (∑ d∈Finset.range 2760,localSlice 9238 2759 d) = 1452798376708552 := by
  exact sum_add (localSlice 9238 2759) 2560 200 _ _ lprefix_9238_2759_2560 lchunk_9238_2759_2560

theorem local_9238_2759 : rankKerD 9238 2759=203850341539 ∧ localMoment 9238 2759=1452798376708552 :=
  ⟨rank_9238_2759, lprefix_9238_2759_2760⟩

private theorem rank_9240_2760 : rankKerD 9240 2760 = 204008404160 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private theorem lchunk_9240_2760_0 :
    (∑ d∈Finset.range 256,localSlice 9240 2760 (0+d)) = 196686902557120 := by decide +kernel

private theorem lchunk_9240_2760_256 :
    (∑ d∈Finset.range 256,localSlice 9240 2760 (256+d)) = 182459079408064 := by decide +kernel

private theorem lchunk_9240_2760_512 :
    (∑ d∈Finset.range 256,localSlice 9240 2760 (512+d)) = 168782463302080 := by decide +kernel

private theorem lchunk_9240_2760_768 :
    (∑ d∈Finset.range 256,localSlice 9240 2760 (768+d)) = 155652759271872 := by decide +kernel

private theorem lchunk_9240_2760_1024 :
    (∑ d∈Finset.range 256,localSlice 9240 2760 (1024+d)) = 143065672350144 := by decide +kernel

private theorem lchunk_9240_2760_1280 :
    (∑ d∈Finset.range 256,localSlice 9240 2760 (1280+d)) = 131016907569600 := by decide +kernel

private theorem lchunk_9240_2760_1536 :
    (∑ d∈Finset.range 256,localSlice 9240 2760 (1536+d)) = 119502169962944 := by decide +kernel

private theorem lchunk_9240_2760_1792 :
    (∑ d∈Finset.range 256,localSlice 9240 2760 (1792+d)) = 108517164562880 := by decide +kernel

private theorem lchunk_9240_2760_2048 :
    (∑ d∈Finset.range 256,localSlice 9240 2760 (2048+d)) = 98057596402112 := by decide +kernel

private theorem lchunk_9240_2760_2304 :
    (∑ d∈Finset.range 256,localSlice 9240 2760 (2304+d)) = 88119170513344 := by decide +kernel

private theorem lchunk_9240_2760_2560 :
    (∑ d∈Finset.range 201,localSlice 9240 2760 (2560+d)) = 62410144201190 := by decide +kernel

private theorem lprefix_9240_2760_256 :
    (∑ d∈Finset.range 256,localSlice 9240 2760 d) = 196686902557120 := by
  simpa only [Nat.zero_add] using lchunk_9240_2760_0

private theorem lprefix_9240_2760_512 :
    (∑ d∈Finset.range 512,localSlice 9240 2760 d) = 379145981965184 := by
  exact sum_add (localSlice 9240 2760) 256 256 _ _ lprefix_9240_2760_256 lchunk_9240_2760_256

private theorem lprefix_9240_2760_768 :
    (∑ d∈Finset.range 768,localSlice 9240 2760 d) = 547928445267264 := by
  exact sum_add (localSlice 9240 2760) 512 256 _ _ lprefix_9240_2760_512 lchunk_9240_2760_512

private theorem lprefix_9240_2760_1024 :
    (∑ d∈Finset.range 1024,localSlice 9240 2760 d) = 703581204539136 := by
  exact sum_add (localSlice 9240 2760) 768 256 _ _ lprefix_9240_2760_768 lchunk_9240_2760_768

private theorem lprefix_9240_2760_1280 :
    (∑ d∈Finset.range 1280,localSlice 9240 2760 d) = 846646876889280 := by
  exact sum_add (localSlice 9240 2760) 1024 256 _ _ lprefix_9240_2760_1024 lchunk_9240_2760_1024

private theorem lprefix_9240_2760_1536 :
    (∑ d∈Finset.range 1536,localSlice 9240 2760 d) = 977663784458880 := by
  exact sum_add (localSlice 9240 2760) 1280 256 _ _ lprefix_9240_2760_1280 lchunk_9240_2760_1280

private theorem lprefix_9240_2760_1792 :
    (∑ d∈Finset.range 1792,localSlice 9240 2760 d) = 1097165954421824 := by
  exact sum_add (localSlice 9240 2760) 1536 256 _ _ lprefix_9240_2760_1536 lchunk_9240_2760_1536

private theorem lprefix_9240_2760_2048 :
    (∑ d∈Finset.range 2048,localSlice 9240 2760 d) = 1205683118984704 := by
  exact sum_add (localSlice 9240 2760) 1792 256 _ _ lprefix_9240_2760_1792 lchunk_9240_2760_1792

private theorem lprefix_9240_2760_2304 :
    (∑ d∈Finset.range 2304,localSlice 9240 2760 d) = 1303740715386816 := by
  exact sum_add (localSlice 9240 2760) 2048 256 _ _ lprefix_9240_2760_2048 lchunk_9240_2760_2048

private theorem lprefix_9240_2760_2560 :
    (∑ d∈Finset.range 2560,localSlice 9240 2760 d) = 1391859885900160 := by
  exact sum_add (localSlice 9240 2760) 2304 256 _ _ lprefix_9240_2760_2304 lchunk_9240_2760_2304

private theorem lprefix_9240_2760_2761 :
    (∑ d∈Finset.range 2761,localSlice 9240 2760 d) = 1454270030101350 := by
  exact sum_add (localSlice 9240 2760) 2560 201 _ _ lprefix_9240_2760_2560 lchunk_9240_2760_2560

theorem local_9240_2760 : rankKerD 9240 2760=204008404160 ∧ localMoment 9240 2760=1454270030101350 :=
  ⟨rank_9240_2760, lprefix_9240_2760_2761⟩

private theorem rank_9597_2759 : rankKerD 9597 2759 = 221143558937 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private theorem lchunk_9597_2759_0 :
    (∑ d∈Finset.range 256,localSlice 9597 2759 (0+d)) = 217471892754496 := by decide +kernel

private theorem lchunk_9597_2759_256 :
    (∑ d∈Finset.range 256,localSlice 9597 2759 (256+d)) = 202252861198400 := by decide +kernel

private theorem lchunk_9597_2759_512 :
    (∑ d∈Finset.range 256,localSlice 9597 2759 (512+d)) = 187602971529280 := by decide +kernel

private theorem lchunk_9597_2759_768 :
    (∑ d∈Finset.range 256,localSlice 9597 2759 (768+d)) = 173517928779840 := by decide +kernel

private theorem lchunk_9597_2759_1024 :
    (∑ d∈Finset.range 256,localSlice 9597 2759 (1024+d)) = 159993437982784 := by decide +kernel

private theorem lchunk_9597_2759_1280 :
    (∑ d∈Finset.range 256,localSlice 9597 2759 (1280+d)) = 147025204170816 := by decide +kernel

private theorem lchunk_9597_2759_1536 :
    (∑ d∈Finset.range 256,localSlice 9597 2759 (1536+d)) = 134608932376640 := by decide +kernel

private theorem lchunk_9597_2759_1792 :
    (∑ d∈Finset.range 256,localSlice 9597 2759 (1792+d)) = 122740327632960 := by decide +kernel

private theorem lchunk_9597_2759_2048 :
    (∑ d∈Finset.range 256,localSlice 9597 2759 (2048+d)) = 111415094972480 := by decide +kernel

private theorem lchunk_9597_2759_2304 :
    (∑ d∈Finset.range 256,localSlice 9597 2759 (2304+d)) = 100628939427904 := by decide +kernel

private theorem lchunk_9597_2759_2560 :
    (∑ d∈Finset.range 200,localSlice 9597 2759 (2560+d)) = 71285416587498 := by decide +kernel

private theorem lprefix_9597_2759_256 :
    (∑ d∈Finset.range 256,localSlice 9597 2759 d) = 217471892754496 := by
  simpa only [Nat.zero_add] using lchunk_9597_2759_0

private theorem lprefix_9597_2759_512 :
    (∑ d∈Finset.range 512,localSlice 9597 2759 d) = 419724753952896 := by
  exact sum_add (localSlice 9597 2759) 256 256 _ _ lprefix_9597_2759_256 lchunk_9597_2759_256

private theorem lprefix_9597_2759_768 :
    (∑ d∈Finset.range 768,localSlice 9597 2759 d) = 607327725482176 := by
  exact sum_add (localSlice 9597 2759) 512 256 _ _ lprefix_9597_2759_512 lchunk_9597_2759_512

private theorem lprefix_9597_2759_1024 :
    (∑ d∈Finset.range 1024,localSlice 9597 2759 d) = 780845654262016 := by
  exact sum_add (localSlice 9597 2759) 768 256 _ _ lprefix_9597_2759_768 lchunk_9597_2759_768

private theorem lprefix_9597_2759_1280 :
    (∑ d∈Finset.range 1280,localSlice 9597 2759 d) = 940839092244800 := by
  exact sum_add (localSlice 9597 2759) 1024 256 _ _ lprefix_9597_2759_1024 lchunk_9597_2759_1024

private theorem lprefix_9597_2759_1536 :
    (∑ d∈Finset.range 1536,localSlice 9597 2759 d) = 1087864296415616 := by
  exact sum_add (localSlice 9597 2759) 1280 256 _ _ lprefix_9597_2759_1280 lchunk_9597_2759_1280

private theorem lprefix_9597_2759_1792 :
    (∑ d∈Finset.range 1792,localSlice 9597 2759 d) = 1222473228792256 := by
  exact sum_add (localSlice 9597 2759) 1536 256 _ _ lprefix_9597_2759_1536 lchunk_9597_2759_1536

private theorem lprefix_9597_2759_2048 :
    (∑ d∈Finset.range 2048,localSlice 9597 2759 d) = 1345213556425216 := by
  exact sum_add (localSlice 9597 2759) 1792 256 _ _ lprefix_9597_2759_1792 lchunk_9597_2759_1792

private theorem lprefix_9597_2759_2304 :
    (∑ d∈Finset.range 2304,localSlice 9597 2759 d) = 1456628651397696 := by
  exact sum_add (localSlice 9597 2759) 2048 256 _ _ lprefix_9597_2759_2048 lchunk_9597_2759_2048

private theorem lprefix_9597_2759_2560 :
    (∑ d∈Finset.range 2560,localSlice 9597 2759 d) = 1557257590825600 := by
  exact sum_add (localSlice 9597 2759) 2304 256 _ _ lprefix_9597_2759_2304 lchunk_9597_2759_2304

private theorem lprefix_9597_2759_2760 :
    (∑ d∈Finset.range 2760,localSlice 9597 2759 d) = 1628543007413098 := by
  exact sum_add (localSlice 9597 2759) 2560 200 _ _ lprefix_9597_2759_2560 lchunk_9597_2759_2560

theorem local_9597_2759 : rankKerD 9597 2759=221143558937 ∧ localMoment 9597 2759=1628543007413098 :=
  ⟨rank_9597_2759, lprefix_9597_2759_2760⟩

private theorem rank_9598_2759 : rankKerD 9598 2759 = 221192722879 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private theorem lchunk_9598_2759_0 :
    (∑ d∈Finset.range 256,localSlice 9598 2759 (0+d)) = 217532158374592 := by decide +kernel

private theorem lchunk_9598_2759_256 :
    (∑ d∈Finset.range 256,localSlice 9598 2759 (256+d)) = 202310299595456 := by decide +kernel

private theorem lchunk_9598_2759_512 :
    (∑ d∈Finset.range 256,localSlice 9598 2759 (512+d)) = 187657633034944 := by decide +kernel

private theorem lchunk_9598_2759_768 :
    (∑ d∈Finset.range 256,localSlice 9598 2759 (768+d)) = 173569863725760 := by decide +kernel

private theorem lchunk_9598_2759_1024 :
    (∑ d∈Finset.range 256,localSlice 9598 2759 (1024+d)) = 160042696700608 := by decide +kernel

private theorem lchunk_9598_2759_1280 :
    (∑ d∈Finset.range 256,localSlice 9598 2759 (1280+d)) = 147071836992192 := by decide +kernel

private theorem lchunk_9598_2759_1536 :
    (∑ d∈Finset.range 256,localSlice 9598 2759 (1536+d)) = 134652989633216 := by decide +kernel

private theorem lchunk_9598_2759_1792 :
    (∑ d∈Finset.range 256,localSlice 9598 2759 (1792+d)) = 122781859656384 := by decide +kernel

private theorem lchunk_9598_2759_2048 :
    (∑ d∈Finset.range 256,localSlice 9598 2759 (2048+d)) = 111454152094400 := by decide +kernel

private theorem lchunk_9598_2759_2304 :
    (∑ d∈Finset.range 256,localSlice 9598 2759 (2304+d)) = 100665571979968 := by decide +kernel

private theorem lchunk_9598_2759_2560 :
    (∑ d∈Finset.range 200,localSlice 9598 2759 (2560+d)) = 71312315594112 := by decide +kernel

private theorem lprefix_9598_2759_256 :
    (∑ d∈Finset.range 256,localSlice 9598 2759 d) = 217532158374592 := by
  simpa only [Nat.zero_add] using lchunk_9598_2759_0

private theorem lprefix_9598_2759_512 :
    (∑ d∈Finset.range 512,localSlice 9598 2759 d) = 419842457970048 := by
  exact sum_add (localSlice 9598 2759) 256 256 _ _ lprefix_9598_2759_256 lchunk_9598_2759_256

private theorem lprefix_9598_2759_768 :
    (∑ d∈Finset.range 768,localSlice 9598 2759 d) = 607500091004992 := by
  exact sum_add (localSlice 9598 2759) 512 256 _ _ lprefix_9598_2759_512 lchunk_9598_2759_512

private theorem lprefix_9598_2759_1024 :
    (∑ d∈Finset.range 1024,localSlice 9598 2759 d) = 781069954730752 := by
  exact sum_add (localSlice 9598 2759) 768 256 _ _ lprefix_9598_2759_768 lchunk_9598_2759_768

private theorem lprefix_9598_2759_1280 :
    (∑ d∈Finset.range 1280,localSlice 9598 2759 d) = 941112651431360 := by
  exact sum_add (localSlice 9598 2759) 1024 256 _ _ lprefix_9598_2759_1024 lchunk_9598_2759_1024

private theorem lprefix_9598_2759_1536 :
    (∑ d∈Finset.range 1536,localSlice 9598 2759 d) = 1088184488423552 := by
  exact sum_add (localSlice 9598 2759) 1280 256 _ _ lprefix_9598_2759_1280 lchunk_9598_2759_1280

private theorem lprefix_9598_2759_1792 :
    (∑ d∈Finset.range 1792,localSlice 9598 2759 d) = 1222837478056768 := by
  exact sum_add (localSlice 9598 2759) 1536 256 _ _ lprefix_9598_2759_1536 lchunk_9598_2759_1536

private theorem lprefix_9598_2759_2048 :
    (∑ d∈Finset.range 2048,localSlice 9598 2759 d) = 1345619337713152 := by
  exact sum_add (localSlice 9598 2759) 1792 256 _ _ lprefix_9598_2759_1792 lchunk_9598_2759_1792

private theorem lprefix_9598_2759_2304 :
    (∑ d∈Finset.range 2304,localSlice 9598 2759 d) = 1457073489807552 := by
  exact sum_add (localSlice 9598 2759) 2048 256 _ _ lprefix_9598_2759_2048 lchunk_9598_2759_2048

private theorem lprefix_9598_2759_2560 :
    (∑ d∈Finset.range 2560,localSlice 9598 2759 d) = 1557739061787520 := by
  exact sum_add (localSlice 9598 2759) 2304 256 _ _ lprefix_9598_2759_2304 lchunk_9598_2759_2304

private theorem lprefix_9598_2759_2760 :
    (∑ d∈Finset.range 2760,localSlice 9598 2759 d) = 1629051377381632 := by
  exact sum_add (localSlice 9598 2759) 2560 200 _ _ lprefix_9598_2759_2560 lchunk_9598_2759_2560

theorem local_9598_2759 : rankKerD 9598 2759=221192722879 ∧ localMoment 9598 2759=1629051377381632 :=
  ⟨rank_9598_2759, lprefix_9598_2759_2760⟩

private theorem rank_9600_2760 : rankKerD 9600 2760 = 221360548340 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private theorem lchunk_9600_2760_0 :
    (∑ d∈Finset.range 256,localSlice 9600 2760 (0+d)) = 217682385242560 := by decide +kernel

private theorem lchunk_9600_2760_256 :
    (∑ d∈Finset.range 256,localSlice 9600 2760 (256+d)) = 202453465614784 := by decide +kernel

private theorem lchunk_9600_2760_512 :
    (∑ d∈Finset.range 256,localSlice 9600 2760 (512+d)) = 187793872423360 := by decide +kernel

private theorem lchunk_9600_2760_768 :
    (∑ d∈Finset.range 256,localSlice 9600 2760 (768+d)) = 173699310700992 := by decide +kernel

private theorem lchunk_9600_2760_1024 :
    (∑ d∈Finset.range 256,localSlice 9600 2760 (1024+d)) = 160165485480384 := by decide +kernel

private theorem lchunk_9600_2760_1280 :
    (∑ d∈Finset.range 256,localSlice 9600 2760 (1280+d)) = 147188101794240 := by decide +kernel

private theorem lchunk_9600_2760_1536 :
    (∑ d∈Finset.range 256,localSlice 9600 2760 (1536+d)) = 134762864675264 := by decide +kernel

private theorem lchunk_9600_2760_1792 :
    (∑ d∈Finset.range 256,localSlice 9600 2760 (1792+d)) = 122885479156160 := by decide +kernel

private theorem lchunk_9600_2760_2048 :
    (∑ d∈Finset.range 256,localSlice 9600 2760 (2048+d)) = 111551650269632 := by decide +kernel

private theorem lchunk_9600_2760_2304 :
    (∑ d∈Finset.range 256,localSlice 9600 2760 (2304+d)) = 100757083048384 := by decide +kernel

private theorem lchunk_9600_2760_2560 :
    (∑ d∈Finset.range 201,localSlice 9600 2760 (2560+d)) = 71722087529870 := by decide +kernel

private theorem lprefix_9600_2760_256 :
    (∑ d∈Finset.range 256,localSlice 9600 2760 d) = 217682385242560 := by
  simpa only [Nat.zero_add] using lchunk_9600_2760_0

private theorem lprefix_9600_2760_512 :
    (∑ d∈Finset.range 512,localSlice 9600 2760 d) = 420135850857344 := by
  exact sum_add (localSlice 9600 2760) 256 256 _ _ lprefix_9600_2760_256 lchunk_9600_2760_256

private theorem lprefix_9600_2760_768 :
    (∑ d∈Finset.range 768,localSlice 9600 2760 d) = 607929723280704 := by
  exact sum_add (localSlice 9600 2760) 512 256 _ _ lprefix_9600_2760_512 lchunk_9600_2760_512

private theorem lprefix_9600_2760_1024 :
    (∑ d∈Finset.range 1024,localSlice 9600 2760 d) = 781629033981696 := by
  exact sum_add (localSlice 9600 2760) 768 256 _ _ lprefix_9600_2760_768 lchunk_9600_2760_768

private theorem lprefix_9600_2760_1280 :
    (∑ d∈Finset.range 1280,localSlice 9600 2760 d) = 941794519462080 := by
  exact sum_add (localSlice 9600 2760) 1024 256 _ _ lprefix_9600_2760_1024 lchunk_9600_2760_1024

private theorem lprefix_9600_2760_1536 :
    (∑ d∈Finset.range 1536,localSlice 9600 2760 d) = 1088982621256320 := by
  exact sum_add (localSlice 9600 2760) 1280 256 _ _ lprefix_9600_2760_1280 lchunk_9600_2760_1280

private theorem lprefix_9600_2760_1792 :
    (∑ d∈Finset.range 1792,localSlice 9600 2760 d) = 1223745485931584 := by
  exact sum_add (localSlice 9600 2760) 1536 256 _ _ lprefix_9600_2760_1536 lchunk_9600_2760_1536

private theorem lprefix_9600_2760_2048 :
    (∑ d∈Finset.range 2048,localSlice 9600 2760 d) = 1346630965087744 := by
  exact sum_add (localSlice 9600 2760) 1792 256 _ _ lprefix_9600_2760_1792 lchunk_9600_2760_1792

private theorem lprefix_9600_2760_2304 :
    (∑ d∈Finset.range 2304,localSlice 9600 2760 d) = 1458182615357376 := by
  exact sum_add (localSlice 9600 2760) 2048 256 _ _ lprefix_9600_2760_2048 lchunk_9600_2760_2048

private theorem lprefix_9600_2760_2560 :
    (∑ d∈Finset.range 2560,localSlice 9600 2760 d) = 1558939698405760 := by
  exact sum_add (localSlice 9600 2760) 2304 256 _ _ lprefix_9600_2760_2304 lchunk_9600_2760_2304

private theorem lprefix_9600_2760_2761 :
    (∑ d∈Finset.range 2761,localSlice 9600 2760 d) = 1630661785935630 := by
  exact sum_add (localSlice 9600 2760) 2560 201 _ _ lprefix_9600_2760_2560 lchunk_9600_2760_2560

theorem local_9600_2760 : rankKerD 9600 2760=221360548340 ∧ localMoment 9600 2760=1630661785935630 :=
  ⟨rank_9600_2760, lprefix_9600_2760_2761⟩

end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
