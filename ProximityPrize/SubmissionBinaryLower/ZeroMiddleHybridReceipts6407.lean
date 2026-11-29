import ProximityPrize.SubmissionBinaryLower.GradedShearAffineMoments6407
import ProximityPrize.SubmissionBinaryLower.LocalMoments
import ProximityPrize.SubmissionBinaryLower.B6401IntSmallCerts
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid

open B6407GradedShear B6402LocalMoments B6401ContactKerD
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 6000

private theorem moment_add (w s J a b : ℕ) :
    affineMoments w s J (a+b)=affineMoments w s J a+
      ∑ d∈Finset.range b,affineMomentAt w s J (a+d) := by
  unfold affineMoments
  rw [Finset.sum_range_add]

private theorem chunk_521_0 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (0+d)) = ![32896,5592320,0,5863964147840,1122949134311360,0,0,0] := by decide +kernel

private theorem chunk_521_256 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (256+d)) = ![98432,39146752,0,41048285905024,16867898760961984,0,0,0] := by decide +kernel

private theorem chunk_521_512 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (512+d)) = ![133464,85355292,0,89501390585172,58003394163925590,0,0,0] := by decide +kernel

private theorem chunk_521_768 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (768+d)) = ![133504,119552896,0,125360143178752,113024583002793472,0,0,0] := by decide +kernel

private theorem chunk_521_1024 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (1024+d)) = ![133504,153729920,0,161197316119552,186383301477737984,0,0,0] := by decide +kernel

private theorem chunk_521_1280 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (1280+d)) = ![133504,187906944,0,197034489060352,278090652498372096,0,0,0] := by decide +kernel

private theorem chunk_521_1536 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (1536+d)) = ![133504,222083968,0,232871662001152,388146636064695808,0,0,0] := by decide +kernel

private theorem chunk_521_1792 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (1792+d)) = ![133504,256260992,0,268708834941952,516551252176709120,0,0,0] := by decide +kernel

private theorem chunk_521_2048 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (2048+d)) = ![133504,290438016,0,304546007882752,663304500834412032,0,0,0] := by decide +kernel

private theorem chunk_521_2304 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (2304+d)) = ![133504,324615040,0,340383180823552,828406382037804544,0,0,0] := by decide +kernel

private theorem chunk_521_2560 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (2560+d)) = ![133504,358792064,0,376220353764352,1011856895786886656,0,0,0] := by decide +kernel

private theorem chunk_521_2816 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (2816+d)) = ![133504,392969088,0,412057526705152,1213656042081658368,0,0,0] := by decide +kernel

private theorem chunk_521_3072 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (3072+d)) = ![133504,427146112,0,447894699645952,1433803820922119680,0,0,0] := by decide +kernel

private theorem chunk_521_3328 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (3328+d)) = ![133504,461323136,0,483731872586752,1672300232308270592,0,0,0] := by decide +kernel

private theorem chunk_521_3584 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (3584+d)) = ![133504,495500160,0,519569045527552,1929145276240111104,0,0,0] := by decide +kernel

private theorem chunk_521_3840 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (3840+d)) = ![133504,529677184,0,555406218468352,2204338952717641216,0,0,0] := by decide +kernel

private theorem chunk_521_4096 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (4096+d)) = ![133504,563854208,0,591243391409152,2497881261740860928,0,0,0] := by decide +kernel

private theorem chunk_521_4352 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (4352+d)) = ![133504,598031232,0,627080564349952,2809772203309770240,0,0,0] := by decide +kernel

private theorem chunk_521_4608 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (4608+d)) = ![133504,632208256,0,662917737290752,3140011777424369152,0,0,0] := by decide +kernel

private theorem chunk_521_4864 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (4864+d)) = ![133504,666385280,0,698754910231552,3488599984084657664,0,0,0] := by decide +kernel

private theorem chunk_521_5120 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (5120+d)) = ![133504,700562304,0,734592083172352,3855536823290635776,0,0,0] := by decide +kernel

private theorem chunk_521_5376 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (5376+d)) = ![133504,734739328,0,770429256113152,4240822295042303488,0,0,0] := by decide +kernel

private theorem chunk_521_5632 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (5632+d)) = ![103369,593962587,10783369,622814287370057,3579288615657424650,65539868411770481,62503752283,1663984385] := by decide +kernel

private theorem chunk_521_5888 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (5888+d)) = ![37888,226517248,12753152,237520307084672,1420202104971301312,80112532399581888,76401342720,4448059136] := by decide +kernel

private theorem chunk_521_6144 :
    (∑ d∈Finset.range 20,affineMomentAt 1048575 521 5642 (6144+d)) = ![200,1230040,101640,1289789090130,7932465551342665,655475504829205,625110800,51657920] := by decide +kernel

private theorem prefix_521_256 : affineMoments 1048575 521 5642 256 = ![32896,5592320,0,5863964147840,1122949134311360,0,0,0] := by

  simpa only [zero_add,affineMoments] using chunk_521_0

private theorem prefix_521_512 : affineMoments 1048575 521 5642 512 = ![131328,44739072,0,46912250052864,17990847895273344,0,0,0] := by

  calc
    _ = affineMoments 1048575 521 5642 256 + ∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (256+d) :=
      moment_add _ _ _ 256 256
    _ = _ := by rw [prefix_521_256,chunk_521_256]; decide +kernel

private theorem prefix_521_768 : affineMoments 1048575 521 5642 768 = ![264792,130094364,0,136413640638036,75994242059198934,0,0,0] := by

  calc
    _ = affineMoments 1048575 521 5642 512 + ∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (512+d) :=
      moment_add _ _ _ 512 256
    _ = _ := by rw [prefix_521_512,chunk_521_512]; decide +kernel

private theorem prefix_521_1024 : affineMoments 1048575 521 5642 1024 = ![398296,249647260,0,261773783816788,189018825061992406,0,0,0] := by

  calc
    _ = affineMoments 1048575 521 5642 768 + ∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (768+d) :=
      moment_add _ _ _ 768 256
    _ = _ := by rw [prefix_521_768,chunk_521_768]; decide +kernel

private theorem prefix_521_1280 : affineMoments 1048575 521 5642 1280 = ![531800,403377180,0,422971099936340,375402126539730390,0,0,0] := by

  calc
    _ = affineMoments 1048575 521 5642 1024 + ∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (1024+d) :=
      moment_add _ _ _ 1024 256
    _ = _ := by rw [prefix_521_1024,chunk_521_1024]; decide +kernel

private theorem prefix_521_1536 : affineMoments 1048575 521 5642 1536 = ![665304,591284124,0,620005588996692,653492779038102486,0,0,0] := by

  calc
    _ = affineMoments 1048575 521 5642 1280 + ∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (1280+d) :=
      moment_add _ _ _ 1280 256
    _ = _ := by rw [prefix_521_1280,chunk_521_1280]; decide +kernel

private theorem prefix_521_1792 : affineMoments 1048575 521 5642 1792 = ![798808,813368092,0,852877250997844,1041639415102798294,0,0,0] := by

  calc
    _ = affineMoments 1048575 521 5642 1536 + ∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (1536+d) :=
      moment_add _ _ _ 1536 256
    _ = _ := by rw [prefix_521_1536,chunk_521_1536]; decide +kernel

private theorem prefix_521_2048 : affineMoments 1048575 521 5642 2048 = ![932312,1069629084,0,1121586085939796,1558190667279507414,0,0,0] := by

  calc
    _ = affineMoments 1048575 521 5642 1792 + ∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (1792+d) :=
      moment_add _ _ _ 1792 256
    _ = _ := by rw [prefix_521_1792,chunk_521_1792]; decide +kernel

private theorem prefix_521_2304 : affineMoments 1048575 521 5642 2304 = ![1065816,1360067100,0,1426132093822548,2221495168113919446,0,0,0] := by

  calc
    _ = affineMoments 1048575 521 5642 2048 + ∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (2048+d) :=
      moment_add _ _ _ 2048 256
    _ = _ := by rw [prefix_521_2048,chunk_521_2048]; decide +kernel

private theorem prefix_521_2560 : affineMoments 1048575 521 5642 2560 = ![1199320,1684682140,0,1766515274646100,3049901550151723990,0,0,0] := by

  calc
    _ = affineMoments 1048575 521 5642 2304 + ∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (2304+d) :=
      moment_add _ _ _ 2304 256
    _ = _ := by rw [prefix_521_2304,chunk_521_2304]; decide +kernel

private theorem prefix_521_2816 : affineMoments 1048575 521 5642 2816 = ![1332824,2043474204,0,2142735628410452,4061758445938610646,0,0,0] := by

  calc
    _ = affineMoments 1048575 521 5642 2560 + ∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (2560+d) :=
      moment_add _ _ _ 2560 256
    _ = _ := by rw [prefix_521_2560,chunk_521_2560]; decide +kernel

private theorem prefix_521_3072 : affineMoments 1048575 521 5642 3072 = ![1466328,2436443292,0,2554793155115604,5275414488020269014,0,0,0] := by

  calc
    _ = affineMoments 1048575 521 5642 2816 + ∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (2816+d) :=
      moment_add _ _ _ 2816 256
    _ = _ := by rw [prefix_521_2816,chunk_521_2816]; decide +kernel

private theorem prefix_521_3328 : affineMoments 1048575 521 5642 3328 = ![1599832,2863589404,0,3002687854761556,6709218308942388694,0,0,0] := by

  calc
    _ = affineMoments 1048575 521 5642 3072 + ∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (3072+d) :=
      moment_add _ _ _ 3072 256
    _ = _ := by rw [prefix_521_3072,chunk_521_3072]; decide +kernel

private theorem prefix_521_3584 : affineMoments 1048575 521 5642 3584 = ![1733336,3324912540,0,3486419727348308,8381518541250659286,0,0,0] := by

  calc
    _ = affineMoments 1048575 521 5642 3328 + ∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (3328+d) :=
      moment_add _ _ _ 3328 256
    _ = _ := by rw [prefix_521_3328,chunk_521_3328]; decide +kernel

private theorem prefix_521_3840 : affineMoments 1048575 521 5642 3840 = ![1866840,3820412700,0,4005988772875860,10310663817490770390,0,0,0] := by

  calc
    _ = affineMoments 1048575 521 5642 3584 + ∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (3584+d) :=
      moment_add _ _ _ 3584 256
    _ = _ := by rw [prefix_521_3584,chunk_521_3584]; decide +kernel

private theorem prefix_521_4096 : affineMoments 1048575 521 5642 4096 = ![2000344,4350089884,0,4561394991344212,12515002770208411606,0,0,0] := by

  calc
    _ = affineMoments 1048575 521 5642 3840 + ∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (3840+d) :=
      moment_add _ _ _ 3840 256
    _ = _ := by rw [prefix_521_3840,chunk_521_3840]; decide +kernel

private theorem prefix_521_4352 : affineMoments 1048575 521 5642 4352 = ![2133848,4913944092,0,5152638382753364,15012884031949272534,0,0,0] := by

  calc
    _ = affineMoments 1048575 521 5642 4096 + ∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (4096+d) :=
      moment_add _ _ _ 4096 256
    _ = _ := by rw [prefix_521_4096,chunk_521_4096]; decide +kernel

private theorem prefix_521_4608 : affineMoments 1048575 521 5642 4608 = ![2267352,5511975324,0,5779718947103316,17822656235259042774,0,0,0] := by

  calc
    _ = affineMoments 1048575 521 5642 4352 + ∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (4352+d) :=
      moment_add _ _ _ 4352 256
    _ = _ := by rw [prefix_521_4352,chunk_521_4352]; decide +kernel

private theorem prefix_521_4864 : affineMoments 1048575 521 5642 4864 = ![2400856,6144183580,0,6442636684394068,20962668012683411926,0,0,0] := by

  calc
    _ = affineMoments 1048575 521 5642 4608 + ∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (4608+d) :=
      moment_add _ _ _ 4608 256
    _ = _ := by rw [prefix_521_4608,chunk_521_4608]; decide +kernel

private theorem prefix_521_5120 : affineMoments 1048575 521 5642 5120 = ![2534360,6810568860,0,7141391594625620,24451267996768069590,0,0,0] := by

  calc
    _ = affineMoments 1048575 521 5642 4864 + ∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (4864+d) :=
      moment_add _ _ _ 4864 256
    _ = _ := by rw [prefix_521_4864,chunk_521_4864]; decide +kernel

private theorem prefix_521_5376 : affineMoments 1048575 521 5642 5376 = ![2667864,7511131164,0,7875983677797972,28306804820058705366,0,0,0] := by

  calc
    _ = affineMoments 1048575 521 5642 5120 + ∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (5120+d) :=
      moment_add _ _ _ 5120 256
    _ = _ := by rw [prefix_521_5120,chunk_521_5120]; decide +kernel

private theorem prefix_521_5632 : affineMoments 1048575 521 5642 5632 = ![2801368,8245870492,0,8646412933911124,32547627115101008854,0,0,0] := by

  calc
    _ = affineMoments 1048575 521 5642 5376 + ∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (5376+d) :=
      moment_add _ _ _ 5376 256
    _ = _ := by rw [prefix_521_5376,chunk_521_5376]; decide +kernel

private theorem prefix_521_5888 : affineMoments 1048575 521 5642 5888 = ![2904737,8839833079,10783369,9269227221281181,36126915730758433504,65539868411770481,62503752283,1663984385] := by

  calc
    _ = affineMoments 1048575 521 5642 5632 + ∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (5632+d) :=
      moment_add _ _ _ 5632 256
    _ = _ := by rw [prefix_521_5632,chunk_521_5632]; decide +kernel

private theorem prefix_521_6144 : affineMoments 1048575 521 5642 6144 = ![2942625,9066350327,23536521,9506747528365853,37547117835729734816,145652400811352369,138905095003,6112043521] := by

  calc
    _ = affineMoments 1048575 521 5642 5888 + ∑ d∈Finset.range 256,affineMomentAt 1048575 521 5642 (5888+d) :=
      moment_add _ _ _ 5888 256
    _ = _ := by rw [prefix_521_5888,chunk_521_5888]; decide +kernel

theorem source_13 : affineMoments 1048575 521 5642 6164 = ![2942825,9067580367,23638161,9508037317455983,37555050301281077481,146307876316181574,139530205803,6163701441] := by

  calc
    _ = affineMoments 1048575 521 5642 6144 + ∑ d∈Finset.range 20,affineMomentAt 1048575 521 5642 (6144+d) :=
      moment_add _ _ _ 6144 20
    _ = _ := by rw [prefix_521_6144,chunk_521_6144]; decide +kernel

private theorem chunk_520_0 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (0+d)) = ![32896,5592320,0,5863964147840,1122949134311360,0,0,0] := by decide +kernel

private theorem chunk_520_256 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (256+d)) = ![98432,39146752,0,41048285905024,16867898760961984,0,0,0] := by decide +kernel

private theorem chunk_520_512 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (512+d)) = ![133216,85195580,0,89333920703856,57894210821533086,0,0,0] := by decide +kernel

private theorem chunk_520_768 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (768+d)) = ![133248,119323520,0,125119625372800,112807613124033280,0,0,0] := by decide +kernel

private theorem chunk_520_1024 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (1024+d)) = ![133248,153435008,0,160888078902400,186025594278951680,0,0,0] := by decide +kernel

private theorem chunk_520_1280 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (1280+d)) = ![133248,187546496,0,196656532432000,277557023641025280,0,0,0] := by decide +kernel

private theorem chunk_520_1536 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (1536+d)) = ![133248,221657984,0,232424985961600,387401901210254080,0,0,0] := by decide +kernel

private theorem chunk_520_1792 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (1792+d)) = ![133248,255769472,0,268193439491200,515560226986638080,0,0,0] := by decide +kernel

private theorem chunk_520_2048 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (2048+d)) = ![133248,289880960,0,303961893020800,662032000970177280,0,0,0] := by decide +kernel

private theorem chunk_520_2304 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (2304+d)) = ![133248,323992448,0,339730346550400,826817223160871680,0,0,0] := by decide +kernel

private theorem chunk_520_2560 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (2560+d)) = ![133248,358103936,0,375498800080000,1009915893558721280,0,0,0] := by decide +kernel

private theorem chunk_520_2816 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (2816+d)) = ![133248,392215424,0,411267253609600,1211328012163726080,0,0,0] := by decide +kernel

private theorem chunk_520_3072 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (3072+d)) = ![133248,426326912,0,447035707139200,1431053578975886080,0,0,0] := by decide +kernel

private theorem chunk_520_3328 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (3328+d)) = ![133248,460438400,0,482804160668800,1669092593995201280,0,0,0] := by decide +kernel

private theorem chunk_520_3584 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (3584+d)) = ![133248,494549888,0,518572614198400,1925445057221671680,0,0,0] := by decide +kernel

private theorem chunk_520_3840 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (3840+d)) = ![133248,528661376,0,554341067728000,2200110968655297280,0,0,0] := by decide +kernel

private theorem chunk_520_4096 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (4096+d)) = ![133248,562772864,0,590109521257600,2493090328296078080,0,0,0] := by decide +kernel

private theorem chunk_520_4352 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (4352+d)) = ![133248,596884352,0,625877974787200,2804383136144014080,0,0,0] := by decide +kernel

private theorem chunk_520_4608 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (4608+d)) = ![133248,630995840,0,661646428316800,3133989392199105280,0,0,0] := by decide +kernel

private theorem chunk_520_4864 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (4864+d)) = ![133248,665107328,0,697414881846400,3481909096461351680,0,0,0] := by decide +kernel

private theorem chunk_520_5120 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (5120+d)) = ![133248,699218816,0,733183335376000,3848142248930753280,0,0,0] := by decide +kernel

private theorem chunk_520_5376 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (5376+d)) = ![133248,733330304,0,768951788905600,4232688849607310080,0,0,0] := by decide +kernel

private theorem chunk_520_5632 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (5632+d)) = ![102123,586781917,11023375,615284816580075,3535889676097705955,66978459056586125,63875700625,1725912375] := by decide +kernel

private theorem chunk_520_5888 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (5888+d)) = ![36608,218817280,12421376,229446313656320,1371624860164056000,78006543769723840,74392913408,4361195520] := by decide +kernel

private theorem chunk_520_6144 :
    (∑ d∈Finset.range 15,affineMomentAt 1048575 520 5638 (6144+d)) = ![113,694783,57689,728532026025,4479396783839875,371933221110925,354703527,29452945] := by decide +kernel

private theorem prefix_520_256 : affineMoments 1048575 520 5638 256 = ![32896,5592320,0,5863964147840,1122949134311360,0,0,0] := by

  simpa only [zero_add,affineMoments] using chunk_520_0

private theorem prefix_520_512 : affineMoments 1048575 520 5638 512 = ![131328,44739072,0,46912250052864,17990847895273344,0,0,0] := by

  calc
    _ = affineMoments 1048575 520 5638 256 + ∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (256+d) :=
      moment_add _ _ _ 256 256
    _ = _ := by rw [prefix_520_256,chunk_520_256]; decide +kernel

private theorem prefix_520_768 : affineMoments 1048575 520 5638 768 = ![264544,129934652,0,136246170756720,75885058716806430,0,0,0] := by

  calc
    _ = affineMoments 1048575 520 5638 512 + ∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (512+d) :=
      moment_add _ _ _ 512 256
    _ = _ := by rw [prefix_520_512,chunk_520_512]; decide +kernel

private theorem prefix_520_1024 : affineMoments 1048575 520 5638 1024 = ![397792,249258172,0,261365796129520,188692671840839710,0,0,0] := by

  calc
    _ = affineMoments 1048575 520 5638 768 + ∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (768+d) :=
      moment_add _ _ _ 768 256
    _ = _ := by rw [prefix_520_768,chunk_520_768]; decide +kernel

private theorem prefix_520_1280 : affineMoments 1048575 520 5638 1280 = ![531040,402693180,0,422253875031920,374718266119791390,0,0,0] := by

  calc
    _ = affineMoments 1048575 520 5638 1024 + ∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (1024+d) :=
      moment_add _ _ _ 1024 256
    _ = _ := by rw [prefix_520_1024,chunk_520_1024]; decide +kernel

private theorem prefix_520_1536 : affineMoments 1048575 520 5638 1536 = ![664288,590239676,0,618910407463920,652275289760816670,0,0,0] := by

  calc
    _ = affineMoments 1048575 520 5638 1280 + ∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (1280+d) :=
      moment_add _ _ _ 1280 256
    _ = _ := by rw [prefix_520_1280,chunk_520_1280]; decide +kernel

private theorem prefix_520_1792 : affineMoments 1048575 520 5638 1792 = ![797536,811897660,0,851335393425520,1039677190971070750,0,0,0] := by

  calc
    _ = affineMoments 1048575 520 5638 1536 + ∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (1536+d) :=
      moment_add _ _ _ 1536 256
    _ = _ := by rw [prefix_520_1536,chunk_520_1536]; decide +kernel

private theorem prefix_520_2048 : affineMoments 1048575 520 5638 2048 = ![930784,1067667132,0,1119528832916720,1555237417957708830,0,0,0] := by

  calc
    _ = affineMoments 1048575 520 5638 1792 + ∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (1792+d) :=
      moment_add _ _ _ 1792 256
    _ = _ := by rw [prefix_520_1792,chunk_520_1792]; decide +kernel

private theorem prefix_520_2304 : affineMoments 1048575 520 5638 2304 = ![1064032,1357548092,0,1423490725937520,2217269418927886110,0,0,0] := by

  calc
    _ = affineMoments 1048575 520 5638 2048 + ∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (2048+d) :=
      moment_add _ _ _ 2048 256
    _ = _ := by rw [prefix_520_2048,chunk_520_2048]; decide +kernel

private theorem prefix_520_2560 : affineMoments 1048575 520 5638 2560 = ![1197280,1681540540,0,1763221072487920,3044086642088757790,0,0,0] := by

  calc
    _ = affineMoments 1048575 520 5638 2304 + ∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (2304+d) :=
      moment_add _ _ _ 2304 256
    _ = _ := by rw [prefix_520_2304,chunk_520_2304]; decide +kernel

private theorem prefix_520_2816 : affineMoments 1048575 520 5638 2816 = ![1330528,2039644476,0,2138719872567920,4054002535647479070,0,0,0] := by

  calc
    _ = affineMoments 1048575 520 5638 2560 + ∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (2560+d) :=
      moment_add _ _ _ 2560 256
    _ = _ := by rw [prefix_520_2560,chunk_520_2560]; decide +kernel

private theorem prefix_520_3072 : affineMoments 1048575 520 5638 3072 = ![1463776,2431859900,0,2549987126177520,5265330547811205150,0,0,0] := by

  calc
    _ = affineMoments 1048575 520 5638 2816 + ∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (2816+d) :=
      moment_add _ _ _ 2816 256
    _ = _ := by rw [prefix_520_2816,chunk_520_2816]; decide +kernel

private theorem prefix_520_3328 : affineMoments 1048575 520 5638 3328 = ![1597024,2858186812,0,2997022833316720,6696384126787091230,0,0,0] := by

  calc
    _ = affineMoments 1048575 520 5638 3072 + ∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (3072+d) :=
      moment_add _ _ _ 3072 256
    _ = _ := by rw [prefix_520_3072,chunk_520_3072]; decide +kernel

private theorem prefix_520_3584 : affineMoments 1048575 520 5638 3584 = ![1730272,3318625212,0,3479826993985520,8365476720782292510,0,0,0] := by

  calc
    _ = affineMoments 1048575 520 5638 3328 + ∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (3328+d) :=
      moment_add _ _ _ 3328 256
    _ = _ := by rw [prefix_520_3328,chunk_520_3328]; decide +kernel

private theorem prefix_520_3840 : affineMoments 1048575 520 5638 3840 = ![1863520,3813175100,0,3998399608183920,10290921778003964190,0,0,0] := by

  calc
    _ = affineMoments 1048575 520 5638 3584 + ∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (3584+d) :=
      moment_add _ _ _ 3584 256
    _ = _ := by rw [prefix_520_3584,chunk_520_3584]; decide +kernel

private theorem prefix_520_4096 : affineMoments 1048575 520 5638 4096 = ![1996768,4341836476,0,4552740675911920,12491032746659261470,0,0,0] := by

  calc
    _ = affineMoments 1048575 520 5638 3840 + ∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (3840+d) :=
      moment_add _ _ _ 3840 256
    _ = _ := by rw [prefix_520_3840,chunk_520_3840]; decide +kernel

private theorem prefix_520_4352 : affineMoments 1048575 520 5638 4352 = ![2130016,4904609340,0,5142850197169520,14984123074955339550,0,0,0] := by

  calc
    _ = affineMoments 1048575 520 5638 4096 + ∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (4096+d) :=
      moment_add _ _ _ 4096 256
    _ = _ := by rw [prefix_520_4096,chunk_520_4096]; decide +kernel

private theorem prefix_520_4608 : affineMoments 1048575 520 5638 4608 = ![2263264,5501493692,0,5768728171956720,17788506211099353630,0,0,0] := by

  calc
    _ = affineMoments 1048575 520 5638 4352 + ∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (4352+d) :=
      moment_add _ _ _ 4352 256
    _ = _ := by rw [prefix_520_4352,chunk_520_4352]; decide +kernel

private theorem prefix_520_4864 : affineMoments 1048575 520 5638 4864 = ![2396512,6132489532,0,6430374600273520,20922495603298458910,0,0,0] := by

  calc
    _ = affineMoments 1048575 520 5638 4608 + ∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (4608+d) :=
      moment_add _ _ _ 4608 256
    _ = _ := by rw [prefix_520_4608,chunk_520_4608]; decide +kernel

private theorem prefix_520_5120 : affineMoments 1048575 520 5638 5120 = ![2529760,6797596860,0,7127789482119920,24404404699759810590,0,0,0] := by

  calc
    _ = affineMoments 1048575 520 5638 4864 + ∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (4864+d) :=
      moment_add _ _ _ 4864 256
    _ = _ := by rw [prefix_520_4864,chunk_520_4864]; decide +kernel

private theorem prefix_520_5376 : affineMoments 1048575 520 5638 5376 = ![2663008,7496815676,0,7860972817495920,28252546948690563870,0,0,0] := by

  calc
    _ = affineMoments 1048575 520 5638 5120 + ∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (5120+d) :=
      moment_add _ _ _ 5120 256
    _ = _ := by rw [prefix_520_5120,chunk_520_5120]; decide +kernel

private theorem prefix_520_5632 : affineMoments 1048575 520 5638 5632 = ![2796256,8230145980,0,8629924606401520,32485235798297873950,0,0,0] := by

  calc
    _ = affineMoments 1048575 520 5638 5376 + ∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (5376+d) :=
      moment_add _ _ _ 5376 256
    _ = _ := by rw [prefix_520_5376,chunk_520_5376]; decide +kernel

private theorem prefix_520_5888 : affineMoments 1048575 520 5638 5888 = ![2898379,8816927897,11023375,9245209422981595,36021125474395579905,66978459056586125,63875700625,1725912375] := by

  calc
    _ = affineMoments 1048575 520 5638 5632 + ∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (5632+d) :=
      moment_add _ _ _ 5632 256
    _ = _ := by rw [prefix_520_5632,chunk_520_5632]; decide +kernel

private theorem prefix_520_6144 : affineMoments 1048575 520 5638 6144 = ![2934987,9035745177,23444751,9474655736637915,37392750334559635905,144985002826309965,138268614033,6087107895] := by

  calc
    _ = affineMoments 1048575 520 5638 5888 + ∑ d∈Finset.range 256,affineMomentAt 1048575 520 5638 (5888+d) :=
      moment_add _ _ _ 5888 256
    _ = _ := by rw [prefix_520_5888,chunk_520_5888]; decide +kernel

theorem cofactor_13 : affineMoments 1048575 520 5638 6159 = ![2935100,9036439960,23502440,9475384268663940,37397229731343475780,145356936047420890,138623317560,6116560840] := by

  calc
    _ = affineMoments 1048575 520 5638 6144 + ∑ d∈Finset.range 15,affineMomentAt 1048575 520 5638 (6144+d) :=
      moment_add _ _ _ 6144 15
    _ = _ := by rw [prefix_520_6144,chunk_520_6144]; decide +kernel

private theorem chunk_765_0 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (0+d)) = ![32896,5592320,0,5863964147840,1122949134311360,0,0,0] := by decide +kernel

private theorem chunk_765_256 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (256+d)) = ![98432,39146752,0,41048285905024,16867898760961984,0,0,0] := by decide +kernel

private theorem chunk_765_512 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (512+d)) = ![163964,106252550,0,111413714491506,73125130647736791,0,0,0] := by decide +kernel

private theorem chunk_765_768 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (768+d)) = ![195968,175489408,0,184013731084800,165906572956227840,0,0,0] := by decide +kernel

private theorem chunk_765_1024 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (1024+d)) = ![195968,225657216,0,236618440358400,273588428022339840,0,0,0] := by decide +kernel

private theorem chunk_765_1280 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (1280+d)) = ![195968,275825024,0,289223149632000,408203894236535040,0,0,0] := by decide +kernel

private theorem chunk_765_1536 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (1536+d)) = ![195968,325992832,0,341827858905600,569752971598813440,0,0,0] := by decide +kernel

private theorem chunk_765_1792 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (1792+d)) = ![195968,376160640,0,394432568179200,758235660109175040,0,0,0] := by decide +kernel

private theorem chunk_765_2048 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (2048+d)) = ![195968,426328448,0,447037277452800,973651959767619840,0,0,0] := by decide +kernel

private theorem chunk_765_2304 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (2304+d)) = ![195968,476496256,0,499641986726400,1216001870574147840,0,0,0] := by decide +kernel

private theorem chunk_765_2560 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (2560+d)) = ![195968,526664064,0,552246696000000,1485285392528759040,0,0,0] := by decide +kernel

private theorem chunk_765_2816 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (2816+d)) = ![195968,576831872,0,604851405273600,1781502525631453440,0,0,0] := by decide +kernel

private theorem chunk_765_3072 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (3072+d)) = ![195968,626999680,0,657456114547200,2104653269882231040,0,0,0] := by decide +kernel

private theorem chunk_765_3328 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (3328+d)) = ![195968,677167488,0,710060823820800,2454737625281091840,0,0,0] := by decide +kernel

private theorem chunk_765_3584 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (3584+d)) = ![195968,727335296,0,762665533094400,2831755591828035840,0,0,0] := by decide +kernel

private theorem chunk_765_3840 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (3840+d)) = ![195968,777503104,0,815270242368000,3235707169523063040,0,0,0] := by decide +kernel

private theorem chunk_765_4096 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (4096+d)) = ![195968,827670912,0,867874951641600,3666592358366173440,0,0,0] := by decide +kernel

private theorem chunk_765_4352 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (4352+d)) = ![195968,877838720,0,920479660915200,4124411158357367040,0,0,0] := by decide +kernel

private theorem chunk_765_4608 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (4608+d)) = ![195968,928006528,0,973084370188800,4609163569496643840,0,0,0] := by decide +kernel

private theorem chunk_765_4864 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (4864+d)) = ![195968,978174336,0,1025689079462400,5120849591784003840,0,0,0] := by decide +kernel

private theorem chunk_765_5120 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (5120+d)) = ![195968,1028342144,0,1078293788736000,5659469225219447040,0,0,0] := by decide +kernel

private theorem chunk_765_5376 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (5376+d)) = ![195968,1078509952,0,1130898498009600,6225022469802973440,0,0,0] := by decide +kernel

private theorem chunk_765_5632 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (5632+d)) = ![195968,1128677760,0,1183503207283200,6817509325534583040,0,0,0] := by decide +kernel

private theorem chunk_765_5888 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (5888+d)) = ![180215,1082999065,10194861,1135605670597751,6825411716740386533,65013075739479022,62001363971,1178823245] := by decide +kernel

private theorem chunk_765_6144 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (6144+d)) = ![117760,737133824,34577664,772940037198208,4838974253614002112,227613991689493184,217069842688,10779499264] := by decide +kernel

private theorem chunk_765_6400 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (6400+d)) = ![52224,339494144,27925760,355985038119296,2314422576418074560,190615838998354624,181785620736,15180536576] := by decide +kernel

private theorem chunk_765_6656 :
    (∑ d∈Finset.range 76,affineMomentAt 1048575 765 5966 (6656+d)) = ![2888,19294272,2064464,20231489126230,135164356569469795,14463292442381615,13793285144,1476692920] := by decide +kernel

private theorem prefix_765_256 : affineMoments 1048575 765 5966 256 = ![32896,5592320,0,5863964147840,1122949134311360,0,0,0] := by

  simpa only [zero_add,affineMoments] using chunk_765_0

private theorem prefix_765_512 : affineMoments 1048575 765 5966 512 = ![131328,44739072,0,46912250052864,17990847895273344,0,0,0] := by

  calc
    _ = affineMoments 1048575 765 5966 256 + ∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (256+d) :=
      moment_add _ _ _ 256 256
    _ = _ := by rw [prefix_765_256,chunk_765_256]; decide +kernel

private theorem prefix_765_768 : affineMoments 1048575 765 5966 768 = ![295292,150991622,0,158325964544370,91115978543010135,0,0,0] := by

  calc
    _ = affineMoments 1048575 765 5966 512 + ∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (512+d) :=
      moment_add _ _ _ 512 256
    _ = _ := by rw [prefix_765_512,chunk_765_512]; decide +kernel

private theorem prefix_765_1024 : affineMoments 1048575 765 5966 1024 = ![491260,326481030,0,342339695629170,257022551499237975,0,0,0] := by

  calc
    _ = affineMoments 1048575 765 5966 768 + ∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (768+d) :=
      moment_add _ _ _ 768 256
    _ = _ := by rw [prefix_765_768,chunk_765_768]; decide +kernel

private theorem prefix_765_1280 : affineMoments 1048575 765 5966 1280 = ![687228,552138246,0,578958135987570,530610979521577815,0,0,0] := by

  calc
    _ = affineMoments 1048575 765 5966 1024 + ∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (1024+d) :=
      moment_add _ _ _ 1024 256
    _ = _ := by rw [prefix_765_1024,chunk_765_1024]; decide +kernel

private theorem prefix_765_1536 : affineMoments 1048575 765 5966 1536 = ![883196,827963270,0,868181285619570,938814873758112855,0,0,0] := by

  calc
    _ = affineMoments 1048575 765 5966 1280 + ∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (1280+d) :=
      moment_add _ _ _ 1280 256
    _ = _ := by rw [prefix_765_1280,chunk_765_1280]; decide +kernel

private theorem prefix_765_1792 : affineMoments 1048575 765 5966 1792 = ![1079164,1153956102,0,1210009144525170,1508567845356926295,0,0,0] := by

  calc
    _ = affineMoments 1048575 765 5966 1536 + ∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (1536+d) :=
      moment_add _ _ _ 1536 256
    _ = _ := by rw [prefix_765_1536,chunk_765_1536]; decide +kernel

private theorem prefix_765_2048 : affineMoments 1048575 765 5966 2048 = ![1275132,1530116742,0,1604441712704370,2266803505466101335,0,0,0] := by

  calc
    _ = affineMoments 1048575 765 5966 1792 + ∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (1792+d) :=
      moment_add _ _ _ 1792 256
    _ = _ := by rw [prefix_765_1792,chunk_765_1792]; decide +kernel

private theorem prefix_765_2304 : affineMoments 1048575 765 5966 2304 = ![1471100,1956445190,0,2051478990157170,3240455465233721175,0,0,0] := by

  calc
    _ = affineMoments 1048575 765 5966 2048 + ∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (2048+d) :=
      moment_add _ _ _ 2048 256
    _ = _ := by rw [prefix_765_2048,chunk_765_2048]; decide +kernel

private theorem prefix_765_2560 : affineMoments 1048575 765 5966 2560 = ![1667068,2432941446,0,2551120976883570,4456457335807869015,0,0,0] := by

  calc
    _ = affineMoments 1048575 765 5966 2304 + ∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (2304+d) :=
      moment_add _ _ _ 2304 256
    _ = _ := by rw [prefix_765_2304,chunk_765_2304]; decide +kernel

private theorem prefix_765_2816 : affineMoments 1048575 765 5966 2816 = ![1863036,2959605510,0,3103367672883570,5941742728336628055,0,0,0] := by

  calc
    _ = affineMoments 1048575 765 5966 2560 + ∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (2560+d) :=
      moment_add _ _ _ 2560 256
    _ = _ := by rw [prefix_765_2560,chunk_765_2560]; decide +kernel

private theorem prefix_765_3072 : affineMoments 1048575 765 5966 3072 = ![2059004,3536437382,0,3708219078157170,7723245253968081495,0,0,0] := by

  calc
    _ = affineMoments 1048575 765 5966 2816 + ∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (2816+d) :=
      moment_add _ _ _ 2816 256
    _ = _ := by rw [prefix_765_2816,chunk_765_2816]; decide +kernel

private theorem prefix_765_3328 : affineMoments 1048575 765 5966 3328 = ![2254972,4163437062,0,4365675192704370,9827898523850312535,0,0,0] := by

  calc
    _ = affineMoments 1048575 765 5966 3072 + ∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (3072+d) :=
      moment_add _ _ _ 3072 256
    _ = _ := by rw [prefix_765_3072,chunk_765_3072]; decide +kernel

private theorem prefix_765_3584 : affineMoments 1048575 765 5966 3584 = ![2450940,4840604550,0,5075736016525170,12282636149131404375,0,0,0] := by

  calc
    _ = affineMoments 1048575 765 5966 3328 + ∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (3328+d) :=
      moment_add _ _ _ 3328 256
    _ = _ := by rw [prefix_765_3328,chunk_765_3328]; decide +kernel

private theorem prefix_765_3840 : affineMoments 1048575 765 5966 3840 = ![2646908,5567939846,0,5838401549619570,15114391740959440215,0,0,0] := by

  calc
    _ = affineMoments 1048575 765 5966 3584 + ∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (3584+d) :=
      moment_add _ _ _ 3584 256
    _ = _ := by rw [prefix_765_3584,chunk_765_3584]; decide +kernel

private theorem prefix_765_4096 : affineMoments 1048575 765 5966 4096 = ![2842876,6345442950,0,6653671791987570,18350098910482503255,0,0,0] := by

  calc
    _ = affineMoments 1048575 765 5966 3840 + ∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (3840+d) :=
      moment_add _ _ _ 3840 256
    _ = _ := by rw [prefix_765_3840,chunk_765_3840]; decide +kernel

private theorem prefix_765_4352 : affineMoments 1048575 765 5966 4352 = ![3038844,7173113862,0,7521546743629170,22016691268848676695,0,0,0] := by

  calc
    _ = affineMoments 1048575 765 5966 4096 + ∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (4096+d) :=
      moment_add _ _ _ 4096 256
    _ = _ := by rw [prefix_765_4096,chunk_765_4096]; decide +kernel

private theorem prefix_765_4608 : affineMoments 1048575 765 5966 4608 = ![3234812,8050952582,0,8442026404544370,26141102427206043735,0,0,0] := by

  calc
    _ = affineMoments 1048575 765 5966 4352 + ∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (4352+d) :=
      moment_add _ _ _ 4352 256
    _ = _ := by rw [prefix_765_4352,chunk_765_4352]; decide +kernel

private theorem prefix_765_4864 : affineMoments 1048575 765 5966 4864 = ![3430780,8978959110,0,9415110774733170,30750265996702687575,0,0,0] := by

  calc
    _ = affineMoments 1048575 765 5966 4608 + ∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (4608+d) :=
      moment_add _ _ _ 4608 256
    _ = _ := by rw [prefix_765_4608,chunk_765_4608]; decide +kernel

private theorem prefix_765_5120 : affineMoments 1048575 765 5966 5120 = ![3626748,9957133446,0,10440799854195570,35871115588486691415,0,0,0] := by

  calc
    _ = affineMoments 1048575 765 5966 4864 + ∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (4864+d) :=
      moment_add _ _ _ 4864 256
    _ = _ := by rw [prefix_765_4864,chunk_765_4864]; decide +kernel

private theorem prefix_765_5376 : affineMoments 1048575 765 5966 5376 = ![3822716,10985475590,0,11519093642931570,41530584813706138455,0,0,0] := by

  calc
    _ = affineMoments 1048575 765 5966 5120 + ∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (5120+d) :=
      moment_add _ _ _ 5120 256
    _ = _ := by rw [prefix_765_5120,chunk_765_5120]; decide +kernel

private theorem prefix_765_5632 : affineMoments 1048575 765 5966 5632 = ![4018684,12063985542,0,12649992140941170,47755607283509111895,0,0,0] := by

  calc
    _ = affineMoments 1048575 765 5966 5376 + ∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (5376+d) :=
      moment_add _ _ _ 5376 256
    _ = _ := by rw [prefix_765_5376,chunk_765_5376]; decide +kernel

private theorem prefix_765_5888 : affineMoments 1048575 765 5966 5888 = ![4214652,13192663302,0,13833495348224370,54573116609043694935,0,0,0] := by

  calc
    _ = affineMoments 1048575 765 5966 5632 + ∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (5632+d) :=
      moment_add _ _ _ 5632 256
    _ = _ := by rw [prefix_765_5632,chunk_765_5632]; decide +kernel

private theorem prefix_765_6144 : affineMoments 1048575 765 5966 6144 = ![4394867,14275662367,10194861,14969101018822121,61398528325784081468,65013075739479022,62001363971,1178823245] := by

  calc
    _ = affineMoments 1048575 765 5966 5888 + ∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (5888+d) :=
      moment_add _ _ _ 5888 256
    _ = _ := by rw [prefix_765_5888,chunk_765_5888]; decide +kernel

private theorem prefix_765_6400 : affineMoments 1048575 765 5966 6400 = ![4512627,15012796191,44772525,15742041056020329,66237502579398083580,292627067428972206,279071206659,11958322509] := by

  calc
    _ = affineMoments 1048575 765 5966 6144 + ∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (6144+d) :=
      moment_add _ _ _ 6144 256
    _ = _ := by rw [prefix_765_6144,chunk_765_6144]; decide +kernel

private theorem prefix_765_6656 : affineMoments 1048575 765 5966 6656 = ![4564851,15352290335,72698285,16098026094139625,68551925155816158140,483242906427326830,460856827395,27138859085] := by

  calc
    _ = affineMoments 1048575 765 5966 6400 + ∑ d∈Finset.range 256,affineMomentAt 1048575 765 5966 (6400+d) :=
      moment_add _ _ _ 6400 256
    _ = _ := by rw [prefix_765_6400,chunk_765_6400]; decide +kernel

theorem source_16 : affineMoments 1048575 765 5966 6732 = ![4567739,15371584607,74762749,16118257583265855,68687089512385627935,497706198869708445,474650112539,28615552005] := by

  calc
    _ = affineMoments 1048575 765 5966 6656 + ∑ d∈Finset.range 76,affineMomentAt 1048575 765 5966 (6656+d) :=
      moment_add _ _ _ 6656 76
    _ = _ := by rw [prefix_765_6656,chunk_765_6656]; decide +kernel

private theorem chunk_764_0 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (0+d)) = ![32896,5592320,0,5863964147840,1122949134311360,0,0,0] := by decide +kernel

private theorem chunk_764_256 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (256+d)) = ![98432,39146752,0,41048285905024,16867898760961984,0,0,0] := by decide +kernel

private theorem chunk_764_512 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (512+d)) = ![163960,106249486,0,111410501660764,73122669615194119,0,0,0] := by decide +kernel

private theorem chunk_764_768 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (768+d)) = ![195712,175260032,0,183773213341312,165689603133435392,0,0,0] := by decide +kernel

private theorem chunk_764_1024 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (1024+d)) = ![195712,225362304,0,236309203203712,273230720895512064,0,0,0] := by decide +kernel

private theorem chunk_764_1280 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (1280+d)) = ![195712,275464576,0,288845193066112,407670265467137536,0,0,0] := by decide +kernel

private theorem chunk_764_1536 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (1536+d)) = ![195712,325566848,0,341381182928512,569008236848311808,0,0,0] := by decide +kernel

private theorem chunk_764_1792 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (1792+d)) = ![195712,375669120,0,393917172790912,757244635039034880,0,0,0] := by decide +kernel

private theorem chunk_764_2048 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (2048+d)) = ![195712,425771392,0,446453162653312,972379460039306752,0,0,0] := by decide +kernel

private theorem chunk_764_2304 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (2304+d)) = ![195712,475873664,0,498989152515712,1214412711849127424,0,0,0] := by decide +kernel

private theorem chunk_764_2560 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (2560+d)) = ![195712,525975936,0,551525142378112,1483344390468496896,0,0,0] := by decide +kernel

private theorem chunk_764_2816 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (2816+d)) = ![195712,576078208,0,604061132240512,1779174495897415168,0,0,0] := by decide +kernel

private theorem chunk_764_3072 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (3072+d)) = ![195712,626180480,0,656597122102912,2101903028135882240,0,0,0] := by decide +kernel

private theorem chunk_764_3328 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (3328+d)) = ![195712,676282752,0,709133111965312,2451529987183898112,0,0,0] := by decide +kernel

private theorem chunk_764_3584 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (3584+d)) = ![195712,726385024,0,761669101827712,2828055373041462784,0,0,0] := by decide +kernel

private theorem chunk_764_3840 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (3840+d)) = ![195712,776487296,0,814205091690112,3231479185708576256,0,0,0] := by decide +kernel

private theorem chunk_764_4096 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (4096+d)) = ![195712,826589568,0,866741081552512,3661801425185238528,0,0,0] := by decide +kernel

private theorem chunk_764_4352 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (4352+d)) = ![195712,876691840,0,919277071414912,4119022091471449600,0,0,0] := by decide +kernel

private theorem chunk_764_4608 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (4608+d)) = ![195712,926794112,0,971813061277312,4603141184567209472,0,0,0] := by decide +kernel

private theorem chunk_764_4864 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (4864+d)) = ![195712,976896384,0,1024349051139712,5114158704472518144,0,0,0] := by decide +kernel

private theorem chunk_764_5120 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (5120+d)) = ![195712,1026998656,0,1076885041002112,5652074651187375616,0,0,0] := by decide +kernel

private theorem chunk_764_5376 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (5376+d)) = ![195712,1077100928,0,1129421030864512,6216889024711781888,0,0,0] := by decide +kernel

private theorem chunk_764_5632 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (5632+d)) = ![195712,1127203200,0,1181957020726912,6808601825045736960,0,0,0] := by decide +kernel

private theorem chunk_764_5888 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (5888+d)) = ![179241,1077112379,10599043,1129433039085097,6788101639469922202,67574188468786454,64443833909,1252339543] := by decide +kernel

private theorem chunk_764_6144 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (6144+d)) = ![116480,729106176,34652416,764522446706688,4786175163147766208,228092335882492352,217526027776,10928323584] := by decide +kernel

private theorem chunk_764_6400 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (6400+d)) = ![50944,331138816,27410688,347223850833920,2257225720354408896,187077121682577856,178410833408,14988311552] := by decide +kernel

private theorem chunk_764_6656 :
    (∑ d∈Finset.range 71,affineMomentAt 1048575 764 5962 (6656+d)) = ![2521,16838191,1807989,17656104261421,117928886750483281,12663193143891279,12076574859,1297344441] := by decide +kernel

private theorem prefix_764_256 : affineMoments 1048575 764 5962 256 = ![32896,5592320,0,5863964147840,1122949134311360,0,0,0] := by

  simpa only [zero_add,affineMoments] using chunk_764_0

private theorem prefix_764_512 : affineMoments 1048575 764 5962 512 = ![131328,44739072,0,46912250052864,17990847895273344,0,0,0] := by

  calc
    _ = affineMoments 1048575 764 5962 256 + ∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (256+d) :=
      moment_add _ _ _ 256 256
    _ = _ := by rw [prefix_764_256,chunk_764_256]; decide +kernel

private theorem prefix_764_768 : affineMoments 1048575 764 5962 768 = ![295288,150988558,0,158322751713628,91113517510467463,0,0,0] := by

  calc
    _ = affineMoments 1048575 764 5962 512 + ∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (512+d) :=
      moment_add _ _ _ 512 256
    _ = _ := by rw [prefix_764_512,chunk_764_512]; decide +kernel

private theorem prefix_764_1024 : affineMoments 1048575 764 5962 1024 = ![491000,326248590,0,342095965054940,256803120643902855,0,0,0] := by

  calc
    _ = affineMoments 1048575 764 5962 768 + ∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (768+d) :=
      moment_add _ _ _ 768 256
    _ = _ := by rw [prefix_764_768,chunk_764_768]; decide +kernel

private theorem prefix_764_1280 : affineMoments 1048575 764 5962 1280 = ![686712,551610894,0,578405168258652,530033841539414919,0,0,0] := by

  calc
    _ = affineMoments 1048575 764 5962 1024 + ∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (1024+d) :=
      moment_add _ _ _ 1024 256
    _ = _ := by rw [prefix_764_1024,chunk_764_1024]; decide +kernel

private theorem prefix_764_1536 : affineMoments 1048575 764 5962 1536 = ![882424,827075470,0,867250361324764,937704107006552455,0,0,0] := by

  calc
    _ = affineMoments 1048575 764 5962 1280 + ∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (1280+d) :=
      moment_add _ _ _ 1280 256
    _ = _ := by rw [prefix_764_1280,chunk_764_1280]; decide +kernel

private theorem prefix_764_1792 : affineMoments 1048575 764 5962 1792 = ![1078136,1152642318,0,1208631544253276,1506712343854864263,0,0,0] := by

  calc
    _ = affineMoments 1048575 764 5962 1536 + ∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (1536+d) :=
      moment_add _ _ _ 1536 256
    _ = _ := by rw [prefix_764_1536,chunk_764_1536]; decide +kernel

private theorem prefix_764_2048 : affineMoments 1048575 764 5962 2048 = ![1273848,1528311438,0,1602548717044188,2263956978893899143,0,0,0] := by

  calc
    _ = affineMoments 1048575 764 5962 1792 + ∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (1792+d) :=
      moment_add _ _ _ 1792 256
    _ = _ := by rw [prefix_764_1792,chunk_764_1792]; decide +kernel

private theorem prefix_764_2304 : affineMoments 1048575 764 5962 2304 = ![1469560,1954082830,0,2049001879697500,3236336438933205895,0,0,0] := by

  calc
    _ = affineMoments 1048575 764 5962 2048 + ∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (2048+d) :=
      moment_add _ _ _ 2048 256
    _ = _ := by rw [prefix_764_2048,chunk_764_2048]; decide +kernel

private theorem prefix_764_2560 : affineMoments 1048575 764 5962 2560 = ![1665272,2429956494,0,2547991032213212,4450749150782333319,0,0,0] := by

  calc
    _ = affineMoments 1048575 764 5962 2304 + ∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (2304+d) :=
      moment_add _ _ _ 2304 256
    _ = _ := by rw [prefix_764_2304,chunk_764_2304]; decide +kernel

private theorem prefix_764_2816 : affineMoments 1048575 764 5962 2816 = ![1860984,2955932430,0,3099516174591324,5934093541250830215,0,0,0] := by

  calc
    _ = affineMoments 1048575 764 5962 2560 + ∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (2560+d) :=
      moment_add _ _ _ 2560 256
    _ = _ := by rw [prefix_764_2560,chunk_764_2560]; decide +kernel

private theorem prefix_764_3072 : affineMoments 1048575 764 5962 3072 = ![2056696,3532010638,0,3703577306831836,7713268037148245383,0,0,0] := by

  calc
    _ = affineMoments 1048575 764 5962 2816 + ∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (2816+d) :=
      moment_add _ _ _ 2816 256
    _ = _ := by rw [prefix_764_2816,chunk_764_2816]; decide +kernel

private theorem prefix_764_3328 : affineMoments 1048575 764 5962 3328 = ![2252408,4158191118,0,4360174428934748,9815171065284127623,0,0,0] := by

  calc
    _ = affineMoments 1048575 764 5962 3072 + ∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (3072+d) :=
      moment_add _ _ _ 3072 256
    _ = _ := by rw [prefix_764_3072,chunk_764_3072]; decide +kernel

private theorem prefix_764_3584 : affineMoments 1048575 764 5962 3584 = ![2448120,4834473870,0,5069307540900060,12266701052468025735,0,0,0] := by

  calc
    _ = affineMoments 1048575 764 5962 3328 + ∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (3328+d) :=
      moment_add _ _ _ 3328 256
    _ = _ := by rw [prefix_764_3328,chunk_764_3328]; decide +kernel

private theorem prefix_764_3840 : affineMoments 1048575 764 5962 3840 = ![2643832,5560858894,0,5830976642727772,15094756425509488519,0,0,0] := by

  calc
    _ = affineMoments 1048575 764 5962 3584 + ∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (3584+d) :=
      moment_add _ _ _ 3584 256
    _ = _ := by rw [prefix_764_3584,chunk_764_3584]; decide +kernel

private theorem prefix_764_4096 : affineMoments 1048575 764 5962 4096 = ![2839544,6337346190,0,6645181734417884,18326235611218064775,0,0,0] := by

  calc
    _ = affineMoments 1048575 764 5962 3840 + ∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (3840+d) :=
      moment_add _ _ _ 3840 256
    _ = _ := by rw [prefix_764_3840,chunk_764_3840]; decide +kernel

private theorem prefix_764_4352 : affineMoments 1048575 764 5962 4352 = ![3035256,7163935758,0,7511922815970396,21988037036403303303,0,0,0] := by

  calc
    _ = affineMoments 1048575 764 5962 4096 + ∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (4096+d) :=
      moment_add _ _ _ 4096 256
    _ = _ := by rw [prefix_764_4096,chunk_764_4096]; decide +kernel

private theorem prefix_764_4608 : affineMoments 1048575 764 5962 4608 = ![3230968,8040627598,0,8431199887385308,26107059127874752903,0,0,0] := by

  calc
    _ = affineMoments 1048575 764 5962 4352 + ∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (4352+d) :=
      moment_add _ _ _ 4352 256
    _ = _ := by rw [prefix_764_4352,chunk_764_4352]; decide +kernel

private theorem prefix_764_4864 : affineMoments 1048575 764 5962 4864 = ![3426680,8967421710,0,9403012948662620,30710200312441962375,0,0,0] := by

  calc
    _ = affineMoments 1048575 764 5962 4608 + ∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (4608+d) :=
      moment_add _ _ _ 4608 256
    _ = _ := by rw [prefix_764_4608,chunk_764_4608]; decide +kernel

private theorem prefix_764_5120 : affineMoments 1048575 764 5962 5120 = ![3622392,9944318094,0,10427361999802332,35824359016914480519,0,0,0] := by

  calc
    _ = affineMoments 1048575 764 5962 4864 + ∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (4864+d) :=
      moment_add _ _ _ 4864 256
    _ = _ := by rw [prefix_764_4864,chunk_764_4864]; decide +kernel

private theorem prefix_764_5376 : affineMoments 1048575 764 5962 5376 = ![3818104,10971316750,0,11504247040804444,41476433668101856135,0,0,0] := by

  calc
    _ = affineMoments 1048575 764 5962 5120 + ∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (5120+d) :=
      moment_add _ _ _ 5120 256
    _ = _ := by rw [prefix_764_5120,chunk_764_5120]; decide +kernel

private theorem prefix_764_5632 : affineMoments 1048575 764 5962 5632 = ![4013816,12048417678,0,12633668071668956,47693322692813638023,0,0,0] := by

  calc
    _ = affineMoments 1048575 764 5962 5376 + ∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (5376+d) :=
      moment_add _ _ _ 5376 256
    _ = _ := by rw [prefix_764_5376,chunk_764_5376]; decide +kernel

private theorem prefix_764_5888 : affineMoments 1048575 764 5962 5888 = ![4209528,13175620878,0,13815625092395868,54501924517859374983,0,0,0] := by

  calc
    _ = affineMoments 1048575 764 5962 5632 + ∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (5632+d) :=
      moment_add _ _ _ 5632 256
    _ = _ := by rw [prefix_764_5632,chunk_764_5632]; decide +kernel

private theorem prefix_764_6144 : affineMoments 1048575 764 5962 6144 = ![4388769,14252733257,10599043,14945058131480965,61290026157329297185,67574188468786454,64443833909,1252339543] := by

  calc
    _ = affineMoments 1048575 764 5962 5888 + ∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (5888+d) :=
      moment_add _ _ _ 5888 256
    _ = _ := by rw [prefix_764_5888,chunk_764_5888]; decide +kernel

private theorem prefix_764_6400 : affineMoments 1048575 764 5962 6400 = ![4505249,14981839433,45251459,15709580578187653,66076201320477063393,295666524351278806,281969861685,12180663127] := by

  calc
    _ = affineMoments 1048575 764 5962 6144 + ∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (6144+d) :=
      moment_add _ _ _ 6144 256
    _ = _ := by rw [prefix_764_6144,chunk_764_6144]; decide +kernel

private theorem prefix_764_6656 : affineMoments 1048575 764 5962 6656 = ![4556193,15312978249,72662147,16056804429021573,68333427040831472289,482743646033856662,460380695093,27168974679] := by

  calc
    _ = affineMoments 1048575 764 5962 6400 + ∑ d∈Finset.range 256,affineMomentAt 1048575 764 5962 (6400+d) :=
      moment_add _ _ _ 6400 256
    _ = _ := by rw [prefix_764_6400,chunk_764_6400]; decide +kernel

theorem cofactor_16 : affineMoments 1048575 764 5962 6727 = ![4558714,15329816440,74470136,16074460533282994,68451355927581955570,495406839177747941,472457269952,28466319120] := by

  calc
    _ = affineMoments 1048575 764 5962 6656 + ∑ d∈Finset.range 71,affineMomentAt 1048575 764 5962 (6656+d) :=
      moment_add _ _ _ 6656 71
    _ = _ := by rw [prefix_764_6656,chunk_764_6656]; decide +kernel

theorem local_1948_520 : rankKerD 1948 520=1735715866 ∧ localMoment 1948 520=2568350915258 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

theorem local_1949_520 : rankKerD 1949 520=1737609315 ∧ localMoment 1949 520=2572303365450 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

theorem local_1949_521 : rankKerD 1949 521=1740529896 ∧ localMoment 1949 521=2577263463059 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

theorem local_2027_520 : rankKerD 2027 520=1888505658 ∧ localMoment 2027 520=2893261260162 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

theorem local_2028_521 : rankKerD 2028 521=1893675030 ∧ localMoment 2028 521=2903125666402 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

theorem local_2045_764 : rankKerD 2045 764=2675434995 ∧ localMoment 2045 764=4373547484405 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

theorem local_2045_765 : rankKerD 2045 765=2678346870 ∧ localMoment 2045 765=4379324865380 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

theorem local_2099_764 : rankKerD 2099 764=2830772610 ∧ localMoment 2099 764=4728054330985 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

theorem local_2100_765 : rankKerD 2100 765=2836789110 ∧ localMoment 2100 765=4741044231245 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

theorem local_2127_520 : rankKerD 2127 520=2091227408 ∧ localMoment 2127 520=3342441530362 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

theorem local_2129_521 : rankKerD 2129 521=2098949046 ∧ localMoment 2129 521=3358327767599 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

theorem local_2133_764 : rankKerD 2133 764=2930865159 ∧ localMoment 2133 764=4960834285077 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

theorem local_2134_765 : rankKerD 2134 765=2937051625 ∧ localMoment 2134 765=4974349029465 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

theorem local_2262_520 : rankKerD 2262 520=2381414633 ∧ localMoment 2262 520=4019465912332 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

theorem local_2264_521 : rankKerD 2264 521=2389940196 ∧ localMoment 2264 521=4037889453554 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

theorem local_2301_764 : rankKerD 2301 764=3451384179 ∧ localMoment 2301 764=6224036198645 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

theorem local_2302_764 : rankKerD 2302 764=3454611707 ∧ localMoment 2302 764=6232135454033 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

theorem local_2304_765 : rankKerD 2304 765=3464911740 ∧ localMoment 2304 765=6256584898245 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

theorem local_2497_764 : rankKerD 2497 764=4113198857 ∧ localMoment 2497 764=7949794420693 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

theorem local_2499_765 : rankKerD 2499 765=4124882805 ∧ localMoment 2499 765=7979357342950 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

theorem local_2983_520 : rankKerD 2983 520=4252469476 ∧ localMoment 2983 520=9214065662378 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

theorem local_2986_521 : rankKerD 2986 521=4268884187 ∧ localMoment 2986 521=9259657543826 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid