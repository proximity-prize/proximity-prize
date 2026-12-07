import ProximityPrize.SubmissionLower.R6970ExactPrimaryBill
import ProximityPrize.SubmissionLower.Bundle6970_6787940e8645d48e

section Pack_R6970Height2308PrimaryExactSeed04

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Research6970.Height2308.ExactPrimary.Seed04

open Research6970.ExactRank
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal2 (plan price)

private def pack_R6970Height2308PrimaryExactSeed04_prepared : Frame :=
  ⟨4996726784/25673,128717/46284,174542,813217,
    [(174542,226103810646),
    (584325/4,0),
    (70354,0),
    (342707/8,0),
    (780619/36,0),
    (319867/27,0),
    (1228848/121,0),
    (1228848/121,0),
    (1029250/121,13079789780),
    (163726/21,51255652),
    (163726/21,3690),
    (163726/21,0),
    (1035578/147,32447108895),
    (1035578/147,90693903445),
    (21149017/3362,11608324720),
    (21149017/3362,188540897158),
    (2499488/441,115048620538),
    (807317/148,3744303552),
    (807317/148,267403222328),
    (807317/148,545549559570),
    (807317/148,106976393058)],
    [(813217,61569317010),
    (1322777/2,0),
    (630208,0),
    (1027003/3,0),
    (3558177/16,0),
    (2184437/18,0),
    (5553122/49,0),
    (5553122/49,0),
    (4632667/49,0),
    (7558541/98,0),
    (7558541/98,0),
    (307241/4,0),
    (996759/14,0),
    (996759/14,0),
    (47296644/841,0),
    (47296644/841,40735097910),
    (7071040/147,29691585790),
    (134517957/2809,0),
    (134517957/2809,19032765990),
    (134517957/2809,84972134450),
    (134517957/2809,0)]⟩

private def pack_R6970Height2308PrimaryExactSeed04_first : Vertex := ⟨0,0,925077314434165/1188249132⟩

private def pack_R6970Height2308PrimaryExactSeed04_rest : List Vertex :=
  [
   ⟨636618853/841,565661187/3362,26549534016050821459569617/57925956935868⟩,
   ⟨112471859/147,565661187/3362,309384488998421968010263/665815596964⟩,
   ⟨2149808596/2809,565661187/3362,2608118357717799388682979613/5610828035615628⟩,
   ⟨813217,565661187/3362,1002954940358658843980869/1997446790892⟩]

private def pack_R6970Height2308PrimaryExactSeed04_limit : ℚ := 26276566565156775827459212287743984018387/239397996533193057295176

def lossCap : ℕ := 196899588213867739

private theorem checked' : ExactRank.checked pack_R6970Height2308PrimaryExactSeed04_prepared pack_R6970Height2308PrimaryExactSeed04_limit pack_R6970Height2308PrimaryExactSeed04_first pack_R6970Height2308PrimaryExactSeed04_rest := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed04_fit : RankBill.frame plan price .near = pack_R6970Height2308PrimaryExactSeed04_prepared := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed04_payLimit : pack_R6970Height2308PrimaryExactSeed04_limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near pack_R6970Height2308PrimaryExactSeed04_prepared pack_R6970Height2308PrimaryExactSeed04_first pack_R6970Height2308PrimaryExactSeed04_rest pack_R6970Height2308PrimaryExactSeed04_limit lossCap pack_R6970Height2308PrimaryExactSeed04_fit checked' pack_R6970Height2308PrimaryExactSeed04_payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 198664324413369993 := by decide +kernel

end Research6970.Height2308.ExactPrimary.Seed04
end Pack_R6970Height2308PrimaryExactSeed04

section Pack_R6970Height2308PrimaryExactSeed05

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Research6970.Height2308.ExactPrimary.Seed05

open Research6970.ExactRank
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal3 (plan price)

private def pack_R6970Height2308PrimaryExactSeed05_prepared : Frame :=
  ⟨4996726784/25673,128717/46284,174090,811643,
    [(174090,224863611803),
    (580545/4,0),
    (69898,0),
    (84281/2,0),
    (775543/36,0),
    (317959/27,0),
    (1223016/121,0),
    (1223016/121,0),
    (1021690/121,12344837785),
    (1140106/147,122554286),
    (1140106/147,0),
    (1140106/147,0),
    (146798/21,32746640500),
    (146798/21,89907232366),
    (21019417/3362,12599081356),
    (21019417/3362,186267406354),
    (2481056/441,116517109512),
    (29658293/5476,0),
    (29658293/5476,273186074900),
    (29658293/5476,545708221300),
    (29658293/5476,107450569506)],
    [(811643,61235482740),
    (1314245/2,0),
    (630208,0),
    (1018594/3,0),
    (3534957/16,0),
    (2171369/18,0),
    (5526986/49,0),
    (5526986/49,0),
    (4598863/49,0),
    (7518041/98,0),
    (7518041/98,0),
    (7518041/98,0),
    (6923853/98,0),
    (6923853/98,0),
    (47006772/841,0),
    (47006772/841,40305326520),
    (7071040/147,30714309190),
    (133567665/2809,0),
    (133567665/2809,18328101540),
    (133567665/2809,84744072140),
    (133567665/2809,0)]⟩

private def pack_R6970Height2308PrimaryExactSeed05_first : Vertex := ⟨0,0,925077314434165/1188249132⟩

private def pack_R6970Height2308PrimaryExactSeed05_rest : List Vertex :=
  [
   ⟨635584991/841,564271163/3362,26512741049688697120451537/57925956935868⟩,
   ⟨112240481/147,564271163/3362,308782918920239356918807/665815596964⟩,
   ⟨2146337522/2809,564271163/3362,2604526677683464480317835549/5610828035615628⟩,
   ⟨811643,564271163/3362,1001150230124111010706501/1997446790892⟩]

private def pack_R6970Height2308PrimaryExactSeed05_limit : ℚ := 2902681758316228758980596168358757532710761/26573177615184429359764536

def lossCap : ℕ := 195564786541853166

private theorem checked' : ExactRank.checked pack_R6970Height2308PrimaryExactSeed05_prepared pack_R6970Height2308PrimaryExactSeed05_limit pack_R6970Height2308PrimaryExactSeed05_first pack_R6970Height2308PrimaryExactSeed05_rest := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed05_fit : RankBill.frame plan price .near = pack_R6970Height2308PrimaryExactSeed05_prepared := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed05_payLimit : pack_R6970Height2308PrimaryExactSeed05_limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near pack_R6970Height2308PrimaryExactSeed05_prepared pack_R6970Height2308PrimaryExactSeed05_first pack_R6970Height2308PrimaryExactSeed05_rest pack_R6970Height2308PrimaryExactSeed05_limit lossCap pack_R6970Height2308PrimaryExactSeed05_fit checked' pack_R6970Height2308PrimaryExactSeed05_payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 197326169147177156 := by decide +kernel

end Research6970.Height2308.ExactPrimary.Seed05
end Pack_R6970Height2308PrimaryExactSeed05

section Pack_R6970Height2308PrimaryExactSeed06

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Research6970.Height2308.ExactPrimary.Seed06

open Research6970.ExactRank
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal4 (plan price)

private def pack_R6970Height2308PrimaryExactSeed06_prepared : Frame :=
  ⟨4996726784/25673,128717/46284,173007,805383,
    [(173007,224047685610),
    (576835/4,0),
    (625054/9,0),
    (167449/4,0),
    (721492/25,0),
    (818023/49,0),
    (967517/100,8989509074),
    (967517/100,0),
    (3402722/441,561494052),
    (3402722/441,0),
    (3402722/441,0),
    (149571/22,63535242421),
    (149571/22,59635808043),
    (10062884/1681,18279067968),
    (10062884/1681,176074045980),
    (7388896/1323,118600215230),
    (29449791/5476,0),
    (29449791/5476,278583969330),
    (29449791/5476,545947984462),
    (29449791/5476,107916219698)],
    [(805383,61025908950),
    (1305871/2,0),
    (630208,0),
    (3035642/9,0),
    (211854,0),
    (3701582/25,0),
    (760463/8,0),
    (760463/8,0),
    (7478291/98,0),
    (7478291/98,0),
    (7478291/98,0),
    (4782364/75,0),
    (4782364/75,0),
    (45189724/841,0),
    (45189724/841,37029609270),
    (7071040/147,32572457300),
    (132634971/2809,0),
    (132634971/2809,19294110220),
    (132634971/2809,84744070950),
    (132634971/2809,0)]⟩

private def pack_R6970Height2308PrimaryExactSeed06_first : Vertex := ⟨0,0,925077314434165/1188249132⟩

private def pack_R6970Height2308PrimaryExactSeed06_rest : List Vertex :=
  [
   ⟨632137379/841,280761883/1681,26364724253108038863121361/57925956935868⟩,
   ⟨111320261/147,280761883/1681,305961640076682457070615/665815596964⟩,
   ⟨2129685876/2809,280761883/1681,2582202146123792478464444701/5610828035615628⟩,
   ⟨805383,280761883/1681,992686393593440311161925/1997446790892⟩]

private def pack_R6970Height2308PrimaryExactSeed06_limit : ℚ := 2148102497436127025971508859850765652925613/19929883211388322019823402

def lossCap : ℕ := 194042600807195361

private theorem checked' : ExactRank.checked pack_R6970Height2308PrimaryExactSeed06_prepared pack_R6970Height2308PrimaryExactSeed06_limit pack_R6970Height2308PrimaryExactSeed06_first pack_R6970Height2308PrimaryExactSeed06_rest := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed06_fit : RankBill.frame plan price .near = pack_R6970Height2308PrimaryExactSeed06_prepared := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed06_payLimit : pack_R6970Height2308PrimaryExactSeed06_limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near pack_R6970Height2308PrimaryExactSeed06_prepared pack_R6970Height2308PrimaryExactSeed06_first pack_R6970Height2308PrimaryExactSeed06_rest pack_R6970Height2308PrimaryExactSeed06_limit lossCap pack_R6970Height2308PrimaryExactSeed06_fit checked' pack_R6970Height2308PrimaryExactSeed06_payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 195790874742907953 := by decide +kernel

end Research6970.Height2308.ExactPrimary.Seed06
end Pack_R6970Height2308PrimaryExactSeed06

section Pack_R6970Height2308PrimaryExactSeed07

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Research6970.Height2308.ExactPrimary.Seed07

open Research6970.ExactRank
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal5 (plan price)

private def pack_R6970Height2308PrimaryExactSeed07_prepared : Frame :=
  ⟨4996726784/25673,128717/46284,172047,800629,
    [(172047,222160391551),
    (573125/4,0),
    (621026/9,0),
    (669607/16,0),
    (721418/25,0),
    (255193/12,0),
    (859655/64,0),
    (1010838/121,32328474361),
    (1010838/121,0),
    (1010838/121,0),
    (1818007/242,0),
    (3114392/441,100913903528),
    (3114392/441,0),
    (9992076/1681,315245189513),
    (29241289/5476,0),
    (29241289/5476,277411563387),
    (29241289/5476,546187756052),
    (29241289/5476,108381868960)],
    [(800629,60502350430),
    (1297497/2,0),
    (630208,0),
    (1013090/3,0),
    (211365,0),
    (211365,0),
    (132886,0),
    (4544483/49,1832888490),
    (4544483/49,0),
    (459536/5,0),
    (549021/8,0),
    (549021/8,0),
    (549021/8,0),
    (44874692/841,70202242730),
    (131702277/2809,0),
    (131702277/2809,16723468650),
    (131702277/2809,84744072140),
    (131702277/2809,0)]⟩

private def pack_R6970Height2308PrimaryExactSeed07_first : Vertex := ⟨0,0,925077314434165/1188249132⟩

private def pack_R6970Height2308PrimaryExactSeed07_rest : List Vertex :=
  [
   ⟨34686338/49,279218931/1681,842498674087259634119749/1997446790892⟩,
   ⟨628454297/841,279218931/1681,26208621579941158641691601/57925956935868⟩,
   ⟨2117264584/2809,279218931/1681,2566895834845637573578393885/5610828035615628⟩,
   ⟨800629,279218931/1681,986721033489083992880197/1997446790892⟩]

private def pack_R6970Height2308PrimaryExactSeed07_limit : ℚ := 33597146691645924063399980653683908136774317/314914105372562219463215388

def lossCap : ℕ := 191953105398568703

private theorem checked' : ExactRank.checked pack_R6970Height2308PrimaryExactSeed07_prepared pack_R6970Height2308PrimaryExactSeed07_limit pack_R6970Height2308PrimaryExactSeed07_first pack_R6970Height2308PrimaryExactSeed07_rest := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed07_fit : RankBill.frame plan price .near = pack_R6970Height2308PrimaryExactSeed07_prepared := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed07_payLimit : pack_R6970Height2308PrimaryExactSeed07_limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near pack_R6970Height2308PrimaryExactSeed07_prepared pack_R6970Height2308PrimaryExactSeed07_first pack_R6970Height2308PrimaryExactSeed07_rest pack_R6970Height2308PrimaryExactSeed07_limit lossCap pack_R6970Height2308PrimaryExactSeed07_fit checked' pack_R6970Height2308PrimaryExactSeed07_payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 193686571777990127 := by decide +kernel

end Research6970.Height2308.ExactPrimary.Seed07
end Pack_R6970Height2308PrimaryExactSeed07

section Pack_R6970Height2308PrimaryExactSeed08

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Research6970.Height2308.ExactPrimary.Seed08

open Research6970.ExactRank
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal6 (plan price)

private def pack_R6970Height2308PrimaryExactSeed08_prepared : Frame :=
  ⟨4996726784/25673,128717/46284,171734,803499,
    [(171734,222258938008),
    (284725/2,0),
    (617036/9,0),
    (330467/8,0),
    (21129,0),
    (937076/81,0),
    (1205898/121,0),
    (1205898/121,0),
    (1003122/121,17025014032),
    (904436/121,418068912),
    (904436/121,0),
    (904436/121,0),
    (3054620/441,54328875562),
    (100537/15,58004139494),
    (9921936/1681,20330237792),
    (9921936/1681,171127955804),
    (2416984/441,117768856692),
    (14517377/2738,0),
    (14517377/2738,286591461550),
    (14517377/2738,546386127678),
    (14517377/2738,108842992968)],
    [(803499,60561121640),
    (644601,0),
    (630208,0),
    (2995552/9,0),
    (1733401/8,0),
    (355502/3,0),
    (5450272/49,0),
    (5450272/49,0),
    (4503696/49,0),
    (549021/8,0),
    (549021/8,0),
    (549021/8,0),
    (549021/8,0),
    (2997664/49,0),
    (44562632/841,0),
    (44562632/841,35895903580),
    (6522824/135,32504400520),
    (130778382/2809,0),
    (130778382/2809,19749224530),
    (130778382/2809,84639474710),
    (130778382/2809,0)]⟩

private def pack_R6970Height2308PrimaryExactSeed08_first : Vertex := ⟨0,0,925077314434165/1188249132⟩

private def pack_R6970Height2308PrimaryExactSeed08_rest : List Vertex :=
  [
   ⟨631180027/841,278762918/1681,26367015273952104397106129/57925956935868⟩,
   ⟨101949541/135,278762918/1681,41241159659330390876139553/89885105590140⟩,
   ⟨2126250309/2809,278762918/1681,2582054045991297607407044893/5610828035615628⟩,
   ⟨803499,278762918/1681,991605871072011020907589/1997446790892⟩]

private def pack_R6970Height2308PrimaryExactSeed08_limit : ℚ := 1426217659263563451870789501111036180675439/13362702456328868970923484

def lossCap : ℕ := 191903854355359366

private theorem checked' : ExactRank.checked pack_R6970Height2308PrimaryExactSeed08_prepared pack_R6970Height2308PrimaryExactSeed08_limit pack_R6970Height2308PrimaryExactSeed08_first pack_R6970Height2308PrimaryExactSeed08_rest := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed08_fit : RankBill.frame plan price .near = pack_R6970Height2308PrimaryExactSeed08_prepared := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed08_payLimit : pack_R6970Height2308PrimaryExactSeed08_limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near pack_R6970Height2308PrimaryExactSeed08_prepared pack_R6970Height2308PrimaryExactSeed08_first pack_R6970Height2308PrimaryExactSeed08_rest pack_R6970Height2308PrimaryExactSeed08_limit lossCap pack_R6970Height2308PrimaryExactSeed08_fit checked' pack_R6970Height2308PrimaryExactSeed08_payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 193647700121032447 := by decide +kernel

end Research6970.Height2308.ExactPrimary.Seed08
end Pack_R6970Height2308PrimaryExactSeed08

section Pack_R6970Height2308PrimaryExactSeed09

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Research6970.Height2308.ExactPrimary.Seed09

open Research6970.ExactRank
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal7 (plan price)

private def pack_R6970Height2308PrimaryExactSeed09_prepared : Frame :=
  ⟨4996726784/25673,128717/46284,170383,797274,
    [(170383,219895557535),
    (565775/4,0),
    (613046/9,0),
    (164131/4,0),
    (712178/25,0),
    (251903/12,0),
    (848105/64,0),
    (997398/121,10274432671),
    (997398/121,0),
    (3350266/441,149335778),
    (3350266/441,0),
    (825164/121,122042529219),
    (825164/121,0),
    (9883632/1681,187856981921),
    (2399974/441,107537298644),
    (2399974/441,0),
    (28828219/5476,299852302194),
    (28828219/5476,546623630480),
    (28828219/5476,109303587086)],
    [(797274,59898545790),
    (1280907/2,0),
    (630208,0),
    (2975602/9,0),
    (211365,0),
    (211365,0),
    (132886,0),
    (4484633/49,0),
    (4484633/49,0),
    (7359791/98,0),
    (7359791/98,0),
    (1611486/25,0),
    (1611486/25,0),
    (44306624/841,36020995530),
    (6477296/135,27319235110),
    (6477296/135,0),
    (129854487/2809,24816976380),
    (129854487/2809,84639473520),
    (129854487/2809,0)]⟩

private def pack_R6970Height2308PrimaryExactSeed09_first : Vertex := ⟨0,0,925077314434165/1188249132⟩

private def pack_R6970Height2308PrimaryExactSeed09_rest : List Vertex :=
  [
   ⟨626200810/841,276530191/1681,26159915434655596164115409/57925956935868⟩,
   ⟨101154694/135,276530191/1681,40922095570386813087821857/89885105590140⟩,
   ⟨2109688179/2809,276530191/1681,2562100930048593573175429405/5610828035615628⟩,
   ⟨797274,276530191/1681,983991126209810221216837/1997446790892⟩]

private def pack_R6970Height2308PrimaryExactSeed09_limit : ℚ := 20032649807727019997422908931344023506374836/190418510002686382835659647

def lossCap : ℕ := 189257558217490465

private theorem checked' : ExactRank.checked pack_R6970Height2308PrimaryExactSeed09_prepared pack_R6970Height2308PrimaryExactSeed09_limit pack_R6970Height2308PrimaryExactSeed09_first pack_R6970Height2308PrimaryExactSeed09_rest := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed09_fit : RankBill.frame plan price .near = pack_R6970Height2308PrimaryExactSeed09_prepared := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed09_payLimit : pack_R6970Height2308PrimaryExactSeed09_limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near pack_R6970Height2308PrimaryExactSeed09_prepared pack_R6970Height2308PrimaryExactSeed09_first pack_R6970Height2308PrimaryExactSeed09_rest pack_R6970Height2308PrimaryExactSeed09_limit lossCap pack_R6970Height2308PrimaryExactSeed09_fit checked' pack_R6970Height2308PrimaryExactSeed09_payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 190987285855883508 := by decide +kernel

end Research6970.Height2308.ExactPrimary.Seed09
end Pack_R6970Height2308PrimaryExactSeed09

section Pack_R6970Height2308PrimaryExactSeed10

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Research6970.Height2308.ExactPrimary.Seed10

open Research6970.ExactRank
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal8 (plan price)

private def pack_R6970Height2308PrimaryExactSeed10_prepared : Frame :=
  ⟨4996726784/25673,128717/46284,169726,795308,
    [(169726,218796509799),
    (562135/4,0),
    (609094/9,0),
    (163039/4,0),
    (703012/25,0),
    (750821/36,0),
    (842385/64,0),
    (980385/121,2567228209),
    (980385/121,0),
    (3262862/441,0),
    (3262862/441,0),
    (818508/121,130896136627),
    (818508/121,0),
    (9811248/1681,184343684353),
    (2383126/441,111044542077),
    (2383126/441,0),
    (28623651/5476,299717493459),
    (28623651/5476,546858663632),
    (28623651/5476,109760534168)],
    [(795308,59606577420),
    (1272691/2,0),
    (630208,0),
    (2955842/9,0),
    (211854,0),
    (211854,0),
    (132886,0),
    (634698/7,0),
    (634698/7,0),
    (549021/8,0),
    (549021/8,0),
    (1598382/25,0),
    (1598382/25,0),
    (43985472/841,35502213840),
    (10720336/225,29579781210),
    (10720336/225,0),
    (128939391/2809,22718519670),
    (128939391/2809,84639473520),
    (128939391/2809,0)]⟩

private def pack_R6970Height2308PrimaryExactSeed10_first : Vertex := ⟨0,0,925077314434165/1188249132⟩

private def pack_R6970Height2308PrimaryExactSeed10_rest : List Vertex :=
  [
   ⟨624868556/841,275498158/1681,26116163286730004587310033/57925956935868⟩,
   ⟨168223964/225,275498158/1681,68084761388607343940718647/149808509316900⟩,
   ⟨2105080781/2809,275498158/1681,2557617970202181596357134621/5610828035615628⟩,
   ⟨795308,275498158/1681,981888605974186864915525/1997446790892⟩]

private def pack_R6970Height2308PrimaryExactSeed10_limit : ℚ := 1895944557448015247339861450849791012963159/18135096190732036460539014

def lossCap : ℕ := 187969988777390538

private theorem checked' : ExactRank.checked pack_R6970Height2308PrimaryExactSeed10_prepared pack_R6970Height2308PrimaryExactSeed10_limit pack_R6970Height2308PrimaryExactSeed10_first pack_R6970Height2308PrimaryExactSeed10_rest := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed10_fit : RankBill.frame plan price .near = pack_R6970Height2308PrimaryExactSeed10_prepared := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed10_payLimit : pack_R6970Height2308PrimaryExactSeed10_limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near pack_R6970Height2308PrimaryExactSeed10_prepared pack_R6970Height2308PrimaryExactSeed10_first pack_R6970Height2308PrimaryExactSeed10_rest pack_R6970Height2308PrimaryExactSeed10_limit lossCap pack_R6970Height2308PrimaryExactSeed10_fit checked' pack_R6970Height2308PrimaryExactSeed10_payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 189695529049560081 := by decide +kernel

end Research6970.Height2308.ExactPrimary.Seed10
end Pack_R6970Height2308PrimaryExactSeed10

section Pack_R6970Height2308PrimaryExactSeed11

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Research6970.Height2308.ExactPrimary.Seed11

open Research6970.ExactRank
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal9 (plan price)

private def pack_R6970Height2308PrimaryExactSeed11_prepared : Frame :=
  ⟨4996726784/25673,128717/46284,170212,794829,
    [(170212,218895546278),
    (138590,0),
    (601010/9,0),
    (322765/8,0),
    (62165/3,0),
    (920540/81,0),
    (1189050/121,0),
    (1189050/121,0),
    (980970/121,18305808818),
    (3244940/441,42992912),
    (3244940/441,0),
    (3244940/441,0),
    (1573305/242,51665710524),
    (1573305/242,56451648404),
    (9711080/1681,31183589152),
    (9711080/1681,156157445136),
    (2366440/441,113874676304),
    (14210525/2738,0),
    (14210525/2738,300547734828),
    (14210525/2738,547091440638),
    (14210525/2738,110212948498)],
    [(794829,59665272980),
    (626497,0),
    (620224,0),
    (2921644/9,0),
    (1699861/8,0),
    (349210/3,0),
    (767824/7,0),
    (767824/7,0),
    (4405104/49,0),
    (549021/8,0),
    (549021/8,0),
    (549021/8,0),
    (13629784/225,0),
    (2928608/49,0),
    (43635928/841,0),
    (43635928/841,34423456060),
    (31937704/675,31435091340),
    (128033094/2809,0),
    (128033094/2809,21240847880),
    (128033094/2809,84639474710),
    (128033094/2809,0)]⟩

private def pack_R6970Height2308PrimaryExactSeed11_first : Vertex := ⟨0,0,925077314434165/1188249132⟩

private def pack_R6970Height2308PrimaryExactSeed11_rest : List Vertex :=
  [
   ⟨624815261/841,276415292/1681,26088701393287641723268049/57925956935868⟩,
   ⟨504571871/675,276415292/1681,204011544514051970810605733/449425527950700⟩,
   ⟨2104641567/2809,276415292/1681,2554551767863362803359615261/5610828035615628⟩,
   ⟨794829,276415292/1681,980295320479523695473733/1997446790892⟩]

private def pack_R6970Height2308PrimaryExactSeed11_limit : ℚ := 79670325653758296745492417047361129129819373/761674040010745531342638588

def lossCap : ℕ := 187954480515553013

private theorem checked' : ExactRank.checked pack_R6970Height2308PrimaryExactSeed11_prepared pack_R6970Height2308PrimaryExactSeed11_limit pack_R6970Height2308PrimaryExactSeed11_first pack_R6970Height2308PrimaryExactSeed11_rest := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed11_fit : RankBill.frame plan price .near = pack_R6970Height2308PrimaryExactSeed11_prepared := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed11_payLimit : pack_R6970Height2308PrimaryExactSeed11_limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near pack_R6970Height2308PrimaryExactSeed11_prepared pack_R6970Height2308PrimaryExactSeed11_first pack_R6970Height2308PrimaryExactSeed11_rest pack_R6970Height2308PrimaryExactSeed11_limit lossCap pack_R6970Height2308PrimaryExactSeed11_fit checked' pack_R6970Height2308PrimaryExactSeed11_payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 189679850966809041 := by decide +kernel

end Research6970.Height2308.ExactPrimary.Seed11
end Pack_R6970Height2308PrimaryExactSeed11

section Pack_R6970Height2308PrimaryExactSeed12

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Research6970.Height2308.ExactPrimary.Seed12

open Research6970.ExactRank
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal10 (plan price)

private def pack_R6970Height2308PrimaryExactSeed12_prepared : Frame :=
  ⟨4996726784/25673,128717/46284,168785,788464,
    [(168785,217878523893),
    (137663,0),
    (596993/9,0),
    (40219,0),
    (698538/25,0),
    (741139/36,0),
    (831055/64,0),
    (966995/121,244400747),
    (966995/121,0),
    (3227018/441,0),
    (1571413/242,69140155204),
    (1571413/242,55899701564),
    (1571413/242,0),
    (9641040/1681,186162844288),
    (2349754/441,112116960842),
    (2349754/441,0),
    (28218449/5476,305442123650),
    (28218449/5476,547324561758),
    (28218449/5476,110665549534)],
    [(788464,59397409760),
    (1244651/2,0),
    (620224,0),
    (324078,0),
    (211365,0),
    (3377577/16,0),
    (132886,0),
    (626046/7,0),
    (312915/4,0),
    (549021/8,0),
    (2737708/45,0),
    (2737708/45,0),
    (2737708/45,0),
    (43324044/841,34129474720),
    (1268576/27,30229619300),
    (1268576/27,0),
    (127126797/2809,22365740600),
    (127126797/2809,84639474710),
    (127126797/2809,0)]⟩

private def pack_R6970Height2308PrimaryExactSeed12_first : Vertex := ⟨0,0,925077314434165/1188249132⟩

private def pack_R6970Height2308PrimaryExactSeed12_rest : List Vertex :=
  [
   ⟨619774180/841,274086545/1681,25880860200827981291809745/57925956935868⟩,
   ⟨20019952/27,274086545/1681,8095399128383926095140461/17977021118028⟩,
   ⟨2087668579/2809,274086545/1681,2534209258558372123276282141/5610828035615628⟩,
   ⟨788464,274086545/1681,972551694306266048607301/1997446790892⟩]

private def pack_R6970Height2308PrimaryExactSeed12_limit : ℚ := 19619739074830443062833616137247611487497253/190418510002686382835659647

def lossCap : ℕ := 186259405948326836

private theorem checked' : ExactRank.checked pack_R6970Height2308PrimaryExactSeed12_prepared pack_R6970Height2308PrimaryExactSeed12_limit pack_R6970Height2308PrimaryExactSeed12_first pack_R6970Height2308PrimaryExactSeed12_rest := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed12_fit : RankBill.frame plan price .near = pack_R6970Height2308PrimaryExactSeed12_prepared := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed12_payLimit : pack_R6970Height2308PrimaryExactSeed12_limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near pack_R6970Height2308PrimaryExactSeed12_prepared pack_R6970Height2308PrimaryExactSeed12_first pack_R6970Height2308PrimaryExactSeed12_rest pack_R6970Height2308PrimaryExactSeed12_limit lossCap pack_R6970Height2308PrimaryExactSeed12_fit checked' pack_R6970Height2308PrimaryExactSeed12_payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 187970752335116713 := by decide +kernel

end Research6970.Height2308.ExactPrimary.Seed12
end Pack_R6970Height2308PrimaryExactSeed12

section Pack_R6970Height2308PrimaryExactSeed13

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Research6970.Height2308.ExactPrimary.Seed13

open Research6970.ExactRank
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal11 (plan price)

private def pack_R6970Height2308PrimaryExactSeed13_prepared : Frame :=
  ⟨4996726784/25673,128717/46284,169514,791117,
    [(169514,216343909416),
    (136754,0),
    (593054/9,0),
    (318379/8,0),
    (61366/3,0),
    (909728/81,0),
    (107094/11,0),
    (107094/11,0),
    (966486/121,18874478068),
    (458492/63,29496),
    (458492/63,13969524),
    (458492/63,0),
    (1550049/242,22692248840),
    (1550049/242,88857854792),
    (9572360/1681,30356364116),
    (9572360/1681,148250046764),
    (2333392/441,110863545618),
    (14009891/2738,3770062764),
    (14009891/2738,306626295728),
    (14009891/2738,547553083478),
    (14009891/2738,111108913356)],
    [(791117,58977876620),
    (618235,0),
    (618235,0),
    (2882068/9,0),
    (1677931/8,0),
    (115032,0),
    (5325400/49,0),
    (5325400/49,0),
    (4340640/49,0),
    (549021/8,0),
    (549021/8,0),
    (549021/8,0),
    (2684504/45,0),
    (2684504/45,0),
    (43018216/841,0),
    (43018216/841,33545897020),
    (31495432/675,30380487840),
    (126238098/2809,0),
    (126238098/2809,22588033790),
    (126238098/2809,84639474710),
    (126238098/2809,0)]⟩

private def pack_R6970Height2308PrimaryExactSeed13_first : Vertex := ⟨0,0,925077314434165/1188249132⟩

private def pack_R6970Height2308PrimaryExactSeed13_rest : List Vertex :=
  [
   ⟨622311181/841,275380674/1681,25982182478685524198124497/57925956935868⟩,
   ⟨502508543/675,275380674/1681,203157365950558683336372389/449425527950700⟩,
   ⟨2096009555/2809,275380674/1681,2543817051595837612342184221/5610828035615628⟩,
   ⟨791117,275380674/1681,975480075289286127367237/1997446790892⟩]

private def pack_R6970Height2308PrimaryExactSeed13_limit : ℚ := 3757545128562140043291170488901115371216939/36270192381464072921078028

def lossCap : ℕ := 185397878387746414

private theorem checked' : ExactRank.checked pack_R6970Height2308PrimaryExactSeed13_prepared pack_R6970Height2308PrimaryExactSeed13_limit pack_R6970Height2308PrimaryExactSeed13_first pack_R6970Height2308PrimaryExactSeed13_rest := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed13_fit : RankBill.frame plan price .near = pack_R6970Height2308PrimaryExactSeed13_prepared := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed13_payLimit : pack_R6970Height2308PrimaryExactSeed13_limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near pack_R6970Height2308PrimaryExactSeed13_prepared pack_R6970Height2308PrimaryExactSeed13_first pack_R6970Height2308PrimaryExactSeed13_rest pack_R6970Height2308PrimaryExactSeed13_limit lossCap pack_R6970Height2308PrimaryExactSeed13_fit checked' pack_R6970Height2308PrimaryExactSeed13_payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 187115330665956077 := by decide +kernel

end Research6970.Height2308.ExactPrimary.Seed13
end Pack_R6970Height2308PrimaryExactSeed13

section Pack_R6970Height2308PrimaryExactSeed14

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Research6970.Height2308.ExactPrimary.Seed14

open Research6970.ExactRank
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal12 (plan price)

private def pack_R6970Height2308PrimaryExactSeed14_prepared : Frame :=
  ⟨4996726784/25673,128717/46284,167759,780412,
    [(167759,214624188066),
    (135845,0),
    (589115/9,0),
    (632415/16,0),
    (731645/36,0),
    (819945/64,0),
    (964630/121,1842028974),
    (964630/121,0),
    (964630/121,0),
    (3191870/441,0),
    (3191870/441,0),
    (72036/11,66756972897),
    (72036/11,55598074911),
    (72036/11,0),
    (9503680/1681,183174066606),
    (2317030/441,140579794875),
    (2317030/441,0),
    (6966505/1369,283700679471),
    (6966505/1369,547918332586),
    (6966505/1369,111575182606)],
    [(780412,58504642860),
    (1228289/2,0),
    (1228289/2,0),
    (954158/3,0),
    (3334147/16,0),
    (132886,0),
    (4338713/49,0),
    (4338713/49,0),
    (4338713/49,0),
    (549021/8,0),
    (549021/8,0),
    (505197/8,0),
    (505197/8,0),
    (505197/8,0),
    (42712388/841,33466581480),
    (10425488/225,28905775750),
    (10425488/225,0),
    (125200502/2809,23618745150),
    (125200502/2809,84972134450),
    (125200502/2809,0)]⟩

private def pack_R6970Height2308PrimaryExactSeed14_first : Vertex := ⟨0,0,925077314434165/1188249132⟩

private def pack_R6970Height2308PrimaryExactSeed14_rest : List Vertex :=
  [
   ⟨613614104/841,272499199/1681,25593126145103997466012625/57925956935868⟩,
   ⟨165167212/225,272499199/1681,66708364017014557998698551/149808509316900⟩,
   ⟨2066976806/2809,272499199/1681,2506157299944969353929492765/5610828035615628⟩,
   ⟨780412,272499199/1681,961498848981303804802117/1997446790892⟩]

private def pack_R6970Height2308PrimaryExactSeed14_limit : ℚ := 2144407690914052679999336592689701272862926/21157612222520709203962183

def lossCap : ℕ := 182761896215167163

private theorem checked' : ExactRank.checked pack_R6970Height2308PrimaryExactSeed14_prepared pack_R6970Height2308PrimaryExactSeed14_limit pack_R6970Height2308PrimaryExactSeed14_first pack_R6970Height2308PrimaryExactSeed14_rest := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed14_fit : RankBill.frame plan price .near = pack_R6970Height2308PrimaryExactSeed14_prepared := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed14_payLimit : pack_R6970Height2308PrimaryExactSeed14_limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near pack_R6970Height2308PrimaryExactSeed14_prepared pack_R6970Height2308PrimaryExactSeed14_first pack_R6970Height2308PrimaryExactSeed14_rest pack_R6970Height2308PrimaryExactSeed14_limit lossCap pack_R6970Height2308PrimaryExactSeed14_fit checked' pack_R6970Height2308PrimaryExactSeed14_payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 184456777140281547 := by decide +kernel

end Research6970.Height2308.ExactPrimary.Seed14
end Pack_R6970Height2308PrimaryExactSeed14

section Pack_R6970Height2308PrimaryExactSeed15

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Research6970.Height2308.ExactPrimary.Seed15

open Research6970.ExactRank
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal13 (plan price)

private def pack_R6970Height2308PrimaryExactSeed15_prepared : Frame :=
  ⟨4996726784/25673,128717/46284,168911,787700,
    [(168911,213878840744),
    (134945,0),
    (585215/9,0),
    (628115/16,0),
    (242315/12,0),
    (899075/81,0),
    (1167180/121,0),
    (1167180/121,0),
    (86565/11,21926745620),
    (3174470/441,247254354),
    (3174470/441,2610),
    (3174470/441,0),
    (1527135/242,18575202323),
    (1527135/242,87820316937),
    (9435680/1681,8997146353),
    (9435680/1681,167921107547),
    (328690/63,113678866155),
    (6916105/1369,9044763005),
    (6916105/1369,304182964678),
    (6916105/1369,547916867398),
    (6916105/1369,111815963044)],
    [(787700,58316208740),
    (1220189/2,0),
    (1220189/2,0),
    (2843074/9,0),
    (3312647/16,0),
    (682085/6,0),
    (5276758/49,0),
    (215255/2,0),
    (4277124/49,0),
    (549021/8,0),
    (549021/8,0),
    (549021/8,0),
    (475107/8,0),
    (475107/8,0),
    (4959107/98,0),
    (4959107/98,33666115240),
    (31059664/675,32101995050),
    (27788632/625,0),
    (27788632/625,20404563480),
    (27788632/625,84639474710),
    (27788632/625,0)]⟩

private def pack_R6970Height2308PrimaryExactSeed15_first : Vertex := ⟨0,0,925077314434165/1188249132⟩

private def pack_R6970Height2308PrimaryExactSeed15_rest : List Vertex :=
  [
   ⟨72235493/98,274503711/1681,892287355524852585051205/1997446790892⟩,
   ⟨500637836/675,274503711/1681,202370217872391294765068453/449425527950700⟩,
   ⟨464523868/625,274503711/1681,563648383644261573079014517/1248404244307500⟩,
   ⟨787700,274503711/1681,970977727132151258002501/1997446790892⟩]

private def pack_R6970Height2308PrimaryExactSeed15_limit : ℚ := 46110916813480869991320400031489391224528/448896711715337869921875

def lossCap : ℕ := 182971170800505669

private theorem checked' : ExactRank.checked pack_R6970Height2308PrimaryExactSeed15_prepared pack_R6970Height2308PrimaryExactSeed15_limit pack_R6970Height2308PrimaryExactSeed15_first pack_R6970Height2308PrimaryExactSeed15_rest := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed15_fit : RankBill.frame plan price .near = pack_R6970Height2308PrimaryExactSeed15_prepared := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed15_payLimit : pack_R6970Height2308PrimaryExactSeed15_limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near pack_R6970Height2308PrimaryExactSeed15_prepared pack_R6970Height2308PrimaryExactSeed15_first pack_R6970Height2308PrimaryExactSeed15_rest pack_R6970Height2308PrimaryExactSeed15_limit lossCap pack_R6970Height2308PrimaryExactSeed15_fit checked' pack_R6970Height2308PrimaryExactSeed15_payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 184681351976390563 := by decide +kernel

end Research6970.Height2308.ExactPrimary.Seed15
end Pack_R6970Height2308PrimaryExactSeed15

section Pack_R6970Height2308PrimaryExactSeed16

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Research6970.Height2308.ExactPrimary.Seed16

open Research6970.ExactRank
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal14 (plan price)

private def pack_R6970Height2308PrimaryExactSeed16_prepared : Frame :=
  ⟨4996726784/25673,128717/46284,168614,786017,
    [(168614,212663123510),
    (134054,0),
    (581354/9,0),
    (311929/8,0),
    (60191/3,0),
    (893828/81,0),
    (1161834/121,0),
    (1161834/121,0),
    (85926/11,21122419266),
    (3157244/441,1204),
    (3157244/441,426150476),
    (3157244/441,0),
    (1515849/242,16369604182),
    (1515849/242,89698222546),
    (9368360/1681,11178481786),
    (9368360/1681,163756221526),
    (2284792/441,111085398474),
    (6866209/1369,11904910096),
    (6866209/1369,308000261074),
    (6866209/1369,547983167208),
    (6866209/1369,111947337772)],
    [(786017,57990312620),
    (606085,0),
    (606085,0),
    (2823868/9,0),
    (1645681/8,0),
    (339046/3,0),
    (107200,0),
    (106896,0),
    (4245840/49,0),
    (549021/8,0),
    (549021/8,0),
    (549021/8,0),
    (475107/8,0),
    (475107/8,0),
    (4959107/98,0),
    (4959107/98,32893759000),
    (30845032/675,30910207840),
    (27788632/625,0),
    (27788632/625,22511834520),
    (27788632/625,84639473520),
    (27788632/625,0)]⟩

private def pack_R6970Height2308PrimaryExactSeed16_first : Vertex := ⟨0,0,925077314434165/1188249132⟩

private def pack_R6970Height2308PrimaryExactSeed16_rest : List Vertex :=
  [
   ⟨72070559/98,274071774/1681,890069781059398097155141/1997446790892⟩,
   ⟨499716443/675,274071774/1681,201982518072696909349351589/449425527950700⟩,
   ⟨463471993/625,274071774/1681,562262399603352518143974517/1248404244307500⟩,
   ⟨786017,274071774/1681,968760152666696770106437/1997446790892⟩]

private def pack_R6970Height2308PrimaryExactSeed16_limit : ℚ := 428691487668301949452452442580488322313303/4189702642676486785937500

def lossCap : ℕ := 181869475047819481

private theorem checked' : ExactRank.checked pack_R6970Height2308PrimaryExactSeed16_prepared pack_R6970Height2308PrimaryExactSeed16_limit pack_R6970Height2308PrimaryExactSeed16_first pack_R6970Height2308PrimaryExactSeed16_rest := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed16_fit : RankBill.frame plan price .near = pack_R6970Height2308PrimaryExactSeed16_prepared := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed16_payLimit : pack_R6970Height2308PrimaryExactSeed16_limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near pack_R6970Height2308PrimaryExactSeed16_prepared pack_R6970Height2308PrimaryExactSeed16_first pack_R6970Height2308PrimaryExactSeed16_rest pack_R6970Height2308PrimaryExactSeed16_limit lossCap pack_R6970Height2308PrimaryExactSeed16_fit checked' pack_R6970Height2308PrimaryExactSeed16_payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 183576069269001263 := by decide +kernel

end Research6970.Height2308.ExactPrimary.Seed16
end Pack_R6970Height2308PrimaryExactSeed16

section Pack_R6970Height2308PrimaryExactSeed17

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Research6970.Height2308.ExactPrimary.Seed17

open Research6970.ExactRank
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal15 (plan price)

private def pack_R6970Height2308PrimaryExactSeed17_prepared : Frame :=
  ⟨4996726784/25673,128717/46284,166703,773936,
    [(166703,211184818780),
    (133172,0),
    (577532/9,0),
    (154911/4,0),
    (668046/25,0),
    (756374/49,0),
    (281450/27,0),
    (84960/11,21681657464),
    (84960/11,14448),
    (84960/11,0),
    (3140192/441,0),
    (3140192/441,0),
    (1512531/242,0),
    (1499577/242,45402422364),
    (1499577/242,55694155666),
    (1499577/242,0),
    (9340920/1681,178160185598),
    (6812896/1323,147778763567),
    (6812896/1323,0),
    (6816817/1369,286110606441),
    (6816817/1369,548173142540),
    (6816817/1369,112077452760)],
    [(773936,57587782540),
    (602116,0),
    (602116,0),
    (934952/3,0),
    (409431/2,0),
    (681716/5,0),
    (317467/3,0),
    (605088/7,0),
    (605088/7,0),
    (605088/7,0),
    (549021/8,0),
    (549021/8,0),
    (964947/16,0),
    (946157/16,0),
    (946157/16,0),
    (946157/16,0),
    (4946427/98,32968062260),
    (30617216/675,28414295720),
    (30617216/675,0),
    (27788632/625,24822390880),
    (27788632/625,84972133260),
    (27788632/625,0)]⟩

private def pack_R6970Height2308PrimaryExactSeed17_first : Vertex := ⟨0,0,925077314434165/1188249132⟩

private def pack_R6970Height2308PrimaryExactSeed17_rest : List Vertex :=
  [
   ⟨70899301/98,270886823/1681,874430748874947778819141/1997446790892⟩,
   ⟨491789584/675,270886823/1681,198536553230768117576200357/449425527950700⟩,
   ⟨455921368/625,270886823/1681,552362251767876114329574517/1248404244307500⟩,
   ⟨773936,270886823/1681,952919916129934524003397/1997446790892⟩]

private def pack_R6970Height2308PrimaryExactSeed17_limit : ℚ := 2825212454000757557345048719475557309962764/28280492838066285805078125

def lossCap : ℕ := 179398961643255858

private theorem checked' : ExactRank.checked pack_R6970Height2308PrimaryExactSeed17_prepared pack_R6970Height2308PrimaryExactSeed17_limit pack_R6970Height2308PrimaryExactSeed17_first pack_R6970Height2308PrimaryExactSeed17_rest := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed17_fit : RankBill.frame plan price .near = pack_R6970Height2308PrimaryExactSeed17_prepared := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed17_payLimit : pack_R6970Height2308PrimaryExactSeed17_limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near pack_R6970Height2308PrimaryExactSeed17_prepared pack_R6970Height2308PrimaryExactSeed17_first pack_R6970Height2308PrimaryExactSeed17_rest pack_R6970Height2308PrimaryExactSeed17_limit lossCap pack_R6970Height2308PrimaryExactSeed17_fit checked' pack_R6970Height2308PrimaryExactSeed17_payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 181080549111889726 := by decide +kernel

end Research6970.Height2308.ExactPrimary.Seed17
end Pack_R6970Height2308PrimaryExactSeed17

section Pack_R6970Height2308PrimaryExactSeed18

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Research6970.Height2308.ExactPrimary.Seed18

open Research6970.ExactRank
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal16 (plan price)

private def pack_R6970Height2308PrimaryExactSeed18_prepared : Frame :=
  ⟨4996726784/25673,128717/46284,166686,777168,
    [(166686,210565433594),
    (132299,0),
    (573749/9,0),
    (615473/16,0),
    (237709/12,0),
    (798275/64,0),
    (928255/121,9574841220),
    (928255/121,0),
    (3123314/441,0),
    (3123314/441,0),
    (767180/121,56797201963),
    (767180/121,53062767047),
    (767180/121,0),
    (9273020/1681,179033278762),
    (966176/189,110019232028),
    (966176/189,0),
    (182917/37,252093396884),
    (182917/37,623043380892),
    (182917/37,112200797438)],
    [(777168,57435897740),
    (1196375/2,0),
    (1196375/2,0),
    (2786038/9,0),
    (3249437/16,0),
    (132886,0),
    (601014/7,0),
    (2704783/36,0),
    (549021/8,0),
    (549021/8,0),
    (505197/8,0),
    (9134644/147,0),
    (9134644/147,0),
    (4946427/98,32787201640),
    (30396056/675,30466078250),
    (30396056/675,0),
    (27788632/625,14782810700),
    (27788632/625,93612737540),
    (27788632/625,0)]⟩

private def pack_R6970Height2308PrimaryExactSeed18_first : Vertex := ⟨0,0,925077314434165/1188249132⟩

private def pack_R6970Height2308PrimaryExactSeed18_rest : List Vertex :=
  [
   ⟨71216037/98,270926146/1681,879420291884757381526597/1997446790892⟩,
   ⟨494192344/675,270926146/1681,199773838650525645761769637/449425527950700⟩,
   ⟨457941368/625,270926146/1681,555480716149007116021734517/1248404244307500⟩,
   ⟨777168,270926146/1681,957909459139744126710853/1997446790892⟩]

private def pack_R6970Height2308PrimaryExactSeed18_limit : ℚ := 43790992071047497271758082588944337857159/436764368155463873437500

def lossCap : ℕ := 179184567184698326

private theorem checked' : ExactRank.checked pack_R6970Height2308PrimaryExactSeed18_prepared pack_R6970Height2308PrimaryExactSeed18_limit pack_R6970Height2308PrimaryExactSeed18_first pack_R6970Height2308PrimaryExactSeed18_rest := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed18_fit : RankBill.frame plan price .near = pack_R6970Height2308PrimaryExactSeed18_prepared := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed18_payLimit : pack_R6970Height2308PrimaryExactSeed18_limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near pack_R6970Height2308PrimaryExactSeed18_prepared pack_R6970Height2308PrimaryExactSeed18_first pack_R6970Height2308PrimaryExactSeed18_rest pack_R6970Height2308PrimaryExactSeed18_limit lossCap pack_R6970Height2308PrimaryExactSeed18_fit checked' pack_R6970Height2308PrimaryExactSeed18_payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 180872181084205940 := by decide +kernel

end Research6970.Height2308.ExactPrimary.Seed18
end Pack_R6970Height2308PrimaryExactSeed18
