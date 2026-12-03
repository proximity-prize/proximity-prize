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
  ⟨4371447808/22465,64369/23157,174542,813217,
    [(174542,226102134180),
    (584325/4,0),
    (70354,0),
    (342707/8,0),
    (780619/36,0),
    (319867/27,0),
    (1228848/121,0),
    (1228848/121,0),
    (1029250/121,13073405662),
    (163726/21,51272586),
    (163726/21,0),
    (163726/21,0),
    (1035578/147,32425335461),
    (1035578/147,90689788483),
    (21149017/3362,11600120024),
    (21149017/3362,188541532356),
    (2499488/441,115046503788),
    (807317/148,3743526336),
    (807317/148,267361738640),
    (807317/148,545498897882),
    (807317/148,106943606054)],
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

private def pack_R6970Height2308PrimaryExactSeed04_first : Vertex := ⟨0,0,404919913609009/520222005⟩

private def pack_R6970Height2308PrimaryExactSeed04_rest : List Vertex :=
  [
   ⟨636618853/841,565661187/3362,337012497256563841714283017/735448773130605⟩,
   ⟨112471859/147,565661187/3362,2843864737853378390662471/6121452332835⟩,
   ⟨2149808596/2809,565661187/3362,1141611673594298699320143289/2456451371847645⟩,
   ⟨813217,565661187/3362,439008093560762802186433/874493190405⟩]

private def pack_R6970Height2308PrimaryExactSeed04_limit : ℚ := 8945988557822806432651772457660533280581/81518701832336433451570

def lossCap : ℕ := 196879726970954937

private theorem checked' : ExactRank.checked pack_R6970Height2308PrimaryExactSeed04_prepared pack_R6970Height2308PrimaryExactSeed04_limit pack_R6970Height2308PrimaryExactSeed04_first pack_R6970Height2308PrimaryExactSeed04_rest := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed04_fit : RankBill.frame plan price .near = pack_R6970Height2308PrimaryExactSeed04_prepared := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed04_payLimit : pack_R6970Height2308PrimaryExactSeed04_limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near pack_R6970Height2308PrimaryExactSeed04_prepared pack_R6970Height2308PrimaryExactSeed04_first pack_R6970Height2308PrimaryExactSeed04_rest pack_R6970Height2308PrimaryExactSeed04_limit lossCap pack_R6970Height2308PrimaryExactSeed04_fit checked' pack_R6970Height2308PrimaryExactSeed04_payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 198644457313583585 := by decide +kernel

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
  ⟨4371447808/22465,64369/23157,174090,811643,
    [(174090,224861948362),
    (580545/4,0),
    (69898,0),
    (84281/2,0),
    (775543/36,0),
    (317959/27,0),
    (1223016/121,0),
    (1223016/121,0),
    (1021690/121,12338443150),
    (1140106/147,122571004),
    (1140106/147,0),
    (1140106/147,0),
    (146798/21,32729429319),
    (146798/21,89898714545),
    (21019417/3362,12592580996),
    (21019417/3362,186266350178),
    (2481056/441,116515487866),
    (29658293/5476,0),
    (29658293/5476,273142736082),
    (29658293/5476,545657615756),
    (29658293/5476,107418130830)],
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

private def pack_R6970Height2308PrimaryExactSeed05_first : Vertex := ⟨0,0,404919913609009/520222005⟩

private def pack_R6970Height2308PrimaryExactSeed05_rest : List Vertex :=
  [
   ⟨635584991/841,564271163/3362,336545457440811146291634697/735448773130605⟩,
   ⟨112240481/147,564271163/3362,567667020160914708235739/1224290466567⟩,
   ⟨2146337522/2809,564271163/3362,228007908508647391356782885/491290274369529⟩,
   ⟨811643,564271163/3362,87643629082186707594893/174898638081⟩]

private def pack_R6970Height2308PrimaryExactSeed05_limit : ℚ := 16025391727406011062330764274604966234745/146733663298205580212826

def lossCap : ℕ := 195545016980474069

private theorem checked' : ExactRank.checked pack_R6970Height2308PrimaryExactSeed05_prepared pack_R6970Height2308PrimaryExactSeed05_limit pack_R6970Height2308PrimaryExactSeed05_first pack_R6970Height2308PrimaryExactSeed05_rest := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed05_fit : RankBill.frame plan price .near = pack_R6970Height2308PrimaryExactSeed05_prepared := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed05_payLimit : pack_R6970Height2308PrimaryExactSeed05_limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near pack_R6970Height2308PrimaryExactSeed05_prepared pack_R6970Height2308PrimaryExactSeed05_first pack_R6970Height2308PrimaryExactSeed05_rest pack_R6970Height2308PrimaryExactSeed05_limit lossCap pack_R6970Height2308PrimaryExactSeed05_fit checked' pack_R6970Height2308PrimaryExactSeed05_payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 197306393728694502 := by decide +kernel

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
  ⟨4371447808/22465,64369/23157,173007,805383,
    [(173007,224046035010),
    (576835/4,0),
    (625054/9,0),
    (167449/4,0),
    (721492/25,0),
    (818023/49,0),
    (967517/100,8982989204),
    (967517/100,0),
    (3402722/441,561527064),
    (3402722/441,0),
    (3402722/441,0),
    (149571/22,63526568518),
    (149571/22,59616801384),
    (10062884/1681,18271666876),
    (10062884/1681,176074927202),
    (7388896/1323,118599571496),
    (29449791/5476,0),
    (29449791/5476,278540393946),
    (29449791/5476,545896951910),
    (29449791/5476,107883946858)],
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

private def pack_R6970Height2308PrimaryExactSeed06_first : Vertex := ⟨0,0,404919913609009/520222005⟩

private def pack_R6970Height2308PrimaryExactSeed06_rest : List Vertex :=
  [
   ⟨632137379/841,280761883/1681,334666572853932638289846793/735448773130605⟩,
   ⟨111320261/147,280761883/1681,2812401882740483190824263/6121452332835⟩,
   ⟨2129685876/2809,280761883/1681,1130267767515991994381249977/2456451371847645⟩,
   ⟨805383,280761883/1681,434513399973206345066689/874493190405⟩]

private def pack_R6970Height2308PrimaryExactSeed06_limit : ℚ := 8775986811804433332547304775826720547766773/81437183130504097018118430

def lossCap : ℕ := 194023098380610266

private theorem checked' : ExactRank.checked pack_R6970Height2308PrimaryExactSeed06_prepared pack_R6970Height2308PrimaryExactSeed06_limit pack_R6970Height2308PrimaryExactSeed06_first pack_R6970Height2308PrimaryExactSeed06_rest := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed06_fit : RankBill.frame plan price .near = pack_R6970Height2308PrimaryExactSeed06_prepared := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed06_payLimit : pack_R6970Height2308PrimaryExactSeed06_limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near pack_R6970Height2308PrimaryExactSeed06_prepared pack_R6970Height2308PrimaryExactSeed06_first pack_R6970Height2308PrimaryExactSeed06_rest pack_R6970Height2308PrimaryExactSeed06_limit lossCap pack_R6970Height2308PrimaryExactSeed06_fit checked' pack_R6970Height2308PrimaryExactSeed06_payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 195771366410750687 := by decide +kernel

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
  ⟨4371447808/22465,64369/23157,172047,800629,
    [(172047,222158754004),
    (573125/4,0),
    (621026/9,0),
    (669607/16,0),
    (721418/25,0),
    (255193/12,0),
    (859655/64,0),
    (1010838/121,32323105488),
    (1010838/121,0),
    (1010838/121,0),
    (1818007/242,0),
    (3114392/441,100887572424),
    (3114392/441,0),
    (9992076/1681,315236781809),
    (29241289/5476,0),
    (29241289/5476,277366347135),
    (29241289/5476,546136779644),
    (29241289/5476,108349413628)],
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

private def pack_R6970Height2308PrimaryExactSeed07_first : Vertex := ⟨0,0,404919913609009/520222005⟩

private def pack_R6970Height2308PrimaryExactSeed07_rest : List Vertex :=
  [
   ⟨34686338/49,279218931/1681,2581418220287921172389191/6121452332835⟩,
   ⟨628454297/841,279218931/1681,332685048369149195557855753/735448773130605⟩,
   ⟨2117264584/2809,279218931/1681,1123567970482969298249067961/2456451371847645⟩,
   ⟨800629,279218931/1681,431902274326943113095361/874493190405⟩]

private def pack_R6970Height2308PrimaryExactSeed07_limit : ℚ := 1705945866646824403341366079568201748937625971/15993050762661687697645931220

def lossCap : ℕ := 191933966483960458

private theorem checked' : ExactRank.checked pack_R6970Height2308PrimaryExactSeed07_prepared pack_R6970Height2308PrimaryExactSeed07_limit pack_R6970Height2308PrimaryExactSeed07_first pack_R6970Height2308PrimaryExactSeed07_rest := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed07_fit : RankBill.frame plan price .near = pack_R6970Height2308PrimaryExactSeed07_prepared := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed07_payLimit : pack_R6970Height2308PrimaryExactSeed07_limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near pack_R6970Height2308PrimaryExactSeed07_prepared pack_R6970Height2308PrimaryExactSeed07_first pack_R6970Height2308PrimaryExactSeed07_rest pack_R6970Height2308PrimaryExactSeed07_limit lossCap pack_R6970Height2308PrimaryExactSeed07_fit checked' pack_R6970Height2308PrimaryExactSeed07_payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 193667427927643945 := by decide +kernel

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
  ⟨4371447808/22465,64369/23157,171734,803499,
    [(171734,222257321566),
    (284725/2,0),
    (617036/9,0),
    (330467/8,0),
    (21129,0),
    (937076/81,0),
    (1205898/121,0),
    (1205898/121,0),
    (1003122/121,17019087078),
    (904436/121,418101080),
    (904436/121,0),
    (904436/121,0),
    (3054620/441,54319884606),
    (100537/15,57984935198),
    (9921936/1681,20325961200),
    (9921936/1681,171126056140),
    (2416984/441,117768293752),
    (14517377/2738,0),
    (14517377/2738,286546541274),
    (14517377/2738,546334859086),
    (14517377/2738,108810703472)],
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

private def pack_R6970Height2308PrimaryExactSeed08_first : Vertex := ⟨0,0,404919913609009/520222005⟩

private def pack_R6970Height2308PrimaryExactSeed08_rest : List Vertex :=
  [
   ⟨631180027/841,278762918/1681,66939130888733641789943093/147089754626121⟩,
   ⟨101949541/135,278762918/1681,6017286902175688535794511/13117397856075⟩,
   ⟨2126250309/2809,278762918/1681,1130202941914954105734704569/2456451371847645⟩,
   ⟨803499,278762918/1681,434040439411276703017153/874493190405⟩]

private def pack_R6970Height2308PrimaryExactSeed08_limit : ℚ := 83031217770894852365060332312362643804523501/778085195284306151441818605

def lossCap : ℕ := 191884494915001566

private theorem checked' : ExactRank.checked pack_R6970Height2308PrimaryExactSeed08_prepared pack_R6970Height2308PrimaryExactSeed08_limit pack_R6970Height2308PrimaryExactSeed08_first pack_R6970Height2308PrimaryExactSeed08_rest := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed08_fit : RankBill.frame plan price .near = pack_R6970Height2308PrimaryExactSeed08_prepared := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed08_payLimit : pack_R6970Height2308PrimaryExactSeed08_limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near pack_R6970Height2308PrimaryExactSeed08_prepared pack_R6970Height2308PrimaryExactSeed08_first pack_R6970Height2308PrimaryExactSeed08_rest pack_R6970Height2308PrimaryExactSeed08_limit lossCap pack_R6970Height2308PrimaryExactSeed08_fit checked' pack_R6970Height2308PrimaryExactSeed08_payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 193628334821343610 := by decide +kernel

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
  ⟨4371447808/22465,64369/23157,170383,797274,
    [(170383,219893938387),
    (565775/4,0),
    (613046/9,0),
    (164131/4,0),
    (712178/25,0),
    (251903/12,0),
    (848105/64,0),
    (997398/121,10268114819),
    (997398/121,0),
    (3350266/441,149351652),
    (3350266/441,0),
    (825164/121,122017617319),
    (825164/121,0),
    (9883632/1681,187848193319),
    (2399974/441,107535084221),
    (2399974/441,0),
    (28828219/5476,299808232997),
    (28828219/5476,546572204528),
    (28828219/5476,109271994246)],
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

private def pack_R6970Height2308PrimaryExactSeed09_first : Vertex := ⟨0,0,404919913609009/520222005⟩

private def pack_R6970Height2308PrimaryExactSeed09_rest : List Vertex :=
  [
   ⟨626200810/841,276530191/1681,66413357186034725028113717/147089754626121⟩,
   ⟨101154694/135,276530191/1681,5970733891076727961772879/13117397856075⟩,
   ⟨2109688179/2809,276530191/1681,1121469170298583255054167481/2456451371847645⟩,
   ⟨797274,276530191/1681,430707353855398239480001/874493190405⟩]

private def pack_R6970Height2308PrimaryExactSeed09_limit : ℚ := 109123413242196625976625895936794459031550263/1037446927045741535255758140

def lossCap : ℕ := 189238465429438402

private theorem checked' : ExactRank.checked pack_R6970Height2308PrimaryExactSeed09_prepared pack_R6970Height2308PrimaryExactSeed09_limit pack_R6970Height2308PrimaryExactSeed09_first pack_R6970Height2308PrimaryExactSeed09_rest := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed09_fit : RankBill.frame plan price .near = pack_R6970Height2308PrimaryExactSeed09_prepared := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed09_payLimit : pack_R6970Height2308PrimaryExactSeed09_limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near pack_R6970Height2308PrimaryExactSeed09_prepared pack_R6970Height2308PrimaryExactSeed09_first pack_R6970Height2308PrimaryExactSeed09_rest pack_R6970Height2308PrimaryExactSeed09_limit lossCap pack_R6970Height2308PrimaryExactSeed09_fit checked' pack_R6970Height2308PrimaryExactSeed09_payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 190968187411022284 := by decide +kernel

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
  ⟨4371447808/22465,64369/23157,169726,795308,
    [(169726,218794911867),
    (562135/4,0),
    (609094/9,0),
    (163039/4,0),
    (703012/25,0),
    (750821/36,0),
    (842385/64,0),
    (980385/121,2560507495),
    (980385/121,0),
    (3262862/441,0),
    (3262862/441,0),
    (818508/121,130871558245),
    (818508/121,0),
    (9811248/1681,184335129145),
    (2383126/441,111043226133),
    (2383126/441,0),
    (28623651/5476,299671951919),
    (28623651/5476,546807642152),
    (28623651/5476,109728410508)],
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

private def pack_R6970Height2308PrimaryExactSeed10_first : Vertex := ⟨0,0,404919913609009/520222005⟩

private def pack_R6970Height2308PrimaryExactSeed10_rest : List Vertex :=
  [
   ⟨624868556/841,275498158/1681,331511408173869956599439881/735448773130605⟩,
   ⟨168223964/225,275498158/1681,9933899684819770609695449/21862329760125⟩,
   ⟨2105080781/2809,275498158/1681,1119506912996197373144083897/2456451371847645⟩,
   ⟨795308,275498158/1681,429787049898389102340289/874493190405⟩]

private def pack_R6970Height2308PrimaryExactSeed10_limit : ℚ := 46474812170705310518853084471225354211521263/444620111591032086538182060

def lossCap : ℕ := 187951008699517641

private theorem checked' : ExactRank.checked pack_R6970Height2308PrimaryExactSeed10_prepared pack_R6970Height2308PrimaryExactSeed10_limit pack_R6970Height2308PrimaryExactSeed10_first pack_R6970Height2308PrimaryExactSeed10_rest := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed10_fit : RankBill.frame plan price .near = pack_R6970Height2308PrimaryExactSeed10_prepared := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed10_payLimit : pack_R6970Height2308PrimaryExactSeed10_limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near pack_R6970Height2308PrimaryExactSeed10_prepared pack_R6970Height2308PrimaryExactSeed10_first pack_R6970Height2308PrimaryExactSeed10_rest pack_R6970Height2308PrimaryExactSeed10_limit lossCap pack_R6970Height2308PrimaryExactSeed10_fit checked' pack_R6970Height2308PrimaryExactSeed10_payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 189676543314287739 := by decide +kernel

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
  ⟨4371447808/22465,64369/23157,170212,794829,
    [(170212,218893969358),
    (138590,0),
    (601010/9,0),
    (322765/8,0),
    (62165/3,0),
    (920540/81,0),
    (1189050/121,0),
    (1189050/121,0),
    (980970/121,18300104078),
    (3244940/441,42992912),
    (3244940/441,0),
    (3244940/441,0),
    (1573305/242,51656875134),
    (1573305/242,56433475174),
    (9711080/1681,31173473772),
    (9711080/1681,156160479836),
    (2366440/441,113874112014),
    (14210525/2738,0),
    (14210525/2738,300500955886),
    (14210525/2738,547040475302),
    (14210525/2738,110181173166)],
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

private def pack_R6970Height2308PrimaryExactSeed11_first : Vertex := ⟨0,0,404919913609009/520222005⟩

private def pack_R6970Height2308PrimaryExactSeed11_rest : List Vertex :=
  [
   ⟨624815261/841,276415292/1681,66232562887297601240837429/147089754626121⟩,
   ⟨504571871/675,276415292/1681,29766282152041917639094411/65586989280375⟩,
   ⟨2104641567/2809,276415292/1681,1118164791242696633985412537/2456451371847645⟩,
   ⟨794829,276415292/1681,429089645459402076924097/874493190405⟩]

private def pack_R6970Height2308PrimaryExactSeed11_limit : ℚ := 27124140130842078131571984478653689426256004/259361731761435383813939535

def lossCap : ℕ := 187935477859405518

private theorem checked' : ExactRank.checked pack_R6970Height2308PrimaryExactSeed11_prepared pack_R6970Height2308PrimaryExactSeed11_limit pack_R6970Height2308PrimaryExactSeed11_first pack_R6970Height2308PrimaryExactSeed11_rest := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed11_fit : RankBill.frame plan price .near = pack_R6970Height2308PrimaryExactSeed11_prepared := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed11_payLimit : pack_R6970Height2308PrimaryExactSeed11_limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near pack_R6970Height2308PrimaryExactSeed11_prepared pack_R6970Height2308PrimaryExactSeed11_first pack_R6970Height2308PrimaryExactSeed11_rest pack_R6970Height2308PrimaryExactSeed11_limit lossCap pack_R6970Height2308PrimaryExactSeed11_fit checked' pack_R6970Height2308PrimaryExactSeed11_payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 189660842450665284 := by decide +kernel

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
  ⟨4371447808/22465,64369/23157,168785,788464,
    [(168785,217876960358),
    (137663,0),
    (596993/9,0),
    (40219,0),
    (698538/25,0),
    (741139/36,0),
    (831055/64,0),
    (966995/121,237757630),
    (966995/121,0),
    (3227018/441,0),
    (1571413/242,69132413799),
    (1571413/242,55881816249),
    (1571413/242,0),
    (9641040/1681,186155583384),
    (2349754/441,112115870498),
    (2349754/441,0),
    (28218449/5476,305395189606),
    (28218449/5476,547273304238),
    (28218449/5476,110633409218)],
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

private def pack_R6970Height2308PrimaryExactSeed12_first : Vertex := ⟨0,0,404919913609009/520222005⟩

private def pack_R6970Height2308PrimaryExactSeed12_rest : List Vertex :=
  [
   ⟨619774180/841,274086545/1681,328524535389433325677765129/735448773130605⟩,
   ⟨20019952/27,274086545/1681,1181158326911605486746179/2623479571215⟩,
   ⟨2087668579/2809,274086545/1681,1109260576438158680669695417/2456451371847645⟩,
   ⟨788464,274086545/1681,85140029332524646887053/174898638081⟩]

private def pack_R6970Height2308PrimaryExactSeed12_limit : ℚ := 32062243289551796179314808016950015717395055/311234078113722460576727442

def lossCap : ℕ := 186240701184469154

private theorem checked' : ExactRank.checked pack_R6970Height2308PrimaryExactSeed12_prepared pack_R6970Height2308PrimaryExactSeed12_limit pack_R6970Height2308PrimaryExactSeed12_first pack_R6970Height2308PrimaryExactSeed12_rest := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed12_fit : RankBill.frame plan price .near = pack_R6970Height2308PrimaryExactSeed12_prepared := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed12_payLimit : pack_R6970Height2308PrimaryExactSeed12_limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near pack_R6970Height2308PrimaryExactSeed12_prepared pack_R6970Height2308PrimaryExactSeed12_first pack_R6970Height2308PrimaryExactSeed12_rest pack_R6970Height2308PrimaryExactSeed12_limit lossCap pack_R6970Height2308PrimaryExactSeed12_fit checked' pack_R6970Height2308PrimaryExactSeed12_payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 187952041806146266 := by decide +kernel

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
  ⟨4371447808/22465,64369/23157,169514,791117,
    [(169514,216342351534),
    (136754,0),
    (593054/9,0),
    (318379/8,0),
    (61366/3,0),
    (909728/81,0),
    (107094/11,0),
    (107094/11,0),
    (966486/121,18868886250),
    (458492/63,29496),
    (458492/63,13984576),
    (458492/63,0),
    (1550049/242,22676624864),
    (1550049/242,88852014616),
    (9572360/1681,30340053872),
    (9572360/1681,148253909004),
    (2333392/441,110862920960),
    (14009891/2738,3769281256),
    (14009891/2738,306579225562),
    (14009891/2738,547501533774),
    (14009891/2738,111077469696)],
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

private def pack_R6970Height2308PrimaryExactSeed13_first : Vertex := ⟨0,0,404919913609009/520222005⟩

private def pack_R6970Height2308PrimaryExactSeed13_rest : List Vertex :=
  [
   ⟨622311181/841,275380674/1681,329810692572751502039638537/735448773130605⟩,
   ⟨502508543/675,275380674/1681,29641653321895416741556363/65586989280375⟩,
   ⟨2096009555/2809,275380674/1681,1113466048423964714599853497/2456451371847645⟩,
   ⟨791117,275380674/1681,426981941986464514910401/874493190405⟩]

private def pack_R6970Height2308PrimaryExactSeed13_limit : ℚ := 16118848279209199870955047353897159433940329/155617039056861230288363721

def lossCap : ℕ := 185379011079079901

private theorem checked' : ExactRank.checked pack_R6970Height2308PrimaryExactSeed13_prepared pack_R6970Height2308PrimaryExactSeed13_limit pack_R6970Height2308PrimaryExactSeed13_first pack_R6970Height2308PrimaryExactSeed13_rest := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed13_fit : RankBill.frame plan price .near = pack_R6970Height2308PrimaryExactSeed13_prepared := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed13_payLimit : pack_R6970Height2308PrimaryExactSeed13_limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near pack_R6970Height2308PrimaryExactSeed13_prepared pack_R6970Height2308PrimaryExactSeed13_first pack_R6970Height2308PrimaryExactSeed13_rest pack_R6970Height2308PrimaryExactSeed13_limit lossCap pack_R6970Height2308PrimaryExactSeed13_fit checked' pack_R6970Height2308PrimaryExactSeed13_payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 187096457498717790 := by decide +kernel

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
  ⟨4371447808/22465,64369/23157,167759,780412,
    [(167759,214622643666),
    (135845,0),
    (589115/9,0),
    (632415/16,0),
    (731645/36,0),
    (819945/64,0),
    (964630/121,1835539524),
    (964630/121,0),
    (964630/121,0),
    (3191870/441,0),
    (3191870/441,0),
    (72036/11,66749213772),
    (72036/11,55580752386),
    (72036/11,0),
    (9503680/1681,183166463406),
    (2317030/441,140571891625),
    (2317030/441,0),
    (6966505/1369,283659104165),
    (6966505/1369,547867108674),
    (6966505/1369,111543556454)],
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

private def pack_R6970Height2308PrimaryExactSeed14_first : Vertex := ⟨0,0,404919913609009/520222005⟩

private def pack_R6970Height2308PrimaryExactSeed14_rest : List Vertex :=
  [
   ⟨613614104/841,272499199/1681,324872118265777786011312649/735448773130605⟩,
   ⟨165167212/225,272499199/1681,1081452952936966295468113/2429147751125⟩,
   ⟨2066976806/2809,272499199/1681,1096981822552055378590182841/2456451371847645⟩,
   ⟨780412,272499199/1681,420862154087604377561281/874493190405⟩]

private def pack_R6970Height2308PrimaryExactSeed14_limit : ℚ := 15769593807949969291132867861097209819676336/155617039056861230288363721

def lossCap : ℕ := 182743480478216581

private theorem checked' : ExactRank.checked pack_R6970Height2308PrimaryExactSeed14_prepared pack_R6970Height2308PrimaryExactSeed14_limit pack_R6970Height2308PrimaryExactSeed14_first pack_R6970Height2308PrimaryExactSeed14_rest := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed14_fit : RankBill.frame plan price .near = pack_R6970Height2308PrimaryExactSeed14_prepared := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed14_payLimit : pack_R6970Height2308PrimaryExactSeed14_limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near pack_R6970Height2308PrimaryExactSeed14_prepared pack_R6970Height2308PrimaryExactSeed14_first pack_R6970Height2308PrimaryExactSeed14_rest pack_R6970Height2308PrimaryExactSeed14_limit lossCap pack_R6970Height2308PrimaryExactSeed14_fit checked' pack_R6970Height2308PrimaryExactSeed14_payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 184438355493922663 := by decide +kernel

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
  ⟨4371447808/22465,64369/23157,168911,787700,
    [(168911,213877309819),
    (134945,0),
    (585215/9,0),
    (628115/16,0),
    (242315/12,0),
    (899075/81,0),
    (1167180/121,0),
    (1167180/121,0),
    (86565/11,21921391045),
    (3174470/441,247283654),
    (3174470/441,0),
    (3174470/441,0),
    (1527135/242,18559712558),
    (1527135/242,87814449612),
    (9435680/1681,8988689107),
    (9435680/1681,167917610393),
    (328690/63,113678836855),
    (6916105/1369,9042885325),
    (6916105/1369,304134979526),
    (6916105/1369,547865160334),
    (6916105/1369,111784685220)],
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

private def pack_R6970Height2308PrimaryExactSeed15_first : Vertex := ⟨0,0,404919913609009/520222005⟩

private def pack_R6970Height2308PrimaryExactSeed15_rest : List Vertex :=
  [
   ⟨72235493/98,274503711/1681,2733970875123081183763783/6121452332835⟩,
   ⟨500637836/675,274503711/1681,29526804567399789543616651/65586989280375⟩,
   ⟨464523868/625,274503711/1681,246717167825889938620186417/546558244003125⟩,
   ⟨787700,274503711/1681,85002239627198850494093/174898638081⟩]

private def pack_R6970Height2308PrimaryExactSeed15_limit : ℚ := 37676813923153734437021967254507156183804/366854971811914695703125

def lossCap : ℕ := 182952447880579502

private theorem checked' : ExactRank.checked pack_R6970Height2308PrimaryExactSeed15_prepared pack_R6970Height2308PrimaryExactSeed15_limit pack_R6970Height2308PrimaryExactSeed15_first pack_R6970Height2308PrimaryExactSeed15_rest := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed15_fit : RankBill.frame plan price .near = pack_R6970Height2308PrimaryExactSeed15_prepared := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed15_payLimit : pack_R6970Height2308PrimaryExactSeed15_limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near pack_R6970Height2308PrimaryExactSeed15_prepared pack_R6970Height2308PrimaryExactSeed15_first pack_R6970Height2308PrimaryExactSeed15_rest pack_R6970Height2308PrimaryExactSeed15_limit lossCap pack_R6970Height2308PrimaryExactSeed15_fit checked' pack_R6970Height2308PrimaryExactSeed15_payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 184662623195506296 := by decide +kernel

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
  ⟨4371447808/22465,64369/23157,168614,786017,
    [(168614,212661606050),
    (134054,0),
    (581354/9,0),
    (311929/8,0),
    (60191/3,0),
    (893828/81,0),
    (1161834/121,0),
    (1161834/121,0),
    (85926/11,21117072026),
    (3157244/441,1204),
    (3157244/441,426164928),
    (3157244/441,0),
    (1515849/242,16350896068),
    (1515849/242,89695801836),
    (9368360/1681,11169723710),
    (9368360/1681,163752854374),
    (2284792/441,111085087756),
    (6866209/1369,11902442784),
    (6866209/1369,307952946148),
    (6866209/1369,547931594968),
    (6866209/1369,111916059948)],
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

private def pack_R6970Height2308PrimaryExactSeed16_first : Vertex := ⟨0,0,404919913609009/520222005⟩

private def pack_R6970Height2308PrimaryExactSeed16_rest : List Vertex :=
  [
   ⟨72070559/98,274071774/1681,545435244190411369219547/1224290466567⟩,
   ⟨499716443/675,274071774/1681,29470237270409405998362763/65586989280375⟩,
   ⟨463471993/625,274071774/1681,246110502274905622757146417/546558244003125⟩,
   ⟨786017,274071774/1681,424040533254419347089601/874493190405⟩]

private def pack_R6970Height2308PrimaryExactSeed16_limit : ℚ := 262709967432007168026379773145235083847503/2567984802683402869921875

def lossCap : ℕ := 181850825796283970

private theorem checked' : ExactRank.checked pack_R6970Height2308PrimaryExactSeed16_prepared pack_R6970Height2308PrimaryExactSeed16_limit pack_R6970Height2308PrimaryExactSeed16_first pack_R6970Height2308PrimaryExactSeed16_rest := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed16_fit : RankBill.frame plan price .near = pack_R6970Height2308PrimaryExactSeed16_prepared := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed16_payLimit : pack_R6970Height2308PrimaryExactSeed16_limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near pack_R6970Height2308PrimaryExactSeed16_prepared pack_R6970Height2308PrimaryExactSeed16_first pack_R6970Height2308PrimaryExactSeed16_rest pack_R6970Height2308PrimaryExactSeed16_limit lossCap pack_R6970Height2308PrimaryExactSeed16_fit checked' pack_R6970Height2308PrimaryExactSeed16_payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 183557414156507652 := by decide +kernel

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
  ⟨4371447808/22465,64369/23157,166703,773936,
    [(166703,211183307644),
    (133172,0),
    (577532/9,0),
    (154911/4,0),
    (668046/25,0),
    (756374/49,0),
    (281450/27,0),
    (84960/11,21676382744),
    (84960/11,14448),
    (84960/11,0),
    (3140192/441,0),
    (3140192/441,0),
    (1512531/242,0),
    (1499577/242,45393790356),
    (1499577/242,55675164349),
    (1499577/242,0),
    (9340920/1681,178154863307),
    (6812896/1323,147769028539),
    (6812896/1323,0),
    (6816817/1369,286069471213),
    (6816817/1369,548121626444),
    (6816817/1369,112046523264)],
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

private def pack_R6970Height2308PrimaryExactSeed17_first : Vertex := ⟨0,0,404919913609009/520222005⟩

private def pack_R6970Height2308PrimaryExactSeed17_rest : List Vertex :=
  [
   ⟨70899301/98,270886823/1681,535851636792489690269147/1224290466567⟩,
   ⟨491789584/675,270886823/1681,28967454145977915686318219/65586989280375⟩,
   ⟨455921368/625,270886823/1681,241777062304344244862746417/546558244003125⟩,
   ⟨773936,270886823/1681,417107029301521142458561/874493190405⟩]

private def pack_R6970Height2308PrimaryExactSeed17_limit : ℚ := 2308457140167059849186367801535274266837402/23111863224150625829296875

def lossCap : ℕ := 179380827508447989

private theorem checked' : ExactRank.checked pack_R6970Height2308PrimaryExactSeed17_prepared pack_R6970Height2308PrimaryExactSeed17_limit pack_R6970Height2308PrimaryExactSeed17_first pack_R6970Height2308PrimaryExactSeed17_rest := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed17_fit : RankBill.frame plan price .near = pack_R6970Height2308PrimaryExactSeed17_prepared := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed17_payLimit : pack_R6970Height2308PrimaryExactSeed17_limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near pack_R6970Height2308PrimaryExactSeed17_prepared pack_R6970Height2308PrimaryExactSeed17_first pack_R6970Height2308PrimaryExactSeed17_rest pack_R6970Height2308PrimaryExactSeed17_limit lossCap pack_R6970Height2308PrimaryExactSeed17_fit checked' pack_R6970Height2308PrimaryExactSeed17_payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 181062408962113898 := by decide +kernel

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
  ⟨4371447808/22465,64369/23157,166686,777168,
    [(166686,210563943022),
    (132299,0),
    (573749/9,0),
    (615473/16,0),
    (237709/12,0),
    (798275/64,0),
    (928255/121,9569005490),
    (928255/121,12040),
    (3123314/441,0),
    (3123314/441,0),
    (767180/121,56789244893),
    (767180/121,53045723903),
    (767180/121,0),
    (9273020/1681,179026275886),
    (966176/189,110018782044),
    (966176/189,0),
    (182917/37,252052025260),
    (182917/37,622982750356),
    (182917/37,112168988794)],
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

private def pack_R6970Height2308PrimaryExactSeed18_first : Vertex := ⟨0,0,404919913609009/520222005⟩

private def pack_R6970Height2308PrimaryExactSeed18_rest : List Vertex :=
  [
   ⟨71216037/98,270926146/1681,2694546157264467847552327/6121452332835⟩,
   ⟨494192344/675,270926146/1681,29147980140204548875939979/65586989280375⟩,
   ⟨457941368/625,270926146/1681,243142059920595976666906417/546558244003125⟩,
   ⟨777168,270926146/1681,419291025487523913345217/874493190405⟩]

private def pack_R6970Height2308PrimaryExactSeed18_limit : ℚ := 2981770209846065984250762556078461011626/29744997714479569921875

def lossCap : ℕ := 179166355216762879

private theorem checked' : ExactRank.checked pack_R6970Height2308PrimaryExactSeed18_prepared pack_R6970Height2308PrimaryExactSeed18_limit pack_R6970Height2308PrimaryExactSeed18_first pack_R6970Height2308PrimaryExactSeed18_rest := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed18_fit : RankBill.frame plan price .near = pack_R6970Height2308PrimaryExactSeed18_prepared := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed18_payLimit : pack_R6970Height2308PrimaryExactSeed18_limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near pack_R6970Height2308PrimaryExactSeed18_prepared pack_R6970Height2308PrimaryExactSeed18_first pack_R6970Height2308PrimaryExactSeed18_rest pack_R6970Height2308PrimaryExactSeed18_limit lossCap pack_R6970Height2308PrimaryExactSeed18_fit checked' pack_R6970Height2308PrimaryExactSeed18_payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 180853963280086612 := by decide +kernel

end Research6970.Height2308.ExactPrimary.Seed18
end Pack_R6970Height2308PrimaryExactSeed18
