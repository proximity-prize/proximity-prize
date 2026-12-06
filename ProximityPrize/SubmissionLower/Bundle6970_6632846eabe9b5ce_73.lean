import ProximityPrize.SubmissionLower.R6970ExactPrimaryBill_73
import ProximityPrize.SubmissionLower.Bundle6970_6787940e8645d48e_73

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
  ⟨34982592512/179701,128696/46253,174542,813217,
    [(174542,226105529447),
    (584325/4,0),
    (70354,0),
    (342707/8,0),
    (780619/36,0),
    (319867/27,0),
    (1228848/121,0),
    (1228848/121,0),
    (1029250/121,13086351705),
    (163726/21,51255652),
    (163726/21,0),
    (163726/21,0),
    (1035578/147,32469465465),
    (1035578/147,90698086143),
    (21149017/3362,11616763484),
    (21149017/3362,188540315770),
    (2499488/441,115050694953),
    (807317/148,3745100832),
    (807317/148,267445851849),
    (807317/148,545601760858),
    (807317/148,107009595014)],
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

private def pack_R6970Height2308PrimaryExactSeed04_first : Vertex := ⟨0,0,6472222532630040/8311710353⟩

private def pack_R6970Height2308PrimaryExactSeed04_rest : List Vertex :=
  [
   ⟨636618853/841,565661187/3362,5386793291123893444050501208/11750439471953513⟩,
   ⟨112471859/147,565661187/3362,136368635722164044019071864/293411687171253⟩,
   ⟨2149808596/2809,565661187/3362,18247471991238492493198515928/39247306155430937⟩,
   ⟨813217,565661187/3362,7017086524663434653856664/13971985103393⟩]

private def pack_R6970Height2308PrimaryExactSeed04_limit : ℚ := 23163337388884718226216727141860713211391289/210995868491256978381678804

def lossCap : ℕ := 196919982238994169

private theorem checked' : ExactRank.checked pack_R6970Height2308PrimaryExactSeed04_prepared pack_R6970Height2308PrimaryExactSeed04_limit pack_R6970Height2308PrimaryExactSeed04_first pack_R6970Height2308PrimaryExactSeed04_rest := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed04_fit : RankBill.frame plan price .near = pack_R6970Height2308PrimaryExactSeed04_prepared := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed04_payLimit : pack_R6970Height2308PrimaryExactSeed04_limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near pack_R6970Height2308PrimaryExactSeed04_prepared pack_R6970Height2308PrimaryExactSeed04_first pack_R6970Height2308PrimaryExactSeed04_rest pack_R6970Height2308PrimaryExactSeed04_limit lossCap pack_R6970Height2308PrimaryExactSeed04_fit checked' pack_R6970Height2308PrimaryExactSeed04_payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 198684724453091434 := by decide +kernel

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
  ⟨34982592512/179701,128696/46253,174090,811643,
    [(174090,224865325398),
    (580545/4,0),
    (69898,0),
    (84281/2,0),
    (775543/36,0),
    (317959/27,0),
    (1223016/121,0),
    (1223016/121,0),
    (1021690/121,12351382882),
    (1140106/147,122554286),
    (1140106/147,0),
    (1140106/147,0),
    (146798/21,32764336503),
    (146798/21,89915984239),
    (21019417/3362,12605724188),
    (21019417/3362,186268487238),
    (2481056/441,116518739517),
    (29658293/5476,0),
    (29658293/5476,273230459155),
    (29658293/5476,545760849596),
    (29658293/5476,107483605626)],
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

private def pack_R6970Height2308PrimaryExactSeed05_first : Vertex := ⟨0,0,6472222532630040/8311710353⟩

private def pack_R6970Height2308PrimaryExactSeed05_rest : List Vertex :=
  [
   ⟨635584991/841,564271163/3362,5379328146754873015256563288/11750439471953513⟩,
   ⟨112240481/147,564271163/3362,136103479278417904836344696/293411687171253⟩,
   ⟨2146337522/2809,564271163/3362,18222343115996279265326653144/39247306155430937⟩,
   ⟨811643,564271163/3362,7004460027342189930869656/13971985103393⟩]

private def pack_R6970Height2308PrimaryExactSeed05_limit : ℚ := 37083684446125270784709530854601350211359303/339428136268543834787918076

def lossCap : ℕ := 195585089835767500

private theorem checked' : ExactRank.checked pack_R6970Height2308PrimaryExactSeed05_prepared pack_R6970Height2308PrimaryExactSeed05_limit pack_R6970Height2308PrimaryExactSeed05_first pack_R6970Height2308PrimaryExactSeed05_rest := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed05_fit : RankBill.frame plan price .near = pack_R6970Height2308PrimaryExactSeed05_prepared := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed05_payLimit : pack_R6970Height2308PrimaryExactSeed05_limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near pack_R6970Height2308PrimaryExactSeed05_prepared pack_R6970Height2308PrimaryExactSeed05_first pack_R6970Height2308PrimaryExactSeed05_rest pack_R6970Height2308PrimaryExactSeed05_limit lossCap pack_R6970Height2308PrimaryExactSeed05_fit checked' pack_R6970Height2308PrimaryExactSeed05_payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 197346478455922646 := by decide +kernel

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
  ⟨34982592512/179701,128696/46253,173007,805383,
    [(173007,224049377475),
    (576835/4,0),
    (625054/9,0),
    (167449/4,0),
    (721492/25,0),
    (818023/49,0),
    (967517/100,8996202257),
    (967517/100,0),
    (3402722/441,561461040),
    (3402722/441,0),
    (3402722/441,0),
    (149571/22,63544147408),
    (149571/22,59655326388),
    (10062884/1681,18286698260),
    (10062884/1681,176073067606),
    (7388896/1323,118600924988),
    (29449791/5476,0),
    (29449791/5476,278628681302),
    (29449791/5476,546000556614),
    (29449791/5476,107949438310)],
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

private def pack_R6970Height2308PrimaryExactSeed06_first : Vertex := ⟨0,0,6472222532630040/8311710353⟩

private def pack_R6970Height2308PrimaryExactSeed06_rest : List Vertex :=
  [
   ⟨632137379/841,280761883/1681,5349296136162434741579890264/11750439471953513⟩,
   ⟨111320261/147,280761883/1681,134859932945073375740230520/293411687171253⟩,
   ⟨2129685876/2809,280761883/1681,18066151483378388965513879256/39247306155430937⟩,
   ⟨805383,280761883/1681,6945243535278164735816600/13971985103393⟩]

private def pack_R6970Height2308PrimaryExactSeed06_limit : ℚ := 1262397927404056556857288325682731413960031981/11710270701264762300183173622

def lossCap : ℕ := 194062629182861221

private theorem checked' : ExactRank.checked pack_R6970Height2308PrimaryExactSeed06_prepared pack_R6970Height2308PrimaryExactSeed06_limit pack_R6970Height2308PrimaryExactSeed06_first pack_R6970Height2308PrimaryExactSeed06_rest := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed06_fit : RankBill.frame plan price .near = pack_R6970Height2308PrimaryExactSeed06_prepared := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed06_payLimit : pack_R6970Height2308PrimaryExactSeed06_limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near pack_R6970Height2308PrimaryExactSeed06_prepared pack_R6970Height2308PrimaryExactSeed06_first pack_R6970Height2308PrimaryExactSeed06_rest pack_R6970Height2308PrimaryExactSeed06_limit lossCap pack_R6970Height2308PrimaryExactSeed06_fit checked' pack_R6970Height2308PrimaryExactSeed06_payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 195810909183178809 := by decide +kernel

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
  ⟨34982592512/179701,128696/46253,172047,800629,
    [(172047,222162077980),
    (573125/4,0),
    (621026/9,0),
    (669607/16,0),
    (721418/25,0),
    (255193/12,0),
    (859655/64,0),
    (1010838/121,32333973586),
    (1010838/121,0),
    (1010838/121,0),
    (1818007/242,0),
    (3114392/441,100940935274),
    (3114392/441,0),
    (9992076/1681,315253857921),
    (29241289/5476,0),
    (29241289/5476,277458065891),
    (29241289/5476,546240137236),
    (29241289/5476,108414739244)],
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

private def pack_R6970Height2308PrimaryExactSeed07_first : Vertex := ⟨0,0,6472222532630040/8311710353⟩

private def pack_R6970Height2308PrimaryExactSeed07_rest : List Vertex :=
  [
   ⟨34686338/49,279218931/1681,41261278035175671312525608/97803895723751⟩,
   ⟨628454297/841,279218931/1681,5317623533847325052131688024/11750439471953513⟩,
   ⟨2117264584/2809,279218931/1681,17959062215166762181926444760/39247306155430937⟩,
   ⟨800629,279218931/1681,6903507415021282123969432/13971985103393⟩]

private def pack_R6970Height2308PrimaryExactSeed07_limit : ℚ := 27266014795610703943489345240841048331302503443/255524765047318010842268043332

def lossCap : ℕ := 191972758491194791

private theorem checked' : ExactRank.checked pack_R6970Height2308PrimaryExactSeed07_prepared pack_R6970Height2308PrimaryExactSeed07_limit pack_R6970Height2308PrimaryExactSeed07_first pack_R6970Height2308PrimaryExactSeed07_rest := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed07_fit : RankBill.frame plan price .near = pack_R6970Height2308PrimaryExactSeed07_prepared := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed07_payLimit : pack_R6970Height2308PrimaryExactSeed07_limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near pack_R6970Height2308PrimaryExactSeed07_prepared pack_R6970Height2308PrimaryExactSeed07_first pack_R6970Height2308PrimaryExactSeed07_rest pack_R6970Height2308PrimaryExactSeed07_limit lossCap pack_R6970Height2308PrimaryExactSeed07_fit checked' pack_R6970Height2308PrimaryExactSeed07_payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 193706229939270034 := by decide +kernel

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
  ⟨34982592512/179701,128696/46253,171734,803499,
    [(171734,222260602702),
    (284725/2,0),
    (617036/9,0),
    (330467/8,0),
    (21129,0),
    (937076/81,0),
    (1205898/121,0),
    (1205898/121,0),
    (1003122/121,17031085742),
    (904436/121,418036744),
    (904436/121,0),
    (904436/121,0),
    (3054620/441,54338131904),
    (100537/15,58023818268),
    (9921936/1681,20334660192),
    (9921936/1681,171129886584),
    (2416984/441,117769435716),
    (14517377/2738,0),
    (14517377/2738,286637682778),
    (14517377/2738,546438452718),
    (14517377/2738,108876045744)],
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

private def pack_R6970Height2308PrimaryExactSeed08_first : Vertex := ⟨0,0,6472222532630040/8311710353⟩

private def pack_R6970Height2308PrimaryExactSeed08_rest : List Vertex :=
  [
   ⟨631180027/841,278762918/1681,5349760975044547555695083096/11750439471953513⟩,
   ⟨101949541/135,278762918/1681,865620500169707802543224104/1886217988958055⟩,
   ⟨2126250309/2809,278762918/1681,18065115313753800451233275608/39247306155430937⟩,
   ⟨803499,278762918/1681,6937683753956378300248984/13971985103393⟩]

private def pack_R6970Height2308PrimaryExactSeed08_limit : ℚ := 3981263425899841891155882191556114243390532970/37294955101873829139699018939

def lossCap : ℕ := 191923733508222668

private theorem checked' : ExactRank.checked pack_R6970Height2308PrimaryExactSeed08_prepared pack_R6970Height2308PrimaryExactSeed08_limit pack_R6970Height2308PrimaryExactSeed08_first pack_R6970Height2308PrimaryExactSeed08_rest := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed08_fit : RankBill.frame plan price .near = pack_R6970Height2308PrimaryExactSeed08_prepared := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed08_payLimit : pack_R6970Height2308PrimaryExactSeed08_limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near pack_R6970Height2308PrimaryExactSeed08_prepared pack_R6970Height2308PrimaryExactSeed08_first pack_R6970Height2308PrimaryExactSeed08_rest pack_R6970Height2308PrimaryExactSeed08_limit lossCap pack_R6970Height2308PrimaryExactSeed08_fit checked' pack_R6970Height2308PrimaryExactSeed08_payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 193667585291014370 := by decide +kernel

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
  ⟨34982592512/179701,128696/46253,170383,797274,
    [(170383,219897216368),
    (565775/4,0),
    (613046/9,0),
    (164131/4,0),
    (712178/25,0),
    (251903/12,0),
    (848105/64,0),
    (997398/121,10280933074),
    (997398/121,0),
    (3350266/441,149319904),
    (3350266/441,0),
    (825164/121,122068114911),
    (825164/121,0),
    (9883632/1681,187865969801),
    (2399974/441,107539640059),
    (2399974/441,0),
    (28828219/5476,299897441101),
    (28828219/5476,546676247704),
    (28828219/5476,109336474026)],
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

private def pack_R6970Height2308PrimaryExactSeed09_first : Vertex := ⟨0,0,6472222532630040/8311710353⟩

private def pack_R6970Height2308PrimaryExactSeed09_rest : List Vertex :=
  [
   ⟨626200810/841,276530191/1681,5307741253559386498440969816/11750439471953513⟩,
   ⟨101154694/135,276530191/1681,858923588188110635114132776/1886217988958055⟩,
   ⟨2109688179/2809,276530191/1681,17925515083102833680910769880/39247306155430937⟩,
   ⟨797274,276530191/1681,6884407857491686281573272/13971985103393⟩]

private def pack_R6970Height2308PrimaryExactSeed09_limit : ℚ := 47091207089067285394059147482869160455607005301/447539461222485949676388227268

def lossCap : ℕ := 189277165993817453

private theorem checked' : ExactRank.checked pack_R6970Height2308PrimaryExactSeed09_prepared pack_R6970Height2308PrimaryExactSeed09_limit pack_R6970Height2308PrimaryExactSeed09_first pack_R6970Height2308PrimaryExactSeed09_rest := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed09_fit : RankBill.frame plan price .near = pack_R6970Height2308PrimaryExactSeed09_prepared := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed09_payLimit : pack_R6970Height2308PrimaryExactSeed09_limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near pack_R6970Height2308PrimaryExactSeed09_prepared pack_R6970Height2308PrimaryExactSeed09_first pack_R6970Height2308PrimaryExactSeed09_rest pack_R6970Height2308PrimaryExactSeed09_limit lossCap pack_R6970Height2308PrimaryExactSeed09_fit checked' pack_R6970Height2308PrimaryExactSeed09_payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 191006899441353469 := by decide +kernel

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
  ⟨34982592512/179701,128696/46253,169726,795308,
    [(169726,218798154729),
    (562135/4,0),
    (609094/9,0),
    (163039/4,0),
    (703012/25,0),
    (750821/36,0),
    (842385/64,0),
    (980385/121,2574105583),
    (980385/121,0),
    (3262862/441,0),
    (3262862/441,0),
    (818508/121,130921407379),
    (818508/121,0),
    (9811248/1681,184352471485),
    (2383126/441,111045881520),
    (2383126/441,0),
    (28623651/5476,299764175556),
    (28623651/5476,546911224712),
    (28623651/5476,109793603600)],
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

private def pack_R6970Height2308PrimaryExactSeed10_first : Vertex := ⟨0,0,6472222532630040/8311710353⟩

private def pack_R6970Height2308PrimaryExactSeed10_rest : List Vertex :=
  [
   ⟨624868556/841,275498158/1681,5298864119340181326675131992/11750439471953513⟩,
   ⟨168223964/225,275498158/1681,1429047235673644068377401496/3143696648263425⟩,
   ⟨2105080781/2809,275498158/1681,17894150446604193485040770776/39247306155430937⟩,
   ⟨795308,275498158/1681,6869697758543523254498200/13971985103393⟩]

private def pack_R6970Height2308PrimaryExactSeed10_limit : ℚ := 26528813248706144795267449821591278552384883/253707177563767545168020537

def lossCap : ℕ := 187989481054307511

private theorem checked' : ExactRank.checked pack_R6970Height2308PrimaryExactSeed10_prepared pack_R6970Height2308PrimaryExactSeed10_limit pack_R6970Height2308PrimaryExactSeed10_first pack_R6970Height2308PrimaryExactSeed10_rest := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed10_fit : RankBill.frame plan price .near = pack_R6970Height2308PrimaryExactSeed10_prepared := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed10_payLimit : pack_R6970Height2308PrimaryExactSeed10_limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near pack_R6970Height2308PrimaryExactSeed10_prepared pack_R6970Height2308PrimaryExactSeed10_first pack_R6970Height2308PrimaryExactSeed10_rest pack_R6970Height2308PrimaryExactSeed10_limit lossCap pack_R6970Height2308PrimaryExactSeed10_fit checked' pack_R6970Height2308PrimaryExactSeed10_payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 189715027136226206 := by decide +kernel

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
  ⟨34982592512/179701,128696/46253,170212,794829,
    [(170212,218897169578),
    (138590,0),
    (601010/9,0),
    (322765/8,0),
    (62165/3,0),
    (920540/81,0),
    (1189050/121,0),
    (1189050/121,0),
    (980970/121,18311652698),
    (3244940/441,42992912),
    (3244940/441,2216),
    (3244940/441,0),
    (1573305/242,51674775598),
    (1573305/242,56470331814),
    (9711080/1681,31193999436),
    (9711080/1681,156154347432),
    (2366440/441,113875163294),
    (14210525/2738,0),
    (14210525/2738,300595723578),
    (14210525/2738,547144293902),
    (14210525/2738,110245852094)],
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

private def pack_R6970Height2308PrimaryExactSeed11_first : Vertex := ⟨0,0,6472222532630040/8311710353⟩

private def pack_R6970Height2308PrimaryExactSeed11_rest : List Vertex :=
  [
   ⟨624815261/841,276415292/1681,5293292212003975517331865176/11750439471953513⟩,
   ⟨504571871/675,276415292/1681,4282046786788040961996966344/9431089944790275⟩,
   ⟨2104641567/2809,276415292/1681,17872698030101890076089638616/39247306155430937⟩,
   ⟨794829,276415292/1681,6858550475924281605092248/13971985103393⟩]

private def pack_R6970Height2308PrimaryExactSeed11_limit : ℚ := 11705183380256100686137666524928280570790537877/111884865305621487419097056817

def lossCap : ℕ := 187973998556295661

private theorem checked' : ExactRank.checked pack_R6970Height2308PrimaryExactSeed11_prepared pack_R6970Height2308PrimaryExactSeed11_limit pack_R6970Height2308PrimaryExactSeed11_first pack_R6970Height2308PrimaryExactSeed11_rest := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed11_fit : RankBill.frame plan price .near = pack_R6970Height2308PrimaryExactSeed11_prepared := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed11_payLimit : pack_R6970Height2308PrimaryExactSeed11_limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near pack_R6970Height2308PrimaryExactSeed11_prepared pack_R6970Height2308PrimaryExactSeed11_first pack_R6970Height2308PrimaryExactSeed11_rest pack_R6970Height2308PrimaryExactSeed11_limit lossCap pack_R6970Height2308PrimaryExactSeed11_fit checked' pack_R6970Height2308PrimaryExactSeed11_payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 189699375025353446 := by decide +kernel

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
  ⟨34982592512/179701,128696/46253,168785,788464,
    [(168785,217880125563),
    (137663,0),
    (596993/9,0),
    (40219,0),
    (698538/25,0),
    (741139/36,0),
    (831055/64,0),
    (966995/121,251234539),
    (966995/121,0),
    (3227018/441,0),
    (1571413/242,69148125419),
    (1571413/242,55918044499),
    (1571413/242,0),
    (9641040/1681,186170334002),
    (2349754/441,112117980536),
    (2349754/441,0),
    (28218449/5476,305490276302),
    (28218449/5476,547377358878),
    (28218449/5476,110698104802)],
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

private def pack_R6970Height2308PrimaryExactSeed12_first : Vertex := ⟨0,0,6472222532630040/8311710353⟩

private def pack_R6970Height2308PrimaryExactSeed12_rest : List Vertex :=
  [
   ⟨619774180/841,274086545/1681,5251122072954302502642990680/11750439471953513⟩,
   ⟨20019952/27,274086545/1681,169916256004205881881309448/377243597791611⟩,
   ⟨2087668579/2809,274086545/1681,17730373442846908881704967896/39247306155430937⟩,
   ⟨788464,274086545/1681,6804372872638369330754456/13971985103393⟩]

private def pack_R6970Height2308PrimaryExactSeed12_limit : ℚ := 23060290050437522664887106171847951168772251271/223769730611242974838194113634

def lossCap : ℕ := 186278612016554632

private theorem checked' : ExactRank.checked pack_R6970Height2308PrimaryExactSeed12_prepared pack_R6970Height2308PrimaryExactSeed12_limit pack_R6970Height2308PrimaryExactSeed12_first pack_R6970Height2308PrimaryExactSeed12_rest := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed12_fit : RankBill.frame plan price .near = pack_R6970Height2308PrimaryExactSeed12_prepared := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed12_payLimit : pack_R6970Height2308PrimaryExactSeed12_limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near pack_R6970Height2308PrimaryExactSeed12_prepared pack_R6970Height2308PrimaryExactSeed12_first pack_R6970Height2308PrimaryExactSeed12_rest pack_R6970Height2308PrimaryExactSeed12_limit lossCap pack_R6970Height2308PrimaryExactSeed12_fit checked' pack_R6970Height2308PrimaryExactSeed12_payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 187989964323707630 := by decide +kernel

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
  ⟨34982592512/179701,128696/46253,169514,791117,
    [(169514,216345504928),
    (136754,0),
    (593054/9,0),
    (318379/8,0),
    (61366/3,0),
    (909728/81,0),
    (107094/11,0),
    (107094/11,0),
    (966486/121,18880212880),
    (458492/63,44548),
    (458492/63,13969524),
    (458492/63,0),
    (1550049/242,22708271694),
    (1550049/242,88863868066),
    (9572360/1681,30373078204),
    (9572360/1681,148246081720),
    (2333392/441,110864245536),
    (14009891/2738,3770866008),
    (14009891/2738,306674611986),
    (14009891/2738,547605689630),
    (14009891/2738,111141651116)],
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

private def pack_R6970Height2308PrimaryExactSeed13_first : Vertex := ⟨0,0,6472222532630040/8311710353⟩

private def pack_R6970Height2308PrimaryExactSeed13_rest : List Vertex :=
  [
   ⟨622311181/841,275380674/1681,5271679954168881684834762328/11750439471953513⟩,
   ⟨502508543/675,275380674/1681,4264118229941603685423466952/9431089944790275⟩,
   ⟨2096009555/2809,275380674/1681,17797593526563576218764828376/39247306155430937⟩,
   ⟨791117,275380674/1681,6824861034078286624715672/13971985103393⟩]

private def pack_R6970Height2308PrimaryExactSeed13_limit : ℚ := 1288139036127591811333554195654180266963176456/12431651700624609713233006313

def lossCap : ℕ := 185417254226986637

private theorem checked' : ExactRank.checked pack_R6970Height2308PrimaryExactSeed13_prepared pack_R6970Height2308PrimaryExactSeed13_limit pack_R6970Height2308PrimaryExactSeed13_first pack_R6970Height2308PrimaryExactSeed13_rest := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed13_fit : RankBill.frame plan price .near = pack_R6970Height2308PrimaryExactSeed13_prepared := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed13_payLimit : pack_R6970Height2308PrimaryExactSeed13_limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near pack_R6970Height2308PrimaryExactSeed13_prepared pack_R6970Height2308PrimaryExactSeed13_first pack_R6970Height2308PrimaryExactSeed13_rest pack_R6970Height2308PrimaryExactSeed13_limit lossCap pack_R6970Height2308PrimaryExactSeed13_fit checked' pack_R6970Height2308PrimaryExactSeed13_payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 187134712521535210 := by decide +kernel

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
  ⟨34982592512/179701,128696/46253,167759,780412,
    [(167759,214625777016),
    (135845,0),
    (589115/9,0),
    (632415/16,0),
    (731645/36,0),
    (819945/64,0),
    (964630/121,1848681774),
    (964630/121,0),
    (964630/121,0),
    (3191870/441,0),
    (3191870/441,0),
    (72036/11,66764925072),
    (72036/11,55615887486),
    (72036/11,0),
    (9503680/1681,183181848006),
    (2317030/441,140588016400),
    (2317030/441,0),
    (6966505/1369,283743294134),
    (6966505/1369,547970612946),
    (6966505/1369,111608102858)],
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

private def pack_R6970Height2308PrimaryExactSeed14_first : Vertex := ⟨0,0,6472222532630040/8311710353⟩

private def pack_R6970Height2308PrimaryExactSeed14_rest : List Vertex :=
  [
   ⟨613614104/841,272499199/1681,5192741994416397709185203800/11750439471953513⟩,
   ⟨165167212/225,272499199/1681,1400157704169869639629346968/3143696648263425⟩,
   ⟨2066976806/2809,272499199/1681,17534110367751897004087566040/39247306155430937⟩,
   ⟨780412,272499199/1681,6727042606972349985452952/13971985103393⟩]

private def pack_R6970Height2308PrimaryExactSeed14_limit : ℚ := 11342047486940742060875758144566414760996667999/111884865305621487419097056817

def lossCap : ℕ := 182780808964375726

private theorem checked' : ExactRank.checked pack_R6970Height2308PrimaryExactSeed14_prepared pack_R6970Height2308PrimaryExactSeed14_limit pack_R6970Height2308PrimaryExactSeed14_first pack_R6970Height2308PrimaryExactSeed14_rest := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed14_fit : RankBill.frame plan price .near = pack_R6970Height2308PrimaryExactSeed14_prepared := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed14_payLimit : pack_R6970Height2308PrimaryExactSeed14_limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near pack_R6970Height2308PrimaryExactSeed14_prepared pack_R6970Height2308PrimaryExactSeed14_first pack_R6970Height2308PrimaryExactSeed14_rest pack_R6970Height2308PrimaryExactSeed14_limit lossCap pack_R6970Height2308PrimaryExactSeed14_fit checked' pack_R6970Height2308PrimaryExactSeed14_payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 184475695958034538 := by decide +kernel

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
  ⟨34982592512/179701,128696/46253,168911,787700,
    [(168911,213880408294),
    (134945,0),
    (585215/9,0),
    (628115/16,0),
    (242315/12,0),
    (899075/81,0),
    (1167180/121,0),
    (1167180/121,0),
    (86565/11,21932224720),
    (3174470/441,247254354),
    (3174470/441,2610),
    (3174470/441,0),
    (1527135/242,18591097573),
    (1527135/242,87826323437),
    (9435680/1681,9005895131),
    (9435680/1681,167924679419),
    (328690/63,113678822205),
    (6916105/1369,9046688585),
    (6916105/1369,304232438086),
    (6916105/1369,547969496086),
    (6916105/1369,111848534968)],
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

private def pack_R6970Height2308PrimaryExactSeed15_first : Vertex := ⟨0,0,6472222532630040/8311710353⟩

private def pack_R6970Height2308PrimaryExactSeed15_rest : List Vertex :=
  [
   ⟨72235493/98,274503711/1681,43699673122297832467441960/97803895723751⟩,
   ⟨500637836/675,274503711/1681,4247596591880033692816591304/9431089944790275⟩,
   ⟨464523868/625,274503711/1681,3943516621099744893740758552/8732490689620625⟩,
   ⟨787700,274503711/1681,6793360748959319632245656/13971985103393⟩]

private def pack_R6970Height2308PrimaryExactSeed15_limit : ℚ := 9032840312190293871039108692821021512260536/87919933353990318374609375

def lossCap : ℕ := 182990397781005885

private theorem checked' : ExactRank.checked pack_R6970Height2308PrimaryExactSeed15_prepared pack_R6970Height2308PrimaryExactSeed15_limit pack_R6970Height2308PrimaryExactSeed15_first pack_R6970Height2308PrimaryExactSeed15_rest := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed15_fit : RankBill.frame plan price .near = pack_R6970Height2308PrimaryExactSeed15_prepared := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed15_payLimit : pack_R6970Height2308PrimaryExactSeed15_limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near pack_R6970Height2308PrimaryExactSeed15_prepared pack_R6970Height2308PrimaryExactSeed15_first pack_R6970Height2308PrimaryExactSeed15_rest pack_R6970Height2308PrimaryExactSeed15_limit lossCap pack_R6970Height2308PrimaryExactSeed15_fit checked' pack_R6970Height2308PrimaryExactSeed15_payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 184700584975680275 := by decide +kernel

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
  ⟨34982592512/179701,128696/46253,168614,786017,
    [(168614,212664677100),
    (134054,0),
    (581354/9,0),
    (311929/8,0),
    (60191/3,0),
    (893828/81,0),
    (1161834/121,0),
    (1161834/121,0),
    (85926/11,21127918252),
    (3157244/441,1204),
    (3157244/441,426121572),
    (3157244/441,0),
    (1515849/242,16388854246),
    (1515849/242,89700708290),
    (9368360/1681,11187419484),
    (9368360/1681,163759712548),
    (2284792/441,111085788678),
    (6866209/1369,11907448432),
    (6866209/1369,308048903246),
    (6866209/1369,548036009400),
    (6866209/1369,111980092188)],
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

private def pack_R6970Height2308PrimaryExactSeed16_first : Vertex := ⟨0,0,6472222532630040/8311710353⟩

private def pack_R6970Height2308PrimaryExactSeed16_rest : List Vertex :=
  [
   ⟨72070559/98,274071774/1681,43591067661663782090418472/97803895723751⟩,
   ⟨499716443/675,274071774/1681,4239459068655678323323652552/9431089944790275⟩,
   ⟨463471993/625,274071774/1681,3933819704971704681506518552/8732490689620625⟩,
   ⟨786017,274071774/1681,6777845683154455292670872/13971985103393⟩]

private def pack_R6970Height2308PrimaryExactSeed16_limit : ℚ := 188950458550172668852191194621093571810493756/1846318600433796685866796875

def lossCap : ℕ := 181888629753906790

private theorem checked' : ExactRank.checked pack_R6970Height2308PrimaryExactSeed16_prepared pack_R6970Height2308PrimaryExactSeed16_limit pack_R6970Height2308PrimaryExactSeed16_first pack_R6970Height2308PrimaryExactSeed16_rest := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed16_fit : RankBill.frame plan price .near = pack_R6970Height2308PrimaryExactSeed16_prepared := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed16_payLimit : pack_R6970Height2308PrimaryExactSeed16_limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near pack_R6970Height2308PrimaryExactSeed16_prepared pack_R6970Height2308PrimaryExactSeed16_first pack_R6970Height2308PrimaryExactSeed16_rest pack_R6970Height2308PrimaryExactSeed16_limit lossCap pack_R6970Height2308PrimaryExactSeed16_fit checked' pack_R6970Height2308PrimaryExactSeed16_payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 183595229993878068 := by decide +kernel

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
  ⟨34982592512/179701,128696/46253,166703,773936,
    [(166703,211186358428),
    (133172,0),
    (577532/9,0),
    (154911/4,0),
    (668046/25,506),
    (756374/49,1204),
    (281450/27,0),
    (84960/11,21687101546),
    (84960/11,14448),
    (84960/11,0),
    (3140192/441,0),
    (3140192/441,0),
    (1512531/242,0),
    (1499577/242,45411282468),
    (1499577/242,55713614924),
    (1499577/242,0),
    (9340920/1681,178165638700),
    (6812896/1323,147788859638),
    (6812896/1323,0),
    (6816817/1369,286152781026),
    (6816817/1369,548225715084),
    (6816817/1369,112110207176)],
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

private def pack_R6970Height2308PrimaryExactSeed17_first : Vertex := ⟨0,0,6472222532630040/8311710353⟩

private def pack_R6970Height2308PrimaryExactSeed17_rest : List Vertex :=
  [
   ⟨70899301/98,270886823/1681,42825147815127821629106472/97803895723751⟩,
   ⟨491789584/675,270886823/1681,4167130893728551283538872776/9431089944790275⟩,
   ⟨455921368/625,270886823/1681,3864554186479264193980118552/8732490689620625⟩,
   ⟨773936,270886823/1681,6667020853566550512628632/13971985103393⟩]

private def pack_R6970Height2308PrimaryExactSeed17_limit : ℚ := 237189038819232617033060116677975374956713847/2373838200557738596114453125

def lossCap : ℕ := 179417587050006319

private theorem checked' : ExactRank.checked pack_R6970Height2308PrimaryExactSeed17_prepared pack_R6970Height2308PrimaryExactSeed17_limit pack_R6970Height2308PrimaryExactSeed17_first pack_R6970Height2308PrimaryExactSeed17_rest := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed17_fit : RankBill.frame plan price .near = pack_R6970Height2308PrimaryExactSeed17_prepared := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed17_payLimit : pack_R6970Height2308PrimaryExactSeed17_limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near pack_R6970Height2308PrimaryExactSeed17_prepared pack_R6970Height2308PrimaryExactSeed17_first pack_R6970Height2308PrimaryExactSeed17_rest pack_R6970Height2308PrimaryExactSeed17_limit lossCap pack_R6970Height2308PrimaryExactSeed17_fit checked' pack_R6970Height2308PrimaryExactSeed17_payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 181099180695586916 := by decide +kernel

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
  ⟨34982592512/179701,128696/46253,166686,777168,
    [(166686,210566959321),
    (132299,0),
    (573749/9,0),
    (615473/16,0),
    (237709/12,0),
    (798275/64,0),
    (928255/121,9580824601),
    (928255/121,12040),
    (3123314/441,0),
    (3123314/441,0),
    (767180/121,56805331821),
    (767180/121,53080274237),
    (767180/121,0),
    (9273020/1681,179040534754),
    (966176/189,110019667950),
    (966176/189,0),
    (182917/37,252135958534),
    (182917/37,623105570236),
    (182917/37,112233021034)],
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

private def pack_R6970Height2308PrimaryExactSeed18_first : Vertex := ⟨0,0,6472222532630040/8311710353⟩

private def pack_R6970Height2308PrimaryExactSeed18_rest : List Vertex :=
  [
   ⟨71216037/98,270926146/1681,43069510124207132897814824/97803895723751⟩,
   ⟨494192344/675,270926146/1681,4193100571418273795137423816/9431089944790275⟩,
   ⟨457941368/625,270926146/1681,3886372249789916985829078552/8732490689620625⟩,
   ⟨777168,270926146/1681,6701929754863594979586968/13971985103393⟩]

private def pack_R6970Height2308PrimaryExactSeed18_limit : ℚ := 714864738420152615051404847772205457751209/7128643244918133922265625

def lossCap : ℕ := 179203267069667848

private theorem checked' : ExactRank.checked pack_R6970Height2308PrimaryExactSeed18_prepared pack_R6970Height2308PrimaryExactSeed18_limit pack_R6970Height2308PrimaryExactSeed18_first pack_R6970Height2308PrimaryExactSeed18_rest := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed18_fit : RankBill.frame plan price .near = pack_R6970Height2308PrimaryExactSeed18_prepared := by decide +kernel
private theorem pack_R6970Height2308PrimaryExactSeed18_payLimit : pack_R6970Height2308PrimaryExactSeed18_limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near pack_R6970Height2308PrimaryExactSeed18_prepared pack_R6970Height2308PrimaryExactSeed18_first pack_R6970Height2308PrimaryExactSeed18_rest pack_R6970Height2308PrimaryExactSeed18_limit lossCap pack_R6970Height2308PrimaryExactSeed18_fit checked' pack_R6970Height2308PrimaryExactSeed18_payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 180890886962523588 := by decide +kernel

end Research6970.Height2308.ExactPrimary.Seed18
end Pack_R6970Height2308PrimaryExactSeed18
