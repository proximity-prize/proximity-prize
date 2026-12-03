import ProximityPrize.SubmissionLower.R6970ExactPrimaryBill
import ProximityPrize.SubmissionLower.Band2327_Seed123Primary
import ProximityPrize.SubmissionLower.Band2327_MainPlans0
import ProximityPrize.SubmissionLower.Band2327_MainPlans1
import ProximityPrize.SubmissionLower.Band2327_MainPlans2

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Koala6971.Band2327.ExactPrimary.Seed01
open Research6970.ExactRank
open Research6970.Height2313.Lower6960.Prefix6969Main
open Koala6971.Band2327.SeedOnePrimary (plan price)
private def prepared : Frame :=
  ⟨4371447808/22465,64369/23157,177674,826431,
    [(177674,242316900812),
    (316735/2,0),
    (686728/9,0),
    (46281,0),
    (797494/25,0),
    (423421/18,0),
    (477375/32,0),
    (101954/11,0),
    (101954/11,0),
    (356561/44,0),
    (3667783/484,57658567426),
    (3663867/512,92791397117),
    (3663867/512,0),
    (13084864/2401,304273214437),
    (63199316/12615,203886690986),
    (63199316/12615,321646361854),
    (63199316/12615,0),
    (63199316/12615,411911655388)],
    [(826431,65966439260),
    (716851,0),
    (630208,0),
    (1120288/3,0),
    (900917/4,0),
    (900917/4,0),
    (132886,0),
    (820515/8,0),
    (539351/6,0),
    (16372784/225,0),
    (15919952/225,0),
    (719882/11,0),
    (719882/11,0),
    (58825328/1225,55168623040),
    (42747642/961,37129787380),
    (42747642/961,34896298480),
    (42747642/961,0),
    (42747642/961,0)]⟩
private def first : Vertex := ⟨0,0,404919913609009/520222005⟩
private def rest : List Vertex := [⟨953552647/1225,413510410/2401,2104788145479176186491471/4460903692875⟩,
   ⟨751452549/961,413510410/2401,525034218283101569405861/1106304115833⟩,
   ⟨826431,413510410/2401,90860975086050380821159/178436147715⟩]
private def limit : ℚ := 223688035319293565607900184808006648741/2017408747312571880960
def lossCap : ℕ := 200082126067098882
private theorem checked' : Research6970.ExactRank.checked prepared limit first rest := by decide +kernel
private theorem fit : RankBill.frame plan price .near = prepared := by decide +kernel
private theorem payLimit : limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel
theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near prepared first rest limit lossCap fit checked' payLimit
theorem fee_eq : RankBill.fee plan .near lossCap = 201869607559167137 := by decide +kernel
end Koala6971.Band2327.ExactPrimary.Seed01

namespace Koala6971.Band2327.ExactPrimary.Seed02
open Research6970.ExactRank
open Research6970.Height2313.Lower6960.Prefix6969Main
open Koala6971.Band2327.SeedTwoPrimary (plan price)
private def prepared : Frame :=
  ⟨4371447808/22465,64369/23157,177323,827091,
    [(177323,239926530059),
    (629165/4,0),
    (682054/9,0),
    (183199/4,0),
    (841061/36,0),
    (1059247/100,0),
    (1275462/169,0),
    (1275462/169,0),
    (1231294/169,0),
    (1231294/169,0),
    (1231294/169,0),
    (1231294/169,0),
    (1231294/169,61239503878),
    (15604661/2738,27796701993),
    (15604661/2738,163511318440),
    (15604661/2738,91528972340),
    (14069439/2738,583390703501),
    (14069439/2738,0),
    (14069439/2738,0),
    (14069439/2738,0),
    (14069439/2738,0),
    (6755355/1369,468456086833)],
    [(827091,65292149900),
    (1423985/2,0),
    (630208,0),
    (3320642/9,0),
    (3834667/16,0),
    (4791410/49,0),
    (436734/5,0),
    (436734/5,0),
    (1943136/25,0),
    (1943136/25,0),
    (1943136/25,0),
    (1943136/25,0),
    (16100492/225,0),
    (8689398/169,0),
    (8689398/169,3405386450),
    (8689398/169,24061645130),
    (126316530/2809,98146765720),
    (126316530/2809,0),
    (126316530/2809,0),
    (126316530/2809,0),
    (126316530/2809,0),
    (54994977/1280,0)]⟩
private def first : Vertex := ⟨0,0,404919913609009/520222005⟩
private def rest : List Vertex := [⟨131088981/169,469905713/2738,4352998540240987514118517/9258391022985⟩,
   ⟨2196982089/2809,469905713/2738,950622936469077047347781569/2000524644889605⟩,
   ⟨827091,469905713/2738,363347955057922718033161/712183924845⟩]
private def limit : ℚ := 848084764094499091304720209864611046181/7693059532940518709205
def lossCap : ℕ := 197403931168096479
private theorem checked' : Research6970.ExactRank.checked prepared limit first rest := by decide +kernel
private theorem fit : RankBill.frame plan price .near = prepared := by decide +kernel
private theorem payLimit : limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel
theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near prepared first rest limit lossCap fit checked' payLimit
theorem fee_eq : RankBill.fee plan .near lossCap = 199195587910982929 := by decide +kernel
end Koala6971.Band2327.ExactPrimary.Seed02

namespace Koala6971.Band2327.ExactPrimary.Seed03
open Research6970.ExactRank
open Research6970.Height2313.Lower6960.Prefix6969Main
open Koala6971.Band2327.SeedThreePrimary (plan price)
private def prepared : Frame :=
  ⟨4371447808/22465,64369/23157,176954,825369,
    [(176954,238527761096),
    (156215,0),
    (677380/9,0),
    (363815/8,0),
    (208820/9,0),
    (105199/10,0),
    (1267590/169,0),
    (1267590/169,0),
    (1221700/169,0),
    (1221700/169,0),
    (1221700/169,0),
    (1221700/169,0),
    (1221700/169,60918341728),
    (15485105/2738,27906965340),
    (15485105/2738,165140965216),
    (15485105/2738,87736386644),
    (6982875/1369,586587285320),
    (6982875/1369,0),
    (6982875/1369,0),
    (6982875/1369,0),
    (6982875/1369,0),
    (6706770/1369,469457140124)],
    [(825369,64911504260),
    (707134,0),
    (630208,0),
    (3297272/9,0),
    (1904111/8,0),
    (4758692/49,0),
    (436734/5,0),
    (436734/5,0),
    (1943136/25,0),
    (1943136/25,0),
    (1943136/25,0),
    (1943136/25,0),
    (15968144/225,0),
    (8622609/169,0),
    (8622609/169,3388781190),
    (8622609/169,23656470190),
    (125393292/2809,98093238840),
    (125393292/2809,0),
    (125393292/2809,0),
    (125393292/2809,0),
    (125393292/2809,0),
    (136501659/3200,0)]⟩
private def first : Vertex := ⟨0,0,404919913609009/520222005⟩
private def rest : List Vertex := [⟨130864752/169,469014947/2738,869156330857090658633393/1851678204597⟩,
   ⟨2193068229/2809,469014947/2738,948959938957614961388953537/2000524644889605⟩,
   ⟨825369,469014947/2738,362573736775802734765321/712183924845⟩]
private def limit : ℚ := 337677707467192476070924224477400408421/3077223813176207483682
def lossCap : ℕ := 195896824988130060
private theorem checked' : Research6970.ExactRank.checked prepared limit first rest := by decide +kernel
private theorem fit : RankBill.frame plan price .near = prepared := by decide +kernel
private theorem payLimit : limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel
theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near prepared first rest limit lossCap fit checked' payLimit
theorem fee_eq : RankBill.fee plan .near lossCap = 197684811608837164 := by decide +kernel
end Koala6971.Band2327.ExactPrimary.Seed03

namespace Koala6971.Band2327.ExactPrimary.Seed04
open Research6970.ExactRank
open Research6970.Height2313.Lower6960.Prefix6969Main
open Koala6971.Band2327.MainCases.HighQuadraticFinal2 (plan price)
private def prepared : Frame :=
  ⟨4371447808/22465,64369/23157,174661,813884,
    [(174661,226481532896),
    (585375/4,0),
    (211442/3,0),
    (343337/8,0),
    (782029/36,0),
    (106799/9,0),
    (1230468/121,0),
    (1230468/121,0),
    (1031350/121,12831628406),
    (1147742/147,51217206),
    (1147742/147,0),
    (1147742/147,0),
    (3114074/441,32797101251),
    (3114074/441,90843647549),
    (10608390/1681,12431816154),
    (10608390/1681,188235473764),
    (7524364/1323,114602126574),
    (810327/148,10074907052),
    (810327/148,283384999474),
    (810327/148,630534736094),
    (810327/148,0)],
    [(813884,61672360470),
    (1325147/2,0),
    (630208,0),
    (1028873/3,0),
    (3564627/16,0),
    (2188067/18,0),
    (5560382/49,0),
    (5560382/49,0),
    (663151/7,0),
    (7569791/98,0),
    (7569791/98,0),
    (307241/4,0),
    (999101/14,0),
    (999101/14,0),
    (47448188/841,0),
    (47448188/841,40966834770),
    (7094600/147,29356805470),
    (135019703/2809,0),
    (135019703/2809,22347590720),
    (135019703/2809,103100202940),
    (135019703/2809,0)]⟩
private def first : Vertex := ⟨0,0,404919913609009/520222005⟩
private def rest : List Vertex := [⟨637028256/841,282996751/1681,337234582072757906097103369/735448773130605⟩,
   ⟨112546348/147,282996751/1681,2845808170194234667310407/6121452332835⟩,
   ⟨2151180453/2809,282996751/1681,1142356462482977697929768377/2456451371847645⟩,
   ⟨813884,282996751/1681,439394818839115547486401/874493190405⟩]
private def limit : ℚ := 904564813803556636033248228287044712346/8151870183233643345157
def lossCap : ℕ := 198456195845715074
private theorem checked' : Research6970.ExactRank.checked prepared limit first rest := by decide +kernel
private theorem fit : RankBill.frame plan price .near = prepared := by decide +kernel
private theorem payLimit : limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel
theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near prepared first rest limit lossCap fit checked' payLimit
theorem fee_eq : RankBill.fee plan .near lossCap = 200222347760638010 := by decide +kernel
end Koala6971.Band2327.ExactPrimary.Seed04

namespace Koala6971.Band2327.ExactPrimary.Seed05
open Research6970.ExactRank
open Research6970.Height2313.Lower6960.Prefix6969Main
open Koala6971.Band2327.MainCases.HighQuadraticFinal3 (plan price)
private def prepared : Frame :=
  ⟨4371447808/22465,64369/23157,174209,812310,
    [(174209,225241878029),
    (581595/4,0),
    (210074/3,0),
    (168877/4,0),
    (776953/36,0),
    (106163/9,0),
    (1224636/121,0),
    (1224636/121,0),
    (1023790/121,12097728363),
    (1141766/147,122439004),
    (1141766/147,0),
    (1141766/147,0),
    (3090098/441,33027213909),
    (3090098/441,90135679939),
    (10543590/1681,13489572534),
    (10543590/1681,185899003226),
    (7469068/1323,116054874916),
    (29769663/5476,0),
    (29769663/5476,295264424594),
    (29769663/5476,630414464852),
    (29769663/5476,0)],
    [(812310,61338582300),
    (1316615/2,0),
    (630208,0),
    (1020494/3,0),
    (3541407/16,0),
    (2174999/18,0),
    (5534246/49,0),
    (5534246/49,0),
    (4608253/49,0),
    (153659/2,0),
    (153659/2,0),
    (307241/4,0),
    (6940247/98,0),
    (6940247/98,0),
    (47158316/841,0),
    (47158316/841,40537004220),
    (7094600/147,30379531930),
    (134069411/2809,0),
    (134069411/2809,21655010720),
    (134069411/2809,102860056180),
    (134069411/2809,0)]⟩
private def first : Vertex := ⟨0,0,404919913609009/520222005⟩
private def rest : List Vertex := [⟨635994394/841,282301739/1681,336767542257005210674455049/735448773130605⟩,
   ⟨112314970/147,282301739/1681,2840278533145429817826631/6121452332835⟩,
   ⟨2147709379/2809,282301739/1681,1140784331431915955393539513/2456451371847645⟩,
   ⟨812310,282301739/1681,438604870689286283274433/874493190405⟩]
private def limit : ℚ := 1798518244199249352216542199842738569298981/16287436626100819403623686
def lossCap : ℕ := 197098806049798464
private theorem checked' : Research6970.ExactRank.checked prepared limit first rest := by decide +kernel
private theorem fit : RankBill.frame plan price .near = prepared := by decide +kernel
private theorem payLimit : limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel
theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near prepared first rest limit lossCap fit checked' payLimit
theorem fee_eq : RankBill.fee plan .near lossCap = 198861604369729445 := by decide +kernel
end Koala6971.Band2327.ExactPrimary.Seed05

namespace Koala6971.Band2327.ExactPrimary.Seed06
open Research6970.ExactRank
open Research6970.Height2313.Lower6960.Prefix6969Main
open Koala6971.Band2327.MainCases.HighQuadraticFinal4 (plan price)
private def prepared : Frame :=
  ⟨4371447808/22465,64369/23157,173094,805876,
    [(173094,224392859988),
    (288925/2,0),
    (626156/9,0),
    (335507/8,0),
    (722768/25,0),
    (819502/49,0),
    (242307/25,8774554256),
    (242307/25,0),
    (3407536/441,560944744),
    (3407536/441,0),
    (3407536/441,0),
    (74966/11,63673432464),
    (74966/11,59963133188),
    (10093816/1681,19060521117),
    (10093816/1681,175831882123),
    (2471428/441,118150493980),
    (14779597/2738,0),
    (14779597/2738,300613435566),
    (14779597/2738,630208579076),
    (14779597/2738,530034006)],
    [(805876,61119495140),
    (654081,0),
    (630208,0),
    (3041152/9,0),
    (211854,0),
    (3708252/25,0),
    (760463/8,0),
    (760463/8,0),
    (3744583/49,0),
    (3744583/49,0),
    (3744583/49,0),
    (14382232/225,0),
    (14382232/225,0),
    (45328408/841,0),
    (45328408/841,37245994960),
    (7094600/147,32262485420),
    (133127918/2809,0),
    (133127918/2809,22614782610),
    (133127918/2809,102860054990),
    (133127918/2809,0)]⟩
private def first : Vertex := ⟨0,0,404919913609009/520222005⟩
private def rest : List Vertex := [⟨632413308/841,280877198/1681,334815119920477773529408009/735448773130605⟩,
   ⟨111369172/147,280877198/1681,2813660370995895414431047/6121452332835⟩,
   ⟨2130577766/2809,280877198/1681,1130743687325336769929031097/2456451371847645⟩,
   ⟨805876,280877198/1681,434802276096495654217921/874493190405⟩]
private def limit : ℚ := 47690742911310753567378263123564706912676/437834317905936005473755
def lossCap : ℕ := 195518319340440951
private theorem checked' : Research6970.ExactRank.checked prepared limit first rest := by decide +kernel
private theorem fit : RankBill.frame plan price .near = prepared := by decide +kernel
private theorem payLimit : limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel
theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near prepared first rest limit lossCap fit checked' payLimit
theorem fee_eq : RankBill.fee plan .near lossCap = 197267638096567264 := by decide +kernel
end Koala6971.Band2327.ExactPrimary.Seed06

namespace Koala6971.Band2327.ExactPrimary.Seed07
open Research6970.ExactRank
open Research6970.Height2313.Lower6960.Prefix6969Main
open Koala6971.Band2327.MainCases.HighQuadraticFinal5 (plan price)
private def prepared : Frame :=
  ⟨4371447808/22465,64369/23157,172184,801387,
    [(172184,222539934041),
    (574105/4,0),
    (622090/9,0),
    (670755/16,0),
    (28906,0),
    (766895/36,0),
    (861195/64,0),
    (1012630/121,32057890811),
    (1012630/121,0),
    (1012630/121,0),
    (1820443/242,0),
    (3122020/441,101370563944),
    (3122020/441,0),
    (10022340/1681,316101280251),
    (29348725/5476,0),
    (29348725/5476,298813370005),
    (29348725/5476,629829759286),
    (29348725/5476,1508831178)],
    [(801387,60606178610),
    (1299709/2,0),
    (630208,0),
    (1014826/3,0),
    (211365,0),
    (211365,0),
    (132886,0),
    (4552463/49,1729060310),
    (4552463/49,0),
    (459536/5,0),
    (549021/8,0),
    (549021/8,0),
    (549021/8,0),
    (45010404/841,70614414700),
    (132186425/2809,0),
    (132186425/2809,19625732280),
    (132186425/2809,102860056180),
    (132186425/2809,0)]⟩
private def first : Vertex := ⟨0,0,404919913609009/520222005⟩
private def rest : List Vertex := [⟨34715500/49,279418964/1681,2583686903551740126567751/6121452332835⟩,
   ⟨628956063/841,279418964/1681,66591693175355242510036277/147089754626121⟩,
   ⟨2118909658/2809,279418964/1681,1124460198890421439495810489/2456451371847645⟩,
   ⟨801387,279418964/1681,432337223572649081776321/874493190405⟩]
private def limit : ℚ := 115020896130425419280022356565997684007385503/1066203384177445846509728748
def lossCap : ℕ := 193478768946415024
private theorem checked' : Research6970.ExactRank.checked prepared limit first rest := by decide +kernel
private theorem fit : RankBill.frame plan price .near = prepared := by decide +kernel
private theorem payLimit : limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel
theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near prepared first rest limit lossCap fit checked' payLimit
theorem fee_eq : RankBill.fee plan .near lossCap = 195213845908842083 := by decide +kernel
end Koala6971.Band2327.ExactPrimary.Seed07

namespace Koala6971.Band2327.ExactPrimary.Seed08
open Research6970.ExactRank
open Research6970.Height2313.Lower6960.Prefix6969Main
open Koala6971.Band2327.MainCases.HighQuadraticFinal6 (plan price)
private def prepared : Frame :=
  ⟨4371447808/22465,64369/23157,171815,803958,
    [(171815,222583387172),
    (570395/4,0),
    (618062/9,0),
    (165517/4,0),
    (84657/4,0),
    (938507/81,0),
    (1207356/121,0),
    (1207356/121,0),
    (1005039/121,16814915888),
    (1811221/242,417700454),
    (1811221/242,0),
    (1811221/242,0),
    (3061510/441,54465493014),
    (100799/15,58295211368),
    (9951532/1681,21308158338),
    (9951532/1681,170645162602),
    (2425438/441,117376344040),
    (29140223/5476,0),
    (29140223/5476,308862415420),
    (29140223/5476,629431832340),
    (29140223/5476,2478380260)],
    [(803958,60649033910),
    (1291335/2,0),
    (630208,0),
    (3000682/9,0),
    (3472607/16,0),
    (712093/6,0),
    (5456806/49,0),
    (5456806/49,0),
    (644604/7,0),
    (549021/8,0),
    (549021/8,0),
    (549021/8,0),
    (549021/8,0),
    (9016324/147,0),
    (44695372/841,0),
    (44695372/841,36102816190),
    (6545648/135,32209575640),
    (131253731/2809,0),
    (131253731/2809,23062963980),
    (131253731/2809,102749916920),
    (131253731/2809,0)]⟩
private def first : Vertex := ⟨0,0,404919913609009/520222005⟩
private def rest : List Vertex := [⟨631433306/841,278869483/1681,334831764075055635677635081/735448773130605⟩,
   ⟨101988682/135,278869483/1681,6019599875016570672210767/13117397856075⟩,
   ⟨2127064291/2809,278869483/1681,1130635784635904795919134137/2456451371847645⟩,
   ⟨803958,278869483/1681,434309715861062265809089/874493190405⟩]
private def limit : ℚ := 2706950523121218612289390230237596401510819/25099522428526004885219955
def lossCap : ℕ := 193339877611657629
private theorem checked' : Research6970.ExactRank.checked prepared limit first rest := by decide +kernel
private theorem fit : RankBill.frame plan price .near = prepared := by decide +kernel
private theorem payLimit : limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel
theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near prepared first rest limit lossCap fit checked' payLimit
theorem fee_eq : RankBill.fee plan .near lossCap = 195084695778081379 := by decide +kernel
end Koala6971.Band2327.ExactPrimary.Seed08

namespace Koala6971.Band2327.ExactPrimary.Seed09
open Research6970.ExactRank
open Research6970.Height2313.Lower6960.Prefix6969Main
open Koala6971.Band2327.MainCases.HighQuadraticFinal7 (plan price)
private def prepared : Frame :=
  ⟨4371447808/22465,64369/23157,170464,797733,
    [(170464,220219440648),
    (141680,0),
    (614072/9,0),
    (328829/8,0),
    (713366/25,0),
    (126163/6,0),
    (424795/32,0),
    (999126/121,10072755852),
    (999126/121,0),
    (3354748/441,149209092),
    (3354748/441,0),
    (827159/121,123010042828),
    (827159/121,0),
    (9913304/1681,187756338116),
    (2408428/441,107223318170),
    (2408428/441,0),
    (7233422/1369,322202043954),
    (7233422/1369,629059762678),
    (7233422/1369,3439079878)],
    [(797733,59986164300),
    (641520,0),
    (630208,0),
    (2980732/9,0),
    (211365,0),
    (211365,0),
    (132886,0),
    (4492328/49,0),
    (4492328/49,0),
    (3684958/49,0),
    (3684958/49,0),
    (4846208/75,0),
    (4846208/75,0),
    (44439408/841,36228822060),
    (1300024/27,27023790070),
    (1300024/27,0),
    (130329836/2809,28130715830),
    (130329836/2809,102749916920),
    (130329836/2809,0)]⟩
private def first : Vertex := ⟨0,0,404919913609009/520222005⟩
private def rest : List Vertex := [⟨626454045/841,276636680/1681,332202891492940289831395849/735448773130605⟩,
   ⟨20238767/27,276636680/1681,1194609465104932623186499/2623479571215⟩,
   ⟨2110502161/2809,276636680/1681,224380419892629614738934053/491290274369529⟩,
   ⟨797733,276636680/1681,430976661078987336788161/874493190405⟩]
private def limit : ℚ := 82720853356470749045356771659311689601245087/778085195284306151441818605
def lossCap : ℕ := 190684761032826673
private theorem checked' : Research6970.ExactRank.checked prepared limit first rest := by decide +kernel
private theorem fit : RankBill.frame plan price .near = prepared := by decide +kernel
private theorem payLimit : limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel
theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near prepared first rest limit lossCap fit checked' payLimit
theorem fee_eq : RankBill.fee plan .near lossCap = 192415461275951611 := by decide +kernel
end Koala6971.Band2327.ExactPrimary.Seed09

namespace Koala6971.Band2327.ExactPrimary.Seed10
open Research6970.ExactRank
open Research6970.Height2313.Lower6960.Prefix6969Main
open Koala6971.Band2327.MainCases.HighQuadraticFinal8 (plan price)
private def prepared : Frame :=
  ⟨4371447808/22465,64369/23157,169804,795750,
    [(169804,219109599370),
    (563045/4,0),
    (610082/9,0),
    (40828,0),
    (704156/25,0),
    (250681/12,0),
    (843815/64,0),
    (982075/121,2378750556),
    (982075/121,0),
    (1792951/242,0),
    (1792951/242,0),
    (820439/121,131863759310),
    (820439/121,0),
    (9840224/1681,184221321978),
    (2391418/441,110715878237),
    (2391418/441,0),
    (28727153/5476,322208057605),
    (28727153/5476,628687834984),
    (28727153/5476,4400310316)],
    [(795750,59691238100),
    (1274745/2,0),
    (630208,0),
    (2960782/9,0),
    (211854,0),
    (211854,0),
    (132886,0),
    (635790/7,0),
    (635790/7,0),
    (549021/8,0),
    (549021/8,0),
    (4806518/75,0),
    (4806518/75,0),
    (44115168/841,35705207440),
    (6454592/135,29292126930),
    (6454592/135,0),
    (129405941/2809,26026022330),
    (129405941/2809,102749916920),
    (129405941/2809,0)]⟩
private def first : Vertex := ⟨0,0,404919913609009/520222005⟩
private def rest : List Vertex := [⟨625110582/841,275600300/1681,331641364441519193162572297/735448773130605⟩,
   ⟨100971658/135,275600300/1681,5962538870791707965219663/13117397856075⟩,
   ⟨2105855809/2809,275600300/1681,1119918271768917838619094457/2456451371847645⟩,
   ⟨795750,275600300/1681,430046545947509234804929/874493190405⟩]
private def limit : ℚ := 65759973068678215874480007378492946105005389/622468156227444921153454884
def lossCap : ℕ := 189376872065544577
private theorem checked' : Research6970.ExactRank.checked prepared limit first rest := by decide +kernel
private theorem fit : RankBill.frame plan price .near = prepared := by decide +kernel
private theorem payLimit : limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel
theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near prepared first rest limit lossCap fit checked' payLimit
theorem fee_eq : RankBill.fee plan .near lossCap = 191103348709946803 := by decide +kernel
end Koala6971.Band2327.ExactPrimary.Seed10

namespace Koala6971.Band2327.ExactPrimary.Seed11
open Research6970.ExactRank
open Research6970.Height2313.Lower6960.Prefix6969Main
open Koala6971.Band2327.MainCases.HighQuadraticFinal9 (plan price)
private def prepared : Frame :=
  ⟨4371447808/22465,64369/23157,170287,795254,
    [(170287,219199714398),
    (138815,0),
    (601985/9,0),
    (646605/16,0),
    (747155/36,0),
    (921865/81,0),
    (1190400/121,0),
    (1190400/121,0),
    (982745/121,18107815538),
    (3249290/441,42955162),
    (3249290/441,0),
    (3249290/441,0),
    (1576525/242,51794454759),
    (1576525/242,56717086899),
    (9738960/1681,32118585375),
    (9738960/1681,155669441475),
    (2374570/441,113538835797),
    (28522585/5476,1751131095),
    (28522585/5476,321422923200),
    (28522585/5476,628319814206),
    (28522585/5476,5351357144)],
    [(795254,59747569980),
    (1255019/2,0),
    (620224,0),
    (325166,0),
    (3405097/16,0),
    (2098285/18,0),
    (5380818/49,0),
    (5380818/49,0),
    (4413004/49,0),
    (549021/8,0),
    (549021/8,0),
    (549021/8,0),
    (13658272/225,0),
    (8807828/147,0),
    (43761036/841,0),
    (43761036/841,34617911580),
    (1186944/25,31158338820),
    (128490845/2809,0),
    (128490845/2809,24542113750),
    (128490845/2809,102749916920),
    (128490845/2809,0)]⟩
private def first : Vertex := ⟨0,0,404919913609009/520222005⟩
private def rest : List Vertex := [⟨625047578/841,276513487/1681,331287506196363278737007113/735448773130605⟩,
   ⟨18694406/25,276513487/1681,9925564477082223693200089/21862329760125⟩,
   ⟨2105377641/2809,276513487/1681,1118554124657182596526124473/2456451371847645⟩,
   ⟨795254,276513487/1681,429339168366666220775617/874493190405⟩]
private def limit : ℚ := 328929812982385682649650274766604090185716161/3112340781137224605767274420
def lossCap : ℕ := 189346310824214257
private theorem checked' : Research6970.ExactRank.checked prepared limit first rest := by decide +kernel
private theorem fit : RankBill.frame plan price .near = prepared := by decide +kernel
private theorem payLimit : limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel
theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near prepared first rest limit lossCap fit checked' payLimit
theorem fee_eq : RankBill.fee plan .near lossCap = 191072581211845973 := by decide +kernel
end Koala6971.Band2327.ExactPrimary.Seed11

namespace Koala6971.Band2327.ExactPrimary.Seed12
open Research6970.ExactRank
open Research6970.Height2313.Lower6960.Prefix6969Main
open Koala6971.Band2327.MainCases.HighQuadraticFinal10 (plan price)
private def prepared : Frame :=
  ⟨4371447808/22465,64369/23157,168863,788906,
    [(168863,218198909113),
    (137897,0),
    (598007/9,0),
    (161149/4,0),
    (699682/25,0),
    (742361/36,0),
    (832485/64,0),
    (968685/121,50728699),
    (968685/121,0),
    (3231542/441,0),
    (787515/121,69259677169),
    (787515/121,56175528759),
    (787515/121,0),
    (9669600/1681,186637653888),
    (2358046/441,115181164070),
    (2358046/441,0),
    (28321951/5476,324727579348),
    (28321951/5476,627958401588),
    (28321951/5476,6284306418)],
    [(788906,59484085960),
    (1246757/2,0),
    (620224,0),
    (2921642/9,0),
    (211365,0),
    (211365,0),
    (132886,0),
    (627138/7,0),
    (2821097/36,0),
    (549021/8,0),
    (4573508/75,0),
    (4573508/75,0),
    (4573508/75,0),
    (43452180/841,34328000720),
    (10608784/225,29944417100),
    (10608784/225,0),
    (127593347/2809,25673244450),
    (127593347/2809,102749915730),
    (127593347/2809,0)]⟩
private def first : Vertex := ⟨0,0,404919913609009/520222005⟩
private def rest : List Vertex := [⟨620017766/841,274189103/1681,328655411835919764902175241/735448773130605⟩,
   ⟨166895066/225,274189103/1681,9846646946277725770545881/21862329760125⟩,
   ⟨2088443607/2809,274189103/1681,1109671462045833390385147321/2456451371847645⟩,
   ⟨788906,274189103/1681,425959474265660862179521/874493190405⟩]
private def limit : ℚ := 746671588517125504855390128189104077573763/7171292122436001395777130
def lossCap : ℕ := 187662773041098475
private theorem checked' : Research6970.ExactRank.checked prepared limit first rest := by decide +kernel
private theorem fit : RankBill.frame plan price .near = prepared := by decide +kernel
private theorem payLimit : limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel
theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near prepared first rest limit lossCap fit checked' payLimit
theorem fee_eq : RankBill.fee plan .near lossCap = 189375055692969835 := by decide +kernel
end Koala6971.Band2327.ExactPrimary.Seed12

namespace Koala6971.Band2327.ExactPrimary.Seed13
open Research6970.ExactRank
open Research6970.Height2313.Lower6960.Prefix6969Main
open Koala6971.Band2327.MainCases.HighQuadraticFinal11 (plan price)
private def prepared : Frame :=
  ⟨4371447808/22465,64369/23157,169618,791717,
    [(169618,216676089369),
    (136979,0),
    (594029/9,0),
    (637833/16,0),
    (737567/36,0),
    (911053/81,0),
    (1179384/121,0),
    (1179384/121,0),
    (968261/121,18649525915),
    (3213794/441,29446),
    (3213794/441,13972426),
    (3213794/441,0),
    (1553269/242,22926508539),
    (1553269/242,88945853841),
    (9600240/1681,31380129663),
    (9600240/1681,147772814895),
    (2341522/441,110513486928),
    (28121317/5476,7237172614),
    (28121317/5476,325983808576),
    (28121317/5476,627597139366),
    (28121317/5476,7217782298)],
    [(791717,59068198980),
    (1238495/2,0),
    (1238495/2,0),
    (962306/3,0),
    (3361237/16,0),
    (2073601/18,0),
    (5331450/49,0),
    (5331450/49,0),
    (621220/7,0),
    (549021/8,0),
    (549021/8,0),
    (549021/8,0),
    (13451008/225,0),
    (13451008/225,0),
    (43143324/841,0),
    (43143324/841,33732326160),
    (10535072/225,30103736340),
    (126695849/2809,0),
    (126695849/2809,25889299660),
    (126695849/2809,102749916920),
    (126695849/2809,0)]⟩
private def first : Vertex := ⟨0,0,404919913609009/520222005⟩
private def rest : List Vertex := [⟨622690673/841,275527618/1681,330018960826794754735137289/735448773130605⟩,
   ⟨167601253/225,275527618/1681,1098500663521726411913297/2429147751125⟩,
   ⟨2097237204/2809,275527618/1681,1114134533291622920038264249/2456451371847645⟩,
   ⟨791717,275527618/1681,85466168482709579591309/174898638081⟩]
private def limit : ℚ := 162941853100922006462717743257819724073742187/1556170390568612302883637210
def lossCap : ℕ := 186815709682031259
private theorem checked' : Research6970.ExactRank.checked prepared limit first rest := by decide +kernel
private theorem fit : RankBill.frame plan price .near = prepared := by decide +kernel
private theorem payLimit : limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel
theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near prepared first rest limit lossCap fit checked' payLimit
theorem fee_eq : RankBill.fee plan .near lossCap = 188534434871792438 := by decide +kernel
end Koala6971.Band2327.ExactPrimary.Seed13

namespace Koala6971.Band2327.ExactPrimary.Seed14
open Research6970.ExactRank
open Research6970.Height2313.Lower6960.Prefix6969Main
open Koala6971.Band2327.MainCases.HighQuadraticFinal12 (plan price)
private def prepared : Frame :=
  ⟨4371447808/22465,64369/23157,167834,780837,
    [(167834,214932347366),
    (136070,0),
    (590090/9,0),
    (316745/8,0),
    (183205/9,0),
    (102665/8,0),
    (966230/121,1656094574),
    (966230/121,0),
    (966230/121,0),
    (3196220/441,0),
    (3196220/441,0),
    (794263/121,66874955522),
    (794263/121,55867244074),
    (794263/121,0),
    (9531560/1681,183654382688),
    (2325160/441,149003409676),
    (2325160/441,0),
    (6991005/1369,297898338572),
    (6991005/1369,627286029730),
    (6991005/1369,8207838650)],
    [(780837,58587840860),
    (615157,0),
    (615157,0),
    (2867324/9,0),
    (1669761/8,0),
    (132886,0),
    (620834/7,0),
    (620834/7,0),
    (620834/7,0),
    (549021/8,0),
    (549021/8,0),
    (2022489/32,0),
    (2022489/32,0),
    (2022489/32,0),
    (42837496/841,33660884680),
    (31386248/675,29907732800),
    (31386248/675,0),
    (125641012/2809,25610996740),
    (125641012/2809,103100202940),
    (125641012/2809,0)]⟩
private def first : Vertex := ⟨0,0,404919913609009/520222005⟩
private def rest : List Vertex := [⟨613846421/841,272597394/1681,324996810025653058544132617/735448773130605⟩,
   ⟨495678727/675,272597394/1681,29209641008502843418144907/65586989280375⟩,
   ⟨2067730121/2809,272597394/1681,1097382891362563282931953081/2456451371847645⟩,
   ⟨780837,272597394/1681,421111676994868521412801/874493190405⟩]
private def limit : ℚ := 5312662023829736385912919689868392503831339/51872346352287076762787907
def lossCap : ℕ := 184137171252016400
private theorem checked' : Research6970.ExactRank.checked prepared limit first rest := by decide +kernel
private theorem fit : RankBill.frame plan price .near = prepared := by decide +kernel
private theorem payLimit : limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel
theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near prepared first rest limit lossCap fit checked' payLimit
theorem fee_eq : RankBill.fee plan .near lossCap = 185832952065445682 := by decide +kernel
end Koala6971.Band2327.ExactPrimary.Seed14

namespace Koala6971.Band2327.ExactPrimary.Seed15
open Research6970.ExactRank
open Research6970.Height2313.Lower6960.Prefix6969Main
open Koala6971.Band2327.MainCases.HighQuadraticFinal13 (plan price)
private def prepared : Frame :=
  ⟨4371447808/22465,64369/23157,169015,788300,
    [(169015,214211606910),
    (135170,0),
    (586190/9,0),
    (314595/8,0),
    (182030/9,0),
    (900400/81,0),
    (106230/11,0),
    (106230/11,0),
    (953990/121,21700167454),
    (3178820/441,247069704),
    (3178820/441,0),
    (3178820/441,0),
    (1530355/242,18814365458),
    (1530355/242,87910801762),
    (9463560/1681,9778894860),
    (9463560/1681,167324293640),
    (2308960/441,113678836880),
    (6940605/1369,12475028440),
    (6940605/1369,323750033646),
    (6940605/1369,627026584442),
    (6940605/1369,8692513500)],
    [(788300,58406531100),
    (611107,0),
    (611107,0),
    (316436,0),
    (1659011/8,0),
    (1024640/9,0),
    (5282808/49,0),
    (970310/9,0),
    (4285024/49,0),
    (549021/8,0),
    (549021/8,0),
    (549021/8,0),
    (475361/8,0),
    (475361/8,0),
    (4971219/98,0),
    (4971219/98,33575792880),
    (1154424/25,32101995050),
    (27891192/625,0),
    (27891192/625,23704202620),
    (27891192/625,102749916920),
    (27891192/625,0)]⟩
private def first : Vertex := ⟨0,0,404919913609009/520222005⟩
private def rest : List Vertex := [⟨72282181/98,274650655/1681,2735824303102855361600839/6121452332835⟩,
   ⟨18553076/25,274650655/1681,9848223053530328641239769/21862329760125⟩,
   ⟨464796308/625,274650655/1681,246865421288483757326761777/546558244003125⟩,
   ⟨788300,274650655/1681,425360098563077635516609/874493190405⟩]
private def limit : ℚ := 12695321764116523568623553050410498859223/122284990603971565234375
def lossCap : ℕ := 184374710702953323
private theorem checked' : Research6970.ExactRank.checked prepared limit first rest := by decide +kernel
private theorem fit : RankBill.frame plan price .near = prepared := by decide +kernel
private theorem payLimit : limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel
theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near prepared first rest limit lossCap fit checked' payLimit
theorem fee_eq : RankBill.fee plan .near lossCap = 186086164786917002 := by decide +kernel
end Koala6971.Band2327.ExactPrimary.Seed15

namespace Koala6971.Band2327.ExactPrimary.Seed16
open Research6970.ExactRank
open Research6970.Height2313.Lower6960.Prefix6969Main
open Koala6971.Band2327.MainCases.HighQuadraticFinal14 (plan price)
private def prepared : Frame :=
  ⟨4371447808/22465,64369/23157,168718,786617,
    [(168718,212996178585),
    (134279,0),
    (582329/9,0),
    (624933/16,0),
    (723467/36,0),
    (895153/81,0),
    (105744/11,0),
    (105744/11,0),
    (946961/121,20896928741),
    (3161594/441,1204),
    (3161594/441,425797428),
    (3161594/441,0),
    (1519069/242,16663205568),
    (1519069/242,89736140086),
    (9396240/1681,11958748700),
    (9396240/1681,163515034806),
    (2292922/441,110741695984),
    (6890709/1369,15406108746),
    (6890709/1369,327513369944),
    (6890709/1369,626922666904),
    (6890709/1369,8963578352)],
    [(786617,58080634980),
    (1214195/2,0),
    (1214195/2,0),
    (314302,0),
    (3296737/16,0),
    (2037301/18,0),
    (5258850/49,0),
    (1927453/18,0),
    (4253740/49,0),
    (549021/8,0),
    (549021/8,0),
    (549021/8,0),
    (475361/8,0),
    (475361/8,0),
    (4971219/98,0),
    (4971219/98,33054377040),
    (3439424/75,30659267440),
    (27891192/625,0),
    (27891192/625,25811473660),
    (27891192/625,102749915730),
    (27891192/625,0)]⟩
private def first : Vertex := ⟨0,0,404919913609009/520222005⟩
private def rest : List Vertex := [⟨72117247/98,274218718/1681,2729029648931831023934791/6121452332835⟩,
   ⟨55556851/75,274218718/1681,9829367287866867459488473/21862329760125⟩,
   ⟨463744433/625,274218718/1681,246258755737499441463721777/546558244003125⟩,
   ⟨786617,274218718/1681,84877886736300546027149/174898638081⟩]
private def limit : ℚ := 796721615605620484484619625583562447751799/7703954408050208609765625
def lossCap : ℕ := 183271355988097644
private theorem checked' : Research6970.ExactRank.checked prepared limit first rest := by decide +kernel
private theorem fit : RankBill.frame plan price .near = prepared := by decide +kernel
private theorem payLimit : limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel
theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near prepared first rest limit lossCap fit checked' payLimit
theorem fee_eq : RankBill.fee plan .near lossCap = 184979223116823116 := by decide +kernel
end Koala6971.Band2327.ExactPrimary.Seed16

namespace Koala6971.Band2327.ExactPrimary.Seed17
open Research6970.ExactRank
open Research6970.Height2313.Lower6960.Prefix6969Main
open Koala6971.Band2327.MainCases.HighQuadraticFinal15 (plan price)
private def prepared : Frame :=
  ⟨4371447808/22465,64369/23157,166778,774361,
    [(166778,211495339300),
    (133397,0),
    (578507/9,0),
    (620719/16,0),
    (669221/25,0),
    (757699/49,0),
    (281950/27,0),
    (936185/121,21479184638),
    (936185/121,14448),
    (936185/121,0),
    (3144542/441,0),
    (3144542/441,0),
    (758015/121,0),
    (136607/22,45539636556),
    (136607/22,56599520610),
    (136607/22,0),
    (9368620/1681,177989676684),
    (6836236/1323,156327011127),
    (6836236/1323,0),
    (6841317/1369,300312768699),
    (6841317/1369,626892652430),
    (6841317/1369,9231571064)],
    [(774361,57671435290),
    (1206257/2,0),
    (1206257/2,0),
    (2809706/9,0),
    (409431/2,0),
    (682901/5,0),
    (3816329/36,0),
    (606138/7,0),
    (606138/7,0),
    (606138/7,0),
    (549021/8,0),
    (549021/8,0),
    (120717/2,0),
    (118331/2,0),
    (118331/2,0),
    (118331/2,0),
    (2479011/49,33129840890),
    (6144416/135,29434021170),
    (6144416/135,0),
    (27891192/625,26839245720),
    (27891192/625,103100202940),
    (27891192/625,0)]⟩
private def first : Vertex := ⟨0,0,404919913609009/520222005⟩
private def rest : List Vertex := [⟨35464678/49,270985198/1681,536088119040201353725403/1224290466567⟩,
   ⟨98394319/135,270985198/1681,5795646411451878516417359/13117397856075⟩,
   ⟨456084433/625,270985198/1681,241863159263723438637481777/546558244003125⟩,
   ⟨774361,270985198/1681,417356479323461125613761/874493190405⟩]
private def limit : ℚ := 111115707414730328580527620242548934295882/1100564915435744087109375
def lossCap : ℕ := 180770283977007567
private theorem checked' : Research6970.ExactRank.checked prepared limit first rest := by decide +kernel
private theorem fit : RankBill.frame plan price .near = prepared := by decide +kernel
private theorem payLimit : limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel
theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near prepared first rest limit lossCap fit checked' payLimit
theorem fee_eq : RankBill.fee plan .near lossCap = 182452771228937176 := by decide +kernel
end Koala6971.Band2327.ExactPrimary.Seed17

namespace Koala6971.Band2327.ExactPrimary.Seed18
open Research6970.ExactRank
open Research6970.Height2313.Lower6960.Prefix6969Main
open Koala6971.Band2327.MainCases.HighQuadraticFinal16 (plan price)
private def prepared : Frame :=
  ⟨4371447808/22465,64369/23157,166758,777576,
    [(166758,210863722892),
    (132515,0),
    (574685/9,0),
    (616505/16,0),
    (238085/12,0),
    (799595/64,0),
    (929815/121,9389564308),
    (929815/121,12040),
    (3127490/441,0),
    (3127490/441,0),
    (768983/121,56919902885),
    (768983/121,53359971703),
    (768983/121,0),
    (9300020/1681,179458034096),
    (2262020/441,109675904154),
    (2262020/441,0),
    (6791925/1369,269368278666),
    (6791925/1369,707905016540),
    (6791925/1369,9054888780)],
    [(777576,57516216620),
    (1198319/2,0),
    (1198319/2,0),
    (2790694/9,0),
    (3254597/16,0),
    (132886,0),
    (602022/7,0),
    (2709271/36,0),
    (549021/8,0),
    (549021/8,0),
    (2022489/32,0),
    (436196/7,0),
    (436196/7,0),
    (2479011/49,32948503420),
    (6099728/135,30224457590),
    (6099728/135,0),
    (27891192/625,17201797480),
    (27891192/625,112676725560),
    (27891192/625,0)]⟩
private def first : Vertex := ⟨0,0,404919913609009/520222005⟩
private def rest : List Vertex := [⟨35622213/49,271020178/1681,539131975788805263853019/1224290466567⟩,
   ⟨98873032/135,271020178/1681,5831638905560890309305167/13117397856075⟩,
   ⟨458093808/625,271020178/1681,243222023883635898515881777/546558244003125⟩,
   ⟨777576,271020178/1681,419530662715321061419201/874493190405⟩]
private def limit : ℚ := 780587750958299079096213367504891212766174/7703954408050208609765625
def lossCap : ℕ := 180551837722719638
private theorem checked' : Research6970.ExactRank.checked prepared limit first rest := by decide +kernel
private theorem fit : RankBill.frame plan price .near = prepared := by decide +kernel
private theorem payLimit : limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel
theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near prepared first rest limit lossCap fit checked' payLimit
theorem fee_eq : RankBill.fee plan .near lossCap = 182240315351857643 := by decide +kernel
end Koala6971.Band2327.ExactPrimary.Seed18
