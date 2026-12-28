import ProximityPrize.SubmissionBinaryLower.TiltedCommon69
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uje
open ubl
open ubi uke
open ukM (A mult mult_le)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 1024
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open ubt unw ueS uck ucK
open ukq (localWeight)
open up4 (Model)
open ukM (A mult mult_le)
open ubx (ufs)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
def uAOFa:Plan:=⟨(21/2),(2711/256),2,10,8,4,8,10,0,100994455,11104246,934642752,10000000000,35245714285504,(33030993049/4410197812445184),⟨3008432540,425347222,431547619,0,25531046,0,31731443,620040⟩⟩
private theorem uAOFa_ok68 : Valid uAOFa ∧ Priced uAOFa :=
  ub9 uAOFa (by decide +kernel) (ub8 uAOFa ⟨0,0,0,31731443,25531043⟩ ⟨431547619,0,0,25531049,25531046⟩ (by decide +kernel))
theorem uAOFa_cover:Covers 8 4 8 10 0 (21/2) (2711/256):=
  cover_leaf uAOFa uAOFa_ok68.1 uAOFa_ok68.2
def uAOFb:Plan:=⟨(2711/256),(1367/128),2,10,8,4,8,10,0,100806039,11198454,934642752,10000000000,35245714285504,(33002977945/4410197812445184),⟨3008432540,425347222,431547619,0,25531046,0,31731443,620040⟩⟩
private theorem uAOFb_ok68 : Valid uAOFb ∧ Priced uAOFb :=
  ub9 uAOFb (by decide +kernel) (ub8 uAOFb ⟨0,0,0,31731443,25531043⟩ ⟨431547619,0,0,25531049,25531046⟩ (by decide +kernel))
theorem uAOFb_cover:Covers 8 4 8 10 0 (2711/256) (1367/128):=
  cover_leaf uAOFb uAOFb_ok68.1 uAOFb_ok68.2
theorem uDY7:Covers 8 4 8 10 0 (21/2) (1367/128):=join uAOFa_cover uAOFb_cover
def uAOM:Plan:=⟨(1367/128),(2757/256),2,10,8,4,8,10,0,100617623,11292662,931068589,10000000000,35245714285504,(1052805151627/140586649456214016),⟨3008432540,425347222,431547619,0,25531046,0,31731443,620040⟩⟩
private theorem uBMf : Valid uAOM ∧ Priced uAOM :=
  ub9 uAOM (by decide +kernel) (ub8 uAOM ⟨0,0,0,31731443,25531043⟩ ⟨431547619,0,0,25531049,25531046⟩ (by decide +kernel))
theorem uDZH:Covers 8 4 8 10 0 (1367/128) (2757/256):=
  cover_leaf uAOM uBMf.1 uBMf.2
def uAON:Plan:=⟨(2757/256),(695/64),2,10,8,4,8,10,0,100429207,11386870,931068589,10000000000,35245714285504,(1051928075147/140586649456214016),⟨3008432540,425347222,431547619,0,25531046,0,31731443,620040⟩⟩
private theorem uBMg : Valid uAON ∧ Priced uAON :=
  ub9 uAON (by decide +kernel) (ub8 uAON ⟨0,0,0,31731443,25531043⟩ ⟨431547619,0,0,25531049,25531046⟩ (by decide +kernel))
theorem uDZI:Covers 8 4 8 10 0 (2757/256) (695/64):=
  cover_leaf uAON uBMg.1 uBMg.2
theorem uDZG:Covers 8 4 8 10 0 (1367/128) (695/64):= (join uDZH uDZI)
def uAOO:Plan:=⟨(695/64),(353/32),2,10,8,4,8,10,0,100068761,11567093,927521658,10000000000,35245714285504,(1050250199017/140051080808497152),⟨3008432540,425347222,431547619,0,25531046,0,31731443,620040⟩⟩
private theorem uBMh : Valid uAOO ∧ Priced uAOO :=
  ub9 uAOO (by decide +kernel) (ub8 uAOO ⟨0,0,0,31731443,25531043⟩ ⟨431547619,0,0,25531049,25531046⟩ (by decide +kernel))
theorem uDZJ:Covers 8 4 8 10 0 (695/64) (353/32):=
  cover_leaf uAOO uBMh.1 uBMh.2
def uAOP:Plan:=⟨(353/32),(89/8),2,10,8,4,8,10,0,99872153,11665397,927521658,10000000000,35245714283520,(1049334988777/140051080808497152),⟨31001984,0,6200397,0,25531046,0,31731443,620040⟩⟩
private theorem uBMi : Valid uAOP ∧ Priced uAOP :=
  ub9 uAOP (by decide +kernel) (ub8 uAOP ⟨0,0,0,31731443,25531043⟩ ⟨6200397,0,0,25531049,25531046⟩ (by decide +kernel))
theorem uDZL:Covers 8 4 8 10 0 (353/32) (89/8):=
  cover_leaf uAOP uBMi.1 uBMi.2
def uAOQ:Plan:=⟨(89/8),(359/32),2,10,8,4,8,10,0,99675545,11763701,927521658,10000000000,35242142854848,(1048419778537/140051080808497152),⟨0,0,0,0,25531046,6200397,25531046,620040⟩⟩
private theorem uBMj : Valid uAOQ ∧ Priced uAOQ :=
  ub9 uAOQ (by decide +kernel) (ub8 uAOQ ⟨0,0,6200397,25531046,25531043⟩ ⟨0,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem uDZM:Covers 8 4 8 10 0 (89/8) (359/32):=
  cover_leaf uAOQ uBMj.1 uBMj.2
theorem uDZK:Covers 8 4 8 10 0 (353/32) (359/32):= (join uDZL uDZM)
def uAORa:Plan:=⟨(359/32),(2897/256),2,10,8,4,8,10,0,99470745,11866101,924001649,10000000000,35242142854848,(348377757845/46506525748887552),⟨0,0,0,0,25531046,6200397,25531046,620040⟩⟩
private theorem uAORa_ok68 : Valid uAORa ∧ Priced uAORa :=
  ub9 uAORa (by decide +kernel) (ub8 uAORa ⟨0,0,6200397,25531046,25531043⟩ ⟨0,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem uAORa_cover:Covers 8 4 8 10 0 (359/32) (2897/256):=
  cover_leaf uAORa uAORa_ok68.1 uAORa_ok68.2
def uAORb:Plan:=⟨(2897/256),(1461/128),2,10,8,4,8,10,0,99265945,11968501,924001649,10000000000,35242142854848,(1044199590335/139519577246662656),⟨0,0,0,0,25531046,6200397,25531046,620040⟩⟩
private theorem uAORb_ok68 : Valid uAORb ∧ Priced uAORb :=
  ub9 uAORb (by decide +kernel) (ub8 uAORb ⟨0,0,6200397,25531046,25531043⟩ ⟨0,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem uAORb_cover:Covers 8 4 8 10 0 (2897/256) (1461/128):=
  cover_leaf uAORb uAORb_ok68.1 uAORb_ok68.2
theorem uDZN:Covers 8 4 8 10 0 (359/32) (1461/128):=join uAORa_cover uAORb_cover
def uAOSa:Plan:=⟨(1461/128),(737/64),2,10,8,4,8,10,0,99052953,12074997,920508256,10000000000,35242142854848,(115914284423/15443565840695296),⟨0,0,0,0,25531046,6200397,25531046,620040⟩⟩
private theorem uAOSa_ok68 : Valid uAOSa ∧ Priced uAOSa :=
  ub9 uAOSa (by decide +kernel) (ub8 uAOSa ⟨0,0,6200397,25531046,25531043⟩ ⟨0,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem uAOSa_cover:Covers 8 4 8 10 0 (1461/128) (737/64):=
  cover_leaf uAOSa uAOSa_ok68.1 uAOSa_ok68.2
def uAOSb:Plan:=⟨(737/64),(1487/128),2,10,8,4,8,10,0,98839961,12181493,920508256,10000000000,35242142854848,(1042257529279/138992092566257664),⟨0,0,0,0,25531046,6200397,25531046,620040⟩⟩
private theorem uAOSb_ok68 : Valid uAOSb ∧ Priced uAOSb :=
  ub9 uAOSb (by decide +kernel) (ub8 uAOSb ⟨0,0,6200397,25531046,25531043⟩ ⟨0,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem uAOSb_cover:Covers 8 4 8 10 0 (737/64) (1487/128):=
  cover_leaf uAOSb uAOSb_ok68.1 uAOSb_ok68.2
theorem uDZO:Covers 8 4 8 10 0 (1461/128) (1487/128):=join uAOSa_cover uAOSb_cover
def uAOTa:Plan:=⟨(1487/128),(3001/256),2,10,8,4,8,10,0,98618777,12292085,920508256,10000000000,35242142854848,(1041249151423/138992092566257664),⟨0,0,0,0,25531046,6200397,25531046,620040⟩⟩
private theorem uAOTa_ok68 : Valid uAOTa ∧ Priced uAOTa :=
  ub9 uAOTa (by decide +kernel) (ub8 uAOTa ⟨0,0,6200397,25531046,25531043⟩ ⟨0,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem uAOTa_cover:Covers 8 4 8 10 0 (1487/128) (3001/256):=
  cover_leaf uAOTa uAOTa_ok68.1 uAOTa_ok68.2
def uAOTb:Plan:=⟨(3001/256),(757/64),2,10,8,4,8,10,0,98397593,12402677,917041179,10000000000,35242142854848,(2075923276993/276937162937597952),⟨0,0,0,0,25531046,6200397,25531046,620040⟩⟩
private theorem uAOTb_ok68 : Valid uAOTb ∧ Priced uAOTb :=
  ub9 uAOTb (by decide +kernel) (ub8 uAOTb ⟨0,0,6200397,25531046,25531043⟩ ⟨0,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem uAOTb_cover:Covers 8 4 8 10 0 (3001/256) (757/64):=
  cover_leaf uAOTb uAOTb_ok68.1 uAOTb_ok68.2
theorem uDZP:Covers 8 4 8 10 0 (1487/128) (757/64):=join uAOTa_cover uAOTb_cover
def uAOU:Plan:=⟨(757/64),(191/16),2,10,8,4,8,10,0,98168217,12517365,917041179,10000000000,35242142854848,(2073878074561/276937162937597952),⟨0,0,0,0,25531046,6200397,25531046,620040⟩⟩
private theorem uBMn : Valid uAOU ∧ Priced uAOU :=
  ub9 uAOU (by decide +kernel) (ub8 uAOU ⟨0,0,6200397,25531046,25531043⟩ ⟨0,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem uDZR:Covers 8 4 8 10 0 (757/64) (191/16):=
  cover_leaf uAOU uBMn.1 uBMn.2
def uAOV:Plan:=⟨(191/16),(771/64),2,10,8,4,8,10,0,97938843,12632052,913600121,10000000000,35242142854848,(8287331559847/1103591992870305792),⟨0,0,0,0,25531046,6200397,25531046,620040⟩⟩
private theorem uBMo : Valid uAOV ∧ Priced uAOV :=
  ub9 uAOV (by decide +kernel) (ub8 uAOV ⟨0,0,6200397,25531046,25531043⟩ ⟨0,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem uDZS:Covers 8 4 8 10 0 (191/16) (771/64):=
  cover_leaf uAOV uBMo.1 uBMo.2
theorem uDZQ:Covers 8 4 8 10 0 (757/64) (771/64):= (join uDZR uDZS)
def uAOWa:Plan:=⟨(771/64),(389/32),2,10,8,4,8,10,0,97709467,12746740,913600121,10000000000,35242142854848,(8279150750119/1103591992870305792),⟨0,0,0,0,25531046,6200397,25531046,620040⟩⟩
private theorem uAOWa_ok68 : Valid uAOWa ∧ Priced uAOWa :=
  ub9 uAOWa (by decide +kernel) (ub8 uAOWa ⟨0,0,6200397,25531046,25531043⟩ ⟨0,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem uAOWa_cover:Covers 8 4 8 10 0 (771/64) (389/32):=
  cover_leaf uAOWa uAOWa_ok68.1 uAOWa_ok68.2
def uAOWb:Plan:=⟨(389/32),(785/64),2,10,8,4,8,10,0,97480091,12861428,910184790,10000000000,35242142854848,(687752601859/91622200930467840),⟨0,0,0,0,25531046,6200397,25531046,620040⟩⟩
private theorem uAOWb_ok68 : Valid uAOWb ∧ Priced uAOWb :=
  ub9 uAOWb (by decide +kernel) (ub8 uAOWb ⟨0,0,6200397,25531046,25531043⟩ ⟨0,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem uAOWb_cover:Covers 8 4 8 10 0 (389/32) (785/64):=
  cover_leaf uAOWb uAOWb_ok68.1 uAOWb_ok68.2
theorem uDZT:Covers 8 4 8 10 0 (771/64) (785/64):=join uAOWa_cover uAOWb_cover
def uAOX:Plan:=⟨(785/64),(799/64),2,10,8,4,8,10,0,97021339,13090804,910184790,10000000000,35242142854848,(15253730287/2036048909565952),⟨0,0,0,0,25531046,6200397,25531046,620040⟩⟩
private theorem uBMq : Valid uAOX ∧ Priced uAOX :=
  ub9 uAOX (by decide +kernel) (ub8 uAOX ⟨0,0,6200397,25531046,25531043⟩ ⟨0,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem uDZU:Covers 8 4 8 10 0 (785/64) (799/64):=
  cover_leaf uAOX uBMq.1 uBMq.2
def uAOG:Plan:=⟨(799/64),(813/64),2,11,8,4,8,10,0,102470187,13320180,868001501,10000000000,38940000000576,(4646412866987/524255352141643776),⟨859375000,95486111,95486111,0,0,0,0,0⟩⟩
private theorem uBMZ : Valid uAOG ∧ Priced uAOG :=
  ub9 uAOG (by decide +kernel) (ub8 uAOG ⟨0,0,0,0,0⟩ ⟨95486111,0,0,0,0⟩ (by decide +kernel))
theorem uDY8:Covers 8 4 8 10 0 (799/64) (813/64):=
  cover_leaf uAOG uBMZ.1 uBMZ.2
def uAOH:Plan:=⟨(813/64),(205/16),2,10,8,4,8,10,0,96333211,13434868,903430166,10000000000,35242142854848,(2731842411431/363769032861548544),⟨0,0,0,0,25531046,6200397,25531046,620040⟩⟩
private theorem uBMa : Valid uAOH ∧ Priced uAOH :=
  ub9 uAOH (by decide +kernel) (ub8 uAOH ⟨0,0,6200397,25531046,25531043⟩ ⟨0,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem uDZA:Covers 8 4 8 10 0 (813/64) (205/16):=
  cover_leaf uAOH uBMa.1 uBMa.2
def uAOI:Plan:=⟨(205/16),(827/64),2,10,8,4,8,10,0,96103835,13549556,903430166,10000000000,35242142854848,(2729233259431/363769032861548544),⟨0,0,0,0,25531046,6200397,25531046,620040⟩⟩
private theorem uBMb : Valid uAOI ∧ Priced uAOI :=
  ub9 uAOI (by decide +kernel) (ub8 uAOI ⟨0,0,6200397,25531046,25531043⟩ ⟨0,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem uDZB:Covers 8 4 8 10 0 (205/16) (827/64):=
  cover_leaf uAOI uBMb.1 uBMb.2
theorem uDY9:Covers 8 4 8 10 0 (813/64) (827/64):= (join uDZA uDZB)
def uAOJ:Plan:=⟨(827/64),(417/32),1,8,8,4,8,10,0,77475230,13664243,1033861811,10000000000,23193392857216,(2039205998309/624431625022734336),⟨683593750,75954861,75954861,0,0,689794147,0,68979415⟩⟩
private theorem uBMc : Valid uAOJ ∧ Priced uAOJ :=
  ub9 uAOJ (by decide +kernel) (ub8 uAOJ ⟨0,0,689794147,0,0⟩ ⟨75954861,0,689794147,0,0⟩ (by decide +kernel))
theorem uDZD:Covers 8 4 8 10 0 (827/64) (417/32):=
  cover_leaf uAOJ uBMc.1 uBMc.2
def uAOK:Plan:=⟨(417/32),(841/64),1,8,8,4,8,10,0,77360542,13778931,1033861811,10000000000,23193392857216,(2037956443877/624431625022734336),⟨683593750,75954861,75954861,0,0,689794147,0,68979415⟩⟩
private theorem uBMd : Valid uAOK ∧ Priced uAOK :=
  ub9 uAOK (by decide +kernel) (ub8 uAOK ⟨0,0,689794147,0,0⟩ ⟨75954861,0,689794147,0,0⟩ (by decide +kernel))
theorem uDZE:Covers 8 4 8 10 0 (417/32) (841/64):=
  cover_leaf uAOK uBMd.1 uBMd.2
theorem uDZC:Covers 8 4 8 10 0 (827/64) (841/64):= (join uDZD uDZE)
def uAOL:Plan:=⟨(841/64),(1979/100),0,6,8,4,8,10,0,70891199,20751300,880558496,10000000000,18104285725696,(271100640219/118186560704217088),⟨1015625000,112847222,112847222,0,0,1401289683,0,140128968⟩⟩
private theorem uBMe : Valid uAOL ∧ Priced uAOL :=
  ub9 uAOL (by decide +kernel) (ub8 uAOL ⟨0,0,1401289680,0,0⟩ ⟨112847222,0,1401289680,0,0⟩ (by decide +kernel))
theorem uDZF:Covers 8 4 8 10 0 (841/64) (1979/100):=
  cover_leaf uAOL uBMe.1 uBMe.2
theorem uBiy:Covers 8 4 8 10 0 (21/2) (1979/100):= (join (join (join uDY7 (join uDZG uDZJ)) (join (join uDZK uDZN) (join uDZO uDZP))) (join (join uDZQ (join uDZT uDZU)) (join (join uDY8 uDY9) (join uDZC uDZF))))
