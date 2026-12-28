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
def zi4:Plan:=⟨(21/2),(2711/256),2,10,8,4,8,10,0,100994455,11104246,934642752,274176,966352896,(33030993049/0xfab0d32000000),⟨82484,11662,11832,0,700,0,870,17⟩⟩
private theorem a9:Valid zi4/\yes zi4:=
 ub9 zi4 (by decide +kernel) (ub8 zi4 ⟨0,0,0,870,700⟩ ⟨11832,0,0,700,700⟩ (by decide +kernel))
theorem zig:Covers 8 4 8 10 0 (21/2) (2711/256):=
 cover_leaf zi4 a9.1 a9.2
def zi5:Plan:=⟨(2711/256),(1367/128),2,10,8,4,8,10,0,100806039,11198454,934642752,274176,966352896,(33002977945/0xfab0d32000000),⟨82484,11662,11832,0,700,0,870,17⟩⟩
private theorem ab:Valid zi5/\yes zi5:=
 ub9 zi5 (by decide +kernel) (ub8 zi5 ⟨0,0,0,870,700⟩ ⟨11832,0,0,700,700⟩ (by decide +kernel))
theorem zih:Covers 8 4 8 10 0 (2711/256) (1367/128):=
 cover_leaf zi5 ab.1 ab.2
theorem ziD:Covers 8 4 8 10 0 (21/2) (1367/128):=(join zig zih)
def ziq:Plan:=⟨(1367/128),(2757/256),2,10,8,4,8,10,0,100617623,11292662,931068589,274176,966352896,(0xf52013bb8b/0x1f376d015000000),⟨82484,11662,11832,0,700,0,870,17⟩⟩
private theorem av:Valid ziq/\yes ziq:=
 ub9 ziq (by decide +kernel) (ub8 ziq ⟨0,0,0,870,700⟩ ⟨11832,0,0,700,700⟩ (by decide +kernel))
theorem ziE:Covers 8 4 8 10 0 (1367/128) (2757/256):=
 cover_leaf ziq av.1 av.2
def zir:Plan:=⟨(2757/256),(695/64),2,10,8,4,8,10,0,100429207,11386870,931068589,274176,966352896,(0xf4ebcc9b8b/0x1f376d015000000),⟨82484,11662,11832,0,700,0,870,17⟩⟩
private theorem aw:Valid zir/\yes zir:=
 ub9 zir (by decide +kernel) (ub8 zir ⟨0,0,0,870,700⟩ ⟨11832,0,0,700,700⟩ (by decide +kernel))
theorem ziF:Covers 8 4 8 10 0 (2757/256) (695/64):=
 cover_leaf zir aw.1 aw.2
theorem ziG:Covers 8 4 8 10 0 (1367/128) (695/64):=(join ziE ziF)
def zis:Plan:=⟨(695/64),(353/32),2,10,8,4,8,10,0,100068761,11567093,927521658,274176,966352896,(0xf487ca3fe9/0x1f18fb74a000000),⟨82484,11662,11832,0,700,0,870,17⟩⟩
private theorem aA:Valid zis/\yes zis:=
 ub9 zis (by decide +kernel) (ub8 zis ⟨0,0,0,870,700⟩ ⟨11832,0,0,700,700⟩ (by decide +kernel))
theorem ziH:Covers 8 4 8 10 0 (695/64) (353/32):=
 cover_leaf zis aA.1 aA.2
def zit:Plan:=⟨(353/32),(89/8),2,10,8,4,8,10,0,99872153,11665397,927521658,274176,966352896,(0xf4513d3fe9/0x1f18fb74a000000),⟨850,0,170,0,700,0,870,17⟩⟩
private theorem aB:Valid zit/\yes zit:=
 ub9 zit (by decide +kernel) (ub8 zit ⟨0,0,0,870,700⟩ ⟨170,0,0,700,700⟩ (by decide +kernel))
theorem ziI:Covers 8 4 8 10 0 (353/32) (89/8):=
 cover_leaf zit aB.1 aB.2
def ziu:Plan:=⟨(89/8),(359/32),2,10,8,4,8,10,0,99675545,11763701,927521658,274176,966352896,(0xf41ab03fe9/0x1f18fb74a000000),⟨850,0,170,0,700,0,870,17⟩⟩
private theorem aC:Valid ziu/\yes ziu:=
 ub9 ziu (by decide +kernel) (ub8 ziu ⟨0,0,0,870,700⟩ ⟨170,0,0,700,700⟩ (by decide +kernel))
theorem ziJ:Covers 8 4 8 10 0 (89/8) (359/32):=
 cover_leaf ziu aC.1 aC.2
theorem ziK:Covers 8 4 8 10 0 (353/32) (359/32):=(join ziI ziJ)
def zi6:Plan:=⟨(359/32),(2897/256),2,10,8,4,8,10,0,99470745,11866101,924001649,274176,966254976,(348377757845/0xa5397053000000),⟨0,0,0,0,700,170,700,17⟩⟩
private theorem ai:Valid zi6/\yes zi6:=
 ub9 zi6 (by decide +kernel) (ub8 zi6 ⟨0,0,170,700,700⟩ ⟨0,0,170,700,700⟩ (by decide +kernel))
theorem zii:Covers 8 4 8 10 0 (359/32) (2897/256):=
 cover_leaf zi6 ai.1 ai.2
def zi7:Plan:=⟨(2897/256),(1461/128),2,10,8,4,8,10,0,99265945,11968501,924001649,274176,966254976,(0xf31f2549bf/0x1efac50f9000000),⟨0,0,0,0,700,170,700,17⟩⟩
private theorem aj:Valid zi7/\yes zi7:=
 ub9 zi7 (by decide +kernel) (ub8 zi7 ⟨0,0,170,700,700⟩ ⟨0,0,170,700,700⟩ (by decide +kernel))
theorem zij:Covers 8 4 8 10 0 (2897/256) (1461/128):=
 cover_leaf zi7 aj.1 aj.2
theorem ziL:Covers 8 4 8 10 0 (359/32) (1461/128):=(join zii zij)
def zi8:Plan:=⟨(1461/128),(737/64),2,10,8,4,8,10,0,99052953,12074997,920508256,274176,966254976,(115914284423/0x36ddd760000000),⟨0,0,0,0,700,170,700,17⟩⟩
private theorem ak:Valid zi8/\yes zi8:=
 ub9 zi8 (by decide +kernel) (ub8 zi8 ⟨0,0,170,700,700⟩ ⟨0,0,170,700,700⟩ (by decide +kernel))
theorem zik:Covers 8 4 8 10 0 (1461/128) (737/64):=
 cover_leaf zi8 ak.1 ak.2
def zi9:Plan:=⟨(737/64),(1487/128),2,10,8,4,8,10,0,98839961,12181493,920508256,274176,966254976,(0xf2ab63c9bf/0x1edcc9260000000),⟨0,0,0,0,700,170,700,17⟩⟩
private theorem al:Valid zi9/\yes zi9:=
 ub9 zi9 (by decide +kernel) (ub8 zi9 ⟨0,0,170,700,700⟩ ⟨0,0,170,700,700⟩ (by decide +kernel))
theorem zil:Covers 8 4 8 10 0 (737/64) (1487/128):=
 cover_leaf zi9 al.1 al.2
theorem ziM:Covers 8 4 8 10 0 (1461/128) (1487/128):=(join zik zil)
def zia:Plan:=⟨(1487/128),(3001/256),2,10,8,4,8,10,0,98618777,12292085,920508256,274176,966254976,(0xf26f4929bf/0x1edcc9260000000),⟨0,0,0,0,700,170,700,17⟩⟩
private theorem am:Valid zia/\yes zia:=
 ub9 zia (by decide +kernel) (ub8 zia ⟨0,0,170,700,700⟩ ⟨0,0,170,700,700⟩ (by decide +kernel))
theorem zim:Covers 8 4 8 10 0 (1487/128) (3001/256):=
 cover_leaf zia am.1 am.2
def zib:Plan:=⟨(3001/256),(757/64),2,10,8,4,8,10,0,98397593,12402677,917041179,274176,966254976,(2075923276993/0x3d7e0e1e6000000),⟨0,0,0,0,700,170,700,17⟩⟩
private theorem ao:Valid zib/\yes zib:=
 ub9 zib (by decide +kernel) (ub8 zib ⟨0,0,170,700,700⟩ ⟨0,0,170,700,700⟩ (by decide +kernel))
theorem zin:Covers 8 4 8 10 0 (3001/256) (757/64):=
 cover_leaf zib ao.1 ao.2
theorem ziN:Covers 8 4 8 10 0 (1487/128) (757/64):=(join zim zin)
def ziv:Plan:=⟨(757/64),(191/16),2,10,8,4,8,10,0,98168217,12517365,917041179,274176,966254976,(2073878074561/0x3d7e0e1e6000000),⟨0,0,0,0,700,170,700,17⟩⟩
private theorem aD:Valid ziv/\yes ziv:=
 ub9 ziv (by decide +kernel) (ub8 ziv ⟨0,0,170,700,700⟩ ⟨0,0,170,700,700⟩ (by decide +kernel))
theorem ziO:Covers 8 4 8 10 0 (757/64) (191/16):=
 cover_leaf ziv aD.1 aD.2
def ziw:Plan:=⟨(191/16),(771/64),2,10,8,4,8,10,0,97938843,12632052,913600121,274176,966254976,(8287331559847/0xf50bf1208000000),⟨0,0,0,0,700,170,700,17⟩⟩
private theorem aF:Valid ziw/\yes ziw:=
 ub9 ziw (by decide +kernel) (ub8 ziw ⟨0,0,170,700,700⟩ ⟨0,0,170,700,700⟩ (by decide +kernel))
theorem ziP:Covers 8 4 8 10 0 (191/16) (771/64):=
 cover_leaf ziw aF.1 aF.2
theorem ziQ:Covers 8 4 8 10 0 (757/64) (771/64):=(join ziO ziP)
def zic:Plan:=⟨(771/64),(389/32),2,10,8,4,8,10,0,97709467,12746740,913600121,274176,966254976,(8279150750119/0xf50bf1208000000),⟨0,0,0,0,700,170,700,17⟩⟩
private theorem ap:Valid zic/\yes zic:=
 ub9 zic (by decide +kernel) (ub8 zic ⟨0,0,170,700,700⟩ ⟨0,0,170,700,700⟩ (by decide +kernel))
theorem zio:Covers 8 4 8 10 0 (771/64) (389/32):=
 cover_leaf zic ap.1 ap.2
def zid:Plan:=⟨(389/32),(785/64),2,10,8,4,8,10,0,97480091,12861428,910184790,274176,966254976,(687752601859/91622200930467840),⟨0,0,0,0,700,170,700,17⟩⟩
private theorem aq:Valid zid/\yes zid:=
 ub9 zid (by decide +kernel) (ub8 zid ⟨0,0,170,700,700⟩ ⟨0,0,170,700,700⟩ (by decide +kernel))
theorem zip:Covers 8 4 8 10 0 (389/32) (785/64):=
 cover_leaf zid aq.1 aq.2
theorem ziR:Covers 8 4 8 10 0 (771/64) (785/64):=(join zio zip)
def zix:Plan:=⟨(785/64),(799/64),2,10,8,4,8,10,0,97021339,13090804,910184790,274176,966254976,(15253730287/0x73bc694000000),⟨0,0,0,0,700,170,700,17⟩⟩
private theorem aG:Valid zix/\yes zix:=
 ub9 zix (by decide +kernel) (ub8 zix ⟨0,0,170,700,700⟩ ⟨0,0,170,700,700⟩ (by decide +kernel))
theorem ziS:Covers 8 4 8 10 0 (785/64) (799/64):=
 cover_leaf zix aG.1 aG.2
def zi2:Plan:=⟨(799/64),(403/32),2,10,8,4,8,10,0,96791963,13205492,906794900,274176,966254976,(685750493443/91280963429990400),⟨0,0,0,0,700,170,700,17⟩⟩
private theorem a7:Valid zi2/\yes zi2:=
 ub9 zi2 (by decide +kernel) (ub8 zi2 ⟨0,0,170,700,700⟩ ⟨0,0,170,700,700⟩ (by decide +kernel))
theorem zie:Covers 8 4 8 10 0 (799/64) (403/32):=
 cover_leaf zi2 a7.1 a7.2
def zi3:Plan:=⟨(403/32),(813/64),2,10,8,4,8,10,0,96562587,13320180,906794900,274176,966254976,(685083123971/91280963429990400),⟨0,0,0,0,700,170,700,17⟩⟩
private theorem a8:Valid zi3/\yes zi3:=
 ub9 zi3 (by decide +kernel) (ub8 zi3 ⟨0,0,170,700,700⟩ ⟨0,0,170,700,700⟩ (by decide +kernel))
theorem zif:Covers 8 4 8 10 0 (403/32) (813/64):=
 cover_leaf zi3 a8.1 a8.2
theorem ziT:Covers 8 4 8 10 0 (799/64) (813/64):=(join zie zif)
def ziy:Plan:=⟨(813/64),(205/16),2,10,8,4,8,10,0,96333211,13434868,903430166,274176,966254976,(2731842411431/0x50c5e0210000000),⟨0,0,0,0,700,170,700,17⟩⟩
private theorem aH:Valid ziy/\yes ziy:=
 ub9 ziy (by decide +kernel) (ub8 ziy ⟨0,0,170,700,700⟩ ⟨0,0,170,700,700⟩ (by decide +kernel))
theorem ziU:Covers 8 4 8 10 0 (813/64) (205/16):=
 cover_leaf ziy aH.1 aH.2
def ziz:Plan:=⟨(205/16),(827/64),2,10,8,4,8,10,0,96103835,13549556,903430166,274176,966254976,(2729233259431/0x50c5e0210000000),⟨0,0,0,0,700,170,700,17⟩⟩
private theorem aI:Valid ziz/\yes ziz:=
 ub9 ziz (by decide +kernel) (ub8 ziz ⟨0,0,170,700,700⟩ ⟨0,0,170,700,700⟩ (by decide +kernel))
theorem ziV:Covers 8 4 8 10 0 (205/16) (827/64):=
 cover_leaf ziz aI.1 aI.2
theorem ziW:Covers 8 4 8 10 0 (813/64) (827/64):=(join ziU ziV)
def ziA:Plan:=⟨(827/64),(417/32),1,8,8,4,8,10,0,77475230,13664243,1033861811,64512,149625216,(2039205998309/0x8aa6d412c000000),⟨4410,490,490,0,0,4450,0,445⟩⟩
private theorem aJ:Valid ziA/\yes ziA:=
 ub9 ziA (by decide +kernel) (ub8 ziA ⟨0,0,4450,0,0⟩ ⟨490,0,4450,0,0⟩ (by decide +kernel))
theorem ziX:Covers 8 4 8 10 0 (827/64) (417/32):=
 cover_leaf ziA aJ.1 aJ.2
def ziB:Plan:=⟨(417/32),(841/64),1,8,8,4,8,10,0,77360542,13778931,1033861811,64512,149625216,(2037956443877/0x8aa6d412c000000),⟨4410,490,490,0,0,4450,0,445⟩⟩
private theorem aK:Valid ziB/\yes ziB:=
 ub9 ziB (by decide +kernel) (ub8 ziB ⟨0,0,4450,0,0⟩ ⟨490,0,4450,0,0⟩ (by decide +kernel))
theorem ziY:Covers 8 4 8 10 0 (417/32) (841/64):=
 cover_leaf ziB aK.1 aK.2
theorem ziZ:Covers 8 4 8 10 0 (827/64) (841/64):=(join ziX ziY)
def ziC:Plan:=⟨(841/64),(1979/100),0,6,8,4,8,10,0,70891199,20751300,880558496,8064,14599296,(271100640219/0x1a3e20d00000000),⟨819,91,91,0,0,1130,0,113⟩⟩
private theorem aL:Valid ziC/\yes ziC:=
 ub9 ziC (by decide +kernel) (ub8 ziC ⟨0,0,1130,0,0⟩ ⟨91,0,1130,0,0⟩ (by decide +kernel))
theorem zj0:Covers 8 4 8 10 0 (841/64) (1979/100):=
 cover_leaf ziC aL.1 aL.2
theorem KdH:Covers 8 4 8 10 0 (21/2) (1979/100):=(join (join (join ziD (join ziG ziH)) (join (join ziK ziL) (join ziM ziN))) (join (join ziQ (join ziR ziS)) (join (join ziT ziW) (join ziZ zj0))))
