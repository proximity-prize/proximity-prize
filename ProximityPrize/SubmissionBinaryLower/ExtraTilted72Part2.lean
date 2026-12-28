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
def zgb:Plan:=⟨(14680048/1048575),(15134081951/1073740800),2,12,12,10,13,14,0,105459393,14779377,821161580,1000000000,4278000000000,(1285698566821/0x1b88161cc000000),⟨0,0,0,0,0,474435379,0,0⟩⟩
private theorem a7:Valid zgb/\yes zgb:=
 ub9 zgb (by decide +kernel) (ub8 zgb ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zgN:Covers 12 10 13 14 0 (14680048/1048575) (15134081951/1073740800):=
 cover_leaf zgb a7.1 a7.2
def zgc:Plan:=⟨(15134081951/1073740800),(7265/512),2,12,12,10,13,14,0,105260735,14878706,818401370,1000000000,4278000000000,(2569343506567/0x36e0ca654000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem a8:Valid zgc/\yes zgc:=
 ub9 zgc (by decide +kernel) (ub8 zgc ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zgO:Covers 12 10 13 14 0 (15134081951/1073740800) (7265/512):=
 cover_leaf zgc a8.1 a8.2
theorem zgP:Covers 12 10 13 14 0 (14680048/1048575) (7265/512):=(join zgN zgO)
def zgd:Plan:=⟨(7265/512),(457/32),2,12,12,10,13,14,0,105068223,14974962,818401370,1000000000,4278000000000,(2567353413767/0x36e0ca654000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem a9:Valid zgd/\yes zgd:=
 ub9 zgd (by decide +kernel) (ub8 zgd ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zgQ:Covers 12 10 13 14 0 (7265/512) (457/32):=
 cover_leaf zgd a9.1 a9.2
def zge:Plan:=⟨(457/32),(7359/512),2,12,12,10,13,14,0,104875711,15071218,815659655,1000000000,4278000000000,(855121106989/82106989286522880),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem ab:Valid zge/\yes zge:=
 ub9 zge (by decide +kernel) (ub8 zge ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zgR:Covers 12 10 13 14 0 (457/32) (7359/512):=
 cover_leaf zge ab.1 ab.2
theorem zgS:Covers 12 10 13 14 0 (7265/512) (7359/512):=(join zgQ zgR)
def zgf:Plan:=⟨(7359/512),(14809/1024),2,12,12,10,13,14,0,104689343,15164402,815659655,1000000000,4278000000000,(1137001703299/0x184efd438000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem ai:Valid zgf/\yes zgf:=
 ub9 zgf (by decide +kernel) (ub8 zgf ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zgT:Covers 12 10 13 14 0 (7359/512) (14809/1024):=
 cover_leaf zgf ai.1 ai.2
def zgh:Plan:=⟨(14809/1024),(3725/256),2,12,12,10,13,14,0,104502975,15257586,815659655,1000000000,4278000000000,(1136163233667/0x184efd438000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem aj:Valid zgh/\yes zgh:=
 ub9 zgh (by decide +kernel) (ub8 zgh ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zgU:Covers 12 10 13 14 0 (14809/1024) (3725/256):=
 cover_leaf zgh aj.1 aj.2
theorem zgV:Covers 12 10 13 14 0 (7359/512) (3725/256):=(join zgT zgU)
def zgi:Plan:=⟨(3725/256),(3747/256),2,12,12,10,13,14,0,104322751,15347698,812936248,1000000000,4278000000000,(1135352405891/0x183a361c0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem ak:Valid zgi/\yes zgi:=
 ub9 zgi (by decide +kernel) (ub8 zgi ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zgW:Covers 12 10 13 14 0 (3725/256) (3747/256):=
 cover_leaf zgi ak.1 ak.2
def zgj:Plan:=⟨(3747/256),(3769/256),2,12,12,10,13,14,0,104142527,15437810,812936248,1000000000,4278000000000,(1134541578115/0x183a361c0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem al:Valid zgj/\yes zgj:=
 ub9 zgj (by decide +kernel) (ub8 zgj ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zgX:Covers 12 10 13 14 0 (3747/256) (3769/256):=
 cover_leaf zgj al.1 al.2
theorem zgY:Covers 12 10 13 14 0 (3725/256) (3769/256):=(join zgW zgX)
def zgk:Plan:=⟨(3769/256),(15159/1024),2,12,12,10,13,14,0,103972543,15522802,812936248,1000000000,4278000000000,(1133776820099/0x183a361c0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem am:Valid zgk/\yes zgk:=
 ub9 zgk (by decide +kernel) (ub8 zgk ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zgZ:Covers 12 10 13 14 0 (3769/256) (15159/1024):=
 cover_leaf zgk am.1 am.2
def zgl:Plan:=⟨(15159/1024),(7621/512),2,12,12,10,13,14,0,103802559,15607794,810230966,1000000000,4278000000000,(5088333220669/0x6ca912998000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem ao:Valid zgl/\yes zgl:=
 ub9 zgl (by decide +kernel) (ub8 zgl ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zh0:Covers 12 10 13 14 0 (15159/1024) (7621/512):=
 cover_leaf zgl ao.1 ao.2
theorem zh1:Covers 12 10 13 14 0 (3769/256) (7621/512):=(join zgZ zh0)
def zgm:Plan:=⟨(7621/512),(15321/1024),2,12,12,10,13,14,0,103640767,15688690,810230966,1000000000,4278000000000,(5085122458429/0x6ca912998000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem ap:Valid zgm/\yes zgm:=
 ub9 zgm (by decide +kernel) (ub8 zgm ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zh2:Covers 12 10 13 14 0 (7621/512) (15321/1024):=
 cover_leaf zgm ap.1 ap.2
def zgn:Plan:=⟨(15321/1024),(1925/128),2,12,12,10,13,14,0,103478977,15769585,810230966,1000000000,4278000000000,(5081911735879/0x6ca912998000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem aq:Valid zgn/\yes zgn:=
 ub9 zgn (by decide +kernel) (ub8 zgn ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zh3:Covers 12 10 13 14 0 (15321/1024) (1925/128):=
 cover_leaf zgn aq.1 aq.2
theorem zh4:Covers 12 10 13 14 0 (7621/512) (1925/128):=(join zh2 zh3)
def zgo:Plan:=⟨(1925/128),(15475/1024),2,12,12,10,13,14,0,103325377,15846385,810230966,1000000000,4278000000000,(5078863543879/0x6ca912998000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem av:Valid zgo/\yes zgo:=
 ub9 zgo (by decide +kernel) (ub8 zgo ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zh5:Covers 12 10 13 14 0 (1925/128) (15475/1024):=
 cover_leaf zgo av.1 av.2
def zgp:Plan:=⟨(15475/1024),(7775/512),2,12,12,10,13,14,0,103171777,15923185,807543630,1000000000,4278000000000,(5075815351879/0x6c4ccf6f8000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem aw:Valid zgp/\yes zgp:=
 ub9 zgp (by decide +kernel) (ub8 zgp ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zh6:Covers 12 10 13 14 0 (15475/1024) (7775/512):=
 cover_leaf zgp aw.1 aw.2
theorem zh7:Covers 12 10 13 14 0 (1925/128) (7775/512):=(join zh5 zh6)
def zgq:Plan:=⟨(7775/512),(15619/1024),2,12,12,10,13,14,0,103030465,15993841,807543630,1000000000,4278000000000,(75716582317/7279701802352640),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem aA:Valid zgq/\yes zgq:=
 ub9 zgq (by decide +kernel) (ub8 zgq ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zh8:Covers 12 10 13 14 0 (7775/512) (15619/1024):=
 cover_leaf zgq aA.1 aA.2
def zgr:Plan:=⟨(15619/1024),(1961/128),2,12,12,10,13,14,0,102889153,16064497,807543630,1000000000,4278000000000,(5070206678599/0x6c4ccf6f8000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem aB:Valid zgr/\yes zgr:=
 ub9 zgr (by decide +kernel) (ub8 zgr ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zh9:Covers 12 10 13 14 0 (15619/1024) (1961/128):=
 cover_leaf zgr aB.1 aB.2
theorem zha:Covers 12 10 13 14 0 (7775/512) (1961/128):=(join zh8 zh9)
def zgs:Plan:=⟨(1961/128),(1969/128),2,12,12,10,13,14,0,102758081,16130033,804874062,1000000000,4278000000000,(0x9332055c821/0xd7e250df0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem aC:Valid zgs/\yes zgs:=
 ub9 zgs (by decide +kernel) (ub8 zgs ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zhb:Covers 12 10 13 14 0 (1961/128) (1969/128):=
 cover_leaf zgs aC.1 aC.2
def zgt:Plan:=⟨(1969/128),(1977/128),2,12,12,10,13,14,0,102627009,16195569,804874062,1000000000,4278000000000,(0x931f0d4c821/0xd7e250df0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem aD:Valid zgt/\yes zgt:=
 ub9 zgt (by decide +kernel) (ub8 zgt ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zhc:Covers 12 10 13 14 0 (1969/128) (1977/128):=
 cover_leaf zgt aD.1 aD.2
theorem zhd:Covers 12 10 13 14 0 (1961/128) (1977/128):=(join zhb zhc)
def zgu:Plan:=⟨(1977/128),(3969/256),2,12,12,10,13,14,0,102504129,16257009,804874062,1000000000,4278000000000,(0x930d44bd821/0xd7e250df0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem aF:Valid zgu/\yes zgu:=
 ub9 zgu (by decide +kernel) (ub8 zgu ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zhe:Covers 12 10 13 14 0 (1977/128) (3969/256):=
 cover_leaf zgu aF.1 aF.2
def zgv:Plan:=⟨(3969/256),(249/16),2,12,12,10,13,14,0,102381249,16318449,804874062,1000000000,4278000000000,(0x92fb7c2e821/0xd7e250df0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem aG:Valid zgv/\yes zgv:=
 ub9 zgv (by decide +kernel) (ub8 zgv ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zhf:Covers 12 10 13 14 0 (3969/256) (249/16):=
 cover_leaf zgv aG.1 aG.2
theorem zhg:Covers 12 10 13 14 0 (1977/128) (249/16):=(join zhe zhf)
def zgw:Plan:=⟨(249/16),(1999/128),1,10,12,10,13,14,0,80671280,16375793,931068589,1000000000,2796291663744,(293225991965/0xf9bb680a800000),⟨262586806,23871528,23871528,0,0,38230614,0,2730759⟩⟩
private theorem aH:Valid zgw/\yes zgw:=
 ub9 zgw (by decide +kernel) (ub8 zgw ⟨0,0,38230614,0,0⟩ ⟨23871528,0,38230614,0,0⟩ (by decide +kernel))
theorem zhh:Covers 12 10 13 14 0 (249/16) (1999/128):=
 cover_leaf zgw aH.1 aH.2
def zgx:Plan:=⟨(1999/128),(1003/64),1,10,12,10,13,14,0,80613936,16433137,927521658,1000000000,2796291663744,(32571238261/7780615600472064),⟨262586806,23871528,23871528,0,0,38230614,0,2730759⟩⟩
private theorem aI:Valid zgx/\yes zgx:=
 ub9 zgx (by decide +kernel) (ub8 zgx ⟨0,0,38230614,0,0⟩ ⟨23871528,0,38230614,0,0⟩ (by decide +kernel))
theorem zhi:Covers 12 10 13 14 0 (1999/128) (1003/64):=
 cover_leaf zgx aI.1 aI.2
theorem zhj:Covers 12 10 13 14 0 (249/16) (1003/64):=(join zhh zhi)
def zgy:Plan:=⟨(1003/64),(8057/512),1,10,12,10,13,14,0,80546352,16500721,927521658,1000000000,2796291663744,(97680381791/0x52ed4937000000),⟨262586806,23871528,23871528,0,0,38230614,0,2730759⟩⟩
private theorem aJ:Valid zgy/\yes zgy:=
 ub9 zgy (by decide +kernel) (ub8 zgy ⟨0,0,38230614,0,0⟩ ⟨23871528,0,38230614,0,0⟩ (by decide +kernel))
theorem zhk:Covers 12 10 13 14 0 (1003/64) (8057/512):=
 cover_leaf zgy aJ.1 aJ.2
def zgz:Plan:=⟨(8057/512),(4045/256),1,10,12,10,13,14,0,80478768,16568305,927521658,1000000000,2796291663744,(97647048799/0x52ed4937000000),⟨262586806,23871528,23871528,0,0,38230614,0,2730759⟩⟩
private theorem aK:Valid zgz/\yes zgz:=
 ub9 zgz (by decide +kernel) (ub8 zgz ⟨0,0,38230614,0,0⟩ ⟨23871528,0,38230614,0,0⟩ (by decide +kernel))
theorem zhl:Covers 12 10 13 14 0 (8057/512) (4045/256):=
 cover_leaf zgz aK.1 aK.2
theorem zhm:Covers 12 10 13 14 0 (1003/64) (4045/256):=(join zhk zhl)
def zgA:Plan:=⟨(4045/256),(127/8),1,10,12,10,13,14,0,80400944,16646129,924001649,1000000000,2796291663744,(292825996061/0xf7d6287c800000),⟨262586806,23871528,23871528,0,0,38230614,0,2730759⟩⟩
private theorem aL:Valid zgA/\yes zgA:=
 ub9 zgA (by decide +kernel) (ub8 zgA ⟨0,0,38230614,0,0⟩ ⟨23871528,0,38230614,0,0⟩ (by decide +kernel))
theorem zhn:Covers 12 10 13 14 0 (4045/256) (127/8):=
 cover_leaf zgA aL.1 aL.2
def zgB:Plan:=⟨(127/8),(4083/256),1,10,12,10,13,14,0,80323120,16723953,924001649,1000000000,2796291663744,(292710845725/0xf7d6287c800000),⟨262586806,23871528,23871528,0,0,38230614,0,2730759⟩⟩
private theorem aM:Valid zgB/\yes zgB:=
 ub9 zgB (by decide +kernel) (ub8 zgB ⟨0,0,38230614,0,0⟩ ⟨23871528,0,38230614,0,0⟩ (by decide +kernel))
theorem zho:Covers 12 10 13 14 0 (127/8) (4083/256):=
 cover_leaf zgB aM.1 aM.2
theorem zhp:Covers 12 10 13 14 0 (4045/256) (4083/256):=(join zhn zho)
def zgC:Plan:=⟨(4083/256),(16419/1024),1,10,12,10,13,14,0,80234033,16813040,920508256,1000000000,2796291663744,(36572378785/8687005785391104),⟨262586806,23871528,23871528,0,0,38230614,0,2730759⟩⟩
private theorem aN:Valid zgC/\yes zgC:=
 ub9 zgC (by decide +kernel) (ub8 zgC ⟨0,0,38230614,0,0⟩ ⟨23871528,0,38230614,0,0⟩ (by decide +kernel))
theorem zhq:Covers 12 10 13 14 0 (4083/256) (16419/1024):=
 cover_leaf zgC aN.1 aN.2
def zgD:Plan:=⟨(16419/1024),(8253/512),1,10,12,10,13,14,0,80144945,16902128,920508256,1000000000,2796291663744,(36555901681/8687005785391104),⟨262586806,23871528,23871528,0,0,38230614,0,2730759⟩⟩
private theorem aO:Valid zgD/\yes zgD:=
 ub9 zgD (by decide +kernel) (ub8 zgD ⟨0,0,38230614,0,0⟩ ⟨23871528,0,38230614,0,0⟩ (by decide +kernel))
theorem zhr:Covers 12 10 13 14 0 (16419/1024) (8253/512):=
 cover_leaf zgD aO.1 aO.2
theorem zhs:Covers 12 10 13 14 0 (4083/256) (8253/512):=(join zhq zhr)
def zgE:Plan:=⟨(8253/512),(16603/1024),1,10,12,10,13,14,0,80045617,17001456,917041179,1000000000,2796291663744,(36537530657/8654286341799936),⟨262586806,23871528,23871528,0,0,38230614,0,2730759⟩⟩
private theorem aP:Valid zgE/\yes zgE:=
 ub9 zgE (by decide +kernel) (ub8 zgE ⟨0,0,38230614,0,0⟩ ⟨23871528,0,38230614,0,0⟩ (by decide +kernel))
theorem zht:Covers 12 10 13 14 0 (8253/512) (16603/1024):=
 cover_leaf zgE aP.1 aP.2
def zgF:Plan:=⟨(16603/1024),(4175/256),1,10,12,10,13,14,0,79946289,17100784,917041179,1000000000,2796291663744,(12173053211/0xa3fad05100000),⟨262586806,23871528,23871528,0,0,38230614,0,2730759⟩⟩
private theorem aQ:Valid zgF/\yes zgF:=
 ub9 zgF (by decide +kernel) (ub8 zgF ⟨0,0,38230614,0,0⟩ ⟨23871528,0,38230614,0,0⟩ (by decide +kernel))
theorem zhu:Covers 12 10 13 14 0 (16603/1024) (4175/256):=
 cover_leaf zgF aQ.1 aQ.2
theorem zhv:Covers 12 10 13 14 0 (8253/512) (4175/256):=(join zht zhu)
def zgG:Plan:=⟨(4175/256),(8403/512),1,10,12,10,13,14,0,79837745,17209328,913600121,1000000000,2796291663744,(36499084081/8621812444299264),⟨262586806,23871528,23871528,0,0,38230614,0,2730759⟩⟩
private theorem aR:Valid zgG/\yes zgG:=
 ub9 zgG (by decide +kernel) (ub8 zgG ⟨0,0,38230614,0,0⟩ ⟨23871528,0,38230614,0,0⟩ (by decide +kernel))
theorem zhw:Covers 12 10 13 14 0 (4175/256) (8403/512):=
 cover_leaf zgG aR.1 aR.2
def zgH:Plan:=⟨(8403/512),(1057/64),1,10,12,10,13,14,0,79729201,17317872,910184790,1000000000,2796291663744,(36479008529/8589581337231360),⟨262586806,23871528,23871528,0,0,38230614,0,2730759⟩⟩
private theorem aS:Valid zgH/\yes zgH:=
 ub9 zgH (by decide +kernel) (ub8 zgH ⟨0,0,38230614,0,0⟩ ⟨23871528,0,38230614,0,0⟩ (by decide +kernel))
theorem zhx:Covers 12 10 13 14 0 (8403/512) (1057/64):=
 cover_leaf zgH aS.1 aS.2
theorem zhy:Covers 12 10 13 14 0 (4175/256) (1057/64):=(join zhw zhx)
def zgI:Plan:=⟨(1057/64),(17031/1024),1,10,12,10,13,14,0,79607345,17439728,910184790,1000000000,2796291660544,(930934583099/0x30d37c670000000),⟨0,0,0,0,0,38230614,0,2730759⟩⟩
private theorem aT:Valid zgI/\yes zgI:=
 ub9 zgI (by decide +kernel) (ub8 zgI ⟨0,0,38230614,0,0⟩ ⟨0,0,38230614,0,0⟩ (by decide +kernel))
theorem zhz:Covers 12 10 13 14 0 (1057/64) (17031/1024):=
 cover_leaf zgI aT.1 aT.2
def zgJ:Plan:=⟨(17031/1024),(8575/512),1,10,12,10,13,14,0,79485489,17561584,906794900,1000000000,2796291660544,(930373436219/0x30a4eed20000000),⟨0,0,0,0,0,38230614,0,2730759⟩⟩
private theorem aU:Valid zgJ/\yes zgJ:=
 ub9 zgJ (by decide +kernel) (ub8 zgJ ⟨0,0,38230614,0,0⟩ ⟨0,0,38230614,0,0⟩ (by decide +kernel))
theorem zhA:Covers 12 10 13 14 0 (17031/1024) (8575/512):=
 cover_leaf zgJ aU.1 aU.2
theorem zhB:Covers 12 10 13 14 0 (1057/64) (8575/512):=(join zhz zhA)
def zgK:Plan:=⟨(8575/512),(17293/1024),1,10,12,10,13,14,0,79339057,17708016,903430166,1000000000,2796291660544,(4648495584295/0xf251a0630000000),⟨0,0,0,0,0,38230614,0,2730759⟩⟩
private theorem aV:Valid zgK/\yes zgK:=
 ub9 zgK (by decide +kernel) (ub8 zgK ⟨0,0,38230614,0,0⟩ ⟨0,0,38230614,0,0⟩ (by decide +kernel))
theorem zhC:Covers 12 10 13 14 0 (8575/512) (17293/1024):=
 cover_leaf zgK aV.1 aV.2
def zgL:Plan:=⟨(17293/1024),(4359/256),1,10,12,10,13,14,0,79192626,17854447,900090311,1000000000,2796291660544,(4645124011945/0xf16c4bff8000000),⟨0,0,0,0,0,38230614,0,2730759⟩⟩
private theorem aW:Valid zgL/\yes zgL:=
 ub9 zgL (by decide +kernel) (ub8 zgL ⟨0,0,38230614,0,0⟩ ⟨0,0,38230614,0,0⟩ (by decide +kernel))
theorem zhD:Covers 12 10 13 14 0 (17293/1024) (4359/256):=
 cover_leaf zgL aW.1 aW.2
theorem zhE:Covers 12 10 13 14 0 (8575/512) (4359/256):=(join zhC zhD)
def zgM:Plan:=⟨(4359/256),(82837421/4194300),0,6,12,10,13,14,0,70891199,20709356,880558496,1000000000,2031749998720,(271100640219/0x1a3e20d00000000),⟨0,0,0,0,0,107855903,0,7703994⟩⟩
private theorem aX:Valid zgM/\yes zgM:=
 ub9 zgM (by decide +kernel) (ub8 zgM ⟨0,0,107855903,0,0⟩ ⟨0,0,107855903,0,0⟩ (by decide +kernel))
theorem zhF:Covers 12 10 13 14 0 (4359/256) (82837421/4194300):=
 cover_leaf zgM aX.1 aX.2
theorem KdF:Covers 12 10 13 14 0 (14680048/1048575) (82837421/4194300):=(join (join (join (join zgP zgS) (join zgV zgY)) (join (join zh1 zh4) (join zh7 (join zha zhd)))) (join (join (join zhg zhj) (join zhm (join zhp zhs))) (join (join zhv zhy) (join zhB (join zhE zhF)))))
