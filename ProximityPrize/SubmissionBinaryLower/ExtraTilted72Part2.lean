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
def uANc:Plan:=⟨(14680048/1048575),(15134081951/1073740800),2,12,12,10,13,14,0,105459393,14779377,821161580,10000000000,42780000000000,(1285698566821/123991246787051520),⟨0,0,0,0,0,4756278172,0,0⟩⟩
private theorem uBLv : Valid uANc ∧ Priced uANc :=
  ub9 uANc (by decide +kernel) (ub8 uANc ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYD:Covers 12 10 13 14 0 (14680048/1048575) (15134081951/1073740800):=
  cover_leaf uANc uBLv.1 uBLv.2
def uANd:Plan:=⟨(15134081951/1073740800),(7265/512),2,12,12,10,13,14,0,105260735,14878706,818401370,10000000000,42780000000000,(2569343506567/247148938065346560),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLw : Valid uANd ∧ Priced uANd :=
  ub9 uANd (by decide +kernel) (ub8 uANd ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYE:Covers 12 10 13 14 0 (15134081951/1073740800) (7265/512):=
  cover_leaf uANd uBLw.1 uBLw.2
theorem uDYC:Covers 12 10 13 14 0 (14680048/1048575) (7265/512):= (join uDYD uDYE)
def uANv:Plan:=⟨(7265/512),(457/32),2,12,12,10,13,14,0,105068223,14974962,818401370,10000000000,42780000000000,(2567353413767/247148938065346560),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBME : Valid uANv ∧ Priced uANv :=
  ub9 uANv (by decide +kernel) (ub8 uANv ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYf:Covers 12 10 13 14 0 (7265/512) (457/32):=
  cover_leaf uANv uBME.1 uBME.2
def uANw:Plan:=⟨(457/32),(7359/512),2,12,12,10,13,14,0,104875711,15071218,815659655,10000000000,42780000000000,(855121106989/82106989286522880),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMF : Valid uANw ∧ Priced uANw :=
  ub9 uANw (by decide +kernel) (ub8 uANw ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYg:Covers 12 10 13 14 0 (457/32) (7359/512):=
  cover_leaf uANw uBMF.1 uBMF.2
theorem uDYe:Covers 12 10 13 14 0 (7265/512) (7359/512):= (join uDYf uDYg)
def uANx:Plan:=⟨(7359/512),(14809/1024),2,12,12,10,13,14,0,104689343,15164402,815659655,10000000000,42780000000000,(1137001703299/109475985715363840),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMG : Valid uANx ∧ Priced uANx :=
  ub9 uANx (by decide +kernel) (ub8 uANx ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYi:Covers 12 10 13 14 0 (7359/512) (14809/1024):=
  cover_leaf uANx uBMG.1 uBMG.2
def uANy:Plan:=⟨(14809/1024),(3725/256),2,12,12,10,13,14,0,104502975,15257586,815659655,10000000000,42780000000000,(1136163233667/109475985715363840),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMH : Valid uANy ∧ Priced uANy :=
  ub9 uANy (by decide +kernel) (ub8 uANy ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYj:Covers 12 10 13 14 0 (14809/1024) (3725/256):=
  cover_leaf uANy uBMH.1 uBMH.2
theorem uDYh:Covers 12 10 13 14 0 (7359/512) (3725/256):= (join uDYi uDYj)
def uANz:Plan:=⟨(3725/256),(3747/256),2,12,12,10,13,14,0,104322751,15347698,812936248,10000000000,42780000000000,(1135352405891/109110456215404544),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMI : Valid uANz ∧ Priced uANz :=
  ub9 uANz (by decide +kernel) (ub8 uANz ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYl:Covers 12 10 13 14 0 (3725/256) (3747/256):=
  cover_leaf uANz uBMI.1 uBMI.2
def uAN0:Plan:=⟨(3747/256),(3769/256),2,12,12,10,13,14,0,104142527,15437810,812936248,10000000000,42780000000000,(1134541578115/109110456215404544),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMJ : Valid uAN0 ∧ Priced uAN0 :=
  ub9 uAN0 (by decide +kernel) (ub8 uAN0 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYm:Covers 12 10 13 14 0 (3747/256) (3769/256):=
  cover_leaf uAN0 uBMJ.1 uBMJ.2
theorem uDYk:Covers 12 10 13 14 0 (3725/256) (3769/256):= (join uDYl uDYm)
def uAN1:Plan:=⟨(3769/256),(15159/1024),2,12,12,10,13,14,0,103972543,15522802,812936248,10000000000,42780000000000,(1133776820099/109110456215404544),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMK : Valid uAN1 ∧ Priced uAN1 :=
  ub9 uAN1 (by decide +kernel) (ub8 uAN1 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYo:Covers 12 10 13 14 0 (3769/256) (15159/1024):=
  cover_leaf uAN1 uBMK.1 uBMK.2
def uAN2:Plan:=⟨(15159/1024),(7621/512),2,12,12,10,13,14,0,103802559,15607794,810230966,10000000000,42780000000000,(5088333220669/489363117352943616),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBML : Valid uAN2 ∧ Priced uAN2 :=
  ub9 uAN2 (by decide +kernel) (ub8 uAN2 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYp:Covers 12 10 13 14 0 (15159/1024) (7621/512):=
  cover_leaf uAN2 uBML.1 uBML.2
theorem uDYn:Covers 12 10 13 14 0 (3769/256) (7621/512):= (join uDYo uDYp)
def uAN3:Plan:=⟨(7621/512),(15321/1024),2,12,12,10,13,14,0,103640767,15688690,810230966,10000000000,42780000000000,(5085122458429/489363117352943616),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMM : Valid uAN3 ∧ Priced uAN3 :=
  ub9 uAN3 (by decide +kernel) (ub8 uAN3 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYr:Covers 12 10 13 14 0 (7621/512) (15321/1024):=
  cover_leaf uAN3 uBMM.1 uBMM.2
def uAN4:Plan:=⟨(15321/1024),(1925/128),2,12,12,10,13,14,0,103478977,15769585,810230966,10000000000,42780000000000,(5081911735879/489363117352943616),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMN : Valid uAN4 ∧ Priced uAN4 :=
  ub9 uAN4 (by decide +kernel) (ub8 uAN4 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYs:Covers 12 10 13 14 0 (15321/1024) (1925/128):=
  cover_leaf uAN4 uBMN.1 uBMN.2
theorem uDYq:Covers 12 10 13 14 0 (7621/512) (1925/128):= (join uDYr uDYs)
def uAN5:Plan:=⟨(1925/128),(15475/1024),2,12,12,10,13,14,0,103325377,15846385,810230966,10000000000,42780000000000,(5078863543879/489363117352943616),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMO : Valid uAN5 ∧ Priced uAN5 :=
  ub9 uAN5 (by decide +kernel) (ub8 uAN5 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYu:Covers 12 10 13 14 0 (1925/128) (15475/1024):=
  cover_leaf uAN5 uBMO.1 uBMO.2
def uAN6:Plan:=⟨(15475/1024),(7775/512),2,12,12,10,13,14,0,103171777,15923185,807543630,10000000000,42780000000000,(5075815351879/487740020757626880),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMP : Valid uAN6 ∧ Priced uAN6 :=
  ub9 uAN6 (by decide +kernel) (ub8 uAN6 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYv:Covers 12 10 13 14 0 (15475/1024) (7775/512):=
  cover_leaf uAN6 uBMP.1 uBMP.2
theorem uDYt:Covers 12 10 13 14 0 (1925/128) (7775/512):= (join uDYu uDYv)
def uAN7:Plan:=⟨(7775/512),(15619/1024),2,12,12,10,13,14,0,103030465,15993841,807543630,10000000000,42780000000000,(75716582317/7279701802352640),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMQ : Valid uAN7 ∧ Priced uAN7 :=
  ub9 uAN7 (by decide +kernel) (ub8 uAN7 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYx:Covers 12 10 13 14 0 (7775/512) (15619/1024):=
  cover_leaf uAN7 uBMQ.1 uBMQ.2
def uAN8:Plan:=⟨(15619/1024),(1961/128),2,12,12,10,13,14,0,102889153,16064497,807543630,10000000000,42780000000000,(5070206678599/487740020757626880),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMR : Valid uAN8 ∧ Priced uAN8 :=
  ub9 uAN8 (by decide +kernel) (ub8 uAN8 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYy:Covers 12 10 13 14 0 (15619/1024) (1961/128):=
  cover_leaf uAN8 uBMR.1 uBMR.2
theorem uDYw:Covers 12 10 13 14 0 (7775/512) (1961/128):= (join uDYx uDYy)
def uAN9:Plan:=⟨(1961/128),(1969/128),2,12,12,10,13,14,0,102758081,16130033,804874062,10000000000,42780000000000,(10115190474785/972255311349940224),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMS : Valid uAN9 ∧ Priced uAN9 :=
  ub9 uAN9 (by decide +kernel) (ub8 uAN9 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDY0:Covers 12 10 13 14 0 (1961/128) (1969/128):=
  cover_leaf uAN9 uBMS.1 uBMS.2
def uAOA:Plan:=⟨(1969/128),(1977/128),2,12,12,10,13,14,0,102627009,16195569,804874062,10000000000,42780000000000,(10110098524193/972255311349940224),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMT : Valid uAOA ∧ Priced uAOA :=
  ub9 uAOA (by decide +kernel) (ub8 uAOA ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDY1:Covers 12 10 13 14 0 (1969/128) (1977/128):=
  cover_leaf uAOA uBMT.1 uBMT.2
theorem uDYz:Covers 12 10 13 14 0 (1961/128) (1977/128):= (join uDY0 uDY1)
def uAOB:Plan:=⟨(1977/128),(3969/256),2,12,12,10,13,14,0,102504129,16257009,804874062,10000000000,42780000000000,(10105324820513/972255311349940224),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMU : Valid uAOB ∧ Priced uAOB :=
  ub9 uAOB (by decide +kernel) (ub8 uAOB ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDY3:Covers 12 10 13 14 0 (1977/128) (3969/256):=
  cover_leaf uAOB uBMU.1 uBMU.2
def uAOC:Plan:=⟨(3969/256),(249/16),2,12,12,10,13,14,0,102381249,16318449,804874062,10000000000,42780000000000,(10100551116833/972255311349940224),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMV : Valid uAOC ∧ Priced uAOC :=
  ub9 uAOC (by decide +kernel) (ub8 uAOC ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDY4:Covers 12 10 13 14 0 (3969/256) (249/16):=
  cover_leaf uAOC uBMV.1 uBMV.2
theorem uDY2:Covers 12 10 13 14 0 (1977/128) (249/16):= (join uDY3 uDY4)
def uANe:Plan:=⟨(249/16),(1999/128),1,10,12,10,13,14,0,80671280,16375793,931068589,10000000000,27962916672768,(293225991965/70293324728107008),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private theorem uBLx : Valid uANe ∧ Priced uANe :=
  ub9 uANe (by decide +kernel) (ub8 uANe ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYG:Covers 12 10 13 14 0 (249/16) (1999/128):=
  cover_leaf uANe uBLx.1 uBLx.2
def uANf:Plan:=⟨(1999/128),(1003/64),1,10,12,10,13,14,0,80613936,16433137,927521658,10000000000,27962916672768,(32571238261/7780615600472064),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private theorem uBLy : Valid uANf ∧ Priced uANf :=
  ub9 uANf (by decide +kernel) (ub8 uANf ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYH:Covers 12 10 13 14 0 (1999/128) (1003/64):=
  cover_leaf uANf uBLy.1 uBLy.2
theorem uDYF:Covers 12 10 13 14 0 (249/16) (1003/64):= (join uDYG uDYH)
def uANg:Plan:=⟨(1003/64),(8057/512),1,10,12,10,13,14,0,80546352,16500721,927521658,10000000000,27962916672768,(97680381791/23341846801416192),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private theorem uBLz : Valid uANg ∧ Priced uANg :=
  ub9 uANg (by decide +kernel) (ub8 uANg ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYJ:Covers 12 10 13 14 0 (1003/64) (8057/512):=
  cover_leaf uANg uBLz.1 uBLz.2
def uANh:Plan:=⟨(8057/512),(4045/256),1,10,12,10,13,14,0,80478768,16568305,927521658,10000000000,27962916672768,(97647048799/23341846801416192),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private theorem uBL0 : Valid uANh ∧ Priced uANh :=
  ub9 uANh (by decide +kernel) (ub8 uANh ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYK:Covers 12 10 13 14 0 (8057/512) (4045/256):=
  cover_leaf uANh uBL0.1 uBL0.2
theorem uDYI:Covers 12 10 13 14 0 (1003/64) (4045/256):= (join uDYJ uDYK)
def uANi:Plan:=⟨(4045/256),(127/8),1,10,12,10,13,14,0,80400944,16646129,924001649,10000000000,27962916672768,(292825996061/69759788623331328),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private theorem uBL1 : Valid uANi ∧ Priced uANi :=
  ub9 uANi (by decide +kernel) (ub8 uANi ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYM:Covers 12 10 13 14 0 (4045/256) (127/8):=
  cover_leaf uANi uBL1.1 uBL1.2
def uANj:Plan:=⟨(127/8),(4083/256),1,10,12,10,13,14,0,80323120,16723953,924001649,10000000000,27962916672768,(292710845725/69759788623331328),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private theorem uBL2 : Valid uANj ∧ Priced uANj :=
  ub9 uANj (by decide +kernel) (ub8 uANj ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYN:Covers 12 10 13 14 0 (127/8) (4083/256):=
  cover_leaf uANj uBL2.1 uBL2.2
theorem uDYL:Covers 12 10 13 14 0 (4045/256) (4083/256):= (join uDYM uDYN)
def uANk:Plan:=⟨(4083/256),(16419/1024),1,10,12,10,13,14,0,80234033,16813040,920508256,10000000000,27962916672768,(36572378785/8687005785391104),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private theorem uBL3 : Valid uANk ∧ Priced uANk :=
  ub9 uANk (by decide +kernel) (ub8 uANk ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYP:Covers 12 10 13 14 0 (4083/256) (16419/1024):=
  cover_leaf uANk uBL3.1 uBL3.2
def uANl:Plan:=⟨(16419/1024),(8253/512),1,10,12,10,13,14,0,80144945,16902128,920508256,10000000000,27962916672768,(36555901681/8687005785391104),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private theorem uBL4 : Valid uANl ∧ Priced uANl :=
  ub9 uANl (by decide +kernel) (ub8 uANl ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYQ:Covers 12 10 13 14 0 (16419/1024) (8253/512):=
  cover_leaf uANl uBL4.1 uBL4.2
theorem uDYO:Covers 12 10 13 14 0 (4083/256) (8253/512):= (join uDYP uDYQ)
def uANm:Plan:=⟨(8253/512),(16603/1024),1,10,12,10,13,14,0,80045617,17001456,917041179,10000000000,27962916672768,(36537530657/8654286341799936),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private theorem uBL5 : Valid uANm ∧ Priced uANm :=
  ub9 uANm (by decide +kernel) (ub8 uANm ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYS:Covers 12 10 13 14 0 (8253/512) (16603/1024):=
  cover_leaf uANm uBL5.1 uBL5.2
def uANn:Plan:=⟨(16603/1024),(4175/256),1,10,12,10,13,14,0,79946289,17100784,917041179,10000000000,27962916672768,(12173053211/2884762113933312),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private theorem uBL6 : Valid uANn ∧ Priced uANn :=
  ub9 uANn (by decide +kernel) (ub8 uANn ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYT:Covers 12 10 13 14 0 (16603/1024) (4175/256):=
  cover_leaf uANn uBL6.1 uBL6.2
theorem uDYR:Covers 12 10 13 14 0 (8253/512) (4175/256):= (join uDYS uDYT)
def uANo:Plan:=⟨(4175/256),(8403/512),1,10,12,10,13,14,0,79837745,17209328,913600121,10000000000,27962916672768,(36499084081/8621812444299264),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private theorem uBL7 : Valid uANo ∧ Priced uANo :=
  ub9 uANo (by decide +kernel) (ub8 uANo ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYV:Covers 12 10 13 14 0 (4175/256) (8403/512):=
  cover_leaf uANo uBL7.1 uBL7.2
def uANp:Plan:=⟨(8403/512),(1057/64),1,10,12,10,13,14,0,79729201,17317872,910184790,10000000000,27962916672768,(36479008529/8589581337231360),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private theorem uBL8 : Valid uANp ∧ Priced uANp :=
  ub9 uANp (by decide +kernel) (ub8 uANp ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYW:Covers 12 10 13 14 0 (8403/512) (1057/64):=
  cover_leaf uANp uBL8.1 uBL8.2
theorem uDYU:Covers 12 10 13 14 0 (4175/256) (1057/64):= (join uDYV uDYW)
def uANq:Plan:=⟨(1057/64),(17031/1024),1,10,12,10,13,14,0,79607345,17439728,910184790,10000000000,27962916672768,(930934583099/219893282233122816),⟨0,0,0,0,0,382306134,0,27307581⟩⟩
private theorem uBL9 : Valid uANq ∧ Priced uANq :=
  ub9 uANq (by decide +kernel) (ub8 uANq ⟨0,0,382306134,0,0⟩ ⟨0,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYY:Covers 12 10 13 14 0 (1057/64) (17031/1024):=
  cover_leaf uANq uBL9.1 uBL9.2
def uANr:Plan:=⟨(17031/1024),(8575/512),1,10,12,10,13,14,0,79485489,17561584,906794900,10000000000,27962916672768,(930373436219/219074312231976960),⟨0,0,0,0,0,382306134,0,27307581⟩⟩
private theorem uBMA : Valid uANr ∧ Priced uANr :=
  ub9 uANr (by decide +kernel) (ub8 uANr ⟨0,0,382306134,0,0⟩ ⟨0,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYZ:Covers 12 10 13 14 0 (17031/1024) (8575/512):=
  cover_leaf uANr uBMA.1 uBMA.2
theorem uDYX:Covers 12 10 13 14 0 (1057/64) (8575/512):= (join uDYY uDYZ)
def uANs:Plan:=⟨(8575/512),(17293/1024),1,10,12,10,13,14,0,79339057,17708016,903430166,10000000000,27962916672768,(4648495584295/1091307098584645632),⟨0,0,0,0,0,382306134,0,27307581⟩⟩
private theorem uBMB : Valid uANs ∧ Priced uANs :=
  ub9 uANs (by decide +kernel) (ub8 uANs ⟨0,0,382306134,0,0⟩ ⟨0,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYb:Covers 12 10 13 14 0 (8575/512) (17293/1024):=
  cover_leaf uANs uBMB.1 uBMB.2
def uANt:Plan:=⟨(17293/1024),(4359/256),1,10,12,10,13,14,0,79192626,17854447,900090311,10000000000,27962916672768,(4645124011945/1087272688835100672),⟨0,0,0,0,0,382306134,0,27307581⟩⟩
private theorem uBMC : Valid uANt ∧ Priced uANt :=
  ub9 uANt (by decide +kernel) (ub8 uANt ⟨0,0,382306134,0,0⟩ ⟨0,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYc:Covers 12 10 13 14 0 (17293/1024) (4359/256):=
  cover_leaf uANt uBMC.1 uBMC.2
theorem uDYa:Covers 12 10 13 14 0 (8575/512) (4359/256):= (join uDYb uDYc)
def uANu:Plan:=⟨(4359/256),(82837421/4194300),0,6,12,10,13,14,0,70891199,20709356,880558496,10000000000,20317499998720,(271100640219/118186560704217088),⟨0,0,0,0,0,1078559028,0,77039931⟩⟩
private theorem uBMD : Valid uANu ∧ Priced uANu :=
  ub9 uANu (by decide +kernel) (ub8 uANu ⟨0,0,1078559028,0,0⟩ ⟨0,0,1078559028,0,0⟩ (by decide +kernel))
theorem uDYd:Covers 12 10 13 14 0 (4359/256) (82837421/4194300):=
  cover_leaf uANu uBMD.1 uBMD.2
theorem uBiw:Covers 12 10 13 14 0 (14680048/1048575) (82837421/4194300):= (join (join (join (join uDYC uDYe) (join uDYh uDYk)) (join (join uDYn uDYq) (join uDYt (join uDYw uDYz)))) (join (join (join uDY2 uDYF) (join uDYI (join uDYL uDYO))) (join (join uDYR uDYU) (join uDYX (join uDYa uDYd)))))
