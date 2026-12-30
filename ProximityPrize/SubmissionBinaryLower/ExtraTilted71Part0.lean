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
def uAL0:Plan:=⟨(13631473/1048575),(14081312651/1073740800),2,10,10,6,12,13,0,95680703,13751282,899585970,10000000000,35260000007744,(2724420132931/0x506de38b0000000),⟨78125000,8680556,8680556,0,37522401,4277986846,0,0⟩⟩
private lemma uBKJ:Valid uAL0 /\ Priced uAL0 :=
  ub9 uAL0 (by decide +kernel) (ub8 uAL0 ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
lemma uDVq:Covers 10 6 12 13 0 (13631473/1048575) (14081312651/1073740800):=
  cover_leaf uAL0 uBKJ.1 uBKJ.2
def uAL1:Plan:=⟨(14081312651/1073740800),(6773/512),2,10,10,6,12,13,0,95441085,13871091,899585970,10000000000,35260000007744,(47749025933/6354757107056640),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private lemma uBKK:Valid uAL1 /\ Priced uAL1 :=
  ub9 uAL1 (by decide +kernel) (ub8 uAL1 ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
lemma uDVr:Covers 10 6 12 13 0 (14081312651/1073740800) (6773/512):=
  cover_leaf uAL1 uBKK.1 uBKK.2
lemma uDVp:Covers 10 6 12 13 0 (13631473/1048575) (6773/512):=(join uDVq uDVr)
def uAMM:Plan:=⟨(6773/512),(6829/512),2,10,10,6,12,13,0,95211709,13985779,896272575,10000000000,35260000007744,(4070116824533/0x783313adc000000),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private lemma uBKf:Valid uAMM /\ Priced uAMM :=
  ub9 uAMM (by decide +kernel) (ub8 uAMM ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
lemma uDWN:Covers 10 6 12 13 0 (6773/512) (6829/512):=
  cover_leaf uAMM uBKf.1 uBKf.2
def uAMN:Plan:=⟨(6829/512),(6885/512),2,10,10,6,12,13,0,94982333,14100467,896272575,10000000000,35260000007744,(4066287392213/0x783313adc000000),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private lemma uBKg:Valid uAMN /\ Priced uAMN :=
  ub9 uAMN (by decide +kernel) (ub8 uAMN ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
lemma uDWO:Covers 10 6 12 13 0 (6829/512) (6885/512):=
  cover_leaf uAMN uBKg.1 uBKg.2
lemma uDWM:Covers 10 6 12 13 0 (6773/512) (6885/512):=(join uDWN uDWO)
def uAMX:Plan:=⟨(6885/512),(3469/256),2,10,10,6,12,13,0,94765245,14209011,892983498,10000000000,35260000007744,(369333009823/0xae31ae38000000),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private lemma uBKq:Valid uAMX /\ Priced uAMX :=
  ub9 uAMX (by decide +kernel) (ub8 uAMX ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
lemma uDWd:Covers 10 6 12 13 0 (6885/512) (3469/256):=
  cover_leaf uAMX uBKq.1 uBKq.2
def uAMY:Plan:=⟨(3469/256),(6991/512),2,10,10,6,12,13,0,94548157,14317555,892983498,10000000000,35260000007744,(4059038823893/0x77c227c68000000),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private lemma uBKr:Valid uAMY /\ Priced uAMY :=
  ub9 uAMY (by decide +kernel) (ub8 uAMY ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
lemma uDWe:Covers 10 6 12 13 0 (3469/256) (6991/512):=
  cover_leaf uAMY uBKr.1 uBKr.2
lemma uDWc:Covers 10 6 12 13 0 (6885/512) (6991/512):=(join uDWd uDWe)
def uAMZ:Plan:=⟨(6991/512),(14081/1024),2,10,10,6,12,13,0,94345405,14418931,892983498,10000000000,35260000007744,(8094541442401/0xef844f8d0000000),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private lemma uBKs:Valid uAMZ /\ Priced uAMZ :=
  ub9 uAMZ (by decide +kernel) (ub8 uAMZ ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
lemma uDWg:Covers 10 6 12 13 0 (6991/512) (14081/1024):=
  cover_leaf uAMZ uBKs.1 uBKs.2
def uAMa:Plan:=⟨(14081/1024),(3545/256),2,10,10,6,12,13,0,94142653,14520307,889718473,10000000000,35260000007744,(1155418282327/0x221772138000000),⟨0,0,0,0,37522401,37522401,0,0⟩⟩
private lemma uBKt:Valid uAMa /\ Priced uAMa :=
  ub9 uAMa (by decide +kernel) (ub8 uAMa ⟨0,0,37522401,0,37522401⟩ ⟨0,0,37522401,0,37522401⟩ (by decide +kernel))
lemma uDWh:Covers 10 6 12 13 0 (14081/1024) (3545/256):=
  cover_leaf uAMa uBKt.1 uBKt.2
lemma uDWf:Covers 10 6 12 13 0 (6991/512) (3545/256):=(join uDWg uDWh)
def uAMb:Plan:=⟨(3545/256),(7139/512),2,12,10,6,12,13,0,105755229,14620659,820701465,10000000000,42780000000000,(643613834573/0xdc2118f0800000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBKu:Valid uAMb /\ Priced uAMb :=
  ub9 uAMb (by decide +kernel) (ub8 uAMb ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDWj:Covers 10 6 12 13 0 (3545/256) (7139/512):=
  cover_leaf uAMb uBKu.1 uBKu.2
def uAMc:Plan:=⟨(7139/512),(1797/128),2,12,10,6,12,13,0,105554527,14721010,820701465,10000000000,42780000000000,(857460193789/82614514498928640),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBKv:Valid uAMc /\ Priced uAMc :=
  ub9 uAMc (by decide +kernel) (ub8 uAMc ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDWk:Covers 10 6 12 13 0 (7139/512) (1797/128):=
  cover_leaf uAMc uBKv.1 uBKv.2
lemma uDWi:Covers 10 6 12 13 0 (3545/256) (1797/128):=(join uDWj uDWk)
def uAMd:Plan:=⟨(1797/128),(1809/128),2,12,10,6,12,13,0,105357919,14819314,817942802,10000000000,42780000000000,(285594238463/0x6181a224000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBKw:Valid uAMd /\ Priced uAMd :=
  ub9 uAMd (by decide +kernel) (ub8 uAMd ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDWm:Covers 10 6 12 13 0 (1797/128) (1809/128):=
  cover_leaf uAMd uBKw.1 uBKw.2
def uAMe:Plan:=⟨(1809/128),(1821/128),2,12,10,6,12,13,0,105161311,14917618,817942802,10000000000,42780000000000,(856105236989/82336818388795392),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBKx:Valid uAMe /\ Priced uAMe :=
  ub9 uAMe (by decide +kernel) (ub8 uAMe ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDWn:Covers 10 6 12 13 0 (1809/128) (1821/128):=
  cover_leaf uAMe uBKx.1 uBKx.2
lemma uDWl:Covers 10 6 12 13 0 (1797/128) (1821/128):=(join uDWm uDWn)
def uAMf:Plan:=⟨(1821/128),(14661/1024),2,12,10,6,12,13,0,104970847,15012850,817942802,10000000000,42780000000000,(285149643263/0x6181a224000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBKy:Valid uAMf /\ Priced uAMf :=
  ub9 uAMf (by decide +kernel) (ub8 uAMf ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDWp:Covers 10 6 12 13 0 (1821/128) (14661/1024):=
  cover_leaf uAMf uBKy.1 uBKy.2
def uAMg:Plan:=⟨(14661/1024),(7377/512),2,12,10,6,12,13,0,104780383,15108082,815202622,10000000000,42780000000000,(1137411292259/0x184b809f0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBKz:Valid uAMg /\ Priced uAMg :=
  ub9 uAMg (by decide +kernel) (ub8 uAMg ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDWq:Covers 10 6 12 13 0 (14661/1024) (7377/512):=
  cover_leaf uAMg uBKz.1 uBKz.2
lemma uDWo:Covers 10 6 12 13 0 (1821/128) (7377/512):=(join uDWp uDWq)
def uAMh:Plan:=⟨(7377/512),(14845/1024),2,12,10,6,12,13,0,104594015,15201266,815202622,10000000000,42780000000000,(1136572822627/0x184b809f0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBK0:Valid uAMh /\ Priced uAMh :=
  ub9 uAMh (by decide +kernel) (ub8 uAMh ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDWs:Covers 10 6 12 13 0 (7377/512) (14845/1024):=
  cover_leaf uAMh uBK0.1 uBK0.2
def uAMi:Plan:=⟨(14845/1024),(1867/128),2,12,10,6,12,13,0,104407647,15294450,815202622,10000000000,42780000000000,(1135734352995/0x184b809f0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBK1:Valid uAMi /\ Priced uAMi :=
  ub9 uAMi (by decide +kernel) (ub8 uAMi ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDWt:Covers 10 6 12 13 0 (14845/1024) (1867/128):=
  cover_leaf uAMi uBK1.1 uBK1.2
lemma uDWr:Covers 10 6 12 13 0 (7377/512) (1867/128):=(join uDWs uDWt)
def uAMj:Plan:=⟨(1867/128),(15023/1024),2,12,10,6,12,13,0,104229471,15383538,812480741,10000000000,42780000000000,(1134932739171/0x1836bc728000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBK2:Valid uAMj /\ Priced uAMj :=
  ub9 uAMj (by decide +kernel) (ub8 uAMj ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDWv:Covers 10 6 12 13 0 (1867/128) (15023/1024):=
  cover_leaf uAMj uBK2.1 uBK2.2
def uAMk:Plan:=⟨(15023/1024),(7555/512),2,12,10,6,12,13,0,104051295,15472626,812480741,10000000000,42780000000000,(1134131125347/0x1836bc728000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBK3:Valid uAMk /\ Priced uAMk :=
  ub9 uAMk (by decide +kernel) (ub8 uAMk ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDWw:Covers 10 6 12 13 0 (15023/1024) (7555/512):=
  cover_leaf uAMk uBK3.1 uBK3.2
lemma uDWu:Covers 10 6 12 13 0 (1867/128) (7555/512):=(join uDWv uDWw)
def uAMl:Plan:=⟨(7555/512),(1899/128),2,12,10,6,12,13,0,103883359,15556594,812480741,10000000000,42780000000000,(1133375581283/0x1836bc728000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBK4:Valid uAMl /\ Priced uAMl :=
  ub9 uAMl (by decide +kernel) (ub8 uAMl ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDWy:Covers 10 6 12 13 0 (7555/512) (1899/128):=
  cover_leaf uAMl uBK4.1 uBK4.2
def uAMm:Plan:=⟨(1899/128),(7637/512),2,12,10,6,12,13,0,103715423,15640562,809776976,10000000000,42780000000000,(5086604006749/0x6c997c740000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBK5:Valid uAMm /\ Priced uAMm :=
  ub9 uAMm (by decide +kernel) (ub8 uAMm ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDWz:Covers 10 6 12 13 0 (1899/128) (7637/512):=
  cover_leaf uAMm uBK5.1 uBK5.2
lemma uDWx:Covers 10 6 12 13 0 (7555/512) (7637/512):=(join uDWy uDWz)
def uAL2:Plan:=⟨(7637/512),(15353/1024),2,12,10,6,12,13,0,103553631,15721458,809776976,10000000000,42780000000000,(5083393244509/0x6c997c740000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBKL:Valid uAL2 /\ Priced uAL2 :=
  ub9 uAL2 (by decide +kernel) (ub8 uAL2 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDVt:Covers 10 6 12 13 0 (7637/512) (15353/1024):=
  cover_leaf uAL2 uBKL.1 uBKL.2
def uAL3:Plan:=⟨(15353/1024),(1929/128),2,12,10,6,12,13,0,103391841,15802353,809776976,10000000000,42780000000000,(5080182521959/0x6c997c740000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBKM:Valid uAL3 /\ Priced uAL3 :=
  ub9 uAL3 (by decide +kernel) (ub8 uAL3 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDVu:Covers 10 6 12 13 0 (15353/1024) (1929/128):=
  cover_leaf uAL3 uBKM.1 uBKM.2
lemma uDVs:Covers 10 6 12 13 0 (7637/512) (1929/128):=(join uDVt uDVu)
def uAL4:Plan:=⟨(1929/128),(7753/512),2,12,10,6,12,13,0,103240289,15878129,807091145,10000000000,42780000000000,(5077174972519/0x6c3d46844000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBKN:Valid uAL4 /\ Priced uAL4 :=
  ub9 uAL4 (by decide +kernel) (ub8 uAL4 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDVw:Covers 10 6 12 13 0 (1929/128) (7753/512):=
  cover_leaf uAL4 uBKN.1 uBKN.2
def uAL5:Plan:=⟨(7753/512),(3895/256),2,12,10,6,12,13,0,103088737,15953905,807091145,10000000000,42780000000000,(5074167423079/0x6c3d46844000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBKO:Valid uAL5 /\ Priced uAL5 :=
  ub9 uAL5 (by decide +kernel) (ub8 uAL5 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDVx:Covers 10 6 12 13 0 (7753/512) (3895/256):=
  cover_leaf uAL5 uBKO.1 uBKO.2
lemma uDVv:Covers 10 6 12 13 0 (1929/128) (3895/256):=(join uDVw uDVx)
def uAL6:Plan:=⟨(3895/256),(489/32),2,12,10,6,12,13,0,102949473,16023537,807091145,10000000000,42780000000000,(5071403728999/0x6c3d46844000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBKP:Valid uAL6 /\ Priced uAL6 :=
  ub9 uAL6 (by decide +kernel) (ub8 uAL6 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDVz:Covers 10 6 12 13 0 (3895/256) (489/32):=
  cover_leaf uAL6 uBKP.1 uBKP.2
def uAL7:Plan:=⟨(489/32),(3929/256),2,12,10,6,12,13,0,102810209,16093169,807091145,10000000000,42780000000000,(5068640034919/0x6c3d46844000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBKQ:Valid uAL7 /\ Priced uAL7 :=
  ub9 uAL7 (by decide +kernel) (ub8 uAL7 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDV0:Covers 10 6 12 13 0 (489/32) (3929/256):=
  cover_leaf uAL7 uBKQ.1 uBKQ.2
lemma uDVy:Covers 10 6 12 13 0 (3895/256) (3929/256):=(join uDVz uDV0)
def uAL8:Plan:=⟨(3929/256),(15779/1024),2,12,10,6,12,13,0,102681185,16157681,804423073,10000000000,42780000000000,(0x9326e4749f1/0xd7c359548000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBKR:Valid uAL8 /\ Priced uAL8 :=
  ub9 uAL8 (by decide +kernel) (ub8 uAL8 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDV2:Covers 10 6 12 13 0 (3929/256) (15779/1024):=
  cover_leaf uAL8 uBKR.1 uBKR.2
def uAL9:Plan:=⟨(15779/1024),(7921/512),2,12,10,6,12,13,0,102552161,16222193,804423073,10000000000,42780000000000,(0x93143844df1/0xd7c359548000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBKS:Valid uAL9 /\ Priced uAL9 :=
  ub9 uAL9 (by decide +kernel) (ub8 uAL9 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDV3:Covers 10 6 12 13 0 (15779/1024) (7921/512):=
  cover_leaf uAL9 uBKS.1 uBKS.2
lemma uDV1:Covers 10 6 12 13 0 (3929/256) (7921/512):=(join uDV2 uDV3)
def uAMA:Plan:=⟨(7921/512),(15901/1024),2,12,10,6,12,13,0,102431329,16282609,804423073,10000000000,42780000000000,(0x9302bb961f1/0xd7c359548000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBKT:Valid uAMA /\ Priced uAMA :=
  ub9 uAMA (by decide +kernel) (ub8 uAMA ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDV5:Covers 10 6 12 13 0 (7921/512) (15901/1024):=
  cover_leaf uAMA uBKT.1 uBKT.2
def uAMB:Plan:=⟨(15901/1024),(1995/128),2,12,10,6,12,13,0,102310497,16343025,804423073,10000000000,42780000000000,(0x92f13ee75f1/0xd7c359548000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBKU:Valid uAMB /\ Priced uAMB :=
  ub9 uAMB (by decide +kernel) (ub8 uAMB ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDV6:Covers 10 6 12 13 0 (15901/1024) (1995/128):=
  cover_leaf uAMB uBKU.1 uBKU.2
lemma uDV4:Covers 10 6 12 13 0 (7921/512) (1995/128):=(join uDV5 uDV6)
def uAMC:Plan:=⟨(1995/128),(8007/512),2,12,10,6,12,13,0,102199905,16398321,801772582,10000000000,42780000000000,(0x92e13d99df1/0xd70d5aab0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBKV:Valid uAMC /\ Priced uAMC :=
  ub9 uAMC (by decide +kernel) (ub8 uAMC ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDV8:Covers 10 6 12 13 0 (1995/128) (8007/512):=
  cover_leaf uAMC uBKV.1 uBKV.2
def uAMD:Plan:=⟨(8007/512),(4017/256),2,12,10,6,12,13,0,102089313,16453617,801772582,10000000000,42780000000000,(0x92d13c4c5f1/0xd70d5aab0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBKW:Valid uAMD /\ Priced uAMD :=
  ub9 uAMD (by decide +kernel) (ub8 uAMD ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDV9:Covers 10 6 12 13 0 (8007/512) (4017/256):=
  cover_leaf uAMD uBKW.1 uBKW.2
lemma uDV7:Covers 10 6 12 13 0 (1995/128) (4017/256):=(join uDV8 uDV9)
def uAME:Plan:=⟨(4017/256),(16129/1024),1,10,10,6,12,13,0,80515392,16516081,927001947,10000000000,27979473682816,(97665112061/0x52e16408800000),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private lemma uBKX:Valid uAME /\ Priced uAME :=
  ub9 uAME (by decide +kernel) (ub8 uAME ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide +kernel))
lemma uDWB:Covers 10 6 12 13 0 (4017/256) (16129/1024):=
  cover_leaf uAME uBKX.1 uBKX.2
def uAMF:Plan:=⟨(16129/1024),(8095/512),1,10,10,6,12,13,0,80452928,16578545,927001947,10000000000,27979473682816,(292902912887/0xf8a42c19800000),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private lemma uBKY:Valid uAMF /\ Priced uAMF :=
  ub9 uAMF (by decide +kernel) (ub8 uAMF ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide +kernel))
lemma uDWC:Covers 10 6 12 13 0 (16129/1024) (8095/512):=
  cover_leaf uAMF uBKY.1 uBKY.2
lemma uDWA:Covers 10 6 12 13 0 (4017/256) (8095/512):=(join uDWB uDWC)
def uAMG:Plan:=⟨(8095/512),(4065/256),1,10,10,6,12,13,0,80381248,16650225,923483910,10000000000,27979473682816,(292796853367/0xf7b29b9b000000),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private lemma uBKZ:Valid uAMG /\ Priced uAMG :=
  ub9 uAMG (by decide +kernel) (ub8 uAMG ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide +kernel))
lemma uDWE:Covers 10 6 12 13 0 (8095/512) (4065/256):=
  cover_leaf uAMG uBKZ.1 uBKZ.2
def uAMH:Plan:=⟨(4065/256),(8165/512),1,10,10,6,12,13,0,80309568,16721905,923483910,10000000000,27979473682816,(97563597949/0x5290de89000000),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private lemma uBKa:Valid uAMH /\ Priced uAMH :=
  ub9 uAMH (by decide +kernel) (ub8 uAMH ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide +kernel))
lemma uDWF:Covers 10 6 12 13 0 (4065/256) (8165/512):=
  cover_leaf uAMH uBKa.1 uBKa.2
lemma uDWD:Covers 10 6 12 13 0 (8095/512) (8165/512):=(join uDWE uDWF)
def uAMI:Plan:=⟨(8165/512),(8205/512),1,10,10,6,12,13,0,80227649,16803824,919992474,10000000000,27979473682816,(146284792177/0x7b616f5a800000),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private lemma uBKb:Valid uAMI /\ Priced uAMI :=
  ub9 uAMI (by decide +kernel) (ub8 uAMI ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide +kernel))
lemma uDWH:Covers 10 6 12 13 0 (8165/512) (8205/512):=
  cover_leaf uAMI uBKb.1 uBKb.2
def uAMJ:Plan:=⟨(8205/512),(8245/512),1,10,10,6,12,13,0,80145729,16885744,919992474,10000000000,27979473682816,(48741395579/0x29207a73800000),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private lemma uBKc:Valid uAMJ /\ Priced uAMJ :=
  ub9 uAMJ (by decide +kernel) (ub8 uAMJ ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide +kernel))
lemma uDWI:Covers 10 6 12 13 0 (8205/512) (8245/512):=
  cover_leaf uAMJ uBKc.1 uBKc.2
lemma uDWG:Covers 10 6 12 13 0 (8165/512) (8245/512):=(join uDWH uDWI)
def uAMK:Plan:=⟨(8245/512),(16579/1024),1,10,10,6,12,13,0,80054593,16976880,916527340,10000000000,27979473682816,(29231352637/6919549718888448),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private lemma uBKd:Valid uAMK /\ Priced uAMK :=
  ub9 uAMK (by decide +kernel) (ub8 uAMK ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide +kernel))
lemma uDWK:Covers 10 6 12 13 0 (8245/512) (16579/1024):=
  cover_leaf uAMK uBKd.1 uBKd.2
def uAML:Plan:=⟨(16579/1024),(4167/256),1,10,10,6,12,13,0,79963457,17068016,916527340,10000000000,27979473682816,(146089339633/0x7aea7813000000),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private lemma uBKe:Valid uAML /\ Priced uAML :=
  ub9 uAML (by decide +kernel) (ub8 uAML ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide +kernel))
lemma uDWL:Covers 10 6 12 13 0 (16579/1024) (4167/256):=
  cover_leaf uAML uBKe.1 uBKe.2
lemma uDWJ:Covers 10 6 12 13 0 (8245/512) (4167/256):=(join uDWK uDWL)
def uAMO:Plan:=⟨(4167/256),(8383/512),1,10,10,6,12,13,0,79863105,17168368,913088210,10000000000,27979473682816,(48671699323/0x28d1771d800000),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private lemma uBKh:Valid uAMO /\ Priced uAMO :=
  ub9 uAMO (by decide +kernel) (ub8 uAMO ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide +kernel))
lemma uDWQ:Covers 10 6 12 13 0 (4167/256) (8383/512):=
  cover_leaf uAMO uBKh.1 uBKh.2
def uAMP:Plan:=⟨(8383/512),(527/32),1,10,10,6,12,13,0,79762753,17268720,913088210,10000000000,27979473682816,(29188171261/6893585156800512),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private lemma uBKi:Valid uAMP /\ Priced uAMP :=
  ub9 uAMP (by decide +kernel) (ub8 uAMP ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide +kernel))
lemma uDWR:Covers 10 6 12 13 0 (8383/512) (527/32):=
  cover_leaf uAMP uBKi.1 uBKi.2
lemma uDWP:Covers 10 6 12 13 0 (4167/256) (527/32):=(join uDWQ uDWR)
def uAMQ:Plan:=⟨(527/32),(4243/256),1,10,10,6,12,13,0,79652161,17379312,909674793,10000000000,27979473682816,(4655704803895/0xf3fe69388000000),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private lemma uBKj:Valid uAMQ /\ Priced uAMQ :=
  ub9 uAMQ (by decide +kernel) (ub8 uAMQ ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide +kernel))
lemma uDWT:Covers 10 6 12 13 0 (527/32) (4243/256):=
  cover_leaf uAMQ uBKj.1 uBKj.2
def uAMR:Plan:=⟨(4243/256),(2135/128),1,10,10,6,12,13,0,79541569,17489904,906286802,10000000000,27979473682816,(4653158423095/0xf315c6b10000000),⟨0,0,0,0,0,0,448419225,34493787⟩⟩
private lemma uBKk:Valid uAMR /\ Priced uAMR :=
  ub9 uAMR (by decide +kernel) (ub8 uAMR ⟨0,0,0,448419225,0⟩ ⟨0,0,0,448419225,0⟩ (by decide +kernel))
lemma uDWU:Covers 10 6 12 13 0 (4243/256) (2135/128):=
  cover_leaf uAMR uBKk.1 uBKk.2
lemma uDWS:Covers 10 6 12 13 0 (527/32) (2135/128):=(join uDWT uDWU)
def uAMS:Plan:=⟨(2135/128),(17209/1024),1,10,10,6,12,13,0,79409473,17622000,906286802,10000000000,27979473682816,(4650116912695/0xf315c6b10000000),⟨0,0,0,0,0,0,448419225,34493787⟩⟩
private lemma uBKl:Valid uAMS /\ Priced uAMS :=
  ub9 uAMS (by decide +kernel) (ub8 uAMS ⟨0,0,0,448419225,0⟩ ⟨0,0,0,448419225,0⟩ (by decide +kernel))
lemma uDWW:Covers 10 6 12 13 0 (2135/128) (17209/1024):=
  cover_leaf uAMS uBKl.1 uBKl.2
def uAMT:Plan:=⟨(17209/1024),(8669/512),1,10,10,6,12,13,0,79277377,17754096,902923954,10000000000,27979473682816,(4647075402295/0xf22ede210000000),⟨0,0,0,0,0,0,448419225,34493787⟩⟩
private lemma uBKm:Valid uAMT /\ Priced uAMT :=
  ub9 uAMT (by decide +kernel) (ub8 uAMT ⟨0,0,0,448419225,0⟩ ⟨0,0,0,448419225,0⟩ (by decide +kernel))
lemma uDWX:Covers 10 6 12 13 0 (17209/1024) (8669/512):=
  cover_leaf uAMT uBKm.1 uBKm.2
lemma uDWV:Covers 10 6 12 13 0 (2135/128) (8669/512):=(join uDWW uDWX)
def uAMU:Plan:=⟨(8669/512),(8745/512),1,10,10,6,12,13,0,79121730,17909743,899585970,10000000000,27979473682816,(928698326309/0x3041eeed0000000),⟨0,0,0,0,0,0,448419225,34493787⟩⟩
private lemma uBKn:Valid uAMU /\ Priced uAMU :=
  ub9 uAMU (by decide +kernel) (ub8 uAMU ⟨0,0,0,448419225,0⟩ ⟨0,0,0,448419225,0⟩ (by decide +kernel))
lemma uDWZ:Covers 10 6 12 13 0 (8669/512) (8745/512):=
  cover_leaf uAMU uBKn.1 uBKn.2
def uAMV:Plan:=⟨(8745/512),(8821/512),1,10,10,6,12,13,0,78966082,18065391,896272575,10000000000,27979473682816,(927981567269/0x30146e458000000),⟨0,0,0,0,0,0,448419225,34493787⟩⟩
private lemma uBKo:Valid uAMV /\ Priced uAMV :=
  ub9 uAMV (by decide +kernel) (ub8 uAMV ⟨0,0,0,448419225,0⟩ ⟨0,0,0,448419225,0⟩ (by decide +kernel))
lemma uDWa:Covers 10 6 12 13 0 (8745/512) (8821/512):=
  cover_leaf uAMV uBKo.1 uBKo.2
lemma uDWY:Covers 10 6 12 13 0 (8669/512) (8821/512):=(join uDWZ uDWa)
def uAMW:Plan:=⟨(8821/512),(80740271/4194300),0,6,10,6,12,13,0,70879679,20185068,892983498,10000000000,20364210557440,(90359075913/0x8def9770000000),⟨0,0,0,0,0,0,1265076754,97313596⟩⟩
private lemma uBKp:Valid uAMW /\ Priced uAMW :=
  ub9 uAMW (by decide +kernel) (ub8 uAMW ⟨0,0,0,1265076748,0⟩ ⟨0,0,0,1265076748,0⟩ (by decide +kernel))
lemma uDWb:Covers 10 6 12 13 0 (8821/512) (80740271/4194300):=
  cover_leaf uAMW uBKp.1 uBKp.2
lemma uBiq:Covers 10 6 12 13 0 (13631473/1048575) (80740271/4194300):=(join (join (join (join uDVp (join uDWM uDWc)) (join uDWf (join uDWi uDWl))) (join (join uDWo (join uDWr uDWu)) (join uDWx (join uDVs uDVv)))) (join (join (join uDVy (join uDV1 uDV4)) (join uDV7 (join uDWA uDWD))) (join (join uDWG (join uDWJ uDWP)) (join (join uDWS uDWV) (join uDWY uDWb)))))
def uAMn:Plan:=⟨(661/50),(341241/25600),2,10,10,8,12,13,0,95228829,13977219,896272575,10000000000,35260000007744,(370036603903/0xaed5ee14000000),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private lemma uBK6:Valid uAMn /\ Priced uAMn :=
  ub9 uAMn (by decide +kernel) (ub8 uAMn ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
lemma uDW1:Covers 10 8 12 13 0 (661/50) (341241/25600):=
  cover_leaf uAMn uBK6.1 uBK6.2
def uAMo:Plan:=⟨(341241/25600),(6881/512),2,10,10,8,12,13,0,94998717,14092275,896272575,10000000000,35260000007744,(4066560923093/0x783313adc000000),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private lemma uBK7:Valid uAMo /\ Priced uAMo :=
  ub9 uAMo (by decide +kernel) (ub8 uAMo ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
lemma uDW2:Covers 10 8 12 13 0 (341241/25600) (6881/512):=
  cover_leaf uAMo uBK7.1 uBK7.2
lemma uDW0:Covers 10 8 12 13 0 (661/50) (6881/512):=(join uDW1 uDW2)
def uAMs:Plan:=⟨(6881/512),(3467/256),2,10,10,8,12,13,0,94781629,14200819,892983498,10000000000,35260000007744,(4062936638933/0x77c227c68000000),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private lemma uBLB:Valid uAMs /\ Priced uAMs :=
  ub9 uAMs (by decide +kernel) (ub8 uAMs ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
lemma uDW8:Covers 10 8 12 13 0 (6881/512) (3467/256):=
  cover_leaf uAMs uBLB.1 uBLB.2
def uAMt:Plan:=⟨(3467/256),(6987/512),2,10,10,8,12,13,0,94564541,14309363,892983498,10000000000,35260000007744,(4059312354773/0x77c227c68000000),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private lemma uBLC:Valid uAMt /\ Priced uAMt :=
  ub9 uAMt (by decide +kernel) (ub8 uAMt ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
lemma uDW9:Covers 10 8 12 13 0 (3467/256) (6987/512):=
  cover_leaf uAMt uBLC.1 uBLC.2
lemma uDW7:Covers 10 8 12 13 0 (6881/512) (6987/512):=(join uDW8 uDW9)
def uAMu:Plan:=⟨(6987/512),(14073/1024),2,10,10,8,12,13,0,94361789,14410739,892983498,10000000000,35260000007744,(8095075863905/0xef844f8d0000000),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private lemma uBLD:Valid uAMu /\ Priced uAMu :=
  ub9 uAMu (by decide +kernel) (ub8 uAMu ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
lemma uDXB:Covers 10 8 12 13 0 (6987/512) (14073/1024):=
  cover_leaf uAMu uBLD.1 uBLD.2
def uAMv:Plan:=⟨(14073/1024),(3543/256),2,10,10,8,12,13,0,94159037,14512115,889718473,10000000000,35260000007744,(8088462397793/0xeea41e888000000),⟨0,0,0,0,37522401,37522401,0,0⟩⟩
private lemma uBLE:Valid uAMv /\ Priced uAMv :=
  ub9 uAMv (by decide +kernel) (ub8 uAMv ⟨0,0,37522401,0,37522401⟩ ⟨0,0,37522401,0,37522401⟩ (by decide +kernel))
lemma uDXC:Covers 10 8 12 13 0 (14073/1024) (3543/256):=
  cover_leaf uAMv uBLE.1 uBLE.2
lemma uDXA:Covers 10 8 12 13 0 (6987/512) (3543/256):=(join uDXB uDXC)
def uAMw:Plan:=⟨(3543/256),(7135/512),2,12,10,8,12,13,0,105771613,14612467,820701465,10000000000,42780000000000,(71517352997/6884542874910720),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBLF:Valid uAMw /\ Priced uAMw :=
  ub9 uAMw (by decide +kernel) (ub8 uAMw ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDXE:Covers 10 8 12 13 0 (3543/256) (7135/512):=
  cover_leaf uAMw uBLF.1 uBLF.2
def uAMx:Plan:=⟨(7135/512),(449/32),2,12,10,8,12,13,0,105570911,14712818,820701465,10000000000,42780000000000,(2572549950967/0x3708463c2000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBLG:Valid uAMx /\ Priced uAMx :=
  ub9 uAMx (by decide +kernel) (ub8 uAMx ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDXF:Covers 10 8 12 13 0 (7135/512) (449/32):=
  cover_leaf uAMx uBLG.1 uBLG.2
lemma uDXD:Covers 10 8 12 13 0 (3543/256) (449/32):=(join uDXE uDXF)
def uAMy:Plan:=⟨(449/32),(113/8),2,12,10,8,12,13,0,105374303,14811122,820701465,10000000000,42780000000000,(2570517515767/0x3708463c2000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBLH:Valid uAMy /\ Priced uAMy :=
  ub9 uAMy (by decide +kernel) (ub8 uAMy ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDXH:Covers 10 8 12 13 0 (449/32) (113/8):=
  cover_leaf uAMy uBLH.1 uBLH.2
def uAMz:Plan:=⟨(113/8),(455/32),2,12,10,8,12,13,0,105177695,14909426,817942802,10000000000,42780000000000,(2568485080567/0x36d8eb344000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBLI:Valid uAMz /\ Priced uAMz :=
  ub9 uAMz (by decide +kernel) (ub8 uAMz ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDXI:Covers 10 8 12 13 0 (113/8) (455/32):=
  cover_leaf uAMz uBLI.1 uBLI.2
lemma uDXG:Covers 10 8 12 13 0 (449/32) (455/32):=(join uDXH uDXI)
def uAM0:Plan:=⟨(455/32),(14653/1024),2,12,10,8,12,13,0,104987231,15004658,817942802,10000000000,42780000000000,(2566516158967/0x36d8eb344000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBLJ:Valid uAM0 /\ Priced uAM0 :=
  ub9 uAM0 (by decide +kernel) (ub8 uAM0 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDXK:Covers 10 8 12 13 0 (455/32) (14653/1024):=
  cover_leaf uAM0 uBLJ.1 uBLJ.2
def uAM1:Plan:=⟨(14653/1024),(7373/512),2,12,10,8,12,13,0,104796767,15099890,815202622,10000000000,42780000000000,(1137485003875/0x184b809f0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBLK:Valid uAM1 /\ Priced uAM1 :=
  ub9 uAM1 (by decide +kernel) (ub8 uAM1 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDXL:Covers 10 8 12 13 0 (14653/1024) (7373/512):=
  cover_leaf uAM1 uBLK.1 uBLK.2
lemma uDXJ:Covers 10 8 12 13 0 (455/32) (7373/512):=(join uDXK uDXL)
def uAM2:Plan:=⟨(7373/512),(14837/1024),2,12,10,8,12,13,0,104610399,15193074,815202622,10000000000,42780000000000,(1136646534243/0x184b809f0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBLL:Valid uAM2 /\ Priced uAM2 :=
  ub9 uAM2 (by decide +kernel) (ub8 uAM2 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDXN:Covers 10 8 12 13 0 (7373/512) (14837/1024):=
  cover_leaf uAM2 uBLL.1 uBLL.2
def uAM3:Plan:=⟨(14837/1024),(933/64),2,12,10,8,12,13,0,104424031,15286258,815202622,10000000000,42780000000000,(1135808064611/0x184b809f0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBLM:Valid uAM3 /\ Priced uAM3 :=
  ub9 uAM3 (by decide +kernel) (ub8 uAM3 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDXO:Covers 10 8 12 13 0 (14837/1024) (933/64):=
  cover_leaf uAM3 uBLM.1 uBLM.2
lemma uDXM:Covers 10 8 12 13 0 (7373/512) (933/64):=(join uDXN uDXO)
def uAM4:Plan:=⟨(933/64),(15015/1024),2,12,10,8,12,13,0,104245855,15375346,812480741,10000000000,42780000000000,(1135006450787/0x1836bc728000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBLN:Valid uAM4 /\ Priced uAM4 :=
  ub9 uAM4 (by decide +kernel) (ub8 uAM4 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDXQ:Covers 10 8 12 13 0 (933/64) (15015/1024):=
  cover_leaf uAM4 uBLN.1 uBLN.2
def uAM5:Plan:=⟨(15015/1024),(7551/512),2,12,10,8,12,13,0,104067679,15464434,812480741,10000000000,42780000000000,(1134204836963/0x1836bc728000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBLO:Valid uAM5 /\ Priced uAM5 :=
  ub9 uAM5 (by decide +kernel) (ub8 uAM5 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDXR:Covers 10 8 12 13 0 (15015/1024) (7551/512):=
  cover_leaf uAM5 uBLO.1 uBLO.2
lemma uDXP:Covers 10 8 12 13 0 (933/64) (7551/512):=(join uDXQ uDXR)
def uAM6:Plan:=⟨(7551/512),(15203/1024),1,10,10,8,12,13,0,81463615,15567858,945002000,10000000000,27055714296832,(4722958452361/0xfd7823480000000),⟨0,0,0,0,0,0,553488757,42576058⟩⟩
private lemma uBLP:Valid uAM6 /\ Priced uAM6 :=
  ub9 uAM6 (by decide +kernel) (ub8 uAM6 ⟨0,0,0,553488754,0⟩ ⟨0,0,0,553488754,0⟩ (by decide +kernel))
lemma uDXT:Covers 10 8 12 13 0 (7551/512) (15203/1024):=
  cover_leaf uAM6 uBLP.1 uBLP.2
def uAM7:Plan:=⟨(15203/1024),(1913/128),1,10,10,8,12,13,0,81360191,15671282,945002000,10000000000,27055714296832,(4720445921417/0xfd7823480000000),⟨0,0,0,0,0,0,553488757,42576058⟩⟩
private lemma uBLQ:Valid uAM7 /\ Priced uAM7 :=
  ub9 uAM7 (by decide +kernel) (ub8 uAM7 ⟨0,0,0,553488754,0⟩ ⟨0,0,0,553488754,0⟩ (by decide +kernel))
lemma uDXU:Covers 10 8 12 13 0 (15203/1024) (1913/128):=
  cover_leaf uAM7 uBLQ.1 uBLQ.2
lemma uDXS:Covers 10 8 12 13 0 (7551/512) (1913/128):=(join uDXT uDXU)
def uAM8:Plan:=⟨(1913/128),(7713/512),1,10,10,8,12,13,0,81235264,15796209,941346283,10000000000,27055714296832,(1179352752211/0x3f1f47a86000000),⟨0,0,0,0,0,0,553488757,42576058⟩⟩
private lemma uBLR:Valid uAM8 /\ Priced uAM8 :=
  ub9 uAM8 (by decide +kernel) (ub8 uAM8 ⟨0,0,0,553488754,0⟩ ⟨0,0,0,553488754,0⟩ (by decide +kernel))
lemma uDXW:Covers 10 8 12 13 0 (1913/128) (7713/512):=
  cover_leaf uAM8 uBLR.1 uBLR.2
def uAM9:Plan:=⟨(7713/512),(3887/256),1,10,10,8,12,13,0,81110336,15921137,937718742,10000000000,27055714296832,(1178594017619/0x3ee10250c000000),⟨0,0,0,0,0,0,553488757,42576058⟩⟩
private lemma uBLS:Valid uAM9 /\ Priced uAM9 :=
  ub9 uAM9 (by decide +kernel) (ub8 uAM9 ⟨0,0,0,553488754,0⟩ ⟨0,0,0,553488754,0⟩ (by decide +kernel))
lemma uDXX:Covers 10 8 12 13 0 (7713/512) (3887/256):=
  cover_leaf uAM9 uBLS.1 uBLS.2
lemma uDXV:Covers 10 8 12 13 0 (1913/128) (3887/256):=(join uDXW uDXX)
def uAMp:Plan:=⟨(3887/256),(15693/1024),1,10,10,8,12,13,0,80961856,16069617,934119050,10000000000,27055714296832,(1177692242899/0x3ea3375b4000000),⟨0,0,0,0,0,0,553488757,42576058⟩⟩
private lemma uBK8:Valid uAMp /\ Priced uAMp :=
  ub9 uAMp (by decide +kernel) (ub8 uAMp ⟨0,0,0,553488754,0⟩ ⟨0,0,0,553488754,0⟩ (by decide +kernel))
lemma uDW4:Covers 10 8 12 13 0 (3887/256) (15693/1024):=
  cover_leaf uAMp uBK8.1 uBK8.2
def uAMq:Plan:=⟨(15693/1024),(7919/512),1,10,10,8,12,13,0,80813376,16218097,934119050,10000000000,27055714296832,(392263489393/94031502429388800),⟨0,0,0,0,0,0,553488757,42576058⟩⟩
private lemma uBK9:Valid uAMq /\ Priced uAMq :=
  ub9 uAMq (by decide +kernel) (ub8 uAMq ⟨0,0,0,553488754,0⟩ ⟨0,0,0,553488754,0⟩ (by decide +kernel))
lemma uDW5:Covers 10 8 12 13 0 (15693/1024) (7919/512):=
  cover_leaf uAMq uBK9.1 uBK9.2
lemma uDW3:Covers 10 8 12 13 0 (3887/256) (7919/512):=(join uDW4 uDW5)
def uAMr:Plan:=⟨(7919/512),(45088721/2796200),0,6,10,8,12,13,0,70879679,16908271,983183931,10000000000,19234285723648,(30119691971/0x34174918000000),⟨0,0,0,0,0,0,1214451058,93419312⟩⟩
private lemma uBLA:Valid uAMr /\ Priced uAMr :=
  ub9 uAMr (by decide +kernel) (ub8 uAMr ⟨0,0,0,1214451056,0⟩ ⟨0,0,0,1214451056,0⟩ (by decide +kernel))
lemma uDW6:Covers 10 8 12 13 0 (7919/512) (45088721/2796200):=
  cover_leaf uAMr uBLA.1 uBLA.2
lemma uBir:Covers 10 8 12 13 0 (661/50) (45088721/2796200):=(join (join (join uDW0 (join uDW7 uDXA)) (join uDXD (join uDXG uDXJ))) (join (join uDXM (join uDXP uDXS)) (join uDXV (join uDW3 uDW6))))
def uANA:Plan:=⟨(701/50),(141/10),2,10,12,12,13,14,0,93613451,14784908,886477237,10000000000,35260000002560,(2017666550213/0x3b7163eba000000),⟨0,0,0,0,38773148,38773148,0,0⟩⟩
private lemma uBLT:Valid uANA /\ Priced uANA :=
  ub9 uANA (by decide +kernel) (ub8 uANA ⟨0,0,38773148,0,38773148⟩ ⟨0,0,38773148,0,38773148⟩ (by decide +kernel))
lemma uDXY:Covers 12 12 13 14 0 (701/50) (141/10):=
  cover_leaf uANA uBLT.1 uBLT.2
lemma uBis:Covers 12 12 13 14 0 (701/50) (141/10):=uDXY
def uANB:Plan:=⟨(141/10),(36333/2560),2,12,12,12,13,14,0,105232581,14881983,817942802,10000000000,42780000000000,(160565779037/0x36d8eb34400000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBLU:Valid uANB /\ Priced uANB :=
  ub9 uANB (by decide +kernel) (ub8 uANB ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDXa:Covers 12 12 13 14 0 (141/10) (36333/2560):=
  cover_leaf uANB uBLU.1 uBLU.2
def uANC:Plan:=⟨(36333/2560),(3657/256),2,12,12,12,13,14,0,105038431,14979058,817942802,10000000000,42780000000000,(855681812989/82336818388795392),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBLV:Valid uANC /\ Priced uANC :=
  ub9 uANC (by decide +kernel) (ub8 uANC ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDXb:Covers 12 12 13 14 0 (36333/2560) (3657/256):=
  cover_leaf uANC uBLV.1 uBLV.2
lemma uDXZ:Covers 12 12 13 14 0 (141/10) (3657/256):=(join uDXa uDXb)
def uAND:Plan:=⟨(3657/256),(14721/1024),2,12,12,12,13,14,0,104847967,15074290,817942802,10000000000,42780000000000,(1137715352675/0x186068890000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBLW:Valid uAND /\ Priced uAND :=
  ub9 uAND (by decide +kernel) (ub8 uAND ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDXd:Covers 12 12 13 14 0 (3657/256) (14721/1024):=
  cover_leaf uAND uBLW.1 uBLW.2
def uANE:Plan:=⟨(14721/1024),(7407/512),2,12,12,12,13,14,0,104657503,15169522,815202622,10000000000,42780000000000,(1136858455139/0x184b809f0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBLX:Valid uANE /\ Priced uANE :=
  ub9 uANE (by decide +kernel) (ub8 uANE ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDXe:Covers 12 12 13 14 0 (14721/1024) (7407/512):=
  cover_leaf uANE uBLX.1 uBLX.2
lemma uDXc:Covers 12 12 13 14 0 (3657/256) (7407/512):=(join uDXd uDXe)
def uANF:Plan:=⟨(7407/512),(1863/128),2,12,12,12,13,14,0,104473183,15261682,815202622,10000000000,42780000000000,(1136029199459/0x184b809f0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBLY:Valid uANF /\ Priced uANF :=
  ub9 uANF (by decide +kernel) (ub8 uANF ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDXg:Covers 12 12 13 14 0 (7407/512) (1863/128):=
  cover_leaf uANF uBLY.1 uBLY.2
def uANG:Plan:=⟨(1863/128),(7497/512),2,12,12,12,13,14,0,104288863,15353842,812480741,10000000000,42780000000000,(1135199943779/0x1836bc728000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBLZ:Valid uANG /\ Priced uANG :=
  ub9 uANG (by decide +kernel) (ub8 uANG ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDXh:Covers 12 12 13 14 0 (1863/128) (7497/512):=
  cover_leaf uANG uBLZ.1 uBLZ.2
lemma uDXf:Covers 12 12 13 14 0 (7407/512) (7497/512):=(join uDXg uDXh)
def uANH:Plan:=⟨(7497/512),(1885/128),2,12,12,12,13,14,0,104112735,15441906,812480741,10000000000,42780000000000,(1134407543907/0x1836bc728000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBLa:Valid uANH /\ Priced uANH :=
  ub9 uANH (by decide +kernel) (ub8 uANH ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDXj:Covers 12 12 13 14 0 (7497/512) (1885/128):=
  cover_leaf uANH uBLa.1 uBLa.2
def uANI:Plan:=⟨(1885/128),(7583/512),2,12,12,12,13,14,0,103936607,15529970,812480741,10000000000,42780000000000,(1133615144035/0x1836bc728000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBLb:Valid uANI /\ Priced uANI :=
  ub9 uANI (by decide +kernel) (ub8 uANI ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDXk:Covers 12 12 13 14 0 (1885/128) (7583/512):=
  cover_leaf uANI uBLb.1 uBLb.2
lemma uDXi:Covers 12 12 13 14 0 (7497/512) (7583/512):=(join uDXj uDXk)
def uANJ:Plan:=⟨(7583/512),(15251/1024),1,10,12,12,13,14,0,81414463,15617010,945002000,10000000000,27725769230848,(4721764378249/0xfd7823480000000),⟨2625868056,238715278,238715278,0,0,352897970,0,25206998⟩⟩
private lemma uBLc:Valid uANJ /\ Priced uANJ :=
  ub9 uANJ (by decide +kernel) (ub8 uANJ ⟨0,0,352897970,0,0⟩ ⟨238715278,0,352897970,0,0⟩ (by decide +kernel))
lemma uDXm:Covers 12 12 13 14 0 (7583/512) (15251/1024):=
  cover_leaf uANJ uBLc.1 uBLc.2
def uANK:Plan:=⟨(15251/1024),(1917/128),1,10,12,12,13,14,0,81327423,15704050,945002000,10000000000,27725769230848,(1573216624003/0x547d61180000000),⟨2625868056,238715278,238715278,0,0,352897970,0,25206998⟩⟩
private lemma uBLd:Valid uANK /\ Priced uANK :=
  ub9 uANK (by decide +kernel) (ub8 uANK ⟨0,0,352897970,0,0⟩ ⟨238715278,0,352897970,0,0⟩ (by decide +kernel))
lemma uDXn:Covers 12 12 13 14 0 (15251/1024) (1917/128):=
  cover_leaf uANK uBLd.1 uBLd.2
lemma uDXl:Covers 12 12 13 14 0 (7583/512) (1917/128):=(join uDXm uDXn)
def uANL:Plan:=⟨(1917/128),(965/64),1,10,12,12,13,14,0,81220928,15810545,941346283,10000000000,27725769230848,(1179265684307/0x3f1f47a86000000),⟨2625868056,238715278,238715278,0,0,352897970,0,25206998⟩⟩
private lemma uBLe:Valid uANL /\ Priced uANL :=
  ub9 uANL (by decide +kernel) (ub8 uANL ⟨0,0,352897970,0,0⟩ ⟨238715278,0,352897970,0,0⟩ (by decide +kernel))
lemma uDXp:Covers 12 12 13 14 0 (1917/128) (965/64):=
  cover_leaf uANL uBLe.1 uBLe.2
def uANM:Plan:=⟨(965/64),(1943/128),1,10,12,12,13,14,0,81114432,15917041,937718742,10000000000,27725769230848,(6892508153/0x5e22724000000),⟨2625868056,238715278,238715278,0,0,352897970,0,25206998⟩⟩
private lemma uBLf:Valid uANM /\ Priced uANM :=
  ub9 uANM (by decide +kernel) (ub8 uANM ⟨0,0,352897970,0,0⟩ ⟨238715278,0,352897970,0,0⟩ (by decide +kernel))
lemma uDXq:Covers 12 12 13 14 0 (965/64) (1943/128):=
  cover_leaf uANM uBLf.1 uBLf.2
lemma uDXo:Covers 12 12 13 14 0 (1917/128) (1943/128):=(join uDXp uDXq)
def uANN:Plan:=⟨(1943/128),(15667/1024),1,10,12,12,13,14,0,80988480,16042993,937718742,10000000000,27725769230848,(392617980145/94393859290693632),⟨2625868056,238715278,238715278,0,0,352897970,0,25206998⟩⟩
private lemma uBLg:Valid uANN /\ Priced uANN :=
  ub9 uANN (by decide +kernel) (ub8 uANN ⟨0,0,352897970,0,0⟩ ⟨238715278,0,352897970,0,0⟩ (by decide +kernel))
lemma uDXs:Covers 12 12 13 14 0 (1943/128) (15667/1024):=
  cover_leaf uANN uBLg.1 uBLg.2
def uANO:Plan:=⟨(15667/1024),(7895/512),1,10,12,12,13,14,0,80862528,16168945,934119050,10000000000,27725769230848,(392362995569/94031502429388800),⟨2625868056,238715278,238715278,0,0,352897970,0,25206998⟩⟩
private lemma uBLh:Valid uANO /\ Priced uANO :=
  ub9 uANO (by decide +kernel) (ub8 uANO ⟨0,0,352897970,0,0⟩ ⟨238715278,0,352897970,0,0⟩ (by decide +kernel))
lemma uDXt:Covers 12 12 13 14 0 (15667/1024) (7895/512):=
  cover_leaf uANO uBLh.1 uBLh.2
lemma uDXr:Covers 12 12 13 14 0 (1943/128) (7895/512):=(join uDXs uDXt)
def uANP:Plan:=⟨(7895/512),(15935/1024),1,10,12,12,13,14,0,80714048,16317425,930546890,10000000000,27725769230848,(293289272567/0xf997958d000000),⟨2625868056,238715278,238715278,0,0,352897970,0,25206998⟩⟩
private lemma uBLi:Valid uANP /\ Priced uANP :=
  ub9 uANP (by decide +kernel) (ub8 uANP ⟨0,0,352897970,0,0⟩ ⟨238715278,0,352897970,0,0⟩ (by decide +kernel))
lemma uDXv:Covers 12 12 13 14 0 (7895/512) (15935/1024):=
  cover_leaf uANP uBLi.1 uBLi.2
def uANQ:Plan:=⟨(15935/1024),(1005/64),1,10,12,12,13,14,0,80565568,16465905,927001947,10000000000,27725769230848,(293069577847/0xf8a42c19800000),⟨2625868056,238715278,238715278,0,0,352897970,0,25206998⟩⟩
private lemma uBLj:Valid uANQ /\ Priced uANQ :=
  ub9 uANQ (by decide +kernel) (ub8 uANQ ⟨0,0,352897970,0,0⟩ ⟨238715278,0,352897970,0,0⟩ (by decide +kernel))
lemma uDXw:Covers 12 12 13 14 0 (15935/1024) (1005/64):=
  cover_leaf uANQ uBLj.1 uBLj.2
lemma uDXu:Covers 12 12 13 14 0 (7895/512) (1005/64):=(join uDXv uDXw)
def uANR:Plan:=⟨(1005/64),(47185871/2796200),0,6,12,12,13,14,0,70879679,17694702,959913287,10000000000,19648461543424,(271077227739/0x1c9b8ea38000000),⟨1241319444,112847222,112847222,0,0,995592949,0,71113782⟩⟩
private lemma uBLk:Valid uANR /\ Priced uANR :=
  ub9 uANR (by decide +kernel) (ub8 uANR ⟨0,0,995592948,0,0⟩ ⟨112847222,0,995592948,0,0⟩ (by decide +kernel))
lemma uDXx:Covers 12 12 13 14 0 (1005/64) (47185871/2796200):=
  cover_leaf uANR uBLk.1 uBLk.2
lemma uBit:Covers 12 12 13 14 0 (141/10) (47185871/2796200):=(join (join (join uDXZ uDXc) (join uDXf uDXi)) (join (join uDXl uDXo) (join uDXr (join uDXu uDXx))))
end ProximityPrize.SubmissionBinaryLower.uje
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
def uAH8:Plan:=⟨(8388598/1048575),(2165307119/268435200),2,10,6,6,7,8,0,106266805,8458231,971409264,10000000000,34392857146368,(313174193191/0x94e31320000000),⟨2374751984,425347222,673363095,0,0,4280396469,0,31001984⟩⟩
private lemma uBGR:Valid uAH8 /\ Priced uAH8 :=
  ub9 uAH8 (by decide +kernel) (ub8 uAH8 ⟨0,0,248015872,0,0⟩ ⟨673363094,0,0,0,0⟩ (by decide +kernel))
lemma uDQJ:Covers 6 6 7 8 0 (8388598/1048575) (2165307119/268435200):=
  cover_leaf uAH8 uBGR.1 uBGR.2
def uAH9:Plan:=⟨(2165307119/268435200),(1041/128),2,10,6,6,7,8,0,106127539,8527864,971409264,10000000000,34392857146944,(8763004910293/0x1048d61780000000),⟨248015873,0,248015873,0,0,248015873,0,31001984⟩⟩
private lemma uBGS:Valid uAH9 /\ Priced uAH9 :=
  ub9 uAH9 (by decide +kernel) (ub8 uAH9 ⟨0,0,248015872,0,0⟩ ⟨248015872,0,0,0,0⟩ (by decide +kernel))
lemma uDQK:Covers 6 6 7 8 0 (2165307119/268435200) (1041/128):=
  cover_leaf uAH9 uBGS.1 uBGS.2
lemma uDQI:Covers 6 6 7 8 0 (8388598/1048575) (1041/128):=(join uDQJ uDQK)
def uAIA:Plan:=⟨(1041/128),(4199/512),2,10,6,6,7,8,0,105984179,8599544,971409264,10000000000,34392857146944,(8756959777493/0x1048d61780000000),⟨248015873,0,248015873,0,0,248015873,0,31001984⟩⟩
private lemma uBGT:Valid uAIA /\ Priced uAIA :=
  ub9 uAIA (by decide +kernel) (ub8 uAIA ⟨0,0,248015872,0,0⟩ ⟨248015872,0,0,0,0⟩ (by decide +kernel))
lemma uDQM:Covers 6 6 7 8 0 (1041/128) (4199/512):=
  cover_leaf uAIA uBGT.1 uBGT.2
def uAIB:Plan:=⟨(4199/512),(2117/256),2,10,6,6,7,8,0,105840819,8671224,967546798,10000000000,34392857146944,(242490508941/0x73572f5c000000),⟨248015873,0,248015873,0,0,248015873,0,31001984⟩⟩
private lemma uBGU:Valid uAIB /\ Priced uAIB :=
  ub9 uAIB (by decide +kernel) (ub8 uAIB ⟨0,0,248015872,0,0⟩ ⟨248015872,0,0,0,0⟩ (by decide +kernel))
lemma uDQN:Covers 6 6 7 8 0 (4199/512) (2117/256):=
  cover_leaf uAIB uBGU.1 uBGU.2
lemma uDQL:Covers 6 6 7 8 0 (1041/128) (2117/256):=(join uDQM uDQN)
def uAIC:Plan:=⟨(2117/256),(4271/512),2,10,6,6,7,8,0,105689267,8747000,967546798,10000000000,34392857146944,(2180847911669/0x40e10aa3c000000),⟨248015873,0,248015873,0,0,248015873,0,31001984⟩⟩
private lemma uBGV:Valid uAIC /\ Priced uAIC :=
  ub9 uAIC (by decide +kernel) (ub8 uAIC ⟨0,0,248015872,0,0⟩ ⟨248015872,0,0,0,0⟩ (by decide +kernel))
lemma uDQP:Covers 6 6 7 8 0 (2117/256) (4271/512):=
  cover_leaf uAIC uBGV.1 uBGV.2
def uAID:Plan:=⟨(4271/512),(1077/128),2,10,6,6,7,8,0,105537715,8822776,967546798,10000000000,34392857146944,(2179281242869/0x40e10aa3c000000),⟨248015873,0,248015873,0,0,248015873,0,31001984⟩⟩
private lemma uBGW:Valid uAID /\ Priced uAID :=
  ub9 uAID (by decide +kernel) (ub8 uAID ⟨0,0,248015872,0,0⟩ ⟨248015872,0,0,0,0⟩ (by decide +kernel))
lemma uDQQ:Covers 6 6 7 8 0 (4271/512) (1077/128):=
  cover_leaf uAID uBGW.1 uBGW.2
lemma uDQO:Covers 6 6 7 8 0 (2117/256) (1077/128):=(join uDQP uDQQ)
def uAIE:Plan:=⟨(1077/128),(8693/1024),2,10,6,6,7,8,0,105380019,8901624,967546798,10000000000,34392857146368,(241961228941/0x73572f5c000000),⟨0,0,0,0,0,248015873,0,31001984⟩⟩
private lemma uBGX:Valid uAIE /\ Priced uAIE :=
  ub9 uAIE (by decide +kernel) (ub8 uAIE ⟨0,0,248015872,0,0⟩ ⟨0,0,248015872,0,0⟩ (by decide +kernel))
lemma uDQS:Covers 6 6 7 8 0 (1077/128) (8693/1024):=
  cover_leaf uAIE uBGX.1 uBGX.2
def uAIF:Plan:=⟨(8693/1024),(4385/512),2,10,6,6,7,8,0,105222323,8980472,963714927,10000000000,34392857146368,(2176020878069/0x409f435ce000000),⟨0,0,0,0,0,248015873,0,31001984⟩⟩
private lemma uBGY:Valid uAIF /\ Priced uAIF :=
  ub9 uAIF (by decide +kernel) (ub8 uAIF ⟨0,0,248015872,0,0⟩ ⟨0,0,248015872,0,0⟩ (by decide +kernel))
lemma uDQT:Covers 6 6 7 8 0 (8693/1024) (4385/512):=
  cover_leaf uAIF uBGY.1 uBGY.2
lemma uDQR:Covers 6 6 7 8 0 (1077/128) (4385/512):=(join uDQS uDQT)
def uAIG:Plan:=⟨(4385/512),(4427/512),2,10,6,6,7,8,0,105050291,9066488,963714927,10000000000,34392857146368,(2174242497269/0x409f435ce000000),⟨0,0,0,0,0,248015873,0,31001984⟩⟩
private lemma uBGZ:Valid uAIG /\ Priced uAIG :=
  ub9 uAIG (by decide +kernel) (ub8 uAIG ⟨0,0,248015872,0,0⟩ ⟨0,0,248015872,0,0⟩ (by decide +kernel))
lemma uDQV:Covers 6 6 7 8 0 (4385/512) (4427/512):=
  cover_leaf uAIG uBGZ.1 uBGZ.2
def uAIH:Plan:=⟨(4427/512),(4469/512),2,10,6,6,7,8,0,104878259,9152504,963714927,10000000000,34392857146368,(2172464116469/0x409f435ce000000),⟨0,0,0,0,0,248015873,0,31001984⟩⟩
private lemma uBGa:Valid uAIH /\ Priced uAIH :=
  ub9 uAIH (by decide +kernel) (ub8 uAIH ⟨0,0,248015872,0,0⟩ ⟨0,0,248015872,0,0⟩ (by decide +kernel))
lemma uDQW:Covers 6 6 7 8 0 (4427/512) (4469/512):=
  cover_leaf uAIH uBGa.1 uBGa.2
lemma uDQU:Covers 6 6 7 8 0 (4385/512) (4469/512):=(join uDQV uDQW)
def uAIIa:Plan:=⟨(4469/512),(45129/5120),2,9,6,6,7,8,0,98791805,9242411,1007610880,10000000000,31144285722624,(953141547803/0x21c864c00000000),⟨0,0,0,0,0,198412698,0,24801587⟩⟩
private lemma uBGba:Valid uAIIa ∧ Priced uAIIa :=
  ub9 uAIIa (by decide +kernel) (by decide +kernel)
lemma uDQXa:Covers 6 6 7 8 0 (4469/512) (45129/5120):=
  cover_leaf uAIIa uBGba.1 uBGba.2
def uAIIb:Plan:=⟨(45129/5120),(89/10),2,9,6,6,7,8,0,98611991,9332318,1003455781,10000000000,31144285722624,(952321775777/0x21a4bae4d000000),⟨0,0,0,0,0,198412698,0,24801587⟩⟩
private lemma uBGbb:Valid uAIIb ∧ Priced uAIIb :=
  ub9 uAIIb (by decide +kernel) (by decide +kernel)
lemma uDQXb:Covers 6 6 7 8 0 (45129/5120) (89/10):=
  cover_leaf uAIIb uBGbb.1 uBGbb.2
lemma uDQX:Covers 6 6 7 8 0 (4469/512) (89/10):=join uDQXa uDQXb
lemma cover0:Covers 6 6 7 8 0 (8388598/1048575) (89/10):=(join (join uDQI (join uDQL uDQO)) (join uDQR (join uDQU uDQX)))
def uAJN:Plan:=⟨(11534323/1048575),(5956954063/536870400),2,10,8,4,10,11,0,99913915,11634676,927001947,10000000000,35250333330624,(1049529390887/0x1f1485833000000),⟨38194444,0,6365741,0,26304714,4619145821,0,578704⟩⟩
private lemma uBHg:Valid uAJN /\ Priced uAJN :=
  ub9 uAJN (by decide +kernel) (ub8 uAJN ⟨0,0,32670458,0,26304714⟩ ⟨6365741,0,26304717,0,26304714⟩ (by decide +kernel))
lemma uDR5:Covers 8 4 10 11 0 (11534323/1048575) (5956954063/536870400):=
  cover_leaf uAJN uBHg.1 uBHg.2
def uAJO:Plan:=⟨(5956954063/536870400),(2865/256),2,10,8,4,10,11,0,99713209,11735029,927001947,10000000000,35250333330624,(1048595104457/0x1f1485833000000),⟨38194444,0,6365741,0,26304714,32670455,0,578704⟩⟩
private lemma uBHh:Valid uAJO /\ Priced uAJO :=
  ub9 uAJO (by decide +kernel) (ub8 uAJO ⟨0,0,32670455,0,26304711⟩ ⟨6365741,0,26304717,0,26304714⟩ (by decide +kernel))
lemma uDR6:Covers 8 4 10 11 0 (5956954063/536870400) (2865/256):=
  cover_leaf uAJO uBHh.1 uBHh.2
lemma uDR4:Covers 8 4 10 11 0 (11534323/1048575) (2865/256):=(join uDR5 uDR6)
def uAJP:Plan:=⟨(2865/256),(2891/256),2,10,8,4,10,11,0,99500217,11841525,923483910,10000000000,35250333330624,(116140848487/0x370b3f06000000),⟨38194444,0,6365741,0,26304714,32670455,0,578704⟩⟩
private lemma uBHi:Valid uAJP /\ Priced uAJP :=
  ub9 uAJP (by decide +kernel) (ub8 uAJP ⟨0,0,32670455,0,26304711⟩ ⟨6365741,0,26304717,0,26304714⟩ (by decide +kernel))
lemma uDR8:Covers 8 4 10 11 0 (2865/256) (2891/256):=
  cover_leaf uAJP uBHi.1 uBHi.2
def uAJQ:Plan:=⟨(2891/256),(2917/256),2,10,8,4,10,11,0,99287225,11948021,923483910,10000000000,35250333330624,(208859321171/0x63143e3e000000),⟨38194444,0,6365741,0,26304714,32670455,0,578704⟩⟩
private lemma uBHj:Valid uAJQ /\ Priced uAJQ :=
  ub9 uAJQ (by decide +kernel) (ub8 uAJQ ⟨0,0,32670455,0,26304711⟩ ⟨6365741,0,26304717,0,26304714⟩ (by decide +kernel))
lemma uDR9:Covers 8 4 10 11 0 (2891/256) (2917/256):=
  cover_leaf uAJQ uBHj.1 uBHj.2
lemma uDR7:Covers 8 4 10 11 0 (2865/256) (2917/256):=(join uDR8 uDR9)
def uAJR:Plan:=⟨(2917/256),(2877/250),2,10,8,4,10,11,0,99049263,12067002,923483910,10000000000,35250333330624,(115912415233/0x370b3f06000000),⟨38194444,0,6365741,0,26304714,32670455,0,578704⟩⟩
private lemma uBHk:Valid uAJR /\ Priced uAJR :=
  ub9 uAJR (by decide +kernel) (ub8 uAJR ⟨0,0,32670455,0,26304711⟩ ⟨6365741,0,26304717,0,26304714⟩ (by decide +kernel))
lemma uDSA:Covers 8 4 10 11 0 (2917/256) (2877/250):=
  cover_leaf uAJR uBHk.1 uBHk.2
lemma cover1:Covers 8 4 10 11 0 (11534323/1048575) (2877/250):=(join uDR4 (join uDR7 uDSA))
def uAJg:Plan:=⟨(10485748/1048575),(2723149019/268435200),1,10,8,8,9,10,1,86394172,10637301,1064936708,10000000000,25313333333056,(2458381772219/0x8ed1b3490000000),⟨5358796296,570023148,1938657407,0,1102430556,1484166613,0,66550926⟩⟩
private lemma uBHz:Valid uAJg /\ Priced uAJg :=
  ub9 uAJg (by decide +kernel) (ub8 uAJg ⟨0,0,1484166613,0,818657353⟩ ⟨1938657407,0,399305557,0,1102430556⟩ (by decide +kernel))
lemma uDSS:Covers 8 8 9 10 1 (10485748/1048575) (2723149019/268435200):=
  cover_leaf uAJg uBHz.1 uBHz.2
def uAJh:Plan:=⟨(2723149019/268435200),(1317/128),2,8,8,8,9,10,1,89792279,10788854,1028913453,10000000000,28570000000000,(6514075582255/0x113f9e14a8000000),⟨2083333333,260416667,520833333,0,441984954,441984954,0,0⟩⟩
private lemma uBH0:Valid uAJh /\ Priced uAJh :=
  ub9 uAJh (by decide +kernel) (ub8 uAJh ⟨0,0,441984954,0,441984954⟩ ⟨520833333,0,181568288,0,441984954⟩ (by decide +kernel))
lemma uDST:Covers 8 8 9 10 1 (2723149019/268435200) (1317/128):=
  cover_leaf uAJh uBH0.1 uBH0.2
lemma uDSR:Covers 8 8 9 10 1 (10485748/1048575) (1317/128):=(join uDSS uDST)
def uAJt:Plan:=⟨(1317/128),(10623/1024),2,8,8,8,9,10,1,89614103,10877942,1028913453,10000000000,28098571505664,(6508782418735/0x113f9e14a8000000),⟨223214286,0,223214286,0,148809524,265273644,0,18601190⟩⟩
private lemma uBIC:Valid uAJt /\ Priced uAJt :=
  ub9 uAJt (by decide +kernel) (ub8 uAJt ⟨0,0,265273644,0,79261744⟩ ⟨223214286,0,111607138,0,148809524⟩ (by decide +kernel))
lemma uDSl:Covers 8 8 9 10 1 (1317/128) (10623/1024):=
  cover_leaf uAJt uBIC.1 uBIC.2
def uAJu:Plan:=⟨(10623/1024),(5355/512),2,8,8,8,9,10,1,89435927,10967030,1024581182,10000000000,28098571505664,(6503489255215/0x112d068170000000),⟨223214286,0,223214286,0,148809524,265273644,0,18601190⟩⟩
private lemma uBID:Valid uAJu /\ Priced uAJu :=
  ub9 uAJu (by decide +kernel) (ub8 uAJu ⟨0,0,265273644,0,79261744⟩ ⟨223214286,0,111607138,0,148809524⟩ (by decide +kernel))
lemma uDSm:Covers 8 8 9 10 1 (10623/1024) (5355/512):=
  cover_leaf uAJu uBID.1 uBID.2
lemma uDSk:Covers 8 8 9 10 1 (1317/128) (5355/512):=(join uDSl uDSm)
def uAJv:Plan:=⟨(5355/512),(10791/1024),2,8,8,8,9,10,1,89270039,11049974,1024581182,10000000000,28098571574784,(6498561137455/0x112d068170000000),⟨0,0,0,0,79261739,265273644,0,18601190⟩⟩
private lemma uBIE:Valid uAJv /\ Priced uAJv :=
  ub9 uAJv (by decide +kernel) (ub8 uAJv ⟨0,0,265273639,0,79261739⟩ ⟨0,0,265273639,0,79261739⟩ (by decide +kernel))
lemma uDSo:Covers 8 8 9 10 1 (5355/512) (10791/1024):=
  cover_leaf uAJv uBIE.1 uBIE.2
def uAJw:Plan:=⟨(10791/1024),(1359/128),2,8,8,8,9,10,1,89104151,11132918,1024581182,10000000000,28098571574784,(1619685200219/0x44b41a05c000000),⟨0,0,0,0,79261739,265273644,0,18601190⟩⟩
private lemma uBIF:Valid uAJw /\ Priced uAJw :=
  ub9 uAJw (by decide +kernel) (ub8 uAJw ⟨0,0,265273639,0,79261739⟩ ⟨0,0,265273639,0,79261739⟩ (by decide +kernel))
lemma uDSp:Covers 8 8 9 10 1 (10791/1024) (1359/128):=
  cover_leaf uAJw uBIF.1 uBIF.2
lemma uDSn:Covers 8 8 9 10 1 (5355/512) (1359/128):=(join uDSo uDSp)
def uAJx:Plan:=⟨(1359/128),(10955/1024),2,10,8,8,9,10,1,100747447,11217910,934119050,10000000000,35203827160320,(32994266047/0xfa8cdd6d00000),⟨2859653635,408521948,408521948,0,0,18218450,0,1821845⟩⟩
private lemma uBIG:Valid uAJx /\ Priced uAJx :=
  ub9 uAJx (by decide +kernel) (ub8 uAJx ⟨0,0,18218450,0,0⟩ ⟨408521948,0,18218450,0,0⟩ (by decide +kernel))
lemma uDSr:Covers 8 8 9 10 1 (1359/128) (10955/1024):=
  cover_leaf uAJx uBIG.1 uBIG.2
def uAJy:Plan:=⟨(10955/1024),(5519/512),2,10,8,8,9,10,1,100577463,11302902,930546890,10000000000,35203827160320,(350872735609/0xa6650e5e000000),⟨2859653635,408521948,408521948,0,0,18218450,0,1821845⟩⟩
private lemma uBIH:Valid uAJy /\ Priced uAJy :=
  ub9 uAJy (by decide +kernel) (ub8 uAJy ⟨0,0,18218450,0,0⟩ ⟨408521948,0,18218450,0,0⟩ (by decide +kernel))
lemma uDSs:Covers 8 8 9 10 1 (10955/1024) (5519/512):=
  cover_leaf uAJy uBIH.1 uBIH.2
lemma uDSq:Covers 8 8 9 10 1 (1359/128) (5519/512):=(join uDSr uDSs)
def uAJz:Plan:=⟨(5519/512),(1391/128),2,10,8,8,9,10,1,100393143,11395062,930546890,10000000000,35203827160320,(350586732409/0xa6650e5e000000),⟨2859653635,408521948,408521948,0,0,18218450,0,1821845⟩⟩
private lemma uBII:Valid uAJz /\ Priced uAJz :=
  ub9 uAJz (by decide +kernel) (ub8 uAJz ⟨0,0,18218450,0,0⟩ ⟨408521948,0,18218450,0,0⟩ (by decide +kernel))
lemma uDSu:Covers 8 8 9 10 1 (5519/512) (1391/128):=
  cover_leaf uAJz uBII.1 uBII.2
def uAJ0:Plan:=⟨(1391/128),(5609/512),2,10,8,8,9,10,1,100208823,11487222,930546890,10000000000,35203827160320,(350300729209/0xa6650e5e000000),⟨0,0,0,0,0,18218450,0,1821845⟩⟩
private lemma uBIJ:Valid uAJ0 /\ Priced uAJ0 :=
  ub9 uAJ0 (by decide +kernel) (ub8 uAJ0 ⟨0,0,18218450,0,0⟩ ⟨0,0,18218450,0,0⟩ (by decide +kernel))
lemma uDSv:Covers 8 8 9 10 1 (1391/128) (5609/512):=
  cover_leaf uAJ0 uBIJ.1 uBIJ.2
lemma uDSt:Covers 8 8 9 10 1 (5519/512) (5609/512):=(join uDSu uDSv)
def uAJ1:Plan:=⟨(5609/512),(5657/512),2,10,8,8,9,10,1,100012217,11585525,927001947,10000000000,35203827160320,(1049986986697/0x1f1485833000000),⟨0,0,0,0,0,18218450,0,1821845⟩⟩
private lemma uBIK:Valid uAJ1 /\ Priced uAJ1 :=
  ub9 uAJ1 (by decide +kernel) (ub8 uAJ1 ⟨0,0,18218450,0,0⟩ ⟨0,0,18218450,0,0⟩ (by decide +kernel))
lemma uDSx:Covers 8 8 9 10 1 (5609/512) (5657/512):=
  cover_leaf uAJ1 uBIK.1 uBIK.2
def uAJ2:Plan:=⟨(5657/512),(5705/512),2,10,8,8,9,10,1,99815609,11683829,927001947,10000000000,35203827160320,(1049071776457/0x1f1485833000000),⟨0,0,0,0,0,18218450,0,1821845⟩⟩
private lemma uBIL:Valid uAJ2 /\ Priced uAJ2 :=
  ub9 uAJ2 (by decide +kernel) (ub8 uAJ2 ⟨0,0,18218450,0,0⟩ ⟨0,0,18218450,0,0⟩ (by decide +kernel))
lemma uDSy:Covers 8 8 9 10 1 (5657/512) (5705/512):=
  cover_leaf uAJ2 uBIL.1 uBIL.2
lemma uDSw:Covers 8 8 9 10 1 (5609/512) (5705/512):=(join uDSx uDSy)
def uAJ3:Plan:=⟨(5705/512),(11525/1024),1,8,8,8,9,10,1,79323244,11801589,1083911096,10000000000,22513333350400,(1380947197121/0x60e8c1940000000),⟨0,0,0,0,0,578703704,0,57870370⟩⟩
private lemma uBIM:Valid uAJ3 /\ Priced uAJ3 :=
  ub9 uAJ3 (by decide +kernel) (ub8 uAJ3 ⟨0,0,578703700,0,0⟩ ⟨0,0,578703700,0,0⟩ (by decide +kernel))
lemma uDS0:Covers 8 8 9 10 1 (5705/512) (11525/1024):=
  cover_leaf uAJ3 uBIM.1 uBIM.2
def uAJ4:Plan:=⟨(11525/1024),(1455/128),1,8,8,8,9,10,1,79205484,11919349,1079104391,10000000000,22513333350400,(1380043389121/0x607abd4a8000000),⟨0,0,0,0,0,578703704,0,57870370⟩⟩
private lemma uBIN:Valid uAJ4 /\ Priced uAJ4 :=
  ub9 uAJ4 (by decide +kernel) (ub8 uAJ4 ⟨0,0,578703700,0,0⟩ ⟨0,0,578703700,0,0⟩ (by decide +kernel))
lemma uDS1:Covers 8 8 9 10 1 (11525/1024) (1455/128):=
  cover_leaf uAJ4 uBIN.1 uBIN.2
lemma uDSz:Covers 8 8 9 10 1 (5705/512) (1455/128):=(join uDS0 uDS1)
def uAJ5:Plan:=⟨(1455/128),(11793/1024),1,8,8,8,9,10,1,79048812,12076021,1079104391,10000000000,22513333350400,(1378840931521/0x607abd4a8000000),⟨0,0,0,0,0,578703704,0,57870370⟩⟩
private lemma uBIO:Valid uAJ5 /\ Priced uAJ5 :=
  ub9 uAJ5 (by decide +kernel) (ub8 uAJ5 ⟨0,0,578703700,0,0⟩ ⟨0,0,578703700,0,0⟩ (by decide +kernel))
lemma uDS3:Covers 8 8 9 10 1 (1455/128) (11793/1024):=
  cover_leaf uAJ5 uBIO.1 uBIO.2
def uAJ6:Plan:=⟨(11793/1024),(5973/512),1,8,8,8,9,10,1,78892140,12232693,1074340130,10000000000,22513333350400,(1377638473921/0x600db1b30000000),⟨0,0,0,0,0,578703704,0,57870370⟩⟩
private lemma uBIP:Valid uAJ6 /\ Priced uAJ6 :=
  ub9 uAJ6 (by decide +kernel) (ub8 uAJ6 ⟨0,0,578703700,0,0⟩ ⟨0,0,578703700,0,0⟩ (by decide +kernel))
lemma uDS4:Covers 8 8 9 10 1 (11793/1024) (5973/512):=
  cover_leaf uAJ6 uBIP.1 uBIP.2
lemma uDS2:Covers 8 8 9 10 1 (1455/128) (5973/512):=(join uDS3 uDS4)
def uAJ7:Plan:=⟨(5973/512),(12147/1024),1,8,8,8,9,10,1,78686316,12438517,1069617752,10000000000,22513333350400,(1376058774721/0x5fa19b840000000),⟨0,0,0,0,0,578703704,0,57870370⟩⟩
private lemma uBIQ:Valid uAJ7 /\ Priced uAJ7 :=
  ub9 uAJ7 (by decide +kernel) (ub8 uAJ7 ⟨0,0,578703700,0,0⟩ ⟨0,0,578703700,0,0⟩ (by decide +kernel))
lemma uDS6:Covers 8 8 9 10 1 (5973/512) (12147/1024):=
  cover_leaf uAJ7 uBIQ.1 uBIQ.2
def uAJ8:Plan:=⟨(12147/1024),(3087/256),1,8,8,8,9,10,1,78480493,12644340,1060296458,10000000000,22513333350400,(2056023562249/0x8e3263d68000000),⟨0,0,0,0,0,578703704,0,57870370⟩⟩
private lemma uBIR:Valid uAJ8 /\ Priced uAJ8 :=
  ub9 uAJ8 (by decide +kernel) (ub8 uAJ8 ⟨0,0,578703700,0,0⟩ ⟨0,0,578703700,0,0⟩ (by decide +kernel))
lemma uDS7:Covers 8 8 9 10 1 (12147/1024) (3087/256):=
  cover_leaf uAJ8 uBIR.1 uBIR.2
lemma uDS5:Covers 8 8 9 10 1 (5973/512) (3087/256):=(join uDS6 uDS7)
def uAJ9:Plan:=⟨(3087/256),(12609/1024),1,14,8,8,9,10,1,95933149,12911604,919992474,10000000000,31393333335040,(6493615329743/0xf6c2deb50000000),⟨0,0,0,0,0,839120370,0,83912037⟩⟩
private lemma uBIS:Valid uAJ9 /\ Priced uAJ9 :=
  ub9 uAJ9 (by decide +kernel) (ub8 uAJ9 ⟨0,0,839120370,0,0⟩ ⟨0,0,839120370,0,0⟩ (by decide +kernel))
lemma uDS9:Covers 8 8 9 10 1 (3087/256) (12609/1024):=
  cover_leaf uAJ9 uBIS.1 uBIS.2
def uAKA:Plan:=⟨(12609/1024),(6435/512),1,14,8,8,9,10,1,95665885,13178868,913088210,10000000000,31393333335040,(6484494945743/0xf4e8cab10000000),⟨0,0,0,0,0,839120370,0,83912037⟩⟩
private lemma uBIT:Valid uAKA /\ Priced uAKA :=
  ub9 uAKA (by decide +kernel) (ub8 uAKA ⟨0,0,839120370,0,0⟩ ⟨0,0,839120370,0,0⟩ (by decide +kernel))
lemma uDTA:Covers 8 8 9 10 1 (12609/1024) (6435/512):=
  cover_leaf uAKA uBIT.1 uBIT.2
lemma uDS8:Covers 8 8 9 10 1 (3087/256) (6435/512):=(join uDS9 uDTA)
def uAJi:Plan:=⟨(6435/512),(13209/1024),1,14,8,8,9,10,1,95318749,13526004,906286802,10000000000,31393333335040,(358641551437/0xd8135b48000000),⟨0,0,0,0,0,839120370,0,83912037⟩⟩
private lemma uBH1:Valid uAJi /\ Priced uAJi :=
  ub9 uAJi (by decide +kernel) (ub8 uAJi ⟨0,0,839120370,0,0⟩ ⟨0,0,839120370,0,0⟩ (by decide +kernel))
lemma uDSV:Covers 8 8 9 10 1 (6435/512) (13209/1024):=
  cover_leaf uAJi uBH1.1 uBH1.2
def uAJj:Plan:=⟨(13209/1024),(3387/256),1,14,8,8,9,10,1,94971614,13873139,902923954,10000000000,31393333335040,(357997616127/0xd7461ac8000000),⟨0,0,0,0,0,839120370,0,83912037⟩⟩
private lemma uBH2:Valid uAJj /\ Priced uAJj :=
  ub9 uAJj (by decide +kernel) (ub8 uAJj ⟨0,0,839120370,0,0⟩ ⟨0,0,839120370,0,0⟩ (by decide +kernel))
lemma uDSW:Covers 8 8 9 10 1 (13209/1024) (3387/256):=
  cover_leaf uAJj uBH2.1 uBH2.2
lemma uDSU:Covers 8 8 9 10 1 (6435/512) (3387/256):=(join uDSV uDSW)
def uAJk:Plan:=⟨(3387/256),(13971/1024),1,14,8,8,9,10,1,94538462,14306291,892983498,10000000000,31393333335040,(119064706389/0x46f7cbb8000000),⟨0,0,0,0,0,839120370,0,83912037⟩⟩
private lemma uBH3:Valid uAJk /\ Priced uAJk :=
  ub9 uAJk (by decide +kernel) (ub8 uAJk ⟨0,0,839120370,0,0⟩ ⟨0,0,839120370,0,0⟩ (by decide +kernel))
lemma uDSY:Covers 8 8 9 10 1 (3387/256) (13971/1024):=
  cover_leaf uAJk uBH3.1 uBH3.2
def uAJl:Plan:=⟨(13971/1024),(7197/512),1,14,8,8,9,10,1,94105311,14739442,886477237,10000000000,31393333335040,(3199225073731/0x76e2c7d74000000),⟨0,0,0,0,0,839120370,0,83912037⟩⟩
private lemma uBH4:Valid uAJl /\ Priced uAJl :=
  ub9 uAJl (by decide +kernel) (ub8 uAJl ⟨0,0,839120370,0,0⟩ ⟨0,0,839120370,0,0⟩ (by decide +kernel))
lemma uDSZ:Covers 8 8 9 10 1 (13971/1024) (7197/512):=
  cover_leaf uAJl uBH4.1 uBH4.2
lemma uDSX:Covers 8 8 9 10 1 (3387/256) (7197/512):=(join uDSY uDSZ)
def uAJm:Plan:=⟨(7197/512),(7449/512),1,14,8,8,9,10,1,93589215,15255538,876893691,10000000000,31393333335040,(3190807935043/0x7599c174c000000),⟨0,0,0,0,0,839120370,0,83912037⟩⟩
private lemma uBH5:Valid uAJm /\ Priced uAJm :=
  ub9 uAJm (by decide +kernel) (ub8 uAJm ⟨0,0,839120370,0,0⟩ ⟨0,0,839120370,0,0⟩ (by decide +kernel))
lemma uDSb:Covers 8 8 9 10 1 (7197/512) (7449/512):=
  cover_leaf uAJm uBH5.1 uBH5.2
def uAJn:Plan:=⟨(7449/512),(7701/512),1,14,8,8,9,10,1,93073120,15771633,867515140,10000000000,32171111111936,(88174429913/0x33b53b04000000),⟨0,0,0,0,0,670331790,0,67033179⟩⟩
private lemma uBH6:Valid uAJn /\ Priced uAJn :=
  ub9 uAJn (by decide +kernel) (ub8 uAJn ⟨0,0,670331790,0,0⟩ ⟨0,0,670331790,0,0⟩ (by decide +kernel))
lemma uDSc:Covers 8 8 9 10 1 (7449/512) (7701/512):=
  cover_leaf uAJn uBH6.1 uBH6.2
lemma uDSa:Covers 8 8 9 10 1 (7197/512) (7701/512):=(join uDSb uDSc)
def uAJo:Plan:=⟨(7701/512),(7985/512),1,14,8,8,9,10,1,92491488,16353265,855318080,10000000000,32171111111936,(791250611617/0x1cad41040000000),⟨0,0,0,0,0,670331790,0,67033179⟩⟩
private lemma uBH7:Valid uAJo /\ Priced uAJo :=
  ub9 uAJo (by decide +kernel) (ub8 uAJo ⟨0,0,670331790,0,0⟩ ⟨0,0,670331790,0,0⟩ (by decide +kernel))
lemma uDSe:Covers 8 8 9 10 1 (7701/512) (7985/512):=
  cover_leaf uAJo uBH7.1 uBH7.2
def uAJp:Plan:=⟨(7985/512),(8269/512),1,14,8,8,9,10,1,91909857,16934896,846393014,10000000000,32171111111936,(349761313793/0xc9cbbad8000000),⟨0,0,0,0,0,670331790,0,67033179⟩⟩
private lemma uBH8:Valid uAJp /\ Priced uAJp :=
  ub9 uAJp (by decide +kernel) (ub8 uAJp ⟨0,0,670331790,0,0⟩ ⟨0,0,670331790,0,0⟩ (by decide +kernel))
lemma uDSf:Covers 8 8 9 10 1 (7985/512) (8269/512):=
  cover_leaf uAJp uBH8.1 uBH8.2
lemma uDSd:Covers 8 8 9 10 1 (7701/512) (8269/512):=(join uDSe uDSf)
def uAJq:Plan:=⟨(8269/512),(4291/256),1,10,8,8,9,10,1,79455553,17575920,906286802,10000000000,26091111111168,(4651177904695/0xf315c6b10000000),⟨0,0,0,0,0,496720679,0,49672068⟩⟩
private lemma uBH9:Valid uAJq /\ Priced uAJq :=
  ub9 uAJq (by decide +kernel) (ub8 uAJq ⟨0,0,496720679,0,0⟩ ⟨0,0,496720679,0,0⟩ (by decide +kernel))
lemma uDSh:Covers 8 8 9 10 1 (8269/512) (4291/256):=
  cover_leaf uAJq uBH9.1 uBH9.2
def uAJr:Plan:=⟨(4291/256),(8895/512),1,10,8,8,9,10,1,78814530,18216943,892983498,10000000000,26091111111168,(30704757295/7143628782698496),⟨0,0,0,0,0,496720679,0,49672068⟩⟩
private lemma uBIA:Valid uAJr /\ Priced uAJr :=
  ub9 uAJr (by decide +kernel) (ub8 uAJr ⟨0,0,496720679,0,0⟩ ⟨0,0,496720679,0,0⟩ (by decide +kernel))
lemma uDSi:Covers 8 8 9 10 1 (4291/256) (8895/512):=
  cover_leaf uAJr uBIA.1 uBIA.2
lemma uDSg:Covers 8 8 9 10 1 (8269/512) (8895/512):=(join uDSh uDSi)
def uAJs:Plan:=⟨(8895/512),(74448821/4194300),1,8,8,8,9,10,1,72512627,18612206,923483910,10000000000,22707777776128,(262300686275/74368747346853888),⟨0,0,0,0,0,536506559,0,53650656⟩⟩
private lemma uBIB:Valid uAJs /\ Priced uAJs :=
  ub9 uAJs (by decide +kernel) (ub8 uAJs ⟨0,0,536506559,0,0⟩ ⟨0,0,536506559,0,0⟩ (by decide +kernel))
lemma uDSj:Covers 8 8 9 10 1 (8895/512) (74448821/4194300):=
  cover_leaf uAJs uBIB.1 uBIB.2
lemma cover2:Covers 8 8 9 10 1 (10485748/1048575) (74448821/4194300):=(join (join (join (join uDSR uDSk) (join uDSn uDSq)) (join (join uDSt uDSw) (join uDSz uDS2))) (join (join (join uDS5 uDS8) (join uDSU uDSX)) (join (join uDSa uDSd) (join uDSg uDSj))))
def uALv:Plan:=⟨(9437173/1048575),(4879018963/536870400),2,10,6,6,8,9,0,104124599,9529334,956141522,10000000000,34450000005120,(8638446102595/0x1007507310000000),⟨0,0,0,0,0,4533442290,260416667,28935185⟩⟩
private lemma uBKE:Valid uALv /\ Priced uALv :=
  ub9 uALv (by decide +kernel) (ub8 uALv ⟨0,0,0,260416665,0⟩ ⟨0,0,0,260416665,0⟩ (by decide +kernel))
lemma uDVj:Covers 6 6 8 9 0 (9437173/1048575) (4879018963/536870400):=
  cover_leaf uALv uBKE.1 uBKE.2
def uALw:Plan:=⟨(4879018963/536870400),(2349/256),2,10,6,6,8,9,0,103940277,9621495,956141522,10000000000,34450000005120,(64894606921/8684062289952768),⟨0,0,0,0,0,0,260416667,28935185⟩⟩
private lemma uBKF:Valid uALw /\ Priced uALw :=
  ub9 uALw (by decide +kernel) (ub8 uALw ⟨0,0,0,260416665,0⟩ ⟨0,0,0,260416665,0⟩ (by decide +kernel))
lemma uDVk:Covers 6 6 8 9 0 (4879018963/536870400) (2349/256):=
  cover_leaf uALw uBKF.1 uBKF.2
lemma uDVi:Covers 6 6 8 9 0 (9437173/1048575) (2349/256):=(join uDVj uDVk)
def uALx:Plan:=⟨(2349/256),(2373/256),2,10,6,6,8,9,0,103743669,9719799,952399282,10000000000,34450000005120,(477923717747/0xe311d6c8000000),⟨0,0,0,0,0,0,260416667,28935185⟩⟩
private lemma uBKG:Valid uALx /\ Priced uALx :=
  ub9 uALx (by decide +kernel) (ub8 uALx ⟨0,0,0,260416665,0⟩ ⟨0,0,0,260416665,0⟩ (by decide +kernel))
lemma uDVm:Covers 6 6 8 9 0 (2349/256) (2373/256):=
  cover_leaf uALx uBKG.1 uBKG.2
def uALy:Plan:=⟨(2373/256),(2397/256),2,10,6,6,8,9,0,103547061,9818103,952399282,10000000000,34450000005120,(477490197107/0xe311d6c8000000),⟨0,0,0,0,0,0,260416667,28935185⟩⟩
private lemma uBKH:Valid uALy /\ Priced uALy :=
  ub9 uALy (by decide +kernel) (ub8 uALy ⟨0,0,0,260416665,0⟩ ⟨0,0,0,260416665,0⟩ (by decide +kernel))
lemma uDVn:Covers 6 6 8 9 0 (2373/256) (2397/256):=
  cover_leaf uALy uBKH.1 uBKH.2
lemma uDVl:Covers 6 6 8 9 0 (2349/256) (2397/256):=(join uDVm uDVn)
def uALz:Plan:=⟨(2397/256),(19/2),2,10,6,6,8,9,0,103260341,9961463,952399282,10000000000,34450000005120,(476857979507/0xe311d6c8000000),⟨0,0,0,0,0,0,260416667,28935185⟩⟩
private lemma uBKI:Valid uALz /\ Priced uALz :=
  ub9 uALz (by decide +kernel) (ub8 uALz ⟨0,0,0,260416665,0⟩ ⟨0,0,0,260416665,0⟩ (by decide +kernel))
lemma uDVo:Covers 6 6 8 9 0 (2397/256) (19/2):=
  cover_leaf uALz uBKI.1 uBKI.2
lemma cover3:Covers 6 6 8 9 0 (9437173/1048575) (19/2):=(join uDVi (join uDVl uDVo))
def uAOk:Plan:=⟨(10485748/1048575),(10837021601/1073740800),2,10,8,4,8,10,0,102017209,10583029,941346283,10000000000,35245714285504,(2838235510367/0x5429b4e08000000),⟨3008432540,425347222,431547619,0,25531046,0,31731443,620040⟩⟩
private lemma uBM3:Valid uAOk /\ Priced uAOk :=
  ub9 uAOk (by decide +kernel) (ub8 uAOk ⟨0,0,0,31731443,25531043⟩ ⟨431547619,0,0,25531049,25531046⟩ (by decide +kernel))
lemma uDZl:Covers 8 4 8 10 0 (10485748/1048575) (10837021601/1073740800):=
  cover_leaf uAOk uBM3.1 uBM3.2
def uAOl:Plan:=⟨(10837021601/1073740800),(5215/512),2,10,8,4,8,10,0,101822647,10680310,941346283,10000000000,35245714285504,(708929007437/94759019524128768),⟨3008432540,425347222,431547619,0,25531046,0,31731443,620040⟩⟩
private lemma uBM4:Valid uAOl /\ Priced uAOl :=
  ub9 uAOl (by decide +kernel) (ub8 uAOl ⟨0,0,0,31731443,25531043⟩ ⟨431547619,0,0,25531049,25531046⟩ (by decide +kernel))
lemma uDZm:Covers 8 4 8 10 0 (10837021601/1073740800) (5215/512):=
  cover_leaf uAOl uBM4.1 uBM4.2
lemma uDZk:Covers 8 4 8 10 0 (10485748/1048575) (5215/512):=(join uDZl uDZm)
def uAOm:Plan:=⟨(5215/512),(5263/512),2,10,8,4,8,10,0,101626039,10778614,937718742,10000000000,35245714285504,(33124901695/0xfb84094300000),⟨3008432540,425347222,431547619,0,25531046,0,31731443,620040⟩⟩
private lemma uBM5:Valid uAOm /\ Priced uAOm :=
  ub9 uAOm (by decide +kernel) (ub8 uAOm ⟨0,0,0,31731443,25531043⟩ ⟨431547619,0,0,25531049,25531046⟩ (by decide +kernel))
lemma uDZo:Covers 8 4 8 10 0 (5215/512) (5263/512):=
  cover_leaf uAOm uBM5.1 uBM5.2
def uAOn:Plan:=⟨(5263/512),(5311/512),2,10,8,4,8,10,0,101429431,10876918,937718742,10000000000,35245714285504,(33095668543/0xfb84094300000),⟨3008432540,425347222,431547619,0,25531046,0,31731443,620040⟩⟩
private lemma uBM6:Valid uAOn /\ Priced uAOn :=
  ub9 uAOn (by decide +kernel) (ub8 uAOn ⟨0,0,0,31731443,25531043⟩ ⟨431547619,0,0,25531049,25531046⟩ (by decide +kernel))
lemma uDZp:Covers 8 4 8 10 0 (5263/512) (5311/512):=
  cover_leaf uAOn uBM6.1 uBM6.2
lemma uDZn:Covers 8 4 8 10 0 (5215/512) (5311/512):=(join uDZo uDZp)
def uAOo:Plan:=⟨(5311/512),(21/2),2,10,8,4,8,10,0,101163191,11010038,937718742,10000000000,35245714285504,(33056081983/0xfb84094300000),⟨3008432540,425347222,431547619,0,25531046,0,31731443,620040⟩⟩
private lemma uBM7:Valid uAOo /\ Priced uAOo :=
  ub9 uAOo (by decide +kernel) (ub8 uAOo ⟨0,0,0,31731443,25531043⟩ ⟨431547619,0,0,25531049,25531046⟩ (by decide +kernel))
lemma uDZq:Covers 8 4 8 10 0 (5311/512) (21/2):=
  cover_leaf uAOo uBM7.1 uBM7.2
lemma cover4:Covers 8 4 8 10 0 (10485748/1048575) (21/2):=(join uDZk (join uDZn uDZq))
end ProximityPrize.SubmissionBinaryLower.uje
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
def uALH:Plan:=⟨(10485748/1048575),(5426375113/536870400),2,6,8,4,7,10,0,78359929,10598389,1139756673,10000000000,22530000000512,(2441747458189/0x98da70a24000000),⟨607638889,86805556,86805556,0,992063492,0,992063492,0⟩⟩
private lemma uBJa:Valid uALH /\ Priced uALH :=
  ub9 uALH (by decide +kernel) (ub8 uALH ⟨0,0,0,992063492,992063492⟩ ⟨86805556,0,0,992063492,992063492⟩ (by decide +kernel))
lemma uDUm:Covers 8 4 7 10 0 (10485748/1048575) (5426375113/536870400):=
  cover_leaf uALH uBJa.1 uBJa.2
def uALI:Plan:=⟨(5426375113/536870400),(2615/256),2,10,8,4,7,10,0,101761207,10711030,941346283,10000000000,35238571428736,(708730103117/94759019524128768),⟨2977430556,425347222,425347222,0,25531046,6200397,25531046,620040⟩⟩
private lemma uBJb:Valid uALI /\ Priced uALI :=
  ub9 uALI (by decide +kernel) (ub8 uALI ⟨0,0,6200397,25531046,25531043⟩ ⟨425347222,0,6200397,25531046,25531043⟩ (by decide +kernel))
lemma uDUn:Covers 8 4 7 10 0 (5426375113/536870400) (2615/256):=
  cover_leaf uALI uBJb.1 uBJb.2
lemma uDUl:Covers 8 4 7 10 0 (10485748/1048575) (2615/256):=(join uDUm uDUn)
def uALJ:Plan:=⟨(2615/256),(2639/256),2,10,8,4,7,10,0,101564599,10809334,937718742,10000000000,35238571428736,(1947986255/0xecb881300000),⟨2977430556,425347222,425347222,0,25531046,6200397,25531046,620040⟩⟩
private lemma uBJc:Valid uALJ /\ Priced uALJ :=
  ub9 uALJ (by decide +kernel) (ub8 uALJ ⟨0,0,6200397,25531046,25531043⟩ ⟨425347222,0,6200397,25531046,25531043⟩ (by decide +kernel))
lemma uDUp:Covers 8 4 7 10 0 (2615/256) (2639/256):=
  cover_leaf uALJ uBJc.1 uBJc.2
def uALK:Plan:=⟨(2639/256),(2663/256),2,10,8,4,7,10,0,101367991,10907638,937718742,10000000000,35238571428736,(33086533183/0xfb84094300000),⟨2977430556,425347222,425347222,0,25531046,6200397,25531046,620040⟩⟩
private lemma uBJd:Valid uALK /\ Priced uALK :=
  ub9 uALK (by decide +kernel) (ub8 uALK ⟨0,0,6200397,25531046,25531043⟩ ⟨425347222,0,6200397,25531046,25531043⟩ (by decide +kernel))
lemma uDUq:Covers 8 4 7 10 0 (2639/256) (2663/256):=
  cover_leaf uALK uBJd.1 uBJd.2
lemma uDUo:Covers 8 4 7 10 0 (2615/256) (2663/256):=(join uDUp uDUq)
def uALL:Plan:=⟨(2663/256),(2687/256),2,10,8,4,7,10,0,101171383,11005942,937718742,10000000000,35238571428736,(33057300031/0xfb84094300000),⟨2977430556,425347222,425347222,0,25531046,6200397,25531046,620040⟩⟩
private lemma uBJe:Valid uALL /\ Priced uALL :=
  ub9 uALL (by decide +kernel) (ub8 uALL ⟨0,0,6200397,25531046,25531043⟩ ⟨425347222,0,6200397,25531046,25531043⟩ (by decide +kernel))
lemma uDUs:Covers 8 4 7 10 0 (2663/256) (2687/256):=
  cover_leaf uALL uBJe.1 uBJe.2
def uALM:Plan:=⟨(2687/256),(2711/256),2,10,8,4,7,10,0,100974775,11104246,934119050,10000000000,35238571428736,(33028066879/0xfa8cdd6d00000),⟨2977430556,425347222,425347222,0,25531046,6200397,25531046,620040⟩⟩
private lemma uBJf:Valid uALM /\ Priced uALM :=
  ub9 uALM (by decide +kernel) (ub8 uALM ⟨0,0,6200397,25531046,25531043⟩ ⟨425347222,0,6200397,25531046,25531043⟩ (by decide +kernel))
lemma uDUt:Covers 8 4 7 10 0 (2687/256) (2711/256):=
  cover_leaf uALM uBJf.1 uBJf.2
lemma uDUr:Covers 8 4 7 10 0 (2663/256) (2711/256):=(join uDUs uDUt)
def uALN:Plan:=⟨(2711/256),(5469/512),2,10,8,4,7,10,0,100782263,11200502,934119050,10000000000,35206825438208,(32999442751/0xfa8cdd6d00000),⟨2808641975,401234568,401234568,0,0,23423721,0,2342372⟩⟩
private lemma uBJg:Valid uALN /\ Priced uALN :=
  ub9 uALN (by decide +kernel) (ub8 uALN ⟨0,0,23423720,0,0⟩ ⟨401234568,0,23423720,0,0⟩ (by decide +kernel))
lemma uDUv:Covers 8 4 7 10 0 (2711/256) (5469/512):=
  cover_leaf uALN uBJg.1 uBJg.2
def uALO:Plan:=⟨(5469/512),(1379/128),2,10,8,4,7,10,0,100589751,11296758,930546890,10000000000,35206825438208,(116963934163/0x377704ca000000),⟨2808641975,401234568,401234568,0,0,23423721,0,2342372⟩⟩
private lemma uBJh:Valid uALO /\ Priced uALO :=
  ub9 uALO (by decide +kernel) (ub8 uALO ⟨0,0,23423720,0,0⟩ ⟨401234568,0,23423720,0,0⟩ (by decide +kernel))
lemma uDUw:Covers 8 4 7 10 0 (5469/512) (1379/128):=
  cover_leaf uALO uBJh.1 uBJh.2
lemma uDUu:Covers 8 4 7 10 0 (2711/256) (1379/128):=(join uDUv uDUw)
def uALP:Plan:=⟨(1379/128),(11125/1024),2,10,8,4,7,10,0,100399287,11391990,930546890,10000000000,35206825438208,(350596265849/0xa6650e5e000000),⟨2808641975,401234568,401234568,0,0,23423721,0,2342372⟩⟩
private lemma uBJi:Valid uALP /\ Priced uALP :=
  ub9 uALP (by decide +kernel) (ub8 uALP ⟨0,0,23423720,0,0⟩ ⟨401234568,0,23423720,0,0⟩ (by decide +kernel))
lemma uDUy:Covers 8 4 7 10 0 (1379/128) (11125/1024):=
  cover_leaf uALP uBJi.1 uBJi.2
def uALQ:Plan:=⟨(11125/1024),(5609/512),2,10,8,4,7,10,0,100208823,11487222,930546890,10000000000,35206825438208,(350300729209/0xa6650e5e000000),⟨0,0,0,0,0,23423721,0,2342372⟩⟩
private lemma uBJj:Valid uALQ /\ Priced uALQ :=
  ub9 uALQ (by decide +kernel) (ub8 uALQ ⟨0,0,23423720,0,0⟩ ⟨0,0,23423720,0,0⟩ (by decide +kernel))
lemma uDUz:Covers 8 4 7 10 0 (11125/1024) (5609/512):=
  cover_leaf uALQ uBJj.1 uBJj.2
lemma uDUx:Covers 8 4 7 10 0 (1379/128) (5609/512):=(join uDUy uDUz)
def uALR:Plan:=⟨(5609/512),(11313/1024),2,10,8,4,7,10,0,100014265,11584501,927001947,10000000000,35206825438208,(1049996520137/0x1f1485833000000),⟨0,0,0,0,0,23423721,0,2342372⟩⟩
private lemma uBJk:Valid uALR /\ Priced uALR :=
  ub9 uALR (by decide +kernel) (ub8 uALR ⟨0,0,23423720,0,0⟩ ⟨0,0,23423720,0,0⟩ (by decide +kernel))
lemma uDU1:Covers 8 4 7 10 0 (5609/512) (11313/1024):=
  cover_leaf uALR uBJk.1 uBJk.2
def uALS:Plan:=⟨(11313/1024),(713/64),2,10,8,4,7,10,0,99819705,11681781,927001947,10000000000,35206825438208,(349696947779/0xa5c2c811000000),⟨0,0,0,0,0,23423721,0,2342372⟩⟩
private lemma uBJl:Valid uALS /\ Priced uALS :=
  ub9 uALS (by decide +kernel) (ub8 uALS ⟨0,0,23423720,0,0⟩ ⟨0,0,23423720,0,0⟩ (by decide +kernel))
lemma uDU2:Covers 8 4 7 10 0 (11313/1024) (713/64):=
  cover_leaf uALS uBJl.1 uBJl.2
lemma uDU0:Covers 8 4 7 10 0 (5609/512) (713/64):=(join uDU1 uDU2)
def uALT:Plan:=⟨(713/64),(11509/1024),2,10,8,4,7,10,0,99612857,11785205,927001947,10000000000,35206825438208,(1045781162143/0x1f1485833000000),⟨0,0,0,0,0,23423721,0,2342372⟩⟩
private lemma uBJm:Valid uALT /\ Priced uALT :=
  ub9 uALT (by decide +kernel) (ub8 uALT ⟨0,0,23423720,0,0⟩ ⟨0,0,23423720,0,0⟩ (by decide +kernel))
lemma uDU4:Covers 8 4 7 10 0 (713/64) (11509/1024):=
  cover_leaf uALT uBJm.1 uBJm.2
def uALU:Plan:=⟨(11509/1024),(5805/512),2,10,8,4,7,10,0,99406009,11888629,923483910,10000000000,35206825438208,(1044838142111/0x1ef653736000000),⟨0,0,0,0,0,23423721,0,2342372⟩⟩
private lemma uBJn:Valid uALU /\ Priced uALU :=
  ub9 uALU (by decide +kernel) (ub8 uALU ⟨0,0,23423720,0,0⟩ ⟨0,0,23423720,0,0⟩ (by decide +kernel))
lemma uDU5:Covers 8 4 7 10 0 (11509/1024) (5805/512):=
  cover_leaf uALU uBJn.1 uBJn.2
lemma uDU3:Covers 8 4 7 10 0 (713/64) (5805/512):=(join uDU4 uDU5)
def uALV:Plan:=⟨(5805/512),(2929/256),2,10,8,4,7,10,0,99188921,11997173,923483910,10000000000,35206825438208,(1043848437919/0x1ef653736000000),⟨0,0,0,0,0,23423721,0,2342372⟩⟩
private lemma uBJo:Valid uALV /\ Priced uALV :=
  ub9 uALV (by decide +kernel) (ub8 uALV ⟨0,0,23423720,0,0⟩ ⟨0,0,23423720,0,0⟩ (by decide +kernel))
lemma uDU7:Covers 8 4 7 10 0 (5805/512) (2929/256):=
  cover_leaf uALV uBJo.1 uBJo.2
def uALW:Plan:=⟨(2929/256),(5911/512),2,10,8,4,7,10,0,98971833,12105717,919992474,10000000000,35206825438208,(347619577909/0xa481e9ce000000),⟨0,0,0,0,0,23423721,0,2342372⟩⟩
private lemma uBJp:Valid uALW /\ Priced uALW :=
  ub9 uALW (by decide +kernel) (ub8 uALW ⟨0,0,23423720,0,0⟩ ⟨0,0,23423720,0,0⟩ (by decide +kernel))
lemma uDU8:Covers 8 4 7 10 0 (2929/256) (5911/512):=
  cover_leaf uALW uBJp.1 uBJp.2
lemma uDU6:Covers 8 4 7 10 0 (5805/512) (5911/512):=(join uDU7 uDU8)
def uALX:Plan:=⟨(5911/512),(1979/100),0,6,8,4,7,10,0,70879679,20751300,880065100,10000000000,0xf7a71e7a400,(271077227739/0x1a3a5d260000000),⟨0,0,0,0,0,1481894841,0,148189484⟩⟩
private lemma uBJq:Valid uALX /\ Priced uALX :=
  ub9 uALX (by decide +kernel) (ub8 uALX ⟨0,0,1481894840,0,0⟩ ⟨0,0,1481894840,0,0⟩ (by decide +kernel))
lemma uDU9:Covers 8 4 7 10 0 (5911/512) (1979/100):=
  cover_leaf uALX uBJq.1 uBJq.2
lemma uBio:Covers 8 4 7 10 0 (10485748/1048575) (1979/100):=(join (join (join uDUl uDUo) (join uDUr uDUu)) (join (join uDUx uDU0) (join uDU3 (join uDU6 uDU9))))
def uALY:Plan:=⟨(527/50),(136081/12800),2,10,8,6,9,10,1,100887777,11147745,934119050,10000000000,35241249998080,(264121050911/0x7d466eb6800000),⟨2993706597,425347222,430772569,0,25531046,30956393,0,542535⟩⟩
private lemma uBJr:Valid uALY /\ Priced uALY :=
  ub9 uALY (by decide +kernel) (ub8 uALY ⟨0,0,30956393,0,25531043⟩ ⟨430772569,0,25531049,0,25531046⟩ (by decide +kernel))
lemma uDVB:Covers 8 6 9 10 1 (527/50) (136081/12800):=
  cover_leaf uALY uBJr.1 uBJr.2
def uALZ:Plan:=⟨(136081/12800),(2745/256),2,10,8,6,9,10,1,100696247,11243510,934119050,10000000000,35241249998080,(32986653247/0xfa8cdd6d00000),⟨2993706597,425347222,430772569,0,25531046,30956393,0,542535⟩⟩
private lemma uBJs:Valid uALZ /\ Priced uALZ :=
  ub9 uALZ (by decide +kernel) (ub8 uALZ ⟨0,0,30956393,0,25531043⟩ ⟨430772569,0,25531049,0,25531046⟩ (by decide +kernel))
lemma uDVC:Covers 8 6 9 10 1 (136081/12800) (2745/256):=
  cover_leaf uALZ uBJs.1 uBJs.2
lemma uDVA:Covers 8 6 9 10 1 (527/50) (2745/256):=(join uDVB uDVC)
def uALd:Plan:=⟨(2745/256),(11073/1024),2,10,8,6,9,10,1,100505783,11338742,930546890,10000000000,35241249998080,(1052284536427/0x1f32f2b1a000000),⟨2993706597,425347222,430772569,0,25531046,30956393,0,542535⟩⟩
private lemma uBJw:Valid uALd /\ Priced uALd :=
  ub9 uALd (by decide +kernel) (ub8 uALd ⟨0,0,30956393,0,25531043⟩ ⟨430772569,0,25531049,0,25531046⟩ (by decide +kernel))
lemma uDVI:Covers 8 6 9 10 1 (2745/256) (11073/1024):=
  cover_leaf uALd uBJw.1 uBJw.2
def uALe:Plan:=⟨(11073/1024),(5583/512),2,10,8,6,9,10,1,100315319,11433974,930546890,10000000000,35216944440832,(1051397926507/0x1f32f2b1a000000),⟨2870129244,401234568,421730324,0,0,20495756,0,2049576⟩⟩
private lemma uBJx:Valid uALe /\ Priced uALe :=
  ub9 uALe (by decide +kernel) (ub8 uALe ⟨0,0,20495756,0,0⟩ ⟨421730324,0,4,0,0⟩ (by decide +kernel))
lemma uDVJ:Covers 8 6 9 10 1 (11073/1024) (5583/512):=
  cover_leaf uALe uBJx.1 uBJx.2
lemma uDVH:Covers 8 6 9 10 1 (2745/256) (5583/512):=(join uDVI uDVJ)
def uALf:Plan:=⟨(5583/512),(11259/1024),2,10,8,6,9,10,1,100124855,11529206,930546890,10000000000,35216944440576,(1050511316587/0x1f32f2b1a000000),⟨61487269,0,20495756,0,0,20495756,0,2049576⟩⟩
private lemma uBJy:Valid uALf /\ Priced uALf :=
  ub9 uALf (by decide +kernel) (ub8 uALf ⟨0,0,20495756,0,0⟩ ⟨20495756,0,4,0,0⟩ (by decide +kernel))
lemma uDVL:Covers 8 6 9 10 1 (5583/512) (11259/1024):=
  cover_leaf uALf uBJy.1 uBJy.2
def uALg:Plan:=⟨(11259/1024),(1419/128),2,10,8,6,9,10,1,99934393,11624437,927001947,10000000000,35241249996096,(1049624715977/0x1f1485833000000),⟨16276042,0,5425347,0,25531046,30956393,0,542535⟩⟩
private lemma uBJz:Valid uALg /\ Priced uALg :=
  ub9 uALg (by decide +kernel) (ub8 uALg ⟨0,0,30956393,0,25531043⟩ ⟨5425347,0,25531049,0,25531046⟩ (by decide +kernel))
lemma uDVM:Covers 8 6 9 10 1 (11259/1024) (1419/128):=
  cover_leaf uALg uBJz.1 uBJz.2
lemma uDVK:Covers 8 6 9 10 1 (5583/512) (1419/128):=(join uDVL uDVM)
def uALh:Plan:=⟨(1419/128),(5725/512),2,10,8,6,9,10,1,99733689,11724789,927001947,10000000000,35241249996096,(116521159873/0x3740ed5b000000),⟨16276042,0,5425347,0,25531046,30956393,0,542535⟩⟩
private lemma uBJ0:Valid uALh /\ Priced uALh :=
  ub9 uALh (by decide +kernel) (ub8 uALh ⟨0,0,30956393,0,25531043⟩ ⟨5425347,0,25531049,0,25531046⟩ (by decide +kernel))
lemma uDVO:Covers 8 6 9 10 1 (1419/128) (5725/512):=
  cover_leaf uALh uBJ0.1 uBJ0.2
def uALi:Plan:=⟨(5725/512),(2887/256),2,10,8,6,9,10,1,99532985,11825141,923483910,10000000000,35241249996096,(209083405139/0x63143e3e000000),⟨16276042,0,5425347,0,25531046,30956393,0,542535⟩⟩
private lemma uBJ1:Valid uALi /\ Priced uALi :=
  ub9 uALi (by decide +kernel) (ub8 uALi ⟨0,0,30956393,0,25531043⟩ ⟨5425347,0,25531049,0,25531046⟩ (by decide +kernel))
lemma uDVP:Covers 8 6 9 10 1 (5725/512) (2887/256):=
  cover_leaf uALi uBJ1.1 uBJ1.2
lemma uDVN:Covers 8 6 9 10 1 (1419/128) (2887/256):=(join uDVO uDVP)
def uALj:Plan:=⟨(2887/256),(11651/1024),2,10,8,6,9,10,1,99322041,11930613,923483910,10000000000,35241249995520,(348151777333/0xa521bd12000000),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private lemma uBJ2:Valid uALj /\ Priced uALj :=
  ub9 uALj (by decide +kernel) (ub8 uALj ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide +kernel))
lemma uDVR:Covers 8 6 9 10 1 (2887/256) (11651/1024):=
  cover_leaf uALj uBJ2.1 uBJ2.2
def uALk:Plan:=⟨(11651/1024),(5877/512),2,10,8,6,9,10,1,99111097,12036085,923483910,10000000000,35241249995520,(1043493638303/0x1ef653736000000),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private lemma uBJ3:Valid uALk /\ Priced uALk :=
  ub9 uALk (by decide +kernel) (ub8 uALk ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide +kernel))
lemma uDVS:Covers 8 6 9 10 1 (11651/1024) (5877/512):=
  cover_leaf uALk uBJ3.1 uBJ3.2
lemma uDVQ:Covers 8 6 9 10 1 (2887/256) (5877/512):=(join uDVR uDVS)
def uALl:Plan:=⟨(5877/512),(11861/1024),2,10,8,6,9,10,1,98891961,12145653,919992474,10000000000,35241249995520,(115832733031/0x36d5f89a000000),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private lemma uBJ4:Valid uALl /\ Priced uALl :=
  ub9 uALl (by decide +kernel) (ub8 uALl ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide +kernel))
lemma uDVU:Covers 8 6 9 10 1 (5877/512) (11861/1024):=
  cover_leaf uALl uBJ4.1 uBJ4.2
def uALm:Plan:=⟨(11861/1024),(187/16),2,10,8,6,9,10,1,98672825,12255221,919992474,10000000000,35241249995520,(1041495556255/0x1ed85bd6a000000),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private lemma uBJ5:Valid uALm /\ Priced uALm :=
  ub9 uALm (by decide +kernel) (ub8 uALm ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide +kernel))
lemma uDVV:Covers 8 6 9 10 1 (11861/1024) (187/16):=
  cover_leaf uALm uBJ5.1 uBJ5.2
lemma uDVT:Covers 8 6 9 10 1 (5877/512) (187/16):=(join uDVU uDVV)
def uALn:Plan:=⟨(187/16),(12079/1024),2,10,8,6,9,10,1,98445497,12368885,916527340,10000000000,35241249995520,(2076350407021/0x3d753c098000000),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private lemma uBJ6:Valid uALn /\ Priced uALn :=
  ub9 uALn (by decide +kernel) (ub8 uALn ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide +kernel))
lemma uDVX:Covers 8 6 9 10 1 (187/16) (12079/1024):=
  cover_leaf uALn uBJ6.1 uBJ6.2
def uALo:Plan:=⟨(12079/1024),(6095/512),2,10,8,6,9,10,1,98218169,12482549,916527340,10000000000,35241249995520,(414864693065/0xc4aa59b8000000),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private lemma uBJ7:Valid uALo /\ Priced uALo :=
  ub9 uALo (by decide +kernel) (ub8 uALo ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide +kernel))
lemma uDVY:Covers 8 6 9 10 1 (12079/1024) (6095/512):=
  cover_leaf uALo uBJ7.1 uBJ7.2
lemma uDVW:Covers 8 6 9 10 1 (187/16) (6095/512):=(join uDVX uDVY)
def uALp:Plan:=⟨(6095/512),(769/64),2,10,8,6,9,10,1,97984699,12599284,913088210,10000000000,35241249995520,(1657793407403/0x30fb5bbd0000000),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private lemma uBJ8:Valid uALp /\ Priced uALp :=
  ub9 uALp (by decide +kernel) (ub8 uALp ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide +kernel))
lemma uDVa:Covers 8 6 9 10 1 (6095/512) (769/64):=
  cover_leaf uALp uBJ8.1 uBJ8.2
def uALq:Plan:=⟨(769/64),(6209/512),2,10,8,6,9,10,1,97751227,12716020,913088210,10000000000,35241249995520,(8280640141399/0xf4e8cab10000000),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private lemma uBJ9:Valid uALq /\ Priced uALq :=
  ub9 uALq (by decide +kernel) (ub8 uALq ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide +kernel))
lemma uDVb:Covers 8 6 9 10 1 (769/64) (6209/512):=
  cover_leaf uALq uBJ9.1 uBJ9.2
lemma uDVZ:Covers 8 6 9 10 1 (6095/512) (6209/512):=(join uDVa uDVb)
def uALr:Plan:=⟨(6209/512),(12533/1024),2,10,8,6,9,10,1,97515707,12833780,913088210,10000000000,35241249995520,(687856226611/91914468757340160),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private lemma uBKA:Valid uALr /\ Priced uALr :=
  ub9 uALr (by decide +kernel) (ub8 uALr ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide +kernel))
lemma uDVd:Covers 8 6 9 10 1 (6209/512) (12533/1024):=
  cover_leaf uALr uBKA.1 uBKA.2
def uALs:Plan:=⟨(12533/1024),(1581/128),2,10,8,6,9,10,1,97280187,12951540,909674793,10000000000,35241249995520,(687170981171/91570862951497728),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private lemma uBKB:Valid uALs /\ Priced uALs :=
  ub9 uALs (by decide +kernel) (ub8 uALs ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide +kernel))
lemma uDVe:Covers 8 6 9 10 1 (12533/1024) (1581/128):=
  cover_leaf uALs uBKB.1 uBKB.2
lemma uDVc:Covers 8 6 9 10 1 (6209/512) (1581/128):=(join uDVd uDVe)
def uALt:Plan:=⟨(1581/128),(12763/1024),2,10,8,6,9,10,1,97044667,13069300,909674793,10000000000,35241249995520,(76276192859/0x2425b0c6000000),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private lemma uBKC:Valid uALt /\ Priced uALt :=
  ub9 uALt (by decide +kernel) (ub8 uALt ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide +kernel))
lemma uDVg:Covers 8 6 9 10 1 (1581/128) (12763/1024):=
  cover_leaf uALt uBKC.1 uBKC.2
def uALu:Plan:=⟨(12763/1024),(6439/512),2,10,8,6,9,10,1,96809147,13187060,906286802,10000000000,35241249995520,(685800490291/91229816610619392),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private lemma uBKD:Valid uALu /\ Priced uALu :=
  ub9 uALu (by decide +kernel) (ub8 uALu ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide +kernel))
lemma uDVh:Covers 8 6 9 10 1 (12763/1024) (6439/512):=
  cover_leaf uALu uBKD.1 uBKD.2
lemma uDVf:Covers 8 6 9 10 1 (1581/128) (6439/512):=(join uDVg uDVh)
def uALa:Plan:=⟨(6439/512),(13001/1024),1,8,8,6,9,10,1,77811821,13313012,1046615203,10000000000,22929999998848,(2048527080457/0x8c5cae6ec000000),⟨0,0,0,0,0,651041667,0,65104167⟩⟩
private lemma uBJt:Valid uALa /\ Priced uALa :=
  ub9 uALa (by decide +kernel) (ub8 uALa ⟨0,0,651041667,0,0⟩ ⟨0,0,651041667,0,0⟩ (by decide +kernel))
lemma uDVE:Covers 8 6 9 10 1 (6439/512) (13001/1024):=
  cover_leaf uALa uBJt.1 uBJt.2
def uALb:Plan:=⟨(13001/1024),(3281/256),1,8,8,6,9,10,1,77685869,13438964,1042132908,10000000000,22929999998848,(2047115032585/0x8bc2cb430000000),⟨0,0,0,0,0,651041667,0,65104167⟩⟩
private lemma uBJu:Valid uALb /\ Priced uALb :=
  ub9 uALb (by decide +kernel) (ub8 uALb ⟨0,0,651041667,0,0⟩ ⟨0,0,651041667,0,0⟩ (by decide +kernel))
lemma uDVF:Covers 8 6 9 10 1 (13001/1024) (3281/256):=
  cover_leaf uALb uBJu.1 uBJu.2
lemma uDVD:Covers 8 6 9 10 1 (6439/512) (3281/256):=(join uDVE uDVF)
def uALc:Plan:=⟨(3281/256),(74448821/4194300),0,6,8,6,9,10,1,70879679,18612206,934119050,10000000000,17658750000384,(271077227739/0x1bd6c3450000000),⟨0,0,0,0,0,1296657986,0,129665799⟩⟩
private lemma uBJv:Valid uALc /\ Priced uALc :=
  ub9 uALc (by decide +kernel) (ub8 uALc ⟨0,0,1296657986,0,0⟩ ⟨0,0,1296657986,0,0⟩ (by decide +kernel))
lemma uDVG:Covers 8 6 9 10 1 (3281/256) (74448821/4194300):=
  cover_leaf uALc uBJv.1 uBJv.2
lemma uBip:Covers 8 6 9 10 1 (527/50) (74448821/4194300):=(join (join (join uDVA (join uDVH uDVK)) (join uDVN (join uDVQ uDVT))) (join (join uDVW (join uDVZ uDVc)) (join uDVf (join uDVD uDVG))))
end ProximityPrize.SubmissionBinaryLower.uje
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
def uANc:Plan:=⟨(14680048/1048575),(15134081951/1073740800),2,12,12,10,13,14,0,105437793,14779377,820701465,10000000000,42780000000000,(1285586921821/0x1b84231e1000000),⟨0,0,0,0,0,4755890741,0,0⟩⟩
private lemma uBLv:Valid uANc /\ Priced uANc :=
  ub9 uANc (by decide +kernel) (ub8 uANc ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDYD:Covers 12 10 13 14 0 (14680048/1048575) (15134081951/1073740800):=
  cover_leaf uANc uBLv.1 uBLv.2
def uANd:Plan:=⟨(15134081951/1073740800),(7265/512),2,12,12,10,13,14,0,105239135,14878706,817942802,10000000000,42780000000000,(2569120216567/0x36d8eb344000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBLw:Valid uANd /\ Priced uANd :=
  ub9 uANd (by decide +kernel) (ub8 uANd ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDYE:Covers 12 10 13 14 0 (15134081951/1073740800) (7265/512):=
  cover_leaf uANd uBLw.1 uBLw.2
lemma uDYC:Covers 12 10 13 14 0 (14680048/1048575) (7265/512):=(join uDYD uDYE)
def uANv:Plan:=⟨(7265/512),(457/32),2,12,12,10,13,14,0,105046623,14974962,817942802,10000000000,42780000000000,(2567130123767/0x36d8eb344000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBME:Valid uANv /\ Priced uANv :=
  ub9 uANv (by decide +kernel) (ub8 uANv ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDYf:Covers 12 10 13 14 0 (7265/512) (457/32):=
  cover_leaf uANv uBME.1 uBME.2
def uANw:Plan:=⟨(457/32),(7359/512),2,12,12,10,13,14,0,104854111,15071218,817942802,10000000000,42780000000000,(1137742994531/0x186068890000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBMF:Valid uANw /\ Priced uANw :=
  ub9 uANw (by decide +kernel) (ub8 uANw ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDYg:Covers 12 10 13 14 0 (457/32) (7359/512):=
  cover_leaf uANw uBMF.1 uBMF.2
lemma uDYe:Covers 12 10 13 14 0 (7265/512) (7359/512):=(join uDYf uDYg)
def uANx:Plan:=⟨(7359/512),(14809/1024),2,12,12,10,13,14,0,104667743,15164402,815202622,10000000000,42780000000000,(87454194223/8416511060344832),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBMG:Valid uANx /\ Priced uANx :=
  ub9 uANx (by decide +kernel) (ub8 uANx ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDYi:Covers 12 10 13 14 0 (7359/512) (14809/1024):=
  cover_leaf uANx uBMG.1 uBMG.2
def uANy:Plan:=⟨(14809/1024),(3725/256),2,12,12,10,13,14,0,104481375,15257586,815202622,10000000000,42780000000000,(87389696559/8416511060344832),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBMH:Valid uANy /\ Priced uANy :=
  ub9 uANy (by decide +kernel) (ub8 uANy ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDYj:Covers 12 10 13 14 0 (14809/1024) (3725/256):=
  cover_leaf uANy uBMH.1 uBMH.2
lemma uDYh:Covers 12 10 13 14 0 (7359/512) (3725/256):=(join uDYi uDYj)
def uANz:Plan:=⟨(3725/256),(3747/256),2,12,12,10,13,14,0,104301151,15347698,812480741,10000000000,42780000000000,(1135255227491/0x1836bc728000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBMI:Valid uANz /\ Priced uANz :=
  ub9 uANz (by decide +kernel) (ub8 uANz ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDYl:Covers 12 10 13 14 0 (3725/256) (3747/256):=
  cover_leaf uANz uBMI.1 uBMI.2
def uAN0:Plan:=⟨(3747/256),(3769/256),2,12,12,10,13,14,0,104120927,15437810,812480741,10000000000,42780000000000,(1134444399715/0x1836bc728000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBMJ:Valid uAN0 /\ Priced uAN0 :=
  ub9 uAN0 (by decide +kernel) (ub8 uAN0 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDYm:Covers 12 10 13 14 0 (3747/256) (3769/256):=
  cover_leaf uAN0 uBMJ.1 uBMJ.2
lemma uDYk:Covers 12 10 13 14 0 (3725/256) (3769/256):=(join uDYl uDYm)
def uAN1:Plan:=⟨(3769/256),(15159/1024),2,12,12,10,13,14,0,103950943,15522802,812480741,10000000000,42780000000000,(1133679641699/0x1836bc728000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBMK:Valid uAN1 /\ Priced uAN1 :=
  ub9 uAN1 (by decide +kernel) (ub8 uAN1 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDYo:Covers 12 10 13 14 0 (3769/256) (15159/1024):=
  cover_leaf uAN1 uBMK.1 uBMK.2
def uAN2:Plan:=⟨(15159/1024),(7621/512),2,12,12,10,13,14,0,103780959,15607794,809776976,10000000000,42780000000000,(5087904568669/0x6c997c740000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBML:Valid uAN2 /\ Priced uAN2 :=
  ub9 uAN2 (by decide +kernel) (ub8 uAN2 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDYp:Covers 12 10 13 14 0 (15159/1024) (7621/512):=
  cover_leaf uAN2 uBML.1 uBML.2
lemma uDYn:Covers 12 10 13 14 0 (3769/256) (7621/512):=(join uDYo uDYp)
def uAN3:Plan:=⟨(7621/512),(15321/1024),2,12,12,10,13,14,0,103619167,15688690,809776976,10000000000,42780000000000,(5084693806429/0x6c997c740000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBMM:Valid uAN3 /\ Priced uAN3 :=
  ub9 uAN3 (by decide +kernel) (ub8 uAN3 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDYr:Covers 12 10 13 14 0 (7621/512) (15321/1024):=
  cover_leaf uAN3 uBMM.1 uBMM.2
def uAN4:Plan:=⟨(15321/1024),(1925/128),2,12,12,10,13,14,0,103457377,15769585,809776976,10000000000,42780000000000,(5081483083879/0x6c997c740000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBMN:Valid uAN4 /\ Priced uAN4 :=
  ub9 uAN4 (by decide +kernel) (ub8 uAN4 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDYs:Covers 12 10 13 14 0 (15321/1024) (1925/128):=
  cover_leaf uAN4 uBMN.1 uBMN.2
lemma uDYq:Covers 12 10 13 14 0 (7621/512) (1925/128):=(join uDYr uDYs)
def uAN5:Plan:=⟨(1925/128),(15475/1024),2,12,12,10,13,14,0,103303777,15846385,809776976,10000000000,42780000000000,(5078434891879/0x6c997c740000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBMO:Valid uAN5 /\ Priced uAN5 :=
  ub9 uAN5 (by decide +kernel) (ub8 uAN5 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDYu:Covers 12 10 13 14 0 (1925/128) (15475/1024):=
  cover_leaf uAN5 uBMO.1 uBMO.2
def uAN6:Plan:=⟨(15475/1024),(7775/512),2,12,12,10,13,14,0,103150177,15923185,807091145,10000000000,42780000000000,(5075386699879/0x6c3d46844000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBMP:Valid uAN6 /\ Priced uAN6 :=
  ub9 uAN6 (by decide +kernel) (ub8 uAN6 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDYv:Covers 12 10 13 14 0 (15475/1024) (7775/512):=
  cover_leaf uAN6 uBMP.1 uBMP.2
lemma uDYt:Covers 12 10 13 14 0 (1925/128) (7775/512):=(join uDYu uDYv)
def uAN7:Plan:=⟨(7775/512),(15619/1024),2,12,12,10,13,14,0,103008865,15993841,807091145,10000000000,42780000000000,(5072582363239/0x6c3d46844000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBMQ:Valid uAN7 /\ Priced uAN7 :=
  ub9 uAN7 (by decide +kernel) (ub8 uAN7 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDYx:Covers 12 10 13 14 0 (7775/512) (15619/1024):=
  cover_leaf uAN7 uBMQ.1 uBMQ.2
def uAN8:Plan:=⟨(15619/1024),(1961/128),2,12,12,10,13,14,0,102867553,16064497,807091145,10000000000,42780000000000,(5069778026599/0x6c3d46844000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBMR:Valid uAN8 /\ Priced uAN8 :=
  ub9 uAN8 (by decide +kernel) (ub8 uAN8 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDYy:Covers 12 10 13 14 0 (15619/1024) (1961/128):=
  cover_leaf uAN8 uBMR.1 uBMR.2
lemma uDYw:Covers 12 10 13 14 0 (7775/512) (1961/128):=(join uDYx uDYy)
def uAN9:Plan:=⟨(1961/128),(1969/128),2,12,12,10,13,14,0,102736481,16130033,804423073,10000000000,42780000000000,(0x932ee51b5f1/0xd7c359548000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBMS:Valid uAN9 /\ Priced uAN9 :=
  ub9 uAN9 (by decide +kernel) (ub8 uAN9 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDY0:Covers 12 10 13 14 0 (1961/128) (1969/128):=
  cover_leaf uAN9 uBMS.1 uBMS.2
def uAOA:Plan:=⟨(1969/128),(1977/128),2,12,12,10,13,14,0,102605409,16195569,804423073,10000000000,42780000000000,(0x931bed0b5f1/0xd7c359548000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBMT:Valid uAOA /\ Priced uAOA :=
  ub9 uAOA (by decide +kernel) (ub8 uAOA ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDY1:Covers 12 10 13 14 0 (1969/128) (1977/128):=
  cover_leaf uAOA uBMT.1 uBMT.2
lemma uDYz:Covers 12 10 13 14 0 (1961/128) (1977/128):=(join uDY0 uDY1)
def uAOB:Plan:=⟨(1977/128),(3969/256),2,12,12,10,13,14,0,102482529,16257009,804423073,10000000000,42780000000000,(0x930a247c5f1/0xd7c359548000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBMU:Valid uAOB /\ Priced uAOB :=
  ub9 uAOB (by decide +kernel) (ub8 uAOB ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDY3:Covers 12 10 13 14 0 (1977/128) (3969/256):=
  cover_leaf uAOB uBMU.1 uBMU.2
def uAOC:Plan:=⟨(3969/256),(249/16),2,12,12,10,13,14,0,102359649,16318449,804423073,10000000000,42780000000000,(0x92f85bed5f1/0xd7c359548000000),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBMV:Valid uAOC /\ Priced uAOC :=
  ub9 uAOC (by decide +kernel) (ub8 uAOC ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
lemma uDY4:Covers 12 10 13 14 0 (3969/256) (249/16):=
  cover_leaf uAOC uBMV.1 uBMV.2
lemma uDY2:Covers 12 10 13 14 0 (1977/128) (249/16):=(join uDY3 uDY4)
def uANe:Plan:=⟨(249/16),(1999/128),1,10,12,10,13,14,0,80655680,16375793,930546890,10000000000,27962916672768,(58640581963/0x31eb1de9000000),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private lemma uBLx:Valid uANe /\ Priced uANe :=
  ub9 uANe (by decide +kernel) (ub8 uANe ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
lemma uDYG:Covers 12 10 13 14 0 (249/16) (1999/128):=
  cover_leaf uANe uBLx.1 uBLx.2
def uANf:Plan:=⟨(1999/128),(1003/64),1,10,12,10,13,14,0,80598336,16433137,927001947,10000000000,27962916672768,(97706020733/0x52e16408800000),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private lemma uBLy:Valid uANf /\ Priced uANf :=
  ub9 uANf (by decide +kernel) (ub8 uANf ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
lemma uDYH:Covers 12 10 13 14 0 (1999/128) (1003/64):=
  cover_leaf uANf uBLy.1 uBLy.2
lemma uDYF:Covers 12 10 13 14 0 (249/16) (1003/64):=(join uDYG uDYH)
def uANg:Plan:=⟨(1003/64),(8057/512),1,10,12,10,13,14,0,80530752,16500721,927001947,10000000000,27962916672768,(97672687741/0x52e16408800000),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private lemma uBLz:Valid uANg /\ Priced uANg :=
  ub9 uANg (by decide +kernel) (ub8 uANg ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
lemma uDYJ:Covers 12 10 13 14 0 (1003/64) (8057/512):=
  cover_leaf uANg uBLz.1 uBLz.2
def uANh:Plan:=⟨(8057/512),(4045/256),1,10,12,10,13,14,0,80463168,16568305,927001947,10000000000,27962916672768,(32546451583/7776255948619776),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private lemma uBL0:Valid uANh /\ Priced uANh :=
  ub9 uANh (by decide +kernel) (ub8 uANh ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
lemma uDYK:Covers 12 10 13 14 0 (8057/512) (4045/256):=
  cover_leaf uANh uBL0.1 uBL0.2
lemma uDYI:Covers 12 10 13 14 0 (1003/64) (4045/256):=(join uDYJ uDYK)
def uANi:Plan:=⟨(4045/256),(127/8),1,10,12,10,13,14,0,80385344,16646129,923483910,10000000000,27962916672768,(292802913911/0xf7b29b9b000000),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private lemma uBL1:Valid uANi /\ Priced uANi :=
  ub9 uANi (by decide +kernel) (ub8 uANi ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
lemma uDYM:Covers 12 10 13 14 0 (4045/256) (127/8):=
  cover_leaf uANi uBL1.1 uBL1.2
def uANj:Plan:=⟨(127/8),(4083/256),1,10,12,10,13,14,0,80307520,16723953,923483910,10000000000,27962916672768,(58537552715/0x318a1f1f000000),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private lemma uBL2:Valid uANj /\ Priced uANj :=
  ub9 uANj (by decide +kernel) (ub8 uANj ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
lemma uDYN:Covers 12 10 13 14 0 (127/8) (4083/256):=
  cover_leaf uANj uBL2.1 uBL2.2
lemma uDYL:Covers 12 10 13 14 0 (4045/256) (4083/256):=(join uDYM uDYN)
def uANk:Plan:=⟨(4083/256),(16419/1024),1,10,12,10,13,14,0,80218433,16813040,919992474,10000000000,27962916672768,(146277974065/0x7b616f5a800000),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private lemma uBL3:Valid uANk /\ Priced uANk :=
  ub9 uANk (by decide +kernel) (ub8 uANk ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
lemma uDYP:Covers 12 10 13 14 0 (4083/256) (16419/1024):=
  cover_leaf uANk uBL3.1 uBL3.2
def uANl:Plan:=⟨(16419/1024),(8253/512),1,10,12,10,13,14,0,80129345,16902128,919992474,10000000000,27962916672768,(146212065649/0x7b616f5a800000),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private lemma uBL4:Valid uANl /\ Priced uANl :=
  ub9 uANl (by decide +kernel) (ub8 uANl ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
lemma uDYQ:Covers 12 10 13 14 0 (16419/1024) (8253/512):=
  cover_leaf uANl uBL4.1 uBL4.2
lemma uDYO:Covers 12 10 13 14 0 (4083/256) (8253/512):=(join uDYP uDYQ)
def uANm:Plan:=⟨(8253/512),(16603/1024),1,10,12,10,13,14,0,80030017,17001456,916527340,10000000000,27962916672768,(146138581553/0x7aea7813000000),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private lemma uBL5:Valid uANm /\ Priced uANm :=
  ub9 uANm (by decide +kernel) (ub8 uANm ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
lemma uDYS:Covers 12 10 13 14 0 (8253/512) (16603/1024):=
  cover_leaf uANm uBL5.1 uBL5.2
def uANn:Plan:=⟨(16603/1024),(4175/256),1,10,12,10,13,14,0,79930689,17100784,916527340,10000000000,27962916672768,(16229455273/0xda8463b000000),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private lemma uBL6:Valid uANn /\ Priced uANn :=
  ub9 uANn (by decide +kernel) (ub8 uANn ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
lemma uDYT:Covers 12 10 13 14 0 (16603/1024) (4175/256):=
  cover_leaf uANn uBL6.1 uBL6.2
lemma uDYR:Covers 12 10 13 14 0 (8253/512) (4175/256):=(join uDYS uDYT)
def uANo:Plan:=⟨(4175/256),(8403/512),1,10,12,10,13,14,0,79822145,17209328,913088210,10000000000,27962916672768,(145984795249/0x7a746558800000),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private lemma uBL7:Valid uANo /\ Priced uANo :=
  ub9 uANo (by decide +kernel) (ub8 uANo ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
lemma uDYV:Covers 12 10 13 14 0 (4175/256) (8403/512):=
  cover_leaf uANo uBL7.1 uBL7.2
def uANp:Plan:=⟨(8403/512),(1057/64),1,10,12,10,13,14,0,79713601,17317872,909674793,10000000000,27962916672768,(145904493041/0x79ff349c400000),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private lemma uBL8:Valid uANp /\ Priced uANp :=
  ub9 uANp (by decide +kernel) (ub8 uANp ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
lemma uDYW:Covers 12 10 13 14 0 (8403/512) (1057/64):=
  cover_leaf uANp uBL8.1 uBL8.2
lemma uDYU:Covers 12 10 13 14 0 (4175/256) (1057/64):=(join uDYV uDYW)
def uANq:Plan:=⟨(1057/64),(17031/1024),1,10,12,10,13,14,0,79591745,17439728,909674793,10000000000,27962916672768,(4654313725495/0xf3fe69388000000),⟨0,0,0,0,0,382306134,0,27307581⟩⟩
private lemma uBL9:Valid uANq /\ Priced uANq :=
  ub9 uANq (by decide +kernel) (ub8 uANq ⟨0,0,382306134,0,0⟩ ⟨0,0,382306134,0,0⟩ (by decide +kernel))
lemma uDYY:Covers 12 10 13 14 0 (1057/64) (17031/1024):=
  cover_leaf uANq uBL9.1 uBL9.2
def uANr:Plan:=⟨(17031/1024),(8575/512),1,10,12,10,13,14,0,79469889,17561584,906286802,10000000000,27962916672768,(4651507991095/0xf315c6b10000000),⟨0,0,0,0,0,382306134,0,27307581⟩⟩
private lemma uBMA:Valid uANr /\ Priced uANr :=
  ub9 uANr (by decide +kernel) (ub8 uANr ⟨0,0,382306134,0,0⟩ ⟨0,0,382306134,0,0⟩ (by decide +kernel))
lemma uDYZ:Covers 12 10 13 14 0 (17031/1024) (8575/512):=
  cover_leaf uANr uBMA.1 uBMA.2
lemma uDYX:Covers 12 10 13 14 0 (1057/64) (8575/512):=(join uDYY uDYZ)
def uANs:Plan:=⟨(8575/512),(17293/1024),1,10,12,10,13,14,0,79323457,17708016,902923954,10000000000,27962916672768,(4648136394295/0xf22ede210000000),⟨0,0,0,0,0,382306134,0,27307581⟩⟩
private lemma uBMB:Valid uANs /\ Priced uANs :=
  ub9 uANs (by decide +kernel) (ub8 uANs ⟨0,0,382306134,0,0⟩ ⟨0,0,382306134,0,0⟩ (by decide +kernel))
lemma uDYb:Covers 12 10 13 14 0 (8575/512) (17293/1024):=
  cover_leaf uANs uBMB.1 uBMB.2
def uANt:Plan:=⟨(17293/1024),(4359/256),1,10,12,10,13,14,0,79177026,17854447,899585970,10000000000,27962916672768,(928952964389/0x3041eeed0000000),⟨0,0,0,0,0,382306134,0,27307581⟩⟩
private lemma uBMC:Valid uANt /\ Priced uANt :=
  ub9 uANt (by decide +kernel) (ub8 uANt ⟨0,0,382306134,0,0⟩ ⟨0,0,382306134,0,0⟩ (by decide +kernel))
lemma uDYc:Covers 12 10 13 14 0 (17293/1024) (4359/256):=
  cover_leaf uANt uBMC.1 uBMC.2
lemma uDYa:Covers 12 10 13 14 0 (8575/512) (4359/256):=(join uDYb uDYc)
def uANu:Plan:=⟨(4359/256),(82837421/4194300),0,6,12,10,13,14,0,70879679,20709356,880065100,10000000000,20317499998720,(271077227739/0x1a3a5d260000000),⟨0,0,0,0,0,1078559028,0,77039931⟩⟩
private lemma uBMD:Valid uANu /\ Priced uANu :=
  ub9 uANu (by decide +kernel) (ub8 uANu ⟨0,0,1078559028,0,0⟩ ⟨0,0,1078559028,0,0⟩ (by decide +kernel))
lemma uDYd:Covers 12 10 13 14 0 (4359/256) (82837421/4194300):=
  cover_leaf uANu uBMD.1 uBMD.2
lemma uBiw:Covers 12 10 13 14 0 (14680048/1048575) (82837421/4194300):=(join (join (join (join uDYC uDYe) (join uDYh uDYk)) (join (join uDYn uDYq) (join uDYt (join uDYw uDYz)))) (join (join (join uDY2 uDYF) (join uDYI (join uDYL uDYO))) (join (join uDYR uDYU) (join uDYX (join uDYa uDYd)))))
end ProximityPrize.SubmissionBinaryLower.uje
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
def uAOp:Plan:=⟨(13631473/1048575),(3520066019/268435200),2,10,10,10,12,13,1,95682751,13750258,899585970,10000000000,35260000007744,(2724443428931/0x506de38b0000000),⟨78125000,8680556,8680556,0,37522401,4278124599,0,0⟩⟩
private lemma uBM8:Valid uAOp /\ Priced uAOp :=
  ub9 uAOp (by decide +kernel) (ub8 uAOp ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
lemma uDZs:Covers 10 10 12 13 1 (13631473/1048575) (3520066019/268435200):=
  cover_leaf uAOp uBM8.1 uBM8.2
def uAOq:Plan:=⟨(3520066019/268435200),(1693/128),2,10,10,10,12,13,1,95445181,13869043,899585970,10000000000,35260000007744,(2721741070181/0x506de38b0000000),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private lemma uBM9:Valid uAOq /\ Priced uAOq :=
  ub9 uAOq (by decide +kernel) (ub8 uAOq ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
lemma uDZt:Covers 10 10 12 13 1 (3520066019/268435200) (1693/128):=
  cover_leaf uAOq uBM9.1 uBM9.2
lemma uDZr:Covers 10 10 12 13 1 (13631473/1048575) (1693/128):=(join uDZs uDZt)
def uAOr:Plan:=⟨(1693/128),(1707/128),2,10,10,10,12,13,1,95215805,13983731,896272575,10000000000,35260000007744,(370016837023/0xaed5ee14000000),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private lemma uBNA:Valid uAOr /\ Priced uAOr :=
  ub9 uAOr (by decide +kernel) (ub8 uAOr ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
lemma uDZv:Covers 10 10 12 13 1 (1693/128) (1707/128):=
  cover_leaf uAOr uBNA.1 uBNA.2
def uAOs:Plan:=⟨(1707/128),(1721/128),2,10,10,10,12,13,1,94986429,14098419,896272575,10000000000,35260000007744,(4066355774933/0x783313adc000000),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private lemma uBNB:Valid uAOs /\ Priced uAOs :=
  ub9 uAOs (by decide +kernel) (ub8 uAOs ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
lemma uDZw:Covers 10 10 12 13 1 (1707/128) (1721/128):=
  cover_leaf uAOs uBNB.1 uBNB.2
lemma uDZu:Covers 10 10 12 13 1 (1693/128) (1721/128):=(join uDZv uDZw)
def uAOta:Plan:=⟨(1721/128),(867/64),2,10,10,10,12,13,1,94773437,14204915,892983498,10000000000,35240526489152,(4062799873493/0x77c227c68000000),⟨0,0,0,0,25997453,25997453,5939327,456871⟩⟩
private lemma uAOta_ok68:Valid uAOta /\ Priced uAOta :=
  ub9 uAOta (by decide +kernel) (ub8 uAOta ⟨0,0,25997449,5939327,25997453⟩ ⟨0,0,25997449,5939327,25997453⟩ (by decide +kernel))
lemma uAOta_cover:Covers 10 10 12 13 1 (1721/128) (867/64):=
  cover_leaf uAOta uAOta_ok68.1 uAOta_ok68.2
def uAOtb:Plan:=⟨(867/64),(683/50),2,10,10,10,12,13,1,94536197,14323535,892983498,10000000000,35240526489152,(4058839151693/0x77c227c68000000),⟨0,0,0,0,25997453,25997453,5939327,456871⟩⟩
private lemma uAOtb_ok68:Valid uAOtb /\ Priced uAOtb :=
  ub9 uAOtb (by decide +kernel) (ub8 uAOtb ⟨0,0,25997449,5939327,25997453⟩ ⟨0,0,25997449,5939327,25997453⟩ (by decide +kernel))
lemma uAOtb_cover:Covers 10 10 12 13 1 (867/64) (683/50):=
  cover_leaf uAOtb uAOtb_ok68.1 uAOtb_ok68.2
lemma uDZx:Covers 10 10 12 13 1 (1721/128) (683/50):=join uAOta_cover uAOtb_cover
def uAOu:Plan:=⟨(683/50),(1771/128),2,11,10,10,12,13,1,100073869,14508019,855318080,10000000000,38940000000576,(1145339187637/0x1cad41040000000),⟨859375000,95486111,95486111,0,0,0,0,0⟩⟩
private lemma uBND:Valid uAOu /\ Priced uAOu :=
  ub9 uAOu (by decide +kernel) (ub8 uAOu ⟨0,0,0,0,0⟩ ⟨95486111,0,0,0,0⟩ (by decide +kernel))
lemma uDZy:Covers 10 10 12 13 1 (683/50) (1771/128):=
  cover_leaf uAOu uBND.1 uBND.2
def uAOv:Plan:=⟨(1771/128),(3573/256),1,10,10,10,12,13,1,82396478,14634995,967546798,10000000000,26723043496960,(594811688195/0x20708551e000000),⟨0,0,0,0,0,0,505359300,38873792⟩⟩
private lemma uBNE:Valid uAOv /\ Priced uAOv :=
  ub9 uAOv (by decide +kernel) (ub8 uAOv ⟨0,0,0,505359296,0⟩ ⟨0,0,0,505359296,0⟩ (by decide +kernel))
lemma uDZ0:Covers 10 10 12 13 1 (1771/128) (3573/256):=
  cover_leaf uAOv uBNE.1 uBNE.2
def uAOw:Plan:=⟨(3573/256),(901/64),1,10,10,10,12,13,1,82269503,14761970,963714927,10000000000,26723043496960,(37150970375/9094755089645568),⟨0,0,0,0,0,0,505359300,38873792⟩⟩
private lemma uBNF:Valid uAOw /\ Priced uAOw :=
  ub9 uAOw (by decide +kernel) (ub8 uAOw ⟨0,0,0,505359296,0⟩ ⟨0,0,0,505359296,0⟩ (by decide +kernel))
lemma uDZ1:Covers 10 10 12 13 1 (3573/256) (901/64):=
  cover_leaf uAOw uBNF.1 uBNF.2
lemma uDZz:Covers 10 10 12 13 1 (1771/128) (901/64):=(join uDZ0 uDZ1)
def uAOx:Plan:=⟨(901/64),(45088721/2796200),0,6,10,10,12,13,1,70879679,16908271,983183931,10000000000,18504347820544,(30119691971/0x34174918000000),⟨0,0,0,0,0,0,1108846618,85295894⟩⟩
private lemma uBNG:Valid uAOx /\ Priced uAOx :=
  ub9 uAOx (by decide +kernel) (ub8 uAOx ⟨0,0,0,1108846618,0⟩ ⟨0,0,0,1108846618,0⟩ (by decide +kernel))
lemma uDZ2:Covers 10 10 12 13 1 (901/64) (45088721/2796200):=
  cover_leaf uAOx uBNG.1 uBNG.2
lemma uBi0:Covers 10 10 12 13 1 (13631473/1048575) (45088721/2796200):=(join (join uDZr (join uDZu uDZx)) (join uDZy (join uDZz uDZ2)))
def uAOy:Plan:=⟨(14680048/1048575),(29569811/2097150),2,10,12,10,12,14,1,93613455,14784906,886477237,10000000000,35260000002560,(1345111055221/0x27a0ed47c000000),⟨0,0,0,0,38773148,0,38773148,0⟩⟩
private lemma uBNH:Valid uAOy /\ Priced uAOy :=
  ub9 uAOy (by decide +kernel) (ub8 uAOy ⟨0,0,0,38773148,38773148⟩ ⟨0,0,0,38773148,38773148⟩ (by decide +kernel))
lemma uBi1:Covers 12 10 12 14 1 (14680048/1048575) (29569811/2097150):=
  cover_leaf uAOy uBNH.1 uBNH.2
def uAOz:Plan:=⟨(11534323/1048575),(23278361/2097150),2,7,8,8,10,11,1,82184985,11639181,1064936708,10000000000,25470000001728,(43695691541/0x23b46cd2400000),⟨0,0,0,0,726102941,3673611687,0,0⟩⟩
private lemma uBNI:Valid uAOz /\ Priced uAOz :=
  ub9 uAOz (by decide +kernel) (ub8 uAOz ⟨0,0,726102941,0,726102941⟩ ⟨0,0,726102941,0,726102941⟩ (by decide +kernel))
lemma uBi2:Covers 8 8 10 11 1 (11534323/1048575) (23278361/2097150):=
  cover_leaf uAOz uBNI.1 uBNI.2
end ProximityPrize.SubmissionBinaryLower.uje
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
def uAODa:Plan:=⟨(71/10),(4597/640),2,8,4,4,6,7,0,96306551,7531718,1083911096,10000000000,27408181817856,(6820316007457/0x122ba44bc0000000),⟨0,0,0,0,0,0,436395202,62342172⟩⟩
private lemma uAODa_ok68:Valid uAODa /\ Priced uAODa :=
  ub9 uAODa (by decide +kernel) (ub8 uAODa ⟨0,0,0,436395202,0⟩ ⟨0,0,0,436395202,0⟩ (by decide +kernel))
lemma uAODa_cover:Covers 4 4 6 7 0 (71/10) (4597/640):=
  cover_leaf uAODa uAODa_ok68.1 uAODa_ok68.2
def uAODb:Plan:=⟨(4597/640),(465/64),2,8,4,4,6,7,0,96132881,7618553,1083911096,10000000000,27408181817856,(6814389518707/0x122ba44bc0000000),⟨0,0,0,0,0,0,436395202,62342172⟩⟩
private lemma uAODb_ok68:Valid uAODb /\ Priced uAODb :=
  ub9 uAODb (by decide +kernel) (ub8 uAODb ⟨0,0,0,436395202,0⟩ ⟨0,0,0,436395202,0⟩ (by decide +kernel))
lemma uAODb_cover:Covers 4 4 6 7 0 (4597/640) (465/64):=
  cover_leaf uAODb uAODb_ok68.1 uAODb_ok68.2
lemma uDY5:Covers 4 4 6 7 0 (71/10) (465/64):=join uAODa_cover uAODb_cover
def uAOEaaaaaaa:Plan:=⟨(465/64),(1508039/204800),2,10,4,4,6,7,0,107740961,7721153,983183931,10000000000,33670000000000,(2213368883557/0x41ed78826000000),⟨0,0,0,0,0,0,546875000,78125000⟩⟩
private lemma uAOEaaaaaaa_ok68:Valid uAOEaaaaaaa /\ Priced uAOEaaaaaaa :=
  ub9 uAOEaaaaaaa (by decide +kernel) (ub8 uAOEaaaaaaa ⟨0,0,0,546875000,0⟩ ⟨0,0,0,546875000,0⟩ (by decide +kernel))
lemma uAOEaaaaaaa_cover:Covers 4 4 6 7 0 (465/64) (1508039/204800):=
  cover_leaf uAOEaaaaaaa uAOEaaaaaaa_ok68.1 uAOEaaaaaaa_ok68.2
def uAOEaaaaaab:Plan:=⟨(1508039/204800),(764039/102400),0,6,4,4,6,7,0,70879679,7823752,1370918749,10000000000,0xd0a946b8780,(271077227739/0x28db47ae8000000),⟨0,0,0,0,0,0,1463857323,209122475⟩⟩
private lemma uAOEaaaaaab_ok68:Valid uAOEaaaaaab /\ Priced uAOEaaaaaab :=
  ub9 uAOEaaaaaab (by decide +kernel) (ub8 uAOEaaaaaab ⟨0,0,0,1463857323,0⟩ ⟨0,0,0,1463857323,0⟩ (by decide +kernel))
lemma uAOEaaaaaab_cover:Covers 4 4 6 7 0 (1508039/204800) (764039/102400):=
  cover_leaf uAOEaaaaaab uAOEaaaaaab_ok68.1 uAOEaaaaaab_ok68.2
lemma uAOEaaaaaa_cover:Covers 4 4 6 7 0 (465/64) (764039/102400):=join uAOEaaaaaaa_cover uAOEaaaaaab_cover
def uAOEaaaaab:Plan:=⟨(764039/102400),(392039/51200),0,6,4,4,6,7,0,70879679,8028952,1355643880,10000000000,0xd0a946b8780,(271077227739/0x2866bdf40000000),⟨0,0,0,0,0,0,1463857323,209122475⟩⟩
private lemma uAOEaaaaab_ok68:Valid uAOEaaaaab /\ Priced uAOEaaaaab :=
  ub9 uAOEaaaaab (by decide +kernel) (ub8 uAOEaaaaab ⟨0,0,0,1463857323,0⟩ ⟨0,0,0,1463857323,0⟩ (by decide +kernel))
lemma uAOEaaaaab_cover:Covers 4 4 6 7 0 (764039/102400) (392039/51200):=
  cover_leaf uAOEaaaaab uAOEaaaaab_ok68.1 uAOEaaaaab_ok68.2
lemma uAOEaaaaa_cover:Covers 4 4 6 7 0 (465/64) (392039/51200):=join uAOEaaaaaa_cover uAOEaaaaab_cover
def uAOEaaaab:Plan:=⟨(392039/51200),(206039/25600),0,6,4,4,6,7,0,70879679,8439350,1333359310,10000000000,0xd0a946b8780,(271077227739/0x27bcb9670000000),⟨0,0,0,0,0,0,1463857323,209122475⟩⟩
private lemma uAOEaaaab_ok68:Valid uAOEaaaab /\ Priced uAOEaaaab :=
  ub9 uAOEaaaab (by decide +kernel) (ub8 uAOEaaaab ⟨0,0,0,1463857323,0⟩ ⟨0,0,0,1463857323,0⟩ (by decide +kernel))
lemma uAOEaaaab_cover:Covers 4 4 6 7 0 (392039/51200) (206039/25600):=
  cover_leaf uAOEaaaab uAOEaaaab_ok68.1 uAOEaaaab_ok68.2
lemma uAOEaaaa_cover:Covers 4 4 6 7 0 (465/64) (206039/25600):=join uAOEaaaaa_cover uAOEaaaab_cover
def uAOEaaab:Plan:=⟨(206039/25600),(113039/12800),0,6,4,4,6,7,0,70879679,9260147,1290918140,10000000000,0xd0a946b8780,(271077227739/0x2678ec7e0000000),⟨0,0,0,0,0,0,1463857323,209122475⟩⟩
private lemma uAOEaaab_ok68:Valid uAOEaaab /\ Priced uAOEaaab :=
  ub9 uAOEaaab (by decide +kernel) (ub8 uAOEaaab ⟨0,0,0,1463857323,0⟩ ⟨0,0,0,1463857323,0⟩ (by decide +kernel))
lemma uAOEaaab_cover:Covers 4 4 6 7 0 (206039/25600) (113039/12800):=
  cover_leaf uAOEaaab uAOEaaab_ok68.1 uAOEaaab_ok68.2
lemma uAOEaaa_cover:Covers 4 4 6 7 0 (465/64) (113039/12800):=join uAOEaaaa_cover uAOEaaab_cover
def uAOEaab:Plan:=⟨(113039/12800),(66539/6400),0,6,4,4,6,7,0,70879679,10901740,1207633048,10000000000,0xd2b99716600,(271077227739/0x23fd824c0000000),⟨0,0,0,0,0,0,1392045455,198863636⟩⟩
private lemma uAOEaab_ok68:Valid uAOEaab /\ Priced uAOEaab :=
  ub9 uAOEaab (by decide +kernel) (ub8 uAOEaab ⟨0,0,0,1392045452,0⟩ ⟨0,0,0,1392045452,0⟩ (by decide +kernel))
lemma uAOEaab_cover:Covers 4 4 6 7 0 (113039/12800) (66539/6400):=
  cover_leaf uAOEaab uAOEaab_ok68.1 uAOEaab_ok68.2
lemma uAOEaa_cover:Covers 4 4 6 7 0 (465/64) (66539/6400):=join uAOEaaa_cover uAOEaab_cover
def uAOEab:Plan:=⟨(66539/6400),(43289/3200),0,6,4,4,6,7,0,70879679,14184926,1074340130,10000000000,0xd2b99716600,(271077227739/0x200490910000000),⟨0,0,0,0,0,0,1392045455,198863636⟩⟩
private lemma uAOEab_ok68:Valid uAOEab /\ Priced uAOEab :=
  ub9 uAOEab (by decide +kernel) (ub8 uAOEab ⟨0,0,0,1392045452,0⟩ ⟨0,0,0,1392045452,0⟩ (by decide +kernel))
lemma uAOEab_cover:Covers 4 4 6 7 0 (66539/6400) (43289/3200):=
  cover_leaf uAOEab uAOEab_ok68.1 uAOEab_ok68.2
lemma uAOEa_cover:Covers 4 4 6 7 0 (465/64) (43289/3200):=join uAOEaa_cover uAOEab_cover
def uAOEb:Plan:=⟨(43289/3200),(1979/100),0,6,4,4,6,7,0,70879679,20751300,880065100,10000000000,0xd6ae3118b00,(271077227739/0x1a3a5d260000000),⟨0,0,0,0,0,0,1320233586,188604798⟩⟩
private lemma uAOEb_ok68:Valid uAOEb /\ Priced uAOEb :=
  ub9 uAOEb (by decide +kernel) (ub8 uAOEb ⟨0,0,0,1320233586,0⟩ ⟨0,0,0,1320233586,0⟩ (by decide +kernel))
lemma uAOEb_cover:Covers 4 4 6 7 0 (43289/3200) (1979/100):=
  cover_leaf uAOEb uAOEb_ok68.1 uAOEb_ok68.2
lemma uDY6:Covers 4 4 6 7 0 (465/64) (1979/100):=join uAOEa_cover uAOEb_cover
lemma uBix:Covers 4 4 6 7 0 (71/10) (1979/100):=(join uDY5 uDY6)
end ProximityPrize.SubmissionBinaryLower.uje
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
def uANS:Plan:=⟨(577/50),(298187/25600),2,10,8,6,10,11,0,98755811,12213728,919992474,10000000000,35245588234560,(1041873889429/0x1ed85bd6a000000),⟨22467320,0,5616830,0,26304714,31921544,0,510621⟩⟩
private lemma uBLl:Valid uANS /\ Priced uANS :=
  ub9 uANS (by decide +kernel) (ub8 uANS ⟨0,0,31921544,0,26304713⟩ ⟨5616830,0,26304715,0,26304714⟩ (by decide +kernel))
lemma uDXz:Covers 8 6 10 11 0 (577/50) (298187/25600):=
  cover_leaf uANS uBLl.1 uBLl.2
def uANT:Plan:=⟨(298187/25600),(6019/512),2,10,8,6,10,11,0,98529465,12326901,919992474,10000000000,35242352940480,(2077099097197/0x3db0b7ad4000000),⟨0,0,0,0,26304714,26304714,5616830,510621⟩⟩
private lemma uBLm:Valid uANT /\ Priced uANT :=
  ub9 uANT (by decide +kernel) (ub8 uANT ⟨0,0,26304714,5616830,26304713⟩ ⟨0,0,26304714,5616830,26304713⟩ (by decide +kernel))
lemma uDX0:Covers 8 6 10 11 0 (298187/25600) (6019/512):=
  cover_leaf uANT uBLm.1 uBLm.2
lemma uDXy:Covers 8 6 10 11 0 (577/50) (6019/512):=(join uDXz uDX0)
def uANU:Plan:=⟨(6019/512),(26633801/2236960),2,10,8,6,10,11,0,98214077,12484595,916527340,10000000000,35242352940480,(4148573959037/0x7aea78130000000),⟨0,0,0,0,26304714,26304714,5616830,510621⟩⟩
private lemma uBLn:Valid uANU /\ Priced uANU :=
  ub9 uANU (by decide +kernel) (ub8 uANU ⟨0,0,26304714,5616830,26304713⟩ ⟨0,0,26304714,5616830,26304713⟩ (by decide +kernel))
lemma uDX1:Covers 8 6 10 11 0 (6019/512) (26633801/2236960):=
  cover_leaf uANU uBLn.1 uBLn.2
lemma uBiu:Covers 8 6 10 11 0 (577/50) (26633801/2236960):=(join uDXy uDX1)
end ProximityPrize.SubmissionBinaryLower.uje
