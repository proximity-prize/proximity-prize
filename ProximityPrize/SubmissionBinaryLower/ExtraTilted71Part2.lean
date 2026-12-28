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
def uAL0:Plan:=⟨(13631473/1048575),(14081312651/1073740800),2,10,10,6,12,13,0,95706943,13751282,900258424,1000000000,3526000000000,(2724718612931/362491920846422016),⟨7812500,868056,868056,0,3752241,426280805,0,0⟩⟩
private theorem uBKJ : Valid uAL0 /\ Priced uAL0 :=
  ub9 uAL0 (by decide +kernel) (ub8 uAL0 ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem uDVq:Covers 10 6 12 13 0 (13631473/1048575) (14081312651/1073740800):=
  cover_leaf uAL0 uBKJ.1 uBKJ.2
def uAL1:Plan:=⟨(14081312651/1073740800),(6773/512),2,10,10,6,12,13,0,95467325,13871091,900258424,1000000000,3526000000000,(2721992958181/362491920846422016),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem uBKK : Valid uAL1 /\ Priced uAL1 :=
  ub9 uAL1 (by decide +kernel) (ub8 uAL1 ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem uDVr:Covers 10 6 12 13 0 (14081312651/1073740800) (6773/512):=
  cover_leaf uAL1 uBKK.1 uBKK.2
theorem uDVp:Covers 10 6 12 13 0 (13631473/1048575) (6773/512):= (join uDVq uDVr)
def uAMM:Plan:=⟨(6773/512),(6829/512),2,10,10,6,12,13,0,95237949,13985779,896942552,1000000000,3526000000000,(4070554901333/541735161641828352),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem uBKf : Valid uAMM /\ Priced uAMM :=
  ub9 uAMM (by decide +kernel) (ub8 uAMM ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem uDWN:Covers 10 6 12 13 0 (6773/512) (6829/512):=
  cover_leaf uAMM uBKf.1 uBKf.2
def uAMN:Plan:=⟨(6829/512),(6885/512),2,10,10,6,12,13,0,95008573,14100467,896942552,1000000000,3526000000000,(4066725469013/541735161641828352),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem uBKg : Valid uAMN /\ Priced uAMN :=
  ub9 uAMN (by decide +kernel) (ub8 uAMN ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem uDWO:Covers 10 6 12 13 0 (6829/512) (6885/512):=
  cover_leaf uAMN uBKg.1 uBKg.2
theorem uDWM:Covers 10 6 12 13 0 (6773/512) (6885/512):= (join uDWN uDWO)
def uAMX:Plan:=⟨(6885/512),(3469/256),2,10,10,6,12,13,0,94791485,14209011,893651017,1000000000,3526000000000,(4063101184853/539747141069832192),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem uBKq : Valid uAMX /\ Priced uAMX :=
  ub9 uAMX (by decide +kernel) (ub8 uAMX ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem uDWd:Covers 10 6 12 13 0 (6885/512) (3469/256):=
  cover_leaf uAMX uBKq.1 uBKq.2
def uAMY:Plan:=⟨(3469/256),(6991/512),2,10,10,6,12,13,0,94574397,14317555,893651017,1000000000,3526000000000,(4059476900693/539747141069832192),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem uBKr : Valid uAMY /\ Priced uAMY :=
  ub9 uAMY (by decide +kernel) (ub8 uAMY ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem uDWe:Covers 10 6 12 13 0 (3469/256) (6991/512):=
  cover_leaf uAMY uBKr.1 uBKr.2
theorem uDWc:Covers 10 6 12 13 0 (6885/512) (6991/512):= (join uDWd uDWe)
def uAMZ:Plan:=⟨(6991/512),(14081/1024),2,10,10,6,12,13,0,94371645,14418931,890383552,1000000000,3526000000000,(899488594649/119505257398009856),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem uBKs : Valid uAMZ /\ Priced uAMZ :=
  ub9 uAMZ (by decide +kernel) (ub8 uAMZ ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem uDWg:Covers 10 6 12 13 0 (6991/512) (14081/1024):=
  cover_leaf uAMZ uBKs.1 uBKs.2
def uAMa:Plan:=⟨(14081/1024),(3545/256),2,10,10,6,12,13,0,94168893,14520307,890383552,1000000000,3526000000000,(898753765081/119505257398009856),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem uBKt : Valid uAMa /\ Priced uAMa :=
  ub9 uAMa (by decide +kernel) (ub8 uAMa ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem uDWh:Covers 10 6 12 13 0 (14081/1024) (3545/256):=
  cover_leaf uAMa uBKt.1 uBKt.2
theorem uDWf:Covers 10 6 12 13 0 (6991/512) (3545/256):= (join uDWg uDWh)
def uAMb:Plan:=⟨(3545/256),(7139/512),2,12,10,6,12,13,0,105784029,14620659,821314952,1000000000,4278000000000,(643688264573/62007202591801344),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKu : Valid uAMb /\ Priced uAMb :=
  ub9 uAMb (by decide +kernel) (ub8 uAMb ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWj:Covers 10 6 12 13 0 (3545/256) (7139/512):=
  cover_leaf uAMb uBKu.1 uBKu.2
def uAMc:Plan:=⟨(7139/512),(1797/128),2,12,10,6,12,13,0,105583327,14721010,821314952,1000000000,4278000000000,(857559433789/82676270122401792),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKv : Valid uAMc /\ Priced uAMc :=
  ub9 uAMc (by decide +kernel) (ub8 uAMc ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWk:Covers 10 6 12 13 0 (7139/512) (1797/128):=
  cover_leaf uAMc uBKv.1 uBKv.2
theorem uDWi:Covers 10 6 12 13 0 (3545/256) (1797/128):= (join uDWj uDWk)
def uAMd:Plan:=⟨(1797/128),(1809/128),2,12,10,6,12,13,0,105386719,14819314,818554227,1000000000,4278000000000,(285627318463/27466122148184064),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKw : Valid uAMd /\ Priced uAMd :=
  ub9 uAMd (by decide +kernel) (ub8 uAMd ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWm:Covers 10 6 12 13 0 (1797/128) (1809/128):=
  cover_leaf uAMd uBKw.1 uBKw.2
def uAMe:Plan:=⟨(1809/128),(1821/128),2,12,10,6,12,13,0,105190111,14917618,818554227,1000000000,4278000000000,(856204476989/82398366444552192),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKx : Valid uAMe /\ Priced uAMe :=
  ub9 uAMe (by decide +kernel) (ub8 uAMe ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWn:Covers 10 6 12 13 0 (1809/128) (1821/128):=
  cover_leaf uAMe uBKx.1 uBKx.2
theorem uDWl:Covers 10 6 12 13 0 (1797/128) (1821/128):= (join uDWm uDWn)
def uAMf:Plan:=⟨(1821/128),(14661/1024),2,12,10,6,12,13,0,104999647,15012850,818554227,1000000000,4278000000000,(285182723263/27466122148184064),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKy : Valid uAMf /\ Priced uAMf :=
  ub9 uAMf (by decide +kernel) (ub8 uAMf ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWp:Covers 10 6 12 13 0 (1821/128) (14661/1024):=
  cover_leaf uAMf uBKy.1 uBKy.2
def uAMg:Plan:=⟨(14661/1024),(7377/512),2,12,10,6,12,13,0,104809183,15108082,815811999,1000000000,4278000000000,(1137540863459/109496432980918272),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKz : Valid uAMg /\ Priced uAMg :=
  ub9 uAMg (by decide +kernel) (ub8 uAMg ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWq:Covers 10 6 12 13 0 (14661/1024) (7377/512):=
  cover_leaf uAMg uBKz.1 uBKz.2
theorem uDWo:Covers 10 6 12 13 0 (1821/128) (7377/512):= (join uDWp uDWq)
def uAMh:Plan:=⟨(7377/512),(14845/1024),2,12,10,6,12,13,0,104622815,15201266,815811999,1000000000,4278000000000,(1136702393827/109496432980918272),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBK0 : Valid uAMh /\ Priced uAMh :=
  ub9 uAMh (by decide +kernel) (ub8 uAMh ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWs:Covers 10 6 12 13 0 (7377/512) (14845/1024):=
  cover_leaf uAMh uBK0.1 uBK0.2
def uAMi:Plan:=⟨(14845/1024),(1867/128),2,12,10,6,12,13,0,104436447,15294450,815811999,1000000000,4278000000000,(378621308065/36498810993639424),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBK1 : Valid uAMi /\ Priced uAMi :=
  ub9 uAMi (by decide +kernel) (ub8 uAMi ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWt:Covers 10 6 12 13 0 (14845/1024) (1867/128):=
  cover_leaf uAMi uBK1.1 uBK1.2
theorem uDWr:Covers 10 6 12 13 0 (7377/512) (1867/128):= (join uDWs uDWt)
def uAMj:Plan:=⟨(1867/128),(15023/1024),2,12,10,6,12,13,0,104258271,15383538,813088083,1000000000,4278000000000,(378354103457/36376945054711808),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBK2 : Valid uAMj /\ Priced uAMj :=
  ub9 uAMj (by decide +kernel) (ub8 uAMj ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWv:Covers 10 6 12 13 0 (1867/128) (15023/1024):=
  cover_leaf uAMj uBK2.1 uBK2.2
def uAMk:Plan:=⟨(15023/1024),(7555/512),2,12,10,6,12,13,0,104080095,15472626,813088083,1000000000,4278000000000,(378086898849/36376945054711808),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBK3 : Valid uAMk /\ Priced uAMk :=
  ub9 uAMk (by decide +kernel) (ub8 uAMk ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWw:Covers 10 6 12 13 0 (15023/1024) (7555/512):=
  cover_leaf uAMk uBK3.1 uBK3.2
theorem uDWu:Covers 10 6 12 13 0 (1867/128) (7555/512):= (join uDWv uDWw)
def uAMl:Plan:=⟨(7555/512),(1899/128),2,12,10,6,12,13,0,103912159,15556594,813088083,1000000000,4278000000000,(1133505152483/109130835164135424),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBK4 : Valid uAMl /\ Priced uAMl :=
  ub9 uAMl (by decide +kernel) (ub8 uAMl ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWy:Covers 10 6 12 13 0 (7555/512) (1899/128):=
  cover_leaf uAMl uBK4.1 uBK4.2
def uAMm:Plan:=⟨(1899/128),(7637/512),2,12,10,6,12,13,0,103744223,15640562,810382296,1000000000,4278000000000,(5087175542749/489454517612445696),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBK5 : Valid uAMm /\ Priced uAMm :=
  ub9 uAMm (by decide +kernel) (ub8 uAMm ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWz:Covers 10 6 12 13 0 (1899/128) (7637/512):=
  cover_leaf uAMm uBK5.1 uBK5.2
theorem uDWx:Covers 10 6 12 13 0 (7555/512) (7637/512):= (join uDWy uDWz)
def uAL2:Plan:=⟨(7637/512),(15353/1024),2,12,10,6,12,13,0,103582431,15721458,810382296,1000000000,4278000000000,(5083964780509/489454517612445696),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKL : Valid uAL2 /\ Priced uAL2 :=
  ub9 uAL2 (by decide +kernel) (ub8 uAL2 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDVt:Covers 10 6 12 13 0 (7637/512) (15353/1024):=
  cover_leaf uAL2 uBKL.1 uBKL.2
def uAL3:Plan:=⟨(15353/1024),(1929/128),2,12,10,6,12,13,0,103420641,15802353,810382296,1000000000,4278000000000,(5080754057959/489454517612445696),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKM : Valid uAL3 /\ Priced uAL3 :=
  ub9 uAL3 (by decide +kernel) (ub8 uAL3 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDVu:Covers 10 6 12 13 0 (15353/1024) (1929/128):=
  cover_leaf uAL3 uBKM.1 uBKM.2
theorem uDVs:Covers 10 6 12 13 0 (7637/512) (1929/128):= (join uDVt uDVu)
def uAL4:Plan:=⟨(1929/128),(7753/512),2,12,10,6,12,13,0,103269089,15878129,807694459,1000000000,4278000000000,(5077746508519/487831118423261184),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKN : Valid uAL4 /\ Priced uAL4 :=
  ub9 uAL4 (by decide +kernel) (ub8 uAL4 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDVw:Covers 10 6 12 13 0 (1929/128) (7753/512):=
  cover_leaf uAL4 uBKN.1 uBKN.2
def uAL5:Plan:=⟨(7753/512),(3895/256),2,12,10,6,12,13,0,103117537,15953905,807694459,1000000000,4278000000000,(5074738959079/487831118423261184),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKO : Valid uAL5 /\ Priced uAL5 :=
  ub9 uAL5 (by decide +kernel) (ub8 uAL5 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDVx:Covers 10 6 12 13 0 (7753/512) (3895/256):=
  cover_leaf uAL5 uBKO.1 uBKO.2
theorem uDVv:Covers 10 6 12 13 0 (1929/128) (3895/256):= (join uDVw uDVx)
def uAL6:Plan:=⟨(3895/256),(489/32),2,12,10,6,12,13,0,102978273,16023537,807694459,1000000000,4278000000000,(5071975264999/487831118423261184),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKP : Valid uAL6 /\ Priced uAL6 :=
  ub9 uAL6 (by decide +kernel) (ub8 uAL6 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDVz:Covers 10 6 12 13 0 (3895/256) (489/32):=
  cover_leaf uAL6 uBKP.1 uBKP.2
def uAL7:Plan:=⟨(489/32),(3929/256),2,12,10,6,12,13,0,102839009,16093169,807694459,1000000000,4278000000000,(5069211570919/487831118423261184),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKQ : Valid uAL7 /\ Priced uAL7 :=
  ub9 uAL7 (by decide +kernel) (ub8 uAL7 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDV0:Covers 10 6 12 13 0 (489/32) (3929/256):=
  cover_leaf uAL7 uBKQ.1 uBKQ.2
theorem uDVy:Covers 10 6 12 13 0 (3895/256) (3929/256):= (join uDVz uDV0)
def uAL8:Plan:=⟨(3929/256),(15779/1024),2,12,10,6,12,13,0,102709985,16157681,805024392,1000000000,4278000000000,(594901295137/57202170818199552),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKR : Valid uAL8 /\ Priced uAL8 :=
  ub9 uAL8 (by decide +kernel) (ub8 uAL8 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDV2:Covers 10 6 12 13 0 (3929/256) (15779/1024):=
  cover_leaf uAL8 uBKR.1 uBKR.2
def uAL9:Plan:=⟨(15779/1024),(7921/512),2,12,10,6,12,13,0,102580961,16222193,805024392,1000000000,4278000000000,(10108309628465/972436903909392384),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKS : Valid uAL9 /\ Priced uAL9 :=
  ub9 uAL9 (by decide +kernel) (ub8 uAL9 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDV3:Covers 10 6 12 13 0 (15779/1024) (7921/512):=
  cover_leaf uAL9 uBKS.1 uBKS.2
theorem uDV1:Covers 10 6 12 13 0 (3929/256) (7921/512):= (join uDV2 uDV3)
def uAMA:Plan:=⟨(7921/512),(15901/1024),2,12,10,6,12,13,0,102460129,16282609,805024392,1000000000,4278000000000,(10103615486513/972436903909392384),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKT : Valid uAMA /\ Priced uAMA :=
  ub9 uAMA (by decide +kernel) (ub8 uAMA ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDV5:Covers 10 6 12 13 0 (7921/512) (15901/1024):=
  cover_leaf uAMA uBKT.1 uBKT.2
def uAMB:Plan:=⟨(15901/1024),(1995/128),2,12,10,6,12,13,0,102339297,16343025,805024392,1000000000,4278000000000,(10098921344561/972436903909392384),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKU : Valid uAMB /\ Priced uAMB :=
  ub9 uAMB (by decide +kernel) (ub8 uAMB ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDV6:Covers 10 6 12 13 0 (15901/1024) (1995/128):=
  cover_leaf uAMB uBKU.1 uBKU.2
theorem uDV4:Covers 10 6 12 13 0 (7921/512) (1995/128):= (join uDV5 uDV6)
def uAMC:Plan:=⟨(1995/128),(8007/512),2,12,10,6,12,13,0,102228705,16398321,802371920,1000000000,4278000000000,(10094625011249/969232825020579840),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKV : Valid uAMC /\ Priced uAMC :=
  ub9 uAMC (by decide +kernel) (ub8 uAMC ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDV8:Covers 10 6 12 13 0 (1995/128) (8007/512):=
  cover_leaf uAMC uBKV.1 uBKV.2
def uAMD:Plan:=⟨(8007/512),(4017/256),2,12,10,6,12,13,0,102118113,16453617,802371920,1000000000,4278000000000,(10090328677937/969232825020579840),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKW : Valid uAMD /\ Priced uAMD :=
  ub9 uAMD (by decide +kernel) (ub8 uAMD ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDV9:Covers 10 6 12 13 0 (8007/512) (4017/256):=
  cover_leaf uAMD uBKW.1 uBKW.2
theorem uDV7:Covers 10 6 12 13 0 (1995/128) (4017/256):= (join uDV8 uDV9)
def uAME:Plan:=⟨(4017/256),(16129/1024),1,10,10,6,12,13,0,80536192,16516081,927694895,1000000000,2797947365632,(7919624659/1892935658373120),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem uBKX : Valid uAME /\ Priced uAME :=
  ub9 uAME (by decide +kernel) (ub8 uAME ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem uDWB:Covers 10 6 12 13 0 (4017/256) (16129/1024):=
  cover_leaf uAME uBKX.1 uBKX.2
def uAMF:Plan:=⟨(16129/1024),(8095/512),1,10,10,6,12,13,0,80473728,16578545,927694895,1000000000,2797947365632,(97644563029/23346206453268480),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem uBKY : Valid uAMF /\ Priced uAMF :=
  ub9 uAMF (by decide +kernel) (ub8 uAMF ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem uDWC:Covers 10 6 12 13 0 (16129/1024) (8095/512):=
  cover_leaf uAMF uBKY.1 uBKY.2
theorem uDWA:Covers 10 6 12 13 0 (4017/256) (8095/512):= (join uDWB uDWC)
def uAMG:Plan:=⟨(8095/512),(4065/256),1,10,10,6,12,13,0,80402048,16650225,924174229,1000000000,2797947365632,(26620693597/6342983452459008),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem uBKZ : Valid uAMG /\ Priced uAMG :=
  ub9 uAMG (by decide +kernel) (ub8 uAMG ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem uDWE:Covers 10 6 12 13 0 (8095/512) (4065/256):=
  cover_leaf uAMG uBKZ.1 uBKZ.2
def uAMH:Plan:=⟨(4065/256),(8165/512),1,10,10,6,12,13,0,80330368,16721905,924174229,1000000000,2797947365632,(292721570047/69772817977049088),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem uBKa : Valid uAMH /\ Priced uAMH :=
  ub9 uAMH (by decide +kernel) (ub8 uAMH ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem uDWF:Covers 10 6 12 13 0 (4065/256) (8165/512):=
  cover_leaf uAMH uBKa.1 uBKa.2
theorem uDWD:Covers 10 6 12 13 0 (8095/512) (8165/512):= (join uDWE uDWF)
def uAMI:Plan:=⟨(8165/512),(8205/512),1,10,10,6,12,13,0,80248449,16803824,920680183,1000000000,2797947365632,(48766726759/11584837722832896),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem uBKb : Valid uAMI /\ Priced uAMI :=
  ub9 uAMI (by decide +kernel) (ub8 uAMI ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem uDWH:Covers 10 6 12 13 0 (8165/512) (8205/512):=
  cover_leaf uAMI uBKb.1 uBKb.2
def uAMJ:Plan:=⟨(8205/512),(8245/512),1,10,10,6,12,13,0,80166529,16885744,920680183,1000000000,2797947365632,(146239574837/34754513168498688),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem uBKc : Valid uAMJ /\ Priced uAMJ :=
  ub9 uAMJ (by decide +kernel) (ub8 uAMJ ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem uDWI:Covers 10 6 12 13 0 (8205/512) (8245/512):=
  cover_leaf uAMJ uBKc.1 uBKc.2
theorem uDWG:Covers 10 6 12 13 0 (8165/512) (8245/512):= (join uDWH uDWI)
def uAMK:Plan:=⟨(8245/512),(16579/1024),1,10,10,6,12,13,0,80075393,16976880,917212458,1000000000,2797947365632,(146172151285/34623610932953088),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem uBKd : Valid uAMK /\ Priced uAMK :=
  ub9 uAMK (by decide +kernel) (ub8 uAMK ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem uDWK:Covers 10 6 12 13 0 (8245/512) (16579/1024):=
  cover_leaf uAMK uBKd.1 uBKd.2
def uAML:Plan:=⟨(16579/1024),(4167/256),1,10,10,6,12,13,0,79984257,17068016,917212458,1000000000,2797947365632,(954932861/226298110672896),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem uBKe : Valid uAML /\ Priced uAML :=
  ub9 uAML (by decide +kernel) (ub8 uAML ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem uDWL:Covers 10 6 12 13 0 (16579/1024) (4167/256):=
  cover_leaf uAML uBKe.1 uBKe.2
theorem uDWJ:Covers 10 6 12 13 0 (8245/512) (4167/256):= (join uDWK uDWL)
def uAMO:Plan:=⟨(4167/256),(8383/512),1,10,10,6,12,13,0,79883905,17168368,913770758,1000000000,2797947365632,(146030486069/34493691108261888),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem uBKh : Valid uAMO /\ Priced uAMO :=
  ub9 uAMO (by decide +kernel) (ub8 uAMO ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem uDWQ:Covers 10 6 12 13 0 (4167/256) (8383/512):=
  cover_leaf uAMO uBKh.1 uBKh.2
def uAMP:Plan:=⟨(8383/512),(527/32),1,10,10,6,12,13,0,79783553,17268720,913770758,1000000000,2797947365632,(145956244405/34493691108261888),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem uBKi : Valid uAMP /\ Priced uAMP :=
  ub9 uAMP (by decide +kernel) (ub8 uAMP ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem uDWR:Covers 10 6 12 13 0 (8383/512) (527/32):=
  cover_leaf uAMP uBKi.1 uBKi.2
theorem uDWP:Covers 10 6 12 13 0 (4167/256) (527/32):= (join uDWQ uDWR)
def uAMQ:Plan:=⟨(527/32),(4243/256),1,10,10,6,12,13,0,79672961,17379312,910354789,1000000000,2797947365632,(4656183723895/1099671763081494528),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem uBKj : Valid uAMQ /\ Priced uAMQ :=
  ub9 uAMQ (by decide +kernel) (ub8 uAMQ ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem uDWT:Covers 10 6 12 13 0 (527/32) (4243/256):=
  cover_leaf uAMQ uBKj.1 uBKj.2
def uAMR:Plan:=⟨(4243/256),(2135/128),1,10,10,6,12,13,0,79562369,17489904,906964266,1000000000,2797947365632,(357972103315/84275088341336064),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem uBKk : Valid uAMR /\ Priced uAMR :=
  ub9 uAMR (by decide +kernel) (ub8 uAMR ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem uDWU:Covers 10 6 12 13 0 (4243/256) (2135/128):=
  cover_leaf uAMR uBKk.1 uBKk.2
theorem uDWS:Covers 10 6 12 13 0 (527/32) (2135/128):= (join uDWT uDWU)
def uAMS:Plan:=⟨(2135/128),(17209/1024),1,10,10,6,12,13,0,79430273,17622000,906964266,1000000000,2797947365632,(4650595832695/1095576148437368832),⟨0,0,0,0,0,0,44841923,3449379⟩⟩
private theorem uBKl : Valid uAMS /\ Priced uAMS :=
  ub9 uAMS (by decide +kernel) (ub8 uAMS ⟨0,0,0,44841923,0⟩ ⟨0,0,0,44841923,0⟩ (by decide +kernel))
theorem uDWW:Covers 10 6 12 13 0 (2135/128) (17209/1024):=
  cover_leaf uAMS uBKl.1 uBKl.2
def uAMT:Plan:=⟨(17209/1024),(8669/512),1,10,10,6,12,13,0,79298177,17754096,903598904,1000000000,2797947365632,(4647554322295/1091510927263531008),⟨0,0,0,0,0,0,44841923,3449379⟩⟩
private theorem uBKm : Valid uAMT /\ Priced uAMT :=
  ub9 uAMT (by decide +kernel) (ub8 uAMT ⟨0,0,0,44841923,0⟩ ⟨0,0,0,44841923,0⟩ (by decide +kernel))
theorem uDWX:Covers 10 6 12 13 0 (17209/1024) (8669/512):=
  cover_leaf uAMT uBKm.1 uBKm.2
theorem uDWV:Covers 10 6 12 13 0 (2135/128) (8669/512):= (join uDWW uDWX)
def uAMU:Plan:=⟨(8669/512),(8745/512),1,10,10,6,12,13,0,79142530,17909743,900258424,1000000000,2797947365632,(357228503965/83651981733789696),⟨0,0,0,0,0,0,44841923,3449379⟩⟩
private theorem uBKn : Valid uAMU /\ Priced uAMU :=
  ub9 uAMU (by decide +kernel) (ub8 uAMU ⟨0,0,0,44841923,0⟩ ⟨0,0,0,44841923,0⟩ (by decide +kernel))
theorem uDWZ:Covers 10 6 12 13 0 (8669/512) (8745/512):=
  cover_leaf uAMU uBKn.1 uBKn.2
def uAMV:Plan:=⟨(8745/512),(8821/512),1,10,10,6,12,13,0,78986882,18065391,896942552,1000000000,2797947365632,(4640386756345/1083470323283656704),⟨0,0,0,0,0,0,44841923,3449379⟩⟩
private theorem uBKo : Valid uAMV /\ Priced uAMV :=
  ub9 uAMV (by decide +kernel) (ub8 uAMV ⟨0,0,0,44841923,0⟩ ⟨0,0,0,44841923,0⟩ (by decide +kernel))
theorem uDWa:Covers 10 6 12 13 0 (8745/512) (8821/512):=
  cover_leaf uAMV uBKo.1 uBKo.2
theorem uDWY:Covers 10 6 12 13 0 (8669/512) (8821/512):= (join uDWZ uDWa)
def uAMW:Plan:=⟨(8821/512),(80740271/4194300),0,6,10,6,12,13,0,70895039,20185068,893651017,1000000000,2036421049600,(271108444379/119943809126629376),⟨0,0,0,0,0,0,126507676,9731360⟩⟩
private theorem uBKp : Valid uAMW /\ Priced uAMW :=
  ub9 uAMW (by decide +kernel) (ub8 uAMW ⟨0,0,0,126507676,0⟩ ⟨0,0,0,126507676,0⟩ (by decide +kernel))
theorem uDWb:Covers 10 6 12 13 0 (8821/512) (80740271/4194300):=
  cover_leaf uAMW uBKp.1 uBKp.2
theorem uBiq:Covers 10 6 12 13 0 (13631473/1048575) (80740271/4194300):= (join (join (join (join uDVp (join uDWM uDWc)) (join uDWf (join uDWi uDWl))) (join (join uDWo (join uDWr uDWu)) (join uDWx (join uDVs uDVv)))) (join (join (join uDVy (join uDV1 uDV4)) (join uDV7 (join uDWA uDWD))) (join (join uDWG (join uDWJ uDWP)) (join (join uDWS uDWV) (join uDWY uDWb)))))
def uAMn:Plan:=⟨(661/50),(341241/25600),2,10,10,8,12,13,0,95255069,13977219,896942552,1000000000,3526000000000,(4070840719733/541735161641828352),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem uBK6 : Valid uAMn /\ Priced uAMn :=
  ub9 uAMn (by decide +kernel) (ub8 uAMn ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem uDW1:Covers 10 8 12 13 0 (661/50) (341241/25600):=
  cover_leaf uAMn uBK6.1 uBK6.2
def uAMo:Plan:=⟨(341241/25600),(6881/512),2,10,10,8,12,13,0,95024957,14092275,896942552,1000000000,3526000000000,(4066998999893/541735161641828352),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem uBK7 : Valid uAMo /\ Priced uAMo :=
  ub9 uAMo (by decide +kernel) (ub8 uAMo ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem uDW2:Covers 10 8 12 13 0 (341241/25600) (6881/512):=
  cover_leaf uAMo uBK7.1 uBK7.2
theorem uDW0:Covers 10 8 12 13 0 (661/50) (6881/512):= (join uDW1 uDW2)
def uAMs:Plan:=⟨(6881/512),(3467/256),2,10,10,8,12,13,0,94807869,14200819,893651017,1000000000,3526000000000,(4063374715733/539747141069832192),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem uBLB : Valid uAMs /\ Priced uAMs :=
  ub9 uAMs (by decide +kernel) (ub8 uAMs ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem uDW8:Covers 10 8 12 13 0 (6881/512) (3467/256):=
  cover_leaf uAMs uBLB.1 uBLB.2
def uAMt:Plan:=⟨(3467/256),(6987/512),2,10,10,8,12,13,0,94590781,14309363,893651017,1000000000,3526000000000,(4059750431573/539747141069832192),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem uBLC : Valid uAMt /\ Priced uAMt :=
  ub9 uAMt (by decide +kernel) (ub8 uAMt ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem uDW9:Covers 10 8 12 13 0 (3467/256) (6987/512):=
  cover_leaf uAMt uBLC.1 uBLC.2
theorem uDW7:Covers 10 8 12 13 0 (6881/512) (6987/512):= (join uDW8 uDW9)
def uAMu:Plan:=⟨(6987/512),(14073/1024),2,10,10,8,12,13,0,94388029,14410739,893651017,1000000000,3526000000000,(4056365486933/539747141069832192),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem uBLD : Valid uAMu /\ Priced uAMu :=
  ub9 uAMu (by decide +kernel) (ub8 uAMu ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem uDXB:Covers 10 8 12 13 0 (6987/512) (14073/1024):=
  cover_leaf uAMu uBLD.1 uBLD.2
def uAMv:Plan:=⟨(14073/1024),(3543/256),2,10,10,8,12,13,0,94185277,14512115,890383552,1000000000,3526000000000,(8089318307233/1075547316582088704),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem uBLE : Valid uAMv /\ Priced uAMv :=
  ub9 uAMv (by decide +kernel) (ub8 uAMv ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem uDXC:Covers 10 8 12 13 0 (14073/1024) (3543/256):=
  cover_leaf uAMv uBLE.1 uBLE.2
theorem uDXA:Covers 10 8 12 13 0 (6987/512) (3543/256):= (join uDXB uDXC)
def uAMw:Plan:=⟨(3543/256),(7135/512),2,12,10,8,12,13,0,105800413,14612467,821314952,1000000000,4278000000000,(71525622997/6889689176866816),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLF : Valid uAMw /\ Priced uAMw :=
  ub9 uAMw (by decide +kernel) (ub8 uAMw ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXE:Covers 10 8 12 13 0 (3543/256) (7135/512):=
  cover_leaf uAMw uBLF.1 uBLF.2
def uAMx:Plan:=⟨(7135/512),(449/32),2,12,10,8,12,13,0,105599711,14712818,821314952,1000000000,4278000000000,(2572847670967/248028810367205376),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLG : Valid uAMx /\ Priced uAMx :=
  ub9 uAMx (by decide +kernel) (ub8 uAMx ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXF:Covers 10 8 12 13 0 (7135/512) (449/32):=
  cover_leaf uAMx uBLG.1 uBLG.2
theorem uDXD:Covers 10 8 12 13 0 (3543/256) (449/32):= (join uDXE uDXF)
def uAMy:Plan:=⟨(449/32),(113/8),2,12,10,8,12,13,0,105403103,14811122,818554227,1000000000,4278000000000,(2570815235767/247195099333656576),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLH : Valid uAMy /\ Priced uAMy :=
  ub9 uAMy (by decide +kernel) (ub8 uAMy ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXH:Covers 10 8 12 13 0 (449/32) (113/8):=
  cover_leaf uAMy uBLH.1 uBLH.2
def uAMz:Plan:=⟨(113/8),(455/32),2,12,10,8,12,13,0,105206495,14909426,818554227,1000000000,4278000000000,(2568782800567/247195099333656576),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLI : Valid uAMz /\ Priced uAMz :=
  ub9 uAMz (by decide +kernel) (ub8 uAMz ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXI:Covers 10 8 12 13 0 (113/8) (455/32):=
  cover_leaf uAMz uBLI.1 uBLI.2
theorem uDXG:Covers 10 8 12 13 0 (449/32) (455/32):= (join uDXH uDXI)
def uAM0:Plan:=⟨(455/32),(14653/1024),2,12,10,8,12,13,0,105016031,15004658,818554227,1000000000,4278000000000,(2566813878967/247195099333656576),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLJ : Valid uAM0 /\ Priced uAM0 :=
  ub9 uAM0 (by decide +kernel) (ub8 uAM0 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXK:Covers 10 8 12 13 0 (455/32) (14653/1024):=
  cover_leaf uAM0 uBLJ.1 uBLJ.2
def uAM1:Plan:=⟨(14653/1024),(7373/512),2,12,10,8,12,13,0,104825567,15099890,815811999,1000000000,4278000000000,(1137614575075/109496432980918272),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLK : Valid uAM1 /\ Priced uAM1 :=
  ub9 uAM1 (by decide +kernel) (ub8 uAM1 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXL:Covers 10 8 12 13 0 (14653/1024) (7373/512):=
  cover_leaf uAM1 uBLK.1 uBLK.2
theorem uDXJ:Covers 10 8 12 13 0 (455/32) (7373/512):= (join uDXK uDXL)
def uAM2:Plan:=⟨(7373/512),(14837/1024),2,12,10,8,12,13,0,104639199,15193074,815811999,1000000000,4278000000000,(378925368481/36498810993639424),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLL : Valid uAM2 /\ Priced uAM2 :=
  ub9 uAM2 (by decide +kernel) (ub8 uAM2 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXN:Covers 10 8 12 13 0 (7373/512) (14837/1024):=
  cover_leaf uAM2 uBLL.1 uBLL.2
def uAM3:Plan:=⟨(14837/1024),(933/64),2,12,10,8,12,13,0,104452831,15286258,815811999,1000000000,4278000000000,(1135937635811/109496432980918272),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLM : Valid uAM3 /\ Priced uAM3 :=
  ub9 uAM3 (by decide +kernel) (ub8 uAM3 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXO:Covers 10 8 12 13 0 (14837/1024) (933/64):=
  cover_leaf uAM3 uBLM.1 uBLM.2
theorem uDXM:Covers 10 8 12 13 0 (7373/512) (933/64):= (join uDXN uDXO)
def uAM4:Plan:=⟨(933/64),(15015/1024),2,12,10,8,12,13,0,104274655,15375346,813088083,1000000000,4278000000000,(1135136021987/109130835164135424),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLN : Valid uAM4 /\ Priced uAM4 :=
  ub9 uAM4 (by decide +kernel) (ub8 uAM4 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXQ:Covers 10 8 12 13 0 (933/64) (15015/1024):=
  cover_leaf uAM4 uBLN.1 uBLN.2
def uAM5:Plan:=⟨(15015/1024),(7551/512),2,12,10,8,12,13,0,104096479,15464434,813088083,1000000000,4278000000000,(1134334408163/109130835164135424),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLO : Valid uAM5 /\ Priced uAM5 :=
  ub9 uAM5 (by decide +kernel) (ub8 uAM5 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXR:Covers 10 8 12 13 0 (15015/1024) (7551/512):=
  cover_leaf uAM5 uBLO.1 uBLO.2
theorem uDXP:Covers 10 8 12 13 0 (933/64) (7551/512):= (join uDXQ uDXR)
def uAM6:Plan:=⟨(7551/512),(15203/1024),1,10,10,8,12,13,0,81484415,15567858,945708404,1000000000,2705571427584,(4723463757161/1142377500018475008),⟨0,0,0,0,0,0,55348876,4257606⟩⟩
private theorem uBLP : Valid uAM6 /\ Priced uAM6 :=
  ub9 uAM6 (by decide +kernel) (ub8 uAM6 ⟨0,0,0,55348876,0⟩ ⟨0,0,0,55348876,0⟩ (by decide +kernel))
theorem uDXT:Covers 10 8 12 13 0 (7551/512) (15203/1024):=
  cover_leaf uAM6 uBLP.1 uBLP.2
def uAM7:Plan:=⟨(15203/1024),(1913/128),1,10,10,8,12,13,0,81380991,15671282,945708404,1000000000,2705571427584,(1573650408739/380792500006158336),⟨0,0,0,0,0,0,55348876,4257606⟩⟩
private theorem uBLQ : Valid uAM7 /\ Priced uAM7 :=
  ub9 uAM7 (by decide +kernel) (ub8 uAM7 ⟨0,0,0,55348876,0⟩ ⟨0,0,0,55348876,0⟩ (by decide +kernel))
theorem uDXU:Covers 10 8 12 13 0 (15203/1024) (1913/128):=
  cover_leaf uAM7 uBLQ.1 uBLQ.2
theorem uDXS:Covers 10 8 12 13 0 (7551/512) (1913/128):= (join uDXT uDXU)
def uAM8:Plan:=⟨(1913/128),(7713/512),1,10,10,8,12,13,0,81256064,15796209,942049954,1000000000,2705571427584,(1179479078411/284489560098865152),⟨0,0,0,0,0,0,55348876,4257606⟩⟩
private theorem uBLR : Valid uAM8 /\ Priced uAM8 :=
  ub9 uAM8 (by decide +kernel) (ub8 uAM8 ⟨0,0,0,55348876,0⟩ ⟨0,0,0,55348876,0⟩ (by decide +kernel))
theorem uDXW:Covers 10 8 12 13 0 (1913/128) (7713/512):=
  cover_leaf uAM8 uBLR.1 uBLR.2
def uAM9:Plan:=⟨(7713/512),(3887/256),1,10,10,8,12,13,0,81131136,15921137,938419701,1000000000,2705571427584,(130968927091/31488140044664832),⟨0,0,0,0,0,0,55348876,4257606⟩⟩
private theorem uBLS : Valid uAM9 /\ Priced uAM9 :=
  ub9 uAM9 (by decide +kernel) (ub8 uAM9 ⟨0,0,0,55348876,0⟩ ⟨0,0,0,55348876,0⟩ (by decide +kernel))
theorem uDXX:Covers 10 8 12 13 0 (7713/512) (3887/256):=
  cover_leaf uAM9 uBLS.1 uBLS.2
theorem uDXV:Covers 10 8 12 13 0 (1913/128) (3887/256):= (join uDXW uDXX)
def uAMp:Plan:=⟨(3887/256),(15693/1024),1,10,10,8,12,13,0,80982656,16069617,934817319,1000000000,2705571427584,(1177818569099/282305377465270272),⟨0,0,0,0,0,0,55348876,4257606⟩⟩
private theorem uBK8 : Valid uAMp /\ Priced uAMp :=
  ub9 uAMp (by decide +kernel) (ub8 uAMp ⟨0,0,0,55348876,0⟩ ⟨0,0,0,55348876,0⟩ (by decide +kernel))
theorem uDW4:Covers 10 8 12 13 0 (3887/256) (15693/1024):=
  cover_leaf uAMp uBK8.1 uBK8.2
def uAMq:Plan:=⟨(15693/1024),(7919/512),1,10,10,8,12,13,0,80834176,16218097,934817319,1000000000,2705571427584,(1176916794379/282305377465270272),⟨0,0,0,0,0,0,55348876,4257606⟩⟩
private theorem uBK9 : Valid uAMq /\ Priced uAMq :=
  ub9 uAMq (by decide +kernel) (ub8 uAMq ⟨0,0,0,55348876,0⟩ ⟨0,0,0,55348876,0⟩ (by decide +kernel))
theorem uDW5:Covers 10 8 12 13 0 (15693/1024) (7919/512):=
  cover_leaf uAMq uBK9.1 uBK9.2
theorem uDW3:Covers 10 8 12 13 0 (3887/256) (7919/512):= (join uDW4 uDW5)
def uAMr:Plan:=⟨(7919/512),(45088721/2796200),0,6,10,8,12,13,0,70895039,16908271,983918876,1000000000,1923428570112,(271108444379/132059356073033728),⟨0,0,0,0,0,0,121445106,9341932⟩⟩
private theorem uBLA : Valid uAMr /\ Priced uAMr :=
  ub9 uAMr (by decide +kernel) (ub8 uAMr ⟨0,0,0,121445106,0⟩ ⟨0,0,0,121445106,0⟩ (by decide +kernel))
theorem uDW6:Covers 10 8 12 13 0 (7919/512) (45088721/2796200):=
  cover_leaf uAMr uBLA.1 uBLA.2
theorem uBir:Covers 10 8 12 13 0 (661/50) (45088721/2796200):= (join (join (join uDW0 (join uDW7 uDXA)) (join uDXD (join uDXG uDXJ))) (join (join uDXM (join uDXP uDXS)) (join uDXV (join uDW3 uDW6))))
def uANA:Plan:=⟨(701/50),(141/10),2,10,12,12,13,14,0,93639691,14784908,887139893,1000000000,3526000000000,(2017880527573/267907276927401984),⟨0,0,0,0,3877315,3877315,0,0⟩⟩
private theorem uBLT : Valid uANA /\ Priced uANA :=
  ub9 uANA (by decide +kernel) (ub8 uANA ⟨0,0,3877315,0,3877315⟩ ⟨0,0,3877315,0,3877315⟩ (by decide +kernel))
theorem uDXY:Covers 12 12 13 14 0 (701/50) (141/10):=
  cover_leaf uANA uBLT.1 uBLT.2
theorem uBis:Covers 12 12 13 14 0 (701/50) (141/10):= uDXY
def uANB:Plan:=⟨(141/10),(36333/2560),2,12,12,12,13,14,0,105261381,14881983,818554227,1000000000,4278000000000,(160584386537/15449693708353536),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLU : Valid uANB /\ Priced uANB :=
  ub9 uANB (by decide +kernel) (ub8 uANB ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXa:Covers 12 12 13 14 0 (141/10) (36333/2560):=
  cover_leaf uANB uBLU.1 uBLU.2
def uANC:Plan:=⟨(36333/2560),(3657/256),2,12,12,12,13,14,0,105067231,14979058,818554227,1000000000,4278000000000,(855781052989/82398366444552192),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLV : Valid uANC /\ Priced uANC :=
  ub9 uANC (by decide +kernel) (ub8 uANC ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXb:Covers 12 12 13 14 0 (36333/2560) (3657/256):=
  cover_leaf uANC uBLV.1 uBLV.2
theorem uDXZ:Covers 12 12 13 14 0 (141/10) (3657/256):= (join uDXa uDXb)
def uAND:Plan:=⟨(3657/256),(14721/1024),2,12,12,12,13,14,0,104876767,15074290,815811999,1000000000,4278000000000,(855124745789/82122324735688704),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLW : Valid uAND /\ Priced uAND :=
  ub9 uAND (by decide +kernel) (ub8 uAND ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXd:Covers 12 12 13 14 0 (3657/256) (14721/1024):=
  cover_leaf uAND uBLW.1 uBLW.2
def uANE:Plan:=⟨(14721/1024),(7407/512),2,12,12,12,13,14,0,104686303,15169522,815811999,1000000000,4278000000000,(1136988026339/109496432980918272),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLX : Valid uANE /\ Priced uANE :=
  ub9 uANE (by decide +kernel) (ub8 uANE ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXe:Covers 12 12 13 14 0 (14721/1024) (7407/512):=
  cover_leaf uANE uBLX.1 uBLX.2
theorem uDXc:Covers 12 12 13 14 0 (3657/256) (7407/512):= (join uDXd uDXe)
def uANF:Plan:=⟨(7407/512),(1863/128),2,12,12,12,13,14,0,104501983,15261682,815811999,1000000000,4278000000000,(1136158770659/109496432980918272),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLY : Valid uANF /\ Priced uANF :=
  ub9 uANF (by decide +kernel) (ub8 uANF ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXg:Covers 12 12 13 14 0 (7407/512) (1863/128):=
  cover_leaf uANF uBLY.1 uBLY.2
def uANG:Plan:=⟨(1863/128),(7497/512),2,12,12,12,13,14,0,104317663,15353842,813088083,1000000000,4278000000000,(1135329514979/109130835164135424),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLZ : Valid uANG /\ Priced uANG :=
  ub9 uANG (by decide +kernel) (ub8 uANG ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXh:Covers 12 12 13 14 0 (1863/128) (7497/512):=
  cover_leaf uANG uBLZ.1 uBLZ.2
theorem uDXf:Covers 12 12 13 14 0 (7407/512) (7497/512):= (join uDXg uDXh)
def uANH:Plan:=⟨(7497/512),(1885/128),2,12,12,12,13,14,0,104141535,15441906,813088083,1000000000,4278000000000,(378179038369/36376945054711808),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLa : Valid uANH /\ Priced uANH :=
  ub9 uANH (by decide +kernel) (ub8 uANH ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXj:Covers 12 12 13 14 0 (7497/512) (1885/128):=
  cover_leaf uANH uBLa.1 uBLa.2
def uANI:Plan:=⟨(1885/128),(7583/512),2,12,12,12,13,14,0,103965407,15529970,813088083,1000000000,4278000000000,(1133744715235/109130835164135424),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLb : Valid uANI /\ Priced uANI :=
  ub9 uANI (by decide +kernel) (ub8 uANI ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXk:Covers 12 12 13 14 0 (1885/128) (7583/512):=
  cover_leaf uANI uBLb.1 uBLb.2
theorem uDXi:Covers 12 12 13 14 0 (7497/512) (7583/512):= (join uDXj uDXk)
def uANJ:Plan:=⟨(7583/512),(15251/1024),1,10,12,12,13,14,0,81435263,15617010,945708404,1000000000,2772576918912,(4722269683049/1142377500018475008),⟨262586806,23871528,23871528,0,0,35289798,0,2520700⟩⟩
private theorem uBLc : Valid uANJ /\ Priced uANJ :=
  ub9 uANJ (by decide +kernel) (ub8 uANJ ⟨0,0,35289798,0,0⟩ ⟨23871528,0,35289798,0,0⟩ (by decide +kernel))
theorem uDXm:Covers 12 12 13 14 0 (7583/512) (15251/1024):=
  cover_leaf uANJ uBLc.1 uBLc.2
def uANK:Plan:=⟨(15251/1024),(1917/128),1,10,12,12,13,14,0,81348223,15704050,945708404,1000000000,2772576918912,(4720155176809/1142377500018475008),⟨262586806,23871528,23871528,0,0,35289798,0,2520700⟩⟩
private theorem uBLd : Valid uANK /\ Priced uANK :=
  ub9 uANK (by decide +kernel) (ub8 uANK ⟨0,0,35289798,0,0⟩ ⟨23871528,0,35289798,0,0⟩ (by decide +kernel))
theorem uDXn:Covers 12 12 13 14 0 (15251/1024) (1917/128):=
  cover_leaf uANK uBLd.1 uBLd.2
theorem uDXl:Covers 12 12 13 14 0 (7583/512) (1917/128):= (join uDXm uDXn)
def uANL:Plan:=⟨(1917/128),(965/64),1,10,12,12,13,14,0,81241728,15810545,942049954,1000000000,2772576918912,(131043556723/31609951122096128),⟨262586806,23871528,23871528,0,0,35289798,0,2520700⟩⟩
private theorem uBLe : Valid uANL /\ Priced uANL :=
  ub9 uANL (by decide +kernel) (ub8 uANL ⟨0,0,35289798,0,0⟩ ⟨23871528,0,35289798,0,0⟩ (by decide +kernel))
theorem uDXp:Covers 12 12 13 14 0 (1917/128) (965/64):=
  cover_leaf uANL uBLe.1 uBLe.2
def uANM:Plan:=⟨(965/64),(1943/128),1,10,12,12,13,14,0,81135232,15917041,938419701,1000000000,2772576918912,(1178745220363/283393260401983488),⟨262586806,23871528,23871528,0,0,35289798,0,2520700⟩⟩
private theorem uBLf : Valid uANM /\ Priced uANM :=
  ub9 uANM (by decide +kernel) (ub8 uANM ⟨0,0,35289798,0,0⟩ ⟨23871528,0,35289798,0,0⟩ (by decide +kernel))
theorem uDXq:Covers 12 12 13 14 0 (965/64) (1943/128):=
  cover_leaf uANM uBLf.1 uBLf.2
theorem uDXo:Covers 12 12 13 14 0 (1917/128) (1943/128):= (join uDXp uDXq)
def uANN:Plan:=⟨(1943/128),(15667/1024),1,10,12,12,13,14,0,81009280,16042993,938419701,1000000000,2772576918912,(1177980266635/283393260401983488),⟨262586806,23871528,23871528,0,0,35289798,0,2520700⟩⟩
private theorem uBLg : Valid uANN /\ Priced uANN :=
  ub9 uANN (by decide +kernel) (ub8 uANN ⟨0,0,35289798,0,0⟩ ⟨23871528,0,35289798,0,0⟩ (by decide +kernel))
theorem uDXs:Covers 12 12 13 14 0 (1943/128) (15667/1024):=
  cover_leaf uANN uBLg.1 uBLg.2
def uANO:Plan:=⟨(15667/1024),(7895/512),1,10,12,12,13,14,0,80883328,16168945,934817319,1000000000,2772576918912,(1177215312907/282305377465270272),⟨262586806,23871528,23871528,0,0,35289798,0,2520700⟩⟩
private theorem uBLh : Valid uANO /\ Priced uANO :=
  ub9 uANO (by decide +kernel) (ub8 uANO ⟨0,0,35289798,0,0⟩ ⟨23871528,0,35289798,0,0⟩ (by decide +kernel))
theorem uDXt:Covers 12 12 13 14 0 (15667/1024) (7895/512):=
  cover_leaf uANO uBLh.1 uBLh.2
theorem uDXr:Covers 12 12 13 14 0 (1943/128) (7895/512):= (join uDXs uDXt)
def uANP:Plan:=⟨(7895/512),(15935/1024),1,10,12,12,13,14,0,80734848,16317425,931242489,1000000000,2772576918912,(97773349589/23435484579495936),⟨262586806,23871528,23871528,0,0,35289798,0,2520700⟩⟩
private theorem uBLi : Valid uANP /\ Priced uANP :=
  ub9 uANP (by decide +kernel) (ub8 uANP ⟨0,0,35289798,0,0⟩ ⟨23871528,0,35289798,0,0⟩ (by decide +kernel))
theorem uDXv:Covers 12 12 13 14 0 (7895/512) (15935/1024):=
  cover_leaf uANP uBLi.1 uBLi.2
def uANQ:Plan:=⟨(15935/1024),(1005/64),1,10,12,12,13,14,0,80586368,16465905,927694895,1000000000,2772576918912,(293100354047/70038619359805440),⟨262586806,23871528,23871528,0,0,35289798,0,2520700⟩⟩
private theorem uBLj : Valid uANQ /\ Priced uANQ :=
  ub9 uANQ (by decide +kernel) (ub8 uANQ ⟨0,0,35289798,0,0⟩ ⟨23871528,0,35289798,0,0⟩ (by decide +kernel))
theorem uDXw:Covers 12 12 13 14 0 (15935/1024) (1005/64):=
  cover_leaf uANQ uBLj.1 uBLj.2
theorem uDXu:Covers 12 12 13 14 0 (7895/512) (1005/64):= (join uDXv uDXw)
def uANR:Plan:=⟨(1005/64),(47185871/2796200),0,6,12,12,13,14,0,70895039,17694702,960630837,1000000000,1964846152960,(271108444379/128933688388878336),⟨124131945,11284723,11284723,0,0,99559295,0,7111379⟩⟩
private theorem uBLk : Valid uANR /\ Priced uANR :=
  ub9 uANR (by decide +kernel) (ub8 uANR ⟨0,0,99559295,0,0⟩ ⟨11284723,0,99559295,0,0⟩ (by decide +kernel))
theorem uDXx:Covers 12 12 13 14 0 (1005/64) (47185871/2796200):=
  cover_leaf uANR uBLk.1 uBLk.2
theorem uBit:Covers 12 12 13 14 0 (141/10) (47185871/2796200):= (join (join (join uDXZ uDXc) (join uDXf uDXi)) (join (join uDXl uDXo) (join uDXr (join uDXu uDXx))))
