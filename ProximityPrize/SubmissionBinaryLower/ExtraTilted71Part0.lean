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
def uAL0:Plan:=⟨(13631473/1048575),(14081312651/1073740800),2,10,10,6,12,13,0,95693823,13751282,899922197,10000000000,35260000007744,(908189790977/120785512658108416),⟨78125000,8680556,8680556,0,37522401,4277986846,0,0⟩⟩
private theorem uBKJ : Valid uAL0 ∧ Priced uAL0 :=
  ub9 uAL0 (by decide +kernel) (ub8 uAL0 ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDVq:Covers 10 6 12 13 0 (13631473/1048575) (14081312651/1073740800):=
  cover_leaf uAL0 uBKJ.1 uBKJ.2
def uAL1:Plan:=⟨(14081312651/1073740800),(6773/512),2,10,10,6,12,13,0,95454205,13871091,899922197,10000000000,35260000007744,(2721843718181/362356537974325248),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem uBKK : Valid uAL1 ∧ Priced uAL1 :=
  ub9 uAL1 (by decide +kernel) (ub8 uAL1 ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDVr:Covers 10 6 12 13 0 (14081312651/1073740800) (6773/512):=
  cover_leaf uAL1 uBKK.1 uBKK.2
theorem uDVp:Covers 10 6 12 13 0 (13631473/1048575) (6773/512):= (join uDVq uDVr)
def uAMM:Plan:=⟨(6773/512),(6829/512),2,10,10,6,12,13,0,95224829,13985779,896607563,10000000000,35260000007744,(4070335862933/541532835060645888),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem uBKf : Valid uAMM ∧ Priced uAMM :=
  ub9 uAMM (by decide +kernel) (ub8 uAMM ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDWN:Covers 10 6 12 13 0 (6773/512) (6829/512):=
  cover_leaf uAMM uBKf.1 uBKf.2
def uAMN:Plan:=⟨(6829/512),(6885/512),2,10,10,6,12,13,0,94995453,14100467,896607563,10000000000,35260000007744,(4066506430613/541532835060645888),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem uBKg : Valid uAMN ∧ Priced uAMN :=
  ub9 uAMN (by decide +kernel) (ub8 uAMN ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDWO:Covers 10 6 12 13 0 (6829/512) (6885/512):=
  cover_leaf uAMN uBKg.1 uBKg.2
theorem uDWM:Covers 10 6 12 13 0 (6773/512) (6885/512):= (join uDWN uDWO)
def uAMX:Plan:=⟨(6885/512),(3469/256),2,10,10,6,12,13,0,94778365,14209011,893317258,10000000000,35260000007744,(4062882146453/539545557383774208),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem uBKq : Valid uAMX ∧ Priced uAMX :=
  ub9 uAMX (by decide +kernel) (ub8 uAMX ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDWd:Covers 10 6 12 13 0 (6885/512) (3469/256):=
  cover_leaf uAMX uBKq.1 uBKq.2
def uAMY:Plan:=⟨(3469/256),(6991/512),2,10,10,6,12,13,0,94561277,14317555,893317258,10000000000,35260000007744,(4059257862293/539545557383774208),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem uBKr : Valid uAMY ∧ Priced uAMY :=
  ub9 uAMY (by decide +kernel) (ub8 uAMY ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDWe:Covers 10 6 12 13 0 (3469/256) (6991/512):=
  cover_leaf uAMY uBKr.1 uBKr.2
theorem uDWc:Covers 10 6 12 13 0 (6885/512) (6991/512):= (join uDWd uDWe)
def uAMZ:Plan:=⟨(6991/512),(14081/1024),2,10,10,6,12,13,0,94358525,14418931,893317258,10000000000,35260000007744,(8094969397121/1079091114767548416),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem uBKs : Valid uAMZ ∧ Priced uAMZ :=
  ub9 uAMZ (by decide +kernel) (ub8 uAMZ ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDWg:Covers 10 6 12 13 0 (6991/512) (14081/1024):=
  cover_leaf uAMZ uBKs.1 uBKs.2
def uAMa:Plan:=⟨(14081/1024),(3545/256),2,10,10,6,12,13,0,94155773,14520307,890051012,10000000000,35260000007744,(8088355931009/1075145621712666624),⟨0,0,0,0,37522401,37522401,0,0⟩⟩
private theorem uBKt : Valid uAMa ∧ Priced uAMa :=
  ub9 uAMa (by decide +kernel) (ub8 uAMa ⟨0,0,37522401,0,37522401⟩ ⟨0,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDWh:Covers 10 6 12 13 0 (14081/1024) (3545/256):=
  cover_leaf uAMa uBKt.1 uBKt.2
theorem uDWf:Covers 10 6 12 13 0 (6991/512) (3545/256):= (join uDWg uDWh)
def uAMb:Plan:=⟨(3545/256),(7139/512),2,12,10,6,12,13,0,105769629,14620659,821008208,10000000000,42780000000000,(643651049573/61984044195250176),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKu : Valid uAMb ∧ Priced uAMb :=
  ub9 uAMb (by decide +kernel) (ub8 uAMb ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWj:Covers 10 6 12 13 0 (3545/256) (7139/512):=
  cover_leaf uAMb uBKu.1 uBKu.2
def uAMc:Plan:=⟨(7139/512),(1797/128),2,12,10,6,12,13,0,105568927,14721010,821008208,10000000000,42780000000000,(857509813789/82645392260333568),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKv : Valid uAMc ∧ Priced uAMc :=
  ub9 uAMc (by decide +kernel) (ub8 uAMc ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWk:Covers 10 6 12 13 0 (7139/512) (1797/128):=
  cover_leaf uAMc uBKv.1 uBKv.2
theorem uDWi:Covers 10 6 12 13 0 (3545/256) (1797/128):= (join uDWj uDWk)
def uAMd:Plan:=⟨(1797/128),(1809/128),2,12,10,6,12,13,0,105372319,14819314,818248514,10000000000,42780000000000,(285610778463/27455864122114048),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKw : Valid uAMd ∧ Priced uAMd :=
  ub9 uAMd (by decide +kernel) (ub8 uAMd ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWm:Covers 10 6 12 13 0 (1797/128) (1809/128):=
  cover_leaf uAMd uBKw.1 uBKw.2
def uAMe:Plan:=⟨(1809/128),(1821/128),2,12,10,6,12,13,0,105175711,14917618,818248514,10000000000,42780000000000,(856154856989/82367592366342144),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKx : Valid uAMe ∧ Priced uAMe :=
  ub9 uAMe (by decide +kernel) (ub8 uAMe ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWn:Covers 10 6 12 13 0 (1809/128) (1821/128):=
  cover_leaf uAMe uBKx.1 uBKx.2
theorem uDWl:Covers 10 6 12 13 0 (1797/128) (1821/128):= (join uDWm uDWn)
def uAMf:Plan:=⟨(1821/128),(14661/1024),2,12,10,6,12,13,0,104985247,15012850,818248514,10000000000,42780000000000,(285166183263/27455864122114048),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKy : Valid uAMf ∧ Priced uAMf :=
  ub9 uAMf (by decide +kernel) (ub8 uAMf ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWp:Covers 10 6 12 13 0 (1821/128) (14661/1024):=
  cover_leaf uAMf uBKy.1 uBKy.2
def uAMg:Plan:=⟨(14661/1024),(7377/512),2,12,10,6,12,13,0,104794783,15108082,815507311,10000000000,42780000000000,(1137476077859/109455538449809408),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKz : Valid uAMg ∧ Priced uAMg :=
  ub9 uAMg (by decide +kernel) (ub8 uAMg ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWq:Covers 10 6 12 13 0 (14661/1024) (7377/512):=
  cover_leaf uAMg uBKz.1 uBKz.2
theorem uDWo:Covers 10 6 12 13 0 (1821/128) (7377/512):= (join uDWp uDWq)
def uAMh:Plan:=⟨(7377/512),(14845/1024),2,12,10,6,12,13,0,104608415,15201266,815507311,10000000000,42780000000000,(1136637608227/109455538449809408),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBK0 : Valid uAMh ∧ Priced uAMh :=
  ub9 uAMh (by decide +kernel) (ub8 uAMh ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWs:Covers 10 6 12 13 0 (7377/512) (14845/1024):=
  cover_leaf uAMh uBK0.1 uBK0.2
def uAMi:Plan:=⟨(14845/1024),(1867/128),2,12,10,6,12,13,0,104422047,15294450,815507311,10000000000,42780000000000,(1135799138595/109455538449809408),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBK1 : Valid uAMi ∧ Priced uAMi :=
  ub9 uAMi (by decide +kernel) (ub8 uAMi ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWt:Covers 10 6 12 13 0 (14845/1024) (1867/128):=
  cover_leaf uAMi uBK1.1 uBK1.2
theorem uDWr:Covers 10 6 12 13 0 (7377/512) (1867/128):= (join uDWs uDWt)
def uAMj:Plan:=⟨(1867/128),(15023/1024),2,12,10,6,12,13,0,104243871,15383538,812784412,10000000000,42780000000000,(103181593161/9917279739314176),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBK2 : Valid uAMj ∧ Priced uAMj :=
  ub9 uAMj (by decide +kernel) (ub8 uAMj ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWv:Covers 10 6 12 13 0 (1867/128) (15023/1024):=
  cover_leaf uAMj uBK2.1 uBK2.2
def uAMk:Plan:=⟨(15023/1024),(7555/512),2,12,10,6,12,13,0,104065695,15472626,812784412,10000000000,42780000000000,(103108719177/9917279739314176),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBK3 : Valid uAMk ∧ Priced uAMk :=
  ub9 uAMk (by decide +kernel) (ub8 uAMk ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWw:Covers 10 6 12 13 0 (15023/1024) (7555/512):=
  cover_leaf uAMk uBK3.1 uBK3.2
theorem uDWu:Covers 10 6 12 13 0 (1867/128) (7555/512):= (join uDWv uDWw)
def uAMl:Plan:=⟨(7555/512),(1899/128),2,12,10,6,12,13,0,103897759,15556594,812784412,10000000000,42780000000000,(103040033353/9917279739314176),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBK4 : Valid uAMl ∧ Priced uAMl :=
  ub9 uAMl (by decide +kernel) (ub8 uAMl ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWy:Covers 10 6 12 13 0 (7555/512) (1899/128):=
  cover_leaf uAMl uBK4.1 uBK4.2
def uAMm:Plan:=⟨(1899/128),(7637/512),2,12,10,6,12,13,0,103729823,15640562,810079636,10000000000,42780000000000,(5086889774749/489271717093441536),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBK5 : Valid uAMm ∧ Priced uAMm :=
  ub9 uAMm (by decide +kernel) (ub8 uAMm ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWz:Covers 10 6 12 13 0 (1899/128) (7637/512):=
  cover_leaf uAMm uBK5.1 uBK5.2
theorem uDWx:Covers 10 6 12 13 0 (7555/512) (7637/512):= (join uDWy uDWz)
def uAL2:Plan:=⟨(7637/512),(15353/1024),2,12,10,6,12,13,0,103568031,15721458,810079636,10000000000,42780000000000,(5083679012509/489271717093441536),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKL : Valid uAL2 ∧ Priced uAL2 :=
  ub9 uAL2 (by decide +kernel) (ub8 uAL2 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDVt:Covers 10 6 12 13 0 (7637/512) (15353/1024):=
  cover_leaf uAL2 uBKL.1 uBKL.2
def uAL3:Plan:=⟨(15353/1024),(1929/128),2,12,10,6,12,13,0,103406241,15802353,810079636,10000000000,42780000000000,(5080468289959/489271717093441536),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKM : Valid uAL3 ∧ Priced uAL3 :=
  ub9 uAL3 (by decide +kernel) (ub8 uAL3 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDVu:Covers 10 6 12 13 0 (15353/1024) (1929/128):=
  cover_leaf uAL3 uBKM.1 uBKM.2
theorem uDVs:Covers 10 6 12 13 0 (7637/512) (1929/128):= (join uDVt uDVu)
def uAL4:Plan:=⟨(1929/128),(7753/512),2,12,10,6,12,13,0,103254689,15878129,807392802,10000000000,42780000000000,(5077460740519/487648923695972352),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKN : Valid uAL4 ∧ Priced uAL4 :=
  ub9 uAL4 (by decide +kernel) (ub8 uAL4 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDVw:Covers 10 6 12 13 0 (1929/128) (7753/512):=
  cover_leaf uAL4 uBKN.1 uBKN.2
def uAL5:Plan:=⟨(7753/512),(3895/256),2,12,10,6,12,13,0,103103137,15953905,807392802,10000000000,42780000000000,(267076483741/25665732826103808),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKO : Valid uAL5 ∧ Priced uAL5 :=
  ub9 uAL5 (by decide +kernel) (ub8 uAL5 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDVx:Covers 10 6 12 13 0 (7753/512) (3895/256):=
  cover_leaf uAL5 uBKO.1 uBKO.2
theorem uDVv:Covers 10 6 12 13 0 (1929/128) (3895/256):= (join uDVw uDVx)
def uAL6:Plan:=⟨(3895/256),(489/32),2,12,10,6,12,13,0,102963873,16023537,807392802,10000000000,42780000000000,(5071689496999/487648923695972352),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKP : Valid uAL6 ∧ Priced uAL6 :=
  ub9 uAL6 (by decide +kernel) (ub8 uAL6 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDVz:Covers 10 6 12 13 0 (3895/256) (489/32):=
  cover_leaf uAL6 uBKP.1 uBKP.2
def uAL7:Plan:=⟨(489/32),(3929/256),2,12,10,6,12,13,0,102824609,16093169,807392802,10000000000,42780000000000,(5068925802919/487648923695972352),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKQ : Valid uAL7 ∧ Priced uAL7 :=
  ub9 uAL7 (by decide +kernel) (ub8 uAL7 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDV0:Covers 10 6 12 13 0 (489/32) (3929/256):=
  cover_leaf uAL7 uBKQ.1 uBKQ.2
theorem uDVy:Covers 10 6 12 13 0 (3895/256) (3929/256):= (join uDVz uDV0)
def uAL8:Plan:=⟨(3929/256),(15779/1024),2,12,10,6,12,13,0,102695585,16157681,804723732,10000000000,42780000000000,(10112762598929/972073718790488064),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKR : Valid uAL8 ∧ Priced uAL8 :=
  ub9 uAL8 (by decide +kernel) (ub8 uAL8 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDV2:Covers 10 6 12 13 0 (3929/256) (15779/1024):=
  cover_leaf uAL8 uBKR.1 uBKR.2
def uAL9:Plan:=⟨(15779/1024),(7921/512),2,12,10,6,12,13,0,102566561,16222193,804723732,10000000000,42780000000000,(10107750210065/972073718790488064),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKS : Valid uAL9 ∧ Priced uAL9 :=
  ub9 uAL9 (by decide +kernel) (ub8 uAL9 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDV3:Covers 10 6 12 13 0 (15779/1024) (7921/512):=
  cover_leaf uAL9 uBKS.1 uBKS.2
theorem uDV1:Covers 10 6 12 13 0 (3929/256) (7921/512):= (join uDV2 uDV3)
def uAMA:Plan:=⟨(7921/512),(15901/1024),2,12,10,6,12,13,0,102445729,16282609,804723732,10000000000,42780000000000,(10103056068113/972073718790488064),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKT : Valid uAMA ∧ Priced uAMA :=
  ub9 uAMA (by decide +kernel) (ub8 uAMA ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDV5:Covers 10 6 12 13 0 (7921/512) (15901/1024):=
  cover_leaf uAMA uBKT.1 uBKT.2
def uAMB:Plan:=⟨(15901/1024),(1995/128),2,12,10,6,12,13,0,102324897,16343025,804723732,10000000000,42780000000000,(10098361926161/972073718790488064),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKU : Valid uAMB ∧ Priced uAMB :=
  ub9 uAMB (by decide +kernel) (ub8 uAMB ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDV6:Covers 10 6 12 13 0 (15901/1024) (1995/128):=
  cover_leaf uAMB uBKU.1 uBKU.2
theorem uDV4:Covers 10 6 12 13 0 (7921/512) (1995/128):= (join uDV5 uDV6)
def uAMC:Plan:=⟨(1995/128),(8007/512),2,12,10,6,12,13,0,102214305,16398321,802072251,10000000000,42780000000000,(10094065592849/968870836989591552),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKV : Valid uAMC ∧ Priced uAMC :=
  ub9 uAMC (by decide +kernel) (ub8 uAMC ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDV8:Covers 10 6 12 13 0 (1995/128) (8007/512):=
  cover_leaf uAMC uBKV.1 uBKV.2
def uAMD:Plan:=⟨(8007/512),(4017/256),2,12,10,6,12,13,0,102103713,16453617,802072251,10000000000,42780000000000,(10089769259537/968870836989591552),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKW : Valid uAMD ∧ Priced uAMD :=
  ub9 uAMD (by decide +kernel) (ub8 uAMD ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDV9:Covers 10 6 12 13 0 (8007/512) (4017/256):=
  cover_leaf uAMD uBKW.1 uBKW.2
theorem uDV7:Covers 10 6 12 13 0 (1995/128) (4017/256):= (join uDV8 uDV9)
def uAME:Plan:=⟨(4017/256),(16129/1024),1,10,10,6,12,13,0,80525792,16516081,927348421,10000000000,27979473682816,(293010724283/70012461448691712),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private theorem uBKX : Valid uAME ∧ Priced uAME :=
  ub9 uAME (by decide +kernel) (ub8 uAME ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWB:Covers 10 6 12 13 0 (4017/256) (16129/1024):=
  cover_leaf uAME uBKX.1 uBKX.2
def uAMF:Plan:=⟨(16129/1024),(8095/512),1,10,10,6,12,13,0,80463328,16578545,927348421,10000000000,27979473682816,(292918300987/70012461448691712),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private theorem uBKY : Valid uAMF ∧ Priced uAMF :=
  ub9 uAMF (by decide +kernel) (ub8 uAMF ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWC:Covers 10 6 12 13 0 (16129/1024) (8095/512):=
  cover_leaf uAMF uBKY.1 uBKY.2
theorem uDWA:Covers 10 6 12 13 0 (4017/256) (8095/512):= (join uDWB uDWC)
def uAMG:Plan:=⟨(8095/512),(4065/256),1,10,10,6,12,13,0,80391648,16650225,923829069,10000000000,27979473682816,(97604080489/23248919756537856),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private theorem uBKZ : Valid uAMG ∧ Priced uAMG :=
  ub9 uAMG (by decide +kernel) (ub8 uAMG ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWE:Covers 10 6 12 13 0 (8095/512) (4065/256):=
  cover_leaf uAMG uBKZ.1 uBKZ.2
def uAMH:Plan:=⟨(4065/256),(8165/512),1,10,10,6,12,13,0,80319968,16721905,923829069,10000000000,27979473682816,(292706181947/69746759269613568),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private theorem uBKa : Valid uAMH ∧ Priced uAMH :=
  ub9 uAMH (by decide +kernel) (ub8 uAMH ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWF:Covers 10 6 12 13 0 (4065/256) (8165/512):=
  cover_leaf uAMH uBKa.1 uBKa.2
theorem uDWD:Covers 10 6 12 13 0 (8095/512) (8165/512):= (join uDWE uDWF)
def uAMI:Plan:=⟨(8165/512),(8205/512),1,10,10,6,12,13,0,80238049,16803824,920336329,10000000000,27979473682816,(146292486227/34741533114630144),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private theorem uBKb : Valid uAMI ∧ Priced uAMI :=
  ub9 uAMI (by decide +kernel) (ub8 uAMI ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWH:Covers 10 6 12 13 0 (8165/512) (8205/512):=
  cover_leaf uAMI uBKb.1 uBKb.2
def uAMJ:Plan:=⟨(8205/512),(8245/512),1,10,10,6,12,13,0,80156129,16885744,920336329,10000000000,27979473682816,(146231880787/34741533114630144),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private theorem uBKc : Valid uAMJ ∧ Priced uAMJ :=
  ub9 uAMJ (by decide +kernel) (ub8 uAMJ ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWI:Covers 10 6 12 13 0 (8205/512) (8245/512):=
  cover_leaf uAMJ uBKc.1 uBKc.2
theorem uDWG:Covers 10 6 12 13 0 (8165/512) (8245/512):= (join uDWH uDWI)
def uAMK:Plan:=⟨(8245/512),(16579/1024),1,10,10,6,12,13,0,80064993,16976880,916869899,10000000000,27979473682816,(48721485745/11536893254565888),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private theorem uBKd : Valid uAMK ∧ Priced uAMK :=
  ub9 uAMK (by decide +kernel) (ub8 uAMK ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWK:Covers 10 6 12 13 0 (8245/512) (16579/1024):=
  cover_leaf uAMK uBKd.1 uBKd.2
def uAML:Plan:=⟨(16579/1024),(4167/256),1,10,10,6,12,13,0,79973857,17068016,916869899,10000000000,27979473682816,(146097033683/34610679763697664),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private theorem uBKe : Valid uAML ∧ Priced uAML :=
  ub9 uAML (by decide +kernel) (ub8 uAML ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWL:Covers 10 6 12 13 0 (16579/1024) (4167/256):=
  cover_leaf uAML uBKe.1 uBKe.2
theorem uDWJ:Covers 10 6 12 13 0 (8245/512) (4167/256):= (join uDWK uDWL)
def uAMO:Plan:=⟨(4167/256),(8383/512),1,10,10,6,12,13,0,79873505,17168368,913429484,10000000000,27979473682816,(146022792019/34480808446132224),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private theorem uBKh : Valid uAMO ∧ Priced uAMO :=
  ub9 uAMO (by decide +kernel) (ub8 uAMO ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWQ:Covers 10 6 12 13 0 (4167/256) (8383/512):=
  cover_leaf uAMO uBKh.1 uBKh.2
def uAMP:Plan:=⟨(8383/512),(527/32),1,10,10,6,12,13,0,79773153,17268720,913429484,10000000000,27979473682816,(16216505595/3831200938459136),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private theorem uBKi : Valid uAMP ∧ Priced uAMP :=
  ub9 uAMP (by decide +kernel) (ub8 uAMP ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWR:Covers 10 6 12 13 0 (8383/512) (527/32):=
  cover_leaf uAMP uBKi.1 uBKi.2
theorem uDWP:Covers 10 6 12 13 0 (4167/256) (527/32):= (join uDWQ uDWR)
def uAMQ:Plan:=⟨(527/32),(4243/256),1,10,10,6,12,13,0,79662561,17379312,910014791,10000000000,27979473682816,(4655944263895/1099261059249733632),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private theorem uBKj : Valid uAMQ ∧ Priced uAMQ :=
  ub9 uAMQ (by decide +kernel) (ub8 uAMQ ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWT:Covers 10 6 12 13 0 (527/32) (4243/256):=
  cover_leaf uAMQ uBKj.1 uBKj.2
def uAMR:Plan:=⟨(4243/256),(2135/128),1,10,10,6,12,13,0,79551969,17489904,906625534,10000000000,27979473682816,(4653397883095/1095166973882400768),⟨0,0,0,0,0,0,448419225,34493787⟩⟩
private theorem uBKk : Valid uAMR ∧ Priced uAMR :=
  ub9 uAMR (by decide +kernel) (ub8 uAMR ⟨0,0,0,448419225,0⟩ ⟨0,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWU:Covers 10 6 12 13 0 (4243/256) (2135/128):=
  cover_leaf uAMR uBKk.1 uBKk.2
theorem uDWS:Covers 10 6 12 13 0 (527/32) (2135/128):= (join uDWT uDWU)
def uAMS:Plan:=⟨(2135/128),(17209/1024),1,10,10,6,12,13,0,79419873,17622000,906625534,10000000000,27979473682816,(4650356372695/1095166973882400768),⟨0,0,0,0,0,0,448419225,34493787⟩⟩
private theorem uBKl : Valid uAMS ∧ Priced uAMS :=
  ub9 uAMS (by decide +kernel) (ub8 uAMS ⟨0,0,0,448419225,0⟩ ⟨0,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWW:Covers 10 6 12 13 0 (2135/128) (17209/1024):=
  cover_leaf uAMS uBKl.1 uBKl.2
def uAMT:Plan:=⟨(17209/1024),(8669/512),1,10,10,6,12,13,0,79287777,17754096,903261429,10000000000,27979473682816,(663902123185/155871895873388544),⟨0,0,0,0,0,0,448419225,34493787⟩⟩
private theorem uBKm : Valid uAMT ∧ Priced uAMT :=
  ub9 uAMT (by decide +kernel) (ub8 uAMT ⟨0,0,0,448419225,0⟩ ⟨0,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWX:Covers 10 6 12 13 0 (17209/1024) (8669/512):=
  cover_leaf uAMT uBKm.1 uBKm.2
theorem uDWV:Covers 10 6 12 13 0 (2135/128) (8669/512):= (join uDWW uDWX)
def uAMU:Plan:=⟨(8669/512),(8745/512),1,10,10,6,12,13,0,79132130,17909743,899922197,10000000000,27979473682816,(4643731091545/1087069613922975744),⟨0,0,0,0,0,0,448419225,34493787⟩⟩
private theorem uBKn : Valid uAMU ∧ Priced uAMU :=
  ub9 uAMU (by decide +kernel) (ub8 uAMU ⟨0,0,0,448419225,0⟩ ⟨0,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWZ:Covers 10 6 12 13 0 (8669/512) (8745/512):=
  cover_leaf uAMU uBKn.1 uBKn.2
def uAMV:Plan:=⟨(8745/512),(8821/512),1,10,10,6,12,13,0,78976482,18065391,896607563,10000000000,27979473682816,(4640147296345/1083065670121291776),⟨0,0,0,0,0,0,448419225,34493787⟩⟩
private theorem uBKo : Valid uAMV ∧ Priced uAMV :=
  ub9 uAMV (by decide +kernel) (ub8 uAMV ⟨0,0,0,448419225,0⟩ ⟨0,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWa:Covers 10 6 12 13 0 (8745/512) (8821/512):=
  cover_leaf uAMV uBKo.1 uBKo.2
theorem uDWY:Covers 10 6 12 13 0 (8669/512) (8821/512):= (join uDWZ uDWa)
def uAMW:Plan:=⟨(8821/512),(80740271/4194300),0,6,10,6,12,13,0,70887359,20185068,893317258,10000000000,20364210557440,(271092836059/119899012751949824),⟨0,0,0,0,0,0,1265076754,97313596⟩⟩
private theorem uBKp : Valid uAMW ∧ Priced uAMW :=
  ub9 uAMW (by decide +kernel) (ub8 uAMW ⟨0,0,0,1265076748,0⟩ ⟨0,0,0,1265076748,0⟩ (by decide +kernel))
theorem uDWb:Covers 10 6 12 13 0 (8821/512) (80740271/4194300):=
  cover_leaf uAMW uBKp.1 uBKp.2
theorem uBiq:Covers 10 6 12 13 0 (13631473/1048575) (80740271/4194300):= (join (join (join (join uDVp (join uDWM uDWc)) (join uDWf (join uDWi uDWl))) (join (join uDWo (join uDWr uDWu)) (join uDWx (join uDVs uDVv)))) (join (join (join uDVy (join uDV1 uDV4)) (join uDV7 (join uDWA uDWD))) (join (join uDWG (join uDWJ uDWP)) (join (join uDWS uDWV) (join uDWY uDWb)))))
def uAMn:Plan:=⟨(661/50),(341241/25600),2,10,10,8,12,13,0,95241949,13977219,896607563,10000000000,35260000007744,(4070621681333/541532835060645888),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem uBK6 : Valid uAMn ∧ Priced uAMn :=
  ub9 uAMn (by decide +kernel) (ub8 uAMn ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDW1:Covers 10 8 12 13 0 (661/50) (341241/25600):=
  cover_leaf uAMn uBK6.1 uBK6.2
def uAMo:Plan:=⟨(341241/25600),(6881/512),2,10,10,8,12,13,0,95011837,14092275,896607563,10000000000,35260000007744,(4066779961493/541532835060645888),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem uBK7 : Valid uAMo ∧ Priced uAMo :=
  ub9 uAMo (by decide +kernel) (ub8 uAMo ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDW2:Covers 10 8 12 13 0 (341241/25600) (6881/512):=
  cover_leaf uAMo uBK7.1 uBK7.2
theorem uDW0:Covers 10 8 12 13 0 (661/50) (6881/512):= (join uDW1 uDW2)
def uAMs:Plan:=⟨(6881/512),(3467/256),2,10,10,8,12,13,0,94794749,14200819,893317258,10000000000,35260000007744,(4063155677333/539545557383774208),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem uBLB : Valid uAMs ∧ Priced uAMs :=
  ub9 uAMs (by decide +kernel) (ub8 uAMs ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDW8:Covers 10 8 12 13 0 (6881/512) (3467/256):=
  cover_leaf uAMs uBLB.1 uBLB.2
def uAMt:Plan:=⟨(3467/256),(6987/512),2,10,10,8,12,13,0,94577661,14309363,893317258,10000000000,35260000007744,(4059531393173/539545557383774208),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem uBLC : Valid uAMt ∧ Priced uAMt :=
  ub9 uAMt (by decide +kernel) (ub8 uAMt ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDW9:Covers 10 8 12 13 0 (3467/256) (6987/512):=
  cover_leaf uAMt uBLC.1 uBLC.2
theorem uDW7:Covers 10 8 12 13 0 (6881/512) (6987/512):= (join uDW8 uDW9)
def uAMu:Plan:=⟨(6987/512),(14073/1024),2,10,10,8,12,13,0,94374909,14410739,893317258,10000000000,35260000007744,(4056146448533/539545557383774208),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem uBLD : Valid uAMu ∧ Priced uAMu :=
  ub9 uAMu (by decide +kernel) (ub8 uAMu ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDXB:Covers 10 8 12 13 0 (6987/512) (14073/1024):=
  cover_leaf uAMu uBLD.1 uBLD.2
def uAMv:Plan:=⟨(14073/1024),(3543/256),2,10,10,8,12,13,0,94172157,14512115,890051012,10000000000,35260000007744,(2696296784171/358381873904222208),⟨0,0,0,0,37522401,37522401,0,0⟩⟩
private theorem uBLE : Valid uAMv ∧ Priced uAMv :=
  ub9 uAMv (by decide +kernel) (ub8 uAMv ⟨0,0,37522401,0,37522401⟩ ⟨0,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDXC:Covers 10 8 12 13 0 (14073/1024) (3543/256):=
  cover_leaf uAMv uBLE.1 uBLE.2
theorem uDXA:Covers 10 8 12 13 0 (6987/512) (3543/256):= (join uDXB uDXC)
def uAMw:Plan:=⟨(3543/256),(7135/512),2,12,10,8,12,13,0,105786013,14612467,821008208,10000000000,42780000000000,(71521487997/6887116021694464),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLF : Valid uAMw ∧ Priced uAMw :=
  ub9 uAMw (by decide +kernel) (ub8 uAMw ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXE:Covers 10 8 12 13 0 (3543/256) (7135/512):=
  cover_leaf uAMw uBLF.1 uBLF.2
def uAMx:Plan:=⟨(7135/512),(449/32),2,12,10,8,12,13,0,105585311,14712818,821008208,10000000000,42780000000000,(2572698810967/247936176781000704),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLG : Valid uAMx ∧ Priced uAMx :=
  ub9 uAMx (by decide +kernel) (ub8 uAMx ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXF:Covers 10 8 12 13 0 (7135/512) (449/32):=
  cover_leaf uAMx uBLG.1 uBLG.2
theorem uDXD:Covers 10 8 12 13 0 (3543/256) (449/32):= (join uDXE uDXF)
def uAMy:Plan:=⟨(449/32),(113/8),2,12,10,8,12,13,0,105388703,14811122,818248514,10000000000,42780000000000,(2570666375767/247102777099026432),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLH : Valid uAMy ∧ Priced uAMy :=
  ub9 uAMy (by decide +kernel) (ub8 uAMy ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXH:Covers 10 8 12 13 0 (449/32) (113/8):=
  cover_leaf uAMy uBLH.1 uBLH.2
def uAMz:Plan:=⟨(113/8),(455/32),2,12,10,8,12,13,0,105192095,14909426,818248514,10000000000,42780000000000,(2568633940567/247102777099026432),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLI : Valid uAMz ∧ Priced uAMz :=
  ub9 uAMz (by decide +kernel) (ub8 uAMz ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXI:Covers 10 8 12 13 0 (113/8) (455/32):=
  cover_leaf uAMz uBLI.1 uBLI.2
theorem uDXG:Covers 10 8 12 13 0 (449/32) (455/32):= (join uDXH uDXI)
def uAM0:Plan:=⟨(455/32),(14653/1024),2,12,10,8,12,13,0,105001631,15004658,818248514,10000000000,42780000000000,(2566665018967/247102777099026432),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLJ : Valid uAM0 ∧ Priced uAM0 :=
  ub9 uAM0 (by decide +kernel) (ub8 uAM0 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXK:Covers 10 8 12 13 0 (455/32) (14653/1024):=
  cover_leaf uAM0 uBLJ.1 uBLJ.2
def uAM1:Plan:=⟨(14653/1024),(7373/512),2,12,10,8,12,13,0,104811167,15099890,815507311,10000000000,42780000000000,(1137549789475/109455538449809408),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLK : Valid uAM1 ∧ Priced uAM1 :=
  ub9 uAM1 (by decide +kernel) (ub8 uAM1 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXL:Covers 10 8 12 13 0 (14653/1024) (7373/512):=
  cover_leaf uAM1 uBLK.1 uBLK.2
theorem uDXJ:Covers 10 8 12 13 0 (455/32) (7373/512):= (join uDXK uDXL)
def uAM2:Plan:=⟨(7373/512),(14837/1024),2,12,10,8,12,13,0,104624799,15193074,815507311,10000000000,42780000000000,(1136711319843/109455538449809408),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLL : Valid uAM2 ∧ Priced uAM2 :=
  ub9 uAM2 (by decide +kernel) (ub8 uAM2 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXN:Covers 10 8 12 13 0 (7373/512) (14837/1024):=
  cover_leaf uAM2 uBLL.1 uBLL.2
def uAM3:Plan:=⟨(14837/1024),(933/64),2,12,10,8,12,13,0,104438431,15286258,815507311,10000000000,42780000000000,(1135872850211/109455538449809408),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLM : Valid uAM3 ∧ Priced uAM3 :=
  ub9 uAM3 (by decide +kernel) (ub8 uAM3 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXO:Covers 10 8 12 13 0 (14837/1024) (933/64):=
  cover_leaf uAM3 uBLM.1 uBLM.2
theorem uDXM:Covers 10 8 12 13 0 (7373/512) (933/64):= (join uDXN uDXO)
def uAM4:Plan:=⟨(933/64),(15015/1024),2,12,10,8,12,13,0,104260255,15375346,812784412,10000000000,42780000000000,(103188294217/9917279739314176),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLN : Valid uAM4 ∧ Priced uAM4 :=
  ub9 uAM4 (by decide +kernel) (ub8 uAM4 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXQ:Covers 10 8 12 13 0 (933/64) (15015/1024):=
  cover_leaf uAM4 uBLN.1 uBLN.2
def uAM5:Plan:=⟨(15015/1024),(7551/512),2,12,10,8,12,13,0,104082079,15464434,812784412,10000000000,42780000000000,(103115420233/9917279739314176),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLO : Valid uAM5 ∧ Priced uAM5 :=
  ub9 uAM5 (by decide +kernel) (ub8 uAM5 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXR:Covers 10 8 12 13 0 (15015/1024) (7551/512):=
  cover_leaf uAM5 uBLO.1 uBLO.2
theorem uDXP:Covers 10 8 12 13 0 (933/64) (7551/512):= (join uDXQ uDXR)
def uAM6:Plan:=⟨(7551/512),(15203/1024),1,10,10,8,12,13,0,81474015,15567858,945355202,10000000000,27055714296832,(1574403701587/380650282096263168),⟨0,0,0,0,0,0,553488757,42576058⟩⟩
private theorem uBLP : Valid uAM6 ∧ Priced uAM6 :=
  ub9 uAM6 (by decide +kernel) (ub8 uAM6 ⟨0,0,0,553488754,0⟩ ⟨0,0,0,553488754,0⟩ (by decide +kernel))
theorem uDXT:Covers 10 8 12 13 0 (7551/512) (15203/1024):=
  cover_leaf uAM6 uBLP.1 uBLP.2
def uAM7:Plan:=⟨(15203/1024),(1913/128),1,10,10,8,12,13,0,81370591,15671282,945355202,10000000000,27055714296832,(4720698573817/1141950846288789504),⟨0,0,0,0,0,0,553488757,42576058⟩⟩
private theorem uBLQ : Valid uAM7 ∧ Priced uAM7 :=
  ub9 uAM7 (by decide +kernel) (ub8 uAM7 ⟨0,0,0,553488754,0⟩ ⟨0,0,0,553488754,0⟩ (by decide +kernel))
theorem uDXU:Covers 10 8 12 13 0 (15203/1024) (1913/128):=
  cover_leaf uAM7 uBLQ.1 uBLQ.2
theorem uDXS:Covers 10 8 12 13 0 (7551/512) (1913/128):= (join uDXT uDXU)
def uAM8:Plan:=⟨(1913/128),(7713/512),1,10,10,8,12,13,0,81245664,15796209,941698119,10000000000,27055714296832,(23125802261/5576143323267072),⟨0,0,0,0,0,0,553488757,42576058⟩⟩
private theorem uBLR : Valid uAM8 ∧ Priced uAM8 :=
  ub9 uAM8 (by decide +kernel) (ub8 uAM8 ⟨0,0,0,553488754,0⟩ ⟨0,0,0,553488754,0⟩ (by decide +kernel))
theorem uDXW:Covers 10 8 12 13 0 (1913/128) (7713/512):=
  cover_leaf uAM8 uBLR.1 uBLR.2
def uAM9:Plan:=⟨(7713/512),(3887/256),1,10,10,8,12,13,0,81120736,15921137,938069221,10000000000,27055714296832,(1178657180719/283287418986037248),⟨0,0,0,0,0,0,553488757,42576058⟩⟩
private theorem uBLS : Valid uAM9 ∧ Priced uAM9 :=
  ub9 uAM9 (by decide +kernel) (ub8 uAM9 ⟨0,0,0,553488754,0⟩ ⟨0,0,0,553488754,0⟩ (by decide +kernel))
theorem uDXX:Covers 10 8 12 13 0 (7713/512) (3887/256):=
  cover_leaf uAM9 uBLS.1 uBLS.2
theorem uDXV:Covers 10 8 12 13 0 (1913/128) (3887/256):= (join uDXW uDXX)
def uAMp:Plan:=⟨(3887/256),(15693/1024),1,10,10,8,12,13,0,80972256,16069617,934468185,10000000000,27055714296832,(392585135333/94066647509237760),⟨0,0,0,0,0,0,553488757,42576058⟩⟩
private theorem uBK8 : Valid uAMp ∧ Priced uAMp :=
  ub9 uAMp (by decide +kernel) (ub8 uAMp ⟨0,0,0,553488754,0⟩ ⟨0,0,0,553488754,0⟩ (by decide +kernel))
theorem uDW4:Covers 10 8 12 13 0 (3887/256) (15693/1024):=
  cover_leaf uAMp uBK8.1 uBK8.2
def uAMq:Plan:=⟨(15693/1024),(7919/512),1,10,10,8,12,13,0,80823776,16218097,934468185,10000000000,27055714296832,(1176853631279/282199942527713280),⟨0,0,0,0,0,0,553488757,42576058⟩⟩
private theorem uBK9 : Valid uAMq ∧ Priced uAMq :=
  ub9 uAMq (by decide +kernel) (ub8 uAMq ⟨0,0,0,553488754,0⟩ ⟨0,0,0,553488754,0⟩ (by decide +kernel))
theorem uDW5:Covers 10 8 12 13 0 (15693/1024) (7919/512):=
  cover_leaf uAMq uBK9.1 uBK9.2
theorem uDW3:Covers 10 8 12 13 0 (3887/256) (7919/512):= (join uDW4 uDW5)
def uAMr:Plan:=⟨(7919/512),(45088721/2796200),0,6,10,8,12,13,0,70887359,16908271,983551404,10000000000,19234285723648,(271092836059/132010034816090112),⟨0,0,0,0,0,0,1214451058,93419312⟩⟩
private theorem uBLA : Valid uAMr ∧ Priced uAMr :=
  ub9 uAMr (by decide +kernel) (ub8 uAMr ⟨0,0,0,1214451056,0⟩ ⟨0,0,0,1214451056,0⟩ (by decide +kernel))
theorem uDW6:Covers 10 8 12 13 0 (7919/512) (45088721/2796200):=
  cover_leaf uAMr uBLA.1 uBLA.2
theorem uBir:Covers 10 8 12 13 0 (661/50) (45088721/2796200):= (join (join (join uDW0 (join uDW7 uDXA)) (join uDXD (join uDXG uDXJ))) (join (join uDXM (join uDXP uDXS)) (join uDXV (join uDW3 uDW6))))
def uANA:Plan:=⟨(701/50),(141/10),2,10,12,12,13,14,0,93626571,14784908,886808565,10000000000,35260000002560,(224197059877/29756357691310080),⟨0,0,0,0,38773148,38773148,0,0⟩⟩
private theorem uBLT : Valid uANA ∧ Priced uANA :=
  ub9 uANA (by decide +kernel) (ub8 uANA ⟨0,0,38773148,0,38773148⟩ ⟨0,0,38773148,0,38773148⟩ (by decide +kernel))
theorem uDXY:Covers 12 12 13 14 0 (701/50) (141/10):=
  cover_leaf uANA uBLT.1 uBLT.2
theorem uBis:Covers 12 12 13 14 0 (701/50) (141/10):= uDXY
def uANB:Plan:=⟨(141/10),(36333/2560),2,12,12,12,13,14,0,105246981,14881983,818248514,10000000000,42780000000000,(160575082787/15443923568689152),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLU : Valid uANB ∧ Priced uANB :=
  ub9 uANB (by decide +kernel) (ub8 uANB ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXa:Covers 12 12 13 14 0 (141/10) (36333/2560):=
  cover_leaf uANB uBLU.1 uBLU.2
def uANC:Plan:=⟨(36333/2560),(3657/256),2,12,12,12,13,14,0,105052831,14979058,818248514,10000000000,42780000000000,(855731432989/82367592366342144),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLV : Valid uANC ∧ Priced uANC :=
  ub9 uANC (by decide +kernel) (ub8 uANC ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXb:Covers 12 12 13 14 0 (36333/2560) (3657/256):=
  cover_leaf uANC uBLV.1 uBLV.2
theorem uDXZ:Covers 12 12 13 14 0 (141/10) (3657/256):= (join uDXa uDXb)
def uAND:Plan:=⟨(3657/256),(14721/1024),2,12,12,12,13,14,0,104862367,15074290,815507311,10000000000,42780000000000,(855075125789/82091653837357056),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLW : Valid uAND ∧ Priced uAND :=
  ub9 uAND (by decide +kernel) (ub8 uAND ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXd:Covers 12 12 13 14 0 (3657/256) (14721/1024):=
  cover_leaf uAND uBLW.1 uBLW.2
def uANE:Plan:=⟨(14721/1024),(7407/512),2,12,12,12,13,14,0,104671903,15169522,815507311,10000000000,42780000000000,(1136923240739/109455538449809408),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLX : Valid uANE ∧ Priced uANE :=
  ub9 uANE (by decide +kernel) (ub8 uANE ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXe:Covers 12 12 13 14 0 (14721/1024) (7407/512):=
  cover_leaf uANE uBLX.1 uBLX.2
theorem uDXc:Covers 12 12 13 14 0 (3657/256) (7407/512):= (join uDXd uDXe)
def uANF:Plan:=⟨(7407/512),(1863/128),2,12,12,12,13,14,0,104487583,15261682,815507311,10000000000,42780000000000,(1136093985059/109455538449809408),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLY : Valid uANF ∧ Priced uANF :=
  ub9 uANF (by decide +kernel) (ub8 uANF ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXg:Covers 12 12 13 14 0 (7407/512) (1863/128):=
  cover_leaf uANF uBLY.1 uBLY.2
def uANG:Plan:=⟨(1863/128),(7497/512),2,12,12,12,13,14,0,104303263,15353842,812784412,10000000000,42780000000000,(103205884489/9917279739314176),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLZ : Valid uANG ∧ Priced uANG :=
  ub9 uANG (by decide +kernel) (ub8 uANG ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXh:Covers 12 12 13 14 0 (1863/128) (7497/512):=
  cover_leaf uANG uBLZ.1 uBLZ.2
theorem uDXf:Covers 12 12 13 14 0 (7407/512) (7497/512):= (join uDXg uDXh)
def uANH:Plan:=⟨(7497/512),(1885/128),2,12,12,12,13,14,0,104127135,15441906,812784412,10000000000,42780000000000,(3326898327/319912249655296),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLa : Valid uANH ∧ Priced uANH :=
  ub9 uANH (by decide +kernel) (ub8 uANH ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXj:Covers 12 12 13 14 0 (7497/512) (1885/128):=
  cover_leaf uANH uBLa.1 uBLa.2
def uANI:Plan:=⟨(1885/128),(7583/512),2,12,12,12,13,14,0,103951007,15529970,812784412,10000000000,42780000000000,(103061811785/9917279739314176),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLb : Valid uANI ∧ Priced uANI :=
  ub9 uANI (by decide +kernel) (ub8 uANI ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXk:Covers 12 12 13 14 0 (1885/128) (7583/512):=
  cover_leaf uANI uBLb.1 uBLb.2
theorem uDXi:Covers 12 12 13 14 0 (7497/512) (7583/512):= (join uDXj uDXk)
def uANJ:Plan:=⟨(7583/512),(15251/1024),1,10,12,12,13,14,0,81424863,15617010,945355202,10000000000,27725769230848,(524668558961/126883427365421056),⟨2625868056,238715278,238715278,0,0,352897970,0,25206998⟩⟩
private theorem uBLc : Valid uANJ ∧ Priced uANJ :=
  ub9 uANJ (by decide +kernel) (ub8 uANJ ⟨0,0,352897970,0,0⟩ ⟨238715278,0,352897970,0,0⟩ (by decide +kernel))
theorem uDXm:Covers 12 12 13 14 0 (7583/512) (15251/1024):=
  cover_leaf uANJ uBLc.1 uBLc.2
def uANK:Plan:=⟨(15251/1024),(1917/128),1,10,12,12,13,14,0,81337823,15704050,945355202,10000000000,27725769230848,(4719902524409/1141950846288789504),⟨2625868056,238715278,238715278,0,0,352897970,0,25206998⟩⟩
private theorem uBLd : Valid uANK ∧ Priced uANK :=
  ub9 uANK (by decide +kernel) (ub8 uANK ⟨0,0,352897970,0,0⟩ ⟨238715278,0,352897970,0,0⟩ (by decide +kernel))
theorem uDXn:Covers 12 12 13 14 0 (15251/1024) (1917/128):=
  cover_leaf uANK uBLd.1 uBLd.2
theorem uDXl:Covers 12 12 13 14 0 (7583/512) (1917/128):= (join uDXm uDXn)
def uANL:Plan:=⟨(1917/128),(965/64),1,10,12,12,13,14,0,81231328,15810545,941698119,10000000000,27725769230848,(1179328847407/284383309486620672),⟨2625868056,238715278,238715278,0,0,352897970,0,25206998⟩⟩
private theorem uBLe : Valid uANL ∧ Priced uANL :=
  ub9 uANL (by decide +kernel) (ub8 uANL ⟨0,0,352897970,0,0⟩ ⟨238715278,0,352897970,0,0⟩ (by decide +kernel))
theorem uDXp:Covers 12 12 13 14 0 (1917/128) (965/64):=
  cover_leaf uANL uBLe.1 uBLe.2
def uANM:Plan:=⟨(965/64),(1943/128),1,10,12,12,13,14,0,81124832,15917041,938069221,10000000000,27725769230848,(1178682057263/283287418986037248),⟨2625868056,238715278,238715278,0,0,352897970,0,25206998⟩⟩
private theorem uBLf : Valid uANM ∧ Priced uANM :=
  ub9 uANM (by decide +kernel) (ub8 uANM ⟨0,0,352897970,0,0⟩ ⟨238715278,0,352897970,0,0⟩ (by decide +kernel))
theorem uDXq:Covers 12 12 13 14 0 (965/64) (1943/128):=
  cover_leaf uANM uBLf.1 uBLf.2
theorem uDXo:Covers 12 12 13 14 0 (1917/128) (1943/128):= (join uDXp uDXq)
def uANN:Plan:=⟨(1943/128),(15667/1024),1,10,12,12,13,14,0,80998880,16042993,938069221,10000000000,27725769230848,(1177917103535/283287418986037248),⟨2625868056,238715278,238715278,0,0,352897970,0,25206998⟩⟩
private theorem uBLg : Valid uANN ∧ Priced uANN :=
  ub9 uANN (by decide +kernel) (ub8 uANN ⟨0,0,352897970,0,0⟩ ⟨238715278,0,352897970,0,0⟩ (by decide +kernel))
theorem uDXs:Covers 12 12 13 14 0 (1943/128) (15667/1024):=
  cover_leaf uANN uBLg.1 uBLg.2
def uANO:Plan:=⟨(15667/1024),(7895/512),1,10,12,12,13,14,0,80872928,16168945,934468185,10000000000,27725769230848,(1177152149807/282199942527713280),⟨2625868056,238715278,238715278,0,0,352897970,0,25206998⟩⟩
private theorem uBLh : Valid uANO ∧ Priced uANO :=
  ub9 uANO (by decide +kernel) (ub8 uANO ⟨0,0,352897970,0,0⟩ ⟨238715278,0,352897970,0,0⟩ (by decide +kernel))
theorem uDXt:Covers 12 12 13 14 0 (15667/1024) (7895/512):=
  cover_leaf uANO uBLh.1 uBLh.2
theorem uDXr:Covers 12 12 13 14 0 (1943/128) (7895/512):= (join uDXs uDXt)
def uANP:Plan:=⟨(7895/512),(15935/1024),1,10,12,12,13,14,0,80724448,16317425,930894690,10000000000,27725769230848,(293304660667/70280195793223680),⟨2625868056,238715278,238715278,0,0,352897970,0,25206998⟩⟩
private theorem uBLi : Valid uANP ∧ Priced uANP :=
  ub9 uANP (by decide +kernel) (ub8 uANP ⟨0,0,352897970,0,0⟩ ⟨238715278,0,352897970,0,0⟩ (by decide +kernel))
theorem uDXv:Covers 12 12 13 14 0 (7895/512) (15935/1024):=
  cover_leaf uANP uBLi.1 uBLi.2
def uANQ:Plan:=⟨(15935/1024),(1005/64),1,10,12,12,13,14,0,80575968,16465905,927348421,10000000000,27725769230848,(97694988649/23337487149563904),⟨2625868056,238715278,238715278,0,0,352897970,0,25206998⟩⟩
private theorem uBLj : Valid uANQ ∧ Priced uANQ :=
  ub9 uANQ (by decide +kernel) (ub8 uANQ ⟨0,0,352897970,0,0⟩ ⟨238715278,0,352897970,0,0⟩ (by decide +kernel))
theorem uDXw:Covers 12 12 13 14 0 (15935/1024) (1005/64):=
  cover_leaf uANQ uBLj.1 uBLj.2
theorem uDXu:Covers 12 12 13 14 0 (7895/512) (1005/64):= (join uDXv uDXw)
def uANR:Plan:=⟨(1005/64),(47185871/2796200),0,6,12,12,13,14,0,70887359,17694702,960272062,10000000000,19648461543424,(271092836059/128885534423515136),⟨1241319444,112847222,112847222,0,0,995592949,0,71113782⟩⟩
private theorem uBLk : Valid uANR ∧ Priced uANR :=
  ub9 uANR (by decide +kernel) (ub8 uANR ⟨0,0,995592948,0,0⟩ ⟨112847222,0,995592948,0,0⟩ (by decide +kernel))
theorem uDXx:Covers 12 12 13 14 0 (1005/64) (47185871/2796200):=
  cover_leaf uANR uBLk.1 uBLk.2
theorem uBit:Covers 12 12 13 14 0 (141/10) (47185871/2796200):= (join (join (join uDXZ uDXc) (join uDXf uDXi)) (join (join uDXl uDXo) (join uDXr (join uDXu uDXx))))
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
def uAH8:Plan:=⟨(8388598/1048575),(2165307119/268435200),2,10,6,6,7,8,0,106279925,8458231,971772335,10000000000,34392857146368,(2192357661737/293465418608148480),⟨2374751984,425347222,673363095,0,0,4280396469,0,31001984⟩⟩
private theorem uBGR : Valid uAH8 ∧ Priced uAH8 :=
  ub9 uAH8 (by decide +kernel) (ub8 uAH8 ⟨0,0,248015872,0,0⟩ ⟨673363094,0,0,0,0⟩ (by decide +kernel))
theorem uDQJ:Covers 6 6 7 8 0 (8388598/1048575) (2165307119/268435200):=
  cover_leaf uAH8 uBGR.1 uBGR.2
def uAH9:Plan:=⟨(2165307119/268435200),(1041/128),2,10,6,6,7,8,0,106140659,8527864,971772335,10000000000,34392857146944,(8763558147893/1173861674432593920),⟨248015873,0,248015873,0,0,248015873,0,31001984⟩⟩
private theorem uBGS : Valid uAH9 ∧ Priced uAH9 :=
  ub9 uAH9 (by decide +kernel) (ub8 uAH9 ⟨0,0,248015872,0,0⟩ ⟨248015872,0,0,0,0⟩ (by decide +kernel))
theorem uDQK:Covers 6 6 7 8 0 (2165307119/268435200) (1041/128):=
  cover_leaf uAH9 uBGS.1 uBGS.2
theorem uDQI:Covers 6 6 7 8 0 (8388598/1048575) (1041/128):= (join uDQJ uDQK)
def uAIA:Plan:=⟨(1041/128),(4199/512),2,10,6,6,7,8,0,105997299,8599544,971772335,10000000000,34392857146944,(973057001677/130429074936954880),⟨248015873,0,248015873,0,0,248015873,0,31001984⟩⟩
private theorem uBGT : Valid uAIA ∧ Priced uAIA :=
  ub9 uAIA (by decide +kernel) (ub8 uAIA ⟨0,0,248015872,0,0⟩ ⟨248015872,0,0,0,0⟩ (by decide +kernel))
theorem uDQM:Covers 6 6 7 8 0 (1041/128) (4199/512):=
  cover_leaf uAIA uBGT.1 uBGT.2
def uAIB:Plan:=⟨(4199/512),(2117/256),2,10,6,6,7,8,0,105853939,8671224,967908426,10000000000,34392857146944,(2182550208469/292298557161996288),⟨248015873,0,248015873,0,0,248015873,0,31001984⟩⟩
private theorem uBGU : Valid uAIB ∧ Priced uAIB :=
  ub9 uAIB (by decide +kernel) (ub8 uAIB ⟨0,0,248015872,0,0⟩ ⟨248015872,0,0,0,0⟩ (by decide +kernel))
theorem uDQN:Covers 6 6 7 8 0 (4199/512) (2117/256):=
  cover_leaf uAIB uBGU.1 uBGU.2
theorem uDQL:Covers 6 6 7 8 0 (1041/128) (2117/256):= (join uDQM uDQN)
def uAIC:Plan:=⟨(2117/256),(4271/512),2,10,6,6,7,8,0,105702387,8747000,967908426,10000000000,34392857146944,(726994513223/97432852387332096),⟨248015873,0,248015873,0,0,248015873,0,31001984⟩⟩
private theorem uBGV : Valid uAIC ∧ Priced uAIC :=
  ub9 uAIC (by decide +kernel) (ub8 uAIC ⟨0,0,248015872,0,0⟩ ⟨248015872,0,0,0,0⟩ (by decide +kernel))
theorem uDQP:Covers 6 6 7 8 0 (2117/256) (4271/512):=
  cover_leaf uAIC uBGV.1 uBGV.2
def uAID:Plan:=⟨(4271/512),(1077/128),2,10,6,6,7,8,0,105550835,8822776,967908426,10000000000,34392857146944,(2179416870869/292298557161996288),⟨248015873,0,248015873,0,0,248015873,0,31001984⟩⟩
private theorem uBGW : Valid uAID ∧ Priced uAID :=
  ub9 uAID (by decide +kernel) (ub8 uAID ⟨0,0,248015872,0,0⟩ ⟨248015872,0,0,0,0⟩ (by decide +kernel))
theorem uDQQ:Covers 6 6 7 8 0 (4271/512) (1077/128):=
  cover_leaf uAID uBGW.1 uBGW.2
theorem uDQO:Covers 6 6 7 8 0 (2117/256) (1077/128):= (join uDQP uDQQ)
def uAIE:Plan:=⟨(1077/128),(8693/1024),2,10,6,6,7,8,0,105393139,8901624,967908426,10000000000,34392857146368,(2177786688469/292298557161996288),⟨0,0,0,0,0,248015873,0,31001984⟩⟩
private theorem uBGX : Valid uAIE ∧ Priced uAIE :=
  ub9 uAIE (by decide +kernel) (ub8 uAIE ⟨0,0,248015872,0,0⟩ ⟨0,0,248015872,0,0⟩ (by decide +kernel))
theorem uDQS:Covers 6 6 7 8 0 (1077/128) (8693/1024):=
  cover_leaf uAIE uBGX.1 uBGX.2
def uAIF:Plan:=⟨(8693/1024),(4385/512),2,10,6,6,7,8,0,105235443,8980472,964075123,10000000000,34392857146368,(241795167341/32348993157595136),⟨0,0,0,0,0,248015873,0,31001984⟩⟩
private theorem uBGY : Valid uAIF ∧ Priced uAIF :=
  ub9 uAIF (by decide +kernel) (ub8 uAIF ⟨0,0,248015872,0,0⟩ ⟨0,0,248015872,0,0⟩ (by decide +kernel))
theorem uDQT:Covers 6 6 7 8 0 (8693/1024) (4385/512):=
  cover_leaf uAIF uBGY.1 uBGY.2
theorem uDQR:Covers 6 6 7 8 0 (1077/128) (4385/512):= (join uDQS uDQT)
def uAIG:Plan:=⟨(4385/512),(4427/512),2,10,6,6,7,8,0,105063411,9066488,964075123,10000000000,34392857146368,(724792708423/97046979472785408),⟨0,0,0,0,0,248015873,0,31001984⟩⟩
private theorem uBGZ : Valid uAIG ∧ Priced uAIG :=
  ub9 uAIG (by decide +kernel) (ub8 uAIG ⟨0,0,248015872,0,0⟩ ⟨0,0,248015872,0,0⟩ (by decide +kernel))
theorem uDQV:Covers 6 6 7 8 0 (4385/512) (4427/512):=
  cover_leaf uAIG uBGZ.1 uBGZ.2
def uAIH:Plan:=⟨(4427/512),(4469/512),2,10,6,6,7,8,0,104891379,9152504,964075123,10000000000,34392857146368,(5985123263/802041152667648),⟨0,0,0,0,0,248015873,0,31001984⟩⟩
private theorem uBGa : Valid uAIH ∧ Priced uAIH :=
  ub9 uAIH (by decide +kernel) (ub8 uAIH ⟨0,0,248015872,0,0⟩ ⟨0,0,248015872,0,0⟩ (by decide +kernel))
theorem uDQW:Covers 6 6 7 8 0 (4427/512) (4469/512):=
  cover_leaf uAIH uBGa.1 uBGa.2
theorem uDQU:Covers 6 6 7 8 0 (4385/512) (4469/512):= (join uDQV uDQW)
def uAII:Plan:=⟨(4469/512),(89/10),2,9,6,6,7,8,0,98624471,9332318,1003830830,10000000000,31144285722624,(952378672097/151573379961323520),⟨0,0,0,0,0,198412698,0,24801587⟩⟩
private theorem uBGb : Valid uAII ∧ Priced uAII :=
  ub9 uAII (by decide +kernel) (ub8 uAII ⟨0,0,198412696,0,0⟩ ⟨0,0,198412696,0,0⟩ (by decide +kernel))
theorem uDQX:Covers 6 6 7 8 0 (4469/512) (89/10):=
  cover_leaf uAII uBGb.1 uBGb.2
theorem cover0:Covers 6 6 7 8 0 (8388598/1048575) (89/10):= (join (join uDQI (join uDQL uDQO)) (join uDQR (join uDQU uDQX)))
def uAJN:Plan:=⟨(11534323/1048575),(5956954063/536870400),2,10,8,4,10,11,0,99927035,11634676,927348421,10000000000,35250333330624,(1049590464487/140024922897383424),⟨38194444,0,6365741,0,26304714,4619145821,0,578704⟩⟩
private theorem uBHg : Valid uAJN ∧ Priced uAJN :=
  ub9 uAJN (by decide +kernel) (ub8 uAJN ⟨0,0,32670458,0,26304714⟩ ⟨6365741,0,26304717,0,26304714⟩ (by decide +kernel))
theorem uDR5:Covers 8 4 10 11 0 (11534323/1048575) (5956954063/536870400):=
  cover_leaf uAJN uBHg.1 uBHg.2
def uAJO:Plan:=⟨(5956954063/536870400),(2865/256),2,10,8,4,10,11,0,99726329,11735029,927348421,10000000000,35250333330624,(1048656178057/140024922897383424),⟨38194444,0,6365741,0,26304714,32670455,0,578704⟩⟩
private theorem uBHh : Valid uAJO ∧ Priced uAJO :=
  ub9 uAJO (by decide +kernel) (ub8 uAJO ⟨0,0,32670455,0,26304711⟩ ⟨6365741,0,26304717,0,26304714⟩ (by decide +kernel))
theorem uDR6:Covers 8 4 10 11 0 (5956954063/536870400) (2865/256):=
  cover_leaf uAJO uBHh.1 uBHh.2
theorem uDR4:Covers 8 4 10 11 0 (11534323/1048575) (2865/256):= (join uDR5 uDR6)
def uAJP:Plan:=⟨(2865/256),(2891/256),2,10,8,4,10,11,0,99513337,11841525,923829069,10000000000,35250333330624,(1045327450463/139493518539227136),⟨38194444,0,6365741,0,26304714,32670455,0,578704⟩⟩
private theorem uBHi : Valid uAJP ∧ Priced uAJP :=
  ub9 uAJP (by decide +kernel) (ub8 uAJP ⟨0,0,32670455,0,26304711⟩ ⟨6365741,0,26304717,0,26304714⟩ (by decide +kernel))
theorem uDR8:Covers 8 4 10 11 0 (2865/256) (2891/256):=
  cover_leaf uAJP uBHi.1 uBHi.2
def uAJQ:Plan:=⟨(2891/256),(2917/256),2,10,8,4,10,11,0,99300345,11948021,923829069,10000000000,35250333330624,(38679867405/5166426612563968),⟨38194444,0,6365741,0,26304714,32670455,0,578704⟩⟩
private theorem uBHj : Valid uAJQ ∧ Priced uAJQ :=
  ub9 uAJQ (by decide +kernel) (ub8 uAJQ ⟨0,0,32670455,0,26304711⟩ ⟨6365741,0,26304717,0,26304714⟩ (by decide +kernel))
theorem uDR9:Covers 8 4 10 11 0 (2891/256) (2917/256):=
  cover_leaf uAJQ uBHj.1 uBHj.2
theorem uDR7:Covers 8 4 10 11 0 (2865/256) (2917/256):= (join uDR8 uDR9)
def uAJR:Plan:=⟨(2917/256),(2877/250),2,10,8,4,10,11,0,99062383,12067002,920336329,10000000000,35250333330624,(1043271551177/138966132458520576),⟨38194444,0,6365741,0,26304714,32670455,0,578704⟩⟩
private theorem uBHk : Valid uAJR ∧ Priced uAJR :=
  ub9 uAJR (by decide +kernel) (ub8 uAJR ⟨0,0,32670455,0,26304711⟩ ⟨6365741,0,26304717,0,26304714⟩ (by decide +kernel))
theorem uDSA:Covers 8 4 10 11 0 (2917/256) (2877/250):=
  cover_leaf uAJR uBHk.1 uBHk.2
theorem cover1:Covers 8 4 10 11 0 (11534323/1048575) (2877/250):= (join uDR4 (join uDR7 uDSA))
def uAJg:Plan:=⟨(10485748/1048575),(2723149019/268435200),1,10,8,8,9,10,1,86404572,10637301,1065334737,10000000000,25313333333056,(819508489673/214480211939426304),⟨5358796296,570023148,1938657407,0,1102430556,1484166613,0,66550926⟩⟩
private theorem uBHz : Valid uAJg ∧ Priced uAJg :=
  ub9 uAJg (by decide +kernel) (ub8 uAJg ⟨0,0,1484166613,0,818657353⟩ ⟨1938657407,0,399305557,0,1102430556⟩ (by decide +kernel))
theorem uDSS:Covers 8 8 9 10 1 (10485748/1048575) (2723149019/268435200):=
  cover_leaf uAJg uBHz.1 uBHz.2
def uAJh:Plan:=⟨(2723149019/268435200),(1317/128),2,8,8,8,9,10,1,89804119,10788854,1029298017,10000000000,28570000000000,(6514427319055/1243350371489808384),⟨2083333333,260416667,520833333,0,441984954,441984954,0,0⟩⟩
private theorem uBH0 : Valid uAJh ∧ Priced uAJh :=
  ub9 uAJh (by decide +kernel) (ub8 uAJh ⟨0,0,441984954,0,441984954⟩ ⟨520833333,0,181568288,0,441984954⟩ (by decide +kernel))
theorem uDST:Covers 8 8 9 10 1 (2723149019/268435200) (1317/128):=
  cover_leaf uAJh uBH0.1 uBH0.2
theorem uDSR:Covers 8 8 9 10 1 (10485748/1048575) (1317/128):= (join uDSS uDST)
def uAJt:Plan:=⟨(1317/128),(10623/1024),2,8,8,8,9,10,1,89625943,10877942,1029298017,10000000000,28098571505664,(591739468685/113031851953618944),⟨223214286,0,223214286,0,148809524,265273644,0,18601190⟩⟩
private theorem uBIC : Valid uAJt ∧ Priced uAJt :=
  ub9 uAJt (by decide +kernel) (ub8 uAJt ⟨0,0,265273644,0,79261744⟩ ⟨223214286,0,111607138,0,148809524⟩ (by decide +kernel))
theorem uDSl:Covers 8 8 9 10 1 (1317/128) (10623/1024):=
  cover_leaf uAJt uBIC.1 uBIC.2
def uAJu:Plan:=⟨(10623/1024),(5355/512),2,8,8,8,9,10,1,89447767,10967030,1024964127,10000000000,28098571505664,(6503840992015/1238115207666991104),⟨223214286,0,223214286,0,148809524,265273644,0,18601190⟩⟩
private theorem uBID : Valid uAJu ∧ Priced uAJu :=
  ub9 uAJu (by decide +kernel) (ub8 uAJu ⟨0,0,265273644,0,79261744⟩ ⟨223214286,0,111607138,0,148809524⟩ (by decide +kernel))
theorem uDSm:Covers 8 8 9 10 1 (10623/1024) (5355/512):=
  cover_leaf uAJu uBID.1 uBID.2
theorem uDSk:Covers 8 8 9 10 1 (1317/128) (5355/512):= (join uDSl uDSm)
def uAJv:Plan:=⟨(5355/512),(10791/1024),2,8,8,8,9,10,1,89281879,11049974,1024964127,10000000000,28098571574784,(6498912874255/1238115207666991104),⟨0,0,0,0,79261739,265273644,0,18601190⟩⟩
private theorem uBIE : Valid uAJv ∧ Priced uAJv :=
  ub9 uAJv (by decide +kernel) (ub8 uAJv ⟨0,0,265273639,0,79261739⟩ ⟨0,0,265273639,0,79261739⟩ (by decide +kernel))
theorem uDSo:Covers 8 8 9 10 1 (5355/512) (10791/1024):=
  cover_leaf uAJv uBIE.1 uBIE.2
def uAJw:Plan:=⟨(10791/1024),(1359/128),2,8,8,8,9,10,1,89115991,11132918,1024964127,10000000000,28098571574784,(1619771105339/309528801916747776),⟨0,0,0,0,79261739,265273644,0,18601190⟩⟩
private theorem uBIF : Valid uAJw ∧ Priced uAJw :=
  ub9 uAJw (by decide +kernel) (ub8 uAJw ⟨0,0,265273639,0,79261739⟩ ⟨0,0,265273639,0,79261739⟩ (by decide +kernel))
theorem uDSp:Covers 8 8 9 10 1 (10791/1024) (1359/128):=
  cover_leaf uAJw uBIF.1 uBIF.2
theorem uDSn:Covers 8 8 9 10 1 (5355/512) (1359/128):= (join uDSo uDSp)
def uAJx:Plan:=⟨(1359/128),(10955/1024),2,10,8,8,9,10,1,100760567,11217910,934468185,10000000000,35203827160320,(4713745261/629910585999360),⟨2859653635,408521948,408521948,0,0,18218450,0,1821845⟩⟩
private theorem uBIG : Valid uAJx ∧ Priced uAJx :=
  ub9 uAJx (by decide +kernel) (ub8 uAJx ⟨0,0,18218450,0,0⟩ ⟨408521948,0,18218450,0,0⟩ (by decide +kernel))
theorem uDSr:Covers 8 8 9 10 1 (1359/128) (10955/1024):=
  cover_leaf uAJx uBIG.1 uBIG.2
def uAJy:Plan:=⟨(10955/1024),(5519/512),2,10,8,8,9,10,1,100590583,11302902,930894690,10000000000,35203827160320,(1052679280427/140560391586447360),⟨2859653635,408521948,408521948,0,0,18218450,0,1821845⟩⟩
private theorem uBIH : Valid uAJy ∧ Priced uAJy :=
  ub9 uAJy (by decide +kernel) (ub8 uAJy ⟨0,0,18218450,0,0⟩ ⟨408521948,0,18218450,0,0⟩ (by decide +kernel))
theorem uDSs:Covers 8 8 9 10 1 (10955/1024) (5519/512):=
  cover_leaf uAJy uBIH.1 uBIH.2
theorem uDSq:Covers 8 8 9 10 1 (1359/128) (5519/512):= (join uDSr uDSs)
def uAJz:Plan:=⟨(5519/512),(1391/128),2,10,8,8,9,10,1,100406263,11395062,930894690,10000000000,35203827160320,(1051821270827/140560391586447360),⟨2859653635,408521948,408521948,0,0,18218450,0,1821845⟩⟩
private theorem uBII : Valid uAJz ∧ Priced uAJz :=
  ub9 uAJz (by decide +kernel) (ub8 uAJz ⟨0,0,18218450,0,0⟩ ⟨408521948,0,18218450,0,0⟩ (by decide +kernel))
theorem uDSu:Covers 8 8 9 10 1 (5519/512) (1391/128):=
  cover_leaf uAJz uBII.1 uBII.2
def uAJ0:Plan:=⟨(1391/128),(5609/512),2,10,8,8,9,10,1,100221943,11487222,930894690,10000000000,35203827160320,(95542114657/12778217416949760),⟨0,0,0,0,0,18218450,0,1821845⟩⟩
private theorem uBIJ : Valid uAJ0 ∧ Priced uAJ0 :=
  ub9 uAJ0 (by decide +kernel) (ub8 uAJ0 ⟨0,0,18218450,0,0⟩ ⟨0,0,18218450,0,0⟩ (by decide +kernel))
theorem uDSv:Covers 8 8 9 10 1 (1391/128) (5609/512):=
  cover_leaf uAJ0 uBIJ.1 uBIJ.2
theorem uDSt:Covers 8 8 9 10 1 (5519/512) (5609/512):= (join uDSu uDSv)
def uAJ1:Plan:=⟨(5609/512),(5657/512),2,10,8,8,9,10,1,100025337,11585525,927348421,10000000000,35203827160320,(350016020099/46674974299127808),⟨0,0,0,0,0,18218450,0,1821845⟩⟩
private theorem uBIK : Valid uAJ1 ∧ Priced uAJ1 :=
  ub9 uAJ1 (by decide +kernel) (ub8 uAJ1 ⟨0,0,18218450,0,0⟩ ⟨0,0,18218450,0,0⟩ (by decide +kernel))
theorem uDSx:Covers 8 8 9 10 1 (5609/512) (5657/512):=
  cover_leaf uAJ1 uBIK.1 uBIK.2
def uAJ2:Plan:=⟨(5657/512),(5705/512),2,10,8,8,9,10,1,99828729,11683829,927348421,10000000000,35203827160320,(116570316673/15558324766375936),⟨0,0,0,0,0,18218450,0,1821845⟩⟩
private theorem uBIL : Valid uAJ2 ∧ Priced uAJ2 :=
  ub9 uAJ2 (by decide +kernel) (ub8 uAJ2 ⟨0,0,18218450,0,0⟩ ⟨0,0,18218450,0,0⟩ (by decide +kernel))
theorem uDSy:Covers 8 8 9 10 1 (5657/512) (5705/512):=
  cover_leaf uAJ2 uBIL.1 uBIL.2
theorem uDSw:Covers 8 8 9 10 1 (5609/512) (5705/512):= (join uDSx uDSy)
def uAJ3:Plan:=⟨(5705/512),(11525/1024),1,8,8,8,9,10,1,79333004,11801589,1084316216,10000000000,22513333350400,(460340701707/145534458945077248),⟨0,0,0,0,0,578703704,0,57870370⟩⟩
private theorem uBIM : Valid uAJ3 ∧ Priced uAJ3 :=
  ub9 uAJ3 (by decide +kernel) (ub8 uAJ3 ⟨0,0,578703700,0,0⟩ ⟨0,0,578703700,0,0⟩ (by decide +kernel))
theorem uDS0:Covers 8 8 9 10 1 (5705/512) (11525/1024):=
  cover_leaf uAJ3 uBIM.1 uBIM.2
def uAJ4:Plan:=⟨(11525/1024),(1455/128),1,8,8,8,9,10,1,79215244,11919349,1079507715,10000000000,22513333350400,(1380118297121/434667218597314560),⟨0,0,0,0,0,578703704,0,57870370⟩⟩
private theorem uBIN : Valid uAJ4 ∧ Priced uAJ4 :=
  ub9 uAJ4 (by decide +kernel) (ub8 uAJ4 ⟨0,0,578703700,0,0⟩ ⟨0,0,578703700,0,0⟩ (by decide +kernel))
theorem uDS1:Covers 8 8 9 10 1 (11525/1024) (1455/128):=
  cover_leaf uAJ4 uBIN.1 uBIN.2
theorem uDSz:Covers 8 8 9 10 1 (5705/512) (1455/128):= (join uDS0 uDS1)
def uAJ5:Plan:=⟨(1455/128),(11793/1024),1,8,8,8,9,10,1,79058572,12076021,1079507715,10000000000,22513333350400,(125355985411/39515201690664960),⟨0,0,0,0,0,578703704,0,57870370⟩⟩
private theorem uBIO : Valid uAJ5 ∧ Priced uAJ5 :=
  ub9 uAJ5 (by decide +kernel) (ub8 uAJ5 ⟨0,0,578703700,0,0⟩ ⟨0,0,578703700,0,0⟩ (by decide +kernel))
theorem uDS3:Covers 8 8 9 10 1 (1455/128) (11793/1024):=
  cover_leaf uAJ5 uBIO.1 uBIO.2
def uAJ6:Plan:=⟨(11793/1024),(5973/512),1,8,8,8,9,10,1,78901900,12232693,1074741673,10000000000,22513333350400,(1377713381921/432748156610936832),⟨0,0,0,0,0,578703704,0,57870370⟩⟩
private theorem uBIP : Valid uAJ6 ∧ Priced uAJ6 :=
  ub9 uAJ6 (by decide +kernel) (ub8 uAJ6 ⟨0,0,578703700,0,0⟩ ⟨0,0,578703700,0,0⟩ (by decide +kernel))
theorem uDS4:Covers 8 8 9 10 1 (11793/1024) (5973/512):=
  cover_leaf uAJ6 uBIP.1 uBIP.2
theorem uDS2:Covers 8 8 9 10 1 (1455/128) (5973/512):= (join uDS3 uDS4)
def uAJ7:Plan:=⟨(5973/512),(12147/1024),1,8,8,8,9,10,1,78696076,12438517,1070017530,10000000000,22513333350400,(1376133682721/430845965390315520),⟨0,0,0,0,0,578703704,0,57870370⟩⟩
private theorem uBIQ : Valid uAJ7 ∧ Priced uAJ7 :=
  ub9 uAJ7 (by decide +kernel) (ub8 uAJ7 ⟨0,0,578703700,0,0⟩ ⟨0,0,578703700,0,0⟩ (by decide +kernel))
theorem uDS6:Covers 8 8 9 10 1 (5973/512) (12147/1024):=
  cover_leaf uAJ7 uBIQ.1 uBIQ.2
def uAJ8:Plan:=⟨(12147/1024),(3087/256),1,8,8,8,9,10,1,78490253,12644340,1060692752,10000000000,22513333350400,(293733283087/91519567251111936),⟨0,0,0,0,0,578703704,0,57870370⟩⟩
private theorem uBIR : Valid uAJ8 ∧ Priced uAJ8 :=
  ub9 uAJ8 (by decide +kernel) (ub8 uAJ8 ⟨0,0,578703700,0,0⟩ ⟨0,0,578703700,0,0⟩ (by decide +kernel))
theorem uDS7:Covers 8 8 9 10 1 (12147/1024) (3087/256):=
  cover_leaf uAJ8 uBIR.1 uBIR.2
theorem uDS5:Covers 8 8 9 10 1 (5973/512) (3087/256):= (join uDS6 uDS7)
def uAJ9:Plan:=⟨(3087/256),(12609/1024),1,14,8,8,9,10,1,95944829,12911604,920336329,10000000000,31393333335040,(6494013909743/1111729059668164608),⟨0,0,0,0,0,839120370,0,83912037⟩⟩
private theorem uBIS : Valid uAJ9 ∧ Priced uAJ9 :=
  ub9 uAJ9 (by decide +kernel) (ub8 uAJ9 ⟨0,0,839120370,0,0⟩ ⟨0,0,839120370,0,0⟩ (by decide +kernel))
theorem uDS9:Covers 8 8 9 10 1 (3087/256) (12609/1024):=
  cover_leaf uAJ9 uBIS.1 uBIS.2
def uAKA:Plan:=⟨(12609/1024),(6435/512),1,14,8,8,9,10,1,95677565,13178868,913429484,10000000000,31393333335040,(6484893525743/1103385870276231168),⟨0,0,0,0,0,839120370,0,83912037⟩⟩
private theorem uBIT : Valid uAKA ∧ Priced uAKA :=
  ub9 uAKA (by decide +kernel) (ub8 uAKA ⟨0,0,839120370,0,0⟩ ⟨0,0,839120370,0,0⟩ (by decide +kernel))
theorem uDTA:Covers 8 8 9 10 1 (12609/1024) (6435/512):=
  cover_leaf uAKA uBIT.1 uBIT.2
theorem uDS8:Covers 8 8 9 10 1 (3087/256) (6435/512):= (join uDS9 uDTA)
def uAJi:Plan:=⟨(6435/512),(13209/1024),1,14,8,8,9,10,1,95330429,13526004,906625534,10000000000,31393333335040,(358663217837/60842609660133376),⟨0,0,0,0,0,839120370,0,83912037⟩⟩
private theorem uBH1 : Valid uAJi ∧ Priced uAJi :=
  ub9 uAJi (by decide +kernel) (ub8 uAJi ⟨0,0,839120370,0,0⟩ ⟨0,0,839120370,0,0⟩ (by decide +kernel))
theorem uDSV:Covers 8 8 9 10 1 (6435/512) (13209/1024):=
  cover_leaf uAJi uBH1.1 uBH1.2
def uAJj:Plan:=⟨(13209/1024),(3387/256),1,14,8,8,9,10,1,94983294,13873139,899922197,10000000000,31393333335040,(358019282527/60392756329054208),⟨0,0,0,0,0,839120370,0,83912037⟩⟩
private theorem uBH2 : Valid uAJj ∧ Priced uAJj :=
  ub9 uAJj (by decide +kernel) (ub8 uAJj ⟨0,0,839120370,0,0⟩ ⟨0,0,839120370,0,0⟩ (by decide +kernel))
theorem uDSW:Covers 8 8 9 10 1 (13209/1024) (3387/256):=
  cover_leaf uAJj uBH2.1 uBH2.2
theorem uDSU:Covers 8 8 9 10 1 (6435/512) (3387/256):= (join uDSV uDSW)
def uAJk:Plan:=⟨(3387/256),(13971/1024),1,14,8,8,9,10,1,94550142,14306291,893317258,10000000000,31393333335040,(357215785567/59949506375974912),⟨0,0,0,0,0,839120370,0,83912037⟩⟩
private theorem uBH3 : Valid uAJk ∧ Priced uAJk :=
  ub9 uAJk (by decide +kernel) (ub8 uAJk ⟨0,0,839120370,0,0⟩ ⟨0,0,839120370,0,0⟩ (by decide +kernel))
theorem uDSY:Covers 8 8 9 10 1 (3387/256) (13971/1024):=
  cover_leaf uAJk uBH3.1 uBH3.2
def uAJl:Plan:=⟨(13971/1024),(7197/512),1,14,8,8,9,10,1,94116991,14739442,886808565,10000000000,31393333335040,(355490618419/59512715382620160),⟨0,0,0,0,0,839120370,0,83912037⟩⟩
private theorem uBH4 : Valid uAJl ∧ Priced uAJl :=
  ub9 uAJl (by decide +kernel) (ub8 uAJl ⟨0,0,839120370,0,0⟩ ⟨0,0,839120370,0,0⟩ (by decide +kernel))
theorem uDSZ:Covers 8 8 9 10 1 (13971/1024) (7197/512):=
  cover_leaf uAJl uBH4.1 uBH4.2
theorem uDSX:Covers 8 8 9 10 1 (3387/256) (7197/512):= (join uDSY uDSZ)
def uAJm:Plan:=⟨(7197/512),(7449/512),1,14,8,8,9,10,1,93600895,15255538,877221437,10000000000,31393333335040,(354555380787/58869334113517568),⟨0,0,0,0,0,839120370,0,83912037⟩⟩
private theorem uBH5 : Valid uAJm ∧ Priced uAJm :=
  ub9 uAJm (by decide +kernel) (ub8 uAJm ⟨0,0,839120370,0,0⟩ ⟨0,0,839120370,0,0⟩ (by decide +kernel))
theorem uDSb:Covers 8 8 9 10 1 (7197/512) (7449/512):=
  cover_leaf uAJm uBH5.1 uBH5.2
def uAJn:Plan:=⟨(7449/512),(7701/512),1,14,8,8,9,10,1,93084800,15771633,867839381,10000000000,32171111111936,(793616443217/131039358735089664),⟨0,0,0,0,0,670331790,0,67033179⟩⟩
private theorem uBH6 : Valid uAJn ∧ Priced uAJn :=
  ub9 uAJn (by decide +kernel) (ub8 uAJn ⟨0,0,670331790,0,0⟩ ⟨0,0,670331790,0,0⟩ (by decide +kernel))
theorem uDSc:Covers 8 8 9 10 1 (7449/512) (7701/512):=
  cover_leaf uAJn uBH6.1 uBH6.2
theorem uDSa:Covers 8 8 9 10 1 (7197/512) (7701/512):= (join uDSb uDSc)
def uAJo:Plan:=⟨(7701/512),(7985/512),1,14,8,8,9,10,1,92503168,16353265,855637762,10000000000,32171111111936,(87921909513/14355219550830592),⟨0,0,0,0,0,670331790,0,67033179⟩⟩
private theorem uBH7 : Valid uAJo ∧ Priced uAJo :=
  ub9 uAJo (by decide +kernel) (ub8 uAJo ⟨0,0,670331790,0,0⟩ ⟨0,0,670331790,0,0⟩ (by decide +kernel))
theorem uDSe:Covers 8 8 9 10 1 (7701/512) (7985/512):=
  cover_leaf uAJo uBH7.1 uBH7.2
def uAJp:Plan:=⟨(7985/512),(8269/512),1,14,8,8,9,10,1,91921537,16934896,846709360,10000000000,32171111111936,(1049344572259/170465109863301120),⟨0,0,0,0,0,670331790,0,67033179⟩⟩
private theorem uBH8 : Valid uAJp ∧ Priced uAJp :=
  ub9 uAJp (by decide +kernel) (ub8 uAJp ⟨0,0,670331790,0,0⟩ ⟨0,0,670331790,0,0⟩ (by decide +kernel))
theorem uDSf:Covers 8 8 9 10 1 (7985/512) (8269/512):=
  cover_leaf uAJp uBH8.1 uBH8.2
theorem uDSd:Covers 8 8 9 10 1 (7701/512) (8269/512):= (join uDSe uDSf)
def uAJq:Plan:=⟨(8269/512),(4291/256),1,10,8,8,9,10,1,79465953,17575920,906625534,10000000000,26091111111168,(4651417364695/1095166973882400768),⟨0,0,0,0,0,496720679,0,49672068⟩⟩
private theorem uBH9 : Valid uAJq ∧ Priced uAJq :=
  ub9 uAJq (by decide +kernel) (ub8 uAJq ⟨0,0,496720679,0,0⟩ ⟨0,0,496720679,0,0⟩ (by decide +kernel))
theorem uDSh:Covers 8 8 9 10 1 (8269/512) (4291/256):=
  cover_leaf uAJq uBH9.1 uBH9.2
def uAJr:Plan:=⟨(4291/256),(8895/512),1,10,8,8,9,10,1,78824930,18216943,893317258,10000000000,26091111111168,(4636657811545/1079091114767548416),⟨0,0,0,0,0,496720679,0,49672068⟩⟩
private theorem uBIA : Valid uAJr ∧ Priced uAJr :=
  ub9 uAJr (by decide +kernel) (ub8 uAJr ⟨0,0,496720679,0,0⟩ ⟨0,0,496720679,0,0⟩ (by decide +kernel))
theorem uDSi:Covers 8 8 9 10 1 (4291/256) (8895/512):=
  cover_leaf uAJr uBIA.1 uBIA.2
theorem uDSg:Covers 8 8 9 10 1 (8269/512) (8895/512):= (join uDSh uDSi)
def uAJs:Plan:=⟨(8895/512),(74448821/4194300),1,8,8,8,9,10,1,72522387,18612206,923829069,10000000000,22707777776128,(437188874165/123994238701535232),⟨0,0,0,0,0,536506559,0,53650656⟩⟩
private theorem uBIB : Valid uAJs ∧ Priced uAJs :=
  ub9 uAJs (by decide +kernel) (ub8 uAJs ⟨0,0,536506559,0,0⟩ ⟨0,0,536506559,0,0⟩ (by decide +kernel))
theorem uDSj:Covers 8 8 9 10 1 (8895/512) (74448821/4194300):=
  cover_leaf uAJs uBIB.1 uBIB.2
theorem cover2:Covers 8 8 9 10 1 (10485748/1048575) (74448821/4194300):= (join (join (join (join uDSR uDSk) (join uDSn uDSq)) (join (join uDSt uDSw) (join uDSz uDS2))) (join (join (join uDS5 uDS8) (join uDSU uDSX)) (join (join uDSa uDSd) (join uDSg uDSj))))
def uALv:Plan:=⟨(9437173/1048575),(4879018963/536870400),2,10,6,6,8,9,0,104137719,9529334,956498887,10000000000,34450000005120,(8638977344515/1155411967029018624),⟨0,0,0,0,0,4533442290,260416667,28935185⟩⟩
private theorem uBKE : Valid uALv ∧ Priced uALv :=
  ub9 uALv (by decide +kernel) (ub8 uALv ⟨0,0,0,260416665,0⟩ ⟨0,0,0,260416665,0⟩ (by decide +kernel))
theorem uDVj:Covers 6 6 8 9 0 (9437173/1048575) (4879018963/536870400):=
  cover_leaf uALv uBKE.1 uBKE.2
def uALw:Plan:=⟨(4879018963/536870400),(2349/256),2,10,6,6,8,9,0,103953397,9621495,956498887,10000000000,34450000005120,(8631513962413/1155411967029018624),⟨0,0,0,0,0,0,260416667,28935185⟩⟩
private theorem uBKF : Valid uALw ∧ Priced uALw :=
  ub9 uALw (by decide +kernel) (ub8 uALw ⟨0,0,0,260416665,0⟩ ⟨0,0,0,260416665,0⟩ (by decide +kernel))
theorem uDVk:Covers 6 6 8 9 0 (4879018963/536870400) (2349/256):=
  cover_leaf uALw uBKF.1 uBKF.2
theorem uDVi:Covers 6 6 8 9 0 (9437173/1048575) (2349/256):= (join uDVj uDVk)
def uALx:Plan:=⟨(2349/256),(2373/256),2,10,6,6,8,9,0,103756789,9719799,952755249,10000000000,34450000005120,(477952647347/63938322430427136),⟨0,0,0,0,0,0,260416667,28935185⟩⟩
private theorem uBKG : Valid uALx ∧ Priced uALx :=
  ub9 uALx (by decide +kernel) (ub8 uALx ⟨0,0,0,260416665,0⟩ ⟨0,0,0,260416665,0⟩ (by decide +kernel))
theorem uDVm:Covers 6 6 8 9 0 (2349/256) (2373/256):=
  cover_leaf uALx uBKG.1 uBKG.2
def uALy:Plan:=⟨(2373/256),(2397/256),2,10,6,6,8,9,0,103560181,9818103,952755249,10000000000,34450000005120,(477519126707/63938322430427136),⟨0,0,0,0,0,0,260416667,28935185⟩⟩
private theorem uBKH : Valid uALy ∧ Priced uALy :=
  ub9 uALy (by decide +kernel) (ub8 uALy ⟨0,0,0,260416665,0⟩ ⟨0,0,0,260416665,0⟩ (by decide +kernel))
theorem uDVn:Covers 6 6 8 9 0 (2373/256) (2397/256):=
  cover_leaf uALy uBKH.1 uBKH.2
theorem uDVl:Covers 6 6 8 9 0 (2349/256) (2397/256):= (join uDVm uDVn)
def uALz:Plan:=⟨(2397/256),(19/2),2,10,6,6,8,9,0,103273461,9961463,952755249,10000000000,34450000005120,(476886909107/63938322430427136),⟨0,0,0,0,0,0,260416667,28935185⟩⟩
private theorem uBKI : Valid uALz ∧ Priced uALz :=
  ub9 uALz (by decide +kernel) (ub8 uALz ⟨0,0,0,260416665,0⟩ ⟨0,0,0,260416665,0⟩ (by decide +kernel))
theorem uDVo:Covers 6 6 8 9 0 (2397/256) (19/2):=
  cover_leaf uALz uBKI.1 uBKI.2
theorem cover3:Covers 6 6 8 9 0 (9437173/1048575) (19/2):= (join uDVi (join uDVl uDVo))
def uAOk:Plan:=⟨(10485748/1048575),(10837021601/1073740800),2,10,8,4,8,10,0,102030329,10583029,941698119,10000000000,35245714285504,(2838405407807/379177745982160896),⟨3008432540,425347222,431547619,0,25531046,0,31731443,620040⟩⟩
private theorem uBM3 : Valid uAOk ∧ Priced uAOk :=
  ub9 uAOk (by decide +kernel) (ub8 uAOk ⟨0,0,0,31731443,25531043⟩ ⟨431547619,0,0,25531049,25531046⟩ (by decide +kernel))
theorem uDZl:Covers 8 4 8 10 0 (10485748/1048575) (10837021601/1073740800):=
  cover_leaf uAOk uBM3.1 uBM3.2
def uAOl:Plan:=⟨(10837021601/1073740800),(5215/512),2,10,8,4,8,10,0,101835767,10680310,941698119,10000000000,35245714285504,(708971481797/94794436495540224),⟨3008432540,425347222,431547619,0,25531046,0,31731443,620040⟩⟩
private theorem uBM4 : Valid uAOl ∧ Priced uAOl :=
  ub9 uAOl (by decide +kernel) (ub8 uAOl ⟨0,0,0,31731443,25531043⟩ ⟨431547619,0,0,25531049,25531046⟩ (by decide +kernel))
theorem uDZm:Covers 8 4 8 10 0 (10837021601/1073740800) (5215/512):=
  cover_leaf uAOl uBM4.1 uBM4.2
theorem uDZk:Covers 8 4 8 10 0 (10485748/1048575) (5215/512):= (join uDZl uDZm)
def uAOm:Plan:=⟨(5215/512),(5263/512),2,10,8,4,8,10,0,101639159,10778614,938069221,10000000000,35245714285504,(33126852475/4426365921656832),⟨3008432540,425347222,431547619,0,25531046,0,31731443,620040⟩⟩
private theorem uBM5 : Valid uAOm ∧ Priced uAOm :=
  ub9 uAOm (by decide +kernel) (ub8 uAOm ⟨0,0,0,31731443,25531043⟩ ⟨431547619,0,0,25531049,25531046⟩ (by decide +kernel))
theorem uDZo:Covers 8 4 8 10 0 (5215/512) (5263/512):=
  cover_leaf uAOm uBM5.1 uBM5.2
def uAOn:Plan:=⟨(5263/512),(5311/512),2,10,8,4,8,10,0,101442551,10876918,938069221,10000000000,35245714285504,(33097619323/4426365921656832),⟨3008432540,425347222,431547619,0,25531046,0,31731443,620040⟩⟩
private theorem uBM6 : Valid uAOn ∧ Priced uAOn :=
  ub9 uAOn (by decide +kernel) (ub8 uAOn ⟨0,0,0,31731443,25531043⟩ ⟨431547619,0,0,25531049,25531046⟩ (by decide +kernel))
theorem uDZp:Covers 8 4 8 10 0 (5263/512) (5311/512):=
  cover_leaf uAOn uBM6.1 uBM6.2
theorem uDZn:Covers 8 4 8 10 0 (5215/512) (5311/512):= (join uDZo uDZp)
def uAOo:Plan:=⟨(5311/512),(21/2),2,10,8,4,8,10,0,101176311,11010038,938069221,10000000000,35245714285504,(33058032763/4426365921656832),⟨3008432540,425347222,431547619,0,25531046,0,31731443,620040⟩⟩
private theorem uBM7 : Valid uAOo ∧ Priced uAOo :=
  ub9 uAOo (by decide +kernel) (ub8 uAOo ⟨0,0,0,31731443,25531043⟩ ⟨431547619,0,0,25531049,25531046⟩ (by decide +kernel))
theorem uDZq:Covers 8 4 8 10 0 (5311/512) (21/2):=
  cover_leaf uAOo uBM7.1 uBM7.2
theorem cover4:Covers 8 4 8 10 0 (10485748/1048575) (21/2):= (join uDZk (join uDZn uDZq))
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
def uALH:Plan:=⟨(10485748/1048575),(5426375113/536870400),2,6,8,4,7,10,0,78370489,10598389,1140182666,10000000000,22530000000512,(128519255071/36244593221566464),⟨607638889,86805556,86805556,0,992063492,0,992063492,0⟩⟩
private theorem uBJa : Valid uALH ∧ Priced uALH :=
  ub9 uALH (by decide +kernel) (ub8 uALH ⟨0,0,0,992063492,992063492⟩ ⟨86805556,0,0,992063492,992063492⟩ (by decide +kernel))
theorem uDUm:Covers 8 4 7 10 0 (10485748/1048575) (5426375113/536870400):=
  cover_leaf uALH uBJa.1 uBJa.2
def uALI:Plan:=⟨(5426375113/536870400),(2615/256),2,10,8,4,7,10,0,101774327,10711030,941698119,10000000000,35238571428736,(708772577477/94794436495540224),⟨2977430556,425347222,425347222,0,25531046,6200397,25531046,620040⟩⟩
private theorem uBJb : Valid uALI ∧ Priced uALI :=
  ub9 uALI (by decide +kernel) (ub8 uALI ⟨0,0,6200397,25531046,25531043⟩ ⟨425347222,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem uDUn:Covers 8 4 7 10 0 (5426375113/536870400) (2615/256):=
  cover_leaf uALI uBJb.1 uBJb.2
theorem uDUl:Covers 8 4 7 10 0 (10485748/1048575) (2615/256):= (join uDUm uDUn)
def uALJ:Plan:=⟨(2615/256),(2639/256),2,10,8,4,7,10,0,101577719,10809334,938069221,10000000000,35238571428736,(33117717115/4426365921656832),⟨2977430556,425347222,425347222,0,25531046,6200397,25531046,620040⟩⟩
private theorem uBJc : Valid uALJ ∧ Priced uALJ :=
  ub9 uALJ (by decide +kernel) (ub8 uALJ ⟨0,0,6200397,25531046,25531043⟩ ⟨425347222,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem uDUp:Covers 8 4 7 10 0 (2615/256) (2639/256):=
  cover_leaf uALJ uBJc.1 uBJc.2
def uALK:Plan:=⟨(2639/256),(2663/256),2,10,8,4,7,10,0,101381111,10907638,938069221,10000000000,35238571428736,(33088483963/4426365921656832),⟨2977430556,425347222,425347222,0,25531046,6200397,25531046,620040⟩⟩
private theorem uBJd : Valid uALK ∧ Priced uALK :=
  ub9 uALK (by decide +kernel) (ub8 uALK ⟨0,0,6200397,25531046,25531043⟩ ⟨425347222,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem uDUq:Covers 8 4 7 10 0 (2639/256) (2663/256):=
  cover_leaf uALK uBJd.1 uBJd.2
theorem uDUo:Covers 8 4 7 10 0 (2615/256) (2663/256):= (join uDUp uDUq)
def uALL:Plan:=⟨(2663/256),(2687/256),2,10,8,4,7,10,0,101184503,11005942,938069221,10000000000,35238571428736,(33059250811/4426365921656832),⟨2977430556,425347222,425347222,0,25531046,6200397,25531046,620040⟩⟩
private theorem uBJe : Valid uALL ∧ Priced uALL :=
  ub9 uALL (by decide +kernel) (ub8 uALL ⟨0,0,6200397,25531046,25531043⟩ ⟨425347222,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem uDUs:Covers 8 4 7 10 0 (2663/256) (2687/256):=
  cover_leaf uALL uBJe.1 uBJe.2
def uALM:Plan:=⟨(2687/256),(2711/256),2,10,8,4,7,10,0,100987895,11104246,934468185,10000000000,35238571428736,(33030017659/4409374101995520),⟨2977430556,425347222,425347222,0,25531046,6200397,25531046,620040⟩⟩
private theorem uBJf : Valid uALM ∧ Priced uALM :=
  ub9 uALM (by decide +kernel) (ub8 uALM ⟨0,0,6200397,25531046,25531043⟩ ⟨425347222,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem uDUt:Covers 8 4 7 10 0 (2687/256) (2711/256):=
  cover_leaf uALM uBJf.1 uBJf.2
theorem uDUr:Covers 8 4 7 10 0 (2663/256) (2711/256):= (join uDUs uDUt)
def uALN:Plan:=⟨(2711/256),(5469/512),2,10,8,4,7,10,0,100795383,11200502,934468185,10000000000,35206825438208,(33001393531/4409374101995520),⟨2808641975,401234568,401234568,0,0,23423721,0,2342372⟩⟩
private theorem uBJg : Valid uALN ∧ Priced uALN :=
  ub9 uALN (by decide +kernel) (ub8 uALN ⟨0,0,23423720,0,0⟩ ⟨401234568,0,23423720,0,0⟩ (by decide +kernel))
theorem uDUv:Covers 8 4 7 10 0 (2711/256) (5469/512):=
  cover_leaf uALN uBJg.1 uBJg.2
def uALO:Plan:=⟨(5469/512),(1379/128),2,10,8,4,7,10,0,100602871,11296758,930894690,10000000000,35206825438208,(1052736481067/140560391586447360),⟨2808641975,401234568,401234568,0,0,23423721,0,2342372⟩⟩
private theorem uBJh : Valid uALO ∧ Priced uALO :=
  ub9 uALO (by decide +kernel) (ub8 uALO ⟨0,0,23423720,0,0⟩ ⟨401234568,0,23423720,0,0⟩ (by decide +kernel))
theorem uDUw:Covers 8 4 7 10 0 (5469/512) (1379/128):=
  cover_leaf uALO uBJh.1 uBJh.2
theorem uDUu:Covers 8 4 7 10 0 (2711/256) (1379/128):= (join uDUv uDUw)
def uALP:Plan:=⟨(1379/128),(11125/1024),2,10,8,4,7,10,0,100412407,11391990,930894690,10000000000,35206825438208,(1051849871147/140560391586447360),⟨2808641975,401234568,401234568,0,0,23423721,0,2342372⟩⟩
private theorem uBJi : Valid uALP ∧ Priced uALP :=
  ub9 uALP (by decide +kernel) (ub8 uALP ⟨0,0,23423720,0,0⟩ ⟨401234568,0,23423720,0,0⟩ (by decide +kernel))
theorem uDUy:Covers 8 4 7 10 0 (1379/128) (11125/1024):=
  cover_leaf uALP uBJi.1 uBJi.2
def uALQ:Plan:=⟨(11125/1024),(5609/512),2,10,8,4,7,10,0,100221943,11487222,930894690,10000000000,35206825438208,(95542114657/12778217416949760),⟨0,0,0,0,0,23423721,0,2342372⟩⟩
private theorem uBJj : Valid uALQ ∧ Priced uALQ :=
  ub9 uALQ (by decide +kernel) (ub8 uALQ ⟨0,0,23423720,0,0⟩ ⟨0,0,23423720,0,0⟩ (by decide +kernel))
theorem uDUz:Covers 8 4 7 10 0 (11125/1024) (5609/512):=
  cover_leaf uALQ uBJj.1 uBJj.2
theorem uDUx:Covers 8 4 7 10 0 (1379/128) (5609/512):= (join uDUy uDUz)
def uALR:Plan:=⟨(5609/512),(11313/1024),2,10,8,4,7,10,0,100027385,11584501,927348421,10000000000,35206825438208,(1050057593737/140024922897383424),⟨0,0,0,0,0,23423721,0,2342372⟩⟩
private theorem uBJk : Valid uALR ∧ Priced uALR :=
  ub9 uALR (by decide +kernel) (ub8 uALR ⟨0,0,23423720,0,0⟩ ⟨0,0,23423720,0,0⟩ (by decide +kernel))
theorem uDU1:Covers 8 4 7 10 0 (5609/512) (11313/1024):=
  cover_leaf uALR uBJk.1 uBJk.2
def uALS:Plan:=⟨(11313/1024),(713/64),2,10,8,4,7,10,0,99832825,11681781,927348421,10000000000,35206825438208,(1049151916937/140024922897383424),⟨0,0,0,0,0,23423721,0,2342372⟩⟩
private theorem uBJl : Valid uALS ∧ Priced uALS :=
  ub9 uALS (by decide +kernel) (ub8 uALS ⟨0,0,23423720,0,0⟩ ⟨0,0,23423720,0,0⟩ (by decide +kernel))
theorem uDU2:Covers 8 4 7 10 0 (11313/1024) (713/64):=
  cover_leaf uALS uBJl.1 uBJl.2
theorem uDU0:Covers 8 4 7 10 0 (5609/512) (713/64):= (join uDU1 uDU2)
def uALT:Plan:=⟨(713/64),(11509/1024),2,10,8,4,7,10,0,99625977,11785205,927348421,10000000000,35206825438208,(116465448833/15558324766375936),⟨0,0,0,0,0,23423721,0,2342372⟩⟩
private theorem uBJm : Valid uALT ∧ Priced uALT :=
  ub9 uALT (by decide +kernel) (ub8 uALT ⟨0,0,23423720,0,0⟩ ⟨0,0,23423720,0,0⟩ (by decide +kernel))
theorem uDU4:Covers 8 4 7 10 0 (713/64) (11509/1024):=
  cover_leaf uALT uBJm.1 uBJm.2
def uALU:Plan:=⟨(11509/1024),(5805/512),2,10,8,4,7,10,0,99419129,11888629,923829069,10000000000,35206825438208,(1044897956191/139493518539227136),⟨0,0,0,0,0,23423721,0,2342372⟩⟩
private theorem uBJn : Valid uALU ∧ Priced uALU :=
  ub9 uALU (by decide +kernel) (ub8 uALU ⟨0,0,23423720,0,0⟩ ⟨0,0,23423720,0,0⟩ (by decide +kernel))
theorem uDU5:Covers 8 4 7 10 0 (11509/1024) (5805/512):=
  cover_leaf uALU uBJn.1 uBJn.2
theorem uDU3:Covers 8 4 7 10 0 (713/64) (5805/512):= (join uDU4 uDU5)
def uALV:Plan:=⟨(5805/512),(2929/256),2,10,8,4,7,10,0,99202041,11997173,923829069,10000000000,35206825438208,(347969417333/46497839513075712),⟨0,0,0,0,0,23423721,0,2342372⟩⟩
private theorem uBJo : Valid uALV ∧ Priced uALV :=
  ub9 uALV (by decide +kernel) (ub8 uALV ⟨0,0,23423720,0,0⟩ ⟨0,0,23423720,0,0⟩ (by decide +kernel))
theorem uDU7:Covers 8 4 7 10 0 (5805/512) (2929/256):=
  cover_leaf uALV uBJo.1 uBJo.2
def uALW:Plan:=⟨(2929/256),(5911/512),2,10,8,4,7,10,0,98984953,12105717,920336329,10000000000,35206825438208,(1042918547807/138966132458520576),⟨0,0,0,0,0,23423721,0,2342372⟩⟩
private theorem uBJp : Valid uALW ∧ Priced uALW :=
  ub9 uALW (by decide +kernel) (ub8 uALW ⟨0,0,23423720,0,0⟩ ⟨0,0,23423720,0,0⟩ (by decide +kernel))
theorem uDU8:Covers 8 4 7 10 0 (2929/256) (5911/512):=
  cover_leaf uALW uBJp.1 uBJp.2
theorem uDU6:Covers 8 4 7 10 0 (5805/512) (5911/512):= (join uDU7 uDU8)
def uALX:Plan:=⟨(5911/512),(1979/100),0,6,8,4,7,10,0,70887359,20751300,880394031,10000000000,17018571432960,(271092836059/118164486585581568),⟨0,0,0,0,0,1481894841,0,148189484⟩⟩
private theorem uBJq : Valid uALX ∧ Priced uALX :=
  ub9 uALX (by decide +kernel) (ub8 uALX ⟨0,0,1481894840,0,0⟩ ⟨0,0,1481894840,0,0⟩ (by decide +kernel))
theorem uDU9:Covers 8 4 7 10 0 (5911/512) (1979/100):=
  cover_leaf uALX uBJq.1 uBJq.2
theorem uBio:Covers 8 4 7 10 0 (10485748/1048575) (1979/100):= (join (join (join uDUl uDUo) (join uDUr uDUu)) (join (join uDUx uDU0) (join uDU3 (join uDU6 uDU9))))
def uALY:Plan:=⟨(527/50),(136081/12800),2,10,8,6,9,10,1,100900897,11147745,934468185,10000000000,35241249998080,(264136657151/35274992815964160),⟨2993706597,425347222,430772569,0,25531046,30956393,0,542535⟩⟩
private theorem uBJr : Valid uALY ∧ Priced uALY :=
  ub9 uALY (by decide +kernel) (ub8 uALY ⟨0,0,30956393,0,25531043⟩ ⟨430772569,0,25531049,0,25531046⟩ (by decide +kernel))
theorem uDVB:Covers 8 6 9 10 1 (527/50) (136081/12800):=
  cover_leaf uALY uBJr.1 uBJr.2
def uALZ:Plan:=⟨(136081/12800),(2745/256),2,10,8,6,9,10,1,100709367,11243510,934468185,10000000000,35241249998080,(1064148517/142237874257920),⟨2993706597,425347222,430772569,0,25531046,30956393,0,542535⟩⟩
private theorem uBJs : Valid uALZ ∧ Priced uALZ :=
  ub9 uALZ (by decide +kernel) (ub8 uALZ ⟨0,0,30956393,0,25531043⟩ ⟨430772569,0,25531049,0,25531046⟩ (by decide +kernel))
theorem uDVC:Covers 8 6 9 10 1 (136081/12800) (2745/256):=
  cover_leaf uALZ uBJs.1 uBJs.2
theorem uDVA:Covers 8 6 9 10 1 (527/50) (2745/256):= (join uDVB uDVC)
def uALd:Plan:=⟨(2745/256),(11073/1024),2,10,8,6,9,10,1,100518903,11338742,930894690,10000000000,35241249998080,(116927290003/15617821287383040),⟨2993706597,425347222,430772569,0,25531046,30956393,0,542535⟩⟩
private theorem uBJw : Valid uALd ∧ Priced uALd :=
  ub9 uALd (by decide +kernel) (ub8 uALd ⟨0,0,30956393,0,25531043⟩ ⟨430772569,0,25531049,0,25531046⟩ (by decide +kernel))
theorem uDVI:Covers 8 6 9 10 1 (2745/256) (11073/1024):=
  cover_leaf uALd uBJw.1 uBJw.2
def uALe:Plan:=⟨(11073/1024),(5583/512),2,10,8,6,9,10,1,100328439,11433974,930894690,10000000000,35216944440832,(350486333369/46853463862149120),⟨2870129244,401234568,421730324,0,0,20495756,0,2049576⟩⟩
private theorem uBJx : Valid uALe ∧ Priced uALe :=
  ub9 uALe (by decide +kernel) (ub8 uALe ⟨0,0,20495756,0,0⟩ ⟨421730324,0,4,0,0⟩ (by decide +kernel))
theorem uDVJ:Covers 8 6 9 10 1 (11073/1024) (5583/512):=
  cover_leaf uALe uBJx.1 uBJx.2
theorem uDVH:Covers 8 6 9 10 1 (2745/256) (5583/512):= (join uDVI uDVJ)
def uALf:Plan:=⟨(5583/512),(11259/1024),2,10,8,6,9,10,1,100137975,11529206,930894690,10000000000,35216944440576,(350190796729/46853463862149120),⟨61487269,0,20495756,0,0,20495756,0,2049576⟩⟩
private theorem uBJy : Valid uALf ∧ Priced uALf :=
  ub9 uALf (by decide +kernel) (ub8 uALf ⟨0,0,20495756,0,0⟩ ⟨20495756,0,4,0,0⟩ (by decide +kernel))
theorem uDVL:Covers 8 6 9 10 1 (5583/512) (11259/1024):=
  cover_leaf uALf uBJy.1 uBJy.2
def uALg:Plan:=⟨(11259/1024),(1419/128),2,10,8,6,9,10,1,99947513,11624437,927348421,10000000000,35241249996096,(1049685789577/140024922897383424),⟨16276042,0,5425347,0,25531046,30956393,0,542535⟩⟩
private theorem uBJz : Valid uALg ∧ Priced uALg :=
  ub9 uALg (by decide +kernel) (ub8 uALg ⟨0,0,30956393,0,25531043⟩ ⟨5425347,0,25531049,0,25531046⟩ (by decide +kernel))
theorem uDVM:Covers 8 6 9 10 1 (11259/1024) (1419/128):=
  cover_leaf uALg uBJz.1 uBJz.2
theorem uDVK:Covers 8 6 9 10 1 (5583/512) (1419/128):= (join uDVL uDVM)
def uALh:Plan:=⟨(1419/128),(5725/512),2,10,8,6,9,10,1,99746809,11724789,927348421,10000000000,35241249996096,(1048751512457/140024922897383424),⟨16276042,0,5425347,0,25531046,30956393,0,542535⟩⟩
private theorem uBJ0 : Valid uALh ∧ Priced uALh :=
  ub9 uALh (by decide +kernel) (ub8 uALh ⟨0,0,30956393,0,25531043⟩ ⟨5425347,0,25531049,0,25531046⟩ (by decide +kernel))
theorem uDVO:Covers 8 6 9 10 1 (1419/128) (5725/512):=
  cover_leaf uALh uBJ0.1 uBJ0.2
def uALi:Plan:=⟨(5725/512),(2887/256),2,10,8,6,9,10,1,99546105,11825141,923829069,10000000000,35241249996096,(348492279925/46497839513075712),⟨16276042,0,5425347,0,25531046,30956393,0,542535⟩⟩
private theorem uBJ1 : Valid uALi ∧ Priced uALi :=
  ub9 uALi (by decide +kernel) (ub8 uALi ⟨0,0,30956393,0,25531043⟩ ⟨5425347,0,25531049,0,25531046⟩ (by decide +kernel))
theorem uDVP:Covers 8 6 9 10 1 (5725/512) (2887/256):=
  cover_leaf uALi uBJ1.1 uBJ1.2
theorem uDVN:Covers 8 6 9 10 1 (1419/128) (2887/256):= (join uDVO uDVP)
def uALj:Plan:=⟨(2887/256),(11651/1024),2,10,8,6,9,10,1,99335161,11930613,923829069,10000000000,35241249995520,(1044515146079/139493518539227136),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private theorem uBJ2 : Valid uALj ∧ Priced uALj :=
  ub9 uALj (by decide +kernel) (ub8 uALj ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide +kernel))
theorem uDVR:Covers 8 6 9 10 1 (2887/256) (11651/1024):=
  cover_leaf uALj uBJ2.1 uBJ2.2
def uALk:Plan:=⟨(11651/1024),(5877/512),2,10,8,6,9,10,1,99124217,12036085,923829069,10000000000,35241249995520,(1043553452383/139493518539227136),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private theorem uBJ3 : Valid uALk ∧ Priced uALk :=
  ub9 uALk (by decide +kernel) (ub8 uALk ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide +kernel))
theorem uDVS:Covers 8 6 9 10 1 (11651/1024) (5877/512):=
  cover_leaf uALk uBJ3.1 uBJ3.2
theorem uDVQ:Covers 8 6 9 10 1 (2887/256) (5877/512):= (join uDVR uDVS)
def uALl:Plan:=⟨(5877/512),(11861/1024),2,10,8,6,9,10,1,98905081,12145653,920336329,10000000000,35241249995520,(1042554411359/138966132458520576),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private theorem uBJ4 : Valid uALl ∧ Priced uALl :=
  ub9 uALl (by decide +kernel) (ub8 uALl ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide +kernel))
theorem uDVU:Covers 8 6 9 10 1 (5877/512) (11861/1024):=
  cover_leaf uALl uBJ4.1 uBJ4.2
def uALm:Plan:=⟨(11861/1024),(187/16),2,10,8,6,9,10,1,98685945,12255221,920336329,10000000000,35241249995520,(347185123445/46322044152840192),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private theorem uBJ5 : Valid uALm ∧ Priced uALm :=
  ub9 uALm (by decide +kernel) (ub8 uALm ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide +kernel))
theorem uDVV:Covers 8 6 9 10 1 (11861/1024) (187/16):=
  cover_leaf uALm uBJ5.1 uBJ5.2
theorem uDVT:Covers 8 6 9 10 1 (5877/512) (187/16):= (join uDVU uDVV)
def uALn:Plan:=⟨(187/16),(12079/1024),2,10,8,6,9,10,1,98458617,12368885,916869899,10000000000,35241249995520,(2076467389861/276885438109581312),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private theorem uBJ6 : Valid uALn ∧ Priced uALn :=
  ub9 uALn (by decide +kernel) (ub8 uALn ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide +kernel))
theorem uDVX:Covers 8 6 9 10 1 (187/16) (12079/1024):=
  cover_leaf uALn uBJ6.1 uBJ6.2
def uALo:Plan:=⟨(12079/1024),(6095/512),2,10,8,6,9,10,1,98231289,12482549,916869899,10000000000,35241249995520,(2074440448165/276885438109581312),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private theorem uBJ7 : Valid uALo ∧ Priced uALo :=
  ub9 uALo (by decide +kernel) (ub8 uALo ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide +kernel))
theorem uDVY:Covers 8 6 9 10 1 (12079/1024) (6095/512):=
  cover_leaf uALo uBJ7.1 uBJ7.2
theorem uDVW:Covers 8 6 9 10 1 (187/16) (6095/512):= (join uDVX uDVY)
def uALp:Plan:=⟨(6095/512),(769/64),2,10,8,6,9,10,1,97997819,12599284,913429484,10000000000,35241249995520,(753584997125/100307806388748288),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private theorem uBJ8 : Valid uALp ∧ Priced uALp :=
  ub9 uALp (by decide +kernel) (ub8 uALp ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide +kernel))
theorem uDVa:Covers 8 6 9 10 1 (6095/512) (769/64):=
  cover_leaf uALp uBJ8.1 uBJ8.2
def uALq:Plan:=⟨(769/64),(6209/512),2,10,8,6,9,10,1,97764347,12716020,913429484,10000000000,35241249995520,(8281108072759/1103385870276231168),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private theorem uBJ9 : Valid uALq ∧ Priced uALq :=
  ub9 uALq (by decide +kernel) (ub8 uALq ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide +kernel))
theorem uDVb:Covers 8 6 9 10 1 (769/64) (6209/512):=
  cover_leaf uALq uBJ9.1 uBJ9.2
theorem uDVZ:Covers 8 6 9 10 1 (6095/512) (6209/512):= (join uDVa uDVb)
def uALr:Plan:=⟨(6209/512),(12533/1024),2,10,8,6,9,10,1,97528827,12833780,913429484,10000000000,35241249995520,(8272708134199/1103385870276231168),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private theorem uBKA : Valid uALr ∧ Priced uALr :=
  ub9 uALr (by decide +kernel) (ub8 uALr ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide +kernel))
theorem uDVd:Covers 8 6 9 10 1 (6209/512) (12533/1024):=
  cover_leaf uALr uBKA.1 uBKA.2
def uALs:Plan:=⟨(12533/1024),(1581/128),2,10,8,6,9,10,1,97293307,12951540,910014791,10000000000,35241249995520,(229069717937/30535029423603712),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private theorem uBKB : Valid uALs ∧ Priced uALs :=
  ub9 uALs (by decide +kernel) (ub8 uALs ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide +kernel))
theorem uDVe:Covers 8 6 9 10 1 (12533/1024) (1581/128):=
  cover_leaf uALs uBKB.1 uBKB.2
theorem uDVc:Covers 8 6 9 10 1 (6209/512) (1581/128):= (join uDVd uDVe)
def uALt:Plan:=⟨(1581/128),(12763/1024),2,10,8,6,9,10,1,97057787,13069300,910014791,10000000000,35241249995520,(98074844053/13086441181544448),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private theorem uBKC : Valid uALt ∧ Priced uALt :=
  ub9 uALt (by decide +kernel) (ub8 uALt ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide +kernel))
theorem uDVg:Covers 8 6 9 10 1 (1581/128) (12763/1024):=
  cover_leaf uALt uBKC.1 uBKC.2
def uALu:Plan:=⟨(12763/1024),(6439/512),2,10,8,6,9,10,1,96822267,13187060,906625534,10000000000,35241249995520,(685838662931/91263914490200064),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private theorem uBKD : Valid uALu ∧ Priced uALu :=
  ub9 uALu (by decide +kernel) (ub8 uALu ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide +kernel))
theorem uDVh:Covers 8 6 9 10 1 (12763/1024) (6439/512):=
  cover_leaf uALu uBKD.1 uBKD.2
theorem uDVf:Covers 8 6 9 10 1 (1581/128) (6439/512):= (join uDVg uDVh)
def uALa:Plan:=⟨(6439/512),(13001/1024),1,8,8,6,9,10,1,77821581,13313012,1042522413,10000000000,22929999998848,(2048636499817/629662453478719488),⟨0,0,0,0,0,651041667,0,65104167⟩⟩
private theorem uBJt : Valid uALa ∧ Priced uALa :=
  ub9 uALa (by decide +kernel) (ub8 uALa ⟨0,0,651041667,0,0⟩ ⟨0,0,651041667,0,0⟩ (by decide +kernel))
theorem uDVE:Covers 8 6 9 10 1 (6439/512) (13001/1024):=
  cover_leaf uALa uBJt.1 uBJt.2
def uALb:Plan:=⟨(13001/1024),(3281/256),1,8,8,6,9,10,1,77695629,13438964,1042522413,10000000000,22929999998848,(2047224451945/629662453478719488),⟨0,0,0,0,0,651041667,0,65104167⟩⟩
private theorem uBJu : Valid uALb ∧ Priced uALb :=
  ub9 uALb (by decide +kernel) (ub8 uALb ⟨0,0,651041667,0,0⟩ ⟨0,0,651041667,0,0⟩ (by decide +kernel))
theorem uDVF:Covers 8 6 9 10 1 (13001/1024) (3281/256):=
  cover_leaf uALb uBJu.1 uBJu.2
theorem uDVD:Covers 8 6 9 10 1 (6439/512) (3281/256):= (join uDVE uDVF)
def uALc:Plan:=⟨(3281/256),(74448821/4194300),0,6,8,6,9,10,1,70887359,18612206,934468185,10000000000,17658750000384,(271092836059/125422196678983680),⟨0,0,0,0,0,1296657986,0,129665799⟩⟩
private theorem uBJv : Valid uALc ∧ Priced uALc :=
  ub9 uALc (by decide +kernel) (ub8 uALc ⟨0,0,1296657986,0,0⟩ ⟨0,0,1296657986,0,0⟩ (by decide +kernel))
theorem uDVG:Covers 8 6 9 10 1 (3281/256) (74448821/4194300):=
  cover_leaf uALc uBJv.1 uBJv.2
theorem uBip:Covers 8 6 9 10 1 (527/50) (74448821/4194300):= (join (join (join uDVA (join uDVH uDVK)) (join uDVN (join uDVQ uDVT))) (join (join uDVW (join uDVZ uDVc)) (join uDVf (join uDVD uDVG))))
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
def uANc:Plan:=⟨(14680048/1048575),(15134081951/1073740800),2,12,12,10,13,14,0,105452193,14779377,821008208,10000000000,42780000000000,(1285661351821/123968088390500352),⟨0,0,0,0,0,4755890741,0,0⟩⟩
private theorem uBLv : Valid uANc ∧ Priced uANc :=
  ub9 uANc (by decide +kernel) (ub8 uANc ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYD:Covers 12 10 13 14 0 (14680048/1048575) (15134081951/1073740800):=
  cover_leaf uANc uBLv.1 uBLv.2
def uANd:Plan:=⟨(15134081951/1073740800),(7265/512),2,12,12,10,13,14,0,105253535,14878706,818248514,10000000000,42780000000000,(2569269076567/247102777099026432),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLw : Valid uANd ∧ Priced uANd :=
  ub9 uANd (by decide +kernel) (ub8 uANd ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYE:Covers 12 10 13 14 0 (15134081951/1073740800) (7265/512):=
  cover_leaf uANd uBLw.1 uBLw.2
theorem uDYC:Covers 12 10 13 14 0 (14680048/1048575) (7265/512):= (join uDYD uDYE)
def uANv:Plan:=⟨(7265/512),(457/32),2,12,12,10,13,14,0,105061023,14974962,818248514,10000000000,42780000000000,(2567278983767/247102777099026432),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBME : Valid uANv ∧ Priced uANv :=
  ub9 uANv (by decide +kernel) (ub8 uANv ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYf:Covers 12 10 13 14 0 (7265/512) (457/32):=
  cover_leaf uANv uBME.1 uBME.2
def uANw:Plan:=⟨(457/32),(7359/512),2,12,12,10,13,14,0,104868511,15071218,815507311,10000000000,42780000000000,(855096296989/82091653837357056),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMF : Valid uANw ∧ Priced uANw :=
  ub9 uANw (by decide +kernel) (ub8 uANw ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYg:Covers 12 10 13 14 0 (457/32) (7359/512):=
  cover_leaf uANw uBMF.1 uBMF.2
theorem uDYe:Covers 12 10 13 14 0 (7265/512) (7359/512):= (join uDYf uDYg)
def uANx:Plan:=⟨(7359/512),(14809/1024),2,12,12,10,13,14,0,104682143,15164402,815507311,10000000000,42780000000000,(1136969310499/109455538449809408),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMG : Valid uANx ∧ Priced uANx :=
  ub9 uANx (by decide +kernel) (ub8 uANx ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYi:Covers 12 10 13 14 0 (7359/512) (14809/1024):=
  cover_leaf uANx uBMG.1 uBMG.2
def uANy:Plan:=⟨(14809/1024),(3725/256),2,12,12,10,13,14,0,104495775,15257586,815507311,10000000000,42780000000000,(1136130840867/109455538449809408),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMH : Valid uANy ∧ Priced uANy :=
  ub9 uANy (by decide +kernel) (ub8 uANy ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYj:Covers 12 10 13 14 0 (14809/1024) (3725/256):=
  cover_leaf uANy uBMH.1 uBMH.2
theorem uDYh:Covers 12 10 13 14 0 (7359/512) (3725/256):= (join uDYi uDYj)
def uANz:Plan:=⟨(3725/256),(3747/256),2,12,12,10,13,14,0,104315551,15347698,812784412,10000000000,42780000000000,(103210910281/9917279739314176),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMI : Valid uANz ∧ Priced uANz :=
  ub9 uANz (by decide +kernel) (ub8 uANz ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYl:Covers 12 10 13 14 0 (3725/256) (3747/256):=
  cover_leaf uANz uBMI.1 uBMI.2
def uAN0:Plan:=⟨(3747/256),(3769/256),2,12,12,10,13,14,0,104135327,15437810,812784412,10000000000,42780000000000,(103137198665/9917279739314176),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMJ : Valid uAN0 ∧ Priced uAN0 :=
  ub9 uAN0 (by decide +kernel) (ub8 uAN0 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYm:Covers 12 10 13 14 0 (3747/256) (3769/256):=
  cover_leaf uAN0 uBMJ.1 uBMJ.2
theorem uDYk:Covers 12 10 13 14 0 (3725/256) (3769/256):= (join uDYl uDYm)
def uAN1:Plan:=⟨(3769/256),(15159/1024),2,12,12,10,13,14,0,103965343,15522802,812784412,10000000000,42780000000000,(103067675209/9917279739314176),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMK : Valid uAN1 ∧ Priced uAN1 :=
  ub9 uAN1 (by decide +kernel) (ub8 uAN1 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYo:Covers 12 10 13 14 0 (3769/256) (15159/1024):=
  cover_leaf uAN1 uBMK.1 uBMK.2
def uAN2:Plan:=⟨(15159/1024),(7621/512),2,12,12,10,13,14,0,103795359,15607794,810079636,10000000000,42780000000000,(5088190336669/489271717093441536),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBML : Valid uAN2 ∧ Priced uAN2 :=
  ub9 uAN2 (by decide +kernel) (ub8 uAN2 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYp:Covers 12 10 13 14 0 (15159/1024) (7621/512):=
  cover_leaf uAN2 uBML.1 uBML.2
theorem uDYn:Covers 12 10 13 14 0 (3769/256) (7621/512):= (join uDYo uDYp)
def uAN3:Plan:=⟨(7621/512),(15321/1024),2,12,12,10,13,14,0,103633567,15688690,810079636,10000000000,42780000000000,(5084979574429/489271717093441536),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMM : Valid uAN3 ∧ Priced uAN3 :=
  ub9 uAN3 (by decide +kernel) (ub8 uAN3 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYr:Covers 12 10 13 14 0 (7621/512) (15321/1024):=
  cover_leaf uAN3 uBMM.1 uBMM.2
def uAN4:Plan:=⟨(15321/1024),(1925/128),2,12,12,10,13,14,0,103471777,15769585,810079636,10000000000,42780000000000,(5081768851879/489271717093441536),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMN : Valid uAN4 ∧ Priced uAN4 :=
  ub9 uAN4 (by decide +kernel) (ub8 uAN4 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYs:Covers 12 10 13 14 0 (15321/1024) (1925/128):=
  cover_leaf uAN4 uBMN.1 uBMN.2
theorem uDYq:Covers 12 10 13 14 0 (7621/512) (1925/128):= (join uDYr uDYs)
def uAN5:Plan:=⟨(1925/128),(15475/1024),2,12,12,10,13,14,0,103318177,15846385,810079636,10000000000,42780000000000,(5078720659879/489271717093441536),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMO : Valid uAN5 ∧ Priced uAN5 :=
  ub9 uAN5 (by decide +kernel) (ub8 uAN5 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYu:Covers 12 10 13 14 0 (1925/128) (15475/1024):=
  cover_leaf uAN5 uBMO.1 uBMO.2
def uAN6:Plan:=⟨(15475/1024),(7775/512),2,12,12,10,13,14,0,103164577,15923185,807392802,10000000000,42780000000000,(5075672467879/487648923695972352),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMP : Valid uAN6 ∧ Priced uAN6 :=
  ub9 uAN6 (by decide +kernel) (ub8 uAN6 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYv:Covers 12 10 13 14 0 (15475/1024) (7775/512):=
  cover_leaf uAN6 uBMP.1 uBMP.2
theorem uDYt:Covers 12 10 13 14 0 (1925/128) (7775/512):= (join uDYu uDYv)
def uAN7:Plan:=⟨(7775/512),(15619/1024),2,12,12,10,13,14,0,103023265,15993841,807392802,10000000000,42780000000000,(5072868131239/487648923695972352),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMQ : Valid uAN7 ∧ Priced uAN7 :=
  ub9 uAN7 (by decide +kernel) (ub8 uAN7 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYx:Covers 12 10 13 14 0 (7775/512) (15619/1024):=
  cover_leaf uAN7 uBMQ.1 uBMQ.2
def uAN8:Plan:=⟨(15619/1024),(1961/128),2,12,12,10,13,14,0,102881953,16064497,807392802,10000000000,42780000000000,(5070063794599/487648923695972352),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMR : Valid uAN8 ∧ Priced uAN8 :=
  ub9 uAN8 (by decide +kernel) (ub8 uAN8 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYy:Covers 12 10 13 14 0 (15619/1024) (1961/128):=
  cover_leaf uAN8 uBMR.1 uBMR.2
theorem uDYw:Covers 12 10 13 14 0 (7775/512) (1961/128):= (join uDYx uDYy)
def uAN9:Plan:=⟨(1961/128),(1969/128),2,12,12,10,13,14,0,102750881,16130033,804723732,10000000000,42780000000000,(10114910765585/972073718790488064),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMS : Valid uAN9 ∧ Priced uAN9 :=
  ub9 uAN9 (by decide +kernel) (ub8 uAN9 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDY0:Covers 12 10 13 14 0 (1961/128) (1969/128):=
  cover_leaf uAN9 uBMS.1 uBMS.2
def uAOA:Plan:=⟨(1969/128),(1977/128),2,12,12,10,13,14,0,102619809,16195569,804723732,10000000000,42780000000000,(10109818814993/972073718790488064),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMT : Valid uAOA ∧ Priced uAOA :=
  ub9 uAOA (by decide +kernel) (ub8 uAOA ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDY1:Covers 12 10 13 14 0 (1969/128) (1977/128):=
  cover_leaf uAOA uBMT.1 uBMT.2
theorem uDYz:Covers 12 10 13 14 0 (1961/128) (1977/128):= (join uDY0 uDY1)
def uAOB:Plan:=⟨(1977/128),(3969/256),2,12,12,10,13,14,0,102496929,16257009,804723732,10000000000,42780000000000,(10105045111313/972073718790488064),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMU : Valid uAOB ∧ Priced uAOB :=
  ub9 uAOB (by decide +kernel) (ub8 uAOB ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDY3:Covers 12 10 13 14 0 (1977/128) (3969/256):=
  cover_leaf uAOB uBMU.1 uBMU.2
def uAOC:Plan:=⟨(3969/256),(249/16),2,12,12,10,13,14,0,102374049,16318449,804723732,10000000000,42780000000000,(10100271407633/972073718790488064),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMV : Valid uAOC ∧ Priced uAOC :=
  ub9 uAOC (by decide +kernel) (ub8 uAOC ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDY4:Covers 12 10 13 14 0 (3969/256) (249/16):=
  cover_leaf uAOC uBMV.1 uBMV.2
theorem uDY2:Covers 12 10 13 14 0 (1977/128) (249/16):= (join uDY3 uDY4)
def uANe:Plan:=⟨(249/16),(1999/128),1,10,12,10,13,14,0,80666080,16375793,930894690,10000000000,27962916672768,(58643659583/14056039158644736),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private theorem uBLx : Valid uANe ∧ Priced uANe :=
  ub9 uANe (by decide +kernel) (ub8 uANe ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYG:Covers 12 10 13 14 0 (249/16) (1999/128):=
  cover_leaf uANe uBLx.1 uBLx.2
def uANf:Plan:=⟨(1999/128),(1003/64),1,10,12,10,13,14,0,80608736,16433137,927348421,10000000000,27962916672768,(293133450299/70012461448691712),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private theorem uBLy : Valid uANf ∧ Priced uANf :=
  ub9 uANf (by decide +kernel) (ub8 uANf ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYH:Covers 12 10 13 14 0 (1999/128) (1003/64):=
  cover_leaf uANf uBLy.1 uBLy.2
theorem uDYF:Covers 12 10 13 14 0 (249/16) (1003/64):= (join uDYG uDYH)
def uANg:Plan:=⟨(1003/64),(8057/512),1,10,12,10,13,14,0,80541152,16500721,927348421,10000000000,27962916672768,(293033451323/70012461448691712),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private theorem uBLz : Valid uANg ∧ Priced uANg :=
  ub9 uANg (by decide +kernel) (ub8 uANg ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYJ:Covers 12 10 13 14 0 (1003/64) (8057/512):=
  cover_leaf uANg uBLz.1 uBLz.2
def uANh:Plan:=⟨(8057/512),(4045/256),1,10,12,10,13,14,0,80473568,16568305,927348421,10000000000,27962916672768,(292933452347/70012461448691712),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private theorem uBL0 : Valid uANh ∧ Priced uANh :=
  ub9 uANh (by decide +kernel) (ub8 uANh ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYK:Covers 12 10 13 14 0 (8057/512) (4045/256):=
  cover_leaf uANh uBL0.1 uBL0.2
theorem uDYI:Covers 12 10 13 14 0 (1003/64) (4045/256):= (join uDYJ uDYK)
def uANi:Plan:=⟨(4045/256),(127/8),1,10,12,10,13,14,0,80395744,16646129,923829069,10000000000,27962916672768,(292818302011/69746759269613568),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private theorem uBL1 : Valid uANi ∧ Priced uANi :=
  ub9 uANi (by decide +kernel) (ub8 uANi ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYM:Covers 12 10 13 14 0 (4045/256) (127/8):=
  cover_leaf uANi uBL1.1 uBL1.2
def uANj:Plan:=⟨(127/8),(4083/256),1,10,12,10,13,14,0,80317920,16723953,923829069,10000000000,27962916672768,(97567717225/23248919756537856),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private theorem uBL2 : Valid uANj ∧ Priced uANj :=
  ub9 uANj (by decide +kernel) (ub8 uANj ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYN:Covers 12 10 13 14 0 (127/8) (4083/256):=
  cover_leaf uANj uBL2.1 uBL2.2
theorem uDYL:Covers 12 10 13 14 0 (4045/256) (4083/256):= (join uDYM uDYN)
def uANk:Plan:=⟨(4083/256),(16419/1024),1,10,12,10,13,14,0,80228833,16813040,920336329,10000000000,27962916672768,(146285668115/34741533114630144),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private theorem uBL3 : Valid uANk ∧ Priced uANk :=
  ub9 uANk (by decide +kernel) (ub8 uANk ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYP:Covers 12 10 13 14 0 (4083/256) (16419/1024):=
  cover_leaf uANk uBL3.1 uBL3.2
def uANl:Plan:=⟨(16419/1024),(8253/512),1,10,12,10,13,14,0,80139745,16902128,920336329,10000000000,27962916672768,(146219759699/34741533114630144),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private theorem uBL4 : Valid uANl ∧ Priced uANl :=
  ub9 uANl (by decide +kernel) (ub8 uANl ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYQ:Covers 12 10 13 14 0 (16419/1024) (8253/512):=
  cover_leaf uANl uBL4.1 uBL4.2
theorem uDYO:Covers 12 10 13 14 0 (4083/256) (8253/512):= (join uDYP uDYQ)
def uANm:Plan:=⟨(8253/512),(16603/1024),1,10,12,10,13,14,0,80040417,17001456,916869899,10000000000,27962916672768,(16238475067/3845631084855296),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private theorem uBL5 : Valid uANm ∧ Priced uANm :=
  ub9 uANm (by decide +kernel) (ub8 uANm ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYS:Covers 12 10 13 14 0 (8253/512) (16603/1024):=
  cover_leaf uANm uBL5.1 uBL5.2
def uANn:Plan:=⟨(16603/1024),(4175/256),1,10,12,10,13,14,0,79941089,17100784,916869899,10000000000,27962916672768,(146072791507/34610679763697664),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private theorem uBL6 : Valid uANn ∧ Priced uANn :=
  ub9 uANn (by decide +kernel) (ub8 uANn ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYT:Covers 12 10 13 14 0 (16603/1024) (4175/256):=
  cover_leaf uANn uBL6.1 uBL6.2
theorem uDYR:Covers 12 10 13 14 0 (8253/512) (4175/256):= (join uDYS uDYT)
def uANo:Plan:=⟨(4175/256),(8403/512),1,10,12,10,13,14,0,79832545,17209328,913429484,10000000000,27962916672768,(145992489299/34480808446132224),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private theorem uBL7 : Valid uANo ∧ Priced uANo :=
  ub9 uANo (by decide +kernel) (ub8 uANo ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYV:Covers 12 10 13 14 0 (4175/256) (8403/512):=
  cover_leaf uANo uBL7.1 uBL7.2
def uANp:Plan:=⟨(8403/512),(1057/64),1,10,12,10,13,14,0,79724001,17317872,910014791,10000000000,27962916672768,(48637395697/11450636033851392),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private theorem uBL8 : Valid uANp ∧ Priced uANp :=
  ub9 uANp (by decide +kernel) (ub8 uANp ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYW:Covers 12 10 13 14 0 (8403/512) (1057/64):=
  cover_leaf uANp uBL8.1 uBL8.2
theorem uDYU:Covers 12 10 13 14 0 (4175/256) (1057/64):= (join uDYV uDYW)
def uANq:Plan:=⟨(1057/64),(17031/1024),1,10,12,10,13,14,0,79602145,17439728,910014791,10000000000,27962916672768,(4654553185495/1099261059249733632),⟨0,0,0,0,0,382306134,0,27307581⟩⟩
private theorem uBL9 : Valid uANq ∧ Priced uANq :=
  ub9 uANq (by decide +kernel) (ub8 uANq ⟨0,0,382306134,0,0⟩ ⟨0,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYY:Covers 12 10 13 14 0 (1057/64) (17031/1024):=
  cover_leaf uANq uBL9.1 uBL9.2
def uANr:Plan:=⟨(17031/1024),(8575/512),1,10,12,10,13,14,0,79480289,17561584,906625534,10000000000,27962916672768,(4651747451095/1095166973882400768),⟨0,0,0,0,0,382306134,0,27307581⟩⟩
private theorem uBMA : Valid uANr ∧ Priced uANr :=
  ub9 uANr (by decide +kernel) (ub8 uANr ⟨0,0,382306134,0,0⟩ ⟨0,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYZ:Covers 12 10 13 14 0 (17031/1024) (8575/512):=
  cover_leaf uANr uBMA.1 uBMA.2
theorem uDYX:Covers 12 10 13 14 0 (1057/64) (8575/512):= (join uDYY uDYZ)
def uANs:Plan:=⟨(8575/512),(17293/1024),1,10,12,10,13,14,0,79333857,17708016,903261429,10000000000,27962916672768,(4648375854295/1091103271113719808),⟨0,0,0,0,0,382306134,0,27307581⟩⟩
private theorem uBMB : Valid uANs ∧ Priced uANs :=
  ub9 uANs (by decide +kernel) (ub8 uANs ⟨0,0,382306134,0,0⟩ ⟨0,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYb:Covers 12 10 13 14 0 (8575/512) (17293/1024):=
  cover_leaf uANs uBMB.1 uBMB.2
def uANt:Plan:=⟨(17293/1024),(4359/256),1,10,12,10,13,14,0,79187426,17854447,899922197,10000000000,27962916672768,(4645004281945/1087069613922975744),⟨0,0,0,0,0,382306134,0,27307581⟩⟩
private theorem uBMC : Valid uANt ∧ Priced uANt :=
  ub9 uANt (by decide +kernel) (ub8 uANt ⟨0,0,382306134,0,0⟩ ⟨0,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYc:Covers 12 10 13 14 0 (17293/1024) (4359/256):=
  cover_leaf uANt uBMC.1 uBMC.2
theorem uDYa:Covers 12 10 13 14 0 (8575/512) (4359/256):= (join uDYb uDYc)
def uANu:Plan:=⟨(4359/256),(82837421/4194300),0,6,12,10,13,14,0,70887359,20709356,880394031,10000000000,20317499998720,(271092836059/118164486585581568),⟨0,0,0,0,0,1078559028,0,77039931⟩⟩
private theorem uBMD : Valid uANu ∧ Priced uANu :=
  ub9 uANu (by decide +kernel) (ub8 uANu ⟨0,0,1078559028,0,0⟩ ⟨0,0,1078559028,0,0⟩ (by decide +kernel))
theorem uDYd:Covers 12 10 13 14 0 (4359/256) (82837421/4194300):=
  cover_leaf uANu uBMD.1 uBMD.2
theorem uBiw:Covers 12 10 13 14 0 (14680048/1048575) (82837421/4194300):= (join (join (join (join uDYC uDYe) (join uDYh uDYk)) (join (join uDYn uDYq) (join uDYt (join uDYw uDYz)))) (join (join (join uDY2 uDYF) (join uDYI (join uDYL uDYO))) (join (join uDYR uDYU) (join uDYX (join uDYa uDYd)))))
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
def uAOp:Plan:=⟨(13631473/1048575),(3520066019/268435200),2,10,10,10,12,13,1,95695871,13750258,899922197,10000000000,35260000007744,(2724592668931/362356537974325248),⟨78125000,8680556,8680556,0,37522401,4278124599,0,0⟩⟩
private theorem uBM8 : Valid uAOp ∧ Priced uAOp :=
  ub9 uAOp (by decide +kernel) (ub8 uAOp ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDZs:Covers 10 10 12 13 1 (13631473/1048575) (3520066019/268435200):=
  cover_leaf uAOp uBM8.1 uBM8.2
def uAOq:Plan:=⟨(3520066019/268435200),(1693/128),2,10,10,10,12,13,1,95458301,13869043,899922197,10000000000,35260000007744,(2721890310181/362356537974325248),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem uBM9 : Valid uAOq ∧ Priced uAOq :=
  ub9 uAOq (by decide +kernel) (ub8 uAOq ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDZt:Covers 10 10 12 13 1 (3520066019/268435200) (1693/128):=
  cover_leaf uAOq uBM9.1 uBM9.2
theorem uDZr:Covers 10 10 12 13 1 (13631473/1048575) (1693/128):= (join uDZs uDZt)
def uAOr:Plan:=⟨(1693/128),(1707/128),2,10,10,10,12,13,1,95228925,13983731,896607563,10000000000,35260000007744,(4070404245653/541532835060645888),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem uBNA : Valid uAOr ∧ Priced uAOr :=
  ub9 uAOr (by decide +kernel) (ub8 uAOr ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDZv:Covers 10 10 12 13 1 (1693/128) (1707/128):=
  cover_leaf uAOr uBNA.1 uBNA.2
def uAOs:Plan:=⟨(1707/128),(1721/128),2,10,10,10,12,13,1,94999549,14098419,896607563,10000000000,35260000007744,(4066574813333/541532835060645888),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem uBNB : Valid uAOs ∧ Priced uAOs :=
  ub9 uAOs (by decide +kernel) (ub8 uAOs ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDZw:Covers 10 10 12 13 1 (1707/128) (1721/128):=
  cover_leaf uAOs uBNB.1 uBNB.2
theorem uDZu:Covers 10 10 12 13 1 (1693/128) (1721/128):= (join uDZv uDZw)
def uAOta:Plan:=⟨(1721/128),(867/64),2,10,10,10,12,13,1,94786557,14204915,893317258,10000000000,35240526489152,(4063018911893/539545557383774208),⟨0,0,0,0,25997453,25997453,5939327,456871⟩⟩
private theorem uAOta_ok68 : Valid uAOta ∧ Priced uAOta :=
  ub9 uAOta (by decide +kernel) (ub8 uAOta ⟨0,0,25997449,5939327,25997453⟩ ⟨0,0,25997449,5939327,25997453⟩ (by decide +kernel))
theorem uAOta_cover:Covers 10 10 12 13 1 (1721/128) (867/64):=
  cover_leaf uAOta uAOta_ok68.1 uAOta_ok68.2
def uAOtb:Plan:=⟨(867/64),(1747/128),2,10,10,10,12,13,1,94573565,14311411,893317258,10000000000,35240526489152,(4059463010453/539545557383774208),⟨0,0,0,0,25997453,25997453,5939327,456871⟩⟩
private theorem uAOtb_ok68 : Valid uAOtb ∧ Priced uAOtb :=
  ub9 uAOtb (by decide +kernel) (ub8 uAOtb ⟨0,0,25997449,5939327,25997453⟩ ⟨0,0,25997449,5939327,25997453⟩ (by decide +kernel))
theorem uAOtb_cover:Covers 10 10 12 13 1 (867/64) (1747/128):=
  cover_leaf uAOtb uAOtb_ok68.1 uAOtb_ok68.2
theorem uDZx:Covers 10 10 12 13 1 (1721/128) (1747/128):=join uAOta_cover uAOtb_cover
def uAOu:Plan:=⟨(1747/128),(1771/128),2,11,10,10,12,13,1,100087629,14508019,855637762,10000000000,38940000000576,(1145403240437/129196975957475328),⟨859375000,95486111,95486111,0,0,0,0,0⟩⟩
private theorem uBND : Valid uAOu ∧ Priced uAOu :=
  ub9 uAOu (by decide +kernel) (ub8 uAOu ⟨0,0,0,0,0⟩ ⟨95486111,0,0,0,0⟩ (by decide +kernel))
theorem uDZy:Covers 10 10 12 13 1 (1747/128) (1771/128):=
  cover_leaf uAOu uBND.1 uBND.2
def uAOv:Plan:=⟨(1771/128),(3573/256),1,10,10,10,12,13,1,82406878,14634995,967908426,10000000000,26723043496960,(594844136195/146149278580998144),⟨0,0,0,0,0,0,505359300,38873792⟩⟩
private theorem uBNE : Valid uAOv ∧ Priced uAOv :=
  ub9 uAOv (by decide +kernel) (ub8 uAOv ⟨0,0,0,505359296,0⟩ ⟨0,0,0,505359296,0⟩ (by decide +kernel))
theorem uDZ0:Covers 10 10 12 13 1 (1771/128) (3573/256):=
  cover_leaf uAOv uBNE.1 uBNE.2
def uAOw:Plan:=⟨(3573/256),(901/64),1,10,10,10,12,13,1,82279903,14761970,964075123,10000000000,26723043496960,(37152998375/9098154325573632),⟨0,0,0,0,0,0,505359300,38873792⟩⟩
private theorem uBNF : Valid uAOw ∧ Priced uAOw :=
  ub9 uAOw (by decide +kernel) (ub8 uAOw ⟨0,0,0,505359296,0⟩ ⟨0,0,0,505359296,0⟩ (by decide +kernel))
theorem uDZ1:Covers 10 10 12 13 1 (3573/256) (901/64):=
  cover_leaf uAOw uBNF.1 uBNF.2
theorem uDZz:Covers 10 10 12 13 1 (1771/128) (901/64):= (join uDZ0 uDZ1)
def uAOx:Plan:=⟨(901/64),(45088721/2796200),0,6,10,10,12,13,1,70887359,16908271,983551404,10000000000,18504347820544,(271092836059/132010034816090112),⟨0,0,0,0,0,0,1108846618,85295894⟩⟩
private theorem uBNG : Valid uAOx ∧ Priced uAOx :=
  ub9 uAOx (by decide +kernel) (ub8 uAOx ⟨0,0,0,1108846618,0⟩ ⟨0,0,0,1108846618,0⟩ (by decide +kernel))
theorem uDZ2:Covers 10 10 12 13 1 (901/64) (45088721/2796200):=
  cover_leaf uAOx uBNG.1 uBNG.2
theorem uBi0:Covers 10 10 12 13 1 (13631473/1048575) (45088721/2796200):= (join (join uDZr (join uDZu uDZx)) (join uDZy (join uDZz uDZ2)))
def uAOy:Plan:=⟨(14680048/1048575),(29569811/2097150),2,10,12,10,12,14,1,93626575,14784906,886808565,10000000000,35260000002560,(4035547143023/535614438443581440),⟨0,0,0,0,38773148,0,38773148,0⟩⟩
private theorem uBNH : Valid uAOy ∧ Priced uAOy :=
  ub9 uAOy (by decide +kernel) (ub8 uAOy ⟨0,0,0,38773148,38773148⟩ ⟨0,0,0,38773148,38773148⟩ (by decide +kernel))
theorem uBi1:Covers 12 10 12 14 1 (14680048/1048575) (29569811/2097150):=
  cover_leaf uAOy uBNH.1 uBNH.2
def uAOz:Plan:=⟨(11534323/1048575),(23278361/2097150),2,7,8,8,10,11,1,82196185,11639181,1065334737,10000000000,25470000001728,(43697875541/10053759934660608),⟨0,0,0,0,726102941,3673611687,0,0⟩⟩
private theorem uBNI : Valid uAOz ∧ Priced uAOz :=
  ub9 uAOz (by decide +kernel) (ub8 uAOz ⟨0,0,726102941,0,726102941⟩ ⟨0,0,726102941,0,726102941⟩ (by decide +kernel))
theorem uBi2:Covers 8 8 10 11 1 (11534323/1048575) (23278361/2097150):=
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
def uAODa:Plan:=⟨(71/10),(4597/640),2,8,4,4,6,7,0,96318391,7531718,1084316216,10000000000,27408181817856,(6820720047457/1309810130505695232),⟨0,0,0,0,0,0,436395202,62342172⟩⟩
private theorem uAODa_ok68 : Valid uAODa ∧ Priced uAODa :=
  ub9 uAODa (by decide +kernel) (ub8 uAODa ⟨0,0,0,436395202,0⟩ ⟨0,0,0,436395202,0⟩ (by decide +kernel))
theorem uAODa_cover:Covers 4 4 6 7 0 (71/10) (4597/640):=
  cover_leaf uAODa uAODa_ok68.1 uAODa_ok68.2
def uAODb:Plan:=⟨(4597/640),(465/64),2,8,4,4,6,7,0,96144721,7618553,1084316216,10000000000,27408181817856,(6814793558707/1309810130505695232),⟨0,0,0,0,0,0,436395202,62342172⟩⟩
private theorem uAODb_ok68 : Valid uAODb ∧ Priced uAODb :=
  ub9 uAODb (by decide +kernel) (ub8 uAODb ⟨0,0,0,436395202,0⟩ ⟨0,0,0,436395202,0⟩ (by decide +kernel))
theorem uAODb_cover:Covers 4 4 6 7 0 (4597/640) (465/64):=
  cover_leaf uAODb uAODb_ok68.1 uAODb_ok68.2
theorem uDY5:Covers 4 4 6 7 0 (71/10) (465/64):=join uAODa_cover uAODb_cover
def uAOEaaaaaaa:Plan:=⟨(465/64),(1508039/204800),2,10,4,4,6,7,0,107754081,7721153,983551404,10000000000,33670000000000,(2213510067877/297022578336202752),⟨0,0,0,0,0,0,546875000,78125000⟩⟩
private theorem uAOEaaaaaaa_ok68 : Valid uAOEaaaaaaa ∧ Priced uAOEaaaaaaa :=
  ub9 uAOEaaaaaaa (by decide +kernel) (ub8 uAOEaaaaaaa ⟨0,0,0,546875000,0⟩ ⟨0,0,0,546875000,0⟩ (by decide +kernel))
theorem uAOEaaaaaaa_cover:Covers 4 4 6 7 0 (465/64) (1508039/204800):=
  cover_leaf uAOEaaaaaaa uAOEaaaaaaa_ok68.1 uAOEaaaaaaa_ok68.2
def uAOEaaaaaab:Plan:=⟨(1508039/204800),(764039/102400),0,6,4,4,6,7,0,70887359,7823752,1371431141,10000000000,14339090909056,(271092836059/184070371853467648),⟨0,0,0,0,0,0,1463857323,209122475⟩⟩
private theorem uAOEaaaaaab_ok68 : Valid uAOEaaaaaab ∧ Priced uAOEaaaaaab :=
  ub9 uAOEaaaaaab (by decide +kernel) (ub8 uAOEaaaaaab ⟨0,0,0,1463857323,0⟩ ⟨0,0,0,1463857323,0⟩ (by decide +kernel))
theorem uAOEaaaaaab_cover:Covers 4 4 6 7 0 (1508039/204800) (764039/102400):=
  cover_leaf uAOEaaaaaab uAOEaaaaaab_ok68.1 uAOEaaaaaab_ok68.2
theorem uAOEaaaaaa_cover:Covers 4 4 6 7 0 (465/64) (764039/102400):=join uAOEaaaaaaa_cover uAOEaaaaaab_cover
def uAOEaaaaab:Plan:=⟨(764039/102400),(392039/51200),0,6,4,4,6,7,0,70887359,8028952,1356150562,10000000000,14339090909056,(271092836059/182019447257563136),⟨0,0,0,0,0,0,1463857323,209122475⟩⟩
private theorem uAOEaaaaab_ok68 : Valid uAOEaaaaab ∧ Priced uAOEaaaaab :=
  ub9 uAOEaaaaab (by decide +kernel) (ub8 uAOEaaaaab ⟨0,0,0,1463857323,0⟩ ⟨0,0,0,1463857323,0⟩ (by decide +kernel))
theorem uAOEaaaaab_cover:Covers 4 4 6 7 0 (764039/102400) (392039/51200):=
  cover_leaf uAOEaaaaab uAOEaaaaab_ok68.1 uAOEaaaaab_ok68.2
theorem uAOEaaaaa_cover:Covers 4 4 6 7 0 (465/64) (392039/51200):=join uAOEaaaaaa_cover uAOEaaaaab_cover
def uAOEaaaab:Plan:=⟨(392039/51200),(206039/25600),0,6,4,4,6,7,0,70887359,8439350,1333857663,10000000000,14339090909056,(271092836059/179027345003249664),⟨0,0,0,0,0,0,1463857323,209122475⟩⟩
private theorem uAOEaaaab_ok68 : Valid uAOEaaaab ∧ Priced uAOEaaaab :=
  ub9 uAOEaaaab (by decide +kernel) (ub8 uAOEaaaab ⟨0,0,0,1463857323,0⟩ ⟨0,0,0,1463857323,0⟩ (by decide +kernel))
theorem uAOEaaaab_cover:Covers 4 4 6 7 0 (392039/51200) (206039/25600):=
  cover_leaf uAOEaaaab uAOEaaaab_ok68.1 uAOEaaaab_ok68.2
theorem uAOEaaaa_cover:Covers 4 4 6 7 0 (465/64) (206039/25600):=join uAOEaaaaa_cover uAOEaaaab_cover
def uAOEaaab:Plan:=⟨(206039/25600),(113039/12800),0,6,4,4,6,7,0,70887359,9260147,1291400630,10000000000,14339090909056,(271092836059/173328858496368640),⟨0,0,0,0,0,0,1463857323,209122475⟩⟩
private theorem uAOEaaab_ok68 : Valid uAOEaaab ∧ Priced uAOEaaab :=
  ub9 uAOEaaab (by decide +kernel) (ub8 uAOEaaab ⟨0,0,0,1463857323,0⟩ ⟨0,0,0,1463857323,0⟩ (by decide +kernel))
theorem uAOEaaab_cover:Covers 4 4 6 7 0 (206039/25600) (113039/12800):=
  cover_leaf uAOEaaab uAOEaaab_ok68.1 uAOEaaab_ok68.2
theorem uAOEaaa_cover:Covers 4 4 6 7 0 (465/64) (113039/12800):=join uAOEaaaa_cover uAOEaaab_cover
def uAOEaab:Plan:=⟨(113039/12800),(66539/6400),0,6,4,4,6,7,0,70887359,10901740,1208084410,10000000000,14480909100544,(7326833407/4382333641687040),⟨0,0,0,0,0,0,1392045455,198863636⟩⟩
private theorem uAOEaab_ok68 : Valid uAOEaab ∧ Priced uAOEaab :=
  ub9 uAOEaab (by decide +kernel) (ub8 uAOEaab ⟨0,0,0,1392045452,0⟩ ⟨0,0,0,1392045452,0⟩ (by decide +kernel))
theorem uAOEaab_cover:Covers 4 4 6 7 0 (113039/12800) (66539/6400):=
  cover_leaf uAOEaab uAOEaab_ok68.1 uAOEaab_ok68.2
theorem uAOEaa_cover:Covers 4 4 6 7 0 (465/64) (66539/6400):=join uAOEaaa_cover uAOEaab_cover
def uAOEab:Plan:=⟨(66539/6400),(43289/3200),0,6,4,4,6,7,0,70887359,14184926,1074741673,10000000000,14480909100544,(271092836059/144249385536978944),⟨0,0,0,0,0,0,1392045455,198863636⟩⟩
private theorem uAOEab_ok68 : Valid uAOEab ∧ Priced uAOEab :=
  ub9 uAOEab (by decide +kernel) (ub8 uAOEab ⟨0,0,0,1392045452,0⟩ ⟨0,0,0,1392045452,0⟩ (by decide +kernel))
theorem uAOEab_cover:Covers 4 4 6 7 0 (66539/6400) (43289/3200):=
  cover_leaf uAOEab uAOEab_ok68.1 uAOEab_ok68.2
theorem uAOEa_cover:Covers 4 4 6 7 0 (465/64) (43289/3200):=join uAOEaa_cover uAOEab_cover
def uAOEb:Plan:=⟨(43289/3200),(1979/100),0,6,4,4,6,7,0,70887359,20751300,880394031,10000000000,14752727272192,(271092836059/118164486585581568),⟨0,0,0,0,0,0,1320233586,188604798⟩⟩
private theorem uAOEb_ok68 : Valid uAOEb ∧ Priced uAOEb :=
  ub9 uAOEb (by decide +kernel) (ub8 uAOEb ⟨0,0,0,1320233586,0⟩ ⟨0,0,0,1320233586,0⟩ (by decide +kernel))
theorem uAOEb_cover:Covers 4 4 6 7 0 (43289/3200) (1979/100):=
  cover_leaf uAOEb uAOEb_ok68.1 uAOEb_ok68.2
theorem uDY6:Covers 4 4 6 7 0 (465/64) (1979/100):=join uAOEa_cover uAOEb_cover
theorem uBix:Covers 4 4 6 7 0 (71/10) (1979/100):= (join uDY5 uDY6)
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
def uANS:Plan:=⟨(577/50),(298187/25600),2,10,8,6,10,11,0,98768931,12213728,920336329,10000000000,35245588234560,(115770411501/15440681384280064),⟨22467320,0,5616830,0,26304714,31921544,0,510621⟩⟩
private theorem uBLl : Valid uANS ∧ Priced uANS :=
  ub9 uANS (by decide +kernel) (ub8 uANS ⟨0,0,31921544,0,26304713⟩ ⟨5616830,0,26304715,0,26304714⟩ (by decide +kernel))
theorem uDXz:Covers 8 6 10 11 0 (577/50) (298187/25600):=
  cover_leaf uANS uBLl.1 uBLl.2
def uANT:Plan:=⟨(298187/25600),(6019/512),2,10,8,6,10,11,0,98542585,12326901,916869899,10000000000,35242352940480,(2077216080037/276885438109581312),⟨0,0,0,0,26304714,26304714,5616830,510621⟩⟩
private theorem uBLm : Valid uANT ∧ Priced uANT :=
  ub9 uANT (by decide +kernel) (ub8 uANT ⟨0,0,26304714,5616830,26304713⟩ ⟨0,0,26304714,5616830,26304713⟩ (by decide +kernel))
theorem uDX0:Covers 8 6 10 11 0 (298187/25600) (6019/512):=
  cover_leaf uANT uBLm.1 uBLm.2
theorem uDXy:Covers 8 6 10 11 0 (577/50) (6019/512):= (join uDXz uDX0)
def uANU:Plan:=⟨(6019/512),(26633801/2236960),2,10,8,6,10,11,0,98227197,12484595,916869899,10000000000,35242352940480,(4148807924717/553770876219162624),⟨0,0,0,0,26304714,26304714,5616830,510621⟩⟩
private theorem uBLn : Valid uANU ∧ Priced uANU :=
  ub9 uANU (by decide +kernel) (ub8 uANU ⟨0,0,26304714,5616830,26304713⟩ ⟨0,0,26304714,5616830,26304713⟩ (by decide +kernel))
theorem uDX1:Covers 8 6 10 11 0 (6019/512) (26633801/2236960):=
  cover_leaf uANU uBLn.1 uBLn.2
theorem uBiu:Covers 8 6 10 11 0 (577/50) (26633801/2236960):= (join uDXy uDX1)
end ProximityPrize.SubmissionBinaryLower.uje
