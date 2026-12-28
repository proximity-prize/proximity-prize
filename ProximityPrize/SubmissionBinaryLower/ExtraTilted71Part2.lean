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
def uAL0:Plan:=⟨(13631473/1048575),(14081312651/1073740800),2,10,10,6,12,13,0,95700383,13751282,900090311,10000000000,35260000007744,(2724643992931/362424229611700224),⟨78125000,8680556,8680556,0,37522401,4278339839,0,0⟩⟩
private theorem uBKJ : Valid uAL0 ∧ Priced uAL0 :=
  ub9 uAL0 (by decide +kernel) (ub8 uAL0 ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDVq:Covers 10 6 12 13 0 (13631473/1048575) (14081312651/1073740800):=
  cover_leaf uAL0 uBKJ.1 uBKJ.2
def uAL1:Plan:=⟨(14081312651/1073740800),(6773/512),2,10,10,6,12,13,0,95460765,13871091,900090311,10000000000,35260000007744,(907306112727/120808076537233408),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem uBKK : Valid uAL1 ∧ Priced uAL1 :=
  ub9 uAL1 (by decide +kernel) (ub8 uAL1 ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDVr:Covers 10 6 12 13 0 (14081312651/1073740800) (6773/512):=
  cover_leaf uAL1 uBKK.1 uBKK.2
theorem uDVp:Covers 10 6 12 13 0 (13631473/1048575) (6773/512):= (join uDVq uDVr)
def uAMM:Plan:=⟨(6773/512),(6829/512),2,10,10,6,12,13,0,95231389,13985779,896775058,10000000000,35260000007744,(4070445382133/541633998653227008),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem uBKf : Valid uAMM ∧ Priced uAMM :=
  ub9 uAMM (by decide +kernel) (ub8 uAMM ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDWN:Covers 10 6 12 13 0 (6773/512) (6829/512):=
  cover_leaf uAMM uBKf.1 uBKf.2
def uAMN:Plan:=⟨(6829/512),(6885/512),2,10,10,6,12,13,0,95002013,14100467,896775058,10000000000,35260000007744,(4066615949813/541633998653227008),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem uBKg : Valid uAMN ∧ Priced uAMN :=
  ub9 uAMN (by decide +kernel) (ub8 uAMN ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDWO:Covers 10 6 12 13 0 (6829/512) (6885/512):=
  cover_leaf uAMN uBKg.1 uBKg.2
theorem uDWM:Covers 10 6 12 13 0 (6773/512) (6885/512):= (join uDWN uDWO)
def uAMX:Plan:=⟨(6885/512),(3469/256),2,10,10,6,12,13,0,94784925,14209011,893484137,10000000000,35260000007744,(4062991665653/539646348924813312),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem uBKq : Valid uAMX ∧ Priced uAMX :=
  ub9 uAMX (by decide +kernel) (ub8 uAMX ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDWd:Covers 10 6 12 13 0 (6885/512) (3469/256):=
  cover_leaf uAMX uBKq.1 uBKq.2
def uAMY:Plan:=⟨(3469/256),(6991/512),2,10,10,6,12,13,0,94567837,14317555,893484137,10000000000,35260000007744,(4059367381493/539646348924813312),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem uBKr : Valid uAMY ∧ Priced uAMY :=
  ub9 uAMY (by decide +kernel) (ub8 uAMY ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDWe:Covers 10 6 12 13 0 (3469/256) (6991/512):=
  cover_leaf uAMY uBKr.1 uBKr.2
theorem uDWc:Covers 10 6 12 13 0 (6885/512) (6991/512):= (join uDWd uDWe)
def uAMZ:Plan:=⟨(6991/512),(14081/1024),2,10,10,6,12,13,0,94365085,14418931,893484137,10000000000,35260000007744,(1156454767783/154184671121375232),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem uBKs : Valid uAMZ ∧ Priced uAMZ :=
  ub9 uAMZ (by decide +kernel) (ub8 uAMZ ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDWg:Covers 10 6 12 13 0 (6991/512) (14081/1024):=
  cover_leaf uAMZ uBKs.1 uBKs.2
def uAMa:Plan:=⟨(14081/1024),(3545/256),2,10,10,6,12,13,0,94162333,14520307,890217282,10000000000,35260000007744,(8088569908369/1075346469147377664),⟨0,0,0,0,37522401,37522401,0,0⟩⟩
private theorem uBKt : Valid uAMa ∧ Priced uAMa :=
  ub9 uAMa (by decide +kernel) (ub8 uAMa ⟨0,0,37522401,0,37522401⟩ ⟨0,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDWh:Covers 10 6 12 13 0 (14081/1024) (3545/256):=
  cover_leaf uAMa uBKt.1 uBKt.2
theorem uDWf:Covers 10 6 12 13 0 (6991/512) (3545/256):= (join uDWg uDWh)
def uAMb:Plan:=⟨(3545/256),(7139/512),2,12,10,6,12,13,0,105776829,14620659,821161580,10000000000,42780000000000,(643669657073/61995623393525760),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKu : Valid uAMb ∧ Priced uAMb :=
  ub9 uAMb (by decide +kernel) (ub8 uAMb ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWj:Covers 10 6 12 13 0 (3545/256) (7139/512):=
  cover_leaf uAMb uBKu.1 uBKu.2
def uAMc:Plan:=⟨(7139/512),(1797/128),2,12,10,6,12,13,0,105576127,14721010,821161580,10000000000,42780000000000,(857534623789/82660831191367680),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKv : Valid uAMc ∧ Priced uAMc :=
  ub9 uAMc (by decide +kernel) (ub8 uAMc ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWk:Covers 10 6 12 13 0 (7139/512) (1797/128):=
  cover_leaf uAMc uBKv.1 uBKv.2
theorem uDWi:Covers 10 6 12 13 0 (3545/256) (1797/128):= (join uDWj uDWk)
def uAMd:Plan:=⟨(1797/128),(1809/128),2,12,10,6,12,13,0,105379519,14819314,818401370,10000000000,42780000000000,(285619048463/27460993118371840),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKw : Valid uAMd ∧ Priced uAMd :=
  ub9 uAMd (by decide +kernel) (ub8 uAMd ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWm:Covers 10 6 12 13 0 (1797/128) (1809/128):=
  cover_leaf uAMd uBKw.1 uBKw.2
def uAMe:Plan:=⟨(1809/128),(1821/128),2,12,10,6,12,13,0,105182911,14917618,818401370,10000000000,42780000000000,(856179666989/82382979355115520),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKx : Valid uAMe ∧ Priced uAMe :=
  ub9 uAMe (by decide +kernel) (ub8 uAMe ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWn:Covers 10 6 12 13 0 (1809/128) (1821/128):=
  cover_leaf uAMe uBKx.1 uBKx.2
theorem uDWl:Covers 10 6 12 13 0 (1797/128) (1821/128):= (join uDWm uDWn)
def uAMf:Plan:=⟨(1821/128),(14661/1024),2,12,10,6,12,13,0,104992447,15012850,818401370,10000000000,42780000000000,(285174453263/27460993118371840),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKy : Valid uAMf ∧ Priced uAMf :=
  ub9 uAMf (by decide +kernel) (ub8 uAMf ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWp:Covers 10 6 12 13 0 (1821/128) (14661/1024):=
  cover_leaf uAMf uBKy.1 uBKy.2
def uAMg:Plan:=⟨(14661/1024),(7377/512),2,12,10,6,12,13,0,104801983,15108082,815659655,10000000000,42780000000000,(1137508470659/109475985715363840),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKz : Valid uAMg ∧ Priced uAMg :=
  ub9 uAMg (by decide +kernel) (ub8 uAMg ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWq:Covers 10 6 12 13 0 (14661/1024) (7377/512):=
  cover_leaf uAMg uBKz.1 uBKz.2
theorem uDWo:Covers 10 6 12 13 0 (1821/128) (7377/512):= (join uDWp uDWq)
def uAMh:Plan:=⟨(7377/512),(14845/1024),2,12,10,6,12,13,0,104615615,15201266,815659655,10000000000,42780000000000,(1136670001027/109475985715363840),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBK0 : Valid uAMh ∧ Priced uAMh :=
  ub9 uAMh (by decide +kernel) (ub8 uAMh ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWs:Covers 10 6 12 13 0 (7377/512) (14845/1024):=
  cover_leaf uAMh uBK0.1 uBK0.2
def uAMi:Plan:=⟨(14845/1024),(1867/128),2,12,10,6,12,13,0,104429247,15294450,815659655,10000000000,42780000000000,(227166306279/21895197143072768),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBK1 : Valid uAMi ∧ Priced uAMi :=
  ub9 uAMi (by decide +kernel) (ub8 uAMi ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWt:Covers 10 6 12 13 0 (14845/1024) (1867/128):=
  cover_leaf uAMi uBK1.1 uBK1.2
theorem uDWr:Covers 10 6 12 13 0 (7377/512) (1867/128):= (join uDWs uDWt)
def uAMj:Plan:=⟨(1867/128),(15023/1024),2,12,10,6,12,13,0,104251071,15383538,812936248,10000000000,42780000000000,(1135029917571/109110456215404544),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBK2 : Valid uAMj ∧ Priced uAMj :=
  ub9 uAMj (by decide +kernel) (ub8 uAMj ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWv:Covers 10 6 12 13 0 (1867/128) (15023/1024):=
  cover_leaf uAMj uBK2.1 uBK2.2
def uAMk:Plan:=⟨(15023/1024),(7555/512),2,12,10,6,12,13,0,104072895,15472626,812936248,10000000000,42780000000000,(1134228303747/109110456215404544),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBK3 : Valid uAMk ∧ Priced uAMk :=
  ub9 uAMk (by decide +kernel) (ub8 uAMk ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWw:Covers 10 6 12 13 0 (15023/1024) (7555/512):=
  cover_leaf uAMk uBK3.1 uBK3.2
theorem uDWu:Covers 10 6 12 13 0 (1867/128) (7555/512):= (join uDWv uDWw)
def uAMl:Plan:=⟨(7555/512),(1899/128),2,12,10,6,12,13,0,103904959,15556594,812936248,10000000000,42780000000000,(1133472759683/109110456215404544),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBK4 : Valid uAMl ∧ Priced uAMl :=
  ub9 uAMl (by decide +kernel) (ub8 uAMl ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWy:Covers 10 6 12 13 0 (7555/512) (1899/128):=
  cover_leaf uAMl uBK4.1 uBK4.2
def uAMm:Plan:=⟨(1899/128),(7637/512),2,12,10,6,12,13,0,103737023,15640562,810230966,10000000000,42780000000000,(5087032658749/489363117352943616),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBK5 : Valid uAMm ∧ Priced uAMm :=
  ub9 uAMm (by decide +kernel) (ub8 uAMm ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWz:Covers 10 6 12 13 0 (1899/128) (7637/512):=
  cover_leaf uAMm uBK5.1 uBK5.2
theorem uDWx:Covers 10 6 12 13 0 (7555/512) (7637/512):= (join uDWy uDWz)
def uAL2:Plan:=⟨(7637/512),(15353/1024),2,12,10,6,12,13,0,103575231,15721458,810230966,10000000000,42780000000000,(5083821896509/489363117352943616),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKL : Valid uAL2 ∧ Priced uAL2 :=
  ub9 uAL2 (by decide +kernel) (ub8 uAL2 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDVt:Covers 10 6 12 13 0 (7637/512) (15353/1024):=
  cover_leaf uAL2 uBKL.1 uBKL.2
def uAL3:Plan:=⟨(15353/1024),(1929/128),2,12,10,6,12,13,0,103413441,15802353,810230966,10000000000,42780000000000,(5080611173959/489363117352943616),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKM : Valid uAL3 ∧ Priced uAL3 :=
  ub9 uAL3 (by decide +kernel) (ub8 uAL3 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDVu:Covers 10 6 12 13 0 (15353/1024) (1929/128):=
  cover_leaf uAL3 uBKM.1 uBKM.2
theorem uDVs:Covers 10 6 12 13 0 (7637/512) (1929/128):= (join uDVt uDVu)
def uAL4:Plan:=⟨(1929/128),(7753/512),2,12,10,6,12,13,0,103261889,15878129,807543630,10000000000,42780000000000,(5077603624519/487740020757626880),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKN : Valid uAL4 ∧ Priced uAL4 :=
  ub9 uAL4 (by decide +kernel) (ub8 uAL4 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDVw:Covers 10 6 12 13 0 (1929/128) (7753/512):=
  cover_leaf uAL4 uBKN.1 uBKN.2
def uAL5:Plan:=⟨(7753/512),(3895/256),2,12,10,6,12,13,0,103110337,15953905,807543630,10000000000,42780000000000,(5074596075079/487740020757626880),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKO : Valid uAL5 ∧ Priced uAL5 :=
  ub9 uAL5 (by decide +kernel) (ub8 uAL5 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDVx:Covers 10 6 12 13 0 (7753/512) (3895/256):=
  cover_leaf uAL5 uBKO.1 uBKO.2
theorem uDVv:Covers 10 6 12 13 0 (1929/128) (3895/256):= (join uDVw uDVx)
def uAL6:Plan:=⟨(3895/256),(489/32),2,12,10,6,12,13,0,102971073,16023537,807543630,10000000000,42780000000000,(5071832380999/487740020757626880),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKP : Valid uAL6 ∧ Priced uAL6 :=
  ub9 uAL6 (by decide +kernel) (ub8 uAL6 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDVz:Covers 10 6 12 13 0 (3895/256) (489/32):=
  cover_leaf uAL6 uBKP.1 uBKP.2
def uAL7:Plan:=⟨(489/32),(3929/256),2,12,10,6,12,13,0,102831809,16093169,807543630,10000000000,42780000000000,(5069068686919/487740020757626880),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKQ : Valid uAL7 ∧ Priced uAL7 :=
  ub9 uAL7 (by decide +kernel) (ub8 uAL7 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDV0:Covers 10 6 12 13 0 (489/32) (3929/256):=
  cover_leaf uAL7 uBKQ.1 uBKQ.2
theorem uDVy:Covers 10 6 12 13 0 (3895/256) (3929/256):= (join uDVz uDV0)
def uAL8:Plan:=⟨(3929/256),(15779/1024),2,12,10,6,12,13,0,102702785,16157681,804874062,10000000000,42780000000000,(10113042308129/972255311349940224),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKR : Valid uAL8 ∧ Priced uAL8 :=
  ub9 uAL8 (by decide +kernel) (ub8 uAL8 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDV2:Covers 10 6 12 13 0 (3929/256) (15779/1024):=
  cover_leaf uAL8 uBKR.1 uBKR.2
def uAL9:Plan:=⟨(15779/1024),(7921/512),2,12,10,6,12,13,0,102573761,16222193,804874062,10000000000,42780000000000,(10108029919265/972255311349940224),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKS : Valid uAL9 ∧ Priced uAL9 :=
  ub9 uAL9 (by decide +kernel) (ub8 uAL9 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDV3:Covers 10 6 12 13 0 (15779/1024) (7921/512):=
  cover_leaf uAL9 uBKS.1 uBKS.2
theorem uDV1:Covers 10 6 12 13 0 (3929/256) (7921/512):= (join uDV2 uDV3)
def uAMA:Plan:=⟨(7921/512),(15901/1024),2,12,10,6,12,13,0,102452929,16282609,804874062,10000000000,42780000000000,(10103335777313/972255311349940224),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKT : Valid uAMA ∧ Priced uAMA :=
  ub9 uAMA (by decide +kernel) (ub8 uAMA ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDV5:Covers 10 6 12 13 0 (7921/512) (15901/1024):=
  cover_leaf uAMA uBKT.1 uBKT.2
def uAMB:Plan:=⟨(15901/1024),(1995/128),2,12,10,6,12,13,0,102332097,16343025,804874062,10000000000,42780000000000,(348229021909/33526045218963456),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKU : Valid uAMB ∧ Priced uAMB :=
  ub9 uAMB (by decide +kernel) (ub8 uAMB ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDV6:Covers 10 6 12 13 0 (15901/1024) (1995/128):=
  cover_leaf uAMB uBKU.1 uBKU.2
theorem uDV4:Covers 10 6 12 13 0 (7921/512) (1995/128):= (join uDV5 uDV6)
def uAMC:Plan:=⟨(1995/128),(8007/512),2,12,10,6,12,13,0,102221505,16398321,802222086,10000000000,42780000000000,(10094345302049/969051831609065472),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKV : Valid uAMC ∧ Priced uAMC :=
  ub9 uAMC (by decide +kernel) (ub8 uAMC ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDV8:Covers 10 6 12 13 0 (1995/128) (8007/512):=
  cover_leaf uAMC uBKV.1 uBKV.2
def uAMD:Plan:=⟨(8007/512),(4017/256),2,12,10,6,12,13,0,102110913,16453617,802222086,10000000000,42780000000000,(10090048968737/969051831609065472),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKW : Valid uAMD ∧ Priced uAMD :=
  ub9 uAMD (by decide +kernel) (ub8 uAMD ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDV9:Covers 10 6 12 13 0 (8007/512) (4017/256):=
  cover_leaf uAMD uBKW.1 uBKW.2
theorem uDV7:Covers 10 6 12 13 0 (1995/128) (4017/256):= (join uDV8 uDV9)
def uAME:Plan:=⟨(4017/256),(16129/1024),1,10,10,6,12,13,0,80530992,16516081,927521658,10000000000,27979473682816,(32557602037/7780615600472064),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private theorem uBKX : Valid uAME ∧ Priced uAME :=
  ub9 uAME (by decide +kernel) (ub8 uAME ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWB:Covers 10 6 12 13 0 (4017/256) (16129/1024):=
  cover_leaf uAME uBKX.1 uBKX.2
def uAMF:Plan:=⟨(16129/1024),(8095/512),1,10,10,6,12,13,0,80468528,16578545,927521658,10000000000,27979473682816,(292925995037/70025540404248576),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private theorem uBKY : Valid uAMF ∧ Priced uAMF :=
  ub9 uAMF (by decide +kernel) (ub8 uAMF ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWC:Covers 10 6 12 13 0 (16129/1024) (8095/512):=
  cover_leaf uAMF uBKY.1 uBKY.2
theorem uDWA:Covers 10 6 12 13 0 (4017/256) (8095/512):= (join uDWB uDWC)
def uAMG:Plan:=⟨(8095/512),(4065/256),1,10,10,6,12,13,0,80396848,16650225,924001649,10000000000,27979473682816,(292819935517/69759788623331328),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private theorem uBKZ : Valid uAMG ∧ Priced uAMG :=
  ub9 uAMG (by decide +kernel) (ub8 uAMG ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWE:Covers 10 6 12 13 0 (8095/512) (4065/256):=
  cover_leaf uAMG uBKZ.1 uBKZ.2
def uAMH:Plan:=⟨(4065/256),(8165/512),1,10,10,6,12,13,0,80325168,16721905,924001649,10000000000,27979473682816,(97571291999/23253262874443776),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private theorem uBKa : Valid uAMH ∧ Priced uAMH :=
  ub9 uAMH (by decide +kernel) (ub8 uAMH ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWF:Covers 10 6 12 13 0 (4065/256) (8165/512):=
  cover_leaf uAMH uBKa.1 uBKa.2
theorem uDWD:Covers 10 6 12 13 0 (8095/512) (8165/512):= (join uDWE uDWF)
def uAMI:Plan:=⟨(8165/512),(8205/512),1,10,10,6,12,13,0,80243249,16803824,920508256,10000000000,27979473682816,(36574083313/8687005785391104),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private theorem uBKb : Valid uAMI ∧ Priced uAMI :=
  ub9 uAMI (by decide +kernel) (ub8 uAMI ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWH:Covers 10 6 12 13 0 (8165/512) (8205/512):=
  cover_leaf uAMI uBKb.1 uBKb.2
def uAMJ:Plan:=⟨(8205/512),(8245/512),1,10,10,6,12,13,0,80161329,16885744,920508256,10000000000,27979473682816,(12186310651/2895668595130368),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private theorem uBKc : Valid uAMJ ∧ Priced uAMJ :=
  ub9 uAMJ (by decide +kernel) (ub8 uAMJ ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWI:Covers 10 6 12 13 0 (8205/512) (8245/512):=
  cover_leaf uAMJ uBKc.1 uBKc.2
theorem uDWG:Covers 10 6 12 13 0 (8165/512) (8245/512):= (join uDWH uDWI)
def uAMK:Plan:=⟨(8245/512),(16579/1024),1,10,10,6,12,13,0,80070193,16976880,917041179,10000000000,27979473682816,(36542076065/8654286341799936),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private theorem uBKd : Valid uAMK ∧ Priced uAMK :=
  ub9 uAMK (by decide +kernel) (ub8 uAMK ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWK:Covers 10 6 12 13 0 (8245/512) (16579/1024):=
  cover_leaf uAMK uBKd.1 uBKd.2
def uAML:Plan:=⟨(16579/1024),(4167/256),1,10,10,6,12,13,0,79979057,17068016,917041179,10000000000,27979473682816,(36525220177/8654286341799936),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private theorem uBKe : Valid uAML ∧ Priced uAML :=
  ub9 uAML (by decide +kernel) (ub8 uAML ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWL:Covers 10 6 12 13 0 (16579/1024) (4167/256):=
  cover_leaf uAML uBKe.1 uBKe.2
theorem uDWJ:Covers 10 6 12 13 0 (8245/512) (4167/256):= (join uDWK uDWL)
def uAMO:Plan:=⟨(4167/256),(8383/512),1,10,10,6,12,13,0,79878705,17168368,913600121,10000000000,27979473682816,(4056295529/957979160477696),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private theorem uBKh : Valid uAMO ∧ Priced uAMO :=
  ub9 uAMO (by decide +kernel) (ub8 uAMO ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWQ:Covers 10 6 12 13 0 (4167/256) (8383/512):=
  cover_leaf uAMO uBKh.1 uBKh.2
def uAMP:Plan:=⟨(8383/512),(527/32),1,10,10,6,12,13,0,79778353,17268720,913600121,10000000000,27979473682816,(36488099345/8621812444299264),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private theorem uBKi : Valid uAMP ∧ Priced uAMP :=
  ub9 uAMP (by decide +kernel) (ub8 uAMP ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWR:Covers 10 6 12 13 0 (8383/512) (527/32):=
  cover_leaf uAMP uBKi.1 uBKi.2
theorem uDWP:Covers 10 6 12 13 0 (4167/256) (527/32):= (join uDWQ uDWR)
def uAMQ:Plan:=⟨(527/32),(4243/256),1,10,10,6,12,13,0,79667761,17379312,910184790,10000000000,27979473682816,(931212798779/219893282233122816),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private theorem uBKj : Valid uAMQ ∧ Priced uAMQ :=
  ub9 uAMQ (by decide +kernel) (ub8 uAMQ ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWT:Covers 10 6 12 13 0 (527/32) (4243/256):=
  cover_leaf uAMQ uBKj.1 uBKj.2
def uAMR:Plan:=⟨(4243/256),(2135/128),1,10,10,6,12,13,0,79557169,17489904,906794900,10000000000,27979473682816,(930703522619/219074312231976960),⟨0,0,0,0,0,0,448419225,34493787⟩⟩
private theorem uBKk : Valid uAMR ∧ Priced uAMR :=
  ub9 uAMR (by decide +kernel) (ub8 uAMR ⟨0,0,0,448419225,0⟩ ⟨0,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWU:Covers 10 6 12 13 0 (4243/256) (2135/128):=
  cover_leaf uAMR uBKk.1 uBKk.2
theorem uDWS:Covers 10 6 12 13 0 (527/32) (2135/128):= (join uDWT uDWU)
def uAMS:Plan:=⟨(2135/128),(17209/1024),1,10,10,6,12,13,0,79425073,17622000,906794900,10000000000,27979473682816,(930095220539/219074312231976960),⟨0,0,0,0,0,0,448419225,34493787⟩⟩
private theorem uBKl : Valid uAMS ∧ Priced uAMS :=
  ub9 uAMS (by decide +kernel) (ub8 uAMS ⟨0,0,0,448419225,0⟩ ⟨0,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWW:Covers 10 6 12 13 0 (2135/128) (17209/1024):=
  cover_leaf uAMS uBKl.1 uBKl.2
def uAMT:Plan:=⟨(17209/1024),(8669/512),1,10,10,6,12,13,0,79292977,17754096,903430166,10000000000,27979473682816,(4647434592295/1091307098584645632),⟨0,0,0,0,0,0,448419225,34493787⟩⟩
private theorem uBKm : Valid uAMT ∧ Priced uAMT :=
  ub9 uAMT (by decide +kernel) (ub8 uAMT ⟨0,0,0,448419225,0⟩ ⟨0,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWX:Covers 10 6 12 13 0 (17209/1024) (8669/512):=
  cover_leaf uAMT uBKm.1 uBKm.2
theorem uDWV:Covers 10 6 12 13 0 (2135/128) (8669/512):= (join uDWW uDWX)
def uAMU:Plan:=⟨(8669/512),(8745/512),1,10,10,6,12,13,0,79137330,17909743,900090311,10000000000,27979473682816,(4643850821545/1087272688835100672),⟨0,0,0,0,0,0,448419225,34493787⟩⟩
private theorem uBKn : Valid uAMU ∧ Priced uAMU :=
  ub9 uAMU (by decide +kernel) (ub8 uAMU ⟨0,0,0,448419225,0⟩ ⟨0,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWZ:Covers 10 6 12 13 0 (8669/512) (8745/512):=
  cover_leaf uAMU uBKn.1 uBKn.2
def uAMV:Plan:=⟨(8745/512),(8821/512),1,10,10,6,12,13,0,78981682,18065391,896775058,10000000000,27979473682816,(4640267026345/1083267997306454016),⟨0,0,0,0,0,0,448419225,34493787⟩⟩
private theorem uBKo : Valid uAMV ∧ Priced uAMV :=
  ub9 uAMV (by decide +kernel) (ub8 uAMV ⟨0,0,0,448419225,0⟩ ⟨0,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWa:Covers 10 6 12 13 0 (8745/512) (8821/512):=
  cover_leaf uAMV uBKo.1 uBKo.2
theorem uDWY:Covers 10 6 12 13 0 (8669/512) (8821/512):= (join uDWZ uDWa)
def uAMW:Plan:=⟨(8821/512),(80740271/4194300),0,6,10,6,12,13,0,70891199,20185068,893484137,10000000000,20364210557440,(271100640219/119921410872180736),⟨0,0,0,0,0,0,1265076754,97313596⟩⟩
private theorem uBKp : Valid uAMW ∧ Priced uAMW :=
  ub9 uAMW (by decide +kernel) (ub8 uAMW ⟨0,0,0,1265076748,0⟩ ⟨0,0,0,1265076748,0⟩ (by decide +kernel))
theorem uDWb:Covers 10 6 12 13 0 (8821/512) (80740271/4194300):=
  cover_leaf uAMW uBKp.1 uBKp.2
theorem uBiq:Covers 10 6 12 13 0 (13631473/1048575) (80740271/4194300):= (join (join (join (join uDVp (join uDWM uDWc)) (join uDWf (join uDWi uDWl))) (join (join uDWo (join uDWr uDWu)) (join uDWx (join uDVs uDVv)))) (join (join (join uDVy (join uDV1 uDV4)) (join uDV7 (join uDWA uDWD))) (join (join uDWG (join uDWJ uDWP)) (join (join uDWS uDWV) (join uDWY uDWb)))))
def uAMn:Plan:=⟨(661/50),(341241/25600),2,10,10,8,12,13,0,95248509,13977219,896775058,10000000000,35260000007744,(4070731200533/541633998653227008),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem uBK6 : Valid uAMn ∧ Priced uAMn :=
  ub9 uAMn (by decide +kernel) (ub8 uAMn ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDW1:Covers 10 8 12 13 0 (661/50) (341241/25600):=
  cover_leaf uAMn uBK6.1 uBK6.2
def uAMo:Plan:=⟨(341241/25600),(6881/512),2,10,10,8,12,13,0,95018397,14092275,896775058,10000000000,35260000007744,(4066889480693/541633998653227008),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem uBK7 : Valid uAMo ∧ Priced uAMo :=
  ub9 uAMo (by decide +kernel) (ub8 uAMo ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDW2:Covers 10 8 12 13 0 (341241/25600) (6881/512):=
  cover_leaf uAMo uBK7.1 uBK7.2
theorem uDW0:Covers 10 8 12 13 0 (661/50) (6881/512):= (join uDW1 uDW2)
def uAMs:Plan:=⟨(6881/512),(3467/256),2,10,10,8,12,13,0,94801309,14200819,893484137,10000000000,35260000007744,(4063265196533/539646348924813312),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem uBLB : Valid uAMs ∧ Priced uAMs :=
  ub9 uAMs (by decide +kernel) (ub8 uAMs ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDW8:Covers 10 8 12 13 0 (6881/512) (3467/256):=
  cover_leaf uAMs uBLB.1 uBLB.2
def uAMt:Plan:=⟨(3467/256),(6987/512),2,10,10,8,12,13,0,94584221,14309363,893484137,10000000000,35260000007744,(4059640912373/539646348924813312),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem uBLC : Valid uAMt ∧ Priced uAMt :=
  ub9 uAMt (by decide +kernel) (ub8 uAMt ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDW9:Covers 10 8 12 13 0 (3467/256) (6987/512):=
  cover_leaf uAMt uBLC.1 uBLC.2
theorem uDW7:Covers 10 8 12 13 0 (6881/512) (6987/512):= (join uDW8 uDW9)
def uAMu:Plan:=⟨(6987/512),(14073/1024),2,10,10,8,12,13,0,94381469,14410739,893484137,10000000000,35260000007744,(4056255967733/539646348924813312),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem uBLD : Valid uAMu ∧ Priced uAMu :=
  ub9 uAMu (by decide +kernel) (ub8 uAMu ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDXB:Covers 10 8 12 13 0 (6987/512) (14073/1024):=
  cover_leaf uAMu uBLD.1 uBLD.2
def uAMv:Plan:=⟨(14073/1024),(3543/256),2,10,10,8,12,13,0,94178717,14512115,890217282,10000000000,35260000007744,(8089104329873/1075346469147377664),⟨0,0,0,0,37522401,37522401,0,0⟩⟩
private theorem uBLE : Valid uAMv ∧ Priced uAMv :=
  ub9 uAMv (by decide +kernel) (ub8 uAMv ⟨0,0,37522401,0,37522401⟩ ⟨0,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDXC:Covers 10 8 12 13 0 (14073/1024) (3543/256):=
  cover_leaf uAMv uBLE.1 uBLE.2
theorem uDXA:Covers 10 8 12 13 0 (6987/512) (3543/256):= (join uDXB uDXC)
def uAMw:Plan:=⟨(3543/256),(7135/512),2,12,10,8,12,13,0,105793213,14612467,821161580,10000000000,42780000000000,(71523555497/6888402599280640),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLF : Valid uAMw ∧ Priced uAMw :=
  ub9 uAMw (by decide +kernel) (ub8 uAMw ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXE:Covers 10 8 12 13 0 (3543/256) (7135/512):=
  cover_leaf uAMw uBLF.1 uBLF.2
def uAMx:Plan:=⟨(7135/512),(449/32),2,12,10,8,12,13,0,105592511,14712818,821161580,10000000000,42780000000000,(2572773240967/247982493574103040),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLG : Valid uAMx ∧ Priced uAMx :=
  ub9 uAMx (by decide +kernel) (ub8 uAMx ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXF:Covers 10 8 12 13 0 (7135/512) (449/32):=
  cover_leaf uAMx uBLG.1 uBLG.2
theorem uDXD:Covers 10 8 12 13 0 (3543/256) (449/32):= (join uDXE uDXF)
def uAMy:Plan:=⟨(449/32),(113/8),2,12,10,8,12,13,0,105395903,14811122,818401370,10000000000,42780000000000,(2570740805767/247148938065346560),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLH : Valid uAMy ∧ Priced uAMy :=
  ub9 uAMy (by decide +kernel) (ub8 uAMy ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXH:Covers 10 8 12 13 0 (449/32) (113/8):=
  cover_leaf uAMy uBLH.1 uBLH.2
def uAMz:Plan:=⟨(113/8),(455/32),2,12,10,8,12,13,0,105199295,14909426,818401370,10000000000,42780000000000,(2568708370567/247148938065346560),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLI : Valid uAMz ∧ Priced uAMz :=
  ub9 uAMz (by decide +kernel) (ub8 uAMz ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXI:Covers 10 8 12 13 0 (113/8) (455/32):=
  cover_leaf uAMz uBLI.1 uBLI.2
theorem uDXG:Covers 10 8 12 13 0 (449/32) (455/32):= (join uDXH uDXI)
def uAM0:Plan:=⟨(455/32),(14653/1024),2,12,10,8,12,13,0,105008831,15004658,818401370,10000000000,42780000000000,(2566739448967/247148938065346560),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLJ : Valid uAM0 ∧ Priced uAM0 :=
  ub9 uAM0 (by decide +kernel) (ub8 uAM0 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXK:Covers 10 8 12 13 0 (455/32) (14653/1024):=
  cover_leaf uAM0 uBLJ.1 uBLJ.2
def uAM1:Plan:=⟨(14653/1024),(7373/512),2,12,10,8,12,13,0,104818367,15099890,815659655,10000000000,42780000000000,(227516436455/21895197143072768),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLK : Valid uAM1 ∧ Priced uAM1 :=
  ub9 uAM1 (by decide +kernel) (ub8 uAM1 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXL:Covers 10 8 12 13 0 (14653/1024) (7373/512):=
  cover_leaf uAM1 uBLK.1 uBLK.2
theorem uDXJ:Covers 10 8 12 13 0 (455/32) (7373/512):= (join uDXK uDXL)
def uAM2:Plan:=⟨(7373/512),(14837/1024),2,12,10,8,12,13,0,104631999,15193074,815659655,10000000000,42780000000000,(1136743712643/109475985715363840),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLL : Valid uAM2 ∧ Priced uAM2 :=
  ub9 uAM2 (by decide +kernel) (ub8 uAM2 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXN:Covers 10 8 12 13 0 (7373/512) (14837/1024):=
  cover_leaf uAM2 uBLL.1 uBLL.2
def uAM3:Plan:=⟨(14837/1024),(933/64),2,12,10,8,12,13,0,104445631,15286258,815659655,10000000000,42780000000000,(1135905243011/109475985715363840),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLM : Valid uAM3 ∧ Priced uAM3 :=
  ub9 uAM3 (by decide +kernel) (ub8 uAM3 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXO:Covers 10 8 12 13 0 (14837/1024) (933/64):=
  cover_leaf uAM3 uBLM.1 uBLM.2
theorem uDXM:Covers 10 8 12 13 0 (7373/512) (933/64):= (join uDXN uDXO)
def uAM4:Plan:=⟨(933/64),(15015/1024),2,12,10,8,12,13,0,104267455,15375346,812936248,10000000000,42780000000000,(1135103629187/109110456215404544),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLN : Valid uAM4 ∧ Priced uAM4 :=
  ub9 uAM4 (by decide +kernel) (ub8 uAM4 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXQ:Covers 10 8 12 13 0 (933/64) (15015/1024):=
  cover_leaf uAM4 uBLN.1 uBLN.2
def uAM5:Plan:=⟨(15015/1024),(7551/512),2,12,10,8,12,13,0,104089279,15464434,812936248,10000000000,42780000000000,(1134302015363/109110456215404544),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLO : Valid uAM5 ∧ Priced uAM5 :=
  ub9 uAM5 (by decide +kernel) (ub8 uAM5 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXR:Covers 10 8 12 13 0 (15015/1024) (7551/512):=
  cover_leaf uAM5 uBLO.1 uBLO.2
theorem uDXP:Covers 10 8 12 13 0 (933/64) (7551/512):= (join uDXQ uDXR)
def uAM6:Plan:=⟨(7551/512),(15203/1024),1,10,10,8,12,13,0,81479215,15567858,945531803,10000000000,27055714296832,(4723337430961/1142164173153632256),⟨0,0,0,0,0,0,553488757,42576058⟩⟩
private theorem uBLP : Valid uAM6 ∧ Priced uAM6 :=
  ub9 uAM6 (by decide +kernel) (ub8 uAM6 ⟨0,0,0,553488754,0⟩ ⟨0,0,0,553488754,0⟩ (by decide +kernel))
theorem uDXT:Covers 10 8 12 13 0 (7551/512) (15203/1024):=
  cover_leaf uAM6 uBLP.1 uBLP.2
def uAM7:Plan:=⟨(15203/1024),(1913/128),1,10,10,8,12,13,0,81375791,15671282,945531803,10000000000,27055714296832,(4720824900017/1142164173153632256),⟨0,0,0,0,0,0,553488757,42576058⟩⟩
private theorem uBLQ : Valid uAM7 ∧ Priced uAM7 :=
  ub9 uAM7 (by decide +kernel) (ub8 uAM7 ⟨0,0,0,553488754,0⟩ ⟨0,0,0,553488754,0⟩ (by decide +kernel))
theorem uDXU:Covers 10 8 12 13 0 (15203/1024) (1913/128):=
  cover_leaf uAM7 uBLQ.1 uBLQ.2
theorem uDXS:Covers 10 8 12 13 0 (7551/512) (1913/128):= (join uDXT uDXU)
def uAM8:Plan:=⟨(1913/128),(7713/512),1,10,10,8,12,13,0,81250864,15796209,941874037,10000000000,27055714296832,(1179447496861/284436434943737856),⟨0,0,0,0,0,0,553488757,42576058⟩⟩
private theorem uBLR : Valid uAM8 ∧ Priced uAM8 :=
  ub9 uAM8 (by decide +kernel) (ub8 uAM8 ⟨0,0,0,553488754,0⟩ ⟨0,0,0,553488754,0⟩ (by decide +kernel))
theorem uDXW:Covers 10 8 12 13 0 (1913/128) (7713/512):=
  cover_leaf uAM8 uBLR.1 uBLR.2
def uAM9:Plan:=⟨(7713/512),(3887/256),1,10,10,8,12,13,0,81125936,15921137,938244461,10000000000,27055714296832,(1178688762269/283340339694010368),⟨0,0,0,0,0,0,553488757,42576058⟩⟩
private theorem uBLS : Valid uAM9 ∧ Priced uAM9 :=
  ub9 uAM9 (by decide +kernel) (ub8 uAM9 ⟨0,0,0,553488754,0⟩ ⟨0,0,0,553488754,0⟩ (by decide +kernel))
theorem uDXX:Covers 10 8 12 13 0 (7713/512) (3887/256):=
  cover_leaf uAM9 uBLS.1 uBLS.2
theorem uDXV:Covers 10 8 12 13 0 (1913/128) (3887/256):= (join uDXW uDXX)
def uAMp:Plan:=⟨(3887/256),(15693/1024),1,10,10,8,12,13,0,80977456,16069617,934642752,10000000000,27055714296832,(1177786987549/282252659996491776),⟨0,0,0,0,0,0,553488757,42576058⟩⟩
private theorem uBK8 : Valid uAMp ∧ Priced uAMp :=
  ub9 uAMp (by decide +kernel) (ub8 uAMp ⟨0,0,0,553488754,0⟩ ⟨0,0,0,553488754,0⟩ (by decide +kernel))
theorem uDW4:Covers 10 8 12 13 0 (3887/256) (15693/1024):=
  cover_leaf uAMp uBK8.1 uBK8.2
def uAMq:Plan:=⟨(15693/1024),(7919/512),1,10,10,8,12,13,0,80828976,16218097,934642752,10000000000,27055714296832,(392295070943/94084219998830592),⟨0,0,0,0,0,0,553488757,42576058⟩⟩
private theorem uBK9 : Valid uAMq ∧ Priced uAMq :=
  ub9 uAMq (by decide +kernel) (ub8 uAMq ⟨0,0,0,553488754,0⟩ ⟨0,0,0,553488754,0⟩ (by decide +kernel))
theorem uDW5:Covers 10 8 12 13 0 (15693/1024) (7919/512):=
  cover_leaf uAMq uBK9.1 uBK9.2
theorem uDW3:Covers 10 8 12 13 0 (3887/256) (7919/512):= (join uDW4 uDW5)
def uAMr:Plan:=⟨(7919/512),(45088721/2796200),0,6,10,8,12,13,0,70891199,16908271,983735140,10000000000,19234285723648,(271100640219/132034695444561920),⟨0,0,0,0,0,0,1214451058,93419312⟩⟩
private theorem uBLA : Valid uAMr ∧ Priced uAMr :=
  ub9 uAMr (by decide +kernel) (ub8 uAMr ⟨0,0,0,1214451056,0⟩ ⟨0,0,0,1214451056,0⟩ (by decide +kernel))
theorem uDW6:Covers 10 8 12 13 0 (7919/512) (45088721/2796200):=
  cover_leaf uAMr uBLA.1 uBLA.2
theorem uBir:Covers 10 8 12 13 0 (661/50) (45088721/2796200):= (join (join (join uDW0 (join uDW7 uDXA)) (join uDXD (join uDXG uDXJ))) (join (join uDXM (join uDXP uDXS)) (join uDXV (join uDW3 uDW6))))
def uANA:Plan:=⟨(701/50),(141/10),2,10,12,12,13,14,0,93633131,14784908,886974229,10000000000,35260000002560,(2017827033233/267857248074596352),⟨0,0,0,0,38773148,38773148,0,0⟩⟩
private theorem uBLT : Valid uANA ∧ Priced uANA :=
  ub9 uANA (by decide +kernel) (ub8 uANA ⟨0,0,38773148,0,38773148⟩ ⟨0,0,38773148,0,38773148⟩ (by decide +kernel))
theorem uDXY:Covers 12 12 13 14 0 (701/50) (141/10):=
  cover_leaf uANA uBLT.1 uBLT.2
theorem uBis:Covers 12 12 13 14 0 (701/50) (141/10):= uDXY
def uANB:Plan:=⟨(141/10),(36333/2560),2,12,12,12,13,14,0,105254181,14881983,818401370,10000000000,42780000000000,(1867206217/179614053826560),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLU : Valid uANB ∧ Priced uANB :=
  ub9 uANB (by decide +kernel) (ub8 uANB ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXa:Covers 12 12 13 14 0 (141/10) (36333/2560):=
  cover_leaf uANB uBLU.1 uBLU.2
def uANC:Plan:=⟨(36333/2560),(3657/256),2,12,12,12,13,14,0,105060031,14979058,818401370,10000000000,42780000000000,(855756242989/82382979355115520),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLV : Valid uANC ∧ Priced uANC :=
  ub9 uANC (by decide +kernel) (ub8 uANC ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXb:Covers 12 12 13 14 0 (36333/2560) (3657/256):=
  cover_leaf uANC uBLV.1 uBLV.2
theorem uDXZ:Covers 12 12 13 14 0 (141/10) (3657/256):= (join uDXa uDXb)
def uAND:Plan:=⟨(3657/256),(14721/1024),2,12,12,12,13,14,0,104869567,15074290,815659655,10000000000,42780000000000,(855099935789/82106989286522880),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLW : Valid uAND ∧ Priced uAND :=
  ub9 uAND (by decide +kernel) (ub8 uAND ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXd:Covers 12 12 13 14 0 (3657/256) (14721/1024):=
  cover_leaf uAND uBLW.1 uBLW.2
def uANE:Plan:=⟨(14721/1024),(7407/512),2,12,12,12,13,14,0,104679103,15169522,815659655,10000000000,42780000000000,(1136955633539/109475985715363840),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLX : Valid uANE ∧ Priced uANE :=
  ub9 uANE (by decide +kernel) (ub8 uANE ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXe:Covers 12 12 13 14 0 (14721/1024) (7407/512):=
  cover_leaf uANE uBLX.1 uBLX.2
theorem uDXc:Covers 12 12 13 14 0 (3657/256) (7407/512):= (join uDXd uDXe)
def uANF:Plan:=⟨(7407/512),(1863/128),2,12,12,12,13,14,0,104494783,15261682,815659655,10000000000,42780000000000,(1136126377859/109475985715363840),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLY : Valid uANF ∧ Priced uANF :=
  ub9 uANF (by decide +kernel) (ub8 uANF ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXg:Covers 12 12 13 14 0 (7407/512) (1863/128):=
  cover_leaf uANF uBLY.1 uBLY.2
def uANG:Plan:=⟨(1863/128),(7497/512),2,12,12,12,13,14,0,104310463,15353842,812936248,10000000000,42780000000000,(1135297122179/109110456215404544),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLZ : Valid uANG ∧ Priced uANG :=
  ub9 uANG (by decide +kernel) (ub8 uANG ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXh:Covers 12 12 13 14 0 (1863/128) (7497/512):=
  cover_leaf uANG uBLZ.1 uBLZ.2
theorem uDXf:Covers 12 12 13 14 0 (7407/512) (7497/512):= (join uDXg uDXh)
def uANH:Plan:=⟨(7497/512),(1885/128),2,12,12,12,13,14,0,104134335,15441906,812936248,10000000000,42780000000000,(1134504722307/109110456215404544),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLa : Valid uANH ∧ Priced uANH :=
  ub9 uANH (by decide +kernel) (ub8 uANH ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXj:Covers 12 12 13 14 0 (7497/512) (1885/128):=
  cover_leaf uANH uBLa.1 uBLa.2
def uANI:Plan:=⟨(1885/128),(7583/512),2,12,12,12,13,14,0,103958207,15529970,812936248,10000000000,42780000000000,(1133712322435/109110456215404544),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLb : Valid uANI ∧ Priced uANI :=
  ub9 uANI (by decide +kernel) (ub8 uANI ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXk:Covers 12 12 13 14 0 (1885/128) (7583/512):=
  cover_leaf uANI uBLb.1 uBLb.2
theorem uDXi:Covers 12 12 13 14 0 (7497/512) (7583/512):= (join uDXj uDXk)
def uANJ:Plan:=⟨(7583/512),(15251/1024),1,10,12,12,13,14,0,81430063,15617010,945531803,10000000000,27725769230848,(4722143356849/1142164173153632256),⟨2625868056,238715278,238715278,0,0,352897970,0,25206998⟩⟩
private theorem uBLc : Valid uANJ ∧ Priced uANJ :=
  ub9 uANJ (by decide +kernel) (ub8 uANJ ⟨0,0,352897970,0,0⟩ ⟨238715278,0,352897970,0,0⟩ (by decide +kernel))
theorem uDXm:Covers 12 12 13 14 0 (7583/512) (15251/1024):=
  cover_leaf uANJ uBLc.1 uBLc.2
def uANK:Plan:=⟨(15251/1024),(1917/128),1,10,12,12,13,14,0,81343023,15704050,945531803,10000000000,27725769230848,(1573342950203/380721391051210752),⟨2625868056,238715278,238715278,0,0,352897970,0,25206998⟩⟩
private theorem uBLd : Valid uANK ∧ Priced uANK :=
  ub9 uANK (by decide +kernel) (ub8 uANK ⟨0,0,352897970,0,0⟩ ⟨238715278,0,352897970,0,0⟩ (by decide +kernel))
theorem uDXn:Covers 12 12 13 14 0 (15251/1024) (1917/128):=
  cover_leaf uANK uBLd.1 uBLd.2
theorem uDXl:Covers 12 12 13 14 0 (7583/512) (1917/128):= (join uDXm uDXn)
def uANL:Plan:=⟨(1917/128),(965/64),1,10,12,12,13,14,0,81236528,15810545,941874037,10000000000,27725769230848,(1179360428957/284436434943737856),⟨2625868056,238715278,238715278,0,0,352897970,0,25206998⟩⟩
private theorem uBLe : Valid uANL ∧ Priced uANL :=
  ub9 uANL (by decide +kernel) (ub8 uANL ⟨0,0,352897970,0,0⟩ ⟨238715278,0,352897970,0,0⟩ (by decide +kernel))
theorem uDXp:Covers 12 12 13 14 0 (1917/128) (965/64):=
  cover_leaf uANL uBLe.1 uBLe.2
def uANM:Plan:=⟨(965/64),(1943/128),1,10,12,12,13,14,0,81130032,15917041,938244461,10000000000,27725769230848,(392904546271/94446779898003456),⟨2625868056,238715278,238715278,0,0,352897970,0,25206998⟩⟩
private theorem uBLf : Valid uANM ∧ Priced uANM :=
  ub9 uANM (by decide +kernel) (ub8 uANM ⟨0,0,352897970,0,0⟩ ⟨238715278,0,352897970,0,0⟩ (by decide +kernel))
theorem uDXq:Covers 12 12 13 14 0 (965/64) (1943/128):=
  cover_leaf uANM uBLf.1 uBLf.2
theorem uDXo:Covers 12 12 13 14 0 (1917/128) (1943/128):= (join uDXp uDXq)
def uANN:Plan:=⟨(1943/128),(15667/1024),1,10,12,12,13,14,0,81004080,16042993,938244461,10000000000,27725769230848,(392649561695/94446779898003456),⟨2625868056,238715278,238715278,0,0,352897970,0,25206998⟩⟩
private theorem uBLg : Valid uANN ∧ Priced uANN :=
  ub9 uANN (by decide +kernel) (ub8 uANN ⟨0,0,352897970,0,0⟩ ⟨238715278,0,352897970,0,0⟩ (by decide +kernel))
theorem uDXs:Covers 12 12 13 14 0 (1943/128) (15667/1024):=
  cover_leaf uANN uBLg.1 uBLg.2
def uANO:Plan:=⟨(15667/1024),(7895/512),1,10,12,12,13,14,0,80878128,16168945,934642752,10000000000,27725769230848,(130798192373/31361406666276864),⟨2625868056,238715278,238715278,0,0,352897970,0,25206998⟩⟩
private theorem uBLh : Valid uANO ∧ Priced uANO :=
  ub9 uANO (by decide +kernel) (ub8 uANO ⟨0,0,352897970,0,0⟩ ⟨238715278,0,352897970,0,0⟩ (by decide +kernel))
theorem uDXt:Covers 12 12 13 14 0 (15667/1024) (7895/512):=
  cover_leaf uANO uBLh.1 uBLh.2
theorem uDXr:Covers 12 12 13 14 0 (1943/128) (7895/512):= (join uDXs uDXt)
def uANP:Plan:=⟨(7895/512),(15935/1024),1,10,12,12,13,14,0,80729648,16317425,931068589,10000000000,27725769230848,(293312354717/70293324728107008),⟨2625868056,238715278,238715278,0,0,352897970,0,25206998⟩⟩
private theorem uBLi : Valid uANP ∧ Priced uANP :=
  ub9 uANP (by decide +kernel) (ub8 uANP ⟨0,0,352897970,0,0⟩ ⟨238715278,0,352897970,0,0⟩ (by decide +kernel))
theorem uDXv:Covers 12 12 13 14 0 (7895/512) (15935/1024):=
  cover_leaf uANP uBLi.1 uBLi.2
def uANQ:Plan:=⟨(15935/1024),(1005/64),1,10,12,12,13,14,0,80581168,16465905,927521658,10000000000,27725769230848,(293092659997/70025540404248576),⟨2625868056,238715278,238715278,0,0,352897970,0,25206998⟩⟩
private theorem uBLj : Valid uANQ ∧ Priced uANQ :=
  ub9 uANQ (by decide +kernel) (ub8 uANQ ⟨0,0,352897970,0,0⟩ ⟨238715278,0,352897970,0,0⟩ (by decide +kernel))
theorem uDXw:Covers 12 12 13 14 0 (15935/1024) (1005/64):=
  cover_leaf uANQ uBLj.1 uBLj.2
theorem uDXu:Covers 12 12 13 14 0 (7895/512) (1005/64):= (join uDXv uDXw)
def uANR:Plan:=⟨(1005/64),(47185871/2796200),0,6,12,12,13,14,0,70891199,17694702,960451449,10000000000,19648461543424,(90366880073/42969870446362624),⟨1241319444,112847222,112847222,0,0,995592949,0,71113782⟩⟩
private theorem uBLk : Valid uANR ∧ Priced uANR :=
  ub9 uANR (by decide +kernel) (ub8 uANR ⟨0,0,995592948,0,0⟩ ⟨112847222,0,995592948,0,0⟩ (by decide +kernel))
theorem uDXx:Covers 12 12 13 14 0 (1005/64) (47185871/2796200):=
  cover_leaf uANR uBLk.1 uBLk.2
theorem uBit:Covers 12 12 13 14 0 (141/10) (47185871/2796200):= (join (join (join uDXZ uDXc) (join uDXf uDXi)) (join (join uDXl uDXo) (join uDXr (join uDXu uDXx))))
