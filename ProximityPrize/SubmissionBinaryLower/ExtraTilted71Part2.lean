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
def zbb:Plan:=⟨(13631473/1048575),(14081312651/1073740800),2,10,10,6,12,13,0,95700383,13751282,900090311,1000000000,3526000000000,(2724643992931/0x50796eaa8000000),⟨7812500,868056,868056,0,3752241,426280805,0,0⟩⟩
private theorem a7:Valid zbb/\yes zbb:=
 ub9 zbb (by decide +kernel) (ub8 zbb ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem zcD:Covers 10 6 12 13 0 (13631473/1048575) (14081312651/1073740800):=
 cover_leaf zbb a7.1 a7.2
def zbc:Plan:=⟨(14081312651/1073740800),(6773/512),2,10,10,6,12,13,0,95460765,13871091,900090311,1000000000,3526000000000,(907306112727/0x1ad324e38000000),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem a8:Valid zbc/\yes zbc:=
 ub9 zbc (by decide +kernel) (ub8 zbc ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem zcE:Covers 10 6 12 13 0 (14081312651/1073740800) (6773/512):=
 cover_leaf zbc a8.1 a8.2
theorem zcF:Covers 10 6 12 13 0 (13631473/1048575) (6773/512):=(join zcD zcE)
def zbd:Plan:=⟨(6773/512),(6829/512),2,10,10,6,12,13,0,95231389,13985779,896775058,1000000000,3526000000000,(4070445382133/0x784454088000000),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem a9:Valid zbd/\yes zbd:=
 ub9 zbd (by decide +kernel) (ub8 zbd ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem zcG:Covers 10 6 12 13 0 (6773/512) (6829/512):=
 cover_leaf zbd a9.1 a9.2
def zbe:Plan:=⟨(6829/512),(6885/512),2,10,10,6,12,13,0,95002013,14100467,896775058,1000000000,3526000000000,(4066615949813/0x784454088000000),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem ab:Valid zbe/\yes zbe:=
 ub9 zbe (by decide +kernel) (ub8 zbe ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem zcH:Covers 10 6 12 13 0 (6829/512) (6885/512):=
 cover_leaf zbe ab.1 ab.2
theorem zcI:Covers 10 6 12 13 0 (6773/512) (6885/512):=(join zcG zcH)
def zbf:Plan:=⟨(6885/512),(3469/256),2,10,10,6,12,13,0,94784925,14209011,893484137,1000000000,3526000000000,(4062991665653/0x77d357ec4000000),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem ai:Valid zbf/\yes zbf:=
 ub9 zbf (by decide +kernel) (ub8 zbf ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem zcJ:Covers 10 6 12 13 0 (6885/512) (3469/256):=
 cover_leaf zbf ai.1 ai.2
def zbg:Plan:=⟨(3469/256),(6991/512),2,10,10,6,12,13,0,94567837,14317555,893484137,1000000000,3526000000000,(4059367381493/0x77d357ec4000000),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem aj:Valid zbg/\yes zbg:=
 ub9 zbg (by decide +kernel) (ub8 zbg ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem zcK:Covers 10 6 12 13 0 (3469/256) (6991/512):=
 cover_leaf zbg aj.1 aj.2
theorem zcL:Covers 10 6 12 13 0 (6885/512) (6991/512):=(join zcJ zcK)
def zbh:Plan:=⟨(6991/512),(14081/1024),2,10,10,6,12,13,0,94365085,14418931,893484137,1000000000,3526000000000,(1156454767783/0x223c62438000000),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem ak:Valid zbh/\yes zbh:=
 ub9 zbh (by decide +kernel) (ub8 zbh ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem zcM:Covers 10 6 12 13 0 (6991/512) (14081/1024):=
 cover_leaf zbh ak.1 ak.2
def zbi:Plan:=⟨(14081/1024),(3545/256),2,10,10,6,12,13,0,94162333,14520307,890217282,1000000000,3526000000000,(8088569908369/0xeec65ea90000000),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem al:Valid zbi/\yes zbi:=
 ub9 zbi (by decide +kernel) (ub8 zbi ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem zcN:Covers 10 6 12 13 0 (14081/1024) (3545/256):=
 cover_leaf zbi al.1 al.2
theorem zcO:Covers 10 6 12 13 0 (6991/512) (3545/256):=(join zcM zcN)
def zbj:Plan:=⟨(3545/256),(7139/512),2,12,10,6,12,13,0,105776829,14620659,821161580,1000000000,4278000000000,(643669657073/0xdc40b0e6000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem am:Valid zbj/\yes zbj:=
 ub9 zbj (by decide +kernel) (ub8 zbj ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zcP:Covers 10 6 12 13 0 (3545/256) (7139/512):=
 cover_leaf zbj am.1 am.2
def zbk:Plan:=⟨(7139/512),(1797/128),2,12,10,6,12,13,0,105576127,14721010,821161580,1000000000,4278000000000,(857534623789/82660831191367680),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem ao:Valid zbk/\yes zbk:=
 ub9 zbk (by decide +kernel) (ub8 zbk ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zcQ:Covers 10 6 12 13 0 (7139/512) (1797/128):=
 cover_leaf zbk ao.1 ao.2
theorem zcR:Covers 10 6 12 13 0 (3545/256) (1797/128):=(join zcP zcQ)
def zbl:Plan:=⟨(1797/128),(1809/128),2,12,10,6,12,13,0,105379519,14819314,818401370,1000000000,4278000000000,(285619048463/0x618fa0b4000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem ap:Valid zbl/\yes zbl:=
 ub9 zbl (by decide +kernel) (ub8 zbl ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zcS:Covers 10 6 12 13 0 (1797/128) (1809/128):=
 cover_leaf zbl ap.1 ap.2
def zbm:Plan:=⟨(1809/128),(1821/128),2,12,10,6,12,13,0,105182911,14917618,818401370,1000000000,4278000000000,(856179666989/82382979355115520),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem aq:Valid zbm/\yes zbm:=
 ub9 zbm (by decide +kernel) (ub8 zbm ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zcT:Covers 10 6 12 13 0 (1809/128) (1821/128):=
 cover_leaf zbm aq.1 aq.2
theorem zcU:Covers 10 6 12 13 0 (1797/128) (1821/128):=(join zcS zcT)
def zbn:Plan:=⟨(1821/128),(14661/1024),2,12,10,6,12,13,0,104992447,15012850,818401370,1000000000,4278000000000,(285174453263/0x618fa0b4000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem av:Valid zbn/\yes zbn:=
 ub9 zbn (by decide +kernel) (ub8 zbn ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zcV:Covers 10 6 12 13 0 (1821/128) (14661/1024):=
 cover_leaf zbn av.1 av.2
def zbo:Plan:=⟨(14661/1024),(7377/512),2,12,10,6,12,13,0,104801983,15108082,815659655,1000000000,4278000000000,(1137508470659/0x184efd438000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem aw:Valid zbo/\yes zbo:=
 ub9 zbo (by decide +kernel) (ub8 zbo ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zcW:Covers 10 6 12 13 0 (14661/1024) (7377/512):=
 cover_leaf zbo aw.1 aw.2
theorem zcX:Covers 10 6 12 13 0 (1821/128) (7377/512):=(join zcV zcW)
def zbp:Plan:=⟨(7377/512),(14845/1024),2,12,10,6,12,13,0,104615615,15201266,815659655,1000000000,4278000000000,(1136670001027/0x184efd438000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem aA:Valid zbp/\yes zbp:=
 ub9 zbp (by decide +kernel) (ub8 zbp ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zcY:Covers 10 6 12 13 0 (7377/512) (14845/1024):=
 cover_leaf zbp aA.1 aA.2
def zbq:Plan:=⟨(14845/1024),(1867/128),2,12,10,6,12,13,0,104429247,15294450,815659655,1000000000,4278000000000,(227166306279/0x4dc990d8000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem aB:Valid zbq/\yes zbq:=
 ub9 zbq (by decide +kernel) (ub8 zbq ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zcZ:Covers 10 6 12 13 0 (14845/1024) (1867/128):=
 cover_leaf zbq aB.1 aB.2
theorem zd0:Covers 10 6 12 13 0 (7377/512) (1867/128):=(join zcY zcZ)
def zbr:Plan:=⟨(1867/128),(15023/1024),2,12,10,6,12,13,0,104251071,15383538,812936248,1000000000,4278000000000,(1135029917571/0x183a361c0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem aC:Valid zbr/\yes zbr:=
 ub9 zbr (by decide +kernel) (ub8 zbr ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zd1:Covers 10 6 12 13 0 (1867/128) (15023/1024):=
 cover_leaf zbr aC.1 aC.2
def zbs:Plan:=⟨(15023/1024),(7555/512),2,12,10,6,12,13,0,104072895,15472626,812936248,1000000000,4278000000000,(1134228303747/0x183a361c0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem aD:Valid zbs/\yes zbs:=
 ub9 zbs (by decide +kernel) (ub8 zbs ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zd2:Covers 10 6 12 13 0 (15023/1024) (7555/512):=
 cover_leaf zbs aD.1 aD.2
theorem zd3:Covers 10 6 12 13 0 (1867/128) (7555/512):=(join zd1 zd2)
def zbt:Plan:=⟨(7555/512),(1899/128),2,12,10,6,12,13,0,103904959,15556594,812936248,1000000000,4278000000000,(1133472759683/0x183a361c0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem aF:Valid zbt/\yes zbt:=
 ub9 zbt (by decide +kernel) (ub8 zbt ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zd4:Covers 10 6 12 13 0 (7555/512) (1899/128):=
 cover_leaf zbt aF.1 aF.2
def zbu:Plan:=⟨(1899/128),(7637/512),2,12,10,6,12,13,0,103737023,15640562,810230966,1000000000,4278000000000,(5087032658749/0x6ca912998000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem aG:Valid zbu/\yes zbu:=
 ub9 zbu (by decide +kernel) (ub8 zbu ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zd5:Covers 10 6 12 13 0 (1899/128) (7637/512):=
 cover_leaf zbu aG.1 aG.2
theorem zd6:Covers 10 6 12 13 0 (7555/512) (7637/512):=(join zd4 zd5)
def zbv:Plan:=⟨(7637/512),(15353/1024),2,12,10,6,12,13,0,103575231,15721458,810230966,1000000000,4278000000000,(5083821896509/0x6ca912998000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem aH:Valid zbv/\yes zbv:=
 ub9 zbv (by decide +kernel) (ub8 zbv ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zd7:Covers 10 6 12 13 0 (7637/512) (15353/1024):=
 cover_leaf zbv aH.1 aH.2
def zbw:Plan:=⟨(15353/1024),(1929/128),2,12,10,6,12,13,0,103413441,15802353,810230966,1000000000,4278000000000,(5080611173959/0x6ca912998000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem aI:Valid zbw/\yes zbw:=
 ub9 zbw (by decide +kernel) (ub8 zbw ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zd8:Covers 10 6 12 13 0 (15353/1024) (1929/128):=
 cover_leaf zbw aI.1 aI.2
theorem zd9:Covers 10 6 12 13 0 (7637/512) (1929/128):=(join zd7 zd8)
def zbx:Plan:=⟨(1929/128),(7753/512),2,12,10,6,12,13,0,103261889,15878129,807543630,1000000000,4278000000000,(5077603624519/0x6c4ccf6f8000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem aJ:Valid zbx/\yes zbx:=
 ub9 zbx (by decide +kernel) (ub8 zbx ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zda:Covers 10 6 12 13 0 (1929/128) (7753/512):=
 cover_leaf zbx aJ.1 aJ.2
def zby:Plan:=⟨(7753/512),(3895/256),2,12,10,6,12,13,0,103110337,15953905,807543630,1000000000,4278000000000,(5074596075079/0x6c4ccf6f8000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem aK:Valid zby/\yes zby:=
 ub9 zby (by decide +kernel) (ub8 zby ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zdb:Covers 10 6 12 13 0 (7753/512) (3895/256):=
 cover_leaf zby aK.1 aK.2
theorem zdc:Covers 10 6 12 13 0 (1929/128) (3895/256):=(join zda zdb)
def zbz:Plan:=⟨(3895/256),(489/32),2,12,10,6,12,13,0,102971073,16023537,807543630,1000000000,4278000000000,(5071832380999/0x6c4ccf6f8000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem aL:Valid zbz/\yes zbz:=
 ub9 zbz (by decide +kernel) (ub8 zbz ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zdd:Covers 10 6 12 13 0 (3895/256) (489/32):=
 cover_leaf zbz aL.1 aL.2
def zbA:Plan:=⟨(489/32),(3929/256),2,12,10,6,12,13,0,102831809,16093169,807543630,1000000000,4278000000000,(5069068686919/0x6c4ccf6f8000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem aM:Valid zbA/\yes zbA:=
 ub9 zbA (by decide +kernel) (ub8 zbA ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zde:Covers 10 6 12 13 0 (489/32) (3929/256):=
 cover_leaf zbA aM.1 aM.2
theorem zdf:Covers 10 6 12 13 0 (3895/256) (3929/256):=(join zdd zde)
def zbB:Plan:=⟨(3929/256),(15779/1024),2,12,10,6,12,13,0,102702785,16157681,804874062,1000000000,4278000000000,(0x932a04b5c21/0xd7e250df0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem aN:Valid zbB/\yes zbB:=
 ub9 zbB (by decide +kernel) (ub8 zbB ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zdg:Covers 10 6 12 13 0 (3929/256) (15779/1024):=
 cover_leaf zbB aN.1 aN.2
def zbC:Plan:=⟨(15779/1024),(7921/512),2,12,10,6,12,13,0,102573761,16222193,804874062,1000000000,4278000000000,(0x93175886021/0xd7e250df0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem aO:Valid zbC/\yes zbC:=
 ub9 zbC (by decide +kernel) (ub8 zbC ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zdh:Covers 10 6 12 13 0 (15779/1024) (7921/512):=
 cover_leaf zbC aO.1 aO.2
theorem zdi:Covers 10 6 12 13 0 (3929/256) (7921/512):=(join zdg zdh)
def zbD:Plan:=⟨(7921/512),(15901/1024),2,12,10,6,12,13,0,102452929,16282609,804874062,1000000000,4278000000000,(0x9305dbd7421/0xd7e250df0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem aP:Valid zbD/\yes zbD:=
 ub9 zbD (by decide +kernel) (ub8 zbD ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zdj:Covers 10 6 12 13 0 (7921/512) (15901/1024):=
 cover_leaf zbD aP.1 aP.2
def zbE:Plan:=⟨(15901/1024),(1995/128),2,12,10,6,12,13,0,102332097,16343025,804874062,1000000000,4278000000000,(348229021909/0x771bc2b0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem aQ:Valid zbE/\yes zbE:=
 ub9 zbE (by decide +kernel) (ub8 zbE ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zdk:Covers 10 6 12 13 0 (15901/1024) (1995/128):=
 cover_leaf zbE aQ.1 aQ.2
theorem zdl:Covers 10 6 12 13 0 (7921/512) (1995/128):=(join zdj zdk)
def zbF:Plan:=⟨(1995/128),(8007/512),2,12,10,6,12,13,0,102221505,16398321,802222086,1000000000,4278000000000,(0x92e45ddb021/0xd72c381b0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem aR:Valid zbF/\yes zbF:=
 ub9 zbF (by decide +kernel) (ub8 zbF ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zdm:Covers 10 6 12 13 0 (1995/128) (8007/512):=
 cover_leaf zbF aR.1 aR.2
def zbG:Plan:=⟨(8007/512),(4017/256),2,12,10,6,12,13,0,102110913,16453617,802222086,1000000000,4278000000000,(0x92d45c8d821/0xd72c381b0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem aS:Valid zbG/\yes zbG:=
 ub9 zbG (by decide +kernel) (ub8 zbG ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zdn:Covers 10 6 12 13 0 (8007/512) (4017/256):=
 cover_leaf zbG aS.1 aS.2
theorem zdo:Covers 10 6 12 13 0 (1995/128) (4017/256):=(join zdm zdn)
def zbH:Plan:=⟨(4017/256),(16129/1024),1,10,10,6,12,13,0,80530992,16516081,927521658,1000000000,2797947365632,(32557602037/7780615600472064),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem aT:Valid zbH/\yes zbH:=
 ub9 zbH (by decide +kernel) (ub8 zbH ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem zdp:Covers 10 6 12 13 0 (4017/256) (16129/1024):=
 cover_leaf zbH aT.1 aT.2
def zbI:Plan:=⟨(16129/1024),(8095/512),1,10,10,6,12,13,0,80468528,16578545,927521658,1000000000,2797947365632,(292925995037/0xf8c7dba5000000),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem aU:Valid zbI/\yes zbI:=
 ub9 zbI (by decide +kernel) (ub8 zbI ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem zdq:Covers 10 6 12 13 0 (16129/1024) (8095/512):=
 cover_leaf zbI aU.1 aU.2
theorem zdr:Covers 10 6 12 13 0 (4017/256) (8095/512):=(join zdp zdq)
def zbJ:Plan:=⟨(8095/512),(4065/256),1,10,10,6,12,13,0,80396848,16650225,924001649,1000000000,2797947365632,(292819935517/0xf7d6287c800000),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem aV:Valid zbJ/\yes zbJ:=
 ub9 zbJ (by decide +kernel) (ub8 zbJ ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem zds:Covers 10 6 12 13 0 (8095/512) (4065/256):=
 cover_leaf zbJ aV.1 aV.2
def zbK:Plan:=⟨(4065/256),(8165/512),1,10,10,6,12,13,0,80325168,16721905,924001649,1000000000,2797947365632,(97571291999/0x529cb829800000),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem aW:Valid zbK/\yes zbK:=
 ub9 zbK (by decide +kernel) (ub8 zbK ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem zdt:Covers 10 6 12 13 0 (4065/256) (8165/512):=
 cover_leaf zbK aW.1 aW.2
theorem zdu:Covers 10 6 12 13 0 (8095/512) (8165/512):=(join zds zdt)
def zbL:Plan:=⟨(8165/512),(8205/512),1,10,10,6,12,13,0,80243249,16803824,920508256,1000000000,2797947365632,(36574083313/8687005785391104),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem aX:Valid zbL/\yes zbL:=
 ub9 zbL (by decide +kernel) (ub8 zbL ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem zdv:Covers 10 6 12 13 0 (8165/512) (8205/512):=
 cover_leaf zbL aX.1 aX.2
def zbM:Plan:=⟨(8205/512),(8245/512),1,10,10,6,12,13,0,80161329,16885744,920508256,1000000000,2797947365632,(12186310651/0xa499862000000),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem aY:Valid zbM/\yes zbM:=
 ub9 zbM (by decide +kernel) (ub8 zbM ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem zdw:Covers 10 6 12 13 0 (8205/512) (8245/512):=
 cover_leaf zbM aY.1 aY.2
theorem zdx:Covers 10 6 12 13 0 (8165/512) (8245/512):=(join zdv zdw)
def zbN:Plan:=⟨(8245/512),(16579/1024),1,10,10,6,12,13,0,80070193,16976880,917041179,1000000000,2797947365632,(36542076065/8654286341799936),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem aZ:Valid zbN/\yes zbN:=
 ub9 zbN (by decide +kernel) (ub8 zbN ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem zdy:Covers 10 6 12 13 0 (8245/512) (16579/1024):=
 cover_leaf zbN aZ.1 aZ.2
def zbO:Plan:=⟨(16579/1024),(4167/256),1,10,10,6,12,13,0,79979057,17068016,917041179,1000000000,2797947365632,(36525220177/8654286341799936),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem a_:Valid zbO/\yes zbO:=
 ub9 zbO (by decide +kernel) (ub8 zbO ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem zdz:Covers 10 6 12 13 0 (16579/1024) (4167/256):=
 cover_leaf zbO a_.1 a_.2
theorem zdA:Covers 10 6 12 13 0 (8245/512) (4167/256):=(join zdy zdz)
def zbP:Plan:=⟨(4167/256),(8383/512),1,10,10,6,12,13,0,79878705,17168368,913600121,1000000000,2797947365632,(4056295529/957979160477696),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem b7:Valid zbP/\yes zbP:=
 ub9 zbP (by decide +kernel) (ub8 zbP ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem zdB:Covers 10 6 12 13 0 (4167/256) (8383/512):=
 cover_leaf zbP b7.1 b7.2
def zbQ:Plan:=⟨(8383/512),(527/32),1,10,10,6,12,13,0,79778353,17268720,913600121,1000000000,2797947365632,(36488099345/8621812444299264),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem b9:Valid zbQ/\yes zbQ:=
 ub9 zbQ (by decide +kernel) (ub8 zbQ ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem zdC:Covers 10 6 12 13 0 (8383/512) (527/32):=
 cover_leaf zbQ b9.1 b9.2
theorem zdD:Covers 10 6 12 13 0 (4167/256) (527/32):=(join zdB zdC)
def zbR:Plan:=⟨(527/32),(4243/256),1,10,10,6,12,13,0,79667761,17379312,910184790,1000000000,2797947365632,(931212798779/0x30d37c670000000),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem ba:Valid zbR/\yes zbR:=
 ub9 zbR (by decide +kernel) (ub8 zbR ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem zdE:Covers 10 6 12 13 0 (527/32) (4243/256):=
 cover_leaf zbR ba.1 ba.2
def zbS:Plan:=⟨(4243/256),(2135/128),1,10,10,6,12,13,0,79557169,17489904,906794900,1000000000,2797947365632,(930703522619/0x30a4eed20000000),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem be:Valid zbS/\yes zbS:=
 ub9 zbS (by decide +kernel) (ub8 zbS ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem zdF:Covers 10 6 12 13 0 (4243/256) (2135/128):=
 cover_leaf zbS be.1 be.2
theorem zdG:Covers 10 6 12 13 0 (527/32) (2135/128):=(join zdE zdF)
def zbT:Plan:=⟨(2135/128),(17209/1024),1,10,10,6,12,13,0,79425073,17622000,906794900,1000000000,2797947365632,(930095220539/0x30a4eed20000000),⟨0,0,0,0,0,0,44841923,3449379⟩⟩
private theorem bf:Valid zbT/\yes zbT:=
 ub9 zbT (by decide +kernel) (ub8 zbT ⟨0,0,0,44841923,0⟩ ⟨0,0,0,44841923,0⟩ (by decide +kernel))
theorem zdH:Covers 10 6 12 13 0 (2135/128) (17209/1024):=
 cover_leaf zbT bf.1 bf.2
def zbU:Plan:=⟨(17209/1024),(8669/512),1,10,10,6,12,13,0,79292977,17754096,903430166,1000000000,2797947365632,(4647434592295/0xf251a0630000000),⟨0,0,0,0,0,0,44841923,3449379⟩⟩
private theorem bj:Valid zbU/\yes zbU:=
 ub9 zbU (by decide +kernel) (ub8 zbU ⟨0,0,0,44841923,0⟩ ⟨0,0,0,44841923,0⟩ (by decide +kernel))
theorem zdI:Covers 10 6 12 13 0 (17209/1024) (8669/512):=
 cover_leaf zbU bj.1 bj.2
theorem zdJ:Covers 10 6 12 13 0 (2135/128) (8669/512):=(join zdH zdI)
def zbV:Plan:=⟨(8669/512),(8745/512),1,10,10,6,12,13,0,79137330,17909743,900090311,1000000000,2797947365632,(4643850821545/0xf16c4bff8000000),⟨0,0,0,0,0,0,44841923,3449379⟩⟩
private theorem bl:Valid zbV/\yes zbV:=
 ub9 zbV (by decide +kernel) (ub8 zbV ⟨0,0,0,44841923,0⟩ ⟨0,0,0,44841923,0⟩ (by decide +kernel))
theorem zdK:Covers 10 6 12 13 0 (8669/512) (8745/512):=
 cover_leaf zbV bl.1 bl.2
def zbW:Plan:=⟨(8745/512),(8821/512),1,10,10,6,12,13,0,78981682,18065391,896775058,1000000000,2797947365632,(4640267026345/0xf088a8110000000),⟨0,0,0,0,0,0,44841923,3449379⟩⟩
private theorem bm:Valid zbW/\yes zbW:=
 ub9 zbW (by decide +kernel) (ub8 zbW ⟨0,0,0,44841923,0⟩ ⟨0,0,0,44841923,0⟩ (by decide +kernel))
theorem zdL:Covers 10 6 12 13 0 (8745/512) (8821/512):=
 cover_leaf zbW bm.1 bm.2
theorem zdM:Covers 10 6 12 13 0 (8669/512) (8821/512):=(join zdK zdL)
def zbX:Plan:=⟨(8821/512),(80740271/4194300),0,6,10,6,12,13,0,70891199,20185068,893484137,1000000000,2036421049600,(271100640219/0x1aa0be348000000),⟨0,0,0,0,0,0,126507676,9731360⟩⟩
private theorem bo:Valid zbX/\yes zbX:=
 ub9 zbX (by decide +kernel) (ub8 zbX ⟨0,0,0,126507676,0⟩ ⟨0,0,0,126507676,0⟩ (by decide +kernel))
theorem zdN:Covers 10 6 12 13 0 (8821/512) (80740271/4194300):=
 cover_leaf zbX bo.1 bo.2
theorem K74:Covers 10 6 12 13 0 (13631473/1048575) (80740271/4194300):=(join (join (join (join zcF (join zcI zcL)) (join zcO (join zcR zcU))) (join (join zcX (join zd0 zd3)) (join zd6 (join zd9 zdc)))) (join (join (join zdf (join zdi zdl)) (join zdo (join zdr zdu))) (join (join zdx (join zdA zdD)) (join (join zdG zdJ) (join zdM zdN)))))
def zbY:Plan:=⟨(661/50),(341241/25600),2,10,10,8,12,13,0,95248509,13977219,896775058,1000000000,3526000000000,(4070731200533/0x784454088000000),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem bq:Valid zbY/\yes zbY:=
 ub9 zbY (by decide +kernel) (ub8 zbY ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem zdO:Covers 10 8 12 13 0 (661/50) (341241/25600):=
 cover_leaf zbY bq.1 bq.2
def zbZ:Plan:=⟨(341241/25600),(6881/512),2,10,10,8,12,13,0,95018397,14092275,896775058,1000000000,3526000000000,(4066889480693/0x784454088000000),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem bt:Valid zbZ/\yes zbZ:=
 ub9 zbZ (by decide +kernel) (ub8 zbZ ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem zdP:Covers 10 8 12 13 0 (341241/25600) (6881/512):=
 cover_leaf zbZ bt.1 bt.2
theorem zdQ:Covers 10 8 12 13 0 (661/50) (6881/512):=(join zdO zdP)
def zc0:Plan:=⟨(6881/512),(3467/256),2,10,10,8,12,13,0,94801309,14200819,893484137,1000000000,3526000000000,(4063265196533/0x77d357ec4000000),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem bu:Valid zc0/\yes zc0:=
 ub9 zc0 (by decide +kernel) (ub8 zc0 ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem zdR:Covers 10 8 12 13 0 (6881/512) (3467/256):=
 cover_leaf zc0 bu.1 bu.2
def zc1:Plan:=⟨(3467/256),(6987/512),2,10,10,8,12,13,0,94584221,14309363,893484137,1000000000,3526000000000,(4059640912373/0x77d357ec4000000),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem bx:Valid zc1/\yes zc1:=
 ub9 zc1 (by decide +kernel) (ub8 zc1 ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem zdS:Covers 10 8 12 13 0 (3467/256) (6987/512):=
 cover_leaf zc1 bx.1 bx.2
theorem zdT:Covers 10 8 12 13 0 (6881/512) (6987/512):=(join zdR zdS)
def zc2:Plan:=⟨(6987/512),(14073/1024),2,10,10,8,12,13,0,94381469,14410739,893484137,1000000000,3526000000000,(4056255967733/0x77d357ec4000000),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem bA:Valid zc2/\yes zc2:=
 ub9 zc2 (by decide +kernel) (ub8 zc2 ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem zdU:Covers 10 8 12 13 0 (6987/512) (14073/1024):=
 cover_leaf zc2 bA.1 bA.2
def zc3:Plan:=⟨(14073/1024),(3543/256),2,10,10,8,12,13,0,94178717,14512115,890217282,1000000000,3526000000000,(8089104329873/0xeec65ea90000000),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem bB:Valid zc3/\yes zc3:=
 ub9 zc3 (by decide +kernel) (ub8 zc3 ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem zdV:Covers 10 8 12 13 0 (14073/1024) (3543/256):=
 cover_leaf zc3 bB.1 bB.2
theorem zdW:Covers 10 8 12 13 0 (6987/512) (3543/256):=(join zdU zdV)
def zc4:Plan:=⟨(3543/256),(7135/512),2,12,10,8,12,13,0,105793213,14612467,821161580,1000000000,4278000000000,(71523555497/6888402599280640),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem bC:Valid zc4/\yes zc4:=
 ub9 zc4 (by decide +kernel) (ub8 zc4 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zdX:Covers 10 8 12 13 0 (3543/256) (7135/512):=
 cover_leaf zc4 bC.1 bC.2
def zc5:Plan:=⟨(7135/512),(449/32),2,12,10,8,12,13,0,105592511,14712818,821161580,1000000000,4278000000000,(2572773240967/0x37102c398000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem bD:Valid zc5/\yes zc5:=
 ub9 zc5 (by decide +kernel) (ub8 zc5 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zdY:Covers 10 8 12 13 0 (7135/512) (449/32):=
 cover_leaf zc5 bD.1 bD.2
theorem zdZ:Covers 10 8 12 13 0 (3543/256) (449/32):=(join zdX zdY)
def zc6:Plan:=⟨(449/32),(113/8),2,12,10,8,12,13,0,105395903,14811122,818401370,1000000000,4278000000000,(2570740805767/0x36e0ca654000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem bE:Valid zc6/\yes zc6:=
 ub9 zc6 (by decide +kernel) (ub8 zc6 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem ze0:Covers 10 8 12 13 0 (449/32) (113/8):=
 cover_leaf zc6 bE.1 bE.2
def zc7:Plan:=⟨(113/8),(455/32),2,12,10,8,12,13,0,105199295,14909426,818401370,1000000000,4278000000000,(2568708370567/0x36e0ca654000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem bF:Valid zc7/\yes zc7:=
 ub9 zc7 (by decide +kernel) (ub8 zc7 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem ze1:Covers 10 8 12 13 0 (113/8) (455/32):=
 cover_leaf zc7 bF.1 bF.2
theorem ze2:Covers 10 8 12 13 0 (449/32) (455/32):=(join ze0 ze1)
def zc8:Plan:=⟨(455/32),(14653/1024),2,12,10,8,12,13,0,105008831,15004658,818401370,1000000000,4278000000000,(2566739448967/0x36e0ca654000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem bG:Valid zc8/\yes zc8:=
 ub9 zc8 (by decide +kernel) (ub8 zc8 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem ze3:Covers 10 8 12 13 0 (455/32) (14653/1024):=
 cover_leaf zc8 bG.1 bG.2
def zc9:Plan:=⟨(14653/1024),(7373/512),2,12,10,8,12,13,0,104818367,15099890,815659655,1000000000,4278000000000,(227516436455/0x4dc990d8000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem bH:Valid zc9/\yes zc9:=
 ub9 zc9 (by decide +kernel) (ub8 zc9 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem ze4:Covers 10 8 12 13 0 (14653/1024) (7373/512):=
 cover_leaf zc9 bH.1 bH.2
theorem ze5:Covers 10 8 12 13 0 (455/32) (7373/512):=(join ze3 ze4)
def zca:Plan:=⟨(7373/512),(14837/1024),2,12,10,8,12,13,0,104631999,15193074,815659655,1000000000,4278000000000,(1136743712643/0x184efd438000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem bI:Valid zca/\yes zca:=
 ub9 zca (by decide +kernel) (ub8 zca ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem ze6:Covers 10 8 12 13 0 (7373/512) (14837/1024):=
 cover_leaf zca bI.1 bI.2
def zcb:Plan:=⟨(14837/1024),(933/64),2,12,10,8,12,13,0,104445631,15286258,815659655,1000000000,4278000000000,(1135905243011/0x184efd438000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem bJ:Valid zcb/\yes zcb:=
 ub9 zcb (by decide +kernel) (ub8 zcb ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem ze7:Covers 10 8 12 13 0 (14837/1024) (933/64):=
 cover_leaf zcb bJ.1 bJ.2
theorem ze8:Covers 10 8 12 13 0 (7373/512) (933/64):=(join ze6 ze7)
def zcc:Plan:=⟨(933/64),(15015/1024),2,12,10,8,12,13,0,104267455,15375346,812936248,1000000000,4278000000000,(1135103629187/0x183a361c0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem bK:Valid zcc/\yes zcc:=
 ub9 zcc (by decide +kernel) (ub8 zcc ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem ze9:Covers 10 8 12 13 0 (933/64) (15015/1024):=
 cover_leaf zcc bK.1 bK.2
def zcd:Plan:=⟨(15015/1024),(7551/512),2,12,10,8,12,13,0,104089279,15464434,812936248,1000000000,4278000000000,(1134302015363/0x183a361c0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem bL:Valid zcd/\yes zcd:=
 ub9 zcd (by decide +kernel) (ub8 zcd ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zea:Covers 10 8 12 13 0 (15015/1024) (7551/512):=
 cover_leaf zcd bL.1 bL.2
theorem zeb:Covers 10 8 12 13 0 (933/64) (7551/512):=(join ze9 zea)
def zce:Plan:=⟨(7551/512),(15203/1024),1,10,10,8,12,13,0,81479215,15567858,945531803,1000000000,2705571427584,(4723337430961/0xfd9c84398000000),⟨0,0,0,0,0,0,55348876,4257606⟩⟩
private theorem bM:Valid zce/\yes zce:=
 ub9 zce (by decide +kernel) (ub8 zce ⟨0,0,0,55348876,0⟩ ⟨0,0,0,55348876,0⟩ (by decide +kernel))
theorem zec:Covers 10 8 12 13 0 (7551/512) (15203/1024):=
 cover_leaf zce bM.1 bM.2
def zcf:Plan:=⟨(15203/1024),(1913/128),1,10,10,8,12,13,0,81375791,15671282,945531803,1000000000,2705571427584,(4720824900017/0xfd9c84398000000),⟨0,0,0,0,0,0,55348876,4257606⟩⟩
private theorem bN:Valid zcf/\yes zcf:=
 ub9 zcf (by decide +kernel) (ub8 zcf ⟨0,0,0,55348876,0⟩ ⟨0,0,0,55348876,0⟩ (by decide +kernel))
theorem zed:Covers 10 8 12 13 0 (15203/1024) (1913/128):=
 cover_leaf zcf bN.1 bN.2
theorem zee:Covers 10 8 12 13 0 (7551/512) (1913/128):=(join zec zed)
def zcg:Plan:=⟨(1913/128),(7713/512),1,10,10,8,12,13,0,81250864,15796209,941874037,1000000000,2705571427584,(1179447496861/0x3f2856e3a000000),⟨0,0,0,0,0,0,55348876,4257606⟩⟩
private theorem bO:Valid zcg/\yes zcg:=
 ub9 zcg (by decide +kernel) (ub8 zcg ⟨0,0,0,55348876,0⟩ ⟨0,0,0,55348876,0⟩ (by decide +kernel))
theorem zef:Covers 10 8 12 13 0 (1913/128) (7713/512):=
 cover_leaf zcg bO.1 bO.2
def zch:Plan:=⟨(7713/512),(3887/256),1,10,10,8,12,13,0,81125936,15921137,938244461,1000000000,2705571427584,(1178688762269/0x3eea089aa000000),⟨0,0,0,0,0,0,55348876,4257606⟩⟩
private theorem bP:Valid zch/\yes zch:=
 ub9 zch (by decide +kernel) (ub8 zch ⟨0,0,0,55348876,0⟩ ⟨0,0,0,55348876,0⟩ (by decide +kernel))
theorem zeg:Covers 10 8 12 13 0 (7713/512) (3887/256):=
 cover_leaf zch bP.1 bP.2
theorem zeh:Covers 10 8 12 13 0 (1913/128) (3887/256):=(join zef zeg)
def zci:Plan:=⟨(3887/256),(15693/1024),1,10,10,8,12,13,0,80977456,16069617,934642752,1000000000,2705571427584,(1177786987549/0x3eac34c80000000),⟨0,0,0,0,0,0,55348876,4257606⟩⟩
private theorem bQ:Valid zci/\yes zci:=
 ub9 zci (by decide +kernel) (ub8 zci ⟨0,0,0,55348876,0⟩ ⟨0,0,0,55348876,0⟩ (by decide +kernel))
theorem zei:Covers 10 8 12 13 0 (3887/256) (15693/1024):=
 cover_leaf zci bQ.1 bQ.2
def zcj:Plan:=⟨(15693/1024),(7919/512),1,10,10,8,12,13,0,80828976,16218097,934642752,1000000000,2705571427584,(392295070943/94084219998830592),⟨0,0,0,0,0,0,55348876,4257606⟩⟩
private theorem bV:Valid zcj/\yes zcj:=
 ub9 zcj (by decide +kernel) (ub8 zcj ⟨0,0,0,55348876,0⟩ ⟨0,0,0,55348876,0⟩ (by decide +kernel))
theorem zej:Covers 10 8 12 13 0 (15693/1024) (7919/512):=
 cover_leaf zcj bV.1 bV.2
theorem zek:Covers 10 8 12 13 0 (3887/256) (7919/512):=(join zei zej)
def zck:Plan:=⟨(7919/512),(45088721/2796200),0,6,10,8,12,13,0,70891199,16908271,983735140,1000000000,1923428570112,(271100640219/0x1d514db20000000),⟨0,0,0,0,0,0,121445106,9341932⟩⟩
private theorem bW:Valid zck/\yes zck:=
 ub9 zck (by decide +kernel) (ub8 zck ⟨0,0,0,121445106,0⟩ ⟨0,0,0,121445106,0⟩ (by decide +kernel))
theorem zel:Covers 10 8 12 13 0 (7919/512) (45088721/2796200):=
 cover_leaf zck bW.1 bW.2
theorem K75:Covers 10 8 12 13 0 (661/50) (45088721/2796200):=(join (join (join zdQ (join zdT zdW)) (join zdZ (join ze2 ze5))) (join (join ze8 (join zeb zee)) (join zeh (join zek zel))))
def zcl:Plan:=⟨(701/50),(141/10),2,10,12,12,13,14,0,93633131,14784908,886974229,1000000000,3526000000000,(2017827033233/0x3b79ebf7a000000),⟨0,0,0,0,3877315,3877315,0,0⟩⟩
private theorem bZ:Valid zcl/\yes zcl:=
 ub9 zcl (by decide +kernel) (ub8 zcl ⟨0,0,3877315,0,3877315⟩ ⟨0,0,3877315,0,3877315⟩ (by decide +kernel))
theorem zem:Covers 12 12 13 14 0 (701/50) (141/10):=
 cover_leaf zcl bZ.1 bZ.2
theorem K76:Covers 12 12 13 14 0 (701/50) (141/10):=zem
def zcm:Plan:=⟨(141/10),(36333/2560),2,12,12,12,13,14,0,105254181,14881983,818401370,1000000000,4278000000000,(1867206217/0xa35ba7e00000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem c9:Valid zcm/\yes zcm:=
 ub9 zcm (by decide +kernel) (ub8 zcm ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zen:Covers 12 12 13 14 0 (141/10) (36333/2560):=
 cover_leaf zcm c9.1 c9.2
def zcn:Plan:=⟨(36333/2560),(3657/256),2,12,12,12,13,14,0,105060031,14979058,818401370,1000000000,4278000000000,(855756242989/82382979355115520),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem cg:Valid zcn/\yes zcn:=
 ub9 zcn (by decide +kernel) (ub8 zcn ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zeo:Covers 12 12 13 14 0 (36333/2560) (3657/256):=
 cover_leaf zcn cg.1 cg.2
theorem zep:Covers 12 12 13 14 0 (141/10) (3657/256):=(join zen zeo)
def zco:Plan:=⟨(3657/256),(14721/1024),2,12,12,12,13,14,0,104869567,15074290,815659655,1000000000,4278000000000,(855099935789/82106989286522880),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem ch:Valid zco/\yes zco:=
 ub9 zco (by decide +kernel) (ub8 zco ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zeq:Covers 12 12 13 14 0 (3657/256) (14721/1024):=
 cover_leaf zco ch.1 ch.2
def zcp:Plan:=⟨(14721/1024),(7407/512),2,12,12,12,13,14,0,104679103,15169522,815659655,1000000000,4278000000000,(1136955633539/0x184efd438000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem ci:Valid zcp/\yes zcp:=
 ub9 zcp (by decide +kernel) (ub8 zcp ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zer:Covers 12 12 13 14 0 (14721/1024) (7407/512):=
 cover_leaf zcp ci.1 ci.2
theorem zes:Covers 12 12 13 14 0 (3657/256) (7407/512):=(join zeq zer)
def zcq:Plan:=⟨(7407/512),(1863/128),2,12,12,12,13,14,0,104494783,15261682,815659655,1000000000,4278000000000,(1136126377859/0x184efd438000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem cj:Valid zcq/\yes zcq:=
 ub9 zcq (by decide +kernel) (ub8 zcq ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zet:Covers 12 12 13 14 0 (7407/512) (1863/128):=
 cover_leaf zcq cj.1 cj.2
def zcr:Plan:=⟨(1863/128),(7497/512),2,12,12,12,13,14,0,104310463,15353842,812936248,1000000000,4278000000000,(1135297122179/0x183a361c0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem cm:Valid zcr/\yes zcr:=
 ub9 zcr (by decide +kernel) (ub8 zcr ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zeu:Covers 12 12 13 14 0 (1863/128) (7497/512):=
 cover_leaf zcr cm.1 cm.2
theorem zev:Covers 12 12 13 14 0 (7407/512) (7497/512):=(join zet zeu)
def zcs:Plan:=⟨(7497/512),(1885/128),2,12,12,12,13,14,0,104134335,15441906,812936248,1000000000,4278000000000,(1134504722307/0x183a361c0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem cq:Valid zcs/\yes zcs:=
 ub9 zcs (by decide +kernel) (ub8 zcs ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zew:Covers 12 12 13 14 0 (7497/512) (1885/128):=
 cover_leaf zcs cq.1 cq.2
def zct:Plan:=⟨(1885/128),(7583/512),2,12,12,12,13,14,0,103958207,15529970,812936248,1000000000,4278000000000,(1133712322435/0x183a361c0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem cs:Valid zct/\yes zct:=
 ub9 zct (by decide +kernel) (ub8 zct ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem zex:Covers 12 12 13 14 0 (1885/128) (7583/512):=
 cover_leaf zct cs.1 cs.2
theorem zey:Covers 12 12 13 14 0 (7497/512) (7583/512):=(join zew zex)
def zcu:Plan:=⟨(7583/512),(15251/1024),1,10,12,12,13,14,0,81430063,15617010,945531803,1000000000,2772576918912,(4722143356849/0xfd9c84398000000),⟨262586806,23871528,23871528,0,0,35289798,0,2520700⟩⟩
private theorem cv:Valid zcu/\yes zcu:=
 ub9 zcu (by decide +kernel) (ub8 zcu ⟨0,0,35289798,0,0⟩ ⟨23871528,0,35289798,0,0⟩ (by decide +kernel))
theorem zez:Covers 12 12 13 14 0 (7583/512) (15251/1024):=
 cover_leaf zcu cv.1 cv.2
def zcv:Plan:=⟨(15251/1024),(1917/128),1,10,12,12,13,14,0,81343023,15704050,945531803,1000000000,2772576918912,(1573342950203/0x548981688000000),⟨262586806,23871528,23871528,0,0,35289798,0,2520700⟩⟩
private theorem cw:Valid zcv/\yes zcv:=
 ub9 zcv (by decide +kernel) (ub8 zcv ⟨0,0,35289798,0,0⟩ ⟨23871528,0,35289798,0,0⟩ (by decide +kernel))
theorem zeA:Covers 12 12 13 14 0 (15251/1024) (1917/128):=
 cover_leaf zcv cw.1 cw.2
theorem zeB:Covers 12 12 13 14 0 (7583/512) (1917/128):=(join zez zeA)
def zcw:Plan:=⟨(1917/128),(965/64),1,10,12,12,13,14,0,81236528,15810545,941874037,1000000000,2772576918912,(1179360428957/0x3f2856e3a000000),⟨262586806,23871528,23871528,0,0,35289798,0,2520700⟩⟩
private theorem cx:Valid zcw/\yes zcw:=
 ub9 zcw (by decide +kernel) (ub8 zcw ⟨0,0,35289798,0,0⟩ ⟨23871528,0,35289798,0,0⟩ (by decide +kernel))
theorem zeC:Covers 12 12 13 14 0 (1917/128) (965/64):=
 cover_leaf zcw cx.1 cx.2
def zcx:Plan:=⟨(965/64),(1943/128),1,10,12,12,13,14,0,81130032,15917041,938244461,1000000000,2772576918912,(392904546271/94446779898003456),⟨262586806,23871528,23871528,0,0,35289798,0,2520700⟩⟩
private theorem cy:Valid zcx/\yes zcx:=
 ub9 zcx (by decide +kernel) (ub8 zcx ⟨0,0,35289798,0,0⟩ ⟨23871528,0,35289798,0,0⟩ (by decide +kernel))
theorem zeD:Covers 12 12 13 14 0 (965/64) (1943/128):=
 cover_leaf zcx cy.1 cy.2
theorem zeE:Covers 12 12 13 14 0 (1917/128) (1943/128):=(join zeC zeD)
def zcy:Plan:=⟨(1943/128),(15667/1024),1,10,12,12,13,14,0,81004080,16042993,938244461,1000000000,2772576918912,(392649561695/94446779898003456),⟨262586806,23871528,23871528,0,0,35289798,0,2520700⟩⟩
private theorem cB:Valid zcy/\yes zcy:=
 ub9 zcy (by decide +kernel) (ub8 zcy ⟨0,0,35289798,0,0⟩ ⟨23871528,0,35289798,0,0⟩ (by decide +kernel))
theorem zeF:Covers 12 12 13 14 0 (1943/128) (15667/1024):=
 cover_leaf zcy cB.1 cB.2
def zcz:Plan:=⟨(15667/1024),(7895/512),1,10,12,12,13,14,0,80878128,16168945,934642752,1000000000,2772576918912,(130798192373/0x6f6b0880000000),⟨262586806,23871528,23871528,0,0,35289798,0,2520700⟩⟩
private theorem cF:Valid zcz/\yes zcz:=
 ub9 zcz (by decide +kernel) (ub8 zcz ⟨0,0,35289798,0,0⟩ ⟨23871528,0,35289798,0,0⟩ (by decide +kernel))
theorem zeG:Covers 12 12 13 14 0 (15667/1024) (7895/512):=
 cover_leaf zcz cF.1 cF.2
theorem zeH:Covers 12 12 13 14 0 (1943/128) (7895/512):=(join zeF zeG)
def zcA:Plan:=⟨(7895/512),(15935/1024),1,10,12,12,13,14,0,80729648,16317425,931068589,1000000000,2772576918912,(293312354717/0xf9bb680a800000),⟨262586806,23871528,23871528,0,0,35289798,0,2520700⟩⟩
private theorem cH:Valid zcA/\yes zcA:=
 ub9 zcA (by decide +kernel) (ub8 zcA ⟨0,0,35289798,0,0⟩ ⟨23871528,0,35289798,0,0⟩ (by decide +kernel))
theorem zeI:Covers 12 12 13 14 0 (7895/512) (15935/1024):=
 cover_leaf zcA cH.1 cH.2
def zcB:Plan:=⟨(15935/1024),(1005/64),1,10,12,12,13,14,0,80581168,16465905,927521658,1000000000,2772576918912,(293092659997/0xf8c7dba5000000),⟨262586806,23871528,23871528,0,0,35289798,0,2520700⟩⟩
private theorem cN:Valid zcB/\yes zcB:=
 ub9 zcB (by decide +kernel) (ub8 zcB ⟨0,0,35289798,0,0⟩ ⟨23871528,0,35289798,0,0⟩ (by decide +kernel))
theorem zeJ:Covers 12 12 13 14 0 (15935/1024) (1005/64):=
 cover_leaf zcB cN.1 cN.2
theorem zeK:Covers 12 12 13 14 0 (7895/512) (1005/64):=(join zeI zeJ)
def zcC:Plan:=⟨(1005/64),(47185871/2796200),0,6,12,12,13,14,0,70891199,17694702,960451449,1000000000,1964846152960,(90366880073/0x98a8de98000000),⟨124131945,11284723,11284723,0,0,99559295,0,7111379⟩⟩
private theorem cO:Valid zcC/\yes zcC:=
 ub9 zcC (by decide +kernel) (ub8 zcC ⟨0,0,99559295,0,0⟩ ⟨11284723,0,99559295,0,0⟩ (by decide +kernel))
theorem zeL:Covers 12 12 13 14 0 (1005/64) (47185871/2796200):=
 cover_leaf zcC cO.1 cO.2
theorem K77:Covers 12 12 13 14 0 (141/10) (47185871/2796200):=(join (join (join zep zes) (join zev zey)) (join (join zeB zeE) (join zeH (join zeK zeL))))
