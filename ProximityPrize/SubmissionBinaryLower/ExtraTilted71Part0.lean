import ProximityPrize.SubmissionBinaryLower.TiltedCommon69
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uje
open ubl
open ubi uke
open ukM (A mult azh)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 1024
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open lK unw Sf uck ucK
open ukq (akE)
open up4 (Model)
open ukM (A mult azh)
open ubx (ufs)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
def dmT:Do:=⟨(13631473/1048575),(14081312651/1073740800),2,10,10,6,12,13,0,95661105,13751282,899083730,10000000000,35260000007744,(908065735227/120672975522365440),⟨78125000,8680556,8680556,0,37522401,4277986846,0,0⟩⟩
private lemma nna:Valid dmT/\EI dmT:=
 ET dmT (by decide+kernel) (EY dmT ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide+kernel))
lemma mw6:sV 10 6 12 13 0 (13631473/1048575) (14081312651/1073740800):=
 ER dmT nna.1 nna.2
def dmU:Do:=⟨(14081312651/1073740800),(6773/512),2,10,10,6,12,13,0,95421487,13871091,899083730,10000000000,35260000007744,(2721471550931/362018926567096320),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private lemma nnb:Valid dmU/\EI dmU:=
 ET dmU (by decide+kernel) (EY dmU ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide+kernel))
lemma mw7:sV 10 6 12 13 0 (14081312651/1073740800) (6773/512):=
 ER dmU nnb.1 nnb.2
lemma mw5:sV 10 6 12 13 0 (13631473/1048575) (6773/512):=(join mw6 mw7)
def dol:Do:=⟨(6773/512),(6829/512),2,10,10,6,12,13,0,95192111,13985779,895772185,10000000000,35260000007744,(369980875993/49184389422120960),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private lemma nnw:Valid dol/\EI dol:=
 ET dol (by decide+kernel) (EY dol ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide+kernel))
lemma mxD:sV 10 6 12 13 0 (6773/512) (6829/512):=
 ER dol nnw.1 nnw.2
def don:Do:=⟨(6829/512),(6885/512),2,10,10,6,12,13,0,94962735,14100467,895772185,10000000000,35260000007744,(4065960203603/541028283643330560),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private lemma nnx:Valid don/\EI don:=
 ET don (by decide+kernel) (EY don ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide+kernel))
lemma mxE:sV 10 6 12 13 0 (6829/512) (6885/512):=
 ER don nnx.1 nnx.2
lemma mxC:sV 10 6 12 13 0 (6773/512) (6885/512):=(join mxD mxE)
def doy:Do:=⟨(6885/512),(3469/256),2,10,10,6,12,13,0,94745647,14209011,892484945,10000000000,35260000007744,(4062335919443/539042857164472320),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private lemma nnH:Valid doy/\EI doy:=
 ET doy (by decide+kernel) (EY doy ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide+kernel))
lemma mxT:sV 10 6 12 13 0 (6885/512) (3469/256):=
 ER doy nnH.1 nnH.2
def doz:Do:=⟨(3469/256),(6991/512),2,10,10,6,12,13,0,94528559,14317555,892484945,10000000000,35260000007744,(4058711635283/539042857164472320),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private lemma nnI:Valid doz/\EI doz:=
 ET doz (by decide+kernel) (EY doz ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide+kernel))
lemma mxU:sV 10 6 12 13 0 (3469/256) (6991/512):=
 ER doz nnI.1 nnI.2
lemma mxS:sV 10 6 12 13 0 (6885/512) (6991/512):=(join mxT mxU)
def doA:Do:=⟨(6991/512),(14081/1024),2,10,10,6,12,13,0,94325807,14418931,892484945,10000000000,35260000007744,(4046951092519/539042857164472320),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private lemma nnJ:Valid doA/\EI doA:=
 ET doA (by decide+kernel) (EY doA ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide+kernel))
lemma mxW:sV 10 6 12 13 0 (6991/512) (14081/1024):=
 ER doA nnJ.1 nnJ.2
def doB:Do:=⟨(14081/1024),(3545/256),2,10,10,6,12,13,0,94123055,14520307,889221743,10000000000,35260000007744,(4043644359463/537071949151469568),⟨0,0,0,0,37522401,37522401,0,0⟩⟩
private lemma nnK:Valid doB/\EI doB:=
 ET doB (by decide+kernel) (EY doB ⟨0,0,37522401,0,37522401⟩ ⟨0,0,37522401,0,37522401⟩ (by decide+kernel))
lemma mxX:sV 10 6 12 13 0 (14081/1024) (3545/256):=
 ER doB nnK.1 nnK.2
lemma mxV:sV 10 6 12 13 0 (6991/512) (3545/256):=(join mxW mxX)
def doC:Do:=⟨(3545/256),(7139/512),2,12,10,6,12,13,0,105733719,14620659,820243266,10000000000,42780000000000,(2574232978667/247705172032094208),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma nnL:Valid doC/\EI doC:=
 ET doC (by decide+kernel) (EY doC ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma mxZ:sV 10 6 12 13 0 (3545/256) (7139/512):=
 ER doC nnL.1 nnL.2
def doD:Do:=⟨(7139/512),(1797/128),2,12,10,6,12,13,0,105533017,14721010,820243266,10000000000,42780000000000,(428693036957/41284195338682368),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma nnM:Valid doD/\EI doD:=
 ET doD (by decide+kernel) (EY doD ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma uDWk:sV 10 6 12 13 0 (7139/512) (1797/128):=
 ER doD nnM.1 nnM.2
lemma mxY:sV 10 6 12 13 0 (3545/256) (1797/128):=(join mxZ uDWk)
def doE:Do:=⟨(1797/128),(1809/128),2,12,10,6,12,13,0,105336409,14819314,820243266,10000000000,42780000000000,(47594921973/4587132815409152),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma nnN:Valid doE/\EI doE:=
 ET doE (by decide+kernel) (EY doE ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma uDWm:sV 10 6 12 13 0 (1797/128) (1809/128):=
 ER doE nnN.1 nnN.2
def doF:Do:=⟨(1809/128),(1821/128),2,12,10,6,12,13,0,105139801,14917618,817486144,10000000000,42780000000000,(428015558557/41145424844685312),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma nnO:Valid doF/\EI doF:=
 ET doF (by decide+kernel) (EY doF ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma mx3:sV 10 6 12 13 0 (1809/128) (1821/128):=
 ER doF nnO.1 nnO.2
lemma uDWl:sV 10 6 12 13 0 (1797/128) (1821/128):=(join uDWm mx3)
def doG:Do:=⟨(1821/128),(14661/1024),2,12,10,6,12,13,0,104949337,15012850,817486144,10000000000,42780000000000,(142562468319/13715141614895104),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma nnP:Valid doG/\EI doG:=
 ET doG (by decide+kernel) (EY doG ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma mx5:sV 10 6 12 13 0 (1821/128) (14661/1024):=
 ER doG nnP.1 nnP.2
def doH:Do:=⟨(14661/1024),(7377/512),2,12,10,6,12,13,0,104758873,15108082,814747494,10000000000,42780000000000,(103392228979/9941232503488512),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma nnQ:Valid doH/\EI doH:=
 ET doH (by decide+kernel) (EY doH ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma mx6:sV 10 6 12 13 0 (14661/1024) (7377/512):=
 ER doH nnQ.1 nnQ.2
lemma mx4:sV 10 6 12 13 0 (1821/128) (7377/512):=(join mx5 mx6)
def doI:Do:=⟨(7377/512),(14845/1024),2,12,10,6,12,13,0,104572505,15201266,814747494,10000000000,42780000000000,(103316004467/9941232503488512),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma nmR:Valid doI/\EI doI:=
 ET doI (by decide+kernel) (EY doI ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma mx8:sV 10 6 12 13 0 (7377/512) (14845/1024):=
 ER doI nmR.1 nmR.2
def doJ:Do:=⟨(14845/1024),(1867/128),2,12,10,6,12,13,0,104386137,15294450,814747494,10000000000,42780000000000,(34413259985/3313744167829504),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma nmS:Valid doJ/\EI doJ:=
 ET doJ (by decide+kernel) (EY doJ ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma uDWt:sV 10 6 12 13 0 (14845/1024) (1867/128):=
 ER doJ nmS.1 nmS.2
lemma mx7:sV 10 6 12 13 0 (7377/512) (1867/128):=(join mx8 uDWt)
def doK:Do:=⟨(1867/128),(15023/1024),2,12,10,6,12,13,0,104207961,15383538,812027132,10000000000,42780000000000,(1134835965681/108988436731396096),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma nmT:Valid doK/\EI doK:=
 ET doK (by decide+kernel) (EY doK ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma myb:sV 10 6 12 13 0 (1867/128) (15023/1024):=
 ER doK nmT.1 nmT.2
def doL:Do:=⟨(15023/1024),(7555/512),2,12,10,6,12,13,0,104029785,15472626,812027132,10000000000,42780000000000,(1134034351857/108988436731396096),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma nmU:Valid doL/\EI doL:=
 ET doL (by decide+kernel) (EY doL ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma myc:sV 10 6 12 13 0 (15023/1024) (7555/512):=
 ER doL nmU.1 nmU.2
lemma mya:sV 10 6 12 13 0 (1867/128) (7555/512):=(join myb myc)
def doM:Do:=⟨(7555/512),(1899/128),2,12,10,6,12,13,0,103861849,15556594,812027132,10000000000,42780000000000,(1133278807793/108988436731396096),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma nmV:Valid doM/\EI doM:=
 ET doM (by decide+kernel) (EY doM ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma mye:sV 10 6 12 13 0 (7555/512) (1899/128):=
 ER doM nmV.1 nmV.2
def doN:Do:=⟨(1899/128),(7637/512),2,12,10,6,12,13,0,103693913,15640562,809324876,10000000000,42780000000000,(5086177140799/488815857317707776),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma nmW:Valid doN/\EI doN:=
 ET doN (by decide+kernel) (EY doN ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma myf:sV 10 6 12 13 0 (1899/128) (7637/512):=
 ER doN nmW.1 nmW.2
lemma myd:sV 10 6 12 13 0 (7555/512) (7637/512):=(join mye myf)
def dmV:Do:=⟨(7637/512),(15353/1024),2,12,10,6,12,13,0,103532121,15721458,809324876,10000000000,42780000000000,(5082966378559/488815857317707776),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma nnc:Valid dmV/\EI dmV:=
 ET dmV (by decide+kernel) (EY dmV ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma mw9:sV 10 6 12 13 0 (7637/512) (15353/1024):=
 ER dmV nnc.1 nnc.2
def dmW:Do:=⟨(15353/1024),(1929/128),2,12,10,6,12,13,0,103370331,15802353,809324876,10000000000,42780000000000,(5079755656009/488815857317707776),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma nnd:Valid dmW/\EI dmW:=
 ET dmW (by decide+kernel) (EY dmW ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma mxa:sV 10 6 12 13 0 (15353/1024) (1929/128):=
 ER dmW nnd.1 nnd.2
lemma mw8:sV 10 6 12 13 0 (7637/512) (1929/128):=(join mw9 mxa)
def dmX:Do:=⟨(1929/128),(7753/512),2,12,10,6,12,13,0,103218779,15878129,806640546,10000000000,42780000000000,(5076748106569/487194576285597696),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma nne:Valid dmX/\EI dmX:=
 ET dmX (by decide+kernel) (EY dmX ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma mxc:sV 10 6 12 13 0 (1929/128) (7753/512):=
 ER dmX nne.1 nne.2
def dmY:Do:=⟨(7753/512),(3895/256),2,12,10,6,12,13,0,103067227,15953905,806640546,10000000000,42780000000000,(5073740557129/487194576285597696),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma nnf:Valid dmY/\EI dmY:=
 ET dmY (by decide+kernel) (EY dmY ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma mxd:sV 10 6 12 13 0 (7753/512) (3895/256):=
 ER dmY nnf.1 nnf.2
lemma mxb:sV 10 6 12 13 0 (1929/128) (3895/256):=(join mxc mxd)
def dmZ:Do:=⟨(3895/256),(489/32),2,12,10,6,12,13,0,102927963,16023537,806640546,10000000000,42780000000000,(5070976863049/487194576285597696),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma nng:Valid dmZ/\EI dmZ:=
 ET dmZ (by decide+kernel) (EY dmZ ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma mxf:sV 10 6 12 13 0 (3895/256) (489/32):=
 ER dmZ nng.1 nng.2
def dm0:Do:=⟨(489/32),(3929/256),2,12,10,6,12,13,0,102788699,16093169,806640546,10000000000,42780000000000,(5068213168969/487194576285597696),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma nnh:Valid dm0/\EI dm0:=
 ET dm0 (by decide+kernel) (EY dm0 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma mwg:sV 10 6 12 13 0 (489/32) (3929/256):=
 ER dm0 nnh.1 nnh.2
lemma mxe:sV 10 6 12 13 0 (3895/256) (3929/256):=(join mxf mwg)
def dm1:Do:=⟨(3929/256),(15779/1024),2,12,10,6,12,13,0,102659675,16157681,803973963,10000000000,42780000000000,(5055683774647/485584014082572288),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma nni:Valid dm1/\EI dm1:=
 ET dm1 (by decide+kernel) (EY dm1 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma mwi:sV 10 6 12 13 0 (3929/256) (15779/1024):=
 ER dm1 nni.1 nni.2
def dm2:Do:=⟨(15779/1024),(7921/512),2,12,10,6,12,13,0,102530651,16222193,803973963,10000000000,42780000000000,(5053177580215/485584014082572288),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma nnj:Valid dm2/\EI dm2:=
 ET dm2 (by decide+kernel) (EY dm2 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma mwj:sV 10 6 12 13 0 (15779/1024) (7921/512):=
 ER dm2 nnj.1 nnj.2
lemma mwh:sV 10 6 12 13 0 (3929/256) (7921/512):=(join mwi mwj)
def dn6:Do:=⟨(7921/512),(15901/1024),2,12,10,6,12,13,0,102409819,16282609,803973963,10000000000,42780000000000,(5050830509239/485584014082572288),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBKT:Valid dn6/\EI dn6:=
 ET dn6 (by decide+kernel) (EY dn6 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma mwl:sV 10 6 12 13 0 (7921/512) (15901/1024):=
 ER dn6 uBKT.1 uBKT.2
def dn7:Do:=⟨(15901/1024),(1995/128),2,12,10,6,12,13,0,102288987,16343025,803973963,10000000000,42780000000000,(5048483438263/485584014082572288),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma nnl:Valid dn7/\EI dn7:=
 ET dn7 (by decide+kernel) (EY dn7 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma mwm:sV 10 6 12 13 0 (15901/1024) (1995/128):=
 ER dn7 nnl.1 nnl.2
lemma mwk:sV 10 6 12 13 0 (7921/512) (1995/128):=(join mwl mwm)
def doa:Do:=⟨(1995/128),(8007/512),2,12,10,6,12,13,0,102178395,16398321,803973963,10000000000,42780000000000,(5046335271607/485584014082572288),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma nnm:Valid doa/\EI doa:=
 ET doa (by decide+kernel) (EY doa ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma mwo:sV 10 6 12 13 0 (1995/128) (8007/512):=
 ER doa nnm.1 nnm.2
def dob:Do:=⟨(8007/512),(4017/256),2,12,10,6,12,13,0,102067803,16453617,801324952,10000000000,42780000000000,(5044187104951/483984065012170752),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma nnn:Valid dob/\EI dob:=
 ET dob (by decide+kernel) (EY dob ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma mwp:sV 10 6 12 13 0 (8007/512) (4017/256):=
 ER dob nnn.1 nnn.2
lemma mwn:sV 10 6 12 13 0 (1995/128) (4017/256):=(join mwo mwp)
def dod:Do:=⟨(4017/256),(16129/1024),1,10,10,6,12,13,0,80499857,16516081,926484401,10000000000,27979473682816,(73243087529/17486807530733568),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private lemma nno:Valid dod/\EI dod:=
 ET dod (by decide+kernel) (EY dod ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide+kernel))
lemma mxr:sV 10 6 12 13 0 (4017/256) (16129/1024):=
 ER dod nno.1 nno.2
def doe:Do:=⟨(16129/1024),(8095/512),1,10,10,6,12,13,0,80437393,16578545,926484401,10000000000,27979473682816,(73219981705/17486807530733568),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private lemma nnp:Valid doe/\EI doe:=
 ET doe (by decide+kernel) (EY doe ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide+kernel))
lemma mxs:sV 10 6 12 13 0 (16129/1024) (8095/512):=
 ER doe nnp.1 nnp.2
lemma mxq:sV 10 6 12 13 0 (4017/256) (8095/512):=(join mxr mxs)
def dof:Do:=⟨(8095/512),(4065/256),1,10,10,6,12,13,0,80365713,16650225,922968328,10000000000,27979473682816,(8132607425/1935604875001856),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private lemma nnq:Valid dof/\EI dof:=
 ET dof (by decide+kernel) (EY dof ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide+kernel))
lemma mxu:sV 10 6 12 13 0 (8095/512) (4065/256):=
 ER dof nnq.1 nnq.2
def dog:Do:=⟨(4065/256),(8165/512),1,10,10,6,12,13,0,80294033,16721905,922968328,10000000000,27979473682816,(73166951945/17420443875016704),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private lemma nnr:Valid dog/\EI dog:=
 ET dog (by decide+kernel) (EY dog ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide+kernel))
lemma mxv:sV 10 6 12 13 0 (4065/256) (8165/512):=
 ER dog nnr.1 nnr.2
lemma mxt:sV 10 6 12 13 0 (8095/512) (8165/512):=(join mxu mxv)
def doh:Do:=⟨(8165/512),(8205/512),1,10,10,6,12,13,0,80212114,16803824,919478842,10000000000,27979473682816,(1170186393889/277673312513949696),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private lemma nns:Valid doh/\EI doh:=
 ET doh (by decide+kernel) (EY doh ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide+kernel))
lemma mxx:sV 10 6 12 13 0 (8165/512) (8205/512):=
 ER doh nns.1 nns.2
def doi:Do:=⟨(8205/512),(8245/512),1,10,10,6,12,13,0,80130194,16885744,919478842,10000000000,27979473682816,(1169701550369/277673312513949696),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private lemma nnt:Valid doi/\EI doi:=
 ET doi (by decide+kernel) (EY doi ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide+kernel))
lemma mxy:sV 10 6 12 13 0 (8205/512) (8245/512):=
 ER doi nnt.1 nnt.2
lemma mxw:sV 10 6 12 13 0 (8165/512) (8245/512):=(join mxx mxy)
def doj:Do:=⟨(8245/512),(16579/1024),1,10,10,6,12,13,0,80039058,16976880,916015642,10000000000,27979473682816,(389720720651/92209153711276032),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private lemma nnu:Valid doj/\EI doj:=
 ET doj (by decide+kernel) (EY doj ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide+kernel))
lemma mxA:sV 10 6 12 13 0 (8245/512) (16579/1024):=
 ER doj nnu.1 nnu.2
def dok:Do:=⟨(16579/1024),(4167/256),1,10,10,6,12,13,0,79947922,17068016,916015642,10000000000,27979473682816,(1168622773537/276627461133828096),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private lemma nnv:Valid dok/\EI dok:=
 ET dok (by decide+kernel) (EY dok ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide+kernel))
lemma mxB:sV 10 6 12 13 0 (16579/1024) (4167/256):=
 ER dok nnv.1 nnv.2
lemma mxz:sV 10 6 12 13 0 (8245/512) (4167/256):=(join mxA mxB)
def doo:Do:=⟨(4167/256),(8383/512),1,10,10,6,12,13,0,79847570,17168368,912578432,10000000000,27979473682816,(1168028840225/275589458470895616),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private lemma nny:Valid doo/\EI doo:=
 ET doo (by decide+kernel) (EY doo ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide+kernel))
lemma mxG:sV 10 6 12 13 0 (4167/256) (8383/512):=
 ER doo nny.1 nny.2
def dop:Do:=⟨(8383/512),(527/32),1,10,10,6,12,13,0,79747218,17268720,912578432,10000000000,27979473682816,(129714989657/30621050941210624),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private lemma nnz:Valid dop/\EI dop:=
 ET dop (by decide+kernel) (EY dop ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide+kernel))
lemma uDWR:sV 10 6 12 13 0 (8383/512) (527/32):=
 ER dop nnz.1 nnz.2
lemma mxF:sV 10 6 12 13 0 (4167/256) (527/32):=(join mxG uDWR)
def doq:Do:=⟨(527/32),(4243/256),1,10,10,6,12,13,0,79636626,17379312,909166921,10000000000,27979473682816,(4655347111945/1098236866584379392),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private lemma nnA:Valid doq/\EI doq:=
 ET doq (by decide+kernel) (EY doq ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide+kernel))
lemma mxJ:sV 10 6 12 13 0 (527/32) (4243/256):=
 ER doq nnA.1 nnA.2
def dor:Do:=⟨(4243/256),(2135/128),1,10,10,6,12,13,0,79526034,17489904,905780821,10000000000,27979473682816,(4652800731145/1094146594745352192),⟨0,0,0,0,0,0,448419225,34493787⟩⟩
private lemma nnB:Valid dor/\EI dor:=
 ET dor (by decide+kernel) (EY dor ⟨0,0,0,448419225,0⟩ ⟨0,0,0,448419225,0⟩ (by decide+kernel))
lemma uDWU:sV 10 6 12 13 0 (4243/256) (2135/128):=
 ER dor nnB.1 nnB.2
lemma mxI:sV 10 6 12 13 0 (527/32) (2135/128):=(join mxJ uDWU)
def dos:Do:=⟨(2135/128),(17209/1024),1,10,10,6,12,13,0,79393938,17622000,905780821,10000000000,27979473682816,(4649759220745/1094146594745352192),⟨0,0,0,0,0,0,448419225,34493787⟩⟩
private lemma nnC:Valid dos/\EI dos:=
 ET dos (by decide+kernel) (EY dos ⟨0,0,0,448419225,0⟩ ⟨0,0,0,448419225,0⟩ (by decide+kernel))
lemma mxM:sV 10 6 12 13 0 (2135/128) (17209/1024):=
 ER dos nnC.1 nnC.2
def dou:Do:=⟨(17209/1024),(8669/512),1,10,10,6,12,13,0,79261842,17754096,902419851,10000000000,27979473682816,(4646717710345/1090086678929866752),⟨0,0,0,0,0,0,448419225,34493787⟩⟩
private lemma nnD:Valid dou/\EI dou:=
 ET dou (by decide+kernel) (EY dou ⟨0,0,0,448419225,0⟩ ⟨0,0,0,448419225,0⟩ (by decide+kernel))
lemma mxN:sV 10 6 12 13 0 (17209/1024) (8669/512):=
 ER dou nnD.1 nnD.2
lemma mxL:sV 10 6 12 13 0 (2135/128) (8669/512):=(join mxM mxN)
def dov:Do:=⟨(8669/512),(8745/512),1,10,10,6,12,13,0,79106195,17909743,899083730,10000000000,27979473682816,(928626787349/217211355940257792),⟨0,0,0,0,0,0,448419225,34493787⟩⟩
private lemma nnE:Valid dov/\EI dov:=
 ET dov (by decide+kernel) (EY dov ⟨0,0,0,448419225,0⟩ ⟨0,0,0,448419225,0⟩ (by decide+kernel))
lemma mxP:sV 10 6 12 13 0 (8669/512) (8745/512):=
 ER dov nnE.1 nnE.2
def dow:Do:=⟨(8745/512),(8821/512),1,10,10,6,12,13,0,78950547,18065391,895772185,10000000000,27979473682816,(84355457119/19673755768848384),⟨0,0,0,0,0,0,448419225,34493787⟩⟩
private lemma nnF:Valid dow/\EI dow:=
 ET dow (by decide+kernel) (EY dow ⟨0,0,0,448419225,0⟩ ⟨0,0,0,448419225,0⟩ (by decide+kernel))
lemma mxQ:sV 10 6 12 13 0 (8745/512) (8821/512):=
 ER dow nnF.1 nnF.2
lemma mxO:sV 10 6 12 13 0 (8669/512) (8821/512):=(join mxP mxQ)
def dox:Do:=⟨(8821/512),(80740271/4194300),0,6,10,6,12,13,0,70868207,20185068,892484945,10000000000,20364210557440,(24641264801/10889754690191360),⟨0,0,0,0,0,0,1265076754,97313596⟩⟩
private lemma nnG:Valid dox/\EI dox:=
 ET dox (by decide+kernel) (EY dox ⟨0,0,0,1265076748,0⟩ ⟨0,0,0,1265076748,0⟩ (by decide+kernel))
lemma mxR:sV 10 6 12 13 0 (8821/512) (80740271/4194300):=
 ER dox nnG.1 nnG.2
lemma ls8:sV 10 6 12 13 0 (13631473/1048575) (80740271/4194300):=(join (join (join (join mw5 (join mxC mxS)) (join mxV (join mxY uDWl))) (join (join mx4 (join mx7 mya)) (join myd (join mw8 mxb)))) (join (join (join mxe (join mwh mwk)) (join mwn (join mxq mxt))) (join (join mxw (join mxz mxF)) (join (join mxI mxL) (join mxO mxR)))))
def doO:Do:=⟨(661/50),(341241/25600),2,10,10,8,12,13,0,95209231,13977219,895772185,10000000000,35260000007744,(4070075454323/541028283643330560),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private lemma nmX:Valid doO/\EI doO:=
 ET doO (by decide+kernel) (EY doO ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide+kernel))
lemma mxh:sV 10 8 12 13 0 (661/50) (341241/25600):=
 ER doO nmX.1 nmX.2
def doP:Do:=⟨(341241/25600),(6881/512),2,10,10,8,12,13,0,94979119,14092275,895772185,10000000000,35260000007744,(4066233734483/541028283643330560),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private lemma nmY:Valid doP/\EI doP:=
 ET doP (by decide+kernel) (EY doP ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide+kernel))
lemma mxi:sV 10 8 12 13 0 (341241/25600) (6881/512):=
 ER doP nmY.1 nmY.2
lemma mxg:sV 10 8 12 13 0 (661/50) (6881/512):=(join mxh mxi)
def doT:Do:=⟨(6881/512),(3467/256),2,10,10,8,12,13,0,94762031,14200819,892484945,10000000000,35260000007744,(4062609450323/539042857164472320),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private lemma uBLB:Valid doT/\EI doT:=
 ET doT (by decide+kernel) (EY doT ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide+kernel))
lemma mxo:sV 10 8 12 13 0 (6881/512) (3467/256):=
 ER doT uBLB.1 uBLB.2
def doU:Do:=⟨(3467/256),(6987/512),2,10,10,8,12,13,0,94544943,14309363,892484945,10000000000,35260000007744,(4058985166163/539042857164472320),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private lemma nn4:Valid doU/\EI doU:=
 ET doU (by decide+kernel) (EY doU ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide+kernel))
lemma mxp:sV 10 8 12 13 0 (3467/256) (6987/512):=
 ER doU nn4.1 nn4.2
lemma mxn:sV 10 8 12 13 0 (6881/512) (6987/512):=(join mxo mxp)
def doV:Do:=⟨(6987/512),(14073/1024),2,10,10,8,12,13,0,94342191,14410739,892484945,10000000000,35260000007744,(122642978887/16334632035287040),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private lemma nn5:Valid doV/\EI doV:=
 ET doV (by decide+kernel) (EY doV ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide+kernel))
lemma myr:sV 10 8 12 13 0 (6987/512) (14073/1024):=
 ER doV nn5.1 nn5.2
def doW:Do:=⟨(14073/1024),(3543/256),2,10,10,8,12,13,0,94139439,14512115,889221743,10000000000,35260000007744,(1347970523405/179023983050489856),⟨0,0,0,0,37522401,37522401,0,0⟩⟩
private lemma nn6:Valid doW/\EI doW:=
 ET doW (by decide+kernel) (EY doW ⟨0,0,37522401,0,37522401⟩ ⟨0,0,37522401,0,37522401⟩ (by decide+kernel))
lemma myt:sV 10 8 12 13 0 (14073/1024) (3543/256):=
 ER doW nn6.1 nn6.2
lemma myq:sV 10 8 12 13 0 (6987/512) (3543/256):=(join myr myt)
def doX:Do:=⟨(3543/256),(7135/512),2,12,10,8,12,13,0,105750103,14612467,820243266,10000000000,42780000000000,(95348235121/9174265630818304),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma nn7:Valid doX/\EI doX:=
 ET doX (by decide+kernel) (EY doX ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma myv:sV 10 8 12 13 0 (3543/256) (7135/512):=
 ER doX nn7.1 nn7.2
def doY:Do:=⟨(7135/512),(449/32),2,12,10,8,12,13,0,105549401,14712818,820243266,10000000000,42780000000000,(1286163795671/123852586016047104),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma nn8:Valid doY/\EI doY:=
 ET doY (by decide+kernel) (EY doY ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma myw:sV 10 8 12 13 0 (7135/512) (449/32):=
 ER doY nn8.1 nn8.2
lemma myu:sV 10 8 12 13 0 (3543/256) (449/32):=(join myv myw)
def doZ:Do:=⟨(449/32),(113/8),2,12,10,8,12,13,0,105352793,14811122,820243266,10000000000,42780000000000,(1285147578071/123852586016047104),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma noa:Valid doZ/\EI doZ:=
 ET doZ (by decide+kernel) (EY doZ ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma myy:sV 10 8 12 13 0 (449/32) (113/8):=
 ER doZ noa.1 noa.2
def do1:Do:=⟨(113/8),(455/32),2,12,10,8,12,13,0,105156185,14909426,817486144,10000000000,42780000000000,(1284131360471/123436274534055936),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma nob:Valid do1/\EI do1:=
 ET do1 (by decide+kernel) (EY do1 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma myz:sV 10 8 12 13 0 (113/8) (455/32):=
 ER do1 nob.1 nob.2
lemma myx:sV 10 8 12 13 0 (449/32) (455/32):=(join myy myz)
def dnU:Do:=⟨(455/32),(14653/1024),2,12,10,8,12,13,0,104965721,15004658,817486144,10000000000,42780000000000,(1283146899671/123436274534055936),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma noc:Valid dnU/\EI dnU:=
 ET dnU (by decide+kernel) (EY dnU ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma myB:sV 10 8 12 13 0 (455/32) (14653/1024):=
 ER dnU noc.1 noc.2
def dnV:Do:=⟨(14653/1024),(7373/512),2,12,10,8,12,13,0,104775257,15099890,814747494,10000000000,42780000000000,(103398930035/9941232503488512),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma uBLK:Valid dnV/\EI dnV:=
 ET dnV (by decide+kernel) (EY dnV ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma myC:sV 10 8 12 13 0 (14653/1024) (7373/512):=
 ER dnV uBLK.1 uBLK.2
lemma myA:sV 10 8 12 13 0 (455/32) (7373/512):=(join myB myC)
def dnW:Do:=⟨(7373/512),(14837/1024),2,12,10,8,12,13,0,104588889,15193074,814747494,10000000000,42780000000000,(34440901841/3313744167829504),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma noe:Valid dnW/\EI dnW:=
 ET dnW (by decide+kernel) (EY dnW ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma myE:sV 10 8 12 13 0 (7373/512) (14837/1024):=
 ER dnW noe.1 noe.2
def dnX:Do:=⟨(14837/1024),(933/64),2,12,10,8,12,13,0,104402521,15286258,814747494,10000000000,42780000000000,(103246481011/9941232503488512),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma nof:Valid dnX/\EI dnX:=
 ET dnX (by decide+kernel) (EY dnX ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma myF:sV 10 8 12 13 0 (14837/1024) (933/64):=
 ER dnX nof.1 nof.2
lemma myD:sV 10 8 12 13 0 (7373/512) (933/64):=(join myE myF)
def dnY:Do:=⟨(933/64),(15015/1024),2,12,10,8,12,13,0,104224345,15375346,812027132,10000000000,42780000000000,(1134909677297/108988436731396096),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma nog:Valid dnY/\EI dnY:=
 ET dnY (by decide+kernel) (EY dnY ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma myH:sV 10 8 12 13 0 (933/64) (15015/1024):=
 ER dnY nog.1 nog.2
def dnZ:Do:=⟨(15015/1024),(7551/512),2,12,10,8,12,13,0,104046169,15464434,812027132,10000000000,42780000000000,(162015437639/15569776675913728),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma noh:Valid dnZ/\EI dnZ:=
 ET dnZ (by decide+kernel) (EY dnZ ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma myI:sV 10 8 12 13 0 (15015/1024) (7551/512):=
 ER dnZ noh.1 noh.2
lemma myG:sV 10 8 12 13 0 (933/64) (7551/512):=(join myH myI)
def dn2:Do:=⟨(7551/512),(15203/1024),1,10,10,8,12,13,0,81448080,15567858,944474405,10000000000,27055714296832,(26236561413/6338260439662592),⟨0,0,0,0,0,0,553488757,42576058⟩⟩
private lemma noi:Valid dn2/\EI dn2:=
 ET dn2 (by decide+kernel) (EY dn2 ⟨0,0,0,553488754,0⟩ ⟨0,0,0,553488754,0⟩ (by decide+kernel))
lemma myK:sV 10 8 12 13 0 (7551/512) (15203/1024):=
 ER dn2 noi.1 noi.2
def dn3:Do:=⟨(15203/1024),(1913/128),1,10,10,8,12,13,0,81344656,15671282,944474405,10000000000,27055714296832,(1180017130849/285221719784816640),⟨0,0,0,0,0,0,553488757,42576058⟩⟩
private lemma noj:Valid dn3/\EI dn3:=
 ET dn3 (by decide+kernel) (EY dn3 ⟨0,0,0,553488754,0⟩ ⟨0,0,0,553488754,0⟩ (by decide+kernel))
lemma myL:sV 10 8 12 13 0 (15203/1024) (1913/128):=
 ER dn3 noj.1 noj.2
lemma myJ:sV 10 8 12 13 0 (7551/512) (1913/128):=(join myK myL)
def dn4:Do:=⟨(1913/128),(7713/512),1,10,10,8,12,13,0,81219729,15796209,940820729,10000000000,27055714296832,(393086133985/94706115526262784),⟨0,0,0,0,0,0,553488757,42576058⟩⟩
private lemma nok:Valid dn4/\EI dn4:=
 ET dn4 (by decide+kernel) (EY dn4 ⟨0,0,0,553488754,0⟩ ⟨0,0,0,553488754,0⟩ (by decide+kernel))
lemma myN:sV 10 8 12 13 0 (1913/128) (7713/512):=
 ER dn4 nok.1 nok.2
def dn5:Do:=⟨(7713/512),(3887/256),1,10,10,8,12,13,0,81094801,15921137,937195213,10000000000,27055714296832,(1178499667363/283023477408006144),⟨0,0,0,0,0,0,553488757,42576058⟩⟩
private lemma nol:Valid dn5/\EI dn5:=
 ET dn5 (by decide+kernel) (EY dn5 ⟨0,0,0,553488754,0⟩ ⟨0,0,0,553488754,0⟩ (by decide+kernel))
lemma myO:sV 10 8 12 13 0 (7713/512) (3887/256):=
 ER dn5 nol.1 nol.2
lemma myM:sV 10 8 12 13 0 (1913/128) (3887/256):=(join myN myO)
def doQ:Do:=⟨(3887/256),(15693/1024),1,10,10,8,12,13,0,80946321,16069617,937195213,10000000000,27055714296832,(392532630881/94341159136002048),⟨0,0,0,0,0,0,553488757,42576058⟩⟩
private lemma nmZ:Valid doQ/\EI doQ:=
 ET doQ (by decide+kernel) (EY doQ ⟨0,0,0,553488754,0⟩ ⟨0,0,0,553488754,0⟩ (by decide+kernel))
lemma mxk:sV 10 8 12 13 0 (3887/256) (15693/1024):=
 ER doQ nmZ.1 nmZ.2
def doR:Do:=⟨(15693/1024),(7919/512),1,10,10,8,12,13,0,80797841,16218097,933597531,10000000000,27055714296832,(1176696117923/281937013823766528),⟨0,0,0,0,0,0,553488757,42576058⟩⟩
private lemma nm0:Valid doR/\EI doR:=
 ET doR (by decide+kernel) (EY doR ⟨0,0,0,553488754,0⟩ ⟨0,0,0,553488754,0⟩ (by decide+kernel))
lemma mxl:sV 10 8 12 13 0 (15693/1024) (7919/512):=
 ER doR nm0.1 nm0.2
lemma mxj:sV 10 8 12 13 0 (3887/256) (7919/512):=(join mxk mxl)
def doS:Do:=⟨(7919/512),(45088721/2796200),0,6,10,8,12,13,0,70868207,16908271,982635019,10000000000,19234285723648,(271053912811/131887039703416832),⟨0,0,0,0,0,0,1214451058,93419312⟩⟩
private lemma nn2:Valid doS/\EI doS:=
 ET doS (by decide+kernel) (EY doS ⟨0,0,0,1214451056,0⟩ ⟨0,0,0,1214451056,0⟩ (by decide+kernel))
lemma mxm:sV 10 8 12 13 0 (7919/512) (45088721/2796200):=
 ER doS nn2.1 nn2.2
lemma ls9:sV 10 8 12 13 0 (661/50) (45088721/2796200):=(join (join (join mxg (join mxn myq)) (join myu (join myx myA))) (join (join myD (join myG myJ)) (join myM (join mxj mxm))))
def dpc:Do:=⟨(701/50),(141/10),2,10,12,12,13,14,0,93593853,14784908,885982316,10000000000,35260000002560,(2690008981163/356743600505094144),⟨0,0,0,0,38773148,38773148,0,0⟩⟩
private lemma nom:Valid dpc/\EI dpc:=
 ET dpc (by decide+kernel) (EY dpc ⟨0,0,38773148,0,38773148⟩ ⟨0,0,38773148,0,38773148⟩ (by decide+kernel))
lemma myP:sV 12 12 13 14 0 (701/50) (141/10):=
 ER dpc nom.1 nom.2
lemma lta:sV 12 12 13 14 0 (701/50) (141/10):=myP
def dpd:Do:=⟨(141/10),(36333/2560),2,12,12,12,13,14,0,105211071,14881983,817486144,10000000000,42780000000000,(2568830104967/246872549068111872),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma noo:Valid dpd/\EI dpd:=
 ET dpd (by decide+kernel) (EY dpd ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma myR:sV 12 12 13 14 0 (141/10) (36333/2560):=
 ER dpd noo.1 noo.2
def dpe:Do:=⟨(36333/2560),(3657/256),2,12,12,12,13,14,0,105016921,14979058,817486144,10000000000,42780000000000,(427803846557/41145424844685312),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma noq:Valid dpe/\EI dpe:=
 ET dpe (by decide+kernel) (EY dpe ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma myS:sV 12 12 13 14 0 (36333/2560) (3657/256):=
 ER dpe noq.1 noq.2
lemma myQ:sV 12 12 13 14 0 (141/10) (3657/256):=(join myR myS)
def dpf:Do:=⟨(3657/256),(14721/1024),2,12,12,12,13,14,0,104826457,15074290,817486144,10000000000,42780000000000,(1137618579185/109721132919160832),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma nor:Valid dpf/\EI dpf:=
 ET dpf (by decide+kernel) (EY dpf ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma myU:sV 12 12 13 14 0 (3657/256) (14721/1024):=
 ER dpf nor.1 nor.2
def dpg:Do:=⟨(14721/1024),(7407/512),2,12,12,12,13,14,0,104635993,15169522,814747494,10000000000,42780000000000,(103341971059/9941232503488512),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma nos:Valid dpg/\EI dpg:=
 ET dpg (by decide+kernel) (EY dpg ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma myV:sV 12 12 13 14 0 (14721/1024) (7407/512):=
 ER dpg nos.1 nos.2
lemma myT:sV 12 12 13 14 0 (3657/256) (7407/512):=(join myU myV)
def dph:Do:=⟨(7407/512),(1863/128),2,12,12,12,13,14,0,104451673,15261682,814747494,10000000000,42780000000000,(103266584179/9941232503488512),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma nou:Valid dph/\EI dph:=
 ET dph (by decide+kernel) (EY dph ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma myX:sV 12 12 13 14 0 (7407/512) (1863/128):=
 ER dph nou.1 nou.2
def dpi:Do:=⟨(1863/128),(7497/512),2,12,12,12,13,14,0,104267353,15353842,812027132,10000000000,42780000000000,(1135103170289/108988436731396096),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma nov:Valid dpi/\EI dpi:=
 ET dpi (by decide+kernel) (EY dpi ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma myY:sV 12 12 13 14 0 (1863/128) (7497/512):=
 ER dpi nov.1 nov.2
lemma myW:sV 12 12 13 14 0 (7407/512) (7497/512):=(join myX myY)
def dpj:Do:=⟨(7497/512),(1885/128),2,12,12,12,13,14,0,104091225,15441906,812027132,10000000000,42780000000000,(1134310770417/108988436731396096),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma nox:Valid dpj/\EI dpj:=
 ET dpj (by decide+kernel) (EY dpj ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma my0:sV 12 12 13 14 0 (7497/512) (1885/128):=
 ER dpj nox.1 nox.2
def dpk:Do:=⟨(1885/128),(7583/512),2,12,12,12,13,14,0,103915097,15529970,812027132,10000000000,42780000000000,(1133518370545/108988436731396096),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma noy:Valid dpk/\EI dpk:=
 ET dpk (by decide+kernel) (EY dpk ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma my1:sV 12 12 13 14 0 (1885/128) (7583/512):=
 ER dpk noy.1 noy.2
lemma myZ:sV 12 12 13 14 0 (7497/512) (7583/512):=(join my0 my1)
def dpl:Do:=⟨(7583/512),(15251/1024),1,10,12,12,13,14,0,81398928,15617010,944474405,10000000000,27725769230848,(393448915019/95073906594938880),⟨2625868056,238715278,238715278,0,0,352897970,0,25206998⟩⟩
private lemma noz:Valid dpl/\EI dpl:=
 ET dpl (by decide+kernel) (EY dpl ⟨0,0,352897970,0,0⟩ ⟨238715278,0,352897970,0,0⟩ (by decide+kernel))
lemma my3:sV 12 12 13 14 0 (7583/512) (15251/1024):=
 ER dpl noz.1 noz.2
def dpm:Do:=⟨(15251/1024),(1917/128),1,10,12,12,13,14,0,81311888,15704050,944474405,10000000000,27725769230848,(1179818118497/285221719784816640),⟨2625868056,238715278,238715278,0,0,352897970,0,25206998⟩⟩
private lemma noA:Valid dpm/\EI dpm:=
 ET dpm (by decide+kernel) (EY dpm ⟨0,0,352897970,0,0⟩ ⟨238715278,0,352897970,0,0⟩ (by decide+kernel))
lemma my4:sV 12 12 13 14 0 (15251/1024) (1917/128):=
 ER dpm noA.1 noA.2
lemma my2:sV 12 12 13 14 0 (7583/512) (1917/128):=(join my3 my4)
def dpn:Do:=⟨(1917/128),(965/64),1,10,12,12,13,14,0,81205393,15810545,940820729,10000000000,27725769230848,(1179171334051/284118346578788352),⟨2625868056,238715278,238715278,0,0,352897970,0,25206998⟩⟩
private lemma noB:Valid dpn/\EI dpn:=
 ET dpn (by decide+kernel) (EY dpn ⟨0,0,352897970,0,0⟩ ⟨238715278,0,352897970,0,0⟩ (by decide+kernel))
lemma my6:sV 12 12 13 14 0 (1917/128) (965/64):=
 ER dpn noB.1 noB.2
def dpo:Do:=⟨(965/64),(1943/128),1,10,12,12,13,14,0,81098897,15917041,937195213,10000000000,27725769230848,(1178524543907/283023477408006144),⟨2625868056,238715278,238715278,0,0,352897970,0,25206998⟩⟩
private lemma noC:Valid dpo/\EI dpo:=
 ET dpo (by decide+kernel) (EY dpo ⟨0,0,352897970,0,0⟩ ⟨238715278,0,352897970,0,0⟩ (by decide+kernel))
lemma my7:sV 12 12 13 14 0 (965/64) (1943/128):=
 ER dpo noC.1 noC.2
lemma my5:sV 12 12 13 14 0 (1917/128) (1943/128):=(join my6 my7)
def dpp:Do:=⟨(1943/128),(15667/1024),1,10,12,12,13,14,0,80972945,16042993,937195213,10000000000,27725769230848,(1177759590179/283023477408006144),⟨2625868056,238715278,238715278,0,0,352897970,0,25206998⟩⟩
private lemma noD:Valid dpp/\EI dpp:=
 ET dpp (by decide+kernel) (EY dpp ⟨0,0,352897970,0,0⟩ ⟨238715278,0,352897970,0,0⟩ (by decide+kernel))
lemma my9:sV 12 12 13 14 0 (1943/128) (15667/1024):=
 ER dpp noD.1 noD.2
def dpq:Do:=⟨(15667/1024),(7895/512),1,10,12,12,13,14,0,80846993,16168945,933597531,10000000000,27725769230848,(1176994636451/281937013823766528),⟨2625868056,238715278,238715278,0,0,352897970,0,25206998⟩⟩
private lemma noE:Valid dpq/\EI dpq:=
 ET dpq (by decide+kernel) (EY dpq ⟨0,0,352897970,0,0⟩ ⟨238715278,0,352897970,0,0⟩ (by decide+kernel))
lemma mza:sV 12 12 13 14 0 (15667/1024) (7895/512):=
 ER dpq noE.1 noE.2
lemma my8:sV 12 12 13 14 0 (1943/128) (7895/512):=(join my9 mza)
def dpr:Do:=⟨(7895/512),(15935/1024),1,10,12,12,13,14,0,80698513,16317425,930027366,10000000000,27725769230848,(73316571625/17553678755954688),⟨2625868056,238715278,238715278,0,0,352897970,0,25206998⟩⟩
private lemma noF:Valid dpr/\EI dpr:=
 ET dpr (by decide+kernel) (EY dpr ⟨0,0,352897970,0,0⟩ ⟨238715278,0,352897970,0,0⟩ (by decide+kernel))
lemma mzc:sV 12 12 13 14 0 (7895/512) (15935/1024):=
 ER dpr noF.1 noF.2
def dps:Do:=⟨(15935/1024),(1005/64),1,10,12,12,13,14,0,80550033,16465905,926484401,10000000000,27725769230848,(8140183105/1942978614525952),⟨2625868056,238715278,238715278,0,0,352897970,0,25206998⟩⟩
private lemma noH:Valid dps/\EI dps:=
 ET dps (by decide+kernel) (EY dps ⟨0,0,352897970,0,0⟩ ⟨238715278,0,352897970,0,0⟩ (by decide+kernel))
lemma mzd:sV 12 12 13 14 0 (15935/1024) (1005/64):=
 ER dps noH.1 noH.2
lemma mzb:sV 12 12 13 14 0 (7895/512) (1005/64):=(join mzc mzd)
def dpt:Do:=⟨(1005/64),(47185871/2796200),0,6,12,12,13,14,0,70868207,17694702,959377366,10000000000,19648461543424,(271053912811/128765450359144448),⟨1241319444,112847222,112847222,0,0,995592949,0,71113782⟩⟩
private lemma noI:Valid dpt/\EI dpt:=
 ET dpt (by decide+kernel) (EY dpt ⟨0,0,995592948,0,0⟩ ⟨112847222,0,995592948,0,0⟩ (by decide+kernel))
lemma mzf:sV 12 12 13 14 0 (1005/64) (47185871/2796200):=
 ER dpt noI.1 noI.2
lemma ltb:sV 12 12 13 14 0 (141/10) (47185871/2796200):=(join (join (join myQ myT) (join myW myZ)) (join (join my2 my5) (join my8 (join mzb mzf))))
end ProximityPrize.SubmissionBinaryLower.uje
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uje
open ubl
open ubi uke
open ukM (A mult azh)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 1024
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open lK unw Sf uck ucK
open ukq (akE)
open up4 (Model)
open ukM (A mult azh)
open ubx (ufs)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
def djs:Do:=⟨(8388598/1048575),(2165307119/268435200),2,10,6,6,7,8,0,106247207,8458231,970866925,10000000000,34392857146368,(8768051010683/1172767975774617600),⟨2374751984,425347222,673363095,0,0,4280396469,0,31001984⟩⟩
private lemma njf:Valid djs/\EI djs:=
 ET djs (by decide+kernel) (EY djs ⟨0,0,248015872,0,0⟩ ⟨673363094,0,0,0,0⟩ (by decide+kernel))
lemma mrp:sV 6 6 7 8 0 (8388598/1048575) (2165307119/268435200):=
 ER djs njf.1 njf.2
def djt:Do:=⟨(2165307119/268435200),(1041/128),2,10,6,6,7,8,0,106107941,8527864,970866925,10000000000,34392857146944,(2190544627907/293191993943654400),⟨248015873,0,248015873,0,0,248015873,0,31001984⟩⟩
private lemma njg:Valid djt/\EI djt:=
 ET djt (by decide+kernel) (EY djt ⟨0,0,248015872,0,0⟩ ⟨248015872,0,0,0,0⟩ (by decide+kernel))
lemma mrq:sV 6 6 7 8 0 (2165307119/268435200) (1041/128):=
 ER djt njg.1 njg.2
lemma mro:sV 6 6 7 8 0 (8388598/1048575) (1041/128):=(join mrp mrq)
def djZ:Do:=⟨(1041/128),(4199/512),2,10,6,6,7,8,0,105964581,8599544,970866925,10000000000,34392857146944,(729677781569/97730664647884800),⟨248015873,0,248015873,0,0,248015873,0,31001984⟩⟩
private lemma njh:Valid djZ/\EI djZ:=
 ET djZ (by decide+kernel) (EY djZ ⟨0,0,248015872,0,0⟩ ⟨248015872,0,0,0,0⟩ (by decide+kernel))
lemma mrs:sV 6 6 7 8 0 (1041/128) (4199/512):=
 ER djZ njh.1 njh.2
def uAIB:Do:=⟨(4199/512),(2117/256),2,10,6,6,7,8,0,105821221,8671224,970866925,10000000000,34392857146944,(68194124567/9162249810739200),⟨248015873,0,248015873,0,0,248015873,0,31001984⟩⟩
private lemma nji:Valid uAIB/\EI uAIB:=
 ET uAIB (by decide+kernel) (EY uAIB ⟨0,0,248015872,0,0⟩ ⟨248015872,0,0,0,0⟩ (by decide+kernel))
lemma mrt:sV 6 6 7 8 0 (4199/512) (2117/256):=
 ER uAIB nji.1 nji.2
lemma mrr:sV 6 6 7 8 0 (1041/128) (2117/256):=(join mrs mrt)
def uAIC:Do:=⟨(2117/256),(4271/512),2,10,6,6,7,8,0,105669669,8747000,967006616,10000000000,34392857146944,(22715055389/3041939788136448),⟨248015873,0,248015873,0,0,248015873,0,31001984⟩⟩
private lemma njj:Valid uAIC/\EI uAIC:=
 ET uAIC (by decide+kernel) (EY uAIC ⟨0,0,248015872,0,0⟩ ⟨248015872,0,0,0,0⟩ (by decide+kernel))
lemma mrv:sV 6 6 7 8 0 (2117/256) (4271/512):=
 ER uAIC njj.1 njj.2
def dj3:Do:=⟨(4271/512),(1077/128),2,10,6,6,7,8,0,105518117,8822776,967006616,10000000000,34392857146944,(68096207767/9125819364409344),⟨248015873,0,248015873,0,0,248015873,0,31001984⟩⟩
private lemma njk:Valid dj3/\EI dj3:=
 ET dj3 (by decide+kernel) (EY dj3 ⟨0,0,248015872,0,0⟩ ⟨248015872,0,0,0,0⟩ (by decide+kernel))
lemma mrw:sV 6 6 7 8 0 (4271/512) (1077/128):=
 ER dj3 njk.1 njk.2
lemma mru:sV 6 6 7 8 0 (2117/256) (1077/128):=(join mrv mrw)
def dj4:Do:=⟨(1077/128),(8693/1024),2,10,6,6,7,8,0,105360421,8901624,967006616,10000000000,34392857146368,(68045264567/9125819364409344),⟨0,0,0,0,0,248015873,0,31001984⟩⟩
private lemma njl:Valid dj4/\EI dj4:=
 ET dj4 (by decide+kernel) (EY dj4 ⟨0,0,248015872,0,0⟩ ⟨0,0,248015872,0,0⟩ (by decide+kernel))
lemma mry:sV 6 6 7 8 0 (1077/128) (8693/1024):=
 ER dj4 njl.1 njl.2
def dj5:Do:=⟨(8693/1024),(4385/512),2,10,6,6,7,8,0,105202725,8980472,963176884,10000000000,34392857146368,(22664773789/3029892492951552),⟨0,0,0,0,0,248015873,0,31001984⟩⟩
private lemma njm:Valid dj5/\EI dj5:=
 ET dj5 (by decide+kernel) (EY dj5 ⟨0,0,248015872,0,0⟩ ⟨0,0,248015872,0,0⟩ (by decide+kernel))
lemma mrz:sV 6 6 7 8 0 (8693/1024) (4385/512):=
 ER dj5 njm.1 njm.2
lemma mrx:sV 6 6 7 8 0 (1077/128) (4385/512):=(join mry mrz)
def dj6:Do:=⟨(4385/512),(4427/512),2,10,6,6,7,8,0,105030693,9066488,963176884,10000000000,34392857146368,(7548749663/1009964164317184),⟨0,0,0,0,0,248015873,0,31001984⟩⟩
private lemma njn:Valid dj6/\EI dj6:=
 ET dj6 (by decide+kernel) (EY dj6 ⟨0,0,248015872,0,0⟩ ⟨0,0,248015872,0,0⟩ (by decide+kernel))
lemma mrB:sV 6 6 7 8 0 (4385/512) (4427/512):=
 ER dj6 njn.1 njn.2
def dj7:Do:=⟨(4427/512),(4383/500),2,10,6,6,7,8,0,104780051,9191809,963176884,10000000000,34392857146368,(8664986009527/1163478717293395968),⟨0,0,0,0,0,248015873,0,31001984⟩⟩
private lemma njo:Valid dj7/\EI dj7:=
 ET dj7 (by decide+kernel) (EY dj7 ⟨0,0,248015872,0,0⟩ ⟨0,0,248015872,0,0⟩ (by decide+kernel))
lemma mrC:sV 6 6 7 8 0 (4427/512) (4383/500):=
 ER dj7 njo.1 njo.2
lemma mrA:sV 6 6 7 8 0 (4385/512) (4383/500):=(join mrB mrC)
def dj8:Do:=⟨(4383/500),(89/10),2,9,6,6,7,8,0,98593349,9332318,1002895551,10000000000,31144285722624,(952236786899/151432157561094144),⟨0,0,0,0,0,198412698,0,24801587⟩⟩
private lemma njp:Valid dj8/\EI dj8:=
 ET dj8 (by decide+kernel) (EY dj8 ⟨0,0,198412696,0,0⟩ ⟨0,0,198412696,0,0⟩ (by decide+kernel))
lemma mrD:sV 6 6 7 8 0 (4383/500) (89/10):=
 ER dj8 njp.1 njp.2
lemma i5Y:sV 6 6 7 8 0 (8388598/1048575) (89/10):=(join (join mro (join mrr mru)) (join mrx (join mrA mrD)))
def dlf:Do:=⟨(11534323/1048575),(5956954063/536870400),2,10,8,4,10,11,0,99894317,11634676,926484401,10000000000,35250333330624,(1049438162197/139894460245868544),⟨38194444,0,6365741,0,26304714,4619145821,0,578704⟩⟩
private lemma nku:Valid dlf/\EI dlf:=
 ET dlf (by decide+kernel) (EY dlf ⟨0,0,32670458,0,26304714⟩ ⟨6365741,0,26304717,0,26304714⟩ (by decide+kernel))
lemma msc:sV 8 4 10 11 0 (11534323/1048575) (5956954063/536870400):=
 ER dlf nku.1 nku.2
def dlg:Do:=⟨(5956954063/536870400),(2865/256),2,10,8,4,10,11,0,99693611,11735029,926484401,10000000000,35250333330624,(1048503875767/139894460245868544),⟨38194444,0,6365741,0,26304714,32670455,0,578704⟩⟩
private lemma nkv:Valid dlg/\EI dlg:=
 ET dlg (by decide+kernel) (EY dlg ⟨0,0,32670455,0,26304711⟩ ⟨6365741,0,26304717,0,26304714⟩ (by decide+kernel))
lemma msd:sV 8 4 10 11 0 (5956954063/536870400) (2865/256):=
 ER dlg nkv.1 nkv.2
lemma msa:sV 8 4 10 11 0 (11534323/1048575) (2865/256):=(join msc msd)
def dlh:Do:=⟨(2865/256),(2891/256),2,10,8,4,10,11,0,99480619,11841525,922968328,10000000000,35250333330624,(1045178289101/139363551000133632),⟨38194444,0,6365741,0,26304714,32670455,0,578704⟩⟩
private lemma nkw:Valid dlh/\EI dlh:=
 ET dlh (by decide+kernel) (EY dlh ⟨0,0,32670455,0,26304711⟩ ⟨6365741,0,26304717,0,26304714⟩ (by decide+kernel))
lemma msf:sV 8 4 10 11 0 (2865/256) (2891/256):=
 ER dlh nkw.1 nkw.2
def dli:Do:=⟨(2891/256),(2917/256),2,10,8,4,10,11,0,99267627,11948021,922968328,10000000000,35250333330624,(348069086191/46454517000044544),⟨38194444,0,6365741,0,26304714,32670455,0,578704⟩⟩
private lemma nkx:Valid dli/\EI dli:=
 ET dli (by decide+kernel) (EY dli ⟨0,0,32670455,0,26304711⟩ ⟨6365741,0,26304717,0,26304714⟩ (by decide+kernel))
lemma msh:sV 8 4 10 11 0 (2891/256) (2917/256):=
 ER dli nkx.1 nkx.2
lemma mse:sV 8 4 10 11 0 (2865/256) (2917/256):=(join msf msh)
def dlj:Do:=⟨(2917/256),(2877/250),2,10,8,4,10,11,0,99029665,12067002,922968328,10000000000,35250333330624,(1043122389815/139363551000133632),⟨38194444,0,6365741,0,26304714,32670455,0,578704⟩⟩
private lemma nky:Valid dlj/\EI dlj:=
 ET dlj (by decide+kernel) (EY dlj ⟨0,0,32670455,0,26304711⟩ ⟨6365741,0,26304717,0,26304714⟩ (by decide+kernel))
lemma mtk:sV 8 4 10 11 0 (2917/256) (2877/250):=
 ER dlj nky.1 nky.2
lemma i5Z:sV 8 4 10 11 0 (11534323/1048575) (2877/250):=(join msa (join mse mtk))
def dly:Do:=⟨(10485748/1048575),(2723149019/268435200),1,10,8,8,9,10,1,86378637,10637301,1064342153,10000000000,25313333333056,(819389041421/214280378385432576),⟨5358796296,570023148,1938657407,0,1102430556,1484166613,0,66550926⟩⟩
private lemma nkN:Valid dly/\EI dly:=
 ET dly (by decide+kernel) (EY dly ⟨0,0,1484166613,0,818657353⟩ ⟨1938657407,0,399305557,0,1102430556⟩ (by decide+kernel))
lemma mtD:sV 8 8 9 10 1 (10485748/1048575) (2723149019/268435200):=
 ER dly nkN.1 nkN.2
def dlz:Do:=⟨(2723149019/268435200),(1317/128),2,8,8,8,9,10,1,89774593,10788854,1028339010,10000000000,28570000000000,(651355017541/124219192982372352),⟨2083333333,260416667,520833333,0,441984954,441984954,0,0⟩⟩
private lemma njO:Valid dlz/\EI dlz:=
 ET dlz (by decide+kernel) (EY dlz ⟨0,0,441984954,0,441984954⟩ ⟨520833333,0,181568288,0,441984954⟩ (by decide+kernel))
lemma mtE:sV 8 8 9 10 1 (2723149019/268435200) (1317/128):=
 ER dlz njO.1 njO.2
lemma mtC:sV 8 8 9 10 1 (10485748/1048575) (1317/128):=(join mtD mtE)
def dlL:Do:=⟨(1317/128),(10623/1024),2,8,8,8,9,10,1,89596417,10877942,1028339010,10000000000,28098571505664,(650825701189/124219192982372352),⟨223214286,0,223214286,0,148809524,265273644,0,18601190⟩⟩
private lemma nk0:Valid dlL/\EI dlL:=
 ET dlL (by decide+kernel) (EY dlL ⟨0,0,265273644,0,79261744⟩ ⟨223214286,0,111607138,0,148809524⟩ (by decide+kernel))
lemma mtW:sV 8 8 9 10 1 (1317/128) (10623/1024):=
 ER dlL nk0.1 nk0.2
def dlM:Do:=⟨(10623/1024),(5355/512),2,8,8,8,9,10,1,89418241,10967030,1024009158,10000000000,28098571505664,(3251481924185/618480821870788608),⟨223214286,0,223214286,0,148809524,265273644,0,18601190⟩⟩
private lemma nk1:Valid dlM/\EI dlM:=
 ET dlM (by decide+kernel) (EY dlM ⟨0,0,265273644,0,79261744⟩ ⟨223214286,0,111607138,0,148809524⟩ (by decide+kernel))
lemma mtX:sV 8 8 9 10 1 (10623/1024) (5355/512):=
 ER dlM nk1.1 nk1.2
lemma mtV:sV 8 8 9 10 1 (1317/128) (5355/512):=(join mtW mtX)
def dlN:Do:=⟨(5355/512),(10791/1024),2,8,8,8,9,10,1,89252353,11049974,1024009158,10000000000,28098571574784,(3249017865305/618480821870788608),⟨0,0,0,0,79261739,265273644,0,18601190⟩⟩
private lemma nk2:Valid dlN/\EI dlN:=
 ET dlN (by decide+kernel) (EY dlN ⟨0,0,265273639,0,79261739⟩ ⟨0,0,265273639,0,79261739⟩ (by decide+kernel))
lemma mtZ:sV 8 8 9 10 1 (5355/512) (10791/1024):=
 ER dlN nk2.1 nk2.2
def dlO:Do:=⟨(10791/1024),(1359/128),2,8,8,8,9,10,1,89086465,11132918,1024009158,10000000000,28098571574784,(809778439723/154620205467697152),⟨0,0,0,0,79261739,265273644,0,18601190⟩⟩
private lemma nk3:Valid dlO/\EI dlO:=
 ET dlO (by decide+kernel) (EY dlO ⟨0,0,265273639,0,79261739⟩ ⟨0,0,265273639,0,79261739⟩ (by decide+kernel))
lemma mt0:sV 8 8 9 10 1 (10791/1024) (1359/128):=
 ER dlO nk3.1 nk3.2
lemma mtY:sV 8 8 9 10 1 (5355/512) (1359/128):=(join mtZ mt0)
def dlP:Do:=⟨(1359/128),(10955/1024),2,10,8,8,9,10,1,100727849,11217910,933597531,10000000000,35203827160320,(263930816555/35242126727970816),⟨2859653635,408521948,408521948,0,0,18218450,0,1821845⟩⟩
private lemma nk4:Valid dlP/\EI dlP:=
 ET dlP (by decide+kernel) (EY dlP ⟨0,0,18218450,0,0⟩ ⟨408521948,0,18218450,0,0⟩ (by decide+kernel))
lemma mt2:sV 8 8 9 10 1 (1359/128) (10955/1024):=
 ER dlP nk4.1 nk4.2
def dlQ:Do:=⟨(10955/1024),(5519/512),2,10,8,8,9,10,1,100557865,11302902,930027366,10000000000,35203827160320,(1052526978137/140429430047637504),⟨2859653635,408521948,408521948,0,0,18218450,0,1821845⟩⟩
private lemma nk5:Valid dlQ/\EI dlQ:=
 ET dlQ (by decide+kernel) (EY dlQ ⟨0,0,18218450,0,0⟩ ⟨408521948,0,18218450,0,0⟩ (by decide+kernel))
lemma mt4:sV 8 8 9 10 1 (10955/1024) (5519/512):=
 ER dlQ nk5.1 nk5.2
lemma mt1:sV 8 8 9 10 1 (1359/128) (5519/512):=(join mt2 mt4)
def dlR:Do:=⟨(5519/512),(1391/128),2,10,8,8,9,10,1,100373545,11395062,930027366,10000000000,35203827160320,(1051668968537/140429430047637504),⟨2859653635,408521948,408521948,0,0,18218450,0,1821845⟩⟩
private lemma nk6:Valid dlR/\EI dlR:=
 ET dlR (by decide+kernel) (EY dlR ⟨0,0,18218450,0,0⟩ ⟨408521948,0,18218450,0,0⟩ (by decide+kernel))
lemma mt6:sV 8 8 9 10 1 (5519/512) (1391/128):=
 ER dlR nk6.1 nk6.2
def dkQ:Do:=⟨(1391/128),(5609/512),2,10,8,8,9,10,1,100189225,11487222,930027366,10000000000,35203827160320,(1050810958937/140429430047637504),⟨0,0,0,0,0,18218450,0,1821845⟩⟩
private lemma nk7:Valid dkQ/\EI dkQ:=
 ET dkQ (by decide+kernel) (EY dkQ ⟨0,0,18218450,0,0⟩ ⟨0,0,18218450,0,0⟩ (by decide+kernel))
lemma mt7:sV 8 8 9 10 1 (1391/128) (5609/512):=
 ER dkQ nk7.1 nk7.2
lemma mt5:sV 8 8 9 10 1 (5519/512) (5609/512):=(join mt6 mt7)
def dkR:Do:=⟨(5609/512),(5657/512),2,10,8,8,9,10,1,99992619,11585525,926484401,10000000000,35203827160320,(116655084223/15543828916207616),⟨0,0,0,0,0,18218450,0,1821845⟩⟩
private lemma nk8:Valid dkR/\EI dkR:=
 ET dkR (by decide+kernel) (EY dkR ⟨0,0,18218450,0,0⟩ ⟨0,0,18218450,0,0⟩ (by decide+kernel))
lemma mt9:sV 8 8 9 10 1 (5609/512) (5657/512):=
 ER dkR nk8.1 nk8.2
def dkS:Do:=⟨(5657/512),(5705/512),2,10,8,8,9,10,1,99796011,11683829,926484401,10000000000,35203827160320,(349660182589/46631486748622848),⟨0,0,0,0,0,18218450,0,1821845⟩⟩
private lemma nk9:Valid dkS/\EI dkS:=
 ET dkS (by decide+kernel) (EY dkS ⟨0,0,18218450,0,0⟩ ⟨0,0,18218450,0,0⟩ (by decide+kernel))
lemma mua:sV 8 8 9 10 1 (5657/512) (5705/512):=
 ER dkS nk9.1 nk9.2
lemma mt8:sV 8 8 9 10 1 (5609/512) (5705/512):=(join mt9 mua)
def dkT:Do:=⟨(5705/512),(11525/1024),1,8,8,8,9,10,1,79308665,11801589,1083305948,10000000000,22513333350400,(1380835302821/436196589208338432),⟨0,0,0,0,0,578703704,0,57870370⟩⟩
private lemma nla:Valid dkT/\EI dkT:=
 ET dkT (by decide+kernel) (EY dkT ⟨0,0,578703700,0,0⟩ ⟨0,0,578703700,0,0⟩ (by decide+kernel))
lemma ms9:sV 8 8 9 10 1 (5705/512) (11525/1024):=
 ER dkT nla.1 nla.2
def dkU:Do:=⟨(11525/1024),(1455/128),1,8,8,8,9,10,1,79190905,11919349,1083305948,10000000000,22513333350400,(1379931494821/436196589208338432),⟨0,0,0,0,0,578703704,0,57870370⟩⟩
private lemma nlb:Valid dkU/\EI dkU:=
 ET dkU (by decide+kernel) (EY dkU ⟨0,0,578703700,0,0⟩ ⟨0,0,578703700,0,0⟩ (by decide+kernel))
lemma mta:sV 8 8 9 10 1 (11525/1024) (1455/128):=
 ER dkU nlb.1 nlb.2
lemma mub:sV 8 8 9 10 1 (5705/512) (1455/128):=(join ms9 mta)
def dkV:Do:=⟨(1455/128),(11793/1024),1,8,8,8,9,10,1,79034233,12076021,1078501927,10000000000,22513333350400,(1378729037221/434262234856685568),⟨0,0,0,0,0,578703704,0,57870370⟩⟩
private lemma nlc:Valid dkV/\EI dkV:=
 ET dkV (by decide+kernel) (EY dkV ⟨0,0,578703700,0,0⟩ ⟨0,0,578703700,0,0⟩ (by decide+kernel))
lemma mtc:sV 8 8 9 10 1 (1455/128) (11793/1024):=
 ER dkV nlc.1 nlc.2
def dkW:Do:=⟨(11793/1024),(5973/512),1,8,8,8,9,10,1,78877561,12232693,1073740325,10000000000,22513333350400,(1377526579621/432344960650444800),⟨0,0,0,0,0,578703704,0,57870370⟩⟩
private lemma nld:Valid dkW/\EI dkW:=
 ET dkW (by decide+kernel) (EY dkW ⟨0,0,578703700,0,0⟩ ⟨0,0,578703700,0,0⟩ (by decide+kernel))
lemma mtd:sV 8 8 9 10 1 (11793/1024) (5973/512):=
 ER dkW nld.1 nld.2
lemma mtb:sV 8 8 9 10 1 (1455/128) (5973/512):=(join mtc mtd)
def dkX:Do:=⟨(5973/512),(12147/1024),1,8,8,8,9,10,1,78671737,12438517,1069020584,10000000000,22513333350400,(1375946880421/430444541909139456),⟨0,0,0,0,0,578703704,0,57870370⟩⟩
private lemma nlf:Valid dkX/\EI dkX:=
 ET dkX (by decide+kernel) (EY dkX ⟨0,0,578703700,0,0⟩ ⟨0,0,578703700,0,0⟩ (by decide+kernel))
lemma mtf:sV 8 8 9 10 1 (5973/512) (12147/1024):=
 ER dkX nlf.1 nlf.2
def dkY:Do:=⟨(12147/1024),(3087/256),1,8,8,8,9,10,1,78465914,12644340,1059704494,10000000000,22513333350400,(2055860117783/640040082912313344),⟨0,0,0,0,0,578703704,0,57870370⟩⟩
private lemma nlg:Valid dkY/\EI dkY:=
 ET dkY (by decide+kernel) (EY dkY ⟨0,0,578703700,0,0⟩ ⟨0,0,578703700,0,0⟩ (by decide+kernel))
lemma mtg:sV 8 8 9 10 1 (12147/1024) (3087/256):=
 ER dkY nlg.1 nlg.2
lemma mte:sV 8 8 9 10 1 (5973/512) (3087/256):=(join mtf mtg)
def dkZ:Do:=⟨(3087/256),(12609/1024),1,14,8,8,9,10,1,95915702,12911604,919478842,10000000000,31393333335040,(6493019952961/1110693250055798784),⟨0,0,0,0,0,839120370,0,83912037⟩⟩
private lemma nlh:Valid dkZ/\EI dkZ:=
 ET dkZ (by decide+kernel) (EY dkZ ⟨0,0,839120370,0,0⟩ ⟨0,0,839120370,0,0⟩ (by decide+kernel))
lemma mtj:sV 8 8 9 10 1 (3087/256) (12609/1024):=
 ER dkZ nlh.1 nlh.2
def dl3:Do:=⟨(12609/1024),(6435/512),1,14,8,8,9,10,1,95648438,13178868,916015642,10000000000,31393333335040,(6483899568961/1106509844535312384),⟨0,0,0,0,0,839120370,0,83912037⟩⟩
private lemma nli:Valid dl3/\EI dl3:=
 ET dl3 (by decide+kernel) (EY dl3 ⟨0,0,839120370,0,0⟩ ⟨0,0,839120370,0,0⟩ (by decide+kernel))
lemma mun:sV 8 8 9 10 1 (12609/1024) (6435/512):=
 ER dl3 nli.1 nli.2
lemma mti:sV 8 8 9 10 1 (3087/256) (6435/512):=(join mtj mun)
def dlA:Do:=⟨(6435/512),(13209/1024),1,14,8,8,9,10,1,95301302,13526004,909166921,10000000000,31393333335040,(358609187367/61013159254687744),⟨0,0,0,0,0,839120370,0,83912037⟩⟩
private lemma njP:Valid dlA/\EI dlA:=
 ET dlA (by decide+kernel) (EY dlA ⟨0,0,839120370,0,0⟩ ⟨0,0,839120370,0,0⟩ (by decide+kernel))
lemma mtG:sV 8 8 9 10 1 (6435/512) (13209/1024):=
 ER dlA njP.1 njP.2
def dlB:Do:=⟨(13209/1024),(3387/256),1,14,8,8,9,10,1,94954167,13873139,902419851,10000000000,31393333335040,(119321750609/20186790350553088),⟨0,0,0,0,0,839120370,0,83912037⟩⟩
private lemma njQ:Valid dlB/\EI dlB:=
 ET dlB (by decide+kernel) (EY dlB ⟨0,0,839120370,0,0⟩ ⟨0,0,839120370,0,0⟩ (by decide+kernel))
lemma mtH:sV 8 8 9 10 1 (13209/1024) (3387/256):=
 ER dlB njQ.1 njQ.2
lemma mtF:sV 8 8 9 10 1 (6435/512) (3387/256):=(join mtG mtH)
def dlC:Do:=⟨(3387/256),(13971/1024),1,14,8,8,9,10,1,94521015,14306291,892484945,10000000000,31393333335040,(357161754867/59893650796052480),⟨0,0,0,0,0,839120370,0,83912037⟩⟩
private lemma njR:Valid dlC/\EI dlC:=
 ET dlC (by decide+kernel) (EY dlC ⟨0,0,839120370,0,0⟩ ⟨0,0,839120370,0,0⟩ (by decide+kernel))
lemma mtJ:sV 8 8 9 10 1 (3387/256) (13971/1024):=
 ER dlC njR.1 njR.2
def dlD:Do:=⟨(13971/1024),(7197/512),1,14,8,8,9,10,1,94087864,14739442,885982316,10000000000,31393333335040,(2132627018165/356743600505094144),⟨0,0,0,0,0,839120370,0,83912037⟩⟩
private lemma njS:Valid dlD/\EI dlD:=
 ET dlD (by decide+kernel) (EY dlD ⟨0,0,839120370,0,0⟩ ⟨0,0,839120370,0,0⟩ (by decide+kernel))
lemma mtK:sV 8 8 9 10 1 (13971/1024) (7197/512):=
 ER dlD njS.1 njS.2
lemma mtI:sV 8 8 9 10 1 (3387/256) (7197/512):=(join mtJ mtK)
def dlE:Do:=⟨(7197/512),(7449/512),1,14,8,8,9,10,1,93571768,15255538,876404121,10000000000,31393333335040,(2127015592373/352886909791371264),⟨0,0,0,0,0,839120370,0,83912037⟩⟩
private lemma njT:Valid dlE/\EI dlE:=
 ET dlE (by decide+kernel) (EY dlE ⟨0,0,839120370,0,0⟩ ⟨0,0,839120370,0,0⟩ (by decide+kernel))
lemma mtM:sV 8 8 9 10 1 (7197/512) (7449/512):=
 ER dlE njT.1 njT.2
def dlF:Do:=⟨(7449/512),(7701/512),1,14,8,8,9,10,1,93055673,15771633,867030806,10000000000,32171111111936,(793500299057/130917267998244864),⟨0,0,0,0,0,670331790,0,67033179⟩⟩
private lemma njU:Valid dlF/\EI dlF:=
 ET dlF (by decide+kernel) (EY dlF ⟨0,0,670331790,0,0⟩ ⟨0,0,670331790,0,0⟩ (by decide+kernel))
lemma mtN:sV 8 8 9 10 1 (7449/512) (7701/512):=
 ER dlF njU.1 njU.2
lemma mtL:sV 8 8 9 10 1 (7197/512) (7701/512):=(join mtM mtN)
def dlG:Do:=⟨(7701/512),(7985/512),1,14,8,8,9,10,1,92474041,16353265,854840555,10000000000,32171111111936,(263727013819/43025533910384640),⟨0,0,0,0,0,670331790,0,67033179⟩⟩
private lemma njV:Valid dlG/\EI dlG:=
 ET dlG (by decide+kernel) (EY dlG ⟨0,0,670331790,0,0⟩ ⟨0,0,670331790,0,0⟩ (by decide+kernel))
lemma mtP:sV 8 8 9 10 1 (7701/512) (7985/512):=
 ER dlG njV.1 njV.2
def dlH:Do:=⟨(7985/512),(8269/512),1,14,8,8,9,10,1,91892410,16934896,845920472,10000000000,32171111111936,(1049193374321/170306285730791424),⟨0,0,0,0,0,670331790,0,67033179⟩⟩
private lemma njW:Valid dlH/\EI dlH:=
 ET dlH (by decide+kernel) (EY dlH ⟨0,0,670331790,0,0⟩ ⟨0,0,670331790,0,0⟩ (by decide+kernel))
lemma mtQ:sV 8 8 9 10 1 (7985/512) (8269/512):=
 ER dlH njW.1 njW.2
lemma mtO:sV 8 8 9 10 1 (7701/512) (8269/512):=(join mtP mtQ)
def dlI:Do:=⟨(8269/512),(4291/256),1,10,8,8,9,10,1,79440018,17575920,905780821,10000000000,26091111111168,(4650820212745/1094146594745352192),⟨0,0,0,0,0,496720679,0,49672068⟩⟩
private lemma njX:Valid dlI/\EI dlI:=
 ET dlI (by decide+kernel) (EY dlI ⟨0,0,496720679,0,0⟩ ⟨0,0,496720679,0,0⟩ (by decide+kernel))
lemma mtS:sV 8 8 9 10 1 (8269/512) (4291/256):=
 ER dlI njX.1 njX.2
def dlJ:Do:=⟨(4291/256),(8895/512),1,10,8,8,9,10,1,78798995,18216943,892484945,10000000000,26091111111168,(927212131349/215617142865788928),⟨0,0,0,0,0,496720679,0,49672068⟩⟩
private lemma nkY:Valid dlJ/\EI dlJ:=
 ET dlJ (by decide+kernel) (EY dlJ ⟨0,0,496720679,0,0⟩ ⟨0,0,496720679,0,0⟩ (by decide+kernel))
lemma mtT:sV 8 8 9 10 1 (4291/256) (8895/512):=
 ER dlJ nkY.1 nkY.2
lemma mtR:sV 8 8 9 10 1 (8269/512) (8895/512):=(join mtS mtT)
def dlK:Do:=⟨(8895/512),(74448821/4194300),1,8,8,8,9,10,1,72498048,18612206,922968328,10000000000,22707777776128,(655704520021/185818068000178176),⟨0,0,0,0,0,536506559,0,53650656⟩⟩
private lemma nkZ:Valid dlK/\EI dlK:=
 ET dlK (by decide+kernel) (EY dlK ⟨0,0,536506559,0,0⟩ ⟨0,0,536506559,0,0⟩ (by decide+kernel))
lemma mtU:sV 8 8 9 10 1 (8895/512) (74448821/4194300):=
 ER dlK nkZ.1 nkZ.2
lemma i50:sV 8 8 9 10 1 (10485748/1048575) (74448821/4194300):=(join (join (join (join mtC mtV) (join mtY mt1)) (join (join mt5 mt8) (join mub mtb))) (join (join (join mte mti) (join mtF mtI)) (join (join mtL mtO) (join mtR mtU))))
def dnO:Do:=⟨(9437173/1048575),(4879018963/536870400),2,10,6,6,8,9,0,104105001,9529334,955607708,10000000000,34450000005120,(8637652559977/1154335458843426816),⟨0,0,0,0,0,4533442290,260416667,28935185⟩⟩
private lemma nm5:Valid dnO/\EI dnO:=
 ET dnO (by decide+kernel) (EY dnO ⟨0,0,0,260416665,0⟩ ⟨0,0,0,260416665,0⟩ (by decide+kernel))
lemma mwZ:sV 6 6 8 9 0 (9437173/1048575) (4879018963/536870400):=
 ER dnO nm5.1 nm5.2
def dnP:Do:=⟨(4879018963/536870400),(2349/256),2,10,6,6,8,9,0,103920679,9621495,955607708,10000000000,34450000005120,(8630189177875/1154335458843426816),⟨0,0,0,0,0,0,260416667,28935185⟩⟩
private lemma nm6:Valid dnP/\EI dnP:=
 ET dnP (by decide+kernel) (EY dnP ⟨0,0,0,260416665,0⟩ ⟨0,0,0,260416665,0⟩ (by decide+kernel))
lemma mw0:sV 6 6 8 9 0 (4879018963/536870400) (2349/256):=
 ER dnP nm6.1 nm6.2
lemma mwY:sV 6 6 8 9 0 (9437173/1048575) (2349/256):=(join mwZ mw0)
def dnR:Do:=⟨(2349/256),(2373/256),2,10,6,6,8,9,0,103724071,9719799,955607708,10000000000,34450000005120,(477880504157/64129747713523712),⟨0,0,0,0,0,0,260416667,28935185⟩⟩
private lemma nm7:Valid dnR/\EI dnR:=
 ET dnR (by decide+kernel) (EY dnR ⟨0,0,0,260416665,0⟩ ⟨0,0,0,260416665,0⟩ (by decide+kernel))
lemma mw2:sV 6 6 8 9 0 (2349/256) (2373/256):=
 ER dnR nm7.1 nm7.2
def dnS:Do:=⟨(2373/256),(2397/256),2,10,6,6,8,9,0,103527463,9818103,951867557,10000000000,34450000005120,(477446983517/63878750428725248),⟨0,0,0,0,0,0,260416667,28935185⟩⟩
private lemma nm8:Valid dnS/\EI dnS:=
 ET dnS (by decide+kernel) (EY dnS ⟨0,0,0,260416665,0⟩ ⟨0,0,0,260416665,0⟩ (by decide+kernel))
lemma mw3:sV 6 6 8 9 0 (2373/256) (2397/256):=
 ER dnS nm8.1 nm8.2
lemma mw1:sV 6 6 8 9 0 (2349/256) (2397/256):=(join mw2 mw3)
def dnT:Do:=⟨(2397/256),(19/2),2,10,6,6,8,9,0,103240743,9961463,951867557,10000000000,34450000005120,(476814765917/63878750428725248),⟨0,0,0,0,0,0,260416667,28935185⟩⟩
private lemma nm9:Valid dnT/\EI dnT:=
 ET dnT (by decide+kernel) (EY dnT ⟨0,0,0,260416665,0⟩ ⟨0,0,0,260416665,0⟩ (by decide+kernel))
lemma mw4:sV 6 6 8 9 0 (2397/256) (19/2):=
 ER dnT nm9.1 nm9.2
lemma i51:sV 6 6 8 9 0 (9437173/1048575) (19/2):=(join mwY (join mw1 mw4))
def dqy:Do:=⟨(10485748/1048575),(10837021601/1073740800),2,10,8,4,8,10,0,101997611,10583029,940820729,10000000000,35245714285504,(1418990863033/189412231052525568),⟨3008432540,425347222,431547619,0,25531046,0,31731443,620040⟩⟩
private lemma no1:Valid dqy/\EI dqy:=
 ET dqy (by decide+kernel) (EY dqy ⟨0,0,0,31731443,25531043⟩ ⟨431547619,0,0,25531049,25531046⟩ (by decide+kernel))
lemma mEK:sV 8 4 8 10 0 (10485748/1048575) (10837021601/1073740800):=
 ER dqy no1.1 no1.2
def dqz:Do:=⟨(10837021601/1073740800),(5215/512),2,10,8,4,8,10,0,101803049,10680310,940820729,10000000000,35245714285504,(2835462245447/378824462105051136),⟨3008432540,425347222,431547619,0,25531046,0,31731443,620040⟩⟩
private lemma uBM4:Valid dqz/\EI dqz:=
 ET dqz (by decide+kernel) (EY dqz ⟨0,0,0,31731443,25531043⟩ ⟨431547619,0,0,25531049,25531046⟩ (by decide+kernel))
lemma mEL:sV 8 4 8 10 0 (10837021601/1073740800) (5215/512):=
 ER dqz uBM4.1 uBM4.2
lemma mEJ:sV 8 4 8 10 0 (10485748/1048575) (5215/512):=(join mEK mEL)
def dqA:Do:=⟨(5215/512),(5263/512),2,10,8,4,8,10,0,101606441,10778614,937195213,10000000000,35245714285504,(264975901739/35377934676000768),⟨3008432540,425347222,431547619,0,25531046,0,31731443,620040⟩⟩
private lemma no3:Valid dqA/\EI dqA:=
 ET dqA (by decide+kernel) (EY dqA ⟨0,0,0,31731443,25531043⟩ ⟨431547619,0,0,25531049,25531046⟩ (by decide+kernel))
lemma mEN:sV 8 4 8 10 0 (5215/512) (5263/512):=
 ER dqA no3.1 no3.2
def dqB:Do:=⟨(5263/512),(5311/512),2,10,8,4,8,10,0,101409833,10876918,937195213,10000000000,35245714285504,(264742036523/35377934676000768),⟨3008432540,425347222,431547619,0,25531046,0,31731443,620040⟩⟩
private lemma no6:Valid dqB/\EI dqB:=
 ET dqB (by decide+kernel) (EY dqB ⟨0,0,0,31731443,25531043⟩ ⟨431547619,0,0,25531049,25531046⟩ (by decide+kernel))
lemma mEO:sV 8 4 8 10 0 (5263/512) (5311/512):=
 ER dqB no6.1 no6.2
lemma mEM:sV 8 4 8 10 0 (5215/512) (5311/512):=(join mEN mEO)
def dqC:Do:=⟨(5311/512),(21/2),2,10,8,4,8,10,0,101143593,11010038,937195213,10000000000,35245714285504,(264425344043/35377934676000768),⟨3008432540,425347222,431547619,0,25531046,0,31731443,620040⟩⟩
private lemma no7:Valid dqC/\EI dqC:=
 ET dqC (by decide+kernel) (EY dqC ⟨0,0,0,31731443,25531043⟩ ⟨431547619,0,0,25531049,25531046⟩ (by decide+kernel))
lemma mEP:sV 8 4 8 10 0 (5311/512) (21/2):=
 ER dqC no7.1 no7.2
lemma i52:sV 8 4 8 10 0 (10485748/1048575) (21/2):=(join mEJ (join mEM mEP))
end ProximityPrize.SubmissionBinaryLower.uje
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uje
open ubl
open ubi uke
open ukM (A mult azh)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 1024
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open lK unw Sf uck ucK
open ukq (akE)
open up4 (Model)
open ukM (A mult azh)
open ubx (ufs)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
def dna:Do:=⟨(10485748/1048575),(5426375113/536870400),2,6,8,4,7,10,0,78344155,10598389,1139120346,10000000000,22530000000512,(2441570615875/688005651414122496),⟨607638889,86805556,86805556,0,992063492,0,992063492,0⟩⟩
private lemma nmr:Valid dna/\EI dna:=
 ET dna (by decide+kernel) (EY dna ⟨0,0,0,992063492,992063492⟩ ⟨86805556,0,0,992063492,992063492⟩ (by decide+kernel))
lemma mv1:sV 8 4 7 10 0 (10485748/1048575) (5426375113/536870400):=
 ER dna nmr.1 nmr.2
def dnb:Do:=⟨(5426375113/536870400),(2615/256),2,10,8,4,7,10,0,101741609,10711030,940820729,10000000000,35238571428736,(2834666628167/378824462105051136),⟨2977430556,425347222,425347222,0,25531046,6200397,25531046,620040⟩⟩
private lemma nms:Valid dnb/\EI dnb:=
 ET dnb (by decide+kernel) (EY dnb ⟨0,0,6200397,25531046,25531043⟩ ⟨425347222,0,6200397,25531046,25531043⟩ (by decide+kernel))
lemma mv2:sV 8 4 7 10 0 (5426375113/536870400) (2615/256):=
 ER dnb nms.1 nms.2
lemma mv0:sV 8 4 7 10 0 (10485748/1048575) (2615/256):=(join mv1 mv2)
def dnc:Do:=⟨(2615/256),(2639/256),2,10,8,4,7,10,0,101545001,10809334,937195213,10000000000,35238571428736,(264902818859/35377934676000768),⟨2977430556,425347222,425347222,0,25531046,6200397,25531046,620040⟩⟩
private lemma nmt:Valid dnc/\EI dnc:=
 ET dnc (by decide+kernel) (EY dnc ⟨0,0,6200397,25531046,25531043⟩ ⟨425347222,0,6200397,25531046,25531043⟩ (by decide+kernel))
lemma mv4:sV 8 4 7 10 0 (2615/256) (2639/256):=
 ER dnc nmt.1 nmt.2
def dnd:Do:=⟨(2639/256),(2663/256),2,10,8,4,7,10,0,101348393,10907638,937195213,10000000000,35238571428736,(264668953643/35377934676000768),⟨2977430556,425347222,425347222,0,25531046,6200397,25531046,620040⟩⟩
private lemma nmu:Valid dnd/\EI dnd:=
 ET dnd (by decide+kernel) (EY dnd ⟨0,0,6200397,25531046,25531043⟩ ⟨425347222,0,6200397,25531046,25531043⟩ (by decide+kernel))
lemma mv5:sV 8 4 7 10 0 (2639/256) (2663/256):=
 ER dnd nmu.1 nmu.2
lemma mv3:sV 8 4 7 10 0 (2615/256) (2663/256):=(join mv4 mv5)
def dne:Do:=⟨(2663/256),(2687/256),2,10,8,4,7,10,0,101151785,11005942,937195213,10000000000,35238571428736,(264435088427/35377934676000768),⟨2977430556,425347222,425347222,0,25531046,6200397,25531046,620040⟩⟩
private lemma nmv:Valid dne/\EI dne:=
 ET dne (by decide+kernel) (EY dne ⟨0,0,6200397,25531046,25531043⟩ ⟨425347222,0,6200397,25531046,25531043⟩ (by decide+kernel))
lemma mv7:sV 8 4 7 10 0 (2663/256) (2687/256):=
 ER dne nmv.1 nmv.2
def dnf:Do:=⟨(2687/256),(2711/256),2,10,8,4,7,10,0,100955177,11104246,933597531,10000000000,35238571428736,(264201223211/35242126727970816),⟨2977430556,425347222,425347222,0,25531046,6200397,25531046,620040⟩⟩
private lemma nmw:Valid dnf/\EI dnf:=
 ET dnf (by decide+kernel) (EY dnf ⟨0,0,6200397,25531046,25531043⟩ ⟨425347222,0,6200397,25531046,25531043⟩ (by decide+kernel))
lemma mv8:sV 8 4 7 10 0 (2687/256) (2711/256):=
 ER dnf nmw.1 nmw.2
lemma mv6:sV 8 4 7 10 0 (2663/256) (2711/256):=(join mv7 mv8)
def dng:Do:=⟨(2711/256),(5469/512),2,10,8,4,7,10,0,100762665,11200502,933597531,10000000000,35206825438208,(263972230187/35242126727970816),⟨2808641975,401234568,401234568,0,0,23423721,0,2342372⟩⟩
private lemma nmx:Valid dng/\EI dng:=
 ET dng (by decide+kernel) (EY dng ⟨0,0,23423720,0,0⟩ ⟨401234568,0,23423720,0,0⟩ (by decide+kernel))
lemma mwa:sV 8 4 7 10 0 (2711/256) (5469/512):=
 ER dng nmx.1 nmx.2
def dnh:Do:=⟨(5469/512),(1379/128),2,10,8,4,7,10,0,100570153,11296758,930027366,10000000000,35206825438208,(1052584178777/140429430047637504),⟨2808641975,401234568,401234568,0,0,23423721,0,2342372⟩⟩
private lemma nmy:Valid dnh/\EI dnh:=
 ET dnh (by decide+kernel) (EY dnh ⟨0,0,23423720,0,0⟩ ⟨401234568,0,23423720,0,0⟩ (by decide+kernel))
lemma mwb:sV 8 4 7 10 0 (5469/512) (1379/128):=
 ER dnh nmy.1 nmy.2
lemma mv9:sV 8 4 7 10 0 (2711/256) (1379/128):=(join mwa mwb)
def dni:Do:=⟨(1379/128),(11125/1024),2,10,8,4,7,10,0,100379689,11391990,930027366,10000000000,35206825438208,(1051697568857/140429430047637504),⟨2808641975,401234568,401234568,0,0,23423721,0,2342372⟩⟩
private lemma nmz:Valid dni/\EI dni:=
 ET dni (by decide+kernel) (EY dni ⟨0,0,23423720,0,0⟩ ⟨401234568,0,23423720,0,0⟩ (by decide+kernel))
lemma mwe:sV 8 4 7 10 0 (1379/128) (11125/1024):=
 ER dni nmz.1 nmz.2
def dnj:Do:=⟨(11125/1024),(5609/512),2,10,8,4,7,10,0,100189225,11487222,930027366,10000000000,35206825438208,(1050810958937/140429430047637504),⟨0,0,0,0,0,23423721,0,2342372⟩⟩
private lemma nmA:Valid dnj/\EI dnj:=
 ET dnj (by decide+kernel) (EY dnj ⟨0,0,23423720,0,0⟩ ⟨0,0,23423720,0,0⟩ (by decide+kernel))
lemma mwf:sV 8 4 7 10 0 (11125/1024) (5609/512):=
 ER dnj nmA.1 nmA.2
lemma mwc:sV 8 4 7 10 0 (1379/128) (5609/512):=(join mwe mwf)
def dnk:Do:=⟨(5609/512),(11313/1024),2,10,8,4,7,10,0,99994667,11584501,926484401,10000000000,35206825438208,(1049905291447/139894460245868544),⟨0,0,0,0,0,23423721,0,2342372⟩⟩
private lemma nmB:Valid dnk/\EI dnk:=
 ET dnk (by decide+kernel) (EY dnk ⟨0,0,23423720,0,0⟩ ⟨0,0,23423720,0,0⟩ (by decide+kernel))
lemma mvg:sV 8 4 7 10 0 (5609/512) (11313/1024):=
 ER dnk nmB.1 nmB.2
def dnl:Do:=⟨(11313/1024),(713/64),2,10,8,4,7,10,0,99800107,11681781,926484401,10000000000,35206825438208,(1048999614647/139894460245868544),⟨0,0,0,0,0,23423721,0,2342372⟩⟩
private lemma nmC:Valid dnl/\EI dnl:=
 ET dnl (by decide+kernel) (EY dnl ⟨0,0,23423720,0,0⟩ ⟨0,0,23423720,0,0⟩ (by decide+kernel))
lemma mvh:sV 8 4 7 10 0 (11313/1024) (713/64):=
 ER dnl nmC.1 nmC.2
lemma mvf:sV 8 4 7 10 0 (5609/512) (713/64):=(join mvg mvh)
def dnm:Do:=⟨(713/64),(11509/1024),2,10,8,4,7,10,0,99593259,11785205,926484401,10000000000,35206825438208,(116187979429/15543828916207616),⟨0,0,0,0,0,23423721,0,2342372⟩⟩
private lemma nmD:Valid dnm/\EI dnm:=
 ET dnm (by decide+kernel) (EY dnm ⟨0,0,23423720,0,0⟩ ⟨0,0,23423720,0,0⟩ (by decide+kernel))
lemma mvj:sV 8 4 7 10 0 (713/64) (11509/1024):=
 ER dnm nmD.1 nmD.2
def dnn:Do:=⟨(11509/1024),(5805/512),2,10,8,4,7,10,0,99386411,11888629,922968328,10000000000,35206825438208,(1044748794829/139363551000133632),⟨0,0,0,0,0,23423721,0,2342372⟩⟩
private lemma nmE:Valid dnn/\EI dnn:=
 ET dnn (by decide+kernel) (EY dnn ⟨0,0,23423720,0,0⟩ ⟨0,0,23423720,0,0⟩ (by decide+kernel))
lemma mvk:sV 8 4 7 10 0 (11509/1024) (5805/512):=
 ER dnn nmE.1 nmE.2
lemma mvi:sV 8 4 7 10 0 (713/64) (5805/512):=(join mvj mvk)
def dno:Do:=⟨(5805/512),(2929/256),2,10,8,4,7,10,0,99169323,11997173,922968328,10000000000,35206825438208,(115973232293/15484839000014848),⟨0,0,0,0,0,23423721,0,2342372⟩⟩
private lemma nmF:Valid dno/\EI dno:=
 ET dno (by decide+kernel) (EY dno ⟨0,0,23423720,0,0⟩ ⟨0,0,23423720,0,0⟩ (by decide+kernel))
lemma mvm:sV 8 4 7 10 0 (5805/512) (2929/256):=
 ER dno nmF.1 nmF.2
def dnp:Do:=⟨(2929/256),(5911/512),2,10,8,4,7,10,0,98952235,12105717,919478842,10000000000,35206825438208,(1042769386445/138836656256974848),⟨0,0,0,0,0,23423721,0,2342372⟩⟩
private lemma nmG:Valid dnp/\EI dnp:=
 ET dnp (by decide+kernel) (EY dnp ⟨0,0,23423720,0,0⟩ ⟨0,0,23423720,0,0⟩ (by decide+kernel))
lemma mvn:sV 8 4 7 10 0 (2929/256) (5911/512):=
 ER dnp nmG.1 nmG.2
lemma mvl:sV 8 4 7 10 0 (5805/512) (5911/512):=(join mvm mvn)
def dnq:Do:=⟨(5911/512),(1979/100),0,6,8,4,7,10,0,70868207,20751300,879573759,10000000000,17018571432960,(271053912811/118054391541399552),⟨0,0,0,0,0,1481894841,0,148189484⟩⟩
private lemma nmH:Valid dnq/\EI dnq:=
 ET dnq (by decide+kernel) (EY dnq ⟨0,0,1481894840,0,0⟩ ⟨0,0,1481894840,0,0⟩ (by decide+kernel))
lemma mvo:sV 8 4 7 10 0 (5911/512) (1979/100):=
 ER dnq nmH.1 nmH.2
lemma ls6:sV 8 4 7 10 0 (10485748/1048575) (1979/100):=(join (join (join mv0 mv3) (join mv6 mv9)) (join (join mwc mvf) (join mvi (join mvl mvo))))
def dnr:Do:=⟨(527/50),(136081/12800),2,10,8,6,9,10,1,100868179,11147745,933597531,10000000000,35241249998080,(132048869545/17621063363985408),⟨2993706597,425347222,430772569,0,25531046,30956393,0,542535⟩⟩
private lemma nmI:Valid dnr/\EI dnr:=
 ET dnr (by decide+kernel) (EY dnr ⟨0,0,30956393,0,25531043⟩ ⟨430772569,0,25531049,0,25531046⟩ (by decide+kernel))
lemma mwr:sV 8 6 9 10 1 (527/50) (136081/12800):=
 ER dnr nmI.1 nmI.2
def dns:Do:=⟨(136081/12800),(2745/256),2,10,8,6,9,10,1,100676649,11243510,933597531,10000000000,35241249998080,(263869914155/35242126727970816),⟨2993706597,425347222,430772569,0,25531046,30956393,0,542535⟩⟩
private lemma nmJ:Valid dns/\EI dns:=
 ET dns (by decide+kernel) (EY dns ⟨0,0,30956393,0,25531043⟩ ⟨430772569,0,25531049,0,25531046⟩ (by decide+kernel))
lemma mws:sV 8 6 9 10 1 (136081/12800) (2745/256):=
 ER dns nmJ.1 nmJ.2
lemma mwq:sV 8 6 9 10 1 (527/50) (2745/256):=(join mwr mws)
def dnw:Do:=⟨(2745/256),(11073/1024),2,10,8,6,9,10,1,100486185,11338742,930027366,10000000000,35241249998080,(350731102579/46809810015879168),⟨2993706597,425347222,430772569,0,25531046,30956393,0,542535⟩⟩
private lemma nmN:Valid dnw/\EI dnw:=
 ET dnw (by decide+kernel) (EY dnw ⟨0,0,30956393,0,25531043⟩ ⟨430772569,0,25531049,0,25531046⟩ (by decide+kernel))
lemma mwy:sV 8 6 9 10 1 (2745/256) (11073/1024):=
 ER dnw nmN.1 nmN.2
def dnx:Do:=⟨(11073/1024),(5583/512),2,10,8,6,9,10,1,100295721,11433974,930027366,10000000000,35216944440832,(116811855313/15603270005293056),⟨2870129244,401234568,421730324,0,0,20495756,0,2049576⟩⟩
private lemma nmO:Valid dnx/\EI dnx:=
 ET dnx (by decide+kernel) (EY dnx ⟨0,0,20495756,0,0⟩ ⟨421730324,0,4,0,0⟩ (by decide+kernel))
lemma mwz:sV 8 6 9 10 1 (11073/1024) (5583/512):=
 ER dnx nmO.1 nmO.2
lemma mwx:sV 8 6 9 10 1 (2745/256) (5583/512):=(join mwy mwz)
def dny:Do:=⟨(5583/512),(11259/1024),2,10,8,6,9,10,1,100105257,11529206,930027366,10000000000,35216944440576,(350140029299/46809810015879168),⟨61487269,0,20495756,0,0,20495756,0,2049576⟩⟩
private lemma nmP:Valid dny/\EI dny:=
 ET dny (by decide+kernel) (EY dny ⟨0,0,20495756,0,0⟩ ⟨20495756,0,4,0,0⟩ (by decide+kernel))
lemma mwB:sV 8 6 9 10 1 (5583/512) (11259/1024):=
 ER dny nmP.1 nmP.2
def dnz:Do:=⟨(11259/1024),(1419/128),2,10,8,6,9,10,1,99914795,11624437,926484401,10000000000,35241249996096,(1049533487287/139894460245868544),⟨16276042,0,5425347,0,25531046,30956393,0,542535⟩⟩
private lemma nmQ:Valid dnz/\EI dnz:=
 ET dnz (by decide+kernel) (EY dnz ⟨0,0,30956393,0,25531043⟩ ⟨5425347,0,25531049,0,25531046⟩ (by decide+kernel))
lemma mwC:sV 8 6 9 10 1 (11259/1024) (1419/128):=
 ER dnz nmQ.1 nmQ.2
lemma mwA:sV 8 6 9 10 1 (5583/512) (1419/128):=(join mwB mwC)
def dnA:Do:=⟨(1419/128),(5725/512),2,10,8,6,9,10,1,99714091,11724789,926484401,10000000000,35241249996096,(1048599210167/139894460245868544),⟨16276042,0,5425347,0,25531046,30956393,0,542535⟩⟩
private lemma nlQ:Valid dnA/\EI dnA:=
 ET dnA (by decide+kernel) (EY dnA ⟨0,0,30956393,0,25531043⟩ ⟨5425347,0,25531049,0,25531046⟩ (by decide+kernel))
lemma mwE:sV 8 6 9 10 1 (1419/128) (5725/512):=
 ER dnA nlQ.1 nlQ.2
def dnB:Do:=⟨(5725/512),(2887/256),2,10,8,6,9,10,1,99513387,11825141,922968328,10000000000,35241249996096,(348442559471/46454517000044544),⟨16276042,0,5425347,0,25531046,30956393,0,542535⟩⟩
private lemma nlR:Valid dnB/\EI dnB:=
 ET dnB (by decide+kernel) (EY dnB ⟨0,0,30956393,0,25531043⟩ ⟨5425347,0,25531049,0,25531046⟩ (by decide+kernel))
lemma mwF:sV 8 6 9 10 1 (5725/512) (2887/256):=
 ER dnB nlR.1 nlR.2
lemma mwD:sV 8 6 9 10 1 (1419/128) (2887/256):=(join mwE mwF)
def dnC:Do:=⟨(2887/256),(11651/1024),2,10,8,6,9,10,1,99302443,11930613,922968328,10000000000,35241249995520,(1044365984717/139363551000133632),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private lemma nlS:Valid dnC/\EI dnC:=
 ET dnC (by decide+kernel) (EY dnC ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide+kernel))
lemma mwH:sV 8 6 9 10 1 (2887/256) (11651/1024):=
 ER dnC nlS.1 nlS.2
def dnD:Do:=⟨(11651/1024),(5877/512),2,10,8,6,9,10,1,99091499,12036085,922968328,10000000000,35241249995520,(1043404291021/139363551000133632),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private lemma nlT:Valid dnD/\EI dnD:=
 ET dnD (by decide+kernel) (EY dnD ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide+kernel))
lemma mwI:sV 8 6 9 10 1 (11651/1024) (5877/512):=
 ER dnD nlT.1 nlT.2
lemma mwG:sV 8 6 9 10 1 (2887/256) (5877/512):=(join mwH mwI)
def dnE:Do:=⟨(5877/512),(11861/1024),2,10,8,6,9,10,1,98872363,12145653,919478842,10000000000,35241249995520,(1042405249997/138836656256974848),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private lemma nlU:Valid dnE/\EI dnE:=
 ET dnE (by decide+kernel) (EY dnE ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide+kernel))
lemma mwK:sV 8 6 9 10 1 (5877/512) (11861/1024):=
 ER dnE nlU.1 nlU.2
def dnF:Do:=⟨(11861/1024),(187/16),2,10,8,6,9,10,1,98653227,12255221,919478842,10000000000,35241249995520,(115711800997/15426295139663872),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private lemma nlV:Valid dnF/\EI dnF:=
 ET dnF (by decide+kernel) (EY dnF ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide+kernel))
lemma mwL:sV 8 6 9 10 1 (11861/1024) (187/16):=
 ER dnF nlV.1 nlV.2
lemma mwJ:sV 8 6 9 10 1 (5877/512) (187/16):=(join mwK mwL)
def dnG:Do:=⟨(187/16),(12079/1024),2,10,8,6,9,10,1,98425899,12368885,916015642,10000000000,35241249995520,(8304702655615/1106509844535312384),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private lemma nlW:Valid dnG/\EI dnG:=
 ET dnG (by decide+kernel) (EY dnG ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide+kernel))
lemma mwN:sV 8 6 9 10 1 (187/16) (12079/1024):=
 ER dnG nlW.1 nlW.2
def dnH:Do:=⟨(12079/1024),(6095/512),2,10,8,6,9,10,1,98198571,12482549,916015642,10000000000,35241249995520,(8296594888831/1106509844535312384),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private lemma nlX:Valid dnH/\EI dnH:=
 ET dnH (by decide+kernel) (EY dnH ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide+kernel))
lemma mwO:sV 8 6 9 10 1 (12079/1024) (6095/512):=
 ER dnH nlX.1 nlX.2
lemma mwM:sV 8 6 9 10 1 (187/16) (6095/512):=(join mwN mwO)
def dnI:Do:=⟨(6095/512),(769/64),2,10,8,6,9,10,1,97965101,12599284,916015642,10000000000,35241249995520,(4144134032273/553254922267656192),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private lemma nlY:Valid dnI/\EI dnI:=
 ET dnI (by decide+kernel) (EY dnI ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide+kernel))
lemma mwQ:sV 8 6 9 10 1 (6095/512) (769/64):=
 ER dnI nlY.1 nlY.2
def dnJ:Do:=⟨(769/64),(6209/512),2,10,8,6,9,10,1,97731629,12716020,912578432,10000000000,35241249995520,(4139970584465/551178916941791232),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private lemma nlZ:Valid dnJ/\EI dnJ:=
 ET dnJ (by decide+kernel) (EY dnJ ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide+kernel))
lemma mwR:sV 8 6 9 10 1 (769/64) (6209/512):=
 ER dnJ nlZ.1 nlZ.2
lemma mwP:sV 8 6 9 10 1 (6095/512) (6209/512):=(join mwQ mwR)
def dnK:Do:=⟨(6209/512),(12533/1024),2,10,8,6,9,10,1,97496109,12833780,912578432,10000000000,35241249995520,(343899603115/45931576411815936),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private lemma nm1:Valid dnK/\EI dnK:=
 ET dnK (by decide+kernel) (EY dnK ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide+kernel))
lemma mwT:sV 8 6 9 10 1 (6209/512) (12533/1024):=
 ER dnK nm1.1 nm1.2
def dnL:Do:=⟨(12533/1024),(1581/128),2,10,8,6,9,10,1,97260589,12951540,909166921,10000000000,35241249995520,(114518993465/15253289813671936),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private lemma nm2:Valid dnL/\EI dnL:=
 ET dnL (by decide+kernel) (EY dnL ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide+kernel))
lemma mwU:sV 8 6 9 10 1 (12533/1024) (1581/128):=
 ER dnL nm2.1 nm2.2
lemma mwS:sV 8 6 9 10 1 (6209/512) (1581/128):=(join mwT mwU)
def dnM:Do:=⟨(1581/128),(12763/1024),2,10,8,6,9,10,1,97025069,13069300,909166921,10000000000,35241249995520,(343214357675/45759869441015808),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private lemma nm3:Valid dnM/\EI dnM:=
 ET dnM (by decide+kernel) (EY dnM ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide+kernel))
lemma mwW:sV 8 6 9 10 1 (1581/128) (12763/1024):=
 ER dnM nm3.1 nm3.2
def dnN:Do:=⟨(12763/1024),(6439/512),2,10,8,6,9,10,1,96789549,13187060,905780821,10000000000,35241249995520,(342871734955/45589441447723008),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private lemma nm4:Valid dnN/\EI dnN:=
 ET dnN (by decide+kernel) (EY dnN ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide+kernel))
lemma mwX:sV 8 6 9 10 1 (12763/1024) (6439/512):=
 ER dnN nm4.1 nm4.2
lemma mwV:sV 8 6 9 10 1 (1581/128) (6439/512):=(join mwW mwX)
def dnt:Do:=⟨(6439/512),(13001/1024),1,8,8,6,9,10,1,77797242,13313012,1046030877,10000000000,22929999998848,(2048363635991/631781494779543552),⟨0,0,0,0,0,651041667,0,65104167⟩⟩
private lemma nmK:Valid dnt/\EI dnt:=
 ET dnt (by decide+kernel) (EY dnt ⟨0,0,651041667,0,0⟩ ⟨0,0,651041667,0,0⟩ (by decide+kernel))
lemma mwu:sV 8 6 9 10 1 (6439/512) (13001/1024):=
 ER dnt nmK.1 nmK.2
def dnu:Do:=⟨(13001/1024),(3281/256),1,8,8,6,9,10,1,77671290,13438964,1041551084,10000000000,22929999998848,(2046951588119/629075790406877184),⟨0,0,0,0,0,651041667,0,65104167⟩⟩
private lemma nmL:Valid dnu/\EI dnu:=
 ET dnu (by decide+kernel) (EY dnu ⟨0,0,651041667,0,0⟩ ⟨0,0,651041667,0,0⟩ (by decide+kernel))
lemma mwv:sV 8 6 9 10 1 (13001/1024) (3281/256):=
 ER dnu nmL.1 nmL.2
lemma mwt:sV 8 6 9 10 1 (6439/512) (3281/256):=(join mwu mwv)
def dnv:Do:=⟨(3281/256),(74448821/4194300),0,6,8,6,9,10,1,70868207,18612206,933597531,10000000000,17658750000384,(271053912811/125305339477229568),⟨0,0,0,0,0,1296657986,0,129665799⟩⟩
private lemma nmM:Valid dnv/\EI dnv:=
 ET dnv (by decide+kernel) (EY dnv ⟨0,0,1296657986,0,0⟩ ⟨0,0,1296657986,0,0⟩ (by decide+kernel))
lemma mww:sV 8 6 9 10 1 (3281/256) (74448821/4194300):=
 ER dnv nmM.1 nmM.2
lemma ls7:sV 8 6 9 10 1 (527/50) (74448821/4194300):=(join (join (join mwq (join mwx mwA)) (join mwD (join mwG mwJ))) (join (join mwM (join mwP mwS)) (join mwV (join mwt mww))))
end ProximityPrize.SubmissionBinaryLower.uje
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uje
open ubl
open ubi uke
open ukM (A mult azh)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 1024
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open lK unw Sf uck ucK
open ukq (akE)
open up4 (Model)
open ukM (A mult azh)
open ubx (ufs)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
def dpE:Do:=⟨(14680048/1048575),(15134081951/1073740800),2,12,12,10,13,14,0,105416283,14779377,820243266,10000000000,42780000000000,(2570951484017/247705172032094208),⟨0,0,0,0,0,4755890741,0,0⟩⟩
private lemma noT:Valid dpE/\EI dpE:=
 ET dpE (by decide+kernel) (EY dpE ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma mzv:sV 12 10 13 14 0 (14680048/1048575) (15134081951/1073740800):=
 ER dpE noT.1 noT.2
def dpF:Do:=⟨(15134081951/1073740800),(7265/512),2,12,12,10,13,14,0,105217625,14878706,817486144,10000000000,42780000000000,(1284448928471/123436274534055936),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma noU:Valid dpF/\EI dpF:=
 ET dpF (by decide+kernel) (EY dpF ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma mzw:sV 12 10 13 14 0 (15134081951/1073740800) (7265/512):=
 ER dpF noU.1 noU.2
lemma mzu:sV 12 10 13 14 0 (14680048/1048575) (7265/512):=(join mzv mzw)
def dpX:Do:=⟨(7265/512),(457/32),2,12,12,10,13,14,0,105025113,14974962,817486144,10000000000,42780000000000,(1283453882071/123436274534055936),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma npe:Valid dpX/\EI dpX:=
 ET dpX (by decide+kernel) (EY dpX ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma mzX:sV 12 10 13 14 0 (7265/512) (457/32):=
 ER dpX npe.1 npe.2
def dpY:Do:=⟨(457/32),(7359/512),2,12,12,10,13,14,0,104832601,15071218,817486144,10000000000,42780000000000,(1137646221041/109721132919160832),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma npf:Valid dpY/\EI dpY:=
 ET dpY (by decide+kernel) (EY dpY ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma mzY:sV 12 10 13 14 0 (457/32) (7359/512):=
 ER dpY npf.1 npf.2
lemma mzW:sV 12 10 13 14 0 (7265/512) (7359/512):=(join mzX mzY)
def dpZ:Do:=⟨(7359/512),(14809/1024),2,12,12,10,13,14,0,104646233,15164402,814747494,10000000000,42780000000000,(103346159219/9941232503488512),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma npg:Valid dpZ/\EI dpZ:=
 ET dpZ (by decide+kernel) (EY dpZ ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma mz0:sV 12 10 13 14 0 (7359/512) (14809/1024):=
 ER dpZ npg.1 npg.2
def dp0:Do:=⟨(14809/1024),(3725/256),2,12,12,10,13,14,0,104459865,15257586,814747494,10000000000,42780000000000,(34423311569/3313744167829504),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma nph:Valid dp0/\EI dp0:=
 ET dp0 (by decide+kernel) (EY dp0 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma mz1:sV 12 10 13 14 0 (14809/1024) (3725/256):=
 ER dp0 nph.1 nph.2
lemma mzZ:sV 12 10 13 14 0 (7359/512) (3725/256):=(join mz0 mz1)
def dp3:Do:=⟨(3725/256),(3747/256),2,12,12,10,13,14,0,104279641,15347698,814747494,10000000000,42780000000000,(103196223091/9941232503488512),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma npi:Valid dp3/\EI dp3:=
 ET dp3 (by decide+kernel) (EY dp3 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma mz3:sV 12 10 13 14 0 (3725/256) (3747/256):=
 ER dp3 npi.1 npi.2
def do2:Do:=⟨(3747/256),(3769/256),2,12,12,10,13,14,0,104099417,15437810,812027132,10000000000,42780000000000,(1134347626225/108988436731396096),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma npj:Valid do2/\EI do2:=
 ET do2 (by decide+kernel) (EY do2 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma mz4:sV 12 10 13 14 0 (3747/256) (3769/256):=
 ER do2 npj.1 npj.2
lemma mz2:sV 12 10 13 14 0 (3725/256) (3769/256):=(join mz3 mz4)
def do3:Do:=⟨(3769/256),(15159/1024),2,12,12,10,13,14,0,103929433,15522802,812027132,10000000000,42780000000000,(1133582868209/108988436731396096),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma npk:Valid do3/\EI do3:=
 ET do3 (by decide+kernel) (EY do3 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma mz6:sV 12 10 13 14 0 (3769/256) (15159/1024):=
 ER do3 npk.1 npk.2
def do4:Do:=⟨(15159/1024),(7621/512),2,12,12,10,13,14,0,103759449,15607794,812027132,10000000000,42780000000000,(5087477702719/490447965291282432),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma npl:Valid do4/\EI do4:=
 ET do4 (by decide+kernel) (EY do4 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma mz7:sV 12 10 13 14 0 (15159/1024) (7621/512):=
 ER do4 npl.1 npl.2
lemma mz5:sV 12 10 13 14 0 (3769/256) (7621/512):=(join mz6 mz7)
def do5:Do:=⟨(7621/512),(15321/1024),2,12,12,10,13,14,0,103597657,15688690,809324876,10000000000,42780000000000,(5084266940479/488815857317707776),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma npm:Valid do5/\EI do5:=
 ET do5 (by decide+kernel) (EY do5 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma mz9:sV 12 10 13 14 0 (7621/512) (15321/1024):=
 ER do5 npm.1 npm.2
def do6:Do:=⟨(15321/1024),(1925/128),2,12,12,10,13,14,0,103435867,15769585,809324876,10000000000,42780000000000,(5081056217929/488815857317707776),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma npn:Valid do6/\EI do6:=
 ET do6 (by decide+kernel) (EY do6 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma uDYs:sV 12 10 13 14 0 (15321/1024) (1925/128):=
 ER do6 npn.1 npn.2
lemma mz8:sV 12 10 13 14 0 (7621/512) (1925/128):=(join mz9 uDYs)
def do7:Do:=⟨(1925/128),(15475/1024),2,12,12,10,13,14,0,103282267,15846385,809324876,10000000000,42780000000000,(5078008025929/488815857317707776),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma npo:Valid do7/\EI do7:=
 ET do7 (by decide+kernel) (EY do7 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma mDt:sV 12 10 13 14 0 (1925/128) (15475/1024):=
 ER do7 npo.1 npo.2
def do8:Do:=⟨(15475/1024),(7775/512),2,12,12,10,13,14,0,103128667,15923185,806640546,10000000000,42780000000000,(5074959833929/487194576285597696),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma npp:Valid do8/\EI do8:=
 ET do8 (by decide+kernel) (EY do8 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma mDu:sV 12 10 13 14 0 (15475/1024) (7775/512):=
 ER do8 npp.1 npp.2
lemma mDs:sV 12 10 13 14 0 (1925/128) (7775/512):=(join mDt mDu)
def do9:Do:=⟨(7775/512),(15619/1024),2,12,12,10,13,14,0,102987355,15993841,806640546,10000000000,42780000000000,(5072155497289/487194576285597696),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma npq:Valid do9/\EI do9:=
 ET do9 (by decide+kernel) (EY do9 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma mDw:sV 12 10 13 14 0 (7775/512) (15619/1024):=
 ER do9 npq.1 npq.2
def dpa:Do:=⟨(15619/1024),(1961/128),2,12,12,10,13,14,0,102846043,16064497,806640546,10000000000,42780000000000,(5069351160649/487194576285597696),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma npr:Valid dpa/\EI dpa:=
 ET dpa (by decide+kernel) (EY dpa ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma mDx:sV 12 10 13 14 0 (15619/1024) (1961/128):=
 ER dpa npr.1 npr.2
lemma mDv:sV 12 10 13 14 0 (7775/512) (1961/128):=(join mDw mDx)
def dpb:Do:=⟨(1961/128),(1969/128),2,12,12,10,13,14,0,102714971,16130033,806640546,10000000000,42780000000000,(5056757857975/487194576285597696),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma nps:Valid dpb/\EI dpb:=
 ET dpb (by decide+kernel) (EY dpb ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma mzi:sV 12 10 13 14 0 (1961/128) (1969/128):=
 ER dpb nps.1 nps.2
def dqd:Do:=⟨(1969/128),(1977/128),2,12,12,10,13,14,0,102583899,16195569,803973963,10000000000,42780000000000,(5054211882679/485584014082572288),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma npt:Valid dqd/\EI dqd:=
 ET dqd (by decide+kernel) (EY dqd ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma mzj:sV 12 10 13 14 0 (1969/128) (1977/128):=
 ER dqd npt.1 npt.2
lemma mDy:sV 12 10 13 14 0 (1961/128) (1977/128):=(join mzi mzj)
def dqe:Do:=⟨(1977/128),(3969/256),2,12,12,10,13,14,0,102461019,16257009,803973963,10000000000,42780000000000,(5051825030839/485584014082572288),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma npu:Valid dqe/\EI dqe:=
 ET dqe (by decide+kernel) (EY dqe ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma mzl:sV 12 10 13 14 0 (1977/128) (3969/256):=
 ER dqe npu.1 npu.2
def dqf:Do:=⟨(3969/256),(249/16),2,12,12,10,13,14,0,102338139,16318449,803973963,10000000000,42780000000000,(5049438178999/485584014082572288),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma npv:Valid dqf/\EI dqf:=
 ET dqf (by decide+kernel) (EY dqf ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide+kernel))
lemma mzm:sV 12 10 13 14 0 (3969/256) (249/16):=
 ER dqf npv.1 npv.2
lemma mzk:sV 12 10 13 14 0 (1977/128) (249/16):=(join mzl mzm)
def dpG:Do:=⟨(249/16),(1999/128),1,10,12,10,13,14,0,80640145,16375793,930027366,10000000000,27962916672768,(73294980937/17553678755954688),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private lemma noV:Valid dpG/\EI dpG:=
 ET dpG (by decide+kernel) (EY dpG ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide+kernel))
lemma mzy:sV 12 10 13 14 0 (249/16) (1999/128):=
 ER dpG noV.1 noV.2
def dpH:Do:=⟨(1999/128),(1003/64),1,10,12,10,13,14,0,80582801,16433137,926484401,10000000000,27962916672768,(73273769033/17486807530733568),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private lemma noW:Valid dpH/\EI dpH:=
 ET dpH (by decide+kernel) (EY dpH ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide+kernel))
lemma mzz:sV 12 10 13 14 0 (1999/128) (1003/64):=
 ER dpH noW.1 noW.2
lemma mzx:sV 12 10 13 14 0 (249/16) (1003/64):=(join mzy mzz)
def dpI:Do:=⟨(1003/64),(8057/512),1,10,12,10,13,14,0,80515217,16500721,926484401,10000000000,27962916672768,(73248769289/17486807530733568),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private lemma noX:Valid dpI/\EI dpI:=
 ET dpI (by decide+kernel) (EY dpI ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide+kernel))
lemma mzB:sV 12 10 13 14 0 (1003/64) (8057/512):=
 ER dpI noX.1 noX.2
def dpJ:Do:=⟨(8057/512),(4045/256),1,10,12,10,13,14,0,80447633,16568305,926484401,10000000000,27962916672768,(73223769545/17486807530733568),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private lemma nnR:Valid dpJ/\EI dpJ:=
 ET dpJ (by decide+kernel) (EY dpJ ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide+kernel))
lemma mzC:sV 12 10 13 14 0 (8057/512) (4045/256):=
 ER dpJ nnR.1 nnR.2
lemma mzA:sV 12 10 13 14 0 (1003/64) (4045/256):=(join mzB mzC)
def dpK:Do:=⟨(4045/256),(127/8),1,10,12,10,13,14,0,80369809,16646129,922968328,10000000000,27962916672768,(73194981961/17420443875016704),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private lemma nnS:Valid dpK/\EI dpK:=
 ET dpK (by decide+kernel) (EY dpK ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide+kernel))
lemma mzE:sV 12 10 13 14 0 (4045/256) (127/8):=
 ER dpK nnS.1 nnS.2
def dpL:Do:=⟨(127/8),(4083/256),1,10,12,10,13,14,0,80291985,16723953,922968328,10000000000,27962916672768,(8129577153/1935604875001856),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private lemma nnT:Valid dpL/\EI dpL:=
 ET dpL (by decide+kernel) (EY dpL ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide+kernel))
lemma mzF:sV 12 10 13 14 0 (127/8) (4083/256):=
 ER dpL nnT.1 nnT.2
lemma mzD:sV 12 10 13 14 0 (4045/256) (4083/256):=(join mzE mzF)
def dpM:Do:=⟨(4083/256),(16419/1024),1,10,12,10,13,14,0,80202898,16813040,919478842,10000000000,27962916672768,(1170131848993/277673312513949696),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private lemma nnU:Valid dpM/\EI dpM:=
 ET dpM (by decide+kernel) (EY dpM ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide+kernel))
lemma mzH:sV 12 10 13 14 0 (4083/256) (16419/1024):=
 ER dpM nnU.1 nnU.2
def dpN:Do:=⟨(16419/1024),(8253/512),1,10,12,10,13,14,0,80113810,16902128,919478842,10000000000,27962916672768,(1169604581665/277673312513949696),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private lemma nnV:Valid dpN/\EI dpN:=
 ET dpN (by decide+kernel) (EY dpN ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide+kernel))
lemma mzI:sV 12 10 13 14 0 (16419/1024) (8253/512):=
 ER dpN nnV.1 nnV.2
lemma mzG:sV 12 10 13 14 0 (4083/256) (8253/512):=(join mzH mzI)
def dpO:Do:=⟨(8253/512),(16603/1024),1,10,12,10,13,14,0,80014482,17001456,916015642,10000000000,27962916672768,(129890745433/30736384570425344),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private lemma nnW:Valid dpO/\EI dpO:=
 ET dpO (by decide+kernel) (EY dpO ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide+kernel))
lemma mzK:sV 12 10 13 14 0 (8253/512) (16603/1024):=
 ER dpO nnW.1 nnW.2
def dpP:Do:=⟨(16603/1024),(4175/256),1,10,12,10,13,14,0,79915154,17100784,916015642,10000000000,27962916672768,(1168428836129/276627461133828096),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private lemma nnX:Valid dpP/\EI dpP:=
 ET dpP (by decide+kernel) (EY dpP ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide+kernel))
lemma mzL:sV 12 10 13 14 0 (16603/1024) (4175/256):=
 ER dpP nnX.1 nnX.2
lemma mzJ:sV 12 10 13 14 0 (8253/512) (4175/256):=(join mzK mzL)
def dpQ:Do:=⟨(4175/256),(8403/512),1,10,12,10,13,14,0,79806610,17209328,912578432,10000000000,27962916672768,(1167786418465/275589458470895616),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private lemma nnY:Valid dpQ/\EI dpQ:=
 ET dpQ (by decide+kernel) (EY dpQ ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide+kernel))
lemma mzN:sV 12 10 13 14 0 (4175/256) (8403/512):=
 ER dpQ nnY.1 nnY.2
def dpR:Do:=⟨(8403/512),(1057/64),1,10,12,10,13,14,0,79698066,17317872,909166921,10000000000,27962916672768,(389048000267/91519738882031616),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private lemma nnZ:Valid dpR/\EI dpR:=
 ET dpR (by decide+kernel) (EY dpR ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide+kernel))
lemma mzO:sV 12 10 13 14 0 (8403/512) (1057/64):=
 ER dpR nnZ.1 nnZ.2
lemma mzM:sV 12 10 13 14 0 (4175/256) (1057/64):=(join mzN mzO)
def dpS:Do:=⟨(1057/64),(17031/1024),1,10,12,10,13,14,0,79576210,17439728,909166921,10000000000,27962916672768,(357996617965/84479758968029184),⟨0,0,0,0,0,382306134,0,27307581⟩⟩
private lemma uBL9:Valid dpS/\EI dpS:=
 ET dpS (by decide+kernel) (EY dpS ⟨0,0,382306134,0,0⟩ ⟨0,0,382306134,0,0⟩ (by decide+kernel))
lemma mzQ:sV 12 10 13 14 0 (1057/64) (17031/1024):=
 ER dpS uBL9.1 uBL9.2
def dpT:Do:=⟨(17031/1024),(8575/512),1,10,12,10,13,14,0,79454354,17561584,905780821,10000000000,27962916672768,(4651150299145/1094146594745352192),⟨0,0,0,0,0,382306134,0,27307581⟩⟩
private lemma npa:Valid dpT/\EI dpT:=
 ET dpT (by decide+kernel) (EY dpT ⟨0,0,382306134,0,0⟩ ⟨0,0,382306134,0,0⟩ (by decide+kernel))
lemma mzR:sV 12 10 13 14 0 (17031/1024) (8575/512):=
 ER dpT npa.1 npa.2
lemma mzP:sV 12 10 13 14 0 (1057/64) (8575/512):=(join mzQ mzR)
def dpU:Do:=⟨(8575/512),(17293/1024),1,10,12,10,13,14,0,79307922,17708016,902419851,10000000000,27962916672768,(4647778702345/1090086678929866752),⟨0,0,0,0,0,382306134,0,27307581⟩⟩
private lemma npb:Valid dpU/\EI dpU:=
 ET dpU (by decide+kernel) (EY dpU ⟨0,0,382306134,0,0⟩ ⟨0,0,382306134,0,0⟩ (by decide+kernel))
lemma mzT:sV 12 10 13 14 0 (8575/512) (17293/1024):=
 ER dpU npb.1 npb.2
def dpV:Do:=⟨(17293/1024),(4359/256),1,10,12,10,13,14,0,79161491,17854447,899083730,10000000000,27962916672768,(928881425429/217211355940257792),⟨0,0,0,0,0,382306134,0,27307581⟩⟩
private lemma npc:Valid dpV/\EI dpV:=
 ET dpV (by decide+kernel) (EY dpV ⟨0,0,382306134,0,0⟩ ⟨0,0,382306134,0,0⟩ (by decide+kernel))
lemma mzU:sV 12 10 13 14 0 (17293/1024) (4359/256):=
 ER dpV npc.1 npc.2
lemma mzS:sV 12 10 13 14 0 (8575/512) (4359/256):=(join mzT mzU)
def dpW:Do:=⟨(4359/256),(82837421/4194300),0,6,12,10,13,14,0,70868207,20709356,879573759,10000000000,20317499998720,(271053912811/118054391541399552),⟨0,0,0,0,0,1078559028,0,77039931⟩⟩
private lemma npd:Valid dpW/\EI dpW:=
 ET dpW (by decide+kernel) (EY dpW ⟨0,0,1078559028,0,0⟩ ⟨0,0,1078559028,0,0⟩ (by decide+kernel))
lemma mzV:sV 12 10 13 14 0 (4359/256) (82837421/4194300):=
 ER dpW npd.1 npd.2
lemma lte:sV 12 10 13 14 0 (14680048/1048575) (82837421/4194300):=(join (join (join (join mzu mzW) (join mzZ mz2)) (join (join mz5 mz8) (join mDs (join mDv mDy)))) (join (join (join mzk mzx) (join mzA (join mzD mzG))) (join (join mzJ mzM) (join mzP (join mzS mzV)))))
end ProximityPrize.SubmissionBinaryLower.uje
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uje
open ubl
open ubi uke
open ukM (A mult azh)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 1024
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open lK unw Sf uck ucK
open ukq (akE)
open up4 (Model)
open ukM (A mult azh)
open ubx (ufs)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
def dqD:Do:=⟨(13631473/1048575),(3520066019/268435200),2,10,10,10,12,13,1,95663153,13750258,899083730,10000000000,35260000007744,(2724220501681/362018926567096320),⟨78125000,8680556,8680556,0,37522401,4278124599,0,0⟩⟩
private lemma no8:Valid dqD/\EI dqD:=
 ET dqD (by decide+kernel) (EY dqD ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide+kernel))
lemma mER:sV 10 10 12 13 1 (13631473/1048575) (3520066019/268435200):=
 ER dqD no8.1 no8.2
def dqE:Do:=⟨(3520066019/268435200),(1693/128),2,10,10,10,12,13,1,95425583,13869043,899083730,10000000000,35260000007744,(2721518142931/362018926567096320),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private lemma no9:Valid dqE/\EI dqE:=
 ET dqE (by decide+kernel) (EY dqE ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide+kernel))
lemma mES:sV 10 10 12 13 1 (3520066019/268435200) (1693/128):=
 ER dqE no9.1 no9.2
lemma mEQ:sV 10 10 12 13 1 (13631473/1048575) (1693/128):=(join mER mES)
def dqF:Do:=⟨(1693/128),(1707/128),2,10,10,10,12,13,1,95196207,13983731,895772185,10000000000,35260000007744,(4069858018643/541028283643330560),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private lemma npL:Valid dqF/\EI dqF:=
 ET dqF (by decide+kernel) (EY dqF ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide+kernel))
lemma mEU:sV 10 10 12 13 1 (1693/128) (1707/128):=
 ER dqF npL.1 npL.2
def dqG:Do:=⟨(1707/128),(1721/128),2,10,10,10,12,13,1,94966831,14098419,895772185,10000000000,35260000007744,(369638962393/49184389422120960),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private lemma npM:Valid dqG/\EI dqG:=
 ET dqG (by decide+kernel) (EY dqG ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide+kernel))
lemma mEV:sV 10 10 12 13 1 (1707/128) (1721/128):=
 ER dqG npM.1 npM.2
lemma mET:sV 10 10 12 13 1 (1693/128) (1721/128):=(join mEU mEV)
def c1n:Do:=⟨(1721/128),(867/64),2,10,10,10,12,13,1,94753839,14204915,892484945,10000000000,35240526489152,(4062472684883/539042857164472320),⟨0,0,0,0,25997453,25997453,5939327,456871⟩⟩
private lemma m5q:Valid c1n/\EI c1n:=
 ET c1n (by decide+kernel) (EY c1n ⟨0,0,25997449,5939327,25997453⟩ ⟨0,0,25997449,5939327,25997453⟩ (by decide+kernel))
lemma iue:sV 10 10 12 13 1 (1721/128) (867/64):=
 ER c1n m5q.1 m5q.2
def c1o:Do:=⟨(867/64),(683/50),2,10,10,10,12,13,1,94516599,14323535,892484945,10000000000,35240526489152,(4058511963083/539042857164472320),⟨0,0,0,0,25997453,25997453,5939327,456871⟩⟩
private lemma m5r:Valid c1o/\EI c1o:=
 ET c1o (by decide+kernel) (EY c1o ⟨0,0,25997449,5939327,25997453⟩ ⟨0,0,25997449,5939327,25997453⟩ (by decide+kernel))
lemma iuf:sV 10 10 12 13 1 (867/64) (683/50):=
 ER c1o m5r.1 m5r.2
lemma mEW:sV 10 10 12 13 1 (1721/128) (683/50):=join iue iuf
def dN6:Do:=⟨(683/50),(87987/6400),2,11,10,10,12,13,1,100237799,14415777,854840555,10000000000,38940000000576,(382034093929/43025533910384640),⟨859375000,95486111,95486111,0,0,0,0,0⟩⟩
private lemma nag:Valid dN6/\EI dN6:=
 ET dN6 (by decide+kernel) (by decide+kernel)
lemma jWy:sV 10 10 12 13 1 (683/50) (87987/6400):=
 ER dN6 nag.1 nag.2
def dN7:Do:=⟨(87987/6400),(1771/128),2,11,10,10,12,13,1,100053315,14508019,854840555,10000000000,38940000000000,(1145243508767/129076601731153920),⟨0,0,0,0,0,0,0,0⟩⟩
private lemma nah:Valid dN7/\EI dN7:=
 ET dN7 (by decide+kernel) (by decide+kernel)
lemma jWz:sV 10 10 12 13 1 (87987/6400) (1771/128):=
 ER dN7 nah.1 nah.2
lemma mEX:sV 10 10 12 13 1 (683/50) (1771/128):=join jWy jWz
def dqH:Do:=⟨(1771/128),(3573/256),1,10,10,10,12,13,1,82380943,14634995,967006616,10000000000,26723043496960,(37172701175/9125819364409344),⟨0,0,0,0,0,0,505359300,38873792⟩⟩
private lemma npN:Valid dqH/\EI dqH:=
 ET dqH (by decide+kernel) (EY dqH ⟨0,0,0,505359296,0⟩ ⟨0,0,0,505359296,0⟩ (by decide+kernel))
lemma mDz:sV 10 10 12 13 1 (1771/128) (3573/256):=
 ER dqH npN.1 npN.2
def dqI:Do:=⟨(3573/256),(901/64),1,10,10,10,12,13,1,82253968,14761970,963176884,10000000000,26723043496960,(594367056995/145434839661674496),⟨0,0,0,0,0,0,505359300,38873792⟩⟩
private lemma npO:Valid dqI/\EI dqI:=
 ET dqI (by decide+kernel) (EY dqI ⟨0,0,0,505359296,0⟩ ⟨0,0,0,505359296,0⟩ (by decide+kernel))
lemma mD0:sV 10 10 12 13 1 (3573/256) (901/64):=
 ER dqI npO.1 npO.2
lemma mEY:sV 10 10 12 13 1 (1771/128) (901/64):=(join mDz mD0)
def dqJ:Do:=⟨(901/64),(45088721/2796200),0,6,10,10,12,13,1,70868207,16908271,982635019,10000000000,18504347820544,(271053912811/131887039703416832),⟨0,0,0,0,0,0,1108846618,85295894⟩⟩
private lemma npP:Valid dqJ/\EI dqJ:=
 ET dqJ (by decide+kernel) (EY dqJ ⟨0,0,0,1108846618,0⟩ ⟨0,0,0,1108846618,0⟩ (by decide+kernel))
lemma mD1:sV 10 10 12 13 1 (901/64) (45088721/2796200):=
 ER dqJ npP.1 npP.2
lemma lsj:sV 10 10 12 13 1 (13631473/1048575) (45088721/2796200):=(join (join mEQ (join mET mEW)) (join mEX (join mEY mD1)))
def dqK:Do:=⟨(14680048/1048575),(29569811/2097150),2,10,12,10,12,14,1,93593857,14784906,885982316,10000000000,35260000002560,(8070027073963/1070230801515282432),⟨0,0,0,0,38773148,0,38773148,0⟩⟩
private lemma npQ:Valid dqK/\EI dqK:=
 ET dqK (by decide+kernel) (EY dqK ⟨0,0,0,38773148,38773148⟩ ⟨0,0,0,38773148,38773148⟩ (by decide+kernel))
lemma lsk:sV 12 10 12 14 1 (14680048/1048575) (29569811/2097150):=
 ER dqK npQ.1 npQ.2
def dqL:Do:=⟨(11534323/1048575),(23278361/2097150),2,7,8,8,10,11,1,82168255,11639181,1064342153,10000000000,25470000001728,(43692429191/10044392736817152),⟨0,0,0,0,726102941,3673611687,0,0⟩⟩
private lemma npR:Valid dqL/\EI dqL:=
 ET dqL (by decide+kernel) (EY dqL ⟨0,0,726102941,0,726102941⟩ ⟨0,0,726102941,0,726102941⟩ (by decide+kernel))
lemma lsl:sV 8 8 10 11 1 (11534323/1048575) (23278361/2097150):=
 ER dqL npR.1 npR.2
end ProximityPrize.SubmissionBinaryLower.uje
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uje
open ubl
open ubi uke
open ukM (A mult azh)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 1024
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open lK unw Sf uck ucK
open ukq (akE)
open up4 (Model)
open ukM (A mult azh)
open ubx (ufs)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
def c0S:Do:=⟨(71/10),(4597/640),2,8,4,4,6,7,0,96288865,7531718,1083305948,10000000000,27408181817856,(6819712472707/1308589767625015296),⟨0,0,0,0,0,0,436395202,62342172⟩⟩
private lemma m4N:Valid c0S/\EI c0S:=
 ET c0S (by decide+kernel) (EY c0S ⟨0,0,0,436395202,0⟩ ⟨0,0,0,436395202,0⟩ (by decide+kernel))
lemma itK:sV 4 4 6 7 0 (71/10) (4597/640):=
 ER c0S m4N.1 m4N.2
def c0T:Do:=⟨(4597/640),(465/64),2,8,4,4,6,7,0,96115195,7618553,1083305948,10000000000,27408181817856,(6813785983957/1308589767625015296),⟨0,0,0,0,0,0,436395202,62342172⟩⟩
private lemma m4O:Valid c0T/\EI c0T:=
 ET c0T (by decide+kernel) (EY c0T ⟨0,0,0,436395202,0⟩ ⟨0,0,0,436395202,0⟩ (by decide+kernel))
lemma itL:sV 4 4 6 7 0 (4597/640) (465/64):=
 ER c0T m4O.1 m4O.2
lemma mzn:sV 4 4 6 7 0 (71/10) (465/64):=join itK itL
def cPQ:Do:=⟨(465/64),(1508039/204800),2,10,4,4,6,7,0,107721363,7721153,982635019,10000000000,33670000000000,(2213157989479/296745839332687872),⟨0,0,0,0,0,0,546875000,78125000⟩⟩
private lemma m2v:Valid cPQ/\EI cPQ:=
 ET cPQ (by decide+kernel) (EY cPQ ⟨0,0,0,546875000,0⟩ ⟨0,0,0,546875000,0⟩ (by decide+kernel))
lemma ict:sV 4 4 6 7 0 (465/64) (1508039/204800):=
 ER cPQ m2v.1 m2v.2
def cPR:Do:=⟨(1508039/204800),(764039/102400),0,6,4,4,6,7,0,70868207,7823752,1370153365,10000000000,14339090909056,(271053912811/183898871661854720),⟨0,0,0,0,0,0,1463857323,209122475⟩⟩
private lemma m2w:Valid cPR/\EI cPR:=
 ET cPR (by decide+kernel) (EY cPR ⟨0,0,0,1463857323,0⟩ ⟨0,0,0,1463857323,0⟩ (by decide+kernel))
lemma icu:sV 4 4 6 7 0 (1508039/204800) (764039/102400):=
 ER cPR m2w.1 m2w.2
lemma icR:sV 4 4 6 7 0 (465/64) (764039/102400):=join ict icu
def cQm:Do:=⟨(764039/102400),(392039/51200),0,6,4,4,6,7,0,70868207,8028952,1354887023,10000000000,14339090909056,(271053912811/181849857923743744),⟨0,0,0,0,0,0,1463857323,209122475⟩⟩
private lemma m2W:Valid cQm/\EI cQm:=
 ET cQm (by decide+kernel) (EY cQm ⟨0,0,0,1463857323,0⟩ ⟨0,0,0,1463857323,0⟩ (by decide+kernel))
lemma icS:sV 4 4 6 7 0 (764039/102400) (392039/51200):=
 ER cQm m2W.1 m2W.2
lemma ifo:sV 4 4 6 7 0 (465/64) (392039/51200):=join icR icS
def cQV:Do:=⟨(392039/51200),(206039/25600),0,6,4,4,6,7,0,70868207,8439350,1332614895,10000000000,14339090909056,(271053912811/178860543505858560),⟨0,0,0,0,0,0,1463857323,209122475⟩⟩
private lemma m3h:Valid cQV/\EI cQV:=
 ET cQV (by decide+kernel) (EY cQV ⟨0,0,0,1463857323,0⟩ ⟨0,0,0,1463857323,0⟩ (by decide+kernel))
lemma ifp:sV 4 4 6 7 0 (392039/51200) (206039/25600):=
 ER cQV m3h.1 m3h.2
lemma ii2:sV 4 4 6 7 0 (465/64) (206039/25600):=join ifo ifp
def cRY:Do:=⟨(206039/25600),(113039/12800),0,6,4,4,6,7,0,70868207,9260147,1290197419,10000000000,14339090909056,(271053912811/173167366249644032),⟨0,0,0,0,0,0,1463857323,209122475⟩⟩
private lemma m3l:Valid cRY/\EI cRY:=
 ET cRY (by decide+kernel) (EY cRY ⟨0,0,0,1463857323,0⟩ ⟨0,0,0,1463857323,0⟩ (by decide+kernel))
lemma ii3:sV 4 4 6 7 0 (206039/25600) (113039/12800):=
 ER cRY m3l.1 m3l.2
lemma imV:sV 4 4 6 7 0 (465/64) (113039/12800):=join ii2 ii3
def cTY:Do:=⟨(113039/12800),(66539/6400),0,6,4,4,6,7,0,70868207,10901740,1206958825,10000000000,14480909100544,(271053912811/161995271281049600),⟨0,0,0,0,0,0,1392045455,198863636⟩⟩
private lemma m3o:Valid cTY/\EI cTY:=
 ET cTY (by decide+kernel) (EY cTY ⟨0,0,0,1392045452,0⟩ ⟨0,0,0,1392045452,0⟩ (by decide+kernel))
lemma imW:sV 4 4 6 7 0 (113039/12800) (66539/6400):=
 ER cTY m3o.1 m3o.2
lemma iqB:sV 4 4 6 7 0 (465/64) (66539/6400):=join imV imW
def cV3:Do:=⟨(66539/6400),(43289/3200),0,6,4,4,6,7,0,70868207,14184926,1073740325,10000000000,14480909100544,(271053912811/144114986883481600),⟨0,0,0,0,0,0,1392045455,198863636⟩⟩
private lemma m3B:Valid cV3/\EI cV3:=
 ET cV3 (by decide+kernel) (EY cV3 ⟨0,0,0,1392045452,0⟩ ⟨0,0,0,1392045452,0⟩ (by decide+kernel))
lemma iqC:sV 4 4 6 7 0 (66539/6400) (43289/3200):=
 ER cV3 m3B.1 m3B.2
lemma itM:sV 4 4 6 7 0 (465/64) (43289/3200):=join iqB iqC
def c0U:Do:=⟨(43289/3200),(1979/100),0,6,4,4,6,7,0,70868207,20751300,879573759,10000000000,14752727272192,(271053912811/118054391541399552),⟨0,0,0,0,0,0,1320233586,188604798⟩⟩
private lemma m4P:Valid c0U/\EI c0U:=
 ET c0U (by decide+kernel) (EY c0U ⟨0,0,0,1320233586,0⟩ ⟨0,0,0,1320233586,0⟩ (by decide+kernel))
lemma itN:sV 4 4 6 7 0 (43289/3200) (1979/100):=
 ER c0U m4P.1 m4P.2
lemma mzo:sV 4 4 6 7 0 (465/64) (1979/100):=join itM itN
lemma ltf:sV 4 4 6 7 0 (71/10) (1979/100):=(join mzn mzo)
end ProximityPrize.SubmissionBinaryLower.uje
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uje
open ubl
open ubi uke
open ukM (A mult azh)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 1024
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open lK unw Sf uck ucK
open ukq (akE)
open up4 (Model)
open ukM (A mult azh)
open ubx (ufs)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
def dpu:Do:=⟨(577/50),(298187/25600),2,10,8,6,10,11,0,98736213,12213728,919478842,10000000000,35245588234560,(347261514049/46278885418991616),⟨22467320,0,5616830,0,26304714,31921544,0,510621⟩⟩
private lemma noJ:Valid dpu/\EI dpu:=
 ET dpu (by decide+kernel) (EY dpu ⟨0,0,31921544,0,26304713⟩ ⟨5616830,0,26304715,0,26304714⟩ (by decide+kernel))
lemma mzh:sV 8 6 10 11 0 (577/50) (298187/25600):=
 ER dpu noJ.1 noJ.2
def dpv:Do:=⟨(298187/25600),(6019/512),2,10,8,6,10,11,0,98509867,12326901,919478842,10000000000,35242352940480,(8307697416319/1110693250055798784),⟨0,0,0,0,26304714,26304714,5616830,510621⟩⟩
private lemma noK:Valid dpv/\EI dpv:=
 ET dpv (by decide+kernel) (EY dpv ⟨0,0,26304714,5616830,26304713⟩ ⟨0,0,26304714,5616830,26304713⟩ (by decide+kernel))
lemma myg:sV 8 6 10 11 0 (298187/25600) (6019/512):=
 ER dpv noK.1 noK.2
lemma mzg:sV 8 6 10 11 0 (577/50) (6019/512):=(join mzh myg)
def dpw:Do:=⟨(6019/512),(26633801/2236960),2,10,8,6,10,11,0,98194479,12484595,916015642,10000000000,35242352940480,(8296448945605/1106509844535312384),⟨0,0,0,0,26304714,26304714,5616830,510621⟩⟩
private lemma noL:Valid dpw/\EI dpw:=
 ET dpw (by decide+kernel) (EY dpw ⟨0,0,26304714,5616830,26304713⟩ ⟨0,0,26304714,5616830,26304713⟩ (by decide+kernel))
lemma myh:sV 8 6 10 11 0 (6019/512) (26633801/2236960):=
 ER dpw noL.1 noL.2
lemma ltc:sV 8 6 10 11 0 (577/50) (26633801/2236960):=(join mzg myh)
